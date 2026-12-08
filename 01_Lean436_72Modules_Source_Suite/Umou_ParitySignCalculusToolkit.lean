module

public import Umou_FareyDispersionAndDualBridgeDecomposition
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

namespace Goldbach.UmouParitySignCalculusToolkit

/-- Computable prime-factor multiplicity `Ω(n)` defined as the length of `n.primeFactorsList`. -/
def umouBigOmega (n : ℕ) : ℕ :=
  n.primeFactorsList.length

/-- Computable integer-valued Liouville parity sign `λ(n) = (-1)^Ω(n) ∈ {1, -1}`. -/
def umouLiouville (n : ℕ) : ℤ :=
  if umouBigOmega n % 2 == 0 then 1 else -1

/-- Even-parity (`λ(n) = +1`) projection operator on arithmetic sequences `w : ℕ → ℝ`. -/
noncomputable def umouEvenParityProj (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((1 + (umouLiouville n : ℝ)) / 2) * w n

/-- Odd-parity (`λ(n) = -1`) projection operator on arithmetic sequences `w : ℕ → ℝ`. -/
noncomputable def umouOddParityProj (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((1 - (umouLiouville n : ℝ)) / 2) * w n

/-- Exact orthogonal decomposition of any arithmetic weight into even- and odd-parity projections. -/
theorem umou_parity_proj_decomposition (w : ℕ → ℝ) (n : ℕ) :
    umouEvenParityProj w n + umouOddParityProj w n = w n ∧
    umouEvenParityProj w n - umouOddParityProj w n = (umouLiouville n : ℝ) * w n := by
  dsimp [umouEvenParityProj, umouOddParityProj]
  constructor <;> ring

/-- Pointwise involution identity `λ(n)^2 = 1` for all `n : ℕ`. -/
theorem umou_liouville_sq_eq_one (n : ℕ) :
    (umouLiouville n) ^ 2 = 1 := by
  dsimp [umouLiouville]
  by_cases h : (umouBigOmega n % 2 == 0) <;> simp [h]

/-- Cauchy-Schwarz / L^2 parity annihilation theorem: any quadratic operator that squares a `±1`
    parity sign sequence `s` before summation completely erases all parity-sign information. -/
theorem umou_cauchy_schwarz_l2_parity_annihilation
    (a s : ℕ → ℝ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, s n ^ 2 = 1) :
    S.sum (fun n => a n * (s n) ^ 2) = S.sum a := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [hs n hn, mul_one]

/-- Specialization of L^2 parity annihilation to `s(n) = (umouLiouville n : ℝ)`. -/
theorem umou_liouville_l2_parity_annihilation
    (a : ℕ → ℝ) (S : Finset ℕ) :
    S.sum (fun n => a n * (umouLiouville n : ℝ) ^ 2) = S.sum a := by
  apply umou_cauchy_schwarz_l2_parity_annihilation
  intro n _hn
  have h_sq : (umouLiouville n) ^ 2 = 1 := umou_liouville_sq_eq_one n
  exact_mod_cast h_sq

/-- Prime-multiplication mandatory sign-flip theorem: multiplying any nonzero integer `n`
    by any prime `p` strictly reverses its Liouville parity sign (`λ(p * n) = -λ(n)`). -/
theorem umou_liouville_prime_mul_flip
    (p n : ℕ) (hp : Nat.Prime p) (hn : n ≠ 0) :
    umouLiouville (p * n) = - umouLiouville n := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have h_perm : List.Perm (p * n).primeFactorsList (p.primeFactorsList ++ n.primeFactorsList) :=
    Nat.perm_primeFactorsList_mul hp0 hn
  have h_len : umouBigOmega (p * n) = 1 + umouBigOmega n := by
    dsimp [umouBigOmega]
    rw [h_perm.length_eq, List.length_append, Nat.primeFactorsList_prime hp]
    simp
  rcases Nat.mod_two_eq_zero_or_one (umouBigOmega n) with h_mod | h_mod
  · have h_mod' : (1 + umouBigOmega n) % 2 = 1 := by omega
    simp [umouLiouville, h_len, h_mod, h_mod']
  · have h_mod' : (1 + umouBigOmega n) % 2 = 0 := by omega
    simp [umouLiouville, h_len, h_mod, h_mod']

/-- General Selberg mirror counterexample pair on `[0, X]` relative to a sieve modulus set `D`:
    `wPlus` is supported solely on even-`Ω` integers (`λ = +1`), `wMinus` solely on odd-`Ω`
    integers (`λ = -1`), with equal positive total mass and identical divisibility moments across `D`. -/
structure UmouSelbergMirrorPair (X : ℕ) (D : Finset ℕ) (wPlus wMinus : ℕ → ℝ) : Prop where
  h_plus_nonneg : ∀ n ∈ Finset.range (X + 1), 0 ≤ wPlus n
  h_plus_even_parity : ∀ n ∈ Finset.range (X + 1), wPlus n ≠ 0 → umouLiouville n = 1
  h_minus_nonneg : ∀ n ∈ Finset.range (X + 1), 0 ≤ wMinus n
  h_minus_odd_parity : ∀ n ∈ Finset.range (X + 1), wMinus n ≠ 0 → umouLiouville n = -1
  h_mass_pos : 0 < (Finset.range (X + 1)).sum wPlus
  h_mass_eq : (Finset.range (X + 1)).sum wPlus = (Finset.range (X + 1)).sum wMinus
  h_congr_eq : ∀ d ∈ D,
    ((Finset.range (X + 1)).filter (fun n => d ∣ n)).sum wPlus =
    ((Finset.range (X + 1)).filter (fun n => d ∣ n)).sum wMinus

/-- Theorem 36.1: Every linear (or expanded quadratic Selberg) congruence-sieve functional
    supported on moduli `D` produces strictly identical outputs on any `UmouSelbergMirrorPair`. -/
theorem umou_linear_congruence_sieve_parity_blind
    (X : ℕ) (D : Finset ℕ) (wPlus wMinus c : ℕ → ℝ)
    (h_mirror : UmouSelbergMirrorPair X D wPlus wMinus) :
    D.sum (fun d => c d * ((Finset.range (X + 1)).filter (fun n => d ∣ n)).sum wPlus) =
    D.sum (fun d => c d * ((Finset.range (X + 1)).filter (fun n => d ∣ n)).sum wMinus) := by
  apply Finset.sum_congr rfl
  intro d hd
  rw [h_mirror.h_congr_eq d hd]

/-- Universal formal litmus predicate certifying that an analytic/combinatorial operator `T`
    genuinely breaks a Selberg mirror pair `(wPlus, wMinus)`. -/
def UmouBreaksSelbergMirror (T : (ℕ → ℝ) → ℝ) (wPlus wMinus : ℕ → ℝ) : Prop :=
  T wPlus ≠ T wMinus

/-- All 32 squarefree divisors of the primorial `2310 = 2 * 3 * 5 * 7 * 11`. -/
def umouSquarefreeDivisors2310 : Finset ℕ :=
  {1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 21, 22, 30, 33, 35, 42,
   55, 66, 70, 77, 105, 110, 154, 165, 210, 231, 330, 385, 462, 770, 1155, 2310}

/-- Integer-valued even-parity mirror weight supported on `{25, 49} = {5^2, 7^2}` (coprime to 6, `Ω = 2`). -/
def umouMirrorWPlusInt (n : ℕ) : ℤ :=
  if n == 25 || n == 49 then 1 else 0

/-- Integer-valued odd-parity mirror weight supported on `{5, 7}` (primes coprime to 6, `Ω = 1`). -/
def umouMirrorWMinusInt (n : ℕ) : ℤ :=
  if n == 5 || n == 7 then 1 else 0

/-- Real-valued even-parity mirror weight `1_{25} + 1_{49}`. -/
def umouMirrorWPlus (n : ℕ) : ℝ :=
  (umouMirrorWPlusInt n : ℝ)

/-- Real-valued odd-parity mirror weight `1_{5} + 1_{7}`. -/
def umouMirrorWMinus (n : ℕ) : ℝ :=
  (umouMirrorWMinusInt n : ℝ)

/-- Fixed-sum (`2n = 12`) additive reflection convolution functional `A_12(w) = ∑_{k=0}^{12} w(k) w(12 - k)`. -/
def umouAdditiveConv12 (w : ℕ → ℝ) : ℝ :=
  (Finset.range 13).sum (fun k => w k * w (12 - k))

/-- Multiplicative-dilation (`M_5`) vs. additive-reflection (`R_12`) commutator trace functional
    `C_{5,12}(w) = ∑_{k=0}^{12} ((M_5(R_12 w))(k) - (R_12(M_5 w))(k))`. -/
def umouMultAddCommutator5_12 (w : ℕ → ℝ) : ℝ :=
  (Finset.range 13).sum (fun k =>
    (if 5 * k ≤ 12 then w (12 - 5 * k) else 0) - w (5 * (12 - k)))

/-- Proof that `umouSquarefreeDivisors2310` has cardinality 32 and equals the exact set of all
    squarefree divisors of `2310 = 2 * 3 * 5 * 7 * 11` (verified via complementary `< 49` divisor pairing). -/
theorem umou_squarefree_divisors_2310_characterization :
    umouSquarefreeDivisors2310.card = 32 ∧
    ∀ d : ℕ, d ∈ umouSquarefreeDivisors2310 ↔ (d ∣ 2310 ∧ Squarefree d) := by
  have h_card : umouSquarefreeDivisors2310.card = 32 := by decide
  have h_mem_dvd : ∀ d ∈ umouSquarefreeDivisors2310, d ∣ 2310 := by decide
  have h_small_in : ∀ d : ℕ, d < 49 → d ∣ 2310 → d ∈ umouSquarefreeDivisors2310 := by decide
  have h_quot_in : ∀ q : ℕ, q < 49 → q ∣ 2310 → (2310 / q) ∈ umouSquarefreeDivisors2310 := by decide
  have h_sq49 : ∀ x : ℕ, x < 49 → x * x ∣ 2310 → x = 1 := by decide
  have h_sf2310 : Squarefree (2310 : ℕ) := by
    intro x hxx
    have h_le : x * x ≤ 2310 := Nat.le_of_dvd (by decide) hxx
    have hx_lt : x < 49 := by nlinarith
    have hx1 : x = 1 := h_sq49 x hx_lt hxx
    simp [hx1]
  refine ⟨h_card, ?_⟩
  intro d
  constructor
  · intro hd_mem
    have hd_dvd : d ∣ 2310 := h_mem_dvd d hd_mem
    refine ⟨hd_dvd, ?_⟩
    intro x hxx
    exact h_sf2310 x (dvd_trans hxx hd_dvd)
  · rintro ⟨hd_dvd, _hd_sf⟩
    by_cases hd49 : d < 49
    · exact h_small_in d hd49 hd_dvd
    · have h_prod : d * (2310 / d) = 2310 := Nat.mul_div_cancel' hd_dvd
      have hq_lt : 2310 / d < 49 := by nlinarith
      have hq_dvd : (2310 / d) ∣ 2310 := ⟨d, by linarith⟩
      have hd_pos : 0 < d := by omega
      have h_div_div : 2310 / (2310 / d) = d := by
        have hq_pos : 0 < 2310 / d := by nlinarith
        calc
          2310 / (2310 / d) = (d * (2310 / d)) / (2310 / d) := by rw [h_prod]
          _ = d := Nat.mul_div_left d hq_pos
      rw [← h_div_div]
      exact h_quot_in (2310 / d) hq_lt hq_dvd

private lemma umou_liouville_mirror_support_values :
    umouLiouville 25 = 1 ∧ umouLiouville 49 = 1 ∧
    umouLiouville 5 = -1 ∧ umouLiouville 7 = -1 := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have h5 : umouBigOmega 5 = 1 := by
    dsimp [umouBigOmega]
    rw [Nat.primeFactorsList_prime hp5]
    rfl
  have h7 : umouBigOmega 7 = 1 := by
    dsimp [umouBigOmega]
    rw [Nat.primeFactorsList_prime hp7]
    rfl
  have h25 : umouBigOmega 25 = 2 := by
    have heq25 : (25 : ℕ) = 5 ^ 2 := by norm_num
    dsimp [umouBigOmega]
    rw [heq25, hp5.primeFactorsList_pow 2]
    simp
  have h49 : umouBigOmega 49 = 2 := by
    have heq49 : (49 : ℕ) = 7 ^ 2 := by norm_num
    dsimp [umouBigOmega]
    rw [heq49, hp7.primeFactorsList_pow 2]
    simp
  simp [umouLiouville, h25, h49, h5, h7]

/-- Unconditional kernel certificate (`umou_explicit_coprime6_selberg_mirror_separation`):
    (1) `umouMirrorWPlus` (`{25, 49}`, coprime to 6, `λ = +1`) and `umouMirrorWMinus` (`{5, 7}`,
        coprime to 6, `λ = -1`) form a certified `UmouSelbergMirrorPair` across all 32 squarefree
        divisors `d ∣ 2310`, so every linear/Selberg congruence sieve over `d ∣ 2310` is 100% blind;
    (2) Both the fixed-sum additive reflection convolution `umouAdditiveConv12` (`0` vs `2`) and
        the multiplicative-dilation / additive-reflection commutator `umouMultAddCommutator5_12`
        (`-1` vs `0`) strictly separate the mirror pair (`UmouBreaksSelbergMirror`). -/
theorem umou_explicit_coprime6_selberg_mirror_separation :
    (Nat.Coprime 25 6 ∧ Nat.Coprime 49 6 ∧ Nat.Coprime 5 6 ∧ Nat.Coprime 7 6) ∧
    UmouSelbergMirrorPair 50 umouSquarefreeDivisors2310 umouMirrorWPlus umouMirrorWMinus ∧
    (∀ c : ℕ → ℝ,
      umouSquarefreeDivisors2310.sum
        (fun d => c d * ((Finset.range 51).filter (fun n => d ∣ n)).sum umouMirrorWPlus) =
      umouSquarefreeDivisors2310.sum
        (fun d => c d * ((Finset.range 51).filter (fun n => d ∣ n)).sum umouMirrorWMinus)) ∧
    (umouAdditiveConv12 umouMirrorWPlus = 0 ∧
     umouAdditiveConv12 umouMirrorWMinus = 2 ∧
     UmouBreaksSelbergMirror umouAdditiveConv12 umouMirrorWPlus umouMirrorWMinus) ∧
    (umouMultAddCommutator5_12 umouMirrorWPlus = -1 ∧
     umouMultAddCommutator5_12 umouMirrorWMinus = 0 ∧
     UmouBreaksSelbergMirror umouMultAddCommutator5_12 umouMirrorWPlus umouMirrorWMinus) := by
  have h_coprime : Nat.Coprime 25 6 ∧ Nat.Coprime 49 6 ∧ Nat.Coprime 5 6 ∧ Nat.Coprime 7 6 := by
    decide
  rcases umou_liouville_mirror_support_values with ⟨hL25, hL49, hL5, hL7⟩
  have h_plus_int_nonneg : ∀ n ∈ Finset.range 51, (0 : ℤ) ≤ umouMirrorWPlusInt n := by
    decide
  have h_minus_int_nonneg : ∀ n ∈ Finset.range 51, (0 : ℤ) ≤ umouMirrorWMinusInt n := by
    decide
  have h_plus_supp : ∀ n ∈ Finset.range 51, umouMirrorWPlusInt n ≠ 0 → (n = 25 ∨ n = 49) := by
    decide
  have h_minus_supp : ∀ n ∈ Finset.range 51, umouMirrorWMinusInt n ≠ 0 → (n = 5 ∨ n = 7) := by
    decide
  have h_mass_plus_int : (Finset.range 51).sum umouMirrorWPlusInt = 2 := by
    decide
  have h_mass_minus_int : (Finset.range 51).sum umouMirrorWMinusInt = 2 := by
    decide
  have h_congr_int :
      ∀ d ∈ umouSquarefreeDivisors2310,
        ((Finset.range 51).filter (fun n => d ∣ n)).sum umouMirrorWPlusInt =
        ((Finset.range 51).filter (fun n => d ∣ n)).sum umouMirrorWMinusInt := by
    decide
  have h_sum_plus_real : (Finset.range 51).sum umouMirrorWPlus = 2 := by
    change (Finset.range 51).sum (fun n => (umouMirrorWPlusInt n : ℝ)) = (2 : ℝ)
    rw [← Int.cast_sum]
    exact_mod_cast h_mass_plus_int
  have h_sum_minus_real : (Finset.range 51).sum umouMirrorWMinus = 2 := by
    change (Finset.range 51).sum (fun n => (umouMirrorWMinusInt n : ℝ)) = (2 : ℝ)
    rw [← Int.cast_sum]
    exact_mod_cast h_mass_minus_int
  have h_mirror : UmouSelbergMirrorPair 50 umouSquarefreeDivisors2310 umouMirrorWPlus umouMirrorWMinus := by
    refine
      { h_plus_nonneg := ?_
        h_plus_even_parity := ?_
        h_minus_nonneg := ?_
        h_minus_odd_parity := ?_
        h_mass_pos := ?_
        h_mass_eq := ?_
        h_congr_eq := ?_ }
    · intro n hn
      dsimp [umouMirrorWPlus]
      exact_mod_cast (h_plus_int_nonneg n hn)
    · intro n hn h_ne
      have h_ne_int : umouMirrorWPlusInt n ≠ 0 := by
        intro h0
        apply h_ne
        simp [umouMirrorWPlus, h0]
      rcases h_plus_supp n hn h_ne_int with rfl | rfl
      · exact hL25
      · exact hL49
    · intro n hn
      dsimp [umouMirrorWMinus]
      exact_mod_cast (h_minus_int_nonneg n hn)
    · intro n hn h_ne
      have h_ne_int : umouMirrorWMinusInt n ≠ 0 := by
        intro h0
        apply h_ne
        simp [umouMirrorWMinus, h0]
      rcases h_minus_supp n hn h_ne_int with rfl | rfl
      · exact hL5
      · exact hL7
    · linarith [h_sum_plus_real]
    · linarith [h_sum_plus_real, h_sum_minus_real]
    · intro d hd
      change
        ((Finset.range 51).filter (fun n => d ∣ n)).sum (fun n => (umouMirrorWPlusInt n : ℝ)) =
        ((Finset.range 51).filter (fun n => d ∣ n)).sum (fun n => (umouMirrorWMinusInt n : ℝ))
      rw [← Int.cast_sum, ← Int.cast_sum]
      exact_mod_cast (h_congr_int d hd)
  have h_conv_plus_int :
      (Finset.range 13).sum (fun k => umouMirrorWPlusInt k * umouMirrorWPlusInt (12 - k)) = 0 := by
    decide
  have h_conv_minus_int :
      (Finset.range 13).sum (fun k => umouMirrorWMinusInt k * umouMirrorWMinusInt (12 - k)) = 2 := by
    decide
  have h_conv_plus : umouAdditiveConv12 umouMirrorWPlus = 0 := by
    dsimp [umouAdditiveConv12, umouMirrorWPlus]
    have h_cast :
        (((Finset.range 13).sum (fun k => umouMirrorWPlusInt k * umouMirrorWPlusInt (12 - k)) : ℤ) : ℝ) = 0 := by
      exact_mod_cast h_conv_plus_int
    simpa [Int.cast_sum] using h_cast
  have h_conv_minus : umouAdditiveConv12 umouMirrorWMinus = 2 := by
    dsimp [umouAdditiveConv12, umouMirrorWMinus]
    have h_cast :
        (((Finset.range 13).sum (fun k => umouMirrorWMinusInt k * umouMirrorWMinusInt (12 - k)) : ℤ) : ℝ) = 2 := by
      exact_mod_cast h_conv_minus_int
    simpa [Int.cast_sum] using h_cast
  have h_comm_plus_int :
      (Finset.range 13).sum (fun k =>
        (if 5 * k ≤ 12 then umouMirrorWPlusInt (12 - 5 * k) else 0) -
        umouMirrorWPlusInt (5 * (12 - k))) = -1 := by
    decide
  have h_comm_minus_int :
      (Finset.range 13).sum (fun k =>
        (if 5 * k ≤ 12 then umouMirrorWMinusInt (12 - 5 * k) else 0) -
        umouMirrorWMinusInt (5 * (12 - k))) = 0 := by
    decide
  have h_comm_plus : umouMultAddCommutator5_12 umouMirrorWPlus = -1 := by
    have h_cast :
        (((Finset.range 13).sum (fun k =>
          (if 5 * k ≤ 12 then umouMirrorWPlusInt (12 - 5 * k) else 0) -
          umouMirrorWPlusInt (5 * (12 - k))) : ℤ) : ℝ) = (-1 : ℝ) := by
      exact_mod_cast h_comm_plus_int
    dsimp [umouMultAddCommutator5_12, umouMirrorWPlus]
    convert h_cast using 1
    push_cast
    apply Finset.sum_congr rfl
    intro k _hk
    by_cases hk5 : 5 * k ≤ 12 <;> simp [hk5]
  have h_comm_minus : umouMultAddCommutator5_12 umouMirrorWMinus = 0 := by
    have h_cast :
        (((Finset.range 13).sum (fun k =>
          (if 5 * k ≤ 12 then umouMirrorWMinusInt (12 - 5 * k) else 0) -
          umouMirrorWMinusInt (5 * (12 - k))) : ℤ) : ℝ) = (0 : ℝ) := by
      exact_mod_cast h_comm_minus_int
    dsimp [umouMultAddCommutator5_12, umouMirrorWMinus]
    convert h_cast using 1
    push_cast
    apply Finset.sum_congr rfl
    intro k _hk
    by_cases hk5 : 5 * k ≤ 12 <;> simp [hk5]
  refine ⟨h_coprime, h_mirror, ?_, ?_, ?_⟩
  · intro c
    exact umou_linear_congruence_sieve_parity_blind
      50 umouSquarefreeDivisors2310 umouMirrorWPlus umouMirrorWMinus c h_mirror
  · refine ⟨h_conv_plus, h_conv_minus, ?_⟩
    dsimp [UmouBreaksSelbergMirror]
    linarith
  · refine ⟨h_comm_plus, h_comm_minus, ?_⟩
    dsimp [UmouBreaksSelbergMirror]
    linarith

end Goldbach.UmouParitySignCalculusToolkit
