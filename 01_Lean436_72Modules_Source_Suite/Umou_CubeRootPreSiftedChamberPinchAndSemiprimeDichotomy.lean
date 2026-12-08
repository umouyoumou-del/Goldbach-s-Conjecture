module

public import Umou_UnimodularShiftedDivisorSchurLaplacianAndChamberCollapse

@[expose] public section

namespace Goldbach.UmouCubeRootPreSiftedChamberPinchAndSemiprimeDichotomy

open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouParitySignCalculusToolkit
open Goldbach.UmouUnimodularShiftedDivisorSchurLaplacianAndChamberCollapse

/-!
# Module 63: Computable Cube-Root Pre-Sifting `z = ⌊(2n)^(1/3)⌋`, Complete Annihilation of `Ω(2n - p) ≥ 3` Composites, Exact Exclusive Prime-or-Pinched-Semiprime Dichotomy (`2n < q₁³ ∧ q₁² < 2n ∧ q₂³ < (2n)²`), and Two-Sided Pinch Renormalized Balance Criterion (`Umou_CubeRootPreSiftedChamberPinchAndSemiprimeDichotomy.lean`)

This module advances the **Non-Fourier Combinatorial & Chamber-Pinch Goldbach Paradigm** with four
unconditional theorems:

1. **Computable Integer Cube Root `z = umouIntCbrt (2n)` & Pre-Sifted Survivor Coprimality (`BM63.1`)**:
   - `z ^ 3 ≤ 2 * n < (z + 1) ^ 3`;
   - For every survivor `p ∈ umouPreSiftedLowPrimes n z` (`V_z`) and **every integer** `v ∈ [2, z]`,
     `¬ (v ∣ (2 * n - p))` (and `Nat.Coprime v (2 * n - p)` for all `1 ≤ v ≤ z`).
2. **Complete Annihilation of `Ω(2n - p) ≥ 3` Composites (`BM63.2`)**:
   For every `n : ℕ`, `z = umouIntCbrt (2 * n)`, and `p ∈ umouPreSiftedLowPrimes n z`,
   `1 ≤ umouBigOmega (2 * n - p) ∧ umouBigOmega (2 * n - p) ≤ 2` (100% elimination of all `k ≥ 3` prime-factor composites!).
3. **Exact Exclusive Prime-or-Pinched-Semiprime Dichotomy (`BM63.3`)**:
   For every `p ∈ umouPreSiftedLowPrimes n z` (`z = umouIntCbrt (2 * n)`):
   - **Exclusive XOR**: `¬ (Nat.Prime (2 * n - p) ∧ umouBigOmega (2 * n - p) = 2)`;
   - **Exact Dichotomy**: EITHER `Nat.Prime (2 * n - p)` (a true Strong Goldbach prime pair `(p, 2n - p)`!),
     OR there exist primes `q₁ ≤ q₂` such that
     `2 * n - p = q₁ * q₂ ∧ 2 * n < q₁ ^ 3 ∧ q₁ ^ 2 < 2 * n ∧ q₂ ^ 3 < (2 * n) ^ 2`!
4. **Two-Sided Pinch Renormalized Balance Equation & Semiprime Non-Monopoly Criterion (`BM63.4`)**:
   `V_z.card = |V_z^{prime}| + |V_z^{semi}|`, and `|V_z^{semi}| < |V_z|` unconditionally certifies
   `0 < umouR2 n ∧ UmouStrongGoldbachAt n`!
-/

/-! ## Section 1: Computable Integer Cube Root `umouIntCbrt` & Pre-Sifted Low-Half Prime Survivors `V_z` (`BM63.1`) -/

/-- Computable integer cube root `⌊M^(1/3)⌋` defined as the maximum of `{z < √M + 2 | z³ ≤ M}`. -/
def umouIntCbrt (M : ℕ) : ℕ :=
  ((Finset.range (Nat.sqrt M + 2)).filter (fun z => z ^ 3 ≤ M)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩

/-- Exact cube-root bracketing `z³ ≤ M < (z + 1)³` for every `M : ℕ`. -/
theorem umou_int_cbrt_spec (M : ℕ) :
    (umouIntCbrt M) ^ 3 ≤ M ∧ M < (umouIntCbrt M + 1) ^ 3 := by
  set S : Finset ℕ := (Finset.range (Nat.sqrt M + 2)).filter (fun z => z ^ 3 ≤ M)
  have h0 : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
  have hz_mem : umouIntCbrt M ∈ S := Finset.max'_mem S h0
  have hz_le : (umouIntCbrt M) ^ 3 ≤ M := (Finset.mem_filter.mp hz_mem).2
  refine ⟨hz_le, ?_⟩
  by_contra h_not_lt
  have h_ge : (umouIntCbrt M + 1) ^ 3 ≤ M := le_of_not_gt h_not_lt
  have h_sq_le : (umouIntCbrt M + 1) ^ 2 ≤ M := by
    have h1 : (umouIntCbrt M + 1) ^ 2 * 1 ≤ (umouIntCbrt M + 1) ^ 2 * (umouIntCbrt M + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (umouIntCbrt M + 1) ^ 2 * (umouIntCbrt M + 1) = (umouIntCbrt M + 1) ^ 3 := by ring
    omega
  have h_le_sqrt : umouIntCbrt M + 1 ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by simpa [sq] using h_sq_le)
  have h_in_S : umouIntCbrt M + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h_ge⟩
  have h_le_max : umouIntCbrt M + 1 ≤ umouIntCbrt M := Finset.le_max' S _ h_in_S
  omega

/-- Pre-sifted low-half prime survivor set `V_z ⊆ [2, n - 1]`:
    all primes `p < n` whose Goldbach partner `2n - p` has no prime divisor `r ∈ [2, z]`. -/
def umouPreSiftedLowPrimes (n z : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (n - 1)).filter (fun p =>
    Nat.Prime p ∧ ∀ r ∈ Finset.Icc 2 z, Nat.Prime r → ¬ (r ∣ (2 * n - p)))

/-- Theorem BM63.1 (`umou_cube_root_presifted_coprimality_all_integers_up_to_z`):
    For every `n : ℕ`, setting `z := umouIntCbrt (2 * n)`:
    (1) `z ^ 3 ≤ 2 * n ∧ 2 * n < (z + 1) ^ 3`;
    (2) For EVERY `p ∈ umouPreSiftedLowPrimes n z` and **EVERY integer** `v ∈ Finset.Icc 2 z`,
        `¬ (v ∣ (2 * n - p))` (and `Nat.Coprime v (2 * n - p)` for all `1 ≤ v ≤ z`). -/
theorem umou_cube_root_presifted_coprimality_all_integers_up_to_z (n : ℕ) :
    let z := umouIntCbrt (2 * n)
    (z ^ 3 ≤ 2 * n ∧ 2 * n < (z + 1) ^ 3) ∧
    (∀ p ∈ umouPreSiftedLowPrimes n z,
      (∀ v ∈ Finset.Icc 2 z, ¬ (v ∣ (2 * n - p))) ∧
      (∀ v ∈ Finset.Icc 1 z, Nat.Coprime v (2 * n - p))) := by
  dsimp only
  set z := umouIntCbrt (2 * n)
  refine ⟨umou_int_cbrt_spec (2 * n), ?_⟩
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨_hp_icc, _hp_pr, h_no_pr⟩
  have h_no_dvd : ∀ v ∈ Finset.Icc 2 z, ¬ (v ∣ (2 * n - p)) := by
    intro v hv h_dvd
    rcases Finset.mem_Icc.mp hv with ⟨hv2, hvz⟩
    set r : ℕ := v.minFac
    have hr_pr : Nat.Prime r := Nat.minFac_prime (by omega)
    have hr_dvd_v : r ∣ v := Nat.minFac_dvd v
    have hr_le_v : r ≤ v := Nat.minFac_le (by omega)
    have hr_icc : r ∈ Finset.Icc 2 z := Finset.mem_Icc.mpr ⟨hr_pr.two_le, le_trans hr_le_v hvz⟩
    exact h_no_pr r hr_icc hr_pr (dvd_trans hr_dvd_v h_dvd)
  refine ⟨h_no_dvd, ?_⟩
  intro v hv
  rcases Finset.mem_Icc.mp hv with ⟨hv1, hvz⟩
  rw [Nat.Coprime]
  set g : ℕ := Nat.gcd v (2 * n - p)
  by_contra hg_ne1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_ge2 : 2 ≤ g := by omega
  have hg_le_v : g ≤ v := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left v (2 * n - p))
  exact h_no_dvd g (Finset.mem_Icc.mpr ⟨hg_ge2, le_trans hg_le_v hvz⟩)
    (Nat.gcd_dvd_right v (2 * n - p))

/-! ## Section 2: General List Product Lower Bound & Complete Annihilation of `Ω ≥ 3` Composites (`BM63.2`) -/

/-- General list lower bound: if every element of `L : List ℕ` is `≥ d`, then `d ^ L.length ≤ L.prod`. -/
theorem umou_list_pow_length_le_prod (d : ℕ) :
    ∀ (L : List ℕ), (∀ q ∈ L, d ≤ q) → d ^ L.length ≤ L.prod
  | [], _ => by simp
  | a :: tl, h => by
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (h a List.mem_cons_self)
        (umou_list_pow_length_le_prod d tl (fun q hq => h q (List.mem_cons_of_mem a hq)))

/-- General prime-multiplicity pinch lemma: for ANY `m : ℕ` with `2 ≤ m < (z + 1) ^ 3` having no
    prime divisor in `[2, z]`, we unconditionally have `1 ≤ umouBigOmega m ∧ umouBigOmega m ≤ 2`
    (equivalently `umouBigOmega m = 1 ∨ umouBigOmega m = 2`), AND `umouBigOmega m = 1 ↔ Nat.Prime m`. -/
theorem umou_presifted_omega_one_or_two_of_lt_cube
    (m z : ℕ) (hm2 : 2 ≤ m) (hm_lt : m < (z + 1) ^ 3)
    (h_sift : ∀ r ∈ Finset.Icc 2 z, Nat.Prime r → ¬ (r ∣ m)) :
    (1 ≤ umouBigOmega m ∧ umouBigOmega m ≤ 2) ∧
    (umouBigOmega m = 1 ↔ Nat.Prime m) := by
  have hm0 : m ≠ 0 := by omega
  have h_prod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
  have h_all_gt_z : ∀ q ∈ m.primeFactorsList, z + 1 ≤ q := by
    intro q hq
    have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactorsList hq
    have hq_dvd : q ∣ m := by
      rw [← h_prod]
      exact List.dvd_prod hq
    by_contra h_le
    have hqz : q ≤ z := by omega
    exact h_sift q (Finset.mem_Icc.mpr ⟨hq_pr.two_le, hqz⟩) hq_pr hq_dvd
  have h_pow_le : (z + 1) ^ (umouBigOmega m) ≤ m := by
    unfold umouBigOmega
    calc
      (z + 1) ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod :=
        umou_list_pow_length_le_prod (z + 1) m.primeFactorsList h_all_gt_z
      _ = m := h_prod
  have h_ge1 : 1 ≤ umouBigOmega m := by
    unfold umouBigOmega
    by_contra h0
    have hlen0 : m.primeFactorsList.length = 0 := by omega
    have hnil : m.primeFactorsList = [] := List.eq_nil_of_length_eq_zero hlen0
    rw [hnil, List.prod_nil] at h_prod
    omega
  have h_le2 : umouBigOmega m ≤ 2 := by
    by_contra h_gt2
    have h3 : 3 ≤ umouBigOmega m := by omega
    have h_cube_le : (z + 1) ^ 3 ≤ (z + 1) ^ (umouBigOmega m) :=
      Nat.pow_le_pow_right (by omega) h3
    omega
  refine ⟨⟨h_ge1, h_le2⟩, ?_⟩
  constructor
  · intro h_om1
    unfold umouBigOmega at h_om1
    obtain ⟨q, hL⟩ : ∃ q : ℕ, m.primeFactorsList = [q] := List.length_eq_one_iff.mp h_om1
    have hq_mem : q ∈ m.primeFactorsList := by rw [hL]; simp
    have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactorsList hq_mem
    rw [hL, List.prod_singleton] at h_prod
    rwa [← h_prod]
  · intro hm_pr
    unfold umouBigOmega
    rw [Nat.primeFactorsList_prime hm_pr]
    rfl

/-- Theorem BM63.2 (`umou_cube_root_presifted_omega_ge_three_complete_annihilation`):
    **100% Complete Annihilation of `Ω(2n - p) ≥ 3` Composites**:
    For EVERY `n : ℕ` (including all `n ≥ 2`), setting `z := umouIntCbrt (2 * n)`, and EVERY
    survivor `p ∈ umouPreSiftedLowPrimes n z`:
    `1 ≤ umouBigOmega (2 * n - p) ∧ umouBigOmega (2 * n - p) ≤ 2`
    (so `umouBigOmega (2 * n - p) ≥ 3` is impossible!). -/
theorem umou_cube_root_presifted_omega_ge_three_complete_annihilation (n : ℕ) :
    let z := umouIntCbrt (2 * n)
    ∀ p ∈ umouPreSiftedLowPrimes n z,
      1 ≤ umouBigOmega (2 * n - p) ∧ umouBigOmega (2 * n - p) ≤ 2 := by
  dsimp only
  set z := umouIntCbrt (2 * n)
  have hz_hi : 2 * n < (z + 1) ^ 3 := (umou_int_cbrt_spec (2 * n)).2
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hp_icc, _hp_pr, h_sift⟩
  rcases Finset.mem_Icc.mp hp_icc with ⟨_hp2, hp_hi⟩
  have hm2 : 2 ≤ 2 * n - p := by omega
  have hm_lt : 2 * n - p < (z + 1) ^ 3 := by omega
  exact (umou_presifted_omega_one_or_two_of_lt_cube (2 * n - p) z hm2 hm_lt h_sift).1

/-! ## Section 3: Exact Exclusive Prime-or-Pinched-Semiprime Dichotomy (`BM63.3`) -/

/-- Theorem BM63.3 (`umou_cube_root_presifted_exact_prime_or_pinched_semiprime_dichotomy`):
    **Exact Exclusive Prime-or-Pinched-Semiprime Dichotomy**:
    For EVERY `n : ℕ`, `z := umouIntCbrt (2 * n)`, and `p ∈ umouPreSiftedLowPrimes n z`:
    (1) **Strict Mutual Exclusivity**: `¬ (Nat.Prime (2 * n - p) ∧ umouBigOmega (2 * n - p) = 2)`;
    (2) **Exact Two-Way Pinch Characterization**:
        EITHER `Nat.Prime (2 * n - p)` (forming an authentic Goldbach prime pair `p + (2n - p) = 2n`),
        OR `umouBigOmega (2 * n - p) = 2` AND there exist primes `q₁, q₂` with `q₁ ≤ q₂` such that:
        `Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ 2 * n - p = q₁ * q₂ ∧ 2 * n < q₁ ^ 3 ∧ q₁ ^ 2 < 2 * n ∧ q₂ ^ 3 < (2 * n) ^ 2`! -/
theorem umou_cube_root_presifted_exact_prime_or_pinched_semiprime_dichotomy (n : ℕ) :
    let z := umouIntCbrt (2 * n)
    ∀ p ∈ umouPreSiftedLowPrimes n z,
      (¬ (Nat.Prime (2 * n - p) ∧ umouBigOmega (2 * n - p) = 2)) ∧
      (Nat.Prime (2 * n - p) ∨
        (umouBigOmega (2 * n - p) = 2 ∧
          ∃ q1 q2 : ℕ,
            Nat.Prime q1 ∧ Nat.Prime q2 ∧ q1 ≤ q2 ∧
            2 * n - p = q1 * q2 ∧
            2 * n < q1 ^ 3 ∧
            q1 ^ 2 < 2 * n ∧
            q2 ^ 3 < (2 * n) ^ 2)) := by
  dsimp only
  set z := umouIntCbrt (2 * n)
  have hz_hi : 2 * n < (z + 1) ^ 3 := (umou_int_cbrt_spec (2 * n)).2
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hp_icc, _hp_pr, h_sift⟩
  rcases Finset.mem_Icc.mp hp_icc with ⟨hp2, hp_hi⟩
  set m : ℕ := 2 * n - p
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hm_lt_2n : m < 2 * n := by dsimp [m]; omega
  have hm_lt_cube : m < (z + 1) ^ 3 := by omega
  obtain ⟨⟨h_ge1, h_le2⟩, h_om1_iff⟩ :=
    umou_presifted_omega_one_or_two_of_lt_cube m z hm2 hm_lt_cube h_sift
  have h_excl : ¬ (Nat.Prime m ∧ umouBigOmega m = 2) := by
    rintro ⟨hpr, hom2⟩
    have hom1 := h_om1_iff.mpr hpr
    omega
  refine ⟨h_excl, ?_⟩
  have h_cases : umouBigOmega m = 1 ∨ umouBigOmega m = 2 := by omega
  rcases h_cases with hom1 | hom2
  · exact Or.inl (h_om1_iff.mp hom1)
  · right
    refine ⟨hom2, ?_⟩
    have h_len2 : m.primeFactorsList.length = 2 := hom2
    have h_prod0 : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList (by omega)
    rcases hL : m.primeFactorsList with _ | ⟨a, _ | ⟨b, _ | tl⟩⟩
    · rw [hL] at h_len2; simp at h_len2
    · rw [hL] at h_len2; simp at h_len2
    · have ha_mem : a ∈ m.primeFactorsList := by rw [hL]; simp
      have hb_mem : b ∈ m.primeFactorsList := by rw [hL]; simp
      have ha_pr : Nat.Prime a := Nat.prime_of_mem_primeFactorsList ha_mem
      have hb_pr : Nat.Prime b := Nat.prime_of_mem_primeFactorsList hb_mem
      have hab_eq : m = a * b := by
        rw [hL] at h_prod0
        simpa using h_prod0.symm
      -- Auxiliary pinch proof for any ordered prime pair `(q1, q2)` with `q1 ≤ q2` and `m = q1 * q2`
      have h_pinch :
          ∀ q1 q2 : ℕ, Nat.Prime q1 → Nat.Prime q2 → q1 ≤ q2 → m = q1 * q2 →
            2 * n < q1 ^ 3 ∧ q1 ^ 2 < 2 * n ∧ q2 ^ 3 < (2 * n) ^ 2 := by
        intro q1 q2 hq1_pr _hq2_pr h12 hmq
        have hq1_dvd : q1 ∣ m := ⟨q2, hmq⟩
        have hq1_gt_z : z + 1 ≤ q1 := by
          by_contra h_le
          exact h_sift q1 (Finset.mem_Icc.mpr ⟨hq1_pr.two_le, by omega⟩) hq1_pr hq1_dvd
        have h_q1_cube : 2 * n < q1 ^ 3 :=
          lt_of_lt_of_le hz_hi (Nat.pow_le_pow_left hq1_gt_z 3)
        have h_q1_sq : q1 ^ 2 < 2 * n := by
          have hsq : q1 ^ 2 ≤ q1 * q2 := by
            rw [sq]
            exact Nat.mul_le_mul_left q1 h12
          omega
        have h_q2_cube : q2 ^ 3 < (2 * n) ^ 2 := by
          have hq1_cube_pos : 0 < q1 ^ 3 := Nat.pow_pos hq1_pr.pos
          have h2n_sq_pos : 0 < (2 * n) ^ 2 := Nat.pow_pos (by omega)
          have h_prod_cube : q1 ^ 3 * q2 ^ 3 < q1 ^ 3 * ((2 * n) ^ 2) := by
            calc
              q1 ^ 3 * q2 ^ 3 = (q1 * q2) ^ 3 := by ring
              _ = m ^ 3 := by rw [← hmq]
              _ < (2 * n) ^ 3 := Nat.pow_lt_pow_left hm_lt_2n (by norm_num)
              _ = (2 * n) * ((2 * n) ^ 2) := by ring
              _ < (q1 ^ 3) * ((2 * n) ^ 2) :=
                  (Nat.mul_lt_mul_right h2n_sq_pos).mpr h_q1_cube
          exact Nat.lt_of_mul_lt_mul_left h_prod_cube
        exact ⟨h_q1_cube, h_q1_sq, h_q2_cube⟩
      rcases le_total a b with hab | hba
      · obtain ⟨hc1, hc2, hc3⟩ := h_pinch a b ha_pr hb_pr hab hab_eq
        exact ⟨a, b, ha_pr, hb_pr, hab, hab_eq, hc1, hc2, hc3⟩
      · have hba_eq : m = b * a := by rw [hab_eq, mul_comm]
        obtain ⟨hc1, hc2, hc3⟩ := h_pinch b a hb_pr ha_pr hba hba_eq
        exact ⟨b, a, hb_pr, ha_pr, hba, hba_eq, hc1, hc2, hc3⟩
    · rw [hL] at h_len2; simp at h_len2

/-! ## Section 4: Two-Sided Pinch Renormalized Balance Equation & Semiprime Non-Monopoly Criterion (`BM63.4`) -/

/-- Prime-hit subset `V_z^{prime} = {p ∈ V_z | Nat.Prime (2n - p)}`. -/
def umouPreSiftedPrimeHits (n z : ℕ) : Finset ℕ :=
  (umouPreSiftedLowPrimes n z).filter (fun p => Nat.Prime (2 * n - p))

/-- Semiprime-pinch subset `V_z^{semi} = {p ∈ V_z | umouBigOmega (2n - p) = 2}`. -/
def umouPreSiftedSemiprimeHits (n z : ℕ) : Finset ℕ :=
  (umouPreSiftedLowPrimes n z).filter (fun p => umouBigOmega (2 * n - p) = 2)

/-- Theorem BM63.4 (`umou_two_sided_pinch_renormalized_balance_and_non_monopoly_criterion`):
    **Two-Sided Pinch Renormalized Balance Equation & Semiprime Non-Monopoly Criterion**:
    For EVERY `n : ℕ` and `z := umouIntCbrt (2 * n)`:
    (1) **Exact Disjoint Partition & Renormalized Balance Equation**:
        `Disjoint (umouPreSiftedPrimeHits n z) (umouPreSiftedSemiprimeHits n z)`,
        `umouPreSiftedPrimeHits n z ∪ umouPreSiftedSemiprimeHits n z = umouPreSiftedLowPrimes n z`,
        `(umouPreSiftedLowPrimes n z).card = (umouPreSiftedPrimeHits n z).card + (umouPreSiftedSemiprimeHits n z).card`,
        and for ANY weight `f : ℕ → ℝ`,
        `(umouPreSiftedLowPrimes n z).sum f = (umouPreSiftedPrimeHits n z).sum f + (umouPreSiftedSemiprimeHits n z).sum f`;
    (2) **Semiprime Non-Monopoly Strong Goldbach Criterion**:
        Whenever `(umouPreSiftedSemiprimeHits n z).card < (umouPreSiftedLowPrimes n z).card`,
        we unconditionally have `(umouPreSiftedPrimeHits n z).Nonempty`, `0 < umouR2 n`, and
        `UmouStrongGoldbachAt n`! -/
theorem umou_two_sided_pinch_renormalized_balance_and_non_monopoly_criterion (n : ℕ) :
    let z := umouIntCbrt (2 * n)
    (Disjoint (umouPreSiftedPrimeHits n z) (umouPreSiftedSemiprimeHits n z) ∧
     umouPreSiftedPrimeHits n z ∪ umouPreSiftedSemiprimeHits n z = umouPreSiftedLowPrimes n z ∧
     (umouPreSiftedLowPrimes n z).card =
       (umouPreSiftedPrimeHits n z).card + (umouPreSiftedSemiprimeHits n z).card ∧
     ∀ f : ℕ → ℝ,
       (umouPreSiftedLowPrimes n z).sum f =
         (umouPreSiftedPrimeHits n z).sum f + (umouPreSiftedSemiprimeHits n z).sum f) ∧
    ((umouPreSiftedSemiprimeHits n z).card < (umouPreSiftedLowPrimes n z).card →
      (umouPreSiftedPrimeHits n z).Nonempty ∧
      0 < umouR2 n ∧
      UmouStrongGoldbachAt n) := by
  dsimp only
  set z := umouIntCbrt (2 * n)
  have h_dich := umou_cube_root_presifted_exact_prime_or_pinched_semiprime_dichotomy n
  have h_disj : Disjoint (umouPreSiftedPrimeHits n z) (umouPreSiftedSemiprimeHits n z) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    have hp_in := (Finset.mem_filter.mp hp1).1
    exact (h_dich p hp_in).1 ⟨h1, h2⟩
  have h_union :
      umouPreSiftedPrimeHits n z ∪ umouPreSiftedSemiprimeHits n z = umouPreSiftedLowPrimes n z := by
    ext p
    simp only [Finset.mem_union, umouPreSiftedPrimeHits, umouPreSiftedSemiprimeHits, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      rcases (h_dich p hp).2 with hpr | ⟨hom2, _⟩
      · exact Or.inl ⟨hp, hpr⟩
      · exact Or.inr ⟨hp, hom2⟩
  have h_card :
      (umouPreSiftedLowPrimes n z).card =
        (umouPreSiftedPrimeHits n z).card + (umouPreSiftedSemiprimeHits n z).card := by
    rw [← h_union, Finset.card_union_of_disjoint h_disj]
  have h_sum :
      ∀ f : ℕ → ℝ,
        (umouPreSiftedLowPrimes n z).sum f =
          (umouPreSiftedPrimeHits n z).sum f + (umouPreSiftedSemiprimeHits n z).sum f := by
    intro f
    rw [← h_union, Finset.sum_union h_disj]
  refine ⟨⟨h_disj, h_union, h_card, h_sum⟩, ?_⟩
  intro h_lt
  have h_pos : 0 < (umouPreSiftedPrimeHits n z).card := by omega
  have h_nonemp : (umouPreSiftedPrimeHits n z).Nonempty := Finset.card_pos.mp h_pos
  rcases h_nonemp with ⟨p, hp⟩
  rcases Finset.mem_filter.mp hp with ⟨hp_vz, h2np_pr⟩
  rcases Finset.mem_filter.mp hp_vz with ⟨hp_icc, hp_pr, _⟩
  have hp_hi : p ≤ n - 1 := (Finset.mem_Icc.mp hp_icc).2
  have h_sg : UmouStrongGoldbachAt n :=
    ⟨p, 2 * n - p, hp_pr, h2np_pr, by omega⟩
  exact ⟨⟨p, hp⟩, (umou_r2_pos_iff_strong_goldbach n).mpr h_sg, h_sg⟩

end Goldbach.UmouCubeRootPreSiftedChamberPinchAndSemiprimeDichotomy
