module

public import Umou_Stage3MajorArcRamanujanSingularSeries
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace Goldbach.UmouStage3ChebyshevBinomialZeroTailClosure

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouConditionalGoldbachSynthesis
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouParityWallPhase1Audit
open Goldbach.UmouLockAType2ReciprocityAudit
open Goldbach.UmouLockAQuarticReciprocityClosure
open Goldbach.UmouFlatShellKuznetsovSpectralDecomposition
open Goldbach.UmouExecutableFiniteCertificate
open Goldbach.UmouLockBPhase2TopSliverAudit
open Goldbach.UmouFareyDispersionAndDualBridgeDecomposition
open Goldbach.UmouParitySignCalculusToolkit
open Goldbach.UmouPhase2ParitySignAttack
open Goldbach.UmouCoupledPath2B2CMollifiedMeanSquare
open Goldbach.UmouPhase2CompleteClosureSynthesis
open Goldbach.UmouStage3DiscreteCircleAndPrimePowerDischarge
open Goldbach.UmouStage3LockASpectralAndIrreducibleCore
open Goldbach.UmouStage3MajorArcRamanujanSingularSeries

/-!
# Module 43: Stage 3 Elementary Erdős-Chebyshev `ϑ(M) ≤ M log 4` Kernel Proof, `[10000, ∞)` Zero-Gap Prime-Power Closure, and All-`n` Irreducible Three-Bridge Synthesis
-/

/-- Chebyshev's first function `ϑ(M) = ∑_{1 ≤ p ≤ M, p prime} log p`. -/
noncomputable def umouChebyshevTheta (M : ℕ) : ℝ :=
  ((Finset.Icc 1 M).filter Nat.Prime).sum (fun p => Real.log (p : ℝ))

/-- Chebyshev asymptotic polynomial threshold `5^8 = 390625` where `(1/6) v^8` dominates the 3-tier prime-power polynomial. -/
def umouChebyshevPolyThreshold : ℕ := 390625

/-- All-`n` zero-tail minor-arc budget `277945943 / 765375000 - 1 / 4 = 86602193 / 765375000 ≈ +0.1131500 > 0`. -/
def umouStage3ZeroTailMinorBudget : ℚ := 86602193 / 765375000

/-! ## Section 1: Erdős Odd Central Binomial Divisibility & `ϑ(M) ≤ M log 4` -/

/-- For every `m ≥ 1`, `Nat.choose (2 * m + 1) m ≤ 4 ^ m` via `Nat.choose (2m+1) m = Nat.choose (2m+1) (m+1)`. -/
theorem umou_central_odd_choose_le_four_pow (m : ℕ) :
    Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  have h_sub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    omega
  have h_le_sum :
      ({m, m + 1} : Finset ℕ).sum (Nat.choose (2 * m + 1)) ≤
        (Finset.range (2 * m + 2)).sum (Nat.choose (2 * m + 1)) := by
    apply Finset.sum_le_sum_of_subset h_sub
  rw [Finset.sum_pair (by omega : m ≠ m + 1), Nat.sum_range_choose (2 * m + 1)] at h_le_sum
  have h_symm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    have h1 := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
    have h_diff : 2 * m + 1 - m = m + 1 := by omega
    rw [h_diff] at h1
    exact h1
  have h_pow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    calc
      2 ^ (2 * m + 1) = 2 ^ (2 * m) * 2 := by rw [pow_succ]
      _ = (2 ^ 2) ^ m * 2 := by rw [pow_mul]
      _ = 2 * 4 ^ m := by ring
  rw [h_symm, h_pow] at h_le_sum
  omega

/-- Elementary kernel proof that if a prime `p` divides `K!`, then `p ≤ K`. -/
theorem umou_prime_le_of_dvd_factorial (p : ℕ) (hp : Nat.Prime p) :
    ∀ K : ℕ, p ∣ K.factorial → p ≤ K
  | 0, hd => by
    rw [Nat.factorial_zero] at hd
    exact False.elim (hp.ne_one (Nat.dvd_one.mp hd))
  | K + 1, hd => by
    rw [Nat.factorial_succ] at hd
    rcases hp.dvd_mul.mp hd with hd_head | hd_tail
    · exact Nat.le_of_dvd (by omega) hd_head
    · exact le_trans (umou_prime_le_of_dvd_factorial p hp K hd_tail) (by omega)

/-- Elementary kernel proof that if `1 ≤ p ≤ K`, then `p ∣ K!`. -/
theorem umou_dvd_factorial_of_le (p : ℕ) (hp1 : 1 ≤ p) :
    ∀ K : ℕ, p ≤ K → p ∣ K.factorial
  | 0, hle => by omega
  | K + 1, hle => by
    rw [Nat.factorial_succ]
    by_cases heq : p = K + 1
    · subst heq
      exact dvd_mul_right (K + 1) K.factorial
    · exact dvd_mul_of_dvd_right (umou_dvd_factorial_of_le p hp1 K (by omega)) (K + 1)

/-- If a prime `p` divides `S.prod id` where every `q ∈ S` is prime, then `p ∈ S`. -/
theorem umou_prime_mem_of_dvd_prime_prod (p : ℕ) (hp : Nat.Prime p) :
    ∀ (S : Finset ℕ), (∀ q ∈ S, Nat.Prime q) → p ∣ S.prod id → p ∈ S := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _hS hd
    simp at hd
    exact False.elim (hp.ne_one hd)
  | @insert q s hq_not_in ih =>
    intro hS hd
    rw [Finset.prod_insert hq_not_in] at hd
    rcases hp.dvd_mul.mp hd with hd_q | hd_s
    · have hq_prime : Nat.Prime q := hS q (Finset.mem_insert_self q s)
      rcases (Nat.dvd_prime hq_prime).mp hd_q with h1 | heq
      · exact False.elim (hp.ne_one h1)
      · subst heq
        exact Finset.mem_insert_self p s
    · have h_mem_s := ih (fun r hr => hS r (Finset.mem_insert_of_mem hr)) hd_s
      exact Finset.mem_insert_of_mem h_mem_s

/-- Product of any `Finset` of distinct primes dividing `C` divides `C`. -/
theorem umou_prime_finset_prod_dvd (C : ℕ) :
    ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, p ∣ C) → S.prod id ∣ C := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _hP _hD
    simp
  | @insert p s hp_not_in ih =>
    intro hP hD
    rw [Finset.prod_insert hp_not_in]
    have hp_prime : Nat.Prime p := hP p (Finset.mem_insert_self p s)
    have hs_primes : ∀ q ∈ s, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have h_not_dvd_s : ¬ (p ∣ s.prod id) :=
      fun hd => hp_not_in (umou_prime_mem_of_dvd_prime_prod p hp_prime s hs_primes hd)
    have h_cop : Nat.Coprime p (s.prod id) := hp_prime.coprime_iff_not_dvd.mpr h_not_dvd_s
    exact h_cop.mul_dvd_of_dvd_of_dvd
      (hD p (Finset.mem_insert_self p s))
      (ih hs_primes (fun q hq => hD q (Finset.mem_insert_of_mem hq)))

/-- Any `Finset` product of positive natural numbers (`≥ 1`) is `≥ 1`. -/
theorem umou_finset_nat_prod_pos :
    ∀ (S : Finset ℕ) (f : ℕ → ℕ), (∀ x ∈ S, 1 ≤ f x) → 1 ≤ S.prod f := by
  intro S f
  induction S using Finset.induction_on with
  | empty =>
    intro _hf
    simp
  | @insert x s hx_not ih =>
    intro hf
    rw [Finset.prod_insert hx_not]
    exact Nat.mul_le_mul
      (hf x (Finset.mem_insert_self x s))
      (ih (fun y hy => hf y (Finset.mem_insert_of_mem hy)))

/-- Logarithm of a positive natural product over a `Finset` equals the sum of logarithms. -/
theorem umou_real_log_nat_prod :
    ∀ (S : Finset ℕ) (f : ℕ → ℕ), (∀ x ∈ S, 1 ≤ f x) →
      S.sum (fun x => Real.log ((f x : ℕ) : ℝ)) = Real.log ((S.prod f : ℕ) : ℝ) := by
  intro S f
  induction S using Finset.induction_on with
  | empty =>
    intro _hf
    simp
  | @insert x s hx_not_in ih =>
    intro hf
    rw [Finset.sum_insert hx_not_in, Finset.prod_insert hx_not_in]
    have hfx_pos : 1 ≤ f x := hf x (Finset.mem_insert_self x s)
    have hs_pos : 1 ≤ s.prod f := by
      have h_all : ∀ y ∈ s, 1 ≤ f y := fun y hy => hf y (Finset.mem_insert_of_mem hy)
      clear ih hf hx_not_in
      induction s using Finset.induction_on with
      | empty => simp
      | @insert y t hy_not ih_t =>
        rw [Finset.prod_insert hy_not]
        have hy1 : 1 ≤ f y := h_all y (Finset.mem_insert_self y t)
        have ht1 : 1 ≤ t.prod f := ih_t (fun z hz => h_all z (Finset.mem_insert_of_mem hz))
        exact Nat.mul_le_mul hy1 ht1
    have hfx_ne0 : ((f x : ℕ) : ℝ) ≠ 0 := by
      have h1 : (0 : ℝ) < ((f x : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < f x)
      exact ne_of_gt h1
    have hs_ne0 : ((s.prod f : ℕ) : ℝ) ≠ 0 := by
      have h1 : (0 : ℝ) < ((s.prod f : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s.prod f)
      exact ne_of_gt h1
    rw [ih (fun y hy => hf y (Finset.mem_insert_of_mem hy)), Nat.cast_mul,
      Real.log_mul hfx_ne0 hs_ne0]

/-- Key Erdős central binomial Chebyshev step: `ϑ(2m + 1) ≤ ϑ(m + 1) + m log 4`. -/
theorem umou_chebyshev_theta_odd_step (m : ℕ) :
    umouChebyshevTheta (2 * m + 1) ≤ umouChebyshevTheta (m + 1) + (m : ℝ) * Real.log 4 := by
  set P_low : Finset ℕ := (Finset.Icc 1 (m + 1)).filter Nat.Prime
  set P_mid : Finset ℕ := (Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime
  have h_union : P_low ∪ P_mid = (Finset.Icc 1 (2 * m + 1)).filter Nat.Prime := by
    ext p
    simp only [P_low, P_mid, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, by omega⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ m + 1
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
  have h_disj : Disjoint P_low P_mid := by
    apply Finset.disjoint_left.mpr
    intro p hp1 hp2
    simp only [P_low, P_mid, Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
    omega
  have h_split :
      umouChebyshevTheta (2 * m + 1) =
        umouChebyshevTheta (m + 1) + P_mid.sum (fun p => Real.log (p : ℝ)) := by
    unfold umouChebyshevTheta
    rw [← h_union, Finset.sum_union h_disj]
  rw [h_split]
  have h_dvd_choose : ∀ p ∈ P_mid, p ∣ Nat.choose (2 * m + 1) m := by
    intro p hp_mem
    simp only [P_mid, Finset.mem_filter, Finset.mem_Icc] at hp_mem
    rcases hp_mem with ⟨⟨hp_lo, hp_hi⟩, hp_prime⟩
    have h_dvd_top : p ∣ (2 * m + 1).factorial :=
      umou_dvd_factorial_of_le p (by omega) (2 * m + 1) hp_hi
    have h_id := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
    have h_sub : 2 * m + 1 - m = m + 1 := by omega
    rw [h_sub] at h_id
    rw [← h_id] at h_dvd_top
    rcases hp_prime.dvd_mul.mp h_dvd_top with hd_left | hd_m1
    · rcases hp_prime.dvd_mul.mp hd_left with hd_c | hd_m
      · exact hd_c
      · exfalso
        have hle := umou_prime_le_of_dvd_factorial p hp_prime m hd_m
        omega
    · exfalso
      have hle := umou_prime_le_of_dvd_factorial p hp_prime (m + 1) hd_m1
      omega
  have h_prod_dvd : P_mid.prod id ∣ Nat.choose (2 * m + 1) m :=
    umou_prime_finset_prod_dvd (Nat.choose (2 * m + 1) m) P_mid
      (fun p hp => (Finset.mem_filter.mp hp).2) h_dvd_choose
  have h_choose_pos : 0 < Nat.choose (2 * m + 1) m := by
    have h_id := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
    have h_fac_pos : 0 < (2 * m + 1).factorial := Nat.factorial_pos (2 * m + 1)
    by_contra h_not_pos
    have h0 : Nat.choose (2 * m + 1) m = 0 := by omega
    rw [h0, zero_mul, zero_mul] at h_id
    omega
  have h_prod_le_4m : P_mid.prod id ≤ 4 ^ m :=
    le_trans (Nat.le_of_dvd h_choose_pos h_prod_dvd) (umou_central_odd_choose_le_four_pow m)
  have h_prod_ge1 : 1 ≤ P_mid.prod id :=
    umou_finset_nat_prod_pos P_mid id (fun p hp =>
      le_trans (by decide : 1 ≤ 2) (Finset.mem_filter.mp hp).2.two_le)
  have h_log_sum :
      P_mid.sum (fun p => Real.log (p : ℝ)) = Real.log ((P_mid.prod id : ℕ) : ℝ) := by
    exact umou_real_log_nat_prod P_mid id (fun p hp => by
      have hp_p := (Finset.mem_filter.mp hp).2
      dsimp [id]
      exact le_trans (by decide : 1 ≤ 2) hp_p.two_le)
  have h_log_le : Real.log ((P_mid.prod id : ℕ) : ℝ) ≤ (m : ℝ) * Real.log 4 := by
    have h_pos : (0 : ℝ) < ((P_mid.prod id : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < P_mid.prod id)
    have h_le_real : ((P_mid.prod id : ℕ) : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := by
      exact_mod_cast h_prod_le_4m
    calc
      Real.log ((P_mid.prod id : ℕ) : ℝ) ≤ Real.log ((4 ^ m : ℕ) : ℝ) :=
        Real.log_le_log h_pos h_le_real
      _ = (m : ℝ) * Real.log 4 := by
        push_cast
        rw [Real.log_pow]
  linarith

/-- Theorem 43.1 (`umou_chebyshev_theta_le_mul_log_four`):
    Unconditional from-scratch Lean 4.36 kernel proof of Erdős's Chebyshev upper bound
    `ϑ(M) ≤ (M - 1) log 4` (for `M ≥ 1`) and `ϑ(M) ≤ M log 4` (for all `M : ℕ`). -/
theorem umou_chebyshev_theta_le_mul_log_four :
    (∀ M : ℕ, 1 ≤ M → umouChebyshevTheta M ≤ ((M - 1 : ℕ) : ℝ) * Real.log 4) ∧
    (∀ M : ℕ, umouChebyshevTheta M ≤ (M : ℝ) * Real.log 4) := by
  have h_log4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h_strong : ∀ M : ℕ, 1 ≤ M → umouChebyshevTheta M ≤ ((M - 1 : ℕ) : ℝ) * Real.log 4 := by
    intro M
    induction M using Nat.strong_induction_on with
    | ind M ih =>
      intro hM1
      by_cases hM_eq1 : M = 1
      · subst hM_eq1
        have h_emp : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by decide
        unfold umouChebyshevTheta
        rw [h_emp]
        simp
      · by_cases hM_eq2 : M = 2
        · subst hM_eq2
          have h_two : (Finset.Icc 1 2).filter Nat.Prime = ({2} : Finset ℕ) := by decide
          unfold umouChebyshevTheta
          rw [h_two, Finset.sum_singleton]
          have h_l4 : Real.log 4 = 2 * Real.log 2 := by
            have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            rw [h4, Real.log_pow]
            norm_num
          have h_l2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          norm_num
          linarith
        · have hM_ge3 : 3 ≤ M := by omega
          by_cases h_even : M % 2 = 0
          · set m : ℕ := M / 2
            have hM_2m : M = 2 * m := by omega
            have hm_ge2 : 2 ≤ m := by omega
            have h_not_p : ¬ Nat.Prime M := by
              intro hpM
              have hd2 : 2 ∣ M := by rw [hM_2m]; exact dvd_mul_right 2 m
              rcases (Nat.dvd_prime hpM).mp hd2 with h1 | h2
              · omega
              · omega
            have h_icc :
                Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
              ext x
              simp only [Finset.mem_Icc, Finset.mem_insert]
              omega
            have h_theta_eq : umouChebyshevTheta M = umouChebyshevTheta (M - 1) := by
              unfold umouChebyshevTheta
              rw [h_icc, Finset.filter_insert]
              simp [h_not_p]
            have h_ih := ih (M - 1) (by omega) (by omega)
            have h_mono_m : ((M - 1 - 1 : ℕ) : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : M - 1 - 1 ≤ M - 1)
            rw [h_theta_eq]
            exact le_trans h_ih (mul_le_mul_of_nonneg_right h_mono_m h_log4_nonneg)
          · set m : ℕ := M / 2
            have hM_odd : M = 2 * m + 1 := by omega
            have hm_ge1 : 1 ≤ m := by omega
            have h_step := umou_chebyshev_theta_odd_step m
            have h_ih := ih (m + 1) (by omega) (by omega)
            have h_sub1 : m + 1 - 1 = m := by omega
            have h_subM : M - 1 = 2 * m := by omega
            rw [h_sub1] at h_ih
            rw [hM_odd]
            calc
              umouChebyshevTheta (2 * m + 1)
                ≤ umouChebyshevTheta (m + 1) + (m : ℝ) * Real.log 4 := h_step
              _ ≤ (m : ℝ) * Real.log 4 + (m : ℝ) * Real.log 4 := by linarith
              _ = (((2 * m + 1) - 1 : ℕ) : ℝ) * Real.log 4 := by
                have h_2m : (2 * m + 1) - 1 = 2 * m := by omega
                rw [h_2m]
                push_cast
                ring
  refine ⟨h_strong, ?_⟩
  intro M
  by_cases hM0 : M = 0
  · subst hM0
    have h_emp : (Finset.Icc 1 0).filter Nat.Prime = ∅ := by decide
    unfold umouChebyshevTheta
    rw [h_emp]
    simp
  · have hM1 : 1 ≤ M := by omega
    have h1 := h_strong M hM1
    have h_le : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : M - 1 ≤ M)
    exact le_trans h1 (mul_le_mul_of_nonneg_right h_le h_log4_nonneg)

/-! ## Section 2: Rational Kernel Bound `log 2 < 7 / 10` & Asymptotic Tail `2n ≥ 5^8 = 390625` -/

/-- Unconditional kernel proof of `0 < log 2`, `log 2 < 7 / 10`, and `log 4 < 7 / 5`
    from `(407 / 400)^40 > 2` and `1 + 7/400 ≤ exp(7/400)`. -/
theorem umou_log_two_lt_seven_tenths :
    0 < Real.log 2 ∧
    Real.log 2 < (7 / 10 : ℝ) ∧
    Real.log 4 < (7 / 5 : ℝ) := by
  have h_l2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_base : (407 / 400 : ℝ) ≤ Real.exp (7 / 400 : ℝ) := by
    have h1 := Real.add_one_le_exp (7 / 400 : ℝ)
    linarith
  have h_pow : ((407 / 400 : ℝ)) ^ 40 ≤ (Real.exp (7 / 400 : ℝ)) ^ 40 :=
    pow_le_pow_left₀ (by norm_num) h_base 40
  have h_exp_eq : (Real.exp (7 / 400 : ℝ)) ^ 40 = Real.exp (7 / 10 : ℝ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have h_gt2 : (2 : ℝ) < ((407 / 400 : ℝ)) ^ 40 := by norm_num
  have h_two_lt_exp : (2 : ℝ) < Real.exp (7 / 10 : ℝ) := by
    rw [← h_exp_eq]
    exact lt_of_lt_of_le h_gt2 h_pow
  have h_l2_lt : Real.log 2 < (7 / 10 : ℝ) := by
    have h1 := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h_two_lt_exp
    rwa [Real.log_exp] at h1
  have h_l4_eq : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  exact ⟨h_l2_pos, h_l2_lt, by linarith⟩

/-- Monotonicity of `umouChebyshevTheta` in `M`. -/
theorem umou_chebyshev_theta_mono {M1 M2 : ℕ} (h : M1 ≤ M2) :
    umouChebyshevTheta M1 ≤ umouChebyshevTheta M2 := by
  unfold umouChebyshevTheta
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 h⟩, hp.2⟩
  · intro p hp _hnot
    have hp_prime := (Finset.mem_filter.mp hp).2
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (le_trans (by decide : 1 ≤ 2) hp_prime.two_le)
    exact Real.log_nonneg hp1

/-- Three-tier Chebyshev decomposition of `umouProperPrimePowerSum N`:
    splitting `a = 2`, `a = 3`, and `a ≥ 4` gives for all `N ≥ 1` and `v = ((N^{1/2})^{1/2})^{1/2}` (`v^8 = N`):
    `umouProperPrimePowerSum N ≤ (7 / 5) * (v ^ 4 + v ^ 3) + 2 * v ^ 2 * log N`. -/
theorem umou_proper_prime_power_sum_three_tier_chebyshev (N : ℕ) (hN : 1 ≤ N) :
    let v := Real.sqrt (Real.sqrt (Real.sqrt (N : ℝ)))
    umouProperPrimePowerSum N ≤
      (7 / 5 : ℝ) * (v ^ 4 + v ^ 3) + 2 * (v ^ 2) * Real.log (N : ℝ) := by
  dsimp only
  have hN_ne0 : N ≠ 0 := by omega
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have h_logN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1_real
  rcases umou_log_two_lt_seven_tenths with ⟨h_l2_pos, _h_l2_lt, h_l4_lt⟩
  have h_l4_eq : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  set sN : ℝ := Real.sqrt (N : ℝ)
  set u : ℝ := Real.sqrt sN
  set v : ℝ := Real.sqrt u
  have hsN_pos : 0 < sN := Real.sqrt_pos.mpr hN_pos
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hsN_pos
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hu_pos
  have hv2 : v ^ 2 = u := Real.sq_sqrt (le_of_lt hu_pos)
  have hu2 : u ^ 2 = sN := Real.sq_sqrt (le_of_lt hsN_pos)
  have hsN2 : sN ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hN_pos)
  have hv4 : v ^ 4 = sN := by calc v ^ 4 = (v ^ 2) ^ 2 := by ring
    _ = sN := by rw [hv2, hu2]
  have hv8 : v ^ 8 = (N : ℝ) := by calc v ^ 8 = (v ^ 4) ^ 2 := by ring
    _ = (N : ℝ) := by rw [hv4, hsN2]
  have hv_ge1 : (1 : ℝ) ≤ v := by
    by_contra h_lt1
    have hlt : v < 1 := lt_of_not_ge h_lt1
    have hv2_lt : v ^ 2 < 1 := by nlinarith
    have hv4_lt : v ^ 4 < 1 := by nlinarith
    have hv8_lt : v ^ 8 < 1 := by nlinarith
    linarith
  rcases umou_proper_prime_power_weight_properties with ⟨h_zero_on_p, _h_pp_nonneg, _h_upper⟩
  set P : Finset ℕ := (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime
  let S : ℕ → Finset ℕ := fun p => (Finset.Icc 2 (Nat.log p N)).image (fun a => p ^ a)
  have h_disj : (P : Set ℕ).PairwiseDisjoint S := by
    intro p1 hp1 p2 hp2 hne
    rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
    apply Finset.disjoint_left.mpr
    intro k hk1 hk2
    dsimp [S] at hk1 hk2
    rw [Finset.mem_image] at hk1 hk2
    rcases hk1 with ⟨a1, ha1_mem, ha1_eq⟩
    rcases hk2 with ⟨a2, _ha2_mem, ha2_eq⟩
    rw [Finset.mem_Icc] at ha1_mem
    have ha1_ne0 : a1 ≠ 0 := by omega
    have h_dvd1 : p1 ∣ p1 ^ a1 := dvd_pow_self p1 ha1_ne0
    have h_dvd2 : p1 ∣ p2 ^ a2 := by rw [ha1_eq, ← ha2_eq] at h_dvd1; exact h_dvd1
    rcases (Nat.dvd_prime hp2.2).mp (hp1.2.dvd_of_dvd_pow h_dvd2) with h1 | heq
    · exact hp1.2.ne_one h1
    · exact hne heq
  have h_sub_range : P.biUnion S ⊆ Finset.range (N + 1) := by
    intro k hk
    rw [Finset.mem_biUnion] at hk
    rcases hk with ⟨p, _hp, hkS⟩
    dsimp [S] at hkS
    rw [Finset.mem_image] at hkS
    rcases hkS with ⟨a, ha_mem, rfl⟩
    rw [Finset.mem_Icc] at ha_mem
    rw [Finset.mem_range]
    have h_le := Nat.pow_le_of_le_log hN_ne0 ha_mem.2
    omega
  have h_zero_outside :
      ∀ k ∈ Finset.range (N + 1), k ∉ P.biUnion S → umouProperPrimePowerWeight k = 0 := by
    intro k hk_range hk_not_in
    have hk_le : k ≤ N := by rw [Finset.mem_range] at hk_range; omega
    by_cases h_prime : Nat.Prime k
    · exact h_zero_on_p k h_prime
    · by_cases h_pp : IsPrimePow k
      · exfalso
        rcases (isPrimePow_nat_iff k).mp h_pp with ⟨p, a, hp, _ha_pos, hpa_eq⟩
        have ha_ge2 : 2 ≤ a := by
          by_cases ha1 : a = 1
          · exfalso; subst ha1; simp at hpa_eq; exact h_prime (hpa_eq ▸ hp)
          · omega
        have hp_sq_le : p * p ≤ N := by
          calc p * p = p ^ 2 := by ring
            _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha_ge2
            _ = k := hpa_eq
            _ ≤ N := hk_le
        have hp_in_P : p ∈ P :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_sqrt.mpr hp_sq_le⟩, hp⟩
        have ha_le_log : a ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt (hpa_eq.symm ▸ hk_le)
        exact hk_not_in (Finset.mem_biUnion.mpr ⟨p, hp_in_P,
          Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha_ge2, ha_le_log⟩, hpa_eq⟩⟩)
      · unfold umouProperPrimePowerWeight
        simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h_pp, umouPrimeLogWeight, h_prime]
  -- Split each prime's exponent count `Nat.log p N - 1` into `a=2`, `a=3`, and `4 ≤ a ≤ Nat.log p N`
  have h_per_prime :
      ∀ p ∈ P,
        (S p).sum umouProperPrimePowerWeight ≤
          Real.log (p : ℝ) +
          (if p ≤ Nat.floor (v ^ 3) then Real.log (p : ℝ) else 0) +
          (if p ≤ Nat.floor (v ^ 2) then (Real.log (N : ℝ) / Real.log 2) * Real.log (p : ℝ) else 0) := by
    intro p hp_mem
    have hp_filt := Finset.mem_filter.mp hp_mem
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp_filt.1).1
    have hp_prime : Nat.Prime p := hp_filt.2
    have h_logp_nonneg : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have h_inj : Set.InjOn (fun a : ℕ => p ^ a) ↑(Finset.Icc 2 (Nat.log p N)) :=
      (Nat.pow_right_injective hp2).injOn
    dsimp [S]
    rw [Finset.sum_image h_inj]
    have h_term_le :
        (Finset.Icc 2 (Nat.log p N)).sum (fun a => umouProperPrimePowerWeight (p ^ a)) ≤
          ((Finset.Icc 2 (Nat.log p N)).card : ℝ) * Real.log (p : ℝ) := by
      calc
        (Finset.Icc 2 (Nat.log p N)).sum (fun a => umouProperPrimePowerWeight (p ^ a))
          ≤ (Finset.Icc 2 (Nat.log p N)).sum (fun _a => Real.log (p : ℝ)) := by
            apply Finset.sum_le_sum
            intro a ha_mem
            have ha_ne0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha_mem).1; omega
            unfold umouProperPrimePowerWeight
            have h_pl_nonneg : 0 ≤ umouPrimeLogWeight (p ^ a) := by
              unfold umouPrimeLogWeight
              split_ifs with hpa_p
              · exact Real.log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hpa_p.two_le))
              · exact le_rfl
            rw [ArithmeticFunction.vonMangoldt_apply_pow ha_ne0,
              ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
            linarith
        _ = ((Finset.Icc 2 (Nat.log p N)).card : ℝ) * Real.log (p : ℝ) := by simp
    set L : ℕ := Nat.log p N
    have h_card_eq : (Finset.Icc 2 L).card = L + 1 - 2 := Nat.card_Icc 2 L
    by_cases hL2 : L ≤ 2
    · have hc_le1 : ((Finset.Icc 2 L).card : ℝ) ≤ 1 := by
        rw [h_card_eq]
        exact_mod_cast (by omega : L + 1 - 2 ≤ 1)
      have h1 : ((Finset.Icc 2 L).card : ℝ) * Real.log (p : ℝ) ≤ Real.log (p : ℝ) := by nlinarith
      have h_t2 : 0 ≤ (if p ≤ Nat.floor (v ^ 3) then Real.log (p : ℝ) else 0) := by
        split_ifs <;> linarith
      have h_t3 : 0 ≤ (if p ≤ Nat.floor (v ^ 2) then (Real.log (N : ℝ) / Real.log 2) * Real.log (p : ℝ) else 0) := by
        have hq_nonneg : 0 ≤ Real.log (N : ℝ) / Real.log 2 :=
          div_nonneg h_logN_nonneg (le_of_lt h_l2_pos)
        split_ifs
        · exact mul_nonneg hq_nonneg h_logp_nonneg
        · exact le_rfl
      linarith
    · by_cases hL3 : L = 3
      · have hp3_le_N : p ^ 3 ≤ N := by
          have h1 : 3 ≤ L := by omega
          exact Nat.pow_le_of_le_log hN_ne0 h1
        have hp_le_v3 : (p : ℝ) ≤ v ^ 3 := by
          have hp3_real : (p : ℝ) ^ 3 ≤ (N : ℝ) := by exact_mod_cast hp3_le_N
          have hv8_le_v9 : v ^ 8 ≤ (v ^ 3) ^ 3 := by
            have hv8_nonneg : 0 ≤ v ^ 8 := by positivity
            calc v ^ 8 = 1 * v ^ 8 := by ring
              _ ≤ v * v ^ 8 := mul_le_mul_of_nonneg_right hv_ge1 hv8_nonneg
              _ = (v ^ 3) ^ 3 := by ring
          have hp3_v9 : (p : ℝ) ^ 3 ≤ (v ^ 3) ^ 3 := by linarith
          by_contra h_gt
          have hlt : v ^ 3 < (p : ℝ) := lt_of_not_ge h_gt
          have hv3_nonneg : 0 ≤ v ^ 3 := by positivity
          have hsq : (v ^ 3) ^ 2 < (p : ℝ) ^ 2 := by nlinarith
          nlinarith
        have hp_floor_v3 : p ≤ Nat.floor (v ^ 3) := Nat.le_floor hp_le_v3
        have hc_eq2 : ((Finset.Icc 2 L).card : ℝ) = 2 := by
          rw [h_card_eq, hL3]
          norm_num
        have h_t3 : 0 ≤ (if p ≤ Nat.floor (v ^ 2) then (Real.log (N : ℝ) / Real.log 2) * Real.log (p : ℝ) else 0) := by
          have hq_nonneg : 0 ≤ Real.log (N : ℝ) / Real.log 2 :=
            div_nonneg h_logN_nonneg (le_of_lt h_l2_pos)
          split_ifs
          · exact mul_nonneg hq_nonneg h_logp_nonneg
          · exact le_rfl
        simp only [hp_floor_v3, ↓reduceIte]
        rw [hc_eq2] at h_term_le
        linarith
      · have hL4 : 4 ≤ L := by omega
        have hp4_le_N : p ^ 4 ≤ N := Nat.pow_le_of_le_log hN_ne0 hL4
        have hp_le_v2 : (p : ℝ) ≤ v ^ 2 := by
          have hp4_real : (p : ℝ) ^ 4 ≤ (v ^ 2) ^ 4 := by
            have h1 : (p : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hp4_le_N
            have h2 : (v ^ 2) ^ 4 = v ^ 8 := by ring
            linarith
          by_contra h_gt
          have hlt : v ^ 2 < (p : ℝ) := lt_of_not_ge h_gt
          have hv2_nonneg : 0 ≤ v ^ 2 := by positivity
          have hsq : (v ^ 2) ^ 2 < (p : ℝ) ^ 2 := by nlinarith
          nlinarith
        have hp_floor_v2 : p ≤ Nat.floor (v ^ 2) := Nat.le_floor hp_le_v2
        have hp_le_v3 : (p : ℝ) ≤ v ^ 3 := by
          have hv2_le_v3 : v ^ 2 ≤ v ^ 3 := by
            have hv2_nonneg : 0 ≤ v ^ 2 := by positivity
            calc v ^ 2 = 1 * v ^ 2 := by ring
              _ ≤ v * v ^ 2 := mul_le_mul_of_nonneg_right hv_ge1 hv2_nonneg
              _ = v ^ 3 := by ring
          linarith
        have hp_floor_v3 : p ≤ Nat.floor (v ^ 3) := Nat.le_floor hp_le_v3
        have h_2L_le_N : 2 ^ L ≤ N := by
          calc 2 ^ L ≤ p ^ L := Nat.pow_le_pow_left hp2 L
            _ ≤ N := Nat.pow_le_of_le_log hN_ne0 (le_refl L)
        have hL_le_div : ((L - 3 : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
          have h_2L_real : ((2 : ℝ) ^ L) ≤ (N : ℝ) := by exact_mod_cast h_2L_le_N
          have h_log_2L : (L : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
            have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ L) h_2L_real
            rwa [Real.log_pow] at h1
          have hL_div : (L : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
            (le_div_iff₀ h_l2_pos).mpr h_log_2L
          have h_sub_le : ((L - 3 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : L - 3 ≤ L)
          exact le_trans h_sub_le hL_div
        have hc_split : ((Finset.Icc 2 L).card : ℝ) = 2 + ((L - 3 : ℕ) : ℝ) := by
          have h_nat : (Finset.Icc 2 L).card = 2 + (L - 3) := by rw [h_card_eq]; omega
          exact_mod_cast h_nat
        simp only [hp_floor_v3, hp_floor_v2, ↓reduceIte]
        have h_mul_div :
            ((L - 3 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
              (Real.log (N : ℝ) / Real.log 2) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hL_le_div h_logp_nonneg
        rw [hc_split] at h_term_le
        linarith
  -- Sum over `p ∈ P` and bound each tier by `umouChebyshevTheta`
  have h_P_eq_theta : P.sum (fun p => Real.log (p : ℝ)) = umouChebyshevTheta (Nat.sqrt N) := by
    unfold umouChebyshevTheta
    congr 1
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp2, hps⟩, hp⟩
      exact ⟨⟨by omega, hps⟩, hp⟩
    · rintro ⟨⟨_hp1, hps⟩, hp⟩
      exact ⟨⟨hp.two_le, hps⟩, hp⟩
  have h_tier3_le :
      P.sum (fun p => if p ≤ Nat.floor (v ^ 3) then Real.log (p : ℝ) else 0) ≤
        umouChebyshevTheta (Nat.floor (v ^ 3)) := by
    rw [← Finset.sum_filter]
    unfold umouChebyshevTheta
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨by omega, hp.2⟩, hp.1.2⟩
    · intro p hp _hnot
      have hp_p := (Finset.mem_filter.mp hp).2
      exact Real.log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hp_p.two_le))
  have h_tier4_le :
      P.sum (fun p => if p ≤ Nat.floor (v ^ 2) then
        (Real.log (N : ℝ) / Real.log 2) * Real.log (p : ℝ) else 0) ≤
        (Real.log (N : ℝ) / Real.log 2) * umouChebyshevTheta (Nat.floor (v ^ 2)) := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg h_logN_nonneg (le_of_lt h_l2_pos))
    unfold umouChebyshevTheta
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨by omega, hp.2⟩, hp.1.2⟩
    · intro p hp _hnot
      have hp_p := (Finset.mem_filter.mp hp).2
      exact Real.log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hp_p.two_le))
  have h_sqrt_le_v4 : (Nat.sqrt N : ℝ) ≤ v ^ 4 := by
    rw [hv4]
    apply Real.le_sqrt_of_sq_le
    have h1 : (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.sqrt_le N)
    nlinarith
  have h_fl_v3 : (Nat.floor (v ^ 3) : ℝ) ≤ v ^ 3 := Nat.floor_le (by positivity)
  have h_fl_v2 : (Nat.floor (v ^ 2) : ℝ) ≤ v ^ 2 := Nat.floor_le (by positivity)
  have h_l4_nonneg : 0 ≤ Real.log 4 := by linarith
  have h_th1 : umouChebyshevTheta (Nat.sqrt N) ≤ (v ^ 4) * Real.log 4 :=
    le_trans (umou_chebyshev_theta_le_mul_log_four.2 (Nat.sqrt N))
      (mul_le_mul_of_nonneg_right h_sqrt_le_v4 h_l4_nonneg)
  have h_th2 : umouChebyshevTheta (Nat.floor (v ^ 3)) ≤ (v ^ 3) * Real.log 4 :=
    le_trans (umou_chebyshev_theta_le_mul_log_four.2 (Nat.floor (v ^ 3)))
      (mul_le_mul_of_nonneg_right h_fl_v3 h_l4_nonneg)
  have h_th3 :
      (Real.log (N : ℝ) / Real.log 2) * umouChebyshevTheta (Nat.floor (v ^ 2)) ≤
        2 * (v ^ 2) * Real.log (N : ℝ) := by
    have h_c2 : umouChebyshevTheta (Nat.floor (v ^ 2)) ≤ (v ^ 2) * (2 * Real.log 2) := by
      rw [← h_l4_eq]
      exact le_trans (umou_chebyshev_theta_le_mul_log_four.2 (Nat.floor (v ^ 2)))
        (mul_le_mul_of_nonneg_right h_fl_v2 h_l4_nonneg)
    have h_mul := mul_le_mul_of_nonneg_left h_c2 (div_nonneg h_logN_nonneg (le_of_lt h_l2_pos))
    have h_cancel :
        (Real.log (N : ℝ) / Real.log 2) * ((v ^ 2) * (2 * Real.log 2)) =
          2 * (v ^ 2) * Real.log (N : ℝ) := by
      field_simp [ne_of_gt h_l2_pos]
    linarith
  unfold umouProperPrimePowerSum
  rw [← Finset.sum_subset h_sub_range h_zero_outside, Finset.sum_biUnion h_disj]
  have h_sum_per :
      P.sum (fun p => (S p).sum umouProperPrimePowerWeight) ≤
        P.sum (fun p => Real.log (p : ℝ)) +
        P.sum (fun p => if p ≤ Nat.floor (v ^ 3) then Real.log (p : ℝ) else 0) +
        P.sum (fun p => if p ≤ Nat.floor (v ^ 2) then
          (Real.log (N : ℝ) / Real.log 2) * Real.log (p : ℝ) else 0) := by
    have h1 :
        P.sum (fun p => (S p).sum umouProperPrimePowerWeight) ≤
          P.sum (fun p =>
            Real.log (p : ℝ) +
            (if p ≤ Nat.floor (v ^ 3) then Real.log (p : ℝ) else 0) +
            (if p ≤ Nat.floor (v ^ 2) then
              (Real.log (N : ℝ) / Real.log 2) * Real.log (p : ℝ) else 0)) :=
      Finset.sum_le_sum h_per_prime
    simpa only [Finset.sum_add_distrib] using h1
  have h_v43_pos : 0 ≤ v ^ 4 + v ^ 3 := by positivity
  nlinarith

/-- Theorem 43.2 (`umou_chebyshev_asymptotic_prime_power_bound_from_390625`):
    For all `2n ≥ 5^8 = 390625`, the Erdős-Chebyshev 3-tier bound unconditionally yields
    `umouPrimePowerPairError n ≤ (1 / 6) * (2n)` (and hence `≤ (1 / 4) * (2n)`). -/
theorem umou_chebyshev_asymptotic_prime_power_bound_from_390625
    (n : ℕ) (hn : umouChebyshevPolyThreshold ≤ 2 * n) :
    2 * Real.log (2 * n : ℝ) * umouProperPrimePowerSum (2 * n) ≤ (1 / 6 : ℝ) * (2 * n : ℝ) ∧
    umouPrimePowerPairError n ≤ (1 / 6 : ℝ) * (2 * n : ℝ) := by
  unfold umouChebyshevPolyThreshold at hn
  have hn1 : 1 ≤ n := by omega
  have h2n_ge1 : 1 ≤ 2 * n := by omega
  set X : ℝ := (2 * n : ℝ)
  have hX_ge : (390625 : ℝ) ≤ X := by dsimp [X]; exact_mod_cast hn
  have hX_pos : 0 < X := by linarith
  have h_logX_nonneg : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  set sX : ℝ := Real.sqrt X
  set u : ℝ := Real.sqrt sX
  set v : ℝ := Real.sqrt u
  have hsX_pos : 0 < sX := Real.sqrt_pos.mpr hX_pos
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hsX_pos
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hu_pos
  have hv2 : v ^ 2 = u := Real.sq_sqrt (le_of_lt hu_pos)
  have hu2 : u ^ 2 = sX := Real.sq_sqrt (le_of_lt hsX_pos)
  have hsX2 : sX ^ 2 = X := Real.sq_sqrt (le_of_lt hX_pos)
  have hv8 : v ^ 8 = X := by
    calc v ^ 8 = ((v ^ 2) ^ 2) ^ 2 := by ring
      _ = X := by rw [hv2, hu2, hsX2]
  have hv_ge5 : (5 : ℝ) ≤ v := by
    have h58 : (390625 : ℝ) ≤ v ^ 8 := by rw [hv8]; exact hX_ge
    by_contra h_lt5
    have hlt : v < 5 := lt_of_not_ge h_lt5
    have hv2_nonneg : 0 ≤ v ^ 2 := by positivity
    have hv2_lt : v ^ 2 < 25 := by nlinarith
    have hv4_nonneg : 0 ≤ v ^ 4 := by positivity
    have hv4_lt : v ^ 4 < 625 := by
      have h1 : (v ^ 2) * (v ^ 2) < 625 := by nlinarith
      have h2 : (v ^ 2) * (v ^ 2) = v ^ 4 := by ring
      linarith
    have hv8_lt : v ^ 8 < 390625 := by
      have h1 : (v ^ 4) * (v ^ 4) < 390625 := by nlinarith
      have h2 : (v ^ 4) * (v ^ 4) = v ^ 8 := by ring
      linarith
    linarith
  have h_log_v : Real.log v ≤ v / 4 + (2 / 5 : ℝ) := by
    have h_exp := Real.add_one_le_exp (Real.log (v / 4))
    rw [Real.exp_log (by positivity : 0 < v / 4),
      Real.log_div (ne_of_gt hv_pos) (by norm_num)] at h_exp
    have h_l4_lt := umou_log_two_lt_seven_tenths.2.2
    linarith
  have h_logX_le : Real.log X ≤ 2 * v + (16 / 5 : ℝ) := by
    have h_lX : Real.log X = 8 * Real.log v := by
      rw [← hv8, Real.log_pow]
      norm_num
    linarith
  have h_pp_tier := umou_proper_prime_power_sum_three_tier_chebyshev (2 * n) h2n_ge1
  have h_cast : ((2 * n : ℕ) : ℝ) = X := by dsimp [X]; push_cast; ring
  rw [h_cast] at h_pp_tier
  have h_pp_nonneg : 0 ≤ umouProperPrimePowerSum (2 * n) := by
    unfold umouProperPrimePowerSum
    exact Finset.sum_nonneg (fun k _hk => umou_proper_prime_power_weight_properties.2.1 k)
  have h_pp_le :
      umouProperPrimePowerSum (2 * n) ≤
        (7 / 5 : ℝ) * (v ^ 4 + v ^ 3) + 2 * (v ^ 2) * (2 * v + (16 / 5 : ℝ)) := by
    have h1 : 2 * (v ^ 2) * Real.log X ≤ 2 * (v ^ 2) * (2 * v + (16 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left h_logX_le (by positivity)
    dsimp [v, u, sX] at h_pp_tier ⊢
    linarith
  have h_prod_le :
      2 * Real.log X * umouProperPrimePowerSum (2 * n) ≤
        2 * (2 * v + (16 / 5 : ℝ)) *
          ((7 / 5 : ℝ) * (v ^ 4 + v ^ 3) + 2 * (v ^ 2) * (2 * v + (16 / 5 : ℝ))) := by
    have hL_pos : 0 ≤ 2 * (2 * v + (16 / 5 : ℝ)) := by positivity
    have h1 : 2 * Real.log X ≤ 2 * (2 * v + (16 / 5 : ℝ)) := by linarith
    exact mul_le_mul h1 h_pp_le h_pp_nonneg hL_pos
  set w : ℝ := v - 5
  have hw_nonneg : 0 ≤ w := by dsimp [w]; linarith
  have hv_w : v = w + 5 := by dsimp [w]; ring
  have h_poly_pos :
      2 * (2 * v + (16 / 5 : ℝ)) *
          ((7 / 5 : ℝ) * (v ^ 4 + v ^ 3) + 2 * (v ^ 2) * (2 * v + (16 / 5 : ℝ))) ≤
        (1 / 6 : ℝ) * X := by
    rw [← hv8, hv_w]
    have h_diff_id :
        (1 / 6 : ℝ) * (w + 5) ^ 8 -
          2 * (2 * (w + 5) + (16 / 5 : ℝ)) *
            ((7 / 5 : ℝ) * ((w + 5) ^ 4 + (w + 5) ^ 3) +
              2 * ((w + 5) ^ 2) * (2 * (w + 5) + (16 / 5 : ℝ))) =
        (119761 / 6 : ℝ) + (996976 / 15 : ℝ) * w + (4529198 / 75 : ℝ) * w ^ 2 +
          (2032148 / 75 : ℝ) * w ^ 3 + (534083 / 75 : ℝ) * w ^ 4 +
          (17416 / 15 : ℝ) * w ^ 5 + (350 / 3 : ℝ) * w ^ 6 +
          (20 / 3 : ℝ) * w ^ 7 + (1 / 6 : ℝ) * w ^ 8 := by
      ring
    have h_rhs_nonneg :
        0 ≤ (119761 / 6 : ℝ) + (996976 / 15 : ℝ) * w + (4529198 / 75 : ℝ) * w ^ 2 +
          (2032148 / 75 : ℝ) * w ^ 3 + (534083 / 75 : ℝ) * w ^ 4 +
          (17416 / 15 : ℝ) * w ^ 5 + (350 / 3 : ℝ) * w ^ 6 +
          (20 / 3 : ℝ) * w ^ 7 + (1 / 6 : ℝ) * w ^ 8 := by
      positivity
    linarith
  have h_main : 2 * Real.log (2 * n : ℝ) * umouProperPrimePowerSum (2 * n) ≤ (1 / 6 : ℝ) * (2 * n : ℝ) :=
    le_trans h_prod_le h_poly_pos
  exact ⟨h_main, le_trans (umou_prime_power_pair_error_le_two_log_mul_proper_sum n hn1).2 h_main⟩

/-! ## Section 3: Monotone Exact Big-Integer Prime-Power Steps Across `[10000, 390625]` -/

/-- All 114 primes `≤ √390625 = 625`. -/
def umouPrimesUpTo625 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317,
   331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
   421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
   509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607,
   613, 617, 619]

def umouClassifyBelow626 (p : ℕ) : Bool :=
  Nat.ble p 1 || decide (p ∈ umouPrimesUpTo625) ||
    smallTrialPrimes101.any (fun d => decide (1 < d ∧ d < p ∧ p % d = 0))

theorem umou_classify_626_c1 : (List.range' 0 160).all umouClassifyBelow626 = true := by decide
theorem umou_classify_626_c2 : (List.range' 160 160).all umouClassifyBelow626 = true := by decide
theorem umou_classify_626_c3 : (List.range' 320 160).all umouClassifyBelow626 = true := by decide
theorem umou_classify_626_c4 : (List.range' 480 146).all umouClassifyBelow626 = true := by decide

theorem umou_prime_le_625_mem_list (p : ℕ) (hp : Nat.Prime p) (hle : p ≤ 625) :
    p ∈ umouPrimesUpTo625 := by
  have h_ok : umouClassifyBelow626 p = true := by
    by_cases h1 : p < 160
    · exact List.all_eq_true.mp umou_classify_626_c1 p (umou_mem_range'_one p 0 160 (Nat.zero_le p) h1)
    · by_cases h2 : p < 320
      · exact List.all_eq_true.mp umou_classify_626_c2 p (umou_mem_range'_one p 160 160 (by omega) h2)
      · by_cases h3 : p < 480
        · exact List.all_eq_true.mp umou_classify_626_c3 p (umou_mem_range'_one p 320 160 (by omega) h3)
        · exact List.all_eq_true.mp umou_classify_626_c4 p (umou_mem_range'_one p 480 146 (by omega) (by omega))
  unfold umouClassifyBelow626 at h_ok
  rw [Bool.or_eq_true, Bool.or_eq_true, Nat.ble_eq, decide_eq_true_eq, List.any_eq_true] at h_ok
  rcases h_ok with (h_le1 | h_in) | ⟨d, _hd_mem, hd_dec⟩
  · exfalso; have := hp.two_le; omega
  · exact h_in
  · exfalso
    rw [decide_eq_true_eq] at hd_dec
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd_dec.2.2) with rfl | rfl <;> omega

theorem umou_primes_625_all_ge2 :
    umouPrimesUpTo625.all (fun p => Nat.ble 2 p) = true := by decide

/-- Exact fuel-bounded counter of proper prime powers `p^2, p^3, ..., p^{1+fuel} ≤ B`. -/
def umouCountPowersAux (p B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, cur =>
    if Nat.ble cur B then 1 + umouCountPowersAux p B fuel (cur * p) else 0

/-- Exact big-integer product `∏_{p ∈ ps} p^{c(p, B)}` whose logarithm equals `umouProperPrimePowerSum B`. -/
def umouProperPPProd : List ℕ → ℕ → ℕ
  | [], _ => 1
  | p :: ps, B => (p ^ umouCountPowersAux p B 18 (p * p)) * umouProperPPProd ps B

/-- Block-16 computation of `2 ^ K` keeping every `^` exponent `< 256` for zero-warning GMP kernel `decide`. -/
def umouTwoPowFast (K : ℕ) : ℕ :=
  ((2 ^ 16) ^ (K / 16)) * (2 ^ (K % 16))

theorem umou_two_pow_fast_eq (K : ℕ) : umouTwoPowFast K = 2 ^ K := by
  unfold umouTwoPowFast
  have h_div : 16 * (K / 16) + K % 16 = K := by omega
  rw [← pow_mul, ← pow_add, h_div]

/-- Decidable certificate for `[A, B]` certifying `B^4 ≤ 2^L`, `properPPProd(B)^2 ≤ 2^K2`, and `49 * L * K2 ≤ 100 * A`. -/
def umouCheckBridgeStep (A B L K2 : ℕ) : Bool :=
  Nat.ble (B ^ 4) (umouTwoPowFast L) &&
  Nat.ble ((umouProperPPProd umouPrimesUpTo625 B) ^ 2) (umouTwoPowFast K2) &&
  Nat.ble (49 * L * K2) (100 * A)

theorem umou_bridge_step1 : umouCheckBridgeStep 10000 11448 54 366 = true := by decide
theorem umou_bridge_step2 : umouCheckBridgeStep 11449 14640 56 416 = true := by decide
theorem umou_bridge_step3 : umouCheckBridgeStep 14641 22800 58 509 = true := by decide
theorem umou_bridge_step4 : umouCheckBridgeStep 22801 50652 63 733 = true := by decide
theorem umou_bridge_step5 : umouCheckBridgeStep 50653 196248 71 1449 = true := by decide
theorem umou_bridge_step6 : umouCheckBridgeStep 196249 390625 75 2057 = true := by decide

theorem umou_count_powers_aux_ge (p B : ℕ) (hp2 : 2 ≤ p) (hB1 : 1 ≤ B) :
    ∀ (fuel e : ℕ), Nat.log p B < e + fuel →
      Nat.log p B + 1 - e ≤ umouCountPowersAux p B fuel (p ^ e)
  | 0, e, hlt => by omega
  | fuel + 1, e, hlt => by
    unfold umouCountPowersAux
    by_cases h_le : p ^ e ≤ B
    · have h_ble : Nat.ble (p ^ e) B = true := Nat.ble_eq.mpr h_le
      rw [h_ble]
      simp only [↓reduceIte]
      have he_le_log : e ≤ Nat.log p B := Nat.le_log_of_pow_le (by omega) h_le
      have h_pow_succ : p ^ e * p = p ^ (e + 1) := by rw [pow_succ]
      rw [h_pow_succ]
      have ih := umou_count_powers_aux_ge p B hp2 hB1 fuel (e + 1) (by omega)
      omega
    · have h_ble_f : Nat.ble (p ^ e) B = false := by
        cases h_b : Nat.ble (p ^ e) B
        · rfl
        · exact False.elim (h_le (Nat.ble_eq.mp h_b))
      rw [h_ble_f]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h_log_lt : Nat.log p B < e := by
        by_contra h_ge
        exact h_le (Nat.pow_le_of_le_log (by omega) (by omega))
      omega

theorem umou_proper_pp_prod_pos (B : ℕ) :
    ∀ (qs : List ℕ), (∀ q ∈ qs, 1 ≤ q) → 1 ≤ umouProperPPProd qs B
  | [], _hqs => by simp [umouProperPPProd]
  | q :: tl, hqs => by
    unfold umouProperPPProd
    have hq1 : 1 ≤ q := hqs q List.mem_cons_self
    exact Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega))
      (umou_proper_pp_prod_pos B tl (fun r hr => hqs r (List.mem_cons_of_mem q hr)))

theorem umou_finset_prod_le_proper_pp_prod (B : ℕ) :
    ∀ (ps : List ℕ) (S : Finset ℕ),
      (∀ q ∈ ps, 1 ≤ q) →
      (∀ x ∈ S, x ∈ ps) →
      S.prod (fun p => p ^ umouCountPowersAux p B 18 (p * p)) ≤ umouProperPPProd ps B
  | [], S, _hps1, hS => by
    have h_emp : S = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      exact fun hx => List.not_mem_nil (hS x hx)
    simp [h_emp, umouProperPPProd]
  | p :: ps, S, hps1, hS => by
    have hp1 : 1 ≤ p := hps1 p List.mem_cons_self
    have hps_tail : ∀ q ∈ ps, 1 ≤ q := fun q hq => hps1 q (List.mem_cons_of_mem p hq)
    have h_erase : ∀ x ∈ S.erase p, x ∈ ps := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hne, hxS⟩
      rcases List.mem_cons.mp (hS x hxS) with rfl | h_in
      · exact False.elim (hne rfl)
      · exact h_in
    have ih := umou_finset_prod_le_proper_pp_prod B ps (S.erase p) hps_tail h_erase
    unfold umouProperPPProd
    by_cases hpS : p ∈ S
    · rw [← Finset.mul_prod_erase S _ hpS]
      exact Nat.mul_le_mul_left _ ih
    · have h_er : S.erase p = S := by
        ext x
        simp only [Finset.mem_erase]
        exact ⟨fun h => h.2, fun hx => ⟨fun heq => hpS (heq ▸ hx), hx⟩⟩
      rw [h_er] at ih
      have hp_pow_pos : 1 ≤ p ^ umouCountPowersAux p B 18 (p * p) :=
        Nat.one_le_pow _ _ (by omega)
      exact le_trans ih (Nat.le_mul_of_pos_left _ hp_pow_pos)

theorem umou_log_le_of_sq_le_two_pow
    (M K2 : ℕ) (hM1 : 1 ≤ M) (h_sq : M ^ 2 ≤ 2 ^ K2) (h_l2 : Real.log 2 < (7 / 10 : ℝ)) :
    Real.log (M : ℝ) ≤ (7 / 20 : ℝ) * (K2 : ℝ) := by
  have h_sq_real : ((M : ℝ) ^ 2) ≤ ((2 : ℝ) ^ K2) := by exact_mod_cast h_sq
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h_log_sq : 2 * Real.log (M : ℝ) ≤ (K2 : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (M : ℝ) ^ 2) h_sq_real
    rw [Real.log_pow, Real.log_pow] at h1
    norm_num at h1
    exact h1
  have hK2_nonneg : (0 : ℝ) ≤ (K2 : ℝ) := by positivity
  nlinarith

/-- Soundness of `umouCheckBridgeStep`: whenever `umouCheckBridgeStep A B L K2 = true` and `B ≤ 390625`,
    every `n` with `A ≤ 2 * n ≤ B` satisfies `umouPrimePowerPairError n ≤ (1 / 4) * (2 * n)`. -/
theorem umou_check_bridge_step_sound
    (A B L K2 n : ℕ)
    (hA_pos : 1 ≤ A) (hB_max : B ≤ 390625)
    (h_step : umouCheckBridgeStep A B L K2 = true)
    (hn_lo : A ≤ 2 * n) (hn_hi : 2 * n ≤ B) :
    umouPrimePowerPairError n ≤ (1 / 4 : ℝ) * (2 * n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hB1 : 1 ≤ B := by omega
  have hB_ne0 : B ≠ 0 := by omega
  unfold umouCheckBridgeStep at h_step
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq,
    umou_two_pow_fast_eq, umou_two_pow_fast_eq] at h_step
  rcases h_step with ⟨⟨h_B4, h_prod2⟩, h_49⟩
  rcases umou_log_two_lt_seven_tenths with ⟨_h_l2_pos, h_l2_lt, _h_l4_lt⟩
  -- 1. Bound `Real.log (2 * n) ≤ Real.log B ≤ (7 / 40) * L`
  have h_log2n_le_logB : Real.log (2 * n : ℝ) ≤ Real.log (B : ℝ) := by
    have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by
      have h_nat : 0 < 2 * n := by omega
      exact_mod_cast h_nat
    have h_le : (2 * n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hn_hi
    exact Real.log_le_log h2n_pos h_le
  have h_logB_le : Real.log (B : ℝ) ≤ (7 / 40 : ℝ) * (L : ℝ) := by
    have hB4_real : ((B : ℝ) ^ 4) ≤ ((2 : ℝ) ^ L) := by exact_mod_cast h_B4
    have h_lB4 : 4 * Real.log (B : ℝ) ≤ (L : ℝ) * Real.log 2 := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (B : ℝ) ^ 4) hB4_real
      rw [Real.log_pow, Real.log_pow] at h1
      norm_num at h1
      exact h1
    have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := by positivity
    nlinarith
  -- 2. Monotonicity `umouProperPrimePowerSum (2 * n) ≤ umouProperPrimePowerSum B`
  have h_pp_mono : umouProperPrimePowerSum (2 * n) ≤ umouProperPrimePowerSum B := by
    unfold umouProperPrimePowerSum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      rw [Finset.mem_range] at hk ⊢
      omega
    · intro k _hk _hnot
      exact umou_proper_prime_power_weight_properties.2.1 k
  -- 3. Bound `umouProperPrimePowerSum B ≤ Real.log (umouProperPPProd umouPrimesUpTo625 B) ≤ (7 / 20) * K2`
  set P : Finset ℕ := (Finset.Icc 2 (Nat.sqrt B)).filter Nat.Prime
  let S : ℕ → Finset ℕ := fun p => (Finset.Icc 2 (Nat.log p B)).image (fun a => p ^ a)
  rcases umou_proper_prime_power_weight_properties with ⟨h_zero_on_p, _h_pp_nonneg, _h_upper⟩
  have h_disj : (P : Set ℕ).PairwiseDisjoint S := by
    intro p1 hp1 p2 hp2 hne
    rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
    apply Finset.disjoint_left.mpr
    intro k hk1 hk2
    dsimp [S] at hk1 hk2
    rw [Finset.mem_image] at hk1 hk2
    rcases hk1 with ⟨a1, ha1_mem, ha1_eq⟩
    rcases hk2 with ⟨a2, _ha2_mem, ha2_eq⟩
    have ha1_ne0 : a1 ≠ 0 := by have := (Finset.mem_Icc.mp ha1_mem).1; omega
    have h_dvd1 : p1 ∣ p1 ^ a1 := dvd_pow_self p1 ha1_ne0
    have h_dvd2 : p1 ∣ p2 ^ a2 := by rw [ha1_eq, ← ha2_eq] at h_dvd1; exact h_dvd1
    rcases (Nat.dvd_prime hp2.2).mp (hp1.2.dvd_of_dvd_pow h_dvd2) with h1 | heq
    · exact hp1.2.ne_one h1
    · exact hne heq
  have h_sub_range : P.biUnion S ⊆ Finset.range (B + 1) := by
    intro k hk
    rw [Finset.mem_biUnion] at hk
    rcases hk with ⟨p, _hp, hkS⟩
    dsimp [S] at hkS
    rw [Finset.mem_image] at hkS
    rcases hkS with ⟨a, ha_mem, rfl⟩
    rw [Finset.mem_range]
    have h_le := Nat.pow_le_of_le_log hB_ne0 (Finset.mem_Icc.mp ha_mem).2
    omega
  have h_zero_outside :
      ∀ k ∈ Finset.range (B + 1), k ∉ P.biUnion S → umouProperPrimePowerWeight k = 0 := by
    intro k hk_range hk_not_in
    have hk_le : k ≤ B := by rw [Finset.mem_range] at hk_range; omega
    by_cases h_prime : Nat.Prime k
    · exact h_zero_on_p k h_prime
    · by_cases h_pp : IsPrimePow k
      · exfalso
        rcases (isPrimePow_nat_iff k).mp h_pp with ⟨p, a, hp, _ha_pos, hpa_eq⟩
        have ha_ge2 : 2 ≤ a := by
          by_cases ha1 : a = 1
          · exfalso; subst ha1; simp at hpa_eq; exact h_prime (hpa_eq ▸ hp)
          · omega
        have hp_sq_le : p * p ≤ B := by
          calc p * p = p ^ 2 := by ring
            _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha_ge2
            _ = k := hpa_eq
            _ ≤ B := hk_le
        have hp_in_P : p ∈ P :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_sqrt.mpr hp_sq_le⟩, hp⟩
        exact hk_not_in (Finset.mem_biUnion.mpr ⟨p, hp_in_P,
          Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr
            ⟨ha_ge2, Nat.le_log_of_pow_le hp.one_lt (hpa_eq.symm ▸ hk_le)⟩, hpa_eq⟩⟩)
      · unfold umouProperPrimePowerWeight
        simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h_pp, umouPrimeLogWeight, h_prime]
  have h_ppB_le_prod :
      umouProperPrimePowerSum B ≤ Real.log ((umouProperPPProd umouPrimesUpTo625 B : ℕ) : ℝ) := by
    unfold umouProperPrimePowerSum
    rw [← Finset.sum_subset h_sub_range h_zero_outside, Finset.sum_biUnion h_disj]
    calc
      P.sum (fun p => (S p).sum umouProperPrimePowerWeight)
        ≤ P.sum (fun p => Real.log (((p ^ umouCountPowersAux p B 18 (p * p) : ℕ) : ℝ))) := by
          apply Finset.sum_le_sum
          intro p hp_mem
          have hp_filt := Finset.mem_filter.mp hp_mem
          have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp_filt.1).1
          have hp_prime : Nat.Prime p := hp_filt.2
          have h_inj : Set.InjOn (fun a : ℕ => p ^ a) ↑(Finset.Icc 2 (Nat.log p B)) :=
            (Nat.pow_right_injective hp2).injOn
          dsimp [S]
          rw [Finset.sum_image h_inj]
          have h_log_lt20 : Nat.log p B < 2 + 18 := by
            by_contra h_ge20
            have h20 : 19 ≤ Nat.log p B := by omega
            have h_p19 : 2 ^ 19 ≤ B := by
              calc 2 ^ 19 ≤ p ^ 19 := Nat.pow_le_pow_left hp2 19
                _ ≤ p ^ Nat.log p B := Nat.pow_le_pow_right hp_prime.pos h20
                _ ≤ B := Nat.pow_le_of_le_log hB_ne0 (le_refl _)
            omega
          have h_cnt_ge :
              (Finset.Icc 2 (Nat.log p B)).card ≤ umouCountPowersAux p B 18 (p * p) := by
            rw [Nat.card_Icc]
            have h_p2 : p * p = p ^ 2 := by ring
            rw [h_p2]
            exact umou_count_powers_aux_ge p B hp2 hB1 18 2 h_log_lt20
          have h_logp_nonneg : 0 ≤ Real.log (p : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
          calc
            (Finset.Icc 2 (Nat.log p B)).sum (fun a => umouProperPrimePowerWeight (p ^ a))
              ≤ ((Finset.Icc 2 (Nat.log p B)).card : ℝ) * Real.log (p : ℝ) := by
                calc
                  (Finset.Icc 2 (Nat.log p B)).sum (fun a => umouProperPrimePowerWeight (p ^ a))
                    ≤ (Finset.Icc 2 (Nat.log p B)).sum (fun _a => Real.log (p : ℝ)) := by
                      apply Finset.sum_le_sum
                      intro a ha_mem
                      have ha_ne0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha_mem).1; omega
                      unfold umouProperPrimePowerWeight
                      have h_pl_nonneg : 0 ≤ umouPrimeLogWeight (p ^ a) := by
                        unfold umouPrimeLogWeight
                        split_ifs with hpa_p
                        · exact Real.log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hpa_p.two_le))
                        · exact le_rfl
                      rw [ArithmeticFunction.vonMangoldt_apply_pow ha_ne0,
                        ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
                      linarith
                  _ = ((Finset.Icc 2 (Nat.log p B)).card : ℝ) * Real.log (p : ℝ) := by simp
            _ ≤ ((umouCountPowersAux p B 18 (p * p) : ℕ) : ℝ) * Real.log (p : ℝ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast h_cnt_ge) h_logp_nonneg
            _ = Real.log (((p ^ umouCountPowersAux p B 18 (p * p) : ℕ) : ℝ)) := by
                push_cast
                rw [Real.log_pow]
      _ = Real.log ((P.prod (fun p => p ^ umouCountPowersAux p B 18 (p * p)) : ℕ) : ℝ) := by
          exact umou_real_log_nat_prod P (fun p => p ^ umouCountPowersAux p B 18 (p * p))
            (fun p hp => Nat.one_le_pow _ _ (Finset.mem_filter.mp hp).2.pos)
      _ ≤ Real.log ((umouProperPPProd umouPrimesUpTo625 B : ℕ) : ℝ) := by
          have h_P_in_list : ∀ p ∈ P, p ∈ umouPrimesUpTo625 := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hp_icc, hp_p⟩
            have hp_sqrt : p ≤ Nat.sqrt B := (Finset.mem_Icc.mp hp_icc).2
            have hp_sq : p * p ≤ B := Nat.le_sqrt.mp hp_sqrt
            have hp_625 : p ≤ 625 := by nlinarith
            exact umou_prime_le_625_mem_list p hp_p hp_625
          have h_list_ge1 : ∀ q ∈ umouPrimesUpTo625, 1 ≤ q := by
            intro q hq
            have h2 := Nat.ble_eq.mp (List.all_eq_true.mp umou_primes_625_all_ge2 q hq)
            omega
          have h_nat_le := umou_finset_prod_le_proper_pp_prod B umouPrimesUpTo625 P h_list_ge1 h_P_in_list
          have h_fin_pos : (0 : ℝ) < ((P.prod (fun p => p ^ umouCountPowersAux p B 18 (p * p)) : ℕ) : ℝ) := by
            have h_ge1 : 1 ≤ P.prod (fun p => p ^ umouCountPowersAux p B 18 (p * p)) :=
              umou_finset_nat_prod_pos P (fun p => p ^ umouCountPowersAux p B 18 (p * p))
                (fun p hp => Nat.one_le_pow _ _ (Finset.mem_filter.mp hp).2.pos)
            exact_mod_cast (by omega : 0 < P.prod (fun p => p ^ umouCountPowersAux p B 18 (p * p)))
          exact Real.log_le_log h_fin_pos (by exact_mod_cast h_nat_le)
  have h_ppB_le_K2 : umouProperPrimePowerSum B ≤ (7 / 20 : ℝ) * (K2 : ℝ) := by
    have h_list_ge1 : ∀ q ∈ umouPrimesUpTo625, 1 ≤ q := by
      intro q hq
      have h2 := Nat.ble_eq.mp (List.all_eq_true.mp umou_primes_625_all_ge2 q hq)
      omega
    have h_prod_pos : 1 ≤ umouProperPPProd umouPrimesUpTo625 B :=
      umou_proper_pp_prod_pos B umouPrimesUpTo625 h_list_ge1
    exact le_trans h_ppB_le_prod
      (umou_log_le_of_sq_le_two_pow (umouProperPPProd umouPrimesUpTo625 B) K2 h_prod_pos h_prod2 h_l2_lt)
  -- 4. Combine `Real.log (2 * n)` and `umouProperPrimePowerSum (2 * n)` bounds
  have h_pp2n_nonneg : 0 ≤ umouProperPrimePowerSum (2 * n) :=
    Finset.sum_nonneg (fun k _hk => umou_proper_prime_power_weight_properties.2.1 k)
  have h_l_bound : Real.log (2 * n : ℝ) ≤ (7 / 40 : ℝ) * (L : ℝ) :=
    le_trans h_log2n_le_logB h_logB_le
  have h_p_bound : umouProperPrimePowerSum (2 * n) ≤ (7 / 20 : ℝ) * (K2 : ℝ) :=
    le_trans h_pp_mono h_ppB_le_K2
  have h_prod_bound :
      2 * Real.log (2 * n : ℝ) * umouProperPrimePowerSum (2 * n) ≤
        (49 * (L : ℝ) * (K2 : ℝ)) / 400 := by
    have h1 :
        Real.log (2 * n : ℝ) * umouProperPrimePowerSum (2 * n) ≤
          ((7 / 40 : ℝ) * (L : ℝ)) * ((7 / 20 : ℝ) * (K2 : ℝ)) :=
      mul_le_mul h_l_bound h_p_bound h_pp2n_nonneg (by positivity)
    linarith
  have h_49_real : 49 * (L : ℝ) * (K2 : ℝ) ≤ 100 * (A : ℝ) := by
    have h_nat : ((49 * L * K2 : ℕ) : ℝ) ≤ ((100 * A : ℕ) : ℝ) := by exact_mod_cast h_49
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h_nat
    exact h_nat
  have hA_le_2n : (A : ℝ) ≤ (2 * n : ℝ) := by exact_mod_cast hn_lo
  have h_2d := (umou_prime_power_pair_error_le_two_log_mul_proper_sum n hn1).2
  linarith

/-- Theorem 43.3 (`umou_unconditional_prime_power_quarter_bound_from_10000`):
    Seamless unconditional kernel bound `umouPrimePowerPairError n ≤ (1 / 4) * (2 * n)` across
    ALL `2 * n ≥ 10000` (combining the 6 monotone big-integer intervals across `[10000, 390625]`
    with Theorem 43.2's Chebyshev polynomial tail across `[390625, ∞)`). -/
theorem umou_unconditional_prime_power_quarter_bound_from_10000 :
    ∀ n : ℕ, 10000 ≤ 2 * n →
      umouPrimePowerPairError n ≤ (1 / 4 : ℝ) * (2 * n : ℝ) := by
  intro n hn_lo
  by_cases h1 : 2 * n ≤ 11448
  · exact umou_check_bridge_step_sound 10000 11448 54 366 n (by omega) (by omega) umou_bridge_step1 hn_lo h1
  · by_cases h2 : 2 * n ≤ 14640
    · exact umou_check_bridge_step_sound 11449 14640 56 416 n (by omega) (by omega) umou_bridge_step2 (by omega) h2
    · by_cases h3 : 2 * n ≤ 22800
      · exact umou_check_bridge_step_sound 14641 22800 58 509 n (by omega) (by omega) umou_bridge_step3 (by omega) h3
      · by_cases h4 : 2 * n ≤ 50652
        · exact umou_check_bridge_step_sound 22801 50652 63 733 n (by omega) (by omega) umou_bridge_step4 (by omega) h4
        · by_cases h5 : 2 * n ≤ 196248
          · exact umou_check_bridge_step_sound 50653 196248 71 1449 n (by omega) (by omega) umou_bridge_step5 (by omega) h5
          · by_cases h6 : 2 * n ≤ 390625
            · exact umou_check_bridge_step_sound 196249 390625 75 2057 n (by omega) (by omega) umou_bridge_step6 (by omega) h6
            · have h_asymp : umouChebyshevPolyThreshold ≤ 2 * n := by
                unfold umouChebyshevPolyThreshold
                omega
              have h_sixth := (umou_chebyshev_asymptotic_prime_power_bound_from_390625 n h_asymp).2
              have h2n_nonneg : (0 : ℝ) ≤ (2 * n : ℝ) := by positivity
              linarith

/-! ## Section 4: All-`n` (`∀ n ≥ 2`) Zero-Prime-Power-Hypothesis Master Three-Bridge Synthesis -/

theorem umou_stage3_zero_tail_minor_budget_pos :
    (277945943 / 765375000 : ℚ) - (1 / 4 : ℚ) = umouStage3ZeroTailMinorBudget ∧
    (0 : ℚ) < umouStage3ZeroTailMinorBudget := by
  dsimp [umouStage3ZeroTailMinorBudget]
  constructor <;> norm_num

/-- Theorem 43.4a (`umou_43module_stage3_all_n_zero_tail_conditional_goldbach`):
    Master 43-Module All-`n` (`∀ n ≥ 2`) Conditional Strong Goldbach Reduction from the
    Irreducible Three-Bridge Core alone:
    - `[4, 10000)` is unconditionally discharged by Module 40's pure-kernel `decide` certificate;
    - `[10000, ∞)` has `h_arc_split` unconditionally discharged by Module 40's constructive discrete circle
      and `umouPrimePowerPairError n ≤ (1/4) * (2n)` unconditionally discharged by Theorem 43.3
      (ZERO prime-power hypothesis, ZERO finite transition window, ZERO `etaShell`, ZERO `varthetaTop9Pct`). -/
theorem umou_43module_stage3_all_n_zero_tail_conditional_goldbach
    (M_maj : ℕ → Finset ℕ)
    (etaDual thetaGoldbach epsMinor : ℝ)
    (C : UmouStage3IrreducibleAnalyticCore M_maj 10000
      etaDual thetaGoldbach epsMinor (1 / 4 : ℝ)) :
    (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture := by
  have h_pascadi_lo :
      (6123 / 10000 : ℝ) ≤
        umouPascadiLevelFromRP
          (umouHolderEffectiveRP (2 / 5) (2 / 5)
            ((1 / 10 : ℝ) + (1 / 10 : ℝ) *
              umouExceptionalMaassGammaK etaDual (umouStage3Fixed50ShellWidth : ℝ))) :=
    umou_stage3_pascadi_level_algebraic_discharge.2.2.2.2.2.2 etaDual C.h_bridge1_lock_a_reciprocity
  have h_theta : (6123 / 10000 : ℝ) ≤ thetaGoldbach :=
    le_trans h_pascadi_lo C.h_bridge1_sieve_transfer
  rcases umou_inv_theta_bound_of_critical_level thetaGoldbach h_theta with
    ⟨_h_pos, _h_inv_pos, _h_recip, _h_inv_le, h_surplus⟩
  have h_phase2_closed :
      ∀ tau alpha : ℝ, 0 ≤ tau → tau ≤ 1 → 0 ≤ alpha → alpha ≤ (13 / 84 : ℝ) →
        2 + (250 / 91 : ℝ) * tau * umouPhase2ClosedEnvelope alpha ≤ (323 / 91 : ℝ) := by
    intro tau alpha ht0 ht1 ha0 ha1
    exact (umou_phase2_parameter_free_saddle_envelope_closure tau alpha ht0 ht1 ha0 ha1).2.2
  have h_all_r2 : ∀ n : ℕ, 2 ≤ n → 0 < umouR2 n := by
    intro n hn2
    by_cases h_ge_10000 : 10000 ≤ 2 * n
    · have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by
        have h_pos_nat : (0 : ℕ) < 2 * n := by omega
        exact_mod_cast h_pos_nat
      have h_split :
          umouFullChebyshevPairSum n =
            umouConcreteMajorArc M_maj n + umouConcreteMinorArc M_maj n :=
        (umou_concrete_circle_arc_split_unconditional M_maj n (C.h_maj_subset n h_ge_10000)).2
      have h_maj := C.h_bridge2_major_arc h_surplus n h_ge_10000
      have h_min_abs := C.h_bridge3_minor_arc h_phase2_closed n h_ge_10000
      have h_min_lo : -(epsMinor * (2 * n : ℝ)) ≤ umouConcreteMinorArc M_maj n :=
        (abs_le.mp h_min_abs).1
      have h_pp : umouPrimePowerPairError n ≤ (1 / 4 : ℝ) * (2 * n : ℝ) :=
        umou_unconditional_prime_power_quarter_bound_from_10000 n h_ge_10000
      have h_budget := C.h_minor_budget
      have h_gap :
          (epsMinor + (1 / 4 : ℝ)) * (2 * n : ℝ) <
            umouNetGoldbachSurplus thetaGoldbach⁻¹ * (2 * n : ℝ) := by
        nlinarith
      have h_dom : umouPrimePowerPairError n < umouFullChebyshevPairSum n := by
        linarith
      exact (umou_chebyshev_dominates_prime_powers_implies_r2_pos n h_dom).1
    · exact umou_executable_finite_cert_10000 n hn2 (lt_of_not_ge h_ge_10000)
  refine ⟨h_all_r2, ?_⟩
  intro n hn2
  exact (umou_r2_pos_iff_strong_goldbach n).mp (h_all_r2 n hn2)

/-- Theorem 43.4b (`umou_43module_stage3_ramanujan_all_n_zero_tail_goldbach`):
    Master 43-Module All-`n` (`∀ n ≥ 2`) Conditional Strong Goldbach Reduction under the
    Ramanujan-Refined Major-Arc Core (`UmouStage3RamanujanRefinedCore` at `N_start = 10000`,
    `epsPrimePowBudget = 1 / 4`), with ZERO prime-power hypothesis and ZERO finite transition window. -/
theorem umou_43module_stage3_ramanujan_all_n_zero_tail_goldbach
    (Q_set : ℕ → Finset ℕ)
    (Arc : ℕ → ℕ → ℕ → Finset ℕ)
    (I_arch : ℕ → ℝ)
    (E_sw : ℕ → ℕ → ℕ → ℝ)
    (etaDual thetaGoldbach epsSW epsMinor : ℝ)
    (R : UmouStage3RamanujanRefinedCore Q_set Arc I_arch E_sw 10000
      etaDual thetaGoldbach epsSW epsMinor (1 / 4 : ℝ)) :
    (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture :=
  umou_43module_stage3_all_n_zero_tail_conditional_goldbach
    (fun m => umouFareyMajorArcSet (Q_set m) (Arc m))
    etaDual thetaGoldbach epsMinor
    (umou_ramanujan_refined_core_implies_irreducible_core
      Q_set Arc I_arch E_sw 10000
      etaDual thetaGoldbach epsSW epsMinor (1 / 4 : ℝ) R)

end Goldbach.UmouStage3ChebyshevBinomialZeroTailClosure
