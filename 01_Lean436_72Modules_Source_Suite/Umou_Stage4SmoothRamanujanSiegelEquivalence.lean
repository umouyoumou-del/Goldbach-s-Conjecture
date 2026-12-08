module

public import Umou_Stage4DiscreteBesselFourthMomentExceptionalSet
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Module 44B: Bhowmik–Grimmelt Smooth Major-Arc Ramanujan Trichotomy & Sparse Goldbach ↔ Siegel-Zero Exclusion Equivalence (`Umou_Stage4SmoothRamanujanSiegelEquivalence.lean`)

Building directly on Module 42's constructive Kluyver–Ramanujan singular series
(`Umou_Stage3MajorArcRamanujanSingularSeries.lean`) and Module 44A's discrete Bessel–Parseval
fourth-moment exceptional-set envelope (`Umou_Stage4DiscreteBesselFourthMomentExceptionalSet.lean`),
this 28th formal module formalizes in Lean 4.36.0 with **zero `sorry`, zero `admit`, zero custom
`axiom`, zero `native_decide`, and zero `maxRecDepth` overrides**:

1. **Theorem 44B.1 (`umou_kluyver_local_product_eq_euler_singular_series`)**:
   Computable rational local Ramanujan factor
   `umouLocalRamanujanFactor n p = 1 + c_p(2n) / φ(p)^2` and rational prime-truncated Euler product
   `umouEulerSingularSeriesRat n P`, proving exact local closed forms (`2` at `p = 2`,
   `1 - 1/(p - 1)^2` for odd `p ∤ 2n`, and `p/(p - 1) = (1 - 1/(p - 1)^2) * ((p - 1)/(p - 2))`
   for odd `p ∣ 2n`) and unconditional equality
   `(umouEulerSingularSeriesRat n P : ℝ) = umouEulerSingularSeries P n > 315 / 256` (`∀ P ≥ 7`).
2. **Theorem 44B.2 (`umou_twisted_siegel_singular_series_trichotomy`)**:
   Character-twisted local factor identity `p * c_p(2n) / φ(p)^2 = umouSiegelLocalRatio n p * umouLocalRamanujanFactor n p`,
   `Finset` complement product factorization of `umouTwistedSiegelSingularSeries`, and the complete
   **Siegel Singular-Series Trichotomy** across all `I_siegel ∈ [0, 1]`, `P ≥ 7`, and odd squarefree
   prime supports `S_r`:
   - **Non-obstructing even character (`epsSign = 1 ∧ 3 ∉ S_r`)**: uniform survival
     `≥ (2 / 3) * umouEulerSingularSeries P n > 105 / 128` for ALL `n` even at `I_siegel = 1`;
   - **Off-critical-progression uniform survival (`¬ umouInCriticalSiegelProgression n S_r epsSign`)**:
     `≥ (2 / 3) * umouEulerSingularSeries P n > 105 / 128` even at `I_siegel = 1`;
   - **On-critical-progression exact cancellation (`umouInCriticalSiegelProgression n S_r epsSign`)**:
     `umouSiegelSignedRatioProd n S_r epsSign = -1` and
     `umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel = (1 - I_siegel) * umouEulerSingularSeries P n`.
3. **Theorem 44B.3 (`umou_siegel_kernel_log_gap_extraction`)**:
   Unconditional real-analytic logarithmic zero-free gap extraction via `Real.add_one_le_exp (-Δ)`:
   from `(2 * n_star) ^ (2 * β₁ - 2) ≤ I_siegel` and `0 < Δ ≤ 1 - I_siegel` (`Δ < 1`, `2 ≤ 2 * n_star ≤ X`),
   derives `1 - β₁ ≥ (-log(1 - Δ)) / (2 * log(2 * n_star)) ≥ Δ / (2 * log X) > 0`.
4. **Theorem 44B.4 (`umou_bhowmik_grimmelt_sparse_goldbach_siegel_equivalence`)**:
   Conditional on `UmouBhowmikGrimmeltSmoothDecomposition` (encapsulating Bhowmik–Grimmelt's
   smooth Goldbach zero decomposition `arXiv:2607.27282v2`), proves both the forward Goldbach
   positivity theorem under `1 - I_siegel ≥ δ_siegel > 0`, the inverse pigeonhole witness extraction
   from sparse critical-progression Goldbach lower bounds to quantitative Siegel-zero exclusion
   `1 - β₁ ≥ (c_sparse - eta_rem) / (2 * log X) > 0`, and the bidirectional equivalence kernel (`↔`).
5. **Theorem 44B.5 (`umou_45module_stage4ab_complete_synthesis`)**:
   Unified Stage 3 + Stage 4A + Stage 4B synthesis.
-/

namespace Goldbach.UmouStage4SmoothRamanujanSiegelEquivalence

open Goldbach.UmouFinalGoldbachAssault
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouPhase2CompleteClosureSynthesis
open Goldbach.UmouStage3DiscreteCircleAndPrimePowerDischarge
open Goldbach.UmouStage3LockASpectralAndIrreducibleCore
open Goldbach.UmouStage3MajorArcRamanujanSingularSeries
open Goldbach.UmouStage3ChebyshevBinomialZeroTailClosure
open Goldbach.UmouStage4DiscreteBesselFourthMomentExceptionalSet

/-! ## Section 1: Computable Local Kluyver–Ramanujan Factors & Exact Euler Singular Series Identity -/

/-- Computable rational local Kluyver–Ramanujan singular-series factor at prime `p` for target `2n`:
    `1 + c_p(2n) / φ(p)^2`. -/
def umouLocalRamanujanFactor (n p : ℕ) : ℚ :=
  1 + (umouRamanujanInt p (2 * n) : ℚ) / ((Nat.totient p : ℚ) ^ 2)

/-- Computable rational prime-truncated Euler-product Goldbach singular series over `2 ≤ p ≤ P`. -/
def umouEulerSingularSeriesRat (n P : ℕ) : ℚ :=
  ((Finset.Icc 2 P).filter Nat.Prime).prod (umouLocalRamanujanFactor n)

/-- For any odd prime `p ≥ 3`, divisibility `p ∣ 2 * n` is equivalent to `p ∣ n`. -/
theorem umou_odd_prime_dvd_two_mul_iff (p n : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    p ∣ 2 * n ↔ p ∣ n := by
  have h_not_dvd2 : ¬ (p ∣ 2) := by
    intro hd2
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd2
    omega
  have h_cop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr h_not_dvd2
  constructor
  · intro hd
    exact h_cop2.dvd_of_dvd_mul_left hd
  · intro hpn
    exact dvd_mul_of_dvd_right hpn 2

/-- At every prime `p`, casting `umouLocalRamanujanFactor n p` to `ℝ` matches Module 42's local Euler factor. -/
theorem umou_local_ramanujan_factor_cast_real (n p : ℕ) (hp : Nat.Prime p) :
    (umouLocalRamanujanFactor n p : ℝ) =
      1 + (((ArithmeticFunction.moebius p : ℝ) ^ 2) / ((Nat.totient p : ℝ) ^ 2)) *
        (umouRamanujanInt p (2 * n) : ℝ) := by
  unfold umouLocalRamanujanFactor
  rw [ArithmeticFunction.moebius_apply_prime hp]
  push_cast
  ring

/-- Local positivity of `umouLocalRamanujanFactor n p` for every prime `p`. -/
theorem umou_local_ramanujan_factor_pos (n p : ℕ) (hp : Nat.Prime p) :
    (0 : ℚ) < umouLocalRamanujanFactor n p := by
  have h_real_pos : (0 : ℝ) < (umouLocalRamanujanFactor n p : ℝ) := by
    rw [umou_local_ramanujan_factor_cast_real n p hp]
    have h_base := umou_euler_factor_ge_twin_prime_base p n hp
    exact lt_of_lt_of_le h_base.1 h_base.2
  exact_mod_cast h_real_pos

/-- Theorem 44B.1 (`umou_kluyver_local_product_eq_euler_singular_series`):
    Unconditional local closed evaluations of `umouLocalRamanujanFactor n p` (at `p = 2`, odd `p ∤ 2n`,
    and odd `p ∣ 2n` including the twin-prime enhancement factorization) and exact identity between
    the computable rational product `umouEulerSingularSeriesRat n P` and Module 42's
    `umouEulerSingularSeries P n` (together with `> 315 / 256` for all `P ≥ 7`). -/
theorem umou_kluyver_local_product_eq_euler_singular_series :
    (∀ n : ℕ, umouLocalRamanujanFactor n 2 = 2) ∧
    (∀ n p : ℕ, Nat.Prime p → 3 ≤ p → ¬ (p ∣ 2 * n) →
      umouLocalRamanujanFactor n p = 1 - 1 / (((p - 1 : ℕ) : ℚ) ^ 2) ∧
      umouLocalRamanujanFactor n p = 1 - 1 / (((p : ℚ) - 1) ^ 2)) ∧
    (∀ n p : ℕ, Nat.Prime p → 3 ≤ p → p ∣ 2 * n →
      umouLocalRamanujanFactor n p = (p : ℚ) / ((p : ℚ) - 1) ∧
      umouLocalRamanujanFactor n p =
        (1 - 1 / (((p : ℚ) - 1) ^ 2)) * (((p : ℚ) - 1) / ((p : ℚ) - 2))) ∧
    (∀ n P : ℕ, 2 ≤ P →
      ((((Finset.Icc 2 P).filter Nat.Prime).prod (umouLocalRamanujanFactor n) : ℚ) : ℝ) =
        umouEulerSingularSeries P n ∧
      (umouEulerSingularSeriesRat n P : ℝ) = umouEulerSingularSeries P n) ∧
    (∀ n P : ℕ, 7 ≤ P →
      (315 / 256 : ℚ) < umouEulerSingularSeriesRat n P ∧
      (315 / 256 : ℝ) < umouEulerSingularSeries P n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    unfold umouLocalRamanujanFactor
    have hc2 : umouRamanujanInt 2 (2 * n) = 1 :=
      (umou_ramanujan_sum_kluyver_and_parity_dichotomy.2.2.1 n).1
    rw [hc2, Nat.totient_prime Nat.prime_two]
    norm_num
  · intro n p hp hp3 hnot_dvd
    have hnot_n : ¬ (p ∣ n) :=
      fun hpn => hnot_dvd ((umou_odd_prime_dvd_two_mul_iff p n hp hp3).mpr hpn)
    unfold umouLocalRamanujanFactor
    have hc_p := umou_ramanujan_sum_kluyver_and_parity_dichotomy.2.2.2 p n hp hp3
    rw [hc_p, Nat.totient_prime hp]
    simp only [hnot_n, ↓reduceIte]
    have h_sub_cast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
      have hp1 : 1 ≤ p := by omega
      exact Nat.cast_sub hp1
    constructor
    · push_cast
      ring
    · rw [h_sub_cast]
      push_cast
      ring
  · intro n p hp hp3 hdvd
    have hpn : p ∣ n := (umou_odd_prime_dvd_two_mul_iff p n hp hp3).mp hdvd
    unfold umouLocalRamanujanFactor
    have hc_p := umou_ramanujan_sum_kluyver_and_parity_dichotomy.2.2.2 p n hp hp3
    rw [hc_p, Nat.totient_prime hp]
    simp only [hpn, ↓reduceIte]
    have hp1 : 1 ≤ p := by omega
    have h_sub_cast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub hp1
    rw [h_sub_cast]
    have hp_ge3_q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
    have hpm1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
    have hpm2_ne : (p : ℚ) - 2 ≠ 0 := by linarith
    have h_first :
        1 + (((p : ℤ) - 1 : ℤ) : ℚ) / (((p : ℚ) - 1) ^ 2) = (p : ℚ) / ((p : ℚ) - 1) := by
      push_cast
      field_simp [hpm1_ne]
      ring
    refine ⟨h_first, ?_⟩
    rw [h_first]
    field_simp [hpm1_ne, hpm2_ne]
    ring
  · intro n P _hP2
    have h_eq :
        ((((Finset.Icc 2 P).filter Nat.Prime).prod (umouLocalRamanujanFactor n) : ℚ) : ℝ) =
          umouEulerSingularSeries P n := by
      unfold umouEulerSingularSeries
      rw [Rat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      exact umou_local_ramanujan_factor_cast_real n p (Finset.mem_filter.mp hp).2
    exact ⟨h_eq, h_eq⟩
  · intro n P hP7
    have h_real_gt : (315 / 256 : ℝ) < umouEulerSingularSeries P n :=
      umou_major_arc_singular_series_extraction_and_euler_lower_bound.2.2 P n hP7
    have h_cast_eq : (umouEulerSingularSeriesRat n P : ℝ) = umouEulerSingularSeries P n := by
      unfold umouEulerSingularSeriesRat umouEulerSingularSeries
      rw [Rat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      exact umou_local_ramanujan_factor_cast_real n p (Finset.mem_filter.mp hp).2
    have h_rat_gt : (315 / 256 : ℚ) < umouEulerSingularSeriesRat n P := by
      have h_via_real : ((315 / 256 : ℚ) : ℝ) < (umouEulerSingularSeriesRat n P : ℝ) := by
        rw [h_cast_eq]
        simpa using h_real_gt
      exact_mod_cast h_via_real
    exact ⟨h_rat_gt, h_real_gt⟩

/-! ## Section 2: Character-Twisted Siegel Singular Series & Complete Trichotomy Theorem -/

/-- Local Bhowmik–Grimmelt Siegel-zero ratio at an odd prime `p ∣ r_tilde` (`p ≥ 3`):
    `+1` if `p ∣ 2n`, and `-1 / (p - 2)` if `p ∤ 2n`. -/
def umouSiegelLocalRatio (n p : ℕ) : ℚ :=
  if p ∣ 2 * n then 1 else -(1 / (((p - 2 : ℕ) : ℚ)))

/-- Signed product `ε_χ * ∏_{p ∈ S_r} umouSiegelLocalRatio n p` governing the ratio
    `S_tilde(2n; χ₁) / S_2(2n)` of the Siegel-twisted singular series to the untwisted Euler product. -/
def umouSiegelSignedRatioProd (n : ℕ) (S_r : Finset ℕ) (epsSign : ℤ) : ℚ :=
  (epsSign : ℚ) * S_r.prod (umouSiegelLocalRatio n)

/-- Computable rational Siegel-twisted singular series `S_tilde_P(2n; S_r, epsSign)`. -/
def umouTwistedSiegelSingularSeries (n P : ℕ) (S_r : Finset ℕ) (epsSign : ℤ) : ℚ :=
  umouSiegelSignedRatioProd n S_r epsSign * umouEulerSingularSeriesRat n P

/-- Real combined smooth major-arc singular coefficient `S_P(2n) + S_tilde_P(2n) * I_siegel`,
    where `I_siegel ∈ [0, 1]` represents the normalized Archimedean Siegel-zero integral ratio. -/
noncomputable def umouSmoothCombinedSingularCoeff
    (n P : ℕ) (S_r : Finset ℕ) (epsSign : ℤ) (I_siegel : ℝ) : ℝ :=
  (umouEulerSingularSeriesRat n P : ℝ) +
    (umouTwistedSiegelSingularSeries n P S_r epsSign : ℝ) * I_siegel

/-- Predicate characterizing the unique sparse arithmetic progression on which a hypothetical
    Siegel zero at `β₁ → 1⁻` (`I_siegel → 1⁻`) can cancel the Goldbach singular series:
    - When `epsSign = -1` (`χ₁(-1) = -1`): `2n ≡ 0 (mod r_tilde)` (`∀ p ∈ S_r, p ∣ 2n`);
    - When `epsSign = +1` (`χ₁(-1) = +1`): requires `3 ∈ S_r`, `3 ∤ 2n`, and `∀ p ∈ S_r \ {3}, p ∣ 2n`. -/
def umouInCriticalSiegelProgression (n : ℕ) (S_r : Finset ℕ) (epsSign : ℤ) : Prop :=
  if epsSign = -1 then
    ∀ p ∈ S_r, p ∣ 2 * n
  else
    epsSign = 1 ∧ 3 ∈ S_r ∧ ¬ (3 ∣ 2 * n) ∧ ∀ p ∈ S_r.erase 3, p ∣ 2 * n

/-- Exact prime-wise identity linking the character-twisted Gauss/Ramanujan local factor
    `p * c_p(2n) / φ(p)^2` to `umouSiegelLocalRatio n p * umouLocalRamanujanFactor n p` for every odd prime `p ≥ 3`. -/
theorem umou_twisted_prime_factor_eq_ratio_mul_local
    (n p : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    ((p : ℚ) * (umouRamanujanInt p (2 * n) : ℚ)) / ((Nat.totient p : ℚ) ^ 2) =
      umouSiegelLocalRatio n p * umouLocalRamanujanFactor n p := by
  have hp1 : 1 ≤ p := by omega
  have hp2 : 2 ≤ p := by omega
  have hp_ge3_q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
  have hpm1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
  have hpm2_ne : (p : ℚ) - 2 ≠ 0 := by linarith
  have h_tot : (Nat.totient p : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp1]
    simp
  have h_sub2 : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := by
    rw [Nat.cast_sub hp2]
    simp
  by_cases hdvd : p ∣ 2 * n
  · have hpn : p ∣ n := (umou_odd_prime_dvd_two_mul_iff p n hp hp3).mp hdvd
    have h_loc := (umou_kluyver_local_product_eq_euler_singular_series.2.2.1 n p hp hp3 hdvd).1
    have hc_p := umou_ramanujan_sum_kluyver_and_parity_dichotomy.2.2.2 p n hp hp3
    unfold umouSiegelLocalRatio
    simp only [hdvd, ↓reduceIte]
    rw [h_loc, hc_p, h_tot]
    simp only [hpn, ↓reduceIte]
    push_cast
    field_simp [hpm1_ne]
  · have hnot_n : ¬ (p ∣ n) :=
      fun hpn => hdvd ((umou_odd_prime_dvd_two_mul_iff p n hp hp3).mpr hpn)
    have h_loc := (umou_kluyver_local_product_eq_euler_singular_series.2.1 n p hp hp3 hdvd).2
    have hc_p := umou_ramanujan_sum_kluyver_and_parity_dichotomy.2.2.2 p n hp hp3
    unfold umouSiegelLocalRatio
    simp only [hdvd, ↓reduceIte]
    rw [h_sub2, h_loc, hc_p, h_tot]
    simp only [hnot_n, ↓reduceIte]
    push_cast
    field_simp [hpm1_ne, hpm2_ne]
    ring

/-- Every odd prime `p ≥ 3` satisfies `|umouSiegelLocalRatio n p| ≤ 1`, and if `p ≥ 5` with `¬ (p ∣ 2n)`,
    then `|umouSiegelLocalRatio n p| ≤ 1 / 3`. -/
theorem umou_siegel_local_ratio_abs_bounds (n p : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    |umouSiegelLocalRatio n p| ≤ 1 ∧
    (p ≠ 3 → ¬ (p ∣ 2 * n) → |umouSiegelLocalRatio n p| ≤ (1 / 3 : ℚ)) := by
  have hp2 : 2 ≤ p := by omega
  have h_sub2_ge1 : (1 : ℚ) ≤ ((p - 2 : ℕ) : ℚ) := by
    have h1 : 1 ≤ p - 2 := by omega
    exact_mod_cast h1
  constructor
  · unfold umouSiegelLocalRatio
    by_cases hdvd : p ∣ 2 * n
    · simp [hdvd]
    · simp only [hdvd, ↓reduceIte]
      rw [abs_neg, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ h_sub2_ge1 (by positivity)
  · intro hp_ne3 hnot_dvd
    have hp_ne4 : p ≠ 4 := by
      intro h4
      subst h4
      exact absurd hp (by decide)
    have hp5 : 5 ≤ p := by omega
    have h_sub2_ge3 : (3 : ℚ) ≤ ((p - 2 : ℕ) : ℚ) := by
      have h3 : 3 ≤ p - 2 := by omega
      exact_mod_cast h3
    unfold umouSiegelLocalRatio
    simp only [hnot_dvd, ↓reduceIte]
    rw [abs_neg, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 3) h_sub2_ge3

/-- On any finite set of odd primes, the product of `|umouSiegelLocalRatio n p|` is at most `1`. -/
theorem umou_siegel_ratio_prod_abs_le_one
    (n : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p) :
    |T.prod (umouSiegelLocalRatio n)| ≤ 1 := by
  induction T using Finset.cons_induction with
  | empty =>
    simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, abs_mul]
    have ha_pr := hT a (Finset.mem_cons_self a s)
    have ha_le : |umouSiegelLocalRatio n a| ≤ 1 :=
      (umou_siegel_local_ratio_abs_bounds n a ha_pr.1 ha_pr.2).1
    have hs_le : |s.prod (umouSiegelLocalRatio n)| ≤ 1 :=
      ih (fun p hp => hT p (Finset.mem_cons.mpr (Or.inr hp)))
    calc
      |umouSiegelLocalRatio n a| * |s.prod (umouSiegelLocalRatio n)|
        ≤ 1 * 1 := mul_le_mul ha_le hs_le (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num

/-- Dichotomy of `umouSiegelSignedRatioProd n S_r epsSign`:
    - On `umouInCriticalSiegelProgression n S_r epsSign`, `umouSiegelSignedRatioProd n S_r epsSign = -1`;
    - Outside `umouInCriticalSiegelProgression n S_r epsSign`, `-(1 / 3) ≤ umouSiegelSignedRatioProd n S_r epsSign`. -/
theorem umou_siegel_signed_ratio_dichotomy
    (n : ℕ) (S_r : Finset ℕ) (epsSign : ℤ)
    (hS : ∀ p ∈ S_r, Nat.Prime p ∧ 3 ≤ p)
    (heps : epsSign = 1 ∨ epsSign = -1) :
    (umouInCriticalSiegelProgression n S_r epsSign →
      umouSiegelSignedRatioProd n S_r epsSign = -1) ∧
    (¬ umouInCriticalSiegelProgression n S_r epsSign →
      -(1 / 3 : ℚ) ≤ umouSiegelSignedRatioProd n S_r epsSign) := by
  have heps_abs : |(epsSign : ℚ)| = 1 := by
    rcases heps with rfl | rfl <;> norm_num
  constructor
  · intro hcrit
    unfold umouInCriticalSiegelProgression at hcrit
    unfold umouSiegelSignedRatioProd
    by_cases h_neg1 : epsSign = -1
    · simp only [h_neg1, ↓reduceIte] at hcrit
      rw [h_neg1]
      have h_prod_one : S_r.prod (umouSiegelLocalRatio n) = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        unfold umouSiegelLocalRatio
        have hd := hcrit p hp
        simp [hd]
      rw [h_prod_one]
      norm_num
    · simp only [h_neg1, ↓reduceIte] at hcrit
      rcases hcrit with ⟨rfl, h3_mem, h3_not_dvd, h_rest⟩
      rw [← Finset.insert_erase h3_mem, Finset.prod_insert (Finset.notMem_erase 3 S_r)]
      have h3_val : umouSiegelLocalRatio n 3 = -1 := by
        unfold umouSiegelLocalRatio
        simp only [h3_not_dvd, ↓reduceIte]
        norm_num
      have h_rest_one : (S_r.erase 3).prod (umouSiegelLocalRatio n) = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        unfold umouSiegelLocalRatio
        have hd := h_rest p hp
        simp [hd]
      rw [h3_val, h_rest_one]
      norm_num
  · intro hnot_crit
    by_cases h_all_gt3 : ∀ p ∈ S_r.erase 3, p ∣ 2 * n
    · have h_rest_one : (S_r.erase 3).prod (umouSiegelLocalRatio n) = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        unfold umouSiegelLocalRatio
        have hd := h_all_gt3 p hp
        simp [hd]
      by_cases h3_mem : 3 ∈ S_r
      · by_cases h3_dvd : 3 ∣ 2 * n
        · have h_all : ∀ p ∈ S_r, p ∣ 2 * n := by
            intro p hp
            by_cases hp3 : p = 3
            · subst hp3; exact h3_dvd
            · exact h_all_gt3 p (Finset.mem_erase.mpr ⟨hp3, hp⟩)
          have heps_ne_neg1 : epsSign ≠ -1 := by
            intro hneg
            apply hnot_crit
            unfold umouInCriticalSiegelProgression
            simp only [hneg, ↓reduceIte]
            exact h_all
          have heps1 : epsSign = 1 := by
            rcases heps with h1 | hneg
            · exact h1
            · exact False.elim (heps_ne_neg1 hneg)
          unfold umouSiegelSignedRatioProd
          rw [heps1]
          have h_prod_one : S_r.prod (umouSiegelLocalRatio n) = 1 := by
            apply Finset.prod_eq_one
            intro p hp
            unfold umouSiegelLocalRatio
            have hd := h_all p hp
            simp [hd]
          rw [h_prod_one]
          norm_num
        · have heps_ne1 : epsSign ≠ 1 := by
            intro h1
            apply hnot_crit
            unfold umouInCriticalSiegelProgression
            have h_ne_neg : epsSign ≠ -1 := by omega
            simp only [h_ne_neg, ↓reduceIte]
            exact ⟨h1, h3_mem, h3_dvd, h_all_gt3⟩
          have heps_neg1 : epsSign = -1 := by
            rcases heps with h1 | hneg
            · exact False.elim (heps_ne1 h1)
            · exact hneg
          unfold umouSiegelSignedRatioProd
          rw [heps_neg1, ← Finset.insert_erase h3_mem,
            Finset.prod_insert (Finset.notMem_erase 3 S_r), h_rest_one]
          have h3_val : umouSiegelLocalRatio n 3 = -1 := by
            unfold umouSiegelLocalRatio
            simp only [h3_dvd, ↓reduceIte]
            norm_num
          rw [h3_val]
          norm_num
      · have h_all : ∀ p ∈ S_r, p ∣ 2 * n := by
          intro p hp
          have hp_ne3 : p ≠ 3 := fun h3 => h3_mem (h3 ▸ hp)
          exact h_all_gt3 p (Finset.mem_erase.mpr ⟨hp_ne3, hp⟩)
        have heps_ne_neg1 : epsSign ≠ -1 := by
          intro hneg
          apply hnot_crit
          unfold umouInCriticalSiegelProgression
          simp only [hneg, ↓reduceIte]
          exact h_all
        have heps1 : epsSign = 1 := by
          rcases heps with h1 | hneg
          · exact h1
          · exact False.elim (heps_ne_neg1 hneg)
        unfold umouSiegelSignedRatioProd
        rw [heps1]
        have h_prod_one : S_r.prod (umouSiegelLocalRatio n) = 1 := by
          apply Finset.prod_eq_one
          intro p hp
          unfold umouSiegelLocalRatio
          have hd := h_all p hp
          simp [hd]
        rw [h_prod_one]
        norm_num
    · push Not at h_all_gt3
      rcases h_all_gt3 with ⟨q, hq_erase, hq_not_dvd⟩
      rcases Finset.mem_erase.mp hq_erase with ⟨hq_ne3, hq_mem⟩
      have hq_pr := hS q hq_mem
      have hq_abs : |umouSiegelLocalRatio n q| ≤ (1 / 3 : ℚ) :=
        (umou_siegel_local_ratio_abs_bounds n q hq_pr.1 hq_pr.2).2 hq_ne3 hq_not_dvd
      have h_rest_abs : |(S_r.erase q).prod (umouSiegelLocalRatio n)| ≤ 1 :=
        umou_siegel_ratio_prod_abs_le_one n (S_r.erase q)
          (fun p hp => hS p (Finset.mem_of_mem_erase hp))
      have h_abs_le : |umouSiegelSignedRatioProd n S_r epsSign| ≤ (1 / 3 : ℚ) := by
        unfold umouSiegelSignedRatioProd
        rw [← Finset.insert_erase hq_mem, Finset.prod_insert (Finset.notMem_erase q S_r),
          abs_mul, abs_mul, heps_abs, one_mul]
        calc
          |umouSiegelLocalRatio n q| * |(S_r.erase q).prod (umouSiegelLocalRatio n)|
            ≤ (1 / 3 : ℚ) * 1 := mul_le_mul hq_abs h_rest_abs (abs_nonneg _) (by norm_num)
          _ = (1 / 3 : ℚ) := by norm_num
      exact (abs_le.mp h_abs_le).1

/-- Theorem 44B.2 (`umou_twisted_siegel_singular_series_trichotomy`):
    Unconditional prime-product factorization of `umouTwistedSiegelSingularSeries`, combined
    smooth singular-series identity, and the **Complete Siegel Singular-Series Trichotomy**
    across all `I_siegel ∈ [0, 1]` and `P ≥ 7`:
    (1) Non-obstructing even character (`epsSign = 1 ∧ 3 ∉ S_r`): `¬ umouInCriticalSiegelProgression`
        holds for ALL `n`, and `umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel ≥ (2/3) * S_2 > 105/128`;
    (2) Off-critical-progression uniform survival (`¬ umouInCriticalSiegelProgression n S_r epsSign`):
        `umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel ≥ (2/3) * S_2 > 105/128` even at `I_siegel = 1`;
    (3) On-critical-progression exact cancellation (`umouInCriticalSiegelProgression n S_r epsSign`):
        `umouSiegelSignedRatioProd n S_r epsSign = -1` and
        `umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel = (1 - I_siegel) * S_2`. -/
theorem umou_twisted_siegel_singular_series_trichotomy :
    (∀ (n P : ℕ) (S_r : Finset ℕ) (epsSign : ℤ),
      (∀ p ∈ S_r, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ P) →
      umouTwistedSiegelSingularSeries n P S_r epsSign =
        (epsSign : ℚ) *
          (S_r.prod (fun p => ((p : ℚ) * (umouRamanujanInt p (2 * n) : ℚ)) / ((Nat.totient p : ℚ) ^ 2))) *
          ((((Finset.Icc 2 P).filter Nat.Prime) \ S_r).prod (umouLocalRamanujanFactor n))) ∧
    (∀ (n P : ℕ) (S_r : Finset ℕ) (epsSign : ℤ) (I_siegel : ℝ),
      umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel =
        (1 + (umouSiegelSignedRatioProd n S_r epsSign : ℝ) * I_siegel) *
          umouEulerSingularSeries P n) ∧
    (∀ (n P : ℕ) (S_r : Finset ℕ) (epsSign : ℤ) (I_siegel : ℝ),
      7 ≤ P →
      (∀ p ∈ S_r, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ P) →
      epsSign = 1 →
      3 ∉ S_r →
      0 ≤ I_siegel → I_siegel ≤ 1 →
      ¬ umouInCriticalSiegelProgression n S_r epsSign ∧
      (2 / 3 : ℝ) * umouEulerSingularSeries P n ≤
        umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel ∧
      (105 / 128 : ℝ) < umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel) ∧
    (∀ (n P : ℕ) (S_r : Finset ℕ) (epsSign : ℤ) (I_siegel : ℝ),
      7 ≤ P →
      (∀ p ∈ S_r, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ P) →
      (epsSign = 1 ∨ epsSign = -1) →
      0 ≤ I_siegel → I_siegel ≤ 1 →
      ¬ umouInCriticalSiegelProgression n S_r epsSign →
      (2 / 3 : ℝ) * umouEulerSingularSeries P n ≤
        umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel ∧
      (105 / 128 : ℝ) < umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel) ∧
    (∀ (n P : ℕ) (S_r : Finset ℕ) (epsSign : ℤ) (I_siegel : ℝ),
      (∀ p ∈ S_r, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ P) →
      (epsSign = 1 ∨ epsSign = -1) →
      umouInCriticalSiegelProgression n S_r epsSign →
      umouSiegelSignedRatioProd n S_r epsSign = -1 ∧
      umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel =
        (1 - I_siegel) * umouEulerSingularSeries P n) := by
  have h_comb_id :
      ∀ (n P : ℕ) (S_r : Finset ℕ) (epsSign : ℤ) (I_siegel : ℝ),
        umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel =
          (1 + (umouSiegelSignedRatioProd n S_r epsSign : ℝ) * I_siegel) *
            umouEulerSingularSeries P n := by
    intro n P S_r epsSign I_siegel
    have h_s2_cast : (umouEulerSingularSeriesRat n P : ℝ) = umouEulerSingularSeries P n := by
      unfold umouEulerSingularSeriesRat umouEulerSingularSeries
      rw [Rat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      exact umou_local_ramanujan_factor_cast_real n p (Finset.mem_filter.mp hp).2
    unfold umouSmoothCombinedSingularCoeff umouTwistedSiegelSingularSeries
    push_cast
    rw [h_s2_cast]
    ring
  have h_off_crit :
      ∀ (n P : ℕ) (S_r : Finset ℕ) (epsSign : ℤ) (I_siegel : ℝ),
        7 ≤ P →
        (∀ p ∈ S_r, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ P) →
        (epsSign = 1 ∨ epsSign = -1) →
        0 ≤ I_siegel → I_siegel ≤ 1 →
        ¬ umouInCriticalSiegelProgression n S_r epsSign →
        (2 / 3 : ℝ) * umouEulerSingularSeries P n ≤
          umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel ∧
        (105 / 128 : ℝ) < umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel := by
    intro n P S_r epsSign I_siegel hP7 hS heps hI0 hI1 hnot_crit
    have hS_base : ∀ p ∈ S_r, Nat.Prime p ∧ 3 ≤ p :=
      fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩
    have h_ratio_q : -(1 / 3 : ℚ) ≤ umouSiegelSignedRatioProd n S_r epsSign :=
      (umou_siegel_signed_ratio_dichotomy n S_r epsSign hS_base heps).2 hnot_crit
    have h_ratio_r : -(1 / 3 : ℝ) ≤ (umouSiegelSignedRatioProd n S_r epsSign : ℝ) := by
      have h_tmp : ((-(1 / 3 : ℚ)) : ℝ) ≤ (umouSiegelSignedRatioProd n S_r epsSign : ℝ) := by
        exact_mod_cast h_ratio_q
      simpa using h_tmp
    have h_factor_ge :
        (2 / 3 : ℝ) ≤ 1 + (umouSiegelSignedRatioProd n S_r epsSign : ℝ) * I_siegel := by
      nlinarith
    have h_s2_gt : (315 / 256 : ℝ) < umouEulerSingularSeries P n :=
      (umou_kluyver_local_product_eq_euler_singular_series.2.2.2.2 n P hP7).2
    have h_s2_nonneg : (0 : ℝ) ≤ umouEulerSingularSeries P n := by linarith
    have h_lo :
        (2 / 3 : ℝ) * umouEulerSingularSeries P n ≤
          umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel := by
      rw [h_comb_id]
      exact mul_le_mul_of_nonneg_right h_factor_ge h_s2_nonneg
    refine ⟨h_lo, ?_⟩
    linarith
  refine ⟨?_, h_comb_id, ?_, h_off_crit, ?_⟩
  · intro n P S_r epsSign hS
    have h_sub : S_r ⊆ (Finset.Icc 2 P).filter Nat.Prime := by
      intro p hp
      rcases hS p hp with ⟨hpr, hp3, hpP⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpP⟩, hpr⟩
    unfold umouTwistedSiegelSingularSeries umouSiegelSignedRatioProd umouEulerSingularSeriesRat
    rw [← Finset.prod_sdiff h_sub]
    have h_prod_mul :
        S_r.prod (umouSiegelLocalRatio n) * S_r.prod (umouLocalRamanujanFactor n) =
          S_r.prod (fun p =>
            ((p : ℚ) * (umouRamanujanInt p (2 * n) : ℚ)) / ((Nat.totient p : ℚ) ^ 2)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      exact (umou_twisted_prime_factor_eq_ratio_mul_local n p (hS p hp).1 (hS p hp).2.1).symm
    calc
      (epsSign : ℚ) * S_r.prod (umouSiegelLocalRatio n) *
          ((((Finset.Icc 2 P).filter Nat.Prime) \ S_r).prod (umouLocalRamanujanFactor n) *
            S_r.prod (umouLocalRamanujanFactor n))
        = (epsSign : ℚ) *
            (S_r.prod (umouSiegelLocalRatio n) * S_r.prod (umouLocalRamanujanFactor n)) *
            ((((Finset.Icc 2 P).filter Nat.Prime) \ S_r).prod (umouLocalRamanujanFactor n)) := by ring
      _ = (epsSign : ℚ) *
            (S_r.prod (fun p =>
              ((p : ℚ) * (umouRamanujanInt p (2 * n) : ℚ)) / ((Nat.totient p : ℚ) ^ 2))) *
            ((((Finset.Icc 2 P).filter Nat.Prime) \ S_r).prod (umouLocalRamanujanFactor n)) := by
          rw [h_prod_mul]
  · intro n P S_r epsSign I_siegel hP7 hS heps1 h3_not_mem hI0 hI1
    have hnot_crit : ¬ umouInCriticalSiegelProgression n S_r epsSign := by
      unfold umouInCriticalSiegelProgression
      have h_ne_neg : (1 : ℤ) ≠ -1 := by decide
      rw [heps1]
      simp only [h_ne_neg, ↓reduceIte]
      intro h
      exact h3_not_mem h.2.1
    have h_bounds := h_off_crit n P S_r epsSign I_siegel hP7 hS (Or.inl heps1) hI0 hI1 hnot_crit
    exact ⟨hnot_crit, h_bounds.1, h_bounds.2⟩
  · intro n P S_r epsSign I_siegel hS heps hcrit
    have hS_base : ∀ p ∈ S_r, Nat.Prime p ∧ 3 ≤ p :=
      fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩
    have h_neg1 : umouSiegelSignedRatioProd n S_r epsSign = -1 :=
      (umou_siegel_signed_ratio_dichotomy n S_r epsSign hS_base heps).1 hcrit
    refine ⟨h_neg1, ?_⟩
    rw [h_comb_id, h_neg1]
    push_cast
    ring

/-! ## Section 3: Logarithmic Zero-Free Gap Extraction (`1 - β₁ ≥ Δ / (2 log X)`) -/

/-- Theorem 44B.3 (`umou_siegel_kernel_log_gap_extraction`):
    Unconditional real-analytic extraction of an explicit zero-free gap `1 - β₁ ≥ Δ / (2 * log X) > 0`
    from any witness `n_star` (`2 ≤ 2 * n_star ≤ X`) satisfying the Archimedean Siegel-kernel lower bound
    `(2 * n_star) ^ (2 * β₁ - 2) ≤ I_siegel` together with a strict cancellation gap `0 < Δ ≤ 1 - I_siegel`
    (`Δ < 1`), proved via `Real.add_one_le_exp (-Δ)`. -/
theorem umou_siegel_kernel_log_gap_extraction
    (X n_star : ℕ)
    (β₁ I_siegel Δ : ℝ)
    (_hβ_lo : (1 / 2 : ℝ) ≤ β₁)
    (_hβ_hi : β₁ < 1)
    (h2n_ge2 : 2 ≤ 2 * n_star)
    (h2n_le_X : 2 * n_star ≤ X)
    (hΔ_pos : 0 < Δ)
    (hΔ_lt1 : Δ < 1)
    (h_kernel_lo : (((2 * n_star : ℕ) : ℝ)) ^ (2 * β₁ - 2) ≤ I_siegel)
    (h_cancel_gap : Δ ≤ 1 - I_siegel) :
    (- Real.log (1 - Δ)) / (2 * Real.log (((2 * n_star : ℕ) : ℝ))) ≤ 1 - β₁ ∧
    Δ / (2 * Real.log (X : ℝ)) ≤
      (- Real.log (1 - Δ)) / (2 * Real.log (((2 * n_star : ℕ) : ℝ))) ∧
    Δ / (2 * Real.log (X : ℝ)) ≤ 1 - β₁ ∧
    0 < Δ / (2 * Real.log (X : ℝ)) := by
  have hu_ge2_raw : (2 : ℝ) ≤ ((2 * n_star : ℕ) : ℝ) := by exact_mod_cast h2n_ge2
  have hu_le_X_raw : ((2 * n_star : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2n_le_X
  set u : ℝ := ((2 * n_star : ℕ) : ℝ)
  have hu_ge2 : (2 : ℝ) ≤ u := hu_ge2_raw
  have hu_gt1 : (1 : ℝ) < u := by linarith
  have hu_pos : (0 : ℝ) < u := by linarith
  have hu_le_X : u ≤ (X : ℝ) := hu_le_X_raw
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := lt_of_lt_of_le hu_gt1 hu_le_X
  have hlog_u_pos : 0 < Real.log u := Real.log_pos hu_gt1
  have hlog_X_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_gt1
  have hlog_u_le_X : Real.log u ≤ Real.log (X : ℝ) := Real.log_le_log hu_pos hu_le_X
  have h1m_pos : 0 < 1 - Δ := by linarith
  have h_rpow_le : u ^ (2 * β₁ - 2) ≤ 1 - Δ := by linarith
  have h_rpow_pos : 0 < u ^ (2 * β₁ - 2) := Real.rpow_pos_of_pos hu_pos (2 * β₁ - 2)
  have h_log_rpow : (2 * β₁ - 2) * Real.log u ≤ Real.log (1 - Δ) := by
    rw [← Real.log_rpow hu_pos (2 * β₁ - 2)]
    exact Real.log_le_log h_rpow_pos h_rpow_le
  have h_step1 : (- Real.log (1 - Δ)) / (2 * Real.log u) ≤ 1 - β₁ := by
    rw [div_le_iff₀ (by linarith : 0 < 2 * Real.log u)]
    linarith
  have h_one_sub_le_exp : 1 - Δ ≤ Real.exp (-Δ) := by
    have h_exp := Real.add_one_le_exp (-Δ)
    linarith
  have h_log_le_neg : Real.log (1 - Δ) ≤ -Δ := by
    have h_tmp := Real.log_le_log h1m_pos h_one_sub_le_exp
    rwa [Real.log_exp] at h_tmp
  have h_delta_le_neg_log : Δ ≤ - Real.log (1 - Δ) := by linarith
  have h_step2a : Δ / (2 * Real.log u) ≤ (- Real.log (1 - Δ)) / (2 * Real.log u) :=
    div_le_div_of_nonneg_right h_delta_le_neg_log (by linarith : 0 ≤ 2 * Real.log u)
  have h_step2b : Δ / (2 * Real.log (X : ℝ)) ≤ Δ / (2 * Real.log u) :=
    div_le_div_of_nonneg_left (le_of_lt hΔ_pos)
      (by linarith : 0 < 2 * Real.log u) (by linarith : 2 * Real.log u ≤ 2 * Real.log (X : ℝ))
  have h_step2 : Δ / (2 * Real.log (X : ℝ)) ≤ (- Real.log (1 - Δ)) / (2 * Real.log u) :=
    le_trans h_step2b h_step2a
  exact ⟨h_step1, h_step2, le_trans h_step2 h_step1, div_pos hΔ_pos (by linarith)⟩

/-! ## Section 4: Bhowmik–Grimmelt Smooth Decomposition & Sparse Goldbach ↔ Siegel-Zero Equivalence -/

/-- Conditional analytic bridge encapsulating the Bhowmik–Grimmelt (`arXiv:2607.27282v2`) smooth
    major-arc zero decomposition on a finite target window `W_win`:
    `R_prime n = umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel * (2n) + E_rem n`,
    separating the untwisted Euler singular series + possible Siegel-zero twisted main term from
    the non-exceptional zero/minor-arc remainder `E_rem n`. -/
structure UmouBhowmikGrimmeltSmoothDecomposition
    (W_win : Finset ℕ)
    (R_prime E_rem : ℕ → ℝ)
    (P : ℕ)
    (S_r : Finset ℕ)
    (epsSign : ℤ)
    (I_siegel : ℝ) : Prop where
  hP7 : 7 ≤ P
  hS_r : ∀ p ∈ S_r, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ P
  h_eps : epsSign = 1 ∨ epsSign = -1
  hI_lo : 0 ≤ I_siegel
  hI_hi : I_siegel ≤ 1
  h_decomp :
    ∀ n ∈ W_win,
      R_prime n =
        umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel * (2 * n : ℝ) + E_rem n

/-- Subset of a critical progression `P_crit` where `R_prime n` falls below `c_sparse * S_2(2n) * (2n)`. -/
noncomputable def umouSparseGoldbachDeficientSet
    (P_crit : Finset ℕ) (R_prime : ℕ → ℝ) (P : ℕ) (c_sparse : ℝ) : Finset ℕ :=
  P_crit.filter (fun n => R_prime n < c_sparse * umouEulerSingularSeries P n * (2 * n : ℝ))

/-- Subset of a critical progression `P_crit` where `|E_rem n|` exceeds `eta_rem * S_2(2n) * (2n)`. -/
noncomputable def umouSmoothLargeRemainderSet
    (P_crit : Finset ℕ) (E_rem : ℕ → ℝ) (P : ℕ) (eta_rem : ℝ) : Finset ℕ :=
  P_crit.filter (fun n => eta_rem * umouEulerSingularSeries P n * (2 * n : ℝ) < |E_rem n|)

/-- Finite pigeonhole witness lemma: if two filtered bad subsets `A, B ⊆ S` satisfy
    `A.card + B.card < S.card`, there exists an element `x ∈ S` belonging to neither `A` nor `B`. -/
theorem umou_finset_pigeonhole_outside_two
    {α : Type*} [DecidableEq α] {S A B : Finset α}
    (h_card : A.card + B.card < S.card) :
    ∃ x ∈ S, x ∉ A ∧ x ∉ B := by
  have h_union_lt : (A ∪ B).card < S.card :=
    lt_of_le_of_lt (Finset.card_union_le A B) h_card
  by_contra h_none
  push Not at h_none
  have h_sub : S ⊆ A ∪ B := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left B hxA
    · exact Finset.mem_union_right A (h_none x hx hxA)
  exact absurd (Finset.card_le_card h_sub) (not_le_of_gt h_union_lt)

/-- Theorem 44B.4 (`umou_bhowmik_grimmelt_sparse_goldbach_siegel_equivalence`):
    Under `UmouBhowmikGrimmeltSmoothDecomposition`, formalizes the complete bidirectional reduction
    between sparse critical-progression Goldbach lower bounds and Siegel-zero exclusion:
    (1) **Forward Siegel-gap → Uniform Goldbach positivity**: `0 < δ_siegel ≤ 1 - I_siegel` forces
        `umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel ≥ min (2/3) δ_siegel * S_2(2n)`
        uniformly for ALL `n` (both inside and outside the critical progression);
    (2) **Inverse Sparse Goldbach → Pigeonhole Witness → Quantitative Siegel-Zero Exclusion**:
        whenever `Deficient.card + BadRem.card < P_crit.card` on the critical progression `P_crit ⊆ W_win`
        with `0 < c_sparse - eta_rem < 1` and `(2n)^(2β₁ - 2) ≤ I_siegel`, there exists `n_star ∈ P_crit`
        forcing `1 - I_siegel ≥ c_sparse - eta_rem` and `1 - β₁ ≥ (c_sparse - eta_rem) / (2 * log X) > 0`;
    (3) **Bidirectional Equivalence Kernel (`↔`)**: two-sided quantitative sandwich for bounded
        remainders `|E_rem n| ≤ eta_rem * S_2(2n) * (2n)`, collapsing at `E_rem ≡ 0` to the exact
        logical equivalence `(∀ n ∈ P_crit, R_prime n ≥ Δ * S_2(2n) * (2n)) ↔ 1 - I_siegel ≥ Δ`. -/
theorem umou_bhowmik_grimmelt_sparse_goldbach_siegel_equivalence
    (W_win : Finset ℕ)
    (R_prime E_rem : ℕ → ℝ)
    (P : ℕ)
    (S_r : Finset ℕ)
    (epsSign : ℤ)
    (I_siegel : ℝ)
    (BG : UmouBhowmikGrimmeltSmoothDecomposition W_win R_prime E_rem P S_r epsSign I_siegel) :
    (∀ (δ_siegel : ℝ) (n : ℕ),
      0 < δ_siegel →
      δ_siegel ≤ 1 - I_siegel →
      min (2 / 3 : ℝ) δ_siegel * umouEulerSingularSeries P n ≤
        umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel ∧
      min (2 / 3 : ℝ) δ_siegel * (315 / 256 : ℝ) <
        umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel) ∧
    (∀ (P_crit : Finset ℕ) (X : ℕ) (β₁ c_sparse eta_rem : ℝ),
      P_crit ⊆ W_win →
      (∀ n ∈ P_crit, umouInCriticalSiegelProgression n S_r epsSign ∧ 2 ≤ 2 * n ∧ 2 * n ≤ X) →
      (1 / 2 : ℝ) ≤ β₁ → β₁ < 1 →
      0 < c_sparse - eta_rem → c_sparse - eta_rem < 1 →
      (∀ n ∈ P_crit, (((2 * n : ℕ) : ℝ)) ^ (2 * β₁ - 2) ≤ I_siegel) →
      (umouSparseGoldbachDeficientSet P_crit R_prime P c_sparse).card +
        (umouSmoothLargeRemainderSet P_crit E_rem P eta_rem).card < P_crit.card →
      ∃ n_star ∈ P_crit,
        c_sparse * umouEulerSingularSeries P n_star * (2 * n_star : ℝ) ≤ R_prime n_star ∧
        |E_rem n_star| ≤ eta_rem * umouEulerSingularSeries P n_star * (2 * n_star : ℝ) ∧
        c_sparse - eta_rem ≤ 1 - I_siegel ∧
        (c_sparse - eta_rem) / (2 * Real.log (X : ℝ)) ≤ 1 - β₁ ∧
        0 < (c_sparse - eta_rem) / (2 * Real.log (X : ℝ))) ∧
    (∀ (P_crit : Finset ℕ) (Δ eta_rem : ℝ),
      P_crit.Nonempty →
      P_crit ⊆ W_win →
      (∀ n ∈ P_crit,
        umouInCriticalSiegelProgression n S_r epsSign ∧
        1 ≤ n ∧
        |E_rem n| ≤ eta_rem * umouEulerSingularSeries P n * (2 * n : ℝ)) →
      ((∃ n_star ∈ P_crit,
          (Δ + eta_rem) * umouEulerSingularSeries P n_star * (2 * n_star : ℝ) ≤ R_prime n_star) →
        Δ ≤ 1 - I_siegel) ∧
      (Δ + 2 * eta_rem ≤ 1 - I_siegel →
        ∀ n ∈ P_crit,
          (Δ + eta_rem) * umouEulerSingularSeries P n * (2 * n : ℝ) ≤ R_prime n)) ∧
    (∀ (P_crit : Finset ℕ) (Δ : ℝ),
      P_crit.Nonempty →
      P_crit ⊆ W_win →
      (∀ n ∈ P_crit, umouInCriticalSiegelProgression n S_r epsSign ∧ 1 ≤ n ∧ E_rem n = 0) →
      ((∀ n ∈ P_crit, Δ * umouEulerSingularSeries P n * (2 * n : ℝ) ≤ R_prime n) ↔
        Δ ≤ 1 - I_siegel)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro δ_siegel n hδ_pos hδ_gap
    have h_s2_gt : (315 / 256 : ℝ) < umouEulerSingularSeries P n :=
      (umou_kluyver_local_product_eq_euler_singular_series.2.2.2.2 n P BG.hP7).2
    have h_s2_pos : (0 : ℝ) < umouEulerSingularSeries P n := by linarith
    have h_min_pos : 0 < min (2 / 3 : ℝ) δ_siegel := lt_min (by norm_num) hδ_pos
    have h_coeff_ge :
        min (2 / 3 : ℝ) δ_siegel * umouEulerSingularSeries P n ≤
          umouSmoothCombinedSingularCoeff n P S_r epsSign I_siegel := by
      by_cases hcrit : umouInCriticalSiegelProgression n S_r epsSign
      · have h_on :=
          (umou_twisted_siegel_singular_series_trichotomy.2.2.2.2
            n P S_r epsSign I_siegel BG.hS_r BG.h_eps hcrit).2
        rw [h_on]
        have h_min_le : min (2 / 3 : ℝ) δ_siegel ≤ 1 - I_siegel :=
          le_trans (min_le_right _ _) hδ_gap
        exact mul_le_mul_of_nonneg_right h_min_le (le_of_lt h_s2_pos)
      · have h_off :=
          (umou_twisted_siegel_singular_series_trichotomy.2.2.2.1
            n P S_r epsSign I_siegel BG.hP7 BG.hS_r BG.h_eps BG.hI_lo BG.hI_hi hcrit).1
        have h_min_le :
            min (2 / 3 : ℝ) δ_siegel * umouEulerSingularSeries P n ≤
              (2 / 3 : ℝ) * umouEulerSingularSeries P n :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt h_s2_pos)
        exact le_trans h_min_le h_off
    refine ⟨h_coeff_ge, ?_⟩
    have h_strict :
        min (2 / 3 : ℝ) δ_siegel * (315 / 256 : ℝ) <
          min (2 / 3 : ℝ) δ_siegel * umouEulerSingularSeries P n :=
      mul_lt_mul_of_pos_left h_s2_gt h_min_pos
    exact lt_of_lt_of_le h_strict h_coeff_ge
  · intro P_crit X β₁ c_sparse eta_rem h_sub h_crit_win hβ_lo hβ_hi hΔ_pos hΔ_lt1 h_kern h_card
    rcases umou_finset_pigeonhole_outside_two h_card with ⟨n_star, hn_mem, hn_not_def, hn_not_bad⟩
    rcases h_crit_win n_star hn_mem with ⟨h_on_crit, h2n_ge2, h2n_le_X⟩
    have h_r_lo :
        c_sparse * umouEulerSingularSeries P n_star * (2 * n_star : ℝ) ≤ R_prime n_star := by
      unfold umouSparseGoldbachDeficientSet at hn_not_def
      simp only [Finset.mem_filter, hn_mem, true_and, not_lt] at hn_not_def
      exact hn_not_def
    have h_e_hi :
        |E_rem n_star| ≤ eta_rem * umouEulerSingularSeries P n_star * (2 * n_star : ℝ) := by
      unfold umouSmoothLargeRemainderSet at hn_not_bad
      simp only [Finset.mem_filter, hn_mem, true_and, not_lt] at hn_not_bad
      exact hn_not_bad
    have h_decomp_star := BG.h_decomp n_star (h_sub hn_mem)
    have h_coeff_star :=
      (umou_twisted_siegel_singular_series_trichotomy.2.2.2.2
        n_star P S_r epsSign I_siegel BG.hS_r BG.h_eps h_on_crit).2
    have h_s2_gt : (315 / 256 : ℝ) < umouEulerSingularSeries P n_star :=
      (umou_kluyver_local_product_eq_euler_singular_series.2.2.2.2 n_star P BG.hP7).2
    have h2n_pos : (0 : ℝ) < (2 * n_star : ℝ) := by
      have h_nat : (0 : ℕ) < 2 * n_star := by omega
      exact_mod_cast h_nat
    have h_scale_pos : 0 < umouEulerSingularSeries P n_star * (2 * n_star : ℝ) :=
      mul_pos (by linarith) h2n_pos
    have h_e_upper :
        E_rem n_star ≤ eta_rem * umouEulerSingularSeries P n_star * (2 * n_star : ℝ) :=
      le_trans (le_abs_self _) h_e_hi
    have h_prod_ineq :
        (c_sparse - eta_rem) * (umouEulerSingularSeries P n_star * (2 * n_star : ℝ)) ≤
          (1 - I_siegel) * (umouEulerSingularSeries P n_star * (2 * n_star : ℝ)) := by
      rw [h_coeff_star] at h_decomp_star
      linarith
    have h_gap : c_sparse - eta_rem ≤ 1 - I_siegel :=
      le_of_mul_le_mul_right h_prod_ineq h_scale_pos
    have h_log_gap :=
      umou_siegel_kernel_log_gap_extraction X n_star β₁ I_siegel (c_sparse - eta_rem)
        hβ_lo hβ_hi h2n_ge2 h2n_le_X hΔ_pos hΔ_lt1 (h_kern n_star hn_mem) h_gap
    exact ⟨n_star, hn_mem, h_r_lo, h_e_hi, h_gap, h_log_gap.2.2.1, h_log_gap.2.2.2⟩
  · intro P_crit Δ eta_rem _h_nonempty h_sub h_crit_rem
    constructor
    · rintro ⟨n_star, hn_mem, h_r_lo⟩
      rcases h_crit_rem n_star hn_mem with ⟨h_on_crit, hn1, h_e_hi⟩
      have h_decomp_star := BG.h_decomp n_star (h_sub hn_mem)
      have h_coeff_star :=
        (umou_twisted_siegel_singular_series_trichotomy.2.2.2.2
          n_star P S_r epsSign I_siegel BG.hS_r BG.h_eps h_on_crit).2
      have h_s2_gt : (315 / 256 : ℝ) < umouEulerSingularSeries P n_star :=
        (umou_kluyver_local_product_eq_euler_singular_series.2.2.2.2 n_star P BG.hP7).2
      have h2n_pos : (0 : ℝ) < (2 * n_star : ℝ) := by
        have h_nat : (0 : ℕ) < 2 * n_star := by omega
        exact_mod_cast h_nat
      have h_scale_pos : 0 < umouEulerSingularSeries P n_star * (2 * n_star : ℝ) :=
        mul_pos (by linarith) h2n_pos
      have h_e_upper :
          E_rem n_star ≤ eta_rem * umouEulerSingularSeries P n_star * (2 * n_star : ℝ) :=
        le_trans (le_abs_self _) h_e_hi
      have h_prod_ineq :
          Δ * (umouEulerSingularSeries P n_star * (2 * n_star : ℝ)) ≤
            (1 - I_siegel) * (umouEulerSingularSeries P n_star * (2 * n_star : ℝ)) := by
        rw [h_coeff_star] at h_decomp_star
        linarith
      exact le_of_mul_le_mul_right h_prod_ineq h_scale_pos
    · intro h_gap n hn_mem
      rcases h_crit_rem n hn_mem with ⟨h_on_crit, hn1, h_e_hi⟩
      have h_decomp_n := BG.h_decomp n (h_sub hn_mem)
      have h_coeff_n :=
        (umou_twisted_siegel_singular_series_trichotomy.2.2.2.2
          n P S_r epsSign I_siegel BG.hS_r BG.h_eps h_on_crit).2
      have h_s2_gt : (315 / 256 : ℝ) < umouEulerSingularSeries P n :=
        (umou_kluyver_local_product_eq_euler_singular_series.2.2.2.2 n P BG.hP7).2
      have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by
        have h_nat : (0 : ℕ) < 2 * n := by omega
        exact_mod_cast h_nat
      have h_scale_nonneg : 0 ≤ umouEulerSingularSeries P n * (2 * n : ℝ) :=
        le_of_lt (mul_pos (by linarith) h2n_pos)
      have h_e_lower :
          -(eta_rem * umouEulerSingularSeries P n * (2 * n : ℝ)) ≤ E_rem n :=
        (abs_le.mp h_e_hi).1
      have h_main_ge :
          (Δ + 2 * eta_rem) * (umouEulerSingularSeries P n * (2 * n : ℝ)) ≤
            (1 - I_siegel) * (umouEulerSingularSeries P n * (2 * n : ℝ)) :=
        mul_le_mul_of_nonneg_right h_gap h_scale_nonneg
      rw [h_decomp_n, h_coeff_n]
      linarith
  · intro P_crit Δ h_nonempty h_sub h_crit_zero
    constructor
    · intro h_all
      rcases h_nonempty with ⟨n_star, hn_mem⟩
      rcases h_crit_zero n_star hn_mem with ⟨h_on_crit, hn1, h_e0⟩
      have h_decomp_star := BG.h_decomp n_star (h_sub hn_mem)
      have h_coeff_star :=
        (umou_twisted_siegel_singular_series_trichotomy.2.2.2.2
          n_star P S_r epsSign I_siegel BG.hS_r BG.h_eps h_on_crit).2
      have h_s2_gt : (315 / 256 : ℝ) < umouEulerSingularSeries P n_star :=
        (umou_kluyver_local_product_eq_euler_singular_series.2.2.2.2 n_star P BG.hP7).2
      have h2n_pos : (0 : ℝ) < (2 * n_star : ℝ) := by
        have h_nat : (0 : ℕ) < 2 * n_star := by omega
        exact_mod_cast h_nat
      have h_scale_pos : 0 < umouEulerSingularSeries P n_star * (2 * n_star : ℝ) :=
        mul_pos (by linarith) h2n_pos
      have h_r_lo := h_all n_star hn_mem
      rw [h_decomp_star, h_coeff_star, h_e0, add_zero] at h_r_lo
      have h_prod_ineq :
          Δ * (umouEulerSingularSeries P n_star * (2 * n_star : ℝ)) ≤
            (1 - I_siegel) * (umouEulerSingularSeries P n_star * (2 * n_star : ℝ)) := by
        linarith
      exact le_of_mul_le_mul_right h_prod_ineq h_scale_pos
    · intro h_gap n hn_mem
      rcases h_crit_zero n hn_mem with ⟨h_on_crit, hn1, h_e0⟩
      have h_decomp_n := BG.h_decomp n (h_sub hn_mem)
      have h_coeff_n :=
        (umou_twisted_siegel_singular_series_trichotomy.2.2.2.2
          n P S_r epsSign I_siegel BG.hS_r BG.h_eps h_on_crit).2
      have h_s2_gt : (315 / 256 : ℝ) < umouEulerSingularSeries P n :=
        (umou_kluyver_local_product_eq_euler_singular_series.2.2.2.2 n P BG.hP7).2
      have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by
        have h_nat : (0 : ℕ) < 2 * n := by omega
        exact_mod_cast h_nat
      have h_scale_nonneg : 0 ≤ umouEulerSingularSeries P n * (2 * n : ℝ) :=
        le_of_lt (mul_pos (by linarith) h2n_pos)
      have h_main_ge :
          Δ * (umouEulerSingularSeries P n * (2 * n : ℝ)) ≤
            (1 - I_siegel) * (umouEulerSingularSeries P n * (2 * n : ℝ)) :=
        mul_le_mul_of_nonneg_right h_gap h_scale_nonneg
      rw [h_decomp_n, h_coeff_n, h_e0, add_zero]
      linarith

/-! ## Section 5: Stage 4AB Synthesis -/

/-- Theorem 44B.5 (`umou_45module_stage4ab_complete_synthesis`):
    Synthesis uniting Stage 3 All-`n` Zero-Tail Three-Bridge Core, Stage 4A Discrete Bessel `L^4`
    + Pintz–Althöfer `min(7/12, g(θ))` Exceptional Set + GRH `1/2` Barrier, and Stage 4B
    Kluyver–Ramanujan Local Product Identity, Siegel Singular-Series Trichotomy, and
    Bhowmik–Grimmelt Sparse Goldbach ↔ Siegel-Zero Exclusion Equivalence. -/
theorem umou_45module_stage4ab_complete_synthesis :
    (∀ (Q_set : ℕ → Finset ℕ) (Arc : ℕ → ℕ → ℕ → Finset ℕ)
       (I_arch : ℕ → ℝ) (E_sw : ℕ → ℕ → ℕ → ℝ)
       (etaDual thetaGoldbach epsSW epsMinor : ℝ),
      UmouStage3RamanujanRefinedCore Q_set Arc I_arch E_sw 10000
        etaDual thetaGoldbach epsSW epsMinor (1 / 4 : ℝ) →
      (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture) ∧
    ((∀ X : ℕ, X < 10000 → umouGoldbachExceptionalCount X = 0) ∧
     (umouPintzAlthoferEnvelope (1 / 2 : ℝ) = (1 / 2 : ℝ) ∧
      umouPintzAlthoferEnvelope (2 / 3 : ℝ) = (7 / 12 : ℝ)) ∧
     (∀ (θ ε : ℝ),
       (1 / 2 : ℝ) ≤ θ → θ ≤ (7 / 8 : ℝ) →
       0 < ε → ε ≤ (1 / 4 : ℝ) →
       UmouPintzAlthoferUnifiedHypothesis θ ε →
       umouPintzAlthoferEnvelope θ + ε - 1 ≤ -(1 / 6 : ℝ) ∧
       ∃ C_unif : ℝ, 0 ≤ C_unif ∧
         ∀ X : ℕ, 2 ≤ X →
           (umouGoldbachExceptionalCount X : ℝ) ≤
             C_unif * ((X : ℝ) ^ (umouPintzAlthoferEnvelope θ + ε)))) ∧
    (∀ n P : ℕ, 7 ≤ P →
      (umouEulerSingularSeriesRat n P : ℝ) = umouEulerSingularSeries P n ∧
      (315 / 256 : ℚ) < umouEulerSingularSeriesRat n P) ∧
    (∀ (W_win P_crit : Finset ℕ) (R_prime E_rem : ℕ → ℝ)
       (P X : ℕ) (S_r : Finset ℕ) (epsSign : ℤ)
       (I_siegel β₁ c_sparse eta_rem : ℝ),
      UmouBhowmikGrimmeltSmoothDecomposition W_win R_prime E_rem P S_r epsSign I_siegel →
      P_crit ⊆ W_win →
      (∀ n ∈ P_crit, umouInCriticalSiegelProgression n S_r epsSign ∧ 2 ≤ 2 * n ∧ 2 * n ≤ X) →
      (1 / 2 : ℝ) ≤ β₁ → β₁ < 1 →
      0 < c_sparse - eta_rem → c_sparse - eta_rem < 1 →
      (∀ n ∈ P_crit, (((2 * n : ℕ) : ℝ)) ^ (2 * β₁ - 2) ≤ I_siegel) →
      (umouSparseGoldbachDeficientSet P_crit R_prime P c_sparse).card +
        (umouSmoothLargeRemainderSet P_crit E_rem P eta_rem).card < P_crit.card →
      c_sparse - eta_rem ≤ 1 - I_siegel ∧
      (c_sparse - eta_rem) / (2 * Real.log (X : ℝ)) ≤ 1 - β₁ ∧
      0 < (c_sparse - eta_rem) / (2 * Real.log (X : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q_set Arc I_arch E_sw etaDual thetaGoldbach epsSW epsMinor R
    exact umou_43module_stage3_ramanujan_all_n_zero_tail_goldbach
      Q_set Arc I_arch E_sw etaDual thetaGoldbach epsSW epsMinor R
  · refine ⟨umou_44module_stage4a_exceptional_set_and_grh_barrier_synthesis.1, ?_, ?_⟩
    · unfold umouPintzAlthoferEnvelope umouPintzAlthoferG
      constructor <;> norm_num
    · intro θ ε hθ_lo hθ_hi hε_pos hε_hi H
      rcases umou_44module_stage4a_exceptional_set_and_grh_barrier_synthesis.2.2.2
        θ ε hθ_lo hθ_hi hε_pos hε_hi H with ⟨h_exp, C_unif, hC_nn, h_all⟩
      exact ⟨h_exp, C_unif, hC_nn, fun X hX2 => (h_all X hX2).1⟩
  · intro n P hP7
    exact ⟨(umou_kluyver_local_product_eq_euler_singular_series.2.2.2.1 n P (by omega)).2,
      (umou_kluyver_local_product_eq_euler_singular_series.2.2.2.2 n P hP7).1⟩
  · intro W_win P_crit R_prime E_rem P X S_r epsSign I_siegel β₁ c_sparse eta_rem
      BG h_sub h_crit hβ_lo hβ_hi hΔ_pos hΔ_lt1 h_kern h_card
    rcases (umou_bhowmik_grimmelt_sparse_goldbach_siegel_equivalence
      W_win R_prime E_rem P S_r epsSign I_siegel BG).2.1
      P_crit X β₁ c_sparse eta_rem h_sub h_crit hβ_lo hβ_hi hΔ_pos hΔ_lt1 h_kern h_card
      with ⟨_n_star, _hn_mem, _hr_lo, _he_hi, h_gap, h_beta_gap, h_pos⟩
    exact ⟨h_gap, h_beta_gap, h_pos⟩

end Goldbach.UmouStage4SmoothRamanujanSiegelEquivalence
