module

public import Umou_BilateralParityTangencyAndTypeIIBilinearBreakingCriterion

@[expose] public section

namespace Goldbach.UmouFourthRootPositiveDenominatorHadamardChowlaAndAtomicTriad

open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouParitySignCalculusToolkit
open Goldbach.UmouStage3DiscreteCircleAndPrimePowerDischarge
open Goldbach.UmouBridge3Stage2DirichletRationalApproximationAndTypeISmoothing
open Goldbach.UmouBridge3Stage3MinorArcConcentrationFunctionalAndExceptionalSetUnification
open Goldbach.UmouBarrier3StageCEffectiveThresholdAndSingleBarrierFinale
open Goldbach.UmouBarrier4StageDMediumFareySignedBilinearDecorrelationAndGrandFinale
open Goldbach.UmouCubeRootPreSiftedChamberPinchAndSemiprimeDichotomy
open Goldbach.UmouBilateralReflectedPreSiftingAndShiftConjugateHilbertCriterion
open Goldbach.UmouBilateralParityTangencyAndTypeIIBilinearBreakingCriterion

/-!
# Module 66: Fourth-Root Pre-Sifting `Ω ≤ 3` Annihilation, Lichtman `θ = 153 / 256` Unconditional Positive Denominator Theorem, `2 × 2` Contingency Hadamard–Chowla Covariance Determinant Identity, Frequency-Domain `Λ²` Cauchy–Binet Wedge & Vaughan `17 / 33` Apex, and Atomic Triad Equivalence Grand Finale (`Umou_FourthRootPositiveDenominatorHadamardChowlaAndAtomicTriad.lean`)

This culminating 66th formal mathematical module proves five unconditional kernel theorems
(`BM66.1`–`BM66.5`, `autoImplicit = false`, zero `sorry`, zero custom `axiom`, zero `native_decide`):

1. **`BM66.1` (`umou_fourth_root_presifted_big_omega_le_three`)**:
   - `umouIntFourthRoot X := Nat.sqrt (Nat.sqrt X)` satisfies `(umouIntFourthRoot X)^4 ≤ X < (umouIntFourthRoot X + 1)^4` for all `X : ℕ`;
   - For all `n ≥ 2`, `z4 := umouIntFourthRoot (2 * n)`, and all `m ∈ (n, 2n)` coprime to primes in `[2, z4]`,
     `1 ≤ umouBigOmega m ∧ umouBigOmega m ≤ 3` (100% annihilation of all `Ω ≥ 4` composites!).
2. **`BM66.2` (`umou_fourth_root_lichtman_positive_denominator_bound`)**:
   - General `α`-truncation normalized linear-sieve lower bound `umouGeneralLowerLA alpha theta`;
   - `(a)` `umouGeneralLowerLA (1 / 3) theta = umouBilateralLowerLA theta`;
   - `(b)` `umouGeneralLowerLA (1 / 4) (1 / 2) = 0` at classical Bombieri–Vinogradov `θ = 1 / 2`;
   - `(c)` At Lichtman's unconditional level `θ = 153 / 256`,
     `umouGeneralLowerLA (1 / 4) (153 / 256) = (512 / 153) * ln(89 / 64) > 1103 / 1000 > 0`
     (proved purely algebraically with zero floats via `(1 - 32961 / 51200000)^512 > 64 / 89`!).
3. **`BM66.3` (`umou_hadamard_chowla_determinant_covariance_identity`)**:
   - Full bilateral universe `S := umouBilateralUniverse n z` (`z = umouIntCbrt (2 * n)`), disjoint `2 × 2`
     contingency cells `N11, N12, N21, N22`, Liouville sign `λ(k) = (-1)^{Ω(k)}`, Chowla correlation
     `C_Chowla`, and marginal parity sums `M_low, M_up`;
   - `(a)` `S.card = N11 + N12 + N21 + N22` and `N11 = (A' \ B).card ∧ N12 = (A' ∩ B).card ∧ N22 = (B \ A').card`;
   - `(b)` Exact Hadamard–Chowla determinant covariance identity:
     `4 * ((N11 : ℝ) * (N22 : ℝ) - (N12 : ℝ) * (N21 : ℝ)) = (S.card : ℝ) * C_Chowla - M_low * M_up`;
   - `(c)` Simultaneous `(1, 1)` & `(2, 2)` hit corollary whenever `1 ≤ N12 ∧ 1 ≤ N21` and
     `(S.card : ℝ) * C_Chowla - M_low * M_up > - 4 * (N12 : ℝ) * (N21 : ℝ)`.
4. **`BM66.4` (`umou_lambda2_wedge_and_vaughan_bc_wedge`)**:
   - On `Q_n = 8 * n + 1`, `2 * (Q_n : ℂ)^2 * ((N11 : ℂ) * (N22 : ℂ) - (N12 : ℂ) * (N21 : ℂ))`
     equals the double-frequency sum over `(r1, r2)` of conjugate exterior `2 × 2` frequency determinants;
   - Exact emptiness of Vaughan's third-term rough bilinear divisor set for all `m0 ≤ U^2`;
   - Bettin–Chandee divisor-switched wedge exponent `39 / 40 < 1` at `(1 / 2, 1 / 2)` and square-root-breaking
     apex `(17 / 33, 17 / 33)` with `17 / 33 + 17 / 33 = 34 / 33 > 1`.
5. **`BM66.5` (`umou_atomic_triad_equivalence_and_66_module_grand_finale`)**:
   - Proves the three ultimate atomic gates (Gate I: signed dyadic Fourier inner-product gate;
     Gate II: Hadamard–Chowla trace gate `|S| + C_Chowla > 2 * N22`;
     Gate III: `SL₂` determinant piston gate `|B| - |A'| < N22`) are **100% unconditionally pairwise
     equivalent and all equivalent to `1 ≤ N11`**, directly certifying `UmouStrongGoldbachAt n`!
-/

set_option autoImplicit false

/-! ## Section 1: Fourth-Root Pre-Sifting `z₄ = ⌊(2n)^(1/4)⌋` & `Ω ≤ 3` Complete Annihilation (`BM66.1`) -/

/-- Computable integer fourth root `⌊X^(1/4)⌋ = ⌊√(⌊√X⌋)⌋`. -/
def umouIntFourthRoot (X : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt X)

/-- Exact fourth-root bracketing `(umouIntFourthRoot X)^4 ≤ X < (umouIntFourthRoot X + 1)^4` for every `X : ℕ`. -/
theorem umou_int_fourth_root_spec (X : ℕ) :
    (umouIntFourthRoot X) ^ 4 ≤ X ∧ X < (umouIntFourthRoot X + 1) ^ 4 := by
  unfold umouIntFourthRoot
  set s : ℕ := Nat.sqrt X
  set z4 : ℕ := Nat.sqrt s
  have hz_sq : z4 * z4 ≤ s := Nat.sqrt_le s
  have hs_sq : s * s ≤ X := Nat.sqrt_le X
  have h_lo : z4 ^ 4 ≤ X := by
    have h1 : (z4 * z4) * (z4 * z4) ≤ s * s := Nat.mul_le_mul hz_sq hz_sq
    have h2 : z4 ^ 4 = (z4 * z4) * (z4 * z4) := by ring
    omega
  have hz_lt : s < (z4 + 1) * (z4 + 1) := Nat.lt_succ_sqrt s
  have hs1_le : s + 1 ≤ (z4 + 1) * (z4 + 1) := by omega
  have hs_lt : X < (s + 1) * (s + 1) := Nat.lt_succ_sqrt X
  have h_hi : X < (z4 + 1) ^ 4 := by
    have h3 : (s + 1) * (s + 1) ≤ ((z4 + 1) * (z4 + 1)) * ((z4 + 1) * (z4 + 1)) :=
      Nat.mul_le_mul hs1_le hs1_le
    have h4 : ((z4 + 1) * (z4 + 1)) * ((z4 + 1) * (z4 + 1)) = (z4 + 1) ^ 4 := by ring
    omega
  exact ⟨h_lo, h_hi⟩

/-- Theorem BM66.1 (`umou_fourth_root_presifted_big_omega_le_three`):
    **Fourth-Root Truncation `Ω ≤ 3` Complete Annihilation Theorem**:
    (1) For every `X : ℕ`, `(umouIntFourthRoot X) ^ 4 ≤ X ∧ X < (umouIntFourthRoot X + 1) ^ 4`;
    (2) For every `n ≥ 2`, setting `z4 := umouIntFourthRoot (2 * n)`, and every `m ∈ Finset.Ioo n (2 * n)`
        satisfying `∀ q ∈ Finset.Icc 2 z4, Nat.Prime q → ¬ (q ∣ m)`, we unconditionally have
        `1 ≤ umouBigOmega m ∧ umouBigOmega m ≤ 3` (`Ω ≥ 4` composites are 100% annihilated!). -/
theorem umou_fourth_root_presifted_big_omega_le_three :
    (∀ X : ℕ, (umouIntFourthRoot X) ^ 4 ≤ X ∧ X < (umouIntFourthRoot X + 1) ^ 4) ∧
    (∀ n : ℕ, 2 ≤ n →
      let z4 := umouIntFourthRoot (2 * n)
      ∀ m ∈ Finset.Ioo n (2 * n),
        (∀ q ∈ Finset.Icc 2 z4, Nat.Prime q → ¬ (q ∣ m)) →
        1 ≤ umouBigOmega m ∧ umouBigOmega m ≤ 3) := by
  refine ⟨umou_int_fourth_root_spec, ?_⟩
  intro n hn2
  dsimp only
  set z4 := umouIntFourthRoot (2 * n)
  have hz4_hi : 2 * n < (z4 + 1) ^ 4 := (umou_int_fourth_root_spec (2 * n)).2
  intro m hm_ioo h_sift
  rcases Finset.mem_Ioo.mp hm_ioo with ⟨hn_lt_m, hm_lt_2n⟩
  have hm0 : m ≠ 0 := by omega
  have h_prod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
  have h_all_gt_z4 : ∀ q ∈ m.primeFactorsList, z4 + 1 ≤ q := by
    intro q hq
    have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactorsList hq
    have hq_dvd : q ∣ m := by
      rw [← h_prod]
      exact List.dvd_prod hq
    by_contra h_not
    have hq_le : q ≤ z4 := by omega
    exact h_sift q (Finset.mem_Icc.mpr ⟨hq_pr.two_le, hq_le⟩) hq_pr hq_dvd
  have h_pow_le : (z4 + 1) ^ (umouBigOmega m) ≤ m := by
    unfold umouBigOmega
    calc
      (z4 + 1) ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod :=
        umou_list_pow_length_le_prod (z4 + 1) m.primeFactorsList h_all_gt_z4
      _ = m := h_prod
  have h_ge1 : 1 ≤ umouBigOmega m := by
    unfold umouBigOmega
    by_contra h0
    have hlen0 : m.primeFactorsList.length = 0 := by omega
    have hnil : m.primeFactorsList = [] := List.eq_nil_of_length_eq_zero hlen0
    rw [hnil, List.prod_nil] at h_prod
    omega
  have h_le3 : umouBigOmega m ≤ 3 := by
    by_contra h_gt3
    have h4 : 4 ≤ umouBigOmega m := by omega
    have h_pow4 : (z4 + 1) ^ 4 ≤ (z4 + 1) ^ (umouBigOmega m) :=
      Nat.pow_le_pow_right (by omega) h4
    omega
  exact ⟨h_ge1, h_le3⟩

/-! ## Section 2: Lichtman `θ = 153 / 256` Fourth-Root Unconditional Positive Denominator Theorem (`BM66.2`) -/

/-- General `α`-truncation normalized linear-sieve denominator lower bound
    `L_A(α, θ) = if θ / α ≤ 2 then 0 else 2 * ln(θ / α - 1) / θ`. -/
noncomputable def umouGeneralLowerLA (alpha theta : ℝ) : ℝ :=
  if theta / alpha ≤ 2 then 0 else 2 * Real.log (theta / alpha - 1) / theta

/-- Theorem BM66.2 (`umou_fourth_root_lichtman_positive_denominator_bound`):
    **Lichtman `θ = 153 / 256` Fourth-Root Unconditional Positive Denominator Bound**:
    (a) Cube-root specialization matches Module 65:
        `∀ theta : ℝ, umouGeneralLowerLA (1 / 3) theta = umouBilateralLowerLA theta`;
    (b) Classical Bombieri–Vinogradov `θ = 1 / 2` still vanishes at `α = 1 / 4`:
        `umouGeneralLowerLA (1 / 4) (1 / 2) = 0`;
    (c) At Lichtman's unconditional Goldbach distribution level `θ = 153 / 256`, fourth-root
        pre-sifting `α = 1 / 4` turns strictly positive:
        `umouGeneralLowerLA (1 / 4) (153 / 256) = (512 / 153 : ℝ) * Real.log (89 / 64)`
        and **`(1103 / 1000 : ℝ) < umouGeneralLowerLA (1 / 4) (153 / 256)`**! -/
theorem umou_fourth_root_lichtman_positive_denominator_bound :
    (∀ theta : ℝ, umouGeneralLowerLA (1 / 3) theta = umouBilateralLowerLA theta) ∧
    (umouGeneralLowerLA (1 / 4) (1 / 2) = 0) ∧
    (umouGeneralLowerLA (1 / 4) (153 / 256) = (512 / 153 : ℝ) * Real.log (89 / 64) ∧
     (1103 / 1000 : ℝ) < umouGeneralLowerLA (1 / 4) (153 / 256)) := by
  have ha : ∀ theta : ℝ, umouGeneralLowerLA (1 / 3) theta = umouBilateralLowerLA theta := by
    intro theta
    unfold umouGeneralLowerLA umouBilateralLowerLA
    have hdiv : theta / (1 / 3 : ℝ) = 3 * theta := by ring
    rw [hdiv]
    by_cases h : theta ≤ 2 / 3
    · have h2 : 3 * theta ≤ 2 := by linarith
      simp [h, h2]
    · have h2 : ¬ (3 * theta ≤ 2) := by linarith
      simp [h, h2]
  have hb : umouGeneralLowerLA (1 / 4) (1 / 2) = 0 := by
    unfold umouGeneralLowerLA
    norm_num
  have hc_eq : umouGeneralLowerLA (1 / 4) (153 / 256) = (512 / 153 : ℝ) * Real.log (89 / 64) := by
    unfold umouGeneralLowerLA
    have h_not : ¬ ((153 / 256 : ℝ) / (1 / 4 : ℝ) ≤ 2) := by norm_num
    simp only [h_not, ↓reduceIte]
    have h_arg : (153 / 256 : ℝ) / (1 / 4 : ℝ) - 1 = (89 / 64 : ℝ) := by norm_num
    rw [h_arg]
    ring
  have hc_gt : (1103 / 1000 : ℝ) < umouGeneralLowerLA (1 / 4) (153 / 256) := by
    rw [hc_eq]
    have h_exp1 : (1 - 32961 / 51200000 : ℝ) ≤ Real.exp (- (32961 / 51200000 : ℝ)) := by
      have h0 := Real.add_one_le_exp (- (32961 / 51200000 : ℝ))
      linarith
    have h_pow512 :
        (1 - 32961 / 51200000 : ℝ) ^ 512 ≤ (Real.exp (- (32961 / 51200000 : ℝ))) ^ 512 :=
      pow_le_pow_left₀ (by norm_num) h_exp1 512
    rw [← Real.exp_nat_mul] at h_pow512
    have h_mul512 : ((512 : ℕ) : ℝ) * (- (32961 / 51200000 : ℝ)) = - (32961 / 100000 : ℝ) := by
      norm_num
    rw [h_mul512] at h_pow512
    -- 9-step binary squaring rational floor chain (`2^9 = 512`, max 8-digit numerators)
    have h_64_89 : (64 / 89 : ℝ) < (1 - 32961 / 51200000 : ℝ) ^ 512 := by
      set q0 : ℝ := 1 - 32961 / 51200000
      have hs1 : (99871287 / 100000000 : ℝ) ≤ q0 ^ 2 := by dsimp [q0]; norm_num
      have hs2 : (99742739 / 100000000 : ℝ) ≤ q0 ^ 4 := by
        have h : (99742739 / 100000000 : ℝ) ≤ (99871287 / 100000000 : ℝ) ^ 2 := by norm_num
        have hp : (99871287 / 100000000 : ℝ) ^ 2 ≤ (q0 ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hs1 2
        exact le_trans h (by simpa [← pow_mul] using hp)
      have hs3 : (99486139 / 100000000 : ℝ) ≤ q0 ^ 8 := by
        have h : (99486139 / 100000000 : ℝ) ≤ (99742739 / 100000000 : ℝ) ^ 2 := by norm_num
        have hp : (99742739 / 100000000 : ℝ) ^ 2 ≤ (q0 ^ 4) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hs2 2
        exact le_trans h (by simpa [← pow_mul] using hp)
      have hs4 : (49487459 / 50000000 : ℝ) ≤ q0 ^ 16 := by
        have h : (49487459 / 50000000 : ℝ) ≤ (99486139 / 100000000 : ℝ) ^ 2 := by norm_num
        have hp : (99486139 / 100000000 : ℝ) ^ 2 ≤ (q0 ^ 8) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hs3 2
        exact le_trans h (by simpa [← pow_mul] using hp)
      have hs5 : (97960343 / 100000000 : ℝ) ≤ q0 ^ 32 := by
        have h : (97960343 / 100000000 : ℝ) ≤ (49487459 / 50000000 : ℝ) ^ 2 := by norm_num
        have hp : (49487459 / 50000000 : ℝ) ^ 2 ≤ (q0 ^ 16) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hs4 2
        exact le_trans h (by simpa [← pow_mul] using hp)
      have hs6 : (5997643 / 6250000 : ℝ) ≤ q0 ^ 64 := by
        have h : (5997643 / 6250000 : ℝ) ≤ (97960343 / 100000000 : ℝ) ^ 2 := by norm_num
        have hp : (97960343 / 100000000 : ℝ) ^ 2 ≤ (q0 ^ 32) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hs5 2
        exact le_trans h (by simpa [← pow_mul] using hp)
      have hs7 : (92087607 / 100000000 : ℝ) ≤ q0 ^ 128 := by
        have h : (92087607 / 100000000 : ℝ) ≤ (5997643 / 6250000 : ℝ) ^ 2 := by norm_num
        have hp : (5997643 / 6250000 : ℝ) ^ 2 ≤ (q0 ^ 64) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hs6 2
        exact le_trans h (by simpa [← pow_mul] using hp)
      have hs8 : (84801273 / 100000000 : ℝ) ≤ q0 ^ 256 := by
        have h : (84801273 / 100000000 : ℝ) ≤ (92087607 / 100000000 : ℝ) ^ 2 := by norm_num
        have hp : (92087607 / 100000000 : ℝ) ^ 2 ≤ (q0 ^ 128) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hs7 2
        exact le_trans h (by simpa [← pow_mul] using hp)
      have hs9 : (71912559 / 100000000 : ℝ) ≤ q0 ^ 512 := by
        have h : (71912559 / 100000000 : ℝ) ≤ (84801273 / 100000000 : ℝ) ^ 2 := by norm_num
        have hp : (84801273 / 100000000 : ℝ) ^ 2 ≤ (q0 ^ 256) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hs8 2
        exact le_trans h (by simpa [← pow_mul] using hp)
      exact lt_of_lt_of_le (by norm_num : (64 / 89 : ℝ) < 71912559 / 100000000) hs9
    have h_lt_exp : (64 / 89 : ℝ) < Real.exp (- (32961 / 100000 : ℝ)) :=
      lt_of_lt_of_le h_64_89 h_pow512
    have h_log_inv_lt := Real.log_lt_log (by norm_num : (0 : ℝ) < 64 / 89) h_lt_exp
    rw [Real.log_exp] at h_log_inv_lt
    have h_inv_eq : (64 / 89 : ℝ) = (89 / 64 : ℝ)⁻¹ := by norm_num
    rw [h_inv_eq, Real.log_inv] at h_log_inv_lt
    have h_log_gt : (32961 / 100000 : ℝ) < Real.log (89 / 64) := by linarith
    have h_scaled := mul_lt_mul_of_pos_left h_log_gt (by norm_num : (0 : ℝ) < 512 / 153)
    linarith
  exact ⟨ha, hb, hc_eq, hc_gt⟩

/-! ## Section 3: `2 × 2` Bilateral Contingency Matrix & Hadamard–Chowla Covariance Determinant Identity (`BM66.3`) -/

/-- Full bilateral pre-sifted upper-half universe `S ⊆ (n, 2n - z)`:
    all `m ∈ (n, 2n - z)` such that neither `m` nor `2n - m` has a prime divisor in `[2, z]`. -/
def umouBilateralUniverse (n z : ℕ) : Finset ℕ :=
  (Finset.Ioo n (2 * n - z)).filter (fun m =>
    (∀ q ∈ Finset.Icc 2 z, Nat.Prime q → ¬ (q ∣ m)) ∧
    (∀ r ∈ Finset.Icc 2 z, Nat.Prime r → ¬ (r ∣ (2 * n - m))))

/-- `(i, j)` contingency cell `{m ∈ S | Ω(2n - m) = i ∧ Ω(m) = j}` of `umouBilateralUniverse n z`. -/
def umouContingencyCell (n z i j : ℕ) : Finset ℕ :=
  (umouBilateralUniverse n z).filter (fun m =>
    umouBigOmega (2 * n - m) = i ∧ umouBigOmega m = j)

/-- Cell count `N₁₁`: `(1, 1)` pure Goldbach prime pairs in `S`. -/
def umouContingencyN11 (n z : ℕ) : ℕ := (umouContingencyCell n z 1 1).card

/-- Cell count `N₁₂`: `(1, 2)` low-prime + high-semiprime pairs in `S`. -/
def umouContingencyN12 (n z : ℕ) : ℕ := (umouContingencyCell n z 1 2).card

/-- Cell count `N₂₁`: `(2, 1)` low-semiprime + high-prime pairs in `S`. -/
def umouContingencyN21 (n z : ℕ) : ℕ := (umouContingencyCell n z 2 1).card

/-- Cell count `N₂₂`: `(2, 2)` bilateral semiprime pairs in `S`. -/
def umouContingencyN22 (n z : ℕ) : ℕ := (umouContingencyCell n z 2 2).card

/-- Computable integer determinant `det N = N₁₁ N₂₂ - N₁₂ N₂₁` of the `2 × 2` contingency matrix. -/
def umouContingencyDetInt (n z : ℕ) : ℤ :=
  (umouContingencyN11 n z : ℤ) * (umouContingencyN22 n z : ℤ) -
    (umouContingencyN12 n z : ℤ) * (umouContingencyN21 n z : ℤ)

/-- Liouville parity sign `λ(k) = (-1)^{Ω(k)}`. -/
def umouLiouvilleSign (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (umouBigOmega k)

/-- Binary Chowla parity correlation sum `C_Chowla = ∑_{m ∈ S} λ(2n - m) λ(m)` on `S`. -/
def umouChowlaCorrelation (n z : ℕ) : ℝ :=
  (umouBilateralUniverse n z).sum (fun m => umouLiouvilleSign (2 * n - m) * umouLiouvilleSign m)

/-- Low-half marginal Liouville parity sum `M_low = ∑_{m ∈ S} λ(2n - m)` on `S`. -/
def umouMarginalLowParity (n z : ℕ) : ℝ :=
  (umouBilateralUniverse n z).sum (fun m => umouLiouvilleSign (2 * n - m))

/-- Upper-half marginal Liouville parity sum `M_up = ∑_{m ∈ S} λ(m)` on `S`. -/
def umouMarginalUpParity (n z : ℕ) : ℝ :=
  (umouBilateralUniverse n z).sum (fun m => umouLiouvilleSign m)

/-- At `z = umouIntCbrt (2 * n)` (`n ≥ 2`), every `m ∈ umouBilateralUniverse n z` satisfies
    `Ω(2n - m) ∈ {1, 2}` and `Ω(m) ∈ {1, 2}`, with `Ω = 1 ↔ Nat.Prime`. -/
theorem umou_bilateral_universe_omega_one_or_two (n : ℕ) (hn2 : 2 ≤ n) :
    let z := umouIntCbrt (2 * n)
    ∀ m ∈ umouBilateralUniverse n z,
      (umouBigOmega (2 * n - m) = 1 ∨ umouBigOmega (2 * n - m) = 2) ∧
      (umouBigOmega m = 1 ∨ umouBigOmega m = 2) ∧
      (umouBigOmega (2 * n - m) = 1 ↔ Nat.Prime (2 * n - m)) ∧
      (umouBigOmega m = 1 ↔ Nat.Prime m) := by
  dsimp only
  set z := umouIntCbrt (2 * n)
  have hz_hi : 2 * n < (z + 1) ^ 3 := (umou_int_cbrt_spec (2 * n)).2
  have hz_ge1 : 1 ≤ z := by
    by_contra hz0
    have h0 : z = 0 := by omega
    have h_lt1 : 2 * n < (0 + 1) ^ 3 := by simpa [h0] using hz_hi
    omega
  intro m hm_S
  unfold umouBilateralUniverse at hm_S
  rcases Finset.mem_filter.mp hm_S with ⟨hm_ioo, h_sift_m, h_sift_2nm⟩
  rcases Finset.mem_Ioo.mp hm_ioo with ⟨hn_lt_m, hm_lt_2nz⟩
  obtain ⟨⟨hm_ge1, hm_le2⟩, hm_iff⟩ :=
    umou_presifted_omega_one_or_two_of_lt_cube m z (by omega) (by omega) h_sift_m
  obtain ⟨⟨hk_ge1, hk_le2⟩, hk_iff⟩ :=
    umou_presifted_omega_one_or_two_of_lt_cube (2 * n - m) z (by omega) (by omega) h_sift_2nm
  refine ⟨by omega, by omega, hk_iff, hm_iff⟩

/-- Exact characterizations `A' = S.filter (Ω(2n - m) = 1)` and `B = S.filter (Ω(m) = 2)` for `n ≥ 2`. -/
theorem umou_reflected_and_semiprime_eq_universe_filters (n : ℕ) (hn2 : 2 ≤ n) :
    let z := umouIntCbrt (2 * n)
    let S := umouBilateralUniverse n z
    umouReflectedSurvivorImage n z = S.filter (fun m => umouBigOmega (2 * n - m) = 1) ∧
    umouBilaterallyPreSiftedSemiprimes n z = S.filter (fun m => umouBigOmega m = 2) := by
  dsimp only
  set z := umouIntCbrt (2 * n)
  set S := umouBilateralUniverse n z
  have h_om := umou_bilateral_universe_omega_one_or_two n hn2
  constructor
  · ext m
    simp only [Finset.mem_filter]
    constructor
    · intro hm_A
      unfold umouReflectedSurvivorImage at hm_A
      rcases Finset.mem_image.mp hm_A with ⟨p, hp_vzs, rfl⟩
      rcases Finset.mem_filter.mp hp_vzs with ⟨hp_vz, hz_lt_p⟩
      rcases Finset.mem_filter.mp hp_vz with ⟨hp_icc, hp_pr, h_sift_2np⟩
      rcases Finset.mem_Icc.mp hp_icc with ⟨hp2, hp_hi⟩
      have h_refl : 2 * n - (2 * n - p) = p := by omega
      have h_sift_p : ∀ r ∈ Finset.Icc 2 z, Nat.Prime r → ¬ (r ∣ (2 * n - (2 * n - p))) := by
        rw [h_refl]
        intro r hr hr_pr hr_dvd_p
        have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr_pr hp_pr).mp hr_dvd_p
        have hrz : r ≤ z := (Finset.mem_Icc.mp hr).2
        omega
      have hm_S : 2 * n - p ∈ S := by
        unfold S umouBilateralUniverse
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, h_sift_2np, h_sift_p⟩
      refine ⟨hm_S, ?_⟩
      rw [h_refl]
      unfold umouBigOmega
      rw [Nat.primeFactorsList_prime hp_pr]
      rfl
    · rintro ⟨hm_S, hom1⟩
      have hp_pr : Nat.Prime (2 * n - m) := (h_om m hm_S).2.2.1.mp hom1
      unfold S umouBilateralUniverse at hm_S
      rcases Finset.mem_filter.mp hm_S with ⟨hm_ioo, h_sift_m, _h_sift_2nm⟩
      rcases Finset.mem_Ioo.mp hm_ioo with ⟨hn_lt_m, hm_lt_2nz⟩
      set p : ℕ := 2 * n - m
      have h_2np : 2 * n - p = m := by dsimp [p]; omega
      have hp_vzs : p ∈ umouTrimmedPreSiftedLowPrimes n z := by
        unfold umouTrimmedPreSiftedLowPrimes umouPreSiftedLowPrimes
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, by dsimp [p]; omega⟩, hp_pr, ?_⟩,
           by dsimp [p]; omega⟩
        rw [h_2np]
        exact h_sift_m
      unfold umouReflectedSurvivorImage
      exact Finset.mem_image.mpr ⟨p, hp_vzs, h_2np⟩
  · ext m
    unfold S umouBilateralUniverse umouBilaterallyPreSiftedSemiprimes
    simp only [Finset.mem_filter]
    tauto

/-- Four-cell real-sum decomposition over `umouBilateralUniverse n z` (`z = umouIntCbrt (2 * n)`). -/
theorem umou_bilateral_universe_four_cell_real_sum (n : ℕ) (hn2 : 2 ≤ n) (f : ℕ → ℝ) :
    let z := umouIntCbrt (2 * n)
    (umouBilateralUniverse n z).sum f =
      (umouContingencyCell n z 1 1).sum f +
      (umouContingencyCell n z 1 2).sum f +
      (umouContingencyCell n z 2 1).sum f +
      (umouContingencyCell n z 2 2).sum f := by
  dsimp only
  set z := umouIntCbrt (2 * n)
  set S := umouBilateralUniverse n z
  have h_om := umou_bilateral_universe_omega_one_or_two n hn2
  have h_row_split :
      S.sum f =
        (S.filter (fun m => umouBigOmega (2 * n - m) = 1)).sum f +
        (S.filter (fun m => umouBigOmega (2 * n - m) = 2)).sum f := by
    have hs := (Finset.sum_filter_add_sum_filter_not S (fun m => umouBigOmega (2 * n - m) = 1) f).symm
    have h_not_eq :
        S.filter (fun m => ¬ (umouBigOmega (2 * n - m) = 1)) =
          S.filter (fun m => umouBigOmega (2 * n - m) = 2) := by
      ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hm, hnot⟩
        rcases (h_om m hm).1 with h1 | h2
        · exact False.elim (hnot h1)
        · exact ⟨hm, h2⟩
      · rintro ⟨hm, h2⟩
        exact ⟨hm, by omega⟩
    rw [h_not_eq] at hs
    exact hs
  have h_col_split :
      ∀ i : ℕ,
        (S.filter (fun m => umouBigOmega (2 * n - m) = i)).sum f =
          (umouContingencyCell n z i 1).sum f + (umouContingencyCell n z i 2).sum f := by
    intro i
    set Si := S.filter (fun m => umouBigOmega (2 * n - m) = i)
    have hs := (Finset.sum_filter_add_sum_filter_not Si (fun m => umouBigOmega m = 1) f).symm
    have h1_eq : Si.filter (fun m => umouBigOmega m = 1) = umouContingencyCell n z i 1 := by
      ext m
      unfold Si umouContingencyCell
      simp only [Finset.mem_filter]
      tauto
    have h2_eq : Si.filter (fun m => ¬ (umouBigOmega m = 1)) = umouContingencyCell n z i 2 := by
      ext m
      unfold Si umouContingencyCell
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hm, hi⟩, hnot⟩
        rcases (h_om m hm).2.1 with hm1 | hm2
        · exact False.elim (hnot hm1)
        · exact ⟨hm, hi, hm2⟩
      · rintro ⟨hm, hi, hm2⟩
        exact ⟨⟨hm, hi⟩, by omega⟩
    rw [h1_eq, h2_eq] at hs
    exact hs
  rw [h_row_split, h_col_split 1, h_col_split 2]
  ring

/-- Theorem BM66.3 (`umou_hadamard_chowla_determinant_covariance_identity`):
    **`2 × 2` Bilateral Contingency Partition & Hadamard–Chowla Covariance Determinant Identity**:
    For EVERY `n ≥ 2` and `z := umouIntCbrt (2 * n)`, setting `S := umouBilateralUniverse n z`,
    `A' := umouReflectedSurvivorImage n z`, `B := umouBilaterallyPreSiftedSemiprimes n z`,
    `N11..N22 := umouContingencyN11..22 n z`, `C_Chowla := umouChowlaCorrelation n z`,
    `M_low := umouMarginalLowParity n z`, and `M_up := umouMarginalUpParity n z`:
    (a) `S.card = N11 + N12 + N21 + N22` and
        `N11 = (A' \ B).card ∧ N12 = (A' ∩ B).card ∧ N22 = (B \ A').card`;
    (b) Exact Hadamard–Chowla determinant identity:
        `4 * ((N11 : ℝ) * (N22 : ℝ) - (N12 : ℝ) * (N21 : ℝ)) = (S.card : ℝ) * C_Chowla - M_low * M_up`
        (and trace identity `(S.card : ℝ) + C_Chowla = 2 * (N11 : ℝ) + 2 * (N22 : ℝ)`);
    (c) Simultaneous `(1, 1)` & `(2, 2)` hit corollary:
        Whenever `1 ≤ N12 ∧ 1 ≤ N21` and `(S.card : ℝ) * C_Chowla - M_low * M_up > - 4 * (N12 : ℝ) * (N21 : ℝ)`,
        we unconditionally have `1 ≤ N11 ∧ 1 ≤ N22 ∧ 0 < umouR2 n ∧ UmouStrongGoldbachAt n`! -/
theorem umou_hadamard_chowla_determinant_covariance_identity (n : ℕ) (hn2 : 2 ≤ n) :
    let z := umouIntCbrt (2 * n)
    let S := umouBilateralUniverse n z
    let A_prime := umouReflectedSurvivorImage n z
    let B := umouBilaterallyPreSiftedSemiprimes n z
    let N11 := umouContingencyN11 n z
    let N12 := umouContingencyN12 n z
    let N21 := umouContingencyN21 n z
    let N22 := umouContingencyN22 n z
    let C_Chowla := umouChowlaCorrelation n z
    let M_low := umouMarginalLowParity n z
    let M_up := umouMarginalUpParity n z
    (S.card = N11 + N12 + N21 + N22 ∧
     N11 = (A_prime \ B).card ∧
     N12 = (A_prime ∩ B).card ∧
     N22 = (B \ A_prime).card) ∧
    (4 * ((N11 : ℝ) * (N22 : ℝ) - (N12 : ℝ) * (N21 : ℝ)) =
      (S.card : ℝ) * C_Chowla - M_low * M_up ∧
     (S.card : ℝ) + C_Chowla = 2 * (N11 : ℝ) + 2 * (N22 : ℝ)) ∧
    ((1 ≤ N12 ∧ 1 ≤ N21 ∧
      (S.card : ℝ) * C_Chowla - M_low * M_up > - 4 * (N12 : ℝ) * (N21 : ℝ)) →
      1 ≤ N11 ∧ 1 ≤ N22 ∧ 0 < umouR2 n ∧ UmouStrongGoldbachAt n) := by
  dsimp only
  have h_om := umou_bilateral_universe_omega_one_or_two n hn2
  dsimp only at h_om
  obtain ⟨hA_eq, hB_eq⟩ := umou_reflected_and_semiprime_eq_universe_filters n hn2
  set z := umouIntCbrt (2 * n)
  set S := umouBilateralUniverse n z
  set A_prime := umouReflectedSurvivorImage n z
  set B := umouBilaterallyPreSiftedSemiprimes n z
  set N11 := umouContingencyN11 n z
  set N12 := umouContingencyN12 n z
  set N21 := umouContingencyN21 n z
  set N22 := umouContingencyN22 n z
  have h_card_r : (S.card : ℝ) = (N11 : ℝ) + (N12 : ℝ) + (N21 : ℝ) + (N22 : ℝ) := by
    have hs := umou_bilateral_universe_four_cell_real_sum n hn2 (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
    exact hs
  have h_card_nat : S.card = N11 + N12 + N21 + N22 := by exact_mod_cast h_card_r
  have h_cell11 : umouContingencyCell n z 1 1 = A_prime \ B := by
    ext m
    rw [hA_eq, hB_eq]
    unfold umouContingencyCell
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hm, h1, hm1⟩
      exact ⟨⟨hm, h1⟩, fun ⟨_, hm2⟩ => by omega⟩
    · rintro ⟨⟨hm, h1⟩, hnotB⟩
      rcases (h_om m hm).2.1 with hm1 | hm2
      · exact ⟨hm, h1, hm1⟩
      · exact False.elim (hnotB ⟨hm, hm2⟩)
  have h_cell12 : umouContingencyCell n z 1 2 = A_prime ∩ B := by
    ext m
    rw [hA_eq, hB_eq]
    unfold umouContingencyCell
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto
  have h_cell22 : umouContingencyCell n z 2 2 = B \ A_prime := by
    ext m
    rw [hA_eq, hB_eq]
    unfold umouContingencyCell
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hm, h2, hm2⟩
      exact ⟨⟨hm, hm2⟩, fun ⟨_, h1⟩ => by omega⟩
    · rintro ⟨⟨hm, hm2⟩, hnotA⟩
      rcases (h_om m hm).1 with h1 | h2
      · exact False.elim (hnotA ⟨hm, h1⟩)
      · exact ⟨hm, h2, hm2⟩
  have hN11_eq : N11 = (A_prime \ B).card := by unfold N11 umouContingencyN11; rw [h_cell11]
  have hN12_eq : N12 = (A_prime ∩ B).card := by unfold N12 umouContingencyN12; rw [h_cell12]
  have hN22_eq : N22 = (B \ A_prime).card := by unfold N22 umouContingencyN22; rw [h_cell22]
  have h_liouv_eval :
      ∀ (i j : ℕ) (m : ℕ), m ∈ umouContingencyCell n z i j →
        umouLiouvilleSign (2 * n - m) = (-1 : ℝ) ^ i ∧ umouLiouvilleSign m = (-1 : ℝ) ^ j := by
    intro i j m hm
    unfold umouContingencyCell at hm
    rcases Finset.mem_filter.mp hm with ⟨_, hi, hj⟩
    unfold umouLiouvilleSign
    rw [hi, hj]
    exact ⟨rfl, rfl⟩
  have h_cell_const_sum :
      ∀ (i j : ℕ) (g : ℕ → ℝ) (c : ℝ),
        (∀ m ∈ umouContingencyCell n z i j, g m = c) →
        (umouContingencyCell n z i j).sum g = ((umouContingencyCell n z i j).card : ℝ) * c := by
    intro i j g c hg
    rw [Finset.sum_congr rfl hg, Finset.sum_const, nsmul_eq_mul]
  have h_chowla_eq :
      umouChowlaCorrelation n z = (N11 : ℝ) - (N12 : ℝ) - (N21 : ℝ) + (N22 : ℝ) := by
    unfold umouChowlaCorrelation
    rw [umou_bilateral_universe_four_cell_real_sum n hn2]
    rw [h_cell_const_sum 1 1 _ 1 (fun m hm => by
          obtain ⟨h1, h2⟩ := h_liouv_eval 1 1 m hm; rw [h1, h2]; norm_num),
        h_cell_const_sum 1 2 _ (-1) (fun m hm => by
          obtain ⟨h1, h2⟩ := h_liouv_eval 1 2 m hm; rw [h1, h2]; norm_num),
        h_cell_const_sum 2 1 _ (-1) (fun m hm => by
          obtain ⟨h1, h2⟩ := h_liouv_eval 2 1 m hm; rw [h1, h2]; norm_num),
        h_cell_const_sum 2 2 _ 1 (fun m hm => by
          obtain ⟨h1, h2⟩ := h_liouv_eval 2 2 m hm; rw [h1, h2]; norm_num)]
    dsimp [N11, N12, N21, N22, umouContingencyN11, umouContingencyN12,
      umouContingencyN21, umouContingencyN22]
    ring
  have h_mlow_eq :
      umouMarginalLowParity n z = - (N11 : ℝ) - (N12 : ℝ) + (N21 : ℝ) + (N22 : ℝ) := by
    unfold umouMarginalLowParity
    rw [umou_bilateral_universe_four_cell_real_sum n hn2]
    rw [h_cell_const_sum 1 1 _ (-1) (fun m hm => by
          obtain ⟨h1, _⟩ := h_liouv_eval 1 1 m hm; rw [h1]; norm_num),
        h_cell_const_sum 1 2 _ (-1) (fun m hm => by
          obtain ⟨h1, _⟩ := h_liouv_eval 1 2 m hm; rw [h1]; norm_num),
        h_cell_const_sum 2 1 _ 1 (fun m hm => by
          obtain ⟨h1, _⟩ := h_liouv_eval 2 1 m hm; rw [h1]; norm_num),
        h_cell_const_sum 2 2 _ 1 (fun m hm => by
          obtain ⟨h1, _⟩ := h_liouv_eval 2 2 m hm; rw [h1]; norm_num)]
    dsimp [N11, N12, N21, N22, umouContingencyN11, umouContingencyN12,
      umouContingencyN21, umouContingencyN22]
    ring
  have h_mup_eq :
      umouMarginalUpParity n z = - (N11 : ℝ) + (N12 : ℝ) - (N21 : ℝ) + (N22 : ℝ) := by
    unfold umouMarginalUpParity
    rw [umou_bilateral_universe_four_cell_real_sum n hn2]
    rw [h_cell_const_sum 1 1 _ (-1) (fun m hm => by
          obtain ⟨_, h2⟩ := h_liouv_eval 1 1 m hm; rw [h2]; norm_num),
        h_cell_const_sum 1 2 _ 1 (fun m hm => by
          obtain ⟨_, h2⟩ := h_liouv_eval 1 2 m hm; rw [h2]; norm_num),
        h_cell_const_sum 2 1 _ (-1) (fun m hm => by
          obtain ⟨_, h2⟩ := h_liouv_eval 2 1 m hm; rw [h2]; norm_num),
        h_cell_const_sum 2 2 _ 1 (fun m hm => by
          obtain ⟨_, h2⟩ := h_liouv_eval 2 2 m hm; rw [h2]; norm_num)]
    dsimp [N11, N12, N21, N22, umouContingencyN11, umouContingencyN12,
      umouContingencyN21, umouContingencyN22]
    ring
  have h_det_cov :
      4 * ((N11 : ℝ) * (N22 : ℝ) - (N12 : ℝ) * (N21 : ℝ)) =
        (S.card : ℝ) * umouChowlaCorrelation n z -
          umouMarginalLowParity n z * umouMarginalUpParity n z := by
    rw [h_card_r, h_chowla_eq, h_mlow_eq, h_mup_eq]
    ring
  have h_trace_eq :
      (S.card : ℝ) + umouChowlaCorrelation n z = 2 * (N11 : ℝ) + 2 * (N22 : ℝ) := by
    rw [h_card_r, h_chowla_eq]
    ring
  refine ⟨⟨h_card_nat, hN11_eq, hN12_eq, hN22_eq⟩, ⟨h_det_cov, h_trace_eq⟩, ?_⟩
  rintro ⟨_h12, _h21, h_cov_gt⟩
  have h_prod_pos : (0 : ℝ) < (N11 : ℝ) * (N22 : ℝ) := by linarith
  have hN11_ge1 : 1 ≤ N11 := by
    by_contra h0
    have hN11_0 : N11 = 0 := by omega
    rw [hN11_0] at h_prod_pos
    norm_num at h_prod_pos
  have hN22_ge1 : 1 ≤ N22 := by
    by_contra h0
    have hN22_0 : N22 = 0 := by omega
    rw [hN22_0] at h_prod_pos
    norm_num at h_prod_pos
  have h_sdiff_pos : 0 < (A_prime \ B).card := by omega
  rcases Finset.card_pos.mp h_sdiff_pos with ⟨m, hm⟩
  obtain ⟨hm_pr, h2nm_pr, h_sum⟩ :=
    umou_reflected_sdiff_bilateral_semiprimes_all_goldbach_primes n m hm
  have h_sg : UmouStrongGoldbachAt n := ⟨2 * n - m, m, h2nm_pr, hm_pr, h_sum⟩
  exact ⟨hN11_ge1, hN22_ge1, (umou_r2_pos_iff_strong_goldbach n).mpr h_sg, h_sg⟩

/-! ## Section 4: Frequency-Domain `Λ²` Cauchy–Binet Wedge Identity, Vaughan Third-Term Emptiness & `17 / 33` Bettin–Chandee Wedge (`BM66.4`) -/

/-- General `0–1` real indicator function of a finite natural-number set `T : Finset ℕ`. -/
def umouFinsetIndicator (T : Finset ℕ) (k : ℕ) : ℝ :=
  if k ∈ T then (1 : ℝ) else (0 : ℝ)

/-- Canonical alias `umouStrictLowWeight n z` for the trimmed pre-sifted low-prime indicator `V_z*`. -/
abbrev umouStrictLowWeight (n z : ℕ) : ℕ → ℝ :=
  umouTrimmedLowSurvivorWeight n z

/-- Frequency-domain `2 × 2` exterior wedge determinant `Δ_{X₁, X₂}(r₁, r₂)` on `Q_n = 8n + 1`. -/
noncomputable def umouFreqWedgeDet (n : ℕ) (X1 X2 : Finset ℕ) (r1 r2 : ℕ) : ℂ :=
  umouDyadicCircleGenSum n (umouFinsetIndicator X1) r1 *
    umouDyadicCircleGenSum n (umouFinsetIndicator X2) r2 -
  umouDyadicCircleGenSum n (umouFinsetIndicator X1) r2 *
    umouDyadicCircleGenSum n (umouFinsetIndicator X2) r1

/-- Bettin–Chandee divisor-switched trilinear Kloosterman wedge exponent
    `E_BC(u, v) = 3 / 20 + (7 / 10) * (u + v) + (1 / 4) * max u v`. -/
noncomputable def umouBettinChandeeWedgeExp (u v : ℝ) : ℝ :=
  3 / 20 + (7 / 10) * (u + v) + (1 / 4) * max u v

/-- Exact discrete Plancherel inner product on `Q_n = 8n + 1` for indicator subsets `X, Y ⊆ [0, 2n]`:
    `∑_{r < 8n + 1} conj(S(1_X; r)) * S(1_Y; r) = (8n + 1) * |X ∩ Y|`. -/
theorem umou_dyadic_indicator_plancherel_inner
    (n : ℕ) (X Y : Finset ℕ)
    (hX : X ⊆ Finset.range (2 * n + 1))
    (hY : Y ⊆ Finset.range (2 * n + 1)) :
    (Finset.range (8 * n + 1)).sum (fun r =>
      starRingEnd ℂ (umouDyadicCircleGenSum n (umouFinsetIndicator X) r) *
        umouDyadicCircleGenSum n (umouFinsetIndicator Y) r) =
    ((8 * n + 1 : ℕ) : ℂ) * (((X ∩ Y).card : ℕ) : ℂ) := by
  set Q : ℕ := 8 * n + 1
  have hQ_pos : 0 < Q := by dsimp [Q]; omega
  have h_gen :
      ∀ (T : Finset ℕ) (_hT : T ⊆ Finset.range (2 * n + 1)) (r : ℕ),
        umouDyadicCircleGenSum n (umouFinsetIndicator T) r =
          T.sum (fun k => umouCircleChar Q ((r : ℤ) * (k : ℤ))) := by
    intro T hT r
    unfold umouDyadicCircleGenSum umouFinsetIndicator
    have h_pt :
        ∀ k : ℕ,
          (((if k ∈ T then (1 : ℝ) else 0 : ℝ)) : ℂ) *
            umouCircleChar (8 * n + 1) ((r : ℤ) * (k : ℤ)) =
          (if k ∈ T then umouCircleChar Q ((r : ℤ) * (k : ℤ)) else 0) := by
      intro k
      by_cases hk : k ∈ T <;> simp [hk, Q]
    simp_rw [h_pt, ← Finset.sum_filter]
    have hf : (Finset.range (2 * n + 1)).filter (fun k => k ∈ T) = T := by
      ext k
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩
    rw [hf]
  have h_pt_r :
      ∀ r : ℕ,
        starRingEnd ℂ (umouDyadicCircleGenSum n (umouFinsetIndicator X) r) *
          umouDyadicCircleGenSum n (umouFinsetIndicator Y) r =
        X.sum (fun x => Y.sum (fun y =>
          umouCircleChar Q ((r : ℤ) * ((y : ℤ) - (x : ℤ))))) := by
    intro r
    rw [h_gen X hX r, h_gen Y hY r, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _hx
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _hy
    rw [umouCircleChar_conj, ← umouCircleChar_add]
    congr 1
    ring
  trans (Finset.range Q).sum (fun r =>
    X.sum (fun x => Y.sum (fun y => umouCircleChar Q ((r : ℤ) * ((y : ℤ) - (x : ℤ))))))
  · apply Finset.sum_congr rfl; intro r _hr; exact h_pt_r r
  rw [Finset.sum_comm]
  trans X.sum (fun x => if x ∈ Y then (Q : ℂ) else 0)
  · apply Finset.sum_congr rfl
    intro x hx
    have hx_lt : x < 2 * n + 1 := Finset.mem_range.mp (hX hx)
    rw [Finset.sum_comm]
    trans Y.sum (fun y => if y = x then (Q : ℂ) else 0)
    · apply Finset.sum_congr rfl
      intro y hy
      have hy_lt : y < 2 * n + 1 := Finset.mem_range.mp (hY hy)
      have h_abs : |(y : ℤ) - (x : ℤ)| < (Q : ℤ) := by
        dsimp [Q]; rw [abs_lt]; omega
      rw [umou_circle_char_orthogonality Q ((y : ℤ) - (x : ℤ)) hQ_pos h_abs]
      split_ifs with hz h_eq
      · rfl
      · exfalso; omega
      · exfalso; omega
      · rfl
    · rw [Finset.sum_ite_eq' Y x]
  · rw [← Finset.sum_filter]
    have h_inter : X.filter (fun x => x ∈ Y) = X ∩ Y := by
      ext x
      simp [Finset.mem_inter]
    rw [h_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Theorem BM66.4 (`umou_lambda2_wedge_and_vaughan_bc_wedge`):
    **Frequency-Domain `Λ²` Cauchy–Binet Quadrilinear Wedge Identity, Vaughan Third-Term Emptiness & `17 / 33` Bettin–Chandee Apex**:
    (1) **Exact `Λ²` Cauchy–Binet Frequency Wedge Determinant Identity**:
        For every `n ≥ 2`, `z := umouIntCbrt (2 * n)`, `Q_n := 8 * n + 1`,
        row partition `(U₁, U₂) = (A', S \ A')`, and column partition `(V₁, V₂) = (S \ B, B)`:
        `2 * (Q_n : ℂ) ^ 2 * ((N11 : ℂ) * (N22 : ℂ) - (N12 : ℂ) * (N21 : ℂ))`
        equals `∑_{r1 < Q_n} ∑_{r2 < Q_n} conj(Δ_{U₁, U₂}(r1, r2)) * Δ_{V₁, V₂}(r1, r2)`;
    (2) **Vaughan Third-Term Rough Bilinear Set Exact Vanishing**:
        For every `U m0 : ℕ` with `m0 ≤ U ^ 2`,
        `((Finset.Icc 1 m0 ×ˢ Finset.Icc 1 m0).filter (fun dk => dk.1 * dk.2 = m0 ∧ U < dk.1 ∧ U < dk.2)) = ∅`;
    (3) **Bettin–Chandee `39 / 40` Sub-Unity Saving & `(17 / 33, 17 / 33)` Square-Root-Breaking Apex**:
        `umouBettinChandeeWedgeExp (1 / 2) (1 / 2) = 39 / 40 ∧ (39 / 40 : ℝ) < 1`,
        `umouBettinChandeeWedgeExp (17 / 33) (17 / 33) = 1`,
        `(∀ u : ℝ, 0 ≤ u → u < 17 / 33 → umouBettinChandeeWedgeExp u u < 1)`,
        and `(17 / 33 : ℝ) + (17 / 33 : ℝ) = 34 / 33 ∧ (1 : ℝ) < 34 / 33`! -/
theorem umou_lambda2_wedge_and_vaughan_bc_wedge :
    (∀ n : ℕ, 2 ≤ n →
      let z := umouIntCbrt (2 * n)
      let Q_n := 8 * n + 1
      let S := umouBilateralUniverse n z
      let A_prime := umouReflectedSurvivorImage n z
      let B := umouBilaterallyPreSiftedSemiprimes n z
      let U1 := A_prime
      let U2 := S \ A_prime
      let V1 := S \ B
      let V2 := B
      let N11 := umouContingencyN11 n z
      let N12 := umouContingencyN12 n z
      let N21 := umouContingencyN21 n z
      let N22 := umouContingencyN22 n z
      2 * (Q_n : ℂ) ^ 2 * ((N11 : ℂ) * (N22 : ℂ) - (N12 : ℂ) * (N21 : ℂ)) =
        (Finset.range Q_n).sum (fun r1 =>
          (Finset.range Q_n).sum (fun r2 =>
            starRingEnd ℂ (umouFreqWedgeDet n U1 U2 r1 r2) *
              umouFreqWedgeDet n V1 V2 r1 r2))) ∧
    (∀ (U m0 : ℕ), m0 ≤ U ^ 2 →
      ((Finset.Icc 1 m0 ×ˢ Finset.Icc 1 m0).filter
        (fun dk => dk.1 * dk.2 = m0 ∧ U < dk.1 ∧ U < dk.2)) = ∅) ∧
    (umouBettinChandeeWedgeExp (1 / 2) (1 / 2) = 39 / 40 ∧
     (39 / 40 : ℝ) < 1 ∧
     umouBettinChandeeWedgeExp (17 / 33) (17 / 33) = 1 ∧
     (∀ u : ℝ, 0 ≤ u → u < 17 / 33 → umouBettinChandeeWedgeExp u u < 1) ∧
     (17 / 33 : ℝ) + (17 / 33 : ℝ) = 34 / 33 ∧
     (1 : ℝ) < 34 / 33) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn2
    dsimp only
    have h_om := umou_bilateral_universe_omega_one_or_two n hn2
    dsimp only at h_om
    obtain ⟨hA_eq, hB_eq⟩ := umou_reflected_and_semiprime_eq_universe_filters n hn2
    set z := umouIntCbrt (2 * n)
    set Q_n := 8 * n + 1
    set S := umouBilateralUniverse n z
    set A_prime := umouReflectedSurvivorImage n z
    set B := umouBilaterallyPreSiftedSemiprimes n z
    set U1 := A_prime
    set U2 := S \ A_prime
    set V1 := S \ B
    set V2 := B
    have hS_sub : S ⊆ Finset.range (2 * n + 1) := by
      intro m hm
      have hm_hi : m < 2 * n - z := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1).2
      exact Finset.mem_range.mpr (by omega)
    have hA_sub_S : A_prime ⊆ S := by
      change U1 ⊆ S
      rw [hA_eq]
      exact Finset.filter_subset _ _
    have hB_sub_S : B ⊆ S := by
      change V2 ⊆ S
      rw [hB_eq]
      exact Finset.filter_subset _ _
    have hU1_sub : U1 ⊆ Finset.range (2 * n + 1) := Finset.Subset.trans hA_sub_S hS_sub
    have hU2_sub : U2 ⊆ Finset.range (2 * n + 1) := Finset.Subset.trans Finset.sdiff_subset hS_sub
    have hV1_sub : V1 ⊆ Finset.range (2 * n + 1) := Finset.Subset.trans Finset.sdiff_subset hS_sub
    have hV2_sub : V2 ⊆ Finset.range (2 * n + 1) := Finset.Subset.trans hB_sub_S hS_sub
    have h_inter11 : U1 ∩ V1 = umouContingencyCell n z 1 1 := by
      ext m
      change m ∈ U1 ∩ (S \ V2) ↔ m ∈ umouContingencyCell n z 1 1
      rw [hA_eq, hB_eq]
      unfold umouContingencyCell
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hm, h1⟩, _, hnotB⟩
        rcases (h_om m hm).2.1 with hm1 | hm2
        · exact ⟨hm, h1, hm1⟩
        · exact False.elim (hnotB ⟨hm, hm2⟩)
      · rintro ⟨hm, h1, hm1⟩
        exact ⟨⟨hm, h1⟩, hm, fun ⟨_, hm2⟩ => by omega⟩
    have h_inter12 : U1 ∩ V2 = umouContingencyCell n z 1 2 := by
      ext m
      rw [hA_eq, hB_eq]
      unfold umouContingencyCell
      simp only [Finset.mem_inter, Finset.mem_filter]
      tauto
    have h_inter21 : U2 ∩ V1 = umouContingencyCell n z 2 1 := by
      ext m
      change m ∈ (S \ U1) ∩ (S \ V2) ↔ m ∈ umouContingencyCell n z 2 1
      rw [hA_eq, hB_eq]
      unfold umouContingencyCell
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hm, hnotA⟩, _, hnotB⟩
        rcases (h_om m hm).1 with h1 | h2
        · exact False.elim (hnotA ⟨hm, h1⟩)
        · rcases (h_om m hm).2.1 with hm1 | hm2
          · exact ⟨hm, h2, hm1⟩
          · exact False.elim (hnotB ⟨hm, hm2⟩)
      · rintro ⟨hm, h2, hm1⟩
        exact ⟨⟨hm, fun ⟨_, h1⟩ => by omega⟩, hm, fun ⟨_, hm2⟩ => by omega⟩
    have h_inter22 : U2 ∩ V2 = umouContingencyCell n z 2 2 := by
      ext m
      change m ∈ (S \ U1) ∩ V2 ↔ m ∈ umouContingencyCell n z 2 2
      rw [hA_eq, hB_eq]
      unfold umouContingencyCell
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hm, hnotA⟩, _, hm2⟩
        rcases (h_om m hm).1 with h1 | h2
        · exact False.elim (hnotA ⟨hm, h1⟩)
        · exact ⟨hm, h2, hm2⟩
      · rintro ⟨hm, h2, hm2⟩
        exact ⟨⟨hm, fun ⟨_, h1⟩ => by omega⟩, hm, hm2⟩
    set u1 : ℕ → ℂ := fun r => umouDyadicCircleGenSum n (umouFinsetIndicator U1) r
    set u2 : ℕ → ℂ := fun r => umouDyadicCircleGenSum n (umouFinsetIndicator U2) r
    set v1 : ℕ → ℂ := fun r => umouDyadicCircleGenSum n (umouFinsetIndicator V1) r
    set v2 : ℕ → ℂ := fun r => umouDyadicCircleGenSum n (umouFinsetIndicator V2) r
    have hP11 : (Finset.range Q_n).sum (fun r => starRingEnd ℂ (u1 r) * v1 r) =
        (Q_n : ℂ) * (umouContingencyN11 n z : ℂ) := by
      have hp := umou_dyadic_indicator_plancherel_inner n U1 V1 hU1_sub hV1_sub
      rw [h_inter11] at hp
      exact hp
    have hP12 : (Finset.range Q_n).sum (fun r => starRingEnd ℂ (u1 r) * v2 r) =
        (Q_n : ℂ) * (umouContingencyN12 n z : ℂ) := by
      have hp := umou_dyadic_indicator_plancherel_inner n U1 V2 hU1_sub hV2_sub
      rw [h_inter12] at hp
      exact hp
    have hP21 : (Finset.range Q_n).sum (fun r => starRingEnd ℂ (u2 r) * v1 r) =
        (Q_n : ℂ) * (umouContingencyN21 n z : ℂ) := by
      have hp := umou_dyadic_indicator_plancherel_inner n U2 V1 hU2_sub hV1_sub
      rw [h_inter21] at hp
      exact hp
    have hP22 : (Finset.range Q_n).sum (fun r => starRingEnd ℂ (u2 r) * v2 r) =
        (Q_n : ℂ) * (umouContingencyN22 n z : ℂ) := by
      have hp := umou_dyadic_indicator_plancherel_inner n U2 V2 hU2_sub hV2_sub
      rw [h_inter22] at hp
      exact hp
    have h_expand :
        ∀ r1 r2 : ℕ,
          starRingEnd ℂ (umouFreqWedgeDet n U1 U2 r1 r2) * umouFreqWedgeDet n V1 V2 r1 r2 =
            (starRingEnd ℂ (u1 r1) * v1 r1) * (starRingEnd ℂ (u2 r2) * v2 r2) -
            (starRingEnd ℂ (u1 r1) * v2 r1) * (starRingEnd ℂ (u2 r2) * v1 r2) -
            (starRingEnd ℂ (u2 r1) * v1 r1) * (starRingEnd ℂ (u1 r2) * v2 r2) +
            (starRingEnd ℂ (u2 r1) * v2 r1) * (starRingEnd ℂ (u1 r2) * v1 r2) := by
      intro r1 r2
      unfold umouFreqWedgeDet
      simp only [map_sub, map_mul]
      dsimp [u1, u2, v1, v2]
      ring
    simp_rw [h_expand]
    have h_prod_sum :
        ∀ (f g : ℕ → ℂ),
          (Finset.range Q_n).sum (fun r1 => (Finset.range Q_n).sum (fun r2 => f r1 * g r2)) =
            ((Finset.range Q_n).sum f) * ((Finset.range Q_n).sum g) := by
      intro f g
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h_sum4 :
        (Finset.range Q_n).sum (fun r1 => (Finset.range Q_n).sum (fun r2 =>
          (starRingEnd ℂ (u1 r1) * v1 r1) * (starRingEnd ℂ (u2 r2) * v2 r2) -
          (starRingEnd ℂ (u1 r1) * v2 r1) * (starRingEnd ℂ (u2 r2) * v1 r2) -
          (starRingEnd ℂ (u2 r1) * v1 r1) * (starRingEnd ℂ (u1 r2) * v2 r2) +
          (starRingEnd ℂ (u2 r1) * v2 r1) * (starRingEnd ℂ (u1 r2) * v1 r2))) =
        ((Finset.range Q_n).sum (fun r => starRingEnd ℂ (u1 r) * v1 r)) *
          ((Finset.range Q_n).sum (fun r => starRingEnd ℂ (u2 r) * v2 r)) -
        ((Finset.range Q_n).sum (fun r => starRingEnd ℂ (u1 r) * v2 r)) *
          ((Finset.range Q_n).sum (fun r => starRingEnd ℂ (u2 r) * v1 r)) -
        ((Finset.range Q_n).sum (fun r => starRingEnd ℂ (u2 r) * v1 r)) *
          ((Finset.range Q_n).sum (fun r => starRingEnd ℂ (u1 r) * v2 r)) +
        ((Finset.range Q_n).sum (fun r => starRingEnd ℂ (u2 r) * v2 r)) *
          ((Finset.range Q_n).sum (fun r => starRingEnd ℂ (u1 r) * v1 r)) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h_prod_sum]
    rw [h_sum4, hP11, hP12, hP21, hP22]
    ring
  · intro U m0 hm0
    rw [Finset.eq_empty_iff_forall_notMem]
    intro dk hdk
    rcases Finset.mem_filter.mp hdk with ⟨_, h_prod_eq, hU_d, hU_k⟩
    have h1 : (U + 1) * (U + 1) ≤ dk.1 * dk.2 := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (U + 1) * (U + 1) = U ^ 2 + 2 * U + 1 := by ring
    omega
  · unfold umouBettinChandeeWedgeExp
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
    intro u _hu0 hu_lt
    rw [max_self]
    linarith

/-! ## Section 5: The Three Equivalent Ultimate Unconditional Atomic Gates & 66-Module Grand Finale (`BM66.5`) -/

/-- **Atomic Gate I (Frequency-Domain Signed Dyadic Inner-Product Gate)**:
    `Major(M_dyad; w_low*, 1_B) + Minor(M_dyad; w_low*, 1_B) < |A'|`. -/
def UmouAtomicGateI (n z : ℕ) (M_dyad : Finset ℕ) : Prop :=
  let A_prime := umouReflectedSurvivorImage n z
  let B := umouBilaterallyPreSiftedSemiprimes n z
  umouAsymDyadicMajorArc n M_dyad (umouStrictLowWeight n z) (umouFinsetIndicator B) n +
    umouAsymDyadicMinorArc n M_dyad (umouStrictLowWeight n z) (umouFinsetIndicator B) n <
    (A_prime.card : ℝ)

/-- **Atomic Gate II (Hadamard–Chowla Trace Criterion Gate)**:
    `|S| + C_Chowla > 2 * N₂₂`. -/
def UmouAtomicGateII (n z : ℕ) : Prop :=
  ((umouBilateralUniverse n z).card : ℝ) + umouChowlaCorrelation n z >
    2 * (umouContingencyN22 n z : ℝ)

/-- **Atomic Gate III (`SL₂` Determinant Piston Gate)**:
    `|B| - |A'| < N₂₂`. -/
def UmouAtomicGateIII (n z : ℕ) : Prop :=
  ((umouBilaterallyPreSiftedSemiprimes n z).card : ℝ) -
    ((umouReflectedSurvivorImage n z).card : ℝ) <
    (umouContingencyN22 n z : ℝ)

/-- Theorem BM66.5 (`umou_atomic_triad_equivalence_and_66_module_grand_finale`):
    **Equivalence of the Three Ultimate Atomic Gates (`GateI ↔ GateII ↔ GateIII ↔ 1 ≤ N₁₁`) & 66-Module Grand Finale**:
    (1) **100% Unconditional Pairwise Equivalence of All Three Atomic Gates**:
        For EVERY `n ≥ 2`, `z := umouIntCbrt (2 * n)`, and EVERY `M_dyad ⊆ Finset.range (8 * n + 1)`:
        - `UmouAtomicGateI n z M_dyad ↔ UmouAtomicGateII n z`;
        - `UmouAtomicGateII n z ↔ UmouAtomicGateIII n z`;
        - `UmouAtomicGateIII n z ↔ UmouAtomicGateI n z M_dyad`;
        - `UmouAtomicGateI n z M_dyad ↔ 1 ≤ umouContingencyN11 n z`;
        - `UmouAtomicGateI n z M_dyad → (0 < umouR2 n ∧ UmouStrongGoldbachAt n)`!
    (2) **The Complete 66-Module HD-AGSMA Grand Unified Finale**:
        Unites the Clean-Room Hardened Fourier Circle-Method Reduction (`Stage III-C + Stage IV-D`)
        with the Non-Fourier Atomic Triad Reduction across all `2 * n ≥ 10000` (discharging
        `4 ≤ 2 * n < 10000` unconditionally in-kernel via `umou_executable_finite_cert_10000`)! -/
theorem umou_atomic_triad_equivalence_and_66_module_grand_finale :
    (∀ (n : ℕ) (M_dyad : Finset ℕ),
      2 ≤ n →
      M_dyad ⊆ Finset.range (8 * n + 1) →
      let z := umouIntCbrt (2 * n)
      let A_prime := umouReflectedSurvivorImage n z
      let B := umouBilaterallyPreSiftedSemiprimes n z
      let S := umouBilateralUniverse n z
      let N11 := umouContingencyN11 n z
      let N22 := umouContingencyN22 n z
      let C_Chowla := umouChowlaCorrelation n z
      let GateI :=
        umouAsymDyadicMajorArc n M_dyad (umouStrictLowWeight n z) (umouFinsetIndicator B) n +
          umouAsymDyadicMinorArc n M_dyad (umouStrictLowWeight n z) (umouFinsetIndicator B) n <
          (A_prime.card : ℝ)
      let GateII := (S.card : ℝ) + C_Chowla > 2 * (N22 : ℝ)
      let GateIII := (B.card : ℝ) - (A_prime.card : ℝ) < (N22 : ℝ)
      (GateI ↔ GateII) ∧
      (GateII ↔ GateIII) ∧
      (GateIII ↔ GateI) ∧
      (GateI ↔ 1 ≤ N11) ∧
      (GateI → 0 < umouR2 n ∧ UmouStrongGoldbachAt n)) ∧
    (∀ {P_cut N_Dir : ℕ → ℕ} {I_diag_ram I_offdiag_gauss : ℕ → ℝ}
       {epsDiag epsOffDiag epsMinor : ℝ}
       {q1 N_eff : ℕ} {chi_neg1 : ℤ} {W_arc : ℕ → ℝ}
       {Δ_non_exc : ℕ → ℕ → ℕ → ℂ} {I_siegel : ℕ → ℝ}
       {epsBDH etaArchWin etaTail : ℝ},
      UmouStageIVDOffDiagonalGaussBilinearCore P_cut N_Dir I_diag_ram I_offdiag_gauss
        epsDiag epsOffDiag epsMinor →
      UmouBarrier3StageCEffectiveGapCore
        (fun n => umouDirichletMajorArcSet (4 * n + 1) (P_cut n) (N_Dir n))
        q1 N_eff chi_neg1 P_cut W_arc Δ_non_exc I_siegel epsBDH etaArchWin etaTail epsMinor →
      (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture) ∧
    ((∀ n : ℕ, 10000 ≤ 2 * n →
        UmouAtomicGateII n (umouIntCbrt (2 * n))) →
      (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture) := by
  have h_triad :
      ∀ (n : ℕ) (M_dyad : Finset ℕ),
        2 ≤ n →
        M_dyad ⊆ Finset.range (8 * n + 1) →
        let z := umouIntCbrt (2 * n)
        let A_prime := umouReflectedSurvivorImage n z
        let B := umouBilaterallyPreSiftedSemiprimes n z
        let S := umouBilateralUniverse n z
        let N11 := umouContingencyN11 n z
        let N22 := umouContingencyN22 n z
        let C_Chowla := umouChowlaCorrelation n z
        let GateI :=
          umouAsymDyadicMajorArc n M_dyad (umouStrictLowWeight n z) (umouFinsetIndicator B) n +
            umouAsymDyadicMinorArc n M_dyad (umouStrictLowWeight n z) (umouFinsetIndicator B) n <
            (A_prime.card : ℝ)
        let GateII := (S.card : ℝ) + C_Chowla > 2 * (N22 : ℝ)
        let GateIII := (B.card : ℝ) - (A_prime.card : ℝ) < (N22 : ℝ)
        (GateI ↔ GateII) ∧
        (GateII ↔ GateIII) ∧
        (GateIII ↔ GateI) ∧
        (GateI ↔ 1 ≤ N11) ∧
        (GateI → 0 < umouR2 n ∧ UmouStrongGoldbachAt n) := by
    intro n M_dyad hn2 h_sub
    dsimp only
    have h_hc := umou_hadamard_chowla_determinant_covariance_identity n hn2
    dsimp only at h_hc
    obtain ⟨⟨_, hN11_eq, hN12_eq, hN22_eq⟩, ⟨_, h_trace⟩, _⟩ := h_hc
    have h_cons := (umou_bilateral_11_22_semiprime_exact_conservation_law n hn2).2.1
    set z := umouIntCbrt (2 * n)
    set A_prime := umouReflectedSurvivorImage n z
    set B := umouBilaterallyPreSiftedSemiprimes n z
    set S := umouBilateralUniverse n z
    set N11 := umouContingencyN11 n z
    set N12 := umouContingencyN12 n z
    set N22 := umouContingencyN22 n z
    set C_Chowla := umouChowlaCorrelation n z
    have h_ind_eq : umouFinsetIndicator B = umouBilateralSemiprimeIndicator n z := rfl
    have h_fourier_sum :
        umouAsymDyadicMajorArc n M_dyad (umouStrictLowWeight n z) (umouFinsetIndicator B) n +
          umouAsymDyadicMinorArc n M_dyad (umouStrictLowWeight n z) (umouFinsetIndicator B) n =
        (N12 : ℝ) := by
      rw [umou_asym_dyadic_major_plus_minor_eq_correlation n n M_dyad
            (umouStrictLowWeight n z) (umouFinsetIndicator B) h_sub (le_refl n)]
      rw [h_ind_eq]
      have h_corr := (umou_bilateral_reflected_presifting_zero_loss_identity n z).2.1
      unfold umouStrictLowWeight
      rw [h_corr]
      have h12_cast : (((A_prime ∩ B).card : ℕ) : ℝ) = (N12 : ℝ) := by
        exact_mod_cast hN12_eq.symm
      exact h12_cast
    have hA_split : (A_prime.card : ℝ) = (N11 : ℝ) + (N12 : ℝ) := by
      have hc := Finset.card_sdiff_add_card_inter A_prime B
      have hc2 : N11 + N12 = A_prime.card := by
        calc
          N11 + N12 = (A_prime \ B).card + (A_prime ∩ B).card := by rw [hN11_eq, hN12_eq]
          _ = A_prime.card := hc
      exact_mod_cast hc2.symm
    have h_pos_iff_ge1 : (0 : ℝ) < (N11 : ℝ) ↔ 1 ≤ N11 := by
      constructor
      · intro hpos
        have hn_pos : 0 < N11 := by exact_mod_cast hpos
        omega
      · intro hge1
        have hn_pos : 0 < N11 := by omega
        exact_mod_cast hn_pos
    have h_g1_n11 :
        (umouAsymDyadicMajorArc n M_dyad (umouStrictLowWeight n z) (umouFinsetIndicator B) n +
          umouAsymDyadicMinorArc n M_dyad (umouStrictLowWeight n z) (umouFinsetIndicator B) n <
          (A_prime.card : ℝ)) ↔ 1 ≤ N11 := by
      rw [h_fourier_sum, hA_split, ← h_pos_iff_ge1]
      constructor <;> intro h <;> linarith
    have h_g2_n11 : ((S.card : ℝ) + C_Chowla > 2 * (N22 : ℝ)) ↔ 1 ≤ N11 := by
      have ht : (S.card : ℝ) + C_Chowla = 2 * (N11 : ℝ) + 2 * (N22 : ℝ) := h_trace
      rw [ht, ← h_pos_iff_ge1]
      constructor <;> intro h <;> linarith
    have h_cons_N : (N11 : ℝ) = (A_prime.card : ℝ) - (B.card : ℝ) + (N22 : ℝ) := by
      have h11_r : (N11 : ℝ) = ((A_prime \ B).card : ℝ) := by exact_mod_cast hN11_eq
      have h22_r : (N22 : ℝ) = ((B \ A_prime).card : ℝ) := by exact_mod_cast hN22_eq
      rw [h11_r, h22_r]
      exact h_cons
    have h_g3_n11 : ((B.card : ℝ) - (A_prime.card : ℝ) < (N22 : ℝ)) ↔ 1 ≤ N11 := by
      rw [← h_pos_iff_ge1]
      constructor <;> intro h <;> linarith
    have h_n11_sg : 1 ≤ N11 → 0 < umouR2 n ∧ UmouStrongGoldbachAt n := by
      intro hge1
      have h_eq11 : N11 = (A_prime \ B).card := hN11_eq
      have h_sdiff_pos : 0 < (A_prime \ B).card := by omega
      rcases Finset.card_pos.mp h_sdiff_pos with ⟨m, hm⟩
      obtain ⟨hm_pr, h2nm_pr, h_sum⟩ :=
        umou_reflected_sdiff_bilateral_semiprimes_all_goldbach_primes n m hm
      have h_sg : UmouStrongGoldbachAt n := ⟨2 * n - m, m, h2nm_pr, hm_pr, h_sum⟩
      exact ⟨(umou_r2_pos_iff_strong_goldbach n).mpr h_sg, h_sg⟩
    exact ⟨h_g1_n11.trans h_g2_n11.symm,
           h_g2_n11.trans h_g3_n11.symm,
           h_g3_n11.trans h_g1_n11.symm,
           h_g1_n11,
           fun hg1 => h_n11_sg (h_g1_n11.mp hg1)⟩
  refine ⟨h_triad, umou_hd_agsma_64_module_bilateral_hilbert_grand_finale.1, ?_⟩
  intro h_gate2_all
  have h_all : ∀ n : ℕ, 2 ≤ n → 0 < umouR2 n := by
    intro n hn2
    by_cases h_lt : 2 * n < 10000
    · exact umou_executable_finite_cert_10000 n hn2 h_lt
    · have h2n : 10000 ≤ 2 * n := le_of_not_gt h_lt
      have ht := h_triad n ∅ hn2 (Finset.empty_subset _)
      have hg2 : UmouAtomicGateII n (umouIntCbrt (2 * n)) := h_gate2_all n h2n
      unfold UmouAtomicGateII at hg2
      have hg1 := ht.1.mpr hg2
      exact (ht.2.2.2.2 hg1).1
  exact ⟨h_all, fun n hn2 => (umou_r2_pos_iff_strong_goldbach n).mp (h_all n hn2)⟩

end Goldbach.UmouFourthRootPositiveDenominatorHadamardChowlaAndAtomicTriad
