module

public import Umou_ReflectionInvolutionParityPlateauAndHybridMinorArcErasure
public import Mathlib.Data.Int.ModEq

@[expose] public section

namespace Goldbach.UmouFilteredSiegelPositivityAndBezoutCRTPhaseDecoupling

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
open Goldbach.UmouFourthRootPositiveDenominatorHadamardChowlaAndAtomicTriad
open Goldbach.UmouReflectionInvolutionParityPlateauAndHybridMinorArcErasure

/-!
# Module 68: `χ_{D_*}`-Half-Space Filtered Hybrid Main-Term Full-Interval Positivity, Four-Variable Determinant Common Quotient Equivalence & Bézout–CRT Dual Phase Complete Factorization, Bilateral Type-I Piecewise Rational Exponent Chain, Hybrid-Surplus Chen-Switched High-`β` Physical-Space Excision, and Large-Divisor Odd Real Character Alignment Obstruction & Shrunk-Window Finale (`Umou_FilteredSiegelPositivityAndBezoutCRTPhaseDecoupling.lean`)

This culminating 68th formal mathematical module proves five unconditional kernel theorem families
(`BM68.1`–`BM68.5`, `autoImplicit = false`, zero `sorry`, zero custom `axiom`, zero `native_decide`,
zero `Lean.ofReduceBool`, maintaining 100% mathematical honesty as a conditional Strong Goldbach reduction):

1. **`BM68.1` (`umou_filtered_siegel_positivity_and_capture_ratio`)**:
   - Unfiltered budget `s₀ - ξ^2` collapses below zero on `ξ ∈ (√s₀, 1)` whenever `0 < s₀ < 1`;
   - Half-space `χ_{D_*}`-filtered hybrid main-term budget `B_filt(ξ) = (1 - ξ) * (s₀ + c_diff * ξ)`
     is **strictly positive across the entire interval `ξ ∈ [0, 1)`** for all `s₀ > 0, c_diff > 0`;
   - At pure BV hybrid surplus lower bound `s₀ ≥ 9027 / 10000` (`4 ln 3 - (8ω(8) - 1) > 9028 / 10000 > 9027 / 10000`)
     and `c_diff = 1`, proves the exact capture-ratio sandwich for all `ξ ∈ [0, 1)`:
     `(9027 / 10000) * (1 - ξ^2) ≤ (1 - ξ) * (9027 / 10000 + ξ) ∧ (1 - ξ) * (9027 / 10000 + ξ) < 1 - ξ^2`.
2. **`BM68.2` (`umou_four_var_determinant_quotient_and_bezout_crt_phase_decoupling`)**:
   - `(a)` For coprime `q₁, q₂ : ℤ`, `q₂ * y₁ - q₁ * y₂ = 2n * (q₂ - q₁) ↔ ∃ r : ℤ, y₁ = 2n - q₁ * r ∧ y₂ = 2n - q₂ * r`,
     with uniqueness of `r` whenever `q₁ ≠ 0`;
   - `(b)` For pairwise coprime nonzero `q₁, q₂, u₁, u₂ : ℤ` and modular inverses `w, a₁, a₂` satisfying
     `(q₂ * u₁) * w ≡ 1 [ZMOD q₁ * u₂]`, `a₁ * (q₁ * u₂) ≡ 1 [ZMOD u₁]`, `a₂ * (q₂ * u₁) ≡ 1 [ZMOD u₂]`,
     proves purely ring-theoretically that `(q₁ * u₁ * u₂) ∣ (u₁ * (q₂ - q₁) * w - 1 + q₁ * u₂ * a₁ + q₁ * u₁ * a₂)`
     and `((q₂ - q₁) * w : ℚ) / (q₁ * u₂) - 1 / (q₁ * u₁ * u₂) + (a₁ : ℚ) / u₁ + (a₂ : ℚ) / u₂ ∈ Set.range (Int.cast : ℤ → ℚ)`.
3. **`BM68.3` (`umou_bilateral_type_i_piecewise_exponent_chain`)**:
   - Defines piecewise Type-I cancellation ceiling `umouBilateralTypeIGammaMax beta`;
   - On `β ∈ [1 / 8, 1 / 5)`, `(34 - 38 * β) / 33 > 1 - β` (`39 / 44 > 7 / 8` at `β = 1 / 8`, three-line confluence `4 / 5` at `β = 1 / 5`);
   - On `β ∈ (3 / 11, 1 / 2]`, `(12 - 4 * β) / 15 > 1 - β` (reaching `2 / 3` at `β = 1 / 2`);
   - Consequently, every bilateral Vaughan Type-I exponent pair `γ₁ < 1 / 3 ∧ γ₂ < 1 / 3` satisfies
     `γ₁ + γ₂ < umouBilateralTypeIGammaMax β` across all `β ∈ [1 / 8, 1 / 2]`.
4. **`BM68.4` (`umou_chen_switched_high_beta_physical_excision`)**:
   - Pure BV (`θ = 1 / 2`, net multiplier `3`, `s₀ ≥ 9027 / 10000`, `β₀ = 4254 / 10000`):
     zero-float proof `ln((1 - β₀) / β₀) = ln(5746 / 4254) < 9027 / 30000`, giving positive post-excision budget `s₀ - 3 * ln((1 - β₀) / β₀) > 0`;
   - Lichtman (`θ = 153 / 256`, net multiplier `359 / 153`, `s₀ ≥ 9999 / 10000`, `β₀ = 3951 / 10000`):
     zero-float proof `s₀ - (359 / 153) * ln((1 - β₀) / β₀) > 0`, lifting the right-endpoint Type-I cancellation floor
     from `2 / 3` to `Γ_max(3951 / 10000) = 104196 / 150000 > 6946 / 10000 > 2 / 3`.
5. **`BM68.5` (`umou_odd_real_char_alignment_obstruction_and_shrunk_window_finale`)**:
   - Proves the odd real character rigid alignment identity `χ(y) * (- χ(2n - y)) = 1` whenever
     `χ(-1) = -1`, `χ(-y) = χ(-1) * χ(y)`, `χ(2n - y) = χ(-y)`, and `χ(y)^2 = 1`;
   - Establishes the exact conditional implication bridge on the shrunk window `β ∈ [1 / 8, β₀]`
     connecting the open `18.5%` shrunk-window dispersion lemma `UmouShrunkWindowOpenLemma185`
     with full-interval `ξ ∈ [0, 1)` positivity `1 ≤ N_{1,1}(2n)` and `UmouStrongGoldbachConjecture`.
-/

set_option autoImplicit false

/-! ## Section 1: `χ_{D_*}`-Half-Space Filtered Hybrid Main-Term Full-Interval Positivity (`BM68.1`) -/

/-- Unfiltered hybrid main-term budget `B_unfilt(s₀, ξ) = s₀ - ξ^2` under Siegel correlation parameter `ξ ∈ [0, 1)`. -/
def umouUnfilteredHybridBudget (s0 xi : ℝ) : ℝ :=
  s0 - xi ^ 2

/-- Half-space `χ_{D_*}`-filtered hybrid main-term budget `B_filt(s₀, c_diff, ξ) = (1 - ξ) * (s₀ + c_diff * ξ)`. -/
def umouFilteredHybridBudget (s0 c_diff xi : ℝ) : ℝ :=
  (1 - xi) * (s0 + c_diff * xi)

/-- Theorem BM68.1 (`umou_filtered_siegel_positivity_and_capture_ratio`):
    **`χ_{D_*}`-Half-Space Filtered Hybrid Main-Term Full-Interval Positivity & Capture-Ratio Theorem**:
    1. When `0 < s0 ∧ s0 < 1`, the unfiltered budget `umouUnfilteredHybridBudget s0 xi = s0 - xi^2`
       drops strictly negative (`< 0`) across the entire Siegel-zero regime `xi ∈ Set.Ioo (Real.sqrt s0) 1`;
    2. For every `s0 > 0`, `c_diff > 0`, and **all** `xi ∈ Set.Ico (0 : ℝ) 1`, the half-space filtered
       hybrid main-term budget satisfies `0 < umouFilteredHybridBudget s0 c_diff xi`;
    3. Pure BV hybrid surplus certification (`umouGeneralLowerLA (1 / 8) (1 / 2) - 34915 / 10000 > 9027 / 10000`)
       and exact capture-ratio sandwich at `s0_BV = 9027 / 10000`, `c_diff = 1`:
       for all `xi ∈ Set.Ico (0 : ℝ) 1`,
       `(9027 / 10000 : ℝ) * (1 - xi ^ 2) ≤ (1 - xi) * (9027 / 10000 + xi) ∧
        (1 - xi) * (9027 / 10000 + xi) < 1 - xi ^ 2`,
       and for all `s0 ≥ 9027 / 10000`, `(9027 / 10000 : ℝ) * (1 - xi ^ 2) ≤ umouFilteredHybridBudget s0 1 xi`. -/
theorem umou_filtered_siegel_positivity_and_capture_ratio :
    (∀ s0 : ℝ, 0 < s0 → s0 < 1 →
      ∀ xi ∈ Set.Ioo (Real.sqrt s0) 1, umouUnfilteredHybridBudget s0 xi < 0) ∧
    (∀ s0 c_diff : ℝ, 0 < s0 → 0 < c_diff →
      ∀ xi ∈ Set.Ico (0 : ℝ) 1, 0 < umouFilteredHybridBudget s0 c_diff xi) ∧
    ((9027 / 10000 : ℝ) < umouGeneralLowerLA (1 / 8) (1 / 2) - (34915 / 10000 : ℝ) ∧
     ∀ xi ∈ Set.Ico (0 : ℝ) 1,
       ((9027 / 10000 : ℝ) * (1 - xi ^ 2) ≤ (1 - xi) * (9027 / 10000 + xi) ∧
        (1 - xi) * (9027 / 10000 + xi) < 1 - xi ^ 2) ∧
       (∀ s0 : ℝ, (9027 / 10000 : ℝ) ≤ s0 →
          (9027 / 10000 : ℝ) * (1 - xi ^ 2) ≤ umouFilteredHybridBudget s0 1 xi)) := by
  have h_unfilt :
      ∀ s0 : ℝ, 0 < s0 → s0 < 1 →
        ∀ xi ∈ Set.Ioo (Real.sqrt s0) 1, umouUnfilteredHybridBudget s0 xi < 0 := by
    intro s0 hs0 _hs1 xi hxi
    rcases hxi with ⟨h_gt_sqrt, _h_lt1⟩
    unfold umouUnfilteredHybridBudget
    have h_sqrt_nn : 0 ≤ Real.sqrt s0 := Real.sqrt_nonneg s0
    have h_sq_eq : (Real.sqrt s0) ^ 2 = s0 := Real.sq_sqrt (le_of_lt hs0)
    nlinarith
  have h_filt :
      ∀ s0 c_diff : ℝ, 0 < s0 → 0 < c_diff →
        ∀ xi ∈ Set.Ico (0 : ℝ) 1, 0 < umouFilteredHybridBudget s0 c_diff xi := by
    intro s0 c_diff hs0 hc xi hxi
    rcases hxi with ⟨hxi0, hxi1⟩
    unfold umouFilteredHybridBudget
    have h1 : 0 < 1 - xi := by linarith
    have h2 : 0 < s0 + c_diff * xi := by
      have hmul : 0 ≤ c_diff * xi := mul_nonneg (le_of_lt hc) hxi0
      linarith
    exact mul_pos h1 h2
  have h_bv_surplus :
      (9027 / 10000 : ℝ) < umouGeneralLowerLA (1 / 8) (1 / 2) - (34915 / 10000 : ℝ) := by
    have h9028 :=
      (umou_hybrid_major_arc_erasure_bounds.1.2.2.2.1 (34915 / 10000 : ℝ) (le_refl _)).1
    linarith
  refine ⟨h_unfilt, h_filt, h_bv_surplus, ?_⟩
  intro xi hxi
  rcases hxi with ⟨hxi0, hxi1⟩
  have h_one_sub : 0 < 1 - xi := by linarith
  have h_lo : (9027 / 10000 : ℝ) * (1 - xi ^ 2) ≤ (1 - xi) * (9027 / 10000 + xi) := by
    have h_diff :
        (1 - xi) * (9027 / 10000 + xi) - (9027 / 10000 : ℝ) * (1 - xi ^ 2) =
          (973 / 10000 : ℝ) * xi * (1 - xi) := by
      ring
    have h_nn : 0 ≤ (973 / 10000 : ℝ) * xi * (1 - xi) :=
      mul_nonneg (mul_nonneg (by norm_num) hxi0) (le_of_lt h_one_sub)
    linarith
  have h_hi : (1 - xi) * (9027 / 10000 + xi) < 1 - xi ^ 2 := by
    have h_diff :
        (1 - xi ^ 2) - (1 - xi) * (9027 / 10000 + xi) =
          (973 / 10000 : ℝ) * (1 - xi) := by
      ring
    have h_pos : 0 < (973 / 10000 : ℝ) * (1 - xi) :=
      mul_pos (by norm_num) h_one_sub
    linarith
  refine ⟨⟨h_lo, h_hi⟩, ?_⟩
  intro s0 hs0_ge
  unfold umouFilteredHybridBudget
  have h_mono : (1 - xi) * (9027 / 10000 + xi) ≤ (1 - xi) * (s0 + 1 * xi) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h_one_sub)
  exact le_trans h_lo h_mono

/-! ## Section 2: Four-Variable Determinant Common Quotient Equivalence & Bézout–CRT Dual Phase Factorization (`BM68.2`) -/

/-- Pure Bézout helper: coprime divisors multiply (`IsCoprime x y → x ∣ N → y ∣ N → (x * y) ∣ N`). -/
private theorem umou_coprime_mul_dvd {x y N : ℤ} (hxy : IsCoprime x y) (hx : x ∣ N) (hy : y ∣ N) :
    (x * y) ∣ N := by
  rcases hxy with ⟨a, b, hab⟩
  rcases hx with ⟨kx, hkx⟩
  rcases hy with ⟨ky, hky⟩
  refine ⟨a * ky + b * kx, ?_⟩
  calc
    N = 1 * N := (one_mul N).symm
    _ = (a * x + b * y) * N := by rw [hab]
    _ = a * x * N + b * y * N := by ring
    _ = a * x * (y * ky) + b * y * (x * kx) := by rw [← hky, ← hkx]
    _ = (x * y) * (a * ky + b * kx) := by ring

/-- Pure Bézout helper: `IsCoprime x z → IsCoprime y z → IsCoprime (x * y) z`. -/
private theorem umou_coprime_mul_left {x y z : ℤ} (hxz : IsCoprime x z) (hyz : IsCoprime y z) :
    IsCoprime (x * y) z := by
  rcases hxz with ⟨a1, b1, h1⟩
  rcases hyz with ⟨a2, b2, h2⟩
  refine ⟨a1 * a2, a1 * b2 * x + b1 * a2 * y + b1 * b2 * z, ?_⟩
  calc
    (a1 * a2) * (x * y) + (a1 * b2 * x + b1 * a2 * y + b1 * b2 * z) * z
      = (a1 * x + b1 * z) * (a2 * y + b2 * z) := by ring
    _ = 1 * 1 := by rw [h1, h2]
    _ = 1 := one_mul 1

/-- Theorem BM68.2 (`umou_four_var_determinant_quotient_and_bezout_crt_phase_decoupling`):
    **Four-Variable Determinant Common Quotient Equivalence & Bézout–CRT Dual Phase Complete Factorization Theorem**:
    (a) For coprime integers `q₁, q₂` (`IsCoprime q1 q2`),
        `q2 * y1 - q1 * y2 = 2 * n * (q2 - q1) ↔ ∃ r : ℤ, y1 = 2 * n - q1 * r ∧ y2 = 2 * n - q2 * r`,
        and whenever `q1 ≠ 0`, the common quotient `r` is unique;
    (b) For pairwise coprime nonzero integers `q₁, q₂, u₁, u₂` and modular inverses `w, a₁, a₂` satisfying
        `(q2 * u1) * w ≡ 1 [ZMOD (q1 * u2)]`, `a1 * (q1 * u2) ≡ 1 [ZMOD u1]`, and `a2 * (q2 * u1) ≡ 1 [ZMOD u2]`,
        the numerator `u1 * (q2 - q1) * w - 1 + q1 * u2 * a1 + q1 * u1 * a2` is exactly divisible by `q1 * u1 * u2`,
        and the rational phase difference
        `((q2 - q1) * w : ℚ) / (q1 * u2) - 1 / (q1 * u1 * u2) + (a1 : ℚ) / u1 + (a2 : ℚ) / u2`
        lies unconditionally in `Set.range (Int.cast : ℤ → ℚ)` (so `exp(2πi · phase_diff) = 1`!). -/
theorem umou_four_var_determinant_quotient_and_bezout_crt_phase_decoupling :
    (∀ q1 q2 n y1 y2 : ℤ,
      IsCoprime q1 q2 →
      ((q2 * y1 - q1 * y2 = 2 * n * (q2 - q1) ↔
        ∃ r : ℤ, y1 = 2 * n - q1 * r ∧ y2 = 2 * n - q2 * r) ∧
       (q1 ≠ 0 →
        ∀ r1 r2 : ℤ,
          (y1 = 2 * n - q1 * r1 ∧ y2 = 2 * n - q2 * r1) →
          (y1 = 2 * n - q1 * r2 ∧ y2 = 2 * n - q2 * r2) →
          r1 = r2))) ∧
    (∀ q1 q2 u1 u2 w a1 a2 : ℤ,
      q1 ≠ 0 → q2 ≠ 0 → u1 ≠ 0 → u2 ≠ 0 →
      IsCoprime q1 q2 → IsCoprime q1 u1 → IsCoprime q1 u2 →
      IsCoprime q2 u1 → IsCoprime q2 u2 → IsCoprime u1 u2 →
      (q2 * u1) * w ≡ 1 [ZMOD (q1 * u2)] →
      a1 * (q1 * u2) ≡ 1 [ZMOD u1] →
      a2 * (q2 * u1) ≡ 1 [ZMOD u2] →
      (q1 * u1 * u2) ∣ (u1 * (q2 - q1) * w - 1 + q1 * u2 * a1 + q1 * u1 * a2) ∧
      ((((q2 - q1) * w : ℤ) : ℚ) / ((q1 * u2 : ℤ) : ℚ) -
        1 / ((q1 * u1 * u2 : ℤ) : ℚ) +
        (a1 : ℚ) / (u1 : ℚ) + (a2 : ℚ) / (u2 : ℚ)) ∈ Set.range (Int.cast : ℤ → ℚ)) := by
  constructor
  · -- Part (a): Four-variable determinant common quotient equivalence & uniqueness
    intro q1 q2 n y1 y2 hcop
    refine ⟨?_, ?_⟩
    · constructor
      · intro h_det
        rcases hcop with ⟨a, b, hab⟩
        have h_cross : q2 * (2 * n - y1) = q1 * (2 * n - y2) := by linarith
        let r : ℤ := a * (2 * n - y1) + b * (2 * n - y2)
        refine ⟨r, ?_, ?_⟩
        · have hq1r : q1 * r = 2 * n - y1 := by
            calc
              q1 * r = a * q1 * (2 * n - y1) + b * (q1 * (2 * n - y2)) := by dsimp [r]; ring
              _ = a * q1 * (2 * n - y1) + b * (q2 * (2 * n - y1)) := by rw [← h_cross]
              _ = (a * q1 + b * q2) * (2 * n - y1) := by ring
              _ = 1 * (2 * n - y1) := by rw [hab]
              _ = 2 * n - y1 := one_mul _
          linarith
        · have hq2r : q2 * r = 2 * n - y2 := by
            calc
              q2 * r = a * (q2 * (2 * n - y1)) + b * q2 * (2 * n - y2) := by dsimp [r]; ring
              _ = a * (q1 * (2 * n - y2)) + b * q2 * (2 * n - y2) := by rw [h_cross]
              _ = (a * q1 + b * q2) * (2 * n - y2) := by ring
              _ = 1 * (2 * n - y2) := by rw [hab]
              _ = 2 * n - y2 := one_mul _
          linarith
      · rintro ⟨r, hy1, hy2⟩
        rw [hy1, hy2]
        ring
    · intro hq1 r1 r2 hr1 hr2
      have h_eq : q1 * r1 = q1 * r2 := by linarith [hr1.1, hr2.1]
      exact mul_left_cancel₀ hq1 h_eq
  · -- Part (b): Bézout–CRT dual phase complete factorization
    intro q1 q2 u1 u2 w a1 a2 hq1 _hq2 hu1 hu2 _h_q1q2 h_q1u1 h_q1u2 _h_q2u1 _h_q2u2 h_u1u2
      hw_mod ha1_mod ha2_mod
    let N : ℤ := u1 * (q2 - q1) * w - 1 + q1 * u2 * a1 + q1 * u1 * a2
    have hw_dvd : (q1 * u2) ∣ (1 - (q2 * u1) * w) := Int.modEq_iff_dvd.mp hw_mod
    have ha1_dvd : u1 ∣ (1 - a1 * (q1 * u2)) := Int.modEq_iff_dvd.mp ha1_mod
    have ha2_dvd : u2 ∣ (1 - a2 * (q2 * u1)) := Int.modEq_iff_dvd.mp ha2_mod
    rcases hw_dvd with ⟨kw, hkw⟩
    rcases ha1_dvd with ⟨k1, hk1⟩
    rcases ha2_dvd with ⟨k2, hk2⟩
    -- 1. Divisibility by q1
    have h_q1_dvd : q1 ∣ N := by
      refine ⟨- u2 * kw - u1 * w + u2 * a1 + u1 * a2, ?_⟩
      dsimp [N]
      linear_combination - hkw
    -- 2. Divisibility by u1
    have h_u1_dvd : u1 ∣ N := by
      refine ⟨- k1 + (q2 - q1) * w + q1 * a2, ?_⟩
      dsimp [N]
      linear_combination - hk1
    -- 3. Divisibility by u2 (both w and a2 invert q2 * u1 mod u2: a2 - w = a2*(1 - q2*u1*w) - w*(1 - a2*q2*u1))
    have h_u2_dvd : u2 ∣ N := by
      refine ⟨- q1 * kw + q1 * a1 + q1 * u1 * (a2 * q1 * kw - w * k2), ?_⟩
      dsimp [N]
      linear_combination (- 1 + q1 * u1 * a2) * hkw - (q1 * u1 * w) * hk2
    -- Combine pairwise coprime divisors q1, u1, u2 into (q1 * u1 * u2) ∣ N
    have h_q1u1_dvd : (q1 * u1) ∣ N := umou_coprime_mul_dvd h_q1u1 h_q1_dvd h_u1_dvd
    have h_cop_prod : IsCoprime (q1 * u1) u2 := umou_coprime_mul_left h_q1u2 h_u1u2
    have h_all_dvd : (q1 * u1 * u2) ∣ N := umou_coprime_mul_dvd h_cop_prod h_q1u1_dvd h_u2_dvd
    refine ⟨h_all_dvd, ?_⟩
    rcases h_all_dvd with ⟨m_int, hm_eq⟩
    refine ⟨m_int, ?_⟩
    have hq1_Q : (q1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq1
    have hu1_Q : (u1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu1
    have hu2_Q : (u2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu2
    have h_q1u2_Q : ((q1 * u2 : ℤ) : ℚ) ≠ 0 := by
      push_cast
      exact mul_ne_zero hq1_Q hu2_Q
    have h_prod_Q : ((q1 * u1 * u2 : ℤ) : ℚ) ≠ 0 := by
      push_cast
      exact mul_ne_zero (mul_ne_zero hq1_Q hu1_Q) hu2_Q
    have hN_cast : ((N : ℤ) : ℚ) = ((q1 * u1 * u2 : ℤ) : ℚ) * (m_int : ℚ) := by
      have h1 : N = (q1 * u1 * u2) * m_int := hm_eq
      exact_mod_cast h1
    have h_frac_eq :
        (((q2 - q1) * w : ℤ) : ℚ) / ((q1 * u2 : ℤ) : ℚ) -
          1 / ((q1 * u1 * u2 : ℤ) : ℚ) +
          (a1 : ℚ) / (u1 : ℚ) + (a2 : ℚ) / (u2 : ℚ) =
        ((N : ℤ) : ℚ) / ((q1 * u1 * u2 : ℤ) : ℚ) := by
      dsimp [N]
      push_cast
      field_simp [hq1_Q, hu1_Q, hu2_Q]
    rw [h_frac_eq, hN_cast, mul_div_cancel_left₀ _ h_prod_Q]

/-! ## Section 3: Bilateral Type-I Region Cancellation Piecewise Rational Exponent Chain (`BM68.3`) -/

/-- Piecewise rational Type-I cancellation ceiling `Γ_max(β)` over `β ∈ [1 / 8, 1 / 2]`:
    - `(34 - 38 * β) / 33` on `[1 / 8, 1 / 5)`,
    - `1 - β` on `[1 / 5, 3 / 11]`,
    - `(12 - 4 * β) / 15` on `(3 / 11, 1 / 2]`. -/
noncomputable def umouBilateralTypeIGammaMax (beta : ℝ) : ℝ :=
  if beta < 1 / 5 then (34 - 38 * beta) / 33
  else if beta ≤ 3 / 11 then 1 - beta
  else (12 - 4 * beta) / 15

/-- Theorem BM68.3 (`umou_bilateral_type_i_piecewise_exponent_chain`):
    **Bilateral Type-I Region Cancellation Piecewise Rational Exponent Chain**:
    1. On `β ∈ [1 / 8, 1 / 5)`, `umouBilateralTypeIGammaMax β = (34 - 38 * β) / 33 > 1 - β`,
       with `umouBilateralTypeIGammaMax (1 / 8) = 39 / 44 > 7 / 8` and three-line confluence at `β = 1 / 5`:
       `(34 - 38 * (1 / 5 : ℝ)) / 33 = 4 / 5 ∧ 1 - (1 / 5 : ℝ) = 4 / 5 ∧ 4 * (1 / 5 : ℝ) = 4 / 5`;
    2. On `β ∈ (3 / 11, 1 / 2]`, `umouBilateralTypeIGammaMax β = (12 - 4 * β) / 15 > 1 - β`,
       with `umouBilateralTypeIGammaMax (1 / 2) = 2 / 3`;
    3. Across the entire interval `β ∈ [1 / 8, 1 / 2]`, `(2 / 3 : ℝ) ≤ umouBilateralTypeIGammaMax β`,
       so every bilateral Vaughan Type-I exponent pair `γ₁ < 1 / 3 ∧ γ₂ < 1 / 3` unconditionally falls
       inside the cancellation domain `γ₁ + γ₂ < umouBilateralTypeIGammaMax β`! -/
theorem umou_bilateral_type_i_piecewise_exponent_chain :
    ((∀ beta ∈ Set.Ico (1 / 8 : ℝ) (1 / 5 : ℝ),
        umouBilateralTypeIGammaMax beta = (34 - 38 * beta) / 33 ∧
        1 - beta < (34 - 38 * beta) / 33) ∧
     umouBilateralTypeIGammaMax (1 / 8) = (39 / 44 : ℝ) ∧
     (7 / 8 : ℝ) < (39 / 44 : ℝ) ∧
     ((34 - 38 * (1 / 5 : ℝ)) / 33 = (4 / 5 : ℝ) ∧
      1 - (1 / 5 : ℝ) = (4 / 5 : ℝ) ∧
      4 * (1 / 5 : ℝ) = (4 / 5 : ℝ) ∧
      umouBilateralTypeIGammaMax (1 / 5) = (4 / 5 : ℝ))) ∧
    ((∀ beta ∈ Set.Ioc (3 / 11 : ℝ) (1 / 2 : ℝ),
        umouBilateralTypeIGammaMax beta = (12 - 4 * beta) / 15 ∧
        1 - beta < (12 - 4 * beta) / 15) ∧
     umouBilateralTypeIGammaMax (1 / 2) = (2 / 3 : ℝ)) ∧
    (∀ beta ∈ Set.Icc (1 / 8 : ℝ) (1 / 2 : ℝ),
      (2 / 3 : ℝ) ≤ umouBilateralTypeIGammaMax beta ∧
      ∀ gamma1 gamma2 : ℝ, gamma1 < (1 / 3 : ℝ) → gamma2 < (1 / 3 : ℝ) →
        gamma1 + gamma2 < umouBilateralTypeIGammaMax beta) := by
  have h_seg1 :
      ∀ beta ∈ Set.Ico (1 / 8 : ℝ) (1 / 5 : ℝ),
        umouBilateralTypeIGammaMax beta = (34 - 38 * beta) / 33 ∧
        1 - beta < (34 - 38 * beta) / 33 := by
    intro beta hb
    rcases hb with ⟨_hb_lo, hb_hi⟩
    unfold umouBilateralTypeIGammaMax
    simp only [hb_hi, ↓reduceIte]
    exact ⟨trivial, by linarith⟩
  have h_at_1_8 : umouBilateralTypeIGammaMax (1 / 8) = (39 / 44 : ℝ) := by
    unfold umouBilateralTypeIGammaMax
    have hlt : (1 / 8 : ℝ) < 1 / 5 := by norm_num
    simp only [hlt, ↓reduceIte]
    norm_num
  have h_at_1_5 : umouBilateralTypeIGammaMax (1 / 5) = (4 / 5 : ℝ) := by
    unfold umouBilateralTypeIGammaMax
    have h1 : ¬ ((1 / 5 : ℝ) < 1 / 5) := by norm_num
    have h2 : (1 / 5 : ℝ) ≤ 3 / 11 := by norm_num
    simp only [h1, h2, ↓reduceIte]
    norm_num
  have h_seg3 :
      ∀ beta ∈ Set.Ioc (3 / 11 : ℝ) (1 / 2 : ℝ),
        umouBilateralTypeIGammaMax beta = (12 - 4 * beta) / 15 ∧
        1 - beta < (12 - 4 * beta) / 15 := by
    intro beta hb
    rcases hb with ⟨hb_gt, _hb_le⟩
    have h1 : ¬ (beta < 1 / 5) := by linarith
    have h2 : ¬ (beta ≤ 3 / 11) := not_le.mpr hb_gt
    unfold umouBilateralTypeIGammaMax
    simp only [h1, h2, ↓reduceIte]
    exact ⟨trivial, by linarith⟩
  have h_at_1_2 : umouBilateralTypeIGammaMax (1 / 2) = (2 / 3 : ℝ) := by
    rw [(h_seg3 (1 / 2) ⟨by norm_num, le_refl _⟩).1]
    norm_num
  have h_floor :
      ∀ beta ∈ Set.Icc (1 / 8 : ℝ) (1 / 2 : ℝ),
        (2 / 3 : ℝ) ≤ umouBilateralTypeIGammaMax beta ∧
        ∀ gamma1 gamma2 : ℝ, gamma1 < (1 / 3 : ℝ) → gamma2 < (1 / 3 : ℝ) →
          gamma1 + gamma2 < umouBilateralTypeIGammaMax beta := by
    intro beta hb
    rcases hb with ⟨hb_lo, hb_hi⟩
    have h_ge : (2 / 3 : ℝ) ≤ umouBilateralTypeIGammaMax beta := by
      unfold umouBilateralTypeIGammaMax
      by_cases h1 : beta < 1 / 5
      · simp only [h1, ↓reduceIte]; linarith
      · simp only [h1, ↓reduceIte]
        by_cases h2 : beta ≤ 3 / 11
        · simp only [h2, ↓reduceIte]; linarith
        · simp only [h2, ↓reduceIte]; linarith
    refine ⟨h_ge, ?_⟩
    intro gamma1 gamma2 hg1 hg2
    linarith
  exact ⟨⟨h_seg1, h_at_1_8, by norm_num, ⟨by norm_num, by norm_num, by norm_num, h_at_1_5⟩⟩,
         ⟨h_seg3, h_at_1_2⟩,
         h_floor⟩

/-! ## Section 4: Hybrid-Surplus-Driven Chen-Switched High-`β` Physical-Space Excision (`BM68.4`) -/

/-- Reusable 1-step binary squaring floor helper: `0 ≤ b ≤ q → c ≤ b^2 → c ≤ q^2`. -/
private theorem umou_m68_sq_step {q b c : ℝ} (hb : 0 ≤ b) (h1 : b ≤ q) (h2 : c ≤ b ^ 2) :
    c ≤ q ^ 2 :=
  le_trans h2 (pow_le_pow_left₀ hb h1 2)

/-- Zero-float rational logarithm upper bound `Real.log (5746 / 4254) < 9027 / 30000`
    via 12-step binary squaring `(1 + 3009 / 40960000)^4096 > 5746 / 4254`. -/
private theorem umou_ln_5746_4254_lt :
    Real.log (5746 / 4254 : ℝ) < (9027 / 30000 : ℝ) := by
  set q0 : ℝ := 40963009 / 40960000
  have h_exp1 : q0 ≤ Real.exp (3009 / 40960000 : ℝ) := by
    have h0 := Real.add_one_le_exp (3009 / 40960000 : ℝ)
    dsimp [q0]
    linarith
  have h_pow : q0 ^ 4096 ≤ (Real.exp (3009 / 40960000 : ℝ)) ^ 4096 :=
    pow_le_pow_left₀ (by dsimp [q0]; norm_num) h_exp1 4096
  rw [← Real.exp_nat_mul] at h_pow
  have h_mul : ((4096 : ℕ) : ℝ) * (3009 / 40960000 : ℝ) = (9027 / 30000 : ℝ) := by norm_num
  rw [h_mul] at h_pow
  have hs1 : (10001469292 / 10000000000 : ℝ) ≤ q0 ^ 2 := by dsimp [q0]; norm_num
  have hs2 : (10002938799 / 10000000000 : ℝ) ≤ q0 ^ 4 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs1 (by norm_num)
  have hs3 : (10005878461 / 10000000000 : ℝ) ≤ q0 ^ 8 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs2 (by norm_num)
  have hs4 : (10011760377 / 10000000000 : ℝ) ≤ q0 ^ 16 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs3 (by norm_num)
  have hs5 : (10023534584 / 10000000000 : ℝ) ≤ q0 ^ 32 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs4 (by norm_num)
  have hs6 : (10047124555 / 10000000000 : ℝ) ≤ q0 ^ 64 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs5 (by norm_num)
  have hs7 : (10094471182 / 10000000000 : ℝ) ≤ q0 ^ 128 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs6 (by norm_num)
  have hs8 : (10189834844 / 10000000000 : ℝ) ≤ q0 ^ 256 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs7 (by norm_num)
  have hs9 : (10383273414 / 10000000000 : ℝ) ≤ q0 ^ 512 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs8 (by norm_num)
  have hs10 : (10781236678 / 10000000000 : ℝ) ≤ q0 ^ 1024 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs9 (by norm_num)
  have hs11 : (11623506430 / 10000000000 : ℝ) ≤ q0 ^ 2048 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs10 (by norm_num)
  have hs12 : (13510590172 / 10000000000 : ℝ) ≤ q0 ^ 4096 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs11 (by norm_num)
  have h_lt_exp : (5746 / 4254 : ℝ) < Real.exp (9027 / 30000 : ℝ) :=
    lt_of_lt_of_le (by norm_num : (5746 / 4254 : ℝ) < 13510590172 / 10000000000) (le_trans hs12 h_pow)
  have h_log := Real.log_lt_log (by norm_num : (0 : ℝ) < 5746 / 4254) h_lt_exp
  rwa [Real.log_exp] at h_log

/-- Zero-float rational logarithm upper bound `Real.log (6049 / 3951) < 4261 / 10000`
    via 12-step binary squaring `(1 + 4261 / 40960000)^4096 > 6049 / 3951`. -/
private theorem umou_ln_6049_3951_lt :
    Real.log (6049 / 3951 : ℝ) < (4261 / 10000 : ℝ) := by
  set q0 : ℝ := 40964261 / 40960000
  have h_exp1 : q0 ≤ Real.exp (4261 / 40960000 : ℝ) := by
    have h0 := Real.add_one_le_exp (4261 / 40960000 : ℝ)
    dsimp [q0]
    linarith
  have h_pow : q0 ^ 4096 ≤ (Real.exp (4261 / 40960000 : ℝ)) ^ 4096 :=
    pow_le_pow_left₀ (by dsimp [q0]; norm_num) h_exp1 4096
  rw [← Real.exp_nat_mul] at h_pow
  have h_mul : ((4096 : ℕ) : ℝ) * (4261 / 40960000 : ℝ) = (4261 / 10000 : ℝ) := by norm_num
  rw [h_mul] at h_pow
  have hs1 : (10002080674 / 10000000000 : ℝ) ≤ q0 ^ 2 := by dsimp [q0]; norm_num
  have hs2 : (10004161780 / 10000000000 : ℝ) ≤ q0 ^ 4 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs1 (by norm_num)
  have hs3 : (10008325292 / 10000000000 : ℝ) ≤ q0 ^ 8 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs2 (by norm_num)
  have hs4 : (10016657515 / 10000000000 : ℝ) ≤ q0 ^ 16 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs3 (by norm_num)
  have hs5 : (10033342777 / 10000000000 : ℝ) ≤ q0 ^ 32 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs4 (by norm_num)
  have hs6 : (10066796728 / 10000000000 : ℝ) ≤ q0 ^ 64 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs5 (by norm_num)
  have hs7 : (10134039636 / 10000000000 : ℝ) ≤ q0 ^ 128 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs6 (by norm_num)
  have hs8 : (10269875934 / 10000000000 : ℝ) ≤ q0 ^ 256 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs7 (by norm_num)
  have hs9 : (10547035169 / 10000000000 : ℝ) ≤ q0 ^ 512 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs8 (by norm_num)
  have hs10 : (11123995085 / 10000000000 : ℝ) ≤ q0 ^ 1024 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs9 (by norm_num)
  have hs11 : (12374326665 / 10000000000 : ℝ) ≤ q0 ^ 2048 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs10 (by norm_num)
  have hs12 : (15312396041 / 10000000000 : ℝ) ≤ q0 ^ 4096 := by
    simpa [← pow_mul] using umou_m68_sq_step (by norm_num) hs11 (by norm_num)
  have h_lt_exp : (6049 / 3951 : ℝ) < Real.exp (4261 / 10000 : ℝ) :=
    lt_of_lt_of_le (by norm_num : (6049 / 3951 : ℝ) < 15312396041 / 10000000000) (le_trans hs12 h_pow)
  have h_log := Real.log_lt_log (by norm_num : (0 : ℝ) < 6049 / 3951) h_lt_exp
  rwa [Real.log_exp] at h_log

/-- Theorem BM68.4 (`umou_chen_switched_high_beta_physical_excision`):
    **Hybrid-Surplus-Driven Chen-Switched High-`β` Endpoint Physical-Space Excision Theorem**:
    1. **Pure Bombieri–Vinogradov (`θ = 1 / 2`, switching factor `4`, net multiplier `3`, `s₀ ≥ 9027 / 10000`)**:
       At `β₀ = 4254 / 10000`, `(1 - β₀) / β₀ = 5746 / 4254`, `Real.log ((1 - β₀) / β₀) < 9027 / 30000`,
       so physically excising all high-`β` semiprimes `β ∈ (4254 / 10000, 1 / 2]` preserves strict positivity
       `0 < s₀ - 3 * Real.log ((1 - β₀) / β₀)` and `0 < umouFilteredHybridBudget (s₀ - 3 * Real.log ((1 - β₀) / β₀)) 1 ξ`
       for all `ξ ∈ [0, 1)`, while lifting the right-endpoint Type-I floor to
       `umouBilateralTypeIGammaMax (4254 / 10000) = 102984 / 150000 > 6865 / 10000 > 2 / 3`;
    2. **Unconditional Lichtman (`θ = 153 / 256`, net multiplier `359 / 153`, `s₀ ≥ 9999 / 10000`)**:
       At `β₀ = 3951 / 10000`, `(1 - β₀) / β₀ = 6049 / 3951`, `Real.log ((1 - β₀) / β₀) < 4261 / 10000`,
       so physically excising `β ∈ (3951 / 10000, 1 / 2]` preserves strict positivity
       `0 < s₀ - (359 / 153 : ℝ) * Real.log ((1 - β₀) / β₀)` and `0 < umouFilteredHybridBudget (s₀ - (359 / 153) * Real.log ((1 - β₀) / β₀)) 1 ξ`
       for all `ξ ∈ [0, 1)`, while lifting the right-endpoint Type-I floor across the entire shrunk window `[1 / 8, 3951 / 10000]` to
       **`umouBilateralTypeIGammaMax (3951 / 10000) = 104196 / 150000 > 6946 / 10000 > 2 / 3`**! -/
theorem umou_chen_switched_high_beta_physical_excision :
    (let beta0_bv : ℝ := 4254 / 10000
     (1 - beta0_bv) / beta0_bv = (5746 / 4254 : ℝ) ∧
     Real.log ((1 - beta0_bv) / beta0_bv) < (9027 / 30000 : ℝ) ∧
     (∀ s0 : ℝ, (9027 / 10000 : ℝ) ≤ s0 →
        0 < s0 - 3 * Real.log ((1 - beta0_bv) / beta0_bv) ∧
        ∀ xi ∈ Set.Ico (0 : ℝ) 1,
          0 < umouFilteredHybridBudget (s0 - 3 * Real.log ((1 - beta0_bv) / beta0_bv)) 1 xi) ∧
     umouBilateralTypeIGammaMax beta0_bv = (102984 / 150000 : ℝ) ∧
     (6865 / 10000 : ℝ) < umouBilateralTypeIGammaMax beta0_bv ∧
     (2 / 3 : ℝ) < (6865 / 10000 : ℝ)) ∧
    (let beta0_licht : ℝ := 3951 / 10000
     (1 - beta0_licht) / beta0_licht = (6049 / 3951 : ℝ) ∧
     Real.log ((1 - beta0_licht) / beta0_licht) < (4261 / 10000 : ℝ) ∧
     (∀ s0 : ℝ, (9999 / 10000 : ℝ) ≤ s0 →
        0 < s0 - (359 / 153 : ℝ) * Real.log ((1 - beta0_licht) / beta0_licht) ∧
        ∀ xi ∈ Set.Ico (0 : ℝ) 1,
          0 < umouFilteredHybridBudget
                (s0 - (359 / 153 : ℝ) * Real.log ((1 - beta0_licht) / beta0_licht)) 1 xi) ∧
     umouBilateralTypeIGammaMax beta0_licht = (104196 / 150000 : ℝ) ∧
     (6946 / 10000 : ℝ) < umouBilateralTypeIGammaMax beta0_licht ∧
     (2 / 3 : ℝ) < (6946 / 10000 : ℝ) ∧
     (∀ beta ∈ Set.Icc (1 / 8 : ℝ) beta0_licht,
        (104196 / 150000 : ℝ) ≤ umouBilateralTypeIGammaMax beta)) := by
  have h_filt_pos := umou_filtered_siegel_positivity_and_capture_ratio.2.1
  -- 1. Pure BV excision at β₀ = 4254 / 10000
  have h_bv_ratio : (1 - (4254 / 10000 : ℝ)) / (4254 / 10000 : ℝ) = (5746 / 4254 : ℝ) := by norm_num
  have h_bv_ln : Real.log ((1 - (4254 / 10000 : ℝ)) / (4254 / 10000 : ℝ)) < (9027 / 30000 : ℝ) := by
    rw [h_bv_ratio]
    exact umou_ln_5746_4254_lt
  have h_bv_gmax : umouBilateralTypeIGammaMax (4254 / 10000 : ℝ) = (102984 / 150000 : ℝ) := by
    unfold umouBilateralTypeIGammaMax
    have h1 : ¬ ((4254 / 10000 : ℝ) < 1 / 5) := by norm_num
    have h2 : ¬ ((4254 / 10000 : ℝ) ≤ 3 / 11) := by norm_num
    simp only [h1, h2, ↓reduceIte]
    norm_num
  -- 2. Lichtman excision at β₀ = 3951 / 10000
  have h_li_ratio : (1 - (3951 / 10000 : ℝ)) / (3951 / 10000 : ℝ) = (6049 / 3951 : ℝ) := by norm_num
  have h_li_ln : Real.log ((1 - (3951 / 10000 : ℝ)) / (3951 / 10000 : ℝ)) < (4261 / 10000 : ℝ) := by
    rw [h_li_ratio]
    exact umou_ln_6049_3951_lt
  have h_li_gmax : umouBilateralTypeIGammaMax (3951 / 10000 : ℝ) = (104196 / 150000 : ℝ) := by
    unfold umouBilateralTypeIGammaMax
    have h1 : ¬ ((3951 / 10000 : ℝ) < 1 / 5) := by norm_num
    have h2 : ¬ ((3951 / 10000 : ℝ) ≤ 3 / 11) := by norm_num
    simp only [h1, h2, ↓reduceIte]
    norm_num
  have h_li_window :
      ∀ beta ∈ Set.Icc (1 / 8 : ℝ) (3951 / 10000 : ℝ),
        (104196 / 150000 : ℝ) ≤ umouBilateralTypeIGammaMax beta := by
    intro beta hb
    rcases hb with ⟨hb_lo, hb_hi⟩
    unfold umouBilateralTypeIGammaMax
    by_cases h1 : beta < 1 / 5
    · simp only [h1, ↓reduceIte]; linarith
    · simp only [h1, ↓reduceIte]
      by_cases h2 : beta ≤ 3 / 11
      · simp only [h2, ↓reduceIte]; linarith
      · simp only [h2, ↓reduceIte]; linarith
  refine ⟨⟨h_bv_ratio, h_bv_ln, ?_, h_bv_gmax, by rw [h_bv_gmax]; norm_num, by norm_num⟩,
          ⟨h_li_ratio, h_li_ln, ?_, h_li_gmax, by rw [h_li_gmax]; norm_num, by norm_num, h_li_window⟩⟩
  · intro s0 hs0
    have h_net : 0 < s0 - 3 * Real.log ((1 - (4254 / 10000 : ℝ)) / (4254 / 10000 : ℝ)) := by linarith
    exact ⟨h_net, fun xi hxi => h_filt_pos _ 1 h_net (by norm_num) xi hxi⟩
  · intro s0 hs0
    have h_net :
        0 < s0 - (359 / 153 : ℝ) * Real.log ((1 - (3951 / 10000 : ℝ)) / (3951 / 10000 : ℝ)) := by
      linarith
    exact ⟨h_net, fun xi hxi => h_filt_pos _ 1 h_net (by norm_num) xi hxi⟩

/-! ## Section 5: Large-Divisor Odd Real Character Rigid Alignment Obstruction & Shrunk-Window Finale Bridge (`BM68.5`) -/

/-- Explicit open shrunk-window bilinear dispersion hypothesis `L_{18.5%}` on `β ∈ [1 / 8, β₀]`:
    given `s0 > 0` and Chen-switching net multiplier `M_net > 0` with `s0_net := s0 - M_net * ln((1 - β₀) / β₀) > 0`,
    asserts that for every `n : ℕ` with `10000 ≤ 2 * n`, there exist a Siegel correlation parameter
    `xi_n ∈ [0, 1)`, a positive normalization scale `W_scale n > 0`, and a shrunk-window `[1 / 8, β₀]`
    residual error `R_shrunk n` strictly bounded by the half-space filtered budget
    `R_shrunk n < umouFilteredHybridBudget s0_net 1 xi_n`, such that the bilateral pure-prime cell count
    `N_{1,1}(2n)` satisfies `W_scale n * (umouFilteredHybridBudget s0_net 1 xi_n - R_shrunk n) ≤ (umouContingencyN11 n (umouIntCbrt (2 * n)) : ℝ)`. -/
def UmouShrunkWindowOpenLemma185
    (s0 M_net beta0 : ℝ) (xi_seq W_scale R_shrunk : ℕ → ℝ) : Prop :=
  let s0_net := s0 - M_net * Real.log ((1 - beta0) / beta0)
  0 < s0_net ∧
  ∀ n : ℕ, 10000 ≤ 2 * n →
    xi_seq n ∈ Set.Ico (0 : ℝ) 1 ∧
    0 < W_scale n ∧
    R_shrunk n < umouFilteredHybridBudget s0_net 1 (xi_seq n) ∧
    W_scale n * (umouFilteredHybridBudget s0_net 1 (xi_seq n) - R_shrunk n) ≤
      (umouContingencyN11 n (umouIntCbrt (2 * n)) : ℝ)

/-- Theorem BM68.5 (`umou_odd_real_char_alignment_obstruction_and_shrunk_window_finale`):
    **Large-Divisor Odd Real Character Rigid Alignment Obstruction Witness & Shrunk-Window Conditional Finale Bridge**:
    1. **Rigid Alignment Obstruction Witness**:
       For every real-valued character `χ : ℤ → ℝ` and every `n y : ℤ`, whenever
       `χ (-1) = -1`, `χ (-y) = χ (-1) * χ y`, `χ (2 * n - y) = χ (-y)`, and `(χ y) ^ 2 = 1`,
       we unconditionally have `χ y * (- χ (2 * n - y)) = 1` (and over any finite support `T : Finset ℤ`
       satisfying those conditions at every `y ∈ T`, `∑ y ∈ T, χ y * (- χ (2 * n - y)) = (T.card : ℝ)`,
       demonstrating why arbitrary-weight bilinear norm bounds cannot create de-alignment without
       prime/half-space structure);
    2. **Shrunk-Window `β ∈ [1 / 8, β₀]` Conditional Finale Bridge**:
       At Lichtman's excised endpoint `β₀ = 3951 / 10000` (`s₀ = 9999 / 10000`, `M_net = 359 / 153`,
       where `s0_net > 0` and `Γ_max(β) ≥ 104196 / 150000 > 6946 / 10000 > 2 / 3` across `[1 / 8, β₀]`
       are unconditionally certified by `BM68.4`), the explicit open shrunk-window lemma
       `UmouShrunkWindowOpenLemma185 (9999 / 10000) (359 / 153) (3951 / 10000) xi_seq W_scale R_shrunk`
       unconditionally implies:
       - `∀ n : ℕ, 10000 ≤ 2 * n → 1 ≤ umouContingencyN11 n (umouIntCbrt (2 * n))`, and
       - `(∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture`! -/
theorem umou_odd_real_char_alignment_obstruction_and_shrunk_window_finale :
    ((∀ (χ : ℤ → ℝ) (n y : ℤ),
        χ (-1) = -1 →
        χ (-y) = χ (-1) * χ y →
        χ (2 * n - y) = χ (-y) →
        (χ y) ^ 2 = 1 →
        χ y * (- χ (2 * n - y)) = 1) ∧
     (∀ (χ : ℤ → ℝ) (n : ℤ) (T : Finset ℤ),
        χ (-1) = -1 →
        (∀ y ∈ T, χ (-y) = χ (-1) * χ y ∧ χ (2 * n - y) = χ (-y) ∧ (χ y) ^ 2 = 1) →
        T.sum (fun y => χ y * (- χ (2 * n - y))) = (T.card : ℝ))) ∧
    (let s0_licht : ℝ := 9999 / 10000
     let M_licht : ℝ := 359 / 153
     let beta0_licht : ℝ := 3951 / 10000
     0 < s0_licht - M_licht * Real.log ((1 - beta0_licht) / beta0_licht) ∧
     (∀ xi ∈ Set.Ico (0 : ℝ) 1,
        0 < umouFilteredHybridBudget
              (s0_licht - M_licht * Real.log ((1 - beta0_licht) / beta0_licht)) 1 xi) ∧
     (∀ {xi_seq W_scale R_shrunk : ℕ → ℝ},
        UmouShrunkWindowOpenLemma185 s0_licht M_licht beta0_licht xi_seq W_scale R_shrunk →
        (∀ n : ℕ, 10000 ≤ 2 * n → 1 ≤ umouContingencyN11 n (umouIntCbrt (2 * n))) ∧
        (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧
        UmouStrongGoldbachConjecture)) := by
  have h_pt_align :
      ∀ (χ : ℤ → ℝ) (n y : ℤ),
        χ (-1) = -1 →
        χ (-y) = χ (-1) * χ y →
        χ (2 * n - y) = χ (-y) →
        (χ y) ^ 2 = 1 →
        χ y * (- χ (2 * n - y)) = 1 := by
    intro χ n y h_odd h_mul h_per h_sq
    rw [h_per, h_mul, h_odd]
    linarith
  have h_sum_align :
      ∀ (χ : ℤ → ℝ) (n : ℤ) (T : Finset ℤ),
        χ (-1) = -1 →
        (∀ y ∈ T, χ (-y) = χ (-1) * χ y ∧ χ (2 * n - y) = χ (-y) ∧ (χ y) ^ 2 = 1) →
        T.sum (fun y => χ y * (- χ (2 * n - y))) = (T.card : ℝ) := by
    intro χ n T h_odd hT
    have h_congr : ∀ y ∈ T, χ y * (- χ (2 * n - y)) = (1 : ℝ) := by
      intro y hy
      obtain ⟨h1, h2, h3⟩ := hT y hy
      exact h_pt_align χ n y h_odd h1 h2 h3
    rw [Finset.sum_congr rfl h_congr, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Unconditional positivity of Lichtman post-excision filtered budget from BM68.4
  have h_exc_li := (umou_chen_switched_high_beta_physical_excision.2.2.2.1 (9999 / 10000 : ℝ) (le_refl _))
  refine ⟨⟨h_pt_align, h_sum_align⟩, ⟨h_exc_li.1, h_exc_li.2, ?_⟩⟩
  intro xi_seq W_scale R_shrunk h_open
  obtain ⟨_hs0_pos, h_all_large⟩ := h_open
  have h_n11_all : ∀ n : ℕ, 10000 ≤ 2 * n → 1 ≤ umouContingencyN11 n (umouIntCbrt (2 * n)) := by
    intro n h2n
    obtain ⟨_hxi, hW_pos, hR_lt, h_le_N11⟩ := h_all_large n h2n
    have h_pos_real : (0 : ℝ) < (umouContingencyN11 n (umouIntCbrt (2 * n)) : ℝ) := by
      have h_diff_pos :
          0 < umouFilteredHybridBudget
                ((9999 / 10000 : ℝ) - (359 / 153 : ℝ) *
                  Real.log ((1 - (3951 / 10000 : ℝ)) / (3951 / 10000 : ℝ)))
                1 (xi_seq n) - R_shrunk n := by
        linarith
      exact lt_of_lt_of_le (mul_pos hW_pos h_diff_pos) h_le_N11
    have h_pos_nat : 0 < umouContingencyN11 n (umouIntCbrt (2 * n)) := by
      exact_mod_cast h_pos_real
    omega
  have h_r2_all : ∀ n : ℕ, 2 ≤ n → 0 < umouR2 n := by
    intro n hn2
    by_cases h_lt : 2 * n < 10000
    · exact umou_executable_finite_cert_10000 n hn2 h_lt
    · have h2n : 10000 ≤ 2 * n := le_of_not_gt h_lt
      have hN11 : 1 ≤ umouContingencyN11 n (umouIntCbrt (2 * n)) := h_n11_all n h2n
      have h_triad :=
        umou_atomic_triad_equivalence_and_66_module_grand_finale.1 n ∅ hn2 (Finset.empty_subset _)
      have hg1 := h_triad.2.2.2.1.mpr hN11
      exact (h_triad.2.2.2.2 hg1).1
  exact ⟨h_n11_all, h_r2_all, fun n hn2 => (umou_r2_pos_iff_strong_goldbach n).mp (h_r2_all n hn2)⟩

end Goldbach.UmouFilteredSiegelPositivityAndBezoutCRTPhaseDecoupling
