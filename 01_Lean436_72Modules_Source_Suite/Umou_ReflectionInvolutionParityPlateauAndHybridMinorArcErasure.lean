module

public import Umou_FourthRootPositiveDenominatorHadamardChowlaAndAtomicTriad
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

@[expose] public section

namespace Goldbach.UmouReflectionInvolutionParityPlateauAndHybridMinorArcErasure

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

/-!
# Module 67: Reflection Involution `J_{2n}` Orthogonal Parity Decomposition & `31.51%` Even-Energy Goldbach Threshold, Continuum Parity Plateau Rigidity `α ∈ [1 / 3, 1 / 2)` at `θ = 1`, Hybrid Major-Arc Composite Erasure (`θ = 1 / 2, α = 1 / 8` & `θ = 153 / 256, α* = 153 / 832`), Zero-Float Buchstab `Ω = 3` Integral Excision & Unconditional Hadamard–Chowla Activation, and `z`-Smooth Radical Möbius Duality Grand Finale (`Umou_ReflectionInvolutionParityPlateauAndHybridMinorArcErasure.lean`)

This culminating 67th formal mathematical module proves five unconditional kernel theorems
(`BM67.1`–`BM67.5`, `autoImplicit = false`, zero `sorry`, zero custom `axiom`, zero `native_decide`):

1. **`BM67.1` (`umou_reflection_involution_orthogonal_parity_energy_identity`)**:
   - Midpoint-symmetric bilateral pre-sifted universe `umouSymBilateralUniverse n z` (`S_tilde`),
     satisfying reflection involution closure `∀ m, m ∈ S_tilde ↔ 2 * n - m ∈ S_tilde`;
   - `(a)` Orthogonal & Pythagorean parity decomposition into `ψ_plus` and `ψ_minus`:
     `∑ ψ_plus * ψ_minus = 0` and `∑ ψ^2 = ∑ ψ_plus^2 + ∑ ψ_minus^2`;
   - `(b)` Reflection cosine identity `∑ (- ψ m) * ψ(2n - m) = ∑ ψ_minus^2 - ∑ ψ_plus^2`, and
     `(∑ (- ψ m) * ψ(2n - m)) / E_tot = 1 - 2 * E_plus` whenever `E_tot ≠ 0`;
   - `(c)` Mean-zero primality vector `ψ_prime`: `∑ ψ_prime = 0`, threshold bound
     `(1 - 2 * p_bar) / (2 * (1 - p_bar)) ≤ 23 / 73 < 3151 / 10000` (reflection cosine
     `< 27 / 73 < 3699 / 10000`) for `p_bar ∈ [27 / 100, 1)`, and unconditional Goldbach pair
     existence `UmouStrongGoldbachAt n` whenever `E_plus > (1 - 2 * p_bar) / (2 * (1 - p_bar))`.
2. **`BM67.2` (`umou_continuum_parity_plateau_rigidity`)**:
   - Chen-switched upper-bound family `umouChenSwitchedUpperUB alpha theta I_high`;
   - `(a)` Exact specialization `umouChenSwitchedUpperUB (1 / 3) theta 0 = umouBilateralUpperUB theta`;
   - `(b)` Continuum parity plateau across `α ∈ [1 / 3, 1 / 2)` at `θ = 1, I_high = 0`:
     `0 < umouGeneralLowerLA alpha 1` and `√(U_B / L_A) = 1`;
   - `(c)` Universal sub-EH barrier `1 ≤ √(U_B / L_A)` for all `α ∈ (0, 1 / 2)`, `θ ∈ (2α, 1]`, `I_high ≥ 0`
     (and strict `1 < √(U_B / L_A)` whenever `θ < 1 ∨ 0 < I_high`).
3. **`BM67.3` (`umou_hybrid_major_arc_erasure_bounds`)**:
   - `(a)` Pure Bombieri–Vinogradov `θ = 1 / 2` with eighth-root pre-sifting `α = 1 / 8`:
     `umouGeneralLowerLA (1 / 8) (1 / 2) = 4 * ln 3 > 43943 / 10000 > 4392 / 1000`, net budget
     `> 9028 / 10000 > 9 / 10` against `M_comp ≤ 34915 / 10000`, collision ratio `< 7946 / 10000 < 1`;
   - `(b)` Unconditional Lichtman `θ = 153 / 256` at `α* = 153 / 832`:
     `umouGeneralLowerLA (153 / 832) (153 / 256) = (1024 / 153) * ln(3 / 2) > 2713 / 1000`,
     collision ratio `(20532 / 10000) / L_A < 7568 / 10000 < 1`.
4. **`BM67.4` (`umou_fourth_root_omega3_excision_activates_chowla`)**:
   - Zero-float FTC rational bracketing `1470 / 10000 < ∫_2^3 ln(v - 1) / v dv < 1473 / 10000`
     (certifying `> 1468 / 10000`), `32974 / 100000 < ln(89 / 64)`, and unconditional positive
     `Ω = 3`-excised margin `umouGeneralLowerLA (1 / 4) (153 / 256) - (512 / 153) * ∫_2^3 > 6105 / 10000 > 3 / 5 > 0`;
   - Finite combinatorial `Ω = 3` Liouville excision identity on `(n, 2n)` and unconditional
     activation of `1 ≤ N11_4 ∧ UmouStrongGoldbachAt n` on the `Ω ≤ 2`-excised fourth-root universe
     without assuming `1 ≤ N12_4 ∧ 1 ≤ N21_4`.
5. **`BM67.5` (`umou_radical_smooth_duality_and_67_module_grand_finale`)**:
   - Exact `z`-smooth divisor Möbius radical duality on `y ∈ (z, (z + 1)^2)` (`z ≥ 2`), showing
     `1_{Prime}(y) = ∑_{d ∈ D_z(y), d ≤ z} μ(d) + 1_{P^+(y) ≤ z} ∑_{d ∈ D_z(y), d > z} μ(d)` with
     complete vanishing of the `d > z` tail whenever `P^+(y) > z`, culminated in the 67-Module Grand Finale.
-/

set_option autoImplicit false

/-! ## Section 1: Reflection Involution `J_{2n}` Orthogonal Parity Energy Identity & `31.51%` Even-Energy Goldbach Criterion (`BM67.1`) -/

/-- Midpoint-symmetric bilateral pre-sifted universe `S̃(n, z) ⊆ (z, 2n - z) \ {n}`:
    all `m ∈ (z, 2n - z)` with `m ≠ n` such that neither `m` nor `2n - m` has a prime divisor in `[2, z]`. -/
def umouSymBilateralUniverse (n z : ℕ) : Finset ℕ :=
  ((Finset.Ioo z (2 * n - z)).erase n).filter (fun m =>
    ∀ q ∈ Finset.Icc 2 z, Nat.Prime q → ¬ (q ∣ m) ∧ ¬ (q ∣ (2 * n - m)))

/-- Even component `(ψ(m) + ψ(2n - m)) / 2` under the reflection involution `J_{2n}(m) = 2n - m`. -/
noncomputable def umouReflEvenPart (n : ℕ) (ψ : ℕ → ℝ) (m : ℕ) : ℝ :=
  (ψ m + ψ (2 * n - m)) / 2

/-- Odd component `(ψ(m) - ψ(2n - m)) / 2` under the reflection involution `J_{2n}(m) = 2n - m`. -/
noncomputable def umouReflOddPart (n : ℕ) (ψ : ℕ → ℝ) (m : ℕ) : ℝ :=
  (ψ m - ψ (2 * n - m)) / 2

/-- Empirical prime density `p̄ = |{m ∈ S̃ | Prime m}| / |S̃|` on `umouSymBilateralUniverse n z`. -/
noncomputable def umouSymPrimeDensity (n z : ℕ) : ℝ :=
  (((umouSymBilateralUniverse n z).filter Nat.Prime).card : ℝ) /
    ((umouSymBilateralUniverse n z).card : ℝ)

/-- Mean-zero centered primality indicator `ψ_prime(m) = 1_{Prime}(m) - p̄`. -/
noncomputable def umouMeanZeroPrimeVec (n z : ℕ) (m : ℕ) : ℝ :=
  (if Nat.Prime m then (1 : ℝ) else 0) - umouSymPrimeDensity n z

/-- Unconditional reflection involution closure: for all `n z m : ℕ`,
    `m ∈ umouSymBilateralUniverse n z ↔ 2 * n - m ∈ umouSymBilateralUniverse n z`. -/
theorem umou_sym_bilateral_universe_refl_iff (n z m : ℕ) :
    m ∈ umouSymBilateralUniverse n z ↔ 2 * n - m ∈ umouSymBilateralUniverse n z := by
  have h_fwd : ∀ a b : ℕ, a ∈ umouSymBilateralUniverse n z → b = 2 * n - a →
      b ∈ umouSymBilateralUniverse n z := by
    intro a b ha hb_eq
    unfold umouSymBilateralUniverse at ha ⊢
    rcases Finset.mem_filter.mp ha with ⟨ha_er, ha_sift⟩
    rcases Finset.mem_erase.mp ha_er with ⟨ha_ne_n, ha_ioo⟩
    rcases Finset.mem_Ioo.mp ha_ioo with ⟨hz_lt_a, ha_lt_hi⟩
    have h_inv : 2 * n - b = a := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩, ?_⟩
    intro q hq hq_pr
    rw [h_inv, hb_eq]
    exact (ha_sift q hq hq_pr).symm
  constructor
  · intro hm
    exact h_fwd m (2 * n - m) hm rfl
  · intro h2nm
    have h2_er := (Finset.mem_filter.mp h2nm).1
    have h2_ioo := (Finset.mem_erase.mp h2_er).2
    have h_pos : z < 2 * n - m := (Finset.mem_Ioo.mp h2_ioo).1
    exact h_fwd (2 * n - m) m h2nm (by omega)

/-- Reflection invariance of real sums over `umouSymBilateralUniverse n z`:
    `∑ m ∈ S̃, g(2n - m) = ∑ m ∈ S̃, g(m)`. -/
theorem umou_sym_bilateral_universe_sum_refl (n z : ℕ) (g : ℕ → ℝ) :
    (umouSymBilateralUniverse n z).sum (fun m => g (2 * n - m)) =
      (umouSymBilateralUniverse n z).sum g := by
  apply Finset.sum_nbij' (fun m => 2 * n - m) (fun m => 2 * n - m)
  · intro m hm
    exact (umou_sym_bilateral_universe_refl_iff n z m).mp hm
  · intro m hm
    exact (umou_sym_bilateral_universe_refl_iff n z m).mp hm
  · intro m hm
    have hm_ioo := (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).2
    have hm_hi := (Finset.mem_Ioo.mp hm_ioo).2
    omega
  · intro m hm
    have hm_ioo := (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).2
    have hm_hi := (Finset.mem_Ioo.mp hm_ioo).2
    omega
  · intro _ _
    rfl

/-- Theorem BM67.1 (`umou_reflection_involution_orthogonal_parity_energy_identity`):
    **Reflection Involution `J_{2n}` Orthogonal Parity Decomposition, `cos φ = 1 - 2 E_+` Identity & `31.51%` Even-Energy Goldbach Threshold**:
    - Involution closure: `∀ n z m, m ∈ S_tilde ↔ 2 * n - m ∈ S_tilde`;
    - (a) Orthogonality `∑ ψ_plus * ψ_minus = 0` and Pythagorean identity `∑ ψ^2 = ∑ ψ_plus^2 + ∑ ψ_minus^2`;
    - (b) Reflection cosine identity `∑ (- ψ m) * ψ(2n - m) = ∑ ψ_minus^2 - ∑ ψ_plus^2`, and
          when `E_tot ≠ 0`, `(∑ (- ψ m) * ψ(2n - m)) / E_tot = 1 - 2 * E_plus`;
    - (c) Mean-zero primality vector `∑ ψ_prime = 0`, explicit threshold evaluation at `p_bar ≥ 27 / 100`
          (`(1 - 2 * p_bar) / (2 * (1 - p_bar)) ≤ 23 / 73 < 3151 / 10000` and `1 - 2 * (23 / 73) = 27 / 73 < 3699 / 10000`),
          and unconditional Goldbach pair certification `(∃ m ∈ S_tilde, Nat.Prime m ∧ Nat.Prime (2 * n - m)) ∧ UmouStrongGoldbachAt n`
          whenever `2 ≤ n ∧ z < n ∧ 0 < p_bar ∧ p_bar < 1` and `E_plus > (1 - 2 * p_bar) / (2 * (1 - p_bar))`. -/
theorem umou_reflection_involution_orthogonal_parity_energy_identity :
    (∀ n z m : ℕ, m ∈ umouSymBilateralUniverse n z ↔ 2 * n - m ∈ umouSymBilateralUniverse n z) ∧
    (∀ (n z : ℕ) (ψ : ℕ → ℝ),
      let S_tilde := umouSymBilateralUniverse n z
      let ψ_plus := umouReflEvenPart n ψ
      let ψ_minus := umouReflOddPart n ψ
      S_tilde.sum (fun m => ψ_plus m * ψ_minus m) = 0 ∧
      S_tilde.sum (fun m => (ψ m) ^ 2) =
        S_tilde.sum (fun m => (ψ_plus m) ^ 2) + S_tilde.sum (fun m => (ψ_minus m) ^ 2)) ∧
    (∀ (n z : ℕ) (ψ : ℕ → ℝ),
      let S_tilde := umouSymBilateralUniverse n z
      let ψ_plus := umouReflEvenPart n ψ
      let ψ_minus := umouReflOddPart n ψ
      let E_tot := S_tilde.sum (fun m => (ψ m) ^ 2)
      let E_plus := S_tilde.sum (fun m => (ψ_plus m) ^ 2) / E_tot
      S_tilde.sum (fun m => (- ψ m) * ψ (2 * n - m)) =
        S_tilde.sum (fun m => (ψ_minus m) ^ 2) - S_tilde.sum (fun m => (ψ_plus m) ^ 2) ∧
      (E_tot ≠ 0 →
        S_tilde.sum (fun m => (- ψ m) * ψ (2 * n - m)) / E_tot = 1 - 2 * E_plus)) ∧
    ((∀ p_bar : ℝ, (27 / 100 : ℝ) ≤ p_bar → p_bar < 1 →
        (1 - 2 * p_bar) / (2 * (1 - p_bar)) ≤ (23 / 73 : ℝ) ∧
        (23 / 73 : ℝ) < (3151 / 10000 : ℝ) ∧
        1 - 2 * (23 / 73 : ℝ) = (27 / 73 : ℝ) ∧
        (27 / 73 : ℝ) < (3699 / 10000 : ℝ)) ∧
     (∀ n z : ℕ,
        let S_tilde := umouSymBilateralUniverse n z
        let p_bar := umouSymPrimeDensity n z
        let ψ_prime := umouMeanZeroPrimeVec n z
        let E_tot := S_tilde.sum (fun m => (ψ_prime m) ^ 2)
        let E_plus := S_tilde.sum (fun m => (umouReflEvenPart n ψ_prime m) ^ 2) / E_tot
        S_tilde.sum ψ_prime = 0 ∧
        (2 ≤ n → z < n → 0 < p_bar → p_bar < 1 →
          (1 - 2 * p_bar) / (2 * (1 - p_bar)) < E_plus →
          (∃ m ∈ S_tilde, Nat.Prime m ∧ Nat.Prime (2 * n - m)) ∧ UmouStrongGoldbachAt n))) := by
  have h_ortho_pyth :
      ∀ (n z : ℕ) (ψ : ℕ → ℝ),
        (umouSymBilateralUniverse n z).sum (fun m => umouReflEvenPart n ψ m * umouReflOddPart n ψ m) = 0 ∧
        (umouSymBilateralUniverse n z).sum (fun m => (ψ m) ^ 2) =
          (umouSymBilateralUniverse n z).sum (fun m => (umouReflEvenPart n ψ m) ^ 2) +
          (umouSymBilateralUniverse n z).sum (fun m => (umouReflOddPart n ψ m) ^ 2) := by
    intro n z ψ
    have h_refl_sq :
        (umouSymBilateralUniverse n z).sum (fun m => (ψ (2 * n - m)) ^ 2) =
          (umouSymBilateralUniverse n z).sum (fun m => (ψ m) ^ 2) :=
      umou_sym_bilateral_universe_sum_refl n z (fun k => (ψ k) ^ 2)
    constructor
    · have h_pt : ∀ m : ℕ,
          umouReflEvenPart n ψ m * umouReflOddPart n ψ m =
            (1 / 4 : ℝ) * (ψ m) ^ 2 - (1 / 4 : ℝ) * (ψ (2 * n - m)) ^ 2 := by
        intro m
        unfold umouReflEvenPart umouReflOddPart
        ring
      simp_rw [h_pt]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h_refl_sq]
      ring
    · have h_pt2 : ∀ m : ℕ,
          (umouReflEvenPart n ψ m) ^ 2 + (umouReflOddPart n ψ m) ^ 2 =
            (1 / 2 : ℝ) * (ψ m) ^ 2 + (1 / 2 : ℝ) * (ψ (2 * n - m)) ^ 2 := by
        intro m
        unfold umouReflEvenPart umouReflOddPart
        ring
      rw [← Finset.sum_add_distrib]
      simp_rw [h_pt2]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h_refl_sq]
      ring
  have h_cos :
      ∀ (n z : ℕ) (ψ : ℕ → ℝ),
        let S_tilde := umouSymBilateralUniverse n z
        let ψ_plus := umouReflEvenPart n ψ
        let ψ_minus := umouReflOddPart n ψ
        let E_tot := S_tilde.sum (fun m => (ψ m) ^ 2)
        let E_plus := S_tilde.sum (fun m => (ψ_plus m) ^ 2) / E_tot
        S_tilde.sum (fun m => (- ψ m) * ψ (2 * n - m)) =
          S_tilde.sum (fun m => (ψ_minus m) ^ 2) - S_tilde.sum (fun m => (ψ_plus m) ^ 2) ∧
        (E_tot ≠ 0 →
          S_tilde.sum (fun m => (- ψ m) * ψ (2 * n - m)) / E_tot = 1 - 2 * E_plus) := by
    intro n z ψ
    dsimp only
    have h_pyth := (h_ortho_pyth n z ψ).2
    have h_diff :
        (umouSymBilateralUniverse n z).sum (fun m => (- ψ m) * ψ (2 * n - m)) =
          (umouSymBilateralUniverse n z).sum (fun m => (umouReflOddPart n ψ m) ^ 2) -
            (umouSymBilateralUniverse n z).sum (fun m => (umouReflEvenPart n ψ m) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m _
      unfold umouReflOddPart umouReflEvenPart
      ring
    refine ⟨h_diff, ?_⟩
    intro hE_ne
    rw [h_diff]
    have h_num :
        (umouSymBilateralUniverse n z).sum (fun m => (umouReflOddPart n ψ m) ^ 2) -
          (umouSymBilateralUniverse n z).sum (fun m => (umouReflEvenPart n ψ m) ^ 2) =
        (umouSymBilateralUniverse n z).sum (fun m => (ψ m) ^ 2) -
          2 * (umouSymBilateralUniverse n z).sum (fun m => (umouReflEvenPart n ψ m) ^ 2) := by
      linarith
    rw [h_num]
    field_simp [hE_ne]
  have h_thresh :
      ∀ p_bar : ℝ, (27 / 100 : ℝ) ≤ p_bar → p_bar < 1 →
        (1 - 2 * p_bar) / (2 * (1 - p_bar)) ≤ (23 / 73 : ℝ) ∧
        (23 / 73 : ℝ) < (3151 / 10000 : ℝ) ∧
        1 - 2 * (23 / 73 : ℝ) = (27 / 73 : ℝ) ∧
        (27 / 73 : ℝ) < (3699 / 10000 : ℝ) := by
    intro p_bar hp_lo hp_hi
    have h_den_pos : (0 : ℝ) < 2 * (1 - p_bar) := by linarith
    refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
    rw [div_le_div_iff₀ h_den_pos (by norm_num : (0 : ℝ) < 73)]
    linarith
  have h_prime_crit :
      ∀ n z : ℕ,
        let S_tilde := umouSymBilateralUniverse n z
        let p_bar := umouSymPrimeDensity n z
        let ψ_prime := umouMeanZeroPrimeVec n z
        let E_tot := S_tilde.sum (fun m => (ψ_prime m) ^ 2)
        let E_plus := S_tilde.sum (fun m => (umouReflEvenPart n ψ_prime m) ^ 2) / E_tot
        S_tilde.sum ψ_prime = 0 ∧
        (2 ≤ n → z < n → 0 < p_bar → p_bar < 1 →
          (1 - 2 * p_bar) / (2 * (1 - p_bar)) < E_plus →
          (∃ m ∈ S_tilde, Nat.Prime m ∧ Nat.Prime (2 * n - m)) ∧ UmouStrongGoldbachAt n) := by
    intro n z
    dsimp only
    let indP : ℕ → ℝ := fun m => if Nat.Prime m then (1 : ℝ) else 0
    have h_sum_indP :
        (umouSymBilateralUniverse n z).sum indP =
          (((umouSymBilateralUniverse n z).filter Nat.Prime).card : ℝ) := by
      dsimp [indP]
      rw [Finset.sum_boole]
    have h_mean_zero : (umouSymBilateralUniverse n z).sum (umouMeanZeroPrimeVec n z) = 0 := by
      by_cases hS0 : (umouSymBilateralUniverse n z).card = 0
      · have h_empty : umouSymBilateralUniverse n z = ∅ := Finset.card_eq_zero.mp hS0
        rw [h_empty, Finset.sum_empty]
      · have hS_ne : ((umouSymBilateralUniverse n z).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS0
        have h_unfold :
            (umouSymBilateralUniverse n z).sum (umouMeanZeroPrimeVec n z) =
              (umouSymBilateralUniverse n z).sum indP -
                (umouSymBilateralUniverse n z).sum (fun _ => umouSymPrimeDensity n z) := by
          rw [← Finset.sum_sub_distrib]
          rfl
        rw [h_unfold, h_sum_indP, Finset.sum_const, nsmul_eq_mul]
        unfold umouSymPrimeDensity
        rw [mul_div_cancel₀ _ hS_ne, sub_self]
    refine ⟨h_mean_zero, ?_⟩
    intro _hn2 _hz_lt hp_pos hp_lt1 hE_gt
    have hS_pos : (0 : ℝ) < ((umouSymBilateralUniverse n z).card : ℝ) := by
      by_contra h_le
      have hS0 : (umouSymBilateralUniverse n z).card = 0 := by
        have h_nat : (umouSymBilateralUniverse n z).card ≤ 0 := by exact_mod_cast (not_lt.mp h_le)
        omega
      have hp0 : umouSymPrimeDensity n z = 0 := by
        unfold umouSymPrimeDensity
        rw [hS0, Nat.cast_zero, div_zero]
      linarith
    have hS_ne : ((umouSymBilateralUniverse n z).card : ℝ) ≠ 0 := ne_of_gt hS_pos
    have h_sum_pbar :
        (umouSymBilateralUniverse n z).sum indP =
          umouSymPrimeDensity n z * ((umouSymBilateralUniverse n z).card : ℝ) := by
      rw [h_sum_indP]
      unfold umouSymPrimeDensity
      rw [div_mul_cancel₀ _ hS_ne]
    have h_sum_refl_indP :
        (umouSymBilateralUniverse n z).sum (fun m => indP (2 * n - m)) =
          umouSymPrimeDensity n z * ((umouSymBilateralUniverse n z).card : ℝ) := by
      rw [umou_sym_bilateral_universe_sum_refl n z indP, h_sum_pbar]
    have h_ind_sq : ∀ m : ℕ, (indP m) ^ 2 = indP m := by
      intro m
      dsimp [indP]
      by_cases hpm : Nat.Prime m
      · simp only [hpm, ↓reduceIte]; norm_num
      · simp only [hpm, ↓reduceIte]; norm_num
    have h_Etot_eq :
        (umouSymBilateralUniverse n z).sum (fun m => (umouMeanZeroPrimeVec n z m) ^ 2) =
          ((umouSymBilateralUniverse n z).card : ℝ) *
            umouSymPrimeDensity n z * (1 - umouSymPrimeDensity n z) := by
      have h_pt : ∀ m : ℕ,
          (umouMeanZeroPrimeVec n z m) ^ 2 =
            indP m - 2 * umouSymPrimeDensity n z * indP m + (umouSymPrimeDensity n z) ^ 2 := by
        intro m
        have hsq := h_ind_sq m
        unfold umouMeanZeroPrimeVec
        change (indP m - umouSymPrimeDensity n z) ^ 2 = _
        nlinarith
      simp_rw [h_pt]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, h_sum_pbar]
      ring
    have h_Etot_pos :
        0 < (umouSymBilateralUniverse n z).sum (fun m => (umouMeanZeroPrimeVec n z m) ^ 2) := by
      rw [h_Etot_eq]
      have h1 : 0 < 1 - umouSymPrimeDensity n z := by linarith
      exact mul_pos (mul_pos hS_pos hp_pos) h1
    have h_ex :
        ∃ m ∈ umouSymBilateralUniverse n z, Nat.Prime m ∧ Nat.Prime (2 * n - m) := by
      by_contra h_no
      have h_no' : ∀ m ∈ umouSymBilateralUniverse n z, Nat.Prime m → ¬ Nat.Prime (2 * n - m) :=
        fun m hm hpm h2 => h_no ⟨m, hm, hpm, h2⟩
      have h_prod_zero : ∀ m ∈ umouSymBilateralUniverse n z, indP m * indP (2 * n - m) = 0 := by
        intro m hm
        dsimp [indP]
        by_cases hpm : Nat.Prime m
        · have hnot : ¬ Nat.Prime (2 * n - m) := h_no' m hm hpm
          simp only [hpm, hnot, ↓reduceIte, mul_zero]
        · simp only [hpm, ↓reduceIte, zero_mul]
      have h_corr_eq :
          (umouSymBilateralUniverse n z).sum
            (fun m => (- umouMeanZeroPrimeVec n z m) * umouMeanZeroPrimeVec n z (2 * n - m)) =
            ((umouSymBilateralUniverse n z).card : ℝ) * (umouSymPrimeDensity n z) ^ 2 := by
        have h_pt_c : ∀ m ∈ umouSymBilateralUniverse n z,
            (- umouMeanZeroPrimeVec n z m) * umouMeanZeroPrimeVec n z (2 * n - m) =
              umouSymPrimeDensity n z * indP m +
                umouSymPrimeDensity n z * indP (2 * n - m) -
                (umouSymPrimeDensity n z) ^ 2 := by
          intro m hm
          have hz0 := h_prod_zero m hm
          unfold umouMeanZeroPrimeVec
          change (- (indP m - umouSymPrimeDensity n z)) *
            (indP (2 * n - m) - umouSymPrimeDensity n z) = _
          nlinarith
        rw [Finset.sum_congr rfl h_pt_c, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
            h_sum_pbar, h_sum_refl_indP]
        ring
      have h_cos_id := (h_cos n z (umouMeanZeroPrimeVec n z)).2 (ne_of_gt h_Etot_pos)
      rw [h_corr_eq] at h_cos_id
      have hp_ne : umouSymPrimeDensity n z ≠ 0 := ne_of_gt hp_pos
      have h1p_ne : 1 - umouSymPrimeDensity n z ≠ 0 := by linarith
      have h_lhs_simp :
          ((umouSymBilateralUniverse n z).card : ℝ) * (umouSymPrimeDensity n z) ^ 2 /
            (umouSymBilateralUniverse n z).sum (fun m => (umouMeanZeroPrimeVec n z m) ^ 2) =
          umouSymPrimeDensity n z / (1 - umouSymPrimeDensity n z) := by
        rw [h_Etot_eq]
        field_simp [hS_ne, hp_ne, h1p_ne]
      rw [h_lhs_simp] at h_cos_id
      set E_plus :=
        (umouSymBilateralUniverse n z).sum
          (fun m => (umouReflEvenPart n (umouMeanZeroPrimeVec n z) m) ^ 2) /
          (umouSymBilateralUniverse n z).sum (fun m => (umouMeanZeroPrimeVec n z m) ^ 2)
      have h_eq_thresh :
          E_plus = (1 - 2 * umouSymPrimeDensity n z) / (2 * (1 - umouSymPrimeDensity n z)) := by
        have h1 : 2 * E_plus = 1 - umouSymPrimeDensity n z / (1 - umouSymPrimeDensity n z) := by
          linarith
        have h2 :
            1 - umouSymPrimeDensity n z / (1 - umouSymPrimeDensity n z) =
              (1 - 2 * umouSymPrimeDensity n z) / (1 - umouSymPrimeDensity n z) := by
          field_simp [h1p_ne]
          ring
        rw [h2] at h1
        have h3 :
            E_plus = ((1 - 2 * umouSymPrimeDensity n z) / (1 - umouSymPrimeDensity n z)) / 2 := by
          linarith
        rw [h3]
        field_simp [h1p_ne]
      linarith
    refine ⟨h_ex, ?_⟩
    rcases h_ex with ⟨m, hm_S, hm_pr, h2nm_pr⟩
    have hm_ioo := (Finset.mem_erase.mp (Finset.mem_filter.mp hm_S).1).2
    have hm_hi := (Finset.mem_Ioo.mp hm_ioo).2
    exact ⟨m, 2 * n - m, hm_pr, h2nm_pr, by omega⟩
  exact ⟨umou_sym_bilateral_universe_refl_iff, h_ortho_pyth, h_cos, h_thresh, h_prime_crit⟩

/-! ## Section 2: Continuum Parity Plateau Rigidity `α ∈ [1 / 3, 1 / 2)` at `θ = 1` (`BM67.2`) -/

/-- General Chen-switched normalized bilateral upper-bound family
    `U_B(α, θ, I_high) = 2 * (ln(1 / α - 1) + I_high) / θ`, where `I_high ≥ 0` collects higher-multiplicity
    Buchstab contributions (`I_high = 0` on the pure prime+semiprime plateau `α ∈ [1 / 3, 1 / 2)`). -/
noncomputable def umouChenSwitchedUpperUB (alpha theta I_high : ℝ) : ℝ :=
  2 * (Real.log (1 / alpha - 1) + I_high) / theta

/-- Theorem BM67.2 (`umou_continuum_parity_plateau_rigidity`):
    **Continuum Parity Plateau Rigidity `α ∈ [1 / 3, 1 / 2)` at `θ = 1` & Universal Sub-EH Hilbert Ratio Barrier**:
    (a) Cube-root specialization matches Module 65:
        `∀ theta, umouChenSwitchedUpperUB (1 / 3) theta 0 = umouBilateralUpperUB theta`;
    (b) Continuum parity plateau: for every `alpha ∈ Set.Ico (1 / 3 : ℝ) (1 / 2 : ℝ)` at `θ = 1, I_high = 0`,
        `0 < umouGeneralLowerLA alpha 1`, `umouChenSwitchedUpperUB alpha 1 0 = umouGeneralLowerLA alpha 1`,
        and `Real.sqrt (umouChenSwitchedUpperUB alpha 1 0 / umouGeneralLowerLA alpha 1) = 1`;
    (c) Sub-EH Hilbert barrier: for every `alpha ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ)`, `theta ∈ Set.Ioc (2 * alpha) 1`,
        and `0 ≤ I_high`, we have `0 < umouGeneralLowerLA alpha theta`,
        `1 ≤ Real.sqrt (umouChenSwitchedUpperUB alpha theta I_high / umouGeneralLowerLA alpha theta)`,
        and strict inequality `1 < Real.sqrt (...)` whenever `theta < 1 ∨ 0 < I_high`. -/
theorem umou_continuum_parity_plateau_rigidity :
    (∀ theta : ℝ, umouChenSwitchedUpperUB (1 / 3) theta 0 = umouBilateralUpperUB theta) ∧
    (∀ alpha ∈ Set.Ico (1 / 3 : ℝ) (1 / 2 : ℝ),
      0 < umouGeneralLowerLA alpha 1 ∧
      umouChenSwitchedUpperUB alpha 1 0 = umouGeneralLowerLA alpha 1 ∧
      Real.sqrt (umouChenSwitchedUpperUB alpha 1 0 / umouGeneralLowerLA alpha 1) = 1) ∧
    (∀ alpha ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ),
      ∀ theta ∈ Set.Ioc (2 * alpha) 1,
      ∀ I_high : ℝ, 0 ≤ I_high →
        0 < umouGeneralLowerLA alpha theta ∧
        1 ≤ Real.sqrt (umouChenSwitchedUpperUB alpha theta I_high / umouGeneralLowerLA alpha theta) ∧
        ((theta < 1 ∨ 0 < I_high) →
          1 < Real.sqrt (umouChenSwitchedUpperUB alpha theta I_high / umouGeneralLowerLA alpha theta))) := by
  have ha : ∀ theta : ℝ, umouChenSwitchedUpperUB (1 / 3) theta 0 = umouBilateralUpperUB theta := by
    intro theta
    unfold umouChenSwitchedUpperUB umouBilateralUpperUB
    have h2 : (1 : ℝ) / (1 / 3 : ℝ) - 1 = 2 := by norm_num
    rw [h2, add_zero]
  have hc :
      ∀ alpha ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ),
        ∀ theta ∈ Set.Ioc (2 * alpha) 1,
        ∀ I_high : ℝ, 0 ≤ I_high →
          0 < umouGeneralLowerLA alpha theta ∧
          1 ≤ Real.sqrt (umouChenSwitchedUpperUB alpha theta I_high / umouGeneralLowerLA alpha theta) ∧
          ((theta < 1 ∨ 0 < I_high) →
            1 < Real.sqrt (umouChenSwitchedUpperUB alpha theta I_high / umouGeneralLowerLA alpha theta)) := by
    intro alpha h_alpha theta h_theta I_high hI
    rcases h_alpha with ⟨ha_pos, _ha_lt⟩
    rcases h_theta with ⟨hth_gt, hth_le⟩
    have hth_pos : 0 < theta := by linarith
    have h_div_gt2 : 2 < theta / alpha := (lt_div_iff₀ ha_pos).mpr (by linarith)
    have h_not_le2 : ¬ (theta / alpha ≤ 2) := not_le.mpr h_div_gt2
    have h_LA_eq : umouGeneralLowerLA alpha theta = 2 * Real.log (theta / alpha - 1) / theta := by
      unfold umouGeneralLowerLA
      simp only [h_not_le2, ↓reduceIte]
    have h_arg_gt1 : 1 < theta / alpha - 1 := by linarith
    have h_log_pos : 0 < Real.log (theta / alpha - 1) := Real.log_pos h_arg_gt1
    have h_LA_pos : 0 < umouGeneralLowerLA alpha theta := by
      rw [h_LA_eq]
      positivity
    have h_arg_le : theta / alpha - 1 ≤ 1 / alpha - 1 := by
      have hd : theta / alpha ≤ 1 / alpha := div_le_div_of_nonneg_right hth_le (le_of_lt ha_pos)
      linarith
    have h_log_le : Real.log (theta / alpha - 1) ≤ Real.log (1 / alpha - 1) :=
      Real.log_le_log (by linarith) h_arg_le
    have h_UB_ge_LA : umouGeneralLowerLA alpha theta ≤ umouChenSwitchedUpperUB alpha theta I_high := by
      rw [h_LA_eq]
      unfold umouChenSwitchedUpperUB
      apply div_le_div_of_nonneg_right _ (le_of_lt hth_pos)
      linarith
    have h_ratio_ge1 : 1 ≤ umouChenSwitchedUpperUB alpha theta I_high / umouGeneralLowerLA alpha theta :=
      (one_le_div h_LA_pos).mpr h_UB_ge_LA
    have h_sqrt_ge1 :
        1 ≤ Real.sqrt (umouChenSwitchedUpperUB alpha theta I_high / umouGeneralLowerLA alpha theta) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt h_ratio_ge1
    refine ⟨h_LA_pos, h_sqrt_ge1, ?_⟩
    intro h_strict_cond
    have h_UB_gt_LA : umouGeneralLowerLA alpha theta < umouChenSwitchedUpperUB alpha theta I_high := by
      rw [h_LA_eq]
      unfold umouChenSwitchedUpperUB
      apply div_lt_div_of_pos_right _ hth_pos
      rcases h_strict_cond with hth_lt1 | hI_pos
      · have hd_lt : theta / alpha - 1 < 1 / alpha - 1 := by
          have hd : theta / alpha < 1 / alpha := div_lt_div_of_pos_right hth_lt1 ha_pos
          linarith
        have hlog_lt : Real.log (theta / alpha - 1) < Real.log (1 / alpha - 1) :=
          Real.log_lt_log (by linarith) hd_lt
        linarith
      · linarith
    have h_ratio_gt1 : 1 < umouChenSwitchedUpperUB alpha theta I_high / umouGeneralLowerLA alpha theta :=
      (one_lt_div h_LA_pos).mpr h_UB_gt_LA
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (umouChenSwitchedUpperUB alpha theta I_high / umouGeneralLowerLA alpha theta) :=
        Real.sqrt_lt_sqrt (by norm_num) h_ratio_gt1
  have hb :
      ∀ alpha ∈ Set.Ico (1 / 3 : ℝ) (1 / 2 : ℝ),
        0 < umouGeneralLowerLA alpha 1 ∧
        umouChenSwitchedUpperUB alpha 1 0 = umouGeneralLowerLA alpha 1 ∧
        Real.sqrt (umouChenSwitchedUpperUB alpha 1 0 / umouGeneralLowerLA alpha 1) = 1 := by
    intro alpha h_ico
    rcases h_ico with ⟨ha_ge, ha_lt⟩
    have ha_pos : 0 < alpha := by linarith
    have h_LA_pos := (hc alpha ⟨ha_pos, ha_lt⟩ 1 ⟨by linarith, le_refl 1⟩ 0 (le_refl 0)).1
    have h_not_le2 : ¬ ((1 : ℝ) / alpha ≤ 2) := by
      have hgt : 2 < (1 : ℝ) / alpha := (lt_div_iff₀ ha_pos).mpr (by linarith)
      linarith
    have h_eq : umouChenSwitchedUpperUB alpha 1 0 = umouGeneralLowerLA alpha 1 := by
      unfold umouChenSwitchedUpperUB umouGeneralLowerLA
      simp only [h_not_le2, ↓reduceIte]
      ring
    refine ⟨h_LA_pos, h_eq, ?_⟩
    rw [h_eq, div_self (ne_of_gt h_LA_pos), Real.sqrt_one]
  exact ⟨ha, hb, hc⟩

/-! ## Section 3: Hybrid Major-Arc Composite Erasure (`θ = 1 / 2, α = 1 / 8` & `θ = 153 / 256, α* = 153 / 832`) (`BM67.3`) -/

/-- Reusable 1-step binary squaring floor helper: if `0 ≤ b ≤ a` and `c ≤ b^2`, then `c ≤ a^2`. -/
private theorem umou_sq_floor_step {q b c : ℝ} (hb : 0 ≤ b) (h1 : b ≤ q) (h2 : c ≤ b ^ 2) :
    c ≤ q ^ 2 :=
  le_trans h2 (pow_le_pow_left₀ hb h1 2)

/-- Theorem BM67.3 (`umou_hybrid_major_arc_erasure_bounds`):
    **Hybrid Major-Arc Composite Erasure Bounds under Pure Bombieri–Vinogradov `θ = 1 / 2` & Lichtman `θ = 153 / 256`**:
    (a) Pure Bombieri–Vinogradov (`θ = 1 / 2, α = 1 / 8`):
        - `umouGeneralLowerLA (1 / 8) (1 / 2) = 4 * Real.log 3`;
        - Zero-float binary squaring lower bound `(43943 / 10000 : ℝ) < umouGeneralLowerLA (1 / 8) (1 / 2)`
          (hence `(4392 / 1000 : ℝ) < umouGeneralLowerLA (1 / 8) (1 / 2)`);
        - For every composite major-arc collision mass `M_comp ≤ 34915 / 10000`,
          `umouGeneralLowerLA (1 / 8) (1 / 2) - M_comp > (9028 / 10000 : ℝ)` (`> 9 / 10 > 0`) and
          `(34915 / 10000 : ℝ) / umouGeneralLowerLA (1 / 8) (1 / 2) < (7946 / 10000 : ℝ)`;
    (b) Unconditional Lichtman (`θ = 153 / 256, α* = 153 / 832`):
        - `umouGeneralLowerLA (153 / 832) (153 / 256) = (1024 / 153 : ℝ) * Real.log (3 / 2)`;
        - Zero-float binary squaring lower bound `(2713 / 1000 : ℝ) < umouGeneralLowerLA (153 / 832) (153 / 256)`;
        - For every composite major-arc collision mass `M_comp ≤ 20532 / 10000`,
          `umouGeneralLowerLA (153 / 832) (153 / 256) - M_comp > (66 / 100 : ℝ)` and
          `(20532 / 10000 : ℝ) / umouGeneralLowerLA (153 / 832) (153 / 256) < (7568 / 10000 : ℝ)`. -/
theorem umou_hybrid_major_arc_erasure_bounds :
    (umouGeneralLowerLA (1 / 8) (1 / 2) = 4 * Real.log 3 ∧
     (43943 / 10000 : ℝ) < umouGeneralLowerLA (1 / 8) (1 / 2) ∧
     (4392 / 1000 : ℝ) < umouGeneralLowerLA (1 / 8) (1 / 2) ∧
     (∀ M_comp : ℝ, M_comp ≤ (34915 / 10000 : ℝ) →
        (9028 / 10000 : ℝ) < umouGeneralLowerLA (1 / 8) (1 / 2) - M_comp ∧
        (9 / 10 : ℝ) < umouGeneralLowerLA (1 / 8) (1 / 2) - M_comp) ∧
     (34915 / 10000 : ℝ) / umouGeneralLowerLA (1 / 8) (1 / 2) < (7946 / 10000 : ℝ)) ∧
    (umouGeneralLowerLA (153 / 832) (153 / 256) = (1024 / 153 : ℝ) * Real.log (3 / 2) ∧
     (2713 / 1000 : ℝ) < umouGeneralLowerLA (153 / 832) (153 / 256) ∧
     (∀ M_comp : ℝ, M_comp ≤ (20532 / 10000 : ℝ) →
        (66 / 100 : ℝ) < umouGeneralLowerLA (153 / 832) (153 / 256) - M_comp) ∧
     (20532 / 10000 : ℝ) / umouGeneralLowerLA (153 / 832) (153 / 256) < (7568 / 10000 : ℝ)) := by
  -- Part (a): θ = 1 / 2, α = 1 / 8
  have ha_eq : umouGeneralLowerLA (1 / 8) (1 / 2) = 4 * Real.log 3 := by
    unfold umouGeneralLowerLA
    have h_not : ¬ ((1 / 2 : ℝ) / (1 / 8 : ℝ) ≤ 2) := by norm_num
    simp only [h_not, ↓reduceIte]
    have h_arg : (1 / 2 : ℝ) / (1 / 8 : ℝ) - 1 = (3 : ℝ) := by norm_num
    rw [h_arg]
    ring
  have ha_gt : (43943 / 10000 : ℝ) < umouGeneralLowerLA (1 / 8) (1 / 2) := by
    rw [ha_eq]
    set q0 : ℝ := 1310676057 / 1310720000
    have h_exp1 : q0 ≤ Real.exp (- (43943 / 1310720000 : ℝ)) := by
      have h0 := Real.add_one_le_exp (- (43943 / 1310720000 : ℝ))
      dsimp [q0]
      linarith
    have h_pow : q0 ^ 32768 ≤ (Real.exp (- (43943 / 1310720000 : ℝ))) ^ 32768 :=
      pow_le_pow_left₀ (by dsimp [q0]; norm_num) h_exp1 32768
    rw [← Real.exp_nat_mul] at h_pow
    have h_mul : ((32768 : ℕ) : ℝ) * (- (43943 / 1310720000 : ℝ)) = - (43943 / 40000 : ℝ) := by
      norm_num
    rw [h_mul] at h_pow
    have hs1 : (9999329494 / 10000000000 : ℝ) ≤ q0 ^ 2 := by dsimp [q0]; norm_num
    have hs2 : (9998659032 / 10000000000 : ℝ) ≤ q0 ^ 4 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs1 (by norm_num)
    have hs3 : (9997318243 / 10000000000 : ℝ) ≤ q0 ^ 8 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs2 (by norm_num)
    have hs4 : (9994637205 / 10000000000 : ℝ) ≤ q0 ^ 16 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs3 (by norm_num)
    have hs5 : (9989277285 / 10000000000 : ℝ) ≤ q0 ^ 32 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs4 (by norm_num)
    have hs6 : (9978566067 / 10000000000 : ℝ) ≤ q0 ^ 64 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs5 (by norm_num)
    have hs7 : (9957178075 / 10000000000 : ℝ) ≤ q0 ^ 128 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs6 (by norm_num)
    have hs8 : (9914539521 / 10000000000 : ℝ) ≤ q0 ^ 256 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs7 (by norm_num)
    have hs9 : (9829809391 / 10000000000 : ℝ) ≤ q0 ^ 512 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs8 (by norm_num)
    have hs10 : (9662515266 / 10000000000 : ℝ) ≤ q0 ^ 1024 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs9 (by norm_num)
    have hs11 : (9336420126 / 10000000000 : ℝ) ≤ q0 ^ 2048 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs10 (by norm_num)
    have hs12 : (8716874076 / 10000000000 : ℝ) ≤ q0 ^ 4096 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs11 (by norm_num)
    have hs13 : (7598389365 / 10000000000 : ℝ) ≤ q0 ^ 8192 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs12 (by norm_num)
    have hs14 : (5773552094 / 10000000000 : ℝ) ≤ q0 ^ 16384 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs13 (by norm_num)
    have hs15 : (3333390378 / 10000000000 : ℝ) ≤ q0 ^ 32768 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs14 (by norm_num)
    have h_lt_exp : (1 / 3 : ℝ) < Real.exp (- (43943 / 40000 : ℝ)) :=
      lt_of_lt_of_le (by norm_num : (1 / 3 : ℝ) < 3333390378 / 10000000000) (le_trans hs15 h_pow)
    have h_log := Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 3) h_lt_exp
    rw [Real.log_exp] at h_log
    have h_inv : (1 / 3 : ℝ) = (3 : ℝ)⁻¹ := by norm_num
    rw [h_inv, Real.log_inv] at h_log
    linarith
  have ha_ratio : (34915 / 10000 : ℝ) / umouGeneralLowerLA (1 / 8) (1 / 2) < (7946 / 10000 : ℝ) := by
    have h_pos : (0 : ℝ) < umouGeneralLowerLA (1 / 8) (1 / 2) := by linarith
    rw [div_lt_iff₀ h_pos]
    linarith
  -- Part (b): θ = 153 / 256, α* = 153 / 832
  have hb_eq : umouGeneralLowerLA (153 / 832) (153 / 256) = (1024 / 153 : ℝ) * Real.log (3 / 2) := by
    unfold umouGeneralLowerLA
    have h_not : ¬ ((153 / 256 : ℝ) / (153 / 832 : ℝ) ≤ 2) := by norm_num
    simp only [h_not, ↓reduceIte]
    have h_arg : (153 / 256 : ℝ) / (153 / 832 : ℝ) - 1 = (3 / 2 : ℝ) ^ 2 := by norm_num
    rw [h_arg, Real.log_pow]
    push_cast
    ring
  have h_ln32_gt : (2027 / 5000 : ℝ) < Real.log (3 / 2) := by
    set q0 : ℝ := 20477973 / 20480000
    have h_exp1 : q0 ≤ Real.exp (- (2027 / 20480000 : ℝ)) := by
      have h0 := Real.add_one_le_exp (- (2027 / 20480000 : ℝ))
      dsimp [q0]
      linarith
    have h_pow : q0 ^ 4096 ≤ (Real.exp (- (2027 / 20480000 : ℝ))) ^ 4096 :=
      pow_le_pow_left₀ (by dsimp [q0]; norm_num) h_exp1 4096
    rw [← Real.exp_nat_mul] at h_pow
    have h_mul : ((4096 : ℕ) : ℝ) * (- (2027 / 20480000 : ℝ)) = - (2027 / 5000 : ℝ) := by
      norm_num
    rw [h_mul] at h_pow
    have hs1 : (9998020605 / 10000000000 : ℝ) ≤ q0 ^ 2 := by dsimp [q0]; norm_num
    have hs2 : (9996041601 / 10000000000 : ℝ) ≤ q0 ^ 4 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs1 (by norm_num)
    have hs3 : (9992084768 / 10000000000 : ℝ) ≤ q0 ^ 8 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs2 (by norm_num)
    have hs4 : (9984175801 / 10000000000 : ℝ) ≤ q0 ^ 16 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs3 (by norm_num)
    have hs5 : (9968376642 / 10000000000 : ℝ) ≤ q0 ^ 32 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs4 (by norm_num)
    have hs6 : (9936853287 / 10000000000 : ℝ) ≤ q0 ^ 64 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs5 (by norm_num)
    have hs7 : (9874105324 / 10000000000 : ℝ) ≤ q0 ^ 128 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs6 (by norm_num)
    have hs8 : (9749795594 / 10000000000 : ℝ) ≤ q0 ^ 256 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs7 (by norm_num)
    have hs9 : (9505851412 / 10000000000 : ℝ) ≤ q0 ^ 512 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs8 (by norm_num)
    have hs10 : (9036121106 / 10000000000 : ℝ) ≤ q0 ^ 1024 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs9 (by norm_num)
    have hs11 : (8165148464 / 10000000000 : ℝ) ≤ q0 ^ 2048 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs10 (by norm_num)
    have hs12 : (6666964943 / 10000000000 : ℝ) ≤ q0 ^ 4096 := by
      simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs11 (by norm_num)
    have h_lt_exp : (2 / 3 : ℝ) < Real.exp (- (2027 / 5000 : ℝ)) :=
      lt_of_lt_of_le (by norm_num : (2 / 3 : ℝ) < 6666964943 / 10000000000) (le_trans hs12 h_pow)
    have h_log := Real.log_lt_log (by norm_num : (0 : ℝ) < 2 / 3) h_lt_exp
    rw [Real.log_exp] at h_log
    have h_inv : (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ := by norm_num
    rw [h_inv, Real.log_inv] at h_log
    linarith
  have hb_sharp : (2075648 / 765000 : ℝ) < umouGeneralLowerLA (153 / 832) (153 / 256) := by
    rw [hb_eq]
    linarith
  have hb_ratio :
      (20532 / 10000 : ℝ) / umouGeneralLowerLA (153 / 832) (153 / 256) < (7568 / 10000 : ℝ) := by
    have h_pos : (0 : ℝ) < umouGeneralLowerLA (153 / 832) (153 / 256) := by linarith
    rw [div_lt_iff₀ h_pos]
    linarith
  refine ⟨⟨ha_eq, ha_gt, by linarith, ?_, ha_ratio⟩, ⟨hb_eq, by linarith, ?_, hb_ratio⟩⟩
  · intro M_comp hM
    exact ⟨by linarith, by linarith⟩
  · intro M_comp hM
    linarith

/-! ## Section 4: Zero-Float Buchstab `Ω = 3` Integral Excision & Unconditional Fourth-Root Hadamard–Chowla Activation (`BM67.4`) -/

/-- Instant zero-backtracking continuity proof for any degree-`≤ 9` real polynomial. -/
private theorem umou_continuous_poly9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℝ) :
    Continuous (fun x : ℝ =>
      c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 +
      c5 * x ^ 5 + c6 * x ^ 6 + c7 * x ^ 7 + c8 * x ^ 8 + c9 * x ^ 9) := by
  exact (((((((((continuous_const.add (continuous_const.mul continuous_id)).add
    (continuous_const.mul (continuous_pow 2))).add
    (continuous_const.mul (continuous_pow 3))).add
    (continuous_const.mul (continuous_pow 4))).add
    (continuous_const.mul (continuous_pow 5))).add
    (continuous_const.mul (continuous_pow 6))).add
    (continuous_const.mul (continuous_pow 7))).add
    (continuous_const.mul (continuous_pow 8))).add
    (continuous_const.mul (continuous_pow 9)))

/-- Exact FTC integration formula for any real polynomial of degree `≤ 9` on `a..b`. -/
private theorem umou_integral_poly9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 a b : ℝ) :
    (∫ x in a..b,
      (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 +
       c5 * x ^ 5 + c6 * x ^ 6 + c7 * x ^ 7 + c8 * x ^ 8 + c9 * x ^ 9)) =
    (c0 * b + c1 * b ^ 2 / 2 + c2 * b ^ 3 / 3 + c3 * b ^ 4 / 4 + c4 * b ^ 5 / 5 +
     c5 * b ^ 6 / 6 + c6 * b ^ 7 / 7 + c7 * b ^ 8 / 8 + c8 * b ^ 9 / 9 + c9 * b ^ 10 / 10) -
    (c0 * a + c1 * a ^ 2 / 2 + c2 * a ^ 3 / 3 + c3 * a ^ 4 / 4 + c4 * a ^ 5 / 5 +
     c5 * a ^ 6 / 6 + c6 * a ^ 7 / 7 + c7 * a ^ 8 / 8 + c8 * a ^ 9 / 9 + c9 * a ^ 10 / 10) := by
  let F : ℝ → ℝ := fun x =>
    c0 * x + c1 * x ^ 2 / 2 + c2 * x ^ 3 / 3 + c3 * x ^ 4 / 4 + c4 * x ^ 5 / 5 +
    c5 * x ^ 6 / 6 + c6 * x ^ 7 / 7 + c7 * x ^ 8 / 8 + c8 * x ^ 9 / 9 + c9 * x ^ 10 / 10
  let f' : ℝ → ℝ := fun x =>
    c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 +
    c5 * x ^ 5 + c6 * x ^ 6 + c7 * x ^ 7 + c8 * x ^ 8 + c9 * x ^ 9
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (f' x) x := by
    intro x _
    dsimp [F, f']
    have h1 : HasDerivAt (fun t : ℝ => c0 * t) (c0 * 1) x := (hasDerivAt_id x).const_mul c0
    have h2 : HasDerivAt (fun t : ℝ => c1 * t ^ 2 / 2) (c1 * (2 * x ^ 1) / 2) x :=
      (((hasDerivAt_pow 2 x).const_mul c1).div_const 2)
    have h3 : HasDerivAt (fun t : ℝ => c2 * t ^ 3 / 3) (c2 * (3 * x ^ 2) / 3) x :=
      (((hasDerivAt_pow 3 x).const_mul c2).div_const 3)
    have h4 : HasDerivAt (fun t : ℝ => c3 * t ^ 4 / 4) (c3 * (4 * x ^ 3) / 4) x :=
      (((hasDerivAt_pow 4 x).const_mul c3).div_const 4)
    have h5 : HasDerivAt (fun t : ℝ => c4 * t ^ 5 / 5) (c4 * (5 * x ^ 4) / 5) x :=
      (((hasDerivAt_pow 5 x).const_mul c4).div_const 5)
    have h6 : HasDerivAt (fun t : ℝ => c5 * t ^ 6 / 6) (c5 * (6 * x ^ 5) / 6) x :=
      (((hasDerivAt_pow 6 x).const_mul c5).div_const 6)
    have h7 : HasDerivAt (fun t : ℝ => c6 * t ^ 7 / 7) (c6 * (7 * x ^ 6) / 7) x :=
      (((hasDerivAt_pow 7 x).const_mul c6).div_const 7)
    have h8 : HasDerivAt (fun t : ℝ => c7 * t ^ 8 / 8) (c7 * (8 * x ^ 7) / 8) x :=
      (((hasDerivAt_pow 8 x).const_mul c7).div_const 8)
    have h9 : HasDerivAt (fun t : ℝ => c8 * t ^ 9 / 9) (c8 * (9 * x ^ 8) / 9) x :=
      (((hasDerivAt_pow 9 x).const_mul c8).div_const 9)
    have h10 : HasDerivAt (fun t : ℝ => c9 * t ^ 10 / 10) (c9 * (10 * x ^ 9) / 10) x :=
      (((hasDerivAt_pow 10 x).const_mul c9).div_const 10)
    convert (((((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10) using 1
    ring
  have hcont : Continuous f' := umou_continuous_poly9 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)

/-- Two-sided polynomial sandwich for `Real.log (1 + x)` on `x ≥ 0`, proved via FTC on `(1 + t)⁻¹`:
    `x - x^2 / 2 + x^3 / 3 - x^4 / 4 ≤ Real.log (1 + x) ≤ x - x^2 / 2 + x^3 / 3 - x^4 / 4 + x^5 / 5`. -/
private theorem umou_log_one_add_poly_sandwich {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 ≤ Real.log (1 + x) ∧
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 := by
  have hcont_inv : ContinuousOn (fun t : ℝ => (1 : ℝ) / (1 + t)) (Set.uIcc 0 x) := by
    rw [Set.uIcc_of_le hx]
    apply ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
    intro t ht h_eq
    change 1 + t = 0 at h_eq
    linarith [ht.1]
  have hint_inv : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (1 + t)) MeasureTheory.volume 0 x :=
    hcont_inv.intervalIntegrable
  have h_ftc : (∫ t in (0 : ℝ)..x, (1 : ℝ) / (1 + t)) = Real.log (1 + x) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 : ℝ) / (1 + t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have hpos : 1 + t ≠ 0 := by linarith [ht.1]
      exact ((hasDerivAt_id t).const_add 1).log hpos
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_inv
    simpa using hint
  let pLo : ℝ → ℝ := fun t => 1 + (-1) * t + 1 * t ^ 2 + (-1) * t ^ 3 + 0 * t ^ 4 +
    0 * t ^ 5 + 0 * t ^ 6 + 0 * t ^ 7 + 0 * t ^ 8 + 0 * t ^ 9
  let pHi : ℝ → ℝ := fun t => 1 + (-1) * t + 1 * t ^ 2 + (-1) * t ^ 3 + 1 * t ^ 4 +
    0 * t ^ 5 + 0 * t ^ 6 + 0 * t ^ 7 + 0 * t ^ 8 + 0 * t ^ 9
  have hint_lo : IntervalIntegrable pLo MeasureTheory.volume 0 x :=
    (umou_continuous_poly9 1 (-1) 1 (-1) 0 0 0 0 0 0).intervalIntegrable 0 x
  have hint_hi : IntervalIntegrable pHi MeasureTheory.volume 0 x :=
    (umou_continuous_poly9 1 (-1) 1 (-1) 1 0 0 0 0 0).intervalIntegrable 0 x
  have h_mono_lo : (∫ t in (0 : ℝ)..x, pLo t) ≤ ∫ t in (0 : ℝ)..x, (1 : ℝ) / (1 + t) := by
    apply intervalIntegral.integral_mono_on hx hint_lo hint_inv
    intro t ht
    have ht_pos : 0 < 1 + t := by linarith [ht.1]
    rw [le_div_iff₀ ht_pos]
    have h_alg : pLo t * (1 + t) = 1 - t ^ 4 := by dsimp [pLo]; ring
    have ht4 : 0 ≤ t ^ 4 := by positivity
    linarith
  have h_mono_hi : (∫ t in (0 : ℝ)..x, (1 : ℝ) / (1 + t)) ≤ ∫ t in (0 : ℝ)..x, pHi t := by
    apply intervalIntegral.integral_mono_on hx hint_inv hint_hi
    intro t ht
    have ht_pos : 0 < 1 + t := by linarith [ht.1]
    rw [div_le_iff₀ ht_pos]
    have h_alg : pHi t * (1 + t) = 1 + t ^ 5 := by dsimp [pHi]; ring
    have ht5 : 0 ≤ t ^ 5 := by
      have ht0 : 0 ≤ t := ht.1
      positivity
    linarith
  have h_eval_lo : (∫ t in (0 : ℝ)..x, pLo t) = x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 := by
    dsimp [pLo]
    rw [umou_integral_poly9]
    ring
  have h_eval_hi :
      (∫ t in (0 : ℝ)..x, pHi t) = x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 := by
    dsimp [pHi]
    rw [umou_integral_poly9]
    ring
  rw [h_ftc, h_eval_lo] at h_mono_lo
  rw [h_ftc, h_eval_hi] at h_mono_hi
  exact ⟨h_mono_lo, h_mono_hi⟩

/-- Interval integrability of `v ↦ Real.log (v - 1) / v` on `[a, b]` whenever `2 ≤ a ≤ b`. -/
private theorem umou_buchstab_integrable {a b : ℝ} (ha2 : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun v : ℝ => Real.log (v - 1) / v) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply ContinuousOn.div
  · apply ContinuousOn.log (continuousOn_id.sub continuousOn_const)
    intro v hv h_eq
    change v - 1 = 0 at h_eq
    linarith [hv.1]
  · exact continuousOn_id
  · intro v hv h_eq
    change v = 0 at h_eq
    linarith [hv.1]

/-- Zero-float upper bound `(∫ v in (2 : ℝ)..3, Real.log (v - 1) / v) < 1473 / 10000`. -/
private theorem umou_buchstab_omega3_integral_upper :
    (∫ v in (2 : ℝ)..3, Real.log (v - 1) / v) < (1473 / 10000 : ℝ) := by
  have h_log32_hi : Real.log (3 / 2 : ℝ) ≤ (1622031 / 4000000 : ℝ) := by
    have h_prod : (3 / 2 : ℝ) = (1 + 1 / 4 : ℝ) * (1 + 1 / 5 : ℝ) := by norm_num
    rw [h_prod, Real.log_mul (by norm_num) (by norm_num)]
    have h14 := (umou_log_one_add_poly_sandwich (by norm_num : (0 : ℝ) ≤ 1 / 4)).2
    have h15 := (umou_log_one_add_poly_sandwich (by norm_num : (0 : ℝ) ≤ 1 / 5)).2
    linarith
  have hint_1 := umou_buchstab_integrable (le_refl (2 : ℝ)) (by norm_num : (2 : ℝ) ≤ 5 / 2)
  have hint_2 := umou_buchstab_integrable (by norm_num : (2 : ℝ) ≤ 5 / 2) (by norm_num : (5 / 2 : ℝ) ≤ 3)
  have h_split := (intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2).symm
  have h_up_1 :
      (∫ v in (2 : ℝ)..(5 / 2), Real.log (v - 1) / v) ≤
        ∫ v in (2 : ℝ)..(5 / 2),
          ((-5248 / 135 : ℝ) + (85867 / 810 : ℝ) * v + (-5957767 / 43740 : ℝ) * v ^ 2 +
           (21114131 / 196830 : ℝ) * v ^ 3 + (-44613319 / 787320 : ℝ) * v ^ 4 +
           (1360549 / 65610 : ℝ) * v ^ 5 + (-515084 / 98415 : ℝ) * v ^ 6 +
           (85936 / 98415 : ℝ) * v ^ 7 + (-2848 / 32805 : ℝ) * v ^ 8 + (128 / 32805 : ℝ) * v ^ 9) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hint_1
      ((umou_continuous_poly9 _ _ _ _ _ _ _ _ _ _).intervalIntegrable 2 (5 / 2))
    intro v hv
    rcases hv with ⟨hv_lo, _hv_hi⟩
    have hv_pos : 0 < v := by linarith
    have hx_nn : 0 ≤ v - 2 := by linarith
    have h_log_le :
        Real.log (v - 1) ≤
          (v - 2) - (v - 2) ^ 2 / 2 + (v - 2) ^ 3 / 3 - (v - 2) ^ 4 / 4 + (v - 2) ^ 5 / 5 := by
      have heq : v - 1 = 1 + (v - 2) := by ring
      rw [heq]
      exact (umou_log_one_add_poly_sandwich hx_nn).2
    have h_log_nn : 0 ≤ Real.log (v - 1) := Real.log_nonneg (by linarith)
    let Q4_1 : ℝ :=
      (4 / 9 : ℝ) * (1 - (4 / 9 : ℝ) * (v - 9 / 4) + ((4 / 9 : ℝ) * (v - 9 / 4)) ^ 2 -
        ((4 / 9 : ℝ) * (v - 9 / 4)) ^ 3 + (9 / 8 : ℝ) * ((4 / 9 : ℝ) * (v - 9 / 4)) ^ 4)
    have h_inv_le : 1 / v ≤ Q4_1 := by
      rw [div_le_iff₀ hv_pos]
      have h_alg : Q4_1 * v - 1 = (v - 2) * (4 * v - 9) ^ 4 / 13122 := by dsimp [Q4_1]; ring
      have h_nn : 0 ≤ (v - 2) * (4 * v - 9) ^ 4 / 13122 := by positivity
      linarith
    have h_lhs : Real.log (v - 1) / v = Real.log (v - 1) * (1 / v) := div_eq_mul_one_div _ _
    have h_rhs :
        (-5248 / 135 : ℝ) + (85867 / 810 : ℝ) * v + (-5957767 / 43740 : ℝ) * v ^ 2 +
        (21114131 / 196830 : ℝ) * v ^ 3 + (-44613319 / 787320 : ℝ) * v ^ 4 +
        (1360549 / 65610 : ℝ) * v ^ 5 + (-515084 / 98415 : ℝ) * v ^ 6 +
        (85936 / 98415 : ℝ) * v ^ 7 + (-2848 / 32805 : ℝ) * v ^ 8 + (128 / 32805 : ℝ) * v ^ 9 =
          ((v - 2) - (v - 2) ^ 2 / 2 + (v - 2) ^ 3 / 3 - (v - 2) ^ 4 / 4 + (v - 2) ^ 5 / 5) * Q4_1 := by
      dsimp [Q4_1]
      ring
    rw [h_lhs, h_rhs]
    exact mul_le_mul h_log_le h_inv_le (by positivity) (le_trans h_log_nn h_log_le)
  have h_up_2 :
      (∫ v in (5 / 2 : ℝ)..3, Real.log (v - 1) / v) ≤
        ∫ v in (5 / 2 : ℝ)..3,
          ((-143664389939 / 8910000000 : ℝ) + (311961254071 / 9188437500 : ℝ) * v +
           (-1131798120917 / 33690937500 : ℝ) * v ^ 2 + (634587539401 / 30883359375 : ℝ) * v ^ 3 +
           (-2360799567934 / 277950234375 : ℝ) * v ^ 4 + (217719104 / 88944075 : ℝ) * v ^ 5 +
           (-43496704 / 88944075 : ℝ) * v ^ 6 + (1922048 / 29648025 : ℝ) * v ^ 7 +
           (-456704 / 88944075 : ℝ) * v ^ 8 + (16384 / 88944075 : ℝ) * v ^ 9) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hint_2
      ((umou_continuous_poly9 _ _ _ _ _ _ _ _ _ _).intervalIntegrable (5 / 2) 3)
    intro v hv
    rcases hv with ⟨hv_lo, _hv_hi⟩
    have hv_pos : 0 < v := by linarith
    let y : ℝ := (2 / 3 : ℝ) * (v - 5 / 2)
    have hy_nn : 0 ≤ y := by dsimp [y]; linarith
    have h_log_le :
        Real.log (v - 1) ≤
          (1622031 / 4000000 : ℝ) + y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 + y ^ 5 / 5 := by
      have heq : v - 1 = (3 / 2 : ℝ) * (1 + y) := by dsimp [y]; ring
      rw [heq, Real.log_mul (by norm_num) (by linarith)]
      have hy_ub := (umou_log_one_add_poly_sandwich hy_nn).2
      linarith
    have h_log_nn : 0 ≤ Real.log (v - 1) := Real.log_nonneg (by linarith)
    let Q4_2 : ℝ :=
      (4 / 11 : ℝ) * (1 - (4 / 11 : ℝ) * (v - 11 / 4) + ((4 / 11 : ℝ) * (v - 11 / 4)) ^ 2 -
        ((4 / 11 : ℝ) * (v - 11 / 4)) ^ 3 + (11 / 10 : ℝ) * ((4 / 11 : ℝ) * (v - 11 / 4)) ^ 4)
    have h_inv_le : 1 / v ≤ Q4_2 := by
      rw [div_le_iff₀ hv_pos]
      have h_alg : Q4_2 * v - 1 = (2 * v - 5) * (4 * v - 11) ^ 4 / 73205 := by dsimp [Q4_2]; ring
      have h_nn : 0 ≤ (2 * v - 5) * (4 * v - 11) ^ 4 / 73205 := by
        have h2v5 : 0 ≤ 2 * v - 5 := by linarith
        positivity
      linarith
    have h_lhs : Real.log (v - 1) / v = Real.log (v - 1) * (1 / v) := div_eq_mul_one_div _ _
    have h_rhs :
        (-143664389939 / 8910000000 : ℝ) + (311961254071 / 9188437500 : ℝ) * v +
        (-1131798120917 / 33690937500 : ℝ) * v ^ 2 + (634587539401 / 30883359375 : ℝ) * v ^ 3 +
        (-2360799567934 / 277950234375 : ℝ) * v ^ 4 + (217719104 / 88944075 : ℝ) * v ^ 5 +
        (-43496704 / 88944075 : ℝ) * v ^ 6 + (1922048 / 29648025 : ℝ) * v ^ 7 +
        (-456704 / 88944075 : ℝ) * v ^ 8 + (16384 / 88944075 : ℝ) * v ^ 9 =
          ((1622031 / 4000000 : ℝ) + y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 + y ^ 5 / 5) * Q4_2 := by
      dsimp [Q4_2, y]
      ring
    rw [h_lhs, h_rhs]
    exact mul_le_mul h_log_le h_inv_le (by positivity) (le_trans h_log_nn h_log_le)
  rw [umou_integral_poly9] at h_up_1
  rw [umou_integral_poly9] at h_up_2
  rw [h_split]
  have h_sum := add_le_add h_up_1 h_up_2
  exact lt_of_le_of_lt h_sum (by norm_num)

/-- Zero-float lower bound `1470 / 10000 < ∫ v in (2 : ℝ)..3, Real.log (v - 1) / v`. -/
private theorem umou_buchstab_omega3_integral_lower :
    (1470 / 10000 : ℝ) < (∫ v in (2 : ℝ)..3, Real.log (v - 1) / v) := by
  have h_log32_lo : (259359 / 640000 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    have h_prod : (3 / 2 : ℝ) = (1 + 1 / 4 : ℝ) * (1 + 1 / 5 : ℝ) := by norm_num
    rw [h_prod, Real.log_mul (by norm_num) (by norm_num)]
    have h14 := (umou_log_one_add_poly_sandwich (by norm_num : (0 : ℝ) ≤ 1 / 4)).1
    have h15 := (umou_log_one_add_poly_sandwich (by norm_num : (0 : ℝ) ≤ 1 / 5)).1
    linarith
  have hint_1 := umou_buchstab_integrable (le_refl (2 : ℝ)) (by norm_num : (2 : ℝ) ≤ 5 / 2)
  have hint_2 := umou_buchstab_integrable (by norm_num : (2 : ℝ) ≤ 5 / 2) (by norm_num : (5 / 2 : ℝ) ≤ 3)
  have h_split := (intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2).symm
  have h_lo_1 :
      (∫ v in (2 : ℝ)..(5 / 2),
        ((-512 / 27 : ℝ) + (3184 / 81 : ℝ) * v + (-80120 / 2187 : ℝ) * v ^ 2 +
         (391808 / 19683 : ℝ) * v ^ 3 + (-14828 / 2187 : ℝ) * v ^ 4 +
         (9496 / 6561 : ℝ) * v ^ 5 + (-3520 / 19683 : ℝ) * v ^ 6 +
         (64 / 6561 : ℝ) * v ^ 7 + (0 : ℝ) * v ^ 8 + (0 : ℝ) * v ^ 9)) ≤
      (∫ v in (2 : ℝ)..(5 / 2), Real.log (v - 1) / v) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((umou_continuous_poly9 _ _ _ _ _ _ _ _ _ _).intervalIntegrable 2 (5 / 2)) hint_1
    intro v hv
    rcases hv with ⟨hv_lo, hv_hi⟩
    have hv_pos : 0 < v := by linarith
    have hx_nn : 0 ≤ v - 2 := by linarith
    have h_log_ge :
        (v - 2) - (v - 2) ^ 2 / 2 + (v - 2) ^ 3 / 3 - (v - 2) ^ 4 / 4 ≤ Real.log (v - 1) := by
      have heq : v - 1 = 1 + (v - 2) := by ring
      rw [heq]
      exact (umou_log_one_add_poly_sandwich hx_nn).1
    have hL_nn : 0 ≤ (v - 2) - (v - 2) ^ 2 / 2 + (v - 2) ^ 3 / 3 - (v - 2) ^ 4 / 4 := by
      have hx_le : v - 2 ≤ 1 / 2 := by linarith
      have h1 : 0 ≤ (v - 2) * (1 - (v - 2) / 2) := mul_nonneg hx_nn (by linarith)
      have h2 : 0 ≤ (v - 2) ^ 3 * (1 / 3 - (v - 2) / 4) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    let r1 : ℝ := (4 / 9 : ℝ) * (v - 9 / 4)
    let Q3_1 : ℝ := (4 / 9 : ℝ) * (1 - r1 + r1 ^ 2 - r1 ^ 3)
    have h_inv_ge : Q3_1 ≤ 1 / v := by
      rw [le_div_iff₀ hv_pos]
      have h_alg : 1 - Q3_1 * v = (4 * v - 9) ^ 4 / 6561 := by dsimp [Q3_1, r1]; ring
      have h_nn : 0 ≤ (4 * v - 9) ^ 4 / 6561 := by positivity
      linarith
    have hQ3_nn : 0 ≤ Q3_1 := by
      have hr_lo : - (1 / 9 : ℝ) ≤ r1 := by dsimp [r1]; linarith
      have hr_hi : r1 ≤ (1 / 9 : ℝ) := by dsimp [r1]; linarith
      have hr2 : 0 ≤ r1 ^ 2 := sq_nonneg r1
      have hsq_le : r1 ^ 2 ≤ 1 := by nlinarith
      have hr3_hi : r1 ^ 3 ≤ 1 / 9 := by nlinarith
      change 0 ≤ (4 / 9 : ℝ) * (1 - r1 + r1 ^ 2 - r1 ^ 3)
      linarith
    have h_lhs :
        (-512 / 27 : ℝ) + (3184 / 81 : ℝ) * v + (-80120 / 2187 : ℝ) * v ^ 2 +
        (391808 / 19683 : ℝ) * v ^ 3 + (-14828 / 2187 : ℝ) * v ^ 4 +
        (9496 / 6561 : ℝ) * v ^ 5 + (-3520 / 19683 : ℝ) * v ^ 6 +
        (64 / 6561 : ℝ) * v ^ 7 + (0 : ℝ) * v ^ 8 + (0 : ℝ) * v ^ 9 =
          ((v - 2) - (v - 2) ^ 2 / 2 + (v - 2) ^ 3 / 3 - (v - 2) ^ 4 / 4) * Q3_1 := by
      dsimp [Q3_1, r1]
      ring
    have h_rhs : Real.log (v - 1) / v = Real.log (v - 1) * (1 / v) := div_eq_mul_one_div _ _
    rw [h_lhs, h_rhs]
    exact mul_le_mul h_log_ge h_inv_ge hQ3_nn (le_trans hL_nn h_log_ge)
  have h_lo_2 :
      (∫ v in (5 / 2 : ℝ)..3,
        ((-3205979 / 360000 : ℝ) + (260641433 / 17820000 : ℝ) * v +
         (-86577937 / 8167500 : ℝ) * v ^ 2 + (1211253811 / 269527500 : ℝ) * v ^ 3 +
         (-474688 / 395307 : ℝ) * v ^ 4 + (80000 / 395307 : ℝ) * v ^ 5 +
         (-23552 / 1185921 : ℝ) * v ^ 6 + (1024 / 1185921 : ℝ) * v ^ 7 +
         (0 : ℝ) * v ^ 8 + (0 : ℝ) * v ^ 9)) ≤
      (∫ v in (5 / 2 : ℝ)..3, Real.log (v - 1) / v) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((umou_continuous_poly9 _ _ _ _ _ _ _ _ _ _).intervalIntegrable (5 / 2) 3) hint_2
    intro v hv
    rcases hv with ⟨hv_lo, hv_hi⟩
    have hv_pos : 0 < v := by linarith
    let y : ℝ := (2 / 3 : ℝ) * (v - 5 / 2)
    have hy_nn : 0 ≤ y := by dsimp [y]; linarith
    have h_log_ge :
        (259359 / 640000 : ℝ) + y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 ≤ Real.log (v - 1) := by
      have heq : v - 1 = (3 / 2 : ℝ) * (1 + y) := by dsimp [y]; ring
      rw [heq, Real.log_mul (by norm_num) (by linarith)]
      have hy_lb := (umou_log_one_add_poly_sandwich hy_nn).1
      linarith
    have hL_nn : 0 ≤ (259359 / 640000 : ℝ) + y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 := by
      have hy_le : y ≤ 1 / 3 := by dsimp [y]; linarith
      have h1 : 0 ≤ y * (1 - y / 2) := mul_nonneg hy_nn (by linarith)
      have h2 : 0 ≤ y ^ 3 * (1 / 3 - y / 4) := mul_nonneg (by positivity) (by linarith)
      linarith
    let r2 : ℝ := (4 / 11 : ℝ) * (v - 11 / 4)
    let Q3_2 : ℝ := (4 / 11 : ℝ) * (1 - r2 + r2 ^ 2 - r2 ^ 3)
    have h_inv_ge : Q3_2 ≤ 1 / v := by
      rw [le_div_iff₀ hv_pos]
      have h_alg : 1 - Q3_2 * v = (4 * v - 11) ^ 4 / 14641 := by dsimp [Q3_2, r2]; ring
      have h_nn : 0 ≤ (4 * v - 11) ^ 4 / 14641 := by positivity
      linarith
    have hQ3_nn : 0 ≤ Q3_2 := by
      have hr_lo : - (1 / 11 : ℝ) ≤ r2 := by dsimp [r2]; linarith
      have hr_hi : r2 ≤ (1 / 11 : ℝ) := by dsimp [r2]; linarith
      have hr2_nn : 0 ≤ r2 ^ 2 := sq_nonneg r2
      have hsq_le : r2 ^ 2 ≤ 1 := by nlinarith
      have hr3_hi : r2 ^ 3 ≤ 1 / 11 := by nlinarith
      change 0 ≤ (4 / 11 : ℝ) * (1 - r2 + r2 ^ 2 - r2 ^ 3)
      linarith
    have h_lhs :
        (-3205979 / 360000 : ℝ) + (260641433 / 17820000 : ℝ) * v +
        (-86577937 / 8167500 : ℝ) * v ^ 2 + (1211253811 / 269527500 : ℝ) * v ^ 3 +
        (-474688 / 395307 : ℝ) * v ^ 4 + (80000 / 395307 : ℝ) * v ^ 5 +
        (-23552 / 1185921 : ℝ) * v ^ 6 + (1024 / 1185921 : ℝ) * v ^ 7 +
        (0 : ℝ) * v ^ 8 + (0 : ℝ) * v ^ 9 =
          ((259359 / 640000 : ℝ) + y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4) * Q3_2 := by
      dsimp [Q3_2, r2, y]
      ring
    have h_rhs : Real.log (v - 1) / v = Real.log (v - 1) * (1 / v) := div_eq_mul_one_div _ _
    rw [h_lhs, h_rhs]
    exact mul_le_mul h_log_ge h_inv_ge hQ3_nn (le_trans hL_nn h_log_ge)
  rw [umou_integral_poly9] at h_lo_1
  rw [umou_integral_poly9] at h_lo_2
  rw [h_split]
  have h_sum := add_le_add h_lo_1 h_lo_2
  exact lt_of_lt_of_le (by norm_num) h_sum

/-- Sharpened 14-step binary squaring lower bound `32974 / 100000 < Real.log (89 / 64)`. -/
private theorem umou_ln_89_64_sharp_lower :
    (32974 / 100000 : ℝ) < Real.log (89 / 64) := by
  set q0 : ℝ := 1638367026 / 1638400000
  have h_exp1 : q0 ≤ Real.exp (- (32974 / 1638400000 : ℝ)) := by
    have h0 := Real.add_one_le_exp (- (32974 / 1638400000 : ℝ))
    dsimp [q0]
    linarith
  have h_pow : q0 ^ 16384 ≤ (Real.exp (- (32974 / 1638400000 : ℝ))) ^ 16384 :=
    pow_le_pow_left₀ (by dsimp [q0]; norm_num) h_exp1 16384
  rw [← Real.exp_nat_mul] at h_pow
  have h_mul : ((16384 : ℕ) : ℝ) * (- (32974 / 1638400000 : ℝ)) = - (32974 / 100000 : ℝ) := by
    norm_num
  rw [h_mul] at h_pow
  have hs1 : (9999597489 / 10000000000 : ℝ) ≤ q0 ^ 2 := by dsimp [q0]; norm_num
  have hs2 : (9999194994 / 10000000000 : ℝ) ≤ q0 ^ 4 := by
    simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs1 (by norm_num)
  have hs3 : (9998390052 / 10000000000 : ℝ) ≤ q0 ^ 8 := by
    simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs2 (by norm_num)
  have hs4 : (9996780363 / 10000000000 : ℝ) ≤ q0 ^ 16 := by
    simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs3 (by norm_num)
  have hs5 : (9993561762 / 10000000000 : ℝ) ≤ q0 ^ 32 := by
    simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs4 (by norm_num)
  have hs6 : (9987127669 / 10000000000 : ℝ) ≤ q0 ^ 64 := by
    simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs5 (by norm_num)
  have hs7 : (9974271907 / 10000000000 : ℝ) ≤ q0 ^ 128 := by
    simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs6 (by norm_num)
  have hs8 : (9948610007 / 10000000000 : ℝ) ≤ q0 ^ 256 := by
    simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs7 (by norm_num)
  have hs9 : (9897484107 / 10000000000 : ℝ) ≤ q0 ^ 512 := by
    simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs8 (by norm_num)
  have hs10 : (9796019164 / 10000000000 : ℝ) ≤ q0 ^ 1024 := by
    simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs9 (by norm_num)
  have hs11 : (9596199146 / 10000000000 : ℝ) ≤ q0 ^ 2048 := by
    simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs10 (by norm_num)
  have hs12 : (9208703804 / 10000000000 : ℝ) ≤ q0 ^ 4096 := by
    simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs11 (by norm_num)
  have hs13 : (8480022574 / 10000000000 : ℝ) ≤ q0 ^ 8192 := by
    simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs12 (by norm_num)
  have hs14 : (7191078285 / 10000000000 : ℝ) ≤ q0 ^ 16384 := by
    simpa [← pow_mul] using umou_sq_floor_step (by norm_num) hs13 (by norm_num)
  have h_lt_exp : (64 / 89 : ℝ) < Real.exp (- (32974 / 100000 : ℝ)) :=
    lt_of_lt_of_le (by norm_num : (64 / 89 : ℝ) < 7191078285 / 10000000000) (le_trans hs14 h_pow)
  have h_log := Real.log_lt_log (by norm_num : (0 : ℝ) < 64 / 89) h_lt_exp
  rw [Real.log_exp] at h_log
  have h_inv : (64 / 89 : ℝ) = (89 / 64 : ℝ)⁻¹ := by norm_num
  rw [h_inv, Real.log_inv] at h_log
  linarith

/-- `Ω ≤ 2`-excised bilateral fourth-root sub-universe `S_{4, ≤ 2}(n)`:
    all `m ∈ umouBilateralUniverse n (umouIntFourthRoot (2 * n))` with `Ω(2n - m) ≤ 2 ∧ Ω(m) ≤ 2`. -/
def umouExcisedFourthRootUniverse (n : ℕ) : Finset ℕ :=
  (umouBilateralUniverse n (umouIntFourthRoot (2 * n))).filter (fun m =>
    umouBigOmega (2 * n - m) ≤ 2 ∧ umouBigOmega m ≤ 2)

/-- `(i, j)` contingency cell `{m ∈ S_{4, ≤ 2}(n) | Ω(2n - m) = i ∧ Ω(m) = j}` after `Ω = 3` excision. -/
def umouExcisedFourthRootCell (n i j : ℕ) : Finset ℕ :=
  (umouExcisedFourthRootUniverse n).filter (fun m =>
    umouBigOmega (2 * n - m) = i ∧ umouBigOmega m = j)

/-- Excised `(1, 1)` pure Goldbach prime pair count `N₁₁^{(4)}`. -/
def umouExcisedN11 (n : ℕ) : ℕ := (umouExcisedFourthRootCell n 1 1).card

/-- Excised `(1, 2)` cell count `N₁₂^{(4)}`. -/
def umouExcisedN12 (n : ℕ) : ℕ := (umouExcisedFourthRootCell n 1 2).card

/-- Excised `(2, 1)` cell count `N₂₁^{(4)}`. -/
def umouExcisedN21 (n : ℕ) : ℕ := (umouExcisedFourthRootCell n 2 1).card

/-- Excised `(2, 2)` cell count `N₂₂^{(4)}`. -/
def umouExcisedN22 (n : ℕ) : ℕ := (umouExcisedFourthRootCell n 2 2).card

/-- Chowla correlation sum `C_{Chowla}^{(4, ≤ 2)} = ∑_{m ∈ S_{4, ≤ 2}} λ(2n - m) λ(m)`. -/
def umouExcisedChowlaCorrelation (n : ℕ) : ℝ :=
  (umouExcisedFourthRootUniverse n).sum (fun m => umouLiouvilleSign (2 * n - m) * umouLiouvilleSign m)

/-- Low-half marginal parity sum `M_{low}^{(4, ≤ 2)} = ∑_{m ∈ S_{4, ≤ 2}} λ(2n - m)`. -/
def umouExcisedMarginalLowParity (n : ℕ) : ℝ :=
  (umouExcisedFourthRootUniverse n).sum (fun m => umouLiouvilleSign (2 * n - m))

/-- Upper-half marginal parity sum `M_{up}^{(4, ≤ 2)} = ∑_{m ∈ S_{4, ≤ 2}} λ(m)`. -/
def umouExcisedMarginalUpParity (n : ℕ) : ℝ :=
  (umouExcisedFourthRootUniverse n).sum (fun m => umouLiouvilleSign m)

/-- Finite combinatorial `Ω = 3` excision & Hadamard–Chowla activation core for `n ≥ 2`. -/
private theorem umou_excised_fourth_root_chowla_core (n : ℕ) (hn2 : 2 ≤ n) :
    let z4 := umouIntFourthRoot (2 * n)
    (∀ m ∈ Finset.Ioo n (2 * n),
      (∀ q ∈ Finset.Icc 2 z4, Nat.Prime q → ¬ (q ∣ m)) →
      (if Nat.Prime m then (1 : ℝ) else 0) =
        (1 - umouLiouvilleSign m) / 2 - (if umouBigOmega m = 3 then (1 : ℝ) else 0)) ∧
    (let S_4_12 := umouExcisedFourthRootUniverse n
     let N11_4 := umouExcisedN11 n
     let N12_4 := umouExcisedN12 n
     let N21_4 := umouExcisedN21 n
     let N22_4 := umouExcisedN22 n
     let C_4 := umouExcisedChowlaCorrelation n
     let M_low_4 := umouExcisedMarginalLowParity n
     let M_up_4 := umouExcisedMarginalUpParity n
     S_4_12.card = N11_4 + N12_4 + N21_4 + N22_4 ∧
     4 * ((N11_4 : ℝ) * (N22_4 : ℝ) - (N12_4 : ℝ) * (N21_4 : ℝ)) =
       (S_4_12.card : ℝ) * C_4 - M_low_4 * M_up_4 ∧
     (1 ≤ N11_4 + N12_4 → 1 ≤ N11_4 + N21_4 →
       (1 ≤ N12_4 → 1 ≤ N21_4 →
         (S_4_12.card : ℝ) * C_4 - M_low_4 * M_up_4 > - 4 * (N12_4 : ℝ) * (N21_4 : ℝ)) →
       1 ≤ N11_4 ∧ UmouStrongGoldbachAt n)) := by
  dsimp only
  have h_omega3_id :
      ∀ m ∈ Finset.Ioo n (2 * n),
        (∀ q ∈ Finset.Icc 2 (umouIntFourthRoot (2 * n)), Nat.Prime q → ¬ (q ∣ m)) →
        (if Nat.Prime m then (1 : ℝ) else 0) =
          (1 - umouLiouvilleSign m) / 2 - (if umouBigOmega m = 3 then (1 : ℝ) else 0) := by
    intro m hm_ioo h_sift
    obtain ⟨h_ge1, h_le3⟩ :=
      umou_fourth_root_presifted_big_omega_le_three.2 n hn2 m hm_ioo h_sift
    have hm_ge2 : 2 ≤ m := by
      have h1 := (Finset.mem_Ioo.mp hm_ioo).1
      omega
    have h_pr_iff : Nat.Prime m ↔ umouBigOmega m = 1 := by
      constructor
      · intro hpr
        unfold umouBigOmega
        rw [Nat.primeFactorsList_prime hpr]
        rfl
      · intro hom1
        unfold umouBigOmega at hom1
        have h_prod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList (by omega)
        cases hL : m.primeFactorsList with
        | nil => simp [hL] at hom1
        | cons p tl =>
          cases tl with
          | nil =>
            have hp_mem : p ∈ m.primeFactorsList := by simp [hL]
            have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp_mem
            have hp_eq : p = m := by simpa [hL] using h_prod
            rwa [← hp_eq]
          | cons _ _ => simp [hL] at hom1
    unfold umouLiouvilleSign
    have h_cases : umouBigOmega m = 1 ∨ umouBigOmega m = 2 ∨ umouBigOmega m = 3 := by omega
    rcases h_cases with h1 | h2 | h3
    · have hpr : Nat.Prime m := h_pr_iff.mpr h1
      simp only [hpr, ↓reduceIte, h1]
      norm_num
    · have hnpr : ¬ Nat.Prime m := fun hp => by
        have := h_pr_iff.mp hp
        omega
      simp only [hnpr, ↓reduceIte, h2]
      norm_num
    · have hnpr : ¬ Nat.Prime m := fun hp => by
        have := h_pr_iff.mp hp
        omega
      simp only [hnpr, ↓reduceIte, h3]
      norm_num
  have hz4_ge1 : 1 ≤ umouIntFourthRoot (2 * n) := by
    have h_hi := (umou_int_fourth_root_spec (2 * n)).2
    by_contra h0
    have hz0 : umouIntFourthRoot (2 * n) = 0 := by omega
    rw [hz0] at h_hi
    omega
  have h_om12 :
      ∀ m ∈ umouExcisedFourthRootUniverse n,
        (umouBigOmega (2 * n - m) = 1 ∨ umouBigOmega (2 * n - m) = 2) ∧
        (umouBigOmega m = 1 ∨ umouBigOmega m = 2) ∧
        (umouBigOmega (2 * n - m) = 1 → Nat.Prime (2 * n - m)) ∧
        (umouBigOmega m = 1 → Nat.Prime m) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm_univ, h_le2_low, h_le2_up⟩
    rcases Finset.mem_filter.mp hm_univ with ⟨hm_ioo, _⟩
    rcases Finset.mem_Ioo.mp hm_ioo with ⟨hn_lt_m, hm_lt_hi⟩
    have hm_ge2 : 2 ≤ m := by omega
    have hk_ge2 : 2 ≤ 2 * n - m := by omega
    have h_ge1_of_ge2 : ∀ k : ℕ, 2 ≤ k → 1 ≤ umouBigOmega k ∧ (umouBigOmega k = 1 → Nat.Prime k) := by
      intro k hk2
      have h_prod : k.primeFactorsList.prod = k := Nat.prod_primeFactorsList (by omega)
      cases hL : k.primeFactorsList with
      | nil =>
        rw [hL] at h_prod
        simp at h_prod
        omega
      | cons p tl =>
        have hlen : 1 ≤ umouBigOmega k := by
          unfold umouBigOmega
          simp [hL]
        refine ⟨hlen, ?_⟩
        intro hom1
        unfold umouBigOmega at hom1
        cases tl with
        | nil =>
          have hp_mem : p ∈ k.primeFactorsList := by simp [hL]
          have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp_mem
          have hp_eq : p = k := by simpa [hL] using h_prod
          rwa [← hp_eq]
        | cons _ _ => simp [hL] at hom1
    obtain ⟨hm_ge1, hm_pr⟩ := h_ge1_of_ge2 m hm_ge2
    obtain ⟨hk_ge1, hk_pr⟩ := h_ge1_of_ge2 (2 * n - m) hk_ge2
    exact ⟨by omega, by omega, hk_pr, hm_pr⟩
  have h_four_sum :
      ∀ f : ℕ → ℝ,
        (umouExcisedFourthRootUniverse n).sum f =
          (umouExcisedFourthRootCell n 1 1).sum f +
          (umouExcisedFourthRootCell n 1 2).sum f +
          (umouExcisedFourthRootCell n 2 1).sum f +
          (umouExcisedFourthRootCell n 2 2).sum f := by
    intro f
    have h_row :
        (umouExcisedFourthRootUniverse n).sum f =
          ((umouExcisedFourthRootUniverse n).filter (fun m => umouBigOmega (2 * n - m) = 1)).sum f +
          ((umouExcisedFourthRootUniverse n).filter (fun m => umouBigOmega (2 * n - m) = 2)).sum f := by
      have hs :=
        (Finset.sum_filter_add_sum_filter_not (umouExcisedFourthRootUniverse n)
          (fun m => umouBigOmega (2 * n - m) = 1) f).symm
      have h_not :
          (umouExcisedFourthRootUniverse n).filter (fun m => ¬ (umouBigOmega (2 * n - m) = 1)) =
            (umouExcisedFourthRootUniverse n).filter (fun m => umouBigOmega (2 * n - m) = 2) := by
        ext m
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hm, hnot⟩
          rcases (h_om12 m hm).1 with h1 | h2
          · exact False.elim (hnot h1)
          · exact ⟨hm, h2⟩
        · rintro ⟨hm, h2⟩
          exact ⟨hm, by omega⟩
      rw [h_not] at hs
      exact hs
    have h_col :
        ∀ i : ℕ,
          ((umouExcisedFourthRootUniverse n).filter (fun m => umouBigOmega (2 * n - m) = i)).sum f =
            (umouExcisedFourthRootCell n i 1).sum f + (umouExcisedFourthRootCell n i 2).sum f := by
      intro i
      let Si := (umouExcisedFourthRootUniverse n).filter (fun m => umouBigOmega (2 * n - m) = i)
      have hs := (Finset.sum_filter_add_sum_filter_not Si (fun m => umouBigOmega m = 1) f).symm
      have h_not :
          Si.filter (fun m => ¬ (umouBigOmega m = 1)) =
            Si.filter (fun m => umouBigOmega m = 2) := by
        ext m
        simp only [Finset.mem_filter, Si]
        constructor
        · rintro ⟨⟨hm, hi⟩, hnot⟩
          rcases (h_om12 m hm).2.1 with h1 | h2
          · exact False.elim (hnot h1)
          · exact ⟨⟨hm, hi⟩, h2⟩
        · rintro ⟨⟨hm, hi⟩, h2⟩
          exact ⟨⟨hm, hi⟩, by omega⟩
      rw [h_not] at hs
      have h1_eq : Si.filter (fun m => umouBigOmega m = 1) = umouExcisedFourthRootCell n i 1 := by
        ext m; simp [Si, umouExcisedFourthRootCell, and_assoc]
      have h2_eq : Si.filter (fun m => umouBigOmega m = 2) = umouExcisedFourthRootCell n i 2 := by
        ext m; simp [Si, umouExcisedFourthRootCell, and_assoc]
      rw [h1_eq, h2_eq] at hs
      exact hs
    rw [h_row, h_col 1, h_col 2]
    ring
  have h_card_real :
      ((umouExcisedFourthRootUniverse n).card : ℝ) =
        (umouExcisedN11 n : ℝ) + (umouExcisedN12 n : ℝ) +
        (umouExcisedN21 n : ℝ) + (umouExcisedN22 n : ℝ) := by
    have hs := h_four_sum (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
    exact hs
  have h_card_nat :
      (umouExcisedFourthRootUniverse n).card =
        umouExcisedN11 n + umouExcisedN12 n + umouExcisedN21 n + umouExcisedN22 n := by
    exact_mod_cast h_card_real
  have h_cell_const :
      ∀ (i j : ℕ) (f : ℕ → ℝ) (c : ℝ),
        (∀ m ∈ umouExcisedFourthRootCell n i j, f m = c) →
        (umouExcisedFourthRootCell n i j).sum f = ((umouExcisedFourthRootCell n i j).card : ℝ) * c := by
    intro i j f c hc
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  have h_C_eq :
      umouExcisedChowlaCorrelation n =
        (umouExcisedN11 n : ℝ) - (umouExcisedN12 n : ℝ) -
        (umouExcisedN21 n : ℝ) + (umouExcisedN22 n : ℝ) := by
    unfold umouExcisedChowlaCorrelation
    rw [h_four_sum]
    rw [h_cell_const 1 1 _ 1 (by
          intro m hm; rcases (Finset.mem_filter.mp hm).2 with ⟨h1, h2⟩
          unfold umouLiouvilleSign; rw [h1, h2]; norm_num)]
    rw [h_cell_const 1 2 _ (-1) (by
          intro m hm; rcases (Finset.mem_filter.mp hm).2 with ⟨h1, h2⟩
          unfold umouLiouvilleSign; rw [h1, h2]; norm_num)]
    rw [h_cell_const 2 1 _ (-1) (by
          intro m hm; rcases (Finset.mem_filter.mp hm).2 with ⟨h1, h2⟩
          unfold umouLiouvilleSign; rw [h1, h2]; norm_num)]
    rw [h_cell_const 2 2 _ 1 (by
          intro m hm; rcases (Finset.mem_filter.mp hm).2 with ⟨h1, h2⟩
          unfold umouLiouvilleSign; rw [h1, h2]; norm_num)]
    unfold umouExcisedN11 umouExcisedN12 umouExcisedN21 umouExcisedN22
    ring
  have h_Mlow_eq :
      umouExcisedMarginalLowParity n =
        - (umouExcisedN11 n : ℝ) - (umouExcisedN12 n : ℝ) +
        (umouExcisedN21 n : ℝ) + (umouExcisedN22 n : ℝ) := by
    unfold umouExcisedMarginalLowParity
    rw [h_four_sum]
    rw [h_cell_const 1 1 _ (-1) (by
          intro m hm; rcases (Finset.mem_filter.mp hm).2 with ⟨h1, _⟩
          unfold umouLiouvilleSign; rw [h1]; norm_num)]
    rw [h_cell_const 1 2 _ (-1) (by
          intro m hm; rcases (Finset.mem_filter.mp hm).2 with ⟨h1, _⟩
          unfold umouLiouvilleSign; rw [h1]; norm_num)]
    rw [h_cell_const 2 1 _ 1 (by
          intro m hm; rcases (Finset.mem_filter.mp hm).2 with ⟨h1, _⟩
          unfold umouLiouvilleSign; rw [h1]; norm_num)]
    rw [h_cell_const 2 2 _ 1 (by
          intro m hm; rcases (Finset.mem_filter.mp hm).2 with ⟨h1, _⟩
          unfold umouLiouvilleSign; rw [h1]; norm_num)]
    unfold umouExcisedN11 umouExcisedN12 umouExcisedN21 umouExcisedN22
    ring
  have h_Mup_eq :
      umouExcisedMarginalUpParity n =
        - (umouExcisedN11 n : ℝ) + (umouExcisedN12 n : ℝ) -
        (umouExcisedN21 n : ℝ) + (umouExcisedN22 n : ℝ) := by
    unfold umouExcisedMarginalUpParity
    rw [h_four_sum]
    rw [h_cell_const 1 1 _ (-1) (by
          intro m hm; rcases (Finset.mem_filter.mp hm).2 with ⟨_, h2⟩
          unfold umouLiouvilleSign; rw [h2]; norm_num)]
    rw [h_cell_const 1 2 _ 1 (by
          intro m hm; rcases (Finset.mem_filter.mp hm).2 with ⟨_, h2⟩
          unfold umouLiouvilleSign; rw [h2]; norm_num)]
    rw [h_cell_const 2 1 _ (-1) (by
          intro m hm; rcases (Finset.mem_filter.mp hm).2 with ⟨_, h2⟩
          unfold umouLiouvilleSign; rw [h2]; norm_num)]
    rw [h_cell_const 2 2 _ 1 (by
          intro m hm; rcases (Finset.mem_filter.mp hm).2 with ⟨_, h2⟩
          unfold umouLiouvilleSign; rw [h2]; norm_num)]
    unfold umouExcisedN11 umouExcisedN12 umouExcisedN21 umouExcisedN22
    ring
  have h_det_id :
      4 * ((umouExcisedN11 n : ℝ) * (umouExcisedN22 n : ℝ) -
           (umouExcisedN12 n : ℝ) * (umouExcisedN21 n : ℝ)) =
        ((umouExcisedFourthRootUniverse n).card : ℝ) * umouExcisedChowlaCorrelation n -
          umouExcisedMarginalLowParity n * umouExcisedMarginalUpParity n := by
    rw [h_card_real, h_C_eq, h_Mlow_eq, h_Mup_eq]
    ring
  refine ⟨h_omega3_id, h_card_nat, h_det_id, ?_⟩
  intro h_row1 h_col1 h_cov_cond
  have hN11_ge1 : 1 ≤ umouExcisedN11 n := by
    by_contra h_lt1
    have hN11_0 : umouExcisedN11 n = 0 := by omega
    have hN12_ge1 : 1 ≤ umouExcisedN12 n := by omega
    have hN21_ge1 : 1 ≤ umouExcisedN21 n := by omega
    have h_gt := h_cov_cond hN12_ge1 hN21_ge1
    rw [← h_det_id, hN11_0, Nat.cast_zero, zero_mul, zero_sub] at h_gt
    linarith
  refine ⟨hN11_ge1, ?_⟩
  have h_pos : 0 < (umouExcisedFourthRootCell n 1 1).card := by
    unfold umouExcisedN11 at hN11_ge1
    omega
  rcases Finset.card_pos.mp h_pos with ⟨m, hm_cell⟩
  rcases Finset.mem_filter.mp hm_cell with ⟨hm_S, hom_low, hom_up⟩
  have h_low_pr : Nat.Prime (2 * n - m) := (h_om12 m hm_S).2.2.1 hom_low
  have h_up_pr : Nat.Prime m := (h_om12 m hm_S).2.2.2 hom_up
  have hm_ioo := (Finset.mem_filter.mp (Finset.mem_filter.mp hm_S).1).1
  have hm_hi := (Finset.mem_Ioo.mp hm_ioo).2
  exact ⟨2 * n - m, m, h_low_pr, h_up_pr, by omega⟩

/-- Theorem BM67.4 (`umou_fourth_root_omega3_excision_activates_chowla`):
    **Zero-Float Buchstab `Ω = 3` Integral Excision at `θ = 153 / 256` & Unconditional Fourth-Root Hadamard–Chowla Activation**:
    1. **Zero-Float Analytical Integral & Positive Excised Margin**:
       - `(1470 / 10000 : ℝ) < (∫ v in (2 : ℝ)..3, Real.log (v - 1) / v)` (hence `> 1468 / 10000`) and
         `(∫ v in (2 : ℝ)..3, Real.log (v - 1) / v) < (1473 / 10000 : ℝ)`;
       - `(32974 / 100000 : ℝ) < Real.log (89 / 64)` and
         `(11034 / 10000 : ℝ) < umouGeneralLowerLA (1 / 4) (153 / 256)`;
       - Unconditional strictly positive `Ω = 3`-excised sieve margin:
         `(6105 / 10000 : ℝ) < umouGeneralLowerLA (1 / 4) (153 / 256) - (512 / 153 : ℝ) * (∫ v in (2 : ℝ)..3, Real.log (v - 1) / v)`
         (hence `> 3 / 5 > 0`!).
    2. **Finite Combinatorial `Ω = 3` Excision & Hadamard–Chowla Activation**:
       - `(i)` For every `n ≥ 2`, `z4 := umouIntFourthRoot (2 * n)`, and `m ∈ Finset.Ioo n (2 * n)`
         coprime to primes in `[2, z4]`,
         `(if Nat.Prime m then (1 : ℝ) else 0) = (1 - umouLiouvilleSign m) / 2 - (if umouBigOmega m = 3 then (1 : ℝ) else 0)`;
       - `(ii)` On `S_4_12 := umouExcisedFourthRootUniverse n`,
         `S_4_12.card = N11_4 + N12_4 + N21_4 + N22_4`,
         `4 * ((N11_4 : ℝ) * (N22_4 : ℝ) - (N12_4 : ℝ) * (N21_4 : ℝ)) = (S_4_12.card : ℝ) * C_Chowla_4_12 - M_low_4_12 * M_up_4_12`,
         and whenever `1 ≤ N11_4 + N12_4 ∧ 1 ≤ N11_4 + N21_4` and
         `(1 ≤ N12_4 → 1 ≤ N21_4 → (S_4_12.card : ℝ) * C_Chowla_4_12 - M_low_4_12 * M_up_4_12 > - 4 * (N12_4 : ℝ) * (N21_4 : ℝ))`
         (**without** assuming `1 ≤ N12_4 ∧ 1 ≤ N21_4`!), we unconditionally deduce `1 ≤ N11_4 ∧ UmouStrongGoldbachAt n`! -/
theorem umou_fourth_root_omega3_excision_activates_chowla :
    ((1470 / 10000 : ℝ) < (∫ v in (2 : ℝ)..3, Real.log (v - 1) / v) ∧
     (∫ v in (2 : ℝ)..3, Real.log (v - 1) / v) < (1473 / 10000 : ℝ) ∧
     (32974 / 100000 : ℝ) < Real.log (89 / 64) ∧
     (11034 / 10000 : ℝ) < umouGeneralLowerLA (1 / 4) (153 / 256) ∧
     (6105 / 10000 : ℝ) <
       umouGeneralLowerLA (1 / 4) (153 / 256) -
         (512 / 153 : ℝ) * (∫ v in (2 : ℝ)..3, Real.log (v - 1) / v)) ∧
    (∀ n : ℕ, 2 ≤ n →
      let z4 := umouIntFourthRoot (2 * n)
      (∀ m ∈ Finset.Ioo n (2 * n),
        (∀ q ∈ Finset.Icc 2 z4, Nat.Prime q → ¬ (q ∣ m)) →
        (if Nat.Prime m then (1 : ℝ) else 0) =
          (1 - umouLiouvilleSign m) / 2 - (if umouBigOmega m = 3 then (1 : ℝ) else 0)) ∧
      (let S_4_12 := umouExcisedFourthRootUniverse n
       let N11_4 := umouExcisedN11 n
       let N12_4 := umouExcisedN12 n
       let N21_4 := umouExcisedN21 n
       let N22_4 := umouExcisedN22 n
       let C_4 := umouExcisedChowlaCorrelation n
       let M_low_4 := umouExcisedMarginalLowParity n
       let M_up_4 := umouExcisedMarginalUpParity n
       S_4_12.card = N11_4 + N12_4 + N21_4 + N22_4 ∧
       4 * ((N11_4 : ℝ) * (N22_4 : ℝ) - (N12_4 : ℝ) * (N21_4 : ℝ)) =
         (S_4_12.card : ℝ) * C_4 - M_low_4 * M_up_4 ∧
       (1 ≤ N11_4 + N12_4 → 1 ≤ N11_4 + N21_4 →
         (1 ≤ N12_4 → 1 ≤ N21_4 →
           (S_4_12.card : ℝ) * C_4 - M_low_4 * M_up_4 > - 4 * (N12_4 : ℝ) * (N21_4 : ℝ)) →
         1 ≤ N11_4 ∧ UmouStrongGoldbachAt n))) := by
  have h_int_gt := umou_buchstab_omega3_integral_lower
  have h_int_lt := umou_buchstab_omega3_integral_upper
  have h_ln89_gt := umou_ln_89_64_sharp_lower
  have h_LA4_eq : umouGeneralLowerLA (1 / 4) (153 / 256) = (512 / 153 : ℝ) * Real.log (89 / 64) :=
    umou_fourth_root_lichtman_positive_denominator_bound.2.2.1
  have h_LA4_gt : (11034 / 10000 : ℝ) < umouGeneralLowerLA (1 / 4) (153 / 256) := by
    rw [h_LA4_eq]
    linarith
  have h_excised_margin :
      (6105 / 10000 : ℝ) <
        umouGeneralLowerLA (1 / 4) (153 / 256) -
          (512 / 153 : ℝ) * (∫ v in (2 : ℝ)..3, Real.log (v - 1) / v) := by
    rw [h_LA4_eq]
    linarith
  exact ⟨⟨h_int_gt, h_int_lt, h_ln89_gt, h_LA4_gt, h_excised_margin⟩,
         umou_excised_fourth_root_chowla_core⟩

/-! ## Section 5: `z`-Smooth Radical Möbius Duality on `(z, (z + 1)^2)` & 67-Module Grand Finale (`BM67.5`) -/

/-- `z`-smooth divisor set `D_z(y) = {d ∣ y | ∀ p ∈ d.primeFactors, p ≤ z}`. -/
def umouSmoothDivisors (z y : ℕ) : Finset ℕ :=
  y.divisors.filter (fun d => ∀ p ∈ d.primeFactors, p ≤ z)

/-- Exact Möbius divisor sum `(∑_{d ∣ m} μ(d) : ℤ) = if m = 1 then 1 else 0`. -/
private theorem umou_sum_divisors_moebius (m : ℕ) :
    m.divisors.sum (fun d => ArithmeticFunction.moebius d) = (if m = 1 then (1 : ℤ) else 0) := by
  have h1 :
      m.divisors.sum (fun d => ArithmeticFunction.moebius d) =
        ((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m) := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
  rw [h1, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

/-- Theorem BM67.5 (`umou_radical_smooth_duality_and_67_module_grand_finale`):
    **`z`-Smooth Radical Möbius Duality on `(z, (z + 1)^2)` & 67-Module HD-AGSMA Grand Finale**:
    1. **Exact Radical–Smooth Möbius Duality**:
       For every `z ≥ 2` and every `y ∈ Finset.Ioo z ((z + 1) ^ 2)`:
       - `(if Nat.Prime y then (1 : ℤ) else 0) =
            ((umouSmoothDivisors z y).filter (· ≤ z)).sum (fun d => ArithmeticFunction.moebius d) +
            (if (∀ p ∈ y.primeFactors, p ≤ z) then
              ((umouSmoothDivisors z y).filter (z < ·)).sum (fun d => ArithmeticFunction.moebius d)
             else 0)`;
       - Whenever `∃ p ∈ y.primeFactors, z < p`, the `z`-smooth `if`-tail vanishes identically and
         `(if Nat.Prime y then (1 : ℤ) else 0) =
            ((umouSmoothDivisors z y).filter (· ≤ z)).sum (fun d => ArithmeticFunction.moebius d)`!
    2. **67-Module Grand Finale**:
       Unifies the Fourier Circle Method reduction (`Modules 1–61`), Atomic Triad equivalence (`Modules 62–66`),
       and Reflection Involution Even-Energy / Fourth-Root Excised Chowla gates (`Module 67`) into the complete
       conditional formal certification of Strong Goldbach `(∀ n ≥ 2, 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture`. -/
theorem umou_radical_smooth_duality_and_67_module_grand_finale :
    (∀ z : ℕ, 2 ≤ z →
      ∀ y ∈ Finset.Ioo z ((z + 1) ^ 2),
        (if Nat.Prime y then (1 : ℤ) else 0) =
          ((umouSmoothDivisors z y).filter (· ≤ z)).sum (fun d => ArithmeticFunction.moebius d) +
          (if (∀ p ∈ y.primeFactors, p ≤ z) then
            ((umouSmoothDivisors z y).filter (z < ·)).sum (fun d => ArithmeticFunction.moebius d)
           else 0) ∧
        ((∃ p ∈ y.primeFactors, z < p) →
          (if Nat.Prime y then (1 : ℤ) else 0) =
            ((umouSmoothDivisors z y).filter (· ≤ z)).sum (fun d => ArithmeticFunction.moebius d))) ∧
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
        let z := umouIntCbrt (2 * n)
        let S_tilde := umouSymBilateralUniverse n z
        let p_bar := umouSymPrimeDensity n z
        let ψ_prime := umouMeanZeroPrimeVec n z
        let E_tot := S_tilde.sum (fun m => (ψ_prime m) ^ 2)
        let E_plus := S_tilde.sum (fun m => (umouReflEvenPart n ψ_prime m) ^ 2) / E_tot
        0 < p_bar ∧ p_bar < 1 ∧ (1 - 2 * p_bar) / (2 * (1 - p_bar)) < E_plus) →
      (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture) := by
  have h_duality :
      ∀ z : ℕ, 2 ≤ z →
        ∀ y ∈ Finset.Ioo z ((z + 1) ^ 2),
          (if Nat.Prime y then (1 : ℤ) else 0) =
            ((umouSmoothDivisors z y).filter (· ≤ z)).sum (fun d => ArithmeticFunction.moebius d) +
            (if (∀ p ∈ y.primeFactors, p ≤ z) then
              ((umouSmoothDivisors z y).filter (z < ·)).sum (fun d => ArithmeticFunction.moebius d)
             else 0) ∧
          ((∃ p ∈ y.primeFactors, z < p) →
            (if Nat.Prime y then (1 : ℤ) else 0) =
              ((umouSmoothDivisors z y).filter (· ≤ z)).sum (fun d => ArithmeticFunction.moebius d)) := by
    intro z _hz2 y hy_ioo
    rcases Finset.mem_Ioo.mp hy_ioo with ⟨hz_lt_y, hy_lt_sq⟩
    have hy0 : y ≠ 0 := by omega
    have hy_ne1 : y ≠ 1 := by omega
    by_cases h_smooth : ∀ p ∈ y.primeFactors, p ≤ z
    · -- Case 1: `y` is `z`-smooth (`P^+(y) ≤ z`)
      have hnpr : ¬ Nat.Prime y := by
        intro hy_pr
        have hy_mem : y ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨hy_pr, dvd_refl y, hy0⟩
        have hy_le : y ≤ z := h_smooth y hy_mem
        omega
      have hDz_eq : umouSmoothDivisors z y = y.divisors := by
        ext d
        unfold umouSmoothDivisors
        simp only [Finset.mem_filter]
        constructor
        · exact fun h => h.1
        · intro hd_div
          refine ⟨hd_div, ?_⟩
          intro p hp_d
          rcases Nat.mem_primeFactors.mp hp_d with ⟨hp_pr, hpd, _⟩
          have hdy : d ∣ y := Nat.dvd_of_mem_divisors hd_div
          exact h_smooth p (Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans hpd hdy, hy0⟩)
      have h_split :
          (y.divisors.filter (· ≤ z)).sum (fun d => ArithmeticFunction.moebius d) +
          (y.divisors.filter (z < ·)).sum (fun d => ArithmeticFunction.moebius d) =
            y.divisors.sum (fun d => ArithmeticFunction.moebius d) := by
        have hs := Finset.sum_filter_add_sum_filter_not y.divisors (· ≤ z)
          (fun d => ArithmeticFunction.moebius d)
        have h_not : y.divisors.filter (fun d => ¬ (d ≤ z)) = y.divisors.filter (z < ·) := by
          ext d; simp only [Finset.mem_filter, not_le]
        rw [h_not] at hs
        exact hs
      have h_sm_eq : (∀ p ∈ y.primeFactors, p ≤ z) = True :=
        propext ⟨fun _ => trivial, fun _ => h_smooth⟩
      have h_main :
          (if Nat.Prime y then (1 : ℤ) else 0) =
            ((umouSmoothDivisors z y).filter (· ≤ z)).sum (fun d => ArithmeticFunction.moebius d) +
            (if (∀ p ∈ y.primeFactors, p ≤ z) then
              ((umouSmoothDivisors z y).filter (z < ·)).sum (fun d => ArithmeticFunction.moebius d)
             else 0) := by
        simp only [hnpr, h_sm_eq, ↓reduceIte, hDz_eq]
        rw [h_split, umou_sum_divisors_moebius y]
        simp only [hy_ne1, ↓reduceIte]
      refine ⟨h_main, ?_⟩
      rintro ⟨p, hp, hzp⟩
      exact False.elim ((not_lt.mpr (h_smooth p hp)) hzp)
    · -- Case 2: `y` has a prime factor `p > z`; since `y < (z + 1)^2`, `y = p * m` with `m ≤ z`!
      have hex : ∃ p ∈ y.primeFactors, z < p := by
        rcases Classical.not_forall.mp h_smooth with ⟨p, hp1⟩
        rcases Classical.not_imp.mp hp1 with ⟨hp_mem, hnp⟩
        exact ⟨p, hp_mem, lt_of_not_ge hnp⟩
      rcases hex with ⟨p, hp_mem, hz_lt_p⟩
      rcases Nat.mem_primeFactors.mp hp_mem with ⟨hp_pr, hpy, _⟩
      rcases hpy with ⟨m, hy_eq⟩
      have hm0 : m ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hy_eq
        exact hy0 hy_eq
      have hm_le_z : m ≤ z := by
        by_contra h_gt
        have hm_ge : z + 1 ≤ m := by omega
        have hp_ge : z + 1 ≤ p := by omega
        have h_mul : (z + 1) * (z + 1) ≤ p * m := Nat.mul_le_mul hp_ge hm_ge
        have h_sq : (z + 1) ^ 2 = (z + 1) * (z + 1) := by ring
        omega
      have h_filt_eq : (umouSmoothDivisors z y).filter (· ≤ z) = m.divisors := by
        ext d
        unfold umouSmoothDivisors
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨⟨hdy, _⟩, hd_smooth⟩, _⟩
          have hd0 : d ≠ 0 := by
            intro h0
            rw [h0, zero_dvd_iff] at hdy
            exact hy0 hdy
          have h_not_pd : ¬ (p ∣ d) := by
            intro hpd
            have h_le : p ≤ z := hd_smooth p (Nat.mem_primeFactors.mpr ⟨hp_pr, hpd, hd0⟩)
            omega
          have h_cop : Nat.Coprime d p := (hp_pr.coprime_iff_not_dvd.mpr h_not_pd).symm
          rw [hy_eq] at hdy
          exact ⟨h_cop.dvd_of_dvd_mul_left hdy, hm0⟩
        · rintro ⟨hdm, _⟩
          have hd_le_m : d ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdm
          have hd_le_z : d ≤ z := le_trans hd_le_m hm_le_z
          have hdy : d ∣ y := by
            rw [hy_eq]
            exact dvd_mul_of_dvd_right hdm p
          refine ⟨⟨⟨hdy, hy0⟩, ?_⟩, hd_le_z⟩
          intro q hq_d
          rcases Nat.mem_primeFactors.mp hq_d with ⟨_, hqd, hd0⟩
          exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hqd) hd_le_z
      have h_pr_iff_m1 : Nat.Prime y ↔ m = 1 := by
        constructor
        · intro hy_pr
          have hpy_dvd : p ∣ y := ⟨m, hy_eq⟩
          have hp_eq_y : p = y := (Nat.prime_dvd_prime_iff_eq hp_pr hy_pr).mp hpy_dvd
          have hp_pos : 0 < p := hp_pr.pos
          have h1 : p * 1 = p * m := by
            calc
              p * 1 = p := mul_one p
              _ = y := hp_eq_y
              _ = p * m := hy_eq
          exact (Nat.mul_left_cancel hp_pos h1).symm
        · intro hm1
          rw [hy_eq, hm1, mul_one]
          exact hp_pr
      have h_core :
          (if Nat.Prime y then (1 : ℤ) else 0) =
            ((umouSmoothDivisors z y).filter (· ≤ z)).sum (fun d => ArithmeticFunction.moebius d) := by
        rw [h_filt_eq, umou_sum_divisors_moebius m]
        by_cases hm1 : m = 1
        · have hy_pr : Nat.Prime y := h_pr_iff_m1.mpr hm1
          simp only [hy_pr, hm1, ↓reduceIte]
        · have hnpr : ¬ Nat.Prime y := fun hp => hm1 (h_pr_iff_m1.mp hp)
          simp only [hnpr, hm1, ↓reduceIte]
      have h_sm_eq : (∀ p ∈ y.primeFactors, p ≤ z) = False :=
        propext ⟨fun h => h_smooth h, False.elim⟩
      refine ⟨?_, fun _ => h_core⟩
      simp only [h_sm_eq, ↓reduceIte, add_zero]
      exact h_core
  refine ⟨h_duality, umou_atomic_triad_equivalence_and_66_module_grand_finale.2.1, ?_⟩
  intro h_even_gate
  have h_all : ∀ n : ℕ, 2 ≤ n → 0 < umouR2 n := by
    intro n hn2
    by_cases h_lt : 2 * n < 10000
    · exact umou_executable_finite_cert_10000 n hn2 h_lt
    · have h2n : 10000 ≤ 2 * n := le_of_not_gt h_lt
      let z := umouIntCbrt (2 * n)
      have hz_lt_n : z < n := by
        have h_lo : z ^ 3 ≤ 2 * n := (umou_int_cbrt_spec (2 * n)).1
        by_contra h_ge
        have h_n_le : n ≤ z := by omega
        have h_n3 : n ^ 3 ≤ z ^ 3 := Nat.pow_le_pow_left h_n_le 3
        have hn_ge : 5000 ≤ n := by omega
        have h_n2 : 5000 * 5000 ≤ n * n := Nat.mul_le_mul hn_ge hn_ge
        have h_mul3 : (5000 * 5000) * n ≤ (n * n) * n := Nat.mul_le_mul_right n h_n2
        have h_cube : (n * n) * n = n ^ 3 := by ring
        omega
      obtain ⟨hp_pos, hp_lt1, hE_gt⟩ := h_even_gate n h2n
      have h_sg :=
        ((umou_reflection_involution_orthogonal_parity_energy_identity.2.2.2.2 n z).2
          hn2 hz_lt_n hp_pos hp_lt1 hE_gt).2
      exact (umou_r2_pos_iff_strong_goldbach n).mpr h_sg
  exact ⟨h_all, fun n hn2 => (umou_r2_pos_iff_strong_goldbach n).mp (h_all n hn2)⟩

end Goldbach.UmouReflectionInvolutionParityPlateauAndHybridMinorArcErasure
