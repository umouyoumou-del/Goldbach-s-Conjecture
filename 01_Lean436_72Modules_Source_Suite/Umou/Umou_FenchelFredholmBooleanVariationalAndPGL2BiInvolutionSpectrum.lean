module

public import Umou_FilteredSiegelPositivityAndBezoutCRTPhaseDecoupling
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace Goldbach.UmouFenchelFredholmBooleanVariationalAndPGL2BiInvolutionSpectrum

open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouExecutableFiniteCertificate
open Goldbach.UmouStage3DiscreteCircleAndPrimePowerDischarge
open Goldbach.UmouBarrier3StageCEffectiveThresholdAndSingleBarrierFinale
open Goldbach.UmouCubeRootPreSiftedChamberPinchAndSemiprimeDichotomy
open Goldbach.UmouBilateralReflectedPreSiftingAndShiftConjugateHilbertCriterion
open Goldbach.UmouBilateralParityTangencyAndTypeIIBilinearBreakingCriterion
open Goldbach.UmouFourthRootPositiveDenominatorHadamardChowlaAndAtomicTriad
open Goldbach.UmouReflectionInvolutionParityPlateauAndHybridMinorArcErasure
open Goldbach.UmouFilteredSiegelPositivityAndBezoutCRTPhaseDecoupling

/-!
# Module 69: Pointwise Boolean Idempotent Fenchel–Fredholm Reflection-Even Variational Identity & Nonnegative Square Remainder, Variational Gradient Parity Activation Threshold Chain & Odd Siegel-Zero Saturation Witness, Finite-Field `PGL₂(𝔽_q)` Additive–Multiplicative Bi-Involution Self-Adjointness & Second-Order Trace Contraction, Two-Generator `C = {1, 2}` Hecke Closed-Orbit Unit-Eigenvalue Complete Annihilation, and Multi-Generator `K = 8` Cross-Collision RMS Spectral Collapse & Honest Conditional Intertwining Finale (`Umou/Umou_FenchelFredholmBooleanVariationalAndPGL2BiInvolutionSpectrum.lean`)

This culminating 69th formal mathematical module proves five unconditional kernel theorem families
(`BM69.1`–`BM69.5`, `autoImplicit = false`, zero `sorry`, zero custom `axiom`, zero `native_decide`,
zero `Lean.ofReduceBool`, zero abstract `{ι : Type*}` index sets, maintaining 100% mathematical honesty
by strictly distinguishing the unconditionally proved spectral collapse of the finite-field
bi-involution Hecke dilation operator on `V_odd(q)` from the open multiplicative-to-residue
intertwining covariance premise transferring reflection oddness from `y₂ = c · u · w` to factor
residue-class vectors):

1. **`BM69.1` (`umou_fenchel_fredholm_boolean_variational_identity`)**:
   - Pointwise Boolean idempotent half-sum & Fenchel–Fredholm identity for `(a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1)`:
     `2 * ((a + b) / 2) ^ 2 = (a + b) / 2 + a * b` and
     `a * b - ((a * (4 * ψ - 1) + b * (4 * ψ - 1)) / 2 - 2 * ψ ^ 2) = 2 * (((a + b) / 2) - ψ) ^ 2`;
   - Reflection-even variational identity on any reflection-closed `S : Finset ℕ`
     (`∀ y ∈ S, y ≤ two_n ∧ two_n - y ∈ S`), Boolean `P : ℕ → ℝ` (`∀ y ∈ S, P y = 0 ∨ P y = 1`),
     and `J_{2n}`-even `Ψ : ℕ → ℝ` (`∀ y ∈ S, Ψ (two_n - y) = Ψ y`):
     `(∑ y ∈ S, P y * P (two_n - y)) - J_FF S P Ψ = 2 * ∑ y ∈ S, (P_plus y - Ψ y) ^ 2`,
     implying `J_FF S P Ψ ≤ ∑ y ∈ S, P y * P (two_n - y)` (tight at `Ψ = P_plus`) and
     `0 < J_FF S P Ψ → ∃ y ∈ S, P y = 1 ∧ P (two_n - y) = 1`.
2. **`BM69.2` (`umou_variational_gradient_parity_threshold_and_siegel_saturation`)**:
   - Pure Bombieri–Vinogradov (`L₀ ≥ 43944 / 10000`, `0 < uw₈ ≤ 44917 / 10000`):
     `2 * L₀ / uw₈ > 19566 / 10000`;
   - Unconditional Lichtman (`L₀ ≥ 44775 / 10000`, `0 < uw₈ ≤ 44917 / 10000`):
     `2 * L₀ / uw₈ > 19936 / 10000`, so the odd Siegel-zero parity-doubling ceiling `2 = 20000 / 10000`
     exceeds Lichtman's threshold by `< 64 / 10000` (`2 - 2 * L₀ / uw₈ < 64 / 10000`);
   - Strict positivity of the variational activation gradient `- 4 * ρ_q + 8 * (L₀ / uw) > 0`
     whenever `0 < uw` and `ρ_q < 2 * L₀ / uw`, alongside the odd Siegel-zero saturation obstruction
     `- 4 * 2 + 8 * (L₀ / uw) < 0` when `0 < L₀ < uw`.
3. **`BM69.3` (`umou_pgl2_bi_involution_self_adjoint_discriminant_and_trace_bound`)**:
   - On `ZMod q` (`[Fact (Nat.Prime q)]`, `5 ≤ q`, `a₀ ≠ 0`, `c ≠ 0`), defines `umouIsReflectionOdd`,
     `umouProjOdd`, `umouKloosInv`, and `umouKOdd`;
   - Proves `umouIsReflectionOdd a₀ (umouProjOdd a₀ v)`, idempotence `P ∘ P = P`, Euclidean
     self-adjointness of `umouProjOdd`, involution and zero-pinned isometric self-adjointness of
     `umouKloosInv`, self-adjointness of `umouKOdd`, the self-collision discriminant equivalence
     `a₀ * b⁻¹ + a₀ * (a₀ - b)⁻¹ = a₀ ↔ b ^ 2 - a₀ * b + a₀ = 0 ↔ (2 * b - a₀) ^ 2 = a₀ * (a₀ - 4)`,
     and the universal second-order trace contraction `4 * Tr(K_odd²) ≤ q - 1`
     (hence `2 * Tr(K_odd²) ≤ (q - 1) / 2 < q - 3` for all `q ≥ 7`).
4. **`BM69.4` (`umou_two_generator_hecke_closed_orbit_unit_eigenvalue_annihilation`)**:
   - Strong-induction `{2x, 1 - x}` generation lemma over `ZMod q` (`3 ≤ q`):
     `Z 0 → Z 1 → (∀ x, Z x → Z (2 * x)) → (∀ x, Z x → Z (1 - x)) → ∀ x : ZMod q, Z x`;
   - For `umouHeckeOdd2 a₀ v = (K_odd(1) v + K_odd(2) v) / 2` (`5 ≤ q`, `a₀ ≠ 0`) and
     `umouIsReflectionOdd a₀ v`, proves `normSq (umouHeckeOdd2 a₀ v) ≤ normSq v`, and
     `normSq (umouHeckeOdd2 a₀ v) = normSq v → ∀ b : ZMod q, v b = 0` (annihilating 100% of unit
     eigenvectors `λ = ±1`, so every nonzero `v ∈ V_odd(q)` satisfies strict norm contraction).
5. **`BM69.5` (`umou_multi_generator_cross_collision_rms_collapse_and_intertwining_finale`)**:
   - Four-channel cross-collision cardinality bounds (`0`, `≤ 1`, `0` if `c₁ + c₂ = 0` else `≤ 1`, `≤ 2`,
     total union `≤ 4`) for distinct nonzero dilation generators `c₁ ≠ c₂` on `U = ZMod q \ {0, a₀}`;
   - `K = 8, q ≥ 29` rational RMS spectral collapse:
     `(1 / (2 * 8 : ℚ)) * ((q - 1 : ℚ) / (q - 3)) + (8 - 1 : ℚ) / (8 * (q - 3)) < (352 / 1000) ^ 2`,
     `(352 / 1000 : ℚ) < 5962 / 10000`, and `(16536 / 10000 : ℚ) * (5557 / 10000) < 9859 / 10000`;
   - Honest conditional intertwining finale bridge from `UmouProductToResidueOddIntertwiningHypothesis`
     to `UmouStrongGoldbachConjecture`.
-/

set_option autoImplicit false

/-! ## Section 1: Pointwise Boolean Idempotent Fenchel–Fredholm Reflection-Even Variational Identity (`BM69.1`) -/

/-- Reflection-even half-sum `(P(y) + P(2n - y)) / 2` with respect to total shift `two_n`. -/
noncomputable def umouBooleanEvenHalfSum (two_n : ℕ) (P : ℕ → ℝ) (y : ℕ) : ℝ :=
  (P y + P (two_n - y)) / 2

/-- The Fenchel–Fredholm linear-quadratic reflection-even variational functional:
    `J_FF(S, P, Ψ) := ∑_{y ∈ S} P(y) (4 Ψ(y) - 1) - 2 ∑_{y ∈ S} Ψ(y)^2`. -/
noncomputable def umouFenchelFredholmFunctional (S : Finset ℕ) (P Ψ : ℕ → ℝ) : ℝ :=
  S.sum (fun y => P y * (4 * Ψ y - 1)) - 2 * S.sum (fun y => (Ψ y) ^ 2)

/-- Real-valued prime indicator `1_{Prime}(y) ∈ {0, 1}`. -/
def umouPrimeIndicatorReal (y : ℕ) : ℝ :=
  if Nat.Prime y then 1 else 0

/-- **`BM69.1` (`umou_fenchel_fredholm_boolean_variational_identity`)**:
    1. **Pointwise Boolean Idempotent Half-Sum & Fenchel Remainder Identity**:
       For all `a, b, ψ : ℝ` with `(a = 0 ∨ a = 1)` and `(b = 0 ∨ b = 1)`:
       - `2 * ((a + b) / 2) ^ 2 = (a + b) / 2 + a * b`, and
       - `a * b - ((a * (4 * ψ - 1) + b * (4 * ψ - 1)) / 2 - 2 * ψ ^ 2) = 2 * (((a + b) / 2) - ψ) ^ 2`.
    2. **Global Reflection-Even Fenchel–Fredholm Variational Identity & Positivity Extraction**:
       For every finite set `S : Finset ℕ`, shift `two_n : ℕ`, Boolean function `P : ℕ → ℝ`,
       and `J_{2n}`-even test weight `Ψ : ℕ → ℝ` satisfying:
       - `∀ y ∈ S, y ≤ two_n ∧ two_n - y ∈ S`,
       - `∀ y ∈ S, P y = 0 ∨ P y = 1`,
       - `∀ y ∈ S, Ψ (two_n - y) = Ψ y`,
       we have unconditionally:
       - `(a)` `(∑ y ∈ S, P y * P (two_n - y)) - umouFenchelFredholmFunctional S P Ψ =
                2 * ∑ y ∈ S, (umouBooleanEvenHalfSum two_n P y - Ψ y) ^ 2`;
       - `(b)` `umouFenchelFredholmFunctional S P Ψ ≤ ∑ y ∈ S, P y * P (two_n - y)` and
         `umouFenchelFredholmFunctional S P (umouBooleanEvenHalfSum two_n P) = ∑ y ∈ S, P y * P (two_n - y)`;
       - `(c)` `0 < umouFenchelFredholmFunctional S P Ψ → ∃ y ∈ S, P y = 1 ∧ P (two_n - y) = 1`. -/
theorem umou_fenchel_fredholm_boolean_variational_identity :
    (∀ (a b ψ : ℝ),
      (a = 0 ∨ a = 1) →
      (b = 0 ∨ b = 1) →
      2 * ((a + b) / 2) ^ 2 = (a + b) / 2 + a * b ∧
      a * b - ((a * (4 * ψ - 1) + b * (4 * ψ - 1)) / 2 - 2 * ψ ^ 2) =
        2 * (((a + b) / 2) - ψ) ^ 2) ∧
    (∀ (S : Finset ℕ) (two_n : ℕ) (P Ψ : ℕ → ℝ),
      (∀ y ∈ S, y ≤ two_n ∧ two_n - y ∈ S) →
      (∀ y ∈ S, P y = 0 ∨ P y = 1) →
      (∀ y ∈ S, Ψ (two_n - y) = Ψ y) →
      (S.sum (fun y => P y * P (two_n - y)) - umouFenchelFredholmFunctional S P Ψ =
        2 * S.sum (fun y => (umouBooleanEvenHalfSum two_n P y - Ψ y) ^ 2)) ∧
      (umouFenchelFredholmFunctional S P Ψ ≤ S.sum (fun y => P y * P (two_n - y))) ∧
      (umouFenchelFredholmFunctional S P (umouBooleanEvenHalfSum two_n P) =
        S.sum (fun y => P y * P (two_n - y))) ∧
      (0 < umouFenchelFredholmFunctional S P Ψ →
        ∃ y ∈ S, P y = 1 ∧ P (two_n - y) = 1)) := by
  have h_pt :
      ∀ (a b ψ : ℝ),
        (a = 0 ∨ a = 1) →
        (b = 0 ∨ b = 1) →
        2 * ((a + b) / 2) ^ 2 = (a + b) / 2 + a * b ∧
        a * b - ((a * (4 * ψ - 1) + b * (4 * ψ - 1)) / 2 - 2 * ψ ^ 2) =
          2 * (((a + b) / 2) - ψ) ^ 2 := by
    intro a b ψ ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> constructor <;> ring
  refine ⟨h_pt, ?_⟩
  intro S two_n P Ψ hRefl hBool hEven
  have h_refl_sum :
      ∀ (Φ : ℕ → ℝ),
        (∀ y ∈ S, Φ (two_n - y) = Φ y) →
        S.sum (fun y => P (two_n - y) * (4 * Φ y - 1)) =
          S.sum (fun y => P y * (4 * Φ y - 1)) := by
    intro Φ hΦ_even
    have h_congr :
        S.sum (fun y => P (two_n - y) * (4 * Φ y - 1)) =
          S.sum (fun y => P (two_n - y) * (4 * Φ (two_n - y) - 1)) := by
      refine Finset.sum_congr rfl ?_
      intro y hy
      rw [hΦ_even y hy]
    rw [h_congr]
    refine Finset.sum_bij' (fun y _ => two_n - y) (fun y _ => two_n - y) ?_ ?_ ?_ ?_ ?_
    · intro y hy; exact (hRefl y hy).2
    · intro y hy; exact (hRefl y hy).2
    · intro y hy; exact Nat.sub_sub_self (hRefl y hy).1
    · intro y hy; exact Nat.sub_sub_self (hRefl y hy).1
    · intro _y _hy; rfl
  have h_core :
      ∀ (Φ : ℕ → ℝ),
        (∀ y ∈ S, Φ (two_n - y) = Φ y) →
        S.sum (fun y => P y * P (two_n - y)) - umouFenchelFredholmFunctional S P Φ =
          2 * S.sum (fun y => (umouBooleanEvenHalfSum two_n P y - Φ y) ^ 2) := by
    intro Φ hΦ_even
    unfold umouFenchelFredholmFunctional
    have h_half_lin :
        S.sum (fun y => P y * (4 * Φ y - 1)) =
          S.sum (fun y => (P y * (4 * Φ y - 1) + P (two_n - y) * (4 * Φ y - 1)) / 2) := by
      have h_split :
          S.sum (fun y => (P y * (4 * Φ y - 1) + P (two_n - y) * (4 * Φ y - 1)) / 2) =
            (S.sum (fun y => P y * (4 * Φ y - 1)) +
             S.sum (fun y => P (two_n - y) * (4 * Φ y - 1))) / 2 := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_div]
      rw [h_split, h_refl_sum Φ hΦ_even]
      ring
    rw [h_half_lin, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro y hy
    have ha : P y = 0 ∨ P y = 1 := hBool y hy
    have hb : P (two_n - y) = 0 ∨ P (two_n - y) = 1 := hBool (two_n - y) (hRefl y hy).2
    have h_id := (h_pt (P y) (P (two_n - y)) (Φ y) ha hb).2
    unfold umouBooleanEvenHalfSum
    linarith
  have h_rem_Ψ := h_core Ψ hEven
  have h_le : umouFenchelFredholmFunctional S P Ψ ≤ S.sum (fun y => P y * P (two_n - y)) := by
    have h_sq_nonneg :
        0 ≤ 2 * S.sum (fun y => (umouBooleanEvenHalfSum two_n P y - Ψ y) ^ 2) := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg ?_)
      intro y _hy; exact sq_nonneg _
    linarith
  have h_pplus_even :
      ∀ y ∈ S, umouBooleanEvenHalfSum two_n P (two_n - y) = umouBooleanEvenHalfSum two_n P y := by
    intro y hy
    unfold umouBooleanEvenHalfSum
    rw [Nat.sub_sub_self (hRefl y hy).1]
    ring
  have h_sat :
      umouFenchelFredholmFunctional S P (umouBooleanEvenHalfSum two_n P) =
        S.sum (fun y => P y * P (two_n - y)) := by
    have h_rem_0 := h_core (umouBooleanEvenHalfSum two_n P) h_pplus_even
    have h_zero_sum :
        S.sum (fun y => (umouBooleanEvenHalfSum two_n P y - umouBooleanEvenHalfSum two_n P y) ^ 2) = 0 := by
      refine Finset.sum_eq_zero (fun _ _ => by ring)
    rw [h_zero_sum, mul_zero] at h_rem_0
    linarith
  have h_extract :
      0 < umouFenchelFredholmFunctional S P Ψ →
        ∃ y ∈ S, P y = 1 ∧ P (two_n - y) = 1 := by
    intro h_pos
    have h_sum_pos : 0 < S.sum (fun y => P y * P (two_n - y)) := lt_of_lt_of_le h_pos h_le
    by_contra h_none
    have h_all_zero : ∀ y ∈ S, P y * P (two_n - y) = 0 := by
      intro y hy
      have ha : P y = 0 ∨ P y = 1 := hBool y hy
      have hb : P (two_n - y) = 0 ∨ P (two_n - y) = 1 := hBool (two_n - y) (hRefl y hy).2
      rcases ha with h0 | h1
      · rw [h0, zero_mul]
      · rcases hb with h0' | h1'
        · rw [h0', mul_zero]
        · exfalso; exact h_none ⟨y, hy, h1, h1'⟩
    have h_sum_zero : S.sum (fun y => P y * P (two_n - y)) = 0 :=
      Finset.sum_eq_zero h_all_zero
    linarith
  exact ⟨h_rem_Ψ, h_le, h_sat, h_extract⟩

/-! ## Section 2: Variational Gradient Parity Activation Threshold Chain & Odd Siegel-Zero Saturation Witness (`BM69.2`) -/

/-- **`BM69.2` (`umou_variational_gradient_parity_threshold_and_siegel_saturation`)**:
    1. Pure BV (`L₀ ≥ 43944 / 10000`, `0 < uw₈ ≤ 44917 / 10000`): `2 * L₀ / uw₈ > 19566 / 10000`;
    2. Lichtman (`L₀ ≥ 44775 / 10000`, `0 < uw₈ ≤ 44917 / 10000`): `2 * L₀ / uw₈ > 19936 / 10000`
       and `2 - 2 * L₀ / uw₈ < 64 / 10000`;
    3. Whenever `0 < uw` and `ρ_q < 2 * L₀ / uw`, `0 < - 4 * ρ_q + 8 * (L₀ / uw)` (with strictly
       positive optimal ray increment), while odd Siegel-zero parity saturation `ρ_q = 2` under
       `0 < uw` and `L₀ < uw` yields `- 4 * 2 + 8 * (L₀ / uw) < 0`. -/
theorem umou_variational_gradient_parity_threshold_and_siegel_saturation :
    (∀ (L₀ uw₈ : ℝ),
      (43944 / 10000 : ℝ) ≤ L₀ →
      0 < uw₈ →
      uw₈ ≤ (44917 / 10000 : ℝ) →
      (19566 / 10000 : ℝ) < 2 * L₀ / uw₈) ∧
    (∀ (L₀ uw₈ : ℝ),
      (44775 / 10000 : ℝ) ≤ L₀ →
      0 < uw₈ →
      uw₈ ≤ (44917 / 10000 : ℝ) →
      (19936 / 10000 : ℝ) < 2 * L₀ / uw₈ ∧
      2 - 2 * L₀ / uw₈ < (64 / 10000 : ℝ)) ∧
    (∀ (L₀ uw ρ_q : ℝ),
      0 < uw →
      ρ_q < 2 * L₀ / uw →
      0 < - 4 * ρ_q + 8 * (L₀ / uw) ∧
      ∀ (q_norm : ℝ), 0 < q_norm →
        let t_opt : ℝ := (- 4 * ρ_q + 8 * (L₀ / uw)) / (4 * q_norm)
        0 < t_opt * (- 4 * ρ_q + 8 * (L₀ / uw)) - 2 * q_norm * t_opt ^ 2) ∧
    (∀ (L₀ uw : ℝ),
      0 < uw →
      L₀ < uw →
      - 4 * (2 : ℝ) + 8 * (L₀ / uw) < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L₀ uw₈ hL huw_pos huw_le
    rw [lt_div_iff₀ huw_pos]
    have h1 : (19566 / 10000 : ℝ) * uw₈ ≤ (19566 / 10000 : ℝ) * (44917 / 10000 : ℝ) := by
      nlinarith
    have h2 : (19566 / 10000 : ℝ) * (44917 / 10000 : ℝ) < 2 * (43944 / 10000 : ℝ) := by
      norm_num
    linarith
  · intro L₀ uw₈ hL huw_pos huw_le
    have h_thresh : (19936 / 10000 : ℝ) < 2 * L₀ / uw₈ := by
      rw [lt_div_iff₀ huw_pos]
      have h1 : (19936 / 10000 : ℝ) * uw₈ ≤ (19936 / 10000 : ℝ) * (44917 / 10000 : ℝ) := by
        nlinarith
      have h2 : (19936 / 10000 : ℝ) * (44917 / 10000 : ℝ) < 2 * (44775 / 10000 : ℝ) := by
        norm_num
      linarith
    refine ⟨h_thresh, ?_⟩
    linarith
  · intro L₀ uw ρ_q _huw_pos hρ
    have hρ_assoc : ρ_q < 2 * (L₀ / uw) := by
      rwa [← mul_div_assoc]
    have h_grad : 0 < - 4 * ρ_q + 8 * (L₀ / uw) := by
      linarith
    refine ⟨h_grad, ?_⟩
    intro q_norm hq_pos
    dsimp only
    set g : ℝ := - 4 * ρ_q + 8 * (L₀ / uw)
    have h_eq :
        (g / (4 * q_norm)) * g - 2 * q_norm * (g / (4 * q_norm)) ^ 2 = g ^ 2 / (8 * q_norm) := by
      have hq_ne : q_norm ≠ 0 := ne_of_gt hq_pos
      field_simp [hq_ne]
      ring
    rw [h_eq]
    exact div_pos (sq_pos_of_pos h_grad) (by linarith)
  · intro L₀ uw huw_pos hL_lt
    have h_div_lt : L₀ / uw < 1 := (div_lt_one huw_pos).mpr hL_lt
    linarith

/-! ## Section 3: Finite-Field `PGL₂(𝔽_q)` Additive–Multiplicative Bi-Involution Self-Adjointness, Discriminant Self-Collision Equivalence & Second-Order Trace Contraction (`BM69.3`) -/

/-- Standard Euclidean inner product on `ℝ^(ZMod q)`. -/
def umouZModInner {q : ℕ} [NeZero q] (u v : ZMod q → ℝ) : ℝ :=
  Finset.univ.sum (fun b : ZMod q => u b * v b)

/-- Standard Euclidean squared norm `‖v‖₂² = ∑_{b ∈ 𝔽_q} v(b)²` on `ℝ^(ZMod q)`. -/
def umouZModNormSq {q : ℕ} [NeZero q] (v : ZMod q → ℝ) : ℝ :=
  Finset.univ.sum (fun b : ZMod q => (v b) ^ 2)

/-- Standard Kronecker basis vector `e_x(b) = 1_{b = x}` on `ZMod q`. -/
def umouZModBasis {q : ℕ} (x : ZMod q) (b : ZMod q) : ℝ :=
  if b = x then 1 else 0

/-- Reflection-odd subspace predicate `V_odd(q)` anchored at shift residue `a₀ ≡ 2n (mod q)`:
    pinned to zero at `0` and `a₀`, and skew-symmetric under `b ↦ a₀ - b`. -/
def umouIsReflectionOdd {q : ℕ} (a₀ : ZMod q) (v : ZMod q → ℝ) : Prop :=
  v 0 = 0 ∧ v a₀ = 0 ∧ ∀ b : ZMod q, v (a₀ - b) = - v b

/-- Orthogonal projection `P_odd` onto `V_odd(q)`:
    `projOdd a₀ v b = 0` for `b ∈ {0, a₀}`, and `(v b - v (a₀ - b)) / 2` otherwise. -/
noncomputable def umouProjOdd {q : ℕ} (a₀ : ZMod q) (v : ZMod q → ℝ) (b : ZMod q) : ℝ :=
  if b = 0 ∨ b = a₀ then 0 else (v b - v (a₀ - b)) / 2

/-- Multiplicative Kloosterman hyperbola dilation involution on `ℝ^(ZMod q)`:
    `kloosInv a₀ c v b = 0` at `b = 0`, and `v (a₀ * c⁻¹ * b⁻¹)` on `(ZMod q)ˣ`. -/
noncomputable def umouKloosInv {q : ℕ} (a₀ c : ZMod q) (v : ZMod q → ℝ) (b : ZMod q) : ℝ :=
  if b = 0 then 0 else v (a₀ * c⁻¹ * b⁻¹)

/-- Compressed additive–multiplicative bi-involution operator `K_odd(c) = P_odd ∘ K_c ∘ P_odd` on `ℝ^(ZMod q)`. -/
noncomputable def umouKOdd {q : ℕ} (a₀ c : ZMod q) (v : ZMod q → ℝ) : ZMod q → ℝ :=
  umouProjOdd a₀ (umouKloosInv a₀ c (umouProjOdd a₀ v))

/-- Genuine operator trace of `T²` in the standard orthonormal basis `{e_x | x ∈ ZMod q}`:
    `Tr(T²) := ∑_{x ∈ ZMod q} ⟨e_x, T (T e_x)⟩`. -/
def umouOperatorTraceSq {q : ℕ} [NeZero q] (T : (ZMod q → ℝ) → (ZMod q → ℝ)) : ℝ :=
  Finset.univ.sum (fun x : ZMod q => umouZModInner (umouZModBasis x) (T (T (umouZModBasis x))))

/-- Elementary finite-field root bound: over `ZMod q` (`q` prime), any quadratic equation
    `A * x ^ 2 + B * x + C = 0` with `A ≠ 0` has at most `2` roots in any `Finset (ZMod q)`. -/
lemma umou_zmod_quadratic_roots_card_le_two
    {q : ℕ} [Fact (Nat.Prime q)]
    (A B C : ZMod q) (hA : A ≠ 0) (S : Finset (ZMod q))
    (hRoots : ∀ x ∈ S, A * x ^ 2 + B * x + C = 0) :
    S.card ≤ 2 := by
  by_cases h_le1 : S.card ≤ 1
  · omega
  · have h_gt1 : 1 < S.card := Nat.lt_of_not_ge h_le1
    obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := Finset.one_lt_card.mp h_gt1
    have h1 : A * x₁ ^ 2 + B * x₁ + C = 0 := hRoots x₁ hx₁
    have h2 : A * x₂ ^ 2 + B * x₂ + C = 0 := hRoots x₂ hx₂
    have h_diff12 : (x₂ - x₁) * (A * (x₂ + x₁) + B) = 0 := by
      calc (x₂ - x₁) * (A * (x₂ + x₁) + B)
          = (A * x₂ ^ 2 + B * x₂ + C) - (A * x₁ ^ 2 + B * x₁ + C) := by ring
        _ = 0 - 0 := by rw [h2, h1]
        _ = 0 := sub_self 0
    have h_sub_ne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx₁₂)
    have hB : A * (x₂ + x₁) + B = 0 := (mul_eq_zero.mp h_diff12).resolve_left h_sub_ne
    have h_sub_pair : S ⊆ ({x₁, x₂} : Finset (ZMod q)) := by
      intro x hx
      have hx_eq : A * x ^ 2 + B * x + C = 0 := hRoots x hx
      have h_fact : A * ((x - x₁) * (x - x₂)) = 0 := by
        calc A * ((x - x₁) * (x - x₂))
            = (A * x ^ 2 + B * x + C) - (A * x₁ ^ 2 + B * x₁ + C) -
              (x - x₁) * (A * (x₂ + x₁) + B) := by ring
          _ = 0 - 0 - (x - x₁) * 0 := by rw [hx_eq, h1, hB]
          _ = 0 := by ring
      have h_prod : (x - x₁) * (x - x₂) = 0 := (mul_eq_zero.mp h_fact).resolve_left hA
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases mul_eq_zero.mp h_prod with h_x1 | h_x2
      · exact Or.inl (sub_eq_zero.mp h_x1)
      · exact Or.inr (sub_eq_zero.mp h_x2)
    exact le_trans (Finset.card_le_card h_sub_pair) (Finset.card_le_two)

/-- In `ZMod q` with `3 ≤ q`, `(2 : ZMod q) ≠ 0`. -/
lemma umou_zmod_two_ne_zero {q : ℕ} [NeZero q] (hq : 3 ≤ q) : (2 : ZMod q) ≠ 0 := by
  intro h2
  have hcast : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h2
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- In `ZMod q` with `5 ≤ q`, `(4 : ZMod q) ≠ 0`. -/
lemma umou_zmod_four_ne_zero {q : ℕ} [NeZero q] (hq : 5 ≤ q) : (4 : ZMod q) ≠ 0 := by
  intro h4
  have hcast : ((4 : ℕ) : ZMod q) = 0 := by exact_mod_cast h4
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- Boundary equivalence under `b ↦ a₀ - b`: `a₀ - b = 0 ∨ a₀ - b = a₀ ↔ b = 0 ∨ b = a₀`. -/
lemma umou_zmod_refl_boundary_iff {q : ℕ} (a₀ b : ZMod q) :
    (a₀ - b = 0 ∨ a₀ - b = a₀) ↔ (b = 0 ∨ b = a₀) := by
  constructor
  · intro h
    rcases h with h1 | h2
    · exact Or.inr (sub_eq_zero.mp h1).symm
    · refine Or.inl ?_
      have h0 : - b = 0 := by
        calc - b = (a₀ - b) - a₀ := by ring
          _ = a₀ - a₀ := by rw [h2]
          _ = 0 := sub_self a₀
      exact neg_eq_zero.mp h0
  · intro h
    rcases h with hb0 | hba
    · rw [hb0]; exact Or.inr (sub_zero a₀)
    · rw [hba]; exact Or.inl (sub_self a₀)

/-- Core algebraic & inner-product properties of `umouProjOdd`. -/
lemma umou_projOdd_properties {q : ℕ} [NeZero q] (a₀ : ZMod q) :
    (∀ v : ZMod q → ℝ, umouIsReflectionOdd a₀ (umouProjOdd a₀ v)) ∧
    (∀ v : ZMod q → ℝ, umouIsReflectionOdd a₀ v → ∀ b : ZMod q, umouProjOdd a₀ v b = v b) ∧
    (∀ (v : ZMod q → ℝ) (b : ZMod q), umouProjOdd a₀ (umouProjOdd a₀ v) b = umouProjOdd a₀ v b) ∧
    (∀ (u v : ZMod q → ℝ), umouZModInner u (umouProjOdd a₀ v) = umouZModInner (umouProjOdd a₀ u) v) := by
  have h_is_odd : ∀ v : ZMod q → ℝ, umouIsReflectionOdd a₀ (umouProjOdd a₀ v) := by
    intro v
    refine ⟨?_, ?_, ?_⟩
    · unfold umouProjOdd
      simp only [true_or, ↓reduceIte]
    · unfold umouProjOdd
      simp only [or_true, ↓reduceIte]
    · intro b
      unfold umouProjOdd
      have h_sub : a₀ - (a₀ - b) = b := by ring
      rw [h_sub]
      simp only [umou_zmod_refl_boundary_iff a₀ b]
      by_cases hb : b = 0 ∨ b = a₀
      · simp only [hb, ↓reduceIte, neg_zero]
      · simp only [hb, ↓reduceIte]
        ring
  have h_fix : ∀ v : ZMod q → ℝ, umouIsReflectionOdd a₀ v → ∀ b : ZMod q, umouProjOdd a₀ v b = v b := by
    intro v hv b
    unfold umouProjOdd
    by_cases hb : b = 0 ∨ b = a₀
    · simp only [hb, ↓reduceIte]
      rcases hb with hb0 | hba
      · rw [hb0]; exact hv.1.symm
      · rw [hba]; exact hv.2.1.symm
    · simp only [hb, ↓reduceIte]
      rw [hv.2.2 b]
      ring
  have h_idem : ∀ (v : ZMod q → ℝ) (b : ZMod q), umouProjOdd a₀ (umouProjOdd a₀ v) b = umouProjOdd a₀ v b := by
    intro v b
    exact h_fix (umouProjOdd a₀ v) (h_is_odd v) b
  have h_sa : ∀ (u v : ZMod q → ℝ),
      umouZModInner u (umouProjOdd a₀ v) = umouZModInner (umouProjOdd a₀ u) v := by
    intro u v
    unfold umouZModInner
    let ind : ZMod q → ℝ := fun b => if b = 0 ∨ b = a₀ then 0 else 1
    have h_ind_sym : ∀ b : ZMod q, ind (a₀ - b) = ind b := by
      intro b
      dsimp only [ind]
      simp only [umou_zmod_refl_boundary_iff a₀ b]
    have h_lhs :
        Finset.univ.sum (fun b : ZMod q => u b * umouProjOdd a₀ v b) =
          (Finset.univ.sum (fun b : ZMod q => ind b * u b * v b) -
           Finset.univ.sum (fun b : ZMod q => ind b * u b * v (a₀ - b))) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro b _hb
      unfold umouProjOdd
      dsimp only [ind]
      by_cases hb : b = 0 ∨ b = a₀ <;> simp only [hb, ↓reduceIte] <;> ring
    have h_rhs :
        Finset.univ.sum (fun b : ZMod q => umouProjOdd a₀ u b * v b) =
          (Finset.univ.sum (fun b : ZMod q => ind b * u b * v b) -
           Finset.univ.sum (fun b : ZMod q => ind b * u (a₀ - b) * v b)) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro b _hb
      unfold umouProjOdd
      dsimp only [ind]
      by_cases hb : b = 0 ∨ b = a₀ <;> simp only [hb, ↓reduceIte] <;> ring
    have h_swap :
        Finset.univ.sum (fun b : ZMod q => ind b * u b * v (a₀ - b)) =
          Finset.univ.sum (fun b : ZMod q => ind b * u (a₀ - b) * v b) := by
      refine Finset.sum_bij' (fun b _ => a₀ - b) (fun b _ => a₀ - b) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _; exact Finset.mem_univ _
      · intro _ _; ring
      · intro _ _; ring
      · intro b _
        rw [h_ind_sym b]
        have h_sub : a₀ - (a₀ - b) = b := by ring
        rw [h_sub]
    rw [h_lhs, h_rhs, h_swap]
  exact ⟨h_is_odd, h_fix, h_idem, h_sa⟩

/-- Pythagorean projection identity for `umouProjOdd`:
    `‖v‖₂² = ‖P_odd v‖₂² + ‖v - P_odd v‖₂²`. -/
lemma umou_projOdd_pythagoras {q : ℕ} [NeZero q] (a₀ : ZMod q) (v : ZMod q → ℝ) :
    umouZModNormSq v =
      umouZModNormSq (umouProjOdd a₀ v) + umouZModNormSq (fun b => v b - umouProjOdd a₀ v b) := by
  have ⟨_h_odd, _h_fix, h_idem, h_sa⟩ := umou_projOdd_properties (q := q) a₀
  have h_inner_eq : umouZModInner v (umouProjOdd a₀ v) = umouZModNormSq (umouProjOdd a₀ v) := by
    have h1 : umouProjOdd a₀ (umouProjOdd a₀ v) = umouProjOdd a₀ v := funext (h_idem v)
    calc umouZModInner v (umouProjOdd a₀ v)
        = umouZModInner v (umouProjOdd a₀ (umouProjOdd a₀ v)) := by rw [h1]
      _ = umouZModInner (umouProjOdd a₀ v) (umouProjOdd a₀ v) := h_sa v (umouProjOdd a₀ v)
      _ = umouZModNormSq (umouProjOdd a₀ v) := by
          unfold umouZModInner umouZModNormSq
          refine Finset.sum_congr rfl (fun _ _ => by ring)
  have h_expand :
      umouZModNormSq (fun b => v b - umouProjOdd a₀ v b) =
        umouZModNormSq v - 2 * umouZModInner v (umouProjOdd a₀ v) +
          umouZModNormSq (umouProjOdd a₀ v) := by
    unfold umouZModNormSq umouZModInner
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun _ _ => by ring)
  rw [h_expand, h_inner_eq]
  ring

/-- Core involution, self-adjointness, and zero-pinned isometry properties of `umouKloosInv`. -/
lemma umou_kloosInv_properties
    {q : ℕ} [Fact (Nat.Prime q)] (a₀ c : ZMod q) (ha₀ : a₀ ≠ 0) (hc : c ≠ 0) :
    (∀ (v : ZMod q → ℝ) (b : ZMod q),
      umouKloosInv a₀ c (umouKloosInv a₀ c v) b = if b = 0 then 0 else v b) ∧
    (∀ (u v : ZMod q → ℝ),
      umouZModInner u (umouKloosInv a₀ c v) = umouZModInner (umouKloosInv a₀ c u) v) ∧
    (∀ (v : ZMod q → ℝ), v 0 = 0 → umouZModNormSq (umouKloosInv a₀ c v) = umouZModNormSq v) := by
  have hc_inv : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hac_ne : a₀ * c⁻¹ ≠ 0 := mul_ne_zero ha₀ hc_inv
  have h_invol_pt : ∀ b : ZMod q, b ≠ 0 → a₀ * c⁻¹ * (a₀ * c⁻¹ * b⁻¹)⁻¹ = b := by
    intro b _hb
    rw [mul_inv, inv_inv]
    calc a₀ * c⁻¹ * ((a₀ * c⁻¹)⁻¹ * b)
        = (a₀ * c⁻¹ * (a₀ * c⁻¹)⁻¹) * b := by ring
      _ = 1 * b := by rw [mul_inv_cancel₀ hac_ne]
      _ = b := one_mul b
  have h_invol :
      ∀ (v : ZMod q → ℝ) (b : ZMod q),
        umouKloosInv a₀ c (umouKloosInv a₀ c v) b = if b = 0 then 0 else v b := by
    intro v b
    unfold umouKloosInv
    by_cases hb : b = 0
    · simp only [hb, ↓reduceIte]
    · have h_img_ne : a₀ * c⁻¹ * b⁻¹ ≠ 0 := mul_ne_zero hac_ne (inv_ne_zero hb)
      simp only [hb, h_img_ne, ↓reduceIte]
      rw [h_invol_pt b hb]
  let φ : ZMod q → ZMod q := fun b => if b = 0 then 0 else a₀ * c⁻¹ * b⁻¹
  have hφ_invol : ∀ b : ZMod q, φ (φ b) = b := by
    intro b
    dsimp only [φ]
    by_cases hb : b = 0
    · simp only [hb, ↓reduceIte]
    · have h_img_ne : a₀ * c⁻¹ * b⁻¹ ≠ 0 := mul_ne_zero hac_ne (inv_ne_zero hb)
      simp only [hb, h_img_ne, ↓reduceIte]
      exact h_invol_pt b hb
  have h_sa :
      ∀ (u v : ZMod q → ℝ),
        umouZModInner u (umouKloosInv a₀ c v) = umouZModInner (umouKloosInv a₀ c u) v := by
    intro u v
    unfold umouZModInner
    refine Finset.sum_bij' (fun b _ => φ b) (fun b _ => φ b) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _; exact Finset.mem_univ _
    · intro b _; exact hφ_invol b
    · intro b _; exact hφ_invol b
    · intro b _
      unfold umouKloosInv
      dsimp only [φ]
      by_cases hb : b = 0
      · simp only [hb, ↓reduceIte, mul_zero, zero_mul]
      · have h_img_ne : a₀ * c⁻¹ * b⁻¹ ≠ 0 := mul_ne_zero hac_ne (inv_ne_zero hb)
        simp only [hb, h_img_ne, ↓reduceIte]
        rw [h_invol_pt b hb]
  have h_isom :
      ∀ (v : ZMod q → ℝ), v 0 = 0 → umouZModNormSq (umouKloosInv a₀ c v) = umouZModNormSq v := by
    intro v hv0
    have h_sq_eq : umouZModNormSq (umouKloosInv a₀ c v) =
        umouZModInner (umouKloosInv a₀ c v) (umouKloosInv a₀ c v) := by
      unfold umouZModNormSq umouZModInner
      refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h_sq_eq, h_sa]
    unfold umouZModInner umouZModNormSq
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [h_invol v b]
    by_cases hb : b = 0
    · simp only [hb, ↓reduceIte, hv0]; ring
    · simp only [hb, ↓reduceIte]; ring
  exact ⟨h_invol, h_sa, h_isom⟩

/-- **`BM69.3` (`umou_pgl2_bi_involution_self_adjoint_discriminant_and_trace_bound`)**:
    For every prime `q ≥ 5` (`[Fact (Nat.Prime q)]`, `hq : 5 ≤ q`) and nonzero parameters
    `a₀, c : ZMod q` (`ha₀ : a₀ ≠ 0`, `hc : c ≠ 0`):
    1. **`umouProjOdd` Orthogonal Projection Laws**:
       `umouIsReflectionOdd a₀ (umouProjOdd a₀ v)`, idempotence, and Euclidean self-adjointness;
    2. **`umouKloosInv` & `umouKOdd` Bi-Involution Self-Adjointness**:
       Involution on `(ZMod q)ˣ`, zero-pinned isometry, Euclidean self-adjointness of `umouKOdd a₀ c`,
       and trace identity `umouOperatorTraceSq (umouKOdd a₀ c) = ∑ x : ZMod q, umouZModNormSq (umouKOdd a₀ c (umouZModBasis x))`;
    3. **Discriminant Self-Collision Equivalence (`c = 1`)**:
       For all `b : ZMod q` with `b ≠ 0` and `b ≠ a₀`:
       `(a₀ * b⁻¹ + a₀ * (a₀ - b)⁻¹ = a₀ ↔ b ^ 2 - a₀ * b + a₀ = 0) ∧
        (b ^ 2 - a₀ * b + a₀ = 0 ↔ (2 * b - a₀) ^ 2 = a₀ * (a₀ - 4))`;
    4. **Universal Second-Order Trace Contraction**:
       `4 * umouOperatorTraceSq (umouKOdd a₀ c) ≤ (q : ℝ) - 1`
       (and whenever `7 ≤ q`, `2 * umouOperatorTraceSq (umouKOdd a₀ c) ≤ ((q : ℝ) - 1) / 2 ∧ ((q : ℝ) - 1) / 2 < (q : ℝ) - 3`). -/
theorem umou_pgl2_bi_involution_self_adjoint_discriminant_and_trace_bound
    {q : ℕ} [Fact (Nat.Prime q)] (hq : 5 ≤ q)
    (a₀ c : ZMod q) (ha₀ : a₀ ≠ 0) (hc : c ≠ 0) :
    ((∀ v : ZMod q → ℝ, umouIsReflectionOdd a₀ (umouProjOdd a₀ v)) ∧
     (∀ (v : ZMod q → ℝ) (b : ZMod q), umouProjOdd a₀ (umouProjOdd a₀ v) b = umouProjOdd a₀ v b) ∧
     (∀ (u v : ZMod q → ℝ), umouZModInner u (umouProjOdd a₀ v) = umouZModInner (umouProjOdd a₀ u) v)) ∧
    ((∀ (v : ZMod q → ℝ) (b : ZMod q),
        umouKloosInv a₀ c (umouKloosInv a₀ c v) b = if b = 0 then 0 else v b) ∧
     (∀ (v : ZMod q → ℝ), v 0 = 0 → umouZModNormSq (umouKloosInv a₀ c v) = umouZModNormSq v) ∧
     (∀ (u v : ZMod q → ℝ), umouZModInner u (umouKOdd a₀ c v) = umouZModInner (umouKOdd a₀ c u) v) ∧
     (umouOperatorTraceSq (umouKOdd a₀ c) =
        Finset.univ.sum (fun x : ZMod q => umouZModNormSq (umouKOdd a₀ c (umouZModBasis x))))) ∧
    (∀ b : ZMod q, b ≠ 0 → b ≠ a₀ →
      (a₀ * b⁻¹ + a₀ * (a₀ - b)⁻¹ = a₀ ↔ b ^ 2 - a₀ * b + a₀ = 0) ∧
      (b ^ 2 - a₀ * b + a₀ = 0 ↔ (2 * b - a₀) ^ 2 = a₀ * (a₀ - 4))) ∧
    (4 * umouOperatorTraceSq (umouKOdd a₀ c) ≤ (q : ℝ) - 1 ∧
     (7 ≤ q →
      2 * umouOperatorTraceSq (umouKOdd a₀ c) ≤ ((q : ℝ) - 1) / 2 ∧
      ((q : ℝ) - 1) / 2 < (q : ℝ) - 3)) := by
  have ⟨h_p_odd, _h_p_fix, h_p_idem, h_p_sa⟩ := umou_projOdd_properties (q := q) a₀
  have ⟨h_k_inv, h_k_sa, h_k_isom⟩ := umou_kloosInv_properties (q := q) a₀ c ha₀ hc
  have h_kodd_sa :
      ∀ (u v : ZMod q → ℝ),
        umouZModInner u (umouKOdd a₀ c v) = umouZModInner (umouKOdd a₀ c u) v := by
    intro u v
    unfold umouKOdd
    rw [h_p_sa, h_k_sa, h_p_sa]
  have h_trace_eq :
      umouOperatorTraceSq (umouKOdd a₀ c) =
        Finset.univ.sum (fun x : ZMod q => umouZModNormSq (umouKOdd a₀ c (umouZModBasis x))) := by
    unfold umouOperatorTraceSq
    refine Finset.sum_congr rfl ?_
    intro x _hx
    rw [h_kodd_sa (umouZModBasis x) (umouKOdd a₀ c (umouZModBasis x))]
    unfold umouZModInner umouZModNormSq
    refine Finset.sum_congr rfl (fun _ _ => by ring)
  have h_disc_clean :
      ∀ b : ZMod q, b ≠ 0 → b ≠ a₀ →
        (a₀ * b⁻¹ + a₀ * (a₀ - b)⁻¹ = a₀ ↔ b ^ 2 - a₀ * b + a₀ = 0) ∧
        (b ^ 2 - a₀ * b + a₀ = 0 ↔ (2 * b - a₀) ^ 2 = a₀ * (a₀ - 4)) := by
    intro b hb0 hba
    have h_sub_ne : a₀ - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hba)
    have h_den_ne : b * (a₀ - b) ≠ 0 := mul_ne_zero hb0 h_sub_ne
    have h4_ne : (4 : ZMod q) ≠ 0 := umou_zmod_four_ne_zero hq
    have h_clear :
        (b * (a₀ - b)) * (a₀ * b⁻¹ + a₀ * (a₀ - b)⁻¹) = a₀ * a₀ := by
      calc (b * (a₀ - b)) * (a₀ * b⁻¹ + a₀ * (a₀ - b)⁻¹)
          = a₀ * ((b * b⁻¹) * (a₀ - b) + b * ((a₀ - b) * (a₀ - b)⁻¹)) := by ring
        _ = a₀ * (1 * (a₀ - b) + b * 1) := by rw [mul_inv_cancel₀ hb0, mul_inv_cancel₀ h_sub_ne]
        _ = a₀ * a₀ := by ring
    constructor
    · constructor
      · intro h_coll
        have h1 : (b * (a₀ - b)) * a₀ = a₀ * a₀ := by
          rw [← h_clear, h_coll]
        have h2 : b * (a₀ - b) = a₀ := mul_right_cancel₀ ha₀ h1
        calc b ^ 2 - a₀ * b + a₀
            = a₀ - b * (a₀ - b) := by ring
          _ = a₀ - a₀ := by rw [h2]
          _ = 0 := sub_self a₀
      · intro h_quad
        have h2 : b * (a₀ - b) = a₀ := by
          calc b * (a₀ - b)
              = a₀ - (b ^ 2 - a₀ * b + a₀) := by ring
            _ = a₀ - 0 := by rw [h_quad]
            _ = a₀ := sub_zero a₀
        refine mul_left_cancel₀ h_den_ne ?_
        rw [h_clear, h2]
    · constructor
      · intro h_quad
        calc (2 * b - a₀) ^ 2
            = 4 * (b ^ 2 - a₀ * b + a₀) + a₀ * (a₀ - 4) := by ring
          _ = 4 * 0 + a₀ * (a₀ - 4) := by rw [h_quad]
          _ = a₀ * (a₀ - 4) := by ring
      · intro h_sq
        have h_four : 4 * (b ^ 2 - a₀ * b + a₀) = 0 := by
          calc 4 * (b ^ 2 - a₀ * b + a₀)
              = (2 * b - a₀) ^ 2 - a₀ * (a₀ - 4) := by ring
            _ = 0 := sub_eq_zero.mpr h_sq
        exact (mul_eq_zero.mp h_four).resolve_left h4_ne
  have h_trace_bound : 4 * umouOperatorTraceSq (umouKOdd a₀ c) ≤ (q : ℝ) - 1 := by
    rw [h_trace_eq, Finset.mul_sum]
    have h2_ne : (2 : ZMod q) ≠ 0 := umou_zmod_two_ne_zero (by omega)
    let b_mid : ZMod q := 2⁻¹ * a₀
    have hb_mid_double : 2 * b_mid = a₀ := by
      dsimp only [b_mid]
      rw [← mul_assoc, mul_inv_cancel₀ h2_ne, one_mul]
    have hb_mid_refl : a₀ - b_mid = b_mid := by
      calc a₀ - b_mid = 2 * b_mid - b_mid := by rw [hb_mid_double]
        _ = b_mid := by ring
    have h_0_ne_a0 : (0 : ZMod q) ≠ a₀ := Ne.symm ha₀
    have h_0_ne_mid : (0 : ZMod q) ≠ b_mid := by
      intro h_eq
      apply ha₀
      rw [← hb_mid_double, ← h_eq, mul_zero]
    have h_a0_ne_mid : a₀ ≠ b_mid := by
      intro h_eq
      apply ha₀
      have h_dbl : 2 * a₀ = a₀ := by
        calc 2 * a₀ = 2 * b_mid := by rw [h_eq]
          _ = a₀ := hb_mid_double
      calc a₀ = 2 * a₀ - a₀ := by ring
        _ = a₀ - a₀ := by rw [h_dbl]
        _ = 0 := sub_self a₀
    have h_proj_basis_norm :
        ∀ y : ZMod q, umouZModNormSq (umouProjOdd a₀ (umouZModBasis y)) ≤ 1 / 2 := by
      intro y
      unfold umouZModNormSq
      by_cases hy_deg : y = 0 ∨ y = a₀ ∨ a₀ - y = y
      · have h_zero_fn : ∀ b : ZMod q, umouProjOdd a₀ (umouZModBasis y) b = 0 := by
          intro b
          unfold umouProjOdd umouZModBasis
          by_cases hb : b = 0 ∨ b = a₀
          · simp only [hb, ↓reduceIte]
          · simp only [hb, ↓reduceIte]
            rcases hy_deg with hy0 | hya | hy_mid
            · rw [hy0]
              have hb0 : b ≠ 0 := fun h => hb (Or.inl h)
              have h_sub_a0 : a₀ - b ≠ 0 := fun h => hb (Or.inr (sub_eq_zero.mp h).symm)
              simp only [hb0, h_sub_a0, ↓reduceIte]
              ring
            · rw [hya]
              have hba : b ≠ a₀ := fun h => hb (Or.inr h)
              have h_sub0 : a₀ - b ≠ a₀ := by
                intro h
                apply hb
                refine Or.inl ?_
                have hneg : - b = 0 := by
                  calc - b = (a₀ - b) - a₀ := by ring
                    _ = a₀ - a₀ := by rw [h]
                    _ = 0 := sub_self a₀
                exact neg_eq_zero.mp hneg
              simp only [hba, h_sub0, ↓reduceIte]
              ring
            · by_cases hby : b = y
              · rw [hby, hy_mid]
                simp only [↓reduceIte]
                ring
              · have h_sub_ne : a₀ - b ≠ y := by
                  intro h_eq
                  apply hby
                  calc b = a₀ - (a₀ - b) := by ring
                    _ = a₀ - y := by rw [h_eq]
                    _ = y := hy_mid
                simp only [hby, h_sub_ne, ↓reduceIte]
                ring
        have h_sum0 : Finset.univ.sum (fun b : ZMod q => (umouProjOdd a₀ (umouZModBasis y) b) ^ 2) = 0 :=
          Finset.sum_eq_zero (fun b _ => by rw [h_zero_fn b]; ring)
        rw [h_sum0]
        norm_num
      · have hy0 : y ≠ 0 := fun h => hy_deg (Or.inl h)
        have hya : y ≠ a₀ := fun h => hy_deg (Or.inr (Or.inl h))
        have hy_neq_sym : a₀ - y ≠ y := fun h => hy_deg (Or.inr (Or.inr h))
        have h_pair_sub : ({y, a₀ - y} : Finset (ZMod q)) ⊆ Finset.univ := Finset.subset_univ _
        have h_outside :
            ∀ b ∈ (Finset.univ : Finset (ZMod q)), b ∉ ({y, a₀ - y} : Finset (ZMod q)) →
              (umouProjOdd a₀ (umouZModBasis y) b) ^ 2 = 0 := by
          intro b _hb hb_not
          rw [Finset.mem_insert, Finset.mem_singleton] at hb_not
          have hby : b ≠ y := fun h => hb_not (Or.inl h)
          have hb_sym : a₀ - b ≠ y := by
            intro h
            apply hb_not
            refine Or.inr ?_
            calc b = a₀ - (a₀ - b) := by ring
              _ = a₀ - y := by rw [h]
          unfold umouProjOdd umouZModBasis
          by_cases hb0a : b = 0 ∨ b = a₀
          · simp only [hb0a, ↓reduceIte]; ring
          · simp only [hb0a, hby, hb_sym, ↓reduceIte]; ring
        rw [← Finset.sum_subset h_pair_sub h_outside]
        rw [Finset.sum_pair hy_neq_sym.symm]
        have h_val_y : (umouProjOdd a₀ (umouZModBasis y) y) ^ 2 = 1 / 4 := by
          unfold umouProjOdd umouZModBasis
          have h_not : ¬ (y = 0 ∨ y = a₀) := fun h => h.elim hy0 hya
          simp only [h_not, hy_neq_sym, ↓reduceIte]
          ring
        have h_val_sym : (umouProjOdd a₀ (umouZModBasis y) (a₀ - y)) ^ 2 = 1 / 4 := by
          have h_odd_y := (h_p_odd (umouZModBasis y)).2.2 y
          rw [h_odd_y, neg_sq, h_val_y]
        rw [h_val_y, h_val_sym]
        norm_num
    have h_proj_basis_orth :
        ∀ y₁ y₂ : ZMod q, y₁ ≠ y₂ → y₁ + y₂ ≠ a₀ →
          umouZModInner (umouProjOdd a₀ (umouZModBasis y₁)) (umouProjOdd a₀ (umouZModBasis y₂)) = 0 := by
      intro y₁ y₂ h_ne h_sum_ne
      rw [h_p_sa]
      have h_pe_idem :
          umouProjOdd a₀ (umouProjOdd a₀ (umouZModBasis y₁)) =
            umouProjOdd a₀ (umouZModBasis y₁) :=
        funext (h_p_idem (umouZModBasis y₁))
      rw [h_pe_idem]
      have h_eval_y2 :
          umouZModInner (umouProjOdd a₀ (umouZModBasis y₁)) (umouZModBasis y₂) =
            umouProjOdd a₀ (umouZModBasis y₁) y₂ := by
        unfold umouZModInner umouZModBasis
        rw [Finset.sum_eq_single y₂]
        · simp only [↓reduceIte, mul_one]
        · intro b _hb hby2
          simp only [hby2, ↓reduceIte, mul_zero]
        · intro h_not
          exact absurd (Finset.mem_univ y₂) h_not
      rw [h_eval_y2]
      unfold umouProjOdd umouZModBasis
      by_cases hy2 : y₂ = 0 ∨ y₂ = a₀
      · simp only [hy2, ↓reduceIte]
      · have hy2_ne_y1 : y₂ ≠ y₁ := Ne.symm h_ne
        have h_sub_ne_y1 : a₀ - y₂ ≠ y₁ := by
          intro h_eq
          apply h_sum_ne
          calc y₁ + y₂ = (a₀ - y₂) + y₂ := by rw [← h_eq]
            _ = a₀ := by ring
        simp only [hy2, hy2_ne_y1, h_sub_ne_y1, ↓reduceIte]
        ring
    let D : Finset (ZMod q) := {0, a₀, b_mid}
    have hD_card : D.card = 3 := by
      dsimp only [D]
      have h0_notin : (0 : ZMod q) ∉ ({a₀, b_mid} : Finset (ZMod q)) := by
        rw [Finset.mem_insert, Finset.mem_singleton]
        intro h
        exact h.elim h_0_ne_a0 h_0_ne_mid
      rw [Finset.card_insert_of_notMem h0_notin, Finset.card_pair h_a0_ne_mid]
    let U3 : Finset (ZMod q) := Finset.univ \ D
    have hU3_card : U3.card = q - 3 := by
      dsimp only [U3]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, ZMod.card q, hD_card]
    have hD_zero : ∀ x ∈ D, 4 * umouZModNormSq (umouKOdd a₀ c (umouZModBasis x)) = 0 := by
      intro x hx
      have h_p_zero : ∀ b : ZMod q, umouProjOdd a₀ (umouZModBasis x) b = 0 := by
        intro b
        unfold umouProjOdd umouZModBasis
        by_cases hb : b = 0 ∨ b = a₀
        · simp only [hb, ↓reduceIte]
        · simp only [hb, ↓reduceIte]
          dsimp only [D] at hx
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx0 | hxa | hxm
          · rw [hx0]
            have hb0 : b ≠ 0 := fun h => hb (Or.inl h)
            have h_sub0 : a₀ - b ≠ 0 := fun h => hb (Or.inr (sub_eq_zero.mp h).symm)
            simp only [hb0, h_sub0, ↓reduceIte]; ring
          · rw [hxa]
            have hba : b ≠ a₀ := fun h => hb (Or.inr h)
            have h_suba : a₀ - b ≠ a₀ := by
              intro h; apply hb; refine Or.inl ?_
              have hneg : - b = 0 := by
                calc - b = (a₀ - b) - a₀ := by ring
                  _ = a₀ - a₀ := by rw [h]
                  _ = 0 := sub_self a₀
              exact neg_eq_zero.mp hneg
            simp only [hba, h_suba, ↓reduceIte]; ring
          · rw [hxm]
            by_cases hbm : b = b_mid
            · rw [hbm, hb_mid_refl]; simp only [↓reduceIte]; ring
            · have h_subm : a₀ - b ≠ b_mid := by
                intro h; apply hbm
                calc b = a₀ - (a₀ - b) := by ring
                  _ = a₀ - b_mid := by rw [h]
                  _ = b_mid := hb_mid_refl
              simp only [hbm, h_subm, ↓reduceIte]; ring
      have h_kodd_zero : ∀ b : ZMod q, umouKOdd a₀ c (umouZModBasis x) b = 0 := by
        intro b
        unfold umouKOdd
        have h_peq : umouProjOdd a₀ (umouZModBasis x) = fun _ => 0 := funext h_p_zero
        rw [h_peq]
        have h_keq : umouKloosInv a₀ c (fun _ => 0) = fun _ => 0 := by
          funext z; unfold umouKloosInv; by_cases hz : z = 0 <;> simp only [hz, ↓reduceIte]
        rw [h_keq]
        unfold umouProjOdd
        by_cases hb : b = 0 ∨ b = a₀
        · simp only [hb, ↓reduceIte]
        · simp only [hb, ↓reduceIte]; ring
      unfold umouZModNormSq
      have h_s0 : Finset.univ.sum (fun b : ZMod q => (umouKOdd a₀ c (umouZModBasis x) b) ^ 2) = 0 :=
        Finset.sum_eq_zero (fun b _ => by rw [h_kodd_zero b]; ring)
      rw [h_s0, mul_zero]
    let γ : ZMod q → ZMod q := fun y => a₀ * c⁻¹ * y⁻¹
    have hc_inv : c⁻¹ ≠ 0 := inv_ne_zero hc
    have hac_ne : a₀ * c⁻¹ ≠ 0 := mul_ne_zero ha₀ hc_inv
    have h_kodd_U3 :
        ∀ x ∈ U3, ∀ b : ZMod q,
          umouKOdd a₀ c (umouZModBasis x) b =
            (umouProjOdd a₀ (umouZModBasis (γ x)) b -
             umouProjOdd a₀ (umouZModBasis (γ (a₀ - x))) b) / 2 := by
      intro x hx b
      dsimp only [U3, D] at hx
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
      have hx0 : x ≠ 0 := fun h => hx.2 (Or.inl h)
      have hxa : x ≠ a₀ := fun h => hx.2 (Or.inr (Or.inl h))
      have h_sub_ne0 : a₀ - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxa)
      have h_sub_nea : a₀ - x ≠ a₀ := by
        intro h
        apply hx0
        have hneg : - x = 0 := by
          calc - x = (a₀ - x) - a₀ := by ring
            _ = a₀ - a₀ := by rw [h]
            _ = 0 := sub_self a₀
        exact neg_eq_zero.mp hneg
      have h_pe_x :
          ∀ z : ZMod q,
            umouProjOdd a₀ (umouZModBasis x) z =
              (umouZModBasis x z - umouZModBasis (a₀ - x) z) / 2 := by
        intro z
        unfold umouProjOdd umouZModBasis
        by_cases hz : z = 0 ∨ z = a₀
        · simp only [hz, ↓reduceIte]
          rcases hz with hz0 | hza
          · rw [hz0]; simp only [hx0.symm, h_sub_ne0.symm, ↓reduceIte]; ring
          · rw [hza]; simp only [hxa.symm, h_sub_nea.symm, ↓reduceIte]; ring
        · simp only [hz, ↓reduceIte]
          have h_iff_sym : (a₀ - z = x) ↔ (z = a₀ - x) := ⟨fun h => by
              calc z = a₀ - (a₀ - z) := by ring
                _ = a₀ - x := by rw [h],
            fun h => by
              calc a₀ - z = a₀ - (a₀ - x) := by rw [h]
                _ = x := by ring⟩
          simp only [h_iff_sym]
      have h_ke_x :
          ∀ z : ZMod q,
            umouKloosInv a₀ c (umouProjOdd a₀ (umouZModBasis x)) z =
              (umouZModBasis (γ x) z - umouZModBasis (γ (a₀ - x)) z) / 2 := by
        intro z
        unfold umouKloosInv
        have h_gx_ne0 : γ x ≠ 0 := mul_ne_zero hac_ne (inv_ne_zero hx0)
        have h_gs_ne0 : γ (a₀ - x) ≠ 0 := mul_ne_zero hac_ne (inv_ne_zero h_sub_ne0)
        by_cases hz : z = 0
        · rw [hz]
          simp only [↓reduceIte]
          unfold umouZModBasis
          simp only [h_gx_ne0.symm, h_gs_ne0.symm, ↓reduceIte]
          ring
        · simp only [hz, ↓reduceIte]
          rw [h_pe_x (a₀ * c⁻¹ * z⁻¹)]
          unfold umouZModBasis
          have h_inv_iff : ∀ y : ZMod q, (a₀ * c⁻¹ * z⁻¹ = y) ↔ (z = γ y) := by
            intro y
            dsimp only [γ]
            refine ⟨?_, ?_⟩
            · intro h_eq
              calc z = 1 * z := (one_mul z).symm
                _ = ((a₀ * c⁻¹) * (a₀ * c⁻¹)⁻¹) * z := by rw [mul_inv_cancel₀ hac_ne]
                _ = a₀ * c⁻¹ * ((a₀ * c⁻¹)⁻¹ * z) := by ring
                _ = a₀ * c⁻¹ * (a₀ * c⁻¹ * z⁻¹)⁻¹ := by rw [mul_inv (a₀ * c⁻¹) z⁻¹, inv_inv]
                _ = a₀ * c⁻¹ * y⁻¹ := by rw [h_eq]
            · intro h_eq
              rw [h_eq, mul_inv, inv_inv]
              calc a₀ * c⁻¹ * ((a₀ * c⁻¹)⁻¹ * y)
                  = (a₀ * c⁻¹ * (a₀ * c⁻¹)⁻¹) * y := by ring
                _ = 1 * y := by rw [mul_inv_cancel₀ hac_ne]
                _ = y := one_mul y
          simp only [h_inv_iff x, h_inv_iff (a₀ - x)]
      unfold umouKOdd
      have h_fn_eq :
          umouKloosInv a₀ c (umouProjOdd a₀ (umouZModBasis x)) =
            fun z => (umouZModBasis (γ x) z - umouZModBasis (γ (a₀ - x)) z) / 2 :=
        funext h_ke_x
      rw [h_fn_eq]
      unfold umouProjOdd
      by_cases hb : b = 0 ∨ b = a₀ <;> simp only [hb, ↓reduceIte] <;> ring
    let S_coll : Finset (ZMod q) := U3.filter (fun x => c * x ^ 2 - c * a₀ * x + a₀ = 0)
    have hS_coll_card : S_coll.card ≤ 2 := by
      refine umou_zmod_quadratic_roots_card_le_two c (- (c * a₀)) a₀ hc S_coll ?_
      intro x hx
      have h_f := (Finset.mem_filter.mp hx).2
      calc c * x ^ 2 + - (c * a₀) * x + a₀
          = c * x ^ 2 - c * a₀ * x + a₀ := by ring
        _ = 0 := h_f
    have h_bound_coll : ∀ x ∈ S_coll, 4 * umouZModNormSq (umouKOdd a₀ c (umouZModBasis x)) ≤ 2 := by
      intro x hx
      have hxU3 : x ∈ U3 := (Finset.mem_filter.mp hx).1
      have h_pointwise :
          ∀ b : ZMod q,
            4 * (umouKOdd a₀ c (umouZModBasis x) b) ^ 2 ≤
              2 * ((umouProjOdd a₀ (umouZModBasis (γ x)) b) ^ 2 +
                   (umouProjOdd a₀ (umouZModBasis (γ (a₀ - x))) b) ^ 2) := by
        intro b
        rw [h_kodd_U3 x hxU3 b]
        have h_sq := sq_nonneg (umouProjOdd a₀ (umouZModBasis (γ x)) b +
                               umouProjOdd a₀ (umouZModBasis (γ (a₀ - x))) b)
        linarith
      unfold umouZModNormSq
      rw [Finset.mul_sum]
      have h_sum_le := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => h_pointwise b)
      have h_rhs_split :
          Finset.univ.sum (fun b : ZMod q =>
            2 * ((umouProjOdd a₀ (umouZModBasis (γ x)) b) ^ 2 +
                 (umouProjOdd a₀ (umouZModBasis (γ (a₀ - x))) b) ^ 2)) =
            2 * (umouZModNormSq (umouProjOdd a₀ (umouZModBasis (γ x))) +
                 umouZModNormSq (umouProjOdd a₀ (umouZModBasis (γ (a₀ - x))))) := by
        unfold umouZModNormSq
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have h1 := h_proj_basis_norm (γ x)
      have h2 := h_proj_basis_norm (γ (a₀ - x))
      linarith
    have h_bound_noncoll :
        ∀ x ∈ U3 \ S_coll, 4 * umouZModNormSq (umouKOdd a₀ c (umouZModBasis x)) ≤ 1 := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_filter] at hx
      have hxU3 : x ∈ U3 := hx.1
      have h_not_quad : c * x ^ 2 - c * a₀ * x + a₀ ≠ 0 := fun hq0 => hx.2 ⟨hxU3, hq0⟩
      dsimp only [U3, D] at hxU3
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxU3
      have hx0 : x ≠ 0 := fun h => hxU3.2 (Or.inl h)
      have hxa : x ≠ a₀ := fun h => hxU3.2 (Or.inr (Or.inl h))
      have hxm : x ≠ b_mid := fun h => hxU3.2 (Or.inr (Or.inr h))
      have h_sub_ne0 : a₀ - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxa)
      have h_g_ne : γ x ≠ γ (a₀ - x) := by
        intro h_eq
        dsimp only [γ] at h_eq
        have h_inv_eq : x⁻¹ = (a₀ - x)⁻¹ := mul_left_cancel₀ hac_ne h_eq
        have hx_eq : x = a₀ - x := inv_injective h_inv_eq
        apply hxm
        have h2x : 2 * x = a₀ := by
          calc 2 * x = x + x := two_mul x
            _ = x + (a₀ - x) := by congr 1
            _ = a₀ := by ring
        calc x = 2⁻¹ * (2 * x) := by rw [← mul_assoc, inv_mul_cancel₀ h2_ne, one_mul]
          _ = 2⁻¹ * a₀ := by rw [h2x]
          _ = b_mid := rfl
      have h_g_sum_ne : γ x + γ (a₀ - x) ≠ a₀ := by
        intro h_sum
        apply h_not_quad
        dsimp only [γ] at h_sum
        have h_clear :
            (c * x * (a₀ - x)) * (a₀ * c⁻¹ * x⁻¹ + a₀ * c⁻¹ * (a₀ - x)⁻¹) = a₀ * a₀ := by
          calc (c * x * (a₀ - x)) * (a₀ * c⁻¹ * x⁻¹ + a₀ * c⁻¹ * (a₀ - x)⁻¹)
              = a₀ * ((c * c⁻¹) * ((x * x⁻¹) * (a₀ - x) + x * ((a₀ - x) * (a₀ - x)⁻¹))) := by ring
            _ = a₀ * (1 * (1 * (a₀ - x) + x * 1)) := by
                rw [mul_inv_cancel₀ hc, mul_inv_cancel₀ hx0, mul_inv_cancel₀ h_sub_ne0]
            _ = a₀ * a₀ := by ring
        have h1 : (c * x * (a₀ - x)) * a₀ = a₀ * a₀ := by
          rw [← h_clear, h_sum]
        have h2 : c * x * (a₀ - x) = a₀ := mul_right_cancel₀ ha₀ h1
        calc c * x ^ 2 - c * a₀ * x + a₀
            = a₀ - c * x * (a₀ - x) := by ring
          _ = a₀ - a₀ := by rw [h2]
          _ = 0 := sub_self a₀
      have h_orth := h_proj_basis_orth (γ x) (γ (a₀ - x)) h_g_ne h_g_sum_ne
      have h_norm_expand :
          4 * umouZModNormSq (umouKOdd a₀ c (umouZModBasis x)) =
            umouZModNormSq (umouProjOdd a₀ (umouZModBasis (γ x))) +
            umouZModNormSq (umouProjOdd a₀ (umouZModBasis (γ (a₀ - x)))) -
            2 * umouZModInner (umouProjOdd a₀ (umouZModBasis (γ x)))
                  (umouProjOdd a₀ (umouZModBasis (γ (a₀ - x)))) := by
        unfold umouZModNormSq umouZModInner
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [h_kodd_U3 x hx.1 b]
        ring
      rw [h_norm_expand, h_orth]
      have h1 := h_proj_basis_norm (γ x)
      have h2 := h_proj_basis_norm (γ (a₀ - x))
      linarith
    let f_tr : ZMod q → ℝ := fun x => 4 * umouZModNormSq (umouKOdd a₀ c (umouZModBasis x))
    have h_univ_split : Finset.univ.sum f_tr = U3.sum f_tr + D.sum f_tr := by
      dsimp only [U3]
      exact (Finset.sum_sdiff (Finset.subset_univ D)).symm
    have hD_sum0 : D.sum f_tr = 0 := Finset.sum_eq_zero hD_zero
    have hS_sub : S_coll ⊆ U3 := Finset.filter_subset _ U3
    have hU3_split : U3.sum f_tr = (U3 \ S_coll).sum f_tr + S_coll.sum f_tr :=
      (Finset.sum_sdiff hS_sub).symm
    have h_sum1 : (U3 \ S_coll).sum f_tr ≤ ((U3 \ S_coll).card : ℝ) * 1 := by
      have h := Finset.sum_le_sum h_bound_noncoll
      rw [Finset.sum_const, nsmul_eq_mul] at h
      exact h
    have h_sum2 : S_coll.sum f_tr ≤ (S_coll.card : ℝ) * 2 := by
      have h := Finset.sum_le_sum h_bound_coll
      rw [Finset.sum_const, nsmul_eq_mul] at h
      exact h
    have h_card_add : (U3 \ S_coll).card + S_coll.card = q - 3 := by
      rw [Finset.card_sdiff_add_card_eq_card hS_sub, hU3_card]
    have h_card_real : ((U3 \ S_coll).card : ℝ) + (S_coll.card : ℝ) = (q : ℝ) - 3 := by
      have h_nat : ((U3 \ S_coll).card + S_coll.card : ℕ) = q - 3 := h_card_add
      have h_cast : (((U3 \ S_coll).card + S_coll.card : ℕ) : ℝ) = ((q - 3 : ℕ) : ℝ) :=
        congrArg Nat.cast h_nat
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_ofNat] at h_cast
      exact h_cast
    have hS_real : (S_coll.card : ℝ) ≤ 2 := by exact_mod_cast hS_coll_card
    calc Finset.univ.sum f_tr
        = (U3 \ S_coll).sum f_tr + S_coll.sum f_tr := by
            rw [h_univ_split, hD_sum0, add_zero, hU3_split]
      _ ≤ ((U3 \ S_coll).card : ℝ) * 1 + (S_coll.card : ℝ) * 2 := add_le_add h_sum1 h_sum2
      _ = (((U3 \ S_coll).card : ℝ) + (S_coll.card : ℝ)) + (S_coll.card : ℝ) := by ring
      _ = ((q : ℝ) - 3) + (S_coll.card : ℝ) := by rw [h_card_real]
      _ ≤ ((q : ℝ) - 3) + 2 := by linarith
      _ = (q : ℝ) - 1 := by ring
  refine ⟨⟨h_p_odd, h_p_idem, h_p_sa⟩, ⟨h_k_inv, h_k_isom, h_kodd_sa, h_trace_eq⟩, h_disc_clean, ⟨h_trace_bound, ?_⟩⟩
  intro hq7
  have hq7_real : (7 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq7
  constructor <;> linarith

/-! ## Section 4: Two-Generator `C = {1, 2}` Hecke Operator Closed-Orbit Unit Eigenvalue 100% Complete Annihilation (`BM69.4`) -/

/-- Two-generator (`C = {1, 2}`) reflection-odd Hecke dilation average on `ℝ^(ZMod q)`:
    `heckeOdd2 a₀ v = (K_odd(1) v + K_odd(2) v) / 2`. -/
noncomputable def umouHeckeOdd2 {q : ℕ} (a₀ : ZMod q) (v : ZMod q → ℝ) (b : ZMod q) : ℝ :=
  (umouKOdd a₀ 1 v b + umouKOdd a₀ 2 v b) / 2

/-- **`{2x, 1 - x}` Strong-Induction Generation Lemma on `ZMod q`**:
    Any subset/predicate `Z : ZMod q → Prop` containing `0` and `1` and closed under doubling
    `x ↦ 2 * x` and reflection `x ↦ 1 - x` equals all of `ZMod q`! -/
lemma umou_zmod_double_and_one_sub_generates_all
    {q : ℕ} [Fact (Nat.Prime q)] (_hq : 3 ≤ q)
    (Z : ZMod q → Prop)
    (h0 : Z 0) (h1 : Z 1)
    (h2 : ∀ x : ZMod q, Z x → Z (2 * x))
    (hSym : ∀ x : ZMod q, Z x → Z (1 - x)) :
    ∀ x : ZMod q, Z x := by
  have h_nat : ∀ n : ℕ, Z (n : ZMod q) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        simpa using h0
      · by_cases hn1 : n = 1
        · subst hn1
          simpa using h1
        · by_cases h_even : n % 2 = 0
          · let m : ℕ := n / 2
            have hm_lt : m < n := by omega
            have h2m : 2 * m = n := by omega
            have hmZ : Z (m : ZMod q) := ih m hm_lt
            have h2mZ : Z (2 * (m : ZMod q)) := h2 (m : ZMod q) hmZ
            have h_cast : ((n : ℕ) : ZMod q) = 2 * (m : ZMod q) := by
              rw [← h2m, Nat.cast_mul, Nat.cast_ofNat]
            rwa [h_cast]
          · let m : ℕ := n / 2
            have hm1_lt : m + 1 < n := by omega
            have h2m1 : 2 * m + 1 = n := by omega
            have hm1Z : Z ((m + 1 : ℕ) : ZMod q) := ih (m + 1) hm1_lt
            have h_step1 : Z (1 - ((m + 1 : ℕ) : ZMod q)) := hSym _ hm1Z
            have h_step2 : Z (2 * (1 - ((m + 1 : ℕ) : ZMod q))) := h2 _ h_step1
            have h_step3 : Z (1 - 2 * (1 - ((m + 1 : ℕ) : ZMod q))) := hSym _ h_step2
            have h_cast : ((n : ℕ) : ZMod q) = 1 - 2 * (1 - ((m + 1 : ℕ) : ZMod q)) := by
              rw [← h2m1]
              push_cast
              ring
            rwa [h_cast]
  intro x
  rw [← ZMod.natCast_zmod_val x]
  exact h_nat x.val

/-- **`BM69.4` (`umou_two_generator_hecke_closed_orbit_unit_eigenvalue_annihilation`)**:
    1. `{2x, 1 - x}` Full-Field Generation (`3 ≤ q`);
    2. Two-Generator `C = {1, 2}` Hecke Contraction & Unit-Eigenvalue Complete Annihilation (`5 ≤ q`):
       `umouZModNormSq (umouHeckeOdd2 a₀ v) ≤ umouZModNormSq v`, and
       `umouZModNormSq (umouHeckeOdd2 a₀ v) = umouZModNormSq v → ∀ b : ZMod q, v b = 0`
       (covering both `λ = +1` and `λ = -1` unit eigenvalues and certifying strict norm contraction
       for every nonzero `v ∈ V_odd(q)`). -/
theorem umou_two_generator_hecke_closed_orbit_unit_eigenvalue_annihilation :
    (∀ {q : ℕ} [Fact (Nat.Prime q)], 3 ≤ q →
      ∀ (Z : ZMod q → Prop),
        Z 0 → Z 1 →
        (∀ x : ZMod q, Z x → Z (2 * x)) →
        (∀ x : ZMod q, Z x → Z (1 - x)) →
        ∀ x : ZMod q, Z x) ∧
    (∀ {q : ℕ} [Fact (Nat.Prime q)], 5 ≤ q →
      ∀ (a₀ : ZMod q), a₀ ≠ 0 →
      ∀ (v : ZMod q → ℝ), umouIsReflectionOdd a₀ v →
        umouIsReflectionOdd a₀ (umouHeckeOdd2 a₀ v) ∧
        umouZModNormSq (umouHeckeOdd2 a₀ v) ≤ umouZModNormSq v ∧
        (umouZModNormSq (umouHeckeOdd2 a₀ v) = umouZModNormSq v → ∀ b : ZMod q, v b = 0) ∧
        ((∀ b : ZMod q, umouHeckeOdd2 a₀ v b = v b) → ∀ b : ZMod q, v b = 0) ∧
        ((∀ b : ZMod q, umouHeckeOdd2 a₀ v b = - v b) → ∀ b : ZMod q, v b = 0) ∧
        ((∃ b : ZMod q, v b ≠ 0) → umouZModNormSq (umouHeckeOdd2 a₀ v) < umouZModNormSq v)) := by
  refine ⟨fun hq Z h0 h1 h2 hSym => umou_zmod_double_and_one_sub_generates_all hq Z h0 h1 h2 hSym, ?_⟩
  intro q _hq_prime hq5 a₀ ha₀ v hv
  have h1_ne : (1 : ZMod q) ≠ 0 := one_ne_zero
  have h2_ne : (2 : ZMod q) ≠ 0 := umou_zmod_two_ne_zero (by omega)
  have ⟨h_p_odd, h_p_fix, _h_p_idem, _h_p_sa⟩ := umou_projOdd_properties (q := q) a₀
  have ⟨_h_k1_inv, _h_k1_sa, h_k1_isom⟩ := umou_kloosInv_properties (q := q) a₀ 1 ha₀ h1_ne
  have ⟨_h_k2_inv, _h_k2_sa, h_k2_isom⟩ := umou_kloosInv_properties (q := q) a₀ 2 ha₀ h2_ne
  have h_hecke_odd : umouIsReflectionOdd a₀ (umouHeckeOdd2 a₀ v) := by
    have ho1 := h_p_odd (umouKloosInv a₀ 1 (umouProjOdd a₀ v))
    have ho2 := h_p_odd (umouKloosInv a₀ 2 (umouProjOdd a₀ v))
    refine ⟨?_, ?_, ?_⟩
    · unfold umouHeckeOdd2 umouKOdd; rw [ho1.1, ho2.1]; ring
    · unfold umouHeckeOdd2 umouKOdd; rw [ho1.2.1, ho2.2.1]; ring
    · intro b; unfold umouHeckeOdd2 umouKOdd; rw [ho1.2.2 b, ho2.2.2 b]; ring
  have h_pv_eq : umouProjOdd a₀ v = v := funext (h_p_fix v hv)
  let w₁ : ZMod q → ℝ := umouKloosInv a₀ 1 v
  let w₂ : ZMod q → ℝ := umouKloosInv a₀ 2 v
  have h_k1_eq : umouKOdd a₀ 1 v = umouProjOdd a₀ w₁ := by
    unfold umouKOdd; rw [h_pv_eq]
  have h_k2_eq : umouKOdd a₀ 2 v = umouProjOdd a₀ w₂ := by
    unfold umouKOdd; rw [h_pv_eq]
  have hw₁_norm : umouZModNormSq w₁ = umouZModNormSq v := h_k1_isom v hv.1
  have hw₂_norm : umouZModNormSq w₂ = umouZModNormSq v := h_k2_isom v hv.1
  have h_pyth1 : umouZModNormSq v =
      umouZModNormSq (umouProjOdd a₀ w₁) + umouZModNormSq (fun b => w₁ b - umouProjOdd a₀ w₁ b) := by
    rw [← hw₁_norm]; exact umou_projOdd_pythagoras a₀ w₁
  have h_pyth2 : umouZModNormSq v =
      umouZModNormSq (umouProjOdd a₀ w₂) + umouZModNormSq (fun b => w₂ b - umouProjOdd a₀ w₂ b) := by
    rw [← hw₂_norm]; exact umou_projOdd_pythagoras a₀ w₂
  have h_deficit :
      umouZModNormSq v - umouZModNormSq (umouHeckeOdd2 a₀ v) =
        umouZModNormSq (fun b => (umouProjOdd a₀ w₁ b - umouProjOdd a₀ w₂ b) / 2) +
        (umouZModNormSq (fun b => w₁ b - umouProjOdd a₀ w₁ b) +
         umouZModNormSq (fun b => w₂ b - umouProjOdd a₀ w₂ b)) / 2 := by
    have h_para :
        umouZModNormSq (umouHeckeOdd2 a₀ v) +
          umouZModNormSq (fun b => (umouProjOdd a₀ w₁ b - umouProjOdd a₀ w₂ b) / 2) =
          (umouZModNormSq (umouProjOdd a₀ w₁) + umouZModNormSq (umouProjOdd a₀ w₂)) / 2 := by
      unfold umouZModNormSq umouHeckeOdd2
      rw [h_k1_eq, h_k2_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun _ _ => by ring)
    linarith
  have h_norm_nonneg : ∀ u : ZMod q → ℝ, 0 ≤ umouZModNormSq u := by
    intro u
    unfold umouZModNormSq
    exact Finset.sum_nonneg (fun b _ => sq_nonneg (u b))
  have h_norm_eq_zero : ∀ u : ZMod q → ℝ, umouZModNormSq u = 0 → ∀ b : ZMod q, u b = 0 := by
    intro u hu0 b
    unfold umouZModNormSq at hu0
    have h_all0 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg (u z))).mp hu0
    exact sq_eq_zero_iff.mp (h_all0 b (Finset.mem_univ b))
  have h_le : umouZModNormSq (umouHeckeOdd2 a₀ v) ≤ umouZModNormSq v := by
    have h1 := h_norm_nonneg (fun b => (umouProjOdd a₀ w₁ b - umouProjOdd a₀ w₂ b) / 2)
    have h2 := h_norm_nonneg (fun b => w₁ b - umouProjOdd a₀ w₁ b)
    have h3 := h_norm_nonneg (fun b => w₂ b - umouProjOdd a₀ w₂ b)
    linarith
  have h_annihilate :
      umouZModNormSq (umouHeckeOdd2 a₀ v) = umouZModNormSq v → ∀ b : ZMod q, v b = 0 := by
    intro h_eq_norm
    have h1_nn := h_norm_nonneg (fun b => (umouProjOdd a₀ w₁ b - umouProjOdd a₀ w₂ b) / 2)
    have h2_nn := h_norm_nonneg (fun b => w₁ b - umouProjOdd a₀ w₁ b)
    have h3_nn := h_norm_nonneg (fun b => w₂ b - umouProjOdd a₀ w₂ b)
    have h_diff0 : umouZModNormSq (fun b => (umouProjOdd a₀ w₁ b - umouProjOdd a₀ w₂ b) / 2) = 0 := by
      linarith
    have h_r1_0 : umouZModNormSq (fun b => w₁ b - umouProjOdd a₀ w₁ b) = 0 := by
      linarith
    have h_r2_0 : umouZModNormSq (fun b => w₂ b - umouProjOdd a₀ w₂ b) = 0 := by
      linarith
    have h_pw1 : ∀ b : ZMod q, w₁ b = umouProjOdd a₀ w₁ b := by
      intro b; have hz := h_norm_eq_zero _ h_r1_0 b; linarith
    have h_pw2 : ∀ b : ZMod q, w₂ b = umouProjOdd a₀ w₂ b := by
      intro b; have hz := h_norm_eq_zero _ h_r2_0 b; linarith
    have h_p12 : ∀ b : ZMod q, umouProjOdd a₀ w₁ b = umouProjOdd a₀ w₂ b := by
      intro b; have hz := h_norm_eq_zero _ h_diff0 b; linarith
    have h_w12 : ∀ b : ZMod q, w₁ b = w₂ b := by
      intro b; rw [h_pw1 b, h_p12 b, ← h_pw2 b]
    let Z : ZMod q → Prop := fun x => v (a₀ * x) = 0
    have hZ_all : ∀ x : ZMod q, Z x := by
      refine umou_zmod_double_and_one_sub_generates_all (by omega) Z ?_ ?_ ?_ ?_
      · dsimp only [Z]; rw [mul_zero]; exact hv.1
      · dsimp only [Z]; rw [mul_one]; exact hv.2.1
      · intro x hx
        dsimp only [Z] at hx ⊢
        by_cases hx0 : x = 0
        · subst hx0; rw [mul_zero, mul_zero]; exact hv.1
        · let b : ZMod q := 2⁻¹ * x⁻¹
          have hb_ne : b ≠ 0 := mul_ne_zero (inv_ne_zero h2_ne) (inv_ne_zero hx0)
          have hw_eq := h_w12 b
          dsimp only [w₁, w₂, umouKloosInv] at hw_eq
          simp only [hb_ne, ↓reduceIte] at hw_eq
          have h_arg1 : a₀ * (1 : ZMod q)⁻¹ * b⁻¹ = a₀ * (2 * x) := by
            dsimp only [b]
            rw [inv_one, mul_one, mul_inv, inv_inv, inv_inv]
          have h_arg2 : a₀ * (2 : ZMod q)⁻¹ * b⁻¹ = a₀ * x := by
            dsimp only [b]
            rw [mul_inv, inv_inv, inv_inv]
            calc a₀ * 2⁻¹ * (2 * x) = a₀ * (2⁻¹ * 2) * x := by ring
              _ = a₀ * 1 * x := by rw [inv_mul_cancel₀ h2_ne]
              _ = a₀ * x := by ring
          rw [h_arg1, h_arg2] at hw_eq
          exact hw_eq.trans hx
      · intro x hx
        dsimp only [Z] at hx ⊢
        have h_sub : a₀ * (1 - x) = a₀ - a₀ * x := by ring
        rw [h_sub, hv.2.2 (a₀ * x), hx, neg_zero]
    intro b
    have hb_eq : b = a₀ * (a₀⁻¹ * b) := by
      rw [← mul_assoc, mul_inv_cancel₀ ha₀, one_mul]
    rw [hb_eq]
    exact hZ_all (a₀⁻¹ * b)
  have h_eig_pos : (∀ b : ZMod q, umouHeckeOdd2 a₀ v b = v b) → ∀ b : ZMod q, v b = 0 := by
    intro h_fix_all
    apply h_annihilate
    have h_fn : umouHeckeOdd2 a₀ v = v := funext h_fix_all
    rw [h_fn]
  have h_eig_neg : (∀ b : ZMod q, umouHeckeOdd2 a₀ v b = - v b) → ∀ b : ZMod q, v b = 0 := by
    intro h_neg_all
    apply h_annihilate
    unfold umouZModNormSq
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [h_neg_all b, neg_sq]
  have h_strict :
      (∃ b : ZMod q, v b ≠ 0) → umouZModNormSq (umouHeckeOdd2 a₀ v) < umouZModNormSq v := by
    intro ⟨b, hb_ne⟩
    refine lt_of_le_of_ne h_le ?_
    intro h_eq
    exact hb_ne (h_annihilate h_eq b)
  exact ⟨h_hecke_odd, h_le, h_annihilate, h_eig_pos, h_eig_neg, h_strict⟩

/-! ## Section 5: Multi-Generator Cross-Collision Four-Point Bound, `K = 8, q ≥ 29` Rational RMS Spectral Collapse & Honest Conditional Intertwining Finale Bridge (`BM69.5`) -/

/-- Active non-boundary hyperbolic domain `U(a₀) = ZMod q \ {0, a₀}`. -/
def umouHyperbolicActiveDomain {q : ℕ} [Fintype (ZMod q)] [DecidableEq (ZMod q)]
    (a₀ : ZMod q) : Finset (ZMod q) :=
  Finset.univ.filter (fun y : ZMod q => y ≠ 0 ∧ y ≠ a₀)

/-- Channel 1 cross-collision set: `a₀ * c₁⁻¹ * y⁻¹ = a₀ * c₂⁻¹ * y⁻¹`. -/
def umouCrossColl1 {q : ℕ} [Fintype (ZMod q)] [DecidableEq (ZMod q)]
    (a₀ c₁ c₂ : ZMod q) : Finset (ZMod q) :=
  (umouHyperbolicActiveDomain a₀).filter (fun y => a₀ * c₁⁻¹ * y⁻¹ = a₀ * c₂⁻¹ * y⁻¹)

/-- Channel 2 cross-collision set: `a₀ * c₁⁻¹ * y⁻¹ = a₀ * c₂⁻¹ * (a₀ - y)⁻¹`. -/
def umouCrossColl2 {q : ℕ} [Fintype (ZMod q)] [DecidableEq (ZMod q)]
    (a₀ c₁ c₂ : ZMod q) : Finset (ZMod q) :=
  (umouHyperbolicActiveDomain a₀).filter (fun y => a₀ * c₁⁻¹ * y⁻¹ = a₀ * c₂⁻¹ * (a₀ - y)⁻¹)

/-- Channel 3 cross-collision set: `a₀ * c₁⁻¹ * y⁻¹ + a₀ * c₂⁻¹ * y⁻¹ = a₀`. -/
def umouCrossColl3 {q : ℕ} [Fintype (ZMod q)] [DecidableEq (ZMod q)]
    (a₀ c₁ c₂ : ZMod q) : Finset (ZMod q) :=
  (umouHyperbolicActiveDomain a₀).filter (fun y => a₀ * c₁⁻¹ * y⁻¹ + a₀ * c₂⁻¹ * y⁻¹ = a₀)

/-- Channel 4 cross-collision set: `a₀ * c₁⁻¹ * y⁻¹ + a₀ * c₂⁻¹ * (a₀ - y)⁻¹ = a₀`. -/
def umouCrossColl4 {q : ℕ} [Fintype (ZMod q)] [DecidableEq (ZMod q)]
    (a₀ c₁ c₂ : ZMod q) : Finset (ZMod q) :=
  (umouHyperbolicActiveDomain a₀).filter (fun y => a₀ * c₁⁻¹ * y⁻¹ + a₀ * c₂⁻¹ * (a₀ - y)⁻¹ = a₀)

/-- **Open Multiplicative-to-Residue Reflection-Odd Intertwining Covariance Hypothesis**:
    Explicitly separates the unconditionally proved finite-field `PGL₂(𝔽_q)` Hecke spectral collapse
    on `V_odd(q)` (`BM69.3`–`BM69.5(a,b)`) from the open arithmetic intertwining covariance premise
    transferring reflection oddness from `y₂ = c · u · w` to factor residue-class vectors so as to
    produce a `J_{2n}`-even test weight `Ψ` with `0 < J_FF(S̃(n, ⌊(2n)^{1/3}⌋), 1_{Prime}, Ψ)`
    across all `2n ≥ 10000`. -/
def UmouProductToResidueOddIntertwiningHypothesis : Prop :=
  ∀ n : ℕ, 10000 ≤ 2 * n →
    let z : ℕ := umouIntCbrt (2 * n)
    let S : Finset ℕ := umouSymBilateralUniverse n z
    ∃ Ψ : ℕ → ℝ,
      (∀ y ∈ S, Ψ (2 * n - y) = Ψ y) ∧
      0 < umouFenchelFredholmFunctional S umouPrimeIndicatorReal Ψ

/-- **`BM69.5` (`umou_multi_generator_cross_collision_rms_collapse_and_intertwining_finale`)**:
    1. Four-Channel Cross-Collision Four-Point Bound (`0`, `≤ 1`, `0` if `c₁ + c₂ = 0` else `≤ 1`, `≤ 2`,
       total union `≤ 4`) for distinct nonzero generators `c₁ ≠ c₂` on `U(a₀) = ZMod q \ {0, a₀}`;
    2. `K = 8, q ≥ 29` Rational RMS Spectral Collapse (`< (352 / 1000)^2`, `352 / 1000 < 5962 / 10000`,
       and `(16536 / 10000) * (5557 / 10000) < 9859 / 10000`);
    3. Honest Conditional Intertwining Finale Bridge (`UmouProductToResidueOddIntertwiningHypothesis →
       (∀ n ≥ 2, 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture`). -/
theorem umou_multi_generator_cross_collision_rms_collapse_and_intertwining_finale :
    (∀ {q : ℕ} [Fact (Nat.Prime q)], 5 ≤ q →
      ∀ (a₀ c₁ c₂ : ZMod q), a₀ ≠ 0 → c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ →
        (umouCrossColl1 a₀ c₁ c₂).card = 0 ∧
        (umouCrossColl2 a₀ c₁ c₂).card ≤ 1 ∧
        ((c₁ + c₂ = 0 → (umouCrossColl3 a₀ c₁ c₂).card = 0) ∧
         (umouCrossColl3 a₀ c₁ c₂).card ≤ 1) ∧
        ((∀ y ∈ umouHyperbolicActiveDomain a₀,
            (y ∈ umouCrossColl4 a₀ c₁ c₂ ↔
              c₁ * c₂ * y * (a₀ - y) = c₂ * (a₀ - y) + c₁ * y)) ∧
         (umouCrossColl4 a₀ c₁ c₂).card ≤ 2) ∧
        (umouCrossColl1 a₀ c₁ c₂ ∪ umouCrossColl2 a₀ c₁ c₂ ∪
         umouCrossColl3 a₀ c₁ c₂ ∪ umouCrossColl4 a₀ c₁ c₂).card ≤ 4) ∧
    ((∀ q : ℕ, 29 ≤ q →
        (1 / (2 * 8 : ℚ)) * (((q : ℚ) - 1) / ((q : ℚ) - 3)) +
          (8 - 1 : ℚ) / (8 * ((q : ℚ) - 3)) < (352 / 1000 : ℚ) ^ 2) ∧
     (352 / 1000 : ℚ) < 5962 / 10000 ∧
     (16536 / 10000 : ℚ) * (5557 / 10000) < 9859 / 10000) ∧
    (UmouProductToResidueOddIntertwiningHypothesis →
      (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q _hq_prime _hq5 a₀ c₁ c₂ ha₀ hc₁ hc₂ hc₁₂
    have h_c1 : (umouCrossColl1 a₀ c₁ c₂).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      unfold umouCrossColl1 umouHyperbolicActiveDomain at hy
      rw [Finset.mem_filter, Finset.mem_filter] at hy
      have hy0 : y ≠ 0 := hy.1.2.1
      have h_eq : a₀ * c₁⁻¹ * y⁻¹ = a₀ * c₂⁻¹ * y⁻¹ := hy.2
      have h_eq1 : a₀ * c₁⁻¹ = a₀ * c₂⁻¹ := mul_right_cancel₀ (inv_ne_zero hy0) h_eq
      have h_eq2 : c₁⁻¹ = c₂⁻¹ := mul_left_cancel₀ ha₀ h_eq1
      exact hc₁₂ (inv_injective h_eq2)
    have h_c2 : (umouCrossColl2 a₀ c₁ c₂).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro y₁ hy₁ y₂ hy₂
      unfold umouCrossColl2 umouHyperbolicActiveDomain at hy₁ hy₂
      rw [Finset.mem_filter, Finset.mem_filter] at hy₁ hy₂
      have hy1_0 : y₁ ≠ 0 := hy₁.1.2.1
      have hy1_s : a₀ - y₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hy₁.1.2.2)
      have hy2_0 : y₂ ≠ 0 := hy₂.1.2.1
      have hy2_s : a₀ - y₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hy₂.1.2.2)
      have h_lin : ∀ y : ZMod q, y ≠ 0 → a₀ - y ≠ 0 →
          a₀ * c₁⁻¹ * y⁻¹ = a₀ * c₂⁻¹ * (a₀ - y)⁻¹ → (c₁ + c₂) * y = c₂ * a₀ := by
        intro y hy0 hys h_eq
        have h_eq_assoc : a₀ * (c₁⁻¹ * y⁻¹) = a₀ * (c₂⁻¹ * (a₀ - y)⁻¹) := by
          calc a₀ * (c₁⁻¹ * y⁻¹) = a₀ * c₁⁻¹ * y⁻¹ := by ring
            _ = a₀ * c₂⁻¹ * (a₀ - y)⁻¹ := h_eq
            _ = a₀ * (c₂⁻¹ * (a₀ - y)⁻¹) := by ring
        have h1 : c₁⁻¹ * y⁻¹ = c₂⁻¹ * (a₀ - y)⁻¹ := mul_left_cancel₀ ha₀ h_eq_assoc
        have h2 := congrArg (fun z => (c₁ * c₂ * y * (a₀ - y)) * z) h1
        have h_l : (c₁ * c₂ * y * (a₀ - y)) * (c₁⁻¹ * y⁻¹) = c₂ * (a₀ - y) := by
          calc (c₁ * c₂ * y * (a₀ - y)) * (c₁⁻¹ * y⁻¹)
              = (c₁ * c₁⁻¹) * (y * y⁻¹) * (c₂ * (a₀ - y)) := by ring
            _ = 1 * 1 * (c₂ * (a₀ - y)) := by rw [mul_inv_cancel₀ hc₁, mul_inv_cancel₀ hy0]
            _ = c₂ * (a₀ - y) := by ring
        have h_r : (c₁ * c₂ * y * (a₀ - y)) * (c₂⁻¹ * (a₀ - y)⁻¹) = c₁ * y := by
          calc (c₁ * c₂ * y * (a₀ - y)) * (c₂⁻¹ * (a₀ - y)⁻¹)
              = (c₂ * c₂⁻¹) * ((a₀ - y) * (a₀ - y)⁻¹) * (c₁ * y) := by ring
            _ = 1 * 1 * (c₁ * y) := by rw [mul_inv_cancel₀ hc₂, mul_inv_cancel₀ hys]
            _ = c₁ * y := by ring
        rw [h_l, h_r] at h2
        calc (c₁ + c₂) * y = c₁ * y + c₂ * y := by ring
          _ = c₂ * (a₀ - y) + c₂ * y := by rw [← h2]
          _ = c₂ * a₀ := by ring
      have hl1 := h_lin y₁ hy1_0 hy1_s hy₁.2
      have hl2 := h_lin y₂ hy2_0 hy2_s hy₂.2
      by_cases h_sum0 : c₁ + c₂ = 0
      · rw [h_sum0, zero_mul] at hl1
        exact absurd hl1.symm (mul_ne_zero hc₂ ha₀)
      · refine mul_left_cancel₀ h_sum0 ?_
        rw [hl1, hl2]
    have h_c3_lin :
        ∀ y ∈ umouCrossColl3 a₀ c₁ c₂, (c₁ * c₂) * y = c₁ + c₂ := by
      intro y hy
      unfold umouCrossColl3 umouHyperbolicActiveDomain at hy
      rw [Finset.mem_filter, Finset.mem_filter] at hy
      have hy0 : y ≠ 0 := hy.1.2.1
      have h_mul := congrArg (fun z => a₀⁻¹ * (c₁ * c₂ * y) * z) hy.2
      have h_l : a₀⁻¹ * (c₁ * c₂ * y) * (a₀ * c₁⁻¹ * y⁻¹ + a₀ * c₂⁻¹ * y⁻¹) = c₂ + c₁ := by
        calc a₀⁻¹ * (c₁ * c₂ * y) * (a₀ * c₁⁻¹ * y⁻¹ + a₀ * c₂⁻¹ * y⁻¹)
            = (a₀⁻¹ * a₀) * ((c₁ * c₁⁻¹) * (y * y⁻¹) * c₂ + (c₂ * c₂⁻¹) * (y * y⁻¹) * c₁) := by ring
          _ = 1 * (1 * 1 * c₂ + 1 * 1 * c₁) := by
              rw [inv_mul_cancel₀ ha₀, mul_inv_cancel₀ hc₁, mul_inv_cancel₀ hc₂, mul_inv_cancel₀ hy0]
          _ = c₂ + c₁ := by ring
      have h_r : a₀⁻¹ * (c₁ * c₂ * y) * a₀ = (c₁ * c₂) * y := by
        calc a₀⁻¹ * (c₁ * c₂ * y) * a₀ = (a₀⁻¹ * a₀) * ((c₁ * c₂) * y) := by ring
          _ = 1 * ((c₁ * c₂) * y) := by rw [inv_mul_cancel₀ ha₀]
          _ = (c₁ * c₂) * y := one_mul _
      rw [h_l, h_r] at h_mul
      rw [← h_mul, add_comm]
    have h_c3_zero : c₁ + c₂ = 0 → (umouCrossColl3 a₀ c₁ c₂).card = 0 := by
      intro h_sum0
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have h_eq := h_c3_lin y hy
      rw [h_sum0] at h_eq
      unfold umouCrossColl3 umouHyperbolicActiveDomain at hy
      rw [Finset.mem_filter, Finset.mem_filter] at hy
      exact mul_ne_zero (mul_ne_zero hc₁ hc₂) hy.1.2.1 h_eq
    have h_c3_le1 : (umouCrossColl3 a₀ c₁ c₂).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro y₁ hy₁ y₂ hy₂
      have h1 := h_c3_lin y₁ hy₁
      have h2 := h_c3_lin y₂ hy₂
      refine mul_left_cancel₀ (mul_ne_zero hc₁ hc₂) ?_
      rw [h1, h2]
    have h_c4_iff :
        ∀ y ∈ umouHyperbolicActiveDomain a₀,
          (y ∈ umouCrossColl4 a₀ c₁ c₂ ↔
            c₁ * c₂ * y * (a₀ - y) = c₂ * (a₀ - y) + c₁ * y) := by
      intro y hyU
      unfold umouCrossColl4
      rw [Finset.mem_filter]
      unfold umouHyperbolicActiveDomain at hyU
      rw [Finset.mem_filter] at hyU
      have hy0 : y ≠ 0 := hyU.2.1
      have hys : a₀ - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyU.2.2)
      have h_den : c₁ * c₂ * y * (a₀ - y) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hc₁ hc₂) hy0) hys
      have h_clear :
          (c₁ * c₂ * y * (a₀ - y)) * (a₀ * c₁⁻¹ * y⁻¹ + a₀ * c₂⁻¹ * (a₀ - y)⁻¹) =
            a₀ * (c₂ * (a₀ - y) + c₁ * y) := by
        calc (c₁ * c₂ * y * (a₀ - y)) * (a₀ * c₁⁻¹ * y⁻¹ + a₀ * c₂⁻¹ * (a₀ - y)⁻¹)
            = a₀ * ((c₁ * c₁⁻¹) * (y * y⁻¹) * (c₂ * (a₀ - y)) +
                    (c₂ * c₂⁻¹) * ((a₀ - y) * (a₀ - y)⁻¹) * (c₁ * y)) := by ring
          _ = a₀ * (1 * 1 * (c₂ * (a₀ - y)) + 1 * 1 * (c₁ * y)) := by
              rw [mul_inv_cancel₀ hc₁, mul_inv_cancel₀ hc₂, mul_inv_cancel₀ hy0, mul_inv_cancel₀ hys]
          _ = a₀ * (c₂ * (a₀ - y) + c₁ * y) := by ring
      constructor
      · intro h_mem
        have h1 : (c₁ * c₂ * y * (a₀ - y)) * a₀ = a₀ * (c₂ * (a₀ - y) + c₁ * y) := by
          rw [← h_clear, h_mem.2]
        have h2 : a₀ * (c₁ * c₂ * y * (a₀ - y)) = a₀ * (c₂ * (a₀ - y) + c₁ * y) := by
          rw [← h1]; ring
        exact mul_left_cancel₀ ha₀ h2
      · intro h_poly
        refine ⟨by unfold umouHyperbolicActiveDomain; rw [Finset.mem_filter]; exact hyU, ?_⟩
        refine mul_left_cancel₀ h_den ?_
        rw [h_clear, ← h_poly]
        ring
    have h_c4_le2 : (umouCrossColl4 a₀ c₁ c₂).card ≤ 2 := by
      refine umou_zmod_quadratic_roots_card_le_two
        (c₁ * c₂) (c₁ - c₂ - c₁ * c₂ * a₀) (c₂ * a₀)
        (mul_ne_zero hc₁ hc₂) (umouCrossColl4 a₀ c₁ c₂) ?_
      intro y hy
      have hyU : y ∈ umouHyperbolicActiveDomain a₀ := (Finset.mem_filter.mp hy).1
      have h_poly := (h_c4_iff y hyU).mp hy
      calc c₁ * c₂ * y ^ 2 + (c₁ - c₂ - c₁ * c₂ * a₀) * y + c₂ * a₀
          = (c₂ * (a₀ - y) + c₁ * y) - c₁ * c₂ * y * (a₀ - y) := by ring
        _ = 0 := sub_eq_zero.mpr h_poly.symm
    have h_union_le4 :
        (umouCrossColl1 a₀ c₁ c₂ ∪ umouCrossColl2 a₀ c₁ c₂ ∪
         umouCrossColl3 a₀ c₁ c₂ ∪ umouCrossColl4 a₀ c₁ c₂).card ≤ 4 := by
      have hu1 := Finset.card_union_le
        (umouCrossColl1 a₀ c₁ c₂ ∪ umouCrossColl2 a₀ c₁ c₂ ∪ umouCrossColl3 a₀ c₁ c₂)
        (umouCrossColl4 a₀ c₁ c₂)
      have hu2 := Finset.card_union_le
        (umouCrossColl1 a₀ c₁ c₂ ∪ umouCrossColl2 a₀ c₁ c₂)
        (umouCrossColl3 a₀ c₁ c₂)
      have hu3 := Finset.card_union_le
        (umouCrossColl1 a₀ c₁ c₂)
        (umouCrossColl2 a₀ c₁ c₂)
      omega
    exact ⟨h_c1, h_c2, ⟨h_c3_zero, h_c3_le1⟩, ⟨h_c4_iff, h_c4_le2⟩, h_union_le4⟩
  · refine ⟨?_, by norm_num, by norm_num⟩
    intro q hq29
    have hq_rat : (29 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq29
    have hq3_pos : (0 : ℚ) < (q : ℚ) - 3 := by linarith
    have hq3_ne : (q : ℚ) - 3 ≠ 0 := ne_of_gt hq3_pos
    have h_simp :
        (1 / (2 * 8 : ℚ)) * (((q : ℚ) - 1) / ((q : ℚ) - 3)) +
          (8 - 1 : ℚ) / (8 * ((q : ℚ) - 3)) =
          1 / 16 + 1 / ((q : ℚ) - 3) := by
      field_simp [hq3_ne]
      ring
    rw [h_simp]
    have h_inv_le : 1 / ((q : ℚ) - 3) ≤ 1 / (26 : ℚ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h_21_208 : (1 / 16 : ℚ) + 1 / 26 < (352 / 1000 : ℚ) ^ 2 := by norm_num
    linarith
  · intro h_intertwine
    have h_r2_all : ∀ n : ℕ, 2 ≤ n → 0 < umouR2 n := by
      intro n hn2
      by_cases h_lt : 2 * n < 10000
      · exact umou_executable_finite_cert_10000 n hn2 h_lt
      · have h2n : 10000 ≤ 2 * n := le_of_not_gt h_lt
        let z : ℕ := umouIntCbrt (2 * n)
        let S : Finset ℕ := umouSymBilateralUniverse n z
        obtain ⟨Ψ, hΨ_even, h_pos_FF⟩ := h_intertwine n h2n
        have hz_lt_n : z < n := by
          have hz_cube : z ^ 3 ≤ 2 * n := (umou_int_cbrt_spec (2 * n)).1
          by_contra h_not_lt
          have hn_le_z : n ≤ z := le_of_not_gt h_not_lt
          have h_n3 : n ^ 3 ≤ z ^ 3 := Nat.pow_le_pow_left hn_le_z 3
          have h_gt : 2 * n < n ^ 3 := by
            have h_sq : 2 * n < n * n := by nlinarith
            have h_cube_eq : n ^ 3 = (n * n) * n := by ring
            rw [h_cube_eq]
            have hn_ge1 : 1 ≤ n := by omega
            calc 2 * n < (n * n) * 1 := by omega
              _ ≤ (n * n) * n := Nat.mul_le_mul_left (n * n) hn_ge1
          omega
        have hS_refl : ∀ y ∈ S, y ≤ 2 * n ∧ 2 * n - y ∈ S := by
          intro y hy
          dsimp only [S, umouSymBilateralUniverse] at hy
          have hy_mem := Finset.mem_filter.mp hy
          have hy_er := Finset.mem_erase.mp hy_mem.1
          have hy_ioo := Finset.mem_Ioo.mp hy_er.2
          have hy_le : y ≤ 2 * n := by omega
          refine ⟨hy_le, ?_⟩
          dsimp only [S, umouSymBilateralUniverse]
          rw [Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rw [Finset.mem_erase, Finset.mem_Ioo]
            refine ⟨by omega, ⟨by omega, by omega⟩⟩
          · intro q_p hq_p h_prime_qp
            have h_orig := hy_mem.2 q_p hq_p h_prime_qp
            rw [Nat.sub_sub_self hy_le]
            exact ⟨h_orig.2, h_orig.1⟩
        have hP_bool : ∀ y ∈ S, umouPrimeIndicatorReal y = 0 ∨ umouPrimeIndicatorReal y = 1 := by
          intro y _hy
          by_cases hp : Nat.Prime y
          · right; unfold umouPrimeIndicatorReal; simp only [hp, ↓reduceIte]
          · left; unfold umouPrimeIndicatorReal; simp only [hp, ↓reduceIte]
        have h_witness :=
          (umou_fenchel_fredholm_boolean_variational_identity.2
            S (2 * n) umouPrimeIndicatorReal Ψ hS_refl hP_bool hΨ_even).2.2.2 h_pos_FF
        obtain ⟨y, hyS, hPy1, hP2ny1⟩ := h_witness
        have hy_le : y ≤ 2 * n := (hS_refl y hyS).1
        have hp_y : Nat.Prime y := by
          unfold umouPrimeIndicatorReal at hPy1
          by_cases hp : Nat.Prime y
          · exact hp
          · simp only [hp, ↓reduceIte] at hPy1
            norm_num at hPy1
        have hp_2ny : Nat.Prime (2 * n - y) := by
          unfold umouPrimeIndicatorReal at hP2ny1
          by_cases hp : Nat.Prime (2 * n - y)
          · exact hp
          · simp only [hp, ↓reduceIte] at hP2ny1
            norm_num at hP2ny1
        exact (umou_r2_pos_iff_strong_goldbach n).mpr
          ⟨y, 2 * n - y, hp_y, hp_2ny, Nat.add_sub_of_le hy_le⟩
    exact ⟨h_r2_all, fun n hn2 => (umou_r2_pos_iff_strong_goldbach n).mp (h_r2_all n hn2)⟩

end Goldbach.UmouFenchelFredholmBooleanVariationalAndPGL2BiInvolutionSpectrum
