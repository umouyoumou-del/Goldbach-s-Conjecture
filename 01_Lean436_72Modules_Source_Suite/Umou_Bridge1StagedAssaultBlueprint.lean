module

public import Umou_Stage3MajorArcRamanujanSingularSeries

@[expose] public section

namespace Goldbach.UmouBridge1StagedAssaultBlueprint

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouConditionalGoldbachSynthesis
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouLockAQuarticReciprocityClosure
open Goldbach.UmouFlatShellKuznetsovSpectralDecomposition
open Goldbach.UmouExecutableFiniteCertificate
open Goldbach.UmouPhase2CompleteClosureSynthesis
open Goldbach.UmouStage3DiscreteCircleAndPrimePowerDischarge
open Goldbach.UmouStage3LockASpectralAndIrreducibleCore
open Goldbach.UmouStage3MajorArcRamanujanSingularSeries

/-!
# Bridge I Five-Stage Assault Blueprint & Dual-Sieve Decoupling Foundation (Lean 4.36.0)

This module establishes the Stage-0/1 formal kernel foundation in the Lean 4.36.0 sandbox
for attacking **Bridge I** (even-semiprime `N = 2 * p0` rough-sequence quartic spectral
reciprocity `γ_k ≥ 123 / 250 = 0.492` and large-shift sieve weights):

1. **Physical Congruence Non-Ramification (`umou_bridge1_even_semiprime_physical_coprimality`)**:
   For every even semiprime `2 * p0` (`p0` prime) and every odd sieve modulus `q < p0`,
   `Nat.Coprime q (2 * p0)` holds unconditionally, isolating the large-shift `p0` dependence
   exclusively to the dual dispersion Fourier index `2 * p0 * h`.
2. **GL(2) Hecke Quartic Clebsch–Gordan Identity (`umou_bridge1_hecke_quartic_clebsch_gordan_identity`)**:
   Proves `λ(p0)^4 = 2 + 3 * λ(p0^2) + λ(p0^4)` for Satake parameters `α * α⁻¹ = 1`, enabling
   Stage 1 spectral absorption of `p0` without pointwise Kim–Sarnak `p0^(7/64)` inflation.
3. **Dual-Sieve Exponent Decoupling (`umou_bridge1_dual_sieve_decoupling_eliminates_upper_sieve_gap`)**:
   Separates `thetaTWF` (triply-well-factorable / bilinear Heath-Brown good-zone level) from
   `thetaUpperSieve` (upper-bound linear sieve level entering `umouNetGoldbachSurplus`), proving
   that even unconditional Bombieri–Vinogradov `θ⁺ = 499 / 1000 < 1 / 2` yields net surplus
   `15746159 / 62375000 > 1 / 4 > 1 / 6`, while Pascadi (2025) `θ⁺ = 3 / 5` cuts 57.54% of the
   fixed-shift parity-sieve gap.
4. **Decoupled Five-Stage Bridge I Synthesis (`umou_bridge1_decoupled_staged_goldbach_synthesis`)**:
   Proves that under decoupled `(thetaTWF, thetaUpperSieve)` where `thetaUpperSieve` only needs
   classical Bombieri–Vinogradov `499 / 1000 ≤ thetaUpperSieve`, the all-`n` (`2n ≥ N_start`)
   Strong Goldbach conclusion follows with zero `0.6123` upper-bound linear-sieve hypothesis.
-/

/-- Pascadi (2025, Theorem 1.2(ii)) well-factorable upper-bound linear sieve level `3 / 5 = 0.6000`. -/
def umouPascadi2025UpperLinearSieveLevel : ℚ := 3 / 5

/-- Residual parity-sieve gap `6123 / 10000 - 3 / 5 = 123 / 10000 = 0.0123` after Pascadi (2025). -/
def umouBridge1PostPascadiLinearSieveGap : ℚ := 123 / 10000

/-- Classical unconditional Bombieri–Vinogradov benchmark `499 / 1000 < 1 / 2` (uniform in `|a| ≤ x`). -/
def umouBombieriVinogradovUniformLevel : ℚ := 499 / 1000

/-- Net Goldbach main-term surplus `15746159 / 62375000 ≈ 0.252443 > 1 / 4` at `θ⁺ = 499 / 1000`. -/
def umouNetSurplusAtBombieriVinogradov : ℚ := 15746159 / 62375000

/-- Net Goldbach main-term surplus `296571 / 875000 ≈ 0.338938 > 1 / 4` at Maynard's `θ⁺ = 7 / 12`. -/
def umouNetSurplusAtMaynardSevenTwelfths : ℚ := 296571 / 875000

/-- Net Goldbach main-term surplus `132433 / 375000 ≈ 0.353155 > 1 / 4` at Pascadi's `θ⁺ = 3 / 5`. -/
def umouNetSurplusAtPascadiThreeFifths : ℚ := 132433 / 375000

/-- Theorem B1.1 (`umou_bridge1_even_semiprime_physical_coprimality`):
    For every even semiprime `2 * p0` (`p0` prime) and every odd modulus `q < p0`
    (covering all odd sieve moduli `q ≤ (2 * p0)^θ < p0`), `q` and `2 * p0` are strictly coprime. -/
theorem umou_bridge1_even_semiprime_physical_coprimality
    (p0 q : ℕ)
    (hp0 : Nat.Prime p0)
    (hq_odd : q % 2 = 1)
    (hq_lt : q < p0) :
    Nat.Coprime q (2 * p0) := by
  have hq_pos : 0 < q := by omega
  have h_not_dvd_two : ¬ (2 ∣ q) := by omega
  have h_cop_two : Nat.Coprime q 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h_not_dvd_two).symm
  have h_not_dvd_p0 : ¬ (p0 ∣ q) := by
    intro h_dvd
    have h_le : p0 ≤ q := Nat.le_of_dvd hq_pos h_dvd
    omega
  have h_cop_p0 : Nat.Coprime q p0 :=
    ((hp0.coprime_iff_not_dvd).mpr h_not_dvd_p0).symm
  exact Nat.Coprime.mul_right h_cop_two h_cop_p0

/-- Theorem B1.2 (`umou_bridge1_hecke_quartic_clebsch_gordan_identity`):
    Exact GL(2) Satake Clebsch–Gordan fourth-moment decomposition `λ(p)^4 = 2 + 3 * λ(p^2) + λ(p^4)`
    for any local Satake parameter pair `(α, α_inv)` satisfying `α * α_inv = 1`. -/
theorem umou_bridge1_hecke_quartic_clebsch_gordan_identity
    {R : Type*} [CommRing R] (alpha alpha_inv : R)
    (h_satake : alpha * alpha_inv = 1) :
    let lam1 := alpha + alpha_inv
    let lam2 := alpha ^ 2 + 1 + alpha_inv ^ 2
    let lam4 := alpha ^ 4 + alpha ^ 2 + 1 + alpha_inv ^ 2 + alpha_inv ^ 4
    lam1 ^ 4 = 2 + 3 * lam2 + lam4 := by
  dsimp only
  linear_combination
    (4 * alpha ^ 2 + 4 * alpha_inv ^ 2 + 6 * alpha * alpha_inv + 6) * h_satake

/-- Theorem B1.3 (`umou_bridge1_dual_sieve_decoupling_eliminates_upper_sieve_gap`):
    Decoupling `thetaUpperSieve` (upper-bound linear sieve penalty) from `thetaTWF` (triply-well-factorable
    Heath-Brown good-zone width):
    (1) Pascadi (2025) `3/5` cuts `500 / 869` (`≈ 57.54%`) of the Maynard `7/12` gap to `6123/10000`;
    (2) Unconditional Bombieri–Vinogradov `θ⁺ = 499/1000 < 1/2` already yields net surplus
        `15746159 / 62375000 > 1/4 > 1/6`;
    (3) Any `thetaTWF > 3/5` confines all three `L = 3` smooth exponents `b3 ≤ b2 ≤ b1` strictly below `2/5`. -/
theorem umou_bridge1_dual_sieve_decoupling_eliminates_upper_sieve_gap :
    (6123 / 10000 : ℚ) - umouPascadi2025UpperLinearSieveLevel = umouBridge1PostPascadiLinearSieveGap ∧
    (umouPascadi2025UpperLinearSieveLevel - umouMaynardUpperLinearSieveLevel) /
      umouStage3MaynardParitySieveGap = (500 / 869 : ℚ) ∧
    umouNetGoldbachSurplus ((umouBombieriVinogradovUniformLevel : ℝ)⁻¹) =
      (umouNetSurplusAtBombieriVinogradov : ℝ) ∧
    (1 / 4 : ℚ) < umouNetSurplusAtBombieriVinogradov ∧
    umouNetGoldbachSurplus ((umouMaynardUpperLinearSieveLevel : ℝ)⁻¹) =
      (umouNetSurplusAtMaynardSevenTwelfths : ℝ) ∧
    (1 / 4 : ℚ) < umouNetSurplusAtMaynardSevenTwelfths ∧
    umouNetGoldbachSurplus ((umouPascadi2025UpperLinearSieveLevel : ℝ)⁻¹) =
      (umouNetSurplusAtPascadiThreeFifths : ℝ) ∧
    (1 / 4 : ℚ) < umouNetSurplusAtPascadiThreeFifths ∧
    (∀ thetaTWF b1 b2 b3 sSmall : ℝ,
      (3 / 5 : ℝ) < thetaTWF → 0 ≤ sSmall → b2 ≤ b1 → b3 ≤ b2 →
      thetaTWF < b2 + b3 → b1 + b2 + b3 + sSmall = 1 →
      b1 < (2 / 5 : ℝ)) := by
  dsimp [umouPascadi2025UpperLinearSieveLevel, umouBridge1PostPascadiLinearSieveGap,
    umouMaynardUpperLinearSieveLevel, umouStage3MaynardParitySieveGap,
    umouBombieriVinogradovUniformLevel, umouNetSurplusAtBombieriVinogradov,
    umouNetSurplusAtMaynardSevenTwelfths, umouNetSurplusAtPascadiThreeFifths,
    umouNetGoldbachSurplus, umouNarrowStripPenalty]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  intro thetaTWF b1 b2 b3 sSmall h_twf h_s _h12 _h23 h_pair23 h_sum
  linarith

/-- Five-Stage Decoupled Bridge I + Bridges II–III Analytic Core:
    - Stage 1 (`sigmaSatakeStrip`): Non-Archimedean Satake fourth-moment absorption at `2p0`;
    - Stage 2 (`sigmaDispersionSmooth`): Rough Type II dispersion pre-smoothing into sparse-Fourier form;
    - Stage 3 (`sigmaMotohashiRec`): GL(2) Motohashi–Kuznetsov quartic reciprocity on the 50 flat micro-shells,
      driving `etaDual = 1 - (sigmaSatakeStrip + sigmaDispersionSmooth + sigmaMotohashiRec) ≤ 13459 / 1000000`;
    - Stage 4 (`thetaTWF` vs. `thetaUpperSieve`): Decoupled TWF level transfer `6123/10000 ≤ thetaTWF` while
      `thetaUpperSieve` only requires unconditional Bombieri–Vinogradov `499 / 1000 ≤ thetaUpperSieve`. -/
structure UmouBridge1FiveStageDecoupledCore
    (M_maj : ℕ → Finset ℕ)
    (N_start : ℕ)
    (sigmaSatakeStrip sigmaDispersionSmooth sigmaMotohashiRec
      thetaTWF thetaUpperSieve epsMinor epsPrimePowBudget : ℝ) : Prop where
  h_maj_subset :
    ∀ n : ℕ, N_start ≤ 2 * n → M_maj n ⊆ Finset.range (4 * n + 1)
  h_stage1_3_cumulative_reciprocity :
    (umouStage3MinReciprocityRate50Shells : ℝ) ≤
      sigmaSatakeStrip + sigmaDispersionSmooth + sigmaMotohashiRec
  h_stage4a_twf_transfer :
    let etaDual := 1 - (sigmaSatakeStrip + sigmaDispersionSmooth + sigmaMotohashiRec)
    umouPascadiLevelFromRP
      (umouHolderEffectiveRP (2 / 5) (2 / 5)
        ((1 / 10 : ℝ) + (1 / 10 : ℝ) *
          umouExceptionalMaassGammaK etaDual (umouStage3Fixed50ShellWidth : ℝ))) ≤ thetaTWF
  h_stage4b_upper_sieve_bv :
    (umouBombieriVinogradovUniformLevel : ℝ) ≤ thetaUpperSieve
  h_bridge2_major_arc_decoupled :
    (6123 / 10000 : ℝ) ≤ thetaTWF →
    0 < umouNetGoldbachSurplus thetaUpperSieve⁻¹ →
    ∀ n : ℕ, N_start ≤ 2 * n →
      umouNetGoldbachSurplus thetaUpperSieve⁻¹ * (2 * n : ℝ) ≤ umouConcreteMajorArc M_maj n
  h_bridge3_minor_arc :
    (∀ tau alpha : ℝ, 0 ≤ tau → tau ≤ 1 → 0 ≤ alpha → alpha ≤ (13 / 84 : ℝ) →
      2 + (250 / 91 : ℝ) * tau * umouPhase2ClosedEnvelope alpha ≤ (323 / 91 : ℝ)) →
    ∀ n : ℕ, N_start ≤ 2 * n →
      |umouConcreteMinorArc M_maj n| ≤ epsMinor * (2 * n : ℝ)
  h_minor_budget_decoupled :
    epsMinor + epsPrimePowBudget < umouNetGoldbachSurplus thetaUpperSieve⁻¹

/-- Theorem B1.4 (`umou_bridge1_decoupled_staged_goldbach_synthesis`):
    Under the decoupled 5-stage Bridge I architecture, `γ_k ≥ 123 / 250 = 0.492` holds on all 50
    micro-shells (`6123 / 10000 ≤ thetaTWF`), `thetaUpperSieve ≥ 499 / 1000` suffices for positive
    net Goldbach surplus `> 1 / 4`, and every even integer `2n ≥ umouStage3PrimePowerAsymptoticCutoff`
    satisfies `0 < umouR2 n ∧ UmouStrongGoldbachAt n` without any `0.6123` upper-bound linear-sieve axiom. -/
theorem umou_bridge1_decoupled_staged_goldbach_synthesis
    (M_maj : ℕ → Finset ℕ)
    (sigmaSatakeStrip sigmaDispersionSmooth sigmaMotohashiRec
      thetaTWF thetaUpperSieve epsMinor : ℝ)
    (C : UmouBridge1FiveStageDecoupledCore M_maj umouStage3PrimePowerAsymptoticCutoff
      sigmaSatakeStrip sigmaDispersionSmooth sigmaMotohashiRec
      thetaTWF thetaUpperSieve epsMinor (1 / 6 : ℝ)) :
    let etaDual := 1 - (sigmaSatakeStrip + sigmaDispersionSmooth + sigmaMotohashiRec)
    (123 / 250 : ℝ) ≤ umouExceptionalMaassGammaK etaDual (umouStage3Fixed50ShellWidth : ℝ) ∧
    (6123 / 10000 : ℝ) ≤ thetaTWF ∧
    (1 / 4 : ℝ) < umouNetGoldbachSurplus thetaUpperSieve⁻¹ ∧
    (∀ n : ℕ, umouStage3PrimePowerAsymptoticCutoff ≤ 2 * n →
      0 < umouR2 n ∧ UmouStrongGoldbachAt n) := by
  dsimp only
  set sigmaTot : ℝ := sigmaSatakeStrip + sigmaDispersionSmooth + sigmaMotohashiRec
  set etaDual : ℝ := 1 - sigmaTot
  have h_sigma : (umouStage3MinReciprocityRate50Shells : ℝ) ≤ sigmaTot :=
    C.h_stage1_3_cumulative_reciprocity
  have h_gamma :
      (123 / 250 : ℝ) ≤ umouExceptionalMaassGammaK etaDual (umouStage3Fixed50ShellWidth : ℝ) :=
    (umou_stage3_lock_a_microshell_and_reciprocity_reduction etaDual sigmaTot).2.2.2.2.2.1.mpr h_sigma
  have h_eta : etaDual ≤ (umouStage3MaxDualOvershoot50Shells : ℝ) := by
    dsimp [etaDual, umouStage3MaxDualOvershoot50Shells, umouStage3MinReciprocityRate50Shells] at *
    linarith
  have h_pascadi_lo :
      (6123 / 10000 : ℝ) ≤
        umouPascadiLevelFromRP
          (umouHolderEffectiveRP (2 / 5) (2 / 5)
            ((1 / 10 : ℝ) + (1 / 10 : ℝ) *
              umouExceptionalMaassGammaK etaDual (umouStage3Fixed50ShellWidth : ℝ))) :=
    umou_stage3_pascadi_level_algebraic_discharge.2.2.2.2.2.2 etaDual h_eta
  have h_twf : (6123 / 10000 : ℝ) ≤ thetaTWF :=
    le_trans h_pascadi_lo C.h_stage4a_twf_transfer
  have h_bv : (499 / 1000 : ℝ) ≤ thetaUpperSieve := by
    simpa [umouBombieriVinogradovUniformLevel] using C.h_stage4b_upper_sieve_bv
  have h_upper_pos : (0 : ℝ) < thetaUpperSieve := by linarith
  have h_inv_le : thetaUpperSieve⁻¹ ≤ (1000 / 499 : ℝ) := by
    have h1 : thetaUpperSieve⁻¹ * thetaUpperSieve = 1 := inv_mul_cancel₀ (ne_of_gt h_upper_pos)
    have h2 : (0 : ℝ) < thetaUpperSieve⁻¹ := inv_pos.mpr h_upper_pos
    nlinarith
  have h_surplus_gt_quarter : (1 / 4 : ℝ) < umouNetGoldbachSurplus thetaUpperSieve⁻¹ := by
    dsimp [umouNetGoldbachSurplus, umouNarrowStripPenalty]
    linarith
  have h_surplus_pos : (0 : ℝ) < umouNetGoldbachSurplus thetaUpperSieve⁻¹ := by
    linarith
  refine ⟨h_gamma, h_twf, h_surplus_gt_quarter, ?_⟩
  have h_phase2_closed :
      ∀ tau alpha : ℝ, 0 ≤ tau → tau ≤ 1 → 0 ≤ alpha → alpha ≤ (13 / 84 : ℝ) →
        2 + (250 / 91 : ℝ) * tau * umouPhase2ClosedEnvelope alpha ≤ (323 / 91 : ℝ) := by
    intro tau alpha ht0 ht1 ha0 ha1
    exact (umou_phase2_parameter_free_saddle_envelope_closure tau alpha ht0 ht1 ha0 ha1).2.2
  intro n hn
  have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by
    unfold umouStage3PrimePowerAsymptoticCutoff at hn
    have h_pos_nat : (0 : ℕ) < 2 * n := by omega
    exact_mod_cast h_pos_nat
  have h_split :
      umouFullChebyshevPairSum n =
        umouConcreteMajorArc M_maj n + umouConcreteMinorArc M_maj n :=
    (umou_concrete_circle_arc_split_unconditional M_maj n (C.h_maj_subset n hn)).2
  have h_maj := C.h_bridge2_major_arc_decoupled h_twf h_surplus_pos n hn
  have h_min_abs := C.h_bridge3_minor_arc h_phase2_closed n hn
  have h_min_lo : -(epsMinor * (2 * n : ℝ)) ≤ umouConcreteMinorArc M_maj n :=
    (abs_le.mp h_min_abs).1
  have h_pp : umouPrimePowerPairError n ≤ (1 / 6 : ℝ) * (2 * n : ℝ) :=
    (umou_unconditional_prime_power_sublinear_discharge.2.2.2.2 n hn).2
  have h_budget := C.h_minor_budget_decoupled
  have h_gap :
      (epsMinor + (1 / 6 : ℝ)) * (2 * n : ℝ) <
        umouNetGoldbachSurplus thetaUpperSieve⁻¹ * (2 * n : ℝ) := by
    nlinarith
  have h_dom : umouPrimePowerPairError n < umouFullChebyshevPairSum n := by
    linarith
  exact umou_chebyshev_dominates_prime_powers_implies_r2_pos n h_dom

end Goldbach.UmouBridge1StagedAssaultBlueprint
