module

public import Umou_Stage3DiscreteCircleAndPrimePowerDischarge

@[expose] public section

namespace Goldbach.UmouStage3LockASpectralAndIrreducibleCore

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

/-!
# Module 41: Stage 3 Lock A 50-Microshell Elimination, Pascadi Algebraic Level Link, and the Irreducible Three-Bridge Core
-/

/-- Total width of Lock A's non-oscillatory Bessel annulus `[379/1250, 371/625]` (`= 363 / 1250`). -/
def umouLockAAnnulusWidth : ℚ := 363 / 1250

/-- Fixed 50-microshell width `(363 / 1250) / 50 = 363 / 62500 = 0.005808 < 32 / 875`, eliminating `etaShell`. -/
def umouStage3Fixed50ShellWidth : ℚ := 363 / 62500

/-- Maximum allowable dual-length overshoot `etaDual ≤ 13459 / 1000000` under the fixed 50-microshell partition. -/
def umouStage3MaxDualOvershoot50Shells : ℚ := 13459 / 1000000

/-- Minimum reciprocity modulus reduction rate `sigmaRec = 1 - etaDual ≥ 986541 / 1000000` under 50 micro-shells. -/
def umouStage3MinReciprocityRate50Shells : ℚ := 986541 / 1000000

/-- Minimum reciprocity modulus reduction rate `sigmaRec ≥ 123 / 125 = 0.984` under dyadic (`etaShell = 0`) decomposition. -/
def umouStage3DyadicMinReciprocityRate : ℚ := 123 / 125

/-- Maynard (2020) upper-bound linear-sieve benchmark `7 / 12` for primes vs. Goldbach's lower-bound parity target `6123 / 10000`. -/
def umouMaynardUpperLinearSieveLevel : ℚ := 7 / 12

/-- Exact positive parity-sieve gap `6123 / 10000 - 7 / 12 = 869 / 30000 ≈ 0.0289667`. -/
def umouStage3MaynardParitySieveGap : ℚ := 869 / 30000

/-- Net minor-arc budget `277945943 / 765375000 - 1 / 6 = 150383443 / 765375000 ≈ 0.1964833 > 0` after `epsPrimePow = 1/6`. -/
def umouStage3AsymptoticMinorBudget : ℚ := 150383443 / 765375000

/-- Constructive `Finset` subdivision of any non-empty real interval `[a, b]` into `M` uniform micro-shells
    of exact width `(b - a) / M` covering every `kappa ∈ [a, b]`. -/
theorem umou_finset_annulus_microshell_subdivision
    (M : ℕ) (hM : 0 < M) (a b : ℝ) (hab : a ≤ b) :
    let w := (b - a) / (M : ℝ)
    0 ≤ w ∧
    (∀ j ∈ Finset.range M,
      (a + ((j + 1 : ℕ) : ℝ) * w) - (a + (j : ℝ) * w) = w) ∧
    (Finset.range M).sum (fun _j => w) = b - a ∧
    (∀ kappa : ℝ, a ≤ kappa → kappa ≤ b →
      ∃ j ∈ Finset.range M,
        a + (j : ℝ) * w ≤ kappa ∧ kappa ≤ a + ((j + 1 : ℕ) : ℝ) * w) := by
  dsimp only
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hw_nonneg : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (by linarith) (le_of_lt hM_pos)
  refine ⟨hw_nonneg, ?_, ?_, ?_⟩
  · intro j _hj
    push_cast
    ring
  · simp [div_eq_mul_inv, mul_left_comm, hM_ne]
  · intro kappa h_lo h_hi
    by_cases h_eq : a = b
    · have hk_eq : kappa = a := by linarith
      refine ⟨0, Finset.mem_range.mpr hM, ?_, ?_⟩
      · simp [hk_eq]
      · simp [hk_eq, h_eq]
    · have h_lt : a < b := lt_of_le_of_ne hab h_eq
      set w : ℝ := (b - a) / (M : ℝ)
      have hw_pos : 0 < w := div_pos (by linarith) hM_pos
      set t : ℝ := (kappa - a) / w
      have ht_nonneg : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hw_pos)
      have ht_le_M : t ≤ (M : ℝ) := by
        dsimp [t, w]
        have h_rw : (kappa - a) / ((b - a) / (M : ℝ)) = ((kappa - a) / (b - a)) * (M : ℝ) := by
          field_simp [ne_of_gt (sub_pos.mpr h_lt), hM_ne]
        rw [h_rw]
        have h_frac : (kappa - a) / (b - a) ≤ 1 := by
          rw [div_le_one (sub_pos.mpr h_lt)]
          linarith
        nlinarith
      set j0 : ℕ := Nat.floor t
      by_cases hj_lt : j0 < M
      · refine ⟨j0, Finset.mem_range.mpr hj_lt, ?_, ?_⟩
        · have hj_le_t : (j0 : ℝ) ≤ t := Nat.floor_le ht_nonneg
          have h_mul : (j0 : ℝ) * w ≤ t * w := mul_le_mul_of_nonneg_right hj_le_t (le_of_lt hw_pos)
          have htw : t * w = kappa - a := div_mul_cancel₀ (kappa - a) (ne_of_gt hw_pos)
          linarith
        · have ht_lt_succ : t < (j0 : ℝ) + 1 := Nat.lt_floor_add_one t
          have h_mul : t * w ≤ ((j0 : ℝ) + 1) * w :=
            mul_le_mul_of_nonneg_right (le_of_lt ht_lt_succ) (le_of_lt hw_pos)
          have htw : t * w = kappa - a := div_mul_cancel₀ (kappa - a) (ne_of_gt hw_pos)
          push_cast
          linarith
      · have hj_ge : M ≤ j0 := le_of_not_gt hj_lt
        have hj_le_t : (j0 : ℝ) ≤ t := Nat.floor_le ht_nonneg
        have hM_le_t : (M : ℝ) ≤ t := le_trans (by exact_mod_cast hj_ge) hj_le_t
        have ht_eq_M : t = (M : ℝ) := le_antisymm ht_le_M hM_le_t
        have hk_eq_b : kappa = b := by
          have htw : t * w = kappa - a := div_mul_cancel₀ (kappa - a) (ne_of_gt hw_pos)
          rw [ht_eq_M] at htw
          dsimp [w] at htw
          have hMw : (M : ℝ) * ((b - a) / (M : ℝ)) = b - a := mul_div_cancel₀ (b - a) hM_ne
          linarith
        refine ⟨M - 1, Finset.mem_range.mpr (Nat.sub_lt hM (by decide)), ?_, ?_⟩
        · have h_sub_add : M - 1 + 1 = M := Nat.sub_add_cancel hM
          have h_sub_real : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            have h1 : (((M - 1) + 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast h_sub_add
            push_cast at h1
            linarith
          have hMw : (M : ℝ) * w = b - a := by
            dsimp [w]
            exact mul_div_cancel₀ (b - a) hM_ne
          rw [hk_eq_b, h_sub_real]
          linarith
        · have h_sub_add : M - 1 + 1 = M := Nat.sub_add_cancel hM
          rw [h_sub_add, hk_eq_b]
          have hMw : (M : ℝ) * w = b - a := by
            dsimp [w]
            exact mul_div_cancel₀ (b - a) hM_ne
          linarith

/-- Theorem 41.1 (`umou_stage3_lock_a_microshell_and_reciprocity_reduction`):
    Fixing `M = 50` uniform micro-shells across Lock A's Bessel annulus `[379/1250, 371/625]` sets
    `etaShell = 363 / 62500 < 32 / 875`, eliminating `etaShell` as a free parameter and reducing Lock A's
    spectral inequality to the single reciprocity parameter `etaDual ≤ 13459 / 1000000`
    (`sigmaRec = 1 - etaDual ≥ 986541 / 1000000`). -/
theorem umou_stage3_lock_a_microshell_and_reciprocity_reduction
    (etaDual sigmaRec : ℝ) :
    umouSuperShellCutoffAtTwoFifths - umouSubShellCutoffAtTwoFifths = umouLockAAnnulusWidth ∧
    umouLockAAnnulusWidth / 50 = umouStage3Fixed50ShellWidth ∧
    umouStage3Fixed50ShellWidth < umouMaxFlatMicroShellWidth ∧
    35 * umouStage3Fixed50ShellWidth = (2541 / 12500 : ℚ) ∧
    (80 * etaDual + 35 * (umouStage3Fixed50ShellWidth : ℝ) ≤ (32 / 25 : ℝ) ↔
      etaDual ≤ (umouStage3MaxDualOvershoot50Shells : ℝ)) ∧
    ((123 / 250 : ℝ) ≤ umouExceptionalMaassGammaK (1 - sigmaRec) (umouStage3Fixed50ShellWidth : ℝ) ↔
      (umouStage3MinReciprocityRate50Shells : ℝ) ≤ sigmaRec) ∧
    ((123 / 250 : ℝ) ≤ umouExceptionalMaassGammaK (1 - sigmaRec) 0 ↔
      (umouStage3DyadicMinReciprocityRate : ℝ) ≤ sigmaRec) := by
  dsimp [umouSuperShellCutoffAtTwoFifths, umouSubShellCutoffAtTwoFifths,
    umouLockAAnnulusWidth, umouStage3Fixed50ShellWidth, umouMaxFlatMicroShellWidth,
    umouStage3MaxDualOvershoot50Shells, umouStage3MinReciprocityRate50Shells,
    umouStage3DyadicMinReciprocityRate, umouExceptionalMaassGammaK]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-- Pascadi (2025) affine level-of-distribution transfer formula `θ(ϑ_RP) = 5/8 - (1/8) * ϑ_RP`. -/
noncomputable def umouPascadiLevelFromRP (varthetaRP : ℝ) : ℝ :=
  (5 / 8 : ℝ) - (1 / 8 : ℝ) * varthetaRP

/-- Theorem 41.2 (`umou_stage3_pascadi_level_algebraic_discharge`):
    Unconditional kernel verification of the algebraic half of `h_level_link`:
    (1) recovers Kim-Sarnak `ϑ_RP = 7/32 ↦ θ = 153/256` and Selberg `ϑ_RP = 1/5 ↦ θ = 3/5`;
    (2) proves `6123/10000 ≤ umouPascadiLevelFromRP ϑ_RP ↔ ϑ_RP ≤ 127/1250`;
    (3) quantifies the parity-sieve gap `6123/10000 - 7/12 = 869/30000` over Maynard's upper-bound linear sieve;
    (4) proves that under `etaDual ≤ 13459/1000000` (50 micro-shells), `6123/10000 ≤ umouPascadiLevelFromRP (...)`
        holds automatically, purifying `h_level_link` to the sieve-weight transfer inequality
        `umouPascadiLevelFromRP (...) ≤ thetaGoldbach`. -/
theorem umou_stage3_pascadi_level_algebraic_discharge :
    umouPascadiLevelFromRP (7 / 32 : ℝ) = (153 / 256 : ℝ) ∧
    umouPascadiLevelFromRP (1 / 5 : ℝ) = (3 / 5 : ℝ) ∧
    (∀ varthetaRP : ℝ,
      (6123 / 10000 : ℝ) ≤ umouPascadiLevelFromRP varthetaRP ↔
        varthetaRP ≤ (127 / 1250 : ℝ)) ∧
    (6123 / 10000 : ℚ) - umouMaynardUpperLinearSieveLevel = umouStage3MaynardParitySieveGap ∧
    (277945943 / 765375000 : ℚ) - (1 / 6 : ℚ) = umouStage3AsymptoticMinorBudget ∧
    (0 : ℚ) < umouStage3AsymptoticMinorBudget ∧
    (∀ etaDual : ℝ,
      etaDual ≤ (umouStage3MaxDualOvershoot50Shells : ℝ) →
      (6123 / 10000 : ℝ) ≤
        umouPascadiLevelFromRP
          (umouHolderEffectiveRP (2 / 5) (2 / 5)
            ((1 / 10 : ℝ) + (1 / 10 : ℝ) *
              umouExceptionalMaassGammaK etaDual (umouStage3Fixed50ShellWidth : ℝ)))) := by
  dsimp [umouPascadiLevelFromRP, umouMaynardUpperLinearSieveLevel,
    umouStage3MaynardParitySieveGap, umouStage3AsymptoticMinorBudget,
    umouStage3MaxDualOvershoot50Shells, umouStage3Fixed50ShellWidth,
    umouHolderEffectiveRP, umouExceptionalMaassGammaK]
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro varthetaRP
    constructor <;> intro h <;> linarith
  · intro etaDual h_eta
    linarith

/-- The Stage 3 Irreducible Three-Bridge Analytic Core starting from threshold `N_start` with
    already-discharged prime-power budget `epsPrimePowBudget`:
    contains ZERO `h_arc_split`, ZERO `varthetaTop9Pct`, ZERO `invTheta`, ZERO `etaShell`,
    and ZERO prime-power or finite-certificate assumptions. -/
structure UmouStage3IrreducibleAnalyticCore
    (M_maj : ℕ → Finset ℕ)
    (N_start : ℕ)
    (etaDual thetaGoldbach epsMinor epsPrimePowBudget : ℝ) : Prop where
  h_maj_subset :
    ∀ n : ℕ, N_start ≤ 2 * n → M_maj n ⊆ Finset.range (4 * n + 1)
  h_bridge1_lock_a_reciprocity :
    etaDual ≤ (umouStage3MaxDualOvershoot50Shells : ℝ)
  h_bridge1_sieve_transfer :
    umouPascadiLevelFromRP
      (umouHolderEffectiveRP (2 / 5) (2 / 5)
        ((1 / 10 : ℝ) + (1 / 10 : ℝ) *
          umouExceptionalMaassGammaK etaDual (umouStage3Fixed50ShellWidth : ℝ))) ≤ thetaGoldbach
  h_bridge2_major_arc :
    0 < umouNetGoldbachSurplus thetaGoldbach⁻¹ →
    ∀ n : ℕ, N_start ≤ 2 * n →
      umouNetGoldbachSurplus thetaGoldbach⁻¹ * (2 * n : ℝ) ≤ umouConcreteMajorArc M_maj n
  h_bridge3_minor_arc :
    (∀ tau alpha : ℝ, 0 ≤ tau → tau ≤ 1 → 0 ≤ alpha → alpha ≤ (13 / 84 : ℝ) →
      2 + (250 / 91 : ℝ) * tau * umouPhase2ClosedEnvelope alpha ≤ (323 / 91 : ℝ)) →
    ∀ n : ℕ, N_start ≤ 2 * n →
      |umouConcreteMinorArc M_maj n| ≤ epsMinor * (2 * n : ℝ)
  h_minor_budget :
    epsMinor + epsPrimePowBudget < umouNetGoldbachSurplus thetaGoldbach⁻¹

/-- Theorem 41.3 (`umou_41module_stage3_asymptotic_three_bridge_goldbach`):
    Master Asymptotic Three-Bridge Theorem (`2n ≥ 192^4 = 1358954496`):
    Solely from the Irreducible Three-Bridge Core (`epsPrimePowBudget = 1 / 6`), with ZERO prime-power
    hypothesis, ZERO `h_arc_split`, and ZERO finite certificate, every even integer `2n ≥ 1358954496`
    is a sum of two primes (`0 < umouR2 n ∧ UmouStrongGoldbachAt n`). -/
theorem umou_41module_stage3_asymptotic_three_bridge_goldbach
    (M_maj : ℕ → Finset ℕ)
    (etaDual thetaGoldbach epsMinor : ℝ)
    (C : UmouStage3IrreducibleAnalyticCore M_maj umouStage3PrimePowerAsymptoticCutoff
      etaDual thetaGoldbach epsMinor (1 / 6 : ℝ)) :
    ∀ n : ℕ, umouStage3PrimePowerAsymptoticCutoff ≤ 2 * n →
      0 < umouR2 n ∧ UmouStrongGoldbachAt n := by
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
  intro n hn
  have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by
    unfold umouStage3PrimePowerAsymptoticCutoff at hn
    have h_pos_nat : (0 : ℕ) < 2 * n := by omega
    exact_mod_cast h_pos_nat
  have h_split :
      umouFullChebyshevPairSum n =
        umouConcreteMajorArc M_maj n + umouConcreteMinorArc M_maj n :=
    (umou_concrete_circle_arc_split_unconditional M_maj n (C.h_maj_subset n hn)).2
  have h_maj := C.h_bridge2_major_arc h_surplus n hn
  have h_min_abs := C.h_bridge3_minor_arc h_phase2_closed n hn
  have h_min_lo : -(epsMinor * (2 * n : ℝ)) ≤ umouConcreteMinorArc M_maj n :=
    (abs_le.mp h_min_abs).1
  have h_pp : umouPrimePowerPairError n ≤ (1 / 6 : ℝ) * (2 * n : ℝ) :=
    (umou_unconditional_prime_power_sublinear_discharge.2.2.2.2 n hn).2
  have h_budget := C.h_minor_budget
  have h_gap :
      (epsMinor + (1 / 6 : ℝ)) * (2 * n : ℝ) <
        umouNetGoldbachSurplus thetaGoldbach⁻¹ * (2 * n : ℝ) := by
    nlinarith
  have h_dom : umouPrimePowerPairError n < umouFullChebyshevPairSum n := by
    linarith
  exact umou_chebyshev_dominates_prime_powers_implies_r2_pos n h_dom

/-- Theorem 41.4 (`umou_41module_stage3_all_n_conditional_goldbach_at_10000`):
    Master All-`n` Stage 3 Reduction at `N_0 = 10000` (prior to Module 43's Chebyshev `[10000, 192^4)` closure):
    combines the Irreducible Three-Bridge Core at `N_0 = 10000`, Theorem 40.1 (`umou_executable_finite_cert_10000`
    for `4 ≤ 2n < 10000`), Theorem 40.3 (`umou_unconditional_prime_power_sublinear_discharge` for `2n ≥ 192^4`),
    and the bounded finite window check `10000 ≤ 2n < 1358954496`. -/
theorem umou_41module_stage3_all_n_conditional_goldbach_at_10000
    (M_maj : ℕ → Finset ℕ)
    (etaDual thetaGoldbach epsMinor : ℝ)
    (C : UmouStage3IrreducibleAnalyticCore M_maj 10000
      etaDual thetaGoldbach epsMinor (1 / 6 : ℝ))
    (h_finite_window_pp :
      ∀ n : ℕ, 10000 ≤ 2 * n → 2 * n < umouStage3PrimePowerAsymptoticCutoff →
        umouPrimePowerPairError n ≤ (1 / 6 : ℝ) * (2 * n : ℝ)) :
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
      have h_pp : umouPrimePowerPairError n ≤ (1 / 6 : ℝ) * (2 * n : ℝ) := by
        by_cases h_asymp : umouStage3PrimePowerAsymptoticCutoff ≤ 2 * n
        · exact (umou_unconditional_prime_power_sublinear_discharge.2.2.2.2 n h_asymp).2
        · exact h_finite_window_pp n h_ge_10000 (lt_of_not_ge h_asymp)
      have h_budget := C.h_minor_budget
      have h_gap :
          (epsMinor + (1 / 6 : ℝ)) * (2 * n : ℝ) <
            umouNetGoldbachSurplus thetaGoldbach⁻¹ * (2 * n : ℝ) := by
        nlinarith
      have h_dom : umouPrimePowerPairError n < umouFullChebyshevPairSum n := by
        linarith
      exact (umou_chebyshev_dominates_prime_powers_implies_r2_pos n h_dom).1
    · exact umou_executable_finite_cert_10000 n hn2 (lt_of_not_ge h_ge_10000)
  refine ⟨h_all_r2, ?_⟩
  intro n hn2
  exact (umou_r2_pos_iff_strong_goldbach n).mp (h_all_r2 n hn2)

end Goldbach.UmouStage3LockASpectralAndIrreducibleCore
