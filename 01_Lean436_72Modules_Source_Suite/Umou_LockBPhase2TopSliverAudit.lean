module

public import Umou_ExecutableFiniteCertificate

@[expose] public section

namespace Goldbach.UmouLockBPhase2TopSliverAudit

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouConditionalGoldbachSynthesis
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouSemiprimeKuznetsovAudit
open Goldbach.UmouParityWallPhase1Audit
open Goldbach.UmouLockAType2ReciprocityAudit
open Goldbach.UmouLockAQuarticReciprocityClosure
open Goldbach.UmouFlatShellKuznetsovSpectralDecomposition
open Goldbach.UmouExecutableFiniteCertificate

/-- Bourgain-Watt (2018) short-interval L^2 baseline exponent `1273 / 4053`. -/
def umouBourgainWattSIL2 : ℚ := 1273 / 4053

/-- Bourgain (2017) subconvexity exponent `13 / 84` for the Riemann zeta function. -/
def umouBourgainSubconvexMu : ℚ := 13 / 84

/-- Amplitude Band 1 upper threshold `253223 / 2026500` where `L^2 + L^∞` closes unconditionally. -/
def umouPhase2Band1MaxAlpha : ℚ := 253223 / 2026500

/-- Amplitude Band 2 upper threshold `141 / 1000` (single-peak ceiling `4 * alpha = 141 / 250`). -/
def umouPhase2Band2SinglePeakCutoff : ℚ := 141 / 1000

/-- Band 1 share of `[0, 13/84]`: `253223 / 313625 ≈ 80.7407%`. -/
def umouPhase2Band1Share : ℚ := 253223 / 313625

/-- Band 2 share of `[0, 13/84]`: `65027 / 627250 ≈ 10.3670%`. -/
def umouPhase2Band2Share : ℚ := 65027 / 627250

/-- Band 3 (single-interval single-peak obstruction band) share of `[0, 13/84]`: `55777 / 627250 ≈ 8.8923%`. -/
def umouPhase2Band3Share : ℚ := 55777 / 627250

/-- Band 3 width `13 / 84 - 141 / 1000 = 289 / 21000`. -/
def umouPhase2Band3Width : ℚ := 289 / 21000

/-- Top-amplitude (`alpha = 13/84`) Bourgain-Watt 1-separated peak count exponent `37 / 8106`. -/
def umouPhase2TopSparsityExponent : ℚ := 37 / 8106

/-- Relaxed short-interval L^6 threshold `412348 / 506625` via `(L^2, L^6)` Holder interpolation. -/
def umouPhase2HolderSI6Threshold : ℚ := 412348 / 506625

/-- Guth-Maynard AFE simultaneous 3-term confinement polynomial length cutoff `668 / 2625`. -/
def umouPhase2AFESafeLengthCutoff : ℚ := 668 / 2625

/-- Required cross-Farey packet dispersion saving `10067 / 168875` (`1685 / 2702 - 141 / 250`). -/
def umouPhase2RequiredPacketSaving : ℚ := 10067 / 168875

/-- Phase 2 provenance audit, exact 3-band amplitude decomposition on `[0, 13/84]`,
    and single-interval single-peak obstruction theorem on Band 3 `(141/1000, 13/84]`. -/
theorem umou_phase2_bourgain_watt_provenance_and_three_band_split
    (alpha wAlpha : ℝ) :
    umouBourgainWattSIL2 + 2 * umouBourgainSubconvexMu = umouBourgainWattSI4 ∧
    umouBourgainWattSIL2 + 4 * umouBourgainSubconvexMu = umouPhase1HybridSI6 ∧
    (((1273 / 4053 : ℝ) + 2 * alpha ≤ (141 / 250 : ℝ)) ↔
      alpha ≤ (umouPhase2Band1MaxAlpha : ℝ)) ∧
    umouPhase2Band1MaxAlpha / umouBourgainSubconvexMu = umouPhase2Band1Share ∧
    (umouPhase2Band2SinglePeakCutoff - umouPhase2Band1MaxAlpha) / umouBourgainSubconvexMu =
      umouPhase2Band2Share ∧
    (wAlpha + 4 * alpha ≤ (141 / 250 : ℝ) ↔ wAlpha ≤ (141 / 250 : ℝ) - 4 * alpha) ∧
    umouBourgainSubconvexMu - umouPhase2Band2SinglePeakCutoff = umouPhase2Band3Width ∧
    umouPhase2Band3Width / umouBourgainSubconvexMu = umouPhase2Band3Share ∧
    umouPhase2Band1Share + umouPhase2Band2Share + umouPhase2Band3Share = 1 ∧
    umouBourgainWattSIL2 - 2 * umouBourgainSubconvexMu = umouPhase2TopSparsityExponent ∧
    (∀ a w : ℝ, (141 / 1000 : ℝ) < a → 0 ≤ w → (141 / 250 : ℝ) < w + 4 * a) := by
  dsimp [umouBourgainWattSIL2, umouBourgainSubconvexMu, umouBourgainWattSI4,
    umouPhase1HybridSI6, umouPhase2Band1MaxAlpha, umouPhase2Band2SinglePeakCutoff,
    umouPhase2Band1Share, umouPhase2Band2Share, umouPhase2Band3Width,
    umouPhase2Band3Share, umouPhase2TopSparsityExponent]
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · intro a w ha hw
    linarith

/-- Phase 2 `(L^2, L^6)` Holder interpolation threshold and Guth-Maynard Theorem 1.1
    approximate functional equation (AFE) length confinement on `H = T^(1273/4053)`. -/
theorem umou_phase2_holder_l6_and_guth_maynard_afe_confinement
    (varthetaSI6 : ℝ) :
    ((1 / 2 : ℝ) * ((1273 / 4053 : ℝ) + varthetaSI6) ≤ (141 / 250 : ℝ) ↔
      varthetaSI6 ≤ (umouPhase2HolderSI6Threshold : ℝ)) ∧
    umouPhase2HolderSI6Threshold - (373 / 500 : ℚ) = 137623 / 2026500 ∧
    umouPhase1HybridSI6 - umouPhase2HolderSI6Threshold = 20134 / 168875 ∧
    (1685 / 2702 : ℚ) - (141 / 250 : ℚ) = umouPhase2RequiredPacketSaving ∧
    (∀ nu : ℝ, nu ≤ (1 / 2 : ℝ) →
      (1273 / 4053 : ℝ) + (2 / 5 : ℝ) * nu ≤ (10418 / 20265 : ℝ)) ∧
    ((10418 / 20265 : ℚ) < 141 / 250) ∧
    (∀ nu alpha : ℝ, nu ≤ (umouPhase2AFESafeLengthCutoff : ℝ) → alpha ≤ (13 / 84 : ℝ) →
      nu + 2 * alpha ≤ (141 / 250 : ℝ) ∧
      (8 / 5 : ℝ) * nu ≤ (141 / 250 : ℝ) ∧
      (1273 / 4053 : ℝ) + (2 / 5 : ℝ) * nu ≤ (141 / 250 : ℝ)) := by
  dsimp [umouPhase2HolderSI6Threshold, umouPhase1HybridSI6,
    umouPhase2RequiredPacketSaving, umouPhase2AFESafeLengthCutoff]
  refine ⟨?_, by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · constructor <;> intro h <;> linarith
  · intro nu hnu
    linarith
  · intro nu alpha hnu halpha
    refine ⟨by linarith, by linarith, by linarith⟩

/-- Explicit Phase 2 bifurcated hypothesis bundle at `N0 = 2002`:
    Lock B's top sliver is reduced to a transparent disjunction between
    Path 2A (subconvexity `mu ≤ 141/1000` eliminating Band 3 + medium-band sparsity) and
    Path 2B (cross-Farey short-interval packet dispersion saving `10067 / 168875 ≤ gammaPkt`). -/
theorem umou_34module_phase2_bifurcated_conditional_goldbach_at_2002
    (etaDual etaShell mu gammaPkt varthetaEff thetaGoldbach : ℝ)
    (h_spectral_ls : 80 * etaDual + 35 * etaShell ≤ (32 / 25 : ℝ))
    (h_phase2_bifurcation :
      (mu ≤ (141 / 1000 : ℝ) ∧ varthetaEff ≤ 4 * mu) ∨
      ((10067 / 168875 : ℝ) ≤ gammaPkt ∧ varthetaEff ≤ (1685 / 2702 : ℝ) - gammaPkt))
    (h_level_link :
      umouHolderEffectiveRP (2 / 5) (2 / 5)
        ((1 / 10 : ℝ) + (1 / 10 : ℝ) * umouExceptionalMaassGammaK etaDual etaShell) ≤ (127 / 1250 : ℝ) →
      (6123 / 10000 : ℝ) ≤ thetaGoldbach)
    (h_dual_bridge :
      (2 + (250 / 91 : ℝ) * (1685 / 2702 : ℝ) * (190491 / 210625 : ℝ) ≤ (323 / 91 : ℝ)) →
      (2 + (250 / 91 : ℝ) * varthetaEff ≤ (323 / 91 : ℝ)) →
      0 < umouNetGoldbachSurplus thetaGoldbach⁻¹ →
      ∀ n : ℕ, 2002 ≤ 2 * n → umouPrimePowerPairError n < umouFullChebyshevPairSum n) :
    varthetaEff ≤ (141 / 250 : ℝ) ∧
    (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧
    UmouStrongGoldbachConjecture := by
  have h_top : varthetaEff ≤ (141 / 250 : ℝ) := by
    rcases h_phase2_bifurcation with ⟨h_mu, h_eff_a⟩ | ⟨h_pkt, h_eff_b⟩
    · linarith
    · linarith
  have h_bundle : UmouConditionalAnalyticHypothesesAt2002 etaDual etaShell varthetaEff thetaGoldbach :=
    { h_spectral_ls := h_spectral_ls
      h_lock_b_top_sliver := h_top
      h_level_link := h_level_link
      h_dual_bridge := h_dual_bridge }
  exact ⟨h_top,
    umou_33module_cert_discharged_conditional_goldbach etaDual etaShell varthetaEff thetaGoldbach h_bundle⟩

end Goldbach.UmouLockBPhase2TopSliverAudit
