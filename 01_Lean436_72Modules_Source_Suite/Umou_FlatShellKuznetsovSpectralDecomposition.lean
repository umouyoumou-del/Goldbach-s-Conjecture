module

public import Umou_LockAQuarticReciprocityClosure

@[expose] public section

namespace Goldbach.UmouFlatShellKuznetsovSpectralDecomposition

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouConditionalGoldbachSynthesis
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouSemiprimeKuznetsovAudit
open Goldbach.UmouParityWallPhase1Audit
open Goldbach.UmouLockAType2ReciprocityAudit
open Goldbach.UmouLockAQuarticReciprocityClosure

def umouHolomorphicEisensteinGammaK : ℚ := 1 / 2

def umouBettinChandeeFirstPairGammaK : ℚ := 1 / 4

def umouRequiredSecondPairGammaK : ℚ := 121 / 500

def umouMaxDualLengthOvershoot : ℚ := 2 / 125

def umouMaxFlatMicroShellWidth : ℚ := 32 / 875

def umouGammaKAtCriticalU : ℚ := 201 / 455

noncomputable def umouRegularMaassGammaK (etaDual : ℝ) : ℝ :=
  (1 / 2 : ℝ) - (1 / 2 : ℝ) * etaDual

noncomputable def umouExceptionalMaassGammaK (etaDual etaShell : ℝ) : ℝ :=
  (1 / 2 : ℝ) - (1 / 2 : ℝ) * etaDual - (7 / 32 : ℝ) * etaShell

noncomputable def umouSecondPairSpectralSaving (etaDual etaShell : ℝ) : ℝ :=
  (1 / 4 : ℝ) - (1 / 2 : ℝ) * etaDual - (7 / 32 : ℝ) * etaShell

theorem umou_twisted_kloosterman_crt_factorization
    (u1 u2 k D k_inv_D D_inv_k x_k x_k_inv x_D x_D_inv t s_k s_D : ℤ)
    (h_bezout : k * k_inv_D + D * D_inv_k = 1 + t * k * D)
    (h_xk : x_k * x_k_inv = 1 + s_k * k)
    (h_xD : x_D * x_D_inv = 1 + s_D * D) :
    let x := x_k * D * D_inv_k + x_D * k * k_inv_D
    let x_inv := x_k_inv * D * D_inv_k + x_D_inv * k * k_inv_D
    let m_inv :=
      2 * t + t ^ 2 * k * D - 2 * k_inv_D * D_inv_k +
      s_k * D * D_inv_k ^ 2 + s_D * k * k_inv_D ^ 2 +
      (x_k * x_D_inv + x_D * x_k_inv) * k_inv_D * D_inv_k
    (x * x_inv - 1 = m_inv * (k * D)) ∧
    (u1 * x + u2 * x_inv =
      D * (D_inv_k * (u1 * x_k + u2 * x_k_inv)) +
      k * (k_inv_D * (u1 * x_D + u2 * x_D_inv))) := by
  dsimp only
  constructor
  · linear_combination
      (D * D_inv_k) ^ 2 * h_xk +
      (k * k_inv_D) ^ 2 * h_xD +
      (k * k_inv_D + D * D_inv_k + 1 + t * k * D) * h_bezout
  · ring

theorem umou_flat_shell_kuznetsov_three_spectrum_large_sieve (etaDual etaShell : ℝ) :
    umouHolomorphicEisensteinGammaK - umouCriticalKloostermanGammaK = 1 / 125 ∧
    ((123 / 250 : ℝ) ≤ umouRegularMaassGammaK etaDual ↔
      etaDual ≤ (umouMaxDualLengthOvershoot : ℝ)) ∧
    umouExceptionalMaassGammaK etaDual 0 = umouRegularMaassGammaK etaDual ∧
    ((123 / 250 : ℝ) ≤ umouExceptionalMaassGammaK 0 etaShell ↔
      etaShell ≤ (umouMaxFlatMicroShellWidth : ℝ)) ∧
    ((123 / 250 : ℝ) ≤ umouExceptionalMaassGammaK etaDual etaShell ↔
      80 * etaDual + 35 * etaShell ≤ (32 / 25 : ℝ)) := by
  dsimp [umouHolomorphicEisensteinGammaK, umouCriticalKloostermanGammaK,
    umouRegularMaassGammaK, umouExceptionalMaassGammaK,
    umouMaxDualLengthOvershoot, umouMaxFlatMicroShellWidth]
  refine ⟨by norm_num, ?_, by ring, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

theorem umou_gamma_k_subterm_decomposition_and_harman_profile (etaDual etaShell gammaCrit : ℝ) :
    umouCriticalKloostermanGammaK - umouBettinChandeeFirstPairGammaK = umouRequiredSecondPairGammaK ∧
    umouRequiredSecondPairGammaK / umouBettinChandeeFirstPairGammaK = umouQuarticRecoveryThresholdLambda ∧
    (umouBettinChandeeFirstPairGammaK : ℝ) + umouSecondPairSpectralSaving etaDual etaShell =
      umouExceptionalMaassGammaK etaDual etaShell ∧
    ((umouRequiredSecondPairGammaK : ℝ) ≤ umouSecondPairSpectralSaving etaDual etaShell ↔
      80 * etaDual + 35 * etaShell ≤ (32 / 25 : ℝ)) ∧
    (umouHolderEffectiveRP (91 / 250) (91 / 250) ((91 / 1000 : ℝ) + (91 / 1000 : ℝ) * gammaCrit) ≤ (127 / 1250 : ℝ) ↔
      (umouGammaKAtCriticalU : ℝ) ≤ gammaCrit) ∧
    (1 / 2 : ℚ) - umouGammaKAtCriticalU = 53 / 910 ∧
    (∀ rho gammaK : ℝ, 0 ≤ rho → rho ≤ (2 / 5 : ℝ) → (123 / 250 : ℝ) ≤ gammaK →
      umouHolderEffectiveRP rho rho (rho / 4 + (rho / 4) * gammaK) ≤ (127 / 1250 : ℝ)) := by
  dsimp [umouCriticalKloostermanGammaK, umouBettinChandeeFirstPairGammaK,
    umouRequiredSecondPairGammaK, umouQuarticRecoveryThresholdLambda,
    umouSecondPairSpectralSaving, umouExceptionalMaassGammaK,
    umouGammaKAtCriticalU, umouHolderEffectiveRP]
  refine ⟨by norm_num, by norm_num, by ring, ?_, ?_, by norm_num, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · intro rho gammaK h_rho_nonneg h_rho_hi h_gamma
    have h_prod : (rho / 4) * (123 / 250 : ℝ) ≤ (rho / 4) * gammaK := by nlinarith
    linarith

theorem umou_32module_spectral_reciprocity_master_goldbach_synthesis
    (N0 : ℕ)
    (etaDual etaShell varthetaTop9Pct thetaGoldbach invTheta : ℝ)
    (h_spectral_ls : 80 * etaDual + 35 * etaShell ≤ (32 / 25 : ℝ))
    (h_lock_b_top_sliver : varthetaTop9Pct ≤ (141 / 250 : ℝ))
    (h_inv_pos : 0 < invTheta)
    (h_recip : thetaGoldbach * invTheta = 1)
    (h_level_link :
      umouHolderEffectiveRP (2 / 5) (2 / 5) ((1 / 10 : ℝ) + (1 / 10 : ℝ) * umouExceptionalMaassGammaK etaDual etaShell) ≤ (127 / 1250 : ℝ) →
      (6123 / 10000 : ℝ) ≤ thetaGoldbach)
    (h_dual_bridge :
      (2 + (250 / 91 : ℝ) * (1685 / 2702 : ℝ) * (190491 / 210625 : ℝ) ≤ (323 / 91 : ℝ)) →
      (2 + (250 / 91 : ℝ) * varthetaTop9Pct ≤ (323 / 91 : ℝ)) →
      0 < umouNetGoldbachSurplus invTheta →
      ∀ n : ℕ, N0 ≤ 2 * n → umouPrimePowerPairError n < umouFullChebyshevPairSum n)
    (h_finite_cert : ∀ n : ℕ, 2 ≤ n → 2 * n < N0 → 0 < umouR2 n) :
    (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture := by
  have h_gamma : (123 / 250 : ℝ) ≤ umouExceptionalMaassGammaK etaDual etaShell :=
    (umou_flat_shell_kuznetsov_three_spectrum_large_sieve etaDual etaShell).2.2.2.2.mpr h_spectral_ls
  exact umou_single_lock_b_master_goldbach_synthesis
    N0 (umouExceptionalMaassGammaK etaDual etaShell) varthetaTop9Pct thetaGoldbach invTheta
    h_gamma h_lock_b_top_sliver h_inv_pos h_recip h_level_link h_dual_bridge h_finite_cert

end Goldbach.UmouFlatShellKuznetsovSpectralDecomposition
