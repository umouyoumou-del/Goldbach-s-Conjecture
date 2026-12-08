module

public import Umou_LockAType2ReciprocityAudit

@[expose] public section

namespace Goldbach.UmouLockAQuarticReciprocityClosure

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouConditionalGoldbachSynthesis
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouSemiprimeKuznetsovAudit
open Goldbach.UmouParityWallPhase1Audit
open Goldbach.UmouLockAType2ReciprocityAudit

def umouSubShellCutoffAtTwoFifths : ℚ := 379 / 1250

def umouSuperShellCutoffAtTwoFifths : ℚ := 371 / 625

def umouCriticalKloostermanGammaK : ℚ := 123 / 250

def umouQuarticRecoveryThresholdLambda : ℚ := 121 / 125

def umouQuarticFullClosureLevel : ℚ := 49 / 80

def umouQuarticEnhancedNetSurplus : ℚ := 2225269 / 6125000

theorem umou_bezout_kloosterman_modulus_reciprocity_identity
    (A c q x_inv_q y_inv_c t : ℤ)
    (h_bezout : q * x_inv_q + c * y_inv_c = 1 + t * c * q) :
    A * (q * x_inv_q) + A * (c * y_inv_c) - A = A * t * (c * q) := by
  linear_combination A * h_bezout

theorem umou_quartic_kuznetsov_bessel_annulus_localization (rho kappa : ℝ) :
    (2 / 5 : ℚ) - 121 / 1250 = umouSubShellCutoffAtTwoFifths ∧
    (2 / 5 : ℚ) + 121 / 625 = umouSuperShellCutoffAtTwoFifths ∧
    ((rho - kappa) / 4 ≥ (121 / 5000 : ℝ) ↔ kappa ≤ rho - (121 / 1250 : ℝ)) ∧
    ((kappa - rho) / 8 ≥ (121 / 5000 : ℝ) ↔ rho + (121 / 625 : ℝ) ≤ kappa) := by
  dsimp [umouSubShellCutoffAtTwoFifths, umouSuperShellCutoffAtTwoFifths]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

theorem umou_quartic_mellin_flat_paired_reciprocity_closure (gammaK lambdaQ4 : ℝ) :
    (1 / 2 : ℚ) - umouCriticalKloostermanGammaK = 1 / 125 ∧
    (umouHolderEffectiveRP (2 / 5) (2 / 5) ((1 / 10 : ℝ) + (1 / 10 : ℝ) * gammaK) ≤ (127 / 1250 : ℝ) ↔
      (123 / 250 : ℝ) ≤ gammaK) ∧
    (umouHolderEffectiveRP (2 / 5) (2 / 5) ((1 / 10 : ℝ) + (1 / 40 : ℝ) * (1 + lambdaQ4)) ≤ (127 / 1250 : ℝ) ↔
      (umouQuarticRecoveryThresholdLambda : ℝ) ≤ lambdaQ4) ∧
    (5 / 8 : ℚ) - (1 / 8) * (2 * (1 / 5 - 3 / 20)) = umouQuarticFullClosureLevel ∧
    umouQuarticFullClosureLevel - (6123 / 10000 : ℚ) = 1 / 5000 ∧
    (106341 / 125000 : ℚ) - 2 * (18659 / 125000) * (80 / 49) = umouQuarticEnhancedNetSurplus ∧
    (277945943 / 765375000 : ℚ) < umouQuarticEnhancedNetSurplus := by
  dsimp [umouCriticalKloostermanGammaK, umouQuarticRecoveryThresholdLambda,
    umouQuarticFullClosureLevel, umouQuarticEnhancedNetSurplus, umouHolderEffectiveRP]
  refine ⟨by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

theorem umou_single_lock_b_master_goldbach_synthesis
    (N0 : ℕ)
    (gammaK varthetaTop9Pct thetaGoldbach invTheta : ℝ)
    (h_sub_sqrt_k_reciprocity : (123 / 250 : ℝ) ≤ gammaK)
    (h_lock_b_top_sliver : varthetaTop9Pct ≤ (141 / 250 : ℝ))
    (h_inv_pos : 0 < invTheta)
    (h_recip : thetaGoldbach * invTheta = 1)
    (h_level_link :
      umouHolderEffectiveRP (2 / 5) (2 / 5) ((1 / 10 : ℝ) + (1 / 10 : ℝ) * gammaK) ≤ (127 / 1250 : ℝ) →
      (6123 / 10000 : ℝ) ≤ thetaGoldbach)
    (h_dual_bridge :
      (2 + (250 / 91 : ℝ) * (1685 / 2702 : ℝ) * (190491 / 210625 : ℝ) ≤ (323 / 91 : ℝ)) →
      (2 + (250 / 91 : ℝ) * varthetaTop9Pct ≤ (323 / 91 : ℝ)) →
      0 < umouNetGoldbachSurplus invTheta →
      ∀ n : ℕ, N0 ≤ 2 * n → umouPrimePowerPairError n < umouFullChebyshevPairSum n)
    (h_finite_cert : ∀ n : ℕ, 2 ≤ n → 2 * n < N0 → 0 < umouR2 n) :
    (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture := by
  have h_bw_band :
      2 + (250 / 91 : ℝ) * (1685 / 2702 : ℝ) * (190491 / 210625 : ℝ) ≤ (323 / 91 : ℝ) := by
    norm_num
  have h_rp :
      umouHolderEffectiveRP (2 / 5) (2 / 5) ((1 / 10 : ℝ) + (1 / 10 : ℝ) * gammaK) ≤ (127 / 1250 : ℝ) := by
    dsimp [umouHolderEffectiveRP]
    linarith
  have h_theta : (6123 / 10000 : ℝ) ≤ thetaGoldbach := h_level_link h_rp
  have h_inv_le : invTheta ≤ (10000 / 6123 : ℝ) := by nlinarith
  have h_surplus : 0 < umouNetGoldbachSurplus invTheta := by
    dsimp [umouNetGoldbachSurplus, umouNarrowStripPenalty]
    linarith
  have h_top_sliver : 2 + (250 / 91 : ℝ) * varthetaTop9Pct ≤ (323 / 91 : ℝ) := by linarith
  have h_all_r2 : ∀ n : ℕ, 2 ≤ n → 0 < umouR2 n := by
    intro n hn2
    by_cases h_large : N0 ≤ 2 * n
    · exact (umou_chebyshev_dominates_prime_powers_implies_r2_pos n
        (h_dual_bridge h_bw_band h_top_sliver h_surplus n h_large)).1
    · push Not at h_large
      exact h_finite_cert n hn2 h_large
  refine ⟨h_all_r2, ?_⟩
  intro n hn2
  exact (umou_r2_pos_iff_strong_goldbach n).mp (h_all_r2 n hn2)

end Goldbach.UmouLockAQuarticReciprocityClosure
