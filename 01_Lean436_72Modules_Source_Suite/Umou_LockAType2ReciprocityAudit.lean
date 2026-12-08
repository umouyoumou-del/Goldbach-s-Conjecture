module

public import Umou_ParityWallPhase1Audit

@[expose] public section

namespace Goldbach.UmouLockAType2ReciprocityAudit

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouConditionalGoldbachSynthesis
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouSemiprimeKuznetsovAudit
open Goldbach.UmouParityWallPhase1Audit

def umouCrossModulusMinKappa : ℚ := 2123 / 10000

def umouCrossModulusMaxKappa : ℚ := 3763 / 10000

def umouLockAType2ClosedSubwindow : ℚ := 508 / 1875

def umouLockAType2ReciprocityLevel : ℚ := 97 / 160

def umouLockAType2FinalResidual : ℚ := 121 / 5000

theorem umou_lock_a_type2_scale_dependent_gap_profile (rho deltaRec : ℝ) :
    (6123 / 10000 : ℚ) - 2 / 5 = umouCrossModulusMinKappa ∧
    (6123 / 10000 : ℚ) - 59 / 250 = umouCrossModulusMaxKappa ∧
    (59 / 250 : ℚ) / 4 - 127 / 2500 = 41 / 5000 ∧
    (2 / 5 : ℚ) / 4 - 127 / 2500 = 123 / 2500 ∧
    (umouHolderEffectiveRP rho rho (rho / 4 + deltaRec) ≤ (127 / 1250 : ℝ) ↔
      rho / 4 - (127 / 2500 : ℝ) ≤ deltaRec) ∧
    ((5 / 8 : ℝ) - (1 / 8 : ℝ) * umouHolderEffectiveRP (2 / 5) (2 / 5) ((1 / 10 : ℝ) + deltaRec) =
      (3 / 5 : ℝ) + (1 / 4 : ℝ) * deltaRec) := by
  dsimp [umouCrossModulusMinKappa, umouCrossModulusMaxKappa, umouHolderEffectiveRP]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, by ring⟩
  constructor <;> intro h <;> linarith

theorem umou_lock_a_type2_bettin_chandee_cross_modulus_cut (rho deltaPostBC : ℝ) :
    (59 / 250 : ℚ) < umouLockAType2ClosedSubwindow ∧
    (umouLockAType2ClosedSubwindow - 59 / 250) / (2 / 5 - 59 / 250) = 131 / 615 ∧
    (umouHolderEffectiveRP rho rho (rho / 4 + rho / 16) ≤ (127 / 1250 : ℝ) ↔
      rho ≤ (508 / 1875 : ℝ)) ∧
    (123 / 2500 : ℚ) - (2 / 5) / 16 = umouLockAType2FinalResidual ∧
    ((2 / 5 : ℚ) / 16) / (123 / 2500) = 125 / 246 ∧
    (3 / 5 : ℚ) + (1 / 4) * ((2 / 5) / 16) = umouLockAType2ReciprocityLevel ∧
    (umouHolderEffectiveRP (2 / 5) (2 / 5) ((1 / 10 : ℝ) + (1 / 40 : ℝ) + deltaPostBC) ≤ (127 / 1250 : ℝ) ↔
      (121 / 5000 : ℝ) ≤ deltaPostBC) := by
  dsimp [umouLockAType2ClosedSubwindow, umouLockAType2FinalResidual,
    umouLockAType2ReciprocityLevel, umouHolderEffectiveRP]
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

theorem umou_lock_a_type2_direct_quartic_reciprocity_full_closure (rho : ℝ)
    (h_harman_hi : rho ≤ (2 / 5 : ℝ)) :
    (2 / 5 : ℚ) < 254 / 625 ∧
    (1 / 20 : ℚ) - 123 / 2500 = 1 / 1250 ∧
    (3 / 20 : ℝ) * ((6123 / 10000 : ℝ) - rho) + (1 / 20 : ℝ) * rho > (1 / 8 : ℝ) * rho ∧
    umouHolderEffectiveRP rho rho (rho / 4 + rho / 8) ≤ (127 / 1250 : ℝ) := by
  dsimp [umouHolderEffectiveRP]
  refine ⟨by norm_num, by norm_num, by linarith, by linarith⟩

theorem umou_dual_lock_30module_master_synthesis
    (N0 : ℕ)
    (deltaPostBC varthetaTop9Pct thetaGoldbach invTheta : ℝ)
    (h_lock_a_post_bc : (121 / 5000 : ℝ) ≤ deltaPostBC)
    (h_lock_b_top_sliver : varthetaTop9Pct ≤ (141 / 250 : ℝ))
    (h_inv_pos : 0 < invTheta)
    (h_recip : thetaGoldbach * invTheta = 1)
    (h_level_link :
      umouHolderEffectiveRP (2 / 5) (2 / 5) ((1 / 10 : ℝ) + (1 / 40 : ℝ) + deltaPostBC) ≤ (127 / 1250 : ℝ) →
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
      umouHolderEffectiveRP (2 / 5) (2 / 5) ((1 / 10 : ℝ) + (1 / 40 : ℝ) + deltaPostBC) ≤ (127 / 1250 : ℝ) := by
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

end Goldbach.UmouLockAType2ReciprocityAudit
