module

public import Umou_HeathBrownParityAudit

@[expose] public section

namespace Goldbach.UmouSemiprimeKuznetsovAudit

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouConditionalGoldbachSynthesis
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit

theorem umou_semiprime_type_one_self_convolution_closure :
    let ampLoss := (1 / 4 : ℚ) * (4 / 5 - 6123 / 10000)
    ampLoss = 1877 / 40000 ∧
    2 * ampLoss = 1877 / 20000 ∧
    (1877 / 20000 : ℚ) < 127 / 1250 ∧
    (1 / 5 : ℚ) - ampLoss = 6123 / 40000 ∧
    (373 / 2500 : ℚ) < 6123 / 40000 := by
  norm_num

theorem umou_voronoi_dual_pinching_smooth_factor (D nu : ℝ) :
    min (2 * nu) (2 * (D - nu)) ≤ D := by
  by_cases h : 2 * nu ≤ D
  · exact le_trans (min_le_left _ _) h
  · have h2 : 2 * (D - nu) ≤ D := by linarith
    exact le_trans (min_le_right _ _) h2

theorem umou_semiprime_dispersion_type_two_residual (deltaTypeIIX : ℝ) :
    (373 / 2500 : ℚ) - 1 / 10 = 123 / 2500 ∧
    (1 / 10 : ℚ) / (373 / 2500) = 250 / 373 ∧
    (umouHolderEffectiveRP (2 / 5) (2 / 5) ((1 / 10 : ℝ) + deltaTypeIIX) ≤ (127 / 1250 : ℝ) ↔
      (123 / 2500 : ℝ) ≤ deltaTypeIIX) := by
  dsimp [umouHolderEffectiveRP]
  refine ⟨by norm_num, by norm_num, ?_⟩
  constructor <;> intro h <;> linarith

theorem umou_concrete_r2_conditional_goldbach_synthesis
    (N0 : ℕ)
    (deltaTypeIIX varthetaSI thetaGoldbach invTheta : ℝ)
    (h_lock_a_type2 : (123 / 2500 : ℝ) ≤ deltaTypeIIX)
    (h_lock_b_si : varthetaSI ≤ (141 / 250 : ℝ))
    (h_inv_pos : 0 < invTheta)
    (h_recip : thetaGoldbach * invTheta = 1)
    (h_level_link :
      umouHolderEffectiveRP (2 / 5) (2 / 5) ((1 / 10 : ℝ) + deltaTypeIIX) ≤ (127 / 1250 : ℝ) →
      (6123 / 10000 : ℝ) ≤ thetaGoldbach)
    (h_chebyshev_bridge :
      2 + (250 / 91 : ℝ) * varthetaSI ≤ (323 / 91 : ℝ) →
      0 < umouNetGoldbachSurplus invTheta →
      ∀ n : ℕ, N0 ≤ 2 * n → umouPrimePowerPairError n < umouFullChebyshevPairSum n)
    (h_finite_cert : ∀ n : ℕ, 2 ≤ n → 2 * n < N0 → 0 < umouR2 n) :
    (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture := by
  have h_rp : umouHolderEffectiveRP (2 / 5) (2 / 5) ((1 / 10 : ℝ) + deltaTypeIIX) ≤ (127 / 1250 : ℝ) :=
    (umou_semiprime_dispersion_type_two_residual deltaTypeIIX).2.2.mpr h_lock_a_type2
  have h_theta : (6123 / 10000 : ℝ) ≤ thetaGoldbach := h_level_link h_rp
  have h_inv_le : invTheta ≤ (10000 / 6123 : ℝ) := by nlinarith
  have h_surplus : 0 < umouNetGoldbachSurplus invTheta := by
    dsimp [umouNetGoldbachSurplus, umouNarrowStripPenalty]
    linarith
  have h_si_bound : 2 + (250 / 91 : ℝ) * varthetaSI ≤ (323 / 91 : ℝ) := by linarith
  have h_all_r2 : ∀ n : ℕ, 2 ≤ n → 0 < umouR2 n := by
    intro n hn2
    by_cases h_large : N0 ≤ 2 * n
    · exact (umou_chebyshev_dominates_prime_powers_implies_r2_pos n
        (h_chebyshev_bridge h_si_bound h_surplus n h_large)).1
    · push Not at h_large
      exact h_finite_cert n hn2 h_large
  refine ⟨h_all_r2, ?_⟩
  intro n hn2
  exact (umou_r2_pos_iff_strong_goldbach n).mp (h_all_r2 n hn2)

end Goldbach.UmouSemiprimeKuznetsovAudit
