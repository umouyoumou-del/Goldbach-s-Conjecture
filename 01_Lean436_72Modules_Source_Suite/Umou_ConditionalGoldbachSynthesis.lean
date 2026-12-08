module

public import Umou_BilinearIncidenceAudit

@[expose] public section

namespace Goldbach.UmouConditionalGoldbachSynthesis

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouBilinearIncidenceAudit

def umouRetainedMainShare : ℚ := 106341 / 125000

def umouNarrowStripEscape : ℚ := 18659 / 125000

noncomputable def umouNarrowStripPenalty (invTheta : ℝ) : ℝ :=
  2 * (18659 / 125000 : ℝ) * invTheta

noncomputable def umouNetGoldbachSurplus (invTheta : ℝ) : ℝ :=
  (106341 / 125000 : ℝ) - umouNarrowStripPenalty invTheta

theorem umou_szemeredi_trotter_cubic_tail_scaling
    (Pk K M0 mu k invK : ℝ)
    (h_pos_inv : 0 < invK)
    (h_recip : k * invK = 1)
    (h_st_cube : k ^ 3 * Pk ≤ M0 ^ 10 * mu * K ^ 2) :
    Pk ≤ M0 ^ 10 * mu * K ^ 2 * invK ^ 3 := by
  have h_inv3_pos : 0 ≤ invK ^ 3 := by positivity
  have h_lhs : (k ^ 3 * Pk) * invK ^ 3 = Pk := by
    calc
      (k ^ 3 * Pk) * invK ^ 3 = Pk * (k * invK) ^ 3 := by ring
      _ = Pk * 1 ^ 3 := by rw [h_recip]
      _ = Pk := by ring
  nlinarith

theorem umou_high_energy_point_pinning_passes_threshold :
    (55 / 68 : ℚ) < 1 ∧
    umouRetainedMainShare + umouNarrowStripEscape = 1 ∧
    (106341 / 125000 : ℚ) - 2 * (18659 / 125000) * (10000 / 6123) =
      277945943 / 765375000 ∧
    (0 : ℚ) < 277945943 / 765375000 := by
  dsimp [umouRetainedMainShare, umouNarrowStripEscape]
  norm_num

theorem umou_conditional_strong_goldbach_master_theorem
    (N0 : ℕ)
    (R_goldbach : ℕ → ℝ)
    (deltaL4 etaDisp thetaGoldbach invTheta : ℝ)
    (h_lock_a_l4 : (373 / 2500 : ℝ) ≤ deltaL4)
    (h_lock_b_disp : (7 / 3 : ℝ) ≤ etaDisp)
    (h_inv_pos : 0 < invTheta)
    (h_recip : thetaGoldbach * invTheta = 1)
    (h_level_link :
      umouHolderEffectiveRP (2 / 5) (2 / 5) deltaL4 ≤ (127 / 1250 : ℝ) →
      (6123 / 10000 : ℝ) ≤ thetaGoldbach)
    (h_asymptotic_bridge :
      umouSignedQuarticExponent (209 / 182) etaDisp ≤ (323 / 91 : ℝ) →
      ∀ n : ℕ, N0 ≤ 2 * n → umouNetGoldbachSurplus invTheta ≤ R_goldbach (2 * n))
    (h_finite_cert : ∀ n : ℕ, 2 ≤ n → 2 * n < N0 → 0 < R_goldbach (2 * n)) :
    ∀ n : ℕ, 2 ≤ n → 0 < R_goldbach (2 * n) := by
  have h_rp : umouHolderEffectiveRP (2 / 5) (2 / 5) deltaL4 ≤ (127 / 1250 : ℝ) :=
    (umou_holder_l4_giant_prime_threshold deltaL4).mpr h_lock_a_l4
  have h_theta_ge : (6123 / 10000 : ℝ) ≤ thetaGoldbach := h_level_link h_rp
  have h_inv_le : invTheta ≤ (10000 / 6123 : ℝ) := by nlinarith
  have h_quartic : umouSignedQuarticExponent (209 / 182) etaDisp ≤ (323 / 91 : ℝ) :=
    (umou_optimal_packet_and_signed_dispersion_iff etaDisp).2.2.mpr h_lock_b_disp
  have h_surplus_pos : 0 < umouNetGoldbachSurplus invTheta := by
    dsimp [umouNetGoldbachSurplus, umouNarrowStripPenalty]
    linarith
  intro n hn2
  by_cases h_large : N0 ≤ 2 * n
  · exact lt_of_lt_of_le h_surplus_pos (h_asymptotic_bridge h_quartic n h_large)
  · push Not at h_large
    exact h_finite_cert n hn2 h_large

end Goldbach.UmouConditionalGoldbachSynthesis
