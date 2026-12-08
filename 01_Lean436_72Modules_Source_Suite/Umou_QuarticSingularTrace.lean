module

public import Umou_GuthMaynardFourthMoment

@[expose] public section

namespace Goldbach.UmouQuarticSingularTrace

noncomputable def umouQuarticAlpha (thetaAff : ℝ) : ℝ :=
  (29 + 17 * thetaAff) / (8 + 5 * thetaAff)

theorem umou_quartic_rank_one_tangent_and_diagonal
    (S lam1 M W invW3 : ℝ)
    (h_inv : W ^ 3 * invW3 = 1) :
    0 ≤ (S - lam1) ^ 4 - (S ^ 4 - 4 * lam1 * S ^ 3) ∧
    M ^ 4 * W - (M * W) ^ 4 * invW3 = 0 := by
  constructor
  · have h_poly :
        (S - lam1) ^ 4 - (S ^ 4 - 4 * lam1 * S ^ 3) =
          lam1 ^ 2 * (2 * S ^ 2 + (2 * S - lam1) ^ 2) := by ring
    rw [h_poly]
    nlinarith [sq_nonneg S, sq_nonneg (2 * S - lam1), sq_nonneg lam1]
  · linear_combination -(M ^ 4 * W) * h_inv

theorem umou_quartic_455_ladder_milestones :
    umouQuarticAlpha 0 = (29 / 8 : ℝ) ∧
    umouQuarticAlpha (1 / 5) = (18 / 5 : ℝ) ∧
    umouQuarticAlpha (1 / 2) = (25 / 7 : ℝ) ∧
    (25 / 7 : ℚ) - 323 / 91 = 2 / 91 ∧
    (4 - (25 / 7 : ℚ)) / (4 - 323 / 91) = 39 / 41 ∧
    umouQuarticAlpha 1 = (322 / 91 : ℝ) := by
  dsimp [umouQuarticAlpha]
  norm_num

theorem umou_quartic_lock_b_crossing_iff
    (thetaAff invDenom : ℝ)
    (h_pos : 0 < invDenom)
    (h_recip : (8 + 5 * thetaAff) * invDenom = 1) :
    (29 + 17 * thetaAff) * invDenom ≤ (323 / 91 : ℝ) ↔
    (55 / 68 : ℝ) ≤ thetaAff := by
  have h_den_pos : 0 < 8 + 5 * thetaAff := by nlinarith
  constructor
  · intro h
    have h_lhs :
        ((29 + 17 * thetaAff) * invDenom) * (8 + 5 * thetaAff) =
          29 + 17 * thetaAff := by
      linear_combination (29 + 17 * thetaAff) * h_recip
    nlinarith
  · intro h
    have h_rhs :
        ((323 / 91 : ℝ) * (8 + 5 * thetaAff)) * invDenom = (323 / 91 : ℝ) := by
      linear_combination (323 / 91 : ℝ) * h_recip
    nlinarith

theorem umou_boundary_s3_and_s4_exact_confluence :
    let gamma := (29 / 26 : ℚ)
    3 + (6 / 5) * gamma - 4 / 5 = 322 / 91 ∧
    3 + (1 / 3) * gamma + 1 / 6 = 322 / 91 ∧
    3 + (4 / 5) * gamma - 2 / 5 = 227 / 65 ∧
    (227 / 65 : ℚ) < 322 / 91 ∧
    (322 / 91 : ℚ) < 323 / 91 := by
  norm_num

end Goldbach.UmouQuarticSingularTrace
