module

public import Umou_NonArchimedeanHeckeSieve

@[expose] public section

namespace Goldbach.UmouGuthMaynardFourthMoment

def umouTrivialFourthExponent : ℚ := 4

def umouLockBTargetExponent : ℚ := 323 / 91

def umouGuthMaynardIntrinsic : ℚ := 18 / 5

def umouResidualQuarticGap : ℚ := 23 / 455

noncomputable def umouGlobalExponent (invU : ℝ) : ℝ :=
  invU + 7 / 5

noncomputable def umouLVCFourthExponent (sigma : ℝ) : ℝ :=
  2 + 2 * sigma

theorem umou_lock_b_critical_amplitude_bridge :
    umouTrivialFourthExponent - umouLockBTargetExponent = 41 / 91 ∧
    (1 / 2 : ℚ) * (91 / 250) * (41 / 91) = 41 / 500 := by
  dsimp [umouTrivialFourthExponent, umouLockBTargetExponent]
  norm_num

theorem umou_singular_value_rank_one_subtraction
    (lam1 lam2 M W invW2 : ℝ)
    (h_nonneg : 0 ≤ lam1 + lam2)
    (h_inv : W ^ 2 * invW2 = 1) :
    0 ≤ (lam1 ^ 3 + lam2 ^ 3) - (lam1 + lam2) ^ 3 / 4 ∧
    M ^ 3 * W - (M * W) ^ 3 * invW2 = 0 := by
  constructor
  · have h_id :
        (lam1 ^ 3 + lam2 ^ 3) - (lam1 + lam2) ^ 3 / 4 =
          3 * (lam1 + lam2) * (lam1 - lam2) ^ 2 / 4 := by ring
    rw [h_id]
    nlinarith [sq_nonneg (lam1 - lam2)]
  · linear_combination -(M ^ 3 * W) * h_inv

theorem umou_guth_maynard_global_outer_wing
    (u invU : ℝ)
    (hu_pos : 0 < u)
    (h_recip : u * invU = 1) :
    (umouGlobalExponent invU < 4 ↔ (5 / 13 : ℝ) < u) ∧
    umouGlobalExponent (5 / 2) = (39 / 10 : ℝ) := by
  dsimp [umouGlobalExponent]
  refine ⟨⟨?_, ?_⟩, by norm_num⟩
  · intro hlt
    nlinarith
  · intro hgt
    have h_inv_pos : 0 < invU := by nlinarith
    nlinarith

theorem umou_guth_maynard_penetration_and_lvc_margin (sigma : ℝ) :
    umouGuthMaynardIntrinsic - umouLockBTargetExponent = umouResidualQuarticGap ∧
    (umouTrivialFourthExponent - umouGuthMaynardIntrinsic) /
      (umouTrivialFourthExponent - umouLockBTargetExponent) = 182 / 205 ∧
    (umouLVCFourthExponent sigma ≤ (323 / 91 : ℝ) ↔ sigma ≤ (141 / 182 : ℝ)) ∧
    umouLVCFourthExponent (3 / 4) = (7 / 2 : ℝ) := by
  dsimp [umouGuthMaynardIntrinsic, umouLockBTargetExponent, umouResidualQuarticGap]
  dsimp [umouTrivialFourthExponent, umouLVCFourthExponent]
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  constructor <;> intro h <;> linarith

theorem umou_quartic_trace_lock_b_closure_iff (deltaGM : ℝ) :
    (18 / 5 : ℝ) - deltaGM ≤ (323 / 91 : ℝ) ↔ (23 / 455 : ℝ) ≤ deltaGM := by
  constructor <;> intro h <;> linarith

end Goldbach.UmouGuthMaynardFourthMoment
