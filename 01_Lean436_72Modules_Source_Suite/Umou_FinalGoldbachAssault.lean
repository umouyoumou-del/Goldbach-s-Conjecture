module

public import Umou_KloostermanMomentReduction

@[expose] public section

namespace Goldbach.UmouFinalGoldbachAssault

def umouLichtmanGoldbachLevel : ℚ := 153 / 256

def umouCriticalNarrowStripLevel : ℚ := 6123 / 10000

def umouLockAIrreducibleGap : ℚ := 2343 / 160000

theorem umou_narrow_strip_omega_three_box
    (u1 u2 u3 : ℝ)
    (h_ord12 : u1 ≤ u2)
    (h_ord23 : u2 ≤ u3)
    (h_sum_lt : u1 + u2 + u3 < 1)
    (h_pair_gt : 3 / 5 < u2 + u3)
    (h_u3_le : u3 ≤ 2 / 5)
    (h_u1_gt : 1 / 4 < u1) :
    (1 / 4 < u1 ∧ u1 < 1 / 3) ∧
    (1 / 5 < u2 ∧ u2 ≤ 2 / 5) ∧
    (3 / 10 < u3 ∧ u3 ≤ 2 / 5) := by
  refine ⟨⟨h_u1_gt, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, h_u3_le⟩⟩

theorem umou_voronoi_gl2_exponent_conservation (w theta1 theta2 : ℝ) :
    2 * w + ((1 - w) + (w + theta1 + 3 * theta2 - 1) + theta2) =
      2 * w + theta1 + 4 * theta2 := by
  ring

theorem umou_two_lock_lichtman_baseline_audit :
    (5 / 8 : ℚ) - (1 / 8) * (7 / 32) = umouLichtmanGoldbachLevel ∧
    umouCriticalNarrowStripLevel - umouLichtmanGoldbachLevel = umouLockAIrreducibleGap ∧
    (2 / umouLichtmanGoldbachLevel) * (18659 / 125000) = 76427264 / 153000000 ∧
    (76427264 / 153000000 : ℚ) < 1 / 2 := by
  dsimp [umouLichtmanGoldbachLevel, umouCriticalNarrowStripLevel, umouLockAIrreducibleGap]
  norm_num

end Goldbach.UmouFinalGoldbachAssault
