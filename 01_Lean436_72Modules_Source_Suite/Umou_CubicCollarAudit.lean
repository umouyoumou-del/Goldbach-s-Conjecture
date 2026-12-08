module

public import Umou_GoldbachPrimeSpecAudit

@[expose] public section

namespace Goldbach.UmouCubicCollarAudit

def umouCubicCriticalGamma : ℚ := 423 / 364

def umouLowEnergyAtCritical : ℚ :=
  2 + (4 / 3) * umouCubicCriticalGamma

def umouDiscreteFareyBound : ℚ :=
  (26 / 9) + (5 / 9) * umouCubicCriticalGamma

def umouWideCollarResidual : ℚ :=
  3 + (1 / 2) * umouCubicCriticalGamma

def umouParityBarrierTotalThickness : ℚ := 41 / 91

theorem umou_narrow_peak_and_farey_exact_margin :
    umouLowEnergyAtCritical = 323 / 91 ∧
    umouDiscreteFareyBound = 11579 / 3276 ∧
    umouDiscreteFareyBound + 49 / 3276 = 323 / 91 := by
  dsimp [umouLowEnergyAtCritical, umouDiscreteFareyBound, umouCubicCriticalGamma]
  norm_num

theorem umou_wide_collinear_collar_and_parity_penetration (deltaCollar : ℝ) :
    umouWideCollarResidual = 2607 / 728 ∧
    umouWideCollarResidual - (323 / 91 : ℚ) = 23 / 728 ∧
    1 - (23 / 728 : ℚ) / umouParityBarrierTotalThickness = 305 / 328 ∧
    ((2607 / 728 : ℝ) - deltaCollar ≤ (323 / 91 : ℝ) ↔
      (23 / 728 : ℝ) ≤ deltaCollar) := by
  dsimp [umouWideCollarResidual, umouCubicCriticalGamma, umouParityBarrierTotalThickness]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  constructor <;> intro h <;> linarith

end Goldbach.UmouCubicCollarAudit
