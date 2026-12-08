module

public import Umou_QuarticSingularTrace

@[expose] public section

namespace Goldbach.UmouBilinearIncidenceAudit

noncomputable def umouUnsignedFloorCoeff (r invR : ℝ) : ℝ :=
  2 * (r - 1) * invR

noncomputable def umouSignedQuarticExponent (gamma etaDisp : ℝ) : ℝ :=
  2 + (3 / 2 : ℝ) * gamma - (1 / 2 : ℝ) * (gamma - 1) * etaDisp

noncomputable def umouBoundaryS3Exponent (gamma : ℝ) : ℝ :=
  3 + (1 / 6 : ℝ) + (1 / 3 : ℝ) * gamma

theorem umou_dual_kernel_fubini_energy_collapse
    (A muA W : ℝ)
    (h_nonneg : 0 ≤ A ^ 2 * muA)
    (h_l2_cap : A ^ 2 * muA ≤ W) :
    A ^ 4 * muA ^ 2 ≤ W ^ 2 := by
  have h_sq : (A ^ 2 * muA) ^ 2 ≤ W ^ 2 := by nlinarith
  linarith [show A ^ 4 * muA ^ 2 = (A ^ 2 * muA) ^ 2 by ring]

theorem umou_unsigned_trace_floor_monotonicity :
    umouUnsignedFloorCoeff 3 (1 / 3) = (4 / 3 : ℝ) ∧
    umouUnsignedFloorCoeff 4 (1 / 4) = (3 / 2 : ℝ) ∧
    (4 / 3 : ℚ) < 3 / 2 ∧
    (42 / 13 : ℚ) < 323 / 91 := by
  dsimp [umouUnsignedFloorCoeff]
  norm_num

theorem umou_optimal_packet_and_signed_dispersion_iff (etaDisp : ℝ) :
    let gammaStar := (209 / 182 : ℝ)
    umouBoundaryS3Exponent gammaStar = (323 / 91 : ℝ) ∧
    umouSignedQuarticExponent gammaStar 0 = (1355 / 364 : ℝ) ∧
    (umouSignedQuarticExponent gammaStar etaDisp ≤ (323 / 91 : ℝ) ↔
      (7 / 3 : ℝ) ≤ etaDisp) := by
  dsimp [umouBoundaryS3Exponent, umouSignedQuarticExponent]
  refine ⟨by norm_num, by norm_num, ?_⟩
  constructor <;> intro h <;> linarith

end Goldbach.UmouBilinearIncidenceAudit
