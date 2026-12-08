module

public import Umou_SemiprimeKuznetsovAudit

@[expose] public section

namespace Goldbach.UmouParityWallPhase1Audit

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouConditionalGoldbachSynthesis
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouSemiprimeKuznetsovAudit

def umouBourgainWattSI4 : ℚ := 1685 / 2702

def umouPhase1ClosedFreqCeiling : ℚ := 190491 / 210625

def umouPhase1UpperWingFreqCeiling : ℚ := 108852 / 109525

def umouPhase1HybridSI6 : ℚ := 3782 / 4053

def umouPhase1DFPHighSigmaThreshold : ℚ := 321692483 / 324048088

theorem umou_phase1_l3_polytope_exact_confinement
    (b1 b2 b3 sSmall : ℝ)
    (h_s_nonneg : 0 ≤ sSmall)
    (h_ord12 : b2 ≤ b1)
    (h_ord23 : b3 ≤ b2)
    (_h_pair12 : (6123 / 10000 : ℝ) < b1 + b2)
    (h_pair13 : (6123 / 10000 : ℝ) < b1 + b3)
    (h_pair23 : (6123 / 10000 : ℝ) < b2 + b3)
    (h_sum3 : b1 + b2 + b3 + sSmall = 1) :
    (b1 < (3877 / 10000 : ℝ)) ∧
    ((6123 / 20000 : ℝ) < b2 ∧ b2 < (3877 / 10000 : ℝ)) ∧
    ((1123 / 5000 : ℝ) < b3 ∧ b3 ≤ (1 / 3 : ℝ)) ∧
    (b1 - b3 < (1631 / 10000 : ℝ)) := by
  refine ⟨by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩

theorem umou_phase1_bourgain_watt_frequency_expansion (tau : ℝ) :
    (423 / 500 : ℚ) < umouPhase1ClosedFreqCeiling ∧
    (umouPhase1ClosedFreqCeiling - 423 / 500) / (1 - 423 / 500) = 49209 / 129745 ∧
    (umouBourgainWattSI4 - 141 / 250) / (2 / 3 - 141 / 250) = 60402 / 104027 ∧
    (2 + (250 / 91 : ℝ) * (1685 / 2702 : ℝ) * tau ≤ (323 / 91 : ℝ) ↔
      tau ≤ (190491 / 210625 : ℝ)) ∧
    (2 + (5 / 2 : ℝ) * (1685 / 2702 : ℝ) * tau ≤ (323 / 91 : ℝ) ↔
      tau ≤ (108852 / 109525 : ℝ)) := by
  dsimp [umouPhase1ClosedFreqCeiling, umouBourgainWattSI4]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

theorem umou_phase1_jutila_ivic_l2_and_subconvex_sixth_moment (sigma : ℝ) :
    (91 / 250 : ℚ) * (423 / 364) = 423 / 1000 ∧
    (423 / 1000 : ℚ) - 1 / 3 = 269 / 3000 ∧
    (423 / 1000 : ℚ) - 1 / 5 = 223 / 1000 ∧
    2 * (13 / 84 : ℚ) + umouBourgainWattSI4 = umouPhase1HybridSI6 ∧
    (41 / 42 : ℚ) - umouPhase1HybridSI6 = 349 / 8106 ∧
    umouPhase1DFPHighSigmaThreshold < (723 / 728 : ℚ) ∧
    ((250 / 91 : ℝ) * (2 - 520 / 445121) + 6 - 8 * sigma ≤ (323 / 91 : ℝ) ↔
      (321692483 / 324048088 : ℝ) ≤ sigma) := by
  dsimp [umouBourgainWattSI4, umouPhase1HybridSI6, umouPhase1DFPHighSigmaThreshold]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  constructor <;> intro h <;> linarith

theorem umou_phase1_multipacket_and_phase2_target_synthesis
    (N0 : ℕ)
    (deltaTypeIIX varthetaTop9Pct thetaGoldbach invTheta : ℝ)
    (h_lock_a_type2 : (123 / 2500 : ℝ) ≤ deltaTypeIIX)
    (h_phase2_top_sliver : varthetaTop9Pct ≤ (141 / 250 : ℝ))
    (h_inv_pos : 0 < invTheta)
    (h_recip : thetaGoldbach * invTheta = 1)
    (h_level_link :
      umouHolderEffectiveRP (2 / 5) (2 / 5) ((1 / 10 : ℝ) + deltaTypeIIX) ≤ (127 / 1250 : ℝ) →
      (6123 / 10000 : ℝ) ≤ thetaGoldbach)
    (h_phase1_stratified_bridge :
      (2 + (250 / 91 : ℝ) * (1685 / 2702 : ℝ) * (190491 / 210625 : ℝ) ≤ (323 / 91 : ℝ)) →
      (2 + (250 / 91 : ℝ) * varthetaTop9Pct ≤ (323 / 91 : ℝ)) →
      0 < umouNetGoldbachSurplus invTheta →
      ∀ n : ℕ, N0 ≤ 2 * n → umouPrimePowerPairError n < umouFullChebyshevPairSum n)
    (h_finite_cert : ∀ n : ℕ, 2 ≤ n → 2 * n < N0 → 0 < umouR2 n) :
    (∀ tau rho : ℝ, tau ≤ 1 → (109 / 250 : ℝ) ≤ rho →
      2 + (250 / 91 : ℝ) * (tau - rho) ≤ (323 / 91 : ℝ)) ∧
    (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧
    UmouStrongGoldbachConjecture := by
  refine ⟨?_, ?_⟩
  · intro tau rho h_tau h_rho
    linarith
  · have h_bw_band :
        2 + (250 / 91 : ℝ) * (1685 / 2702 : ℝ) * (190491 / 210625 : ℝ) ≤ (323 / 91 : ℝ) := by
      norm_num
    have h_rp : umouHolderEffectiveRP (2 / 5) (2 / 5) ((1 / 10 : ℝ) + deltaTypeIIX) ≤ (127 / 1250 : ℝ) :=
      (umou_semiprime_dispersion_type_two_residual deltaTypeIIX).2.2.mpr h_lock_a_type2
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
          (h_phase1_stratified_bridge h_bw_band h_top_sliver h_surplus n h_large)).1
      · push Not at h_large
        exact h_finite_cert n hn2 h_large
    refine ⟨h_all_r2, ?_⟩
    intro n hn2
    exact (umou_r2_pos_iff_strong_goldbach n).mp (h_all_r2 n hn2)

end Goldbach.UmouParityWallPhase1Audit
