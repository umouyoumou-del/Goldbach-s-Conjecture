module

public import Umou_ConditionalGoldbachSynthesis

@[expose] public section

namespace Goldbach.UmouGoldbachPrimeSpecAudit

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouBilinearIncidenceAudit
open Goldbach.UmouConditionalGoldbachSynthesis

def UmouStrongGoldbachAt (n : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n

def UmouStrongGoldbachConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → UmouStrongGoldbachAt n

def UmouSoundPrimeSupport (R_goldbach : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ¬ UmouStrongGoldbachAt n → R_goldbach (2 * n) ≤ 0

theorem umou_concrete_prime_spec_sanity_check :
    UmouStrongGoldbachAt 2 ∧ UmouStrongGoldbachAt 3 := by
  unfold UmouStrongGoldbachAt
  constructor
  · refine ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨3, 3, by norm_num, by norm_num, by norm_num⟩

theorem umou_positive_representation_implies_prime_pair
    (R_goldbach : ℕ → ℝ)
    (h_sound : UmouSoundPrimeSupport R_goldbach)
    (n : ℕ)
    (h_pos : 0 < R_goldbach (2 * n)) :
    UmouStrongGoldbachAt n := by
  by_contra h_none
  have h_nonpos : R_goldbach (2 * n) ≤ 0 := h_sound n h_none
  linarith

theorem umou_verified_nat_prime_conditional_goldbach
    (N0 : ℕ)
    (R_goldbach : ℕ → ℝ)
    (deltaL4 etaDisp thetaGoldbach invTheta : ℝ)
    (h_sound : UmouSoundPrimeSupport R_goldbach)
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
    UmouStrongGoldbachConjecture := by
  intro n hn2
  have h_pos : 0 < R_goldbach (2 * n) :=
    umou_conditional_strong_goldbach_master_theorem
      N0 R_goldbach deltaL4 etaDisp thetaGoldbach invTheta
      h_lock_a_l4 h_lock_b_disp h_inv_pos h_recip
      h_level_link h_asymptotic_bridge h_finite_cert n hn2
  exact umou_positive_representation_implies_prime_pair R_goldbach h_sound n h_pos

end Goldbach.UmouGoldbachPrimeSpecAudit
