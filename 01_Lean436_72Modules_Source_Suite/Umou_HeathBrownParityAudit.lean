module

public import Umou_CubicCollarAudit

@[expose] public section

namespace Goldbach.UmouHeathBrownParityAudit

open Goldbach.UmouGoldbachPrimeSpecAudit

def umouR2 (n : ℕ) : ℕ :=
  ((Finset.range (2 * n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (2 * n - p))).card

theorem umou_r2_pos_iff_strong_goldbach (n : ℕ) :
    0 < umouR2 n ↔ UmouStrongGoldbachAt n := by
  unfold umouR2 UmouStrongGoldbachAt
  rw [Finset.card_pos]
  constructor
  · rintro ⟨p, hp⟩
    rw [Finset.mem_filter, Finset.mem_range] at hp
    refine ⟨p, 2 * n - p, hp.2.1, hp.2.2, ?_⟩
    omega
  · rintro ⟨p, q, hp, hq, hpq⟩
    refine ⟨p, ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hp, ?_⟩
    have hq_eq : 2 * n - p = q := by omega
    rw [hq_eq]
    exact hq

noncomputable def umouPrimeLogWeight (k : ℕ) : ℝ :=
  if Nat.Prime k then Real.log k else 0

noncomputable def umouFullChebyshevPairSum (n : ℕ) : ℝ :=
  (Finset.range (2 * n + 1)).sum (fun k =>
    (ArithmeticFunction.vonMangoldt k : ℝ) * (ArithmeticFunction.vonMangoldt (2 * n - k) : ℝ))

noncomputable def umouPrimeLogPairSum (n : ℕ) : ℝ :=
  (Finset.range (2 * n + 1)).sum (fun k =>
    umouPrimeLogWeight k * umouPrimeLogWeight (2 * n - k))

noncomputable def umouPrimePowerPairError (n : ℕ) : ℝ :=
  umouFullChebyshevPairSum n - umouPrimeLogPairSum n

theorem umou_chebyshev_dominates_prime_powers_implies_r2_pos
    (n : ℕ)
    (h_gt : umouPrimePowerPairError n < umouFullChebyshevPairSum n) :
    0 < umouR2 n ∧ UmouStrongGoldbachAt n := by
  have h_pos_prime_sum : 0 < umouPrimeLogPairSum n := by
    unfold umouPrimePowerPairError at h_gt
    linarith
  have h_r2_pos : 0 < umouR2 n := by
    by_contra h_not_pos
    have h_zero_sum : umouPrimeLogPairSum n = 0 := by
      unfold umouPrimeLogPairSum
      apply Finset.sum_eq_zero
      intro k hk_mem
      by_cases hk : Nat.Prime k
      · by_cases hnk : Nat.Prime (2 * n - k)
        · exfalso
          apply h_not_pos
          unfold umouR2
          rw [Finset.card_pos]
          exact ⟨k, Finset.mem_filter.mpr ⟨hk_mem, hk, hnk⟩⟩
        · simp [umouPrimeLogWeight, hnk]
      · simp [umouPrimeLogWeight, hk]
    linarith
  exact ⟨h_r2_pos, (umou_r2_pos_iff_strong_goldbach n).mp h_r2_pos⟩

theorem umou_heath_brown_order6_ring_identity {R : Type*} [CommRing R] (f z m : R) :
    f - f * (1 - z * m) ^ 6 =
      6 * f * z * m -
      15 * f * z ^ 2 * m ^ 2 +
      20 * f * z ^ 3 * m ^ 3 -
      15 * f * z ^ 4 * m ^ 4 +
      6 * f * z ^ 5 * m ^ 5 -
      f * z ^ 6 * m ^ 6 := by
  ring

theorem umou_von_mangoldt_dirichlet_hb6 (z mTrun : ArithmeticFunction ℝ) :
    ArithmeticFunction.vonMangoldt -
      ArithmeticFunction.vonMangoldt * (1 - z * mTrun) ^ 6 =
      6 * ArithmeticFunction.vonMangoldt * z * mTrun -
      15 * ArithmeticFunction.vonMangoldt * z ^ 2 * mTrun ^ 2 +
      20 * ArithmeticFunction.vonMangoldt * z ^ 3 * mTrun ^ 3 -
      15 * ArithmeticFunction.vonMangoldt * z ^ 4 * mTrun ^ 4 +
      6 * ArithmeticFunction.vonMangoldt * z ^ 5 * mTrun ^ 5 -
      ArithmeticFunction.vonMangoldt * z ^ 6 * mTrun ^ 6 :=
  umou_heath_brown_order6_ring_identity ArithmeticFunction.vonMangoldt z mTrun

theorem umou_collar_holder_scale_conservation (gamma : ℝ) :
    (1 / 2 : ℝ) * (3 * gamma) + (1 / 2 : ℝ) * (6 - (5 / 2 : ℝ) * gamma + (1 / 2 : ℝ) * gamma) =
      3 + (1 / 2 : ℝ) * gamma ∧
    (2 / 3 : ℝ) * (2 * gamma) + (1 / 3 : ℝ) * (9 - (5 / 2 : ℝ) * gamma) =
      3 + (1 / 2 : ℝ) * gamma := by
  constructor <;> ring

noncomputable def umouPrefixSum : ℕ → List ℝ → ℝ
  | 0, _ => 0
  | _, [] => 0
  | k + 1, x :: tl => x + umouPrefixSum k tl

theorem umou_prefix_sum_full (xs : List ℝ) :
    umouPrefixSum xs.length xs = xs.sum := by
  induction xs with
  | nil => simp [umouPrefixSum]
  | cons x tl ih => simp [umouPrefixSum, ih]

theorem umou_greedy_prefix_hits_good_zone
    (A B : ℝ)
    (xs : List ℝ)
    (s0 : ℝ)
    (h_lt : s0 < A)
    (h_steps : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ B - A)
    (h_cross : A ≤ s0 + xs.sum) :
    ∃ k : ℕ, k ≤ xs.length ∧ A ≤ s0 + umouPrefixSum k xs ∧ s0 + umouPrefixSum k xs ≤ B := by
  induction xs generalizing s0 with
  | nil =>
    simp at h_cross
    linarith
  | cons x tl ih =>
    have hx : 0 ≤ x ∧ x ≤ B - A := h_steps x (by simp)
    have htl : ∀ y ∈ tl, 0 ≤ y ∧ y ≤ B - A := by
      intro y hy
      exact h_steps y (by simp [hy])
    by_cases h_hit : A ≤ s0 + x
    · refine ⟨1, by simp, ?_, ?_⟩
      · simp [umouPrefixSum]
        linarith
      · simp [umouPrefixSum]
        linarith
    · push Not at h_hit
      have h_cross' : A ≤ (s0 + x) + tl.sum := by
        simp at h_cross
        linarith
      rcases ih (s0 + x) h_hit htl h_cross' with ⟨k, hk_len, hk_lo, hk_hi⟩
      refine ⟨k + 1, by simp [hk_len], ?_, ?_⟩
      · simp [umouPrefixSum]
        linarith
      · simp [umouPrefixSum]
        linarith

theorem umou_heath_brown_k6_l4_and_l3_bounds
    (a1 a2 a3 a4 b1 b2 b3 sSmall : ℝ)
    (h_ord12 : a2 ≤ a1)
    (h_ord23 : a3 ≤ a2)
    (h_ord34 : a4 ≤ a3)
    (h_a4_gt : (2246 / 10000 : ℝ) < a4)
    (h_sum4 : a1 + a2 + a3 + a4 ≤ 1)
    (h_pair12 : (6123 / 10000 : ℝ) < b1 + b2)
    (h_pair13 : (6123 / 10000 : ℝ) < b1 + b3)
    (h_pair23 : (6123 / 10000 : ℝ) < b2 + b3)
    (h_sum3 : b1 + b2 + b3 + sSmall = 1) :
    ((191 / 1500 : ℚ) < 2246 / 10000) ∧
    ((3877 / 10000 : ℝ) ≤ a3 + a4 ∧ a3 + a4 ≤ (6123 / 10000 : ℝ)) ∧
    ((18369 / 20000 : ℝ) < b1 + b2 + b3 ∧ sSmall < (1631 / 20000 : ℝ)) := by
  refine ⟨by norm_num, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem umou_smooth_core_frequency_and_motohashi_gl3_audit
    (sigma varthetaSI vartheta6 : ℝ) :
    (91 / 250 : ℚ) * (423 / 182) = 423 / 500 ∧
    ((500 / 91 : ℝ) + 6 - 8 * sigma ≤ (323 / 91 : ℝ) ↔ (723 / 728 : ℝ) ≤ sigma) ∧
    (2 + (250 / 91 : ℝ) * varthetaSI ≤ (323 / 91 : ℝ) ↔ varthetaSI ≤ (141 / 250 : ℝ)) ∧
    (2 / 3 : ℚ) - 141 / 250 = 77 / 750 ∧
    ((3 / 2 : ℝ) + (250 / 91 : ℝ) * vartheta6 ≤ (323 / 91 : ℝ) ↔ vartheta6 ≤ (373 / 500 : ℝ)) := by
  refine ⟨by norm_num, ?_, ?_, by norm_num, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

end Goldbach.UmouHeathBrownParityAudit
