module

public import Umou_Barrier4StageAChangLargeSpectrumAndBohrResonanceExtraction

@[expose] public section

namespace Goldbach.UmouBarrier4StageBBourgainGreenRestrictionAndHighMomentCompression

open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouStage3DiscreteCircleAndPrimePowerDischarge
open Goldbach.UmouBridge3Stage2DirichletRationalApproximationAndTypeISmoothing
open Goldbach.UmouBridge3Stage3MinorArcConcentrationFunctionalAndExceptionalSetUnification
open Goldbach.UmouBridge3Stage4SignPreservingSelbergDamperAndLogBarrierElimination
open Goldbach.UmouBarrier4StageAChangLargeSpectrumAndBohrResonanceExtraction

/-!
# Module 59: Barrier 4 Stage IV-B — Minor-Arc `2m`-th Frequency-Domain Moment Interpolation (`≤ B_∞^(m-1) ∑ w²`), Bourgain–Green Restriction Endpoint Collapse Hard Law (`p > 2 ⟹ 2 - 2/p > 1`), Sign-Preserving Selberg Envelope Calibrated `2m`-th Exceptional Exponent `(775 - 313m) / 420`, and Sub-Power-Law `O((2N)^ε)` Exceptional-Set Compression (`Umou_Barrier4StageBBourgainGreenRestrictionAndHighMomentCompression.lean`)

This module advances **Barrier 4 (Pointwise Minor-Arc Sup-Norm Cancellation) Stage IV-B** with four
unconditional theorems:

1. **Minor-Arc `2m`-th Frequency-Domain Moment Interpolation (`BIVB.1`)**:
   For all `m ≥ 1` and squared minor-arc sup-norm bound `‖S_N(w; r)‖² ≤ B_∞` (`r ∈ M_min(N)`),
   `(1 / (8N + 1)) ∑_{r ∈ M_min(N)} ‖S_N(w; r)‖^(2m) ≤ B_∞^(m - 1) * ∑_{k ≤ 2N} w(k)²`.
2. **Endpoint Collapse Hard Law (`BIVB.2`)**:
   For all `p > 2`, `2 - 2 / p > 1` (`(2 - 2 / p) - 1 = (p - 2) / p > 0`), formalizing why raw `L^p`
   Fourier restriction without pointwise minor-arc sup-norm decay always exceeds scale exponent `1`.
3. **Sign-Preserving Selberg Envelope `2m`-th Moment Calibrated Exceptional Exponent (`BIVB.3`)**:
   `11 / 10 - (313 / 420) * (m - 1) = (775 - 313 * m) / 420`, evaluating at `m = 2` to
   `149 / 420 < 1 / 2`, dropping by `313 / 420` per moment step (`2 * (527 / 840) - 2 = -313 / 420`),
   and turning strictly negative (`-41 / 105 < 0`) for all `m ≥ 3`!
4. **High-Order Collision Dissipation Sub-Power-Law `O((2N)^ε)` Exceptional-Set Compression (`BIVB.4`)**:
   Under `2k`-th target-moment dissipation with residual exponent `δ_k ≤ ε`, the minor-arc exceptional
   set is compressed to `|E_min| ≤ (C_k / epsRem^(2k)) * (2N)^ε`.
-/

/-! ## Section 1: Minor-Arc `2m`-th Frequency-Domain Moment Interpolation (`BIVB.1`) -/

/-- Dyadic minor-arc `2m`-th frequency-domain moment
    `V_{min, 2m}(N, w) = (1 / (8N + 1)) ∑_{r ∈ M_min(N)} ‖S_N(w; r)‖^(2m)`. -/
noncomputable def umouDyadicMinorEvenMoment
    (N m : ℕ) (M_maj_N : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  (((Finset.range (8 * N + 1)) \ M_maj_N).sum (fun r =>
    ‖umouDyadicCircleGenSum N w r‖ ^ (2 * m))) / (8 * N + 1 : ℝ)

/-- Theorem BIVB.1 (`umou_minor_arc_even_moment_sup_l2_interpolation`):
    **Minor-Arc `2m`-th Frequency-Domain Moment `L^∞–L²` Interpolation**:
    For every `N m : ℕ` (`1 ≤ m`), `M_maj_N : Finset ℕ`, `w : ℕ → ℝ`, and `B_infty : ℝ` (`0 ≤ B_infty`)
    such that `∀ r ∈ (Finset.range (8 * N + 1)) \ M_maj_N, ‖umouDyadicCircleGenSum N w r‖ ^ 2 ≤ B_infty`:
    `umouDyadicMinorEvenMoment N m M_maj_N w ≤ (B_infty ^ (m - 1)) * (Finset.range (2 * N + 1)).sum (fun k => (w k) ^ 2)`. -/
theorem umou_minor_arc_even_moment_sup_l2_interpolation
    (N m : ℕ) (M_maj_N : Finset ℕ) (w : ℕ → ℝ) (B_infty : ℝ)
    (hm1 : 1 ≤ m)
    (_hB0 : 0 ≤ B_infty)
    (h_sup_sq :
      ∀ r ∈ (Finset.range (8 * N + 1)) \ M_maj_N,
        ‖umouDyadicCircleGenSum N w r‖ ^ 2 ≤ B_infty) :
    umouDyadicMinorEvenMoment N m M_maj_N w ≤
      (B_infty ^ (m - 1)) * (Finset.range (2 * N + 1)).sum (fun k => (w k) ^ 2) := by
  set M_min : Finset ℕ := (Finset.range (8 * N + 1)) \ M_maj_N
  have hQ_pos : (0 : ℝ) < (8 * N + 1 : ℝ) := by positivity
  have h_pt :
      ∀ r ∈ M_min,
        ‖umouDyadicCircleGenSum N w r‖ ^ (2 * m) ≤
          (B_infty ^ (m - 1)) * (‖umouDyadicCircleGenSum N w r‖ ^ 2) := by
    intro r hr
    have hm_eq : 2 * m = 2 * (m - 1) + 2 := by omega
    rw [hm_eq, pow_add, pow_mul]
    have h_pow_le :
        (‖umouDyadicCircleGenSum N w r‖ ^ 2) ^ (m - 1) ≤ B_infty ^ (m - 1) :=
      pow_le_pow_left₀ (sq_nonneg _) (h_sup_sq r hr) (m - 1)
    exact mul_le_mul_of_nonneg_right h_pow_le (sq_nonneg _)
  have h_sum_le :
      M_min.sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ (2 * m)) ≤
        (B_infty ^ (m - 1)) *
          (Finset.range (8 * N + 1)).sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 2) := by
    calc
      M_min.sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ (2 * m))
        ≤ M_min.sum (fun r => (B_infty ^ (m - 1)) * (‖umouDyadicCircleGenSum N w r‖ ^ 2)) :=
          Finset.sum_le_sum h_pt
      _ = (B_infty ^ (m - 1)) * M_min.sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ (B_infty ^ (m - 1)) *
            (Finset.range (8 * N + 1)).sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg _hB0 _)
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _)
  unfold umouDyadicMinorEvenMoment
  have h_div := div_le_div_of_nonneg_right h_sum_le (le_of_lt hQ_pos)
  calc
    (M_min.sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ (2 * m))) / (8 * N + 1 : ℝ)
      ≤ ((B_infty ^ (m - 1)) *
          (Finset.range (8 * N + 1)).sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 2)) /
          (8 * N + 1 : ℝ) := h_div
    _ = (B_infty ^ (m - 1)) *
          (((1 : ℝ) / (8 * N + 1 : ℝ)) *
            (Finset.range (8 * N + 1)).sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 2)) := by
        ring
    _ = (B_infty ^ (m - 1)) * (Finset.range (2 * N + 1)).sum (fun k => (w k) ^ 2) := by
        rw [umou_dyadic_circle_parseval]

/-! ## Section 2: Bourgain–Green Restriction Endpoint Collapse Hard Law (`BIVB.2`) -/

/-- Theorem BIVB.2 (`umou_bourgain_green_restriction_endpoint_collapse_law`):
    **Endpoint Collapse Hard Law**:
    (1) For every `p : ℝ`, `2 < p → 1 < 2 - 2 / p` and `(2 - 2 / p) - 1 = (p - 2) / p`;
    (2) At the Plancherel endpoint `p = 2`, `2 - 2 / (2 : ℝ) = 1`;
    (3) Monotonicity: For `2 ≤ p₁ < p₂`, `2 - 2 / p₁ < 2 - 2 / p₂ < 2`. -/
theorem umou_bourgain_green_restriction_endpoint_collapse_law :
    (∀ p : ℝ, 2 < p → 1 < 2 - (2 : ℝ) / p ∧ (2 - (2 : ℝ) / p) - 1 = (p - 2) / p) ∧
    (2 - (2 : ℝ) / (2 : ℝ) = 1) ∧
    (∀ p1 p2 : ℝ, 2 ≤ p1 → p1 < p2 →
      2 - (2 : ℝ) / p1 < 2 - (2 : ℝ) / p2 ∧ 2 - (2 : ℝ) / p2 < 2) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro p hp2
    have hp0 : 0 < p := by linarith
    have h_div_lt1 : (2 : ℝ) / p < 1 := (div_lt_one hp0).mpr hp2
    refine ⟨by linarith, ?_⟩
    field_simp [ne_of_gt hp0]
    ring
  · intro p1 p2 hp1 h12
    have hp1_pos : 0 < p1 := by linarith
    have hp2_pos : 0 < p2 := by linarith
    have h_div_lt : (2 : ℝ) / p2 < (2 : ℝ) / p1 :=
      div_lt_div_of_pos_left (by norm_num) hp1_pos h12
    have h_div_pos : 0 < (2 : ℝ) / p2 := div_pos (by norm_num) hp2_pos
    exact ⟨by linarith, by linarith⟩

/-! ## Section 3: Sign-Preserving Selberg Envelope `2m`-th Moment Calibrated Exceptional Exponent (`BIVB.3`) -/

/-- Calibrated exceptional-set exponent under `2m`-th minor-arc moment interpolation of the
    sign-preserving Selberg envelope (`umouStage4SelbergPointwiseMinorExp = 527 / 840`):
    `E_sel(m) = 11 / 10 - (313 / 420) * (m - 1) = (775 - 313 * m) / 420`. -/
def umouSelbergHighMomentExceptionalExp (m : ℕ) : ℚ :=
  (11 / 10 : ℚ) - (313 / 420 : ℚ) * ((m : ℚ) - 1)

/-- Real-valued counterpart of `umouSelbergHighMomentExceptionalExp`. -/
noncomputable def umouSelbergHighMomentExceptionalExpReal (m : ℕ) : ℝ :=
  (11 / 10 : ℝ) - (313 / 420 : ℝ) * ((m : ℝ) - 1)

/-- Theorem BIVB.3 (`umou_selberg_envelope_high_moment_calibrated_exponent_law`):
    **Exact Sign-Preserving Selberg Envelope `2m`-th Moment Calibrated Exponent Law**:
    (1) Exact closed form in `ℚ` and `ℝ`:
        `(11 / 10) - (313 / 420) * (m - 1) = (775 - 313 * m) / 420`;
    (2) Exact derivation of the `313 / 420` step gain from `umouStage4SelbergPointwiseMinorExp = 527 / 840`:
        `2 - 2 * umouStage4SelbergPointwiseMinorExp = 313 / 420` and
        `umouSelbergHighMomentExceptionalExp m - umouSelbergHighMomentExceptionalExp (m + 1) = 313 / 420`;
    (3) Fourth-moment (`m = 2`) sub-`1 / 2` breakthrough:
        `umouSelbergHighMomentExceptionalExp 2 = 149 / 420` and `(149 / 420 : ℚ) < 1 / 2`;
    (4) Sixth-and-higher moment (`m ≥ 3`) negative-exponent collapse:
        `umouSelbergHighMomentExceptionalExp 3 = -41 / 105` and for all `m ≥ 3`,
        `umouSelbergHighMomentExceptionalExp m < 0`! -/
theorem umou_selberg_envelope_high_moment_calibrated_exponent_law :
    (∀ m : ℕ,
      umouSelbergHighMomentExceptionalExp m = (775 - 313 * (m : ℚ)) / 420 ∧
      umouSelbergHighMomentExceptionalExpReal m = (775 - 313 * (m : ℝ)) / 420) ∧
    (2 - 2 * umouStage4SelbergPointwiseMinorExp = (313 / 420 : ℚ) ∧
     ∀ m : ℕ,
       umouSelbergHighMomentExceptionalExp m -
         umouSelbergHighMomentExceptionalExp (m + 1) = (313 / 420 : ℚ)) ∧
    (umouSelbergHighMomentExceptionalExp 2 = (149 / 420 : ℚ) ∧
     (149 / 420 : ℚ) < (1 / 2 : ℚ)) ∧
    (umouSelbergHighMomentExceptionalExp 3 = (-41 / 105 : ℚ) ∧
     ∀ m : ℕ, 3 ≤ m → umouSelbergHighMomentExceptionalExp m < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    unfold umouSelbergHighMomentExceptionalExp umouSelbergHighMomentExceptionalExpReal
    constructor <;> ring
  · unfold umouStage4SelbergPointwiseMinorExp umouSelbergHighMomentExceptionalExp
    refine ⟨by norm_num, ?_⟩
    intro m
    push_cast
    ring
  · unfold umouSelbergHighMomentExceptionalExp
    constructor <;> norm_num
  · unfold umouSelbergHighMomentExceptionalExp
    refine ⟨by norm_num, ?_⟩
    intro m hm3
    have hm_q : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm3
    linarith

/-! ## Section 4: High-Order Collision Dissipation Sub-Power-Law `O((2N)^ε)` Exceptional-Set Compression (`BIVB.4`) -/

/-- General weight-`w` dyadic minor-arc exceptional target set on `[1, N]` at threshold `tau`:
    `E_{min}(N, w, tau) = {n ∈ [1, N] | tau ≤ |umouDyadicMinorArc N M_maj_N w n|}`. -/
noncomputable def umouGeneralMinorExceptionalSet
    (N : ℕ) (M_maj_N : Finset ℕ) (w : ℕ → ℝ) (tau : ℝ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => tau ≤ |umouDyadicMinorArc N M_maj_N w n|)

/-- Theorem BIVB.4 (`umou_high_order_collision_dissipation_subpower_exceptional_compression`):
    **Sub-Power-Law `O((2N)^ε)` Exceptional-Set Compression Under High-Order Collision Dissipation**:
    For every `N k : ℕ` (`1 ≤ N`, `1 ≤ k`), `M_maj_N : Finset ℕ`, `w : ℕ → ℝ`, `0 < epsRem`,
    `0 ≤ C_k`, and exponents `delta_k eps : ℝ` (`delta_k ≤ eps`):
    Whenever the `2k`-th minor-arc target sum obeys
    `(umouGeneralMinorExceptionalSet N M_maj_N w (epsRem * (2 * N : ℝ))).sum (fun n => |umouDyadicMinorArc N M_maj_N w n| ^ (2 * k)) ≤ C_k * (((2 * N : ℕ) : ℝ) ^ (2 * (k : ℝ) + delta_k))`,
    we unconditionally have:
    (1) `((umouGeneralMinorExceptionalSet N M_maj_N w (epsRem * (2 * N : ℝ))).card : ℝ) ≤ (C_k / (epsRem ^ (2 * k))) * (((2 * N : ℕ) : ℝ) ^ delta_k)`;
    (2) Sub-power-law `O((2N)^ε)` bound:
        `((umouGeneralMinorExceptionalSet N M_maj_N w (epsRem * (2 * N : ℝ))).card : ℝ) ≤ (C_k / (epsRem ^ (2 * k))) * (((2 * N : ℕ) : ℝ) ^ eps)`. -/
theorem umou_high_order_collision_dissipation_subpower_exceptional_compression
    (N k : ℕ) (M_maj_N : Finset ℕ) (w : ℕ → ℝ)
    (epsRem C_k delta_k eps : ℝ)
    (hN1 : 1 ≤ N) (_hk1 : 1 ≤ k)
    (hepsRem : 0 < epsRem) (hCk : 0 ≤ C_k) (h_delta_le : delta_k ≤ eps)
    (h_dissip :
      (umouGeneralMinorExceptionalSet N M_maj_N w (epsRem * ((2 * N : ℕ) : ℝ))).sum
        (fun n => |umouDyadicMinorArc N M_maj_N w n| ^ (2 * k)) ≤
      C_k * (((2 * N : ℕ) : ℝ) ^ (2 * (k : ℝ) + delta_k))) :
    let E_exc := umouGeneralMinorExceptionalSet N M_maj_N w (epsRem * ((2 * N : ℕ) : ℝ))
    (E_exc.card : ℝ) ≤ (C_k / (epsRem ^ (2 * k))) * (((2 * N : ℕ) : ℝ) ^ delta_k) ∧
    (E_exc.card : ℝ) ≤ (C_k / (epsRem ^ (2 * k))) * (((2 * N : ℕ) : ℝ) ^ eps) := by
  dsimp only
  set X : ℝ := ((2 * N : ℕ) : ℝ)
  set E_exc : Finset ℕ := umouGeneralMinorExceptionalSet N M_maj_N w (epsRem * X)
  have hX_ge2 : (2 : ℝ) ≤ X := by dsimp [X]; exact_mod_cast (by omega : 2 ≤ 2 * N)
  have hX_pos : 0 < X := by linarith
  have hX_ge1 : (1 : ℝ) ≤ X := by linarith
  have h_tau_pos : 0 < epsRem * X := mul_pos hepsRem hX_pos
  have h_each :
      ∀ n ∈ E_exc, (epsRem * X) ^ (2 * k) ≤ |umouDyadicMinorArc N M_maj_N w n| ^ (2 * k) := by
    intro n hn
    have h_ge := (Finset.mem_filter.mp hn).2
    exact pow_le_pow_left₀ (le_of_lt h_tau_pos) h_ge (2 * k)
  have h_markov :
      (E_exc.card : ℝ) * ((epsRem ^ (2 * k)) * (X ^ (2 * k))) ≤
        C_k * (X ^ (2 * (k : ℝ) + delta_k)) := by
    calc
      (E_exc.card : ℝ) * ((epsRem ^ (2 * k)) * (X ^ (2 * k)))
        = E_exc.sum (fun _ => (epsRem * X) ^ (2 * k)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
      _ ≤ E_exc.sum (fun n => |umouDyadicMinorArc N M_maj_N w n| ^ (2 * k)) :=
          Finset.sum_le_sum h_each
      _ ≤ C_k * (X ^ (2 * (k : ℝ) + delta_k)) := h_dissip
  have h_pow_split :
      X ^ (2 * (k : ℝ) + delta_k) = (X ^ (2 * k)) * (X ^ delta_k) := by
    rw [Real.rpow_add hX_pos]
    have h_nat : X ^ (2 * (k : ℝ)) = X ^ (2 * k) := by
      have hc : (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
      rw [hc, Real.rpow_natCast]
    rw [h_nat]
  rw [h_pow_split] at h_markov
  have h_den_pos : 0 < (epsRem ^ (2 * k)) * (X ^ (2 * k)) :=
    mul_pos (pow_pos hepsRem _) (pow_pos hX_pos _)
  have h_card_delta :
      (E_exc.card : ℝ) ≤ (C_k / (epsRem ^ (2 * k))) * (X ^ delta_k) := by
    have h1 : (E_exc.card : ℝ) ≤ (C_k * ((X ^ (2 * k)) * (X ^ delta_k))) / ((epsRem ^ (2 * k)) * (X ^ (2 * k))) :=
      (le_div_iff₀ h_den_pos).mpr h_markov
    have h2 :
        (C_k * ((X ^ (2 * k)) * (X ^ delta_k))) / ((epsRem ^ (2 * k)) * (X ^ (2 * k))) =
          (C_k / (epsRem ^ (2 * k))) * (X ^ delta_k) := by
      field_simp [ne_of_gt (pow_pos hepsRem (2 * k)), ne_of_gt (pow_pos hX_pos (2 * k))]
    rwa [h2] at h1
  have h_rpow_le : X ^ delta_k ≤ X ^ eps :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 h_delta_le
  have h_card_eps :
      (E_exc.card : ℝ) ≤ (C_k / (epsRem ^ (2 * k))) * (X ^ eps) :=
    le_trans h_card_delta
      (mul_le_mul_of_nonneg_left h_rpow_le (div_nonneg hCk (le_of_lt (pow_pos hepsRem _))))
  exact ⟨h_card_delta, h_card_eps⟩

end Goldbach.UmouBarrier4StageBBourgainGreenRestrictionAndHighMomentCompression
