module

public import Umou_Barrier3StageCEffectiveThresholdAndSingleBarrierFinale

@[expose] public section

namespace Goldbach.UmouBarrier4StageAChangLargeSpectrumAndBohrResonanceExtraction

open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouStage3DiscreteCircleAndPrimePowerDischarge
open Goldbach.UmouBarrier1StageBPrimeWindowLargeSieveAndAlmostAllSemiprimeStripping
open Goldbach.UmouBridge3Stage2DirichletRationalApproximationAndTypeISmoothing
open Goldbach.UmouBridge3Stage3MinorArcConcentrationFunctionalAndExceptionalSetUnification
open Goldbach.UmouBarrier3StageCEffectiveThresholdAndSingleBarrierFinale

/-!
# Module 58: Barrier 4 Stage IV-A — Chang Large Spectrum Plancherel Cardinality Bound, Minor-Arc Large-Spectrum Resonance Extraction, Zero-Aliasing Full-Circle Fourth-Moment Additive Energy Identity, and Discrete Bohr Set Symmetry & Shift Stability (`Umou_Barrier4StageAChangLargeSpectrumAndBohrResonanceExtraction.lean`)

This module opens **Barrier 4 (Pointwise Minor-Arc Sup-Norm Cancellation) Stage IV-A** on the non-aliased
dyadic master circle `Q_N = 8N + 1` with four unconditional theorems:

1. **Plancherel Cardinality Bound on `umouLargeSpectrum N w eta` (`BIVA.1`)**:
   `|L_η(N, w)| ≤ ((8N + 1) * ∑_{k ≤ 2N} w(k)²) / (η² * (∑_{k ≤ 2N} |w(k)|)²)`.
2. **Minor-Arc Large-Spectrum Resonance Extraction (`BIVA.2`)**:
   Whenever `|umouDyadicMinorArc N M_maj_N w n| > η² * (∑_{k ≤ 2N} |w(k)|)²`, the intersection
   `(((Finset.range (8 * N + 1)) \ M_maj_N) ∩ umouLargeSpectrum N w eta)` is strictly `Nonempty`!
3. **Full-Circle Fourth Moment Equals Zero-Aliasing Additive Collision Energy (`BIVA.3`)**:
   `(1 / (8N + 1)) ∑_{r < 8N + 1} ‖S_N(w; r)‖⁴ = umouAdditiveEnergy N w` (both in self-convolution
   square form and 4-tuple additive collision `k₁ + k₂ = k₃ + k₄` form).
4. **Discrete Bohr Set `umouBohrSet Q S rho` Structure (`BIVA.4`)**:
   Non-emptiness (`0 ∈ umouBohrSet Q S rho`), exact inversion symmetry (`m ∈ B ↔ -m ∈ B`), and
   shift stability `‖e_Q(r * (x + m)) - e_Q(r * x)‖ ≤ ρ` for all `x : ℤ` and `r ∈ S`.
-/

/-! ## Section 1: Chang Large Spectrum `umouLargeSpectrum` & Plancherel Cardinality Bound (`BIVA.1`) -/

/-- `L¹` total absolute mass `∑_{k=0}^{2N} |w(k)|` on `[0, 2N]`. -/
def umouWeightL1Mass (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  (Finset.range (2 * N + 1)).sum (fun k => |w k|)

/-- `L²` energy `∑_{k=0}^{2N} w(k)²` on `[0, 2N]`. -/
def umouWeightL2Energy (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  (Finset.range (2 * N + 1)).sum (fun k => (w k) ^ 2)

/-- Chang `η`-large spectrum on `ℤ / (8N + 1)ℤ`:
    `L_η(N, w) = {r < 8N + 1 | η * ∑_{k ≤ 2N} |w(k)| ≤ ‖S_N(w; r)‖}`. -/
noncomputable def umouLargeSpectrum (N : ℕ) (w : ℕ → ℝ) (eta : ℝ) : Finset ℕ :=
  (Finset.range (8 * N + 1)).filter (fun r =>
    eta * umouWeightL1Mass N w ≤ ‖umouDyadicCircleGenSum N w r‖)

/-- Theorem BIVA.1 (`umou_chang_large_spectrum_plancherel_card_bound`):
    **Plancherel Cardinality Bound for the Chang `η`-Large Spectrum on `Q_N = 8N + 1`**:
    (1) Multiplication-form bound for all `0 ≤ eta`:
        `((umouLargeSpectrum N w eta).card : ℝ) * (eta ^ 2 * (umouWeightL1Mass N w) ^ 2) ≤ (8 * N + 1 : ℝ) * umouWeightL2Energy N w`;
    (2) Quotient-form bound whenever `0 < eta` and `0 < umouWeightL1Mass N w`:
        `((umouLargeSpectrum N w eta).card : ℝ) ≤ ((8 * N + 1 : ℝ) * (Finset.range (2 * N + 1)).sum (fun k => (w k) ^ 2)) / ((eta ^ 2) * (((Finset.range (2 * N + 1)).sum (fun k => |w k|)) ^ 2))`. -/
theorem umou_chang_large_spectrum_plancherel_card_bound (N : ℕ) (w : ℕ → ℝ) (eta : ℝ) :
    (0 ≤ eta →
      ((umouLargeSpectrum N w eta).card : ℝ) * ((eta ^ 2) * ((umouWeightL1Mass N w) ^ 2)) ≤
        (8 * N + 1 : ℝ) * umouWeightL2Energy N w) ∧
    (0 < eta → 0 < (Finset.range (2 * N + 1)).sum (fun k => |w k|) →
      ((umouLargeSpectrum N w eta).card : ℝ) ≤
        ((8 * N + 1 : ℝ) * (Finset.range (2 * N + 1)).sum (fun k => (w k) ^ 2)) /
          ((eta ^ 2) * (((Finset.range (2 * N + 1)).sum (fun k => |w k|)) ^ 2))) := by
  have hL1_nn : 0 ≤ umouWeightL1Mass N w :=
    Finset.sum_nonneg (fun k _ => abs_nonneg (w k))
  have h_mul :
      0 ≤ eta →
        ((umouLargeSpectrum N w eta).card : ℝ) * ((eta ^ 2) * ((umouWeightL1Mass N w) ^ 2)) ≤
          (8 * N + 1 : ℝ) * umouWeightL2Energy N w := by
    intro heta
    have h_each :
        ∀ r ∈ umouLargeSpectrum N w eta,
          (eta ^ 2) * ((umouWeightL1Mass N w) ^ 2) ≤ ‖umouDyadicCircleGenSum N w r‖ ^ 2 := by
      intro r hr
      have h_ge := (Finset.mem_filter.mp hr).2
      have h_sq := pow_le_pow_left₀ (mul_nonneg heta hL1_nn) h_ge 2
      linarith [show (eta * umouWeightL1Mass N w) ^ 2 = (eta ^ 2) * ((umouWeightL1Mass N w) ^ 2) by ring]
    have h_sub : umouLargeSpectrum N w eta ⊆ Finset.range (8 * N + 1) :=
      Finset.filter_subset _ _
    have hQ_pos : (0 : ℝ) < (8 * N + 1 : ℝ) := by positivity
    have h_full_sum :
        (Finset.range (8 * N + 1)).sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 2) =
          (8 * N + 1 : ℝ) * umouWeightL2Energy N w := by
      unfold umouWeightL2Energy
      rw [← umou_dyadic_circle_parseval N w]
      field_simp [ne_of_gt hQ_pos]
    calc
      ((umouLargeSpectrum N w eta).card : ℝ) * ((eta ^ 2) * ((umouWeightL1Mass N w) ^ 2))
        = (umouLargeSpectrum N w eta).sum (fun _ => (eta ^ 2) * ((umouWeightL1Mass N w) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (umouLargeSpectrum N w eta).sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 2) :=
          Finset.sum_le_sum h_each
      _ ≤ (Finset.range (8 * N + 1)).sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => sq_nonneg _)
      _ = (8 * N + 1 : ℝ) * umouWeightL2Energy N w := h_full_sum
  refine ⟨h_mul, ?_⟩
  intro heta_pos hL1_pos
  have hm := h_mul (le_of_lt heta_pos)
  unfold umouWeightL1Mass umouWeightL2Energy at hm
  have h_den_pos :
      0 < (eta ^ 2) * (((Finset.range (2 * N + 1)).sum (fun k => |w k|)) ^ 2) :=
    mul_pos (pow_pos heta_pos 2) (pow_pos hL1_pos 2)
  exact (le_div_iff₀ h_den_pos).mpr hm

/-! ## Section 2: Pointwise Integrand Norm Bound & Minor-Arc Large-Spectrum Resonance Extraction (`BIVA.2`) -/

/-- Pointwise dyadic integrand magnitude bound:
    `|umouDyadicCircleIntegrand N n w r| ≤ ‖umouDyadicCircleGenSum N w r‖ ^ 2 / (8 * N + 1)`. -/
theorem umou_dyadic_circle_integrand_abs_le (N n : ℕ) (w : ℕ → ℝ) (r : ℕ) :
    |umouDyadicCircleIntegrand N n w r| ≤
      (‖umouDyadicCircleGenSum N w r‖ ^ 2) / (8 * N + 1 : ℝ) := by
  unfold umouDyadicCircleIntegrand
  have hQ_pos : (0 : ℝ) < (8 * N + 1 : ℝ) := by positivity
  rw [abs_div, abs_of_pos hQ_pos]
  apply div_le_div_of_nonneg_right _ (le_of_lt hQ_pos)
  calc
    |(umouDyadicCircleGenSum N w r ^ 2 *
        umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ)))).re|
      ≤ ‖umouDyadicCircleGenSum N w r ^ 2 *
          umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ)))‖ :=
        Complex.abs_re_le_norm _
    _ = ‖umouDyadicCircleGenSum N w r‖ ^ 2 *
          ‖umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ)))‖ := by
        rw [norm_mul, norm_pow]
    _ = ‖umouDyadicCircleGenSum N w r‖ ^ 2 := by
        rw [umouCircleChar_norm_one, mul_one]

/-- Theorem BIVA.2 (`umou_minor_arc_large_spectrum_resonance_extraction`):
    **Minor-Arc Large-Spectrum Resonance Extraction**:
    Whenever `|umouDyadicMinorArc N M_maj_N w n| > (eta ^ 2) * (∑_{k ≤ 2N} |w(k)|)²` (`0 ≤ eta`),
    the minor-arc set `M_min(N) := (Finset.range (8 * N + 1)) \ M_maj_N` MUST intersect the
    Chang `η`-large spectrum `umouLargeSpectrum N w eta` non-trivially:
    `(((Finset.range (8 * N + 1)) \ M_maj_N) ∩ umouLargeSpectrum N w eta).Nonempty`! -/
theorem umou_minor_arc_large_spectrum_resonance_extraction
    (N n : ℕ) (M_maj_N : Finset ℕ) (w : ℕ → ℝ) (eta : ℝ)
    (_heta : 0 ≤ eta)
    (h_large_min :
      (eta ^ 2) * (((Finset.range (2 * N + 1)).sum (fun k => |w k|)) ^ 2) <
        |umouDyadicMinorArc N M_maj_N w n|) :
    (((Finset.range (8 * N + 1)) \ M_maj_N) ∩ umouLargeSpectrum N w eta).Nonempty := by
  set M_min : Finset ℕ := (Finset.range (8 * N + 1)) \ M_maj_N
  set L1 : ℝ := (Finset.range (2 * N + 1)).sum (fun k => |w k|)
  by_contra h_not_nonemp
  have h_emp : M_min ∩ umouLargeSpectrum N w eta = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp h_not_nonemp
  have h_each_small :
      ∀ r ∈ M_min,
        |umouDyadicCircleIntegrand N n w r| ≤ ((eta ^ 2) * (L1 ^ 2)) / (8 * N + 1 : ℝ) := by
    intro r hr
    have hr_range : r ∈ Finset.range (8 * N + 1) := (Finset.mem_sdiff.mp hr).1
    have hr_not_L : r ∉ umouLargeSpectrum N w eta := by
      intro hrL
      have h_in : r ∈ M_min ∩ umouLargeSpectrum N w eta := Finset.mem_inter.mpr ⟨hr, hrL⟩
      rw [h_emp] at h_in
      exact Finset.notMem_empty r h_in
    unfold umouLargeSpectrum umouWeightL1Mass at hr_not_L
    rw [Finset.mem_filter] at hr_not_L
    have h_lt : ‖umouDyadicCircleGenSum N w r‖ < eta * L1 := by
      by_contra h_ge
      exact hr_not_L ⟨hr_range, le_of_not_gt h_ge⟩
    have h_sq_le : ‖umouDyadicCircleGenSum N w r‖ ^ 2 ≤ (eta ^ 2) * (L1 ^ 2) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (le_of_lt h_lt) 2
      linarith [show (eta * L1) ^ 2 = (eta ^ 2) * (L1 ^ 2) by ring]
    have hQ_pos : (0 : ℝ) < (8 * N + 1 : ℝ) := by positivity
    exact le_trans (umou_dyadic_circle_integrand_abs_le N n w r)
      (div_le_div_of_nonneg_right h_sq_le (le_of_lt hQ_pos))
  have h_card_le : (M_min.card : ℝ) ≤ (8 * N + 1 : ℝ) := by
    have hc : M_min.card ≤ 8 * N + 1 := by
      calc
        M_min.card ≤ (Finset.range (8 * N + 1)).card := Finset.card_le_card Finset.sdiff_subset
        _ = 8 * N + 1 := Finset.card_range _
    exact_mod_cast hc
  have hQ_pos : (0 : ℝ) < (8 * N + 1 : ℝ) := by positivity
  have h_abs_min_le :
      |umouDyadicMinorArc N M_maj_N w n| ≤ (eta ^ 2) * (L1 ^ 2) := by
    unfold umouDyadicMinorArc
    calc
      |M_min.sum (umouDyadicCircleIntegrand N n w)|
        ≤ M_min.sum (fun r => |umouDyadicCircleIntegrand N n w r|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ M_min.sum (fun _ => ((eta ^ 2) * (L1 ^ 2)) / (8 * N + 1 : ℝ)) :=
          Finset.sum_le_sum h_each_small
      _ = (M_min.card : ℝ) * (((eta ^ 2) * (L1 ^ 2)) / (8 * N + 1 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * N + 1 : ℝ) * (((eta ^ 2) * (L1 ^ 2)) / (8 * N + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_right h_card_le
            (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (le_of_lt hQ_pos))
      _ = (eta ^ 2) * (L1 ^ 2) := by
          field_simp [ne_of_gt hQ_pos]
  linarith

/-! ## Section 3: Full-Circle Fourth Moment Equals Zero-Aliasing Physical Additive Energy (`BIVA.3`) -/

/-- Self-convolution weight `(w * w)(s) = ∑_{k₁, k₂ ≤ 2N, k₁ + k₂ = s} w(k₁) w(k₂)` for `s ≤ 4N`. -/
def umouSelfConvWeight (N : ℕ) (w : ℕ → ℝ) (s : ℕ) : ℝ :=
  (Finset.range (2 * N + 1)).sum (fun k1 =>
    (Finset.range (2 * N + 1)).sum (fun k2 =>
      if k1 + k2 = s then w k1 * w k2 else 0))

/-- Physical additive collision energy `E_add(N, w) = ∑_{s=0}^{4N} ((w * w)(s))²`
    (`= ∑_{k₁+k₂=k₃+k₄} w(k₁) w(k₂) w(k₃) w(k₄)`). -/
def umouAdditiveEnergy (N : ℕ) (w : ℕ → ℝ) : ℝ :=
  (Finset.range (4 * N + 1)).sum (fun s => (umouSelfConvWeight N w s) ^ 2)

/-- Exact Fourier square factorization `S_N(w; r)² = ∑_{s < 4N + 1} (w * w)(s) e_{8N+1}(r s)`. -/
theorem umou_dyadic_gen_sum_sq_eq_self_conv_sum (N : ℕ) (w : ℕ → ℝ) (r : ℕ) :
    (umouDyadicCircleGenSum N w r) ^ 2 =
      (Finset.range (4 * N + 1)).sum (fun s =>
        ((umouSelfConvWeight N w s : ℝ) : ℂ) *
          umouCircleChar (8 * N + 1) ((r : ℤ) * (s : ℤ))) := by
  unfold umouSelfConvWeight umouDyadicCircleGenSum
  symm
  calc
    (Finset.range (4 * N + 1)).sum (fun s =>
        (((Finset.range (2 * N + 1)).sum (fun k1 =>
          (Finset.range (2 * N + 1)).sum (fun k2 =>
            if k1 + k2 = s then w k1 * w k2 else 0)) : ℝ) : ℂ) *
          umouCircleChar (8 * N + 1) ((r : ℤ) * (s : ℤ)))
      = (Finset.range (4 * N + 1)).sum (fun s =>
          (Finset.range (2 * N + 1)).sum (fun k1 =>
            (Finset.range (2 * N + 1)).sum (fun k2 =>
              if k1 + k2 = s then
                ((w k1 : ℝ) : ℂ) * ((w k2 : ℝ) : ℂ) *
                  umouCircleChar (8 * N + 1) ((r : ℤ) * (s : ℤ))
              else 0))) := by
        apply Finset.sum_congr rfl
        intro s _hs
        push_cast
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k1 _hk1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k2 _hk2
        split_ifs <;> push_cast <;> ring
    _ = (Finset.range (2 * N + 1)).sum (fun k1 =>
          (Finset.range (2 * N + 1)).sum (fun k2 =>
            (Finset.range (4 * N + 1)).sum (fun s =>
              if k1 + k2 = s then
                ((w k1 : ℝ) : ℂ) * ((w k2 : ℝ) : ℂ) *
                  umouCircleChar (8 * N + 1) ((r : ℤ) * (s : ℤ))
              else 0))) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k1 _hk1
        rw [Finset.sum_comm]
    _ = (Finset.range (2 * N + 1)).sum (fun k1 =>
          (Finset.range (2 * N + 1)).sum (fun k2 =>
            (((w k1 : ℝ) : ℂ) * umouCircleChar (8 * N + 1) ((r : ℤ) * (k1 : ℤ))) *
            (((w k2 : ℝ) : ℂ) * umouCircleChar (8 * N + 1) ((r : ℤ) * (k2 : ℤ))))) := by
        apply Finset.sum_congr rfl
        intro k1 hk1
        have hk1_lt : k1 < 2 * N + 1 := Finset.mem_range.mp hk1
        apply Finset.sum_congr rfl
        intro k2 hk2
        have hk2_lt : k2 < 2 * N + 1 := Finset.mem_range.mp hk2
        have h_in : k1 + k2 ∈ Finset.range (4 * N + 1) :=
          Finset.mem_range.mpr (by omega)
        rw [Finset.sum_ite_eq (Finset.range (4 * N + 1)) (k1 + k2)]
        simp only [h_in, ↓reduceIte]
        have h_ch :
            umouCircleChar (8 * N + 1) ((r : ℤ) * ((k1 + k2 : ℕ) : ℤ)) =
              umouCircleChar (8 * N + 1) ((r : ℤ) * (k1 : ℤ)) *
                umouCircleChar (8 * N + 1) ((r : ℤ) * (k2 : ℤ)) := by
          rw [← umouCircleChar_add]
          congr 1
          push_cast
          ring
        rw [h_ch]
        ring
    _ = ((Finset.range (2 * N + 1)).sum (fun k =>
          ((w k : ℝ) : ℂ) * umouCircleChar (8 * N + 1) ((r : ℤ) * (k : ℤ)))) ^ 2 := by
        rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k1 _hk1
        rw [Finset.mul_sum]

/-- Theorem BIVA.3 (`umou_full_circle_fourth_moment_eq_additive_energy`):
    **Zero-Aliasing Full-Circle Fourth Moment Equals Physical Additive Collision Energy**:
    On `Q_N = 8N + 1`, for **EVERY** weight `w : ℕ → ℝ` and `N : ℕ`:
    (1) `(1 / (8N + 1)) ∑_{r < 8N + 1} ‖S_N(w; r)‖⁴ = umouAdditiveEnergy N w`;
    (2) `umouAdditiveEnergy N w = ∑_{k₁, k₂, k₃, k₄ ≤ 2N} (if k₁ + k₂ = k₃ + k₄ then w k₁ * w k₂ * w k₃ * w k₄ else 0)`;
    (3) Bessel Dominance: For ANY `M_maj_N : Finset ℕ`,
        `umouDyadicMinorFourthMoment N M_maj_N w ≤ umouAdditiveEnergy N w`. -/
theorem umou_full_circle_fourth_moment_eq_additive_energy (N : ℕ) (w : ℕ → ℝ) :
    (((1 : ℝ) / (8 * N + 1 : ℝ)) *
      (Finset.range (8 * N + 1)).sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 4) =
      umouAdditiveEnergy N w) ∧
    (umouAdditiveEnergy N w =
      (Finset.range (2 * N + 1)).sum (fun k1 =>
        (Finset.range (2 * N + 1)).sum (fun k2 =>
          (Finset.range (2 * N + 1)).sum (fun k3 =>
            (Finset.range (2 * N + 1)).sum (fun k4 =>
              if k1 + k2 = k3 + k4 then w k1 * w k2 * w k3 * w k4 else 0))))) ∧
    (∀ M_maj_N : Finset ℕ,
      umouDyadicMinorFourthMoment N M_maj_N w ≤ umouAdditiveEnergy N w) := by
  set Q : ℕ := 8 * N + 1
  have hQ_pos : 0 < Q := by dsimp [Q]; omega
  have hQ_r_pos : (0 : ℝ) < (8 * N + 1 : ℝ) := by positivity
  set W2 : ℕ → ℝ := umouSelfConvWeight N w
  have h_norm4 :
      ∀ r : ℕ, ‖umouDyadicCircleGenSum N w r‖ ^ 4 =
        Complex.normSq ((umouDyadicCircleGenSum N w r) ^ 2) := by
    intro r
    have h1 : ‖umouDyadicCircleGenSum N w r‖ ^ 4 =
        (‖(umouDyadicCircleGenSum N w r) ^ 2‖) ^ 2 := by
      rw [norm_pow]
      ring
    rw [h1, Complex.sq_norm]
  have h_complex :
      (Finset.range Q).sum (fun r =>
        ((Complex.normSq ((umouDyadicCircleGenSum N w r) ^ 2) : ℝ) : ℂ)) =
      (Q : ℂ) * ((umouAdditiveEnergy N w : ℝ) : ℂ) := by
    have h_exp :
        ∀ r : ℕ,
          ((Complex.normSq ((umouDyadicCircleGenSum N w r) ^ 2) : ℝ) : ℂ) =
          (Finset.range (4 * N + 1)).sum (fun s1 =>
            (Finset.range (4 * N + 1)).sum (fun s2 =>
              (W2 s1 : ℂ) * (W2 s2 : ℂ) *
                umouCircleChar Q ((r : ℤ) * ((s2 : ℤ) - (s1 : ℤ))))) := by
      intro r
      rw [Complex.normSq_eq_conj_mul_self, umou_dyadic_gen_sum_sq_eq_self_conv_sum N w r]
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s1 _hs1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s2 _hs2
      rw [map_mul, Complex.conj_ofReal, umouCircleChar_conj]
      have h_ch :
          umouCircleChar (8 * N + 1) (-((r : ℤ) * (s1 : ℤ))) *
            umouCircleChar (8 * N + 1) ((r : ℤ) * (s2 : ℤ)) =
          umouCircleChar Q ((r : ℤ) * ((s2 : ℤ) - (s1 : ℤ))) := by
        dsimp [Q]
        rw [← umouCircleChar_add]
        congr 1
        ring
      dsimp [W2]
      calc
        ((umouSelfConvWeight N w s1 : ℂ) *
            umouCircleChar (8 * N + 1) (-((r : ℤ) * (s1 : ℤ)))) *
          ((umouSelfConvWeight N w s2 : ℂ) *
            umouCircleChar (8 * N + 1) ((r : ℤ) * (s2 : ℤ)))
          = (umouSelfConvWeight N w s1 : ℂ) * (umouSelfConvWeight N w s2 : ℂ) *
              (umouCircleChar (8 * N + 1) (-((r : ℤ) * (s1 : ℤ))) *
                umouCircleChar (8 * N + 1) ((r : ℤ) * (s2 : ℤ))) := by ring
        _ = (umouSelfConvWeight N w s1 : ℂ) * (umouSelfConvWeight N w s2 : ℂ) *
              umouCircleChar Q ((r : ℤ) * ((s2 : ℤ) - (s1 : ℤ))) := by rw [h_ch]
    trans (Finset.range Q).sum (fun r =>
      (Finset.range (4 * N + 1)).sum (fun s1 =>
        (Finset.range (4 * N + 1)).sum (fun s2 =>
          (W2 s1 : ℂ) * (W2 s2 : ℂ) *
            umouCircleChar Q ((r : ℤ) * ((s2 : ℤ) - (s1 : ℤ))))))
    · apply Finset.sum_congr rfl; intro r _hr; exact h_exp r
    rw [Finset.sum_comm]
    trans (Finset.range (4 * N + 1)).sum (fun s1 => (Q : ℂ) * (((W2 s1) ^ 2 : ℝ) : ℂ))
    · apply Finset.sum_congr rfl
      intro s1 hs1
      have hs1_lt : s1 < 4 * N + 1 := Finset.mem_range.mp hs1
      rw [Finset.sum_comm]
      trans (Finset.range (4 * N + 1)).sum (fun s2 =>
        if s2 = s1 then (W2 s1 : ℂ) * (W2 s2 : ℂ) * (Q : ℂ) else 0)
      · apply Finset.sum_congr rfl
        intro s2 hs2
        have hs2_lt : s2 < 4 * N + 1 := Finset.mem_range.mp hs2
        rw [← Finset.mul_sum]
        have h_abs : |(s2 : ℤ) - (s1 : ℤ)| < (Q : ℤ) := by
          dsimp [Q]; rw [abs_lt]; omega
        rw [umou_circle_char_orthogonality Q ((s2 : ℤ) - (s1 : ℤ)) hQ_pos h_abs]
        split_ifs with h_z h_eq
        · rfl
        · exfalso; omega
        · exfalso; omega
        · simp
      · rw [Finset.sum_ite_eq' (Finset.range (4 * N + 1)) s1]
        simp only [hs1, ↓reduceIte, Complex.ofReal_pow]
        ring
    · unfold umouAdditiveEnergy
      dsimp [W2]
      rw [← Finset.mul_sum]
      push_cast
      ring
  have h_full4 :
      ((1 : ℝ) / (8 * N + 1 : ℝ)) *
        (Finset.range (8 * N + 1)).sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 4) =
        umouAdditiveEnergy N w := by
    simp_rw [h_norm4]
    have h_real :
        (Finset.range Q).sum (fun r => Complex.normSq ((umouDyadicCircleGenSum N w r) ^ 2)) =
          (8 * N + 1 : ℝ) * umouAdditiveEnergy N w := by
      have hc :
          (((Finset.range Q).sum (fun r =>
            Complex.normSq ((umouDyadicCircleGenSum N w r) ^ 2)) : ℝ) : ℂ) =
          (((8 * N + 1 : ℝ) * umouAdditiveEnergy N w : ℝ) : ℂ) := by
        dsimp [Q] at h_complex ⊢
        simpa using h_complex
      exact Complex.ofReal_injective hc
    dsimp [Q] at h_real
    rw [h_real]
    field_simp [ne_of_gt hQ_r_pos]
  have h_quad :
      umouAdditiveEnergy N w =
        (Finset.range (2 * N + 1)).sum (fun k1 =>
          (Finset.range (2 * N + 1)).sum (fun k2 =>
            (Finset.range (2 * N + 1)).sum (fun k3 =>
              (Finset.range (2 * N + 1)).sum (fun k4 =>
                if k1 + k2 = k3 + k4 then w k1 * w k2 * w k3 * w k4 else 0)))) := by
    unfold umouAdditiveEnergy umouSelfConvWeight
    calc
      (Finset.range (4 * N + 1)).sum (fun s =>
          ((Finset.range (2 * N + 1)).sum (fun k1 =>
            (Finset.range (2 * N + 1)).sum (fun k2 =>
              if k1 + k2 = s then w k1 * w k2 else 0))) ^ 2)
        = (Finset.range (4 * N + 1)).sum (fun s =>
            (Finset.range (2 * N + 1)).sum (fun k1 =>
              (Finset.range (2 * N + 1)).sum (fun k2 =>
                (Finset.range (2 * N + 1)).sum (fun k3 =>
                  (Finset.range (2 * N + 1)).sum (fun k4 =>
                    (if k1 + k2 = s then w k1 * w k2 else 0) *
                    (if k3 + k4 = s then w k3 * w k4 else 0)))))) := by
          apply Finset.sum_congr rfl
          intro s _hs
          rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k1 _hk1
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k2 _hk2
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k3 _hk3
          rw [Finset.mul_sum]
      _ = (Finset.range (2 * N + 1)).sum (fun k1 =>
            (Finset.range (2 * N + 1)).sum (fun k2 =>
              (Finset.range (2 * N + 1)).sum (fun k3 =>
                (Finset.range (2 * N + 1)).sum (fun k4 =>
                  (Finset.range (4 * N + 1)).sum (fun s =>
                    (if k1 + k2 = s then w k1 * w k2 else 0) *
                    (if k3 + k4 = s then w k3 * w k4 else 0)))))) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k1 _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k2 _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k3 _
          rw [Finset.sum_comm]
      _ = _ := by
          apply Finset.sum_congr rfl; intro k1 hk1
          have hk1_lt := Finset.mem_range.mp hk1
          apply Finset.sum_congr rfl; intro k2 hk2
          have hk2_lt := Finset.mem_range.mp hk2
          apply Finset.sum_congr rfl; intro k3 _hk3
          apply Finset.sum_congr rfl; intro k4 _hk4
          have h_in : k1 + k2 ∈ Finset.range (4 * N + 1) := Finset.mem_range.mpr (by omega)
          have h_ite :
              ∀ s : ℕ,
                (if k1 + k2 = s then w k1 * w k2 else 0) *
                  (if k3 + k4 = s then w k3 * w k4 else 0) =
                if k1 + k2 = s then
                  (if k3 + k4 = k1 + k2 then w k1 * w k2 * w k3 * w k4 else 0)
                else 0 := by
            intro s
            by_cases h12 : k1 + k2 = s
            · subst h12
              by_cases h34 : k3 + k4 = k1 + k2
              · simp [h34]
                ring
              · simp [h34]
            · simp [h12]
          simp_rw [h_ite]
          rw [Finset.sum_ite_eq (Finset.range (4 * N + 1)) (k1 + k2)]
          simp only [h_in, ↓reduceIte, eq_comm]
  refine ⟨h_full4, h_quad, ?_⟩
  intro M_maj_N
  unfold umouDyadicMinorFourthMoment
  rw [← h_full4]
  have h_le :
      ((Finset.range (8 * N + 1)) \ M_maj_N).sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 4) ≤
        (Finset.range (8 * N + 1)).sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 4) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)
  have h_div :
      (((Finset.range (8 * N + 1)) \ M_maj_N).sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 4)) /
          (8 * N + 1 : ℝ) ≤
        ((1 : ℝ) / (8 * N + 1 : ℝ)) *
          (Finset.range (8 * N + 1)).sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 4) := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right h_le (le_of_lt hQ_r_pos)
  exact h_div

/-! ## Section 4: Discrete Bohr Set `umouBohrSet Q S rho` Non-Emptiness, Inversion Symmetry & Shift Stability (`BIVA.4`) -/

/-- Discrete Bohr resonance set on `[-Q, Q] ∩ ℤ` associated to modulus `Q`, frequency set `S`, and width `ρ`:
    `B_Q(S, ρ) = {m ∈ [-Q, Q] | ∀ r ∈ S, ‖e_Q(r * m) - 1‖ ≤ ρ}`. -/
noncomputable def umouBohrSet (Q : ℕ) (S : Finset ℕ) (rho : ℝ) : Finset ℤ :=
  (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).filter (fun m =>
    ∀ r ∈ S, ‖umouCircleChar Q ((r : ℤ) * m) - 1‖ ≤ rho)

/-- Theorem BIVA.4 (`umou_discrete_bohr_set_nonempty_symmetric_and_shift_stable`):
    **Discrete Bohr Set Structure Theorem**:
    For every modulus `Q : ℕ`, frequency set `S : Finset ℕ`, and width `rho ≥ 0`:
    (1) **Non-Emptiness**: `0 ∈ umouBohrSet Q S rho` and `(umouBohrSet Q S rho).Nonempty`;
    (2) **Exact Inversion Symmetry**: For every `m : ℤ`,
        `m ∈ umouBohrSet Q S rho ↔ -m ∈ umouBohrSet Q S rho`;
    (3) **Unitary Shift Stability**: For every `m ∈ umouBohrSet Q S rho`, every `x : ℤ`, and every `r ∈ S`,
        `‖umouCircleChar Q ((r : ℤ) * (x + m)) - umouCircleChar Q ((r : ℤ) * x)‖ ≤ rho`! -/
theorem umou_discrete_bohr_set_nonempty_symmetric_and_shift_stable
    (Q : ℕ) (S : Finset ℕ) (rho : ℝ) (hrho : 0 ≤ rho) :
    (0 ∈ umouBohrSet Q S rho ∧ (umouBohrSet Q S rho).Nonempty) ∧
    (∀ m : ℤ, m ∈ umouBohrSet Q S rho ↔ -m ∈ umouBohrSet Q S rho) ∧
    (∀ m ∈ umouBohrSet Q S rho, ∀ (x : ℤ), ∀ r ∈ S,
      ‖umouCircleChar Q ((r : ℤ) * (x + m)) - umouCircleChar Q ((r : ℤ) * x)‖ ≤ rho) := by
  have h0_mem : 0 ∈ umouBohrSet Q S rho := by
    unfold umouBohrSet
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro r _hr
    rw [mul_zero, umouCircleChar_zero, sub_self, norm_zero]
    exact hrho
  have h_neg_imp : ∀ m : ℤ, m ∈ umouBohrSet Q S rho → -m ∈ umouBohrSet Q S rho := by
    intro m hm
    unfold umouBohrSet at hm ⊢
    rcases Finset.mem_filter.mp hm with ⟨hm_icc, hm_bohr⟩
    rcases Finset.mem_Icc.mp hm_icc with ⟨h_lo, h_hi⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro r hr
    have heq : (r : ℤ) * (-m) = -((r : ℤ) * m) := by ring
    rw [heq]
    have h_conj :
        umouCircleChar Q (-((r : ℤ) * m)) - 1 =
          starRingEnd ℂ (umouCircleChar Q ((r : ℤ) * m) - 1) := by
      rw [map_sub, map_one, umouCircleChar_conj]
    rw [h_conj, Complex.norm_conj]
    exact hm_bohr r hr
  refine ⟨⟨h0_mem, ⟨0, h0_mem⟩⟩, ?_, ?_⟩
  · intro m
    constructor
    · exact h_neg_imp m
    · intro hnm
      have h1 := h_neg_imp (-m) hnm
      simpa using h1
  · intro m hm x r hr
    have hm_bohr := (Finset.mem_filter.mp hm).2 r hr
    have h_split :
        umouCircleChar Q ((r : ℤ) * (x + m)) - umouCircleChar Q ((r : ℤ) * x) =
          umouCircleChar Q ((r : ℤ) * x) * (umouCircleChar Q ((r : ℤ) * m) - 1) := by
      have h_add : (r : ℤ) * (x + m) = (r : ℤ) * x + (r : ℤ) * m := by ring
      rw [h_add, umouCircleChar_add]
      ring
    rw [h_split, norm_mul, umouCircleChar_norm_one, one_mul]
    exact hm_bohr

end Goldbach.UmouBarrier4StageAChangLargeSpectrumAndBohrResonanceExtraction
