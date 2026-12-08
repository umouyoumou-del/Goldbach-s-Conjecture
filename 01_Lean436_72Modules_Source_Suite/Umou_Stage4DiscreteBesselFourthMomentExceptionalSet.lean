module

public import Umou_Stage3ChebyshevBinomialZeroTailClosure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Goldbach.UmouStage4DiscreteBesselFourthMomentExceptionalSet

open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouExecutableFiniteCertificate
open Goldbach.UmouFareyDispersionAndDualBridgeDecomposition
open Goldbach.UmouStage3DiscreteCircleAndPrimePowerDischarge
open Goldbach.UmouStage3LockASpectralAndIrreducibleCore
open Goldbach.UmouStage3MajorArcRamanujanSingularSeries
open Goldbach.UmouStage3ChebyshevBinomialZeroTailClosure

/-!
# Module 44A: Stage 4 Discrete Bessel-Parseval Fourth-Moment Exceptional-Set Inequality, MPR `19/24 -> 7/12` Exponent, and Pintz-Althöfer `g(θ) = θ(5 - 4θ) / (2(2 - θ))` Phase-Transition Curve
-/

/-! ## Section 1: Unified Scale `Q_X = 2X + 1` Discrete Circle, Plancherel-Bessel `L^4` Inequality & Erdős-Chebyshev `L^2` Closure -/

/-- Unified scale discrete-circle modulus `Q_X = 2X + 1` eliminating wrap-around aliasing across all `1 ≤ m₁, m₂ ≤ X` and `t ≤ 2X`. -/
def umouScaleCircleMod (X : ℕ) : ℕ := 2 * X + 1

theorem umou_scale_circle_mod_pos (X : ℕ) : 0 < umouScaleCircleMod X := by
  unfold umouScaleCircleMod
  omega

/-- Scale-`X` exponential sum `S_X(k) = ∑_{m=1}^X a(m) exp(2π i k m / (2X + 1))`. -/
noncomputable def umouScaleExpSum (a : ℕ → ℝ) (X k : ℕ) : ℂ :=
  (Finset.Icc 1 X).sum (fun m =>
    (a m : ℂ) * umouCircleChar (umouScaleCircleMod X) ((k : ℤ) * (m : ℤ)))

/-- Arc-restricted Fourier coefficient `R_A(t) = (1 / Q_X) ∑_{k ∈ A} S_X(k)^2 exp(-2π i k t / Q_X)`. -/
noncomputable def umouScaleArcCoeff (a : ℕ → ℝ) (X : ℕ) (A_arc : Finset ℕ) (t : ℕ) : ℂ :=
  ((umouScaleCircleMod X : ℂ))⁻¹ *
    A_arc.sum (fun k =>
      (umouScaleExpSum a X k) ^ 2 *
        umouCircleChar (umouScaleCircleMod X) (-((k : ℤ) * (t : ℤ))))

/-- Minor-arc Fourier coefficient `R_m(t)` on `m_arc ⊆ range(2X + 1)`. -/
noncomputable def umouScaleMinorCoeff (a : ℕ → ℝ) (X : ℕ) (m_arc : Finset ℕ) (t : ℕ) : ℂ :=
  umouScaleArcCoeff a X m_arc t

/-- Complementary major-arc Fourier coefficient `R_M(t)` on `range(2X + 1) \ m_arc`. -/
noncomputable def umouScaleMajorCoeff (a : ℕ → ℝ) (X : ℕ) (m_arc : Finset ℕ) (t : ℕ) : ℂ :=
  umouScaleArcCoeff a X ((Finset.range (umouScaleCircleMod X)) \ m_arc) t

/-- Full discrete-circle Fourier coefficient `R_full(t)` on `range(2X + 1)`. -/
noncomputable def umouScaleFullCoeff (a : ℕ → ℝ) (X t : ℕ) : ℂ :=
  umouScaleArcCoeff a X (Finset.range (umouScaleCircleMod X)) t

/-- Exact major + minor decomposition `R_full(t) = R_M(t) + R_m(t)` for any `m_arc ⊆ range(2X + 1)`. -/
theorem umou_scale_full_eq_major_add_minor
    (a : ℕ → ℝ) (X t : ℕ) (m_arc : Finset ℕ)
    (h_sub : m_arc ⊆ Finset.range (umouScaleCircleMod X)) :
    umouScaleFullCoeff a X t =
      umouScaleMajorCoeff a X m_arc t + umouScaleMinorCoeff a X m_arc t := by
  unfold umouScaleFullCoeff umouScaleMajorCoeff umouScaleMinorCoeff umouScaleArcCoeff
  rw [← mul_add, Finset.sum_sdiff h_sub]

/-- General discrete Plancherel identity on `ℤ / Q ℤ`:
    `∑_{r < Q} ‖(1/Q) ∑_{k < Q} F(k) e_Q(-kr)‖^2 = (1/Q) ∑_{k < Q} ‖F(k)‖^2`. -/
theorem umou_discrete_circle_plancherel
    (Q : ℕ) (hQ : 0 < Q) (F : ℕ → ℂ) :
    (Finset.range Q).sum (fun r =>
      ‖((Q : ℂ))⁻¹ *
        (Finset.range Q).sum (fun k => F k * umouCircleChar Q (-((k : ℤ) * (r : ℤ))))‖ ^ 2) =
    ((1 : ℝ) / (Q : ℝ)) * (Finset.range Q).sum (fun k => ‖F k‖ ^ 2) := by
  have hQ_pos_real : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hQ_ne_real : (Q : ℝ) ≠ 0 := ne_of_gt hQ_pos_real
  simp_rw [Complex.sq_norm]
  have h_inv_norm :
      ∀ r : ℕ,
        Complex.normSq (((Q : ℂ))⁻¹ *
          (Finset.range Q).sum (fun k => F k * umouCircleChar Q (-((k : ℤ) * (r : ℤ))))) =
        ((Q : ℝ) ^ 2)⁻¹ *
          Complex.normSq ((Finset.range Q).sum (fun k => F k * umouCircleChar Q (-((k : ℤ) * (r : ℤ))))) := by
    intro r
    rw [map_mul, Complex.normSq_inv, Complex.normSq_natCast]
    ring
  simp_rw [h_inv_norm]
  rw [← Finset.mul_sum]
  have h_complex_sum :
      (Finset.range Q).sum (fun r =>
        ((Complex.normSq ((Finset.range Q).sum
          (fun k => F k * umouCircleChar Q (-((k : ℤ) * (r : ℤ))))) : ℝ) : ℂ)) =
      (Q : ℂ) * (((Finset.range Q).sum (fun k => Complex.normSq (F k)) : ℝ) : ℂ) := by
    have h_expand :
        ∀ r : ℕ,
          ((Complex.normSq ((Finset.range Q).sum
            (fun k => F k * umouCircleChar Q (-((k : ℤ) * (r : ℤ))))) : ℝ) : ℂ) =
          (Finset.range Q).sum (fun k1 =>
            (Finset.range Q).sum (fun k2 =>
              (starRingEnd ℂ) (F k1) * F k2 *
                umouCircleChar Q ((r : ℤ) * ((k1 : ℤ) - (k2 : ℤ))))) := by
      intro r
      rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k1 _hk1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k2 _hk2
      rw [map_mul, umouCircleChar_conj]
      have h_char :
          umouCircleChar Q (-(-((k1 : ℤ) * (r : ℤ)))) *
            umouCircleChar Q (-((k2 : ℤ) * (r : ℤ))) =
          umouCircleChar Q ((r : ℤ) * ((k1 : ℤ) - (k2 : ℤ))) := by
        rw [← umouCircleChar_add]
        congr 1
        ring
      calc
        ((starRingEnd ℂ) (F k1) * umouCircleChar Q (-(-((k1 : ℤ) * (r : ℤ))))) *
          (F k2 * umouCircleChar Q (-((k2 : ℤ) * (r : ℤ))))
          = (starRingEnd ℂ) (F k1) * F k2 *
            (umouCircleChar Q (-(-((k1 : ℤ) * (r : ℤ)))) *
              umouCircleChar Q (-((k2 : ℤ) * (r : ℤ)))) := by ring
        _ = (starRingEnd ℂ) (F k1) * F k2 *
            umouCircleChar Q ((r : ℤ) * ((k1 : ℤ) - (k2 : ℤ))) := by rw [h_char]
    trans (Finset.range Q).sum (fun r =>
      (Finset.range Q).sum (fun k1 =>
        (Finset.range Q).sum (fun k2 =>
          (starRingEnd ℂ) (F k1) * F k2 *
            umouCircleChar Q ((r : ℤ) * ((k1 : ℤ) - (k2 : ℤ))))))
    · apply Finset.sum_congr rfl
      intro r _hr
      exact h_expand r
    rw [Finset.sum_comm]
    trans (Finset.range Q).sum (fun k1 =>
      (Q : ℂ) * ((Complex.normSq (F k1) : ℝ) : ℂ))
    · apply Finset.sum_congr rfl
      intro k1 hk1_mem
      have hk1_lt : k1 < Q := Finset.mem_range.mp hk1_mem
      rw [Finset.sum_comm]
      trans (Finset.range Q).sum (fun k2 =>
        if k2 = k1 then (starRingEnd ℂ) (F k1) * F k2 * (Q : ℂ) else 0)
      · apply Finset.sum_congr rfl
        intro k2 hk2_mem
        have hk2_lt : k2 < Q := Finset.mem_range.mp hk2_mem
        rw [← Finset.mul_sum]
        have h_abs : |(k1 : ℤ) - (k2 : ℤ)| < (Q : ℤ) := by
          rw [abs_lt]
          omega
        rw [umou_circle_char_orthogonality Q ((k1 : ℤ) - (k2 : ℤ)) hQ h_abs]
        by_cases h_eq : k2 = k1
        · subst h_eq
          simp
        · have h_ne : (k1 : ℤ) - (k2 : ℤ) ≠ 0 := by omega
          simp only [h_ne, h_eq, ↓reduceIte, mul_zero]
      · rw [Finset.sum_ite_eq' (Finset.range Q) k1]
        simp only [hk1_mem, ↓reduceIte, Complex.normSq_eq_conj_mul_self]
        ring
    · rw [← Finset.mul_sum]
      push_cast
      ring
  have h_real_sum :
      (Finset.range Q).sum (fun r =>
        Complex.normSq ((Finset.range Q).sum
          (fun k => F k * umouCircleChar Q (-((k : ℤ) * (r : ℤ)))))) =
      (Q : ℝ) * (Finset.range Q).sum (fun k => Complex.normSq (F k)) := by
    have h_cast :
        (((Finset.range Q).sum (fun r =>
          Complex.normSq ((Finset.range Q).sum
            (fun k => F k * umouCircleChar Q (-((k : ℤ) * (r : ℤ)))))) : ℝ) : ℂ) =
        (((Q : ℝ) * (Finset.range Q).sum (fun k => Complex.normSq (F k)) : ℝ) : ℂ) := by
      simpa using h_complex_sum
    exact Complex.ofReal_injective h_cast
  rw [h_real_sum]
  field_simp [hQ_ne_real]

/-- Parseval identity for `umouScaleExpSum a X` on `Q_X = 2X + 1`:
    `(1 / Q_X) ∑_{k < Q_X} ‖S_X(k)‖^2 = ∑_{m ∈ Icc 1 X} a(m)^2`. -/
theorem umou_scale_exp_sum_parseval (a : ℕ → ℝ) (X : ℕ) :
    ((1 : ℝ) / (umouScaleCircleMod X : ℝ)) *
      (Finset.range (umouScaleCircleMod X)).sum (fun k => ‖umouScaleExpSum a X k‖ ^ 2) =
    (Finset.Icc 1 X).sum (fun m => (a m) ^ 2) := by
  set Q : ℕ := umouScaleCircleMod X
  have hQ_pos : 0 < Q := umou_scale_circle_mod_pos X
  have hQ_pos_real : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hQ_ne_real : (Q : ℝ) ≠ 0 := ne_of_gt hQ_pos_real
  simp_rw [Complex.sq_norm]
  have h_complex :
      (Finset.range Q).sum (fun k => ((Complex.normSq (umouScaleExpSum a X k) : ℝ) : ℂ)) =
        (Q : ℂ) * (((Finset.Icc 1 X).sum (fun m => (a m) ^ 2) : ℝ) : ℂ) := by
    have h_expand :
        ∀ k : ℕ,
          ((Complex.normSq (umouScaleExpSum a X k) : ℝ) : ℂ) =
          (Finset.Icc 1 X).sum (fun m1 =>
            (Finset.Icc 1 X).sum (fun m2 =>
              (a m1 : ℂ) * (a m2 : ℂ) *
                umouCircleChar Q ((k : ℤ) * ((m2 : ℤ) - (m1 : ℤ))))) := by
      intro k
      rw [Complex.normSq_eq_conj_mul_self]
      unfold umouScaleExpSum
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m1 _hm1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m2 _hm2
      rw [map_mul, Complex.conj_ofReal, umouCircleChar_conj]
      have h_char :
          umouCircleChar Q (-((k : ℤ) * (m1 : ℤ))) *
            umouCircleChar Q ((k : ℤ) * (m2 : ℤ)) =
          umouCircleChar Q ((k : ℤ) * ((m2 : ℤ) - (m1 : ℤ))) := by
        rw [← umouCircleChar_add]
        congr 1
        ring
      calc
        ((a m1 : ℂ) * umouCircleChar Q (-((k : ℤ) * (m1 : ℤ)))) *
          ((a m2 : ℂ) * umouCircleChar Q ((k : ℤ) * (m2 : ℤ)))
          = (a m1 : ℂ) * (a m2 : ℂ) *
            (umouCircleChar Q (-((k : ℤ) * (m1 : ℤ))) *
              umouCircleChar Q ((k : ℤ) * (m2 : ℤ))) := by ring
        _ = (a m1 : ℂ) * (a m2 : ℂ) *
            umouCircleChar Q ((k : ℤ) * ((m2 : ℤ) - (m1 : ℤ))) := by rw [h_char]
    trans (Finset.range Q).sum (fun k =>
      (Finset.Icc 1 X).sum (fun m1 =>
        (Finset.Icc 1 X).sum (fun m2 =>
          (a m1 : ℂ) * (a m2 : ℂ) *
            umouCircleChar Q ((k : ℤ) * ((m2 : ℤ) - (m1 : ℤ))))))
    · apply Finset.sum_congr rfl
      intro k _hk
      exact h_expand k
    rw [Finset.sum_comm]
    trans (Finset.Icc 1 X).sum (fun m1 => (Q : ℂ) * (((a m1) ^ 2 : ℝ) : ℂ))
    · apply Finset.sum_congr rfl
      intro m1 hm1
      have hm1_bounds := Finset.mem_Icc.mp hm1
      rw [Finset.sum_comm]
      trans (Finset.Icc 1 X).sum (fun m2 =>
        if m2 = m1 then (a m1 : ℂ) * (a m2 : ℂ) * (Q : ℂ) else 0)
      · apply Finset.sum_congr rfl
        intro m2 hm2
        have hm2_bounds := Finset.mem_Icc.mp hm2
        rw [← Finset.mul_sum]
        have h_abs : |(m2 : ℤ) - (m1 : ℤ)| < (Q : ℤ) := by
          dsimp [Q, umouScaleCircleMod]
          rw [abs_lt]
          omega
        rw [umou_circle_char_orthogonality Q ((m2 : ℤ) - (m1 : ℤ)) hQ_pos h_abs]
        by_cases h_eq : m2 = m1
        · subst h_eq
          simp
        · have h_ne : (m2 : ℤ) - (m1 : ℤ) ≠ 0 := by omega
          simp only [h_ne, h_eq, ↓reduceIte, mul_zero]
      · rw [Finset.sum_ite_eq' (Finset.Icc 1 X) m1]
        simp only [hm1, ↓reduceIte, Complex.ofReal_pow]
        ring
    · rw [← Finset.mul_sum]
      push_cast
      ring
  have h_real :
      (Finset.range Q).sum (fun k => Complex.normSq (umouScaleExpSum a X k)) =
        (Q : ℝ) * (Finset.Icc 1 X).sum (fun m => (a m) ^ 2) := by
    have h_cast :
        (((Finset.range Q).sum (fun k => Complex.normSq (umouScaleExpSum a X k)) : ℝ) : ℂ) =
        (((Q : ℝ) * (Finset.Icc 1 X).sum (fun m => (a m) ^ 2) : ℝ) : ℂ) := by
      simpa using h_complex
    exact Complex.ofReal_injective h_cast
  rw [h_real]
  field_simp [hQ_ne_real]

/-- Theorem 44A.1 (`umou_discrete_bessel_fourth_moment_and_chebyshev_l2_closure`):
    Unconditional even-target discrete Bessel-Parseval fourth-moment inequality on `ℤ / (2X + 1)ℤ`
    and 100% unconditional Erdős-Chebyshev `L^2` closure for prime-logarithm weights `umouPrimeLogWeight`:
    `∑_{n ∈ Icc 2 (X/2)} ‖R_m^prime(2n)‖^2 ≤ (log 4) X (log X) M_m^2 ≤ (7/5) X (log X) M_m^2`. -/
theorem umou_discrete_bessel_fourth_moment_and_chebyshev_l2_closure :
    (∀ (a : ℕ → ℝ) (X : ℕ) (m_arc : Finset ℕ) (M_min : ℝ),
      m_arc ⊆ Finset.range (umouScaleCircleMod X) →
      0 ≤ M_min →
      (∀ k ∈ m_arc, ‖umouScaleExpSum a X k‖ ≤ M_min) →
      (Finset.Icc 2 (X / 2)).sum (fun n => ‖umouScaleMinorCoeff a X m_arc (2 * n)‖ ^ 2) ≤
        ((1 : ℝ) / (umouScaleCircleMod X : ℝ)) *
          m_arc.sum (fun k => ‖umouScaleExpSum a X k‖ ^ 4) ∧
      ((1 : ℝ) / (umouScaleCircleMod X : ℝ)) *
          m_arc.sum (fun k => ‖umouScaleExpSum a X k‖ ^ 4) ≤
        M_min ^ 2 *
          (((1 : ℝ) / (umouScaleCircleMod X : ℝ)) *
            (Finset.range (umouScaleCircleMod X)).sum (fun k => ‖umouScaleExpSum a X k‖ ^ 2)) ∧
      ((1 : ℝ) / (umouScaleCircleMod X : ℝ)) *
          (Finset.range (umouScaleCircleMod X)).sum (fun k => ‖umouScaleExpSum a X k‖ ^ 2) =
        (Finset.Icc 1 X).sum (fun m => (a m) ^ 2) ∧
      (Finset.Icc 2 (X / 2)).sum (fun n => ‖umouScaleMinorCoeff a X m_arc (2 * n)‖ ^ 2) ≤
        M_min ^ 2 * (Finset.Icc 1 X).sum (fun m => (a m) ^ 2)) ∧
    (∀ (X : ℕ) (m_arc : Finset ℕ) (M_min : ℝ),
      1 ≤ X →
      m_arc ⊆ Finset.range (umouScaleCircleMod X) →
      0 ≤ M_min →
      (∀ k ∈ m_arc, ‖umouScaleExpSum umouPrimeLogWeight X k‖ ≤ M_min) →
      (Finset.Icc 1 X).sum (fun m => (umouPrimeLogWeight m) ^ 2) ≤
        Real.log 4 * (X : ℝ) * Real.log (X : ℝ) ∧
      (Finset.Icc 2 (X / 2)).sum
          (fun n => ‖umouScaleMinorCoeff umouPrimeLogWeight X m_arc (2 * n)‖ ^ 2) ≤
        Real.log 4 * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2 ∧
      Real.log 4 * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2 ≤
        (7 / 5 : ℝ) * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2) := by
  have h_general :
      ∀ (a : ℕ → ℝ) (X : ℕ) (m_arc : Finset ℕ) (M_min : ℝ),
        m_arc ⊆ Finset.range (umouScaleCircleMod X) →
        0 ≤ M_min →
        (∀ k ∈ m_arc, ‖umouScaleExpSum a X k‖ ≤ M_min) →
        (Finset.Icc 2 (X / 2)).sum (fun n => ‖umouScaleMinorCoeff a X m_arc (2 * n)‖ ^ 2) ≤
          ((1 : ℝ) / (umouScaleCircleMod X : ℝ)) *
            m_arc.sum (fun k => ‖umouScaleExpSum a X k‖ ^ 4) ∧
        ((1 : ℝ) / (umouScaleCircleMod X : ℝ)) *
            m_arc.sum (fun k => ‖umouScaleExpSum a X k‖ ^ 4) ≤
          M_min ^ 2 *
            (((1 : ℝ) / (umouScaleCircleMod X : ℝ)) *
              (Finset.range (umouScaleCircleMod X)).sum (fun k => ‖umouScaleExpSum a X k‖ ^ 2)) ∧
        ((1 : ℝ) / (umouScaleCircleMod X : ℝ)) *
            (Finset.range (umouScaleCircleMod X)).sum (fun k => ‖umouScaleExpSum a X k‖ ^ 2) =
          (Finset.Icc 1 X).sum (fun m => (a m) ^ 2) ∧
        (Finset.Icc 2 (X / 2)).sum (fun n => ‖umouScaleMinorCoeff a X m_arc (2 * n)‖ ^ 2) ≤
          M_min ^ 2 * (Finset.Icc 1 X).sum (fun m => (a m) ^ 2) := by
    intro a X m_arc M_min h_sub hM_nonneg h_sup
    set Q : ℕ := umouScaleCircleMod X
    have hQ_pos : 0 < Q := umou_scale_circle_mod_pos X
    let F : ℕ → ℂ := fun k => if k ∈ m_arc then (umouScaleExpSum a X k) ^ 2 else 0
    have h_minor_eq :
        ∀ t : ℕ,
          umouScaleMinorCoeff a X m_arc t =
            ((Q : ℂ))⁻¹ *
              (Finset.range Q).sum (fun k => F k * umouCircleChar Q (-((k : ℤ) * (t : ℤ)))) := by
      intro t
      unfold umouScaleMinorCoeff umouScaleArcCoeff
      dsimp [Q, F]
      congr 1
      have h_filt : (Finset.range (umouScaleCircleMod X)).filter (fun k => k ∈ m_arc) = m_arc := by
        ext k
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun hk => ⟨h_sub hk, hk⟩⟩
      conv_lhs => rw [← h_filt]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _hk
      split_ifs <;> simp
    have h_plan := umou_discrete_circle_plancherel Q hQ_pos F
    have h_rhs_F :
        (Finset.range Q).sum (fun k => ‖F k‖ ^ 2) =
          m_arc.sum (fun k => ‖umouScaleExpSum a X k‖ ^ 4) := by
      have h_filt : (Finset.range Q).filter (fun k => k ∈ m_arc) = m_arc := by
        ext k
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun hk => ⟨h_sub hk, hk⟩⟩
      conv_rhs => rw [← h_filt]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _hk
      dsimp [F]
      split_ifs with hkm
      · rw [norm_pow]
        ring
      · simp
    -- 1. Embed even targets `n ∈ Icc 2 (X / 2) ↦ 2 * n ∈ range Q`
    have h_even_inj : Set.InjOn (fun n : ℕ => 2 * n) ↑(Finset.Icc 2 (X / 2)) := by
      intro n1 _hn1 n2 _hn2 h_eq
      dsimp at h_eq
      omega
    have h_even_sub : (Finset.Icc 2 (X / 2)).image (fun n => 2 * n) ⊆ Finset.range Q := by
      intro t ht
      rw [Finset.mem_image] at ht
      rcases ht with ⟨n, hn, rfl⟩
      have hn_hi := (Finset.mem_Icc.mp hn).2
      rw [Finset.mem_range]
      dsimp [Q, umouScaleCircleMod]
      omega
    have h_bessel :
        (Finset.Icc 2 (X / 2)).sum (fun n => ‖umouScaleMinorCoeff a X m_arc (2 * n)‖ ^ 2) ≤
          ((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => ‖umouScaleExpSum a X k‖ ^ 4) := by
      have h_img_sum :=
        Finset.sum_image (f := fun t => ‖umouScaleMinorCoeff a X m_arc t‖ ^ 2) h_even_inj
      rw [← h_img_sum]
      calc
        ((Finset.Icc 2 (X / 2)).image (fun n => 2 * n)).sum
            (fun t => ‖umouScaleMinorCoeff a X m_arc t‖ ^ 2)
          ≤ (Finset.range Q).sum (fun t => ‖umouScaleMinorCoeff a X m_arc t‖ ^ 2) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg h_even_sub
            intro t _ht _hnot
            positivity
        _ = (Finset.range Q).sum (fun r =>
              ‖((Q : ℂ))⁻¹ *
                (Finset.range Q).sum (fun k => F k * umouCircleChar Q (-((k : ℤ) * (r : ℤ))))‖ ^ 2) := by
            apply Finset.sum_congr rfl
            intro r _hr
            rw [h_minor_eq r]
        _ = ((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => ‖umouScaleExpSum a X k‖ ^ 4) := by
            rw [h_plan, h_rhs_F]
    -- 2. Pull out `M_min^2` and extend `m_arc ⊆ range Q`
    have h_l4_le_l2 :
        ((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => ‖umouScaleExpSum a X k‖ ^ 4) ≤
          M_min ^ 2 *
            (((1 : ℝ) / (Q : ℝ)) *
              (Finset.range Q).sum (fun k => ‖umouScaleExpSum a X k‖ ^ 2)) := by
      have h_inv_nonneg : 0 ≤ (1 : ℝ) / (Q : ℝ) := by positivity
      have h_step1 :
          m_arc.sum (fun k => ‖umouScaleExpSum a X k‖ ^ 4) ≤
            M_min ^ 2 * m_arc.sum (fun k => ‖umouScaleExpSum a X k‖ ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        have h_le := h_sup k hk
        have h_nn := norm_nonneg (umouScaleExpSum a X k)
        have h_sq_le : ‖umouScaleExpSum a X k‖ ^ 2 ≤ M_min ^ 2 := by nlinarith
        have h_pow4 : ‖umouScaleExpSum a X k‖ ^ 4 =
            ‖umouScaleExpSum a X k‖ ^ 2 * ‖umouScaleExpSum a X k‖ ^ 2 := by ring
        rw [h_pow4]
        exact mul_le_mul_of_nonneg_right h_sq_le (by positivity)
      have h_step2 :
          m_arc.sum (fun k => ‖umouScaleExpSum a X k‖ ^ 2) ≤
            (Finset.range Q).sum (fun k => ‖umouScaleExpSum a X k‖ ^ 2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg h_sub
        intro k _hk _hnot
        positivity
      have h_comb :
          m_arc.sum (fun k => ‖umouScaleExpSum a X k‖ ^ 4) ≤
            M_min ^ 2 * (Finset.range Q).sum (fun k => ‖umouScaleExpSum a X k‖ ^ 2) :=
        le_trans h_step1 (mul_le_mul_of_nonneg_left h_step2 (by positivity))
      calc
        ((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => ‖umouScaleExpSum a X k‖ ^ 4)
          ≤ ((1 : ℝ) / (Q : ℝ)) *
              (M_min ^ 2 * (Finset.range Q).sum (fun k => ‖umouScaleExpSum a X k‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h_comb h_inv_nonneg
        _ = M_min ^ 2 *
              (((1 : ℝ) / (Q : ℝ)) *
                (Finset.range Q).sum (fun k => ‖umouScaleExpSum a X k‖ ^ 2)) := by ring
    have h_parseval := umou_scale_exp_sum_parseval a X
    refine ⟨h_bessel, h_l4_le_l2, h_parseval, ?_⟩
    calc
      (Finset.Icc 2 (X / 2)).sum (fun n => ‖umouScaleMinorCoeff a X m_arc (2 * n)‖ ^ 2)
        ≤ M_min ^ 2 *
            (((1 : ℝ) / (Q : ℝ)) *
              (Finset.range Q).sum (fun k => ‖umouScaleExpSum a X k‖ ^ 2)) :=
          le_trans h_bessel h_l4_le_l2
      _ = M_min ^ 2 * (Finset.Icc 1 X).sum (fun m => (a m) ^ 2) := by
          dsimp [Q]
          rw [h_parseval]
  refine ⟨h_general, ?_⟩
  intro X m_arc M_min hX1 h_sub hM_nonneg h_sup
  have hX1_real : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have h_logX_nonneg : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1_real
  have h_prime_l2 :
      (Finset.Icc 1 X).sum (fun m => (umouPrimeLogWeight m) ^ 2) ≤
        Real.log 4 * (X : ℝ) * Real.log (X : ℝ) := by
    have h_le_theta :
        (Finset.Icc 1 X).sum (fun m => (umouPrimeLogWeight m) ^ 2) ≤
          Real.log (X : ℝ) * umouChebyshevTheta X := by
      unfold umouChebyshevTheta
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmX⟩
      unfold umouPrimeLogWeight
      split_ifs with hmp
      · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm_le_X : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast hmX
        have h_lm_le : Real.log (m : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hm_pos hm_le_X
        have h_lm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
        rw [sq]
        exact mul_le_mul_of_nonneg_right h_lm_le h_lm_nn
      · norm_num
    have h_cheb := umou_chebyshev_theta_le_mul_log_four.2 X
    calc
      (Finset.Icc 1 X).sum (fun m => (umouPrimeLogWeight m) ^ 2)
        ≤ Real.log (X : ℝ) * ((X : ℝ) * Real.log 4) :=
          le_trans h_le_theta (mul_le_mul_of_nonneg_left h_cheb h_logX_nonneg)
      _ = Real.log 4 * (X : ℝ) * Real.log (X : ℝ) := by ring
  have h_bessel_prime := (h_general umouPrimeLogWeight X m_arc M_min h_sub hM_nonneg h_sup).2.2.2
  have h_step_bessel :
      (Finset.Icc 2 (X / 2)).sum
          (fun n => ‖umouScaleMinorCoeff umouPrimeLogWeight X m_arc (2 * n)‖ ^ 2) ≤
        Real.log 4 * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2 := by
    calc
      (Finset.Icc 2 (X / 2)).sum
          (fun n => ‖umouScaleMinorCoeff umouPrimeLogWeight X m_arc (2 * n)‖ ^ 2)
        ≤ M_min ^ 2 * (Real.log 4 * (X : ℝ) * Real.log (X : ℝ)) :=
          le_trans h_bessel_prime (mul_le_mul_of_nonneg_left h_prime_l2 (by positivity))
      _ = Real.log 4 * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2 := by ring
  have h_l4_lt := umou_log_two_lt_seven_tenths.2.2
  have h_7_5 :
      Real.log 4 * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2 ≤
        (7 / 5 : ℝ) * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2 := by
    have h_fac_nn : 0 ≤ (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2 := by positivity
    have h_l4_le : Real.log 4 ≤ (7 / 5 : ℝ) := le_of_lt h_l4_lt
    calc
      Real.log 4 * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2
        = Real.log 4 * ((X : ℝ) * Real.log (X : ℝ) * M_min ^ 2) := by ring
      _ ≤ (7 / 5 : ℝ) * ((X : ℝ) * Real.log (X : ℝ) * M_min ^ 2) :=
          mul_le_mul_of_nonneg_right h_l4_le h_fac_nn
      _ = (7 / 5 : ℝ) * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2 := by ring
  exact ⟨h_prime_l2, h_step_bessel, h_7_5⟩

/-! ## Section 2: Binary Goldbach Exceptional Set `E(X)`, `X < 10000` Zero-Exception Theorem & Markov-Bessel Bound -/

/-- Binary Goldbach exceptional half-even set `{n ∈ Icc 2 (X/2) | umouR2 n = 0}` (`4 ≤ 2n ≤ X`). -/
def umouGoldbachExceptionalSet (X : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (X / 2)).filter (fun n => umouR2 n = 0)

/-- Binary Goldbach exceptional even-integer count `E(X) = #{4 ≤ 2n ≤ X | 2n ∉ P + P}`. -/
def umouGoldbachExceptionalCount (X : ℕ) : ℕ :=
  (umouGoldbachExceptionalSet X).card

theorem umou_mem_icc_half_iff (X n : ℕ) :
    n ∈ Finset.Icc 2 (X / 2) ↔ 4 ≤ 2 * n ∧ 2 * n ≤ X := by
  simp only [Finset.mem_Icc]
  omega

/-- Unconditional low-range zero-exception theorem from Module 40's pure-kernel `decide` certificate:
    `E(X) = 0` for all `X < 10000`, and every exceptional element satisfies `10000 ≤ 2n ≤ X`. -/
theorem umou_goldbach_exceptional_count_eq_zero_below_10000 :
    (∀ X : ℕ, X < 10000 →
      umouGoldbachExceptionalSet X = ∅ ∧ umouGoldbachExceptionalCount X = 0) ∧
    (∀ X n : ℕ, n ∈ umouGoldbachExceptionalSet X → 10000 ≤ 2 * n ∧ 2 * n ≤ X) := by
  have h_ge10000 :
      ∀ X n : ℕ, n ∈ umouGoldbachExceptionalSet X → 10000 ≤ 2 * n ∧ 2 * n ≤ X := by
    intro X n hn
    unfold umouGoldbachExceptionalSet at hn
    rw [Finset.mem_filter, umou_mem_icc_half_iff] at hn
    rcases hn with ⟨⟨h_lo, h_hi⟩, hr2_zero⟩
    refine ⟨?_, h_hi⟩
    by_contra h_lt
    have hr2_pos := umou_executable_finite_cert_10000 n (by omega) (by omega)
    omega
  refine ⟨?_, h_ge10000⟩
  intro X hX
  have h_emp : umouGoldbachExceptionalSet X = ∅ := by
    ext n
    simp only [Finset.notMem_empty, iff_false]
    intro hn
    have h_b := h_ge10000 X n hn
    omega
  exact ⟨h_emp, by unfold umouGoldbachExceptionalCount; rw [h_emp]; simp⟩

/-- Exact full-circle Fourier vanishing at any Goldbach-exceptional `n` (`umouR2 n = 0`, `2n ≤ X`):
    since no primes `p₁ + p₂ = 2n` exist (`p₁, p₂ ≤ 2n ≤ X`), `R_full^prime(2n) = 0` and
    `‖R_m^prime(2n)‖ = ‖R_M^prime(2n)‖`. -/
theorem umou_prime_full_coeff_eq_zero_of_r2_eq_zero
    (X n : ℕ) (m_arc : Finset ℕ)
    (hn_le : 2 * n ≤ X) (hr2 : umouR2 n = 0)
    (h_sub : m_arc ⊆ Finset.range (umouScaleCircleMod X)) :
    umouScaleFullCoeff umouPrimeLogWeight X (2 * n) = 0 ∧
    umouScaleMinorCoeff umouPrimeLogWeight X m_arc (2 * n) =
      - umouScaleMajorCoeff umouPrimeLogWeight X m_arc (2 * n) ∧
    ‖umouScaleMinorCoeff umouPrimeLogWeight X m_arc (2 * n)‖ =
      ‖umouScaleMajorCoeff umouPrimeLogWeight X m_arc (2 * n)‖ := by
  have h_no_pair : ¬ UmouStrongGoldbachAt n := by
    intro h_sg
    have h_pos := (umou_r2_pos_iff_strong_goldbach n).mpr h_sg
    omega
  set Q : ℕ := umouScaleCircleMod X
  have hQ_pos : 0 < Q := umou_scale_circle_mod_pos X
  have h_full_zero : umouScaleFullCoeff umouPrimeLogWeight X (2 * n) = 0 := by
    unfold umouScaleFullCoeff umouScaleArcCoeff
    suffices h_sum0 :
        (Finset.range Q).sum (fun k =>
          (umouScaleExpSum umouPrimeLogWeight X k) ^ 2 *
            umouCircleChar Q (-((k : ℤ) * ((2 * n : ℕ) : ℤ)))) = 0 by
      dsimp [Q] at h_sum0
      push_cast
      rw [h_sum0, mul_zero]
    have h_expand :
        ∀ k : ℕ,
          (umouScaleExpSum umouPrimeLogWeight X k) ^ 2 *
            umouCircleChar Q (-((k : ℤ) * ((2 * n : ℕ) : ℤ))) =
          (Finset.Icc 1 X).sum (fun m1 =>
            (Finset.Icc 1 X).sum (fun m2 =>
              (umouPrimeLogWeight m1 : ℂ) * (umouPrimeLogWeight m2 : ℂ) *
                umouCircleChar Q ((k : ℤ) * ((m1 : ℤ) + (m2 : ℤ) - ((2 * n : ℕ) : ℤ))))) := by
      intro k
      unfold umouScaleExpSum
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m1 _hm1
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m2 _hm2
      have h_char :
          umouCircleChar Q ((k : ℤ) * (m1 : ℤ)) *
            umouCircleChar Q ((k : ℤ) * (m2 : ℤ)) *
            umouCircleChar Q (-((k : ℤ) * ((2 * n : ℕ) : ℤ))) =
          umouCircleChar Q ((k : ℤ) * ((m1 : ℤ) + (m2 : ℤ) - ((2 * n : ℕ) : ℤ))) := by
        rw [← umouCircleChar_add, ← umouCircleChar_add]
        congr 1
        ring
      calc
        ((umouPrimeLogWeight m1 : ℂ) * umouCircleChar Q ((k : ℤ) * (m1 : ℤ))) *
          ((umouPrimeLogWeight m2 : ℂ) * umouCircleChar Q ((k : ℤ) * (m2 : ℤ))) *
          umouCircleChar Q (-((k : ℤ) * ((2 * n : ℕ) : ℤ)))
          = (umouPrimeLogWeight m1 : ℂ) * (umouPrimeLogWeight m2 : ℂ) *
            (umouCircleChar Q ((k : ℤ) * (m1 : ℤ)) *
              umouCircleChar Q ((k : ℤ) * (m2 : ℤ)) *
              umouCircleChar Q (-((k : ℤ) * ((2 * n : ℕ) : ℤ)))) := by ring
        _ = (umouPrimeLogWeight m1 : ℂ) * (umouPrimeLogWeight m2 : ℂ) *
            umouCircleChar Q ((k : ℤ) * ((m1 : ℤ) + (m2 : ℤ) - ((2 * n : ℕ) : ℤ))) := by
            rw [h_char]
    trans (Finset.range Q).sum (fun k =>
      (Finset.Icc 1 X).sum (fun m1 =>
        (Finset.Icc 1 X).sum (fun m2 =>
          (umouPrimeLogWeight m1 : ℂ) * (umouPrimeLogWeight m2 : ℂ) *
            umouCircleChar Q ((k : ℤ) * ((m1 : ℤ) + (m2 : ℤ) - ((2 * n : ℕ) : ℤ))))))
    · apply Finset.sum_congr rfl
      intro k _hk
      exact h_expand k
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro m1 hm1
    have hm1_b := Finset.mem_Icc.mp hm1
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro m2 hm2
    have hm2_b := Finset.mem_Icc.mp hm2
    rw [← Finset.mul_sum]
    have h_abs : |(m1 : ℤ) + (m2 : ℤ) - ((2 * n : ℕ) : ℤ)| < (Q : ℤ) := by
      dsimp [Q, umouScaleCircleMod]
      rw [abs_lt]
      omega
    rw [umou_circle_char_orthogonality Q ((m1 : ℤ) + (m2 : ℤ) - ((2 * n : ℕ) : ℤ)) hQ_pos h_abs]
    by_cases h_sum_eq : m1 + m2 = 2 * n
    · have h_w_zero : (umouPrimeLogWeight m1 : ℂ) * (umouPrimeLogWeight m2 : ℂ) = 0 := by
        unfold umouPrimeLogWeight
        by_cases hp1 : Nat.Prime m1
        · by_cases hp2 : Nat.Prime m2
          · exfalso
            exact h_no_pair ⟨m1, m2, hp1, hp2, h_sum_eq⟩
          · simp [hp2]
        · simp [hp1]
      rw [h_w_zero, zero_mul]
    · have h_ne0 : (m1 : ℤ) + (m2 : ℤ) - ((2 * n : ℕ) : ℤ) ≠ 0 := by omega
      simp only [h_ne0, ↓reduceIte, mul_zero]
  have h_split := umou_scale_full_eq_major_add_minor umouPrimeLogWeight X (2 * n) m_arc h_sub
  rw [h_full_zero] at h_split
  have h_neg :
      umouScaleMinorCoeff umouPrimeLogWeight X m_arc (2 * n) =
        - umouScaleMajorCoeff umouPrimeLogWeight X m_arc (2 * n) := by
    exact eq_neg_of_add_eq_zero_right h_split.symm
  refine ⟨h_full_zero, h_neg, ?_⟩
  rw [h_neg, norm_neg]

/-- Theorem 44A.2 (`umou_goldbach_exceptional_set_markov_bessel_bound`):
    (1) Unconditional zero-exception guarantee `umouGoldbachExceptionalCount X = 0` for all `X < 10000`;
    (2) Exact minor/major norm equality `‖R_m^prime(2n)‖ = ‖R_M^prime(2n)‖` on `umouGoldbachExceptionalSet X`;
    (3) Unconditional Markov-Bessel cardinality inequality for any exceptional subset `S ⊆ umouGoldbachExceptionalSet X`:
        `(S.card : ℝ) ≤ ((log 4 * log X) / c_maj^2) * (M_min^2 / X) ≤ (((7/5) * log X) / c_maj^2) * (M_min^2 / X)`. -/
theorem umou_goldbach_exceptional_set_markov_bessel_bound :
    (∀ X : ℕ, X < 10000 → umouGoldbachExceptionalCount X = 0) ∧
    (∀ X n : ℕ, n ∈ umouGoldbachExceptionalSet X → 10000 ≤ 2 * n ∧ 2 * n ≤ X) ∧
    (∀ (X : ℕ) (S m_arc : Finset ℕ) (c_maj M_min : ℝ),
      1 ≤ X →
      S ⊆ umouGoldbachExceptionalSet X →
      m_arc ⊆ Finset.range (umouScaleCircleMod X) →
      0 < c_maj →
      0 ≤ M_min →
      (∀ n ∈ S, c_maj * (X : ℝ) ≤ ‖umouScaleMajorCoeff umouPrimeLogWeight X m_arc (2 * n)‖) →
      (∀ k ∈ m_arc, ‖umouScaleExpSum umouPrimeLogWeight X k‖ ≤ M_min) →
      (S.card : ℝ) * (c_maj * (X : ℝ)) ^ 2 ≤
        Real.log 4 * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2 ∧
      (S.card : ℝ) ≤
        ((Real.log 4 * Real.log (X : ℝ)) / (c_maj ^ 2)) * (M_min ^ 2 / (X : ℝ)) ∧
      (S.card : ℝ) ≤
        (((7 / 5 : ℝ) * Real.log (X : ℝ)) / (c_maj ^ 2)) * (M_min ^ 2 / (X : ℝ))) := by
  refine ⟨fun X hX => (umou_goldbach_exceptional_count_eq_zero_below_10000.1 X hX).2,
    umou_goldbach_exceptional_count_eq_zero_below_10000.2, ?_⟩
  intro X S m_arc c_maj M_min hX1 hS_sub hm_sub hc_pos hM_nn h_maj h_min
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ne : (X : ℝ) ≠ 0 := ne_of_gt hX_pos
  have hc_ne : c_maj ≠ 0 := ne_of_gt hc_pos
  have hS_icc : S ⊆ Finset.Icc 2 (X / 2) := by
    intro n hn
    exact (Finset.mem_filter.mp (hS_sub hn)).1
  have h_markov :
      (S.card : ℝ) * (c_maj * (X : ℝ)) ^ 2 ≤
        (Finset.Icc 2 (X / 2)).sum
          (fun n => ‖umouScaleMinorCoeff umouPrimeLogWeight X m_arc (2 * n)‖ ^ 2) := by
    calc
      (S.card : ℝ) * (c_maj * (X : ℝ)) ^ 2
        = S.sum (fun _n => (c_maj * (X : ℝ)) ^ 2) := by simp
      _ ≤ S.sum (fun n => ‖umouScaleMinorCoeff umouPrimeLogWeight X m_arc (2 * n)‖ ^ 2) := by
          apply Finset.sum_le_sum
          intro n hn
          have hn_exc := hS_sub hn
          rcases Finset.mem_filter.mp hn_exc with ⟨hn_icc, hr2⟩
          have hn_2X := (umou_mem_icc_half_iff X n).mp hn_icc
          have h_norm_eq :=
            (umou_prime_full_coeff_eq_zero_of_r2_eq_zero X n m_arc hn_2X.2 hr2 hm_sub).2.2
          rw [h_norm_eq]
          have h_lo := h_maj n hn
          have h_nn : 0 ≤ c_maj * (X : ℝ) := by positivity
          nlinarith
      _ ≤ (Finset.Icc 2 (X / 2)).sum
            (fun n => ‖umouScaleMinorCoeff umouPrimeLogWeight X m_arc (2 * n)‖ ^ 2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hS_icc
          intro n _hn _hnot
          positivity
  rcases (umou_discrete_bessel_fourth_moment_and_chebyshev_l2_closure.2 X m_arc M_min
    hX1 hm_sub hM_nn h_min) with ⟨_h_l2, h_bessel_l4, h_bessel_75⟩
  have h_main_ineq :
      (S.card : ℝ) * (c_maj * (X : ℝ)) ^ 2 ≤
        Real.log 4 * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2 :=
    le_trans h_markov h_bessel_l4
  have h_denom_pos : 0 < (c_maj * (X : ℝ)) ^ 2 := by positivity
  have h_div_l4 :
      (S.card : ℝ) ≤
        ((Real.log 4 * Real.log (X : ℝ)) / (c_maj ^ 2)) * (M_min ^ 2 / (X : ℝ)) := by
    have h1 : (S.card : ℝ) ≤ (Real.log 4 * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2) /
        ((c_maj * (X : ℝ)) ^ 2) :=
      (le_div_iff₀ h_denom_pos).mpr h_main_ineq
    have h_eq :
        (Real.log 4 * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2) / ((c_maj * (X : ℝ)) ^ 2) =
          ((Real.log 4 * Real.log (X : ℝ)) / (c_maj ^ 2)) * (M_min ^ 2 / (X : ℝ)) := by
      field_simp [hX_ne, hc_ne]
    rwa [h_eq] at h1
  have h_div_75 :
      (S.card : ℝ) ≤
        (((7 / 5 : ℝ) * Real.log (X : ℝ)) / (c_maj ^ 2)) * (M_min ^ 2 / (X : ℝ)) := by
    have h1 : (S.card : ℝ) ≤ ((7 / 5 : ℝ) * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2) /
        ((c_maj * (X : ℝ)) ^ 2) :=
      (le_div_iff₀ h_denom_pos).mpr (le_trans h_main_ineq h_bessel_75)
    have h_eq :
        ((7 / 5 : ℝ) * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2) / ((c_maj * (X : ℝ)) ^ 2) =
          (((7 / 5 : ℝ) * Real.log (X : ℝ)) / (c_maj ^ 2)) * (M_min ^ 2 / (X : ℝ)) := by
      field_simp [hX_ne, hc_ne]
    rwa [h_eq] at h1
  exact ⟨h_main_ineq, h_div_l4, h_div_75⟩

/-! ## Section 3: MPR (`19/24`) Minor-Arc Absorption & Pintz-Althöfer `7/12` Exceptional-Set Theorem -/

/-- Maynard-Pandey-Radziwiłł (2026) minor-arc exponential-sum exponent `19 / 24` (vs. Vinogradov's `4 / 5`). -/
def umouMPRExpSumExponent : ℚ := 19 / 24

/-- Vinogradov (1937) minor-arc exponential-sum benchmark `4 / 5`. -/
def umouVinogradovExpSumExponent : ℚ := 4 / 5

/-- Minimum major-arc cutoff exponent `ϖ ≥ 5 / 12` at which `1 - ϖ/2 ≤ 19 / 24`. -/
def umouPintzMajorArcCutoffThreshold : ℚ := 5 / 12

/-- Pintz explicit major-arc cutoff base `4 / 9` under quasi-Riemann zero-free half-plane `H_{θ_0}` (`4/9 - 5/12 = 1/36 > 0`). -/
def umouPintzQuasiRHCutoffBase : ℚ := 4 / 9

/-- Pintz-Althöfer (2026) exceptional-set exponent `2 * (19/24) - 1 = 7 / 12`. -/
def umouPintzAlthoferExceptionalExponent : ℚ := 7 / 12

/-- Classical Vinogradov-Vaughan exceptional-set exponent `2 * (4/5) - 1 = 3 / 5`. -/
def umouVinogradovExceptionalExponent : ℚ := 3 / 5

/-- Quasi-Riemann zero-free half-plane benchmark `θ_0 = 7 / 8 = 0.875` (`2026` preprints, conditionally isolated). -/
def umouQuasiRHPreprintTheta0 : ℚ := 7 / 8

/-- Xu-Sang (2026) refined quasi-Riemann benchmark `θ_0 = 8748867 / 10000000 < 7 / 8` (conditionally isolated). -/
def umouXuSangRefinedTheta0 : ℚ := 8748867 / 10000000

/-- Elementary unconditional absorption `log X ≤ (1 / δ) * X ^ δ` for every `X > 0` and `δ > 0`. -/
theorem umou_log_le_inv_mul_rpow (X : ℝ) (δ : ℝ) (hX : 0 < X) (hδ : 0 < δ) :
    Real.log X ≤ (1 / δ) * (X ^ δ) := by
  have h_exp := Real.add_one_le_exp (Real.log X * δ)
  rw [← Real.rpow_def_of_pos hX δ] at h_exp
  have h1 : Real.log X * δ ≤ X ^ δ := by linarith
  have hδ_ne : δ ≠ 0 := ne_of_gt hδ
  calc
    Real.log X = (Real.log X * δ) / δ := by field_simp [hδ_ne]
    _ ≤ (X ^ δ) / δ := div_le_div_of_nonneg_right h1 (le_of_lt hδ)
    _ = (1 / δ) * (X ^ δ) := by ring

/-- Explicitly isolated conditional analytic hypothesis packaging MPR (`19/24`, `arXiv:2608.14777`)
    and the quasi-Riemann major-arc cutoff (`ϖ ≥ 5/12`, e.g. `ϖ = 4/9 - δ` under `H_{θ_0}`) on the
    constructive discrete circle `ℤ / (2X + 1)ℤ` for `X ≥ 10000`. -/
def UmouMPRQuasiRHStage4Hypothesis (ε : ℝ) : Prop :=
  ∃ (m_arc : ℕ → Finset ℕ) (varpi c_maj C_MPR : ℝ),
    (5 / 12 : ℝ) ≤ varpi ∧
    0 < c_maj ∧
    0 ≤ C_MPR ∧
    (∀ X : ℕ, 10000 ≤ X → m_arc X ⊆ Finset.range (umouScaleCircleMod X)) ∧
    (∀ X : ℕ, 10000 ≤ X →
      ∀ n ∈ umouGoldbachExceptionalSet X,
        c_maj * ((X : ℝ) ^ ((1 : ℝ) - ε / 6)) ≤
          ‖umouScaleMajorCoeff umouPrimeLogWeight X (m_arc X) (2 * n)‖) ∧
    (∀ X : ℕ, 10000 ≤ X →
      ∀ k ∈ m_arc X,
        ‖umouScaleExpSum umouPrimeLogWeight X k‖ ≤
          C_MPR * ((X : ℝ) ^ (ε / 6)) *
            (((X : ℝ) ^ ((1 : ℝ) - varpi / 2)) + ((X : ℝ) ^ (19 / 24 : ℝ))))

/-- Theorem 44A.3 (`umou_mpr_19_24_pintz_althofer_7_12_exceptional_set_theorem`):
    (1) Exact exponent identities: `4/9 - 5/12 = 1/36`, `8748867/10000000 < 7/8`, `2*(19/24) - 1 = 7/12 < 3/5` (`gap 1/60`);
    (2) Unconditional MPR two-term minor-arc absorption `(X : ℝ)^(1 - ϖ/2) ≤ (X : ℝ)^(19/24)` whenever `ϖ ≥ 5/12` and `X ≥ 1`;
    (3) Kernel derivation of `umouGoldbachExceptionalCount X ≤ C_PA * (X : ℝ)^(7/12 + ε)` for ALL `X ≥ 2` from
        `UmouMPRQuasiRHStage4Hypothesis ε` (`ε > 0`), combining Theorem 44A.1's discrete Bessel + Module 43's Chebyshev `L^2`
        closure (`X ≥ 10000`) with Module 40's unconditional `E(X) = 0` certificate (`2 ≤ X < 10000`). -/
theorem umou_mpr_19_24_pintz_althofer_7_12_exceptional_set_theorem :
    (umouPintzQuasiRHCutoffBase - umouPintzMajorArcCutoffThreshold = (1 / 36 : ℚ) ∧
     umouXuSangRefinedTheta0 < umouQuasiRHPreprintTheta0 ∧
     2 * umouMPRExpSumExponent - 1 = umouPintzAlthoferExceptionalExponent ∧
     2 * umouVinogradovExpSumExponent - 1 = umouVinogradovExceptionalExponent ∧
     umouVinogradovExceptionalExponent - umouPintzAlthoferExceptionalExponent = (1 / 60 : ℚ) ∧
     (∀ δ : ℝ, δ ≤ (1 / 36 : ℝ) → (5 / 12 : ℝ) ≤ (4 / 9 : ℝ) - δ)) ∧
    (∀ (X_real varpi eta C_MPR M_min : ℝ),
      1 ≤ X_real →
      (5 / 12 : ℝ) ≤ varpi →
      0 ≤ C_MPR →
      M_min ≤ C_MPR * (X_real ^ eta) * (X_real ^ (1 - varpi / 2) + X_real ^ (19 / 24 : ℝ)) →
      X_real ^ (1 - varpi / 2) ≤ X_real ^ (19 / 24 : ℝ) ∧
      M_min ≤ 2 * C_MPR * (X_real ^ ((19 / 24 : ℝ) + eta))) ∧
    (∀ (ε : ℝ),
      0 < ε →
      UmouMPRQuasiRHStage4Hypothesis ε →
      ∃ C_PA : ℝ, 0 ≤ C_PA ∧
        ∀ X : ℕ, 2 ≤ X →
          (umouGoldbachExceptionalCount X : ℝ) ≤ C_PA * ((X : ℝ) ^ ((7 / 12 : ℝ) + ε))) := by
  have h_constants :
      umouPintzQuasiRHCutoffBase - umouPintzMajorArcCutoffThreshold = (1 / 36 : ℚ) ∧
      umouXuSangRefinedTheta0 < umouQuasiRHPreprintTheta0 ∧
      2 * umouMPRExpSumExponent - 1 = umouPintzAlthoferExceptionalExponent ∧
      2 * umouVinogradovExpSumExponent - 1 = umouVinogradovExceptionalExponent ∧
      umouVinogradovExceptionalExponent - umouPintzAlthoferExceptionalExponent = (1 / 60 : ℚ) ∧
      (∀ δ : ℝ, δ ≤ (1 / 36 : ℝ) → (5 / 12 : ℝ) ≤ (4 / 9 : ℝ) - δ) := by
    dsimp [umouPintzQuasiRHCutoffBase, umouPintzMajorArcCutoffThreshold,
      umouXuSangRefinedTheta0, umouQuasiRHPreprintTheta0,
      umouMPRExpSumExponent, umouPintzAlthoferExceptionalExponent,
      umouVinogradovExpSumExponent, umouVinogradovExceptionalExponent]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro δ hδ
    linarith
  have h_absorb :
      ∀ (X_real varpi eta C_MPR M_min : ℝ),
        1 ≤ X_real →
        (5 / 12 : ℝ) ≤ varpi →
        0 ≤ C_MPR →
        M_min ≤ C_MPR * (X_real ^ eta) * (X_real ^ (1 - varpi / 2) + X_real ^ (19 / 24 : ℝ)) →
        X_real ^ (1 - varpi / 2) ≤ X_real ^ (19 / 24 : ℝ) ∧
        M_min ≤ 2 * C_MPR * (X_real ^ ((19 / 24 : ℝ) + eta)) := by
    intro X_real varpi eta C_MPR M_min hX1 h_varpi hC_nn hM_le
    have hX_pos : 0 < X_real := by linarith
    have h_exp_le : 1 - varpi / 2 ≤ (19 / 24 : ℝ) := by linarith
    have h_rpow_le : X_real ^ (1 - varpi / 2) ≤ X_real ^ (19 / 24 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 h_exp_le
    refine ⟨h_rpow_le, ?_⟩
    have h_eta_nn : 0 ≤ C_MPR * (X_real ^ eta) :=
      mul_nonneg hC_nn (Real.rpow_nonneg (le_of_lt hX_pos) eta)
    have h_sum_le : X_real ^ (1 - varpi / 2) + X_real ^ (19 / 24 : ℝ) ≤
        2 * (X_real ^ (19 / 24 : ℝ)) := by linarith
    calc
      M_min ≤ C_MPR * (X_real ^ eta) * (2 * (X_real ^ (19 / 24 : ℝ))) :=
        le_trans hM_le (mul_le_mul_of_nonneg_left h_sum_le h_eta_nn)
      _ = 2 * C_MPR * ((X_real ^ (19 / 24 : ℝ)) * (X_real ^ eta)) := by ring
      _ = 2 * C_MPR * (X_real ^ ((19 / 24 : ℝ) + eta)) := by
        rw [← Real.rpow_add hX_pos]
  refine ⟨h_constants, h_absorb, ?_⟩
  intro ε hε_pos H
  rcases H with ⟨m_arc, varpi, c_maj, C_MPR, h_varpi, hc_pos, hC_nn, h_sub, h_maj, h_min⟩
  set C_PA : ℝ := ((168 / 5 : ℝ) * C_MPR ^ 2) / (ε * c_maj ^ 2)
  have hC_PA_nn : 0 ≤ C_PA := by dsimp [C_PA]; positivity
  refine ⟨C_PA, hC_PA_nn, ?_⟩
  intro X hX2
  have hX1 : 1 ≤ X := by omega
  have hX_real1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  by_cases h_low : X < 10000
  · have h_zero := (umou_goldbach_exceptional_count_eq_zero_below_10000.1 X h_low).2
    rw [h_zero]
    simp only [Nat.cast_zero]
    exact mul_nonneg hC_PA_nn (Real.rpow_nonneg (le_of_lt hX_pos) _)
  · have hX_ge : 10000 ≤ X := by omega
    set M_min : ℝ := 2 * C_MPR * ((X : ℝ) ^ ((19 / 24 : ℝ) + ε / 6))
    have hM_nn : 0 ≤ M_min := by
      dsimp [M_min]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hX_pos) _)
    have h_min_abs : ∀ k ∈ m_arc X, ‖umouScaleExpSum umouPrimeLogWeight X k‖ ≤ M_min := by
      intro k hk
      exact (h_absorb (X : ℝ) varpi (ε / 6) C_MPR
        ‖umouScaleExpSum umouPrimeLogWeight X k‖ hX_real1 h_varpi hC_nn (h_min X hX_ge k hk)).2
    -- Apply Theorem 44A.2 with normalized major-arc constant `c_eff = c_maj * X ^ (-ε / 6)`
    set c_eff : ℝ := c_maj * ((X : ℝ) ^ (-(ε / 6)))
    have hc_eff_pos : 0 < c_eff :=
      mul_pos hc_pos (Real.rpow_pos_of_pos hX_pos _)
    have h_maj_eff :
        ∀ n ∈ umouGoldbachExceptionalSet X,
          c_eff * (X : ℝ) ≤
            ‖umouScaleMajorCoeff umouPrimeLogWeight X (m_arc X) (2 * n)‖ := by
      intro n hn
      have h_eq_x : c_eff * (X : ℝ) = c_maj * ((X : ℝ) ^ ((1 : ℝ) - ε / 6)) := by
        dsimp [c_eff]
        calc
          c_maj * ((X : ℝ) ^ (-(ε / 6))) * (X : ℝ)
            = c_maj * (((X : ℝ) ^ (-(ε / 6))) * ((X : ℝ) ^ (1 : ℝ))) := by
              rw [Real.rpow_one]
              ring
          _ = c_maj * ((X : ℝ) ^ (-(ε / 6) + (1 : ℝ))) := by
              rw [← Real.rpow_add hX_pos]
          _ = c_maj * ((X : ℝ) ^ ((1 : ℝ) - ε / 6)) := by
              congr 2
              ring
      rw [h_eq_x]
      exact h_maj X hX_ge n hn
    have h_mb :=
      (umou_goldbach_exceptional_set_markov_bessel_bound.2.2
        X (umouGoldbachExceptionalSet X) (m_arc X) c_eff M_min
        hX1 (Finset.Subset.refl _) (h_sub X hX_ge) hc_eff_pos hM_nn h_maj_eff h_min_abs).1
    -- `h_mb` combined with `log 4 < 7/5` and `log X ≤ (6 / ε) * X ^ (ε / 6)`:
    have h_l4_lt := umou_log_two_lt_seven_tenths.2.2
    have h_logX_le : Real.log (X : ℝ) ≤ (6 / ε) * ((X : ℝ) ^ (ε / 6)) := by
      have h1 := umou_log_le_inv_mul_rpow (X : ℝ) (ε / 6) hX_pos (by linarith)
      have h_inv : 1 / (ε / 6) = 6 / ε := by field_simp [ne_of_gt hε_pos]
      rwa [h_inv] at h1
    have h_lhs_eq :
        (c_eff * (X : ℝ)) ^ 2 = c_maj ^ 2 * ((X : ℝ) ^ ((2 : ℝ) - ε / 3)) := by
      dsimp [c_eff]
      have h_x1 : ((X : ℝ) ^ (-(ε / 6))) * (X : ℝ) = (X : ℝ) ^ ((1 : ℝ) - ε / 6) := by
        calc
          ((X : ℝ) ^ (-(ε / 6))) * (X : ℝ)
            = ((X : ℝ) ^ (-(ε / 6))) * ((X : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]
          _ = (X : ℝ) ^ (-(ε / 6) + (1 : ℝ)) := by rw [← Real.rpow_add hX_pos]
          _ = (X : ℝ) ^ ((1 : ℝ) - ε / 6) := by congr 1; ring
      have h_sq_pow :
          ((X : ℝ) ^ ((1 : ℝ) - ε / 6)) ^ 2 = (X : ℝ) ^ ((2 : ℝ) - ε / 3) := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) - ε / 6)) 2,
          ← Real.rpow_mul (le_of_lt hX_pos)]
        congr 1
        norm_num
        ring
      calc
        (c_maj * ((X : ℝ) ^ (-(ε / 6))) * (X : ℝ)) ^ 2
          = c_maj ^ 2 * (((X : ℝ) ^ (-(ε / 6)) * (X : ℝ)) ^ 2) := by ring
        _ = c_maj ^ 2 * (((X : ℝ) ^ ((1 : ℝ) - ε / 6)) ^ 2) := by rw [h_x1]
        _ = c_maj ^ 2 * ((X : ℝ) ^ ((2 : ℝ) - ε / 3)) := by rw [h_sq_pow]
    have h_M_sq :
        M_min ^ 2 = 4 * C_MPR ^ 2 * ((X : ℝ) ^ ((19 / 12 : ℝ) + ε / 3)) := by
      dsimp [M_min]
      have h_sq_pow :
          ((X : ℝ) ^ ((19 / 24 : ℝ) + ε / 6)) ^ 2 = (X : ℝ) ^ ((19 / 12 : ℝ) + ε / 3) := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ ((19 / 24 : ℝ) + ε / 6)) 2,
          ← Real.rpow_mul (le_of_lt hX_pos)]
        congr 1
        norm_num
        ring
      calc
        (2 * C_MPR * ((X : ℝ) ^ ((19 / 24 : ℝ) + ε / 6))) ^ 2
          = 4 * C_MPR ^ 2 * (((X : ℝ) ^ ((19 / 24 : ℝ) + ε / 6)) ^ 2) := by ring
        _ = 4 * C_MPR ^ 2 * ((X : ℝ) ^ ((19 / 12 : ℝ) + ε / 3)) := by rw [h_sq_pow]
    have h_rhs_bound :
        Real.log 4 * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2 ≤
          (((168 / 5 : ℝ) * C_MPR ^ 2) / ε) * ((X : ℝ) ^ ((31 / 12 : ℝ) + ε / 2)) := by
      have h_logX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_real1
      have h_step_l4 :
          Real.log 4 * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2 ≤
            (7 / 5 : ℝ) * (X : ℝ) * ((6 / ε) * ((X : ℝ) ^ (ε / 6))) * M_min ^ 2 := by
        have h1 : Real.log 4 * Real.log (X : ℝ) ≤ (7 / 5 : ℝ) * ((6 / ε) * ((X : ℝ) ^ (ε / 6))) := by
          have ha : Real.log 4 * Real.log (X : ℝ) ≤ (7 / 5 : ℝ) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right (le_of_lt h_l4_lt) h_logX_nn
          have hb : (7 / 5 : ℝ) * Real.log (X : ℝ) ≤
              (7 / 5 : ℝ) * ((6 / ε) * ((X : ℝ) ^ (ε / 6))) :=
            mul_le_mul_of_nonneg_left h_logX_le (by norm_num)
          exact le_trans ha hb
        have h_pos_fac : 0 ≤ (X : ℝ) * M_min ^ 2 := by positivity
        calc
          Real.log 4 * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2
            = (Real.log 4 * Real.log (X : ℝ)) * ((X : ℝ) * M_min ^ 2) := by ring
          _ ≤ ((7 / 5 : ℝ) * ((6 / ε) * ((X : ℝ) ^ (ε / 6)))) * ((X : ℝ) * M_min ^ 2) :=
              mul_le_mul_of_nonneg_right h1 h_pos_fac
          _ = (7 / 5 : ℝ) * (X : ℝ) * ((6 / ε) * ((X : ℝ) ^ (ε / 6))) * M_min ^ 2 := by ring
      have h_pow_comb :
          (X : ℝ) * ((X : ℝ) ^ (ε / 6)) * ((X : ℝ) ^ ((19 / 12 : ℝ) + ε / 3)) =
            (X : ℝ) ^ ((31 / 12 : ℝ) + ε / 2) := by
        calc
          (X : ℝ) * ((X : ℝ) ^ (ε / 6)) * ((X : ℝ) ^ ((19 / 12 : ℝ) + ε / 3))
            = ((X : ℝ) ^ (1 : ℝ)) * ((X : ℝ) ^ (ε / 6)) *
                ((X : ℝ) ^ ((19 / 12 : ℝ) + ε / 3)) := by rw [Real.rpow_one]
          _ = (X : ℝ) ^ ((1 : ℝ) + ε / 6 + ((19 / 12 : ℝ) + ε / 3)) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
          _ = (X : ℝ) ^ ((31 / 12 : ℝ) + ε / 2) := by congr 1; ring
      calc
        Real.log 4 * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2
          ≤ (7 / 5 : ℝ) * (X : ℝ) * ((6 / ε) * ((X : ℝ) ^ (ε / 6))) *
              (4 * C_MPR ^ 2 * ((X : ℝ) ^ ((19 / 12 : ℝ) + ε / 3))) := by
            rw [← h_M_sq]
            exact h_step_l4
        _ = (((168 / 5 : ℝ) * C_MPR ^ 2) / ε) *
              ((X : ℝ) * ((X : ℝ) ^ (ε / 6)) * ((X : ℝ) ^ ((19 / 12 : ℝ) + ε / 3))) := by
            field_simp [ne_of_gt hε_pos]
            ring
        _ = (((168 / 5 : ℝ) * C_MPR ^ 2) / ε) * ((X : ℝ) ^ ((31 / 12 : ℝ) + ε / 2)) := by
            rw [h_pow_comb]
    change (umouGoldbachExceptionalCount X : ℝ) * (c_eff * (X : ℝ)) ^ 2 ≤ _ at h_mb
    rw [h_lhs_eq] at h_mb
    have h_comb := le_trans h_mb h_rhs_bound
    have h_div_pos : 0 < c_maj ^ 2 * ((X : ℝ) ^ ((2 : ℝ) - ε / 3)) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos hX_pos _)
    have h_cnt_le :
        (umouGoldbachExceptionalCount X : ℝ) ≤
          ((((168 / 5 : ℝ) * C_MPR ^ 2) / ε) * ((X : ℝ) ^ ((31 / 12 : ℝ) + ε / 2))) /
            (c_maj ^ 2 * ((X : ℝ) ^ ((2 : ℝ) - ε / 3))) :=
      (le_div_iff₀ h_div_pos).mpr h_comb
    have h_quot_eq :
        ((((168 / 5 : ℝ) * C_MPR ^ 2) / ε) * ((X : ℝ) ^ ((31 / 12 : ℝ) + ε / 2))) /
            (c_maj ^ 2 * ((X : ℝ) ^ ((2 : ℝ) - ε / 3))) =
          C_PA * ((X : ℝ) ^ ((7 / 12 : ℝ) + (5 / 6 : ℝ) * ε)) := by
      dsimp [C_PA]
      have h_rpow_div :
          ((X : ℝ) ^ ((31 / 12 : ℝ) + ε / 2)) / ((X : ℝ) ^ ((2 : ℝ) - ε / 3)) =
            (X : ℝ) ^ ((7 / 12 : ℝ) + (5 / 6 : ℝ) * ε) := by
        rw [← Real.rpow_sub hX_pos]
        congr 1
        ring
      calc
        ((((168 / 5 : ℝ) * C_MPR ^ 2) / ε) * ((X : ℝ) ^ ((31 / 12 : ℝ) + ε / 2))) /
            (c_maj ^ 2 * ((X : ℝ) ^ ((2 : ℝ) - ε / 3)))
          = (((168 / 5 : ℝ) * C_MPR ^ 2) / (ε * c_maj ^ 2)) *
              (((X : ℝ) ^ ((31 / 12 : ℝ) + ε / 2)) / ((X : ℝ) ^ ((2 : ℝ) - ε / 3))) := by
            field_simp [ne_of_gt hε_pos, ne_of_gt hc_pos,
              ne_of_gt (Real.rpow_pos_of_pos hX_pos ((2 : ℝ) - ε / 3))]
        _ = (((168 / 5 : ℝ) * C_MPR ^ 2) / (ε * c_maj ^ 2)) *
              ((X : ℝ) ^ ((7 / 12 : ℝ) + (5 / 6 : ℝ) * ε)) := by rw [h_rpow_div]
    rw [h_quot_eq] at h_cnt_le
    have h_exp_mono :
        (X : ℝ) ^ ((7 / 12 : ℝ) + (5 / 6 : ℝ) * ε) ≤ (X : ℝ) ^ ((7 / 12 : ℝ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hX_real1 (by linarith)
    exact le_trans h_cnt_le (mul_le_mul_of_nonneg_left h_exp_mono hC_PA_nn)

/-! ## Section 4: Ingham Zero-Density + `Q = X^{1/2}` Farey Energy Derivation of `g(θ) = θ(5 - 4θ) / (2(2 - θ))` -/

/-- Ingham-Montgomery zero-density exponent `A(σ)(1 - σ) = 3(1 - σ) / (2 - σ)`. -/
noncomputable def umouInghamDensityExp (σ : ℝ) : ℝ :=
  3 * (1 - σ) / (2 - σ)

/-- Normalized `Q = X^{1/2}` Farey-Gallagher zero mean-square exponent `-2 + 2σ + 1/2 + 3(1 - σ)/(2 - σ)`. -/
noncomputable def umouFareyZeroMeanSquareExp (σ : ℝ) : ℝ :=
  -2 + 2 * σ + (1 / 2 : ℝ) + umouInghamDensityExp σ

/-- Pintz-Althöfer closed-form exceptional-set curve `g(θ) = θ(5 - 4θ) / (2(2 - θ))` over `ℝ`. -/
noncomputable def umouPintzAlthoferG (θ : ℝ) : ℝ :=
  θ * (5 - 4 * θ) / (2 * (2 - θ))

/-- Computable rational Pintz-Althöfer curve `g(θ) = θ(5 - 4θ) / (2(2 - θ))` over `ℚ`. -/
def umouPintzAlthoferGRat (θ : ℚ) : ℚ :=
  θ * (5 - 4 * θ) / (2 * (2 - θ))

/-- Unified Stage 4 exceptional-set exponent envelope `η_PA(θ) = min(7/12, g(θ))`. -/
noncomputable def umouPintzAlthoferEnvelope (θ : ℝ) : ℝ :=
  min (7 / 12 : ℝ) (umouPintzAlthoferG θ)

/-- Theorem 44A.4 (`umou_pintz_althofer_g_theta_closed_form_and_phase_transition`):
    (1) Exact analytic provenance identity: `umouFareyZeroMeanSquareExp θ = umouPintzAlthoferG θ` for all `θ ≠ 2`;
    (2) Polynomial difference factorization & calculus-free strict monotonicity of `g` on `(-∞, 3/4]`, proving
        `umouFareyZeroMeanSquareExp σ ≤ g(θ)` across `σ ∈ [1/2, θ]` (uniquely maximized at `σ = θ`);
    (3) Two-root phase-transition factorization `7/12 - g(θ) = (3θ - 2)(8θ - 7) / (12(2 - θ))` establishing
        `g(θ) < 7/12` on `[1/2, 2/3)`, `g(2/3) = 7/12`, and `g(θ) > 7/12` on `(2/3, 7/8)`;
    (4) Exact rational evaluations at `{1/2, 7/12, 3/5, 5/8, 2/3, 3/4, 7/8}` and global envelope bounds
        `1/2 ≤ umouPintzAlthoferEnvelope θ ≤ 7/12 < 3/5` for all `θ ∈ [1/2, 7/8]`. -/
theorem umou_pintz_althofer_g_theta_closed_form_and_phase_transition :
    (∀ θ : ℝ, θ ≠ 2 → umouFareyZeroMeanSquareExp θ = umouPintzAlthoferG θ) ∧
    (∀ σ θ : ℝ, σ ≠ 2 → θ ≠ 2 →
      umouPintzAlthoferG θ - umouPintzAlthoferG σ =
        ((θ - σ) * (4 * (2 - θ) * (2 - σ) - 6)) / (2 * (2 - θ) * (2 - σ))) ∧
    (∀ σ θ : ℝ, σ < θ → θ ≤ (3 / 4 : ℝ) → umouPintzAlthoferG σ < umouPintzAlthoferG θ) ∧
    (∀ θ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ θ → θ ≤ (3 / 4 : ℝ) →
      umouFareyZeroMeanSquareExp σ ≤ umouPintzAlthoferG θ) ∧
    (∀ θ : ℝ, θ ≠ 2 →
      (7 / 12 : ℝ) - umouPintzAlthoferG θ = ((3 * θ - 2) * (8 * θ - 7)) / (12 * (2 - θ))) ∧
    ((∀ θ : ℝ, (1 / 2 : ℝ) ≤ θ → θ < (2 / 3 : ℝ) →
        umouPintzAlthoferG θ < (7 / 12 : ℝ) ∧ umouPintzAlthoferEnvelope θ = umouPintzAlthoferG θ) ∧
     (umouPintzAlthoferG (2 / 3 : ℝ) = (7 / 12 : ℝ) ∧
      umouPintzAlthoferEnvelope (2 / 3 : ℝ) = (7 / 12 : ℝ)) ∧
     (∀ θ : ℝ, (2 / 3 : ℝ) < θ → θ < (7 / 8 : ℝ) →
        (7 / 12 : ℝ) < umouPintzAlthoferG θ ∧ umouPintzAlthoferEnvelope θ = (7 / 12 : ℝ))) ∧
    (umouPintzAlthoferG (1 / 2 : ℝ) = (1 / 2 : ℝ) ∧
     umouPintzAlthoferG (7 / 12 : ℝ) = (28 / 51 : ℝ) ∧
     umouPintzAlthoferG (3 / 5 : ℝ) = (39 / 70 : ℝ) ∧
     umouPintzAlthoferG (5 / 8 : ℝ) = (25 / 44 : ℝ) ∧
     umouPintzAlthoferG (2 / 3 : ℝ) = (7 / 12 : ℝ) ∧
     umouPintzAlthoferG (3 / 4 : ℝ) = (3 / 5 : ℝ) ∧
     umouPintzAlthoferG (7 / 8 : ℝ) = (7 / 12 : ℝ)) ∧
    (∀ θ : ℝ, (1 / 2 : ℝ) ≤ θ → θ ≤ (7 / 8 : ℝ) →
      (1 / 2 : ℝ) ≤ umouPintzAlthoferEnvelope θ ∧
      umouPintzAlthoferEnvelope θ ≤ (7 / 12 : ℝ) ∧
      (7 / 12 : ℝ) < (3 / 5 : ℝ)) := by
  have h_prov : ∀ θ : ℝ, θ ≠ 2 → umouFareyZeroMeanSquareExp θ = umouPintzAlthoferG θ := by
    intro θ hθ
    unfold umouFareyZeroMeanSquareExp umouInghamDensityExp umouPintzAlthoferG
    have h2 : 2 - θ ≠ 0 := by intro h0; apply hθ; linarith
    field_simp [h2]
    ring
  have h_diff :
      ∀ σ θ : ℝ, σ ≠ 2 → θ ≠ 2 →
        umouPintzAlthoferG θ - umouPintzAlthoferG σ =
          ((θ - σ) * (4 * (2 - θ) * (2 - σ) - 6)) / (2 * (2 - θ) * (2 - σ)) := by
    intro σ θ hσ hθ
    unfold umouPintzAlthoferG
    have h2σ : 2 - σ ≠ 0 := by intro h0; apply hσ; linarith
    have h2θ : 2 - θ ≠ 0 := by intro h0; apply hθ; linarith
    field_simp [h2σ, h2θ]
    ring
  have h_mono :
      ∀ σ θ : ℝ, σ < θ → θ ≤ (3 / 4 : ℝ) → umouPintzAlthoferG σ < umouPintzAlthoferG θ := by
    intro σ θ h_lt hθ_hi
    have hσ_ne2 : σ ≠ 2 := by linarith
    have hθ_ne2 : θ ≠ 2 := by linarith
    have h_id := h_diff σ θ hσ_ne2 hθ_ne2
    have h_d1 : (5 / 4 : ℝ) ≤ 2 - θ := by linarith
    have h_d2 : (5 / 4 : ℝ) < 2 - σ := by linarith
    have h_num_fac : 0 < 4 * (2 - θ) * (2 - σ) - 6 := by nlinarith
    have h_pos :
        0 < ((θ - σ) * (4 * (2 - θ) * (2 - σ) - 6)) / (2 * (2 - θ) * (2 - σ)) := by
      apply div_pos
      · exact mul_pos (by linarith) h_num_fac
      · nlinarith
    linarith
  have h_max_band :
      ∀ θ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ θ → θ ≤ (3 / 4 : ℝ) →
        umouFareyZeroMeanSquareExp σ ≤ umouPintzAlthoferG θ := by
    intro θ σ _hσ_lo hσ_le hθ_hi
    rw [h_prov σ (by linarith)]
    rcases lt_or_eq_of_le hσ_le with h_lt | rfl
    · exact le_of_lt (h_mono σ θ h_lt hθ_hi)
    · exact le_rfl
  have h_phase_id :
      ∀ θ : ℝ, θ ≠ 2 →
        (7 / 12 : ℝ) - umouPintzAlthoferG θ = ((3 * θ - 2) * (8 * θ - 7)) / (12 * (2 - θ)) := by
    intro θ hθ
    unfold umouPintzAlthoferG
    have h2θ : 2 - θ ≠ 0 := by intro h0; apply hθ; linarith
    field_simp [h2θ]
    ring
  refine ⟨h_prov, h_diff, h_mono, h_max_band, h_phase_id, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro θ h_lo h_hi
      have h_id := h_phase_id θ (by linarith)
      have h_pos : 0 < ((3 * θ - 2) * (8 * θ - 7)) / (12 * (2 - θ)) := by
        apply div_pos
        · nlinarith
        · linarith
      have h_lt : umouPintzAlthoferG θ < (7 / 12 : ℝ) := by linarith
      exact ⟨h_lt, min_eq_right (le_of_lt h_lt)⟩
    · unfold umouPintzAlthoferEnvelope umouPintzAlthoferG
      constructor <;> norm_num
    · intro θ h_lo h_hi
      have h_id := h_phase_id θ (by linarith)
      have h_neg : ((3 * θ - 2) * (8 * θ - 7)) / (12 * (2 - θ)) < 0 := by
        apply div_neg_of_neg_of_pos
        · nlinarith
        · linarith
      have h_gt : (7 / 12 : ℝ) < umouPintzAlthoferG θ := by linarith
      exact ⟨h_gt, min_eq_left (le_of_lt h_gt)⟩
  · unfold umouPintzAlthoferG
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro θ h_lo h_hi
    unfold umouPintzAlthoferEnvelope
    have h_g_ge_half : (1 / 2 : ℝ) ≤ umouPintzAlthoferG θ := by
      have h_half_id :
          umouPintzAlthoferG θ - (1 / 2 : ℝ) = ((2 * θ - 1) * (1 - θ)) / (2 - θ) := by
        unfold umouPintzAlthoferG
        have h2θ : 2 - θ ≠ 0 := by linarith
        field_simp [h2θ]
        ring
      have h_nn : 0 ≤ ((2 * θ - 1) * (1 - θ)) / (2 - θ) := by
        apply div_nonneg
        · nlinarith
        · linarith
      linarith
    exact ⟨le_min (by norm_num) h_g_ge_half, min_le_left _ _, by norm_num⟩

/-! ## Section 5: Stage 4A Unified Synthesis & GRH (`θ = 1/2`) Parseval Positive-Barrier Theorem -/

/-- Unified Stage 4A conditional minor-arc fourth-moment & major-arc lower-bound interface at parameter `θ ∈ [1/2, 7/8]`
    on the constructive discrete circle `ℤ / (2X + 1)ℤ` (`X ≥ 10000`). -/
def UmouPintzAlthoferUnifiedHypothesis (θ ε : ℝ) : Prop :=
  ∃ (m_arc : ℕ → Finset ℕ) (c_maj C_min4 : ℝ),
    0 < c_maj ∧
    0 ≤ C_min4 ∧
    (∀ X : ℕ, 10000 ≤ X → m_arc X ⊆ Finset.range (umouScaleCircleMod X)) ∧
    (∀ X : ℕ, 10000 ≤ X →
      ∀ n ∈ umouGoldbachExceptionalSet X,
        c_maj * ((X : ℝ) ^ ((1 : ℝ) - ε / 6)) ≤
          ‖umouScaleMajorCoeff umouPrimeLogWeight X (m_arc X) (2 * n)‖) ∧
    (∀ X : ℕ, 10000 ≤ X →
      ((1 : ℝ) / (umouScaleCircleMod X : ℝ)) *
        (m_arc X).sum (fun k => ‖umouScaleExpSum umouPrimeLogWeight X k‖ ^ 4) ≤
      C_min4 * ((X : ℝ) ^ ((2 : ℝ) + umouPintzAlthoferEnvelope θ + (2 / 3 : ℝ) * ε)))

/-- Theorem 44A.5 (`umou_44module_stage4a_exceptional_set_and_grh_barrier_synthesis`):
    Flagship 44-Module Stage 4A Synthesis combining:
    (1) Unconditional `umouGoldbachExceptionalCount X = 0` for all `X < 10000`;
    (2) Unconditional discrete Bessel + Chebyshev `L^2` fourth-moment bound on `ℤ / (2X + 1)ℤ`;
    (3) Unified `θ ∈ [1/2, 7/8]` conditional exceptional-set bound `E(X) ≤ C * X ^ (η_PA(θ) + ε)` for all `X ≥ 2`,
        yielding relative density decay `E(X) / X ≤ C * X ^ (η_PA(θ) + ε - 1)` with exponent `≤ -1/6 < 0` (`∀ 0 < ε ≤ 1/4`);
    (4) Formal GRH (`θ = 1/2`) Parseval barrier positivity `η_PA(1/2) = g(1/2) = 1/2 > 0`. -/
theorem umou_44module_stage4a_exceptional_set_and_grh_barrier_synthesis :
    (∀ X : ℕ, X < 10000 → umouGoldbachExceptionalCount X = 0) ∧
    (∀ (X : ℕ) (m_arc : Finset ℕ) (M_min : ℝ),
      1 ≤ X →
      m_arc ⊆ Finset.range (umouScaleCircleMod X) →
      0 ≤ M_min →
      (∀ k ∈ m_arc, ‖umouScaleExpSum umouPrimeLogWeight X k‖ ≤ M_min) →
      (Finset.Icc 2 (X / 2)).sum
          (fun n => ‖umouScaleMinorCoeff umouPrimeLogWeight X m_arc (2 * n)‖ ^ 2) ≤
        Real.log 4 * (X : ℝ) * Real.log (X : ℝ) * M_min ^ 2) ∧
    (umouPintzAlthoferEnvelope (1 / 2 : ℝ) = umouPintzAlthoferG (1 / 2 : ℝ) ∧
     umouPintzAlthoferG (1 / 2 : ℝ) = (1 / 2 : ℝ) ∧
     (0 : ℝ) < umouPintzAlthoferEnvelope (1 / 2 : ℝ)) ∧
    (∀ (θ ε : ℝ),
      (1 / 2 : ℝ) ≤ θ → θ ≤ (7 / 8 : ℝ) →
      0 < ε → ε ≤ (1 / 4 : ℝ) →
      UmouPintzAlthoferUnifiedHypothesis θ ε →
      umouPintzAlthoferEnvelope θ + ε - 1 ≤ -(1 / 6 : ℝ) ∧
      ∃ C_unif : ℝ, 0 ≤ C_unif ∧
        ∀ X : ℕ, 2 ≤ X →
          (umouGoldbachExceptionalCount X : ℝ) ≤
            C_unif * ((X : ℝ) ^ (umouPintzAlthoferEnvelope θ + ε)) ∧
          (umouGoldbachExceptionalCount X : ℝ) / (X : ℝ) ≤
            C_unif * ((X : ℝ) ^ (umouPintzAlthoferEnvelope θ + ε - 1))) := by
  refine ⟨fun X hX => (umou_goldbach_exceptional_count_eq_zero_below_10000.1 X hX).2,
    fun X m_arc M_min hX1 hm hM hsup =>
      (umou_discrete_bessel_fourth_moment_and_chebyshev_l2_closure.2 X m_arc M_min hX1 hm hM hsup).2.1,
    ?_, ?_⟩
  · unfold umouPintzAlthoferEnvelope umouPintzAlthoferG
    refine ⟨by norm_num, by norm_num, by norm_num⟩
  · intro θ ε hθ_lo hθ_hi hε_pos hε_hi H
    have h_env_hi : umouPintzAlthoferEnvelope θ ≤ (7 / 12 : ℝ) :=
      (umou_pintz_althofer_g_theta_closed_form_and_phase_transition.2.2.2.2.2.2.2 θ hθ_lo hθ_hi).2.1
    have h_decay_exp : umouPintzAlthoferEnvelope θ + ε - 1 ≤ -(1 / 6 : ℝ) := by linarith
    rcases H with ⟨m_arc, c_maj, C_min4, hc_pos, hC_nn, h_sub, h_maj, h_min4⟩
    set C_unif : ℝ := C_min4 / (c_maj ^ 2)
    have hC_unif_nn : 0 ≤ C_unif := by dsimp [C_unif]; positivity
    refine ⟨h_decay_exp, C_unif, hC_unif_nn, ?_⟩
    intro X hX2
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have h_count_bound :
        (umouGoldbachExceptionalCount X : ℝ) ≤
          C_unif * ((X : ℝ) ^ (umouPintzAlthoferEnvelope θ + ε)) := by
      by_cases h_low : X < 10000
      · rw [(umou_goldbach_exceptional_count_eq_zero_below_10000.1 X h_low).2]
        simp only [Nat.cast_zero]
        exact mul_nonneg hC_unif_nn (Real.rpow_nonneg (le_of_lt hX_pos) _)
      · have hX_ge : 10000 ≤ X := by omega
        -- Use Bessel inequality on `ℤ / (2X + 1)ℤ` (`M_min` dummy not needed for step 1 of 44A.1)
        have h_exc_sub : umouGoldbachExceptionalSet X ⊆ Finset.Icc 2 (X / 2) :=
          Finset.filter_subset _ _
        have h_markov :
            (umouGoldbachExceptionalCount X : ℝ) *
                (c_maj * ((X : ℝ) ^ ((1 : ℝ) - ε / 6))) ^ 2 ≤
              (Finset.Icc 2 (X / 2)).sum
                (fun n => ‖umouScaleMinorCoeff umouPrimeLogWeight X (m_arc X) (2 * n)‖ ^ 2) := by
          unfold umouGoldbachExceptionalCount
          calc
            ((umouGoldbachExceptionalSet X).card : ℝ) *
                (c_maj * ((X : ℝ) ^ ((1 : ℝ) - ε / 6))) ^ 2
              = (umouGoldbachExceptionalSet X).sum
                  (fun _n => (c_maj * ((X : ℝ) ^ ((1 : ℝ) - ε / 6))) ^ 2) := by simp
            _ ≤ (umouGoldbachExceptionalSet X).sum
                  (fun n => ‖umouScaleMinorCoeff umouPrimeLogWeight X (m_arc X) (2 * n)‖ ^ 2) := by
                apply Finset.sum_le_sum
                intro n hn
                rcases Finset.mem_filter.mp hn with ⟨hn_icc, hr2⟩
                have hn_2X := (umou_mem_icc_half_iff X n).mp hn_icc
                rw [(umou_prime_full_coeff_eq_zero_of_r2_eq_zero X n (m_arc X)
                  hn_2X.2 hr2 (h_sub X hX_ge)).2.2]
                have h_lo := h_maj X hX_ge n hn
                have h_nn : 0 ≤ c_maj * ((X : ℝ) ^ ((1 : ℝ) - ε / 6)) :=
                  mul_nonneg (le_of_lt hc_pos) (Real.rpow_nonneg (le_of_lt hX_pos) _)
                nlinarith
            _ ≤ (Finset.Icc 2 (X / 2)).sum
                  (fun n => ‖umouScaleMinorCoeff umouPrimeLogWeight X (m_arc X) (2 * n)‖ ^ 2) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg h_exc_sub
                intro n _hn _hnot
                positivity
        -- Step 1 of Theorem 44A.1 holds with `M_sup := (m_arc X).sup' ...` or `∑ ‖S_X k‖` as dummy upper bound
        set M_dummy : ℝ := (m_arc X).sum (fun k => ‖umouScaleExpSum umouPrimeLogWeight X k‖)
        have hM_dummy_nn : 0 ≤ M_dummy :=
          Finset.sum_nonneg (fun k _hk => norm_nonneg _)
        have hM_dummy_sup :
            ∀ k ∈ m_arc X, ‖umouScaleExpSum umouPrimeLogWeight X k‖ ≤ M_dummy := by
          intro k hk
          exact Finset.single_le_sum (fun j _hj => norm_nonneg _) hk
        have h_bessel_l4 :=
          (umou_discrete_bessel_fourth_moment_and_chebyshev_l2_closure.1
            umouPrimeLogWeight X (m_arc X) M_dummy (h_sub X hX_ge) hM_dummy_nn hM_dummy_sup).1
        have h_comb := le_trans (le_trans h_markov h_bessel_l4) (h_min4 X hX_ge)
        have h_lhs_sq :
            (c_maj * ((X : ℝ) ^ ((1 : ℝ) - ε / 6))) ^ 2 =
              c_maj ^ 2 * ((X : ℝ) ^ ((2 : ℝ) - ε / 3)) := by
          have h_sq_pow :
              ((X : ℝ) ^ ((1 : ℝ) - ε / 6)) ^ 2 = (X : ℝ) ^ ((2 : ℝ) - ε / 3) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) - ε / 6)) 2,
              ← Real.rpow_mul (le_of_lt hX_pos)]
            congr 1
            norm_num
            ring
          calc
            (c_maj * ((X : ℝ) ^ ((1 : ℝ) - ε / 6))) ^ 2
              = c_maj ^ 2 * (((X : ℝ) ^ ((1 : ℝ) - ε / 6)) ^ 2) := by ring
            _ = c_maj ^ 2 * ((X : ℝ) ^ ((2 : ℝ) - ε / 3)) := by rw [h_sq_pow]
        rw [h_lhs_sq] at h_comb
        have h_div_pos : 0 < c_maj ^ 2 * ((X : ℝ) ^ ((2 : ℝ) - ε / 3)) :=
          mul_pos (by positivity) (Real.rpow_pos_of_pos hX_pos _)
        have h1 :
            (umouGoldbachExceptionalCount X : ℝ) ≤
              (C_min4 * ((X : ℝ) ^ ((2 : ℝ) + umouPintzAlthoferEnvelope θ + (2 / 3 : ℝ) * ε))) /
                (c_maj ^ 2 * ((X : ℝ) ^ ((2 : ℝ) - ε / 3))) :=
          (le_div_iff₀ h_div_pos).mpr h_comb
        have h_eq :
            (C_min4 * ((X : ℝ) ^ ((2 : ℝ) + umouPintzAlthoferEnvelope θ + (2 / 3 : ℝ) * ε))) /
                (c_maj ^ 2 * ((X : ℝ) ^ ((2 : ℝ) - ε / 3))) =
              C_unif * ((X : ℝ) ^ (umouPintzAlthoferEnvelope θ + ε)) := by
          dsimp [C_unif]
          have h_rpow_div :
              ((X : ℝ) ^ ((2 : ℝ) + umouPintzAlthoferEnvelope θ + (2 / 3 : ℝ) * ε)) /
                  ((X : ℝ) ^ ((2 : ℝ) - ε / 3)) =
                (X : ℝ) ^ (umouPintzAlthoferEnvelope θ + ε) := by
            rw [← Real.rpow_sub hX_pos]
            congr 1
            ring
          calc
            (C_min4 * ((X : ℝ) ^ ((2 : ℝ) + umouPintzAlthoferEnvelope θ + (2 / 3 : ℝ) * ε))) /
                (c_maj ^ 2 * ((X : ℝ) ^ ((2 : ℝ) - ε / 3)))
              = (C_min4 / (c_maj ^ 2)) *
                  (((X : ℝ) ^ ((2 : ℝ) + umouPintzAlthoferEnvelope θ + (2 / 3 : ℝ) * ε)) /
                    ((X : ℝ) ^ ((2 : ℝ) - ε / 3))) := by
                field_simp [ne_of_gt hc_pos,
                  ne_of_gt (Real.rpow_pos_of_pos hX_pos ((2 : ℝ) - ε / 3))]
            _ = (C_min4 / (c_maj ^ 2)) * ((X : ℝ) ^ (umouPintzAlthoferEnvelope θ + ε)) := by
                rw [h_rpow_div]
        rwa [h_eq] at h1
    refine ⟨h_count_bound, ?_⟩
    have h_div_X := div_le_div_of_nonneg_right h_count_bound (le_of_lt hX_pos)
    have h_rhs_div :
        (C_unif * ((X : ℝ) ^ (umouPintzAlthoferEnvelope θ + ε))) / (X : ℝ) =
          C_unif * ((X : ℝ) ^ (umouPintzAlthoferEnvelope θ + ε - 1)) := by
      have h_x1 : (X : ℝ) = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one (X : ℝ)).symm
      calc
        (C_unif * ((X : ℝ) ^ (umouPintzAlthoferEnvelope θ + ε))) / (X : ℝ)
          = C_unif * (((X : ℝ) ^ (umouPintzAlthoferEnvelope θ + ε)) / ((X : ℝ) ^ (1 : ℝ))) := by
            nth_rw 2 [h_x1]
            ring
        _ = C_unif * ((X : ℝ) ^ (umouPintzAlthoferEnvelope θ + ε - 1)) := by
            rw [← Real.rpow_sub hX_pos]
    rwa [h_rhs_div] at h_div_X

end Goldbach.UmouStage4DiscreteBesselFourthMomentExceptionalSet
