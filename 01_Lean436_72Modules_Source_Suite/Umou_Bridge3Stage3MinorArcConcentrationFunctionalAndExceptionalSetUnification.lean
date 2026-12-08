module

public import Umou_Bridge3Stage2DirichletRationalApproximationAndTypeISmoothing

@[expose] public section

namespace Goldbach.UmouBridge3Stage3MinorArcConcentrationFunctionalAndExceptionalSetUnification

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouConditionalGoldbachSynthesis
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouLockAType2ReciprocityAudit
open Goldbach.UmouLockAQuarticReciprocityClosure
open Goldbach.UmouFlatShellKuznetsovSpectralDecomposition
open Goldbach.UmouExecutableFiniteCertificate
open Goldbach.UmouFareyDispersionAndDualBridgeDecomposition
open Goldbach.UmouPhase2CompleteClosureSynthesis
open Goldbach.UmouStage3DiscreteCircleAndPrimePowerDischarge
open Goldbach.UmouStage3LockASpectralAndIrreducibleCore
open Goldbach.UmouStage3MajorArcRamanujanSingularSeries
open Goldbach.UmouStage3ChebyshevBinomialZeroTailClosure
open Goldbach.UmouBridge1StagedAssaultBlueprint
open Goldbach.UmouBridge1Stage1SatakeLargeShiftStripping
open Goldbach.UmouBridge1Stage2VanDerCorputDispersionSmoothing
open Goldbach.UmouBridge1Stage3MotohashiKuznetsovMicroshellReciprocity
open Goldbach.UmouBridge1Stage4PascadiVariableModulusBuchstabSieve
open Goldbach.UmouBridge1Stage5ReducedResidueKloostermanMasterSynthesis
open Goldbach.UmouBridge1SemanticBindingAndAuditRemediation
open Goldbach.UmouStage4DiscreteBesselFourthMomentExceptionalSet
open Goldbach.UmouStage4SmoothRamanujanSiegelEquivalence
open Goldbach.UmouBridge2Stage1PageDeuringHeilbronnSiegelChannel
open Goldbach.UmouBridge2Stage2SingularSeriesTailConvergence
open Goldbach.UmouBridge2Stage3ExplicitArchimedeanAndSWReduction
open Goldbach.UmouBridge2Stage4BarbanDavenportHalberstamCoupling
open Goldbach.UmouBridge2Stage5FareyLargeSieveGallagherAndBridge2MasterTheorem
open Goldbach.UmouBridge3Stage1UnsignedParsevalBarrierAndSignedDualKernel
open Goldbach.UmouBridge3Stage2DirichletRationalApproximationAndTypeISmoothing

/-!
# Module 46: Bridge III Stage 3 — Fixed Dyadic Master Circle `Q_N = 8N + 1`, Zero-`0/0` Minor-Arc Energy Concentration Functional `R_conc(N, n)`, Unconditional `7 / 12` Exceptional-Set & Rényi Collision Interpolation, and Pointwise Crossover Unification (`Umou_Bridge3Stage3MinorArcConcentrationFunctionalAndExceptionalSetUnification.lean`)
-/

/-! ## Section 1: Fixed Dyadic Master Circle `Q_N = 8N + 1`, Non-Aliased Gauge Invariance & Discrete Bessel Fourth Moment -/

/-- Fixed dyadic master circle modulus `Q_N = 8 * N + 1` eliminating wrap-around aliasing for all
    `k₁, k₂ ≤ 2N` and all targets `2n ≤ 8N` (in particular all `1 ≤ n ≤ N`). -/
def umouDyadicCircleMod (N : ℕ) : ℕ := 8 * N + 1

theorem umou_dyadic_circle_mod_pos (N : ℕ) : 0 < umouDyadicCircleMod N := by
  unfold umouDyadicCircleMod
  omega

/-- Dyadic master-circle exponential sum `S_N(w; r) = ∑_{k=0}^{2N} w(k) e_{8N+1}(r k)` on `ℤ / (8N + 1)ℤ`. -/
noncomputable def umouDyadicCircleGenSum (N : ℕ) (w : ℕ → ℝ) (r : ℕ) : ℂ :=
  (Finset.range (2 * N + 1)).sum (fun k =>
    ((w k : ℝ) : ℂ) * umouCircleChar (8 * N + 1) ((r : ℤ) * (k : ℤ)))

/-- Real dyadic Fourier integrand `Re(S_N(w; r)² e_{8N+1}(-2nr)) / (8N + 1)` at target `2n`. -/
noncomputable def umouDyadicCircleIntegrand (N n : ℕ) (w : ℕ → ℝ) (r : ℕ) : ℝ :=
  ((umouDyadicCircleGenSum N w r ^ 2 *
    umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ)))).re) / (8 * N + 1 : ℝ)

/-- Dyadic major-arc contribution summed over `M_maj_N ⊆ Finset.range (8 * N + 1)`. -/
noncomputable def umouDyadicMajorArc (N : ℕ) (M_maj_N : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  M_maj_N.sum (umouDyadicCircleIntegrand N n w)

/-- Dyadic minor-arc contribution summed over `(Finset.range (8 * N + 1)) \ M_maj_N`. -/
noncomputable def umouDyadicMinorArc (N : ℕ) (M_maj_N : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((Finset.range (8 * N + 1)) \ M_maj_N).sum (umouDyadicCircleIntegrand N n w)

/-- Complex dyadic minor-arc Fourier coefficient `(1 / (8N + 1)) ∑_{r ∈ M_min} S_N(w; r)² e_{8N+1}(-2nr)`. -/
noncomputable def umouDyadicMinorArcComplex (N : ℕ) (M_maj_N : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℂ :=
  (((8 * N + 1 : ℕ) : ℂ))⁻¹ *
    ((Finset.range (8 * N + 1)) \ M_maj_N).sum (fun r =>
      umouDyadicCircleGenSum N w r ^ 2 *
        umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ))))

/-- Dyadic minor-arc fourth-moment functional `V_min(N) = (1 / (8N + 1)) ∑_{r ∈ M_min} ‖S_N(w; r)‖⁴`. -/
noncomputable def umouDyadicMinorFourthMoment (N : ℕ) (M_maj_N : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  (((Finset.range (8 * N + 1)) \ M_maj_N).sum (fun r =>
    ‖umouDyadicCircleGenSum N w r‖ ^ 4)) / (8 * N + 1 : ℝ)

/-- Exact real-part relation `umouDyadicMinorArc = (umouDyadicMinorArcComplex).re`. -/
theorem umou_dyadic_minor_arc_eq_re_complex
    (N : ℕ) (M_maj_N : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :
    umouDyadicMinorArc N M_maj_N w n = (umouDyadicMinorArcComplex N M_maj_N w n).re := by
  unfold umouDyadicMinorArc umouDyadicMinorArcComplex umouDyadicCircleIntegrand
  have hQ_cast : (((8 * N + 1 : ℕ) : ℂ)) = ((8 * N + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hQ_cast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _hr
  ring

/-- Parseval `L²` conservation on the dyadic master circle `Q_N = 8 * N + 1`:
    `(1 / (8N + 1)) ∑_{r < 8N + 1} ‖S_N(w; r)‖² = ∑_{k=0}^{2N} w(k)²`. -/
theorem umou_dyadic_circle_parseval (N : ℕ) (w : ℕ → ℝ) :
    ((1 : ℝ) / (8 * N + 1 : ℝ)) *
      (Finset.range (8 * N + 1)).sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 2) =
    (Finset.range (2 * N + 1)).sum (fun k => (w k) ^ 2) := by
  set Q : ℕ := 8 * N + 1
  have hQ_pos : 0 < Q := by dsimp [Q]; omega
  have hQ_r_pos : (0 : ℝ) < (8 * N + 1 : ℝ) := by positivity
  simp_rw [Complex.sq_norm]
  have h_complex :
      (Finset.range Q).sum (fun r => ((Complex.normSq (umouDyadicCircleGenSum N w r) : ℝ) : ℂ)) =
        (Q : ℂ) * (((Finset.range (2 * N + 1)).sum (fun k => (w k) ^ 2) : ℝ) : ℂ) := by
    have h_expand :
        ∀ r : ℕ,
          ((Complex.normSq (umouDyadicCircleGenSum N w r) : ℝ) : ℂ) =
          (Finset.range (2 * N + 1)).sum (fun k1 =>
            (Finset.range (2 * N + 1)).sum (fun k2 =>
              (w k1 : ℂ) * (w k2 : ℂ) *
                umouCircleChar Q ((r : ℤ) * ((k2 : ℤ) - (k1 : ℤ))))) := by
      intro r
      rw [Complex.normSq_eq_conj_mul_self]
      unfold umouDyadicCircleGenSum
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k1 _hk1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k2 _hk2
      rw [map_mul, Complex.conj_ofReal, umouCircleChar_conj]
      have h_ch :
          umouCircleChar Q (-((r : ℤ) * (k1 : ℤ))) *
            umouCircleChar Q ((r : ℤ) * (k2 : ℤ)) =
          umouCircleChar Q ((r : ℤ) * ((k2 : ℤ) - (k1 : ℤ))) := by
        rw [← umouCircleChar_add]; congr 1; ring
      dsimp [Q] at h_ch ⊢
      calc
        ((w k1 : ℂ) * umouCircleChar (8 * N + 1) (-((r : ℤ) * (k1 : ℤ)))) *
          ((w k2 : ℂ) * umouCircleChar (8 * N + 1) ((r : ℤ) * (k2 : ℤ)))
          = (w k1 : ℂ) * (w k2 : ℂ) *
            (umouCircleChar (8 * N + 1) (-((r : ℤ) * (k1 : ℤ))) *
              umouCircleChar (8 * N + 1) ((r : ℤ) * (k2 : ℤ))) := by ring
        _ = (w k1 : ℂ) * (w k2 : ℂ) *
            umouCircleChar (8 * N + 1) ((r : ℤ) * ((k2 : ℤ) - (k1 : ℤ))) := by rw [h_ch]
    trans (Finset.range Q).sum (fun r =>
      (Finset.range (2 * N + 1)).sum (fun k1 =>
        (Finset.range (2 * N + 1)).sum (fun k2 =>
          (w k1 : ℂ) * (w k2 : ℂ) *
            umouCircleChar Q ((r : ℤ) * ((k2 : ℤ) - (k1 : ℤ))))))
    · apply Finset.sum_congr rfl; intro r _hr; exact h_expand r
    rw [Finset.sum_comm]
    trans (Finset.range (2 * N + 1)).sum (fun k1 => (Q : ℂ) * (((w k1) ^ 2 : ℝ) : ℂ))
    · apply Finset.sum_congr rfl
      intro k1 hk1
      have hk1_lt : k1 < 2 * N + 1 := Finset.mem_range.mp hk1
      rw [Finset.sum_comm]
      trans (Finset.range (2 * N + 1)).sum (fun k2 =>
        if k2 = k1 then (w k1 : ℂ) * (w k2 : ℂ) * (Q : ℂ) else 0)
      · apply Finset.sum_congr rfl
        intro k2 hk2
        have hk2_lt : k2 < 2 * N + 1 := Finset.mem_range.mp hk2
        rw [← Finset.mul_sum]
        have h_abs : |(k2 : ℤ) - (k1 : ℤ)| < (Q : ℤ) := by
          dsimp [Q]; rw [abs_lt]; omega
        rw [umou_circle_char_orthogonality Q ((k2 : ℤ) - (k1 : ℤ)) hQ_pos h_abs]
        split_ifs with h_z h_eq
        · rfl
        · exfalso; omega
        · exfalso; omega
        · simp
      · rw [Finset.sum_ite_eq' (Finset.range (2 * N + 1)) k1]
        simp only [hk1, ↓reduceIte, Complex.ofReal_pow]
        ring
    · rw [← Finset.mul_sum]; push_cast; ring
  have h_real :
      (Finset.range Q).sum (fun r => Complex.normSq (umouDyadicCircleGenSum N w r)) =
        (8 * N + 1 : ℝ) * (Finset.range (2 * N + 1)).sum (fun k => (w k) ^ 2) := by
    have h_cast :
        (((Finset.range Q).sum (fun r => Complex.normSq (umouDyadicCircleGenSum N w r)) : ℝ) : ℂ) =
        (((8 * N + 1 : ℝ) * (Finset.range (2 * N + 1)).sum (fun k => (w k) ^ 2) : ℝ) : ℂ) := by
      dsimp [Q] at h_complex ⊢
      simpa using h_complex
    exact Complex.ofReal_injective h_cast
  dsimp [Q] at h_real
  rw [h_real]
  field_simp [ne_of_gt hQ_r_pos]

/-- Theorem B3S3.1 (`umou_bridge3_stage3_dyadic_gauge_invariance_and_bessel_fourth_moment`) -/
theorem umou_bridge3_stage3_dyadic_gauge_invariance_and_bessel_fourth_moment :
    (∀ (N n : ℕ) (w : ℕ → ℝ) (M_maj_N : Finset ℕ),
      M_maj_N ⊆ Finset.range (8 * N + 1) →
      n ≤ N →
      umouDyadicMajorArc N M_maj_N w n + umouDyadicMinorArc N M_maj_N w n =
        (Finset.range (2 * n + 1)).sum (fun k => w k * w (2 * n - k))) ∧
    (∀ (N n : ℕ) (M_maj_N : Finset ℕ) (M_maj : ℕ → Finset ℕ),
      M_maj_N ⊆ Finset.range (8 * N + 1) →
      M_maj n ⊆ Finset.range (4 * n + 1) →
      n ≤ N →
      umouDyadicMajorArc N M_maj_N (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n +
        umouDyadicMinorArc N M_maj_N (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n =
          umouFullChebyshevPairSum n ∧
      umouDyadicMajorArc N M_maj_N (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n +
        umouDyadicMinorArc N M_maj_N (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n =
          umouConcreteMajorArc M_maj n + umouConcreteMinorArc M_maj n) ∧
    (∀ (N : ℕ) (w : ℕ → ℝ) (M_maj_N S_targets : Finset ℕ),
      M_maj_N ⊆ Finset.range (8 * N + 1) →
      S_targets ⊆ Finset.range (4 * N + 1) →
      S_targets.sum (fun n => (umouDyadicMinorArc N M_maj_N w n) ^ 2) ≤
        umouDyadicMinorFourthMoment N M_maj_N w) ∧
    (∀ (N : ℕ) (w : ℕ → ℝ) (M_maj_N : Finset ℕ) (B_sup : ℝ),
      M_maj_N ⊆ Finset.range (8 * N + 1) →
      0 ≤ B_sup →
      (∀ r ∈ (Finset.range (8 * N + 1)) \ M_maj_N, ‖umouDyadicCircleGenSum N w r‖ ≤ B_sup) →
      umouDyadicMinorFourthMoment N M_maj_N w ≤
        (B_sup ^ 2) * (Finset.range (2 * N + 1)).sum (fun k => (w k) ^ 2)) := by
  have h_conv :
      ∀ (N n : ℕ) (w : ℕ → ℝ) (M_maj_N : Finset ℕ),
        M_maj_N ⊆ Finset.range (8 * N + 1) →
        n ≤ N →
        umouDyadicMajorArc N M_maj_N w n + umouDyadicMinorArc N M_maj_N w n =
          (Finset.range (2 * n + 1)).sum (fun k => w k * w (2 * n - k)) := by
    intro N n w M_maj_N h_sub hn_le
    have h_part :
        umouDyadicMajorArc N M_maj_N w n + umouDyadicMinorArc N M_maj_N w n =
          (Finset.range (8 * N + 1)).sum (umouDyadicCircleIntegrand N n w) := by
      unfold umouDyadicMajorArc umouDyadicMinorArc
      have hs := Finset.sum_sdiff h_sub (f := umouDyadicCircleIntegrand N n w)
      linarith
    rw [h_part]
    set Q : ℕ := 8 * N + 1
    have hQ_pos : 0 < Q := by dsimp [Q]; omega
    have hQ_ne_r : (8 * N + 1 : ℝ) ≠ 0 := by positivity
    have h_complex_conv :
        (Finset.range Q).sum (fun r =>
          umouDyadicCircleGenSum N w r ^ 2 *
            umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ)))) =
        ((8 * N + 1 : ℝ) : ℂ) *
          (((Finset.range (2 * n + 1)).sum (fun k => w k * w (2 * n - k)) : ℝ) : ℂ) := by
      have h_exp :
          ∀ r : ℕ,
            umouDyadicCircleGenSum N w r ^ 2 *
              umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ))) =
            (Finset.range (2 * N + 1)).sum (fun k1 =>
              (Finset.range (2 * N + 1)).sum (fun k2 =>
                (w k1 : ℂ) * (w k2 : ℂ) *
                  umouCircleChar Q ((r : ℤ) * ((k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ))))) := by
        intro r
        unfold umouDyadicCircleGenSum
        rw [sq, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k1 _hk1
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k2 _hk2
        have h_ch :
            umouCircleChar (8 * N + 1) ((r : ℤ) * (k1 : ℤ)) *
              umouCircleChar (8 * N + 1) ((r : ℤ) * (k2 : ℤ)) *
              umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ))) =
            umouCircleChar Q ((r : ℤ) * ((k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ))) := by
          dsimp [Q]; rw [← umouCircleChar_add, ← umouCircleChar_add]; congr 1; ring
        calc
          (((w k1 : ℝ) : ℂ) * umouCircleChar (8 * N + 1) ((r : ℤ) * (k1 : ℤ))) *
            (((w k2 : ℝ) : ℂ) * umouCircleChar (8 * N + 1) ((r : ℤ) * (k2 : ℤ))) *
            umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ)))
            = (w k1 : ℂ) * (w k2 : ℂ) *
              (umouCircleChar (8 * N + 1) ((r : ℤ) * (k1 : ℤ)) *
                umouCircleChar (8 * N + 1) ((r : ℤ) * (k2 : ℤ)) *
                umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ)))) := by ring
          _ = (w k1 : ℂ) * (w k2 : ℂ) *
              umouCircleChar Q ((r : ℤ) * ((k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ))) := by rw [h_ch]
      trans (Finset.range Q).sum (fun r =>
        (Finset.range (2 * N + 1)).sum (fun k1 =>
          (Finset.range (2 * N + 1)).sum (fun k2 =>
            (w k1 : ℂ) * (w k2 : ℂ) *
              umouCircleChar Q ((r : ℤ) * ((k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ))))))
      · apply Finset.sum_congr rfl; intro r _hr; exact h_exp r
      rw [Finset.sum_comm]
      have h_outer :
          ∀ k1 ∈ Finset.range (2 * N + 1),
            (Finset.range Q).sum (fun r =>
              (Finset.range (2 * N + 1)).sum (fun k2 =>
                (w k1 : ℂ) * (w k2 : ℂ) *
                  umouCircleChar Q ((r : ℤ) * ((k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ))))) =
            if k1 ≤ 2 * n then (Q : ℂ) * ((w k1 * w (2 * n - k1) : ℝ) : ℂ) else 0 := by
        intro k1 hk1
        have hk1_lt : k1 < 2 * N + 1 := Finset.mem_range.mp hk1
        rw [Finset.sum_comm]
        by_cases hk1_le : k1 ≤ 2 * n
        · simp only [hk1_le, ↓reduceIte]
          trans (Finset.range (2 * N + 1)).sum (fun k2 =>
            if k2 = 2 * n - k1 then (w k1 : ℂ) * (w k2 : ℂ) * (Q : ℂ) else 0)
          · apply Finset.sum_congr rfl
            intro k2 hk2
            have hk2_lt : k2 < 2 * N + 1 := Finset.mem_range.mp hk2
            rw [← Finset.mul_sum]
            have h_abs : |(k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ)| < (Q : ℤ) := by
              dsimp [Q]; rw [abs_lt]; omega
            rw [umou_circle_char_orthogonality Q ((k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ)) hQ_pos h_abs]
            split_ifs with h_z h_eq
            · rfl
            · exfalso; omega
            · exfalso; omega
            · simp
          · have h_in : 2 * n - k1 ∈ Finset.range (2 * N + 1) := by
              rw [Finset.mem_range]; omega
            rw [Finset.sum_ite_eq' (Finset.range (2 * N + 1)) (2 * n - k1)]
            simp only [h_in, ↓reduceIte, Complex.ofReal_mul]
            ring
        · simp only [hk1_le, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro k2 hk2
          have hk2_lt : k2 < 2 * N + 1 := Finset.mem_range.mp hk2
          rw [← Finset.mul_sum]
          have h_abs : |(k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ)| < (Q : ℤ) := by
            dsimp [Q]; rw [abs_lt]; omega
          rw [umou_circle_char_orthogonality Q ((k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ)) hQ_pos h_abs]
          have h_nz : (k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ) ≠ 0 := by omega
          simp [h_nz]
      rw [Finset.sum_congr rfl h_outer, ← Finset.sum_filter]
      have h_filt :
          (Finset.range (2 * N + 1)).filter (fun k1 => k1 ≤ 2 * n) =
            Finset.range (2 * n + 1) := by
        ext k1; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [h_filt, ← Finset.mul_sum]
      dsimp [Q]
      push_cast
      ring
    unfold umouDyadicCircleIntegrand
    have h_pull :
        (Finset.range (8 * N + 1)).sum (fun r =>
          (umouDyadicCircleGenSum N w r ^ 2 *
            umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ)))).re / (8 * N + 1 : ℝ)) =
        (((Finset.range Q).sum (fun r =>
          umouDyadicCircleGenSum N w r ^ 2 *
            umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ))))).re) / (8 * N + 1 : ℝ) := by
      dsimp [Q]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Complex.re_sum]
    rw [h_pull, h_complex_conv, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_div_cancel_left₀ _ hQ_ne_r
  have h_bessel :
      ∀ (N : ℕ) (w : ℕ → ℝ) (M_maj_N S_targets : Finset ℕ),
        M_maj_N ⊆ Finset.range (8 * N + 1) →
        S_targets ⊆ Finset.range (4 * N + 1) →
        S_targets.sum (fun n => (umouDyadicMinorArc N M_maj_N w n) ^ 2) ≤
          umouDyadicMinorFourthMoment N M_maj_N w := by
    intro N w M_maj_N S_targets _h_maj_sub hS_sub
    set Q : ℕ := 8 * N + 1
    have hQ_pos : 0 < Q := by dsimp [Q]; omega
    set M_min : Finset ℕ := (Finset.range Q) \ M_maj_N
    let F : ℕ → ℂ := fun r => if r ∈ M_min then (umouDyadicCircleGenSum N w r) ^ 2 else 0
    have h_min_sub : M_min ⊆ Finset.range Q := Finset.sdiff_subset
    have h_ft_eq :
        ∀ t : ℕ,
          ((Q : ℂ))⁻¹ *
            (Finset.range Q).sum (fun r => F r * umouCircleChar Q (-((r : ℤ) * (t : ℤ)))) =
          ((Q : ℂ))⁻¹ *
            M_min.sum (fun r =>
              (umouDyadicCircleGenSum N w r) ^ 2 *
                umouCircleChar Q (-((r : ℤ) * (t : ℤ)))) := by
      intro t
      congr 1
      have h_filt : (Finset.range Q).filter (fun r => r ∈ M_min) = M_min := by
        ext r; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun hr => ⟨h_min_sub hr, hr⟩⟩
      conv_rhs => rw [← h_filt]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _hr
      dsimp [F]
      split_ifs <;> simp
    have h_plan := umou_discrete_circle_plancherel Q hQ_pos F
    have h_F_l2 :
        ((1 : ℝ) / (Q : ℝ)) * (Finset.range Q).sum (fun r => ‖F r‖ ^ 2) =
          umouDyadicMinorFourthMoment N M_maj_N w := by
      unfold umouDyadicMinorFourthMoment
      have h_filt : (Finset.range Q).filter (fun r => r ∈ M_min) = M_min := by
        ext r; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun hr => ⟨h_min_sub hr, hr⟩⟩
      have h_sum_eq :
          (Finset.range Q).sum (fun r => ‖F r‖ ^ 2) =
            M_min.sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 4) := by
        conv_rhs => rw [← h_filt]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro r _hr
        dsimp [F]
        split_ifs with hrm
        · rw [norm_pow]; ring
        · simp
      rw [h_sum_eq]
      dsimp [Q, M_min]
      push_cast
      ring
    have h_re_le_norm :
        ∀ n : ℕ,
          (umouDyadicMinorArc N M_maj_N w n) ^ 2 ≤
            ‖umouDyadicMinorArcComplex N M_maj_N w n‖ ^ 2 := by
      intro n
      rw [umou_dyadic_minor_arc_eq_re_complex]
      have h1 := Complex.abs_re_le_norm (umouDyadicMinorArcComplex N M_maj_N w n)
      have h2 := mul_le_mul h1 h1 (abs_nonneg _) (norm_nonneg _)
      rwa [← sq, ← sq, sq_abs] at h2
    have h_even_inj : Set.InjOn (fun n : ℕ => 2 * n) ↑S_targets := by
      intro n1 _ n2 _ heq; dsimp at heq; omega
    have h_even_sub : S_targets.image (fun n => 2 * n) ⊆ Finset.range Q := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨n, hn, rfl⟩
      have hn_lt : n < 4 * N + 1 := Finset.mem_range.mp (hS_sub hn)
      rw [Finset.mem_range]; dsimp [Q]; omega
    let g : ℕ → ℝ := fun t =>
      ‖((Q : ℂ))⁻¹ *
        (Finset.range Q).sum (fun r => F r * umouCircleChar Q (-((r : ℤ) * (t : ℤ))))‖ ^ 2
    have h_norm_eq_g :
        ∀ n : ℕ, ‖umouDyadicMinorArcComplex N M_maj_N w n‖ ^ 2 = g (2 * n) := by
      intro n
      have hft := h_ft_eq (2 * n)
      push_cast at hft
      unfold umouDyadicMinorArcComplex
      dsimp [g, Q, M_min] at hft ⊢
      rw [hft]
    calc
      S_targets.sum (fun n => (umouDyadicMinorArc N M_maj_N w n) ^ 2)
        ≤ S_targets.sum (fun n => ‖umouDyadicMinorArcComplex N M_maj_N w n‖ ^ 2) :=
          Finset.sum_le_sum (fun n _ => h_re_le_norm n)
      _ = S_targets.sum (fun n => g (2 * n)) :=
          Finset.sum_congr rfl (fun n _ => h_norm_eq_g n)
      _ = (S_targets.image (fun n => 2 * n)).sum g :=
          (Finset.sum_image (f := g) h_even_inj).symm
      _ ≤ (Finset.range Q).sum g :=
          Finset.sum_le_sum_of_subset_of_nonneg h_even_sub (fun t _ _ => by positivity)
      _ = umouDyadicMinorFourthMoment N M_maj_N w := by
          dsimp [g]
          rw [h_plan, h_F_l2]
  refine ⟨h_conv, ?_, h_bessel, ?_⟩
  · intro N n M_maj_N M_maj h_sub_N h_sub_n hn_le
    have hc1 := h_conv N n (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) M_maj_N h_sub_N hn_le
    have h_pair :
        (Finset.range (2 * n + 1)).sum
            (fun k => (ArithmeticFunction.vonMangoldt k : ℝ) *
              (ArithmeticFunction.vonMangoldt (2 * n - k) : ℝ)) =
          umouFullChebyshevPairSum n := rfl
    rw [h_pair] at hc1
    have hc2 := (umou_concrete_circle_arc_split_unconditional M_maj n h_sub_n).2
    exact ⟨hc1, hc1.trans hc2⟩
  · intro N w M_maj_N B_sup _h_sub hB_nn h_sup
    unfold umouDyadicMinorFourthMoment
    set M_min : Finset ℕ := (Finset.range (8 * N + 1)) \ M_maj_N
    have h_l4_l2 :
        M_min.sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 4) ≤
          (B_sup ^ 2) * (Finset.range (8 * N + 1)).sum
            (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 2) := by
      calc
        M_min.sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 4)
          ≤ M_min.sum (fun r => (B_sup ^ 2) * ‖umouDyadicCircleGenSum N w r‖ ^ 2) := by
            apply Finset.sum_le_sum
            intro r hr
            have h1 := h_sup r hr
            have h_sq : ‖umouDyadicCircleGenSum N w r‖ ^ 2 ≤ B_sup ^ 2 := by
              have hm := mul_le_mul h1 h1 (norm_nonneg _) hB_nn
              simpa [sq] using hm
            have hp4 : ‖umouDyadicCircleGenSum N w r‖ ^ 4 =
                (‖umouDyadicCircleGenSum N w r‖ ^ 2) * (‖umouDyadicCircleGenSum N w r‖ ^ 2) := by ring
            rw [hp4]
            exact mul_le_mul_of_nonneg_right h_sq (by positivity)
        _ = (B_sup ^ 2) * M_min.sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ (B_sup ^ 2) * (Finset.range (8 * N + 1)).sum
              (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)
    have hQ_pos_r : (0 : ℝ) < (8 * N + 1 : ℝ) := by positivity
    have h_div := div_le_div_of_nonneg_right h_l4_l2 (le_of_lt hQ_pos_r)
    calc
      M_min.sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 4) / (8 * N + 1 : ℝ)
        ≤ ((B_sup ^ 2) * (Finset.range (8 * N + 1)).sum
            (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 2)) / (8 * N + 1 : ℝ) := h_div
      _ = (B_sup ^ 2) *
            (((1 : ℝ) / (8 * N + 1 : ℝ)) *
              (Finset.range (8 * N + 1)).sum (fun r => ‖umouDyadicCircleGenSum N w r‖ ^ 2)) := by
          ring
      _ = (B_sup ^ 2) * (Finset.range (2 * N + 1)).sum (fun k => (w k) ^ 2) := by
          rw [umou_dyadic_circle_parseval N w]

/-! ## Section 2: Zero-`0/0` Minor-Arc Energy Concentration Functional `R_conc(N, n)`, Simplex Law & Herfindahl Collision Floor -/

/-- Zero-`0/0` minor-arc energy concentration functional `R_conc(N, n)`. -/
noncomputable def umouMinorArcConcentrationRatio
    (N : ℕ) (M_maj_N : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  let V := umouDyadicMinorFourthMoment N M_maj_N w
  if V = 0 then 0 else ((umouDyadicMinorArc N M_maj_N w n) ^ 2) / V

/-- Theorem B3S3.2 (`umou_bridge3_stage3_concentration_functional_simplex_and_herfindahl_floor`) -/
theorem umou_bridge3_stage3_concentration_functional_simplex_and_herfindahl_floor
    (N : ℕ) (w : ℕ → ℝ) (M_maj_N : Finset ℕ)
    (h_sub : M_maj_N ⊆ Finset.range (8 * N + 1)) :
    0 ≤ umouDyadicMinorFourthMoment N M_maj_N w ∧
    (∀ n : ℕ, n ≤ 4 * N →
      (umouDyadicMinorArc N M_maj_N w n) ^ 2 =
        umouMinorArcConcentrationRatio N M_maj_N w n *
          umouDyadicMinorFourthMoment N M_maj_N w ∧
      0 ≤ umouMinorArcConcentrationRatio N M_maj_N w n ∧
      umouMinorArcConcentrationRatio N M_maj_N w n ≤ 1) ∧
    (∀ W_targets : Finset ℕ, W_targets ⊆ Finset.range (4 * N + 1) →
      W_targets.sum (umouMinorArcConcentrationRatio N M_maj_N w) ≤ 1) ∧
    (∀ W_targets : Finset ℕ,
      (W_targets.sum (umouMinorArcConcentrationRatio N M_maj_N w)) ^ 2 ≤
        (W_targets.card : ℝ) *
          W_targets.sum (fun n => (umouMinorArcConcentrationRatio N M_maj_N w n) ^ 2)) := by
  set V : ℝ := umouDyadicMinorFourthMoment N M_maj_N w
  have hV_nn : 0 ≤ V := by
    dsimp [V, umouDyadicMinorFourthMoment]
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
  have h_bessel := (umou_bridge3_stage3_dyadic_gauge_invariance_and_bessel_fourth_moment).2.2.1
  have h_pt :
      ∀ n : ℕ, n ≤ 4 * N →
        (umouDyadicMinorArc N M_maj_N w n) ^ 2 =
          umouMinorArcConcentrationRatio N M_maj_N w n * V ∧
        0 ≤ umouMinorArcConcentrationRatio N M_maj_N w n ∧
        umouMinorArcConcentrationRatio N M_maj_N w n ≤ 1 := by
    intro n hn_le
    have h_sing_sub : ({n} : Finset ℕ) ⊆ Finset.range (4 * N + 1) := by
      intro x hx
      rw [Finset.mem_singleton.mp hx, Finset.mem_range]
      omega
    have h_single : (umouDyadicMinorArc N M_maj_N w n) ^ 2 ≤ V := by
      have hb := h_bessel N w M_maj_N {n} h_sub h_sing_sub
      simpa [V] using hb
    have h_sq_nn : 0 ≤ (umouDyadicMinorArc N M_maj_N w n) ^ 2 := sq_nonneg _
    unfold umouMinorArcConcentrationRatio
    change _ ∧ _ ∧ _
    by_cases hV0 : V = 0
    · have h_zero : (umouDyadicMinorArc N M_maj_N w n) ^ 2 = 0 := by linarith
      simp [V, hV0, h_zero]
    · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
      simp only [show umouDyadicMinorFourthMoment N M_maj_N w = V from rfl, hV0, ↓reduceIte]
      refine ⟨(div_mul_cancel₀ _ hV0).symm, div_nonneg h_sq_nn hV_nn,
        (div_le_one hV_pos).mpr h_single⟩
  refine ⟨hV_nn, h_pt, ?_, ?_⟩
  · intro W_targets hW_sub
    by_cases hV0 : V = 0
    · have h_sum0 : W_targets.sum (umouMinorArcConcentrationRatio N M_maj_N w) = 0 := by
        apply Finset.sum_eq_zero
        intro n _hn
        unfold umouMinorArcConcentrationRatio
        simp [show umouDyadicMinorFourthMoment N M_maj_N w = V from rfl, hV0]
      rw [h_sum0]
      norm_num
    · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
      have h_bW := h_bessel N w M_maj_N W_targets h_sub hW_sub
      have h_eq :
          W_targets.sum (umouMinorArcConcentrationRatio N M_maj_N w) =
            (W_targets.sum (fun n => (umouDyadicMinorArc N M_maj_N w n) ^ 2)) / V := by
        have h_pt_w :
            ∀ n ∈ W_targets,
              umouMinorArcConcentrationRatio N M_maj_N w n =
                ((umouDyadicMinorArc N M_maj_N w n) ^ 2) * V⁻¹ := by
          intro n _hn
          unfold umouMinorArcConcentrationRatio
          simp [show umouDyadicMinorFourthMoment N M_maj_N w = V from rfl, hV0, div_eq_mul_inv]
        rw [Finset.sum_congr rfl h_pt_w, ← Finset.sum_mul, div_eq_mul_inv]
      rw [h_eq, div_le_one hV_pos]
      exact h_bW
  · intro W_targets
    exact umou_finset_real_sq_sum_le_card_mul_sum W_targets
      (umouMinorArcConcentrationRatio N M_maj_N w)

/-! ## Section 3: Concrete MPR `19 / 24` Minor-Arc Bound, `7 / 12` Exceptional-Set Theorem & Rényi Collision Interpolation -/

/-- Concrete MPR `19 / 24` Minor-Arc Supremum Predicate on `Q_N = 8N + 1`. -/
def UmouConcreteMPR19Over24MinorSupBound
    (M_maj_dyad : ℕ → Finset ℕ) (C_MPR B_log : ℝ) : Prop :=
  0 < C_MPR ∧
  0 ≤ B_log ∧
  ∀ N : ℕ, 10000 ≤ 2 * N →
    M_maj_dyad N ⊆ Finset.range (8 * N + 1) ∧
    ∀ r ∈ (Finset.range (8 * N + 1)) \ (M_maj_dyad N),
      ‖umouDyadicCircleGenSum N (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) r‖ ≤
        C_MPR * (((2 * N : ℕ) : ℝ) ^ (19 / 24 : ℝ)) *
          ((Real.log ((2 * N : ℕ) : ℝ)) ^ (B_log / 2))

/-- Concrete dyadic minor-arc exceptional set in `(N / 2, N]`. -/
noncomputable def umouConcreteMinorExceptionalSet
    (N : ℕ) (M_maj_N : Finset ℕ) (epsRem : ℝ) : Finset ℕ :=
  (Finset.Ioc (N / 2) N).filter (fun n =>
    epsRem * ((2 * n : ℕ) : ℝ) <
      |umouDyadicMinorArc N M_maj_N (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n|)

/-- Theorem B3S3.3 (`umou_bridge3_stage3_concrete_7_12_exceptional_set_and_renyi_interpolation`) -/
theorem umou_bridge3_stage3_concrete_7_12_exceptional_set_and_renyi_interpolation :
    (∀ (M_maj_dyad : ℕ → Finset ℕ) (C_MPR B_log epsRem : ℝ) (N : ℕ),
      UmouConcreteMPR19Over24MinorSupBound M_maj_dyad C_MPR B_log →
      0 < epsRem →
      10000 ≤ 2 * N →
      umouDyadicMinorFourthMoment N (M_maj_dyad N)
          (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) ≤
        ((C_MPR ^ 2) * Real.log 4) *
          (((2 * N : ℕ) : ℝ) ^ (31 / 12 : ℝ)) *
          ((Real.log ((2 * N : ℕ) : ℝ)) ^ (B_log + 1)) ∧
      ((umouConcreteMinorExceptionalSet N (M_maj_dyad N) epsRem).card : ℝ) ≤
        ((4 * (C_MPR ^ 2) * Real.log 4) / (epsRem ^ 2)) *
          (((2 * N : ℕ) : ℝ) ^ (7 / 12 : ℝ)) *
          ((Real.log ((2 * N : ℕ) : ℝ)) ^ (B_log + 1))) ∧
    (∀ (N : ℕ) (w : ℕ → ℝ) (M_maj_N E : Finset ℕ) (epsRem C_V C_coll γ_coll : ℝ),
      1 ≤ N →
      M_maj_N ⊆ Finset.range (8 * N + 1) →
      E ⊆ Finset.Ioc (N / 2) N →
      0 < epsRem →
      0 ≤ C_V →
      0 ≤ C_coll →
      (∀ n ∈ E, epsRem * ((2 * n : ℕ) : ℝ) ≤ |umouDyadicMinorArc N M_maj_N w n|) →
      umouDyadicMinorFourthMoment N M_maj_N w ≤
        C_V * (((2 * N : ℕ) : ℝ) ^ (31 / 12 : ℝ)) →
      E.sum (fun n => (umouMinorArcConcentrationRatio N M_maj_N w n) ^ 2) ≤
        C_coll * (((2 * N : ℕ) : ℝ) ^ (-γ_coll)) →
      (E.card : ℝ) ≤
        ((16 * C_coll * (C_V ^ 2)) / (epsRem ^ 4)) *
          (((2 * N : ℕ) : ℝ) ^ ((7 / 6 : ℝ) - γ_coll))) := by
  constructor
  · intro M_maj_dyad C_MPR B_log epsRem N h_mpr heps h2N
    rcases h_mpr with ⟨hC_pos, _hB_nn, h_N_spec⟩
    rcases h_N_spec N h2N with ⟨h_sub, h_sup⟩
    set X : ℝ := ((2 * N : ℕ) : ℝ)
    have hX_ge : (10000 : ℝ) ≤ X := by dsimp [X]; exact_mod_cast h2N
    have hX_pos : 0 < X := by linarith
    have h_logX_pos : 0 < Real.log X := Real.log_pos (by linarith)
    set B_sup : ℝ := C_MPR * (X ^ (19 / 24 : ℝ)) * ((Real.log X) ^ (B_log / 2))
    have hB_sup_nn : 0 ≤ B_sup := by
      dsimp [B_sup]
      exact mul_nonneg (mul_nonneg (le_of_lt hC_pos) (Real.rpow_nonneg (le_of_lt hX_pos) _))
        (Real.rpow_nonneg (le_of_lt h_logX_pos) _)
    have h_v1 :=
      (umou_bridge3_stage3_dyadic_gauge_invariance_and_bessel_fourth_moment).2.2.2
        N (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) (M_maj_dyad N) B_sup h_sub hB_sup_nn h_sup
    have h_cheb := (umou_chebyshev_psi_and_von_mangoldt_sq_upper_bounds).2 (2 * N) (by omega)
    have h_v2 :
        (B_sup ^ 2) * (Finset.range (2 * N + 1)).sum
            (fun k => (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2) ≤
          ((C_MPR ^ 2) * Real.log 4) * (X ^ (31 / 12 : ℝ)) * ((Real.log X) ^ (B_log + 1)) := by
      have hm := mul_le_mul_of_nonneg_left h_cheb (sq_nonneg B_sup)
      have h_alg :
          (B_sup ^ 2) * (Real.log 4 * X * Real.log X) =
            ((C_MPR ^ 2) * Real.log 4) * (X ^ (31 / 12 : ℝ)) * ((Real.log X) ^ (B_log + 1)) := by
        dsimp [B_sup]
        have hx_sq : (X ^ (19 / 24 : ℝ)) ^ 2 * X = X ^ (31 / 12 : ℝ) := by
          have hx1 : (X ^ (19 / 24 : ℝ)) ^ 2 = X ^ (19 / 12 : ℝ) := by
            rw [← Real.rpow_natCast (X ^ (19 / 24 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hX_pos)]
            congr 1; push_cast; norm_num
          rw [hx1]
          have hx2 : X ^ (19 / 12 : ℝ) * X = X ^ (19 / 12 : ℝ) * (X ^ (1 : ℝ)) := by
            rw [Real.rpow_one]
          rw [hx2, ← Real.rpow_add hX_pos]
          congr 1; norm_num
        have hl_sq : ((Real.log X) ^ (B_log / 2)) ^ 2 * Real.log X = (Real.log X) ^ (B_log + 1) := by
          rw [← Real.rpow_natCast ((Real.log X) ^ (B_log / 2)) 2,
            ← Real.rpow_mul (le_of_lt h_logX_pos)]
          have h_e : B_log / 2 * ((2 : ℕ) : ℝ) = B_log := by push_cast; ring
          rw [h_e]
          conv_lhs => rw [show ((Real.log X) ^ B_log) * Real.log X =
            ((Real.log X) ^ B_log) * ((Real.log X) ^ (1 : ℝ)) by rw [Real.rpow_one]]
          rw [← Real.rpow_add h_logX_pos]
        calc
          (C_MPR * (X ^ (19 / 24 : ℝ)) * ((Real.log X) ^ (B_log / 2))) ^ 2 *
              (Real.log 4 * X * Real.log X)
            = ((C_MPR ^ 2) * Real.log 4) * ((X ^ (19 / 24 : ℝ)) ^ 2 * X) *
                (((Real.log X) ^ (B_log / 2)) ^ 2 * Real.log X) := by ring
          _ = ((C_MPR ^ 2) * Real.log 4) * (X ^ (31 / 12 : ℝ)) *
                ((Real.log X) ^ (B_log + 1)) := by rw [hx_sq, hl_sq]
      rwa [h_alg] at hm
    have hV_bound := le_trans h_v1 h_v2
    refine ⟨hV_bound, ?_⟩
    set E := umouConcreteMinorExceptionalSet N (M_maj_dyad N) epsRem
    have hE_sub_range : E ⊆ Finset.range (4 * N + 1) := by
      intro n hn
      have h_ioc := (Finset.mem_filter.mp hn).1
      rw [Finset.mem_Ioc] at h_ioc
      rw [Finset.mem_range]; omega
    have h_bessel_E :=
      (umou_bridge3_stage3_dyadic_gauge_invariance_and_bessel_fourth_moment).2.2.1
        N (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) (M_maj_dyad N) E h_sub hE_sub_range
    have h_each_E :
        ∀ n ∈ E,
          ((epsRem ^ 2 / 4) * (X ^ 2)) ≤
            (umouDyadicMinorArc N (M_maj_dyad N)
              (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n) ^ 2 := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_ioc, hn_gt⟩
      rw [Finset.mem_Ioc] at hn_ioc
      have h_2n_ge_N : 2 * N ≤ 4 * n := by omega
      have h_half_X : X / 2 ≤ ((2 * n : ℕ) : ℝ) := by
        dsimp [X]
        have hn_r : ((2 * N : ℕ) : ℝ) ≤ ((4 * n : ℕ) : ℝ) := by exact_mod_cast h_2n_ge_N
        push_cast at hn_r ⊢; linarith
      have h_lo1 : epsRem * (X / 2) ≤
          |umouDyadicMinorArc N (M_maj_dyad N)
            (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n| :=
        le_trans (mul_le_mul_of_nonneg_left h_half_X (le_of_lt heps)) (le_of_lt hn_gt)
      have hm := mul_le_mul h_lo1 h_lo1 (by positivity) (abs_nonneg _)
      rw [← sq, ← sq, sq_abs] at hm
      linarith [show (epsRem * (X / 2)) ^ 2 = (epsRem ^ 2 / 4) * (X ^ 2) by ring]
    have h_card_mul :
        (E.card : ℝ) * ((epsRem ^ 2 / 4) * (X ^ 2)) ≤
          ((C_MPR ^ 2) * Real.log 4) * (X ^ (31 / 12 : ℝ)) * ((Real.log X) ^ (B_log + 1)) := by
      calc
        (E.card : ℝ) * ((epsRem ^ 2 / 4) * (X ^ 2))
          = E.sum (fun _ => (epsRem ^ 2 / 4) * (X ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ E.sum (fun n =>
              (umouDyadicMinorArc N (M_maj_dyad N)
                (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n) ^ 2) :=
            Finset.sum_le_sum h_each_E
        _ ≤ ((C_MPR ^ 2) * Real.log 4) * (X ^ (31 / 12 : ℝ)) * ((Real.log X) ^ (B_log + 1)) :=
            le_trans h_bessel_E hV_bound
    have h_den_pos : 0 < (epsRem ^ 2 / 4) * (X ^ 2) := by positivity
    rw [← le_div_iff₀ h_den_pos] at h_card_mul
    have h_rhs_eq :
        (((C_MPR ^ 2) * Real.log 4) * (X ^ (31 / 12 : ℝ)) * ((Real.log X) ^ (B_log + 1))) /
          ((epsRem ^ 2 / 4) * (X ^ 2)) =
        ((4 * (C_MPR ^ 2) * Real.log 4) / (epsRem ^ 2)) *
          (X ^ (7 / 12 : ℝ)) * ((Real.log X) ^ (B_log + 1)) := by
      have hx_split : X ^ (31 / 12 : ℝ) = (X ^ (7 / 12 : ℝ)) * (X ^ 2) := by
        rw [← Real.rpow_natCast X 2, ← Real.rpow_add hX_pos]
        congr 1; push_cast; norm_num
      rw [hx_split]
      field_simp [ne_of_gt heps, ne_of_gt hX_pos]
    rwa [h_rhs_eq] at h_card_mul
  · intro N w M_maj_N E epsRem C_V C_coll γ_coll hN1 h_sub hE_sub heps hCV_nn hCc_nn
      h_E_large hV_le h_coll
    set X : ℝ := ((2 * N : ℕ) : ℝ)
    have hX_pos : 0 < X := by dsimp [X]; exact_mod_cast (by omega : 0 < 2 * N)
    by_cases hE_emp : E = ∅
    · subst hE_emp
      simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (div_nonneg (by positivity) (by positivity))
        (Real.rpow_nonneg (le_of_lt hX_pos) _)
    · rcases Finset.nonempty_iff_ne_empty.mpr hE_emp with ⟨n0, hn0⟩
      have hn0_ioc := hE_sub hn0
      rw [Finset.mem_Ioc] at hn0_ioc
      have h_b32 :=
        umou_bridge3_stage3_concentration_functional_simplex_and_herfindahl_floor N w M_maj_N h_sub
      set V : ℝ := umouDyadicMinorFourthMoment N M_maj_N w
      have hV_nn : 0 ≤ V := h_b32.1
      have h_each_V :
          ∀ n ∈ E,
            ((epsRem ^ 4 / 16) * (X ^ 4)) ≤
              ((umouMinorArcConcentrationRatio N M_maj_N w n) ^ 2) * (V ^ 2) := by
        intro n hn
        have hn_ioc := hE_sub hn
        rw [Finset.mem_Ioc] at hn_ioc
        have h_2n_ge_N : 2 * N ≤ 4 * n := by omega
        have h_half_X : X / 2 ≤ ((2 * n : ℕ) : ℝ) := by
          dsimp [X]
          have hn_r : ((2 * N : ℕ) : ℝ) ≤ ((4 * n : ℕ) : ℝ) := by exact_mod_cast h_2n_ge_N
          push_cast at hn_r ⊢; linarith
        have h1 : epsRem * (X / 2) ≤ |umouDyadicMinorArc N M_maj_N w n| :=
          le_trans (mul_le_mul_of_nonneg_left h_half_X (le_of_lt heps)) (h_E_large n hn)
        have h2 := mul_le_mul h1 h1 (by positivity) (abs_nonneg _)
        rw [← sq, ← sq, sq_abs, (h_b32.2.1 n (by omega)).1] at h2
        have h3 := mul_le_mul h2 h2 (by positivity) (mul_nonneg (h_b32.2.1 n (by omega)).2.1 hV_nn)
        linarith [show (epsRem * (X / 2)) ^ 2 * (epsRem * (X / 2)) ^ 2 =
            (epsRem ^ 4 / 16) * (X ^ 4) by ring,
          show (umouMinorArcConcentrationRatio N M_maj_N w n * V) *
              (umouMinorArcConcentrationRatio N M_maj_N w n * V) =
            ((umouMinorArcConcentrationRatio N M_maj_N w n) ^ 2) * (V ^ 2) by ring]
      have hV2_le : V ^ 2 ≤ (C_V ^ 2) * (X ^ (31 / 6 : ℝ)) := by
        have hm := mul_le_mul hV_le hV_le hV_nn (mul_nonneg hCV_nn (Real.rpow_nonneg (le_of_lt hX_pos) _))
        have hx_sq : (X ^ (31 / 12 : ℝ)) * (X ^ (31 / 12 : ℝ)) = X ^ (31 / 6 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; congr 1; norm_num
        calc
          V ^ 2 = V * V := sq V
          _ ≤ (C_V * (X ^ (31 / 12 : ℝ))) * (C_V * (X ^ (31 / 12 : ℝ))) := hm
          _ = (C_V ^ 2) * ((X ^ (31 / 12 : ℝ)) * (X ^ (31 / 12 : ℝ))) := by ring
          _ = (C_V ^ 2) * (X ^ (31 / 6 : ℝ)) := by rw [hx_sq]
      have h_sum_ineq :
          (E.card : ℝ) * ((epsRem ^ 4 / 16) * (X ^ 4)) ≤
            (C_coll * (X ^ (-γ_coll))) * ((C_V ^ 2) * (X ^ (31 / 6 : ℝ))) := by
        calc
          (E.card : ℝ) * ((epsRem ^ 4 / 16) * (X ^ 4))
            = E.sum (fun _ => (epsRem ^ 4 / 16) * (X ^ 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ E.sum (fun n => ((umouMinorArcConcentrationRatio N M_maj_N w n) ^ 2) * (V ^ 2)) :=
              Finset.sum_le_sum h_each_V
          _ = (E.sum (fun n => (umouMinorArcConcentrationRatio N M_maj_N w n) ^ 2)) * (V ^ 2) := by
              rw [← Finset.sum_mul]
          _ ≤ (C_coll * (X ^ (-γ_coll))) * ((C_V ^ 2) * (X ^ (31 / 6 : ℝ))) :=
              mul_le_mul h_coll hV2_le (sq_nonneg V)
                (mul_nonneg hCc_nn (Real.rpow_nonneg (le_of_lt hX_pos) _))
      have h_den_pos : 0 < (epsRem ^ 4 / 16) * (X ^ 4) := by positivity
      rw [← le_div_iff₀ h_den_pos] at h_sum_ineq
      have h_rhs_eq :
          ((C_coll * (X ^ (-γ_coll))) * ((C_V ^ 2) * (X ^ (31 / 6 : ℝ)))) /
            ((epsRem ^ 4 / 16) * (X ^ 4)) =
          ((16 * C_coll * (C_V ^ 2)) / (epsRem ^ 4)) * (X ^ ((7 / 6 : ℝ) - γ_coll)) := by
        have hx_comb :
            (X ^ (-γ_coll)) * (X ^ (31 / 6 : ℝ)) =
              (X ^ ((7 / 6 : ℝ) - γ_coll)) * (X ^ 4) := by
          rw [← Real.rpow_add hX_pos, ← Real.rpow_natCast X 4, ← Real.rpow_add hX_pos]
          congr 1; push_cast; ring
        have h_num :
            (C_coll * (X ^ (-γ_coll))) * ((C_V ^ 2) * (X ^ (31 / 6 : ℝ))) =
              (C_coll * (C_V ^ 2)) * ((X ^ (-γ_coll)) * (X ^ (31 / 6 : ℝ))) := by ring
        rw [h_num, hx_comb]
        field_simp [ne_of_gt heps, ne_of_gt hX_pos]
      rwa [h_rhs_eq] at h_sum_ineq

/-! ## Section 4: Pointwise Crossover at `δ_conc = 7 / 12 + κ_nc` (`κ_nc > 0`) & GRH `1 / 2` Barrier Diagnostic -/

/-- Self-contained power-vs-log domination lemma: `Real.log X ≤ (1 / η) * (X ^ η)` for `X ≥ 1`, `η > 0`. -/
theorem umou_log_le_inv_mul_rpow (X η : ℝ) (hX1 : 1 ≤ X) (hη : 0 < η) :
    Real.log X ≤ (1 / η) * (X ^ η) := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have h1 := Real.add_one_le_exp (η * Real.log X)
  have h_exp : Real.exp (η * Real.log X) = X ^ η := by
    rw [Real.rpow_def_of_pos hX_pos, mul_comm]
  rw [h_exp] at h1
  have h2 : η * Real.log X ≤ X ^ η := by linarith
  have hm := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / η)
  have h_lhs : (1 / η) * (η * Real.log X) = Real.log X := by
    field_simp [ne_of_gt hη]
  rwa [h_lhs] at hm

/-- Theorem B3S3.4 (`umou_bridge3_stage3_pointwise_crossover_7_12_and_grh_1_2_barrier`) -/
theorem umou_bridge3_stage3_pointwise_crossover_7_12_and_grh_1_2_barrier :
    (∀ (M_maj_dyad : ℕ → Finset ℕ) (C_MPR B_log C_conc κ_nc epsRem : ℝ),
      UmouConcreteMPR19Over24MinorSupBound M_maj_dyad C_MPR B_log →
      0 < C_conc →
      0 < κ_nc →
      0 < epsRem →
      (∀ N : ℕ, 10000 ≤ 2 * N → ∀ n ∈ Finset.Ioc (N / 2) N,
        umouMinorArcConcentrationRatio N (M_maj_dyad N)
          (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n ≤
          C_conc * (((2 * N : ℕ) : ℝ) ^ (-((7 / 12 : ℝ) + κ_nc)))) →
      ∃ N_nc : ℕ, 5000 ≤ N_nc ∧
        ∀ N : ℕ, N_nc ≤ N →
          umouConcreteMinorExceptionalSet N (M_maj_dyad N) epsRem = ∅) ∧
    (∀ (N n_star : ℕ) (w : ℕ → ℝ) (M_maj_N : Finset ℕ) (c_V c_0 : ℝ),
      1 ≤ N →
      n_star ≤ 4 * N →
      M_maj_N ⊆ Finset.range (8 * N + 1) →
      0 < c_V →
      0 < c_0 →
      c_V * (((2 * N : ℕ) : ℝ) ^ (5 / 2 : ℝ)) ≤ umouDyadicMinorFourthMoment N M_maj_N w →
      c_0 * (((2 * N : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        umouMinorArcConcentrationRatio N M_maj_N w n_star →
      Real.sqrt (c_0 * c_V) * ((2 * N : ℕ) : ℝ) ≤ |umouDyadicMinorArc N M_maj_N w n_star|) := by
  constructor
  · intro M_maj_dyad C_MPR B_log C_conc κ_nc epsRem h_mpr hCc hκ heps h_conc
    set m_log : ℕ := Nat.ceil (B_log + 1) + 1
    have hm_pos : 1 ≤ m_log := by dsimp [m_log]; omega
    have hm_r_pos : (0 : ℝ) < (m_log : ℝ) := by exact_mod_cast hm_pos
    have hB_le_m : B_log + 1 ≤ (m_log : ℝ) := by
      dsimp [m_log]
      have h1 : B_log + 1 ≤ (Nat.ceil (B_log + 1) : ℝ) := Nat.le_ceil (B_log + 1)
      push_cast; linarith
    set η : ℝ := κ_nc / (2 * (m_log : ℝ))
    have hη_pos : 0 < η := div_pos hκ (mul_pos (by norm_num) hm_r_pos)
    set C_log : ℝ := ((1 / η) ^ m_log)
    have hC_log_pos : 0 < C_log := pow_pos (div_pos one_pos hη_pos) m_log
    set C_tot : ℝ := C_conc * ((C_MPR ^ 2) * Real.log 4) * C_log
    set T_req : ℝ := (4 * C_tot) / (epsRem ^ 2) + 1
    have hT_pos : 0 < T_req := by
      dsimp [T_req, C_tot]
      have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
      have hCM : 0 < C_MPR := h_mpr.1
      positivity
    set X_req : ℝ := T_req ^ (2 / κ_nc)
    set N_nc : ℕ := max 5000 (Nat.ceil X_req + 1)
    refine ⟨N_nc, le_max_left _ _, ?_⟩
    intro N hN_ge
    have hN_5000 : 5000 ≤ N := le_trans (le_max_left 5000 _) hN_ge
    have h2N : 10000 ≤ 2 * N := by omega
    have hN_gt_X : X_req < ((2 * N : ℕ) : ℝ) := by
      have h1 : Nat.ceil X_req + 1 ≤ N := le_trans (le_max_right 5000 _) hN_ge
      have h2 : X_req ≤ (Nat.ceil X_req : ℝ) := Nat.le_ceil X_req
      have h3 : ((Nat.ceil X_req + 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil X_req + 1 ≤ 2 * N)
      have h4 : (Nat.ceil X_req : ℝ) + 1 ≤ ((2 * N : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using h3
      linarith
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn_mem
    rcases Finset.mem_filter.mp hn_mem with ⟨hn_ioc, hn_gt⟩
    rw [Finset.mem_Ioc] at hn_ioc
    set X : ℝ := ((2 * N : ℕ) : ℝ)
    have hX_ge : (10000 : ℝ) ≤ X := by dsimp [X]; exact_mod_cast h2N
    have hX_ge1 : (1 : ℝ) ≤ X := by linarith
    have hX_pos : 0 < X := by linarith
    have h_logX_ge1 : 1 ≤ Real.log X := by
      have h4_le : (4 : ℝ) ≤ X := by linarith
      exact le_trans umou_one_le_log_four_and_half_le_log_two.2
        (Real.log_le_log (by norm_num) h4_le)
    have h_sub_N : M_maj_dyad N ⊆ Finset.range (8 * N + 1) := (h_mpr.2.2 N h2N).1
    have h_b32 :=
      umou_bridge3_stage3_concentration_functional_simplex_and_herfindahl_floor
        N (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) (M_maj_dyad N) h_sub_N
    have h_V_bound :=
      ((umou_bridge3_stage3_concrete_7_12_exceptional_set_and_renyi_interpolation).1
        M_maj_dyad C_MPR B_log epsRem N h_mpr heps h2N).1
    have h_log_abs :
        (Real.log X) ^ (B_log + 1) ≤ C_log * (X ^ (κ_nc / 2)) := by
      have h_step1 : (Real.log X) ^ (B_log + 1) ≤ (Real.log X) ^ (m_log : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h_logX_ge1 hB_le_m
      rw [Real.rpow_natCast] at h_step1
      have h_single := umou_log_le_inv_mul_rpow X η hX_ge1 hη_pos
      have h_pow_m : (Real.log X) ^ m_log ≤ ((1 / η) * (X ^ η)) ^ m_log :=
        pow_le_pow_left₀ (by linarith) h_single m_log
      have h_rhs_m : ((1 / η) * (X ^ η)) ^ m_log = C_log * (X ^ (κ_nc / 2)) := by
        rw [mul_pow, ← Real.rpow_natCast (X ^ η) m_log, ← Real.rpow_mul (le_of_lt hX_pos)]
        dsimp [C_log, η]
        congr 1; congr 1
        field_simp [ne_of_gt hm_r_pos]
      rw [h_rhs_m] at h_pow_m
      exact le_trans h_step1 h_pow_m
    have h_R_le := h_conc N h2N n (Finset.mem_Ioc.mpr hn_ioc)
    have h_fac := (h_b32.2.1 n (by omega)).1
    have hV_nn := h_b32.1
    have h_sq_upper :
        (umouDyadicMinorArc N (M_maj_dyad N)
          (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n) ^ 2 ≤
          C_tot * (X ^ (2 - κ_nc / 2)) := by
      have hV_abs :
          umouDyadicMinorFourthMoment N (M_maj_dyad N)
            (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) ≤
          ((C_MPR ^ 2) * Real.log 4) * C_log * (X ^ ((31 / 12 : ℝ) + κ_nc / 2)) := by
        have hm :=
          mul_le_mul_of_nonneg_left h_log_abs
            (by have := Real.log_pos (by norm_num : (1 : ℝ) < 4); positivity :
              0 ≤ ((C_MPR ^ 2) * Real.log 4) * (X ^ (31 / 12 : ℝ)))
        have h_eq :
            (((C_MPR ^ 2) * Real.log 4) * (X ^ (31 / 12 : ℝ))) * (C_log * (X ^ (κ_nc / 2))) =
              ((C_MPR ^ 2) * Real.log 4) * C_log * (X ^ ((31 / 12 : ℝ) + κ_nc / 2)) := by
          rw [Real.rpow_add hX_pos]; ring
        rw [h_eq] at hm
        exact le_trans h_V_bound hm
      have h_prod :=
        mul_le_mul h_R_le hV_abs hV_nn
          (mul_nonneg (le_of_lt hCc) (Real.rpow_nonneg (le_of_lt hX_pos) _))
      rw [← h_fac] at h_prod
      have h_rhs :
          (C_conc * (X ^ (-((7 / 12 : ℝ) + κ_nc)))) *
            (((C_MPR ^ 2) * Real.log 4) * C_log * (X ^ ((31 / 12 : ℝ) + κ_nc / 2))) =
          C_tot * (X ^ (2 - κ_nc / 2)) := by
        dsimp [C_tot]
        have hx :
            (X ^ (-((7 / 12 : ℝ) + κ_nc))) * (X ^ ((31 / 12 : ℝ) + κ_nc / 2)) =
              X ^ (2 - κ_nc / 2) := by
          rw [← Real.rpow_add hX_pos]; congr 1; ring
        calc
          (C_conc * (X ^ (-((7 / 12 : ℝ) + κ_nc)))) *
              (((C_MPR ^ 2) * Real.log 4) * C_log * (X ^ ((31 / 12 : ℝ) + κ_nc / 2)))
            = (C_conc * ((C_MPR ^ 2) * Real.log 4) * C_log) *
                ((X ^ (-((7 / 12 : ℝ) + κ_nc))) * (X ^ ((31 / 12 : ℝ) + κ_nc / 2))) := by ring
          _ = (C_conc * ((C_MPR ^ 2) * Real.log 4) * C_log) * (X ^ (2 - κ_nc / 2)) := by rw [hx]
      rwa [h_rhs] at h_prod
    have h_X_pow : T_req < X ^ (κ_nc / 2) := by
      have h1 : X_req ^ (κ_nc / 2) < X ^ (κ_nc / 2) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hT_pos) _) hN_gt_X (by positivity)
      have h2 : X_req ^ (κ_nc / 2) = T_req := by
        dsimp [X_req]
        rw [← Real.rpow_mul (le_of_lt hT_pos)]
        have he : (2 / κ_nc) * (κ_nc / 2) = 1 := by field_simp [ne_of_gt hκ]
        rw [he, Real.rpow_one]
      rwa [h2] at h1
    have h_C_lt : C_tot * (X ^ (2 - κ_nc / 2)) < (epsRem ^ 2 / 4) * (X ^ 2) := by
      have h_t : (4 * C_tot) / (epsRem ^ 2) < X ^ (κ_nc / 2) := by
        dsimp [T_req] at h_X_pow; linarith
      have hm1 := mul_lt_mul_of_pos_right h_t (by positivity : 0 < (epsRem ^ 2 / 4))
      have h_l : ((4 * C_tot) / (epsRem ^ 2)) * (epsRem ^ 2 / 4) = C_tot := by
        field_simp [ne_of_gt heps]
      rw [h_l] at hm1
      have hm2 :=
        mul_lt_mul_of_pos_right hm1 (Real.rpow_pos_of_pos hX_pos (2 - κ_nc / 2))
      have h_r :
          (X ^ (κ_nc / 2)) * (epsRem ^ 2 / 4) * (X ^ (2 - κ_nc / 2)) =
            (epsRem ^ 2 / 4) * (X ^ 2) := by
        have hx : (X ^ (κ_nc / 2)) * (X ^ (2 - κ_nc / 2)) = X ^ 2 := by
          rw [← Real.rpow_add hX_pos, ← Real.rpow_natCast X 2]; congr 1; push_cast; ring
        calc
          (X ^ (κ_nc / 2)) * (epsRem ^ 2 / 4) * (X ^ (2 - κ_nc / 2))
            = (epsRem ^ 2 / 4) * ((X ^ (κ_nc / 2)) * (X ^ (2 - κ_nc / 2))) := by ring
          _ = (epsRem ^ 2 / 4) * (X ^ 2) := by rw [hx]
      rwa [h_r] at hm2
    have h_2n_ge_N : 2 * N ≤ 4 * n := by omega
    have h_half_X : X / 2 ≤ ((2 * n : ℕ) : ℝ) := by
      dsimp [X]
      have hn_r : ((2 * N : ℕ) : ℝ) ≤ ((4 * n : ℕ) : ℝ) := by exact_mod_cast h_2n_ge_N
      push_cast at hn_r ⊢; linarith
    have h_lo1 : epsRem * (X / 2) <
        |umouDyadicMinorArc N (M_maj_dyad N)
          (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n| :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left h_half_X (le_of_lt heps)) hn_gt
    have h_sq_lower :
        (epsRem ^ 2 / 4) * (X ^ 2) <
          (umouDyadicMinorArc N (M_maj_dyad N)
            (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n) ^ 2 := by
      have hm := mul_lt_mul'' h_lo1 h_lo1 (by positivity) (by positivity)
      rw [← sq, ← sq, sq_abs] at hm
      linarith [show (epsRem * (X / 2)) ^ 2 = (epsRem ^ 2 / 4) * (X ^ 2) by ring]
    linarith
  · intro N n_star w M_maj_N c_V c_0 hN1 hn_le h_sub hcV hc0 hV_ge hR_ge
    set X : ℝ := ((2 * N : ℕ) : ℝ)
    have hX_pos : 0 < X := by dsimp [X]; exact_mod_cast (by omega : 0 < 2 * N)
    have h_b32 :=
      umou_bridge3_stage3_concentration_functional_simplex_and_herfindahl_floor N w M_maj_N h_sub
    have h_fac := (h_b32.2.1 n_star hn_le).1
    have h_prod :=
      mul_le_mul hR_ge hV_ge
        (mul_nonneg (le_of_lt hcV) (Real.rpow_nonneg (le_of_lt hX_pos) _))
        (h_b32.2.1 n_star hn_le).2.1
    rw [← h_fac] at h_prod
    have h_lhs :
        (c_0 * (X ^ (-(1 / 2 : ℝ)))) * (c_V * (X ^ (5 / 2 : ℝ))) =
          (Real.sqrt (c_0 * c_V) * X) ^ 2 := by
      have hx : (X ^ (-(1 / 2 : ℝ))) * (X ^ (5 / 2 : ℝ)) = X ^ 2 := by
        rw [← Real.rpow_add hX_pos, ← Real.rpow_natCast X 2]; congr 1; push_cast; norm_num
      have hs : (Real.sqrt (c_0 * c_V)) ^ 2 = c_0 * c_V :=
        Real.sq_sqrt (mul_nonneg (le_of_lt hc0) (le_of_lt hcV))
      calc
        (c_0 * (X ^ (-(1 / 2 : ℝ)))) * (c_V * (X ^ (5 / 2 : ℝ)))
          = (c_0 * c_V) * ((X ^ (-(1 / 2 : ℝ))) * (X ^ (5 / 2 : ℝ))) := by ring
        _ = ((Real.sqrt (c_0 * c_V)) ^ 2) * (X ^ 2) := by rw [hx, hs]
        _ = (Real.sqrt (c_0 * c_V) * X) ^ 2 := by ring
    rw [h_lhs, ← sq_abs (umouDyadicMinorArc N M_maj_N w n_star)] at h_prod
    have h_lhs_nn : 0 ≤ Real.sqrt (c_0 * c_V) * X := by positivity
    nlinarith [abs_nonneg (umouDyadicMinorArc N M_maj_N w n_star)]

/-! ## Section 5: Non-Concentration Bridge III Stage 3 Core & Bidirectional Master Synthesis -/

/-- Bridge III Stage 3 Non-Concentration Core (`UmouBridge3Stage3NonConcentrationCore`). -/
structure UmouBridge3Stage3NonConcentrationCore
    (M_maj : ℕ → Finset ℕ)
    (M_maj_dyad : ℕ → Finset ℕ)
    (C_MPR B_log C_conc κ_nc epsRem epsGauge : ℝ) : Prop where
  h_mpr_sup :
    UmouConcreteMPR19Over24MinorSupBound M_maj_dyad C_MPR B_log
  h_params_pos :
    0 < C_conc ∧ 0 < κ_nc ∧ 0 < epsRem ∧ 0 ≤ epsGauge
  h_nonconc_beyond_7_12 :
    ∀ N : ℕ, 10000 ≤ 2 * N → ∀ n ∈ Finset.Ioc (N / 2) N,
      umouMinorArcConcentrationRatio N (M_maj_dyad N)
        (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n ≤
        C_conc * (((2 * N : ℕ) : ℝ) ^ (-((7 / 12 : ℝ) + κ_nc)))
  h_dyadic_minor_envelope_from_5000 :
    ∀ n : ℕ, 10000 ≤ 2 * n →
      |umouDyadicMinorArc n (M_maj_dyad n)
        (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n| ≤
        epsRem * ((2 * n : ℕ) : ℝ)
  h_major_gauge_alignment :
    ∀ n : ℕ, 10000 ≤ 2 * n →
      M_maj n ⊆ Finset.range (4 * n + 1) ∧
      |umouDyadicMajorArc n (M_maj_dyad n)
        (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n -
        umouConcreteMajorArc M_maj n| ≤
        epsGauge * ((2 * n : ℕ) : ℝ)

/-- Theorem B3S3.5 (`umou_bridge3_stage3_bidirectional_exceptional_and_pointwise_master_synthesis`) -/
theorem umou_bridge3_stage3_bidirectional_exceptional_and_pointwise_master_synthesis :
    (∀ (M_maj_dyad : ℕ → Finset ℕ) (C_MPR B_log epsRem : ℝ) (N : ℕ),
      UmouConcreteMPR19Over24MinorSupBound M_maj_dyad C_MPR B_log →
      0 < epsRem →
      10000 ≤ 2 * N →
      ((umouConcreteMinorExceptionalSet N (M_maj_dyad N) epsRem).card : ℝ) ≤
        ((4 * (C_MPR ^ 2) * Real.log 4) / (epsRem ^ 2)) *
          (((2 * N : ℕ) : ℝ) ^ (7 / 12 : ℝ)) *
          ((Real.log ((2 * N : ℕ) : ℝ)) ^ (B_log + 1))) ∧
    (∀ (F_spec : ℕ → Finset ℕ)
       (D_mod K_shell H_shift : ℕ → ℕ)
       (K_shell50 : ℕ → ℕ → ℕ)
       (lam_hecke : ℕ → ℕ → ℕ → ℝ)
       (W_base : ℕ → ℕ → ℝ)
       (alpha_seq : ℕ → ℕ → ℝ)
       (c_diag : ℕ → ℝ)
       (R_hol_cont : ℕ → ℕ → ℝ)
       (C_rem : ℝ)
       (M_maj M_maj_dyad : ℕ → Finset ℕ)
       (P : ℕ)
       (P_cut : ℕ → ℕ)
       (W_arc : ℕ → ℝ)
       (Δ_non_exc : ℕ → ℕ → ℕ → ℂ)
       (S_r : Finset ℕ)
       (epsSign : ℤ)
       (I_siegel : ℕ → ℝ)
       (thetaTWF epsBDH etaArchWin etaTail C_MPR B_log C_conc κ_nc epsRem epsGauge : ℝ),
      UmouAnchoredGL2HeckeKuznetsovSystem F_spec D_mod K_shell lam_hecke W_base
        alpha_seq c_diag R_hol_cont C_rem →
      UmouAnchoredPhysicalDispersionTWFLevel F_spec D_mod H_shift K_shell50
        lam_hecke W_base thetaTWF →
      UmouBridge2CompleteFiveStageCore M_maj P P_cut W_arc Δ_non_exc
        S_r epsSign I_siegel epsBDH etaArchWin etaTail →
      UmouBridge3Stage3NonConcentrationCore M_maj M_maj_dyad
        C_MPR B_log C_conc κ_nc epsRem epsGauge →
      (∃ N_nc : ℕ, 5000 ≤ N_nc ∧
        ∀ N : ℕ, N_nc ≤ N →
          umouConcreteMinorExceptionalSet N (M_maj_dyad N) epsRem = ∅) ∧
      (∀ n : ℕ, 10000 ≤ 2 * n →
        |umouConcreteMinorArc M_maj n| ≤ (epsRem + epsGauge) * (2 * n : ℝ)) ∧
      (6123 / 10000 : ℝ) ≤ thetaTWF ∧
      (etaArchWin + etaTail ≤ (1 / 1000 : ℝ) →
        epsBDH + (epsRem + epsGauge) ≤ (383 / 10000 : ℝ) →
        ∀ n : ℕ, 2 ≤ n →
          (2 * n < 10000 ∨ ¬ umouInCriticalSiegelProgression n S_r epsSign) →
          0 < umouR2 n ∧ UmouStrongGoldbachAt n) ∧
      (etaArchWin + etaTail ≤ (1 / 1000 : ℝ) →
        ∀ β₁ : ℝ, β₁ ≤ (7 / 8 : ℝ) →
          (∀ n : ℕ, 10000 ≤ 2 * n → I_siegel n ≤ (((2 * n : ℕ) : ℝ)) ^ (2 * β₁ - 2)) →
          epsBDH + (epsRem + epsGauge) ≤ (138 / 1000 : ℝ) →
          (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture)) := by
  refine ⟨fun M_maj_dyad C_MPR B_log epsRem N hm he h2N =>
    ((umou_bridge3_stage3_concrete_7_12_exceptional_set_and_renyi_interpolation).1
      M_maj_dyad C_MPR B_log epsRem N hm he h2N).2, ?_⟩
  intro F_spec D_mod K_shell H_shift K_shell50 lam_hecke W_base alpha_seq c_diag R_hol_cont C_rem
    M_maj M_maj_dyad P P_cut W_arc Δ_non_exc S_r epsSign I_siegel
    thetaTWF epsBDH etaArchWin etaTail C_MPR B_log C_conc κ_nc epsRem epsGauge
    Sys TWF B2 B3
  rcases B3.h_params_pos with ⟨hCc, hκ, heps, _hgauge⟩
  have h_emp :=
    (umou_bridge3_stage3_pointwise_crossover_7_12_and_grh_1_2_barrier).1
      M_maj_dyad C_MPR B_log C_conc κ_nc epsRem B3.h_mpr_sup hCc hκ heps B3.h_nonconc_beyond_7_12
  have h_minor_transfer :
      ∀ n : ℕ, 10000 ≤ 2 * n →
        |umouConcreteMinorArc M_maj n| ≤ (epsRem + epsGauge) * (2 * n : ℝ) := by
    intro n h2n
    have h_sub_N : M_maj_dyad n ⊆ Finset.range (8 * n + 1) := (B3.h_mpr_sup.2.2 n h2n).1
    rcases B3.h_major_gauge_alignment n h2n with ⟨h_sub_n, h_gauge⟩
    have h_inv :=
      ((umou_bridge3_stage3_dyadic_gauge_invariance_and_bessel_fourth_moment).2.1
        n n (M_maj_dyad n) M_maj h_sub_N h_sub_n (le_refl n)).2
    have h_diff_eq :
        umouConcreteMinorArc M_maj n =
          umouDyadicMinorArc n (M_maj_dyad n)
            (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n +
          (umouDyadicMajorArc n (M_maj_dyad n)
            (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n -
            umouConcreteMajorArc M_maj n) := by
      linarith
    have h_dyad := B3.h_dyadic_minor_envelope_from_5000 n h2n
    have h_tri :=
      abs_add_le
        (umouDyadicMinorArc n (M_maj_dyad n)
          (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n)
        (umouDyadicMajorArc n (M_maj_dyad n)
          (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) n -
          umouConcreteMajorArc M_maj n)
    rw [← h_diff_eq] at h_tri
    have hc : ((2 * n : ℕ) : ℝ) = (2 * n : ℝ) := by push_cast; ring
    rw [hc] at h_dyad h_gauge
    linarith
  have h_b12 :=
    umou_bridge2_five_stage_and_audit_hardened_bridge1_master_theorem
      Sys TWF B2 h_minor_transfer
  exact ⟨h_emp, h_minor_transfer, h_b12.2.1, h_b12.2.2.1, h_b12.2.2.2⟩

end Goldbach.UmouBridge3Stage3MinorArcConcentrationFunctionalAndExceptionalSetUnification
