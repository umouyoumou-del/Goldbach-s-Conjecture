module

public import Umou_CubeRootPreSiftedChamberPinchAndSemiprimeDichotomy

@[expose] public section

namespace Goldbach.UmouBilateralReflectedPreSiftingAndShiftConjugateHilbertCriterion

open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouParitySignCalculusToolkit
open Goldbach.UmouStage3DiscreteCircleAndPrimePowerDischarge
open Goldbach.UmouBarrier1StageBPrimeWindowLargeSieveAndAlmostAllSemiprimeStripping
open Goldbach.UmouStage3MajorArcRamanujanSingularSeries
open Goldbach.UmouBridge3Stage2DirichletRationalApproximationAndTypeISmoothing
open Goldbach.UmouBridge3Stage3MinorArcConcentrationFunctionalAndExceptionalSetUnification
open Goldbach.UmouBridge3Stage5AntiVacuityMetaAuditAndThreeBridgeGrandFinale
open Goldbach.UmouBarrier3StageASiegelCharacterParityDichotomyAndLargeConductorDecay
open Goldbach.UmouBarrier3StageBDeuringHeilbronnRepulsionAndSmallConductorBounds
open Goldbach.UmouBarrier3StageCEffectiveThresholdAndSingleBarrierFinale
open Goldbach.UmouBarrier4StageCGreenTaoZieglerInverseAndMajorArcExclusion
open Goldbach.UmouBarrier4StageDMediumFareySignedBilinearDecorrelationAndGrandFinale
open Goldbach.UmouUnimodularShiftedDivisorSchurLaplacianAndChamberCollapse
open Goldbach.UmouCubeRootPreSiftedChamberPinchAndSemiprimeDichotomy

/-!
# Module 64: Bilateral Reflected Pre-Sifting Zero-Loss Identity, Shift-Phase `e_{8n+1}(-2nr)` Exact Conjugation & Hilbert Inner-Product Bound, Hilbert Norm Squeeze Criterion (`|B| < |A'| ⟹ Strong Goldbach`), `2n = 200` Kernel Benchmark & 3-in-1 Clean-Room Audit Hardening, and 64-Module Dual-Paradigm Synthesis (`Umou_BilateralReflectedPreSiftingAndShiftConjugateHilbertCriterion.lean`)

This module establishes five unconditional kernel theorems (`BM64.1`–`BM64.5`):

1. **`BM64.1` (Bilateral Reflected Pre-Sifting Zero-Loss Identity)**:
   For `V_z* := V_z.filter (fun p => z < p)`, reflected image `A' := V_z*.image (fun p => 2n - p)`,
   and bilaterally pre-sifted semiprimes `B := umouBilaterallyPreSiftedSemiprimes n z`, every
   `p ∈ V_z*` is prime and `> z`, so `2n - m = p` is automatically coprime to all primes `r ≤ z`:
   `umouAsymBinaryShiftCorrelation n w_low* w_semi n = umouAsymBinaryShiftCorrelation n w_low* 1_B n = ((A' ∩ B).card : ℝ) = ((V_z*.filter (fun p => umouBigOmega (2n - p) = 2)).card : ℝ)`.
2. **`BM64.2` (Shift-Phase `e_{8n+1}(-2nr)` Exact Conjugation & Hilbert Inner-Product Bound)**:
   - `S_n(w_low*; r) * e_{8n+1}(-2nr) = conj(S_n(1_{A'}; r))`;
   - `umouAsymDyadicMinorArc n M_dyad w_low* 1_B n = (1 / (8n + 1)) * ∑_{r ∈ range(8n+1) \ M_dyad} Re(conj(S_n(1_{A'}; r)) * S_n(1_B; r))`;
   - Cauchy–Schwarz + Bessel bound: `|umouAsymDyadicMinorArc n M_dyad w_low* 1_B n| ≤ √(|A'| * |B|)`.
3. **`BM64.3` (Hilbert Norm Squeeze Strong Goldbach Criterion)**:
   `((A' ∩ B).card : ℝ) ≤ √(|A'| * |B|)`, and whenever `|B| < |A'|` (equivalently `0 < |A'| ∧ √(|B| / |A'|) < 1`),
   `√(|A'| * |B|) < |A'|`, `(A' \ B).Nonempty`, every `m ∈ A' \ B` satisfies
   `Nat.Prime m ∧ Nat.Prime (2n - m) ∧ (2n - m) + m = 2n`, hence `0 < umouR2 n ∧ UmouStrongGoldbachAt n`!
4. **`BM64.4` (`2n = 200, z = 5` Kernel Benchmark & 3-in-1 Clean-Room Audit Hardening)**:
   `umouIntCbrt 200 = 5`, `|A'| = 11`, `|B| = 4`, `|A' ∩ B| = 4`, `|A' \ B| = 7`, `√(|B| / |A'|) < 6031 / 10000 < 1`,
   plus the consolidated 3-in-1 Clean-Room Audit Certificate (`8N+1` quarter-circle non-vacuity,
   `q₁ ≥ 17` corner `gcd(q₁, 2n) > 1`, and 4-term error non-negativity).
5. **`BM64.5` (`umou_hd_agsma_64_module_bilateral_hilbert_grand_finale`)**:
   64-Module Dual-Paradigm & Clean-Room Hardened Grand Finale.
-/

/-! ## Section 1: Bilateral Reflected Pre-Sifting Sets, Indicator Weights & Asymmetric Shift Correlation (`BM64.1`) -/

/-- Trimmed pre-sifted low-half prime survivor set `V_z* = {p ∈ V_z | z < p}`. -/
def umouTrimmedPreSiftedLowPrimes (n z : ℕ) : Finset ℕ :=
  (umouPreSiftedLowPrimes n z).filter (fun p => z < p)

/-- Reflected upper-half survivor image `A' = {2n - p | p ∈ V_z*} ⊆ (n, 2n - z)`. -/
def umouReflectedSurvivorImage (n z : ℕ) : Finset ℕ :=
  (umouTrimmedPreSiftedLowPrimes n z).image (fun p => 2 * n - p)

/--Computable boolean check that `m` is coprime to all primes in `[2, z]`. -/
def umouNoSmallPrimeDivisor (z m : ℕ) : Prop :=
  ∀ q ∈ Finset.Icc 2 z, Nat.Prime q → ¬ (q ∣ m)

instance umouNoSmallPrimeDivisor_decidable (z m : ℕ) :
    Decidable (umouNoSmallPrimeDivisor z m) := by
  unfold umouNoSmallPrimeDivisor
  infer_instance

/-- Bilaterally pre-sifted upper-half semiprime set `B ⊆ (n, 2n - z)`:
    `{m ∈ (n, 2n - z) | Ω(m) = 2 ∧ (∀ q ∈ [2, z] prime, q ∤ m) ∧ (∀ r ∈ [2, z] prime, r ∤ (2n - m))}`. -/
def umouBilaterallyPreSiftedSemiprimes (n z : ℕ) : Finset ℕ :=
  (Finset.Ioo n (2 * n - z)).filter (fun m =>
    umouBigOmega m = 2 ∧
    (∀ q ∈ Finset.Icc 2 z, Nat.Prime q → ¬ (q ∣ m)) ∧
    (∀ r ∈ Finset.Icc 2 z, Nat.Prime r → ¬ (r ∣ (2 * n - m))))

/-- `0–1` real indicator weight `w_{low, n}^*` of `V_z*`. -/
def umouTrimmedLowSurvivorWeight (n z : ℕ) (k : ℕ) : ℝ :=
  if k ∈ umouTrimmedPreSiftedLowPrimes n z then (1 : ℝ) else (0 : ℝ)

/-- `0–1` real indicator weight `w_{semi, n}` of unilaterally pre-sifted semiprimes in `(n, 2n)`. -/
def umouUnilateralWindowSemiprimeWeight (n z : ℕ) (m : ℕ) : ℝ :=
  haveI : Decidable (∀ q ∈ Finset.Icc 2 z, Nat.Prime q → ¬ (q ∣ m)) :=
    umouNoSmallPrimeDivisor_decidable z m
  if m ∈ Finset.Ioo n (2 * n) ∧
     umouBigOmega m = 2 ∧
     (∀ q ∈ Finset.Icc 2 z, Nat.Prime q → ¬ (q ∣ m))
  then (1 : ℝ) else (0 : ℝ)

/-- `0–1` real indicator weight `1_{A'}` of `A' = umouReflectedSurvivorImage n z`. -/
def umouReflectedSurvivorIndicator (n z : ℕ) (m : ℕ) : ℝ :=
  if m ∈ umouReflectedSurvivorImage n z then (1 : ℝ) else (0 : ℝ)

/-- `0–1` real indicator weight `1_B` of `B = umouBilaterallyPreSiftedSemiprimes n z`. -/
def umouBilateralSemiprimeIndicator (n z : ℕ) (m : ℕ) : ℝ :=
  if m ∈ umouBilaterallyPreSiftedSemiprimes n z then (1 : ℝ) else (0 : ℝ)

/-- General asymmetric binary shift correlation
    `C_N(w₁, w₂)(2n) = ∑_{k=0}^{2N} (if k ≤ 2n then w₁(k) w₂(2n - k) else 0)`. -/
def umouAsymBinaryShiftCorrelation (N : ℕ) (w1 w2 : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (2 * N + 1)).sum (fun k => if k ≤ 2 * n then w1 k * w2 (2 * n - k) else 0)

/-- General asymmetric dyadic major-arc integral on `Q_N = 8N + 1`. -/
noncomputable def umouAsymDyadicMajorArc
    (N : ℕ) (M_maj_N : Finset ℕ) (w1 w2 : ℕ → ℝ) (n : ℕ) : ℝ :=
  M_maj_N.sum (fun r =>
    ((umouDyadicCircleGenSum N w1 r * umouDyadicCircleGenSum N w2 r *
      umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ)))).re) / (8 * N + 1 : ℝ))

/-- General asymmetric dyadic minor-arc integral on `Q_N = 8N + 1`. -/
noncomputable def umouAsymDyadicMinorArc
    (N : ℕ) (M_maj_N : Finset ℕ) (w1 w2 : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((Finset.range (8 * N + 1)) \ M_maj_N).sum (fun r =>
    ((umouDyadicCircleGenSum N w1 r * umouDyadicCircleGenSum N w2 r *
      umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ)))).re) / (8 * N + 1 : ℝ))

/-- Exact asymmetric dyadic Fourier split:
    `umouAsymDyadicMajorArc + umouAsymDyadicMinorArc = umouAsymBinaryShiftCorrelation` for `n ≤ N`. -/
theorem umou_asym_dyadic_major_plus_minor_eq_correlation
    (N n : ℕ) (M_maj_N : Finset ℕ) (w1 w2 : ℕ → ℝ)
    (h_sub : M_maj_N ⊆ Finset.range (8 * N + 1)) (hn : n ≤ N) :
    umouAsymDyadicMajorArc N M_maj_N w1 w2 n +
      umouAsymDyadicMinorArc N M_maj_N w1 w2 n =
    umouAsymBinaryShiftCorrelation N w1 w2 n := by
  set f_int : ℕ → ℝ := fun r =>
    ((umouDyadicCircleGenSum N w1 r * umouDyadicCircleGenSum N w2 r *
      umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ)))).re) / (8 * N + 1 : ℝ)
  have h_part :
      umouAsymDyadicMajorArc N M_maj_N w1 w2 n +
        umouAsymDyadicMinorArc N M_maj_N w1 w2 n =
      (Finset.range (8 * N + 1)).sum f_int := by
    unfold umouAsymDyadicMajorArc umouAsymDyadicMinorArc
    have hs := Finset.sum_sdiff h_sub (f := f_int)
    dsimp [f_int] at hs
    linarith
  rw [h_part]
  set Q : ℕ := 8 * N + 1
  have hQ_pos : 0 < Q := by dsimp [Q]; omega
  have hQ_r_pos : (0 : ℝ) < (8 * N + 1 : ℝ) := by positivity
  have h_complex :
      (Finset.range Q).sum (fun r =>
        umouDyadicCircleGenSum N w1 r * umouDyadicCircleGenSum N w2 r *
          umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ)))) =
      (Q : ℂ) * ((umouAsymBinaryShiftCorrelation N w1 w2 n : ℝ) : ℂ) := by
    have h_exp :
        ∀ r : ℕ,
          umouDyadicCircleGenSum N w1 r * umouDyadicCircleGenSum N w2 r *
            umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ))) =
          (Finset.range (2 * N + 1)).sum (fun k1 =>
            (Finset.range (2 * N + 1)).sum (fun k2 =>
              (w1 k1 : ℂ) * (w2 k2 : ℂ) *
                umouCircleChar Q ((r : ℤ) * ((k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ))))) := by
      intro r
      unfold umouDyadicCircleGenSum
      rw [Finset.sum_mul, Finset.sum_mul]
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
        dsimp [Q]
        rw [← umouCircleChar_add, ← umouCircleChar_add]
        congr 1
        ring
      calc
        ((w1 k1 : ℂ) * umouCircleChar (8 * N + 1) ((r : ℤ) * (k1 : ℤ))) *
          ((w2 k2 : ℂ) * umouCircleChar (8 * N + 1) ((r : ℤ) * (k2 : ℤ))) *
          umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ)))
          = (w1 k1 : ℂ) * (w2 k2 : ℂ) *
              (umouCircleChar (8 * N + 1) ((r : ℤ) * (k1 : ℤ)) *
                umouCircleChar (8 * N + 1) ((r : ℤ) * (k2 : ℤ)) *
                umouCircleChar (8 * N + 1) (-((r : ℤ) * (2 * n : ℤ)))) := by ring
        _ = (w1 k1 : ℂ) * (w2 k2 : ℂ) *
              umouCircleChar Q ((r : ℤ) * ((k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ))) := by rw [h_ch]
    trans (Finset.range Q).sum (fun r =>
      (Finset.range (2 * N + 1)).sum (fun k1 =>
        (Finset.range (2 * N + 1)).sum (fun k2 =>
          (w1 k1 : ℂ) * (w2 k2 : ℂ) *
            umouCircleChar Q ((r : ℤ) * ((k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ))))))
    · apply Finset.sum_congr rfl; intro r _hr; exact h_exp r
    rw [Finset.sum_comm]
    trans (Finset.range (2 * N + 1)).sum (fun k1 =>
      (Q : ℂ) * ((if k1 ≤ 2 * n then w1 k1 * w2 (2 * n - k1) else 0 : ℝ) : ℂ))
    · apply Finset.sum_congr rfl
      intro k1 hk1
      have hk1_lt : k1 < 2 * N + 1 := Finset.mem_range.mp hk1
      rw [Finset.sum_comm]
      trans (Finset.range (2 * N + 1)).sum (fun k2 =>
        if k1 + k2 = 2 * n then (w1 k1 : ℂ) * (w2 k2 : ℂ) * (Q : ℂ) else 0)
      · apply Finset.sum_congr rfl
        intro k2 hk2
        have hk2_lt : k2 < 2 * N + 1 := Finset.mem_range.mp hk2
        rw [← Finset.mul_sum]
        have h_abs : |(k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ)| < (Q : ℤ) := by
          dsimp [Q]; rw [abs_lt]; omega
        rw [umou_circle_char_orthogonality Q ((k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ)) hQ_pos h_abs]
        split_ifs with hz h_eq
        · rfl
        · exfalso; omega
        · exfalso; omega
        · simp
      · by_cases hk1_le : k1 ≤ 2 * n
        · have h_in : 2 * n - k1 ∈ Finset.range (2 * N + 1) :=
            Finset.mem_range.mpr (by omega)
          have h_cond_eq :
              ∀ k2 : ℕ,
                (if k1 + k2 = 2 * n then (w1 k1 : ℂ) * (w2 k2 : ℂ) * (Q : ℂ) else 0) =
                (if k2 = 2 * n - k1 then (w1 k1 : ℂ) * (w2 k2 : ℂ) * (Q : ℂ) else 0) := by
            intro k2
            split_ifs with h1 h2 h2
            · rfl
            · exfalso; omega
            · exfalso; omega
            · rfl
          simp_rw [h_cond_eq]
          rw [Finset.sum_ite_eq' (Finset.range (2 * N + 1)) (2 * n - k1)]
          simp only [h_in, hk1_le, ↓reduceIte]
          push_cast
          ring
        · have h_zero :
              (Finset.range (2 * N + 1)).sum (fun k2 =>
                if k1 + k2 = 2 * n then (w1 k1 : ℂ) * (w2 k2 : ℂ) * (Q : ℂ) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro k2 _hk2
            have hne : k1 + k2 ≠ 2 * n := by omega
            simp [hne]
          rw [h_zero]
          simp [hk1_le]
    · unfold umouAsymBinaryShiftCorrelation
      rw [← Finset.mul_sum]
      push_cast
      ring
  have h_re := congrArg Complex.re h_complex
  dsimp [Q] at h_re
  rw [Complex.re_sum] at h_re
  have h_rhs_re :
      (((8 * N + 1 : ℕ) : ℂ) * ((umouAsymBinaryShiftCorrelation N w1 w2 n : ℝ) : ℂ)).re =
        (8 * N + 1 : ℝ) * umouAsymBinaryShiftCorrelation N w1 w2 n := by
    have hc : (((8 * N + 1 : ℕ) : ℂ)) = ((8 * N + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h_rhs_re] at h_re
  dsimp [Q, f_int]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, h_re]
  field_simp [ne_of_gt hQ_r_pos]

/-- Exact cardinality equality `|A'| = |V_z*|`. -/
theorem umou_reflected_survivor_image_card_eq (n z : ℕ) :
    (umouReflectedSurvivorImage n z).card = (umouTrimmedPreSiftedLowPrimes n z).card := by
  unfold umouReflectedSurvivorImage
  apply Finset.card_image_of_injOn
  intro p1 hp1 p2 hp2 heq
  have h1 : p1 ≤ n - 1 :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1).2
  have h2 : p2 ≤ n - 1 :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1).2
  dsimp only at heq
  omega

/-- Theorem BM64.1 (`umou_bilateral_reflected_presifting_zero_loss_identity`):
    **Bilateral Reflected Pre-Sifting Zero-Loss Identity**:
    For EVERY `n z : ℕ`, setting `V_z* := umouTrimmedPreSiftedLowPrimes n z`,
    `A' := umouReflectedSurvivorImage n z`, and `B := umouBilaterallyPreSiftedSemiprimes n z`:
    (1) `umouAsymBinaryShiftCorrelation n (umouTrimmedLowSurvivorWeight n z) (umouUnilateralWindowSemiprimeWeight n z) n = umouAsymBinaryShiftCorrelation n (umouTrimmedLowSurvivorWeight n z) (umouBilateralSemiprimeIndicator n z) n`;
    (2) `umouAsymBinaryShiftCorrelation n (umouTrimmedLowSurvivorWeight n z) (umouBilateralSemiprimeIndicator n z) n = ((A' ∩ B).card : ℝ)`;
    (3) `((A' ∩ B).card : ℝ) = ((V_z*.filter (fun p => umouBigOmega (2 * n - p) = 2)).card : ℝ)`! -/
theorem umou_bilateral_reflected_presifting_zero_loss_identity (n z : ℕ) :
    let Vz_star := umouTrimmedPreSiftedLowPrimes n z
    let A_prime := umouReflectedSurvivorImage n z
    let B := umouBilaterallyPreSiftedSemiprimes n z
    umouAsymBinaryShiftCorrelation n
        (umouTrimmedLowSurvivorWeight n z)
        (umouUnilateralWindowSemiprimeWeight n z) n =
      umouAsymBinaryShiftCorrelation n
        (umouTrimmedLowSurvivorWeight n z)
        (umouBilateralSemiprimeIndicator n z) n ∧
    umouAsymBinaryShiftCorrelation n
        (umouTrimmedLowSurvivorWeight n z)
        (umouBilateralSemiprimeIndicator n z) n =
      ((A_prime ∩ B).card : ℝ) ∧
    ((A_prime ∩ B).card : ℝ) =
      ((Vz_star.filter (fun p => umouBigOmega (2 * n - p) = 2)).card : ℝ) := by
  dsimp only
  set Vz_star := umouTrimmedPreSiftedLowPrimes n z
  set A_prime := umouReflectedSurvivorImage n z
  set B := umouBilaterallyPreSiftedSemiprimes n z
  have h_auto_bilat :
      ∀ p ∈ Vz_star,
        ((2 * n - p ∈ Finset.Ioo n (2 * n) ∧
          umouBigOmega (2 * n - p) = 2 ∧
          (∀ q ∈ Finset.Icc 2 z, Nat.Prime q → ¬ (q ∣ (2 * n - p)))) ↔
          umouBigOmega (2 * n - p) = 2) ∧
        ((2 * n - p) ∈ B ↔ umouBigOmega (2 * n - p) = 2) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_vz, hz_lt_p⟩
    rcases Finset.mem_filter.mp hp_vz with ⟨hp_icc, hp_pr, h_sift⟩
    rcases Finset.mem_Icc.mp hp_icc with ⟨_hp2, hp_hi⟩
    have hm_ioo_uni : 2 * n - p ∈ Finset.Ioo n (2 * n) :=
      Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    have hm_ioo_bi : 2 * n - p ∈ Finset.Ioo n (2 * n - z) :=
      Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    have h_refl_eq : 2 * n - (2 * n - p) = p := by omega
    have h_p_sift : ∀ r ∈ Finset.Icc 2 z, Nat.Prime r → ¬ (r ∣ (2 * n - (2 * n - p))) := by
      rw [h_refl_eq]
      intro r hr hr_pr hr_dvd_p
      have h_eq : r = p := (Nat.prime_dvd_prime_iff_eq hr_pr hp_pr).mp hr_dvd_p
      have hrz : r ≤ z := (Finset.mem_Icc.mp hr).2
      omega
    constructor
    · exact ⟨fun h => h.2.1, fun hom2 => ⟨hm_ioo_uni, hom2, h_sift⟩⟩
    · unfold B umouBilaterallyPreSiftedSemiprimes
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2.1, fun hom2 => ⟨hm_ioo_bi, hom2, h_sift, h_p_sift⟩⟩
  have h_corr_eq :
      umouAsymBinaryShiftCorrelation n
          (umouTrimmedLowSurvivorWeight n z)
          (umouUnilateralWindowSemiprimeWeight n z) n =
        umouAsymBinaryShiftCorrelation n
          (umouTrimmedLowSurvivorWeight n z)
          (umouBilateralSemiprimeIndicator n z) n := by
    unfold umouAsymBinaryShiftCorrelation umouTrimmedLowSurvivorWeight
      umouUnilateralWindowSemiprimeWeight umouBilateralSemiprimeIndicator
    apply Finset.sum_congr rfl
    intro k _hk
    by_cases hk_le : k ≤ 2 * n
    · simp only [hk_le, ↓reduceIte]
      by_cases hk_in : k ∈ Vz_star
      · have hk_raw : k ∈ umouTrimmedPreSiftedLowPrimes n z := hk_in
        have h1 := (h_auto_bilat k hk_in).1
        have h2 := (h_auto_bilat k hk_in).2
        have h_iff := h1.trans h2.symm
        simp only [hk_raw, ↓reduceIte, one_mul]
        by_cases hm_b : 2 * n - k ∈ umouBilaterallyPreSiftedSemiprimes n z
        · have hm_u := h_iff.mpr hm_b
          simp only [hm_b, ↓reduceIte]
          split_ifs
          rfl
        · have hm_u := fun hu => hm_b (h_iff.mp hu)
          simp only [hm_b, ↓reduceIte]
          split_ifs with hu
          · exact False.elim (hm_u hu)
          · rfl
      · change (if k ∈ Vz_star then (1 : ℝ) else 0) * _ =
               (if k ∈ Vz_star then (1 : ℝ) else 0) * _
        simp [hk_in]
    · simp [hk_le]
  have h_img_inter :
      (Vz_star.filter (fun p => umouBigOmega (2 * n - p) = 2)).image (fun p => 2 * n - p) =
        A_prime ∩ B := by
    ext m
    simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨hp_vz, hom2⟩, rfl⟩
      refine ⟨?_, (h_auto_bilat p hp_vz).2.mpr hom2⟩
      unfold A_prime umouReflectedSurvivorImage
      exact Finset.mem_image.mpr ⟨p, hp_vz, rfl⟩
    · rintro ⟨hm_A, hm_B⟩
      unfold A_prime umouReflectedSurvivorImage at hm_A
      rcases Finset.mem_image.mp hm_A with ⟨p, hp_vz, rfl⟩
      exact ⟨p, ⟨hp_vz, (h_auto_bilat p hp_vz).2.mp hm_B⟩, rfl⟩
  have h_card_inter :
      (A_prime ∩ B).card = (Vz_star.filter (fun p => umouBigOmega (2 * n - p) = 2)).card := by
    rw [← h_img_inter]
    apply Finset.card_image_of_injOn
    intro p1 hp1 p2 hp2 heq
    have h1 : p1 ≤ n - 1 :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1).1).2
    have h2 : p2 ≤ n - 1 :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1).1).2
    dsimp only at heq
    omega
  have h_eval_bilat :
      umouAsymBinaryShiftCorrelation n
          (umouTrimmedLowSurvivorWeight n z)
          (umouBilateralSemiprimeIndicator n z) n =
        ((Vz_star.filter (fun p => umouBigOmega (2 * n - p) = 2)).card : ℝ) := by
    unfold umouAsymBinaryShiftCorrelation umouTrimmedLowSurvivorWeight umouBilateralSemiprimeIndicator
    have h_vz_sub : Vz_star ⊆ Finset.range (2 * n + 1) := by
      intro p hp
      have hp_hi : p ≤ n - 1 :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
      exact Finset.mem_range.mpr (by omega)
    have h_term :
        ∀ k ∈ Finset.range (2 * n + 1),
          (if k ≤ 2 * n then
            (if k ∈ Vz_star then (1 : ℝ) else 0) * (if 2 * n - k ∈ B then (1 : ℝ) else 0)
           else 0) =
          (if k ∈ Vz_star.filter (fun p => umouBigOmega (2 * n - p) = 2) then (1 : ℝ) else 0) := by
      intro k hk
      have hk_le : k ≤ 2 * n := by have := Finset.mem_range.mp hk; omega
      simp only [hk_le, ↓reduceIte, Finset.mem_filter]
      by_cases hk_vz : k ∈ Vz_star
      · have h_iff := (h_auto_bilat k hk_vz).2
        by_cases hom2 : umouBigOmega (2 * n - k) = 2
        · have hmb : 2 * n - k ∈ B := h_iff.mpr hom2
          simp [hk_vz, hom2, hmb]
        · have hmb : 2 * n - k ∉ B := fun hb => hom2 (h_iff.mp hb)
          simp [hk_vz, hom2, hmb]
      · simp [hk_vz]
    change (Finset.range (2 * n + 1)).sum (fun k =>
        if k ≤ 2 * n then
          (if k ∈ Vz_star then (1 : ℝ) else 0) * (if 2 * n - k ∈ B then (1 : ℝ) else 0)
        else 0) = _
    rw [Finset.sum_congr rfl h_term, ← Finset.sum_filter]
    have h_filt_eq :
        (Finset.range (2 * n + 1)).filter
          (fun k => k ∈ Vz_star.filter (fun p => umouBigOmega (2 * n - p) = 2)) =
        Vz_star.filter (fun p => umouBigOmega (2 * n - p) = 2) := by
      ext k
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨h_vz_sub h.1, h⟩⟩
    rw [h_filt_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine ⟨h_corr_eq, ?_, by exact_mod_cast h_card_inter⟩
  rw [h_eval_bilat]
  exact_mod_cast h_card_inter.symm

/-! ## Section 2: Shift-Phase `e_{8n+1}(-2nr)` Exact Conjugation & Hilbert Inner-Product Bound (`BM64.2`) -/

/-- Self-contained Lagrange-identity finite Cauchy–Schwarz inequality:
    `(∑_{r ∈ M} x(r) y(r))² ≤ (∑_{r ∈ M} x(r)²) * (∑_{r ∈ M} y(r)²)` for any `M : Finset ℕ`. -/
theorem umou_finset_cauchy_schwarz_sq (M : Finset ℕ) (x y : ℕ → ℝ) :
    (M.sum (fun r => x r * y r)) ^ 2 ≤
      (M.sum (fun r => (x r) ^ 2)) * (M.sum (fun r => (y r) ^ 2)) := by
  have h_nonneg :
      0 ≤ M.sum (fun r1 => M.sum (fun r2 => (x r1 * y r2 - x r2 * y r1) ^ 2)) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h_lagrange :
      M.sum (fun r1 => M.sum (fun r2 => (x r1 * y r2 - x r2 * y r1) ^ 2)) =
        2 * (M.sum (fun r => (x r) ^ 2)) * (M.sum (fun r => (y r) ^ 2)) -
          2 * ((M.sum (fun r => x r * y r)) ^ 2) := by
    have h_pt :
        ∀ r1 r2 : ℕ,
          (x r1 * y r2 - x r2 * y r1) ^ 2 =
            ((x r1) ^ 2 * (y r2) ^ 2 + (x r2) ^ 2 * (y r1) ^ 2) -
              2 * ((x r1 * y r1) * (x r2 * y r2)) := by
      intro r1 r2; ring
    simp_rw [h_pt]
    rw [Finset.sum_comm]
    have h1 :
        M.sum (fun r2 => M.sum (fun r1 =>
          ((x r1) ^ 2 * (y r2) ^ 2 + (x r2) ^ 2 * (y r1) ^ 2) -
            2 * ((x r1 * y r1) * (x r2 * y r2)))) =
        M.sum (fun r2 =>
          (M.sum (fun r1 => (x r1) ^ 2)) * (y r2) ^ 2 +
          (x r2) ^ 2 * (M.sum (fun r1 => (y r1) ^ 2)) -
          2 * (M.sum (fun r1 => x r1 * y r1)) * (x r2 * y r2)) := by
      apply Finset.sum_congr rfl
      intro r2 _hr2
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      have hm :
          M.sum (fun r1 => 2 * ((x r1 * y r1) * (x r2 * y r2))) =
            2 * (M.sum (fun r1 => x r1 * y r1)) * (x r2 * y r2) := by
        calc
          M.sum (fun r1 => 2 * ((x r1 * y r1) * (x r2 * y r2)))
            = M.sum (fun r1 => (x r1 * y r1) * (2 * (x r2 * y r2))) := by
              apply Finset.sum_congr rfl; intro r1 _; ring
          _ = (M.sum (fun r1 => x r1 * y r1)) * (2 * (x r2 * y r2)) := by
              rw [← Finset.sum_mul]
          _ = 2 * (M.sum (fun r1 => x r1 * y r1)) * (x r2 * y r2) := by ring
      rw [hm]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

/-- Theorem BM64.2 (`umou_shift_phase_conjugation_and_hilbert_inner_product_bound`):
    **Shift-Phase `e_{8n+1}(-2nr)` Exact Conjugation & Hilbert Inner-Product Cauchy–Schwarz Bound**:
    For EVERY `n z : ℕ`:
    (1) **Exact Shift-Phase Conjugation Identity**: For every `r : ℕ`,
        `umouDyadicCircleGenSum n (umouTrimmedLowSurvivorWeight n z) r * umouCircleChar (8 * n + 1) (-((2 * (n : ℤ)) * (r : ℤ))) = starRingEnd ℂ (umouDyadicCircleGenSum n (umouReflectedSurvivorIndicator n z) r)`;
    (2) **Exact Hilbert Inner-Product Real-Part Representation**: For every `M_dyad : Finset ℕ`,
        `umouAsymDyadicMinorArc n M_dyad (umouTrimmedLowSurvivorWeight n z) (umouBilateralSemiprimeIndicator n z) n = ((1 : ℝ) / (8 * n + 1 : ℝ)) * ((Finset.range (8 * n + 1)) \ M_dyad).sum (fun r => (starRingEnd ℂ (umouDyadicCircleGenSum n (umouReflectedSurvivorIndicator n z) r) * umouDyadicCircleGenSum n (umouBilateralSemiprimeIndicator n z) r).re)`;
    (3) **Cauchy–Schwarz + Bessel Hilbert Norm Bound**: For every `M_dyad : Finset ℕ`,
        `|umouAsymDyadicMinorArc n M_dyad (umouTrimmedLowSurvivorWeight n z) (umouBilateralSemiprimeIndicator n z) n| ≤ Real.sqrt (((umouReflectedSurvivorImage n z).card : ℝ) * ((umouBilaterallyPreSiftedSemiprimes n z).card : ℝ))`! -/
theorem umou_shift_phase_conjugation_and_hilbert_inner_product_bound (n z : ℕ) :
    (∀ r : ℕ,
      umouDyadicCircleGenSum n (umouTrimmedLowSurvivorWeight n z) r *
        umouCircleChar (8 * n + 1) (-((2 * (n : ℤ)) * (r : ℤ))) =
      starRingEnd ℂ (umouDyadicCircleGenSum n (umouReflectedSurvivorIndicator n z) r)) ∧
    (∀ M_dyad : Finset ℕ,
      umouAsymDyadicMinorArc n M_dyad
          (umouTrimmedLowSurvivorWeight n z)
          (umouBilateralSemiprimeIndicator n z) n =
        ((1 : ℝ) / (8 * n + 1 : ℝ)) *
          ((Finset.range (8 * n + 1)) \ M_dyad).sum (fun r =>
            (starRingEnd ℂ (umouDyadicCircleGenSum n (umouReflectedSurvivorIndicator n z) r) *
              umouDyadicCircleGenSum n (umouBilateralSemiprimeIndicator n z) r).re)) ∧
    (∀ M_dyad : Finset ℕ,
      |umouAsymDyadicMinorArc n M_dyad
        (umouTrimmedLowSurvivorWeight n z)
        (umouBilateralSemiprimeIndicator n z) n| ≤
      Real.sqrt (((umouReflectedSurvivorImage n z).card : ℝ) *
        ((umouBilaterallyPreSiftedSemiprimes n z).card : ℝ))) := by
  set Vz_star := umouTrimmedPreSiftedLowPrimes n z
  set A_prime := umouReflectedSurvivorImage n z
  set B := umouBilaterallyPreSiftedSemiprimes n z
  have h_vz_sub : Vz_star ⊆ Finset.range (2 * n + 1) := by
    intro p hp
    have hp_hi : p ≤ n - 1 :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
    exact Finset.mem_range.mpr (by omega)
  have h_A_sub : A_prime ⊆ Finset.range (2 * n + 1) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
    have hp_lo : 2 ≤ p :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
    exact Finset.mem_range.mpr (by omega)
  have h_B_sub : B ⊆ Finset.range (2 * n + 1) := by
    intro m hm
    have hm_hi : m < 2 * n - z := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1).2
    exact Finset.mem_range.mpr (by omega)
  have h_ind_gen_sum :
      ∀ (S : Finset ℕ) (_hS : S ⊆ Finset.range (2 * n + 1)) (r : ℕ),
        umouDyadicCircleGenSum n (fun k => if k ∈ S then (1 : ℝ) else 0) r =
          S.sum (fun k => umouCircleChar (8 * n + 1) ((r : ℤ) * (k : ℤ))) := by
    intro S hS r
    unfold umouDyadicCircleGenSum
    have h_pt :
        ∀ k : ℕ,
          (((if k ∈ S then (1 : ℝ) else 0 : ℝ)) : ℂ) *
            umouCircleChar (8 * n + 1) ((r : ℤ) * (k : ℤ)) =
          (if k ∈ S then umouCircleChar (8 * n + 1) ((r : ℤ) * (k : ℤ)) else 0) := by
      intro k
      by_cases hk : k ∈ S <;> simp [hk]
    simp_rw [h_pt, ← Finset.sum_filter]
    have hf : (Finset.range (2 * n + 1)).filter (fun k => k ∈ S) = S := by
      ext k
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
    rw [hf]
  have h_conj_id :
      ∀ r : ℕ,
        umouDyadicCircleGenSum n (umouTrimmedLowSurvivorWeight n z) r *
          umouCircleChar (8 * n + 1) (-((2 * (n : ℤ)) * (r : ℤ))) =
        starRingEnd ℂ (umouDyadicCircleGenSum n (umouReflectedSurvivorIndicator n z) r) := by
    intro r
    have h1 :
        umouDyadicCircleGenSum n (umouTrimmedLowSurvivorWeight n z) r =
          Vz_star.sum (fun p => umouCircleChar (8 * n + 1) ((r : ℤ) * (p : ℤ))) :=
      h_ind_gen_sum Vz_star h_vz_sub r
    have h2 :
        umouDyadicCircleGenSum n (umouReflectedSurvivorIndicator n z) r =
          A_prime.sum (fun m => umouCircleChar (8 * n + 1) ((r : ℤ) * (m : ℤ))) :=
      h_ind_gen_sum A_prime h_A_sub r
    rw [h1, h2, Finset.sum_mul, map_sum]
    have h_inj : Set.InjOn (fun p : ℕ => 2 * n - p) ↑Vz_star := by
      intro p1 hp1 p2 hp2 heq
      have h_1 : p1 ≤ n - 1 :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1).2
      have h_2 : p2 ≤ n - 1 :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1).2
      dsimp only at heq
      omega
    change Vz_star.sum _ = (Vz_star.image (fun p => 2 * n - p)).sum _
    rw [Finset.sum_image h_inj]
    apply Finset.sum_congr rfl
    intro p hp
    have hp_le_2n : p ≤ 2 * n := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
      omega
    rw [← umouCircleChar_add, umouCircleChar_conj]
    congr 1
    have h_sub_z : ((2 * n - p : ℕ) : ℤ) = 2 * (n : ℤ) - (p : ℤ) := by
      have hc := Int.ofNat_sub hp_le_2n
      rw [Nat.cast_mul] at hc
      simpa using hc
    rw [h_sub_z]
    ring
  have h_hilbert_rep :
      ∀ M_dyad : Finset ℕ,
        umouAsymDyadicMinorArc n M_dyad
            (umouTrimmedLowSurvivorWeight n z)
            (umouBilateralSemiprimeIndicator n z) n =
          ((1 : ℝ) / (8 * n + 1 : ℝ)) *
            ((Finset.range (8 * n + 1)) \ M_dyad).sum (fun r =>
              (starRingEnd ℂ (umouDyadicCircleGenSum n (umouReflectedSurvivorIndicator n z) r) *
                umouDyadicCircleGenSum n (umouBilateralSemiprimeIndicator n z) r).re) := by
    intro M_dyad
    unfold umouAsymDyadicMinorArc
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, one_mul, mul_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro r _hr
    have h_reord :
        umouDyadicCircleGenSum n (umouTrimmedLowSurvivorWeight n z) r *
          umouDyadicCircleGenSum n (umouBilateralSemiprimeIndicator n z) r *
          umouCircleChar (8 * n + 1) (-((r : ℤ) * (2 * n : ℤ))) =
        (umouDyadicCircleGenSum n (umouTrimmedLowSurvivorWeight n z) r *
          umouCircleChar (8 * n + 1) (-((2 * (n : ℤ)) * (r : ℤ)))) *
          umouDyadicCircleGenSum n (umouBilateralSemiprimeIndicator n z) r := by
      have he : -((r : ℤ) * (2 * n : ℤ)) = -((2 * (n : ℤ)) * (r : ℤ)) := by ring
      rw [he]
      ring
    rw [h_reord, h_conj_id r]
  refine ⟨h_conj_id, h_hilbert_rep, ?_⟩
  intro M_dyad
  rw [h_hilbert_rep M_dyad]
  set M_min : Finset ℕ := (Finset.range (8 * n + 1)) \ M_dyad
  set SA : ℕ → ℂ := umouDyadicCircleGenSum n (umouReflectedSurvivorIndicator n z)
  set SB : ℕ → ℂ := umouDyadicCircleGenSum n (umouBilateralSemiprimeIndicator n z)
  have h_l2_card :
      ∀ (S : Finset ℕ) (_hS : S ⊆ Finset.range (2 * n + 1)),
        (Finset.range (2 * n + 1)).sum (fun k => ((if k ∈ S then (1 : ℝ) else 0) ^ 2)) =
          (S.card : ℝ) := by
    intro S hS
    have h_sq : ∀ k : ℕ, (if k ∈ S then (1 : ℝ) else 0) ^ 2 = (if k ∈ S then (1 : ℝ) else 0) := by
      intro k; by_cases hk : k ∈ S <;> simp [hk]
    simp_rw [h_sq, ← Finset.sum_filter]
    have hf : (Finset.range (2 * n + 1)).filter (fun k => k ∈ S) = S := by
      ext k; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
    rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h_bessel_A :
      ((1 : ℝ) / (8 * n + 1 : ℝ)) * M_min.sum (fun r => ‖SA r‖ ^ 2) ≤ (A_prime.card : ℝ) := by
    calc
      ((1 : ℝ) / (8 * n + 1 : ℝ)) * M_min.sum (fun r => ‖SA r‖ ^ 2)
        ≤ ((1 : ℝ) / (8 * n + 1 : ℝ)) *
            (Finset.range (8 * n + 1)).sum (fun r => ‖SA r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _))
            (by positivity)
      _ = (Finset.range (2 * n + 1)).sum (fun k => (umouReflectedSurvivorIndicator n z k) ^ 2) :=
          umou_dyadic_circle_parseval n (umouReflectedSurvivorIndicator n z)
      _ = (A_prime.card : ℝ) := h_l2_card A_prime h_A_sub
  have h_bessel_B :
      ((1 : ℝ) / (8 * n + 1 : ℝ)) * M_min.sum (fun r => ‖SB r‖ ^ 2) ≤ (B.card : ℝ) := by
    calc
      ((1 : ℝ) / (8 * n + 1 : ℝ)) * M_min.sum (fun r => ‖SB r‖ ^ 2)
        ≤ ((1 : ℝ) / (8 * n + 1 : ℝ)) *
            (Finset.range (8 * n + 1)).sum (fun r => ‖SB r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _))
            (by positivity)
      _ = (Finset.range (2 * n + 1)).sum (fun k => (umouBilateralSemiprimeIndicator n z k) ^ 2) :=
          umou_dyadic_circle_parseval n (umouBilateralSemiprimeIndicator n z)
      _ = (B.card : ℝ) := h_l2_card B h_B_sub
  have h_abs_le :
      |((1 : ℝ) / (8 * n + 1 : ℝ)) *
          M_min.sum (fun r => (starRingEnd ℂ (SA r) * SB r).re)| ≤
        ((1 : ℝ) / (8 * n + 1 : ℝ)) * M_min.sum (fun r => ‖SA r‖ * ‖SB r‖) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 : ℝ) / (8 * n + 1 : ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      |M_min.sum (fun r => (starRingEnd ℂ (SA r) * SB r).re)|
        ≤ M_min.sum (fun r => |(starRingEnd ℂ (SA r) * SB r).re|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ M_min.sum (fun r => ‖SA r‖ * ‖SB r‖) := by
          apply Finset.sum_le_sum
          intro r _hr
          calc
            |(starRingEnd ℂ (SA r) * SB r).re|
              ≤ ‖starRingEnd ℂ (SA r) * SB r‖ := Complex.abs_re_le_norm _
            _ = ‖SA r‖ * ‖SB r‖ := by rw [norm_mul, Complex.norm_conj]
  have h_sq_cs :
      (((1 : ℝ) / (8 * n + 1 : ℝ)) * M_min.sum (fun r => ‖SA r‖ * ‖SB r‖)) ^ 2 ≤
        (A_prime.card : ℝ) * (B.card : ℝ) := by
    have hcs := umou_finset_cauchy_schwarz_sq M_min (fun r => ‖SA r‖) (fun r => ‖SB r‖)
    calc
      (((1 : ℝ) / (8 * n + 1 : ℝ)) * M_min.sum (fun r => ‖SA r‖ * ‖SB r‖)) ^ 2
        = (((1 : ℝ) / (8 * n + 1 : ℝ)) ^ 2) * ((M_min.sum (fun r => ‖SA r‖ * ‖SB r‖)) ^ 2) :=
          mul_pow _ _ 2
      _ ≤ (((1 : ℝ) / (8 * n + 1 : ℝ)) ^ 2) *
            ((M_min.sum (fun r => ‖SA r‖ ^ 2)) * (M_min.sum (fun r => ‖SB r‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (((1 : ℝ) / (8 * n + 1 : ℝ)) * M_min.sum (fun r => ‖SA r‖ ^ 2)) *
          (((1 : ℝ) / (8 * n + 1 : ℝ)) * M_min.sum (fun r => ‖SB r‖ ^ 2)) := by ring
      _ ≤ (A_prime.card : ℝ) * (B.card : ℝ) :=
          mul_le_mul h_bessel_A h_bessel_B
            (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
            (Nat.cast_nonneg _)
  exact le_trans h_abs_le (Real.le_sqrt_of_sq_le h_sq_cs)

/-! ## Section 3: Hilbert Norm Squeeze Strong Goldbach Criterion (`BM64.3`) -/

/-- Exact prime-pair property of every element `m ∈ A' \ B` when `z = umouIntCbrt (2 * n)`:
    every `m ∈ umouReflectedSurvivorImage n z \ umouBilaterallyPreSiftedSemiprimes n z` is prime
    and satisfies `Nat.Prime (2 * n - m) ∧ (2 * n - m) + m = 2 * n`! -/
theorem umou_reflected_sdiff_bilateral_semiprimes_all_goldbach_primes (n : ℕ) :
    let z := umouIntCbrt (2 * n)
    let A_prime := umouReflectedSurvivorImage n z
    let B := umouBilaterallyPreSiftedSemiprimes n z
    ∀ m ∈ A_prime \ B,
      Nat.Prime m ∧ Nat.Prime (2 * n - m) ∧ (2 * n - m) + m = 2 * n := by
  dsimp only
  set z := umouIntCbrt (2 * n)
  set A_prime := umouReflectedSurvivorImage n z
  set B := umouBilaterallyPreSiftedSemiprimes n z
  intro m hm_sdiff
  rcases Finset.mem_sdiff.mp hm_sdiff with ⟨hm_A, hm_not_B⟩
  rcases Finset.mem_image.mp hm_A with ⟨p, hp_vzs, rfl⟩
  rcases Finset.mem_filter.mp hp_vzs with ⟨hp_vz, hz_lt_p⟩
  rcases Finset.mem_filter.mp hp_vz with ⟨hp_icc, hp_pr, h_sift⟩
  rcases Finset.mem_Icc.mp hp_icc with ⟨_hp2, hp_hi⟩
  have h_refl_p : 2 * n - (2 * n - p) = p := by omega
  have h_dich := (umou_cube_root_presifted_exact_prime_or_pinched_semiprime_dichotomy n p hp_vz).2
  rcases h_dich with hm_pr | ⟨hom2, _⟩
  · refine ⟨hm_pr, ?_, by omega⟩
    rwa [h_refl_p]
  · exfalso
    apply hm_not_B
    unfold B umouBilaterallyPreSiftedSemiprimes
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hom2, h_sift, ?_⟩
    rw [h_refl_p]
    intro r hr hr_pr hr_dvd_p
    have h_eq : r = p := (Nat.prime_dvd_prime_iff_eq hr_pr hp_pr).mp hr_dvd_p
    have hrz : r ≤ z := (Finset.mem_Icc.mp hr).2
    omega

/-- Theorem BM64.3 (`umou_bilateral_hilbert_norm_squeeze_goldbach_criterion`):
    **Hilbert Norm Squeeze Strong Goldbach Criterion**:
    For EVERY `n : ℕ`, setting `z := umouIntCbrt (2 * n)`, `A' := umouReflectedSurvivorImage n z`,
    and `B := umouBilaterallyPreSiftedSemiprimes n z`:
    (1) **Hilbert Intersection Upper Bound**:
        `((A' ∩ B).card : ℝ) ≤ Real.sqrt ((A'.card : ℝ) * (B.card : ℝ))`;
    (2) **Exact Ratio Equivalence**:
        `B.card < A'.card ↔ (0 < A'.card ∧ Real.sqrt ((B.card : ℝ) / (A'.card : ℝ)) < 1)`;
    (3) **Strict Squeeze & Strong Goldbach Certification**:
        Whenever `B.card < A'.card`:
        - `Real.sqrt ((A'.card : ℝ) * (B.card : ℝ)) < (A'.card : ℝ)`;
        - `(A' \ B).Nonempty`;
        - `∀ m ∈ A' \ B, Nat.Prime m ∧ Nat.Prime (2 * n - m) ∧ (2 * n - m) + m = 2 * n`;
        - `0 < umouR2 n ∧ UmouStrongGoldbachAt n`! -/
theorem umou_bilateral_hilbert_norm_squeeze_goldbach_criterion (n : ℕ) :
    let z := umouIntCbrt (2 * n)
    let A_prime := umouReflectedSurvivorImage n z
    let B := umouBilaterallyPreSiftedSemiprimes n z
    (((A_prime ∩ B).card : ℝ) ≤ Real.sqrt ((A_prime.card : ℝ) * (B.card : ℝ))) ∧
    (B.card < A_prime.card ↔
      (0 < A_prime.card ∧ Real.sqrt ((B.card : ℝ) / (A_prime.card : ℝ)) < 1)) ∧
    (B.card < A_prime.card →
      Real.sqrt ((A_prime.card : ℝ) * (B.card : ℝ)) < (A_prime.card : ℝ) ∧
      (A_prime \ B).Nonempty ∧
      (∀ m ∈ A_prime \ B,
        Nat.Prime m ∧ Nat.Prime (2 * n - m) ∧ (2 * n - m) + m = 2 * n) ∧
      0 < umouR2 n ∧
      UmouStrongGoldbachAt n) := by
  dsimp only
  set z := umouIntCbrt (2 * n)
  set A_prime := umouReflectedSurvivorImage n z
  set B := umouBilaterallyPreSiftedSemiprimes n z
  have h_full_split :=
    umou_asym_dyadic_major_plus_minor_eq_correlation n n (∅ : Finset ℕ)
      (umouTrimmedLowSurvivorWeight n z) (umouBilateralSemiprimeIndicator n z)
      (Finset.empty_subset _) (le_refl n)
  have h_maj_emp :
      umouAsymDyadicMajorArc n (∅ : Finset ℕ)
        (umouTrimmedLowSurvivorWeight n z) (umouBilateralSemiprimeIndicator n z) n = 0 := by
    unfold umouAsymDyadicMajorArc; simp
  rw [h_maj_emp, zero_add] at h_full_split
  have h_inter_eq := (umou_bilateral_reflected_presifting_zero_loss_identity n z).2.1
  have h_hilb_emp := (umou_shift_phase_conjugation_and_hilbert_inner_product_bound n z).2.2 ∅
  rw [h_full_split, h_inter_eq] at h_hilb_emp
  have h_card_nn : (0 : ℝ) ≤ ((A_prime ∩ B).card : ℝ) := Nat.cast_nonneg _
  rw [abs_of_nonneg h_card_nn] at h_hilb_emp
  have h_ratio_iff :
      B.card < A_prime.card ↔
        (0 < A_prime.card ∧ Real.sqrt ((B.card : ℝ) / (A_prime.card : ℝ)) < 1) := by
    constructor
    · intro hlt
      have hA_pos : 0 < A_prime.card := by omega
      have hA_pos_r : (0 : ℝ) < (A_prime.card : ℝ) := by exact_mod_cast hA_pos
      have h_div_lt1 : (B.card : ℝ) / (A_prime.card : ℝ) < 1 :=
        (div_lt_one hA_pos_r).mpr (by exact_mod_cast hlt)
      have h_sqrt_lt1 : Real.sqrt ((B.card : ℝ) / (A_prime.card : ℝ)) < 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (div_nonneg (Nat.cast_nonneg _) (le_of_lt hA_pos_r)) h_div_lt1
      exact ⟨hA_pos, h_sqrt_lt1⟩
    · rintro ⟨hA_pos, h_sqrt_lt1⟩
      have hA_pos_r : (0 : ℝ) < (A_prime.card : ℝ) := by exact_mod_cast hA_pos
      by_contra h_ge
      have hAB_ge : (A_prime.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast (le_of_not_gt h_ge)
      have h_div_ge1 : (1 : ℝ) ≤ (B.card : ℝ) / (A_prime.card : ℝ) :=
        (one_le_div hA_pos_r).mpr hAB_ge
      have h_sqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((B.card : ℝ) / (A_prime.card : ℝ)) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt h_div_ge1
      linarith
  refine ⟨h_hilb_emp, h_ratio_iff, ?_⟩
  intro hlt
  have hA_pos : 0 < A_prime.card := by omega
  have hA_pos_r : (0 : ℝ) < (A_prime.card : ℝ) := by exact_mod_cast hA_pos
  have h_prod_lt : (A_prime.card : ℝ) * (B.card : ℝ) < (A_prime.card : ℝ) ^ 2 := by
    rw [sq]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hlt) hA_pos_r
  have h_sqrt_lt_A :
      Real.sqrt ((A_prime.card : ℝ) * (B.card : ℝ)) < (A_prime.card : ℝ) := by
    have h_eq : Real.sqrt ((A_prime.card : ℝ) ^ 2) = (A_prime.card : ℝ) :=
      Real.sqrt_sq (le_of_lt hA_pos_r)
    conv_rhs => rw [← h_eq]
    exact Real.sqrt_lt_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h_prod_lt
  have h_inter_lt_A : ((A_prime ∩ B).card : ℝ) < (A_prime.card : ℝ) :=
    lt_of_le_of_lt h_hilb_emp h_sqrt_lt_A
  have h_inter_lt_nat : (A_prime ∩ B).card < A_prime.card := by exact_mod_cast h_inter_lt_A
  have h_sdiff_add : (A_prime \ B).card + (A_prime ∩ B).card = A_prime.card :=
    Finset.card_sdiff_add_card_inter A_prime B
  have h_sdiff_pos : 0 < (A_prime \ B).card := by omega
  have h_nonemp : (A_prime \ B).Nonempty := Finset.card_pos.mp h_sdiff_pos
  have h_all_pr := umou_reflected_sdiff_bilateral_semiprimes_all_goldbach_primes n
  rcases h_nonemp with ⟨m, hm⟩
  obtain ⟨hm_pr, h2nm_pr, h_sum⟩ := h_all_pr m hm
  have h_sg : UmouStrongGoldbachAt n := ⟨2 * n - m, m, h2nm_pr, hm_pr, h_sum⟩
  exact ⟨h_sqrt_lt_A, ⟨m, hm⟩, h_all_pr, (umou_r2_pos_iff_strong_goldbach n).mpr h_sg, h_sg⟩

/-! ## Section 4: `2n = 200, z = 5` Kernel Benchmark & 3-in-1 Clean-Room Audit Hardening (`BM64.4`) -/

/-- Theorem BM64.4 (`umou_benchmark_200_and_three_in_one_clean_room_audit_hardening`):
    **`2n = 200, z = 5` Kernel Benchmark & Consolidated 3-in-1 Clean-Room Audit Hardening Theorem**:
    (1) **Exact `2n = 200` (`n = 100`) Bilateral Hilbert Benchmark**:
        `umouIntCbrt 200 = 5`, `|A'| = 11`, `|B| = 4`, `|A' ∩ B| = 4`, `|A' \ B| = 7`,
        `Real.sqrt ((4 : ℝ) / 11) < 6031 / 10000 < 1`, and `0 < umouR2 100 ∧ UmouStrongGoldbachAt 100`;
    (2) **Consolidated 3-in-1 Clean-Room Audit Hardening**:
        - Audit §4 (`_DyadicCheck.lean`): `8 * N + 1 < 4 * (umouCanonicalDyadicMinorArcSet P_cut N_Dir N).card`;
        - Audit §6.3 (`q₁ ≥ 17` corner shared factor): `17 ≤ q₁ ∧ q₁ / gcd(q₁, 2n) ∈ {1, 3, 5, 15} → 1 < gcd(q₁, 2n)`;
        - Audit §3 (4-term error non-negativity): `0 ≤ etaArchWin ∧ 0 ≤ etaTail ∧ 0 ≤ epsBDH ∧ 0 ≤ epsMinor ∧ sum ≤ 31 / 128`
          confines every error term individually to `[0, 31 / 128]`. -/
theorem umou_benchmark_200_and_three_in_one_clean_room_audit_hardening :
    (umouIntCbrt 200 = 5 ∧
     (umouReflectedSurvivorImage 100 5).card = 11 ∧
     (umouBilaterallyPreSiftedSemiprimes 100 5).card = 4 ∧
     (umouReflectedSurvivorImage 100 5 ∩ umouBilaterallyPreSiftedSemiprimes 100 5).card = 4 ∧
     (umouReflectedSurvivorImage 100 5 \ umouBilaterallyPreSiftedSemiprimes 100 5).card = 7 ∧
     Real.sqrt (((umouBilaterallyPreSiftedSemiprimes 100 5).card : ℝ) /
       ((umouReflectedSurvivorImage 100 5).card : ℝ)) < (6031 / 10000 : ℝ) ∧
     0 < umouR2 100 ∧ UmouStrongGoldbachAt 100) ∧
    (∀ (P_cut N_Dir : ℕ → ℕ) (N : ℕ),
      1 ≤ P_cut N → 4 * P_cut N ≤ N_Dir N → 4 * ((P_cut N) ^ 2) < 8 * N + 1 →
      8 * N + 1 < 4 * (umouCanonicalDyadicMinorArcSet P_cut N_Dir N).card) ∧
    (∀ (n q1 : ℕ), 17 ≤ q1 →
      q1 / Nat.gcd q1 (2 * n) ∈ ({1, 3, 5, 15} : Finset ℕ) →
      1 < Nat.gcd q1 (2 * n)) ∧
    (∀ (etaArchWin etaTail epsBDH epsMinor : ℝ),
      0 ≤ etaArchWin → 0 ≤ etaTail → 0 ≤ epsBDH → 0 ≤ epsMinor →
      etaArchWin + etaTail + epsBDH + epsMinor ≤ (31 / 128 : ℝ) →
      etaArchWin ≤ (31 / 128 : ℝ) ∧ etaTail ≤ (31 / 128 : ℝ) ∧
      epsBDH ≤ (31 / 128 : ℝ) ∧ epsMinor ≤ (31 / 128 : ℝ)) := by
  have hz200 : umouIntCbrt 200 = 5 := by
    obtain ⟨hlo, hhi⟩ := umou_int_cbrt_spec 200
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle5 : umouIntCbrt 200 + 1 ≤ 5 := by omega
      have hc : (umouIntCbrt 200 + 1) ^ 3 ≤ 5 ^ 3 := Nat.pow_le_pow_left hle5 3
      omega
    · have hge6 : 6 ≤ umouIntCbrt 200 := by omega
      have hc : 6 ^ 3 ≤ (umouIntCbrt 200) ^ 3 := Nat.pow_le_pow_left hge6 3
      omega
  -- Shallow-recursion explicit enumeration of `A'` and `B` at `n = 100, z = 5` (zero `maxRecDepth` tweak!)
  have hA_set :
      umouReflectedSurvivorImage 100 5 =
        ({103, 121, 127, 133, 139, 157, 163, 169, 181, 187, 193} : Finset ℕ) := by
    decide
  have h_sift_5_iff :
      ∀ x : ℕ,
        (∀ q ∈ Finset.Icc 2 5, Nat.Prime q → ¬ (q ∣ x)) ↔
          (x % 2 ≠ 0 ∧ x % 3 ≠ 0 ∧ x % 5 ≠ 0) := by
    intro x
    have h_icc5 : Finset.Icc 2 5 = ({2, 3, 4, 5} : Finset ℕ) := by decide
    rw [h_icc5]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro h2; exact h 2 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h2)
      · intro h3; exact h 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h3)
      · intro h5; exact h 5 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h5)
    · rintro ⟨h2, h3, h5⟩ q hq hq_pr h_dvd
      have hmod0 : x % q = 0 := Nat.mod_eq_zero_of_dvd h_dvd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact h2 hmod0
      · exact h3 hmod0
      · exact (by decide : ¬ Nat.Prime 4) hq_pr
      · exact h5 hmod0
  -- For `100 < m < 195 < 14^2 = 196` coprime to `2, 3, 5`, `¬ Nat.Prime m ↔ m % 7 = 0 ∨ m % 11 = 0 ∨ m % 13 = 0`!
  have h_comp_195_iff :
      ∀ m : ℕ, 100 < m → m < 195 → (m % 2 ≠ 0 ∧ m % 3 ≠ 0 ∧ m % 5 ≠ 0) →
        (¬ Nat.Prime m ↔ (m % 7 = 0 ∨ m % 11 = 0 ∨ m % 13 = 0)) := by
    intro m hm100 hm195 ⟨hm2, hm3, hm5⟩
    constructor
    · intro h_not_pr
      set r : ℕ := m.minFac
      have hr_pr : Nat.Prime r := Nat.minFac_prime (by omega)
      have hr_dvd : r ∣ m := Nat.minFac_dvd m
      have hr_sq : r ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) h_not_pr
      have hr_lt14 : r < 14 := by
        by_contra h14
        have : 14 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have hr_ge2 : 2 ≤ r := hr_pr.two_le
      have hrmod0 : m % r = 0 := Nat.mod_eq_zero_of_dvd hr_dvd
      have hr_cases :
          r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
          r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 := by omega
      rcases hr_cases with h | h | h | h | h | h | h | h | h | h | h | h
      · exfalso; rw [h] at hrmod0; exact hm2 hrmod0
      · exfalso; rw [h] at hrmod0; exact hm3 hrmod0
      · exfalso; rw [h] at hr_pr; exact (by decide : ¬ Nat.Prime 4) hr_pr
      · exfalso; rw [h] at hrmod0; exact hm5 hrmod0
      · exfalso; rw [h] at hr_pr; exact (by decide : ¬ Nat.Prime 6) hr_pr
      · rw [h] at hrmod0; exact Or.inl hrmod0
      · exfalso; rw [h] at hr_pr; exact (by decide : ¬ Nat.Prime 8) hr_pr
      · exfalso; rw [h] at hr_pr; exact (by decide : ¬ Nat.Prime 9) hr_pr
      · exfalso; rw [h] at hr_pr; exact (by decide : ¬ Nat.Prime 10) hr_pr
      · rw [h] at hrmod0; exact Or.inr (Or.inl hrmod0)
      · exfalso; rw [h] at hr_pr; exact (by decide : ¬ Nat.Prime 12) hr_pr
      · rw [h] at hrmod0; exact Or.inr (Or.inr hrmod0)
    · intro h_div7_11_13 h_pr
      rcases h_div7_11_13 with h7 | h11 | h13
      · have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) h_pr).mp (Nat.dvd_of_mod_eq_zero h7)
        omega
      · have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) h_pr).mp (Nat.dvd_of_mod_eq_zero h11)
        omega
      · have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) h_pr).mp (Nat.dvd_of_mod_eq_zero h13)
        omega
  have hB_set :
      umouBilaterallyPreSiftedSemiprimes 100 5 = ({121, 133, 169, 187} : Finset ℕ) := by
    have h1 :
        umouBilaterallyPreSiftedSemiprimes 100 5 =
          (Finset.Ioo 100 195).filter (fun m =>
            (m % 7 = 0 ∨ m % 11 = 0 ∨ m % 13 = 0) ∧
            (m % 2 ≠ 0 ∧ m % 3 ≠ 0 ∧ m % 5 ≠ 0) ∧
            ((200 - m) % 2 ≠ 0 ∧ (200 - m) % 3 ≠ 0 ∧ (200 - m) % 5 ≠ 0)) := by
      unfold umouBilaterallyPreSiftedSemiprimes
      ext m
      simp only [Finset.mem_filter]
      have h195 : 2 * 100 - 5 = 195 := rfl
      have h200 : 2 * 100 = 200 := rfl
      rw [h195, h200]
      constructor
      · rintro ⟨hm_ioo, hom2, hs1, hs2⟩
        rcases Finset.mem_Ioo.mp hm_ioo with ⟨hm100, hm195⟩
        have hm_mod := (h_sift_5_iff m).mp hs1
        obtain ⟨_, h_iff⟩ :=
          umou_presifted_omega_one_or_two_of_lt_cube m 5 (by omega) (by omega) hs1
        have h_not_pr : ¬ Nat.Prime m := fun hpr => by have := h_iff.mpr hpr; omega
        exact ⟨hm_ioo, (h_comp_195_iff m hm100 hm195 hm_mod).mp h_not_pr,
               hm_mod, (h_sift_5_iff (200 - m)).mp hs2⟩
      · rintro ⟨hm_ioo, h_c7, hm_mod, h200m_mod⟩
        rcases Finset.mem_Ioo.mp hm_ioo with ⟨hm100, hm195⟩
        have hs1 := (h_sift_5_iff m).mpr hm_mod
        have hs2 := (h_sift_5_iff (200 - m)).mpr h200m_mod
        have h_not_pr := (h_comp_195_iff m hm100 hm195 hm_mod).mpr h_c7
        obtain ⟨⟨h_lo, h_hi⟩, h_iff⟩ :=
          umou_presifted_omega_one_or_two_of_lt_cube m 5 (by omega) (by omega) hs1
        have hom_ne1 : umouBigOmega m ≠ 1 := fun h => h_not_pr (h_iff.mp h)
        exact ⟨hm_ioo, by omega, hs1, hs2⟩
    rw [h1]
    decide
  have hA200 : (umouReflectedSurvivorImage 100 5).card = 11 := by rw [hA_set]; decide
  have hB200 : (umouBilaterallyPreSiftedSemiprimes 100 5).card = 4 := by rw [hB_set]; decide
  have hAB200 :
      (umouReflectedSurvivorImage 100 5 ∩ umouBilaterallyPreSiftedSemiprimes 100 5).card = 4 := by
    rw [hA_set, hB_set]; decide
  have hDiff200 :
      (umouReflectedSurvivorImage 100 5 \ umouBilaterallyPreSiftedSemiprimes 100 5).card = 7 := by
    rw [hA_set, hB_set]; decide
  have h_ratio_200 :
      Real.sqrt (((umouBilaterallyPreSiftedSemiprimes 100 5).card : ℝ) /
        ((umouReflectedSurvivorImage 100 5).card : ℝ)) < (6031 / 10000 : ℝ) := by
    rw [hB200, hA200]
    push_cast
    have h_sq_lt : (4 : ℝ) / 11 < (6031 / 10000 : ℝ) ^ 2 := by norm_num
    have h_eq : Real.sqrt ((6031 / 10000 : ℝ) ^ 2) = (6031 / 10000 : ℝ) :=
      Real.sqrt_sq (by norm_num)
    rw [← h_eq]
    exact Real.sqrt_lt_sqrt (by norm_num) h_sq_lt
  have h_crit_100 := (umou_bilateral_hilbert_norm_squeeze_goldbach_criterion 100).2.2
  have h_lt_100 :
      (umouBilaterallyPreSiftedSemiprimes 100 (umouIntCbrt (2 * 100))).card <
        (umouReflectedSurvivorImage 100 (umouIntCbrt (2 * 100))).card := by
    change (umouBilaterallyPreSiftedSemiprimes 100 (umouIntCbrt 200)).card <
           (umouReflectedSurvivorImage 100 (umouIntCbrt 200)).card
    rw [hz200, hB200, hA200]
    omega
  obtain ⟨_, _, _, hr2_100, hsg_100⟩ := h_crit_100 h_lt_100
  refine ⟨⟨hz200, hA200, hB200, hAB200, hDiff200, h_ratio_200, hr2_100, hsg_100⟩, ?_, ?_, ?_⟩
  · intro P_cut N_Dir N hP1 h4P h4P2
    exact (umou_audit_hardened_dyadic_quarter_circle_and_medium_farey_locking
      P_cut N_Dir N hP1 h4P h4P2).1.2.1
  · exact umou_audit_hardened_q1_ge_17_narrow_corner_forces_shared_factor.1
  · intro ea et eb em _hea _het _heb _hem hsum
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## Section 5: 64-Module Dual-Paradigm & Clean-Room Hardened Grand Finale (`BM64.5`) -/

/-- Theorem BM64.5 (`umou_hd_agsma_64_module_bilateral_hilbert_grand_finale`):
    **The 64-Module Dual-Paradigm & Clean-Room Hardened Grand Finale Theorem**:
    Unifies:
    (1) **Fourier Paradigm (Clean-Room Hardened Circle Method)**:
        `UmouBarrier3StageCEffectiveGapCore` + `UmouStageIVDOffDiagonalGaussBilinearCore`
        `⟹ (∀ n ≥ 2, 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture`;
    (2) **Non-Fourier Paradigm (Bilateral Reflected Pre-Sifting Hilbert Norm Squeeze)**:
        Executable finite certificate (`4 ≤ 2n < 10000`) + Hilbert norm squeeze
        `(umouBilaterallyPreSiftedSemiprimes n (umouIntCbrt (2 * n))).card < (umouReflectedSurvivorImage n (umouIntCbrt (2 * n))).card`
        for `2n ≥ 10000`
        `⟹ (∀ n ≥ 2, 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture`! -/
theorem umou_hd_agsma_64_module_bilateral_hilbert_grand_finale :
    (∀ {P_cut N_Dir : ℕ → ℕ} {I_diag_ram I_offdiag_gauss : ℕ → ℝ}
       {epsDiag epsOffDiag epsMinor : ℝ}
       {q1 N_eff : ℕ} {chi_neg1 : ℤ} {W_arc : ℕ → ℝ}
       {Δ_non_exc : ℕ → ℕ → ℕ → ℂ} {I_siegel : ℕ → ℝ}
       {epsBDH etaArchWin etaTail : ℝ},
      UmouStageIVDOffDiagonalGaussBilinearCore P_cut N_Dir I_diag_ram I_offdiag_gauss
        epsDiag epsOffDiag epsMinor →
      UmouBarrier3StageCEffectiveGapCore
        (fun n => umouDirichletMajorArcSet (4 * n + 1) (P_cut n) (N_Dir n))
        q1 N_eff chi_neg1 P_cut W_arc Δ_non_exc I_siegel epsBDH etaArchWin etaTail epsMinor →
      (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture) ∧
    ((∀ n : ℕ, 10000 ≤ 2 * n →
        (umouBilaterallyPreSiftedSemiprimes n (umouIntCbrt (2 * n))).card <
          (umouReflectedSurvivorImage n (umouIntCbrt (2 * n))).card) →
      (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture) := by
  refine ⟨?_, ?_⟩
  · intro P_cut N_Dir I_diag_ram I_offdiag_gauss epsDiag epsOffDiag epsMinor
      q1 N_eff chi_neg1 W_arc Δ_non_exc I_siegel epsBDH etaArchWin etaTail G4 C3
    exact (umou_stage_iv_d_off_diagonal_gauss_core_grand_reduction G4).2.2 C3
  · intro h_hilbert_large
    have h_all : ∀ n : ℕ, 2 ≤ n → 0 < umouR2 n := by
      intro n hn2
      by_cases h_lt : 2 * n < 10000
      · exact umou_executable_finite_cert_10000 n hn2 h_lt
      · have h2n : 10000 ≤ 2 * n := le_of_not_gt h_lt
        exact ((umou_bilateral_hilbert_norm_squeeze_goldbach_criterion n).2.2
          (h_hilbert_large n h2n)).2.2.2.1
    exact ⟨h_all, fun n hn2 => (umou_r2_pos_iff_strong_goldbach n).mp (h_all n hn2)⟩

end Goldbach.UmouBilateralReflectedPreSiftingAndShiftConjugateHilbertCriterion
