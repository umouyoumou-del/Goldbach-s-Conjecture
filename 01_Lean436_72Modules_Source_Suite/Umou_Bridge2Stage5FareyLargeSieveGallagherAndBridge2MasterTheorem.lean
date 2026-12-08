module

public import Umou_Bridge2Stage4BarbanDavenportHalberstamCoupling

@[expose] public section

namespace Goldbach.UmouBridge2Stage5FareyLargeSieveGallagherAndBridge2MasterTheorem

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouConditionalGoldbachSynthesis
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouLockAType2ReciprocityAudit
open Goldbach.UmouLockAQuarticReciprocityClosure
open Goldbach.UmouFlatShellKuznetsovSpectralDecomposition
open Goldbach.UmouExecutableFiniteCertificate
open Goldbach.UmouLockBPhase2TopSliverAudit
open Goldbach.UmouFareyDispersionAndDualBridgeDecomposition
open Goldbach.UmouParitySignCalculusToolkit
open Goldbach.UmouPhase2ParitySignAttack
open Goldbach.UmouCoupledPath2B2CMollifiedMeanSquare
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
open Goldbach.UmouStage4PiecewiseZeroDensityShortIntervalGoldbach
open Goldbach.UmouStage4DoubledSquaresPerelliPintzExceptionalSet
open Goldbach.UmouBridge2Stage1PageDeuringHeilbronnSiegelChannel
open Goldbach.UmouUnified38ModulesCompleteGrandMasterSynthesis
open Goldbach.UmouBridge2Stage2SingularSeriesTailConvergence
open Goldbach.UmouBridge2Stage3ExplicitArchimedeanAndSWReduction
open Goldbach.UmouBridge2Stage4BarbanDavenportHalberstamCoupling

/-!
# Bridge II Stage 5 (Bridge II Finale): Unconditional `1 / P²` Farey Spacing & Discrete Additive Large Sieve, Constant-`4` Discrete Gallagher Short-Interval Lemma, Pythagorean Orthogonal Variance Split, Golden Operating Point `ϖ_CGL = 71 / 168`, and Audit-Hardened Bridge I + II Synthesis (`Umou_Bridge2Stage5FareyLargeSieveGallagherAndBridge2MasterTheorem.lean`)

This module completes the five-stage Bridge II campaign on top of Stages 1–4 and unites it with
the audit-hardened Bridge I module (`Umou_Bridge1SemanticBindingAndAuditRemediation.lean`), in
Lean 4.36.0 (`autoImplicit = false`, **zero `sorry`, zero `admit`, zero custom `axiom`,
zero `native_decide`, zero `maxRecDepth` overrides**):

1. **Theorem B2S5.1 (`umou_bridge2_stage5_farey_spacing_and_discrete_additive_large_sieve`)**:
   - **Unconditional Farey Spacing**: Distinct reduced Farey fractions `(a₁, q₁) ≠ (a₂, q₂)` with
     `1 ≤ q₁, q₂ ≤ P` satisfy `|a₁ / q₁ - a₂ / q₂| ≥ 1 / (q₁ q₂) ≥ 1 / P²`, and open major-arc
     neighborhoods of radius `1 / (2 P²)` are pairwise disjoint;
   - **Unconditional Discrete Additive Large Sieve on `ℤ / Qℤ`**: For any `Q ≥ 1`, arbitrary
     length `N : ℕ`, any complex coefficients `c : ℕ → ℂ`, and any frequency set `R_freq ⊆ range Q`,
     `∑_{r ∈ R_freq} ‖∑_{m < N} c(m) e_Q(r m)‖² ≤ (N + Q) * ∑_{m < N} ‖c(m)‖²`
     (sharpening to `≤ Q * ∑_{m < N} ‖c(m)‖²` whenever `N ≤ Q`).
2. **Theorem B2S5.2 (`umou_bridge2_stage5_constant_four_discrete_gallagher_lemma`)**:
   - Proves the exact discrete convolution-product Parseval identity between the boxcar Fourier
     kernel `K_H(r)` and cyclic short-interval window sums `∑_{h < H} c((u + Q - h) % Q)`;
   - Proves the **Constant-`4` Discrete Gallagher Short-Interval Lemma**: on any short-arc frequency
     set `W_arc ⊆ range Q` where each `r ∈ W_arc` lies within signed integer offset `|δ| * 2π * H ≤ Q`
     of `0 (mod Q)`,
     `(1 / Q) * ∑_{r ∈ W_arc} ‖∑_{m < Q} c(m) e_Q(r m)‖² ≤ (4 / H²) * ∑_{u < Q} ‖∑_{h < H} c((u + Q - h) % Q)‖²`.
3. **Theorem B2S5.3 (`umou_bridge2_stage5_pythagorean_variance_orthogonal_decomposition`)**:
   - Proves the exact two-channel and three-channel Page–Deuring–Heilbronn Pythagorean orthogonal
     decompositions of reduced-residue `L²` prime energy into principal character (`Euler singular series`),
     Landau–Page exceptional character (`Siegel channel`), and strictly non-exceptional BDH variance.
4. **Theorem B2S5.4 (`umou_bridge2_stage5_golden_operating_point_71_168`)**:
   - Certifies the golden major-arc cutoff `ϖ_CGL = 71 / 168 = (5/12 + 3/7) / 2`, simultaneously
     satisfying MPR minor-arc absorption (`71/168 - 5/12 = +1/168`, `1 - ϖ/2 = 265/336 < 19/24`),
     Chen–Gupta–Li `A = 7/3` zero-density BDH convergence (`1 - (7/3)ϖ = +1/72 > 0`), Farey major-arc
     disjointness (`1 - 2ϖ = 13/84 > 0`), and Stage 2 singular-series tail decay (`ϖ - 1/3 = 5/56 > 0`).
5. **Theorem B2S5.5 (`umou_bridge2_five_stage_and_audit_hardened_bridge1_master_theorem`)**:
   - Constructs the pure-arithmetic five-stage Bridge II core `UmouBridge2CompleteFiveStageCore`
     and joins it with the audit-hardened non-vacuous Bridge I architecture.
-/

/-! ## Section 1: Unconditional `1 / P²` Farey Spacing & Discrete Additive Large Sieve -/

/-- General complex exponential sum `∑_{m < N} c(m) e_Q(r m)` on the discrete circle `ℤ / Qℤ`. -/
noncomputable def umouDiscreteAdditiveExpSum (Q N : ℕ) (c : ℕ → ℂ) (r : ℕ) : ℂ :=
  (Finset.range N).sum (fun m => c m * umouCircleChar Q ((r : ℤ) * (m : ℤ)))

/-- Block-reshaping identity `∑_{m < B * Q} f(m) = ∑_{j < B} ∑_{u < Q} f(j * Q + u)`. -/
theorem umou_finset_sum_range_mul
    {α : Type*} [AddCommMonoid α] (B Q : ℕ) (f : ℕ → α) :
    (Finset.range (B * Q)).sum f =
      (Finset.range B).sum (fun j => (Finset.range Q).sum (fun u => f (j * Q + u))) := by
  induction B with
  | zero => simp
  | succ B ih =>
    have h_mul : (B + 1) * Q = B * Q + Q := Nat.succ_mul B Q
    rw [h_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Exact complex Parseval identity on `ℤ / Qℤ` (`1 ≤ Q`) for arbitrary `g : ℕ → ℂ`:
    `∑_{r < Q} ‖∑_{u < Q} g(u) e_Q(r u)‖² = Q * ∑_{u < Q} ‖g(u)‖²`. -/
theorem umou_discrete_circle_general_complex_parseval
    (Q : ℕ) (hQ : 1 ≤ Q) (g : ℕ → ℂ) :
    (Finset.range Q).sum (fun r =>
      Complex.normSq ((Finset.range Q).sum
        (fun u => g u * umouCircleChar Q ((r : ℤ) * (u : ℤ))))) =
    (Q : ℝ) * (Finset.range Q).sum (fun u => Complex.normSq (g u)) := by
  have hQ_pos : 0 < Q := by omega
  have h_c :
      (Finset.range Q).sum (fun r =>
        ((Complex.normSq ((Finset.range Q).sum
          (fun u => g u * umouCircleChar Q ((r : ℤ) * (u : ℤ)))) : ℝ) : ℂ)) =
      (Q : ℂ) * (((Finset.range Q).sum (fun u => Complex.normSq (g u)) : ℝ) : ℂ) := by
    have h_exp :
        ∀ r : ℕ,
          ((Complex.normSq ((Finset.range Q).sum
            (fun u => g u * umouCircleChar Q ((r : ℤ) * (u : ℤ)))) : ℝ) : ℂ) =
          (Finset.range Q).sum (fun u1 =>
            (Finset.range Q).sum (fun u2 =>
              (starRingEnd ℂ) (g u1) * g u2 *
                umouCircleChar Q ((r : ℤ) * ((u2 : ℤ) - (u1 : ℤ))))) := by
      intro r
      rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u1 _hu1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u2 _hu2
      rw [map_mul, umouCircleChar_conj]
      have h_ch :
          umouCircleChar Q (-((r : ℤ) * (u1 : ℤ))) *
            umouCircleChar Q ((r : ℤ) * (u2 : ℤ)) =
          umouCircleChar Q ((r : ℤ) * ((u2 : ℤ) - (u1 : ℤ))) := by
        rw [← umouCircleChar_add]
        congr 1
        ring
      calc
        ((starRingEnd ℂ) (g u1) * umouCircleChar Q (-((r : ℤ) * (u1 : ℤ)))) *
          (g u2 * umouCircleChar Q ((r : ℤ) * (u2 : ℤ)))
          = (starRingEnd ℂ) (g u1) * g u2 *
              (umouCircleChar Q (-((r : ℤ) * (u1 : ℤ))) *
                umouCircleChar Q ((r : ℤ) * (u2 : ℤ))) := by ring
        _ = (starRingEnd ℂ) (g u1) * g u2 *
              umouCircleChar Q ((r : ℤ) * ((u2 : ℤ) - (u1 : ℤ))) := by rw [h_ch]
    trans (Finset.range Q).sum (fun r =>
      (Finset.range Q).sum (fun u1 =>
        (Finset.range Q).sum (fun u2 =>
          (starRingEnd ℂ) (g u1) * g u2 *
            umouCircleChar Q ((r : ℤ) * ((u2 : ℤ) - (u1 : ℤ))))))
    · apply Finset.sum_congr rfl
      intro r _hr
      exact h_exp r
    rw [Finset.sum_comm]
    have h_outer :
        ∀ u1 ∈ Finset.range Q,
          (Finset.range Q).sum (fun r =>
            (Finset.range Q).sum (fun u2 =>
              (starRingEnd ℂ) (g u1) * g u2 *
                umouCircleChar Q ((r : ℤ) * ((u2 : ℤ) - (u1 : ℤ))))) =
          (Q : ℂ) * ((Complex.normSq (g u1) : ℝ) : ℂ) := by
      intro u1 hu1
      have hu1_lt : u1 < Q := Finset.mem_range.mp hu1
      rw [Finset.sum_comm]
      have h_inner :
          ∀ u2 ∈ Finset.range Q,
            (Finset.range Q).sum (fun r =>
              (starRingEnd ℂ) (g u1) * g u2 *
                umouCircleChar Q ((r : ℤ) * ((u2 : ℤ) - (u1 : ℤ)))) =
            if u2 = u1 then (Q : ℂ) * ((Complex.normSq (g u1) : ℝ) : ℂ) else 0 := by
        intro u2 hu2
        have hu2_lt : u2 < Q := Finset.mem_range.mp hu2
        rw [← Finset.mul_sum]
        have h_abs : |(u2 : ℤ) - (u1 : ℤ)| < (Q : ℤ) := by
          rw [abs_lt]
          omega
        rw [umou_circle_char_orthogonality Q ((u2 : ℤ) - (u1 : ℤ)) hQ_pos h_abs]
        by_cases h_eq : u2 = u1
        · subst h_eq
          simp only [sub_self, ↓reduceIte]
          rw [← Complex.normSq_eq_conj_mul_self]
          ring
        · have h_ne : (u2 : ℤ) - (u1 : ℤ) ≠ 0 := by omega
          simp [h_eq, h_ne]
      rw [Finset.sum_congr rfl h_inner, Finset.sum_ite_eq' (Finset.range Q) u1]
      simp [hu1]
    rw [Finset.sum_congr rfl h_outer, ← Finset.mul_sum, Complex.ofReal_sum]
  have h_re := congrArg Complex.re h_c
  rw [Complex.re_sum] at h_re
  simpa [Complex.mul_re] using h_re

/-- Theorem B2S5.1 (`umou_bridge2_stage5_farey_spacing_and_discrete_additive_large_sieve`):
    (1) **Unconditional Farey Spacing**: For any distinct reduced Farey fractions `(a₁, q₁) ≠ (a₂, q₂)`
        with `1 ≤ q₁, q₂ ≤ P`, `1 / P² ≤ 1 / (q₁ q₂) ≤ |a₁ / q₁ - a₂ / q₂|`, and radius `1 / (2 P²)`
        major-arc intervals are pairwise disjoint;
    (2) **Single-Period Sharp Discrete Large Sieve (`N ≤ Q`)**:
        `∑_{r ∈ R_freq} ‖∑_{m < N} c(m) e_Q(r m)‖² ≤ Q * ∑_{m < N} ‖c(m)‖²`;
    (3) **Arbitrary-Length Unconditional Discrete Additive Large Sieve (`∀ N : ℕ`)**:
        `∑_{r ∈ R_freq} ‖∑_{m < N} c(m) e_Q(r m)‖² ≤ (N + Q) * ∑_{m < N} ‖c(m)‖²` (constant `1`). -/
theorem umou_bridge2_stage5_farey_spacing_and_discrete_additive_large_sieve :
    (∀ (P a1 q1 a2 q2 : ℕ),
      1 ≤ q1 → q1 ≤ P → 1 ≤ q2 → q2 ≤ P →
      Nat.Coprime a1 q1 → Nat.Coprime a2 q2 →
      (a1, q1) ≠ (a2, q2) →
      (1 : ℝ) / ((P : ℝ) ^ 2) ≤ (1 : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) ∧
      (1 : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) ≤ |(a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ)| ∧
      (∀ x1 x2 : ℝ,
        |x1 - (a1 : ℝ) / (q1 : ℝ)| < (1 : ℝ) / (2 * ((P : ℝ) ^ 2)) →
        |x2 - (a2 : ℝ) / (q2 : ℝ)| < (1 : ℝ) / (2 * ((P : ℝ) ^ 2)) →
        x1 ≠ x2)) ∧
    (∀ (Q N : ℕ) (R_freq : Finset ℕ) (c : ℕ → ℂ),
      1 ≤ Q → N ≤ Q → R_freq ⊆ Finset.range Q →
      R_freq.sum (fun r => Complex.normSq (umouDiscreteAdditiveExpSum Q N c r)) ≤
        (Q : ℝ) * (Finset.range N).sum (fun m => Complex.normSq (c m))) ∧
    (∀ (Q N : ℕ) (R_freq : Finset ℕ) (c : ℕ → ℂ),
      1 ≤ Q → R_freq ⊆ Finset.range Q →
      R_freq.sum (fun r => Complex.normSq (umouDiscreteAdditiveExpSum Q N c r)) ≤
        ((N + Q : ℕ) : ℝ) * (Finset.range N).sum (fun m => Complex.normSq (c m))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P a1 q1 a2 q2 hq1_pos hq1_P hq2_pos hq2_P hcop1 hcop2 h_ne
    have h_cross_ne : a1 * q2 ≠ a2 * q1 := by
      intro h_eq
      have hd12 : q1 ∣ q2 := by
        have hd : q1 ∣ a1 * q2 := ⟨a2, by linarith⟩
        exact hcop1.symm.dvd_of_dvd_mul_left hd
      have hd21 : q2 ∣ q1 := by
        have hd : q2 ∣ a2 * q1 := ⟨a1, by linarith⟩
        exact hcop2.symm.dvd_of_dvd_mul_left hd
      have hq_eq : q1 = q2 := Nat.dvd_antisymm hd12 hd21
      subst hq_eq
      have ha_eq : a1 = a2 := Nat.mul_right_cancel (by omega) h_eq
      exact h_ne (Prod.ext ha_eq rfl)
    have h_int_gap : (1 : ℤ) ≤ |(a1 : ℤ) * (q2 : ℤ) - (a2 : ℤ) * (q1 : ℤ)| := by
      have h_ne_z : (a1 : ℤ) * (q2 : ℤ) ≠ (a2 : ℤ) * (q1 : ℤ) := by
        exact_mod_cast h_cross_ne
      exact Int.one_le_abs (sub_ne_zero.mpr h_ne_z)
    have h_real_gap : (1 : ℝ) ≤ |(a1 : ℝ) * (q2 : ℝ) - (a2 : ℝ) * (q1 : ℝ)| := by
      have hc : ((1 : ℤ) : ℝ) ≤ (|(a1 : ℤ) * (q2 : ℤ) - (a2 : ℤ) * (q1 : ℤ)| : ℝ) := by
        exact_mod_cast h_int_gap
      simpa using hc
    have hq1_r : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast (by omega : 0 < q1)
    have hq2_r : (0 : ℝ) < (q2 : ℝ) := by exact_mod_cast (by omega : 0 < q2)
    have h_prod_pos : 0 < (q1 : ℝ) * (q2 : ℝ) := mul_pos hq1_r hq2_r
    have h_prod_le_P2 : (q1 : ℝ) * (q2 : ℝ) ≤ (P : ℝ) ^ 2 := by
      have h1 : (q1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hq1_P
      have h2 : (q2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hq2_P
      nlinarith
    have h_p2_le : (1 : ℝ) / ((P : ℝ) ^ 2) ≤ (1 : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) :=
      one_div_le_one_div_of_le h_prod_pos h_prod_le_P2
    have h_farey_diff :
        |(a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ)| =
          |(a1 : ℝ) * (q2 : ℝ) - (a2 : ℝ) * (q1 : ℝ)| / ((q1 : ℝ) * (q2 : ℝ)) := by
      have h_sub :
          (a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ) =
            ((a1 : ℝ) * (q2 : ℝ) - (a2 : ℝ) * (q1 : ℝ)) / ((q1 : ℝ) * (q2 : ℝ)) := by
        field_simp [ne_of_gt hq1_r, ne_of_gt hq2_r]
      rw [h_sub, abs_div, abs_of_pos h_prod_pos]
    have h_gap_div :
        (1 : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) ≤ |(a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ)| := by
      rw [h_farey_diff]
      exact div_le_div_of_nonneg_right h_real_gap (le_of_lt h_prod_pos)
    refine ⟨h_p2_le, h_gap_div, ?_⟩
    intro x1 x2 hx1 hx2 h_eq_x
    subst h_eq_x
    have h_dist := le_trans h_p2_le h_gap_div
    have h_tri :
        |(a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ)| ≤
          |x1 - (a1 : ℝ) / (q1 : ℝ)| + |x1 - (a2 : ℝ) / (q2 : ℝ)| := by
      have h1 := abs_add_le ((a1 : ℝ) / (q1 : ℝ) - x1) (x1 - (a2 : ℝ) / (q2 : ℝ))
      have h_id : ((a1 : ℝ) / (q1 : ℝ) - x1) + (x1 - (a2 : ℝ) / (q2 : ℝ)) =
          (a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ) := by ring
      rw [h_id, abs_sub_comm ((a1 : ℝ) / (q1 : ℝ)) x1] at h1
      exact h1
    have hP_pos : (0 : ℝ) < (P : ℝ) ^ 2 := lt_of_lt_of_le h_prod_pos h_prod_le_P2
    have h_half_sum :
        (1 : ℝ) / (2 * ((P : ℝ) ^ 2)) + (1 : ℝ) / (2 * ((P : ℝ) ^ 2)) =
          (1 : ℝ) / ((P : ℝ) ^ 2) := by
      field_simp [ne_of_gt hP_pos]
      ring
    linarith
  · -- Single period N <= Q
    intro Q N R_freq c hQ hNQ hR_sub
    let c0 : ℕ → ℂ := fun m => if m < N then c m else 0
    have h_sum_eq :
        ∀ r : ℕ,
          umouDiscreteAdditiveExpSum Q N c r =
            (Finset.range Q).sum (fun u => c0 u * umouCircleChar Q ((r : ℤ) * (u : ℤ))) := by
      intro r
      unfold umouDiscreteAdditiveExpSum
      have hQ_split : Finset.range Q = Finset.range (N + (Q - N)) := by
        congr 1; omega
      rw [hQ_split, Finset.sum_range_add]
      have h_tail :
          (Finset.range (Q - N)).sum
            (fun t => c0 (N + t) * umouCircleChar Q ((r : ℤ) * ((N + t : ℕ) : ℤ))) = 0 := by
        apply Finset.sum_eq_zero
        intro t _ht
        have hnot : ¬ (N + t < N) := by omega
        simp [c0, hnot]
      rw [h_tail, add_zero]
      apply Finset.sum_congr rfl
      intro m hm
      have hlt : m < N := Finset.mem_range.mp hm
      simp [c0, hlt]
    have h_norm_eq :
        (Finset.range Q).sum (fun u => Complex.normSq (c0 u)) =
          (Finset.range N).sum (fun m => Complex.normSq (c m)) := by
      have hQ_split : Q = N + (Q - N) := by omega
      rw [hQ_split, Finset.sum_range_add]
      have h_tail :
          (Finset.range (Q - N)).sum (fun t => Complex.normSq (c0 (N + t))) = 0 := by
        apply Finset.sum_eq_zero
        intro t _ht
        have hnot : ¬ (N + t < N) := by omega
        simp [c0, hnot]
      rw [h_tail, add_zero]
      apply Finset.sum_congr rfl
      intro m hm
      have hlt : m < N := Finset.mem_range.mp hm
      simp [c0, hlt]
    calc
      R_freq.sum (fun r => Complex.normSq (umouDiscreteAdditiveExpSum Q N c r))
        ≤ (Finset.range Q).sum (fun r => Complex.normSq (umouDiscreteAdditiveExpSum Q N c r)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hR_sub (fun _ _ _ => Complex.normSq_nonneg _)
      _ = (Finset.range Q).sum (fun r =>
            Complex.normSq ((Finset.range Q).sum
              (fun u => c0 u * umouCircleChar Q ((r : ℤ) * (u : ℤ))))) := by
          apply Finset.sum_congr rfl
          intro r _hr
          rw [h_sum_eq r]
      _ = (Q : ℝ) * (Finset.range Q).sum (fun u => Complex.normSq (c0 u)) :=
          umou_discrete_circle_general_complex_parseval Q hQ c0
      _ = (Q : ℝ) * (Finset.range N).sum (fun m => Complex.normSq (c m)) := by
          rw [h_norm_eq]
  · -- Arbitrary N: block decomposition into B = N / Q + 1 blocks
    intro Q N R_freq c hQ hR_sub
    have hQ_pos : 0 < Q := by omega
    set B : ℕ := N / Q + 1
    have hN_le_BQ : N ≤ B * Q := by
      dsimp [B]
      have h_dm := Nat.div_add_mod N Q
      have h_lt := Nat.mod_lt N hQ_pos
      nlinarith
    have hBQ_le : B * Q ≤ N + Q := by
      dsimp [B]
      rw [Nat.add_mul, Nat.one_mul]
      have h_le := Nat.div_mul_le_self N Q
      omega
    let c0 : ℕ → ℂ := fun m => if m < N then c m else 0
    have h_pad_exp :
        ∀ r : ℕ,
          umouDiscreteAdditiveExpSum Q N c r =
            (Finset.range B).sum (fun j =>
              (Finset.range Q).sum
                (fun u => c0 (j * Q + u) * umouCircleChar Q ((r : ℤ) * (u : ℤ)))) := by
      intro r
      unfold umouDiscreteAdditiveExpSum
      have h_split : B * Q = N + (B * Q - N) := by omega
      have h_full :
          (Finset.range (B * Q)).sum (fun m => c0 m * umouCircleChar Q ((r : ℤ) * (m : ℤ))) =
            (Finset.range N).sum (fun m => c m * umouCircleChar Q ((r : ℤ) * (m : ℤ))) := by
        rw [h_split, Finset.sum_range_add]
        have h_tail :
            (Finset.range (B * Q - N)).sum
              (fun t => c0 (N + t) * umouCircleChar Q ((r : ℤ) * ((N + t : ℕ) : ℤ))) = 0 := by
          apply Finset.sum_eq_zero
          intro t _ht
          have hnot : ¬ (N + t < N) := by omega
          simp [c0, hnot]
        rw [h_tail, add_zero]
        apply Finset.sum_congr rfl
        intro m hm
        simp [c0, Finset.mem_range.mp hm]
      rw [← h_full, umou_finset_sum_range_mul B Q]
      apply Finset.sum_congr rfl
      intro j _hj
      apply Finset.sum_congr rfl
      intro u _hu
      congr 1
      have h_per :
          (r : ℤ) * ((j * Q + u : ℕ) : ℤ) =
            (r : ℤ) * (u : ℤ) + ((r : ℤ) * (j : ℤ)) * (Q : ℤ) := by
        push_cast
        ring
      rw [h_per, umouCircleChar_add_mul_mod Q hQ_pos]
    have h_pad_norm :
        (Finset.range B).sum (fun j =>
          (Finset.range Q).sum (fun u => Complex.normSq (c0 (j * Q + u)))) =
        (Finset.range N).sum (fun m => Complex.normSq (c m)) := by
      rw [← umou_finset_sum_range_mul B Q (fun m => Complex.normSq (c0 m))]
      have h_split : B * Q = N + (B * Q - N) := by omega
      rw [h_split, Finset.sum_range_add]
      have h_tail :
          (Finset.range (B * Q - N)).sum (fun t => Complex.normSq (c0 (N + t))) = 0 := by
        apply Finset.sum_eq_zero
        intro t _ht
        have hnot : ¬ (N + t < N) := by omega
        simp [c0, hnot]
      rw [h_tail, add_zero]
      apply Finset.sum_congr rfl
      intro m hm
      simp [c0, Finset.mem_range.mp hm]
    have h_pt_cs :
        ∀ r ∈ Finset.range Q,
          Complex.normSq (umouDiscreteAdditiveExpSum Q N c r) ≤
            (B : ℝ) * (Finset.range B).sum (fun j =>
              Complex.normSq ((Finset.range Q).sum
                (fun u => c0 (j * Q + u) * umouCircleChar Q ((r : ℤ) * (u : ℤ))))) := by
      intro r _hr
      rw [h_pad_exp r]
      have hcs :=
        umou_finset_complex_normSq_sum_le_card_mul_sum (Finset.range B)
          (fun j => (Finset.range Q).sum
            (fun u => c0 (j * Q + u) * umouCircleChar Q ((r : ℤ) * (u : ℤ))))
      simpa using hcs
    have h_sum_Q :
        (Finset.range Q).sum (fun r => Complex.normSq (umouDiscreteAdditiveExpSum Q N c r)) ≤
          ((B * Q : ℕ) : ℝ) * (Finset.range N).sum (fun m => Complex.normSq (c m)) := by
      calc
        (Finset.range Q).sum (fun r => Complex.normSq (umouDiscreteAdditiveExpSum Q N c r))
          ≤ (Finset.range Q).sum (fun r =>
              (B : ℝ) * (Finset.range B).sum (fun j =>
                Complex.normSq ((Finset.range Q).sum
                  (fun u => c0 (j * Q + u) * umouCircleChar Q ((r : ℤ) * (u : ℤ)))))) :=
            Finset.sum_le_sum h_pt_cs
        _ = (B : ℝ) * (Finset.range B).sum (fun j =>
              (Finset.range Q).sum (fun r =>
                Complex.normSq ((Finset.range Q).sum
                  (fun u => c0 (j * Q + u) * umouCircleChar Q ((r : ℤ) * (u : ℤ)))))) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ = (B : ℝ) * (Finset.range B).sum (fun j =>
              (Q : ℝ) * (Finset.range Q).sum (fun u => Complex.normSq (c0 (j * Q + u)))) := by
            congr 1
            apply Finset.sum_congr rfl
            intro j _hj
            exact umou_discrete_circle_general_complex_parseval Q hQ (fun u => c0 (j * Q + u))
        _ = ((B * Q : ℕ) : ℝ) * (Finset.range N).sum (fun m => Complex.normSq (c m)) := by
            rw [← Finset.mul_sum, h_pad_norm]
            push_cast
            ring
    have h_c_nn : 0 ≤ (Finset.range N).sum (fun m => Complex.normSq (c m)) :=
      Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
    have h_bq_r : ((B * Q : ℕ) : ℝ) ≤ ((N + Q : ℕ) : ℝ) := by exact_mod_cast hBQ_le
    calc
      R_freq.sum (fun r => Complex.normSq (umouDiscreteAdditiveExpSum Q N c r))
        ≤ (Finset.range Q).sum (fun r => Complex.normSq (umouDiscreteAdditiveExpSum Q N c r)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hR_sub (fun _ _ _ => Complex.normSq_nonneg _)
      _ ≤ ((B * Q : ℕ) : ℝ) * (Finset.range N).sum (fun m => Complex.normSq (c m)) := h_sum_Q
      _ ≤ ((N + Q : ℕ) : ℝ) * (Finset.range N).sum (fun m => Complex.normSq (c m)) :=
          mul_le_mul_of_nonneg_right h_bq_r h_c_nn

/-! ## Section 2: Constant-`4` Discrete Gallagher Short-Interval Lemma -/

/-- Cyclic short-interval sum `C_H(u) = ∑_{h < H} c((u + Q - h) % Q)` on `ℤ / Qℤ`. -/
noncomputable def umouCyclicShortIntervalSum (Q H : ℕ) (c : ℕ → ℂ) (u : ℕ) : ℂ :=
  (Finset.range H).sum (fun h => c ((u + Q - h) % Q))

/-- Elementary cosine lower bound `1 / 2 ≤ Real.cos θ` for all `|θ| ≤ 1`. -/
theorem umou_cos_ge_half_of_abs_le_one (θ : ℝ) (hθ : |θ| ≤ 1) :
    (1 / 2 : ℝ) ≤ Real.cos θ := by
  have h_dbl : Real.cos θ = 1 - 2 * (Real.sin (θ / 2) ^ 2) := by
    have h1 : Real.cos θ = 2 * (Real.cos (θ / 2) ^ 2) - 1 := by
      conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
      exact Real.cos_two_mul (θ / 2)
    have h2 := Real.cos_sq_add_sin_sq (θ / 2)
    linarith
  have h_sin := umou_abs_sin_le_abs (θ / 2)
  have h_sin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    have hm := mul_le_mul h_sin h_sin (abs_nonneg _) (abs_nonneg _)
    nlinarith [sq_abs (Real.sin (θ / 2)), sq_abs (θ / 2)]
  have hθ_sq : θ ^ 2 ≤ 1 := by
    have hm := mul_le_mul hθ hθ (abs_nonneg _) (by norm_num)
    nlinarith [sq_abs θ]
  rw [h_dbl]
  nlinarith

/-- Theorem B2S5.2 (`umou_bridge2_stage5_constant_four_discrete_gallagher_lemma`):
    Constant-`4` Discrete Gallagher Short-Interval Lemma on `ℤ / Qℤ` (`1 ≤ H ≤ Q`):
    (1) **Exact Convolution-Product Parseval Identity**:
        `(1 / Q) * ∑_{r < Q} ‖K_H(r) * S(r)‖² = ∑_{u < Q} ‖∑_{h < H} c((u + Q - h) % Q)‖²`;
    (2) **Boxcar Short-Arc Floor (`1 / 4`)**:
        Whenever frequency `r` has a signed representative `δ : ℤ` (`r ≡ δ (mod Q)`) satisfying
        `2 * π * |δ| * H ≤ Q`, `((H : ℝ) ^ 2) / 4 ≤ Complex.normSq (umouBoxcarFourierKernel Q H r)`;
    (3) **Constant-`4` Gallagher Short-Interval Bound**:
        For any short-arc frequency subset `W_arc ⊆ Finset.range Q` whose elements admit signed
        offsets `|δ| * 2π * H ≤ Q`,
        `(1 / Q) * ∑_{r ∈ W_arc} ‖∑_{m < Q} c(m) e_Q(r m)‖² ≤ (4 / H²) * ∑_{u < Q} ‖∑_{h < H} c((u + Q - h) % Q)‖²`. -/
theorem umou_bridge2_stage5_constant_four_discrete_gallagher_lemma
    (Q H : ℕ) (hH : 1 ≤ H) (hHQ : H ≤ Q) (c : ℕ → ℂ) :
    let S_exp := fun r => umouDiscreteAdditiveExpSum Q Q c r
    ((1 : ℝ) / (Q : ℝ)) *
        (Finset.range Q).sum (fun r =>
          Complex.normSq (umouBoxcarFourierKernel Q H r * S_exp r)) =
      (Finset.range Q).sum (fun u =>
        Complex.normSq (umouCyclicShortIntervalSum Q H c u)) ∧
    (∀ (r : ℕ) (δ k_mod : ℤ),
      (r : ℤ) = δ + k_mod * (Q : ℤ) →
      2 * Real.pi * |(δ : ℝ)| * (H : ℝ) ≤ (Q : ℝ) →
      ((H : ℝ) ^ 2) / 4 ≤ Complex.normSq (umouBoxcarFourierKernel Q H r)) ∧
    (∀ W_arc : Finset ℕ,
      W_arc ⊆ Finset.range Q →
      (∀ r ∈ W_arc, ∃ δ k_mod : ℤ,
        (r : ℤ) = δ + k_mod * (Q : ℤ) ∧
        2 * Real.pi * |(δ : ℝ)| * (H : ℝ) ≤ (Q : ℝ)) →
      ((1 : ℝ) / (Q : ℝ)) * W_arc.sum (fun r => Complex.normSq (S_exp r)) ≤
        (4 / ((H : ℝ) ^ 2)) *
          (Finset.range Q).sum (fun u =>
            Complex.normSq (umouCyclicShortIntervalSum Q H c u))) := by
  dsimp only
  have hQ1 : 1 ≤ Q := le_trans hH hHQ
  have hQ_pos : 0 < Q := by omega
  have hQ_r_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hH_r_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have h_conv_ft :
      ∀ r : ℕ,
        (Finset.range Q).sum (fun u =>
          umouCyclicShortIntervalSum Q H c u * umouCircleChar Q ((r : ℤ) * (u : ℤ))) =
        umouBoxcarFourierKernel Q H r * umouDiscreteAdditiveExpSum Q Q c r := by
    intro r
    unfold umouCyclicShortIntervalSum umouBoxcarFourierKernel umouDiscreteAdditiveExpSum
    have h_swap :
        (Finset.range Q).sum (fun u =>
          ((Finset.range H).sum (fun h => c ((u + Q - h) % Q))) *
            umouCircleChar Q ((r : ℤ) * (u : ℤ))) =
        (Finset.range H).sum (fun h =>
          umouCircleChar Q ((r : ℤ) * (h : ℤ)) *
            (Finset.range Q).sum (fun u =>
              c ((u + Q - h) % Q) * umouCircleChar Q ((r : ℤ) * ((u : ℤ) - (h : ℤ))))) := by
      have h1 :
          ∀ u ∈ Finset.range Q,
            ((Finset.range H).sum (fun h => c ((u + Q - h) % Q))) *
              umouCircleChar Q ((r : ℤ) * (u : ℤ)) =
            (Finset.range H).sum (fun h =>
              umouCircleChar Q ((r : ℤ) * (h : ℤ)) *
                (c ((u + Q - h) % Q) * umouCircleChar Q ((r : ℤ) * ((u : ℤ) - (h : ℤ))))) := by
        intro u _hu
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro h _hh
        have h_ch :
            umouCircleChar Q ((r : ℤ) * (u : ℤ)) =
              umouCircleChar Q ((r : ℤ) * (h : ℤ)) *
                umouCircleChar Q ((r : ℤ) * ((u : ℤ) - (h : ℤ))) := by
          rw [← umouCircleChar_add]
          congr 1
          ring
        rw [h_ch]
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _hh
      rw [← Finset.mul_sum]
    rw [h_swap, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h hh
    have hh_lt : h < Q := lt_of_lt_of_le (Finset.mem_range.mp hh) hHQ
    congr 1
    refine Finset.sum_bij (fun u _hu => (u + Q - h) % Q) ?_ ?_ ?_ ?_
    · intro u _hu
      exact Finset.mem_range.mpr (Nat.mod_lt _ hQ_pos)
    · intro u1 hu1 u2 hu2 h_mod_eq
      have hu1_lt : u1 < Q := Finset.mem_range.mp hu1
      have hu2_lt : u2 < Q := Finset.mem_range.mp hu2
      have h_rec : ∀ u : ℕ, u < Q → (((u + Q - h) % Q) + h) % Q = u := by
        intro u hu_lt
        rw [Nat.mod_add_mod]
        have h_add : u + Q - h + h = u + Q := Nat.sub_add_cancel (by omega)
        rw [h_add, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
      have hr1 := h_rec u1 hu1_lt
      have hr2 := h_rec u2 hu2_lt
      rw [h_mod_eq] at hr1
      exact hr1.symm.trans hr2
    · intro m hm
      have hm_lt : m < Q := Finset.mem_range.mp hm
      refine ⟨(m + h) % Q, Finset.mem_range.mpr (Nat.mod_lt _ hQ_pos), ?_⟩
      by_cases h_lt : m + h < Q
      · rw [Nat.mod_eq_of_lt h_lt]
        have h_eq : m + h + Q - h = m + Q := by omega
        rw [h_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hm_lt]
      · have h_ge : Q ≤ m + h := by omega
        have h_lt2 : m + h - Q < Q := by omega
        have h_mod1 : (m + h) % Q = m + h - Q := by
          have h_split : m + h = (m + h - Q) + Q := by omega
          conv_lhs => rw [h_split]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt h_lt2]
        rw [h_mod1]
        have h_eq : m + h - Q + Q - h = m := by omega
        rw [h_eq, Nat.mod_eq_of_lt hm_lt]
    · intro u hu
      have hu_lt : u < Q := Finset.mem_range.mp hu
      congr 1
      by_cases hu_h : u < h
      · have h_lt : u + Q - h < Q := by omega
        rw [Nat.mod_eq_of_lt h_lt]
        have h_int :
            (r : ℤ) * ((u : ℤ) - (h : ℤ)) =
              (r : ℤ) * ((u + Q - h : ℕ) : ℤ) + (-(r : ℤ)) * (Q : ℤ) := by
          have h_nat : ((u + Q - h : ℕ) : ℤ) = (u : ℤ) + (Q : ℤ) - (h : ℤ) := by omega
          rw [h_nat]
          ring
        rw [h_int, umouCircleChar_add_mul_mod Q hQ_pos]
      · have h_ge : h ≤ u := by omega
        have h_eq : u + Q - h = (u - h) + Q := by omega
        have h_lt : u - h < Q := by omega
        rw [h_eq, Nat.add_mod_right, Nat.mod_eq_of_lt h_lt]
        have h_nat : ((u - h : ℕ) : ℤ) = (u : ℤ) - (h : ℤ) := Int.ofNat_sub h_ge
        rw [h_nat]
  have h_pars_prod :
      ((1 : ℝ) / (Q : ℝ)) *
          (Finset.range Q).sum (fun r =>
            Complex.normSq (umouBoxcarFourierKernel Q H r * umouDiscreteAdditiveExpSum Q Q c r)) =
        (Finset.range Q).sum (fun u =>
          Complex.normSq (umouCyclicShortIntervalSum Q H c u)) := by
    have h_eq_sum :
        (Finset.range Q).sum (fun r =>
          Complex.normSq (umouBoxcarFourierKernel Q H r * umouDiscreteAdditiveExpSum Q Q c r)) =
        (Finset.range Q).sum (fun r =>
          Complex.normSq ((Finset.range Q).sum (fun u =>
            umouCyclicShortIntervalSum Q H c u * umouCircleChar Q ((r : ℤ) * (u : ℤ))))) := by
      apply Finset.sum_congr rfl
      intro r _hr
      rw [h_conv_ft r]
    rw [h_eq_sum, umou_discrete_circle_general_complex_parseval Q hQ1]
    field_simp [ne_of_gt hQ_r_pos]
  have h_kernel_floor :
      ∀ (r : ℕ) (δ k_mod : ℤ),
        (r : ℤ) = δ + k_mod * (Q : ℤ) →
        2 * Real.pi * |(δ : ℝ)| * (H : ℝ) ≤ (Q : ℝ) →
        ((H : ℝ) ^ 2) / 4 ≤ Complex.normSq (umouBoxcarFourierKernel Q H r) := by
    intro r δ k_mod hr_mod h_arc
    have h_re_ge : (H : ℝ) / 2 ≤ (umouBoxcarFourierKernel Q H r).re := by
      unfold umouBoxcarFourierKernel
      rw [Complex.re_sum]
      have h_each :
          ∀ h ∈ Finset.range H,
            (1 / 2 : ℝ) ≤ (umouCircleChar Q ((r : ℤ) * (h : ℤ))).re := by
        intro h hh
        have hh_lt : h < H := Finset.mem_range.mp hh
        have hh_le : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast (le_of_lt hh_lt)
        have h_per :
            (r : ℤ) * (h : ℤ) = δ * (h : ℤ) + (k_mod * (h : ℤ)) * (Q : ℤ) := by
          rw [hr_mod]
          ring
        rw [h_per, umouCircleChar_add_mul_mod Q hQ_pos]
        unfold umouCircleChar
        set θ : ℝ := 2 * Real.pi * ((δ * (h : ℤ) : ℤ) : ℝ) / (Q : ℝ)
        have h_arg :
            2 * (Real.pi : ℂ) * Complex.I * ((δ * (h : ℤ) : ℤ) : ℂ) / (Q : ℂ) =
              (θ : ℂ) * Complex.I := by
          dsimp [θ]
          push_cast
          ring
        rw [h_arg, Complex.exp_ofReal_mul_I_re]
        have hθ_abs : |θ| ≤ 1 := by
          dsimp [θ]
          push_cast
          rw [abs_div, abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos,
            abs_of_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ (h : ℝ)), abs_of_pos hQ_r_pos]
          rw [div_le_one hQ_r_pos]
          have h_step : 2 * Real.pi * |(δ : ℝ)| * (h : ℝ) ≤ 2 * Real.pi * |(δ : ℝ)| * (H : ℝ) :=
            mul_le_mul_of_nonneg_left hh_le (by positivity)
          linarith
        exact umou_cos_ge_half_of_abs_le_one θ hθ_abs
      calc
        (H : ℝ) / 2 = (Finset.range H).sum (fun _ => (1 / 2 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
        _ ≤ (Finset.range H).sum (fun h => (umouCircleChar Q ((r : ℤ) * (h : ℤ))).re) :=
          Finset.sum_le_sum h_each
    rw [Complex.normSq_apply]
    have h_im_nn : 0 ≤ (umouBoxcarFourierKernel Q H r).im * (umouBoxcarFourierKernel Q H r).im :=
      mul_self_nonneg _
    nlinarith
  refine ⟨h_pars_prod, h_kernel_floor, ?_⟩
  intro W_arc hW_sub hW_cond
  have h_pt :
      ∀ r ∈ W_arc,
        Complex.normSq (umouDiscreteAdditiveExpSum Q Q c r) ≤
          (4 / ((H : ℝ) ^ 2)) *
            Complex.normSq (umouBoxcarFourierKernel Q H r *
              umouDiscreteAdditiveExpSum Q Q c r) := by
    intro r hr
    rcases hW_cond r hr with ⟨δ, k_mod, hr_eq, h_arc⟩
    have h_fl := h_kernel_floor r δ k_mod hr_eq h_arc
    rw [Complex.normSq_mul]
    have h_s_nn : 0 ≤ Complex.normSq (umouDiscreteAdditiveExpSum Q Q c r) :=
      Complex.normSq_nonneg _
    have h_one_le : 1 ≤ (4 / ((H : ℝ) ^ 2)) * Complex.normSq (umouBoxcarFourierKernel Q H r) := by
      have hH2_pos : 0 < (H : ℝ) ^ 2 := pow_pos hH_r_pos 2
      have hm := mul_le_mul_of_nonneg_left h_fl (by positivity : 0 ≤ 4 / ((H : ℝ) ^ 2))
      have h_lhs1 : (4 / ((H : ℝ) ^ 2)) * (((H : ℝ) ^ 2) / 4) = 1 := by
        field_simp [ne_of_gt hH2_pos]
      rwa [h_lhs1] at hm
    calc
      Complex.normSq (umouDiscreteAdditiveExpSum Q Q c r)
        = 1 * Complex.normSq (umouDiscreteAdditiveExpSum Q Q c r) := (one_mul _).symm
      _ ≤ ((4 / ((H : ℝ) ^ 2)) * Complex.normSq (umouBoxcarFourierKernel Q H r)) *
            Complex.normSq (umouDiscreteAdditiveExpSum Q Q c r) :=
          mul_le_mul_of_nonneg_right h_one_le h_s_nn
      _ = (4 / ((H : ℝ) ^ 2)) *
            (Complex.normSq (umouBoxcarFourierKernel Q H r) *
              Complex.normSq (umouDiscreteAdditiveExpSum Q Q c r)) := by ring
  have h_sum_W :
      W_arc.sum (fun r => Complex.normSq (umouDiscreteAdditiveExpSum Q Q c r)) ≤
        (4 / ((H : ℝ) ^ 2)) *
          (Finset.range Q).sum (fun r =>
            Complex.normSq (umouBoxcarFourierKernel Q H r *
              umouDiscreteAdditiveExpSum Q Q c r)) := by
    calc
      W_arc.sum (fun r => Complex.normSq (umouDiscreteAdditiveExpSum Q Q c r))
        ≤ W_arc.sum (fun r =>
            (4 / ((H : ℝ) ^ 2)) *
              Complex.normSq (umouBoxcarFourierKernel Q H r *
                umouDiscreteAdditiveExpSum Q Q c r)) := Finset.sum_le_sum h_pt
      _ = (4 / ((H : ℝ) ^ 2)) *
            W_arc.sum (fun r =>
              Complex.normSq (umouBoxcarFourierKernel Q H r *
                umouDiscreteAdditiveExpSum Q Q c r)) := by rw [← Finset.mul_sum]
      _ ≤ (4 / ((H : ℝ) ^ 2)) *
            (Finset.range Q).sum (fun r =>
              Complex.normSq (umouBoxcarFourierKernel Q H r *
                umouDiscreteAdditiveExpSum Q Q c r)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hW_sub (fun _ _ _ => Complex.normSq_nonneg _)
  have hm := mul_le_mul_of_nonneg_left h_sum_W (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (Q : ℝ))
  calc
    ((1 : ℝ) / (Q : ℝ)) * W_arc.sum (fun r => Complex.normSq (umouDiscreteAdditiveExpSum Q Q c r))
      ≤ ((1 : ℝ) / (Q : ℝ)) *
          ((4 / ((H : ℝ) ^ 2)) *
            (Finset.range Q).sum (fun r =>
              Complex.normSq (umouBoxcarFourierKernel Q H r *
                umouDiscreteAdditiveExpSum Q Q c r))) := hm
    _ = (4 / ((H : ℝ) ^ 2)) *
          (((1 : ℝ) / (Q : ℝ)) *
            (Finset.range Q).sum (fun r =>
              Complex.normSq (umouBoxcarFourierKernel Q H r *
                umouDiscreteAdditiveExpSum Q Q c r))) := by ring
    _ = (4 / ((H : ℝ) ^ 2)) *
          (Finset.range Q).sum (fun u =>
            Complex.normSq (umouCyclicShortIntervalSum Q H c u)) := by rw [h_pars_prod]

/-! ## Section 3: Pythagorean Two- & Three-Channel Orthogonal Variance Decomposition -/

/-- General complex `L²` Pythagorean identity on any `Finset`:
    if `∑_{b ∈ S} (u b * conj(v b)) = 0`, then `∑ ‖u + v‖² = ∑ ‖u‖² + ∑ ‖v‖²`. -/
theorem umou_finset_complex_pythagorean_of_orthog
    {α : Type*} (S : Finset α) (u v : α → ℂ)
    (h_orth : S.sum (fun b => u b * (starRingEnd ℂ) (v b)) = 0) :
    S.sum (fun b => Complex.normSq (u b + v b)) =
      S.sum (fun b => Complex.normSq (u b)) + S.sum (fun b => Complex.normSq (v b)) := by
  have h_pt :
      ∀ b ∈ S,
        Complex.normSq (u b + v b) =
          Complex.normSq (u b) + Complex.normSq (v b) +
            2 * (u b * (starRingEnd ℂ) (v b)).re := by
    intro b _hb
    simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [Finset.sum_congr rfl h_pt, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h_re0 : S.sum (fun b => (u b * (starRingEnd ℂ) (v b)).re) = 0 := by
    rw [← Complex.re_sum, h_orth, Complex.zero_re]
  rw [h_re0, mul_zero, add_zero]

/-- Reduced-residue empirical average `(1 / φ(q)) ∑_{b ∈ (ℤ/qℤ)^×} f(b)`. -/
noncomputable def umouReducedResidueMean (q : ℕ) (f : ℕ → ℂ) : ℂ :=
  ((Nat.totient q : ℂ))⁻¹ * (umouReducedResidues q).sum f

/-- Character projection `(1 / φ(q)) ∑_{b ∈ (ℤ/qℤ)^×} f(b) conj(χ(b))`. -/
noncomputable def umouReducedCharacterCoeff (q : ℕ) (f χ : ℕ → ℂ) : ℂ :=
  ((Nat.totient q : ℂ))⁻¹ *
    (umouReducedResidues q).sum (fun b => f b * (starRingEnd ℂ) (χ b))

/-- Theorem B2S5.3 (`umou_bridge2_stage5_pythagorean_variance_orthogonal_decomposition`):
    Unconditional Pythagorean orthogonal decomposition on `(ℤ / qℤ)^×` (`1 ≤ q`):
    (1) **Two-Channel Variance Split**:
        `∑_{b}^* ‖f(b) - M / φ(q)‖² = ∑_{b}^* ‖f(b) - f̄_q‖² + φ(q) * ‖f̄_q - M / φ(q)‖²`;
    (2) **Three-Channel Page–Deuring–Heilbronn Orthogonal Split** (extracting any zero-sum unit-modulus
        exceptional character `χ` such as the Landau–Page Siegel character):
        `rem_orth(b) := f(b) - f̄_q - c_χ χ(b)` satisfies `∑_{b}^* rem_orth(b) = 0`,
        `∑_{b}^* rem_orth(b) conj(χ(b)) = 0`,
        `∑_{b}^* ‖f(b)‖² = φ(q) ‖f̄_q‖² + φ(q) ‖c_χ‖² + ∑_{b}^* ‖rem_orth(b)‖²`, and
        `∑_{b}^* ‖rem_orth(b)‖² ≤ ∑_{b}^* ‖f(b) - f̄_q‖²`. -/
theorem umou_bridge2_stage5_pythagorean_variance_orthogonal_decomposition
    (q : ℕ) (hq : 1 ≤ q) (f : ℕ → ℂ) (M : ℂ) :
    let mean_q := umouReducedResidueMean q f
    (umouReducedResidues q).sum (fun b => f b - mean_q) = 0 ∧
    (umouReducedResidues q).sum (fun b => Complex.normSq (f b - M / (Nat.totient q : ℂ))) =
      (umouReducedResidues q).sum (fun b => Complex.normSq (f b - mean_q)) +
        (Nat.totient q : ℝ) * Complex.normSq (mean_q - M / (Nat.totient q : ℂ)) ∧
    (∀ χ : ℕ → ℂ,
      (umouReducedResidues q).sum χ = 0 →
      (∀ b ∈ umouReducedResidues q, Complex.normSq (χ b) = 1) →
      let c_chi := umouReducedCharacterCoeff q f χ
      let rem_orth := fun b => f b - mean_q - c_chi * χ b
      (umouReducedResidues q).sum rem_orth = 0 ∧
      (umouReducedResidues q).sum (fun b => rem_orth b * (starRingEnd ℂ) (χ b)) = 0 ∧
      (umouReducedResidues q).sum (fun b => Complex.normSq (f b)) =
        (Nat.totient q : ℝ) * Complex.normSq mean_q +
        (Nat.totient q : ℝ) * Complex.normSq c_chi +
        (umouReducedResidues q).sum (fun b => Complex.normSq (rem_orth b)) ∧
      (umouReducedResidues q).sum (fun b => Complex.normSq (rem_orth b)) ≤
        (umouReducedResidues q).sum (fun b => Complex.normSq (f b - mean_q))) := by
  dsimp only
  have h_phi_pos_nat : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have h_phi_ne_c : (Nat.totient q : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt h_phi_pos_nat)
  set mean_q : ℂ := umouReducedResidueMean q f
  have h_zero_sum : (umouReducedResidues q).sum (fun b => f b - mean_q) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, umou_reduced_residues_card_eq_totient,
      nsmul_eq_mul]
    dsimp [mean_q, umouReducedResidueMean]
    rw [mul_inv_cancel_left₀ h_phi_ne_c, sub_self]
  have h_two_chan :
      (umouReducedResidues q).sum (fun b => Complex.normSq (f b - M / (Nat.totient q : ℂ))) =
        (umouReducedResidues q).sum (fun b => Complex.normSq (f b - mean_q)) +
          (Nat.totient q : ℝ) * Complex.normSq (mean_q - M / (Nat.totient q : ℂ)) := by
    let u : ℕ → ℂ := fun b => f b - mean_q
    let v : ℕ → ℂ := fun _ => mean_q - M / (Nat.totient q : ℂ)
    have h_orth : (umouReducedResidues q).sum (fun b => u b * (starRingEnd ℂ) (v b)) = 0 := by
      dsimp [u, v]
      rw [← Finset.sum_mul, h_zero_sum, zero_mul]
    have h_pyth := umou_finset_complex_pythagorean_of_orthog (umouReducedResidues q) u v h_orth
    have h_lhs :
        ∀ b ∈ umouReducedResidues q, u b + v b = f b - M / (Nat.totient q : ℂ) := by
      intro b _hb; dsimp [u, v]; ring
    rw [Finset.sum_congr rfl (fun b hb => congrArg Complex.normSq (h_lhs b hb))] at h_pyth
    rw [h_pyth]
    congr 1
    dsimp [v]
    simp [Finset.sum_const, umou_reduced_residues_card_eq_totient, nsmul_eq_mul]
  refine ⟨h_zero_sum, h_two_chan, ?_⟩
  intro χ hχ_sum0 hχ_unit
  set c_chi : ℂ := umouReducedCharacterCoeff q f χ
  let rem_orth : ℕ → ℂ := fun b => f b - mean_q - c_chi * χ b
  have h_rem_sum0 : (umouReducedResidues q).sum rem_orth = 0 := by
    dsimp [rem_orth]
    rw [Finset.sum_sub_distrib, h_zero_sum, ← Finset.mul_sum, hχ_sum0, mul_zero, sub_zero]
  have h_chi_conj_sum0 : (umouReducedResidues q).sum (fun b => (starRingEnd ℂ) (χ b)) = 0 := by
    rw [← map_sum, hχ_sum0, map_zero]
  have h_chi_norm_sum :
      (umouReducedResidues q).sum (fun b => χ b * (starRingEnd ℂ) (χ b)) =
        (Nat.totient q : ℂ) := by
    have h_pt :
        ∀ b ∈ umouReducedResidues q, χ b * (starRingEnd ℂ) (χ b) = 1 := by
      intro b hb
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, hχ_unit b hb, Complex.ofReal_one]
    rw [Finset.sum_congr rfl h_pt, Finset.sum_const, umou_reduced_residues_card_eq_totient,
      nsmul_eq_mul, mul_one]
  have h_rem_orth_chi :
      (umouReducedResidues q).sum (fun b => rem_orth b * (starRingEnd ℂ) (χ b)) = 0 := by
    have h_pt :
        ∀ b ∈ umouReducedResidues q,
          rem_orth b * (starRingEnd ℂ) (χ b) =
            f b * (starRingEnd ℂ) (χ b) -
            mean_q * (starRingEnd ℂ) (χ b) -
            c_chi * (χ b * (starRingEnd ℂ) (χ b)) := by
      intro b _hb; dsimp [rem_orth]; ring
    rw [Finset.sum_congr rfl h_pt, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, h_chi_conj_sum0, mul_zero, sub_zero]
    rw [← Finset.mul_sum, h_chi_norm_sum]
    dsimp [c_chi, umouReducedCharacterCoeff]
    have h_cancel :
        ((Nat.totient q : ℂ))⁻¹ *
          (umouReducedResidues q).sum (fun b => f b * (starRingEnd ℂ) (χ b)) *
          (Nat.totient q : ℂ) =
        (umouReducedResidues q).sum (fun b => f b * (starRingEnd ℂ) (χ b)) := by
      field_simp [h_phi_ne_c]
    rw [h_cancel, sub_self]
  have h_split_var :
      (umouReducedResidues q).sum (fun b => Complex.normSq (f b - mean_q)) =
        (umouReducedResidues q).sum (fun b => Complex.normSq (rem_orth b)) +
          (Nat.totient q : ℝ) * Complex.normSq c_chi := by
    let u1 : ℕ → ℂ := rem_orth
    let v1 : ℕ → ℂ := fun b => c_chi * χ b
    have h_orth1 : (umouReducedResidues q).sum (fun b => u1 b * (starRingEnd ℂ) (v1 b)) = 0 := by
      have h_pt :
          ∀ b ∈ umouReducedResidues q,
            u1 b * (starRingEnd ℂ) (v1 b) =
              (starRingEnd ℂ) c_chi * (rem_orth b * (starRingEnd ℂ) (χ b)) := by
        intro b _hb; dsimp [u1, v1]; rw [map_mul]; ring
      rw [Finset.sum_congr rfl h_pt, ← Finset.mul_sum, h_rem_orth_chi, mul_zero]
    have h_pyth1 := umou_finset_complex_pythagorean_of_orthog (umouReducedResidues q) u1 v1 h_orth1
    have h_lhs1 : ∀ b ∈ umouReducedResidues q, u1 b + v1 b = f b - mean_q := by
      intro b _hb; dsimp [u1, v1, rem_orth]; ring
    rw [Finset.sum_congr rfl (fun b hb => congrArg Complex.normSq (h_lhs1 b hb))] at h_pyth1
    rw [h_pyth1]
    congr 1
    have h_v1 :
        ∀ b ∈ umouReducedResidues q, Complex.normSq (v1 b) = Complex.normSq c_chi := by
      intro b hb
      dsimp [v1]
      rw [Complex.normSq_mul, hχ_unit b hb, mul_one]
    rw [Finset.sum_congr rfl h_v1, Finset.sum_const, umou_reduced_residues_card_eq_totient,
      nsmul_eq_mul]
  have h_full_energy :
      (umouReducedResidues q).sum (fun b => Complex.normSq (f b)) =
        (Nat.totient q : ℝ) * Complex.normSq mean_q +
        (Nat.totient q : ℝ) * Complex.normSq c_chi +
        (umouReducedResidues q).sum (fun b => Complex.normSq (rem_orth b)) := by
    have h_m0 := h_two_chan
    let u0 : ℕ → ℂ := fun b => f b - mean_q
    let v0 : ℕ → ℂ := fun _ => mean_q
    have h_orth0 : (umouReducedResidues q).sum (fun b => u0 b * (starRingEnd ℂ) (v0 b)) = 0 := by
      dsimp [u0, v0]
      rw [← Finset.sum_mul, h_zero_sum, zero_mul]
    have h_pyth0 := umou_finset_complex_pythagorean_of_orthog (umouReducedResidues q) u0 v0 h_orth0
    have h_lhs0 : ∀ b ∈ umouReducedResidues q, u0 b + v0 b = f b := by
      intro b _hb; dsimp [u0, v0]; ring
    rw [Finset.sum_congr rfl (fun b hb => congrArg Complex.normSq (h_lhs0 b hb))] at h_pyth0
    have h_v0 :
        (umouReducedResidues q).sum (fun b => Complex.normSq (v0 b)) =
          (Nat.totient q : ℝ) * Complex.normSq mean_q := by
      dsimp [v0]
      simp [Finset.sum_const, umou_reduced_residues_card_eq_totient, nsmul_eq_mul]
    rw [h_pyth0, h_v0, h_split_var]
    ring
  have h_le_var :
      (umouReducedResidues q).sum (fun b => Complex.normSq (rem_orth b)) ≤
        (umouReducedResidues q).sum (fun b => Complex.normSq (f b - mean_q)) := by
    have h_nn : 0 ≤ (Nat.totient q : ℝ) * Complex.normSq c_chi :=
      mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
    linarith
  exact ⟨h_rem_sum0, h_rem_orth_chi, h_full_energy, h_le_var⟩

/-! ## Section 4: Golden Major-Arc Operating Point `ϖ_CGL = 71 / 168` -/

/-- Golden Bridge II major-arc cutoff exponent `ϖ_CGL = 71 / 168` (midpoint of `(5/12, 3/7)`). -/
def umouBridge2GoldenOperatingVarpiCGL : ℚ := 71 / 168

/-- Theorem B2S5.4 (`umou_bridge2_stage5_golden_operating_point_71_168`):
    Unconditional kernel certification of the golden operating point `ϖ_CGL = 71 / 168`:
    (1) Exact midpoint of MPR's `5 / 12` and Chen–Gupta–Li's `3 / 7`:
        `(5 / 12 + 3 / 7) / 2 = 71 / 168`, with symmetric bilateral clearance `+1 / 168`;
    (2) Strict Farey `1 / P²` major-arc disjointness margin: `1 - 2 * ϖ_CGL = 13 / 84 > 0`;
    (3) Strict Stage 2 singular-series polynomial tail decay: `ϖ_CGL - 1 / 3 = 5 / 56 > 0`
        (`(2n)^(1/3) / (2n)^(71/168) = (2n)^(-5/56)`);
    (4) Strict MPR minor-arc absorption margin: `1 - ϖ_CGL / 2 = 265 / 336 < 19 / 24` (`gap +1 / 336`);
    (5) Strict Chen–Gupta–Li (`A = 7 / 3`) BDH zero-density convergence:
        `1 - (7 / 3) * ϖ_CGL = 1 / 72 > 0`. -/
theorem umou_bridge2_stage5_golden_operating_point_71_168 :
    ((5 / 12 : ℚ) + (3 / 7 : ℚ)) / 2 = umouBridge2GoldenOperatingVarpiCGL ∧
    umouBridge2GoldenOperatingVarpiCGL - umouPintzMajorArcCutoffThreshold = (1 / 168 : ℚ) ∧
    (3 / 7 : ℚ) - umouBridge2GoldenOperatingVarpiCGL = (1 / 168 : ℚ) ∧
    1 - 2 * umouBridge2GoldenOperatingVarpiCGL = (13 / 84 : ℚ) ∧
    umouBridge2GoldenOperatingVarpiCGL - (1 / 3 : ℚ) = (5 / 56 : ℚ) ∧
    1 - umouBridge2GoldenOperatingVarpiCGL / 2 = (265 / 336 : ℚ) ∧
    umouMPRExpSumExponent - (1 - umouBridge2GoldenOperatingVarpiCGL / 2) = (1 / 336 : ℚ) ∧
    1 - (7 / 3 : ℚ) * umouBridge2GoldenOperatingVarpiCGL = (1 / 72 : ℚ) ∧
    (∀ X : ℝ, 1 ≤ X →
      X ^ ((1 / 3 : ℝ) - (umouBridge2GoldenOperatingVarpiCGL : ℝ)) = X ^ (-(5 / 56 : ℝ)) ∧
      X ^ (1 - (umouBridge2GoldenOperatingVarpiCGL : ℝ) / 2) ≤ X ^ (19 / 24 : ℝ)) := by
  dsimp [umouBridge2GoldenOperatingVarpiCGL, umouPintzMajorArcCutoffThreshold,
    umouMPRExpSumExponent]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  intro X hX1
  constructor
  · congr 1
    norm_num
  · apply Real.rpow_le_rpow_of_exponent_le hX1
    norm_num

/-! ## Section 5: Concrete Five-Stage Bridge II Core (`UmouBridge2CompleteFiveStageCore`) & Audit-Hardened Bridge I + II Master Theorem -/

/-- Pure-Arithmetic Five-Stage Bridge II Core (`UmouBridge2CompleteFiveStageCore`, **zero `{ι : Type*}`**):
    Packages the entire 5-stage Bridge II physical major-arc reduction on `Q = 4n + 1` at cutoff
    `P_cut n` (e.g. `⌊(2n)^(71/168)⌋` at the golden operating point `ϖ_CGL = 71 / 168`), coupling:
    - Stage 1 Page–Deuring–Heilbronn Siegel separation (`S_r`, `epsSign`, `I_siegel`);
    - Stage 2 unconditional singular-series tail decay (`(56448 / 125) * (2n)^(1/3) / P_cut n`);
    - Stage 3 discrete Archimedean `2n - 1` triangle convolution & window slack (`etaArchWin`);
    - Stage 4–5 Pythagorean non-exceptional orthogonal BDH variance `Δ_non_exc` coupled via
      `(392 / 75)(1 + log P_cut)` two-layer Cauchy–Schwarz (`umouBDHCoupledMajorError`). -/
structure UmouBridge2CompleteFiveStageCore
    (M_maj : ℕ → Finset ℕ)
    (P : ℕ)
    (P_cut : ℕ → ℕ)
    (W_arc : ℕ → ℝ)
    (Δ_non_exc : ℕ → ℕ → ℕ → ℂ)
    (S_r : Finset ℕ)
    (epsSign : ℤ)
    (I_siegel : ℕ → ℝ)
    (epsBDH etaArchWin etaTail : ℝ) : Prop where
  h_maj_subset :
    ∀ n : ℕ, 10000 ≤ 2 * n → M_maj n ⊆ Finset.range (4 * n + 1)
  hP7 : 7 ≤ P
  hS_r : ∀ p ∈ S_r, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ P
  h_eps : epsSign = 1 ∨ epsSign = -1
  hI_range :
    ∀ n : ℕ, 10000 ≤ 2 * n → 0 ≤ I_siegel n ∧ I_siegel n ≤ 1
  h_farey_disjoint_cutoff :
    ∀ n : ℕ, 10000 ≤ 2 * n →
      1 ≤ P_cut n ∧ (P_cut n) ^ 2 < 4 * n + 1
  h_stage2_tail_scale :
    ∀ n : ℕ, 10000 ≤ 2 * n →
      2 * (umouMaxEulerAtCutoff P / (P : ℝ)) +
        (56448 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P_cut n : ℝ)) ≤ etaTail
  h_stage3_arch_window_scale :
    ∀ n : ℕ, 10000 ≤ 2 * n →
      |(umouModulusTruncatedSingularSeries n (P_cut n) : ℝ)| / (5000 : ℝ) ≤ etaArchWin
  h_stage4_5_orthogonal_bdh_major :
    ∀ thetaTWF : ℝ,
      (6123 / 10000 : ℝ) ≤ thetaTWF →
      ∀ n : ℕ, 10000 ≤ 2 * n →
        umouBridge2ArchimedeanDiscreteMajorMain n (P_cut n) S_r epsSign (I_siegel n) -
          umouBDHCoupledMajorError n (P_cut n) (W_arc n)
            (umouTotalBDHVariance (P_cut n) (Δ_non_exc n)) ≤
          umouConcreteMajorArc M_maj n
  h_stage5_cgl_bdh_envelope :
    ∀ n : ℕ, 10000 ≤ 2 * n →
      umouBDHCoupledMajorError n (P_cut n) (W_arc n)
        (umouTotalBDHVariance (P_cut n) (Δ_non_exc n)) ≤
      epsBDH * (2 * n : ℝ)

/-- Theorem B2S5.5 (`umou_bridge2_five_stage_and_audit_hardened_bridge1_master_theorem`):
    Grand Synthesis uniting the **Audit-Hardened Non-Vacuous Bridge I System**
    (`UmouAnchoredGL2HeckeKuznetsovSystem` + `UmouAnchoredPhysicalDispersionTWFLevel`) with the
    **Complete Five-Stage Bridge II Major-Arc Core (`UmouBridge2CompleteFiveStageCore`)** and any
    verified minor-arc bound `∀ n, 10000 ≤ 2 * n → |umouConcreteMinorArc M_maj n| ≤ epsMinor * (2n)`:
    (1) **Type-Level Non-Vacuity**: `∀ p0, 10000 ≤ 2 * p0 → Nat.Prime p0 → (F_spec p0).Nonempty ∧ F_spec p0 ≠ ∅`;
    (2) **Physical TWF Closure**: `(6123 / 10000 : ℝ) ≤ thetaTWF`;
    (3) **Zero-Siegel-Hypothesis Off-Progression Closure**: When `etaArchWin + etaTail ≤ 1 / 1000`
        and `epsBDH + epsMinor ≤ 383 / 10000`, `0 < umouR2 n ∧ UmouStrongGoldbachAt n` holds for all
        `n ≥ 2` outside `umouInCriticalSiegelProgression`;
    (4) **Quasi-RH / Effective Siegel-Gap All-`n` Closure**: Under `β₁ ≤ 7 / 8` and
        `epsBDH + epsMinor ≤ 138 / 1000`, `(∀ n ≥ 2, 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture`. -/
theorem umou_bridge2_five_stage_and_audit_hardened_bridge1_master_theorem
    {ι : Type*}
    {F_spec : ℕ → Finset ι}
    {D_mod K_shell H_shift : ℕ → ℕ}
    {K_shell50 : ℕ → ℕ → ℕ}
    {lam_hecke : ℕ → ι → ℕ → ℝ}
    {W_base : ℕ → ι → ℝ}
    {alpha_seq : ℕ → ℕ → ℝ}
    {c_diag : ℕ → ℝ}
    {R_hol_cont : ℕ → ℕ → ℝ}
    {C_rem : ℝ}
    {M_maj : ℕ → Finset ℕ}
    {P : ℕ}
    {P_cut : ℕ → ℕ}
    {W_arc : ℕ → ℝ}
    {Δ_non_exc : ℕ → ℕ → ℕ → ℂ}
    {S_r : Finset ℕ}
    {epsSign : ℤ}
    {I_siegel : ℕ → ℝ}
    {thetaTWF epsBDH etaArchWin etaTail epsMinor : ℝ}
    (Sys : UmouAnchoredGL2HeckeKuznetsovSystem F_spec D_mod K_shell lam_hecke W_base
      alpha_seq c_diag R_hol_cont C_rem)
    (TWF : UmouAnchoredPhysicalDispersionTWFLevel F_spec D_mod H_shift K_shell50
      lam_hecke W_base thetaTWF)
    (B2 : UmouBridge2CompleteFiveStageCore M_maj P P_cut W_arc Δ_non_exc
      S_r epsSign I_siegel epsBDH etaArchWin etaTail)
    (h_minor : ∀ n : ℕ, 10000 ≤ 2 * n → |umouConcreteMinorArc M_maj n| ≤ epsMinor * (2 * n : ℝ)) :
    (∀ p0 : ℕ, 10000 ≤ 2 * p0 → Nat.Prime p0 →
      (F_spec p0).Nonempty ∧ F_spec p0 ≠ ∅ ∧ 0 < (F_spec p0).sum (W_base p0)) ∧
    (6123 / 10000 : ℝ) ≤ thetaTWF ∧
    (etaArchWin + etaTail ≤ (1 / 1000 : ℝ) →
      epsBDH + epsMinor ≤ (383 / 10000 : ℝ) →
      ∀ n : ℕ, 2 ≤ n →
        (2 * n < 10000 ∨ ¬ umouInCriticalSiegelProgression n S_r epsSign) →
        0 < umouR2 n ∧ UmouStrongGoldbachAt n) ∧
    (etaArchWin + etaTail ≤ (1 / 1000 : ℝ) →
      ∀ β₁ : ℝ, β₁ ≤ (7 / 8 : ℝ) →
        (∀ n : ℕ, 10000 ≤ 2 * n → I_siegel n ≤ (((2 * n : ℕ) : ℝ)) ^ (2 * β₁ - 2)) →
        epsBDH + epsMinor ≤ (138 / 1000 : ℝ) →
        (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture) := by
  have h_nonvac :
      ∀ p0 : ℕ, 10000 ≤ 2 * p0 → Nat.Prime p0 →
        (F_spec p0).Nonempty ∧ F_spec p0 ≠ ∅ ∧ 0 < (F_spec p0).sum (W_base p0) := by
    intro p0 h2p0 hp0
    have ha := umou_anchored_spectrum_nonempty_and_nonvacuous Sys p0 h2p0 hp0
    exact ⟨ha.1, ha.2.1, ha.2.2.1⟩
  rcases TWF with ⟨⟨C2, C4, _hC2, _hC4, h_off_bounds⟩,
    nuCubic, _C_bhkm, h_nu0, h_nu_hi, _hC_pos, _h_phys50, h_twf_le⟩
  have h_score := umou_bridge1_five_stage_complete_quantitative_scoreboard
  have h_nu := h_score.2.2.2.2.2.2.2.2 nuCubic h_nu0 h_nu_hi
  dsimp only at h_nu
  have h_twf_ge : (6123 / 10000 : ℝ) ≤ thetaTWF := le_trans h_nu.2.2.2 h_twf_le
  have h_bdh_core :
      UmouBridge2Stage4BDHVarianceCore F_spec (fun n j => lam_hecke n j n) W_base C2 C4
        M_maj P P_cut W_arc Δ_non_exc S_r epsSign I_siegel
        nuCubic thetaTWF epsBDH etaArchWin etaTail epsMinor := by
    refine
      { h_maj_subset := B2.h_maj_subset
        h_stage1_sym2_offdiag := ?_
        h_stage1_sym4_offdiag := ?_
        h_stage3_bhkm_dual_cubic_bound := ⟨h_nu0, h_nu_hi⟩
        h_na_stripped_twf_transfer := fun _ => h_twf_le
        hP7 := B2.hP7
        hS_r := B2.hS_r
        h_eps := B2.h_eps
        hI_range := B2.hI_range
        h_cutoff_scale := fun n h2n =>
          ⟨(B2.h_farey_disjoint_cutoff n h2n).1, B2.h_stage2_tail_scale n h2n⟩
        h_arch_window_scale := B2.h_stage3_arch_window_scale
        h_bdh_transfer_to_major := B2.h_stage4_5_orthogonal_bdh_major thetaTWF
        h_bdh_variance_envelope := B2.h_stage5_cgl_bdh_envelope
        h_bridge3_minor_arc := fun _ => h_minor }
    · intro n hn hp
      have ha := umou_anchored_spectrum_nonempty_and_nonvacuous Sys n hn hp
      have h_fam := Sys.h_gl2_hecke_family n hn hp
      have h_pt :
          ∀ j ∈ F_spec n,
            ((lam_hecke n j n) ^ 2 - 1) * W_base n j =
              lam_hecke n j (n ^ 2) * W_base n j := by
        intro j _hj
        rw [(umou_hecke_recurrence_implies_sym2_sym4_identities
          (D_mod n) (lam_hecke n) h_fam j n hp ha.2.2.2.2.1).1]
      rw [Finset.sum_congr rfl h_pt]
      exact (h_off_bounds n hn hp).1
    · intro n hn hp
      have ha := umou_anchored_spectrum_nonempty_and_nonvacuous Sys n hn hp
      have h_fam := Sys.h_gl2_hecke_family n hn hp
      have h_pt :
          ∀ j ∈ F_spec n,
            ((lam_hecke n j n) ^ 4 - 3 * (lam_hecke n j n) ^ 2 + 1) * W_base n j =
              lam_hecke n j (n ^ 4) * W_base n j := by
        intro j _hj
        rw [(umou_hecke_recurrence_implies_sym2_sym4_identities
          (D_mod n) (lam_hecke n) h_fam j n hp ha.2.2.2.2.1).2.2.1]
      rw [Finset.sum_congr rfl h_pt]
      exact (h_off_bounds n hn hp).2
  have h_s4 :=
    umou_bridge2_stage4_bdh_variance_discharges_stage3_ap_core
      F_spec (fun n j => lam_hecke n j n) W_base C2 C4
      M_maj P P_cut W_arc Δ_non_exc S_r epsSign I_siegel
      nuCubic thetaTWF epsBDH etaArchWin etaTail epsMinor h_bdh_core
  exact ⟨h_nonvac, h_twf_ge, h_s4.2.1, h_s4.2.2⟩

end Goldbach.UmouBridge2Stage5FareyLargeSieveGallagherAndBridge2MasterTheorem
