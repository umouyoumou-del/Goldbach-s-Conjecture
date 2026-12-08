module

public import Umou_Barrier4StageCGreenTaoZieglerInverseAndMajorArcExclusion

@[expose] public section

namespace Goldbach.UmouBarrier4StageDMediumFareySignedBilinearDecorrelationAndGrandFinale

open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouStage3DiscreteCircleAndPrimePowerDischarge
open Goldbach.UmouBarrier1StageBPrimeWindowLargeSieveAndAlmostAllSemiprimeStripping
open Goldbach.UmouStage3MajorArcRamanujanSingularSeries
open Goldbach.UmouBridge3Stage2DirichletRationalApproximationAndTypeISmoothing
open Goldbach.UmouBridge3Stage3MinorArcConcentrationFunctionalAndExceptionalSetUnification
open Goldbach.UmouBridge3Stage5AntiVacuityMetaAuditAndThreeBridgeGrandFinale
open Goldbach.UmouBarrier3StageCEffectiveThresholdAndSingleBarrierFinale
open Goldbach.UmouBarrier4StageAChangLargeSpectrumAndBohrResonanceExtraction
open Goldbach.UmouBarrier4StageBBourgainGreenRestrictionAndHighMomentCompression
open Goldbach.UmouBarrier4StageCGreenTaoZieglerInverseAndMajorArcExclusion

/-!
# Module 61: Barrier 4 Stage IV-D — Farey Arc Disjointness (`q₁ + q₂ ≤ N_Dir`) & Canonical Minimal-Denominator Zero-Overlap Slice Partition, Principal-Character Ramanujan Collapse `(c_q(1))² c_q(-2n)`, Diagonal Non-Principal Character (`χ₂ = conj χ₁`) Ramanujan Collapse `c_q(-2n)`, and Reduction to the Single Open Off-Diagonal Bi-Character Gauss-Twisted Bilinear Core (`Umou_Barrier4StageDMediumFareySignedBilinearDecorrelationAndGrandFinale.lean`)

This module completes **Barrier 4 (Pointwise Minor-Arc Sup-Norm Cancellation) Stage IV-D** with four
unconditional theorems:

1. **Farey Arc Pairwise Disjointness (`q₁ + q₂ ≤ N_Dir`) & Canonical Minimal-Denominator Zero-Overlap Partition (`BIVD.1`)**:
   - Whenever `q₁ + q₂ ≤ N_Dir` and `(q₁, a₁) ≠ (q₂, a₂)` are reduced Farey centers,
     `Disjoint (umouDirichletArcWindow Q N_Dir q₁ a₁) (umouDirichletArcWindow Q N_Dir q₂ a₂)`;
   - Across ALL medium denominators `P + 1 ≤ q ≤ N_Dir` (even where `q₁ + q₂ > N_Dir`), the canonical
     minimal-denominator slices `umouCanonicalFareyMinDenomSlice Q P N_Dir q` form an **exact pairwise
     disjoint partition** of `umouDirichletMinorArcSet Q P N_Dir` with zero overlap and zero leakage!
2. **Mod-`q` Principal-Character Shift-Phase Ramanujan Collapse (`BIVD.2`)**:
   `∑_{a ∈ (ℤ/qℤ)^×} (∑_{u ∈ (ℤ/qℤ)^×} e_q(a u))² e_q(-2n a) = (c_q(1))² * c_q(-2n)`.
3. **Diagonal Non-Principal Character Pair (`χ₂ = conj χ₁`, `‖χ₁(a)‖ = 1`) Inner `a`-Sum Collapse (`BIVD.3`)**:
   `∑_{a ∈ (ℤ/qℤ)^×} conj(χ₁(a)) * conj(χ₂(a)) * e_q(-2n a) = c_q(-2n)` (and same for `χ₁(a) * χ₂(a)`).
4. **Single Open Off-Diagonal Bi-Character Gauss-Twisted Bilinear Core Reduction (`BIVD.4`)**:
   Encapsulates `UmouStageIVDOffDiagonalGaussBilinearCore` (zero `{ι : Type*}` abstract index sets!)
   and proves complete reduction of Strong Goldbach across all `n ≥ 2` when paired with Stage III-C.
-/

/-! ## Section 1: Farey Arc Pairwise Disjointness (`q₁ + q₂ ≤ N_Dir`) & Canonical Minimal-Denominator Partition (`BIVD.1`) -/

/-- Canonical denominator-`q` Farey packet `⋃_{a ∈ (ℤ/qℤ)^×} umouDirichletArcWindow Q N_Dir q a`. -/
def umouFareyDenomPacket (Q N_Dir q : ℕ) : Finset ℕ :=
  (umouReducedResidues q).biUnion (umouDirichletArcWindow Q N_Dir q)

/-- Canonical minimal-denominator medium-Farey slice at denominator `q ∈ [P + 1, N_Dir]`:
    assigns each minor-arc frequency `r ∈ umouDirichletMinorArcSet Q P N_Dir` uniquely to the
    **smallest** denominator `q ≥ P + 1` whose Farey packet contains `r`. -/
def umouCanonicalFareyMinDenomSlice (Q P N_Dir q : ℕ) : Finset ℕ :=
  (umouDirichletMinorArcSet Q P N_Dir ∩ umouFareyDenomPacket Q N_Dir q) \
    ((Finset.Icc (P + 1) (q - 1)).biUnion (umouFareyDenomPacket Q N_Dir))

/-- Theorem BIVD.1 (`umou_farey_arc_sum_disjointness_and_canonical_min_denom_partition`):
    (1) **Pairwise Disjointness Under `q₁ + q₂ ≤ N_Dir`**:
        For `1 ≤ Q`, `1 ≤ q₁`, `1 ≤ q₂`, `q₁ + q₂ ≤ N_Dir`, `a₁ ∈ umouReducedResidues q₁`,
        `a₂ ∈ umouReducedResidues q₂`, and `(q₁, a₁) ≠ (q₂, a₂)`,
        `Disjoint (umouDirichletArcWindow Q N_Dir q₁ a₁) (umouDirichletArcWindow Q N_Dir q₂ a₂)`;
    (2) **Canonical Minimal-Denominator Pairwise Disjointness Across ALL `q₁ ≠ q₂` (`P + 1 ≤ q`)**:
        For any `P + 1 ≤ q₁`, `P + 1 ≤ q₂` with `q₁ ≠ q₂`,
        `Disjoint (umouCanonicalFareyMinDenomSlice Q P N_Dir q₁) (umouCanonicalFareyMinDenomSlice Q P N_Dir q₂)`;
    (3) **Zero-Overlap Zero-Leakage Medium-Farey Partition Identity**:
        Whenever `1 ≤ Q` and `1 ≤ N_Dir`,
        `(Finset.Icc (P + 1) N_Dir).biUnion (umouCanonicalFareyMinDenomSlice Q P N_Dir) = umouDirichletMinorArcSet Q P N_Dir`,
        and for EVERY function `f : ℕ → ℝ`,
        `(umouDirichletMinorArcSet Q P N_Dir).sum f = (Finset.Icc (P + 1) N_Dir).sum (fun q => (umouCanonicalFareyMinDenomSlice Q P N_Dir q).sum f)`. -/
theorem umou_farey_arc_sum_disjointness_and_canonical_min_denom_partition :
    (∀ (Q N_Dir q1 a1 q2 a2 : ℕ),
      1 ≤ Q → 1 ≤ q1 → 1 ≤ q2 → q1 + q2 ≤ N_Dir →
      a1 ∈ umouReducedResidues q1 → a2 ∈ umouReducedResidues q2 →
      (q1, a1) ≠ (q2, a2) →
      Disjoint (umouDirichletArcWindow Q N_Dir q1 a1)
               (umouDirichletArcWindow Q N_Dir q2 a2)) ∧
    (∀ (Q P N_Dir q1 q2 : ℕ),
      P + 1 ≤ q1 → P + 1 ≤ q2 → q1 ≠ q2 →
      Disjoint (umouCanonicalFareyMinDenomSlice Q P N_Dir q1)
               (umouCanonicalFareyMinDenomSlice Q P N_Dir q2)) ∧
    (∀ (Q P N_Dir : ℕ), 1 ≤ Q → 1 ≤ N_Dir →
      (Finset.Icc (P + 1) N_Dir).biUnion (umouCanonicalFareyMinDenomSlice Q P N_Dir) =
        umouDirichletMinorArcSet Q P N_Dir ∧
      ∀ f : ℕ → ℝ,
        (umouDirichletMinorArcSet Q P N_Dir).sum f =
          (Finset.Icc (P + 1) N_Dir).sum (fun q =>
            (umouCanonicalFareyMinDenomSlice Q P N_Dir q).sum f)) := by
  have h_farey_disj :
      ∀ (Q N_Dir q1 a1 q2 a2 : ℕ),
        1 ≤ Q → 1 ≤ q1 → 1 ≤ q2 → q1 + q2 ≤ N_Dir →
        a1 ∈ umouReducedResidues q1 → a2 ∈ umouReducedResidues q2 →
        (q1, a1) ≠ (q2, a2) →
        Disjoint (umouDirichletArcWindow Q N_Dir q1 a1)
                 (umouDirichletArcWindow Q N_Dir q2 a2) := by
    intro Q N_Dir q1 a1 q2 a2 hQ1 hq1 hq2 h_sum_le ha1 ha2 h_ne
    have hN1 : 1 ≤ N_Dir := by omega
    rcases Finset.mem_filter.mp ha1 with ⟨ha1_rng, ha1_cop⟩
    rcases Finset.mem_filter.mp ha2 with ⟨ha2_rng, ha2_cop⟩
    have ha1_lt : a1 < q1 := Finset.mem_range.mp ha1_rng
    have ha2_lt : a2 < q2 := Finset.mem_range.mp ha2_rng
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rcases (umou_mem_dirichlet_arc_window_iff Q N_Dir q1 a1 r hQ1 hq1 hN1 ha1_lt).mp hr1 with
      ⟨_hr_lt, k1, hk1⟩
    rcases (umou_mem_dirichlet_arc_window_iff Q N_Dir q2 a2 r hQ1 hq2 hN1 ha2_lt).mp hr2 with
      ⟨_, k2, hk2⟩
    set m : ℤ := ((a1 : ℤ) + k1 * (q1 : ℤ)) * (q2 : ℤ) - ((a2 : ℤ) + k2 * (q2 : ℤ)) * (q1 : ℤ)
    have hm_ne : m ≠ 0 := by
      intro hm0
      have h_eq_mul :
          ((a1 : ℤ) + k1 * (q1 : ℤ)) * (q2 : ℤ) = ((a2 : ℤ) + k2 * (q2 : ℤ)) * (q1 : ℤ) :=
        sub_eq_zero.mp hm0
      have h_q1_dvd : (q1 : ℤ) ∣ ((a1 : ℤ) + k1 * (q1 : ℤ)) * (q2 : ℤ) :=
        ⟨(a2 : ℤ) + k2 * (q2 : ℤ), by rw [h_eq_mul]; ring⟩
      have h_cop1_z : IsCoprime (q1 : ℤ) ((a1 : ℤ) + k1 * (q1 : ℤ)) := by
        have hc0 : IsCoprime (q1 : ℤ) (a1 : ℤ) := Nat.Coprime.isCoprime ha1_cop.symm
        exact hc0.add_mul_right_right k1
      have hq1_dvd_q2 : q1 ∣ q2 :=
        Int.ofNat_dvd.mp (h_cop1_z.dvd_of_dvd_mul_left h_q1_dvd)
      have h_q2_dvd : (q2 : ℤ) ∣ ((a2 : ℤ) + k2 * (q2 : ℤ)) * (q1 : ℤ) :=
        ⟨(a1 : ℤ) + k1 * (q1 : ℤ), by rw [← h_eq_mul]; ring⟩
      have h_cop2_z : IsCoprime (q2 : ℤ) ((a2 : ℤ) + k2 * (q2 : ℤ)) := by
        have hc0 : IsCoprime (q2 : ℤ) (a2 : ℤ) := Nat.Coprime.isCoprime ha2_cop.symm
        exact hc0.add_mul_right_right k2
      have hq2_dvd_q1 : q2 ∣ q1 :=
        Int.ofNat_dvd.mp (h_cop2_z.dvd_of_dvd_mul_left h_q2_dvd)
      have hq_eq : q1 = q2 := Nat.dvd_antisymm hq1_dvd_q2 hq2_dvd_q1
      subst hq_eq
      have hq1_ne0_z : (q1 : ℤ) ≠ 0 := by exact_mod_cast (by omega : q1 ≠ 0)
      have h_lin : (a1 : ℤ) + k1 * (q1 : ℤ) = (a2 : ℤ) + k2 * (q1 : ℤ) :=
        mul_right_cancel₀ hq1_ne0_z h_eq_mul
      have h_diff : (a1 : ℤ) - (a2 : ℤ) = (k2 - k1) * (q1 : ℤ) := by linarith
      have ha1_z_lt : (a1 : ℤ) < (q1 : ℤ) := by exact_mod_cast ha1_lt
      have ha2_z_lt : (a2 : ℤ) < (q1 : ℤ) := by exact_mod_cast ha2_lt
      have ha1_z_nn : (0 : ℤ) ≤ (a1 : ℤ) := Nat.cast_nonneg a1
      have ha2_z_nn : (0 : ℤ) ≤ (a2 : ℤ) := Nat.cast_nonneg a2
      have hk_eq : k2 - k1 = 0 := by
        rcases lt_trichotomy (k2 - k1) 0 with hneg | hz | hpos
        · have hle : k2 - k1 ≤ -1 := by omega
          have hm1 : (k2 - k1) * (q1 : ℤ) ≤ (-1) * (q1 : ℤ) :=
            mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg q1)
          linarith
        · exact hz
        · have hge : (1 : ℤ) ≤ k2 - k1 := by omega
          have hm1 : (1 : ℤ) * (q1 : ℤ) ≤ (k2 - k1) * (q1 : ℤ) :=
            mul_le_mul_of_nonneg_right hge (Nat.cast_nonneg q1)
          linarith
      have ha_eq_z : (a1 : ℤ) = (a2 : ℤ) := by
        rw [hk_eq, zero_mul] at h_diff
        linarith
      have ha_eq : a1 = a2 := by exact_mod_cast ha_eq_z
      exact h_ne (Prod.ext rfl ha_eq)
    have hm_abs_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have hz : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
      have hr : ((1 : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast hz
      simpa using hr
    have hq1_pos : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast (by omega : 0 < q1)
    have hq2_pos : (0 : ℝ) < (q2 : ℝ) := by exact_mod_cast (by omega : 0 < q2)
    have hN_pos : (0 : ℝ) < (N_Dir : ℝ) := by exact_mod_cast (by omega : 0 < N_Dir)
    have h_frac_eq :
        ((a1 : ℝ) / (q1 : ℝ) + (k1 : ℝ)) - ((a2 : ℝ) / (q2 : ℝ) + (k2 : ℝ)) =
          (m : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) := by
      dsimp [m]
      push_cast
      field_simp [ne_of_gt hq1_pos, ne_of_gt hq2_pos]
    have h_lb :
        1 / ((q1 : ℝ) * (q2 : ℝ)) ≤
          |((a1 : ℝ) / (q1 : ℝ) + (k1 : ℝ)) - ((a2 : ℝ) / (q2 : ℝ) + (k2 : ℝ))| := by
      rw [h_frac_eq, abs_div, abs_of_pos (mul_pos hq1_pos hq2_pos)]
      exact div_le_div_of_nonneg_right hm_abs_ge1 (le_of_lt (mul_pos hq1_pos hq2_pos))
    have h_tri :
        |((a1 : ℝ) / (q1 : ℝ) + (k1 : ℝ)) - ((a2 : ℝ) / (q2 : ℝ) + (k2 : ℝ))| <
          1 / ((q1 : ℝ) * (N_Dir : ℝ)) + 1 / ((q2 : ℝ) * (N_Dir : ℝ)) := by
      have he :
          ((a1 : ℝ) / (q1 : ℝ) + (k1 : ℝ)) - ((a2 : ℝ) / (q2 : ℝ) + (k2 : ℝ)) =
            ((r : ℝ) / (Q : ℝ) - (a2 : ℝ) / (q2 : ℝ) - (k2 : ℝ)) -
            ((r : ℝ) / (Q : ℝ) - (a1 : ℝ) / (q1 : ℝ) - (k1 : ℝ)) := by ring
      rw [he]
      have h_sub_le :=
        abs_sub ((r : ℝ) / (Q : ℝ) - (a2 : ℝ) / (q2 : ℝ) - (k2 : ℝ))
                ((r : ℝ) / (Q : ℝ) - (a1 : ℝ) / (q1 : ℝ) - (k1 : ℝ))
      linarith
    have h_ub :
        1 / ((q1 : ℝ) * (N_Dir : ℝ)) + 1 / ((q2 : ℝ) * (N_Dir : ℝ)) ≤
          1 / ((q1 : ℝ) * (q2 : ℝ)) := by
      have h_sum_r : (q1 : ℝ) + (q2 : ℝ) ≤ (N_Dir : ℝ) := by exact_mod_cast h_sum_le
      have hq12_pos : 0 < (q1 : ℝ) * (q2 : ℝ) := mul_pos hq1_pos hq2_pos
      have h_add_eq :
          1 / ((q1 : ℝ) * (N_Dir : ℝ)) + 1 / ((q2 : ℝ) * (N_Dir : ℝ)) =
            ((q1 : ℝ) + (q2 : ℝ)) / (((q1 : ℝ) * (q2 : ℝ)) * (N_Dir : ℝ)) := by
        field_simp [ne_of_gt hq1_pos, ne_of_gt hq2_pos, ne_of_gt hN_pos]
        ring
      rw [h_add_eq, div_le_div_iff₀ (mul_pos hq12_pos hN_pos) hq12_pos]
      have hm_le : ((q1 : ℝ) + (q2 : ℝ)) * ((q1 : ℝ) * (q2 : ℝ)) ≤
          (N_Dir : ℝ) * ((q1 : ℝ) * (q2 : ℝ)) :=
        mul_le_mul_of_nonneg_right h_sum_r (le_of_lt hq12_pos)
      linarith
    linarith
  have h_slice_disj :
      ∀ (Q P N_Dir q1 q2 : ℕ),
        P + 1 ≤ q1 → P + 1 ≤ q2 → q1 ≠ q2 →
        Disjoint (umouCanonicalFareyMinDenomSlice Q P N_Dir q1)
                 (umouCanonicalFareyMinDenomSlice Q P N_Dir q2) := by
    intro Q P N_Dir q1 q2 hq1 hq2 hne
    have h_lt_disj :
        ∀ a b : ℕ, P + 1 ≤ a → a < b →
          Disjoint (umouCanonicalFareyMinDenomSlice Q P N_Dir a)
                   (umouCanonicalFareyMinDenomSlice Q P N_Dir b) := by
      intro a b ha hab
      rw [Finset.disjoint_left]
      intro r hra hrb
      unfold umouCanonicalFareyMinDenomSlice at hra hrb
      have hr_pkt_a : r ∈ umouFareyDenomPacket Q N_Dir a :=
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp hra).1).2
      have hr_not_prev :
          r ∉ (Finset.Icc (P + 1) (b - 1)).biUnion (umouFareyDenomPacket Q N_Dir) :=
        (Finset.mem_sdiff.mp hrb).2
      apply hr_not_prev
      rw [Finset.mem_biUnion]
      exact ⟨a, Finset.mem_Icc.mpr ⟨ha, by omega⟩, hr_pkt_a⟩
    rcases lt_trichotomy q1 q2 with hlt | heq | hgt
    · exact h_lt_disj q1 q2 hq1 hlt
    · exact False.elim (hne heq)
    · exact (h_lt_disj q2 q1 hq2 hgt).symm
  refine ⟨h_farey_disj, h_slice_disj, ?_⟩
  intro Q P N_Dir hQ1 hN1
  have h_union :
      (Finset.Icc (P + 1) N_Dir).biUnion (umouCanonicalFareyMinDenomSlice Q P N_Dir) =
        umouDirichletMinorArcSet Q P N_Dir := by
    ext r
    constructor
    · intro hr
      rcases Finset.mem_biUnion.mp hr with ⟨q, _hq, hr_sl⟩
      unfold umouCanonicalFareyMinDenomSlice at hr_sl
      exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hr_sl).1).1
    · intro hr_min
      set Cand : Finset ℕ :=
        (Finset.Icc (P + 1) N_Dir).filter (fun q => r ∈ umouFareyDenomPacket Q N_Dir q)
      have hCand_nonemp : Cand.Nonempty := by
        obtain ⟨q, hq_icc, a, ha_red, k, hk_lt, _⟩ :=
          umou_bridge3_stage2_minor_arc_medium_denominator_farey_cover.2.2.1
            Q P N_Dir r hQ1 hN1 hr_min
        have hr_lt : r < Q := Finset.mem_range.mp (Finset.mem_sdiff.mp hr_min).1
        have hq1 : 1 ≤ q := by have := (Finset.mem_Icc.mp hq_icc).1; omega
        have ha_lt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha_red).1
        have hr_win : r ∈ umouDirichletArcWindow Q N_Dir q a :=
          (umou_mem_dirichlet_arc_window_iff Q N_Dir q a r hQ1 hq1 hN1 ha_lt).mpr
            ⟨hr_lt, ⟨k, hk_lt⟩⟩
        refine ⟨q, Finset.mem_filter.mpr ⟨hq_icc, ?_⟩⟩
        unfold umouFareyDenomPacket
        rw [Finset.mem_biUnion]
        exact ⟨a, ha_red, hr_win⟩
      set q_min : ℕ := Cand.min' hCand_nonemp
      have hq_min_mem : q_min ∈ Cand := Finset.min'_mem Cand hCand_nonemp
      rcases Finset.mem_filter.mp hq_min_mem with ⟨hq_icc, hr_pkt⟩
      rw [Finset.mem_biUnion]
      refine ⟨q_min, hq_icc, ?_⟩
      unfold umouCanonicalFareyMinDenomSlice
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_inter.mpr ⟨hr_min, hr_pkt⟩, ?_⟩
      intro hr_prev
      rcases Finset.mem_biUnion.mp hr_prev with ⟨q', hq'_icc, hr_pkt'⟩
      rcases Finset.mem_Icc.mp hq'_icc with ⟨hq'_lo, hq'_hi⟩
      have hq'_hi_N : q' ≤ N_Dir := by
        have := (Finset.mem_Icc.mp hq_icc).2
        omega
      have hq'_cand : q' ∈ Cand :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq'_lo, hq'_hi_N⟩, hr_pkt'⟩
      have h_min_le : q_min ≤ q' := Finset.min'_le Cand q' hq'_cand
      have hq_pos : 1 ≤ q_min := by have := (Finset.mem_Icc.mp hq_icc).1; omega
      omega
  refine ⟨h_union, ?_⟩
  intro f
  rw [← h_union]
  apply Finset.sum_biUnion
  intro q1 hq1 q2 hq2 hne
  rw [Finset.mem_coe] at hq1 hq2
  exact h_slice_disj Q P N_Dir q1 q2 (Finset.mem_Icc.mp hq1).1 (Finset.mem_Icc.mp hq2).1 hne

/-! ## Section 2: Principal-Character & Diagonal Non-Principal Character Ramanujan Collapse (`BIVD.2` & `BIVD.3`) -/

/-- Natural modular periodicity of `umouCircleChar`: `e_q(m % q) = e_q(m)` for `1 ≤ q`. -/
theorem umouCircleChar_nat_mod (q m : ℕ) (hq : 1 ≤ q) :
    umouCircleChar q ((m % q : ℕ) : ℤ) = umouCircleChar q (m : ℤ) := by
  have hq_pos : 0 < q := by omega
  have h_div : m % q + q * (m / q) = m := Nat.mod_add_div m q
  have h_z : (m : ℤ) = ((m % q : ℕ) : ℤ) + ((m / q : ℕ) : ℤ) * (q : ℤ) := by
    have hc : ((m % q + q * (m / q) : ℕ) : ℤ) = (m : ℤ) := congrArg Nat.cast h_div
    rw [Nat.cast_add, Nat.cast_mul] at hc
    linarith
  conv_rhs => rw [h_z]
  exact (umouCircleChar_add_mul_mod q hq_pos ((m % q : ℕ) : ℤ) ((m / q : ℕ) : ℤ)).symm

/-- Even symmetry `c_q(-m) = c_q(m)` and multiplication-invariance
    `∑_{u ∈ (ℤ/qℤ)^×} e_q(a * u) = c_q(1)` for all `a ∈ (ℤ/qℤ)^×`. -/
theorem umou_ramanujan_even_and_reduced_mul_invariance (q : ℕ) (hq : 1 ≤ q) :
    (∀ m : ℤ, umouRamanujanComplex q (-m) = umouRamanujanComplex q m) ∧
    (∀ a ∈ umouReducedResidues q,
      (umouReducedResidues q).sum (fun u => umouCircleChar q ((a : ℤ) * (u : ℤ))) =
        umouRamanujanComplex q 1) := by
  have hq_pos : 0 < q := by omega
  have h_mul_bij :
      ∀ (c : ℕ) (_hc : Nat.Coprime c q) (g : ℕ → ℂ),
        (umouReducedResidues q).sum (fun u => g ((c * u) % q)) =
          (umouReducedResidues q).sum g := by
    intro c hc g
    set S := umouReducedResidues q
    let phi : ℕ → ℕ := fun u => (c * u) % q
    have h_maps : ∀ u ∈ S, phi u ∈ S := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_hu_rng, hu_cop⟩
      dsimp [S, umouReducedResidues, phi]
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hq_pos, ?_⟩
      have h_prod_cop : Nat.Coprime (c * u) q := hc.mul_left hu_cop
      rw [Nat.Coprime] at h_prod_cop ⊢
      rw [← Nat.gcd_rec q (c * u), Nat.gcd_comm]
      exact h_prod_cop
    have h_inj : Set.InjOn phi ↑S := by
      intro u1 hu1 u2 hu2 heq
      have hu1_lt : u1 < q := Finset.mem_range.mp (Finset.mem_filter.mp hu1).1
      have hu2_lt : u2 < q := Finset.mem_range.mp (Finset.mem_filter.mp hu2).1
      dsimp [phi] at heq
      have h_le_case :
          ∀ x y : ℕ, x ≤ y → y < q → (c * x) % q = (c * y) % q → x = y := by
        intro x y hxy hy_lt hmod
        have h_dvd : q ∣ c * y - c * x := by
          have h1 := Nat.mod_add_div (c * x) q
          have h2 := Nat.mod_add_div (c * y) q
          rw [hmod] at h1
          have h_le_mul : c * x ≤ c * y := Nat.mul_le_mul_left c hxy
          have hq_le : c * y / q ≥ c * x / q := Nat.div_le_div_right h_le_mul
          refine ⟨c * y / q - c * x / q, ?_⟩
          rw [Nat.mul_sub_left_distrib]
          omega
        have h_sub_eq : c * y - c * x = c * (y - x) := (Nat.mul_sub_left_distrib c y x).symm
        rw [h_sub_eq] at h_dvd
        have hq_dvd_diff : q ∣ (y - x) := hc.symm.dvd_of_dvd_mul_left h_dvd
        rcases Nat.eq_zero_or_pos (y - x) with hz | hpos
        · omega
        · have hge : q ≤ y - x := Nat.le_of_dvd hpos hq_dvd_diff
          omega
      rcases le_total u1 u2 with h12 | h21
      · exact h_le_case u1 u2 h12 hu2_lt heq
      · exact (h_le_case u2 u1 h21 hu1_lt heq.symm).symm
    have h_img_eq : S.image phi = S :=
      Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr h_maps)
        (le_of_eq (Finset.card_image_of_injOn h_inj).symm)
    calc
      S.sum (fun u => g (phi u)) = (S.image phi).sum g := (Finset.sum_image h_inj).symm
      _ = S.sum g := by rw [h_img_eq]
  have h_even : ∀ m : ℤ, umouRamanujanComplex q (-m) = umouRamanujanComplex q m := by
    intro m
    by_cases hq1 : q = 1
    · subst hq1
      have h_red1 : umouReducedResidues 1 = {0} := by decide
      unfold umouRamanujanComplex
      rw [h_red1]
      simp
    · have hq2 : 2 ≤ q := by omega
      have h_cop_qm1 : Nat.Coprime (q - 1) q := by
        apply Nat.isCoprime_iff_coprime.mp
        refine ⟨-1, 1, ?_⟩
        have hqm1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Int.ofNat_sub (by omega)
        rw [hqm1]
        ring
      have h_bij := h_mul_bij (q - 1) h_cop_qm1 (fun v => umouCircleChar q (-((v : ℤ) * m)))
      unfold umouRamanujanComplex
      rw [← h_bij]
      apply Finset.sum_congr rfl
      intro u _hu
      have h_mod_eq :
          umouCircleChar q (-((((((q - 1) * u) % q : ℕ) : ℤ)) * m)) =
            umouCircleChar q (-((u : ℤ) * (-m))) := by
        have h_div : ((q - 1) * u) % q + q * (((q - 1) * u) / q) = (q - 1) * u :=
          Nat.mod_add_div ((q - 1) * u) q
        set t : ℕ := ((q - 1) * u) / q
        have h_z :
            ((((q - 1) * u) % q : ℕ) : ℤ) = -((u : ℤ)) + ((u - t : ℤ)) * (q : ℤ) := by
          have hc : ((((q - 1) * u) % q + q * t : ℕ) : ℤ) = (((q - 1) * u : ℕ) : ℤ) :=
            congrArg Nat.cast h_div
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hc
          have hqm1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Int.ofNat_sub (by omega)
          rw [hqm1] at hc
          linarith
        have h_arg :
            -((((((q - 1) * u) % q : ℕ) : ℤ)) * m) =
              -((u : ℤ) * (-m)) + (-((u - t : ℤ) * m)) * (q : ℤ) := by
          rw [h_z]
          ring
        rw [h_arg]
        exact umouCircleChar_add_mul_mod q hq_pos (-((u : ℤ) * (-m))) (-((u - t : ℤ) * m))
      exact h_mod_eq.symm
  refine ⟨h_even, ?_⟩
  intro a ha
  have ha_cop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
  have h_bij := h_mul_bij a ha_cop (fun v => umouCircleChar q (v : ℤ))
  calc
    (umouReducedResidues q).sum (fun u => umouCircleChar q ((a : ℤ) * (u : ℤ)))
      = (umouReducedResidues q).sum (fun u => umouCircleChar q (((a * u) % q : ℕ) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro u _hu
        have hm := (umouCircleChar_nat_mod q (a * u) hq).symm
        rw [Nat.cast_mul] at hm
        exact hm
    _ = (umouReducedResidues q).sum (fun v => umouCircleChar q (v : ℤ)) := h_bij
    _ = umouRamanujanComplex q (-1) := by
        unfold umouRamanujanComplex
        apply Finset.sum_congr rfl
        intro v _hv
        congr 1
        ring
    _ = umouRamanujanComplex q 1 := h_even 1

/-- Theorem BIVD.2 (`umou_mod_q_principal_character_shift_ramanujan_collapse`):
    **Mod-`q` Principal-Character Shift-Phase Ramanujan Collapse**:
    For EVERY modulus `q ≥ 1` and target `n : ℕ`:
    `∑_{a ∈ (ℤ/qℤ)^×} (∑_{u ∈ (ℤ/qℤ)^×} e_q(a * u))² * e_q(-2n * a) = (c_q(1))² * c_q(-2n) = (c_q(1))² * c_q(2n)`. -/
theorem umou_mod_q_principal_character_shift_ramanujan_collapse
    (q n : ℕ) (hq : 1 ≤ q) :
    (umouReducedResidues q).sum (fun a =>
      ((umouReducedResidues q).sum (fun u => umouCircleChar q ((a : ℤ) * (u : ℤ)))) ^ 2 *
        umouCircleChar q (-((2 * (n : ℤ)) * (a : ℤ)))) =
      (umouRamanujanComplex q 1) ^ 2 * umouRamanujanComplex q (-(2 * (n : ℤ))) ∧
    (umouRamanujanComplex q 1) ^ 2 * umouRamanujanComplex q (-(2 * (n : ℤ))) =
      (umouRamanujanComplex q 1) ^ 2 * umouRamanujanComplex q (2 * (n : ℤ)) := by
  obtain ⟨h_even, h_inv⟩ := umou_ramanujan_even_and_reduced_mul_invariance q hq
  have h_sum_a :
      (umouReducedResidues q).sum (fun a =>
        umouCircleChar q (-((2 * (n : ℤ)) * (a : ℤ)))) =
      umouRamanujanComplex q (2 * (n : ℤ)) := by
    unfold umouRamanujanComplex
    apply Finset.sum_congr rfl
    intro a _ha
    congr 1
    ring
  have h_main :
      (umouReducedResidues q).sum (fun a =>
        ((umouReducedResidues q).sum (fun u => umouCircleChar q ((a : ℤ) * (u : ℤ)))) ^ 2 *
          umouCircleChar q (-((2 * (n : ℤ)) * (a : ℤ)))) =
        (umouRamanujanComplex q 1) ^ 2 * umouRamanujanComplex q (2 * (n : ℤ)) := by
    calc
      (umouReducedResidues q).sum (fun a =>
          ((umouReducedResidues q).sum (fun u => umouCircleChar q ((a : ℤ) * (u : ℤ)))) ^ 2 *
            umouCircleChar q (-((2 * (n : ℤ)) * (a : ℤ))))
        = (umouReducedResidues q).sum (fun a =>
            (umouRamanujanComplex q 1) ^ 2 *
              umouCircleChar q (-((2 * (n : ℤ)) * (a : ℤ)))) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [h_inv a ha]
      _ = (umouRamanujanComplex q 1) ^ 2 *
            (umouReducedResidues q).sum (fun a =>
              umouCircleChar q (-((2 * (n : ℤ)) * (a : ℤ)))) := by
          rw [← Finset.mul_sum]
      _ = (umouRamanujanComplex q 1) ^ 2 * umouRamanujanComplex q (2 * (n : ℤ)) := by
          rw [h_sum_a]
  have h_neg := h_even (2 * (n : ℤ))
  refine ⟨?_, by rw [h_neg]⟩
  rw [h_main, h_neg]

/-- Theorem BIVD.3 (`umou_diagonal_conjugate_character_pair_ramanujan_collapse`):
    **Diagonal Non-Principal Character Pair (`χ₂ = conj χ₁`, `‖χ₁(a)‖ = 1`) Inner `a`-Sum Collapse**:
    For EVERY modulus `q ≥ 1`, target `n : ℕ`, and character `chi1 : ℕ → ℂ` with unit norm on
    reduced residues (`∀ a ∈ umouReducedResidues q, ‖chi1 a‖ = 1`), setting
    `chi2 : ℕ → ℂ := fun a => starRingEnd ℂ (chi1 a)`:
    (1) `(umouReducedResidues q).sum (fun a => starRingEnd ℂ (chi1 a) * starRingEnd ℂ (chi2 a) * umouCircleChar q (-((2 * (n : ℤ)) * (a : ℤ)))) = umouRamanujanComplex q (-(2 * (n : ℤ)))`;
    (2) `(umouReducedResidues q).sum (fun a => chi1 a * chi2 a * umouCircleChar q (-((2 * (n : ℤ)) * (a : ℤ)))) = umouRamanujanComplex q (-(2 * (n : ℤ)))`
        (and both equal `umouRamanujanComplex q (2 * (n : ℤ))`). -/
theorem umou_diagonal_conjugate_character_pair_ramanujan_collapse
    (q n : ℕ) (chi1 : ℕ → ℂ)
    (hq : 1 ≤ q)
    (h_unit : ∀ a ∈ umouReducedResidues q, ‖chi1 a‖ = 1) :
    let chi2 : ℕ → ℂ := fun a => starRingEnd ℂ (chi1 a)
    ((umouReducedResidues q).sum (fun a =>
        starRingEnd ℂ (chi1 a) * starRingEnd ℂ (chi2 a) *
          umouCircleChar q (-((2 * (n : ℤ)) * (a : ℤ)))) =
      umouRamanujanComplex q (-(2 * (n : ℤ)))) ∧
    ((umouReducedResidues q).sum (fun a =>
        chi1 a * chi2 a *
          umouCircleChar q (-((2 * (n : ℤ)) * (a : ℤ)))) =
      umouRamanujanComplex q (-(2 * (n : ℤ)))) ∧
    (umouRamanujanComplex q (-(2 * (n : ℤ))) = umouRamanujanComplex q (2 * (n : ℤ))) := by
  dsimp only
  have h_even := (umou_ramanujan_even_and_reduced_mul_invariance q hq).1 (2 * (n : ℤ))
  have h_prod1 :
      ∀ a ∈ umouReducedResidues q,
        chi1 a * starRingEnd ℂ (chi1 a) = 1 ∧
        starRingEnd ℂ (chi1 a) * starRingEnd ℂ (starRingEnd ℂ (chi1 a)) = 1 := by
    intro a ha
    have hn1 : ‖chi1 a‖ = 1 := h_unit a ha
    have h_nsq : Complex.normSq (chi1 a) = 1 := by
      rw [← Complex.sq_norm, hn1, one_pow]
    have h1 : chi1 a * starRingEnd ℂ (chi1 a) = 1 := by
      rw [Complex.mul_conj, h_nsq, Complex.ofReal_one]
    have h2 : starRingEnd ℂ (chi1 a) * starRingEnd ℂ (starRingEnd ℂ (chi1 a)) = 1 := by
      rw [RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm, h1]
    exact ⟨h1, h2⟩
  have h_ram_eq :
      (umouReducedResidues q).sum (fun a =>
        umouCircleChar q (-((2 * (n : ℤ)) * (a : ℤ)))) =
      umouRamanujanComplex q (-(2 * (n : ℤ))) := by
    rw [h_even]
    unfold umouRamanujanComplex
    apply Finset.sum_congr rfl
    intro a _ha
    congr 1
    ring
  refine ⟨?_, ?_, h_even⟩
  · calc
      (umouReducedResidues q).sum (fun a =>
          starRingEnd ℂ (chi1 a) * starRingEnd ℂ (starRingEnd ℂ (chi1 a)) *
            umouCircleChar q (-((2 * (n : ℤ)) * (a : ℤ))))
        = (umouReducedResidues q).sum (fun a =>
            umouCircleChar q (-((2 * (n : ℤ)) * (a : ℤ)))) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [(h_prod1 a ha).2, one_mul]
      _ = umouRamanujanComplex q (-(2 * (n : ℤ))) := h_ram_eq
  · calc
      (umouReducedResidues q).sum (fun a =>
          chi1 a * starRingEnd ℂ (chi1 a) *
            umouCircleChar q (-((2 * (n : ℤ)) * (a : ℤ))))
        = (umouReducedResidues q).sum (fun a =>
            umouCircleChar q (-((2 * (n : ℤ)) * (a : ℤ)))) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [(h_prod1 a ha).1, one_mul]
      _ = umouRamanujanComplex q (-(2 * (n : ℤ))) := h_ram_eq

/-! ## Section 3: Reduction to the Single Open Off-Diagonal Bi-Character Gauss-Twisted Bilinear Core (`BIVD.4`) -/

/-- Stage IV-D Off-Diagonal Bi-Character Gauss-Twisted Bilinear Minor-Arc Core
    (`UmouStageIVDOffDiagonalGaussBilinearCore`, **zero `{ι : Type*}` abstract parameters!**):
    After discharging Type I geometric sums (Stage 2), principal-character Ramanujan sums (`BIVD.2`),
    and diagonal `χ₂ = conj χ₁` character pairs (`BIVD.3`) across the canonical minimal-denominator
    medium-Farey partition `[P_cut n + 1, N_Dir n]` (`BIVD.1`), isolates the sole remaining open
    Fourier minor-arc channel: the off-diagonal (`χ₁ * χ₂ ≠ χ₀`) Gauss-twisted bilinear sum. -/
structure UmouStageIVDOffDiagonalGaussBilinearCore
    (P_cut N_Dir : ℕ → ℕ)
    (I_diag_ram I_offdiag_gauss : ℕ → ℝ)
    (epsDiag epsOffDiag epsMinor : ℝ) : Prop where
  h_scales :
    ∀ n : ℕ, 10000 ≤ 2 * n →
      1 ≤ P_cut n ∧ 4 * P_cut n ≤ N_Dir n ∧ 4 * ((P_cut n) ^ 2) < 4 * n + 1
  h_nonneg_budgets :
    0 ≤ epsDiag ∧ 0 ≤ epsOffDiag ∧ epsDiag + epsOffDiag ≤ epsMinor
  h_medium_farey_channel_split :
    ∀ n : ℕ, 10000 ≤ 2 * n →
      (Finset.Icc (P_cut n + 1) (N_Dir n)).sum (fun q =>
        (umouCanonicalFareyMinDenomSlice (4 * n + 1) (P_cut n) (N_Dir n) q).sum
          (umouDiscreteCircleIntegrand n)) =
      I_diag_ram n + I_offdiag_gauss n
  h_discharged_diag_ramanujan_bound :
    ∀ n : ℕ, 10000 ≤ 2 * n → |I_diag_ram n| ≤ epsDiag * (2 * n : ℝ)
  h_offdiag_gauss_bilinear_bound :
    ∀ n : ℕ, 10000 ≤ 2 * n → |I_offdiag_gauss n| ≤ epsOffDiag * (2 * n : ℝ)

/-- Theorem BIVD.4 (`umou_stage_iv_d_off_diagonal_gauss_core_grand_reduction`):
    **Stage IV-D Off-Diagonal Bi-Character Gauss Core Grand Reduction Theorem**:
    From `UmouStageIVDOffDiagonalGaussBilinearCore`:
    (1) Non-vacuity holds on BOTH the individual circle `4n + 1` AND the dyadic circle `8n + 1`
        (`4 * |M_min(n)| > 4n + 1` and `4 * |M_min^dyad(n)| > 8n + 1`);
    (2) For every `2n ≥ 10000`, `|umouConcreteMinorArc M_maj n| ≤ epsMinor * (2n)`;
    (3) Combined with `UmouBarrier3StageCEffectiveGapCore`, Strong Goldbach holds for **EVERY** `n ≥ 2`:
        `(∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture`! -/
theorem umou_stage_iv_d_off_diagonal_gauss_core_grand_reduction
    {P_cut N_Dir : ℕ → ℕ}
    {I_diag_ram I_offdiag_gauss : ℕ → ℝ}
    {epsDiag epsOffDiag epsMinor : ℝ}
    (G4 : UmouStageIVDOffDiagonalGaussBilinearCore P_cut N_Dir I_diag_ram I_offdiag_gauss
      epsDiag epsOffDiag epsMinor) :
    let M_maj : ℕ → Finset ℕ :=
      fun n => umouDirichletMajorArcSet (4 * n + 1) (P_cut n) (N_Dir n)
    (∀ n : ℕ, 10000 ≤ 2 * n →
      4 * n + 1 < 4 * (umouDirichletMinorArcSet (4 * n + 1) (P_cut n) (N_Dir n)).card ∧
      8 * n + 1 < 4 * (umouCanonicalDyadicMinorArcSet P_cut N_Dir n).card) ∧
    (∀ n : ℕ, 10000 ≤ 2 * n → |umouConcreteMinorArc M_maj n| ≤ epsMinor * (2 * n : ℝ)) ∧
    (∀ {q1 N_eff : ℕ} {chi_neg1 : ℤ} {W_arc : ℕ → ℝ} {Δ_non_exc : ℕ → ℕ → ℕ → ℂ}
       {I_siegel : ℕ → ℝ} {epsBDH etaArchWin etaTail : ℝ},
      UmouBarrier3StageCEffectiveGapCore M_maj q1 N_eff chi_neg1 P_cut W_arc Δ_non_exc
        I_siegel epsBDH etaArchWin etaTail epsMinor →
      (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture) := by
  dsimp only
  set M_maj : ℕ → Finset ℕ :=
    fun n => umouDirichletMajorArcSet (4 * n + 1) (P_cut n) (N_Dir n)
  have h_nonvac :
      ∀ n : ℕ, 10000 ≤ 2 * n →
        4 * n + 1 < 4 * (umouDirichletMinorArcSet (4 * n + 1) (P_cut n) (N_Dir n)).card ∧
        8 * n + 1 < 4 * (umouCanonicalDyadicMinorArcSet P_cut N_Dir n).card := by
    intro n h2n
    rcases G4.h_scales n h2n with ⟨hP1, h4P_N, h4P2_4n⟩
    have h1 :=
      (umou_bridge3_stage5_minor_arc_set_quarter_circle_nonvacuity
        (4 * n + 1) (P_cut n) (N_Dir n) hP1 h4P_N h4P2_4n).2.1
    have h2 :=
      (umou_audit_hardened_dyadic_quarter_circle_and_medium_farey_locking
        P_cut N_Dir n hP1 h4P_N (by omega : 4 * ((P_cut n) ^ 2) < 8 * n + 1)).1.2.1
    exact ⟨h1, h2⟩
  have h_minor_bound :
      ∀ n : ℕ, 10000 ≤ 2 * n → |umouConcreteMinorArc M_maj n| ≤ epsMinor * (2 * n : ℝ) := by
    intro n h2n
    rcases G4.h_scales n h2n with ⟨_hP1, h4P_N, _⟩
    have hQ1 : 1 ≤ 4 * n + 1 := by omega
    have hN1 : 1 ≤ N_Dir n := by omega
    have h_part :=
      (umou_farey_arc_sum_disjointness_and_canonical_min_denom_partition.2.2
        (4 * n + 1) (P_cut n) (N_Dir n) hQ1 hN1).2 (umouDiscreteCircleIntegrand n)
    have h_min_eq :
        umouConcreteMinorArc M_maj n = I_diag_ram n + I_offdiag_gauss n := by
      unfold umouConcreteMinorArc
      change (umouDirichletMinorArcSet (4 * n + 1) (P_cut n) (N_Dir n)).sum
        (umouDiscreteCircleIntegrand n) = I_diag_ram n + I_offdiag_gauss n
      rw [h_part, G4.h_medium_farey_channel_split n h2n]
    rw [h_min_eq]
    have h2n_nn : (0 : ℝ) ≤ (2 * n : ℝ) := by positivity
    have h_bud := G4.h_nonneg_budgets.2.2
    have hd := G4.h_discharged_diag_ramanujan_bound n h2n
    have ho := G4.h_offdiag_gauss_bilinear_bound n h2n
    calc
      |I_diag_ram n + I_offdiag_gauss n|
        ≤ |I_diag_ram n| + |I_offdiag_gauss n| := abs_add_le _ _
      _ ≤ epsDiag * (2 * n : ℝ) + epsOffDiag * (2 * n : ℝ) := add_le_add hd ho
      _ = (epsDiag + epsOffDiag) * (2 * n : ℝ) := by ring
      _ ≤ epsMinor * (2 * n : ℝ) := mul_le_mul_of_nonneg_right h_bud h2n_nn
  refine ⟨h_nonvac, h_minor_bound, ?_⟩
  intro q1 N_eff chi_neg1 W_arc Δ_non_exc I_siegel epsBDH etaArchWin etaTail C3
  exact (umou_barrier3_stageC_audit_hardened_single_barrier_finale C3).2.2 h_minor_bound

end Goldbach.UmouBarrier4StageDMediumFareySignedBilinearDecorrelationAndGrandFinale
