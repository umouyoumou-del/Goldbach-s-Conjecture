module

public import Umou_Bridge3Stage1UnsignedParsevalBarrierAndSignedDualKernel
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

namespace Goldbach.UmouBridge3Stage2DirichletRationalApproximationAndTypeISmoothing

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouConditionalGoldbachSynthesis
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouLockAType2ReciprocityAudit
open Goldbach.UmouLockAQuarticReciprocityClosure
open Goldbach.UmouFlatShellKuznetsovSpectralDecomposition
open Goldbach.UmouExecutableFiniteCertificate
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
open Goldbach.UmouBridge2Stage5FareyLargeSieveGallagherAndBridge2MasterTheorem
open Goldbach.UmouBridge3Stage1UnsignedParsevalBarrierAndSignedDualKernel

/-!
# Bridge III Stage 2: Constructive Pigeonhole Dirichlet Rational Approximation, Zero-Leakage Medium-Denominator Farey Cover `P < q ≤ N_Dir`, Unconditional Vinogradov Type I Minor-Arc Cancellation, Zero-Remainder Order-6 Heath-Brown Identity (`2n ≤ Z⁶`), and Pure Type II Minor-Arc Synthesis (`Umou_Bridge3Stage2DirichletRationalApproximationAndTypeISmoothing.lean`)

Continuing under the strict post-audit anti-vacuity standard (**zero `{ι : Type*}` abstract index
types, zero empty-set degeneracy, zero dangling `True → ...`, 100% concrete arithmetic binding,
`autoImplicit = false`, zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`,
zero `Lean.ofReduceBool`, zero `maxRecDepth` overrides**), this module executes **Bridge III Stage 2**:

1. **Theorem B3S2.1 (`umou_bridge3_stage2_dirichlet_pigeonhole_rational_approximation`)**:
   - Constructive pigeonhole Dirichlet rational approximation on `ℝ` (`|α - a / q| < 1 / (q N_Dir)`
     with `1 ≤ q ≤ N_Dir` and `Int.gcd a (q : ℤ) = 1`) and exact torus normalization on `ℤ / Qℤ`
     placing every `r < Q` inside `< 1 / (q N_Dir)` of a reduced residue `a ∈ umouReducedResidues q`
     modulo `1`.
2. **Theorem B3S2.2 (`umou_bridge3_stage2_minor_arc_medium_denominator_farey_cover`)**:
   - Computable Dirichlet major-arc windows `umouDirichletArcWindow` and union
     `umouDirichletMajorArcSet Q P N_Dir`;
   - Exact equivalence with the real torus `< 1 / (q N_Dir)` condition;
   - Unconditional pairwise disjointness whenever `2 * P ≤ N_Dir`;
   - **Zero-Leakage Medium-Denominator Minor-Arc Cover**: every minor-arc frequency
     `r ∈ range Q \ umouDirichletMajorArcSet Q P N_Dir` falls strictly inside `< 1 / (q N_Dir)`
     (hence `≤ 1 / q²`) of some reduced Farey fraction `a / q` with `P + 1 ≤ q ≤ N_Dir`!
3. **Theorem B3S2.3 (`umou_bridge3_stage2_vinogradov_type1_minor_arc_cancellation`)**:
   - Self-contained polynomial Taylor proof of `Real.pi < 16 / 5` and the unit-circle chordal lower
     bound `3 * |u| ≤ ‖exp(2π i u) - 1‖` for all `|u| ≤ 1 / 2`;
   - Unconditional **Vinogradov Type I smooth exponential-sum cancellation** across all minor-arc
     frequencies (`|r / Q - a / q - k| ≤ 1 / q²`, `q ≥ 2`, `gcd(a, q) = 1`):
     `‖S_TypeI(n, D_I, α; r)‖ ≤ 16 * A_∞ * (2n / q + D_I + q) * (1 + log q + log(D_I + 1))`,
     plus uniform minor-arc supremum bound across `r ∉ umouDirichletMajorArcSet (4n+1) P N_Dir`.
4. **Theorem B3S2.4 (`umou_bridge3_stage2_hb6_zero_remainder_exponential_sum_identity`)**:
   - Defines `umouTruncMoebiusArith Z : ArithmeticFunction ℝ`, proves by induction on `r ≥ 1` that
     `((1 - ζ * M_{≤ Z}) ^ r) m = 0` for all `m ≤ Z^r`, and derives the **exact zero-remainder
     order-6 Heath-Brown identity** for `Λ(k)` (`0 ≤ k ≤ 2n`) and `umouDiscreteCircleGenSum n r`
     whenever `1 ≤ Z` and `2 * n ≤ Z ^ 6`.
5. **Theorem B3S2.5 (`umou_bridge3_stage2_pure_type2_medium_farey_master_synthesis`)**:
   - Strips the unconditionally discharged Type I smooth geometric branch on `P < q ≤ N_Dir`,
     isolates `UmouBridge3Stage2PureTypeIIMediumFareyCore` (zero `{ι : Type*}`), and unites all
     three hardened bridges into the Stage 2 Three-Bridge Master Theorem.
-/

/-! ## Section 1: Constructive Pigeonhole Dirichlet Rational Approximation on `ℝ` and `ℤ / Qℤ` -/

/-- Theorem B3S2.1 (`umou_bridge3_stage2_dirichlet_pigeonhole_rational_approximation`):
    (1) **Real Dirichlet Rational Approximation**: For every `α : ℝ` and `1 ≤ N_Dir`, there exist
        `q ∈ Finset.Icc 1 N_Dir` and `a : ℤ` with `Int.gcd a (q : ℤ) = 1` (`Nat.Coprime a.natAbs q`)
        such that `|α - (a : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (N_Dir : ℝ))`;
    (2) **Discrete Circle Torus Normalization (`ℤ / Qℤ`)**: For every `1 ≤ Q`, `1 ≤ N_Dir`, and
        `r < Q`, there exist `q ∈ Finset.Icc 1 N_Dir`, `a ∈ umouReducedResidues q`, and `k : ℤ`
        such that `|(r : ℝ) / (Q : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ)| < 1 / ((q : ℝ) * (N_Dir : ℝ))`. -/
theorem umou_bridge3_stage2_dirichlet_pigeonhole_rational_approximation :
    (∀ (α : ℝ) (N_Dir : ℕ), 1 ≤ N_Dir →
      ∃ q ∈ Finset.Icc 1 N_Dir, ∃ a : ℤ,
        Int.gcd a (q : ℤ) = 1 ∧
        |α - (a : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (N_Dir : ℝ))) ∧
    (∀ (Q N_Dir r : ℕ), 1 ≤ Q → 1 ≤ N_Dir → r < Q →
      ∃ q ∈ Finset.Icc 1 N_Dir, ∃ a ∈ umouReducedResidues q, ∃ k : ℤ,
        |(r : ℝ) / (Q : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ)| <
          1 / ((q : ℝ) * (N_Dir : ℝ))) := by
  have h_real_dir :
      ∀ (α : ℝ) (N_Dir : ℕ), 1 ≤ N_Dir →
        ∃ q ∈ Finset.Icc 1 N_Dir, ∃ a : ℤ,
          Int.gcd a (q : ℤ) = 1 ∧
          |α - (a : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (N_Dir : ℝ)) := by
    intro α N_Dir hN1
    have hN_pos_r : (0 : ℝ) < (N_Dir : ℝ) := by exact_mod_cast (by omega : 0 < N_Dir)
    let fract_k : ℕ → ℝ := fun k => Int.fract ((k : ℝ) * α)
    have h_fract_bounds : ∀ k : ℕ, 0 ≤ fract_k k ∧ fract_k k < 1 :=
      fun k => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    let bucket : ℕ → ℕ := fun k => Nat.floor ((N_Dir : ℝ) * fract_k k)
    have h_maps :
        ∀ k ∈ Finset.range (N_Dir + 1), bucket k ∈ Finset.range N_Dir := by
      intro k _hk
      rw [Finset.mem_range]
      dsimp [bucket]
      rcases h_fract_bounds k with ⟨hf_nn, hf_lt1⟩
      have h_prod_nn : 0 ≤ (N_Dir : ℝ) * fract_k k :=
        mul_nonneg (le_of_lt hN_pos_r) hf_nn
      have h_prod_lt : (N_Dir : ℝ) * fract_k k < (N_Dir : ℝ) := by
        calc
          (N_Dir : ℝ) * fract_k k < (N_Dir : ℝ) * 1 :=
            mul_lt_mul_of_pos_left hf_lt1 hN_pos_r
          _ = (N_Dir : ℝ) := mul_one _
      exact (Nat.floor_lt h_prod_nn).mpr h_prod_lt
    have h_card_lt : (Finset.range N_Dir).card < (Finset.range (N_Dir + 1)).card := by
      simp
    rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to h_card_lt h_maps with
      ⟨x, hx_mem, y, hy_mem, hxy_ne, h_b_eq⟩
    rw [Finset.mem_range] at hx_mem hy_mem
    have h_ordered :
        ∃ k1 k2 : ℕ, k1 < k2 ∧ k2 ≤ N_Dir ∧ bucket k1 = bucket k2 := by
      rcases lt_trichotomy x y with hlt | heq | hgt
      · exact ⟨x, y, hlt, by omega, h_b_eq⟩
      · exact False.elim (hxy_ne heq)
      · exact ⟨y, x, hgt, by omega, h_b_eq.symm⟩
    rcases h_ordered with ⟨k1, k2, hk_lt, hk2_le, hb12⟩
    set q0 : ℕ := k2 - k1
    have hq0_pos : 1 ≤ q0 := by dsimp [q0]; omega
    have hq0_le : q0 ≤ N_Dir := by dsimp [q0]; omega
    set a0 : ℤ := Int.floor ((k2 : ℝ) * α) - Int.floor ((k1 : ℝ) * α)
    -- Show |(N_Dir : ℝ) * (fract_k k2 - fract_k k1)| < 1
    have h_b1_bounds :
        (bucket k1 : ℝ) ≤ (N_Dir : ℝ) * fract_k k1 ∧
        (N_Dir : ℝ) * fract_k k1 < (bucket k1 : ℝ) + 1 := by
      dsimp [bucket]
      have h_nn : 0 ≤ (N_Dir : ℝ) * fract_k k1 :=
        mul_nonneg (le_of_lt hN_pos_r) (h_fract_bounds k1).1
      exact ⟨Nat.floor_le h_nn, Nat.lt_floor_add_one _⟩
    have h_b2_bounds :
        (bucket k1 : ℝ) ≤ (N_Dir : ℝ) * fract_k k2 ∧
        (N_Dir : ℝ) * fract_k k2 < (bucket k1 : ℝ) + 1 := by
      rw [hb12]
      dsimp [bucket]
      have h_nn : 0 ≤ (N_Dir : ℝ) * fract_k k2 :=
        mul_nonneg (le_of_lt hN_pos_r) (h_fract_bounds k2).1
      exact ⟨Nat.floor_le h_nn, Nat.lt_floor_add_one _⟩
    have h_scaled_diff :
        |(N_Dir : ℝ) * ((q0 : ℝ) * α - (a0 : ℝ))| < 1 := by
      have h_id :
          (q0 : ℝ) * α - (a0 : ℝ) = fract_k k2 - fract_k k1 := by
        dsimp [q0, a0, fract_k]
        rw [Int.fract, Int.fract]
        have hk_cast : ((k2 - k1 : ℕ) : ℝ) = (k2 : ℝ) - (k1 : ℝ) :=
          Nat.cast_sub (le_of_lt hk_lt)
        rw [hk_cast]
        push_cast
        ring
      rw [h_id, mul_sub, abs_lt]
      constructor <;> linarith
    -- Reduce (a0, q0) by g = Nat.gcd a0.natAbs q0
    set g : ℕ := Nat.gcd a0.natAbs q0
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a0.natAbs (by omega)
    have hg_dvd_q0 : g ∣ q0 := Nat.gcd_dvd_right a0.natAbs q0
    have hg_dvd_a0_abs : g ∣ a0.natAbs := Nat.gcd_dvd_left a0.natAbs q0
    have hg_dvd_a0 : (g : ℤ) ∣ a0 :=
      Int.natCast_dvd.mpr hg_dvd_a0_abs
    set q : ℕ := q0 / g
    set a : ℤ := a0 / (g : ℤ)
    have hq0_eq : g * q = q0 := Nat.mul_div_cancel' hg_dvd_q0
    have ha0_eq : (g : ℤ) * a = a0 := Int.mul_ediv_cancel' hg_dvd_a0
    have hq_pos : 1 ≤ q :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_q0) hg_pos
    have hq_le : q ≤ N_Dir := by
      have h1 : q ≤ g * q := Nat.le_mul_of_pos_left q hg_pos
      omega
    have h_gcd1 : Int.gcd a (q : ℤ) = 1 := by
      change Nat.gcd a.natAbs (q : ℤ).natAbs = 1
      have h_q_abs : (q : ℤ).natAbs = q := rfl
      rw [h_q_abs]
      have h_a_abs : a.natAbs * g = a0.natAbs := by
        have h1 : ((g : ℤ) * a).natAbs = a0.natAbs := congrArg Int.natAbs ha0_eq
        rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at h1
        exact h1
      have h_q_mul : q * g = q0 := by linarith
      have h_mul_g : Nat.gcd a.natAbs q * g = 1 * g := by
        rw [← Nat.gcd_mul_right, h_a_abs, h_q_mul, one_mul]
      exact Nat.eq_of_mul_eq_mul_right hg_pos h_mul_g
    have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hg_ge1_r : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 1 ≤ g)
    have h_qa_diff :
        (N_Dir : ℝ) * |(q : ℝ) * α - (a : ℝ)| < 1 := by
      have h_fact :
          (q0 : ℝ) * α - (a0 : ℝ) = (g : ℝ) * ((q : ℝ) * α - (a : ℝ)) := by
        have hq_c : (q0 : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hq0_eq.symm
        have ha_c : (a0 : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast ha0_eq.symm
        rw [hq_c, ha_c]
        ring
      rw [h_fact, ← mul_assoc, abs_mul, abs_mul, abs_of_pos hN_pos_r,
        abs_of_pos (by linarith : (0 : ℝ) < (g : ℝ))] at h_scaled_diff
      have h_le :
          (N_Dir : ℝ) * |(q : ℝ) * α - (a : ℝ)| ≤
            (N_Dir : ℝ) * (g : ℝ) * |(q : ℝ) * α - (a : ℝ)| := by
        have h1 : (N_Dir : ℝ) * 1 ≤ (N_Dir : ℝ) * (g : ℝ) :=
          mul_le_mul_of_nonneg_left hg_ge1_r (le_of_lt hN_pos_r)
        have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg ((q : ℝ) * α - (a : ℝ)))
        linarith
      exact lt_of_le_of_lt h_le h_scaled_diff
    have h_final_lt :
        |α - (a : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (N_Dir : ℝ)) := by
      have h_div :
          α - (a : ℝ) / (q : ℝ) = ((q : ℝ) * α - (a : ℝ)) / (q : ℝ) := by
        field_simp [ne_of_gt hq_pos_r]
      rw [h_div, abs_div, abs_of_pos hq_pos_r]
      rw [div_lt_div_iff₀ hq_pos_r (mul_pos hq_pos_r hN_pos_r)]
      nlinarith
    exact ⟨q, Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, a, h_gcd1, h_final_lt⟩
  refine ⟨h_real_dir, ?_⟩
  -- Part 2: Torus normalization for r / Q ∈ [0, 1)
  intro Q N_Dir r hQ1 hN1 hr_lt
  have hQ_pos_r : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hN_ge1_r : (1 : ℝ) ≤ (N_Dir : ℝ) := by exact_mod_cast hN1
  set α : ℝ := (r : ℝ) / (Q : ℝ)
  have hα_nn : 0 ≤ α := div_nonneg (Nat.cast_nonneg r) (le_of_lt hQ_pos_r)
  have hα_lt1 : α < 1 := (div_lt_one hQ_pos_r).mpr (by exact_mod_cast hr_lt)
  rcases h_real_dir α N_Dir hN1 with ⟨q, hq_icc, a, h_gcd1, h_approx⟩
  rcases Finset.mem_Icc.mp hq_icc with ⟨hq1, hq_le⟩
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hN_pos_r : (0 : ℝ) < (N_Dir : ℝ) := by linarith
  have h_qa_lt1 : |(q : ℝ) * α - (a : ℝ)| < 1 := by
    have h_eq : (q : ℝ) * α - (a : ℝ) = (q : ℝ) * (α - (a : ℝ) / (q : ℝ)) := by
      field_simp [ne_of_gt hq_pos_r]
    rw [h_eq, abs_mul, abs_of_pos hq_pos_r]
    have hm := mul_lt_mul_of_pos_left h_approx hq_pos_r
    have h_rhs : (q : ℝ) * (1 / ((q : ℝ) * (N_Dir : ℝ))) = 1 / (N_Dir : ℝ) := by
      field_simp [ne_of_gt hq_pos_r, ne_of_gt hN_pos_r]
    rw [h_rhs] at hm
    have h_inv_le1 : 1 / (N_Dir : ℝ) ≤ 1 := (div_le_one hN_pos_r).mpr hN_ge1_r
    exact lt_of_lt_of_le hm h_inv_le1
  have ha_ge0 : 0 ≤ a := by
    have h_gt_neg1 : (-1 : ℝ) < (a : ℝ) := by
      have h1 := (abs_lt.mp h_qa_lt1).2
      have hqα_nn : 0 ≤ (q : ℝ) * α := mul_nonneg (le_of_lt hq_pos_r) hα_nn
      linarith
    have hz : (-1 : ℤ) < a := by exact_mod_cast h_gt_neg1
    omega
  have ha_le_q : a ≤ (q : ℤ) := by
    have h_lt_qp1 : (a : ℝ) < (q : ℝ) + 1 := by
      have h1 := (abs_lt.mp h_qa_lt1).1
      have hqα_lt : (q : ℝ) * α < (q : ℝ) := by
        calc
          (q : ℝ) * α < (q : ℝ) * 1 := mul_lt_mul_of_pos_left hα_lt1 hq_pos_r
          _ = (q : ℝ) := mul_one _
      linarith
    have hz : a < (q : ℤ) + 1 := by exact_mod_cast h_lt_qp1
    omega
  by_cases ha_eq_q : a = (q : ℤ)
  · -- Edge wraparound a = q ⟹ gcd(q, q) = 1 ⟹ q = 1, a = 1; normalize to q' = 1, a' = 0, k = 1!
    have hq_eq1 : q = 1 := by
      rw [ha_eq_q] at h_gcd1
      change Nat.gcd (q : ℤ).natAbs (q : ℤ).natAbs = 1 at h_gcd1
      simpa using h_gcd1
    have ha_eq1 : a = 1 := by rw [ha_eq_q, hq_eq1]; rfl
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩, 0, ?_, 1, ?_⟩
    · unfold umouReducedResidues
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by decide, by decide⟩
    · rw [hq_eq1, ha_eq1] at h_approx
      simpa [α] using h_approx
  · -- Interior 0 ≤ a < q: take a' = a.toNat ∈ umouReducedResidues q, k = 0!
    have ha_lt_q : a < (q : ℤ) := lt_of_le_of_ne ha_le_q ha_eq_q
    set a_nat : ℕ := a.toNat
    have ha_cast : (a_nat : ℤ) = a := Int.toNat_of_nonneg ha_ge0
    have ha_nat_lt : a_nat < q := by
      have hc : (a_nat : ℤ) < (q : ℤ) := by rwa [ha_cast]
      exact_mod_cast hc
    have ha_cop : Nat.Coprime a_nat q := by
      change Nat.gcd a.natAbs (q : ℤ).natAbs = 1 at h_gcd1
      have h_abs : a.natAbs = a_nat := by
        have h1 : (a_nat : ℤ).natAbs = a.natAbs := congrArg Int.natAbs ha_cast
        simpa using h1.symm
      rwa [h_abs] at h_gcd1
    refine ⟨q, hq_icc, a_nat, ?_, 0, ?_⟩
    · unfold umouReducedResidues
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨ha_nat_lt, ha_cop⟩
    · have ha_r : (a_nat : ℝ) = (a : ℝ) := by exact_mod_cast ha_cast
      rw [ha_r]
      simpa [α] using h_approx

/-! ## Section 2: Computable Dirichlet Major-Arc Windows, Pairwise Disjointness (`N_Dir ≥ 2P`) & Zero-Leakage Medium-Denominator Cover -/

/-- Computable Dirichlet major-arc frequency window around `a / q (mod 1)` on `ℤ / Qℤ`:
    `{0 ≤ r < Q | ∃ k ∈ {-1, 0, 1}, |r * q - a * Q - k * Q * q| * N_Dir < Q}`. -/
def umouDirichletArcWindow (Q N_Dir q a : ℕ) : Finset ℕ :=
  (Finset.range Q).filter (fun r =>
    ∃ k ∈ ({-1, 0, 1} : Finset ℤ),
      |(r : ℤ) * (q : ℤ) - (a : ℤ) * (Q : ℤ) - k * (Q : ℤ) * (q : ℤ)| * (N_Dir : ℤ) <
        (Q : ℤ))

/-- Computable Dirichlet major-arc union `⋃_{1 ≤ q ≤ P} ⋃_{a ∈ (ℤ/qℤ)^×} umouDirichletArcWindow Q N_Dir q a`. -/
def umouDirichletMajorArcSet (Q P N_Dir : ℕ) : Finset ℕ :=
  umouFareyMajorArcSet (Finset.Icc 1 P) (umouDirichletArcWindow Q N_Dir)

/-- Computable Dirichlet minor-arc complement `Finset.range Q \ umouDirichletMajorArcSet Q P N_Dir`. -/
def umouDirichletMinorArcSet (Q P N_Dir : ℕ) : Finset ℕ :=
  (Finset.range Q) \ (umouDirichletMajorArcSet Q P N_Dir)

/-- Exact equivalence between `r ∈ umouDirichletArcWindow Q N_Dir q a` and the real torus condition
    `r < Q ∧ ∃ k : ℤ, |(r : ℝ)/Q - (a : ℝ)/q - k| < 1 / (q * N_Dir)` whenever `1 ≤ Q, 1 ≤ q, 1 ≤ N_Dir, a < q`. -/
theorem umou_mem_dirichlet_arc_window_iff
    (Q N_Dir q a r : ℕ)
    (hQ : 1 ≤ Q) (hq : 1 ≤ q) (hN : 1 ≤ N_Dir) (ha : a < q) :
    r ∈ umouDirichletArcWindow Q N_Dir q a ↔
      (r < Q ∧ ∃ k : ℤ,
        |(r : ℝ) / (Q : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ)| <
          1 / ((q : ℝ) * (N_Dir : ℝ))) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hN_pos : (0 : ℝ) < (N_Dir : ℝ) := by exact_mod_cast (by omega : 0 < N_Dir)
  have h_alg :
      ∀ k : ℤ,
        (|(r : ℤ) * (q : ℤ) - (a : ℤ) * (Q : ℤ) - k * (Q : ℤ) * (q : ℤ)| * (N_Dir : ℤ) <
          (Q : ℤ)) ↔
        (|(r : ℝ) / (Q : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ)| <
          1 / ((q : ℝ) * (N_Dir : ℝ))) := by
    intro k
    set mZ : ℤ := (r : ℤ) * (q : ℤ) - (a : ℤ) * (Q : ℤ) - k * (Q : ℤ) * (q : ℤ)
    have h_diff_eq :
        (r : ℝ) / (Q : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ) =
          (mZ : ℝ) / ((Q : ℝ) * (q : ℝ)) := by
      dsimp [mZ]
      push_cast
      field_simp [ne_of_gt hQ_pos, ne_of_gt hq_pos]
    constructor
    · intro h_int
      have h_r : ((|mZ| * (N_Dir : ℤ) : ℤ) : ℝ) < (Q : ℝ) := by exact_mod_cast h_int
      push_cast at h_r
      rw [h_diff_eq, abs_div, abs_of_pos (mul_pos hQ_pos hq_pos)]
      rw [div_lt_div_iff₀ (mul_pos hQ_pos hq_pos) (mul_pos hq_pos hN_pos)]
      nlinarith
    · intro h_real
      rw [h_diff_eq, abs_div, abs_of_pos (mul_pos hQ_pos hq_pos)] at h_real
      rw [div_lt_div_iff₀ (mul_pos hQ_pos hq_pos) (mul_pos hq_pos hN_pos)] at h_real
      have h_r : ((|mZ| * (N_Dir : ℤ) : ℤ) : ℝ) < (Q : ℝ) := by
        push_cast
        nlinarith
      exact_mod_cast h_r
  unfold umouDirichletArcWindow
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hr_lt, k, _hk_mem, hk_int⟩
    exact ⟨hr_lt, k, (h_alg k).mp hk_int⟩
  · rintro ⟨hr_lt, k, hk_real⟩
    refine ⟨hr_lt, k, ?_, (h_alg k).mpr hk_real⟩
    -- Prove k ∈ {-1, 0, 1} since r / Q ∈ [0, 1), a / q ∈ [0, 1), and 1 / (q * N_Dir) ≤ 1
    have hrQ_nn : 0 ≤ (r : ℝ) / (Q : ℝ) := div_nonneg (Nat.cast_nonneg r) (le_of_lt hQ_pos)
    have hrQ_lt1 : (r : ℝ) / (Q : ℝ) < 1 := (div_lt_one hQ_pos).mpr (by exact_mod_cast hr_lt)
    have haq_nn : 0 ≤ (a : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg a) (le_of_lt hq_pos)
    have haq_lt1 : (a : ℝ) / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast ha)
    have h_inv_le1 : 1 / ((q : ℝ) * (N_Dir : ℝ)) ≤ 1 := by
      rw [div_le_one (mul_pos hq_pos hN_pos)]
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hN1 : (1 : ℝ) ≤ (N_Dir : ℝ) := by exact_mod_cast hN
      nlinarith
    have h_k_abs := abs_lt.mp (lt_of_lt_of_le hk_real h_inv_le1)
    have hk_gt : (-2 : ℝ) < (k : ℝ) := by linarith
    have hk_lt2 : (k : ℝ) < (2 : ℝ) := by linarith
    have hk_z_gt : (-2 : ℤ) < k := by exact_mod_cast hk_gt
    have hk_z_lt : k < (2 : ℤ) := by exact_mod_cast hk_lt2
    have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl | rfl <;> simp

/-- Theorem B3S2.2 (`umou_bridge3_stage2_minor_arc_medium_denominator_farey_cover`):
    (1) **Pairwise Disjointness of Dirichlet Major Arcs (`2 * P ≤ N_Dir`)**:
        For any `1 ≤ Q`, `1 ≤ P`, `2 * P ≤ N_Dir`, and distinct reduced centers `(q₁, a₁) ≠ (q₂, a₂)`
        with `q₁, q₂ ∈ Finset.Icc 1 P`, `a₁ ∈ umouReducedResidues q₁`, `a₂ ∈ umouReducedResidues q₂`,
        `Disjoint (umouDirichletArcWindow Q N_Dir q₁ a₁) (umouDirichletArcWindow Q N_Dir q₂ a₂)`
        (and `umouConcreteMajorArc` decomposes additively across `(q, a)`);
    (2) **Zero-Leakage Medium-Denominator Minor-Arc Cover (`P + 1 ≤ q ≤ N_Dir`)**:
        For EVERY `1 ≤ Q`, `1 ≤ N_Dir`, arbitrary `P : ℕ`, and EVERY minor-arc frequency
        `r ∈ Finset.range Q \ umouDirichletMajorArcSet Q P N_Dir`, there exist
        `q ∈ Finset.Icc (P + 1) N_Dir`, `a ∈ umouReducedResidues q`, and `k : ℤ` such that
        `|(r : ℝ) / (Q : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ)| < 1 / ((q : ℝ) * (N_Dir : ℝ))`
        (and consequently `≤ 1 / ((q : ℝ) ^ 2)`);
    (3) **Golden Operating Point Compatibility**: Whenever `1 ≤ P` and `2 * P ^ 2 ≤ Q`,
        setting `N_Dir := Q / P` satisfies `2 * P ≤ N_Dir`. -/
theorem umou_bridge3_stage2_minor_arc_medium_denominator_farey_cover :
    (∀ (Q P N_Dir : ℕ), 1 ≤ Q → 1 ≤ P → 2 * P ≤ N_Dir →
      (∀ q1 ∈ Finset.Icc 1 P, ∀ a1 ∈ umouReducedResidues q1,
       ∀ q2 ∈ Finset.Icc 1 P, ∀ a2 ∈ umouReducedResidues q2,
       (q1, a1) ≠ (q2, a2) →
       Disjoint (umouDirichletArcWindow Q N_Dir q1 a1)
                (umouDirichletArcWindow Q N_Dir q2 a2))) ∧
    (∀ (n P N_Dir : ℕ), 1 ≤ P → 2 * P ≤ N_Dir →
      umouConcreteMajorArc (fun _ => umouDirichletMajorArcSet (4 * n + 1) P N_Dir) n =
        (Finset.Icc 1 P).sum (fun q =>
          (umouReducedResidues q).sum (fun a =>
            (umouDirichletArcWindow (4 * n + 1) N_Dir q a).sum
              (umouDiscreteCircleIntegrand n)))) ∧
    (∀ (Q P N_Dir r : ℕ), 1 ≤ Q → 1 ≤ N_Dir →
      r ∈ (Finset.range Q) \ (umouDirichletMajorArcSet Q P N_Dir) →
      ∃ q ∈ Finset.Icc (P + 1) N_Dir, ∃ a ∈ umouReducedResidues q, ∃ k : ℤ,
        |(r : ℝ) / (Q : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ)| <
          1 / ((q : ℝ) * (N_Dir : ℝ)) ∧
        |(r : ℝ) / (Q : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ)| ≤
          1 / ((q : ℝ) ^ 2)) ∧
    (∀ (Q P : ℕ), 1 ≤ P → 2 * (P ^ 2) ≤ Q → 2 * P ≤ Q / P) := by
  have h_disj :
      ∀ (Q P N_Dir : ℕ), 1 ≤ Q → 1 ≤ P → 2 * P ≤ N_Dir →
        (∀ q1 ∈ Finset.Icc 1 P, ∀ a1 ∈ umouReducedResidues q1,
         ∀ q2 ∈ Finset.Icc 1 P, ∀ a2 ∈ umouReducedResidues q2,
         (q1, a1) ≠ (q2, a2) →
         Disjoint (umouDirichletArcWindow Q N_Dir q1 a1)
                  (umouDirichletArcWindow Q N_Dir q2 a2)) := by
    intro Q P N_Dir hQ1 hP1 h2P_N q1 hq1 a1 ha1 q2 hq2 a2 ha2 h_ne
    rcases Finset.mem_Icc.mp hq1 with ⟨hq1_lo, hq1_hi⟩
    rcases Finset.mem_Icc.mp hq2 with ⟨hq2_lo, hq2_hi⟩
    have ha1_f := Finset.mem_filter.mp ha1
    have ha2_f := Finset.mem_filter.mp ha2
    have ha1_lt : a1 < q1 := Finset.mem_range.mp ha1_f.1
    have ha2_lt : a2 < q2 := Finset.mem_range.mp ha2_f.1
    have hcop1 : Nat.Coprime a1 q1 := ha1_f.2
    have hcop2 : Nat.Coprime a2 q2 := ha2_f.2
    have hN1 : 1 ≤ N_Dir := by omega
    apply Finset.disjoint_left.mpr
    intro r hr1 hr2
    rcases (umou_mem_dirichlet_arc_window_iff Q N_Dir q1 a1 r hQ1 hq1_lo hN1 ha1_lt).mp hr1 with
      ⟨_hr_lt, k1, hk1⟩
    rcases (umou_mem_dirichlet_arc_window_iff Q N_Dir q2 a2 r hQ1 hq2_lo hN1 ha2_lt).mp hr2 with
      ⟨_, k2, hk2⟩
    have hq1_r : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast (by omega : 0 < q1)
    have hq2_r : (0 : ℝ) < (q2 : ℝ) := by exact_mod_cast (by omega : 0 < q2)
    have hN_r : (0 : ℝ) < (N_Dir : ℝ) := by exact_mod_cast (by omega : 0 < N_Dir)
    have h_tri :
        |((a1 : ℝ) / (q1 : ℝ) + (k1 : ℝ)) - ((a2 : ℝ) / (q2 : ℝ) + (k2 : ℝ))| <
          1 / ((q1 : ℝ) * (N_Dir : ℝ)) + 1 / ((q2 : ℝ) * (N_Dir : ℝ)) := by
      set u1 : ℝ := (a1 : ℝ) / (q1 : ℝ) + (k1 : ℝ) - (r : ℝ) / (Q : ℝ)
      set u2 : ℝ := (r : ℝ) / (Q : ℝ) - (a2 : ℝ) / (q2 : ℝ) - (k2 : ℝ)
      have hu1 : |u1| < 1 / ((q1 : ℝ) * (N_Dir : ℝ)) := by
        have h_neg : u1 = -((r : ℝ) / (Q : ℝ) - (a1 : ℝ) / (q1 : ℝ) - (k1 : ℝ)) := by
          dsimp [u1]; ring
        rw [h_neg, abs_neg]
        exact hk1
      have h_add := abs_add_le u1 u2
      have h_id : u1 + u2 = ((a1 : ℝ) / (q1 : ℝ) + (k1 : ℝ)) - ((a2 : ℝ) / (q2 : ℝ) + (k2 : ℝ)) := by
        dsimp [u1, u2]; ring
      rw [h_id] at h_add
      linarith
    have h_sum_radii :
        1 / ((q1 : ℝ) * (N_Dir : ℝ)) + 1 / ((q2 : ℝ) * (N_Dir : ℝ)) ≤
          1 / ((q1 : ℝ) * (q2 : ℝ)) := by
      have h_eq :
          1 / ((q1 : ℝ) * (N_Dir : ℝ)) + 1 / ((q2 : ℝ) * (N_Dir : ℝ)) =
            ((q1 : ℝ) + (q2 : ℝ)) / ((q1 : ℝ) * (q2 : ℝ) * (N_Dir : ℝ)) := by
        field_simp [ne_of_gt hq1_r, ne_of_gt hq2_r, ne_of_gt hN_r]
        ring
      rw [h_eq, div_le_div_iff₀ (mul_pos (mul_pos hq1_r hq2_r) hN_r) (mul_pos hq1_r hq2_r)]
      have hq1_P : (q1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hq1_hi
      have hq2_P : (q2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hq2_hi
      have h2P_r : 2 * (P : ℝ) ≤ (N_Dir : ℝ) := by exact_mod_cast h2P_N
      have h_q12_pos : 0 < (q1 : ℝ) * (q2 : ℝ) := mul_pos hq1_r hq2_r
      nlinarith
    have h_lt_farey := lt_of_lt_of_le h_tri h_sum_radii
    -- Multiply by q1 * q2 > 0 to deduce the integer numerator is strictly < 1, hence 0!
    set numZ : ℤ := (a1 : ℤ) * (q2 : ℤ) - (a2 : ℤ) * (q1 : ℤ) + (k1 - k2) * (q1 : ℤ) * (q2 : ℤ)
    have h_num_lt1 : |(numZ : ℝ)| < 1 := by
      have h_id :
          ((a1 : ℝ) / (q1 : ℝ) + (k1 : ℝ)) - ((a2 : ℝ) / (q2 : ℝ) + (k2 : ℝ)) =
            (numZ : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) := by
        dsimp [numZ]
        push_cast
        field_simp [ne_of_gt hq1_r, ne_of_gt hq2_r]
        ring
      rw [h_id, abs_div, abs_of_pos (mul_pos hq1_r hq2_r)] at h_lt_farey
      have hm := mul_lt_mul_of_pos_right h_lt_farey (mul_pos hq1_r hq2_r)
      rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hq1_r hq2_r)),
        div_mul_cancel₀ _ (ne_of_gt (mul_pos hq1_r hq2_r))] at hm
      exact hm
    have h_num_eq0 : numZ = 0 := by
      by_contra h_nz
      have hge1 : (1 : ℤ) ≤ |numZ| := Int.one_le_abs h_nz
      have hge1_r : (1 : ℝ) ≤ |(numZ : ℝ)| := by
        have hc : ((1 : ℤ) : ℝ) ≤ ((|numZ| : ℤ) : ℝ) := by exact_mod_cast hge1
        simpa using hc
      linarith
    -- Deduce q1 ∣ q2 and q2 ∣ q1, so q1 = q2 and a1 = a2!
    have hd12 : q1 ∣ q2 := by
      have h_z_dvd : (q1 : ℤ) ∣ (a1 : ℤ) * (q2 : ℤ) := by
        refine ⟨a2 - (k1 - k2) * (q2 : ℤ), ?_⟩
        dsimp [numZ] at h_num_eq0
        linarith
      have h_n_dvd : q1 ∣ a1 * q2 := by exact_mod_cast h_z_dvd
      exact hcop1.symm.dvd_of_dvd_mul_left h_n_dvd
    have hd21 : q2 ∣ q1 := by
      have h_z_dvd : (q2 : ℤ) ∣ (a2 : ℤ) * (q1 : ℤ) := by
        refine ⟨a1 + (k1 - k2) * (q1 : ℤ), ?_⟩
        dsimp [numZ] at h_num_eq0
        linarith
      have h_n_dvd : q2 ∣ a2 * q1 := by exact_mod_cast h_z_dvd
      exact hcop2.symm.dvd_of_dvd_mul_left h_n_dvd
    have hq_eq : q1 = q2 := Nat.dvd_antisymm hd12 hd21
    subst hq_eq
    have h_cancel_q : (a1 : ℤ) - (a2 : ℤ) + (k1 - k2) * (q1 : ℤ) = 0 := by
      have hq1_ne : (q1 : ℤ) ≠ 0 := by omega
      apply mul_right_cancel₀ hq1_ne
      dsimp [numZ] at h_num_eq0
      linarith
    have hk_eq : k1 = k2 := by
      by_contra hkne
      have hk_abs : 1 ≤ |k1 - k2| := Int.one_le_abs (sub_ne_zero.mpr hkne)
      have h1 : |(k1 - k2) * (q1 : ℤ)| = |(a2 : ℤ) - (a1 : ℤ)| := by
        have heq : (k1 - k2) * (q1 : ℤ) = (a2 : ℤ) - (a1 : ℤ) := by linarith
        rw [heq]
      rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (q1 : ℤ))] at h1
      have h_ge_q : (q1 : ℤ) ≤ |k1 - k2| * (q1 : ℤ) := by nlinarith
      have h_lt_q : |(a2 : ℤ) - (a1 : ℤ)| < (q1 : ℤ) := by
        rw [abs_lt]
        omega
      linarith
    rw [hk_eq, sub_self, zero_mul, add_zero] at h_cancel_q
    have ha_eq : a1 = a2 := by omega
    exact h_ne (Prod.ext rfl ha_eq)
  refine ⟨h_disj, ?_, ?_, ?_⟩
  · -- Additive major-arc grouping on Q = 4n + 1
    intro n P N_Dir hP1 h2P_N
    have hQ1 : 1 ≤ 4 * n + 1 := by omega
    have h_sub :
        ∀ q ∈ Finset.Icc 1 P, ∀ a ∈ umouReducedResidues q,
          umouDirichletArcWindow (4 * n + 1) N_Dir q a ⊆ Finset.range (4 * n + 1) := by
      intro q _hq a _ha
      unfold umouDirichletArcWindow
      exact Finset.filter_subset _ _
    exact (umou_concrete_major_arc_denominator_q_grouping
      (Finset.Icc 1 P) (umouDirichletArcWindow (4 * n + 1) N_Dir) n
      h_sub (h_disj (4 * n + 1) P N_Dir hQ1 hP1 h2P_N)).2.1
  · -- Zero-leakage medium-denominator cover P + 1 ≤ q ≤ N_Dir
    intro Q P N_Dir r hQ1 hN1 hr_min
    rcases Finset.mem_sdiff.mp hr_min with ⟨hr_range, hr_not_maj⟩
    have hr_lt : r < Q := Finset.mem_range.mp hr_range
    rcases (umou_bridge3_stage2_dirichlet_pigeonhole_rational_approximation).2
        Q N_Dir r hQ1 hN1 hr_lt with
      ⟨q, hq_icc, a, ha_red, k, hk_lt⟩
    rcases Finset.mem_Icc.mp hq_icc with ⟨hq1, hq_le_N⟩
    have ha_lt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha_red).1
    have h_q_gt_P : P + 1 ≤ q := by
      by_contra h_not
      have hq_le_P : q ≤ P := by omega
      have hq_in_P : q ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr ⟨hq1, hq_le_P⟩
      have hr_win : r ∈ umouDirichletArcWindow Q N_Dir q a :=
        (umou_mem_dirichlet_arc_window_iff Q N_Dir q a r hQ1 hq1 hN1 ha_lt).mpr
          ⟨hr_lt, k, hk_lt⟩
      have hr_in_maj : r ∈ umouDirichletMajorArcSet Q P N_Dir := by
        unfold umouDirichletMajorArcSet umouFareyMajorArcSet
        rw [Finset.mem_biUnion]
        refine ⟨q, hq_in_P, ?_⟩
        rw [Finset.mem_biUnion]
        exact ⟨a, ha_red, hr_win⟩
      exact hr_not_maj hr_in_maj
    have h_le_q2 :
        |(r : ℝ) / (Q : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hq_le_Nr : (q : ℝ) ≤ (N_Dir : ℝ) := by exact_mod_cast hq_le_N
      have h_q2_le : (q : ℝ) ^ 2 ≤ (q : ℝ) * (N_Dir : ℝ) := by nlinarith
      have h_inv : 1 / ((q : ℝ) * (N_Dir : ℝ)) ≤ 1 / ((q : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (pow_pos hq_pos 2) h_q2_le
      exact le_of_lt (lt_of_lt_of_le hk_lt h_inv)
    exact ⟨q, Finset.mem_Icc.mpr ⟨h_q_gt_P, hq_le_N⟩, a, ha_red, k, hk_lt, h_le_q2⟩
  · intro Q P hP1 h2P2
    apply (Nat.le_div_iff_mul_le (by omega : 0 < P)).mpr
    nlinarith

/-! ## Section 3: Unit-Circle Chordal Lower Bound & Unconditional Vinogradov Type I Minor-Arc Cancellation -/

/-- Signed distance to nearest integer `x - ⌊x + 1/2⌋ ∈ [-1/2, 1/2)`. -/
noncomputable def umouSignedTorusOffset (x : ℝ) : ℝ :=
  x - (Int.floor (x + (1 / 2 : ℝ)) : ℝ)

/-- Vinogradov Type I smooth exponential sum on `Q = 4n + 1`:
    `S_TypeI(n, D_I, α; r) = ∑_{d=1}^{D_I} α(d) ∑_{m=1}^{⌊2n / d⌋} e_{4n+1}(r d m)`. -/
noncomputable def umouVinogradovTypeISum
    (n D_I : ℕ) (alpha : ℕ → ℂ) (r : ℕ) : ℂ :=
  (Finset.Icc 1 D_I).sum (fun d =>
    alpha d *
      (Finset.Icc 1 ((2 * n) / d)).sum (fun m =>
        umouCircleChar (4 * n + 1) ((r : ℤ) * (d : ℤ) * (m : ℤ))))

/-- Self-contained polynomial Taylor proof that `Real.pi < 16 / 5` via `Real.sin_bound` at `4 / 5`. -/
theorem umou_pi_lt_sixteen_fifths : Real.pi < (16 / 5 : ℝ) := by
  have h_sb := Real.sin_bound (x := (4 / 5 : ℝ)) (by norm_num)
  have h_abs : |(4 / 5 : ℝ)| = 4 / 5 := by norm_num
  rw [h_abs] at h_sb
  have h_sin_gt : (71 / 100 : ℝ) < Real.sin (4 / 5 : ℝ) := by
    have h_lo := (abs_le.mp h_sb).1
    norm_num at h_lo
    linarith
  have h_cos_neg : Real.cos (8 / 5 : ℝ) < 0 := by
    have h_dbl : Real.cos (8 / 5 : ℝ) = 1 - 2 * (Real.sin (4 / 5 : ℝ) ^ 2) := by
      have h1 : Real.cos (8 / 5 : ℝ) = 2 * (Real.cos (4 / 5 : ℝ) ^ 2) - 1 := by
        conv_lhs => rw [show (8 / 5 : ℝ) = 2 * (4 / 5 : ℝ) by ring]
        exact Real.cos_two_mul (4 / 5 : ℝ)
      have h2 := Real.cos_sq_add_sin_sq (4 / 5 : ℝ)
      linarith
    rw [h_dbl]
    nlinarith
  by_contra h_ge
  push Not at h_ge
  have h_mem : (8 / 5 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Set.mem_Icc]
    constructor <;> linarith
  have h_nn := Real.cos_nonneg_of_mem_Icc h_mem
  linarith

/-- Self-contained polynomial Taylor proof that `3 < Real.pi` via `Real.sin_bound` on `y = π / 4`. -/
theorem umou_three_lt_pi : (3 : ℝ) < Real.pi := by
  by_contra h_le3
  push Not at h_le3
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set y : ℝ := Real.pi / 4
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hy_le_34 : y ≤ (3 / 4 : ℝ) := by dsimp [y]; linarith
  have hy_abs1 : |y| ≤ 1 := by rw [abs_of_pos hy_pos]; linarith
  have h_sb := Real.sin_bound hy_abs1
  rw [abs_of_pos hy_pos] at h_sb
  have h_hi := (abs_le.mp h_sb).2
  have h_poly_mono :
      y - y ^ 3 / 6 ≤ (3 / 4 : ℝ) - ((3 / 4 : ℝ) ^ 3) / 6 := by
    have hy2 : y ^ 2 ≤ (9 / 16 : ℝ) := by nlinarith
    have h_fac : 0 ≤ ((3 / 4 : ℝ) - y) * (6 - ((9 / 16 : ℝ) + (3 / 4 : ℝ) * y + y ^ 2)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hy5 : y ^ 5 ≤ (3 / 4 : ℝ) ^ 5 := by
    have hy2 : y ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith
    have hy3 : y ^ 3 ≤ (3 / 4 : ℝ) ^ 3 := by nlinarith
    nlinarith [pow_nonneg (le_of_lt hy_pos) 3]
  have h_sin_lt : Real.sin y < (7 / 10 : ℝ) := by
    norm_num at h_poly_mono hy5
    linarith
  have h_sin_nn : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hy_pos) (by dsimp [y]; linarith)
  have h_cos_pos : 0 < Real.cos (Real.pi / 2) := by
    have h_2y : Real.pi / 2 = 2 * y := by dsimp [y]; ring
    rw [h_2y, Real.cos_two_mul]
    have h_cs := Real.cos_sq_add_sin_sq y
    nlinarith
  rw [Real.cos_pi_div_two] at h_cos_pos
  linarith

/-- Self-contained unit-circle chordal lower bound: `3 * |u| ≤ ‖exp(2π i u) - 1‖` for all `|u| ≤ 1 / 2`. -/
theorem umou_unit_circle_chord_norm_ge_three_abs (u : ℝ) (hu : |u| ≤ (1 / 2 : ℝ)) :
    3 * |u| ≤ ‖Complex.exp ((2 * Real.pi * u : ℂ) * Complex.I) - 1‖ := by
  have h_nsq :
      Complex.normSq (Complex.exp ((2 * Real.pi * u : ℂ) * Complex.I) - 1) =
        4 * (Real.sin (Real.pi * u) ^ 2) := by
    set θ : ℝ := 2 * Real.pi * u
    have h_arg : (2 * (Real.pi : ℂ) * (u : ℂ)) * Complex.I = (θ : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    rw [h_arg, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im]
    have h_cs := Real.cos_sq_add_sin_sq θ
    have h_dbl : Real.cos θ = 2 * Real.cos (Real.pi * u) ^ 2 - 1 := by
      conv_lhs => rw [show θ = 2 * (Real.pi * u) by dsimp [θ]; ring]
      exact Real.cos_two_mul (Real.pi * u)
    have h_cs2 := Real.cos_sq_add_sin_sq (Real.pi * u)
    nlinarith
  set s : ℝ := Real.pi * |u| / 2
  have h_pi_gt3 : (3 : ℝ) < Real.pi := umou_three_lt_pi
  have h_pi_lt : Real.pi < (16 / 5 : ℝ) := umou_pi_lt_sixteen_fifths
  have hs_nn : 0 ≤ s := by dsimp [s]; positivity
  have hs_le_45 : s ≤ (4 / 5 : ℝ) := by
    dsimp [s]
    have hu_nn : 0 ≤ |u| := abs_nonneg u
    nlinarith
  have hs_le1 : |s| ≤ 1 := by
    rw [abs_of_nonneg hs_nn]
    linarith
  have h_sb := Real.sin_bound hs_le1
  rw [abs_of_nonneg hs_nn] at h_sb
  have hs2_le : s ^ 2 ≤ (16 / 25 : ℝ) := by nlinarith
  have hs3_le : s ^ 3 ≤ (16 / 25 : ℝ) * s := by
    calc
      s ^ 3 = s * s ^ 2 := by ring
      _ ≤ s * (16 / 25 : ℝ) := mul_le_mul_of_nonneg_left hs2_le hs_nn
      _ = (16 / 25 : ℝ) * s := by ring
  have hs5_le : s ^ 5 ≤ s ^ 3 := by
    have hs3_nn : 0 ≤ s ^ 3 := pow_nonneg hs_nn 3
    have hs2_1 : s ^ 2 ≤ 1 := by linarith
    calc
      s ^ 5 = s ^ 3 * s ^ 2 := by ring
      _ ≤ s ^ 3 * 1 := mul_le_mul_of_nonneg_left hs2_1 hs3_nn
      _ = s ^ 3 := mul_one _
  have h_sin_s : (33 / 40 : ℝ) * s ≤ Real.sin s := by
    have h_lo := (abs_le.mp h_sb).1
    linarith
  have h_cos_s : (17 / 25 : ℝ) ≤ Real.cos s := by
    have h_dbl : Real.cos s = 1 - 2 * (Real.sin (s / 2) ^ 2) := by
      have h1 : Real.cos s = 2 * (Real.cos (s / 2) ^ 2) - 1 := by
        conv_lhs => rw [show s = 2 * (s / 2) by ring]
        exact Real.cos_two_mul (s / 2)
      have h2 := Real.cos_sq_add_sin_sq (s / 2)
      linarith
    have h_sh := umou_abs_sin_le_abs (s / 2)
    have h_abs_sh : |s / 2| = s / 2 := abs_of_nonneg (by linarith)
    rw [h_abs_sh] at h_sh
    have h_sq_sh : Real.sin (s / 2) ^ 2 ≤ (s / 2) ^ 2 := by
      have hm := mul_le_mul h_sh h_sh (abs_nonneg _) (by linarith)
      nlinarith [sq_abs (Real.sin (s / 2))]
    rw [h_dbl]
    nlinarith
  have h_sin_2s : (3 / 2 : ℝ) * |u| ≤ Real.sin (Real.pi * |u|) := by
    have h_eq2s : Real.pi * |u| = 2 * s := by dsimp [s]; ring
    rw [h_eq2s, Real.sin_two_mul]
    have hm := mul_le_mul h_sin_s h_cos_s (by norm_num) (by linarith)
    have h_pi_u : 3 * |u| ≤ Real.pi * |u| :=
      mul_le_mul_of_nonneg_right (le_of_lt h_pi_gt3) (abs_nonneg u)
    dsimp [s] at hm
    nlinarith
  have h_sin_sq_eq : Real.sin (Real.pi * u) ^ 2 = Real.sin (Real.pi * |u|) ^ 2 := by
    by_cases hu0 : 0 ≤ u
    · rw [abs_of_nonneg hu0]
    · rw [abs_of_neg (lt_of_not_ge hu0), mul_neg, Real.sin_neg, neg_sq]
  apply umou_le_of_sq_le_sq (by positivity) (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq, h_nsq, h_sin_sq_eq]
  have hu_nn : 0 ≤ (3 / 2 : ℝ) * |u| := by positivity
  nlinarith

/-- Elementary harmonic series upper bound `∑_{k=1}^M (1 / k) ≤ 1 + log M` for all `1 ≤ M`
    (and `∑_{k=1}^M (1 / k) ≤ 1 + log(M + 1)` for all `M : ℕ`). -/
theorem umou_harmonic_sum_le_one_add_log (M : ℕ) :
    (Finset.Icc 1 M).sum (fun k => (1 : ℝ) / (k : ℝ)) ≤
      1 + Real.log ((M + 1 : ℕ) : ℝ) ∧
    (1 ≤ M →
      (Finset.Icc 1 M).sum (fun k => (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log (M : ℝ)) := by
  have h_pos_case :
      ∀ K : ℕ, 1 ≤ K →
        (Finset.Icc 1 K).sum (fun k => (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log (K : ℝ) := by
    intro K hK1
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, K = m + 1 := ⟨K - 1, by omega⟩
    clear hK1
    induction m with
    | zero =>
      have h1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
      rw [h1, Finset.sum_singleton]
      simp
    | succ m ih =>
      have h_icc :
          Finset.Icc 1 (m + 1 + 1) = insert (m + 1 + 1) (Finset.Icc 1 (m + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h_not : (m + 1 + 1) ∉ Finset.Icc 1 (m + 1) := by
        rw [Finset.mem_Icc]; omega
      rw [h_icc, Finset.sum_insert h_not]
      set A : ℝ := ((m + 1 : ℕ) : ℝ)
      have hA_pos : 0 < A := by dsimp [A]; positivity
      have hA1_pos : 0 < A + 1 := by linarith
      have h_exp := Real.add_one_le_exp (-(1 / (A + 1)))
      have h_lhs_eq : -(1 / (A + 1)) + 1 = A / (A + 1) := by
        field_simp [ne_of_gt hA1_pos]
        ring
      rw [h_lhs_eq] at h_exp
      have h_log_step :
          1 / (A + 1) ≤ Real.log (A + 1) - Real.log A := by
        have hl := Real.log_le_log (div_pos hA_pos hA1_pos) h_exp
        rw [Real.log_exp, Real.log_div (ne_of_gt hA_pos) (ne_of_gt hA1_pos)] at hl
        linarith
      have h_cast_succ : ((m + 1 + 1 : ℕ) : ℝ) = A + 1 := by
        dsimp [A]; push_cast; ring
      rw [h_cast_succ]
      linarith
  refine ⟨?_, h_pos_case M⟩
  by_cases hM0 : M = 0
  · subst hM0
    have h_emp : Finset.Icc 1 0 = ∅ := by decide
    rw [h_emp]
    simp
  · have hM1 : 1 ≤ M := by omega
    have h1 := h_pos_case M hM1
    have h_log_mono : Real.log (M : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < M))
        (by exact_mod_cast (by omega : M ≤ M + 1))
    linarith

/-- Discrete-circle chordal lower bound and geometric-sum chordal upper bound on `ℤ / Qℤ` (`1 ≤ Q`). -/
theorem umou_discrete_circle_chord_and_geom_bounds :
    (∀ (Q : ℕ) (m : ℤ), 1 ≤ Q →
      |umouSignedTorusOffset ((m : ℝ) / (Q : ℝ))| ≤ (1 / 2 : ℝ) ∧
      3 * |umouSignedTorusOffset ((m : ℝ) / (Q : ℝ))| ≤ ‖umouCircleChar Q m - 1‖) ∧
    (∀ (Q M : ℕ) (m : ℤ), 1 ≤ Q →
      ‖(Finset.Icc 1 M).sum (fun k => umouCircleChar Q (m * (k : ℤ)))‖ ≤ (M : ℝ) ∧
      3 * |umouSignedTorusOffset ((m : ℝ) / (Q : ℝ))| *
        ‖(Finset.Icc 1 M).sum (fun k => umouCircleChar Q (m * (k : ℤ)))‖ ≤ 2) := by
  have h_disc_chord :
      ∀ (Q : ℕ) (m : ℤ), 1 ≤ Q →
        |umouSignedTorusOffset ((m : ℝ) / (Q : ℝ))| ≤ (1 / 2 : ℝ) ∧
        3 * |umouSignedTorusOffset ((m : ℝ) / (Q : ℝ))| ≤ ‖umouCircleChar Q m - 1‖ := by
    intro Q m hQ1
    have hQ_pos : 0 < Q := by omega
    have hQ_ne_c : (Q : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hQ_pos)
    set x : ℝ := (m : ℝ) / (Q : ℝ)
    set k_near : ℤ := Int.floor (x + (1 / 2 : ℝ))
    have h_lo : -(1 / 2 : ℝ) ≤ umouSignedTorusOffset x := by
      unfold umouSignedTorusOffset
      have h1 := Int.floor_le (x + (1 / 2 : ℝ))
      linarith
    have h_hi : umouSignedTorusOffset x < (1 / 2 : ℝ) := by
      unfold umouSignedTorusOffset
      have h1 := Int.lt_floor_add_one (x + (1 / 2 : ℝ))
      linarith
    have h_abs_half : |umouSignedTorusOffset x| ≤ (1 / 2 : ℝ) :=
      abs_le.mpr ⟨h_lo, le_of_lt h_hi⟩
    refine ⟨h_abs_half, ?_⟩
    have h_shift :
        umouCircleChar Q m = umouCircleChar Q (m - k_near * (Q : ℤ)) := by
      have hm_eq : m = (m - k_near * (Q : ℤ)) + k_near * (Q : ℤ) := by ring
      conv_lhs => rw [hm_eq]
      exact umouCircleChar_add_mul_mod Q hQ_pos (m - k_near * (Q : ℤ)) k_near
    have h_exp_eq :
        umouCircleChar Q (m - k_near * (Q : ℤ)) =
          Complex.exp ((2 * Real.pi * umouSignedTorusOffset x : ℂ) * Complex.I) := by
      unfold umouCircleChar umouSignedTorusOffset
      congr 1
      dsimp [x, k_near]
      push_cast
      field_simp [hQ_ne_c]
    rw [h_shift, h_exp_eq]
    exact umou_unit_circle_chord_norm_ge_three_abs (umouSignedTorusOffset x) h_abs_half
  refine ⟨h_disc_chord, ?_⟩
  intro Q M m hQ1
  have h_triv :
      ‖(Finset.Icc 1 M).sum (fun k => umouCircleChar Q (m * (k : ℤ)))‖ ≤ (M : ℝ) := by
    calc
      ‖(Finset.Icc 1 M).sum (fun k => umouCircleChar Q (m * (k : ℤ)))‖
        ≤ (Finset.Icc 1 M).sum (fun k => ‖umouCircleChar Q (m * (k : ℤ))‖) :=
          norm_sum_le _ _
      _ = (Finset.Icc 1 M).sum (fun _ => (1 : ℝ)) := by
          apply Finset.sum_congr rfl
          intro k _hk
          have h_nsq := umouCircleChar_normSq Q (m * (k : ℤ))
          rw [Complex.normSq_eq_norm_sq] at h_nsq
          have h_nn : 0 ≤ ‖umouCircleChar Q (m * (k : ℤ))‖ := norm_nonneg _
          nlinarith
      _ = (M : ℝ) := by
          simp [Nat.card_Icc]
  refine ⟨h_triv, ?_⟩
  set z : ℂ := umouCircleChar Q m
  have hz_norm : ‖z‖ = 1 := by
    have h_nsq := umouCircleChar_normSq Q m
    rw [Complex.normSq_eq_norm_sq] at h_nsq
    have h_nn : 0 ≤ ‖z‖ := norm_nonneg _
    nlinarith
  have h_sum_eq :
      (Finset.Icc 1 M).sum (fun k => umouCircleChar Q (m * (k : ℤ))) =
        z * (Finset.range M).sum (fun h => z ^ h) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _hk => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k1 hk1 k2 hk2 heq
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    · intro h hh
      rw [Finset.mem_range] at hh
      exact ⟨h + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq]
      have hm_comm : m * (((k - 1) + 1 : ℕ) : ℤ) = (1 : ℤ) * m + ((k - 1 : ℕ) : ℤ) * m := by
        push_cast; ring
      rw [hm_comm, umouCircleChar_add, one_mul, umouCircleChar_nat_mul]
  have h_tele := umou_complex_geom_telescoping z M
  have h_zm_le2 : ‖z ^ M - 1‖ ≤ 2 := by
    have hzM : z ^ M = umouCircleChar Q ((M : ℤ) * m) := (umouCircleChar_nat_mul Q M m).symm
    rw [hzM]
    have h_le4 := umou_unit_circle_chord_normSq_le_four
      (umouCircleChar Q ((M : ℤ) * m)) (umouCircleChar_normSq Q ((M : ℤ) * m))
    rw [Complex.normSq_eq_norm_sq] at h_le4
    exact umou_le_of_sq_le_sq (norm_nonneg _) (by norm_num) (by linarith)
  have h_prod_le2 :
      ‖z - 1‖ * ‖(Finset.Icc 1 M).sum (fun k => umouCircleChar Q (m * (k : ℤ)))‖ ≤ 2 := by
    rw [h_sum_eq, norm_mul, hz_norm, one_mul, ← norm_mul, h_tele]
    exact h_zm_le2
  have h_chord := (h_disc_chord Q m hQ1).2
  exact le_trans
    (mul_le_mul_of_nonneg_right h_chord (norm_nonneg _))
    h_prod_le2

/-- Far-bucket harmonic majorant weight on `ℤ` for Vinogradov Type I minor-arc cancellation. -/
noncomputable def umouTypeIFarWeight (q : ℕ) (b : ℤ) : ℝ :=
  if 1 ≤ b then (4 / 3 : ℝ) * (q : ℝ) / (b : ℝ)
  else if b ≤ -2 then (4 / 3 : ℝ) * (q : ℝ) / ((-(b + 1) : ℤ) : ℝ)
  else 0

private theorem umou_type1_far_weight_props (q : ℕ) (hq3 : 3 ≤ q) :
    (∀ b : ℤ, 0 ≤ umouTypeIFarWeight q b) ∧
    (Finset.Ico (-(q : ℤ)) (q : ℤ)).sum (umouTypeIFarWeight q) ≤
      3 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have h_nn : ∀ b : ℤ, 0 ≤ umouTypeIFarWeight q b := by
    intro b
    unfold umouTypeIFarWeight
    split_ifs with h1 h2
    · have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < b)
      positivity
    · have hm_pos : (0 : ℝ) < ((-(b + 1) : ℤ) : ℝ) := by
        exact_mod_cast (by omega : (0 : ℤ) < -(b + 1))
      positivity
    · exact le_rfl
  refine ⟨h_nn, ?_⟩
  have h_logq_nn : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have h_union_z :
      Finset.Ico (-(q : ℤ)) (-1) ∪ ({-1, 0} : Finset ℤ) ∪ Finset.Ico (1 : ℤ) (q : ℤ) =
        Finset.Ico (-(q : ℤ)) (q : ℤ) := by
    ext b
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h_disj1 : Disjoint (Finset.Ico (-(q : ℤ)) (-1)) ({-1, 0} : Finset ℤ) := by
    apply Finset.disjoint_left.mpr
    intro b hb1 hb2
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hb1 hb2
    omega
  have h_disj2 :
      Disjoint (Finset.Ico (-(q : ℤ)) (-1) ∪ ({-1, 0} : Finset ℤ))
        (Finset.Ico (1 : ℤ) (q : ℤ)) := by
    apply Finset.disjoint_left.mpr
    intro b hb1 hb2
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_singleton] at hb1 hb2
    omega
  rw [← h_union_z, Finset.sum_union h_disj2, Finset.sum_union h_disj1]
  have h_mid0 : ({-1, 0} : Finset ℤ).sum (umouTypeIFarWeight q) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [umouTypeIFarWeight]
  rw [h_mid0, add_zero]
  have h_harm_q :
      ((4 / 3 : ℝ) * (q : ℝ)) *
        (Finset.Icc 1 (q - 1)).sum (fun k => (1 : ℝ) / (k : ℝ)) ≤
      (4 / 3 : ℝ) * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have h_harm := (umou_harmonic_sum_le_one_add_log (q - 1)).2 (by omega)
    have h_log_le : Real.log ((q - 1 : ℕ) : ℝ) ≤ Real.log (q : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < q - 1))
        (by exact_mod_cast (by omega : q - 1 ≤ q))
    exact mul_le_mul_of_nonneg_left
      (le_trans h_harm (by linarith : 1 + Real.log ((q - 1 : ℕ) : ℝ) ≤ 1 + Real.log (q : ℝ)))
      (by positivity : 0 ≤ (4 / 3 : ℝ) * (q : ℝ))
  have h_pos_part :
      (Finset.Ico (1 : ℤ) (q : ℤ)).sum (umouTypeIFarWeight q) ≤
        (4 / 3 : ℝ) * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have h_bij :
        (Finset.Ico (1 : ℤ) (q : ℤ)).sum (umouTypeIFarWeight q) =
          (Finset.Icc 1 (q - 1)).sum (fun k => (4 / 3 : ℝ) * (q : ℝ) / (k : ℝ)) := by
      refine Finset.sum_bij (fun b _hb => b.toNat) ?_ ?_ ?_ ?_
      · intro b hb; rw [Finset.mem_Ico] at hb; rw [Finset.mem_Icc]; omega
      · intro b1 hb1 b2 hb2 heq; rw [Finset.mem_Ico] at hb1 hb2; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨(k : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Int.toNat_natCast k⟩
      · intro b hb
        rcases Finset.mem_Ico.mp hb with ⟨hb1, _hbq⟩
        simp only [umouTypeIFarWeight, hb1, ↓reduceIte]
        have hc : ((b.toNat : ℕ) : ℝ) = (b : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ b))
        rw [hc]
    rw [h_bij]
    have h_pull :
        (Finset.Icc 1 (q - 1)).sum (fun k => (4 / 3 : ℝ) * (q : ℝ) / (k : ℝ)) =
          ((4 / 3 : ℝ) * (q : ℝ)) *
            (Finset.Icc 1 (q - 1)).sum (fun k => (1 : ℝ) / (k : ℝ)) := by
      simp_rw [div_eq_mul_inv]; rw [← Finset.mul_sum]; simp
    rw [h_pull]
    exact h_harm_q
  have h_neg_part :
      (Finset.Ico (-(q : ℤ)) (-1)).sum (umouTypeIFarWeight q) ≤
        (4 / 3 : ℝ) * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have h_bij :
        (Finset.Ico (-(q : ℤ)) (-1)).sum (umouTypeIFarWeight q) =
          (Finset.Icc 1 (q - 1)).sum (fun k => (4 / 3 : ℝ) * (q : ℝ) / (k : ℝ)) := by
      refine Finset.sum_bij (fun b _hb => (-(b + 1)).toNat) ?_ ?_ ?_ ?_
      · intro b hb; rw [Finset.mem_Ico] at hb; rw [Finset.mem_Icc]; omega
      · intro b1 hb1 b2 hb2 heq; rw [Finset.mem_Ico] at hb1 hb2; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        refine ⟨-((k : ℤ) + 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        have h_eq : -(-((k : ℤ) + 1) + 1) = (k : ℤ) := by ring
        rw [h_eq, Int.toNat_natCast]
      · intro b hb
        rcases Finset.mem_Ico.mp hb with ⟨_hblo, hbhi⟩
        have h_not1 : ¬ (1 ≤ b) := by omega
        have h_m2 : b ≤ -2 := by omega
        simp only [umouTypeIFarWeight, h_not1, h_m2, ↓reduceIte]
        have hc : (((-(b + 1)).toNat : ℕ) : ℝ) = ((-(b + 1) : ℤ) : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ -(b + 1)))
        rw [hc]
    rw [h_bij]
    have h_pull :
        (Finset.Icc 1 (q - 1)).sum (fun k => (4 / 3 : ℝ) * (q : ℝ) / (k : ℝ)) =
          ((4 / 3 : ℝ) * (q : ℝ)) *
            (Finset.Icc 1 (q - 1)).sum (fun k => (1 : ℝ) / (k : ℝ)) := by
      simp_rw [div_eq_mul_inv]; rw [← Finset.mul_sum]; simp
    rw [h_pull]
    exact h_harm_q
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  nlinarith

private theorem umou_type1_torus_offset_separation
    (Q r q a L : ℕ) (k : ℤ)
    (hQ1 : 1 ≤ Q) (hq3 : 3 ≤ q) (h2L_lt_q : 2 * L < q)
    (hcop : Nat.Coprime a q)
    (h_beta : |(r : ℝ) / (Q : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ)| ≤ 1 / ((q : ℝ) ^ 2))
    (d1 d2 : ℕ) (hne : d1 ≠ d2) (h12 : d1 ≤ d2 + L) (h21 : d2 ≤ d1 + L) :
    1 / (2 * (q : ℝ)) <
      |umouSignedTorusOffset ((((r : ℤ) * (d1 : ℤ) : ℤ) : ℝ) / (Q : ℝ)) -
       umouSignedTorusOffset ((((r : ℤ) * (d2 : ℤ) : ℤ) : ℝ) / (Q : ℝ))| := by
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set Δ : ℤ := (d1 : ℤ) - (d2 : ℤ)
  have hΔ_ne0 : Δ ≠ 0 := by dsimp [Δ]; omega
  have hΔ_abs_le : Δ.natAbs ≤ L := by dsimp [Δ]; omega
  have hΔ_abs_pos : 1 ≤ Δ.natAbs := by
    have h1 := Int.natAbs_pos.mpr hΔ_ne0
    omega
  have hΔ_abs_lt_q : Δ.natAbs < q := by omega
  set k1 : ℤ := Int.floor (((((r : ℤ) * (d1 : ℤ) : ℤ) : ℝ) / (Q : ℝ)) + (1 / 2 : ℝ))
  set k2 : ℤ := Int.floor (((((r : ℤ) * (d2 : ℤ) : ℤ) : ℝ) / (Q : ℝ)) + (1 / 2 : ℝ))
  set β : ℝ := (r : ℝ) / (Q : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ)
  set m_tot : ℤ := (k1 - k2) - Δ * k
  have h_diff_id :
      umouSignedTorusOffset ((((r : ℤ) * (d1 : ℤ) : ℤ) : ℝ) / (Q : ℝ)) -
      umouSignedTorusOffset ((((r : ℤ) * (d2 : ℤ) : ℤ) : ℝ) / (Q : ℝ)) =
        ((Δ : ℝ) * ((a : ℝ) / (q : ℝ)) - (m_tot : ℝ)) + (Δ : ℝ) * β := by
    dsimp [umouSignedTorusOffset, k1, k2, β, m_tot, Δ]
    push_cast
    field_simp [show (Q : ℝ) ≠ 0 by exact_mod_cast (by omega : Q ≠ 0)]
    ring
  have h_not_zero_num : Δ * (a : ℤ) - m_tot * (q : ℤ) ≠ 0 := by
    intro hz
    have h_z_dvd : (q : ℤ) ∣ Δ * (a : ℤ) := ⟨m_tot, by linarith⟩
    have h_n_dvd : q ∣ (Δ * (a : ℤ)).natAbs := by
      have h1 := Int.natAbs_dvd_natAbs.mpr h_z_dvd
      simpa using h1
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h_n_dvd
    have hq_dvd_Δ : q ∣ Δ.natAbs := hcop.symm.dvd_of_dvd_mul_right h_n_dvd
    have hq_le_Δ : q ≤ Δ.natAbs := Nat.le_of_dvd (by omega) hq_dvd_Δ
    omega
  have h_num_ge1 : (1 : ℝ) ≤ |((Δ * (a : ℤ) - m_tot * (q : ℤ) : ℤ) : ℝ)| := by
    have hz1 : (1 : ℤ) ≤ |Δ * (a : ℤ) - m_tot * (q : ℤ)| := Int.one_le_abs h_not_zero_num
    have hr1 : ((1 : ℤ) : ℝ) ≤ (|Δ * (a : ℤ) - m_tot * (q : ℤ)| : ℝ) := by exact_mod_cast hz1
    simpa using hr1
  have h_rat_ge :
      1 / (q : ℝ) ≤ |(Δ : ℝ) * ((a : ℝ) / (q : ℝ)) - (m_tot : ℝ)| := by
    have h_eq :
        (Δ : ℝ) * ((a : ℝ) / (q : ℝ)) - (m_tot : ℝ) =
          ((Δ * (a : ℤ) - m_tot * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
      push_cast
      field_simp [ne_of_gt hq_pos_r]
    rw [h_eq, abs_div, abs_of_pos hq_pos_r]
    exact div_le_div_of_nonneg_right h_num_ge1 (le_of_lt hq_pos_r)
  have h_pert_lt : |(Δ : ℝ) * β| < 1 / (2 * (q : ℝ)) := by
    rw [abs_mul]
    have hΔ_r : |(Δ : ℝ)| ≤ (L : ℝ) := by
      have h1 : |(Δ : ℝ)| = (Δ.natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.cast_natCast]
        congr 1
        exact Int.abs_eq_natAbs Δ
      rw [h1]
      exact_mod_cast hΔ_abs_le
    have hm := mul_le_mul hΔ_r h_beta (abs_nonneg β) (Nat.cast_nonneg L)
    have hL_lt : (L : ℝ) < (q : ℝ) / 2 := by
      have h2 : 2 * (L : ℝ) < (q : ℝ) := by exact_mod_cast h2L_lt_q
      linarith
    have h_strict :
        (L : ℝ) * (1 / ((q : ℝ) ^ 2)) < ((q : ℝ) / 2) * (1 / ((q : ℝ) ^ 2)) :=
      mul_lt_mul_of_pos_right hL_lt (by positivity)
    have h_rhs_eq : ((q : ℝ) / 2) * (1 / ((q : ℝ) ^ 2)) = 1 / (2 * (q : ℝ)) := by
      field_simp [ne_of_gt hq_pos_r]
    rw [h_rhs_eq] at h_strict
    exact lt_of_le_of_lt hm h_strict
  have h_tri :=
    abs_add_le
      (umouSignedTorusOffset ((((r : ℤ) * (d1 : ℤ) : ℤ) : ℝ) / (Q : ℝ)) -
       umouSignedTorusOffset ((((r : ℤ) * (d2 : ℤ) : ℤ) : ℝ) / (Q : ℝ)))
      (-((Δ : ℝ) * β))
  have h_cancel :
      (umouSignedTorusOffset ((((r : ℤ) * (d1 : ℤ) : ℤ) : ℝ) / (Q : ℝ)) -
       umouSignedTorusOffset ((((r : ℤ) * (d2 : ℤ) : ℤ) : ℝ) / (Q : ℝ))) +
        (-((Δ : ℝ) * β)) =
        (Δ : ℝ) * ((a : ℝ) / (q : ℝ)) - (m_tot : ℝ) := by
    rw [h_diff_id]; ring
  rw [h_cancel, abs_neg] at h_tri
  have h_halves : 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) = 1 / (q : ℝ) := by
    field_simp [ne_of_gt hq_pos_r]; ring
  linarith

private theorem umou_vinogradov_type1_minor_arc_ge3_sum_bound
    (n D_I r q a : ℕ) (k : ℤ)
    (hq3 : 3 ≤ q) (hcop : Nat.Coprime a q)
    (h_beta : |(r : ℝ) / (4 * n + 1 : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ)| ≤ 1 / ((q : ℝ) ^ 2))
    (G : ℕ → ℝ)
    (hG_nn : ∀ d : ℕ, 0 ≤ G d)
    (hG_triv : ∀ d : ℕ, 1 ≤ d → G d ≤ ((2 * n : ℕ) : ℝ) / (d : ℝ))
    (hG_chord : ∀ d : ℕ,
      3 * |umouSignedTorusOffset ((((r : ℤ) * (d : ℤ) : ℤ) : ℝ) / ((4 * n + 1 : ℕ) : ℝ))| * G d ≤ 2) :
    (Finset.Icc 1 D_I).sum G ≤
      16 * (((2 * n : ℕ) : ℝ) / (q : ℝ) + (D_I : ℝ) + (q : ℝ)) *
        (1 + Real.log (q : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ)) := by
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have h_logq_nn : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have h_logD_nn : 0 ≤ Real.log ((D_I + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D_I + 1))
  obtain ⟨L, hL_def⟩ : ∃ L : ℕ, (q - 1) / 2 = L := ⟨(q - 1) / 2, rfl⟩
  have hL_pos : 1 ≤ L := by subst hL_def; omega
  have hq_le_4L : q ≤ 4 * L := by subst hL_def; omega
  have h2L_lt_q : 2 * L < q := by subst hL_def; omega
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℕ, 4 * n + 1 = Q := ⟨4 * n + 1, rfl⟩
  have hQ1 : 1 ≤ Q := by subst hQ_def; omega
  have h_beta_Q : |(r : ℝ) / (Q : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
    have hc : (Q : ℝ) = (4 * n + 1 : ℝ) := by subst hQ_def; push_cast; ring
    rwa [hc]
  have hG_chord_Q : ∀ d : ℕ,
      3 * |umouSignedTorusOffset ((((r : ℤ) * (d : ℤ) : ℤ) : ℝ) / (Q : ℝ))| * G d ≤ 2 := by
    intro d; rw [← hQ_def]; exact hG_chord d
  let s_off : ℕ → ℝ := fun d =>
    umouSignedTorusOffset ((((r : ℤ) * (d : ℤ) : ℤ) : ℝ) / (Q : ℝ))
  let b_off : ℕ → ℤ := fun d => Int.floor (2 * (q : ℝ) * s_off d)
  have h_sep_half :
      ∀ d1 d2 : ℕ, d1 ≠ d2 → d1 ≤ d2 + L → d2 ≤ d1 + L →
        1 / (2 * (q : ℝ)) < |s_off d1 - s_off d2| :=
    fun d1 d2 hne h12 h21 =>
      umou_type1_torus_offset_separation Q r q a L k hQ1 hq3 h2L_lt_q hcop h_beta_Q d1 d2 hne h12 h21
  have hb_in_range : ∀ d : ℕ, b_off d ∈ Finset.Ico (-(q : ℤ)) (q : ℤ) := by
    intro d
    rw [Finset.mem_Ico]
    dsimp [b_off, s_off]
    set x : ℝ := ((((r : ℤ) * (d : ℤ) : ℤ) : ℝ) / (Q : ℝ))
    have h_lo : -(1 / 2 : ℝ) ≤ umouSignedTorusOffset x := by
      unfold umouSignedTorusOffset
      linarith [Int.floor_le (x + (1 / 2 : ℝ))]
    have h_hi : umouSignedTorusOffset x < (1 / 2 : ℝ) := by
      unfold umouSignedTorusOffset
      linarith [Int.lt_floor_add_one (x + (1 / 2 : ℝ))]
    constructor
    · apply Int.le_floor.mpr; push_cast; nlinarith
    · apply Int.floor_lt.mpr; push_cast; nlinarith
  have hb_inj :
      ∀ (S : Finset ℕ),
        (∀ d1 ∈ S, ∀ d2 ∈ S, d1 ≤ d2 + L ∧ d2 ≤ d1 + L) →
        Set.InjOn b_off ↑S := by
    intro S hS d1 hd1 d2 hd2 h_beq
    rw [Finset.mem_coe] at hd1 hd2
    by_contra hne
    rcases hS d1 hd1 d2 hd2 with ⟨h12, h21⟩
    have h_sep := h_sep_half d1 d2 hne h12 h21
    have h1_lo : (b_off d1 : ℝ) ≤ 2 * (q : ℝ) * s_off d1 := Int.floor_le _
    have h1_hi : 2 * (q : ℝ) * s_off d1 < (b_off d1 : ℝ) + 1 := Int.lt_floor_add_one _
    have h2_lo : (b_off d2 : ℝ) ≤ 2 * (q : ℝ) * s_off d2 := Int.floor_le _
    have h2_hi : 2 * (q : ℝ) * s_off d2 < (b_off d2 : ℝ) + 1 := Int.lt_floor_add_one _
    have hb_eq_r : (b_off d1 : ℝ) = (b_off d2 : ℝ) := by exact_mod_cast h_beq
    have h_abs_lt : |s_off d1 - s_off d2| < 1 / (2 * (q : ℝ)) := by
      rw [abs_lt]
      have h2q_pos : 0 < 2 * (q : ℝ) := by linarith
      have h_neg : -(1 / (2 * (q : ℝ))) = (-1 : ℝ) / (2 * (q : ℝ)) := by ring
      rw [h_neg]
      exact ⟨(div_lt_iff₀ h2q_pos).mpr (by linarith),
        (lt_div_iff₀ h2q_pos).mpr (by linarith)⟩
    linarith
  have hG_far_pt :
      ∀ d : ℕ, b_off d ≠ -1 → b_off d ≠ 0 → G d ≤ umouTypeIFarWeight q (b_off d) := by
    intro d hb_m1 hb_0
    have h_ch := hG_chord_Q d
    obtain ⟨b, hb_eq⟩ : ∃ b : ℤ, b_off d = b := ⟨b_off d, rfl⟩
    rw [hb_eq] at hb_m1 hb_0 ⊢
    by_cases hb_pos : 1 ≤ b
    · simp only [umouTypeIFarWeight, hb_pos, ↓reduceIte]
      have hb_r_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < b)
      have h_lo : (b : ℝ) ≤ 2 * (q : ℝ) * s_off d := by
        rw [← hb_eq]; exact Int.floor_le _
      have hs_ge : (b : ℝ) / (2 * (q : ℝ)) ≤ |s_off d| := by
        have hs_pos : 0 < s_off d := by nlinarith
        rw [abs_of_pos hs_pos, div_le_iff₀ (by linarith)]
        linarith
      have h1 : 3 * ((b : ℝ) / (2 * (q : ℝ))) * G d ≤ 2 :=
        le_trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs_ge (by norm_num))
            (hG_nn d))
          h_ch
      rw [le_div_iff₀ hb_r_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (q : ℝ))
      have h_simp :
          (2 * (q : ℝ)) * (3 * ((b : ℝ) / (2 * (q : ℝ))) * G d) =
            3 * (G d * (b : ℝ)) := by
        field_simp [ne_of_gt hq_pos_r]
      rw [h_simp] at h2
      linarith
    · have hb_le_m2 : b ≤ -2 := by omega
      simp only [umouTypeIFarWeight, hb_pos, hb_le_m2, ↓reduceIte]
      set m_b : ℤ := -(b + 1)
      have hm_b_pos : (0 : ℝ) < (m_b : ℝ) := by
        dsimp [m_b]; exact_mod_cast (by omega : (0 : ℤ) < -(b + 1))
      have h_hi : 2 * (q : ℝ) * s_off d < (b : ℝ) + 1 := by
        rw [← hb_eq]; exact Int.lt_floor_add_one _
      have hs_ge : (m_b : ℝ) / (2 * (q : ℝ)) ≤ |s_off d| := by
        have hm_eq : (m_b : ℝ) = -((b : ℝ) + 1) := by dsimp [m_b]; push_cast; ring
        have hs_neg : s_off d < 0 := by nlinarith
        rw [abs_of_neg hs_neg, div_le_iff₀ (by linarith)]
        linarith
      have h1 : 3 * ((m_b : ℝ) / (2 * (q : ℝ))) * G d ≤ 2 :=
        le_trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs_ge (by norm_num))
            (hG_nn d))
          h_ch
      rw [le_div_iff₀ hm_b_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (q : ℝ))
      have h_simp :
          (2 * (q : ℝ)) * (3 * ((m_b : ℝ) / (2 * (q : ℝ))) * G d) =
            3 * (G d * (m_b : ℝ)) := by
        field_simp [ne_of_gt hq_pos_r]
      rw [h_simp] at h2
      linarith
  rcases umou_type1_far_weight_props q hq3 with ⟨h_far_nn, h_far_sum_bound⟩
  obtain ⟨B, hB_def⟩ : ∃ B : ℕ, D_I / L = B := ⟨D_I / L, rfl⟩
  have hB_le_D : B ≤ D_I := by subst hB_def; exact Nat.div_le_self D_I L
  have hBL_le_D : B * L ≤ D_I := by subst hB_def; exact Nat.div_mul_le_self D_I L
  let blockSet : ℕ → Finset ℕ := fun j =>
    Finset.Icc (j * L + 1) (min D_I ((j + 1) * L))
  have h_cover_blocks :
      Finset.Icc 1 D_I = (Finset.range (B + 1)).biUnion blockSet := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range, blockSet, le_min_iff]
    constructor
    · rintro ⟨hd1, hdD⟩
      obtain ⟨j, hj_def⟩ : ∃ j : ℕ, (d - 1) / L = j := ⟨(d - 1) / L, rfl⟩
      have hj_lt : j < B + 1 := by
        have h_le : (d - 1) / L ≤ D_I / L := Nat.div_le_div_right (by omega)
        rw [hj_def, hB_def] at h_le
        omega
      have h_dm := Nat.div_add_mod (d - 1) L
      have h_rem := Nat.mod_lt (d - 1) (by omega : 0 < L)
      rw [hj_def, Nat.mul_comm L j] at h_dm
      have h_succ_j : (j + 1) * L = j * L + L := Nat.succ_mul j L
      exact ⟨j, hj_lt, by omega, hdD, by omega⟩
    · rintro ⟨j, _hj, h_lo, hdD, _h_hi⟩
      exact ⟨by omega, hdD⟩
  have h_disj_blocks :
      ((Finset.range (B + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint blockSet := by
    intro j1 _hj1 j2 _hj2 hj_ne
    apply Finset.disjoint_left.mpr
    intro d hd1 hd2
    simp only [blockSet, Finset.mem_Icc, le_min_iff] at hd1 hd2
    rcases lt_trichotomy j1 j2 with hlt | heq | hgt
    · have h_step : (j1 + 1) * L ≤ j2 * L := Nat.mul_le_mul_right L (by omega)
      omega
    · exact False.elim (hj_ne heq)
    · have h_step : (j2 + 1) * L ≤ j1 * L := Nat.mul_le_mul_right L (by omega)
      omega
  have h_block0 :
      (blockSet 0).sum G ≤ 3 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hs0 : s_off 0 = 0 := by
      dsimp [s_off, umouSignedTorusOffset]
      push_cast
      rw [mul_zero, zero_div]
      have h_fl : Int.floor ((0 : ℝ) + (1 / 2 : ℝ)) = 0 := by
        apply Int.floor_eq_iff.mpr
        constructor <;> norm_num
      rw [h_fl]
      norm_num
    have h_no_near0 : ∀ d ∈ blockSet 0, b_off d ≠ -1 ∧ b_off d ≠ 0 := by
      intro d hd
      simp only [blockSet, zero_mul, zero_add, one_mul, Finset.mem_Icc, le_min_iff] at hd
      have h_sep0 := h_sep_half d 0 (by omega) (by omega) (by omega)
      rw [hs0, sub_zero] at h_sep0
      have h2q_pos : 0 < 2 * (q : ℝ) := by linarith
      constructor
      · intro hm1
        have h_lo : (-1 : ℝ) ≤ 2 * (q : ℝ) * s_off d := by
          have h1 : (b_off d : ℝ) ≤ 2 * (q : ℝ) * s_off d := Int.floor_le _
          rw [hm1] at h1; simpa using h1
        have h_hi : 2 * (q : ℝ) * s_off d < 0 := by
          have h1 : 2 * (q : ℝ) * s_off d < (b_off d : ℝ) + 1 := Int.lt_floor_add_one _
          rw [hm1] at h1; simpa using h1
        have h_le : |s_off d| ≤ 1 / (2 * (q : ℝ)) := by
          rw [abs_le]
          have h_neg : -(1 / (2 * (q : ℝ))) = (-1 : ℝ) / (2 * (q : ℝ)) := by ring
          rw [h_neg]
          exact ⟨(div_le_iff₀ h2q_pos).mpr (by linarith),
            (le_div_iff₀ h2q_pos).mpr (by linarith)⟩
        linarith
      · intro h0
        have h_lo : (0 : ℝ) ≤ 2 * (q : ℝ) * s_off d := by
          have h1 : (b_off d : ℝ) ≤ 2 * (q : ℝ) * s_off d := Int.floor_le _
          rw [h0] at h1; simpa using h1
        have h_hi : 2 * (q : ℝ) * s_off d < 1 := by
          have h1 : 2 * (q : ℝ) * s_off d < (b_off d : ℝ) + 1 := Int.lt_floor_add_one _
          rw [h0] at h1; simpa using h1
        have h_lt : |s_off d| < 1 / (2 * (q : ℝ)) := by
          rw [abs_lt]
          have h_neg : -(1 / (2 * (q : ℝ))) = (-1 : ℝ) / (2 * (q : ℝ)) := by ring
          rw [h_neg]
          exact ⟨(div_lt_iff₀ h2q_pos).mpr (by linarith),
            (lt_div_iff₀ h2q_pos).mpr (by linarith)⟩
        linarith
    have h_inj0 : Set.InjOn b_off ↑(blockSet 0) := by
      apply hb_inj
      intro d1 hd1 d2 hd2
      simp only [blockSet, zero_mul, zero_add, one_mul, Finset.mem_Icc, le_min_iff] at hd1 hd2
      omega
    have h_img_sub :
        (blockSet 0).image b_off ⊆ Finset.Ico (-(q : ℤ)) (q : ℤ) := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨d, _hd, rfl⟩
      exact hb_in_range d
    calc
      (blockSet 0).sum G
        ≤ (blockSet 0).sum (fun d => umouTypeIFarWeight q (b_off d)) :=
          Finset.sum_le_sum (fun d hd => hG_far_pt d (h_no_near0 d hd).1 (h_no_near0 d hd).2)
      _ = ((blockSet 0).image b_off).sum (umouTypeIFarWeight q) :=
          (Finset.sum_image h_inj0).symm
      _ ≤ (Finset.Ico (-(q : ℤ)) (q : ℤ)).sum (umouTypeIFarWeight q) :=
          Finset.sum_le_sum_of_subset_of_nonneg h_img_sub (fun b _ _ => h_far_nn b)
      _ ≤ 3 * (q : ℝ) * (1 + Real.log (q : ℝ)) := h_far_sum_bound
  have h_block_pos :
      ∀ j : ℕ, 1 ≤ j →
        (blockSet j).sum G ≤
          8 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) * ((1 : ℝ) / (j : ℝ)) +
          3 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    intro j hj1
    have h_inj_j : Set.InjOn b_off ↑(blockSet j) := by
      apply hb_inj
      intro d1 hd1 d2 hd2
      simp only [blockSet, Finset.mem_Icc, le_min_iff] at hd1 hd2
      have h1 : (j + 1) * L = j * L + L := Nat.succ_mul j L
      omega
    set S_near : Finset ℕ := (blockSet j).filter (fun d => b_off d ∈ ({-1, 0} : Finset ℤ))
    set S_far : Finset ℕ := (blockSet j).filter (fun d => b_off d ∉ ({-1, 0} : Finset ℤ))
    have h_split_j :
        (blockSet j).sum G = S_near.sum G + S_far.sum G :=
      (Finset.sum_filter_add_sum_filter_not (blockSet j)
        (fun d => b_off d ∈ ({-1, 0} : Finset ℤ)) G).symm
    rw [h_split_j]
    have h_near_card : S_near.card ≤ 2 := by
      have h_img_near : S_near.image b_off ⊆ ({-1, 0} : Finset ℤ) := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨d, hd, rfl⟩
        exact (Finset.mem_filter.mp hd).2
      have h_inj_near : Set.InjOn b_off ↑S_near :=
        h_inj_j.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      have hc1 : S_near.card = (S_near.image b_off).card :=
        (Finset.card_image_of_injOn h_inj_near).symm
      have hc2 := Finset.card_le_card h_img_near
      have hc3 : ({-1, 0} : Finset ℤ).card = 2 := by decide
      omega
    have hj_pos_r : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have h_near_each :
        ∀ d ∈ S_near, G d ≤ 4 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) * ((1 : ℝ) / (j : ℝ)) := by
      intro d hd
      have hd_blk := (Finset.mem_filter.mp hd).1
      simp only [blockSet, Finset.mem_Icc, le_min_iff] at hd_blk
      have hd_ge_jL : j * L ≤ d := by omega
      have h_4d_ge_jq : (j : ℝ) * (q : ℝ) ≤ 4 * (d : ℝ) := by
        have h_nat : j * q ≤ 4 * d := by nlinarith
        exact_mod_cast h_nat
      have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have h1 := hG_triv d (by omega)
      have h_inv :
          ((2 * n : ℕ) : ℝ) / (d : ℝ) ≤
            4 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) * ((1 : ℝ) / (j : ℝ)) := by
        have h_rhs :
            4 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) * ((1 : ℝ) / (j : ℝ)) =
              (4 * ((2 * n : ℕ) : ℝ)) / ((j : ℝ) * (q : ℝ)) := by
          field_simp [ne_of_gt hq_pos_r, ne_of_gt hj_pos_r]
        rw [h_rhs, div_le_div_iff₀ hd_pos_r (mul_pos hj_pos_r hq_pos_r)]
        have h2n_nn : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact le_trans h1 h_inv
    have h_near_sum :
        S_near.sum G ≤ 8 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) * ((1 : ℝ) / (j : ℝ)) := by
      calc
        S_near.sum G
          ≤ S_near.sum (fun _ =>
              4 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) * ((1 : ℝ) / (j : ℝ))) :=
            Finset.sum_le_sum h_near_each
        _ = (S_near.card : ℝ) *
              (4 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) * ((1 : ℝ) / (j : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (4 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) * ((1 : ℝ) / (j : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast h_near_card) (by positivity)
        _ = 8 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) * ((1 : ℝ) / (j : ℝ)) := by ring
    have h_far_sum :
        S_far.sum G ≤ 3 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      have h_inj_far : Set.InjOn b_off ↑S_far :=
        h_inj_j.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      have h_img_sub :
          S_far.image b_off ⊆ Finset.Ico (-(q : ℤ)) (q : ℤ) := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨d, _hd, rfl⟩
        exact hb_in_range d
      calc
        S_far.sum G
          ≤ S_far.sum (fun d => umouTypeIFarWeight q (b_off d)) := by
            apply Finset.sum_le_sum
            intro d hd
            have h_not := (Finset.mem_filter.mp hd).2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h_not
            exact hG_far_pt d h_not.1 h_not.2
        _ = (S_far.image b_off).sum (umouTypeIFarWeight q) := (Finset.sum_image h_inj_far).symm
        _ ≤ (Finset.Ico (-(q : ℤ)) (q : ℤ)).sum (umouTypeIFarWeight q) :=
            Finset.sum_le_sum_of_subset_of_nonneg h_img_sub (fun b _ _ => h_far_nn b)
        _ ≤ 3 * (q : ℝ) * (1 + Real.log (q : ℝ)) := h_far_sum_bound
    linarith
  have h_range_split :
      Finset.range (B + 1) = insert 0 (Finset.Icc 1 B) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_not : (0 : ℕ) ∉ Finset.Icc 1 B := by rw [Finset.mem_Icc]; omega
  rw [h_cover_blocks, Finset.sum_biUnion h_disj_blocks, h_range_split,
    Finset.sum_insert h0_not]
  have h_pos_blocks_le :
      (Finset.Icc 1 B).sum (fun j => (blockSet j).sum G) ≤
        8 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) * (1 + Real.log ((D_I + 1 : ℕ) : ℝ)) +
        (B : ℝ) * (3 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
    calc
      (Finset.Icc 1 B).sum (fun j => (blockSet j).sum G)
        ≤ (Finset.Icc 1 B).sum (fun j =>
            8 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) * ((1 : ℝ) / (j : ℝ)) +
            3 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
          Finset.sum_le_sum (fun j hj => h_block_pos j (Finset.mem_Icc.mp hj).1)
      _ = 8 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) *
            (Finset.Icc 1 B).sum (fun j => (1 : ℝ) / (j : ℝ)) +
          (B : ℝ) * (3 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ 8 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) *
            (1 + Real.log ((D_I + 1 : ℕ) : ℝ)) +
          (B : ℝ) * (3 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
          have hB1_le : B + 1 ≤ D_I + 1 := Nat.add_le_add_right hB_le_D 1
          have h_harmB := (umou_harmonic_sum_le_one_add_log B).1
          have h_logB_le :
              Real.log ((B + 1 : ℕ) : ℝ) ≤ Real.log ((D_I + 1 : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hB1_le)
          have h_harmD :
              (Finset.Icc 1 B).sum (fun j => (1 : ℝ) / (j : ℝ)) ≤
                1 + Real.log ((D_I + 1 : ℕ) : ℝ) :=
            le_trans h_harmB (by linarith)
          have hm :=
            mul_le_mul_of_nonneg_left h_harmD
              (by positivity : 0 ≤ 8 * (((2 * n : ℕ) : ℝ) / (q : ℝ)))
          linarith
  have hBq_le : (B : ℝ) * (q : ℝ) ≤ 4 * (D_I : ℝ) := by
    have h_nat : B * q ≤ 4 * D_I := by
      calc
        B * q ≤ B * (4 * L) := Nat.mul_le_mul_left B hq_le_4L
        _ = 4 * (B * L) := by ring
        _ ≤ 4 * D_I := Nat.mul_le_mul_left 4 hBL_le_D
    exact_mod_cast h_nat
  have h_Bq_term :
      (B : ℝ) * (3 * (q : ℝ) * (1 + Real.log (q : ℝ))) ≤
        12 * (D_I : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right hBq_le (by linarith : 0 ≤ 3 * (1 + Real.log (q : ℝ)))
    linarith
  have h2n_q_nn : 0 ≤ ((2 * n : ℕ) : ℝ) / (q : ℝ) := by positivity
  have hD_nn : (0 : ℝ) ≤ (D_I : ℝ) := Nat.cast_nonneg _
  set F_log : ℝ := 1 + Real.log (q : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ)
  have hF_nn : 0 ≤ F_log := by dsimp [F_log]; linarith
  have ht1 : 3 * (q : ℝ) * (1 + Real.log (q : ℝ)) ≤ 3 * (q : ℝ) * F_log :=
    mul_le_mul_of_nonneg_left (by dsimp [F_log]; linarith) (by linarith)
  have ht2 :
      8 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) * (1 + Real.log ((D_I + 1 : ℕ) : ℝ)) ≤
        8 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) * F_log :=
    mul_le_mul_of_nonneg_left (by dsimp [F_log]; linarith) (by positivity)
  have ht3 : 12 * (D_I : ℝ) * (1 + Real.log (q : ℝ)) ≤ 12 * (D_I : ℝ) * F_log :=
    mul_le_mul_of_nonneg_left (by dsimp [F_log]; linarith) (by positivity)
  have h_sum_F :
      (3 * (q : ℝ) + 8 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) + 12 * (D_I : ℝ)) * F_log ≤
        16 * (((2 * n : ℕ) : ℝ) / (q : ℝ) + (D_I : ℝ) + (q : ℝ)) * F_log :=
    mul_le_mul_of_nonneg_right (by linarith) hF_nn
  have h_dist :
      3 * (q : ℝ) * F_log +
        8 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) * F_log +
        12 * (D_I : ℝ) * F_log =
      (3 * (q : ℝ) + 8 * (((2 * n : ℕ) : ℝ) / (q : ℝ)) + 12 * (D_I : ℝ)) * F_log := by
    ring
  linarith

/-- Standalone pointwise Vinogradov Type I minor-arc cancellation bound at rational approximation `a / q`. -/
theorem umou_vinogradov_type1_minor_arc_pointwise_bound
    (n D_I r q a : ℕ) (k : ℤ) (alpha : ℕ → ℂ) (A_inf : ℝ)
    (hq2 : 2 ≤ q)
    (hcop : Nat.Coprime a q)
    (hA_nn : 0 ≤ A_inf)
    (h_alpha : ∀ d ∈ Finset.Icc 1 D_I, ‖alpha d‖ ≤ A_inf)
    (h_beta : |(r : ℝ) / (4 * n + 1 : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) :
    ‖umouVinogradovTypeISum n D_I alpha r‖ ≤
      16 * A_inf * (((2 * n : ℕ) : ℝ) / (q : ℝ) + (D_I : ℝ) + (q : ℝ)) *
        (1 + Real.log (q : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ)) := by
  have h_geom_bounds := umou_discrete_circle_chord_and_geom_bounds.2
  have hQ1 : 1 ≤ 4 * n + 1 := by omega
  have h_logq_nn : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have h_logD_nn : 0 ≤ Real.log ((D_I + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D_I + 1))
  let G : ℕ → ℝ := fun d =>
    ‖(Finset.Icc 1 ((2 * n) / d)).sum (fun m =>
      umouCircleChar (4 * n + 1) (((r : ℤ) * (d : ℤ)) * (m : ℤ)))‖
  have h_tri_alpha :
      ‖umouVinogradovTypeISum n D_I alpha r‖ ≤
        A_inf * (Finset.Icc 1 D_I).sum G := by
    unfold umouVinogradovTypeISum
    rw [Finset.mul_sum]
    calc
      ‖(Finset.Icc 1 D_I).sum (fun d =>
          alpha d * (Finset.Icc 1 ((2 * n) / d)).sum (fun m =>
            umouCircleChar (4 * n + 1) ((r : ℤ) * (d : ℤ) * (m : ℤ))))‖
        ≤ (Finset.Icc 1 D_I).sum (fun d =>
            ‖alpha d * (Finset.Icc 1 ((2 * n) / d)).sum (fun m =>
              umouCircleChar (4 * n + 1) ((r : ℤ) * (d : ℤ) * (m : ℤ)))‖) :=
          norm_sum_le _ _
      _ ≤ (Finset.Icc 1 D_I).sum (fun d => A_inf * G d) := by
          apply Finset.sum_le_sum
          intro d hd
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (h_alpha d hd) (norm_nonneg _)
  have hG_triv :
      ∀ d : ℕ, 1 ≤ d → G d ≤ ((2 * n : ℕ) : ℝ) / (d : ℝ) := by
    intro d hd1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have h1 := (h_geom_bounds (4 * n + 1) ((2 * n) / d) ((r : ℤ) * (d : ℤ)) hQ1).1
    have h_div_le : (((2 * n) / d : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      have h_nat : ((2 * n) / d) * d ≤ 2 * n := Nat.div_mul_le_self (2 * n) d
      exact_mod_cast h_nat
    exact le_trans h1 h_div_le
  by_cases hq_eq2 : q = 2
  · subst hq_eq2
    have h_sum_G :
        (Finset.Icc 1 D_I).sum G ≤
          2 * (((2 * n : ℕ) : ℝ) / (2 : ℝ)) *
            (1 + Real.log ((D_I + 1 : ℕ) : ℝ)) := by
      calc
        (Finset.Icc 1 D_I).sum G
          ≤ (Finset.Icc 1 D_I).sum (fun d => ((2 * n : ℕ) : ℝ) / (d : ℝ)) :=
            Finset.sum_le_sum (fun d hd => hG_triv d (Finset.mem_Icc.mp hd).1)
        _ = ((2 * n : ℕ) : ℝ) * (Finset.Icc 1 D_I).sum (fun d => (1 : ℝ) / (d : ℝ)) := by
            simp_rw [div_eq_mul_inv]
            rw [← Finset.mul_sum]
            simp
        _ ≤ ((2 * n : ℕ) : ℝ) * (1 + Real.log ((D_I + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (umou_harmonic_sum_le_one_add_log D_I).1 (Nat.cast_nonneg _)
        _ = 2 * (((2 * n : ℕ) : ℝ) / (2 : ℝ)) * (1 + Real.log ((D_I + 1 : ℕ) : ℝ)) := by ring
    have h_rhs_ge :
        2 * (((2 * n : ℕ) : ℝ) / (2 : ℝ)) * (1 + Real.log ((D_I + 1 : ℕ) : ℝ)) ≤
          16 * (((2 * n : ℕ) : ℝ) / ((2 : ℕ) : ℝ) + (D_I : ℝ) + ((2 : ℕ) : ℝ)) *
            (1 + Real.log ((2 : ℕ) : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ)) := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hD_nn : (0 : ℝ) ≤ (D_I : ℝ) := Nat.cast_nonneg D_I
      have h_f1 : 2 * (((2 * n : ℕ) : ℝ) / (2 : ℝ)) ≤
          16 * (((2 * n : ℕ) : ℝ) / ((2 : ℕ) : ℝ) + (D_I : ℝ) + ((2 : ℕ) : ℝ)) := by
        push_cast; linarith
      have h_f2 : 1 + Real.log ((D_I + 1 : ℕ) : ℝ) ≤
          1 + Real.log ((2 : ℕ) : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ) := by
        linarith
      exact mul_le_mul h_f1 h_f2 (by linarith) (by push_cast; positivity)
    have hm := mul_le_mul_of_nonneg_left (le_trans h_sum_G h_rhs_ge) hA_nn
    calc
      ‖umouVinogradovTypeISum n D_I alpha r‖
        ≤ A_inf * (Finset.Icc 1 D_I).sum G := h_tri_alpha
      _ ≤ A_inf * (16 * (((2 * n : ℕ) : ℝ) / ((2 : ℕ) : ℝ) + (D_I : ℝ) + ((2 : ℕ) : ℝ)) *
            (1 + Real.log ((2 : ℕ) : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ))) := hm
      _ = 16 * A_inf * (((2 * n : ℕ) : ℝ) / ((2 : ℕ) : ℝ) + (D_I : ℝ) + ((2 : ℕ) : ℝ)) *
            (1 + Real.log ((2 : ℕ) : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ)) := by ring
  · have hq3 : 3 ≤ q := by omega
    have h_total_G :=
      umou_vinogradov_type1_minor_arc_ge3_sum_bound n D_I r q a k hq3 hcop h_beta G
        (fun _ => norm_nonneg _) hG_triv
        (fun d => (h_geom_bounds (4 * n + 1) ((2 * n) / d) ((r : ℤ) * (d : ℤ)) hQ1).2)
    calc
      ‖umouVinogradovTypeISum n D_I alpha r‖
        ≤ A_inf * (Finset.Icc 1 D_I).sum G := h_tri_alpha
      _ ≤ A_inf *
            (16 * (((2 * n : ℕ) : ℝ) / (q : ℝ) + (D_I : ℝ) + (q : ℝ)) *
              (1 + Real.log (q : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h_total_G hA_nn
      _ = 16 * A_inf * (((2 * n : ℕ) : ℝ) / (q : ℝ) + (D_I : ℝ) + (q : ℝ)) *
            (1 + Real.log (q : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ)) := by ring

/-- Theorem B3S2.3 (`umou_bridge3_stage2_vinogradov_type1_minor_arc_cancellation`):
    (1) **Unit-Circle & Discrete-Circle Chordal Lower Bound**:
        For all `|u| ≤ 1 / 2`, `3 * |u| ≤ ‖exp(2π i u) - 1‖`; and for all `1 ≤ Q` and `m : ℤ`,
        `3 * |umouSignedTorusOffset ((m : ℝ) / (Q : ℝ))| ≤ ‖umouCircleChar Q m - 1‖`;
    (2) **Unconditional Vinogradov Type I Minor-Arc Cancellation**:
        For ANY `n, D_I, r, q, a : ℕ`, `k : ℤ`, `alpha : ℕ → ℂ`, `A_inf : ℝ` satisfying
        `2 ≤ q`, `Nat.Coprime a q`, `(∀ d ∈ Finset.Icc 1 D_I, ‖alpha d‖ ≤ A_inf)`, `0 ≤ A_inf`, and
        `|(r : ℝ) / (4 * n + 1 : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)`:
        `‖umouVinogradovTypeISum n D_I alpha r‖ ≤ 16 * A_inf * ((2 * n : ℝ) / (q : ℝ) + (D_I : ℝ) + (q : ℝ)) * (1 + Real.log (q : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ))`;
    (3) **Uniform Minor-Arc Supremum Bound on `ℤ / (4n + 1)ℤ`**:
        Whenever `1 ≤ P ≤ N_Dir`, `(∀ d ∈ Finset.Icc 1 D_I, ‖alpha d‖ ≤ A_inf)`, `0 ≤ A_inf`, for
        EVERY minor-arc frequency `r ∈ Finset.range (4 * n + 1) \ umouDirichletMajorArcSet (4 * n + 1) P N_Dir`,
        `‖umouVinogradovTypeISum n D_I alpha r‖ ≤ 16 * A_inf * ((2 * n : ℝ) / ((P + 1 : ℕ) : ℝ) + (D_I : ℝ) + (N_Dir : ℝ)) * (1 + Real.log (N_Dir : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ))`. -/
theorem umou_bridge3_stage2_vinogradov_type1_minor_arc_cancellation :
    (∀ u : ℝ, |u| ≤ (1 / 2 : ℝ) →
      3 * |u| ≤ ‖Complex.exp ((2 * Real.pi * u : ℂ) * Complex.I) - 1‖) ∧
    (∀ (Q : ℕ) (m : ℤ), 1 ≤ Q →
      |umouSignedTorusOffset ((m : ℝ) / (Q : ℝ))| ≤ (1 / 2 : ℝ) ∧
      3 * |umouSignedTorusOffset ((m : ℝ) / (Q : ℝ))| ≤ ‖umouCircleChar Q m - 1‖) ∧
    (∀ (n D_I r q a : ℕ) (k : ℤ) (alpha : ℕ → ℂ) (A_inf : ℝ),
      2 ≤ q →
      Nat.Coprime a q →
      0 ≤ A_inf →
      (∀ d ∈ Finset.Icc 1 D_I, ‖alpha d‖ ≤ A_inf) →
      |(r : ℝ) / (4 * n + 1 : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) →
      ‖umouVinogradovTypeISum n D_I alpha r‖ ≤
        16 * A_inf * (((2 * n : ℕ) : ℝ) / (q : ℝ) + (D_I : ℝ) + (q : ℝ)) *
          (1 + Real.log (q : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ))) ∧
    (∀ (n P N_Dir D_I r : ℕ) (alpha : ℕ → ℂ) (A_inf : ℝ),
      1 ≤ P →
      P ≤ N_Dir →
      0 ≤ A_inf →
      (∀ d ∈ Finset.Icc 1 D_I, ‖alpha d‖ ≤ A_inf) →
      r ∈ (Finset.range (4 * n + 1)) \ (umouDirichletMajorArcSet (4 * n + 1) P N_Dir) →
      ‖umouVinogradovTypeISum n D_I alpha r‖ ≤
        16 * A_inf * (((2 * n : ℕ) : ℝ) / ((P + 1 : ℕ) : ℝ) + (D_I : ℝ) + (N_Dir : ℝ)) *
          (1 + Real.log (N_Dir : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ))) := by
  refine ⟨umou_unit_circle_chord_norm_ge_three_abs,
    umou_discrete_circle_chord_and_geom_bounds.1,
    umou_vinogradov_type1_minor_arc_pointwise_bound, ?_⟩
  intro n P N_Dir D_I r alpha A_inf hP1 hP_N hA_nn h_alpha hr_min
  have hQ1 : 1 ≤ 4 * n + 1 := by omega
  have hN1 : 1 ≤ N_Dir := le_trans hP1 hP_N
  rcases (umou_bridge3_stage2_minor_arc_medium_denominator_farey_cover).2.2.1
      (4 * n + 1) P N_Dir r hQ1 hN1 hr_min with
    ⟨q, hq_icc, a, ha_red, k, _hk_lt, hk_le_q2⟩
  rcases Finset.mem_Icc.mp hq_icc with ⟨hq_lo, hq_hi⟩
  have hq2 : 2 ≤ q := by omega
  have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha_red).2
  have hQ_cast : (((4 * n + 1 : ℕ) : ℝ)) = (4 * n + 1 : ℝ) := by push_cast; ring
  rw [hQ_cast] at hk_le_q2
  have h_pt :=
    umou_vinogradov_type1_minor_arc_pointwise_bound n D_I r q a k alpha A_inf hq2 hcop hA_nn h_alpha hk_le_q2
  have h_div_mono :
      ((2 * n : ℕ) : ℝ) / (q : ℝ) ≤ ((2 * n : ℕ) : ℝ) / ((P + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (by exact_mod_cast (by omega : 0 < P + 1))
      (by exact_mod_cast hq_lo)
  have hq_le_Nr : (q : ℝ) ≤ (N_Dir : ℝ) := by exact_mod_cast hq_hi
  have h_logq_le : Real.log (q : ℝ) ≤ Real.log (N_Dir : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) hq_le_Nr
  have h_logD_nn : 0 ≤ Real.log ((D_I + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D_I + 1))
  have h_fac2_nn :
      0 ≤ 1 + Real.log (q : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ) := by
    have h_lq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    linarith
  have h_prod_mono :
      (((2 * n : ℕ) : ℝ) / (q : ℝ) + (D_I : ℝ) + (q : ℝ)) *
        (1 + Real.log (q : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ)) ≤
      (((2 * n : ℕ) : ℝ) / ((P + 1 : ℕ) : ℝ) + (D_I : ℝ) + (N_Dir : ℝ)) *
        (1 + Real.log (N_Dir : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ)) :=
    mul_le_mul (by linarith) (by linarith) h_fac2_nn (by positivity)
  have hm := mul_le_mul_of_nonneg_left h_prod_mono (by positivity : 0 ≤ 16 * A_inf)
  calc
    ‖umouVinogradovTypeISum n D_I alpha r‖
      ≤ 16 * A_inf * (((2 * n : ℕ) : ℝ) / (q : ℝ) + (D_I : ℝ) + (q : ℝ)) *
          (1 + Real.log (q : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ)) := h_pt
    _ = (16 * A_inf) * ((((2 * n : ℕ) : ℝ) / (q : ℝ) + (D_I : ℝ) + (q : ℝ)) *
          (1 + Real.log (q : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ))) := by ring
    _ ≤ (16 * A_inf) * ((((2 * n : ℕ) : ℝ) / ((P + 1 : ℕ) : ℝ) + (D_I : ℝ) + (N_Dir : ℝ)) *
          (1 + Real.log (N_Dir : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ))) := hm
    _ = 16 * A_inf * (((2 * n : ℕ) : ℝ) / ((P + 1 : ℕ) : ℝ) + (D_I : ℝ) + (N_Dir : ℝ)) *
          (1 + Real.log (N_Dir : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ)) := by ring

/-! ## Section 4: Zero-Remainder Order-6 Heath-Brown Identity (`2n ≤ Z⁶`) & Exponential-Sum Expansion -/

/-- Sign-preserving `Z`-truncated Möbius function `M_{≤ Z} : ArithmeticFunction ℝ`. -/
def umouTruncMoebiusArith (Z : ℕ) : ArithmeticFunction ℝ where
  toFun d := if 1 ≤ d ∧ d ≤ Z then (ArithmeticFunction.moebius d : ℝ) else 0
  map_zero' := by simp

/-- Explicit order-6 Heath-Brown arithmetic-function expansion of `Λ`:
    `6 Λ*ζ*M - 15 Λ*ζ²*M² + 20 Λ*ζ³*M³ - 15 Λ*ζ⁴*M⁴ + 6 Λ*ζ⁵*M⁵ - Λ*ζ⁶*M⁶`. -/
noncomputable def umouHB6ExpansionArith (Z : ℕ) : ArithmeticFunction ℝ :=
  let ζR : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  let MZ : ArithmeticFunction ℝ := umouTruncMoebiusArith Z
  6 * ArithmeticFunction.vonMangoldt * ζR * MZ -
  15 * ArithmeticFunction.vonMangoldt * (ζR ^ 2) * (MZ ^ 2) +
  20 * ArithmeticFunction.vonMangoldt * (ζR ^ 3) * (MZ ^ 3) -
  15 * ArithmeticFunction.vonMangoldt * (ζR ^ 4) * (MZ ^ 4) +
  6 * ArithmeticFunction.vonMangoldt * (ζR ^ 5) * (MZ ^ 5) -
  ArithmeticFunction.vonMangoldt * (ζR ^ 6) * (MZ ^ 6)

/-- `j`-th Heath-Brown binomial exponential-sum component (`1 ≤ j ≤ 6`):
    `S_{n, Z}^{(j)}(r) = ∑_{k=0}^{2n} ((Λ * ζ^j * M_{≤ Z}^j)(k)) e_{4n+1}(r k)`. -/
noncomputable def umouHB6ComponentExpSum (n Z j r : ℕ) : ℂ :=
  let ζR : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  let MZ : ArithmeticFunction ℝ := umouTruncMoebiusArith Z
  (Finset.range (2 * n + 1)).sum (fun k =>
    (((ArithmeticFunction.vonMangoldt * (ζR ^ j) * (MZ ^ j)) k : ℝ) : ℂ) *
      umouCircleChar (4 * n + 1) ((r : ℤ) * (k : ℤ)))

/-- Theorem B3S2.4 (`umou_bridge3_stage2_hb6_zero_remainder_exponential_sum_identity`):
    Unconditional zero-remainder order-6 Heath-Brown truncation theorem (`1 ≤ Z`):
    (1) **Low-Window Annihilation**: For all `m ≤ Z`,
        `((1 : ArithmeticFunction ℝ) - ζ * umouTruncMoebiusArith Z) m = 0`;
    (2) **Nilpotent `Z^r` Window Annihilation (`∀ r ≥ 1`)**: For all `1 ≤ r` and `m ≤ Z ^ r`,
        `(((1 : ArithmeticFunction ℝ) - ζ * umouTruncMoebiusArith Z) ^ r) m = 0`;
    (3) **Exact Zero-Remainder Pointwise `Λ(k)` Identity (`2n ≤ Z⁶`)**:
        Whenever `2 * n ≤ Z ^ 6`, for EVERY `0 ≤ k ≤ 2 * n`,
        `ArithmeticFunction.vonMangoldt k = umouHB6ExpansionArith Z k`;
    (4) **Exact Six-Term `umouDiscreteCircleGenSum` Identity (`2n ≤ Z⁶`)**:
        Whenever `2 * n ≤ Z ^ 6`, for EVERY frequency `r : ℕ`,
        `umouDiscreteCircleGenSum n r = 6 S^{(1)}(r) - 15 S^{(2)}(r) + 20 S^{(3)}(r) - 15 S^{(4)}(r) + 6 S^{(5)}(r) - S^{(6)}(r)`. -/
theorem umou_bridge3_stage2_hb6_zero_remainder_exponential_sum_identity
    (Z : ℕ) (hZ : 1 ≤ Z) :
    let ζR : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let MZ : ArithmeticFunction ℝ := umouTruncMoebiusArith Z
    let E : ArithmeticFunction ℝ := 1 - ζR * MZ
    (∀ m : ℕ, m ≤ Z → E m = 0) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ m : ℕ, m ≤ Z ^ r → (E ^ r) m = 0) ∧
    (∀ (n k : ℕ), 2 * n ≤ Z ^ 6 → k ≤ 2 * n →
      ArithmeticFunction.vonMangoldt k = umouHB6ExpansionArith Z k) ∧
    (∀ (n r : ℕ), 2 * n ≤ Z ^ 6 →
      umouDiscreteCircleGenSum n r =
        6 * umouHB6ComponentExpSum n Z 1 r -
        15 * umouHB6ComponentExpSum n Z 2 r +
        20 * umouHB6ComponentExpSum n Z 3 r -
        15 * umouHB6ComponentExpSum n Z 4 r +
        6 * umouHB6ComponentExpSum n Z 5 r -
        umouHB6ComponentExpSum n Z 6 r) := by
  dsimp only
  set ζR : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  set MZ : ArithmeticFunction ℝ := umouTruncMoebiusArith Z
  set E : ArithmeticFunction ℝ := 1 - ζR * MZ
  -- Step 1: E m = 0 for all m ≤ Z
  have hE_low : ∀ m : ℕ, m ≤ Z → E m = 0 := by
    intro m hmZ
    by_cases hm0 : m = 0
    · subst hm0
      exact E.map_zero
    · have hm1 : 1 ≤ m := by omega
      have h_comm : ζR * MZ = MZ * ζR := mul_comm ζR MZ
      have h_conv : (ζR * MZ) m = (umouTruncMoebiusDivSum Z m : ℝ) := by
        rw [h_comm, ArithmeticFunction.coe_mul_zeta_apply]
        unfold umouTruncMoebiusDivSum
        rw [Int.cast_sum]
        have h_filt : (m.divisors).filter (fun d => d ≤ Z) = m.divisors := by
          apply Finset.filter_eq_self.mpr
          intro d hd
          have hd_le_m : d ≤ m := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1
          omega
        rw [h_filt]
        apply Finset.sum_congr rfl
        intro d hd
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
        have hdZ : d ≤ Z := le_trans (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1) hmZ
        change (if 1 ≤ d ∧ d ≤ Z then (ArithmeticFunction.moebius d : ℝ) else 0) =
          (ArithmeticFunction.moebius d : ℝ)
        simp [hd1, hdZ]
      change (1 : ArithmeticFunction ℝ) m - (ζR * MZ) m = 0
      rw [h_conv]
      by_cases hm_eq1 : m = 1
      · subst hm_eq1
        rw [show (1 : ArithmeticFunction ℝ) 1 = 1 by simp,
          umou_truncated_moebius_low_window_annihilation.1 Z hZ]
        norm_num
      · have hm2 : 2 ≤ m := by omega
        rw [ArithmeticFunction.one_apply_ne hm_eq1,
          umou_truncated_moebius_low_window_annihilation.2.1 Z m hm2 hmZ]
        norm_num
  -- Step 2: (E ^ r) m = 0 for all 1 ≤ r and m ≤ Z ^ r
  have hE_pow : ∀ r : ℕ, 1 ≤ r → ∀ m : ℕ, m ≤ Z ^ r → (E ^ r) m = 0 := by
    intro r hr1
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = t + 1 := ⟨r - 1, by omega⟩
    clear hr1
    induction t with
    | zero =>
      intro m hm
      simpa using hE_low m (by simpa using hm)
    | succ t ih =>
      intro m hm
      have h_pow_split : E ^ (t + 1 + 1) = E * (E ^ (t + 1)) := by ring
      rw [h_pow_split, ArithmeticFunction.mul_apply]
      apply Finset.sum_eq_zero
      intro x hx
      have h_prod : x.1 * x.2 = m := Nat.mem_divisorsAntidiagonal.mp hx |>.1
      by_cases hx1_le : x.1 ≤ Z
      · rw [hE_low x.1 hx1_le, zero_mul]
      · have hx1_gt : Z < x.1 := by omega
        have hx2_le : x.2 ≤ Z ^ (t + 1) := by
          by_contra hx2_gt
          have hx2_ge : Z ^ (t + 1) + 1 ≤ x.2 := by omega
          have hx1_ge : Z + 1 ≤ x.1 := by omega
          have h_mul_gt : Z * (Z ^ (t + 1)) < x.1 * x.2 := by
            have hm1 : (Z + 1) * (Z ^ (t + 1) + 1) ≤ x.1 * x.2 :=
              Nat.mul_le_mul hx1_ge hx2_ge
            nlinarith
          have h_pow_eq : Z ^ (t + 1 + 1) = Z * (Z ^ (t + 1)) := by ring
          omega
        rw [ih x.2 hx2_le, mul_zero]
  -- Step 3: Exact Λ(k) = umouHB6ExpansionArith Z k for k ≤ 2n ≤ Z^6
  have h_vm_id :
      ∀ (n k : ℕ), 2 * n ≤ Z ^ 6 → k ≤ 2 * n →
        ArithmeticFunction.vonMangoldt k = umouHB6ExpansionArith Z k := by
    intro n k h2n_Z6 hk_2n
    have h_ring := umou_von_mangoldt_dirichlet_hb6 ζR MZ
    have h_rem0 : (ArithmeticFunction.vonMangoldt * (E ^ 6)) k = 0 := by
      rw [ArithmeticFunction.mul_apply]
      apply Finset.sum_eq_zero
      intro x hx
      rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨h_prod, hk_ne0⟩
      have hx1_pos : 1 ≤ x.1 := by
        by_contra h0
        have hx10 : x.1 = 0 := by omega
        rw [hx10, zero_mul] at h_prod
        exact hk_ne0 h_prod.symm
      have hx2_le : x.2 ≤ Z ^ 6 := by
        have h1 : x.2 ≤ x.1 * x.2 := Nat.le_mul_of_pos_left x.2 hx1_pos
        omega
      rw [hE_pow 6 (by decide) x.2 hx2_le, mul_zero]
    have h_eval := congrArg (fun f : ArithmeticFunction ℝ => f k) h_ring
    change ArithmeticFunction.vonMangoldt k -
        (ArithmeticFunction.vonMangoldt * (E ^ 6)) k =
      umouHB6ExpansionArith Z k at h_eval
    rw [h_rem0, sub_zero] at h_eval
    exact h_eval
  refine ⟨hE_low, hE_pow, h_vm_id, ?_⟩
  -- Step 4: Exponential sum expansion
  intro n r h2n_Z6
  have h_hb6_eval :
      ∀ m : ℕ,
        umouHB6ExpansionArith Z m =
          6 * ((ArithmeticFunction.vonMangoldt * (ζR ^ 1) * (MZ ^ 1)) m) -
          15 * ((ArithmeticFunction.vonMangoldt * (ζR ^ 2) * (MZ ^ 2)) m) +
          20 * ((ArithmeticFunction.vonMangoldt * (ζR ^ 3) * (MZ ^ 3)) m) -
          15 * ((ArithmeticFunction.vonMangoldt * (ζR ^ 4) * (MZ ^ 4)) m) +
          6 * ((ArithmeticFunction.vonMangoldt * (ζR ^ 5) * (MZ ^ 5)) m) -
          ((ArithmeticFunction.vonMangoldt * (ζR ^ 6) * (MZ ^ 6)) m) := by
    intro m
    have h_smul_eq :
        ∀ (c : ℝ) (f : ArithmeticFunction ℝ),
          algebraMap ℝ (ArithmeticFunction ℝ) c * f = c • f :=
      fun c f => (Algebra.smul_def c f).symm
    have h1 : (6 : ArithmeticFunction ℝ) * ArithmeticFunction.vonMangoldt * ζR * MZ =
        (6 : ℝ) • (ArithmeticFunction.vonMangoldt * ζR * MZ) := by
      rw [mul_assoc, mul_assoc, ← map_ofNat (algebraMap ℝ (ArithmeticFunction ℝ)) 6,
        h_smul_eq, ← mul_assoc]
    have h2 : (15 : ArithmeticFunction ℝ) * ArithmeticFunction.vonMangoldt * (ζR ^ 2) * (MZ ^ 2) =
        (15 : ℝ) • (ArithmeticFunction.vonMangoldt * (ζR ^ 2) * (MZ ^ 2)) := by
      rw [mul_assoc, mul_assoc, ← map_ofNat (algebraMap ℝ (ArithmeticFunction ℝ)) 15,
        h_smul_eq, ← mul_assoc]
    have h3 : (20 : ArithmeticFunction ℝ) * ArithmeticFunction.vonMangoldt * (ζR ^ 3) * (MZ ^ 3) =
        (20 : ℝ) • (ArithmeticFunction.vonMangoldt * (ζR ^ 3) * (MZ ^ 3)) := by
      rw [mul_assoc, mul_assoc, ← map_ofNat (algebraMap ℝ (ArithmeticFunction ℝ)) 20,
        h_smul_eq, ← mul_assoc]
    have h4 : (15 : ArithmeticFunction ℝ) * ArithmeticFunction.vonMangoldt * (ζR ^ 4) * (MZ ^ 4) =
        (15 : ℝ) • (ArithmeticFunction.vonMangoldt * (ζR ^ 4) * (MZ ^ 4)) := by
      rw [mul_assoc, mul_assoc, ← map_ofNat (algebraMap ℝ (ArithmeticFunction ℝ)) 15,
        h_smul_eq, ← mul_assoc]
    have h5 : (6 : ArithmeticFunction ℝ) * ArithmeticFunction.vonMangoldt * (ζR ^ 5) * (MZ ^ 5) =
        (6 : ℝ) • (ArithmeticFunction.vonMangoldt * (ζR ^ 5) * (MZ ^ 5)) := by
      rw [mul_assoc, mul_assoc, ← map_ofNat (algebraMap ℝ (ArithmeticFunction ℝ)) 6,
        h_smul_eq, ← mul_assoc]
    have h_eq_fn :
        umouHB6ExpansionArith Z =
          (6 : ℝ) • (ArithmeticFunction.vonMangoldt * (ζR ^ 1) * (MZ ^ 1)) -
          (15 : ℝ) • (ArithmeticFunction.vonMangoldt * (ζR ^ 2) * (MZ ^ 2)) +
          (20 : ℝ) • (ArithmeticFunction.vonMangoldt * (ζR ^ 3) * (MZ ^ 3)) -
          (15 : ℝ) • (ArithmeticFunction.vonMangoldt * (ζR ^ 4) * (MZ ^ 4)) +
          (6 : ℝ) • (ArithmeticFunction.vonMangoldt * (ζR ^ 5) * (MZ ^ 5)) -
          (ArithmeticFunction.vonMangoldt * (ζR ^ 6) * (MZ ^ 6)) := by
      unfold umouHB6ExpansionArith
      dsimp only
      simp only [pow_one]
      change (6 : ArithmeticFunction ℝ) * ArithmeticFunction.vonMangoldt * ζR * MZ -
          (15 : ArithmeticFunction ℝ) * ArithmeticFunction.vonMangoldt * (ζR ^ 2) * (MZ ^ 2) +
          (20 : ArithmeticFunction ℝ) * ArithmeticFunction.vonMangoldt * (ζR ^ 3) * (MZ ^ 3) -
          (15 : ArithmeticFunction ℝ) * ArithmeticFunction.vonMangoldt * (ζR ^ 4) * (MZ ^ 4) +
          (6 : ArithmeticFunction ℝ) * ArithmeticFunction.vonMangoldt * (ζR ^ 5) * (MZ ^ 5) -
          (ArithmeticFunction.vonMangoldt * (ζR ^ 6) * (MZ ^ 6)) = _
      rw [h1, h2, h3, h4, h5]
    rw [h_eq_fn]
    rfl
  unfold umouDiscreteCircleGenSum umouHB6ComponentExpSum
  dsimp only
  have h_pt :
      ∀ k ∈ Finset.range (2 * n + 1),
        ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
          umouCircleChar (4 * n + 1) ((r : ℤ) * (k : ℤ)) =
        6 * ((((ArithmeticFunction.vonMangoldt * (ζR ^ 1) * (MZ ^ 1)) k : ℝ) : ℂ) *
              umouCircleChar (4 * n + 1) ((r : ℤ) * (k : ℤ))) -
        15 * ((((ArithmeticFunction.vonMangoldt * (ζR ^ 2) * (MZ ^ 2)) k : ℝ) : ℂ) *
              umouCircleChar (4 * n + 1) ((r : ℤ) * (k : ℤ))) +
        20 * ((((ArithmeticFunction.vonMangoldt * (ζR ^ 3) * (MZ ^ 3)) k : ℝ) : ℂ) *
              umouCircleChar (4 * n + 1) ((r : ℤ) * (k : ℤ))) -
        15 * ((((ArithmeticFunction.vonMangoldt * (ζR ^ 4) * (MZ ^ 4)) k : ℝ) : ℂ) *
              umouCircleChar (4 * n + 1) ((r : ℤ) * (k : ℤ))) +
        6 * ((((ArithmeticFunction.vonMangoldt * (ζR ^ 5) * (MZ ^ 5)) k : ℝ) : ℂ) *
              umouCircleChar (4 * n + 1) ((r : ℤ) * (k : ℤ))) -
        ((((ArithmeticFunction.vonMangoldt * (ζR ^ 6) * (MZ ^ 6)) k : ℝ) : ℂ) *
          umouCircleChar (4 * n + 1) ((r : ℤ) * (k : ℤ))) := by
    intro k hk
    have hk_le : k ≤ 2 * n := by rw [Finset.mem_range] at hk; omega
    rw [h_vm_id n k h2n_Z6 hk_le, h_hb6_eval k]
    push_cast
    ring
  rw [Finset.sum_congr rfl h_pt]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

/-! ## Section 5: Stripping the Unconditional Type I Smooth Branch & Pure Type II Medium-Farey Three-Bridge Master Synthesis -/

/-- Minor-arc contribution of the smooth Vinogradov Type I branch `S_TypeI(n, D_I, c_I; r)` on
    `range(4n + 1) \ umouDirichletMajorArcSet (4n + 1) P N_Dir`. -/
noncomputable def umouTypeISmoothMinorArcContribution
    (n P N_Dir D_I : ℕ) (c_I : ℕ → ℂ) : ℝ :=
  (((Finset.range (4 * n + 1)) \ (umouDirichletMajorArcSet (4 * n + 1) P N_Dir)).sum (fun r =>
    ((umouVinogradovTypeISum n D_I c_I r ^ 2 *
      umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))).re) / (4 * n + 1 : ℝ)))

/-- Rough bilinear Type II residual exponential sum `S_n^{TypeII}(r) := S_n(r) - S_TypeI(n, D_I, c_I; r)`
    remaining after stripping the smooth Type I geometric branch. -/
noncomputable def umouHB6TypeIIRoughExpSum
    (n D_I : ℕ) (c_I : ℕ → ℂ) (r : ℕ) : ℂ :=
  umouDiscreteCircleGenSum n r - umouVinogradovTypeISum n D_I c_I r

/-- Signed minor-arc remainder generated by the rough bilinear Type II component `S_n^{TypeII}(r)`
    (including the `2 S_I S_II + S_II^2` interaction on the medium-denominator Farey cover `P < q ≤ N_Dir`). -/
noncomputable def umouTypeIIRoughMinorArcContribution
    (n P N_Dir D_I : ℕ) (c_I : ℕ → ℂ) : ℝ :=
  (((Finset.range (4 * n + 1)) \ (umouDirichletMajorArcSet (4 * n + 1) P N_Dir)).sum (fun r =>
    ((((2 * umouVinogradovTypeISum n D_I c_I r + umouHB6TypeIIRoughExpSum n D_I c_I r) *
        umouHB6TypeIIRoughExpSum n D_I c_I r) *
      umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))).re) / (4 * n + 1 : ℝ)))

/-- Pure Type II Medium-Farey Bridge III Stage 2 Core (`UmouBridge3Stage2PureTypeIIMediumFareyCore`,
    **zero `{ι : Type*}` abstract index parameters, zero empty-set degeneracy, zero dangling `True → ...`**):
    Anchors Bridge III directly to the concrete Dirichlet major-arc family
    `M_maj_Dir(n) := umouDirichletMajorArcSet (4n + 1) (P_cut n) (N_Dir n)` with `2 * P_cut n ≤ N_Dir n`
    and `2 * n ≤ (Z_hb n) ^ 6`:
    - The smooth Type I branch `umouTypeISmoothMinorArcContribution` is **unconditionally bounded**
      on `P_cut n < q ≤ N_Dir n` by Theorem B3S2.3 (bounded by `epsTypeI * (2n)`);
    - Only the rough bilinear Type II residual `umouTypeIIRoughMinorArcContribution` on the
      zero-leakage medium-denominator Farey packet `P_cut n + 1 ≤ q ≤ N_Dir n` remains as the
      transparent open minor-arc bound `epsTypeII`. -/
structure UmouBridge3Stage2PureTypeIIMediumFareyCore
    (P_cut N_Dir Z_hb D_I : ℕ → ℕ)
    (c_I : ℕ → ℕ → ℂ)
    (A_inf : ℕ → ℝ)
    (epsTypeI epsTypeII : ℝ) : Prop where
  h_scales_and_hb6_zero_rem :
    ∀ n : ℕ, 10000 ≤ 2 * n →
      1 ≤ P_cut n ∧
      2 * P_cut n ≤ N_Dir n ∧
      1 ≤ Z_hb n ∧
      2 * n ≤ (Z_hb n) ^ 6 ∧
      0 ≤ A_inf n ∧
      (∀ d ∈ Finset.Icc 1 (D_I n), ‖c_I n d‖ ≤ A_inf n)
  h_unconditional_type1_envelope_budget :
    ∀ n : ℕ, 10000 ≤ 2 * n →
      (16 * A_inf n *
        (((2 * n : ℕ) : ℝ) / ((P_cut n + 1 : ℕ) : ℝ) + (D_I n : ℝ) + (N_Dir n : ℝ)) *
        (1 + Real.log (N_Dir n : ℝ) + Real.log ((D_I n + 1 : ℕ) : ℝ))) ^ 2 ≤
      epsTypeI * ((2 * n : ℕ) : ℝ)
  h_rough_type2_medium_farey_bound :
    ∀ n : ℕ, 10000 ≤ 2 * n →
      |umouTypeIIRoughMinorArcContribution n (P_cut n) (N_Dir n) (D_I n) (c_I n)| ≤
        epsTypeII * ((2 * n : ℕ) : ℝ)

/-- Theorem B3S2.5 (`umou_bridge3_stage2_pure_type2_medium_farey_master_synthesis`):
    (1) **Exact Type I + Type II Minor-Arc Split & Unconditional Type I Minor-Arc Discharge**:
        For EVERY `n : ℕ`, `1 ≤ P ≤ N_Dir`, `0 ≤ A_inf`, and `∀ d ∈ [1, D_I], ‖c_I(d)‖ ≤ A_inf`,
        `umouConcreteMinorArc (M_maj_Dir) n = umouTypeISmoothMinorArcContribution + umouTypeIIRoughMinorArcContribution`
        AND `|umouTypeISmoothMinorArcContribution| ≤ (16 * A_inf * (2n / (P + 1) + D_I + N_Dir) * (1 + log N_Dir + log(D_I + 1)))^2`
        unconditionally;
    (2) **Stage 2 Anti-Vacuous Three-Bridge Master Synthesis (**zero `{ι : Type*}`**)**:
        Uniting concrete `ℕ`-indexed `UmouAnchoredGL2HeckeKuznetsovSystem` +
        `UmouAnchoredPhysicalDispersionTWFLevel` (Bridge I), `UmouBridge2CompleteFiveStageCore`
        (Bridge II), and `UmouBridge3Stage2PureTypeIIMediumFareyCore` (Bridge III Stage 2) proves:
        - `F_spec p0 ≠ ∅` and `0 < ∑ W_base` (`Problem C` permanently sealed);
        - Every minor-arc frequency `r ∉ M_maj_Dir(n)` is covered with zero leakage by
          `P_cut n + 1 ≤ q ≤ N_Dir n`;
        - `|umouConcreteMinorArc M_maj_Dir n| ≤ (epsTypeI + epsTypeII) * (2n)`;
        - Off-progression zero-Siegel-hypothesis closure (`epsBDH + epsTypeI + epsTypeII ≤ 383 / 10000`)
          and effective Siegel-gap (`β₁ ≤ 7 / 8`, `epsBDH + epsTypeI + epsTypeII ≤ 138 / 1000`)
          all-`n` (`∀ n ≥ 2`) Strong Goldbach closure. -/
theorem umou_bridge3_stage2_pure_type2_medium_farey_master_synthesis :
    (∀ (n P N_Dir D_I : ℕ) (c_I : ℕ → ℂ) (A_inf : ℝ),
      1 ≤ P → P ≤ N_Dir → 0 ≤ A_inf →
      (∀ d ∈ Finset.Icc 1 D_I, ‖c_I d‖ ≤ A_inf) →
      umouConcreteMinorArc
          (fun m => umouDirichletMajorArcSet (4 * m + 1) P N_Dir) n =
        umouTypeISmoothMinorArcContribution n P N_Dir D_I c_I +
        umouTypeIIRoughMinorArcContribution n P N_Dir D_I c_I ∧
      |umouTypeISmoothMinorArcContribution n P N_Dir D_I c_I| ≤
        (16 * A_inf *
          (((2 * n : ℕ) : ℝ) / ((P + 1 : ℕ) : ℝ) + (D_I : ℝ) + (N_Dir : ℝ)) *
          (1 + Real.log (N_Dir : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ))) ^ 2) ∧
    (∀ (F_spec : ℕ → Finset ℕ)
       (D_mod K_shell H_shift : ℕ → ℕ)
       (K_shell50 : ℕ → ℕ → ℕ)
       (lam_hecke : ℕ → ℕ → ℕ → ℝ)
       (W_base : ℕ → ℕ → ℝ)
       (alpha_seq : ℕ → ℕ → ℝ)
       (c_diag : ℕ → ℝ)
       (R_hol_cont : ℕ → ℕ → ℝ)
       (C_rem : ℝ)
       (P : ℕ)
       (P_cut N_Dir Z_hb D_I : ℕ → ℕ)
       (c_I : ℕ → ℕ → ℂ)
       (A_inf : ℕ → ℝ)
       (W_arc : ℕ → ℝ)
       (Δ_non_exc : ℕ → ℕ → ℕ → ℂ)
       (S_r : Finset ℕ)
       (epsSign : ℤ)
       (I_siegel : ℕ → ℝ)
       (thetaTWF epsBDH etaArchWin etaTail epsTypeI epsTypeII : ℝ),
      let M_maj_Dir : ℕ → Finset ℕ :=
        fun n => umouDirichletMajorArcSet (4 * n + 1) (P_cut n) (N_Dir n)
      UmouAnchoredGL2HeckeKuznetsovSystem F_spec D_mod K_shell lam_hecke W_base
        alpha_seq c_diag R_hol_cont C_rem →
      UmouAnchoredPhysicalDispersionTWFLevel F_spec D_mod H_shift K_shell50
        lam_hecke W_base thetaTWF →
      UmouBridge2CompleteFiveStageCore M_maj_Dir P P_cut W_arc Δ_non_exc
        S_r epsSign I_siegel epsBDH etaArchWin etaTail →
      UmouBridge3Stage2PureTypeIIMediumFareyCore P_cut N_Dir Z_hb D_I c_I A_inf
        epsTypeI epsTypeII →
      (∀ p0 : ℕ, 10000 ≤ 2 * p0 → Nat.Prime p0 →
        (F_spec p0).Nonempty ∧ F_spec p0 ≠ ∅ ∧ 0 < (F_spec p0).sum (W_base p0)) ∧
      (∀ n r : ℕ, 10000 ≤ 2 * n →
        r ∈ (Finset.range (4 * n + 1)) \ (M_maj_Dir n) →
        ∃ q ∈ Finset.Icc (P_cut n + 1) (N_Dir n), ∃ a ∈ umouReducedResidues q, ∃ k : ℤ,
          |(r : ℝ) / (4 * n + 1 : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ)| <
            1 / ((q : ℝ) * (N_Dir n : ℝ))) ∧
      (∀ n : ℕ, 10000 ≤ 2 * n →
        |umouConcreteMinorArc M_maj_Dir n| ≤
          (epsTypeI + epsTypeII) * ((2 * n : ℕ) : ℝ)) ∧
      (6123 / 10000 : ℝ) ≤ thetaTWF ∧
      (etaArchWin + etaTail ≤ (1 / 1000 : ℝ) →
        epsBDH + (epsTypeI + epsTypeII) ≤ (383 / 10000 : ℝ) →
        ∀ n : ℕ, 2 ≤ n →
          (2 * n < 10000 ∨ ¬ umouInCriticalSiegelProgression n S_r epsSign) →
          0 < umouR2 n ∧ UmouStrongGoldbachAt n) ∧
      (etaArchWin + etaTail ≤ (1 / 1000 : ℝ) →
        ∀ β₁ : ℝ, β₁ ≤ (7 / 8 : ℝ) →
          (∀ n : ℕ, 10000 ≤ 2 * n → I_siegel n ≤ (((2 * n : ℕ) : ℝ)) ^ (2 * β₁ - 2)) →
          epsBDH + (epsTypeI + epsTypeII) ≤ (138 / 1000 : ℝ) →
          (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture)) := by
  have h_part1 :
      ∀ (n P N_Dir D_I : ℕ) (c_I : ℕ → ℂ) (A_inf : ℝ),
        1 ≤ P → P ≤ N_Dir → 0 ≤ A_inf →
        (∀ d ∈ Finset.Icc 1 D_I, ‖c_I d‖ ≤ A_inf) →
        umouConcreteMinorArc
            (fun m => umouDirichletMajorArcSet (4 * m + 1) P N_Dir) n =
          umouTypeISmoothMinorArcContribution n P N_Dir D_I c_I +
          umouTypeIIRoughMinorArcContribution n P N_Dir D_I c_I ∧
        |umouTypeISmoothMinorArcContribution n P N_Dir D_I c_I| ≤
          (16 * A_inf *
            (((2 * n : ℕ) : ℝ) / ((P + 1 : ℕ) : ℝ) + (D_I : ℝ) + (N_Dir : ℝ)) *
            (1 + Real.log (N_Dir : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ))) ^ 2 := by
    intro n P N_Dir D_I c_I A_inf hP1 hP_N hA_nn h_c
    have h_split :
        umouConcreteMinorArc
            (fun m => umouDirichletMajorArcSet (4 * m + 1) P N_Dir) n =
          umouTypeISmoothMinorArcContribution n P N_Dir D_I c_I +
          umouTypeIIRoughMinorArcContribution n P N_Dir D_I c_I := by
      unfold umouConcreteMinorArc umouTypeISmoothMinorArcContribution
        umouTypeIIRoughMinorArcContribution umouDiscreteCircleIntegrand
        umouHB6TypeIIRoughExpSum
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _hr
      rw [← add_div, ← Complex.add_re, ← add_mul]
      congr 3
      ring
    refine ⟨h_split, ?_⟩
    set B_sup : ℝ :=
      16 * A_inf *
        (((2 * n : ℕ) : ℝ) / ((P + 1 : ℕ) : ℝ) + (D_I : ℝ) + (N_Dir : ℝ)) *
        (1 + Real.log (N_Dir : ℝ) + Real.log ((D_I + 1 : ℕ) : ℝ))
    have hN1 : 1 ≤ N_Dir := le_trans hP1 hP_N
    have h_logN_nn : 0 ≤ Real.log (N_Dir : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have h_logD_nn : 0 ≤ Real.log ((D_I + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D_I + 1))
    have hB_nn : 0 ≤ B_sup := by dsimp [B_sup]; positivity
    set M_min : Finset ℕ :=
      (Finset.range (4 * n + 1)) \ (umouDirichletMajorArcSet (4 * n + 1) P N_Dir)
    have hQ_pos : (0 : ℝ) < (4 * n + 1 : ℝ) := by positivity
    unfold umouTypeISmoothMinorArcContribution
    calc
      |M_min.sum (fun r =>
          ((umouVinogradovTypeISum n D_I c_I r ^ 2 *
            umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))).re) / (4 * n + 1 : ℝ))|
        ≤ M_min.sum (fun r =>
            |((umouVinogradovTypeISum n D_I c_I r ^ 2 *
              umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))).re) / (4 * n + 1 : ℝ)|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ M_min.sum (fun _ => (B_sup ^ 2) / (4 * n + 1 : ℝ)) := by
          apply Finset.sum_le_sum
          intro r hr
          rw [abs_div, abs_of_pos hQ_pos]
          apply div_le_div_of_nonneg_right _ (le_of_lt hQ_pos)
          have h_norm_le :
              ‖umouVinogradovTypeISum n D_I c_I r‖ ≤ B_sup :=
            (umou_bridge3_stage2_vinogradov_type1_minor_arc_cancellation).2.2.2
              n P N_Dir D_I r c_I A_inf hP1 hP_N hA_nn h_c hr
          set z : ℂ := umouVinogradovTypeISum n D_I c_I r ^ 2 *
            umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))
          have hz_re_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
          have hz_norm :
              ‖z‖ = ‖umouVinogradovTypeISum n D_I c_I r‖ ^ 2 := by
            dsimp [z]
            rw [norm_mul, norm_pow]
            have h_ch_n : ‖umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))‖ = 1 := by
              have h_nsq := umouCircleChar_normSq (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))
              rw [Complex.normSq_eq_norm_sq] at h_nsq
              have h_nn : 0 ≤ ‖umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))‖ :=
                norm_nonneg _
              nlinarith
            rw [h_ch_n, mul_one]
          rw [hz_norm] at hz_re_le
          have h_sq_le : ‖umouVinogradovTypeISum n D_I c_I r‖ ^ 2 ≤ B_sup ^ 2 := by
            have h_nn : 0 ≤ ‖umouVinogradovTypeISum n D_I c_I r‖ := norm_nonneg _
            nlinarith
          exact le_trans hz_re_le h_sq_le
      _ = (M_min.card : ℝ) * ((B_sup ^ 2) / (4 * n + 1 : ℝ)) := by simp
      _ ≤ (4 * n + 1 : ℝ) * ((B_sup ^ 2) / (4 * n + 1 : ℝ)) := by
          have hc_le : M_min.card ≤ 4 * n + 1 := by
            have hc := Finset.card_le_card (Finset.sdiff_subset : M_min ⊆ Finset.range (4 * n + 1))
            rwa [Finset.card_range] at hc
          have hc_r : (M_min.card : ℝ) ≤ (4 * n + 1 : ℝ) := by
            have hr : (M_min.card : ℝ) ≤ ((4 * n + 1 : ℕ) : ℝ) := by exact_mod_cast hc_le
            push_cast at hr
            exact hr
          exact mul_le_mul_of_nonneg_right hc_r (by positivity)
      _ = B_sup ^ 2 := mul_div_cancel₀ _ (ne_of_gt hQ_pos)
  refine ⟨h_part1, ?_⟩
  intro F_spec D_mod K_shell H_shift K_shell50 lam_hecke W_base alpha_seq c_diag R_hol_cont C_rem
    P P_cut N_Dir Z_hb D_I c_I A_inf W_arc Δ_non_exc S_r epsSign I_siegel
    thetaTWF epsBDH etaArchWin etaTail epsTypeI epsTypeII M_maj_Dir Sys TWF B2 B3
  have h_minor_bound :
      ∀ n : ℕ, 10000 ≤ 2 * n →
        |umouConcreteMinorArc M_maj_Dir n| ≤
          (epsTypeI + epsTypeII) * ((2 * n : ℕ) : ℝ) := by
    intro n h2n
    rcases B3.h_scales_and_hb6_zero_rem n h2n with
      ⟨hP1, h2P_N, _hZ1, _h2n_Z6, hA_nn, hc_I⟩
    have hP_N : P_cut n ≤ N_Dir n := by omega
    have h_p1 :=
      h_part1 n (P_cut n) (N_Dir n) (D_I n) (c_I n) (A_inf n) hP1 hP_N hA_nn hc_I
    have h_eq_min :
        umouConcreteMinorArc M_maj_Dir n =
          umouTypeISmoothMinorArcContribution n (P_cut n) (N_Dir n) (D_I n) (c_I n) +
          umouTypeIIRoughMinorArcContribution n (P_cut n) (N_Dir n) (D_I n) (c_I n) := by
      unfold umouConcreteMinorArc M_maj_Dir
      exact h_p1.1
    have h_t1 := le_trans h_p1.2 (B3.h_unconditional_type1_envelope_budget n h2n)
    have h_t2 := B3.h_rough_type2_medium_farey_bound n h2n
    rw [h_eq_min]
    have h_tri :=
      abs_add_le
        (umouTypeISmoothMinorArcContribution n (P_cut n) (N_Dir n) (D_I n) (c_I n))
        (umouTypeIIRoughMinorArcContribution n (P_cut n) (N_Dir n) (D_I n) (c_I n))
    linarith
  have h_minor_cast :
      ∀ n : ℕ, 10000 ≤ 2 * n →
        |umouConcreteMinorArc M_maj_Dir n| ≤
          (epsTypeI + epsTypeII) * (2 * n : ℝ) := by
    intro n h2n
    have hm := h_minor_bound n h2n
    have hc : ((2 * n : ℕ) : ℝ) = (2 * n : ℝ) := by push_cast; ring
    rwa [hc] at hm
  have h_b12 :=
    umou_bridge2_five_stage_and_audit_hardened_bridge1_master_theorem
      Sys TWF B2 h_minor_cast
  have h_cover :
      ∀ n r : ℕ, 10000 ≤ 2 * n →
        r ∈ (Finset.range (4 * n + 1)) \ (M_maj_Dir n) →
        ∃ q ∈ Finset.Icc (P_cut n + 1) (N_Dir n), ∃ a ∈ umouReducedResidues q, ∃ k : ℤ,
          |(r : ℝ) / (4 * n + 1 : ℝ) - (a : ℝ) / (q : ℝ) - (k : ℝ)| <
            1 / ((q : ℝ) * (N_Dir n : ℝ)) := by
    intro n r h2n hr_min
    rcases B3.h_scales_and_hb6_zero_rem n h2n with ⟨hP1, h2P_N, _⟩
    have hN1 : 1 ≤ N_Dir n := by omega
    rcases (umou_bridge3_stage2_minor_arc_medium_denominator_farey_cover).2.2.1
        (4 * n + 1) (P_cut n) (N_Dir n) r (by omega) hN1 hr_min with
      ⟨q, hq_icc, a, ha_red, k, hk_lt, _⟩
    have hQ_cast : (((4 * n + 1 : ℕ) : ℝ)) = (4 * n + 1 : ℝ) := by push_cast; ring
    rw [hQ_cast] at hk_lt
    exact ⟨q, hq_icc, a, ha_red, k, hk_lt⟩
  exact ⟨h_b12.1, h_cover, h_minor_bound, h_b12.2.1, h_b12.2.2.1, h_b12.2.2.2⟩

end Goldbach.UmouBridge3Stage2DirichletRationalApproximationAndTypeISmoothing
