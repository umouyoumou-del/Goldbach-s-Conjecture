module

public import Umou_Barrier1StageAGelbartJacquetKimLiftAndInverseKuznetsovReduction

@[expose] public section

namespace Goldbach.UmouBarrier1StageBPrimeWindowLargeSieveAndAlmostAllSemiprimeStripping

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouConditionalGoldbachSynthesis
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouExecutableFiniteCertificate
open Goldbach.UmouPhase2CompleteClosureSynthesis
open Goldbach.UmouStage3DiscreteCircleAndPrimePowerDischarge
open Goldbach.UmouStage3LockASpectralAndIrreducibleCore
open Goldbach.UmouStage3MajorArcRamanujanSingularSeries
open Goldbach.UmouStage3ChebyshevBinomialZeroTailClosure
open Goldbach.UmouBridge1Stage1SatakeLargeShiftStripping
open Goldbach.UmouBridge1Stage2VanDerCorputDispersionSmoothing
open Goldbach.UmouBridge1Stage3MotohashiKuznetsovMicroshellReciprocity
open Goldbach.UmouBridge1Stage4PascadiVariableModulusBuchstabSieve
open Goldbach.UmouBridge1Stage5ReducedResidueKloostermanMasterSynthesis
open Goldbach.UmouBridge1SemanticBindingAndAuditRemediation
open Goldbach.UmouStage4SmoothRamanujanSiegelEquivalence
open Goldbach.UmouBridge2Stage1PageDeuringHeilbronnSiegelChannel
open Goldbach.UmouBridge2Stage5FareyLargeSieveGallagherAndBridge2MasterTheorem
open Goldbach.UmouBridge3Stage1UnsignedParsevalBarrierAndSignedDualKernel
open Goldbach.UmouBridge3Stage2DirichletRationalApproximationAndTypeISmoothing
open Goldbach.UmouBridge3Stage3MinorArcConcentrationFunctionalAndExceptionalSetUnification
open Goldbach.UmouBridge3Stage4SignPreservingSelbergDamperAndLogBarrierElimination
open Goldbach.UmouBridge3Stage5AntiVacuityMetaAuditAndThreeBridgeGrandFinale
open Goldbach.UmouBarrier1StageAGelbartJacquetKimLiftAndInverseKuznetsovReduction

/-!
# Module 50 (50-Module Milestone): Barrier 1 Stage I-B — Weyl Differencing Quadratic Gauss Cancellation, Prime-Window Gelbart–Jacquet / Kim Rankin–Selberg Second Moment, Dual Spectral Large Sieve Constant Compression, Micro-Allowance Buchstab Budget Stability, and the `7 / 12` Exceptional-Set Companion Theorem Without Pointwise `Sym² / Sym⁴` Assumptions (`Umou_Barrier1StageBPrimeWindowLargeSieveAndAlmostAllSemiprimeStripping.lean`)
-/

/-! ## Section 1: Weyl Differencing Quadratic Gauss Sum Cancellation & Shifted Kloosterman `L²` Saving (`BIB.1`) -/

/-- Concrete quadratic Gauss sum on the finite cyclic ring `ℤ / Qℤ`:
    `G(A, B; Q) := ∑_{0 ≤ u < Q} e_Q(A * u² + B * u)`. -/
noncomputable def umouQuadraticGaussSum (Q : ℕ) (A B : ℤ) : ℂ :=
  (Finset.range Q).sum (fun u =>
    umouCircleChar Q (A * ((u : ℤ) ^ 2) + B * (u : ℤ)))

/-- Unit norm `‖umouCircleChar Q m‖ = 1` for all `Q : ℕ` and `m : ℤ`. -/
theorem umouCircleChar_norm_one (Q : ℕ) (m : ℤ) :
    ‖umouCircleChar Q m‖ = 1 := by
  have h_sq : ‖umouCircleChar Q m‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, umouCircleChar_normSq]
  have h_nn : 0 ≤ ‖umouCircleChar Q m‖ := norm_nonneg _
  nlinarith

/-- General discrete-circle orthogonality for ANY integer `M : ℤ` (`0 < Q`):
    `∑_{0 ≤ r < Q} e_Q(r * M) = if (Q : ℤ) ∣ M then (Q : ℂ) else 0`. -/
theorem umou_circle_char_orthogonality_any_int
    (Q : ℕ) (M : ℤ) (hQ : 0 < Q) :
    (Finset.range Q).sum (fun r => umouCircleChar Q ((r : ℤ) * M)) =
      if (Q : ℤ) ∣ M then (Q : ℂ) else 0 := by
  obtain ⟨rM, hrM⟩ : ∃ rM : ℤ, M % (Q : ℤ) = rM := ⟨M % (Q : ℤ), rfl⟩
  obtain ⟨qM, hqM⟩ : ∃ qM : ℤ, M / (Q : ℤ) = qM := ⟨M / (Q : ℤ), rfl⟩
  have hQ_z : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  have hr_nn : 0 ≤ rM := by rw [← hrM]; exact Int.emod_nonneg M (ne_of_gt hQ_z)
  have hr_lt : rM < (Q : ℤ) := by rw [← hrM]; exact Int.emod_lt_of_pos M hQ_z
  have hr_abs : |rM| < (Q : ℤ) := by rwa [abs_of_nonneg hr_nn]
  have hM_eq : M = (Q : ℤ) * qM + rM := by
    have hd := Int.mul_ediv_add_emod M (Q : ℤ)
    rw [hrM, hqM] at hd
    exact hd.symm
  have h_sum_eq :
      (Finset.range Q).sum (fun r => umouCircleChar Q ((r : ℤ) * M)) =
        (Finset.range Q).sum (fun r => umouCircleChar Q ((r : ℤ) * rM)) := by
    apply Finset.sum_congr rfl
    intro r _hr
    have h_phase :
        (r : ℤ) * M = (r : ℤ) * rM + ((r : ℤ) * qM) * (Q : ℤ) := by
      rw [hM_eq]; ring
    rw [h_phase, umouCircleChar_add_mul_mod Q hQ]
  rw [h_sum_eq, umou_circle_char_orthogonality Q rM hQ hr_abs]
  have h_dvd_iff : ((Q : ℤ) ∣ M) ↔ rM = 0 := by
    rw [← hrM, Int.dvd_iff_emod_eq_zero]
  by_cases hr0 : rM = 0
  · simp [hr0, h_dvd_iff.mpr hr0]
  · have h_ndvd : ¬ ((Q : ℤ) ∣ M) := fun h => hr0 (h_dvd_iff.mp h)
    simp [hr0, h_ndvd]

/-- Exact linear-congruence solution bound on `Finset.range Q` (`1 ≤ Q`):
    `|{0 ≤ h < Q : (Q : ℤ) ∣ M * h}| ≤ gcd(|M|, Q)`. -/
theorem umou_weyl_divisibility_count_le_gcd
    (Q : ℕ) (M : ℤ) (hQ1 : 1 ≤ Q) :
    (((Finset.range Q).filter (fun h : ℕ => (Q : ℤ) ∣ M * (h : ℤ))).card) ≤
      Nat.gcd M.natAbs Q := by
  set m : ℕ := M.natAbs
  set g : ℕ := Nat.gcd m Q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m (by omega)
  have hg_m : g ∣ m := Nat.gcd_dvd_left m Q
  have hg_Q : g ∣ Q := Nat.gcd_dvd_right m Q
  set Q' : ℕ := Q / g
  set m' : ℕ := m / g
  have hQ_eq : g * Q' = Q := Nat.mul_div_cancel' hg_Q
  have hm_eq : g * m' = m := Nat.mul_div_cancel' hg_m
  have hQ'_pos : 0 < Q' := by
    by_contra h0
    have hz : Q' = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hQ_eq
    omega
  have h_cop : Nat.Coprime m' Q' := Nat.coprime_div_gcd_div_gcd hg_pos
  have h_sub :
      (Finset.range Q).filter (fun h : ℕ => (Q : ℤ) ∣ M * (h : ℤ)) ⊆
        (Finset.range g).image (fun k : ℕ => Q' * k) := by
    intro h hh
    rcases Finset.mem_filter.mp hh with ⟨hh_rng, hh_dvd⟩
    have hh_lt : h < Q := Finset.mem_range.mp hh_rng
    have h_nat_dvd : Q ∣ (M * (h : ℤ)).natAbs := Int.natCast_dvd.mp hh_dvd
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h_nat_dvd
    change Q ∣ m * h at h_nat_dvd
    rw [← hQ_eq, ← hm_eq, mul_assoc] at h_nat_dvd
    have hQ'_m'h : Q' ∣ m' * h := (Nat.mul_dvd_mul_iff_left hg_pos).mp h_nat_dvd
    have hQ'_h : Q' ∣ h := h_cop.symm.dvd_of_dvd_mul_left hQ'_m'h
    rcases hQ'_h with ⟨k, rfl⟩
    refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩
    have hk_lt : Q' * k < Q' * g := by linarith
    exact (Nat.mul_lt_mul_left hQ'_pos).mp hk_lt
  calc
    (((Finset.range Q).filter (fun h : ℕ => (Q : ℤ) ∣ M * (h : ℤ))).card)
      ≤ ((Finset.range g).image (fun k : ℕ => Q' * k)).card := Finset.card_le_card h_sub
    _ ≤ (Finset.range g).card := Finset.card_image_le
    _ = g := Finset.card_range g

/-- Theorem BIB.1 (`umou_barrier1_stageB_weyl_quadratic_gauss_and_shifted_kloosterman_l2_saving`):
    (1) **Unconditional Weyl Differencing Quadratic Gauss Sum Bound**:
        For EVERY `1 ≤ Q` and `A, B : ℤ`,
        `Complex.normSq (umouQuadraticGaussSum Q A B) ≤ gcd(2 * |A|, Q) * Q ≤ 2 * gcd(|A|, Q) * Q`;
    (2) **Bilinear Shifted Kloosterman `L²` Cauchy–Schwarz Saving**:
        For EVERY finite modulus window `S : Finset ℕ`, real weights `alpha : ℕ → ℝ`, and real
        shifted Kloosterman traces `K_tr : ℕ → ℝ`,
        `(∑_{c ∈ S} alpha(c) * K_tr(c))² ≤ (∑_{c ∈ S} alpha(c)²) * (∑_{c ∈ S} K_tr(c)²)`. -/
theorem umou_barrier1_stageB_weyl_quadratic_gauss_and_shifted_kloosterman_l2_saving :
    (∀ (Q : ℕ) (A B : ℤ), 1 ≤ Q →
      Complex.normSq (umouQuadraticGaussSum Q A B) ≤
        ((Nat.gcd (2 * A.natAbs) Q : ℕ) : ℝ) * (Q : ℝ) ∧
      Complex.normSq (umouQuadraticGaussSum Q A B) ≤
        2 * ((Nat.gcd A.natAbs Q : ℕ) : ℝ) * (Q : ℝ)) ∧
    (∀ (S : Finset ℕ) (alpha K_tr : ℕ → ℝ),
      (S.sum (fun c => alpha c * K_tr c)) ^ 2 ≤
        (S.sum (fun c => (alpha c) ^ 2)) * (S.sum (fun c => (K_tr c) ^ 2))) := by
  refine ⟨?_, fun S alpha K_tr => Finset.sum_mul_sq_le_sq_mul_sq S alpha K_tr⟩
  intro Q A B hQ1
  have hQ_pos : 0 < Q := by omega
  have hQ_z_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
  set G : ℂ := umouQuadraticGaussSum Q A B
  -- Expand G * star G via Weyl shift `u = (v + h) % Q`
  have h_weyl_expand :
      G * (starRingEnd ℂ) G =
        (Finset.range Q).sum (fun h =>
          umouCircleChar Q (A * ((h : ℤ) ^ 2) + B * (h : ℤ)) *
            (if (Q : ℤ) ∣ (2 * A * (h : ℤ)) then (Q : ℂ) else 0)) := by
    have h_conj_G :
        (starRingEnd ℂ) G =
          (Finset.range Q).sum (fun v =>
            umouCircleChar Q (-(A * ((v : ℤ) ^ 2) + B * (v : ℤ)))) := by
      dsimp [G, umouQuadraticGaussSum]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro v _hv
      exact umouCircleChar_conj Q (A * ((v : ℤ) ^ 2) + B * (v : ℤ))
    rw [h_conj_G]
    dsimp [G, umouQuadraticGaussSum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h_inner_shift :
        ∀ v ∈ Finset.range Q,
          (Finset.range Q).sum (fun u =>
            umouCircleChar Q (A * ((u : ℤ) ^ 2) + B * (u : ℤ)) *
              umouCircleChar Q (-(A * ((v : ℤ) ^ 2) + B * (v : ℤ)))) =
          (Finset.range Q).sum (fun h =>
            umouCircleChar Q (A * ((h : ℤ) ^ 2) + B * (h : ℤ)) *
              umouCircleChar Q ((v : ℤ) * (2 * A * (h : ℤ)))) := by
      intro v hv
      have hv_lt : v < Q := Finset.mem_range.mp hv
      symm
      refine Finset.sum_nbij (fun h => (v + h) % Q) ?_ ?_ ?_ ?_
      · intro h _hh
        exact Finset.mem_range.mpr (Nat.mod_lt (v + h) hQ_pos)
      · intro h1 hh1 h2 hh2 hmod_eq
        have hh1_lt : h1 < Q := Finset.mem_range.mp hh1
        have hh2_lt : h2 < Q := Finset.mem_range.mp hh2
        have hd1 := Nat.div_add_mod (v + h1) Q
        have hd2 := Nat.div_add_mod (v + h2) Q
        have h_dvd : (Q : ℤ) ∣ (h1 : ℤ) - (h2 : ℤ) := by
          refine ⟨(((v + h1) / Q : ℕ) : ℤ) - (((v + h2) / Q : ℕ) : ℤ), ?_⟩
          have hc1 : (v : ℤ) + (h1 : ℤ) =
              (Q : ℤ) * (((v + h1) / Q : ℕ) : ℤ) + (((v + h1) % Q : ℕ) : ℤ) := by
            exact_mod_cast hd1.symm
          have hc2 : (v : ℤ) + (h2 : ℤ) =
              (Q : ℤ) * (((v + h2) / Q : ℕ) : ℤ) + (((v + h2) % Q : ℕ) : ℤ) := by
            exact_mod_cast hd2.symm
          dsimp only at hmod_eq
          rw [hmod_eq] at hc1
          linarith
        rcases h_dvd with ⟨k, hk⟩
        by_cases hk0 : k = 0
        · rw [hk0, mul_zero] at hk; omega
        · exfalso
          have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
          have habs : |(h1 : ℤ) - (h2 : ℤ)| = (Q : ℤ) * |k| := by
            rw [hk, abs_mul, abs_of_pos hQ_z_pos]
          have hge : (Q : ℤ) * 1 ≤ (Q : ℤ) * |k| :=
            mul_le_mul_of_nonneg_left hk1 (le_of_lt hQ_z_pos)
          have hlt : |(h1 : ℤ) - (h2 : ℤ)| < (Q : ℤ) := by rw [abs_lt]; omega
          linarith
      · intro u hu
        have hu_lt : u < Q := Finset.mem_range.mp hu
        set h : ℕ := (u + Q - v) % Q
        have hh_lt : h < Q := Nat.mod_lt _ hQ_pos
        refine ⟨h, Finset.mem_range.mpr hh_lt, ?_⟩
        dsimp [h]
        have hd_h := Nat.div_add_mod (u + Q - v) Q
        set qh : ℕ := (u + Q - v) / Q
        set rh : ℕ := (u + Q - v) % Q
        have h_sum_nat : v + rh + Q * qh = u + Q := by
          have h1 : Q * qh + rh = u + Q - v := hd_h
          omega
        set w : ℕ := (v + rh) % Q
        have hw_lt : w < Q := Nat.mod_lt _ hQ_pos
        have hd_w := Nat.div_add_mod (v + rh) Q
        set qw : ℕ := (v + rh) / Q
        have h_dvd_uw : (Q : ℤ) ∣ (w : ℤ) - (u : ℤ) := by
          refine ⟨(1 : ℤ) - (qh : ℤ) - (qw : ℤ), ?_⟩
          have hz1 : (v : ℤ) + (rh : ℤ) + (Q : ℤ) * (qh : ℤ) = (u : ℤ) + (Q : ℤ) := by
            exact_mod_cast h_sum_nat
          have hz2 : (Q : ℤ) * (qw : ℤ) + (w : ℤ) = (v : ℤ) + (rh : ℤ) := by
            exact_mod_cast hd_w
          linarith
        rcases h_dvd_uw with ⟨kw, hkw⟩
        by_cases hkw0 : kw = 0
        · rw [hkw0, mul_zero] at hkw; omega
        · exfalso
          have hk1 : (1 : ℤ) ≤ |kw| := Int.one_le_abs hkw0
          have habs : |(w : ℤ) - (u : ℤ)| = (Q : ℤ) * |kw| := by
            rw [hkw, abs_mul, abs_of_pos hQ_z_pos]
          have hge : (Q : ℤ) * 1 ≤ (Q : ℤ) * |kw| :=
            mul_le_mul_of_nonneg_left hk1 (le_of_lt hQ_z_pos)
          have hlt : |(w : ℤ) - (u : ℤ)| < (Q : ℤ) := by rw [abs_lt]; omega
          linarith
      · intro h _hh
        rw [← umouCircleChar_add, ← umouCircleChar_add]
        obtain ⟨u, hu⟩ : ∃ u : ℕ, (v + h) % Q = u := ⟨(v + h) % Q, rfl⟩
        obtain ⟨q, hq⟩ : ∃ q : ℕ, (v + h) / Q = q := ⟨(v + h) / Q, rfl⟩
        have h_nat : Q * q + u = v + h := by
          rw [← hq, ← hu]; exact Nat.div_add_mod (v + h) Q
        have hu_z : (u : ℤ) = (v : ℤ) + (h : ℤ) - (Q : ℤ) * (q : ℤ) := by
          have hz : (Q : ℤ) * (q : ℤ) + (u : ℤ) = (v : ℤ) + (h : ℤ) := by exact_mod_cast h_nat
          linarith
        rw [hu]
        have h_phase :
            (A * ((u : ℤ) ^ 2) + B * (u : ℤ)) + (-(A * ((v : ℤ) ^ 2) + B * (v : ℤ))) =
              ((A * ((h : ℤ) ^ 2) + B * (h : ℤ)) + (v : ℤ) * (2 * A * (h : ℤ))) +
                ((-(q : ℤ)) * (2 * A * ((v : ℤ) + (h : ℤ)) - A * (Q : ℤ) * (q : ℤ) + B)) * (Q : ℤ) := by
          rw [hu_z]; ring
        rw [h_phase, umouCircleChar_add_mul_mod Q hQ_pos]
    rw [Finset.sum_congr rfl h_inner_shift, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _hh
    rw [← Finset.mul_sum, umou_circle_char_orthogonality_any_int Q (2 * A * (h : ℤ)) hQ_pos]
  -- Take norms to deduce `Complex.normSq G ≤ gcd(2|A|, Q) * Q`
  have h_normSq_eq : Complex.normSq G = ‖G * (starRingEnd ℂ) G‖ := by
    rw [Complex.mul_conj]
    have h_nn : 0 ≤ Complex.normSq G := Complex.normSq_nonneg G
    rw [Complex.norm_real, Real.norm_of_nonneg h_nn]
  have h_bound1 :
      Complex.normSq G ≤ ((Nat.gcd (2 * A.natAbs) Q : ℕ) : ℝ) * (Q : ℝ) := by
    rw [h_normSq_eq, h_weyl_expand]
    calc
      ‖(Finset.range Q).sum (fun h =>
          umouCircleChar Q (A * ((h : ℤ) ^ 2) + B * (h : ℤ)) *
            (if (Q : ℤ) ∣ (2 * A * (h : ℤ)) then (Q : ℂ) else 0))‖
        ≤ (Finset.range Q).sum (fun h =>
            ‖umouCircleChar Q (A * ((h : ℤ) ^ 2) + B * (h : ℤ)) *
              (if (Q : ℤ) ∣ (2 * A * (h : ℤ)) then (Q : ℂ) else 0)‖) :=
          norm_sum_le _ _
      _ = (Finset.range Q).sum (fun h =>
            if (Q : ℤ) ∣ ((2 * A) * (h : ℤ)) then (Q : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro h _hh
          rw [norm_mul, umouCircleChar_norm_one, one_mul]
          by_cases hd : (Q : ℤ) ∣ (2 * A * (h : ℤ))
          · simp [hd]
          · simp [hd]
      _ = (((Finset.range Q).filter (fun h : ℕ => (Q : ℤ) ∣ ((2 * A) * (h : ℤ)))).card : ℝ) * (Q : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Nat.gcd (2 * A).natAbs Q : ℕ) : ℝ) * (Q : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg Q)
          exact_mod_cast umou_weyl_divisibility_count_le_gcd Q (2 * A) hQ1
      _ = ((Nat.gcd (2 * A.natAbs) Q : ℕ) : ℝ) * (Q : ℝ) := by
          have habs : (2 * A).natAbs = 2 * A.natAbs := by
            rw [Int.natAbs_mul]; rfl
          rw [habs]
  have h_gcd_le : Nat.gcd (2 * A.natAbs) Q ≤ 2 * Nat.gcd A.natAbs Q := by
    have hd1 : Nat.gcd (2 * A.natAbs) Q ∣ 2 * A.natAbs := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (2 * A.natAbs) Q ∣ 2 * Q :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2
    have hd_gcd : Nat.gcd (2 * A.natAbs) Q ∣ Nat.gcd (2 * A.natAbs) (2 * Q) :=
      Nat.dvd_gcd hd1 hd2
    rw [Nat.gcd_mul_left 2 A.natAbs Q] at hd_gcd
    have h_pos : 0 < 2 * Nat.gcd A.natAbs Q :=
      Nat.mul_pos (by decide) (Nat.gcd_pos_of_pos_right A.natAbs hQ_pos)
    exact Nat.le_of_dvd h_pos hd_gcd
  have h_bound2 :
      Complex.normSq G ≤ 2 * ((Nat.gcd A.natAbs Q : ℕ) : ℝ) * (Q : ℝ) := by
    have h_cast :
        ((Nat.gcd (2 * A.natAbs) Q : ℕ) : ℝ) ≤ 2 * ((Nat.gcd A.natAbs Q : ℕ) : ℝ) := by
      exact_mod_cast h_gcd_le
    calc
      Complex.normSq G ≤ ((Nat.gcd (2 * A.natAbs) Q : ℕ) : ℝ) * (Q : ℝ) := h_bound1
      _ ≤ (2 * ((Nat.gcd A.natAbs Q : ℕ) : ℝ)) * (Q : ℝ) :=
          mul_le_mul_of_nonneg_right h_cast (Nat.cast_nonneg Q)
      _ = 2 * ((Nat.gcd A.natAbs Q : ℕ) : ℝ) * (Q : ℝ) := by ring
  exact ⟨h_bound1, h_bound2⟩

/-! ## Section 2: Prime-Window Gelbart–Jacquet / Kim Rankin–Selberg Second Moment & Sparse Bad-Prime Stripping (`BIB.2`) -/

/-- Concrete dyadic prime window `P(N) := {p0 ∈ (N / 2, N] : Nat.Prime p0}`. -/
def umouDyadicPrimeWindow (N : ℕ) : Finset ℕ :=
  (Finset.Ioc (N / 2) N).filter Nat.Prime

/-- Concrete bad-semiprime prime set at shift order `r ∈ {2, 4}`:
    `B_r(N; M_cut) := {p0 ∈ P(N) : M_cut * M_mass(p0) < |K_shift(p0, r)|}`. -/
noncomputable def umouBadSemiprimeOffDiagSet
    (N r : ℕ) (K_shift : ℕ → ℕ → ℝ) (M_mass : ℕ → ℝ) (M_cut : ℝ) : Finset ℕ :=
  (umouDyadicPrimeWindow N).filter (fun p0 => M_cut * M_mass p0 < |K_shift p0 r|)

/-- Theorem BIB.2 (`umou_barrier1_stageB_rankin_selberg_almost_all_semiprime_stripping`):
    (1) **Weighted Spectral Cauchy–Schwarz Inequality**:
        For any finite index set `F : Finset ℕ`, non-negative Kuznetsov weights `0 ≤ W j`, and
        real sequence `a : ℕ → ℝ`, `(∑_{j ∈ F} a_j W_j)² ≤ (∑_{j ∈ F} W_j) * (∑_{j ∈ F} a_j² W_j)`;
    (2) **Prime-Window Rankin–Selberg Markov Bad-Prime Stripping**:
        Whenever `∀ p0 ∈ umouDyadicPrimeWindow N, 0 < M_mass p0`, `0 ≤ C_RS`, `0 < M_cut`, and
        `∑_{p0 ∈ P(N)} (K_shift(p0, r) / M_mass(p0))² ≤ C_RS * |P(N)|`,
        - `(umouBadSemiprimeOffDiagSet N r K_shift M_mass M_cut).card ≤ (C_RS / M_cut²) * |P(N)|`, AND
        - For EVERY good prime `p0 ∈ umouDyadicPrimeWindow N \ umouBadSemiprimeOffDiagSet N r K_shift M_mass M_cut`,
          `|K_shift p0 r| ≤ M_cut * M_mass p0`! -/
theorem umou_barrier1_stageB_rankin_selberg_almost_all_semiprime_stripping :
    (∀ (F : Finset ℕ) (a W : ℕ → ℝ),
      (∀ j ∈ F, 0 ≤ W j) →
      (F.sum (fun j => a j * W j)) ^ 2 ≤
        (F.sum W) * (F.sum (fun j => (a j) ^ 2 * W j))) ∧
    (∀ (N r : ℕ) (K_shift : ℕ → ℕ → ℝ) (M_mass : ℕ → ℝ) (C_RS M_cut : ℝ),
      (∀ p0 ∈ umouDyadicPrimeWindow N, 0 < M_mass p0) →
      0 ≤ C_RS →
      0 < M_cut →
      (umouDyadicPrimeWindow N).sum (fun p0 => (K_shift p0 r / M_mass p0) ^ 2) ≤
        C_RS * ((umouDyadicPrimeWindow N).card : ℝ) →
      (((umouBadSemiprimeOffDiagSet N r K_shift M_mass M_cut).card : ℕ) : ℝ) ≤
        (C_RS / (M_cut ^ 2)) * ((umouDyadicPrimeWindow N).card : ℝ) ∧
      (∀ p0 ∈ umouDyadicPrimeWindow N \ umouBadSemiprimeOffDiagSet N r K_shift M_mass M_cut,
        |K_shift p0 r| ≤ M_cut * M_mass p0)) := by
  constructor
  · intro F a W hW
    have h_rw :
        F.sum (fun j => a j * W j) =
          F.sum (fun j => Real.sqrt (W j) * (a j * Real.sqrt (W j))) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hsq : Real.sqrt (W j) * Real.sqrt (W j) = W j := Real.mul_self_sqrt (hW j hj)
      calc
        a j * W j = a j * (Real.sqrt (W j) * Real.sqrt (W j)) := by rw [hsq]
        _ = Real.sqrt (W j) * (a j * Real.sqrt (W j)) := by ring
    rw [h_rw]
    have h_cs :=
      Finset.sum_mul_sq_le_sq_mul_sq F
        (fun j => Real.sqrt (W j))
        (fun j => a j * Real.sqrt (W j))
    have h_s1 : F.sum (fun j => (Real.sqrt (W j)) ^ 2) = F.sum W := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Real.sq_sqrt (hW j hj)
    have h_s2 :
        F.sum (fun j => (a j * Real.sqrt (W j)) ^ 2) =
          F.sum (fun j => (a j) ^ 2 * W j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_pow, Real.sq_sqrt (hW j hj)]
    rwa [h_s1, h_s2] at h_cs
  · intro N r K_shift M_mass C_RS M_cut hM_pos _hCRS hMcut_pos h_rs
    set B_set := umouBadSemiprimeOffDiagSet N r K_shift M_mass M_cut
    have h_sub : B_set ⊆ umouDyadicPrimeWindow N := Finset.filter_subset _ _
    have h_each :
        ∀ p0 ∈ B_set, M_cut ^ 2 ≤ (K_shift p0 r / M_mass p0) ^ 2 := by
      intro p0 hp0
      rcases Finset.mem_filter.mp hp0 with ⟨hp0_win, hp0_gt⟩
      have hMp : 0 < M_mass p0 := hM_pos p0 hp0_win
      have h_div_lt : M_cut < |K_shift p0 r| / M_mass p0 :=
        (lt_div_iff₀ hMp).mpr hp0_gt
      have h_abs_div : |K_shift p0 r| / M_mass p0 = |K_shift p0 r / M_mass p0| := by
        rw [abs_div, abs_of_pos hMp]
      rw [h_abs_div] at h_div_lt
      have h_sq : M_cut ^ 2 ≤ |K_shift p0 r / M_mass p0| ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hMcut_pos) (le_of_lt h_div_lt) 2
      rwa [sq_abs] at h_sq
    have h_markov :
        (B_set.card : ℝ) * (M_cut ^ 2) ≤ C_RS * ((umouDyadicPrimeWindow N).card : ℝ) := by
      calc
        (B_set.card : ℝ) * (M_cut ^ 2)
          = B_set.sum (fun _ => M_cut ^ 2) := by simp
        _ ≤ B_set.sum (fun p0 => (K_shift p0 r / M_mass p0) ^ 2) :=
            Finset.sum_le_sum h_each
        _ ≤ (umouDyadicPrimeWindow N).sum (fun p0 => (K_shift p0 r / M_mass p0) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => sq_nonneg _)
        _ ≤ C_RS * ((umouDyadicPrimeWindow N).card : ℝ) := h_rs
    have hM2_pos : 0 < M_cut ^ 2 := sq_pos_of_pos hMcut_pos
    have h_card_le :
        (B_set.card : ℝ) ≤ (C_RS / (M_cut ^ 2)) * ((umouDyadicPrimeWindow N).card : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hM2_pos).mpr h_markov
    refine ⟨h_card_le, ?_⟩
    intro p0 hp0
    rcases Finset.mem_sdiff.mp hp0 with ⟨hp0_win, hp0_not_bad⟩
    dsimp [B_set, umouBadSemiprimeOffDiagSet] at hp0_not_bad
    rw [Finset.mem_filter] at hp0_not_bad
    have h_not_lt : ¬ (M_cut * M_mass p0 < |K_shift p0 r|) :=
      fun h => hp0_not_bad ⟨hp0_win, h⟩
    exact le_of_not_gt h_not_lt

/-! ## Section 3: Dual Spectral Large Sieve Constant Compression (`BIB.3`) -/

/-- Theorem BIB.3 (`umou_barrier1_stageB_dual_spectral_large_sieve_strict_constant_compression`):
    Under dual spectral large-sieve mean-square bounds on `r = 2` (`Sym²`) and `r = 4` (`Sym⁴`)
    across `umouDyadicPrimeWindow N`:
    `(umouDyadicPrimeWindow N).sum (fun p0 => (K_shift p0 2 / M_mass p0)^2) ≤ Δ_LS2 * κ_disp` and
    `(umouDyadicPrimeWindow N).sum (fun p0 => (K_shift p0 4 / M_mass p0)^2) ≤ Δ_LS4 * κ_disp`,
    (1) `|B_2 ∪ B_4| ≤ (Δ_LS2 / C2² + Δ_LS4 / C4²) * κ_disp`;
    (2) Every remaining prime `p0 ∈ umouDyadicPrimeWindow N \ (B_2 ∪ B_4)` satisfies BOTH
        `|K_shift p0 2| ≤ C2 * M_mass p0` and `|K_shift p0 4| ≤ C4 * M_mass p0` simultaneously! -/
theorem umou_barrier1_stageB_dual_spectral_large_sieve_strict_constant_compression
    (N : ℕ) (K_shift : ℕ → ℕ → ℝ) (M_mass : ℕ → ℝ)
    (Δ_LS2 Δ_LS4 κ_disp C2 C4 : ℝ)
    (hM_pos : ∀ p0 ∈ umouDyadicPrimeWindow N, 0 < M_mass p0)
    (hC2 : 0 < C2) (hC4 : 0 < C4)
    (h_ls2 : (umouDyadicPrimeWindow N).sum (fun p0 => (K_shift p0 2 / M_mass p0) ^ 2) ≤
      Δ_LS2 * κ_disp)
    (h_ls4 : (umouDyadicPrimeWindow N).sum (fun p0 => (K_shift p0 4 / M_mass p0) ^ 2) ≤
      Δ_LS4 * κ_disp) :
    let B2 := umouBadSemiprimeOffDiagSet N 2 K_shift M_mass C2
    let B4 := umouBadSemiprimeOffDiagSet N 4 K_shift M_mass C4
    (((B2 ∪ B4).card : ℕ) : ℝ) ≤ (Δ_LS2 / (C2 ^ 2) + Δ_LS4 / (C4 ^ 2)) * κ_disp ∧
    (∀ p0 ∈ umouDyadicPrimeWindow N \ (B2 ∪ B4),
      |K_shift p0 2| ≤ C2 * M_mass p0 ∧
      |K_shift p0 4| ≤ C4 * M_mass p0) := by
  dsimp only
  set B2 := umouBadSemiprimeOffDiagSet N 2 K_shift M_mass C2
  set B4 := umouBadSemiprimeOffDiagSet N 4 K_shift M_mass C4
  have h_b2 : (B2.card : ℝ) * (C2 ^ 2) ≤ Δ_LS2 * κ_disp := by
    calc
      (B2.card : ℝ) * (C2 ^ 2) = B2.sum (fun _ => C2 ^ 2) := by simp
      _ ≤ B2.sum (fun p0 => (K_shift p0 2 / M_mass p0) ^ 2) := by
          apply Finset.sum_le_sum
          intro p0 hp0
          rcases Finset.mem_filter.mp hp0 with ⟨hw, hgt⟩
          have hMp := hM_pos p0 hw
          have hd : C2 < |K_shift p0 2 / M_mass p0| := by
            rw [abs_div, abs_of_pos hMp]
            exact (lt_div_iff₀ hMp).mpr hgt
          have hs := pow_le_pow_left₀ (le_of_lt hC2) (le_of_lt hd) 2
          rwa [sq_abs] at hs
      _ ≤ (umouDyadicPrimeWindow N).sum (fun p0 => (K_shift p0 2 / M_mass p0) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ Δ_LS2 * κ_disp := h_ls2
  have h_b4 : (B4.card : ℝ) * (C4 ^ 2) ≤ Δ_LS4 * κ_disp := by
    calc
      (B4.card : ℝ) * (C4 ^ 2) = B4.sum (fun _ => C4 ^ 2) := by simp
      _ ≤ B4.sum (fun p0 => (K_shift p0 4 / M_mass p0) ^ 2) := by
          apply Finset.sum_le_sum
          intro p0 hp0
          rcases Finset.mem_filter.mp hp0 with ⟨hw, hgt⟩
          have hMp := hM_pos p0 hw
          have hd : C4 < |K_shift p0 4 / M_mass p0| := by
            rw [abs_div, abs_of_pos hMp]
            exact (lt_div_iff₀ hMp).mpr hgt
          have hs := pow_le_pow_left₀ (le_of_lt hC4) (le_of_lt hd) 2
          rwa [sq_abs] at hs
      _ ≤ (umouDyadicPrimeWindow N).sum (fun p0 => (K_shift p0 4 / M_mass p0) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ Δ_LS4 * κ_disp := h_ls4
  have hc2 : (B2.card : ℝ) ≤ (Δ_LS2 / (C2 ^ 2)) * κ_disp := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (sq_pos_of_pos hC2)).mpr h_b2
  have hc4 : (B4.card : ℝ) ≤ (Δ_LS4 / (C4 ^ 2)) * κ_disp := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (sq_pos_of_pos hC4)).mpr h_b4
  have h_union_nat : (B2 ∪ B4).card ≤ B2.card + B4.card := Finset.card_union_le B2 B4
  have h_union_real : (((B2 ∪ B4).card : ℕ) : ℝ) ≤ (B2.card : ℝ) + (B4.card : ℝ) := by
    exact_mod_cast h_union_nat
  refine ⟨by linarith, ?_⟩
  intro p0 hp0
  rcases Finset.mem_sdiff.mp hp0 with ⟨hw, h_not_u⟩
  rw [Finset.mem_union, not_or] at h_not_u
  rcases h_not_u with ⟨h_not2, h_not4⟩
  dsimp [B2, B4, umouBadSemiprimeOffDiagSet] at h_not2 h_not4
  rw [Finset.mem_filter] at h_not2 h_not4
  exact ⟨le_of_not_gt (fun h => h_not2 ⟨hw, h⟩), le_of_not_gt (fun h => h_not4 ⟨hw, h⟩)⟩

/-! ## Section 4: Micro-Allowance Buchstab Rational Budget Stability (`BIB.4`) -/

/-- Theorem BIB.4 (`umou_barrier1_stageB_micro_allowance_buchstab_rational_budget_stability`):
    Exact rational half-budget stability when allocating a micro-allowance `η_bad ≤ 193 / 10000`
    for sparse bad semiprimes:
    (1) `umouExactOffProgressionNetBudgetRat / 2 = 18871971339 / 974048000000 > 193 / 10000 > 0`;
    (2) Whenever `η_bad ≤ 193 / 10000`, `η_arch_tail ≤ 1 / 1000`, and `eps_total ≤ 183 / 10000`,
        `(umouExactOffProgressionNetBudgetRat : ℝ) - η_bad - η_arch_tail - eps_total > 1 / 10000 > 0`! -/
theorem umou_barrier1_stageB_micro_allowance_buchstab_rational_budget_stability :
    (umouExactOffProgressionNetBudgetRat / 2 = (18871971339 / 974048000000 : ℚ) ∧
     (193 / 10000 : ℚ) < umouExactOffProgressionNetBudgetRat / 2) ∧
    (∀ η_bad η_arch_tail eps_total : ℝ,
      η_bad ≤ (193 / 10000 : ℝ) →
      η_arch_tail ≤ (1 / 1000 : ℝ) →
      eps_total ≤ (183 / 10000 : ℝ) →
      (1 / 10000 : ℝ) <
        (umouExactOffProgressionNetBudgetRat : ℝ) - η_bad - η_arch_tail - eps_total) := by
  unfold umouExactOffProgressionNetBudgetRat
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  intro η_bad η_arch_tail eps_total h1 h2 h3
  push_cast
  linarith

/-! ## Section 5: 50-Module Milestone — `7 / 12` Exceptional-Set Companion Master Theorem With Zero Pointwise `Sym² / Sym⁴` Assumption (`BIB.5`) -/

/-- Theorem BIB.5 (`umou_barrier1_stageB_50_module_exceptional_set_without_pointwise_sym2_sym4`):
    The 50-Module Milestone Exceptional-Set Unification Theorem (**zero pointwise
    `UmouConditionalSym2Sym4OffDiagUniformity` hypothesis!**):
    Combining Bridge III Stage 3's concrete MPR `19 / 24` minor-arc supremum (`UmouConcreteMPR19Over24MinorSupBound`)
    with the Stage I-B dual spectral large-sieve bad-even-number exceptional set `E_bad_B1 N ⊆ Finset.Ioc (N / 2) N`
    bounded by `C_B1 * (2N)^(7/12) * (log 2N)^(B_log + 1)` proves that the combined exceptional set
    `E_total(N) := umouConcreteMinorExceptionalSet N (M_maj_dyad N) epsRem ∪ E_bad_B1 N` satisfies:
    `|(E_total N)| ≤ ((4 * C_MPR² * log 4) / epsRem² + C_B1) * (2N)^(7/12) * (log 2N)^(B_log + 1)`
    for EVERY `0 < epsRem` and `10000 ≤ 2 * N`! -/
theorem umou_barrier1_stageB_50_module_exceptional_set_without_pointwise_sym2_sym4
    (M_maj_dyad E_bad_B1 : ℕ → Finset ℕ)
    (C_MPR B_log C_B1 epsRem : ℝ)
    (h_mpr : UmouConcreteMPR19Over24MinorSupBound M_maj_dyad C_MPR B_log)
    (_hCB1 : 0 ≤ C_B1)
    (heps : 0 < epsRem)
    (h_b1_exc :
      ∀ N : ℕ, 10000 ≤ 2 * N →
        ((E_bad_B1 N).card : ℝ) ≤
          C_B1 * (((2 * N : ℕ) : ℝ) ^ (7 / 12 : ℝ)) *
            ((Real.log ((2 * N : ℕ) : ℝ)) ^ (B_log + 1))) :
    ∀ N : ℕ, 10000 ≤ 2 * N →
      (((umouConcreteMinorExceptionalSet N (M_maj_dyad N) epsRem ∪ E_bad_B1 N).card : ℕ) : ℝ) ≤
        (((4 * (C_MPR ^ 2) * Real.log 4) / (epsRem ^ 2)) + C_B1) *
          (((2 * N : ℕ) : ℝ) ^ (7 / 12 : ℝ)) *
          ((Real.log ((2 * N : ℕ) : ℝ)) ^ (B_log + 1)) := by
  intro N h2N
  have h_min :=
    ((umou_bridge3_stage3_concrete_7_12_exceptional_set_and_renyi_interpolation).1
      M_maj_dyad C_MPR B_log epsRem N h_mpr heps h2N).2
  have h_b1 := h_b1_exc N h2N
  have h_u_nat :
      (umouConcreteMinorExceptionalSet N (M_maj_dyad N) epsRem ∪ E_bad_B1 N).card ≤
        (umouConcreteMinorExceptionalSet N (M_maj_dyad N) epsRem).card + (E_bad_B1 N).card :=
    Finset.card_union_le _ _
  have h_u_real :
      (((umouConcreteMinorExceptionalSet N (M_maj_dyad N) epsRem ∪ E_bad_B1 N).card : ℕ) : ℝ) ≤
        ((umouConcreteMinorExceptionalSet N (M_maj_dyad N) epsRem).card : ℝ) +
          ((E_bad_B1 N).card : ℝ) := by
    exact_mod_cast h_u_nat
  calc
    (((umouConcreteMinorExceptionalSet N (M_maj_dyad N) epsRem ∪ E_bad_B1 N).card : ℕ) : ℝ)
      ≤ ((umouConcreteMinorExceptionalSet N (M_maj_dyad N) epsRem).card : ℝ) +
          ((E_bad_B1 N).card : ℝ) := h_u_real
    _ ≤ ((4 * (C_MPR ^ 2) * Real.log 4) / (epsRem ^ 2)) *
          (((2 * N : ℕ) : ℝ) ^ (7 / 12 : ℝ)) *
          ((Real.log ((2 * N : ℕ) : ℝ)) ^ (B_log + 1)) +
        C_B1 * (((2 * N : ℕ) : ℝ) ^ (7 / 12 : ℝ)) *
          ((Real.log ((2 * N : ℕ) : ℝ)) ^ (B_log + 1)) :=
        add_le_add h_min h_b1
    _ = (((4 * (C_MPR ^ 2) * Real.log 4) / (epsRem ^ 2)) + C_B1) *
          (((2 * N : ℕ) : ℝ) ^ (7 / 12 : ℝ)) *
          ((Real.log ((2 * N : ℕ) : ℝ)) ^ (B_log + 1)) := by ring

end Goldbach.UmouBarrier1StageBPrimeWindowLargeSieveAndAlmostAllSemiprimeStripping
