module

public import Umou_Bridge2Stage2SingularSeriesTailConvergence

@[expose] public section

namespace Goldbach.UmouBridge2Stage3ExplicitArchimedeanAndSWReduction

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
open Goldbach.UmouStage4DiscreteBesselFourthMomentExceptionalSet
open Goldbach.UmouStage4SmoothRamanujanSiegelEquivalence
open Goldbach.UmouStage4PiecewiseZeroDensityShortIntervalGoldbach
open Goldbach.UmouStage4DoubledSquaresPerelliPintzExceptionalSet
open Goldbach.UmouBridge2Stage1PageDeuringHeilbronnSiegelChannel
open Goldbach.UmouUnified38ModulesCompleteGrandMasterSynthesis
open Goldbach.UmouBridge2Stage2SingularSeriesTailConvergence

/-!
# Module 40 (Formal Module #40): Bridge II Stage 3 — Explicit Mod-`q` Ramanujan Main-Term Extraction, Mod-`q` Parseval `φ(q)`-Saving Reduction, Discrete Abel Partial Summation, and Exact Archimedean `2n - 1` Triangle Convolution

Building on Bridge II Stage 1 (`Umou_Bridge2Stage1PageDeuringHeilbronnSiegelChannel.lean`) and
Bridge II Stage 2 (`Umou_Bridge2Stage2SingularSeriesTailConvergence.lean`), this module proves all
remaining Fourier-analytic circle-method steps inside Bridge II unconditionally in Lean 4.36.0,
reducing Bridge II strictly to 1D prime distribution in arithmetic progressions:

1. **Theorem B2S3.1 (`umou_bridge2_stage3_rational_center_ramanujan_and_mod_q_parseval`)**:
   - Exact ramified prime-power stripping bound `∑_{1 ≤ k ≤ N, gcd(k, q) > 1} Λ(k) ≤ ω(q) log N`;
   - Direct reduced-residue Ramanujan main-term extraction
     `∑_{b ∈ (ℤ/qℤ)^×} (M / φ(q) + Δ(b)) e_q(ab) = (μ(q) / φ(q)) M + E_q(a)` and squared
     main-term Ramanujan collapse `((μ(q)^2 / φ(q)^2) c_q(2n)) M^2` across `a ∈ (ℤ/qℤ)^×`;
   - Discrete mod-`q` Parseval reduction
     `∑_{a ∈ (ℤ/qℤ)^×} ‖E_q(a)‖² ≤ ∑_{a < q} ‖E_q(a)‖² = q ∑_{b ∈ (ℤ/qℤ)^×} ‖Δ(b)‖²`,
     saving a full Euler totient factor `φ(q)` over point-by-point triangle bounds.
2. **Theorem B2S3.2 (`umou_bridge2_stage3_discrete_abel_partial_summation_and_arc_shift`)**:
   - Commutative-ring discrete Abel partial summation `∑_{k=1}^K w(k) φ(k) = A(K) φ(K) - ∑_{k=1}^{K-1} A(k)(φ(k+1) - φ(k))`;
   - Self-contained chordal Lipschitz bound `|sin x| ≤ |x|` and `‖exp(2π i β) - 1‖ ≤ 2π |β|`;
   - Arc-shift transfer `‖∑_{k=1}^K δ(k) exp(2π i β k)‖ ≤ (1 + 2π K |β|) B_AP`.
3. **Theorem B2S3.3 (`umou_bridge2_stage3_archimedean_convolution_and_window_truncation`)**:
   - Exact shift relation `I_n(r) = e_{4n+1}(r) K_{2n}(r)` to Bridge I Stage 2's boxcar Fourier kernel;
   - Exact non-aliased discrete triangle convolution `(1 / (4n + 1)) ∑_{r=0}^{4n} I_n(r)^2 e_{4n+1}(-2nr) = 2n - 1`;
   - Far-frequency window truncation bound `≤ 4 |T_far| / ((4n + 1) δ_far²)` and `(2n - 1) ≥ (9999 / 10000)(2n)` (`∀ 2n ≥ 10000`).
4. **Theorem B2S3.4 (`umou_bridge2_three_stage_pure_ap_discrepancy_closure`)**:
   - `UmouBridge2Stage3Pure1DAPPrimeCore` instantiates `UmouBridge2Stage2TruncationStrippedPDHCore`
     and `UmouBridge1And2DecomposedPDHCore`, preserving dual-track conditional Strong Goldbach margins.
5. **Theorem B2S3.5 (`umou_40formal_modules_bridge1_5stage_bridge2_3stage_stage4_grand_synthesis`)**:
   - 40-formal-module milestone synthesis.
-/

/-! ## Section 1: Ramified Prime-Power Stripping, Reduced-Residue Ramanujan Extraction & Mod-`q` Parseval -/

/-- Sum of `Λ(k)` over ramified indices `1 ≤ k ≤ N` sharing a prime factor with modulus `q`. -/
noncomputable def umouRamifiedVonMangoldtSum (N q : ℕ) : ℝ :=
  ((Finset.Icc 1 N).filter (fun k => ¬ Nat.Coprime k q)).sum
    (fun k => ArithmeticFunction.vonMangoldt k)

/-- Mod-`q` reduced-class Fourier discrepancy `E_q(a) = ∑_{b ∈ (ℤ/qℤ)^×} Δ(b) e_q(a b)`. -/
noncomputable def umouReducedClassFourierError (q : ℕ) (Δ : ℕ → ℂ) (a : ℕ) : ℂ :=
  (umouReducedResidues q).sum (fun b => Δ b * umouCircleChar q ((a : ℤ) * (b : ℤ)))

theorem umou_le_of_sq_le_sq {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  nlinarith [sq_nonneg (a - b)]

theorem umou_finset_sum_biUnion_le_of_nonneg
    {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β) (f : β → ℝ)
    (hf : ∀ x : β, 0 ≤ f x) :
    (s.biUnion t).sum f ≤ s.sum (fun a => (t a).sum f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h_union :
        (t a ∪ s.biUnion t).sum f ≤ (t a).sum f + (s.biUnion t).sum f := by
      have h_eq : t a ∪ s.biUnion t = t a ∪ ((s.biUnion t) \ t a) :=
        (Finset.union_sdiff_self_eq_union).symm
      rw [h_eq, Finset.sum_union Finset.disjoint_sdiff]
      have h_sd : ((s.biUnion t) \ t a).sum f ≤ (s.biUnion t).sum f :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hf x)
      linarith
    linarith

theorem umou_ramified_von_mangoldt_le_omega_mul_log (N q : ℕ) (hN : 1 ≤ N) (hq : 1 ≤ q) :
    umouRamifiedVonMangoldtSum N q ≤ (q.primeFactors.card : ℝ) * Real.log (N : ℝ) := by
  have _ := hN
  unfold umouRamifiedVonMangoldtSum
  set S_ram : Finset ℕ :=
    ((Finset.Icc 1 N).filter (fun k => ¬ Nat.Coprime k q)).filter IsPrimePow
  have h_eq_pp :
      ((Finset.Icc 1 N).filter (fun k => ¬ Nat.Coprime k q)).sum
          (fun k => ArithmeticFunction.vonMangoldt k) =
        S_ram.sum (fun k => ArithmeticFunction.vonMangoldt k) := by
    symm
    dsimp [S_ram]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _hk
    by_cases hpp : IsPrimePow k
    · simp [hpp]
    · simp only [hpp, ↓reduceIte]
      symm
      by_contra hne
      exact hpp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne)
  rw [h_eq_pp]
  let Pows : ℕ → Finset ℕ := fun p => (Finset.Icc 1 (Nat.log p N)).image (fun e => p ^ e)
  have h_sub_union : S_ram ⊆ q.primeFactors.biUnion Pows := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk_ram, hpp⟩
    rcases Finset.mem_filter.mp hk_ram with ⟨hk_icc, hnot_cop⟩
    rcases Finset.mem_Icc.mp hk_icc with ⟨_hk1, hkN⟩
    rcases (isPrimePow_nat_iff k).mp hpp with ⟨p, e, hp, he_pos, rfl⟩
    have h_not_cop_p : ¬ Nat.Coprime p q := fun hcp => hnot_cop (hcp.pow_left e)
    have hp_dvd_q : p ∣ q := by
      by_contra hnd
      exact h_not_cop_p (hp.coprime_iff_not_dvd.mpr hnd)
    have hp_mem : p ∈ q.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_q, by omega⟩
    have he_le : e ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hkN
    rw [Finset.mem_biUnion]
    exact ⟨p, hp_mem, Finset.mem_image.mpr ⟨e, Finset.mem_Icc.mpr ⟨by omega, he_le⟩, rfl⟩⟩
  have h_le_bi :
      S_ram.sum (fun k => ArithmeticFunction.vonMangoldt k) ≤
        (q.primeFactors.biUnion Pows).sum (fun k => ArithmeticFunction.vonMangoldt k) :=
    Finset.sum_le_sum_of_subset_of_nonneg h_sub_union
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h_bi_le :
      (q.primeFactors.biUnion Pows).sum (fun k => ArithmeticFunction.vonMangoldt k) ≤
        q.primeFactors.sum (fun p => (Pows p).sum (fun k => ArithmeticFunction.vonMangoldt k)) :=
    umou_finset_sum_biUnion_le_of_nonneg q.primeFactors Pows
      (fun k => ArithmeticFunction.vonMangoldt k) (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h_each_p :
      ∀ p ∈ q.primeFactors,
        (Pows p).sum (fun k => ArithmeticFunction.vonMangoldt k) ≤ Real.log (N : ℝ) := by
    intro p hp_mem
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
    have h_inj :
        Set.InjOn (fun e : ℕ => p ^ e)
          ((Finset.Icc 1 (Nat.log p N) : Finset ℕ) : Set ℕ) := by
      intro e1 _ e2 _ h_eq
      dsimp only at h_eq
      exact Nat.pow_right_injective hp.two_le h_eq
    dsimp [Pows]
    rw [Finset.sum_image h_inj]
    have h_const :
        ∀ e ∈ Finset.Icc 1 (Nat.log p N),
          ArithmeticFunction.vonMangoldt (p ^ e) = Real.log (p : ℝ) := by
      intro e he
      have he_ne0 : e ≠ 0 := by have := (Finset.mem_Icc.mp he).1; omega
      rw [ArithmeticFunction.vonMangoldt_apply_pow he_ne0,
          ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [Finset.sum_congr rfl h_const, Finset.sum_const, Nat.card_Icc]
    have h_card : Nat.log p N + 1 - 1 = Nat.log p N := by omega
    rw [h_card, nsmul_eq_mul, ← Real.log_pow]
    have h_pow_pos : (0 : ℝ) < ((p : ℝ) ^ Nat.log p N) :=
      pow_pos (by exact_mod_cast hp.pos) _
    have h_pow_le : ((p : ℝ) ^ Nat.log p N) ≤ (N : ℝ) := by
      have h_nat : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p (by omega)
      exact_mod_cast h_nat
    exact Real.log_le_log h_pow_pos h_pow_le
  have h_sum_p :
      q.primeFactors.sum (fun p => (Pows p).sum (fun k => ArithmeticFunction.vonMangoldt k)) ≤
        (q.primeFactors.card : ℝ) * Real.log (N : ℝ) := by
    calc
      q.primeFactors.sum (fun p => (Pows p).sum (fun k => ArithmeticFunction.vonMangoldt k))
        ≤ q.primeFactors.sum (fun _ => Real.log (N : ℝ)) := Finset.sum_le_sum h_each_p
      _ = (q.primeFactors.card : ℝ) * Real.log (N : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  exact le_trans h_le_bi (le_trans h_bi_le h_sum_p)

theorem umou_reduced_residue_sum_circle_char_eq_moebius
    (q a : ℕ) (hq : 1 ≤ q) (ha_cop : Nat.Coprime a q) :
    (umouReducedResidues q).sum (fun b => umouCircleChar q ((a : ℤ) * (b : ℤ))) =
      (ArithmeticFunction.moebius q : ℂ) := by
  by_cases hq1 : q = 1
  · subst hq1
    have h_rr1 : umouReducedResidues 1 = {0} := by decide
    rw [h_rr1, Finset.sum_singleton]
    simp [umouCircleChar_zero]
  · have hq2 : 2 ≤ q := by omega
    have h_eq_ram :
        (umouReducedResidues q).sum (fun b => umouCircleChar q ((a : ℤ) * (b : ℤ))) =
          umouRamanujanComplex q (a : ℤ) := by
      unfold umouRamanujanComplex
      refine Finset.sum_bij (fun b _hb => q - b) ?_ ?_ ?_ ?_
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hb_lt, hb_cop⟩
        have hb_lt_q : b < q := Finset.mem_range.mp hb_lt
        have hb_ne0 : b ≠ 0 := by
          intro h0; subst h0
          simp only [Nat.coprime_zero_left] at hb_cop
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        exact (Nat.coprime_self_sub_left (le_of_lt hb_lt_q)).mpr hb_cop
      · intro b1 hb1 b2 hb2 h_eq
        have h1 : b1 < q := Finset.mem_range.mp (Finset.mem_filter.mp hb1).1
        have h2 : b2 < q := Finset.mem_range.mp (Finset.mem_filter.mp hb2).1
        omega
      · intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hc_lt, hc_cop⟩
        have hc_lt_q : c < q := Finset.mem_range.mp hc_lt
        have hc_ne0 : c ≠ 0 := by
          intro h0; subst h0
          simp only [Nat.coprime_zero_left] at hc_cop
          omega
        refine ⟨q - c, ?_, by omega⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        exact (Nat.coprime_self_sub_left (le_of_lt hc_lt_q)).mpr hc_cop
      · intro b hb
        have hb_lt_q : b < q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have h_sub_cast : ((q - b : ℕ) : ℤ) = (q : ℤ) - (b : ℤ) :=
          Nat.cast_sub (le_of_lt hb_lt_q)
        have h_arg :
            -((q - b : ℕ) : ℤ) * (a : ℤ) = (a : ℤ) * (b : ℤ) + (-(a : ℤ)) * (q : ℤ) := by
          rw [h_sub_cast]; ring
        rw [show -(((q - b : ℕ) : ℤ) * (a : ℤ)) = -((q - b : ℕ) : ℤ) * (a : ℤ) by ring,
            h_arg, umouCircleChar_add_mul_mod q (by omega) ((a : ℤ) * (b : ℤ)) (-(a : ℤ))]
    rw [h_eq_ram, umou_ramanujan_complex_eq_kluyver_int q a hq]
    unfold umouRamanujanInt
    have h_gcd : Nat.gcd q a = 1 := ha_cop.symm
    rw [h_gcd, Nat.divisors_one, Finset.sum_singleton, Nat.div_one]
    simp

theorem umou_mod_q_reduced_class_parseval (q : ℕ) (Δ : ℕ → ℂ) (hq : 1 ≤ q) :
    (umouReducedResidues q).sum
        (fun a => Complex.normSq (umouReducedClassFourierError q Δ a)) ≤
      (Finset.range q).sum
        (fun a => Complex.normSq (umouReducedClassFourierError q Δ a)) ∧
    (Finset.range q).sum
        (fun a => Complex.normSq (umouReducedClassFourierError q Δ a)) =
      (q : ℝ) * (umouReducedResidues q).sum (fun b => Complex.normSq (Δ b)) := by
  have hq_pos : 0 < q := by omega
  have h_sub_le :
      (umouReducedResidues q).sum
          (fun a => Complex.normSq (umouReducedClassFourierError q Δ a)) ≤
        (Finset.range q).sum
          (fun a => Complex.normSq (umouReducedClassFourierError q Δ a)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Complex.normSq_nonneg _)
  have h_parseval :
      (Finset.range q).sum
          (fun a => Complex.normSq (umouReducedClassFourierError q Δ a)) =
        (q : ℝ) * (umouReducedResidues q).sum (fun b => Complex.normSq (Δ b)) := by
    have h_pt :
        ∀ a ∈ Finset.range q,
          Complex.normSq (umouReducedClassFourierError q Δ a) =
            (umouReducedResidues q).sum (fun b1 =>
              (umouReducedResidues q).sum (fun b2 =>
                ((Δ b1 * (starRingEnd ℂ) (Δ b2)) *
                  umouCircleChar q ((a : ℤ) * ((b1 : ℤ) - (b2 : ℤ)))).re)) := by
      intro a _ha
      unfold umouReducedClassFourierError
      have h_prod_eq :
          (starRingEnd ℂ) ((umouReducedResidues q).sum
              (fun b => Δ b * umouCircleChar q ((a : ℤ) * (b : ℤ)))) *
            (umouReducedResidues q).sum
              (fun b => Δ b * umouCircleChar q ((a : ℤ) * (b : ℤ))) =
          (umouReducedResidues q).sum (fun b1 =>
            (umouReducedResidues q).sum (fun b2 =>
              (Δ b1 * (starRingEnd ℂ) (Δ b2)) *
                umouCircleChar q ((a : ℤ) * ((b1 : ℤ) - (b2 : ℤ))))) := by
        rw [mul_comm, map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b1 _hb1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b2 _hb2
        rw [map_mul, umouCircleChar_conj]
        have h_ch :
            umouCircleChar q ((a : ℤ) * (b1 : ℤ)) *
                umouCircleChar q (-((a : ℤ) * (b2 : ℤ))) =
              umouCircleChar q ((a : ℤ) * ((b1 : ℤ) - (b2 : ℤ))) := by
          rw [← umouCircleChar_add]; congr 1; ring
        calc
          (Δ b1 * umouCircleChar q ((a : ℤ) * (b1 : ℤ))) *
              ((starRingEnd ℂ) (Δ b2) * umouCircleChar q (-((a : ℤ) * (b2 : ℤ))))
            = (Δ b1 * (starRingEnd ℂ) (Δ b2)) *
                (umouCircleChar q ((a : ℤ) * (b1 : ℤ)) *
                  umouCircleChar q (-((a : ℤ) * (b2 : ℤ)))) := by ring
          _ = (Δ b1 * (starRingEnd ℂ) (Δ b2)) *
                umouCircleChar q ((a : ℤ) * ((b1 : ℤ) - (b2 : ℤ))) := by rw [h_ch]
      have h_c :
          ((Complex.normSq ((umouReducedResidues q).sum
              (fun b => Δ b * umouCircleChar q ((a : ℤ) * (b : ℤ)))) : ℝ) : ℂ) =
            (umouReducedResidues q).sum (fun b1 =>
              (umouReducedResidues q).sum (fun b2 =>
                (Δ b1 * (starRingEnd ℂ) (Δ b2)) *
                  umouCircleChar q ((a : ℤ) * ((b1 : ℤ) - (b2 : ℤ))))) := by
        rw [Complex.normSq_eq_conj_mul_self]
        exact h_prod_eq
      have h_re := congrArg Complex.re h_c
      simp only [Complex.ofReal_re, Complex.re_sum] at h_re
      exact h_re
    rw [Finset.sum_congr rfl h_pt, Finset.sum_comm]
    have h_outer :
        ∀ b1 ∈ umouReducedResidues q,
          (Finset.range q).sum (fun a =>
            (umouReducedResidues q).sum (fun b2 =>
              ((Δ b1 * (starRingEnd ℂ) (Δ b2)) *
                umouCircleChar q ((a : ℤ) * ((b1 : ℤ) - (b2 : ℤ)))).re)) =
            (q : ℝ) * Complex.normSq (Δ b1) := by
      intro b1 hb1
      rw [Finset.sum_comm]
      have hb1_lt : b1 < q := Finset.mem_range.mp (Finset.mem_filter.mp hb1).1
      have h_inner :
          ∀ b2 ∈ umouReducedResidues q,
            (Finset.range q).sum (fun a =>
              ((Δ b1 * (starRingEnd ℂ) (Δ b2)) *
                umouCircleChar q ((a : ℤ) * ((b1 : ℤ) - (b2 : ℤ)))).re) =
            if b2 = b1 then (q : ℝ) * Complex.normSq (Δ b1) else 0 := by
        intro b2 hb2
        have hb2_lt : b2 < q := Finset.mem_range.mp (Finset.mem_filter.mp hb2).1
        have h_sum_re :
            (Finset.range q).sum (fun a =>
              ((Δ b1 * (starRingEnd ℂ) (Δ b2)) *
                umouCircleChar q ((a : ℤ) * ((b1 : ℤ) - (b2 : ℤ)))).re) =
            ((Δ b1 * (starRingEnd ℂ) (Δ b2)) *
              (Finset.range q).sum (fun a =>
                umouCircleChar q ((a : ℤ) * ((b1 : ℤ) - (b2 : ℤ))))).re := by
          rw [Finset.mul_sum, Complex.re_sum]
        rw [h_sum_re]
        have h_abs_lt : |(b1 : ℤ) - (b2 : ℤ)| < (q : ℤ) := by
          rw [abs_lt]; omega
        rw [umou_circle_char_orthogonality q ((b1 : ℤ) - (b2 : ℤ)) hq_pos h_abs_lt]
        by_cases heq : b2 = b1
        · subst heq
          simp only [sub_self, ↓reduceIte]
          have h_conj : Δ b2 * (starRingEnd ℂ) (Δ b2) = (Complex.normSq (Δ b2) : ℂ) := by
            rw [mul_comm, Complex.normSq_eq_conj_mul_self]
          rw [h_conj]
          simp [mul_comm]
        · have h_sub_ne : (b1 : ℤ) - (b2 : ℤ) ≠ 0 := by omega
          simp [heq, h_sub_ne]
      rw [Finset.sum_congr rfl h_inner, Finset.sum_ite_eq' (umouReducedResidues q) b1]
      simp [hb1]
    rw [Finset.sum_congr rfl h_outer, ← Finset.mul_sum]
  exact ⟨h_sub_le, h_parseval⟩

/-- Theorem B2S3.1 (`umou_bridge2_stage3_rational_center_ramanujan_and_mod_q_parseval`) -/
theorem umou_bridge2_stage3_rational_center_ramanujan_and_mod_q_parseval :
    (∀ N q : ℕ, 1 ≤ N → 1 ≤ q →
      umouRamifiedVonMangoldtSum N q ≤ (q.primeFactors.card : ℝ) * Real.log (N : ℝ)) ∧
    (∀ (q : ℕ) (M : ℂ) (Δ : ℕ → ℂ) (a : ℕ), 1 ≤ q → a ∈ umouReducedResidues q →
      (umouReducedResidues q).sum
          (fun b => (M / (Nat.totient q : ℂ) + Δ b) * umouCircleChar q ((a : ℤ) * (b : ℤ))) =
        ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * M +
          umouReducedClassFourierError q Δ a) ∧
    (∀ (q n : ℕ) (M : ℂ) (Δ : ℕ → ℂ), 1 ≤ q →
      (umouReducedResidues q).sum (fun a =>
        ((((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * M +
            umouReducedClassFourierError q Δ a) ^ 2) *
          umouCircleChar q (-((a : ℤ) * (2 * n : ℤ)))) =
      (((ArithmeticFunction.moebius q : ℂ) ^ 2) / ((Nat.totient q : ℂ) ^ 2)) *
        (umouRamanujanInt q (2 * n) : ℂ) * (M ^ 2) +
      (umouReducedResidues q).sum (fun a =>
        (2 * (((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * M) *
            umouReducedClassFourierError q Δ a +
          (umouReducedClassFourierError q Δ a) ^ 2) *
          umouCircleChar q (-((a : ℤ) * (2 * n : ℤ))))) ∧
    (∀ (q : ℕ) (Δ : ℕ → ℂ), 1 ≤ q →
      (umouReducedResidues q).sum
          (fun a => Complex.normSq (umouReducedClassFourierError q Δ a)) ≤
        (Finset.range q).sum
          (fun a => Complex.normSq (umouReducedClassFourierError q Δ a)) ∧
      (Finset.range q).sum
          (fun a => Complex.normSq (umouReducedClassFourierError q Δ a)) =
        (q : ℝ) * (umouReducedResidues q).sum (fun b => Complex.normSq (Δ b))) ∧
    (∀ (q : ℕ) (Δ : ℕ → ℂ) (Δ_max : ℝ), 1 ≤ q → 0 ≤ Δ_max →
      (∀ b ∈ umouReducedResidues q, Complex.normSq (Δ b) ≤ Δ_max ^ 2) →
      (umouReducedResidues q).sum
          (fun a => Complex.normSq (umouReducedClassFourierError q Δ a)) ≤
        (q : ℝ) * (Nat.totient q : ℝ) * (Δ_max ^ 2)) := by
  refine ⟨umou_ramified_von_mangoldt_le_omega_mul_log, ?_, ?_, umou_mod_q_reduced_class_parseval, ?_⟩
  · intro q M Δ a hq ha_mem
    have ha_cop : Nat.Coprime a q := (Finset.mem_filter.mp ha_mem).2
    have h_split :
        ∀ b ∈ umouReducedResidues q,
          (M / (Nat.totient q : ℂ) + Δ b) * umouCircleChar q ((a : ℤ) * (b : ℤ)) =
            (M / (Nat.totient q : ℂ)) * umouCircleChar q ((a : ℤ) * (b : ℤ)) +
              Δ b * umouCircleChar q ((a : ℤ) * (b : ℤ)) := by
      intro b _hb; ring
    rw [Finset.sum_congr rfl h_split, Finset.sum_add_distrib, ← Finset.mul_sum,
        umou_reduced_residue_sum_circle_char_eq_moebius q a hq ha_cop]
    unfold umouReducedClassFourierError
    ring
  · intro q n M Δ hq
    set μφ : ℂ := ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * M
    have h_pt :
        ∀ a ∈ umouReducedResidues q,
          ((μφ + umouReducedClassFourierError q Δ a) ^ 2) *
              umouCircleChar q (-((a : ℤ) * (2 * n : ℤ))) =
            (μφ ^ 2) * umouCircleChar q (-((a : ℤ) * (2 * n : ℤ))) +
            (2 * μφ * umouReducedClassFourierError q Δ a +
              (umouReducedClassFourierError q Δ a) ^ 2) *
              umouCircleChar q (-((a : ℤ) * (2 * n : ℤ))) := by
      intro a _ha; ring
    rw [Finset.sum_congr rfl h_pt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h_ram :
        (umouReducedResidues q).sum (fun a => umouCircleChar q (-((a : ℤ) * (2 * n : ℤ)))) =
          (umouRamanujanInt q (2 * n) : ℂ) := by
      have h_eq :
          (umouReducedResidues q).sum (fun a => umouCircleChar q (-((a : ℤ) * (2 * n : ℤ)))) =
            umouRamanujanComplex q ((2 * n : ℕ) : ℤ) := by
        unfold umouRamanujanComplex
        apply Finset.sum_congr rfl
        intro a _ha; push_cast; rfl
      rw [h_eq, umou_ramanujan_complex_eq_kluyver_int q (2 * n) hq]
    rw [h_ram]
    dsimp [μφ]
    ring
  · intro q Δ Δ_max hq _hmax_nn h_pt_max
    rcases umou_mod_q_reduced_class_parseval q Δ hq with ⟨h_le, h_eq⟩
    have h_sum_b :
        (umouReducedResidues q).sum (fun b => Complex.normSq (Δ b)) ≤
          (Nat.totient q : ℝ) * (Δ_max ^ 2) := by
      calc
        (umouReducedResidues q).sum (fun b => Complex.normSq (Δ b))
          ≤ (umouReducedResidues q).sum (fun _ => Δ_max ^ 2) := Finset.sum_le_sum h_pt_max
        _ = ((umouReducedResidues q).card : ℝ) * (Δ_max ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (Nat.totient q : ℝ) * (Δ_max ^ 2) := by
            rw [umou_reduced_residues_card_eq_totient]
    calc
      (umouReducedResidues q).sum
          (fun a => Complex.normSq (umouReducedClassFourierError q Δ a))
        ≤ (Finset.range q).sum
            (fun a => Complex.normSq (umouReducedClassFourierError q Δ a)) := h_le
      _ = (q : ℝ) * (umouReducedResidues q).sum (fun b => Complex.normSq (Δ b)) := h_eq
      _ ≤ (q : ℝ) * ((Nat.totient q : ℝ) * (Δ_max ^ 2)) :=
          mul_le_mul_of_nonneg_left h_sum_b (by positivity)
      _ = (q : ℝ) * (Nat.totient q : ℝ) * (Δ_max ^ 2) := by ring

/-! ## Section 2: Discrete Abel Partial Summation & Chordal Lipschitz Arc-Shift Transfer -/

/-- Partial sum `A_w(k) = ∑_{m=1}^k w(m)` over `[1, k]`. -/
def umouPartialSumIcc {R : Type*} [AddCommMonoid R] (w : ℕ → R) (k : ℕ) : R :=
  (Finset.Icc 1 k).sum w

theorem umou_discrete_abel_partial_summation_comm_ring
    {R : Type*} [CommRing R] (w φ : ℕ → R) (K : ℕ) (hK : 1 ≤ K) :
    (Finset.Icc 1 K).sum (fun k => w k * φ k) =
      umouPartialSumIcc w K * φ K -
        (Finset.Icc 1 (K - 1)).sum (fun k => umouPartialSumIcc w k * (φ (k + 1) - φ k)) := by
  set m : ℕ := K - 1
  have hK_eq : K = m + 1 := by omega
  rw [hK_eq]
  induction m with
  | zero =>
    unfold umouPartialSumIcc
    simp
  | succ j ih =>
    have h_icc_lhs :
        Finset.Icc 1 (j + 1 + 1) = insert (j + 1 + 1) (Finset.Icc 1 (j + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h_not_lhs : (j + 1 + 1) ∉ Finset.Icc 1 (j + 1) := by
      simp only [Finset.mem_Icc]; omega
    have h_icc_rhs :
        Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h_not_rhs : (j + 1) ∉ Finset.Icc 1 j := by
      simp only [Finset.mem_Icc]; omega
    have h_part_succ :
        umouPartialSumIcc w (j + 1 + 1) = umouPartialSumIcc w (j + 1) + w (j + 1 + 1) := by
      unfold umouPartialSumIcc
      rw [h_icc_lhs, Finset.sum_insert h_not_lhs, add_comm]
    rw [h_icc_lhs, Finset.sum_insert h_not_lhs, ih, h_part_succ]
    conv_rhs => rw [h_icc_rhs, Finset.sum_insert h_not_rhs]
    ring

/-- Self-contained elementary proof of `|Real.sin x| ≤ |x|` for all `x : ℝ`. -/
theorem umou_abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := by
  have h_nonneg : ∀ t : ℝ, 0 ≤ t → |Real.sin t| ≤ t := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · have ht_abs : |t| = t := abs_of_nonneg ht
      have h_sb := Real.sin_bound (x := t) (by rw [ht_abs]; exact ht1)
      rw [ht_abs] at h_sb
      have h_t5_le_t3 : t ^ 5 ≤ t ^ 3 := by
        have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith
        have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht 3
        calc
          t ^ 5 = t ^ 3 * t ^ 2 := by ring
          _ ≤ t ^ 3 * 1 := mul_le_mul_of_nonneg_left ht2_le1 ht3_nn
          _ = t ^ 3 := mul_one _
      have h_sb_lo_hi := abs_le.mp h_sb
      have h_upper : Real.sin t ≤ t := by
        have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht 3
        linarith
      have h_lower : -t ≤ Real.sin t := by
        have ht3_le_t : t ^ 3 ≤ t := by
          have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith
          calc
            t ^ 3 = t * t ^ 2 := by ring
            _ ≤ t * 1 := mul_le_mul_of_nonneg_left ht2_le1 ht
            _ = t := mul_one _
        have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht 3
        linarith
      exact abs_le.mpr ⟨h_lower, h_upper⟩
    · have ht_gt1 : 1 < t := lt_of_not_ge ht1
      apply umou_le_of_sq_le_sq (abs_nonneg _) ht
      rw [sq_abs]
      have h_sq1 : Real.sin t ^ 2 ≤ 1 := Real.sin_sq_le_one t
      nlinarith
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    exact h_nonneg x hx
  · have hnx : 0 ≤ -x := by linarith
    have h1 := h_nonneg (-x) hnx
    rw [Real.sin_neg, abs_neg] at h1
    have h_abs : |x| = -x := abs_of_neg (lt_of_not_ge hx)
    rw [h_abs]
    exact h1

theorem umou_exp_mul_I_sub_one_norm_le (θ : ℝ) :
    Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I) - 1) ≤ θ ^ 2 ∧
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have h_nsq :
      Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I) - 1) =
        4 * (Real.sin (θ / 2) ^ 2) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im]
    have h_cs := Real.cos_sq_add_sin_sq θ
    have h_dbl : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
      exact Real.cos_two_mul (θ / 2)
    have h_ssq := Real.sin_sq (θ / 2)
    nlinarith
  have h_sin_half : |Real.sin (θ / 2)| ≤ |θ / 2| := umou_abs_sin_le_abs (θ / 2)
  have h_sin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    have h_mul := mul_le_mul h_sin_half h_sin_half (abs_nonneg _) (abs_nonneg _)
    nlinarith [sq_abs (Real.sin (θ / 2)), sq_abs (θ / 2)]
  have h_nsq_le : Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I) - 1) ≤ θ ^ 2 := by
    rw [h_nsq]
    nlinarith
  refine ⟨h_nsq_le, ?_⟩
  apply umou_le_of_sq_le_sq (norm_nonneg _) (abs_nonneg _)
  rw [← Complex.normSq_eq_norm_sq, sq_abs]
  exact h_nsq_le

/-- Theorem B2S3.2 (`umou_bridge2_stage3_discrete_abel_partial_summation_and_arc_shift`) -/
theorem umou_bridge2_stage3_discrete_abel_partial_summation_and_arc_shift :
    (∀ (w φ : ℕ → ℂ) (K : ℕ), 1 ≤ K →
      (Finset.Icc 1 K).sum (fun k => w k * φ k) =
        umouPartialSumIcc w K * φ K -
          (Finset.Icc 1 (K - 1)).sum
            (fun k => umouPartialSumIcc w k * (φ (k + 1) - φ k))) ∧
    (∀ β : ℝ,
      Complex.normSq (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) - 1) ≤
        (2 * Real.pi * |β|) ^ 2 ∧
      ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) - 1‖ ≤
        2 * Real.pi * |β|) ∧
    (∀ (δ : ℕ → ℂ) (K : ℕ) (β B_AP : ℝ),
      1 ≤ K → 0 ≤ B_AP →
      (∀ k ∈ Finset.Icc 1 K, ‖umouPartialSumIcc δ k‖ ≤ B_AP) →
      ‖(Finset.Icc 1 K).sum (fun k =>
          δ k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (k : ℂ)))‖ ≤
        (1 + 2 * Real.pi * (K : ℝ) * |β|) * B_AP) := by
  refine ⟨fun w φ K hK => umou_discrete_abel_partial_summation_comm_ring w φ K hK, ?_, ?_⟩
  · intro β
    have h_arg : 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) = ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h_arg]
    rcases umou_exp_mul_I_sub_one_norm_le (2 * Real.pi * β) with ⟨h1, h2⟩
    have hpi_pos : 0 < 2 * Real.pi := by have := Real.pi_pos; linarith
    have h_abs : |2 * Real.pi * β| = 2 * Real.pi * |β| := by
      rw [abs_mul, abs_of_pos hpi_pos]
    have h_sq : (2 * Real.pi * β) ^ 2 = (2 * Real.pi * |β|) ^ 2 := by
      rw [← h_abs, sq_abs]
    rw [h_sq] at h1
    rw [h_abs] at h2
    exact ⟨h1, h2⟩
  · intro δ K β B_AP hK hB_nn h_partial
    let φ : ℕ → ℂ := fun k =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (k : ℂ))
    have h_abel := umou_discrete_abel_partial_summation_comm_ring δ φ K hK
    change ‖(Finset.Icc 1 K).sum (fun k => δ k * φ k)‖ ≤ _
    rw [h_abel]
    have h_phi_norm : ∀ k : ℕ, ‖φ k‖ = 1 := by
      intro k
      dsimp [φ]
      have h_eq :
          2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (k : ℂ) =
            ((2 * Real.pi * β * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h_eq]
      exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * β * (k : ℝ))
    have h_phi_diff :
        ∀ k : ℕ, ‖φ (k + 1) - φ k‖ ≤ 2 * Real.pi * |β| := by
      intro k
      have h_fac :
          φ (k + 1) - φ k =
            φ k * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) - 1) := by
        dsimp [φ]
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 1
        push_cast
        ring_nf
      rw [h_fac, norm_mul, h_phi_norm k, one_mul]
      have h_arg :
          2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) = ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h_arg]
      have h2 := (umou_exp_mul_I_sub_one_norm_le (2 * Real.pi * β)).2
      have hpi_pos : 0 < 2 * Real.pi := by have := Real.pi_pos; linarith
      rw [abs_mul, abs_of_pos hpi_pos] at h2
      exact h2
    have h_first : ‖umouPartialSumIcc δ K * φ K‖ ≤ B_AP := by
      rw [norm_mul, h_phi_norm K, mul_one]
      exact h_partial K (Finset.mem_Icc.mpr ⟨hK, le_refl K⟩)
    have h_second :
        ‖(Finset.Icc 1 (K - 1)).sum (fun k => umouPartialSumIcc δ k * (φ (k + 1) - φ k))‖ ≤
          ((K - 1 : ℕ) : ℝ) * (2 * Real.pi * |β| * B_AP) := by
      calc
        ‖(Finset.Icc 1 (K - 1)).sum (fun k => umouPartialSumIcc δ k * (φ (k + 1) - φ k))‖
          ≤ (Finset.Icc 1 (K - 1)).sum (fun k => ‖umouPartialSumIcc δ k * (φ (k + 1) - φ k)‖) :=
            norm_sum_le _ _
        _ ≤ (Finset.Icc 1 (K - 1)).sum (fun _ => 2 * Real.pi * |β| * B_AP) := by
            apply Finset.sum_le_sum
            intro k hk
            rcases Finset.mem_Icc.mp hk with ⟨hk1, hk_hi⟩
            have hk_mem : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
            rw [norm_mul, mul_comm]
            exact mul_le_mul (h_phi_diff k) (h_partial k hk_mem)
              (norm_nonneg _) (by have := Real.pi_pos; positivity)
        _ = ((K - 1 : ℕ) : ℝ) * (2 * Real.pi * |β| * B_AP) := by
            rw [Finset.sum_const, Nat.card_Icc]
            have h_c : (K - 1) + 1 - 1 = K - 1 := by omega
            rw [h_c, nsmul_eq_mul]
    have h_km1_le : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.sub_le K 1)
    have h_factor_nn : 0 ≤ 2 * Real.pi * |β| * B_AP := by
      have := Real.pi_pos; positivity
    calc
      ‖umouPartialSumIcc δ K * φ K -
          (Finset.Icc 1 (K - 1)).sum (fun k => umouPartialSumIcc δ k * (φ (k + 1) - φ k))‖
        ≤ ‖umouPartialSumIcc δ K * φ K‖ +
            ‖(Finset.Icc 1 (K - 1)).sum (fun k => umouPartialSumIcc δ k * (φ (k + 1) - φ k))‖ :=
          norm_sub_le _ _
      _ ≤ B_AP + ((K - 1 : ℕ) : ℝ) * (2 * Real.pi * |β| * B_AP) := add_le_add h_first h_second
      _ ≤ B_AP + (K : ℝ) * (2 * Real.pi * |β| * B_AP) := by
          have hm := mul_le_mul_of_nonneg_right h_km1_le h_factor_nn
          linarith
      _ = (1 + 2 * Real.pi * (K : ℝ) * |β|) * B_AP := by ring

/-! ## Section 3: Exact Archimedean `2n - 1` Discrete Triangle Convolution & Far-Window Decay -/

/-- Archimedean major-arc wave-packet `I_n(r) = ∑_{m=1}^{2n} e_{4n+1}(r m)` on `Q = 4n + 1`. -/
noncomputable def umouArchimedeanWavePacket (n r : ℕ) : ℂ :=
  (Finset.Icc 1 (2 * n)).sum (fun m => umouCircleChar (4 * n + 1) ((r : ℤ) * (m : ℤ)))

theorem umou_archimedean_wave_packet_eq_shift_boxcar (n r : ℕ) :
    umouArchimedeanWavePacket n r =
      umouCircleChar (4 * n + 1) (r : ℤ) * umouBoxcarFourierKernel (4 * n + 1) (2 * n) r ∧
    Complex.normSq (umouArchimedeanWavePacket n r) =
      Complex.normSq (umouBoxcarFourierKernel (4 * n + 1) (2 * n) r) := by
  have h_eq :
      umouArchimedeanWavePacket n r =
        umouCircleChar (4 * n + 1) (r : ℤ) * umouBoxcarFourierKernel (4 * n + 1) (2 * n) r := by
    unfold umouArchimedeanWavePacket umouBoxcarFourierKernel
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun h _hh => h + 1) ?_ ?_ ?_ ?_
    · intro h hh
      have hh_lt : h < 2 * n := Finset.mem_range.mp hh
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro h1 _ h2 _ h_eq_h
      omega
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2n⟩
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro h _hh
      rw [← umouCircleChar_add]
      congr 1; push_cast; ring
  refine ⟨h_eq, ?_⟩
  rw [h_eq, Complex.normSq_mul, umouCircleChar_normSq, one_mul]

/-- Theorem B2S3.3 (`umou_bridge2_stage3_archimedean_convolution_and_window_truncation`) -/
theorem umou_bridge2_stage3_archimedean_convolution_and_window_truncation :
    (∀ n r : ℕ,
      umouArchimedeanWavePacket n r =
        umouCircleChar (4 * n + 1) (r : ℤ) * umouBoxcarFourierKernel (4 * n + 1) (2 * n) r ∧
      Complex.normSq (umouArchimedeanWavePacket n r) =
        Complex.normSq (umouBoxcarFourierKernel (4 * n + 1) (2 * n) r)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (Finset.range (4 * n + 1)).sum (fun r =>
        (umouArchimedeanWavePacket n r) ^ 2 *
          umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))) =
        ((4 * n + 1 : ℕ) : ℂ) * (((2 * n - 1 : ℕ) : ℂ)) ∧
      (1 / ((4 * n + 1 : ℕ) : ℂ)) *
        (Finset.range (4 * n + 1)).sum (fun r =>
          (umouArchimedeanWavePacket n r) ^ 2 *
            umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))) =
        (((2 * n - 1 : ℕ) : ℂ))) ∧
    (∀ (n : ℕ) (W_arc : Finset ℕ) (deltaSq : ℝ),
      1 ≤ n → 0 < deltaSq →
      W_arc ⊆ Finset.range (4 * n + 1) →
      (∀ r ∈ (Finset.range (4 * n + 1)) \ W_arc,
        deltaSq ≤ Complex.normSq (umouCircleChar (4 * n + 1) (r : ℤ) - 1)) →
      ‖(((2 * n - 1 : ℕ) : ℂ)) -
        (1 / ((4 * n + 1 : ℕ) : ℂ)) *
          W_arc.sum (fun r =>
            (umouArchimedeanWavePacket n r) ^ 2 *
              umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ))))‖ ≤
        (4 * (((Finset.range (4 * n + 1)) \ W_arc).card : ℝ)) /
          (((4 * n + 1 : ℕ) : ℝ) * deltaSq)) ∧
    (∀ n : ℕ, 10000 ≤ 2 * n →
      (9999 / 10000 : ℝ) * ((2 * n : ℕ) : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ)) := by
  have h_conv_full :
      ∀ n : ℕ, 1 ≤ n →
        (Finset.range (4 * n + 1)).sum (fun r =>
          (umouArchimedeanWavePacket n r) ^ 2 *
            umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))) =
          ((4 * n + 1 : ℕ) : ℂ) * (((2 * n - 1 : ℕ) : ℂ)) := by
    intro n hn
    set Q : ℕ := 4 * n + 1
    have hQ_pos : 0 < Q := by dsimp [Q]; omega
    have h_expand :
        ∀ r ∈ Finset.range Q,
          (umouArchimedeanWavePacket n r) ^ 2 *
            umouCircleChar Q (-((r : ℤ) * (2 * n : ℤ))) =
          (Finset.Icc 1 (2 * n)).sum (fun m1 =>
            (Finset.Icc 1 (2 * n)).sum (fun m2 =>
              umouCircleChar Q ((r : ℤ) * ((m1 : ℤ) + (m2 : ℤ) - (2 * n : ℤ))))) := by
      intro r _hr
      unfold umouArchimedeanWavePacket
      change ((Finset.Icc 1 (2 * n)).sum (fun m => umouCircleChar Q ((r : ℤ) * (m : ℤ)))) ^ 2 *
        umouCircleChar Q (-((r : ℤ) * (2 * n : ℤ))) = _
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m1 _hm1
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m2 _hm2
      rw [← umouCircleChar_add, ← umouCircleChar_add]
      congr 1; ring
    rw [Finset.sum_congr rfl h_expand, Finset.sum_comm]
    have h_outer :
        ∀ m1 ∈ Finset.Icc 1 (2 * n),
          (Finset.range Q).sum (fun r =>
            (Finset.Icc 1 (2 * n)).sum (fun m2 =>
              umouCircleChar Q ((r : ℤ) * ((m1 : ℤ) + (m2 : ℤ) - (2 * n : ℤ))))) =
          if m1 ≤ 2 * n - 1 then (Q : ℂ) else 0 := by
      intro m1 hm1
      rw [Finset.sum_comm]
      rcases Finset.mem_Icc.mp hm1 with ⟨hm1_lo, hm1_hi⟩
      have h_inner :
          ∀ m2 ∈ Finset.Icc 1 (2 * n),
            (Finset.range Q).sum (fun r =>
              umouCircleChar Q ((r : ℤ) * ((m1 : ℤ) + (m2 : ℤ) - (2 * n : ℤ)))) =
            if m2 = 2 * n - m1 then (Q : ℂ) else 0 := by
        intro m2 hm2
        rcases Finset.mem_Icc.mp hm2 with ⟨hm2_lo, hm2_hi⟩
        have h_abs_lt : |(m1 : ℤ) + (m2 : ℤ) - (2 * n : ℤ)| < (Q : ℤ) := by
          dsimp [Q]; rw [abs_lt]; omega
        rw [umou_circle_char_orthogonality Q ((m1 : ℤ) + (m2 : ℤ) - (2 * n : ℤ)) hQ_pos h_abs_lt]
        split_ifs with h_z hm2_eq
        · rfl
        · exfalso; omega
        · exfalso; omega
        · rfl
      rw [Finset.sum_congr rfl h_inner, Finset.sum_ite_eq' (Finset.Icc 1 (2 * n)) (2 * n - m1)]
      by_cases hm1_lt : m1 ≤ 2 * n - 1
      · have h_in : 2 * n - m1 ∈ Finset.Icc 1 (2 * n) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simp [hm1_lt, h_in]
      · have h_not_in : 2 * n - m1 ∉ Finset.Icc 1 (2 * n) := by
          simp only [Finset.mem_Icc]; omega
        simp [hm1_lt, h_not_in]
    rw [Finset.sum_congr rfl h_outer, ← Finset.sum_filter]
    have h_filt :
        (Finset.Icc 1 (2 * n)).filter (fun m1 => m1 ≤ 2 * n - 1) =
          Finset.Icc 1 (2 * n - 1) := by
      ext m1; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [h_filt, Finset.sum_const, Nat.card_Icc]
    have h_c : (2 * n - 1) + 1 - 1 = 2 * n - 1 := by omega
    rw [h_c, nsmul_eq_mul, mul_comm]
  refine ⟨umou_archimedean_wave_packet_eq_shift_boxcar, ?_, ?_, ?_⟩
  · intro n hn
    have hc := h_conv_full n hn
    refine ⟨hc, ?_⟩
    rw [hc]
    have hQ_ne : ((4 * n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 4 * n + 1 ≠ 0)
    field_simp [hQ_ne]
  · intro n W_arc deltaSq hn hdelta W_sub h_far_sep
    set Q : ℕ := 4 * n + 1
    set T_far : Finset ℕ := (Finset.range Q) \ W_arc
    have hQ_ne_c : (Q : ℂ) ≠ 0 := by dsimp [Q]; exact_mod_cast (by omega : 4 * n + 1 ≠ 0)
    have hQ_pos_r : (0 : ℝ) < (Q : ℝ) := by dsimp [Q]; exact_mod_cast (by omega : 0 < 4 * n + 1)
    have h_full_div :
        (((2 * n - 1 : ℕ) : ℂ)) =
          (1 / (Q : ℂ)) *
            (Finset.range Q).sum (fun r =>
              (umouArchimedeanWavePacket n r) ^ 2 *
                umouCircleChar Q (-((r : ℤ) * (2 * n : ℤ)))) := by
      have hc := h_conv_full n hn
      dsimp [Q] at hQ_ne_c ⊢
      rw [hc]
      field_simp [hQ_ne_c]
    have h_sdiff :=
      Finset.sum_sdiff W_sub
        (f := fun r =>
          (umouArchimedeanWavePacket n r) ^ 2 *
            umouCircleChar Q (-((r : ℤ) * (2 * n : ℤ))))
    have h_diff_eq :
        (((2 * n - 1 : ℕ) : ℂ)) -
          (1 / (Q : ℂ)) *
            W_arc.sum (fun r =>
              (umouArchimedeanWavePacket n r) ^ 2 *
                umouCircleChar Q (-((r : ℤ) * (2 * n : ℤ)))) =
        (1 / (Q : ℂ)) *
          T_far.sum (fun r =>
            (umouArchimedeanWavePacket n r) ^ 2 *
              umouCircleChar Q (-((r : ℤ) * (2 * n : ℤ)))) := by
      rw [h_full_div]
      dsimp [T_far]
      rw [← h_sdiff]
      ring
    change ‖(((2 * n - 1 : ℕ) : ℂ)) -
      (1 / (Q : ℂ)) *
        W_arc.sum (fun r =>
          (umouArchimedeanWavePacket n r) ^ 2 *
            umouCircleChar Q (-((r : ℤ) * (2 * n : ℤ))))‖ ≤
      (4 * (T_far.card : ℝ)) / ((Q : ℝ) * deltaSq)
    rw [h_diff_eq, norm_mul]
    have h_norm_inv : ‖(1 / (Q : ℂ))‖ = 1 / (Q : ℝ) := by
      rw [one_div, norm_inv, Complex.norm_natCast, one_div]
    rw [h_norm_inv]
    have h_char_norm : ∀ m : ℤ, ‖umouCircleChar Q m‖ = 1 := by
      intro m
      have hsq : ‖umouCircleChar Q m‖ ^ 2 = 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, umouCircleChar_normSq, one_pow]
      have hnn : 0 ≤ ‖umouCircleChar Q m‖ := norm_nonneg _
      nlinarith
    have h_term_norm :
        ∀ r : ℕ,
          ‖(umouArchimedeanWavePacket n r) ^ 2 *
              umouCircleChar Q (-((r : ℤ) * (2 * n : ℤ)))‖ =
            Complex.normSq (umouBoxcarFourierKernel Q (2 * n) r) := by
      intro r
      rw [norm_mul, h_char_norm, mul_one, norm_pow, ← Complex.normSq_eq_norm_sq]
      exact (umou_archimedean_wave_packet_eq_shift_boxcar n r).2
    have h_box_far :=
      (umou_stage2_boxcar_fourier_plancherel_and_chordal_sparsity
        Q (2 * n) (by omega) (by dsimp [Q]; omega)).2.2.2.2 T_far deltaSq h_far_sep
    have h_far_sum_le :
        T_far.sum (fun r => Complex.normSq (umouBoxcarFourierKernel Q (2 * n) r)) ≤
          (4 * (T_far.card : ℝ)) / deltaSq := by
      rw [le_div_iff₀ hdelta, mul_comm]
      exact h_box_far
    calc
      (1 / (Q : ℝ)) *
          ‖T_far.sum (fun r =>
            (umouArchimedeanWavePacket n r) ^ 2 *
              umouCircleChar Q (-((r : ℤ) * (2 * n : ℤ))))‖
        ≤ (1 / (Q : ℝ)) *
            T_far.sum (fun r =>
              ‖(umouArchimedeanWavePacket n r) ^ 2 *
                umouCircleChar Q (-((r : ℤ) * (2 * n : ℤ)))‖) :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (1 / (Q : ℝ)) *
            T_far.sum (fun r => Complex.normSq (umouBoxcarFourierKernel Q (2 * n) r)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro r _hr; exact h_term_norm r
      _ ≤ (1 / (Q : ℝ)) * ((4 * (T_far.card : ℝ)) / deltaSq) :=
          mul_le_mul_of_nonneg_left h_far_sum_le (by positivity)
      _ = (4 * (T_far.card : ℝ)) / ((Q : ℝ) * deltaSq) := by
          rw [one_div_mul_eq_div, div_div, mul_comm deltaSq (Q : ℝ)]
  · intro n h2n
    have h_sub : ((2 * n - 1 : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; norm_num
    rw [h_sub]
    have h2n_r : (10000 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast h2n
    linarith

/-! ## Section 4: Pure 1D Arithmetic-Progression Prime Discrepancy Closure (`UmouBridge2Stage3Pure1DAPPrimeCore`) -/

/-- Exact Archimedean-normalized (`(2n - 1)` triangle factor) modulus-truncated major-arc main term. -/
noncomputable def umouBridge2ArchimedeanDiscreteMajorMain
    (n P_cut : ℕ) (S_r : Finset ℕ) (epsSign : ℤ) (I_siegel : ℝ) : ℝ :=
  umouBridge2ModulusTruncatedMajorMain n P_cut S_r epsSign I_siegel * ((2 * n - 1 : ℕ) : ℝ)

/-- Stage 3 Bridge II core: all singular-series truncation (`Stage 2`) and discrete Archimedean
    triangle-convolution (`Stage 3`) mechanics are stripped out; only the 1D arithmetic-progression
    prime discrepancy (`epsAP1D`) and Archimedean arc-window truncation slack (`etaArchWin`) remain. -/
structure UmouBridge2Stage3Pure1DAPPrimeCore
    {ι : Type*}
    (F_spec : ℕ → Finset ι)
    (lam1_p0 W_base : ℕ → ι → ℝ)
    (C2 C4 : ℝ)
    (M_maj : ℕ → Finset ℕ)
    (P : ℕ)
    (P_cut : ℕ → ℕ)
    (S_r : Finset ℕ)
    (epsSign : ℤ)
    (I_siegel : ℕ → ℝ)
    (nuCubic thetaTWF epsAP1D etaArchWin etaTail epsMinor : ℝ) : Prop where
  h_maj_subset :
    ∀ n : ℕ, 10000 ≤ 2 * n → M_maj n ⊆ Finset.range (4 * n + 1)
  h_stage1_sym2_offdiag :
    ∀ n : ℕ, 10000 ≤ 2 * n → Nat.Prime n →
      |(F_spec n).sum (fun j => ((lam1_p0 n j) ^ 2 - 1) * W_base n j)| ≤
        C2 * (F_spec n).sum (W_base n)
  h_stage1_sym4_offdiag :
    ∀ n : ℕ, 10000 ≤ 2 * n → Nat.Prime n →
      |(F_spec n).sum (fun j => ((lam1_p0 n j) ^ 4 - 3 * (lam1_p0 n j) ^ 2 + 1) * W_base n j)| ≤
        C4 * (F_spec n).sum (W_base n)
  h_stage3_bhkm_dual_cubic_bound :
    0 ≤ nuCubic ∧ nuCubic ≤ (umouStage3MaxDualCubicOvershoot : ℝ)
  h_na_stripped_twf_transfer :
    (∀ n : ℕ, 10000 ≤ 2 * n → Nat.Prime n →
      (F_spec n).sum (fun j => (lam1_p0 n j) ^ 4 * W_base n j) ≤
        (2 + 3 * C2 + C4) * (F_spec n).sum (W_base n)) →
    umouPascadiLevelFromRP
      (umouTotalEffectiveRPWithNA
        (umouStage2DecomposedDualOvershoot (99 / 100 : ℝ) ((99 / 100 : ℝ) * nuCubic))
        (umouStage3Fixed50ShellWidth : ℝ) 0) ≤ thetaTWF
  hP7 : 7 ≤ P
  hS_r : ∀ p ∈ S_r, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ P
  h_eps : epsSign = 1 ∨ epsSign = -1
  hI_range :
    ∀ n : ℕ, 10000 ≤ 2 * n → 0 ≤ I_siegel n ∧ I_siegel n ≤ 1
  h_cutoff_scale :
    ∀ n : ℕ, 10000 ≤ 2 * n →
      1 ≤ P_cut n ∧
      2 * (umouMaxEulerAtCutoff P / (P : ℝ)) +
        (56448 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P_cut n : ℝ)) ≤ etaTail
  h_arch_window_scale :
    ∀ n : ℕ, 10000 ≤ 2 * n →
      |(umouModulusTruncatedSingularSeries n (P_cut n) : ℝ)| / (5000 : ℝ) ≤ etaArchWin
  h_pure_1d_ap_prime_discrepancy :
    (6123 / 10000 : ℝ) ≤ thetaTWF →
    ∀ n : ℕ, 10000 ≤ 2 * n →
      umouBridge2ArchimedeanDiscreteMajorMain n (P_cut n) S_r epsSign (I_siegel n) -
        epsAP1D * (2 * n : ℝ) ≤
        umouConcreteMajorArc M_maj n
  h_bridge3_minor_arc :
    (∀ tau alpha : ℝ, 0 ≤ tau → tau ≤ 1 → 0 ≤ alpha → alpha ≤ (13 / 84 : ℝ) →
      2 + (250 / 91 : ℝ) * tau * umouPhase2ClosedEnvelope alpha ≤ (323 / 91 : ℝ)) →
    ∀ n : ℕ, 10000 ≤ 2 * n →
      |umouConcreteMinorArc M_maj n| ≤ epsMinor * (2 * n : ℝ)

/-- Theorem B2S3.4 (`umou_bridge2_three_stage_pure_ap_discrepancy_closure`) -/
theorem umou_bridge2_three_stage_pure_ap_discrepancy_closure
    {ι : Type*}
    (F_spec : ℕ → Finset ι)
    (lam1_p0 W_base : ℕ → ι → ℝ)
    (C2 C4 : ℝ)
    (M_maj : ℕ → Finset ℕ)
    (P : ℕ)
    (P_cut : ℕ → ℕ)
    (S_r : Finset ℕ)
    (epsSign : ℤ)
    (I_siegel : ℕ → ℝ)
    (nuCubic thetaTWF epsAP1D etaArchWin etaTail epsMinor : ℝ)
    (AP : UmouBridge2Stage3Pure1DAPPrimeCore F_spec lam1_p0 W_base C2 C4
      M_maj P P_cut S_r epsSign I_siegel nuCubic thetaTWF epsAP1D etaArchWin etaTail epsMinor) :
    UmouBridge2Stage2TruncationStrippedPDHCore F_spec lam1_p0 W_base C2 C4
      M_maj P P_cut S_r epsSign I_siegel nuCubic thetaTWF
      (epsAP1D + etaArchWin * umouBridge1ConcreteBuchstabSurplus) etaTail epsMinor ∧
    UmouBridge1And2DecomposedPDHCore F_spec lam1_p0 W_base C2 C4
      M_maj P S_r epsSign I_siegel nuCubic thetaTWF
      (epsAP1D + (etaArchWin + etaTail) * umouBridge1ConcreteBuchstabSurplus) epsMinor ∧
    (etaArchWin + etaTail ≤ (1 / 1000 : ℝ) →
      epsAP1D + epsMinor ≤ (383 / 10000 : ℝ) →
      ∀ n : ℕ, 2 ≤ n →
        (2 * n < 10000 ∨ ¬ umouInCriticalSiegelProgression n S_r epsSign) →
        0 < umouR2 n ∧ UmouStrongGoldbachAt n) ∧
    (etaArchWin + etaTail ≤ (1 / 1000 : ℝ) →
      ∀ β₁ : ℝ, β₁ ≤ (7 / 8 : ℝ) →
        (∀ n : ℕ, 10000 ≤ 2 * n → I_siegel n ≤ (((2 * n : ℕ) : ℝ)) ^ (2 * β₁ - 2)) →
        epsAP1D + epsMinor ≤ (138 / 1000 : ℝ) →
        (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture) := by
  rcases umou_bridge1_concrete_buchstab_surplus_eq_rat with ⟨h_buch_eq, h_buch_pos⟩
  have h_ts :
      UmouBridge2Stage2TruncationStrippedPDHCore F_spec lam1_p0 W_base C2 C4
        M_maj P P_cut S_r epsSign I_siegel nuCubic thetaTWF
        (epsAP1D + etaArchWin * umouBridge1ConcreteBuchstabSurplus) etaTail epsMinor := by
    refine
      { h_maj_subset := AP.h_maj_subset
        h_stage1_sym2_offdiag := AP.h_stage1_sym2_offdiag
        h_stage1_sym4_offdiag := AP.h_stage1_sym4_offdiag
        h_stage3_bhkm_dual_cubic_bound := AP.h_stage3_bhkm_dual_cubic_bound
        h_na_stripped_twf_transfer := AP.h_na_stripped_twf_transfer
        hP7 := AP.hP7
        hS_r := AP.hS_r
        h_eps := AP.h_eps
        hI_range := AP.hI_range
        h_cutoff_scale := AP.h_cutoff_scale
        h_bridge2_pure_sw_modulus_truncated := ?_
        h_bridge3_minor_arc := AP.h_bridge3_minor_arc }
    intro h_twf n h2n
    rcases AP.hI_range n h2n with ⟨hI0, hI1⟩
    have hS_base : ∀ p ∈ S_r, Nat.Prime p ∧ 3 ≤ p :=
      fun p hp => ⟨(AP.hS_r p hp).1, (AP.hS_r p hp).2.1⟩
    have h_rho_abs_q : |umouSiegelSignedRatioProd n S_r epsSign| ≤ 1 := by
      unfold umouSiegelSignedRatioProd
      rw [abs_mul]
      have heps1 : |(epsSign : ℚ)| = 1 := by rcases AP.h_eps with rfl | rfl <;> norm_num
      rw [heps1, one_mul]
      exact umou_siegel_ratio_prod_abs_le_one n S_r hS_base
    have h_rho_abs_r : |(umouSiegelSignedRatioProd n S_r epsSign : ℝ)| ≤ 1 := by
      exact_mod_cast h_rho_abs_q
    rcases abs_le.mp h_rho_abs_r with ⟨h_rho_lo, h_rho_hi⟩
    have h_mult_nn : 0 ≤ 1 + (umouSiegelSignedRatioProd n S_r epsSign : ℝ) * I_siegel n := by
      nlinarith
    have h_mult_le2 : 1 + (umouSiegelSignedRatioProd n S_r epsSign : ℝ) * I_siegel n ≤ 2 := by
      nlinarith
    have h_arch_eta := AP.h_arch_window_scale n h2n
    have h_ap_maj := AP.h_pure_1d_ap_prime_discrepancy h_twf n h2n
    unfold umouBridge2ArchimedeanDiscreteMajorMain at h_ap_maj
    have h_sub_1 : ((2 * n - 1 : ℕ) : ℝ) = (2 * n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; rfl
    have h_diff_eq :
        umouBridge2ModulusTruncatedMajorMain n (P_cut n) S_r epsSign (I_siegel n) * (2 * n : ℝ) -
          umouBridge2ModulusTruncatedMajorMain n (P_cut n) S_r epsSign (I_siegel n) *
            ((2 * n - 1 : ℕ) : ℝ) =
        umouBridge2ModulusTruncatedMajorMain n (P_cut n) S_r epsSign (I_siegel n) := by
      rw [h_sub_1]; ring
    have h_main_le_abs :
        umouBridge2ModulusTruncatedMajorMain n (P_cut n) S_r epsSign (I_siegel n) ≤
          2 * |(umouModulusTruncatedSingularSeries n (P_cut n) : ℝ)| *
            umouBridge1ConcreteBuchstabSurplus := by
      unfold umouBridge2ModulusTruncatedMajorMain
      have h_s_le :
          (umouModulusTruncatedSingularSeries n (P_cut n) : ℝ) ≤
            |(umouModulusTruncatedSingularSeries n (P_cut n) : ℝ)| :=
        le_abs_self _
      have hm1 :
          (1 + (umouSiegelSignedRatioProd n S_r epsSign : ℝ) * I_siegel n) *
              (umouModulusTruncatedSingularSeries n (P_cut n) : ℝ) ≤
            2 * |(umouModulusTruncatedSingularSeries n (P_cut n) : ℝ)| := by
        calc
          (1 + (umouSiegelSignedRatioProd n S_r epsSign : ℝ) * I_siegel n) *
              (umouModulusTruncatedSingularSeries n (P_cut n) : ℝ)
            ≤ (1 + (umouSiegelSignedRatioProd n S_r epsSign : ℝ) * I_siegel n) *
                |(umouModulusTruncatedSingularSeries n (P_cut n) : ℝ)| :=
              mul_le_mul_of_nonneg_left h_s_le h_mult_nn
          _ ≤ 2 * |(umouModulusTruncatedSingularSeries n (P_cut n) : ℝ)| :=
              mul_le_mul_of_nonneg_right h_mult_le2 (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right hm1 (le_of_lt h_buch_pos)
    have h2n_r : (10000 : ℝ) ≤ (2 * n : ℝ) := by exact_mod_cast h2n
    have h_eta_nn : 0 ≤ etaArchWin :=
      le_trans (div_nonneg (abs_nonneg _) (by norm_num)) h_arch_eta
    have h_scale_2n :
        2 * |(umouModulusTruncatedSingularSeries n (P_cut n) : ℝ)| ≤
          etaArchWin * (2 * n : ℝ) := by
      nlinarith
    have h_gap :
        umouBridge2ModulusTruncatedMajorMain n (P_cut n) S_r epsSign (I_siegel n) ≤
          etaArchWin * umouBridge1ConcreteBuchstabSurplus * (2 * n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h_scale_2n (le_of_lt h_buch_pos)
      calc
        umouBridge2ModulusTruncatedMajorMain n (P_cut n) S_r epsSign (I_siegel n)
          ≤ 2 * |(umouModulusTruncatedSingularSeries n (P_cut n) : ℝ)| *
              umouBridge1ConcreteBuchstabSurplus := h_main_le_abs
        _ ≤ (etaArchWin * (2 * n : ℝ)) * umouBridge1ConcreteBuchstabSurplus := hm
        _ = etaArchWin * umouBridge1ConcreteBuchstabSurplus * (2 * n : ℝ) := by ring
    linarith
  have h_s2 :=
    umou_bridge2_stage2_strips_truncation_error_from_pdh_core
      F_spec lam1_p0 W_base C2 C4 M_maj P P_cut S_r epsSign I_siegel
      nuCubic thetaTWF (epsAP1D + etaArchWin * umouBridge1ConcreteBuchstabSurplus) etaTail epsMinor h_ts
  have h_pdh :
      UmouBridge1And2DecomposedPDHCore F_spec lam1_p0 W_base C2 C4
        M_maj P S_r epsSign I_siegel nuCubic thetaTWF
        (epsAP1D + (etaArchWin + etaTail) * umouBridge1ConcreteBuchstabSurplus) epsMinor := by
    have h_eq_eps :
        (epsAP1D + etaArchWin * umouBridge1ConcreteBuchstabSurplus) +
            etaTail * umouBridge1ConcreteBuchstabSurplus =
          epsAP1D + (etaArchWin + etaTail) * umouBridge1ConcreteBuchstabSurplus := by ring
    rw [← h_eq_eps]
    exact h_s2.1
  have h_dis :=
    umou_bridge2_pdh_decomposed_discharges_monolithic_bridge2
      F_spec lam1_p0 W_base C2 C4 M_maj P S_r epsSign I_siegel
      nuCubic thetaTWF
      (epsAP1D + (etaArchWin + etaTail) * umouBridge1ConcreteBuchstabSurplus) epsMinor h_pdh
  refine ⟨h_ts, h_pdh, ?_, ?_⟩
  · intro h_eta_sum h_ap_min
    have h_bud :
        (epsAP1D + (etaArchWin + etaTail) * umouBridge1ConcreteBuchstabSurplus) + epsMinor ≤
          (umouBridge2OffProgressionImmunityBudgetRat : ℝ) := by
      rw [h_buch_eq]
      unfold umouBridge1ConcreteBuchstabSurplusRat umouBridge2OffProgressionImmunityBudgetRat
      push_cast; nlinarith
    exact (h_dis.2.1 h_bud).1
  · intro h_eta_sum β₁ hβ h_kern h_ap_min
    have h_bud :
        (epsAP1D + (etaArchWin + etaTail) * umouBridge1ConcreteBuchstabSurplus) + epsMinor ≤
          (umouBridge2QuasiRHAllNBudgetFloorRat : ℝ) := by
      rw [h_buch_eq]
      unfold umouBridge1ConcreteBuchstabSurplusRat umouBridge2QuasiRHAllNBudgetFloorRat
      push_cast; nlinarith
    exact (h_dis.2.2.2 β₁ hβ h_kern).1 h_bud

/-! ## Section 5: 40-Formal-Module Grand Master Synthesis -/

/-- Theorem B2S3.5 (`umou_40formal_modules_bridge1_5stage_bridge2_3stage_stage4_grand_synthesis`) -/
theorem umou_40formal_modules_bridge1_5stage_bridge2_3stage_stage4_grand_synthesis :
    ((∀ (q : ℕ) (Δ : ℕ → ℂ), 1 ≤ q →
      (umouReducedResidues q).sum
          (fun a => Complex.normSq (umouReducedClassFourierError q Δ a)) ≤
        (q : ℝ) * (umouReducedResidues q).sum (fun b => Complex.normSq (Δ b))) ∧
     (∀ β : ℝ,
      ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) - 1‖ ≤ 2 * Real.pi * |β|) ∧
     (∀ n : ℕ, 1 ≤ n →
      (1 / ((4 * n + 1 : ℕ) : ℂ)) *
        (Finset.range (4 * n + 1)).sum (fun r =>
          (umouArchimedeanWavePacket n r) ^ 2 *
            umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))) =
        (((2 * n - 1 : ℕ) : ℂ)))) ∧
    (∀ {ι : Type*}
      (F_spec : ℕ → Finset ι) (lam1_p0 W_base : ℕ → ι → ℝ) (C2 C4 : ℝ)
      (M_maj : ℕ → Finset ℕ) (P : ℕ) (P_cut : ℕ → ℕ) (S_r : Finset ℕ) (epsSign : ℤ)
      (I_siegel : ℕ → ℝ) (nuCubic thetaTWF epsAP1D etaArchWin etaTail epsMinor : ℝ),
      UmouBridge2Stage3Pure1DAPPrimeCore F_spec lam1_p0 W_base C2 C4
        M_maj P P_cut S_r epsSign I_siegel nuCubic thetaTWF epsAP1D etaArchWin etaTail epsMinor →
      etaArchWin + etaTail ≤ (1 / 1000 : ℝ) →
      (epsAP1D + epsMinor ≤ (383 / 10000 : ℝ) →
        ∀ n : ℕ, 2 ≤ n →
          (2 * n < 10000 ∨ ¬ umouInCriticalSiegelProgression n S_r epsSign) →
          0 < umouR2 n ∧ UmouStrongGoldbachAt n) ∧
      (∀ β₁ : ℝ, β₁ ≤ (7 / 8 : ℝ) →
        (∀ n : ℕ, 10000 ≤ 2 * n → I_siegel n ≤ (((2 * n : ℕ) : ℝ)) ^ (2 * β₁ - 2)) →
        epsAP1D + epsMinor ≤ (138 / 1000 : ℝ) →
        (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture)) ∧
    ((∀ n : ℕ, 1 ≤ n → (315 / 256 : ℝ) ≤ umouInfiniteSingularSeries n) ∧
     umouPintzAlthoferEnvelope (2 / 3 : ℝ) = (7 / 12 : ℝ) ∧
     umouShortIntervalGoldbachExp umouChenGuptaLiSlope = (4 / 49 : ℝ) ∧
     (∀ N : ℕ, N ≤ 70 → umouDoubledSquareExceptionalRootCount N = 0)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro q Δ hq
    rcases umou_mod_q_reduced_class_parseval q Δ hq with ⟨h_le, h_eq⟩
    linarith
  · exact fun β => (umou_bridge2_stage3_discrete_abel_partial_summation_and_arc_shift.2.1 β).2
  · exact fun n hn => (umou_bridge2_stage3_archimedean_convolution_and_window_truncation.2.1 n hn).2
  · intro ι F_spec lam1_p0 W_base C2 C4 M_maj P P_cut S_r epsSign I_siegel
      nuCubic thetaTWF epsAP1D etaArchWin etaTail epsMinor AP h_eta
    have h4 :=
      umou_bridge2_three_stage_pure_ap_discrepancy_closure
        F_spec lam1_p0 W_base C2 C4 M_maj P P_cut S_r epsSign I_siegel
        nuCubic thetaTWF epsAP1D etaArchWin etaTail epsMinor AP
    exact ⟨h4.2.2.1 h_eta, h4.2.2.2 h_eta⟩
  · have h_s4 := umou_30modules_complete_goldbach_reduction_grand_synthesis
    exact ⟨fun n hn => (umou_infinite_singular_series_summable_and_ge n hn).2.2.2.1,
           h_s4.2.1.2.1.2,
           umou_short_interval_goldbach_4_49_benchmarks.2.1.2.2.1,
           h_s4.2.2.1⟩

end Goldbach.UmouBridge2Stage3ExplicitArchimedeanAndSWReduction
