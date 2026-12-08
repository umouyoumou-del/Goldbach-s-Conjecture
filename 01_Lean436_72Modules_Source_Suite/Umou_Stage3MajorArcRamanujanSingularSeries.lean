module

public import Umou_Stage3LockASpectralAndIrreducibleCore
public import Mathlib.Data.Nat.Totient

@[expose] public section

namespace Goldbach.UmouStage3MajorArcRamanujanSingularSeries

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouConditionalGoldbachSynthesis
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouParityWallPhase1Audit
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

/-!
# Module 42: Stage 3 Major-Arc Denominator-`q` Farey Grouping, Kluyver-Ramanujan Closed Formula, Parity Dichotomy, and Singular Series Lower Bound
-/

/-- Reduced residue system `{0 ≤ a < q | gcd(a, q) = 1}` modulo `q`. -/
def umouReducedResidues (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun a => Nat.Coprime a q)

theorem umou_reduced_residues_card_eq_totient (q : ℕ) :
    (umouReducedResidues q).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [umouReducedResidues, Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]

/-- Structured discrete Farey major-arc union `⋃_{q ∈ Q_set} ⋃_{a ∈ (ℤ/qℤ)^×} Arc(q, a)`. -/
def umouFareyMajorArcSet (Q_set : Finset ℕ) (Arc : ℕ → ℕ → Finset ℕ) : Finset ℕ :=
  Q_set.biUnion (fun q => (umouReducedResidues q).biUnion (fun a => Arc q a))

/-- Theorem 42.1 (`umou_concrete_major_arc_denominator_q_grouping`):
    Unconditional denominator-`q` and reduced-numerator-`a` disjoint Farey grouping of the
    constructive discrete circle major-arc integral `umouConcreteMajorArc`. -/
theorem umou_concrete_major_arc_denominator_q_grouping
    (Q_set : Finset ℕ) (Arc : ℕ → ℕ → Finset ℕ) (n : ℕ)
    (h_sub : ∀ q ∈ Q_set, ∀ a ∈ umouReducedResidues q, Arc q a ⊆ Finset.range (4 * n + 1))
    (h_disj : ∀ q1 ∈ Q_set, ∀ a1 ∈ umouReducedResidues q1,
              ∀ q2 ∈ Q_set, ∀ a2 ∈ umouReducedResidues q2,
              (q1, a1) ≠ (q2, a2) → Disjoint (Arc q1 a1) (Arc q2 a2)) :
    umouFareyMajorArcSet Q_set Arc ⊆ Finset.range (4 * n + 1) ∧
    umouConcreteMajorArc (fun _ => umouFareyMajorArcSet Q_set Arc) n =
      Q_set.sum (fun q =>
        (umouReducedResidues q).sum (fun a =>
          (Arc q a).sum (umouDiscreteCircleIntegrand n))) ∧
    umouFullChebyshevPairSum n =
      Q_set.sum (fun q =>
        (umouReducedResidues q).sum (fun a =>
          (Arc q a).sum (umouDiscreteCircleIntegrand n))) +
      umouConcreteMinorArc (fun _ => umouFareyMajorArcSet Q_set Arc) n := by
  have h_maj_sub : umouFareyMajorArcSet Q_set Arc ⊆ Finset.range (4 * n + 1) := by
    intro r hr
    unfold umouFareyMajorArcSet at hr
    rw [Finset.mem_biUnion] at hr
    rcases hr with ⟨q, hq, hr_q⟩
    rw [Finset.mem_biUnion] at hr_q
    rcases hr_q with ⟨a, ha, hr_qa⟩
    exact h_sub q hq a ha hr_qa
  have h_outer_disj :
      (Q_set : Set ℕ).PairwiseDisjoint
        (fun q => (umouReducedResidues q).biUnion (fun a => Arc q a)) := by
    intro q1 hq1 q2 hq2 hq_ne
    rw [Finset.mem_coe] at hq1 hq2
    apply Finset.disjoint_left.mpr
    intro r hr1 hr2
    rw [Finset.mem_biUnion] at hr1 hr2
    rcases hr1 with ⟨a1, ha1, hr_a1⟩
    rcases hr2 with ⟨a2, ha2, hr_a2⟩
    have h_pair_ne : (q1, a1) ≠ (q2, a2) := by
      intro h_eq
      exact hq_ne (Prod.mk.inj h_eq).1
    exact Finset.disjoint_left.mp (h_disj q1 hq1 a1 ha1 q2 hq2 a2 ha2 h_pair_ne) hr_a1 hr_a2
  have h_maj_eq :
      umouConcreteMajorArc (fun _ => umouFareyMajorArcSet Q_set Arc) n =
        Q_set.sum (fun q =>
          (umouReducedResidues q).sum (fun a =>
            (Arc q a).sum (umouDiscreteCircleIntegrand n))) := by
    unfold umouConcreteMajorArc umouFareyMajorArcSet
    rw [Finset.sum_biUnion h_outer_disj]
    apply Finset.sum_congr rfl
    intro q hq
    have h_inner_disj :
        (umouReducedResidues q : Set ℕ).PairwiseDisjoint (fun a => Arc q a) := by
      intro a1 ha1 a2 ha2 ha_ne
      rw [Finset.mem_coe] at ha1 ha2
      have h_pair_ne : (q, a1) ≠ (q, a2) := by
        intro h_eq
        exact ha_ne (Prod.mk.inj h_eq).2
      exact h_disj q hq a1 ha1 q hq a2 ha2 h_pair_ne
    rw [Finset.sum_biUnion h_inner_disj]
  have h_split :=
    (umou_concrete_circle_arc_split_unconditional
      (fun _ => umouFareyMajorArcSet Q_set Arc) n h_maj_sub).2
  rw [h_maj_eq] at h_split
  exact ⟨h_maj_sub, h_maj_eq, h_split⟩

/-! ## Section 2: Kluyver-Ramanujan Closed Formula and Even/Odd Parity Interference Dichotomy -/

/-- Complex Fourier Ramanujan sum `c_q(m) = ∑_{a ∈ (ℤ/qℤ)^×} exp(-2π i a m / q)`. -/
noncomputable def umouRamanujanComplex (q : ℕ) (m : ℤ) : ℂ :=
  (umouReducedResidues q).sum (fun a => umouCircleChar q (-((a : ℤ) * m)))

/-- Computable integer Kluyver divisor formula `c_q(m) = ∑_{d ∣ gcd(q, m)} d · μ(q / d)`. -/
def umouRamanujanInt (q m : ℕ) : ℤ :=
  ((Nat.gcd q m).divisors).sum (fun d => (d : ℤ) * ArithmeticFunction.moebius (q / d))

/-- Auxiliary Möbius divisor indicator over `ℂ` derived from Module 37's Theorem 37.1. -/
theorem umou_moebius_divisor_indicator_complex (g : ℕ) (hg : 1 ≤ g) :
    (g.divisors).sum (fun e => (ArithmeticFunction.moebius e : ℂ)) =
      if g = 1 then 1 else 0 := by
  by_cases hg1 : g = 1
  · subst hg1
    simp [Nat.divisors_one]
  · simp only [hg1, ↓reduceIte]
    have hg2 : 2 ≤ g := by omega
    have h_zero_int : umouTruncMoebiusDivSum g g = 0 :=
      umou_truncated_moebius_low_window_annihilation.2.1 g g hg2 (le_refl g)
    unfold umouTruncMoebiusDivSum at h_zero_int
    have h_filt : (g.divisors).filter (fun d => d ≤ g) = g.divisors := by
      apply Finset.filter_eq_self.mpr
      intro d hd
      exact Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1
    rw [h_filt] at h_zero_int
    have h_cast : (((g.divisors).sum (fun e => ArithmeticFunction.moebius e) : ℤ) : ℂ) = 0 := by
      rw [h_zero_int]
      simp
    simpa [Int.cast_sum] using h_cast

/-- Unconditional Fourier-arithmetic proof of Kluyver's identity `c_q^ℂ(m) = ∑_{d ∣ gcd(q,m)} d μ(q/d)`. -/
theorem umou_ramanujan_complex_eq_kluyver_int (q m : ℕ) (hq : 1 ≤ q) :
    umouRamanujanComplex q (m : ℤ) = (umouRamanujanInt q m : ℂ) := by
  have hq_pos : 0 < q := by omega
  have hq_ne0 : q ≠ 0 := by omega
  unfold umouRamanujanComplex umouReducedResidues
  rw [Finset.sum_filter]
  have h_ind :
      ∀ a ∈ Finset.range q,
        (if Nat.Coprime a q then umouCircleChar q (-((a : ℤ) * (m : ℤ))) else 0) =
          (q.divisors).sum (fun e =>
            if e ∣ a then
              (ArithmeticFunction.moebius e : ℂ) * umouCircleChar q (-((a : ℤ) * (m : ℤ)))
            else 0) := by
    intro a _ha
    set g : ℕ := Nat.gcd a q
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right a hq_pos
    have hg_ne0 : g ≠ 0 := by omega
    have h_div_eq : g.divisors = (q.divisors).filter (fun e => e ∣ a) := by
      ext e
      simp only [Nat.mem_divisors, Finset.mem_filter, hq_ne0, hg_ne0,
        ne_eq, not_false_eq_true, and_true]
      dsimp [g]
      rw [Nat.dvd_gcd_iff]
      tauto
    have h_mob := umou_moebius_divisor_indicator_complex g hg_pos
    have h_cop : Nat.Coprime a q ↔ g = 1 := Iff.rfl
    calc
      (if Nat.Coprime a q then umouCircleChar q (-((a : ℤ) * (m : ℤ))) else 0)
        = (if g = 1 then (1 : ℂ) else 0) * umouCircleChar q (-((a : ℤ) * (m : ℤ))) := by
          by_cases hc : g = 1
          · have hcop_true : Nat.Coprime a q := hc
            simp [hc, hcop_true]
          · have hcop_false : ¬ Nat.Coprime a q := hc
            simp [hc, hcop_false]
      _ = ((g.divisors).sum (fun e => (ArithmeticFunction.moebius e : ℂ))) *
            umouCircleChar q (-((a : ℤ) * (m : ℤ))) := by rw [h_mob]
      _ = (g.divisors).sum (fun e =>
            (ArithmeticFunction.moebius e : ℂ) * umouCircleChar q (-((a : ℤ) * (m : ℤ)))) := by
          rw [Finset.sum_mul]
      _ = (q.divisors).sum (fun e =>
            if e ∣ a then
              (ArithmeticFunction.moebius e : ℂ) * umouCircleChar q (-((a : ℤ) * (m : ℤ)))
            else 0) := by
          rw [h_div_eq, Finset.sum_filter]
  trans (Finset.range q).sum (fun a =>
    (q.divisors).sum (fun e =>
      if e ∣ a then
        (ArithmeticFunction.moebius e : ℂ) * umouCircleChar q (-((a : ℤ) * (m : ℤ)))
      else 0))
  · apply Finset.sum_congr rfl
    intro a ha
    exact h_ind a ha
  rw [Finset.sum_comm]
  have h_inner_eval :
      ∀ e ∈ q.divisors,
        (Finset.range q).sum (fun a =>
          if e ∣ a then
            (ArithmeticFunction.moebius e : ℂ) * umouCircleChar q (-((a : ℤ) * (m : ℤ)))
          else 0) =
        (ArithmeticFunction.moebius e : ℂ) *
          (if (q / e) ∣ m then ((q / e : ℕ) : ℂ) else 0) := by
    intro e he_mem
    have he_dvd : e ∣ q := (Nat.mem_divisors.mp he_mem).1
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hq_pos
    have he_ne0 : e ≠ 0 := ne_of_gt he_pos
    set d : ℕ := q / e
    have hed : e * d = q := Nat.mul_div_cancel' he_dvd
    have hd_pos : 0 < d := by
      by_contra hd0
      have h0 : d = 0 := Nat.eq_zero_of_not_pos hd0
      rw [h0, mul_zero] at hed
      exact hq_ne0 hed.symm
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    have h_img : (Finset.range d).image (fun j => e * j) = (Finset.range q).filter (fun a => e ∣ a) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨j, hj_lt, rfl⟩
        refine ⟨?_, dvd_mul_right e j⟩
        rw [← hed]
        exact Nat.mul_lt_mul_of_pos_left hj_lt he_pos
      · rintro ⟨ha_lt, ⟨j, rfl⟩⟩
        refine ⟨j, ?_, rfl⟩
        rw [← hed] at ha_lt
        exact (Nat.mul_lt_mul_left he_pos).mp ha_lt
    have h_inj : Set.InjOn (fun j : ℕ => e * j) ↑(Finset.range d) :=
      (mul_right_injective₀ he_ne0).injOn
    rw [← h_img, Finset.sum_image h_inj]
    have h_cancel_e :
        ∀ j : ℕ,
          umouCircleChar q (-(((e * j : ℕ) : ℤ) * (m : ℤ))) =
            umouCircleChar d ((j : ℤ) * (-((m % d : ℕ) : ℤ))) := by
      intro j
      have he_ne_c : (e : ℂ) ≠ 0 := by exact_mod_cast he_ne0
      have h_step1 :
          umouCircleChar q (-(((e * j : ℕ) : ℤ) * (m : ℤ))) =
            umouCircleChar d (-((j : ℤ) * (m : ℤ))) := by
        unfold umouCircleChar
        rw [← hed]
        congr 1
        push_cast
        field_simp [he_ne_c]
      rw [h_step1]
      have h_div_mod : (m : ℤ) = ((m % d : ℕ) : ℤ) + ((m / d : ℕ) : ℤ) * (d : ℤ) := by
        conv_lhs => rw [← Nat.mod_add_div m d]
        simp only [Nat.cast_add, Nat.cast_mul]
        ring
      have h_shift :
          -((j : ℤ) * (m : ℤ)) =
            (j : ℤ) * (-((m % d : ℕ) : ℤ)) + (-((j : ℤ) * ((m / d : ℕ) : ℤ))) * (d : ℤ) := by
        rw [h_div_mod]
        ring
      rw [h_shift]
      exact umouCircleChar_add_mul_mod d hd_pos
        ((j : ℤ) * (-((m % d : ℕ) : ℤ))) (-((j : ℤ) * ((m / d : ℕ) : ℤ)))
    trans (Finset.range d).sum (fun j => umouCircleChar d ((j : ℤ) * (-((m % d : ℕ) : ℤ))))
    · apply Finset.sum_congr rfl
      intro j _hj
      exact h_cancel_e j
    have h_mod_lt : m % d < d := Nat.mod_lt m hd_pos
    have h_abs_lt : |-((m % d : ℕ) : ℤ)| < (d : ℤ) := by
      rw [abs_neg]
      have h_nonneg : (0 : ℤ) ≤ ((m % d : ℕ) : ℤ) := by positivity
      rw [abs_of_nonneg h_nonneg]
      exact_mod_cast h_mod_lt
    rw [umou_circle_char_orthogonality d (-((m % d : ℕ) : ℤ)) hd_pos h_abs_lt]
    by_cases h_dvd_m : d ∣ m
    · have h_mod0 : m % d = 0 := Nat.mod_eq_zero_of_dvd h_dvd_m
      simp [h_dvd_m, h_mod0]
    · have h_mod_ne0 : m % d ≠ 0 := fun h0 => h_dvd_m (Nat.dvd_of_mod_eq_zero h0)
      have h_cast_ne0 : ((m % d : ℕ) : ℤ) ≠ 0 := by exact_mod_cast h_mod_ne0
      have h_neg_ne0 : -((m % d : ℕ) : ℤ) ≠ 0 := neg_ne_zero.mpr h_cast_ne0
      simp only [h_dvd_m, h_neg_ne0, ↓reduceIte]
  trans (q.divisors).sum (fun e =>
    (ArithmeticFunction.moebius e : ℂ) *
      (if (q / e) ∣ m then ((q / e : ℕ) : ℂ) else 0))
  · apply Finset.sum_congr rfl
    intro e he
    exact h_inner_eval e he
  let F : ℕ → ℕ → ℂ := fun e d =>
    (ArithmeticFunction.moebius e : ℂ) * (if d ∣ m then (d : ℂ) else 0)
  change (q.divisors).sum (fun e => F e (q / e)) = (umouRamanujanInt q m : ℂ)
  rw [← Nat.sum_divisorsAntidiagonal F, Nat.sum_divisorsAntidiagonal' F]
  dsimp [F]
  have hgcd_pos : 0 < Nat.gcd q m := Nat.gcd_pos_of_pos_left m hq_pos
  have hgcd_ne0 : Nat.gcd q m ≠ 0 := ne_of_gt hgcd_pos
  have h_gcd_div : (Nat.gcd q m).divisors = (q.divisors).filter (fun d => d ∣ m) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, hq_ne0, hgcd_ne0,
      ne_eq, not_false_eq_true, and_true]
  unfold umouRamanujanInt
  rw [Int.cast_sum, h_gcd_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _hd
  by_cases hdm : d ∣ m
  · simp [hdm, mul_comm]
  · simp [hdm]

/-- Theorem 42.2 (`umou_ramanujan_sum_kluyver_and_parity_dichotomy`):
    Unconditional Kluyver closed formula, classical values `c_q(1) = μ(q)` & `c_q(0) = φ(q)`,
    mod-2 even/odd Goldbach local interference dichotomy (`c_2(2n) = +1` vs. `c_2(2n+1) = -1`),
    and odd-prime closed evaluation `c_p(2n)`. -/
theorem umou_ramanujan_sum_kluyver_and_parity_dichotomy :
    (∀ q m : ℕ, 1 ≤ q →
      umouRamanujanComplex q (m : ℤ) = (umouRamanujanInt q m : ℂ) ∧
      (umouRamanujanComplex q (m : ℤ)).re = (umouRamanujanInt q m : ℝ) ∧
      (umouRamanujanComplex q (m : ℤ)).im = 0) ∧
    (∀ q : ℕ, 1 ≤ q →
      umouRamanujanInt q 1 = ArithmeticFunction.moebius q ∧
      umouRamanujanInt q 0 = (Nat.totient q : ℤ)) ∧
    (∀ n : ℕ,
      umouRamanujanInt 2 (2 * n) = 1 ∧
      umouRamanujanInt 2 (2 * n + 1) = -1) ∧
    (∀ p n : ℕ, Nat.Prime p → 3 ≤ p →
      umouRamanujanInt p (2 * n) = if p ∣ n then (p : ℤ) - 1 else -1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q m hq
    have h_eq := umou_ramanujan_complex_eq_kluyver_int q m hq
    refine ⟨h_eq, ?_, ?_⟩
    · rw [h_eq]
      exact Complex.intCast_re (umouRamanujanInt q m)
    · rw [h_eq]
      exact Complex.intCast_im (umouRamanujanInt q m)
  · intro q hq
    constructor
    · unfold umouRamanujanInt
      rw [Nat.gcd_one_right, Nat.divisors_one, Finset.sum_singleton, Nat.div_one]; simp
    · have h_kl := umou_ramanujan_complex_eq_kluyver_int q 0 hq
      have h_c0 : umouRamanujanComplex q 0 = (Nat.totient q : ℂ) := by
        unfold umouRamanujanComplex
        simp only [mul_zero, neg_zero, umouCircleChar_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
          umou_reduced_residues_card_eq_totient]
      simp only [Nat.cast_zero] at h_kl
      rw [h_c0] at h_kl
      exact_mod_cast h_kl.symm
  · intro n
    constructor
    · unfold umouRamanujanInt
      have h_gcd : Nat.gcd 2 (2 * n) = 2 := Nat.gcd_eq_left (dvd_mul_right 2 n)
      rw [h_gcd]
      have h_p2 : Nat.Prime 2 := Nat.prime_two
      rw [h_p2.divisors, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      simp only [Nat.div_one, Nat.div_self (by decide : 0 < 2)]
      rw [ArithmeticFunction.moebius_apply_prime h_p2, ArithmeticFunction.moebius_apply_one]
      norm_num
    · unfold umouRamanujanInt
      have h_cop : Nat.Coprime 2 (2 * n + 1) := by
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      change ((Nat.gcd 2 (2 * n + 1)).divisors).sum _ = -1
      rw [h_cop, Nat.divisors_one, Finset.sum_singleton, Nat.div_one,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two]
      norm_num
  · intro p n hp hp3
    have h_not_dvd2 : ¬ (p ∣ 2) := by
      intro hd2
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd2
      omega
    have h_cop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr h_not_dvd2
    by_cases hpn : p ∣ n
    · simp only [hpn, ↓reduceIte]
      have h_dvd_2n : p ∣ 2 * n := dvd_mul_of_dvd_right hpn 2
      unfold umouRamanujanInt
      rw [Nat.gcd_eq_left h_dvd_2n, hp.divisors, Finset.sum_pair hp.one_lt.ne]
      rw [Nat.div_one, Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_prime hp,
        ArithmeticFunction.moebius_apply_one]
      ring
    · simp only [hpn, ↓reduceIte]
      have h_not_dvd_2n : ¬ (p ∣ 2 * n) := fun hd => hpn (h_cop2.dvd_of_dvd_mul_left hd)
      have h_cop_2n : Nat.Coprime p (2 * n) := hp.coprime_iff_not_dvd.mpr h_not_dvd_2n
      unfold umouRamanujanInt
      change ((Nat.gcd p (2 * n)).divisors).sum _ = -1
      rw [h_cop_2n, Nat.divisors_one, Finset.sum_singleton, Nat.div_one,
        ArithmeticFunction.moebius_apply_prime hp]
      norm_num

/-! ## Section 3: Singular Series Extraction and Uniform Euler-Product Lower Bound `> 315 / 256` -/

/-- Truncated Ramanujan singular series `∑_{q ∈ Q_set} (μ(q)^2 / φ(q)^2) c_q(N)`. -/
noncomputable def umouTruncSingularSeries (Q_set : Finset ℕ) (N : ℕ) : ℝ :=
  Q_set.sum (fun q =>
    (((ArithmeticFunction.moebius q : ℝ) ^ 2) / ((Nat.totient q : ℝ) ^ 2)) *
      (umouRamanujanInt q N : ℝ))

/-- Prime-truncated Euler-product Goldbach singular series `∏_{p ≤ P, p prime} (1 + (μ(p)^2 / φ(p)^2) c_p(2n))`. -/
noncomputable def umouEulerSingularSeries (P n : ℕ) : ℝ :=
  ((Finset.Icc 2 P).filter Nat.Prime).prod (fun p =>
    1 + (((ArithmeticFunction.moebius p : ℝ) ^ 2) / ((Nat.totient p : ℝ) ^ 2)) *
      (umouRamanujanInt p (2 * n) : ℝ))

/-- Baseline twin-prime local Euler factor (`2` at `p = 2`, `1 - 1/(p - 1)^2` at odd `p ≥ 3`). -/
noncomputable def umouTwinPrimeBaseFactor (p : ℕ) : ℝ :=
  if p = 2 then 2 else 1 - 1 / (((p - 1 : ℕ) : ℝ) ^ 2)

theorem umou_euler_factor_ge_twin_prime_base (p n : ℕ) (hp : Nat.Prime p) :
    0 < umouTwinPrimeBaseFactor p ∧
    umouTwinPrimeBaseFactor p ≤
      1 + (((ArithmeticFunction.moebius p : ℝ) ^ 2) / ((Nat.totient p : ℝ) ^ 2)) *
        (umouRamanujanInt p (2 * n) : ℝ) := by
  by_cases hp2 : p = 2
  · subst hp2
    unfold umouTwinPrimeBaseFactor
    simp only [↓reduceIte]
    have hc2 : umouRamanujanInt 2 (2 * n) = 1 :=
      (umou_ramanujan_sum_kluyver_and_parity_dichotomy.2.2.1 n).1
    have htot2 : Nat.totient 2 = 1 := Nat.totient_prime Nat.prime_two
    rw [hc2, htot2, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    norm_num
  · have hp_ge2 : 2 ≤ p := hp.two_le
    have hp3 : 3 ≤ p := by omega
    unfold umouTwinPrimeBaseFactor
    simp only [hp2, ↓reduceIte]
    have hpm1_ge2 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
      have h_nat : 2 ≤ p - 1 := by omega
      exact_mod_cast h_nat
    have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by linarith
    have hpm1_sq_gt1 : (1 : ℝ) < ((p - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h_base_pos : 0 < 1 - 1 / (((p - 1 : ℕ) : ℝ) ^ 2) := by
      have h_div_lt1 : 1 / (((p - 1 : ℕ) : ℝ) ^ 2) < 1 := by
        rw [div_lt_one (by positivity)]
        exact hpm1_sq_gt1
      linarith
    refine ⟨h_base_pos, ?_⟩
    have hc_p := umou_ramanujan_sum_kluyver_and_parity_dichotomy.2.2.2 p n hp hp3
    rw [hc_p, Nat.totient_prime hp, ArithmeticFunction.moebius_apply_prime hp]
    by_cases hpn : p ∣ n
    · simp only [hpn, ↓reduceIte]
      have h_nonneg :
          0 ≤ (((-1 : ℤ) : ℝ) ^ 2 / (((p - 1 : ℕ) : ℝ) ^ 2)) * (((p : ℤ) - 1 : ℤ) : ℝ) := by
        have hp_int : (0 : ℝ) ≤ (((p : ℤ) - 1 : ℤ) : ℝ) := by
          push_cast
          have hp1_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
          linarith
        positivity
      have h_inv_nonneg : 0 ≤ 1 / (((p - 1 : ℕ) : ℝ) ^ 2) := by positivity
      linarith
    · simp only [hpn, ↓reduceIte]
      push_cast
      linarith

theorem umou_twin_prime_base_prod_low (P : ℕ) (hP_lo : 7 ≤ P) (hP_hi : P ≤ 10) :
    ((Finset.Icc 2 P).filter Nat.Prime).prod umouTwinPrimeBaseFactor = (175 / 128 : ℝ) := by
  have h_set_eq : (Finset.Icc 2 P).filter Nat.Prime = ({2, 3, 5, 7} : Finset ℕ) := by
    rcases (by omega : P = 7 ∨ P = 8 ∨ P = 9 ∨ P = 10) with rfl | rfl | rfl | rfl <;> decide
  rw [h_set_eq]
  rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5, 7} : Finset ℕ))]
  rw [Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7} : Finset ℕ))]
  rw [Finset.prod_insert (by decide : (5 : ℕ) ∉ ({7} : Finset ℕ))]
  rw [Finset.prod_singleton]
  dsimp [umouTwinPrimeBaseFactor]
  norm_num

theorem umou_twin_prime_base_prod_telescoping (k : ℕ) :
    (175 / 128 : ℝ) * ((9 * ((k + 10 : ℕ) : ℝ)) / (10 * ((k + 9 : ℕ) : ℝ))) ≤
      ((Finset.Icc 2 (k + 10)).filter Nat.Prime).prod umouTwinPrimeBaseFactor := by
  induction k with
  | zero =>
    have h10 := umou_twin_prime_base_prod_low 10 (by omega) (by omega)
    rw [h10]
    norm_num
  | succ k ih =>
    have h_icc_split :
        Finset.Icc 2 (k + 1 + 10) = insert (k + 1 + 10) (Finset.Icc 2 (k + 10)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h_not_mem : (k + 1 + 10) ∉ (Finset.Icc 2 (k + 10)).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [h_icc_split, Finset.filter_insert]
    by_cases hp : Nat.Prime (k + 1 + 10)
    · simp only [hp, ↓reduceIte]
      rw [Finset.prod_insert h_not_mem]
      have h_fac_eq :
          umouTwinPrimeBaseFactor (k + 1 + 10) =
            1 - 1 / ((((k + 10 : ℕ) : ℝ)) ^ 2) := by
        unfold umouTwinPrimeBaseFactor
        have h_ne2 : k + 1 + 10 ≠ 2 := by omega
        have h_sub1 : k + 1 + 10 - 1 = k + 10 := by omega
        simp [h_ne2, h_sub1]
      rw [h_fac_eq]
      set m : ℝ := ((k + 10 : ℕ) : ℝ)
      have hm_ge10 : (10 : ℝ) ≤ m := by
        dsimp [m]
        exact_mod_cast (by omega : 10 ≤ k + 10)
      have hm_pos : 0 < m := by linarith
      have hm1_eq : ((k + 9 : ℕ) : ℝ) = m - 1 := by
        dsimp [m]
        push_cast
        ring
      have hm_succ_eq : ((k + 1 + 10 : ℕ) : ℝ) = m + 1 := by
        dsimp [m]
        push_cast
        ring
      have h_fac_pos : 0 ≤ 1 - 1 / (m ^ 2) := by
        have h1 : 1 / (m ^ 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith
        linarith
      have h_mul := mul_le_mul_of_nonneg_left ih h_fac_pos
      have h_tele :
          (1 - 1 / (m ^ 2)) * ((175 / 128 : ℝ) * ((9 * m) / (10 * (m - 1)))) =
            (175 / 128 : ℝ) * ((9 * (m + 1)) / (10 * m)) := by
        have hm_ne : m ≠ 0 := ne_of_gt hm_pos
        have hm1_ne : m - 1 ≠ 0 := by linarith
        field_simp [hm_ne, hm1_ne]
        ring
      rw [hm1_eq] at h_mul
      rw [hm_succ_eq]
      linarith
    · simp only [hp, ↓reduceIte]
      set m : ℝ := ((k + 10 : ℕ) : ℝ)
      have hm_ge10 : (10 : ℝ) ≤ m := by
        dsimp [m]
        exact_mod_cast (by omega : 10 ≤ k + 10)
      have hm_pos : 0 < m := by linarith
      have hm1_pos : 0 < m - 1 := by linarith
      have hm1_eq : ((k + 9 : ℕ) : ℝ) = m - 1 := by
        dsimp [m]
        push_cast
        ring
      have hm_succ_eq : ((k + 1 + 10 : ℕ) : ℝ) = m + 1 := by
        dsimp [m]
        push_cast
        ring
      have h_step_down :
          (175 / 128 : ℝ) * ((9 * (m + 1)) / (10 * m)) ≤
            (175 / 128 : ℝ) * ((9 * m) / (10 * (m - 1))) := by
        have h_frac : (9 * (m + 1)) / (10 * m) ≤ (9 * m) / (10 * (m - 1)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        nlinarith
      rw [hm_succ_eq]
      rw [hm1_eq] at ih
      exact le_trans h_step_down ih

/-- Theorem 42.3 (`umou_major_arc_singular_series_extraction_and_euler_lower_bound`):
    (1) Exact collapse of local Farey arc main terms into `umouTruncSingularSeries Q_set (2 * n) * I_arch n`;
    (2) Uniform Euler-product singular series lower bound `(315 / 256 : ℝ) < umouEulerSingularSeries P n`
        for ALL `7 ≤ P` and ALL `n : ℕ` (with `1 < 315 / 256` and `S_net(10000/6123) < 315 / 256`). -/
theorem umou_major_arc_singular_series_extraction_and_euler_lower_bound :
    (∀ (Q_set : Finset ℕ) (LocalArc E_err : ℕ → ℕ → ℕ → ℝ) (I_arch : ℕ → ℝ) (n : ℕ),
      (∀ q ∈ Q_set, 1 ≤ q) →
      (∀ q ∈ Q_set, ∀ a ∈ umouReducedResidues q,
        LocalArc q a n =
          (((ArithmeticFunction.moebius q : ℝ) ^ 2) / ((Nat.totient q : ℝ) ^ 2)) *
            (umouCircleChar q (-((a : ℤ) * (2 * n : ℤ)))).re * I_arch n +
          E_err q a n) →
      Q_set.sum (fun q => (umouReducedResidues q).sum (fun a => LocalArc q a n)) =
        umouTruncSingularSeries Q_set (2 * n) * I_arch n +
        Q_set.sum (fun q => (umouReducedResidues q).sum (fun a => E_err q a n))) ∧
    ((1 : ℝ) < (315 / 256 : ℝ) ∧
     umouNetGoldbachSurplus (10000 / 6123 : ℝ) < (315 / 256 : ℝ)) ∧
    (∀ P n : ℕ, 7 ≤ P → (315 / 256 : ℝ) < umouEulerSingularSeries P n) := by
  refine ⟨?_, ⟨by norm_num, ?_⟩, ?_⟩
  · intro Q_set LocalArc E_err I_arch n hQ_pos h_local
    trans Q_set.sum (fun q =>
      (((ArithmeticFunction.moebius q : ℝ) ^ 2) / ((Nat.totient q : ℝ) ^ 2)) *
        (umouRamanujanInt q (2 * n) : ℝ) * I_arch n +
      (umouReducedResidues q).sum (fun a => E_err q a n))
    · apply Finset.sum_congr rfl
      intro q hq
      have hq1 : 1 ≤ q := hQ_pos q hq
      trans (umouReducedResidues q).sum (fun a =>
        (((ArithmeticFunction.moebius q : ℝ) ^ 2) / ((Nat.totient q : ℝ) ^ 2)) *
          (umouCircleChar q (-((a : ℤ) * (2 * n : ℤ)))).re * I_arch n +
        E_err q a n)
      · apply Finset.sum_congr rfl
        intro a ha
        exact h_local q hq a ha
      rw [Finset.sum_add_distrib]
      congr 1
      have h_pull :
          (umouReducedResidues q).sum (fun a =>
            (((ArithmeticFunction.moebius q : ℝ) ^ 2) / ((Nat.totient q : ℝ) ^ 2)) *
              (umouCircleChar q (-((a : ℤ) * (2 * n : ℤ)))).re * I_arch n) =
          (((ArithmeticFunction.moebius q : ℝ) ^ 2) / ((Nat.totient q : ℝ) ^ 2)) *
            ((umouReducedResidues q).sum (fun a =>
              (umouCircleChar q (-((a : ℤ) * (2 * n : ℤ)))).re)) * I_arch n := by
        have h1 :
            (umouReducedResidues q).sum (fun a =>
              (((ArithmeticFunction.moebius q : ℝ) ^ 2) / ((Nat.totient q : ℝ) ^ 2)) *
                (umouCircleChar q (-((a : ℤ) * (2 * n : ℤ)))).re * I_arch n) =
            ((umouReducedResidues q).sum (fun a =>
              (((ArithmeticFunction.moebius q : ℝ) ^ 2) / ((Nat.totient q : ℝ) ^ 2)) *
                (umouCircleChar q (-((a : ℤ) * (2 * n : ℤ)))).re)) * I_arch n := by
          rw [← Finset.sum_mul]
        rw [h1, ← Finset.mul_sum]
      rw [h_pull]
      have h_re :
          (umouReducedResidues q).sum (fun a =>
            (umouCircleChar q (-((a : ℤ) * (2 * n : ℤ)))).re) =
          (umouRamanujanComplex q ((2 * n : ℕ) : ℤ)).re := by
        unfold umouRamanujanComplex
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl
        intro a _ha
        push_cast
        rfl
      rw [h_re, (umou_ramanujan_sum_kluyver_and_parity_dichotomy.1 q (2 * n) hq1).2.1]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      rfl
  · dsimp [umouNetGoldbachSurplus, umouNarrowStripPenalty]
    norm_num
  · intro P n hP7
    have h_prod_mono :
        ∀ (S : Finset ℕ) (f g : ℕ → ℝ),
          (∀ x ∈ S, 0 ≤ f x) → (∀ x ∈ S, f x ≤ g x) → S.prod f ≤ S.prod g := by
      intro S f g hf hfg
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        have hfx : 0 ≤ f x := hf x (Finset.mem_insert_self x s)
        have hfgx : f x ≤ g x := hfg x (Finset.mem_insert_self x s)
        have hgx : 0 ≤ g x := le_trans hfx hfgx
        have hs_nonneg : 0 ≤ s.prod f :=
          Finset.prod_nonneg (fun y hy => hf y (Finset.mem_insert_of_mem hy))
        have hs_le : s.prod f ≤ s.prod g :=
          ih (fun y hy => hf y (Finset.mem_insert_of_mem hy))
             (fun y hy => hfg y (Finset.mem_insert_of_mem hy))
        exact mul_le_mul hfgx hs_le hs_nonneg hgx
    have h_dom :
        ((Finset.Icc 2 P).filter Nat.Prime).prod umouTwinPrimeBaseFactor ≤
          umouEulerSingularSeries P n := by
      unfold umouEulerSingularSeries
      apply h_prod_mono
      · intro p hp
        exact le_of_lt (umou_euler_factor_ge_twin_prime_base p n (Finset.mem_filter.mp hp).2).1
      · intro p hp
        exact (umou_euler_factor_ge_twin_prime_base p n (Finset.mem_filter.mp hp).2).2
    by_cases hP10 : P ≤ 10
    · have h_low := umou_twin_prime_base_prod_low P hP7 hP10
      linarith
    · have hP11 : 11 ≤ P := by omega
      set k : ℕ := P - 10
      have hk_eq : k + 10 = P := by omega
      have h_tele := umou_twin_prime_base_prod_telescoping k
      rw [hk_eq] at h_tele
      have hm_pos : (0 : ℝ) < ((k + 9 : ℕ) : ℝ) := by positivity
      have h_gt_9_10 :
          (315 / 256 : ℝ) <
            (175 / 128 : ℝ) * ((9 * (P : ℝ)) / (10 * ((k + 9 : ℕ) : ℝ))) := by
        have hP_gt : ((k + 9 : ℕ) : ℝ) < (P : ℝ) := by
          have h_nat : k + 9 < P := by omega
          exact_mod_cast h_nat
        have h_frac : (9 / 10 : ℝ) < (9 * (P : ℝ)) / (10 * ((k + 9 : ℕ) : ℝ)) := by
          rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 10) (by positivity)]
          linarith
        nlinarith
      exact lt_of_lt_of_le h_gt_9_10 (le_trans h_tele h_dom)

/-! ## Section 4: Refined Bridge II (Ramanujan Singular Series + Effective Siegel-Walfisz) & 42-Module Master Synthesis -/

/-- Refined Stage 3 Analytic Core replacing the monolithic major-arc Bridge II with the
    transparent Ramanujan singular-series main term + explicit cumulative Siegel-Walfisz modulus error `E_sw`. -/
structure UmouStage3RamanujanRefinedCore
    (Q_set : ℕ → Finset ℕ)
    (Arc : ℕ → ℕ → ℕ → Finset ℕ)
    (I_arch : ℕ → ℝ)
    (E_sw : ℕ → ℕ → ℕ → ℝ)
    (N_start : ℕ)
    (etaDual thetaGoldbach epsSW epsMinor epsPrimePowBudget : ℝ) : Prop where
  h_q_pos :
    ∀ n : ℕ, N_start ≤ 2 * n → ∀ q ∈ Q_set n, 1 ≤ q
  h_arc_sub :
    ∀ n : ℕ, N_start ≤ 2 * n →
      ∀ q ∈ Q_set n, ∀ a ∈ umouReducedResidues q, Arc n q a ⊆ Finset.range (4 * n + 1)
  h_arc_disj :
    ∀ n : ℕ, N_start ≤ 2 * n →
      ∀ q1 ∈ Q_set n, ∀ a1 ∈ umouReducedResidues q1,
      ∀ q2 ∈ Q_set n, ∀ a2 ∈ umouReducedResidues q2,
      (q1, a1) ≠ (q2, a2) → Disjoint (Arc n q1 a1) (Arc n q2 a2)
  h_local_arc_decomp :
    ∀ n : ℕ, N_start ≤ 2 * n →
      ∀ q ∈ Q_set n, ∀ a ∈ umouReducedResidues q,
        (Arc n q a).sum (umouDiscreteCircleIntegrand n) =
          (((ArithmeticFunction.moebius q : ℝ) ^ 2) / ((Nat.totient q : ℝ) ^ 2)) *
            (umouCircleChar q (-((a : ℤ) * (2 * n : ℤ)))).re * I_arch n +
          E_sw n q a
  h_bridge1_lock_a_reciprocity :
    etaDual ≤ (umouStage3MaxDualOvershoot50Shells : ℝ)
  h_bridge1_sieve_transfer :
    umouPascadiLevelFromRP
      (umouHolderEffectiveRP (2 / 5) (2 / 5)
        ((1 / 10 : ℝ) + (1 / 10 : ℝ) *
          umouExceptionalMaassGammaK etaDual (umouStage3Fixed50ShellWidth : ℝ))) ≤ thetaGoldbach
  h_bridge2a_singular_series_arch :
    0 < umouNetGoldbachSurplus thetaGoldbach⁻¹ →
    ∀ n : ℕ, N_start ≤ 2 * n →
      (umouNetGoldbachSurplus thetaGoldbach⁻¹ + epsSW) * (2 * n : ℝ) ≤
        umouTruncSingularSeries (Q_set n) (2 * n) * I_arch n
  h_bridge2b_siegel_walfisz_error :
    ∀ n : ℕ, N_start ≤ 2 * n →
      (Q_set n).sum (fun q => (umouReducedResidues q).sum (fun a => |E_sw n q a|)) ≤
        epsSW * (2 * n : ℝ)
  h_bridge3_minor_arc :
    (∀ tau alpha : ℝ, 0 ≤ tau → tau ≤ 1 → 0 ≤ alpha → alpha ≤ (13 / 84 : ℝ) →
      2 + (250 / 91 : ℝ) * tau * umouPhase2ClosedEnvelope alpha ≤ (323 / 91 : ℝ)) →
    ∀ n : ℕ, N_start ≤ 2 * n →
      |umouConcreteMinorArc (fun m => umouFareyMajorArcSet (Q_set m) (Arc m)) n| ≤
        epsMinor * (2 * n : ℝ)
  h_minor_budget :
    epsMinor + epsPrimePowBudget < umouNetGoldbachSurplus thetaGoldbach⁻¹

/-- Theorem 42.4a (`umou_ramanujan_refined_core_implies_irreducible_core`):
    The Ramanujan-refined Bridge II unconditionally implies Module 41's `UmouStage3IrreducibleAnalyticCore`. -/
theorem umou_ramanujan_refined_core_implies_irreducible_core
    (Q_set : ℕ → Finset ℕ)
    (Arc : ℕ → ℕ → ℕ → Finset ℕ)
    (I_arch : ℕ → ℝ)
    (E_sw : ℕ → ℕ → ℕ → ℝ)
    (N_start : ℕ)
    (etaDual thetaGoldbach epsSW epsMinor epsPrimePowBudget : ℝ)
    (R : UmouStage3RamanujanRefinedCore Q_set Arc I_arch E_sw N_start
      etaDual thetaGoldbach epsSW epsMinor epsPrimePowBudget) :
    UmouStage3IrreducibleAnalyticCore
      (fun m => umouFareyMajorArcSet (Q_set m) (Arc m))
      N_start etaDual thetaGoldbach epsMinor epsPrimePowBudget := by
  refine
    { h_maj_subset := ?_
      h_bridge1_lock_a_reciprocity := R.h_bridge1_lock_a_reciprocity
      h_bridge1_sieve_transfer := R.h_bridge1_sieve_transfer
      h_bridge2_major_arc := ?_
      h_bridge3_minor_arc := R.h_bridge3_minor_arc
      h_minor_budget := R.h_minor_budget }
  · intro n hn
    exact (umou_concrete_major_arc_denominator_q_grouping
      (Q_set n) (Arc n) n (R.h_arc_sub n hn) (R.h_arc_disj n hn)).1
  · intro h_surplus n hn
    have h_grp :
        umouConcreteMajorArc (fun m => umouFareyMajorArcSet (Q_set m) (Arc m)) n =
          (Q_set n).sum (fun q =>
            (umouReducedResidues q).sum (fun a =>
              (Arc n q a).sum (umouDiscreteCircleIntegrand n))) :=
      (umou_concrete_major_arc_denominator_q_grouping
        (Q_set n) (Arc n) n (R.h_arc_sub n hn) (R.h_arc_disj n hn)).2.1
    have h_ext :=
      umou_major_arc_singular_series_extraction_and_euler_lower_bound.1
        (Q_set n) (fun q a m => (Arc m q a).sum (umouDiscreteCircleIntegrand m))
        (fun q a m => E_sw m q a) I_arch n (R.h_q_pos n hn) (R.h_local_arc_decomp n hn)
    have h_main := R.h_bridge2a_singular_series_arch h_surplus n hn
    have h_err_abs := R.h_bridge2b_siegel_walfisz_error n hn
    have h_err_lo :
        -((Q_set n).sum (fun q => (umouReducedResidues q).sum (fun a => |E_sw n q a|))) ≤
          (Q_set n).sum (fun q => (umouReducedResidues q).sum (fun a => E_sw n q a)) := by
      have h_abs_outer :
          |(Q_set n).sum (fun q => (umouReducedResidues q).sum (fun a => E_sw n q a))| ≤
            (Q_set n).sum (fun q => (umouReducedResidues q).sum (fun a => |E_sw n q a|)) := by
        calc
          |(Q_set n).sum (fun q => (umouReducedResidues q).sum (fun a => E_sw n q a))|
            ≤ (Q_set n).sum (fun q => |(umouReducedResidues q).sum (fun a => E_sw n q a)|) :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ (Q_set n).sum (fun q => (umouReducedResidues q).sum (fun a => |E_sw n q a|)) := by
              apply Finset.sum_le_sum
              intro q _hq
              exact Finset.abs_sum_le_sum_abs _ _
      exact (abs_le.mp h_abs_outer).1
    rw [h_grp, h_ext]
    linarith

/-- Theorem 42.4b (`umou_42module_stage3_ramanujan_singular_series_goldbach`):
    Master 42-Module Asymptotic Three-Bridge Synthesis (`2n ≥ 192^4 = 1358954496`) under the
    Ramanujan-refined Major-Arc Core (zero prime-power hypothesis, zero `h_arc_split`, zero finite certificate). -/
theorem umou_42module_stage3_ramanujan_singular_series_goldbach
    (Q_set : ℕ → Finset ℕ)
    (Arc : ℕ → ℕ → ℕ → Finset ℕ)
    (I_arch : ℕ → ℝ)
    (E_sw : ℕ → ℕ → ℕ → ℝ)
    (etaDual thetaGoldbach epsSW epsMinor : ℝ)
    (R : UmouStage3RamanujanRefinedCore Q_set Arc I_arch E_sw
      umouStage3PrimePowerAsymptoticCutoff etaDual thetaGoldbach epsSW epsMinor (1 / 6 : ℝ)) :
    ∀ n : ℕ, umouStage3PrimePowerAsymptoticCutoff ≤ 2 * n →
      0 < umouR2 n ∧ UmouStrongGoldbachAt n :=
  umou_41module_stage3_asymptotic_three_bridge_goldbach
    (fun m => umouFareyMajorArcSet (Q_set m) (Arc m))
    etaDual thetaGoldbach epsMinor
    (umou_ramanujan_refined_core_implies_irreducible_core
      Q_set Arc I_arch E_sw umouStage3PrimePowerAsymptoticCutoff
      etaDual thetaGoldbach epsSW epsMinor (1 / 6 : ℝ) R)

end Goldbach.UmouStage3MajorArcRamanujanSingularSeries
