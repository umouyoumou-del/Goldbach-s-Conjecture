module

public import Umou_Unified38ModulesCompleteGrandMasterSynthesis
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

/-!
# Module 39 (Bridge II Stage 2): Elementary Explicit Unconditional Decay of Truncated Singular-Series Tails, Infinite Singular Series `≥ 315 / 256`, and Truncation-Error Stripping (`Umou_Bridge2Stage2SingularSeriesTailConvergence.lean`)

This 39th formal module executes **Bridge II Stage 2** in Lean 4.36.0 (`autoImplicit = false`,
zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `maxRecDepth` overrides):
1. `umou_totient_inv_sq_tail_explicit_bound` (Theorem B2S2.1)
2. `umou_ramanujan_singular_series_tail_unconditional_bounds` (Theorem B2S2.2)
3. `umou_modulus_truncated_and_infinite_singular_series_theorems` (Theorem B2S2.3)
4. `umou_bridge2_stage2_strips_truncation_error_from_pdh_core` (Theorem B2S2.4)
5. `umou_39formal_modules_truncation_stripped_grand_master_synthesis` (Theorem B2S2.5)
-/

namespace Goldbach.UmouBridge2Stage2SingularSeriesTailConvergence

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouConditionalGoldbachSynthesis
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouLockAType2ReciprocityAudit
open Goldbach.UmouLockAQuarticReciprocityClosure
open Goldbach.UmouFlatShellKuznetsovSpectralDecomposition
open Goldbach.UmouExecutableFiniteCertificate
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

/-! ## Section 0: Reusable Real Product Monotonicity Helpers -/

theorem umou_real_prod_le_prod
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (hfg : ∀ x ∈ S, f x ≤ g x) :
    S.prod f ≤ S.prod g := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa hfga
    have hfs : 0 ≤ s.prod f :=
      Finset.prod_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hs_le : s.prod f ≤ s.prod g :=
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
         (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hfga hs_le hfs hga

theorem umou_real_one_le_prod
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ)
    (h1 : ∀ x ∈ S, 1 ≤ f x) :
    1 ≤ S.prod f := by
  have h_eq : (1 : ℝ) = S.prod (fun _ => (1 : ℝ)) := by simp
  rw [h_eq]
  exact umou_real_prod_le_prod S (fun _ => 1) f (fun _ _ => by norm_num) h1

theorem umou_real_prod_le_prod_of_subset_of_one_le
    {ι : Type*} [DecidableEq ι] {S T : Finset ι} (f : ι → ℝ)
    (hsub : S ⊆ T) (h1 : ∀ x ∈ T, 1 ≤ f x) :
    S.prod f ≤ T.prod f := by
  rw [← Finset.prod_sdiff hsub]
  have h_s_nn : 0 ≤ S.prod f :=
    Finset.prod_nonneg (fun x hx => le_trans (by norm_num) (h1 x (hsub hx)))
  have h_diff_ge1 : 1 ≤ (T \ S).prod f :=
    umou_real_one_le_prod (T \ S) f (fun x hx => h1 x (Finset.mem_sdiff.mp hx).1)
  nlinarith

/-! ## Section 1: Squarefree Prime-Product Bijection, Totient Convolution Dominance & `2352 / (125 R)` Tail -/

noncomputable def umouTotientConvPrefactor (p : ℕ) : ℝ :=
  if p = 2 then (8 / 5 : ℝ) else if p = 3 then (9 / 8 : ℝ) else 1

theorem umou_prod_primes_squarefree_and_primeFactors
    (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p) :
    0 < T.prod id ∧ Squarefree (T.prod id) ∧ (T.prod id).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨by simp, squarefree_one, Nat.primeFactors_one⟩
  | @insert q s hq_not ih =>
    have hq_pr : Nat.Prime q := hT q (Finset.mem_insert_self q s)
    have hs_pr : ∀ p ∈ s, Nat.Prime p := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    rcases ih hs_pr with ⟨hs_pos, hs_sq, hs_pf⟩
    rw [Finset.prod_insert hq_not]
    have hq_pos : 0 < q := hq_pr.pos
    have h_not_dvd : ¬ (q ∣ s.prod id) := by
      intro hdvd
      have h_mem_pf : q ∈ (s.prod id).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq_pr, hdvd, ne_of_gt hs_pos⟩
      rw [hs_pf] at h_mem_pf
      exact hq_not h_mem_pf
    have h_cop : Nat.Coprime q (s.prod id) := hq_pr.coprime_iff_not_dvd.mpr h_not_dvd
    have h_sq_mul : Squarefree (q * s.prod id) :=
      (Nat.squarefree_mul h_cop).mpr ⟨hq_pr.squarefree, hs_sq⟩
    have h_pf_mul : (q * s.prod id).primeFactors = insert q s := by
      rw [Nat.primeFactors_mul (ne_of_gt hq_pos) (ne_of_gt hs_pos), hq_pr.primeFactors, hs_pf]
      ext x
      simp [Finset.mem_insert]
    exact ⟨Nat.mul_pos hq_pos hs_pos, h_sq_mul, h_pf_mul⟩

theorem umou_nat_div_totient_eq_prod_primeFactors (r : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) / (Nat.totient r : ℝ) =
      (r.primeFactors).prod (fun p => (p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
  have h_nat := Nat.totient_mul_prod_primeFactors r
  have h_cast :
      ((Nat.totient r * (r.primeFactors).prod id : ℕ) : ℝ) =
        ((r * (r.primeFactors).prod (fun p => p - 1) : ℕ) : ℝ) := by
    exact_mod_cast h_nat
  push_cast at h_cast
  simp only [id_eq] at h_cast
  have h_tot_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega))
  have h_pm1_pos : (0 : ℝ) < (r.primeFactors).prod (fun p => ((p - 1 : ℕ) : ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    exact_mod_cast (by omega : 0 < p - 1)
  rw [Finset.prod_div_distrib, div_eq_div_iff (ne_of_gt h_tot_pos) (ne_of_gt h_pm1_pos)]
  linarith

theorem umou_local_prime_sq_div_totient_sq_le (p : ℕ) (hp : Nat.Prime p) :
    ((p : ℝ) ^ 2) / (((p - 1 : ℕ) : ℝ) ^ 2) ≤
      umouTotientConvPrefactor p * (1 + 3 / (p : ℝ)) := by
  by_cases hp2 : p = 2
  · subst hp2; unfold umouTotientConvPrefactor; norm_num
  · by_cases hp3 : p = 3
    · subst hp3; unfold umouTotientConvPrefactor; norm_num
    · have hp_ge2 : 2 ≤ p := hp.two_le
      have hp_ne4 : p ≠ 4 := by intro h4; subst h4; exact absurd hp (by decide)
      have hp5 : 5 ≤ p := by omega
      unfold umouTotientConvPrefactor
      simp only [hp2, hp3, ↓reduceIte, one_mul]
      have hp1 : 1 ≤ p := by omega
      have h_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp1]; norm_num
      rw [h_sub]
      have hp5_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have h_rhs_eq : 1 + 3 / (p : ℝ) = ((p : ℝ) + 3) / (p : ℝ) := by
        field_simp [ne_of_gt hp_pos]
      rw [h_rhs_eq, div_le_div_iff₀ (pow_pos hpm1_pos 2) hp_pos]
      nlinarith

theorem umou_prod_totient_conv_prefactor_le (S : Finset ℕ) :
    S.prod umouTotientConvPrefactor ≤ (9 / 5 : ℝ) := by
  have h_sub : S.filter (fun p => p = 2 ∨ p = 3) ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with rfl | rfl <;> simp
  have h_eq_filt :
      S.prod umouTotientConvPrefactor =
        (S.filter (fun p => p = 2 ∨ p = 3)).prod umouTotientConvPrefactor := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p = 2 ∨ p = 3)]
    have h_rest : (S.filter (fun p => ¬ (p = 2 ∨ p = 3))).prod umouTotientConvPrefactor = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      have hnot := (Finset.mem_filter.mp hp).2
      have hne2 : p ≠ 2 := fun h => hnot (Or.inl h)
      have hne3 : p ≠ 3 := fun h => hnot (Or.inr h)
      simp [umouTotientConvPrefactor, hne2, hne3]
    rw [h_rest, mul_one]
  rw [h_eq_filt]
  have h_one_le : ∀ p ∈ ({2, 3} : Finset ℕ), (1 : ℝ) ≤ umouTotientConvPrefactor p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> unfold umouTotientConvPrefactor <;> norm_num
  calc
    (S.filter (fun p => p = 2 ∨ p = 3)).prod umouTotientConvPrefactor
      ≤ ({2, 3} : Finset ℕ).prod umouTotientConvPrefactor :=
        umou_real_prod_le_prod_of_subset_of_one_le umouTotientConvPrefactor h_sub h_one_le
    _ = (9 / 5 : ℝ) := by
        rw [Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
        unfold umouTotientConvPrefactor
        norm_num

theorem umou_prod_one_add_three_div_sq_telescoping (k : ℕ) :
    (Finset.Icc 7 (k + 6)).prod (fun m : ℕ => 1 + 3 / ((m : ℝ) ^ 2)) ≤
      2 * (((k + 3 : ℕ) : ℝ) / ((k + 6 : ℕ) : ℝ)) := by
  induction k with
  | zero =>
    have h_emp : Finset.Icc 7 6 = ∅ := by decide
    rw [h_emp, Finset.prod_empty]
    norm_num
  | succ k ih =>
    have h_split :
        Finset.Icc 7 (k + 1 + 6) = insert (k + 7) (Finset.Icc 7 (k + 6)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h_not : (k + 7) ∉ Finset.Icc 7 (k + 6) := by
      simp only [Finset.mem_Icc]
      omega
    rw [h_split, Finset.prod_insert h_not, mul_comm]
    set m : ℝ := ((k + 7 : ℕ) : ℝ)
    have hm_ge7 : (7 : ℝ) ≤ m := by
      dsimp [m]
      exact_mod_cast (by omega : 7 ≤ k + 7)
    have h_fac_nn : 0 ≤ 1 + 3 / (m ^ 2) := by positivity
    have h_step1 :
        (Finset.Icc 7 (k + 6)).prod (fun x : ℕ => 1 + 3 / ((x : ℝ) ^ 2)) * (1 + 3 / (m ^ 2)) ≤
          (2 * ((m - 4) / (m - 1))) * (1 + 3 / (m ^ 2)) := by
      have hk3 : ((k + 3 : ℕ) : ℝ) = m - 4 := by dsimp [m]; push_cast; ring
      have hk6 : ((k + 6 : ℕ) : ℝ) = m - 1 := by dsimp [m]; push_cast; ring
      rw [← hk3, ← hk6]
      exact mul_le_mul_of_nonneg_right ih h_fac_nn
    have h_rhs_eq :
        2 * (((k + 1 + 3 : ℕ) : ℝ) / ((k + 1 + 6 : ℕ) : ℝ)) = 2 * ((m - 3) / m) := by
      dsimp [m]; push_cast; ring
    rw [h_rhs_eq]
    have h_step2 :
        (2 * ((m - 4) / (m - 1))) * (1 + 3 / (m ^ 2)) ≤ 2 * ((m - 3) / m) := by
      have hm_pos : 0 < m := by linarith
      have hm1_pos : 0 < m - 1 := by linarith
      have h_lhs_eq :
          (2 * ((m - 4) / (m - 1))) * (1 + 3 / (m ^ 2)) =
            (2 * (m - 4) * (m ^ 2 + 3)) / ((m - 1) * (m ^ 2)) := by
        field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]
      have h_rhs2 : 2 * ((m - 3) / m) = (2 * (m - 3)) / m := mul_div_assoc' 2 (m - 3) m
      have h_den_pos : 0 < (m - 1) * (m ^ 2) := mul_pos hm1_pos (pow_pos hm_pos 2)
      rw [h_lhs_eq, h_rhs2, div_le_div_iff₀ h_den_pos hm_pos]
      nlinarith
    exact le_trans h_step1 h_step2

theorem umou_inv_sq_telescoping_icc (B K : ℕ) (hB : 1 ≤ B) :
    (Finset.Icc (B + 1) (B + K)).sum (fun b : ℕ => 1 / ((b : ℝ) ^ 2)) ≤
      1 / (B : ℝ) - 1 / ((B + K : ℕ) : ℝ) := by
  induction K with
  | zero =>
    have h_emp : Finset.Icc (B + 1) (B + 0) = ∅ := by
      rw [Finset.Icc_eq_empty_iff]; omega
    rw [h_emp, Finset.sum_empty]; simp
  | succ K ih =>
    have h_split :
        Finset.Icc (B + 1) (B + (K + 1)) = insert (B + K + 1) (Finset.Icc (B + 1) (B + K)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h_not : (B + K + 1) ∉ Finset.Icc (B + 1) (B + K) := by
      simp only [Finset.mem_Icc]; omega
    rw [h_split, Finset.sum_insert h_not]
    set u : ℝ := ((B + K : ℕ) : ℝ)
    have hu_pos : (0 : ℝ) < u := by dsimp [u]; exact_mod_cast (by omega : 0 < B + K)
    have h_s1 : ((B + K + 1 : ℕ) : ℝ) = u + 1 := by dsimp [u]; push_cast; ring
    have h_s2 : ((B + (K + 1) : ℕ) : ℝ) = u + 1 := by dsimp [u]; push_cast; ring
    rw [h_s1, h_s2]
    have h_term : 1 / ((u + 1) ^ 2) ≤ 1 / u - 1 / (u + 1) := by
      have h_diff : 1 / u - 1 / (u + 1) = 1 / (u * (u + 1)) := by
        field_simp [ne_of_gt hu_pos, show u + 1 ≠ 0 by linarith]; ring
      rw [h_diff]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith

/-- Theorem B2S2.1 (`umou_totient_inv_sq_tail_explicit_bound`) -/
theorem umou_totient_inv_sq_tail_explicit_bound :
    (∀ d r : ℕ, 1 ≤ d → 1 ≤ r → Nat.totient d * Nat.totient r ≤ Nat.totient (d * r)) ∧
    (∀ r : ℕ, 1 ≤ r →
      ((r : ℝ) ^ 2) / ((Nat.totient r : ℝ) ^ 2) ≤
        (9 / 5 : ℝ) *
          ((r.divisors).filter Squarefree).sum
            (fun a : ℕ => ((3 : ℝ) ^ (a.primeFactors.card)) / (a : ℝ))) ∧
    (∀ M : ℕ,
      ((Finset.Icc 1 M).filter Squarefree).sum
          (fun a : ℕ => ((3 : ℝ) ^ (a.primeFactors.card)) / ((a : ℝ) ^ 2)) ≤
        ((Finset.Icc 2 M).filter Nat.Prime).prod (fun p : ℕ => 1 + 3 / ((p : ℝ) ^ 2)) ∧
      ((Finset.Icc 2 M).filter Nat.Prime).prod (fun p : ℕ => 1 + 3 / ((p : ℝ) ^ 2)) ≤
        (392 / 75 : ℝ)) ∧
    (∀ (x : ℝ) (M : ℕ), 0 < x →
      ((Finset.Icc 1 M).filter (fun b : ℕ => x < (b : ℝ))).sum
          (fun b : ℕ => 1 / ((b : ℝ) ^ 2)) ≤
        2 / x) ∧
    (∀ (R : ℝ) (M : ℕ), 0 < R →
      ((Finset.Icc 1 M).filter (fun r : ℕ => R < (r : ℝ))).sum
          (fun r : ℕ => 1 / ((Nat.totient r : ℝ) ^ 2)) ≤
        2352 / (125 * R)) ∧
    (∀ R : ℝ, 0 < R →
      Summable (fun r : {r : ℕ // 1 ≤ r ∧ R < (r : ℝ)} => 1 / ((Nat.totient r.1 : ℝ) ^ 2)) ∧
      (∑' r : {r : ℕ // 1 ≤ r ∧ R < (r : ℝ)}, 1 / ((Nat.totient r.1 : ℝ) ^ 2)) ≤
        2352 / (125 * R)) := by
  have h_conv :
      ∀ r : ℕ, 1 ≤ r →
        ((r : ℝ) ^ 2) / ((Nat.totient r : ℝ) ^ 2) ≤
          (9 / 5 : ℝ) *
            ((r.divisors).filter Squarefree).sum
              (fun a : ℕ => ((3 : ℝ) ^ (a.primeFactors.card)) / (a : ℝ)) := by
    intro r hr
    have h_sq_prod :
        ((r : ℝ) ^ 2) / ((Nat.totient r : ℝ) ^ 2) =
          (r.primeFactors).prod (fun p : ℕ => ((p : ℝ) ^ 2) / (((p - 1 : ℕ) : ℝ) ^ 2)) := by
      have h1 := umou_nat_div_totient_eq_prod_primeFactors r hr
      calc
        ((r : ℝ) ^ 2) / ((Nat.totient r : ℝ) ^ 2)
          = ((r : ℝ) / (Nat.totient r : ℝ)) ^ 2 := (div_pow _ _ 2).symm
        _ = ((r.primeFactors).prod (fun p : ℕ => (p : ℝ) / ((p - 1 : ℕ) : ℝ))) ^ 2 := by rw [h1]
        _ = (r.primeFactors).prod (fun p : ℕ => ((p : ℝ) ^ 2) / (((p - 1 : ℕ) : ℝ) ^ 2)) := by
            rw [← Finset.prod_pow]
            apply Finset.prod_congr rfl
            intro p _hp; exact div_pow _ _ 2
    rw [h_sq_prod]
    have h_prod_le :
        (r.primeFactors).prod (fun p : ℕ => ((p : ℝ) ^ 2) / (((p - 1 : ℕ) : ℝ) ^ 2)) ≤
          ((r.primeFactors).prod umouTotientConvPrefactor) *
            (r.primeFactors).prod (fun p : ℕ => 1 + 3 / (p : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      exact umou_real_prod_le_prod r.primeFactors _ _
        (fun p _ => by positivity)
        (fun p hp => umou_local_prime_sq_div_totient_sq_le p (Nat.prime_of_mem_primeFactors hp))
    have h_pref := umou_prod_totient_conv_prefactor_le r.primeFactors
    have h_pos_1add : 0 ≤ (r.primeFactors).prod (fun p : ℕ => 1 + 3 / (p : ℝ)) :=
      Finset.prod_nonneg (fun p _ => by positivity)
    have h_step1 :
        (r.primeFactors).prod (fun p : ℕ => ((p : ℝ) ^ 2) / (((p - 1 : ℕ) : ℝ) ^ 2)) ≤
          (9 / 5 : ℝ) * (r.primeFactors).prod (fun p : ℕ => 1 + 3 / (p : ℝ)) :=
      le_trans h_prod_le (mul_le_mul_of_nonneg_right h_pref h_pos_1add)
    have h_bij :
        (r.primeFactors).prod (fun p : ℕ => 1 + 3 / (p : ℝ)) =
          ((r.divisors).filter Squarefree).sum
            (fun a : ℕ => ((3 : ℝ) ^ (a.primeFactors.card)) / (a : ℝ)) := by
      rw [Finset.prod_one_add]
      symm
      refine Finset.sum_bij (fun a _ha => a.primeFactors) ?_ ?_ ?_ ?_
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha_div, _ha_sq⟩
        rw [Finset.mem_powerset]
        exact Nat.primeFactors_mono (Nat.mem_divisors.mp ha_div).1 (by omega)
      · intro a1 ha1 a2 ha2 h_eq
        have hsq1 := (Finset.mem_filter.mp ha1).2
        have hsq2 := (Finset.mem_filter.mp ha2).2
        calc
          a1 = a1.primeFactors.prod id := (Nat.prod_primeFactors_of_squarefree hsq1).symm
          _ = a2.primeFactors.prod id := by rw [h_eq]
          _ = a2 := Nat.prod_primeFactors_of_squarefree hsq2
      · intro T hT
        have hT_sub := Finset.mem_powerset.mp hT
        have hT_pr : ∀ p ∈ T, Nat.Prime p :=
          fun p hp => Nat.prime_of_mem_primeFactors (hT_sub hp)
        rcases umou_prod_primes_squarefree_and_primeFactors T hT_pr with ⟨_hpos, hsq, hpf⟩
        refine ⟨T.prod id, ?_, hpf⟩
        rw [Finset.mem_filter, Nat.mem_divisors]
        have h_dvd_rad : T.prod id ∣ r.primeFactors.prod id :=
          Finset.prod_dvd_prod_of_subset T r.primeFactors id hT_sub
        exact ⟨⟨dvd_trans h_dvd_rad (Nat.prod_primeFactors_dvd r), by omega⟩, hsq⟩
      · intro a ha
        have hsq := (Finset.mem_filter.mp ha).2
        have h_prod_a : a.primeFactors.prod (fun p : ℕ => (p : ℝ)) = (a : ℝ) := by
          have h_nat : ((a.primeFactors.prod id : ℕ) : ℝ) = (a : ℝ) := by
            exact_mod_cast (Nat.prod_primeFactors_of_squarefree hsq)
          push_cast at h_nat
          exact h_nat
        rw [Finset.prod_div_distrib, Finset.prod_const, h_prod_a]
    rw [← h_bij]
    exact h_step1
  have h_sq_sum :
      ∀ M : ℕ,
        ((Finset.Icc 1 M).filter Squarefree).sum
            (fun a : ℕ => ((3 : ℝ) ^ (a.primeFactors.card)) / ((a : ℝ) ^ 2)) ≤
          ((Finset.Icc 2 M).filter Nat.Prime).prod (fun p : ℕ => 1 + 3 / ((p : ℝ) ^ 2)) ∧
        ((Finset.Icc 2 M).filter Nat.Prime).prod (fun p : ℕ => 1 + 3 / ((p : ℝ) ^ 2)) ≤
          (392 / 75 : ℝ) := by
    intro M
    set P_M : Finset ℕ := (Finset.Icc 2 M).filter Nat.Prime
    have h_part1 :
        ((Finset.Icc 1 M).filter Squarefree).sum
            (fun a : ℕ => ((3 : ℝ) ^ (a.primeFactors.card)) / ((a : ℝ) ^ 2)) ≤
          P_M.prod (fun p : ℕ => 1 + 3 / ((p : ℝ) ^ 2)) := by
      rw [Finset.prod_one_add]
      have h_map_mem :
          ∀ a ∈ (Finset.Icc 1 M).filter Squarefree, a.primeFactors ∈ P_M.powerset := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha_icc, _ha_sq⟩
        rcases Finset.mem_Icc.mp ha_icc with ⟨ha1, haM⟩
        rw [Finset.mem_powerset]
        intro p hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hp_le_a := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, le_trans hp_le_a haM⟩, hp_pr⟩
      have h_inj :
          Set.InjOn (fun a : ℕ => a.primeFactors)
            (((Finset.Icc 1 M).filter Squarefree : Finset ℕ) : Set ℕ) := by
        intro a1 ha1 a2 ha2 h_eq
        dsimp only at h_eq
        have hsq1 := (Finset.mem_filter.mp ha1).2
        have hsq2 := (Finset.mem_filter.mp ha2).2
        calc
          a1 = a1.primeFactors.prod id := (Nat.prod_primeFactors_of_squarefree hsq1).symm
          _ = a2.primeFactors.prod id := by rw [h_eq]
          _ = a2 := Nat.prod_primeFactors_of_squarefree hsq2
      have h_term_eq :
          ∀ a ∈ (Finset.Icc 1 M).filter Squarefree,
            ((3 : ℝ) ^ (a.primeFactors.card)) / ((a : ℝ) ^ 2) =
              a.primeFactors.prod (fun p : ℕ => 3 / ((p : ℝ) ^ 2)) := by
        intro a ha
        have hsq := (Finset.mem_filter.mp ha).2
        have h_prod_a : a.primeFactors.prod (fun p : ℕ => (p : ℝ)) = (a : ℝ) := by
          have h_nat : ((a.primeFactors.prod id : ℕ) : ℝ) = (a : ℝ) := by
            exact_mod_cast (Nat.prod_primeFactors_of_squarefree hsq)
          push_cast at h_nat
          exact h_nat
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow, h_prod_a]
      rw [Finset.sum_congr rfl h_term_eq]
      have h_img :=
        Finset.sum_image (f := fun T : Finset ℕ => T.prod (fun p : ℕ => 3 / ((p : ℝ) ^ 2)))
          (s := (Finset.Icc 1 M).filter Squarefree) (g := fun a : ℕ => a.primeFactors) h_inj
      rw [← h_img]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro T hT
        rcases Finset.mem_image.mp hT with ⟨a, ha, rfl⟩
        exact h_map_mem a ha
      · intro T _hT _hnot
        exact Finset.prod_nonneg (fun p _ => by positivity)
    have h_p235 :
        ({2, 3, 5} : Finset ℕ).prod (fun p : ℕ => 1 + 3 / ((p : ℝ) ^ 2)) = (196 / 75 : ℝ) := by
      rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5} : Finset ℕ)),
          Finset.prod_pair (by decide : (3 : ℕ) ≠ 5)]
      norm_num
    have h_one_le_fac : ∀ m : ℕ, (1 : ℝ) ≤ 1 + 3 / ((m : ℝ) ^ 2) := by
      intro m
      have h_nn : (0 : ℝ) ≤ 3 / ((m : ℝ) ^ 2) := by positivity
      linarith
    have h_part2 : P_M.prod (fun p : ℕ => 1 + 3 / ((p : ℝ) ^ 2)) ≤ (392 / 75 : ℝ) := by
      by_cases hM6 : M ≤ 6
      · have h_sub235 : P_M ⊆ ({2, 3, 5} : Finset ℕ) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp_icc, hp_pr⟩
          rcases Finset.mem_Icc.mp hp_icc with ⟨hp2, hpM⟩
          have hp6 : p ≤ 6 := le_trans hpM hM6
          have hp_c : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
          rcases hp_c with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hp_pr (by decide)
          · simp
          · exact absurd hp_pr (by decide)
        calc
          P_M.prod (fun p : ℕ => 1 + 3 / ((p : ℝ) ^ 2))
            ≤ ({2, 3, 5} : Finset ℕ).prod (fun p : ℕ => 1 + 3 / ((p : ℝ) ^ 2)) :=
              umou_real_prod_le_prod_of_subset_of_one_le _ h_sub235 (fun p _ => h_one_le_fac p)
          _ = (196 / 75 : ℝ) := h_p235
          _ ≤ (392 / 75 : ℝ) := by norm_num
      · set k : ℕ := M - 6
        have hk_eq : M = k + 6 := by omega
        have h_union :
            P_M = ({2, 3, 5} : Finset ℕ) ∪ ((Finset.Icc 7 (k + 6)).filter Nat.Prime) := by
          ext p
          simp only [P_M, hk_eq, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hp2, hp_hi⟩, hp_pr⟩
            by_cases hp6 : p ≤ 6
            · have hp_c : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
              rcases hp_c with rfl | rfl | rfl | rfl | rfl
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr (Or.inl rfl))
              · exact absurd hp_pr (by decide)
              · exact Or.inl (Or.inr (Or.inr rfl))
              · exact absurd hp_pr (by decide)
            · exact Or.inr ⟨⟨by omega, hp_hi⟩, hp_pr⟩
          · rintro ((rfl | rfl | rfl) | ⟨⟨hp7, hp_hi⟩, hp_pr⟩)
            · exact ⟨⟨by omega, by omega⟩, by decide⟩
            · exact ⟨⟨by omega, by omega⟩, by decide⟩
            · exact ⟨⟨by omega, by omega⟩, by decide⟩
            · exact ⟨⟨by omega, hp_hi⟩, hp_pr⟩
        have h_disj :
            Disjoint ({2, 3, 5} : Finset ℕ) ((Finset.Icc 7 (k + 6)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have hp7 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
          rcases hp1 with rfl | rfl | rfl <;> omega
        rw [h_union, Finset.prod_union h_disj, h_p235]
        have h_tail_sub :
            ((Finset.Icc 7 (k + 6)).filter Nat.Prime).prod (fun p : ℕ => 1 + 3 / ((p : ℝ) ^ 2)) ≤
              (Finset.Icc 7 (k + 6)).prod (fun m : ℕ => 1 + 3 / ((m : ℝ) ^ 2)) :=
          umou_real_prod_le_prod_of_subset_of_one_le _ (Finset.filter_subset _ _)
            (fun m _ => h_one_le_fac m)
        have h_tele := umou_prod_one_add_three_div_sq_telescoping k
        have h_lt2 : 2 * (((k + 3 : ℕ) : ℝ) / ((k + 6 : ℕ) : ℝ)) ≤ 2 := by
          have h_le1 : (((k + 3 : ℕ) : ℝ) / ((k + 6 : ℕ) : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact_mod_cast (by omega : k + 3 ≤ k + 6)
          linarith
        have h_tail_le2 :
            ((Finset.Icc 7 (k + 6)).filter Nat.Prime).prod (fun p : ℕ => 1 + 3 / ((p : ℝ) ^ 2)) ≤ 2 :=
          le_trans h_tail_sub (le_trans h_tele h_lt2)
        linarith
    exact ⟨h_part1, h_part2⟩
  have h_b_tail :
      ∀ (x : ℝ) (M : ℕ), 0 < x →
        ((Finset.Icc 1 M).filter (fun b : ℕ => x < (b : ℝ))).sum
            (fun b : ℕ => 1 / ((b : ℝ) ^ 2)) ≤
          2 / x := by
    intro x M hx
    have h_icc_bound :
        ∀ B : ℕ, 1 ≤ B →
          (Finset.Icc (B + 1) M).sum (fun b : ℕ => 1 / ((b : ℝ) ^ 2)) ≤ 1 / (B : ℝ) := by
      intro B hB
      by_cases hBM : B < M
      · set K : ℕ := M - B
        have h_eq : B + K = M := by omega
        have h_tele := umou_inv_sq_telescoping_icc B K hB
        rw [h_eq] at h_tele
        have h_pos_M : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
        linarith
      · have h_emp : Finset.Icc (B + 1) M = ∅ := by rw [Finset.Icc_eq_empty_iff]; omega
        rw [h_emp, Finset.sum_empty]; positivity
    by_cases hx1 : x < 1
    · have h_sub :
          (Finset.Icc 1 M).filter (fun b : ℕ => x < (b : ℝ)) ⊆
            insert 1 (Finset.Icc 2 M) := by
        intro b hb
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1 with ⟨hb1, hbM⟩
        rw [Finset.mem_insert, Finset.mem_Icc]; omega
      have h_le_ins :
          ((Finset.Icc 1 M).filter (fun b : ℕ => x < (b : ℝ))).sum
              (fun b : ℕ => 1 / ((b : ℝ) ^ 2)) ≤
            (insert 1 (Finset.Icc 2 M)).sum (fun b : ℕ => 1 / ((b : ℝ) ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => by positivity)
      have h1_not : (1 : ℕ) ∉ Finset.Icc 2 M := by simp [Finset.mem_Icc]
      rw [Finset.sum_insert h1_not] at h_le_ins
      have h_b1 := h_icc_bound 1 (le_refl 1)
      simp only [Nat.cast_one, one_pow, div_one] at h_le_ins h_b1
      have h_two_le : (2 : ℝ) ≤ 2 / x := by rw [le_div_iff₀ hx]; linarith
      linarith
    · have hx_ge1 : 1 ≤ x := le_of_not_gt hx1
      set B : ℕ := Nat.floor x
      have hB_lt_add1 : x < (B : ℝ) + 1 := Nat.lt_floor_add_one x
      have hB_pos_r : (0 : ℝ) < (B : ℝ) := by linarith
      have hB_pos : 0 < B := by exact_mod_cast hB_pos_r
      have hB_ge1 : 1 ≤ B := by omega
      have hB_le_x : (B : ℝ) ≤ x := Nat.floor_le (le_of_lt hx)
      have hB_ge1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge1
      have h_sub_B :
          (Finset.Icc 1 M).filter (fun b : ℕ => x < (b : ℝ)) ⊆ Finset.Icc (B + 1) M := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hb_icc, hxb⟩
        have hBb_r : (B : ℝ) < (b : ℝ) := lt_of_le_of_lt hB_le_x hxb
        have hBb : B < b := by exact_mod_cast hBb_r
        exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hb_icc).2⟩
      have h_le1 :
          ((Finset.Icc 1 M).filter (fun b : ℕ => x < (b : ℝ))).sum
              (fun b : ℕ => 1 / ((b : ℝ) ^ 2)) ≤
            1 / (B : ℝ) :=
        le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg h_sub_B (fun _ _ _ => by positivity))
          (h_icc_bound B hB_ge1)
      have h_inv_le : 1 / (B : ℝ) ≤ 2 / x := by
        rw [div_le_div_iff₀ (by positivity) hx]
        linarith
      exact le_trans h_le1 h_inv_le
  have h_fin_tail :
      ∀ (R : ℝ) (M : ℕ), 0 < R →
        ((Finset.Icc 1 M).filter (fun r : ℕ => R < (r : ℝ))).sum
            (fun r : ℕ => 1 / ((Nat.totient r : ℝ) ^ 2)) ≤
          2352 / (125 * R) := by
    intro R M hR
    set S_R : Finset ℕ := (Finset.Icc 1 M).filter (fun r : ℕ => R < (r : ℝ))
    set A_M : Finset ℕ := (Finset.Icc 1 M).filter Squarefree
    have h_pt :
        ∀ r ∈ S_R,
          1 / ((Nat.totient r : ℝ) ^ 2) ≤
            (9 / 5 : ℝ) *
              ((r.divisors).filter Squarefree).sum
                (fun a : ℕ => (((3 : ℝ) ^ (a.primeFactors.card)) / (a : ℝ)) / ((r : ℝ) ^ 2)) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hc := h_conv r hr1
      have h_div := div_le_div_of_nonneg_right hc (sq_nonneg (r : ℝ))
      have h_lhs : (((r : ℝ) ^ 2) / ((Nat.totient r : ℝ) ^ 2)) / ((r : ℝ) ^ 2) =
          1 / ((Nat.totient r : ℝ) ^ 2) := by
        field_simp [ne_of_gt hr_pos]
      have h_rhs :
          ((9 / 5 : ℝ) *
              ((r.divisors).filter Squarefree).sum
                (fun a : ℕ => ((3 : ℝ) ^ (a.primeFactors.card)) / (a : ℝ))) / ((r : ℝ) ^ 2) =
            (9 / 5 : ℝ) *
              ((r.divisors).filter Squarefree).sum
                (fun a : ℕ => (((3 : ℝ) ^ (a.primeFactors.card)) / (a : ℝ)) / ((r : ℝ) ^ 2)) := by
        rw [mul_div_assoc]
        congr 1
        simp_rw [div_eq_mul_inv]
        rw [Finset.sum_mul]
      rw [h_lhs, h_rhs] at h_div
      exact h_div
    have h_step1 :
        S_R.sum (fun r : ℕ => 1 / ((Nat.totient r : ℝ) ^ 2)) ≤
          (9 / 5 : ℝ) *
            S_R.sum (fun r : ℕ =>
              ((r.divisors).filter Squarefree).sum
                (fun a : ℕ => (((3 : ℝ) ^ (a.primeFactors.card)) / (a : ℝ)) / ((r : ℝ) ^ 2))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum h_pt
    have h_swap :
        S_R.sum (fun r : ℕ =>
          ((r.divisors).filter Squarefree).sum
            (fun a : ℕ => (((3 : ℝ) ^ (a.primeFactors.card)) / (a : ℝ)) / ((r : ℝ) ^ 2))) ≤
        A_M.sum (fun a : ℕ =>
          (((3 : ℝ) ^ (a.primeFactors.card)) / ((a : ℝ) ^ 3)) *
            ((Finset.Icc 1 M).filter (fun b : ℕ => R / (a : ℝ) < (b : ℝ))).sum
              (fun b : ℕ => 1 / ((b : ℝ) ^ 2))) := by
      have h_inner_sub :
          ∀ r ∈ S_R,
            ((r.divisors).filter Squarefree).sum
                (fun a : ℕ => (((3 : ℝ) ^ (a.primeFactors.card)) / (a : ℝ)) / ((r : ℝ) ^ 2)) =
              A_M.sum (fun a : ℕ =>
                if a ∣ r then (((3 : ℝ) ^ (a.primeFactors.card)) / (a : ℝ)) / ((r : ℝ) ^ 2) else 0) := by
        intro r hr
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1 with ⟨hr1, hrM⟩
        rw [← Finset.sum_filter]
        apply Finset.sum_congr
        · ext a
          simp only [A_M, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hdvd, _hr0⟩, hsq⟩
            exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega),
              le_trans (Nat.le_of_dvd (by omega) hdvd) hrM⟩, hsq⟩, hdvd⟩
          · rintro ⟨⟨⟨_ha1, _haM⟩, hsq⟩, hdvd⟩
            exact ⟨⟨hdvd, by omega⟩, hsq⟩
        · intros; rfl
      rw [Finset.sum_congr rfl h_inner_sub, Finset.sum_comm]
      apply Finset.sum_le_sum
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      rw [← Finset.sum_filter, Finset.mul_sum]
      have h_inj_b :
          Set.InjOn (fun r : ℕ => r / a) ((S_R.filter (fun r : ℕ => a ∣ r) : Finset ℕ) : Set ℕ) := by
        intro r1 hr1 r2 hr2 h_eq
        dsimp only at h_eq
        have hd1 := (Finset.mem_filter.mp hr1).2
        have hd2 := (Finset.mem_filter.mp hr2).2
        calc
          r1 = a * (r1 / a) := (Nat.mul_div_cancel' hd1).symm
          _ = a * (r2 / a) := by rw [h_eq]
          _ = r2 := Nat.mul_div_cancel' hd2
      have h_term_b :
          ∀ r ∈ S_R.filter (fun r : ℕ => a ∣ r),
            (((3 : ℝ) ^ (a.primeFactors.card)) / (a : ℝ)) / ((r : ℝ) ^ 2) =
              (((3 : ℝ) ^ (a.primeFactors.card)) / ((a : ℝ) ^ 3)) *
                (1 / (((r / a : ℕ) : ℝ) ^ 2)) := by
        intro r hr
        have hd := (Finset.mem_filter.mp hr).2
        have hr_eq : (r : ℝ) = (a : ℝ) * ((r / a : ℕ) : ℝ) := by
          have hc : ((a * (r / a) : ℕ) : ℝ) = (r : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hd)
          push_cast at hc
          exact hc.symm
        rw [hr_eq]
        field_simp [ne_of_gt ha_pos]
      rw [Finset.sum_congr rfl h_term_b]
      have h_img_b :=
        Finset.sum_image
          (f := fun b : ℕ => (((3 : ℝ) ^ (a.primeFactors.card)) / ((a : ℝ) ^ 3)) * (1 / ((b : ℝ) ^ 2)))
          (s := S_R.filter (fun r : ℕ => a ∣ r))
          (g := fun r : ℕ => r / a) h_inj_b
      rw [← h_img_b]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro b hb
        rcases Finset.mem_image.mp hb with ⟨r, hr, rfl⟩
        rcases Finset.mem_filter.mp hr with ⟨hr_S, hd⟩
        rcases Finset.mem_filter.mp hr_S with ⟨hr_icc, hRr⟩
        rcases Finset.mem_Icc.mp hr_icc with ⟨hr1, hrM⟩
        have hr_eq_nat : a * (r / a) = r := Nat.mul_div_cancel' hd
        have hb1 : 1 ≤ r / a := by
          rcases Nat.eq_zero_or_pos (r / a) with he0 | hpos
          · rw [he0, mul_zero] at hr_eq_nat; omega
          · omega
        have hbM : r / a ≤ M := Nat.div_le_of_le_mul (by nlinarith)
        have hR_div : R / (a : ℝ) < ((r / a : ℕ) : ℝ) := by
          rw [div_lt_iff₀ ha_pos]
          have hr_r : ((r / a : ℕ) : ℝ) * (a : ℝ) = (r : ℝ) := by
            have hc : ((a * (r / a) : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast hr_eq_nat
            push_cast at hc; linarith
          linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hbM⟩, hR_div⟩
      · intro _ _ _; positivity
    have h_eval_a :
        A_M.sum (fun a : ℕ =>
          (((3 : ℝ) ^ (a.primeFactors.card)) / ((a : ℝ) ^ 3)) *
            ((Finset.Icc 1 M).filter (fun b : ℕ => R / (a : ℝ) < (b : ℝ))).sum
              (fun b : ℕ => 1 / ((b : ℝ) ^ 2))) ≤
        (2 / R) * (392 / 75 : ℝ) := by
      calc
        A_M.sum (fun a : ℕ =>
          (((3 : ℝ) ^ (a.primeFactors.card)) / ((a : ℝ) ^ 3)) *
            ((Finset.Icc 1 M).filter (fun b : ℕ => R / (a : ℝ) < (b : ℝ))).sum
              (fun b : ℕ => 1 / ((b : ℝ) ^ 2)))
          ≤ A_M.sum (fun a : ℕ =>
              (((3 : ℝ) ^ (a.primeFactors.card)) / ((a : ℝ) ^ 3)) * (2 / (R / (a : ℝ)))) := by
              apply Finset.sum_le_sum
              intro a ha
              have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
              have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
              exact mul_le_mul_of_nonneg_left
                (h_b_tail (R / (a : ℝ)) M (div_pos hR ha_pos)) (by positivity)
        _ = (2 / R) * A_M.sum (fun a : ℕ => ((3 : ℝ) ^ (a.primeFactors.card)) / ((a : ℝ) ^ 2)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro a ha
              have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
              have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
              field_simp [ne_of_gt ha_pos, ne_of_gt hR]
        _ ≤ (2 / R) * (392 / 75 : ℝ) :=
              mul_le_mul_of_nonneg_left (le_trans (h_sq_sum M).1 (h_sq_sum M).2) (by positivity)
    have h_comb :
        S_R.sum (fun r : ℕ => 1 / ((Nat.totient r : ℝ) ^ 2)) ≤
          (9 / 5 : ℝ) * ((2 / R) * (392 / 75 : ℝ)) :=
      le_trans h_step1 (mul_le_mul_of_nonneg_left (le_trans h_swap h_eval_a) (by norm_num))
    have h_num_eq : (9 / 5 : ℝ) * ((2 / R) * (392 / 75 : ℝ)) = 2352 / (125 * R) := by
      field_simp [ne_of_gt hR]; norm_num
    rw [← h_num_eq]
    exact h_comb
  refine ⟨fun d r _hd _hr => Nat.totient_super_multiplicative d r,
    h_conv, h_sq_sum, h_b_tail, h_fin_tail, ?_⟩
  intro R hR
  have h_nn :
      (0 : {r : ℕ // 1 ≤ r ∧ R < (r : ℝ)} → ℝ) ≤
        (fun r => 1 / ((Nat.totient r.1 : ℝ) ^ 2)) :=
    fun _ => by positivity
  have h_finset_le :
      ∀ u : Finset {r : ℕ // 1 ≤ r ∧ R < (r : ℝ)},
        u.sum (fun r => 1 / ((Nat.totient r.1 : ℝ) ^ 2)) ≤ 2352 / (125 * R) := by
    intro u
    set M : ℕ := u.sup Subtype.val
    have h_inj : Set.InjOn Subtype.val (u : Set {r : ℕ // 1 ≤ r ∧ R < (r : ℝ)}) :=
      fun _ _ _ _ h => Subtype.ext h
    have h_img :=
      Finset.sum_image (f := fun r : ℕ => 1 / ((Nat.totient r : ℝ) ^ 2))
        (s := u) (g := Subtype.val) h_inj
    rw [← h_img]
    have h_sub : u.image Subtype.val ⊆ (Finset.Icc 1 M).filter (fun r : ℕ => R < (r : ℝ)) := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨x.2.1, Finset.le_sup hx⟩, x.2.2⟩
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => by positivity))
      (h_fin_tail R M hR)
  exact ⟨summable_of_sum_le h_nn h_finset_le, Real.tsum_le_of_sum_le h_nn h_finset_le⟩

/-! ## Section 2: Kluyver Quotient Squarefree Annihilation & Explicit Ramanujan Tail Bounds -/

theorem umou_ramanujan_self_eq_totient_of_squarefree :
    ∀ d : ℕ, 1 ≤ d → Squarefree d → umouRamanujanInt d d = (Nat.totient d : ℤ) := by
  intro d
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => intro h0; omega
  | one => intro _ _; simp [umouRamanujanInt]
  | prime_pow p k hp hk =>
    intro _hd1 hsq
    have hk1 : k = 1 := by
      by_contra hne1
      have hk2 : 2 ≤ k := by omega
      have hdvd : p * p ∣ p ^ k := by
        calc
          p * p = p ^ 2 := (sq p).symm
          _ ∣ p ^ k := pow_dvd_pow p hk2
      exact hp.not_isUnit (hsq p hdvd)
    subst hk1
    rw [pow_one, Nat.totient_prime hp]
    unfold umouRamanujanInt
    rw [Nat.gcd_self, hp.divisors, Finset.sum_pair (ne_of_lt hp.one_lt),
        Nat.div_one, Nat.div_self hp.pos,
        ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one]
    have hp1 : 1 ≤ p := hp.one_le
    omega
  | coprime a b _ha _hb hcop iha ihb =>
    intro _hab1 hsq_ab
    have hsq_a : Squarefree a := hsq_ab.squarefree_of_dvd (dvd_mul_right a b)
    have hsq_b : Squarefree b := hsq_ab.squarefree_of_dvd (dvd_mul_left b a)
    rw [Nat.totient_mul hcop, Nat.cast_mul, ← iha (by omega) hsq_a, ← ihb (by omega) hsq_b]
    unfold umouRamanujanInt
    rw [Nat.gcd_self, Nat.gcd_self, Nat.gcd_self]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _hp => p.1 * p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
      rw [Nat.mem_divisors] at hu hv ⊢
      exact ⟨mul_dvd_mul hu.1 hv.1, mul_ne_zero hu.2 hv.2⟩
    · intro p1 hp1 p2 hp2 h_eq
      rcases Finset.mem_product.mp hp1 with ⟨hu1, hv1⟩
      rcases Finset.mem_product.mp hp2 with ⟨hu2, hv2⟩
      have hu1_dvd := (Nat.mem_divisors.mp hu1).1
      have hv1_dvd := (Nat.mem_divisors.mp hv1).1
      have hu2_dvd := (Nat.mem_divisors.mp hu2).1
      have hv2_dvd := (Nat.mem_divisors.mp hv2).1
      have h_u1_eq : p1.1 = Nat.gcd (p1.1 * p1.2) a := by
        have h_cop_v1 : Nat.Coprime p1.2 a := hcop.symm.coprime_dvd_left hv1_dvd
        calc
          p1.1 = Nat.gcd p1.1 a := (Nat.gcd_eq_left hu1_dvd).symm
          _ = Nat.gcd (p1.1 * p1.2) a := by
              rw [mul_comm p1.1 p1.2, h_cop_v1.gcd_mul_left_cancel p1.1]
      have h_u2_eq : p2.1 = Nat.gcd (p2.1 * p2.2) a := by
        have h_cop_v2 : Nat.Coprime p2.2 a := hcop.symm.coprime_dvd_left hv2_dvd
        calc
          p2.1 = Nat.gcd p2.1 a := (Nat.gcd_eq_left hu2_dvd).symm
          _ = Nat.gcd (p2.1 * p2.2) a := by
              rw [mul_comm p2.1 p2.2, h_cop_v2.gcd_mul_left_cancel p2.1]
      have hu_same : p1.1 = p2.1 := by rw [h_u1_eq, h_eq, ← h_u2_eq]
      have hu1_pos : 0 < p1.1 := Nat.pos_of_mem_divisors hu1
      have hv_same : p1.2 = p2.2 := by
        rw [hu_same] at h_eq
        exact Nat.eq_of_mul_eq_mul_left (by rw [← hu_same]; exact hu1_pos) h_eq
      exact Prod.ext hu_same hv_same
    · intro w hw
      have hw_dvd := (Nat.mem_divisors.mp hw).1
      set u : ℕ := Nat.gcd w a
      set v : ℕ := Nat.gcd w b
      have hu_mem : u ∈ a.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right w a, by omega⟩
      have hv_mem : v ∈ b.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right w b, by omega⟩
      have huv_cop : Nat.Coprime u v :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right w a)).coprime_dvd_right (Nat.gcd_dvd_right w b)
      have huv_dvd_w : u * v ∣ w :=
        huv_cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left w a) (Nat.gcd_dvd_left w b)
      have hw_dvd_uv : w ∣ u * v := by
        have h_wb : Nat.gcd (w * b) (a * b) = u * b := Nat.gcd_mul_right w b a
        have hw_dvd_ub : w ∣ u * b := by
          rw [← h_wb]
          exact Nat.dvd_gcd (dvd_mul_right w b) hw_dvd
        have h_ua_wb : Nat.gcd (u * w) (u * b) = u * v := Nat.gcd_mul_left u w b
        rw [← h_ua_wb]
        exact Nat.dvd_gcd (dvd_mul_left w u) hw_dvd_ub
      exact ⟨(u, v), Finset.mem_product.mpr ⟨hu_mem, hv_mem⟩, Nat.dvd_antisymm huv_dvd_w hw_dvd_uv⟩
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
      have hu_dvd := (Nat.mem_divisors.mp hu).1
      have hv_dvd := (Nat.mem_divisors.mp hv).1
      have h_div_mul : (a * b) / (p.1 * p.2) = (a / p.1) * (b / p.2) :=
        (Nat.div_mul_div_comm hu_dvd hv_dvd).symm
      have hq_cop : Nat.Coprime (a / p.1) (b / p.2) :=
        (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hu_dvd)).coprime_dvd_right
          (Nat.div_dvd_of_dvd hv_dvd)
      rw [h_div_mul, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hq_cop]
      push_cast; ring

theorem umou_geom_sum_mul_pred (p n : ℕ) (hp1 : 1 ≤ p) :
    (Finset.range (n + 1)).sum (fun j => p ^ j) * (p - 1) + 1 = p ^ (n + 1) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one]
    omega
  | succ m ihm =>
    rw [Finset.sum_range_succ, add_mul, add_right_comm, ihm]
    calc
      p ^ (m + 1) + p ^ (m + 1) * (p - 1)
        = p ^ (m + 1) * (1 + (p - 1)) := by ring
      _ = p ^ (m + 1) * p := by congr 1; omega
      _ = p ^ (m + 1 + 1) := (pow_succ p (m + 1)).symm

theorem umou_sigma_one_mul_totient_le_sq (d : ℕ) :
    ArithmeticFunction.sigma 1 d * Nat.totient d ≤ d ^ 2 := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.totient_prime_pow hp hk]
    have h_geom := umou_geom_sum_mul_pred p k hp.one_le
    have h_le : (Finset.range (k + 1)).sum (fun j => p ^ j) * (p - 1) ≤ p ^ (k + 1) := by omega
    calc
      (Finset.range (k + 1)).sum (fun j => p ^ j) * (p ^ (k - 1) * (p - 1))
        = ((Finset.range (k + 1)).sum (fun j => p ^ j) * (p - 1)) * p ^ (k - 1) := by ring
      _ ≤ p ^ (k + 1) * p ^ (k - 1) := Nat.mul_le_mul_right _ h_le
      _ = p ^ ((k + 1) + (k - 1)) := (pow_add p (k + 1) (k - 1)).symm
      _ = (p ^ k) ^ 2 := by rw [← pow_mul]; congr 1; omega
  | coprime a b _ha _hb hcop iha ihb =>
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
        Nat.totient_mul hcop, mul_pow]
    calc
      (ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 b) *
          (Nat.totient a * Nat.totient b)
        = (ArithmeticFunction.sigma 1 a * Nat.totient a) *
            (ArithmeticFunction.sigma 1 b * Nat.totient b) := by ring
      _ ≤ (a ^ 2) * (b ^ 2) := Nat.mul_le_mul iha ihb

theorem umou_div_totient_le_of_dvd (d m : ℕ) (hm : 1 ≤ m) (hdvd : d ∣ m) :
    (d : ℝ) / (Nat.totient d : ℝ) ≤ (m : ℝ) / (Nat.totient m : ℝ) := by
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
  rw [umou_nat_div_totient_eq_prod_primeFactors d hd1,
      umou_nat_div_totient_eq_prod_primeFactors m hm]
  apply umou_real_prod_le_prod_of_subset_of_one_le _ (Nat.primeFactors_mono hdvd (by omega))
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  rw [one_le_div hpm1_pos]
  exact_mod_cast (by omega : p - 1 ≤ p)

theorem umou_le_of_cube_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 ≤ b ^ 3) :
    a ≤ b := by
  by_contra hgt
  have hlt : b < a := lt_of_not_ge hgt
  have h_diff : 0 < a ^ 3 - b ^ 3 := by
    have h_fac : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    rw [h_fac]
    exact mul_pos (by linarith) (by nlinarith)
  linarith

theorem umou_two_pow_omega_mul_div_totient_le_twelve_cbrt (m : ℕ) (hm : 1 ≤ m) :
    ((2 : ℝ) ^ (m.primeFactors.card)) * ((m : ℝ) / (Nat.totient m : ℝ)) ≤
      12 * ((m : ℝ) ^ (1 / 3 : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  apply umou_le_of_cube_le (by positivity) (by positivity)
  have h_rhs_cube : (12 * ((m : ℝ) ^ (1 / 3 : ℝ))) ^ 3 = 1728 * (m : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul (le_of_lt hm_pos)]
    have h_exp : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by push_cast; norm_num
    rw [h_exp, Real.rpow_one]; norm_num
  rw [h_rhs_cube]
  have h_lhs_prod :
      (((2 : ℝ) ^ (m.primeFactors.card)) * ((m : ℝ) / (Nat.totient m : ℝ))) ^ 3 =
        (m.primeFactors).prod (fun p : ℕ => (((2 * (p : ℝ)) / ((p - 1 : ℕ) : ℝ)) ^ 3)) := by
    rw [umou_nat_div_totient_eq_prod_primeFactors m hm, ← Finset.prod_const,
        ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p _hp; ring
  rw [h_lhs_prod]
  let exc : ℕ → ℝ := fun p =>
    if p = 2 then 32 else if p = 3 then 9 else if p = 5 then (25 / 8 : ℝ)
    else if p = 7 then (49 / 27 : ℝ) else 1
  have h_pt_exc :
      ∀ p ∈ m.primeFactors,
        (((2 * (p : ℝ)) / ((p - 1 : ℕ) : ℝ)) ^ 3) ≤ exc p * (p : ℝ) := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    by_cases hp2 : p = 2
    · subst hp2; dsimp [exc]; norm_num
    · by_cases hp3 : p = 3
      · subst hp3; dsimp [exc]; norm_num
      · by_cases hp5 : p = 5
        · subst hp5; dsimp [exc]; norm_num
        · by_cases hp7 : p = 7
          · subst hp7; dsimp [exc]; norm_num
          · have hp_ge2 : 2 ≤ p := hp_pr.two_le
            have hp_ge11 : 11 ≤ p := by
              by_contra hlt11
              have hc : p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
              rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact absurd hp_pr (by decide)
            dsimp [exc]
            simp only [hp2, hp3, hp5, hp7, ↓reduceIte, one_mul]
            have hp1 : 1 ≤ p := by omega
            have h_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
              rw [Nat.cast_sub hp1]; norm_num
            rw [h_sub, div_pow]
            have hp11_r : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge11
            have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
            have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            rw [div_le_iff₀ (pow_pos hpm1_pos 3)]
            nlinarith [sq_nonneg ((p : ℝ) - 11),
              mul_nonneg (show (0 : ℝ) ≤ (p : ℝ) - 11 by linarith) (sq_nonneg (p : ℝ))]
  have h_prod_exc :
      (m.primeFactors).prod (fun p : ℕ => (((2 * (p : ℝ)) / ((p - 1 : ℕ) : ℝ)) ^ 3)) ≤
        ((m.primeFactors).prod exc) * ((m.primeFactors).prod (fun p : ℕ => (p : ℝ))) := by
    rw [← Finset.prod_mul_distrib]
    exact umou_real_prod_le_prod m.primeFactors _ _ (fun _ _ => by positivity) h_pt_exc
  have h_exc_le : (m.primeFactors).prod exc ≤ 1728 := by
    have h_filt :
        (m.primeFactors).prod exc =
          ((m.primeFactors).filter (fun p => p ∈ ({2, 3, 5, 7} : Finset ℕ))).prod exc := by
      rw [← Finset.prod_filter_mul_prod_filter_not m.primeFactors
            (fun p => p ∈ ({2, 3, 5, 7} : Finset ℕ))]
      have h_rest :
          ((m.primeFactors).filter (fun p => p ∉ ({2, 3, 5, 7} : Finset ℕ))).prod exc = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        have hnot := (Finset.mem_filter.mp hp).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rcases hnot with ⟨h2, h3, h5, h7⟩
        simp [h2, h3, h5, h7]
      rw [h_rest, mul_one]
    rw [h_filt]
    have h_one_le : ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), (1 : ℝ) ≤ exc p := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> dsimp [exc] <;> norm_num
    calc
      ((m.primeFactors).filter (fun p => p ∈ ({2, 3, 5, 7} : Finset ℕ))).prod exc
        ≤ ({2, 3, 5, 7} : Finset ℕ).prod exc :=
          umou_real_prod_le_prod_of_subset_of_one_le exc
            (fun p hp => (Finset.mem_filter.mp hp).2) h_one_le
      _ = (4900 / 3 : ℝ) := by
          rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5, 7} : Finset ℕ)),
              Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7} : Finset ℕ)),
              Finset.prod_pair (by decide : (5 : ℕ) ≠ 7)]
          dsimp [exc]; norm_num
      _ ≤ 1728 := by norm_num
  have h_rad_le_m : (m.primeFactors).prod (fun p : ℕ => (p : ℝ)) ≤ (m : ℝ) := by
    have h_nat : ((m.primeFactors.prod id : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m))
    push_cast at h_nat
    exact h_nat
  have h_rad_nn : 0 ≤ (m.primeFactors).prod (fun p : ℕ => (p : ℝ)) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  calc
    (m.primeFactors).prod (fun p : ℕ => (((2 * (p : ℝ)) / ((p - 1 : ℕ) : ℝ)) ^ 3))
      ≤ ((m.primeFactors).prod exc) * ((m.primeFactors).prod (fun p : ℕ => (p : ℝ))) := h_prod_exc
    _ ≤ 1728 * (m : ℝ) := mul_le_mul h_exc_le h_rad_le_m h_rad_nn (by norm_num)

theorem umou_divisor_card_mul_div_totient_cube_le_cbrt (m : ℕ) (hm : 1 ≤ m) :
    ((m.divisors.card : ℝ)) * (((m : ℝ) / (Nat.totient m : ℝ)) ^ 3) ≤
      384 * ((m : ℝ) ^ (1 / 3 : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  apply umou_le_of_cube_le (by positivity) (by positivity)
  have h_rhs_cube : (384 * ((m : ℝ) ^ (1 / 3 : ℝ))) ^ 3 = (384 ^ 3 : ℝ) * (m : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul (le_of_lt hm_pos)]
    have h_exp : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by push_cast; norm_num
    rw [h_exp, Real.rpow_one]
  rw [h_rhs_cube]
  let cLoc : ℕ → ℝ := fun p =>
    if p = 2 then 4096
    else if p = 3 then (59049 / 512 : ℝ)
    else if p = 5 then (8 / 5 : ℝ) * ((5 / 4 : ℝ) ^ 9)
    else if p = 7 then (8 / 7 : ℝ) * ((7 / 6 : ℝ) ^ 9)
    else if p = 11 then (8 / 11 : ℝ) * ((11 / 10 : ℝ) ^ 9)
    else if p = 13 then (8 / 13 : ℝ) * ((13 / 12 : ℝ) ^ 9)
    else 1
  have h_cLoc_nn : ∀ p : ℕ, 0 ≤ cLoc p := by
    intro p; dsimp [cLoc]; split_ifs <;> norm_num
  have h_ind :
      ∀ a : ℕ, 1 ≤ a →
        (((ArithmeticFunction.sigma 0 a : ℝ) * (((a : ℝ) / (Nat.totient a : ℝ)) ^ 3)) ^ 3) ≤
          ((a.primeFactors).prod cLoc) * (a : ℝ) := by
    intro a
    induction a using Nat.recOnPosPrimePosCoprime with
    | zero => intro h0; omega
    | one => intro _; simp [ArithmeticFunction.sigma_one]
    | prime_pow p e hp he =>
      intro _
      rw [ArithmeticFunction.sigma_zero_apply_prime_pow hp,
          Nat.totient_prime_pow hp he, Nat.primeFactors_prime_pow (ne_of_gt he) hp,
          Finset.prod_singleton]
      have hp2 : 2 ≤ p := hp.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
      have h_ratio :
          (((p ^ e : ℕ) : ℝ) / (((p ^ (e - 1) * (p - 1) : ℕ) : ℝ))) =
            (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
        have h_pow_eq : (p ^ e : ℕ) = p ^ (e - 1) * p := by
          calc
            p ^ e = p ^ ((e - 1) + 1) := by congr 1; omega
            _ = p ^ (e - 1) * p := pow_succ p (e - 1)
        rw [h_pow_eq]; push_cast
        have hpe1_ne : (p : ℝ) ^ (e - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hp_pos)
        field_simp [hpe1_ne, ne_of_gt hpm1_pos]
      rw [h_ratio]
      have h_e_p2 : (((e + 1 : ℕ) : ℝ) ^ 3) ≤ 8 * ((2 : ℝ) ^ e) := by
        by_cases he1 : e = 1
        · subst he1; norm_num
        · by_cases he2 : e = 2
          · subst he2; norm_num
          · have he3 : 3 ≤ e := by omega
            set m_e : ℕ := e - 3
            have hm_eq : e = m_e + 3 := by omega
            rw [hm_eq]
            induction m_e with
            | zero => norm_num
            | succ j ihj =>
              have hj_r : (0 : ℝ) ≤ (j : ℝ) := by positivity
              have h_st : (((j + 1 + 3 + 1 : ℕ) : ℝ) ^ 3) ≤ 2 * (((j + 3 + 1 : ℕ) : ℝ) ^ 3) := by
                push_cast
                -- `2 * (j + 4)^3 - (j + 5)^3 = j^3 + 9 j^2 + 21 j + 3 > 0`
                nlinarith [sq_nonneg ((j : ℝ))]
              have h_pow2 : (2 : ℝ) ^ (j + 1 + 3) = 2 * ((2 : ℝ) ^ (j + 3)) := by
                rw [show j + 1 + 3 = (j + 3) + 1 by omega, pow_succ]; ring
              rw [h_pow2]
              linarith
      have h_e_p3 : (((e + 1 : ℕ) : ℝ) ^ 3) ≤ 3 * ((3 : ℝ) ^ e) := by
        by_cases he1 : e = 1
        · subst he1; norm_num
        · have he2 : 2 ≤ e := by omega
          set m_e : ℕ := e - 2
          have hm_eq : e = m_e + 2 := by omega
          rw [hm_eq]
          induction m_e with
          | zero => norm_num
          | succ j ihj =>
            have hj_r : (0 : ℝ) ≤ (j : ℝ) := by positivity
            have h_st : (((j + 1 + 2 + 1 : ℕ) : ℝ) ^ 3) ≤ 3 * (((j + 2 + 1 : ℕ) : ℝ) ^ 3) := by
              push_cast
              -- `3 * (j + 3)^3 - (j + 4)^3 = 2 j^3 + 15 j^2 + 33 j + 17 > 0`
              nlinarith [sq_nonneg ((j : ℝ))]
            have h_pow3 : (3 : ℝ) ^ (j + 1 + 2) = 3 * ((3 : ℝ) ^ (j + 2)) := by
              rw [show j + 1 + 2 = (j + 2) + 1 by omega, pow_succ]; ring
            rw [h_pow3]
            linarith
      have h_e_p5 : ∀ q : ℝ, 5 ≤ q → (((e + 1 : ℕ) : ℝ) ^ 3) ≤ (8 / q) * (q ^ e) := by
        intro q hq5
        have h_mul : (((e + 1 : ℕ) : ℝ) ^ 3) ≤ 8 * (q ^ (e - 1)) := by
          set m_e : ℕ := e - 1
          have hm_eq : e = m_e + 1 := by omega
          rw [hm_eq]
          induction m_e with
          | zero => norm_num
          | succ j ihj =>
            have hj_r : (0 : ℝ) ≤ (j : ℝ) := by positivity
            have h_st : (((j + 1 + 1 + 1 : ℕ) : ℝ) ^ 3) ≤ 5 * (((j + 1 + 1 : ℕ) : ℝ) ^ 3) := by
              push_cast
              nlinarith [sq_nonneg ((j : ℝ))]
            have h_st_q : (((j + 1 + 1 + 1 : ℕ) : ℝ) ^ 3) ≤ q * (((j + 1 + 1 : ℕ) : ℝ) ^ 3) :=
              le_trans h_st (mul_le_mul_of_nonneg_right hq5 (by positivity))
            calc
              (((j + 1 + 1 + 1 : ℕ) : ℝ) ^ 3)
                ≤ q * (((j + 1 + 1 : ℕ) : ℝ) ^ 3) := h_st_q
              _ ≤ q * (8 * (q ^ j)) := mul_le_mul_of_nonneg_left ihj (by linarith)
              _ = 8 * (q ^ (j + 1)) := by rw [pow_succ]; ring
        have hq_pow : q ^ e = q * (q ^ (e - 1)) := by
          conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hq_pow]
        have hq_ne : q ≠ 0 := by linarith
        have h_eq_r : (8 / q) * (q * q ^ (e - 1)) = 8 * q ^ (e - 1) := by
          field_simp [hq_ne]
        linarith
      have h_lhs_expand :
          (((e + 1 : ℕ) : ℝ) * (((p : ℝ) / ((p - 1 : ℕ) : ℝ)) ^ 3)) ^ 3 =
            (((e + 1 : ℕ) : ℝ) ^ 3) * (((p : ℝ) / ((p - 1 : ℕ) : ℝ)) ^ 9) := by ring
      rw [h_lhs_expand]
      have h_pe_cast : ((p ^ e : ℕ) : ℝ) = (p : ℝ) ^ e := Nat.cast_pow p e
      rw [h_pe_cast]
      by_cases hp_eq2 : p = 2
      · subst hp_eq2; change _ ≤ 4096 * ((2 : ℝ) ^ e); norm_num at h_e_p2 ⊢; linarith
      · by_cases hp_eq3 : p = 3
        · subst hp_eq3; change _ ≤ (59049 / 512 : ℝ) * ((3 : ℝ) ^ e); norm_num at h_e_p3 ⊢; linarith
        · by_cases hp_eq5 : p = 5
          · subst hp_eq5; change _ ≤ ((8 / 5 : ℝ) * ((5 / 4 : ℝ) ^ 9)) * ((5 : ℝ) ^ e)
            have h5 := h_e_p5 5 (by norm_num); norm_num at h5 ⊢; linarith
          · by_cases hp_eq7 : p = 7
            · subst hp_eq7; change _ ≤ ((8 / 7 : ℝ) * ((7 / 6 : ℝ) ^ 9)) * ((7 : ℝ) ^ e)
              have h7 := h_e_p5 7 (by norm_num); norm_num at h7 ⊢; linarith
            · by_cases hp_eq11 : p = 11
              · subst hp_eq11; change _ ≤ ((8 / 11 : ℝ) * ((11 / 10 : ℝ) ^ 9)) * ((11 : ℝ) ^ e)
                have h11 := h_e_p5 11 (by norm_num); norm_num at h11 ⊢; linarith
              · by_cases hp_eq13 : p = 13
                · subst hp_eq13; change _ ≤ ((8 / 13 : ℝ) * ((13 / 12 : ℝ) ^ 9)) * ((13 : ℝ) ^ e)
                  have h13 := h_e_p5 13 (by norm_num); norm_num at h13 ⊢; linarith
                · have hp17 : 17 ≤ p := by
                    by_contra hlt17
                    have hc : p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 12 ∨ p = 14 ∨ p = 15 ∨ p = 16 := by omega
                    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      exact absurd hp (by decide)
                  have hc17 : cLoc p = 1 := by
                    simp [cLoc, hp_eq2, hp_eq3, hp_eq5, hp_eq7, hp_eq11, hp_eq13]
                  change _ ≤ cLoc p * ((p : ℝ) ^ e)
                  rw [hc17, one_mul]
                  have hp17_r : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp17
                  have he17 := h_e_p5 (p : ℝ) (by linarith)
                  have hp1 : 1 ≤ p := by omega
                  have h_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
                    rw [Nat.cast_sub hp1]; norm_num
                  rw [h_sub]
                  have hpm1_r_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
                  have h_rat_nn : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) :=
                    div_nonneg (le_of_lt hp_pos) (le_of_lt hpm1_r_pos)
                  have h_rat_le : (p : ℝ) / ((p : ℝ) - 1) ≤ (17 / 16 : ℝ) := by
                    rw [div_le_div_iff₀ hpm1_r_pos (by norm_num)]; linarith
                  have h_pow9 : ((p : ℝ) / ((p : ℝ) - 1)) ^ 9 ≤ ((17 / 16 : ℝ) ^ 9) :=
                    pow_le_pow_left₀ h_rat_nn h_rat_le 9
                  have h_8_div : (8 / (p : ℝ)) * ((17 / 16 : ℝ) ^ 9) ≤ 1 := by
                    rw [div_mul_eq_mul_div, div_le_one hp_pos]
                    have h_num : (8 : ℝ) * ((17 / 16 : ℝ) ^ 9) ≤ 17 := by norm_num
                    linarith
                  have h_8pe_nn : (0 : ℝ) ≤ (8 / (p : ℝ)) * ((p : ℝ) ^ e) :=
                    mul_nonneg (div_nonneg (by norm_num) (le_of_lt hp_pos)) (pow_nonneg (le_of_lt hp_pos) e)
                  calc
                    (((e + 1 : ℕ) : ℝ) ^ 3) * (((p : ℝ) / ((p : ℝ) - 1)) ^ 9)
                      ≤ ((8 / (p : ℝ)) * ((p : ℝ) ^ e)) * ((17 / 16 : ℝ) ^ 9) :=
                          mul_le_mul he17 h_pow9 (pow_nonneg h_rat_nn 9) h_8pe_nn
                    _ = ((8 / (p : ℝ)) * ((17 / 16 : ℝ) ^ 9)) * ((p : ℝ) ^ e) := by ring
                    _ ≤ 1 * ((p : ℝ) ^ e) := mul_le_mul_of_nonneg_right h_8_div (by positivity)
                    _ = (p : ℝ) ^ e := one_mul _
    | coprime a b ha hb hcop iha ihb =>
      intro _
      have ha_ne0 : a ≠ 0 := by omega
      have hb_ne0 : b ≠ 0 := by omega
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
          Nat.totient_mul hcop,
          Nat.primeFactors_mul ha_ne0 hb_ne0,
          Finset.prod_union hcop.disjoint_primeFactors]
      push_cast
      have h_split :
          (((ArithmeticFunction.sigma 0 a : ℝ) * (ArithmeticFunction.sigma 0 b : ℝ)) *
            ((((a : ℝ) * (b : ℝ)) / ((Nat.totient a : ℝ) * (Nat.totient b : ℝ))) ^ 3)) ^ 3 =
          (((ArithmeticFunction.sigma 0 a : ℝ) * (((a : ℝ) / (Nat.totient a : ℝ)) ^ 3)) ^ 3) *
            (((ArithmeticFunction.sigma 0 b : ℝ) * (((b : ℝ) / (Nat.totient b : ℝ)) ^ 3)) ^ 3) := by
        have hta : (Nat.totient a : ℝ) ≠ 0 :=
          ne_of_gt (by exact_mod_cast (Nat.totient_pos.mpr (by omega)))
        have htb : (Nat.totient b : ℝ) ≠ 0 :=
          ne_of_gt (by exact_mod_cast (Nat.totient_pos.mpr (by omega)))
        field_simp [hta, htb]
      rw [h_split]
      calc
        (((ArithmeticFunction.sigma 0 a : ℝ) * (((a : ℝ) / (Nat.totient a : ℝ)) ^ 3)) ^ 3) *
            (((ArithmeticFunction.sigma 0 b : ℝ) * (((b : ℝ) / (Nat.totient b : ℝ)) ^ 3)) ^ 3)
          ≤ (((a.primeFactors).prod cLoc) * (a : ℝ)) *
              (((b.primeFactors).prod cLoc) * (b : ℝ)) :=
            mul_le_mul (iha (by omega)) (ihb (by omega)) (by positivity)
              (mul_nonneg (Finset.prod_nonneg (fun p _ => h_cLoc_nn p)) (by positivity))
        _ = ((a.primeFactors).prod cLoc * (b.primeFactors).prod cLoc) * ((a : ℝ) * (b : ℝ)) := by ring
  have h_cLoc_le : (m.primeFactors).prod cLoc ≤ (384 ^ 3 : ℝ) := by
    let S6 : Finset ℕ := {2, 3, 5, 7, 11, 13}
    have h_filt :
        (m.primeFactors).prod cLoc = ((m.primeFactors).filter (fun p => p ∈ S6)).prod cLoc := by
      rw [← Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun p => p ∈ S6)]
      have h_rest : ((m.primeFactors).filter (fun p => p ∉ S6)).prod cLoc = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        have hnot := (Finset.mem_filter.mp hp).2
        simp only [S6, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rcases hnot with ⟨h2, h3, h5, h7, h11, h13⟩
        simp [h2, h3, h5, h7, h11, h13]
      rw [h_rest, mul_one]
    rw [h_filt]
    have h_one_le : ∀ p ∈ S6, (1 : ℝ) ≤ cLoc p := by
      intro p hp
      simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [cLoc] <;> norm_num
    calc
      ((m.primeFactors).filter (fun p => p ∈ S6)).prod cLoc
        ≤ S6.prod cLoc :=
          umou_real_prod_le_prod_of_subset_of_one_le cLoc
            (fun p hp => (Finset.mem_filter.mp hp).2) h_one_le
      _ ≤ (384 ^ 3 : ℝ) := by
          dsimp [S6]
          rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5, 7, 11, 13} : Finset ℕ)),
              Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7, 11, 13} : Finset ℕ)),
              Finset.prod_insert (by decide : (5 : ℕ) ∉ ({7, 11, 13} : Finset ℕ)),
              Finset.prod_insert (by decide : (7 : ℕ) ∉ ({11, 13} : Finset ℕ)),
              Finset.prod_pair (by decide : (11 : ℕ) ≠ 13)]
          dsimp [cLoc]; norm_num
  have h_main := h_ind m hm
  rw [ArithmeticFunction.sigma_zero_apply] at h_main
  exact le_trans h_main (mul_le_mul_of_nonneg_right h_cLoc_le (by positivity))

/-- Theorem B2S2.2 (`umou_ramanujan_singular_series_tail_unconditional_bounds`) -/
theorem umou_ramanujan_singular_series_tail_unconditional_bounds :
    (∀ q m : ℕ, 1 ≤ q → 1 ≤ m →
      let d := Nat.gcd q m
      let r := q / d
      (¬ Squarefree r → umouRamanujanInt q m = 0) ∧
      |umouRamanujanInt q m| ≤ (ArithmeticFunction.sigma 1 d : ℤ) ∧
      (Squarefree q →
        umouRamanujanInt q m = ArithmeticFunction.moebius r * (Nat.totient d : ℤ) ∧
        |umouRamanujanInt q m| = (Nat.totient d : ℤ))) ∧
    (∀ m : ℕ, 1 ≤ m →
      ((2 : ℝ) ^ (m.primeFactors.card)) * ((m : ℝ) / (Nat.totient m : ℝ)) ≤
        12 * ((m : ℝ) ^ (1 / 3 : ℝ)) ∧
      ((m.divisors.card : ℝ)) * (((m : ℝ) / (Nat.totient m : ℝ)) ^ 3) ≤
        384 * ((m : ℝ) ^ (1 / 3 : ℝ))) ∧
    (∀ n P M : ℕ, 1 ≤ n → 1 ≤ P → P < M →
      (Finset.Icc (P + 1) M).sum
          (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) ≤
        (2352 / (125 * (P : ℝ))) * (((2 * n).divisors.card : ℝ)) *
          ((((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) ^ 3) ∧
      (Finset.Icc (P + 1) M).sum
          (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) ≤
        (903168 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ))) ∧
    (∀ n P : ℕ, 1 ≤ n → 1 ≤ P →
      Summable (fun q : {q : ℕ // P < q} =>
        |(umouRamanujanInt q.1 (2 * n) : ℝ)| / ((Nat.totient q.1 : ℝ) ^ 2)) ∧
      (∑' q : {q : ℕ // P < q},
        |(umouRamanujanInt q.1 (2 * n) : ℝ)| / ((Nat.totient q.1 : ℝ) ^ 2)) ≤
        (2352 / (125 * (P : ℝ))) * (((2 * n).divisors.card : ℝ)) *
          ((((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) ^ 3) ∧
      (∑' q : {q : ℕ // P < q},
        |(umouRamanujanInt q.1 (2 * n) : ℝ)| / ((Nat.totient q.1 : ℝ) ^ 2)) ≤
        (903168 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ))) ∧
    (∀ n P M : ℕ, 1 ≤ n → 1 ≤ P → P < M →
      ((Finset.Icc (P + 1) M).filter Squarefree).sum
          (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) ≤
        (2352 / (125 * (P : ℝ))) * ((2 : ℝ) ^ ((2 * n).primeFactors.card)) *
          (((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) ∧
      ((Finset.Icc (P + 1) M).filter Squarefree).sum
          (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) ≤
        (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ))) ∧
    (∀ n P : ℕ, 1 ≤ n → 1 ≤ P →
      Summable (fun q : {q : ℕ // P < q ∧ Squarefree q} =>
        |(umouRamanujanInt q.1 (2 * n) : ℝ)| / ((Nat.totient q.1 : ℝ) ^ 2)) ∧
      (∑' q : {q : ℕ // P < q ∧ Squarefree q},
        |(umouRamanujanInt q.1 (2 * n) : ℝ)| / ((Nat.totient q.1 : ℝ) ^ 2)) ≤
        (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ))) := by
  have h_kluyver :
      ∀ q m : ℕ, 1 ≤ q → 1 ≤ m →
        let d := Nat.gcd q m
        let r := q / d
        (¬ Squarefree r → umouRamanujanInt q m = 0) ∧
        |umouRamanujanInt q m| ≤ (ArithmeticFunction.sigma 1 d : ℤ) ∧
        (Squarefree q →
          umouRamanujanInt q m = ArithmeticFunction.moebius r * (Nat.totient d : ℤ) ∧
          |umouRamanujanInt q m| = (Nat.totient d : ℤ)) := by
    intro q m hq hm
    dsimp only
    set d : ℕ := Nat.gcd q m
    set r : ℕ := q / d
    have hd_dvd_q : d ∣ q := Nat.gcd_dvd_left q m
    have hq_eq : d * r = q := Nat.mul_div_cancel' hd_dvd_q
    have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left m (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro hnot_sq
      unfold umouRamanujanInt
      apply Finset.sum_eq_zero
      intro u hu
      have hu_dvd_d : u ∣ d := (Nat.mem_divisors.mp hu).1
      have hr_dvd_qu : r ∣ q / u := by
        rcases hu_dvd_d with ⟨v, hv⟩
        have h_qu : q / u = r * v := by
          have h1 : q = u * (r * v) := by rw [← hq_eq, hv]; ring
          have hu_pos : 0 < u := Nat.pos_of_mem_divisors hu
          rw [h1, Nat.mul_div_cancel_left _ hu_pos]
        exact ⟨v, h_qu⟩
      have hnot_qu : ¬ Squarefree (q / u) := fun hsq_qu => hnot_sq (hsq_qu.squarefree_of_dvd hr_dvd_qu)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_qu, mul_zero]
    · unfold umouRamanujanInt
      rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
      calc
        |(d.divisors).sum (fun u => (u : ℤ) * ArithmeticFunction.moebius (q / u))|
          ≤ (d.divisors).sum (fun u => |(u : ℤ) * ArithmeticFunction.moebius (q / u)|) :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ (d.divisors).sum (fun u => (u : ℤ)) := by
            apply Finset.sum_le_sum
            intro u _hu
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (u : ℤ))]
            have h_mu_le1 : |ArithmeticFunction.moebius (q / u)| ≤ 1 := by
              by_cases hsq : Squarefree (q / u)
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
            exact mul_le_of_le_one_right (by positivity) h_mu_le1
    · intro hsq_q
      have hsq_d : Squarefree d := hsq_q.squarefree_of_dvd hd_dvd_q
      have hsq_r : Squarefree r :=
        hsq_q.squarefree_of_dvd ⟨d, by rw [← hq_eq]; ring⟩
      have hcop_dr : Nat.Coprime d r := by
        rw [← hq_eq] at hsq_q
        by_contra hnot_cop
        set p : ℕ := (Nat.gcd d r).minFac
        have hp_pr : Nat.Prime p := Nat.minFac_prime hnot_cop
        have hp_d : p ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left d r)
        have hp_r : p ∣ r := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right d r)
        exact hp_pr.not_isUnit (hsq_q p (mul_dvd_mul hp_d hp_r))
      have h_eq_von : umouRamanujanInt q m = ArithmeticFunction.moebius r * (Nat.totient d : ℤ) := by
        rw [← umou_ramanujan_self_eq_totient_of_squarefree d hd1 hsq_d]
        unfold umouRamanujanInt
        have hd_def : Nat.gcd q m = d := rfl
        rw [hd_def, Nat.gcd_self, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        have hu_dvd : u ∣ d := (Nat.mem_divisors.mp hu).1
        have hu_pos : 0 < u := Nat.pos_of_mem_divisors hu
        have h_qu : q / u = (d / u) * r := by
          have h1 : q = u * ((d / u) * r) := by
            calc
              q = d * r := hq_eq.symm
              _ = (u * (d / u)) * r := by rw [Nat.mul_div_cancel' hu_dvd]
              _ = u * ((d / u) * r) := by ring
          rw [h1, Nat.mul_div_cancel_left _ hu_pos]
        have hdu_cop : Nat.Coprime (d / u) r := hcop_dr.coprime_dvd_left (Nat.div_dvd_of_dvd hu_dvd)
        rw [h_qu, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hdu_cop]
        ring
      have h_abs_mu : |ArithmeticFunction.moebius r| = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq_r, abs_pow, abs_neg, abs_one, one_pow]
      refine ⟨h_eq_von, ?_⟩
      rw [h_eq_von, abs_mul, h_abs_mu, one_mul, abs_of_nonneg (by positivity)]
  have h_full_fin :
      ∀ n P M : ℕ, 1 ≤ n → 1 ≤ P → P < M →
        (Finset.Icc (P + 1) M).sum
            (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) ≤
          (2352 / (125 * (P : ℝ))) * (((2 * n).divisors.card : ℝ)) *
            ((((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) ^ 3) ∧
        (Finset.Icc (P + 1) M).sum
            (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) ≤
          (903168 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ)) := by
    intro n P M hn hP hPM
    have h2n_ge1 : 1 ≤ 2 * n := by omega
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have h_part :
        (Finset.Icc (P + 1) M).sum
            (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) =
          ((2 * n).divisors).sum (fun d : ℕ =>
            ((Finset.Icc (P + 1) M).filter (fun q : ℕ => Nat.gcd q (2 * n) = d)).sum
              (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2))) := by
      symm
      rw [← Finset.sum_biUnion]
      · apply Finset.sum_congr
        · ext q
          simp only [Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨d, _hd, hq_icc, _hg⟩; exact hq_icc
          · intro hq_icc
            exact ⟨Nat.gcd q (2 * n), ⟨Nat.gcd_dvd_right q (2 * n), by omega⟩, hq_icc, rfl⟩
        · intros; rfl
      · intro d1 _hd1 d2 _hd2 hne
        exact Finset.disjoint_left.mpr (fun q hq1 hq2 =>
          hne ((Finset.mem_filter.mp hq1).2.symm.trans (Finset.mem_filter.mp hq2).2))
    have h_each_d :
        ∀ d ∈ (2 * n).divisors,
          ((Finset.Icc (P + 1) M).filter (fun q : ℕ => Nat.gcd q (2 * n) = d)).sum
              (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) ≤
            (2352 / (125 * (P : ℝ))) *
              ((((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) ^ 3) := by
      intro d hd
      have hd_dvd : d ∣ 2 * n := (Nat.mem_divisors.mp hd).1
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hphi_d_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by
        exact_mod_cast (Nat.totient_pos.mpr (by omega))
      set Q_d : Finset ℕ := (Finset.Icc (P + 1) M).filter (fun q : ℕ => Nat.gcd q (2 * n) = d)
      have h_pt_q :
          ∀ q ∈ Q_d,
            |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2) ≤
              ((ArithmeticFunction.sigma 1 d : ℝ) / ((Nat.totient d : ℝ) ^ 2)) *
                (1 / ((Nat.totient (q / d) : ℝ) ^ 2)) := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hq_icc, hgcd⟩
        have hq1 : 1 ≤ q := le_trans (by omega : 1 ≤ P + 1) (Finset.mem_Icc.mp hq_icc).1
        have h_c_bound : |(umouRamanujanInt q (2 * n) : ℝ)| ≤ (ArithmeticFunction.sigma 1 d : ℝ) := by
          have hz := (h_kluyver q (2 * n) hq1 h2n_ge1).2.1
          rw [hgcd] at hz
          exact_mod_cast hz
        have hd_dvd_q : d ∣ q := by rw [← hgcd]; exact Nat.gcd_dvd_left q (2 * n)
        have hq_eq : d * (q / d) = q := Nat.mul_div_cancel' hd_dvd_q
        have h_super : (Nat.totient d : ℝ) * (Nat.totient (q / d) : ℝ) ≤ (Nat.totient q : ℝ) := by
          have hn_sup := Nat.totient_super_multiplicative d (q / d)
          rw [hq_eq] at hn_sup
          exact_mod_cast hn_sup
        have h_rd_pos : 0 < q / d := by
          rcases Nat.eq_zero_or_pos (q / d) with he0 | hpos
          · rw [he0, mul_zero] at hq_eq; omega
          · exact hpos
        have hphi_r_pos : (0 : ℝ) < (Nat.totient (q / d) : ℝ) := by
          exact_mod_cast (Nat.totient_pos.mpr h_rd_pos)
        have h_sq_le :
            ((Nat.totient d : ℝ) ^ 2) * ((Nat.totient (q / d) : ℝ) ^ 2) ≤
              ((Nat.totient q : ℝ) ^ 2) := by
          have h1 : ((Nat.totient d : ℝ) * (Nat.totient (q / d) : ℝ)) ^ 2 ≤ (Nat.totient q : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h_super 2
          linarith [show ((Nat.totient d : ℝ) * (Nat.totient (q / d) : ℝ)) ^ 2 =
            ((Nat.totient d : ℝ) ^ 2) * ((Nat.totient (q / d) : ℝ) ^ 2) by ring]
        calc
          |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)
            ≤ (ArithmeticFunction.sigma 1 d : ℝ) / ((Nat.totient q : ℝ) ^ 2) :=
                div_le_div_of_nonneg_right h_c_bound (by positivity)
          _ ≤ (ArithmeticFunction.sigma 1 d : ℝ) /
                (((Nat.totient d : ℝ) ^ 2) * ((Nat.totient (q / d) : ℝ) ^ 2)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) h_sq_le
          _ = ((ArithmeticFunction.sigma 1 d : ℝ) / ((Nat.totient d : ℝ) ^ 2)) *
                (1 / ((Nat.totient (q / d) : ℝ) ^ 2)) := by ring
      have h_inj_r : Set.InjOn (fun q : ℕ => q / d) (Q_d : Set ℕ) := by
        intro q1 hq1 q2 hq2 h_eq
        dsimp only at h_eq
        have hd1' : d ∣ q1 := by
          rw [← (Finset.mem_filter.mp hq1).2]; exact Nat.gcd_dvd_left q1 (2 * n)
        have hd2' : d ∣ q2 := by
          rw [← (Finset.mem_filter.mp hq2).2]; exact Nat.gcd_dvd_left q2 (2 * n)
        calc
          q1 = d * (q1 / d) := (Nat.mul_div_cancel' hd1').symm
          _ = d * (q2 / d) := by rw [h_eq]
          _ = q2 := Nat.mul_div_cancel' hd2'
      have h_r_sub :
          Q_d.image (fun q : ℕ => q / d) ⊆
            (Finset.Icc 1 M).filter (fun r : ℕ => (P : ℝ) / (d : ℝ) < (r : ℝ)) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
        rcases Finset.mem_filter.mp hq with ⟨hq_icc, hgcd⟩
        rcases Finset.mem_Icc.mp hq_icc with ⟨hq_lo, hq_hi⟩
        have hd_q : d ∣ q := by rw [← hgcd]; exact Nat.gcd_dvd_left q (2 * n)
        have hq_eq : d * (q / d) = q := Nat.mul_div_cancel' hd_q
        have hr1 : 1 ≤ q / d := by
          rcases Nat.eq_zero_or_pos (q / d) with he0 | hpos
          · rw [he0, mul_zero] at hq_eq; omega
          · omega
        have hrM : q / d ≤ M := Nat.div_le_of_le_mul (by nlinarith)
        have hPr : (P : ℝ) / (d : ℝ) < ((q / d : ℕ) : ℝ) := by
          rw [div_lt_iff₀ hd_pos]
          have hq_r : ((q / d : ℕ) : ℝ) * (d : ℝ) = (q : ℝ) := by
            have hc : ((d * (q / d) : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast hq_eq
            push_cast at hc; linarith
          have hPq : (P : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : P < q)
          linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrM⟩, hPr⟩
      have h_sum_r :
          Q_d.sum (fun q : ℕ => 1 / ((Nat.totient (q / d) : ℝ) ^ 2)) ≤
            2352 / (125 * ((P : ℝ) / (d : ℝ))) := by
        have h_img_r :=
          Finset.sum_image (f := fun r : ℕ => 1 / ((Nat.totient r : ℝ) ^ 2))
            (s := Q_d) (g := fun q : ℕ => q / d) h_inj_r
        rw [← h_img_r]
        exact le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg h_r_sub (fun _ _ _ => by positivity))
          (umou_totient_inv_sq_tail_explicit_bound.2.2.2.2.1 ((P : ℝ) / (d : ℝ)) M (div_pos hP_pos hd_pos))
      have h_sig_le :
          (ArithmeticFunction.sigma 1 d : ℝ) / (d : ℝ) ≤ (d : ℝ) / (Nat.totient d : ℝ) := by
        rw [div_le_div_iff₀ hd_pos hphi_d_pos]
        have h_nat := umou_sigma_one_mul_totient_le_sq d
        have h_r : ((ArithmeticFunction.sigma 1 d * Nat.totient d : ℕ) : ℝ) ≤ ((d ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast h_nat
        push_cast at h_r
        linarith
      have h_d_le_2n := umou_div_totient_le_of_dvd d (2 * n) h2n_ge1 hd_dvd
      have h_sig_le_2n :
          (ArithmeticFunction.sigma 1 d : ℝ) / (d : ℝ) ≤
            ((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ) :=
        le_trans h_sig_le h_d_le_2n
      calc
        Q_d.sum (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2))
          ≤ ((ArithmeticFunction.sigma 1 d : ℝ) / ((Nat.totient d : ℝ) ^ 2)) *
              Q_d.sum (fun q : ℕ => 1 / ((Nat.totient (q / d) : ℝ) ^ 2)) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum h_pt_q
        _ ≤ ((ArithmeticFunction.sigma 1 d : ℝ) / ((Nat.totient d : ℝ) ^ 2)) *
              (2352 / (125 * ((P : ℝ) / (d : ℝ)))) :=
              mul_le_mul_of_nonneg_left h_sum_r (by positivity)
        _ = (2352 / (125 * (P : ℝ))) *
              (((ArithmeticFunction.sigma 1 d : ℝ) / (d : ℝ)) *
                (((d : ℝ) / (Nat.totient d : ℝ)) ^ 2)) := by
              field_simp [ne_of_gt hd_pos, ne_of_gt hP_pos, ne_of_gt hphi_d_pos]
        _ ≤ (2352 / (125 * (P : ℝ))) *
              ((((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) *
                ((((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) ^ 2)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul h_sig_le_2n
                (pow_le_pow_left₀ (by positivity) h_d_le_2n 2)
                (by positivity) (by positivity)
        _ = (2352 / (125 * (P : ℝ))) *
              ((((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) ^ 3) := by ring
    have h_b1 :
        (Finset.Icc (P + 1) M).sum
            (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) ≤
          (2352 / (125 * (P : ℝ))) * (((2 * n).divisors.card : ℝ)) *
            ((((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) ^ 3) := by
      rw [h_part]
      calc
        ((2 * n).divisors).sum (fun d : ℕ =>
          ((Finset.Icc (P + 1) M).filter (fun q : ℕ => Nat.gcd q (2 * n) = d)).sum
            (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)))
          ≤ ((2 * n).divisors).sum (fun _d =>
              (2352 / (125 * (P : ℝ))) *
                ((((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) ^ 3)) :=
            Finset.sum_le_sum h_each_d
        _ = (2352 / (125 * (P : ℝ))) * (((2 * n).divisors.card : ℝ)) *
              ((((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) ^ 3) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
    have h_pow_2n := umou_divisor_card_mul_div_totient_cube_le_cbrt (2 * n) h2n_ge1
    have h_b2 :
        (Finset.Icc (P + 1) M).sum
            (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) ≤
          (903168 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ)) := by
      have h_step :
          (2352 / (125 * (P : ℝ))) *
              ((((2 * n).divisors.card : ℝ)) *
                ((((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) ^ 3)) ≤
            (2352 / (125 * (P : ℝ))) * (384 * (((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left h_pow_2n (by positivity)
      have h_eq_c :
          (2352 / (125 * (P : ℝ))) * (384 * (((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ))) =
            (903168 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ)) := by
        field_simp [ne_of_gt hP_pos]; norm_num
      linarith
    exact ⟨h_b1, h_b2⟩
  have h_sq_fin :
      ∀ n P M : ℕ, 1 ≤ n → 1 ≤ P → P < M →
        ((Finset.Icc (P + 1) M).filter Squarefree).sum
            (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) ≤
          (2352 / (125 * (P : ℝ))) * ((2 : ℝ) ^ ((2 * n).primeFactors.card)) *
            (((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) ∧
        ((Finset.Icc (P + 1) M).filter Squarefree).sum
            (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) ≤
          (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ)) := by
    intro n P M hn hP hPM
    have h2n_ge1 : 1 ≤ 2 * n := by omega
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    set D_sq : Finset ℕ := ((2 * n).divisors).filter Squarefree
    set S_sq : Finset ℕ := (Finset.Icc (P + 1) M).filter Squarefree
    have h_part :
        S_sq.sum (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) =
          D_sq.sum (fun d : ℕ =>
            (S_sq.filter (fun q : ℕ => Nat.gcd q (2 * n) = d)).sum
              (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2))) := by
      symm
      rw [← Finset.sum_biUnion]
      · apply Finset.sum_congr
        · ext q
          simp only [S_sq, D_sq, Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨d, _hd, hq_s, _hg⟩; exact hq_s
          · rintro ⟨hq_icc, hsq_q⟩
            exact ⟨Nat.gcd q (2 * n),
              ⟨⟨Nat.gcd_dvd_right q (2 * n), by omega⟩, hsq_q.squarefree_of_dvd (Nat.gcd_dvd_left q (2 * n))⟩,
              ⟨hq_icc, hsq_q⟩, rfl⟩
        · intros; rfl
      · intro d1 _hd1 d2 _hd2 hne
        exact Finset.disjoint_left.mpr (fun q hq1 hq2 =>
          hne ((Finset.mem_filter.mp hq1).2.symm.trans (Finset.mem_filter.mp hq2).2))
    have h_each_d :
        ∀ d ∈ D_sq,
          (S_sq.filter (fun q : ℕ => Nat.gcd q (2 * n) = d)).sum
              (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) ≤
            (2352 / (125 * (P : ℝ))) *
              (((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_div, _hsq_d⟩
      have hd_dvd : d ∣ 2 * n := (Nat.mem_divisors.mp hd_div).1
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_div
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hphi_d_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by
        exact_mod_cast (Nat.totient_pos.mpr (by omega))
      set Q_d : Finset ℕ := S_sq.filter (fun q : ℕ => Nat.gcd q (2 * n) = d)
      have h_pt_q :
          ∀ q ∈ Q_d,
            |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2) ≤
              (1 / (Nat.totient d : ℝ)) * (1 / ((Nat.totient (q / d) : ℝ) ^ 2)) := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hq_s, hgcd⟩
        rcases Finset.mem_filter.mp hq_s with ⟨hq_icc, hsq_q⟩
        have hq1 : 1 ≤ q := le_trans (by omega : 1 ≤ P + 1) (Finset.mem_Icc.mp hq_icc).1
        have h_c_eq : |(umouRamanujanInt q (2 * n) : ℝ)| = (Nat.totient d : ℝ) := by
          have hz := ((h_kluyver q (2 * n) hq1 h2n_ge1).2.2 hsq_q).2
          rw [hgcd] at hz
          exact_mod_cast hz
        have hd_q : d ∣ q := by rw [← hgcd]; exact Nat.gcd_dvd_left q (2 * n)
        have hq_eq : d * (q / d) = q := Nat.mul_div_cancel' hd_q
        have h_super : (Nat.totient d : ℝ) * (Nat.totient (q / d) : ℝ) ≤ (Nat.totient q : ℝ) := by
          have hn_sup := Nat.totient_super_multiplicative d (q / d)
          rw [hq_eq] at hn_sup
          exact_mod_cast hn_sup
        have h_rd_pos : 0 < q / d := by
          rcases Nat.eq_zero_or_pos (q / d) with he0 | hpos
          · rw [he0, mul_zero] at hq_eq; omega
          · exact hpos
        have hphi_r_pos : (0 : ℝ) < (Nat.totient (q / d) : ℝ) := by
          exact_mod_cast (Nat.totient_pos.mpr h_rd_pos)
        have h_sq_le :
            ((Nat.totient d : ℝ) ^ 2) * ((Nat.totient (q / d) : ℝ) ^ 2) ≤
              ((Nat.totient q : ℝ) ^ 2) := by
          have h1 : ((Nat.totient d : ℝ) * (Nat.totient (q / d) : ℝ)) ^ 2 ≤ (Nat.totient q : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h_super 2
          linarith [show ((Nat.totient d : ℝ) * (Nat.totient (q / d) : ℝ)) ^ 2 =
            ((Nat.totient d : ℝ) ^ 2) * ((Nat.totient (q / d) : ℝ) ^ 2) by ring]
        rw [h_c_eq]
        calc
          (Nat.totient d : ℝ) / ((Nat.totient q : ℝ) ^ 2)
            ≤ (Nat.totient d : ℝ) /
                (((Nat.totient d : ℝ) ^ 2) * ((Nat.totient (q / d) : ℝ) ^ 2)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) h_sq_le
          _ = (1 / (Nat.totient d : ℝ)) * (1 / ((Nat.totient (q / d) : ℝ) ^ 2)) := by
                field_simp [ne_of_gt hphi_d_pos]
      have h_inj_r : Set.InjOn (fun q : ℕ => q / d) (Q_d : Set ℕ) := by
        intro q1 hq1 q2 hq2 h_eq
        dsimp only at h_eq
        have hd1' : d ∣ q1 := by
          rw [← (Finset.mem_filter.mp hq1).2]; exact Nat.gcd_dvd_left q1 (2 * n)
        have hd2' : d ∣ q2 := by
          rw [← (Finset.mem_filter.mp hq2).2]; exact Nat.gcd_dvd_left q2 (2 * n)
        calc
          q1 = d * (q1 / d) := (Nat.mul_div_cancel' hd1').symm
          _ = d * (q2 / d) := by rw [h_eq]
          _ = q2 := Nat.mul_div_cancel' hd2'
      have h_r_sub :
          Q_d.image (fun q : ℕ => q / d) ⊆
            (Finset.Icc 1 M).filter (fun r : ℕ => (P : ℝ) / (d : ℝ) < (r : ℝ)) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
        rcases Finset.mem_filter.mp hq with ⟨hq_s, hgcd⟩
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hq_s).1 with ⟨hq_lo, hq_hi⟩
        have hd_q : d ∣ q := by rw [← hgcd]; exact Nat.gcd_dvd_left q (2 * n)
        have hq_eq : d * (q / d) = q := Nat.mul_div_cancel' hd_q
        have hr1 : 1 ≤ q / d := by
          rcases Nat.eq_zero_or_pos (q / d) with he0 | hpos
          · rw [he0, mul_zero] at hq_eq; omega
          · omega
        have hrM : q / d ≤ M := Nat.div_le_of_le_mul (by nlinarith)
        have hPr : (P : ℝ) / (d : ℝ) < ((q / d : ℕ) : ℝ) := by
          rw [div_lt_iff₀ hd_pos]
          have hq_r : ((q / d : ℕ) : ℝ) * (d : ℝ) = (q : ℝ) := by
            have hc : ((d * (q / d) : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast hq_eq
            push_cast at hc; linarith
          have hPq : (P : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : P < q)
          linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrM⟩, hPr⟩
      have h_sum_r :
          Q_d.sum (fun q : ℕ => 1 / ((Nat.totient (q / d) : ℝ) ^ 2)) ≤
            2352 / (125 * ((P : ℝ) / (d : ℝ))) := by
        have h_img_r :=
          Finset.sum_image (f := fun r : ℕ => 1 / ((Nat.totient r : ℝ) ^ 2))
            (s := Q_d) (g := fun q : ℕ => q / d) h_inj_r
        rw [← h_img_r]
        exact le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg h_r_sub (fun _ _ _ => by positivity))
          (umou_totient_inv_sq_tail_explicit_bound.2.2.2.2.1 ((P : ℝ) / (d : ℝ)) M (div_pos hP_pos hd_pos))
      calc
        Q_d.sum (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2))
          ≤ (1 / (Nat.totient d : ℝ)) * Q_d.sum (fun q : ℕ => 1 / ((Nat.totient (q / d) : ℝ) ^ 2)) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum h_pt_q
        _ ≤ (1 / (Nat.totient d : ℝ)) * (2352 / (125 * ((P : ℝ) / (d : ℝ)))) :=
              mul_le_mul_of_nonneg_left h_sum_r (by positivity)
        _ = (2352 / (125 * (P : ℝ))) * ((d : ℝ) / (Nat.totient d : ℝ)) := by
              field_simp [ne_of_gt hd_pos, ne_of_gt hP_pos, ne_of_gt hphi_d_pos]
        _ ≤ (2352 / (125 * (P : ℝ))) *
              (((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (umou_div_totient_le_of_dvd d (2 * n) h2n_ge1 hd_dvd) (by positivity)
    have h_card_Dsq : (D_sq.card : ℝ) ≤ (2 : ℝ) ^ ((2 * n).primeFactors.card) := by
      have h_inj_pf : Set.InjOn (fun d : ℕ => d.primeFactors) (D_sq : Set ℕ) := by
        intro d1 hd1 d2 hd2 h_eq
        dsimp only at h_eq
        have hsq1 := (Finset.mem_filter.mp hd1).2
        have hsq2 := (Finset.mem_filter.mp hd2).2
        calc
          d1 = d1.primeFactors.prod id := (Nat.prod_primeFactors_of_squarefree hsq1).symm
          _ = d2.primeFactors.prod id := by rw [h_eq]
          _ = d2 := Nat.prod_primeFactors_of_squarefree hsq2
      have h_sub_ps : D_sq.image (fun d => d.primeFactors) ⊆ ((2 * n).primeFactors).powerset := by
        intro T hT
        rcases Finset.mem_image.mp hT with ⟨d, hd, rfl⟩
        rw [Finset.mem_powerset]
        exact Nat.primeFactors_mono (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 (by omega)
      have h_nat_le : D_sq.card ≤ 2 ^ ((2 * n).primeFactors.card) := by
        calc
          D_sq.card = (D_sq.image (fun d => d.primeFactors)).card :=
            (Finset.card_image_of_injOn h_inj_pf).symm
          _ ≤ (((2 * n).primeFactors).powerset).card := Finset.card_le_card h_sub_ps
          _ = 2 ^ ((2 * n).primeFactors.card) := Finset.card_powerset _
      exact_mod_cast h_nat_le
    have h_b1 :
        S_sq.sum (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) ≤
          (2352 / (125 * (P : ℝ))) * ((2 : ℝ) ^ ((2 * n).primeFactors.card)) *
            (((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) := by
      rw [h_part]
      calc
        D_sq.sum (fun d : ℕ =>
          (S_sq.filter (fun q : ℕ => Nat.gcd q (2 * n) = d)).sum
            (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)))
          ≤ D_sq.sum (fun _d =>
              (2352 / (125 * (P : ℝ))) * (((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ))) :=
            Finset.sum_le_sum h_each_d
        _ = (D_sq.card : ℝ) *
              ((2352 / (125 * (P : ℝ))) * (((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ ((2 * n).primeFactors.card)) *
              ((2352 / (125 * (P : ℝ))) * (((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ))) :=
            mul_le_mul_of_nonneg_right h_card_Dsq (by positivity)
        _ = (2352 / (125 * (P : ℝ))) * ((2 : ℝ) ^ ((2 * n).primeFactors.card)) *
              (((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) := by ring
    have h_12 := umou_two_pow_omega_mul_div_totient_le_twelve_cbrt (2 * n) h2n_ge1
    have h_b2 :
        S_sq.sum (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) ≤
          (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ)) := by
      have h_st :
          (2352 / (125 * (P : ℝ))) *
              (((2 : ℝ) ^ ((2 * n).primeFactors.card)) *
                (((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ))) ≤
            (2352 / (125 * (P : ℝ))) * (12 * (((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left h_12 (by positivity)
      have h_c :
          (2352 / (125 * (P : ℝ))) * (12 * (((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ))) =
            (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ)) := by
        field_simp [ne_of_gt hP_pos]; norm_num
      linarith
    exact ⟨h_b1, h_b2⟩
  refine ⟨h_kluyver,
    fun m hm => ⟨umou_two_pow_omega_mul_div_totient_le_twelve_cbrt m hm,
                 umou_divisor_card_mul_div_totient_cube_le_cbrt m hm⟩,
    h_full_fin, ?_, h_sq_fin, ?_⟩
  · intro n P hn hP
    have h_nn :
        (0 : {q : ℕ // P < q} → ℝ) ≤
          (fun q => |(umouRamanujanInt q.1 (2 * n) : ℝ)| / ((Nat.totient q.1 : ℝ) ^ 2)) :=
      fun _ => by positivity
    have h_u1 :
        ∀ u : Finset {q : ℕ // P < q},
          u.sum (fun q => |(umouRamanujanInt q.1 (2 * n) : ℝ)| / ((Nat.totient q.1 : ℝ) ^ 2)) ≤
            (2352 / (125 * (P : ℝ))) * (((2 * n).divisors.card : ℝ)) *
              ((((2 * n : ℕ) : ℝ) / (Nat.totient (2 * n) : ℝ)) ^ 3) := by
      intro u
      set M : ℕ := max (P + 1) (u.sup Subtype.val)
      have hPM : P < M := lt_of_lt_of_le (Nat.lt_succ_self P) (le_max_left _ _)
      have h_inj : Set.InjOn Subtype.val (u : Set {q : ℕ // P < q}) :=
        fun _ _ _ _ h => Subtype.ext h
      have h_img :=
        Finset.sum_image
          (f := fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2))
          (s := u) (g := Subtype.val) h_inj
      rw [← h_img]
      have h_sub : u.image Subtype.val ⊆ Finset.Icc (P + 1) M := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
        exact Finset.mem_Icc.mpr ⟨x.2, le_trans (Finset.le_sup hx) (le_max_right _ _)⟩
      exact le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => by positivity))
        (h_full_fin n P M hn hP hPM).1
    have h_u2 :
        ∀ u : Finset {q : ℕ // P < q},
          u.sum (fun q => |(umouRamanujanInt q.1 (2 * n) : ℝ)| / ((Nat.totient q.1 : ℝ) ^ 2)) ≤
            (903168 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ)) := by
      intro u
      set M : ℕ := max (P + 1) (u.sup Subtype.val)
      have hPM : P < M := lt_of_lt_of_le (Nat.lt_succ_self P) (le_max_left _ _)
      have h_inj : Set.InjOn Subtype.val (u : Set {q : ℕ // P < q}) :=
        fun _ _ _ _ h => Subtype.ext h
      have h_img :=
        Finset.sum_image
          (f := fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2))
          (s := u) (g := Subtype.val) h_inj
      rw [← h_img]
      have h_sub : u.image Subtype.val ⊆ Finset.Icc (P + 1) M := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
        exact Finset.mem_Icc.mpr ⟨x.2, le_trans (Finset.le_sup hx) (le_max_right _ _)⟩
      exact le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => by positivity))
        (h_full_fin n P M hn hP hPM).2
    exact ⟨summable_of_sum_le h_nn h_u1,
      Real.tsum_le_of_sum_le h_nn h_u1,
      Real.tsum_le_of_sum_le h_nn h_u2⟩
  · intro n P hn hP
    have h_nn :
        (0 : {q : ℕ // P < q ∧ Squarefree q} → ℝ) ≤
          (fun q => |(umouRamanujanInt q.1 (2 * n) : ℝ)| / ((Nat.totient q.1 : ℝ) ^ 2)) :=
      fun _ => by positivity
    have h_u :
        ∀ u : Finset {q : ℕ // P < q ∧ Squarefree q},
          u.sum (fun q => |(umouRamanujanInt q.1 (2 * n) : ℝ)| / ((Nat.totient q.1 : ℝ) ^ 2)) ≤
            (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ)) := by
      intro u
      set M : ℕ := max (P + 1) (u.sup Subtype.val)
      have hPM : P < M := lt_of_lt_of_le (Nat.lt_succ_self P) (le_max_left _ _)
      have h_inj : Set.InjOn Subtype.val (u : Set {q : ℕ // P < q ∧ Squarefree q}) :=
        fun _ _ _ _ h => Subtype.ext h
      have h_img :=
        Finset.sum_image
          (f := fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2))
          (s := u) (g := Subtype.val) h_inj
      rw [← h_img]
      have h_sub : u.image Subtype.val ⊆ (Finset.Icc (P + 1) M).filter Squarefree := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨x.2.1, le_trans (Finset.le_sup hx) (le_max_right _ _)⟩, x.2.2⟩
      exact le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => by positivity))
        (h_sq_fin n P M hn hP hPM).2
    exact ⟨summable_of_sum_le h_nn h_u, Real.tsum_le_of_sum_le h_nn h_u⟩

/-! ## Section 3: Farey Modulus-Truncated Singular Series vs. Euler Product & Infinite Singular Series `≥ 315 / 256` -/

def umouModulusTruncatedSingularSeries (n P : ℕ) : ℚ :=
  ((Finset.Icc 1 P).filter Squarefree).sum
    (fun q => (umouRamanujanInt q (2 * n) : ℚ) / ((Nat.totient q : ℚ) ^ 2))

noncomputable def umouSingularSeriesTerm (n q : ℕ) : ℝ :=
  if 1 ≤ q ∧ Squarefree q then
    (umouRamanujanInt q (2 * n) : ℝ) / ((Nat.totient q : ℝ) ^ 2)
  else 0

noncomputable def umouInfiniteSingularSeries (n : ℕ) : ℝ :=
  ∑' q : ℕ, umouSingularSeriesTerm n q

noncomputable def umouMaxEulerAtCutoff (P : ℕ) : ℝ :=
  ((Finset.Icc 2 P).filter Nat.Prime).prod (fun p : ℕ => (p : ℝ) / ((p - 1 : ℕ) : ℝ))

theorem umou_ramanujan_mul_of_coprime_squarefree
    (q1 q2 m : ℕ) (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (hm : 1 ≤ m)
    (hsq1 : Squarefree q1) (hsq2 : Squarefree q2) (hcop : Nat.Coprime q1 q2) :
    umouRamanujanInt (q1 * q2) m = umouRamanujanInt q1 m * umouRamanujanInt q2 m := by
  have hsq12 : Squarefree (q1 * q2) := (Nat.squarefree_mul hcop).mpr ⟨hsq1, hsq2⟩
  have hq12 : 1 ≤ q1 * q2 := Nat.mul_pos hq1 hq2
  have hv1 := ((umou_ramanujan_singular_series_tail_unconditional_bounds.1 q1 m hq1 hm).2.2 hsq1).1
  have hv2 := ((umou_ramanujan_singular_series_tail_unconditional_bounds.1 q2 m hq2 hm).2.2 hsq2).1
  have hv12 := ((umou_ramanujan_singular_series_tail_unconditional_bounds.1 (q1 * q2) m hq12 hm).2.2 hsq12).1
  have hgcd_mul : Nat.gcd (q1 * q2) m = Nat.gcd q1 m * Nat.gcd q2 m := by
    rw [Nat.gcd_comm (q1 * q2) m, hcop.gcd_mul m, Nat.gcd_comm m q1, Nat.gcd_comm m q2]
  have hd1_dvd : Nat.gcd q1 m ∣ q1 := Nat.gcd_dvd_left q1 m
  have hd2_dvd : Nat.gcd q2 m ∣ q2 := Nat.gcd_dvd_left q2 m
  have hd_cop : Nat.Coprime (Nat.gcd q1 m) (Nat.gcd q2 m) :=
    (hcop.coprime_dvd_left hd1_dvd).coprime_dvd_right hd2_dvd
  have hr_mul : (q1 * q2) / (Nat.gcd q1 m * Nat.gcd q2 m) =
      (q1 / Nat.gcd q1 m) * (q2 / Nat.gcd q2 m) :=
    (Nat.div_mul_div_comm hd1_dvd hd2_dvd).symm
  have hr_cop : Nat.Coprime (q1 / Nat.gcd q1 m) (q2 / Nat.gcd q2 m) :=
    (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd1_dvd)).coprime_dvd_right (Nat.div_dvd_of_dvd hd2_dvd)
  rw [hv12, hv1, hv2, hgcd_mul, hr_mul,
      Nat.totient_mul hd_cop,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hr_cop]
  push_cast; ring

theorem umou_euler_singular_series_rat_eq_powerset_sum (n P : ℕ) (hn : 1 ≤ n) :
    umouEulerSingularSeriesRat n P =
      (((Finset.Icc 2 P).filter Nat.Prime).powerset).sum
        (fun T => (umouRamanujanInt (T.prod id) (2 * n) : ℚ) /
          ((Nat.totient (T.prod id) : ℚ) ^ 2)) := by
  have h2n : 1 ≤ 2 * n := by omega
  unfold umouEulerSingularSeriesRat umouLocalRamanujanFactor
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro T hT
  have hT_pr : ∀ p ∈ T, Nat.Prime p :=
    fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).2
  induction T using Finset.induction_on with
  | empty => simp [umouRamanujanInt]
  | @insert p s hp_not ih =>
    have hp_pr : Nat.Prime p := hT_pr p (Finset.mem_insert_self p s)
    have hs_pr : ∀ q ∈ s, Nat.Prime q := fun q hq => hT_pr q (Finset.mem_insert_of_mem hq)
    rcases umou_prod_primes_squarefree_and_primeFactors s hs_pr with ⟨hs_pos, hs_sq, hs_pf⟩
    have h_not_dvd : ¬ (p ∣ s.prod id) := by
      intro hd
      have hmem : p ∈ (s.prod id).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_pr, hd, ne_of_gt hs_pos⟩
      rw [hs_pf] at hmem
      exact hp_not hmem
    have h_cop : Nat.Coprime p (s.prod id) := hp_pr.coprime_iff_not_dvd.mpr h_not_dvd
    rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not,
        ih (Finset.mem_powerset.mpr (fun q hq => Finset.mem_powerset.mp hT (Finset.mem_insert_of_mem hq))) hs_pr]
    change _ = (umouRamanujanInt (p * s.prod id) (2 * n) : ℚ) / ((Nat.totient (p * s.prod id) : ℚ) ^ 2)
    rw [umou_ramanujan_mul_of_coprime_squarefree p (s.prod id) (2 * n)
          hp_pr.one_le hs_pos h2n hp_pr.squarefree hs_sq h_cop,
        Nat.totient_mul h_cop]
    push_cast; ring

theorem umou_modulus_truncated_sub_euler_abs_le (n P : ℕ) (hn : 1 ≤ n) (hP2 : 2 ≤ P) :
    |(umouModulusTruncatedSingularSeries n P : ℝ) - umouEulerSingularSeries P n| ≤
      (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ)) := by
  have hP1 : 1 ≤ P := by omega
  rw [← (umou_kluyver_local_product_eq_euler_singular_series.2.2.2.1 n P hP2).2,
      umou_euler_singular_series_rat_eq_powerset_sum n P hn]
  set P_set : Finset ℕ := (Finset.Icc 2 P).filter Nat.Prime
  have h_inj_prod :
      Set.InjOn (fun T : Finset ℕ => T.prod id)
        ((P_set.powerset : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro T1 hT1 T2 hT2 h_eq
    dsimp only at h_eq
    have h1 := (umou_prod_primes_squarefree_and_primeFactors T1
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT1 hp)).2)).2.2
    have h2 := (umou_prod_primes_squarefree_and_primeFactors T2
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT2 hp)).2)).2.2
    rw [← h1, h_eq, h2]
  set S_smooth : Finset ℕ := P_set.powerset.image (fun T => T.prod id)
  have h_euler_sum :
      ((P_set.powerset.sum
        (fun T => (umouRamanujanInt (T.prod id) (2 * n) : ℚ) /
          ((Nat.totient (T.prod id) : ℚ) ^ 2)) : ℚ) : ℝ) =
      S_smooth.sum (fun q : ℕ => (umouRamanujanInt q (2 * n) : ℝ) / ((Nat.totient q : ℝ) ^ 2)) := by
    have h_q :
        P_set.powerset.sum
            (fun T => (umouRamanujanInt (T.prod id) (2 * n) : ℚ) /
              ((Nat.totient (T.prod id) : ℚ) ^ 2)) =
          S_smooth.sum (fun q : ℕ => (umouRamanujanInt q (2 * n) : ℚ) / ((Nat.totient q : ℚ) ^ 2)) :=
      (Finset.sum_image
        (f := fun q : ℕ => (umouRamanujanInt q (2 * n) : ℚ) / ((Nat.totient q : ℚ) ^ 2))
        (s := P_set.powerset) (g := fun T : Finset ℕ => T.prod id) h_inj_prod).symm
    rw [h_q]
    push_cast; rfl
  rw [h_euler_sum]
  set S_mod : Finset ℕ := (Finset.Icc 1 P).filter Squarefree
  have h_mod_cast :
      (umouModulusTruncatedSingularSeries n P : ℝ) =
        S_mod.sum (fun q : ℕ => (umouRamanujanInt q (2 * n) : ℝ) / ((Nat.totient q : ℝ) ^ 2)) := by
    unfold umouModulusTruncatedSingularSeries
    push_cast; rfl
  rw [h_mod_cast]
  have h_sub_mod : S_mod ⊆ S_smooth := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_icc, hsq_q⟩
    rcases Finset.mem_Icc.mp hq_icc with ⟨hq1, hqP⟩
    rw [Finset.mem_image]
    refine ⟨q.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hsq_q⟩
    rw [Finset.mem_powerset]
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_le : p ≤ P := le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) hqP
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, hp_le⟩, hp_pr⟩
  have h_diff_eq :
      S_mod.sum (fun q : ℕ => (umouRamanujanInt q (2 * n) : ℝ) / ((Nat.totient q : ℝ) ^ 2)) -
        S_smooth.sum (fun q : ℕ => (umouRamanujanInt q (2 * n) : ℝ) / ((Nat.totient q : ℝ) ^ 2)) =
      - ((S_smooth \ S_mod).sum
          (fun q : ℕ => (umouRamanujanInt q (2 * n) : ℝ) / ((Nat.totient q : ℝ) ^ 2))) := by
    have h_split := Finset.sum_sdiff h_sub_mod
      (f := fun q : ℕ => (umouRamanujanInt q (2 * n) : ℝ) / ((Nat.totient q : ℝ) ^ 2))
    linarith
  rw [h_diff_eq, abs_neg]
  set M_hi : ℕ := max (P + 1) (S_smooth.sup id)
  have hPM_hi : P < M_hi := lt_of_lt_of_le (Nat.lt_succ_self P) (le_max_left _ _)
  have h_sdiff_sub : S_smooth \ S_mod ⊆ (Finset.Icc (P + 1) M_hi).filter Squarefree := by
    intro q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hq_sm, hq_not_mod⟩
    rcases Finset.mem_image.mp hq_sm with ⟨T, hT, rfl⟩
    have hT_pr : ∀ p ∈ T, Nat.Prime p :=
      fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).2
    rcases umou_prod_primes_squarefree_and_primeFactors T hT_pr with ⟨hq_pos, hsq_q, _⟩
    have h_gt_P : P < T.prod id := by
      by_contra hle
      exact hq_not_mod (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, le_of_not_gt hle⟩, hsq_q⟩)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨h_gt_P, le_trans (Finset.le_sup (f := id) hq_sm) (le_max_right _ _)⟩, hsq_q⟩
  calc
    |(S_smooth \ S_mod).sum
        (fun q : ℕ => (umouRamanujanInt q (2 * n) : ℝ) / ((Nat.totient q : ℝ) ^ 2))|
      ≤ (S_smooth \ S_mod).sum
          (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) := by
          calc
            |(S_smooth \ S_mod).sum
                (fun q : ℕ => (umouRamanujanInt q (2 * n) : ℝ) / ((Nat.totient q : ℝ) ^ 2))|
              ≤ (S_smooth \ S_mod).sum
                  (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ) / ((Nat.totient q : ℝ) ^ 2)|) :=
                Finset.abs_sum_le_sum_abs _ _
            _ = (S_smooth \ S_mod).sum
                  (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) := by
                apply Finset.sum_congr rfl
                intro q _hq
                rw [abs_div, abs_of_nonneg (sq_nonneg (Nat.totient q : ℝ))]
    _ ≤ ((Finset.Icc (P + 1) M_hi).filter Squarefree).sum
          (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg h_sdiff_sub (fun _ _ _ => by positivity)
    _ ≤ (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ)) :=
        (umou_ramanujan_singular_series_tail_unconditional_bounds.2.2.2.2.1 n P M_hi hn hP1 hPM_hi).2

/-- Elementary `1 / P → 0` limit helper: if `L - S ≤ C / P` for all `P ≥ P₀` (`P₀ ≥ 1`, `C ≥ 0`), then `L ≤ S`. -/
theorem umou_le_of_sub_le_div_for_all_large_nat
    (L S C : ℝ) (P₀ : ℕ) (hP₀ : 1 ≤ P₀) (_hC : 0 ≤ C)
    (h_bound : ∀ P : ℕ, P₀ ≤ P → L - S ≤ C / (P : ℝ)) :
    L ≤ S := by
  by_contra h_not
  have h_diff_pos : 0 < L - S := by linarith
  set P : ℕ := max P₀ (Nat.floor (C / (L - S)) + 1)
  have hP_ge : P₀ ≤ P := le_max_left _ _
  have hP_pos : (0 : ℝ) < (P : ℝ) := by
    have hp1 : 1 ≤ P := le_trans hP₀ hP_ge
    exact_mod_cast (by omega : 0 < P)
  have hP_gt : C / (L - S) < (P : ℝ) := by
    have h1 : C / (L - S) < ((Nat.floor (C / (L - S)) + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2 : ((Nat.floor (C / (L - S)) + 1 : ℕ) : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast (le_max_right P₀ (Nat.floor (C / (L - S)) + 1))
    exact lt_of_lt_of_le h1 h2
  have h_lt : C / (P : ℝ) < L - S := by
    rw [div_lt_iff₀ hP_pos]
    have hm := mul_lt_mul_of_pos_right hP_gt h_diff_pos
    rw [div_mul_cancel₀ _ (ne_of_gt h_diff_pos)] at hm
    linarith
  have h_le := h_bound P hP_ge
  linarith

theorem umou_infinite_singular_series_summable_and_ge (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun q : ℕ => |umouSingularSeriesTerm n q|) ∧
    Summable (umouSingularSeriesTerm n) ∧
    (∀ P : ℕ, 1 ≤ P →
      |umouInfiniteSingularSeries n - (umouModulusTruncatedSingularSeries n P : ℝ)| ≤
        (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ))) ∧
    (315 / 256 : ℝ) ≤ umouInfiniteSingularSeries n ∧
    (1 : ℝ) < umouInfiniteSingularSeries n := by
  have h_abs_range_le :
      ∀ N : ℕ,
        (Finset.range N).sum (fun q : ℕ => |umouSingularSeriesTerm n q|) ≤
          1 + (28224 / 125 : ℝ) * (((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := by
    intro N
    set M : ℕ := max 2 N
    have h_sub : Finset.range N ⊆ insert 0 (insert 1 (Finset.Icc 2 M)) := by
      intro q hq
      have hqN : q < N := Finset.mem_range.mp hq
      simp only [Finset.mem_insert, Finset.mem_Icc]
      by_cases hq0 : q = 0
      · exact Or.inl hq0
      · by_cases hq1 : q = 1
        · exact Or.inr (Or.inl hq1)
        · exact Or.inr (Or.inr ⟨by omega, le_trans (by omega : q ≤ N) (le_max_right 2 N)⟩)
    have h_le1 :
        (Finset.range N).sum (fun q : ℕ => |umouSingularSeriesTerm n q|) ≤
          (insert 0 (insert 1 (Finset.Icc 2 M))).sum (fun q : ℕ => |umouSingularSeriesTerm n q|) :=
      Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => abs_nonneg _)
    have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 M) := by simp [Finset.mem_Icc]
    have h1_not : (1 : ℕ) ∉ Finset.Icc 2 M := by simp [Finset.mem_Icc]
    rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not] at h_le1
    have h_t0 : |umouSingularSeriesTerm n 0| = 0 := by simp [umouSingularSeriesTerm]
    have h_t1 : |umouSingularSeriesTerm n 1| = 1 := by
      unfold umouSingularSeriesTerm
      simp [umouRamanujanInt]
    have h_tail_1 :
        (Finset.Icc 2 M).sum (fun q : ℕ => |umouSingularSeriesTerm n q|) =
          ((Finset.Icc 2 M).filter Squarefree).sum
            (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q hq
      have h2q : 2 ≤ q := (Finset.mem_Icc.mp hq).1
      have hq1 : 1 ≤ q := by omega
      unfold umouSingularSeriesTerm
      by_cases hsq : Squarefree q
      · simp only [hq1, hsq, and_self, ↓reduceIte, abs_div]
        rw [abs_of_nonneg (sq_nonneg (Nat.totient q : ℝ))]
      · simp [hq1, hsq]
    have h_1ltM : 1 < M := lt_of_lt_of_le (by decide : 1 < 2) (le_max_left 2 N)
    have h_tail_b :=
      (umou_ramanujan_singular_series_tail_unconditional_bounds.2.2.2.2.1
        n 1 M hn (le_refl 1) h_1ltM).2
    simp only [Nat.cast_one, div_one] at h_tail_b
    linarith
  have h_summable_abs : Summable (fun q : ℕ => |umouSingularSeriesTerm n q|) :=
    summable_of_sum_range_le (fun _ => abs_nonneg _) h_abs_range_le
  have h_summable : Summable (umouSingularSeriesTerm n) := h_summable_abs.of_abs
  have h_tail_P :
      ∀ P : ℕ, 1 ≤ P →
        |umouInfiniteSingularSeries n - (umouModulusTruncatedSingularSeries n P : ℝ)| ≤
          (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ)) := by
    intro P hP
    have h_split := h_summable.sum_add_tsum_nat_add (P + 1)
    have h_pref_eq :
        (Finset.range (P + 1)).sum (umouSingularSeriesTerm n) =
          (umouModulusTruncatedSingularSeries n P : ℝ) := by
      have h_mod_r :
          (umouModulusTruncatedSingularSeries n P : ℝ) =
            ((Finset.Icc 1 P).filter Squarefree).sum
              (fun q : ℕ => (umouRamanujanInt q (2 * n) : ℝ) / ((Nat.totient q : ℝ) ^ 2)) := by
        unfold umouModulusTruncatedSingularSeries
        push_cast; rfl
      rw [h_mod_r, Finset.sum_filter]
      have h_r_split : Finset.range (P + 1) = insert 0 (Finset.Icc 1 P) := by
        ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h_r_split, Finset.sum_insert (by simp [Finset.mem_Icc])]
      have h0 : umouSingularSeriesTerm n 0 = 0 := by simp [umouSingularSeriesTerm]
      rw [h0, zero_add]
      apply Finset.sum_congr rfl
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      unfold umouSingularSeriesTerm
      by_cases hsq : Squarefree q <;> simp [hq1, hsq]
    have h_rem_eq :
        umouInfiniteSingularSeries n - (umouModulusTruncatedSingularSeries n P : ℝ) =
          ∑' i : ℕ, umouSingularSeriesTerm n (i + (P + 1)) := by
      unfold umouInfiniteSingularSeries
      linarith
    rw [h_rem_eq]
    have h_range_shift_le :
        ∀ K : ℕ,
          (Finset.range K).sum (fun i => |umouSingularSeriesTerm n (i + (P + 1))|) ≤
            (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ)) := by
      intro K
      by_cases hK0 : K = 0
      · subst hK0; simp; positivity
      · set M : ℕ := P + K
        have hPM : P < M := by omega
        have h_inj_sh : Set.InjOn (fun i : ℕ => i + (P + 1)) ((Finset.range K : Finset ℕ) : Set ℕ) :=
          fun _ _ _ _ h => by dsimp only at h; omega
        have h_img_sh :=
          Finset.sum_image (f := fun q : ℕ => |umouSingularSeriesTerm n q|)
            (s := Finset.range K) (g := fun i : ℕ => i + (P + 1)) h_inj_sh
        rw [← h_img_sh]
        have h_img_icc : (Finset.range K).image (fun i => i + (P + 1)) = Finset.Icc (P + 1) M := by
          ext q
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc, M]
          constructor
          · rintro ⟨i, hi, rfl⟩; omega
          · rintro ⟨h1, h2⟩; exact ⟨q - (P + 1), by omega, by omega⟩
        rw [h_img_icc]
        have h_img_eq :
            (Finset.Icc (P + 1) M).sum (fun q : ℕ => |umouSingularSeriesTerm n q|) ≤
              ((Finset.Icc (P + 1) M).filter Squarefree).sum
                (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) := by
          rw [Finset.sum_filter]
          apply Finset.sum_le_sum
          intro q hq
          have hPq : P + 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have hq1 : 1 ≤ q := by omega
          unfold umouSingularSeriesTerm
          by_cases hsq : Squarefree q
          · simp only [hq1, hsq, and_self, ↓reduceIte, abs_div]
            rw [abs_of_nonneg (sq_nonneg (Nat.totient q : ℝ))]
          · simp [hq1, hsq]
        exact le_trans h_img_eq
          (umou_ramanujan_singular_series_tail_unconditional_bounds.2.2.2.2.1 n P M hn hP hPM).2
    have h_shift_abs_sum :
        Summable (fun i : ℕ => |umouSingularSeriesTerm n (i + (P + 1))|) :=
      summable_of_sum_range_le (fun _ => abs_nonneg _) h_range_shift_le
    have h_shift_sum :
        Summable (fun i : ℕ => umouSingularSeriesTerm n (i + (P + 1))) :=
      h_shift_abs_sum.of_abs
    have h_abs_tsum_le :
        |∑' i : ℕ, umouSingularSeriesTerm n (i + (P + 1))| ≤
          ∑' i : ℕ, |umouSingularSeriesTerm n (i + (P + 1))| := by
      rw [abs_le]
      constructor
      · rw [← tsum_neg]
        exact Summable.tsum_le_tsum (fun i => neg_abs_le _) h_shift_abs_sum.neg h_shift_sum
      · exact Summable.tsum_le_tsum (fun i => le_abs_self _) h_shift_sum h_shift_abs_sum
    exact le_trans h_abs_tsum_le
      (Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) h_range_shift_le)
  have h_ge_315 : (315 / 256 : ℝ) ≤ umouInfiniteSingularSeries n := by
    apply umou_le_of_sub_le_div_for_all_large_nat
      (315 / 256 : ℝ) (umouInfiniteSingularSeries n)
      ((56448 / 125 : ℝ) * (((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ))) 7 (by decide) (by positivity)
    intro P hP7
    have h_eul_gt := (umou_kluyver_local_product_eq_euler_singular_series.2.2.2.2 n P hP7).2
    have h_d1 := (abs_le.mp (umou_modulus_truncated_sub_euler_abs_le n P hn (by omega))).1
    have h_d2 := (abs_le.mp (h_tail_P P (by omega))).1
    have h_two_eq :
        2 * ((28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ))) =
          ((56448 / 125 : ℝ) * (((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ))) / (P : ℝ) := by ring
    linarith
  exact ⟨h_summable_abs, h_summable, h_tail_P, h_ge_315, by linarith⟩

theorem umou_euler_to_infinite_singular_series_uniform_gap
    (n P : ℕ) (hn : 1 ≤ n) (hP7 : 7 ≤ P) :
    umouEulerSingularSeries P n ≤ umouMaxEulerAtCutoff P ∧
    (((P - 1 : ℕ) : ℝ) / (P : ℝ)) * umouEulerSingularSeries P n ≤
      umouInfiniteSingularSeries n ∧
    umouEulerSingularSeries P n - umouInfiniteSingularSeries n ≤
      umouMaxEulerAtCutoff P / (P : ℝ) := by
  have h_max : umouEulerSingularSeries P n ≤ umouMaxEulerAtCutoff P := by
    rw [← (umou_kluyver_local_product_eq_euler_singular_series.2.2.2.1 n P (by omega)).2]
    unfold umouEulerSingularSeriesRat umouMaxEulerAtCutoff
    rw [Rat.cast_prod]
    apply umou_real_prod_le_prod
    · intro p hp
      exact le_of_lt (by exact_mod_cast umou_local_ramanujan_factor_pos n p (Finset.mem_filter.mp hp).2)
    · intro p hp
      have hp_pr := (Finset.mem_filter.mp hp).2
      by_cases hp2 : p = 2
      · subst hp2
        rw [umou_kluyver_local_product_eq_euler_singular_series.1 n]
        norm_num
      · have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
        have hp1 : 1 ≤ p := by omega
        have h_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hp1]; norm_num
        by_cases hdvd : p ∣ 2 * n
        · rw [(umou_kluyver_local_product_eq_euler_singular_series.2.2.1 n p hp_pr hp3 hdvd).1, h_sub]
          push_cast; exact le_refl _
        · rw [(umou_kluyver_local_product_eq_euler_singular_series.2.1 n p hp_pr hp3 hdvd).2, h_sub]
          push_cast
          have hp3_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          have h1 : 1 - 1 / (((p : ℝ) - 1) ^ 2) ≤ 1 := by
            have h_pos : (0 : ℝ) ≤ 1 / (((p : ℝ) - 1) ^ 2) := by positivity
            linarith
          have h2 : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
            rw [one_le_div (by linarith)]; linarith
          exact le_trans h1 h2
  have h_eul_step :
      ∀ k : ℕ,
        (((P - 1 : ℕ) : ℝ) / (P : ℝ)) *
            (((P + k : ℕ) : ℝ) / (((P + k - 1 : ℕ) : ℝ))) *
            umouEulerSingularSeries P n ≤
          umouEulerSingularSeries (P + k) n := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero]
      have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
      have hPm1_pos : (0 : ℝ) < ((P - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P - 1)
      have h_one :
          (((P - 1 : ℕ) : ℝ) / (P : ℝ)) * ((P : ℝ) / ((P - 1 : ℕ) : ℝ)) = 1 := by
        field_simp [ne_of_gt hP_pos, ne_of_gt hPm1_pos]
      rw [h_one, one_mul]
    | succ k ih =>
      have h_split_icc :
          Finset.Icc 2 (P + (k + 1)) = insert (P + k + 1) (Finset.Icc 2 (P + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h_not : (P + k + 1) ∉ (Finset.Icc 2 (P + k)).filter Nat.Prime := by
        simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      have h_eul_pos : 0 < umouEulerSingularSeries P n :=
        lt_trans (by norm_num) (umou_kluyver_local_product_eq_euler_singular_series.2.2.2.2 n P hP7).2
      unfold umouEulerSingularSeries at ih ⊢
      rw [h_split_icc, Finset.filter_insert]
      set m : ℝ := ((P + k : ℕ) : ℝ)
      have hm_ge7 : (7 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (by omega : 7 ≤ P + k)
      have hm_m1 : ((P + k - 1 : ℕ) : ℝ) = m - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ P + k)]; dsimp [m]; norm_num
      have hm_p1 : ((P + (k + 1) : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; ring
      have hm_sub : ((P + (k + 1) - 1 : ℕ) : ℝ) = m := by
        have h_eq : P + (k + 1) - 1 = P + k := by omega
        rw [h_eq]
      by_cases hp : Nat.Prime (P + k + 1)
      · simp only [hp, ↓reduceIte, Finset.prod_insert h_not]
        have h_fac_ge :
            1 - 1 / (m ^ 2) ≤
              1 + (((ArithmeticFunction.moebius (P + k + 1) : ℝ) ^ 2) /
                    ((Nat.totient (P + k + 1) : ℝ) ^ 2)) *
                (umouRamanujanInt (P + k + 1) (2 * n) : ℝ) := by
          have h_base := (umou_euler_factor_ge_twin_prime_base (P + k + 1) n hp).2
          unfold umouTwinPrimeBaseFactor at h_base
          have hne2 : P + k + 1 ≠ 2 := by omega
          have hsub1 : P + k + 1 - 1 = P + k := by omega
          simp only [hne2, ↓reduceIte, hsub1] at h_base
          exact h_base
        have h_fac_nn : 0 ≤ 1 - 1 / (m ^ 2) := by
          have h1 : 1 / (m ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
          linarith
        have h_ih_lhs_nn :
            0 ≤ (((P - 1 : ℕ) : ℝ) / (P : ℝ)) *
              (((P + k : ℕ) : ℝ) / (((P + k - 1 : ℕ) : ℝ))) *
              ((Finset.Icc 2 P).filter Nat.Prime).prod (fun p =>
                1 + (((ArithmeticFunction.moebius p : ℝ) ^ 2) / ((Nat.totient p : ℝ) ^ 2)) *
                  (umouRamanujanInt p (2 * n) : ℝ)) :=
          mul_nonneg (mul_nonneg (by positivity) (by positivity)) (le_of_lt h_eul_pos)
        have h_mul := mul_le_mul h_fac_ge ih h_ih_lhs_nn (le_trans h_fac_nn h_fac_ge)
        have h_tele_eq :
            (1 - 1 / (m ^ 2)) *
              ((((P - 1 : ℕ) : ℝ) / (P : ℝ)) * (m / (m - 1)) *
                ((Finset.Icc 2 P).filter Nat.Prime).prod (fun p =>
                  1 + (((ArithmeticFunction.moebius p : ℝ) ^ 2) / ((Nat.totient p : ℝ) ^ 2)) *
                    (umouRamanujanInt p (2 * n) : ℝ))) =
            (((P - 1 : ℕ) : ℝ) / (P : ℝ)) * ((m + 1) / m) *
              ((Finset.Icc 2 P).filter Nat.Prime).prod (fun p =>
                1 + (((ArithmeticFunction.moebius p : ℝ) ^ 2) / ((Nat.totient p : ℝ) ^ 2)) *
                  (umouRamanujanInt p (2 * n) : ℝ)) := by
          have hm_ne : m ≠ 0 := by linarith
          have hm1_ne : m - 1 ≠ 0 := by linarith
          field_simp [hm_ne, hm1_ne]; ring
        rw [hm_m1] at h_mul
        rw [hm_p1, hm_sub]
        linarith
      · simp only [hp, ↓reduceIte]
        rw [hm_m1] at ih
        rw [hm_p1, hm_sub]
        have h_drop : (m + 1) / m ≤ m / (m - 1) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        have h_pref_nn :
            0 ≤ (((P - 1 : ℕ) : ℝ) / (P : ℝ)) *
              ((Finset.Icc 2 P).filter Nat.Prime).prod (fun p =>
                1 + (((ArithmeticFunction.moebius p : ℝ) ^ 2) / ((Nat.totient p : ℝ) ^ 2)) *
                  (umouRamanujanInt p (2 * n) : ℝ)) :=
          mul_nonneg (by positivity) (le_of_lt h_eul_pos)
        have h_le_lhs :
            (((P - 1 : ℕ) : ℝ) / (P : ℝ)) * ((m + 1) / m) *
                ((Finset.Icc 2 P).filter Nat.Prime).prod (fun p =>
                  1 + (((ArithmeticFunction.moebius p : ℝ) ^ 2) / ((Nat.totient p : ℝ) ^ 2)) *
                    (umouRamanujanInt p (2 * n) : ℝ)) ≤
              (((P - 1 : ℕ) : ℝ) / (P : ℝ)) * (m / (m - 1)) *
                ((Finset.Icc 2 P).filter Nat.Prime).prod (fun p =>
                  1 + (((ArithmeticFunction.moebius p : ℝ) ^ 2) / ((Nat.totient p : ℝ) ^ 2)) *
                    (umouRamanujanInt p (2 * n) : ℝ)) := by
          nlinarith
        exact le_trans h_le_lhs ih
  have h_inf_ge_p :
      (((P - 1 : ℕ) : ℝ) / (P : ℝ)) * umouEulerSingularSeries P n ≤
        umouInfiniteSingularSeries n := by
    apply umou_le_of_sub_le_div_for_all_large_nat
      ((((P - 1 : ℕ) : ℝ) / (P : ℝ)) * umouEulerSingularSeries P n)
      (umouInfiniteSingularSeries n)
      ((56448 / 125 : ℝ) * (((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ))) P (by omega) (by positivity)
    intro Q hPQ
    set k : ℕ := Q - P
    have hQ_eq : P + k = Q := by omega
    have h_step_k := h_eul_step k
    have h_ge1 : (1 : ℝ) ≤ ((P + k : ℕ) : ℝ) / ((P + k - 1 : ℕ) : ℝ) := by
      rw [one_le_div (by exact_mod_cast (by omega : 0 < P + k - 1))]
      exact_mod_cast (by omega : P + k - 1 ≤ P + k)
    have h_eul_pos : 0 ≤ (((P - 1 : ℕ) : ℝ) / (P : ℝ)) * umouEulerSingularSeries P n :=
      mul_nonneg (by positivity)
        (le_of_lt (lt_trans (by norm_num)
          (umou_kluyver_local_product_eq_euler_singular_series.2.2.2.2 n P hP7).2))
    have h_eulQ_ge :
        (((P - 1 : ℕ) : ℝ) / (P : ℝ)) * umouEulerSingularSeries P n ≤
          umouEulerSingularSeries Q n := by
      rw [← hQ_eq]
      have hm :
          (((P - 1 : ℕ) : ℝ) / (P : ℝ)) * umouEulerSingularSeries P n ≤
            (((P - 1 : ℕ) : ℝ) / (P : ℝ)) *
              (((P + k : ℕ) : ℝ) / ((P + k - 1 : ℕ) : ℝ)) *
              umouEulerSingularSeries P n := by nlinarith
      exact le_trans hm h_step_k
    have h_d1 := (abs_le.mp (umou_modulus_truncated_sub_euler_abs_le n Q hn (by omega))).1
    have h_d2 := (abs_le.mp ((umou_infinite_singular_series_summable_and_ge n hn).2.2.1 Q (by omega))).1
    have h_two_eq :
        2 * ((28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (Q : ℝ))) =
          ((56448 / 125 : ℝ) * (((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ))) / (Q : ℝ) := by ring
    linarith
  have h_diff_le :
      umouEulerSingularSeries P n - umouInfiniteSingularSeries n ≤
        umouMaxEulerAtCutoff P / (P : ℝ) := by
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have h_sub_p : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ P)]; norm_num
    have h_id : 1 - (((P - 1 : ℕ) : ℝ) / (P : ℝ)) = 1 / (P : ℝ) := by
      rw [h_sub_p]; field_simp [ne_of_gt hP_pos]; ring
    have h_d1 :
        umouEulerSingularSeries P n - umouInfiniteSingularSeries n ≤
          (1 / (P : ℝ)) * umouEulerSingularSeries P n := by
      have h_lin :
          umouEulerSingularSeries P n -
              (((P - 1 : ℕ) : ℝ) / (P : ℝ)) * umouEulerSingularSeries P n =
            (1 - (((P - 1 : ℕ) : ℝ) / (P : ℝ))) * umouEulerSingularSeries P n := by ring
      rw [h_id] at h_lin
      linarith
    have h_d2 :
        (1 / (P : ℝ)) * umouEulerSingularSeries P n ≤ umouMaxEulerAtCutoff P / (P : ℝ) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right h_max (le_of_lt hP_pos)
    exact le_trans h_d1 h_d2
  exact ⟨h_max, h_inf_ge_p, h_diff_le⟩

/-- Theorem B2S2.3 (`umou_modulus_truncated_and_infinite_singular_series_theorems`) -/
theorem umou_modulus_truncated_and_infinite_singular_series_theorems :
    (∀ n P : ℕ, 1 ≤ n → 7 ≤ P →
      |(umouModulusTruncatedSingularSeries n P : ℝ) - umouEulerSingularSeries P n| ≤
        (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ)) ∧
      (315 / 256 : ℝ) -
          (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ)) ≤
        (umouModulusTruncatedSingularSeries n P : ℝ)) ∧
    (∀ n : ℕ, 1 ≤ n →
      Summable (fun q : ℕ => |umouSingularSeriesTerm n q|) ∧
      Summable (umouSingularSeriesTerm n) ∧
      (∀ P : ℕ, 1 ≤ P →
        |umouInfiniteSingularSeries n - (umouModulusTruncatedSingularSeries n P : ℝ)| ≤
          (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ))) ∧
      (315 / 256 : ℝ) ≤ umouInfiniteSingularSeries n ∧
      (1 : ℝ) < umouInfiniteSingularSeries n) ∧
    (∀ n P : ℕ, 1 ≤ n → 7 ≤ P →
      umouEulerSingularSeries P n ≤ umouMaxEulerAtCutoff P ∧
      (((P - 1 : ℕ) : ℝ) / (P : ℝ)) * umouEulerSingularSeries P n ≤
        umouInfiniteSingularSeries n ∧
      umouEulerSingularSeries P n - umouInfiniteSingularSeries n ≤
        umouMaxEulerAtCutoff P / (P : ℝ)) := by
  refine ⟨?_, umou_infinite_singular_series_summable_and_ge, umou_euler_to_infinite_singular_series_uniform_gap⟩
  intro n P hn hP7
  have h1 := umou_modulus_truncated_sub_euler_abs_le n P hn (by omega)
  have h_eul := (umou_kluyver_local_product_eq_euler_singular_series.2.2.2.2 n P hP7).2
  have h_lo := (abs_le.mp h1).1
  exact ⟨h1, by linarith⟩

/-! ## Section 4: Stripping Singular-Series Truncation Error out of `UmouBridge1And2DecomposedPDHCore` -/

noncomputable def umouBridge2ModulusTruncatedMajorMain
    (n P_cut : ℕ) (S_r : Finset ℕ) (epsSign : ℤ) (I_siegel : ℝ) : ℝ :=
  (1 + (umouSiegelSignedRatioProd n S_r epsSign : ℝ) * I_siegel) *
    (umouModulusTruncatedSingularSeries n P_cut : ℝ) *
    umouBridge1ConcreteBuchstabSurplus

structure UmouBridge2Stage2TruncationStrippedPDHCore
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
    (nuCubic thetaTWF epsPureSW etaTail epsMinor : ℝ) : Prop where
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
  h_bridge2_pure_sw_modulus_truncated :
    (6123 / 10000 : ℝ) ≤ thetaTWF →
    ∀ n : ℕ, 10000 ≤ 2 * n →
      umouBridge2ModulusTruncatedMajorMain n (P_cut n) S_r epsSign (I_siegel n) * (2 * n : ℝ) -
        epsPureSW * (2 * n : ℝ) ≤
        umouConcreteMajorArc M_maj n
  h_bridge3_minor_arc :
    (∀ tau alpha : ℝ, 0 ≤ tau → tau ≤ 1 → 0 ≤ alpha → alpha ≤ (13 / 84 : ℝ) →
      2 + (250 / 91 : ℝ) * tau * umouPhase2ClosedEnvelope alpha ≤ (323 / 91 : ℝ)) →
    ∀ n : ℕ, 10000 ≤ 2 * n →
      |umouConcreteMinorArc M_maj n| ≤ epsMinor * (2 * n : ℝ)

/-- Theorem B2S2.4 (`umou_bridge2_stage2_strips_truncation_error_from_pdh_core`) -/
theorem umou_bridge2_stage2_strips_truncation_error_from_pdh_core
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
    (nuCubic thetaTWF epsPureSW etaTail epsMinor : ℝ)
    (TS : UmouBridge2Stage2TruncationStrippedPDHCore F_spec lam1_p0 W_base C2 C4
      M_maj P P_cut S_r epsSign I_siegel nuCubic thetaTWF epsPureSW etaTail epsMinor) :
    UmouBridge1And2DecomposedPDHCore F_spec lam1_p0 W_base C2 C4
      M_maj P S_r epsSign I_siegel nuCubic thetaTWF
      (epsPureSW + etaTail * umouBridge1ConcreteBuchstabSurplus) epsMinor ∧
    (etaTail ≤ (1 / 1000 : ℝ) →
      epsPureSW + epsMinor ≤ (383 / 10000 : ℝ) →
      ∀ n : ℕ, 2 ≤ n →
        (2 * n < 10000 ∨ ¬ umouInCriticalSiegelProgression n S_r epsSign) →
        0 < umouR2 n ∧ UmouStrongGoldbachAt n) ∧
    (etaTail ≤ (1 / 1000 : ℝ) →
      ∀ β₁ : ℝ, β₁ ≤ (7 / 8 : ℝ) →
        (∀ n : ℕ, 10000 ≤ 2 * n → I_siegel n ≤ (((2 * n : ℕ) : ℝ)) ^ (2 * β₁ - 2)) →
        epsPureSW + epsMinor ≤ (138 / 1000 : ℝ) →
        (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture) := by
  rcases umou_bridge1_concrete_buchstab_surplus_eq_rat with ⟨h_buch_eq, h_buch_pos⟩
  have h_pdh :
      UmouBridge1And2DecomposedPDHCore F_spec lam1_p0 W_base C2 C4
        M_maj P S_r epsSign I_siegel nuCubic thetaTWF
        (epsPureSW + etaTail * umouBridge1ConcreteBuchstabSurplus) epsMinor := by
    refine
      { h_maj_subset := TS.h_maj_subset
        h_stage1_sym2_offdiag := TS.h_stage1_sym2_offdiag
        h_stage1_sym4_offdiag := TS.h_stage1_sym4_offdiag
        h_stage3_bhkm_dual_cubic_bound := TS.h_stage3_bhkm_dual_cubic_bound
        h_na_stripped_twf_transfer := TS.h_na_stripped_twf_transfer
        hP7 := TS.hP7
        hS_r := TS.hS_r
        h_eps := TS.h_eps
        hI_range := TS.hI_range
        h_bridge2_pdh_decomposed := ?_
        h_bridge3_minor_arc := TS.h_bridge3_minor_arc }
    intro h_twf n h2n
    have hn1 : 1 ≤ n := by omega
    rcases TS.hI_range n h2n with ⟨hI0, hI1⟩
    rcases TS.h_cutoff_scale n h2n with ⟨hPcut1, h_tail_eta⟩
    have hS_base : ∀ p ∈ S_r, Nat.Prime p ∧ 3 ≤ p :=
      fun p hp => ⟨(TS.hS_r p hp).1, (TS.hS_r p hp).2.1⟩
    have h_rho_abs_q : |umouSiegelSignedRatioProd n S_r epsSign| ≤ 1 := by
      unfold umouSiegelSignedRatioProd
      rw [abs_mul]
      have heps1 : |(epsSign : ℚ)| = 1 := by
        rcases TS.h_eps with rfl | rfl <;> norm_num
      rw [heps1, one_mul]
      exact umou_siegel_ratio_prod_abs_le_one n S_r hS_base
    have h_rho_abs_r : |(umouSiegelSignedRatioProd n S_r epsSign : ℝ)| ≤ 1 := by
      exact_mod_cast h_rho_abs_q
    rcases abs_le.mp h_rho_abs_r with ⟨h_rho_lo, h_rho_hi⟩
    have h_mult_nn : 0 ≤ 1 + (umouSiegelSignedRatioProd n S_r epsSign : ℝ) * I_siegel n := by
      nlinarith
    have h_mult_le2 : 1 + (umouSiegelSignedRatioProd n S_r epsSign : ℝ) * I_siegel n ≤ 2 := by
      nlinarith
    have h_eul_inf :
        umouEulerSingularSeries P n - umouInfiniteSingularSeries n ≤
          umouMaxEulerAtCutoff P / (P : ℝ) :=
      (umou_modulus_truncated_and_infinite_singular_series_theorems.2.2 n P hn1 TS.hP7).2.2
    have h_inf_mod :
        umouInfiniteSingularSeries n - (umouModulusTruncatedSingularSeries n (P_cut n) : ℝ) ≤
          (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P_cut n : ℝ)) :=
      (abs_le.mp
        ((umou_modulus_truncated_and_infinite_singular_series_theorems.2.1 n hn1).2.2.1
          (P_cut n) hPcut1)).2
    have h_eul_mod_diff :
        umouEulerSingularSeries P n - (umouModulusTruncatedSingularSeries n (P_cut n) : ℝ) ≤
          umouMaxEulerAtCutoff P / (P : ℝ) +
            (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P_cut n : ℝ)) := by
      linarith
    have h_max_nn : 0 ≤ umouMaxEulerAtCutoff P / (P : ℝ) := by
      have h_e0 : 0 ≤ umouEulerSingularSeries P n :=
        le_of_lt (lt_trans (by norm_num)
          (umou_kluyver_local_product_eq_euler_singular_series.2.2.2.2 n P TS.hP7).2)
      have h_m := (umou_modulus_truncated_and_infinite_singular_series_theorems.2.2 n P hn1 TS.hP7).1
      exact div_nonneg (le_trans h_e0 h_m) (by positivity)
    have h_rhs_nn :
        0 ≤ umouMaxEulerAtCutoff P / (P : ℝ) +
          (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P_cut n : ℝ)) :=
      add_nonneg h_max_nn (by positivity)
    have h_coeff_diff :
        umouSmoothCombinedSingularCoeff n P S_r epsSign (I_siegel n) -
          (1 + (umouSiegelSignedRatioProd n S_r epsSign : ℝ) * I_siegel n) *
            (umouModulusTruncatedSingularSeries n (P_cut n) : ℝ) ≤ etaTail := by
      rw [umou_twisted_siegel_singular_series_trichotomy.2.1]
      have h_fac :
          (1 + (umouSiegelSignedRatioProd n S_r epsSign : ℝ) * I_siegel n) *
              umouEulerSingularSeries P n -
            (1 + (umouSiegelSignedRatioProd n S_r epsSign : ℝ) * I_siegel n) *
              (umouModulusTruncatedSingularSeries n (P_cut n) : ℝ) =
          (1 + (umouSiegelSignedRatioProd n S_r epsSign : ℝ) * I_siegel n) *
            (umouEulerSingularSeries P n - (umouModulusTruncatedSingularSeries n (P_cut n) : ℝ)) := by
        ring
      rw [h_fac]
      have h_step1 :
          (1 + (umouSiegelSignedRatioProd n S_r epsSign : ℝ) * I_siegel n) *
              (umouEulerSingularSeries P n - (umouModulusTruncatedSingularSeries n (P_cut n) : ℝ)) ≤
            2 * (umouMaxEulerAtCutoff P / (P : ℝ) +
              (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P_cut n : ℝ))) := by
        nlinarith
      linarith
    have h_main_diff :
        umouBridge2RefinedMajorMain n P S_r epsSign (I_siegel n) -
          etaTail * umouBridge1ConcreteBuchstabSurplus ≤
          umouBridge2ModulusTruncatedMajorMain n (P_cut n) S_r epsSign (I_siegel n) := by
      unfold umouBridge2RefinedMajorMain umouBridge2ModulusTruncatedMajorMain
      have hm := mul_le_mul_of_nonneg_right h_coeff_diff (le_of_lt h_buch_pos)
      linarith
    have h2n_nn : (0 : ℝ) ≤ (2 * n : ℝ) := by positivity
    have h_scaled := mul_le_mul_of_nonneg_right h_main_diff h2n_nn
    have h_ts_maj := TS.h_bridge2_pure_sw_modulus_truncated h_twf n h2n
    linarith
  have h_dis :=
    umou_bridge2_pdh_decomposed_discharges_monolithic_bridge2
      F_spec lam1_p0 W_base C2 C4 M_maj P S_r epsSign I_siegel
      nuCubic thetaTWF (epsPureSW + etaTail * umouBridge1ConcreteBuchstabSurplus) epsMinor h_pdh
  refine ⟨h_pdh, ?_, ?_⟩
  · intro h_eta h_sw_min
    have h_bud :
        (epsPureSW + etaTail * umouBridge1ConcreteBuchstabSurplus) + epsMinor ≤
          (umouBridge2OffProgressionImmunityBudgetRat : ℝ) := by
      rw [h_buch_eq]
      unfold umouBridge1ConcreteBuchstabSurplusRat umouBridge2OffProgressionImmunityBudgetRat
      push_cast; nlinarith
    exact (h_dis.2.1 h_bud).1
  · intro h_eta β₁ hβ h_kern h_sw_min
    have h_bud :
        (epsPureSW + etaTail * umouBridge1ConcreteBuchstabSurplus) + epsMinor ≤
          (umouBridge2QuasiRHAllNBudgetFloorRat : ℝ) := by
      rw [h_buch_eq]
      unfold umouBridge1ConcreteBuchstabSurplusRat umouBridge2QuasiRHAllNBudgetFloorRat
      push_cast; nlinarith
    exact (h_dis.2.2.2 β₁ hβ h_kern).1 h_bud

/-! ## Section 5: 39-Formal-Module Grand Master Synthesis -/

/-- Theorem B2S2.5 (`umou_39formal_modules_truncation_stripped_grand_master_synthesis`) -/
theorem umou_39formal_modules_truncation_stripped_grand_master_synthesis :
    ((∀ n : ℕ, 1 ≤ n →
      Summable (fun q : ℕ => |umouSingularSeriesTerm n q|) ∧
      (315 / 256 : ℝ) ≤ umouInfiniteSingularSeries n) ∧
     (∀ n P M : ℕ, 1 ≤ n → 1 ≤ P → P < M →
      (Finset.Icc (P + 1) M).sum
          (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) ≤
        (903168 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ)) ∧
      ((Finset.Icc (P + 1) M).filter Squarefree).sum
          (fun q : ℕ => |(umouRamanujanInt q (2 * n) : ℝ)| / ((Nat.totient q : ℝ) ^ 2)) ≤
        (28224 / 125 : ℝ) * ((((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) / (P : ℝ)))) ∧
    (∀ {ι : Type*}
      (F_spec : ℕ → Finset ι) (lam1_p0 W_base : ℕ → ι → ℝ) (C2 C4 : ℝ)
      (M_maj : ℕ → Finset ℕ) (P : ℕ) (P_cut : ℕ → ℕ) (S_r : Finset ℕ) (epsSign : ℤ)
      (I_siegel : ℕ → ℝ) (nuCubic thetaTWF epsPureSW etaTail epsMinor : ℝ),
      UmouBridge2Stage2TruncationStrippedPDHCore F_spec lam1_p0 W_base C2 C4
        M_maj P P_cut S_r epsSign I_siegel nuCubic thetaTWF epsPureSW etaTail epsMinor →
      etaTail ≤ (1 / 1000 : ℝ) →
      (epsPureSW + epsMinor ≤ (383 / 10000 : ℝ) →
        ∀ n : ℕ, 2 ≤ n →
          (2 * n < 10000 ∨ ¬ umouInCriticalSiegelProgression n S_r epsSign) →
          0 < umouR2 n ∧ UmouStrongGoldbachAt n) ∧
      (∀ β₁ : ℝ, β₁ ≤ (7 / 8 : ℝ) →
        (∀ n : ℕ, 10000 ≤ 2 * n → I_siegel n ≤ (((2 * n : ℕ) : ℝ)) ^ (2 * β₁ - 2)) →
        epsPureSW + epsMinor ≤ (138 / 1000 : ℝ) →
        (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture)) ∧
    ((∀ n : ℕ, 2 ≤ n → 2 * n < 10000 → 0 < umouR2 n) ∧
      umouPintzAlthoferEnvelope (2 / 3 : ℝ) = (7 / 12 : ℝ) ∧
      umouShortIntervalGoldbachExp umouChenGuptaLiSlope = (4 / 49 : ℝ) ∧
      (∀ N : ℕ, N ≤ 70 → umouDoubledSquareExceptionalRootCount N = 0)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro n hn
    have h3 := umou_modulus_truncated_and_infinite_singular_series_theorems.2.1 n hn
    exact ⟨h3.1, h3.2.2.2.1⟩
  · intro n P M hn hP hPM
    exact ⟨(umou_ramanujan_singular_series_tail_unconditional_bounds.2.2.1 n P M hn hP hPM).2,
           (umou_ramanujan_singular_series_tail_unconditional_bounds.2.2.2.2.1 n P M hn hP hPM).2⟩
  · intro ι F_spec lam1_p0 W_base C2 C4 M_maj P P_cut S_r epsSign I_siegel
      nuCubic thetaTWF epsPureSW etaTail epsMinor TS h_eta
    have h4 :=
      umou_bridge2_stage2_strips_truncation_error_from_pdh_core
        F_spec lam1_p0 W_base C2 C4 M_maj P P_cut S_r epsSign I_siegel
        nuCubic thetaTWF epsPureSW etaTail epsMinor TS
    exact ⟨h4.2.1 h_eta, h4.2.2 h_eta⟩
  · have h_s4 := umou_30modules_complete_goldbach_reduction_grand_synthesis
    exact ⟨umou_executable_finite_cert_10000,
           h_s4.2.1.2.1.2,
           umou_short_interval_goldbach_4_49_benchmarks.2.1.2.2.1,
           h_s4.2.2.1⟩

end Goldbach.UmouBridge2Stage2SingularSeriesTailConvergence
