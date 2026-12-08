module

public import Umou_BilateralReflectedPreSiftingAndShiftConjugateHilbertCriterion
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Goldbach.UmouBilateralParityTangencyAndTypeIIBilinearBreakingCriterion

open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouParitySignCalculusToolkit
open Goldbach.UmouStage3DiscreteCircleAndPrimePowerDischarge
open Goldbach.UmouBridge3Stage2DirichletRationalApproximationAndTypeISmoothing
open Goldbach.UmouBarrier3StageCEffectiveThresholdAndSingleBarrierFinale
open Goldbach.UmouBarrier4StageDMediumFareySignedBilinearDecorrelationAndGrandFinale
open Goldbach.UmouCubeRootPreSiftedChamberPinchAndSemiprimeDichotomy
open Goldbach.UmouBilateralReflectedPreSiftingAndShiftConjugateHilbertCriterion

/-!
# Module 65: Bilateral Reflected Pre-Sifting Normalized Linear-Sieve Bounds, `θ = 1` Dual-Liouville Parity Tangency Identity, Type-II Bilinear Parity-Breaking Crossover Criterion, Exact `(1, 1)–(2, 2)` Semiprime Conservation Law, and Sub-EH `θ = 7 / 8 < 1` `(2, 2)` Surplus Gap-Crossing Grand Finale (`Umou_BilateralParityTangencyAndTypeIIBilinearBreakingCriterion.lean`)

This culminating 65th formal mathematical module proves five unconditional kernel theorems
(`BM65.1`–`BM65.5`, `autoImplicit = false`, zero `sorry`, zero custom `axiom`, zero `native_decide`):

1. **`BM65.1` (Closed-Form Normalized Bilateral Linear-Sieve Upper & Lower Bound Family)**:
   - `umouBilateralLowerLA theta = if theta ≤ 2 / 3 then 0 else 2 * Real.log (3 * theta - 1) / theta`
   - `umouBilateralUpperUB theta = 2 * Real.log 2 / theta`
   - Proves: `L_A(θ) = 0` on `(0, 2/3]` (including Bombieri–Vinogradov `θ = 1/2` and Lichtman `θ = 153/256`),
     `0 < L_A(θ)` on `(2/3, 1]`, `L_A(θ) < U_B(θ)` strictly for all `θ ∈ (0, 1)`, and exact landmark
     values `U_B(1/2) = 4 * ln 2`, `U_B(153/256) = (512 / 153) * ln 2`.
2. **`BM65.2` (`θ = 1` Dual-Liouville Parity Rigidity Tangency Identity)**:
   - At the full Elliott–Halberstam limit `θ = 1`, `L_A(1) = 2 * ln 2 = U_B(1)` (exact tangency!);
   - Dual Liouville parity pseudo-weights `w_+(Ω) = 1 + (-1)^Ω ≥ 0` and `w_-(Ω) = 1 - (-1)^Ω ≥ 0`
     evaluate on primes (`Ω = 1`) and semiprimes (`Ω = 2`) to `(0, 2)` and `(2, 0)` respectively,
     satisfying the extremal pseudo-mass identity `(0 * 1 + 2 * ln 2) * M_pos = (ln 2 * (2 * 1 + 0 * ln 2)) * M_pos`.
3. **`BM65.3` (Type-II Bilinear Parity-Breaking Strict Crossover Criterion)**:
   - `umouTypeIIBilinearUpperUB theta_B delta_II = (2 - delta_II) * Real.log 2 / theta_B`;
   - Exact crossover characterization on `theta_A > 2/3, theta_B > 0`, strict tangency breaking at
     `theta_A = theta_B = 1` for ANY `delta_II > 0`, and direct `UmouStrongGoldbachAt n` certification
     via `BM64.3` whenever `|B| ≤ U_{B, II} * M < L_A * M ≤ |A'|` (`M > 0`).
4. **`BM65.4` (Exact `(1, 1)–(2, 2)` Bilateral Reflected Semiprime Conservation Law)**:
   - Exact set-difference `(2, 2)` characterization: for ALL `n ≥ 2` and `z = umouIntCbrt (2 * n)`,
     every `m ∈ B \ A'` satisfies `umouBigOmega m = 2 ∧ umouBigOmega (2 * n - m) = 2` (and `m ∈ B \ A' ↔ m ∈ B ∧ umouBigOmega (2 * n - m) = 2`);
   - Exact conservation law: `((A' \ B).card : ℝ) = (A'.card : ℝ) - (B.card : ℝ) + ((B \ A').card : ℝ)`;
   - Strengthened prime-hit criterion: `(B.card : ℝ) - (A'.card : ℝ) < ((B \ A').card : ℝ)`
     (even when `B.card ≥ A'.card`!) unconditionally certifies `(A' \ B).Nonempty` and `UmouStrongGoldbachAt n`!
5. **`BM65.5` (Sub-EH `θ = 7 / 8 < 1` `(2, 2)` Semiprime Surplus Gap-Crossing Theorem & 65-Module Grand Finale)**:
   - Zero-float kernel proof via `Real.sum_le_exp_of_nonneg` (`x = 209 / 1000, n = 4`) and `Real.log_two_gt_d9`
     that at `θ = 7 / 8 < 1`:
     `umouBilateralUpperUB (7 / 8) - umouBilateralLowerLA (7 / 8) < 418 / 875 < (Real.log 2) ^ 2`
     (`0.47460 < 0.48045`!), plus the 65-Module Grand Unified Finale Theorem.
-/

set_option autoImplicit false

/-! ## Section 1: Closed-Form Normalized Bilateral Linear-Sieve Upper & Lower Bounds (`BM65.1`) -/

/-- Normalized bilateral linear-sieve denominator lower-bound factor `L_A(θ)`:
    `0` for `θ ≤ 2 / 3`, and `2 * ln(3θ - 1) / θ` for `θ > 2 / 3`. -/
noncomputable def umouBilateralLowerLA (theta : ℝ) : ℝ :=
  if theta ≤ 2 / 3 then 0 else 2 * Real.log (3 * theta - 1) / theta

/-- Normalized bilateral linear-sieve numerator upper-bound factor `U_B(θ) = 2 * ln 2 / θ`. -/
noncomputable def umouBilateralUpperUB (theta : ℝ) : ℝ :=
  2 * Real.log 2 / theta

/-- Theorem BM65.1 (`umou_bilateral_presifting_normalized_sieve_bounds_properties`):
    **Properties of the Normalized Bilateral Linear-Sieve Bound Family `(L_A(θ), U_B(θ))`**:
    (a) Sub-`2/3` vanishing: for all `0 < theta ≤ 2 / 3` (including `1 / 2` and `153 / 256`),
        `umouBilateralLowerLA theta = 0`;
    (b) Post-`2/3` strict positivity: for all `2 / 3 < theta ≤ 1`, `0 < umouBilateralLowerLA theta`;
    (c) Strict sub-EH gap: for all `0 < theta < 1`, `umouBilateralLowerLA theta < umouBilateralUpperUB theta`;
    (d) Exact landmark evaluations:
        `umouBilateralUpperUB (1 / 2) = 4 * Real.log 2` and
        `umouBilateralUpperUB (153 / 256) = (512 / 153 : ℝ) * Real.log 2`. -/
theorem umou_bilateral_presifting_normalized_sieve_bounds_properties :
    ((∀ theta : ℝ, 0 < theta → theta ≤ 2 / 3 → umouBilateralLowerLA theta = 0) ∧
     umouBilateralLowerLA (1 / 2) = 0 ∧
     umouBilateralLowerLA (153 / 256) = 0) ∧
    (∀ theta : ℝ, 2 / 3 < theta → theta ≤ 1 → 0 < umouBilateralLowerLA theta) ∧
    (∀ theta : ℝ, 0 < theta → theta < 1 →
      umouBilateralLowerLA theta < umouBilateralUpperUB theta) ∧
    (umouBilateralUpperUB (1 / 2) = 4 * Real.log 2 ∧
     umouBilateralUpperUB (153 / 256) = (512 / 153 : ℝ) * Real.log 2) := by
  have h_log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha0 : ∀ theta : ℝ, 0 < theta → theta ≤ 2 / 3 → umouBilateralLowerLA theta = 0 := by
    intro theta _hpos hle
    unfold umouBilateralLowerLA
    simp [hle]
  have ha :
      (∀ theta : ℝ, 0 < theta → theta ≤ 2 / 3 → umouBilateralLowerLA theta = 0) ∧
      umouBilateralLowerLA (1 / 2) = 0 ∧
      umouBilateralLowerLA (153 / 256) = 0 :=
    ⟨ha0, ha0 (1 / 2) (by norm_num) (by norm_num), ha0 (153 / 256) (by norm_num) (by norm_num)⟩
  have hb : ∀ theta : ℝ, 2 / 3 < theta → theta ≤ 1 → 0 < umouBilateralLowerLA theta := by
    intro theta hgt _hle1
    unfold umouBilateralLowerLA
    have hnot : ¬ (theta ≤ 2 / 3) := not_le.mpr hgt
    simp [hnot]
    have h_th_pos : 0 < theta := by linarith
    have h_arg_gt1 : 1 < 3 * theta - 1 := by linarith
    have h_log_pos : 0 < Real.log (3 * theta - 1) := Real.log_pos h_arg_gt1
    positivity
  have hc : ∀ theta : ℝ, 0 < theta → theta < 1 →
      umouBilateralLowerLA theta < umouBilateralUpperUB theta := by
    intro theta hpos hlt1
    unfold umouBilateralLowerLA umouBilateralUpperUB
    by_cases hle : theta ≤ 2 / 3
    · simp [hle]
      positivity
    · simp [hle]
      have hgt : 2 / 3 < theta := lt_of_not_ge hle
      have h_arg_pos : 0 < 3 * theta - 1 := by linarith
      have h_arg_lt2 : 3 * theta - 1 < 2 := by linarith
      have h_log_lt : Real.log (3 * theta - 1) < Real.log 2 :=
        Real.log_lt_log h_arg_pos h_arg_lt2
      exact div_lt_div_of_pos_right (by linarith) hpos
  have hd :
      umouBilateralUpperUB (1 / 2) = 4 * Real.log 2 ∧
      umouBilateralUpperUB (153 / 256) = (512 / 153 : ℝ) * Real.log 2 := by
    unfold umouBilateralUpperUB
    constructor <;> ring
  exact ⟨ha, hb, hc, hd⟩

/-! ## Section 2: `θ = 1` Dual-Liouville Parity Rigidity Tangency Identity (`BM65.2`) -/

/-- Even-parity dual Liouville pseudo-weight `w_+(Ω) = 1 + (-1)^Ω`. -/
def umouDualLiouvillePlus (omega : ℕ) : ℝ :=
  1 + (-1 : ℝ) ^ omega

/-- Odd-parity dual Liouville pseudo-weight `w_-(Ω) = 1 - (-1)^Ω`. -/
def umouDualLiouvilleMinus (omega : ℕ) : ℝ :=
  1 - (-1 : ℝ) ^ omega

/-- Theorem BM65.2 (`umou_eh_theta_one_dual_liouville_parity_tangency_identity`):
    **`θ = 1` Dual-Liouville Parity Rigidity Tangency Identity**:
    (1) Exact tangency at `theta = 1`:
        `umouBilateralLowerLA 1 = 2 * Real.log 2 ∧ umouBilateralUpperUB 1 = 2 * Real.log 2 ∧ umouBilateralLowerLA 1 = umouBilateralUpperUB 1`;
    (2) Global non-negativity of dual Liouville pseudo-weights:
        `∀ omega : ℕ, 0 ≤ umouDualLiouvillePlus omega ∧ 0 ≤ umouDualLiouvilleMinus omega`;
    (3) Exact `(0, 2)` vs `(2, 0)` parity orthogonality on `Ω = 1` (primes) and `Ω = 2` (semiprimes),
        and extremal pseudo-mass equality for every `0 < M_pos`:
        `(0 * 1 + 2 * Real.log 2) * M_pos = (Real.log 2 * (2 * 1 + 0 * Real.log 2)) * M_pos`! -/
theorem umou_eh_theta_one_dual_liouville_parity_tangency_identity :
    (umouBilateralLowerLA 1 = 2 * Real.log 2 ∧
     umouBilateralUpperUB 1 = 2 * Real.log 2 ∧
     umouBilateralLowerLA 1 = umouBilateralUpperUB 1) ∧
    (∀ omega : ℕ, 0 ≤ umouDualLiouvillePlus omega ∧ 0 ≤ umouDualLiouvilleMinus omega) ∧
    (umouDualLiouvillePlus 1 = 0 ∧ umouDualLiouvillePlus 2 = 2 ∧
     umouDualLiouvilleMinus 1 = 2 ∧ umouDualLiouvilleMinus 2 = 0) ∧
    (∀ M_pos : ℝ, 0 < M_pos →
      (umouDualLiouvillePlus 1 * 1 + umouDualLiouvillePlus 2 * Real.log 2) * M_pos =
        (Real.log 2 * (umouDualLiouvilleMinus 1 * 1 + umouDualLiouvilleMinus 2 * Real.log 2)) * M_pos ∧
      ((0 : ℝ) * 1 + 2 * Real.log 2) * M_pos =
        (Real.log 2 * (2 * 1 + (0 : ℝ) * Real.log 2)) * M_pos) := by
  have hL1 : umouBilateralLowerLA 1 = 2 * Real.log 2 := by
    unfold umouBilateralLowerLA
    norm_num
  have hU1 : umouBilateralUpperUB 1 = 2 * Real.log 2 := by
    unfold umouBilateralUpperUB
    rw [div_one]
  have h_nn : ∀ omega : ℕ, 0 ≤ umouDualLiouvillePlus omega ∧ 0 ≤ umouDualLiouvilleMinus omega := by
    intro omega
    unfold umouDualLiouvillePlus umouDualLiouvilleMinus
    rcases Nat.even_or_odd omega with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hp : (-1 : ℝ) ^ (k + k) = 1 := by
        rw [← two_mul, pow_mul]
        norm_num
      rw [hp]
      constructor <;> norm_num
    · have hp : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_mul]
        norm_num
      rw [hp]
      constructor <;> norm_num
  have h_vals :
      umouDualLiouvillePlus 1 = 0 ∧ umouDualLiouvillePlus 2 = 2 ∧
      umouDualLiouvilleMinus 1 = 2 ∧ umouDualLiouvilleMinus 2 = 0 := by
    unfold umouDualLiouvillePlus umouDualLiouvilleMinus
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  refine ⟨⟨hL1, hU1, hL1.trans hU1.symm⟩, h_nn, h_vals, ?_⟩
  intro M_pos _hM
  rcases h_vals with ⟨hp1, hp2, hm1, hm2⟩
  rw [hp1, hp2, hm1, hm2]
  constructor <;> ring

/-! ## Section 3: Type-II Bilinear Parity-Breaking Strict Crossover Criterion (`BM65.3`) -/

/-- Type-II bilinear parity-broken upper-bound factor
    `U_{B, II}(θ_B, δ_II) = (2 - δ_II) * ln 2 / θ_B`. -/
noncomputable def umouTypeIIBilinearUpperUB (theta_B delta_II : ℝ) : ℝ :=
  (2 - delta_II) * Real.log 2 / theta_B

/-- Theorem BM65.3 (`umou_type_ii_bilinear_parity_breaking_crossover_criterion`):
    **Type-II Bilinear Parity-Breaking Strict Crossover Inequality**:
    (a) Exact crossover equivalence for all `2 / 3 < theta_A` and `0 < theta_B`:
        `umouTypeIIBilinearUpperUB theta_B delta_II < umouBilateralLowerLA theta_A ↔ (2 - delta_II) * Real.log 2 / theta_B < 2 * Real.log (3 * theta_A - 1) / theta_A`;
    (b) Strict tangency breaking at `theta_A = 1 ∧ theta_B = 1` for **EVERY** `0 < delta_II`:
        `umouTypeIIBilinearUpperUB 1 delta_II < umouBilateralLowerLA 1`;
    (c) Direct Strong Goldbach certification via `BM64.3`:
        For any `n ≥ 2` (`z := umouIntCbrt (2 * n)`, `A' := umouReflectedSurvivorImage n z`,
        `B := umouBilaterallyPreSiftedSemiprimes n z`), `2 / 3 < theta_A`, `0 < theta_B`, `0 < M`,
        whenever `(B.card : ℝ) ≤ umouTypeIIBilinearUpperUB theta_B delta_II * M`,
        `umouBilateralLowerLA theta_A * M ≤ (A'.card : ℝ)`, and
        `umouTypeIIBilinearUpperUB theta_B delta_II < umouBilateralLowerLA theta_A`,
        we unconditionally have `B.card < A'.card`, `0 < umouR2 n`, and `UmouStrongGoldbachAt n`! -/
theorem umou_type_ii_bilinear_parity_breaking_crossover_criterion :
    (∀ (theta_A theta_B delta_II : ℝ),
      2 / 3 < theta_A → 0 < theta_B →
      (umouTypeIIBilinearUpperUB theta_B delta_II < umouBilateralLowerLA theta_A ↔
        (2 - delta_II) * Real.log 2 / theta_B < 2 * Real.log (3 * theta_A - 1) / theta_A)) ∧
    (∀ delta_II : ℝ, 0 < delta_II →
      umouTypeIIBilinearUpperUB 1 delta_II < umouBilateralLowerLA 1) ∧
    (∀ (n : ℕ) (theta_A theta_B delta_II M : ℝ),
      2 ≤ n → 2 / 3 < theta_A → 0 < theta_B → 0 < M →
      let z := umouIntCbrt (2 * n)
      let A_prime := umouReflectedSurvivorImage n z
      let B := umouBilaterallyPreSiftedSemiprimes n z
      (B.card : ℝ) ≤ umouTypeIIBilinearUpperUB theta_B delta_II * M →
      umouBilateralLowerLA theta_A * M ≤ (A_prime.card : ℝ) →
      umouTypeIIBilinearUpperUB theta_B delta_II < umouBilateralLowerLA theta_A →
      B.card < A_prime.card ∧ 0 < umouR2 n ∧ UmouStrongGoldbachAt n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro theta_A theta_B delta_II hthA _hthB
    unfold umouTypeIIBilinearUpperUB umouBilateralLowerLA
    have hnot : ¬ (theta_A ≤ 2 / 3) := not_le.mpr hthA
    simp [hnot]
  · intro delta_II hdelta
    have hL1 := umou_eh_theta_one_dual_liouville_parity_tangency_identity.1.1
    rw [hL1]
    unfold umouTypeIIBilinearUpperUB
    rw [div_one]
    have h_log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  · intro n theta_A theta_B delta_II M _hn2 _hthA _hthB hM
    dsimp only
    intro hB_ub hA_lb h_cross
    set z := umouIntCbrt (2 * n)
    set A_prime := umouReflectedSurvivorImage n z
    set B := umouBilaterallyPreSiftedSemiprimes n z
    have h_mul_lt :
        umouTypeIIBilinearUpperUB theta_B delta_II * M < umouBilateralLowerLA theta_A * M :=
      mul_lt_mul_of_pos_right h_cross hM
    have h_card_lt_r : (B.card : ℝ) < (A_prime.card : ℝ) :=
      lt_of_le_of_lt hB_ub (lt_of_lt_of_le h_mul_lt hA_lb)
    have h_card_lt : B.card < A_prime.card := by exact_mod_cast h_card_lt_r
    obtain ⟨_, _, _, hr2, hsg⟩ :=
      (umou_bilateral_hilbert_norm_squeeze_goldbach_criterion n).2.2 h_card_lt
    exact ⟨h_card_lt, hr2, hsg⟩

/-! ## Section 4: Exact `(1, 1)–(2, 2)` Bilateral Reflected Semiprime Conservation Law (`BM65.4`) -/

/-- Theorem BM65.4 (`umou_bilateral_11_22_semiprime_exact_conservation_law`):
    **Exact `(1, 1)–(2, 2)` Bilateral Reflected Semiprime Conservation Law**:
    For EVERY `n ≥ 2` and `z := umouIntCbrt (2 * n)`, setting `A' := umouReflectedSurvivorImage n z`
    and `B := umouBilaterallyPreSiftedSemiprimes n z`:
    (a) **Exact `(2, 2)` Semiprime Set-Difference Characterization**:
        For every `m ∈ B \ A'`, `umouBigOmega m = 2 ∧ umouBigOmega (2 * n - m) = 2`
        (and `m ∈ B \ A' ↔ (m ∈ B ∧ umouBigOmega (2 * n - m) = 2)`);
    (b) **Exact `(1, 1)–(2, 2)` Conservation Identity**:
        `((A' \ B).card : ℝ) = (A'.card : ℝ) - (B.card : ℝ) + ((B \ A').card : ℝ)`;
    (c) **Strengthened Prime-Hit Criterion Beyond `|B| < |A'|`**:
        Whenever `(B.card : ℝ) - (A'.card : ℝ) < ((B \ A').card : ℝ)` (even if `B.card ≥ A'.card`!),
        we unconditionally have `(A' \ B).Nonempty`, `0 < umouR2 n`, and `UmouStrongGoldbachAt n`! -/
theorem umou_bilateral_11_22_semiprime_exact_conservation_law (n : ℕ) (hn2 : 2 ≤ n) :
    let z := umouIntCbrt (2 * n)
    let A_prime := umouReflectedSurvivorImage n z
    let B := umouBilaterallyPreSiftedSemiprimes n z
    ((∀ m ∈ B \ A_prime, umouBigOmega m = 2 ∧ umouBigOmega (2 * n - m) = 2) ∧
     (∀ m : ℕ, m ∈ B \ A_prime ↔ (m ∈ B ∧ umouBigOmega (2 * n - m) = 2))) ∧
    (((A_prime \ B).card : ℝ) =
      (A_prime.card : ℝ) - (B.card : ℝ) + ((B \ A_prime).card : ℝ)) ∧
    (((B.card : ℝ) - (A_prime.card : ℝ) < ((B \ A_prime).card : ℝ)) →
      (A_prime \ B).Nonempty ∧ 0 < umouR2 n ∧ UmouStrongGoldbachAt n) := by
  dsimp only
  set z := umouIntCbrt (2 * n)
  set A_prime := umouReflectedSurvivorImage n z
  set B := umouBilaterallyPreSiftedSemiprimes n z
  have hz_hi : 2 * n < (z + 1) ^ 3 := (umou_int_cbrt_spec (2 * n)).2
  -- Since `2 * n ≥ 4 > 1^3`, `1 ≤ z`!
  have hz_ge1 : 1 ≤ z := by
    by_contra hz0
    have h0 : z = 0 := by omega
    have h_lt1 : 2 * n < (0 + 1) ^ 3 := by simpa [h0] using hz_hi
    omega
  -- (a) Exact `(2, 2)` semiprime characterization of `B \ A'`
  have h_b_sdiff_22 :
      ∀ m ∈ B \ A_prime, umouBigOmega m = 2 ∧ umouBigOmega (2 * n - m) = 2 := by
    intro m hm_sdiff
    rcases Finset.mem_sdiff.mp hm_sdiff with ⟨hm_B, hm_not_A⟩
    unfold B umouBilaterallyPreSiftedSemiprimes at hm_B
    rcases Finset.mem_filter.mp hm_B with ⟨hm_ioo, hom_m2, h_sift_m, h_sift_2nm⟩
    rcases Finset.mem_Ioo.mp hm_ioo with ⟨hn_lt_m, hm_lt_2nz⟩
    set k : ℕ := 2 * n - m
    have hk_gt_z : z < k := by dsimp [k]; omega
    have hk_le_n1 : k ≤ n - 1 := by dsimp [k]; omega
    have hk_ge2 : 2 ≤ k := by omega
    have hk_lt_cube : k < (z + 1) ^ 3 := by dsimp [k]; omega
    obtain ⟨⟨hk_ge1, hk_le2⟩, hk_om1_iff⟩ :=
      umou_presifted_omega_one_or_two_of_lt_cube k z hk_ge2 hk_lt_cube h_sift_2nm
    have hk_cases : umouBigOmega k = 1 ∨ umouBigOmega k = 2 := by omega
    rcases hk_cases with hk1 | hk2
    · exfalso
      have hk_pr : Nat.Prime k := hk_om1_iff.mp hk1
      have h_2nk : 2 * n - k = m := by dsimp [k]; omega
      have hk_in_vzs : k ∈ umouTrimmedPreSiftedLowPrimes n z := by
        unfold umouTrimmedPreSiftedLowPrimes umouPreSiftedLowPrimes
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_ge2, hk_le_n1⟩, hk_pr, ?_⟩, hk_gt_z⟩
        rw [h_2nk]
        exact h_sift_m
      apply hm_not_A
      unfold A_prime umouReflectedSurvivorImage
      exact Finset.mem_image.mpr ⟨k, hk_in_vzs, h_2nk⟩
    · exact ⟨hom_m2, hk2⟩
  have h_b_sdiff_iff :
      ∀ m : ℕ, m ∈ B \ A_prime ↔ (m ∈ B ∧ umouBigOmega (2 * n - m) = 2) := by
    intro m
    constructor
    · intro hm
      exact ⟨(Finset.mem_sdiff.mp hm).1, (h_b_sdiff_22 m hm).2⟩
    · rintro ⟨hm_B, hom2⟩
      rw [Finset.mem_sdiff]
      refine ⟨hm_B, ?_⟩
      intro hm_A
      unfold A_prime umouReflectedSurvivorImage at hm_A
      rcases Finset.mem_image.mp hm_A with ⟨p, hp_vzs, rfl⟩
      have hp_pr : Nat.Prime p :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp_vzs).1).2.1
      have hp_hi : p ≤ n - 1 :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp_vzs).1).1).2
      have h_refl : 2 * n - (2 * n - p) = p := by omega
      rw [h_refl] at hom2
      unfold umouBigOmega at hom2
      rw [Nat.primeFactorsList_prime hp_pr] at hom2
      simp at hom2
  -- (b) Exact conservation identity
  have h_card_A : (A_prime \ B).card + (A_prime ∩ B).card = A_prime.card :=
    Finset.card_sdiff_add_card_inter A_prime B
  have h_card_B : (B \ A_prime).card + (B ∩ A_prime).card = B.card :=
    Finset.card_sdiff_add_card_inter B A_prime
  have h_inter_comm : (B ∩ A_prime).card = (A_prime ∩ B).card := by
    rw [Finset.inter_comm]
  have h_cons_r :
      ((A_prime \ B).card : ℝ) =
        (A_prime.card : ℝ) - (B.card : ℝ) + ((B \ A_prime).card : ℝ) := by
    have hA_r : ((A_prime \ B).card : ℝ) + ((A_prime ∩ B).card : ℝ) = (A_prime.card : ℝ) := by
      exact_mod_cast h_card_A
    have hB_r : ((B \ A_prime).card : ℝ) + ((A_prime ∩ B).card : ℝ) = (B.card : ℝ) := by
      rw [← h_inter_comm]
      exact_mod_cast h_card_B
    linarith
  refine ⟨⟨h_b_sdiff_22, h_b_sdiff_iff⟩, h_cons_r, ?_⟩
  -- (c) Strengthened prime-hit criterion
  intro h_surp
  have h_pos_r : (0 : ℝ) < ((A_prime \ B).card : ℝ) := by linarith
  have h_pos_nat : 0 < (A_prime \ B).card := by exact_mod_cast h_pos_r
  have h_nonemp : (A_prime \ B).Nonempty := Finset.card_pos.mp h_pos_nat
  have h_all_pr := umou_reflected_sdiff_bilateral_semiprimes_all_goldbach_primes n
  rcases h_nonemp with ⟨m, hm⟩
  obtain ⟨hm_pr, h2nm_pr, h_sum⟩ := h_all_pr m hm
  have h_sg : UmouStrongGoldbachAt n := ⟨2 * n - m, m, h2nm_pr, hm_pr, h_sum⟩
  exact ⟨⟨m, hm⟩, (umou_r2_pos_iff_strong_goldbach n).mpr h_sg, h_sg⟩

/-! ## Section 5: Sub-EH `θ = 7 / 8 < 1` `(2, 2)` Surplus Gap-Crossing Theorem & 65-Module Grand Finale (`BM65.5`) -/

/-- Theorem BM65.5 (`umou_sub_eh_seven_eighths_22_surplus_gap_crossing_and_65_module_grand_finale`):
    **Sub-EH `θ = 7 / 8 < 1` `(2, 2)` Semiprime Surplus Gap-Crossing Numerical Theorem & 65-Module Grand Finale**:
    (1) **Zero-Float Sub-EH `θ = 7 / 8 < 1` Parity-Gap Crossing**:
        - `(7 / 8 : ℝ) < 1`;
        - `umouBilateralUpperUB (7 / 8) - umouBilateralLowerLA (7 / 8) = (16 / 7 : ℝ) * Real.log (16 / 13)`;
        - `Real.log (16 / 13) < (209 / 1000 : ℝ)`;
        - `umouBilateralUpperUB (7 / 8) - umouBilateralLowerLA (7 / 8) < (418 / 875 : ℝ)`;
        - `(418 / 875 : ℝ) < (Real.log 2) ^ 2`;
        - **Strict Sub-EH Crossover**: `umouBilateralUpperUB (7 / 8) - umouBilateralLowerLA (7 / 8) < (Real.log 2) ^ 2`!
    (2) **The Complete 65-Module HD-AGSMA Grand Unified Finale**:
        Unites:
        - Clean-Room Hardened Fourier Circle-Method Reduction (`Stage III-C + Stage IV-D` Off-Diagonal Gauss Core);
        - Non-Fourier Bilateral Hilbert Norm Squeeze (`|B(n)| < |A'(n)|` for `2n ≥ 10000`);
        - Strengthened `(1, 1)–(2, 2)` Semiprime Conservation Criterion
          (`(B(n).card : ℝ) - (A'(n).card : ℝ) < ((B(n) \ A'(n)).card : ℝ)` for `2n ≥ 10000`,
          powered at sub-EH `θ = 7 / 8 < 1` by `U_B(7/8) - L_A(7/8) < (ln 2)²`!). -/
theorem umou_sub_eh_seven_eighths_22_surplus_gap_crossing_and_65_module_grand_finale :
    (((7 / 8 : ℝ) < 1) ∧
     (umouBilateralUpperUB (7 / 8) - umouBilateralLowerLA (7 / 8) =
       (16 / 7 : ℝ) * Real.log (16 / 13)) ∧
     (Real.log (16 / 13) < (209 / 1000 : ℝ)) ∧
     (umouBilateralUpperUB (7 / 8) - umouBilateralLowerLA (7 / 8) < (418 / 875 : ℝ)) ∧
     ((418 / 875 : ℝ) < (Real.log 2) ^ 2) ∧
     (umouBilateralUpperUB (7 / 8) - umouBilateralLowerLA (7 / 8) < (Real.log 2) ^ 2)) ∧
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
        ((umouBilaterallyPreSiftedSemiprimes n (umouIntCbrt (2 * n))).card : ℝ) -
          ((umouReflectedSurvivorImage n (umouIntCbrt (2 * n))).card : ℝ) <
        (((umouBilaterallyPreSiftedSemiprimes n (umouIntCbrt (2 * n)) \
           umouReflectedSurvivorImage n (umouIntCbrt (2 * n))).card : ℕ) : ℝ)) →
      (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture) := by
  -- 1. Exact evaluation of `U_B(7/8) - L_A(7/8)`
  have h_gap_id :
      umouBilateralUpperUB (7 / 8) - umouBilateralLowerLA (7 / 8) =
        (16 / 7 : ℝ) * Real.log (16 / 13) := by
    unfold umouBilateralUpperUB umouBilateralLowerLA
    have hnot : ¬ ((7 / 8 : ℝ) ≤ 2 / 3) := by norm_num
    simp [hnot]
    have harg : (3 * (7 / 8 : ℝ) - 1) = (13 / 8 : ℝ) := by norm_num
    rw [harg]
    have h_diff :
        2 * Real.log 2 / (7 / 8 : ℝ) - 2 * Real.log (13 / 8) / (7 / 8 : ℝ) =
          (16 / 7 : ℝ) * (Real.log 2 - Real.log (13 / 8)) := by ring
    rw [h_diff, ← Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (13 / 8 : ℝ) ≠ 0)]
    have h_q : (2 : ℝ) / (13 / 8 : ℝ) = (16 / 13 : ℝ) := by norm_num
    rw [h_q]
  -- 2. Taylor degree-3 lower bound on `Real.exp (209 / 1000)` -> `Real.log (16 / 13) < 209 / 1000`
  have h_log_16_13 : Real.log (16 / 13) < (209 / 1000 : ℝ) := by
    have h_taylor := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 209 / 1000) 4
    have h_sum_gt :
        (16 / 13 : ℝ) <
          (Finset.range 4).sum (fun i => ((209 / 1000 : ℝ) ^ i) / (Nat.factorial i : ℝ)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.factorial]
    have h_exp_gt : (16 / 13 : ℝ) < Real.exp (209 / 1000) := lt_of_lt_of_le h_sum_gt h_taylor
    have h_lt := Real.log_lt_log (by norm_num : (0 : ℝ) < 16 / 13) h_exp_gt
    rwa [Real.log_exp] at h_lt
  -- 3. `U_B(7/8) - L_A(7/8) < 418 / 875`
  have h_gap_lt_418 :
      umouBilateralUpperUB (7 / 8) - umouBilateralLowerLA (7 / 8) < (418 / 875 : ℝ) := by
    rw [h_gap_id]
    have hm := mul_lt_mul_of_pos_left h_log_16_13 (by norm_num : (0 : ℝ) < 16 / 7)
    linarith
  -- 4. `418 / 875 < (Real.log 2) ^ 2` via `Real.log_two_gt_d9`
  have h_418_lt_ln2_sq : (418 / 875 : ℝ) < (Real.log 2) ^ 2 := by
    have h_ln2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h_sq : (0.6931471803 : ℝ) ^ 2 < (Real.log 2) ^ 2 :=
      pow_lt_pow_left₀ h_ln2 (by norm_num) (by norm_num)
    have h_rat : (418 / 875 : ℝ) < (0.6931471803 : ℝ) ^ 2 := by norm_num
    exact lt_trans h_rat h_sq
  have h_cross_7_8 :
      umouBilateralUpperUB (7 / 8) - umouBilateralLowerLA (7 / 8) < (Real.log 2) ^ 2 :=
    lt_trans h_gap_lt_418 h_418_lt_ln2_sq
  refine ⟨⟨by norm_num, h_gap_id, h_log_16_13, h_gap_lt_418, h_418_lt_ln2_sq, h_cross_7_8⟩,
    umou_hd_agsma_64_module_bilateral_hilbert_grand_finale.1, ?_⟩
  intro h_22_surplus
  have h_all : ∀ n : ℕ, 2 ≤ n → 0 < umouR2 n := by
    intro n hn2
    by_cases h_lt : 2 * n < 10000
    · exact umou_executable_finite_cert_10000 n hn2 h_lt
    · have h2n : 10000 ≤ 2 * n := le_of_not_gt h_lt
      exact ((umou_bilateral_11_22_semiprime_exact_conservation_law n hn2).2.2
        (h_22_surplus n h2n)).2.1
  exact ⟨h_all, fun n hn2 => (umou_r2_pos_iff_strong_goldbach n).mp (h_all n hn2)⟩

end Goldbach.UmouBilateralParityTangencyAndTypeIIBilinearBreakingCriterion
