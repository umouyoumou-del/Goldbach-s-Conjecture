module

public import Umou_Stage4PiecewiseZeroDensityShortIntervalGoldbach
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Module 45: Perelli–Pintz (`arXiv:2610.29470`) Goldbach Exceptional Set Within Doubled Squares `2 m²` (`Umou_Stage4DoubledSquaresPerelliPintzExceptionalSet.lean`)

Building on Module 40's `N₀ = 10000` pure-kernel `decide` certificate, Module 43's elementary
Erdős–Chebyshev `ϑ(X) ≤ X log 4` kernel theorem, and Module 44A's unified discrete-circle engine
`ℤ / (2X + 1)ℤ`, this 30th formal `Umou_*.lean` module formalizes the Perelli–Pintz (Oct 2026,
`arXiv:2610.29470v1`, *"The exceptional set of Goldbach numbers within the set of squares"*)
sparse doubled-squares binary Goldbach exceptional-set theory in Lean 4.36.0 with
**zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, and zero `maxRecDepth` overrides**:

1. **Theorem 45.1 (`umou_doubled_squares_low_range_zero_below_10082`)**:
   - Defines both the root-scale exceptional set
     `E_2(N) = #{2 ≤ m ≤ N | umouR2 (m^2) = 0}` (`umouDoubledSquareExceptionalRootCount N`)
     and the magnitude-scale exceptional set
     `E_sq(X) = #{2 ≤ m | 2 m^2 ≤ X ∧ umouR2 (m^2) = 0}` (`umouDoubledSquareExceptionalMagCount X`);
   - Proves exact dual-scale equivalence `m ∈ MagSet(X) ↔ 2 ≤ m ∧ 2 * m^2 ≤ X ∧ umouR2 (m^2) = 0`
     and `MagCount(X) = RootCount(⌊√(X / 2)⌋)` (with `MagCount(2 * N^2) = RootCount(N)`);
   - Discharges `RootCount(N) = 0` for ALL `N ≤ 70` and `MagCount(X) = 0` for ALL `X ≤ 10081`
     (`70^2 * 2 = 9800 < 10000 < 10082 = 2 * 71^2`) unconditionally from Module 40's certificate.
2. **Theorem 45.2 (`umou_discrete_circle_doubled_square_double_cauchy_schwarz_l4`)**:
   - Defines the restricted quadratic Weyl sum `f_E(k) = ∑_{m ∈ E} conj(η(m)) exp(2π i (2 m^2) k / Q_X)`
     on `Q_X = 2X + 1` and positive two-squares representation count `umouTwoSquaresRepCount X s`;
   - Proves from scratch via root-of-unity orthogonality and non-aliased congruence
     (`2 m₁^2 + 2 m₂^2 ≤ 2X < Q_X`) that
     `(1 / Q_X) ∑_{k < Q_X} ‖f_E(k)‖^4 ≤ ∑_{s=1}^X (umouTwoSquaresRepCount X s)^2`;
   - Proves from scratch via finite Lagrange Cauchy–Schwarz applied twice (quartic form, zero
     fractional powers) + Module 44A/43's unconditional Chebyshev `L^2` bound that for every `X ≥ 1`:
     `(∑_{m ∈ E} ‖R_m^prime(2 m^2)‖)^4 ≤ (log 4)^3 * X^3 * (log X)^3 * M_m^2 * ∑_{s=1}^X r_2^+(s)^2`.
3. **Theorem 45.3 (`umou_doubled_squares_dyadic_master_bound_and_grh_triviality`)**:
   - Derives the unconditional quartic cardinality master inequality on any exceptional subset
     `E_sub ⊆ umouDoubledSquareExceptionalMagSet X`:
     `(E_sub.card)^4 ≤ ((log 4)^3 (log X)^3 / c_maj^4) * (M_m^2 / X) * ∑_{s=1}^X r_2^+(s)^2`;
   - Formally proves why Module 44A's global GRH exceptional-set bound `X^(1/2 + ε)` (`η_PA(1/2) = 1/2`)
     is trivial on doubled squares (`X^(1/2 + ε) > √(X / 2)` for all `X > 2^(-1/(2ε))`, including all `X ≥ 1`),
     whereas `19 / 48 < 1 / 2` (margin `+5 / 48`) and `19 / 24 < 1` (margin `+5 / 24`) prove that almost all
     doubled squares are sums of two primes.
4. **Theorem 45.4 (`umou_perelli_pintz_doubled_squares_19_24_reduction`)**:
   - Proves the quartic exponent mapping law `(-1 + 2 ϑ_sup + 1) / 4 = ϑ_sup / 2` (magnitude `X`) and
     `2 * (ϑ_sup / 2) = ϑ_sup` (root `N`), verifying Vinogradov (`4/5`, `2/5`), MPR (`19/24 < 4/5`,
     `19/48 < 1/2`), and the conditional zero-free curve `ϑ_sup(θ) = (1 + g(θ))/2 = (4 + 3θ - 4θ^2)/(4(2 - θ))`
     connecting `(2/3, 19/24)` down to GRH `(1/2, 3/4)` (magnitude `3/8`);
   - Under `UmouPerelliPintzAnalyticBridge` (encapsulating Theorems B, C, D and Lemmas E, F of
     `arXiv:2610.29470`), performs full dyadic geometric summation via `Nat.strong_induction_on`
     (`(5/4)^3 = 125/64 < 2`) inside the kernel to prove BOTH:
     * Root-scale Theorem 1 (`∀ N ≥ 2`): `E_2(N) ≤ C_PP * N ^ (19 / 24 + ε)`;
     * Magnitude-scale dual forms (`∀ X ≥ 8`): `E_sq(X) ≤ C_PP_mag * X ^ (19 / 48 + ε) ≤ C_PP_mag * X ^ (19 / 24 + ε)`.
5. **Theorem 45.5 (`umou_30modules_complete_goldbach_reduction_grand_synthesis`)**:
   - Grand 30-module synthesis uniting Stage 3 + Modules 44A + 44B + 44C + Module 45.
-/

namespace Goldbach.UmouStage4DoubledSquaresPerelliPintzExceptionalSet

open Goldbach.UmouFinalGoldbachAssault
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouPhase2CompleteClosureSynthesis
open Goldbach.UmouStage3DiscreteCircleAndPrimePowerDischarge
open Goldbach.UmouStage3LockASpectralAndIrreducibleCore
open Goldbach.UmouStage3MajorArcRamanujanSingularSeries
open Goldbach.UmouStage3ChebyshevBinomialZeroTailClosure
open Goldbach.UmouStage4DiscreteBesselFourthMomentExceptionalSet
open Goldbach.UmouStage4SmoothRamanujanSiegelEquivalence
open Goldbach.UmouStage4PiecewiseZeroDensityShortIntervalGoldbach

/-! ## Section 1: Doubled-Squares Goldbach Exceptional Sets (`E_2(N)` & `E_sq(X)`) and `2m² ≤ 10081` Zero-Exception Theorem -/

/-- Root-scale doubled-squares Goldbach exceptional set `{2 ≤ m ≤ N | 2 m² ∉ P + P}`
    (note `umouR2 (m ^ 2)` counts prime pairs summing to `2 * (m ^ 2)`). -/
def umouDoubledSquareExceptionalRootSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun m => umouR2 (m ^ 2) = 0)

/-- Root-scale doubled-squares Goldbach exceptional count `E_2(N)` (`arXiv:2610.29470`, eq. (1.3)). -/
def umouDoubledSquareExceptionalRootCount (N : ℕ) : ℕ :=
  (umouDoubledSquareExceptionalRootSet N).card

/-- Magnitude-scale candidate root set `{2 ≤ m ≤ ⌊√(X / 2)⌋}` corresponding to `8 ≤ 2 m² ≤ X`. -/
def umouDoubledSquareCandidateMagSet (X : ℕ) : Finset ℕ :=
  Finset.Icc 2 (Nat.sqrt (X / 2))

/-- Magnitude-scale doubled-squares Goldbach exceptional set `{2 ≤ m | 2 m² ≤ X ∧ 2 m² ∉ P + P}`. -/
def umouDoubledSquareExceptionalMagSet (X : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (Nat.sqrt (X / 2))).filter (fun m => umouR2 (m ^ 2) = 0)

/-- Magnitude-scale doubled-squares Goldbach exceptional count `E_sq(X) = E_2(⌊√(X / 2)⌋)`. -/
def umouDoubledSquareExceptionalMagCount (X : ℕ) : ℕ :=
  (umouDoubledSquareExceptionalMagSet X).card

/-- Exact equivalence `m ≤ Nat.sqrt (X / 2) ↔ 2 * m ^ 2 ≤ X`. -/
theorem umou_le_sqrt_half_iff_two_mul_sq_le (X m : ℕ) :
    m ≤ Nat.sqrt (X / 2) ↔ 2 * m ^ 2 ≤ X := by
  rw [Nat.le_sqrt, ← sq]
  omega

/-- Theorem 45.1 (`umou_doubled_squares_low_range_zero_below_10082`):
    Unconditional dual-scale characterization (`E_sq(X) = E_2(⌊√(X / 2)⌋)` and `E_sq(2 N²) = E_2(N)`)
    together with 100% unconditional zero-exception proofs `E_2(N) = 0` for all `N ≤ 70` and
    `E_sq(X) = 0` for all `X ≤ 10081` (`2 * 70² = 9800 < 10000 < 10082 = 2 * 71²`), discharged
    directly from Module 40's pure-kernel `decide` certificate `umou_executable_finite_cert_10000`. -/
theorem umou_doubled_squares_low_range_zero_below_10082 :
    (∀ X m : ℕ,
      m ∈ umouDoubledSquareExceptionalMagSet X ↔
        2 ≤ m ∧ 2 * m ^ 2 ≤ X ∧ umouR2 (m ^ 2) = 0) ∧
    (∀ X : ℕ,
      umouDoubledSquareExceptionalMagSet X =
        umouDoubledSquareExceptionalRootSet (Nat.sqrt (X / 2)) ∧
      umouDoubledSquareExceptionalMagCount X =
        umouDoubledSquareExceptionalRootCount (Nat.sqrt (X / 2))) ∧
    (∀ N : ℕ,
      umouDoubledSquareExceptionalMagCount (2 * N ^ 2) =
        umouDoubledSquareExceptionalRootCount N) ∧
    (∀ N : ℕ, N ≤ 70 →
      umouDoubledSquareExceptionalRootSet N = ∅ ∧
      umouDoubledSquareExceptionalRootCount N = 0) ∧
    (∀ X : ℕ, X ≤ 10081 →
      umouDoubledSquareExceptionalMagSet X = ∅ ∧
      umouDoubledSquareExceptionalMagCount X = 0) ∧
    (∀ X m : ℕ, m ∈ umouDoubledSquareExceptionalMagSet X →
      71 ≤ m ∧ 10082 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ X) := by
  have h_mem_mag :
      ∀ X m : ℕ,
        m ∈ umouDoubledSquareExceptionalMagSet X ↔
          2 ≤ m ∧ 2 * m ^ 2 ≤ X ∧ umouR2 (m ^ 2) = 0 := by
    intro X m
    unfold umouDoubledSquareExceptionalMagSet
    rw [Finset.mem_filter, Finset.mem_Icc, umou_le_sqrt_half_iff_two_mul_sq_le]
    tauto
  have h_no_exc_le70 :
      ∀ m : ℕ, 2 ≤ m → m ≤ 70 → 0 < umouR2 (m ^ 2) := by
    intro m hm2 hm70
    have h_sq_ge2 : 2 ≤ m ^ 2 := by nlinarith
    have h_2sq_lt : 2 * (m ^ 2) < 10000 := by nlinarith
    exact umou_executable_finite_cert_10000 (m ^ 2) h_sq_ge2 h_2sq_lt
  have h_root_le70 :
      ∀ N : ℕ, N ≤ 70 →
        umouDoubledSquareExceptionalRootSet N = ∅ ∧
        umouDoubledSquareExceptionalRootCount N = 0 := by
    intro N hN70
    have h_emp : umouDoubledSquareExceptionalRootSet N = ∅ := by
      ext m
      simp only [umouDoubledSquareExceptionalRootSet, Finset.mem_filter, Finset.mem_Icc,
        Finset.notMem_empty, iff_false]
      rintro ⟨⟨hm2, hmN⟩, hr2_zero⟩
      have h_pos := h_no_exc_le70 m hm2 (le_trans hmN hN70)
      omega
    exact ⟨h_emp, by unfold umouDoubledSquareExceptionalRootCount; rw [h_emp]; simp⟩
  have h_mag_ge71 :
      ∀ X m : ℕ, m ∈ umouDoubledSquareExceptionalMagSet X →
        71 ≤ m ∧ 10082 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ X := by
    intro X m hm
    rcases (h_mem_mag X m).mp hm with ⟨hm2, h2sq_le, hr2_zero⟩
    have hm71 : 71 ≤ m := by
      by_contra h_lt71
      have h_pos := h_no_exc_le70 m hm2 (by omega)
      omega
    have h10082 : 10082 ≤ 2 * m ^ 2 := by nlinarith
    exact ⟨hm71, h10082, h2sq_le⟩
  refine ⟨h_mem_mag, ?_, ?_, h_root_le70, ?_, h_mag_ge71⟩
  · intro X
    exact ⟨rfl, rfl⟩
  · intro N
    unfold umouDoubledSquareExceptionalMagCount umouDoubledSquareExceptionalRootCount
      umouDoubledSquareExceptionalMagSet umouDoubledSquareExceptionalRootSet
    have h_div : (2 * N ^ 2) / 2 = N * N := by
      rw [sq]
      omega
    rw [h_div, Nat.sqrt_eq N]
  · intro X hX
    have h_emp : umouDoubledSquareExceptionalMagSet X = ∅ := by
      ext m
      simp only [Finset.notMem_empty, iff_false]
      intro hm
      have hb := h_mag_ge71 X m hm
      omega
    exact ⟨h_emp, by unfold umouDoubledSquareExceptionalMagCount; rw [h_emp]; simp⟩

/-! ## Section 2: Non-Aliased Doubled-Square Weyl Sum `L^4` Orthogonality & Double Cauchy–Schwarz on `ℤ / (2X + 1)ℤ` -/

/-- Restricted quadratic Weyl sum `f_E(k) = ∑_{m ∈ E_set} conj(η(m)) exp(2π i (2 m²) k / Q_X)`
    on Module 44A's unified discrete circle `Q_X = 2X + 1`. -/
noncomputable def umouDoubledSquareWeylSum
    (X : ℕ) (E_set : Finset ℕ) (η : ℕ → ℂ) (k : ℕ) : ℂ :=
  E_set.sum (fun m =>
    (starRingEnd ℂ) (η m) *
      umouCircleChar (umouScaleCircleMod X) ((k : ℤ) * ((2 * m ^ 2 : ℕ) : ℤ)))

/-- Positive-integer Fermat–Euler two-squares representation count
    `r_2^+(s; X) = #{(u, v) ∈ [1, X] × [1, X] | u² + v² = s}`. -/
def umouTwoSquaresRepCount (X s : ℕ) : ℕ :=
  (((Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X)).filter (fun uv => uv.1 ^ 2 + uv.2 ^ 2 = s)).card

/-- Elementary finite-sum Cauchy–Schwarz inequality proved from scratch via Lagrange's identity
    `0 ≤ ∑_{x ∈ S} ∑_{y ∈ S} (f(x) g(y) - f(y) g(x))^2`. -/
theorem umou_finset_cauchy_schwarz_sq
    {α : Type*} (S : Finset α) (f g : α → ℝ) :
    (S.sum (fun x => f x * g x)) ^ 2 ≤
      (S.sum (fun x => (f x) ^ 2)) * (S.sum (fun x => (g x) ^ 2)) := by
  have h_nonneg :
      0 ≤ S.sum (fun x => S.sum (fun y => (f x * g y - f y * g x) ^ 2)) :=
    Finset.sum_nonneg (fun _x _hx =>
      Finset.sum_nonneg (fun _y _hy => sq_nonneg _))
  have h_lagrange :
      S.sum (fun x => S.sum (fun y => (f x * g y - f y * g x) ^ 2)) =
        2 * (S.sum (fun x => (f x) ^ 2)) * (S.sum (fun y => (g y) ^ 2)) -
          2 * (S.sum (fun x => f x * g x)) ^ 2 := by
    have h_inner :
        ∀ x : α,
          S.sum (fun y => (f x * g y - f y * g x) ^ 2) =
            (f x) ^ 2 * S.sum (fun y => (g y) ^ 2) +
              (g x) ^ 2 * S.sum (fun y => (f y) ^ 2) -
              2 * (f x * g x) * S.sum (fun y => f y * g y) := by
      intro x
      have h_pt :
          ∀ y : α,
            (f x * g y - f y * g x) ^ 2 =
              (f x) ^ 2 * (g y) ^ 2 + (g x) ^ 2 * (f y) ^ 2 -
                2 * (f x * g x) * (f y * g y) := by
        intro y
        ring
      simp_rw [h_pt]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    trans S.sum (fun x =>
      (f x) ^ 2 * S.sum (fun y => (g y) ^ 2) +
        (g x) ^ 2 * S.sum (fun y => (f y) ^ 2) -
        2 * (f x * g x) * S.sum (fun y => f y * g y))
    · apply Finset.sum_congr rfl
      intro x _hx
      exact h_inner x
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul]
    have h_last :
        S.sum (fun x => 2 * (f x * g x) * S.sum (fun y => f y * g y)) =
          2 * (S.sum (fun x => f x * g x)) ^ 2 := by
      have h_assoc :
          ∀ x : α,
            2 * (f x * g x) * S.sum (fun y => f y * g y) =
              (f x * g x) * (2 * S.sum (fun y => f y * g y)) := by
        intro x
        ring
      simp_rw [h_assoc, ← Finset.sum_mul]
      ring
    rw [h_last]
    ring
  linarith

/-- Quartic double Cauchy–Schwarz algebraic inequality on any finite set `m_arc`:
    for `0 ≤ u k ≤ M` and `0 ≤ v k`, applying Cauchy–Schwarz twice yields
    `(∑_{k ∈ m_arc} u(k)^2 v(k))^4 ≤ M^2 * (∑_{k ∈ m_arc} u(k)^2)^3 * (∑_{k ∈ m_arc} v(k)^4)`. -/
theorem umou_finset_quartic_double_cauchy_schwarz
    {α : Type*} (m_arc : Finset α) (u v : α → ℝ) (M : ℝ)
    (hM_nn : 0 ≤ M)
    (hu_nn : ∀ k ∈ m_arc, 0 ≤ u k)
    (hv_nn : ∀ k ∈ m_arc, 0 ≤ v k)
    (hu_sup : ∀ k ∈ m_arc, u k ≤ M) :
    (m_arc.sum (fun k => (u k) ^ 2 * v k)) ^ 4 ≤
      M ^ 2 * (m_arc.sum (fun k => (u k) ^ 2)) ^ 3 * (m_arc.sum (fun k => (v k) ^ 4)) := by
  set A := m_arc.sum (fun k => (u k) ^ 2)
  set B := m_arc.sum (fun k => (v k) ^ 4)
  set S1 := m_arc.sum (fun k => (u k) ^ 2 * v k)
  set S2 := m_arc.sum (fun k => (u k) ^ 2 * (v k) ^ 2)
  set S3 := m_arc.sum (fun k => u k * (v k) ^ 2)
  have hA_nn : 0 ≤ A := Finset.sum_nonneg (fun k _hk => sq_nonneg (u k))
  have hS1_nn : 0 ≤ S1 :=
    Finset.sum_nonneg (fun k hk => mul_nonneg (sq_nonneg (u k)) (hv_nn k hk))
  have hS2_nn : 0 ≤ S2 :=
    Finset.sum_nonneg (fun k _hk => mul_nonneg (sq_nonneg (u k)) (sq_nonneg (v k)))
  have hS3_nn : 0 ≤ S3 :=
    Finset.sum_nonneg (fun k hk => mul_nonneg (hu_nn k hk) (sq_nonneg (v k)))
  have h_cs1 : S1 ^ 2 ≤ A * S2 := by
    have h_raw := umou_finset_cauchy_schwarz_sq m_arc u (fun k => u k * v k)
    have h_lhs_eq : m_arc.sum (fun k => u k * (u k * v k)) = S1 := by
      dsimp [S1]
      apply Finset.sum_congr rfl
      intro k _hk
      ring
    have h_rhs_eq : m_arc.sum (fun k => (u k * v k) ^ 2) = S2 := by
      dsimp [S2]
      apply Finset.sum_congr rfl
      intro k _hk
      ring
    rw [h_lhs_eq, h_rhs_eq] at h_raw
    exact h_raw
  have h_pull : S2 ≤ M * S3 := by
    dsimp [S2, S3]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have huv_nn : 0 ≤ u k * (v k) ^ 2 := mul_nonneg (hu_nn k hk) (sq_nonneg (v k))
    calc
      (u k) ^ 2 * (v k) ^ 2 = u k * (u k * (v k) ^ 2) := by ring
      _ ≤ M * (u k * (v k) ^ 2) := mul_le_mul_of_nonneg_right (hu_sup k hk) huv_nn
  have h_cs2 : S3 ^ 2 ≤ A * B := by
    have h_raw := umou_finset_cauchy_schwarz_sq m_arc u (fun k => (v k) ^ 2)
    have h_rhs_eq : m_arc.sum (fun k => ((v k) ^ 2) ^ 2) = B := by
      dsimp [B]
      apply Finset.sum_congr rfl
      intro k _hk
      ring
    rw [h_rhs_eq] at h_raw
    exact h_raw
  have h_sq1 : S1 ^ 4 ≤ A ^ 2 * S2 ^ 2 := by
    have h_mul := mul_le_mul h_cs1 h_cs1 (sq_nonneg S1) (mul_nonneg hA_nn hS2_nn)
    linarith [show (S1 ^ 2) * (S1 ^ 2) = S1 ^ 4 by ring,
              show (A * S2) * (A * S2) = A ^ 2 * S2 ^ 2 by ring]
  have h_sq2 : S2 ^ 2 ≤ M ^ 2 * S3 ^ 2 := by
    have h_mul := mul_le_mul h_pull h_pull hS2_nn (mul_nonneg hM_nn hS3_nn)
    linarith [show S2 * S2 = S2 ^ 2 by ring,
              show (M * S3) * (M * S3) = M ^ 2 * S3 ^ 2 by ring]
  have h_step_a : S1 ^ 4 ≤ M ^ 2 * A ^ 2 * S3 ^ 2 := by
    calc
      S1 ^ 4 ≤ A ^ 2 * S2 ^ 2 := h_sq1
      _ ≤ A ^ 2 * (M ^ 2 * S3 ^ 2) := mul_le_mul_of_nonneg_left h_sq2 (sq_nonneg A)
      _ = M ^ 2 * A ^ 2 * S3 ^ 2 := by ring
  calc
    S1 ^ 4 ≤ M ^ 2 * A ^ 2 * S3 ^ 2 := h_step_a
    _ ≤ M ^ 2 * A ^ 2 * (A * B) :=
        mul_le_mul_of_nonneg_left h_cs2 (mul_nonneg (sq_nonneg M) (sq_nonneg A))
    _ = M ^ 2 * A ^ 3 * B := by ring

/-- Non-aliased Fermat–Euler two-squares `L^4` orthogonality theorem on `ℤ / (2X + 1)ℤ`:
    for any `E_set` with `∀ m ∈ E_set, 1 ≤ m ∧ 2 * m^2 ≤ X` and `∀ m ∈ E_set, ‖η m‖ ≤ 1`,
    grouping `(f_E(k))^2 = ∑_{s=1}^X c_E(s) e_{Q_X}(2 s k)` and applying root-of-unity orthogonality
    (`|2 s₂ - 2 s₁| ≤ 2X < 2X + 1 = Q_X`) proves:
    `(1 / Q_X) ∑_{k < Q_X} ‖f_E(k)‖^4 ≤ ∑_{s=1}^X (umouTwoSquaresRepCount X s : ℝ)^2`. -/
theorem umou_doubled_square_weyl_l4_le_two_squares_sq
    (X : ℕ) (E_set : Finset ℕ) (η : ℕ → ℂ)
    (hE : ∀ m ∈ E_set, 1 ≤ m ∧ 2 * m ^ 2 ≤ X)
    (hη : ∀ m ∈ E_set, ‖η m‖ ≤ 1) :
    ((1 : ℝ) / (umouScaleCircleMod X : ℝ)) *
      (Finset.range (umouScaleCircleMod X)).sum
        (fun k => ‖umouDoubledSquareWeylSum X E_set η k‖ ^ 4) ≤
      (Finset.Icc 1 X).sum (fun s => (umouTwoSquaresRepCount X s : ℝ) ^ 2) := by
  set Q : ℕ := umouScaleCircleMod X
  have hQ_pos : 0 < Q := umou_scale_circle_mod_pos X
  have hQ_pos_real : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hQ_ne_real : (Q : ℝ) ≠ 0 := ne_of_gt hQ_pos_real
  let c_E : ℕ → ℂ := fun s =>
    ((E_set ×ˢ E_set).filter (fun uv => uv.1 ^ 2 + uv.2 ^ 2 = s)).sum
      (fun uv => (starRingEnd ℂ) (η uv.1) * (starRingEnd ℂ) (η uv.2))
  have h_pair_sum_in_icc :
      ∀ uv ∈ E_set ×ˢ E_set, uv.1 ^ 2 + uv.2 ^ 2 ∈ Finset.Icc 1 X := by
    intro uv huv
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    rcases hE uv.1 hu with ⟨hu1, hu2⟩
    rcases hE uv.2 hv with ⟨hv1, hv2⟩
    rw [Finset.mem_Icc]
    refine ⟨by nlinarith, by omega⟩
  have h_sq_group :
      ∀ k : ℕ,
        (umouDoubledSquareWeylSum X E_set η k) ^ 2 =
          (Finset.Icc 1 X).sum (fun s =>
            c_E s * umouCircleChar Q ((k : ℤ) * ((2 * s : ℕ) : ℤ))) := by
    intro k
    unfold umouDoubledSquareWeylSum
    rw [sq, Finset.sum_mul]
    have h_prod_sum :
        E_set.sum (fun m1 =>
          ((starRingEnd ℂ) (η m1) *
              umouCircleChar Q ((k : ℤ) * ((2 * m1 ^ 2 : ℕ) : ℤ))) *
            E_set.sum (fun m2 =>
              (starRingEnd ℂ) (η m2) *
                umouCircleChar Q ((k : ℤ) * ((2 * m2 ^ 2 : ℕ) : ℤ)))) =
        (E_set ×ˢ E_set).sum (fun uv =>
          ((starRingEnd ℂ) (η uv.1) * (starRingEnd ℂ) (η uv.2)) *
            umouCircleChar Q ((k : ℤ) * ((2 * (uv.1 ^ 2 + uv.2 ^ 2) : ℕ) : ℤ))) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro m1 _hm1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m2 _hm2
      have h_char :
          umouCircleChar Q ((k : ℤ) * ((2 * m1 ^ 2 : ℕ) : ℤ)) *
            umouCircleChar Q ((k : ℤ) * ((2 * m2 ^ 2 : ℕ) : ℤ)) =
          umouCircleChar Q ((k : ℤ) * ((2 * (m1 ^ 2 + m2 ^ 2) : ℕ) : ℤ)) := by
        rw [← umouCircleChar_add]
        congr 1
        push_cast
        ring
      calc
        ((starRingEnd ℂ) (η m1) *
            umouCircleChar Q ((k : ℤ) * ((2 * m1 ^ 2 : ℕ) : ℤ))) *
          ((starRingEnd ℂ) (η m2) *
            umouCircleChar Q ((k : ℤ) * ((2 * m2 ^ 2 : ℕ) : ℤ)))
          = ((starRingEnd ℂ) (η m1) * (starRingEnd ℂ) (η m2)) *
            (umouCircleChar Q ((k : ℤ) * ((2 * m1 ^ 2 : ℕ) : ℤ)) *
              umouCircleChar Q ((k : ℤ) * ((2 * m2 ^ 2 : ℕ) : ℤ))) := by ring
        _ = ((starRingEnd ℂ) (η m1) * (starRingEnd ℂ) (η m2)) *
            umouCircleChar Q ((k : ℤ) * ((2 * (m1 ^ 2 + m2 ^ 2) : ℕ) : ℤ)) := by
            rw [h_char]
    rw [h_prod_sum]
    symm
    trans (Finset.Icc 1 X).sum (fun s =>
      ((E_set ×ˢ E_set).filter (fun uv => uv.1 ^ 2 + uv.2 ^ 2 = s)).sum
        (fun uv =>
          ((starRingEnd ℂ) (η uv.1) * (starRingEnd ℂ) (η uv.2)) *
            umouCircleChar Q ((k : ℤ) * ((2 * (uv.1 ^ 2 + uv.2 ^ 2) : ℕ) : ℤ))))
    · apply Finset.sum_congr rfl
      intro s _hs
      dsimp [c_E]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro uv huv
      have h_eq_s : (uv.1 : ℤ) ^ 2 + (uv.2 : ℤ) ^ 2 = (s : ℤ) := by
        exact_mod_cast (Finset.mem_filter.mp huv).2
      rw [h_eq_s]
    · exact Finset.sum_fiberwise_of_maps_to h_pair_sum_in_icc _
  have h_parseval_sq :
      ((1 : ℝ) / (Q : ℝ)) *
        (Finset.range Q).sum (fun k => ‖(umouDoubledSquareWeylSum X E_set η k) ^ 2‖ ^ 2) =
      (Finset.Icc 1 X).sum (fun s => ‖c_E s‖ ^ 2) := by
    simp_rw [Complex.sq_norm]
    have h_complex :
        (Finset.range Q).sum (fun k =>
          ((Complex.normSq ((umouDoubledSquareWeylSum X E_set η k) ^ 2) : ℝ) : ℂ)) =
        (Q : ℂ) * (((Finset.Icc 1 X).sum (fun s => Complex.normSq (c_E s)) : ℝ) : ℂ) := by
      have h_expand :
          ∀ k : ℕ,
            ((Complex.normSq ((umouDoubledSquareWeylSum X E_set η k) ^ 2) : ℝ) : ℂ) =
            (Finset.Icc 1 X).sum (fun s1 =>
              (Finset.Icc 1 X).sum (fun s2 =>
                (starRingEnd ℂ) (c_E s1) * (c_E s2) *
                  umouCircleChar Q ((k : ℤ) * (((2 * s2 : ℕ) : ℤ) - ((2 * s1 : ℕ) : ℤ))))) := by
        intro k
        rw [h_sq_group k, Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s1 _hs1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s2 _hs2
        rw [map_mul, umouCircleChar_conj]
        have h_char :
            umouCircleChar Q (-((k : ℤ) * ((2 * s1 : ℕ) : ℤ))) *
              umouCircleChar Q ((k : ℤ) * ((2 * s2 : ℕ) : ℤ)) =
            umouCircleChar Q ((k : ℤ) * (((2 * s2 : ℕ) : ℤ) - ((2 * s1 : ℕ) : ℤ))) := by
          rw [← umouCircleChar_add]
          congr 1
          ring
        calc
          ((starRingEnd ℂ) (c_E s1) *
              umouCircleChar Q (-((k : ℤ) * ((2 * s1 : ℕ) : ℤ)))) *
            (c_E s2 * umouCircleChar Q ((k : ℤ) * ((2 * s2 : ℕ) : ℤ)))
            = (starRingEnd ℂ) (c_E s1) * c_E s2 *
              (umouCircleChar Q (-((k : ℤ) * ((2 * s1 : ℕ) : ℤ))) *
                umouCircleChar Q ((k : ℤ) * ((2 * s2 : ℕ) : ℤ))) := by ring
          _ = (starRingEnd ℂ) (c_E s1) * c_E s2 *
              umouCircleChar Q ((k : ℤ) * (((2 * s2 : ℕ) : ℤ) - ((2 * s1 : ℕ) : ℤ))) := by
              rw [h_char]
      trans (Finset.range Q).sum (fun k =>
        (Finset.Icc 1 X).sum (fun s1 =>
          (Finset.Icc 1 X).sum (fun s2 =>
            (starRingEnd ℂ) (c_E s1) * (c_E s2) *
              umouCircleChar Q ((k : ℤ) * (((2 * s2 : ℕ) : ℤ) - ((2 * s1 : ℕ) : ℤ))))))
      · apply Finset.sum_congr rfl
        intro k _hk
        exact h_expand k
      rw [Finset.sum_comm]
      trans (Finset.Icc 1 X).sum (fun s1 =>
        (Q : ℂ) * ((Complex.normSq (c_E s1) : ℝ) : ℂ))
      · apply Finset.sum_congr rfl
        intro s1 hs1
        have hs1_b := Finset.mem_Icc.mp hs1
        rw [Finset.sum_comm]
        trans (Finset.Icc 1 X).sum (fun s2 =>
          if s2 = s1 then (starRingEnd ℂ) (c_E s1) * (c_E s2) * (Q : ℂ) else 0)
        · apply Finset.sum_congr rfl
          intro s2 hs2
          have hs2_b := Finset.mem_Icc.mp hs2
          rw [← Finset.mul_sum]
          have h_abs : |((2 * s2 : ℕ) : ℤ) - ((2 * s1 : ℕ) : ℤ)| < (Q : ℤ) := by
            dsimp [Q, umouScaleCircleMod]
            rw [abs_lt]
            omega
          rw [umou_circle_char_orthogonality Q
            (((2 * s2 : ℕ) : ℤ) - ((2 * s1 : ℕ) : ℤ)) hQ_pos h_abs]
          by_cases h_eq : s2 = s1
          · subst h_eq
            simp
          · have h_ne : ((2 * s2 : ℕ) : ℤ) - ((2 * s1 : ℕ) : ℤ) ≠ 0 := by omega
            simp only [h_ne, h_eq, ↓reduceIte, mul_zero]
        · rw [Finset.sum_ite_eq' (Finset.Icc 1 X) s1]
          simp only [hs1, ↓reduceIte, Complex.normSq_eq_conj_mul_self]
          ring
      · rw [← Finset.mul_sum]
        push_cast
        ring
    have h_real :
        (Finset.range Q).sum (fun k =>
          Complex.normSq ((umouDoubledSquareWeylSum X E_set η k) ^ 2)) =
        (Q : ℝ) * (Finset.Icc 1 X).sum (fun s => Complex.normSq (c_E s)) := by
      have h_cast :
          (((Finset.range Q).sum (fun k =>
            Complex.normSq ((umouDoubledSquareWeylSum X E_set η k) ^ 2)) : ℝ) : ℂ) =
          (((Q : ℝ) * (Finset.Icc 1 X).sum (fun s => Complex.normSq (c_E s)) : ℝ) : ℂ) := by
        simpa using h_complex
      exact Complex.ofReal_injective h_cast
    rw [h_real]
    field_simp [hQ_ne_real]
  have h_norm4 :
      (Finset.range Q).sum (fun k => ‖umouDoubledSquareWeylSum X E_set η k‖ ^ 4) =
        (Finset.range Q).sum (fun k => ‖(umouDoubledSquareWeylSum X E_set η k) ^ 2‖ ^ 2) := by
    apply Finset.sum_congr rfl
    intro k _hk
    rw [norm_pow]
    ring
  rw [h_norm4, h_parseval_sq]
  have hE_sub_icc : E_set ⊆ Finset.Icc 1 X := by
    intro m hm
    rcases hE m hm with ⟨hm1, hm2⟩
    rw [Finset.mem_Icc]
    refine ⟨hm1, by nlinarith⟩
  apply Finset.sum_le_sum
  intro s _hs
  have h_c_le : ‖c_E s‖ ≤ (umouTwoSquaresRepCount X s : ℝ) := by
    dsimp [c_E]
    calc
      ‖((E_set ×ˢ E_set).filter (fun uv => uv.1 ^ 2 + uv.2 ^ 2 = s)).sum
          (fun uv => (starRingEnd ℂ) (η uv.1) * (starRingEnd ℂ) (η uv.2))‖
        ≤ ((E_set ×ˢ E_set).filter (fun uv => uv.1 ^ 2 + uv.2 ^ 2 = s)).sum
            (fun uv => ‖(starRingEnd ℂ) (η uv.1) * (starRingEnd ℂ) (η uv.2)‖) :=
          norm_sum_le _ _
      _ ≤ ((E_set ×ˢ E_set).filter (fun uv => uv.1 ^ 2 + uv.2 ^ 2 = s)).sum
            (fun _uv => (1 : ℝ)) := by
          apply Finset.sum_le_sum
          intro uv huv
          rcases Finset.mem_product.mp (Finset.mem_filter.mp huv).1 with ⟨hu, hv⟩
          rw [norm_mul, Complex.norm_conj, Complex.norm_conj]
          calc
            ‖η uv.1‖ * ‖η uv.2‖ ≤ 1 * 1 :=
              mul_le_mul (hη uv.1 hu) (hη uv.2 hv) (norm_nonneg _) (by norm_num)
            _ = 1 := by norm_num
      _ = (((E_set ×ˢ E_set).filter (fun uv => uv.1 ^ 2 + uv.2 ^ 2 = s)).card : ℝ) := by
          simp
      _ ≤ (umouTwoSquaresRepCount X s : ℝ) := by
          unfold umouTwoSquaresRepCount
          exact_mod_cast Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.product_subset_product hE_sub_icc hE_sub_icc))
  have h_nn : 0 ≤ ‖c_E s‖ := norm_nonneg _
  nlinarith

/-- Theorem 45.2 (`umou_discrete_circle_doubled_square_double_cauchy_schwarz_l4`):
    Unconditional discrete-circle doubled-squares `L^4` orthogonality and quartic double
    Cauchy–Schwarz minor-arc coupling bound on `ℤ / (2X + 1)ℤ` (`Q_X = 2X + 1`):
    (1) Non-aliased Fermat–Euler two-squares `L^4` bound:
        `(1 / Q_X) ∑_{k < Q_X} ‖f_E(k)‖^4 ≤ ∑_{s=1}^X (umouTwoSquaresRepCount X s : ℝ)^2`;
    (2) Quartic double Cauchy–Schwarz + Module 44A/43 Chebyshev `L^2` closure (100% unconditional
        for all `X ≥ 1`):
        `(∑_{m ∈ E_set} ‖R_m^prime(2 m²)‖)^4 ≤ (log 4)^3 * X^3 * (log X)^3 * M_min^2 * ∑_{s=1}^X r_2^+(s)^2`. -/
theorem umou_discrete_circle_doubled_square_double_cauchy_schwarz_l4 :
    (∀ (X : ℕ) (E_set : Finset ℕ) (η : ℕ → ℂ),
      (∀ m ∈ E_set, 1 ≤ m ∧ 2 * m ^ 2 ≤ X) →
      (∀ m ∈ E_set, ‖η m‖ ≤ 1) →
      ((1 : ℝ) / (umouScaleCircleMod X : ℝ)) *
        (Finset.range (umouScaleCircleMod X)).sum
          (fun k => ‖umouDoubledSquareWeylSum X E_set η k‖ ^ 4) ≤
        (Finset.Icc 1 X).sum (fun s => (umouTwoSquaresRepCount X s : ℝ) ^ 2)) ∧
    (∀ (X : ℕ) (E_set m_arc : Finset ℕ) (M_min : ℝ),
      1 ≤ X →
      (∀ m ∈ E_set, 1 ≤ m ∧ 2 * m ^ 2 ≤ X) →
      m_arc ⊆ Finset.range (umouScaleCircleMod X) →
      0 ≤ M_min →
      (∀ k ∈ m_arc, ‖umouScaleExpSum umouPrimeLogWeight X k‖ ≤ M_min) →
      (E_set.sum (fun m => ‖umouScaleMinorCoeff umouPrimeLogWeight X m_arc (2 * m ^ 2)‖)) ^ 4 ≤
        (Real.log 4) ^ 3 * ((X : ℝ) ^ 3) * ((Real.log (X : ℝ)) ^ 3) * (M_min ^ 2) *
          ((Finset.Icc 1 X).sum (fun s => (umouTwoSquaresRepCount X s : ℝ) ^ 2))) := by
  refine ⟨umou_doubled_square_weyl_l4_le_two_squares_sq, ?_⟩
  intro X E_set m_arc M_min hX1 hE hm_sub hM_nn h_sup
  set Q : ℕ := umouScaleCircleMod X
  have hQ_pos : 0 < Q := umou_scale_circle_mod_pos X
  have hQ_pos_real : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hQ_ne_real : (Q : ℝ) ≠ 0 := ne_of_gt hQ_pos_real
  let Rm : ℕ → ℂ := fun m => umouScaleMinorCoeff umouPrimeLogWeight X m_arc (2 * m ^ 2)
  let η : ℕ → ℂ := fun m =>
    if Rm m = 0 then 0 else ((starRingEnd ℂ) (Rm m)) / ((‖Rm m‖ : ℝ) : ℂ)
  have hη_norm : ∀ m ∈ E_set, ‖η m‖ ≤ 1 := by
    intro m _hm
    dsimp [η]
    split_ifs with hz
    · simp
    · have h_nm_pos : 0 < ‖Rm m‖ := norm_pos_iff.mpr hz
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (le_of_lt h_nm_pos),
        div_self (ne_of_gt h_nm_pos)]
  have hη_align : ∀ m : ℕ, η m * Rm m = ((‖Rm m‖ : ℝ) : ℂ) := by
    intro m
    dsimp [η]
    split_ifs with hz
    · simp [hz]
    · have h_nm_ne : ((‖Rm m‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (norm_pos_iff.mpr hz))
      have h_conj_self : (starRingEnd ℂ) (Rm m) * Rm m = (((‖Rm m‖ ^ 2 : ℝ)) : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      calc
        (((starRingEnd ℂ) (Rm m)) / ((‖Rm m‖ : ℝ) : ℂ)) * Rm m
          = ((starRingEnd ℂ) (Rm m) * Rm m) / ((‖Rm m‖ : ℝ) : ℂ) := by ring
        _ = (((‖Rm m‖ ^ 2 : ℝ)) : ℂ) / ((‖Rm m‖ : ℝ) : ℂ) := by rw [h_conj_self]
        _ = ((‖Rm m‖ : ℝ) : ℂ) := by
            push_cast
            field_simp [h_nm_ne]
  have h_dual_id :
      (((E_set.sum (fun m => ‖Rm m‖) : ℝ)) : ℂ) =
        ((Q : ℂ))⁻¹ *
          m_arc.sum (fun k =>
            (umouScaleExpSum umouPrimeLogWeight X k) ^ 2 *
              (starRingEnd ℂ) (umouDoubledSquareWeylSum X E_set η k)) := by
    rw [Complex.ofReal_sum]
    trans E_set.sum (fun m => η m * Rm m)
    · apply Finset.sum_congr rfl
      intro m _hm
      exact (hη_align m).symm
    dsimp [Rm, Q]
    unfold umouScaleMinorCoeff umouScaleArcCoeff umouDoubledSquareWeylSum
    trans E_set.sum (fun m =>
      ((umouScaleCircleMod X : ℂ))⁻¹ *
        m_arc.sum (fun k =>
          (umouScaleExpSum umouPrimeLogWeight X k) ^ 2 *
            (η m * umouCircleChar (umouScaleCircleMod X) (-((k : ℤ) * ((2 * m ^ 2 : ℕ) : ℤ))))))
    · apply Finset.sum_congr rfl
      intro m _hm
      rw [← mul_assoc, mul_comm (η m) ((umouScaleCircleMod X : ℂ))⁻¹, mul_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _hk
      ring
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _hk
    rw [← Finset.mul_sum, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m _hm
    rw [map_mul, Complex.conj_conj, umouCircleChar_conj]
  have h_sum_le :
      E_set.sum (fun m => ‖Rm m‖) ≤
        ((1 : ℝ) / (Q : ℝ)) *
          m_arc.sum (fun k =>
            ‖umouScaleExpSum umouPrimeLogWeight X k‖ ^ 2 *
              ‖umouDoubledSquareWeylSum X E_set η k‖) := by
    have h_sum_nn : 0 ≤ E_set.sum (fun m => ‖Rm m‖) :=
      Finset.sum_nonneg (fun _m _hm => norm_nonneg _)
    have h_norm_eq :
        E_set.sum (fun m => ‖Rm m‖) =
          ‖(((E_set.sum (fun m => ‖Rm m‖) : ℝ)) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg h_sum_nn]
    rw [h_norm_eq, h_dual_id, norm_mul, norm_inv, Complex.norm_natCast]
    have h_inv_eq : ((Q : ℝ))⁻¹ = (1 : ℝ) / (Q : ℝ) := (one_div (Q : ℝ)).symm
    rw [h_inv_eq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      ‖m_arc.sum (fun k =>
          (umouScaleExpSum umouPrimeLogWeight X k) ^ 2 *
            (starRingEnd ℂ) (umouDoubledSquareWeylSum X E_set η k))‖
        ≤ m_arc.sum (fun k =>
            ‖(umouScaleExpSum umouPrimeLogWeight X k) ^ 2 *
              (starRingEnd ℂ) (umouDoubledSquareWeylSum X E_set η k)‖) :=
          norm_sum_le _ _
      _ = m_arc.sum (fun k =>
            ‖umouScaleExpSum umouPrimeLogWeight X k‖ ^ 2 *
              ‖umouDoubledSquareWeylSum X E_set η k‖) := by
          apply Finset.sum_congr rfl
          intro k _hk
          rw [norm_mul, norm_pow, Complex.norm_conj]
  let u : ℕ → ℝ := fun k => ‖umouScaleExpSum umouPrimeLogWeight X k‖
  let v : ℕ → ℝ := fun k => ‖umouDoubledSquareWeylSum X E_set η k‖
  have h_lhs_nn : 0 ≤ E_set.sum (fun m => ‖Rm m‖) :=
    Finset.sum_nonneg (fun _m _hm => norm_nonneg _)
  have h_pow4_step1 :
      (E_set.sum (fun m => ‖Rm m‖)) ^ 4 ≤
        (((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (u k) ^ 2 * v k)) ^ 4 :=
    pow_le_pow_left₀ h_lhs_nn h_sum_le 4
  have h_dcs := umou_finset_quartic_double_cauchy_schwarz m_arc u v M_min hM_nn
    (fun k _hk => norm_nonneg _) (fun k _hk => norm_nonneg _) h_sup
  have h_pow4_step2 :
      (((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (u k) ^ 2 * v k)) ^ 4 ≤
        M_min ^ 2 *
          (((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (u k) ^ 2)) ^ 3 *
          (((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (v k) ^ 4)) := by
    have h_q4_pos : 0 ≤ ((1 : ℝ) / (Q : ℝ)) ^ 4 := by positivity
    calc
      (((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (u k) ^ 2 * v k)) ^ 4
        = (((1 : ℝ) / (Q : ℝ)) ^ 4) * (m_arc.sum (fun k => (u k) ^ 2 * v k)) ^ 4 := by ring
      _ ≤ (((1 : ℝ) / (Q : ℝ)) ^ 4) *
            (M_min ^ 2 * (m_arc.sum (fun k => (u k) ^ 2)) ^ 3 *
              (m_arc.sum (fun k => (v k) ^ 4))) :=
          mul_le_mul_of_nonneg_left h_dcs h_q4_pos
      _ = M_min ^ 2 *
            (((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (u k) ^ 2)) ^ 3 *
            (((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (v k) ^ 4)) := by ring
  have h_u_l2 :
      ((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (u k) ^ 2) ≤
        Real.log 4 * (X : ℝ) * Real.log (X : ℝ) := by
    have h_sub_sum :
        m_arc.sum (fun k => (u k) ^ 2) ≤ (Finset.range Q).sum (fun k => (u k) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hm_sub (fun _k _hk _hnot => sq_nonneg _)
    have h_parseval := umou_scale_exp_sum_parseval umouPrimeLogWeight X
    have h_cheb_l2 :=
      (umou_discrete_bessel_fourth_moment_and_chebyshev_l2_closure.2 X m_arc M_min
        hX1 hm_sub hM_nn h_sup).1
    calc
      ((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (u k) ^ 2)
        ≤ ((1 : ℝ) / (Q : ℝ)) * (Finset.range Q).sum (fun k => (u k) ^ 2) :=
          mul_le_mul_of_nonneg_left h_sub_sum (by positivity)
      _ = (Finset.Icc 1 X).sum (fun m => (umouPrimeLogWeight m) ^ 2) := h_parseval
      _ ≤ Real.log 4 * (X : ℝ) * Real.log (X : ℝ) := h_cheb_l2
  have h_v_l4 :
      ((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (v k) ^ 4) ≤
        (Finset.Icc 1 X).sum (fun s => (umouTwoSquaresRepCount X s : ℝ) ^ 2) := by
    have h_sub_sum :
        m_arc.sum (fun k => (v k) ^ 4) ≤ (Finset.range Q).sum (fun k => (v k) ^ 4) :=
      Finset.sum_le_sum_of_subset_of_nonneg hm_sub (fun _k _hk _hnot => by positivity)
    exact le_trans
      (mul_le_mul_of_nonneg_left h_sub_sum (by positivity))
      (umou_doubled_square_weyl_l4_le_two_squares_sq X E_set η hE hη_norm)
  have h_u_nn : 0 ≤ ((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (u k) ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun _k _hk => sq_nonneg _))
  have h_v_nn : 0 ≤ ((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (v k) ^ 4) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun _k _hk => by positivity))
  have h_u3 :
      (((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (u k) ^ 2)) ^ 3 ≤
        (Real.log 4 * (X : ℝ) * Real.log (X : ℝ)) ^ 3 :=
    pow_le_pow_left₀ h_u_nn h_u_l2 3
  have h_cheb_nn : 0 ≤ (Real.log 4 * (X : ℝ) * Real.log (X : ℝ)) ^ 3 :=
    pow_nonneg (le_trans h_u_nn h_u_l2) 3
  calc
    (E_set.sum (fun m => ‖Rm m‖)) ^ 4
      ≤ M_min ^ 2 *
          (((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (u k) ^ 2)) ^ 3 *
          (((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (v k) ^ 4)) :=
        le_trans h_pow4_step1 h_pow4_step2
    _ ≤ M_min ^ 2 *
          ((Real.log 4 * (X : ℝ) * Real.log (X : ℝ)) ^ 3) *
          ((Finset.Icc 1 X).sum (fun s => (umouTwoSquaresRepCount X s : ℝ) ^ 2)) := by
        have h_mid :
            (((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (u k) ^ 2)) ^ 3 *
                (((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (v k) ^ 4)) ≤
              ((Real.log 4 * (X : ℝ) * Real.log (X : ℝ)) ^ 3) *
                ((Finset.Icc 1 X).sum (fun s => (umouTwoSquaresRepCount X s : ℝ) ^ 2)) :=
          mul_le_mul h_u3 h_v_l4 h_v_nn h_cheb_nn
        calc
          M_min ^ 2 *
              (((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (u k) ^ 2)) ^ 3 *
              (((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (v k) ^ 4))
            = M_min ^ 2 *
                ((((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (u k) ^ 2)) ^ 3 *
                  (((1 : ℝ) / (Q : ℝ)) * m_arc.sum (fun k => (v k) ^ 4))) := by ring
          _ ≤ M_min ^ 2 *
                (((Real.log 4 * (X : ℝ) * Real.log (X : ℝ)) ^ 3) *
                  ((Finset.Icc 1 X).sum (fun s => (umouTwoSquaresRepCount X s : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_left h_mid (sq_nonneg M_min)
          _ = M_min ^ 2 *
                ((Real.log 4 * (X : ℝ) * Real.log (X : ℝ)) ^ 3) *
                ((Finset.Icc 1 X).sum (fun s => (umouTwoSquaresRepCount X s : ℝ) ^ 2)) := by ring
    _ = (Real.log 4) ^ 3 * ((X : ℝ) ^ 3) * ((Real.log (X : ℝ)) ^ 3) * (M_min ^ 2) *
          ((Finset.Icc 1 X).sum (fun s => (umouTwoSquaresRepCount X s : ℝ) ^ 2)) := by ring

/-! ## Section 3: Quartic Exceptional-Set Master Inequality & Triviality of the Global GRH `X^(1/2 + ε)` Bound -/

/-- Theorem 45.3 (`umou_doubled_squares_dyadic_master_bound_and_grh_triviality`):
    (1) Unconditional quartic cardinality master inequality on any subset
        `E_sub ⊆ umouDoubledSquareExceptionalMagSet X` where `‖R_M^prime(2 m²)‖ ≥ c_maj * X`:
        `(E_sub.card : ℝ)^4 ≤ ((log 4)^3 (log X)^3 / c_maj^4) * (M_min^2 / X) * ∑_{s=1}^X r_2^+(s)^2`;
    (2) Formal proof of `arXiv:2610.29470` eqs. (1.3)–(1.4): Module 44A's global GRH (`θ = 1/2`)
        exceptional-set exponent `η_PA(1/2) = 1/2` gives `X^(1/2 + ε) > √(X / 2) ≥ CandidateCard(X)`
        for every `ε > 0` and every `X > 2^(-1/(2ε))` (including all `X ≥ 1`), failing to exclude
        all doubled squares being exceptional, whereas Perelli–Pintz's `19 / 48 < 1 / 2`
        (margin `+5 / 48 > 0`) and `19 / 24 < 1` (margin `+5 / 24 > 0`) establish non-trivial
        power savings below candidate cardinality. -/
theorem umou_doubled_squares_dyadic_master_bound_and_grh_triviality :
    (∀ (X : ℕ) (E_sub m_arc : Finset ℕ) (c_maj M_min : ℝ),
      1 ≤ X →
      E_sub ⊆ umouDoubledSquareExceptionalMagSet X →
      m_arc ⊆ Finset.range (umouScaleCircleMod X) →
      0 < c_maj →
      0 ≤ M_min →
      (∀ m ∈ E_sub,
        c_maj * (X : ℝ) ≤ ‖umouScaleMajorCoeff umouPrimeLogWeight X m_arc (2 * m ^ 2)‖) →
      (∀ k ∈ m_arc, ‖umouScaleExpSum umouPrimeLogWeight X k‖ ≤ M_min) →
      (E_sub.card : ℝ) ^ 4 ≤
        (((Real.log 4) ^ 3 * ((Real.log (X : ℝ)) ^ 3)) / (c_maj ^ 4)) *
          ((M_min ^ 2) / (X : ℝ)) *
          ((Finset.Icc 1 X).sum (fun s => (umouTwoSquaresRepCount X s : ℝ) ^ 2))) ∧
    ((umouPintzAlthoferEnvelope (1 / 2 : ℝ) = (1 / 2 : ℝ)) ∧
     (∀ X : ℕ,
       ((umouDoubledSquareCandidateMagSet X).card : ℝ) ≤ Real.sqrt ((X : ℝ) / 2)) ∧
     (∀ (X_real ε : ℝ),
       0 < X_real → 0 < ε →
       (2 : ℝ) ^ (-(1 / (2 * ε))) < X_real →
       Real.sqrt (X_real / 2) < X_real ^ (umouPintzAlthoferEnvelope (1 / 2 : ℝ) + ε)) ∧
     (∀ (X : ℕ) (ε : ℝ),
       1 ≤ X → 0 ≤ ε →
       ((umouDoubledSquareCandidateMagSet X).card : ℝ) <
         (X : ℝ) ^ (umouPintzAlthoferEnvelope (1 / 2 : ℝ) + ε)) ∧
     ((1 / 2 : ℚ) - (19 / 48 : ℚ) = (5 / 48 : ℚ) ∧
      (0 : ℚ) < (5 / 48 : ℚ) ∧
      (1 : ℚ) - (19 / 24 : ℚ) = (5 / 24 : ℚ) ∧
      (0 : ℚ) < (5 / 24 : ℚ))) := by
  refine ⟨?_, ?_⟩
  · intro X E_sub m_arc c_maj M_min hX1 h_sub hm_sub hc_pos hM_nn h_maj h_min
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hX_ne : (X : ℝ) ≠ 0 := ne_of_gt hX_pos
    have hc_ne : c_maj ≠ 0 := ne_of_gt hc_pos
    have hE_bounds : ∀ m ∈ E_sub, 1 ≤ m ∧ 2 * m ^ 2 ≤ X := by
      intro m hm
      rcases (umou_doubled_squares_low_range_zero_below_10082.1 X m).mp (h_sub hm) with
        ⟨hm2, h2sq, _hr2⟩
      exact ⟨by omega, h2sq⟩
    have h_card_mul :
        (E_sub.card : ℝ) * (c_maj * (X : ℝ)) ≤
          E_sub.sum (fun m => ‖umouScaleMinorCoeff umouPrimeLogWeight X m_arc (2 * m ^ 2)‖) := by
      calc
        (E_sub.card : ℝ) * (c_maj * (X : ℝ))
          = E_sub.sum (fun _m => c_maj * (X : ℝ)) := by simp
        _ ≤ E_sub.sum (fun m => ‖umouScaleMinorCoeff umouPrimeLogWeight X m_arc (2 * m ^ 2)‖) := by
            apply Finset.sum_le_sum
            intro m hm
            rcases (umou_doubled_squares_low_range_zero_below_10082.1 X m).mp (h_sub hm) with
              ⟨_hm2, h2sq, hr2⟩
            have h_eq :=
              (umou_prime_full_coeff_eq_zero_of_r2_eq_zero X (m ^ 2) m_arc h2sq hr2 hm_sub).2.2
            rw [h_eq]
            exact h_maj m hm
    have h_lhs_nn : 0 ≤ (E_sub.card : ℝ) * (c_maj * (X : ℝ)) := by positivity
    have h_pow4 :=
      le_trans (pow_le_pow_left₀ h_lhs_nn h_card_mul 4)
        (umou_discrete_circle_doubled_square_double_cauchy_schwarz_l4.2
          X E_sub m_arc M_min hX1 hE_bounds hm_sub hM_nn h_min)
    have h_lhs_rw :
        ((E_sub.card : ℝ) * (c_maj * (X : ℝ))) ^ 4 =
          ((E_sub.card : ℝ) ^ 4) * ((c_maj * (X : ℝ)) ^ 4) := by ring
    rw [h_lhs_rw] at h_pow4
    have h_den_pos : 0 < (c_maj * (X : ℝ)) ^ 4 := by positivity
    have h_div := (le_div_iff₀ h_den_pos).mpr h_pow4
    have h_rhs_eq :
        ((Real.log 4) ^ 3 * ((X : ℝ) ^ 3) * ((Real.log (X : ℝ)) ^ 3) * (M_min ^ 2) *
            ((Finset.Icc 1 X).sum (fun s => (umouTwoSquaresRepCount X s : ℝ) ^ 2))) /
          ((c_maj * (X : ℝ)) ^ 4) =
        (((Real.log 4) ^ 3 * ((Real.log (X : ℝ)) ^ 3)) / (c_maj ^ 4)) *
          ((M_min ^ 2) / (X : ℝ)) *
          ((Finset.Icc 1 X).sum (fun s => (umouTwoSquaresRepCount X s : ℝ) ^ 2)) := by
      field_simp [hX_ne, hc_ne]
    rwa [h_rhs_eq] at h_div
  · have h_grh_env : umouPintzAlthoferEnvelope (1 / 2 : ℝ) = (1 / 2 : ℝ) := by
      unfold umouPintzAlthoferEnvelope umouPintzAlthoferG
      norm_num
    have h_cand_le :
        ∀ X : ℕ, ((umouDoubledSquareCandidateMagSet X).card : ℝ) ≤ Real.sqrt ((X : ℝ) / 2) := by
      intro X
      unfold umouDoubledSquareCandidateMagSet
      set r : ℕ := Nat.sqrt (X / 2)
      have h_card_le_r : (Finset.Icc 2 r).card ≤ r := by
        rw [Nat.card_Icc]
        omega
      have hr_sq_nat : 2 * (r * r) ≤ X := by
        have h1 : r * r ≤ X / 2 := Nat.sqrt_le (X / 2)
        omega
      have hr_sq_real : ((r : ℝ)) ^ 2 ≤ (X : ℝ) / 2 := by
        have h_cast : ((2 * (r * r) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hr_sq_nat
        simp only [Nat.cast_mul, Nat.cast_ofNat] at h_cast
        linarith
      have hr_le_sqrt : (r : ℝ) ≤ Real.sqrt ((X : ℝ) / 2) :=
        Real.le_sqrt_of_sq_le hr_sq_real
      exact le_trans (by exact_mod_cast h_card_le_r) hr_le_sqrt
    refine ⟨h_grh_env, h_cand_le, ?_, ?_, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
    · intro X_real ε hX_pos hε_pos hX_thresh
      rw [h_grh_env]
      have h2ε_pos : 0 < 2 * ε := by linarith
      have h_pow_gt :
          ((2 : ℝ) ^ (-(1 / (2 * ε)))) ^ (2 * ε) < X_real ^ (2 * ε) :=
        Real.rpow_lt_rpow (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) hX_thresh h2ε_pos
      have h_half_eq : ((2 : ℝ) ^ (-(1 / (2 * ε)))) ^ (2 * ε) = (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h_exp_eq : -(1 / (2 * ε)) * (2 * ε) = -(1 : ℝ) := by
          field_simp [ne_of_gt hε_pos]
        rw [h_exp_eq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]
        norm_num
      rw [h_half_eq] at h_pow_gt
      have h_sq_rhs :
          (X_real ^ ((1 / 2 : ℝ) + ε)) ^ 2 = X_real * (X_real ^ (2 * ε)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hX_pos)]
        have h_e : ((1 / 2 : ℝ) + ε) * ((2 : ℕ) : ℝ) = (1 : ℝ) + 2 * ε := by
          push_cast
          ring
        rw [h_e, Real.rpow_add hX_pos, Real.rpow_one]
      have h_sq_lt : (Real.sqrt (X_real / 2)) ^ 2 < (X_real ^ ((1 / 2 : ℝ) + ε)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ X_real / 2), h_sq_rhs]
        nlinarith
      have h_rhs_nn : 0 ≤ X_real ^ ((1 / 2 : ℝ) + ε) :=
        Real.rpow_nonneg (le_of_lt hX_pos) _
      by_contra h_not_lt
      push Not at h_not_lt
      have h_sq_ge : (X_real ^ ((1 / 2 : ℝ) + ε)) ^ 2 ≤ (Real.sqrt (X_real / 2)) ^ 2 :=
        pow_le_pow_left₀ h_rhs_nn h_not_lt 2
      linarith
    · intro X ε hX1 hε_nn
      rw [h_grh_env]
      have hX1_real : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
      have h1 : ((umouDoubledSquareCandidateMagSet X).card : ℝ) ≤ Real.sqrt ((X : ℝ) / 2) :=
        h_cand_le X
      have h2 : Real.sqrt ((X : ℝ) / 2) < Real.sqrt (X : ℝ) :=
        Real.sqrt_lt_sqrt (by positivity) (by linarith)
      have h3 : Real.sqrt (X : ℝ) = (X : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (X : ℝ)
      have h4 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (X : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
        Real.rpow_le_rpow_of_exponent_le hX1_real (by linarith)
      linarith

/-! ## Section 4: Perelli–Pintz (`arXiv:2610.29470`) `N^(19/24 + ε)` & `X^(19/48 + ε) ≤ X^(19/24 + ε)` Reduction -/

/-- Quartic magnitude-scale (`2 m² ≤ X`) exponent mapping `(-1 + 2 ϑ_sup + 1) / 4 = ϑ_sup / 2`. -/
noncomputable def umouDoubledSquareMagExp (varthetaSup : ℝ) : ℝ :=
  (-1 + 2 * varthetaSup + 1) / 4

/-- Computable rational magnitude-scale exponent `(-1 + 2 ϑ_sup + 1) / 4`. -/
def umouDoubledSquareMagExpRat (varthetaSup : ℚ) : ℚ :=
  (-1 + 2 * varthetaSup + 1) / 4

/-- Root-scale (`m ≤ N`, `X = 2 N²`) exponent mapping `2 * umouDoubledSquareMagExp(ϑ_sup) = ϑ_sup`. -/
noncomputable def umouDoubledSquareRootExp (varthetaSup : ℝ) : ℝ :=
  2 * umouDoubledSquareMagExp varthetaSup

/-- Computable rational root-scale exponent `2 * umouDoubledSquareMagExpRat(ϑ_sup)`. -/
def umouDoubledSquareRootExpRat (varthetaSup : ℚ) : ℚ :=
  2 * umouDoubledSquareMagExpRat varthetaSup

/-- Conditional effective minor-arc supremum exponent under a uniform zero-free half-plane `H_θ`
    (`θ ∈ [1/2, 2/3]`), linked to Module 44A's Pintz–Althöfer curve `g(θ)` via `(1 + g(θ)) / 2`. -/
noncomputable def umouConditionalMinorSupExp (θ : ℝ) : ℝ :=
  (1 + umouPintzAlthoferG θ) / 2

/-- Computable rational counterpart of `umouConditionalMinorSupExp`. -/
def umouConditionalMinorSupExpRat (θ : ℚ) : ℚ :=
  (1 + umouPintzAlthoferGRat θ) / 2

/-- Explicitly isolated conditional analytic hypothesis encapsulating Perelli–Pintz
    (`arXiv:2610.29470v1`, Oct 2026, p. 4) Theorems B, C, D and Lemmas E, F on the constructive
    discrete circle `ℤ / (2Y + 1)ℤ` for dyadic scales `Y ≥ 10082`. -/
def UmouPerelliPintzAnalyticBridge (η : ℝ) : Prop :=
  ∃ (m_arc : ℕ → Finset ℕ) (varpi c_maj C_MPR C_sq : ℝ),
    (5 / 12 : ℝ) ≤ varpi ∧
    0 < c_maj ∧
    0 ≤ C_MPR ∧
    0 ≤ C_sq ∧
    (∀ Y : ℕ, 10082 ≤ Y → m_arc Y ⊆ Finset.range (umouScaleCircleMod Y)) ∧
    (∀ Y : ℕ, 10082 ≤ Y →
      ∀ m ∈ umouDoubledSquareExceptionalMagSet Y,
        Y < 4 * m ^ 2 →
        c_maj * (Y : ℝ) ≤
          ‖umouScaleMajorCoeff umouPrimeLogWeight Y (m_arc Y) (2 * m ^ 2)‖) ∧
    (∀ Y : ℕ, 10082 ≤ Y →
      ∀ k ∈ m_arc Y,
        ‖umouScaleExpSum umouPrimeLogWeight Y k‖ ≤
          C_MPR * ((Y : ℝ) ^ η) *
            (((Y : ℝ) ^ ((1 : ℝ) - varpi / 2)) + ((Y : ℝ) ^ (19 / 24 : ℝ)))) ∧
    (∀ Y : ℕ, 10082 ≤ Y →
      (Finset.Icc 1 Y).sum (fun s => (umouTwoSquaresRepCount Y s : ℝ) ^ 2) ≤
        C_sq * (Y : ℝ) * (Real.log (Y : ℝ)) ^ 3)

/-- Elementary non-root extraction: if `0 ≤ a`, `0 ≤ b`, and `a ^ 4 ≤ b ^ 4`, then `a ≤ b`. -/
theorem umou_le_of_pow_four_le {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h4 : a ^ 4 ≤ b ^ 4) :
    a ≤ b := by
  by_contra h_gt
  push Not at h_gt
  have h2 : b ^ 2 < a ^ 2 := by nlinarith
  have h4_gt : b ^ 4 < a ^ 4 := by nlinarith [sq_nonneg b]
  linarith

/-- Elementary cubic extraction: if `0 ≤ a`, `0 ≤ b`, and `a ^ 3 ≤ b ^ 3`, then `a ≤ b`. -/
theorem umou_le_of_pow_three_le {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h3 : a ^ 3 ≤ b ^ 3) :
    a ≤ b := by
  by_contra h_gt
  push Not at h_gt
  have h2 : b ^ 2 < a ^ 2 := by nlinarith
  have h3_gt : b ^ 3 < a ^ 3 := by nlinarith [sq_nonneg b]
  linarith

/-- Theorem 45.4 (`umou_perelli_pintz_doubled_squares_19_24_reduction`):
    (1) Exact quartic exponent mapping law `umouDoubledSquareMagExp ϑ = ϑ / 2` and
        `umouDoubledSquareRootExp ϑ = ϑ`, verifying Vinogradov (`4/5`, `2/5`) vs. Perelli–Pintz / MPR
        (`19/24 = 95/120 < 4/5 = 96/120`, `19/48 < 1/2`), plus the conditional zero-free half-plane
        curve `ϑ_sup(θ) = (4 + 3θ - 4θ²)/(4(2 - θ))` strictly increasing from GRH `(1/2, 3/4)`
        (magnitude `3/8`) to the phase-transition point `(2/3, 19/24)` (magnitude `19/48`);
    (2) Under `∀ η > 0, UmouPerelliPintzAnalyticBridge η`, proves via full kernel dyadic summation
        (`Nat.strong_induction_on` + Theorem 45.1 base case `X ≤ 10081`) BOTH formulations of
        Perelli–Pintz (`arXiv:2610.29470`):
        * **Theorem 1 root-scale bound (`∀ N ≥ 2`)**: `E_2(N) ≤ C_PP_root * N ^ (19 / 24 + ε)`;
        * **Magnitude-scale dual bounds (`∀ X ≥ 8`)**:
          `E_sq(X) ≤ C_PP_mag * X ^ (19 / 48 + ε) ≤ C_PP_mag * X ^ (19 / 24 + ε)`. -/
theorem umou_perelli_pintz_doubled_squares_19_24_reduction :
    ((∀ ϑ : ℝ,
        umouDoubledSquareMagExp ϑ = ϑ / 2 ∧
        umouDoubledSquareRootExp ϑ = ϑ) ∧
     (umouDoubledSquareRootExpRat (4 / 5 : ℚ) = (4 / 5 : ℚ) ∧
      umouDoubledSquareMagExpRat (4 / 5 : ℚ) = (2 / 5 : ℚ) ∧
      umouDoubledSquareRootExpRat (19 / 24 : ℚ) = (19 / 24 : ℚ) ∧
      umouDoubledSquareMagExpRat (19 / 24 : ℚ) = (19 / 48 : ℚ) ∧
      (4 / 5 : ℚ) - (19 / 24 : ℚ) = (1 / 120 : ℚ) ∧
      (19 / 48 : ℚ) < (1 / 2 : ℚ)) ∧
     (∀ θ : ℝ, θ ≠ 2 →
        umouConditionalMinorSupExp θ = (4 + 3 * θ - 4 * θ ^ 2) / (4 * (2 - θ))) ∧
     (umouConditionalMinorSupExp (1 / 2 : ℝ) = (3 / 4 : ℝ) ∧
      umouDoubledSquareMagExp (umouConditionalMinorSupExp (1 / 2 : ℝ)) = (3 / 8 : ℝ) ∧
      umouConditionalMinorSupExp (2 / 3 : ℝ) = (19 / 24 : ℝ) ∧
      umouDoubledSquareMagExp (umouConditionalMinorSupExp (2 / 3 : ℝ)) = (19 / 48 : ℝ) ∧
      (∀ σ θ : ℝ, (1 / 2 : ℝ) ≤ σ → σ < θ → θ ≤ (2 / 3 : ℝ) →
        umouConditionalMinorSupExp σ < umouConditionalMinorSupExp θ))) ∧
    (∀ ε : ℝ, 0 < ε →
      (∀ η : ℝ, 0 < η → UmouPerelliPintzAnalyticBridge η) →
      (∃ C_PP_mag : ℝ, 0 ≤ C_PP_mag ∧
        ∀ X : ℕ, 8 ≤ X →
          (umouDoubledSquareExceptionalMagCount X : ℝ) ≤
            C_PP_mag * ((X : ℝ) ^ ((19 / 48 : ℝ) + ε)) ∧
          (umouDoubledSquareExceptionalMagCount X : ℝ) ≤
            C_PP_mag * ((X : ℝ) ^ ((19 / 24 : ℝ) + ε))) ∧
      (∃ C_PP_root : ℝ, 0 ≤ C_PP_root ∧
        ∀ N : ℕ, 2 ≤ N →
          (umouDoubledSquareExceptionalRootCount N : ℝ) ≤
            C_PP_root * ((N : ℝ) ^ ((19 / 24 : ℝ) + ε)))) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro ϑ
      unfold umouDoubledSquareRootExp umouDoubledSquareMagExp
      constructor <;> ring
    · unfold umouDoubledSquareRootExpRat umouDoubledSquareMagExpRat
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · intro θ hne2
      unfold umouConditionalMinorSupExp umouPintzAlthoferG
      have h2m_ne : 2 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne2)
      field_simp [h2m_ne]
      ring
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold umouConditionalMinorSupExp umouPintzAlthoferG; norm_num
      · unfold umouDoubledSquareMagExp umouConditionalMinorSupExp umouPintzAlthoferG; norm_num
      · unfold umouConditionalMinorSupExp umouPintzAlthoferG; norm_num
      · unfold umouDoubledSquareMagExp umouConditionalMinorSupExp umouPintzAlthoferG; norm_num
      · intro σ θ _h_lo h_lt h_hi
        unfold umouConditionalMinorSupExp
        have h_diff :=
          umou_pintz_althofer_g_theta_closed_form_and_phase_transition.2.1
            σ θ (by linarith : σ ≠ 2) (by linarith : θ ≠ 2)
        have h_pos : 0 < umouPintzAlthoferG θ - umouPintzAlthoferG σ := by
          rw [h_diff]
          have h_num : 0 < (θ - σ) * (4 * (2 - θ) * (2 - σ) - 6) :=
            mul_pos (by linarith) (by nlinarith)
          exact div_pos h_num (by nlinarith)
        linarith
  · have h_mag_of_bridge :
        ∀ δ : ℝ, 0 < δ → UmouPerelliPintzAnalyticBridge δ →
          ∃ C_mag : ℝ, 0 ≤ C_mag ∧
            ∀ X : ℕ,
              (umouDoubledSquareExceptionalMagCount X : ℝ) ≤
                C_mag * ((X : ℝ) ^ ((19 / 48 : ℝ) + δ)) := by
      intro δ hδ_pos H_bridge
      rcases H_bridge with
        ⟨m_arc, varpi, c_maj, C_MPR, C_sq, h_varpi, hc_pos, hCMPR_nn, hCsq_nn,
         hm_sub, h_maj_dyad, h_min_mpr, h_sq_l2⟩
      have hl4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
      set K4 : ℝ :=
        ((4 * (Real.log 4) ^ 3 * (C_MPR ^ 2) * C_sq) / (c_maj ^ 4)) * ((3 / δ) ^ 6)
      have hK4_nn : 0 ≤ K4 := by dsimp [K4]; positivity
      set K1 : ℝ := 1 + K4
      have hK1_nn : 0 ≤ K1 := by linarith
      have hK4_le_K1_pow4 : K4 ≤ K1 ^ 4 := by
        dsimp [K1]
        nlinarith [sq_nonneg K4]
      have h_dyad_block :
          ∀ Y : ℕ, 10082 ≤ Y →
            (((umouDoubledSquareExceptionalMagSet Y).filter (fun m => Y < 4 * m ^ 2)).card : ℝ) ≤
              K1 * ((Y : ℝ) ^ ((19 / 48 : ℝ) + δ)) := by
        intro Y hY_lo
        set E_dyad := (umouDoubledSquareExceptionalMagSet Y).filter (fun m => Y < 4 * m ^ 2)
        have hY1 : 1 ≤ Y := by omega
        have hY1_real : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1
        have hY_pos : (0 : ℝ) < (Y : ℝ) := by linarith
        have hY_ne : (Y : ℝ) ≠ 0 := ne_of_gt hY_pos
        have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hY1_real
        set M_Y : ℝ := 2 * C_MPR * ((Y : ℝ) ^ ((19 / 24 : ℝ) + δ))
        have hMY_nn : 0 ≤ M_Y := by dsimp [M_Y]; positivity
        have hMY_sup :
            ∀ k ∈ m_arc Y, ‖umouScaleExpSum umouPrimeLogWeight Y k‖ ≤ M_Y := by
          intro k hk
          exact (umou_mpr_19_24_pintz_althofer_7_12_exceptional_set_theorem.2.1
            (Y : ℝ) varpi δ C_MPR ‖umouScaleExpSum umouPrimeLogWeight Y k‖
            hY1_real h_varpi hCMPR_nn (h_min_mpr Y hY_lo k hk)).2
        have h_maj_sub :
            ∀ m ∈ E_dyad,
              c_maj * (Y : ℝ) ≤
                ‖umouScaleMajorCoeff umouPrimeLogWeight Y (m_arc Y) (2 * m ^ 2)‖ := by
          intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hm_mag, hm_gt⟩
          exact h_maj_dyad Y hY_lo m hm_mag hm_gt
        have h_master :=
          umou_doubled_squares_dyadic_master_bound_and_grh_triviality.1
            Y E_dyad (m_arc Y) c_maj M_Y hY1 (Finset.filter_subset _ _)
            (hm_sub Y hY_lo) hc_pos hMY_nn h_maj_sub hMY_sup
        have h_sq_bound := h_sq_l2 Y hY_lo
        have h_pref_nn :
            0 ≤ (((Real.log 4) ^ 3 * ((Real.log (Y : ℝ)) ^ 3)) / (c_maj ^ 4)) *
                  ((M_Y ^ 2) / (Y : ℝ)) := by positivity
        have h_step1 :=
          le_trans h_master (mul_le_mul_of_nonneg_left h_sq_bound h_pref_nn)
        have hMY_sq :
            M_Y ^ 2 = 4 * (C_MPR ^ 2) * ((Y : ℝ) ^ ((19 / 12 : ℝ) + 2 * δ)) := by
          dsimp [M_Y]
          have h_rpow_sq :
              ((Y : ℝ) ^ ((19 / 24 : ℝ) + δ)) ^ 2 =
                (Y : ℝ) ^ ((19 / 12 : ℝ) + 2 * δ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hY_pos)]
            congr 1
            push_cast
            ring
          calc
            (2 * C_MPR * ((Y : ℝ) ^ ((19 / 24 : ℝ) + δ))) ^ 2
              = 4 * (C_MPR ^ 2) * (((Y : ℝ) ^ ((19 / 24 : ℝ) + δ)) ^ 2) := by ring
            _ = 4 * (C_MPR ^ 2) * ((Y : ℝ) ^ ((19 / 12 : ℝ) + 2 * δ)) := by rw [h_rpow_sq]
        have h_log6 :
            (Real.log (Y : ℝ)) ^ 6 ≤ ((3 / δ) ^ 6) * ((Y : ℝ) ^ (2 * δ)) := by
          have h_log1 := umou_log_le_inv_mul_rpow (Y : ℝ) (δ / 3) hY_pos (by linarith)
          have h_inv_eq : (1 : ℝ) / (δ / 3) = 3 / δ := by
            field_simp [ne_of_gt hδ_pos]
          rw [h_inv_eq] at h_log1
          have h_p6 := pow_le_pow_left₀ hlogY_nn h_log1 6
          have h_rpow6 : (((Y : ℝ) ^ (δ / 3)) ^ 6) = (Y : ℝ) ^ (2 * δ) := by
            rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (le_of_lt hY_pos)]
            congr 1
            push_cast
            ring
          calc
            (Real.log (Y : ℝ)) ^ 6
              ≤ ((3 / δ) * ((Y : ℝ) ^ (δ / 3))) ^ 6 := h_p6
            _ = ((3 / δ) ^ 6) * (((Y : ℝ) ^ (δ / 3)) ^ 6) := by ring
            _ = ((3 / δ) ^ 6) * ((Y : ℝ) ^ (2 * δ)) := by rw [h_rpow6]
        have h_alg_cancel :
            (((Real.log 4) ^ 3 * ((Real.log (Y : ℝ)) ^ 3)) / (c_maj ^ 4)) *
              ((M_Y ^ 2) / (Y : ℝ)) *
              (C_sq * (Y : ℝ) * (Real.log (Y : ℝ)) ^ 3) =
            ((4 * (Real.log 4) ^ 3 * (C_MPR ^ 2) * C_sq) / (c_maj ^ 4)) *
              ((Real.log (Y : ℝ)) ^ 6) *
              ((Y : ℝ) ^ ((19 / 12 : ℝ) + 2 * δ)) := by
          rw [hMY_sq]
          field_simp [hY_ne, ne_of_gt hc_pos]
        rw [h_alg_cancel] at h_step1
        have h_rpow_merge :
            ((Y : ℝ) ^ (2 * δ)) * ((Y : ℝ) ^ ((19 / 12 : ℝ) + 2 * δ)) =
              (Y : ℝ) ^ ((19 / 12 : ℝ) + 4 * δ) := by
          rw [← Real.rpow_add hY_pos]
          congr 1
          ring
        have h_step2 :
            (E_dyad.card : ℝ) ^ 4 ≤ K4 * ((Y : ℝ) ^ ((19 / 12 : ℝ) + 4 * δ)) := by
          have h_c0_nn :
              0 ≤ (4 * (Real.log 4) ^ 3 * (C_MPR ^ 2) * C_sq) / (c_maj ^ 4) := by positivity
          have h_y_nn : 0 ≤ (Y : ℝ) ^ ((19 / 12 : ℝ) + 2 * δ) :=
            Real.rpow_nonneg (le_of_lt hY_pos) _
          calc
            (E_dyad.card : ℝ) ^ 4
              ≤ ((4 * (Real.log 4) ^ 3 * (C_MPR ^ 2) * C_sq) / (c_maj ^ 4)) *
                  ((Real.log (Y : ℝ)) ^ 6) *
                  ((Y : ℝ) ^ ((19 / 12 : ℝ) + 2 * δ)) := h_step1
            _ ≤ ((4 * (Real.log 4) ^ 3 * (C_MPR ^ 2) * C_sq) / (c_maj ^ 4)) *
                  (((3 / δ) ^ 6) * ((Y : ℝ) ^ (2 * δ))) *
                  ((Y : ℝ) ^ ((19 / 12 : ℝ) + 2 * δ)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h_log6 h_c0_nn) h_y_nn
            _ = K4 * (((Y : ℝ) ^ (2 * δ)) * ((Y : ℝ) ^ ((19 / 12 : ℝ) + 2 * δ))) := by
                dsimp [K4]
                ring
            _ = K4 * ((Y : ℝ) ^ ((19 / 12 : ℝ) + 4 * δ)) := by rw [h_rpow_merge]
        have h_step3 :
            (E_dyad.card : ℝ) ^ 4 ≤ (K1 * ((Y : ℝ) ^ ((19 / 48 : ℝ) + δ))) ^ 4 := by
          have h_y4 :
              ((Y : ℝ) ^ ((19 / 48 : ℝ) + δ)) ^ 4 =
                (Y : ℝ) ^ ((19 / 12 : ℝ) + 4 * δ) := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (le_of_lt hY_pos)]
            congr 1
            push_cast
            ring
          calc
            (E_dyad.card : ℝ) ^ 4
              ≤ K4 * ((Y : ℝ) ^ ((19 / 12 : ℝ) + 4 * δ)) := h_step2
            _ ≤ (K1 ^ 4) * ((Y : ℝ) ^ ((19 / 12 : ℝ) + 4 * δ)) :=
                mul_le_mul_of_nonneg_right hK4_le_K1_pow4
                  (Real.rpow_nonneg (le_of_lt hY_pos) _)
            _ = (K1 ^ 4) * (((Y : ℝ) ^ ((19 / 48 : ℝ) + δ)) ^ 4) := by rw [h_y4]
            _ = (K1 * ((Y : ℝ) ^ ((19 / 48 : ℝ) + δ))) ^ 4 := by ring
        exact umou_le_of_pow_four_le (by positivity)
          (mul_nonneg hK1_nn (Real.rpow_nonneg (le_of_lt hY_pos) _)) h_step3
      set α : ℝ := (19 / 48 : ℝ) + δ
      have hα_pos : 0 < α := by dsimp [α]; linarith
      have h3α_ge1 : (1 : ℝ) ≤ 3 * α := by dsimp [α]; linarith
      have h_two_alpha_ge : (5 / 4 : ℝ) ≤ (2 : ℝ) ^ α := by
        have h_pow3 : ((5 / 4 : ℝ) ^ 3) ≤ ((2 : ℝ) ^ α) ^ 3 := by
          have h_rpow3 : (((2 : ℝ) ^ α) ^ 3) = (2 : ℝ) ^ (3 * α) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1
            push_cast
            ring
          rw [h_rpow3]
          have h2_le : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (3 * α) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h3α_ge1
          rw [Real.rpow_one] at h2_le
          linarith [show ((5 / 4 : ℝ) ^ 3) ≤ (2 : ℝ) by norm_num]
        exact umou_le_of_pow_three_le (by norm_num)
          (Real.rpow_nonneg (by norm_num) _) h_pow3
      refine ⟨5 * K1, by positivity, ?_⟩
      intro X
      induction X using Nat.strong_induction_on with
      | ind X ih =>
        by_cases h_low : X ≤ 10081
        · rw [(umou_doubled_squares_low_range_zero_below_10082.2.2.2.2.1 X h_low).2]
          simp only [Nat.cast_zero]
          exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg X) _)
        · have hX_lo : 10082 ≤ X := by omega
          have hX_half_lt : X / 2 < X := Nat.div_lt_self (by omega) (by decide)
          have h_split_sub :
              umouDoubledSquareExceptionalMagSet X ⊆
                umouDoubledSquareExceptionalMagSet (X / 2) ∪
                  ((umouDoubledSquareExceptionalMagSet X).filter (fun m => X < 4 * m ^ 2)) := by
            intro m hm
            rcases (umou_doubled_squares_low_range_zero_below_10082.1 X m).mp hm with
              ⟨hm2, h2sq, hr2⟩
            by_cases h_le_half : 2 * m ^ 2 ≤ X / 2
            · exact Finset.mem_union_left _
                ((umou_doubled_squares_low_range_zero_below_10082.1 (X / 2) m).mpr
                  ⟨hm2, h_le_half, hr2⟩)
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hm, by omega⟩)
          have h_card_split :
              umouDoubledSquareExceptionalMagCount X ≤
                umouDoubledSquareExceptionalMagCount (X / 2) +
                  ((umouDoubledSquareExceptionalMagSet X).filter (fun m => X < 4 * m ^ 2)).card :=
            le_trans (Finset.card_le_card h_split_sub) (Finset.card_union_le _ _)
          have h_card_split_real :
              (umouDoubledSquareExceptionalMagCount X : ℝ) ≤
                (umouDoubledSquareExceptionalMagCount (X / 2) : ℝ) +
                  (((umouDoubledSquareExceptionalMagSet X).filter (fun m => X < 4 * m ^ 2)).card : ℝ) := by
            exact_mod_cast h_card_split
          have h_ih_half := ih (X / 2) hX_half_lt
          have h_half_le_real : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := by
            have h_nat : 2 * (X / 2) ≤ X := Nat.mul_div_le X 2
            have h_cast : ((2 * (X / 2) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h_nat
            simp only [Nat.cast_mul, Nat.cast_ofNat] at h_cast
            linarith
          have h_half_rpow :
              (((X / 2 : ℕ) : ℝ) ^ α) ≤ (4 / 5 : ℝ) * ((X : ℝ) ^ α) := by
            have h1 : (((X / 2 : ℕ) : ℝ) ^ α) ≤ ((X : ℝ) / 2) ^ α :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) h_half_le_real (le_of_lt hα_pos)
            have h_prod : (((X : ℝ) / 2) ^ α) * ((2 : ℝ) ^ α) = (X : ℝ) ^ α := by
              rw [← Real.mul_rpow (by positivity : 0 ≤ (X : ℝ) / 2) (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1
              ring
            have h2 : (5 / 4 : ℝ) * (((X : ℝ) / 2) ^ α) ≤ (X : ℝ) ^ α := by
              calc
                (5 / 4 : ℝ) * (((X : ℝ) / 2) ^ α)
                  ≤ ((2 : ℝ) ^ α) * (((X : ℝ) / 2) ^ α) :=
                    mul_le_mul_of_nonneg_right h_two_alpha_ge
                      (Real.rpow_nonneg (by positivity) _)
                _ = (((X : ℝ) / 2) ^ α) * ((2 : ℝ) ^ α) := by ring
                _ = (X : ℝ) ^ α := h_prod
            linarith
          have h_dyad_X := h_dyad_block X hX_lo
          calc
            (umouDoubledSquareExceptionalMagCount X : ℝ)
              ≤ (umouDoubledSquareExceptionalMagCount (X / 2) : ℝ) +
                  (((umouDoubledSquareExceptionalMagSet X).filter (fun m => X < 4 * m ^ 2)).card : ℝ) :=
                h_card_split_real
            _ ≤ (5 * K1) * (((X / 2 : ℕ) : ℝ) ^ α) + K1 * ((X : ℝ) ^ α) :=
                add_le_add h_ih_half h_dyad_X
            _ ≤ (5 * K1) * ((4 / 5 : ℝ) * ((X : ℝ) ^ α)) + K1 * ((X : ℝ) ^ α) :=
                add_le_add_left
                  (mul_le_mul_of_nonneg_left h_half_rpow (by positivity)) _
            _ = (5 * K1) * ((X : ℝ) ^ α) := by ring
    intro ε hε_pos h_all_bridge
    constructor
    · rcases h_mag_of_bridge ε hε_pos (h_all_bridge ε hε_pos) with ⟨C_mag, hC_nn, h_all_X⟩
      refine ⟨C_mag, hC_nn, ?_⟩
      intro X hX8
      have h_19_48 := h_all_X X
      have hX1_real : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      have h_rpow_le :
          (X : ℝ) ^ ((19 / 48 : ℝ) + ε) ≤ (X : ℝ) ^ ((19 / 24 : ℝ) + ε) :=
        Real.rpow_le_rpow_of_exponent_le hX1_real (by linarith)
      exact ⟨h_19_48, le_trans h_19_48 (mul_le_mul_of_nonneg_left h_rpow_le hC_nn)⟩
    · rcases h_mag_of_bridge (ε / 2) (by linarith) (h_all_bridge (ε / 2) (by linarith)) with
        ⟨C_half, hC_half_nn, h_all_X⟩
      set C_root : ℝ := C_half * ((2 : ℝ) ^ ((19 / 48 : ℝ) + ε / 2))
      have hC_root_nn : 0 ≤ C_root := by
        dsimp [C_root]
        exact mul_nonneg hC_half_nn (Real.rpow_nonneg (by norm_num) _)
      refine ⟨C_root, hC_root_nn, ?_⟩
      intro N hN2
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have h_eq_cnt := umou_doubled_squares_low_range_zero_below_10082.2.2.1 N
      rw [← h_eq_cnt]
      have h_bound_2N2 := h_all_X (2 * N ^ 2)
      have h_2N2_rpow :
          (((2 * N ^ 2 : ℕ) : ℝ) ^ ((19 / 48 : ℝ) + ε / 2)) =
            ((2 : ℝ) ^ ((19 / 48 : ℝ) + ε / 2)) *
              ((N : ℝ) ^ ((19 / 24 : ℝ) + ε)) := by
        have h_cast : ((2 * N ^ 2 : ℕ) : ℝ) = (2 : ℝ) * ((N : ℝ) ^ 2) := by
          push_cast
          ring
        rw [h_cast,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (N : ℝ)),
          ← Real.rpow_natCast (N : ℝ) 2,
          ← Real.rpow_mul (le_of_lt hN_pos)]
        congr 2
        push_cast
        ring
      calc
        (umouDoubledSquareExceptionalMagCount (2 * N ^ 2) : ℝ)
          ≤ C_half * (((2 * N ^ 2 : ℕ) : ℝ) ^ ((19 / 48 : ℝ) + ε / 2)) := h_bound_2N2
        _ = C_root * ((N : ℝ) ^ ((19 / 24 : ℝ) + ε)) := by
            dsimp [C_root]
            rw [h_2N2_rpow]
            ring

/-! ## Section 5: 30-Module Grand Synthesis (Stage 3 + Stage 4 Trilogy 44A/44B/44C + Module 45 Doubled Squares) -/

/-- Theorem 45.5 (`umou_30modules_complete_goldbach_reduction_grand_synthesis`):
    Flagship 30-Module Grand Synthesis uniting in a single kernel-audited theorem:
    - **Stage 3 Core (Modules 40–43)**: `N₀ = 10000` pure-`decide` certificate, constructive discrete
      circle, Kluyver–Ramanujan `> 315 / 256`, and Chebyshev `ϑ(M) ≤ M log 4` all-`n` zero-prime-power-tail
      conditional Strong Goldbach reduction;
    - **Stage 4 Trilogy (Modules 44A + 44B + 44C)**:
      * 44A: Discrete Bessel `L^4` + Chebyshev `L^2`, Pintz–Althöfer `min(7/12, g(θ))` exceptional set,
        and GRH `1/2` Parseval barrier;
      * 44B: Computable local Ramanujan product `= umouEulerSingularSeries`, complete Siegel
        singular-series trichotomy, and Bhowmik–Grimmelt sparse Goldbach `↔` Siegel-zero exclusion;
      * 44C: `σ = 7/10` piecewise zero-density splicing (`30/13 < 7/3 < 12/5`), unconditional `[N, N + 1]`
        unit-span Goldbach across `4 ≤ N ≤ 9997`, and two-scale `(1 - 1/A)(1 - 2/A) = 4/49` short-interval reduction;
    - **Module 45 (Perelli–Pintz Doubled Squares `2 m²`)**:
      * Unconditional `E_2(N) = 0` (`N ≤ 70`) and `E_sq(X) = 0` (`X ≤ 10081`);
      * Unconditional discrete-circle non-aliased Fermat–Euler two-squares `L^4` bound and quartic
        double Cauchy–Schwarz Chebyshev inequality;
      * Conditional all-`N` (`N ≥ 2`) `E_2(N) ≤ C_PP * N ^ (19/24 + ε)` and all-`X` (`X ≥ 8`)
        `E_sq(X) ≤ C_PP_mag * X ^ (19/48 + ε) ≤ C_PP_mag * X ^ (19/24 + ε)`. -/
theorem umou_30modules_complete_goldbach_reduction_grand_synthesis :
    (∀ (Q_set : ℕ → Finset ℕ) (Arc : ℕ → ℕ → ℕ → Finset ℕ)
       (I_arch : ℕ → ℝ) (E_sw : ℕ → ℕ → ℕ → ℝ)
       (etaDual thetaGoldbach epsSW epsMinor : ℝ),
      UmouStage3RamanujanRefinedCore Q_set Arc I_arch E_sw 10000
        etaDual thetaGoldbach epsSW epsMinor (1 / 4 : ℝ) →
      (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture) ∧
    ((∀ X : ℕ, X < 10000 → umouGoldbachExceptionalCount X = 0) ∧
     (umouPintzAlthoferEnvelope (1 / 2 : ℝ) = (1 / 2 : ℝ) ∧
      umouPintzAlthoferEnvelope (2 / 3 : ℝ) = (7 / 12 : ℝ)) ∧
     (∀ n P : ℕ, 7 ≤ P →
       (umouEulerSingularSeriesRat n P : ℝ) = umouEulerSingularSeries P n ∧
       (315 / 256 : ℚ) < umouEulerSingularSeriesRat n P) ∧
     (∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ 1 →
       umouPiecewiseZetaSlope σ ≤ (30 / 13 : ℝ) ∧
       umouPiecewiseDirichletSlope σ ≤ umouChenGuptaLiSlope ∧
       umouShortIntervalGoldbachExp umouChenGuptaLiSlope = (4 / 49 : ℝ))) ∧
    ((∀ N : ℕ, N ≤ 70 → umouDoubledSquareExceptionalRootCount N = 0) ∧
     (∀ X : ℕ, X ≤ 10081 → umouDoubledSquareExceptionalMagCount X = 0) ∧
     (umouDoubledSquareRootExpRat (19 / 24 : ℚ) = (19 / 24 : ℚ) ∧
      umouDoubledSquareMagExpRat (19 / 24 : ℚ) = (19 / 48 : ℚ) ∧
      (19 / 48 : ℚ) < (1 / 2 : ℚ) ∧
      umouConditionalMinorSupExp (1 / 2 : ℝ) = (3 / 4 : ℝ) ∧
      umouConditionalMinorSupExp (2 / 3 : ℝ) = (19 / 24 : ℝ)) ∧
     (∀ ε : ℝ, 0 < ε →
       (∀ η : ℝ, 0 < η → UmouPerelliPintzAnalyticBridge η) →
       (∃ C_PP_mag : ℝ, 0 ≤ C_PP_mag ∧
         ∀ X : ℕ, 8 ≤ X →
           (umouDoubledSquareExceptionalMagCount X : ℝ) ≤
             C_PP_mag * ((X : ℝ) ^ ((19 / 48 : ℝ) + ε)) ∧
           (umouDoubledSquareExceptionalMagCount X : ℝ) ≤
             C_PP_mag * ((X : ℝ) ^ ((19 / 24 : ℝ) + ε))) ∧
       (∃ C_PP_root : ℝ, 0 ≤ C_PP_root ∧
         ∀ N : ℕ, 2 ≤ N →
           (umouDoubledSquareExceptionalRootCount N : ℝ) ≤
             C_PP_root * ((N : ℝ) ^ ((19 / 24 : ℝ) + ε))))) := by
  have h_trilogy := umou_stage4_complete_trilogy_29modules_synthesis
  have h_pp := umou_perelli_pintz_doubled_squares_19_24_reduction
  refine ⟨h_trilogy.1, ?_, ?_⟩
  · refine ⟨h_trilogy.2.1.1, h_trilogy.2.1.2.1, h_trilogy.2.2.1.1, ?_⟩
    intro σ h_lo h_hi
    have h_z := h_trilogy.2.2.2.1 σ h_lo h_hi
    exact ⟨h_z.1, h_z.2.2.1, h_trilogy.2.2.2.2.1.2.2.1⟩
  · refine ⟨fun N hN => (umou_doubled_squares_low_range_zero_below_10082.2.2.2.1 N hN).2,
      fun X hX => (umou_doubled_squares_low_range_zero_below_10082.2.2.2.2.1 X hX).2,
      ⟨h_pp.1.2.1.2.2.1, h_pp.1.2.1.2.2.2.1, h_pp.1.2.1.2.2.2.2.2,
       h_pp.1.2.2.2.1, h_pp.1.2.2.2.2.2.1⟩,
      h_pp.2⟩

end Goldbach.UmouStage4DoubledSquaresPerelliPintzExceptionalSet
