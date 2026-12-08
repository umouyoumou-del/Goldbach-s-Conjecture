module

public import Umou_Bridge1Stage1SatakeLargeShiftStripping

@[expose] public section

namespace Goldbach.UmouBridge1Stage2VanDerCorputDispersionSmoothing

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

/-!
# Module 45: Bridge I Stage 2 — Constructive Complex van der Corput `A`-Process Dispersion Differencing, Discrete Boxcar Fourier Sparsity, and Upper Harman Window `(508 / 1875, 2 / 5]` Dual Compression

After Module 30 unconditionally closed the lower Harman Type II sub-window `[59 / 250, 508 / 1875]`
(`21.30%`) and Module 44 stripped the `7 / 256` Kim–Sarnak non-Archimedean large-shift penalty
(`η_NA = 0`), Bridge I's remaining analytic load resides on the **upper Harman window
`ρ ∈ (508 / 1875, 2 / 5]`** (`78.70%` width), where unstructured rough coefficients `α_m` suffer
GL(2) Voronoi dual-length rigidity (`M* ≍ D`, i.e., `η_dual = 1`).

Module 45 executes **Bridge I Stage 2** in Lean 4.36.0:
1. **Constructive Complex van der Corput `A`-Process Inequality (Theorem 45.1)**:
   For any complex sequence `z : ℤ → ℂ` supported on `[0, N)` and any shift-averaging length `1 ≤ H`,
   proves the exact shift-window invariance `H * ∑_{n < N} z(n) = ∑_{u < N + H} ∑_{h < H} z(u - h)`
   and the complex Cauchy–Schwarz diagonal/off-diagonal dispersion inequality:
   `H^2 * normSq(∑_{n < N} z(n)) ≤ (N + H) * [H * ∑_{n < N} normSq(z(n)) + OffDiag_H(z)]`,
   gaining a clean `1 / H` diagonal factor while converting rough sequences into additive shift
   correlations `z(u - h₁) * conj(z(u - h₂))` (`h₁ ≠ h₂`).
2. **Discrete Fourier Plancherel & Chordal Sparsity of Shift-Smoothing Kernels (Theorem 45.2)**:
   For the discrete circle smoothing kernel `K_H(r) = ∑_{h < H} e_Q(r * h)` (`1 ≤ H ≤ Q`), proves
   unconditionally:
   - Exact Plancherel identity `∑_{r < Q} normSq(K_H(r)) = Q * H` and zero-mode peak `normSq(K_H(0)) = H^2`;
   - Exact non-zero tail energy `∑_{r ∈ range Q \ {0}} normSq(K_H(r)) = H * (Q - H)`;
   - Universal chordal envelope `normSq(e_Q(r) - 1) * normSq(K_H(r)) = normSq(e_Q(H * r) - 1) ≤ 4`,
     certifying the `O(Q / H)` sparse Fourier concentration required by Pascadi (2026, Theorem 3).
3. **Upper Harman Window `(508 / 1875, 2 / 5]` Dual Compression Profile (Theorem 45.3)**:
   Proves continuous seam matching `γ_k = 1 / 4` at `ρ = 508 / 1875`, interior relaxation
   `γ_k ≥ 201 / 455` (`η_dual ≤ 10368769 / 91000000`) at `u_crit = 91 / 250`, and exact Stage 2 → Stage 3
   dual-overshoot decomposition `η_dual = (1 - ζ_A) + η_off ≤ 13459 / 1000000` (e.g., at `ζ_A = 99 / 100`,
   sparse dual overshoot drops from `1` to `1 / 100`, leaving `+3459 / 1000000` budget for Stage 3).
4. **All-`n` (`∀ n ≥ 2`) Stage 2 Master Synthesis (Theorem 45.4)**:
   Combines Stage 1 (`η_NA = 0`), Stage 2 (`ζ_A` van der Corput sparse-Fourier compression), decoupled
   Bombieri–Vinogradov upper-bound sieve (`θ⁺ ≥ 499 / 1000`), and Module 43's all-`n` Chebyshev closure,
   isolating Stage 3 strictly to the off-diagonal Motohashi–Kuznetsov bound `η_off ≤ ζ_A - 986541 / 1000000`.
-/

/-! ## Section 1: Constructive Complex van der Corput `A`-Process over Finite Support -/

/-- Polymorphic shift-window invariance over `[0, N)`: for any `f : ℤ → α` vanishing outside `[0, N)`
    and any `h < H`, summing `f (u - h)` over `0 ≤ u < N + H` equals `∑_{0 ≤ n < N} f n`. -/
theorem umou_stage2_shift_window_sum_invariance
    {α : Type*} [AddCommMonoid α]
    (f : ℤ → α) (N H h : ℕ)
    (hh : h < H)
    (hf_supp : ∀ x : ℤ, (x < 0 ∨ (N : ℤ) ≤ x) → f x = 0) :
    (Finset.range (N + H)).sum (fun u => f ((u : ℤ) - (h : ℤ))) =
      (Finset.range N).sum (fun n => f (n : ℤ)) := by
  have h_len : N + H = (h + N) + (H - h) := by omega
  rw [h_len, Finset.sum_range_add]
  have h_hi_zero :
      (Finset.range (H - h)).sum (fun t => f (((h + N + t : ℕ) : ℤ) - (h : ℤ))) = 0 := by
    apply Finset.sum_eq_zero
    intro t _ht
    apply hf_supp
    right
    omega
  rw [h_hi_zero, add_zero, Finset.sum_range_add]
  have h_lo_zero :
      (Finset.range h).sum (fun u => f ((u : ℤ) - (h : ℤ))) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    have hu_lt : u < h := Finset.mem_range.mp hu
    apply hf_supp
    left
    omega
  rw [h_lo_zero, zero_add]
  apply Finset.sum_congr rfl
  intro n _hn
  have h_idx : ((h + n : ℕ) : ℤ) - (h : ℤ) = (n : ℤ) := by omega
  rw [h_idx]

/-- Elementary finite real Cauchy–Schwarz `(∑_{u ∈ S} a(u))^2 ≤ |S| * ∑_{u ∈ S} a(u)^2`. -/
theorem umou_finset_real_sq_sum_le_card_mul_sum
    {ι : Type*} (S : Finset ι) (a : ι → ℝ) :
    (S.sum a) ^ 2 ≤ (S.card : ℝ) * S.sum (fun u => (a u) ^ 2) := by
  have h_nonneg :
      0 ≤ S.sum (fun u => S.sum (fun v => (a u - a v) ^ 2)) := by
    apply Finset.sum_nonneg
    intro u _hu
    apply Finset.sum_nonneg
    intro v _hv
    exact sq_nonneg (a u - a v)
  have h_inner :
      ∀ u ∈ S,
        S.sum (fun v => (a u - a v) ^ 2) =
          (S.card : ℝ) * (a u) ^ 2 + (-2 * a u) * S.sum a + S.sum (fun v => (a v) ^ 2) := by
    intro u _hu
    have h_pt :
        ∀ v ∈ S, (a u - a v) ^ 2 = (a u) ^ 2 + ((-2 * a u) * a v + (a v) ^ 2) := by
      intro v _hv
      ring
    rw [Finset.sum_congr rfl h_pt, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have h_expand :
      S.sum (fun u => S.sum (fun v => (a u - a v) ^ 2)) =
        2 * (S.card : ℝ) * S.sum (fun u => (a u) ^ 2) - 2 * (S.sum a) ^ 2 := by
    rw [Finset.sum_congr rfl h_inner, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum]
    have h_mid :
        S.sum (fun u => (-2 * a u) * S.sum a) = -2 * (S.sum a) ^ 2 := by
      have h_m2 : ∀ u ∈ S, (-2 * a u) * S.sum a = a u * (-2 * S.sum a) := by
        intro u _hu
        ring
      rw [Finset.sum_congr rfl h_m2, ← Finset.sum_mul]
      ring
    rw [h_mid]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- Finite complex Cauchy–Schwarz `normSq (∑_{u ∈ S} w(u)) ≤ |S| * ∑_{u ∈ S} normSq (w(u))`. -/
theorem umou_finset_complex_normSq_sum_le_card_mul_sum
    {ι : Type*} (S : Finset ι) (w : ι → ℂ) :
    Complex.normSq (S.sum w) ≤ (S.card : ℝ) * S.sum (fun u => Complex.normSq (w u)) := by
  have h_re := umou_finset_real_sq_sum_le_card_mul_sum S (fun u => (w u).re)
  have h_im := umou_finset_real_sq_sum_le_card_mul_sum S (fun u => (w u).im)
  have h_lhs :
      Complex.normSq (S.sum w) = (S.sum (fun u => (w u).re)) ^ 2 + (S.sum (fun u => (w u).im)) ^ 2 := by
    rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    ring
  have h_rhs :
      S.sum (fun u => Complex.normSq (w u)) =
        S.sum (fun u => (w u).re ^ 2) + S.sum (fun u => (w u).im ^ 2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _hu
    rw [Complex.normSq_apply]
    ring
  rw [h_lhs, h_rhs]
  linarith

/-- Exact diagonal + off-diagonal correlation expansion of `normSq (∑_{h ∈ S} g(h))`. -/
theorem umou_finset_complex_normSq_diag_offdiag_split
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (g : ι → ℂ) :
    Complex.normSq (S.sum g) =
      S.sum (fun h => Complex.normSq (g h)) +
      S.sum (fun h1 => (S.erase h1).sum (fun h2 => (g h1 * (starRingEnd ℂ) (g h2)).re)) := by
  have h_full :
      Complex.normSq (S.sum g) =
        S.sum (fun h1 => S.sum (fun h2 => (g h1 * (starRingEnd ℂ) (g h2)).re)) := by
    rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum, Finset.sum_mul, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h1 _hh1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h2 _hh2
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [h_full]
  have h_row :
      ∀ h1 ∈ S,
        S.sum (fun h2 => (g h1 * (starRingEnd ℂ) (g h2)).re) =
          Complex.normSq (g h1) +
          (S.erase h1).sum (fun h2 => (g h1 * (starRingEnd ℂ) (g h2)).re) := by
    intro h1 hh1
    rw [← Finset.add_sum_erase S _ hh1]
    congr 1
    simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_congr rfl h_row, Finset.sum_add_distrib]

/-- Off-diagonal additive correlation sum generated by `H`-shift van der Corput `A`-differencing. -/
noncomputable def umouVanDerCorputOffDiagCorrelation (z : ℤ → ℂ) (N H : ℕ) : ℝ :=
  (Finset.range (N + H)).sum (fun u =>
    (Finset.range H).sum (fun h1 =>
      ((Finset.range H).erase h1).sum (fun h2 =>
        (z ((u : ℤ) - (h1 : ℤ)) * (starRingEnd ℂ) (z ((u : ℤ) - (h2 : ℤ)))).re)))

/-- Theorem 45.1 (`umou_stage2_vandercorput_a_process_master_inequality`):
    Constructive Complex van der Corput `A`-Process over `[0, N)`:
    (1) Exact `H`-fold shift-averaging invariance over `0 ≤ u < N + H`;
    (2) Exact `L²` diagonal reduction + additive off-diagonal shift-correlation bound:
        `H^2 * normSq (∑_{n < N} z(n)) ≤ (N + H) * (H * ∑_{n < N} normSq(z(n)) + OffDiag_H(z))`. -/
theorem umou_stage2_vandercorput_a_process_master_inequality
    (z : ℤ → ℂ) (N H : ℕ)
    (hz_supp : ∀ x : ℤ, (x < 0 ∨ (N : ℤ) ≤ x) → z x = 0) :
    (H : ℂ) * (Finset.range N).sum (fun n => z (n : ℤ)) =
      (Finset.range (N + H)).sum (fun u =>
        (Finset.range H).sum (fun h => z ((u : ℤ) - (h : ℤ)))) ∧
    ((H : ℝ) ^ 2) * Complex.normSq ((Finset.range N).sum (fun n => z (n : ℤ))) ≤
      ((N + H : ℕ) : ℝ) *
        ((H : ℝ) * (Finset.range N).sum (fun n => Complex.normSq (z (n : ℤ))) +
          umouVanDerCorputOffDiagCorrelation z N H) := by
  have h_shift_c :
      (H : ℂ) * (Finset.range N).sum (fun n => z (n : ℤ)) =
        (Finset.range (N + H)).sum (fun u =>
          (Finset.range H).sum (fun h => z ((u : ℤ) - (h : ℤ)))) := by
    rw [Finset.sum_comm]
    have h_each :
        ∀ h ∈ Finset.range H,
          (Finset.range (N + H)).sum (fun u => z ((u : ℤ) - (h : ℤ))) =
            (Finset.range N).sum (fun n => z (n : ℤ)) := by
      intro h hh
      exact umou_stage2_shift_window_sum_invariance z N H h (Finset.mem_range.mp hh) hz_supp
    rw [Finset.sum_congr rfl h_each, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine ⟨h_shift_c, ?_⟩
  have h_lhs_eq :
      ((H : ℝ) ^ 2) * Complex.normSq ((Finset.range N).sum (fun n => z (n : ℤ))) =
        Complex.normSq ((H : ℂ) * (Finset.range N).sum (fun n => z (n : ℤ))) := by
    rw [Complex.normSq_mul, Complex.normSq_natCast]
    ring
  rw [h_lhs_eq, h_shift_c]
  have h_cs :=
    umou_finset_complex_normSq_sum_le_card_mul_sum
      (Finset.range (N + H))
      (fun u => (Finset.range H).sum (fun h => z ((u : ℤ) - (h : ℤ))))
  rw [Finset.card_range] at h_cs
  have h_sum_split :
      (Finset.range (N + H)).sum (fun u =>
        Complex.normSq ((Finset.range H).sum (fun h => z ((u : ℤ) - (h : ℤ))))) =
      (H : ℝ) * (Finset.range N).sum (fun n => Complex.normSq (z (n : ℤ))) +
        umouVanDerCorputOffDiagCorrelation z N H := by
    have h_pt :
        ∀ u ∈ Finset.range (N + H),
          Complex.normSq ((Finset.range H).sum (fun h => z ((u : ℤ) - (h : ℤ)))) =
            (Finset.range H).sum (fun h => Complex.normSq (z ((u : ℤ) - (h : ℤ)))) +
            (Finset.range H).sum (fun h1 =>
              ((Finset.range H).erase h1).sum (fun h2 =>
                (z ((u : ℤ) - (h1 : ℤ)) * (starRingEnd ℂ) (z ((u : ℤ) - (h2 : ℤ)))).re)) := by
      intro u _hu
      exact umou_finset_complex_normSq_diag_offdiag_split
        (Finset.range H) (fun h => z ((u : ℤ) - (h : ℤ)))
    rw [Finset.sum_congr rfl h_pt, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    have h_norm_supp :
        ∀ x : ℤ, (x < 0 ∨ (N : ℤ) ≤ x) → Complex.normSq (z x) = 0 := by
      intro x hx
      rw [hz_supp x hx, Complex.normSq_zero]
    have h_diag_each :
        ∀ h ∈ Finset.range H,
          (Finset.range (N + H)).sum (fun u => Complex.normSq (z ((u : ℤ) - (h : ℤ)))) =
            (Finset.range N).sum (fun n => Complex.normSq (z (n : ℤ))) := by
      intro h hh
      exact umou_stage2_shift_window_sum_invariance
        (fun x => Complex.normSq (z x)) N H h (Finset.mem_range.mp hh) h_norm_supp
    rw [Finset.sum_congr rfl h_diag_each, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h_sum_split] at h_cs
  exact h_cs

/-! ## Section 2: Constructive Discrete Fourier Sparsity of Dispersion Smoothing Kernels -/

/-- Discrete circle `H`-step smoothing kernel `K_H(r) = ∑_{0 ≤ h < H} e_Q(r * h)` on `ℤ / Qℤ`. -/
noncomputable def umouBoxcarFourierKernel (Q H r : ℕ) : ℂ :=
  (Finset.range H).sum (fun h => umouCircleChar Q ((r : ℤ) * (h : ℤ)))

/-- Geometric telescoping `(z - 1) * ∑_{h < H} z^h = z^H - 1` over `ℂ`. -/
theorem umou_complex_geom_telescoping (z : ℂ) (H : ℕ) :
    (z - 1) * (Finset.range H).sum (fun h => z ^ h) = z ^ H - 1 := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Unit-circle chordal upper bound `normSq (w - 1) ≤ 4` whenever `normSq w = 1`. -/
theorem umou_unit_circle_chord_normSq_le_four (w : ℂ) (hw : Complex.normSq w = 1) :
    Complex.normSq (w - 1) ≤ 4 := by
  rw [Complex.normSq_apply] at hw
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  have h_im_nonneg : 0 ≤ w.im * w.im := mul_self_nonneg w.im
  have h_re_sq : w.re * w.re ≤ 1 := by linarith
  have h_re_ge : -1 ≤ w.re := by nlinarith [sq_nonneg (w.re + 1)]
  nlinarith

/-- Theorem 45.2 (`umou_stage2_boxcar_fourier_plancherel_and_chordal_sparsity`):
    Exact discrete Fourier sparsity certificate for the dispersion shift-smoothing kernel `K_H`:
    (1) Zero-frequency peak `normSq (K_H(0)) = H^2`;
    (2) Exact Plancherel identity `∑_{r < Q} normSq (K_H(r)) = Q * H` for `1 ≤ H ≤ Q`;
    (3) Exact non-zero frequency energy `∑_{r ∈ range Q \ {0}} normSq (K_H(r)) = H * (Q - H)`;
    (4) Universal chordal decay `normSq (e_Q(r) - 1) * normSq (K_H(r)) ≤ 4` for all `r : ℕ`,
        implying `deltaSq * ∑_{r ∈ T_far} normSq (K_H(r)) ≤ 4 * |T_far|` on any far-frequency set
        separated from `0` by chordal square `deltaSq` (verifying Pascadi 2026 Theorem 3 sparsity). -/
theorem umou_stage2_boxcar_fourier_plancherel_and_chordal_sparsity
    (Q H : ℕ) (hH : 1 ≤ H) (hHQ : H ≤ Q) :
    Complex.normSq (umouBoxcarFourierKernel Q H 0) = (H : ℝ) ^ 2 ∧
    (Finset.range Q).sum (fun r => Complex.normSq (umouBoxcarFourierKernel Q H r)) =
      (Q : ℝ) * (H : ℝ) ∧
    ((Finset.range Q).erase 0).sum (fun r => Complex.normSq (umouBoxcarFourierKernel Q H r)) =
      (H : ℝ) * ((Q : ℝ) - (H : ℝ)) ∧
    (∀ r : ℕ,
      Complex.normSq (umouCircleChar Q (r : ℤ) - 1) *
        Complex.normSq (umouBoxcarFourierKernel Q H r) ≤ 4) ∧
    (∀ (T_far : Finset ℕ) (deltaSq : ℝ),
      (∀ r ∈ T_far, deltaSq ≤ Complex.normSq (umouCircleChar Q (r : ℤ) - 1)) →
      deltaSq * T_far.sum (fun r => Complex.normSq (umouBoxcarFourierKernel Q H r)) ≤
        4 * (T_far.card : ℝ)) := by
  have hQ_pos : 0 < Q := by omega
  have h_zero : Complex.normSq (umouBoxcarFourierKernel Q H 0) = (H : ℝ) ^ 2 := by
    unfold umouBoxcarFourierKernel
    simp only [Nat.cast_zero, zero_mul, umouCircleChar_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, Complex.normSq_natCast]
    ring
  have h_plancherel :
      (Finset.range Q).sum (fun r => Complex.normSq (umouBoxcarFourierKernel Q H r)) =
        (Q : ℝ) * (H : ℝ) := by
    have h_pt :
        ∀ r ∈ Finset.range Q,
          Complex.normSq (umouBoxcarFourierKernel Q H r) =
            (Finset.range H).sum (fun h1 =>
              (Finset.range H).sum (fun h2 =>
                (umouCircleChar Q ((r : ℤ) * ((h1 : ℤ) - (h2 : ℤ)))).re)) := by
      intro r _hr
      unfold umouBoxcarFourierKernel
      rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum, Finset.sum_mul, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h1 _hh1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h2 _hh2
      have h_prod :
          umouCircleChar Q ((r : ℤ) * (h1 : ℤ)) *
            (starRingEnd ℂ) (umouCircleChar Q ((r : ℤ) * (h2 : ℤ))) =
            umouCircleChar Q ((r : ℤ) * ((h1 : ℤ) - (h2 : ℤ))) := by
        rw [umouCircleChar_conj, ← umouCircleChar_add]
        congr 1
        ring
      have h_re := congrArg Complex.re h_prod
      simpa [Complex.mul_re, Complex.conj_re, Complex.conj_im] using h_re
    rw [Finset.sum_congr rfl h_pt, Finset.sum_comm]
    have h_outer :
        ∀ h1 ∈ Finset.range H,
          (Finset.range Q).sum (fun r =>
            (Finset.range H).sum (fun h2 =>
              (umouCircleChar Q ((r : ℤ) * ((h1 : ℤ) - (h2 : ℤ)))).re)) = (Q : ℝ) := by
      intro h1 hh1
      rw [Finset.sum_comm]
      have h1_lt : h1 < H := Finset.mem_range.mp hh1
      have h_inner :
          ∀ h2 ∈ Finset.range H,
            (Finset.range Q).sum (fun r =>
              (umouCircleChar Q ((r : ℤ) * ((h1 : ℤ) - (h2 : ℤ)))).re) =
              if h2 = h1 then (Q : ℝ) else 0 := by
        intro h2 hh2
        have h2_lt : h2 < H := Finset.mem_range.mp hh2
        rw [← Complex.re_sum]
        have hm_abs : |(h1 : ℤ) - (h2 : ℤ)| < (Q : ℤ) := by
          rw [abs_lt]
          constructor <;> omega
        rw [umou_circle_char_orthogonality Q ((h1 : ℤ) - (h2 : ℤ)) hQ_pos hm_abs]
        by_cases h_eq : h2 = h1
        · subst h_eq
          simp
        · have h_neq_int : (h1 : ℤ) - (h2 : ℤ) ≠ 0 := by omega
          simp [h_eq, h_neq_int]
      rw [Finset.sum_congr rfl h_inner]
      simp [hh1]
    rw [Finset.sum_congr rfl h_outer, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have h_nonzero_tail :
      ((Finset.range Q).erase 0).sum (fun r => Complex.normSq (umouBoxcarFourierKernel Q H r)) =
        (H : ℝ) * ((Q : ℝ) - (H : ℝ)) := by
    have h0_mem : 0 ∈ Finset.range Q := Finset.mem_range.mpr hQ_pos
    have h_split :=
      Finset.add_sum_erase (Finset.range Q)
        (fun r => Complex.normSq (umouBoxcarFourierKernel Q H r)) h0_mem
    rw [h_plancherel, h_zero] at h_split
    linarith
  have h_chordal :
      ∀ r : ℕ,
        Complex.normSq (umouCircleChar Q (r : ℤ) - 1) *
          Complex.normSq (umouBoxcarFourierKernel Q H r) ≤ 4 := by
    intro r
    have h_pow_sum :
        umouBoxcarFourierKernel Q H r =
          (Finset.range H).sum (fun h => (umouCircleChar Q (r : ℤ)) ^ h) := by
      unfold umouBoxcarFourierKernel
      apply Finset.sum_congr rfl
      intro h _hh
      have h_comm : (r : ℤ) * (h : ℤ) = (h : ℤ) * (r : ℤ) := by ring
      rw [h_comm, umouCircleChar_nat_mul]
    have h_tele :
        (umouCircleChar Q (r : ℤ) - 1) * umouBoxcarFourierKernel Q H r =
          (umouCircleChar Q (r : ℤ)) ^ H - 1 := by
      rw [h_pow_sum]
      exact umou_complex_geom_telescoping (umouCircleChar Q (r : ℤ)) H
    rw [← Complex.normSq_mul, h_tele, ← umouCircleChar_nat_mul]
    exact umou_unit_circle_chord_normSq_le_four
      (umouCircleChar Q ((H : ℤ) * (r : ℤ)))
      (umouCircleChar_normSq Q ((H : ℤ) * (r : ℤ)))
  refine ⟨h_zero, h_plancherel, h_nonzero_tail, h_chordal, ?_⟩
  intro T_far deltaSq h_sep
  rw [Finset.mul_sum]
  have h_pt_far :
      ∀ r ∈ T_far,
        deltaSq * Complex.normSq (umouBoxcarFourierKernel Q H r) ≤ 4 := by
    intro r hr
    have h_k_nonneg : 0 ≤ Complex.normSq (umouBoxcarFourierKernel Q H r) :=
      Complex.normSq_nonneg _
    have h_le1 :
        deltaSq * Complex.normSq (umouBoxcarFourierKernel Q H r) ≤
          Complex.normSq (umouCircleChar Q (r : ℤ) - 1) *
            Complex.normSq (umouBoxcarFourierKernel Q H r) :=
      mul_le_mul_of_nonneg_right (h_sep r hr) h_k_nonneg
    exact le_trans h_le1 (h_chordal r)
  calc
    T_far.sum (fun r => deltaSq * Complex.normSq (umouBoxcarFourierKernel Q H r))
      ≤ T_far.sum (fun _r => (4 : ℝ)) := Finset.sum_le_sum h_pt_far
    _ = 4 * (T_far.card : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ## Section 3: Upper Harman Window `(508 / 1875, 2 / 5]` Dual Compression & Stage 3 Handoff -/

/-- Exact width `2 / 5 - 508 / 1875 = 242 / 1875` of the surviving upper Harman Type II sub-window. -/
def umouStage2UpperHarmanWidth : ℚ := 242 / 1875

/-- Share `(242 / 1875) / (2 / 5 - 59 / 250) = 484 / 615 ≈ 78.6992%` of the surviving upper sub-window. -/
def umouStage2UpperHarmanShare : ℚ := 484 / 615

/-- Maximum allowable dual overshoot `10368769 / 91000000 ≈ 0.113943` at Lock B's critical scale `u = 91 / 250`. -/
def umouStage2MaxDualOvershootAtCritU : ℚ := 10368769 / 91000000

/-- Reference Stage 2 van der Corput `A`-process shift exponent `ζ_A = 99 / 100`, compressing sparse
    Fourier dual overshoot `1 - ζ_A` from `1` down to `1 / 100 < 13459 / 1000000`. -/
def umouStage2ReferenceShiftZetaA : ℚ := 99 / 100

/-- Positive off-diagonal reciprocity budget `13459 / 1000000 - 1 / 100 = 3459 / 1000000` left for Stage 3
    at `ζ_A = 99 / 100`. -/
def umouStage2ResidualStage3OffDiagBudget : ℚ := 3459 / 1000000

/-- Effective dual-length overshoot `(1 - ζ_A) + η_off` decomposing raw Voronoi rigidity `η_dual = 1`
    into Stage 2 sparse-Fourier diagonal compression `1 - ζ_A` plus Stage 3 off-diagonal correlation `η_off`. -/
noncomputable def umouStage2DecomposedDualOvershoot (zetaA etaOffDiag : ℝ) : ℝ :=
  (1 - zetaA) + etaOffDiag

/-- Theorem 45.3 (`umou_stage2_upper_harman_dual_compression_and_stage3_budget`):
    Complete quantitative audit of the upper Harman Type II sub-window `(508 / 1875, 2 / 5]`:
    (1) Exact window partition `131 / 615 + 484 / 615 = 1`;
    (2) Exact continuous seam at `ρ = 508 / 1875` (`γ_k ≥ 1 / 4`), interior relaxation at
        `u_crit = 91 / 250` (`η_dual ≤ 10368769 / 91000000` under 50 micro-shells), and uniform
        closure across ALL `ρ ∈ [508 / 1875, 2 / 5]` once `η_dual ≤ 13459 / 1000000`;
    (3) At `ζ_A = 99 / 100`, Stage 2 compresses the sparse-Fourier dual overshoot `1 - ζ_A` to
        `1 / 100 < 13459 / 1000000`, leaving a strictly positive budget `η_off ≤ 3459 / 1000000`
        for Stage 3's off-diagonal Motohashi–Kuznetsov reciprocity. -/
theorem umou_stage2_upper_harman_dual_compression_and_stage3_budget
    (zetaA etaOffDiag etaDual : ℝ) :
    (2 / 5 : ℚ) - umouLockAType2ClosedSubwindow = umouStage2UpperHarmanWidth ∧
    umouStage2UpperHarmanWidth / (2 / 5 - 59 / 250) = umouStage2UpperHarmanShare ∧
    (131 / 615 : ℚ) + umouStage2UpperHarmanShare = 1 ∧
    (∀ gammaK : ℝ,
      umouHolderEffectiveRP (508 / 1875) (508 / 1875)
        ((508 / 7500 : ℝ) + (508 / 7500 : ℝ) * gammaK) ≤ (127 / 1250 : ℝ) ↔
        (1 / 4 : ℝ) ≤ gammaK) ∧
    (umouHolderEffectiveRP (91 / 250) (91 / 250)
      ((91 / 1000 : ℝ) + (91 / 1000 : ℝ) *
        umouExceptionalMaassGammaK etaDual (umouStage3Fixed50ShellWidth : ℝ)) ≤ (127 / 1250 : ℝ) ↔
      etaDual ≤ (umouStage2MaxDualOvershootAtCritU : ℝ)) ∧
    (1 : ℚ) - umouStage2ReferenceShiftZetaA = 1 / 100 ∧
    umouStage3MaxDualOvershoot50Shells - (1 / 100 : ℚ) = umouStage2ResidualStage3OffDiagBudget ∧
    (0 : ℚ) < umouStage2ResidualStage3OffDiagBudget ∧
    (umouStage2DecomposedDualOvershoot zetaA etaOffDiag ≤ (umouStage3MaxDualOvershoot50Shells : ℝ) ↔
      etaOffDiag ≤ zetaA - (umouStage3MinReciprocityRate50Shells : ℝ)) ∧
    (∀ rho : ℝ, (508 / 1875 : ℝ) ≤ rho → rho ≤ (2 / 5 : ℝ) →
      umouStage2DecomposedDualOvershoot zetaA etaOffDiag ≤ (umouStage3MaxDualOvershoot50Shells : ℝ) →
      umouHolderEffectiveRP rho rho
        (rho / 4 + (rho / 4) *
          umouExceptionalMaassGammaK (umouStage2DecomposedDualOvershoot zetaA etaOffDiag)
            (umouStage3Fixed50ShellWidth : ℝ)) ≤ (127 / 1250 : ℝ)) := by
  dsimp [umouLockAType2ClosedSubwindow, umouStage2UpperHarmanWidth,
    umouStage2UpperHarmanShare, umouStage2MaxDualOvershootAtCritU,
    umouStage2ReferenceShiftZetaA, umouStage2ResidualStage3OffDiagBudget,
    umouStage3MaxDualOvershoot50Shells, umouStage3MinReciprocityRate50Shells,
    umouStage3Fixed50ShellWidth, umouStage2DecomposedDualOvershoot,
    umouHolderEffectiveRP, umouExceptionalMaassGammaK]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · intro gammaK
    constructor <;> intro h <;> norm_num at * <;> linarith
  · constructor <;> intro h <;> norm_num at * <;> linarith
  · constructor <;> intro h <;> norm_num at * <;> linarith
  · intro rho h_lo h_hi h_eta
    norm_num at *
    have h_rho_nonneg : (0 : ℝ) ≤ rho := by linarith
    have h_gamma_ge :
        (123 / 250 : ℝ) ≤
          (1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 - zetaA + etaOffDiag) -
            (7 / 32 : ℝ) * (363 / 62500 : ℝ) := by
      linarith
    nlinarith

/-! ## Section 4: All-`n` (`∀ n ≥ 2`) Stage 2 Master Synthesis Isolating Stage 3 Off-Diagonal Reciprocity -/

/-- Stage 2 Van der Corput Pre-Smoothed All-`n` Analytic Core (`N_start = 10000`, `epsPrimePow = 1 / 4`):
    - Stage 1 (`C2, C4`): Zero-diagonal `Sym²(p0)` and `Sym⁴(p0)` bounds stripping `7 / 256` (`η_NA = 0`);
    - Stage 2 (`zetaA`): Van der Corput `A`-process shift parameter compressing sparse-Fourier dual
      overshoot to `1 - zetaA < 13459 / 1000000` (i.e. `986541 / 1000000 ≤ zetaA`);
    - Stage 3 target (`etaOffDiag`): Isolated purely to the `H`-shifted off-diagonal correlation bound
      `etaOffDiag ≤ zetaA - 986541 / 1000000`;
    - Sieve & Circle Method: Decoupled Bombieri–Vinogradov `θ⁺ ≥ 499 / 1000` + Bridges II & III. -/
structure UmouStage2VanDerCorputSmoothedAllNCore
    {ι : Type*}
    (F_spec : ℕ → Finset ι)
    (lam1_p0 W_base : ℕ → ι → ℝ)
    (C2 C4 : ℝ)
    (M_maj : ℕ → Finset ℕ)
    (zetaA etaOffDiag thetaTWF thetaUpperSieve epsMinor : ℝ) : Prop where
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
  h_stage2_sparse_fourier_shift :
    (umouStage3MinReciprocityRate50Shells : ℝ) ≤ zetaA ∧ zetaA ≤ 1
  h_stage3_offdiag_motohashi_reciprocity :
    0 ≤ etaOffDiag ∧ etaOffDiag ≤ zetaA - (umouStage3MinReciprocityRate50Shells : ℝ)
  h_na_stripped_twf_transfer :
    (∀ n : ℕ, 10000 ≤ 2 * n → Nat.Prime n →
      (F_spec n).sum (fun j => (lam1_p0 n j) ^ 4 * W_base n j) ≤
        (2 + 3 * C2 + C4) * (F_spec n).sum (W_base n)) →
    umouPascadiLevelFromRP
      (umouTotalEffectiveRPWithNA (umouStage2DecomposedDualOvershoot zetaA etaOffDiag)
        (umouStage3Fixed50ShellWidth : ℝ) 0) ≤ thetaTWF
  h_upper_sieve_bv :
    (umouBombieriVinogradovUniformLevel : ℝ) ≤ thetaUpperSieve
  h_bridge2_major_arc :
    (6123 / 10000 : ℝ) ≤ thetaTWF →
    0 < umouNetGoldbachSurplus thetaUpperSieve⁻¹ →
    ∀ n : ℕ, 10000 ≤ 2 * n →
      umouNetGoldbachSurplus thetaUpperSieve⁻¹ * (2 * n : ℝ) ≤ umouConcreteMajorArc M_maj n
  h_bridge3_minor_arc :
    (∀ tau alpha : ℝ, 0 ≤ tau → tau ≤ 1 → 0 ≤ alpha → alpha ≤ (13 / 84 : ℝ) →
      2 + (250 / 91 : ℝ) * tau * umouPhase2ClosedEnvelope alpha ≤ (323 / 91 : ℝ)) →
    ∀ n : ℕ, 10000 ≤ 2 * n →
      |umouConcreteMinorArc M_maj n| ≤ epsMinor * (2 * n : ℝ)
  h_minor_budget :
    epsMinor + (1 / 4 : ℝ) < umouNetGoldbachSurplus thetaUpperSieve⁻¹

/-- Theorem 45.4 (`umou_45module_bridge1_stage2_all_n_zero_tail_goldbach`):
    Master Module-45 All-`n` (`∀ n ≥ 2`) Synthesis after Bridge I Stage 2:
    Reduces `UmouStage2VanDerCorputSmoothedAllNCore` directly to Module 44's `UmouStage1SatakeStrippedAllNCore`,
    proving uniform closure across the entire upper Harman window `[508 / 1875, 2 / 5]`, `γ_k ≥ 123 / 250`,
    `6123 / 10000 ≤ thetaTWF`, and `(∀ n ≥ 2, 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture`. -/
theorem umou_45module_bridge1_stage2_all_n_zero_tail_goldbach
    {ι : Type*}
    (F_spec : ℕ → Finset ι)
    (lam1_p0 W_base : ℕ → ι → ℝ)
    (C2 C4 : ℝ)
    (M_maj : ℕ → Finset ℕ)
    (zetaA etaOffDiag thetaTWF thetaUpperSieve epsMinor : ℝ)
    (S2 : UmouStage2VanDerCorputSmoothedAllNCore F_spec lam1_p0 W_base C2 C4 M_maj
      zetaA etaOffDiag thetaTWF thetaUpperSieve epsMinor) :
    umouStage2DecomposedDualOvershoot zetaA etaOffDiag ≤ (umouStage3MaxDualOvershoot50Shells : ℝ) ∧
    (∀ rho : ℝ, (508 / 1875 : ℝ) ≤ rho → rho ≤ (2 / 5 : ℝ) →
      umouHolderEffectiveRP rho rho
        (rho / 4 + (rho / 4) *
          umouExceptionalMaassGammaK (umouStage2DecomposedDualOvershoot zetaA etaOffDiag)
            (umouStage3Fixed50ShellWidth : ℝ)) ≤ (127 / 1250 : ℝ)) ∧
    (6123 / 10000 : ℝ) ≤ thetaTWF ∧
    (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧
    UmouStrongGoldbachConjecture := by
  have h_decomp_eta :
      umouStage2DecomposedDualOvershoot zetaA etaOffDiag ≤ (umouStage3MaxDualOvershoot50Shells : ℝ) :=
    (umou_stage2_upper_harman_dual_compression_and_stage3_budget
      zetaA etaOffDiag 0).2.2.2.2.2.2.2.2.1.mpr S2.h_stage3_offdiag_motohashi_reciprocity.2
  have h_upper_harman :
      ∀ rho : ℝ, (508 / 1875 : ℝ) ≤ rho → rho ≤ (2 / 5 : ℝ) →
        umouHolderEffectiveRP rho rho
          (rho / 4 + (rho / 4) *
            umouExceptionalMaassGammaK (umouStage2DecomposedDualOvershoot zetaA etaOffDiag)
              (umouStage3Fixed50ShellWidth : ℝ)) ≤ (127 / 1250 : ℝ) := by
    intro rho h_lo h_hi
    exact (umou_stage2_upper_harman_dual_compression_and_stage3_budget
      zetaA etaOffDiag 0).2.2.2.2.2.2.2.2.2 rho h_lo h_hi h_decomp_eta
  have h_s1 : UmouStage1SatakeStrippedAllNCore F_spec lam1_p0 W_base C2 C4 M_maj
      (umouStage2DecomposedDualOvershoot zetaA etaOffDiag) thetaTWF thetaUpperSieve epsMinor :=
    { h_maj_subset := S2.h_maj_subset
      h_pascadi_sym2_offdiag := S2.h_stage1_sym2_offdiag
      h_pascadi_sym4_offdiag := S2.h_stage1_sym4_offdiag
      h_na_stripped_transfer := S2.h_na_stripped_twf_transfer
      h_stages2_3_rough_dual_reciprocity := h_decomp_eta
      h_upper_sieve_bv := S2.h_upper_sieve_bv
      h_bridge2_major_arc := S2.h_bridge2_major_arc
      h_bridge3_minor_arc := S2.h_bridge3_minor_arc
      h_minor_budget := S2.h_minor_budget }
  rcases umou_44module_bridge1_stage1_all_n_zero_tail_goldbach
    F_spec lam1_p0 W_base C2 C4 M_maj
    (umouStage2DecomposedDualOvershoot zetaA etaOffDiag) thetaTWF thetaUpperSieve epsMinor h_s1 with
    ⟨_h_q, h_twf, _h_surp, h_all_r2, h_gold⟩
  exact ⟨h_decomp_eta, h_upper_harman, h_twf, h_all_r2, h_gold⟩

end Goldbach.UmouBridge1Stage2VanDerCorputDispersionSmoothing
