module

public import Umou_Barrier4StageDMediumFareySignedBilinearDecorrelationAndGrandFinale
public import Mathlib.Data.Matrix.Block
public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section

namespace Goldbach.UmouUnimodularShiftedDivisorSchurLaplacianAndChamberCollapse

open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouParitySignCalculusToolkit
open Goldbach.UmouBarrier4StageDMediumFareySignedBilinearDecorrelationAndGrandFinale

/-!
# Module 62: Non-Fourier Unimodular Shifted Divisor Incidence Matrix, Anti-Triangular Block Matrix Exact Inverse, Zero-Midpoint-Leakage Half-Space Reflected Schur–Laplacian Identity, Odd-Quotient Chamber In-Degree Collapse, and Quaternion Four-Square Prime Surjectivity Repair (`Umou_UnimodularShiftedDivisorSchurLaplacianAndChamberCollapse.lean`)

This module opens the **Non-Fourier Combinatorial & Linear-Algebraic Goldbach Paradigm** with five
unconditional formal pillars:

1. **Shifted Divisor Incidence Matrix `umouShiftedDivisorIncidence n a b` (`BM62.1`)**:
   - The upper-left block `a ∈ [1, n], b ∈ [1, n - 1]` is **identically `0`** (purely by arithmetic
     size `1 ≤ a ≤ n < n + 1 ≤ 2n - b`);
   - The upper-right reflected block `(a, 2n - c)` (`1 ≤ a < 2n`, `1 ≤ c < 2n`) equals the **unit
     lower-triangular divisibility matrix** `if c ∣ a then 1 else 0` (`1` on diagonal `c = a`, `0`
     strictly above diagonal `a < c`).
2. **Exact Two-Sided Inverse for Anti-Triangular Block Matrices `Matrix.fromBlocks 0 U U.transpose B` (`BM62.2`)**:
   For concrete `Fin k`-indexed matrices (`k : ℕ`) over `ℤ` and `ℝ` with `U * U_inv = 1 ∧ U_inv * U = 1`,
   `Matrix.fromBlocks 0 U U.transpose B` has exact two-sided inverse
   `Matrix.fromBlocks (-(U_inv.transpose * B * U_inv)) U_inv.transpose U_inv 0`.
3. **Zero-Midpoint-Leakage Half-Space Reflected von Mangoldt Laplacian Identity (`BM62.3`)**:
   For all `n ≥ 1`:
   `∑_{x=1}^{2n-1} Λ(x) Λ(2n - x) = Λ(n)² + 2 ∑_{u=1}^{n-1} Λ(u) log(2n - u) - ∑_{u=1}^{n-1} ∑_{v=1}^{n-1} Λ(u) B_{2n}(u, v) Λ(v)`,
   where `B_{2n}(u, v) = [v ∣ (2n - u)] + [u ∣ (2n - v)]` has **zero midpoint (`v = n`) or upper-half leakage**!
4. **Odd-Quotient Chamber In-Degree Collapse (`BM62.4`)**:
   For every odd divisor `q` with `1 ≤ q < n`:
   - First chamber (`2n < 3q ∧ q < n`): odd-prime in-degree `= 0`;
   - Second chamber (`2n < 5q ∧ q < n`): odd-prime in-degree `≤ 1`;
   - General `k`-th chamber (`2n < (2k + 1)q ∧ q < n`, `1 ≤ k`): odd-prime in-degree `≤ k - 1`.
5. **Mod-4 Two-Square Obstruction & `Nat.sum_four_squares` Quaternion Four-Square Prime Surjectivity (`BM62.5`)**:
   Every prime `p ≡ 3 (mod 4)` has ZERO two-square representations `a² + b² = p`, whereas the bounded
   four-square quaternion fiber `umouFourSquareFiber p` is strictly `Nonempty` for **EVERY** prime `p`!
-/

/-! ## Section 1: Shifted Divisor Incidence Matrix `umouShiftedDivisorIncidence` (`BM62.1`) -/

/-- Shifted divisor incidence kernel `M_n(a, b) = [(2n - b) ∣ a]` on `a, b ∈ [1, 2n - 1]`. -/
def umouShiftedDivisorIncidence (n a b : ℕ) : ℤ :=
  if 1 ≤ a ∧ a ≤ 2 * n - 1 ∧ 1 ≤ b ∧ b ≤ 2 * n - 1 ∧ (2 * n - b) ∣ a then 1 else 0

/-- Theorem BM62.1 (`umou_shifted_divisor_incidence_block_structure`):
    For every `n ≥ 1`:
    (1) **Upper-Left Block Identically Zero**: For all `a ∈ Finset.Icc 1 n` and `b ∈ Finset.Icc 1 (n - 1)`,
        `umouShiftedDivisorIncidence n a b = 0`;
    (2) **Upper-Right Block Unit Lower-Triangular Divisibility Matrix**:
        For all `a ∈ Finset.Icc 1 (2 * n - 1)` and `c ∈ Finset.Icc 1 (2 * n - 1)` (in particular all
        `a, c ∈ Finset.Icc 1 (n - 1)`),
        `umouShiftedDivisorIncidence n a (2 * n - c) = if c ∣ a then 1 else 0`;
    (3) **Unit Lower-Triangularity**: For all `1 ≤ a ≤ 2 * n - 1` and `1 ≤ c ≤ 2 * n - 1`,
        `umouShiftedDivisorIncidence n a (2 * n - a) = 1` and
        `(a < c → umouShiftedDivisorIncidence n a (2 * n - c) = 0)`. -/
theorem umou_shifted_divisor_incidence_block_structure (n : ℕ) (_hn : 1 ≤ n) :
    (∀ a ∈ Finset.Icc 1 n, ∀ b ∈ Finset.Icc 1 (n - 1),
      umouShiftedDivisorIncidence n a b = 0) ∧
    (∀ a ∈ Finset.Icc 1 (2 * n - 1), ∀ c ∈ Finset.Icc 1 (2 * n - 1),
      umouShiftedDivisorIncidence n a (2 * n - c) = (if c ∣ a then (1 : ℤ) else 0)) ∧
    (∀ a ∈ Finset.Icc 1 (2 * n - 1),
      umouShiftedDivisorIncidence n a (2 * n - a) = 1 ∧
      ∀ c ∈ Finset.Icc 1 (2 * n - 1), a < c →
        umouShiftedDivisorIncidence n a (2 * n - c) = 0) := by
  have h_ul :
      ∀ a ∈ Finset.Icc 1 n, ∀ b ∈ Finset.Icc 1 (n - 1),
        umouShiftedDivisorIncidence n a b = 0 := by
    intro a ha b hb
    rcases Finset.mem_Icc.mp ha with ⟨ha1, han⟩
    rcases Finset.mem_Icc.mp hb with ⟨_hb1, hbn1⟩
    unfold umouShiftedDivisorIncidence
    split_ifs with h_cond
    · exfalso
      have hdvd : (2 * n - b) ∣ a := h_cond.2.2.2.2
      have h_le : 2 * n - b ≤ a := Nat.le_of_dvd (by omega) hdvd
      omega
    · rfl
  have h_ur :
      ∀ a ∈ Finset.Icc 1 (2 * n - 1), ∀ c ∈ Finset.Icc 1 (2 * n - 1),
        umouShiftedDivisorIncidence n a (2 * n - c) = (if c ∣ a then (1 : ℤ) else 0) := by
    intro a ha c hc
    rcases Finset.mem_Icc.mp ha with ⟨ha1, ha_hi⟩
    rcases Finset.mem_Icc.mp hc with ⟨hc1, hc_hi⟩
    unfold umouShiftedDivisorIncidence
    have hb1 : 1 ≤ 2 * n - c := by omega
    have hb_hi : 2 * n - c ≤ 2 * n - 1 := by omega
    have h_sub : 2 * n - (2 * n - c) = c := by omega
    rw [h_sub]
    by_cases hca : c ∣ a
    · simp [ha1, ha_hi, hb1, hb_hi, hca]
    · simp [hca]
  refine ⟨h_ul, h_ur, ?_⟩
  intro a ha
  refine ⟨?_, ?_⟩
  · rw [h_ur a ha a ha]
    simp
  · intro c hc hac
    rw [h_ur a ha c hc]
    have ha1 := (Finset.mem_Icc.mp ha).1
    have h_ndvd : ¬ (c ∣ a) := by
      intro hd
      have hle := Nat.le_of_dvd (by omega) hd
      omega
    simp [h_ndvd]

/-! ## Section 2: Anti-Triangular Block Matrix `Matrix.fromBlocks 0 U U.transpose B` Exact Inverse (`BM62.2`) -/

/-- Explicit Schur-reflection inverse block matrix
    `Matrix.fromBlocks (-(U_inv.transpose * B * U_inv)) U_inv.transpose U_inv 0` over `ℤ`. -/
def umouAntiTriangularBlockInvInt (k : ℕ)
    (U_inv B : Matrix (Fin k) (Fin k) ℤ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ :=
  Matrix.fromBlocks (-(U_inv.transpose * B * U_inv)) U_inv.transpose U_inv 0

/-- Explicit Schur-reflection inverse block matrix over `ℝ`. -/
def umouAntiTriangularBlockInvReal (k : ℕ)
    (U_inv B : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks (-(U_inv.transpose * B * U_inv)) U_inv.transpose U_inv 0

/-- Theorem BM62.2 (`umou_anti_triangular_block_matrix_exact_two_sided_inverse`):
    **Exact Left and Right Block-Matrix Inverse Identity (`Matrix.fromBlocks 0 U U.transpose B`)**:
    For every dimension `k : ℕ`:
    (1) Over `ℤ`: whenever `U * U_inv = 1` and `U_inv * U = 1`,
        `Matrix.fromBlocks 0 U U.transpose B * umouAntiTriangularBlockInvInt k U_inv B = 1` AND
        `umouAntiTriangularBlockInvInt k U_inv B * Matrix.fromBlocks 0 U U.transpose B = 1`;
    (2) Over `ℝ`: whenever `U * U_inv = 1` and `U_inv * U = 1`,
        `Matrix.fromBlocks 0 U U.transpose B * umouAntiTriangularBlockInvReal k U_inv B = 1` AND
        `umouAntiTriangularBlockInvReal k U_inv B * Matrix.fromBlocks 0 U U.transpose B = 1`. -/
theorem umou_anti_triangular_block_matrix_exact_two_sided_inverse (k : ℕ) :
    (∀ (U U_inv B : Matrix (Fin k) (Fin k) ℤ),
      U * U_inv = 1 → U_inv * U = 1 →
      Matrix.fromBlocks 0 U U.transpose B * umouAntiTriangularBlockInvInt k U_inv B = 1 ∧
      umouAntiTriangularBlockInvInt k U_inv B * Matrix.fromBlocks 0 U U.transpose B = 1) ∧
    (∀ (U U_inv B : Matrix (Fin k) (Fin k) ℝ),
      U * U_inv = 1 → U_inv * U = 1 →
      Matrix.fromBlocks 0 U U.transpose B * umouAntiTriangularBlockInvReal k U_inv B = 1 ∧
      umouAntiTriangularBlockInvReal k U_inv B * Matrix.fromBlocks 0 U U.transpose B = 1) := by
  refine ⟨?_, ?_⟩
  · intro U U_inv B h_right h_left
    have h_tr_right : U.transpose * U_inv.transpose = 1 := by
      rw [← Matrix.transpose_mul, h_left, Matrix.transpose_one]
    have h_tr_left : U_inv.transpose * U.transpose = 1 := by
      rw [← Matrix.transpose_mul, h_right, Matrix.transpose_one]
    unfold umouAntiTriangularBlockInvInt
    constructor
    · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      congr 1
      · simp [h_right]
      · simp
      · rw [mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_tr_right, one_mul, neg_add_cancel]
      · simp [h_tr_right]
    · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      congr 1
      · simp [h_tr_left]
      · rw [neg_mul, Matrix.mul_assoc, h_left, mul_one, neg_add_cancel]
      · simp
      · simp [h_left]
  · intro U U_inv B h_right h_left
    have h_tr_right : U.transpose * U_inv.transpose = 1 := by
      rw [← Matrix.transpose_mul, h_left, Matrix.transpose_one]
    have h_tr_left : U_inv.transpose * U.transpose = 1 := by
      rw [← Matrix.transpose_mul, h_right, Matrix.transpose_one]
    unfold umouAntiTriangularBlockInvReal
    constructor
    · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      congr 1
      · simp [h_right]
      · simp
      · rw [mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_tr_right, one_mul, neg_add_cancel]
      · simp [h_tr_right]
    · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      congr 1
      · simp [h_tr_left]
      · rw [neg_mul, Matrix.mul_assoc, h_left, mul_one, neg_add_cancel]
      · simp
      · simp [h_left]

/-! ## Section 3: Zero-Midpoint-Leakage Half-Space Reflected Laplacian Identity (`BM62.3`) -/

/-- Symmetric half-space reflected Schur–Laplacian kernel `B_{2n}(u, v)` on `[1, n - 1] × [1, n - 1]`:
    `B_{2n}(u, v) = [v ∣ (2n - u)] + [u ∣ (2n - v)]`. -/
def umouReflectedDivisorLaplacian (n u v : ℕ) : ℝ :=
  (if v ∣ (2 * n - u) then (1 : ℝ) else 0) + (if u ∣ (2 * n - v) then (1 : ℝ) else 0)

/-- Exact symmetry `B_{2n}(u, v) = B_{2n}(v, u)`. -/
theorem umouReflectedDivisorLaplacian_symm (n u v : ℕ) :
    umouReflectedDivisorLaplacian n u v = umouReflectedDivisorLaplacian n v u := by
  unfold umouReflectedDivisorLaplacian
  ring

/-- Theorem BM62.3 (`umou_half_space_reflected_von_mangoldt_laplacian_identity`):
    **Zero-Midpoint-Leakage Half-Space Reflected Laplacian Identity**:
    For EVERY `n ≥ 1`:
    `(Finset.Icc 1 (2 * n - 1)).sum (fun x => Λ(x) * Λ(2n - x))`
    `= Λ(n)² + 2 * ∑_{u=1}^{n-1} Λ(u) * log(2n - u) - ∑_{u=1}^{n-1} ∑_{v=1}^{n-1} Λ(u) * B_{2n}(u, v) * Λ(v)`
    (and the LHS also equals `umouFullChebyshevPairSum n` since `Λ(0) = 0`!). -/
theorem umou_half_space_reflected_von_mangoldt_laplacian_identity (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.Icc 1 (2 * n - 1)).sum (fun x =>
        (ArithmeticFunction.vonMangoldt x : ℝ) *
          (ArithmeticFunction.vonMangoldt (2 * n - x) : ℝ)) =
      (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 +
        2 * (Finset.Icc 1 (n - 1)).sum (fun u =>
          (ArithmeticFunction.vonMangoldt u : ℝ) * Real.log ((2 * n - u : ℕ) : ℝ)) -
        (Finset.Icc 1 (n - 1)).sum (fun u =>
          (Finset.Icc 1 (n - 1)).sum (fun v =>
            (ArithmeticFunction.vonMangoldt u : ℝ) *
              umouReflectedDivisorLaplacian n u v *
              (ArithmeticFunction.vonMangoldt v : ℝ)))) ∧
    (umouFullChebyshevPairSum n =
      (Finset.Icc 1 (2 * n - 1)).sum (fun x =>
        (ArithmeticFunction.vonMangoldt x : ℝ) *
          (ArithmeticFunction.vonMangoldt (2 * n - x) : ℝ))) := by
  let Λ : ℕ → ℝ := fun k => (ArithmeticFunction.vonMangoldt k : ℝ)
  have h_half_split :
      (Finset.Icc 1 (2 * n - 1)).sum (fun x => Λ x * Λ (2 * n - x)) =
        (Λ n) ^ 2 + 2 * (Finset.Icc 1 (n - 1)).sum (fun u => Λ u * Λ (2 * n - u)) := by
    have h_part1 :
        Finset.Icc 1 (2 * n - 1) =
          (Finset.Icc 1 (n - 1) ∪ ({n} : Finset ℕ)) ∪ Finset.Icc (n + 1) (2 * n - 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    have h_disj1 : Disjoint (Finset.Icc 1 (n - 1)) ({n} : Finset ℕ) := by
      rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
    have h_disj2 :
        Disjoint (Finset.Icc 1 (n - 1) ∪ ({n} : Finset ℕ)) (Finset.Icc (n + 1) (2 * n - 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hx1 hx2
      omega
    rw [h_part1, Finset.sum_union h_disj2, Finset.sum_union h_disj1, Finset.sum_singleton]
    have h_mid : Λ n * Λ (2 * n - n) = (Λ n) ^ 2 := by
      have hsub : 2 * n - n = n := by omega
      rw [hsub, sq]
    have h_upper :
        (Finset.Icc (n + 1) (2 * n - 1)).sum (fun x => Λ x * Λ (2 * n - x)) =
          (Finset.Icc 1 (n - 1)).sum (fun u => Λ u * Λ (2 * n - u)) := by
      refine Finset.sum_nbij (fun x : ℕ => 2 * n - x) ?_ ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro x1 hx1 x2 hx2 heq
        have h1 := (Finset.mem_Icc.mp hx1).2
        have h2 := (Finset.mem_Icc.mp hx2).2
        dsimp only at heq
        omega
      · intro u hu
        rcases Finset.mem_Icc.mp hu with ⟨h1, h2⟩
        refine ⟨2 * n - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        dsimp only
        omega
      · intro x hx
        have h2 := (Finset.mem_Icc.mp hx).2
        have h_inv : 2 * n - (2 * n - x) = x := by omega
        rw [h_inv, mul_comm]
    rw [h_mid, h_upper]
    ring
  have h_proper_div :
      ∀ u ∈ Finset.Icc 1 (n - 1),
        Real.log ((2 * n - u : ℕ) : ℝ) - Λ (2 * n - u) =
          (Finset.Icc 1 (n - 1)).sum (fun v => if v ∣ (2 * n - u) then Λ v else 0) := by
    intro u hu
    rcases Finset.mem_Icc.mp hu with ⟨hu1, hu_hi⟩
    set m : ℕ := 2 * n - u
    have hm_pos : 2 ≤ m := by dsimp [m]; omega
    have h_vm_sum : m.divisors.sum Λ = Real.log (m : ℝ) :=
      ArithmeticFunction.vonMangoldt_sum
    have h_div_eq :
        m.divisors = insert m ((Finset.Icc 1 (n - 1)).filter (fun v => v ∣ m)) := by
      ext v
      simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hvm, _hm0⟩
        by_cases h_eq : v = m
        · exact Or.inl h_eq
        · right
          rcases hvm with ⟨q, hq_eq⟩
          have hv_pos : 1 ≤ v := by
            rcases Nat.eq_zero_or_pos v with rfl | hp
            · simp at hq_eq; omega
            · exact hp
          have hq_ge2 : 2 ≤ q := by
            by_contra hq1
            have hq01 : q = 0 ∨ q = 1 := by omega
            rcases hq01 with rfl | rfl
            · simp at hq_eq; omega
            · simp at hq_eq; exact h_eq hq_eq.symm
          have hv_lt_n : v ≤ n - 1 := by
            have h2v : 2 * v ≤ m := by
              calc
                2 * v = v * 2 := by ring
                _ ≤ v * q := Nat.mul_le_mul_left v hq_ge2
                _ = m := hq_eq.symm
            dsimp [m] at h2v
            omega
          exact ⟨⟨hv_pos, hv_lt_n⟩, ⟨q, hq_eq⟩⟩
      · rintro (rfl | ⟨⟨_hv1, _hvn⟩, hvm⟩)
        · exact ⟨dvd_refl m, by omega⟩
        · exact ⟨hvm, by omega⟩
    have hm_not_in : m ∉ (Finset.Icc 1 (n - 1)).filter (fun v => v ∣ m) := by
      intro h_in
      have h_hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp h_in).1).2
      dsimp [m] at h_hi
      omega
    rw [h_div_eq, Finset.sum_insert hm_not_in, Finset.sum_filter] at h_vm_sum
    linarith
  have h_bilin :
      (Finset.Icc 1 (n - 1)).sum (fun u =>
        (Finset.Icc 1 (n - 1)).sum (fun v =>
          Λ u * umouReflectedDivisorLaplacian n u v * Λ v)) =
      2 * (Finset.Icc 1 (n - 1)).sum (fun u =>
        Λ u * (Real.log ((2 * n - u : ℕ) : ℝ) - Λ (2 * n - u))) := by
    unfold umouReflectedDivisorLaplacian
    have h_split_sum :
        (Finset.Icc 1 (n - 1)).sum (fun u =>
          (Finset.Icc 1 (n - 1)).sum (fun v =>
            Λ u * ((if v ∣ (2 * n - u) then (1 : ℝ) else 0) +
                   (if u ∣ (2 * n - v) then (1 : ℝ) else 0)) * Λ v)) =
        (Finset.Icc 1 (n - 1)).sum (fun u =>
          (Finset.Icc 1 (n - 1)).sum (fun v =>
            Λ u * (if v ∣ (2 * n - u) then Λ v else 0))) +
        (Finset.Icc 1 (n - 1)).sum (fun u =>
          (Finset.Icc 1 (n - 1)).sum (fun v =>
            Λ v * (if u ∣ (2 * n - v) then Λ u else 0))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _hu
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _hv
      by_cases h1 : v ∣ (2 * n - u) <;> by_cases h2 : u ∣ (2 * n - v) <;> simp [h1, h2] <;> ring
    rw [h_split_sum]
    have h_swap :
        (Finset.Icc 1 (n - 1)).sum (fun u =>
          (Finset.Icc 1 (n - 1)).sum (fun v =>
            Λ v * (if u ∣ (2 * n - v) then Λ u else 0))) =
        (Finset.Icc 1 (n - 1)).sum (fun v =>
          (Finset.Icc 1 (n - 1)).sum (fun u =>
            Λ v * (if u ∣ (2 * n - v) then Λ u else 0))) :=
      Finset.sum_comm
    rw [h_swap]
    have h_one :
        (Finset.Icc 1 (n - 1)).sum (fun u =>
          (Finset.Icc 1 (n - 1)).sum (fun v =>
            Λ u * (if v ∣ (2 * n - u) then Λ v else 0))) =
        (Finset.Icc 1 (n - 1)).sum (fun u =>
          Λ u * (Real.log ((2 * n - u : ℕ) : ℝ) - Λ (2 * n - u))) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [← Finset.mul_sum, ← h_proper_div u hu]
    rw [h_one]
    ring
  have h_lap_eq :
      (Finset.Icc 1 (2 * n - 1)).sum (fun x => Λ x * Λ (2 * n - x)) =
        (Λ n) ^ 2 +
          2 * (Finset.Icc 1 (n - 1)).sum (fun u => Λ u * Real.log ((2 * n - u : ℕ) : ℝ)) -
          (Finset.Icc 1 (n - 1)).sum (fun u =>
            (Finset.Icc 1 (n - 1)).sum (fun v =>
              Λ u * umouReflectedDivisorLaplacian n u v * Λ v)) := by
    rw [h_half_split, h_bilin]
    have h_sub_sum :
        (Finset.Icc 1 (n - 1)).sum (fun u =>
          Λ u * (Real.log ((2 * n - u : ℕ) : ℝ) - Λ (2 * n - u))) =
        (Finset.Icc 1 (n - 1)).sum (fun u => Λ u * Real.log ((2 * n - u : ℕ) : ℝ)) -
          (Finset.Icc 1 (n - 1)).sum (fun u => Λ u * Λ (2 * n - u)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro u _hu
      ring
    rw [h_sub_sum]
    ring
  refine ⟨h_lap_eq, ?_⟩
  unfold umouFullChebyshevPairSum
  have h_rng :
      Finset.range (2 * n + 1) =
        insert 0 (insert (2 * n) (Finset.Icc 1 (2 * n - 1))) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not : 0 ∉ insert (2 * n) (Finset.Icc 1 (2 * n - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have h2n_not : 2 * n ∉ Finset.Icc 1 (2 * n - 1) := by
    rw [Finset.mem_Icc]; omega
  rw [h_rng, Finset.sum_insert h0_not, Finset.sum_insert h2n_not]
  simp

/-! ## Section 4: Odd-Quotient Chamber In-Degree Collapse (`BM62.4`) -/

/-- Odd-prime half-space in-neighbors `{p ∈ [1, n - 1] | Prime p ∧ p % 2 = 1 ∧ q ∣ (2n - p)}` of `q`. -/
def umouOddPrimeChamberInNeighbors (n q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n - 1)).filter (fun p => Nat.Prime p ∧ p % 2 = 1 ∧ q ∣ (2 * n - p))

/-- Theorem BM62.4 (`umou_odd_quotient_chamber_indegree_collapse`):
    **Odd-Quotient Chamber In-Degree Collapse Theorem**:
    For every `n : ℕ` and odd divisor `q : ℕ` with `q % 2 = 1` and `q < n`:
    (1) **General `k`-th Chamber Collapse (`1 ≤ k`)**:
        Whenever `2 * n < (2 * k + 1) * q`, `(umouOddPrimeChamberInNeighbors n q).card ≤ k - 1`;
    (2) **First Chamber Complete Annihilation (`2 * n < 3 * q ∧ q < n`)**:
        `(umouOddPrimeChamberInNeighbors n q).card = 0` (`umouOddPrimeChamberInNeighbors n q = ∅`);
    (3) **Second Chamber Unique-Slot Bound (`2 * n < 5 * q ∧ q < n`)**:
        `(umouOddPrimeChamberInNeighbors n q).card ≤ 1`. -/
theorem umou_odd_quotient_chamber_indegree_collapse
    (n q : ℕ) (hq_odd : q % 2 = 1) (hq_lt_n : q < n) :
    (∀ k : ℕ, 1 ≤ k → 2 * n < (2 * k + 1) * q →
      (umouOddPrimeChamberInNeighbors n q).card ≤ k - 1) ∧
    (2 * n < 3 * q →
      (umouOddPrimeChamberInNeighbors n q).card = 0 ∧
      umouOddPrimeChamberInNeighbors n q = ∅) ∧
    (2 * n < 5 * q →
      (umouOddPrimeChamberInNeighbors n q).card ≤ 1) := by
  have h_kth :
      ∀ k : ℕ, 1 ≤ k → 2 * n < (2 * k + 1) * q →
        (umouOddPrimeChamberInNeighbors n q).card ≤ k - 1 := by
    intro k _hk1 h_cham
    set S := umouOddPrimeChamberInNeighbors n q
    let idx : ℕ → ℕ := fun p => ((2 * n - p) / q - 1) / 2
    have h_quot_prop :
        ∀ p ∈ S,
          ((2 * n - p) / q) * q = 2 * n - p ∧
          3 ≤ (2 * n - p) / q ∧
          ((2 * n - p) / q) % 2 = 1 ∧
          (2 * n - p) / q ≤ 2 * k - 1 := by
      intro p hp
      unfold S umouOddPrimeChamberInNeighbors at hp
      rcases Finset.mem_filter.mp hp with ⟨hp_icc, _hp_pr, hp_odd, hq_dvd⟩
      rcases Finset.mem_Icc.mp hp_icc with ⟨hp1, hp_hi⟩
      set m : ℕ := (2 * n - p) / q
      have hmq : m * q = 2 * n - p := Nat.div_mul_cancel hq_dvd
      have hm_odd : m % 2 = 1 := by
        by_contra h_ev
        have hm2 : m % 2 = 0 := by omega
        have h_prod_ev : (m * q) % 2 = 0 := by
          rw [Nat.mul_mod, hm2, zero_mul, Nat.zero_mod]
        rw [hmq] at h_prod_ev
        omega
      have hm_gt1 : 1 < m := by
        by_contra hm_le1
        have hm_le_q : m * q ≤ 1 * q := Nat.mul_le_mul_right q (by omega)
        rw [hmq, one_mul] at hm_le_q
        omega
      have hm_ge3 : 3 ≤ m := by omega
      have hm_lt : m < 2 * k + 1 := by
        by_contra h_ge
        have h1 : (2 * k + 1) * q ≤ m * q := Nat.mul_le_mul_right q (by omega)
        rw [hmq] at h1
        omega
      exact ⟨hmq, hm_ge3, hm_odd, by omega⟩
    have h_inj : Set.InjOn idx ↑S := by
      intro p1 hp1 p2 hp2 heq
      rcases h_quot_prop p1 hp1 with ⟨hm1, h1_ge3, h1_odd, _⟩
      rcases h_quot_prop p2 hp2 with ⟨hm2, h2_ge3, h2_odd, _⟩
      have hp1_le : p1 ≤ 2 * n := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2; omega
      have hp2_le : p2 ≤ 2 * n := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).2; omega
      dsimp [idx] at heq
      have hq_eq : (2 * n - p1) / q = (2 * n - p2) / q := by omega
      have h_sub_eq : 2 * n - p1 = 2 * n - p2 := by
        rw [← hm1, ← hm2, hq_eq]
      omega
    have h_img : S.image idx ⊆ Finset.Icc 1 (k - 1) := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
      rcases h_quot_prop p hp with ⟨_, hm_ge3, hm_odd, hm_hi⟩
      dsimp [idx]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.card_image_of_injOn h_inj]
    have hc := Finset.card_le_card h_img
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact hc
  refine ⟨h_kth, ?_, ?_⟩
  · intro h3
    have hc0 : (umouOddPrimeChamberInNeighbors n q).card ≤ 0 :=
      h_kth 1 (by omega) (by simpa using h3)
    have h_eq0 : (umouOddPrimeChamberInNeighbors n q).card = 0 := Nat.eq_zero_of_le_zero hc0
    exact ⟨h_eq0, Finset.card_eq_zero.mp h_eq0⟩
  · intro h5
    exact h_kth 2 (by omega) (by simpa using h5)

/-! ## Section 5: Mod-4 Two-Square Empty-Set Obstruction & `Nat.sum_four_squares` Quaternion Repair (`BM62.5`) -/

/-- Bounded computable two-square fiber `{(a, b) ∈ [0, m]² | a² + b² = m}`. -/
def umouTwoSquareFiber (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
    (fun ab => ab.1 ^ 2 + ab.2 ^ 2 = m)

/-- Bounded computable Lipschitz-quaternion four-square fiber
    `{(a, b, c, d) ∈ [0, m]⁴ | a² + b² + c² + d² = m}`. -/
def umouFourSquareFiber (m : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ
    ((Finset.range (m + 1)) ×ˢ
      ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))))).filter
    (fun q => q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = m)

/-- Theorem BM62.5 (`umou_mod4_two_square_obstruction_and_four_square_prime_surjectivity`):
    **Mod-4 Two-Square Empty-Set Obstruction & Quaternion Four-Square Prime Surjectivity Repair**:
    (1) **Mod-4 Empty-Set Obstruction**: For EVERY integer (in particular every prime!) `m` with
        `m % 4 = 3`, `umouTwoSquareFiber m = ∅` and `∀ a b : ℕ, a ^ 2 + b ^ 2 ≠ m`;
    (2) **Lagrange / Hurwitz Four-Square Surjectivity Across ALL Primes**:
        For EVERY `m : ℕ` (and in particular **EVERY** prime `p`, including all `p ≡ 3 (mod 4)`!),
        `(umouFourSquareFiber m).Nonempty`;
    (3) **Exact Quaternion Reformulation of `UmouStrongGoldbachAt n`**:
        `UmouStrongGoldbachAt n` holds iff there exist two prime-normed integer quaternion 4-tuples
        `(a₁, b₁, c₁, d₁)` and `(a₂, b₂, c₂, d₂)` such that
        `Nat.Prime (a₁² + b₁² + c₁² + d₁²)`, `Nat.Prime (a₂² + b₂² + c₂² + d₂²)`, and
        `(a₁² + b₁² + c₁² + d₁²) + (a₂² + b₂² + c₂² + d₂²) = 2 * n`! -/
theorem umou_mod4_two_square_obstruction_and_four_square_prime_surjectivity :
    (∀ m : ℕ, m % 4 = 3 →
      umouTwoSquareFiber m = ∅ ∧ ∀ a b : ℕ, a ^ 2 + b ^ 2 ≠ m) ∧
    (∀ m : ℕ, (umouFourSquareFiber m).Nonempty) ∧
    (∀ p : ℕ, Nat.Prime p → (umouFourSquareFiber p).Nonempty) ∧
    (∀ n : ℕ,
      UmouStrongGoldbachAt n ↔
        ∃ a1 b1 c1 d1 a2 b2 c2 d2 : ℕ,
          Nat.Prime (a1 ^ 2 + b1 ^ 2 + c1 ^ 2 + d1 ^ 2) ∧
          Nat.Prime (a2 ^ 2 + b2 ^ 2 + c2 ^ 2 + d2 ^ 2) ∧
          (a1 ^ 2 + b1 ^ 2 + c1 ^ 2 + d1 ^ 2) +
            (a2 ^ 2 + b2 ^ 2 + c2 ^ 2 + d2 ^ 2) = 2 * n) := by
  have h_sq_mod4 : ∀ x : ℕ, (x ^ 2) % 4 = 0 ∨ (x ^ 2) % 4 = 1 := by
    intro x
    have h_div := Nat.mod_add_div x 4
    have hr : x % 4 < 4 := Nat.mod_lt x (by norm_num)
    have hx_eq : x = (x % 4) + 4 * (x / 4) := h_div.symm
    have h_sq_eq : (x ^ 2) % 4 = ((x % 4) ^ 2) % 4 := by
      conv_lhs => rw [hx_eq]
      have he :
          ((x % 4) + 4 * (x / 4)) ^ 2 =
            (x % 4) ^ 2 + 4 * (2 * (x % 4) * (x / 4) + 4 * (x / 4) ^ 2) := by ring
      rw [he, Nat.add_mul_mod_self_left]
    rw [h_sq_eq]
    have hr_cases : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hr_cases with h | h | h | h <;> rw [h] <;> decide
  have h_no_two_sq : ∀ m : ℕ, m % 4 = 3 → ∀ a b : ℕ, a ^ 2 + b ^ 2 ≠ m := by
    intro m hm3 a b heq
    have ha := h_sq_mod4 a
    have hb := h_sq_mod4 b
    have h_sum_mod : (a ^ 2 + b ^ 2) % 4 = ((a ^ 2) % 4 + (b ^ 2) % 4) % 4 := Nat.add_mod _ _ 4
    rw [heq] at h_sum_mod
    rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1 <;> omega
  have h_four_nonemp : ∀ m : ℕ, (umouFourSquareFiber m).Nonempty := by
    intro m
    obtain ⟨a, b, c, d, h_eq⟩ := Nat.sum_four_squares m
    have h_le : a ≤ m ∧ b ≤ m ∧ c ≤ m ∧ d ≤ m := by
      have ha : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
      have hb : b ≤ b ^ 2 := Nat.le_self_pow (by norm_num) b
      have hc : c ≤ c ^ 2 := Nat.le_self_pow (by norm_num) c
      have hd : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
      omega
    refine ⟨(a, b, c, d), ?_⟩
    unfold umouFourSquareFiber
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, h_eq⟩
  refine ⟨?_, h_four_nonemp, fun p _ => h_four_nonemp p, ?_⟩
  · intro m hm3
    refine ⟨?_, h_no_two_sq m hm3⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ab hab
    exact h_no_two_sq m hm3 ab.1 ab.2 (Finset.mem_filter.mp hab).2
  · intro n
    unfold UmouStrongGoldbachAt
    constructor
    · rintro ⟨p1, p2, hp1, hp2, hsum⟩
      obtain ⟨a1, b1, c1, d1, h1⟩ := Nat.sum_four_squares p1
      obtain ⟨a2, b2, c2, d2, h2⟩ := Nat.sum_four_squares p2
      refine ⟨a1, b1, c1, d1, a2, b2, c2, d2, ?_, ?_, ?_⟩
      · rwa [h1]
      · rwa [h2]
      · omega
    · rintro ⟨a1, b1, c1, d1, a2, b2, c2, d2, hp1, hp2, hsum⟩
      exact ⟨a1 ^ 2 + b1 ^ 2 + c1 ^ 2 + d1 ^ 2,
             a2 ^ 2 + b2 ^ 2 + c2 ^ 2 + d2 ^ 2, hp1, hp2, hsum⟩

end Goldbach.UmouUnimodularShiftedDivisorSchurLaplacianAndChamberCollapse
