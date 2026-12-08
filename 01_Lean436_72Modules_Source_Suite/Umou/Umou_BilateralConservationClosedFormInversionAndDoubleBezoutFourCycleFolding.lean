module

public import Umou.Umou_QuarterCircleHardAnnihilationAndHyperbolicRankOneOrthogonalSpectrum

@[expose] public section

set_option autoImplicit false

namespace Goldbach.UmouBilateralConservationClosedFormInversionAndDoubleBezoutFourCycleFolding

open Goldbach.UmouQuarterCircleHardAnnihilationAndHyperbolicRankOneOrthogonalSpectrum

/-!
# Module 72: Bilateral Conservation Closed-Form `4 × 4` Linear Inversion, Reflection Pigeonhole Half-Density & Farkas Trilemma Gates, Double-Bézout Fixed-Modulus Four-Cycle Phase Folding, Compact-Core Zero-Collision Frequency Rigidity, and Cauchy Interlacing Principal-Submatrix Zero-Prime Norm Reduction (`Umou/Umou_BilateralConservationClosedFormInversionAndDoubleBezoutFourCycleFolding.lean`)

This 72nd formal mathematical module extends the 71-module HD-AGSMA Lean 4.36.0 formalization
suite (`autoImplicit = false`, zero `sorry`, zero `admit`, zero custom `axiom/constant/opaque`,
zero `native_decide`, zero `Lean.ofReduceBool`, zero abstract `Type*` index sets, zero vacuous
`True -> ...` guards), preserving 100% mathematical honesty (Strong Goldbach is never claimed to
be unconditionally proved).

Five unconditional kernel theorem families (`BM72.1`–`BM72.5`) are proved from first principles:

1. **`BM72.1` (`umou_bilateral_conservation_closed_form_four_by_four_inversion`)**:
   - Exact `4 × 4` closed-form linear inversion over `ℝ` and `ℤ` recovering `(N_{1,1}, N_{1,2}, N_{2,1}, N_{2,2})`
     from total mass `S_tot`, left/right marginals `S_P^L, S_P^R`, restricted Liouville-Chowla trace `C_Chowla`,
     and reflection even energy `E_+ := N_{1,1} + (N_{1,2} + N_{2,1}) / 4`;
   - Symmetric specialization (`S_P^L = S_P^R = S_P`), parity-bias invariant `N_{2,2} - N_{1,1} = S_tot - 2 S_P`,
     and counterexample red-line clearance identity `C_Chowla - (S_tot - 4 S_P) = 4 N_{1,1}`;
   - Concrete `Finset ℕ` instantiation on any reflection-closed finite set `S` (`∀ x ∈ S, x ≤ 2 * n ∧ 2 * n - x ∈ S`)
     and subset `P ⊆ S`.
2. **`BM72.2` (`umou_reflection_pigeonhole_half_density_and_farkas_trilemma_gates`)**:
   - Reflection pigeonhole half-density lower bound `2 * P.card ≤ S.card + N_{1,1}` (`S.card < 2 * P.card → 1 ≤ N_{1,1}`)
     and rational asymptotic pigeonhole surplus `2(1 + L) - (1 + L)^2 = 1 - L^2 > 5194 / 10000 > 1 / 2` for
     `0 < L < 6932 / 10000`;
   - Farkas trilemma closure gates (Gates I, II, III each force `0 < N_{1,1}`, with Gate II & Gate III necessary
     and sufficient) and the explicit Farkas extreme counterexample vertex `(0, S_P, S_tot - 2 S_P) ∈ ℝ_{≥ 0}^3`
     whenever `0 ≤ S_P ∧ 2 S_P ≤ S_tot`.
3. **`BM72.3` (`umou_double_bezout_fixed_modulus_four_cycle_folding`)**:
   - Divisibility elimination `(p : ℤ) ∣ ((u_{2,p} - v_{4,p}) - (p_4 - p_2) * w_{24,p})` for pairwise coprime
     moduli `p` and `Q_{2,4} = p_2 * p_4`;
   - Double-Bézout fixed-modulus folding integer-difference theorem eliminating variable prime `p` from the
     modular denominator into fixed composite modulus `Q_{2,4} = p_2 * p_4`, with exact `2π` cosine/sine invariance.
4. **`BM72.4` (`umou_compact_core_four_cycle_zero_collision_frequency_rigidity`)**:
   - On the compact core `((2n)^{1/3}, (2n)^{1/2}]`, proves `p_1 < p_2 * p_4`, `p_3 < p_2 * p_4`,
     `Nat.Coprime (|(p_4 : ℤ) - (p_2 : ℤ)|) (p_2 * p_4)`, and unconditional non-degeneracy of the four-cycle
     modular frequency `¬ ((p_2 * p_4 : ℤ) ∣ ((p_4 : ℤ) - (p_2 : ℤ)) * (inv1 - inv3))`.
5. **`BM72.5` (`umou_cauchy_interlacing_principal_submatrix_zero_prime_norm_reduction`)**:
   - Zero-padded isometric vector embedding `Fin M ↪ Fin N`, exact bilinear-form preservation, zero-loss
     inheritance of ambient all-integer operator norm bounds `σ ≥ 0` onto prime-core principal submatrices,
     and principal-submatrix Frobenius energy monotonicity.
-/

/-! ## Section 1: Bilateral Conservation Closed-Form `4 × 4` Linear Inversion (`BM72.1`) -/

/-- `(1, 1)` reflection contingency cell `{x ∈ S : x ∈ P ∧ 2n - x ∈ P}` on concrete `Finset ℕ`. -/
def umouReflCell11 (n : ℕ) (S P : Finset ℕ) : Finset ℕ :=
  S.filter (fun x => x ∈ P ∧ 2 * n - x ∈ P)

/-- `(1, 2)` reflection contingency cell `{x ∈ S : x ∈ P ∧ 2n - x ∉ P}` on concrete `Finset ℕ`. -/
def umouReflCell12 (n : ℕ) (S P : Finset ℕ) : Finset ℕ :=
  S.filter (fun x => x ∈ P ∧ 2 * n - x ∉ P)

/-- `(2, 1)` reflection contingency cell `{x ∈ S : x ∉ P ∧ 2n - x ∈ P}` on concrete `Finset ℕ`. -/
def umouReflCell21 (n : ℕ) (S P : Finset ℕ) : Finset ℕ :=
  S.filter (fun x => x ∉ P ∧ 2 * n - x ∈ P)

/-- `(2, 2)` reflection contingency cell `{x ∈ S : x ∉ P ∧ 2n - x ∉ P}` on concrete `Finset ℕ`. -/
def umouReflCell22 (n : ℕ) (S P : Finset ℕ) : Finset ℕ :=
  S.filter (fun x => x ∉ P ∧ 2 * n - x ∉ P)

/-- Left reflection marginal `{x ∈ S : x ∈ P}`. -/
def umouReflLeftMarginal (S P : Finset ℕ) : Finset ℕ :=
  S.filter (fun x => x ∈ P)

/-- Right reflection marginal `{x ∈ S : 2n - x ∈ P}`. -/
def umouReflRightMarginal (n : ℕ) (S P : Finset ℕ) : Finset ℕ :=
  S.filter (fun x => 2 * n - x ∈ P)

/-- Elementary `Finset` dichotomy cardinality split `(T.filter q).card + (T.filter (¬ q ·)).card = T.card`. -/
lemma umou_finset_card_filter_split (T : Finset ℕ) (q : ℕ → Prop) [DecidablePred q] :
    (T.filter q).card + (T.filter (fun x => ¬ q x)).card = T.card := by
  have h_disj : Disjoint (T.filter q) (T.filter (fun x => ¬ q x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have h_union : (T.filter q) ∪ (T.filter (fun x => ¬ q x)) = T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases hq : q x
      · exact Or.inl ⟨hx, hq⟩
      · exact Or.inr ⟨hx, hq⟩
  rw [← Finset.card_union_of_disjoint h_disj, h_union]

/-- Exact 4-cell partition and left/right marginal decomposition on arbitrary `S P : Finset ℕ`. -/
lemma umou_refl_cells_card_decomposition (n : ℕ) (S P : Finset ℕ) :
    (umouReflLeftMarginal S P).card =
      (umouReflCell11 n S P).card + (umouReflCell12 n S P).card ∧
    (umouReflRightMarginal n S P).card =
      (umouReflCell11 n S P).card + (umouReflCell21 n S P).card ∧
    S.card =
      (umouReflCell11 n S P).card + (umouReflCell12 n S P).card +
      (umouReflCell21 n S P).card + (umouReflCell22 n S P).card := by
  have hL :
      (umouReflLeftMarginal S P).card =
        (umouReflCell11 n S P).card + (umouReflCell12 n S P).card := by
    have h_sp := umou_finset_card_filter_split (umouReflLeftMarginal S P) (fun x => 2 * n - x ∈ P)
    have h11 :
        (umouReflLeftMarginal S P).filter (fun x => 2 * n - x ∈ P) = umouReflCell11 n S P := by
      ext x; simp [umouReflLeftMarginal, umouReflCell11, and_assoc]
    have h12 :
        (umouReflLeftMarginal S P).filter (fun x => ¬ (2 * n - x ∈ P)) = umouReflCell12 n S P := by
      ext x; simp [umouReflLeftMarginal, umouReflCell12, and_assoc]
    rw [h11, h12] at h_sp
    exact h_sp.symm
  have hL_comp :
      (S.filter (fun x => x ∉ P)).card =
        (umouReflCell21 n S P).card + (umouReflCell22 n S P).card := by
    have h_sp := umou_finset_card_filter_split (S.filter (fun x => x ∉ P)) (fun x => 2 * n - x ∈ P)
    have h21 :
        (S.filter (fun x => x ∉ P)).filter (fun x => 2 * n - x ∈ P) = umouReflCell21 n S P := by
      ext x; simp [umouReflCell21, and_assoc]
    have h22 :
        (S.filter (fun x => x ∉ P)).filter (fun x => ¬ (2 * n - x ∈ P)) = umouReflCell22 n S P := by
      ext x; simp [umouReflCell22, and_assoc]
    rw [h21, h22] at h_sp
    exact h_sp.symm
  have hR :
      (umouReflRightMarginal n S P).card =
        (umouReflCell11 n S P).card + (umouReflCell21 n S P).card := by
    have h_sp := umou_finset_card_filter_split (umouReflRightMarginal n S P) (fun x => x ∈ P)
    have h11 :
        (umouReflRightMarginal n S P).filter (fun x => x ∈ P) = umouReflCell11 n S P := by
      ext x
      simp only [Finset.mem_filter, umouReflRightMarginal, umouReflCell11]
      tauto
    have h21 :
        (umouReflRightMarginal n S P).filter (fun x => ¬ (x ∈ P)) = umouReflCell21 n S P := by
      ext x
      simp only [Finset.mem_filter, umouReflRightMarginal, umouReflCell21]
      tauto
    rw [h11, h21] at h_sp
    exact h_sp.symm
  have hS_tot :
      S.card =
        (umouReflCell11 n S P).card + (umouReflCell12 n S P).card +
        (umouReflCell21 n S P).card + (umouReflCell22 n S P).card := by
    have h_top := umou_finset_card_filter_split S (fun x => x ∈ P)
    change (umouReflLeftMarginal S P).card + (S.filter (fun x => x ∉ P)).card = S.card at h_top
    omega
  exact ⟨hL, hR, hS_tot⟩

/-- Under reflection closure `∀ x ∈ S, x ≤ 2n ∧ 2n - x ∈ S`, left and right marginals have equal cardinality,
    and equal `P.card` whenever `P ⊆ S`. -/
lemma umou_refl_marginals_eq_of_closed (n : ℕ) (S P : Finset ℕ)
    (hS : ∀ x ∈ S, x ≤ 2 * n ∧ 2 * n - x ∈ S) :
    (umouReflRightMarginal n S P).card = (umouReflLeftMarginal S P).card ∧
    (P ⊆ S → (umouReflLeftMarginal S P).card = P.card) := by
  have h_img :
      (umouReflRightMarginal n S P).image (fun x => 2 * n - x) = umouReflLeftMarginal S P := by
    ext y
    simp only [Finset.mem_image, umouReflRightMarginal, umouReflLeftMarginal, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hxS, hxP⟩, rfl⟩
      exact ⟨(hS x hxS).2, hxP⟩
    · rintro ⟨hyS, hyP⟩
      obtain ⟨hy_le, h_sub_mem⟩ := hS y hyS
      refine ⟨2 * n - y, ⟨h_sub_mem, ?_⟩, by omega⟩
      have h_inv : 2 * n - (2 * n - y) = y := by omega
      rw [h_inv]
      exact hyP
  have h_inj : Set.InjOn (fun x => 2 * n - x) (umouReflRightMarginal n S P : Set ℕ) := by
    intro x1 hx1 x2 hx2 h_eq
    have hx1S : x1 ∈ S := (Finset.mem_filter.mp hx1).1
    have hx2S : x2 ∈ S := (Finset.mem_filter.mp hx2).1
    have h1_le : x1 ≤ 2 * n := (hS x1 hx1S).1
    have h2_le : x2 ≤ 2 * n := (hS x2 hx2S).1
    dsimp only at h_eq
    omega
  have h_card_eq : (umouReflRightMarginal n S P).card = (umouReflLeftMarginal S P).card := by
    rw [← h_img, Finset.card_image_of_injOn h_inj]
  have h_sub : P ⊆ S → (umouReflLeftMarginal S P).card = P.card := by
    intro hPS
    have h_eqP : umouReflLeftMarginal S P = P := by
      ext x
      simp only [umouReflLeftMarginal, Finset.mem_filter]
      exact ⟨fun h => h.2, fun hxP => ⟨hPS hxP, hxP⟩⟩
    rw [h_eqP]
  exact ⟨h_card_eq, h_sub⟩

/-- **`BM72.1` (`umou_bilateral_conservation_closed_form_four_by_four_inversion`)**:
    1. **General Asymmetric `4 × 4` Closed-Form Linear Inversion (`ℝ` and `ℤ`)**:
       For any `(N11, N12, N21, N22)`, setting `S_tot := N11 + N12 + N21 + N22`,
       `S_PL := N11 + N12`, `S_PR := N11 + N21`, `C_Chowla := N11 - N12 - N21 + N22`,
       and `E_plus := N11 + (N12 + N21) / 4`:
       - `N11 = (C_Chowla + 2 * S_PL + 2 * S_PR - S_tot) / 4 = 2 * E_plus - (S_PL + S_PR) / 2`,
       - `N12 = (S_tot + 2 * S_PL - 2 * S_PR - C_Chowla) / 4`,
       - `N21 = (S_tot - 2 * S_PL + 2 * S_PR - C_Chowla) / 4`,
       - `N22 = (C_Chowla + 3 * S_tot - 2 * S_PL - 2 * S_PR) / 4`
       (and exact `4 * N_{i,j}` polynomial formulas over `ℤ`);
    2. **Symmetric Specialization (`N12 = N21`, so `S_PL = S_PR = S_P`)**:
       - `N11 = (C_Chowla + 4 * S_P - S_tot) / 4 = 2 * E_plus - S_P`,
       - Parity-bias invariant `N22 - N11 = S_tot - 2 * S_P`,
       - Counterexample red-line clearance identity `C_Chowla - (S_tot - 4 * S_P) = 4 * N11`;
    3. **Concrete `Finset ℕ` Instantiation**:
       For any reflection-closed `S : Finset ℕ` (`∀ x ∈ S, x ≤ 2 * n ∧ 2 * n - x ∈ S`) and subset `P ⊆ S`,
       `(umouReflCell12 n S P).card = (umouReflCell21 n S P).card`, `S.card = N11 + 2 * N12 + N22`,
       `P.card = N11 + N12`, and `4 * (N11 : ℝ) = C_Chowla + 4 * (P.card : ℝ) - (S.card : ℝ)`. -/
theorem umou_bilateral_conservation_closed_form_four_by_four_inversion :
    (∀ (N11 N12 N21 N22 : ℝ),
      let S_tot : ℝ := N11 + N12 + N21 + N22
      let S_PL : ℝ := N11 + N12
      let S_PR : ℝ := N11 + N21
      let C_Chowla : ℝ := N11 - N12 - N21 + N22
      let E_plus : ℝ := N11 + (N12 + N21) / 4
      N11 = (C_Chowla + 2 * S_PL + 2 * S_PR - S_tot) / 4 ∧
      N11 = 2 * E_plus - (S_PL + S_PR) / 2 ∧
      N12 = (S_tot + 2 * S_PL - 2 * S_PR - C_Chowla) / 4 ∧
      N21 = (S_tot - 2 * S_PL + 2 * S_PR - C_Chowla) / 4 ∧
      N22 = (C_Chowla + 3 * S_tot - 2 * S_PL - 2 * S_PR) / 4) ∧
    (∀ (N11 N12 N21 N22 : ℤ),
      let S_tot : ℤ := N11 + N12 + N21 + N22
      let S_PL : ℤ := N11 + N12
      let S_PR : ℤ := N11 + N21
      let C_Chowla : ℤ := N11 - N12 - N21 + N22
      4 * N11 = C_Chowla + 2 * S_PL + 2 * S_PR - S_tot ∧
      4 * N12 = S_tot + 2 * S_PL - 2 * S_PR - C_Chowla ∧
      4 * N21 = S_tot - 2 * S_PL + 2 * S_PR - C_Chowla ∧
      4 * N22 = C_Chowla + 3 * S_tot - 2 * S_PL - 2 * S_PR) ∧
    (∀ (N11 N12 N22 : ℝ),
      let S_tot : ℝ := N11 + 2 * N12 + N22
      let S_P : ℝ := N11 + N12
      let C_Chowla : ℝ := N11 - 2 * N12 + N22
      let E_plus : ℝ := N11 + N12 / 2
      N11 = (C_Chowla + 4 * S_P - S_tot) / 4 ∧
      N11 = 2 * E_plus - S_P ∧
      N22 - N11 = S_tot - 2 * S_P ∧
      C_Chowla - (S_tot - 4 * S_P) = 4 * N11) ∧
    (∀ (n : ℕ) (S P : Finset ℕ),
      (∀ x ∈ S, x ≤ 2 * n ∧ 2 * n - x ∈ S) →
      P ⊆ S →
      (umouReflCell12 n S P).card = (umouReflCell21 n S P).card ∧
      P.card = (umouReflCell11 n S P).card + (umouReflCell12 n S P).card ∧
      S.card =
        (umouReflCell11 n S P).card + 2 * (umouReflCell12 n S P).card + (umouReflCell22 n S P).card ∧
      4 * ((umouReflCell11 n S P).card : ℝ) =
        (((umouReflCell11 n S P).card : ℝ) - 2 * ((umouReflCell12 n S P).card : ℝ) +
          ((umouReflCell22 n S P).card : ℝ)) +
          4 * (P.card : ℝ) - (S.card : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N11 N12 N21 N22
    dsimp only
    refine ⟨by ring, by ring, by ring, by ring, by ring⟩
  · intro N11 N12 N21 N22
    dsimp only
    refine ⟨by ring, by ring, by ring, by ring⟩
  · intro N11 N12 N22
    dsimp only
    refine ⟨by ring, by ring, by ring, by ring⟩
  · intro n S P hS hPS
    obtain ⟨hL, hR, hStot⟩ := umou_refl_cells_card_decomposition n S P
    obtain ⟨hRL_eq, hLP_fn⟩ := umou_refl_marginals_eq_of_closed n S P hS
    have hLP : (umouReflLeftMarginal S P).card = P.card := hLP_fn hPS
    have h12_21 : (umouReflCell12 n S P).card = (umouReflCell21 n S P).card := by omega
    have hP_card : P.card = (umouReflCell11 n S P).card + (umouReflCell12 n S P).card := by omega
    have hS_card :
        S.card =
          (umouReflCell11 n S P).card + 2 * (umouReflCell12 n S P).card +
            (umouReflCell22 n S P).card := by omega
    have h_inv_real :
        4 * ((umouReflCell11 n S P).card : ℝ) =
          (((umouReflCell11 n S P).card : ℝ) - 2 * ((umouReflCell12 n S P).card : ℝ) +
            ((umouReflCell22 n S P).card : ℝ)) +
            4 * (P.card : ℝ) - (S.card : ℝ) := by
      rw [hP_card, hS_card]
      push_cast
      ring
    exact ⟨h12_21, hP_card, hS_card, h_inv_real⟩

/-! ## Section 2: Reflection Pigeonhole Half-Density & Farkas Trilemma Gates (`BM72.2`) -/

/-- **`BM72.2` (`umou_reflection_pigeonhole_half_density_and_farkas_trilemma_gates`)**:
    1. **Reflection Pigeonhole Half-Density Lower Bound & Rational Surplus**:
       - On any reflection-closed `S : Finset ℕ` (`∀ x ∈ S, x ≤ 2 * n ∧ 2 * n - x ∈ S`) and `P ⊆ S`,
         `2 * P.card ≤ S.card + (umouReflCell11 n S P).card`, and hence
         `S.card < 2 * P.card → 1 ≤ (umouReflCell11 n S P).card`;
       - For every `L : ℝ` with `0 < L ∧ L < 6932 / 10000`,
         `2 * (1 + L) - (1 + L) ^ 2 = 1 - L ^ 2`, `(5194 / 10000 : ℝ) < 1 - L ^ 2`, and `(1 / 2 : ℝ) < 5194 / 10000`;
    2. **Farkas Trilemma Closure Gates**:
       For every nonnegative triple `(N11, N12, N22) ∈ ℝ_{≥ 0}^3` with
       `S_tot := N11 + 2 * N12 + N22`, `S_P := N11 + N12`, `C_Chowla := N11 - 2 * N12 + N22`:
       - **Gate I**: `S_tot < 2 * S_P → 0 < N11`,
       - **Gate II**: `(S_tot < 2 * S_P + N22 ↔ N12 < S_P) ∧ (S_tot < 2 * S_P + N22 ↔ 0 < N11)`,
       - **Gate III**: `S_tot - 4 * S_P < C_Chowla ↔ 0 < N11`;
    3. **Converse Farkas Extreme Counterexample Vertex**:
       Whenever `0 ≤ S_P ∧ 2 * S_P ≤ S_tot`, the explicit nonnegative triple
       `(N11, N12, N22) := (0, S_P, S_tot - 2 * S_P)` satisfies `0 ≤ N11, 0 ≤ N12, 0 ≤ N22`,
       realizes `(S_tot, S_P)`, and attains `N11 = 0` with `C_Chowla = S_tot - 4 * S_P`. -/
theorem umou_reflection_pigeonhole_half_density_and_farkas_trilemma_gates :
    ((∀ (n : ℕ) (S P : Finset ℕ),
        (∀ x ∈ S, x ≤ 2 * n ∧ 2 * n - x ∈ S) →
        P ⊆ S →
        2 * P.card ≤ S.card + (umouReflCell11 n S P).card ∧
        (S.card < 2 * P.card → 1 ≤ (umouReflCell11 n S P).card)) ∧
     (∀ L : ℝ, 0 < L → L < 6932 / 10000 →
        2 * (1 + L) - (1 + L) ^ 2 = 1 - L ^ 2 ∧
        (5194 / 10000 : ℝ) < 1 - L ^ 2 ∧
        (1 / 2 : ℝ) < 5194 / 10000)) ∧
    (∀ (N11 N12 N22 : ℝ),
      0 ≤ N11 → 0 ≤ N12 → 0 ≤ N22 →
      let S_tot : ℝ := N11 + 2 * N12 + N22
      let S_P : ℝ := N11 + N12
      let C_Chowla : ℝ := N11 - 2 * N12 + N22
      (S_tot < 2 * S_P → 0 < N11) ∧
      ((S_tot < 2 * S_P + N22 ↔ N12 < S_P) ∧ (S_tot < 2 * S_P + N22 ↔ 0 < N11)) ∧
      (S_tot - 4 * S_P < C_Chowla ↔ 0 < N11)) ∧
    (∀ (S_tot S_P : ℝ),
      0 ≤ S_P → 2 * S_P ≤ S_tot →
      let N11 : ℝ := 0
      let N12 : ℝ := S_P
      let N22 : ℝ := S_tot - 2 * S_P
      0 ≤ N11 ∧ 0 ≤ N12 ∧ 0 ≤ N22 ∧
      N11 + 2 * N12 + N22 = S_tot ∧
      N11 + N12 = S_P ∧
      N11 = 0 ∧
      N11 - 2 * N12 + N22 = S_tot - 4 * S_P) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro n S P hS hPS
    obtain ⟨_, hP_card, hS_card, _⟩ :=
      umou_bilateral_conservation_closed_form_four_by_four_inversion.2.2.2 n S P hS hPS
    exact ⟨by omega, fun h_lt => by omega⟩
  · intro L hL_pos hL_hi
    refine ⟨by ring, by nlinarith, by norm_num⟩
  · intro N11 N12 N22 h11 h12 h22
    dsimp only
    refine ⟨fun hI => by linarith, ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · intro S_tot S_P hSP_nn h2SP_le
    dsimp only
    refine ⟨le_rfl, hSP_nn, by linarith, by ring, by ring, rfl, by ring⟩

/-! ## Section 3: Double-Bézout Fixed-Modulus Four-Cycle Folding (`BM72.3`) -/

/-- Fixed-modulus `Q_{2,4} = p_2 * p_4` folded phase after eliminating variable prime `p`
    from the modular denominator:
    `Θ_fold(n, h, p, p_2, p_4, w_{p,24}) :=
      - (2 * n * h) * (((p_4 - p_2) * w_{p,24}) / (p_2 * p_4)) + (n * h) * (p_4 - p_2) / (p_2 * p_4 * p)`. -/
noncomputable def umouFoldedFixedModulusFourCyclePhase
    (n h : ℤ) (p p2 p4 : ℕ) (w_p24 : ℤ) : ℝ :=
  - ((2 * n * h : ℤ) : ℝ) * (((((p4 : ℤ) - (p2 : ℤ)) * w_p24 : ℤ) : ℝ) / ((p2 * p4 : ℕ) : ℝ)) +
    ((n * h : ℤ) : ℝ) * (((p4 : ℝ) - (p2 : ℝ)) / ((p2 * p4 * p : ℕ) : ℝ))

/-- **`BM72.3` (`umou_double_bezout_fixed_modulus_four_cycle_folding`)**:
    For all positive integers `p, p2, p4 : ℕ` (`0 < p`, `0 < p2`, `0 < p4`) with
    `Nat.Coprime p (p2 * p4)` and integer Bézout representatives satisfying
    - `(p2 : ℤ) * u_2p + (p : ℤ) * v_p2 = 1 + k1 * ((p2 : ℤ) * (p : ℤ))`,
    - `(p : ℤ) * u_p4 + (p4 : ℤ) * v_4p = 1 + k2 * ((p : ℤ) * (p4 : ℤ))`,
    - `((p2 : ℤ) * (p4 : ℤ)) * w_24p + (p : ℤ) * w_p24 = 1 + k3 * ((p2 : ℤ) * (p4 : ℤ) * (p : ℤ))`:
    1. **Divisibility Elimination Lemma**:
       `(p : ℤ) ∣ ((u_2p - v_4p) - ((p4 : ℤ) - (p2 : ℤ)) * w_24p)`;
    2. **Double-Bézout Fixed-Modulus Folding Integer-Difference & `2π`-Trigonometric Identity**:
       For every `n, h : ℤ`, there exists an explicit integer `K : ℤ` such that
       `(umouHalfAngleBezoutPhase n h (p2 : ℝ) (p : ℝ) u_2p +
         umouHalfAngleBezoutPhase n h (p : ℝ) (p4 : ℝ) u_p4) -
        umouFoldedFixedModulusFourCyclePhase n h p p2 p4 w_p24 = (K : ℝ)`,
       and consequently `cos(2π ·)` and `sin(2π ·)` of both sides are identically equal. -/
theorem umou_double_bezout_fixed_modulus_four_cycle_folding
    (p p2 p4 : ℕ)
    (hp : 0 < p) (hp2 : 0 < p2) (hp4 : 0 < p4)
    (h_cop : Nat.Coprime p (p2 * p4))
    (u_2p v_p2 u_p4 v_4p w_24p w_p24 k1 k2 k3 : ℤ)
    (h1 : (p2 : ℤ) * u_2p + (p : ℤ) * v_p2 = 1 + k1 * ((p2 : ℤ) * (p : ℤ)))
    (h2 : (p : ℤ) * u_p4 + (p4 : ℤ) * v_4p = 1 + k2 * ((p : ℤ) * (p4 : ℤ)))
    (h3 : ((p2 : ℤ) * (p4 : ℤ)) * w_24p + (p : ℤ) * w_p24 =
            1 + k3 * ((p2 : ℤ) * (p4 : ℤ) * (p : ℤ))) :
    ((p : ℤ) ∣ ((u_2p - v_4p) - ((p4 : ℤ) - (p2 : ℤ)) * w_24p)) ∧
    (∀ (n h : ℤ),
      ∃ K : ℤ,
        (umouHalfAngleBezoutPhase n h (p2 : ℝ) (p : ℝ) u_2p +
          umouHalfAngleBezoutPhase n h (p : ℝ) (p4 : ℝ) u_p4) -
          umouFoldedFixedModulusFourCyclePhase n h p p2 p4 w_p24 = (K : ℝ) ∧
        Real.cos (2 * Real.pi *
          (umouHalfAngleBezoutPhase n h (p2 : ℝ) (p : ℝ) u_2p +
            umouHalfAngleBezoutPhase n h (p : ℝ) (p4 : ℝ) u_p4)) =
          Real.cos (2 * Real.pi * umouFoldedFixedModulusFourCyclePhase n h p p2 p4 w_p24) ∧
        Real.sin (2 * Real.pi *
          (umouHalfAngleBezoutPhase n h (p2 : ℝ) (p : ℝ) u_2p +
            umouHalfAngleBezoutPhase n h (p : ℝ) (p4 : ℝ) u_p4)) =
          Real.sin (2 * Real.pi * umouFoldedFixedModulusFourCyclePhase n h p p2 p4 w_p24)) := by
  let Δ : ℤ := (u_2p - v_4p) - ((p4 : ℤ) - (p2 : ℤ)) * w_24p
  let M : ℤ :=
    (p4 : ℤ) * (k1 * (p2 : ℤ) - v_p2) -
      (p2 : ℤ) * (k2 * (p4 : ℤ) - u_p4) -
      ((p4 : ℤ) - (p2 : ℤ)) * (k3 * (p2 : ℤ) * (p4 : ℤ) - w_p24)
  have h_mul_Δ : ((p2 : ℤ) * (p4 : ℤ)) * Δ = (p : ℤ) * M := by
    dsimp only [Δ, M]
    have e1 : (p2 : ℤ) * u_2p = 1 + k1 * ((p2 : ℤ) * (p : ℤ)) - (p : ℤ) * v_p2 := by linarith
    have e2 : (p4 : ℤ) * v_4p = 1 + k2 * ((p : ℤ) * (p4 : ℤ)) - (p : ℤ) * u_p4 := by linarith
    have e3 :
        ((p2 : ℤ) * (p4 : ℤ)) * w_24p =
          1 + k3 * ((p2 : ℤ) * (p4 : ℤ) * (p : ℤ)) - (p : ℤ) * w_p24 := by linarith
    calc ((p2 : ℤ) * (p4 : ℤ)) * ((u_2p - v_4p) - ((p4 : ℤ) - (p2 : ℤ)) * w_24p)
        = (p4 : ℤ) * ((p2 : ℤ) * u_2p) - (p2 : ℤ) * ((p4 : ℤ) * v_4p) -
            ((p4 : ℤ) - (p2 : ℤ)) * (((p2 : ℤ) * (p4 : ℤ)) * w_24p) := by ring
      _ = (p4 : ℤ) * (1 + k1 * ((p2 : ℤ) * (p : ℤ)) - (p : ℤ) * v_p2) -
            (p2 : ℤ) * (1 + k2 * ((p : ℤ) * (p4 : ℤ)) - (p : ℤ) * u_p4) -
            ((p4 : ℤ) - (p2 : ℤ)) *
              (1 + k3 * ((p2 : ℤ) * (p4 : ℤ) * (p : ℤ)) - (p : ℤ) * w_p24) := by
          rw [e1, e2, e3]
      _ = (p : ℤ) *
            ((p4 : ℤ) * (k1 * (p2 : ℤ) - v_p2) -
              (p2 : ℤ) * (k2 * (p4 : ℤ) - u_p4) -
              ((p4 : ℤ) - (p2 : ℤ)) * (k3 * (p2 : ℤ) * (p4 : ℤ) - w_p24)) := by ring
  -- Eliminate `(p2 * p4)` via `Nat.gcd_eq_gcd_ab p (p2 * p4)`
  have h_bez_cop :
      (1 : ℤ) =
        (p : ℤ) * Nat.gcdA p (p2 * p4) +
          ((p2 : ℤ) * (p4 : ℤ)) * Nat.gcdB p (p2 * p4) := by
    have hg := Nat.gcd_eq_gcd_ab p (p2 * p4)
    rw [h_cop.gcd_eq_one] at hg
    push_cast at hg
    exact hg
  let q_div : ℤ := Nat.gcdA p (p2 * p4) * Δ + M * Nat.gcdB p (p2 * p4)
  have h_Δ_eq : Δ = (p : ℤ) * q_div := by
    dsimp only [q_div]
    calc Δ = 1 * Δ := by ring
      _ = ((p : ℤ) * Nat.gcdA p (p2 * p4) +
            ((p2 : ℤ) * (p4 : ℤ)) * Nat.gcdB p (p2 * p4)) * Δ := by
          rw [← h_bez_cop]
      _ = (p : ℤ) * (Nat.gcdA p (p2 * p4) * Δ) +
            (((p2 : ℤ) * (p4 : ℤ)) * Δ) * Nat.gcdB p (p2 * p4) := by ring
      _ = (p : ℤ) * (Nat.gcdA p (p2 * p4) * Δ) +
            ((p : ℤ) * M) * Nat.gcdB p (p2 * p4) := by rw [h_mul_Δ]
      _ = (p : ℤ) * (Nat.gcdA p (p2 * p4) * Δ + M * Nat.gcdB p (p2 * p4)) := by ring
  have h_dvd_Δ : (p : ℤ) ∣ Δ := ⟨q_div, h_Δ_eq⟩
  refine ⟨h_dvd_Δ, ?_⟩
  intro n h
  let K : ℤ := 2 * n * h * (k2 + q_div + ((p4 : ℤ) - (p2 : ℤ)) * k3)
  refine ⟨K, ?_⟩
  have hp_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp2_r : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp2
  have hp4_r : (0 : ℝ) < (p4 : ℝ) := by exact_mod_cast hp4
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_r
  have hp2_ne : (p2 : ℝ) ≠ 0 := ne_of_gt hp2_r
  have hp4_ne : (p4 : ℝ) ≠ 0 := ne_of_gt hp4_r
  -- Real-cast Bézout relations
  have h2_r :
      (p : ℝ) * (u_p4 : ℝ) + (p4 : ℝ) * (v_4p : ℝ) =
        1 + (k2 : ℝ) * ((p : ℝ) * (p4 : ℝ)) := by
    exact_mod_cast h2
  have h3_r :
      ((p2 : ℝ) * (p4 : ℝ)) * (w_24p : ℝ) + (p : ℝ) * (w_p24 : ℝ) =
        1 + (k3 : ℝ) * ((p2 : ℝ) * (p4 : ℝ) * (p : ℝ)) := by
    exact_mod_cast h3
  have hΔ_r :
      ((u_2p : ℝ) - (v_4p : ℝ)) =
        (p : ℝ) * (q_div : ℝ) + ((p4 : ℝ) - (p2 : ℝ)) * (w_24p : ℝ) := by
    have h_int : u_2p - v_4p = (p : ℤ) * q_div + ((p4 : ℤ) - (p2 : ℤ)) * w_24p := by
      dsimp only [Δ] at h_Δ_eq
      linarith
    exact_mod_cast h_int
  -- Apply Module 71's antisymmetric integer-sum law on `(p, p4)` to rewrite `Θ(p, p4, u_p4)`
  have h_flip_p4 :
      umouHalfAngleBezoutPhase n h (p : ℝ) (p4 : ℝ) u_p4 +
        umouHalfAngleBezoutPhase n h (p4 : ℝ) (p : ℝ) v_4p =
        ((2 * n * h * k2 : ℤ) : ℝ) :=
    (umou_half_angle_bezout_gauge_hermitian_self_adjointness.1 n h u_p4 v_4p k2
      (p : ℝ) (p4 : ℝ) hp_r hp4_r h2_r).1
  have h_phase_diff :
      (umouHalfAngleBezoutPhase n h (p2 : ℝ) (p : ℝ) u_2p +
        umouHalfAngleBezoutPhase n h (p : ℝ) (p4 : ℝ) u_p4) -
        umouFoldedFixedModulusFourCyclePhase n h p p2 p4 w_p24 = (K : ℝ) := by
    have h_sub_p4 :
        umouHalfAngleBezoutPhase n h (p : ℝ) (p4 : ℝ) u_p4 =
          ((2 * n * h * k2 : ℤ) : ℝ) - umouHalfAngleBezoutPhase n h (p4 : ℝ) (p : ℝ) v_4p := by
      linarith
    rw [h_sub_p4]
    unfold umouHalfAngleBezoutPhase umouFoldedFixedModulusFourCyclePhase
    dsimp only [K]
    push_cast
    field_simp [hp_ne, hp2_ne, hp4_ne]
    -- Now clear denominator `(p2 : ℝ) * (p4 : ℝ) * (p : ℝ)` cleanly via `hΔ_r` and `h3_r`
    have h_u2p : (u_2p : ℝ) = (v_4p : ℝ) + (p : ℝ) * (q_div : ℝ) + ((p4 : ℝ) - (p2 : ℝ)) * (w_24p : ℝ) := by
      linarith
    have h_w24 :
        (p2 : ℝ) * (p4 : ℝ) * (w_24p : ℝ) =
          1 + (k3 : ℝ) * ((p2 : ℝ) * (p4 : ℝ) * (p : ℝ)) - (p : ℝ) * (w_p24 : ℝ) := by
      linarith
    rw [h_u2p]
    linear_combination (2 * (n : ℝ) * (h : ℝ) * ((p4 : ℝ) - (p2 : ℝ))) * h_w24
  have h_angle_shift :
      2 * Real.pi *
        (umouHalfAngleBezoutPhase n h (p2 : ℝ) (p : ℝ) u_2p +
          umouHalfAngleBezoutPhase n h (p : ℝ) (p4 : ℝ) u_p4) =
        2 * Real.pi * umouFoldedFixedModulusFourCyclePhase n h p p2 p4 w_p24 +
          (K : ℝ) * (2 * Real.pi) := by
    linear_combination (2 * Real.pi) * h_phase_diff
  obtain ⟨hc, hs⟩ :=
    umou_cos_sin_add_int_mul_two_pi K
      (2 * Real.pi * umouFoldedFixedModulusFourCyclePhase n h p p2 p4 w_p24)
  rw [← h_angle_shift] at hc hs
  exact ⟨h_phase_diff, hc, hs⟩

/-! ## Section 4: Compact-Core Four-Cycle Zero-Collision Frequency Rigidity (`BM72.4`) -/

/-- Helper: on the compact core `m^2 ≤ 2n` and `2n < p2^3, 2n < p4^3` (`1 ≤ n`), one has `m < p2 * p4`. -/
lemma umou_compact_core_lt_prime_prod
    (n m p2 p4 : ℕ)
    (hn : 1 ≤ n)
    (hm_sq : m ^ 2 ≤ 2 * n)
    (hp2_cu : 2 * n < p2 ^ 3)
    (hp4_cu : 2 * n < p4 ^ 3) :
    m < p2 * p4 := by
  by_contra h_not_lt
  have h_ge : p2 * p4 ≤ m := by omega
  have h_pow6_ge : (p2 * p4) ^ 6 ≤ m ^ 6 := Nat.pow_le_pow_left h_ge 6
  have hm6_le : m ^ 6 ≤ (2 * n) ^ 3 := by
    have h_cub : (m ^ 2) ^ 3 ≤ (2 * n) ^ 3 := Nat.pow_le_pow_left hm_sq 3
    simpa [← pow_mul] using h_cub
  have h_prod_cu : (2 * n + 1) ^ 2 ≤ (p2 * p4) ^ 3 := by
    have h2 : 2 * n + 1 ≤ p2 ^ 3 := by omega
    have h4 : 2 * n + 1 ≤ p4 ^ 3 := by omega
    calc (2 * n + 1) ^ 2 = (2 * n + 1) * (2 * n + 1) := by ring
      _ ≤ p2 ^ 3 * p4 ^ 3 := Nat.mul_le_mul h2 h4
      _ = (p2 * p4) ^ 3 := by ring
  have h_prod6 : (2 * n + 1) ^ 4 ≤ (p2 * p4) ^ 6 := by
    have h_sq : ((2 * n + 1) ^ 2) ^ 2 ≤ ((p2 * p4) ^ 3) ^ 2 := Nat.pow_le_pow_left h_prod_cu 2
    have eL : ((2 * n + 1) ^ 2) ^ 2 = (2 * n + 1) ^ 4 := by ring
    have eR : ((p2 * p4) ^ 3) ^ 2 = (p2 * p4) ^ 6 := by ring
    rw [eL, eR] at h_sq
    exact h_sq
  have h_strict : (2 * n) ^ 3 < (2 * n + 1) ^ 4 := by
    have h1 : (2 * n) ^ 3 < (2 * n + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
    have h2 : (2 * n + 1) ^ 3 ≤ (2 * n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  omega

/-- **`BM72.4` (`umou_compact_core_four_cycle_zero_collision_frequency_rigidity`)**:
    On the compact core `((2n)^{1/3}, (2n)^{1/2}]`, for primes `p2 ≠ p4` with `2 * n < p2 ^ 3`,
    `2 * n < p4 ^ 3` (`1 ≤ n`), distinct positive integers `p1 ≠ p3` (`1 ≤ p1`, `1 ≤ p3`) with
    `p1 ^ 2 ≤ 2 * n`, `p3 ^ 2 ≤ 2 * n`, and integer inverses `inv1, inv3 : ℤ` modulo
    `Q_{2,4} = p2 * p4` satisfying `((p2 * p4 : ℕ) : ℤ) ∣ ((p1 : ℤ) * inv1 - 1)` and
    `((p2 * p4 : ℕ) : ℤ) ∣ ((p3 : ℤ) * inv3 - 1)`:
    1. `p1 < p2 * p4` and `p3 < p2 * p4`;
    2. `Nat.Coprime (Int.natAbs ((p4 : ℤ) - (p2 : ℤ))) (p2 * p4)`;
    3. **Four-Cycle Zero-Collision Frequency Rigidity**:
       `¬ (((p2 * p4 : ℕ) : ℤ) ∣ ((p4 : ℤ) - (p2 : ℤ)) * (inv1 - inv3))`. -/
theorem umou_compact_core_four_cycle_zero_collision_frequency_rigidity
    (n p1 p2 p3 p4 : ℕ) (inv1 inv3 : ℤ)
    (hn : 1 ≤ n)
    (hp2 : Nat.Prime p2) (hp4 : Nat.Prime p4) (hp24_ne : p2 ≠ p4)
    (hp1_lo : 1 ≤ p1) (hp3_lo : 1 ≤ p3) (hp13_ne : p1 ≠ p3)
    (hp1_sq : p1 ^ 2 ≤ 2 * n) (hp3_sq : p3 ^ 2 ≤ 2 * n)
    (hp2_cu : 2 * n < p2 ^ 3) (hp4_cu : 2 * n < p4 ^ 3)
    (h_inv1 : ((p2 * p4 : ℕ) : ℤ) ∣ ((p1 : ℤ) * inv1 - 1))
    (h_inv3 : ((p2 * p4 : ℕ) : ℤ) ∣ ((p3 : ℤ) * inv3 - 1)) :
    (p1 < p2 * p4 ∧ p3 < p2 * p4) ∧
    Nat.Coprime (Int.natAbs ((p4 : ℤ) - (p2 : ℤ))) (p2 * p4) ∧
    ¬ (((p2 * p4 : ℕ) : ℤ) ∣ ((p4 : ℤ) - (p2 : ℤ)) * (inv1 - inv3)) := by
  have hp1_lt : p1 < p2 * p4 := umou_compact_core_lt_prime_prod n p1 p2 p4 hn hp1_sq hp2_cu hp4_cu
  have hp3_lt : p3 < p2 * p4 := umou_compact_core_lt_prime_prod n p3 p2 p4 hn hp3_sq hp2_cu hp4_cu
  let d : ℕ := Int.natAbs ((p4 : ℤ) - (p2 : ℤ))
  have h_cop_p2 : Nat.Coprime d p2 := by
    rw [Nat.coprime_comm, hp2.coprime_iff_not_dvd]
    intro hdvd2
    have h_z : (p2 : ℤ) ∣ ((p4 : ℤ) - (p2 : ℤ)) := Int.natCast_dvd.mpr hdvd2
    have h_z4 : (p2 : ℤ) ∣ (p4 : ℤ) := by
      have h_sum : (p4 : ℤ) = ((p4 : ℤ) - (p2 : ℤ)) + (p2 : ℤ) := by ring
      rw [h_sum]
      exact dvd_add h_z (dvd_refl _)
    have h_n4 : p2 ∣ p4 := Int.ofNat_dvd.mp h_z4
    rcases (Nat.dvd_prime hp4).mp h_n4 with h1 | heq
    · exact hp2.ne_one h1
    · exact hp24_ne heq
  have h_cop_p4 : Nat.Coprime d p4 := by
    rw [Nat.coprime_comm, hp4.coprime_iff_not_dvd]
    intro hdvd4
    have h_z : (p4 : ℤ) ∣ ((p4 : ℤ) - (p2 : ℤ)) := Int.natCast_dvd.mpr hdvd4
    have h_z2 : (p4 : ℤ) ∣ (p2 : ℤ) := by
      have h_sub : (p2 : ℤ) = (p4 : ℤ) - ((p4 : ℤ) - (p2 : ℤ)) := by ring
      rw [h_sub]
      exact dvd_sub (dvd_refl _) h_z
    have h_n2 : p4 ∣ p2 := Int.ofNat_dvd.mp h_z2
    rcases (Nat.dvd_prime hp2).mp h_n2 with h1 | heq
    · exact hp4.ne_one h1
    · exact hp24_ne heq.symm
  have h_cop_dQ : Nat.Coprime d (p2 * p4) := Nat.Coprime.mul_right h_cop_p2 h_cop_p4
  refine ⟨⟨hp1_lt, hp3_lt⟩, h_cop_dQ, ?_⟩
  intro h_zero_freq
  have hQ_pos : 0 < p2 * p4 := Nat.mul_pos hp2.pos hp4.pos
  -- Step 1: `((p2 * p4 : ℕ) : ℤ) ∣ (d : ℤ) * (inv1 - inv3)`
  have h_d_mul_dvd : ((p2 * p4 : ℕ) : ℤ) ∣ (d : ℤ) * (inv1 - inv3) := by
    rcases Int.natAbs_eq ((p4 : ℤ) - (p2 : ℤ)) with h_pos | h_neg
    · have h_eq : (d : ℤ) * (inv1 - inv3) = ((p4 : ℤ) - (p2 : ℤ)) * (inv1 - inv3) := by
        dsimp only [d]; rw [← h_pos]
      rw [h_eq]
      exact h_zero_freq
    · obtain ⟨m_q, hm_q⟩ := h_zero_freq
      refine ⟨-m_q, ?_⟩
      have h_eq : ((p4 : ℤ) - (p2 : ℤ)) = - (d : ℤ) := h_neg
      rw [h_eq] at hm_q
      linarith
  -- Step 2: Use Bézout identity `1 = d * a + (p2 * p4) * b` to deduce `((p2 * p4 : ℕ) : ℤ) ∣ (inv1 - inv3)`
  have h_bez_dQ :
      (1 : ℤ) =
        (d : ℤ) * Nat.gcdA d (p2 * p4) +
          ((p2 * p4 : ℕ) : ℤ) * Nat.gcdB d (p2 * p4) := by
    have hg := Nat.gcd_eq_gcd_ab d (p2 * p4)
    rw [h_cop_dQ.gcd_eq_one] at hg
    push_cast at hg ⊢
    exact hg
  have h_inv_diff_dvd : ((p2 * p4 : ℕ) : ℤ) ∣ (inv1 - inv3) := by
    obtain ⟨r1, hr1⟩ := h_d_mul_dvd
    refine ⟨r1 * Nat.gcdA d (p2 * p4) + Nat.gcdB d (p2 * p4) * (inv1 - inv3), ?_⟩
    calc inv1 - inv3 = 1 * (inv1 - inv3) := by ring
      _ = ((d : ℤ) * Nat.gcdA d (p2 * p4) +
            ((p2 * p4 : ℕ) : ℤ) * Nat.gcdB d (p2 * p4)) * (inv1 - inv3) := by
          rw [← h_bez_dQ]
      _ = ((d : ℤ) * (inv1 - inv3)) * Nat.gcdA d (p2 * p4) +
            ((p2 * p4 : ℕ) : ℤ) * (Nat.gcdB d (p2 * p4) * (inv1 - inv3)) := by ring
      _ = (((p2 * p4 : ℕ) : ℤ) * r1) * Nat.gcdA d (p2 * p4) +
            ((p2 * p4 : ℕ) : ℤ) * (Nat.gcdB d (p2 * p4) * (inv1 - inv3)) := by rw [hr1]
      _ = ((p2 * p4 : ℕ) : ℤ) *
            (r1 * Nat.gcdA d (p2 * p4) + Nat.gcdB d (p2 * p4) * (inv1 - inv3)) := by ring
  -- Step 3: Deduce `((p2 * p4 : ℕ) : ℤ) ∣ ((p1 : ℤ) - (p3 : ℤ))`
  have h_p13_dvd : ((p2 * p4 : ℕ) : ℤ) ∣ ((p1 : ℤ) - (p3 : ℤ)) := by
    obtain ⟨a1, ha1⟩ := h_inv1
    obtain ⟨a3, ha3⟩ := h_inv3
    obtain ⟨ad, had⟩ := h_inv_diff_dvd
    refine ⟨(p3 : ℤ) * a1 - (p1 : ℤ) * a3 - (p1 : ℤ) * (p3 : ℤ) * ad, ?_⟩
    calc (p1 : ℤ) - (p3 : ℤ)
        = (p3 : ℤ) * ((p1 : ℤ) * inv1 - 1) - (p1 : ℤ) * ((p3 : ℤ) * inv3 - 1) -
            (p1 : ℤ) * (p3 : ℤ) * (inv1 - inv3) := by ring
      _ = (p3 : ℤ) * (((p2 * p4 : ℕ) : ℤ) * a1) - (p1 : ℤ) * (((p2 * p4 : ℕ) : ℤ) * a3) -
            (p1 : ℤ) * (p3 : ℤ) * (((p2 * p4 : ℕ) : ℤ) * ad) := by rw [ha1, ha3, had]
      _ = ((p2 * p4 : ℕ) : ℤ) *
            ((p3 : ℤ) * a1 - (p1 : ℤ) * a3 - (p1 : ℤ) * (p3 : ℤ) * ad) := by ring
  -- Step 4: Boundedness `|(p1 : ℤ) - (p3 : ℤ)| < (p2 * p4 : ℤ)` forces `p1 = p3`, contradiction!
  obtain ⟨c, hc⟩ := h_p13_dvd
  let QZ : ℤ := ((p2 * p4 : ℕ) : ℤ)
  change (p1 : ℤ) - (p3 : ℤ) = QZ * c at hc
  have hQZ_gt : (0 : ℤ) < QZ := by dsimp only [QZ]; exact_mod_cast hQ_pos
  have hp1_lt_z : (p1 : ℤ) < QZ := by dsimp only [QZ]; exact_mod_cast hp1_lt
  have hp3_lt_z : (p3 : ℤ) < QZ := by dsimp only [QZ]; exact_mod_cast hp3_lt
  have hp1_lo_z : (1 : ℤ) ≤ (p1 : ℤ) := by exact_mod_cast hp1_lo
  have hp3_lo_z : (1 : ℤ) ≤ (p3 : ℤ) := by exact_mod_cast hp3_lo
  have hc_lt1 : c < 1 := by
    by_contra hc_ge1
    have hc1 : (1 : ℤ) ≤ c := by omega
    have h_prod_ge : QZ * 1 ≤ QZ * c := Int.mul_le_mul_of_nonneg_left hc1 (by omega)
    omega
  have hc_gt_neg1 : -1 < c := by
    by_contra hc_le_neg1
    have hcn1 : c ≤ -1 := by omega
    have h_prod_le : QZ * c ≤ QZ * (-1) := Int.mul_le_mul_of_nonneg_left hcn1 (by omega)
    omega
  have hc0 : c = 0 := by omega
  rw [hc0, mul_zero] at hc
  have hp13_eq : p1 = p3 := by omega
  exact hp13_ne hp13_eq

/-! ## Section 5: Cauchy Interlacing Principal-Submatrix Zero-Prime Norm Reduction (`BM72.5`) -/

/-- Zero-padded isometric extension `x̃ : Fin N → ℝ` of a core vector `x : Fin M → ℝ` along
    an embedding `f : Fin M → Fin N`:
    `x̃(u) := ∑_{i : Fin M} (if f i = u then x i else 0)`. -/
def umouZeroPadExtend {M N : ℕ} (f : Fin M → Fin N) (x : Fin M → ℝ) (u : Fin N) : ℝ :=
  Finset.univ.sum (fun i : Fin M => if f i = u then x i else 0)

/-- Principal submatrix `B_sub(i, j) := B(f(i), f(j))` on `Fin M × Fin M` induced by `f : Fin M → Fin N`. -/
def umouPrincipalSubmatrix {M N : ℕ}
    (f : Fin M → Fin N) (B : Fin N → Fin N → ℝ) (i j : Fin M) : ℝ :=
  B (f i) (f j)

/-- Pointwise evaluation of `umouZeroPadExtend` on and off `Finset.univ.image f`. -/
lemma umou_zero_pad_extend_eval {M N : ℕ}
    (f : Fin M → Fin N) (hf : Function.Injective f) (x : Fin M → ℝ) :
    (∀ i : Fin M, umouZeroPadExtend f x (f i) = x i) ∧
    (∀ u : Fin N, u ∉ Finset.univ.image f → umouZeroPadExtend f x u = 0) := by
  constructor
  · intro i₀
    unfold umouZeroPadExtend
    have h_congr :
        ∀ i ∈ (Finset.univ : Finset (Fin M)),
          (if f i = f i₀ then x i else 0) = (if i = i₀ then x i else 0) := by
      intro i _
      by_cases h_eq : i = i₀
      · subst h_eq; simp
      · have hf_ne : f i ≠ f i₀ := fun h => h_eq (hf h)
        simp [h_eq, hf_ne]
    rw [Finset.sum_congr rfl h_congr]
    simp
  · intro u hu_not_mem
    unfold umouZeroPadExtend
    apply Finset.sum_eq_zero
    intro i _
    have h_ne : f i ≠ u := by
      intro h_eq
      apply hu_not_mem
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h_eq⟩
    simp [h_ne]

/-- **`BM72.5` (`umou_cauchy_interlacing_principal_submatrix_zero_prime_norm_reduction`)**:
    Given an injective embedding `f : Fin M → Fin N` (`Function.Injective f`) and an ambient
    all-integer/full-space matrix `B : Fin N → Fin N → ℝ`:
    1. **Exact Isometric `L²` Embedding**:
       For every `x : Fin M → ℝ`, `umouVecNormSqFin (umouZeroPadExtend f x) = umouVecNormSqFin x`
       and `umouVecL2NormFin (umouZeroPadExtend f x) = umouVecL2NormFin x`;
    2. **Exact Bilinear-Form Preservation**:
       For all `x, y : Fin M → ℝ`,
       `umouBilinearFormFin (umouPrincipalSubmatrix f B) x y =
        umouBilinearFormFin B (umouZeroPadExtend f x) (umouZeroPadExtend f y)`;
    3. **Zero-Prime Operator-Norm & Frobenius-Energy Dimensionality Reduction**:
       - Whenever `0 ≤ σ` satisfies
         `∀ u v : Fin N → ℝ, |umouBilinearFormFin B u v| ≤ σ * umouVecL2NormFin u * umouVecL2NormFin v`,
         the prime-core principal submatrix inherits the exact same bound with zero loss:
         `∀ x y : Fin M → ℝ, |umouBilinearFormFin (umouPrincipalSubmatrix f B) x y| ≤
           σ * umouVecL2NormFin x * umouVecL2NormFin y`;
       - `umouFrobeniusNormSqFin (umouPrincipalSubmatrix f B) ≤ umouFrobeniusNormSqFin B`. -/
theorem umou_cauchy_interlacing_principal_submatrix_zero_prime_norm_reduction
    {M N : ℕ} (f : Fin M → Fin N) (hf : Function.Injective f)
    (B : Fin N → Fin N → ℝ) :
    (∀ x : Fin M → ℝ,
      umouVecNormSqFin (umouZeroPadExtend f x) = umouVecNormSqFin x ∧
      umouVecL2NormFin (umouZeroPadExtend f x) = umouVecL2NormFin x) ∧
    (∀ (x y : Fin M → ℝ),
      umouBilinearFormFin (umouPrincipalSubmatrix f B) x y =
        umouBilinearFormFin B (umouZeroPadExtend f x) (umouZeroPadExtend f y)) ∧
    ((∀ (σ : ℝ), 0 ≤ σ →
        (∀ (u v : Fin N → ℝ),
          |umouBilinearFormFin B u v| ≤ σ * umouVecL2NormFin u * umouVecL2NormFin v) →
        ∀ (x y : Fin M → ℝ),
          |umouBilinearFormFin (umouPrincipalSubmatrix f B) x y| ≤
            σ * umouVecL2NormFin x * umouVecL2NormFin y) ∧
     umouFrobeniusNormSqFin (umouPrincipalSubmatrix f B) ≤ umouFrobeniusNormSqFin B) := by
  have h_inj_on : Set.InjOn f ((Finset.univ : Finset (Fin M)) : Set (Fin M)) := fun i _ j _ hij => hf hij
  have h_isom :
      ∀ x : Fin M → ℝ,
        umouVecNormSqFin (umouZeroPadExtend f x) = umouVecNormSqFin x ∧
        umouVecL2NormFin (umouZeroPadExtend f x) = umouVecL2NormFin x := by
    intro x
    obtain ⟨h_on, h_off⟩ := umou_zero_pad_extend_eval f hf x
    have h_sq : umouVecNormSqFin (umouZeroPadExtend f x) = umouVecNormSqFin x := by
      unfold umouVecNormSqFin
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image h_inj_on]
        exact Finset.sum_congr rfl (fun i _ => by rw [h_on i])
      · intro u _ hu_not
        rw [h_off u hu_not]
        ring
    have h_l2 : umouVecL2NormFin (umouZeroPadExtend f x) = umouVecL2NormFin x := by
      unfold umouVecL2NormFin
      rw [h_sq]
    exact ⟨h_sq, h_l2⟩
  have h_bilin :
      ∀ (x y : Fin M → ℝ),
        umouBilinearFormFin (umouPrincipalSubmatrix f B) x y =
          umouBilinearFormFin B (umouZeroPadExtend f x) (umouZeroPadExtend f y) := by
    intro x y
    obtain ⟨hx_on, hx_off⟩ := umou_zero_pad_extend_eval f hf x
    obtain ⟨hy_on, hy_off⟩ := umou_zero_pad_extend_eval f hf y
    unfold umouBilinearFormFin umouPrincipalSubmatrix
    have h_outer :
        Finset.univ.sum (fun u : Fin N =>
          Finset.univ.sum (fun v : Fin N =>
            umouZeroPadExtend f x u * B u v * umouZeroPadExtend f y v)) =
        Finset.univ.sum (fun i : Fin M =>
          Finset.univ.sum (fun v : Fin N =>
            x i * B (f i) v * umouZeroPadExtend f y v)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image h_inj_on]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [hx_on i]
      · intro u _ hu_not
        apply Finset.sum_eq_zero
        intro v _
        rw [hx_off u hu_not]
        ring
    rw [h_outer]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image h_inj_on]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hy_on j]
    · intro v _ hv_not
      rw [hy_off v hv_not]
      ring
  have h_op_norm :
      ∀ (σ : ℝ), 0 ≤ σ →
        (∀ (u v : Fin N → ℝ),
          |umouBilinearFormFin B u v| ≤ σ * umouVecL2NormFin u * umouVecL2NormFin v) →
        ∀ (x y : Fin M → ℝ),
          |umouBilinearFormFin (umouPrincipalSubmatrix f B) x y| ≤
            σ * umouVecL2NormFin x * umouVecL2NormFin y := by
    intro σ _ hB x y
    rw [h_bilin x y, ← (h_isom x).2, ← (h_isom y).2]
    exact hB (umouZeroPadExtend f x) (umouZeroPadExtend f y)
  have h_frob :
      umouFrobeniusNormSqFin (umouPrincipalSubmatrix f B) ≤ umouFrobeniusNormSqFin B := by
    unfold umouFrobeniusNormSqFin umouPrincipalSubmatrix
    have h_row :
        ∀ i : Fin M,
          Finset.univ.sum (fun j : Fin M => (B (f i) (f j)) ^ 2) ≤
            Finset.univ.sum (fun v : Fin N => (B (f i) v) ^ 2) := by
      intro i
      have h_img_row :
          (Finset.univ.image f).sum (fun v : Fin N => (B (f i) v) ^ 2) =
            Finset.univ.sum (fun j : Fin M => (B (f i) (f j)) ^ 2) :=
        Finset.sum_image h_inj_on
      rw [← h_img_row]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    have h_img_col :
        (Finset.univ.image f).sum (fun u : Fin N => Finset.univ.sum (fun v : Fin N => (B u v) ^ 2)) =
          Finset.univ.sum (fun i : Fin M => Finset.univ.sum (fun v : Fin N => (B (f i) v) ^ 2)) :=
      Finset.sum_image h_inj_on
    calc Finset.univ.sum (fun i : Fin M => Finset.univ.sum (fun j : Fin M => (B (f i) (f j)) ^ 2))
        ≤ Finset.univ.sum (fun i : Fin M => Finset.univ.sum (fun v : Fin N => (B (f i) v) ^ 2)) :=
          Finset.sum_le_sum (fun i _ => h_row i)
      _ = (Finset.univ.image f).sum (fun u : Fin N => Finset.univ.sum (fun v : Fin N => (B u v) ^ 2)) :=
          h_img_col.symm
      _ ≤ Finset.univ.sum (fun u : Fin N => Finset.univ.sum (fun v : Fin N => (B u v) ^ 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  exact ⟨h_isom, h_bilin, ⟨h_op_norm, h_frob⟩⟩

end Goldbach.UmouBilateralConservationClosedFormInversionAndDoubleBezoutFourCycleFolding
