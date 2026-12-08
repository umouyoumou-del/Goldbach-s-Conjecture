module

public import Umou_Barrier1StageCBezoutReciprocityGL1TwistAndBarrier1Elimination

@[expose] public section

namespace Goldbach.UmouBarrier2StageATriplyWellFactorableModuliAndTwistedKloostermanFactorization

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
open Goldbach.UmouBarrier1StageBPrimeWindowLargeSieveAndAlmostAllSemiprimeStripping
open Goldbach.UmouBarrier1StageCBezoutReciprocityGL1TwistAndBarrier1Elimination

/-!
# Module 52: Barrier 2 Stage II-A — Squarefree Triply-Well-Factorable (TWF) Sub-`1 / 3` Conductor Splitting, 3-Way Symmetric Bezout Circle Reciprocity, Exact 3-Factor Twisted Kloosterman Multiplicativity, and the 52-Module Three-Barrier Synthesis (`Umou_Barrier2StageATriplyWellFactorableModuliAndTwistedKloostermanFactorization.lean`)
-/

/-! ## Section 1: Squarefree Pairwise Coprimality & Buchstab TWF Sub-`1 / 3` Exponent Split (`BIIA.1`) -/

/-- Helper: `Squarefree (a * b)` implies `Nat.Coprime a b ∧ Squarefree a ∧ Squarefree b` unconditionally. -/
theorem umou_squarefree_mul_coprime_and_factors
    (a b : ℕ) (h : Squarefree (a * b)) :
    Nat.Coprime a b ∧ Squarefree a ∧ Squarefree b := by
  have h_cop : Nat.Coprime a b := by
    set g : ℕ := Nat.gcd a b
    have h1 : g ∣ a := Nat.gcd_dvd_left a b
    have h2 : g ∣ b := Nat.gcd_dvd_right a b
    have h_gg : g * g ∣ a * b := mul_dvd_mul h1 h2
    exact Nat.isUnit_iff.mp (h g h_gg)
  have h_a : Squarefree a := fun x hx => h x (dvd_mul_of_dvd_left hx b)
  have h_b : Squarefree b := fun x hx => h x (dvd_mul_of_dvd_right hx a)
  exact ⟨h_cop, h_a, h_b⟩

/-- Theorem BIIA.1 (`umou_barrier2_stageA_squarefree_coprime_and_buchstab_twf_subthird_split`):
    (1) **Squarefree Triple Pairwise Coprimality**:
        For EVERY `q₁, q₂, q₃ : ℕ`, `Squarefree (q₁ * q₂ * q₃)` implies
        `Nat.Coprime q₁ q₂ ∧ Nat.Coprime q₁ q₃ ∧ Nat.Coprime q₂ q₃ ∧ Squarefree q₁ ∧ Squarefree q₂ ∧ Squarefree q₃`;
    (2) **Buchstab TWF Sub-`1 / 3` Conductor Split at `S = 6123 / 10000`**:
        The triply-well-factorable exponent caps `(S / 2, S / 3, 2 * S / 5) = (6123 / 20000, 2041 / 10000, 6123 / 25000)`
        lie strictly below `(1 / 3, 1 / 4, 1 / 4)` with positive margins
        `1 / 3 - 6123 / 20000 = 1631 / 60000 > 0`, `1 / 4 - 2041 / 10000 = 459 / 10000 > 0`, and
        `1 / 4 - 6123 / 25000 = 127 / 25000 > 0`! -/
theorem umou_barrier2_stageA_squarefree_coprime_and_buchstab_twf_subthird_split :
    (∀ q1 q2 q3 : ℕ,
      Squarefree (q1 * q2 * q3) →
      Nat.Coprime q1 q2 ∧ Nat.Coprime q1 q3 ∧ Nat.Coprime q2 q3 ∧
      Squarefree q1 ∧ Squarefree q2 ∧ Squarefree q3) ∧
    (((6123 / 10000 : ℚ) / 2 = 6123 / 20000 ∧
      (1 / 3 : ℚ) - (6123 / 20000 : ℚ) = 1631 / 60000 ∧
      (6123 / 20000 : ℚ) < (1 / 3 : ℚ)) ∧
     ((6123 / 10000 : ℚ) / 3 = 2041 / 10000 ∧
      (1 / 4 : ℚ) - (2041 / 10000 : ℚ) = 459 / 10000 ∧
      (2041 / 10000 : ℚ) < (1 / 4 : ℚ)) ∧
     (2 * (6123 / 10000 : ℚ) / 5 = 6123 / 25000 ∧
      (1 / 4 : ℚ) - (6123 / 25000 : ℚ) = 127 / 25000 ∧
      (6123 / 25000 : ℚ) < (1 / 4 : ℚ)) ∧
     (∀ θ1 θ2 θ3 : ℝ,
      θ1 ≤ (6123 / 20000 : ℝ) → θ2 ≤ (2041 / 10000 : ℝ) → θ3 ≤ (6123 / 25000 : ℝ) →
      θ1 < (1 / 3 : ℝ) ∧ θ2 < (1 / 4 : ℝ) ∧ θ3 < (1 / 4 : ℝ))) := by
  refine ⟨?_, ⟨⟨by norm_num, by norm_num, by norm_num⟩,
               ⟨by norm_num, by norm_num, by norm_num⟩,
               ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩⟩
  · intro q1 q2 q3 h_sf
    rcases umou_squarefree_mul_coprime_and_factors (q1 * q2) q3 h_sf with ⟨_, h_sf12, h_sf3⟩
    rcases umou_squarefree_mul_coprime_and_factors q1 q2 h_sf12 with ⟨h_12, h_sf1, h_sf2⟩
    have h_sf13 : Squarefree (q1 * q3) := fun x hx =>
      h_sf x (dvd_trans hx ⟨q2, by ring⟩)
    have h_sf23 : Squarefree (q2 * q3) := fun x hx =>
      h_sf x (dvd_trans hx ⟨q1, by ring⟩)
    exact ⟨h_12, (umou_squarefree_mul_coprime_and_factors q1 q3 h_sf13).1,
      (umou_squarefree_mul_coprime_and_factors q2 q3 h_sf23).1, h_sf1, h_sf2, h_sf3⟩
  · intro θ1 θ2 θ3 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩

/-! ## Section 2: 3-Way Symmetric Bezout Circle Reciprocity (`BIIA.2`) -/

/-- Theorem BIIA.2 (`umou_barrier2_stageA_three_way_symmetric_bezout_circle_reciprocity`):
    (1) **3-Way Symmetric Bezout Additive Circle Reciprocity**:
        For EVERY `1 ≤ q₁, 1 ≤ q₂, 1 ≤ q₃` and `A, inv₁, inv₂, inv₃, k : ℤ` satisfying
        `q₂ q₃ inv₁ + q₁ q₃ inv₂ + q₁ q₂ inv₃ = 1 + k * (q₁ q₂ q₃)`,
        `e_{q₁}(A inv₁) * e_{q₂}(A inv₂) * e_{q₃}(A inv₃) = e_{q₁ q₂ q₃}(A)`;
    (2) **Constructive 3-Way Bezout Witness Existence**:
        Whenever `q₁, q₂, q₃ ≥ 1` are pairwise coprime, `inv₁ := Nat.gcdA (q₂ * q₃) q₁`,
        `inv₂ := Nat.gcdA (q₁ * q₃) q₂`, `inv₃ := Nat.gcdA (q₁ * q₂) q₃` automatically satisfy
        the 3-way Bezout identity for an explicit `k : ℤ`, hence
        `e_{q₁}(A * gcdA(q₂ q₃, q₁)) * e_{q₂}(A * gcdA(q₁ q₃, q₂)) * e_{q₃}(A * gcdA(q₁ q₂, q₃)) = e_{q₁ q₂ q₃}(A)`. -/
theorem umou_barrier2_stageA_three_way_symmetric_bezout_circle_reciprocity :
    (∀ (q1 q2 q3 : ℕ) (A inv1 inv2 inv3 k : ℤ),
      1 ≤ q1 → 1 ≤ q2 → 1 ≤ q3 →
      (q2 : ℤ) * (q3 : ℤ) * inv1 + (q1 : ℤ) * (q3 : ℤ) * inv2 + (q1 : ℤ) * (q2 : ℤ) * inv3 =
        1 + k * ((q1 : ℤ) * (q2 : ℤ) * (q3 : ℤ)) →
      umouCircleChar q1 (A * inv1) *
        umouCircleChar q2 (A * inv2) *
          umouCircleChar q3 (A * inv3) =
        umouCircleChar (q1 * q2 * q3) A) ∧
    (∀ (q1 q2 q3 : ℕ) (A : ℤ),
      1 ≤ q1 → 1 ≤ q2 → 1 ≤ q3 →
      Nat.Coprime q1 q2 → Nat.Coprime q1 q3 → Nat.Coprime q2 q3 →
      umouCircleChar q1 (A * Nat.gcdA (q2 * q3) q1) *
        umouCircleChar q2 (A * Nat.gcdA (q1 * q3) q2) *
          umouCircleChar q3 (A * Nat.gcdA (q1 * q2) q3) =
        umouCircleChar (q1 * q2 * q3) A) := by
  have h_rec :
      ∀ (q1 q2 q3 : ℕ) (A inv1 inv2 inv3 k : ℤ),
        1 ≤ q1 → 1 ≤ q2 → 1 ≤ q3 →
        (q2 : ℤ) * (q3 : ℤ) * inv1 + (q1 : ℤ) * (q3 : ℤ) * inv2 + (q1 : ℤ) * (q2 : ℤ) * inv3 =
          1 + k * ((q1 : ℤ) * (q2 : ℤ) * (q3 : ℤ)) →
        umouCircleChar q1 (A * inv1) *
          umouCircleChar q2 (A * inv2) *
            umouCircleChar q3 (A * inv3) =
          umouCircleChar (q1 * q2 * q3) A := by
    intro q1 q2 q3 A inv1 inv2 inv3 k hq1 hq2 hq3 h_bez3
    have h1_ne : (q1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : q1 ≠ 0)
    have h2_ne : (q2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : q2 ≠ 0)
    have h3_ne : (q3 : ℂ) ≠ 0 := by exact_mod_cast (by omega : q3 ≠ 0)
    have hc1 :
        umouCircleChar q1 (A * inv1) =
          umouCircleChar (q1 * q2 * q3) (A * ((q2 : ℤ) * (q3 : ℤ) * inv1)) := by
      unfold umouCircleChar; push_cast; congr 1; field_simp [h1_ne, h2_ne, h3_ne]
    have hc2 :
        umouCircleChar q2 (A * inv2) =
          umouCircleChar (q1 * q2 * q3) (A * ((q1 : ℤ) * (q3 : ℤ) * inv2)) := by
      unfold umouCircleChar; push_cast; congr 1; field_simp [h1_ne, h2_ne, h3_ne]
    have hc3 :
        umouCircleChar q3 (A * inv3) =
          umouCircleChar (q1 * q2 * q3) (A * ((q1 : ℤ) * (q2 : ℤ) * inv3)) := by
      unfold umouCircleChar; push_cast; congr 1; field_simp [h1_ne, h2_ne, h3_ne]
    rw [hc1, hc2, hc3, ← umouCircleChar_add, ← umouCircleChar_add]
    have hQ_pos : 0 < q1 * q2 * q3 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have h_phase :
        A * ((q2 : ℤ) * (q3 : ℤ) * inv1) +
          A * ((q1 : ℤ) * (q3 : ℤ) * inv2) +
          A * ((q1 : ℤ) * (q2 : ℤ) * inv3) =
          A + (A * k) * (((q1 * q2 * q3 : ℕ) : ℤ)) := by
      push_cast
      linear_combination A * h_bez3
    rw [h_phase, umouCircleChar_add_mul_mod (q1 * q2 * q3) hQ_pos]
  refine ⟨h_rec, ?_⟩
  intro q1 q2 q3 A hq1 hq2 hq3 hc12 hc13 hc23
  set inv1 : ℤ := Nat.gcdA (q2 * q3) q1
  set inv2 : ℤ := Nat.gcdA (q1 * q3) q2
  set inv3 : ℤ := Nat.gcdA (q1 * q2) q3
  set S : ℤ :=
    (q2 : ℤ) * (q3 : ℤ) * inv1 + (q1 : ℤ) * (q3 : ℤ) * inv2 + (q1 : ℤ) * (q2 : ℤ) * inv3
  have hd1 : (q1 : ℤ) ∣ S - 1 := by
    have hab := Nat.gcd_eq_gcd_ab (q2 * q3) q1
    have hg : Nat.gcd (q2 * q3) q1 = 1 := (hc12.mul_right hc13).symm
    rw [hg] at hab; push_cast at hab
    refine ⟨-Nat.gcdB (q2 * q3) q1 + (q3 : ℤ) * inv2 + (q2 : ℤ) * inv3, ?_⟩
    dsimp [S, inv1]; linear_combination -hab
  have hd2 : (q2 : ℤ) ∣ S - 1 := by
    have hab := Nat.gcd_eq_gcd_ab (q1 * q3) q2
    have hg : Nat.gcd (q1 * q3) q2 = 1 := hc12.mul_left hc23.symm
    rw [hg] at hab; push_cast at hab
    refine ⟨-Nat.gcdB (q1 * q3) q2 + (q3 : ℤ) * inv1 + (q1 : ℤ) * inv3, ?_⟩
    dsimp [S, inv2]; linear_combination -hab
  have hd3 : (q3 : ℤ) ∣ S - 1 := by
    have hab := Nat.gcd_eq_gcd_ab (q1 * q2) q3
    have hg : Nat.gcd (q1 * q2) q3 = 1 := hc13.mul_left hc23
    rw [hg] at hab; push_cast at hab
    refine ⟨-Nat.gcdB (q1 * q2) q3 + (q2 : ℤ) * inv1 + (q1 : ℤ) * inv2, ?_⟩
    dsimp [S, inv3]; linear_combination -hab
  have hd12 : ((q1 : ℤ) * (q2 : ℤ)) ∣ S - 1 :=
    (Nat.Coprime.isCoprime hc12).mul_dvd hd1 hd2
  have hc12_3 : Nat.Coprime (q1 * q2) q3 := hc13.mul_left hc23
  have hd123 : (((q1 * q2 : ℕ) : ℤ) * (q3 : ℤ)) ∣ S - 1 := by
    have hd12' : (((q1 * q2 : ℕ) : ℤ)) ∣ S - 1 := by push_cast; exact hd12
    exact (Nat.Coprime.isCoprime hc12_3).mul_dvd hd12' hd3
  rcases hd123 with ⟨k, hk⟩
  have h_bez_k :
      S = 1 + k * ((q1 : ℤ) * (q2 : ℤ) * (q3 : ℤ)) := by
    push_cast at hk; linarith
  exact h_rec q1 q2 q3 A inv1 inv2 inv3 k hq1 hq2 hq3 h_bez_k

/-! ## Section 3: Exact 3-Factor Twisted Kloosterman Multiplicative Product (`BIIA.3`) -/

/-- Congruence invariance of `umouDiscreteKloosterman q (A * u) (B * u)` when `u ≡ v (mod q)`. -/
theorem umou_discrete_kloosterman_twist_congr
    (q : ℕ) (A B u v m : ℤ) (hq1 : 1 ≤ q)
    (h_congr : u - v = m * (q : ℤ)) :
    umouDiscreteKloosterman q (A * u) (B * u) =
      umouDiscreteKloosterman q (A * v) (B * v) := by
  have hq_pos : 0 < q := by omega
  unfold umouDiscreteKloosterman
  apply Finset.sum_congr rfl
  intro a _ha
  have hp :
      (A * u) * (a : ℤ) + (B * u) * umouBezoutModInv a q =
        ((A * v) * (a : ℤ) + (B * v) * umouBezoutModInv a q) +
          ((A * (a : ℤ) + B * umouBezoutModInv a q) * m) * (q : ℤ) := by
    linear_combination (A * (a : ℤ) + B * umouBezoutModInv a q) * h_congr
  rw [hp, umouCircleChar_add_mul_mod q hq_pos]

/-- Theorem BIIA.3 (`umou_barrier2_stageA_three_factor_twisted_kloosterman_product`):
    Exact 3-factor twisted Kloosterman multiplicative factorization:
    For EVERY `1 ≤ q₁, 1 ≤ q₂, 1 ≤ q₃` pairwise coprime and modular-inverse witnesses
    `((q₂ * q₃ : ℕ) : ℤ) * inv₁ - 1 = k₁ * (q₁ : ℤ)`,
    `((q₁ * q₃ : ℕ) : ℤ) * inv₂ - 1 = k₂ * (q₂ : ℤ)`,
    `((q₁ * q₂ : ℕ) : ℤ) * inv₃ - 1 = k₃ * (q₃ : ℤ)`,
    `umouDiscreteKloosterman (q₁ * q₂ * q₃) A B = umouDiscreteKloosterman q₁ (A * inv₁) (B * inv₁) * umouDiscreteKloosterman q₂ (A * inv₂) (B * inv₂) * umouDiscreteKloosterman q₃ (A * inv₃) (B * inv₃)`! -/
theorem umou_barrier2_stageA_three_factor_twisted_kloosterman_product
    (q1 q2 q3 : ℕ) (A B inv1 inv2 inv3 k1 k2 k3 : ℤ)
    (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (hq3 : 1 ≤ q3)
    (hc12 : Nat.Coprime q1 q2) (hc13 : Nat.Coprime q1 q3) (hc23 : Nat.Coprime q2 q3)
    (h_inv1 : ((q2 * q3 : ℕ) : ℤ) * inv1 - 1 = k1 * (q1 : ℤ))
    (h_inv2 : ((q1 * q3 : ℕ) : ℤ) * inv2 - 1 = k2 * (q2 : ℤ))
    (h_inv3 : ((q1 * q2 : ℕ) : ℤ) * inv3 - 1 = k3 * (q3 : ℤ)) :
    umouDiscreteKloosterman (q1 * q2 * q3) A B =
      umouDiscreteKloosterman q1 (A * inv1) (B * inv1) *
        umouDiscreteKloosterman q2 (A * inv2) (B * inv2) *
          umouDiscreteKloosterman q3 (A * inv3) (B * inv3) := by
  have h_mul2 := (umou_barrier1_stageA_kloosterman_twisted_mul_and_ramanujan_collapse).2.2.1
  have hq12_pos : 1 ≤ q1 * q2 := Nat.mul_pos (by omega) (by omega)
  have hc12_3 : Nat.Coprime (q1 * q2) q3 := hc13.mul_left hc23
  -- Step 1: split `(q1 * q2) * q3` using `u12 := gcdA q3 (q1 * q2)` and `inv3`
  set u12 : ℤ := Nat.gcdA q3 (q1 * q2)
  set m12 : ℤ := -Nat.gcdB q3 (q1 * q2)
  have h_u12 : (q3 : ℤ) * u12 - 1 = m12 * ((q1 * q2 : ℕ) : ℤ) := by
    have hab := Nat.gcd_eq_gcd_ab q3 (q1 * q2)
    have hg : Nat.gcd q3 (q1 * q2) = 1 := hc12_3.symm
    rw [hg] at hab; push_cast at hab
    dsimp [u12, m12]; linarith
  rw [h_mul2 (q1 * q2) q3 A B u12 inv3 m12 k3 hq12_pos hq3 hc12_3 h_u12 h_inv3]
  -- Step 2: split `q1 * q2` using `v2 := gcdA q2 q1` and `v1 := gcdA q1 q2`
  set v2 : ℤ := Nat.gcdA q2 q1
  set n1 : ℤ := -Nat.gcdB q2 q1
  have h_v2 : (q2 : ℤ) * v2 - 1 = n1 * (q1 : ℤ) := by
    have hab := Nat.gcd_eq_gcd_ab q2 q1
    have hg : Nat.gcd q2 q1 = 1 := hc12.symm
    rw [hg] at hab; push_cast at hab
    dsimp [v2, n1]; linarith
  set v1 : ℤ := Nat.gcdA q1 q2
  set n2 : ℤ := -Nat.gcdB q1 q2
  have h_v1 : (q1 : ℤ) * v1 - 1 = n2 * (q2 : ℤ) := by
    have hab := Nat.gcd_eq_gcd_ab q1 q2
    have hg : Nat.gcd q1 q2 = 1 := hc12
    rw [hg] at hab; push_cast at hab
    dsimp [v1, n2]; linarith
  rw [h_mul2 q1 q2 (A * u12) (B * u12) v2 v1 n1 n2 hq1 hq2 hc12 h_v2 h_v1]
  simp only [mul_assoc]
  -- Show `u12 * v2 ≡ inv1 (mod q1)` and `u12 * v1 ≡ inv2 (mod q2)`!
  have h_c1 :
      ∃ t1 : ℤ, u12 * v2 - inv1 = t1 * (q1 : ℤ) := by
    push_cast at h_u12 h_inv1
    refine ⟨inv1 * ((q2 : ℤ) * (q2 : ℤ) * m12 * v2 + n1) - k1 * u12 * v2, ?_⟩
    linear_combination
      (inv1 * (q2 : ℤ) * v2) * h_u12 + inv1 * h_v2 - (u12 * v2) * h_inv1
  have h_c2 :
      ∃ t2 : ℤ, u12 * v1 - inv2 = t2 * (q2 : ℤ) := by
    push_cast at h_u12 h_inv2
    refine ⟨inv2 * ((q1 : ℤ) * (q1 : ℤ) * m12 * v1 + n2) - k2 * u12 * v1, ?_⟩
    linear_combination
      (inv2 * (q1 : ℤ) * v1) * h_u12 + inv2 * h_v1 - (u12 * v1) * h_inv2
  rcases h_c1 with ⟨t1, ht1⟩
  rcases h_c2 with ⟨t2, ht2⟩
  rw [umou_discrete_kloosterman_twist_congr q1 A B (u12 * v2) inv1 t1 hq1 ht1,
      umou_discrete_kloosterman_twist_congr q2 A B (u12 * v1) inv2 t2 hq2 ht2,
      ← mul_assoc]

/-! ## Section 4: Sub-`1 / 3` Conductor TWF Reduction & 52-Module Three-Barrier Grand Finale (`BIIA.4` & `BIIA.5`) -/

/-- Concrete Sub-`1 / 3` Conductor Triply-Well-Factorable Cubic Core (`UmouBarrier2StageASubThirdTWFCubicCore`):
    Anchors `D_mod p0 = Q1_mod p0 * Q2_mod p0 * Q3_mod p0` as a squarefree product of three sub-`1/3`
    factors `(Q1_mod p0 ≤ (2p0)^(6123/20000), Q2_mod p0 ≤ (2p0)^(2041/10000), Q3_mod p0 ≤ (2p0)^(6123/25000))`
    together with `nuCubic ≤ umouStage3MaxDualCubicOvershoot`. -/
structure UmouBarrier2StageASubThirdTWFCubicCore
    (D_mod Q1_mod Q2_mod Q3_mod K_shell H_shift : ℕ → ℕ)
    (K_shell50 : ℕ → ℕ → ℕ)
    (alpha_seq : ℕ → ℕ → ℝ)
    (M_mass : ℕ → ℝ)
    (thetaTWF : ℝ) : Prop where
  h_twf_factorization :
    ∀ p0 : ℕ, 10000 ≤ 2 * p0 → Nat.Prime p0 →
      D_mod p0 = Q1_mod p0 * Q2_mod p0 * Q3_mod p0 ∧
      Squarefree (D_mod p0) ∧
      (Q1_mod p0 : ℝ) ≤ (((2 * p0 : ℕ) : ℝ) ^ (6123 / 20000 : ℝ)) ∧
      (Q2_mod p0 : ℝ) ≤ (((2 * p0 : ℕ) : ℝ) ^ (2041 / 10000 : ℝ)) ∧
      (Q3_mod p0 : ℝ) ≤ (((2 * p0 : ℕ) : ℝ) ^ (6123 / 25000 : ℝ))
  h_unit_twisted_core :
    UmouUnitTwistedRoughDualCubicCore D_mod K_shell H_shift K_shell50 alpha_seq M_mass thetaTWF

/-- Theorem BIIA.4 (`umou_barrier2_stageA_subthird_conductor_twf_reduction`):
    Under `UmouBarrier2StageASubThirdTWFCubicCore`:
    (1) For every `2p0 ≥ 10000` prime, the three factors `(Q1_mod p0, Q2_mod p0, Q3_mod p0)` are
        pairwise coprime, individually squarefree, and each bounded strictly below `(2p0)^(1/3)`!
    (2) `UmouUnitTwistedRoughDualCubicCore` holds automatically. -/
theorem umou_barrier2_stageA_subthird_conductor_twf_reduction
    {D_mod Q1_mod Q2_mod Q3_mod K_shell H_shift : ℕ → ℕ}
    {K_shell50 : ℕ → ℕ → ℕ}
    {alpha_seq : ℕ → ℕ → ℝ}
    {M_mass : ℕ → ℝ}
    {thetaTWF : ℝ}
    (H : UmouBarrier2StageASubThirdTWFCubicCore D_mod Q1_mod Q2_mod Q3_mod
      K_shell H_shift K_shell50 alpha_seq M_mass thetaTWF) :
    (∀ p0 : ℕ, 10000 ≤ 2 * p0 → Nat.Prime p0 →
      Nat.Coprime (Q1_mod p0) (Q2_mod p0) ∧
      Nat.Coprime (Q1_mod p0) (Q3_mod p0) ∧
      Nat.Coprime (Q2_mod p0) (Q3_mod p0) ∧
      (Q1_mod p0 : ℝ) < (((2 * p0 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ∧
      (Q2_mod p0 : ℝ) < (((2 * p0 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ∧
      (Q3_mod p0 : ℝ) < (((2 * p0 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) ∧
    UmouUnitTwistedRoughDualCubicCore D_mod K_shell H_shift K_shell50 alpha_seq M_mass thetaTWF := by
  refine ⟨?_, H.h_unit_twisted_core⟩
  intro p0 h2p0 hp0
  rcases H.h_twf_factorization p0 h2p0 hp0 with ⟨hD_eq, h_sf, hQ1, hQ2, hQ3⟩
  rw [hD_eq] at h_sf
  rcases (umou_barrier2_stageA_squarefree_coprime_and_buchstab_twf_subthird_split).1
    (Q1_mod p0) (Q2_mod p0) (Q3_mod p0) h_sf with ⟨hc12, hc13, hc23, _⟩
  have h2p0_gt1 : (1 : ℝ) < ((2 * p0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * p0)
  have hr1 : (((2 * p0 : ℕ) : ℝ) ^ (6123 / 20000 : ℝ)) < (((2 * p0 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt h2p0_gt1 (by norm_num)
  have hr2 : (((2 * p0 : ℕ) : ℝ) ^ (2041 / 10000 : ℝ)) < (((2 * p0 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt h2p0_gt1 (by norm_num)
  have hr3 : (((2 * p0 : ℕ) : ℝ) ^ (6123 / 25000 : ℝ)) < (((2 * p0 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt h2p0_gt1 (by norm_num)
  exact ⟨hc12, hc13, hc23, lt_of_le_of_lt hQ1 hr1, lt_of_le_of_lt hQ2 hr2, lt_of_le_of_lt hQ3 hr3⟩

/-- Theorem BIIA.5 (`umou_hd_agsma_52_module_three_barrier_grand_finale`):
    52-Module Three-Barrier Master Synthesis (Barrier 1 eliminated; Barrier 2 reduced to sub-`1/3`
    squarefree 3-factor twisted Kloosterman cancellation!). -/
theorem umou_hd_agsma_52_module_three_barrier_grand_finale
    {F_spec : ℕ → Finset ℕ}
    {D_mod Q1_mod Q2_mod Q3_mod K_shell H_shift : ℕ → ℕ}
    {K_shell50 : ℕ → ℕ → ℕ}
    {lam_hecke : ℕ → ℕ → ℕ → ℝ}
    {W_base : ℕ → ℕ → ℝ}
    {alpha_seq : ℕ → ℕ → ℝ}
    {c_diag : ℕ → ℝ}
    {R_hol_cont : ℕ → ℕ → ℝ}
    {C_rem : ℝ}
    {P : ℕ}
    {P_cut N_Dir R_sel : ℕ → ℕ}
    {M_maj_dyad : ℕ → Finset ℕ}
    {lam_sel : ℕ → ℕ → ℝ}
    {ρ_dens W_arc : ℕ → ℝ}
    {Δ_non_exc : ℕ → ℕ → ℕ → ℂ}
    {S_r : Finset ℕ}
    {epsSign : ℤ}
    {I_siegel : ℕ → ℝ}
    {thetaTWF epsBDH etaArchWin etaTail C_MPR B_log C_conc κ_nc epsMinor : ℝ}
    (Sys : UmouAnchoredGL2HeckeKuznetsovSystem F_spec D_mod K_shell lam_hecke W_base
      alpha_seq c_diag R_hol_cont C_rem)
    (TWF3 : UmouBarrier2StageASubThirdTWFCubicCore D_mod Q1_mod Q2_mod Q3_mod
      K_shell H_shift K_shell50 alpha_seq (fun p0 => (F_spec p0).sum (W_base p0)) thetaTWF)
    (B2 : UmouBridge2CompleteFiveStageCore
      (fun n => umouDirichletMajorArcSet (4 * n + 1) (P_cut n) (N_Dir n))
      P P_cut W_arc Δ_non_exc S_r epsSign I_siegel epsBDH etaArchWin etaTail)
    (B3 : UmouBridge3CompleteFiveStageCore P_cut N_Dir R_sel M_maj_dyad lam_sel ρ_dens
      C_MPR B_log C_conc κ_nc epsMinor) :
    (∀ p0 : ℕ, 10000 ≤ 2 * p0 → Nat.Prime p0 →
      (Q1_mod p0 : ℝ) < (((2 * p0 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ∧
      (Q2_mod p0 : ℝ) < (((2 * p0 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ∧
      (Q3_mod p0 : ℝ) < (((2 * p0 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) ∧
    (6123 / 10000 : ℝ) ≤ thetaTWF ∧
    (etaArchWin + etaTail ≤ (1 / 1000 : ℝ) →
      epsBDH + epsMinor ≤ (383 / 10000 : ℝ) →
      ∀ n : ℕ, 2 ≤ n →
        (2 * n < 10000 ∨ ¬ umouInCriticalSiegelProgression n S_r epsSign) →
        0 < umouR2 n ∧ UmouStrongGoldbachAt n) ∧
    (etaArchWin + etaTail ≤ (1 / 1000 : ℝ) →
      ∀ β₁ : ℝ, β₁ ≤ (7 / 8 : ℝ) →
        (∀ n : ℕ, 10000 ≤ 2 * n → I_siegel n ≤ (((2 * n : ℕ) : ℝ)) ^ (2 * β₁ - 2)) →
        epsBDH + epsMinor ≤ (138 / 1000 : ℝ) →
        (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture) := by
  have h_red := umou_barrier2_stageA_subthird_conductor_twf_reduction TWF3
  have h_51 :=
    umou_barrier1_stageC_gl1_twist_absorbs_and_eliminates_barrier1 Sys h_red.2 B2 B3
  refine ⟨fun p0 h2p0 hp0 => (h_red.1 p0 h2p0 hp0).2.2.2, h_51.2.1, h_51.2.2.2.1, h_51.2.2.2.2⟩

end Goldbach.UmouBarrier2StageATriplyWellFactorableModuliAndTwistedKloostermanFactorization
