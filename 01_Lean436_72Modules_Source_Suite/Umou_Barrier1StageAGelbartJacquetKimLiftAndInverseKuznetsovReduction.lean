module

public import Umou_Bridge3Stage5AntiVacuityMetaAuditAndThreeBridgeGrandFinale

@[expose] public section

namespace Goldbach.UmouBarrier1StageAGelbartJacquetKimLiftAndInverseKuznetsovReduction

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

/-!
# Module 49: Barrier 1 Stage I-A — Gelbart–Jacquet / Kim Chebyshev–Euler Polynomial Lifts (`Sym²` GL(3) & `Sym⁴` GL(5)), Hecke Triple-Product Zero-Diagonal Linearization, Twisted Kloosterman Multiplicativity & Ramified Prime-Power Annihilation (`S(A, B; p0^k) = 0` for `k ≥ 2`), and Exact `↔` Reduction of `Sym² / Sym⁴` Spectral Uniformity to `ι`-Free Degenerate Kloosterman Bounds (`Umou_Barrier1StageAGelbartJacquetKimLiftAndInverseKuznetsovReduction.lean`)
-/

/-! ## Section 1: Chebyshev `U_m` Polynomials, All-Order Hecke Isomorphism `λ_j(p^m) = U_m(λ_j(p))` & `GL(3) / GL(5)` Euler Factor Identities (`BIA.1`) -/

/-- Chebyshev polynomials of the second kind in trace normalization (`U_0(x) = 1`, `U_1(x) = x`,
    `U_{m+2}(x) = x * U_{m+1}(x) - U_m(x)`), matching the unramified GL(2) Hecke prime-power algebra. -/
def umouChebyshevU : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | m + 2, x => x * umouChebyshevU (m + 1) x - umouChebyshevU m x

/-- Theorem BIA.1 (`umou_barrier1_stageA_chebyshev_sym2_sym4_euler_factor_identities`):
    (1) **All-Order Hecke–Chebyshev Isomorphism**: Under `UmouIsGL2HeckeEigenfamily D lam`, for EVERY
        `j`, unramified prime `p ∤ D`, and EVERY `m : ℕ`, `lam j (p ^ m) = umouChebyshevU m (lam j p)`;
    (2) **GL(3) Gelbart–Jacquet `Sym²` Degree-3 Euler Factor Factorization**:
        `1 - U_2(x) T + U_2(x) T² - T³ = (1 - T)(1 - (x² - 2) T + T²)`;
    (3) **GL(5) Kim `Sym⁴` Self-Dual Degree-5 Euler Factor & Tensor-Product Linearizations**:
        - `x⁴ = 2 * U_0(x) + 3 * U_2(x) + U_4(x)`;
        - `U_2(x)² = U_0(x) + U_2(x) + U_4(x)` (`Sym² ⊗ Sym² = 1 ⊕ Sym² ⊕ Sym⁴`);
        - `U_4(x) * U_2(x) = U_2(x) + U_4(x) + U_6(x)` and under `UmouIsGL2HeckeEigenfamily`,
          `lam j (p ^ 6) + lam j (p ^ 2) = umouChebyshevU 6 (lam j p) + umouChebyshevU 2 (lam j p)`;
        - Degree-5 self-dual reciprocal polynomial factorization:
          `1 - a_1 T + a_2 T² - a_2 T³ + a_1 T⁴ - T⁵ = (1 - T)(1 + (1 - a_1) T + (1 - a1 + a2) T² + (1 - a1) T³ + T⁴)`. -/
theorem umou_barrier1_stageA_chebyshev_sym2_sym4_euler_factor_identities :
    (∀ {ι : Type*} (D : ℕ) (lam : ι → ℕ → ℝ),
      UmouIsGL2HeckeEigenfamily D lam →
      ∀ (j : ι) (p : ℕ), Nat.Prime p → ¬ (p ∣ D) →
        (∀ m : ℕ, lam j (p ^ m) = umouChebyshevU m (lam j p)) ∧
        lam j (p ^ 6) + lam j (p ^ 2) =
          umouChebyshevU 6 (lam j p) + umouChebyshevU 2 (lam j p)) ∧
    (∀ x T : ℝ,
      1 - umouChebyshevU 2 x * T + umouChebyshevU 2 x * (T ^ 2) - (T ^ 3) =
        (1 - T) * (1 - (x ^ 2 - 2) * T + (T ^ 2)) ∧
      x ^ 4 = 2 * umouChebyshevU 0 x + 3 * umouChebyshevU 2 x + umouChebyshevU 4 x ∧
      (umouChebyshevU 2 x) ^ 2 =
        umouChebyshevU 0 x + umouChebyshevU 2 x + umouChebyshevU 4 x ∧
      umouChebyshevU 4 x * umouChebyshevU 2 x =
        umouChebyshevU 2 x + umouChebyshevU 4 x + umouChebyshevU 6 x) ∧
    (∀ a1 a2 T : ℝ,
      1 - a1 * T + a2 * (T ^ 2) - a2 * (T ^ 3) + a1 * (T ^ 4) - (T ^ 5) =
        (1 - T) * (1 + (1 - a1) * T + (1 - a1 + a2) * (T ^ 2) + (1 - a1) * (T ^ 3) + (T ^ 4))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι D lam H j p hp h_unram
    have h_all : ∀ m : ℕ, lam j (p ^ m) = umouChebyshevU m (lam j p) := by
      intro m
      induction m using Nat.twoStepInduction with
      | zero =>
        rw [pow_zero, H.h_norm j]
        rfl
      | one =>
        rw [pow_one]
        rfl
      | more m ih0 ih1 =>
        rw [H.h_hecke_rec j p m hp h_unram, ih0, ih1]
        rfl
    exact ⟨h_all, by rw [h_all 6, h_all 2]⟩
  · intro x T
    have h0 : umouChebyshevU 0 x = 1 := rfl
    have h2 : umouChebyshevU 2 x = x * x - 1 := rfl
    have h4 : umouChebyshevU 4 x = x * (x * (x * x - 1) - x) - (x * x - 1) := rfl
    have h5 : umouChebyshevU 5 x =
        x * (x * (x * (x * x - 1) - x) - (x * x - 1)) - (x * (x * x - 1) - x) := rfl
    have h6 : umouChebyshevU 6 x =
        x * umouChebyshevU 5 x - umouChebyshevU 4 x := rfl
    rw [h6, h5, h4, h2, h0]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · intro a1 a2 T
    ring

/-! ## Section 2: Unramified Hecke Triple-Product Linearization & Identical Zero Inverse-Kuznetsov Diagonal (`BIA.2`) -/

/-- Full unramified GL(2) Hecke multiplicativity structure extending `UmouIsGL2HeckeEigenfamily`:
    adds the standard GL(2) divisor-expansion product rule
    `λ_j(m₁) λ_j(m₂) = ∑_{d ∣ gcd(m₁, m₂)} λ_j((m₁ * m₂) / d²)` for `m₁, m₂` coprime to level `D`. -/
structure UmouHasUnramifiedGL2HeckeMul
    {ι : Type*} (D : ℕ) (lam : ι → ℕ → ℝ) : Prop where
  h_eigen :
    UmouIsGL2HeckeEigenfamily D lam
  h_hecke_mul :
    ∀ (j : ι) (m1 m2 : ℕ),
      1 ≤ m1 → 1 ≤ m2 → Nat.Coprime m1 D → Nat.Coprime m2 D →
      lam j m1 * lam j m2 =
        (Nat.gcd m1 m2).divisors.sum (fun d => lam j ((m1 * m2) / (d * d)))

/-- Theorem BIA.2 (`umou_barrier1_stageA_hecke_triple_product_linearization_and_zero_diag`):
    For EVERY `1 ≤ m₁ < p0`, `1 ≤ m₂ < p0`, prime `p0 ∤ D`, and shift power `1 ≤ r`:
    (1) For every `d ∈ (Nat.gcd m₁ m₂).divisors`, `d * d ∣ m₁ * m₂`, `1 ≤ (m₁ * m₂) / (d * d)`,
        and `Nat.Coprime ((m₁ * m₂) / (d * d)) (p0 ^ r)`;
    (2) **Exact Triple-Product Linearization** (when `Nat.Coprime m₁ D` and `Nat.Coprime m₂ D`):
        `lam j m₁ * lam j m₂ * lam j (p0 ^ r) = ∑_{d ∣ gcd(m₁, m₂)} lam j (((m₁ * m₂) / (d * d)) * p0 ^ r) * lam j 1`;
    (3) **Identical Zero Inverse-Kuznetsov Diagonal**:
        For EVERY `d ∈ (Nat.gcd m₁ m₂).divisors` and `1 ≤ r`, `((m₁ * m₂) / (d * d)) * (p0 ^ r) ≠ 1`! -/
theorem umou_barrier1_stageA_hecke_triple_product_linearization_and_zero_diag
    {ι : Type*} (D : ℕ) (lam : ι → ℕ → ℝ)
    (H : UmouHasUnramifiedGL2HeckeMul D lam)
    (j : ι) (p0 m1 m2 r : ℕ)
    (hp0 : Nat.Prime p0)
    (hm1_pos : 1 ≤ m1) (hm1_lt : m1 < p0)
    (hm2_pos : 1 ≤ m2) (hm2_lt : m2 < p0)
    (hr1 : 1 ≤ r) :
    (∀ d ∈ (Nat.gcd m1 m2).divisors,
      d * d ∣ m1 * m2 ∧
      1 ≤ (m1 * m2) / (d * d) ∧
      Nat.Coprime ((m1 * m2) / (d * d)) (p0 ^ r) ∧
      ((m1 * m2) / (d * d)) * (p0 ^ r) ≠ 1) ∧
    (Nat.Coprime m1 D → Nat.Coprime m2 D →
      lam j m1 * lam j m2 * lam j (p0 ^ r) =
        (Nat.gcd m1 m2).divisors.sum (fun d =>
          lam j (((m1 * m2) / (d * d)) * (p0 ^ r)) * lam j 1)) := by
  have h_div_props :
      ∀ d ∈ (Nat.gcd m1 m2).divisors,
        d * d ∣ m1 * m2 ∧
        1 ≤ (m1 * m2) / (d * d) ∧
        Nat.Coprime ((m1 * m2) / (d * d)) (p0 ^ r) ∧
        ((m1 * m2) / (d * d)) * (p0 ^ r) ≠ 1 := by
    intro d hd
    have hd_gcd : d ∣ Nat.gcd m1 m2 := (Nat.mem_divisors.mp hd).1
    have hd_m1 : d ∣ m1 := dvd_trans hd_gcd (Nat.gcd_dvd_left m1 m2)
    have hd_m2 : d ∣ m2 := dvd_trans hd_gcd (Nat.gcd_dvd_right m1 m2)
    have hdd_dvd : d * d ∣ m1 * m2 := mul_dvd_mul hd_m1 hd_m2
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_m1 (by omega)
    have hdd_pos : 0 < d * d := Nat.mul_pos hd_pos hd_pos
    have hm12_pos : 0 < m1 * m2 := Nat.mul_pos (by omega) (by omega)
    have hq_pos : 1 ≤ (m1 * m2) / (d * d) :=
      Nat.div_pos (Nat.le_of_dvd hm12_pos hdd_dvd) hdd_pos
    have h_not_p0_m1 : ¬ (p0 ∣ m1) := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have h_not_p0_m2 : ¬ (p0 ∣ m2) := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have h_not_p0_q : ¬ (p0 ∣ (m1 * m2) / (d * d)) := by
      intro hp_dvd
      have h_eq := Nat.mul_div_cancel' hdd_dvd
      have hp_m12 : p0 ∣ m1 * m2 := by
        rw [← h_eq]
        exact dvd_mul_of_dvd_right hp_dvd (d * d)
      rcases hp0.dvd_mul.mp hp_m12 with h1 | h2
      · exact h_not_p0_m1 h1
      · exact h_not_p0_m2 h2
    have h_cop_p0 : Nat.Coprime p0 ((m1 * m2) / (d * d)) :=
      (hp0.coprime_iff_not_dvd).mpr h_not_p0_q
    have h_cop_pow : Nat.Coprime ((m1 * m2) / (d * d)) (p0 ^ r) :=
      h_cop_p0.symm.pow_right r
    have h_ne1 : ((m1 * m2) / (d * d)) * (p0 ^ r) ≠ 1 := by
      have hp0_ge2 : 2 ≤ p0 := hp0.two_le
      have hpow_ge2 : 2 ≤ p0 ^ r :=
        le_trans (by simpa using hp0_ge2) (Nat.pow_le_pow_right (by omega) hr1)
      have h_ge2 : 2 ≤ ((m1 * m2) / (d * d)) * (p0 ^ r) := by
        calc
          2 = 1 * 2 := by norm_num
          _ ≤ ((m1 * m2) / (d * d)) * (p0 ^ r) := Nat.mul_le_mul hq_pos hpow_ge2
      omega
    exact ⟨hdd_dvd, hq_pos, h_cop_pow, h_ne1⟩
  refine ⟨h_div_props, ?_⟩
  intro hcop1 hcop2
  rw [H.h_hecke_mul j m1 m2 hm1_pos hm2_pos hcop1 hcop2, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have h_cop := (h_div_props d hd).2.2.1
  rw [← H.h_eigen.h_coprime_mul j ((m1 * m2) / (d * d)) (p0 ^ r) h_cop,
    H.h_eigen.h_norm j, mul_one]

/-! ## Section 3: Kloosterman `(u, v)` Symmetry, Prime Collapse `S(A, B; p0) = -1`, Ramified Annihilation `S(A, B; p0^k) = 0` (`k ≥ 2`), and Coprime Twisted Multiplicativity (`BIA.3`) -/

/-- Canonical reduced-residue modular inverse map `invNat c a := ((umouBezoutModInv a c) % c).toNat` on `[0, c)`. -/
def umouReducedInvNat (c a : ℕ) : ℕ :=
  ((umouBezoutModInv a c) % (c : ℤ)).toNat

/-- Self-inverse involutive property of `umouReducedInvNat c` on `umouReducedResidues c` for `2 ≤ c`. -/
theorem umou_reduced_inv_nat_involutive
    (c : ℕ) (hc2 : 2 ≤ c) :
    (∀ a ∈ umouReducedResidues c,
      umouReducedInvNat c a ∈ umouReducedResidues c ∧
      ∃ k : ℤ, (a : ℤ) * (umouReducedInvNat c a : ℤ) - 1 = k * (c : ℤ)) ∧
    (∀ a ∈ umouReducedResidues c, umouReducedInvNat c (umouReducedInvNat c a) = a) := by
  have hc_z_pos : (0 : ℤ) < (c : ℤ) := by exact_mod_cast (by omega : 0 < c)
  have h_mem_and_inv :
      ∀ a ∈ umouReducedResidues c,
        umouReducedInvNat c a ∈ umouReducedResidues c ∧
        ∃ k : ℤ, (a : ℤ) * (umouReducedInvNat c a : ℤ) - 1 = k * (c : ℤ) := by
    intro a ha
    have h_bez := umou_bezout_mod_inv_spec c a ha
    set bz : ℤ := (umouBezoutModInv a c) % (c : ℤ)
    have hbz_nn : 0 ≤ bz := Int.emod_nonneg _ (ne_of_gt hc_z_pos)
    have hbz_lt : bz < (c : ℤ) := Int.emod_lt_of_pos _ hc_z_pos
    have h_cast_b : ((umouReducedInvNat c a : ℕ) : ℤ) = bz := by
      unfold umouReducedInvNat
      exact Int.toNat_of_nonneg hbz_nn
    have h_div_mod := Int.mul_ediv_add_emod (umouBezoutModInv a c) (c : ℤ)
    set qz : ℤ := (umouBezoutModInv a c) / (c : ℤ)
    have hm : bz = umouBezoutModInv a c - (c : ℤ) * qz := by linarith
    have h_cong2 :
        (a : ℤ) * (umouReducedInvNat c a : ℤ) - 1 =
          (-Nat.gcdB a c - (a : ℤ) * qz) * (c : ℤ) := by
      rw [h_cast_b, hm]
      linear_combination h_bez
    have hb_lt_c : umouReducedInvNat c a < c := by
      have h1 : ((umouReducedInvNat c a : ℕ) : ℤ) < (c : ℤ) := by rwa [h_cast_b]
      exact_mod_cast h1
    have hb_cop : Nat.Coprime (umouReducedInvNat c a) c := by
      set g : ℕ := Nat.gcd (umouReducedInvNat c a) c
      have hg_b : (g : ℤ) ∣ (umouReducedInvNat c a : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
      have hg_c : (g : ℤ) ∣ (c : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have hg_1 : (g : ℤ) ∣ 1 := by
        have h_one : (1 : ℤ) =
            (a : ℤ) * (umouReducedInvNat c a : ℤ) -
              (-Nat.gcdB a c - (a : ℤ) * qz) * (c : ℤ) := by
          linarith
        rw [h_one]
        exact dvd_sub (dvd_mul_of_dvd_right hg_b _) (dvd_mul_of_dvd_right hg_c _)
      have hg_nat1 : g ∣ 1 := Int.natCast_dvd_natCast.mp hg_1
      exact Nat.dvd_one.mp hg_nat1
    refine ⟨?_, ⟨-Nat.gcdB a c - (a : ℤ) * qz, h_cong2⟩⟩
    unfold umouReducedResidues
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt_c, hb_cop⟩
  refine ⟨h_mem_and_inv, ?_⟩
  intro a ha
  set b : ℕ := umouReducedInvNat c a
  rcases h_mem_and_inv a ha with ⟨hb_mem, k1, hk1⟩
  rcases h_mem_and_inv b hb_mem with ⟨hc_mem, k2, hk2⟩
  set a' : ℕ := umouReducedInvNat c b
  have ha_lt : a < c := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  have ha'_lt : a' < c := Finset.mem_range.mp (Finset.mem_filter.mp hc_mem).1
  have h_diff_dvd : (c : ℤ) ∣ (a' : ℤ) - (a : ℤ) := by
    refine ⟨(a' : ℤ) * (-k1) + (a : ℤ) * k2, ?_⟩
    dsimp [b, a'] at hk1 hk2 ⊢
    linear_combination (a : ℤ) * hk2 - (a' : ℤ) * hk1
  rcases h_diff_dvd with ⟨m, hm_eq⟩
  by_cases hm0 : m = 0
  · rw [hm0, mul_zero] at hm_eq
    omega
  · exfalso
    have hm_abs : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
    have h_abs_eq : |(a' : ℤ) - (a : ℤ)| = (c : ℤ) * |m| := by
      rw [hm_eq, abs_mul, abs_of_pos hc_z_pos]
    have h_ge : (c : ℤ) * 1 ≤ (c : ℤ) * |m| :=
      mul_le_mul_of_nonneg_left hm_abs (le_of_lt hc_z_pos)
    have h_lt : |(a' : ℤ) - (a : ℤ)| < (c : ℤ) := by
      rw [abs_lt]; omega
    linarith

/-- Unconditional `(u, v)` symmetry `S(u, v; c) = S(v, u; c)` for ALL `c : ℕ` and `u, v : ℤ`. -/
theorem umou_discrete_kloosterman_comm (c : ℕ) (u v : ℤ) :
    umouDiscreteKloosterman c u v = umouDiscreteKloosterman c v u := by
  by_cases hc0 : c = 0
  · subst hc0; simp [umouDiscreteKloosterman, umouReducedResidues]
  · by_cases hc1 : c = 1
    · subst hc1
      unfold umouDiscreteKloosterman
      apply Finset.sum_congr rfl
      intro a _ha
      have h1 : u * (a : ℤ) + v * umouBezoutModInv a 1 =
          0 + (u * (a : ℤ) + v * umouBezoutModInv a 1) * ((1 : ℕ) : ℤ) := by push_cast; ring
      have h2 : v * (a : ℤ) + u * umouBezoutModInv a 1 =
          0 + (v * (a : ℤ) + u * umouBezoutModInv a 1) * ((1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h2, umouCircleChar_add_mul_mod 1 (by decide), umouCircleChar_add_mul_mod 1 (by decide)]
    · have hc2 : 2 ≤ c := by omega
      have hc_pos : 0 < c := by omega
      rcases umou_reduced_inv_nat_involutive c hc2 with ⟨h_inv_mem, h_invol⟩
      have h_ind :=
        umou_discrete_kloosterman_inverse_independence c hc_pos u v
          (fun a => (umouReducedInvNat c a : ℤ))
          (fun a ha => (h_inv_mem a ha).2)
      rw [← h_ind]
      have h_ind2 :=
        umou_discrete_kloosterman_inverse_independence c hc_pos v u
          (fun b => (umouReducedInvNat c b : ℤ))
          (fun b hb => (h_inv_mem b hb).2)
      rw [← h_ind2]
      refine Finset.sum_nbij (umouReducedInvNat c) ?_ ?_ ?_ ?_
      · intro a ha; exact (h_inv_mem a ha).1
      · intro a1 ha1 a2 ha2 heq
        have h1 := h_invol a1 ha1
        have h2 := h_invol a2 ha2
        rw [← h1, ← h2, heq]
      · intro b hb
        exact ⟨umouReducedInvNat c b, (h_inv_mem b hb).1, h_invol b hb⟩
      · intro a ha
        rw [h_invol a ha]
        congr 1; ring

/-- When `(c : ℤ) ∣ A` and `Int.gcd B (c : ℤ) = 1` (`1 ≤ c`), `umouDiscreteKloosterman c A B = (μ(c) : ℂ)`. -/
theorem umou_discrete_kloosterman_dvd_left_coprime_right_eq_moebius
    (c : ℕ) (A B : ℤ)
    (hc1 : 1 ≤ c)
    (hA_dvd : (c : ℤ) ∣ A)
    (hB_cop : Int.gcd B (c : ℤ) = 1) :
    umouDiscreteKloosterman c A B = (ArithmeticFunction.moebius c : ℂ) := by
  have hc_pos : 0 < c := by omega
  rw [umou_discrete_kloosterman_comm c A B]
  rcases hA_dvd with ⟨kA, rfl⟩
  have h_collapse :
      umouDiscreteKloosterman c B ((c : ℤ) * kA) = umouDiscreteKloosterman c B 0 := by
    unfold umouDiscreteKloosterman
    apply Finset.sum_congr rfl
    intro a _ha
    have hm :
        B * (a : ℤ) + ((c : ℤ) * kA) * umouBezoutModInv a c =
          (B * (a : ℤ) + 0 * umouBezoutModInv a c) + (kA * umouBezoutModInv a c) * (c : ℤ) := by
      ring
    rw [hm, umouCircleChar_add_mul_mod c hc_pos]
  rw [h_collapse]
  have h_neg : B = -(-B) := by ring
  conv_lhs => rw [h_neg]
  rw [(umou_stage5_discrete_kloosterman_real_and_ramanujan_identities).2.1 c (-B)]
  set m_pos : ℕ := ((-B) % (c : ℤ)).toNat
  obtain ⟨qB, hqB⟩ : ∃ qB : ℤ, (-B) / (c : ℤ) = qB := ⟨(-B) / (c : ℤ), rfl⟩
  have hc_z_pos : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc_pos
  have hm_nn : 0 ≤ (-B) % (c : ℤ) := Int.emod_nonneg _ (ne_of_gt hc_z_pos)
  have hm_cast : (m_pos : ℤ) = (-B) % (c : ℤ) := Int.toNat_of_nonneg hm_nn
  have hd_negB := Int.mul_ediv_add_emod (-B) (c : ℤ)
  have h_negB_eq : -B = (c : ℤ) * qB + (m_pos : ℤ) := by
    rw [hm_cast, ← hqB]; linarith
  have h_ram_per :
      umouRamanujanComplex c (-B) = umouRamanujanComplex c ((m_pos : ℕ) : ℤ) := by
    unfold umouRamanujanComplex
    apply Finset.sum_congr rfl
    intro a _ha
    have h_phase :
        -((a : ℤ) * (-B)) =
          -((a : ℤ) * (m_pos : ℤ)) + (-((a : ℤ) * qB)) * (c : ℤ) := by
      rw [h_negB_eq]; ring
    rw [h_phase, umouCircleChar_add_mul_mod c hc_pos]
  rw [h_ram_per, umou_ramanujan_complex_eq_kluyver_int c m_pos hc1]
  have h_cop_m : Nat.Coprime c m_pos := by
    set g : ℕ := Nat.gcd c m_pos
    have hg_c : (g : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hg_m : (g : ℤ) ∣ (m_pos : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hg_B : (g : ℤ) ∣ B := by
      have hB_eq : B = -((c : ℤ) * qB + (m_pos : ℤ)) := by linarith
      rw [hB_eq]
      exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left hg_c _) hg_m)
    have hg_absB : g ∣ B.natAbs := Int.natCast_dvd.mp hg_B
    have hg_natc : g ∣ c := Nat.gcd_dvd_left c m_pos
    have hg_dvd_gcd : g ∣ Nat.gcd B.natAbs c := Nat.dvd_gcd hg_absB hg_natc
    have h_gcd_eq : Nat.gcd B.natAbs c = 1 := by
      unfold Int.gcd at hB_cop
      rwa [Int.natAbs_natCast] at hB_cop
    rw [h_gcd_eq] at hg_dvd_gcd
    exact Nat.dvd_one.mp hg_dvd_gcd
  unfold umouRamanujanInt
  have h_gcd1 : Nat.gcd c m_pos = 1 := h_cop_m
  rw [h_gcd1, Nat.divisors_one]
  simp

/-- Theorem BIA.3 (`umou_barrier1_stageA_kloosterman_twisted_mul_and_ramanujan_collapse`):
    Unconditional arithmetic reduction of `umouDiscreteKloosterman`:
    (1) **Prime Modulus Collapse**: For every prime `p0`, `(p0 : ℤ) ∣ A`, and `Int.gcd B (p0 : ℤ) = 1`,
        `umouDiscreteKloosterman p0 A B = -1`;
    (2) **Ramified Prime-Power Annihilation (`k ≥ 2`)**: For every prime `p0`, `2 ≤ k`,
        `((p0 ^ k : ℕ) : ℤ) ∣ A`, and `Int.gcd B (p0 : ℤ) = 1`,
        `umouDiscreteKloosterman (p0 ^ k) A B = 0` **identically**!
    (3) **Coprime Twisted Multiplicativity**: For every `1 ≤ q₁, 1 ≤ q₂` with `Nat.Coprime q₁ q₂`
        and modular-inverse witnesses `(q₂ : ℤ) * inv2 - 1 = k₁ * (q₁ : ℤ)` and
        `(q₁ : ℤ) * inv1 - 1 = k₂ * (q₂ : ℤ)`,
        `umouDiscreteKloosterman (q₁ * q₂) A B = umouDiscreteKloosterman q₁ (A * inv2) (B * inv2) * umouDiscreteKloosterman q₂ (A * inv1) (B * inv1)`;
    (4) **Ramified Dispersion Modulus Corollary (`p0² ∣ c ⟹ 0`)**:
        For every odd prime `2 < p0`, `1 ≤ m₁ < p0`, `m₂ : ℕ`, `1 ≤ c'`, `Nat.Coprime c' p0`,
        and `2 ≤ k ≤ r`, `umouDiscreteKloosterman (c' * (p0 ^ k)) (2 * (m₁ : ℤ)) (2 * (m₂ : ℤ) * ((p0 ^ r : ℕ) : ℤ)) = 0`! -/
theorem umou_barrier1_stageA_kloosterman_twisted_mul_and_ramanujan_collapse :
    (∀ (p0 : ℕ) (A B : ℤ),
      Nat.Prime p0 → (p0 : ℤ) ∣ A → Int.gcd B (p0 : ℤ) = 1 →
      umouDiscreteKloosterman p0 A B = -1) ∧
    (∀ (p0 k : ℕ) (A B : ℤ),
      Nat.Prime p0 → 2 ≤ k → ((p0 ^ k : ℕ) : ℤ) ∣ A → Int.gcd B (p0 : ℤ) = 1 →
      umouDiscreteKloosterman (p0 ^ k) A B = 0) ∧
    (∀ (q1 q2 : ℕ) (A B inv2 inv1 k1 k2 : ℤ),
      1 ≤ q1 → 1 ≤ q2 → Nat.Coprime q1 q2 →
      (q2 : ℤ) * inv2 - 1 = k1 * (q1 : ℤ) →
      (q1 : ℤ) * inv1 - 1 = k2 * (q2 : ℤ) →
      umouDiscreteKloosterman (q1 * q2) A B =
        umouDiscreteKloosterman q1 (A * inv2) (B * inv2) *
          umouDiscreteKloosterman q2 (A * inv1) (B * inv1)) ∧
    (∀ (p0 c' m1 m2 k r : ℕ),
      Nat.Prime p0 → 2 < p0 → 1 ≤ c' → Nat.Coprime c' p0 →
      1 ≤ m1 → m1 < p0 → 2 ≤ k → k ≤ r →
      umouDiscreteKloosterman (c' * (p0 ^ k))
        (2 * (m1 : ℤ)) (2 * (m2 : ℤ) * ((p0 ^ r : ℕ) : ℤ)) = 0) := by
  have h_part1 :
      ∀ (p0 : ℕ) (A B : ℤ),
        Nat.Prime p0 → (p0 : ℤ) ∣ A → Int.gcd B (p0 : ℤ) = 1 →
        umouDiscreteKloosterman p0 A B = -1 := by
    intro p0 A B hp0 hA hB
    rw [umou_discrete_kloosterman_dvd_left_coprime_right_eq_moebius p0 A B
      (le_trans (by decide : 1 ≤ 2) hp0.two_le) hA hB,
      ArithmeticFunction.moebius_apply_prime hp0]
    norm_num
  have h_part2 :
      ∀ (p0 k : ℕ) (A B : ℤ),
        Nat.Prime p0 → 2 ≤ k → ((p0 ^ k : ℕ) : ℤ) ∣ A → Int.gcd B (p0 : ℤ) = 1 →
        umouDiscreteKloosterman (p0 ^ k) A B = 0 := by
    intro p0 k A B hp0 hk2 hA hB
    have hpk_pos : 1 ≤ p0 ^ k := Nat.one_le_pow k p0 hp0.pos
    have hB_pk : Int.gcd B ((p0 ^ k : ℕ) : ℤ) = 1 := by
      unfold Int.gcd at hB ⊢
      rw [Int.natAbs_natCast] at hB ⊢
      exact Nat.Coprime.pow_right k hB
    rw [umou_discrete_kloosterman_dvd_left_coprime_right_eq_moebius (p0 ^ k) A B hpk_pos hA hB_pk]
    have h_not_sf : ¬ Squarefree (p0 ^ k) := by
      rw [Nat.squarefree_pow_iff hp0.ne_one (by omega : k ≠ 0)]
      intro h_le1
      omega
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h_not_sf]
    simp
  have h_part3 :
      ∀ (q1 q2 : ℕ) (A B inv2 inv1 k1 k2 : ℤ),
        1 ≤ q1 → 1 ≤ q2 → Nat.Coprime q1 q2 →
        (q2 : ℤ) * inv2 - 1 = k1 * (q1 : ℤ) →
        (q1 : ℤ) * inv1 - 1 = k2 * (q2 : ℤ) →
        umouDiscreteKloosterman (q1 * q2) A B =
          umouDiscreteKloosterman q1 (A * inv2) (B * inv2) *
            umouDiscreteKloosterman q2 (A * inv1) (B * inv1) := by
    intro q1 q2 A B inv2 inv1 k1 k2 hq1 hq2 hcop h_inv2 h_inv1
    have h_kl_one : ∀ u v : ℤ, umouDiscreteKloosterman 1 u v = 1 := by
      intro u v
      have h_red1 : umouReducedResidues 1 = {0} := by decide
      unfold umouDiscreteKloosterman
      rw [h_red1, Finset.sum_singleton]
      have hm : u * ((0 : ℕ) : ℤ) + v * umouBezoutModInv 0 1 =
          0 + (v * umouBezoutModInv 0 1) * ((1 : ℕ) : ℤ) := by push_cast; ring
      rw [hm, umouCircleChar_add_mul_mod 1 (by decide), umouCircleChar_zero]
    by_cases hq1_1 : q1 = 1
    · subst hq1_1
      rw [one_mul, h_kl_one, one_mul]
      unfold umouDiscreteKloosterman
      apply Finset.sum_congr rfl
      intro a _ha
      have hm :
          A * (a : ℤ) + B * umouBezoutModInv a q2 =
            ((A * inv1) * (a : ℤ) + (B * inv1) * umouBezoutModInv a q2) +
              (-(A * (a : ℤ) + B * umouBezoutModInv a q2) * k2) * (q2 : ℤ) := by
        linear_combination -(A * (a : ℤ) + B * umouBezoutModInv a q2) * h_inv1
      rw [hm, umouCircleChar_add_mul_mod q2 (by omega)]
    · by_cases hq2_1 : q2 = 1
      · subst hq2_1
        rw [mul_one, h_kl_one, mul_one]
        unfold umouDiscreteKloosterman
        apply Finset.sum_congr rfl
        intro a _ha
        have hm :
            A * (a : ℤ) + B * umouBezoutModInv a q1 =
              ((A * inv2) * (a : ℤ) + (B * inv2) * umouBezoutModInv a q1) +
                (-(A * (a : ℤ) + B * umouBezoutModInv a q1) * k1) * (q1 : ℤ) := by
          linear_combination -(A * (a : ℤ) + B * umouBezoutModInv a q1) * h_inv2
        rw [hm, umouCircleChar_add_mul_mod q1 (by omega)]
      · have hq1_2 : 2 ≤ q1 := by omega
        have hq2_2 : 2 ≤ q2 := by omega
        set Q : ℕ := q1 * q2
        have hQ_pos : 0 < Q := Nat.mul_pos (by omega) (by omega)
        have hQ_z_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
        let invCRT : ℕ → ℤ := fun x =>
          umouBezoutModInv (x % q1) q1 * (q2 : ℤ) * inv2 +
            umouBezoutModInv (x % q2) q2 * (q1 : ℤ) * inv1
        have h_mod_mem :
            ∀ x ∈ umouReducedResidues Q,
              x % q1 ∈ umouReducedResidues q1 ∧ x % q2 ∈ umouReducedResidues q2 := by
          intro x hx
          have hx_cop : Nat.Coprime x (q1 * q2) := (Finset.mem_filter.mp hx).2
          have h_x_q1 : Nat.Coprime x q1 := hx_cop.coprime_mul_right_right
          have h_x_q2 : Nat.Coprime x q2 := hx_cop.coprime_mul_left_right
          have hc1 : Nat.Coprime (x % q1) q1 := by
            change Nat.gcd (x % q1) q1 = 1
            rw [← Nat.gcd_rec q1 x]
            exact h_x_q1.symm
          have hc2 : Nat.Coprime (x % q2) q2 := by
            change Nat.gcd (x % q2) q2 = 1
            rw [← Nat.gcd_rec q2 x]
            exact h_x_q2.symm
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x (by omega)), hc1⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x (by omega)), hc2⟩⟩
        have h_cop_z : IsCoprime (q1 : ℤ) (q2 : ℤ) := Nat.Coprime.isCoprime hcop
        have h_invCRT_spec :
            ∀ x ∈ umouReducedResidues Q,
              ∃ k : ℤ, (x : ℤ) * invCRT x - 1 = k * (Q : ℤ) := by
          intro x hx
          rcases h_mod_mem x hx with ⟨hm1, hm2⟩
          obtain ⟨r1, hr1⟩ : ∃ r1 : ℕ, x % q1 = r1 := ⟨x % q1, rfl⟩
          obtain ⟨r2, hr2⟩ : ∃ r2 : ℕ, x % q2 = r2 := ⟨x % q2, rfl⟩
          obtain ⟨d1, hd1_q⟩ : ∃ d1 : ℕ, x / q1 = d1 := ⟨x / q1, rfl⟩
          obtain ⟨d2, hd2_q⟩ : ∃ d2 : ℕ, x / q2 = d2 := ⟨x / q2, rfl⟩
          rw [hr1] at hm1
          rw [hr2] at hm2
          have hb1 := umou_bezout_mod_inv_spec q1 r1 hm1
          have hb2 := umou_bezout_mod_inv_spec q2 r2 hm2
          have h_nat1 : q1 * d1 + r1 = x := by
            rw [← hd1_q, ← hr1]; exact Nat.div_add_mod x q1
          have h_nat2 : q2 * d2 + r2 = x := by
            rw [← hd2_q, ← hr2]; exact Nat.div_add_mod x q2
          have h_x1 : (x : ℤ) = (q1 : ℤ) * (d1 : ℤ) + (r1 : ℤ) := by
            exact_mod_cast h_nat1.symm
          have h_x2 : (x : ℤ) = (q2 : ℤ) * (d2 : ℤ) + (r2 : ℤ) := by
            exact_mod_cast h_nat2.symm
          have h_inv_rw : invCRT x =
              umouBezoutModInv r1 q1 * (q2 : ℤ) * inv2 +
                umouBezoutModInv r2 q2 * (q1 : ℤ) * inv1 := by
            dsimp [invCRT]; rw [hr1, hr2]
          have h_dvd1 : (q1 : ℤ) ∣ (x : ℤ) * invCRT x - 1 := by
            rw [h_inv_rw]
            refine ⟨(d1 : ℤ) * (umouBezoutModInv r1 q1 * (q2 : ℤ) * inv2) +
              ((q1 : ℤ) * (d1 : ℤ) + (r1 : ℤ)) * (umouBezoutModInv r2 q2 * inv1) +
              ((r1 : ℤ) * umouBezoutModInv r1 q1) * k1 +
              (-Nat.gcdB r1 q1), ?_⟩
            rw [h_x1]
            linear_combination
              ((r1 : ℤ) * umouBezoutModInv r1 q1) * h_inv2 + hb1
          have h_dvd2 : (q2 : ℤ) ∣ (x : ℤ) * invCRT x - 1 := by
            rw [h_inv_rw]
            refine ⟨(d2 : ℤ) * (umouBezoutModInv r2 q2 * (q1 : ℤ) * inv1) +
              ((q2 : ℤ) * (d2 : ℤ) + (r2 : ℤ)) * (umouBezoutModInv r1 q1 * inv2) +
              ((r2 : ℤ) * umouBezoutModInv r2 q2) * k2 +
              (-Nat.gcdB r2 q2), ?_⟩
            rw [h_x2]
            linear_combination
              ((r2 : ℤ) * umouBezoutModInv r2 q2) * h_inv1 + hb2
          have h_prod_dvd : ((q1 : ℤ) * (q2 : ℤ)) ∣ (x : ℤ) * invCRT x - 1 :=
            h_cop_z.mul_dvd h_dvd1 h_dvd2
          rcases h_prod_dvd with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          dsimp [Q]
          linarith
        rw [← umou_discrete_kloosterman_inverse_independence Q hQ_pos A B invCRT h_invCRT_spec]
        unfold umouDiscreteKloosterman
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_bij (fun x _hx => (x % q1, x % q2)) ?_ ?_ ?_ ?_
        · intro x hx
          rcases h_mod_mem x hx with ⟨hm1, hm2⟩
          exact Finset.mem_product.mpr ⟨hm1, hm2⟩
        · intro x1 hx1 x2 hx2 hpair_eq
          have hx1_lt : x1 < Q := Finset.mem_range.mp (Finset.mem_filter.mp hx1).1
          have hx2_lt : x2 < Q := Finset.mem_range.mp (Finset.mem_filter.mp hx2).1
          rcases Prod.mk.inj hpair_eq with ⟨h_m1, h_m2⟩
          have hdvd1 : (q1 : ℤ) ∣ (x1 : ℤ) - (x2 : ℤ) := by
            have hd1a := Nat.div_add_mod x1 q1
            have hd1b := Nat.div_add_mod x2 q1
            refine ⟨((x1 / q1 : ℕ) : ℤ) - ((x2 / q1 : ℕ) : ℤ), ?_⟩
            have hc1a : (x1 : ℤ) = (q1 : ℤ) * ((x1 / q1 : ℕ) : ℤ) + ((x1 % q1 : ℕ) : ℤ) := by
              exact_mod_cast hd1a.symm
            have hc1b : (x2 : ℤ) = (q1 : ℤ) * ((x2 / q1 : ℕ) : ℤ) + ((x2 % q1 : ℕ) : ℤ) := by
              exact_mod_cast hd1b.symm
            rw [hc1a, hc1b, h_m1]; ring
          have hdvd2 : (q2 : ℤ) ∣ (x1 : ℤ) - (x2 : ℤ) := by
            have hd2a := Nat.div_add_mod x1 q2
            have hd2b := Nat.div_add_mod x2 q2
            refine ⟨((x1 / q2 : ℕ) : ℤ) - ((x2 / q2 : ℕ) : ℤ), ?_⟩
            have hc2a : (x1 : ℤ) = (q2 : ℤ) * ((x1 / q2 : ℕ) : ℤ) + ((x1 % q2 : ℕ) : ℤ) := by
              exact_mod_cast hd2a.symm
            have hc2b : (x2 : ℤ) = (q2 : ℤ) * ((x2 / q2 : ℕ) : ℤ) + ((x2 % q2 : ℕ) : ℤ) := by
              exact_mod_cast hd2b.symm
            rw [hc2a, hc2b, h_m2]; ring
          rcases h_cop_z.mul_dvd hdvd1 hdvd2 with ⟨m, hm_eq⟩
          have hm_Q : (x1 : ℤ) - (x2 : ℤ) = (Q : ℤ) * m := by
            dsimp [Q]; linarith
          by_cases hm0 : m = 0
          · rw [hm0, mul_zero] at hm_Q; omega
          · exfalso
            have hm_abs : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
            have h_abs_eq : |(x1 : ℤ) - (x2 : ℤ)| = (Q : ℤ) * |m| := by
              rw [hm_Q, abs_mul, abs_of_pos hQ_z_pos]
            have h_ge : (Q : ℤ) * 1 ≤ (Q : ℤ) * |m| :=
              mul_le_mul_of_nonneg_left hm_abs (le_of_lt hQ_z_pos)
            have h_lt : |(x1 : ℤ) - (x2 : ℤ)| < (Q : ℤ) := by rw [abs_lt]; omega
            linarith
        · rintro ⟨a1, a2⟩ hab
          rcases Finset.mem_product.mp hab with ⟨ha1, ha2⟩
          have ha1_lt : a1 < q1 := Finset.mem_range.mp (Finset.mem_filter.mp ha1).1
          have ha1_cop : Nat.Coprime a1 q1 := (Finset.mem_filter.mp ha1).2
          have ha2_lt : a2 < q2 := Finset.mem_range.mp (Finset.mem_filter.mp ha2).1
          have ha2_cop : Nat.Coprime a2 q2 := (Finset.mem_filter.mp ha2).2
          set z : ℤ := (a1 : ℤ) * (q2 : ℤ) * inv2 + (a2 : ℤ) * (q1 : ℤ) * inv1
          set x : ℕ := (z % (Q : ℤ)).toNat
          have hz_nn : 0 ≤ z % (Q : ℤ) := Int.emod_nonneg z (ne_of_gt hQ_z_pos)
          have hz_lt : z % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos z hQ_z_pos
          have hx_cast : (x : ℤ) = z % (Q : ℤ) := Int.toNat_of_nonneg hz_nn
          have hx_lt_Q : x < Q := by
            have h1 : (x : ℤ) < (Q : ℤ) := by rwa [hx_cast]
            exact_mod_cast h1
          have h_z_div := Int.mul_ediv_add_emod z (Q : ℤ)
          have hz_rem_eq : z % (Q : ℤ) = z - (Q : ℤ) * (z / (Q : ℤ)) := by linarith
          have hQ_c : (Q : ℤ) = (q1 : ℤ) * (q2 : ℤ) := Nat.cast_mul q1 q2
          have h_x_mod1 : x % q1 = a1 := by
            have h_diff1 : (q1 : ℤ) ∣ (x : ℤ) - (a1 : ℤ) := by
              refine ⟨-(q2 : ℤ) * (z / (Q : ℤ)) + (a1 : ℤ) * k1 + (a2 : ℤ) * inv1, ?_⟩
              rw [hx_cast, hz_rem_eq, hQ_c]
              dsimp [z]
              linear_combination (a1 : ℤ) * h_inv2
            rcases h_diff1 with ⟨m1, hm1_eq⟩
            have hx_eq1 : (x : ℤ) = (a1 : ℤ) + (q1 : ℤ) * m1 := by linarith
            have h_emod1 : (x : ℤ) % (q1 : ℤ) = (a1 : ℤ) := by
              rw [hx_eq1, Int.add_mul_emod_self_left,
                Int.emod_eq_of_lt (Nat.cast_nonneg a1) (by exact_mod_cast ha1_lt)]
            have h_nat_mod : (((x % q1 : ℕ) : ℤ)) = (a1 : ℤ) := by
              simpa [Int.natCast_emod] using h_emod1
            exact_mod_cast h_nat_mod
          have h_x_mod2 : x % q2 = a2 := by
            have h_diff2 : (q2 : ℤ) ∣ (x : ℤ) - (a2 : ℤ) := by
              refine ⟨-(q1 : ℤ) * (z / (Q : ℤ)) + (a2 : ℤ) * k2 + (a1 : ℤ) * inv2, ?_⟩
              rw [hx_cast, hz_rem_eq, hQ_c]
              dsimp [z]
              linear_combination (a2 : ℤ) * h_inv1
            rcases h_diff2 with ⟨m2, hm2_eq⟩
            have hx_eq2 : (x : ℤ) = (a2 : ℤ) + (q2 : ℤ) * m2 := by linarith
            have h_emod2 : (x : ℤ) % (q2 : ℤ) = (a2 : ℤ) := by
              rw [hx_eq2, Int.add_mul_emod_self_left,
                Int.emod_eq_of_lt (Nat.cast_nonneg a2) (by exact_mod_cast ha2_lt)]
            have h_nat_mod : (((x % q2 : ℕ) : ℤ)) = (a2 : ℤ) := by
              simpa [Int.natCast_emod] using h_emod2
            exact_mod_cast h_nat_mod
          have hx_cop : Nat.Coprime x Q := by
            have hc1 : Nat.Coprime x q1 := by
              have h1 : Nat.Coprime q1 x := by
                change Nat.gcd q1 x = 1
                rw [Nat.gcd_rec q1 x, h_x_mod1]
                exact ha1_cop
              exact h1.symm
            have hc2 : Nat.Coprime x q2 := by
              have h2 : Nat.Coprime q2 x := by
                change Nat.gcd q2 x = 1
                rw [Nat.gcd_rec q2 x, h_x_mod2]
                exact ha2_cop
              exact h2.symm
            exact hc1.mul_right hc2
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt_Q, hx_cop⟩, ?_⟩
          simp [h_x_mod1, h_x_mod2]
        · intro x _hx
          obtain ⟨r1, hr1⟩ : ∃ r1 : ℕ, x % q1 = r1 := ⟨x % q1, rfl⟩
          obtain ⟨r2, hr2⟩ : ∃ r2 : ℕ, x % q2 = r2 := ⟨x % q2, rfl⟩
          obtain ⟨d1, hd1_q⟩ : ∃ d1 : ℕ, x / q1 = d1 := ⟨x / q1, rfl⟩
          obtain ⟨d2, hd2_q⟩ : ∃ d2 : ℕ, x / q2 = d2 := ⟨x / q2, rfl⟩
          have h_nat1 : q1 * d1 + r1 = x := by
            rw [← hd1_q, ← hr1]; exact Nat.div_add_mod x q1
          have h_nat2 : q2 * d2 + r2 = x := by
            rw [← hd2_q, ← hr2]; exact Nat.div_add_mod x q2
          have h_x1 : (x : ℤ) = (q1 : ℤ) * (d1 : ℤ) + (r1 : ℤ) := by
            exact_mod_cast h_nat1.symm
          have h_x2 : (x : ℤ) = (q2 : ℤ) * (d2 : ℤ) + (r2 : ℤ) := by
            exact_mod_cast h_nat2.symm
          have h_inv_rw : invCRT x =
              umouBezoutModInv r1 q1 * (q2 : ℤ) * inv2 +
                umouBezoutModInv r2 q2 * (q1 : ℤ) * inv1 := by
            dsimp [invCRT]; rw [hr1, hr2]
          have h_x_crt :
              ∃ kx : ℤ,
                (x : ℤ) =
                  ((r1 : ℤ) * (q2 : ℤ) * inv2 +
                   (r2 : ℤ) * (q1 : ℤ) * inv1) + kx * (Q : ℤ) := by
            set y : ℤ :=
              (r1 : ℤ) * (q2 : ℤ) * inv2 +
              (r2 : ℤ) * (q1 : ℤ) * inv1
            have hdvd1 : (q1 : ℤ) ∣ (x : ℤ) - y := by
              refine ⟨(d1 : ℤ) - (r1 : ℤ) * k1 - (r2 : ℤ) * inv1, ?_⟩
              dsimp [y]
              rw [h_x1]
              linear_combination -(r1 : ℤ) * h_inv2
            have hdvd2 : (q2 : ℤ) ∣ (x : ℤ) - y := by
              refine ⟨(d2 : ℤ) - (r2 : ℤ) * k2 - (r1 : ℤ) * inv2, ?_⟩
              dsimp [y]
              rw [h_x2]
              linear_combination -(r2 : ℤ) * h_inv1
            rcases h_cop_z.mul_dvd hdvd1 hdvd2 with ⟨kx, hkx⟩
            have hkx_Q : (x : ℤ) - y = kx * (Q : ℤ) := by
              dsimp [Q]; linarith
            exact ⟨kx, by linarith⟩
          rcases h_x_crt with ⟨kx, hkx_eq⟩
          dsimp only
          rw [hr1, hr2, h_inv_rw]
          set M1 : ℤ :=
            (A * inv2) * (r1 : ℤ) + (B * inv2) * umouBezoutModInv r1 q1
          set M2 : ℤ :=
            (A * inv1) * (r2 : ℤ) + (B * inv1) * umouBezoutModInv r2 q2
          have h_phase :
              A * (x : ℤ) + B *
                (umouBezoutModInv r1 q1 * (q2 : ℤ) * inv2 +
                  umouBezoutModInv r2 q2 * (q1 : ℤ) * inv1) =
                ((q2 : ℤ) * M1 + (q1 : ℤ) * M2) + (A * kx) * (Q : ℤ) := by
            dsimp [M1, M2]
            rw [hkx_eq]
            ring
          rw [h_phase, umouCircleChar_add_mul_mod Q hQ_pos, umouCircleChar_add]
          have hq1_ne : (q1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : q1 ≠ 0)
          have hq2_ne : (q2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : q2 ≠ 0)
          have h_c1 : umouCircleChar Q ((q2 : ℤ) * M1) = umouCircleChar q1 M1 := by
            unfold umouCircleChar
            dsimp [Q]
            push_cast
            congr 1
            field_simp [hq1_ne, hq2_ne]
          have h_c2 : umouCircleChar Q ((q1 : ℤ) * M2) = umouCircleChar q2 M2 := by
            unfold umouCircleChar
            dsimp [Q]
            push_cast
            congr 1
            field_simp [hq1_ne, hq2_ne]
          rw [h_c1, h_c2]
  refine ⟨h_part1, h_part2, h_part3, ?_⟩
  intro p0 c' m1 m2 k r hp0 hp0_gt2 hc' hcop_c' hm1_pos hm1_lt hk2 hkr
  have hpk_pos : 1 ≤ p0 ^ k := Nat.one_le_pow k p0 hp0.pos
  have hcop_pk : Nat.Coprime c' (p0 ^ k) := hcop_c'.pow_right k
  set inv1 : ℤ := Nat.gcdA c' (p0 ^ k)
  set k2_z : ℤ := -Nat.gcdB c' (p0 ^ k)
  have h_bez1 : (c' : ℤ) * inv1 - 1 = k2_z * ((p0 ^ k : ℕ) : ℤ) := by
    have hab := Nat.gcd_eq_gcd_ab c' (p0 ^ k)
    have hgcd1 : Nat.gcd c' (p0 ^ k) = 1 := hcop_pk
    rw [hgcd1] at hab
    push_cast at hab
    dsimp [inv1, k2_z]; linarith
  set inv2 : ℤ := Nat.gcdA (p0 ^ k) c'
  set k1_z : ℤ := -Nat.gcdB (p0 ^ k) c'
  have h_bez2 : ((p0 ^ k : ℕ) : ℤ) * inv2 - 1 = k1_z * (c' : ℤ) := by
    have hab := Nat.gcd_eq_gcd_ab (p0 ^ k) c'
    have hgcd1 : Nat.gcd (p0 ^ k) c' = 1 := hcop_pk.symm
    rw [hgcd1] at hab
    push_cast at hab
    dsimp [inv2, k1_z]; linarith
  rw [h_part3 c' (p0 ^ k) (2 * (m1 : ℤ)) (2 * (m2 : ℤ) * ((p0 ^ r : ℕ) : ℤ))
    inv2 inv1 k1_z k2_z hc' hpk_pos hcop_pk h_bez2 h_bez1]
  rw [umou_discrete_kloosterman_comm (p0 ^ k)]
  have h_pk_dvd :
      ((p0 ^ k : ℕ) : ℤ) ∣ (2 * (m2 : ℤ) * ((p0 ^ r : ℕ) : ℤ)) * inv1 := by
    have h_nat_dvd : p0 ^ k ∣ p0 ^ r := Nat.pow_dvd_pow p0 hkr
    have h_z_dvd : ((p0 ^ k : ℕ) : ℤ) ∣ ((p0 ^ r : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr h_nat_dvd
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h_z_dvd _) _
  have h_inv1_cop : Nat.Coprime inv1.natAbs p0 := by
    set g : ℕ := Nat.gcd inv1.natAbs p0
    have hg_inv1 : (g : ℤ) ∣ inv1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hg_p0 : (g : ℤ) ∣ (p0 : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hg_pk : (g : ℤ) ∣ ((p0 ^ k : ℕ) : ℤ) := by
      have h1 : p0 ∣ p0 ^ k := dvd_pow_self p0 (by omega)
      exact dvd_trans hg_p0 (Int.natCast_dvd_natCast.mpr h1)
    have hg_1 : (g : ℤ) ∣ 1 := by
      have h_one : (1 : ℤ) = (c' : ℤ) * inv1 - k2_z * ((p0 ^ k : ℕ) : ℤ) := by linarith
      rw [h_one]
      exact dvd_sub (dvd_mul_of_dvd_right hg_inv1 _) (dvd_mul_of_dvd_right hg_pk _)
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hg_1)
  have h_B_cop : Int.gcd ((2 * (m1 : ℤ)) * inv1) (p0 : ℤ) = 1 := by
    unfold Int.gcd
    rw [Int.natAbs_natCast]
    change Nat.Coprime ((2 * (m1 : ℤ)) * inv1).natAbs p0
    have h_abs : ((2 * (m1 : ℤ)) * inv1).natAbs = (2 * m1) * inv1.natAbs := by
      rw [Int.natAbs_mul]
      have h2m1 : (2 * (m1 : ℤ)).natAbs = 2 * m1 := by
        have hc : (2 * (m1 : ℤ)) = ((2 * m1 : ℕ) : ℤ) := by push_cast; ring
        rw [hc, Int.natAbs_natCast]
      rw [h2m1]
    rw [h_abs]
    have h_not2 : ¬ (p0 ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    have h_notm1 : ¬ (p0 ∣ m1) := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have hc_2m1 : Nat.Coprime (2 * m1) p0 :=
      (((hp0.coprime_iff_not_dvd).mpr h_not2).symm).mul_left
        (((hp0.coprime_iff_not_dvd).mpr h_notm1).symm)
    exact hc_2m1.mul_left h_inv1_cop
  rw [h_part2 p0 k ((2 * (m2 : ℤ) * ((p0 ^ r : ℕ) : ℤ)) * inv1) ((2 * (m1 : ℤ)) * inv1)
    hp0 hk2 h_pk_dvd h_B_cop, mul_zero]

/-! ## Section 4: Exact `↔` Equivalence Between `UmouConditionalSym2Sym4OffDiagUniformity` and `ι`-Free `UmouBarrier1StageADegenerateKloostermanCore` (`BIA.4` & `BIA.5`) -/

/-- Pure `ℕ`-domain (`ι`-free!) Degenerate Shifted Kloosterman Uniformity Core (`UmouBarrier1StageADegenerateKloostermanCore`):
    Contains **zero** spectral index type `ι` and **zero** eigenvalue arrays `lam_hecke` — refers solely
    to the physical shifted Kloosterman sums `umouPhysicalVariableModulusKloostermanShiftSum` at `r = 2, 4`
    (whose `p0² ∣ k * D_mod p0` terms were proved in BIA.3 to vanish identically!). -/
def UmouBarrier1StageADegenerateKloostermanCore
    (D_mod K_shell : ℕ → ℕ)
    (alpha_seq : ℕ → ℕ → ℝ)
    (M_mass : ℕ → ℝ) : Prop :=
  ∃ K2 K4 : ℝ,
    0 ≤ K2 ∧
    0 ≤ K4 ∧
    ∀ p0 : ℕ, 10000 ≤ 2 * p0 → Nat.Prime p0 →
      |umouPhysicalVariableModulusKloostermanShiftSum p0 (D_mod p0) (K_shell p0) 2 (alpha_seq p0)| ≤
        K2 * M_mass p0 ∧
      |umouPhysicalVariableModulusKloostermanShiftSum p0 (D_mod p0) (K_shell p0) 4 (alpha_seq p0)| ≤
        K4 * M_mass p0

/-- Theorem BIA.4 (`umou_barrier1_stageA_sym2_sym4_offdiag_iff_unramified_degenerate_kloosterman`):
    Under `UmouAnchoredGL2HeckeKuznetsovSystem`, the spectral off-diagonal uniformity hypothesis
    `UmouConditionalSym2Sym4OffDiagUniformity F_spec lam_hecke W_base` is **strictly logically equivalent (`↔`)**
    to the `ι`-free physical degenerate Kloosterman bound
    `UmouBarrier1StageADegenerateKloostermanCore D_mod K_shell alpha_seq (fun p0 => (F_spec p0).sum (W_base p0))`! -/
theorem umou_barrier1_stageA_sym2_sym4_offdiag_iff_unramified_degenerate_kloosterman
    {ι : Type*}
    {F_spec : ℕ → Finset ι}
    {D_mod K_shell : ℕ → ℕ}
    {lam_hecke : ℕ → ι → ℕ → ℝ}
    {W_base : ℕ → ι → ℝ}
    {alpha_seq : ℕ → ℕ → ℝ}
    {c_diag : ℕ → ℝ}
    {R_hol_cont : ℕ → ℕ → ℝ}
    {C_rem : ℝ}
    (Sys : UmouAnchoredGL2HeckeKuznetsovSystem F_spec D_mod K_shell lam_hecke W_base
      alpha_seq c_diag R_hol_cont C_rem) :
    UmouConditionalSym2Sym4OffDiagUniformity F_spec lam_hecke W_base ↔
      UmouBarrier1StageADegenerateKloostermanCore D_mod K_shell alpha_seq
        (fun p0 => (F_spec p0).sum (W_base p0)) := by
  have hC_rem : 0 ≤ C_rem := Sys.h_rem_nonneg
  constructor
  · rintro ⟨C2, C4, hC2, hC4, h_off⟩
    refine ⟨C2 + C_rem, C4 + C_rem, by linarith, by linarith, ?_⟩
    intro p0 h2p0 hp0
    have hD_lt : D_mod p0 < p0 := (Sys.h_dispersion_scales p0 h2p0 hp0).2.1
    have hd2 : umouPhysicalKloostermanDiagonalTerm p0 (D_mod p0) 2 (alpha_seq p0) (c_diag p0) = 0 :=
      ((umou_physical_kloosterman_diagonal_zero_and_shift_annihilation
        p0 (D_mod p0) (alpha_seq p0) (c_diag p0)).2 2 hp0.two_le (le_of_lt hD_lt) (by decide)).2
    have hd4 : umouPhysicalKloostermanDiagonalTerm p0 (D_mod p0) 4 (alpha_seq p0) (c_diag p0) = 0 :=
      ((umou_physical_kloosterman_diagonal_zero_and_shift_annihilation
        p0 (D_mod p0) (alpha_seq p0) (c_diag p0)).2 4 hp0.two_le (le_of_lt hD_lt) (by decide)).2
    rcases Sys.h_kuznetsov_physical_trace p0 h2p0 hp0 2 (by simp) with ⟨hk2, hr2⟩
    rcases Sys.h_kuznetsov_physical_trace p0 h2p0 hp0 4 (by simp) with ⟨hk4, hr4⟩
    rcases h_off p0 h2p0 hp0 with ⟨hs2, hs4⟩
    rw [hd2, zero_add] at hk2
    rw [hd4, zero_add] at hk4
    constructor
    · rw [hk2]
      have ht := abs_add_le
        ((F_spec p0).sum (fun j => lam_hecke p0 j (p0 ^ 2) * W_base p0 j))
        (R_hol_cont p0 2)
      linarith
    · rw [hk4]
      have ht := abs_add_le
        ((F_spec p0).sum (fun j => lam_hecke p0 j (p0 ^ 4) * W_base p0 j))
        (R_hol_cont p0 4)
      linarith
  · rintro ⟨K2, K4, hK2, hK4, h_kl⟩
    refine ⟨K2 + C_rem, K4 + C_rem, by linarith, by linarith, ?_⟩
    intro p0 h2p0 hp0
    have hD_lt : D_mod p0 < p0 := (Sys.h_dispersion_scales p0 h2p0 hp0).2.1
    have hd2 : umouPhysicalKloostermanDiagonalTerm p0 (D_mod p0) 2 (alpha_seq p0) (c_diag p0) = 0 :=
      ((umou_physical_kloosterman_diagonal_zero_and_shift_annihilation
        p0 (D_mod p0) (alpha_seq p0) (c_diag p0)).2 2 hp0.two_le (le_of_lt hD_lt) (by decide)).2
    have hd4 : umouPhysicalKloostermanDiagonalTerm p0 (D_mod p0) 4 (alpha_seq p0) (c_diag p0) = 0 :=
      ((umou_physical_kloosterman_diagonal_zero_and_shift_annihilation
        p0 (D_mod p0) (alpha_seq p0) (c_diag p0)).2 4 hp0.two_le (le_of_lt hD_lt) (by decide)).2
    rcases Sys.h_kuznetsov_physical_trace p0 h2p0 hp0 2 (by simp) with ⟨hk2, hr2⟩
    rcases Sys.h_kuznetsov_physical_trace p0 h2p0 hp0 4 (by simp) with ⟨hk4, hr4⟩
    rcases h_kl p0 h2p0 hp0 with ⟨h_b2, h_b4⟩
    rw [hd2, zero_add] at hk2
    rw [hd4, zero_add] at hk4
    constructor
    · have h_eq2 :
          (F_spec p0).sum (fun j => lam_hecke p0 j (p0 ^ 2) * W_base p0 j) =
            umouPhysicalVariableModulusKloostermanShiftSum p0 (D_mod p0) (K_shell p0) 2 (alpha_seq p0) +
              (-R_hol_cont p0 2) := by
        linarith
      rw [h_eq2]
      have ht := abs_add_le
        (umouPhysicalVariableModulusKloostermanShiftSum p0 (D_mod p0) (K_shell p0) 2 (alpha_seq p0))
        (-R_hol_cont p0 2)
      rw [abs_neg] at ht
      linarith
    · have h_eq4 :
          (F_spec p0).sum (fun j => lam_hecke p0 j (p0 ^ 4) * W_base p0 j) =
            umouPhysicalVariableModulusKloostermanShiftSum p0 (D_mod p0) (K_shell p0) 4 (alpha_seq p0) +
              (-R_hol_cont p0 4) := by
        linarith
      rw [h_eq4]
      have ht := abs_add_le
        (umouPhysicalVariableModulusKloostermanShiftSum p0 (D_mod p0) (K_shell p0) 4 (alpha_seq p0))
        (-R_hol_cont p0 4)
      rw [abs_neg] at ht
      linarith

/-- Pure-Kloosterman Dispersion TWF Binding (`UmouPureKloostermanDispersionTWFCore`):
    Replaces `UmouConditionalSym2Sym4OffDiagUniformity` with `UmouBarrier1StageADegenerateKloostermanCore`
    plus `UmouConditionalRoughBHKMDualCubicBound`. -/
def UmouPureKloostermanDispersionTWFCore
    (D_mod K_shell H_shift : ℕ → ℕ)
    (K_shell50 : ℕ → ℕ → ℕ)
    (alpha_seq : ℕ → ℕ → ℝ)
    (M_mass : ℕ → ℝ)
    (thetaTWF : ℝ) : Prop :=
  UmouBarrier1StageADegenerateKloostermanCore D_mod K_shell alpha_seq M_mass ∧
  ∃ (nuCubic C_bhkm : ℝ),
    0 ≤ nuCubic ∧
    nuCubic ≤ (umouStage3MaxDualCubicOvershoot : ℝ) ∧
    0 < C_bhkm ∧
    (∀ p0 : ℕ, 10000 ≤ 2 * p0 → Nat.Prime p0 →
      1 ≤ D_mod p0 ∧ D_mod p0 < p0 ∧ 2 ≤ H_shift p0 ∧
      (∀ m ∈ Finset.range 50, 1 ≤ K_shell50 p0 m) ∧
      ∀ (alpha : ℤ → ℝ), (∀ u : ℤ, |alpha u| ≤ 1) →
        ∀ m ∈ Finset.range 50,
          umouPhysicalMicroshellShiftedKloostermanOffDiag
            p0 (D_mod p0) (H_shift p0) (K_shell50 p0) alpha m ≤
          C_bhkm *
            ((K_shell50 p0 m : ℝ) * ((D_mod p0 : ℝ) ^ 2) * (H_shift p0 : ℝ) *
              (((K_shell50 p0 m * D_mod p0 : ℕ) : ℝ))) *
            ((D_mod p0 : ℝ) ^ ((99 / 100 : ℝ) * nuCubic))) ∧
    umouPascadiLevelFromRP
      (umouTotalEffectiveRPWithNA
        (umouStage2DecomposedDualOvershoot (99 / 100 : ℝ) ((99 / 100 : ℝ) * nuCubic))
        (umouStage3Fixed50ShellWidth : ℝ) 0) ≤ thetaTWF

/-- Theorem BIA.5 (`umou_barrier1_stageA_pure_kloosterman_bridge1_and_49_module_synthesis`):
    Unites `UmouPureKloostermanDispersionTWFCore` directly with the 48-module Three-Bridge Grand Finale,
    eliminating `UmouConditionalSym2Sym4OffDiagUniformity` in favor of pure degenerate physical
    Kloosterman sums! -/
theorem umou_barrier1_stageA_pure_kloosterman_bridge1_and_49_module_synthesis
    {F_spec : ℕ → Finset ℕ}
    {D_mod K_shell H_shift : ℕ → ℕ}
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
    (KlTWF : UmouPureKloostermanDispersionTWFCore D_mod K_shell H_shift K_shell50
      alpha_seq (fun p0 => (F_spec p0).sum (W_base p0)) thetaTWF)
    (B2 : UmouBridge2CompleteFiveStageCore
      (fun n => umouDirichletMajorArcSet (4 * n + 1) (P_cut n) (N_Dir n))
      P P_cut W_arc Δ_non_exc S_r epsSign I_siegel epsBDH etaArchWin etaTail)
    (B3 : UmouBridge3CompleteFiveStageCore P_cut N_Dir R_sel M_maj_dyad lam_sel ρ_dens
      C_MPR B_log C_conc κ_nc epsMinor) :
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
  rcases KlTWF with ⟨h_kl, h_bhkm⟩
  have h_sym :=
    (umou_barrier1_stageA_sym2_sym4_offdiag_iff_unramified_degenerate_kloosterman Sys).mpr h_kl
  have h_twf : UmouAnchoredPhysicalDispersionTWFLevel F_spec D_mod H_shift K_shell50
      lam_hecke W_base thetaTWF := ⟨h_sym, h_bhkm⟩
  have h_48 :=
    umou_hd_agsma_48_module_audit_hardened_three_bridge_grand_finale Sys h_twf B2 B3
  exact ⟨h_48.2.2.2.1, h_48.2.2.2.2.1, h_48.2.2.2.2.2⟩

end Goldbach.UmouBarrier1StageAGelbartJacquetKimLiftAndInverseKuznetsovReduction
