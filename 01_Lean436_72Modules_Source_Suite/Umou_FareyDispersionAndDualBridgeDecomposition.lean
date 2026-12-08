module

public import Umou_LockBPhase2TopSliverAudit

@[expose] public section

namespace Goldbach.UmouFareyDispersionAndDualBridgeDecomposition

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouConditionalGoldbachSynthesis
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouSemiprimeKuznetsovAudit
open Goldbach.UmouParityWallPhase1Audit
open Goldbach.UmouLockAType2ReciprocityAudit
open Goldbach.UmouLockAQuarticReciprocityClosure
open Goldbach.UmouFlatShellKuznetsovSpectralDecomposition
open Goldbach.UmouExecutableFiniteCertificate
open Goldbach.UmouLockBPhase2TopSliverAudit

/-- Total disjoint short-interval packet exponent `1 - 1273 / 4053 = 2780 / 4053` tiling `[T, 2T]` by `H = T^(1273/4053)`. -/
def umouFullTilingPacketExponent : ℚ := 2780 / 4053

/-- Heath-Brown global 12th-moment (`M_12 = 2`) disjoint spike packet cap `2 - 12 * (253223 / 2026500) = 253581 / 506625` above Band 1. -/
def umouMaxAboveBand1SpikeDensity : ℚ := 253581 / 506625

/-- Heath-Brown 12th-moment spike packet density `2 - 12 * (141 / 1000) = 77 / 250` at the bottom of Band 3. -/
def umouBand3BottomSpikeDensity : ℚ := 77 / 250

/-- Heath-Brown 12th-moment spike packet density `2 - 12 * (13 / 84) = 1 / 7` at the top of Band 3 (`alpha = 13/84`). -/
def umouBand3TopSpikeDensityHB : ℚ := 1 / 7

/-- De Faveri-Pandey (2026) refined 12th-moment spike packet density `(2 - 520 / 445121) - 12 * (13 / 84) = 441481 / 3115847`. -/
def umouBand3TopSpikeDensityDFP : ℚ := 441481 / 3115847

/-- Minimum minor-arc effective sampled packet exponent `253581 / 506625 + 10067 / 168875 = 94594 / 168875` required for Path 2B. -/
def umouRequiredEffectivePacketCount : ℚ := 94594 / 168875

/-- Non-concentration slack margin `2780 / 4053 - 94594 / 168875 = 63718 / 506625` below full dyadic tiling capacity. -/
def umouFullTilingSlackMargin : ℚ := 63718 / 506625

/-- Theorem 35.1: General `Finset` packet-partition dispersion bound splitting a finite packet family `P`
    into moderate packets `P \ P_spike` and rare high-amplitude spike packets `P_spike ⊆ P`. -/
theorem umou_finset_farey_packet_spike_dispersion_bound
    {ι : Type*} [DecidableEq ι]
    (P P_spike : Finset ι) (E : ι → ℝ) (B_mod B_max : ℝ)
    (h_sub : P_spike ⊆ P)
    (h_mod_nonneg : 0 ≤ B_mod)
    (h_mod : ∀ i ∈ P \ P_spike, E i ≤ B_mod)
    (h_max : ∀ i ∈ P_spike, E i ≤ B_max) :
    P.sum E ≤ ((P \ P_spike).card : ℝ) * B_mod + (P_spike.card : ℝ) * B_max ∧
    P.sum E ≤ (P.card : ℝ) * B_mod + (P_spike.card : ℝ) * B_max := by
  have h_split : (P \ P_spike).sum E + P_spike.sum E = P.sum E :=
    Finset.sum_sdiff h_sub
  have h_s1 : (P \ P_spike).sum E ≤ ((P \ P_spike).card : ℝ) * B_mod := by
    calc
      (P \ P_spike).sum E ≤ (P \ P_spike).sum (fun _ => B_mod) := Finset.sum_le_sum h_mod
      _ = ((P \ P_spike).card : ℝ) * B_mod := by simp [Finset.sum_const, nsmul_eq_mul]
  have h_s2 : P_spike.sum E ≤ (P_spike.card : ℝ) * B_max := by
    calc
      P_spike.sum E ≤ P_spike.sum (fun _ => B_max) := Finset.sum_le_sum h_max
      _ = (P_spike.card : ℝ) * B_max := by simp [Finset.sum_const, nsmul_eq_mul]
  have h_card_nat : (P \ P_spike).card ≤ P.card :=
    Finset.card_le_card Finset.sdiff_subset
  have h_card_real : ((P \ P_spike).card : ℝ) ≤ (P.card : ℝ) :=
    Nat.cast_le.mpr h_card_nat
  have h_first : P.sum E ≤ ((P \ P_spike).card : ℝ) * B_mod + (P_spike.card : ℝ) * B_max := by
    linarith
  have h_prod : ((P \ P_spike).card : ℝ) * B_mod ≤ (P.card : ℝ) * B_mod := by
    nlinarith
  exact ⟨h_first, by linarith⟩

/-- Theorem 35.2: Global 12th-moment spike-sparsity identities and Path 2B packet non-concentration reduction. -/
theorem umou_path2b_twelfth_moment_packet_sparsity_reduction :
    (1 : ℚ) - umouBourgainWattSIL2 = umouFullTilingPacketExponent ∧
    (2 : ℚ) - 12 * umouPhase2Band1MaxAlpha = umouMaxAboveBand1SpikeDensity ∧
    (2 : ℚ) - 12 * umouPhase2Band2SinglePeakCutoff = umouBand3BottomSpikeDensity ∧
    (2 : ℚ) - 12 * umouBourgainSubconvexMu = umouBand3TopSpikeDensityHB ∧
    ((2 : ℚ) - 520 / 445121) - 12 * umouBourgainSubconvexMu = umouBand3TopSpikeDensityDFP ∧
    umouMaxAboveBand1SpikeDensity + umouPhase2RequiredPacketSaving = umouRequiredEffectivePacketCount ∧
    umouFullTilingPacketExponent - umouRequiredEffectivePacketCount = umouFullTilingSlackMargin ∧
    (0 : ℚ) < umouFullTilingSlackMargin ∧
    (∀ alpha sigmaSpike kappaPkt : ℝ,
      (umouPhase2Band1MaxAlpha : ℝ) ≤ alpha →
      sigmaSpike ≤ 2 - 12 * alpha →
      (umouRequiredEffectivePacketCount : ℝ) ≤ kappaPkt →
      (umouPhase2RequiredPacketSaving : ℝ) ≤ kappaPkt - sigmaSpike ∧
      (1685 / 2702 : ℝ) - (kappaPkt - sigmaSpike) ≤ (141 / 250 : ℝ)) := by
  dsimp [umouBourgainWattSIL2, umouFullTilingPacketExponent, umouPhase2Band1MaxAlpha,
    umouMaxAboveBand1SpikeDensity, umouPhase2Band2SinglePeakCutoff, umouBand3BottomSpikeDensity,
    umouBourgainSubconvexMu, umouBand3TopSpikeDensityHB, umouBand3TopSpikeDensityDFP,
    umouPhase2RequiredPacketSaving, umouRequiredEffectivePacketCount, umouFullTilingSlackMargin]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  intro alpha sigmaSpike kappaPkt h_alpha h_spike h_kappa
  refine ⟨by linarith, by linarith⟩

/-- One-dimensional proper prime-power von Mangoldt weight `Λ(k) - 1_{Prime}(k) log k` (supported solely on `p^a, a ≥ 2`). -/
noncomputable def umouProperPrimePowerWeight (k : ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt k : ℝ) - umouPrimeLogWeight k

/-- One-dimensional cumulative proper prime-power Chebyshev sum up to `N`. -/
noncomputable def umouProperPrimePowerSum (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sum umouProperPrimePowerWeight

/-- Theorem 35.3: Unconditional kernel properties of `umouProperPrimePowerWeight`, `vonMangoldt`, and `umouPrimeLogWeight`. -/
theorem umou_proper_prime_power_weight_properties :
    (∀ p : ℕ, Nat.Prime p → umouProperPrimePowerWeight p = 0) ∧
    (∀ k : ℕ, 0 ≤ umouProperPrimePowerWeight k) ∧
    (∀ n k : ℕ, 1 ≤ n → k ≤ 2 * n →
      (ArithmeticFunction.vonMangoldt k : ℝ) ≤ Real.log (2 * n : ℝ) ∧
      umouPrimeLogWeight k ≤ Real.log (2 * n : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp [umouProperPrimePowerWeight, umouPrimeLogWeight, hp,
      ArithmeticFunction.vonMangoldt_apply_prime]
  · intro k
    by_cases hk : Nat.Prime k
    · simp [umouProperPrimePowerWeight, umouPrimeLogWeight, hk,
        ArithmeticFunction.vonMangoldt_apply_prime]
    · simp only [umouProperPrimePowerWeight, umouPrimeLogWeight, hk, ↓reduceIte, sub_zero]
      exact ArithmeticFunction.vonMangoldt_nonneg
  · intro n k hn hk
    have h_one_le_2n : (1 : ℝ) ≤ (2 * n : ℝ) := by
      have h_nat : (1 : ℕ) ≤ 2 * n := by omega
      exact_mod_cast h_nat
    have h_log2n_nonneg : 0 ≤ Real.log (2 * n : ℝ) := Real.log_nonneg h_one_le_2n
    by_cases hk0 : k = 0
    · subst hk0
      have h_vm0 : (ArithmeticFunction.vonMangoldt 0 : ℝ) ≤ 0 := by
        simp
      have h_pl0 : umouPrimeLogWeight 0 = 0 := by
        have hnp0 : ¬ Nat.Prime 0 := Nat.not_prime_zero
        simp [umouPrimeLogWeight, hnp0]
      exact ⟨le_trans h_vm0 h_log2n_nonneg, by linarith⟩
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero hk0)
      have hk_le : (k : ℝ) ≤ (2 * n : ℝ) := by
        exact_mod_cast hk
      have h_log_mono : Real.log (k : ℝ) ≤ Real.log (2 * n : ℝ) :=
        Real.log_le_log hk_pos hk_le
      have h_vm_le : (ArithmeticFunction.vonMangoldt k : ℝ) ≤ Real.log (2 * n : ℝ) :=
        le_trans ArithmeticFunction.vonMangoldt_le_log h_log_mono
      have h_pl_le : umouPrimeLogWeight k ≤ Real.log (2 * n : ℝ) := by
        by_cases hkp : Nat.Prime k
        · simp [umouPrimeLogWeight, hkp, h_log_mono]
        · simp [umouPrimeLogWeight, hkp, h_log2n_nonneg]
      exact ⟨h_vm_le, h_pl_le⟩

/-- Theorem 35.4: Unconditional kernel reduction of the 2D Goldbach prime-power convolution error
    `umouPrimePowerPairError n` to the 1D proper prime-power sum `2 * log(2n) * umouProperPrimePowerSum(2n)`. -/
theorem umou_prime_power_pair_error_le_two_log_mul_proper_sum
    (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ umouPrimePowerPairError n ∧
    umouPrimePowerPairError n ≤ 2 * Real.log (2 * n : ℝ) * umouProperPrimePowerSum (2 * n) := by
  rcases umou_proper_prime_power_weight_properties with ⟨_h_zero_on_p, h_pp_nonneg, h_upper⟩
  have h_pl_nonneg : ∀ k : ℕ, 0 ≤ umouPrimeLogWeight k := by
    intro k
    by_cases hkp : Nat.Prime k
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
        have h2 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hkp.two_le
        exact_mod_cast h2
      simp [umouPrimeLogWeight, hkp, Real.log_nonneg hk1]
    · simp [umouPrimeLogWeight, hkp]
  have h_rewrite :
      umouPrimePowerPairError n =
        (Finset.range (2 * n + 1)).sum (fun k =>
          umouProperPrimePowerWeight k * (ArithmeticFunction.vonMangoldt (2 * n - k) : ℝ) +
          umouPrimeLogWeight k * umouProperPrimePowerWeight (2 * n - k)) := by
    unfold umouPrimePowerPairError umouFullChebyshevPairSum umouPrimeLogPairSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _hk
    unfold umouProperPrimePowerWeight
    ring
  have h_nonneg : 0 ≤ umouPrimePowerPairError n := by
    rw [h_rewrite]
    apply Finset.sum_nonneg
    intro k _hk
    have h1 : 0 ≤ umouProperPrimePowerWeight k := h_pp_nonneg k
    have h2 : 0 ≤ (ArithmeticFunction.vonMangoldt (2 * n - k) : ℝ) :=
      ArithmeticFunction.vonMangoldt_nonneg
    have h3 : 0 ≤ umouPrimeLogWeight k := h_pl_nonneg k
    have h4 : 0 ≤ umouProperPrimePowerWeight (2 * n - k) := h_pp_nonneg (2 * n - k)
    nlinarith
  have h_bound :
      umouPrimePowerPairError n ≤
        (Finset.range (2 * n + 1)).sum (fun k =>
          Real.log (2 * n : ℝ) * umouProperPrimePowerWeight k +
          Real.log (2 * n : ℝ) * umouProperPrimePowerWeight (2 * n - k)) := by
    rw [h_rewrite]
    apply Finset.sum_le_sum
    intro k hk_mem
    have hk_lt : k < 2 * n + 1 := Finset.mem_range.mp hk_mem
    have hk_le : k ≤ 2 * n := by omega
    have hnk_le : 2 * n - k ≤ 2 * n := by omega
    have h_vm_hi : (ArithmeticFunction.vonMangoldt (2 * n - k) : ℝ) ≤ Real.log (2 * n : ℝ) :=
      (h_upper n (2 * n - k) hn hnk_le).1
    have h_pl_hi : umouPrimeLogWeight k ≤ Real.log (2 * n : ℝ) :=
      (h_upper n k hn hk_le).2
    have h_pp1 : 0 ≤ umouProperPrimePowerWeight k := h_pp_nonneg k
    have h_pp2 : 0 ≤ umouProperPrimePowerWeight (2 * n - k) := h_pp_nonneg (2 * n - k)
    nlinarith
  have h_reflect :
      (Finset.range (2 * n + 1)).sum (fun k => umouProperPrimePowerWeight (2 * n - k)) =
        umouProperPrimePowerSum (2 * n) := by
    have h_ref := Finset.sum_range_reflect umouProperPrimePowerWeight (2 * n + 1)
    simpa [umouProperPrimePowerSum] using h_ref
  have h_sum_collapse :
      (Finset.range (2 * n + 1)).sum (fun k =>
        Real.log (2 * n : ℝ) * umouProperPrimePowerWeight k +
        Real.log (2 * n : ℝ) * umouProperPrimePowerWeight (2 * n - k)) =
      2 * Real.log (2 * n : ℝ) * umouProperPrimePowerSum (2 * n) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h_reflect]
    unfold umouProperPrimePowerSum
    ring
  exact ⟨h_nonneg, le_trans h_bound (le_of_eq h_sum_collapse)⟩

/-- Explicit circle-method decomposition of the former monolithic `h_dual_bridge` into 4 auditable sub-hypotheses
    (arc orthogonality split, major-arc singular-series lower bound, minor-arc Path 2B bound, and 1D proper prime-power tail)
    plus the quantitative net-surplus closure margin at `N0 = 2002`. -/
structure UmouDecomposedDualBridgeAt2002
    (MajorArc MinorArc : ℕ → ℝ)
    (thetaGoldbach kappaPkt sigmaSpike epsMinor epsPrimePow : ℝ) : Prop where
  h_arc_split :
    ∀ n : ℕ, 2002 ≤ 2 * n → umouFullChebyshevPairSum n = MajorArc n + MinorArc n
  h_major_arc_lower :
    0 < umouNetGoldbachSurplus thetaGoldbach⁻¹ →
    ∀ n : ℕ, 2002 ≤ 2 * n →
      umouNetGoldbachSurplus thetaGoldbach⁻¹ * (2 * n : ℝ) ≤ MajorArc n
  h_minor_arc_path2b :
    (2 + (250 / 91 : ℝ) * (1685 / 2702 : ℝ) * (190491 / 210625 : ℝ) ≤ (323 / 91 : ℝ)) →
    ((10067 / 168875 : ℝ) ≤ kappaPkt - sigmaSpike) →
    ∀ n : ℕ, 2002 ≤ 2 * n → |MinorArc n| ≤ epsMinor * (2 * n : ℝ)
  h_proper_prime_power_1d :
    ∀ n : ℕ, 2002 ≤ 2 * n →
      2 * Real.log (2 * n : ℝ) * umouProperPrimePowerSum (2 * n) ≤ epsPrimePow * (2 * n : ℝ)
  h_margin :
    epsMinor + epsPrimePow < umouNetGoldbachSurplus thetaGoldbach⁻¹

/-- Theorem 35.5: The 4 decomposed circle-method sub-hypotheses combined with Theorem 35.4 unconditionally imply
    pointwise Chebyshev pair domination `umouPrimePowerPairError n < umouFullChebyshevPairSum n` for all `2n ≥ 2002`. -/
theorem umou_decomposed_bridge_implies_chebyshev_domination
    (MajorArc MinorArc : ℕ → ℝ)
    (thetaGoldbach kappaPkt sigmaSpike epsMinor epsPrimePow : ℝ)
    (h_surplus : 0 < umouNetGoldbachSurplus thetaGoldbach⁻¹)
    (h_pkt_save : (10067 / 168875 : ℝ) ≤ kappaPkt - sigmaSpike)
    (B : UmouDecomposedDualBridgeAt2002 MajorArc MinorArc thetaGoldbach kappaPkt sigmaSpike epsMinor epsPrimePow) :
    ∀ n : ℕ, 2002 ≤ 2 * n → umouPrimePowerPairError n < umouFullChebyshevPairSum n := by
  have h_bw :
      2 + (250 / 91 : ℝ) * (1685 / 2702 : ℝ) * (190491 / 210625 : ℝ) ≤ (323 / 91 : ℝ) := by
    norm_num
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have h_2n_pos : (0 : ℝ) < (2 * n : ℝ) := by
    have h_nat : (0 : ℕ) < 2 * n := by omega
    exact_mod_cast h_nat
  have h_split : umouFullChebyshevPairSum n = MajorArc n + MinorArc n :=
    B.h_arc_split n hn
  have h_maj : umouNetGoldbachSurplus thetaGoldbach⁻¹ * (2 * n : ℝ) ≤ MajorArc n :=
    B.h_major_arc_lower h_surplus n hn
  have h_min_abs : |MinorArc n| ≤ epsMinor * (2 * n : ℝ) :=
    B.h_minor_arc_path2b h_bw h_pkt_save n hn
  have h_min_lo : -(epsMinor * (2 * n : ℝ)) ≤ MinorArc n :=
    (abs_le.mp h_min_abs).1
  have h_err_2d :
      umouPrimePowerPairError n ≤ 2 * Real.log (2 * n : ℝ) * umouProperPrimePowerSum (2 * n) :=
    (umou_prime_power_pair_error_le_two_log_mul_proper_sum n hn1).2
  have h_err_1d :
      2 * Real.log (2 * n : ℝ) * umouProperPrimePowerSum (2 * n) ≤ epsPrimePow * (2 * n : ℝ) :=
    B.h_proper_prime_power_1d n hn
  have h_margin := B.h_margin
  have h_gap :
      (epsMinor + epsPrimePow) * (2 * n : ℝ) <
        umouNetGoldbachSurplus thetaGoldbach⁻¹ * (2 * n : ℝ) := by
    nlinarith
  linarith

/-- Theorem 35.6: Master 35-Module conditional Strong Goldbach reduction at `N0 = 2002` combining:
    (1) Lock A flat-shell three-spectrum large sieve (`80 * etaDual + 35 * etaShell ≤ 32 / 25`),
    (2) Lock B Path 2B 12th-moment spike density (`sigmaSpike ≤ 253581 / 506625`) & packet non-concentration (`94594 / 168875 ≤ kappaPkt`),
    (3) Sieve level link `h_level_link`,
    (4) Circle-method 4-component `UmouDecomposedDualBridgeAt2002` (powered by kernel 2D->1D Theorem 35.4), and
    (5) Module 33 unconditional kernel finite certificate `umou_executable_finite_cert_2002` (`4 ≤ 2n < 2002`). -/
theorem umou_35module_path2b_and_arc_decomposed_conditional_goldbach_at_2002
    (MajorArc MinorArc : ℕ → ℝ)
    (etaDual etaShell kappaPkt sigmaSpike thetaGoldbach epsMinor epsPrimePow : ℝ)
    (h_spectral_ls : 80 * etaDual + 35 * etaShell ≤ (32 / 25 : ℝ))
    (h_spike_12th : sigmaSpike ≤ (253581 / 506625 : ℝ))
    (h_packet_nonconc : (94594 / 168875 : ℝ) ≤ kappaPkt)
    (h_level_link :
      umouHolderEffectiveRP (2 / 5) (2 / 5)
        ((1 / 10 : ℝ) + (1 / 10 : ℝ) * umouExceptionalMaassGammaK etaDual etaShell) ≤ (127 / 1250 : ℝ) →
      (6123 / 10000 : ℝ) ≤ thetaGoldbach)
    (B : UmouDecomposedDualBridgeAt2002 MajorArc MinorArc thetaGoldbach kappaPkt sigmaSpike epsMinor epsPrimePow) :
    (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture := by
  have h_gamma : (123 / 250 : ℝ) ≤ umouExceptionalMaassGammaK etaDual etaShell :=
    (umou_flat_shell_kuznetsov_three_spectrum_large_sieve etaDual etaShell).2.2.2.2.mpr h_spectral_ls
  have h_rp :
      umouHolderEffectiveRP (2 / 5) (2 / 5)
        ((1 / 10 : ℝ) + (1 / 10 : ℝ) * umouExceptionalMaassGammaK etaDual etaShell) ≤ (127 / 1250 : ℝ) := by
    dsimp [umouHolderEffectiveRP]
    linarith
  have h_theta : (6123 / 10000 : ℝ) ≤ thetaGoldbach := h_level_link h_rp
  rcases umou_inv_theta_bound_of_critical_level thetaGoldbach h_theta with
    ⟨_h_pos, _h_inv_pos, _h_recip, _h_inv_le, h_surplus⟩
  have h_pkt_save : (10067 / 168875 : ℝ) ≤ kappaPkt - sigmaSpike := by
    linarith
  have h_dom : ∀ n : ℕ, 2002 ≤ 2 * n → umouPrimePowerPairError n < umouFullChebyshevPairSum n :=
    umou_decomposed_bridge_implies_chebyshev_domination
      MajorArc MinorArc thetaGoldbach kappaPkt sigmaSpike epsMinor epsPrimePow
      h_surplus h_pkt_save B
  have h_all_r2 : ∀ n : ℕ, 2 ≤ n → 0 < umouR2 n := by
    intro n hn2
    by_cases h_large : 2002 ≤ 2 * n
    · exact (umou_chebyshev_dominates_prime_powers_implies_r2_pos n (h_dom n h_large)).1
    · exact umou_executable_finite_cert_2002 n hn2 (by omega)
  refine ⟨h_all_r2, ?_⟩
  intro n hn2
  exact (umou_r2_pos_iff_strong_goldbach n).mp (h_all_r2 n hn2)

end Goldbach.UmouFareyDispersionAndDualBridgeDecomposition
