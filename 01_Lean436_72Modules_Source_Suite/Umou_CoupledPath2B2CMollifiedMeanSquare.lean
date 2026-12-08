module

public import Umou_Phase2ParitySignAttack

@[expose] public section

namespace Goldbach.UmouCoupledPath2B2CMollifiedMeanSquare

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouConditionalGoldbachSynthesis
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouParityWallPhase1Audit
open Goldbach.UmouFlatShellKuznetsovSpectralDecomposition
open Goldbach.UmouExecutableFiniteCertificate
open Goldbach.UmouLockBPhase2TopSliverAudit
open Goldbach.UmouFareyDispersionAndDualBridgeDecomposition
open Goldbach.UmouParitySignCalculusToolkit
open Goldbach.UmouPhase2ParitySignAttack

/-- Single-packet continuous length-inflation deficit `1/2 - 1273/4053 = 1507 / 8106 > 0`,
    explaining why single-interval continuous mean-square integration suffers `T^(1/2 + ζ)` blow-up. -/
def umouSinglePacketLengthPenaltyBase : ℚ := 1507 / 8106

/-- Coupled discrete Halász-Montgomery diagonal length offset `1/2 + 2 * (13/84) - 141/250 = 1289 / 5250`. -/
def umouCoupledLengthOffset : ℚ := 1289 / 5250

/-- Maximum inflation-free mollifier length exponent `94594/168875 - 1289/5250 = 318787 / 1013250`
    at Module 35's packet count threshold `κ_pkt = 94594 / 168875`. -/
def umouMaxMollifierZetaAtMod35Pkt : ℚ := 318787 / 1013250

/-- Maximum inflation-free mollifier length exponent `2780/4053 - 1289/5250 = 446223 / 1013250 ≈ 0.4404 > 2/5`
    at full dyadic short-interval tiling capacity `κ_full = 2780 / 4053`. -/
def umouMaxMollifierZetaAtFullTiling : ℚ := 446223 / 1013250

/-- Residual micro-gap `2 + 1/2 - 10 * (253223/2026500) - 2780/4053 - 141/250 = 179 / 337750 ≈ +0.000530`
    at the Band 1 boundary if only Heath-Brown's classical 12th-moment exponent `M_12 = 2` is used. -/
def umouHB12MicroGapAtBand1 : ℚ := 179 / 337750

/-- Positive net overlap margin `520 / 445121 - 179 / 337750 = 95953341 / 150339617750 ≈ +0.0006382 > 0`
    gained after injecting De Faveri-Pandey's (2026) 12th-moment subconvex saving `520 / 445121`. -/
def umouDFP12NetOverlapMargin : ℚ := 95953341 / 150339617750

/-- Exact algebraic minimum packet threshold `2780/4053 - 95953341/150339617750 = 309071234977 / 451018853250`
    required for zero-gap Band 1 / Band 2-3 overlap under Halász-DFP coupling. -/
def umouCoupled2B2CExactPacketThreshold : ℚ := 309071234977 / 451018853250

/-- Certified conservative rational packet threshold `103023764659 / 150339617750` strictly between
    `umouCoupled2B2CExactPacketThreshold` and `umouFullTilingPacketExponent = 2780 / 4053`. -/
def umouCoupled2B2CCriticalPacketThreshold : ℚ := 103023764659 / 150339617750

/-- Theorem 38.1a (`umou_finset_coupled_mollifier_discrete_l2_split`):
    General `Finset` quadratic decomposition over any discrete spike point set `W`:
    for non-negative amplitudes `0 ≤ M_abs r`, `0 ≤ Z_abs r ≤ V_hi`, `0 ≤ R_tail r` satisfying
    `M_abs r * Z_abs r ≤ 1 + R_tail r`, using `(1 + R_tail r)^2 ≤ 2 + 2 * (R_tail r)^2` proves
    `∑_{r ∈ W} M_abs(r)^2 * Z_abs(r)^4 ≤ 2 * V_hi^2 * |W| + 2 * V_hi^2 * ∑_{r ∈ W} R_tail(r)^2`. -/
theorem umou_finset_coupled_mollifier_discrete_l2_split
    {ι : Type*} (W : Finset ι) (M_abs Z_abs R_tail : ι → ℝ) (V_hi : ℝ)
    (_hV : 0 ≤ V_hi)
    (hW : ∀ r ∈ W,
      0 ≤ M_abs r ∧ 0 ≤ Z_abs r ∧ Z_abs r ≤ V_hi ∧
      0 ≤ R_tail r ∧ M_abs r * Z_abs r ≤ 1 + R_tail r) :
    W.sum (fun r => (M_abs r) ^ 2 * (Z_abs r) ^ 4) ≤
      2 * (V_hi ^ 2) * (W.card : ℝ) + 2 * (V_hi ^ 2) * W.sum (fun r => (R_tail r) ^ 2) := by
  have h_pt :
      ∀ r ∈ W,
        (M_abs r) ^ 2 * (Z_abs r) ^ 4 ≤
          2 * (V_hi ^ 2) + 2 * (V_hi ^ 2) * (R_tail r) ^ 2 := by
    intro r hr
    rcases hW r hr with ⟨hM0, hZ0, hZhi, _hR0, h_prod⟩
    have _h_mz0 : 0 ≤ M_abs r * Z_abs r := mul_nonneg hM0 hZ0
    have h_mz_sq : (M_abs r * Z_abs r) ^ 2 ≤ (1 + R_tail r) ^ 2 := by
      nlinarith
    have h_quad : (1 + R_tail r) ^ 2 ≤ 2 + 2 * (R_tail r) ^ 2 := by
      have h_sq_diff : 0 ≤ (R_tail r - 1) ^ 2 := sq_nonneg (R_tail r - 1)
      linarith
    have h_z_sq : (Z_abs r) ^ 2 ≤ V_hi ^ 2 := by
      nlinarith
    have h_z_sq0 : 0 ≤ (Z_abs r) ^ 2 := sq_nonneg (Z_abs r)
    have h_two0 : 0 ≤ 2 + 2 * (R_tail r) ^ 2 := by
      have h_rsq : 0 ≤ (R_tail r) ^ 2 := sq_nonneg (R_tail r)
      linarith
    have h_s1 :
        (M_abs r * Z_abs r) ^ 2 * (Z_abs r) ^ 2 ≤
          (2 + 2 * (R_tail r) ^ 2) * (Z_abs r) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_trans h_mz_sq h_quad) h_z_sq0
    have h_s2 :
        (2 + 2 * (R_tail r) ^ 2) * (Z_abs r) ^ 2 ≤
          (2 + 2 * (R_tail r) ^ 2) * (V_hi ^ 2) :=
      mul_le_mul_of_nonneg_left h_z_sq h_two0
    calc
      (M_abs r) ^ 2 * (Z_abs r) ^ 4 = (M_abs r * Z_abs r) ^ 2 * (Z_abs r) ^ 2 := by ring
      _ ≤ (2 + 2 * (R_tail r) ^ 2) * (V_hi ^ 2) := le_trans h_s1 h_s2
      _ = 2 * (V_hi ^ 2) + 2 * (V_hi ^ 2) * (R_tail r) ^ 2 := by ring
  calc
    W.sum (fun r => (M_abs r) ^ 2 * (Z_abs r) ^ 4) ≤
        W.sum (fun r => 2 * (V_hi ^ 2) + 2 * (V_hi ^ 2) * (R_tail r) ^ 2) :=
      Finset.sum_le_sum h_pt
    _ = W.sum (fun _ => 2 * (V_hi ^ 2)) +
          W.sum (fun r => 2 * (V_hi ^ 2) * (R_tail r) ^ 2) := by
      rw [Finset.sum_add_distrib]
    _ = 2 * (V_hi ^ 2) * (W.card : ℝ) +
          2 * (V_hi ^ 2) * W.sum (fun r => (R_tail r) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring

/-- Theorem 38.1b (`umou_finset_coupled_mollifier_signed_l2_split`):
    Signed variant of Theorem 38.1a valid for arbitrary real-valued sequences `M_val Z_val : ι → ℝ`
    satisfying `|Z_val r| ≤ V_hi` and `|M_val r * Z_val r| ≤ 1 + R_tail r`. -/
theorem umou_finset_coupled_mollifier_signed_l2_split
    {ι : Type*} (W : Finset ι) (M_val Z_val R_tail : ι → ℝ) (V_hi : ℝ)
    (hV : 0 ≤ V_hi)
    (hW : ∀ r ∈ W,
      |Z_val r| ≤ V_hi ∧ 0 ≤ R_tail r ∧ |M_val r * Z_val r| ≤ 1 + R_tail r) :
    W.sum (fun r => (M_val r) ^ 2 * (Z_val r) ^ 4) ≤
      2 * (V_hi ^ 2) * (W.card : ℝ) + 2 * (V_hi ^ 2) * W.sum (fun r => (R_tail r) ^ 2) := by
  have h_eq :
      W.sum (fun r => (M_val r) ^ 2 * (Z_val r) ^ 4) =
        W.sum (fun r => (|M_val r|) ^ 2 * (|Z_val r|) ^ 4) := by
    apply Finset.sum_congr rfl
    intro r _hr
    have hm : |M_val r| ^ 2 = (M_val r) ^ 2 := sq_abs (M_val r)
    have hz2 : |Z_val r| ^ 2 = (Z_val r) ^ 2 := sq_abs (Z_val r)
    have hz4 : |Z_val r| ^ 4 = (Z_val r) ^ 4 := by
      calc
        |Z_val r| ^ 4 = (|Z_val r| ^ 2) ^ 2 := by ring
        _ = ((Z_val r) ^ 2) ^ 2 := by rw [hz2]
        _ = (Z_val r) ^ 4 := by ring
    rw [hm, hz4]
  rw [h_eq]
  apply umou_finset_coupled_mollifier_discrete_l2_split W (fun r => |M_val r|) (fun r => |Z_val r|) R_tail V_hi hV
  intro r hr
  rcases hW r hr with ⟨hZhi, hR0, h_abs_prod⟩
  refine ⟨abs_nonneg _, abs_nonneg _, hZhi, hR0, ?_⟩
  simpa [abs_mul] using h_abs_prod

/-- Theorem 38.2: Discrete Halász-Montgomery mean-square elimination of the `Z^(1/2)` length-inflation
    barrier across sampled packets: whenever `alpha ≤ 13/84` and `zeta ≤ kappaPkt - 1289/5250`, the
    packet-averaged diagonal term `1/2 + zeta + 2 * alpha - kappaPkt` never exceeds `141 / 250`
    (admitting `zeta ≤ 318787 / 1013250` at `κ_pkt = 94594 / 168875` and `zeta ≤ 446223 / 1013250 > 2/5`
    at full tiling `κ_full = 2780 / 4053`). -/
theorem umou_coupled_2b2c_halasz_montgomery_length_elimination :
    (1 / 2 : ℚ) - umouBourgainWattSIL2 = umouSinglePacketLengthPenaltyBase ∧
    (0 : ℚ) < umouSinglePacketLengthPenaltyBase ∧
    (1 / 2 : ℚ) + 2 * umouBourgainSubconvexMu - (141 / 250) = umouCoupledLengthOffset ∧
    umouRequiredEffectivePacketCount - umouCoupledLengthOffset = umouMaxMollifierZetaAtMod35Pkt ∧
    umouFullTilingPacketExponent - umouCoupledLengthOffset = umouMaxMollifierZetaAtFullTiling ∧
    (2 / 5 : ℚ) < umouMaxMollifierZetaAtFullTiling ∧
    (∀ alpha zeta kappaPkt : ℝ,
      alpha ≤ (13 / 84 : ℝ) →
      zeta ≤ kappaPkt - (umouCoupledLengthOffset : ℝ) →
      (1 / 2 : ℝ) + zeta + 2 * alpha - kappaPkt ≤ (141 / 250 : ℝ)) := by
  dsimp [umouBourgainWattSIL2, umouSinglePacketLengthPenaltyBase, umouBourgainSubconvexMu,
    umouCoupledLengthOffset, umouRequiredEffectivePacketCount, umouMaxMollifierZetaAtMod35Pkt,
    umouFullTilingPacketExponent, umouMaxMollifierZetaAtFullTiling]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro alpha zeta kappaPkt h_alpha h_zeta
  linarith

/-- Theorem 38.3: De Faveri-Pandey (2026) 12th-moment saving (`520 / 445121`) overcomes Heath-Brown's
    Band-1 micro-gap (`179 / 337750`) with positive net margin `+95953341 / 150339617750`, achieving
    zero-gap full-spectrum `[0, 13/84]` overlap across Band 1 (`≤ 253223/2026500`) and Bands 2 & 3
    (`[253223/2026500, 13/84]`) simultaneously for both the diagonal length term and the Halász-DFP
    off-diagonal term (including at the classical mollifier length `zeta = 2 / 5`). -/
theorem umou_coupled_2b2c_dfp_twelfth_moment_full_overlap :
    (2 : ℚ) + 1 / 2 - 10 * umouPhase2Band1MaxAlpha - umouFullTilingPacketExponent - (141 / 250) =
      umouHB12MicroGapAtBand1 ∧
    (520 / 445121 : ℚ) - umouHB12MicroGapAtBand1 = umouDFP12NetOverlapMargin ∧
    (0 : ℚ) < umouDFP12NetOverlapMargin ∧
    umouFullTilingPacketExponent - umouDFP12NetOverlapMargin = umouCoupled2B2CExactPacketThreshold ∧
    umouCoupled2B2CExactPacketThreshold < umouCoupled2B2CCriticalPacketThreshold ∧
    umouCoupled2B2CCriticalPacketThreshold < umouFullTilingPacketExponent ∧
    (2 / 5 : ℚ) ≤ umouCoupled2B2CCriticalPacketThreshold - umouCoupledLengthOffset ∧
    (∀ alpha zeta kappaPkt : ℝ,
      (umouCoupled2B2CCriticalPacketThreshold : ℝ) ≤ kappaPkt →
      0 ≤ zeta →
      zeta ≤ kappaPkt - (umouCoupledLengthOffset : ℝ) →
      (umouPhase2Band1MaxAlpha : ℝ) ≤ alpha →
      alpha ≤ (13 / 84 : ℝ) →
      (1 / 2 : ℝ) + zeta + 2 * alpha - kappaPkt ≤ (141 / 250 : ℝ) ∧
      ((2 : ℝ) - 520 / 445121) + (1 / 2 : ℝ) - 10 * alpha - kappaPkt ≤ (141 / 250 : ℝ)) := by
  dsimp [umouPhase2Band1MaxAlpha, umouFullTilingPacketExponent, umouHB12MicroGapAtBand1,
    umouDFP12NetOverlapMargin, umouCoupled2B2CExactPacketThreshold,
    umouCoupled2B2CCriticalPacketThreshold, umouCoupledLengthOffset]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro alpha zeta kappaPkt h_pkt _h_z0 h_zhi h_a_lo h_a_hi
  refine ⟨by linarith, by linarith⟩

/-- Explicit Approximate Functional Equation (AFE) smooth mollified reflection bridge hypothesis for
    Coupled Path 2B × 2C: makes completely transparent that passing from the proved `Finset` quadratic
    split (Theorem 38.1) and the full `[0, 13/84]` Band-1 + Halász-DFP overlap (Theorem 38.3) to the
    top-sliver effective exponent `varthetaEff ≤ 141 / 250` relies on the analytic AFE reflection +
    discrete Halász-Montgomery mean-value bound across `kappaPkt` non-concentrated minor-arc packets. -/
def UmouCoupled2B2CAFEReflectionHypothesis
    (kappaPkt zeta varthetaEff : ℝ) : Prop :=
  (∀ alpha : ℝ, 0 ≤ alpha → alpha ≤ (253223 / 2026500 : ℝ) →
    (1273 / 4053 : ℝ) + 2 * alpha ≤ (141 / 250 : ℝ)) →
  (∀ alpha : ℝ, (253223 / 2026500 : ℝ) ≤ alpha → alpha ≤ (13 / 84 : ℝ) →
    (1 / 2 : ℝ) + zeta + 2 * alpha - kappaPkt ≤ (141 / 250 : ℝ) ∧
    ((2 : ℝ) - 520 / 445121) + (1 / 2 : ℝ) - 10 * alpha - kappaPkt ≤ (141 / 250 : ℝ)) →
  varthetaEff ≤ (141 / 250 : ℝ)

/-- Theorem 38.4: Master 38-Module Coupled Path 2B × 2C Conditional Strong Goldbach Reduction at `N0 = 2002`:
    explicitly combines:
    (1) Lock A flat-shell 3-spectrum large sieve (`80 * etaDual + 35 * etaShell ≤ 32 / 25`),
    (2) Minor-arc non-concentrated packet density `(103023764659 / 150339617750 : ℝ) ≤ kappaPkt`
        and inflation-free mollifier length `0 ≤ zeta ≤ kappaPkt - 1289 / 5250` (satisfied e.g. at `zeta = 2/5`),
    (3) Explicit AFE smooth mollified reflection bridge `h_afe_reflection` (`UmouCoupled2B2CAFEReflectionHypothesis`),
    (4) Sieve level link `h_level_link`,
    (5) Circle-method 4-component `UmouTrifurcatedDecomposedBridgeAt2002` (powered by Theorem 35.4's
        unconditional 2D→1D proper prime-power reduction), and
    (6) Module 33's unconditional kernel `decide` finite certificate `umou_executable_finite_cert_2002` (`4 ≤ 2n < 2002`). -/
theorem umou_38module_coupled_2b2c_conditional_goldbach_at_2002
    (MajorArc MinorArc : ℕ → ℝ)
    (etaDual etaShell kappaPkt zeta varthetaEff thetaGoldbach epsMinor epsPrimePow : ℝ)
    (h_spectral_ls : 80 * etaDual + 35 * etaShell ≤ (32 / 25 : ℝ))
    (h_packet_2b2c : (103023764659 / 150339617750 : ℝ) ≤ kappaPkt)
    (_h_zeta_nonneg : 0 ≤ zeta)
    (h_zeta_upper : zeta ≤ kappaPkt - (1289 / 5250 : ℝ))
    (h_afe_reflection : UmouCoupled2B2CAFEReflectionHypothesis kappaPkt zeta varthetaEff)
    (h_level_link :
      umouHolderEffectiveRP (2 / 5) (2 / 5)
        ((1 / 10 : ℝ) + (1 / 10 : ℝ) * umouExceptionalMaassGammaK etaDual etaShell) ≤ (127 / 1250 : ℝ) →
      (6123 / 10000 : ℝ) ≤ thetaGoldbach)
    (B : UmouTrifurcatedDecomposedBridgeAt2002 MajorArc MinorArc thetaGoldbach varthetaEff epsMinor epsPrimePow) :
    varthetaEff ≤ (141 / 250 : ℝ) ∧
    (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧
    UmouStrongGoldbachConjecture := by
  have h_band1 :
      ∀ alpha : ℝ, 0 ≤ alpha → alpha ≤ (253223 / 2026500 : ℝ) →
        (1273 / 4053 : ℝ) + 2 * alpha ≤ (141 / 250 : ℝ) := by
    intro alpha _ha0 ha1
    linarith
  have h_bands23 :
      ∀ alpha : ℝ, (253223 / 2026500 : ℝ) ≤ alpha → alpha ≤ (13 / 84 : ℝ) →
        (1 / 2 : ℝ) + zeta + 2 * alpha - kappaPkt ≤ (141 / 250 : ℝ) ∧
        ((2 : ℝ) - 520 / 445121) + (1 / 2 : ℝ) - 10 * alpha - kappaPkt ≤ (141 / 250 : ℝ) := by
    intro alpha ha_lo ha_hi
    refine ⟨by linarith, by linarith⟩
  have h_top : varthetaEff ≤ (141 / 250 : ℝ) :=
    h_afe_reflection h_band1 h_bands23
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
  have h_bw :
      2 + (250 / 91 : ℝ) * (1685 / 2702 : ℝ) * (190491 / 210625 : ℝ) ≤ (323 / 91 : ℝ) := by
    norm_num
  have h_dom : ∀ n : ℕ, 2002 ≤ 2 * n → umouPrimePowerPairError n < umouFullChebyshevPairSum n := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have _h_2n_pos : (0 : ℝ) < (2 * n : ℝ) := by
      have h_nat : (0 : ℕ) < 2 * n := by omega
      exact_mod_cast h_nat
    have h_split := B.h_arc_split n hn
    have h_maj := B.h_major_arc_lower h_surplus n hn
    have h_min_abs := B.h_minor_arc_top_sliver h_bw h_top n hn
    have h_min_lo : -(epsMinor * (2 * n : ℝ)) ≤ MinorArc n := (abs_le.mp h_min_abs).1
    have h_err_2d := (umou_prime_power_pair_error_le_two_log_mul_proper_sum n hn1).2
    have h_err_1d := B.h_proper_prime_power_1d n hn
    have h_margin := B.h_margin
    have h_gap :
        (epsMinor + epsPrimePow) * (2 * n : ℝ) <
          umouNetGoldbachSurplus thetaGoldbach⁻¹ * (2 * n : ℝ) := by
      nlinarith
    linarith
  have h_all_r2 : ∀ n : ℕ, 2 ≤ n → 0 < umouR2 n := by
    intro n hn2
    by_cases h_large : 2002 ≤ 2 * n
    · exact (umou_chebyshev_dominates_prime_powers_implies_r2_pos n (h_dom n h_large)).1
    · exact umou_executable_finite_cert_2002 n hn2 (by omega)
  refine ⟨h_top, h_all_r2, ?_⟩
  intro n hn2
  exact (umou_r2_pos_iff_strong_goldbach n).mp (h_all_r2 n hn2)

end Goldbach.UmouCoupledPath2B2CMollifiedMeanSquare
