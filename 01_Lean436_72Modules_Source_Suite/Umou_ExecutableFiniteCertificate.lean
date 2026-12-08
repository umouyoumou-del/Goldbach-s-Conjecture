module

public import Umou_FlatShellKuznetsovSpectralDecomposition

@[expose] public section

namespace Goldbach.UmouExecutableFiniteCertificate

open Goldbach.UmouNonArchimedeanHeckeSieve
open Goldbach.UmouConditionalGoldbachSynthesis
open Goldbach.UmouGoldbachPrimeSpecAudit
open Goldbach.UmouHeathBrownParityAudit
open Goldbach.UmouSemiprimeKuznetsovAudit
open Goldbach.UmouParityWallPhase1Audit
open Goldbach.UmouLockAType2ReciprocityAudit
open Goldbach.UmouLockAQuarticReciprocityClosure
open Goldbach.UmouFlatShellKuznetsovSpectralDecomposition

def umouFiniteCertThreshold : ℕ := 2002

/-- The 14 primes below 47 (`47^2 = 2209 > 2002`), sufficient to test primality of all `q < 2209` via hardware `Nat.mod`. -/
def smallTrialPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

def isPrimeBelow2025 (q : ℕ) : Bool :=
  decide (2 ≤ q) && smallTrialPrimes.all (fun d => decide (q == d || q % d != 0))

theorem prime_lt_47_mem_smallTrialPrimes (p : ℕ) (hp : Nat.Prime p) (hlt : p < 47) :
    p ∈ smallTrialPrimes := by
  have hp2 : 2 ≤ p := hp.two_le
  rcases (by omega :
    p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨
    p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨
    p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨ p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 ∨
    p = 29 ∨ p = 30 ∨ p = 31 ∨ p = 32 ∨ p = 33 ∨ p = 34 ∨ p = 35 ∨ p = 36 ∨ p = 37 ∨
    p = 38 ∨ p = 39 ∨ p = 40 ∨ p = 41 ∨ p = 42 ∨ p = 43 ∨ p = 44 ∨ p = 45 ∨ p = 46)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | decide | exact absurd hp (by norm_num)

theorem isPrimeBelow2025_sound (q : ℕ) (hq : q < 2209) (h : isPrimeBelow2025 q = true) :
    Nat.Prime q := by
  unfold isPrimeBelow2025 at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hq2, h_trial⟩
  by_contra h_not_prime
  have hp_prime : Nat.Prime q.minFac := Nat.minFac_prime (by omega)
  have hp_dvd : q.minFac ∣ q := Nat.minFac_dvd q
  have hp_mod : q % q.minFac = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
  have hp_sq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) h_not_prime
  have hp_lt47 : q.minFac < 47 := by nlinarith
  have hp_mem : q.minFac ∈ smallTrialPrimes :=
    prime_lt_47_mem_smallTrialPrimes q.minFac hp_prime hp_lt47
  have h_ok := h_trial q.minFac hp_mem
  rw [decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h_ok
  rcases h_ok with h_eq | h_ne_mod
  · exact h_not_prime (h_eq ▸ hp_prime)
  · exact h_ne_mod hp_mod

def umouCertWitnessPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

/-- Specification-level Boolean Goldbach witness check using `Nat.Prime`. -/
def umouCheckEvenGoldbach (n : ℕ) : Bool :=
  umouCertWitnessPrimes.any (fun p =>
    decide (Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ p ≤ 2 * n))

theorem umou_check_even_goldbach_sound
    (n : ℕ)
    (h_ok : umouCheckEvenGoldbach n = true) :
    0 < umouR2 n := by
  unfold umouCheckEvenGoldbach at h_ok
  rw [List.any_eq_true] at h_ok
  rcases h_ok with ⟨p, _hp_mem, hp_dec⟩
  rw [decide_eq_true_eq] at hp_dec
  rcases hp_dec with ⟨hp_prime, hq_prime, hp_le⟩
  rw [umou_r2_pos_iff_strong_goldbach]
  refine ⟨p, 2 * n - p, hp_prime, hq_prime, ?_⟩
  omega

/-- Fast kernel-decidable Goldbach witness check using 14-prime `Nat.mod` trial division (`0` extra `maxRecDepth`). -/
def umouCheckEvenGoldbachFast (n : ℕ) : Bool :=
  umouCertWitnessPrimes.any (fun p =>
    isPrimeBelow2025 p && isPrimeBelow2025 (2 * n - p) && decide (p ≤ 2 * n))

theorem umou_check_even_goldbach_fast_sound
    (n : ℕ) (hn : 2 * n < 2209) (h : umouCheckEvenGoldbachFast n = true) :
    0 < umouR2 n := by
  apply umou_check_even_goldbach_sound n
  unfold umouCheckEvenGoldbachFast at h
  rw [List.any_eq_true] at h
  rcases h with ⟨p, hp_mem, hp_all⟩
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp_all
  rcases hp_all with ⟨⟨hp_fast, hq_fast⟩, hp_le⟩
  have hp_prime : Nat.Prime p := isPrimeBelow2025_sound p (by omega) hp_fast
  have hq_prime : Nat.Prime (2 * n - p) := isPrimeBelow2025_sound (2 * n - p) (by omega) hq_fast
  unfold umouCheckEvenGoldbach
  rw [List.any_eq_true]
  refine ⟨p, hp_mem, ?_⟩
  rw [decide_eq_true_eq]
  exact ⟨hp_prime, hq_prime, hp_le⟩

theorem umou_mem_range'_one (n : ℕ) :
    ∀ s len : ℕ, s ≤ n → n < s + len → n ∈ List.range' s len
  | _, 0, _h_lo, h_hi => by omega
  | s, len + 1, h_lo, h_hi => by
    simp only [List.range', List.mem_cons]
    by_cases heq : n = s
    · exact Or.inl heq
    · exact Or.inr (umou_mem_range'_one n (s + 1) len (by omega) (by omega))

-- Five 200-integer sub-intervals proved via standard kernel `decide` with default `maxRecDepth` (zero `native_decide`)
theorem umou_finite_cert_chunk_1 :
    (List.range' 2 200).all umouCheckEvenGoldbachFast = true := by decide

theorem umou_finite_cert_chunk_2 :
    (List.range' 202 200).all umouCheckEvenGoldbachFast = true := by decide

theorem umou_finite_cert_chunk_3 :
    (List.range' 402 200).all umouCheckEvenGoldbachFast = true := by decide

theorem umou_finite_cert_chunk_4 :
    (List.range' 602 200).all umouCheckEvenGoldbachFast = true := by decide

theorem umou_finite_cert_chunk_5 :
    (List.range' 802 199).all umouCheckEvenGoldbachFast = true := by decide

/-- Unconditional kernel-verified finite interval certificate for all even `4 ≤ 2n < 2002` (`2 ≤ n ≤ 1000`). -/
theorem umou_executable_finite_cert_2002 :
    ∀ n : ℕ, 2 ≤ n → 2 * n < 2002 → 0 < umouR2 n := by
  intro n hn_lo hn_hi
  apply umou_check_even_goldbach_fast_sound n (by omega)
  by_cases h1 : n < 202
  · exact List.all_eq_true.mp umou_finite_cert_chunk_1 n
      (umou_mem_range'_one n 2 200 hn_lo (by omega))
  · by_cases h2 : n < 402
    · exact List.all_eq_true.mp umou_finite_cert_chunk_2 n
        (umou_mem_range'_one n 202 200 (by omega) (by omega))
    · by_cases h3 : n < 602
      · exact List.all_eq_true.mp umou_finite_cert_chunk_3 n
          (umou_mem_range'_one n 402 200 (by omega) (by omega))
      · by_cases h4 : n < 802
        · exact List.all_eq_true.mp umou_finite_cert_chunk_4 n
            (umou_mem_range'_one n 602 200 (by omega) (by omega))
        · exact List.all_eq_true.mp umou_finite_cert_chunk_5 n
            (umou_mem_range'_one n 802 199 (by omega) (by omega))

theorem umou_inv_theta_bound_of_critical_level
    (thetaGoldbach : ℝ)
    (h_theta : (6123 / 10000 : ℝ) ≤ thetaGoldbach) :
    0 < thetaGoldbach ∧
    0 < thetaGoldbach⁻¹ ∧
    thetaGoldbach * thetaGoldbach⁻¹ = 1 ∧
    thetaGoldbach⁻¹ ≤ (10000 / 6123 : ℝ) ∧
    0 < umouNetGoldbachSurplus thetaGoldbach⁻¹ := by
  have h_pos : (0 : ℝ) < thetaGoldbach := by linarith
  have h_inv_pos : (0 : ℝ) < thetaGoldbach⁻¹ := by positivity
  have h_ne : thetaGoldbach ≠ 0 := ne_of_gt h_pos
  have h_recip : thetaGoldbach * thetaGoldbach⁻¹ = 1 := mul_inv_cancel₀ h_ne
  have h_inv_le : thetaGoldbach⁻¹ ≤ (10000 / 6123 : ℝ) := by nlinarith
  have h_surplus : 0 < umouNetGoldbachSurplus thetaGoldbach⁻¹ := by
    dsimp [umouNetGoldbachSurplus, umouNarrowStripPenalty]
    linarith
  exact ⟨h_pos, h_inv_pos, h_recip, h_inv_le, h_surplus⟩

/-- Module 30 conditional reduction with `h_finite_cert` unconditionally discharged at `N0 = 2002`
    and redundant `(invTheta, h_inv_pos, h_recip)` eliminated. -/
theorem umou_dual_lock_30module_cert_discharged_at_2002
    (deltaPostBC varthetaTop9Pct thetaGoldbach : ℝ)
    (h_lock_a_post_bc : (121 / 5000 : ℝ) ≤ deltaPostBC)
    (h_lock_b_top_sliver : varthetaTop9Pct ≤ (141 / 250 : ℝ))
    (h_level_link :
      umouHolderEffectiveRP (2 / 5) (2 / 5) ((1 / 10 : ℝ) + (1 / 40 : ℝ) + deltaPostBC) ≤ (127 / 1250 : ℝ) →
      (6123 / 10000 : ℝ) ≤ thetaGoldbach)
    (h_dual_bridge :
      (2 + (250 / 91 : ℝ) * (1685 / 2702 : ℝ) * (190491 / 210625 : ℝ) ≤ (323 / 91 : ℝ)) →
      (2 + (250 / 91 : ℝ) * varthetaTop9Pct ≤ (323 / 91 : ℝ)) →
      0 < umouNetGoldbachSurplus thetaGoldbach⁻¹ →
      ∀ n : ℕ, 2002 ≤ 2 * n → umouPrimePowerPairError n < umouFullChebyshevPairSum n) :
    (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture := by
  have h_rp :
      umouHolderEffectiveRP (2 / 5) (2 / 5) ((1 / 10 : ℝ) + (1 / 40 : ℝ) + deltaPostBC) ≤ (127 / 1250 : ℝ) := by
    dsimp [umouHolderEffectiveRP]
    linarith
  have h_theta : (6123 / 10000 : ℝ) ≤ thetaGoldbach := h_level_link h_rp
  rcases umou_inv_theta_bound_of_critical_level thetaGoldbach h_theta with
    ⟨_h_pos, h_inv_pos, h_recip, _h_inv_le, _h_surplus⟩
  exact umou_dual_lock_30module_master_synthesis
    2002 deltaPostBC varthetaTop9Pct thetaGoldbach thetaGoldbach⁻¹
    h_lock_a_post_bc h_lock_b_top_sliver h_inv_pos h_recip
    h_level_link h_dual_bridge umou_executable_finite_cert_2002

/-- Explicit ledger encapsulating the exact 4 remaining conditional analytic/bridge hypotheses at `N0 = 2002`
    after `h_finite_cert` and `invTheta` are kernel-discharged. -/
structure UmouConditionalAnalyticHypothesesAt2002
    (etaDual etaShell varthetaTop9Pct thetaGoldbach : ℝ) : Prop where
  h_spectral_ls : 80 * etaDual + 35 * etaShell ≤ (32 / 25 : ℝ)
  h_lock_b_top_sliver : varthetaTop9Pct ≤ (141 / 250 : ℝ)
  h_level_link :
    umouHolderEffectiveRP (2 / 5) (2 / 5)
      ((1 / 10 : ℝ) + (1 / 10 : ℝ) * umouExceptionalMaassGammaK etaDual etaShell) ≤ (127 / 1250 : ℝ) →
    (6123 / 10000 : ℝ) ≤ thetaGoldbach
  h_dual_bridge :
    (2 + (250 / 91 : ℝ) * (1685 / 2702 : ℝ) * (190491 / 210625 : ℝ) ≤ (323 / 91 : ℝ)) →
    (2 + (250 / 91 : ℝ) * varthetaTop9Pct ≤ (323 / 91 : ℝ)) →
    0 < umouNetGoldbachSurplus thetaGoldbach⁻¹ →
    ∀ n : ℕ, 2002 ≤ 2 * n → umouPrimePowerPairError n < umouFullChebyshevPairSum n

/-- Module 33 conditional Strong Goldbach reduction at `N0 = 2002`:
    `h_finite_cert` is unconditionally proved in the Lean 4.36 kernel via pure `decide`,
    leaving only the 4 transparent analytic hypotheses in `UmouConditionalAnalyticHypothesesAt2002`. -/
theorem umou_33module_cert_discharged_conditional_goldbach
    (etaDual etaShell varthetaTop9Pct thetaGoldbach : ℝ)
    (H : UmouConditionalAnalyticHypothesesAt2002 etaDual etaShell varthetaTop9Pct thetaGoldbach) :
    (∀ n : ℕ, 2 ≤ n → 0 < umouR2 n) ∧ UmouStrongGoldbachConjecture := by
  have h_gamma : (123 / 250 : ℝ) ≤ umouExceptionalMaassGammaK etaDual etaShell :=
    (umou_flat_shell_kuznetsov_three_spectrum_large_sieve etaDual etaShell).2.2.2.2.mpr H.h_spectral_ls
  have h_rp :
      umouHolderEffectiveRP (2 / 5) (2 / 5)
        ((1 / 10 : ℝ) + (1 / 10 : ℝ) * umouExceptionalMaassGammaK etaDual etaShell) ≤ (127 / 1250 : ℝ) := by
    dsimp [umouHolderEffectiveRP]
    linarith
  have h_theta : (6123 / 10000 : ℝ) ≤ thetaGoldbach := H.h_level_link h_rp
  rcases umou_inv_theta_bound_of_critical_level thetaGoldbach h_theta with
    ⟨_h_pos, h_inv_pos, h_recip, _h_inv_le, _h_surplus⟩
  exact umou_32module_spectral_reciprocity_master_goldbach_synthesis
    2002 etaDual etaShell varthetaTop9Pct thetaGoldbach thetaGoldbach⁻¹
    H.h_spectral_ls H.h_lock_b_top_sliver h_inv_pos h_recip
    H.h_level_link H.h_dual_bridge umou_executable_finite_cert_2002

end Goldbach.UmouExecutableFiniteCertificate
