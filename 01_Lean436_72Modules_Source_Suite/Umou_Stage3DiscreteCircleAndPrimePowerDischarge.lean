module

public import Umou_Phase2CompleteClosureSynthesis
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Goldbach.UmouStage3DiscreteCircleAndPrimePowerDischarge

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
open Goldbach.UmouCoupledPath2B2CMollifiedMeanSquare
open Goldbach.UmouPhase2CompleteClosureSynthesis

/-!
# Module 40: Stage 3 Discrete Circle Method, `N0 = 10000` Finite Certificate, and Unconditional Prime-Power Discharge
-/

/-- Stage 3 finite kernel-verified Goldbach certificate threshold `N_0 = 10000`. -/
def umouStage3FiniteCertThreshold : ℕ := 10000

/-- Asymptotic prime-power discharge threshold `(32 / (1/6))^4 = 192^4 = 1358954496`. -/
def umouStage3PrimePowerAsymptoticCutoff : ℕ := 1358954496

/-- The 25 primes strictly below `101` (`101^2 = 10201 > 10000`), sufficient to test primality of all `q < 10201`. -/
def smallTrialPrimes101 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
   47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

/-- Hardware `Nat.mod` trial-division primality test valid for all `q < 101^2 = 10201`. -/
def isPrimeBelow10201 (q : ℕ) : Bool :=
  Nat.ble 2 q && smallTrialPrimes101.all (fun d => (q == d) || (q % d != 0))

/-- Auxiliary decidable classification of every `p < 101`: either `< 2`, in `smallTrialPrimes101`, or composite. -/
def umouClassifyBelow101 (p : ℕ) : Bool :=
  decide (p < 2) || decide (p ∈ smallTrialPrimes101) ||
    smallTrialPrimes101.any (fun d => decide (1 < d ∧ d < p ∧ p % d = 0))

theorem umou_classify_below_101_all :
    (List.range' 0 101).all umouClassifyBelow101 = true := by decide

theorem prime_lt_101_mem_smallTrialPrimes101 (p : ℕ) (hp : Nat.Prime p) (hlt : p < 101) :
    p ∈ smallTrialPrimes101 := by
  have h_mem_range : p ∈ List.range' 0 101 :=
    umou_mem_range'_one p 0 101 (Nat.zero_le p) (by omega)
  have h_ok : umouClassifyBelow101 p = true :=
    List.all_eq_true.mp umou_classify_below_101_all p h_mem_range
  unfold umouClassifyBelow101 at h_ok
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    List.any_eq_true] at h_ok
  rcases h_ok with (h_lt2 | h_in) | ⟨d, _hd_mem, hd_dec⟩
  · exfalso
    have hp2 : 2 ≤ p := hp.two_le
    omega
  · exact h_in
  · exfalso
    rw [decide_eq_true_eq] at hd_dec
    rcases hd_dec with ⟨hd_gt1, hd_lt_p, hd_mod⟩
    have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero hd_mod
    rcases (Nat.dvd_prime hp).mp hd_dvd with rfl | rfl <;> omega

theorem isPrimeBelow10201_sound (q : ℕ) (hq : q < 10201) (h : isPrimeBelow10201 q = true) :
    Nat.Prime q := by
  unfold isPrimeBelow10201 at h
  rw [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
  rcases h with ⟨hq2, h_trial⟩
  by_contra h_not_prime
  have hp_prime : Nat.Prime q.minFac := Nat.minFac_prime (by omega)
  have hp_dvd : q.minFac ∣ q := Nat.minFac_dvd q
  have hp_mod : q % q.minFac = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
  have hp_sq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) h_not_prime
  have hp_lt101 : q.minFac < 101 := by nlinarith
  have hp_mem : q.minFac ∈ smallTrialPrimes101 :=
    prime_lt_101_mem_smallTrialPrimes101 q.minFac hp_prime hp_lt101
  have h_ok := h_trial q.minFac hp_mem
  rw [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h_ok
  rcases h_ok with h_eq | h_ne_mod
  · exact h_not_prime (h_eq ▸ hp_prime)
  · exact h_ne_mod hp_mod

/-- The 40 primes `≤ 173`, sufficient to supply an explicit Goldbach prime pair for every even `4 ≤ 2n < 10000`. -/
def umouStage3WitnessPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
   113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]

theorem umou_stage3_witness_primes_valid :
    umouStage3WitnessPrimes.all (fun p => Nat.ble p 173 && isPrimeBelow10201 p) = true := by decide

/-- Fast kernel-decidable Goldbach witness check up to `2n < 10201` (pre-validating witness primes once). -/
def umouCheckEvenGoldbach10000Fast (n : ℕ) : Bool :=
  umouStage3WitnessPrimes.any (fun p =>
    Nat.ble p (2 * n) && isPrimeBelow10201 (2 * n - p))

theorem umou_check_even_goldbach_10000_fast_sound
    (n : ℕ) (hn : 2 * n < 10201) (h : umouCheckEvenGoldbach10000Fast n = true) :
    0 < umouR2 n := by
  unfold umouCheckEvenGoldbach10000Fast at h
  rw [List.any_eq_true] at h
  rcases h with ⟨p, hp_mem, hp_all⟩
  rw [Bool.and_eq_true, Nat.ble_eq] at hp_all
  rcases hp_all with ⟨hp_le, hq_fast⟩
  have hp_w := List.all_eq_true.mp umou_stage3_witness_primes_valid p hp_mem
  rw [Bool.and_eq_true, Nat.ble_eq] at hp_w
  rcases hp_w with ⟨hp_173, hp_fast⟩
  have hp_prime : Nat.Prime p := isPrimeBelow10201_sound p (by omega) hp_fast
  have hq_prime : Nat.Prime (2 * n - p) := isPrimeBelow10201_sound (2 * n - p) (by omega) hq_fast
  rw [umou_r2_pos_iff_strong_goldbach]
  refine ⟨p, 2 * n - p, hp_prime, hq_prime, ?_⟩
  omega

-- 25 sub-intervals of length 160 covering `1001 ≤ n ≤ 4999` (`2002 ≤ 2n ≤ 9998`) via pure kernel `decide`
theorem umou_finite_cert_10000_c01 :
    (List.range' 1001 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c02 :
    (List.range' 1161 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c03 :
    (List.range' 1321 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c04 :
    (List.range' 1481 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c05 :
    (List.range' 1641 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c06 :
    (List.range' 1801 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c07 :
    (List.range' 1961 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c08 :
    (List.range' 2121 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c09 :
    (List.range' 2281 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c10 :
    (List.range' 2441 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c11 :
    (List.range' 2601 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c12 :
    (List.range' 2761 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c13 :
    (List.range' 2921 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c14 :
    (List.range' 3081 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c15 :
    (List.range' 3241 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c16 :
    (List.range' 3401 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c17 :
    (List.range' 3561 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c18 :
    (List.range' 3721 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c19 :
    (List.range' 3881 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c20 :
    (List.range' 4041 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c21 :
    (List.range' 4201 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c22 :
    (List.range' 4361 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c23 :
    (List.range' 4521 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c24 :
    (List.range' 4681 160).all umouCheckEvenGoldbach10000Fast = true := by decide
theorem umou_finite_cert_10000_c25 :
    (List.range' 4841 159).all umouCheckEvenGoldbach10000Fast = true := by decide

/-- Theorem 40.1 (`umou_executable_finite_cert_10000`):
    Unconditional pure-kernel `decide` verification of Strong Goldbach (`0 < umouR2 n`) for all
    4,998 even integers `4 ≤ 2n < 10000` (`2 ≤ n ≤ 4999`), with zero `native_decide` and default `maxRecDepth`. -/
theorem umou_executable_finite_cert_10000 :
    ∀ n : ℕ, 2 ≤ n → 2 * n < 10000 → 0 < umouR2 n := by
  intro n hn_lo hn_hi
  by_cases h0 : n < 1001
  · exact umou_executable_finite_cert_2002 n hn_lo (by omega)
  · apply umou_check_even_goldbach_10000_fast_sound n (by omega)
    by_cases h01 : n < 1161
    · exact List.all_eq_true.mp umou_finite_cert_10000_c01 n (umou_mem_range'_one n 1001 160 (by omega) (by omega))
    · by_cases h02 : n < 1321
      · exact List.all_eq_true.mp umou_finite_cert_10000_c02 n (umou_mem_range'_one n 1161 160 (by omega) (by omega))
      · by_cases h03 : n < 1481
        · exact List.all_eq_true.mp umou_finite_cert_10000_c03 n (umou_mem_range'_one n 1321 160 (by omega) (by omega))
        · by_cases h04 : n < 1641
          · exact List.all_eq_true.mp umou_finite_cert_10000_c04 n (umou_mem_range'_one n 1481 160 (by omega) (by omega))
          · by_cases h05 : n < 1801
            · exact List.all_eq_true.mp umou_finite_cert_10000_c05 n (umou_mem_range'_one n 1641 160 (by omega) (by omega))
            · by_cases h06 : n < 1961
              · exact List.all_eq_true.mp umou_finite_cert_10000_c06 n (umou_mem_range'_one n 1801 160 (by omega) (by omega))
              · by_cases h07 : n < 2121
                · exact List.all_eq_true.mp umou_finite_cert_10000_c07 n (umou_mem_range'_one n 1961 160 (by omega) (by omega))
                · by_cases h08 : n < 2281
                  · exact List.all_eq_true.mp umou_finite_cert_10000_c08 n (umou_mem_range'_one n 2121 160 (by omega) (by omega))
                  · by_cases h09 : n < 2441
                    · exact List.all_eq_true.mp umou_finite_cert_10000_c09 n (umou_mem_range'_one n 2281 160 (by omega) (by omega))
                    · by_cases h10 : n < 2601
                      · exact List.all_eq_true.mp umou_finite_cert_10000_c10 n (umou_mem_range'_one n 2441 160 (by omega) (by omega))
                      · by_cases h11 : n < 2761
                        · exact List.all_eq_true.mp umou_finite_cert_10000_c11 n (umou_mem_range'_one n 2601 160 (by omega) (by omega))
                        · by_cases h12 : n < 2921
                          · exact List.all_eq_true.mp umou_finite_cert_10000_c12 n (umou_mem_range'_one n 2761 160 (by omega) (by omega))
                          · by_cases h13 : n < 3081
                            · exact List.all_eq_true.mp umou_finite_cert_10000_c13 n (umou_mem_range'_one n 2921 160 (by omega) (by omega))
                            · by_cases h14 : n < 3241
                              · exact List.all_eq_true.mp umou_finite_cert_10000_c14 n (umou_mem_range'_one n 3081 160 (by omega) (by omega))
                              · by_cases h15 : n < 3401
                                · exact List.all_eq_true.mp umou_finite_cert_10000_c15 n (umou_mem_range'_one n 3241 160 (by omega) (by omega))
                                · by_cases h16 : n < 3561
                                  · exact List.all_eq_true.mp umou_finite_cert_10000_c16 n (umou_mem_range'_one n 3401 160 (by omega) (by omega))
                                  · by_cases h17 : n < 3721
                                    · exact List.all_eq_true.mp umou_finite_cert_10000_c17 n (umou_mem_range'_one n 3561 160 (by omega) (by omega))
                                    · by_cases h18 : n < 3881
                                      · exact List.all_eq_true.mp umou_finite_cert_10000_c18 n (umou_mem_range'_one n 3721 160 (by omega) (by omega))
                                      · by_cases h19 : n < 4041
                                        · exact List.all_eq_true.mp umou_finite_cert_10000_c19 n (umou_mem_range'_one n 3881 160 (by omega) (by omega))
                                        · by_cases h20 : n < 4201
                                          · exact List.all_eq_true.mp umou_finite_cert_10000_c20 n (umou_mem_range'_one n 4041 160 (by omega) (by omega))
                                          · by_cases h21 : n < 4361
                                            · exact List.all_eq_true.mp umou_finite_cert_10000_c21 n (umou_mem_range'_one n 4201 160 (by omega) (by omega))
                                            · by_cases h22 : n < 4521
                                              · exact List.all_eq_true.mp umou_finite_cert_10000_c22 n (umou_mem_range'_one n 4361 160 (by omega) (by omega))
                                              · by_cases h23 : n < 4681
                                                · exact List.all_eq_true.mp umou_finite_cert_10000_c23 n (umou_mem_range'_one n 4521 160 (by omega) (by omega))
                                                · by_cases h24 : n < 4841
                                                  · exact List.all_eq_true.mp umou_finite_cert_10000_c24 n (umou_mem_range'_one n 4681 160 (by omega) (by omega))
                                                  · exact List.all_eq_true.mp umou_finite_cert_10000_c25 n (umou_mem_range'_one n 4841 159 (by omega) (by omega))

/-! ## Section 2: Constructive Discrete Circle Method at `Q = 4n + 1` -/

/-- Additive discrete circle character `e_Q(m) = exp(2π i m / Q)`. -/
noncomputable def umouCircleChar (Q : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (Q : ℂ))

theorem umouCircleChar_zero (Q : ℕ) : umouCircleChar Q 0 = 1 := by
  simp [umouCircleChar]

theorem umouCircleChar_add (Q : ℕ) (a b : ℤ) :
    umouCircleChar Q (a + b) = umouCircleChar Q a * umouCircleChar Q b := by
  unfold umouCircleChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem umouCircleChar_nat_mul (Q r : ℕ) (m : ℤ) :
    umouCircleChar Q ((r : ℤ) * m) = (umouCircleChar Q m) ^ r := by
  unfold umouCircleChar
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem umouCircleChar_conj (Q : ℕ) (m : ℤ) :
    (starRingEnd ℂ) (umouCircleChar Q m) = umouCircleChar Q (-m) := by
  unfold umouCircleChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, Int.cast_neg]
  ring

theorem umouCircleChar_normSq (Q : ℕ) (m : ℤ) :
    Complex.normSq (umouCircleChar Q m) = 1 := by
  unfold umouCircleChar
  set θ : ℝ := 2 * Real.pi * (m : ℝ) / (Q : ℝ)
  have h_arg : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (Q : ℂ) = (θ : ℂ) * Complex.I := by
    dsimp [θ]
    push_cast
    ring
  rw [h_arg, Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h_sq := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- Periodic shift identity `e_Q(m + k * Q) = e_Q(m)` for all `0 < Q` and `m, k : ℤ`. -/
theorem umouCircleChar_add_mul_mod (Q : ℕ) (hQ : 0 < Q) (m k : ℤ) :
    umouCircleChar Q (m + k * (Q : ℤ)) = umouCircleChar Q m := by
  rw [umouCircleChar_add]
  have hQ_ne : (Q : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hQ)
  have h_per : umouCircleChar Q (k * (Q : ℤ)) = 1 := by
    unfold umouCircleChar
    have h_eq :
        2 * (Real.pi : ℂ) * Complex.I * ((k * (Q : ℤ) : ℤ) : ℂ) / (Q : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      field_simp [hQ_ne]
    rw [h_eq]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [h_per, mul_one]

/-- Exact root-of-unity orthogonality on `0 ≤ r < Q` for `|m| < Q`. -/
theorem umou_circle_char_orthogonality
    (Q : ℕ) (m : ℤ) (hQ : 0 < Q) (hm : |m| < (Q : ℤ)) :
    (Finset.range Q).sum (fun r => umouCircleChar Q ((r : ℤ) * m)) =
      if m = 0 then (Q : ℂ) else 0 := by
  by_cases hm0 : m = 0
  · subst hm0
    simp [umouCircleChar_zero]
  · simp only [hm0, ↓reduceIte]
    have h_pow :
        (Finset.range Q).sum (fun r => umouCircleChar Q ((r : ℤ) * m)) =
          (Finset.range Q).sum (fun r => (umouCircleChar Q m) ^ r) := by
      apply Finset.sum_congr rfl
      intro r _hr
      exact umouCircleChar_nat_mul Q r m
    rw [h_pow]
    set z : ℂ := umouCircleChar Q m
    have hzQ : z ^ Q = 1 := by
      dsimp [z]
      rw [← umouCircleChar_nat_mul]
      have h_mul : (Q : ℤ) * m = 0 + m * (Q : ℤ) := by ring
      rw [h_mul, umouCircleChar_add_mul_mod Q hQ 0 m, umouCircleChar_zero]
    have hz_ne1 : z ≠ 1 := by
      intro hz1
      set θ : ℝ := 2 * Real.pi * (m : ℝ) / (Q : ℝ)
      have h_arg : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (Q : ℂ) = (θ : ℂ) * Complex.I := by
        dsimp [θ]
        push_cast
        ring
      have h_re : (Complex.exp ((θ : ℂ) * Complex.I)).re = 1 := by
        have h_z_eq : Complex.exp ((θ : ℂ) * Complex.I) = z := by
          dsimp [z, umouCircleChar]
          rw [← h_arg]
        rw [h_z_eq, hz1, Complex.one_re]
      rw [Complex.exp_ofReal_mul_I_re] at h_re
      rcases (Real.cos_eq_one_iff θ).mp h_re with ⟨k, hk⟩
      have hQ_pos_real : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
      have hQ_ne_real : (Q : ℝ) ≠ 0 := ne_of_gt hQ_pos_real
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by
        have hpi := Real.pi_pos
        linarith
      have hk_real : (k : ℝ) * (Q : ℝ) = (m : ℝ) := by
        dsimp [θ] at hk
        have hk2 : (k : ℝ) * (2 * Real.pi) * (Q : ℝ) = 2 * Real.pi * (m : ℝ) := by
          calc
            (k : ℝ) * (2 * Real.pi) * (Q : ℝ) = (2 * Real.pi * (m : ℝ) / (Q : ℝ)) * (Q : ℝ) := by
              rw [hk]
            _ = 2 * Real.pi * (m : ℝ) := div_mul_cancel₀ _ hQ_ne_real
        apply mul_left_cancel₀ hpi_ne
        linarith
      have hk_int : k * (Q : ℤ) = m := by exact_mod_cast hk_real
      by_cases hk0 : k = 0
      · subst hk0
        simp at hk_int
        exact hm0 hk_int.symm
      · have hk_abs_ge1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
        have hQ_pos_int : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
        have h_abs_eq : |m| = |k| * (Q : ℤ) := by
          rw [← hk_int, abs_mul, abs_of_pos hQ_pos_int]
        have h_ge_Q : (Q : ℤ) ≤ |k| * (Q : ℤ) := by nlinarith
        linarith
    have h_geom := geom_sum_mul z Q
    rw [hzQ, sub_self] at h_geom
    rcases mul_eq_zero.mp h_geom with h_sum0 | h_sub0
    · exact h_sum0
    · exact False.elim (hz_ne1 (sub_eq_zero.mp h_sub0))

/-- Discrete Goldbach exponential sum `S_n(r) = ∑_{k=0}^{2n} Λ(k) e_{4n+1}(r k)` on the discrete circle `Q = 4n + 1`. -/
noncomputable def umouDiscreteCircleGenSum (n r : ℕ) : ℂ :=
  (Finset.range (2 * n + 1)).sum (fun k =>
    ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
      umouCircleChar (4 * n + 1) ((r : ℤ) * (k : ℤ)))

/-- Real Fourier integrand `Re(S_n(r)^2 e_{4n+1}(-2nr)) / (4n + 1)` at discrete frequency `r < 4n + 1`. -/
noncomputable def umouDiscreteCircleIntegrand (n r : ℕ) : ℝ :=
  ((umouDiscreteCircleGenSum n r ^ 2 *
    umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))).re) / (4 * n + 1 : ℝ)

/-- Constructive major-arc contribution summed over any major-arc frequency subset `M_maj n`. -/
noncomputable def umouConcreteMajorArc (M_maj : ℕ → Finset ℕ) (n : ℕ) : ℝ :=
  (M_maj n).sum (umouDiscreteCircleIntegrand n)

/-- Constructive minor-arc contribution summed over the complementary frequencies `range(4n + 1) \ M_maj n`. -/
noncomputable def umouConcreteMinorArc (M_maj : ℕ → Finset ℕ) (n : ℕ) : ℝ :=
  ((Finset.range (4 * n + 1)) \ (M_maj n)).sum (umouDiscreteCircleIntegrand n)

/-- Exact complex Fourier extraction of `umouFullChebyshevPairSum n` on the discrete circle `Q = 4n + 1`. -/
theorem umou_discrete_circle_complex_convolution_identity (n : ℕ) :
    (Finset.range (4 * n + 1)).sum (fun r =>
      umouDiscreteCircleGenSum n r ^ 2 *
        umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))) =
      (4 * n + 1 : ℂ) * ((umouFullChebyshevPairSum n : ℝ) : ℂ) := by
  set Q : ℕ := 4 * n + 1
  have hQ_pos : 0 < Q := by dsimp [Q]; omega
  have h_expand :
      ∀ r : ℕ,
        umouDiscreteCircleGenSum n r ^ 2 *
          umouCircleChar Q (-((r : ℤ) * (2 * n : ℤ))) =
        (Finset.range (2 * n + 1)).sum (fun k1 =>
          (Finset.range (2 * n + 1)).sum (fun k2 =>
            ((ArithmeticFunction.vonMangoldt k1 : ℝ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt k2 : ℝ) : ℂ) *
            umouCircleChar Q ((r : ℤ) * ((k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ))))) := by
    intro r
    unfold umouDiscreteCircleGenSum
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k1 _hk1
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k2 _hk2
    have h_char :
        umouCircleChar Q ((r : ℤ) * (k1 : ℤ)) *
          umouCircleChar Q ((r : ℤ) * (k2 : ℤ)) *
          umouCircleChar Q (-((r : ℤ) * (2 * n : ℤ))) =
        umouCircleChar Q ((r : ℤ) * ((k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ))) := by
      rw [← umouCircleChar_add, ← umouCircleChar_add]
      congr 1
      ring
    calc
      (((ArithmeticFunction.vonMangoldt k1 : ℝ) : ℂ) * umouCircleChar Q ((r : ℤ) * (k1 : ℤ))) *
        (((ArithmeticFunction.vonMangoldt k2 : ℝ) : ℂ) * umouCircleChar Q ((r : ℤ) * (k2 : ℤ))) *
        umouCircleChar Q (-((r : ℤ) * (2 * n : ℤ)))
        = ((ArithmeticFunction.vonMangoldt k1 : ℝ) : ℂ) *
          ((ArithmeticFunction.vonMangoldt k2 : ℝ) : ℂ) *
          (umouCircleChar Q ((r : ℤ) * (k1 : ℤ)) *
            umouCircleChar Q ((r : ℤ) * (k2 : ℤ)) *
            umouCircleChar Q (-((r : ℤ) * (2 * n : ℤ)))) := by ring
      _ = ((ArithmeticFunction.vonMangoldt k1 : ℝ) : ℂ) *
          ((ArithmeticFunction.vonMangoldt k2 : ℝ) : ℂ) *
          umouCircleChar Q ((r : ℤ) * ((k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ))) := by rw [h_char]
  trans (Finset.range Q).sum (fun r =>
    (Finset.range (2 * n + 1)).sum (fun k1 =>
      (Finset.range (2 * n + 1)).sum (fun k2 =>
        ((ArithmeticFunction.vonMangoldt k1 : ℝ) : ℂ) *
        ((ArithmeticFunction.vonMangoldt k2 : ℝ) : ℂ) *
        umouCircleChar Q ((r : ℤ) * ((k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ))))))
  · apply Finset.sum_congr rfl
    intro r _hr
    exact h_expand r
  rw [Finset.sum_comm]
  trans (Finset.range (2 * n + 1)).sum (fun k1 =>
    (Q : ℂ) * (((ArithmeticFunction.vonMangoldt k1 : ℝ) *
      (ArithmeticFunction.vonMangoldt (2 * n - k1) : ℝ) : ℝ) : ℂ))
  · apply Finset.sum_congr rfl
    intro k1 hk1_mem
    have hk1_lt : k1 < 2 * n + 1 := Finset.mem_range.mp hk1_mem
    rw [Finset.sum_comm]
    trans (Finset.range (2 * n + 1)).sum (fun k2 =>
      if k2 = 2 * n - k1 then
        ((ArithmeticFunction.vonMangoldt k1 : ℝ) : ℂ) *
        ((ArithmeticFunction.vonMangoldt k2 : ℝ) : ℂ) * (Q : ℂ)
      else 0)
    · apply Finset.sum_congr rfl
      intro k2 hk2_mem
      have hk2_lt : k2 < 2 * n + 1 := Finset.mem_range.mp hk2_mem
      rw [← Finset.mul_sum]
      have h_abs : |(k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ)| < (Q : ℤ) := by
        dsimp [Q]
        rw [abs_lt]
        omega
      rw [umou_circle_char_orthogonality Q ((k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ)) hQ_pos h_abs]
      by_cases h_eq : k2 = 2 * n - k1
      · have h_zero : (k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ) = 0 := by omega
        simp only [h_zero, ↓reduceIte]; simp only [h_eq, ↓reduceIte]
      · have h_ne : (k1 : ℤ) + (k2 : ℤ) - (2 * n : ℤ) ≠ 0 := by omega
        simp only [h_ne, h_eq, ↓reduceIte, mul_zero]
    · have h_mem_target : 2 * n - k1 ∈ Finset.range (2 * n + 1) := by
        rw [Finset.mem_range]
        omega
      rw [Finset.sum_ite_eq' (Finset.range (2 * n + 1)) (2 * n - k1)]
      simp only [h_mem_target, ↓reduceIte, Complex.ofReal_mul]
      ring
  · rw [← Finset.mul_sum]
    unfold umouFullChebyshevPairSum
    push_cast
    dsimp [Q]
    push_cast
    ring

/-- Theorem 40.2a (`umou_concrete_circle_arc_split_unconditional`):
    Unconditional kernel discharge of `h_arc_split` for any major-arc frequency subset
    `M_maj n ⊆ Finset.range (4 * n + 1)`. -/
theorem umou_concrete_circle_arc_split_unconditional
    (M_maj : ℕ → Finset ℕ) (n : ℕ)
    (h_sub : M_maj n ⊆ Finset.range (4 * n + 1)) :
    (Finset.range (4 * n + 1)).sum (umouDiscreteCircleIntegrand n) = umouFullChebyshevPairSum n ∧
    umouFullChebyshevPairSum n = umouConcreteMajorArc M_maj n + umouConcreteMinorArc M_maj n := by
  have h_full :
      (Finset.range (4 * n + 1)).sum (umouDiscreteCircleIntegrand n) = umouFullChebyshevPairSum n := by
    unfold umouDiscreteCircleIntegrand
    have h_pull :
        (Finset.range (4 * n + 1)).sum (fun r =>
          (umouDiscreteCircleGenSum n r ^ 2 *
            umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))).re / (4 * n + 1 : ℝ)) =
        ((Finset.range (4 * n + 1)).sum (fun r =>
          (umouDiscreteCircleGenSum n r ^ 2 *
            umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))).re)) / (4 * n + 1 : ℝ) := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
    rw [h_pull]
    have h_re_sum :
        (Finset.range (4 * n + 1)).sum (fun r =>
          (umouDiscreteCircleGenSum n r ^ 2 *
            umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))).re) =
        ((Finset.range (4 * n + 1)).sum (fun r =>
          umouDiscreteCircleGenSum n r ^ 2 *
            umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ))))).re := by
      symm
      exact Complex.re_sum _ _
    rw [h_re_sum, umou_discrete_circle_complex_convolution_identity n]
    have hQ_ne : (4 * n + 1 : ℝ) ≠ 0 := by positivity
    have h_cast : (4 * n + 1 : ℂ) = ((4 * n + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [h_cast, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_div_cancel_left₀ (umouFullChebyshevPairSum n) hQ_ne
  refine ⟨h_full, ?_⟩
  rw [← h_full]
  unfold umouConcreteMajorArc umouConcreteMinorArc
  have h_part := Finset.sum_sdiff h_sub (f := umouDiscreteCircleIntegrand n)
  linarith

/-- Theorem 40.2b (`umou_discrete_circle_parseval_and_minor_ceiling`):
    Unconditional discrete Parseval identity on `Q = 4n + 1` and minor-arc `normSq` triangle ceiling. -/
theorem umou_discrete_circle_parseval_and_minor_ceiling
    (M_maj : ℕ → Finset ℕ) (n : ℕ) :
    ((1 : ℝ) / (4 * n + 1 : ℝ)) *
      (Finset.range (4 * n + 1)).sum (fun r => Complex.normSq (umouDiscreteCircleGenSum n r)) =
      (Finset.range (2 * n + 1)).sum (fun k => (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2) ∧
    |umouConcreteMinorArc M_maj n| ≤
      ((1 : ℝ) / (4 * n + 1 : ℝ)) *
        ((Finset.range (4 * n + 1)) \ (M_maj n)).sum
          (fun r => Complex.normSq (umouDiscreteCircleGenSum n r)) := by
  set Q : ℕ := 4 * n + 1
  have hQ_pos : 0 < Q := by dsimp [Q]; omega
  have hQ_pos_real : (0 : ℝ) < (4 * n + 1 : ℝ) := by positivity
  have hQ_ne_real : (4 * n + 1 : ℝ) ≠ 0 := ne_of_gt hQ_pos_real
  constructor
  · have h_complex_parseval :
        (Finset.range Q).sum (fun r =>
          ((Complex.normSq (umouDiscreteCircleGenSum n r) : ℝ) : ℂ)) =
        (Q : ℂ) * (((Finset.range (2 * n + 1)).sum
          (fun k => (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2) : ℝ) : ℂ) := by
      have h_expand :
          ∀ r : ℕ,
            ((Complex.normSq (umouDiscreteCircleGenSum n r) : ℝ) : ℂ) =
            (Finset.range (2 * n + 1)).sum (fun k1 =>
              (Finset.range (2 * n + 1)).sum (fun k2 =>
                ((ArithmeticFunction.vonMangoldt k1 : ℝ) : ℂ) *
                ((ArithmeticFunction.vonMangoldt k2 : ℝ) : ℂ) *
                umouCircleChar Q ((r : ℤ) * ((k2 : ℤ) - (k1 : ℤ))))) := by
        intro r
        rw [Complex.normSq_eq_conj_mul_self]
        unfold umouDiscreteCircleGenSum
        rw [map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k1 _hk1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k2 _hk2
        rw [map_mul, Complex.conj_ofReal, umouCircleChar_conj]
        have h_char :
            umouCircleChar Q (-((r : ℤ) * (k1 : ℤ))) *
              umouCircleChar Q ((r : ℤ) * (k2 : ℤ)) =
            umouCircleChar Q ((r : ℤ) * ((k2 : ℤ) - (k1 : ℤ))) := by
          rw [← umouCircleChar_add]
          congr 1
          ring
        calc
          (((ArithmeticFunction.vonMangoldt k1 : ℝ) : ℂ) *
            umouCircleChar Q (-((r : ℤ) * (k1 : ℤ)))) *
            (((ArithmeticFunction.vonMangoldt k2 : ℝ) : ℂ) *
            umouCircleChar Q ((r : ℤ) * (k2 : ℤ)))
            = ((ArithmeticFunction.vonMangoldt k1 : ℝ) : ℂ) *
              ((ArithmeticFunction.vonMangoldt k2 : ℝ) : ℂ) *
              (umouCircleChar Q (-((r : ℤ) * (k1 : ℤ))) *
                umouCircleChar Q ((r : ℤ) * (k2 : ℤ))) := by ring
          _ = ((ArithmeticFunction.vonMangoldt k1 : ℝ) : ℂ) *
              ((ArithmeticFunction.vonMangoldt k2 : ℝ) : ℂ) *
              umouCircleChar Q ((r : ℤ) * ((k2 : ℤ) - (k1 : ℤ))) := by rw [h_char]
      trans (Finset.range Q).sum (fun r =>
        (Finset.range (2 * n + 1)).sum (fun k1 =>
          (Finset.range (2 * n + 1)).sum (fun k2 =>
            ((ArithmeticFunction.vonMangoldt k1 : ℝ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt k2 : ℝ) : ℂ) *
            umouCircleChar Q ((r : ℤ) * ((k2 : ℤ) - (k1 : ℤ))))))
      · apply Finset.sum_congr rfl
        intro r _hr
        exact h_expand r
      rw [Finset.sum_comm]
      trans (Finset.range (2 * n + 1)).sum (fun k1 =>
        (Q : ℂ) * (((ArithmeticFunction.vonMangoldt k1 : ℝ) ^ 2 : ℝ) : ℂ))
      · apply Finset.sum_congr rfl
        intro k1 hk1_mem
        have hk1_lt : k1 < 2 * n + 1 := Finset.mem_range.mp hk1_mem
        rw [Finset.sum_comm]
        trans (Finset.range (2 * n + 1)).sum (fun k2 =>
          if k2 = k1 then
            ((ArithmeticFunction.vonMangoldt k1 : ℝ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt k2 : ℝ) : ℂ) * (Q : ℂ)
          else 0)
        · apply Finset.sum_congr rfl
          intro k2 hk2_mem
          have hk2_lt : k2 < 2 * n + 1 := Finset.mem_range.mp hk2_mem
          rw [← Finset.mul_sum]
          have h_abs : |(k2 : ℤ) - (k1 : ℤ)| < (Q : ℤ) := by
            dsimp [Q]
            rw [abs_lt]
            omega
          rw [umou_circle_char_orthogonality Q ((k2 : ℤ) - (k1 : ℤ)) hQ_pos h_abs]
          by_cases h_eq : k2 = k1
          · subst h_eq
            simp
          · have h_ne : (k2 : ℤ) - (k1 : ℤ) ≠ 0 := by omega
            simp only [h_ne, h_eq, ↓reduceIte, mul_zero]
        · rw [Finset.sum_ite_eq' (Finset.range (2 * n + 1)) k1]
          simp only [hk1_mem, ↓reduceIte, Complex.ofReal_pow]
          ring
      · rw [← Finset.mul_sum]
        push_cast
        ring
    have h_real_sum :
        (Finset.range Q).sum (fun r => Complex.normSq (umouDiscreteCircleGenSum n r)) =
          (Q : ℝ) * (Finset.range (2 * n + 1)).sum
            (fun k => (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2) := by
      have h_cast_eq :
          (((Finset.range Q).sum (fun r => Complex.normSq (umouDiscreteCircleGenSum n r)) : ℝ) : ℂ) =
          (((Q : ℝ) * (Finset.range (2 * n + 1)).sum
            (fun k => (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2) : ℝ) : ℂ) := by
        simpa using h_complex_parseval
      exact Complex.ofReal_injective h_cast_eq
    dsimp [Q] at h_real_sum
    push_cast at h_real_sum
    rw [h_real_sum]
    field_simp [hQ_ne_real]
  · unfold umouConcreteMinorArc
    calc
      |((Finset.range (4 * n + 1)) \ (M_maj n)).sum (umouDiscreteCircleIntegrand n)|
        ≤ ((Finset.range (4 * n + 1)) \ (M_maj n)).sum
            (fun r => |umouDiscreteCircleIntegrand n r|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ((Finset.range (4 * n + 1)) \ (M_maj n)).sum
            (fun r => Complex.normSq (umouDiscreteCircleGenSum n r) / (4 * n + 1 : ℝ)) := by
          apply Finset.sum_le_sum
          intro r _hr
          unfold umouDiscreteCircleIntegrand
          rw [abs_div, abs_of_pos hQ_pos_real]
          apply div_le_div_of_nonneg_right _ (le_of_lt hQ_pos_real)
          set u : ℂ := umouDiscreteCircleGenSum n r ^ 2 *
            umouCircleChar (4 * n + 1) (-((r : ℤ) * (2 * n : ℤ)))
          set y : ℝ := Complex.normSq (umouDiscreteCircleGenSum n r)
          have _hy_nonneg : 0 ≤ y := Complex.normSq_nonneg _
          have hu_normSq : Complex.normSq u = y ^ 2 := by
            dsimp [u, y]
            rw [map_mul, sq, map_mul, umouCircleChar_normSq]
            ring
          have h_re_sq : u.re ^ 2 ≤ y ^ 2 := by
            rw [← hu_normSq, Complex.normSq_apply]
            nlinarith
          rw [abs_le]
          constructor <;> nlinarith
      _ = ((1 : ℝ) / (4 * n + 1 : ℝ)) *
            ((Finset.range (4 * n + 1)) \ (M_maj n)).sum
              (fun r => Complex.normSq (umouDiscreteCircleGenSum n r)) := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul]
          ring

/-! ## Section 3: Unconditional Sublinear Bound & Asymptotic Discharge of `h_proper_prime_power_1d` -/

/-- Elementary exponential bound `log v ≤ v / 2` for every `0 < v`, derived purely from `x + 1 ≤ exp x`. -/
theorem umou_log_le_half_self (v : ℝ) (hv : 0 < v) :
    Real.log v ≤ v / 2 := by
  have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h1 := Real.add_one_le_exp (1 : ℝ)
    linarith
  have he_pos : (0 : ℝ) < Real.exp 1 := by linarith
  have h_sub := Real.add_one_le_exp (Real.log v - 1)
  rw [Real.exp_sub, Real.exp_log hv] at h_sub
  have h_le_div : Real.log v ≤ v / Real.exp 1 := by linarith
  have h_div_le : v / Real.exp 1 ≤ v / 2 := by
    rw [div_le_div_iff₀ he_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  exact le_trans h_le_div h_div_le

/-- Prime-base grouping bound `umouProperPrimePowerSum N ≤ √N_nat * log N` for all `1 ≤ N`. -/
theorem umou_proper_prime_power_sum_le_nat_sqrt_mul_log (N : ℕ) (hN : 1 ≤ N) :
    umouProperPrimePowerSum N ≤ (Nat.sqrt N : ℝ) * Real.log (N : ℝ) := by
  have hN_ne0 : N ≠ 0 := by omega
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h_logN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1_real
  rcases umou_proper_prime_power_weight_properties with ⟨h_zero_on_p, _h_pp_nonneg, _h_upper⟩
  set P : Finset ℕ := (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime
  let S : ℕ → Finset ℕ := fun p => (Finset.Icc 2 (Nat.log p N)).image (fun a => p ^ a)
  have h_disj : (P : Set ℕ).PairwiseDisjoint S := by
    intro p1 hp1 p2 hp2 hne
    rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
    apply Finset.disjoint_left.mpr
    intro k hk1 hk2
    dsimp [S] at hk1 hk2
    rw [Finset.mem_image] at hk1 hk2
    rcases hk1 with ⟨a1, ha1_mem, ha1_eq⟩
    rcases hk2 with ⟨a2, _ha2_mem, ha2_eq⟩
    rw [Finset.mem_Icc] at ha1_mem
    have ha1_ne0 : a1 ≠ 0 := by omega
    have h_dvd1 : p1 ∣ p1 ^ a1 := dvd_pow_self p1 ha1_ne0
    have h_dvd2 : p1 ∣ p2 ^ a2 := by rw [ha1_eq, ← ha2_eq] at h_dvd1; exact h_dvd1
    have h_p1_dvd_p2 : p1 ∣ p2 := hp1.2.dvd_of_dvd_pow h_dvd2
    rcases (Nat.dvd_prime hp2.2).mp h_p1_dvd_p2 with h1 | heq
    · exact hp1.2.ne_one h1
    · exact hne heq
  have h_sub_range : P.biUnion S ⊆ Finset.range (N + 1) := by
    intro k hk
    rw [Finset.mem_biUnion] at hk
    rcases hk with ⟨p, _hp, hkS⟩
    dsimp [S] at hkS
    rw [Finset.mem_image] at hkS
    rcases hkS with ⟨a, ha_mem, rfl⟩
    rw [Finset.mem_Icc] at ha_mem
    have h_pow_le : p ^ a ≤ N := Nat.pow_le_of_le_log hN_ne0 ha_mem.2
    rw [Finset.mem_range]
    omega
  have h_zero_outside :
      ∀ k ∈ Finset.range (N + 1), k ∉ P.biUnion S → umouProperPrimePowerWeight k = 0 := by
    intro k hk_range hk_not_in
    have hk_le : k ≤ N := by
      rw [Finset.mem_range] at hk_range
      omega
    by_cases h_prime : Nat.Prime k
    · exact h_zero_on_p k h_prime
    · by_cases h_pp : IsPrimePow k
      · exfalso
        rcases (isPrimePow_nat_iff k).mp h_pp with ⟨p, a, hp, _ha_pos, hpa_eq⟩
        have ha_ge2 : 2 ≤ a := by
          by_cases ha1 : a = 1
          · exfalso
            subst ha1
            simp at hpa_eq
            exact h_prime (hpa_eq ▸ hp)
          · omega
        have hp_sq_le : p * p ≤ N := by
          calc
            p * p = p ^ 2 := by ring
            _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha_ge2
            _ = k := hpa_eq
            _ ≤ N := hk_le
        have hp_le_sqrt : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hp_sq_le
        have hp_in_P : p ∈ P := by
          dsimp [P]
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hp.two_le, hp_le_sqrt⟩, hp⟩
        have ha_le_log : a ≤ Nat.log p N :=
          Nat.le_log_of_pow_le hp.one_lt (hpa_eq.symm ▸ hk_le)
        have hk_in_Sp : k ∈ S p := by
          dsimp [S]
          rw [Finset.mem_image]
          exact ⟨a, Finset.mem_Icc.mpr ⟨ha_ge2, ha_le_log⟩, hpa_eq⟩
        exact hk_not_in (Finset.mem_biUnion.mpr ⟨p, hp_in_P, hk_in_Sp⟩)
      · unfold umouProperPrimePowerWeight
        have h_vm0 : (ArithmeticFunction.vonMangoldt k : ℝ) = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h_pp
        simp [h_vm0, umouPrimeLogWeight, h_prime]
  unfold umouProperPrimePowerSum
  rw [← Finset.sum_subset h_sub_range h_zero_outside]
  rw [Finset.sum_biUnion h_disj]
  calc
    P.sum (fun p => (S p).sum umouProperPrimePowerWeight)
      ≤ P.sum (fun _p => Real.log (N : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp_mem
        dsimp [P] at hp_mem
        rw [Finset.mem_filter, Finset.mem_Icc] at hp_mem
        rcases hp_mem with ⟨⟨hp2, _hp_sqrt⟩, hp_prime⟩
        have h_inj : Set.InjOn (fun a : ℕ => p ^ a) ↑(Finset.Icc 2 (Nat.log p N)) :=
          (Nat.pow_right_injective hp2).injOn
        dsimp [S]
        rw [Finset.sum_image h_inj]
        calc
          (Finset.Icc 2 (Nat.log p N)).sum (fun a => umouProperPrimePowerWeight (p ^ a))
            ≤ (Finset.Icc 2 (Nat.log p N)).sum (fun _a => Real.log (p : ℝ)) := by
              apply Finset.sum_le_sum
              intro a ha_mem
              rw [Finset.mem_Icc] at ha_mem
              have ha_ne0 : a ≠ 0 := by omega
              unfold umouProperPrimePowerWeight
              have h_pl_nonneg : 0 ≤ umouPrimeLogWeight (p ^ a) := by
                unfold umouPrimeLogWeight
                split_ifs with hpa_p
                · have h1 : (1 : ℝ) ≤ ((p ^ a : ℕ) : ℝ) := by
                    exact_mod_cast (le_trans (by decide : 1 ≤ 2) hpa_p.two_le)
                  exact Real.log_nonneg h1
                · exact le_rfl
              have h_vm_eq : (ArithmeticFunction.vonMangoldt (p ^ a) : ℝ) = Real.log (p : ℝ) := by
                rw [ArithmeticFunction.vonMangoldt_apply_pow ha_ne0,
                  ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
              linarith
          _ = ((Finset.Icc 2 (Nat.log p N)).card : ℝ) * Real.log (p : ℝ) := by
              simp
          _ ≤ (Nat.log p N : ℝ) * Real.log (p : ℝ) := by
              have h_logp_nonneg : 0 ≤ Real.log (p : ℝ) := by
                have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
                exact Real.log_nonneg hp1
              have h_card : (Finset.Icc 2 (Nat.log p N)).card ≤ Nat.log p N := by
                rw [Nat.card_Icc]
                omega
              have h_card_real : ((Finset.Icc 2 (Nat.log p N)).card : ℝ) ≤ (Nat.log p N : ℝ) := by
                exact_mod_cast h_card
              exact mul_le_mul_of_nonneg_right h_card_real h_logp_nonneg
          _ = Real.log (((p ^ Nat.log p N : ℕ) : ℝ)) := by
              push_cast
              rw [Real.log_pow]
          _ ≤ Real.log (N : ℝ) := by
              have h_pow_pos : (0 : ℝ) < ((p ^ Nat.log p N : ℕ) : ℝ) := by
                exact_mod_cast (Nat.pow_pos hp_prime.pos)
              have h_pow_le : ((p ^ Nat.log p N : ℕ) : ℝ) ≤ (N : ℝ) := by
                exact_mod_cast (Nat.pow_le_of_le_log hN_ne0 (le_refl _))
              exact Real.log_le_log h_pow_pos h_pow_le
    _ = (P.card : ℝ) * Real.log (N : ℝ) := by simp
    _ ≤ (Nat.sqrt N : ℝ) * Real.log (N : ℝ) := by
        have hP_card : P.card ≤ Nat.sqrt N := by
          have h1 : P.card ≤ (Finset.Icc 2 (Nat.sqrt N)).card := Finset.card_filter_le _ _
          rw [Nat.card_Icc] at h1
          omega
        have hP_real : (P.card : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast hP_card
        exact mul_le_mul_of_nonneg_right hP_real h_logN_nonneg

/-- Theorem 40.3 (`umou_unconditional_prime_power_sublinear_discharge`):
    Unconditional sublinear bounds on `umouProperPrimePowerSum` and `umouPrimePowerPairError`
    plus unconditional kernel discharge of asymptotic `h_proper_prime_power_1d` (`epsPrimePow = 1 / 6`
    for all `2n ≥ 192^4 = 1358954496`). -/
theorem umou_unconditional_prime_power_sublinear_discharge :
    (∀ N : ℕ, 1 ≤ N → umouProperPrimePowerSum N ≤ (Nat.sqrt N : ℝ) * Real.log (N : ℝ)) ∧
    (∀ n : ℕ, 1 ≤ n →
      umouPrimePowerPairError n ≤ 2 * Real.sqrt (2 * n : ℝ) * (Real.log (2 * n : ℝ)) ^ 2) ∧
    (∀ n : ℕ, 1 ≤ n →
      2 * Real.log (2 * n : ℝ) * umouProperPrimePowerSum (2 * n) ≤
        32 * (Real.sqrt (2 * n : ℝ) * Real.sqrt (Real.sqrt (2 * n : ℝ)))) ∧
    (∀ (epsPrimePow : ℝ) (n : ℕ),
      0 < epsPrimePow → (32 / epsPrimePow) ^ 4 ≤ (2 * n : ℝ) →
      2 * Real.log (2 * n : ℝ) * umouProperPrimePowerSum (2 * n) ≤ epsPrimePow * (2 * n : ℝ)) ∧
    (∀ n : ℕ, umouStage3PrimePowerAsymptoticCutoff ≤ 2 * n →
      2 * Real.log (2 * n : ℝ) * umouProperPrimePowerSum (2 * n) ≤ (1 / 6 : ℝ) * (2 * n : ℝ) ∧
      umouPrimePowerPairError n ≤ (1 / 6 : ℝ) * (2 * n : ℝ)) := by
  have h_sqrt_nat_le : ∀ M : ℕ, (Nat.sqrt M : ℝ) ≤ Real.sqrt (M : ℝ) := by
    intro M
    apply Real.le_sqrt_of_sq_le
    have h_sq_nat : Nat.sqrt M * Nat.sqrt M ≤ M := Nat.sqrt_le M
    have h_sq_real : (Nat.sqrt M : ℝ) * (Nat.sqrt M : ℝ) ≤ (M : ℝ) := by exact_mod_cast h_sq_nat
    nlinarith
  have h_bound_34 :
      ∀ n : ℕ, 1 ≤ n →
        2 * Real.log (2 * n : ℝ) * umouProperPrimePowerSum (2 * n) ≤
          32 * (Real.sqrt (2 * n : ℝ) * Real.sqrt (Real.sqrt (2 * n : ℝ))) := by
    intro n hn
    set X : ℝ := (2 * n : ℝ)
    have hX_ge1 : (1 : ℝ) ≤ X := by
      dsimp [X]
      have h2n : (1 : ℕ) ≤ 2 * n := by omega
      exact_mod_cast h2n
    have hX_pos : 0 < X := by linarith
    have h_logX_nonneg : 0 ≤ Real.log X := Real.log_nonneg hX_ge1
    set sX : ℝ := Real.sqrt X
    have hsX_pos : 0 < sX := Real.sqrt_pos.mpr hX_pos
    set u : ℝ := Real.sqrt sX
    have hu_pos : 0 < u := Real.sqrt_pos.mpr hsX_pos
    set v : ℝ := Real.sqrt u
    have hv_pos : 0 < v := Real.sqrt_pos.mpr hu_pos
    have hv2 : v ^ 2 = u := Real.sq_sqrt (le_of_lt hu_pos)
    have hu2 : u ^ 2 = sX := Real.sq_sqrt (le_of_lt hsX_pos)
    have hsX2 : sX ^ 2 = X := Real.sq_sqrt (le_of_lt hX_pos)
    have hv8 : v ^ 8 = X := by
      calc
        v ^ 8 = ((v ^ 2) ^ 2) ^ 2 := by ring
        _ = X := by rw [hv2, hu2, hsX2]
    have h_logX_le : Real.log X ≤ 4 * v := by
      have h_pow : Real.log X = 8 * Real.log v := by
        rw [← hv8, Real.log_pow]
        norm_num
      have h_lv := umou_log_le_half_self v hv_pos
      linarith
    have h_logX_sq : (Real.log X) ^ 2 ≤ 16 * u := by
      have h_sq : (Real.log X) ^ 2 ≤ (4 * v) ^ 2 := by nlinarith
      calc
        (Real.log X) ^ 2 ≤ 16 * (v ^ 2) := by linarith
        _ = 16 * u := by rw [hv2]
    have h2n_ge1 : 1 ≤ 2 * n := by omega
    have h_pp_le : umouProperPrimePowerSum (2 * n) ≤ sX * Real.log X := by
      have h1 := umou_proper_prime_power_sum_le_nat_sqrt_mul_log (2 * n) h2n_ge1
      have h2 := h_sqrt_nat_le (2 * n)
      have h_cast : ((2 * n : ℕ) : ℝ) = X := by dsimp [X]; push_cast; ring
      rw [h_cast] at h1 h2
      dsimp [sX]
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 h_logX_nonneg)
    have h_step1 : 2 * Real.log X * umouProperPrimePowerSum (2 * n) ≤ 2 * sX * (Real.log X) ^ 2 := by
      nlinarith
    have h_step2 : 2 * sX * (Real.log X) ^ 2 ≤ 32 * (sX * u) := by
      nlinarith
    exact le_trans h_step1 h_step2
  have h_eps_tail :
      ∀ (epsPrimePow : ℝ) (n : ℕ),
        0 < epsPrimePow → (32 / epsPrimePow) ^ 4 ≤ (2 * n : ℝ) →
        2 * Real.log (2 * n : ℝ) * umouProperPrimePowerSum (2 * n) ≤ epsPrimePow * (2 * n : ℝ) := by
    intro eps n heps_pos h_thresh
    set c : ℝ := 32 / eps
    have hc_pos : 0 < c := div_pos (by norm_num) heps_pos
    have hc4_pos : 0 < c ^ 4 := pow_pos hc_pos 4
    have h2n_pos_real : (0 : ℝ) < (2 * n : ℝ) := lt_of_lt_of_le hc4_pos h_thresh
    have hn1 : 1 ≤ n := by
      by_contra hn0
      have h0 : n = 0 := by omega
      subst h0
      simp at h2n_pos_real
    set X : ℝ := (2 * n : ℝ)
    set sX : ℝ := Real.sqrt X
    have hsX_nonneg : 0 ≤ sX := Real.sqrt_nonneg X
    set u : ℝ := Real.sqrt sX
    have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg sX
    have hu2 : u ^ 2 = sX := Real.sq_sqrt hsX_nonneg
    have hsX2 : sX ^ 2 = X := Real.sq_sqrt (le_of_lt h2n_pos_real)
    have hu4 : u ^ 4 = X := by
      calc
        u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = X := by rw [hu2, hsX2]
    have _hc2_le_u2 : c ^ 2 ≤ u ^ 2 := by
      have h4 : (c ^ 2) ^ 2 ≤ (u ^ 2) ^ 2 := by
        calc
          (c ^ 2) ^ 2 = c ^ 4 := by ring
          _ ≤ X := h_thresh
          _ = u ^ 4 := hu4.symm
          _ = (u ^ 2) ^ 2 := by ring
      have _hu2_nonneg : 0 ≤ u ^ 2 := sq_nonneg u
      nlinarith
    have hc_le_u : c ≤ u := by nlinarith
    have h_eps_c : eps * c = 32 := by
      dsimp [c]
      exact mul_div_cancel₀ 32 (ne_of_gt heps_pos)
    have h_32_le : 32 * (sX * u) ≤ eps * X := by
      have h_u3_nonneg : 0 ≤ sX * u := mul_nonneg hsX_nonneg hu_nonneg
      have h_mul : (eps * c) * (sX * u) ≤ (eps * u) * (sX * u) := by
        have h1 : eps * c ≤ eps * u := mul_le_mul_of_nonneg_left hc_le_u (le_of_lt heps_pos)
        exact mul_le_mul_of_nonneg_right h1 h_u3_nonneg
      rw [h_eps_c] at h_mul
      calc
        32 * (sX * u) ≤ (eps * u) * (sX * u) := h_mul
        _ = eps * (sX * (u ^ 2)) := by ring
        _ = eps * (sX ^ 2) := by rw [hu2]; ring
        _ = eps * X := by rw [hsX2]
    exact le_trans (h_bound_34 n hn1) h_32_le
  refine ⟨umou_proper_prime_power_sum_le_nat_sqrt_mul_log, ?_, h_bound_34, h_eps_tail, ?_⟩
  · intro n hn1
    have h2d := (umou_prime_power_pair_error_le_two_log_mul_proper_sum n hn1).2
    have h2n_ge1 : 1 ≤ 2 * n := by omega
    have h1 := umou_proper_prime_power_sum_le_nat_sqrt_mul_log (2 * n) h2n_ge1
    have h2 := h_sqrt_nat_le (2 * n)
    have h_cast : ((2 * n : ℕ) : ℝ) = (2 * n : ℝ) := by push_cast; ring
    rw [h_cast] at h1 h2
    have h_log_nonneg : 0 ≤ Real.log (2 * n : ℝ) := by
      have h1_le : (1 : ℝ) ≤ (2 * n : ℝ) := by exact_mod_cast h2n_ge1
      exact Real.log_nonneg h1_le
    have h_pp_sqrt : umouProperPrimePowerSum (2 * n) ≤ Real.sqrt (2 * n : ℝ) * Real.log (2 * n : ℝ) :=
      le_trans h1 (mul_le_mul_of_nonneg_right h2 h_log_nonneg)
    nlinarith
  · intro n hn_cut
    unfold umouStage3PrimePowerAsymptoticCutoff at hn_cut
    have hn1 : 1 ≤ n := by omega
    have h_thresh : (32 / (1 / 6 : ℝ)) ^ 4 ≤ (2 * n : ℝ) := by
      have h_nat : (1358954496 : ℝ) ≤ (2 * n : ℝ) := by exact_mod_cast hn_cut
      have h_eq : (32 / (1 / 6 : ℝ)) ^ 4 = (1358954496 : ℝ) := by norm_num
      linarith
    have h_1d := h_eps_tail (1 / 6 : ℝ) n (by norm_num) h_thresh
    have h_2d := (umou_prime_power_pair_error_le_two_log_mul_proper_sum n hn1).2
    exact ⟨h_1d, le_trans h_2d h_1d⟩

end Goldbach.UmouStage3DiscreteCircleAndPrimePowerDischarge
