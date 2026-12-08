from fractions import Fraction
import numpy as np
import math

def verify_double_bezout_folding():
    p2, p4 = 103, 109
    p_list = [101, 107, 113, 127, 131]
    two_n = 200006
    n = two_n // 2

    print("=== Exact Rational Verification of Double-Bezout 4-Cycle Folding ===")
    for p in p_list:
        # Original product B1[p2, p] * B1[p, p4]:
        # Phase_orig = Theta(p2, p) + Theta(p, p4) mod 1
        theta_p2_p = Fraction(two_n * pow(p2, -1, p), p) - Fraction(n, p2 * p)
        theta_p_p4 = Fraction(two_n * pow(p, -1, p4), p4) - Fraction(n, p * p4)
        phase_orig = (theta_p2_p + theta_p_p4) % 1

        # Step 1: First Bezout flip on (p, p4) -> single variable prime denominator p!
        # Theta(p, p4) == -Theta(p4, p) mod 1
        phase_step1 = (Fraction(two_n * (pow(p2, -1, p) - pow(p4, -1, p)), p) - Fraction(n * (p4 - p2), p2 * p4 * p)) % 1
        assert phase_orig == phase_step1, f"Step 1 mismatch: {phase_orig} vs {phase_step1}"

        # Notice pow(p2, -1, p) - pow(p4, -1, p) == (p4 - p2) * pow(p2 * p4, -1, p) (mod p)
        phase_step1b = (Fraction(two_n * (p4 - p2) * pow(p2 * p4, -1, p), p) - Fraction(n * (p4 - p2), p2 * p4 * p)) % 1
        assert phase_orig == phase_step1b, f"Step 1b mismatch: {phase_orig} vs {phase_step1b}"

        # Step 2: Second Bezout flip between variable prime p and FIXED semiprime modulus Q24 = p2 * p4!
        Q24 = p2 * p4
        phase_step2 = (Fraction(-two_n * (p4 - p2) * pow(p, -1, Q24), Q24) + Fraction(n * (p4 - p2), Q24 * p)) % 1
        assert phase_orig == phase_step2, f"Step 2 mismatch: {phase_orig} vs {phase_step2}"
        print(f"p={p}: exact match mod 1 = {float(phase_orig):.10f} (Step1 single-denom p == Step2 fixed-modulus Q24={Q24})")

    # Now check full off-diagonal entry (B1^2)[p2, p4] and exact identity:
    # Tr(B1^4) = sum_p (B1^2)[p,p]^2 + sum_{p2 != p4} |(B1^2)[p2, p4]|^2
    # Wait: (B1^2)[p,p] = d_QC(p) (exact degree in Quarter-Circle graph)!
    # Wait: let's check what sum_p d_QC(p)^2 vs T4_Cat = 2 sum_p d_QC(p)^2 - 2|E| is!!
    # HOLD ON!!
    # Tr(B1^4) = sum_{p2} d_QC(p2)^2 + sum_{p2 != p4} |(B1^2)[p2, p4]|^2 !!
    # And in sum_{p2 != p4} |(B1^2)[p2, p4]|^2:
    # |(B1^2)[p2, p4]|^2 = sum_{p1} |B1[p2, p1]|^2 |B1[p1, p4]|^2  (diagonal p1 == p3!)
    #                    + sum_{p1 != p3} ... (all 4 distinct!)
    # Where sum_{p2 != p4} (common neighbors of p2 and p4) = sum_{p1} d_QC(p1)*(d_QC(p1) - 1) = sum d^2 - 2|E|!
    # Adding sum_{p2} d_QC(p2)^2 gives 2 sum d^2 - 2|E| = T4_Cat!!
    # AND SINCE |(B1^2)[p2, p4]|^2 >= 0 FOR EVERY (p2, p4), WE AUTOMATICALLY HAVE:
    # Tr(B1^4) >= sum_{p} d_QC(p)^2 (in fact C4_nd >= -(sum d^2 - 2|E|))!
    # More importantly, Tr(B1^4) <= M^3 <==> AVERAGE over (p2, p4) of |(B1^2)[p2, p4]|^2 is O(M) (square-root cancellation in p!)!!
    print("\n=== Mean-Square Off-Diagonal Check: Ave_{p2 != p4} |(B1^2)_{p2,p4}|^2 vs Common-Neighbor Diagonal d_{2,4} ===")
    is_p = bytearray([1]) * 3001
    is_p[0] = is_p[1] = 0
    for i in range(2, 56):
        if is_p[i]:
            is_p[i*i:3001:i] = bytearray(len(is_p[i*i:3001:i]))
    primes_all = [i for i, v in enumerate(is_p) if v]

    for two_n in [20000, 100000, 500000, 2000000, 3500000]:
        n = two_n // 2
        primes = [p for p in primes_all if two_n**(1/3) < p <= two_n**0.5]
        M = len(primes)
        B = np.zeros((M, M), dtype=np.complex128)
        adj = np.zeros((M, M), dtype=np.float64)
        for i in range(M):
            p = primes[i]
            for j in range(i + 1, M):
                q = primes[j]
                if p*p + q*q <= two_n:
                    num = (two_n * p * pow(p, -1, q) - n) % (p * q)
                    ph = 2.0 * math.pi * (num / (p * q))
                    val = complex(math.cos(ph), math.sin(ph))
                    B[i, j] = val
                    B[j, i] = np.conj(val)
                    adj[i, j] = 1.0
                    adj[j, i] = 1.0
        B2 = B @ B
        A2 = adj @ adj
        # Off-diagonal elements
        mask = ~np.eye(M, dtype=bool)
        off_B2_sq = np.abs(B2[mask])**2
        off_A2 = A2[mask] # exact number of common neighbors d(p2, p4)!
        max_ratio = float(np.max(off_B2_sq / np.maximum(off_A2, 1.0)))
        mean_off_B2_sq = float(np.mean(off_B2_sq))
        mean_common_deg = float(np.mean(off_A2))
        print(f"2n={two_n:8d} | M={M:3d} | Mean |(B1^2)_off|^2 = {mean_off_B2_sq:7.2f} vs Random-Walk Diagonal Mean d(p2,p4) = {mean_common_deg:7.2f} "
              f"(Ratio = {mean_off_B2_sq/mean_common_deg:.5f}!) | Max_pair(|S|^2/d_24) = {max_ratio:6.2f}")

if __name__ == "__main__":
    verify_double_bezout_folding()
