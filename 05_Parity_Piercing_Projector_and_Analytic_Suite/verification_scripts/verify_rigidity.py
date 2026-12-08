import numpy as np
import math

def verify_zero_collision_rigidity():
    is_p = bytearray([1]) * 2001
    is_p[0] = is_p[1] = 0
    for i in range(2, 46):
        if is_p[i]:
            is_p[i*i:2001:i] = bytearray(len(is_p[i*i:2001:i]))
    primes_all = [i for i, v in enumerate(is_p) if v]

    for two_n in [20000, 100000]:
        primes = [p for p in primes_all if two_n**(1/3) < p <= two_n**0.5]
        M = len(primes)
        zero_freq_count = 0
        total_4cycles = 0
        min_frac_dist = 1.0
        for i2 in range(M):
            p2 = primes[i2]
            for i4 in range(M):
                if i4 == i2:
                    continue
                p4 = primes[i4]
                Q24 = p2 * p4
                assert math.gcd(abs(p4 - p2), Q24) == 1
                for i1 in range(M):
                    p1 = primes[i1]
                    if p1 in (p2, p4) or p1*p1 + max(p2*p2, p4*p4) > two_n:
                        continue
                    inv1 = pow(p1, -1, Q24)
                    for i3 in range(M):
                        p3 = primes[i3]
                        if i3 == i1 or p3 in (p2, p4) or p3*p3 + max(p2*p2, p4*p4) > two_n:
                            continue
                        inv3 = pow(p3, -1, Q24)
                        omega = ((p4 - p2) * (inv1 - inv3)) % Q24
                        total_4cycles += 1
                        if omega == 0:
                            zero_freq_count += 1
                        frac = min(omega, Q24 - omega) / Q24
                        if frac < min_frac_dist:
                            min_frac_dist = frac
        print(f"2n={two_n:6d} (M={M:2d}): total simple 4-cycles = {total_4cycles:8d}, zero_freq_count = {zero_freq_count} (EXACT ZERO!), min |Omega/Q24| = {min_frac_dist:.8f} >= 1/2n = {1/two_n:.8f}")
        assert zero_freq_count == 0

    # Also test shift-averaged C4_nd over 2n in a short dyadic window [X, X + L]!
    # How large must L be for shift-averaging over 2n in [X, X + L] to unconditionally crush |Ave_{2n} C4_nd(2n)| <= M^3?!
    # Wait: the minimum frequency spacing of Omega_4 / Q24 is >= 1 / Q24 >= 1 / X!
    # Wait: what about L = X^epsilon or L = X? Let's measure Ave_{|2n - X| <= L} C4_nd(2n) for small windows L!
    X = 100000
    primes = [p for p in primes_all if X**(1/3) < p <= X**0.5]
    M = len(primes)
    for L_steps in [1, 5, 20, 100]:
        c4_vals = []
        for k in range(L_steps):
            two_n = X + 2 * k
            n = two_n // 2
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
            deg = np.sum(adj, axis=1)
            cat = float(2.0 * np.sum(deg**2) - np.sum(deg))
            tr4 = float(np.sum(np.linalg.eigvalsh(B)**4))
            c4_vals.append(tr4 - cat)
        max_abs = max(abs(v) for v in c4_vals)
        rms = math.sqrt(sum(v*v for v in c4_vals) / len(c4_vals))
        mean_val = sum(c4_vals) / len(c4_vals)
        print(f"Window around 2n=10^5 ({L_steps:3d} even numbers): mean C4_nd = {mean_val:+9.2f}, RMS = {rms:8.2f}, max |C4_nd| = {max_abs:8.2f} vs T4_Cat = 152650.0 (max/M^3 = {max_abs/M**3:.5f})")

if __name__ == "__main__":
    verify_zero_collision_rigidity()
