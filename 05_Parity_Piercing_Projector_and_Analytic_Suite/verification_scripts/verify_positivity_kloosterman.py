import numpy as np
import math

def kl2(a, b, q):
    # Complete Kloosterman sum sum_{(x,q)=1} e_q(a*x + b*x^{-1})
    s = 0j
    two_pi_q = 2.0 * math.pi / q
    for x in range(1, q):
        if math.gcd(x, q) == 1:
            inv_x = pow(x, -1, q)
            ph = two_pi_q * ((a * x + b * inv_x) % q)
            s += complex(math.cos(ph), math.sin(ph))
    return s

def verify_positivity_poisson_kloosterman():
    print("=== 1. Exact Verification of Twisted Kloosterman Factorization ===")
    p1, p3 = 17, 23
    Q13 = p1 * p3
    for two_n in [100, 2006]:
        for k in [1, 2, 5, -3]:
            lhs = kl2(two_n * (p3 - p1), k, Q13)
            inv_p3_p1 = pow(p3, -1, p1)
            inv_p1_p3 = pow(p1, -1, p3)
            rhs1 = kl2(two_n, k * inv_p3_p1, p1)
            rhs2 = kl2(-two_n, k * inv_p1_p3, p3)
            rhs = rhs1 * rhs2
            err = abs(lhs - rhs)
            print(f"2n={two_n:4d}, k={k:2d}: Kl_Q13 = {lhs.real:+8.4f}{lhs.imag:+8.4f}j | Prod = {rhs.real:+8.4f}{rhs.imag:+8.4f}j | err={err:.2e}")
            assert err < 1e-10

    print("\n=== 2. Empirical Test of Positivity Smooth-Integer Enlargement T4_smooth(2n) vs Tr(B1^4) and M^4 ===")
    is_p = bytearray([1]) * 1500
    is_p[0] = is_p[1] = 0
    for i in range(2, 40):
        if is_p[i]:
            is_p[i*i:1500:i] = bytearray(len(is_p[i*i:1500:i]))
    primes_all = [i for i, v in enumerate(is_p) if v]

    for two_n in [10000, 30000, 80000, 200000, 500000]:
        n = two_n // 2
        low = int(two_n ** (1.0 / 3.0))
        high = int(two_n ** 0.5)
        primes = [p for p in primes_all if low < p <= high]
        M = len(primes)
        ints = list(range(low + 1, high + 1))
        N_int = len(ints)
        # Rectangular matrix R of shape (N_int, M): rows = all integers m in (low, high], cols = primes p in (low, high]
        # Entry R[m_idx, p_idx] = 1_{gcd(m, p)=1, m^2 + p^2 <= 2n} * exp(2*pi*i * (2n * inv(m, p)/p - n/(m*p)))
        # Wait: when m == p, gcd(m, p) = p != 1, so diagonal m == p is automatically 0!
        R = np.zeros((N_int, M), dtype=np.complex128)
        R_adj = np.zeros((N_int, M), dtype=np.float64)
        for idx_m, m in enumerate(ints):
            m2 = m * m
            for idx_p, p in enumerate(primes):
                if m != p and m2 + p * p <= two_n:
                    # note p is prime > low, m in (low, high] <= high < 2*low? Wait: Could p divide m?
                    # Since m <= sqrt(2n) and p > (2n)^(1/3), m/p < (2n)^(1/6). If 2n >= 64, m/p can be 2,3,... so check m % p != 0!
                    if m % p != 0:
                        inv_m_p = pow(m, -1, p)
                        num = (two_n * m * inv_m_p - n) % (m * p)
                        ph = 2.0 * math.pi * (num / (m * p))
                        R[idx_m, idx_p] = complex(math.cos(ph), math.sin(ph))
                        R_adj[idx_m, idx_p] = 1.0

        # Notice! For m2, m4 in primes, R[m2, p] * conj(R[m4, p]) is EXACTLY B1[p2, p] * B1[p, p4]!!
        # Therefore, let G = R^* @ R (an M x M Hermitian positive semidefinite Gram matrix over primes (p1, p3)!!):
        # G[p1, p3] = sum_{m in ints} conj(R[m, p1]) * R[m, p3]
        # AND sum_{m2, m4 in ints} |sum_{p in primes} R[m2, p] * conj(R[m4, p])|^2 === Tr((R @ R^*)^2) === Tr((R^* @ R)^2) === sum_{p1, p3} |G[p1, p3]|^2!!
        G = R.conj().T @ R
        G_adj = R_adj.T @ R_adj

        # Compare with original prime-only B1:
        prime_set = set(primes)
        p_rows = [idx_m for idx_m, m in enumerate(ints) if m in prime_set]
        B1 = R[p_rows, :]
        tr_B4 = float(np.sum(np.abs(B1 @ B1.conj().T)**2))
        tr_smooth = float(np.sum(np.abs(G)**2))
        diag_G = float(np.sum(np.abs(np.diag(G))**2))
        off_G = tr_smooth - diag_G
        off_G_trivial = float(np.sum(np.abs(G_adj)**2) - np.sum(np.abs(np.diag(G_adj))**2))

        tr_B4_14 = tr_B4 ** 0.25
        tr_smooth_14 = tr_smooth ** 0.25
        print(f"2n={two_n:6d} | M={M:3d}, N={N_int:3d} | Tr(B1^4)^(1/4)/M = {tr_B4_14/M:.4f} <= T4_smooth^(1/4)/M = {tr_smooth_14/M:.4f} "
              f"| Diag_G = {diag_G:11.1f}, Off_G = {off_G:11.1f} vs Off_Triv = {off_G_trivial:13.1f} (Off cancel = {100*(1 - off_G/off_G_trivial):.4f}%)")

if __name__ == "__main__":
    verify_positivity_poisson_kloosterman()
