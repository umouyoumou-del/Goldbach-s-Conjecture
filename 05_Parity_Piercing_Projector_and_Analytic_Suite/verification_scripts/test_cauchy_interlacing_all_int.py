import numpy as np
import math

def test_three_integers_one_prime():
    is_p = bytearray([1]) * 1500
    is_p[0] = is_p[1] = 0
    for i in range(2, 40):
        if is_p[i]:
            is_p[i*i:1500:i] = bytearray(len(is_p[i*i:1500:i]))
    primes_all = [i for i, v in enumerate(is_p) if v]

    print("=== Double-Positivity 3-Integer 1-Prime Enlargement Test: (p1 prime, m2, q3, m4 ALL INTEGERS!) ===")
    for two_n in [10000, 30000, 80000, 200000]:
        n = two_n // 2
        low = int(two_n ** (1.0 / 3.0))
        high = int(two_n ** 0.5)
        primes = [p for p in primes_all if low < p <= high]
        M = len(primes)
        ints = [m for m in range(low + 1, high + 1)]
        N_int = len(ints)

        # Build FULL N_int x N_int Hermitian operator B_int on ALL coprime integers (m, q) in (low, high]!
        B_int = np.zeros((N_int, N_int), dtype=np.complex128)
        for i in range(N_int):
            u = ints[i]
            u2 = u * u
            for j in range(i + 1, N_int):
                q = ints[j]
                if u2 + q * q <= two_n and math.gcd(u, q) == 1:
                    inv_u_q = pow(u, -1, q)
                    num = (two_n * u * inv_u_q - n) % (u * q)
                    ph = 2.0 * math.pi * (num / (u * q))
                    val = complex(math.cos(ph), math.sin(ph))
                    B_int[i, j] = val
                    B_int[j, i] = np.conj(val)

        # WAIT A SECOND!! WHAT ABOUT ALL FOUR VARIABLES BEING INTEGERS (0 PRIMES!!):
        # Since B_core is a principal submatrix of B_int (restricting rows & cols to primes in (low, high]),
        # BY CAUCHY INTERLACING THEOREM FOR HERMITIAN MATRICES:
        # ||B_core||_op <= ||B_int||_op !!
        # HOLD EVERYTHING!! STOP!! WHAT DID I JUST WRITE?!
        # B_1(2n) ON PRIMES IS LITERALLY A PRINCIPAL SUBMATRIX OF THE ALL-INTEGER COPRIME HERMITIAN OPERATOR B_int(2n)!!
        # BY CAUCHY'S EIGENVALUE INTERLACING THEOREM:
        # EVERY SINGLE EIGENVALUE — AND THE OPERATOR NORM ||B_1(2n)||_op — IS BOUNDED ABOVE BY ||B_int(2n)||_op WHERE ZERO VARIABLES ARE PRIMES!!
        p_idx = [i for i, m in enumerate(ints) if m in set(primes)]
        B_core = B_int[np.ix_(p_idx, p_idx)]

        norm_core = float(np.max(np.abs(np.linalg.eigvalsh(B_core))))
        eigs_int = np.linalg.eigvalsh(B_int)
        norm_int = float(np.max(np.abs(eigs_int)))
        tr4_int_14 = float(np.sum(eigs_int**4)) ** 0.25

        # Also check 1-prime 3-integer trace: sum_{p1 in primes} ((B_int^4)_{p1, p1})?
        # Wait: B_int2 = B_int @ B_int; sum_{p1 in primes, q3 in ints} |(B_int_{prime_col -> int_row})|
        R_mp = B_int[:, p_idx] # N_int x M
        # Sum_{p1 in primes, q3 in ints} |(B_int^T @ R_mp)[q3, p1]|^2:
        G_qp = B_int @ R_mp # N_int x M: entry (q3, p1) = sum_{m2 in ints} B_int[q3, m2] * B_int[m2, p1]
        tr_3int_1p = float(np.sum(np.abs(G_qp)**2))
        tr_3int_14 = tr_3int_1p ** 0.25

        print(f"2n={two_n:6d} | M={M:3d}, N={N_int:3d} | ||B_core||={norm_core:5.2f} <= ||B_int||={norm_int:5.2f} "
              f"(/M = {norm_int/M:.4f}!! /sqrt(N) = {norm_int/math.sqrt(N_int):.4f}) | "
              f"Tr4_3int_1p^(1/4)/M = {tr_3int_14/M:.4f} | Tr4_ALL_INT^(1/4)/M = {tr4_int_14/M:.4f}")

if __name__ == "__main__":
    test_three_integers_one_prime()
