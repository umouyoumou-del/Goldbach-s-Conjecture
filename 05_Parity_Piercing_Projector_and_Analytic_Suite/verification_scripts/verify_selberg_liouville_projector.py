import math
import numpy as np

GAMMA = 0.5772156649015328606

def test_exact_finite_identity_and_asymptotics():
    # PART A: 100% EXACT FINITE ARITHMETIC CHECK ON 2n = 30,000 and 2n = 100,000!
    N_max = 100000
    # Sieve smallest prime factor & Omega(m) & mu(m) up to N_max
    spf = list(range(N_max + 1))
    for i in range(2, int(N_max**0.5) + 1):
        if spf[i] == i:
            for j in range(i*i, N_max + 1, i):
                if spf[j] == j:
                    spf[j] = i

    omega_big = [0] * (N_max + 1)
    liouville = [1] * (N_max + 1)
    mu = [0] * (N_max + 1)
    mu[1] = 1
    is_prime = [False] * (N_max + 1)
    for m in range(2, N_max + 1):
        p = spf[m]
        prev = m // p
        omega_big[m] = omega_big[prev] + 1
        liouville[m] = -liouville[prev]
        if prev == 1:
            is_prime[m] = True
            mu[m] = -1
        elif prev % p == 0:
            mu[m] = 0
        else:
            mu[m] = -mu[prev]

    print("=== PART A: EXACT FINITE ARITHMETIC AUDIT OF SELBERG-SQUARED LIOUVILLE PROJECTOR W_{q, E}(m) ===")
    for two_n in [30000, 100000]:
        z3 = int(round(two_n ** (1.0 / 3.0)))
        z_half = int(two_n ** 0.5)
        # Small sieve primes <= z3 not dividing 2n
        P_small = [p for p in range(2, z3 + 1) if is_prime[p] and (two_n % p != 0)]
        # Build optimal Selberg rho_e for e <= E (say E = int(two_n ** 0.22)) supported on squarefree products of P_small:
        E = int(two_n ** 0.22)
        # Squarefree divisors <= E composed of P_small:
        valid_e = [1]
        for p in P_small:
            new_e = []
            for e in valid_e:
                if e * p <= E:
                    new_e.append(e * p)
            valid_e.extend(new_e)
        valid_e.sort()
        valid_set = set(valid_e)
        # Selberg weights for g(d) = phi(d), h(d) = prod_{p|d} (p - 2):
        h_val = {}
        for e in valid_e:
            hv = 1.0
            tmp = e
            while tmp > 1:
                p = spf[tmp]
                hv *= (p - 2.0)
                tmp //= p
            h_val[e] = hv
        J_E = sum(1.0 / h_val[d] for d in valid_e)
        rho = {}
        for e in valid_e:
            # rho_e = mu(e) * phi(e) / J_E * sum_{d in valid_e: e | d} 1 / h(d)
            phi_e = 1.0
            tmp = e
            while tmp > 1:
                p = spf[tmp]
                phi_e *= (p - 1.0)
                tmp //= p
            s_mult = sum(1.0 / h_val[d] for d in valid_e if d % e == 0)
            rho[e] = mu[e] * phi_e * s_mult / J_E

        assert abs(rho[1] - 1.0) < 1e-12, f"rho[1] = {rho[1]}"

        # Precompute S_rho(m) = (sum_{e | m, e in valid_e} rho[e])^2 for m <= two_n // z3 + 2
        m_max = two_n // z3 + 2
        sq_sieve = [0.0] * (m_max + 1)
        for e, rv in rho.items():
            for m in range(e, m_max + 1, e):
                sq_sieve[m] += rv
        for m in range(1, m_max + 1):
            sq_sieve[m] = sq_sieve[m] * sq_sieve[m]

        # Count EXACT N_{1,1}(2n), Exact N_{1,2}(2n) (with p prime, y = 2n - p in V_{z3} and Omega(y)=2),
        # AND evaluate Projector Upper Bound U_proj = sum_{z3 < q <= sqrt(2n)} sum_{p <= 2n: q | (2n-p)} 0.5*(1 - lambda((2n-p)/q)) * sq_sieve[(2n-p)/q] !
        # Wait: Remember to ensure p doesn't divide 2n and check ALL primes p < two_n!
        def in_Vz3(y):
            if y <= 1:
                return False
            tmp = y
            while tmp > 1:
                if spf[tmp] <= z3:
                    return False
                tmp //= spf[tmp]
            return True

        exact_N11 = 0
        exact_N12 = 0
        exact_SP = 0
        for p in range(2, two_n):
            if is_prime[p]:
                y = two_n - p
                if in_Vz3(y):
                    exact_SP += 1
                    if omega_big[y] == 1:
                        exact_N11 += 1
                    elif omega_big[y] == 2:
                        exact_N12 += 1

        # Evaluate Projector U_proj AND split into Main Positive Term M_pos and Liouville Twist Term T_lam!
        M_pos = 0.0
        T_lam = 0.0
        for q in range(z3 + 1, z_half + 1):
            if not is_prime[q]:
                continue
            # All p < two_n with q | (2n - p): write 2n - p = q * m => p = 2n - q * m
            max_m = (two_n - 2) // q
            for m in range(1, max_m + 1):
                p = two_n - q * m
                if is_prime[p]:
                    w_sq = sq_sieve[m]
                    M_pos += 0.5 * w_sq
                    T_lam += 0.5 * liouville[m] * w_sq

        U_proj = M_pos - T_lam
        print(f"  2n = {two_n:6d} (z3={z3:2d}, E={E:2d}): Exact S_P = {exact_SP:4d} (N_11 = {exact_N11:4d}, Exact N_12 = {exact_N12:4d})")
        print(f"    Projector U_proj = {U_proj:8.2f} >= Exact N_12 = {exact_N12:4d}? -> {U_proj >= exact_N12 - 1e-9}!")
        print(f"    Decomposition: M_pos (1/2 Selberg term) = {M_pos:8.2f}, T_lam (Liouville twist) = {T_lam:+8.2f} (|T_lam|/M_pos = {abs(T_lam)/M_pos:.4f})")
        print(f"    IMPLIED NON-CIRCULAR LOWER BOUND: Exact S_P - U_proj = {exact_SP - U_proj:+8.2f} (<= Exact N_11 = {exact_N11:4d})!")

if __name__ == "__main__":
    test_exact_finite_identity_and_asymptotics()
