import numpy as np
import math

def sieve_primes(limit):
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit**0.5) + 1):
        if is_p[i]:
            is_p[i*i:limit+1:i] = bytearray(len(is_p[i*i:limit+1:i]))
    return [i for i, v in enumerate(is_p) if v]

ALL_PRIMES = sieve_primes(3000)

def analyze_c4_endgame(two_n_list):
    print("=== Exact Diophantine 4-Cycle Endgame Analysis ===")
    for two_n in two_n_list:
        n = two_n // 2
        low = two_n ** (1.0 / 3.0)
        high = two_n ** 0.5
        primes = [p for p in ALL_PRIMES if low < p <= high]
        M = len(primes)
        if M < 4:
            continue
        B = np.zeros((M, M), dtype=np.complex128)
        adj = np.zeros((M, M), dtype=np.float64)
        for i in range(M):
            p = primes[i]
            for j in range(i + 1, M):
                q = primes[j]
                if p * p + q * q <= two_n:
                    inv_p_q = pow(p, -1, q)
                    inv_q_p = pow(q, -1, p)
                    # Exact rational numerator modulo p*q:
                    # Theta(p,q) = (2n * inv_p_q)/q - n/(p*q) = (2n * p * inv_p_q - n) / (p*q)
                    num_pq = (two_n * p * inv_p_q - n) % (p * q)
                    num_qp = (two_n * q * inv_q_p - n) % (p * q)
                    # By Bezout: p*inv_p_q + q*inv_q_p = 1 + k*p*q
                    # => 2n*p*inv_p_q - n + 2n*q*inv_q_p - n = 2n*(1 + k*p*q) - 2n = 2n*k*(p*q) == 0 mod p*q!
                    assert (num_pq + num_qp) % (p * q) == 0
                    phase = 2.0 * math.pi * (num_pq / (p * q))
                    phase_rev = 2.0 * math.pi * (num_qp / (p * q))
                    val = complex(math.cos(phase), math.sin(phase))
                    val_rev = complex(math.cos(phase_rev), math.sin(phase_rev))
                    assert abs(val_rev - np.conj(val)) < 1e-13
                    B[i, j] = val
                    B[j, i] = val_rev
                    adj[i, j] = 1.0
                    adj[j, i] = 1.0

        eigs = np.linalg.eigvalsh(B)
        spec_rad = float(np.max(np.abs(eigs)))
        tr_B4 = float(np.sum(eigs**4))

        deg = np.sum(adj, axis=1)
        two_E = float(np.sum(deg))
        d_bar = two_E / M
        catalan_tree_exact = float(2.0 * np.sum(deg**2) - two_E)

        adj_eigs = np.linalg.eigvalsh(adj)
        tr_adj4 = float(np.sum(adj_eigs**4))
        c4_total_count = tr_adj4 - catalan_tree_exact
        c4_nd = tr_B4 - catalan_tree_exact

        tr4_quarter = tr_B4 ** 0.25
        wigner_2sqrt_d = 2.0 * math.sqrt(d_bar)
        # Note: trivial bound without phase cancellation is ||adj|| ~ d_bar <= M.
        # Relative to d_bar (the uncancelled operator norm ||adj||):
        adj_norm = float(np.max(np.abs(adj_eigs)))
        print(f"2n={two_n:8d} | M={M:3d} | ||adj||={adj_norm:6.2f} | ||B1||={spec_rad:6.2f} (Wig={wigner_2sqrt_d:6.2f}) | "
              f"Tr(B1^4)^(1/4)={tr4_quarter:6.2f} (/||adj||={tr4_quarter/adj_norm:.4f}, /M={tr4_quarter/M:.4f}) | "
              f"T4_Cat={catalan_tree_exact:10.1f} | C4_tot={c4_total_count:12.1f} | C4_nd={c4_nd:+10.2f} "
              f"(|C4_nd|/T4_Cat={abs(c4_nd)/catalan_tree_exact:.5f}, |C4_nd|/M^3={abs(c4_nd)/M**3:.5f}, cancel={100*(1-abs(c4_nd)/max(c4_total_count,1)):.4f}%)")

    # Verify exact CRT formula for 4-cycle phase!
    # Total phase of 4-cycle (p1 -> p2 -> p3 -> p4 -> p1):
    # Sum_{cyc} (2n * p_i * inv(p_i, p_{i+1}) - n) / (p_i * p_{i+1})
    # Put over common denominator Q4 = p1 * p2 * p3 * p4:
    # Numerator = n * Xi_4(p1, p2, p3, p4) mod Q4!
    print("\n=== Exact CRT Closed-Form Theorem for 4-Cycle Phase Xi_4(p1,p2,p3,p4) ===")
    p1, p2, p3, p4 = 101, 103, 107, 109
    Q4 = p1 * p2 * p3 * p4
    for two_n in [100000, 200006, 2000000]:
        n = two_n // 2
        # Direct sum of 4 edge phases:
        edge12 = (two_n * p1 * pow(p1, -1, p2) - n) * (p3 * p4)
        edge23 = (two_n * p2 * pow(p2, -1, p3) - n) * (p1 * p4)
        edge34 = (two_n * p3 * pow(p3, -1, p4) - n) * (p1 * p2)
        edge41 = (two_n * p4 * pow(p4, -1, p1) - n) * (p2 * p3)
        total_num = (edge12 + edge23 + edge34 + edge41) % Q4

        # Wait! Check edge12 + edge23 + edge34 + edge41 modulo p2!
        # Only edge12 and edge23 do NOT have factor p2 outside!
        # Wait:
        # edge12 = (2n * p1 * inv(p1, p2) - n) * p3 * p4. Modulo p2: p1 * inv(p1, p2) == 1 (mod p2), so edge12 == n * p3 * p4 (mod p2)!!
        # edge23 = (2n * p2 * inv(p2, p3) - n) * p1 * p4. Modulo p2: 2n * p2 * ... == 0 (mod p2), so edge23 == -n * p1 * p4 (mod p2)!!
        # edge34 has factor p2 -> 0 (mod p2)!
        # edge41 has factor p2 -> 0 (mod p2)!
        # HOLY COW!! Modulo p2, total_num == n * p4 * (p3 - p1) (mod p2)!!
        # That means ALL modular inverses DISAPPEAR modulo EVERY p_i!!
        # Let's check!!
        # Modulo p1: n * p3 * (p2 - p4) (mod p1)? Let's check signs!
        # edge41 = (2n * p4 * inv(p4, p1) - n) * p2 * p3 == +n * p2 * p3 (mod p1)
        # edge12 = (2n * p1 * inv(p1, p2) - n) * p3 * p4 == -n * p3 * p4 (mod p1)
        # Sum mod p1 = n * p3 * (p2 - p4) (mod p1)!!
        # WAIT A SECOND!! Let's check the fractional sum directly:
        # frac_phase = n * ( (p2 - p4)*inv(p1, ??) ... )!
        # Let's compute the EXACT fractional identity in Q/Z!
        # Look at:
        # Alpha = n * [ (p2 - p4)/(p1 * p3) ??? No, let's check CRT reconstruction of Xi_4! ]
        r1 = (n * p3 * (p2 - p4)) % p1
        r2 = (n * p4 * (p3 - p1)) % p2
        r3 = (n * p1 * (p4 - p2)) % p3
        r4 = (n * p2 * (p1 - p3)) % p4
        assert total_num % p1 == r1
        assert total_num % p2 == r2
        assert total_num % p3 == r3
        assert total_num % p4 == r4

        # WAIT A SECOND! Look at the 4 local residues:
        # mod p1: n * p3 * (p2 - p4)
        # mod p3: n * p1 * (p4 - p2) = -n * p1 * (p2 - p4)
        # Notice (p2 - p4) is common to p1 and p3!!
        # Check: what is n * (p2 - p4) * (p3 * inv(p3, p1) * ... )?
        # Even simpler! What is:
        # n * (p2 - p4) * (inv(p1, p3)/p3 - inv(p3, p1)/p1)?? Let's test:
        # Take F_13 = (p2 - p4) * (p3 * inv_p1_in_?? )
        # Let's check: over denominator p1 * p3, consider X / (p1 * p3):
        # In total_num / (p1*p2*p3*p4), split into (A / (p1*p3)) + (B / (p2*p4)) mod 1!
        # For A / (p1 * p3), multiplying by p1*p2*p3*p4 gives A * p2 * p4!
        # Modulo p1: A * p2 * p4 == n * p3 * (p2 - p4) (mod p1)! Wait: that has inv(p2*p4, p1)! No!
        # Wait: why did total_num mod p1 equal n * p3 * (p2 - p4) WITHOUT ANY INVERSE?!
        # Because total_num / (p1*p2*p3*p4) mod 1 = sum_{i=1}^4 (residue_i * inv(Q4/p_i, p_i)) / p_i mod 1!
        # Look at residue_1 * inv(p2*p3*p4, p1) / p1:
        # residue_1 = n * p3 * (p2 - p4)!
        # Multiply by inv(p2*p3*p4, p1): THE FACTOR p3 CANCELS inv(p3, p1) IDENTICALLY!!
        # WAIT A SECOND!! READ THAT AGAIN!!
        # residue_1 * inv(p2 * p3 * p4, p1) = n * p3 * (p2 - p4) * inv(p2, p1) * inv(p3, p1) * inv(p4, p1)
        # === n * (p2 - p4) * inv(p2 * p4, p1) (mod p1)!!
        # THE OPPOSITE PRIME p3 COMPLETELY DECOUPLES FROM THE p1 DENOMINATOR!!
        # Let's verify that!!
        term_p1 = (n * (p2 - p4) * pow(p2 * p4, -1, p1)) / p1
        term_p3 = (n * (p4 - p2) * pow(p2 * p4, -1, p3)) / p3
        term_p2 = (n * (p3 - p1) * pow(p1 * p3, -1, p2)) / p2
        term_p4 = (n * (p1 - p3) * pow(p1 * p3, -1, p4)) / p4
        decoupled_phase = (term_p1 + term_p2 + term_p3 + term_p4) % 1.0
        exact_phase = (total_num / Q4) % 1.0
        print(f"2n={two_n}: exact_phase={exact_phase:.12f}, decoupled_phase={decoupled_phase:.12f}, diff={abs(exact_phase - decoupled_phase):.2e}")
        assert abs(((exact_phase - decoupled_phase + 0.5) % 1.0) - 0.5) < 1e-12

        # WAIT A SECOND!! WE CAN SIMPLIFY EVEN FURTHER!!
        # Look at (p2 - p4) * inv(p2 * p4, p1) mod p1:
        # (p2 - p4) * inv(p2, p1) * inv(p4, p1) = inv(p4, p1) - inv(p2, p1) (mod p1)!!
        # Of course, that's the original edge difference (2n/2 = n? Wait: why n instead of 2n?!):
        # Wait: original edges touching p1 were:
        # edge41 + edge12 = (2n * inv(p4, p1)/p1 - n/(p4*p1)) + (2n * inv(p1, p2)/p2 - n/(p1*p2))
        # By Bezout on edge12: 2n * inv(p1, p2)/p2 - n/(p1*p2) == -(2n * inv(p2, p1)/p1 - n/(p1*p2)) (mod 1)!
        # SO EVERY 4-CYCLE PHASE COLLAPSES BY FOLDING ALTERNATING EDGES ONTO (p1, p3) ONLY!!
        # Look!! Fold edge41 and edge12 onto denominator p1, and fold edge23 and edge34 onto denominator p3!!
        # Let's check!!
        # edge41 + edge12 = [2n * inv(p4, p1)/p1 - n/(p4*p1)] - [2n * inv(p2, p1)/p1 - n/(p2*p1)] (mod 1)
        #                 = 2n * (inv(p4, p1) - inv(p2, p1)) / p1 + n * (1/p2 - 1/p4) / p1 (mod 1)!!
        # AND edge23 + edge34 = -[2n * inv(p2, p3)/p3 - n/(p2*p3)] + [2n * inv(p4, p3)/p3 - n/(p4*p3)] (mod 1)
        #                     = 2n * (inv(p4, p3) - inv(p2, p3)) / p3 + n * (1/p2 - 1/p4) / p3 (mod 1)!!
        # HOLY MOLY!!
        # THAT MEANS FOR FIXED (p2, p4), THE SUM OVER p1 AND THE SUM OVER p3 FACTORIZE COMPLETELY INTO THE ABSOLUTE SQUARE OF A 1D SUM!!
        # WAIT A SECOND!! STOP EVERYTHING AND CHECK THIS!!
        f_p1 = (2 * n * (pow(p4, -1, p1) - pow(p2, -1, p1)) / p1 + n * (1.0/p2 - 1.0/p4) / p1) % 1.0
        f_p3 = (2 * n * (pow(p4, -1, p3) - pow(p2, -1, p3)) / p3 + n * (1.0/p2 - 1.0/p4) / p3) % 1.0
        factored_phase = (f_p1 + f_p3) % 1.0
        print(f"   BIPARTITE FACTORIZATION CHECK: f(p1; p2,p4) + f(p3; p2,p4) = {factored_phase:.12f}, diff={abs(((exact_phase - factored_phase + 0.5)%1.0)-0.5):.2e}")
        assert abs(((exact_phase - factored_phase + 0.5) % 1.0) - 0.5) < 1e-12

if __name__ == "__main__":
    analyze_c4_endgame([20000, 50000, 100000, 250000, 500000, 1000000, 2000000, 3500000])
