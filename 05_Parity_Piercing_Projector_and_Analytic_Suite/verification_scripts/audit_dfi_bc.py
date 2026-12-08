from fractions import Fraction

def audit_dfi_bc_exponents():
    print("=== EXACT EXPONENT AUDIT OF DFI (1997) & BETTIN-CHANDEE (2018) ON [1/3, 1/2]^2 ===")
    # Let Y = 2n. Let U = Y^t1, Q = Y^t2 with 1/3 <= t1, t2 <= 1/2.
    # Remember:
    # 1) Trivial point-count bound on |sum_{u~U, q~Q} alpha_u beta_q e(2nh u^{-1}/q - nh/(uq))|
    #    with |alpha_u| <= 1, |beta_q| <= 1 (so ||alpha||_2 <= U^(1/2), ||beta||_2 <= Q^(1/2)):
    #    Trivial = U * Q = Y^(t1 + t2).
    # 2) DFI (1997) Theorem 2 / Theorem H (Eq 1.5, with a = 2nh ~ Y^1, ||alpha||_2 = U^(1/2), ||beta||_2 = Q^(1/2)):
    #    Bound_DFI = U^(1/2) * Q^(1/2) * max(1, t1+t2 -> wait: a + U*Q ~ Y^max(1, t1+t2) = Y^1 since t1+t2 <= 1!)^(3/8) * Y^(max(t1, t2) * 11/48)
    #    Exponent of Y in Bound_DFI:
    #    exp_DFI(t1, t2) = (t1 + t2)/2 + 3/8 * max(1, t1 + t2) + (11/48) * max(t1, t2)
    # 3) Bettin-Chandee (2018) Theorem 1 + Remark 1 (Eq 1.2, A = 1, |theta| = 2n|h| ~ Y^1, X = n|h| ~ Y^1):
    #    Factor 1: ||alpha||_2 * ||beta||_2 = Y^((t1 + t2)/2)
    #    Factor 2: (1 + Y / Y^(t1 + t2))^(1/2) ~ Y^((1 - (t1 + t2))/2)  (for t1 + t2 <= 1)
    #    Factor 3: (U*Q)^(7/20) * (U + Q)^(1/4) + (U*Q)^(3/8) * (U + Q)^(1/8)
    #            ~ Y^(7/20*(t1+t2) + 1/4*max(t1,t2)) + Y^(3/8*(t1+t2) + 1/8*max(t1,t2))
    #    Notice at t1 = t2 = 1/2:
    #      7/20*(1) + 1/4*(1/2) = 7/20 + 1/8 = 14/40 + 5/40 = 19/40 = 0.475!
    #      3/8*(1) + 1/8*(1/2)  = 3/8 + 1/16 = 7/16 = 0.4375 < 19/40!
    #    Total exponent of Y in Bound_BC(t1, t2) (for t1 + t2 <= 1):
    #      (t1+t2)/2 + (1 - t1 - t2)/2 + max(7/20*(t1+t2) + 1/4*max(t1,t2), 3/8*(t1+t2) + 1/8*max(t1,t2))
    #    = 1/2 + max(7/20*(t1+t2) + 1/4*max(t1,t2), 3/8*(t1+t2) + 1/8*max(t1,t2)) !!

    # WAIT A SECOND!! COMPUTE min(Trivial(t1, t2), Bound_BC(t1, t2), Bound_DFI(t1, t2)) OVER ALL (t1, t2) IN [1/3, 1/2]^2!!
    max_min_bc = Fraction(0)
    worst_pt_bc = None
    max_min_dfi = Fraction(0)
    worst_pt_dfi = None

    N_grid = 240
    for i in range(N_grid + 1):
        t1 = Fraction(1, 3) + Fraction(i, N_grid) * Fraction(1, 6)
        for j in range(N_grid + 1):
            t2 = Fraction(1, 3) + Fraction(j, N_grid) * Fraction(1, 6)
            triv = t1 + t2
            mx = max(t1, t2)
            exp_dfi = Fraction(1, 2)*(t1 + t2) + Fraction(3, 8)*max(Fraction(1), t1 + t2) + Fraction(11, 48)*mx
            bc_inner = max(Fraction(7, 20)*(t1 + t2) + Fraction(1, 4)*mx, Fraction(3, 8)*(t1 + t2) + Fraction(1, 8)*mx)
            exp_bc = Fraction(1, 2)*(t1 + t2) + Fraction(1, 2)*max(Fraction(0), Fraction(1) - t1 - t2) + bc_inner

            best_bc = min(triv, exp_bc)
            best_dfi = min(triv, exp_dfi)
            if best_bc > max_min_bc:
                max_min_bc = best_bc
                worst_pt_bc = (t1, t2, triv, exp_bc)
            if best_dfi > max_min_dfi:
                max_min_dfi = best_dfi
                worst_pt_dfi = (t1, t2, triv, exp_dfi)

    print(f"At Top Corner (1/2, 1/2): Trivial = 1, DFI(1997) = {Fraction(1,2) + Fraction(3,8) + Fraction(11,96)} (= {float(Fraction(95,96)):.6f}, saving 1/96!), "
          f"Bettin-Chandee(2018) = {Fraction(1,2) + Fraction(19,40)} (= {float(Fraction(39,40)):.6f}, saving 1/40 = (2n)^(-0.025)!)")
    print(f"GLOBAL WORST POINT across ENTIRE [1/3, 1/2]^2 combining Trivial & DFI (1997):")
    print(f"   t1={worst_pt_dfi[0]}, t2={worst_pt_dfi[1]} -> max exponent = {max_min_dfi} = {float(max_min_dfi):.6f} < 1 (UNCONDITIONAL SAVING = {1 - max_min_dfi} = {float(1 - max_min_dfi):.6f}!)")
    print(f"GLOBAL WORST POINT across ENTIRE [1/3, 1/2]^2 combining Trivial & Bettin-Chandee (2018):")
    print(f"   t1={worst_pt_bc[0]}, t2={worst_pt_bc[1]} -> max exponent = {max_min_bc} = {float(max_min_bc):.6f} < 1 (UNCONDITIONAL SAVING = {1 - max_min_bc} = {float(1 - max_min_bc):.6f}!)")

    # ALSO CHECK SUPERCRITICAL REGION t1, t2 up to 1/2 + delta/2!!
    print("\n=== CHECK SUPERCRITICAL SIEVE OVERSHOOT ZONE: U*Q = (2n)^(1 + delta) WITH BETTIN-CHANDEE (2018)!! ===")
    # Suppose U ~ Y^t1, Q ~ Y^t2 with t1 + t2 = 1 + delta (delta > 0, so Y / (U*Q) = Y^(-delta) < 1 => (1 + Y/(UQ))^(1/2) = O(1)!!)!
    # Wait: in a sieve sum for N_{2,2}(2n), why couldn't we take t1 + t2 = 1 + delta?!
    # CHECK: In u*w + q*r = 2n:
    # Suppose u ~ Y^(1/2), q ~ Y^(1/2), and we sieve w by d | w (d <= D1) and r by e | r (e <= D2):
    # Then d*u*w' + e*q*r' = 2n!
    # Put M_var = d*u ~ D1 * U, N_var = e*q ~ D2 * Q!
    # WAIT A SECOND!! In d*u*w' + e*q*r' = 2n:
    # Since w' >= 1 and r' >= 1 are POSITIVE INTEGERS, CAN M_var = d*u OR N_var = e*q EXCEED 2n?! NO!
    # Wait: w = d*w' ~ 2n / u ~ Y^(1/2), so d | w implies d <= w ~ Y^(1/2)!
    # If d ~ D1 = Y^(delta1) and u ~ Y^(1/2), then M_var = d*u ~ Y^(1/2 + delta1), and w' = w/d ~ Y^(1/2 - delta1) >= 1 (valid for ALL delta1 <= 1/2!!)!
    # AND on the other side, e | r ~ Y^(1/2): if e ~ D2 = Y^(delta2) and q ~ Y^(1/2), then N_var = e*q ~ Y^(1/2 + delta2), and r' = r/e ~ Y^(1/2 - delta2) >= 1!
    # WAIT A SECOND!! HOLD EVERYTHING!!
    # In the congruence d*u*w' + e*q*r' = 2n:
    # For fixed M_var = d*u and N_var = e*q (with gcd(M_var, N_var) = 1):
    # How many positive integer pairs (w', r') satisfy M_var * w' + N_var * r' = 2n (with w' in I_w, r' in I_r)?!
    # It is STILL governed by the EXACT SAME 1D congruence M_var * w' == 2n (mod N_var), i.e.:
    #   Main Term = |I_w| / N_var ~ (2n / M_var) / N_var = 2n / (M_var * N_var)
    #   Sawtooth Remainder = psi( (2n * inv(M_var, N_var) - ...) / N_var )!!
    # NOW CHECK THE TRIVIAL BOUND vs BETTIN-CHANDEE BOUND ON THE SAWTOOTH REMAINDER WHEN M_var ~ Y^(1/2 + delta/2), N_var ~ Y^(1/2 + delta/2)!!
    for delta_num in [1, 2, 3, 4, 5, 6]:
        delta = Fraction(delta_num, 100) # 0.01 to 0.06
        t1 = Fraction(1, 2) + delta / 2
        t2 = Fraction(1, 2) + delta / 2
        # Notice: Main term summed over M_var, N_var is STILL ~ Y = 2n!
        # While the sawtooth remainder has M_var * N_var = Y^(1 + delta) > Y^1!!
        # What does Bettin-Chandee Theorem 1 give for M_var = N_var = Y^(1/2 + delta/2) and |theta|*A = 2n = Y^1?!
        # Factor 1: ||alpha||_2 * ||beta||_2 = (M_var * N_var)^(1/2) = Y^(1/2 + delta/2)
        # Factor 2: (1 + Y / (M_var * N_var))^(1/2) = (1 + Y^(-delta))^(1/2) = O(1) -> exponent 0!!
        # Factor 3: (M_var * N_var)^(7/20) * (M_var + N_var)^(1/4) = Y^(7/20*(1+delta) + 1/4*(1/2 + delta/2)) = Y^(19/40 + (7/20 + 1/8)*delta) = Y^(19/40 + 19/40 * delta)
        exp_bc_super = (Fraction(1, 2) + delta / 2) + Fraction(19, 40) * (1 + delta)
        print(f"delta = {float(delta):.3f} (theta_eff = {1 + float(delta):.3f}, need > 1.030166!): "
              f"Bettin-Chandee Remainder Exponent = {exp_bc_super} = {float(exp_bc_super):.6f} "
              f"{'< 1.000000 [SUB-MAIN-TERM!!]' if exp_bc_super < 1 else '>= 1.000000 [EXCEEDS Y^1]'}")

    # SOLVE EXACT CRITICAL OVERSHOOT delta_BC WHERE exp_bc_super == 1!!
    # (1/2 + delta/2) + 19/40 * (1 + delta) = 1
    # 39/40 + (20/40 + 19/40) * delta = 1  ==>  39/40 + 39/40 * delta = 1  ==>  1 + delta = 40/39!!
    # ==> delta_BC_max = 1/39 = 0.0256410256... !!
    delta_bc_max = Fraction(1, 39)
    print(f"\nWHOA!! EXACT ANALYTIC THRESHOLD OF BETTIN-CHANDEE (2018):")
    print(f"   (1/2 + delta/2) + (19/40)*(1 + delta) < 1  <===>  (39/40)*(1 + delta) < 1  <===>  delta < 1/39 = {float(delta_bc_max):.6f}!!")
    print(f"   COMPARE WITH OUR CRITICAL PARITY-PIERCING THRESHOLD delta_crit* = 0.030166:")
    print(f"   Bettin-Chandee (2018) unconditionally reaches theta_eff = 1 + 1/39 = 1.025641,")
    print(f"   stopping JUST 0.004525 (4.5 thousandths of an exponent!!) short of delta_crit* = 0.030166!!")

if __name__ == "__main__":
    audit_dfi_bc_exponents()
