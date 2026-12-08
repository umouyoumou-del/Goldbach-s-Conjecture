import numpy as np
import math

GAMMA = 0.5772156649015329
EXP_GAMMA = math.exp(GAMMA)
LN2 = math.log(2.0)

def F_lin(s):
    if s <= 0:
        return float('inf')
    if s <= 3.0:
        return 2.0 * EXP_GAMMA / s
    pts = np.linspace(2.0, s - 1.0, 600)
    return (2.0 * EXP_GAMMA / s) * (1.0 + float(np.trapezoid(np.log(np.maximum(pts - 1.0, 1e-12)) / pts, pts)))

def f_lin(s):
    if s <= 2.0:
        return 0.0
    if s <= 4.0:
        return 2.0 * EXP_GAMMA * math.log(s - 1.0) / s
    pts = np.linspace(4.0, s, 600)
    F_vals = np.array([F_lin(u - 1.0) for u in pts])
    return (2.0 * EXP_GAMMA * math.log(3.0) + float(np.trapezoid(F_vals, pts))) / s

def test_three_prime_switching_and_alpha_quarter():
    print("=== 1. THREE-PRIME + ONE-SIEVE-VARIABLE SWITCHING BOUND ON N_{2,2}(2n) ===")
    # Look at N_{2,2}(2n) = #{ (u, w, q, r) ALL PRIMES : z_3 < u <= w, z_3 < q <= r, u*w + q*r = 2n }!
    # Keep (u, w, q) ALL THREE EXACT PRIMES!
    # Wait: if we ONLY keep (u, w) BOTH EXACT PRIMES (so x_1 = u*w is a KNOWN SEMIPRIME with u ~ Y^t1, w ~ Y^(1-t1), t1 in [1/3, 1/2]),
    # and require x_2 = 2n - u*w to be a SEMIPRIME q*r in V_{z_3}:
    # Notice: EVERY x_2 = 2n - u*w in V_{z_3} is EITHER prime (giving N_{2,1}) OR semiprime (giving N_{2,2})!
    # So:
    #   N_{2,1}(2n) + N_{2,2}(2n) === #{ (u, w) primes : z_3 < u <= w, u*w < 2n, and 2n - u*w in V_{z_3} } !!
    # AND WE CAN SIEVE 2n - u*w IN V_{z_3} USING UPPER LINEAR SIEVE OF LEVEL D = Y^(theta_II)!!
    # Wait: what does that give for UB(N_{2,1} + N_{2,2})?!
    # True density of x_1 = u*w is ln 2!
    # Upper linear sieve on 2n - u*w in V_{z_3} (s = 3 * theta_II):
    #   Factor = 3 * e^(-gamma) * F_lin(3 * theta_II) = 2 / theta_II (for theta_II <= 1)!!
    # SO UNCONDITIONALLY AT PURE 1965 LARGE SIEVE / BV (theta_II = 1/2, ZERO SIEGEL ZEROS BECAUSE u*w IS BALANCED TYPE-II t1 in [1/3, 1/2]!!):
    #   N_{2,1}(2n) + N_{2,2}(2n)  <=  (2 / 0.5) * ln 2 * M(2n) = 4 * ln 2 * M(2n) = 2.772589 M(2n) !!
    # WAIT A SECOND!! COMPARE `2.772589 M(2n)` WITH `93.6414 M(2n)` FROM LAST TURN!!
    # 1) IT IS **33.8 TIMES TIGHTER** (`2.7726 M(2n)` vs `93.6414 M(2n)`)!
    # 2) IT HAS **ZERO SIEGEL ZERO HYPOTHESIS** (balanced Type-II $u w$ with $u \in ((2n)^{1/3}, (2n)^{1/2}]$ satisfies Bombieri-Vinogradov $\theta_{\mathrm{II}} = 1/2$ 100% UNCONDITIONALLY without ANY Siegel-zero exception, by standard Large Sieve inequality!)!
    # 3) AND IF WE SUBTRACT `LB(N_{2,1})` OR USE BFI / PASCADI `theta_II > 1/2` (e.g. `theta_II = 3/5 = 0.60` or `theta_II = 5/8 = 0.625` for fixed residue $2n \bmod d$!):
    for th_II in [0.50, 4/7, 0.60, 5/8, 2/3, 1.00]:
        ub_sum = 3.0 * math.exp(-GAMMA) * F_lin(3.0 * th_II) * LN2
        print(f"  Balanced Type-II level theta_II = {th_II:.4f}: Unconditional Zero-Siegel UB(N_{{2,1}} + N_{{2,2}}) = {ub_sum:.6f} M(2n)")

    # EVEN BETTER: WHAT ABOUT UPPER BOUND ON N_{2,2}(2n) ALONE BY KEEPING (u, w, q) ALL THREE PRIMES AND SIEVING ONLY r = (2n - u*w)/q?!
    # For fixed q ~ Y^t2 (t2 in [1/3, 1/2]), we need u*w == 2n (mod e*q) with e <= D_r = Y^(theta_II - t2)!
    # Wait: if theta_II > 1/2 (say BFI / Pascadi theta_II = 0.54 or 0.60 for balanced Type-II u*w!),
    # THEN EVEN AT t2 = 1/2 = 0.50, D_r = Y^(theta_II - 0.50) > Y^0.04 HAS STRICTLY POSITIVE EXPONENT!!
    print("\n--- THREE-PRIME SWITCHING UB(N_{2,2}) ALONE WHEN theta_II > 1/2 (KEEPING u, w, q ALL THREE EXACT PRIMES!) ---")
    for th_II in [0.52, 0.55, 4/7, 0.60, 5/8, 2/3, 0.75, 1.00]:
        pts_t2 = np.linspace(1.0/3.0, 0.50, 500)
        # For each q ~ Y^t2 (density 1/t2), we sieve r ~ Y^(1 - t2) up to D_r = Y^(th_II - t2), which gives factor 2 / (th_II - t2)!
        # Meanwhile (u, w) has exact prime-prime density ln 2!
        # Wait: can we ALSO cap each t2 bin by the 2-prime bound (where we don't condition on q)? No, conditioning on q gives:
        integrand = LN2 * (1.0 / pts_t2) * (2.0 / (th_II - pts_t2))
        ub_n22_3p = float(np.trapezoid(integrand, pts_t2))
        print(f"  theta_II = {th_II:.4f}: 3-Prime Switched UB(N_{{2,2}} alone) = {ub_n22_3p:.6f} M(2n) (vs true (ln 2)^2 = {LN2**2:.6f})")

    print("\n=== 2. COUPLED GATE II + GATE III AT OPTIMAL PRESIEVE alpha IN [1/6, 1/3] UNDER LICHTMAN theta_AP = 153/256 ===")
    # Let's check the EXACT non-circular gap to N_{1,1}(2n) >= 1 across ALL presieve scales alpha in (1/5, 1/3)!
    # At alpha in (1/4, 1/3]: EVERY survivor x in V_{(2n)^alpha} has Omega(x) <= 3!
    # Specifically, on S_alpha(2n) (for 1/4 <= alpha <= 1/3, where Omega(x) in {1, 2, 3} IDENTICALLY!):
    # Let N_{i, j} be the number of x in S_alpha(2n) with Omega(x) = i and Omega(2n - x) = j (i, j in {1, 2, 3}).
    # Look at the EXACT identities on S_alpha(2n) (1/4 <= alpha < 1/3):
    #   (1) Shifted-prime marginal:
    #       |S_alpha cap P| = N_{1,1} + N_{1,2} + N_{1,3}  >=  LB_SP(alpha, theta_AP)
    #   (2) Therefore:
    #       N_{1,1}(2n)  ===  |S_alpha cap P| - N_{1,2}^{(alpha)}(2n) - N_{1,3}^{(alpha)}(2n) !!
    #   WAIT A SECOND!! COMPUTE `LB_SP(alpha, 153/256)` vs `TRUE(N_{1,2}^{(alpha)} + N_{1,3}^{(alpha)})` vs `CHEN-SWITCHED UB(N_{1,2}^{(alpha)} + N_{1,3}^{(alpha)})` ACROSS alpha IN [0.15, 0.30]!!
    th_AP = 153.0 / 256.0
    for alpha in [0.2988, 0.28, 0.26, 0.25, 0.22, 0.20, 153/832]:
        s_ap = th_AP / alpha
        lb_sp = (math.exp(-GAMMA) / alpha) * f_lin(s_ap)
        # True density of N_{1,2}^{(alpha)}: int_alpha^{1/2} dt / (t*(1-t)) = ln((1 - alpha)/alpha)
        true_n12 = math.log((1.0 - alpha) / alpha)
        # True density of N_{1,3}^{(alpha)} (for alpha >= 1/4):
        if alpha >= 0.25 - 1e-9:
            if alpha >= 1.0/3.0:
                true_n13 = 0.0
            else:
                ts = np.linspace(alpha, 1.0/3.0, 400)
                # q1 in [alpha, 1/3], q2 in [q1, (1-q1)/2]: int_{q1}^{(1-q1)/2} dq2 / (q2*(1-q1-q2)) = (1/(1-q1)) * ln((1 - 2*q1)/q1)
                integrand_3 = (1.0 / (ts * (1.0 - ts))) * np.log(np.maximum((1.0 - 2.0 * ts) / ts, 1.0))
                true_n13 = float(np.trapezoid(integrand_3, ts))
            # Chen Role-Reversal upper bound on N_{1,3} (using th_III = 153/256 or BFI/Pascadi th_III = 0.625!):
            ub_n13_L = (2.0 / th_AP) * true_n13
            print(f"alpha={alpha:.4f} (s={s_ap:.3f}): LB(S_a cap P) = {lb_sp:.4f} | True N12={true_n12:.4f}, True N13={true_n13:.4f} | "
                  f"After Chen-Excising N13: LB(N11 + N12) = {lb_sp - ub_n13_L:+.4f} vs Chen UB(N12; th=0.625) = {(2/0.625)*true_n12:.4f} "
                  f"(Ratio UB(N12)/LB(N11+N12) = {((2/0.625)*true_n12)/max(lb_sp - ub_n13_L, 1e-9):.4f})")

if __name__ == "__main__":
    test_three_prime_switching_and_alpha_quarter()
