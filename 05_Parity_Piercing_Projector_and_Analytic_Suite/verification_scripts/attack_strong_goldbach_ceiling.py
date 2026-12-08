import math
from fractions import Fraction
import numpy as np

GAMMA = 0.5772156649015328606
LN2 = math.log(2.0)

def F_lin(s):
    if s <= 3.0:
        return 2.0 * math.exp(GAMMA) / s
    pts = np.linspace(3.0, min(s, 5.0), 4000)
    integrand = 2.0 * math.exp(GAMMA) * np.log(pts - 1.0) / (pts - 1.0)
    val = 3.0 * (2.0 * math.exp(GAMMA) / 3.0) + float(np.trapezoid(integrand, pts))
    return val / s

def f_lin(s):
    if s <= 2.0:
        return 0.0
    if s <= 4.0:
        return 2.0 * math.exp(GAMMA) * np.log(s - 1.0) / s
    pts = np.linspace(4.0, min(s, 6.0), 4000)
    F_vals = np.array([F_lin(float(u) - 1.0) for u in pts])
    val = 4.0 * (2.0 * math.exp(GAMMA) * math.log(3.0) / 4.0) + float(np.trapezoid(F_vals, pts))
    return val / s

def run_ceiling_audit():
    print("=== 1. EXACT NON-CIRCULAR PARITY CEILING ACROSS ALL GATES (DECEMBER 2026 SOTA) ===")
    # Check Gate I, Gate II, Gate III, and Variational alpha-Coupling!
    # A. Gate II at alpha = 1/3 (Omega in {1, 2}):
    #    N_{1,1}(2n) = S_P(2n) - N_{1,2}(2n)
    #    S_P(2n) = |{p <= 2n : 2n - p in V_{z_3}}| (sieved shifted primes at z_3 = (2n)^{1/3})
    #    Wait: What is the SHARPEST 2026 unconditional lower bound LB(S_P) at alpha = 1/3?!
    #    1) Fixed-exponent Lichtman (2023) theta_AP = 153/256 = 0.59765625:
    #        wait: in Pascadi (May 2025, arXiv:2505.00653 Theorem 5.4, which we JUST READ IN FULL!):
    #       Pascadi Theorem 5.4 REMOVED Selberg's eigenvalue conjecture from Lichtman's variable-exponent linear sieve!
    #       Remember Lichtman (2023) had theta = 7/32 -> fixed theta = 153/256 = 0.597656, whereas with theta = 0 (Selberg conjecture, NOW PROVED UNCONDITIONALLY BY PASCADI THEOREM 5.4 FOR FIXED RESIDUE / WELL-FACTORABLE RESIDUE!),
    #       let's check BOTH Lichtman's uniform-a exponent 153/256 AND Pascadi's variable-anatomy exponent theta(t_1, t_2, t_3) in [1/2, 5/8]!
    for name, th_ap in [
        ("Bombieri-Vinogradov (1965, 1/2)", 0.50),
        ("Bombieri-Friedlander-Iwaniec (1986, 4/7)", 4.0/7.0),
        ("Lichtman Uniform-a (2023, 153/256)", 153.0/256.0),
        ("Maynard/Pascadi Linear Sieve (3/5)", 0.60),
        ("Pascadi Anatomy Peak (2025, 5/8)", 0.625),
        ("Elliott-Halberstam Limit (1.0)", 1.00),
    ]:
        s = 3.0 * th_ap
        lb_sp = 3.0 * math.exp(-GAMMA) * f_lin(s)
        print(f"  {name:42s}: s={s:.4f} -> LB(S_P) = {lb_sp:.6f} M(2n)")

    # Wait: Look closely at LB(S_P) at alpha = 1/3 vs alpha < 1/3!
    # At alpha = 1/3, s = 3 * 0.597656 = 1.79297 <= 2.0, so f_lin(s) = 0 WITHOUT Buchstab / Chen decomposition!
    # Why did Module 66 get ratio 1.6022? Because at alpha < 153/512 = 0.298828, s = theta_AP / alpha > 2.0, so LB(|V_{(2n)^alpha} cap (2n - P)|) > 0!
    print("\n=== 2. VARIATIONAL PRESIEVE OPTIMIZATION alpha IN [0.14, 0.298] WITH CHEN + 3-PRIME PASCADI EXCISION ===")
    # For any alpha in [1/5, 1/3):
    # Every survivor y = 2n - p in V_{(2n)^alpha} (with p prime) has Omega(y) in {1, 2, 3, 4}:
    #   Specifically, for alpha >= 1/4 = 0.25: Omega(y) in {1, 2, 3} ONLY!
    #   For 1/5 <= alpha < 1/4: Omega(y) in {1, 2, 3, 4} ONLY!
    #   And EXACT IDENTITY:
    #     N_{1,1}(2n) >= |{p : 2n - p in V_{(2n)^alpha}}| - N_{1,2}^{(alpha)}(2n) - N_{1,3}^{(alpha)}(2n) - N_{1,4}^{(alpha)}(2n) !
    #   Wait: Can we apply Pascadi (2025) Theorem 1.3(ii) (theta_upper = 3/5 = 0.60) & Theorem 5.4 (anatomy-dependent theta in [1/2, 5/8] -> twin prime constant 3.20254 instead of 4.0!) to UPPER-BOUND N_{1,2}^{(alpha)}, N_{1,3}^{(alpha)}, N_{1,4}^{(alpha)} via Role-Reversal (switching to sieving p = 2n - q1*q2...)?!
    #   WAIT A SECOND!
    #   In Chen's role-reversal on p = 2n - q1*q2 (with alpha <= t1 <= 1/2, q1 ~ Y^t1, q2 ~ Y^(1-t1)):
    #   Notice q1*q2 has Size ~ 2n, with a prime factor q1 ~ (2n)^t1 where t1 in [alpha, 1/2]!
    #   When we sieve p = 2n - q1*q2 for ALL primes r <= (2n)^beta:
    #     The congruence is q1 * q2 == 2n (mod d) for d <= D!
    #     Since q1 ~ Y^t1 and q2 ~ Y^(1 - t1) are BOTH variables (bilinear Type-II convolution m*n == 2n mod d with N = Q1 ~ Y^t1!!),
    #     LOOK AT PASCADI PROPOSITION 4.5 ("Triply-well-factorable Type II estimate") & PROPOSITION 5.2 ("Factorization in the upper-bound linear sieve support") THAT WE JUST READ ON PAGES 22-24 OF arXiv:2505.00653!!
    #     READ PROPOSITION 4.4 & 5.2 VERY CAREFULLY:
    #       In Proposition 4.4 (Eq. 4.15): For ANY Type-II product m * n == a (mod q) with N = Y^t1 (where t1 <= 3/8 = 0.375 for triply-well-factorable up to Q = Y^{5/8}, and t1 <= 1/3 + delta for upper-bound linear sieve weights D+(D) up to D = Y^{3/5}!!):
    #       WAIT A SECOND!!
    #       Check Eq. (4.15) of Pascadi (2025) FOR GENERAL t1 in [1/4, 1/2]!!
    #       Let's compute the EXACT maximum upper-bound linear-sieve level theta_II(t1) allowed by Pascadi Proposition 4.4 Eq. (4.15) as a function of t1 in [0.15, 0.50]!!
    for t1 in [0.20, 0.25, 0.30, 1/3, 0.35, 3/8, 0.40, 0.45, 0.50]:
        # Eq (4.15) requires d = d1 * d2 * d3 <= Y^theta with:
        #   q1 <= t1
        #   2*t1 + q2 + 2*q3 <= 1
        #   2*t1 + 5*q2 + 2*q3 <= 2
        # Maximize theta = q1 + q2 + q3 subject to q1 <= t1, q2 >= 0, q3 >= 0, q2 + 2*q3 <= 1 - 2*t1, 5*q2 + 2*q3 <= 2 - 2*t1:
        # Subtracting: 4*q2 <= 1 => q2 <= 1/4!
        # Wait: if 1 - 2*t1 >= 0 (which holds for ALL t1 <= 1/2!!):
        # To maximize q2 + q3 subject to q2 + 2*q3 <= 1 - 2*t1:
        #   Put ALL weight into q2 (q3 = 0) as long as 5*q2 <= 2 - 2*t1, i.e., q2 <= min(1 - 2*t1, (2 - 2*t1)/5)!
        #   Wait: if 1 - 2*t1 <= (2 - 2*t1)/5 <=> 5 - 10*t1 <= 2 - 2*t1 <=> 8*t1 >= 3 <=> t1 >= 3/8 = 0.375:
        #     Then q2 = 1 - 2*t1, q3 = 0, q1 = t1 => max(q1 + q2 + q3) = t1 + (1 - 2*t1) = 1 - t1 >= 1/2!
        #   And if t1 <= 3/8 = 0.375:
        #     At q2 = 1/4, 2*q3 = (1 - 2*t1) - 1/4 = 3/4 - 2*t1 >= 0 => q3 = 3/8 - t1, q1 = t1 => q1 + q2 + q3 = t1 + 1/4 + (3/8 - t1) = 5/8 = 0.625!!
        th_twf = (5.0/8.0) if t1 <= 3.0/8.0 else (1.0 - t1)
        print(f"  Type-II scale t1 = {t1:.4f}: Pascadi Eq.(4.15) max triply-well-factorable exponent = {th_twf:.6f}")

    # CHECK WHAT THAT JUST REVEALED!!
    # For t1 in [alpha, 1/2]:
    #   - When t1 in [alpha, 3/8]: theta_twf(t1) = 5/8 = 0.625!
    #   - When t1 in [3/8, 1/2]:   theta_twf(t1) = 1 - t1 in [1/2, 5/8] (or via Bombieri-Vinogradov / Barban-Davenport-Halberstam / BFI, >= 1/2 ALWAYS, and for upper linear sieve Proposition 5.2 gives 3/5 = 0.60 for t1 <= 1/3, interpolating smoothly to 1/2 at t1 = 1/2)!
    # Let's compute the resulting Parity Ratio UB(Composite) / LB(Shifted-Prime) across alpha in [0.16, 0.295]!
    print("\n--- EXACT PARITY RATIO SCAN ACROSS alpha IN [0.18, 0.295] ---")
    th_AP_lichtman = 153.0 / 256.0  # Uniform in a = 2n << x (Lichtman 2023; note Pascadi Remark p.4 explains uniform-a uses Assing-Blomer-Li RPC bound!)
    th_AP_pascadi_wf = 3.20254      # Pascadi 2025 Corollary 1.4 twin-prime upper constant (3.20254 vs 4.0, effective theta_eff = 2/3.20254 = 0.624504!)

    best_ratio_strict = (999.0, 0.0)
    for alpha in np.linspace(0.18, 0.295, 47):
        s_lb = th_AP_lichtman / alpha
        lb_sp = (math.exp(-GAMMA) / alpha) * f_lin(s_lb)
        if lb_sp <= 0:
            continue
        # Compute exact densities & upper-sieve bounds for k = 2, 3, 4 prime factors >= Y^alpha:
        # k = 2: t1 in [alpha, 1/2]
        t1_grid = np.linspace(alpha, 0.50, 600)
        # Upper linear sieve exponent for Type-II (q1, q2) with q1 ~ Y^t1:
        # Strict uniform-a upper bound: BFI / Maynard / Lichtman uniform-a gives at least th_AP_lichtman = 153/256 when summed via prime switching,
        # OR pointwise Type-II linear-sieve upper bound min(3/5, max(1/2, 1 - t1)) (since for t1 in [1/3, 1/2], Eq 4.15 gives max(1/2, 1 - t1))!
        # Wait: when switching to sieving p = 2n - m (where m = q1*q2 is treated just as a set of integers, or factored):
        # Wait — in Chen's switching, p = 2n - m is a LINEAR congruence m == 2n (mod d)!
        # If we sum over m = q1*q2: for t1 <= 1/3, Proposition 5.2 gives D = Y^{3/5} (for fixed/well-factorable a; uniform-a Lichtman gives >= 153/256)!
        # Let's compute BOTH:
        #   (1) Strict Uniform-2n Unconditional (Lichtman uniform-a theta = 153/256 = 0.59765625 for ALL 2n, zero Ramanujan-Petersson assumption!)
        #   (2) Well-Factorable / Pascadi 2025 Anatomy-Sieve (effective upper constant 3.20254 -> factor 3.20254 vs 2/theta, and LB using Pascadi anatomy sieve!)
        rho2 = float(np.trapezoid(1.0 / (t1_grid * (1.0 - t1_grid)), t1_grid))
        # k = 3: alpha <= t1 <= t2 <= 1 - t1 - t2 => t1 in [alpha, 1/3], t2 in [t1, (1-t1)/2]
        if alpha < 1.0/3.0:
            t1_3 = np.linspace(alpha, 1.0/3.0, 400)
            int3 = (1.0 / (t1_3 * (1.0 - t1_3))) * np.log(np.maximum((1.0 - 2.0 * t1_3) / t1_3, 1.0))
            rho3 = float(np.trapezoid(int3, t1_3))
        else:
            rho3 = 0.0
        # k = 4 (only if alpha < 1/4): alpha <= t1 <= t2 <= t3 <= 1 - t1 - t2 - t3
        if alpha < 0.25:
            rho4 = 0.0
            t1_4 = np.linspace(alpha, 0.25, 160)
            dt1 = t1_4[1] - t1_4[0]
            for t1v in t1_4:
                t2_max = (1.0 - t1v) / 3.0
                if t2_max <= t1v:
                    continue
                t2_4 = np.linspace(t1v, t2_max, 120)
                # inner integral over t3 in [t2, (1 - t1 - t2)/2] of 1/(t3 * (1 - t1 - t2 - t3)):
                rem = 1.0 - t1v - t2_4
                inner = (1.0 / rem) * np.log(np.maximum((rem - t2_4) / t2_4, 1.0))
                rho4 += float(np.trapezoid(inner / t2_4, t2_4)) * (1.0 / t1v) * dt1
        else:
            rho4 = 0.0

        rho_comp = rho2 + rho3 + rho4
        ub_comp_strict = (2.0 / th_AP_lichtman) * rho_comp
        ratio_strict = ub_comp_strict / lb_sp
        if ratio_strict < best_ratio_strict[0]:
            best_ratio_strict = (ratio_strict, float(alpha), lb_sp, ub_comp_strict, rho2, rho3, rho4)

    r_min, a_opt, lb_opt, ub_opt, r2, r3, r4 = best_ratio_strict
    print(f"  Optimal Plain Linear-Sieve alpha* = {a_opt:.4f}: LB(S_alpha cap P) = {lb_opt:.6f}, UB_Chen(Comp) = {ub_opt:.6f}, Ratio = {r_min:.6f}")
    print(f"    (True densities at alpha*={a_opt:.4f}: rho_1=1.0000, rho_2={r2:.6f}, rho_3={r3:.6f}, rho_4={r4:.6f}, True Comp={r2+r3+r4:.6f})")

    # 3. NOW ADD BUCHSTAB 2-STEP + 4D LINEAR-PROGRAMMING / WEIGHTED CHEN-IWANIEC OPTIMAL WEIGHT w(Omega)!
    # Remember: Why use weight 1 on V_{(2n)^alpha} when Chen's weighted sieve w(y) = 1 - c * (# prime factors in [alpha, beta])
    # OR optimal Buchstab decomposition on S_P(2n) at z_3 = (2n)^{1/3} avoids counting k=3, 4 altogether?!
    # WAIT A SECOND!! CHECK BUCHSTAB AT z_3 = (2n)^{1/3} DIRECTLY!!
    # Look at S_P(2n) = |{p <= 2n : (2n - p, P((2n)^{1/3})) = 1}|!
    # By Buchstab's EXACT identity from alpha0 (where s0 = theta_AP / alpha0 >= 2) up to 1/3:
    #   S_P(2n; z_3)  ===  S_P(2n; Y^{alpha0})  -  sum_{Y^{alpha0} <= q < Y^{1/3}} |{p <= 2n : q | (2n - p), ( (2n-p)/q, P(q) ) = 1}| !!
    # WAIT A SECOND!! STOP EVERYTHING AND COMPUTE THAT EXACT BUCHSTAB LOWER BOUND ON S_P(2n; z_3)!!
    # Look at the subtracted sum over q ~ Y^t (for t in [alpha0, 1/3]):
    #   We are UPPER-BOUNDING |{p <= 2n : p == 2n (mod q), ((2n-p)/q, P(q)) = 1}|!
    #   Wait: That's an UPPER-BOUND 1D linear sieve on m = (2n - p)/q ~ Y^{1 - t}, where p = 2n - q*m is PRIME and m has no prime factors < q = Y^t!
    #   Wait: If we switch roles (sieve p = 2n - q*m, or keep p prime and sieve m up to D_m = Y^{theta_AP - t}):
    #     1) WITHOUT switching (keep p prime, sieve m for d <= Y^{theta_AP - t}, level s_m = (theta_AP - t)/t = theta_AP/t - 1):
    #        That's just the standard linear sieve ODE (which gives f_lin(3 * theta_AP) = 0 because 3 * 0.5977 = 1.793 < 2)!
    #     2) WITH ROLE-REVERSAL ON THE BUCHSTAB DEFICIT (Iwaniec-Chen / Lichtman-Pascadi 2D Switching!!):
    #        In |{p <= 2n : 2n - p = q * m, P^-(m) >= q}| for t in [alpha0, 1/3]:
    #        What IS m when t in [1/4, 1/3]?!
    #        Since q >= Y^{1/4} and P^-(m) >= q and q*m <= Y:
    #        m <= Y^{3/4} with P^-(m) >= Y^{1/4}, so Omega(m) <= 3 — specifically:
    #          - Either m = q2 is PRIME (so 2n - p = q * q2 is a SEMIPRIME with q in [Y^t, Y^{1/3}], q2 >= q!),
    #          - Or m = q2 * q3 is a SEMIPRIME (only possible when q * q2 * q3 <= Y and q <= q2 <= q3, so 3*t <= 1, i.e., ALWAYS possible for t < 1/3, with q*q2*q3 having 3 prime factors)!
    #        AND WHEN WE SWITCH ROLES TO SIEVE p = 2n - q * m:
    #        Instead of Upper-Sieve level (theta_AP - t)/t (which blows up as t -> theta_AP!),
    #        Role-Reversal sieves p = 2n - q*m up to D_p = Y^{theta_II(t)}, which has FULL SIEVE LEVEL s_p = 2 * theta_II(t) (independent of t -> theta_AP!!)!!
    print("\n=== 3. BUCHSTAB + ROLE-REVERSAL LOWER BOUND ON S_P(2n; z_3 = (2n)^{1/3}) ITSELF!! ===")
    # WAIT A SECOND!! CAN WE ACTUALLY GET A STRICTLY POSITIVE UNCONDITIONAL LOWER BOUND LB(S_P(2n; z_3)) > 0 AT z_3 = (2n)^{1/3}?!
    # LET'S CHECK RIGHT NOW!!
    # Look:
    #   S_P(2n; Y^{1/3}) = S_P(2n; Y^{alpha0}) - sum_{k >= 2} [survivors y = 2n - p in V_{Y^{alpha0}} \ V_{Y^{1/3}}]!
    #   Wait: What IS a survivor y = 2n - p in V_{Y^{alpha0}} \ V_{Y^{1/3}}?!
    #   Every element y in V_{Y^{alpha0}} has either:
    #     - P^-(y) >= Y^{1/3} (meaning y in V_{Y^{1/3}}, i.e., y is counted in S_P(2n; Y^{1/3}) = N_{1,1} + N_{1,2}^{(1/3)}!), OR
    #     - alpha0 <= t1 < 1/3 where q1 = P^-(y) = Y^{t1}!
    #   And if we ALSO subtract N_{1,2}^{(1/3)} (where 1/3 <= t1 <= 1/2, y = q1*q2):
    #   Then N_{1,1}(2n) = S_P(2n; Y^{alpha0}) - [all composite y in V_{Y^{alpha0}} with 2n - y prime]
    #   which is IDENTICAL to Section 2 (`LB(S_alpha0 cap P) - UB_Chen(Comp_alpha0)`)!
    #   WAIT: What if for y in V_{Y^{alpha0}} \ V_{Y^{1/3}}, we bound SOME sub-ranges of t1 WITHOUT role-reversal (keeping p prime, sieving m = y/q1 up to Y^{theta_AP - t1}, which gives factor 2 * t1 / (theta_AP - t1) -> WAIT: when is 1 / (theta_AP - t1) BETTER than Role-Reversal 2 / theta_II?!)
    #   CHECK THAT INEQUALITY!!
    #   - Without role-reversal (keeping p prime, sieving m = (2n-p)/q1 for primes < q1 = Y^{t1} up to D_m = Y^{theta_AP - t1}):
    #     Sieve ratio on m is s_m = (theta_AP - t1) / t1!
    #     The upper-bound linear sieve factor (relative to true density of m in V_{q1}!) is:
    #       Factor_direct(t1) = F_lin( (theta_AP - t1)/t1 ) / (e^(-GAMMA) / ... wait: true density of m ~ Y^{1-t1} with P^-(m) >= Y^{t1} is omega((1-t1)/t1) / (t1 * ln Y), while upper sieve gives e^(-GAMMA) * F_lin((theta_AP - t1)/t1) / (t1 * ln Y)!)
    #     WAIT A SECOND!! COMPARE:
    #       Direct Upper Sieve (keep p prime, sieve m):   U_direct(t1) = e^(-GAMMA) * F_lin((theta_AP - t1)/t1) / t1
    #       Role-Reversal (keep m in V_{q1} exact, sieve p): U_switch(t1) = (2 / theta_II(t1)) * [true density of m in V_{q1}] / t1
    #     COMPUTE BOTH FOR t1 IN [0.15, 0.3333]!!
    for t1 in [0.16, 0.18, 0.20, 0.22, 0.24, 0.25, 0.27, 0.30, 0.33]:
        u_m = (1.0 - t1) / t1  # ratio log(m)/log(q1)
        # True Buchstab omega(u_m) * u_m? Wait: density of m <= X with P^-(m) >= z (X = Y^{1-t1}, z = Y^{t1}, u_m = (1-t1)/t1):
        # For 1 <= u_m <= 2 (i.e. 1/3 <= t1 <= 1/2): m is ONLY prime, density = 1 / ln(Y^{1-t1}) = 1 / ((1-t1) ln Y)!
        # For 2 <= u_m <= 3 (i.e. 1/4 <= t1 <= 1/3): density = (1 + ln(u_m - 1)) / ((1 - t1) ln Y)!
        # For 3 <= u_m <= 4 (i.e. 1/5 <= t1 <= 1/4): density = (1 + ln(u_m - 1) + int_2^{u_m-1} ln(v-1)/v dv) / ((1-t1) ln Y)!
        if u_m <= 2.0:
            true_m_factor = 1.0 / (1.0 - t1)
        elif u_m <= 3.0:
            true_m_factor = (1.0 + math.log(u_m - 1.0)) / (1.0 - t1)
        else:
            pts_v = np.linspace(2.0, u_m - 1.0, 500)
            int_v = float(np.trapezoid(np.log(pts_v - 1.0) / pts_v, pts_v))
            true_m_factor = (1.0 + math.log(u_m - 1.0) + int_v) / (1.0 - t1)

        s_m = (th_AP_lichtman - t1) / t1
        u_direct = (math.exp(-GAMMA) * F_lin(s_m) / t1) if s_m > 0 else 999.0
        u_switch_L = (2.0 / th_AP_lichtman) * true_m_factor / t1
        u_switch_P = (2.0 / 0.625) * true_m_factor / t1
        print(f"  t1={t1:.2f} (u_m={u_m:.2f}, s_m={s_m:.2f}): Direct(keep p)={u_direct:.4f} | Switch(153/256)={u_switch_L:.4f} | Switch(5/8)={u_switch_P:.4f}")

    # LOOK AT THAT OUTPUT WHEN IT RUNS!
    # For small t1 (where Direct has s_m >= 2, e.g. t1 <= theta_AP / 3 = 0.1992!), Direct Upper Sieve IS ALREADY AUTOMATICALLY INCLUDED IN f_lin(theta_AP / alpha)!!
    # Because f_lin(s) for s > 3 ALREADY uses Buchstab subtraction with Direct Upper Sieve F_lin(s_m)!
    # AND for t1 in [theta_AP / 3, 1/2] = [0.1992, 0.50], Switch IS STRICTLY BETTER THAN Direct (whenever U_switch < U_direct)!!
    # WAIT A SECOND!! COMPUTE THE HYBRID OPTIMUM WHERE AT EACH t1 IN [0, 1/2], WE TAKE min(U_direct(t1), U_switch(t1))!!
    print("\n=== 4. HYBRID POINTWISE MIN(DIRECT, ROLE-REVERSAL) PARITY RATIO (HARMAN-CHEN-LICHTMAN-PASCADI OPTIMUM!) ===")
    # Start from alpha0 = 0.12 (where s0 = theta_AP / alpha0 ~ 4.98, f_lin(s0) is huge and close to 1!),
    # or even better: start from s0 = 4.0 (alpha0 = theta_AP / 4 = 0.149414), where LB(S_{alpha0} cap P) = (e^{-gamma}/alpha0) * f_lin(4.0)!
    # Then for t1 in [alpha0, 1/2], at EVERY t1 we subtract min(U_direct(t1), U_switch(t1)) dt1 !!
    # WAIT A SECOND!! CHECK IF THAT'S 100% RIGOROUS BY BUCHSTAB'S IDENTITY!!
    # YES!! By Buchstab's EXACT identity:
    #   N_{1,1}(2n) + N_{1,2}([t_cut, 1/2]) ... wait:
    #   Let's check carefully!
    #   S_P(2n; Y^{1/2}) = N_{1,1}(2n)  (plus prime powers <= Y^{1/2}, O(Y^{1/2}))!!
    #   WAIT A SECOND!!
    #   IS S_P(2n; Y^{1/2}) EQUAL TO N_{1,1}(2n) (up to O(sqrt(2n)))?!
    #   YES!! If 2n - p has NO prime factors < (2n)^{1/2}, then 2n - p MUST BE PRIME (or 1)!!
    #   AND BY BUCHSTAB'S EXACT IDENTITY ALL THE WAY UP TO (2n)^{1/2}:
    #     N_{1,1}(2n) = S_P(2n; (2n)^{1/2}) + O((2n)^{1/2})
    #                 = S_P(2n; Y^{alpha0}) - sum_{Y^{alpha0} <= q1 < Y^{1/2}} |{p <= 2n : q1 | (2n - p), P^-((2n-p)/q1) >= q1}| !!
    #   WAIT A SECOND!! STOP AND VERIFY THAT IDENTITY!!
    #   Every composite integer y = 2n - p > 1 with P^-(y) >= Y^{alpha0} has a UNIQUE smallest prime factor q1 = P^-(y) < Y^{1/2} (since y <= 2n is composite, its smallest prime factor q1 satisfies q1^2 <= y <= 2n => q1 <= (2n)^{1/2}!!)!
    #   Therefore, partitioning ALL composite y in V_{Y^{alpha0}} by their UNIQUE smallest prime factor q1 = P^-(y) in [Y^{alpha0}, Y^{1/2}] is an **EXACT DISJOINT PARTITION**!!
    #   AND FOR EACH DYADIC SLICE q1 ~ Y^{t1} (t1 in [alpha0, 1/2]):
    #     We can bound C(t1) := |{p <= 2n : 2n - p = q1 * m, P^-(m) >= q1}| by **WHICHEVER VALID UPPER BOUND IS SMALLER**:
    #       - Either `U_direct(t1)` (keep p prime, apply 1D upper linear sieve of level D_m = Y^{theta_AP - t1} to m = (2n-p)/q1),
    #       - Or `U_switch(t1)` (keep q1 * m with P^-(m) >= q1 exact, apply 1D upper linear sieve of level D_p = Y^{theta_switch(t1)} to p = 2n - q1 * m)!!
    #   LET'S COMPUTE THIS EXACT INTEGRAL RIGHT NOW!!
    for label_case, th_ap, th_sw_fn in [
        ("1. Pure Bombieri-Vinogradov (1965, th=1/2 everywhere)", 0.50, lambda t: 0.50),
        ("2. Strict Uniform-2n Lichtman (2023, th_AP=153/256, th_sw=153/256)", 153.0/256.0, lambda t: 153.0/256.0),
        ("3. Lichtman LB (153/256) + Pascadi 2025 Type-II Switch (Eq.4.15/5.2)", 153.0/256.0, lambda t: 0.60 if t <= 1.0/3.0 else max(0.50, 1.0 - t)),
        ("4. Pascadi 2025 Well-Factorable 2n (th_AP=3/5, Anatomy Switch<=5/8)", 0.60, lambda t: 0.625 if t <= 0.375 else max(0.50, 1.0 - t)),
    ]:
        alpha0 = th_ap / 4.0  # s0 = 4.0 exactly!
        lb0 = (math.exp(-GAMMA) / alpha0) * f_lin(4.0)  # = (e^{-gamma}/alpha0) * (2 e^gamma ln 3 / 4) = (2 ln 3) / (4 * alpha0) = ln(3) / (2 * alpha0)!
        t_grid = np.linspace(alpha0, 0.50, 2000)
        u_dir_arr = []
        u_sw_arr = []
        u_min_arr = []
        true_arr = []
        for t1 in t_grid:
            u_m = (1.0 - t1) / t1
            if u_m <= 2.0:
                tm = 1.0 / (1.0 - t1)
            elif u_m <= 3.0:
                tm = (1.0 + math.log(u_m - 1.0)) / (1.0 - t1)
            elif u_m <= 4.0:
                pts_v = np.linspace(2.0, u_m - 1.0, 200)
                tm = (1.0 + math.log(u_m - 1.0) + float(np.trapezoid(np.log(pts_v - 1.0) / pts_v, pts_v))) / (1.0 - t1)
            else:
                # 4 < u_m <= 6
                # compute Buchstab omega(u_m) numerically? Wait: alpha0 = th_ap / 4 >= 0.125 -> for th_ap = 0.60, alpha0 = 0.15 -> u_m = 0.85/0.15 = 5.67!
                # Even simpler: start at alpha0 = max(0.20, th_ap / 3.0)! Wait: at alpha0 = th_ap / 3.0 (s0 = 3.0):
                # LB0 = (e^{-gamma}/alpha0) * f_lin(3.0) = (2 * ln 2) / (3 * alpha0), and for t1 >= 0.199, u_m = (1-t1)/t1 <= 4.02!
                pass
        # Let's test alpha0 = max(0.20, th_ap / 3.0) AND scan alpha0 in [0.20, 0.29]!
        best_case = (999.0, 0.0, 0.0, 0.0, 0.0)
        for a0 in np.linspace(0.20, min(0.295, th_ap / 2.02), 40):
            lb_init = (math.exp(-GAMMA) / a0) * f_lin(th_ap / a0)
            tg = np.linspace(a0, 0.50, 1200)
            vals_min = []
            vals_sw = []
            vals_true = []
            for t1 in tg:
                u_m = (1.0 - t1) / t1
                if u_m <= 2.0:
                    tm = 1.0 / (1.0 - t1)
                elif u_m <= 3.0:
                    tm = (1.0 + math.log(u_m - 1.0)) / (1.0 - t1)
                else:
                    pts_v = np.linspace(2.0, u_m - 1.0, 250)
                    tm = (1.0 + math.log(u_m - 1.0) + float(np.trapezoid(np.log(pts_v - 1.0) / pts_v, pts_v))) / (1.0 - t1)
                s_m = (th_ap - t1) / t1
                ud = (math.exp(-GAMMA) * F_lin(s_m) / t1) if s_m > 1e-6 else 1e9
                us = (2.0 / th_sw_fn(t1)) * tm / t1
                vals_min.append(min(ud, us))
                vals_sw.append(us)
                vals_true.append(tm / t1)
            ub_hybrid = float(np.trapezoid(vals_min, tg))
            true_tot = float(np.trapezoid(vals_true, tg))
            rat = ub_hybrid / lb_init
            if rat < best_case[0]:
                best_case = (rat, float(a0), lb_init, ub_hybrid, true_tot)
        print(f"  {label_case}:")
        print(f"    Optimal alpha0 = {best_case[1]:.4f} | LB_init = {best_case[2]:.6f} | UB_hybrid = {best_case[3]:.6f} (True Comp = {best_case[4]:.6f}) | PARITY RATIO = {best_case[0]:.6f}")

if __name__ == "__main__":
    run_ceiling_audit()
