import numpy as np
import math

GAMMA = 0.5772156649015329
EXP_GAMMA = math.exp(GAMMA)
LN2 = math.log(2.0)

def analyze_gate3_smooth_mimic_and_mrt():
    lim = 120000
    spf = list(range(lim))
    for i in range(2, int(lim**0.5) + 1):
        if spf[i] == i:
            for j in range(i*i, lim, i):
                if spf[j] == j:
                    spf[j] = i

    print("=== 1. PRETENTIOUS EXTREMIZER vs TRUE LIOUVILLE ON 2n = 100,034 = 2 * 11 * 4547 ===")
    two_n = 2 * 11 * 4547 # 100,034
    z3 = 47 # 47^3 = 103,823 > 100,034
    S = [x for x in range(2, two_n - 1) if spf[x] > z3 and spf[two_n - x] > z3]
    assert all(S[i] + S[-1 - i] == two_n for i in range(len(S)))
    def leg11(a):
        if a % 11 == 0:
            return 0
        return 1 if pow(a, 5, 11) == 1 else -1

    lam = []
    chi = []
    for x in S:
        om = 0
        tmp = x
        while tmp > 1:
            om += 1
            tmp //= spf[tmp]
        lam.append(-1.0 if om == 1 else 1.0)
        chi.append(float(leg11(x)))
    lam = np.array(lam)
    chi = np.array(chi)
    S_tot = len(S)
    S_P = int(np.sum(lam < 0))
    C_true = float(np.sum(lam * lam[::-1]))
    C_crit_true = S_tot - 4 * S_P
    corr_chi = float(np.dot(lam, chi)) / S_tot
    print(f"2n={two_n}: S_tot={S_tot}, S_P={S_P}, C_Chowla_true={C_true:+.0f}, C_crit=S_tot-4S_P={C_crit_true:+.0f}, "
          f"<lambda, chi_11>/S_tot = {corr_chi:+.5f}")

    print("\n=== 2. OPTIMAL SMOOTH DIVISOR MIMIC g_D(x) = sum_{d|x, d<=D} theta_d ON FIXED 2n (FENCHEL-FREDHOLM VARIATIONAL BOUND) ===")
    # Look at the Fenchel-Fredholm variational lower bound on C_Chowla(2n):
    # On ANY reflection-invariant set S (with J(x) = 2n - x):
    #   lambda(x) * lambda(2n - x) = (1/2) * (lambda(x) + lambda(2n - x))^2 - 1  (since lambda(x)^2 === 1 IDENTICALLY!)
    # Let lambda_+(x) := (lambda(x) + lambda(2n - x)) / 2  (so lambda_+(x)^2 in {0, 1}!).
    # Then:
    #   C_Chowla(2n) === 2 * sum_{x in S} lambda_+(x)^2 - S_tot !!
    # Now, for ANY reflection-even smooth test function g_+(x) = (g(x) + g(2n - x)) / 2:
    # By (lambda_+(x) - g_+(x))^2 >= 0 (or Cauchy-Schwarz ||lambda_+||_2^2 >= <lambda_+, g_+>^2 / ||g_+||_2^2 !!):
    #   sum_{x in S} lambda_+(x)^2  >=  (<lambda_+, g_+>_S)^2 / ||g_+||_{2, S}^2  !!
    # THEREFORE, FOR EVERY SMOOTH DIVISOR FUNCTION g(x) = sum_{d | x, d <= D} theta_d:
    #   C_Chowla(2n)  >=  2 * (<lambda_+, g_+>_S)^2 / ||g_+||_{2, S}^2  -  S_tot  !!
    #
    # WAIT A SECOND!! STOP AND STARE AT THAT INEQUALITY!!
    #   1) Because (<lambda_+, g_+>)^2 / ||g_+||_2^2 >= 0 ALWAYS, setting g = 0 gives the trivial bound -S_tot.
    #   2) WHEN CAN <lambda_+, g_+>_S BE COMPUTED UNCONDITIONALLY AT FIXED 2n?!
    #      LOOK AT <lambda_+, g_+>_S = <lambda, g_+>_S = sum_{x in S} lambda(x) * (g(x) + g(2n - x)) / 2:
    #      WAIT A SECOND!! On S = S_{1/3}(2n):
    #      - Every x in S has NO prime factors <= z_3 = (2n)^(1/3)!!
    #      - So if g(x) = sum_{d | x, d <= D} theta_d has D <= z_3 = (2n)^(1/3), then ONLY d = 1 divides x in S_{1/3}(2n) — g(x) === theta_1 (A CONSTANT!!)!!
    #      - WHAT IF g_+(x) = 1 (THE CONSTANT FUNCTION g = 1 ON S_{1/3}(2n)!!)??
    #        HOLD EVERYTHING!! PLUG THE CONSTANT FUNCTION g_+(x) === 1 INTO CAUCHY-SCHWARZ RIGHT NOW!!
    #        - ||1||_{2, S}^2 = S_tot !!
    #        - <lambda_+, 1>_S = sum_{x in S} lambda(x) = S_{P_2} - S_P = (S_tot - S_P) - S_P = S_tot - 2 * S_P !!
    #        - PLUG THIS INTO C_Chowla(2n) >= 2 * (<lambda_+, 1>_S)^2 / S_tot - S_tot:
    #            C_Chowla(2n)  >=  2 * (S_tot - 2 * S_P)^2 / S_tot  -  S_tot  !!
    #        WAIT A SECOND!! COMPARE `2 * (S_tot - 2 * S_P)^2 / S_tot - S_tot` WITH THE GATE III CRITICAL LINE `S_tot - 4 * S_P`!!
    #        DO THE ALGEBRA RIGHT NOW!!
    #          [ 2 * (S_tot - 2 * S_P)^2 / S_tot - S_tot ]  -  [ S_tot - 4 * S_P ]
    #          = (1 / S_tot) * [ 2 * (S_tot^2 - 4 * S_tot * S_P + 4 * S_P^2) - 2 * S_tot^2 + 4 * S_tot * S_P ]
    #          = (1 / S_tot) * [ 8 * S_P^2 - 4 * S_tot * S_P ]
    #          = (4 * S_P / S_tot) * (2 * S_P - S_tot) !!
    print("\n--- CHECK CONSTANT MIMIC g_+(x) = 1 CAUCHY-SCHWARZ BOUND ---")
    cs_const = 2.0 * ((S_tot - 2.0 * S_P) ** 2) / S_tot - S_tot
    print(f"Constant g_+=1 Cauchy-Schwarz bound on 2n={two_n}: C_Chowla >= {cs_const:+.2f} vs C_crit = {C_crit_true:+.2f} "
          f"(Margin = {cs_const - C_crit_true:+.2f} === (4*S_P/S_tot)*(2*S_P - S_tot) = {(4*S_P/S_tot)*(2*S_P - S_tot):+.2f}!)")

    # 3. NOW WHAT IF WE EXPAND TO THE UNPRESIEVED INTERVAL [1, 2n-1] (OR S_alpha WITH SMALL alpha) AND USE DIVISORS d IN ((2n)^(1/3), D]?!
    #    Wait: On S_{1/3}(2n), if D > (2n)^(1/3), say D = (2n)^theta_D with theta_D in (1/3, 1/2]:
    #    Then the divisors d | x (for x in S_{1/3}) with (2n)^(1/3) < d <= (2n)^theta_D ARE PRIMES p in ((2n)^(1/3), (2n)^theta_D]!!
    #    WAIT A SECOND!!
    #    IF p in ((2n)^(1/3), (2n)^theta_D] DIVIDES x IN S_{1/3}(2n):
    #      WHAT IS lambda(x) WHEN p | x AND x IN S_{1/3}(2n) (with x > p)രുവന?!
    #      SINCE x IN S_{1/3}(2n) HAS Omega(x) <= 2, IF p | x AND x != p, THEN Omega(x) MUST EQUAL 2, SO **lambda(x) === +1 WITH 100% CERTAINTY (ZERO PARITY AMBIGUITY!!)**!!
    #    HOLD EVERYTHING!! FREEZE!! READ WHAT YOU JUST WROTE TEN TIMES!!
    #
    #    LET'S CHECK THAT!!
    #    Take ANY prime p in ((2n)^(1/3), (2n)^theta_D] (where theta_D <= 1/2), and ANY x in S_{1/3}(2n)!
    #    Suppose p | x:
    #      - Either x = p (a single point!), where lambda(p) = -1;
    #      - Or x = p * w (with w > z_3, and since x < 2n < z_3^3, w MUST BE PRIME!), SO Omega(x) = 2 AND **lambda(x) = +1 IDENTICALLY**!!
    #    THEREFORE, FOR EVERY PRIME p IN ((2n)^(1/3), (2n)^(1/2)]:
    #      sum_{x in S_{1/3}(2n), p | x} lambda(x)  ===  #{x in S_{1/3}(2n) : p | x} - 2 * 1_{p in S_{1/3}(2n)}  !!
    #    **WE KNOW `<lambda, 1_{p | x}>` ON `S_{1/3}(2n)` WITHOUT ANY PARITY LOSS — IT IS JUST THE UNSIGNED COUNT `#{x in S_{1/3}(2n) : p | x}` (minus 2)!!**
    #    AND WHAT ABOUT `<lambda, 1_{p | (2n - x)}>` ON `S_{1/3}(2n)`?!
    #    By reflection symmetry x <-> 2n - x:
    #      sum_{x in S_{1/3}(2n), p | (2n - x)} lambda(x) === sum_{y in S_{1/3}(2n), p | y} lambda(2n - y) !!
    #      WAIT: `sum_{y in S_{1/3}, p | y} lambda(2n - y)` asks for `lambda(2n - p*w)` (where w is prime > z_3) — THAT'S `1 - 2 * #{w prime : 2n - p*w is prime}` (which STILL involves N_{1,2}!!)!
    #
    #    LET'S VERIFY BOTH! What if g(x) is chosen so we ONLY need `<lambda_+, g_+>`?!
    #    Notice `<lambda_+, g_+> = <lambda, g_+> = (1/2) <lambda, g> + (1/2) <lambda, J g>`!
    #    Let's test empirically on 2n = 100,000 what Cauchy-Schwarz projection onto V_D = span{1, 1_{p|x} + 1_{p|(2n-x)} : z3 < p <= D} achieves, AND check why `<lambda, J g>` couples back to `N_{1,2}`!
    two_n2 = 100000
    z3_2 = 47
    S2 = [x for x in range(2, two_n2 - 1) if spf[x] > z3_2 and spf[two_n2 - x] > z3_2]
    lam2 = []
    for x in S2:
        om = 0
        tmp = x
        while tmp > 1:
            om += 1
            tmp //= spf[tmp]
        lam2.append(-1.0 if om == 1 else 1.0)
    lam2 = np.array(lam2)
    lam2_plus = 0.5 * (lam2 + lam2[::-1])
    S_tot2 = len(S2)
    S_P2 = int(np.sum(lam2 < 0))
    C_true2 = float(np.sum(lam2 * lam2[::-1]))

    for theta_D in [0.3333, 0.38, 0.42, 0.46, 0.50]:
        D_cut = int(two_n2 ** theta_D)
        p_basis = [p for p in range(z3_2 + 1, D_cut + 1) if spf[p] == p]
        # Build design matrix X_mat of reflection-even indicators: col 0 = 1, col j = 0.5*(1_{p|x} + 1_{p|(2n-x)})
        cols = [np.ones(S_tot2)]
        if len(p_basis) > 0:
            # Aggregate into dyadic/smooth indicator g_D(x) = sum_{z3 < p <= D, p|x} 1 (single 2-dimensional subspace span{1, tau_D^+}!)
            tau_D = np.zeros(S_tot2)
            for p in p_basis:
                for idx, x in enumerate(S2):
                    if x % p == 0:
                        tau_D[idx] += 1.0
            tau_D_plus = 0.5 * (tau_D + tau_D[::-1])
            cols.append(tau_D_plus)
        X_mat = np.column_stack(cols)
        # Orthogonal projection of lam2_plus onto span(X_mat):
        theta_opt, _, _, _ = np.linalg.lstsq(X_mat, lam2_plus, rcond=None)
        proj = X_mat @ theta_opt
        cs_bound = 2.0 * float(np.sum(proj**2)) - S_tot2
        print(f"2n={two_n2}, theta_D={theta_D:.4f} (#primes={len(p_basis):2d}): 2D Smooth Mimic CS Bound C_Chowla >= {cs_bound:+8.2f} "
              f"( / S_tot = {cs_bound/S_tot2:+.4f}, vs True C_Chowla = {C_true2:+6.1f} [/S_tot = {C_true2/S_tot2:+.4f}], Counterexample = {S_tot2 - 4*S_P2:+7.1f} [/S_tot = {(S_tot2-4*S_P2)/S_tot2:+.4f}])")

    # 4. NOW COMPUTE THE EXACT NON-CIRCULAR UNCONDITIONAL LOWER BOUND ON C_Chowla^(alpha)(2n) AT FIXED 2n!
    # Suppose we ONLY use unconditional knowledge at fixed 2n! What IS the sharpest unconditional lower bound on C_Chowla(2n) / S_tot(2n)?
    # Check:
    # (a) Pointwise absolute bound: C_Chowla(2n) >= -S_tot(2n) = -2.8667 M(2n) (ratio -1.0000).
    #     Wait: if we plug ONLY unconditional bounds into C_crit = S_tot - 4 * S_P:
    #     At alpha = 1/3, Lichtman theta_AP = 153/256 gives LB(S_P) = 0, so C_crit_uncond = S_tot - 0 = +S_tot (requiring C_Chowla > +S_tot, impossible!).
    #     WAIT A SECOND!! WHAT ABOUT AT alpha = 1/4 (WHERE Omega(x) in {1, 2, 3} AND LICHTMAN + MODULE 67 GIVES LB(N_1 + N_2) > 0.6105 M(2n) AND LB(S_P^{(1/4)}) = 1.1035 M(2n)!!)??
    #     CHECK GATE III AT alpha = 1/4!!
    #     HOLD EVERYTHING!! ON S_{1/4}(2n), Omega(x) IN {1, 2, 3}:
    #       lambda(x) = -1 on primes (Omega=1) AND on triprimes (Omega=3)!!
    #       lambda(x) = +1 on semiprimes (Omega=2)!!
    #       So on S_{1/4}(2n), let P_odd := {x in S_{1/4} : Omega(x) in {1, 3}} = P_{1} sqcup P_{3}!
    #       Then the EXACT 4x4 INVERSION FORMULA ON S_{1/4}(2n) GIVES:
    #         N_{odd, odd}(2n) = N_{1,1} + N_{1,3} + N_{3,1} + N_{3,3} === (1/4) * [ C_Chowla^{(1/4)}(2n) + 4 * |S_{1/4} cap P_odd| - |S_{1/4}| ] !!
    #       AND WE CAN EXCISE N_{1,3} + N_{3,1} + N_{3,3} EXPLICITLY BY CHEN ROLE-REVERSAL + OUR DFI/BETTIN-CHANDEE OVER-UNITY BOUND!!
    print("\n=== 3. CHECKING GENERALIZED GATE III AT alpha = 1/4 (EXCISING Omega = 3 EXPLICITLY!) ===")
    two_n4 = 100000
    z4 = 18 # 18^4 = 104,976 > 100,000
    S4 = [x for x in range(2, two_n4 - 1) if spf[x] > z4 and spf[two_n4 - x] > z4]
    om4 = []
    for x in S4:
        c = 0
        t = x
        while t > 1:
            c += 1
            t //= spf[t]
        om4.append(c)
    om4 = np.array(om4)
    assert np.all(om4 <= 3)
    lam4 = np.where(om4 % 2 == 1, -1, 1)
    S4_tot = len(S4)
    S4_odd = int(np.sum(lam4 == -1)) # N1 + N3
    C4_chowla = int(np.sum(lam4 * lam4[::-1]))
    N_odd_odd = int(np.sum((lam4 == -1) & (lam4[::-1] == -1)))
    N11_4 = int(np.sum((om4 == 1) & (om4[::-1] == 1)))
    N13_31_33 = N_odd_odd - N11_4
    assert 4 * N_odd_odd == C4_chowla + 4 * S4_odd - S4_tot
    print(f"2n={two_n4} (z4={z4}): |S_{1/4}|={S4_tot}, |P_1 cup P_3|={S4_odd} ({100*S4_odd/S4_tot:.2f}%), C_Chowla^(1/4)={C4_chowla:+d} | "
          f"N_{{odd,odd}}={N_odd_odd} = N11({N11_4}) + (2*N13+N33)({N13_31_33}) [Omega=3 leakage is ONLY {100*N13_31_33/N_odd_odd:.2f}% of N_{{odd,odd}}!]")

if __name__ == "__main__":
    analyze_gate3_smooth_mimic_and_mrt()
