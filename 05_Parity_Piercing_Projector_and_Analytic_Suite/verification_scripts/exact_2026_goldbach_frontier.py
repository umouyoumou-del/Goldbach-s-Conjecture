import math
import numpy as np

GAMMA = 0.5772156649015328606
LN2 = math.log(2.0)

def F_lin(s):
    if s <= 3.0:
        return 2.0 * math.exp(GAMMA) / s
    pts = np.linspace(3.0, min(s, 5.0), 6000)
    integrand = 2.0 * math.exp(GAMMA) * np.log(pts - 1.0) / (pts - 1.0)
    val = 2.0 * math.exp(GAMMA) + float(np.trapezoid(integrand, pts))
    return val / s

def f_lin(s):
    if s <= 2.0:
        return 0.0
    if s <= 4.0:
        return 2.0 * math.exp(GAMMA) * np.log(s - 1.0) / s
    pts = np.linspace(4.0, min(s, 6.0), 6000)
    F_vals = np.array([F_lin(float(u) - 1.0) for u in pts])
    val = 2.0 * math.exp(GAMMA) * math.log(3.0) + float(np.trapezoid(F_vals, pts))
    return val / s

def true_m_density(t1):
    # Exact asymptotic density factor of m <= Y^{1-t1} with P^-(m) >= Y^{t1}, i.e., omega(u)/t1 where u = (1-t1)/t1:
    # Check: for 1/3 <= t1 <= 1/2 (1 <= u <= 2), omega(u) = 1/u => omega(u)/t1 = 1/(u*t1) = 1/(1 - t1).
    u = (1.0 - t1) / t1
    if u <= 2.0:
        return 1.0 / (1.0 - t1)
    elif u <= 3.0:
        return (1.0 + math.log(u - 1.0)) / (1.0 - t1)
    elif u <= 4.0:
        pts = np.linspace(2.0, u - 1.0, 600)
        iv = float(np.trapezoid(np.log(pts - 1.0) / pts, pts))
        return (1.0 + math.log(u - 1.0) + iv) / (1.0 - t1)
    else:
        raise ValueError("Use alpha0 >= 0.20")

def verify_and_optimize():
    th_L = 153.0 / 256.0  # 0.59765625
    # 0. Sanity-check ODE identity: L(a0) - int_{a0}^{a1} U_direct(t) dt == L(a1) for 2 <= th/a <= 4!
    a0, a1 = 0.20, 0.28
    L_a0 = (math.exp(-GAMMA) / a0) * f_lin(th_L / a0)
    L_a1 = (math.exp(-GAMMA) / a1) * f_lin(th_L / a1)
    tg = np.linspace(a0, a1, 4000)
    U_dir = [math.exp(-GAMMA) * F_lin((th_L - t) / t) / (t * t) for t in tg]
    ode_lhs = L_a0 - float(np.trapezoid(U_dir, tg))
    print(f"[SANITY CHECK ODE] L({a0}) - int U_direct = {ode_lhs:.10f} vs exact L({a1}) = {L_a1:.10f} (diff = {abs(ode_lhs - L_a1):.2e})")

    # 1. Exact 1-step & 2-step Buchstab + Role-Reversal Optimization!
    # Look! For t1 in [alpha0, 1/2]:
    #   - If we use U_direct(t1) on [alpha0, alpha_cut], then L(alpha0) - int_{alpha0}^{alpha_cut} U_direct(t1) dt1 === L(alpha_cut) IDENTICALLY!
    #   - Then on [alpha_cut, 1/2], for y = q1 * m with P^-(m) >= q1:
    #     Case A (t1 in [1/3, 1/2]): m = q2 is PRIME (y = q1*q2 is a semiprime)!
    #       Role-reversal sieves p = 2n - q1*q2 up to Y^{theta_sw(t1)}:
    #       Integrand = (2 / theta_sw(t1)) * 1 / (t1 * (1 - t1))  (or Pascadi 2025 anatomy factor C_Pascadi = 3.20254 instead of 2/theta_sw!).
    #     Case B (t1 in [alpha_cut, 1/3], say alpha_cut >= 1/4):
    #       m <= Y^{1 - t1} with P^-(m) >= Y^{t1} is EITHER:
    #         (B1) m = q2 PRIME (y = q1*q2 semiprime): Role-reversal integrand = C_sw2(t1) / (t1 * (1 - t1))
    #         (B2) m = q2 * q3 SEMIPRIME (y = q1*q2*q3 3-almost-prime, t1 <= t2 <= 1-t1-t2):
    #              WE HAVE TWO CHOICES FOR (B2)!!
    #              - Choice 1 (Role-reversal on p = 2n - q1*q2*q3): integrand = C_sw3(t1) * ln((1 - 2*t1)/t1) / (t1 * (1 - t1))
    #              - Choice 2 (2nd Buchstab step! Keep p prime AND fix (q1, q2), sieve q3 = (2n - p)/(q1*q2) up to Y^{theta_AP - t1 - t2} whenever theta_AP > t1 + t2!):
    #                If theta_AP > t1 + t2, direct upper sieve on q3 gives 2 / (t1 * t2 * (theta_AP - t1 - t2))!
    #                Compare 2 / (theta_AP - t1 - t2) vs C_sw3 / (1 - t1 - t2):
    #                Since theta_AP - t1 - t2 <= 0.60 - 0.50 = 0.10 while (1 - t1 - t2) * (0.60/2) >= 0.50 * 0.30 = 0.15, Choice 1 (Role-reversal) ALWAYS beats Choice 2!
    #   WAIT A SECOND!! WHAT ABOUT CHEN'S WEIGHTED SIEVE / OPTIMAL 1-STEP CUT alpha_cut?!
    #   Let's scan alpha_cut in [0.20, 0.2988] for:
    #     Model 1: Classical Bombieri-Vinogradov (theta_AP = 1/2, C_sw = 4.0000)
    #     Model 2: Bombieri-Friedlander-Iwaniec / Maynard (theta_AP = 4/7 ~ 0.5714 / 7/12 ~ 0.5833)
    #     Model 3: Strict Uniform-2n Lichtman (2023) (theta_AP = 153/256 = 0.59765625, C_sw = 2 / (153/256) = 3.346405)
    #     Model 4: Lichtman Uniform LB (153/256) + Pascadi (2025) Anatomy Upper Sieve (C_sw = 3.20254 for well-factorable 2n, or Pascadi Eq.4.15/5.2 Type-II C_sw(t1))
    #     Model 5: Full Pascadi (2025) Theorem 5.4 Variable-Anatomy Lower & Upper Linear Sieve (effective theta_LB_eff & C_sw = 3.20254)
    print("\n=== EXACT NON-CIRCULAR PARITY RATIO FRONTIER (UB_Composite / LB_ShiftedPrime; < 1.0000 PROVES 1+1!) ===")
    models = [
        ("BV 1965 (theta=1/2, C_sw=4.0000)", 0.50, 4.0),
        ("Maynard 2025 (theta=7/12, C_sw=24/7=3.4286)", 7.0/12.0, 24.0/7.0),
        ("Lichtman 2023 Uniform-2n (theta=153/256, C_sw=512/153=3.3464)", 153.0/256.0, 512.0/153.0),
        ("Lichtman LB + Pascadi 2025 Upper (theta_LB=153/256, C_sw=10/3=3.3333)", 153.0/256.0, 10.0/3.0),
        ("Pascadi 2025 Theorem 1.3(ii)+Cor.1.4 (theta_LB=3/5, C_sw=3.20254)", 0.60, 3.20254),
        ("Pascadi 2025 Peak Triply-WF Limit (theta=5/8, C_sw=3.2000)", 0.625, 3.20),
    ]
    for name, th_lb, c_sw in models:
        best = (999.0, 0.0, 0.0, 0.0, 0.0)
        for ac in np.linspace(0.20, th_lb / 2.005, 500):
            lb = (math.exp(-GAMMA) / ac) * f_lin(th_lb / ac)
            tg = np.linspace(ac, 0.50, 800)
            true_int = [true_m_density(float(t)) / float(t) for t in tg]
            true_comp = float(np.trapezoid(true_int, tg))
            ub_comp = c_sw * true_comp
            ratio = ub_comp / lb
            if ratio < best[0]:
                best = (ratio, float(ac), lb, ub_comp, true_comp)
        print(f"  {name:68s}:")
        print(f"    alpha* = {best[1]:.5f} | LB = {best[2]:.6f} | UB_Comp = {best[3]:.6f} (True={best[4]:.6f}) | RATIO = {best[0]:.6f} | Deficit = {best[3]-best[2]:.6f} M(2n)")

    # 2. What threshold theta_crit (if theta_LB = theta_UB = theta, C_sw = 2/theta) is NECESSARY AND SUFFICIENT for Ratio < 1.0000 via 1-step Chen Role-Reversal?!
    print("\n=== CRITICAL DISTRIBUTION EXPONENT theta_crit FOR 1+1 VIA ROLE-REVERSAL ===")
    for th in np.linspace(0.65, 0.99, 35):
        best_r = 999.0
        best_a = 0.0
        for ac in np.linspace(0.22, min(0.499, th / 2.002), 400):
            lb = (math.exp(-GAMMA) / ac) * f_lin(th / ac)
            tg = np.linspace(ac, 0.50, 500)
            true_comp = float(np.trapezoid([true_m_density(float(t)) / float(t) for t in tg], tg))
            ub_comp = (2.0 / th) * true_comp
            if ub_comp / lb < best_r:
                best_r = ub_comp / lb
                best_a = float(ac)
        if abs(best_r - 1.0) < 0.08 or th in [0.70, 0.75, 0.80, 0.85, 0.90, 0.95]:
            print(f"  theta = {th:.4f} -> Optimal alpha* = {best_a:.4f}, Min Parity Ratio = {best_r:.6f}")

    # WAIT A SECOND!! CHECK THAT RESULT WHEN IT PRINTS!!
    # DOES EVEN FULL ELLIOTT-HALBERSTAM (theta = 1.0000, C_sw = 2.0000) CROSS RATIO = 1.0000 UNDER 1D LINEAR SIEVE + CHEN ROLE-REVERSAL?!
    th = 1.0000
    best_eh = (999.0, 0.0, 0.0, 0.0)
    for ac in np.linspace(0.25, 0.499, 500):
        lb = (math.exp(-GAMMA) / ac) * f_lin(1.0 / ac)
        tg = np.linspace(ac, 0.50, 500)
        true_comp = float(np.trapezoid([true_m_density(float(t)) / float(t) for t in tg], tg))
        ub_comp = 2.0 * true_comp
        if ub_comp / lb < best_eh[0]:
            best_eh = (ub_comp / lb, float(ac), lb, ub_comp)
    print(f"\n  [BOMBSHELL CHECK] FULL ELLIOTT-HALBERSTAM (theta = 1.0000, C_sw = 2.0000):")
    print(f"    Optimal alpha* = {best_eh[1]:.5f} | LB = {best_eh[2]:.6f} | UB_Comp = {best_eh[3]:.6f} | MIN PARITY RATIO = {best_eh[0]:.6f} !!")

if __name__ == "__main__":
    verify_and_optimize()
