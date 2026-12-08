import math
import numpy as np

GAMMA = 0.5772156649015328606

# Exact F_lin and f_lin up to s = 6
N_u = 1000
grid = np.linspace(1.0, 6.0, 5 * N_u + 1)
h = 1.0 / N_u
F_arr = np.zeros_like(grid)
f_arr = np.zeros_like(grid)
for i, x in enumerate(grid):
    if x <= 2.0 + 1e-12:
        F_arr[i] = 2.0 * math.exp(GAMMA) / x
        f_arr[i] = 0.0
    elif x <= 3.0 + 1e-12:
        F_arr[i] = 2.0 * math.exp(GAMMA) / x
        f_arr[i] = 2.0 * math.exp(GAMMA) * math.log(x - 1.0) / x
    else:
        p = i - N_u
        F_arr[i] = (grid[i-1]*F_arr[i-1] + 0.5*h*(f_arr[p-1] + f_arr[p])) / x
        if x <= 4.0 + 1e-12:
            f_arr[i] = 2.0 * math.exp(GAMMA) * math.log(x - 1.0) / x
        else:
            f_arr[i] = (grid[i-1]*f_arr[i-1] + 0.5*h*(F_arr[p-1] + F_arr[p])) / x

def get_F(s):
    if s <= 3.0: return 2.0 * math.exp(GAMMA) / s
    return float(np.interp(s, grid, F_arr))

def get_f(s):
    if s <= 2.0: return 0.0
    return float(np.interp(s, grid, f_arr))

def compute_min_ratio_on_quarter_to_half(th_ap, th_lam):
    th_star = min(th_ap, th_lam)
    c_sw = 2.0 / th_ap
    best = (999.0, 0.0, 0.0, 0.0, 0.0, 0.0)
    # Scan alpha in [0.25, min(0.49, th_ap / 2.002)]!
    # Since alpha >= 1/4, EVERY survivor y = 2n - p in V_{(2n)^alpha} has Omega(y) in {1, 2, 3} ONLY!
    for alpha in np.linspace(0.25, min(0.49, th_ap / 2.002), 250):
        lb = (math.exp(-GAMMA) / alpha) * get_f(th_ap / alpha)
        if lb <= 1e-9:
            continue
        # 1) Bound N_{1,2}^{(alpha)}: t1 in [alpha, 0.50]
        #    At each t1, take min(Chen Role-Reversal, Degree-2 Projector W^{(2)}_E)!
        #    Wait: for Rosser-Iwaniec chi^+ (or Selberg) of level D_E = Y^{th_star - t1} sieving primes <= Y^alpha:
        #    s_E = (th_star - t1) / alpha. Main term of 0.5 * chi^+ is 0.5 * (e^{-gamma}/alpha) * F_lin(s_E)!
        #    Check: when s_E <= 3, 0.5 * (e^{-gamma}/alpha) * (2 e^gamma / s_E) = 1 / (alpha * s_E) = 1 / (th_star - t1)!
        #    When s_E > 3, F_lin(s_E) is slightly > 2 e^gamma / s_E (or just truncate D_E at Y^{min(th_star - t1, 3*alpha)} so s_E <= 3 ALWAYS, giving 1 / min(th_star - t1, 3*alpha) — wait: F_lin(s_E)/alpha is MONOTONE DECREASING in s_E, so using full s_E > 3 is EVEN SMALLER than truncating at 3*alpha!!)!
        t1_grid = np.linspace(alpha, 0.50, 500)
        int_n12 = []
        for t1 in t1_grid:
            u_chen2 = c_sw / (t1 * (1.0 - t1))
            if th_star > t1 + 1e-6:
                s_E = (th_star - t1) / alpha
                u_proj2 = 0.5 * (math.exp(-GAMMA) / alpha) * get_F(s_E) / t1
            else:
                u_proj2 = 1e12
            int_n12.append(min(u_chen2, u_proj2))
        ub_n12 = float(np.trapezoid(int_n12, t1_grid))

        # 2) Bound N_{1,3}^{(alpha)} (non-empty ONLY if alpha < 1/3):
        #    alpha <= t1 <= t2 <= 1 - t1 - t2  (so t1 in [alpha, 1/3], t2 in [t1, (1 - t1)/2])
        #    At each (t1, t2), we can use EITHER:
        #      - Chen Role-Reversal on p = 2n - q1*q2*q3: integrand = c_sw / (t1 * t2 * (1 - t1 - t2))
        #      - Degree-3 Projector W^{(3)}_E on m = (2n - p)/(q1*q2) (where m = q3 > Y^alpha is PRIME, so 0.5*(1 - lambda(m)) = 1, while m=1 gives 0!):
        #        Modulus is q1 * q2 * e <= Y^{th_star}, so D_E = Y^{th_star - t1 - t2} (valid whenever th_star > t1 + t2)!
        #        Integrand = 0.5 * (e^{-gamma}/alpha) * F_lin((th_star - t1 - t2)/alpha) / (t1 * t2)!
        if alpha < 1.0 / 3.0 - 1e-9:
            t1_3 = np.linspace(alpha, 1.0/3.0, 120)
            dt1 = t1_3[1] - t1_3[0]
            ub_n13 = 0.0
            for t1v in t1_3:
                t2_max = 0.5 * (1.0 - t1v)
                if t2_max <= t1v + 1e-8:
                    continue
                t2_3 = np.linspace(t1v, t2_max, 100)
                row = []
                for t2v in t2_3:
                    u_c3 = c_sw / (t1v * t2v * (1.0 - t1v - t2v))
                    if th_star > t1v + t2v + 1e-6:
                        s_E3 = (th_star - t1v - t2v) / alpha
                        u_p3 = 0.5 * (math.exp(-GAMMA) / alpha) * get_F(s_E3) / (t1v * t2v)
                    else:
                        u_p3 = 1e12
                    row.append(min(u_c3, u_p3))
                ub_n13 += float(np.trapezoid(row, t2_3)) * dt1
        else:
            ub_n13 = 0.0

        ub_tot = ub_n12 + ub_n13
        rat = ub_tot / lb
        if rat < best[0]:
            best = (rat, float(alpha), lb, ub_n12, ub_n13, ub_tot)
    return best

print("=== MULTI-BAND PROJECTOR (W^(2) + W^(3)) ACROSS alpha IN [1/4, 1/2) ===")
for th in [1.00, 0.90, 5/6, 0.80, 0.78, 0.76, 0.75, 0.74, 0.72, 0.70]:
    r, a_opt, lb, u2, u3, ut = compute_min_ratio_on_quarter_to_half(th, th)
    print(f"  Symmetric theta_AP = theta_lam = {th:.4f} -> alpha*={a_opt:.4f} | LB={lb:.5f} | UB_12={u2:.5f}, UB_13={u3:.5f} (UB={ut:.5f}) | PARITY RATIO = {r:.6f}")

# Binary search exact critical symmetric theta_crit on alpha in [1/4, 1/2)!
lo, hi = 0.70, 0.84
for _ in range(30):
    mid = 0.5 * (lo + hi)
    r, *_ = compute_min_ratio_on_quarter_to_half(mid, mid)
    if r < 1.0:
        hi = mid
    else:
        lo = mid
th_c = 0.5 * (lo + hi)
rc, ac, lbc, u2c, u3c, utc = compute_min_ratio_on_quarter_to_half(th_c, th_c)
print(f"\n[NEW RECORD SYMMETRIC CRITICAL THRESHOLD] theta_AP = theta_lam = {th_c:.6f} (at alpha* = {ac:.4f}, Ratio = {rc:.6f})!")

# ALSO check: If Classical EH holds (theta_AP = 1.00), how SMALL can theta_lam be across alpha in [1/4, 1/2) to pierce 1.000000?!
for th_lam in [0.68, 0.65, 0.625, 0.60, 0.55, 0.51]:
    r, a_opt, lb, u2, u3, ut = compute_min_ratio_on_quarter_to_half(1.00, th_lam)
    print(f"  Classical EH (theta_AP=1.00) + Fixed-Endpoint Twist theta_lam = {th_lam:.4f} -> alpha*={a_opt:.4f} | LB={lb:.5f}, UB={ut:.5f} | RATIO = {r:.6f}")
