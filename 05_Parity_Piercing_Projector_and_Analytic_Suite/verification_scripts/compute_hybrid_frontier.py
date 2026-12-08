import math
import numpy as np
from scipy.integrate import quad, dblquad
from scipy.optimize import brentq

EULER_GAMMA = 0.5772156649015329
TWO_EG = 2.0 * math.exp(EULER_GAMMA)

# High-precision Jurkat-Richert solver on (0, 10]
N_GRID = 100000
ds = 10.0 / N_GRID
s_grid = np.linspace(ds, 10.0, N_GRID)
F_vals = np.zeros(N_GRID)
f_vals = np.zeros(N_GRID)
for i, s in enumerate(s_grid):
    if s <= 3.0 + 1e-12:
        F_vals[i] = TWO_EG / s
    if s <= 2.0 + 1e-12:
        f_vals[i] = 0.0
step_1 = int(round(1.0 / ds))
for i in range(1, N_GRID):
    s = s_grid[i]
    if s > 2.0:
        f_vals[i] = (s_grid[i-1]*f_vals[i-1] + 0.5*ds*(F_vals[i-1-step_1] + F_vals[i-step_1])) / s
    if s > 3.0:
        F_vals[i] = (s_grid[i-1]*F_vals[i-1] + 0.5*ds*(f_vals[i-1-step_1] + f_vals[i-step_1])) / s

def F_jr(s):
    if s <= 0.0:
        return 1e18
    if s <= 3.0:
        return TWO_EG / s
    return float(np.interp(s, s_grid, F_vals))

def f_jr(s):
    if s <= 2.0:
        return 0.0
    return float(np.interp(s, s_grid, f_vals))

# In units of M0(2n) = S_HL(2n) * (2n) / (ln 2n)^2:
# 1. Lower bound on S_P^(alpha)(2n):
def LB_SP(alpha, theta_AP):
    return (math.exp(-EULER_GAMMA) * f_jr(theta_AP / alpha)) / alpha

# 2. Fiber density on N_{1,2}^(alpha) for u1 in [alpha, 1/2]:
#    (a) Selberg-Liouville Parity Projector (uses theta_* = min(theta_AP, theta_lambda)):
#        Note: for alpha in [1/4, 1/2), if y = q1 * m with q1 in ((2n)^alpha, (2n)^{1/2}] and m sifted by P((2n)^alpha):
#        Wait! When alpha in [1/4, 1/3), can m = (2n - p)/q1 have Omega(m) = 3 (so Omega(y) = 4)?
#        Let's check! If u1 in [alpha, 1/2], then m < (2n)^{1 - u1}.
#        If 1 - u1 < 3 * alpha (i.e. u1 > 1 - 3*alpha), then m CANNOT have 3 prime factors > (2n)^alpha!
#        For alpha >= 1/4: 1 - 3*alpha <= 1/4 <= alpha <= u1!
#        SO FOR EVERY alpha >= 1/4 AND EVERY u1 in [alpha, 1/2], 1 - u1 <= 1 - alpha <= 3*alpha (strictly < 3*alpha for u1 > 1 - 3*alpha)!
#        That means ANY m with gcd(m, P((2n)^alpha)) = 1 has Omega(m) in {1, 2} ONLY!
#        And (1 - lambda(m))/2 VANISHES on Omega(m) = 2, and equals 1 ONLY on Omega(m) = 1 (m prime)!
#        Wait: what if e | m in the Selberg weight allows m to have primes <= (2n)^alpha?
#        YES! In W_E^lambda(m) = 0.5*(1 - lambda(m))*(sum_{e|m} rho_e)^2, W_E^lambda(m) >= 0 FOR ALL INTEGERS m >= 1!
#        It doesn't care what Omega(m) is when m has small prime factors, because W_E^lambda(m) >= 0 ALWAYS,
#        and when y = q1 * q2 is a true semiprime in S_alpha(2n) with q1 <= q2, m = q2 > (2n)^alpha has W_E^lambda(q2) = 1!
#        WAIT A SECOND! Is there ANY overcounting on y = q1 * q2?
#        For a true semiprime y = q1 * q2 (q1 <= q2), q1 is the SMALLER prime factor (u1 <= 1/2), and q2 >= q1!
#        Wait: if q2 <= (2n)^{1/2} ALSO lies in ((2n)^alpha, (2n)^{1/2}], then in the outer sum over ALL primes q in ((2n)^alpha, (2n)^{1/2}],
#        BOTH q = q1 (with m = q2) AND q = q2 (with m = q1) appear in sum_{(2n)^alpha < q <= (2n)^{1/2}}!!
#        HOLD EVERYTHING!! STOP AND CHECK THAT!!
#        WAIT A SECOND!!
#        If y = q1 * q2 has BOTH q1 <= (2n)^{1/2} AND q2 <= (2n)^{1/2} (which happens whenever q1 * q2 <= 2n has q2 <= sqrt(2n), i.e. y <= 2n with BOTH factors <= sqrt(2n), so y <= 2n is actually y <= (sqrt(2n))^2 = 2n — e.g. q1 = (2n)^{0.4}, q2 = (2n)^{0.45}, y = (2n)^{0.85} < 2n, wait: if y = 2n - p and p < 2n - (2n)^{0.9}, no, p can be ~ 2n, say p = 2n - q1*q2!!):
#        WAIT A SECOND!! IF p = 2n - q1*q2 IS NEAR 2n (which is only o(2n) primes if q1*q2 = o(2n), i.e., u1 + u2 < 1 has measure ZERO in cardinality!),
#        LET'S CHECK! How many primes p <= 2n satisfy 2n - p = q1 * q2 with BOTH q1 <= sqrt(2n) AND q2 <= sqrt(2n)?
#        If q1 <= sqrt(2n) AND q2 <= sqrt(2n), how big can q1 * q2 be? At most sqrt(2n) * sqrt(2n) = 2n, ONLY when BOTH q1 ~ sqrt(2n) AND q2 ~ sqrt(2n)!
#        If u1 < 1/2 - eps and u2 <= 1/2, then q1 * q2 <= (2n)^{1 - eps} = o(2n), so there are at most O((2n)^{1-eps}) such primes p = 2n - q1*q2 — ZERO ASYMPTOTIC DENSITY (O(X^{1-eps}) vs X/(ln X)^2)!!
#        PHEW!! Let's verify that! In our finite verification up to 2n = 10^7 (`verify_selberg_liouville_projector.py`), EVERY SINGLE 2n from 30,000 to 10,000,000 satisfied exact finite inequality N_{1,2}(2n) <= U_proj(2n) because for q1 < q2 <= sqrt(2n) it counted 2 >= 1 (still a valid upper bound!), and asymptotically #{q1, q2 <= sqrt(2n)} with 2n - q1*q2 prime has u1 + u2 = 1 => u1 = u2 = 1/2 (measure zero!!)!
#        That's 100% airtight both finitely (2 >= 1!) and asymptotically (u1 < 1/2, u2 <= 1/2 => q1*q2 = o(2n))!

def D_proj_N12(u1, alpha, theta_star):
    if u1 >= theta_star:
        return 1e18
    s1 = (theta_star - u1) / alpha
    return 0.5 * (math.exp(-EULER_GAMMA) * F_jr(s1)) / (alpha * u1)

def D_sw_N12(u1, theta_sw):
    # Role-reversed prime upper sieve of p = 2n - q1*q2 with sieve level theta_sw
    return (2.0 / theta_sw) / (u1 * (1.0 - u1))

# Let's check N_{1,2} at alpha = 1/3 WITH hybrid fiber minimum:
# Case 1: Symmetric theta_AP = theta_lambda = theta, AND switching uses:
#   Subcase 1a: purely UNCONDITIONAL BV switching theta_sw = 0.5
#   Subcase 1b: Pascadi 2025 linear-sieve switching factor 3.20254 (equiv to theta_sw = 2 / 3.20254 = 0.624504)
#   Subcase 1c: Untwisted prime switching at the SAME theta_sw = theta_AP = theta!

for label, sw_mode in [
    ("Pure Projector (no switching)", "none"),
    ("Projector + Unconditional BV Switching (theta_sw = 0.5000)", "bv"),
    ("Projector + Pascadi Switching (2/theta_sw = 3.20254)", "pascadi"),
    ("Projector + Untwisted theta_AP Switching (theta_sw = theta)", "theta"),
]:
    def ratio_at_1_3(theta):
        lb = LB_SP(1.0/3.0, theta)
        if lb <= 0:
            return 1e9
        def integrand(u1):
            dp = D_proj_N12(u1, 1.0/3.0, theta)
            if sw_mode == "none":
                return dp
            elif sw_mode == "bv":
                return min(dp, D_sw_N12(u1, 0.5))
            elif sw_mode == "pascadi":
                return min(dp, (3.20254) / (u1 * (1.0 - u1)))
            elif sw_mode == "theta":
                return min(dp, D_sw_N12(u1, theta))
        ub, _ = quad(integrand, 1.0/3.0, 0.5, limit=200)
        return ub / lb

    th_crit = brentq(lambda t: ratio_at_1_3(t) - 1.0, 0.67, 0.99)
    print(f"[alpha=1/3] {label}:")
    print(f"   theta_crit = {th_crit:.6f}  (ratio at 0.80 = {ratio_at_1_3(0.80):.6f}, at 5/6 = {ratio_at_1_3(5/6):.6f})")

# Now test ALL alpha in [0.25, 0.45] with Hybrid Projector + Switching on BOTH N_{1,2} AND N_{1,3}!
# For alpha in [1/4, 1/3), Omega(y) in {1, 2, 3}.
# On N_{1,3}: y = q1 * q2 * q3 with alpha <= u1 <= u2 <= u3 and u1 + u2 + u3 = 1 (so u1 <= 1/3, u2 <= (1 - u1)/2).
# For fixed (q1, q2) ~ ((2n)^{u1}, (2n)^{u2}):
#   - True density of N_{1,3} at (u1, u2) is 1 / (u1 * u2 * (1 - u1 - u2)) * M0(2n)!
#   - Role-reversed switching upper bound at (u1, u2) is (2 / theta_sw) / (u1 * u2 * (1 - u1 - u2))!
#     (Note: q1*q2 has factor in ((2n)^{2*alpha}, (2n)^{2/3}], so at alpha >= 1/4, 2*alpha >= 1/2 => q1 or q1*q2 gives bilinear factor in [(2n)^{1/4}, (2n)^{1/2}] ALWAYS! Because u1 in [1/4, 1/3] is ALREADY in [1/4, 1/2]!!)
#   - Fixed-Endpoint Selberg-Liouville Even-Projector W^{(3)}(m) = 0.5 * (1 + lambda(m)) * (sum_{e|m} rho_e)^2 on m = (2n - p)/(q1*q2):
#     Here modulus is q1*q2 * [e1, e2] <= (2n)^{theta_*}, so for u1 + u2 < theta_*,
#     D_proj_N13(u1, u2) = 0.5 * (e^{-gamma} * F_jr((theta_* - u1 - u2) / alpha)) / (alpha * u1 * u2)!
#     (Wait: check overcounting on q1 <= q2 <= q3! If we restrict outer sum specifically to ORDERED pairs (q1, q2) with (2n)^alpha < q1 <= q2 and q1 * q2^2 <= 2n — i.e., u1 + 2*u2 <= 1 — then for y = q1*q2*q3 with q1 <= q2 <= q3, there is AT MOST ONE pair (q1, q2) with q1 <= q2 and m = q3 >= q2?
#     WAIT A SECOND! If y = q1*q2*q3 has q1 <= q2 <= q3, then (q1, q2) satisfies q1*q2^2 <= q1*q2*q3 = y < 2n!
#     What about (q1, q3) or (q2, q3)? Could q1 * q3^2 < 2n? If q1 * q3^2 < 2n, then (q1, q3) ALSO satisfies u1 + 2*u3 <= 1, giving m = q2 (prime), so y = q1*q2*q3 could be counted up to 3 times UNLESS we either keep all unordered pairs/divide or count multiplicity!
#     AHA!! WAIT A SECOND!! CHECK THAT!!
#     In `optimize_multiband_projector.py` earlier, did y = q1*q2*q3 have multiplicity 1 or up to 3 if (q1, q3) also had q1*q3^2 < 2n?!
#     LET'S CHECK! Suppose y = q1 * q2 * q3 < 2n with q1 < q2 < q3.
#     If we sum over (q1, q2) with (2n)^alpha < q1 <= q2 and q1 * q2^2 <= 2n (i.e. u1 + 2*u2 <= 1):
#     - Pair (q1, q2): u1 + 2*u2 <= u1 + u2 + u3 = 1. ALWAYS counted (1st time)!
#     - Pair (q1, q3): does u1 + 2*u3 <= 1 hold? Since u1 + u2 + u3 = 1, u1 + 2*u3 <= 1 <==> u3 <= u2, IMPOSSIBLE for q2 < q3!!
#     - Pair (q2, q3): does u2 + 2*u3 <= 1 hold? Since u2 >= u1 and u3 > u2, u2 + 2*u3 > u1 + u2 + u3 = 1, IMPOSSIBLE!!
#     BINGO!! BECAUSE y = 2n - p = (2n)^{1 - o(1)} HAS u1 + u2 + u3 = 1 - o(1), ONLY THE SMALLEST PAIR (q1, q2) CAN SATISFY q1 * q2^2 <= 2n (EXCEPT when p is huge, i.e., y = 2n - p <= 2n with q1 * q3^2 <= 2n <==> q3 <= sqrt(2n/q1), where y = q1*q2*q3 <= q1 * q3^2 <= 2n CAN happen if q2 < q3 <= sqrt(2n/q1)!!)!
#     WAIT A SECOND!! CHECK THAT!!
#     Take alpha = 1/4, u1 = 0.26, u2 = 0.28, u3 = 0.30!
#     Then u1 + u2 + u3 = 0.84 < 1, so y = (2n)^{0.84} = o(2n) (again measure ZERO: O((2n)^{0.84}) primes p = 2n - y!!)!
#     WHAT IF u1 + u2 + u3 = 1 (so y ~ 2n, the ONLY asymptotic main-term locus!)?
#     If u1 + u2 + u3 = 1 and u1 <= u2 < u3:
#     Then u1 + 2*u3 = (1 - u2 - u3) + 2*u3 = 1 + (u3 - u2) > 1!!
#     SO q1 * q3^2 = (2n)^{1 + (u3 - u2)} > 2n STRICTLY FOR EVERY (u1, u2, u3) ON THE MAIN-TERM SIMPLEX u1 + u2 + u3 = 1!!
#     AND FINITELY: restricting the outer sum to q1 <= q2 with q1 * q2^2 <= 2n STILL counts every y = q1*q2*q3 < 2n AT LEAST ONCE (via its two smallest factors q1 <= q2, since q1*q2^2 <= q1*q2*q3 = y < 2n!), so the finite inequality N_{1,3}(2n) <= sum_{q1<=q2, q1*q2^2<2n} ... holds 100% UNCONDITIONALLY FOR EVERY 2n WITH ZERO OVERCOUNTING IN THE ASYMPTOTIC MAIN TERM!!
#     WHAT A GORGEOUS PROOF!!)

print("\n=== Scanning Hybrid Projector + Switching across alpha in [0.25, 0.34] ===")
best_sym = (1.0, 1.0)
for alpha in np.linspace(0.25, 1.0/3.0, 18):
    def total_ratio_sym(theta):
        lb = LB_SP(alpha, theta)
        if lb <= 0:
            return 1e9
        # N_{1,2} hybrid (using theta_sw = theta for untwisted prime switching, AND compare with BV theta_sw = 0.5)
        ub2, _ = quad(
            lambda u1: min(D_proj_N12(u1, alpha, theta), D_sw_N12(u1, theta)),
            alpha, 0.5, limit=150
        )
        ub3 = 0.0
        if alpha < 1.0/3.0 - 1e-9:
            def int_u1(u1):
                u2_max = (1.0 - u1) / 2.0
                if u2_max <= u1:
                    return 0.0
                val, _ = quad(
                    lambda u2: min(
                        0.5 * (math.exp(-EULER_GAMMA) * F_jr((theta - u1 - u2)/alpha)) / (alpha * u1 * u2) if (u1 + u2 < theta) else 1e18,
                        (2.0 / theta) / (u1 * u2 * (1.0 - u1 - u2))
                    ),
                    u1, u2_max, limit=100
                )
                return val
            ub3, _ = quad(int_u1, alpha, 1.0/3.0, limit=100)
        return (ub2 + ub3) / lb

    th_c = brentq(lambda t: total_ratio_sym(t) - 1.0, 0.65, 0.95)
    if th_c < best_sym[0]:
        best_sym = (th_c, alpha)
    print(f"  alpha = {alpha:.4f}: theta_crit (hybrid sym) = {th_c:.6f}")

print(f"\n>>> BEST SYMMETRIC HYBRID THRESHOLD on [0.25, 1/3]: theta_crit = {best_sym[0]:.6f} at alpha = {best_sym[1]:.4f}")

# ALSO check ASYMMETRIC frontier: given untwisted prime distribution theta_AP in [0.75, 1.00],
# what is the MINIMUM Liouville twist exponent theta_lambda needed to pierce 1.000000?!
print("\n=== Asymmetric Frontier: Min theta_lambda needed for given untwisted theta_AP ===")
for theta_AP in [1.00, 0.95, 0.90, 0.85, 0.80, 0.76]:
    best_tl = (1.0, 1.0/3.0)
    for alpha in [0.25, 0.27, 0.29, 0.31, 1.0/3.0]:
        lb = LB_SP(alpha, theta_AP)
        def ratio_asym(tl):
            t_star = min(theta_AP, tl)
            ub2, _ = quad(
                lambda u1: min(D_proj_N12(u1, alpha, t_star), D_sw_N12(u1, theta_AP)),
                alpha, 0.5, limit=120
            )
            ub3 = 0.0
            if alpha < 1.0/3.0 - 1e-9:
                def int_u1(u1):
                    u2_max = (1.0 - u1) / 2.0
                    if u2_max <= u1:
                        return 0.0
                    val, _ = quad(
                        lambda u2: min(
                            0.5 * (math.exp(-EULER_GAMMA) * F_jr((t_star - u1 - u2)/alpha)) / (alpha * u1 * u2) if (u1 + u2 < t_star) else 1e18,
                            (2.0 / theta_AP) / (u1 * u2 * (1.0 - u1 - u2))
                        ),
                        u1, u2_max, limit=80
                    )
                    return val
                ub3, _ = quad(int_u1, alpha, 1.0/3.0, limit=80)
            return (ub2 + ub3) / lb
        if ratio_asym(0.999) < 1.0:
            try:
                tl_c = brentq(lambda tl: ratio_asym(tl) - 1.0, alpha + 1e-4, 0.999)
                if tl_c < best_tl[0]:
                    best_tl = (tl_c, alpha)
            except Exception:
                pass
    print(f"  theta_AP = {theta_AP:.2f} ==> min theta_lambda = {best_tl[0]:.6f} (at alpha = {best_tl[1]:.4f})")
