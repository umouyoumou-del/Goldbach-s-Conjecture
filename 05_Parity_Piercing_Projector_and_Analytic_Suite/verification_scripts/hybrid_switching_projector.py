import math
import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize_scalar, brentq

# Normalization:
# Let M0(2n) = 2 * C_2 * prod_{p|n, p>2}((p-1)/(p-2)) * (2n) / (ln 2n)^2  (the exact Hardy-Littlewood main term for ordered prime pairs N_{1,1}(2n))
# Let's check exact asymptotic coefficients in units of M0(2n) AND in units of M_half = M0(2n)/2!
# Wait:
# 1) True prime pairs N_{1,1}(2n) ~ 1.000000 * M0(2n).
# 2) True P_2 pairs N_{1,2}(2n) on S_alpha(2n) (for alpha in [1/3, 1/2)):
#    y = q1 * q2 with (2n)^alpha < q1 <= q2 and q1*q2 < 2n:
#    For q1 = (2n)^{u1}, u1 in [alpha, 1/2], q2 = (2n)^{u2} has u2 in [u1, 1 - u1], wait:
#    Actually q2 must ONLY satisfy q2 >= q1 and q1*q2 < 2n, so u2 = ln(q2)/ln(2n) ranges over [u1, 1 - u1]?
#    NO! Wait: if q1 = (2n)^{u1}, then q2 < 2n / q1 = (2n)^{1 - u1}. Since u1 <= 1/2, u1 <= 1 - u1 ALWAYS!
#    And for each pair (q1, q2) with q1*q2 < 2n, the probability 2n - q1*q2 is prime is S(2n) / ln(2n - q1*q2)!
#    Wait: ln(2n - q1*q2) ~ ln(2n) for almost all q1*q2 < 2n (except q1*q2 = 2n - o(2n)),!
#    Wait: why isn't int_{u1}^{1-u1} du2 / u2 equal to ln((1-u1)/u1)?
#    LET'S CHECK! sum_{q1 <= q2 < 2n/q1} 1 / ln(2n) !!
#    The number of primes q2 <= X/q1 is pi(X/q1) ~ (X/q1) / ln(X/q1) = (X/q1) / ((1 - u1) ln X)!!
#    AHA!! Look at the difference between:
#    - sum_{q1 <= q2 <= X^{1-u1}} 1/q2 ~ ln((1-u1)/u1)  (harmonic sum!)
#    vs
#    - sum_{q1 < X^{1/2}} pi(X/q1) / ln X ~ sum_{q1} (X / (q1 (1 - u1) (ln X)^2))
#      = (X / (ln X)^2) * int_{alpha}^{1/2} du1 / (u1 * (1 - u1)) !!
#    BINGO!! Let's verify:
#    int_{1/3}^{1/2} du1 / (u1 * (1 - u1)) = [ln(u1 / (1 - u1))]_{1/3}^{1/2} = 0 - ln(1/2) = ln 2 = 0.69314718!
#    With singular series M0(2n) (ordered pairs p + y = 2n):
#    - N_{1,1}(2n) ~ 1.000000 * M0(2n)
#    - N_{1,2}(2n) ~ (ln 2) * M0(2n) = 0.693147 * M0(2n)  (check ratio N_{1,2}/N_{1,1} at 2n=10^7: 44248/77611 = 0.5701, converging to ln 2 = 0.6931 as ln(2n) -> inf!)
#    - Total S_P(2n) = N_{1,1} + N_{1,2} ~ (1 + ln 2) * M0(2n) = 1.693147 * M0(2n)!

print("Exact asymptotic check at alpha = 1/3 (in units of M0(2n) = HL prime-pair main term):")
print(f"  True N_{{1,1}} = 1.000000 * M0")
print(f"  True N_{{1,2}} = ln(2)    * M0 = {math.log(2):.6f} * M0")
print(f"  True S_P     = (1+ln 2) * M0 = {1 + math.log(2):.6f} * M0")

# Now check Chen / Jurkat-Richert Lower Bound on S_P(2n) for alpha in [1/4, 1/2) and distribution level theta_AP:
# Wait: For s = theta_AP / alpha:
# Standard linear sieve lower bound f(s) for s in [2, 4]:
#   For 1 <= s <= 3: f(s) = 2 * e^gamma * ln(s - 1) / s   (valid for 2 <= s <= 4 actually! Wait: f(s) = 2 e^gamma ln(s-1) / s for 2 <= s <= 4!)
#   Wait: by Mertens' theorem, prod_{p < X^alpha} (1 - 1/(p-1)) ~ ... leading to:
#   S_P(2n) >= (f(s) / (2 e^gamma * alpha)) * M0(2n) = (ln(s - 1) / theta_AP) * M0(2n)  for s = theta_AP / alpha in [2, 4]!
#   Let's check at alpha = 1/3, theta_AP = 1: s = 3 => LB(S_P) = ln(3 - 1) / 1 = ln(2) * M0(2n) = 0.693147 * M0(2n)!
#   Wait: in our previous notation M(2n) = (1/2) M0(2n), LB(S_P) was 2 ln(2) M(2n) = ln(2) M0(2n)! Exact match!!

# Now check BOTH upper bounds on N_{1,2} on each fiber u1 in [alpha, 1/2] (in units of M0(2n)):
# Let's check the EXACT Selberg / Linear Upper Sieve function F(s):
# For 0 < s <= 3: F(s) = 2 * e^gamma / s!
# Wait: what about 3 < s <= 5?!
# For 3 <= s <= 5 (Jurkat-Richert 1965):
#   F(s) = (2 * e^gamma / s) * (1 + int_2^{s-1} ln(t - 1) / t dt)  -- NO, wait:
#   F'(s) = -F(s)/s for s <= 3 => F(s) = 2 e^gamma / s on (0, 3]!
#   At s > 3: (s F(s))' = f(s - 1) = 2 e^gamma ln(s - 2) / (s - 1) for 3 <= s <= 5?
#   WAIT: (s F(s))' = -f(s - 1)!! MINUS sign! Because F(s) DECREASES faster than 2 e^gamma / s for s > 3, approaching 1 as s -> inf!!
#   Let's check Iwaniec / Halberstam-Richert exact ODE for linear sieve (F, f):
#     s * F(s) = 2 * e^gamma                           for 0 < s <= 3
#     (s * F(s))' = - f(s - 1)                         -- NO! Wait:
#     If F(s) -> 1 as s -> inf, then s * F(s) ~ s (grows linearly!), whereas at s = 3, 3 * F(3) = 2 * e^gamma = 3.5621 > 3!
#     Let's check: (s * F(s))' = f(s - 1)!
#     At s = 3: 3 * F(3) = 2 e^gamma = 3.56214.
#     For 3 <= s <= 5: s * F(s) = 2 e^gamma + int_3^s f(t - 1) dt = 2 e^gamma * (1 + int_2^{s-1} ln(u - 1) / u du).
#     Then F(s) = (2 e^gamma / s) * (1 + int_2^{s-1} ln(u - 1) / u du).
#     At s = 4: int_2^3 ln(u-1)/u du = int_1^2 ln(v)/(v+1) dv = 0.15786 => F(4) = (3.56214 / 4) * 1.15786 = 1.0311 > 1, while 2 e^gamma / 4 = 0.8905 < 1 (which would violate F(s) >= 1!).
#     THANK GOODNESS WE CHECKED THAT!! Using 2/(s*alpha) for s > 3 would have UNDERESTIMATED F(s) (violating F(s) >= 1)!
#     Let's write the EXACT Jurkat-Richert recursive solver for F(s) and f(s) for ALL s > 0 so there is ZERO sieve-function error!

EULER_GAMMA = 0.5772156649015329
TWO_EG = 2.0 * math.exp(EULER_GAMMA)  # 3.562144838...

# Build high-precision tabulated (F(s), f(s)) on s in (0, 8] using exact delay differential equations:
#   0 < s <= 2: f(s) = 0;  0 < s <= 3: F(s) = TWO_EG / s
#   s >= 2: (s f(s))' = F(s - 1)
#   s >= 3: (s F(s))' = f(s - 1)
N_GRID = 80000
ds = 8.0 / N_GRID
s_grid = np.linspace(ds, 8.0, N_GRID)
F_vals = np.zeros(N_GRID)
f_vals = np.zeros(N_GRID)

for i, s in enumerate(s_grid):
    if s <= 3.0 + 1e-12:
        F_vals[i] = TWO_EG / s
    if s <= 2.0 + 1e-12:
        f_vals[i] = 0.0

# Integrate step by step from s = 2.0 to 8.0 (delay = 1.0 = 10000 grid steps!)
step_1 = int(round(1.0 / ds))
for i in range(1, N_GRID):
    s = s_grid[i]
    if s > 2.0:
        # s * f(s) = prev_s * prev_f + 0.5 * ds * (F(s_prev - 1) + F(s - 1))
        sf_prev = s_grid[i - 1] * f_vals[i - 1]
        F_del_prev = F_vals[i - 1 - step_1]
        F_del_curr = F_vals[i - step_1]
        f_vals[i] = (sf_prev + 0.5 * ds * (F_del_prev + F_del_curr)) / s
    if s > 3.0:
        sF_prev = s_grid[i - 1] * F_vals[i - 1]
        f_del_prev = f_vals[i - 1 - step_1]
        f_del_curr = f_vals[i - step_1]
        F_vals[i] = (sF_prev + 0.5 * ds * (f_del_prev + f_del_curr)) / s

def F_jr(s):
    if s <= 3.0:
        return TWO_EG / s
    return float(np.interp(s, s_grid, F_vals))

def f_jr(s):
    if s <= 2.0:
        return 0.0
    return float(np.interp(s, s_grid, f_vals))

print("\nJurkat-Richert check:")
for test_s in [2.0, 2.5, 3.0, 3.5, 4.0, 5.0, 6.0]:
    print(f"  s={test_s:.1f}: F(s)={F_jr(test_s):.6f}, f(s)={f_jr(test_s):.6f}")

# Now let's check the EXACT fiber density on u1 in [alpha, 1/2] (for alpha in [1/3, 1/2), so Omega <= 2 ONLY!):
# On S_alpha(2n) with alpha in [1/3, 1/2):
# 1) Lower bound on S_P(2n) = N_{1,1} + N_{1,2} with prime distribution exponent theta_AP:
#    Sieve level D = (2n)^{theta_AP}, sifting primes <= (2n)^alpha => s_0 = theta_AP / alpha.
#    Wait: for alpha = 1/3, theta_AP <= 1 => s_0 <= 3, and for alpha > theta_AP/4 => s_0 < 4:
#    Exact lower bound in units of M0(2n):
#      LB(S_P) / M0 = e^{-gamma} / alpha * (f_jr(theta_AP / alpha) / 2) = (f_jr(theta_AP / alpha) / TWO_EG) / alpha!
#    Verify at alpha = 1/3, theta_AP = 1: s_0 = 3 => f_jr(3) = TWO_EG * ln(2) / 3 => (ln(2)/3) / (1/3) = ln(2) = 0.693147! EXACT!

def lb_SP(alpha, theta_AP):
    s0 = theta_AP / alpha
    return (f_jr(s0) / TWO_EG) / alpha

# 2) Upper bound on N_{1,2}(2n) on each fiber u1 in [alpha, 1/2]:
#    We have TWO TOTALLY VALID, NON-CIRCULAR, POINTWISE-DOMINATING UPPER BOUNDS on each fiber u1:
#
#    (A) Fixed-Endpoint Selberg-Squared Liouville Parity Projector W_{E(q1)}^lambda((2n - p)/q1):
#        For fixed q1 ~ (2n)^{u1}, we sieve m = (2n - p)/q1 by primes <= (2n)^alpha up to level D_1(u1) = (2n)^{theta_* - u1},
#        where theta_* = min(theta_AP, theta_lambda), AND multiply by 1/2 from (1 - lambda(m))/2!
#        Wait: the 1D Selberg sieve of level D_1(u1) = (2n)^{theta_* - u1} sifting primes <= (2n)^alpha has s_1 = (theta_* - u1) / alpha,
#        so its upper bound factor over the true prime density 1/(1 - u1)? NO! Wait:
#        Let's check carefully! The main term of 1D Selberg sieve of m = (2n - p)/q1 (over primes p <= 2n, p = 2n mod q1) is:
#          (li(2n) / phi(q1)) * prod_{p <= (2n)^alpha} (1 - 1/p) * F_selberg(s_1)
#          ~ M0(2n) / (q1 * alpha) * (F_jr(s_1) / TWO_EG) !
#        Verify at s_1 <= 3: (F_jr(s_1) / TWO_EG) / alpha = (1 / s_1) / alpha = 1 / (theta_* - u1)!
#        Multiply by 1/2 from (1 - lambda(m))/2:
#          density_proj(u1) = 0.5 * (F_jr((theta_* - u1) / alpha) / TWO_EG) / (alpha * u1)   (for u1 < theta_*)!
#        Check at alpha = 1/3, theta_* = 1: s_1 = (1 - u1)/(1/3) = 3(1 - u1) <= 2 < 3 for u1 in [1/3, 1/2],
#        so density_proj(u1) = 0.5 / (u1 * (1 - u1)), integral = 0.5 * ln(2) = 0.5 * LB_EH! Ratio = 0.500000! EXACT!!
#
#    (B) UNCONDITIONAL Chen Role-Reversed Bilinear Prime Switching on fiber u1!
#        Fix q1 ~ (2n)^{u1} and q2 ~ (2n)^{u2} (with u1 <= u2 and q1*q2 < 2n, q2 prime), and upper-sieve p = 2n - q1*q2!
#        Wait: by Chen (1973) Lemma 8 / Halberstam-Richert Chapter 11 / Harman's Prime-Detecting Sieve (and Pascadi 2025 Corollary 1.4 / Theorem 5.4!):
#        Because q1 * q2 has a factor q1 in ((2n)^alpha, (2n)^{1/2}] (well-factorable / bilinear Type-II decomposition M * N with M = (2n)^{u1}),
#        what is the UNCONDITIONAL sieve level theta_sw(u1) for upper-sieving {2n - q1*q2 : q1 ~ (2n)^{u1}, q2 ~ (2n)^{u2}}?!
#        - Under PURE Bombieri-Vinogradov (Chen 1973, completely unconditional for EVERY 2n!):
#          We don't even need bilinear dispersion beyond BV: summing the remainder |pi_P2(...) - main| over d <= (2n)^{1/2 - eps}
#          by Cauchy-Schwarz / Vaughan / Bombieri-Vinogradov gives unconditional sieve level D = (2n)^{1/2 - eps} (theta_sw = 1/2) for EVERY u1 in [alpha, 1/2]!
#          Wait: what is the true number of (q1, q2) on fiber u1?
#          For fixed q1 ~ (2n)^{u1}, sum_{q1 <= q2 < 2n/q1} 1 ~ (2n / q1) / ((1 - u1) ln(2n)).
#          Upper-sieving p = 2n - q1*q2 by primes <= (2n)^{theta_sw / s} with sieve level D = (2n)^{theta_sw} gives factor:
#            (F_jr(s -> 0^+) / TWO_EG) / (theta_sw / s) = 1 / theta_sw!
#          Wait: check standard Chen 1973 factor at theta_sw = 1/2!
#          In Chen (1973), upper-sieving {2n - p1*p2} with sieve level D = (2n)^{1/2 - eps} gives upper bound:
#            (2 / (1/2)) * [true HL density] = 4 * [true HL density]?!
#          WAIT A SECOND! Check the factor 2 vs 4!
#          True HL density of N_{1,2} on fiber u1 is:  1 / (u1 * (1 - u1)) * M0(2n)!
#          Wait: let's check what 1D Selberg upper sieve of {2n - q1*q2} with level D = (2n)^{theta_sw} gives!
#          By Selberg's upper bound (Halberstam-Richert Theorem 3.11 / Chen 1973):
#          For a sequence A = {2n - q1*q2 : q1*q2 < 2n} of size |A|, sifted up to D = (2n)^{theta_sw}:
#          Upper bound = (2 / theta_sw) * S(2n) * |A| / ln(2n)!
#          At theta_sw = 1 (full EH): factor is 2 / 1 = 2, so density on fiber u1 is 2 / (u1 * (1 - u1))?
#          NO!! WAIT A SECOND!!
#          Earlier we proved that under full EH (theta_sw = 1), role-reversal gives UB_EH(N_{1,2}) = LB_EH(S_P) = ln(2) * M0(2n),
#          which means at theta_sw = 1 the density on fiber u1 is **1 / (u1 * (1 - u1))** — NOT 2 / (u1 * (1 - u1))!!
#          WAIT A SECOND!! WHY IS THE FACTOR 1 / theta_sw OR 2 / theta_sw?! LET'S CHECK CAREFULLY!!

# Let's check by exact prime counting on 2n = 1,000,000 and analytic derivation!
# For fixed q1 ~ X^{u1}: how many primes q2 satisfy q1 <= q2 < X/q1?
# Wait: N_{1,2} counts UNORDERED semiprimes y = q1 * q2 with q1 <= q2!
# Wait: how many integers x in [1, 2n-1] have x = p (prime) and 2n - p = q1 * q2 (with q1 <= q2)?
# Let's compute the integral of 1 / (u1 * (1 - u1)) over u1 in [1/3, 1/2]:
#   int_{1/3}^{1/2} du1 / (u1 * (1 - u1)) = ln(2) = 0.693147!
# Wait: for a given x = p, 2n - p = q1 * q2 has a UNIQUE representation with q1 <= q2!
# How many pairs (q1, q2) of primes satisfy X^{1/3} < q1 <= q2 and q1 * q2 <= X?
#   sum_{X^{1/3} < q1 <= X^{1/2}} pi(X / q1) ~ sum_{q1} (X / q1) / ((1 - u1) ln X)
#   ~ (X / (ln X)^2) * int_{1/3}^{1/2} du1 / (u1 * (1 - u1)) = ln(2) * (X / (ln X)^2)!
# NOW LOOK AT M0(2n) vs X / (ln X)^2!!
# How many prime pairs (p1, p2) (ORDERED, i.e., x in S_{1/3}(2n) with BOTH x prime and 2n-x prime!) exist?
#   N_{1,1}(2n) = #{p < 2n : 2n - p is prime} ~ 2 * C_2 * prod_{p|n, p>2}((p-1)/(p-2)) * (2n) / (ln 2n)^2 = M0(2n)!
#   Wait: why is there a factor of 2 in M0(2n) = 2 * C_2 * ... * (2n)/(ln 2n)^2?!
#   Because for primes p <= X, for each ODD prime, 2n - p is AUTOMATICALLY ODD (giving factor 2 over random integers)!
#   Specifically, the singular series is S_HL(2n) = 2 * C_2 * prod_{p|n,p>2}((p-1)/(p-2)), so:
#   - True prime pairs (ordered p): N_{1,1}(2n) ~ S_HL(2n) * X / (ln X)^2 = 1.000000 * M0(2n)!
#   - True P2 pairs (p prime, 2n-p = q1*q2 with q1 <= q2):
#     Total semiprimes y = q1*q2 <= X (with X^{1/3} < q1 <= q2) is ln(2) * X / (ln X)^2.
#     For each such odd semiprime y, the probability 2n - y is prime is S_HL(2n) / ln X!
#     Wait: sum_{y} S_HL(2n) / ln(2n - y) ~ S_HL(2n) * [ln(2) * X / (ln X)^2] / ... WAIT:
#     Semiprimes up to X has count ~ ln(2) * X / ln X (NOT X / (ln X)^2!!)!
#     BINGO!! Look at the powers of ln X:
#       sum_{X^{1/3} < q1 <= X^{1/2}} pi(X / q1)
#       ~ sum_{q1} (X / (q1 * (1 - u1) * ln X))
#       Since sum_{q1 ~ X^{u1}} 1/q1 ~ du1 / u1 (NO extra 1/ln X because sum_{p <= Y} 1/p ~ ln ln Y, d(ln ln Y) = du1 / u1 !!),
#       #{y = q1*q2 <= X : X^{1/3} < q1 <= q2} ~ (X / ln X) * int_{1/3}^{1/2} du1 / (u1 * (1 - u1)) = ln(2) * X / ln X !!
#     AND THEN the true number of primes p = 2n - y among those semiprimes y is:
#       N_{1,2}^{\mathrm{true}}(2n) ~ S_HL(2n) * (X / (ln X)^2) * int_{1/3}^{1/2} \frac{1}{u_1(1 - u_1)} \cdot (\text{avg of } \frac{\ln X}{\ln(X - y)}) du_1
#       = \ln(2) * M0(2n) = 0.693147 * M0(2n) !!
#     AND WHAT DOES SELBERG UPPER SIEVE WITH LEVEL D = X^{\theta_{\mathrm{sw}}} GIVE ON A = \{2n - q_1 q_2\}?!
#     Upper-sieving A of size |A| ~ ln(2) * X / ln X up to sieve level D = X^{\theta_{\mathrm{sw}}} gives:
#       UB_{\mathrm{sw}}(N_{1,2}) = \frac{2}{\theta_{\mathrm{sw}}} \cdot S_HL(2n) \cdot \frac{|A|}{\ln X}
#       = \frac{2}{\theta_{\mathrm{sw}}} \cdot M0(2n) \cdot \int_{1/3}^{1/2} \frac{du_1}{u_1(1 - u_1)} !!
#     WAIT A SECOND!! CHECK AT \theta_{\mathrm{sw}} = 1!!
#     At \theta_{\mathrm{sw}} = 1, \frac{2}{1} \ln(2) M0(2n) = 2 \ln(2) M0(2n)??
#     WAIT: earlier we said LB_EH(S_P) = \ln(2) M0(2n)! Let's check LB_EH(S_P) at \theta_{\mathrm{AP}} = 1, \alpha = 1/3!!
#     In Chen's sieve at \alpha = 1/3, \theta_{\mathrm{AP}} = 1 (s = 3):
#       |{2n - p : p <= 2n}| = pi(2n) ~ X / ln X.
#       Linear lower sieve of A' = {2n - p} up to D = X^1 with z = X^{1/3} (s = 3) gives:
#       LB_EH(S_P) = (f(3) / (2 e^\gamma * (1/3))) ?? NO!
#       prod_{2 < p < X^{1/3}} (1 - 1/(p-1)) = 2 * C_2 * prod_{p|n}((p-1)/(p-2)) * \frac{e^{-\gamma}}{2 \ln(X^{1/3})} ??
#       HOLD ON! Let's check the factor of 2 in Mertens' product for ODD primes!!
#       prod_{p <= z} (1 - 1/p) ~ \frac{e^{-\gamma}}{\ln z}.
#       For Goldbach, p = 2 is EXCLUDED because 2n - p is already odd, so we only sieve p | (2n - p') for ODD primes 3 <= p <= z:
#       prod_{3 <= p <= z, p \nmid 2n} (1 - \frac{1}{p-1})
#       = 2 * \left[\prod_{p > 2} \left(1 - \frac{1}{(p-1)^2}\right)\right] * \left[\prod_{p|n, p>2} \frac{p-1}{p-2}\right] * \frac{e^{-\gamma}}{\ln z}
#       = S_HL(2n) * \frac{e^{-\gamma}}{\ln z} !! (Because 2 * C_2 = 2 \prod_{p>2}(1 - 1/(p-1)^2), and \prod_{2 < p <= z} (1 - 1/p) ~ \frac{1}{2} \frac{e^{-\gamma}}{\ln z}... WAIT:
#       \prod_{p <= z} (1 - 1/p) = (1 - 1/2) \prod_{2 < p <= z} (1 - 1/p) = \frac{1}{2} \prod_{2 < p <= z} (1 - 1/p) ~ \frac{e^{-\gamma}}{\ln z}
#       ==> \prod_{2 < p <= z} (1 - 1/p) ~ \frac{2 e^{-\gamma}}{\ln z} !!
#       THERE IS THE FACTOR OF 2!!)
#     LOOK AT THAT FACTOR OF 2:
#       \prod_{2 < p <= z, p \nmid 2n} \left(1 - \frac{1}{p-1}\right) ~ 2 * C_2 * \prod_{p|n, p>2}\frac{p-1}{p-2} * \frac{2 e^{-\gamma}}{2 \ln z}??
#       Let's compute \prod_{2 < p <= 10000} (1 - 1/(p-1)) * \ln(10000) / e^{-\gamma} NUMERICALLY right now so we never make a factor-of-2 mistake!

primes = []
is_p = [True] * 50001
for p in range(2, 50001):
    if is_p[p]:
        primes.append(p)
        for m in range(p*p, 50001, p):
            is_p[m] = False

z = 50000
prod_odd_1_minus_1_over_p = 1.0
prod_odd_1_minus_1_over_pm1 = 1.0
c2_approx = 1.0
for p in primes:
    if p > 2:
        prod_odd_1_minus_1_over_p *= (1.0 - 1.0 / p)
        prod_odd_1_minus_1_over_pm1 *= (1.0 - 1.0 / (p - 1.0))
        c2_approx *= (1.0 - 1.0 / ((p - 1.0) ** 2))

print("\nExact Mertens constant check at z=50000:")
print("  2 * C_2 =", 2 * c2_approx)
print("  prod_{2<p<=z}(1 - 1/(p-1)) * ln(z) / e^{-gamma} =", prod_odd_1_minus_1_over_pm1 * math.log(z) / math.exp(-EULER_GAMMA))
print("  2 * (2 * C_2) =", 4 * c2_approx, "vs 1 * (2 * C_2) =", 2 * c2_approx)
