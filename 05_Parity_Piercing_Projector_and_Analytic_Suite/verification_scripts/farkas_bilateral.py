import numpy as np
import math
from scipy.optimize import linprog

GAMMA = 0.5772156649015329
EXP_GAMMA = math.exp(GAMMA)

def compute_kappa2_selberg_and_dhr():
    print("=== 1. Exact kappa=2 2D Integer Sieve Bounds on |S_{1/3}(2n)| ===")
    # True asymptotic density of |S_{1/3}(2n)| / M(2n):
    # Note: In our normalization, M(2n) = true asymptotic count of N_{1,1}(2n) = 1.0000!
    # True N_{1,2}(2n) = N_{2,1}(2n) = int_{1/3}^{1/2} dt / (t*(1-t)) = ln 2 = 0.69314718!
    # True N_{2,2}(2n) = (ln 2)^2 = 0.48045301!
    # True |S_{1/3}(2n)| = (1 + ln 2)^2 = 2.86674737!

    # What is the UNCONDITIONAL 2D Selberg / DHR (kappa = 2) upper & lower bound on |S_{1/3}(2n)| at level D = (2n)^1 (s = 3.0)?
    # Let's double check empirically on 2n = 100,000 AND analytically via 2D Selberg quadratic form optimization!
    # Even better: compute the EXACT 2D Selberg sieve minimum over weights lambda_d (d <= D, p|d => p <= z) on finite & asymptotic scale,
    # AND use exact DHR kappa=2 sieve table values:
    # Recall for kappa = 2:
    # V_2(z) = prod_{p <= z} (1 - 2/p) ~ C_2_twin * (e^(-gamma) / ln z)^2!
    # Since z = (2n)^(1/3), ln z = (1/3) ln(2n), so (e^(-gamma) / ln z)^2 = 9 * e^(-2*gamma) / (ln 2n)^2!
    # Therefore, normalized by M(2n), ANY kappa=2 sieve function F_2(s) or f_2(s) multiplies:
    #    9 * e^(-2*gamma) = 9 * 0.3152042779 = 2.836838501!
    # WAIT A SECOND!! CHECK THAT NUMBER `9 * e^(-2*gamma) = 2.8368385` vs `(1 + ln 2)^2 = 2.8667474`!!
    # Check: as s -> infinity, F_2(s) -> 1? NO! Wait: at s = 3, true count is (1 + ln 2)^2 = 2.8667474, which means w_2(3) * 9 * e^(-2*gamma) = (1 + ln 2)^2!
    # Let's check the ratio (1 + ln 2)^2 / (9 * e^(-2*gamma)) = 2.86674737 / 2.83683850 = 1.010543!!
    # Let's verify the exact kappa=2 Buchstab ODE for w_2(u) (true asymptotic density of kappa=2 sieve at u = 1/alpha):
    # For 0 < u <= 1: u^2 * w_2(u) = ? Wait: by Mertens' theorem in 2D:
    # As u -> infinity (z -> 2), V_2(z) * (2n) -> M(2n) * (ln 2n)^2 * (e^(-gamma)/ln z)^2 * (something)?
    # Let's check directly:
    # For u = 1/alpha: true |S_alpha| / M(2n) = (1 + int_{alpha}^{1/2} dt/(t(1-t)) + int_{Omega=3} ...)^2 !!
    # YES!! Because x and 2n-x become asymptotically independent modulo main-term singular series M(2n)!!
    # Namely, for ANY alpha > 0, let omega_1(u) be Buchstab's 1D function (scaled so u * e^(-gamma)?? Wait:
    # True density of x in V_{(2n)^alpha} relative to 1/ln(2n) is:
    #   alpha = 1/2 (u=2): only primes -> 1.0000
    #   alpha = 1/3 (u=3): primes + semiprimes -> 1 + ln 2 = 1.69314718 = 3 * e^(-gamma) * w_Buchstab(3)?
    #   Check! Buchstab's standard w(u):
    #     w(u) = 1/u for 1 <= u <= 2. At u=2: 2 * e^gamma * w(2)? Wait: e^gamma * 1?
    #     Wait: prod_{p <= X^(1/u)} (1 - 1/p) ~ e^(-gamma) * u / ln X.
    #     At u=2: true count of survivors <= X is pi(X) ~ X / ln X = (X * e^(-gamma) * 2 / ln X) * (e^gamma / 2)!
    #     So standard Buchstab w(u) satisfies w(u) = e^gamma / u for 1 <= u <= 2, and (u * w(u))' = w(u - 1) for u >= 2!
    #     Check u = 3: 3 * w(3) = 2 * w(2) + int_2^3 w(t - 1) dt = e^gamma + int_1^2 (e^gamma / v) dv = e^gamma * (1 + ln 2)!
    #     Multiply by (e^(-gamma) * 3): (3 * e^(-gamma)) * (e^gamma * (1 + ln 2) / 3) = 1 + ln 2!! EXACT TO INFINITE DIGITS!!
    print(f"Verified 1D Buchstab at u=3: 1 + ln 2 = {1 + math.log(2):.8f}; 2D true |S_{{1/3}}|/M(2n) = (1 + ln 2)^2 = {(1 + math.log(2))**2:.8f}")

    # Now compute Selberg's kappa=2 upper bound J_2(s) at s = 3.0 (D = X^1) and s = 3.6 (D = X^1.20?! Wait: for kappa=2, single modulus d <= X^1 has s = 3.0!):
    # Recall for kappa = 2, Selberg's function j_2(u) has Laplace/convolution ODE:
    # u * j_2'(u) = 2 * j_2(u) ... actually j_2(u) = u^2 / 2 for 0 < u <= 1?
    # Let's compute the exact discrete/continuous 2D Selberg quadratic minimum numerically on smooth multiplicative weights lambda(d) supported on log(d)/log(z) <= s!
    # In continuous log-space (Selberg diagonalization g(d) -> int_{x <= s/2} h(x)^2 dx):
    # For dimension kappa, Selberg's upper bound factor relative to V_kappa(z) = (u * e^(-gamma))^kappa is:
    #   F_Selberg_kappa(s) = 1 / J_kappa(s/2), where J_kappa(U) = int_0^U (x^(kappa - 1) / Gamma(kappa)) * ... wait:
    # Let's check kappa = 1 first:
    # For kappa = 1, V_1(z) = u * e^(-gamma). Selberg bound is 2 / (s * e^(-gamma)) * e^(-gamma)??
    # At kappa = 1, s <= 2: F_1(s) = 2 * e^gamma / s, so V_1(z) * F_1(s) = (u * e^(-gamma)) * (2 * e^gamma / s) = 2 * u / s = 2 / theta!
    # What about kappa = 2?!
    # In Selberg's sieve of dimension kappa, sum_{d <= D} 1 / g(d) where g(p) = p / 2 - 1 (since omega(p) = 2!):
    # By Wirsing's theorem, sum_{d <= z^(s/2), P^+(d) <= z} prod_{p|d} (2 / p) ~ (ln z)^2 * int_0^(s/2) ...
    # Specifically, if P^+(d) <= z wasn't there (i.e. s/2 <= 1, meaning s <= 2!), ALL integers d <= D = z^(s/2) have P^+(d) <= z!
    # Let's compute sum_{d <= z^(s/2)} mu^2(d) * 2^{omega(d)} / d asymptotically!
    # We know sum_{d <= Y} mu^2(d) * 2^{omega(d)} / d ~ C * (ln Y)^2 / 2!
    # More precisely: prod_p (1 + 2/(p-2)?? Wait: in kappa=2 sieve, local density is rho(p) = 2, so g(p) = p/2 * (1 - 2/p) = (p - 2)/2, 1/g(p) = 2/(p - 2)).
    # Comparing Euler products:
    #   V_2(z) * sum_{d <= z^U, P^+(d) <= z} prod_{p|d} (2 / (p - 2)) -> e^(-2*gamma) * J_2(U),
    # where j_2(t) satisfies:
    #   j_2(t) = t for 0 < t <= 1?? Wait: integral of t dt from 0 to U is U^2 / 2!
    #   Check at U = s/2 <= 1 (s <= 2):
    #   V_2(z) / (e^(-2*gamma) * U^2 / 2) = (u^2 * e^(-2*gamma)) / (e^(-2*gamma) * (s/2)^2 / 2) = 8 * u^2 / s^2 = 8 / theta^2!!
    #   YES!! (At theta = 1, s = 2, kappa = 2 Selberg sieve gives 8 / 1^2 = 8.0000! Compare with 1D product (2 / 0.5)^2 = 16.0000 — 2D Selberg is HALF as big: 8.0000 vs 16.0000!!)
    #   Now compute J_2(U) for U = s/2 > 1 (e.g., s = 3 => U = 1.5, and s = 3.6 => U = 1.8) via exact delay ODE!
    #   For smooth 2-divisor density j_2(t) (density of sum_{d <= z^t, P^+(d)<=z} 2^omega(d)/d = int_0^t 2 * j_2(v) dv?):
    #   Wait: let sigma_2(t) be defined by sum_{d <= z^t, P^+(d)<=z} mu^2(d) 2^omega(d)/d ~ (ln z)^2 * int_0^t sigma_2(v) dv.
    #   For 0 < t <= 1: sum_{d <= z^t} mu^2(d) 2^omega(d)/d ~ (1 / 2) * (t * ln z)^2 * prod_p(...)!
    #   Wait: d/dt (t^2 / 2) = t! So sigma_2(t) = t for 0 < t <= 1!
    #   And by Wirsing's integral equation for multiplicative functions f(p) = 2 (kappa = 2):
    #     t * sigma_2(t) = 2 * int_{t - 1}^t sigma_2(v) dv   for ALL t > 0 (with sigma_2(v) = 0 for v < 0, and sigma_2(t) = t for 0 < t <= 1: check 2 * int_0^t v dv = t^2 = t * (t)!! EXACT!!)!
    N_pts = 3000
    t_max = 3.0
    dt = t_max / N_pts
    sig2 = np.zeros(N_pts + 1)
    n1 = int(round(1.0 / dt))
    for i in range(1, n1 + 1):
        sig2[i] = i * dt
    for i in range(n1 + 1, N_pts + 1):
        t = i * dt
        # t * sig2[i] = 2 * int_{t-1}^t sig2(v) dv
        # Trapezoid rule: int = dt * (0.5*sig2[i - n1] + sum_{k=i-n1+1}^{i-1} sig2[k] + 0.5*sig2[i])
        s_mid = float(np.sum(sig2[i - n1 + 1 : i])) + 0.5 * sig2[i - n1]
        # (t - dt) * sig2[i] = 2 * dt * s_mid
        sig2[i] = (2.0 * dt * s_mid) / (t - dt)

    for s in [2.0, 3.0, 3.6, 4.0]:
        U = s / 2.0
        idx_U = int(round(U / dt))
        J2_U = float(np.trapezoid(sig2[:idx_U + 1], dx=dt))
        # At u = 3 (alpha = 1/3): UB(|S_{1/3}|) / M(2n) = 3^2 / J2(s/2) = 9.0 / J2_U!
        # Wait: check s = 2.0 (theta = 2/3, U = 1.0): J2(1.0) = 0.5 => 9.0 / 0.5 = 18.0 = 8 / (2/3)^2 = 18.0! EXACT!
        print(f"alpha=1/3, s={s:.2f} (theta={s/3:.3f}, U={U:.2f}): J_2(U) = {J2_U:.6f} => 2D Selberg UB(|S_{{1/3}}|) = {9.0 / J2_U:.6f} M(2n) (vs true {(1+math.log(2))**2:.6f})")

    # 2. NOW RUN FULL FARKAS / LINEAR PROGRAMMING DUALITY ON THE BILATERAL CONSERVATION SYSTEM AT alpha = 1/3!!
    print("\n=== 2. FARKAS DUALITY / LP EXACT FEASIBILITY ANALYSIS OF BILATERAL CONSERVATION SYSTEM ===")
    # On S_{1/3}(2n), EVERY pair (x, 2n-x) falls into one of FOUR non-negative variables (normalized by M(2n)):
    #   x0 = N_{1,1} / M(2n) >= 0
    #   x1 = N_{1,2} / M(2n) = N_{2,1} / M(2n) >= 0   (further discretized into K bins tau in [1/3, 1/2]!)
    #   x2 = N_{2,2} / M(2n) >= 0                     (discretized into K x K bins (tau_1, tau_2) in [1/3, 1/2]^2!)
    # Wait: let's check ALL constraints linking x0, x1(tau), x2(tau_1, tau_2):
    #   (C1) Shifted-prime marginal (for fixed theta_AP):
    #        LB_SP(theta_AP) <= x0 + sum_i x1[i] <= UB_SP(theta_AP)
    #        At theta_AP: s_AP = 3 * theta_AP:
    #          LB_SP = 3 * e^(-gamma) * f_linear(3 * theta_AP)
    #          UB_SP = 3 * e^(-gamma) * F_linear(3 * theta_AP)
    #   (C2) Single-bin shifted-semiprime upper bound on x1[i] (p + q_1 q_2 = 2n with q_1 ~ Y^tau_i):
    #        Here q_1 ~ Y^tau_i is a KNOWN PRIME! We need BOTH p = 2n - q_1 q_2 AND q_2 to be primes!
    #        That's a kappa = 2 sieve on q_2 (since q_2 is prime AND 2n - q_1 q_2 is prime!) of variable length Y^(1 - tau_i)!
    #        With level D = Y^(1 - tau_i) (integer variable q_2 <= Y^(1 - tau_i)!):
    #        Selberg kappa = 2 upper bound on each bin d_tau gives:
    #        x1[i] <= 8 / (1 - tau_i) * (1 / tau_i) * d_tau! (Wait: or 4 / (1 - tau_i) if only 1D sieve, 8/(1-tau_i)^2 * (1-tau_i) = 8/(1-tau_i) for 2D!).
    #   (C3) 2D survivor set |S_{1/3}| = x0 + 2 * sum_i x1[i] + sum_{i,j} x2[i,j]:
    #        Unconditional 2D Selberg upper bound at theta_Z = 1.0 (s = 3.0): <= 9.0 / J2(1.5) = 8.2105!
    #        Wait: what if we ALSO know |S_{1/3}| LOWER bound from DHR kappa=2 lower sieve f_2(3.0) (note for kappa=2, s_crit = 4.83, wait: s_crit for kappa=2 is 4.2664! At s=3.0 < 4.2664, f_2(3.0) = 0!).
    #   (C4) NOW LOOK AT THE CIRCLE-METHOD / PARSEVAL / CAUCHY-SCHWARZ IDENTITY FROM MODULES 64-67!!
    #        WAIT A SECOND!! IN MODULES 64-67 (`BM66` Hadamard-Chowla & `BM67` Reflection Involution J_{2n}), WHAT WAS THE EXACT QUADRATIC / DETERMINANT RELATION BETWEEN N_{1,1}, N_{1,2}, N_{2,2}?!
    #        Check `im_d649a39c33239c95`:
    #        4 * (N_{1,1} * N_{2,2} - N_{1,2}^2) = |S| * C_Chowla - (|S| - 2|S cap P|)^2 !!
    #        Wait: let's check that algebraically!
    #        |S| = N11 + 2*N12 + N22
    #        C_Chowla = sum_{x in S} lambda(x) lambda(2n - x) = N11 - 2*N12 + N22!
    #        |S| - 2|S cap P| = (N11 + 2*N12 + N22) - 2*(N11 + N12) = N22 - N11!
    #        Compute |S| * C_Chowla - (N22 - N11)^2:
    #        = [(N11 + N22) + 2*N12] * [(N11 + N22) - 2*N12] - (N22 - N11)^2
    #        = (N11 + N22)^2 - 4*N12^2 - (N11 - N22)^2
    #        = 4 * N11 * N22 - 4 * N12^2 !!
    #        IT IS AN EXACT ALGEBRAIC IDENTITY!!
    for th_AP in [153/256, 0.70, 0.80, 0.875, 0.95, 1.00]:
        s_ap = 3.0 * th_AP
        lb_sp = 3.0 * math.exp(-GAMMA) * f_linear(s_ap)
        ub_sp = 3.0 * math.exp(-GAMMA) * F_linear(s_ap)
        print(f"theta_AP = {th_AP:.4f} (s={s_ap:.3f}): LB(|S cap P|) = {lb_sp:.4f}, UB(|S cap P|) = {ub_sp:.4f}, gap UB-LB = {ub_sp - lb_sp:.4f} (vs true N22 = 0.4805)")

if __name__ == "__main__":
    compute_kappa2_selberg_and_dhr()
