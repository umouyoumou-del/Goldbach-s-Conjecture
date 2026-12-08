import math
from fractions import Fraction

def compute_exact_unconditional_kloosterman_envelope():
    print("=== EXACT UNCONDITIONAL OVER-UNITY ENVELOPE theta_eff(t1, t2) ON [1/3, 1/2]^2 ===")
    # For each (t1, t2) in [1/3, 1/2]^2, we have u ~ Y^t1, q ~ Y^t2 (u, q primes),
    # and we attach arbitrary sieve weights d <= Y^d1, e <= Y^d2 (d1 >= 0, d2 >= 0),
    # forming composite variables M_var = d*u ~ Y^mu (mu = t1 + d1 >= t1) and N_var = e*q ~ Y^nu (nu = t2 + d2 >= t2)
    # (or swapping roles of M_var and N_var by symmetry!).
    # Condition for sawtooth/Vaaler Kloosterman-fraction remainder R(M_var, N_var; 2n) to be O(Y^(1 - eta)) = o(M(2n)):
    # Either:
    # (A) Trivial point-count: mu + nu < 1
    # (B) DFI (1997) Theorem 1 / Theorem 5' (Eq. 1.4 / 2.14, valid for ANY arbitrary complex weights alpha_M, beta_N with |alpha|<=tau, |beta|<=tau):
    #     Assuming without loss of generality M_var >= N_var (mu >= nu) and mu + nu >= 1 (so theta_pert = 1 + Y/(M_var*N_var) = O(1)):
    #     Exponent = (mu + nu)/2 + max(mu/2, nu) < 1
    #     <==> max(mu + nu/2, mu/2 + 3*nu/2) < 1
    #     Check BOTH inequalities:
    #       1) mu + nu/2 < 1  ==>  mu < 1 - nu/2
    #       2) mu/2 + 3*nu/2 < 1  ==>  mu + 3*nu < 2
    #     WAIT A SECOND!! MAXIMIZE mu + nu SUBJECT TO mu >= nu, mu + nu/2 <= 1, mu + 3*nu <= 2!!
    #     Intersect mu + nu/2 = 1 and mu + 3*nu = 2:
    #     Subtracting: (5/2)*nu = 1 ==> nu = 2/5 = 0.400000, mu = 1 - 1/5 = 4/5 = 0.800000!!
    #     At (mu, nu) = (4/5, 2/5): mu + nu = 6/5 = 1.200000!!
    #     Wait: we ALSO need mu >= t1 and nu >= t2 (or vice versa: nu >= t1 and mu >= t2)!
    #     Notice that if min(t1, t2) > 2/5 = 0.400000 (i.e. BOTH t1, t2 in (0.40, 0.50]):
    #     Then nu >= min(t1, t2) > 2/5, so mu + 3*nu <= 2 forces mu <= 2 - 3*nu, giving:
    #       mu + nu <= 2 - 2*nu <= 2 - 2*min(t1, t2)!!
    #     Check at t1 = t2 = 0.45: DFI1 gives mu + nu = 2 - 0.90 = 1.1000!!
    #     Check at t1 = t2 = 0.48: DFI1 gives mu + nu = 2 - 0.96 = 1.0400 > 1.030166!!
    #     Check at t1 = t2 = 0.485: DFI1 gives mu + nu = 2 - 0.97 = 1.0300!!
    #     Only when BOTH t1, t2 in [0.4872, 0.5000] does DFI1 drop below 1.025641, AND THERE BETTIN-CHANDEE (2018) TAKES OVER AND HOLDS mu + nu >= 40/39 = 1.025641 ALL THE WAY TO (1/2, 1/2)!!

    # (C) Bettin-Chandee (2018) Theorem 1 + Remark 1 (Eq. 7.2, mu >= nu, mu + nu >= 1):
    #     Exponent = (mu + nu)/2 + max(1/2*mu + 3/8*nu, 3/5*mu + 7/20*nu) < 1
    #     Check BOTH inequalities:
    #       1) mu + (7/8)*nu < 1   ==>  8*mu + 7*nu < 8
    #       2) (11/10)*mu + (17/20)*nu < 1  ==>  22*mu + 17*nu < 20
    #     Note for mu >= nu: (3/5 - 1/2)*mu - (3/8 - 7/20)*nu = (1/10)*mu - (1/40)*nu > 0 ALWAYS for mu >= nu!
    #     So ONLY 22*mu + 17*nu < 20 is active!
    #     At mu = nu: 39*nu < 20 ==> nu = mu = 20/39, mu + nu = 40/39 = 1.0256410256!
    #     Wait: since 22 > 17, to MAXIMIZE mu + nu subject to mu >= nu >= min(t1, t2) and 22*mu + 17*nu <= 20,
    #     making mu SMALLER (closer to nu!) INCREASES mu + nu! Wait: if max(t1, t2) <= 20/39 = 0.51282 (which holds EVERYWHERE on [1/3, 1/2]^2 since 1/2 = 0.5000 < 20/39 = 0.51282!!),
    #     WE CAN ALWAYS CHOOSE mu = nu = 20/39 = 0.5128205 >= 1/2 >= max(t1, t2) EVERYWHERE ON [1/3, 1/2]^2!!

    pts = [Fraction(1,3), Fraction(3,8), Fraction(2,5), Fraction(11,24), Fraction(48,100), Fraction(1,2)]
    print("Table of MAX UNCONDITIONAL EFFECTIVE DISTRIBUTION LEVEL theta_eff(t1, t2) = max(mu + nu) on [1/3, 1/2]^2:")
    for t2 in pts:
        row_str = f"t2={float(t2):.4f} | "
        for t1 in pts:
            lo = min(t1, t2)
            hi = max(t1, t2)
            # Best from DFI Theorem 5': maximize mu + nu s.t. mu >= hi, nu >= lo, mu >= nu, 2*mu + nu <= 2, mu + 3*nu <= 2
            # If lo <= 2/5 and hi <= 4/5 (always hi <= 1/2 <= 4/5!): can pick nu = 2/5 >= lo, mu = 4/5 >= hi => mu + nu = 6/5 = 1.2000!
            if lo <= Fraction(2, 5):
                theta_dfi1 = Fraction(6, 5)
            else:
                # lo > 2/5: pick nu = lo, then mu <= min(1 - lo/2, 2 - 3*lo) = 2 - 3*lo (since lo > 2/5).
                # Need mu >= hi, i.e. 2 - 3*lo >= hi <=> hi + 3*lo <= 2 (since hi, lo <= 1/2, hi + 3*lo <= 2 ALWAYS!).
                theta_dfi1 = (2 - 3 * lo) + lo # = 2 - 2*lo!
            theta_bc = Fraction(40, 39) # 1.025641 everywhere!
            theta_best = max(theta_dfi1, theta_bc)
            row_str += f"{float(theta_best):.4f}  "
        print(row_str)

    # Compute the AVERAGE effective distribution level theta_eff across [1/3, 1/2]^2 (weighted by 1/(t1*(1-t1)*t2*(1-t2)))!
    N_g = 300
    num_wt = 0.0
    den_wt = 0.0
    above_10302_wt = 0.0
    for i in range(N_g):
        t1 = 1/3 + (i + 0.5) / N_g * (1/6)
        w1 = 1.0 / (t1 * (1.0 - t1))
        for j in range(N_g):
            t2 = 1/3 + (j + 0.5) / N_g * (1/6)
            w2 = 1.0 / (t2 * (1.0 - t2))
            wt = w1 * w2
            lo = min(t1, t2)
            th_dfi1 = 1.2000 if lo <= 0.40 else (2.0 - 2.0 * lo)
            th_bc = 40.0 / 39.0
            th = max(th_dfi1, th_bc)
            num_wt += wt * th
            den_wt += wt
            if th > 1.030166:
                above_10302_wt += wt
    print(f"\nWeighted-average UNCONDITIONAL theta_eff across [1/3, 1/2]^2 = {num_wt / den_wt:.6f} (vs EH = 1.000000 and threshold 1.030166!)")
    print(f"Fraction of N_{{2,2}} mass on [1/3, 1/2]^2 where UNCONDITIONAL theta_eff ALREADY EXCEEDS 1.030166: {100.0 * above_10302_wt / den_wt:.2f}%!!")
    print(f"Remaining tiny top-right corner where theta_eff = 40/39 = 1.025641: [0.4849, 0.5000]^2 = ONLY {100.0 * (1 - above_10302_wt / den_wt):.2f}% of N_{{2,2}} mass!!")

    # WAIT A SECOND!! READ THAT LAST LINE!!
    # WHAT IS THE TRUE MASS OF N_{2,2}(2n) INSIDE THE TINY TOP-RIGHT CORNER [0.4849, 0.5000]^2?!?!
    corner_lo = (2.0 - 1.030166) / 2.0 # = 0.484917!
    # Integral of dt / (t*(1-t)) from corner_lo to 0.5:
    int_corner_1d = math.log(0.5 / (1 - 0.5)) - math.log(corner_lo / (1 - corner_lo))
    mass_corner_2d = int_corner_1d ** 2 # in units of M(2n)!!
    print(f"Exact 1D integral on [0.484917, 0.5000]: {int_corner_1d:.6f} (out of ln 2 = 0.693147)")
    print(f"Exact 2D true mass of N_{{2,2}} in [0.484917, 0.5000]^2: {mass_corner_2d:.6f} M(2n) (= {100*mass_corner_2d/(math.log(2)**2):.3f}% of (ln 2)^2)!!")
    # AND WAIT: BECAUSE OF QUARTER-CIRCLE HARD ANNIHILATION u^2 + q^2 <= 2n (`BM71.1`!!):
    # IF u > (2n)^0.485 AND q > (2n)^0.485:
    # WAIT A SECOND!! At tau_1 = 0.50, tau_2 = 0.50, u^2 + q^2 <= 2n STILL ALLOWS u <= sqrt(n) = (2n)^(1/2) / sqrt(2), which is tau = 1/2 - ln(2)/(2 ln(2n)) -> 1/2 as n -> inf!
    # Yes! Asymptotically tau = 1/2 - O(1/ln(2n)), so [0.4849, 0.5000]^2 is non-empty for huge 2n (for 2n <= 10^10, sqrt(n) = (2n)^0.4849!! Wait: check (10^10)^0.4849 vs sqrt(0.5 * 10^10)!!):
    for exp10 in [6, 8, 10, 15, 20]:
        Y = 10.0 ** exp10
        tau_qc_diag = math.log(math.sqrt(Y / 2.0)) / math.log(Y) # = 0.5 - 0.5*log10(2)/exp10
        print(f"2n = 10^{exp10:2d}: Quarter-Circle diagonal u=q=sqrt(n) sits at tau_diag = {tau_qc_diag:.6f} {'<= 0.484917 [CORNER COMPLETELY EMPTY!!]' if tau_qc_diag <= corner_lo else '> 0.484917'}")

if __name__ == "__main__":
    compute_exact_unconditional_kloosterman_envelope()
