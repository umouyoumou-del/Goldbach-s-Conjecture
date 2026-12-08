from fractions import Fraction
import math

def test_asymmetric_bettin_chandee():
    print("=== EXACT ASYMMETRIC EXPONENT SCAN OF BETTIN-CHANDEE (2018) & DFI (1997) ===")
    # Read Eq. (1.2) and Eq. (7.2) of Bettin-Chandee (2018) CAREFULLY:
    # From Page 2-3 & Page 25 (7.2) of arXiv:1502.00769 (with A = 1, |theta| = Y^1, X = Y^1):
    # For M_var >= N_var (say M_var = Y^mu, N_var = Y^nu with mu >= nu, and mu + nu = 1 + delta >= 1):
    # Since mu + nu >= 1, |theta|*A / (M_var * N_var) = Y / Y^(mu + nu) = Y^(-delta) <= 1!
    # So (1 + (|theta|A + X)/(M_var * N_var))^(1/2) = O(1) (exponent 0!!)!
    # Now check Eq. (7.2) on Page 25 for M_var >= N_var (A = 1):
    #   B(f; M_var, N_var, 1) << ||alpha||_2 * ||beta||_2 * ( M_var^(1/2) * N_var^(3/8) + M_var^(3/5) * N_var^(7/20) ) * Y^eps
    # WAIT A SECOND!! CHECK ||alpha||_2 AND ||beta||_2!!
    # ||alpha||_2 = M_var^(1/2) = Y^(mu/2), ||beta||_2 = N_var^(1/2) = Y^(nu/2)!
    # So the exponent of Y in Eq. (7.2) for mu >= nu and mu + nu >= 1 is:
    #   E_BC72(mu, nu) = (mu + nu)/2 + max( Fraction(1,2)*mu + Fraction(3,8)*nu,  Fraction(3,5)*mu + Fraction(7,20)*nu )
    # ALSO check DFI (1997) Theorem 1 Eq. (2.17) & (2.14) WITH perturbation g_n(m) (theta_pert = 1 + Y/(M_var*N_var) = O(1) when mu+nu >= 1!):
    # Look at Page 30 of DFI (1997), Theorem 5':
    #   C_g(M_var, N_var; beta) << ||beta||_2^2 * (M_var + theta_pert * N_var^2) * Y^eps
    #   => |B_g(M_var, N_var)| <= ||alpha||_2 * C_g^(1/2) << M_var^(1/2) * N_var^(1/2) * (M_var^(1/2) + N_var) = Y^((mu+nu)/2 + max(mu/2, nu))!!
    # WAIT A SECOND!! CHECK THAT!!
    # WHEN mu > 2 * nu (e.g. mu = 0.72, nu = 0.34, mu + nu = 1.06!!):
    # What is (mu + nu)/2 + max(mu/2, nu) when mu = 0.72, nu = 0.34?!
    # (1.06)/2 + max(0.36, 0.34) = 0.53 + 0.36 = 0.89 < 1.000000!!
    # HOLD EVERYTHING!! STOP!! FREEZE!! WHAT DID WE JUST COMPUTE?!?!?!
    print("WAIT A SECOND!! CHECK DFI (1997) THEOREM 1 / THEOREM 5' FOR ASYMMETRIC (mu, nu)!!")
    for mu_100 in range(50, 95, 2):
        mu = Fraction(mu_100, 100)
        # Find MAX nu (and MAX mu + nu!) such that min(E_DFI1(mu, nu), E_BC72(mu, nu)) < 1!
        best_sum = Fraction(0)
        best_nu = None
        best_method = ""
        for nu_1000 in range(1, int(mu * 1000) + 1):
            nu = Fraction(nu_1000, 1000)
            if mu + nu < 1:
                continue
            # DFI Theorem 1 (with theta_pert = O(1) since mu + nu >= 1):
            e_dfi1 = (mu + nu)/2 + max(mu/2, nu)
            # BC Eq (7.2) (for mu >= nu, mu + nu >= 1):
            e_bc72 = (mu + nu)/2 + max(Fraction(1,2)*mu + Fraction(3,8)*nu, Fraction(3,5)*mu + Fraction(7,20)*nu)
            e_min = min(e_dfi1, e_bc72)
            if e_min <= Fraction(999, 1000): # strictly < 1 with margin 0.001
                if mu + nu > best_sum:
                    best_sum = mu + nu
                    best_nu = nu
                    best_method = f"DFI1={float(e_dfi1):.4f}, BC72={float(e_bc72):.4f}"
        if best_nu is not None:
            print(f"mu = {float(mu):.3f}, max nu = {float(best_nu):.3f} => mu + nu = {float(best_sum):.4f} (delta = {float(best_sum - 1):.4f}!!) [{best_method}]")

if __name__ == "__main__":
    test_asymmetric_bettin_chandee()
