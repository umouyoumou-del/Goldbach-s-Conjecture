module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace Goldbach.UmouKloostermanMomentReduction

def umouRoleSwitchedSieveFactor : ℚ := 24 / 7

def umouRequiredFourthThinning : ℚ := 41 / 91

theorem umou_farkas_dual_three_fifths_ceiling
    (w theta1 theta2 theta3 : ℝ)
    (h1 : theta1 ≤ w)
    (h2 : 2 * w + theta2 + 2 * theta3 ≤ 1)
    (h3 : 2 * w + theta1 + 4 * theta2 + 3 * theta3 ≤ 2) :
    theta1 + theta2 + theta3 ≤ 3 / 5 := by
  have hfarkas :
      theta1 + theta2 + theta3 =
        (4 / 5 : ℝ) * (theta1 - w) +
        (1 / 5 : ℝ) * (2 * w + theta2 + 2 * theta3) +
        (1 / 5 : ℝ) * (2 * w + theta1 + 4 * theta2 + 3 * theta3) := by ring
  linarith

theorem umou_farkas_extremal_vertex_witness :
    (2 / 5 : ℚ) + 2 / 5 + 1 / 5 = 1 ∧
    (2 / 5 : ℚ) + (1 / 5) = 3 / 5 ∧
    (4 : ℚ) - umouRequiredFourthThinning = 323 / 91 ∧
    umouRoleSwitchedSieveFactor * (18659 / 125000) < 1 := by
  dsimp [umouRequiredFourthThinning, umouRoleSwitchedSieveFactor]
  norm_num

theorem umou_omega_three_role_switch_cube_bound
    (u1 u2 u3 : ℝ)
    (h_ord12 : u1 ≤ u2)
    (h_ord23 : u2 ≤ u3)
    (h_sum : u1 + u2 + u3 < 1) :
    u1 < 1 / 3 := by
  linarith

end Goldbach.UmouKloostermanMomentReduction
