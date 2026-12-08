#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
parity_sign_lab.py
==================
解析数论“整数奇偶正负号与破奇偶算子研究”精确有理数科研库与命令行工具。

核心特性（纯 Python 3 标准库实现，零第三方依赖）：
1. 精确算术符号引擎 (ArithmeticSignEngine)：
   - 线性筛预计算 [1, X] 上的素因子总重数 Ω(n)、不同素因子个数 ω(n)、
     Liouville 奇偶符号 λ(n) = (-1)^Ω(n)、Möbius 函数 μ(n)、von Mangoldt 函数 Λ(n)，
     以及奇/偶素因子投影算子 Π_odd(n) = (1 - λ(n))/2、Π_even(n) = (1 + λ(n))/2。
2. 精确有理数 Q 上的 Selberg 镜像反例自动合成器 (synthesize_selberg_mirror)：
   - 基于 fractions.Fraction 精确 Gauss-Jordan RREF 与 Bland 规则两阶段有理单纯形法，
     在 [2, X] 上自动构造非负有理镜像权重对 (w^+, w^-)：
       * supp(w^+) ⊆ {n : λ(n) = +1}（Ω(n) 为偶，如半素数 p1*p2 或四素积）
       * supp(w^-) ⊆ {n : λ(n) = -1}（Ω(n) 为奇，如素数 p 或三素积）
       * ∑_{n=2}^X w^+(n) = ∑_{n=2}^X w^-(n) = 1
       * ∀ d ∈ D, ∑_{d|n} w^+(n) - ∑_{d|n} w^-(n) = 0（同时支持算术级数 n ≡ a (mod q) 完全匹配）
3. 破奇偶算子自动试金石测试台 (audit_operators)：
   - 对比评测 (F1)~(F6) 六类典型泛函在 Selberg 镜像对 (w^+, w^-) 上的奇偶分离度 Δ(T) = |T(w^+) - T(w^-)|。
4. 锁 B 第二阶段（高频顶带 α ∈ (141/1000, 13/84] 单峰阻断区）保号 Möbius 阻尼耦合实验
   (phase2_mollifier_spike_experiment / Path 2C: Mollified Parity-Sign Coupling Attack)：
   - 验证截断 Möbius 卷积系数 a_Z(k) = ∑_{d|k, d<=Z} μ(d) 在 2 <= k <= Z 上精确恒等于 0
     （对比无符号 |μ(d)| 给出 2^{ω(k)} >= 2）；
   - 在临界线高频采样网格 t ∈ [T, 2T] 上提取 |D_N(1/2+it)| 前 5% 极端尖峰点集 W_spike，
     实测解耦消号上界与保号耦合乘积 |M_Z D_N|^2 |D_N|^2 的峰值压缩比及反相关系数 Corr(|D_N|, |M_Z|) < 0。
5. Lean 4.36 形式化证书代码导出器 (export_lean_certificate / --export-lean)：
   - 将精确有理数镜像反例导出为可直接由 decide / norm_num 机械验证的 Lean 4.36 源码。
"""

from __future__ import annotations

import argparse
import cmath
import json
import math
import sys
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple, Union


# ============================================================================
# 一、精确算术符号引擎 (Exact Arithmetic Sign Engine)
# ============================================================================

class ArithmeticSignEngine:
    """[1, X] 上核心乘性算术函数与奇偶投影算子的精确预计算引擎。"""

    def __init__(self, X: int) -> None:
        if X < 2:
            raise ValueError(f"截断上界 X 必须 >= 2，当前收到 X={X}")
        self.X: int = int(X)
        n_len = self.X + 1

        self.primes: List[int] = []
        self.spf: List[int] = [0] * n_len          # 最小素因子
        self.big_omega: List[int] = [0] * n_len    # Ω(n): 素因子重数和
        self.little_omega: List[int] = [0] * n_len # ω(n): 不同素因子数
        self.liouville: List[int] = [1] * n_len    # λ(n) = (-1)^Ω(n)
        self.mobius: List[int] = [0] * n_len       # μ(n)
        self.prime_power_base: List[int] = [0] * n_len  # 若 n=p^k (k>=1) 则记录 p，否则为 0
        self.von_mangoldt: List[float] = [0.0] * n_len  # Λ(n)

        self.mobius[1] = 1
        self.liouville[1] = 1
        self.big_omega[1] = 0
        self.little_omega[1] = 0

        # O(X) 欧拉线性筛同时计算 Ω(n), ω(n), λ(n), μ(n)
        for i in range(2, n_len):
            if self.spf[i] == 0:
                self.spf[i] = i
                self.primes.append(i)
                self.big_omega[i] = 1
                self.little_omega[i] = 1
                self.liouville[i] = -1
                self.mobius[i] = -1
            for p in self.primes:
                ip = i * p
                if ip > self.X:
                    break
                self.spf[ip] = p
                self.big_omega[ip] = self.big_omega[i] + 1
                self.liouville[ip] = -self.liouville[i]
                if i % p == 0:
                    self.little_omega[ip] = self.little_omega[i]
                    self.mobius[ip] = 0
                    break
                else:
                    self.little_omega[ip] = self.little_omega[i] + 1
                    self.mobius[ip] = -self.mobius[i]

        # 填充 von Mangoldt Λ(n): 仅在素数幂 p^k 上取 ln(p)
        for p in self.primes:
            pk = p
            ln_p = math.log(p)
            while pk <= self.X:
                self.prime_power_base[pk] = p
                self.von_mangoldt[pk] = ln_p
                pk *= p

    def pi_odd(self, n: int) -> Fraction:
        """奇素因子重数投影算子 Π_odd(n) = (1 - λ(n)) / 2 ∈ {0, 1}。"""
        self._check_range(n)
        return Fraction(1 - self.liouville[n], 2)

    def pi_even(self, n: int) -> Fraction:
        """偶素因子重数投影算子 Π_even(n) = (1 + λ(n)) / 2 ∈ {0, 1}。"""
        self._check_range(n)
        return Fraction(1 + self.liouville[n], 2)

    def factorize(self, n: int) -> List[Tuple[int, int]]:
        """返回 n 的标准素因子分解 [(p1, e1), (p2, e2), ...]。"""
        self._check_range(n)
        if n <= 1:
            return []
        factors: List[Tuple[int, int]] = []
        cur = n
        while cur > 1:
            p = self.spf[cur]
            cnt = 0
            while cur % p == 0:
                cur //= p
                cnt += 1
            factors.append((p, cnt))
        return factors

    def format_factorization(self, n: int) -> str:
        """格式化整数的素因子分解表达式。"""
        if n == 1:
            return "1"
        parts = []
        for p, e in self.factorize(n):
            parts.append(f"{p}^{e}" if e > 1 else f"{p}")
        return "·".join(parts)

    def snapshot_row(self, n: int) -> Dict[str, Union[int, float, str]]:
        """返回单个整数 n 的完整算术符号快照。"""
        self._check_range(n)
        return {
            "n": n,
            "factors": self.format_factorization(n),
            "Omega": self.big_omega[n],
            "omega": self.little_omega[n],
            "lambda": self.liouville[n],
            "mu": self.mobius[n],
            "Lambda": round(self.von_mangoldt[n], 10),
            "prime_power_base": self.prime_power_base[n],
            "Pi_odd": int(self.pi_odd(n)),
            "Pi_even": int(self.pi_even(n)),
        }

    def binary_liouville_correlation(self, two_n: int) -> Dict[str, int]:
        """
        计算偶数 2n 的二元加性反射奇偶通道分解：
          C_λ(2n) = ∑_{k=1}^{2n-1} λ(k) λ(2n - k)
        以及 奇+奇 (λ=-1,λ=-1)、偶+偶 (λ=+1,λ=+1)、奇+偶 (符号相反) 三通道精确计数。
        """
        if two_n < 2 or two_n - 1 > self.X:
            raise ValueError(f"2n={two_n} 需要满足 2 <= 2n <= X+1 ({self.X + 1})")
        odd_odd = 0
        even_even = 0
        odd_even = 0
        c_lambda = 0
        for k in range(1, two_n):
            lk = self.liouville[k]
            lm = self.liouville[two_n - k]
            c_lambda += lk * lm
            if lk == -1 and lm == -1:
                odd_odd += 1
            elif lk == 1 and lm == 1:
                even_even += 1
            else:
                odd_even += 1
        return {
            "two_n": two_n,
            "C_lambda": c_lambda,
            "odd_odd": odd_odd,
            "even_even": even_even,
            "odd_even": odd_even,
            "total_pairs": two_n - 1,
        }

    def _check_range(self, n: int) -> None:
        if not (1 <= n <= self.X):
            raise ValueError(f"整数 n={n} 超出预计算范围 [1, {self.X}]")


# ============================================================================
# 二、精确有理数 Q 上的 Gauss-Jordan 与 Bland 两阶段单纯形求解器
# ============================================================================

def _rref_rational(
    A: List[List[Fraction]],
    b: List[Fraction],
) -> Tuple[List[List[Fraction]], List[Fraction], List[int]]:
    """
    在精确有理数域 Q 上对增广矩阵 [A | b] 执行 Gauss-Jordan 化简行阶梯形 (RREF)。
    返回消去冗余行后的 (A_reduced, b_reduced, pivot_cols)，并保证每行 b_reduced[i] >= 0。
    若线性方程组本身在 Q 上无解，则抛出 ValueError。
    """
    if not A:
        return [], [], []
    num_rows = len(A)
    num_cols = len(A[0])
    mat = [row[:] + [b[i]] for i, row in enumerate(A)]

    pivot_row = 0
    pivot_cols: List[int] = []
    for col in range(num_cols):
        if pivot_row >= num_rows:
            break
        sel = None
        for r in range(pivot_row, num_rows):
            if mat[r][col] != 0:
                sel = r
                break
        if sel is None:
            continue
        mat[pivot_row], mat[sel] = mat[sel], mat[pivot_row]
        piv_val = mat[pivot_row][col]
        mat[pivot_row] = [v / piv_val for v in mat[pivot_row]]
        for r in range(num_rows):
            if r != pivot_row and mat[r][col] != 0:
                factor = mat[r][col]
                mat[r] = [mat[r][c] - factor * mat[pivot_row][c] for c in range(num_cols + 1)]
        pivot_cols.append(col)
        pivot_row += 1

    clean_A: List[List[Fraction]] = []
    clean_b: List[Fraction] = []
    clean_pivots: List[int] = []

    for r in range(num_rows):
        row_coeffs = mat[r][:num_cols]
        rhs = mat[r][num_cols]
        if all(v == 0 for v in row_coeffs):
            if rhs != 0:
                raise ValueError("线性同余约束在有理数域 Q 上不相容（出现 0 = 非零常数）")
            continue
        if rhs < 0:
            row_coeffs = [-v for v in row_coeffs]
            rhs = -rhs
        clean_A.append(row_coeffs)
        clean_b.append(rhs)
        if r < len(pivot_cols):
            clean_pivots.append(pivot_cols[r])

    return clean_A, clean_b, clean_pivots


def _simplex_pivot(
    tableau: List[List[Fraction]],
    rhs: List[Fraction],
    basis: List[int],
    leave_row: int,
    enter_col: int,
) -> None:
    """原地执行精确有理数单纯形主元消去。"""
    num_rows = len(tableau)
    num_cols = len(tableau[0])
    piv = tableau[leave_row][enter_col]
    inv_piv = Fraction(1, 1) / piv
    tableau[leave_row] = [v * inv_piv for v in tableau[leave_row]]
    rhs[leave_row] = rhs[leave_row] * inv_piv

    for r in range(num_rows):
        if r != leave_row and tableau[r][enter_col] != 0:
            factor = tableau[r][enter_col]
            row_r = tableau[r]
            row_p = tableau[leave_row]
            tableau[r] = [row_r[c] - factor * row_p[c] for c in range(num_cols)]
            rhs[r] = rhs[r] - factor * rhs[leave_row]

    basis[leave_row] = enter_col


def _run_bland_simplex(
    tableau: List[List[Fraction]],
    rhs: List[Fraction],
    basis: List[int],
    costs: List[Fraction],
    max_iters: int = 20000,
) -> None:
    """
    在给定精确可行基 (tableau, rhs >= 0, basis) 上最小化线性目标 ∑ costs[j] * x_j。
    严格采用 Bland 最小下标反循环规则，保证在有理多面体上有限步精确收敛。
    """
    num_rows = len(tableau)
    num_cols = len(tableau[0])

    for _ in range(max_iters):
        basis_set = set(basis)
        enter_col: Optional[int] = None
        for j in range(num_cols):
            if j in basis_set:
                continue
            reduced_cost = costs[j] - sum(costs[basis[r]] * tableau[r][j] for r in range(num_rows))
            if reduced_cost < 0:
                enter_col = j
                break

        if enter_col is None:
            return

        leave_row: Optional[int] = None
        best_ratio: Optional[Fraction] = None
        best_var_idx: Optional[int] = None

        for r in range(num_rows):
            a_re = tableau[r][enter_col]
            if a_re > 0:
                ratio = rhs[r] / a_re
                var_idx = basis[r]
                if (
                    best_ratio is None
                    or ratio < best_ratio
                    or (ratio == best_ratio and (best_var_idx is None or var_idx < best_var_idx))
                ):
                    best_ratio = ratio
                    best_var_idx = var_idx
                    leave_row = r

        if leave_row is None:
            raise ValueError("线性规划目标无下界（检查归一化质量约束是否缺失）")

        _simplex_pivot(tableau, rhs, basis, leave_row, enter_col)

    raise RuntimeError("单纯形迭代超过上限 max_iters")


def _extract_bfs(num_vars: int, basis: Sequence[int], rhs: Sequence[Fraction]) -> List[Fraction]:
    sol = [Fraction(0, 1)] * num_vars
    for r, b_col in enumerate(basis):
        if b_col < num_vars:
            sol[b_col] = rhs[r]
    return sol


def _solve_nonnegative_rational_polytope(
    A: List[List[Fraction]],
    b: List[Fraction],
    objectives: Sequence[Sequence[Fraction]],
) -> List[List[Fraction]]:
    """
    精确求解有理多面体 {x ∈ Q^m : A x = b, x >= 0}，
    并在可行多面体上依次沿多组目标方向求极点，返回去重后的精确有理顶点列表。
    """
    red_A, red_b, _ = _rref_rational(A, b)
    num_rows = len(red_A)
    if num_rows == 0:
        raise ValueError("约束矩阵为空")
    num_vars = len(red_A[0])

    tableau: List[List[Fraction]] = []
    for r in range(num_rows):
        art_unit = [Fraction(1 if c == r else 0, 1) for c in range(num_rows)]
        tableau.append(red_A[r][:] + art_unit)
    rhs = red_b[:]
    basis = [num_vars + r for r in range(num_rows)]
    phase1_costs = [Fraction(0, 1)] * num_vars + [Fraction(1, 1)] * num_rows

    _run_bland_simplex(tableau, rhs, basis, phase1_costs)

    phase1_opt = sum(rhs[r] for r in range(num_rows) if basis[r] >= num_vars)
    if phase1_opt != 0:
        raise ValueError(
            "在当前截断上界 X 下不存在满足全部同余零偏差与非负归一化条件的 Selberg 镜像对；请增大 X 或精简模集合。"
        )

    active_rows: List[int] = []
    for r in range(num_rows):
        if basis[r] >= num_vars:
            piv_col = None
            for c in range(num_vars):
                if tableau[r][c] != 0:
                    piv_col = c
                    break
            if piv_col is not None:
                _simplex_pivot(tableau, rhs, basis, r, piv_col)
                active_rows.append(r)
        else:
            active_rows.append(r)

    p2_tableau = [tableau[r][:num_vars] for r in active_rows]
    p2_rhs = [rhs[r] for r in active_rows]
    p2_basis = [basis[r] for r in active_rows]

    vertices: List[List[Fraction]] = [_extract_bfs(num_vars, p2_basis, p2_rhs)]
    seen_keys = {tuple(vertices[0])}

    for obj in objectives:
        t_copy = [row[:] for row in p2_tableau]
        r_copy = p2_rhs[:]
        b_copy = p2_basis[:]
        cost_vec = [Fraction(v) for v in obj]
        _run_bland_simplex(t_copy, r_copy, b_copy, cost_vec)
        cand = _extract_bfs(num_vars, b_copy, r_copy)
        key = tuple(cand)
        if key not in seen_keys:
            seen_keys.add(key)
            vertices.append(cand)

    return vertices


# ============================================================================
# 三、Selberg 镜像反例自动合成器 (synthesize_selberg_mirror)
# ============================================================================

def squarefree_divisors_of(P: int) -> List[int]:
    """返回整数 P 的全部正无平方因子约数（例如 P=30 -> [1,2,3,5,6,10,15,30]）。"""
    if P < 1:
        raise ValueError("P 必须为正整数")
    eng = ArithmeticSignEngine(max(2, P))
    return [d for d in range(1, P + 1) if P % d == 0 and eng.mobius[d] != 0]


def verify_selberg_mirror(
    w_plus: Sequence[Fraction],
    w_minus: Sequence[Fraction],
    moduli: Sequence[int],
    ap_moduli: Optional[Sequence[int]] = None,
    engine: Optional[ArithmeticSignEngine] = None,
) -> Dict[str, object]:
    """严格校核镜像权重对 (w^+, w^-) 的全部数学性质（精确 Fraction 零误差断言）。"""
    if len(w_plus) != len(w_minus) or len(w_plus) < 3:
        raise ValueError("w_plus 与 w_minus 长度必须一致且 X >= 2")
    X = len(w_plus) - 1
    eng = engine if (engine is not None and engine.X >= X) else ArithmeticSignEngine(X)

    assert w_plus[0] == 0 and w_plus[1] == 0, "w^+ 在 n=0,1 处必须为 0"
    assert w_minus[0] == 0 and w_minus[1] == 0, "w^- 在 n=0,1 处必须为 0"

    for n in range(2, X + 1):
        wp = w_plus[n]
        wm = w_minus[n]
        if wp < 0 or wm < 0:
            raise AssertionError(f"非负性违背: n={n}, w^+={wp}, w^-={wm}")
        if wp > 0 and eng.liouville[n] != 1:
            raise AssertionError(f"偶支集违背: n={n} 具有 λ(n)={eng.liouville[n]} != +1, 但 w^+(n)={wp}")
        if wm > 0 and eng.liouville[n] != -1:
            raise AssertionError(f"奇支集违背: n={n} 具有 λ(n)={eng.liouville[n]} != -1, 但 w^-(n)={wm}")

    mass_plus = sum(w_plus[2:], Fraction(0, 1))
    mass_minus = sum(w_minus[2:], Fraction(0, 1))
    if mass_plus != 1 or mass_minus != 1:
        raise AssertionError(f"归一化总质量违背: ∑w^+={mass_plus}, ∑w^-={mass_minus}")

    div_report: Dict[int, Dict[str, str]] = {}
    for d in sorted(set(int(m) for m in moduli)):
        if d <= 0:
            raise ValueError(f"筛模 d 必须为正整数，收到 {d}")
        s_plus = sum((w_plus[n] for n in range(d, X + 1, d) if n >= 2), Fraction(0, 1))
        s_minus = sum((w_minus[n] for n in range(d, X + 1, d) if n >= 2), Fraction(0, 1))
        diff = s_plus - s_minus
        if diff != 0:
            raise AssertionError(f"模 d={d} 同余零偏差违背: ∑w^+ - ∑w^- = {diff}")
        div_report[d] = {
            "sum_plus": str(s_plus),
            "sum_minus": str(s_minus),
            "discrepancy": str(diff),
        }

    ap_report: Dict[str, str] = {}
    if ap_moduli:
        for q in sorted(set(int(m) for m in ap_moduli)):
            if q <= 0:
                raise ValueError(f"算术级数周期 q 必须为正整数，收到 {q}")
            for a in range(q):
                s_plus = sum((w_plus[n] for n in range(2, X + 1) if n % q == a), Fraction(0, 1))
                s_minus = sum((w_minus[n] for n in range(2, X + 1) if n % q == a), Fraction(0, 1))
                diff = s_plus - s_minus
                if diff != 0:
                    raise AssertionError(f"算术级数 n ≡ {a} (mod {q}) 匹配违背: 偏差 = {diff}")
                ap_report[f"{a} mod {q}"] = str(s_plus)

    supp_plus = [n for n in range(2, X + 1) if w_plus[n] > 0]
    supp_minus = [n for n in range(2, X + 1) if w_minus[n] > 0]
    common_lcm = 1
    for n in range(2, X + 1):
        for val in (w_plus[n], w_minus[n]):
            if val != 0:
                common_lcm = (common_lcm * val.denominator) // math.gcd(common_lcm, val.denominator)

    return {
        "verified": True,
        "X": X,
        "mass_plus": str(mass_plus),
        "mass_minus": str(mass_minus),
        "support_plus_count": len(supp_plus),
        "support_minus_count": len(supp_minus),
        "common_denominator_lcm": common_lcm,
        "divisibility_masses": div_report,
        "ap_masses": ap_report,
    }


def synthesize_selberg_mirror(
    X: int,
    moduli: Sequence[int],
    ap_moduli: Optional[Sequence[int]] = None,
    mode: str = "balanced",
    variant: int = 0,
) -> Tuple[List[Fraction], List[Fraction], Dict[str, object]]:
    """
    在 [2, X] 上精确构造有理数 Selberg 镜像反例权重对 (w^+, w^-)。
    """
    if X < 6:
        raise ValueError(f"Selberg 镜像合成要求 X >= 6，当前收到 X={X}")

    eng = ArithmeticSignEngine(X)
    num_vars = X - 1  # 变量 x_j 对应整数 n = j + 2 (j = 0 .. X-2)

    clean_moduli = sorted(set(int(d) for d in moduli if int(d) >= 1))
    if 1 not in clean_moduli:
        clean_moduli = [1] + clean_moduli

    clean_ap = sorted(set(int(q) for q in (ap_moduli or []) if int(q) >= 2))

    A: List[List[Fraction]] = []
    b: List[Fraction] = []

    row_even = [Fraction(1 if eng.liouville[j + 2] == 1 else 0, 1) for j in range(num_vars)]
    A.append(row_even)
    b.append(Fraction(1, 1))

    row_odd = [Fraction(1 if eng.liouville[j + 2] == -1 else 0, 1) for j in range(num_vars)]
    A.append(row_odd)
    b.append(Fraction(1, 1))

    for d in clean_moduli:
        if d == 1 or d > X:
            continue
        row_d = [
            Fraction(eng.liouville[j + 2], 1) if ((j + 2) % d == 0) else Fraction(0, 1)
            for j in range(num_vars)
        ]
        A.append(row_d)
        b.append(Fraction(0, 1))

    for q in clean_ap:
        for a in range(q):
            row_qa = [
                Fraction(eng.liouville[j + 2], 1) if ((j + 2) % q == a) else Fraction(0, 1)
                for j in range(num_vars)
            ]
            A.append(row_qa)
            b.append(Fraction(0, 1))

    objectives: List[List[Fraction]] = [
        [Fraction(j + 2, 1) for j in range(num_vars)],
        [Fraction(-(j + 2), 1) for j in range(num_vars)],
        [
            Fraction(-3 if ((j + 2) % 2 == 1 and eng.big_omega[j + 2] in (1, 2)) else 1, 1)
            for j in range(num_vars)
        ],
        [
            Fraction(-3 if ((j + 2) % 3 == 0 and eng.big_omega[j + 2] in (1, 2)) else 1, 1)
            for j in range(num_vars)
        ],
        [Fraction(-eng.big_omega[j + 2], 1) for j in range(num_vars)],
        [
            Fraction(-sum(1 for d in clean_moduli if d > 1 and (j + 2) % d == 0), 1)
            for j in range(num_vars)
        ],
        [Fraction(((j * 7 + 3) % 11) - 5, 1) for j in range(num_vars)],
    ]

    vertices = _solve_nonnegative_rational_polytope(A, b, objectives)

    if mode == "sparse":
        # 优先选择每个奇偶侧至少 2 个支集点的最简低分母证人；若单极点退化为单点 Dirac 原子，则取两个独立极点的等权平均
        multi_pt = [
            v for v in vertices
            if sum(1 for j, val in enumerate(v) if val > 0 and eng.liouville[j + 2] == 1) >= 2
            and sum(1 for j, val in enumerate(v) if val > 0 and eng.liouville[j + 2] == -1) >= 2
        ]
        if multi_pt:
            chosen = min(multi_pt, key=lambda v: (sum(1 for val in v if val > 0), max(val.denominator for val in v)))
        elif len(vertices) >= 3:
            chosen = [
                (vertices[0][j] + vertices[1][j] + vertices[2][j]) * Fraction(1, 3)
                for j in range(num_vars)
            ]
        elif len(vertices) == 2:
            chosen = [(vertices[0][j] + vertices[1][j]) * Fraction(1, 2) for j in range(num_vars)]
        else:
            chosen = vertices[0]
    elif mode == "vertex":
        chosen = vertices[variant % len(vertices)]
    elif mode == "balanced":
        k_len = len(vertices)
        if variant == 0 or k_len == 1:
            weights = [Fraction(1, k_len)] * k_len
        else:
            raw_w = [
                Fraction(1 + ((idx + variant) % k_len) + (1 if idx == (variant % k_len) else 0), 1)
                for idx in range(k_len)
            ]
            s_raw = sum(raw_w, Fraction(0, 1))
            weights = [rw / s_raw for rw in raw_w]
        chosen = [
            sum((weights[idx] * vertices[idx][j] for idx in range(k_len)), Fraction(0, 1))
            for j in range(num_vars)
        ]
    else:
        raise ValueError(f"未知合成模式 mode={mode!r}，可选 'balanced' | 'sparse' | 'vertex'")

    w_plus = [Fraction(0, 1)] * (X + 1)
    w_minus = [Fraction(0, 1)] * (X + 1)
    for j, val in enumerate(chosen):
        n = j + 2
        if val > 0:
            if eng.liouville[n] == 1:
                w_plus[n] = val
            else:
                w_minus[n] = val

    verification = verify_selberg_mirror(w_plus, w_minus, clean_moduli, clean_ap, engine=eng)
    metadata: Dict[str, object] = {
        "X": X,
        "moduli": clean_moduli,
        "ap_moduli": clean_ap,
        "mode": mode,
        "variant": variant,
        "discovered_vertices": len(vertices),
        "verification": verification,
    }
    return w_plus, w_minus, metadata


# ============================================================================
# 四、破奇偶算子自动试金石测试台 (audit_operators)
# ============================================================================

def _weight_at(w: Sequence[Fraction], idx: int) -> Fraction:
    if 0 <= idx < len(w):
        return w[idx]
    return Fraction(0, 1)


def eval_f1_linear_selberg_sieve(
    w: Sequence[Fraction],
    moduli: Sequence[int],
    coeffs: Optional[Dict[int, Fraction]] = None,
) -> Fraction:
    """(F1) 任意线性/Selberg 同余筛泛函：T_F1(w) = ∑_{d ∈ D} c_d ∑_{d | n} w(n)。"""
    X = len(w) - 1
    eng = ArithmeticSignEngine(max(2, max(moduli) if moduli else 2))
    total = Fraction(0, 1)
    for d in moduli:
        if d <= 0:
            continue
        if coeffs is not None and d in coeffs:
            c_d = Fraction(coeffs[d])
        else:
            mu_d = eng.mobius[d] if d <= eng.X else 1
            c_d = Fraction(2 * mu_d + 1, d)
        div_sum = sum((w[n] for n in range(d, X + 1, d) if n >= 2), Fraction(0, 1))
        total += c_d * div_sum
    return total


def eval_f2_l2_square_energy(
    w: Sequence[Fraction],
    engine: Optional[ArithmeticSignEngine] = None,
) -> Fraction:
    """(F2) 二阶 Cauchy-Schwarz 模平方能量：T_F2(w) = ∑_{n=2}^X w(n) |λ(n)|^2。"""
    X = len(w) - 1
    eng = engine if (engine is not None and engine.X >= X) else ArithmeticSignEngine(X)
    return sum((w[n] * (eng.liouville[n] ** 2) for n in range(2, X + 1)), Fraction(0, 1))


def eval_f3_additive_reflection_convolution(
    w: Sequence[Fraction],
    target_2N: int,
) -> Fraction:
    """(F3) 定和加性反射卷积：(w * w)(2N) = ∑_{k=1}^{2N-1} w(k) w(2N - k)。"""
    total = Fraction(0, 1)
    for k in range(1, target_2N):
        wk = _weight_at(w, k)
        if wk != 0:
            total += wk * _weight_at(w, target_2N - k)
    return total


def eval_f4_mult_add_commutator(
    w: Sequence[Fraction],
    p: int,
    target_2N: int,
) -> Fraction:
    """
    (F4) 乘性翻号-加性反射非交换换位子：
         C_{p, 2N}(w) = ∑_{1 <= k < 2N/p} (w(pk) - w(k)) (w(2N - pk) - w(2N - k))
    """
    if p < 2:
        raise ValueError(f"素数伸缩因子 p 必须 >= 2，收到 p={p}")
    upper_k = (target_2N - 1) // p
    total = Fraction(0, 1)
    for k in range(1, upper_k + 1):
        pk = p * k
        term1 = _weight_at(w, pk) - _weight_at(w, k)
        term2 = _weight_at(w, target_2N - pk) - _weight_at(w, target_2N - k)
        total += term1 * term2
    return total


def eval_f5_guth_maynard_cubic_trace(
    w: Sequence[Fraction],
    frequencies: Optional[Sequence[float]] = None,
    engine: Optional[ArithmeticSignEngine] = None,
) -> Dict[str, float]:
    """
    (F5) Guth-Maynard 秩一消去奇异值三次迹泛函：
         构造复 Dirichlet 多项式矩阵 M_{r, n}(w) = w(n) λ(n) n^{-i t_r} (r = 1..R)，
         计算 Tr((M M^*)^3) - (Tr(M M^*))^3 / R^2，并同步对比幅值归一化矩阵
         M_norm_{r, n} = sqrt(w(n)) λ(n) n^{-i t_r}（其二阶迹恒等于 R，三阶去秩一迹显著分离）。
    """
    X = len(w) - 1
    _ = engine if (engine is not None and engine.X >= X) else ArithmeticSignEngine(X)
    t_list = list(frequencies) if frequencies is not None else [0.0, 0.85, 1.7, 2.55, 3.4, 4.25, 5.1, 5.95]
    R = len(t_list)
    if R < 2:
        raise ValueError("采样频率点数 R 必须 >= 2")

    active_ns = [n for n in range(2, X + 1) if w[n] > 0]
    w_float = {n: float(w[n]) for n in active_ns}
    ln_ns = {n: math.log(n) for n in active_ns}

    def _compute_traces(use_sqrt_weight: bool) -> Tuple[float, float, float]:
        amp_sq = {n: (w_float[n] if use_sqrt_weight else (w_float[n] ** 2)) for n in active_ns}
        G: List[List[complex]] = [[0j] * R for _ in range(R)]
        for r in range(R):
            tr = t_list[r]
            for s in range(r, R):
                dt = tr - t_list[s]
                if dt == 0.0:
                    val = complex(sum(amp_sq.values()), 0.0)
                else:
                    val = sum(amp_sq[n] * cmath.exp(-1j * dt * ln_ns[n]) for n in active_ns)
                G[r][s] = val
                if s != r:
                    G[s][r] = val.conjugate()

        G2: List[List[complex]] = [[0j] * R for _ in range(R)]
        for r in range(R):
            for s in range(R):
                G2[r][s] = sum(G[r][k] * G[k][s] for k in range(R))

        tr_g1 = sum(G[r][r].real for r in range(R))
        tr_g3 = sum(G2[r][s] * G[s][r] for r in range(R) for s in range(R)).real
        gm_excess = tr_g3 - (tr_g1 ** 3) / (R * R)
        return tr_g1, tr_g3, gm_excess

    tr1_raw, tr3_raw, gm_raw = _compute_traces(use_sqrt_weight=False)
    tr1_norm, tr3_norm, gm_norm = _compute_traces(use_sqrt_weight=True)

    return {
        "R": float(R),
        "tr_MM_star": tr1_raw,
        "tr_MM_star_cubed": tr3_raw,
        "gm_rank1_removed_cubic_trace": gm_raw,
        "normalized_tr_MM_star": tr1_norm,
        "normalized_tr_MM_star_cubed": tr3_norm,
        "normalized_gm_cubic_trace": gm_norm,
    }


def eval_f6_mrt_short_interval_sign_entropy(
    w: Sequence[Fraction],
    window_H: int = 3,
    engine: Optional[ArithmeticSignEngine] = None,
) -> Dict[str, float]:
    """
    (F6) Matomäki-Radziwiłł-Tao 短区间局部符号互信息熵差：
         在概率分布 w(n) 下统计局部加性邻域符号串 π_H(n) = (λ(n+1), ..., λ(n+H)) 的
         Shannon 熵与相邻偏移互信息。
    """
    X = len(w) - 1
    need_max = X + max(2, window_H) + 1
    eng = engine if (engine is not None and engine.X >= need_max) else ArithmeticSignEngine(need_max)

    pattern_probs: Dict[Tuple[int, ...], float] = {}
    pair_probs: Dict[Tuple[int, int], float] = {(-1, -1): 0.0, (-1, 1): 0.0, (1, -1): 0.0, (1, 1): 0.0}

    for n in range(2, X + 1):
        wn = float(w[n])
        if wn <= 0.0:
            continue
        pat = tuple(eng.liouville[n + h] for h in range(1, window_H + 1))
        pattern_probs[pat] = pattern_probs.get(pat, 0.0) + wn
        pair_key = (eng.liouville[n + 1], eng.liouville[n + 2])
        pair_probs[pair_key] += wn

    shannon_h = 0.0
    for p_val in pattern_probs.values():
        if p_val > 1e-15:
            shannon_h -= p_val * math.log2(p_val)

    marg1 = {-1: pair_probs[(-1, -1)] + pair_probs[(-1, 1)], 1: pair_probs[(1, -1)] + pair_probs[(1, 1)]}
    marg2 = {-1: pair_probs[(-1, -1)] + pair_probs[(1, -1)], 1: pair_probs[(-1, 1)] + pair_probs[(1, 1)]}
    mutual_info = 0.0
    for (s1, s2), p12 in pair_probs.items():
        denom = marg1[s1] * marg2[s2]
        if p12 > 1e-15 and denom > 1e-15:
            mutual_info += p12 * math.log2(p12 / denom)

    return {
        "window_H": float(window_H),
        "shannon_entropy_bits": shannon_h,
        "adjacent_mutual_info_bits": mutual_info,
        "combined_mrt_functional": shannon_h + mutual_info,
        "pattern_distribution": {"".join("+" if s == 1 else "-" for s in k): v for k, v in sorted(pattern_probs.items())},
    }


def audit_operators(
    w_plus: Sequence[Fraction],
    w_minus: Sequence[Fraction],
    target_2N: Optional[int] = None,
    moduli: Optional[Sequence[int]] = None,
) -> Dict[str, object]:
    """
    破奇偶算子自动试金石测试台：
    在精确 Selberg 镜像对 (w^+, w^-) 上统一评测 (F1)~(F6) 六类泛函的奇偶分离度 Δ(T) = |T(w^+) - T(w^-)|。
    """
    if len(w_plus) != len(w_minus):
        raise ValueError("w_plus 与 w_minus 长度不一致")
    X = len(w_plus) - 1
    if target_2N is None:
        target_2N = X if (X % 2 == 0) else (X - 1)
    if target_2N < 4 or target_2N % 2 != 0:
        raise ValueError(f"target_2N 必须为 >= 4 的偶数，当前收到 {target_2N}")

    eng = ArithmeticSignEngine(X + 8)
    test_moduli = list(moduli) if moduli is not None else [1, 2, 3, 6]

    f1_plus = eval_f1_linear_selberg_sieve(w_plus, test_moduli)
    f1_minus = eval_f1_linear_selberg_sieve(w_minus, test_moduli)
    f1_delta = abs(f1_plus - f1_minus)

    f2_plus = eval_f2_l2_square_energy(w_plus, engine=eng)
    f2_minus = eval_f2_l2_square_energy(w_minus, engine=eng)
    f2_delta = abs(f2_plus - f2_minus)

    f3_plus = eval_f3_additive_reflection_convolution(w_plus, target_2N)
    f3_minus = eval_f3_additive_reflection_convolution(w_minus, target_2N)
    f3_delta = abs(f3_plus - f3_minus)
    best_2m = target_2N
    best_f3_delta = f3_delta
    for two_m in range(4, 2 * X + 1, 2):
        d_val = abs(
            eval_f3_additive_reflection_convolution(w_plus, two_m)
            - eval_f3_additive_reflection_convolution(w_minus, two_m)
        )
        if d_val > best_f3_delta:
            best_f3_delta = d_val
            best_2m = two_m

    prime_candidates = [p for p in eng.primes if p < target_2N]
    commutator_spectrum: List[Dict[str, object]] = []
    f4_spectral_l1 = Fraction(0, 1)
    for p in prime_candidates[:8]:
        cp_plus = eval_f4_mult_add_commutator(w_plus, p, target_2N)
        cp_minus = eval_f4_mult_add_commutator(w_minus, p, target_2N)
        cp_delta = abs(cp_plus - cp_minus)
        f4_spectral_l1 += cp_delta
        commutator_spectrum.append({
            "p": p,
            "C_plus_exact": str(cp_plus),
            "C_minus_exact": str(cp_minus),
            "delta_exact": str(cp_delta),
            "delta_float": float(cp_delta),
        })
    f4_p2_plus = eval_f4_mult_add_commutator(w_plus, 2, target_2N)
    f4_p2_minus = eval_f4_mult_add_commutator(w_minus, 2, target_2N)
    f4_p2_delta = abs(f4_p2_plus - f4_p2_minus)

    f5_plus_info = eval_f5_guth_maynard_cubic_trace(w_plus, engine=eng)
    f5_minus_info = eval_f5_guth_maynard_cubic_trace(w_minus, engine=eng)
    f5_delta_raw = abs(
        f5_plus_info["gm_rank1_removed_cubic_trace"] - f5_minus_info["gm_rank1_removed_cubic_trace"]
    )
    f5_delta_norm_tr2 = abs(
        f5_plus_info["normalized_tr_MM_star"] - f5_minus_info["normalized_tr_MM_star"]
    )
    f5_delta_norm_gm3 = abs(
        f5_plus_info["normalized_gm_cubic_trace"] - f5_minus_info["normalized_gm_cubic_trace"]
    )

    f6_plus_info = eval_f6_mrt_short_interval_sign_entropy(w_plus, window_H=3, engine=eng)
    f6_minus_info = eval_f6_mrt_short_interval_sign_entropy(w_minus, window_H=3, engine=eng)
    f6_delta = abs(
        f6_plus_info["combined_mrt_functional"] - f6_minus_info["combined_mrt_functional"]
    )
    all_pats = set(f6_plus_info["pattern_distribution"]) | set(f6_minus_info["pattern_distribution"])
    js_div = 0.0
    for pat in all_pats:
        p_a = f6_plus_info["pattern_distribution"].get(pat, 0.0)
        p_b = f6_minus_info["pattern_distribution"].get(pat, 0.0)
        m_ab = 0.5 * (p_a + p_b)
        if p_a > 1e-15 and m_ab > 1e-15:
            js_div += 0.5 * p_a * math.log2(p_a / m_ab)
        if p_b > 1e-15 and m_ab > 1e-15:
            js_div += 0.5 * p_b * math.log2(p_b / m_ab)

    operators_summary = [
        {
            "id": "F1",
            "name": "线性/Selberg 同余筛泛函",
            "T_plus": str(f1_plus),
            "T_minus": str(f1_minus),
            "delta_exact": str(f1_delta),
            "delta_float": float(f1_delta),
            "verdict": "FAIL: Selberg 同余盲区" if f1_delta == 0 else "PASS",
        },
        {
            "id": "F2",
            "name": "二阶 Cauchy-Schwarz 模平方能量",
            "T_plus": str(f2_plus),
            "T_minus": str(f2_minus),
            "delta_exact": str(f2_delta),
            "delta_float": float(f2_delta),
            "verdict": "FAIL: 平方消号盲区" if f2_delta == 0 else "PASS",
        },
        {
            "id": "F3",
            "name": f"定和加性反射卷积 (w*w)({target_2N})",
            "T_plus": str(f3_plus),
            "T_minus": str(f3_minus),
            "delta_exact": str(f3_delta),
            "delta_float": float(f3_delta),
            "peak_2m": best_2m,
            "peak_delta_exact": str(best_f3_delta),
            "peak_delta_float": float(best_f3_delta),
            "verdict": "PASS: 加性对称破奇偶" if f3_delta > 0 else f"LOCAL_ZERO (峰值于 2m={best_2m}: Δ={best_f3_delta})",
        },
        {
            "id": "F4",
            "name": f"乘性翻号-加性反射非交换换位子 C_{{2,{target_2N}}}",
            "T_plus": str(f4_p2_plus),
            "T_minus": str(f4_p2_minus),
            "delta_exact": str(f4_p2_delta),
            "delta_float": float(f4_p2_delta),
            "spectral_l1_exact": str(f4_spectral_l1),
            "spectral_l1_float": float(f4_spectral_l1),
            "verdict": "PASS: 乘加非交换破奇偶" if (f4_p2_delta > 0 or f4_spectral_l1 > 0) else "FAIL",
        },
        {
            "id": "F5",
            "name": "Guth-Maynard 秩一消去奇异值三次迹泛函",
            "T_plus": f"{f5_plus_info['gm_rank1_removed_cubic_trace']:.8e}",
            "T_minus": f"{f5_minus_info['gm_rank1_removed_cubic_trace']:.8e}",
            "delta_float": f5_delta_raw,
            "normalized_tr2_delta": f5_delta_norm_tr2,
            "normalized_gm3_delta": f5_delta_norm_gm3,
            "verdict": "PASS: 三阶奇异迹破除平方消号" if f5_delta_raw > 1e-14 else "FAIL",
        },
        {
            "id": "F6",
            "name": "MRT 短区间局部符号互信息熵差",
            "T_plus": f"{f6_plus_info['combined_mrt_functional']:.8f}",
            "T_minus": f"{f6_minus_info['combined_mrt_functional']:.8f}",
            "delta_float": f6_delta,
            "jensen_shannon_bits": js_div,
            "verdict": "PASS: 局部短区间符号关联破奇偶" if (f6_delta > 1e-12 or js_div > 1e-12) else "FAIL",
        },
    ]

    return {
        "X": X,
        "target_2N": target_2N,
        "moduli": test_moduli,
        "operators": operators_summary,
        "commutator_spectrum": commutator_spectrum,
        "guth_maynard_detail": {"plus": f5_plus_info, "minus": f5_minus_info},
        "mrt_detail": {"plus": f6_plus_info, "minus": f6_minus_info, "jensen_shannon_bits": js_div},
    }


# ============================================================================
# 五、锁 B 第二阶段：高频顶带保号 Möbius 阻尼耦合实验 (Path 2C)
# ============================================================================

def phase2_mollifier_spike_experiment(
    N: int = 120,
    Z: int = 30,
    T_grid: Optional[Sequence[float]] = None,
    spike_quantile: float = 0.05,
) -> Dict[str, object]:
    """
    锁 B 第二阶段（高频顶带 α ∈ (141/1000, 13/84] 单峰阻断区）保号 Möbius 阻尼耦合实验
    (Path 2C: Mollified Parity-Sign Coupling Attack)。

    1. 精确校验截断 Möbius 卷积系数：
         a_Z(k) = ∑_{d | k, d <= Z} μ(d)
       在 2 <= k <= Z 上精确恒等于 0，而消号控制组 a_Z^+(k) = ∑_{d | k, d <= Z} |μ(d)| = 2^{ω(k)} >= 2。
    2. 在临界线高频采样网格 t ∈ [T, 2T] 上计算：
         D_N(1/2 + it) = ∑_{n=1}^N n^{-1/2 - it},
         M_Z(1/2 + it) = ∑_{d=1}^Z μ(d) d^{-1/2 - it},
         M_Z^+(1/2 + it) = ∑_{d=1}^Z |μ(d)| d^{-1/2 - it}。
    3. 提取 |D_N(1/2 + it)| 前 5% 极端尖峰点集 W_spike，实测对比：
       - 解耦消号上界（先拆开平方各自独立取上界）：sup |M_Z|^2 · sup_{W_spike} |D_N|^4；
       - 保号耦合乘积（先做有符号相乘抵消低频窗 2 <= k <= Z）：|M_Z(1/2+it) D_N(1/2+it)|^2 · |D_N(1/2+it)|^2；
       - 实测峰值压缩比与反相关系数 Corr(|D_N|, |M_Z|) < 0。
    """
    if N < 4 or Z < 2 or Z > N:
        raise ValueError(f"参数需满足 2 <= Z <= N 且 N >= 4，当前收到 N={N}, Z={Z}")
    if not (0.005 <= spike_quantile <= 0.5):
        raise ValueError("spike_quantile 需位于 [0.005, 0.5] 内")

    max_k = N * Z
    eng = ArithmeticSignEngine(max(max_k, 2 * Z + 4))

    # 1. 截断 Möbius 卷积系数精确核验
    signed_aZ: List[int] = [0] * (2 * Z + 1)
    unsigned_aZ: List[int] = [0] * (2 * Z + 1)
    for d in range(1, Z + 1):
        mu_d = eng.mobius[d]
        abs_mu_d = abs(mu_d)
        for mult in range(d, 2 * Z + 1, d):
            signed_aZ[mult] += mu_d
            unsigned_aZ[mult] += abs_mu_d

    assert signed_aZ[1] == 1, "a_Z(1) 必须等于 1"
    for k in range(2, Z + 1):
        if signed_aZ[k] != 0:
            raise AssertionError(f"低频清空违背: k={k} <= Z={Z} 处 a_Z(k)={signed_aZ[k]} != 0")
        expected_unsigned = 1 << eng.little_omega[k]
        if unsigned_aZ[k] != expected_unsigned or unsigned_aZ[k] < 2:
            raise AssertionError(
                f"无符号卷积核违背: k={k}, a_Z^+(k)={unsigned_aZ[k]}, 期望 2^ω(k)={expected_unsigned}"
            )

    # 同时构造完整乘积系数 a_{Z, N}(k) = ∑_{d|k, d<=Z, k/d<=N} μ(d) 以校验代数恒等式
    coupled_coeffs: Dict[int, int] = {}
    for d in range(1, Z + 1):
        mu_d = eng.mobius[d]
        if mu_d == 0:
            continue
        for n in range(1, N + 1):
            k = d * n
            new_v = coupled_coeffs.get(k, 0) + mu_d
            if new_v == 0:
                coupled_coeffs.pop(k, None)
            else:
                coupled_coeffs[k] = new_v

    for k in range(2, Z + 1):
        assert k not in coupled_coeffs, f"耦合乘积系数在低频窗 k={k} 处未归零"

    # 2. 临界线高频网格采样 t ∈ [T, 2T]
    if T_grid is None:
        t_start, t_end, num_pts = 180.0, 360.0, 720
        grid = [t_start + (t_end - t_start) * idx / (num_pts - 1) for idx in range(num_pts)]
    else:
        grid = [float(t) for t in T_grid]
        if len(grid) < 20:
            raise ValueError("T_grid 采样点数至少需要 20 个以稳定提取前 5% 尖峰集")

    num_pts = len(grid)
    inv_sqrt_n = [0.0] + [n ** -0.5 for n in range(1, N + 1)]
    ln_n = [0.0] + [math.log(n) for n in range(1, N + 1)]
    active_d = [d for d in range(1, Z + 1) if eng.mobius[d] != 0]

    dn_abs_list: List[float] = []
    mz_abs_list: List[float] = []
    mz_pos_abs_list: List[float] = []
    coupled_prod_abs_list: List[float] = []

    # 抽样校验点验证 M_Z(s)*D_N(s) == 1 + ∑_{k > Z} a_{Z,N}(k) k^{-1/2-it}
    sample_check_idx = num_pts // 3
    identity_residual = 0.0

    for idx, t in enumerate(grid):
        # 计算 D_N(1/2 + it)
        dn_val = 1.0 + 0j
        for n in range(2, N + 1):
            dn_val += inv_sqrt_n[n] * cmath.exp(-1j * t * ln_n[n])

        # 计算有符号 M_Z(1/2 + it) 与无符号 M_Z^+(1/2 + it)
        mz_val = 0j
        mz_pos_val = 0j
        for d in active_d:
            term = inv_sqrt_n[d] * cmath.exp(-1j * t * ln_n[d])
            mz_pos_val += term
            if eng.mobius[d] == 1:
                mz_val += term
            else:
                mz_val -= term

        prod_val = mz_val * dn_val
        if idx == sample_check_idx:
            high_freq_expansion = 1.0 + 0j
            for k, ck in coupled_coeffs.items():
                if k == 1:
                    continue
                high_freq_expansion += ck * (k ** -0.5) * cmath.exp(-1j * t * math.log(k))
            identity_residual = abs(prod_val - high_freq_expansion)

        dn_abs_list.append(abs(dn_val))
        mz_abs_list.append(abs(mz_val))
        mz_pos_abs_list.append(abs(mz_pos_val))
        coupled_prod_abs_list.append(abs(prod_val))

    assert identity_residual < 1e-10, f"Dirichlet 卷积恒等式数值残差过大: {identity_residual}"

    # 3. Pearson 反相关系数 Corr(|D_N|, |M_Z|)
    mean_dn = sum(dn_abs_list) / num_pts
    mean_mz = sum(mz_abs_list) / num_pts
    cov_dm = sum((d - mean_dn) * (m - mean_mz) for d, m in zip(dn_abs_list, mz_abs_list))
    std_dn = math.sqrt(sum((d - mean_dn) ** 2 for d in dn_abs_list))
    std_mz = math.sqrt(sum((m - mean_mz) ** 2 for m in mz_abs_list))
    corr_dn_mz = cov_dm / (std_dn * std_mz) if (std_dn > 0 and std_mz > 0) else 0.0

    # 4. 提取前 5% 极端尖峰集 W_spike
    k_spike = max(1, int(round(spike_quantile * num_pts)))
    ranked_indices = sorted(range(num_pts), key=lambda i: dn_abs_list[i], reverse=True)
    spike_indices = ranked_indices[:k_spike]
    spike_threshold = dn_abs_list[spike_indices[-1]]

    # 各类能量与上界对比
    global_sup_mz2 = max(m * m for m in mz_abs_list)
    spike_sup_mz2 = max(mz_abs_list[i] ** 2 for i in spike_indices)
    spike_mean_mz2 = sum(mz_abs_list[i] ** 2 for i in spike_indices) / k_spike
    global_mean_mz2 = sum(m * m for m in mz_abs_list) / num_pts

    spike_sup_dn4 = max(dn_abs_list[i] ** 4 for i in spike_indices)
    spike_mean_dn4 = sum(dn_abs_list[i] ** 4 for i in spike_indices) / k_spike

    # 保号耦合量: |M_Z(1/2+it) D_N(1/2+it)|^2 * |D_N(1/2+it)|^2
    coupled_energies_spike = [
        (coupled_prod_abs_list[i] ** 2) * (dn_abs_list[i] ** 2) for i in spike_indices
    ]
    unsigned_energies_spike = [
        (mz_pos_abs_list[i] ** 2) * (dn_abs_list[i] ** 4) for i in spike_indices
    ]

    coupled_spike_peak = max(coupled_energies_spike)
    coupled_spike_mean = sum(coupled_energies_spike) / k_spike
    unsigned_spike_peak = max(unsigned_energies_spike)
    unsigned_spike_mean = sum(unsigned_energies_spike) / k_spike

    decoupled_global_sup_peak_bound = global_sup_mz2 * spike_sup_dn4
    decoupled_global_sup_mean_bound = global_sup_mz2 * spike_mean_dn4
    decoupled_spike_sup_peak_bound = spike_sup_mz2 * spike_sup_dn4

    alpha_low = Fraction(141, 1000)
    alpha_high = Fraction(13, 84)

    low_freq_table = [
        {
            "k": k,
            "signed_aZ": signed_aZ[k],
            "unsigned_aZ_plus": unsigned_aZ[k],
            "omega_k": eng.little_omega[k],
            "in_cleared_window": (2 <= k <= Z),
        }
        for k in range(1, min(2 * Z, 60) + 1)
    ]

    top_spike_records = [
        {
            "t": round(grid[i], 4),
            "abs_DN": round(dn_abs_list[i], 5),
            "abs_MZ_signed": round(mz_abs_list[i], 5),
            "abs_MZ_unsigned": round(mz_pos_abs_list[i], 5),
            "abs_MZ_DN_coupled": round(coupled_prod_abs_list[i], 5),
            "bare_DN4": round(dn_abs_list[i] ** 4, 4),
            "coupled_energy": round((coupled_prod_abs_list[i] ** 2) * (dn_abs_list[i] ** 2), 4),
            "decoupled_global_bound_at_pt": round(global_sup_mz2 * (dn_abs_list[i] ** 4), 4),
        }
        for i in sorted(spike_indices[:15], key=lambda idx: grid[idx])
    ]

    stride = max(1, num_pts // 120)
    trajectory_preview = [
        {
            "t": round(grid[i], 3),
            "abs_DN": round(dn_abs_list[i], 4),
            "abs_MZ": round(mz_abs_list[i], 4),
            "is_spike": (dn_abs_list[i] >= spike_threshold),
        }
        for i in range(0, num_pts, stride)
    ]

    return {
        "experiment": "Path_2C_LockB_Phase2_Mollified_Parity_Sign_Coupling",
        "lock_B_top_band": {
            "alpha_lower_exact": str(alpha_low),
            "alpha_upper_exact": str(alpha_high),
            "alpha_lower_float": float(alpha_low),
            "alpha_upper_float": float(alpha_high),
            "band_width_exact": str(alpha_high - alpha_low),
        },
        "parameters": {
            "N": N,
            "Z": Z,
            "t_min": grid[0],
            "t_max": grid[-1],
            "grid_points": num_pts,
            "spike_quantile": spike_quantile,
            "spike_count": k_spike,
            "spike_DN_threshold": spike_threshold,
        },
        "low_frequency_clearing_verified": True,
        "cleared_window_range": [2, Z],
        "high_freq_identity_residual": identity_residual,
        "correlation_abs_DN_vs_abs_MZ": corr_dn_mz,
        "mollifier_damping_on_spikes": {
            "global_mean_MZ2": global_mean_mz2,
            "spike_mean_MZ2": spike_mean_mz2,
            "global_sup_MZ2": global_sup_mz2,
            "spike_sup_MZ2": spike_sup_mz2,
            "spike_MZ2_vs_global_mean_ratio": spike_mean_mz2 / global_mean_mz2,
        },
        "energy_bounds_comparison": {
            "bare_unmollified_DN4_spike_mean": spike_mean_dn4,
            "bare_unmollified_DN4_spike_peak": spike_sup_dn4,
            "decoupled_global_sup_peak_bound": decoupled_global_sup_peak_bound,
            "decoupled_global_sup_mean_bound": decoupled_global_sup_mean_bound,
            "decoupled_spike_sup_peak_bound": decoupled_spike_sup_peak_bound,
            "unsigned_mu_spike_peak": unsigned_spike_peak,
            "unsigned_mu_spike_mean": unsigned_spike_mean,
            "coupled_signed_spike_peak": coupled_spike_peak,
            "coupled_signed_spike_mean": coupled_spike_mean,
        },
        "compression_metrics": {
            "peak_compression_vs_global_decoupled": coupled_spike_peak / decoupled_global_sup_peak_bound,
            "mean_compression_vs_global_decoupled": coupled_spike_mean / decoupled_global_sup_mean_bound,
            "peak_compression_vs_spike_decoupled": coupled_spike_peak / decoupled_spike_sup_peak_bound,
            "mean_compression_vs_bare_DN4": coupled_spike_mean / spike_mean_dn4,
            "mean_compression_vs_unsigned_mu": coupled_spike_mean / unsigned_spike_mean,
        },
        "low_freq_coeffs_sample": low_freq_table,
        "top_spike_samples": top_spike_records,
        "trajectory_preview": trajectory_preview,
    }


# ============================================================================
# 六、Lean 4.36 形式化证书代码导出器 (export_lean_certificate)
# ============================================================================

def export_lean_certificate(
    w_plus: Sequence[Fraction],
    w_minus: Sequence[Fraction],
    moduli: Sequence[int],
    target_2N: Optional[int] = None,
    namespace_name: str = "SelbergMirrorWitness",
) -> str:
    """
    将精确有理数 Selberg 镜像反例 (w^+, w^-) 导出为零外部依赖即可 `decide` 验证、
    同时附带标准有理数 Q (`norm_num` 兼容) 等式的 Lean 4.36 形式化证书源码。
    """
    X = len(w_plus) - 1
    if target_2N is None:
        target_2N = X if (X % 2 == 0) else (X - 1)

    common_lcm = 1
    for n in range(2, X + 1):
        for val in (w_plus[n], w_minus[n]):
            if val != 0:
                common_lcm = (common_lcm * val.denominator) // math.gcd(common_lcm, val.denominator)

    plus_entries = [(n, int(w_plus[n] * common_lcm), w_plus[n]) for n in range(2, X + 1) if w_plus[n] > 0]
    minus_entries = [(n, int(w_minus[n] * common_lcm), w_minus[n]) for n in range(2, X + 1) if w_minus[n] > 0]
    clean_moduli = sorted(set(int(d) for d in moduli if int(d) >= 1))

    c2_plus = eval_f4_mult_add_commutator(w_plus, 2, target_2N)
    c2_minus = eval_f4_mult_add_commutator(w_minus, 2, target_2N)
    c2_scaled_diff = int((c2_plus - c2_minus) * (common_lcm * common_lcm))

    lines: List[str] = [
        "/-!",
        "  SelbergMirrorWitness_Generated.lean",
        "  ===================================",
        "  自动生成的解析数论「Selberg 奇偶镜像障碍反例与乘加换位子破奇偶」形式化证书。",
        "  兼容 Lean 4.36+（零外部依赖核心库可直接由 `decide` 机械校核；同时提供有理数等式供 `norm_num` 使用）。",
        f"  参数配置: X = {X}, 筛法模集合 D = {clean_moduli}, 公分母 L = {common_lcm}, 目标偶数 2N = {target_2N}",
        "-/",
        "",
        f"namespace {namespace_name}",
        "",
        "/-- 可计算素因子重数和 Ω(n)（供 `decide` 在有限区间 [2, X] 上做内核归约验证） -/",
        "def bigOmegaAux : Nat → Nat → Nat → Nat",
        "  | 0, _, acc => acc",
        "  | _, 0, acc => acc",
        "  | fuel + 1, n, acc =>",
        "    if n ≤ 1 then acc",
        "    else",
        "      let rec findDiv (d : Nat) (steps : Nat) : Nat :=",
        "        match steps with",
        "        | 0 => n",
        "        | steps' + 1 =>",
        "          if d * d > n then n",
        "          else if n % d == 0 then d",
        "          else findDiv (d + 1) steps'",
        "      let p := findDiv 2 n",
        "      bigOmegaAux fuel (n / p) (acc + 1)",
        "",
        "def bigOmega (n : Nat) : Nat := bigOmegaAux n n 0",
        "",
        "/-- Liouville 奇偶正负号函数 λ(n) = (-1)^Ω(n) ∈ {-1, +1} -/",
        "def liouville (n : Nat) : Int :=",
        "  if (bigOmega n) % 2 == 0 then 1 else -1",
        "",
        f"/-- 截断上界 X = {X} 与精确有理权重公分母 L = {common_lcm}（即 w^±(n) = w±Num(n) / L） -/",
        f"def X : Nat := {X}",
        f"def L : Nat := {common_lcm}",
        f"def target2N : Nat := {target_2N}",
        f"def sieveModuli : List Nat := [{', '.join(str(d) for d in clean_moduli)}]",
        "",
        "/-- 偶素因子重数支集镜像权重分子 wPlusNum(n) = L * w^+(n) -/",
        "def wPlusNum : Nat → Nat",
    ]
    for n, num_val, rat_val in plus_entries:
        lines.append(f"  | {n} => {num_val}  -- w^+({n}) = {rat_val}")
    lines.append("  | _ => 0")
    lines.append("")

    lines.append("/-- 奇素因子重数支集镜像权重分子 wMinusNum(n) = L * w^-(n) -/")
    lines.append("def wMinusNum : Nat → Nat")
    for n, num_val, rat_val in minus_entries:
        lines.append(f"  | {n} => {num_val}  -- w^-({n}) = {rat_val}")
    lines.append("  | _ => 0")
    lines.append("")

    lines.extend([
        "/-- 区间 [2, X] 整数枚举列表 -/",
        "def domainN : List Nat := (List.range (X + 1)).filter (fun n => n ≥ 2)",
        "",
        "/-- 某筛模 d 在 (w^+, w^-) 上的精确同余加权偏差 L * (∑_{d|n} w^+(n) - ∑_{d|n} w^-(n)) -/",
        "def congruenceDiscrepancyScaled (d : Nat) : Int :=",
        "  (domainN.filter (fun n => n % d == 0)).foldl",
        "    (fun acc n => acc + ((Int.ofNat (wPlusNum n)) - (Int.ofNat (wMinusNum n)))) 0",
        "",
        "/-- 乘性翻号 (p=2) 与加性反射 (2N) 非交换换位子的 L^2 倍精确整数值 -/",
        "def multAddCommutatorScaled (wNum : Nat → Nat) : Int :=",
        "  let ks := (List.range target2N).filter (fun k => k ≥ 1 && 2 * k < target2N)",
        "  ks.foldl (fun acc k =>",
        "    let t1 := (Int.ofNat (wNum (2 * k))) - (Int.ofNat (wNum k))",
        "    let t2 := (Int.ofNat (wNum (target2N - 2 * k))) - (Int.ofNat (wNum (target2N - k)))",
        "    acc + t1 * t2) 0",
        "",
        "-- ========================================================================",
        "-- 机械验证定理组（纯 Lean 4 内核 `decide` 一键判定，无需任何公理假设）",
        "-- ========================================================================",
        "",
        "theorem denom_pos : L > 0 := by decide",
        "",
        "/-- 定理 1：w^+ 严格仅支集在 λ(n) = +1（Ω(n) 为偶）的整数上 -/",
        "theorem wPlus_strictly_even_parity :",
        "    domainN.all (fun n => !(wPlusNum n > 0) || (liouville n == 1)) = true := by",
        "  decide",
        "",
        "/-- 定理 2：w^- 严格仅支集在 λ(n) = -1（Ω(n) 为奇）的整数上 -/",
        "theorem wMinus_strictly_odd_parity :",
        "    domainN.all (fun n => !(wMinusNum n > 0) || (liouville n == -1)) = true := by",
        "  decide",
        "",
        "/-- 定理 3：归一化总质量相等 ∑ w^+(n) = ∑ w^-(n) = 1（公分母尺度下均等于 L） -/",
        "theorem normalized_equal_total_mass :",
        "    (domainN.foldl (fun acc n => acc + wPlusNum n) 0 = L) ∧",
        "    (domainN.foldl (fun acc n => acc + wMinusNum n) 0 = L) := by",
        "  decide",
        "",
        "/-- 定理 4（Selberg 奇偶盲区证书）：在全部给定筛模 d ∈ D 上同余偏差精确为零 -/",
        "theorem selberg_sieve_zero_discrepancy :",
        "    sieveModuli.all (fun d => congruenceDiscrepancyScaled d == 0) = true := by",
        "  decide",
    ])

    if c2_scaled_diff != 0:
        lines.extend([
            "",
            f"/-- 定理 5（乘加非交换换位子破奇偶证书）：L^2 * (C_{{2,{target_2N}}}(w^+) - C_{{2,{target_2N}}}(w^-)) = {c2_scaled_diff} ≠ 0 -/",
            "theorem mult_add_commutator_breaks_selberg_mirror :",
            f"    multAddCommutatorScaled wPlusNum - multAddCommutatorScaled wMinusNum = {c2_scaled_diff} ∧",
            "    multAddCommutatorScaled wPlusNum ≠ multAddCommutatorScaled wMinusNum := by",
            "  decide",
        ])

    plus_rat_terms = " + ".join(f"({w_plus[n].numerator} / {w_plus[n].denominator} : Rat)" for n, _, _ in plus_entries)
    minus_rat_terms = " + ".join(f"({w_minus[n].numerator} / {w_minus[n].denominator} : Rat)" for n, _, _ in minus_entries)
    lines.extend([
        "",
        "/-!",
        "  若在导入 Mathlib (`import Mathlib.Tactic.NormNum`) 的工程中使用有理数类型 `ℚ` / `Rat`，",
        "  亦可直接运行以下 `norm_num` 校验：",
        f"  example : {plus_rat_terms} = 1 := by norm_num",
        f"  example : {minus_rat_terms} = 1 := by norm_num",
        "-/",
        "",
        f"end {namespace_name}",
        "",
    ])
    return "\n".join(lines)


# ============================================================================
# 七、自动化全面自测套件 (--selftest) 与命令行入口
# ============================================================================

def run_selftest() -> Dict[str, object]:
    """
    执行完整科研基准自测套件：
    1. 算术符号引擎恒等式全面核验；
    2. 多尺度 Selberg 镜像反例精确合成（d|6, d|30, d|210 以及算术级数 mod 6 完全匹配）；
    3. 六类算子 (F1)~(F6) 破奇偶能力自动化断言；
    4. 锁 B 第二阶段（高频顶带 α ∈ (141/1000, 13/84]）保号 Möbius 阻尼耦合实验断言；
    5. Lean 4.36 证书源码生成完整性校验。
    """
    X_max = 120
    eng = ArithmeticSignEngine(X_max)

    # 1. 算术函数基本恒等式校验
    for n in range(1, X_max + 1):
        po = eng.pi_odd(n)
        pe = eng.pi_even(n)
        assert po + pe == 1, f"投影完备性失败: n={n}"
        assert po * pe == 0, f"投影正交性失败: n={n}"
        assert pe - po == eng.liouville[n], f"投影谱分解失败: n={n}"

        mu_sum = sum(eng.mobius[d] for d in range(1, n + 1) if n % d == 0)
        assert mu_sum == (1 if n == 1 else 0), f"Möbius 反演失败: n={n}"

        lam_sum = sum(eng.liouville[d] for d in range(1, n + 1) if n % d == 0)
        root_n = math.isqrt(n)
        is_sq = (root_n * root_n == n)
        assert lam_sum == (1 if is_sq else 0), f"Liouville 平方判别恒等式失败: n={n}"

        vm_sum = sum(eng.von_mangoldt[d] for d in range(1, n + 1) if n % d == 0)
        assert abs(vm_sum - math.log(n)) < 1e-11, f"von Mangoldt 恒等式失败: n={n}"

    # 2. 多组典型筛模基准下的 Selberg 镜像反例合成与校验
    benchmark_cases = [
        {"label": "Case_A_Mod6_Compact", "X": 24, "moduli": squarefree_divisors_of(6), "ap_moduli": None, "mode": "sparse", "target_2N": 24},
        {"label": "Case_B_Mod30_Primorial", "X": 60, "moduli": squarefree_divisors_of(30), "ap_moduli": None, "mode": "balanced", "target_2N": 60},
        {"label": "Case_C_Mod6_FullAP", "X": 36, "moduli": squarefree_divisors_of(6), "ap_moduli": [6], "mode": "balanced", "target_2N": 36},
        {"label": "Case_D_Mod210_HighDim", "X": 120, "moduli": squarefree_divisors_of(210), "ap_moduli": None, "mode": "balanced", "target_2N": 120},
    ]

    case_reports: List[Dict[str, object]] = []
    primary_witness: Optional[Tuple[List[Fraction], List[Fraction], List[int], int]] = None

    for cfg in benchmark_cases:
        wp, wm, meta = synthesize_selberg_mirror(
            X=int(cfg["X"]),
            moduli=list(cfg["moduli"]),  # type: ignore[arg-type]
            ap_moduli=cfg["ap_moduli"],  # type: ignore[arg-type]
            mode=str(cfg["mode"]),
            variant=0,
        )
        audit = audit_operators(
            wp,
            wm,
            target_2N=int(cfg["target_2N"]),
            moduli=list(cfg["moduli"]),  # type: ignore[arg-type]
        )

        ops_by_id = {op["id"]: op for op in audit["operators"]}  # type: ignore[index]
        assert Fraction(ops_by_id["F1"]["delta_exact"]) == 0, "F1 必须处于 Selberg 同余盲区"
        assert Fraction(ops_by_id["F2"]["delta_exact"]) == 0, "F2 必须处于平方消号盲区"
        assert Fraction(ops_by_id["F3"]["peak_delta_exact"]) > 0, "F3 加性反射卷积全谱必须非零"
        assert Fraction(ops_by_id["F4"]["spectral_l1_exact"]) > 0, "F4 乘加非交换换位子谱必须非零"
        assert float(ops_by_id["F5"]["delta_float"]) > 1e-12, "F5 Guth-Maynard 三次迹分离度必须非零"
        assert abs(float(ops_by_id["F5"]["normalized_tr2_delta"])) < 1e-12, "归一化二阶迹必须完全消号"
        assert float(ops_by_id["F5"]["normalized_gm3_delta"]) > 1e-9, "归一化三阶去秩一迹必须显著分离"
        assert (
            float(ops_by_id["F6"]["delta_float"]) > 1e-9
            or float(ops_by_id["F6"]["jensen_shannon_bits"]) > 1e-9
        ), "F6 MRT 短区间局部符号分布必须分离"

        if cfg["label"] == "Case_B_Mod30_Primorial":
            primary_witness = (wp, wm, list(cfg["moduli"]), int(cfg["target_2N"]))  # type: ignore[arg-type]

        plus_dict = {str(n): str(wp[n]) for n in range(2, len(wp)) if wp[n] > 0}
        minus_dict = {str(n): str(wm[n]) for n in range(2, len(wm)) if wm[n] > 0}
        case_reports.append({
            "label": cfg["label"],
            "metadata": meta,
            "w_plus_nonzero": plus_dict,
            "w_minus_nonzero": minus_dict,
            "audit": audit,
        })

    # 3. 锁 B 第二阶段（高频顶带 α ∈ (141/1000, 13/84]）保号 Möbius 阻尼尖峰实验
    phase2_exp = phase2_mollifier_spike_experiment(N=120, Z=30)
    assert phase2_exp["low_frequency_clearing_verified"] is True
    assert float(phase2_exp["correlation_abs_DN_vs_abs_MZ"]) < -0.35, "尖峰反相关系数 Corr(|D_N|, |M_Z|) 必须显著为负"
    comp = phase2_exp["compression_metrics"]  # type: ignore[assignment]
    assert float(comp["peak_compression_vs_global_decoupled"]) < 0.15, "全局解耦上界峰值压缩比必须显著小于 1"
    assert float(comp["peak_compression_vs_spike_decoupled"]) < 1.0, "尖峰集内解耦上界峰值压缩比必须小于 1"
    assert float(comp["mean_compression_vs_unsigned_mu"]) < 0.10, "保号耦合相对于无符号 |μ| 必须显著压缩"

    assert primary_witness is not None
    lean_src = export_lean_certificate(
        primary_witness[0],
        primary_witness[1],
        primary_witness[2],
        target_2N=primary_witness[3],
    )
    assert "theorem selberg_sieve_zero_discrepancy" in lean_src
    assert "by\n  decide" in lean_src

    liouville_corr_series = [eng.binary_liouville_correlation(two_n) for two_n in range(4, 62, 2)]

    return {
        "toolkit": "ParitySignLab",
        "version": "1.1.0-Phase2C",
        "python_stdlib_only": True,
        "selftest_passed": True,
        "arithmetic_identities_verified_up_to": X_max,
        "arithmetic_sample_1_to_20": [eng.snapshot_row(n) for n in range(1, 21)],
        "binary_liouville_correlation_4_to_60": liouville_corr_series,
        "benchmark_cases": case_reports,
        "phase2_lockB_mollifier_spike_experiment": phase2_exp,
        "primary_lean_preview_lines": len(lean_src.splitlines()),
        "_primary_witness_tuple": primary_witness,
    }


def _parse_int_list(csv_text: str) -> List[int]:
    return [int(tok.strip()) for tok in csv_text.split(",") if tok.strip()]


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="解析数论「整数奇偶正负号与破奇偶算子研究」精确有理数科研工具 (纯标准库)"
    )
    parser.add_argument("--selftest", action="store_true", help="运行全面数学恒等式、四组镜像基准与第二阶段保号阻尼自测")
    parser.add_argument("--phase2", action="store_true", help="单独运行锁 B 第二阶段保号 Möbius 阻尼尖峰耦合实验")
    parser.add_argument("--N", type=int, default=120, help="第二阶段实验部分和截断 N (默认: 120)")
    parser.add_argument("--Z", type=int, default=30, help="第二阶段实验 Möbius 阻尼截断 Z (默认: 30)")
    parser.add_argument("--X", type=int, default=60, help="镜像反例合成截断上界 X (默认: 60)")
    parser.add_argument(
        "--moduli",
        type=str,
        default="1,2,3,5,6,10,15,30",
        help="逗号分隔的筛法整除模集合 D (默认: d|30 无平方因子模)",
    )
    parser.add_argument(
        "--ap-moduli",
        type=str,
        default="",
        help="可选逗号分隔的算术级数完全匹配周期集合 Q (例如 '6')",
    )
    parser.add_argument(
        "--mode",
        choices=["balanced", "sparse", "vertex"],
        default="balanced",
        help="有理多面体镜像合成模式 (默认: balanced)",
    )
    parser.add_argument("--variant", type=int, default=0, help="镜像极点或凸组合变体编号 (默认: 0)")
    parser.add_argument("--target-2N", type=int, default=0, help="破奇偶算子评测的目标偶数 2N (0 表示自动取 <=X 最大偶数)")
    parser.add_argument("--export-json", type=str, default="", help="导出 JSON 基准评测报告路径")
    parser.add_argument("--export-lean", type=str, default="", help="导出 Lean 4.36 形式化证书源码路径")

    args = parser.parse_args(argv)

    if args.selftest:
        report = run_selftest()
        wp, wm, mods, t2n = report.pop("_primary_witness_tuple")  # type: ignore[misc]
        p2 = report["phase2_lockB_mollifier_spike_experiment"]  # type: ignore[assignment]
        p2_comp = p2["compression_metrics"]
        p2_bounds = p2["energy_bounds_comparison"]

        print("======================================================================")
        print("[ParitySignLab --selftest] 全部精确数学断言与第二阶段尖峰实验 100% 通过!")
        print("======================================================================")
        print(f"1. 算术符号引擎校验: [1, {report['arithmetic_identities_verified_up_to']}] 上 Möbius 反演、"
              f"Liouville 平方判别、von Mangoldt 对数分解及 Π_odd/Π_even 谱正交完备性 100% 通过。")
        for case in report["benchmark_cases"]:  # type: ignore[attr-defined]
            meta = case["metadata"]
            ver = meta["verification"]
            ops = {o["id"]: o for o in case["audit"]["operators"]}
            print(
                f"2. [{case['label']}] X={meta['X']}, |D|={len(meta['moduli'])}, "
                f"支集 (|supp+|={ver['support_plus_count']}, |supp-|={ver['support_minus_count']}), "
                f"公分母 L={ver['common_denominator_lcm']}:"
            )
            print(
                f"   - F1(Selberg筛) Δ={ops['F1']['delta_exact']} | "
                f"F2(L2平方) Δ={ops['F2']['delta_exact']} | "
                f"F3(加性反射卷积) Δ={ops['F3']['delta_exact']} (全谱峰值 Δ={ops['F3']['peak_delta_exact']})"
            )
            print(
                f"   - F4(乘加换位子 p=2) Δ={ops['F4']['delta_exact']} (谱L1={ops['F4']['spectral_l1_exact']}) | "
                f"F5(Guth-Maynard三次迹) Δ={ops['F5']['delta_float']:.6e} (归一化二阶Δ={ops['F5']['normalized_tr2_delta']:.1e}, "
                f"三阶Δ={ops['F5']['normalized_gm3_delta']:.6e}) | "
                f"F6(MRT短区间熵+MI) Δ={ops['F6']['delta_float']:.6f} bits (JS={ops['F6']['jensen_shannon_bits']:.6f} bits)"
            )
        print(
            f"3. [Path 2C 锁B第二阶段 α∈({p2['lock_B_top_band']['alpha_lower_exact']}, "
            f"{p2['lock_B_top_band']['alpha_upper_exact']}]] N={p2['parameters']['N']}, Z={p2['parameters']['Z']}:"
        )
        print(
            f"   - 低频清空恒等式: ∀ 2<=k<={p2['parameters']['Z']}, a_Z(k) === 0 (对比无符号 a_Z^+(k)=2^ω(k)>=2) 校验通过!"
        )
        print(
            f"   - 临界线反相关系数 Corr(|D_N|, |M_Z|) = {p2['correlation_abs_DN_vs_abs_MZ']:.4f} (< 0)"
        )
        print(
            f"   - 前5%尖峰集 W_spike 实测: 解耦全局上界 = {p2_bounds['decoupled_global_sup_peak_bound']:.2f}, "
            f"解耦尖峰上界 = {p2_bounds['decoupled_spike_sup_peak_bound']:.2f}, "
            f"保号耦合峰值 = {p2_bounds['coupled_signed_spike_peak']:.2f}"
        )
        print(
            f"   - 峰值压缩比(vs全局解耦) = {p2_comp['peak_compression_vs_global_decoupled']:.4f} "
            f"(压缩 {(1.0 - p2_comp['peak_compression_vs_global_decoupled']) * 100:.2f}%), "
            f"尖峰均值压缩比(vs裸|D_N|^4) = {p2_comp['mean_compression_vs_bare_DN4']:.4f}, "
            f"对比无符号|μ|均值压缩比 = {p2_comp['mean_compression_vs_unsigned_mu']:.4f}"
        )

        if args.export_json:
            with open(args.export_json, "w", encoding="utf-8") as f_json:
                json.dump(report, f_json, ensure_ascii=False, indent=2)
            print(f"[导出成功] JSON 基准报告 -> {args.export_json}")

        if args.export_lean:
            lean_code = export_lean_certificate(wp, wm, mods, target_2N=t2n)
            with open(args.export_lean, "w", encoding="utf-8") as f_lean:
                f_lean.write(lean_code)
            print(f"[导出成功] Lean 4.36 形式化证书 -> {args.export_lean} ({len(lean_code.splitlines())} 行)")
        return 0

    if args.phase2:
        p2_res = phase2_mollifier_spike_experiment(N=args.N, Z=args.Z)
        print(json.dumps(p2_res, ensure_ascii=False, indent=2))
        if args.export_json:
            with open(args.export_json, "w", encoding="utf-8") as f_json:
                json.dump(p2_res, f_json, ensure_ascii=False, indent=2)
        return 0

    moduli = _parse_int_list(args.moduli)
    ap_moduli = _parse_int_list(args.ap_moduli) if args.ap_moduli.strip() else None
    t2n = args.target_2N if args.target_2N > 0 else (args.X if args.X % 2 == 0 else args.X - 1)

    wp, wm, meta = synthesize_selberg_mirror(
        X=args.X,
        moduli=moduli,
        ap_moduli=ap_moduli,
        mode=args.mode,
        variant=args.variant,
    )
    audit = audit_operators(wp, wm, target_2N=t2n, moduli=moduli)

    payload = {
        "metadata": meta,
        "w_plus_nonzero": {str(n): str(wp[n]) for n in range(2, len(wp)) if wp[n] > 0},
        "w_minus_nonzero": {str(n): str(wm[n]) for n in range(2, len(wm)) if wm[n] > 0},
        "audit": audit,
    }
    print(json.dumps(payload, ensure_ascii=False, indent=2))

    if args.export_json:
        with open(args.export_json, "w", encoding="utf-8") as f_json:
            json.dump(payload, f_json, ensure_ascii=False, indent=2)

    if args.export_lean:
        lean_code = export_lean_certificate(wp, wm, moduli, target_2N=t2n)
        with open(args.export_lean, "w", encoding="utf-8") as f_lean:
            f_lean.write(lean_code)

    return 0


if __name__ == "__main__":
    sys.exit(main())
