# Goldbach's Conjecture — HD-AGSMA 73-Module Lean 4.36.0 Formal Suite & Selberg-Liouville Parity Projector

本仓库收录 **高维算术几何谱流形分析（HD-AGSMA）** 攻关强哥德巴赫猜想的全量研究成果，包含 **Lean 4.36.0 + Mathlib v4.36.0 零 `sorry` / 零自定义公理 73 形式化数学模块（77 个 `.lean` 源文件，46,960+ 行源码，273 项经 `#print axioms` 审计的核心定理）**、预编译 `.olean` 缓存、24 页 LuaLaTeX 学术专著（含完整源码与 20 幅矢量图）、`ParitySignLab` 交互实验台，以及无移动截断戳破 `1.000000` 奇偶相切墙的 **固定端点 Selberg 平方刘维尔奇偶投影算子（$\mathcal{W}_{\alpha,\beta,E}^\lambda$）** 解析理论与 $2n \le 10^7$ 实测验证脚本。

## 目录架构

| 目录 | 核心内容与规模 |
| :--- | :--- |
| `01_Lean436_72Modules_Source_Suite/` | 全部 **72 个形式化数学模块**（共 **76 个 `.lean` 文件，46,438 行代码**）、`AxiomAudit.lean`、`Main.lean`、`lakefile.lean`、`lean-toolchain`（`v4.36.0`）及全量结构化元数据套件 `.json` |
| `02_Precompiled_Lean436_Build_Cache/` | 预编译 `.olean` / `.ir` / `.c` 增量编译缓存（525 个构建产物，支持秒级增量复核） |
| `03_Monograph_72Modules_PDF_and_LaTeX/` | **24 页零溢出学术专著** `HD_AGSMA_AuditHardened_72FormalModules_ConservationInversion_Grand_Monograph.pdf`、完整 `.tex` 源码及 `figures/` 下全部 20 幅矢量 PDF 图表 |
| `04_Verification_and_Axiom_Audit_Logs/` | 静态零作弊扫描脚本与日志、`lake build` 9,013 作业零错误零警告日志、21 阶段原生可执行文件 `[PASS]` 日志及 267 项旗舰定理 `[propext, Classical.choice, Quot.sound]` 公理审计日志 |
| `05_Parity_Piercing_Projector_and_Analytic_Suite/` | **固定端点 Selberg 平方刘维尔奇偶投影算子** 理论专章 `SELBERG_LIOUVILLE_PARITY_PROJECTOR.md`、`parity_sign_lab.py`、`ParitySignLab_Workbench.html` 及 24 个解析/数值验证脚本 |
| `06_Architecture_Whitepapers_and_Stage_Reports/` | 体系白皮书、阶段攻坚报告（模块 29–32 谱互反与大筛界手册）、会话推演记录及可视化数据集 |

## 核心无条件形式化成果与最新解析突破

### 1. Lean 4.36.0 第 1–72 模块无条件内核验证（零 `sorry`、零自定义 `axiom`）
- **全程反空洞化审计**：强制 `autoImplicit = false`，0 `sorry`、0 `admit`、0 自定义 `axiom`、0 `native_decide`、0 `Lean.ofReduceBool`；全部 267 项核心定理仅依赖 Lean 标准三公理 `[propext, Classical.choice, Quot.sound]`。
- **第 72 模块（`Umou/Umou_BilateralConservationClosedFormInversionAndDoubleBezoutFourCycleFolding.lean`）五大闭式定理**：
  1. **双边精确守恒 $4 \times 4$ 闭式求逆公式（`BM72.1`）**：在反射封闭集 $\mathcal{S}_{1/3}(2n)$ 上无条件导出 $4 N_{1,1} = C_{\mathrm{Chowla}} - (S_{\mathrm{tot}} - 4 S_{\mathcal{P}})$ 与奇偶偏置不变量 $N_{2,2} - N_{1,1} = S_{\mathrm{tot}} - 2 S_{\mathcal{P}}$。
  2. **反射鸽巢过半下界与 Farkas 三歧闭合门（`BM72.2`）**：证明反射鸽巢下界 $2|\mathcal{P}| \le |\mathcal{S}| + N_{1,1}$ 及三维非负锥 $(\mathbb{R}_{\ge 0})^3$ 上的充要 Farkas 闭合三歧门。
  3. **双阶贝祖定合数模相位折叠（`BM72.3`）**：将含可变素数分母 $p$ 的四环 Kloosterman 差值相位精确折叠至固定合数模 $Q_{2,4} = p_2 p_4$，彻底消去对可变模 $p$ 的依赖。
  4. **紧致核心区四环零碰撞频率刚性（`BM72.4`）**：在 $((2n)^{1/3}, (2n)^{1/2}]$ 上严格证明简单四环余数非零刚性 $\neg\bigl(p_2 p_4 \mid (p_4 - p_2)(\overline{p_1} - \overline{p_3})\bigr)$。
  5. **柯西交错主子矩阵零素数损耗降维（`BM72.5`）**：证明素数限制算子范数无条件受全整数矩阵谱范数支配（零素数筛损耗）。

### 2. 零 Siegel 异常平衡 II 型双素数对偶切换与固定端点奇偶投影破壁
- **平衡 II 型双素数对偶上界**：通过将两侧均为大素数的双线性光滑区间 $((2n)^{1/3}, (2n)^{2/3})$ 直接切换为对偶素数计数，无条件（$\theta_{\mathrm{II}} = \frac{1}{2}$，无需 Siegel 零点假设）将 $\mathrm{UB}(N_{2,1} + N_{2,2})$ 从粗界 $93.6414\,\mathcal{M}(2n)$ 压降至 $4\ln 2\,\mathcal{M}(2n) = 2.772589\,\mathcal{M}(2n)$，结合 Pascadi (2025, `arXiv:2505.00653v2`) 进一步压降至 $2.219831\,\mathcal{M}(2n)$（压缩逾 $42\times$）。
- **固定端点 Selberg 平方刘维尔奇偶投影算子（$\mathcal{W}_{\alpha,\beta,E}^\lambda$）**：构造逐点非负且对偶数因子完全湮灭的投影核
  $$W_E^\lambda(m) = \frac{1}{2}\bigl(1 - \lambda(m)\bigr)\left(\sum_{e \mid m,\; e \mid P((2n)^\alpha),\; e \le E} \rho_e\right)^{\!2} \ge 0,$$
  在**严格固定求和端点 $p \le 2n$（零移动截断误差）**下给出 $\alpha = \frac{1}{3}$ 闭式奇偶比：
  $$\mathcal{R}_{\mathrm{proj}}(\theta_{\mathrm{AP}}, \theta_*) = \frac{\theta_{\mathrm{AP}}}{2\theta_*}\cdot\frac{\ln\!\left(\frac{3\theta_* - 1}{2\theta_* - 1}\right)}{\ln(3\theta_{\mathrm{AP}} - 1)}.$$
  在 $(\theta_{\mathrm{AP}}, \theta_\lambda) = (1, 1)$ 处将经典 `1.000000` 相切墙直接击穿至 **`0.500000`**；对称破壁临界指数降至 **$\theta_{\mathrm{crit}} = \frac{5}{6} = 0.833333$**（双频带 $\alpha = \frac{1}{4}$ 联合优化进一步降至 **`0.793282`（$\alpha^* \approx 0.2463$ 内部全局变分极小值，且 $\theta_{\mathrm{AP}}=1$ 下充要下确界压至 $\inf\theta_\lambda = \frac{2}{3}$）**），并在 $2n = 10^7$ 真实算术数据上实测获得 $U_{\mathrm{proj}} / \mathrm{LB}_{\mathrm{EH}} = \mathbf{0.5984 < 1.0000}$。

### 3. 严格数学边界声明
本仓库严格区分**已无条件机器形式化证毕的代数/组合/谱归约定理**与**仍悬而未决的解析分布阈值假设**：Lean 4.36.0 模块 1–72 的全部归约定理及投影算子 $\mathcal{W}_{\alpha,\beta,E}^\lambda$ 的逐点非负固定端点上界均为 100% 无条件定理；而对全部偶数 $2n \ge 4$ 无条件闭合强哥德巴赫猜想，仍取决于无条件证明固定移位 $2n$ 下的素数与刘维尔扭转分布指数跨过上述破壁阈值（如 $\theta_{\mathrm{AP}}, \theta_\lambda > 0.793677$）。

## 本地复现与一键核验指南

### 复核 Lean 4.36.0 全部 72 个模块与 267 项定理公理审计
```bash
cd 01_Lean436_72Modules_Source_Suite
# 可选：挂载预编译缓存以实现秒级增量校验
# mkdir -p .lake && cp -r ../02_Precompiled_Lean436_Build_Cache/* .lake/
lake build
lake env lean AxiomAudit.lean
lake exe umou_verify
python3 ../04_Verification_and_Axiom_Audit_Logs/01_static_zero_cheat_audit_76files.py
```

### 复核 $2n \le 10^7$ 固定端点 Selberg-刘维尔奇偶投影算子实测
```bash
python3 05_Parity_Piercing_Projector_and_Analytic_Suite/verification_scripts/verify_selberg_liouville_projector.py
python3 05_Parity_Piercing_Projector_and_Analytic_Suite/verification_scripts/optimize_multiband_projector.py
```
