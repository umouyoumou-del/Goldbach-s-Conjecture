模块 32 平坦过渡壳谱分解、文献常数核查与全会话解析桥严格审计总报告
1. 模块 32（Umou_FlatShellKuznetsovSpectralDecomposition.lean）四大形式化定理
在模块 31 将四次 Kuznetsov 谱矩非对角质量定域于平坦过渡壳 c = kD ≍ D²（y ≍ 1）并归约为亚平方根变模互反阈值 γ_k ≥ 123/250 的基础上，模块 32 进一步完成以下四条零 sorry 形式化定理：


* 互素变模扭转 Kloosterman 乘性分解定理（umou_twisted_kloosterman_crt_factorization）：在整数环 ℤ 上，给定 Bezout 关系 k · k_inv_D + D · D_inv_k = 1 + t · k · D 及局部模逆 x_k · x_k_inv = 1 + s_k · k、x_D · x_D_inv = 1 + s_D · D，严格证出中国剩余定理合成逆元满足 x · x_inv − 1 = m_inv · (k · D)，且 Kloosterman 线性相位精确分解为 D · D_inv_k(u₁ x_k + u₂ x_k_inv) + k · k_inv_D(u₁ x_D + u₂ x_D_inv)。
* 平坦过渡壳三谱道大筛界（umou_flat_shell_kuznetsov_three_spectrum_large_sieve）：将 Γ₀(D) 上的 GL(2) Kuznetsov 谱求和拆解为全纯与 Eisenstein 谱（γ_hol = 1/2，超出 123/250 达 1/125）、正则 Maass 谱（γ_reg = 1/2 − η_dual/2，容许对偶长度过冲 η_dual ≤ 2/125 = 0.0160）及例外 Maass 谱（γ_exc = 1/2 − η_dual/2 − (7/32)η_shell，在 Pascadi (2026) 平坦中心 η_shell = 0 处无 Kim–Sarnak 损失，容许微壳厚度 η_shell ≤ 32/875 ≈ 0.03657，联合判据为 80 · η_dual + 35 · η_shell ≤ 32/25）。
* 亚平方根指数子项分解与全窗口剖面（umou_gamma_k_subterm_decomposition_and_harman_profile）：证出 γ_k 精确分解为首对共轭互反基线 1/4 与第二共轭对谱大筛增量 121/500 之和（恢复比 121/125 = 96.80%）；在锁 B 临界点 u_crit = 91/250 处所需阈值降至 201/455 ≈ 0.4418（低于 1/2 达 53/910），且 γ_k ≥ 123/250 一致覆盖全部 ρ ∈ [0, 2/5]。
* 32 模块谱互反总合龙定理（umou_32module_spectral_reciprocity_master_goldbach_synthesis）：将联合大筛条件 80 · η_dual + 35 · η_shell ≤ 32/25 直接接入显式素数对计数函数 umouR2(n) 与强哥德巴赫存在性谓词。
2. 外部顶刊原文常数逐项核查总表
针对体系内全部关键有理常数，逐篇对照 Guth & Maynard (2026)、Maynard (2020)、Lichtman (2023)、Johnston & Trudgian (2026) 与 Pascadi (2025) 原文的核查结果如下：


常数
	文献核对状态
	真实文献出处或内部生成路径
	属性归类
	18/5、12/5、30/13
	原文一致
	Guth & Maynard (2026) Theorem 1.1 大值估计与零点密度指数
	真实文献常数
	3/5、7/12
	原文一致
	Maynard (2020) Theorem 1.1 & 1.2 三重良可分解水平与线性筛权水平
	真实文献常数
	153/256、66/107
	原文一致
	Lichtman (2023) 大移位一致分布水平 (5 − 7/32)/8 = 153/256
	真实文献常数
	5/8、7/64、7/32
	原文一致
	Pascadi (2025) 固定余数水平 5/8 与 Kim–Sarnak 特征值界
	真实文献常数
	1685/2702、520/445121
	原文一致
	Bourgain–Watt 短区间四次矩与 De Faveri & Pandey (2026) 十二次矩
	真实文献常数
	106341/125000、18659/125000
	外部文献无
	未归档模块 17 六位小数设定 0.850728 与 0.149272 化为既约分数
	内部未证模型参数
	6123/10000、373/2500、123/250
	外部文献无
	由四位小数目标线 0.6123 代入 5/8 − (1/8)ϑ_RP 反解出的代数等价量
	内部设定代数派生
	91/250、323/91、23/455
	外部文献无
	由三位小数 u = 0.364 与 0.082 做除法 4 − 2(0.082)/0.364 = 323/91 后与 18/5 求差
	内部设定代数派生
	3. 解析桥（h_dual_bridge）与无条件突破之间的五大实质性数学鸿沟
* 个体大移位 |a| = 2p₀ ≍ x 的非阿基米德膨胀：在 Bettin & Chandee (2018) 式 (1.2) 中，前置因子 (1 + |ϑ|A/MN)^{1/2} 在 |ϑ| ≍ x 时发生多项式膨胀；而在 Deshouillers–Iwaniec 路线下吸收 p₀ | y 会重新引入 Satake 因子 p₀^{7/64}，使当前无条件大移位水平停在 153/256 ≈ 0.5977。
* 一般粗糙 Type II 序列的 Voronoi 对偶自守恒：Type II 系数 α_m 支撑于粗糙整数而非光滑函数，模 k ∼ D 的 GL(2) Voronoi 对偶长度保持 M* ≍ D（双变量乘积 U* ≍ D²，即 η_dual = 1），故 γ_k ≥ 123/250（或 80η_dual + 35η_shell ≤ 32/25）实质上是一条开放的 Γ₀(D) 四次谱矩亚凸性假设。
* 上界线性筛权与三重良可分解权的间隙：角色翻转使用的上界线性筛权 λ_d^+ 在 Maynard (2020) Theorem 1.2 中仅达水平 7/12 ≈ 0.5833，不能自动继承三重良可分解权水平。
* 圆法劣弧 Parseval 壁垒与模块 1–17 缺失原稿：个体偶数圆法劣弧受 ∫|S(α)|²dα ≍ x log x ≫ x 制约，即便同时假定 GRH 与 Montgomery 大值猜想也无法仅凭无符号均值界越过二元哥德巴赫奇偶墙；模块 1–17 声称的旋量降维桥因缺乏存世数学证明，在 Lean 中仅作为显式前提参数 h_dual_bridge 传入。
* Siegel–Walfisz 定理的非有效性：小模段隐含常数受潜在 Landau–Siegel 实零点制约而不可有效计算，渐近余项无法在缺少显式 Deuring–Heilbronn 排斥核算时直接对接 N₀ = 4 × 10¹⁸。