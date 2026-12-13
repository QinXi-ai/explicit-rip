# 显式 RIP 的稀疏指数超过三分之二

[中文一页摘要](docs/pdf/explicit_rip_zh.pdf) · [英文证明稿 PDF](docs/pdf/explicit_rip.pdf) · [二进制定理](formal/NumericSolution.lean) · [定量定理](formal/RipSolution.lean) · [最小核查说明](formal/INDEPENDENT.md) · [完整复现指南](formal/README.md)

这份研究稿讨论 Kümmerle 与 Mixon 的 [Problem 9](https://arxiv.org/html/2611.14475v1#Thmtheorem9)。目标是先确定一张矩阵，再让任意稀疏向量都能近似保持能量。证明的关键是在交叉块上保留 Walsh 符号。若小块范数很大，点集就必须集中在某个仿射空间上。这个空间上的集中会同时约束对偶陪集上的字符，三次映射的两个矩估计给出矛盾。大块则通过两级有限域采样和一次全局求和处理。

## 如何复现

在仓库根目录用 Python 3.10 或更高版本执行 `python reproduce.py`，即可离线核对回执并测试审计程序。安装 NumPy 后，`python reproduce.py --finite` 还会重跑九组有限检查。

**要实际重放证明**，请将 [Lean 4.37.0-rc1](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc1) 的 `bin` 目录放到 `PATH` 最前，再运行 `python reproduce.py --replay`。程序会下载并校验两份导出文件，比对六条定理的陈述，然后运行 `con-ron`。若要自行生成参考命题，见[独立核查说明](formal/INDEPENDENT.md)。

[英文首页](README.md) · [复现路径与依赖](docs/README.md) · [完整验证包](https://github.com/QinXi-ai/explicit-rip/releases/download/verification-2026-12-13/explicit_rip_bundle.zip) · [附件校验值](docs/SHA256SUMS.txt)

## 主结论

给定任意充分大的行数 $M$，文稿给出确定性算法，输出实符号矩阵
$\Psi\in\lbrace\pm M^{-1/2}\rbrace^{M\times n}$，满足

```math
\begin{aligned}
k &= \left\lceil M^{2/3+10^{-5}}\right\rceil,\\
\frac{n}{M} &= \Theta\bigl((\log M)^{1/16}\bigr),\\
\delta_k &= O\bigl((\log M)^{-1/224}\bigr).
\end{aligned}
```

这里的失真取遍所有至多含 $k$ 列的子矩阵，定义为

```math
\delta_k=\max_{I\subseteq[n],\,|I|\le k}
 \lVert\Psi_I^*\Psi_I-I_{|I|}\rVert_{\mathrm{op}}.
```

每列范数严格等于一。矩阵确定之后，支撑和复系数均可任取。于是 $M/n\to0$ 且 $\delta_k\to0$，对充分大的输入有 $\delta_k\le 1/2$。也可以指定任意充分大的列数 $n$，此时算法给出 $M=4^w$ 行，条目精确为 $\pm 2^{-w}$，满足同一组界。两个版本各自指定一个维度。

同一失真界还适用于更大的整数阶数

```math
\begin{aligned}
 k_* &= 2^{640077E}=M^{\alpha_*-o(1)},\\
 \alpha_* &= \frac{640077}{960100}=\frac23+\frac{31}{2880300}.
\end{aligned}
```

这里 $E$ 由[维度选择式](proof/sizes.tex)直接计算。对每个外层 Walsh 副本的每个类 $\alpha$，还可独立选至多 $k_*$ 个点与调制标签构成的配对，并在每个配对下保留全部框架索引。普通的全支撑结论是这个更强估计的特例。

输出全部符号需要 $Mn(\log M)^{O(1)}$ 位运算，共同归一化因子精确给出。快速构造含准备工作的单项查询需 $M^{o(1)}$ 位运算。若把冗余和失真界中的 $\log M$ 换为 $\log\log M$，单项查询含准备可降至 $(\log M)^{O(1)}$。对这些快速算法，请求绝对误差小于 $2^{-p}$ 时，额外工作量是 $(p+\log M)^{O(1)}$。这些位复杂度上界见[附录 F](proof/random_access.tex)的手证。

**原问题的显式性另有完整的二进制机器证明。** 双对数版本对指定行数、指定列数各给一台固定的确定性图灵机，逐项查询的时间为输入维度的多项式，空间为对数级。指定列数时还证明了包括任意精度输出位在内的版本。对应定理只需要两份项目规格文件，详见下节。

这是供独立核查的研究证明。它回答的量词与 [Kümmerle–Mixon, Problem 9](https://arxiv.org/html/2611.14475v1#Thmtheorem9) 一致。证明使用了 [Gowers–Green–Manners–Tao, Theorem 1.8](https://arxiv.org/html/2311.05762v2) 的熵形式。稿件未经外部同行评审。

## 最短核查路径

1. [RipStatement.lean](formal/RipStatement.lean) 只导入 Mathlib。`delta` 对所有至多 $K$ 列的支撑取最大值。`Guarantee` 用同一个实际最大值给出收敛、定量上界及复向量能量不等式，并要求两个维度发散及阶数从下方取得指定极限指数。[RipGramEnergy.lean](formal/RipGramEnergy.lean) 另证这是满足能量不等式的最小非负常数。
2. [BitStatement.lean](formal/BitStatement.lean) 只导入前一文件和 Mathlib。直接读 `NumericGoal` 及其调用的 `Machine.Executes`。它要求同一固定程序在所有输入上，从规定的二进制包出发，按 Mathlib 的 `Turing.TM2` 转移，实际停机且返回指定结果。每个运行前缀都限制每个栈的长度。程序、栈数、控制状态数、字母表和复杂度指数在输入维度以前固定。
3. [NumericSolution.lean](formal/NumericSolution.lean) 的 **`ExplicitRIP.Statement.numeric_answer`** 无附加前提地证明 `NumericGoal`。它单独覆盖 Problem 9。[BitSolution.lean](formal/BitSolution.lean) 中的 `bit_answer` 和 `bit_rows_answer` 分别给出指定列数与行数的精确符号查询。行数给定时尺度为 $1/\sqrt M$，此时任意精度转换的位成本用整数除法和平方根手证。

以指定列数 $n$ 的精度版本为例。以下所有输入由同一台机器处理，行列下标从零开始。

| 输入 | 停机时的二进制回答 |
| --- | --- |
| $(n,0,0),(n,0,1),(n,0,2)$ | 行数 $M$、阶数 $K$、指数 $w$，其中 $M=4^w$ |
| $(n,i+1,j)$ | 第 $(i,j)$ 项的符号，1 表示正，0 表示负 |
| $(n,4(n+1)+p+1,k)$，其中 $0\le k\le p$ | 精度 $p$ 的公共分子第 $k$ 位 $b_k$，最低位编号为零 |

最后一行的地址严格大于 $M$。机器在 $w+k=p$ 时返回 1，其余返回 0。若符号为 $s_{ij}\in\lbrace-1,1\rbrace$，则对所有精度和所有合法下标，

```math
 \left|s_{ij}\frac{\sum_{k=0}^{p}b_k2^k}{2^p}-\Psi_{ij}\right|<2^{-p}.
```

当 $p<w$ 时输出零，当 $p\ge w$ 时输出精确值。对某个固定 $a$，每个精度请求至多用 $(n+p+2)^a$ 步，每栈至多用 $a$ 倍的 $n+p+2$ 二进制长度。普通请求的界取 $p=0$。独立重启并合计三个表头、全部符号和 $p+1$ 个公共分子位，总步数至多 $(n+p+2)^{a+4}$。详见[分子位及误差证明](formal/NumericDigits.lean)、[编译界](formal/NumericCompiler.lean)和[逐步模拟](formal/BitSimulation.lean)。这里证明固定机器存在并给出实现与编译方法，未把整张指令表展开打印。

## 三种算法的关系

- [RipSolution.lean](formal/RipSolution.lean) 的 `ExplicitRIP.Statement.answer` 给出四个固定布尔程序的数学结果，覆盖指定行或列、单对数或双对数。熵定理从固定版本的 [PFR](https://github.com/teorth/pfr/tree/33488bffbe72da5f8939701e89d1ccc0d6954ce6) 导入，见 [AffineSlice](formal/AffineSlice.lean)。[直接穷举算法](formal/BasicConstruction.lean)的符号与指定列数的双对数参考程序逐项相同。[合计](formal/BasicEnumeration.lean)的候选测试和采样器调用次数最终不超过 $365793q^8\le q^9\le M^3$。每次调用还要执行算术、索引和存储操作。
- 二进制机器采用[整套框架的最小合格编码](formal/WordFrameChoice.lean)，具体符号可以不同。[WordFamily.lean](formal/WordFamily.lean) 对实际选中的符号重新应用算子范数估计。程序的输入不含支撑、系数、测试结果或随维度变化的建议串。
- 参考域表示按固定顺序选第一个合格的约化字。[线性消元](formal/ReferenceField.lean)保持所选约化字不变。[附录 F.3](proof/random_access.tex)手证可以用 $q^2d^{O(1)}+2^{O(J^{11})}$ 位运算做准备，此后逐项只要多对数时间。更快的单项访问界来自附录 F.1–F.2 的另一种域构造，允许选择不同的域基。两种选择均满足主估计。

## 核验结果

| 检查对象 | 核查结果 |
| --- | --- |
| [Linux 隔离重建](formal/evidence/rebuild.json) | 548 个本地模块、61 条可执行断言，`leanchecker --fresh` 全量导入重放通过。[1,460 个声明](formal/evidence/axioms.log)的公理依赖只含 `propext`、`Classical.choice` 和 `Quot.sound`。 |
| [源码导出](formal/evidence/catalog.json)与[六路重放](formal/evidence/engines.json) | 同一份证明流共 67,606 条声明记录。`con-ron`、`con-leche`、`nanoda_bin`、`leanchecker-paranoid`、`leanchecker` 和 `lean4lean` 均接受。部分实现共享代码。 |
| [两文件规格](formal/INDEPENDENT.md) | [Windows](formal/evidence/windows-spec-replay.json) 和 [Linux](formal/evidence/machines-replay.json) 各自从头编译两份规格，产生字节相同的参考命题流。两地均核对三条二进制定理并通过 `con-ron` 重放。 |
| [六条完整结论](formal/evidence/comparison.log) | 除三条二进制定理外，另核对两条计数器机器定理和定量定理。Windows 复用 386 个经哈希核对的未改动模块，重编 `BitStatement` 和 `Expected`，[参考命题流](formal/evidence/windows-goal.json)与 Linux 逐字节一致，[重放通过](formal/evidence/windows-replay.json)。 |
| [十项反向测试](formal/evidence/negative.json) | 固定原证明，分别修改支撑、符号、指数、输入顺序、时间、空间、行数版本、位权、精度地址和严格误差。原规格通过，十种改动均因声明不匹配被拒绝。 |
| [九组有限检验](formal/evidence/finite.json) | 核查张量、复相位、掩码、指数、取整和精度协议。其中 914 个算例检查公共分子位、查询地址和重复打印位数的界。 |

比对器递归核对命题、依赖和 33 个基础声明。规格采用何种数学定义仍须人工审读。`python formal/audit_evidence.py` 只核对文件和回执。独立重放证明时可从[两文件核查说明](formal/INDEPENDENT.md)或[完整指南](formal/README.md#verification-routes)开始。

## 证明的关键步骤

1. [构造](proof/construction.tex)把每列写成 $A_\alpha e_i\otimes U_\alpha(:,x)\otimes W_{(X,z)}e_l$。取 $q=T^{3200}$，基准矩阵的行数为 $M_\circ=T_0q^3T$，其中 $T_0=T^{o(1)}$。目标稀疏度为 $k_\circ=\lfloor q^2T^{0.77}\rfloor$。每个点含 $T$ 个调制列，所有列实际计入支撑。指数增益来自 $0.77>2/3$。
2. [三次函数](proof/affine.tex)在大二元仿射源上产生小偏差符号。[有符号 Walsh 块](proof/walsh.tex)的大范数会迫使点集在某个仿射空间上集中。对这个空间及其方向的零化子分别做 222 阶和 224 阶矩估计，排除这种集中。这里保留了字符的符号，逐项取绝对值会遇到已知的 $2/3$ 障碍。
3. [交叉块与直线](proof/geometry.tex)先对同一支撑定义重块。每个固定颜色对的重标签至多 $2qT^{-0.03}$ 个。[两级采样](proof/samplers.tex)和[投影插值](proof/interpolation.tex)使每个直线陪集只需保留两个短表。未命中项由单线能量和逐点标记控制。所有删点、选表和标记都发生在证明中，输出矩阵不依赖支撑。
4. [张量框架](proof/frame.tex)把第一层种子的正交投影和第二层种子的加权掩码界分开。[全局求和](proof/assembly.tex)在普通方向使用实际行列度，得到 $O_D(J^{-1/8}(1+\log J))$。混合方向将第一层测试延伸至整个陪集以得到可交换投影，代价为 $O_D(J^{-3/40}(1+\log J))$。两项都比批内误差 $O(J^{-1/20})$ 小，最终 $\delta_{k_\circ}\le C_D J^{-1/20}$。
5. [指定维度](proof/sizes.tex)用 Walsh 张量、整份堆叠和截取实现。基准稀疏度的指数极限满足

```math
\begin{aligned}
  \frac{640077}{960100}&=\frac23+\frac{31}{2880300}\\
       &=\frac23+10^{-5}+\frac{2197}{2880300000}.
\end{aligned}
```

正余量吸收所有 $M^{o(1)}$ 尺寸变化以及上下取整。[算法附录](proof/random_access.tex)核算有限域运算、框架的确定性选取和单项查询成本。

## 结果的边界

- 这是渐近构造。采样器整数 $M_2$ 有 176489 个二进制位。仅 $J\ge M_2$ 就要求 $j\ge4413$，主调度必须满足 $\lfloor\log_2\lfloor\log_2 x\rfloor\rfloor\ge1977045$。这只是启用构造的必要条件，不能据此推断 RIP 从某个具体维度开始成立。小规模条目测试使用全正基底回退和外层 Walsh 调整。
- [支撑上界与消融](proof/construction.tex)给出本构造的稀疏核向量，其支撑至多 $(T_0+1)q^2T/2$。支撑上界的极限指数为 $6401/9601$，大于本文证明可行的指数。[单线下界](proof/support.tex)的等号只刻画文中指定的共同向量核族。一般核向量的最小支撑没有据此确定。
- 各项有限检验用于核对代数、计数和指数。渐近结论来自逐步证明，无法从小域实验外推。

## 审读记录

- [全局交叉块与求和](docs/audits/V3_GLOBAL_AUDIT.md)
- [三次映射、熵反演和局部估计](docs/audits/V3_LOCAL_AUDIT.md)
- [两级采样与插值](docs/audits/V3_SLOPE_AUDIT.md)
- [张量框架、尺寸和复杂度](docs/audits/V3_FRAME_AUDIT.md)

审读报告保留了各自核查时的文件指纹。全局审读后还补入了不扩展陪集时投影不交换的例子，并细化了核向量支撑结论。
