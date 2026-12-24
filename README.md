# P 对 NP：证明过程草稿、闭合引理与限制定理

> **状态声明**：本文记录一次针对 **P vs NP** 的证明尝试全过程。**最终未得到无条件证明**；所有结论严格区分【已证】【条件定理】【外部定理】【候选引理】与【实证】标签。请勿将文中的条件定理或外部定理引用误读为 P≠NP 已被解决。

**配套文件（点击可直接查看源码或原始数据）：**

- 验证脚本：[`verify_components.py`](./verify_components.py)、[`verify_projection.py`](./verify_projection.py)、[`verify_conservation.py`](./verify_conservation.py)
- **Lean 4 形式化**：[`lean/PvsNPDraft.lean`](./lean/PvsNPDraft.lean)（纯 Lean 核心库，不依赖 Mathlib；已用 Lean v4.37.1 编译通过并核对公理依赖，说明见 [`lean/README.md`](./lean/README.md)）
- 运行结果：[`verification_results.json`](./verification_results.json)、[`projection_results.json`](./projection_results.json)、[`conservation_results.json`](./conservation_results.json)、[`anf_largeness.json`](./anf_largeness.json)
- 复现实验：克隆本仓库后，在仓库根目录运行 `python3 verify_components.py` 等三个脚本（仅依赖 Python 3 标准库与 math/random/itertools，无需第三方包）。

**排版说明**：本文公式使用 GitHub 原生支持的 `$...$` 与 `$$...$$` 语法，在仓库首页与 Blob 页面可直接渲染。

---

状态标签约定：**【已证】** 本文给出完整证明；**【条件定理】** 假设明示且推导闭合；**【外部定理】** 引用已发表定理并给出出处；**【候选引理】** 正在尝试证明；**【实证】** 有限规模计算检验，不作为渐近证明；**【缺口】** 尚未闭合的推理责任。任何一段文字若含“假设 P=NP”或“假设超多项式电路下界”，其结论只在相应假设下成立。


## 1. 目标精确化与证明判据

设 $\mathrm{SAT}$ 为布尔可满足性问题。本文企图排除的是


$$
\mathrm{SAT}\in\mathrm{P},
$$

并由此否定 $\mathrm{P}=\mathrm{NP}$。全程区分**一致算法**与**非一致电路族**。一致算法在输入 $x$ 上执行；非一致电路族 $\{C_n\}$ 在每个长度 $n$ 可配一个固定电路，不要求该电路本身可由多项式时间一致生成。

**【已证】引理 1.1（Cook–Levin 归约把问题集中于 SAT）。**

$$
\mathrm{P}=\mathrm{NP}\iff\mathrm{SAT}\in\mathrm{P}.
$$


证明：若 $\mathrm{P}=\mathrm{NP}$，因 $\mathrm{SAT}\in\mathrm{NP}$ 直接得 $\mathrm{SAT}\in\mathrm{P}$。反向，若 $\mathrm{SAT}\in\mathrm{P}$，任取 $L\in\mathrm{NP}$ 及其多项式时间验证器 $V(x,w)$，把验证器在输入 $x$ 上的计算表写成局部一致性子句 $\Phi_x$。设验证时间至多为 $n^k$，计算表大小为 $O(n^{2k})$，构造 $\Phi_x$ 的时间为关于 $n$ 的多项式；并且 $x\in L$ 当且仅当 $\Phi_x$ 可满足。用多项式时间 SAT 判定器判定 $\Phi_x$ 即得 $L\in\mathrm{P}$。$\blacksquare$

**【已证】引理 1.2（SAT 判定可线性次额外查询恢复一个见证）。**
设 $\mathcal A$ 判定长度为 $N$ 的 CNF 公式的时间不超过 $T(N)$。则存在算法，在至多调用 $\mathcal A$ 共 $n$ 次的条件下，对任意可满足的 $n$ 变量公式 $\varphi$ 输出一个满足赋值；其总时间为


$$
nT(N_{\max})+O(n\lvert\varphi\rvert),
$$

其中 $N_{\max}$ 是过程中简化后公式的最大长度，满足 $N_{\max}\le\lvert\varphi\rvert$。

证明：对变量依次维护前缀赋值 $\sigma$。不变量为“存在某个把前 $i$ 个变量固定为 $\sigma$ 的满足赋值”。初始 $\sigma=\varepsilon$，不变量由可满足性成立。第 $i+1$ 步把 $\sigma$ 扩展为 $\sigma0$，得到简化公式 $\varphi_{\sigma0}$ 并调用 $\mathcal A$。若可满足，扩展前缀为 $\sigma0$；否则令扩展为 $\sigma1$。由于原前缀允许至少一个满足赋值，而 $\sigma0$ 不允许，扩展后的 $\sigma1$ 必然允许。所有变量固定后所得完整赋值满足 $\varphi$。每次简化在 $O(\lvert\varphi\rvert)$ 时间内完成。$\blacksquare$

**【实证】** 随文脚本 `verify_components.py` 用穷举解模拟上述判定器，测试了 3,000 个小 CNF 公式，满足见证恢复成功率 $100\%$，并另对随机映射的前缀原像不变量做了 2,000 次试验，共 8,000 次前缀扩展，无不变量破坏。这些实验只检查逻辑实现与不变量，不为渐近时间下界提供证据。

**【已证】引理 1.3（固定时间算法的电路规模上界）。**
若确定型多带图灵机 $M$ 在长度 $n$ 输入上的运行时间不超过 $T(n)$ 且 $T(n)\ge n$，则判定其语言长度 $n$ 截断的布尔电路存在规模为 $O(T(n)^2)$ 的实现；采用更精细的通用图灵机在电路中的模拟可写成 $O(T(n)\log T(n))$。本文只使用容易验证的粗界 $O(T(n)^2)$。

证明：把 $T(n)$ 步计算排成 $T(n)$ 层配置。每层只保留至多 $O(T(n))$ 个非空白磁带格与固定大小的状态、读写头位置编码。下一层每个格子的新状态只由上一层固定半径邻域决定，因此用一个常数大小电路计算；把 $T(n)$ 层中各位置小电路连接，门数至多为时间层数、层内位置数和常数因子三者的乘积，即 $O(T(n)^2)$。$\blacksquare$

**【已证】推论 1.4（非一致超多项式电路下界足够推出 $\mathrm{P}\neq\mathrm{NP}$）。**
若对 SAT 满足：对每个固定常数 $k$，都有 $n_k$ 使所有 $n\ge n_k$ 上最小电路规模满足 $\operatorname{CC}(\mathrm{SAT}_n)>n^k$，则 $\mathrm{SAT}\notin\mathrm{P}$，从而 $\mathrm{P}\neq\mathrm{NP}$。

证明：反设 $\mathrm{SAT}\in\mathrm{P}$，取运行时间 $O(n^d)$ 的判定算法。由引理 1.3 得 $\operatorname{CC}(\mathrm{SAT}_n)=O(n^{2d})$。固定 $k>2d$，对充分大的 $n$，$n^k$ 严格超过该 $O(n^{2d})$ 上界，与下界矛盾。$\blacksquare$

注意反向命题在形式上不直接成立：$\mathrm{P}\neq\mathrm{NP}$ 只表示 SAT 无多项式时间一致算法，是否自动推出 SAT 无多项式规模非一致电路正是更强的非一致分离问题。因此本文不把 $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ 当成已知等价命题。

---

## 2. 无条件闭合的两块基石

### 2.1 从 ETH 到 $\mathrm{P}\neq\mathrm{NP}$ 的完整条件证明

**定义（长度形式指数时间假设 $\mathrm{ETH}_{\mathrm{len}}$）。** 存在常数 $\varepsilon>0$，使得长度参数为 $N$ 的 3-SAT 不存在运行时间为 $2^{o(N)}$ 的确定型算法。文献中常见的变量数形式为：存在 $k$，3-SAT 不能以 $2^{s n}$（$s<1/k$）时间求解。由 Impagliazzo–Paturi–Zane 的 Sparsification Lemma，可把变量数形式归约到子指数稀疏实例并连接长度形式；这里把 Sparsification Lemma 作为【外部定理】引用，来源见（[Impagliazzo–Paturi–Zane 原文，第 2 节 Sparsification Lemma](https://cseweb.ucsd.edu/~russell/ipz.pdf)）或标准参数化复杂性教材。若采用长度形式，则下面的证明不依赖该外部归约。

**【条件定理】定理 2.1。** $\mathrm{ETH}_{\mathrm{len}}\Rightarrow\mathrm{P}\neq\mathrm{NP}$。

证明：反设 $\mathrm{P}=\mathrm{NP}$。由引理 1.1，存在常数 $d$ 和确定型算法在时间 $O(N^d)$ 内判定长度 $N$ 的 SAT。3-SAT 是 SAT 的子语言，其编码长度 $N$ 同样以 $O(N^d)$ 时间被判定。取 $o(N)$ 为任意趋于无穷的函数增长对照：当 $N$ 充分大时，


$$
\log_2(N^d)=d\log_2 N=o(N).
$$

故 $O(N^d)\subseteq2^{o(N)}$，与 $\mathrm{ETH}_{\mathrm{len}}$ 矛盾。再由引理 1.1 得 $\mathrm{P}\neq\mathrm{NP}$。$\blacksquare$

截至 2026 年 12 月 24 日，文献中有新的 ETH 反证宣称处于审查与争议中（[2026 年状态汇总](https://cairn-commons.com/status)），但“ETH 为真”本身仍是开放假设；所以定理 2.1 是严密的条件定理，不能把假设当已知结论。

### 2.2 SAT 不属于 $\mathrm{AC}^0$，以及它与一般电路之间的鸿沟

**【外部定理】** Razborov–Smolensky：对固定素数 $p$，有 $\mathrm{PARITY}\notin\mathrm{AC}^0[p]$；因此若 $p\ne2$，更有 $\mathrm{PARITY}\notin\mathrm{AC}^0$。（经典文献背景与综述见 [Arora–Barak 教材相关章节](https://theory.cs.princeton.edu/complexity/)。）

**【已证】定理 2.2。** $\mathrm{SAT}\notin\mathrm{AC}^0$。

证明：对奇素数 $p$ 证明更强的 $\mathrm{SAT}\notin\mathrm{AC}^0[p]$ 即可，因为 $\mathrm{AC}^0\subseteq\mathrm{AC}^0[p]$。对 $p=3$ 等情形，取奇偶函数。把奇偶编码为 CNF 公式，使用辅助变量 $t_j$ 表示前 $j$ 个输入的奇偶：


$$
t_1\leftrightarrow x_1,\qquad
t_j\leftrightarrow(t_{j-1}\oplus x_j)\ (2\le j\le n),\qquad t_n.
$$


每个等价关系只涉及 3 个变量，能用固定数目、固定长度的子句写成 CNF；总子句数为 $O(n)$，公式长度 $O(n)$。构造该公式的电路只用固定深度的 AND/OR/NOT 门，门数 $O(n)$。设 $\mathrm{SAT}\in\mathrm{AC}^0[p]$，把归约电路的输出端接入多项式规模、固定深度的 SAT 判定电路，所得电路仍在 $\mathrm{AC}^0[p]$ 内，却计算 $\mathrm{PARITY}$。这与 $\mathrm{PARITY}\notin\mathrm{AC}^0[p]$（取任意奇素数 $p$）矛盾。而 $\mathrm{AC}^0\subseteq\mathrm{AC}^0[p]$ 给出 $\mathrm{SAT}\notin\mathrm{AC}^0$。$\blacksquare$

**为什么不能由此推出 $\mathrm{P}\neq\mathrm{NP}$**：定理 2.2 限制的是**固定深度**且只允许 $\mathrm{AND},\mathrm{OR},\mathrm{NOT}$ 的电路。若 SAT 有多项式时间算法，由引理 1.3 得到的多项式规模电路深度一般随 $n$ 增长，或即使深度为 $O(n^d)$ 也远非固定深度。把深度 $D$ 的共享电路展开为无共享公式树，规模最坏按 $2^{O(D)}$ 放大；固定深度归约不能消除这个因子。定理 2.2 与推论 1.4 之间的精确距离，就是“固定深度受限门族下界”到“任意规模的多项式电路下界”的鸿沟。

---

## 3. 为什么直接“对角线化所有多项式时间算法”反复失败

### 3.1 一个可检查的相对化准则

**【外部定理】Baker–Gill–Solovay（BGS）。** 存在谕示 $A,B$，使得


$$
\mathrm{P}^{A}=\mathrm{NP}^{A},
\qquad
\mathrm{P}^{B}\neq\mathrm{NP}^{B}.
$$

BGS 原文及背景见（[相对论化障碍的经典文献资料](https://doi.org/10.1137/0204037)，或直接检索 Baker–Gill–Solovay 1975 原始报告）。

**【已证，按下文明确界定的句法类】引理 3.1（相对化闭合规则引理）。**
设一个证明系统只允许以下推导步骤，并且所有机器构造对谕示作同一相对化处理：

1. 在模拟另一台机器时逐句复制转移规则，允许向谕示提问一次、花费一个单位时间；
2. 给语言增加可识别的填充后缀，把规模参数从 $n$ 映射到 $p(n)$，并把运行时间阈值同样映射为 $T(p(n))$；
3. 枚举固定机器描述，以指定时钟 $T(n)$ 模拟并翻转结果；
4. 用多项式长度证书表示一个非确定性分支，并用上述模拟验证它；
5. 对任意谕示版本 $O$ 都同样有效的复杂度类闭包和集合包含关系（并集、交集、补集对补集类的映射等）。

若一个使用这些步骤的证明能无条件推出 $\mathrm{P}\neq\mathrm{NP}$，把每个机器和谕示查询替换为其 $O$-相对版本后，同一推导在形式逻辑上逐步成立（所有时钟、填充规模和模拟开销的界均不依赖 $O$ 的内部内容）。于是该证明也应无条件推出 $\mathrm{P}^{O}\neq\mathrm{NP}^{O}$ 对所有谕示 $O$ 成立。取 BGS 的 $A$ 便得到 $\mathrm{P}^{A}\neq\mathrm{NP}^{A}$，与 $\mathrm{P}^{A}=\mathrm{NP}^{A}$ 矛盾。故这类证明步骤的任意组合不能闭合 $\mathrm{P}\neq\mathrm{NP}$。$\blacksquare$

这条引理的意义不是“对角线法毫无用处”：确定性时间层次定理确实使用对角线，而且相对化后对每个谕示都成立。它的限制在于**被对角化的类与构造出的语言类处于同一相对化尺度**，从而只能证明诸如固定时间类内部的层次，不能同时保持“被对角化类是 NP”与“目标对角语言属于固定多项式时间算法可枚举的族”这两个不等价的对齐条件。

### 3.2 一个典型伪证明的逐行审计

**伪命题草稿：**

> 枚举所有多项式时间机器 $M_1,M_2,\ldots$。在第 $n$ 个阶段选择长度 $n$ 的输入 $x_n$，模拟 $M_n(x_n)$ 到 $n^{k_n}$ 步并翻转结果，把产生的语言叫 $D$。由对角线构造 $D\notin\mathrm{P}$。再把 $D$ 多项式归约到 SAT，即可证明 SAT 不易。

**【已证】命题 3.2：上述 $D$ 不必属于 NP，且其构造时间可能超多项式；若为了让它属于 NP 而人为限定模拟，下述对角线结论消失。**

证明分两种情况：

- **允许第 $n$ 阶段花 $n^{k_n}$ 步模拟。** 如果 $k_n\to\infty$，阶段 $n$ 的工作时间下界是 $n^{k_n}$，不再是输入长度 $n$ 的任何固定多项式。枚举机器编号若放入输入中，阶段长度参数与输入长度也不再等同。因此“$D\notin\mathrm{P}$”只相对于所构造的确定语言 $D$ 成立，而“$D\in\mathrm{NP}$”没有建立。要把 $D$ 编码进多项式非确定时间，验证者需要证书引导跳过枚举前缀，但“前面所有机器均已在各自选定输入上被正确翻转”包含对这些机器模拟轨迹的全局一致性断言；在只允许列 3.1 第 4 步的局部证书验证时，这种模拟正是相对化模拟，且证书大小可能达到被模拟的时钟尺度。
- **强行给 $D$ 设固定的验证时钟 $n^c$。** 则当枚举到运行时间阈值为 $n^{k_n}>n^c$ 的机器时，验证器在时钟终止前没有义务给出模拟答案。若把“未完成的模拟”视为拒绝，翻转构造可能并不对齐该机器的真实输出；若用非确定分支猜“将拒绝”或“将接受”，同一个分支在时钟内可只返回符号，却未验证该分支对应完整计算。故逆命题 $D\in\mathrm{NP}$ 没有推出 $D$ 仍然欺骗原枚举机器。

两种修补都失败，且整个过程由 3.1 中的模拟、填充、枚举、局部证书验证步骤组成，也再次说明它落入相对化障碍。$\blacksquare$

---

## 4. 主攻线：把目标换成“稀疏元问题的略超线性下界”

与其直接证明 SAT 超多项式电路下界，更现实的非传统路线是 **hardness magnification（硬度放大）**：对特定稀疏语言 $L$，证明一个只比已知上界稍强的弱下界，就能自动放大成 $\mathrm{NP}\not\subseteq\mathrm{P/poly}$。这与朴素 SAT 路线不同，因为目标函数 $L$ 是精心选出的元问题，其“小电路存在”同时给语言本身和给一大类派生问题提供了极强的压缩结构。

### 4.1 放大定理的精确充分形式

**【外部定理】稀疏 NP 语言硬度放大（McKay–Murray–Williams / Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam 等相关工作的表述）。**
存在一个固定形式如下：若存在 $\varepsilon>0$ 和语言 $L\in\mathrm{NP}$，满足

1. **稀疏性：** $L$ 在每个输入长度 $N$ 上的 YES 实例数为 $2^{N^{o(1)}}$；
2. **略超线性下界：** $L\notin\mathrm{Circuit}[N^{1+\varepsilon}]$（每个固定大小电路上界常数按定理参数固定；这里 $N$ 指输入长度），

则对每一个固定常数 $k$，$\mathrm{NP}$ 中某些语言不共享规模为 $N^k$ 的非一致电路，即


$$
\mathrm{NP}\not\subseteq\mathrm{Circuit}[N^k]\quad\text{对所有 }k\text{ 同时成立（等价写为 NP 在 P/poly 之外）}.
$$

相关原文对“所有适当稀疏 NP 语言”的表述见（[Hardness Magnification for all Sparse NP Languages，摘要及模型推广](https://eccc.weizmann.ac.il/report/2019/118/download)，正式文献记录见 [MIT DSpace 摘要](https://dspace.mit.edu/handle/1721.1/137492?show=full)）。这类定理的另一关键形式不要求电路下界本身，而允许把假设替换为对特定小空间、略超线性时间算法的抗建议下界；其证明用非一致压缩、语言归约和类内部打包，不属于本稿已逐步重证的初等部分，故标为【外部定理】而非本文新证。

**【已证】推论 4.1。** 若满足上述稀疏放大定理前提，则 $\mathrm{P}\neq\mathrm{NP}$。

证明：因为 $\mathrm{P}\subseteq\mathrm{P/poly}$。若 SAT 有规模 $N^{d}$ 的非一致电路，虽然不能立即说所有 NP 语言都有同一幂次电路，但 $\mathrm{P}=\mathrm{NP}$ 会让每个固定语言的固定算法转成固定多项式电路。更直接地：若 $\mathrm{P}=\mathrm{NP}$，任取 NP 语言 L′，它有确定型多项式时间算法，由引理 1.3 有固定多项式规模电路，故 $\mathrm{NP}\subseteq\mathrm{P/poly}$。这与放大的结论 $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ 矛盾，而 $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ 本身又比 $\mathrm{P}\neq\mathrm{NP}$ 强，故直接推出 $\mathrm{P}\neq\mathrm{NP}$。$\blacksquare$

严格地说，上述结论链为

$$
\begin{aligned}
\text{稀疏元问题的 }N^{1+\varepsilon}\text{ 下界}
&\Rightarrow \mathrm{NP}\not\subseteq\mathrm{P/poly}
\quad(\text{外部硬度放大定理})\\
&\Rightarrow \mathrm{P}\neq\mathrm{NP}.
\end{aligned}
$$
这比直接以 $\mathrm{SAT}\notin\mathrm{SIZE}(N^k)$ 为目标好：H 型的假设现在被替换成了一个特定稀疏元问题上的 $1+\varepsilon$ 指数下界。

### 4.2 把目标实例化为最小电路尺寸问题 MCSP

**定义 4.2。** 对输入长度为 $N=2^m$ 的函数真值表 $\tau\in\{0,1\}^{N}$，以及规模阈值 $s(N)$，定义

$$
\mathrm{MCSP}[s]=
\{\tau:\ \exists\text{ 扇入二、非共享门数至多为 }s(N)\text{ 的电路 }C\text{ 计算 }\tau\}.
$$


**【已证】命题 4.3（MCSP 属于 NP，并在合适阈值下满足稀疏性）。**
设 $s(N)\ge\log N$ 且 $s(N)\log s(N)\le N^{o(1)}$，则 $\mathrm{MCSP}[s]\in\mathrm{NP}$，且其长度 $N$ 上的 YES 实例数为 $2^{N^{o(1)}}$。

证明分两步。

**成员资格。** 非确定性地猜测一个规模为 $s=s(N)$ 的电路编码。电路编码长度 $O(s\log s)$ 小于输入长度 $N$（在 $s\log s=N^{o(1)}$ 的假设下成立）。要验证候选电路确实计算真值表 $\tau$，对一个由电路构成的**非确定性电路族验证器**而言，可以并行地（即构造一个大的确定性子电路来模拟给定电路 C 在所有 $2^m=N$ 个输入向量上的运行）连接 $N$ 份候选电路 $C$ 的计算副本：第 $a$ 份以输入向量 $a$ 为输入，输出一个比特 $y_a$，再比较字符串 $y_1\cdots y_N$ 与 $\tau$。总模拟电路规模为 $O(N\cdot s)$。因为 $N$ 是输入字符串的长度，$O(N\cdot s)$ 是关于输入长度 $N$ 的多项式。非确定性机器猜测小电路描述并在确定性模拟电路中验证，因此 $\mathrm{MCSP}[s]\in\mathrm{NP}$。

**稀疏性。** 规模为 $s$ 的电路编码数至多为

$$
2^{O(s\log s)}
$$

（为每扇入端选择门或输入的编号，每个编号至多 $\log(2s+N)$ 位；对 $s\ge\log N$ 归并后写成 $O(s\log s)$，取更宽的对数界同样得 $s^{O(1)}$ 指数估计）。每个电路恰好对应一个布尔函数真值表，因此 YES 实例总数不超过编码数。由假设 $s\log s=N^{o(1)}$，得 YES 数至多为 $2^{N^{o(1)}}$。$\blacksquare$

**关键参数选择。** 取


$$
s(N)=N^{1/\log\log N},
$$

则

$$
\log_2 s(N)=\frac{\log N}{\log\log N},
\qquad
\log_2(s\log s)\le \frac{2\log N}{\log\log N}=o(\log N).
$$

因此 $s\log s=2^{o(\log N)}=N^{o(1)}$，满足命题 4.3 的稀疏条件；同时当 $N=2^m$ 时，


$$
s(2^m)=2^{m/\log_2 m\cdot O(1)}=2^{o(m)},
$$

所以阈值在底层变量数 $m$ 的尺度上仍是次指数，而并非微不足道的小常数阈值。这为 MCSP 同时具有结构性与稀疏性提供了精确工作点。

### 4.3 主攻所需基底下界

将命题 4.3 与稀疏放大定理拼接，得到本证明草稿最具体的**候选基底命题**。

**【候选引理 B-MCSP】** 对上述 $s(N)=N^{1/\log\log N}$，存在固定 $\varepsilon>0$ 使得


$$
\mathrm{MCSP}[s]\notin\mathrm{Circuit}[N^{1+\varepsilon}].
$$


**【条件定理】定理 4.4。** 若 B-MCSP 成立，则


$$
\boxed{\mathrm{P}\neq\mathrm{NP}.}
$$


证明：B-MCSP 给出 $N^{1+\varepsilon}$ 一般电路下界；命题 4.3 验证 $L=\mathrm{MCSP}[s]$ 属于 NP 且满足放大定理的稀疏度；外部稀疏放大定理推出 $\mathrm{NP}\not\subseteq\mathrm{P/poly}$；由推论 4.1 推出 $\mathrm{P}\neq\mathrm{NP}$。所有连接步骤已经闭合，除 B-MCSP 和明确引用的外部放大定理外没有引入其他假设。$\blacksquare$

这一结果的意义是把全部剩余问题压缩到一条**单一、具体、形式可写清**的元复杂性下界，且它处于一般电路模型，不直接受 $\mathrm{AC}^0$ 那种固定深度门类型限制。

---

## 5. 本稿新推导的工具定理：投影对角化为什么不能被少数坐标暴力完成

前面尝试为 B-MCSP 做直接构造：挑出真值表的少数位置，设置这些位置的函数值，使所得函数 $f$ 与所有小电路不同。这段推导不依赖电路的具体结构，可以完全精确地写成定理。它是本文在攻击过程中独立导出的一个严格方法限制定理。

### 5.1 投影避开的精确充要条件

设 $\mathcal C$ 为某个给定集合的 $m$ 变量布尔电路（可以先按语法树不同计数，再对函数去重），每个电路计算真值表 $C:\{0,1\}^m\to\{0,1\}$。令真值表全长 $N=2^m$。取坐标子集 $X\subseteq\{0,1\}^m$，$\lvertX\rvert=k$，定义投影


$$
\pi_X(C)=\bigl(C(a):a\in X\bigr)\in\{0,1\}^k,
\qquad
\pi_X(\mathcal C)=\{\pi_X(C):C\in\mathcal C\}.
$$


**【已证】定理 5.1（投影避开定理）。**
存在一个在 $X$ 上的赋值 $b\in\{0,1\}^k$，把它扩展成完整真值表 $f$（其中 $f\vert_X=b$）后满足“$f$ 不等于任何 $C\in\mathcal C$ 计算的全函数”，当且仅当


$$
\pi_X(\mathcal C)\neq\{0,1\}^k.
$$

若只用基数条件保证这件事，则充分条件为


$$
2^k>\lvert\pi_X(\mathcal C)\rvert,
$$

特别地，由 $\lvert\pi_X(\mathcal C)\rvert\le\lvert\mathcal C\rvert$，有


$$
2^k>\lvert\mathcal C\rvert\quad\Longrightarrow\quad
\text{上述对角线扩展存在}.
$$

反过来，若 $\pi_X(\mathcal C)=\{0,1\}^k$，那么 $X$ 上每一个部分赋值都会与至少一个电路的投影完全一致，所以限制在 $X$ 上的对角化不可能成功。

证明：存在扩展避开所有全函数，等价于存在 $b$ 使得没有 $C\in\mathcal C$ 满足 $\pi_X(C)=b$，即等价于 $b\notin\pi_X(\mathcal C)$。$\{0,1\}^k$ 有 $2^k$ 个向量，若子集 $\pi_X(\mathcal C)$ 不覆盖整个超立方体就存在这样的 $b$；若 $\lvert\pi_X(\mathcal C)\rvert<2^k$，鸽巢原理保证它是真子集；若子集等于全集，则每个 $b$ 都被覆盖。其余部分直接由包含关系推出。$\blacksquare$

**注意定理 5.1 的一个细节**：完整函数不相等并不要求在某一个预先指定的单一输入 $a_C$ 上不同，而只要求所选坐标中至少一处不同。因此它把“给每个电路分配一个不同输入点”放松成了“在共同坐标集 $X$ 上找一个不出现的向量”，严格优于逐电路一一配点的朴素对角线。

### 5.2 零扩展的对角线函数自身有短电路：自噬定理

把定理 5.1 找到的 $b$ 按如下规则扩展成完整函数 $f$：在 $X$ 上令 $f=b$，在其余 $N-k$ 个坐标全部令 $f=0$。记其支持集为


$$
B=\{a\in X:f(a)=1\}\subseteq X.
$$


**【已证】定理 5.2（零扩展对角线的自噬规模界）。**
若上述零扩展函数 $f$ 避开所有规模至多为 $s$ 的电路类 $\mathcal C_s$，则必有


$$
s < 3k\log_2 N\quad(\text{对 }N\ge4\text{ 适当调整常数可写 }s=O(k\log N)).
$$

等价地，任何用零扩展投影构造去证明规模 $s$ 下界的方法，其必须指定的坐标数满足必要条件


$$
\boxed{k=\Omega\!\left(\frac{s}{\log N}\right).}
$$


证明：函数 $f$ 非零的位置只可能是 $B\subseteq X$ 中的点，故 $\lvertB\rvert\le k$。为每个固定输入向量 $a\in B$ 构造相等指示器


$$
\chi_a(x)=\bigwedge_{j=1}^m \ell_j(x_j),
\qquad
\ell_j(x_j)=
\begin{cases}
x_j,&a_j=1,\\
\neg x_j,&a_j=0.
\end{cases}
$$

若把输入变量的文字及其非同时作为可用文字计入常数因子，每个 $\chi_a$ 至多 $2m$ 个门；再把所有 $\chi_a$ 用 $\lvertB\rvert-1$ 个 OR 门连接起来，得到的电路恰好计算 $f$，其门数上界为


$$
\operatorname{size}_{\text{easy}}(f)\le \lvertB\rvert(2m)+(\lvertB\rvert-1)\le 3k m
\quad(m=\log_2 N).
$$

若 $s\ge 3k\log_2 N$，则 $\operatorname{size}_{\text{easy}}(f)\le s$，故 $f$ 本身就被一个规模 $\le s$ 的电路计算。这与 $f$ 避开整个 $\mathcal C_s$ 矛盾。因此 $s<3k\log_2 N$，即 $k>s/(3\log_2 N)$。$\blacksquare$

这个定理把一种常见的“构造少量难例即可代表全局下界”的直觉变成了可检验的代数限制：部分赋值在 $X$ 外全部补零后，得到的是一个**支持集极小的稀疏函数**；这类函数的电路复杂度上界直接由支持点数 $k$ 控制。因此若 $k$ 相对于 $s$ 太小，构造出来的函数反而自动落入被攻击的小电路类中，证明自我瓦解。

### 5.3 纯计数保证的不可达性定理

现在把电路编码数量代回定理 5.1。电路类 $\mathcal C_s$ 的每个语法电路可用 O(s log(m+s)) 比特描述，因此其语法电路总数满足


$$
\lvert\mathcal C_s\rvert\le 2^{C_0 s\log(m+s)}
$$

（常数 $C_0$ 只依赖门扇入和编码方式）。若只用电路总数保证 $2^k>\lvert\mathcal C_s\rvert$，则所需坐标数满足


$$
k\ge C_0 s\log(m+s)
$$

这一计数尺度。这里 $N=2^m$，对目标 $s>N^{1+\varepsilon}$ 且固定 $\varepsilon>0$，有

更精确地，对 $m=\log_2 N$ 和 $s\ge m$，有 $m+s\le2s$，从而


$$
\log(m+s)=O(\log s)=O(\log N)
$$

（因 $s\le N$ 若只讨论至多指数规模的电路；若 $s>N$，用 $m+s\le2s$ 得 $\log(m+s)\le\log(2s)=O(\log s)$，而目标规模下界一般也假定 $s\le2^{O(m)}$，故 $\log s=O(m)$）。统一写成关于 $m$ 的安全形式：


$$
k_{\text{count}}\ge \Omega\!\bigl(s\log(m+s)\bigr).
$$


**【已证】定理 5.3（纯计数投影保证不能证明超线性真值表电路下界）。**
考虑电路规模参数 $s=N^{\alpha}$（固定 $\alpha>1$，且 $s\le N^{O(1)}$），并限制所选坐标数满足物理上限 $k\le N$。若证明方法只通过不等式


$$
2^k>\lvert\mathcal C_s\rvert
$$


来推出“存在 $b$ 避开所有投影”，而不利用 $\pi_X(\mathcal C_s)$ 中函数值的结构合并，那么它不能为任何 $\alpha>1$ 证明所需的下界。对于规模指数 $1<\alpha\le\alpha_{\max}$（使得 $s\log(m+s)\ge c_\alpha N^{1+\varepsilon}$，取 $0<\varepsilon<\alpha-1$），所需计数坐标数为


$$
k\ge \Omega\bigl(N^{\alpha}\log N\bigr)>N,
$$

与 $k\le N$ 矛盾。

证明：当 $s=N^\alpha$、$\alpha>1$ 时，$\log(m+s)=O(\log N)$ 且 $s/\log N\to\infty$。因此 $s\log(m+s)$ 与 $N$ 的比值至少为 $\Omega(N^{\alpha-1}/\log N)\to\infty$。所以只要 $N$ 足够大，使 $2^k>\lvert\mathcal C_s\rvert$ 成立的 $k$ 必然超过 $N$。另一方面，定理 5.1 中 $k\le N$，因为真值表一共只有 $N$ 个坐标。故“仅靠全局电路编码总数保证 $2^k>\lvert\mathcal C_s\rvert$”的方法在目标下界指数 $\alpha>1$ 时不可用。$\blacksquare$

### 5.4 两条定理合起来给出的准确边界

定理 5.2 与定理 5.3 并不证明 B-MCSP 是假的。它们否定的是两种特定证明机制：

1. **少量坐标的零扩展局部对角线**：被定理 5.2 排除，因为 $k\ll s/\log N$ 时构造出的函数有小电路；
2. **只靠电路编码总数的投影保证**：被定理 5.3 排除，因为 $k\ll s\log N$ 时计数不等式不成立，而目标 $s=N^{1+\varepsilon}$ 需要的计数尺度超过全部 $N$ 个坐标。

仍开放的可能性是：利用 $\pi_X(\mathcal C_s)$ 的**结构性折叠**——即大量不同语法电路在任意选定 $X$ 上投影重复，使得 $\lvert\pi_X(\mathcal C_s)\rvert\ll\lvert\mathcal C_s\rvert$——从而不需要 $2^k>\lvert\mathcal C_s\rvert$，只需要 $2^k>\lvert\pi_X(\mathcal C_s)\rvert$。但注意：对于固定坐标子集 $X$，能够低成本且精确估计 $\lvert\pi_X(\mathcal C_s)\rvert$ 的方法，本身相当于一种受限的电路枚举/计数算法；如果它能处理足够大的 $X$，其运行时间与电路编码规模之间的关系正是新的困难所在。这是把问题从“盲目对角线”推进到“投影压缩估计”的具体下一步。

### 5.5 穷举实验核对

脚本 `verify_projection.py` 对四元变量的扇入二 AND/OR/NOT/常量电路枚举了规模不超过 $s=1,2,3$ 的语法电路，并在所有大小 $k=1,2,3,4$ 的坐标子集 $X$ 上穷举检查 $\pi_X(\mathcal C_s)$ 是否覆盖 $\{0,1\}^k$。结果如下（有限实验只验证程序与具体小类行为）：

| 规模上界 $s$ | 不同函数投影类大小 | 语法电路 AST 数 | 所测范围内最小成功 $k$ |
|---:|---:|---:|---:|
| 1 | 22 | 84 | 3 |
| 2 | 90 | 2,034 | 4 |
| 3 | 318 | 62,952 | 4 |

每个找到避开向量的坐标集都额外验证了：零扩展函数的计算与构造电路指示器一致，且不等于任何规模 $\le s$ 电路的功能。结果保存在 `projection_results.json`。

### 5.6 非零背景版本：困难度守恒定理

定理 5.2 只用零背景；一个明显修补是允许在 $X$ 之外填一个较难函数 $h$，而不全填 0。现在证明这个修补不能把简单函数凭空变成困难函数。

设 $X\subseteq\{0,1\}^m$，$\lvertX\rvert=k$，部分赋值为 $b\in\{0,1\}^k$，背景函数为 $h$。定义覆盖函数 $f$：


$$
f(a)=
\begin{cases}
b_a,&a\in X\text{ 且 }b\text{ 在 }a\text{ 处的坐标为 }b_a,\\
h(a),&\text{其他位置}.
\end{cases}
$$

把 $X$ 中的位置按顺序记为 $a^{(1)},\dots,a^{(k)}$，对应赋值为 $b_1,\dots,b_k$。定义修正函数


$$
\Delta(x)=\sum_{i=1}^{k}\bigl(h(a^{(i)})\oplus b_i\bigr)\chi_{a^{(i)}}(x)
\quad(\text{其中求和为 XOR}),
$$

则


$$
f=h\oplus\Delta .
$$

验证很直接：当 $x\notin X$ 时，所有 $\chi_{a^{(i)}}(x)=0$，故 $f(x)=h(x)$；当 $x=a^{(i)}$ 时，只有 $\chi_{a^{(i)}}(x)=1$，修正量为 $h(a^{(i)})\oplus b_i$，所以 $h(x)\oplus h(x)\oplus b_i=b_i$。

**【已证】定理 5.4（局部覆盖的困难度守恒）。**
设背景 $h$ 由某个大小为 $t$ 的电路计算，则上述 $f$ 可由一个大小不超过


$$
t+C_1k\log N
$$

的电路计算，其中 $C_1$ 是只依赖固定门模型的常数（粗略取 $C_1=4$ 已足够）。因此，如果 $f$ 不被 $\mathcal C_s$ 中任何电路计算，则背景 $h$ 的电路复杂性满足


$$
\operatorname{CC}(h)\ \ge\ s-C_1k\log N\quad(\text{即任何计算 }h\text{ 的电路规模都至少达到该尺度}).
$$

更精确地说：若存在 $h$ 的电路大小满足

$$
t\le s-C_1k\log N,
$$

则覆盖得到的 $f$ 也会落入 $\mathcal C_s$。

证明：修正电路需要 $k$ 个相等指示器 $\chi_{a^{(i)}}$，每个 $O(\log N)$ 门；把非零修正点用 OR/XOR 汇总并与背景电路输出异或，又增加 $O(k)$ 门。总计修正常数门数 $O(k\log N)$，加上背景电路 $t$ 门。若 $t+C_1k\log N\le s$，所得电路属于 $\mathcal C_s$，与 $f$ 避开 $\mathcal C_s$ 矛盾。取逆否命题即得背景电路规模下界。$\blacksquare$

这个定理是局部对角线思路的根本瓶颈：当覆盖代价 $C_1k\log N$ 很小（如 $o(s)$）时，证明“$f$ 超出 $\mathcal C_s$”并不比“背景 $h$ 已超出约 $s-o(s)$ 的电路类”更容易。**局部投影覆盖了什么，并没有创造困难度；它只保留了背景困难度减去一个修正成本。** 这把定理 5.2 从“零扩展特例”推广到了“任意背景扩展”。

### 5.7 一个同时具备构造性和大性的自然性质为何仍然无用

为了检验一个候选电路下界不变量，下面给一个完全初等、参数精确的性质。设函数有 $m$ 个变量，真值表长度 $N=2^m$。代数正规形（ANF）为


$$
f(x)=\bigoplus_{S\subseteq\{1,\dots,m\}}a_S\prod_{i\in S}x_i .
$$

考虑性质


$$
P(f)\iff a_{\{1,\dots,m\}}=1\ \text{（即 }\deg(f)=m\text{）}
\quad\text{且}\quad
\sum_S a_S\ge N/2 .
$$


**【已证】定理 5.5（$P$ 满足构造性与大性，但不具有超多项式下界用途）。**

**(i) 构造性：** 对长度为 $N$ 的真值表做 $m$ 轮标准 Möbius 变换，得到全部 $a_S$。每轮对 $N/2$ 对位置做 XOR，因此时间 $O(mN)=O(N\log N)$。这在真值表长度 $N$ 的多项式时间内完成。

**(ii) 大性：** 把全部 ANF 系数 $(a_S)_S$ 独立均匀随机选取，由于 Möbius 变换是线性可逆变换，得到的函数均匀分布在整个 $\{0,1\}^N$ 上。事件 $a_{\text{full}}=1$ 的概率为 $1/2$。在此条件下，其余 $N-1$ 个系数独立均匀，故 ANF 权重为


$$
W=1+\mathrm{Bin}(N-1,\tfrac12),
$$

均值为 $1+(N-1)/2=N/2+1/2$。由二项分布中位数性质，
$\Pr(W\ge N/2\mid a_{\text{full}}=1)\ge1/2$。所以 $P$ 在所有 $2^N$ 个函数中的比例至少为


$$
\frac12\cdot\frac12=\frac14 .
$$

对 $m=4$，脚本精确穷举得到该比例为 **0.3481903076**，高于理论下界 $1/4$。

**(iii) 无用性：** NOR 函数


$$
\mathrm{NOR}_m(x)=\neg(x_1\vee\cdots\vee x_m)
$$

只在全零输入取 1。它在全零输入处对任意阶乘积单项式的取值均为 $1$，而在任意非全零输入处，含有非零变量的所有单项式取值 0；由满次数等式或直接用数值 Möbius 变换验证（$m=4$ 已在脚本断言），其 ANF 为


$$
\mathrm{NOR}_m(x)=\bigoplus_{S\subseteq[m]}\prod_{i\in S}x_i .
$$

所以 NOR 的次数为 $m$，ANF 权重为 $N\ge N/2$，满足 $P$。另一方面，它只需 $m-1$ 个 OR 门和 1 个 NOT 门即可计算，电路规模 $m=O(\log N)$。对任意固定 $k$，当 $N$ 足够大时 $O(\log N)<N^{1/k}$。因此 $P$ 不能用来证明“满足 $P$ 的函数需要超多项式（相对真值表长度 $N$ 而言甚至超过任意固定幂次）电路”。

结论：$P$ 是构造性、大性都明确成立的性质，但它无用。自然证明障碍的核心不在“容易测试的性质是否存在”，而在于**有用性**——要把测试门槛抬到排除 NOR 这类极简单函数的位置，性质通常会失去大性或构造性。$\blacksquare$

---

## 6. 对剩余三条直接攻击路线的闭合排除

### 6.1 超线性电路下界没有“小段局部证书”

把定理 5.2 的规模比较推到目标 $s>N^{1+\varepsilon}$ 上，会得到比“零扩展方法失败”更强的事实：**不仅是某一种证明写法失败，而是相应的部分赋值根本不存在。**

**【已证】定理 6.1（部分赋值补全饱和定理）。**
设 $\mathcal C_s$ 为所有规模至多为 $s$ 的电路。若


$$
s\ge 3N\log_2 N,
$$

则对任意坐标子集 $X\subseteq\{0,1\}^m$（其中 $\lvertX\rvert=k\le N$）都有


$$
\boxed{\pi_X(\mathcal C_s)=\{0,1\}^k.}
$$

换言之，任意一小段真值表内容 $b\in\{0,1\}^k$ 都存在某个规模为 $s$ 的电路把它补全。

证明：对任意给定 $b$，按定理 5.2 的零扩展构造一个支持集为 $B\subseteq X$ 的函数 $f$。该函数由大小不超过 $3k\log_2 N$ 的电路计算。因为 $k\le N$，所以


$$
\operatorname{size}_{\text{easy}}(f)\le3k\log_2N\le3N\log_2N\le s .
$$

故 $f$ 本身就是 $\mathcal C_s$ 中某个电路计算的函数，而 $f\vert_X=b$。所以 $b\in\pi_X(\mathcal C_s)$。由于 $b$ 任意，投影集合等于整个超立方体。$\blacksquare$

**推论。** 对 B-MCSP 的目标 $s=N^{1+\varepsilon}$，当 $N$ 足够大时，$s=N^{1+\varepsilon}\gg3N\log_2N$，从而定理 6.1 适用。因此不存在任何长度 $k\le N$ 的部分赋值 $b$，使得“避开 $b$”成为某电路不属于 $\mathcal C_s$ 的局部证明。要证一个具体函数超出 $\mathcal C_s$，证书必须依赖**全部或全局结构关系**，不能只靠抽取 $k$ 个真值表点核对。

### 6.2 双方通信复杂度经标准转换为何够不到这个下界

对输入变量数 $m$ 的布尔函数 $f$，把输入位分给 Alice 和 Bob。若他们有一个确定性通信协议，通信量至多 $C$ 比特，则协议是一个深度至多为 $C$ 的树（忽略每个内部节点同时发送多比特时把树高放大常数倍），叶节点数至多 $2^{O(C)}$。把协议树转为电路，即对每个叶节点判断通信路径是否发生，电路规模至多 $2^{O(C)}$。故若最小电路规模大于 $S$，该标准转换只能推出


$$
C=\Omega(\log S).
$$


当目标 $S=N^{1+\varepsilon}$、$N=2^m$ 时，所需通信下界是


$$
C=\Omega(\log S)=\Omega(\log N)=\Omega(m).
$$

而任意函数在协议“一方直接发送自己的全部输入位”下的确定性通信复杂度上界就是 $O(m)$ 比特。因此标准协议树转换需要的 $\Omega(m)$ 下界与 $O(m)$ 平凡上界是**同一数量级**，并不自动产生矛盾。要使它成为工具，必须给出比标准协议树转换强指数级的压缩模拟（把 $S$ 规模电路压缩成 $o(\log S)$ 或极低通信量协议），而证明这种模拟本身又等价于一种强电路压缩下界/算法突破。这解释了为什么“电路下界⇔通信下界”的朴素期望在此处失灵。

### 6.3 自指小电路构造的不动点审计

尝试构造一个电路 $C$，用输入 $x\in\{0,1\}^m$ 现场生成一张真值表 $T(x)$ 交给假设的小 MCSP 判定电路 $A$，并令 $C(x)=A(T(x))$，希望从“若 $A$ 正确则 $C$ 很小，若 $C$ 很小又必须被 $A$ 说小”中制造矛盾。现在把这部分推导严格写完，并指出循环出在哪里。

设联合函数


$$
G(x,a)=T(x)_a
$$

由规模为 $t$ 的电路计算，其中 $x\in\{0,1\}^m$，$a\in\{0,1\}^m$ 是真值表坐标索引。对任意固定的 $x=x_0$，把联合电路的 $x$ 输入硬编码为常量 $x_0$，得到一张电路 $G_{x_0}$，其输入是 $a$，输出为 $T(x_0)_a$。于是


$$
\operatorname{CC}\bigl(f_{x_0}(a):=T(x_0)_a\bigr)
\le t .
$$

硬编码不增加门数；至多清理常量扇入后不减少上界。因此，只要 $t\le s$，每一张被喂给 $A$ 的真值表 $T(x)$ 都对应一张规模至多为 $s$ 的电路 $G_x$。若 $A$ 是 $\mathrm{MCSP}[s]$ 的正确判定器，则对所有 $x$ 都有 $A(T(x))=\mathrm{YES}$，从而


$$
C(x)=A(T(x))\equiv1.
$$


**【已证】命题 6.2（联合小生成电路自指构造只产生恒真输出，不产生对角线矛盾）。**
若生成器 $T$ 的联合电路规模 $t\le s$ 且 $A$ 在输入上正确判定 $\mathrm{MCSP}[s]$，则由 $C(x)=A(T(x))$ 构造出的 $C$ 是恒真函数，不是与自身定义冲突的函数。若想让某些 $T(x)$ 超出 $s$，则生成它们的联合电路规模 $t$ 本身必须超过 $s$（否则硬编码立即给出 $s$ 规模电路）。因此矛盾依赖的一个必要前提——“所有输入给 $A$ 的函数其实都很小，但同时又有人很大”——在联合生成电路很小的情况下根本不可能成立。

若放弃“硬编码连接、前向无反馈”的联合电路，而允许把 $C$ 的输出反馈给 $T$ 再输入 $A$，得到的就不再是合法的普通有向无环电路，而是带环模拟器；它等价于一个布尔方程 $y=F(y)$，其在某输入上的值可以有不动点、多不动点或无确定解。把非确定性求不动点写成验证问题只会引入额外的搜索，不能直接充当 SAT 的多项式算法。

---

## 7. 三大形式障碍对本稿候选路线的具体审计

1. **相对论化（BGS）**：第 3 章的枚举、时钟模拟、翻转、证书局部检查与填充均通过引理 3.1 的相对化审计。本稿由此没有把这些步骤伪装成非相对化下界。B-MCSP 若最终成功，必然要在某处使用 SAT/电路**内部语义**（如门的连线结构、局部求值代数、MCSP 的语法生成机制），而不是只把电路当作可相对模拟的黑盒机器。
2. **自然证明障碍**：第 5.7 节具体构造了一个可测、覆盖至少 $1/4$ 函数、却完全无用的 $P$，说明满足前两条并不自动有用。反过来，如果 B-MCSP 的候选证明方法是一个构造性且在随机函数中占非忽略比例的性质，它会落入 Razborov–Rudich 框架。关于硬度放大是否绕过自然证明，已有工作给出的精确证据是：某些近似 MCSP 的略超线性下界会推出不存在针对 P/poly 的 P/poly-自然性质，说明这类强放大本身就与“自然性质普遍存在”相冲突（[Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam 相关综述原文](https://arxiv.org/html/1911.08297v1)）。这支持把注意力放在特定稀疏元问题，而非随机函数性质上。
3. **代数化障碍**：Aaronson–Wigderson 表明，算术化、IP=PSPACE 式证明中的低次延拓技巧并不自动解决 P 对 NP（[原始论文 PDF](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/SCOTT/alg.pdf)）。本稿前面试图用 ANF 次数和权重作低次代数指标，已被定理 5.5 明确证伪其有用性；这条失败证据与代数化障碍的方向一致。
4. **局部性障碍（针对硬度放大）**：已知许多弱电路下界证明对“增加低扇入任意谕示门”也不敏感，而放大证明在同样谕示扩展下无法把弱下界传成强下界，这种失配被称为局部性障碍（[相关综述及局部性讨论](https://arxiv.org/html/2012.14095v1)）。对我们的 B-MCSP，这给出一条直接验收标准：若一个基底证明在把 $\mathcal C_s$ 扩大成允许子线性扇入谕示门的电路类后仍然原样成立，它通常就属于局部化技术，不能指望借助现有放大器通关。反过来，第 5.6 节的困难度守恒恰好利用的是**局部覆盖成本与电路规模之间的非局部传播**，但它只守恒已有困难，不创造困难；因此局部性障碍在 B-MCSP 上并未被本文绕过，而是被更准确地定位到了“基底困难度必须来自何处”。

---

## 8. 最终收束：本轮过程得到的已证结果、完整条件链与唯一剩余缺口

### 8.1 已闭合且可独立使用的成果

1. $\mathrm{P}=\mathrm{NP}\iff\mathrm{SAT}\in\mathrm{P}$，以及 SAT 判定转见证恢复的自归约定理与实验核对。
2. $\mathrm{ETH}_{\mathrm{len}}\Rightarrow\mathrm{P}\neq\mathrm{NP}$ 的完整证明，明确区分了假设与已证事实。
3. $\mathrm{SAT}\notin\mathrm{AC}^0$ 的证明，并严格说明固定深度受限门下界为何不能直接推出一般超多项式电路下界。
4. BGS 下，所有仅由相对化模拟、填充、时钟翻转、局部证书验证组成的证明步骤组合不能闭合 P≠NP 的句法判据，以及典型伪对角证明两种修补方式失败的逐行证明。
5. MCSP 的成员资格与稀疏性定理：对 $s(N)=N^{1/\log\log N}$，给出 $s\log s=N^{o(1)}$ 的显式核对，使 MCSP 成为一个参数完全明确的稀疏 NP 目标。
6. 完整条件链：
   
$$
\mathrm{B\text{-}MCSP}
   \Rightarrow \mathrm{NP}\not\subseteq\mathrm{P/poly}
   \Rightarrow \mathrm{P}\neq\mathrm{NP},
$$

   其中连接段分别依赖已明确引用的外部稀疏放大定理与初等证明，不再夹带隐藏的 SAT 超多项式电路假设。
7. 四条新推导的工具限制定理（全部给出完整证明）：
   - 投影避开充要条件：$\pi_X(\mathcal C)\neq\{0,1\}^k$；
   - 零扩展对角线的自噬规模界 $k=\Omega(s/\log N)$；
   - 纯计数保证在 $s=N^{\alpha}\ (\alpha>1)$ 时需要 $k>N$，从而失效；
   - 任意背景的困难度守恒 $\operatorname{CC}(f)\le\operatorname{CC}(h)+O(k\log N)$。
8. 超线性目标没有局部部分赋值证书：当 $s\ge3N\log_2N$ 时，任意 $k\le N$ 的部分赋值均存在规模 $s$ 电路补全。
9. 代数自然性质的精确反例：$P$ 构造性、占比 $\ge1/4$（四元穷举实测约 $34.819\%$），却被电路规模 $O(\log N)$ 的 NOR 函数满足。

### 8.2 证明草稿的最后形状

若用 $\mathrm{HM}_{\mathrm{sparse}}$ 表示第 4 章明确引用的外部稀疏放大定理，用 $\mathrm{AC0\text{-}mcsp}$ 或其他弱电路下界表示基底，则草稿的形式为：


$$
\begin{array}{ll}
\textbf{步骤 1（已证）：} & s_0(N)=N^{1/\log\log N},\quad L=\mathrm{MCSP}[s_0]\in\mathrm{NP},\quad
\text{且 }L\text{ 的 YES 密度为 }2^{N^{o(1)}}.\\
\textbf{步骤 2（外部定理）：} & \text{稀疏 NP 语言略超线性电路下界经 }\mathrm{HM}_{\mathrm{sparse}}
\text{ 可推出 }\mathrm{NP}\not\subseteq\mathrm{P/poly}.\\
\textbf{步骤 3（推论，已证）：} & \mathrm{NP}\not\subseteq\mathrm{P/poly}\Longrightarrow \mathrm{P}\neq\mathrm{NP}.
\end{array}
$$

因此只剩：


$$
\boxed{\textbf{剩余核心引理 B-MCSP：}\quad \mathrm{MCSP}[N^{1/\log\log N}]
\notin\mathrm{Circuit}[N^{1+\varepsilon}]\ \text{对某个固定 }\varepsilon>0.}
$$


B-MCSP 在本文过程中**未被闭合**，它仍是约等于“为特定稀疏 NP 语言找到一般电路超线性下界”的开放核心；这与无条件解决 P 对 NP 之间还隔着步骤 2 的外部放大定理。本轮没有得出 $P=NP$ 或 $P\neq NP$ 的无条件证明。把这个状态写清楚，是为了让草稿中的每一个【已证】都经得起逐行检查，并使下一步研究能直接检验 B-MCSP，而不再在已证伪的局部覆盖、纯计数或自指循环上消耗工作量。

### 8.3 下一步最合理的两个可执行科研任务

**任务 A：把 B-MCSP 的电路类替换为有已知弱下界且放大器仍兼容的模型。** 优先选择 De Morgan 公式或带非平凡算法加速的 ACC/阈值组合电路，对照 4.1 节外部定理的模型推广列表核对哪个“$N^{1+\varepsilon}$ 型”弱下界足够触发 NP 电路结论。这里真正的工程是精确核对定理的模型假设、阈值参数与输入长度，不盲目套用一个模型名下的版本。

**任务 B：利用困难度守恒定理反推“基底困难度来源”。** 既然局部覆盖要求背景 $h$ 已经达到 $s-O(k\log N)$ 难度，直接对目标元问题寻找一个**全局、非局部赋值可描述**的困难族，例如由 Kolmogorov/时间有界复杂性或不可压缩字符串族定义的结构，再证明它与 MCSP 的 YES/NO 区分有非平凡联系。若该联系能被低深度电路或通信协议捕捉，第 5–6 节的方法限制定理已经指出需要避开的几种局部压缩形式。
