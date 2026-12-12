# 树上 MSVC 的最大度下界

> **复核说明**　项目所有者使用 **Gemini 4 Neon medium** 复核了这一数学结果。归约、题解和 Lean 代码由 AI 生成。复核模型的署名和下文的 Lean 检查记录分别对应两种验证。

给定一个 $N$ 点无向简单图和整数 $k$，构造一棵无权树与一个整数预算。原图有 $k$ 团，当且仅当树存在一种顶点排列，使所有边的较早端点排名之和不超过预算。

## Lean 中的结论

[DegreePathwidth.lean](DegreePathwidth.lean) 中的 `MSVC.Degree.degree_hardness_reduction` 检查了原图到树的整个归约。输出给出显式点表、边表和预算。最大度恰为 $8k+7$，并有一份每袋至多三个点的路径分解。树上任一点离同一条简单路径至多两条边。顶点数至多 $f(k)(N+1)^4$，其中 `Clique.exponentFactor` 给出一个显式函数。预算非负，且有显式的多项式上界。

`GraphYes` 的预算采用原始费用的两倍，方便直接用整数求和。源问题的邻接函数是有界编号上的布尔邻接查询，并带对称和无自环条件。因此团条件中出现的 $k$ 个编号必然两两不同。

| 文件 | 证明内容 |
|---|---|
| [DegreeStations.lean](DegreeStations.lean) | 中心部分收边时严格损失入度的加权和 |
| [DegreeChains.lean](DegreeChains.lean) | 偶数长度的中心链只有两种达到上界的交替模式 |
| [DegreeConstruction.lean](DegreeConstruction.lean) | 把物品链、补点和分隔点接成同一棵树，并验证定向规范化 |
| [DegreeReduction.lean](DegreeReduction.lean) | 用等差目标配方，证明一元多维子集和与原始 MSVC 预算等价 |
| [DegreeCliqueFinal.lean](DegreeCliqueFinal.lean) | 用每个位置四个坐标，验证从 Clique 到一元多维子集和的双向等价 |
| [DegreeCliqueSize.lean](DegreeCliqueSize.lean) | 顶点数的 $f(k)(N+1)^4$ 上界与预算上界 |
| [DegreePathwidth.lean](DegreePathwidth.lean) | 验证路径分解及汇总定理 |

## 复杂度推论

把输入图表示成邻接矩阵时，枚举候选顶点和边、展开一元坐标、计算各层统计和补点都能在 $g(k)N^{O(1)}$ 时间内完成。实现逐项扫描显式列表即可。包括计算预算在内，每一步的整数位数也有多项式界。Lean 汇总定理验证了构造正确性及输出规模。这里的运行时间分析采用普通的显式输入模型。

由 Clique 的标准 W[1]-完全性，这给出树上 MSVC 按最大度参数化的 W[1]-hardness。假如存在 $f(\Delta)n^{o(\Delta)}$ 的算法，代入 $\Delta=8k+7$ 和 $n=O_k((N+1)^4)$ 会得到 $g(k)N^{o(k)}$ 的 Clique 算法，违反 ETH 下的标准下界。W[1]-完全性定理和 ETH 下界作为外部复杂度结果引用。见 [Lokshtanov、Marx、Saurabh 的综述，定理 5.1](https://sites.cs.ucsb.edu/~daniello/papers/surveyETH.pdf)。

## 本地检查

需要 Lean 4.19.0。工程只使用标准库，`lake build` 可编译全部模块。Windows 下可用 `./check.ps1` 从空编译目录检查并把警告视为错误。Linux 和 macOS 下运行 `sh check.sh`。汇总定理的 `#print axioms` 位于 [DegreePathwidth.lean](DegreePathwidth.lean) 文件末尾。具体输出见 [verification.txt](verification.txt)。

[qed.bot 第 28 号报告](https://qed.bot/r/28)复核了[提交 `1ff1357` 的单文件版](https://github.com/NuclearFishQwQ/tree-msvc-lean/blob/1ff135761f8462608947b867921ec69c3f59bed0/MSVC-Degree.lean)，包括主定理在内的 618 个定理全部通过，仅依赖标准公理，无 `sorry`。报告中独立命题比对一项为未执行。[成果登记补充说明](https://qed.bot/thread?id=6#comment-4)
