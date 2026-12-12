此前的直径结果完全由 AI 生成。我使用的模型配置为 OpenAI 的 GPT 6.2 sol high。
算法、归约、数学证明、Lean 形式化、程序和说明文档均由该模型完成。
作为仓库所有者，我提出问题、分享结果并复核材料。

树上 Minimum Sum Vertex Cover 的 Lean 4 证明
==========================================

最大度参数化的困难性
  主定理是 DegreePathwidth.lean 中的 MSVC.Degree.degree_hardness_reduction。
  详见 DEGREE.zh-CN.md。项目所有者使用 Gemini 4 Neon medium 复核这一结果。
  从空目录运行检查脚本可验证全部 33 个模块。

直径至多 5 的线性算法
  题解见 DIAMETER5.zh-CN.md，主定理为 DiameterFive.lean 中的
  MSVC.Five.diameter_five_linear。FiveOrder.lean 证明中心边表示下的排列恢复规则。
  运行 lake build 可编译工程。运行 python tests/crosscheck.py 可对拍。
  第 25 号 qed.bot 报告仅覆盖早先的困难性证明。

以下内容介绍直径至多 6 的困难性归约。
主定理    MSVC.Cost.tree_msvc_np_hard
展开版    MSVC.Cost.explicit_reduction
直接路线  MSVC.Cost.original_x3c 和 MSVC.Cost.triples_fast

本工程使用 Lean 4.19.0 自带的 Std。困难性部分包含 11 个模块，线性算法另有 7 个模块。
无需 Mathlib，无需下载其他 Lean 包。MSVC-Complete.lean 将困难性部分单独合并进一个
文件，可以独立检查。以下行号均指该单文件版。

一、检查方法

  单文件
    lean -t 0 -DwarningAsError=true MSVC-Complete.lean

  Windows（PowerShell，在解压目录中）
    .\check.ps1
    或 .\check.ps1 -Lean "绝对路径\lean.exe"

  Linux / macOS
    sh check.sh

分模块脚本把中间文件写到一个新的 .check-* 目录。工程附带 lean-toolchain，已装
elan 时可在该目录中使用对应版本。Windows 脚本和单文件均已实际运行。Unix 脚本在
本次 Windows 环境下没有执行。verification.txt 是分模块检查记录，single-check.txt
是单文件记录。#print axioms 检查主定理的全部传递依赖。结果只包含 propext、
Classical.choice 和 Quot.sound。没有使用 sorry、admit、自定义公理或 native_decide。

二、精确的数学陈述

输入是一张有限无向树的顶点表、边表和整数 K。顶点顺序 order 是顶点表的一个排列，
点权等于它在 order 中从 1 开始的排名。判定是否有排列使两倍的各边较小排名之和至多 K。
ordinary_budget 证明这等价于普通 MSVC 预算 floor(K/2)。将边的两个端点按编号升序
存储，每条无向边只出现一次。

主定理可以从第 3208 行开始读。explicit_reduction 在第 3213 行直接给出以下保证。

  对每个本工程意义下的 NP 语言 L，存在归约 f、程序计费 c、非负系数多项式 p。
  对任意比特串 w，c(w) 加显式输出长度至多为 p(|w|)。无论 w 是否属于 L，输出
  都满足 Tree6，且 w 属于 L 当且仅当输出边表存在达到预算的排列。

这里没有把树的正确性只放在“属于 L”一侧。Tree6 同时要求顶点不重复、非空、端点合法、
无重边、端点严格升序、边数恰比点数少一、每条边都有删除后分隔其两端的割，以及任意
两点之间有长度不超过 6 的无向游走。这些性质由 smallTree（第 3168 行）逐一证明。

三、怎样读图论部分

  Proof.lean
    graph_iff（1020）把原图的最小排名贡献转成选定边头后重排入度。
    best_permutation 给定入度表的精确最小代价。入度至少为 i 的点数记作 x_i，
    两倍最小代价为所有 x_i(x_i+1) 之和。
    strict_partial 排除部分反向。gap（534）把代价差写成平方误差加上非负惩罚。
    这里允许一行包含不同数量的标签。每个实标签替换一对填充参数，adjusted 记录
    这次替换的净贡献。这样同一套树构造可以用于三元组和变长行。
    normalized_iff（910）给出规范定向下的等价性。

  Branch.lean、Compose.lean、Gadget.lean
    B.tip 是单点，B.join 保留左根并连一条桥到右根。两棵子树使用连续、不相交的编号。
    B.encode 和 B.decode 证明定向与具体边表的对应。
    Good.fix 允许根上已有任意额外入度，这个加强的归纳假设可在合并子树时使用。
    good_cluster、good_rows、good_packed 分别处理参数对子树、行集合、补充星形树。
    realizes_tree（1649）构造上一版所需的 Realizes 证明。tree_iff（1664）无此额外前提。

四、两条输入路线

  直接从 X3C 出发
    Triples.lean 定义全集 0 到 3q−1，每行恰有三个互异元素。X3C 用各元素恰出现一次
    定义，没有要求预先给出选中行数。triple_embed 推出恰好选 q 行，并证明和标签问题
    等价。original_x3c（3195）给出与实际树上 MSVC 的等价性。triples_fast 验证
    生成程序及显式输出的多项式界。此路线的正确性可以独立于 NP 的定义审查。

  从一致生成的验证电路出发
    Verifier.lean 将固定输入的 NAND 电路变成 CNF。每道门引入三条子句，输入和输出
    分别由单位子句固定。nand_iff 对所有布尔值核对真值表。cnf_iff 在按子句存储和
    按变量记录正负文字出现位置的两种形式之间转换，并证明双向等价。
    Formula.lean 给每个变量两个选择。先强制每个子句占用一次，再选择赋值下为假的
    文字出现位置，剩余次数可以由额外的可选行补足。恰能补足当且仅当每个子句都有
    至少一个真文字。用独立的奇数标记确保每对选择恰好选一个，偶数标记保存数据。
    sat_tree（2019）给出公式到边表的等价性。该路线不需要假设 X3C 或 SAT 的困难性。

五、复杂度模型和适用范围

  Machine.lean 中的 Run（2168）是本工程定义的有类型程序计费关系。Op（2107）
  枚举基本运算。数据为布尔值、一元自然数和整数、有序对、显式列表与二叉树。
  基本操作按输入和输出大小之和加一的平方计费。顺序组合、并列输出、逐项映射、
  列表折叠、树折叠和有界循环分别给出计费规则。没有把 SAT 求解、树的构造或生成
  MSVC 边表当作基本操作。树的构造和扫描在 Primitives.lean 中通过普通折叠实现。
  Poly 仅由常量、变量、加法、乘法生成。Fast（2185）同时要求存在 Run 程序计费和
  对时间加输出长度的多项式上界。Time.lean 的 compile_fast（2661）验证整个编译过程。

  NP（2853）使用多项式时间一致的多项式规模 NAND 验证电路。生成器只读取输入长度。
  前 n 根线固定输入，无驱动的其他线可作见证，每根门输出线唯一且编号大于两个输入。
  只有编号小于电路线数的线会被读取。生成器满足 Fast，故见证长度和电路规模都有
  多项式界。NPHard（3200）对这个 NP 定义下的所有语言量化，归约为多项式多一归约。

  审读边界：以上定理在明确给出的模型中闭合。工程没有另行形式化该模型与某个外部
  图灵机库、二进制编码库或其他 Lean NP 定义的双向等价。机器检查保证声明在这些
  定义下可导，不代替对模型选取、数学新颖性或文献优先权的独立审查。

六、小例子

  读 Proof.lean 的 Demo.yes 和 Demo.no。它们仅最后一行不同，全集为 1 到 6。
  一个有精确覆盖，一个没有。两次 #eval 输出相同的 (33, 871, 14270, 8442482)，
  分别为补点公差、根入度、顶点数、两倍预算。这两个 #eval 只用于显示数据。
  两例的结论来自证明，主定理不依赖任何有限测试。
