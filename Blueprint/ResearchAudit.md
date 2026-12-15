# 怎么看一条 Lean 证明回答了什么问题

[项目首页](../README.md) · [矩形交替法](Rectangle.md) · [两段不同材料](Layers.md) · [声明和原典索引](../References/ClassicIndex.md)

## 对照一个具体的相场断裂命题

Lean-PF 与 Lean-DDM 在本次对照的版本里都使用 Lean 4.36.0 以及 Mathlib 提交 fc4f59e。参见对方的[工具链](https://github.com/dazhizhao/Lean-PF/blob/804130edccf52b5306d0762dbcb2d9b6fa5af4ae/lean-toolchain)与[依赖锁](https://github.com/dazhizhao/Lean-PF/blob/804130edccf52b5306d0762dbcb2d9b6fa5af4ae/lake-manifest.json)，以及本库[验证快照](../Verification/snapshot.json)。本次对照查看了对方仓库 804130e 的源码和公开记录，没有独立重编译对方的证明。

在 Lean-PF 的 [Wu2018 算例](https://github.com/dazhizhao/Lean-PF/blob/804130edccf52b5306d0762dbcb2d9b6fa5af4ae/README.md#L50-L71)中，$z$ 是带中心的剩余完整度，$H$ 是归一化网格步长，$W_n$ 是离散重构的归一化开口。给定 $z_n\to0^+$，[joint_slope_iff](https://github.com/dazhizhao/Lean-PF/blob/804130edccf52b5306d0762dbcb2d9b6fa5af4ae/LeanPF/Wu2018/Joint.lean#L86-L113) 证明

$$
\big(W_n(z_n)\to1\ \land\ W_n'(z_n)\to-1\big)
\quad\Longleftrightarrow\quad H_n^2/z_n^3\to0 .
$$

导数在固定网格上对 $z$ 求，再沿序列取极限。把结论泛化为任意相场模型的求解器都正确，会丢掉重构方式和极限路径这两个关键条件。

Lean-DDM 采用相似的提问方式。假如网格或几何参数在改变，一项容易观测的量变小，能说明我们真正关心的量也变小吗？

| 哪个量容易误读 | 目标量 | 检验推断的办法 |
|---|---|---|
| Lean-PF 算例中的开口值 | 开口和斜率同时正确 | 检查网格与剩余完整度的相对尺度 |
| 重叠 Schwarz 中的相邻输入差 | 两个子域上的真实最大误差 | 用 [Thin.false_stop](../DDM/Thin.lean#L89) 检验固定阈值，再用 [Stopping.accept](../DDM/Stopping.lean#L49) 给出充分条件 |
| 非重叠 D–N 中看似对称的长度 | 两侧不同材料下的收敛性 | 检查系数与长度共同决定的比值，代入 [Layers.uniform_iff](../DDM/Layers.lean#L123) |

## 先检查是否把结论藏在假设里

旧的 [H2](../DDM/Alternating.lean) 通过控制相邻解之差，证明满足交替条件的解列有连续极限，且两个极限在交叠区相等。其输入含有两列局部解。即使 H2 正确，仅引用它也不能承诺给出边值就能启动算法。连续函数的一致极限也不能直接逐项求两次导数。

新证明给出两种相互补充的检查。

1. [Dirichlet.well_posed](../DDM/Dirichlet.lean#L85) 从四条连续边的角点相容性得到可解性和唯一性。它使用复分析、逼近和最大值原理，证明过程中不调用矩形交替法的收敛结论。[Rectangle.end_to_end](../DDM/Rectangle.lean#L96) 的输入只有几何、相容外边值和相容初迹。存在某条迭代序列、存在唯一真解和任意合法序列的收敛性都在结论一侧。这里通过数学选择构造解列，未实现数值 PDE 求解器。
2. [Dirichlet.uniform_limit](../DDM/Dirichlet.lean#L102) 先解极限函数的边界问题，再由边界稳定性识别原极限。[Rectangle.harmonic_glue](../DDM/Rectangle.lean#L124) 用它补出 H2 的内部方程。这里的[调和定义](../DDM/Maximum.lean#L12-L21)要求闭矩形连续，内部沿两坐标的二阶导数存在且相加为零。没有将整个边界上的二阶可微性当作输入。

## 再检查有没有实际反例

令 $d=10^{-5}$，$n=5$，取[完整正弦解列](../DDM/Thin.lean#L45)。真解恒为零，记 $R=[\sinh(1-d)/\sinh(1+d)]^2$。左域传值线上的振幅取到两块场的最大误差。此例的最大变化量为 $R^n(1-R)$，最大误差为 $R^n$。用 Python 标准库复算展示值

```python
from math import sinh
d, n = 1e-5, 5
R = (sinh(1-d) / sinh(1+d)) ** 2
q = ((1-d) / (1+d)) ** 2
E = R**n
D = E * (1-R)
print(D, E, D/(1-q))
assert D < 1e-4 < E
```

结果约为 $5.2506\cdot10^{-5}$、$0.999737$ 和 $1.31268$。第三个数是保守上界。上界超过目标只表示无法凭它验收。真实误差由本例的解析解单独确定。小数是浮点复算，Lean 证明的是对任意正阈值、任意固定轮数都存在反例的实数命题。

更强的 [Budget.uniform_iff](../DDM/Budget.lean#L88) 写出全部量词。对于每个 $0<d_j<1$ 趋于零的序列以及每个非负整数轮数序列 $m_j$，有

$$
\left[\forall\varepsilon>0,\ \exists J,\ \forall j\ge J,\quad
\forall\text{相容数据与精确迭代且初始迹误差不超过 1},\
\max(\|U_{m_j}-u\|_\infty,\|V_{m_j}-u\|_\infty)<\varepsilon\right]
\iff m_jd_j\to+\infty .
$$

$J$ 可以依赖精度与几何、轮数序列，不能依赖边界数据。取 $d_j=1/(j+2)$，即使 $m_j=j+2$ 趋于无穷，也无法保证这条一致性要求。改成 $m_j=(j+2)^2$ 就能保证它。没有声称平方增长是最少的。只给一条已经正确的初迹，零次更新也可满足目标。

对于非重叠，[Layers.solution](../DDM/Layers.lean#L65) 先证明两段上的解对真实存在且唯一。之后的全初值收敛要求对每个固定初值分别在空间上一致收敛，允许收敛所需轮数随初值而变。它与上式对所有归一化数据同时有效的量词不同。

## 对照真实依赖

用[依赖图](../dependency_graph.json)的类型和正文边反向遍历，保留辅助项。下表的前提包括直接和间接使用的本库声明。图中不添加为了讲解而画的连线。

| 结论 | 实际使用的前提举例 | 如何与其他定理合读 |
|---|---|---|
| Rectangle.end_to_end | Dirichlet.well_posed、Rectangle.generate、Strips.both | 全域可解性独立建立，不用先求交替迭代的极限来定义真解 |
| Rectangle.harmonic_glue | Dirichlet.uniform_limit、Alternating.glue | 这一路补强旧结果，独立于 end_to_end 的构造 |
| Stopping.accept | Stopping.certificate、Strips.both | 判据只需要给定的一次精确迭代和一个真解。其存在性由 end_to_end 提供 |
| Thin.false_stop | Thin.orbit、Thin.converges | 反例逐轮满足原方程，并且对固定几何确实收敛 |
| Budget.uniform_iff | Budget.necessary、Thin.orbit、Strips.both | 必要性直接用显式轨道。另读 end_to_end 确认所有允许输入都能启动，不把存在性额外画成依赖 |
| Layers.uniform_iff | Layers.fixed_iff、Layers.trace_iff | 它描述向给定公式的收敛。[Layers.solution](../DDM/Layers.lean#L65) 独立证明公式给出物理传输问题唯一解 |

## 最后检查能否迁移

精确连续模型中的整条界面最大值未必等于离散节点上的最大值。切换为离散模型需要重新验证传递算子，或给采样与离散误差另加可靠上界。把一个子问题交给学习算子时，精确调和性及传递关系还可能失效。不能直接把上面的 $q$ 用作混合求解器的证书。

Lean-PF 的[项目映射](https://github.com/dazhizhao/Lean-PF/blob/804130edccf52b5306d0762dbcb2d9b6fa5af4ae/verification/formalization.json)在所查版本有 68 组，60 组标记 VERIFIED，另有 4 组 ANALYTICAL 和 4 组 NUMERICAL。它的[依赖数据](https://github.com/dazhizhao/Lean-PF/blob/804130edccf52b5306d0762dbcb2d9b6fa5af4ae/verification/proof_graph.json)给出 2,124 节点、6,990 条边，方向由声明指向所用常量。本库[图定义](../GRAPH_SPEC.md)由前提指向使用者，类型与正文分别计数，也提供合并端点统计。边数会随声明拆分和辅助项处理改变，无法检验命题是否回答了原研究问题。

经典解算器、变量分离和几何收缩有现成文献。此次新增了对应的形式化链和推论，没有作数学优先权判断。参见[文献与适用范围](../References/Classical.md)。
