# Lean-DDM 研究记录

## 2026-12-15 · 起点

- 已载入八份启动规范并改用 Lean-DDM 项目名。研究设计见 [蓝图](Blueprint/README.md)。
- 工具链目标为 Lean 4.36.0、Mathlib fc4f59e。冻结版本便于同 Lean-PF 对照。
- 先检验 Schur 补链、投影链和误差模型，再生成图谱。旧的标量草稿将独立复核。
- 此检查点未作构建成功声明。禁止将研究任务池当成结果表。

## 首轮检查 · 2026-12-15

- 10 个数学模块。Lean 4.36.0 和 Mathlib v4.36.0。缓存按导入闭包获取，2509 个预编译文件解包成功。
- 执行 lake update、lake exe cache get（见模块导入）、lake build、lake env lean Scripts/Audit.lean，构建及公理检查退出码均为 0。见 Verification/first-build.txt。
- 首次导出 252 个内核声明，其中 83 个具名定理和 45 个定义带源码位置。其余含辅助项。没有将构建任务数当作定理数。
- 成果包括实矩阵静态凝聚、抽象投影、Céa 界、一维重叠和 D–N、斜率扰动精确界、界面残差验收、标量 Aitken 与单列 IQN。未推断实际神经网络满足假设。
- 发展历史从 Schwarz 出发，构建顺序按数学依赖。Crossref 由 13 个种子拓展出 442 条引文记录，初版共 238 条有题名的 DOI 元数据。尚有 4 个 DOI 缺少匹配项。
- 独立核对构建、图谱关联、更多子域和明确的谱界仍在推进。保留启动包中的长期计划。

## 第二轮检查 · 2026-12-15

- 扩展蓝图后完成 Stable、Multisecant、Modes、Vector。构建 14 个模块，得到 104 条具名定理、57 个具名定义和 140 个其余内核声明。总计 301 项。导出的公理集合仅含 propext、Classical.choice、Quot.sound 的子集。
- lake build 与 lake env lean Scripts/Audit.lean 均退出 0。早期 Windows 一次性运行 leanchecker -v DDM 异常退出。改为逐个数学模块重放，14 次均退出 0。复现命令见 Scripts/replay.py，日志见 Verification/build.txt 与 Verification/replay.txt。
- 从稳定双空间分解推出加法和乘法迭代收敛。对多列 IQN 证明真实残差分解及误差上界。给出实模态区间上的鲁棒松弛与单个 Robin 反射系数的极小极大参数。向量扰动的必要性用沿给定方向构造的径向误差验证。
- 模块图借用 MIT LAMM 公开绘图实现，保留许可、来源、改动。位置手工安排，导入和成员自动读取。独立图层仍需从验证数据生成。学术优先权尚待检索。

## 第三轮检查 · 2026-12-15

- 用 Scripts/snapshot.py 锁定本次数学代码 bf790ba，Scripts/site.py --check 复核 301 项内核声明。类型与证明体合计 894 条有类别的引用，按端点合并为 607 对。三条编译辅助项的递归自引用另存。具名子图 161 个节点，另有三十条逐命题中文讲解。
- Scripts/atlas.py 从实际导入和已审计声明生成 15 个标签、19 条模块导入、161 个成员的插图，自动检查标签边界。Website/index.html 无需服务器。声明图、模块图、推导路线、文献脉络、耦合试算各自独立。
- python Experiments/check.py --check 通过，16,800 组非重叠、1,539 组重叠、4,608 组谱参数测试，合计 22,947 组。另验算两侧 P1 消元、双自由度回退和含冗余列的 IQN 例子。均为合成有理数问题。
- node Scripts/ui.cjs 通过。Chrome 无头离线模式，1450×940 与 390×844，未发起外部网络请求。浏览器示意曲线使用浮点数。测试未涵盖真实手机、触摸屏或所有浏览器。
- 下一步检查干净的 Linux 构建，补齐文献对照并将结论向实际离散矩阵和神经算子检验推进。

## 第四轮检查 · 2026-12-15

- 首版 CI [49485622402](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49485622402) 在 ubuntu-latest 成功复现 14 模块版本 c7f6df3 的构建、审计、独立重放、图谱与算例。
- 本机 61bd743 新增带相对验收与准确回退的矩阵闭环、严格阈值反例、相对误差换算、公共界面多子域装配、任意有限多子空间的加法与乘法收敛。详细假设见 Blueprint/MatrixEnergy.md 和 Blueprint/Many.md。
- 17 模块。lake build、lake env lean Scripts/Audit.lean、python Scripts/replay.py 通过。139 个具名定理，69 个具名定义。384 项内核声明、807 对非自环直接引用、5 个递归辅助自引用。38 条讲解逐命题核对。
- 追加 1,875 组不对易矩阵验算。973 次接受和 902 次回退，全部满足匹配步长的能量界。临界反例在 (1,−2) 与 (−1,2) 之间交替。查阅相对非精确梯度文献，暂不作原创性声明。
- 已知限制包括验收需要真反力或经认证的偏差上界，多域装配需要共用坐标和全界面正定基准块。考虑梯度敏感性和文献陈述对照。

## 第五轮检查 · 2026-12-15

- [第二次 Linux CI](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49487692825) 已通过 17 模块版本 27bbf26。
- 新增闭球内局部 Jacobian 控制及任意小输出幅值无法保证局部收缩的反例。18 个模块全部编译、审计、逐个重放通过。f85b9e5 有 148 个具名定理、71 个具名定义、399 个内核声明。
- 补充 Xu 1992 年论文 §4.1、Toselli 与 Widlund 稳定分解的位置，保留原始常数与本项目简化界的区别。
- 用 NumPy 2.3.5 从头训练固定 7 分量界面上的分支–主干网络。二维 P1 标量问题的留出误差 1.656%，直接耦合最后增量接近零而真残差 1.441%。相对验收版 15 步收敛，回退 13 步。拟验证缓存准确响应的条件式。未使用外部网格或模型。

## 第六轮检查 · 2026-12-15

- 从逐步回退过多的问题出发，推导反力增量与线性基准的误差上界。实际候选只依赖已存参考反力、当前位移及增量。Lean 验证上界、缓存不变式、闭环极限。该结论以离线线性误差界为条件，目前未作学术首创声明。
- 数学提交 ac05d85。19 个数学模块，153 个具名定理加 81 个定义。428 项内核声明，1,371 条分类引用，合并为 962 对互异声明，6 条递归自引用另存。45 个逐命题说明，余下条目带精确源码与模块级说明。
- 编译、公理审计和 19 次独立重放均通过。合成二维实验在同一载荷下，缓存版 16 步，刷新 8 次。单独核对训练和最终 Jacobian 的方向差分。所有轨迹仍做真实残差诊断，未测加速比。见 Experiments/README.md。
- 离线页面增加四种数值轨迹，支持切换指标与 SVG 导出。node Scripts/ui.cjs --export 通过六个视图和两个窗口宽度的浏览器检查。待交叉验证完整 Linux 结果。

## 第七轮检查 · 2026-12-15

- 针对第六轮提出的离线条件，在数学提交 52168d0 增加 [block_certified 与 gram_certified](DDM/Refresh.lean)。N 正定时，对包含 N、误差块 P−D 和 β²N 的半正定矩阵，可以用特定向量的二次型直接推出所需误差界。Gram 分解给出另一项充分条件。模型来源沿用[第六轮文献线索](LiteratureSurvey.md)，本次推导未作首创性判断。
- 19 个模块共 155 个具名定理、81 个具名定义。含辅助项共 430 条声明。内核提取出 1,377 条按类型与正文分类的引用，合并得 968 对直接依赖，6 条自引用单列。47 项已配逐条说明，15 项有原文或库声明对照，逐项文献回填尚未完成。
- 为区分实数命题、存储数值和计算实现，采用 Python 精确有理数消元复查 4 个矩阵的正定性。7 + 7 + 7 + 14 个主元均为正。实验重新训练通过，结果见[四种闭环](Experiments/trace_results.json)。该检验不包含组装舍入、真实材料模型或网络计算误差的形式化认证。
- 使用 `python Scripts/snapshot.py`、`python Scripts/atlas.py`、`python Scripts/site.py` 更新快照和图谱。`node Scripts/ui.cjs --export` 通过 6 个视图、2 种窗口宽度及导出测试。图谱和实验提交 7814598。[上一轮 Linux 检查](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49490311329)已通过。
- 本轮 [Linux CI 7814598](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49491475986) 中的训练、编译、审计、重放及图谱一致性检查均通过。Windows 下再次执行 `python Scripts/verify.py --lean-bin ../work/toolchain/lean-4.36.0-windows/bin --train` 也通过，19 次单独回放均返回 0，内核公理闭包仅含 propext、Classical.choice、Quot.sound。见[复验步骤](Verification/README.md)。最终文档提交不更改数学源码或测试内容。
- 下一步先把有理数 LDLᵀ 验算接入 Lean。随后在多个载荷和网格上区分真实诊断开销与缓存刷新开销，给出参考求解调用数、应力和时间对照。并行理论目标是离散解存在性、具体重叠网格的稳定分解、浮动子域上的兼容条件与 XZ 恒等式。详见[路线](ROADMAP.md)与[反例清单](DISCOVERY.md)。

## 第八轮 · 经典 Schwarz、原典与投影 · 2026-12-15

- 按新优先级暂停扩展神经算子和有限元。数学提交 [0c2b582](https://github.com/cyhcyh070126-bot/Lean-DDM/commit/0c2b582) 建立十个经典模块。连续源的 1D 局部求解、唯一性、顺序和并行传值、零重叠反例、D–N、N–N、对偶与 Robin，及两个等高矩形上的最大值控制和极限拼合。初次图谱提交 a515e05，[Linux 检查](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49501880949) 通过。
- 在 Babuška 1958 的扫描本第 330–332 页定位定理 1、定理 2 及推论，补充 [bbbb575](https://github.com/cyhcyh070126-bot/Lean-DDM/commit/bbbb575) 的 VonNeumann 模块。在实 Hilbert 空间中，逐向量极限为交集投影。精确交替最小化的误差对所有初值趋零等价于校正空间之和稠密。没有使用定量稳定分解假设。证明采用 Bauschke 等 2004 的距离估计思路，改为按整轮归纳。
- 经典专题合计新增 126 个定理、42 个定义，全部有逐条说明和来源。全库 30 个模块，281 个具名定理、123 个定义、229 个辅助声明，1,625 对直接依赖，6 条递归自引用另存。共 215 条逐项说明，183 条有单独来源对照。旧条目的逐项回填仍未结束。
- 文献采用 [版本指纹与原文页码](References/reading.json)、[导读](References/Classical.md)、[生成索引](References/ClassicIndex.md) 和 [形式化映射](Verification/formalization.json)。从 40 个检索起点得到 512 条题名记录，1,041 个引文字段，其中 646 个带 DOI，5 个别名或标识未匹配。人工核对 14 份原文的指定页及文件 SHA-256，不上传论文 PDF。按公开资料研究 Lean-PF 与 MIT LAMM 的组织方式。未重跑外部项目，不作首创性判断。
- 先写 Blueprint/Classic.md 的数学步骤，复用固定的 Mathlib 版本。运行 `lake exe cache get Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Analysis.SpecificLimits.Normed Mathlib.Tactic.FieldSimp`，然后用 `lake env lean DDM/<模块>.lean` 逐个检查。`lake build` 成功，5,720 个任务。`lake env lean Scripts/Audit.lean` 审计 633 项，公理仅用 propext、Classical.choice、Quot.sound 的子集。`python Scripts/replay.py` 中 30 个模块各自的 leanchecker 退出码均为 0。
- 更新使用 `python Scripts/references.py ../work --refresh`、`python Scripts/snapshot.py`、`python Scripts/atlas.py`、`python Scripts/site.py`。单独核查 14 个本地 PDF 文件的哈希、索引的 Lean 行号和 Markdown 跳转。源资料只保存引用和哈希，缓存目录不属于仓库。图谱和清单提交 978363f。原生离线页面的 `node Scripts/ui.cjs` 通过七视图、两种窗口宽度、检索、经典来源与声明跳转、SVG 导出及无外部请求测试。
- 开发期间一次校验因新模块已写入而旧索引只有 29 项模块记录被拒绝。完成新模块导入、核验和重建后，Windows 重跑 `python Scripts/verify.py --lean-bin ../work/toolchain/lean-4.36.0-windows/bin --train` 返回 0，含旧实验的回归测试。最终 [Linux CI 978363f](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49504604797) 训练、构建、审计、逐项回放和图谱核验均通过。后续说明文档独立提交。
- 当前难点是从稠密和到有界分解所需的闭性、由调和函数一致极限推出调和性，以及具体边界问题与抽象投影之间的同构。二维只证明给定调和解列时的收敛和重叠区一致，未声称复现原始圆与方形存在定理。下一批按 [经典路线](ROADMAP.md) 和 [定理任务池](THEOREMS.md) 推进。

## 2026-12-15 · 从原始边值到收敛、停机和材料反差

- **问题与选择**　按经典方法优先，选择连续二维 Laplace 矩形和两段异质一维方程。核对 Lean-PF 的 joint_slope_iff 及公开记录，见[研究问题核查](Blueprint/ResearchAudit.md)。没有编译外部工程。旧 H2 的假设包含局部解列，单用 H2 不足以从边值生成解。
- **重叠**　提交 1c51d82 增加整函数实部极限、单边延拓、角点插值、最大值比较、闭矩形解构造与交替迭代。新主定理 end_to_end 只要求几何、连续相容外边值与初始迹。另证停机准则、误停反例和变化几何下一致收敛的充要条件。[推导](Blueprint/Rectangle.md)和[第一次 Linux 验证 f86943a](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49512228047)。
- **无重叠**　提交 b3fff22 从独立的归一化连续源和加权通量相等出发。证明传输解对存在唯一，证明全初值下两侧场各自一致收敛的精确区间、最优一步更新及等长两段选择半权重的反例。[推导和有理数算例](Blueprint/Layers.md)。
- **证据与依赖**　[文献来源](References/Classical.md)新增矩形分离变量、后验判停、异质扩散和复分析等入口。经典专题共 20 个模块，49 组，190 条定理和 67 项定义。全部有公式、条件、证明摘要和来源对照。全库 39 个数学模块、345 条具名定理、148 项具名定义，另有 266 条辅助声明。实际图有 2,070 对不同端点，类型与正文共 2,824 条引用，自引用 6 条另存。检查依赖可达性，保持模型存在性与误差判据分开，不补造证明边。
- **Windows 验证**　开发时用 lake env lean 分文件测试，再执行 `lake build`、`lake env lean Scripts/Audit.lean`、`python Scripts/replay.py`。39 个模块全部重放成功，整批重跑与入库日志逐行相同。每条声明仅使用 propext、Classical.choice、Quot.sound 中的子集，无占位证明或附加公理。执行 `python Scripts/snapshot.py`、`python Scripts/atlas.py`、`python Scripts/site.py` 与 `python Scripts/site.py --check`。实际 493 个叶节点、61 条模块导入，304 条个别说明。执行 `node Scripts/ui.cjs` 通过 8 视图、2 种视口及无联网测试，覆盖新停机演示。执行 `python Experiments/check.py --check` 通过 D–N、重叠与模态有理数检验，并单独复算两篇说明中的 Python 片段。
- **Linux 验证**　[最终代码与索引 ae27be9](https://github.com/cyhcyh070126-bot/Lean-DDM/actions/runs/49513452712)的 kernel 和 experiment 均通过，含固定版本编译、审计、逐模块重放、索引与训练检查。本次文档更新没有改动 Lean 源码或生成器。
- **局限与下一步**　收敛在指定几何、输入和精确局部解条件下成立。整条边的增量界如何从实际离散采样可靠获得仍需证明。后续从插值误差、系数不确定时的最坏权重和内点局部一致极限继续。圆与正方形原图、一般多域及全路线各分支仍独立登记，未声称覆盖整个领域或发现首个此类结论。
