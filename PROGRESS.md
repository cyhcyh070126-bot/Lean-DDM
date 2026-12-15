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
