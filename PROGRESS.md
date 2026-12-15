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
