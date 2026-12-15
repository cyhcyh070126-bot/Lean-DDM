# 图谱与验证规范
节点类型：axiom、definition、lemma、theorem、corollary、algorithm、framework、conjecture。状态：unreviewed、statement_reviewed、in_progress、verified、blocked、conjecture。verified 仅在构建、陈述审查和公理审计后设置。
节点字段：id、title、中文名、category、year、source、page/theorem_number、statement、assumptions、proof_summary、lean_declaration、lean_file、commit、status、verification_log、axioms、notes。
边字段：source、target、kind（historical/conceptual/formal_type/formal_proof）、evidence、direct。方向统一为前提→结论。区分直接与传递依赖；历史引用网络不强制 DAG。提取 Lean 环境中声明类型及证明项的常量引用，记录版本；隐藏技术节点时保留可展开路径，不伪造直接边。
网站：Cytoscape.js 或 D3.js，支持缩放、搜索、节点点击、上游/下游高亮、按分支/年份/状态过滤、数学公式、Lean 源码、文献链接、验证日志；导出 JSON、GraphML、SVG。使用 Lean Blueprint 维护自然语言证明蓝图。规划节点与真实证明节点视觉区分。
CI：固定 lean-toolchain 与 lake manifest；执行 lake build；审计项目声明的公理依赖及 sorryAx；检查索引与实际声明一致；生成图谱并检测失效引用。保存命令、退出码、版本及提交哈希。未执行不得标记通过。
