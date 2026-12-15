# 构建、审计、回放和再生成

[返回首页](../README.md) · [固定数学源码](snapshot.json) · [构建记录](build.txt) · [独立回放](replay.txt) · [CI 配置](../.github/workflows/check.yml)

## 复现当前快照

使用 Git 克隆含完整提交历史的私有仓库。安装 [elan](https://github.com/leanprover/elan) 和 Python 3.12 或 3.13。第一次运行需要能下载固定版本工具链、依赖和 Mathlib 编译缓存。在根目录运行

```sh
python Scripts/verify.py --cache
```

第二次运行可省去缓存下载。若要复现数值网络实验，在自己的 Python 环境里另装固定版本的 NumPy，随后执行

```sh
python -m pip install -r Experiments/requirements.txt
python Scripts/verify.py --train
```

使用已有 Lean 4.36.0 二进制目录时，无需改变系统 PATH。传 `--lean-bin` 给脚本即可。Windows 本地开发目录旁若仍存在本次工具链，可使用

```powershell
python Scripts/verify.py --lean-bin ../work/toolchain/lean-4.36.0-windows/bin --train
```

本机使用官方 Windows 发布包，SHA-256 为 `5af5f955df6cfe37082d71c56c7d47fe620faa9f59e14b917b43976c08dc676b`。Lean 报告提交 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9。可移植目录没有写进仓库。GitHub 的 Linux 环境由固定提交的 lean-action 配置 elan。ZIP 源码副本可以重复编译及检查已有快照，创建新的 Git 提交指纹时才需要历史。

### 脚本内部的等价步骤

```sh
lean --version
python Scripts/cache.py
lake build
lake env lean Scripts/Audit.lean
python Scripts/replay.py
python Scripts/site.py --check
python Experiments/check.py --check
python Experiments/trace_operator.py --check
```

- 初始工程运行过 `lake update`。版本已锁定，普通复验无需更新依赖。缓存脚本只请求直接导入的 Mathlib 模块及其传递依赖。
- 编译选项关闭 autoImplicit，并将警告视为错误。构建日志里的 Lake jobs 含依赖与产物，不能用作证明计数。
- 审计使用 `Lean.collectAxioms` 检查全部项目声明，逐项限制到三项标准基础公理。任何额外公理，包括占位证明所需的公理，都会中止审计。另用 `#print axioms` 输出代表性结果。源码检查也会阻止未经允许的占位和原生求值证明。
- 本机早期合并回放命令异常退出。逐个运行 `lake env leanchecker -v DDM.<模块名>` 已覆盖每个数学模块，保留各自退出码。回放是用 Lean 自身内核重新检查声明，不能代替用另一种实现验证内核本身。
- [原始导出](kernel.json)的类型与正文常量引用由 `Expr.getUsedConstants` 取得。项目声明依赖保留为图边，直接使用的 Mathlib 与 Lean 常量保留在原始导出中。辅助声明与递归自引用单列。后者不参与拓扑排序。图谱把前提指向使用者。
- [快照](snapshot.json)记录数学文件的最近一次 Git 变化和统一 LF 后的 SHA-256。文档、CI 或图形提交可以比该提交更新。CI 重新导出并核对数据，禁止把旧图套到修改过的数学代码上。
- 离线页面、清单、历史图和 GraphML 用相同输入重新计算。验证模式不覆盖页面和清单。审计本身会重写 kernel.json，Git 工作区中可用 diff 检查。索引和算例脚本含 Python 断言，请正常运行，不使用优化模式。

## 增加定理时

1. 先写数学蓝图，区分假设、待证结论、引用和所用符号。新增模块需在 DDM.lean 中导入。
2. 编译并运行审计，定位失败的模块或公理。用逐模块回放再核对一次，保存新的 build.txt、replay.txt。提交已经通过检查的 Lean 数学源码。
3. 更新 [模块卡片](../Blueprint/modules.json)、[解释](../Blueprint/review.json)、[来源](../Blueprint/sources.json)及[阅读路线](../Blueprint/concepts.json)。新增模块时还要在 Scripts/atlas.py 和 Website 的两个绘图脚本中安排位置。
4. 运行下面的命令。生成静态插图还需要 NumPy、Pillow 和 Arial 或 Liberation Sans 字体。静态 SVG 已入库，普通复验无需这一步。

```sh
python Scripts/snapshot.py
python Scripts/atlas.py
python Scripts/site.py
python Scripts/site.py --check
```

5. 建议运行离线界面检查。需要 Node.js、Playwright 和 Chromium，或以 DDM_CHROME 指定测试所用 Chrome 可执行文件。`node Scripts/ui.cjs` 检查两种视口和八个视图，包括停机误判、改变重叠宽度与达到目标三个算例状态。加 `--export` 可更新实验残差图。测试使用临时浏览器上下文。脚本不会读取用户已有浏览器配置。
6. 文献快照默认离线。要主动更新时，可在仓库外指定独立缓存目录运行 `python Scripts/references.py <缓存目录> --refresh`。它只向 Crossref 检索 DOI 书目，数据库变化会影响记录数。更新后需要重新核对 DOI 关联。`python Scripts/site.py` 同时生成 [命题映射](formalization.json) 和 [文献与 Lean 索引](../References/ClassicIndex.md)。`--check` 会检查逐项覆盖与指定源码常量。文献的 PDF 指纹仅标识阅读版本，CI 不联网下载文献，也不替代人工校勘。
7. 更新 PROGRESS.md，提交可复现产物，并记录 Linux 任务链接。任何关键假设变动都须重查文献和模型对应关系。

## 核对经典问题

在 [构建日志](build.txt) 中检索 `DDM.Rectangle.end_to_end`、`DDM.Stopping.accept`、`DDM.Thin.false_stop`、`DDM.Budget.uniform_iff`、`DDM.Layers.solution` 和 `DDM.Layers.uniform_iff`。各名称后的公理列表与 [逐声明导出](kernel.json) 对照。按[研究问题核查](../Blueprint/ResearchAudit.md)可复算停机示例并对照原始数学假设。两个名为 uniform_iff 的定理在不同命名空间里，前者研究几何极限，后者研究固定几何的精确权重范围。

## 如何解释通过

机器检查针对形式陈述及其证明项，不覆盖自然语言到数学模型的翻译、网格几何、浮点程序的舍入、训练后网络的全域性质或优先权。定理清单采用 kernel_checked 标志，逐命题说明、文献对照和实验另行登记。未声明本库与外部工程的版本兼容性。
