# Reading eight checked proofs

[Verification](README.md) · [Kernel export](kernel.json) · [Graph conventions](../docs/GRAPH_SPEC.md) · [Explorer](../Visualization/Website/index.html)

## What the numbers mean

The mathematical snapshot is `010bcca`. Start at a result and follow constants in Lean bodies transitively. Visit each declaration once, even if several branches use it. The prerequisite counts exclude the starting declaration, external library constants and type-only references. The module count includes the starting module. A named item may be a definition or a theorem. An auxiliary item can be generated during elaboration.

| Formal result | Prerequisites including helpers | Named prerequisites | Modules | Mathematical point |
|---|---:|---:|---:|---|
| [Threshold.step_two_insufficient](../DDM/Threshold.lean#L103) | 89 | 23 | 4 | All prescribed inner-product tests can hold while the proposed split fails. |
| [Obstruction.step_three](../DDM/Obstruction.lean#L144) | 53 | 16 | 3 | The counterexample has trivial intersection and nonclosed sum. |
| [Planes.example_slow](../DDM/Planes.lean#L85) | 94 | 66 | 8 | One pair of subspaces works for every null sequence. |
| [XZ.identity](../DDM/XZ.lean#L333) | 51 | 32 | 4 | The best cost determines the exact norm of the product. |
| [SharpDN.dirichlet_neumann](../DDM/SharpDN.lean#L269) | 38 | 33 | 5 | The balance equation leads to a sharp interval and optimal factor. |
| [Samples.blind_grid](../DDM/Samples.lean#L93) | 28 | 26 | 6 | A tailored mode vanishes on a regular grid. |
| [Cyclic.halperin](../DDM/Cyclic.lean#L203) | 32 | 21 | 3 | A repeated finite product converges strongly to the intersection projection. |
| [ClosedSum.convergence](../DDM/ClosedSum.lean#L120) | 22 | 19 | 4 | Full algebraic sum yields a quantitative splitting and two convergence results. |

The rows overlap. Adding them would count shared work several times. The [continuous checks](../Scripts/check_classical.py) guard specific paths. This page records the counts for this revision only.

## Three tests of mathematical meaning

**What happens if a proof in a paper breaks?** Inspect `Threshold.step_two_insufficient` and then `Planes.example_slow`. The former tests the hypotheses of the disputed step. The latter constructs a slow orbit by another argument. [Source comparison](../Blueprint/Obstruction.md).

**Does strong convergence give one common factor below one?** Compare `XZ.strong_iff` with `XZ.strict_iff`. Density and equality of the algebraic sum are distinct in infinite dimension. The fixed pair in [Planes](../DDM/Planes.lean) supplies an example where they separate.

**What does an optimal relaxation optimize?** Read the definition `SharpDN.Uniform` before `SharpDN.optimal`. The receiving quadratic form defines the norm. Compare with `MetricExample.transient` and check its two strict inequalities. [Matrix calculation](../Blueprint/SharpDN.md).

## Reproduce these counts

Run this Python block from the project root on the checked export. For a fresh build use the [full instructions](README.md).

```python
import json
from pathlib import Path

raw = json.loads(Path("Verification/kernel.json").read_text(encoding="utf-8"))
records = {r["id"]: r for r in raw}
expected = {
    "Threshold.step_two_insufficient": (89, 23, 4),
    "Obstruction.step_three": (53, 16, 3),
    "Planes.example_slow": (94, 66, 8),
    "XZ.identity": (51, 32, 4),
    "SharpDN.dirichlet_neumann": (38, 33, 5),
    "Samples.blind_grid": (28, 26, 6),
    "Cyclic.halperin": (32, 21, 3),
    "ClosedSum.convergence": (22, 19, 4),
}
for name, counts in expected.items():
    seen, queue = set(), ["DDM." + name]
    while queue:
        node = queue.pop()
        if node in seen:
            continue
        seen.add(node)
        queue.extend(i for i in records[node]["bodyRefs"] if i in records)
    total = len(seen) - 1
    named = sum(bool(records[i]["line"]) for i in seen) - 1
    modules = len({records[i]["module"] for i in seen})
    assert (total, named, modules) == counts, name
```
