# Checking tube equilibrium without the global FE solution

[Main results](../README.md#a-three-dimensional-tube) · [Reference-based comparison](ScientificReview.md#the-tube-experiment) · [P2 model and inputs](../Supplements/Refinement/README.md#a-three-dimensional-checkpoint-test)

In the static P2 test, a small displacement increment coexists with a large force imbalance. From update 6 to 24 with IQN-ILS, the relative trace defect decreased by a factor of about 91,300. Over the same interval the measured force imbalance **increased** from 9.73% to 11.47%. The norm of the unscaled imbalance increased too, from $8.44\times10^{-8}$ to $9.99\times10^{-8}$ in the model's force units.

<p align="center"><a href="figures/tube-balance.svg"><picture><source media="(max-width: 680px)" srcset="figures/tube-balance-mobile.svg"><img src="figures/tube-balance.svg" width="1080" alt="Relative trace defect and force imbalance at the same four updates. The orange IQN trace defect drops from 0.00654 to 7.16e−8 while its force imbalance rises from 9.73 to 11.47 percent."></picture></a></p>

**Fig. 1.** The aligned panels compare the same updates after the initial transient. The vertical axis in (a) is logarithmic. Panel (b) uses a linear percentage scale. Markers denote evaluations. The lines between evaluations guide the eye. The table includes the first update and the two later relaxation samples. $k$ is the index of the common interface iterate.

## Definitions

For an imposed interface displacement $x$, let $T(x)$ be the outer trace obtained from the network traction and the outer Neumann solve. Compute

```math
\begin{aligned} d(x)&=\frac{\|T(x)-x\|_2}{\|x\|_2},\\[7pt]
b(x)&=\frac{\|f_i(x)+f_o(x)\|_2}{\|f_i(x)\|_2+\|f_o(x)\|_2}. \end{aligned}
```

The two FE Dirichlet solves impose the **same** $x$ and use zero interior initial guesses. Map the inner and outer reactions to a common coordinate order, zero the constrained components and take Euclidean norms over the remaining entries. The diagnostic needs no reference displacement, stored FE reaction or joined solve. Each force check costs two additional FE solves.

At the zero starting trace the code skips the relative stopping decision. For nonzero $x$ it stops at the first $d(x)\lt 10^{-7}$. For positive denominator $0\le b(x)\le1$ by the triangle inequality and $b(x)=0$ exactly at equilibrium. If both reactions vanish, the ratio is undefined and the code refuses to report it. This is a force diagnostic on the specified mesh. It supplies no mesh-independent displacement bound. In particular, $d$ measures the **unrelaxed map defect**, which can differ from the change between successive accelerated iterates.

| Method | First crossing | Trace defect $d$ | Imbalance $b$ | Reference-scaled FE imbalance |
| --- | ---: | ---: | ---: | ---: |
| Relaxation 0.1 | 118 | 9.4965e−8 | 11.47328% | 23.16164% |
| IQN-ILS, depth 8 | 24 | 7.1607e−8 | 11.47330% | 23.16169% |

The last column comes from a [separate run with a global reference](ScientificReview.md#the-tube-experiment). It divides the force discrepancy by the inner reaction norm at the reference trace. The two reported percentages have different denominators. Their difference does not indicate an improvement. Both tests reached the same update counts on this example. The two threshold definitions need not agree in general.

## Measured values

The diagnostic sampled five IQN-ILS points and seven relaxation points. Depth zero denotes relaxation. The largest monitored relative linear residual of the 24 auxiliary solves was below $10^{-10}$. The two histories start with the same relaxation step. The initial coincidence is expected.

```csv
depth,update,map_defect,norm_inner,norm_outer,norm_sum,balance,inner_linear_residual,outer_linear_residual
8,1,4.20906326113,1.13984876312e-06,2.15799316921e-07,9.30918840272e-07,0.686696535757,8.75025717182e-11,9.85814773791e-11
8,6,0.00653903518157,4.3889407998e-07,4.29356002779e-07,8.44374608958e-08,0.0972501616441,8.10118816639e-11,9.00869310006e-11
8,12,5.92584486437e-05,4.38252939077e-07,4.32226869975e-07,9.98553671437e-08,0.114713019309,8.1013174455e-11,8.71855281682e-11
8,18,2.8944346302e-06,4.38259851935e-07,4.32219679282e-07,9.98792462755e-08,0.11474048808,8.12471073084e-11,8.71080474835e-11
8,24,7.16067849192e-08,4.38260021324e-07,4.32218950582e-07,9.98726709935e-08,0.114733008168,8.10083239835e-11,8.94900564604e-11
0,1,4.20906326113,1.13984876312e-06,2.15799316921e-07,9.30918840272e-07,0.686696535757,8.75025717182e-11,9.85814773791e-11
0,6,0.193008831431,4.86381931587e-07,3.91760146917e-07,1.55825003797e-07,0.177448510454,8.06692253224e-11,9.25327765857e-11
0,12,0.0435471108402,4.48302093665e-07,4.18810190367e-07,8.41188192057e-08,0.0970102958461,8.09777108831e-11,9.52864892197e-11
0,18,0.0122602514136,4.4103969018e-07,4.27524066105e-07,8.75982563892e-08,0.100854146578,8.25109251655e-11,9.46840361074e-11
0,24,0.00373305409944,4.39091023571e-07,4.30447913072e-07,9.337739151e-08,0.107387245786,8.10061360869e-11,8.89497217115e-11
0,60,3.83111299354e-05,4.38262600154e-07,4.32197454304e-07,9.97308951757e-08,0.114572627043,8.10188779716e-11,8.83500500059e-11
0,118,9.49648481605e-08,4.38260034688e-07,4.32218910132e-07,9.98724638545e-08,0.114732773778,8.10113711727e-11,8.70910446742e-11
```

## Reproduce the diagnostic

Use the [public inputs and environment](../Supplements/Refinement/README.md#reproduce-this-study) with the three source blocks `tube.py`, `quadratic.py` and `tube2.py` from that chapter. Save the block below as `balance.py` beside them. Run `python balance.py` with one BLAS thread from that directory. It verifies the three published input hashes. Neither `ref2.npz` nor `quad_results.json` is needed. This calculation is separate from the routine CI jobs.

```python
"""P2 tube diagnostic. No joined solution or reference trace is loaded."""
from copy import copy

import numpy as np
from numpy.linalg import norm
from scipy.spatial import cKDTree

from quadratic import bodies
from tube import Learned, files
from tube2 import Port


def audit(inner, outer, perm, free, x, step, depth):
    # Both Dirichlet systems start with zero interior guesses.
    u, _, eu = inner.solve(x[np.argsort(perm)], tol=1e-10)
    v, _, ev = outer.solve(x, tol=1e-10)
    assert max(eu, ev) < 1e-10
    fi = inner.action(u)[inner.ids[perm]] * free
    fo = outer.action(v)[outer.ids] * free
    value = norm(fi + fo)
    scale = norm(fi) + norm(fo)
    assert scale > 0
    ratio = value / scale
    assert 0 <= ratio <= 1 + 1e-13
    print("audit", depth, step, *(format(z, ".12g") for z in
          (norm(fi), norm(fo), value, ratio, eu, ev)), flush=True)
    return ratio


def run(depth, net, port, inner, outer, perm, free):
    x = np.zeros_like(port.iface)
    warm = None
    xs, rs = [], []
    for j in range(201):
        _, traction, _ = net.network(port, x)
        warm = port.neumann(traction, initial=warm)
        r = warm[port.flat] - x
        assert np.isfinite(r).all() and norm(x[~free]) < 1e-14
        rho = norm(r) / norm(x) if norm(x) > 0 else np.inf
        done = rho < 1e-7
        if j in {1, 6, 12, 18, 24, 60} or done:
            print("map", depth, j, format(rho, ".12g"), flush=True)
            imbalance = audit(inner, outer, perm, free, x, j, depth)
            if done:
                print("exit", depth, j, rho, imbalance, flush=True)
                return
        proposal = x + .1*r
        if depth:
            xs.append(x.ravel())
            rs.append(r.ravel())
            xs, rs = xs[-depth-1:], rs[-depth-1:]
            if len(xs) > 1:
                dx = np.diff(xs, axis=0).T
                dr = np.diff(rs, axis=0).T
                coef = np.linalg.lstsq(dr, r.ravel(), rcond=1e-8)[0]
                proposal -= ((dx + .1*dr) @ coef).reshape(x.shape)
        x = proposal
    raise RuntimeError("No crossing within 200 updates")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    files()
    model = Learned()
    inside, neumann = bodies()
    dist, order = cKDTree(inside.iface).query(neumann.iface)
    assert max(dist) < 2e-6 and len(order) == len(np.unique(order)) == len(inside.ids)
    active = ~neumann.zero[neumann.ids]
    assert np.array_equal(active, ~inside.zero[inside.ids[order]])
    interface = Port(neumann)
    model.features(interface)
    # Share immutable mesh arrays, but configure separate boundary conditions.
    outside = copy(neumann)
    inside.configure(True)
    outside.configure(True)
    neumann.configure()
    for depth in [8, 0]:
        run(depth, model, interface, inside, outside, order, active)
```

## Reproduce the figure

Run the block below at the repository root with [the figure requirements](../Experiments/Figures/requirements.txt). It checks the tabulated force ratios and regenerates the vector graphic. The two methods use distinct markers and line styles in addition to color. The plotted values are the four common checkpoints from update 6 through 24.

```python
"""Plot the common four late checkpoints from the Markdown data block."""
from pathlib import Path
from io import StringIO
import csv
import re

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter

p = Path("docs/TubeBalance.md").read_text(encoding="utf8")
table, = re.findall(r"^```csv\n(.*?)^```$", p, re.M | re.S)
rows = list(csv.DictReader(StringIO(table)))
assert len(rows) == 12
samples = {}
for row in rows:
    key = (int(row["depth"]), int(row["update"]))
    delta, fi, fo, residual, balance = [float(row[k]) for k in
        ("map_defect", "norm_inner", "norm_outer", "norm_sum", "balance")]
    assert key not in samples and abs(balance - residual/(fi+fo)) < 2e-11
    assert abs(fi-fo) <= residual <= fi+fo
    samples[key] = (delta, 100*balance)
assert {k for k, v in samples.items() if v[0] < 1e-7} == {(0, 118), (8, 24)}
assert samples[8, 6][1] < samples[8, 24][1]
from Visualization import typography as paper
paper.configure(export=True)
mpl.rcParams.update({
                     "axes.edgecolor": paper.INK, "axes.linewidth": .9,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "text.color": paper.INK, "axes.labelcolor": paper.INK,
                     "xtick.color": paper.INK, "ytick.color": paper.INK,
                     "svg.hashsalt": "P2-local", "svg.fonttype": "path"})
fig, axes = plt.subplots(1, 2, figsize=(10.7, 4.45))
fig.subplots_adjust(left=.085, bottom=.284, top=.825, right=.971, wspace=.36)
xs = [6, 12, 18, 24]
colors = ["#255a9b", "#b54611"]
for k, ax in enumerate(axes):
    paper.header(ax, "ab"[k], ("Relative trace defect", "FE force imbalance")[k], pad=14)
    ax.set_xlabel("Interface updates", labelpad=6)
    ax.set_xlim(4.7, 25.3)
    ax.set_xticks(xs)
    ax.tick_params(length=3.8, pad=5)
    ax.set_axisbelow(True)
    ax.grid(axis="y", color="#dce3e8", linewidth=.85)
    if k == 0:
        ax.set_yscale("log")
        ax.set_ylim(1.25e-8, .9)
        ax.set_yticks([10.**(-i) for i in [1, 3, 5, 7]])
        ax.minorticks_off()
    else:
        ax.set_ylim(7.25, 19.3)
        ax.set_yticks([9, 12, 15, 18])
        ax.yaxis.set_major_formatter(PercentFormatter(100, decimals=0))
    for i, depth in enumerate([0, 8]):
        ys = [samples[depth, j][k] for j in xs]
        ax.plot(xs, ys, color=colors[i], lw=2.05, linestyle=["-", "--"][i],
                marker=["s", "o"][i], ms=7.7, mec=colors[i], mew=1.6,
                mfc=["white", colors[i]][i], clip_on=False,
                label=["Relaxation (0.1)", "IQN-ILS, depth 8"][i])
for j, xy, side in [(6, (3, -22), "left"), (24, (1, 10), "right")]:
    y = samples[8, j][1]
    axes[1].annotate(f"{y:.2f}%", (j, y), xytext=xy, ha=side, textcoords="offset points",
                     color=colors[1], fontweight="semibold", fontsize=13)
axes[0].annotate(r"$7.16\times10^{-8}$", (24, samples[8, 24][0]),
                 xytext=(6, 56), ha="right", textcoords="offset points",
                 color=colors[1], fontsize=13.5,
                 arrowprops=dict(arrowstyle="-", lw=.8, color=colors[1], shrinkB=5))
fig.legend(*axes[0].get_legend_handles_labels(), loc="lower center", frameon=False,
           bbox_to_anchor=(.52, .014), ncol=2, columnspacing=3, handlelength=3.1)
paper.finish(fig, data_colors=colors)
from Visualization.study_plates import compose
compose(fig, 57, "docs/figures/tube-balance-mobile.svg")
out = Path("docs/figures/tube-balance.svg")
fig.savefig(out, metadata={"Date": None})
out.write_bytes(out.read_text(encoding="utf8").encode("utf8"))
plt.close(fig)
```
