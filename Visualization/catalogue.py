"""Exact 16-material comparison. From the repository root, run
python Visualization/catalogue.py --write to export or omit --write to check.
"""
import argparse
import csv
import io
from collections import Counter
from itertools import combinations, product

import typography as paper
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch, Rectangle

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
EXPT = ROOT / "Experiments/ReactionBounds"
sys.path.insert(0, str(EXPT))
from study import F, Q, positive, quadratic, s, setup, solve, update, block, N

if not __debug__:
    raise RuntimeError("Enable assertions to verify the certificates.")

L, _, U, _, right, D0 = setup()
assert N == 8
data = json.loads((EXPT / "results.json").read_text())
trials = {k["seed"]: s.Matrix([Q(str(t)) for t in k["trace"]]) for k in data["fits"]}
assert all((10**8*x).applyfunc(s.floor) == 10**8*x for x in trials.values())
q, tol = Q(5, 3), Q(1, 1000)
positive(q**2*L - U)
a = solve(L, F)
trials["Nominal FE"] = solve(right + D0, F)
trials["Reference"] = a/q


def repair(x, z):
    p, w, r = z - L*x, q**2*L*x - z, F - z
    t = solve(L, r)
    v, b = a - t - x, q**2*x - a + t
    eta, beta = p.dot(x), w.dot(x)
    den = q**2*beta - w.dot(b)
    assert L*v == p and L*b == w
    assert beta > 0 and den > 0 and eta >= 0
    assert eta > 0 or p.is_zero_matrix
    d = t if eta == 0 else t - v*(p.dot(t)/(eta + p.dot(v)))
    e = (t + b*(w.dot(t)/den))/q**2
    lo, hi = r.dot(e), r.dot(d)
    base = x + t/q
    center = x + (d + q*e)/(1+q)
    cap0 = (1-1/q)**2*r.dot(t)
    cap1 = (q-1)/(q+1)*(hi-lo)
    return d, e, lo, hi, base, center, cap0, cap1




labels = ["".join(m) for m in product("01", repeat=4)]
operators = {}
for m in labels:
    def material(i, j):
        return (Q(1, 2), Q(2))[int(m[int(i >= 4) + 2*int(j >= 4)])]

    _, D, _ = block(N, True, material)
    operators[m] = right + D

assert operators["0000"] == L and operators["1111"] == U
truth = {m: solve(K, F) for m, K in operators.items()}
samples = []
for name, x in trials.items():
    columns = {m: K*x for m, K in operators.items()}
    sep2, i, j = min(((u-v).dot(u-v)/x.dot(x), i, j)
                     for (i, u), (j, v) in combinations(columns.items(), 2))
    assert Q(2189, 10**6)**2 < sep2 < Q(2190, 10**6)**2
    assert (i, j) == ("0010", "1000")
    counts = [0]*7
    for m, K in operators.items():
        z = columns[m]
        d, e, lo, hi, base, center, cap0, cap1 = repair(x, z)
        G, H = update(L, q**2*L, x, z)
        assert G*d == H*e == F-z
        assert x+d == solve(G, F) and x+e == solve(H, F)
        loss = quadratic(K, x-truth[m])
        assert lo <= loss <= hi
        err0, err1 = [quadratic(K, y-truth[m]) for y in (base, center)]
        assert err0 <= cap0 and err1 <= cap1
        samples.append([name, m, loss, lo, hi, err0, cap0, err1, cap1])
        for k, ok in enumerate((hi <= tol, lo > tol, loss <= tol, cap0 <= tol,
                                err0 <= tol, cap1 <= tol, err1 <= tol)):
            counts[k] += int(bool(ok))
    assert counts[:3] == [0, 16, 0] and counts[4:] == [12, 16, 16]
    assert counts[3] == (3 if name == "Reference" else 0)

def decision(error, bound):
    assert 0 <= error <= bound
    return "certified" if bound <= tol else "inconclusive" if error <= tol else "failed"


def plate(narrow=False):
    starts = [617, 618, 619, 620, 621, "Nominal FE", "Reference"]
    assert list(trials) == starts
    grid = {(m, name): vals for name, m, *vals in samples}
    assert len(grid) == len(samples) == 112
    stream = io.StringIO()
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(["material", "start", "trial_loss", "trial_lower", "trial_upper",
                     "reference_loss", "reference_bound", "center_loss", "center_bound",
                     "reference_label", "reference_ceiling_1e6", "center_label", "center_ceiling_1e6"])
    paper.configure(export="--write" in sys.argv)
    plt.rcParams.update({ "svg.hashsalt":"DDM.Materials",
                         "svg.fonttype":"path", "pdf.fonttype":42, "text.color":"#152d42"})
    # The same four material bits identify a row on either sheet.
    width, height = (432, 1376) if narrow else (864, 682)
    fig = plt.figure(figsize=(width/72, height/72), facecolor="white")
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set(xlim=(0, width), ylim=(height, 0))
    ax.axis("off")

    def origin(h):
        return (0, 612*h) if narrow else (432*h, 0)

    def column(j):
        return 108 + 48*j + (5 if j >= 5 else 0)

    colors = {"certified":("#d3ede8", "#084f50"),
              "inconclusive":("#ffe8b7", "#623a0c"),
              "failed":("#754565", "#ffffff")}

    def label(x, y, text, size=18.2, ink="#000000", bold=False, align="center", gid=None):
        ax.text(x, y, text, ha=align, va="center", fontsize=size, color=ink,
                fontweight="bold" if bold else "normal", gid=gid)

    stats = [Counter(), Counter()]
    for i, m in enumerate(labels):
        y = 115+30*i
        for h in range(2):
            dx, dy = origin(h)
            # Bit zero is in the bottom left. High coefficient is dark.
            for b, bit in enumerate(m):
                ax.add_patch(Rectangle((dx+7+10*(b%2), dy+y-10*(b//2)), 10, 10,
                                       fc="#324a62" if bit=="1" else "#fff", ec="#8091a2", lw=.55))
            label(dx+54, dy+y, m)
        for j, start in enumerate(starts):
            vals = grid[m, start]
            codes = []
            for h, (loss, bound) in enumerate([vals[3:5], vals[5:7]]):
                state = decision(loss, bound)
                stats[h][state] += 1
                ceiling = int(s.ceiling(10**6*bound))
                assert (ceiling <= 1000) == bool(bound <= tol)
                codes.extend([state, ceiling])
                dx, dy = origin(h)
                x = dx + column(j)
                fc, fg = colors[state]
                slug = f"m{m}-s{j}-p{h}"
                ax.add_patch(Rectangle((x-23, dy+y-14), 46, 28, fc=fc, ec="none", gid=slug))
                label(x, dy+y, str(ceiling), ink=fg, gid=slug+"-value")
            writer.writerow([m, start, *[str(a.evalf(18)) for a in vals], *codes])

    assert stats == [Counter(certified=3, inconclusive=81, failed=28), Counter(certified=112)]
    for h, title in enumerate(["(a)  Reference correction", "(b)  Conditioned correction"]):
        dx, dy = origin(h)
        tag, heading = title.split("  ", 1)
        label(dx+7, dy+21, tag, 24.8, bold=True, align="left")
        label(dx+216, dy+21, heading, 24.8, bold=True)
        c = stats[h]["certified"]
        p = c+stats[h]["inconclusive"]
        label(dx+216, dy+53, f"{p} of 112 within tolerance    ·    {c} certified")
        for j, name in enumerate(["617", "618", "619", "620", "621", "FE", "Ref."]):
            label(dx+column(j), dy+84, name, bold=True)
        label(dx+41, dy+84, "Material", bold=True)
    label(width/2, 1225 if narrow else 609,
          r"Error bounds in $10^{-6}$    ·    Tolerance 1,000")
    legend = ["Pass, certified", "Pass, bound inconclusive", "Actual error above tolerance"]
    key = fig.legend(handles=[Patch(facecolor=c[0],label=t) for c,t in zip(colors.values(),legend)],
                     loc="lower center", bbox_to_anchor=(.5,.009), ncol=1 if narrow else 3, frameon=False,
                     handlelength=1.3, handleheight=1, columnspacing=1.5, fontsize=18.2)
    for item in key.get_texts():
        item.set_color("black")
    fig.canvas.draw()
    rd = fig.canvas.get_renderer()
    boxes = []
    for tag in ax.texts:
        bounds = tag.get_window_extent(rd)
        assert not any(bounds.overlaps(b) for b in boxes), tag.get_text()
        assert not bounds.overlaps(fig.legends[0].get_window_extent(rd))
        assert fig.bbox.contains(bounds.x0, bounds.y0) and fig.bbox.contains(bounds.x1, bounds.y1)
        if tag.get_gid():
            assert bounds.width < 46*fig.dpi/72 and bounds.height < 28*fig.dpi/72
        boxes.append(bounds)
    return fig, stream.getvalue()


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args=parser.parse_args()
    fig, data = plate()
    record=Path(__file__).with_suffix(".csv")
    if args.write:
        record.write_bytes(data.encode("utf8"))
    assert data == record.read_text(encoding="utf8")
    if not paper.AVAILABLE:
        print("Checked catalogue data only. Install Times New Roman for a byte comparison.")
        plt.close(fig)
        sys.exit(0)
    mini, same_data = plate(narrow=True)
    assert data == same_data
    for plate_fig, stem, fmt in ((fig, "material-catalogue", "svg"), (fig, "material-catalogue", "pdf"),
                                (mini, "material-catalogue-mobile", "svg")):
        image=io.BytesIO()
        meta={"Date":None} if fmt=="svg" else {"CreationDate":None, "ModDate":None}
        plate_fig.savefig(image,format=fmt,metadata=meta)
        file=ROOT / "docs" / "figures" / (stem+"."+fmt)
        output=image.getvalue()
        if fmt=="svg":
            output=output.replace(b"\r\n", b"\n")
        if args.write:
            file.write_bytes(output)
        if fmt=="svg":
            assert file.read_bytes().replace(b"\r\n", b"\n") == output
    plt.close(fig)
    plt.close(mini)
    print("Checked 112 trials, 224 corrections and the rendered SVG.")
