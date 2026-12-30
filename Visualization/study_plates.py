"""Shared production of the benchmark and supplementary plates.

Each plotted history, finite element field and point label is constructed
by the corresponding experiment. Both compositions use the same artists.
"""
import io
import re
from pathlib import Path
from xml.etree import ElementTree as ET

import matplotlib as mpl
from matplotlib.colors import LogNorm
import numpy as np

if __package__:
    from .journal import Sheet
    from .typography import header, FACE
else:
    from journal import Sheet
    from typography import header, FACE


STUDIES = {
    ("Equilibration", "elasticity"): 30,
    ("Acceleration", "checks"): 31,
    ("Inexact", "stopping"): 32, ("Inexact", "comparison"): 33,
    ("Defects", "budgets"): 34, ("Defects", "directions"): 35,
    ("Interfaces", "grid"): 36, ("Interfaces", "visibility"): 37,
    ("Interfaces", "traces"): 38, ("Refinement", "locality"): 39,
    ("Refinement", "patterns"): 40, ("Refinement", "crossed"): 41,
    ("Refinement", "rates"): 42, ("Reactions", "fields"): 50,
    ("Reactions", "stopping"): 51, ("Refinement", "strips"): 52,
    ("Refinement", "effort"): 53, ("Refinement", "tube"): 55,
}


def extract_titles(fig):
    """Read either panel notation used by the self-contained studies."""
    labels = []
    for ax in fig.axes:
        if hasattr(ax, "_colorbar"):
            continue
        for item in [ax.title, ax._left_title, *ax.texts]:
            s = item.get_text()
            m = re.fullmatch(r"(?:\((\w)\)|\$\\mathbf\{\((\w)\)\}\$)\s+(.+)", s)
            if m:
                a, b, title = m.groups()
                tag = a or b
                if item in ax.texts:
                    item.remove()
                else:
                    item.set_text("")
                break
            if re.fullmatch(r"\([a-z]\)", s):
                tag = s[1]
                full = ax.texts[list(ax.texts).index(item)+1]
                title = full.get_text()
                item.remove()
                full.remove()
                break
        else:
            raise ValueError([t.get_text() for t in ax.texts])
        labels.append(tag)
        header(ax, tag, title)
    assert labels and sorted(labels) == list("abcdefghi"[:len(labels)]), labels


def scales(fig, num):
    bars = [a for a in fig.axes if hasattr(a, "_colorbar")]
    for i, ax in enumerate(bars):
        bar = ax._colorbar
        if bar.orientation == "vertical":
            item, name = bar.mappable, ax.get_ylabel()
            ticks = bar.get_ticks()
            fig.delaxes(ax)
            ax = fig.add_axes([.2, .1, .6, .02])
            bar = fig.colorbar(item, cax=ax, orientation="horizontal", ticks=ticks)
            bar.set_label(name)
        if num == 45:
            bar.set_label(("Field value", "Absolute error")[i])
        bar.ax.minorticks_off()
        a, b = bar.ax.get_xlim()
        if bar.ax.get_xscale() in ("linear", "function") and not isinstance(bar.norm, LogNorm):
            ticks = np.linspace(a, b, 5)
            bar.set_ticks(ticks, labels=[f"{v:.6g}".replace("-", "−") for v in ticks])
        bar.outline.set_linewidth(1.05)
    if num == 45:
        for t in list(fig.texts):
            assert t.get_text() in ("Field value", "Absolute error")
            t.remove()


def normalize(fig, num):
    if num in STUDIES.values():
        extract_titles(fig)
    if num in (28, 29):
        for i, a in enumerate(fig.axes[1::2] if num == 28 else fig.axes):
            header(a, "ab"[i], fig.texts[i*2+1].get_text())
        for t in list(fig.texts):
            t.remove()
    scales(fig, num)
    for ax in fig.axes:
        if hasattr(ax, "_colorbar"):
            continue
        for side in ax.spines.values():
            side.set_linewidth(max(1.1, side.get_linewidth()))
        # The original two-column supplements used a 7.5 inch canvas.
        if num in STUDIES.values():
            scale = min(1.64, 12/fig.get_figwidth())
            for line in ax.lines:
                line.set_linewidth(scale*line.get_linewidth())
                line.set_markersize(scale*line.get_markersize())
                line.set_markeredgewidth(scale*line.get_markeredgewidth())
            ax.tick_params(which="major", width=1, length=4)
        if hasattr(ax, "header"):
            tag, title = ax.header
            title.set_math_fontfamily("stix")
    if num == 32:
        for ax in fig.axes:
            for ann in ax.texts:
                if ann.get_text() == "First pass":
                    ann.set_position((.11, .00238))
    if num == 46:
        # The magnitudes and counts all use the same probe rows.
        first = fig.axes[0]
        for text in first.texts:
            if text.get_text() in ("Load", "Scale"):
                text.set_position((0, 9))
        for j, ax in enumerate(fig.axes[1:], 1):
            ax._rows = [(v.get_position(), v.get_text()) for v in first.texts
                        if not isinstance(v, mpl.text.Annotation) and v.get_position()[0]<0]


def place(s):
    n, narrow = s.number, s.mobile
    w = s.width
    a = s.axes

    def block(ids, **kw):
        s.row(ids, **kw)

    def keyed(ids, groups, **kw):
        if narrow:
            for i, g in zip(ids, groups, strict=True):
                block([i], **kw)
                s.key(g)
        else:
            block(ids, **kw)
            s.pair_keys(groups)

    def fields(ratio, names, *, foot=90, start=None, size=None):
        span = 320 if narrow else size or 202
        left = 82 if narrow else start or 68
        block([0, 1, 2], names=names, width=span, height=span/ratio, x=left, foot=foot)
        s.scales(list(range(len(s.bars))))

    if n in (23, 29, 31, 32, 34, 35, 42, 47, 51, 57):
        block([0, 1], height=247)
        s.key(band=(91 if narrow else 39) if n == 29 else None)
    elif n == 24:
        block([0, 1], width=322, x=84, height=322/1.125, names=["Left error", "Right error"])
        s.scales([0])
        block([2, 3])
        s.key()
    elif n == 25:
        block([0, 1])
        s.key()
        block([2, 3])
        s.scales([0])
    elif n == 26:
        keyed([0, 1], [0, 1])
        block([2, 3], height=267)
        s.key(2)
    elif n == 27:
        block([0, 1], height=252)
        s.key(1)
        block([2, 3])
        s.key(0)
    elif n == 28:
        for ids in ([[0], [1]] if narrow else [[0, 1]]):
            for col, i in enumerate(ids):
                s.panels.append((s.fig.axes[i*2], 64+432*col, s.y+47, 350, 82))
            block(ids, width=318, x=91, top=157, pad=127)
        s.key(band=71 if narrow else 42)
    elif n == 30:
        fields(1.5, ["Global FE", "Repair at $k=1$", "Difference"])
        if narrow:
            block([3, 4, 5])
        else:
            block([3, 4, 5], width=183, x=92, height=189,
                  names=["Uniform 2D", "Layered 2D", "Layered 3D"])
        s.key()
    elif n == 33:
        keyed([0, 1], [0, 1])
    elif n == 36:
        block([0], x=13, width=w-26, height=172 if narrow else 198, foot=24,
              names=["Three spring networks"], gutter=7)
        block([1, 2], names=["Error with $f$ prescribed", "Error with $-f$ prescribed"])
        s.key()
    elif n == 37:
        block([0, 1])
        s.key(0)
        block([2, 3], names=["Load $f$ without extra support", "Load $-f$ without extra support"])
        s.key(1)
    elif n == 38:
        block([0, 1])
        block([2], x=81, width=w-103, height=124, names=["Exact local solves"])
        s.key()
    elif n == 39:
        if narrow:
            block([0], x=86, width=263, height=263, foot=81, names=["Diagonal reversal"])
            block([1, 2])
        else:
            tick = a[2].get_xticklabels()[-1]
            tick.set_transform(tick.get_transform() + mpl.transforms.ScaledTranslation(
                5/72, 0, s.fig.dpi_scale_trans))
            block([0, 1, 2], x=92, width=182, height=184,
                  names=["Reversed patch", "Grid $N=12$", "Grid $N=20$"])
        s.key()
    elif n == 40:
        for j in (0, 2):
            block([j, j+1], x=108, width=230, height=208, foot=21)
        block([4], x=96, width=w-120, height=240, names=["Minimum norm ratio"])
        s.key()
    elif n == 41:
        block([0, 1], x=73, width=307, height=256, foot=37)
        s.key(0)
        keyed([2, 3], [1, 2], height=245)
    elif n == 44:
        block([0, 1], height=203)
        s.scales([0])
        keyed([2, 3], [0, 1])
    elif n == 45:
        block([0, 1], height=171, names=["Global FE solution", "Trace error at step 27"])
        s.key()
        for start in (2, 5):
            span = 332 if narrow else 214
            names = [a[i].header[1].get_text().replace("Max. error  ", "")
                     for i in range(start, start+3)]
            if start == 5:
                s.note("Peak nodal errors")
            block(list(range(start, start+3)), width=span, height=span/2,
                  x=68 if narrow else 54, foot=54, names=names)
            s.scales([int(start == 5)])
    elif n == 46:
        left = 164 if narrow else 143
        span = 244 if narrow else 211
        if narrow:
            for i in range(3):
                block([i], width=span, x=left, top=91, pad=54, height=414,
                      names=[["First small step", "FE residual at 64", "FE fallbacks"][i]])
        else:
            for i, x in enumerate([left, 386, 634]):
                s.panels.append((a[i], x, s.y+91, span, 418))
                tag, title = a[i].header
                tag.set_position((-50 if i == 0 else -22, 54))
                title.set_position((0, 54))
                title.set_text(["Step test", "FE residual", "Fallbacks"][i])
                for t in (tag, title):
                    t.set_fontsize(24.8)
                    t.set_weight("bold")
            s.y += 604
        s.key()
    elif n == 48:
        for i, titles in ((0, ["Nonmatching grids", "Trace correction"]),
                          (2, ["Five trial bounds", "Updated centers"])):
            if narrow:
                for j in (0, 1):
                    block([i+j], x=99, width=310, height=229, names=[titles[j]])
                    s.key(i+j)
            else:
                block([i, i+1], x=99, width=310, height=229, names=titles)
                s.pair_keys([i, i+1])
    elif n == 50:
        for j in [0, 2]:
            block([j, j+1], x=52, width=362, height=190, foot=67)
        s.scales([0])
    elif n in (52, 54, 55, 56):
        if n == 52:
            fields(3, ["Global FE", "Residual test", "Guarded FE"])
        elif n == 54:
            fields(2, ["Global FE", "Hybrid", "Absolute error"], foot=51, size=226, start=46)
        else:
            fields(1, ["FE reference", "FE–DeepONet", "Pointwise error"])
        block([3, 4])
        s.key()
    elif n == 53:
        if narrow:
            block([0], height=280)
            s.key(0)
            block([1], width=270, height=355, x=132)
            s.key(1)
        else:
            keyed([0, 1], width=275, height=348, x=128, groups=[0, 1])
    else:
        raise ValueError(n)
    return s.render()


def compose(fig, number, mobile_path=None, *, compare=False, check_viewbox=False):
    """Build both layouts from one data set, leaving the full sheet for export."""
    normalize(fig, number)
    s = Sheet(fig, number, True)
    if number in (52, 56):
        for ax in s.axes[:3]:
            ax.yaxis.labelpad = 20
    tails = {ax: list(ax.texts) for ax in fig.axes}
    if number == 46:
        for ax in s.axes[1:]:
            for (x, y), text in ax._rows:
                ax.text(x, y, text, transform=ax.get_yaxis_transform(), va="center",
                        ha="center", fontsize=18.2, fontfamily=FACE, color="black")
            for x, label in ((-.497, "Load"), (-.247, "Scale")):
                ax.annotate(label, (x, 1), (0, 9), xycoords="axes fraction",
                            textcoords="offset points", ha="center", fontsize=18.2,
                            fontfamily=FACE, color="black")
    original = [*fig.texts]
    place(s)
    if mobile_path:
        data = io.BytesIO()
        fig.savefig(data, format="svg", dpi=460, metadata={"Date": None})
        payload = data.getvalue().replace(b"\r\n", b"\n")
        if check_viewbox:
            expected = ET.parse(mobile_path).getroot().attrib["viewBox"]
            actual = ET.fromstring(payload).attrib["viewBox"]
            assert actual == expected, (mobile_path, actual, expected)
        elif compare:
            assert Path(mobile_path).read_bytes() == payload, mobile_path
        else:
            Path(mobile_path).write_bytes(payload)
    for leg in list(fig.legends):
        leg.remove()
    for t in list(fig.texts):
        if t not in original:
            t.remove()
    if number == 46:
        for ax in s.axes[1:]:
            for t in list(ax.texts):
                if t not in tails[ax]:
                    t.remove()
    s.width = 864
    s.y = 0
    s.mobile = False
    s.panels, s.legends, s.notes = [], [], []
    return place(s)
