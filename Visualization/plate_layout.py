"""Lay out the interface studies at 180 mm and 88 mm without rescaling individual labels.

Coordinates are in points on the 864 pt source canvas. Narrow figures re-use
the same panels, including ticks, data markers and annotations, in reading order.
The SVG carries the rectangles needed to reproduce the single-column layout.
"""
from __future__ import annotations

import json
from math import ceil, isclose

import matplotlib as mpl
from matplotlib.ticker import FixedLocator

if __package__:
    from .plate_keys import display, heading
else:
    from plate_keys import display, heading

from matplotlib import font_manager as fm

FACE = "Times New Roman" if "Times New Roman" in fm.get_font_names() else (
    "Liberation Serif" if "Liberation Serif" in fm.get_font_names() else "STIXGeneral")

HEAD = 24.8
TICK = 18.2
KEY = 18.2
WIDTH = 864
COLUMN = 432


def annotation(t, minimum=17.7):
    if t.get_text().strip():
        t.set_fontsize(max(minimum, t.get_fontsize()))
        t.set_fontfamily(FACE)
        t.set_math_fontfamily("stix")


def axis_style(axis, number):
    # Freeze the locators before changing font metrics or axes aspect.
    if not isinstance(axis.get_major_locator(), FixedLocator):
        axis.set_major_locator(FixedLocator(axis.get_majorticklocs()))
    axis.set_tick_params(which="major", labelsize=TICK, colors="black",
                         pad=10 if axis.axis_name == "x" else 4)
    axis.set_tick_params(which="minor", colors="black")
    axis.labelpad = 6
    t = axis.label
    t.set_text(display(number, t.get_text()))
    t.set_fontfamily(FACE)
    t.set_math_fontfamily("stix")
    t.set_fontsize(HEAD)
    t.set_fontweight("bold")
    t.set_color("black")
    t.set_alpha(1)
    for lab in [axis.get_offset_text(), *axis.get_ticklabels()]:
        lab.set_color("black")
        lab.set_alpha(1)
        lab.set_fontfamily(FACE)
        lab.set_math_fontfamily("stix")
        lab.set_weight("normal")
        lab.set_fontsize(TICK)


def restyle(ax, number):
    if not ax.axison:
        for t in ax.texts:
            annotation(t)
        return
    for axis in (ax.xaxis, ax.yaxis):
        axis_style(axis, number)
    for s in ax.spines.values():
        s.set_color("black")
        s.set_alpha(1)
    for t in ax.texts:
        annotation(t)


def heading_pair(tag, title, label, center, baseline, size=HEAD):
    for t, x, align in ((tag, label, "left"), (title, center, "center")):
        t.set_color("black")
        t.set_alpha(1)
        t.set_fontfamily(FACE)
        t.set_fontweight("bold")
        t.set_fontsize(size)
        t.set_horizontalalignment(align)
        t.set_verticalalignment("baseline")
        t.set_position((x, baseline))
    title.set_text(heading(title.get_text()))


def collect_keys(fig):
    """Retain distinct keys when panel colours denote different quantities."""
    src = [*fig.legends, *(a.get_legend() for a in fig.axes if a.get_legend())]
    sets = []
    for leg in src:
        labels = [x.get_text() for x in leg.get_texts()]
        assert len(leg.legend_handles) == len(labels)
        sets.append(list(zip(leg.legend_handles, labels)))
        leg.remove()
    return sets


def keyset(fig, row, width, size=KEY):
    """Fit the key by changing its number of columns at fixed print size."""
    for cols in range(len(row), 0, -1):
        l = fig.legend([k for k, _ in row], [s for _, s in row], frameon=False,
                       bbox_to_anchor=(.5, .5), loc="center", ncols=cols,
                       handlelength=1.58, handletextpad=.43, labelspacing=.48,
                       columnspacing=.91, borderpad=.08, borderaxespad=0,
                       prop={"family": FACE, "size": size})
        rect = l.get_window_extent(fig.canvas.get_renderer())
        w, h = rect.width*72/fig.dpi, rect.height*72/fig.dpi
        if (len(row) < 4 or cols != len(row)-1) and w <= width-14:
            return l, ceil(h+18)
        l.remove()
    raise ValueError(row)


def keys(fig, groups, narrow):
    if not groups:
        return [], 0
    # A narrow view of a long compound key is easier to read in two groups.
    shared = len(groups) == 1
    if not narrow and shared:
        trial, h = keyset(fig, groups[0], COLUMN)
        if h <= 51:
            return [(trial, .5)], h
        trial.remove()
        if len(groups[0]) > 1:
            lst = groups[0]
            m = (len(lst)+1)//2
            candidates = []
            for split in sorted(set(x for x in (m, m-1, m+1) if 0 < x < len(lst))):
                parts = [lst[:split], lst[split:]]
                tests = [keyset(fig, row, COLUMN) for row in parts]
                candidates.append((max(y for _,y in tests), sum(y for _,y in tests),
                                   abs(len(lst)-2*split), split))
                for t, _ in tests:
                    t.remove()
            cut = m if len(lst)==8 else min(candidates)[-1]
            groups = [lst[:cut], lst[cut:]]
    if narrow:
        groups = [sum(groups, [])]
    made = [keyset(fig, row, COLUMN) for row in groups]
    room = max(h for _, h in made)
    if shared and len(made)==2:
        left, right = [l for l, _ in made]
        lengths = [ceil(l.get_window_extent(fig.canvas.get_renderer()).width * 72/fig.dpi) for l in (left, right)]
        # Centre a common key as a whole. The mobile crop separates the groups
        # at the space between items, never between a marker and its text.
        x, y = lengths
        return [(left, (.5-(y+19)/(2*WIDTH))), (right, (.5+(x+19)/(2*WIDTH)))], room
    return [(l, (k+.5)/len(made)) for k, (l, _) in enumerate(made)], room


def title_layout(fig, number, cells, top, width, height, columns):
    pitch = width/columns
    for j, cx in enumerate(cells):
        col = j % columns
        tag, text = fig.texts[2*j:2*j+2]
        pad = 15 if j == 1 and number in (64, 106) else 8
        heading_pair(tag, text, (col*pitch + pad)/width, cx/width, 1-(top[j]+29)/height)


def put_labels(fig, key, height, start, room):
    for leg, x in key:
        leg.set_bbox_to_anchor((x, 1-(start+room*.5)/height))


def schedule(fig, number, width, height, cells):
    """Record non-overlapping crops to avoid regenerating data in a second run."""
    stack, at = [], 0
    for x, y, w, h in cells:
        assert w <= COLUMN and x+w <= width and y+h <= height
        scale = 1.25 if number in (61, 63) and w == 288 else 1
        stack.append([x, y, w, h, (COLUMN-scale*w)/2, at, scale])
        at += h*scale
    fig._single_column = {"plate": number, "size": [width, height],
                          "canvas": [COLUMN, at], "windows": stack}


def metadata(fig):
    result = {"Date": None}
    if hasattr(fig, "_single_column"):
        result["Description"] = json.dumps(fig._single_column, separators=(",", ":"))
    return result


def arrange(fig, number, *, narrow=False):
    """Choose a page height from the data area, bar scales and number of key rows."""
    mpl.rcParams["mathtext.fontset"] = "stix"
    groups = collect_keys(fig)
    key, kh = keys(fig, groups, narrow)
    width = COLUMN if narrow else WIDTH
    if number == 63:
        # Three proof diagrams share an axes and have independent coordinate ranges.
        fig.set_size_inches(12, 7.5)
        for i, (tag,t) in enumerate(zip(fig.texts[::2], fig.texts[1::2])):
            heading_pair(tag, t, (i*288+5)/width, (i+.5)/3, 1-33/540)
        for t in fig.axes[0].texts:
            annotation(t, 16.6)
        schedule(fig, number, WIDTH, 540, [(k*288, 0, 288, 540) for k in range(3)])
        return
    n = len(fig.texts)//2
    assert len(fig.texts) == 2*n and n in (2, 3, 4), (number, fig.texts)
    columns = 1 if narrow else min(n, 3) if n==3 else 2
    pitch = width//columns
    for a in fig.axes:
        restyle(a, number)
    top = []
    anchor = []
    cuts = []
    y = 0
    for row in range(ceil(n/columns)):
        # Row height accounts for equal-aspect mesh plots and for a full set
        # of labels below the upper row of a four-panel field history.
        first = row*columns
        chart = 239
        above = 55
        below = 91
        if number in (64, 106):
            # Tall rotated labels need clearance below the panel marker.
            above = 79
        if number in (59, 61):
            above = 76
            chart = 168 if columns==3 else 202
        if number in (67, 68, 73):
            chart = 201
        if number==76:
            chart, below = 246, 20
        if number==78 and first < 2:
            chart, below = 165, 25
        if number==116:
            chart = 95.5 if columns==3 else 156
        if number in (128, 129):
            chart = 274
        end = y + above + chart + below
        for j in range(first, min(n, first+columns)):
            x = (j%columns)*pitch
            left, span = 90, 312
            if number==76 or (number==78 and j < 2):
                left, span = 13, 406
            if columns==3:
                left, span = 60, 211
            if number==10 and j==0:
                left, span = 81, 327
            if number in (62,64) and j==1:
                left, span = 73, 341
            if number==109 and j==0:
                left, span = 101, 301
            if number==112 and j==0:
                left, span = 113, 291
            if number in (128, 129):
                left, span = 30, 370
            if number==116 and columns==3:
                left, span = 75, 191
            top.append(y)
            anchor.append((x+left, y+above, span, chart))
            cuts.append((x, y, pitch, end-y))
        y = end
    if number in (62, 64):
        # Open the first fractional tick pair on the log scale.
        from matplotlib.transforms import ScaledTranslation
        tick = fig.axes[1].get_xticklabels()[0]
        tick.set_transform(tick.get_transform() + ScaledTranslation(-5/72, 0, fig.dpi_scale_trans))
    bars = {}
    if number in (59,61,68):
        bars[n] = (width//2-190, y+7, 380, 14)
        cuts.append((width//2-COLUMN//2, y, COLUMN, 98))
        y += 98
    elif number==79:
        for j in range(2):
            bars[n+j] = (j*COLUMN+79, y+7, 329, 14)
            cuts.append((j*COLUMN, y, COLUMN, 98))
        y += 98
        cuts = [cuts[i] for i in (0,2,1,3)]
    elif number==116:
        for j in range(2):
            bars[3+j] = ((0 if narrow else j*COLUMN)+71, y+6, 310, 15)
            if narrow:
                y += 103
        if not narrow:
            y += 103
    height = y+kh
    fig.set_size_inches(width/72, height/72)

    def box(a, x, down, u, v):
        a.set_position([x/width, 1-(down+v)/height, u/width, v/height])
    for j, rect in enumerate(anchor):
        box(fig.axes[j], *rect)
    for j, rect in bars.items():
        scale = fig.axes[j]
        box(scale, *rect)
        # The continuous linear scales on these plates share a midpoint
        # convention, even when the left and right fields have different units.
        lo, hi = scale.get_xlim()
        ticks = scale.get_xticks()
        if len(ticks) != 5 or any(
            not isclose(value, lo + (hi - lo)*i/4, abs_tol=1e-13, rel_tol=1e-12)
            for i, value in enumerate(ticks)
        ):
            raise ValueError(f"Plate {number}, scale {j} has inconsistent tick positions")
    if number in (83, 101):
        k = int(number==101)
        x, down, u, v = anchor[k]
        box(fig.axes[2], x+u*(.51 if not k else .2), down+v*(.05 if not k else .259),
            u*(.435 if not k else .596), v*(.396 if not k else .46))
        if fig.axes[2].get_title():
            fig.axes[2].set_title(fig.axes[2].get_title(), fontsize=HEAD, weight="bold", pad=7)
    assert len(fig.axes)==n+len(bars)+(number in (83,101))
    title_layout(fig, number, [x+w/2 for x,_,w,_ in anchor], top, width, height, columns)
    put_labels(fig, key, height, y, kh)
    if not narrow and number<116:
        for leg, x in key:
            span = min(COLUMN, 2*ceil(leg.get_window_extent(fig.canvas.get_renderer()).width*36/fig.dpi)+12)
            cuts.append((round(width*x)-span//2, y, span, kh))
        schedule(fig, number, width, height, cuts)
