"""Typography for the numerical figures at equal display widths."""
from pathlib import Path
import warnings

import matplotlib as mpl
from matplotlib import font_manager as fm

if __package__:
    from .axis_labels import check_label
else:
    from axis_labels import check_label

FAMILY = "Times New Roman"
AVAILABLE = FAMILY in fm.get_font_names()
# CI also exercises the data on Linux, without distributing proprietary fonts.
FACE = FAMILY if AVAILABLE else (
    "Liberation Serif" if "Liberation Serif" in fm.get_font_names() else "STIXGeneral")
HEADING, LABEL, TICK, KEY = 17.0, 16.0, 14.5, 14.5
INK = "#000000"


def configure(*, export=False):
    if export and not AVAILABLE:
        raise RuntimeError("Install Times New Roman (regular, italic, bold and bold italic) before export.")
    if AVAILABLE:
        for weight in ("normal", "bold"):
            for style in ("normal", "italic"):
                path = Path(fm.findfont(fm.FontProperties(family=FACE, style=style, weight=weight),
                                        fallback_to_default=False))
                face = fm.get_font(path)
                if face.family_name != FACE or (weight == "bold") != ("Bold" in face.style_name) or (
                        (style == "italic") != ("Italic" in face.style_name)):
                    raise RuntimeError(f"Missing {FACE} {weight} {style}")
    warnings.filterwarnings("error", message="Glyph .* missing from font.*")
    mpl.rcParams.update({
        "axes.edgecolor": INK, "axes.labelcolor": INK, "text.color": INK,
        "xtick.color": INK, "ytick.color": INK, "axes.titlecolor": INK,
        "font.family": FACE, "font.serif": [FACE], "font.size": LABEL,
        "axes.labelsize": LABEL, "axes.titlesize": HEADING,
        "axes.titleweight": "normal", "legend.fontsize": KEY,
        "xtick.labelsize": TICK, "ytick.labelsize": TICK,
        "mathtext.fontset": "custom", "mathtext.default": "it",
        "mathtext.rm": FACE, "mathtext.it": FACE+":italic", "mathtext.bf": FACE+":bold",
        "mathtext.bfit": FACE+":italic:bold", "mathtext.sf": FACE,
        "mathtext.tt": FACE, "mathtext.cal": FACE+":italic", "mathtext.fallback": "stix",
        "svg.fonttype": "path", "pdf.fonttype": 42, "pdf.use14corefonts": False,
    })


def size(fig, points, nominal_width=12):
    """Scale the type to the intended display width of the plate."""
    return points*fig.get_figwidth()/nominal_width


def header(ax, letter, text, pad=11):
    """Keep the title on the axes centreline and reserve the left gutter for the letter."""
    font = size(ax.figure, HEADING)
    common = dict(xycoords="axes fraction", textcoords="offset points", va="baseline",
                  fontsize=font, color=INK)
    tag = ax.annotate(f"({letter})", (0,1), (-size(ax.figure, 4),pad), ha="right",
                      weight="bold", **common)
    name = ax.annotate(text, (.5,1), (0,pad), ha="center", **common)
    ax.header = tag, name


def style_axes(fig, nominal_width=12):
    """Normalize typographic roles after adding all axes and colorbars."""
    def scaled(points):
        return size(fig, points, nominal_width)

    # Apply after plot-specific styles. Never recolor the data artists or grid.
    for ax in fig.axes:
        ax.tick_params(axis="both", which="both", colors=INK)
        ax.tick_params(axis="both", which="major", width=scaled(1.1))
        for spine in ax.spines.values():
            spine.set_edgecolor(INK)
            spine.set_linewidth(max(spine.get_linewidth(), scaled(1.2)))
        for axis in (ax.xaxis, ax.yaxis):
            check_label(axis.get_label_text(), f"{axis.axis_name} axis")
            axis.label.set_color(INK)
            axis.get_offset_text().set_color(INK)
            axis.label.set_fontsize(scaled(LABEL))
            axis.get_offset_text().set_fontsize(scaled(TICK))
            for tick in axis.get_ticklabels():
                tick.set_fontsize(scaled(TICK))
        if hasattr(ax,"header"):
            for text in ax.header:
                text.set_fontsize(scaled(HEADING))
    legends = [*fig.legends, *(ax.get_legend() for ax in fig.axes if ax.get_legend())]
    for leg in legends:
        for text in leg.get_texts():
            text.set_fontsize(scaled(KEY))


def finish(fig, *, data_colors=(), nominal_width=12):
    """Style the axes and distinguish series annotations from structural text."""
    style_axes(fig, nominal_width)
    # Only in-panel data labels can inherit a series color. A tick or heading
    # stays black even when its text is the same number as a plotted value.
    palette = {mpl.colors.to_hex(c) for c in data_colors}
    labels = set()
    for i, ax in enumerate(fig.axes):
        for j, text in enumerate(ax.texts):
            if text in getattr(ax, "header", ()) or not text.get_text():
                continue
            if mpl.colors.to_hex(text.get_color()) in palette:
                labels.add(text)
                if text.get_gid() is None:
                    text.set_gid(f"data-label-{i}-{j}")
    for text in fig.findobj(mpl.text.Text):
        if text not in labels and mpl.colors.to_hex(text.get_color()) != "#ffffff":
            text.set_color(INK)
    fig.canvas.draw()
    renderer = fig.canvas.get_renderer()
    for ax in fig.axes:
        if hasattr(ax,"header"):
            a,b = [label.get_window_extent(renderer) for label in ax.header]
            if ax.header[1].get_text():
                assert abs((b.x0+b.x1)/2 - (ax.bbox.x0+ax.bbox.x1)/2) < .1
                assert a.x1 < ax.bbox.x0
            if a.overlaps(b):
                raise ValueError("Overlapping panel heading "+ax.header[1].get_text())
