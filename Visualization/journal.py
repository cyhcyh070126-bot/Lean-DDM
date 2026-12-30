"""Physical layout of the field and convergence plates.

One 432 pt cell maps to 88 mm. The two-column master has two cells or
three narrower field plots on a common 864 pt baseline. Positions below
measure from the top of the sheet. The axes retain their data limits.
"""
from __future__ import annotations

import math

if __package__:
    from .plate_keys import heading
    from .plate_layout import COLUMN, HEAD, WIDTH, FACE, collect_keys, keyset, restyle
else:
    from plate_keys import heading
    from plate_layout import COLUMN, HEAD, WIDTH, FACE, collect_keys, keyset, restyle


class Sheet:
    def __init__(self, fig, number, mobile):
        self.fig, self.number, self.mobile = fig, number, mobile
        self.width = COLUMN if mobile else WIDTH
        self.y = 0
        self.panels, self.legends, self.notes = [], [], []
        self.groups = collect_keys(fig)
        self.axes = sorted((a for a in fig.axes if hasattr(a, "header")),
                           key=lambda a: a.header[0].get_text())
        self.bars = [a for a in fig.axes if hasattr(a, "_colorbar")]
        for ax in fig.axes:
            restyle(ax, number)

    def note(self, text, space=39):
        self.notes.append((text, self.y+25))
        self.y += space

    def row(self, ids, *, width=312, height=223, x=98, top=55, foot=89,
            names=None, pad=25, gutter=6):
        if self.mobile and len(ids) > 1:
            for j, i in enumerate(ids):
                self.row([i], width=width, height=height, x=x, top=top, foot=foot,
                         names=None if names is None else [names[j]], pad=pad, gutter=gutter)
            return
        pitch = self.width/len(ids)
        for col, i in enumerate(ids):
            ax = self.axes[i]
            letter, title = ax.header
            for artist in ax.header:
                artist.set_fontfamily(FACE)
                artist.set_weight("bold")
                artist.set_color("black")
                artist.set_alpha(1)
                artist.set_fontsize(HEAD)
                artist.set_va("baseline")
            letter.xy = (0, 1)
            letter.set_ha("left")
            letter.set_position((gutter-x, pad))
            title.xy = (.5, 1)
            title.set_ha("center")
            title.set_position((0, pad))
            title.set_text(heading(names[col] if names else title.get_text()))
            self.panels.append((ax, col*pitch+x, self.y+top, width, height))
        self.y += top+height+foot

    def scales(self, ids, *, span=325, top=8, space=105):
        if self.mobile and len(ids) > 1:
            for idx in ids:
                self.scales([idx], span=span, top=top, space=space)
            return
        pitch = self.width/len(ids)
        for col, idx in enumerate(ids):
            ax = self.bars[idx]
            ax.set_axes_locator(None)
            self.panels.append((ax, (col+.5)*pitch-span/2, self.y+top, span, 13))
        self.y += space+top

    def key(self, idx=0, *, pad=4, foot=12, band=None):
        if self.groups[idx]:
            l, room = keyset(self.fig, self.groups[idx], self.width)
            if band is not None:
                # Preserve the print grid across different font metrics. The
                # measured legend, including its padding, must still fit.
                if room > band:
                    raise ValueError(f"Plate {self.number} needs {room} pt for a {band} pt legend band")
                room = band
            self.legends.append((l, self.y+pad+room/2))
            self.y += room+pad+foot

    def pair_keys(self, ids):
        if self.mobile:
            raise ValueError("Place each single-column key below the corresponding panel")
        items = [keyset(self.fig, self.groups[i], COLUMN) for i in ids]
        h = max(v for _, v in items)
        for j, (lg, _) in enumerate(items):
            self.legends.append((lg, self.y+h/2, (j+.5)/len(items)))
        self.y += h+17

    def render(self):
        w, h = self.width, math.ceil(self.y)
        self.fig.set_size_inches(w/72, h/72)
        for ax, x, y, b, a in self.panels:
            ax.set_position([x/w, 1-(y+a)/h, b/w, a/h])
            # A fixed data aspect may shorten or lower the visible axes.
            # Anchor the panel letter in the gutter and the title over the data.
            if hasattr(ax, "header") and ax.get_aspect() != "auto":
                actual = ax.get_position()
                dx = actual.x0*w - x
                dy = (1-actual.y1)*h - y
                for i, artist in enumerate(ax.header):
                    tx, ty = artist.get_position()
                    artist.set_position((tx-dx if i == 0 else tx, ty+dy))
        for lg, y, *xf in self.legends:
            lg.set_bbox_to_anchor((xf[0] if xf else .5, 1-y/h))
        for line, y in self.notes:
            self.fig.text(.5, 1-y/h, line, ha="center", va="baseline",
                          fontsize=HEAD, fontfamily=FACE, weight="bold",
                          color="black")
        assert {a[0] for a in self.panels} == set(self.fig.axes), (self.number, len(self.panels), len(self.fig.axes))
        self.fig.canvas.draw()
        rdr = self.fig.canvas.get_renderer()
        for ax in self.axes:
            tag, title = (t.get_window_extent(rdr) for t in ax.header)
            assert abs((title.x0+title.x1-ax.bbox.x0-ax.bbox.x1)/2) < .2
            assert tag.x1+4*self.fig.dpi/72 < title.x0, (ax.header[1].get_text(), tag, title)
            assert abs(ax.header[0].get_position()[1]-ax.header[1].get_position()[1]) < .001
        return self.fig


def mesh_plate(fig, number, mobile):
    if number in (16, 17, 21):
        for ax in fig.axes:
            if hasattr(ax, "header"):
                ax.set_ylabel("")
    s = Sheet(fig, number, mobile)
    if number == 15:
        s.row([0, 1], width=331, height=165.5, x=79, foot=58)
        s.row([2, 3], width=331, height=165.5, x=79, foot=58)
        s.scales([0, 1])
    elif number in (16, 17, 21):
        context = {16: ["Schwarz", "Dirichlet–Neumann", "Robin–Robin"],
                   17: ["Left subdomain", "Right subdomain", "Reconstruction"],
                   21: ["FE–FE", "Direct FE–NO", "Guarded FE–NO"]}[number]
        for i, row in enumerate(context):
            ids = list(range(3*i, 3*i+3))
            names = ["Global FE", s.axes[ids[1]].header[1].get_text(), "Absolute error"]
            if number == 17:
                names = ["Sweep 1", "Sweep 4", "Sweep 24"]
            s.note(row, 34)
            width, start = (326, 72) if mobile else (218, 54)
            ratio = (34/32 if number == 17 and i < 2 else 2)
            s.row(ids, names=names, width=width, height=width/ratio,
                  x=start, pad=25, top=59, foot=56)
        s.scales([0] if number == 17 else [0, 1])
    elif number == 18:
        s.row([0, 1], width=336, height=168, x=69, foot=56)
        s.scales([0])
        s.row([2, 3])
        s.key()
    elif number == 19:
        s.row([0, 1])
        s.key()
    elif number in (20, 22):
        if mobile:
            for j in (0, 1):
                s.row([j])
                s.key(j+1)
        else:
            s.row([0, 1])
            s.pair_keys([1, 2])
        s.row([2, 3])
        s.key()
    else:
        raise ValueError(number)
    return s.render()
