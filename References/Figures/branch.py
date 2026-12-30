"""Draw a selection of direct proof-body edges. Locations follow check_paths.load()."""
import argparse
import sys
from pathlib import Path
from xml.etree import ElementTree as ET

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check_paths import load

# Short, unique Lean names, coordinates in points from the top left and reading labels.
LAYOUT = (
    ("row", 103, 31, "Row inequality", "common"),
    ("maximum", 323, 31, "Weighted maximum", "common"),
    ("rows", 544, 31, "Patch equations", "common"),
    ("estimate", 103, 115, "Local estimate", "common"),
    ("shrink", 323, 115, "Patch contraction", "common"),
    ("unique", 544, 115, "Unique local solve", "common"),
    ("visits", 103, 199, "Ordered visits", "sweep"),
    ("additive", 323, 199, "Additive estimate", "sweep"),
    ("exact_patch", 544, 199, "Exact correction", "common"),
    ("multiplicative", 103, 283, "Successive estimate", "sweep"),
    ("limit", 323, 283, "Geometric decay", "sweep"),
    ("successive_limit", 103, 367, "Successive limit", "sweep"),
    ("parallel_limit", 323, 367, "Additive limit", "sweep"),
    ("full", 544, 446, "Both exact iterations converge", "result"),
    ("scaling", 544, 367, "Positive weights", "common"),
    ("split", 544, 283, "Comparison rows", "common"),
    ("stationary", 755, 115, "Stationary mode", "edge"),
    ("obstruction", 755, 199, "Failure at equality", "edge"),
    ("sharp", 755, 283, "Two-site witness", "edge"),
)
# Only actual one-edge references are drawn. Skipped proofs are not contracted.
LINKS = (
    ("row","estimate"), ("estimate","shrink"), ("maximum","shrink"),
    ("rows","unique"), ("shrink","unique"), ("unique","exact_patch"),
    ("shrink","visits"), ("visits","multiplicative"), ("multiplicative","successive_limit"),
    ("shrink","additive"), ("additive","parallel_limit"), ("limit","parallel_limit"),
    ("limit","successive_limit"), ("successive_limit","full"), ("parallel_limit","full"),
    ("unique","stationary"), ("stationary","obstruction"), ("obstruction","sharp"),
    ("split","scaling"), ("scaling","full"), ("exact_patch","full"),
)
CUT_LAYOUT = (
    ("step_left", 91, 26, "Left update", "common"),
    ("step_right", 259, 26, "Right update", "common"),
    ("pair_left", 91, 116, "Left, step two", "common"),
    ("pair_right", 259, 116, "Right, step two", "common"),
    ("gain_upper", 91, 206, "Upper bound", "common"),
    ("gain_lower", 259, 206, "Attaining input", "common"),
    ("exact_gain", 175, 301, "Exact two-step norm", "common"),
    ("right_dominates", 436, 26, "Right dominates", "sweep"),
    ("left_dominates", 600, 26, "Left dominates", "sweep"),
    ("before", 436, 116, "Strict decrease", "sweep"),
    ("after", 600, 116, "Strict increase", "sweep"),
    ("strict_outside", 518, 301, "Exclude other cuts", "sweep"),
    ("admissible", 775, 26, "Crossing in range", "edge"),
    ("neighbors", 775, 206, "Two candidates", "edge"),
    ("minimizers", 259, 436, "All minimizers, including ties", "result"),
    ("optimal", 600, 436, "Minimum over all legal cuts", "result"),
)
CUT_LINKS = (
    ("step_left","pair_left"), ("step_right","pair_left"),
    ("step_left","pair_right"), ("step_right","pair_right"),
    ("pair_left","gain_upper"), ("pair_right","gain_upper"),
    ("pair_left","gain_lower"), ("pair_right","gain_lower"),
    ("gain_upper","exact_gain"), ("gain_lower","exact_gain"),
    ("right_dominates","before"), ("left_dominates","after"),
    ("before","strict_outside"), ("after","strict_outside"),
    ("admissible","neighbors"), ("admissible","strict_outside"),
    ("neighbors","optimal"), ("exact_gain","optimal"),
    ("exact_gain","minimizers"), ("strict_outside","optimal"),
    ("strict_outside","minimizers"),
)
COLORS = {"common":"#164972","sweep":"#006e6a","result":"#164972","edge":"#b5440d"}
W,H = 864,492


def select(layout, links, stem):
    theorems, edges = load()
    weighted = {k.split(".")[1]:k for k,r in theorems.items()
                if r["guide"].endswith("/WeightedSchwarz.md")}
    assert len(weighted)==25
    assert len(layout)==len({r[0] for r in layout})
    assert len(links)==len(set(links))
    pool = weighted if stem=="weighted_proof" else {
        k.split(".")[1]:k for k in theorems if k.startswith("OptimalCut.")}
    selected = {k:pool[k] for k,*_ in layout}
    for a,b in links:
        assert (selected[a],selected[b]) in edges, (a,b)
    return selected


def check(layout=LAYOUT, links=LINKS, stem="weighted_proof"):
    names=select(layout,links,stem)
    root=ET.parse(HERE/(stem+".svg")).getroot()
    groups = {g.get("id"):g for g in root.findall(".//{*}g") if g.get("id")}
    def slug(n):
        return names[n].replace(".","-")
    identifiers = {"proof-"+slug(a)+"--"+slug(b) for a,b in links}
    assert identifiers == {g for g in groups if g.startswith("proof-")}
    assert {"node-"+slug(a) for a in names} == {g for g in groups if g.startswith("node-")}
    assert not root.findall(".//{*}image")
    assert not root.findall(".//{*}text")
    import pdfplumber
    with pdfplumber.open(HERE/(stem+".pdf")) as f:
        assert len(f.pages)==1 and not f.pages[0].images
        page=f.pages[0]
        assert abs(page.width-W)<.01 and abs(page.height-H)<.01
        assert all(c["fontname"].split("+")[-1] in
                   ["TimesNewRomanPSMT","TimesNewRomanPS-BoldMT"] for c in page.chars)
        assert min(c["size"] for c in page.chars) >= 18.2
        assert all(0<=c["x0"]<=c["x1"]<=W and 0<=c["top"]<=c["bottom"]<=H for c in page.chars)
        labels=page.extract_text()
        for _,_,_,label,_ in layout:
            assert label in labels, label
    print("Verified",len(layout),"theorem markers and",len(links),"direct references")

def draw(preview, layout=LAYOUT, links=LINKS, stem="weighted_proof"):
    from plots import configure, plt
    from matplotlib.patches import FancyArrowPatch
    from matplotlib.path import Path as Curve
    configure()
    names=select(layout,links,stem)
    fig=plt.figure(figsize=(W/72,H/72))
    ax=fig.add_axes([0,0,1,1],xlim=(0,W),ylim=(H,0))
    ax.axis("off")
    pos={k:(x,y) for k,x,y,*_ in layout}
    tint={k:COLORS[c] for k,_,_,_,c in layout}
    for a,b in links:
        x,y=pos[a]
        t,u=pos[b]
        if (a,b)==("admissible","strict_outside"):
            pts=[(x-5,y+30),(688,174),(t+27,u-5)]
        elif (a,b)==("exact_gain","optimal"):
            pts=[(x+33,y+31),(t-21,u-6)]
        elif (a,b)==("strict_outside","optimal"):
            pts=[(x+14,y+31),(t-3,u-8)]
        elif stem=="cut_proof" and x!=t:
            sign=1 if t>x else -1
            pts=[(x+sign*13,y+32),(t-sign*10,u-6)]
        elif y==u:
            pts=[(x+7,y),(t-9,u)]
        elif (a,b)==("exact_patch","full"):
            pts=[(x+8,y),(644,199),(644,404),(t+10,u-5)]
        elif (a,b)==("additive","parallel_limit"):
            pts=[(x+8,y),(423,199),(423,325),(t+10,u-5)]
        elif a=="successive_limit":
            pts=[(x,y+31),(x,u),(t-10,u)]
        elif a=="parallel_limit":
            pts=[(x,y+31),(t-18,u-5)]
        elif t!=x:
            pts=[(x-17,y+30),(t+11,u-3)]
        else:
            pts=[(x,y+31),(x,u-9)]
        arrow=FancyArrowPatch(path=Curve(pts),lw=1.13,arrowstyle="-|>",mutation_scale=10,
                              color=tint[a] if b=="full" else tint[b],alpha=.8,
                              zorder=1,clip_on=False)
        arrow.set_gid("proof-"+names[a].replace(".","-")+"--"+names[b].replace(".","-"))
        ax.add_patch(arrow)
    for a,x,y,label,c in layout:
        heavy=a in ("shrink","unique","full","sharp","successive_limit","parallel_limit",
                    "exact_gain","strict_outside","optimal","minimizers")
        marker=ax.scatter([x],[y],s=80 if heavy else 43,color=tint[a],
                          edgecolor="white",linewidth=.7,zorder=3)
        marker.set_gid("node-"+names[a].replace(".","-"))
        ax.text(x,y+17,label,va="center",ha="center",weight="bold" if heavy else "normal",
                fontsize=19 if heavy else 18.25,color=tint[a] if heavy else "black")
    fig.canvas.draw()
    labels=[t.get_window_extent().padded(2.5) for t in ax.texts]
    for i,box in enumerate(labels):
        assert not any(box.overlaps(b) for b in labels[i+1:]), ax.texts[i].get_text()
        for arrow in ax.patches:
            line=arrow.get_path().transformed(arrow.get_transform())
            # CLOSEPOLY can have a dummy coordinate (0,0). Test rendered segments.
            for polygon in line.to_polygons(closed_only=False):
                for u,v in zip(polygon,polygon[1:]):
                    assert not Curve([u,v]).intersects_bbox(box,filled=False), (
                        arrow.get_gid(),ax.texts[i].get_text())
    fig.savefig(HERE/(stem+".svg"), metadata={"Date":None})
    svg=HERE/(stem+".svg")
    svg.write_bytes(svg.read_bytes().replace(b"\r\n",b"\n"))
    fig.savefig(HERE/(stem+".pdf"), metadata={"CreationDate":None,"ModDate":None,
                                                     "Title":"Weighted Schwarz proof dependencies" if stem=="weighted_proof" else "Two-step norm and optimal cut"})
    if preview:
        fig.savefig(preview/(stem+".png"),dpi=100)
    plt.close(fig)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--render",action="store_true")
    p.add_argument("--preview",type=Path)
    args=p.parse_args()
    if args.render:
        draw(args.preview)
        draw(args.preview,CUT_LAYOUT,CUT_LINKS,'cut_proof')
    else:
        if not __debug__:
            raise SystemExit("Run with Python assertions")
        check()
        check(CUT_LAYOUT,CUT_LINKS,'cut_proof')
