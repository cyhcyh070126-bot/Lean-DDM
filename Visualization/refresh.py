"""Regenerate every graph view after a verified Lean export, or check a release."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

from build import HERE, build, sha, sources, table
from source_revision import pin_head

ROOT = HERE.parent
LOCK = HERE / "render-lock.json"
LIST = HERE / "SHA256SUMS"
FILMS = (
    "single export 2160 20", "dendrite export 1440 36", "fibers export 2560 36",
    "pair webp 1120", "stacked webp 800", "pair gif 960", "pair export 2560 18",
    "loop gif 980", "paper export 1960 30", "portrait export 1080 30",
    "landscape export 1600 30", "detail export 1920 36", "travel export 1920 36",
    "dark-cinema export 1920 40", "dark-portrait export 1120 18", "dark-cinema gif 832",
)
RENDERERS = """build.py single.py foundations.py tree.js pair.js single.js volume.js
viewer.html.in single.html.in scene_math.py scene_math.json hero.cjs rotation.cjs svg_motion.py vector.cjs poster.cjs
poster_pdf.py network_sheet.py render.cjs sweeps.py""".split()
STILLS = ["proof-graph" + suffix for suffix in
          (".pdf", ".svg", ".png", ".avif", "-mobile.avif", "-mobile.svg", "-mobile.png",
           "-motion.svg", "-motion-mobile.svg")]


def run(*args, cwd=HERE):
    print("+", *args, flush=True)
    subprocess.run(args, cwd=cwd, check=True)


def outputs():
    files = [p.relative_to(HERE).as_posix() for p in (HERE / "media").iterdir()
             if p.suffix in (".mp4", ".gif", ".webp")]
    assert len(files) == 22, "Review the list of films and loops"
    return sorted(files + ["explorer.html", "proof-graph.html", "schwarz.svg", "schwarz-mobile.svg"])


def source_key():
    data = {name: sha(HERE / name) for name in RENDERERS + ["manifest.json"]}
    return hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()


def record(key):
    assert key == source_key(), "Graph inputs changed during rendering"
    return {"graph_and_renderers": key, "media_list": sha(LIST),
            "posters": {name: sha(ROOT / "docs/figures" / name) for name in STILLS}}


def check():
    saved = json.loads(LOCK.read_bytes())
    assert saved == record(source_key()), "Stale graph or media. Run python Visualization/refresh.py render"
    rows = [row.split() for row in LIST.read_text().splitlines()]
    assert sorted(name for _, name in rows) == outputs()
    for digest, name in rows:
        assert sha(HERE / name) == digest, name


def verify_book():
    # CI needs no PDF package to notice a stale printed plate or a changed book.
    rows = (HERE / "plates.txt").read_text(encoding="utf8").splitlines()
    plates = [line.split("|") for line in rows if line and not line.startswith("#")]
    counts = json.loads((HERE / "manifest.json").read_bytes())["counts"]
    caption = next(row[2] for row in plates if row[0] == "docs/figures/proof-graph.png")
    for field, label in (("nodes", "modules"), ("snippets", "source locations")):
        assert f"{counts[field]:,} {label}" in caption, f"Stale graph caption for {label}"
    paths = {row[0] for row in plates} | {row[4].split("@")[0] for row in plates if len(row) > 4 and row[4]}
    digest = hashlib.sha256((HERE / "plates.txt").read_bytes().replace(b"\r\n", b"\n"))
    for path in sorted(paths):
        data = (ROOT / path).read_bytes()
        digest.update(data.replace(b"\r\n", b"\n") if path.endswith(".svg") else data)
    book = (ROOT / "docs/FigureBook.pdf").read_bytes()
    assert digest.hexdigest().encode() in book, "The figure book does not match the plate sources"


def render():
    py = sys.executable
    pin_head(sources({r["module"]: r for r in table("locations.csv")}))
    run(py, "scene_math.py", "--write")
    run(py, "build.py")
    run(py, "single.py")
    run(py, "../Verification/Scripts/foundations.py", "--write")
    run(py, "check_sources.py")
    key = source_key()
    for job in ("poster", "rotation", "vector", "audit-3d", "audit-single",
                "check_export", "test", "test-single"):
        run("node", job + ".cjs")
    run(py, "poster_pdf.py")
    run(py, "check_pdf.py")
    for args in FILMS:
        run("node", "render.cjs", *args.split())
    run("node", "hero.cjs")
    run(py, "sweeps.py")
    assert build()[1] == json.loads((HERE / "manifest.json").read_bytes())
    assert source_key() == key
    LIST.write_bytes("".join(f"{sha(HERE / name)}  {name}\n" for name in outputs()).encode())
    run(py, "verify.py")
    LOCK.write_bytes((json.dumps(record(key), indent=2) + "\n").encode())
    check()
    print("Commit the reviewed source figures locally. Run the book step with that commit before pushing.")


def book(revision):
    check()
    if not re.fullmatch("[0-9a-f]{40}", revision):
        raise SystemExit("Pass the full commit ID of the source figures")
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()
    assert git("rev-parse", revision + "^{commit}") == revision
    from figure_book import inventory
    plates, _ = inventory()
    names = {r.path for r in plates} | {r.study.split("#")[0] for r in plates}
    names.update(r.master.split("@")[0] for r in plates if r.master)
    names.update({"Visualization/plates.txt", "Visualization/render-lock.json"})
    run("git", "diff", "--exit-code", "--quiet", revision, "--", *sorted(names), cwd=ROOT)
    assert names <= set(git("ls-tree", "-r", "--name-only", revision).splitlines())
    script = HERE / "figure_book.py"
    src, n = re.subn('^REV = "[0-9a-f]{40}"$', f'REV = "{revision}"',
                     script.read_text(encoding="utf8"), flags=re.M)
    assert n == 1
    script.write_bytes(src.encode())
    run(sys.executable, "Visualization/figure_book.py", "--write", cwd=ROOT)
    run(sys.executable, "Verification/Scripts/check_readme.py", cwd=ROOT)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    commands.add_parser("render")
    commands.add_parser("check")
    commands.add_parser("book").add_argument("revision")
    args = parser.parse_args()
    if args.mode == "render":
        render()
    elif args.mode == "book":
        book(args.revision)
    else:
        assert build()[1] == json.loads((HERE / "manifest.json").read_bytes())
        check()
        verify_book()
        print("The released graph, media, source manifests and book agree.")
