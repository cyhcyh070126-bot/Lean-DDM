"""Bind source links to a Git commit containing the actual checked source files."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
PIN = HERE / "source-revision.json"


def fingerprint(inputs):
    return hashlib.sha256(json.dumps(inputs, sort_keys=True).encode()).hexdigest()


def revision(inputs):
    pin = json.loads(PIN.read_bytes())
    assert re.fullmatch("[a-f0-9]{40}", pin["commit"])
    assert pin["source_sha256"] == fingerprint(inputs), "Commit the checked sources, then run refresh.py render"
    return pin["commit"]


def validate_tree(files, inputs):
    for name, digest in inputs.items():
        content = (HERE.parent / name).read_bytes()
        assert hashlib.sha256(content).hexdigest() == digest, name
        oid = hashlib.sha1(b"blob %d\0" % len(content) + content).hexdigest()
        assert files.get(name) == oid, f"Source missing or changed in pinned Git tree: {name}"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=HERE.parent).decode("utf8")


def check_commit(commit, inputs):
    entries = git("ls-tree", "-r", "-z", commit).split("\0")
    files = {name: meta.split()[2] for raw in entries if raw for meta, name in [raw.split("\t", 1)]}
    validate_tree(files, inputs)


def pin_head(inputs):
    # An archive can replay the stored pin. Only a real checkout can select a new one.
    if not (HERE.parent / ".git").exists():
        return revision(inputs)
    commit = git("rev-parse", "HEAD").strip()
    check_commit(commit, inputs)
    pin = dict(commit=commit, source_sha256=fingerprint(inputs))
    PIN.write_bytes((json.dumps(pin, indent=2) + "\n").encode())
    return revision(inputs)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    from build import build
    graph, manifest = build()
    rev = graph["revision"]
    # The Lean workflow uses a full checkout so a stale pin cannot hide behind
    # a valid-looking URL or a shallow clone without the referenced objects.
    subprocess.run(["git", "merge-base", "--is-ancestor", rev, "HEAD"], cwd=HERE.parent, check=True)
    check_commit(rev, manifest["source_inputs"])
    print("Verified", len(graph["snippets"]), "source locations at", rev)
