"""Verify the reaction chapter and export the union with the frozen animation edition."""
from collections import defaultdict, deque
from hashlib import sha256
import csv
import io
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CHAPTER = ROOT / "Supplements/Probes"
ATLAS = ROOT / "Supplements/Atlas"
HIGHLIGHTS = [
    "no_adaptive_gain",
    "condition_exact",
    "forecast_after",
    "Fits.observed_gain",
    "minimax_energy",
    "conditional_energy",
    "full_minimax",
    "network_trial",
    "certified_trial",
    "matched_trial",
    "Pair.endpoint_trap",
    "Pair.one_column",
    "compress_interval",
    "trace_interval",
    "sampled_lift",
    "center_step",
    "after_center",
    "center_run",
    "Pair.sharp_rate",
    "stopped_band",
    "stop_iff",
    "One.plane_lower",
    "One.one_query",
    "One.optimal_iff",
    "Game.Step.squares",
    "Game.Split.hidePair",
    "Game.adverse",
    "Game.adaptive_width",
    "Game.adaptive_energy",
    "Game.Momentum.contractions",
    "Game.Momentum.rotate",
    "Game.Momentum.solver",
    "Game.Momentum.implements",
]
TOPICS = {
    "ReactionForms": "Shorted forms",
    "ReactionData": "Feasible columns",
    "WorkRadius": "Mixed work",
    "ProbeGain": "Observed gain",
    "ProbePolicy": "Fixed schedules",
    "EnergyBalance": "Energy identity",
    "EnergyWitness": "Adverse completion",
    "EnergyMinimax": "Minimax trace",
    "MatrixBridge": "Spectral weight",
    "MatrixMinimax": "Schur bounds",
    "TrialEnergy": "Trial displacements",
    "LocalAssembly": "Nonmatching interfaces",
    "TrialBound": "Auxiliary solve",
    "CoupledExample": "Endpoint counterexample",
    "Compression": "Compression",
    "InverseForms": "Inverse order",
    "TraceInterval": "Interval lifting",
    "FullSchur": "Full stiffness",
    "Rate": "Residual estimate",
    "Contraction": "One reaction",
    "CenterRun": "Repeated measurements",
    "RateExample": "Equality family",
    "StoppingBand": "Stopping after a trial",
    "ProbePlane": "An unobserved direction",
    "HiddenPair": "Two compatible systems",
    "OneLower": "Adverse compliance",
    "OneQuery": "Optimal directions",
    "GameStep": "Sharp scalar recurrence",
    "GameSpace": "Unobserved subspace",
    "GameLift": "Lifting a smaller system",
    "GameTree": "Sequential queries",
    "GameSlack": "An unused direction",
    "GameLower": "Adaptive lower bound",
    "GameOptimal": "Minimax compliance width",
    "GameEnergy": "Minimax energy recovery",
    "MomentumScale": "Scaled interface operator",
    "MomentumIdentity": "Quadratic invariant",
    "MomentumRun": "A fixed reference system",
    "MomentumPlan": "Momentum from measured columns",
}


def read_csv(path):
    with path.open(encoding="utf8", newline="") as stream:
        return list(csv.DictReader(stream))


def sources():
    files = {p.stem: p.read_text(encoding="utf8") for p in CHAPTER.glob("*.lean")}
    assert files.keys() == TOPICS.keys(), sorted(files.keys() ^ TOPICS.keys())
    for name, code in files.items():
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b", code), name
        assert "set_option" not in code and "run_" not in code and "#eval" not in code
        deps = re.findall(r"^(?:public )?import (\S+)", code, re.M)
        assert deps and all(x in files or x.startswith(("DDM.", "Mathlib.")) for x in deps)
    return {name: files[name] for name in TOPICS}


def audit_commands():
    return "".join("\n#print axioms DDM.Probes." + name + "\n" for name in HIGHLIGHTS)


def csv_data(header, records):
    buf = io.StringIO(newline="")
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(header.split(","))
    writer.writerows(records)
    return buf.getvalue()


def check_file(path, data, write):
    if write:
        path.write_bytes(data.encode("utf8"))
    if path.read_text(encoding="utf8") != data:
        raise ValueError(f"{path.name} differs from the Lean export")


def compare(entries, out, write=False):
    """Full runs have already checked the 154-module edition with recheck_atlas.
    Focused runs compare the core against its pinned kernel export. No new
    module may import a module exclusive to the earlier supplementary edition.
    """
    by_id = {r["id"]: r for r in entries}
    assert len(entries) == len(by_id)
    core = json.loads((ROOT / "Verification/kernel.json").read_bytes())
    for row in core:
        assert all(row[k] == by_id[row["id"]][k] for k in
                   ("kind", "line", "module", "typeRefs", "bodyRefs", "axioms")), row["id"]
    old = {row["id"]: row for row in read_csv(ATLAS / "declarations.csv")}
    fresh = {k: v for k, v in by_id.items() if v["module"] in TOPICS}
    assert set(fresh).isdisjoint(old) and set(by_id) <= old.keys() | fresh.keys()
    assert {r["module"] for r in fresh.values()} == TOPICS.keys()
    for short in HIGHLIGHTS:
        row = fresh["DDM.Probes." + short]
        assert row["kind"] == "theorem" and row["line"]
    code = sources()
    locations = {r["module"]: r for r in read_csv(ATLAS / "locations.csv")}
    assert not locations.keys() & TOPICS.keys()
    decl = [list(r.values()) for r in old.values()]
    deps = [list(r.values()) for r in read_csv(ATLAS / "dependencies.csv")]
    extra, edges = [], []
    for k in sorted(fresh):
        r = fresh[k]
        name = r["module"]
        assert set(r["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
        assert r["kind"] != "axiom"
        a, b = set(r["typeRefs"]), set(r["bodyRefs"])
        # Never infer an edge from a source-level import or from prose.
        for src in sorted((a | b) & (old.keys() | fresh.keys())):
            assert src in by_id, src
            edges.append([src, k, int(src in a), int(src in b), int(src == k)])
        pos = r["line"] or ""
        if pos:
            assert 1 <= pos <= len(code[name].splitlines())
            line = code[name].splitlines()[pos - 1]
            if k.split(".")[-1] not in line:
                # Lean points generated eliminators at their parent declaration.
                parent, _, suffix = k.rpartition(".")
                allowed = {
                    "DDM.Probes.Game.Plan": ("GameTree", "inductive Plan ",
                        {"below", "brecOn", "casesOn", "ctorElim", "noConfusion", "rec", "recOn"}),
                    "DDM.Probes.Game.Plan.ask": ("GameTree", "| ask ", {"elim", "noConfusion"}),
                    "DDM.Probes.Game.Plan.done": ("GameTree", "| done ", {"elim"}),
                    "DDM.Probes.Game.Split": ("GameSpace", "structure Split ",
                        {"casesOn", "mk", "rec", "recOn"}),
                }
                assert parent in allowed and r["kind"] in {"definition", "constructor", "recursor"}, k
                mod, prefix, generated = allowed[parent]
                assert mod == name and line.strip().startswith(prefix) and suffix in generated, k
        ax = " ".join(r["axioms"])
        decl.append([k, name, r["kind"], pos, ax])
        extra.append([k, name, r["kind"], pos, ax, " ".join(r["type"].split())])
    edge_keys = "prerequisite,user,in_type,in_body,self_reference"
    node_keys = "id,module,kind,module_line,axioms"
    spot_keys = "module,source,offset,source_sha256"
    files = [[m, f"Supplements/Probes/{m}.lean", 0, sha256(code[m].encode()).hexdigest()]
             for m in sorted(TOPICS)]
    check_file(CHAPTER / "sources.csv", csv_data(spot_keys, files), write)
    check_file(CHAPTER / "claims.csv", csv_data(node_keys + ",lean_type", extra), write)
    check_file(CHAPTER / "edges.csv", csv_data(edge_keys, edges), write)
    for name, keys, records in [
            ("locations", spot_keys, [list(r.values()) for r in locations.values()] + files),
            ("declarations", node_keys, decl), ("dependencies", edge_keys, deps + edges)]:
        (out / (name + ".csv")).write_bytes(csv_data(keys, records).encode())
    modules = {r[0]: r[1] for r in decl}
    body = defaultdict(set)
    for a, b, _, used, _ in deps + edges:
        if a != b and int(used):
            body[b].add(a)
    counts = {
        "new_modules": len(TOPICS), "new_declarations": len(extra),
        "new_located_theorems": sum(r[2] == "theorem" and bool(r[3]) for r in extra),
        "new_dependencies": sum(a != b for a, b, *_ in edges),
        "new_self_references": sum(a == b for a, b, *_ in edges),
        "outside_to_new": sum(a in old for a, *_ in edges),
        "total_modules": len(set(modules.values())), "total_declarations": len(decl),
        "total_located_theorems": sum(r[2] == "theorem" and bool(r[3]) for r in decl),
        "total_dependencies": sum(a != b for a, b, *_ in deps + edges),
    }
    check_file(CHAPTER / "counts.json", json.dumps(counts, indent=2) + "\n", write)
    print("Reaction chapter", counts)
    print("Combined graph in", out)

    guide = [
        "# Proof paths for the reaction measurements", "",
        "[Chapter](README.md) · [Statements and axiom lists](claims.csv) · [Direct references](edges.csv)", "",
        "Each step below is present in the elaborated body of the next declaration. "
        "The first item is the prerequisite. The last is the result. "
        "These are selected shortest paths. The verifier tests every displayed step and keeps "
        "generated helpers in the export. Type-only references remain in the edge table.", ""]
    origin = {k: (r["source"], int(r["offset"])) for k, r in locations.items()}
    origin.update({m: (src, offset) for m, src, offset, _ in files})
    line = {k: pos for k, m, kind, pos, _ in decl}

    def link(k):
        assert line[k], k
        src, offset = origin[modules[k]]
        location = "../../" + src + ("?plain=1" if src.endswith(".md") else "")
        return f"[`{k.removeprefix('DDM.Probes.')}`]({location}#L{int(line[k]) + offset})"

    selection = {
        "Game.Momentum.implements": ["Game.Momentum.output", "Game.Momentum.make_scale",
                                     "Game.Momentum.contractions", "Game.Momentum.rotate",
                                     "Game.Momentum.init_track", "Game.Momentum.cost_init"],
        "Game.adaptive_width": ["Game.simulated", "Game.Step.squares", "Game.Split.lift",
                                "Game.enough", "Game.first_step", "Game.later_step", "center_step"],
        "Game.adaptive_energy": ["Game.lower_strategy", "Game.between", "Game.upper_recovery",
                                 "Game.Split.unused", "minimax_energy"],
        "One.optimal_iff": ["One.hidden", "One.exact_separation", "center_step", "Pair.saturate"],
        "One.one_query": ["One.plane_solution", "after_center"],
        "full_minimax": ["DDM.Schur.condensation", "DDM.Schur.minimum", "DDM.SharpDN.extrema",
                         "project", "energy_identity", "extremizer"],
        "conditional_energy": ["condition_exact", "energy_identity"],
        "no_adaptive_gain": ["work_extremes", "worst_mono"],
        "network_trial": ["work_extremes", "paired_cauchy"],
        "matched_trial": ["extremizer"],
        "stop_iff": ["posterior", "compliance_order"],
        "center_run": ["rate_scalar", "paired_cauchy", "energy_identity"],
        "Pair.sharp_rate": ["Pair.nested", "Pair.cuts", "Pair.saturate"],
    }
    for end, starts in selection.items():
        last = "DDM.Probes." + end
        guide.extend(["## " + TOPICS[modules[last]] + " · " + end, ""])
        back = {last: None}
        queue = deque([last])
        while queue:
            k = queue.popleft()
            for parent in sorted(body[k]):
                if parent not in back:
                    back[parent] = k
                    queue.append(parent)
        for start in starts:
            k = start if start.startswith("DDM.") else "DDM.Probes." + start
            chain = []
            while k is not None:
                chain.append(link(k))
                k = back[k]
            guide.append("- " + " → ".join(chain))
        guide.append("")
    check_file(CHAPTER / "Paths.md", "\n".join(guide), write)
