"""Render the MIT layout using DDM imports and named kernel declarations."""
import sys
from pathlib import Path
import json
from collections import defaultdict

sys.path.insert(0, str(Path("Verification/Scripts/ThirdParty/LAMM").resolve()))
from source import extract
from vertical import render

# Coordinates are authored. Edges and leaves are computed.
rows = {
    "DDM.Threshold": ("Prescribed angles", 153, 815),
    "DDM.Obstruction": ("Failed split", 195, 940),
    "DDM.Planes": ("Slow pair", 440, 605),
    "DDM.Slow": ("Slow orbits", 486, 874),
    "DDM.MetricExample": ("Norm comparison", 516, 321),
    "DDM.SharpDN": ("Matrix relaxation", 424, 446),
    "DDM.Contrast": ("Uncertain contrast", 858, 1223),
    "DDM.XZ": ("XZ identity", 591, 880),
    "DDM.Cyclic": ("Cyclic projections", 368, 836),
    "DDM.ClosedSum": ("Closed sums", 302, 1000),
    "DDM.LocalLimit": ("Local limits", 215, 455),
    "DDM.Samples": ("Grid aliasing", 926, 863),
    "DDM": ("Lean library", 555, 165),
    "DDM.Coupling": ("FEM + operator", 624, 370),
    "DDM.Sensitivity": ("Jacobian stability", 682, 228),
    "DDM.Assembly": ("Trace assembly", 301, 245),
    "DDM.Refresh": ("Cached increments", 456, 214),
    "DDM.MatrixEnergy": ("Energy safeguard", 423, 337),
    "DDM.Many": ("Finite subspaces", 755, 410),
    "DDM.Interface": ("Dirichlet-Neumann", 346, 470),
    "DDM.Pair": ("Two-component test", 830, 535),
    "DDM.Stable": ("Stable splitting", 315, 595),
    "DDM.Modes": ("Robin & modal bounds", 685, 646),
    "DDM.Multisecant": ("Multisecant IQN", 504, 740),
    "DDM.Acceleration": ("Aitken & secant", 812, 830),
    "DDM.Schur": ("Schur complement", 261, 922),
    "DDM.Vector": ("Vector perturbations", 704, 995),
    "DDM.Interior": ("Holomorphic limits", 75, 540),
    "DDM.Edge": ("Single edge", 218, 635),
    "DDM.Boundary": ("Corner data", 80, 854),
    "DDM.Dirichlet": ("Dirichlet problem", 330, 350),
    "DDM.Rectangle": ("Rectangle convergence", 498, 505),
    "DDM.Stopping": ("Stopping test", 561, 630),
    "DDM.Thin": ("Thin overlap", 727, 795),
    "DDM.Budget": ("Uniform criterion", 1002, 490),
    "DDM.Layers": ("Two materials", 1080, 1241),
    "DDM.VonNeumann": ("Alternating projections", 210, 1194),
    "DDM.Projection": ("Galerkin & projection", 405, 1065),
    "DDM.Guard": ("Residual safeguard", 910, 1120),
    "DDM.Robust": ("Sharp slope bound", 622, 1185),
    "DDM.Bar": ("Two subdomains", 346, 1292),
    "DDM.Error": ("Inexact iterations", 550, 1415),
    "DDM.Alternating": ("Schwarz 1870", 73, 170),
    "DDM.Strips": ("Overlapping strips", 142, 388),
    "DDM.Maximum": ("Maximum principle", 69, 698),
    "DDM.Robin": ("Robin transmission", 1071, 318),
    "DDM.Parallel": ("Parallel Schwarz", 934, 693),
    "DDM.Schwarz": ("Alternating Schwarz", 148, 1076),
    "DDM.Poisson": ("Classical Poisson", 116, 1370),
    "DDM.Conventions": ("Relaxation weights", 225, 771),
    "DDM.Dual": ("Dual flux iteration", 1088, 977),
    "DDM.Transmission": ("Neumann correction", 888, 1345),
}
D, _, _ = extract(Path.cwd())
K = json.loads(Path("Verification/kernel.json").read_text(encoding="utf-8"))
decl = defaultdict(list)
for entry in K:
    if entry["line"]:
        decl[entry["module"]].append(entry["id"])
assert set(decl) | {"DDM"} == set(rows)
report = render(D, decl, "DDM", "DDM.Error", "dendrite-strong", "prism",
                Path("Visualization/Website/atlas.svg"), custom={k:v[0] for k,v in rows.items()},
                positions={k:v[1:] for k,v in rows.items()})
assert report["label_count"] == len(rows)
sys.path.insert(0, str(Path("Visualization").resolve()))
from network_sheet import publish
publish(Path("Visualization/Website/atlas.svg").read_bytes(), True)
print(report["canvas"], report["label_count"], report["assertions"])
