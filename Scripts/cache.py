"""Download only the required Mathlib dependency closure."""
from pathlib import Path
import re
import subprocess

from recheck_atlas import extract, table
import probes

# Include Lean embedded in the companions. The core alone misses imports
# needed by the polynomial and harmonic-extension chapters.
sources = [extract(row) for row in table("locations.csv")]
sources.extend(probes.sources().values())
# Standalone proofs import analysis and probability modules beyond the core.
sources.extend(p.read_text(encoding="utf-8")
               for p in (Path(__file__).resolve().parents[1] / "References").rglob("*.lean"))
imports = sorted({name for src in sources
                  for name in re.findall(r"^(?:public )?import (Mathlib[\w.]+)", src, re.M)})
assert imports
print("Lake cache roots:", *imports, flush=True)
subprocess.run(["lake", "exe", "cache", "get", *imports], check=True)
