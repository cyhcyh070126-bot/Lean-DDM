"""Download only the required Mathlib dependency closure."""
from pathlib import Path
import re
import subprocess

imports = sorted({name for path in Path("DDM").glob("*.lean")
                  for name in re.findall(r"^(?:public )?import (Mathlib[\w.]+)",
                                         path.read_text(encoding="utf-8"), re.M)})
assert imports
print("Lake cache roots:", *imports, flush=True)
subprocess.run(["lake", "exe", "cache", "get", *imports], check=True)
