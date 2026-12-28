#!/usr/bin/env bash
# From any directory, run bash /path/to/SwartzGQ/verify.sh
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean Audit.lean | tee "$log"
python3 - "$log" <<'PY'
from pathlib import Path
import re, sys
out = Path(sys.argv[1]).read_text()
asked = re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(), re.M)
allowed = {"propext","Classical.choice","Quot.sound"}
for name in asked:
    m = re.search(r"'" + re.escape(name) + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", out)
    if not m:
        raise SystemExit("Missing axiom report for " + name)
    deps = {a.strip() for a in (m[1] or "").split(",") if a.strip()}
    if deps - allowed:
        raise SystemExit("Unexpected dependencies for " + name + " " + str(deps - allowed))
print(f"Verified the axiom reports for {len(asked)} declarations.")
PY
