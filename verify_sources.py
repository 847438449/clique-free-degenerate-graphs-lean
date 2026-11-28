#!/usr/bin/env python3
"""Check preserved source hashes and build records; this is not a Lean build."""
from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parent
manifest = json.loads((root / "verification/source_manifest.json").read_text())
result = json.loads((root / "verification/build_results.json").read_text())
assert result["complete"] is True
assert result["fresh_local_imports"] is True
assert result["planned_module_count"] == 46
assert len(manifest) == len(result["modules"]) == 46
records = {row["module"]: row for row in result["modules"]}
sources = {p.stem for p in root.glob("*.lean") if p.name != "lakefile.lean"}
assert sources == set(records) == set(manifest)
for module, entry in manifest.items():
    source = root / (module + ".lean")
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    row = records[module]
    assert digest == entry["sha256"] == row["sha256"], module
    assert row["exit_code"] == 0, module
    assert row["sorryAx_in_output"] is False, module
print("All 46 source hashes match the preserved successful build records.")
print("No Lean compiler was run by this integrity check.")
