"""Optional mpmath reconstruction of root.json from the saved integer starting point."""

import sys
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "validated-maxima"))
from discover import discover

data = json.loads((HERE / "root.json").read_bytes())
r = data["rows"][0]
fresh = discover({"n": 15, "integer_points": r["discovery_integer_points"]}, r["discovery_seed"])
if fresh != r:
    raise ArithmeticError("regenerated row differs")
print("Reconstructed the full root certificate from the integer seed.")
