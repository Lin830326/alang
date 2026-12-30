# Run generated Python modules one by one and write results as JSON.
import importlib
import json
import sys

mods = [importlib.import_module(f"s{i}") for i in range(int(sys.argv[1]))]  # Specs without units must still load
out = []
with open("cases.json", encoding="utf-8") as f:
    units = json.load(f)
for unit in units:
    fn = getattr(mods[unit["spec"]], unit["fn"])
    out.append([fn(case) for case in unit["cases"]])
with open("out.json", "w", encoding="utf-8") as f:
    json.dump(out, f)
