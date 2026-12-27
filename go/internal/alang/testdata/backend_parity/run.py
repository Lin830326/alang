# 逐一執行產生的 Python，把結果寫成 JSON。
import importlib
import json
import sys

mods = [importlib.import_module(f"s{i}") for i in range(int(sys.argv[1]))]  # 沒有單元的規格也要能載入
out = []
with open("cases.json", encoding="utf-8") as f:
    units = json.load(f)
for unit in units:
    fn = getattr(mods[unit["spec"]], unit["fn"])
    out.append([fn(case) for case in unit["cases"]])
with open("out.json", "w", encoding="utf-8") as f:
    json.dump(out, f)
