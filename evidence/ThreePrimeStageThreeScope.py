"""Match the new layout keys against the pinned replay and assigned exclusions."""
import hashlib
import json
import re
from pathlib import Path


def source(stem):
    path = Path(stem + ".lean")
    data = path.read_bytes()
    print(hashlib.sha256(data).hexdigest(), path)
    return data.decode()


labels = r'"(I[02]:0000/[01*]{4}/[01*]{4})"'


def pairs(text):
    return {int(key): name for key, name in re.findall(
        r'\((\d+),\s*' + labels + r'\)', text)}


main = pairs(source("ThreePrimeStageThree"))
catalogue = pairs(source("ThreePrimeResidualAuditCensus"))
assert len(catalogue) == 134
keys = {name: key for key, name in catalogue.items()}
assert len(keys) == 134

# These are precisely the explicit filters on the preceding numerical
# ledger, along with the earlier special 2483 descent in AuditReduction.
combined = {2483}
combined_filter = ""
for stem in ("ThreePrimeLedgerCombined", "ThreePrimeResidualAuditStageOneReduction"):
    text = source(stem)
    filt = "\n".join(re.findall(
        r'^def (?:remaining\w*|outstanding) : List Certificate :=[ \t]*([^\n]*(?:\n  [^\n]*)*)',
        text, re.M))
    if stem.endswith("Combined"):
        combined_filter = filt
    combined.update(map(int, re.findall(r't\.key != (\d+)', filt)))
    assert ("lowerAlignedKeys" if stem.endswith("Combined") else "directStageOneKeys") in filt
lower = re.search(r'def lowerAlignedKeys[^=]*= \[([^\]]+)\]',
                  source("ThreePrimeAlignedCorner")).group(1)
combined.update(map(int, lower.split(",")))
for role in ("EEE", "CCC", "ECC"):
    combined.update(pairs(source("ThreePrimeResidualAuditStageOne" + role)))

content = source("ThreePrimeContentCensusRows")
content = {int(key): name for key, name in re.findall(r'⟨(\d+),\s*' + labels, content)}
second = pairs(source("ThreePrimeStageTwo"))
full_row = pairs(source("ThreePrimeResidualAuditStageOneFullRowKeys"))
if "fullRowStageOneKeys" in combined_filter:
    combined.update(full_row)
if "StageTwo.stageTwo" in combined_filter:
    combined.update(second)
if "ContentCensus.directKeys" in combined_filter:
    combined.update(content)

path = Path("logs/ThreePrimeResidualAudit.log")
data = path.read_bytes()
print(hashlib.sha256(data).hexdigest(), path)
records = [json.loads(line[4:]) for line in data.decode().splitlines() if line.startswith("ROW ")]
assert len(records) == 134
third = {keys[r["class"]]: r for r in records if r["stage"] == 3}
assert len(third) == 10
assigned = dict(combined=set(combined), content=set(content), stage_two=set(second), full_row=set(full_row))
for label, allocated in assigned.items():
    print(label, "stage-three overlap", sorted(set(third) & allocated))
    assert not set(main) & allocated
assert set(main) == set(third).difference(*assigned.values())
for key, name in sorted(main.items()):
    assert name == third[key]["class"] == catalogue[key]
    p_row = [-2]*4
    p_row[int(name[1])] = -1
    lower_rows = [[{"0": -1, "1": 1, "*": 0}[char] for char in w] for w in name.split("/")[1:]]
    assert [p_row, *lower_rows] == third[key]["matrix"]
    print(key, name)
print("matched all five new stage-three keys and their signed matrices")

