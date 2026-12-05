"""Compare the physical stage-two theorem's exact domain with the replay."""
import json
import re
from pathlib import Path

ledger = Path("logs/ThreePrimeResidualAudit.log").read_text().splitlines()
replay = [json.loads(line[4:]) for line in ledger if line.startswith("ROW ")]
assert len(replay) == 134
assert len({row["class"] for row in replay}) == len(replay)
expected = {row["class"]: row["matrix"] for row in replay if row["stage"] == 2}
assert len(expected) == 27
source = Path("ThreePrimeStageTwo.lean").read_text()
catalogue = dict((label, int(key)) for key, label in re.findall(
    r'\((\d+),"(I[02]:0000/[01*]{4}/[01*]{4})"\)', source))
source = Path("ThreePrimeResidualAuditCensus.lean").read_text()
reference = dict((label, int(key)) for key, label in re.findall(
    r'\((\d+),"(I[02]:0000/[01*]{4}/[01*]{4})"\)', source))
assert set(catalogue) == set(expected)
assert len(set(catalogue.values())) == 27
for label, key in sorted(catalogue.items(), key=lambda row: row[1]):
    assert reference[label] == key
    first = [-2]*4
    first[int(label[1])] = -1
    matrix = [first, *[[{"0": -1, "1": 1, "*": 0}[w] for w in row]
                       for row in label.split("/")[1:]]]
    assert matrix == expected[label]
    print(key, label)
print("matched 27 distinct stage-two keys, names and matrices against the replay")

