"""Census of the remaining first-stage signatures."""
import json
import re
import sys
from pathlib import Path


def source(stem):
    return Path(stem + ".lean").read_text()


def named_rows(stem):
    return {int(key): name for key, name in re.findall(
        r'[⟨(](\d+),\s*"(I[02]:0000/[01*]{4}/[01*]{4})"', source(stem))}


def list_keys(stem, name):
    text = re.search(r'def ' + name + r'[^=\n]*=\s*\[([^]]*)\]', source(stem))[1]
    return set(map(int,re.findall(r'\d+',text)))


catalogue = named_rows("ThreePrimeResidualAuditCensus")
assert len(catalogue) == 134
keys = {name: key for key, name in catalogue.items()}
ledger = set(map(int,re.findall(r'\bentry (\d+) !\[',source("ThreePrimeResidualAuditCone"))))
base = {389,471,2155} | list_keys("ThreePrimeAlignedCorner","lowerAlignedKeys")
for suffix in ("EEE","CCC","ECC","FullRowKeys"):
    base.update(named_rows("ThreePrimeResidualAuditStageOne"+suffix))
second = set(named_rows("ThreePrimeStageTwo"))
content = set(named_rows("ThreePrimeContentCensusRows"))
uncovered = ledger - base - second - content
assert len(ledger) == 117 and len(ledger-base-second) == 50 and len(uncovered) == 35
records = [json.loads(line[4:]) for line in Path("logs/ThreePrimeResidualAudit.log").read_text().splitlines()
           if line.startswith("ROW ")]
assert len(records) == 134 and {r["class"] for r in records} == set(keys)
by_stage = {stage: [keys[x["class"]] for x in records if x["stage"] == stage]
            for stage in range(10)}
assert len(by_stage[1]) == 58
for stage in (0,1,4):
    print("stage",stage,"all",len(by_stage[stage]),"uncovered",sorted(set(by_stage[stage]) & uncovered))
assert not set(by_stage[0]) & uncovered
assert len(set(by_stage[1]) & uncovered) == 17
first_stage = set(by_stage[1]) & uncovered
assert named_rows("ThreePrimeRemainingFirst") == {key: catalogue[key] for key in first_stage}
for row in records:
    key = keys[row["class"]]
    if row["stage"] == 1 and key in uncovered:
        first = [-2]*4
        first[int(row["class"][1])] = -1
        lower = [[{"0": -1,"1": 1,"*": 0}[char] for char in word] for word in row["class"].split("/")[1:]]
        assert row["matrix"] == [first,*lower]
        print(key,row["class"],row["certificate"])

    if "--edge-plans" in sys.argv and row["stage"] == 1 and key in uncovered:
        matrix = row["matrix"]
        label = row["class"]
        for axis in (1, 2):
            if axis == 1 and key not in (212, 224, 226, 228, 230, 804):
                continue
            order = (0, 3-axis, axis)
            words = label.split("/")
            swapped = "/".join(words[i] for i in order)
            a, b, edge = (matrix[i] for i in order)
            assert all(v != 0 for v in edge[:2]) and 0 in edge[2:]
            flips = [v == 1 for v in edge[:2]]
            factors = []
            for block, signs in ((2, a), (1, b)):
                x, y = [-v if flip else v for v, flip in zip(signs, flips)]
                factors.append((block+min(x,y), block-max(x,y), abs(x-y), x>=y))
            (u,v,m,sa), (l,k,n,sb) = factors
            actual = [-m, 4, -n] if axis == 1 else [-m, -n, 4]
            edge_name = "E_q(" if axis == 1 else "E_r("
            assert any(term[0].startswith(edge_name) and term[2] == actual
                       for term in row["certificate"]["terms"])
            print("EDGE",json.dumps([key,axis,label,swapped,
                                      [u,v,l,k,m,n,sa,sb,*flips]]))

