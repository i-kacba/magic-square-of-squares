"""Replay the level-two coupled events used by the five remaining stage-five rows."""
import json
from itertools import product
from pathlib import Path

wanted = {"I0:0000/0011/01*0", "I2:0000/0110/*000", "I2:0000/*001/011*",
          "I2:0000/0101/000*", "I2:0000/0101/010*"}
blocks = (2, 1, 1)
bases = "pqr"
raw = Path("logs/ThreePrimeResidualAudit.log").read_text()
count = 0
for line in raw.splitlines():
    if not line.startswith("ROW "):
        continue
    row = json.loads(line[4:])
    name, matrix = row["class"], row["matrix"]
    if name not in wanted:
        continue
    assert row["stage"] == 5
    count += 1
    terms = [t[0] for t in row["certificate"]["terms"] if t[0].startswith(("A2_", "S2_"))]
    print(name, "required comparisons", sorted(set(terms)))
    found = set()
    for omitted in range(4):
        columns = [j for j in range(4) if j != omitted]
        coefficients = [2 if omitted < 2 else 1, 1, 1]
        for tail in product((False, True), repeat=2):
            flips = (False,) + tail
            values = [[(-1 if flip else 1)*vs[j] for flip, j in zip(flips, columns)]
                      for vs in matrix]
            for a in range(3):
                if len(set(values[a])) != 1 or abs(values[a][0]) != blocks[a]:
                    continue
                for b in range(3):
                    if b == a:
                        continue
                    exceptions = [i for i in range(3) if abs(values[b][i]) < blocks[b]]
                    if len(exceptions) != 1:
                        continue
                    exception = exceptions[0]
                    pair = [i for i in range(3) if i != exception]
                    i, j = pair
                    if values[b][i] != values[b][j]:
                        continue
                    c = 3-a-b
                    if abs(values[c][i]-values[c][j]) != 1:
                        continue
                    family = "S" if 2 in (coefficients[i], coefficients[j]) else "A"
                    label = f"{family}2_{bases[b]}_{bases[c]}"
                    if label not in terms:
                        continue
                    found.add(label)
                    print(label, "omit", omitted, "flips", flips, "aligned", bases[a],
                          "divisor", bases[b], "exception", columns[exception],
                          "pair", (columns[i], columns[j]), "oriented", values)
    assert set(terms) == found
assert count == len(wanted)

