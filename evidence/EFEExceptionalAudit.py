#!/usr/bin/env python3
"""Read the pinned Schwarz table and derive both normalized signed rows."""

import hashlib
import json
import re
from urllib.request import urlopen


PIN = "d35c18fd28ed6606e3d0c26c833c2fc2f8c73491"
SOURCE = (
    "https://raw.githubusercontent.com/uwe-schwarz/magic-squares-of-squares/"
    f"{PIN}/research/coupled-p2qr-scan/class_table.h"
)
TABLE_SHA256 = "4383ad6c37b9a1e195a23b947f442220ddb2b0d8c8112d1364b7d91f3112af7c"
EXPECTED = {
    # Monomial coordinates are (sign, power of U, power of X, power of Y).
    # None denotes an offset vanishing in the chosen component.
    "I2:0000/0011/01*0": (
        [(1, 0, 0, 0), (1, 0, 0, 4), None, (1, 0, 4, 0)],
        [(1, 0, 0, 0), (-1, 8, 4, 0), None, (1, 0, 4, 0)],
    ),
    "I2:0000/0011/010*": (
        [(1, 0, 0, 0), (1, 0, 0, 4), None, (1, 0, 4, 2)],
        [(1, 0, 0, 0), (-1, 8, 4, 0), (1, 2, 4, 0), None],
    ),
    "I2:0000/0101/00*1": (
        [(1, 0, 0, 0), (1, 0, 4, 0), None, (1, 0, 4, 4)],
        [(1, 0, 0, 0), (1, 0, 4, 0), None, (-1, 8, 0, 0)],
    ),
    "I2:0000/0101/01*0": (
        [(1, 0, 0, 0), (1, 0, 4, 4), None, (1, 0, 4, 0)],
        [(1, 0, 0, 0), (-1, 8, 0, 0), None, (1, 0, 4, 0)],
    ),
}


def after_reduction(weights, killed):
    columns = []
    for column in zip(*weights):
        surviving = []
        for sign in (1, -1):
            # A signed term in f(w_j)^2-f(conj(w_j))^2.
            degrees = [
                (2 * (k + sign * weight), 2 * (k - sign * weight))
                for k, weight in zip((2, 1, 1), column)
            ]
            if degrees[killed][0] == 0:
                surviving.append((sign, degrees))
            else:
                assert degrees[killed][0] >= 2
        assert len(surviving) <= 1
        columns.append(surviving[0] if surviving else None)

    assert columns[0] and columns[0][0] == 1
    base = columns[0][1]
    result = []
    for term in columns:
        if term is None:
            result.append(None)
            continue
        sign, degrees = term
        assert degrees[killed] == base[killed]
        assert all(sum(a) == sum(b) for a, b in zip(degrees, base))
        result.append((sign, *(a[0] - b[0] for a, b in zip(degrees, base))))
    return result


def display(row):
    return "(" + ", ".join(
        "0" if term is None else (
            ("-" if term[0] < 0 else "")
            + ("".join(f"{letter}^{power}" for letter, power in zip("UXY", term[1:]) if power) or "1")
        )
        for term in row
    ) + ")"


with urlopen(SOURCE, timeout=15) as response:
    raw = response.read()
print(f"Schwarz {PIN}")
digest = hashlib.sha256(raw).hexdigest()
assert digest == TABLE_SHA256
print(f"class_table.h SHA-256 {digest}")
rows = re.findall(r'\{"(I[02]:[^"]+)", "([CEF]{3})", (true|false), (\{\{[^\n]+?\}\})\}', raw.decode())
assert len(rows) == 134
assert sum(flag == "false" for _, _, flag, _ in rows) == 16
selected = {name: data for name, role, flag, data in rows if role == "EFE" and flag == "false"}
assert tuple(selected) == tuple(EXPECTED)
for name, data in selected.items():
    matrix = json.loads(data.replace("{", "[").replace("}", "]"))
    pair = tuple(after_reduction(matrix, index) for index in (0, 2))
    assert pair == EXPECTED[name], (name, pair)
    print(f"{name} {matrix}")
    print(f"  p {display(pair[0])}   r {display(pair[1])}")

