"""Replay the source indices and scope of the final two stage-four rows."""

import hashlib
import json
import re
from pathlib import Path

from ThreePrimeResidualAudit import PIN, fetch

SOURCES = {
    "prime-support/three-block-p2qr.md": "5e3797254a17d8e315c290cda31702081c880a13d6f4bdafa82c672c073990a4",
    "prime-support/p2qr_monomial_filter.py": "20fde7dccf1125e345519369a4d10888a7b6c3b54b8a2bc158009c69847cf190",
}
ROWS = {
    225: ("I0:0000/0101/00*1", 1, (0, 2, 1)),
    229: ("I0:0000/0110/00*1", 0, (0, 2, 1)),
}
ALL_STAGE_FOUR = [61, 225, 229, 351, 475, 717, 849, 1988, 2316]


def named_pairs(path):
    return {int(k): label for k, label in re.findall(
        r'\((\d+),\s*"(I[02]:0000/[01*]{4}/[01*]{4})"\)', Path(path).read_text())}


def signed_rows(label):
    first = [-2] * 4
    first[int(label[1])] = -1
    lower = [list(map({"0": -1, "1": 1, "*": 0}.__getitem__, row)) for row in label.split("/")[1:]]
    return [first, *lower]


def edge_content(matrix):
    # Schwarz (6), orient both corners toward the r row.
    g = matrix[2]
    return tuple(2*k - abs(g[0]*row[0] - g[1]*row[1])
                 for k, row in zip((2, 1, 1), matrix, strict=True))


def retained_content(matrix, omit):
    # Schwarz (21)-(23), keep the retained columns in their original order.
    retained = [j for j in range(4) if j != omit]
    oriented = [[row[j]*e for j, e in zip(retained, (1, 1, -1), strict=True)] for row in matrix]
    minima = [(min(k+j for j in row), min(k-j for j in row))
              for k, row in zip((2, 1, 1), oriented, strict=True)]
    return retained, minima, tuple(max(x) for x in minima)


def main():
    print("Schwarz revision", PIN)
    documents = {}
    for path, digest in SOURCES.items():
        data = fetch(path)
        got = hashlib.sha256(data).hexdigest()
        assert got == digest, (path, got)
        documents[path] = data.decode()
        print(got, path)
    doc = documents["prime-support/three-block-p2qr.md"]
    code = documents["prime-support/p2qr_monomial_filter.py"]
    assert 'column_signs = (1,) + tail' in code
    assert 'max(plus, minus) - 2 * exponent' in code

    catalogue = named_pairs("ThreePrimeResidualAuditCensus.lean")
    key_of = {label: k for k, label in catalogue.items()}
    path = Path("logs/ThreePrimeResidualAudit.log")
    data = path.read_bytes()
    print(hashlib.sha256(data).hexdigest(), path)
    records = [json.loads(row[4:]) for row in data.decode().splitlines() if row.startswith("ROW ")]
    stage_four = {key_of[r["class"]]: r for r in records if r["stage"] == 4}
    assert sorted(stage_four) == ALL_STAGE_FOUR
    assert named_pairs("ThreePrimeStageFour.lean") == {k: row[0] for k, row in ROWS.items()}
    for key, (label, omit, expected) in ROWS.items():
        item = stage_four[key]
        matrix = signed_rows(label)
        assert item["class"] == label and item["matrix"] == matrix
        assert item["role"] == "CFE"
        assert edge_content(matrix) == (3, 0, 2)
        assert matrix[2][2] == 0
        assert [row[:2] for row in matrix] == [[-1, -2], [-1, 1], [-1, -1]]
        retained, minima, content = retained_content(matrix, omit)
        assert content == expected
        assert minima[1] == ((2, 0) if omit == 0 else (0, 2))
        assert minima[2] == (0, 1)
        assert f'| `{label}` | `4C_p+E_r(3,0,2)+3H{omit}_(++-)` | `p^3<64` |' in doc
        cert = item["certificate"]
        assert cert["terms"] == [
            ["C_p", 4, [4, -1, -1], [1, 0, 0, 0, 0, 0]],
            ["E_r(3, 0, 2)", 1, [-1, -2, 4], [2, 0, 0, 0, 0, 0]],
            [f"H{omit}_++-", 3, [-4, 2, 0], [2, 0, 0, 0, 0, 0]],
        ]
        assert cert["twice_output"] == [6, 0, 0] and cert["twice_constant"] == [12, 0, 0, 0, 0, 0]
        print(key, label, matrix, "delete", omit, "retain", retained,
              "signs", (1, 1, -1), "minima of word exponents", minima)
    print("Pinned stage-four keys", ALL_STAGE_FOUR)


if __name__ == "__main__":
    main()
