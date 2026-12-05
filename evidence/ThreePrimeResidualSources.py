"""Read the pinned residual table and the public MagicNumbers document manifest."""

import hashlib
import itertools
import json
import re
import subprocess

SCHWARZ = "d35c18fd28ed6606e3d0c26c833c2fc2f8c73491"
MAGIC_NUMBERS = "28f3de3f5c1cd0535d1f7dc3dd9f71e7dae8a0d5"
BUNDLE_SHA = "85087011c024dfab85425c968b1ee9397da1bd88204a325ec5d6f17e2ddc4184"


def fetch(url):
    return subprocess.check_output(["curl", "-fsSL", "--max-time", "50", url])


def has_paired_phase(columns):
    for a, b, c, d in itertools.permutations(columns):
        for u, v, w in itertools.product((-1, 1), repeat=3):
            if all(4*(a[i] + u*b[i]) == 3*(v*c[i] + w*d[i]) for i in range(3)):
                return True
    return False


def triple_powers(columns):
    return sorted({k for k in (2, 3, 4)
                   for a, b, c in itertools.permutations(columns, 3)
                   for u, v in itertools.product((-1, 1), repeat=2)
                   if all(a[i] + u*b[i] == k*v*c[i] for i in range(3))})


base = f"https://raw.githubusercontent.com/uwe-schwarz/magic-squares-of-squares/{SCHWARZ}/research/"
table = fetch(base + "coupled-p2qr-scan/class_table.h")
rows = re.findall(r'\{"(I[02]:[^"]+)", "([CEF]{3})", (true|false), (\{\{[^\n]+?\}\})\}', table.decode())
assert len(rows) == 134
remaining = [row for row in rows if row[2] == "false"]
assert len(remaining) == 16
print("Schwarz", SCHWARZ, "class_table.h SHA-256", hashlib.sha256(table).hexdigest())
print("Classification", len(rows), "residual", len(remaining))
print("Matrix, role, signed 4:3 relation, signed triple powers, common exceptional pair")
for label, role, _, array in remaining:
    matrix = json.loads(array.replace("{", "[").replace("}", "]"))
    columns = list(zip(*matrix))
    paired = has_paired_phase(columns)
    triples = triple_powers(columns)
    common = any(abs(x) == 1 and y == z == 0 for x, y, z in columns)
    assert paired == (role in {"CFF", "EFF"})
    assert bool(triples) == (role == "EEE")
    assert common == (label == "I2:0000/01*0/01*1")
    print(label, role, paired, triples, common)

url = "https://labs.ofertiber.com/magic-square/research-data.json"
bundle = fetch(url)
digest = hashlib.sha256(bundle).hexdigest()
data = json.loads(bundle)
assert digest == BUNDLE_SHA and data["revision"] == MAGIC_NUMBERS
print("MagicNumbers", data["revision"], data["generatedAt"], "bundle SHA-256", digest)
wanted = {
    "three-prime-20260909/audit/STATUS.md",
    "three-prime-20260909/phase-obstruction/PROOF.md",
    "three-prime-20260909/paired-phase/THEOREM.md",
    "three-prime-20260909/README.md",
    "valuation-complement-20260909/THEOREM.md",
    "structural-advance-20260910/UPPER_HALF_THEOREM.md",
}
found = {doc["path"].removeprefix("research/"): doc["sourceSHA256"]
         for doc in data["documents"] if doc["path"].removeprefix("research/") in wanted}
assert found.keys() == wanted
for path, sha in sorted(found.items()):
    print(sha, path)

