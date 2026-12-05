"""Reproduce the thirty-record ledger and its pinned stage-five intersection."""
import hashlib
import json
import re
from pathlib import Path


def source(stem):
    p = Path(stem + ".lean")
    data = p.read_bytes()
    print(hashlib.sha256(data).hexdigest(), p)
    return data.decode()


def pairs(text):
    return {int(k): n for k, n in re.findall(
        r'\((\d+),\s*"(I[02]:0000/[01*]{4}/[01*]{4})"\)', text)}


catalogue = pairs(source("ThreePrimeResidualAuditCensus"))
by_name = {v: k for k, v in catalogue.items()}
assert len(catalogue) == len(by_name) == 134

combined = source("ThreePrimeLedgerCombined")
first = source("ThreePrimeResidualAuditStageOneReduction")
filters = "\n".join(re.findall(
    r'^def (?:remaining\w*|outstanding) : List Certificate :=[ \t]*([^\n]*(?:\n  [^\n]*)*)',
    combined + "\n" + first, re.M))
previous = set(map(int, re.findall(r't\.key != (\d+)', filters)))
assert {"remainingStageOne", "remainingStageTwo", "remainingCensus"} <= set(
    re.findall(r'^def (remaining\w*) :', combined, re.M))
assert "directStageOneKeys" in filters
for role in ("EEE", "CCC", "ECC"):
    previous.update(pairs(source("ThreePrimeResidualAuditStageOne" + role)))
assert "lowerAlignedKeys" in filters
lower = re.search(r'def lowerAlignedKeys[^=]*= \[([^\]]+)\]',
                  source("ThreePrimeAlignedCorner")).group(1)
previous.update(map(int, lower.split(",")))
for token, stem in [
    ("fullRowStageOneKeys", "ThreePrimeResidualAuditStageOneFullRowKeys"),
    ("StageTwo.stageTwo", "ThreePrimeStageTwo"),
    ("StageThree.stageThreeKeys", "ThreePrimeStageThree"),
]:
    assert token in filters
    previous.update(pairs(source(stem)))
assert "ContentCensus.directKeys" in filters
previous.update(int(k) for k in re.findall(
    r'⟨(\d+),\s*"I[02]:0000/[01*]{4}/[01*]{4}"', source("ThreePrimeContentCensusRows")))

certificates = set(map(int, re.findall(r'^  entry (\d+)\b', source("ThreePrimeResidualAuditCone"), re.M)))
assert len(certificates) == 117
remaining = certificates - previous
assert len(remaining) == 30
print("remaining", sorted(remaining))
replay = Path("logs/ThreePrimeResidualAudit.log").read_bytes()
print(hashlib.sha256(replay).hexdigest(), "logs/ThreePrimeResidualAudit.log")
rows = [json.loads(l[4:]) for l in replay.decode().splitlines() if l.startswith("ROW ")]
assert len(rows) == 134
stage = {by_name[r["class"]]: r for r in rows if r["stage"] == 5}
assert len(stage) == 6
intersect = set(stage) & remaining
print("intersection", sorted(intersect))
for k in sorted(intersect):
    print(k, stage[k]["role"], stage[k]["class"])
print("EFE intersection", sorted(k for k in intersect if stage[k]["role"] == "EFE"))
print("non-EFE intersection", sorted(k for k in intersect if stage[k]["role"] != "EFE"))

