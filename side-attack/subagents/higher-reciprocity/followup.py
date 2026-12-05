"""Check every earlier candidate on the extended population passing both gates."""

import argparse
import json

import numpy as np

from mine import factor_all, scan_row
from modular import report
from population import square_root


def main(path, previous, output):
    with open(path) as source:
        boards = [json.loads(line) for line in source]
    factor = factor_all(boards)
    with open(previous) as source:
        old = json.load(source)["reports"]["norm_and_corner"]
    survived = []
    f_rows, r_rows = [], []
    for board in boards:
        if any(p % 8 not in (1, 7) for t in board["t"] for p, _ in factor[t]):
            continue
        forced, raw, norm_gate, corner_gate = scan_row(board, factor)
        assert norm_gate and corner_gate
        board["roots"] = [square_root(t) for t in board["t"]]
        f_names, r_names = list(forced), list(raw)
        f_rows.append(list(forced.values()))
        r_rows.append(list(raw.values()))
        survived.append(board)
    f_matrix, r_matrix = np.array(f_rows, dtype=np.uint8), np.array(r_rows, dtype=np.uint8)
    assert sum(r["e"] <= 400000 for r in survived) == old["forced"]["rows"]
    q_indices = [i for i, name in enumerate(r_names) if name.startswith("Q:")]
    results = {}
    for label, names, matrix, m in (("forced", f_names, f_matrix, 8),
                                     ("joint", f_names + r_names, np.hstack((f_matrix, r_matrix)), 8),
                                     ("raw_quartic", [r_names[i] for i in q_indices], r_matrix[:, q_indices] // 2, 4)):
        data = report(matrix, names, m)
        indices = {n: i for i, n in enumerate(names)}
        old_candidates = []
        for candidate in old[label]["nontrivial_constants"]:
            predicted = candidate["exponent"]
            products = sum(coefficient * matrix[:, indices[n]] for n, coefficient in candidate["product"].items()) % m
            witness = next((i for i, value in enumerate(products) if value != predicted), None)
            example = survived[witness] if witness is not None else None
            value = int(products[witness]) if witness is not None else None
            assert example is None or example["e"] > 400000
            old_candidates.append(dict(candidate, counterexample=example, actual_exponent=value))
        results[label] = dict(data, old_candidates=old_candidates)
    with open(output, "w") as dest:
        json.dump(dict(corner_rows=len(boards), has_six=sum(any(r is not None for r in b["roots"]) for b in survived),
                       rows=survived, reports=results), dest, indent=2)
        dest.write("\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", default="corner-followup.jsonl")
    parser.add_argument("--previous", default="kernels.json")
    parser.add_argument("--output", default="followup.json")
    args = parser.parse_args()
    main(args.data, args.previous, args.output)
