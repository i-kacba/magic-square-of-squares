"""Apply the signed-character obstruction to the squarefree rank-three census."""

from ast import literal_eval
from collections import Counter
from pathlib import Path


def main():
    source = Path("logs/CenterBoundedDepthRelationCensus.log")
    prefix = "nonzero_separated ("
    vectors = []
    for line in source.read_text().splitlines():
        if line.startswith(prefix):
            vector, _basis = line.removeprefix("nonzero_separated ").split(" basis ", 1)
            vectors.append(literal_eval(vector))

    assert len(vectors) == len(set(vectors)) == 536
    removed = sorted(vector for vector in vectors if max(map(abs, vector)) <= 1)
    histogram = Counter(sum(entry != 0 for entry in vector) for vector in removed)
    assert histogram == {3: 16, 4: 8}
    print("projective candidates", len(vectors))
    for support, count in sorted(histogram.items()):
        print("removed with support", support, count)
    print("removed", len(removed))
    print("surviving", len(vectors) - len(removed))
    for vector in removed:
        print("excluded", vector)


if __name__ == "__main__":
    main()
