# Computational evidence

These are the scripts, outputs, witness searches and Lean kernel logs of the campaign workshop in its final state of 3 December 2026. They accompany the [research notes](../notes/README.md). AI agents produced them during the attack. They are not refereed, and some records document attempts that failed or were later superseded. The [paper](../paper/Manuscript.pdf) is the authoritative statement of results. Nothing here settles the existence question.

- The top level holds the Python, PARI/GP (`.gp`), Singular (`.sing`) and C++ sources, their outputs (`.log`, `.txt`, `.tsv`, `.json`) and SHA-256 manifests (`.sha256`, `*SHA256.txt`). Run a script from this directory, since most expect their companions next to them. The note of the same name describes each computation.
- [logs/](logs/) holds Lean compiler transcripts with their axiom audits, longer computational outputs, computer-algebra results (`.cas`) and JSONL tables. A transcript describes the source revision it was produced from; some record unsuccessful attempts.
- [witness/](witness/README.md) holds the witness searches, which were stopped, with their scope and results.
- The Lean sources are in [lean/MagicSquareResearch/](../lean/MagicSquareResearch/). The workshop imported them without the `MagicSquareResearch.` prefix, so file names in logs and manifests refer to those modules. [Edge01AbelCantorProbe.lean](Edge01AbelCantorProbe.lean) is a six-line probe that is not part of the library or the Lake build; its [log](logs/Edge01AbelCantorProbe.log) records that `decide` failed.
- `RarityModel.py` and `FourEdgeMeanGraph.cpp` are published in the [research supplement](../research/README.md).

In the public copies, absolute paths are replaced by repository-relative paths and host names by neutral descriptions. Log lines that only recorded the workshop's job runner (lease, heartbeat and remote-shell lines) are removed. The manifests give digests of the original workshop files, so an edited log may no longer match its recorded digest. Transcript and message identifiers in `RarityCalibrationReview.txt` are replaced by placeholders.

Not included: the job-runner scripts (`bin/`), platform state (`control.json` and the `*.control.ok` copies of it), the Left to Solve platform instructions (`agent.txt`, `join.txt`), bytecode caches, and the drafts `ThreePrimeCubedContentAxisRows.lean` and `ThreePrimeCubedContentCornerRows.lean`, whose rows are replayed by the `ThreePrimeCubedContentReplay*` modules in the library. No file was left out for size.
