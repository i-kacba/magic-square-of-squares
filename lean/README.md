# Lean formalization

`MagicSquareOfSquares` is the entry point for the order-three magic square
of distinct positive squares. It includes the centered and primitive reductions,
the offset and hourglass formulations, the smallest-root bound, and the
literature controls. The existence question remains open.
[Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/MagicSquares.lean)

## Build

From the repository root with [Elan](https://github.com/leanprover/elan) installed,
use the checked-in toolchain and Lake manifest. The cache step fetches prebuilt
Mathlib artifacts and makes the first build substantially faster.

```sh
lake exe cache get
lake build
```

The project uses Lean `v4.33.1`, Formal Conjectures at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474`. The manifest also locks
the remaining transitive dependencies.

To inspect the trusted axioms of a declaration, save the following as
`Example.lean` and run `lake env lean Example.lean`.

```lean
import MagicSquareOfSquares

#print axioms MagicSquareCenter.official_iff_centered
#print axioms MagicSquareCenter.official_iff_offsets
#print axioms MagicSquareCenter.official_implies_hourglass
```

The research modules live under [MagicSquareResearch](MagicSquareResearch/).
To check one module with its dependencies, name it explicitly.

```sh
lake build +MagicSquareResearch.ResidueBranches
```

`lake build MagicSquareResearch` schedules the entire collection. Some modules
replay substantial finite certificates during proof checking, so start with
the default target or the modules relevant to your question.

## Source inventory and checking

The collection contains 1,375 of the 1,378 workshop Lean files, including
supporting definitions, finite certificates, and proved research. File names
are preserved under the `MagicSquareResearch` module prefix. Internal imports
and four lookups of private declarations use that prefix. Display-only
evaluation commands were removed from two included modules. The mathematical
statements are unchanged.

- `Edge01AbelCantorProbe.lean` was an unsuccessful tactic probe.
- `ThreePrimeCubedContentAxisRows.lean` and
  `ThreePrimeCubedContentCornerRows.lean` were standalone evaluation tables.
  The corresponding certificate definitions and proofs are included.

The import inventory resolves to the retained collection or the pinned
dependencies. A source scan found no local admitted proofs or custom axiom
declarations. The open proposition from Formal Conjectures is used by type
in the checked reductions.

A fresh build of the public entry point and a separate import check passed
with local caches for the pinned dependencies. This rebuilt `Center`,
`Offsets`, `Hourglass`, `LiteratureControls`, `Primitive` and
`SmallestRootNorm`. Separate Lake checks passed for `Weighted`,
`JarlskogCells`, `ResidueBranches`, `AxisRankLatticeSeven`,
`AxisRankLatticeTriangle` and `ThreePrimeDoubleInteriorFourSquares` and
their dependencies. These builds covered 17 research modules plus the entry
point. The audited declarations used only `propext`, `Classical.choice`
and `Quot.sound`.

Each retained file had a workshop build artifact. Five source files newer than
their workshop artifacts were rechecked as individual modules against cached
workshop imports. These were `Edge01MordellWeilIdentities`,
`Edge01MordellWeilReduced`, `Edge01MordellWeilTranslation`,
`EdgeJ01GammaFormula` and `WitnessCoupledSeedConics`. Their reported axioms
also matched the standard set above. Verification of the reorganized
collection was limited to the selected Lake builds and the import inventory.

[Third-party attribution](THIRD_PARTY_NOTICE.md)
