# Experiments of 5 December 2026

Three short experiments, each tied to one precise statement that would have helped with the open problem of a 3 × 3 magic square of nine distinct squares. Each either refutes that statement by an explicit counterexample or shows how far it can go. A counterexample refutes the statement tested, not every argument of the same kind; each folder says what it does not show.

**Status.** Written by AI agents. None has an independent review of the whole report. In each folder a second reader, also an AI agent, recomputed part of the evidence in exact arithmetic with separate code; `SPOTCHECK.md` says exactly what was recomputed and what was not. For the depth floor that includes the counterexample family itself. For the other two it does not yet include the decisive step: the Gram model of merged rank four, and the failures of the size inequalities on rational six-square boards. Nothing here is peer reviewed, and nothing here decides the existence question.

| Folder | Statement tested | Outcome |
| --- | --- | --- |
| [depth-floor/](depth-floor/README.md) | On an axis whose three marks have rank two, the common pole depth is at least a positive multiple of the logarithm of the centre root; and a restricted common-divisor estimate | The floor is false on an explicit infinite family. The estimate is equivalent to the statement it was meant to prove, and its testable enlargements fail. |
| [coincident-classes/](coincident-classes/README.md) | When both steps have the same squarefree class, the pairings across the two axes exclude a merged rank of at most four | They do not: a Gram matrix of merged rank four satisfies every inequality of the method. An exact identity for the three aligned pairs holds. |
| [number-field-boards/](number-field-boards/README.md) | Some size inequality holds for every board over the rationals and fails for boards over number fields | None of the tested inequalities separates the rationals. Many boards exist over number fields, among them a nine-square board over a quartic field. |

Related experiments of the same series are published elsewhere: [content twists](../side-attack/content-twists/README.md) and [auxiliary forms on the cover](../side-attack/jets/README.md) in this repository; fibrations with orbifold base in [magic-square-curves-lean](https://github.com/i-kacba/magic-square-curves-lean/tree/main/surfaces/campana); gap marks for cubes in [semi-magic-cubes](https://github.com/i-kacba/semi-magic-cubes/tree/main/reviewed/gap-coupling).
