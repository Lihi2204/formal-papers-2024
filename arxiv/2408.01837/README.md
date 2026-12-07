# Formalization of *The Penults of Tak* (`arXiv:2408.01837v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **The Penults of Tak: Adventures in impartial, normal-play, positional games** (`arXiv:2408.01837v1`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with every declaration strictly isolated inside `namespace Papers.arxiv_2408_01837`.

## Source & Attribution

- **Title**: *The Penults of Tak: Adventures in impartial, normal-play, positional games*
- **Author(s)**: Boris Alexeev, Paul Ellis, Michael Richter, Thotsaporn Aek Thanatipanonda
- **Copyright**: Copyright © 2024 Boris Alexeev, Paul Ellis, Michael Richter, Thotsaporn Aek Thanatipanonda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.01837 (`arXiv:2408.01837v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Open conjectures**: The paper's three stated conjectures are formalized as named `Prop` predicates rather than asserted unconditionally:
  - `takIntermediatePenultConjecture` (Section 3 intermediate penult sizes $[M_n, n^2 - 4(n - 2) - 2]$ for $n \ge 6$),
  - `takMinPenultQuadraticConjecture` (Section 3 quadratic lower bound $L(n) \ge n^2 / 3 + a n + b$),
  - `takOddFirstPlayerWinConjecture` (Section 4 first-player win for odd $n > 5$ in Impartial Tak).
- **Computational & informal remarks**: Section 3 (`Subsection Computation`) reports external Maple exhaustive-search counts ($59$ nonisometric $4 \times 4$ penults, $3629$ nonisometric $5 \times 5$ penults, uniqueness of the $10$-token $5 \times 5$ penult, and $L(4) = 6$, $L(6) = 16$). All explicit board constructions from Figures 1–8 (`tak3x3Diag`, `tak3x3Knight`, `tak4x4Ex6`–`tak4x4Ex8`, `tak5x5Min10`, `takVariableDiamond`, `takLSnakeA`, `takLSnakeB`, `takSnake`) and all numbered propositions and corollaries (`takMinPenult_five_le`, `takMaxPenult_eq`, `takMinPenult_le_of_six_le`, `takMinPenult_lower_bound`) are proved in Lean, while the external Maple exhaustive counts themselves are outside the formalized theorem claims. Section 5 brief remarks mentioning Quarto and misère Notakto have no theorem claims in the source paper.

## Module Map

| Module | Contents & Source Coverage |
|:--- |:--- |
| [Papers/arxiv_2408_01837.lean](Papers/arxiv_2408_01837/) | Root module exporting the full formalization |
| [Penult.lean](Papers/arxiv_2408_01837/Penult.lean) | Section 1: `IsUlt`, `IsPenult`, Smith remoteness/height characterizations, 2-ply penult reachability, `positionalDigraph`, `dualPositionalDigraph`, parity outcome theorems |
| [GridGames.lean](Papers/arxiv_2408_01837/GridGames.lean) | Sections 1–4: `ticDigraph`, `dualTicDigraph`, `takDigraph`, $L(n)$ (`takMinPenult`), $U(n)$ (`takMaxPenult`), grid dihedral symmetries |
| [ImpartialTic.lean](Papers/arxiv_2408_01837/ImpartialTic.lean) | Section 2: complete penult token-count classification for Impartial Tic and Dual Tic ($n = 2, 3, 4, \ge 5$), families $\mathcal{A}_n, \mathcal{B}_n, \mathcal{C}_n, \mathcal{D}_{n,9}\text{--}\mathcal{D}_{n,13}$ |
| [TakSmall.lean](Papers/arxiv_2408_01837/TakSmall.lean) | Sections 1 & 3: general bound $U(n) \le n^2 - 2n$, $2 \times 2$ uniqueness, $3 \times 3$ $D_4$ classification (`tak3x3Diag`, `tak3x3Knight`), $4 \times 4$ examples (`tak4x4Ex6`–`tak4x4Ex8`), minimal $5 \times 5$ witness `tak5x5Min10` ($L(5) \le 10$) |
| [TakUpper.lean](Papers/arxiv_2408_01837/TakUpper.lean) | Section 3: Variable Diamond and L-snake penults covering $[n^2 - 4(n - 2) - 2, n^2 - 2n]$ (`4 ≤ n`) and $U(n) = n^2 - 2n$ (`2 ≤ n`) |
| [TakLower.lean](Papers/arxiv_2408_01837/TakLower.lean) | Section 3: Cross, Thick Cross, Weighted Cross (`fig:cross diagram`), and lower bounds $\frac{7}{26}(n - 4)^2$ and $\frac{7}{26}(n - 8)^2$ on $L(n)$ for $n \ge 5$ |
| [TakSnakeDefs.lean](Papers/arxiv_2408_01837/TakSnakeDefs.lean) | Section 3 (`prop:snake`): six-branch snake token count $M_n$, periodic $6$-column snake band, `takSnake` construction, cardinality, vertical and mod-2 barriers |
| [TakSnakeBarriers.lean](Papers/arxiv_2408_01837/TakSnakeBarriers.lean) | Section 3 (`prop:snake`): horizontal and combined single-move barriers `not_isTakWin_insert_takSnake` for $n \ge 6$ |
| [TakSnakeBand.lean](Papers/arxiv_2408_01837/TakSnakeBand.lean) | Section 3 (`prop:snake`): uniform 2-move walk completion `exists_walk_band` across periodic $6$-column `takSnakeBand` strips |
| [TakSnake.lean](Papers/arxiv_2408_01837/TakSnake.lean) | Section 3 (`prop:snake` & conjectures): `isPenult_takSnake`, $L(n) \le n^2 / 3 + 2n - 8/3$ (`6 ≤ n`), `takIntermediatePenultConjecture`, `takMinPenultQuadraticConjecture` |
| [Strategies.lean](Papers/arxiv_2408_01837/Strategies.lean) | Section 4: invariant strategy soundness, even/odd Tic strategies, even Tak centerline-mirroring strategy, $5 \times 5$ Tak first-player win, Figure 9 counterexamples, `takOddFirstPlayerWinConjecture` |
| [MateIn.lean](Papers/arxiv_2408_01837/MateIn.lean) | Section 5: abbreviated Dots & Boxes (`D&B`) $3 \times 3$ (`4..8`) and $4 \times 4$ (`8..14`) penults, transfinite `IsMateIn`, Subtract$\{1,2,3\}$, Wythoff's game, Nim, formal-birthday-3 penult `birthdayThreePenult`, and partizan penults on `SetTheory.PGame` |

## Upstream Carriers

- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`)
- `PaperLib.Combinatorics.ImpartialGame.Remoteness` (`Digraph.IsSink`, `Digraph.IsPPosition`, `Digraph.IsNPosition`, `Digraph.remoteness`, `Digraph.height`)
- `PaperLib.Combinatorics.Grid.RectGrid` (`Combinatorics.Grid.rectGridGraph`, `Combinatorics.Grid.rectGridDist`)
- `PaperLib.SetTheory.Game.{PGame,Birthday,Impartial}` (`SetTheory.PGame`, `SetTheory.PGame.IsImpartial`, `SetTheory.PGame.birthday`, `SetTheory.PGame.grundy`, `SetTheory.PGame.Relabelling`)
- `Mathlib.NumberTheory.Real.GoldenRatio` & `Mathlib.NumberTheory.Rayleigh` (`Real.goldenRatio`, `beattySeq`)
