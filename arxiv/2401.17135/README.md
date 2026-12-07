# Billiards, Checkers, and Quadratic Reciprocity (`arXiv:2401.17135v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Johan Wästlund, *Billiards, Checkers, and Quadratic Reciprocity*
(`arXiv:2401.17135v1`, 30 January 2024).

## Formalization Notes

- **Paper**: Johan Wästlund, *Billiards, Checkers, and Quadratic Reciprocity*, `arXiv:2401.17135v1` (`2024-01-30`), https://arxiv.org/abs/2401.17135

None.

## Source & Attribution

- **Title**: *Billiards, Checkers, and Quadratic Reciprocity*
- **Author(s)**: Johan Wästlund
- **Copyright**: Copyright © 2024 Johan Wästlund (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.17135 (`arXiv:2401.17135v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, remark, and proof in
`main.tex` (`arXiv:2401.17135v1`) is formalized in Lean 4 inside
`namespace Papers.arxiv_2401_17135` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved
conjecture hypotheses.

Canonical shared upstream carriers reused across the formalization include:
- `legendreSym` and `jacobiSym` (`Mathlib.NumberTheory.LegendreSymbol`),
- `TauCeti.kroneckerSym` (`TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol`),
- `ZMod.zolotarevHom` and `ZMod.mulLeftPerm` (`PaperLib.NumberTheory.LegendreSymbol.Zolotarev`),
- `Combinatorics.Grid.rectGridGraph` and `Combinatorics.Grid.rectGridParity`
  (`PaperLib.Combinatorics.Grid.RectGrid`),
- `Combinatorics.Grid.rectBoard` (`PaperLib.Combinatorics.BoardTiling.RectTiling`),
- `Finpartition.dominoTilings`, `Combinatorics.Grid.IsDomino`, and `Combinatorics.Grid.stripBoard`
  (`PaperLib.Combinatorics.BoardTiling.DominoStrip`).

## Module Map

| Module | Source Coverage (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `EulerCriterion.lean` | Section 2, Lemma 1 (Euler's criterion) and Hardy–Wright pairing argument | `euler_criterion_poly_proof`, `euler_criterion_pairing_proof`, `euler_criterion_legendreSym` |
| `Billiards.lean` | Sections 1 & 3, Lemma 3, Theorem 4, Proposition 5 | `billiardCoord`, `billiardDir`, `billiardPos`, `billiardRealPos`, `billiardSym`, `billiard_timeAndSpace`, `billiardSym_eq_legendreSym`, `legendreSym_neg_one_of_billiards`, `legendreSym_two_of_billiards` |
| `BilliardReciprocity.lean` | Section 4, Lemma 6, Proposition 7, Lemma 8, billiards proof of Theorem 2 | `four_bounces_eq_sign`, `corridorTime`, `billiardSym_almost_reciprocity`, `billiardSym_even_denom`, `billiardSym_reciprocity`, `quadratic_reciprocity_via_billiards` |
| `ZolotarevBridge.lean` | Section 4, Remarks 2 & 4 (Zolotarev permutation sign, Jacobi symbol, Kronecker symbol contrast) | `billiardSym_eq_zolotarevHom`, `billiardSym_eq_jacobiSym`, `billiardSym_five_eight_ne_kroneckerSym`, `kroneckerSym_almost_reciprocity_counterexample`, `kroneckerSym_mod4_counterexample` |
| `Checkers.lean` | Sections 1 & 5, checkerboard model, light chasing, and tilted-square diagonal colorings | `DarkSquare`, `LightSquare`, `pebbleMap`, `IsPuzzleSolution`, `checkerCount`, `lightChasing_reduction`, `IsStrandConsistent`, `checkerOfColoring`, `pebbleMap_checkerOfColoring` |
| `DominoParity.lean` | Section 5, Kasteleyn modulo-$2$ determinant remark for rectangular domino tilings | `PerfectMatching`, `dominoTilingsEquivMatching`, `checkersAdjMatrix`, `det_checkersAdjMatrix_eq_card_dominoTilings`, `odd_card_dominoTilings_iff_pebbleMap_bijective` |
| `BilliardCells.lean` | Section 5, unit-square billiard traversal and path-induced diagonal colorings | `stepCell`, `billiardRealPos_half_eq`, `injOn_stepCell`, `stepCellEquiv`, `pathPredColoring`, `isStrandConsistent_pathPredColoring` |
| `CheckersInverse.lean` | Section 5, Propositions 9 & 10, domino-tiling coprimality corollary, $4 \times 6$ and $5 \times 8$ board witnesses | `splitColoring`, `bijective_pebbleMap_of_coprime`, `existsUnique_isPuzzleSolution_of_coprime`, `pathColoring`, `exists_nontrivial_empty_puzzle_solution_of_not_coprime`, `bijective_pebbleMap_iff_coprime`, `odd_card_dominoTilings_iff_coprime` |
| `CheckersParity.lean` | Section 5, crossing-count parity for two-colored paths and odd-grid checker pattern | `neg_one_pow_checkerCount_pathPredColoring_lt`, `leftColPuzzle`, `bottomAndLeftPuzzle`, `oddGridChecker`, `isPuzzleSolution_oddGridChecker`, `checkerCount_oddGridChecker` |
| `CheckersReciprocity.lean` | Section 2 (Theorem 2 mod 4 restatement) & Section 5, Theorem 11 and Parity Checkers proof of Quadratic Reciprocity | `billiardSym_eq_neg_one_pow_checkerCount`, `legendreSym_eq_neg_one_pow_checkerCount`, `billiardSym_reciprocity_via_checkers`, `quadratic_reciprocity_via_checkers`, `quadratic_reciprocity_mod_four` |
