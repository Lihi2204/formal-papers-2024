# Sum of squares of hook lengths and contents (`arXiv:2403.05072`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Krishna Menon's paper *Sum of squares of hook lengths and contents*.

## Source & Attribution

- **Title**: Sum of squares of hook lengths and contents
- **Author**: Krishna Menon
- **Copyright**: Copyright © 2024 Krishna Menon (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2403.05072 (`arXiv:2403.05072v2`; published in *Australasian Journal of Combinatorics*, Volume 92(1) (2025), pp. 70–79; publication date: 2025-04-15;main.tex` without a separate revision `vN` file)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this adapted work are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2403_05072.lean`, the modules under `Papers/arxiv_2403_05072/`, and `README.md`) is an AI-generated adapted work translating and formalizing the mathematical definitions, statements, and proofs from the source preprint into Lean 4. No endorsement by or affiliation with the original author or licensor is implied.

## Scope

This is a complete, `sorry`-free formalization of Sections 1–4 of `main.tex`, proved unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open-conjecture assumptions.

The formalization builds directly on `Mathlib` and `TauCeti`'s `YoungDiagram`, `Nat.Partition`, `YoungDiagram.hook`, `YoungDiagram.hookLength`, and `YoungDiagram.cellContent`. While the source paper labels cells `(i, j)` starting from `(1, 1)`, `YoungDiagram` indexes cells `(i, j) : ℕ × ℕ` starting from `(0, 0)`; all invariants (hook membership, hook length, cell content `j - i`, diagonal hook index `min i j`, hook shape, and rectangle counts) match under this coordinate shift, and the partition identities generalize the paper's `n ≥ 1` hypothesis to all `n : ℕ` where valid.

## Module Overview & Source Correspondence

- [`Papers/arxiv_2403_05072.lean`](Papers/arxiv_2403_05072/) — Umbrella module re-exporting all sections.
- [`Defs.lean`](Papers/arxiv_2403_05072/Defs.lean) — Diagonal hooks (`diagIdx`, `contentArmLeg`), hook-diagram predicates (`IsHookDiagram`), quadratic configuration sets (`hookTriples`, `cellPairs`, `contentTriples`, `hookTriples₁`–`hookTriples₃`, `cellPairs₁`–`cellPairs₂`), general `k`-label configuration sets (`hookConfigs`, `cellConfigs`, `contentConfigs`), and the worked example `(5, 5, 4, 2)` (Sections 1, 2, and 4).
- [`SquaredIdentity.lean`](Papers/arxiv_2403_05072/SquaredIdentity.lean) — Bijective decompositions `phi1Equiv`, `phi2Equiv`, `phi3Equiv`, the combined bijection `hookEquivCellPairSumContent`, the quadratic identity `sum_hookLength_sq` / `sum_hookLength_sq_int`, the outside-cell / subdiagram restriction `hookSdiffEquiv` / `hookSdiffEquivErase`, and concrete figure witnesses (Sections 1–2).
- [`Rectangles.lean`](Papers/arxiv_2403_05072/Rectangles.lean) — Rectangle sets (`rectangles`, `thickRectangles`, `thinRectangles`, `rectangleCells`, `rectangleCells_injOn`), direct coordinate counts, partial hook lengths (`partialHookLength`), the thin-rectangle and two-to-one thick-rectangle correspondences, and the rectangle-count formula `card_rectangles_rat` / `card_rectangles_eq_sum_hookLength_add_div_two` (Section 3).
- [`OtherPowers.lean`](Papers/arxiv_2403_05072/OtherPowers.lean) — Generalized `k`-label embeddings `phi1Configs`, `phi2Configs`, `phi3ConfigsEquiv`, `hookConfigsEmbedding` proving `sum_hookLength_pow_le` (`k ≥ 2`) and hook-shape rigidity (`k ≥ 3`), together with the linear embedding `psi1Embedding` proving `le_sum_hookLength` and hook-shape rigidity (`k = 1`), and strictness/equality witnesses (Section 4).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2403_05072'
```
