module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Zheng, "Rainbow Combinatorial Lines
   in Hypercubes", arXiv:2410.12192, https://arxiv.org/abs/2410.12192. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12192.FourCubeColoring

/-!
# Rainbow Combinatorial Lines in Hypercubes (`arXiv:2410.12192`)

Complete Lean 4 formalization of Michael Zheng's preprint *"Rainbow Combinatorial Lines in
Hypercubes"* (`arXiv:2410.12192`, submitted `2024-10-15`, CC BY 4.0) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

- `Papers.arxiv_2410_12192.Basic`: Definitions 1.1--1.5, Theorem 1.1 (Hales--Jewett 1963),
  the `[3]^2 → [9]` arithmetic-progression remark, unnumbered Section 2 observations, Lemma 2.4,
  layer slicing, and exclusive/shared color-set identities.
- `Papers.arxiv_2410_12192.GeneralBounds`: Theorems 2.1 and 2.2, Corollaries 2.3 and 2.5 (with
  the `k > 2` domain repair and `k = 2` counterexample), and Theorem 3.1 (`ah(2, n) = 2`).
- `Papers.arxiv_2410_12192.ThreeCubeValues`: explicit rainbow-free 4-coloring of `[3]^2` and
  10-colorings of `[3]^3`, proving `ah(3, 2) = 5` and `ah(3, 3) = 11`.
- `Papers.arxiv_2410_12192.ThreeCubeLayers`: Lemmas 4.1 and 4.2 on layer color counts and
  minimality of rainbow-free 10-colorings of `[3]^3`.
- `Papers.arxiv_2410_12192.ThreeCubeClassification`: Lemmas 4.3, 4.4, and 4.5 classifying
  minimal 4-colorings of `[3]^2` (`S₁` and `S₂`) and rainbow-free 10-colorings of `[3]^3`
  (Patterns 1 and 2).
- `Papers.arxiv_2410_12192.FourCubeAppendix`: 4-cube coordinate API and Appendix A elimination
  of all 6 placements of Patterns 1 and 2 in `[3]^4` with a shared dominant color.
- `Papers.arxiv_2410_12192.FourCubeBounds`: Lemmas 4.6--4.8 and Theorem 4.9 (`ah(3, 4) ≤ 27` and
  `ah(3, n) ≤ 3^(n - 1) - 2 * 3^(n - 4) + 2` for `n > 4`).
- `Papers.arxiv_2410_12192.FourCubeColoring`: explicit rainbow-free 23-coloring of `[3]^4` and
  Corollary 4.10 (`24 ≤ ah(3, 4) ≤ 27`).
-/

public section

namespace Papers.arxiv_2410_12192

open Combinatorics

/-- Concrete specialization check: `ah(3, 2) = 5`. -/
example : antiHalesJewett 3 2 = 5 := three_two_exact

/-- Concrete specialization check: `ah(3, 3) = 11`. -/
example : antiHalesJewett 3 3 = 11 := three_three_exact

/-- Concrete specialization check: `ah(2, 4) = 2`. -/
example : antiHalesJewett 2 4 = 2 := two_hypercube_exact (by omega)

/-- Concrete specialization check of Theorem 4.9 at `n = 5`: `ah(3, 5) ≤ 77`. -/
example : antiHalesJewett 3 5 ≤ 77 := by
  simpa using theorem_4_9_bounds.2 5 (by omega)

/-- Concrete specialization check of Corollary 4.10: `24 ≤ ah(3, 4) ≤ 27`. -/
example : 24 ≤ antiHalesJewett 3 4 ∧ antiHalesJewett 3 4 ≤ 27 :=
  corollary_4_10_four_cube_range

end Papers.arxiv_2410_12192
