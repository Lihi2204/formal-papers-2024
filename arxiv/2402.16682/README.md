# Pentagon Relation and Biedenharn--Elliott Identity (`arXiv:2402.16682v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Philipp Korablev (Ph. G. Korablev), *"Pentagon relation and
Biedenharn -- Elliott identity"*, `arXiv:2402.16682v1`.

All formalizable definitions, equivalences, and theorems across Sections 1–4 of the paper are
formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
without custom axioms or conditional hypotheses. One typographical index discrepancy in the
printed statement of Theorem 3 is documented with a compiling
counterexample and amended theorem in `## Formalization Notes`.

## Formalization Notes

1. **Section 3.3, Theorem 3 (`\label{Theorem:Symbols}`, `main.tex`, lines 461–463, `arXiv:2402.16682v1`)**:
   - **Note**: In the displayed equation of Theorem 3 (lines 455–471), the third normalized $6j$-symbol factor inside the left-hand sum is typeset as
     $$\left|\begin{array}{ccc} a & b & x \\ q & e & p \end{array}\right|$$
     rather than
     $$\left|\begin{array}{ccc} a & b & x \\ c & y & z \end{array}\right|,$$
     and the definition $\left|\begin{smallmatrix} a & b & x \\ c & d & y \end{smallmatrix}\right| = \frac{1}{w_y}\cdot \mathbb{F}_{abc}^{d}|^{x}_{y}$ (line 449) tacitly assumes that each weight $w_y \in \mathbb{K}$ is invertible ($w_y \in \mathbb{K}^\times$). In the proof immediately following (lines 484–487), the author substitutes the intended factor $\mathbb{F}_{abc}^{y}|^{x}_{z} = w_z \cdot \left|\begin{smallmatrix} a & b & x \\ c & y & z \end{smallmatrix}\right|$. With the printed indices $\left|\begin{smallmatrix} a & b & x \\ q & e & p \end{smallmatrix}\right|$, the third factor is independent of $z$ and does not even carry the tensor slots $(V_{az}^y)^*$ and $(V_{bc}^z)^*$ contracted by $*_{bc}^z *_{az}^y$; even when all state spaces $V_{ab}^c$ are identified with the scalar field $\mathbb{Q}$ so that the contractions are well-typed, the resulting scalar identity is false.
   - **Counterexample**: `Papers.arxiv_2402_16682.printed_theoremSymbols_misprint_false` in [`TensorForm.lean`](Papers/arxiv_2402_16682/TensorForm.lean) constructs the nontrivial group-addition solution `zmod2Flip` of the pentagon relation over $I = \mathbb{Z}/2\mathbb{Z}$, $\mathbb{K} = \mathbb{Q}$, $V_{ab}^c = \mathbb{Q}$ with unit weights $w_0 = 1$, $w_1 = 2$, and evaluates both sides at $(a, b, c, d, e, x, y, p, q) = (0, 1, 0, 1, 0, 1, 1, 0, 1)$, obtaining $1 = \tfrac{1}{2}$, a contradiction.
   - **Formalized statement**: `Papers.arxiv_2402_16682.normSixJSymbol_pentagon_eq` (and its equivalence `Papers.arxiv_2402_16682.isPentagonSolution_iff_normSixJSymbol_eq`) in [`TensorForm.lean`](Papers/arxiv_2402_16682/TensorForm.lean) states and proves the normalized $6j$-symbol Biedenharn--Elliott identity for unit weights $w : I \to \mathbb{K}^\times$ using the intended third left-hand factor `normSixJSymbol F w a b c y x z`.

## Source & Attribution

- **Title**: *Pentagon relation and Biedenharn -- Elliott identity*
- **Author(s)**: Philipp Korablev (Ph. G. Korablev)
- **Copyright**: Copyright © 2024 Philipp Korablev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16682 (`arXiv:2402.16682v1`); arXiv `math.GT` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2402_16682`.

| Paper Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 Geometric form of the pentagon relation (`\label{Figure:Pentagon}`, lines 53–146) | [`Pentagon.lean`](Papers/arxiv_2402_16682/Pentagon.lean) | `PentagonTriangulation`, `geomFlip12`–`geomFlip54`, `geometric_pentagon_eq` |
| §2 Algebraic form of the pentagon relation (lines 148–342) | [`Pentagon.lean`](Papers/arxiv_2402_16682/Pentagon.lean) | `SquareLeft`, `SquareRight`, `FlipFamily`, `PentagonMod1`–`PentagonMod5Swap`, `pentagonStep12`–`pentagonStep54`, `pentagonSwap23`, `IsPentagonSolution` |
| §3.1 Component form (`\label{Theorem:ShortForm}`, lines 348–395) | [`Pentagon.lean`](Papers/arxiv_2402_16682/Pentagon.lean) | `sixJComponent`, `flipFamilyOfComponents`, `sixJComponent_pentagon_eq`, `isPentagonSolution_of_sixJComponent_eq`, `isPentagonSolution_iff_sixJComponent_eq` |
| §3.2 Tensor form (`\label{Theorem:Tensors}`, lines 396–442) | [`TensorForm.lean`](Papers/arxiv_2402_16682/TensorForm.lean) | `coevalDual`, `contractDual`, `contractDual_eq_sum_basis`, `contractDual_comm`, `sixJTensor`, `sixJTensor_basis_eq`, `sixJDualVec`, `sixJTensor_pentagon_eq`, `isPentagonSolution_iff_sixJTensor_eq` |
| §3.3 Normalized tensor form (`\label{Theorem:Symbols}`, lines 444–516) | [`TensorForm.lean`](Papers/arxiv_2402_16682/TensorForm.lean) | `normSixJSymbol`, `normSixJSymbol_pentagon_eq`, `isPentagonSolution_iff_normSixJSymbol_eq`, `IsSymmetricNormSixJSymbol`, `printed_theoremSymbols_misprint_false` |
| §4 Solution from modular categories (lines 518–533) | [`ModularSolution.lean`](Papers/arxiv_2402_16682/ModularSolution.lean) | `simpleHomSpace`, `rightAssocEquiv`, `leftAssocEquiv`, `modularFlipFamily`, `isPentagonSolution_modularFlipFamily` |
| Umbrella entry point | [`../arxiv-2402.16682.lean`](Papers/arxiv_2402_16682/) | Re-exports `Pentagon`, `TensorForm`, and `ModularSolution` |
