# Indefinite Determinantal Representations versus Nonsingularities on the Noncommutative $d$-Torus

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:
**Gilbert J. Groenewald, Sanne ter Horst, and Hugo J. Woerdeman**,
*Indefinite determinantal representations versus nonsingularities on the noncommutative $d$-torus*,
`arXiv:2411.05385v1` (`https://doi.org/10.1016/j.laa.2025.04.024`).

## Source & Attribution

- **Title**: *Indefinite determinantal representations versus nonsingularities on the noncommutative $d$-torus*
- **Author(s)**: Gilbert J. Groenewald, Sanne ter Horst, Hugo J. Woerdeman
- **Copyright**: Copyright © 2025 Gilbert J. Groenewald, Sanne ter Horst, Hugo J. Woerdeman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.05385 (`arXiv:2411.05385v1`); DOI: https://doi.org/10.1016/j.laa.2025.04.024; Linear Algebra and its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, propositions, lemmas, remarks, and examples in this formalization are proved
unconditionally under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s and zero custom axioms. The open bivariate Jackson–Woerdeman conjecture
(`[JW, Conjecture 3.1]`, Conjecture 1.1) is formalized as a `Prop` predicate
`Matrix.JacksonWoerdemanConjecture` in
`PaperLib/LinearAlgebra/Matrix/IndefiniteDeterminantalRepresentation.lean` and linked to the
paper's notation in `Papers/arxiv_2411_05385/NoncommDetRep.lean`.

## Module Map

### `PaperLib/` Prerequisite Leaf
- [`PaperLib/LinearAlgebra/Matrix/IndefiniteDeterminantalRepresentation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/IndefiniteDeterminantalRepresentation.lean):
  Paper-independent definitions and properties of diagonal signature matrices (`Matrix.IsDiagonalSignature`),
  strict $J$-contractions (`Matrix.IsStrictJContraction`), commutative determinantal representations
  (`Matrix.indefDetRepDet`, `Matrix.HasIndefDetRep`), torus zero-freeness
  (`Matrix.indefDetRepDet_ne_zero_on_torus`, `Matrix.eval_ne_zero_on_torus_of_hasIndefDetRep`), and
  the open bivariate Jackson–Woerdeman conjecture predicate (`Matrix.JacksonWoerdemanConjecture`).

### `Papers/arxiv_2411_05385/` Modules (all inside `namespace Papers.arxiv_2411_05385`)
- [`Papers/arxiv_2411_05385.lean`](Papers/arxiv_2411_05385/): Umbrella module exporting all paper modules.
- [`Papers/arxiv_2411_05385/HermitianSubspace.lean`](Papers/arxiv_2411_05385/HermitianSubspace.lean):
  Block-partition equivalences, the Stein-type Hermitian subspace $\mathcal{W}_K \subseteq \mathcal{H}_n$,
  characterization of its trace-orthogonal complement $\mathcal{W}_K^\perp$, the Gram-factor unitary
  equation $K^* X = [X_1 V_1; \dots; X_d V_d]$ (Lemma 2.1), and separation between
  $\mathcal{W}_K \cap \mathrm{PD} \neq \emptyset$ and $\mathcal{W}_K^\perp \cap \mathrm{PSD} = \{0\}$
  (Proposition 2.2 `(ii) ↔ (iii)`).
- [`Papers/arxiv_2411_05385/JContraction.lean`](Papers/arxiv_2411_05385/JContraction.lean):
  Signature matrices, contractions, strict contractions, strict $J$-contractions, quadratic-form
  characterizations, and block-diagonal structural similarity.
- [`Papers/arxiv_2411_05385/SteinInertia.lean`](Papers/arxiv_2411_05385/SteinInertia.lean):
  Congruence inertia reduction of nonsingular Hermitian blocks to diagonal signatures, the full
  three-way equivalence of Proposition 2.2, and equivalence between diagonal and block-diagonal
  signature matrices (Introduction remark).
- [`Papers/arxiv_2411_05385/ExtremeRays.lean`](Papers/arxiv_2411_05385/ExtremeRays.lean):
  Extreme-ray characterization of the pointed convex cone $\mathcal{W}_K^\perp \cap \mathrm{PSD}$
  via $\dim \bigcap_{j=1}^d \ker(\overline{X}_j \otimes X_j - \overline{Y}_j \otimes Y_j) = 1$
  (Proposition 2.4), common invariant subspace obstruction for unitary factors (Lemma 2.5), and
  the $\max\{1, n-1\}$ extreme-ray rank bound (Remark 2.7).
- [`Papers/arxiv_2411_05385/NoncommDetRep.lean`](Papers/arxiv_2411_05385/NoncommDetRep.lean):
  Commutative and noncommutative determinantal representations, polydisk and torus zero-freeness,
  Conjecture 1.1 bridge (`jacksonWoerdemanConjecture_iff`), cokernel and exact root characterization on
  the noncommutative $d$-torus (Lemma 2.3), and the main theorem (Theorem 1.2) together with its
  sharpened $m \le \max\{1, n-1\}$ refinement (Remark 2.7).
- [`Papers/arxiv_2411_05385/Examples.lean`](Papers/arxiv_2411_05385/Examples.lean):
  Explicit formalization of Example 2.6 ($4 \times 4$ non-extreme ray without a common nontrivial
  invariant subspace for $V_1, V_2$), Example 2.8 ($p(z_1, z_2) = 1 - \frac{1}{4}(z_1^2 + z_2^2)$ with
  non-$J$-contractive representation $K$ vanishing at $(V_1^T, V_2^T)$ and strictly contractive
  representation $\widetilde{K}$ evaluating to $1/4$), and a genuine indefinite ($J \neq \pm I$)
  strict $J$-contractive determinantal representation witness.
