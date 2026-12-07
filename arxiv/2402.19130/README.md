# Maps preserving ascent/descent of triple Jordan product (`arXiv:2402.19130`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Maps preserving ascent/descent of triple Jordan product*
- **Author(s)**: Roja Hosseinzadeh, Tatjana Petek
- **Copyright**: Copyright © 2024 Roja Hosseinzadeh, Tatjana Petek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.19130 (`arXiv:2402.19130v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, remarks, examples, lemmas, propositions, corollaries, and the main classification theorem in `main.tex` (`arXiv:2402.19130`, Sections 1–3) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Main classification (`Theorem 1.1`)**: For a real or complex Banach space $\mathcal{X}$ with $\dim \mathcal{X} \ge 3$, every surjective map $\phi : \mathcal{B}(\mathcal{X}) \to \mathcal{B}(\mathcal{X})$ preserving either the ascent $\alpha(ABA) = \alpha(\phi(A)\phi(B)\phi(A))$ or the descent $\delta(ABA) = \delta(\phi(A)\phi(B)\phi(A))$ of triple Jordan products has either:
  - the direct form $\phi(T) = \lambda(T) A T A^{-1}$ with $A : \mathcal{X} \simeq \mathcal{X}$ bounded linear or conjugate-linear (`theorem_1_infiniteDim`),
  - the dual form $\phi(T) = \lambda(T) A T' A^{-1}$ with $\mathcal{X}$ reflexive and $A : \mathcal{X}^* \simeq \mathcal{X}$ bounded linear or conjugate-linear (`theorem_1_infiniteDim`), or
  - in finite dimension $n \ge 3$, the matrix forms $\phi([t_{ij}]) = \lambda(T) A [\tau(t_{ij})] A^{-1}$ (Equation `(1.3)`) or $\phi([t_{ij}]) = \lambda(T) A [\tau(t_{ij})]^{\mathrm{tr}} A^{-1}$ (Equation `(1.4)`) for an invertible matrix $A \in M_n(\mathbb{F})$ and field automorphism $\tau : \mathbb{F} \simeq+* \mathbb{F}$ (`theorem_1_matrix`, `theorem_1_finDim`, `theorem_1_banach`).
- **Counterexamples & field rigidity**: Automorphism rigidity of $\mathbb{R}$ and continuous automorphisms of $\mathbb{C}$ (`Remark 1.2`) and the non-surjective multiplicative block-diagonal preserver on $\mathcal{B}(\mathcal{X} \oplus \mathcal{X})$ (`Example 1.3`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2402_19130.lean`](Papers/arxiv_2402_19130/) | Root export umbrella importing all paper modules |
| [`Basic.lean`](Papers/arxiv_2402_19130/Basic.lean) | Operator and matrix ascent/descent APIs and rank-one operators; Section 1 counterexamples (`Remark 1.2`, `Example 1.3`); and `Lemma 2.1` |
| [`MatrixLemmas.lean`](Papers/arxiv_2402_19130/MatrixLemmas.lean) | Explicit $3 \times 3$ and $4 \times 4$ separation matrices (`Lemmas 2.2–2.5`) |
| [`SubspaceExtension.lean`](Papers/arxiv_2402_19130/SubspaceExtension.lean) | Finite-dimensional Hahn–Banach direct-sum decompositions and matrix liftings |
| [`AlgebraicDegreeTwo.lean`](Papers/arxiv_2402_19130/AlgebraicDegreeTwo.lean) | Triple-Jordan-product separation for algebraic degree-two operators of rank $> 1$ (`Lemma 2.6`) |
| [`SemilinearDuality.lean`](Papers/arxiv_2402_19130/SemilinearDuality.lean) | Local linear dependence (`Lemma 2.4` of Li–Šemrl–Sze) and automatic continuity and reflexivity for dual-compatible semilinear bijections (`Claim 4` of Du–Hou–Bai) |
| [`TripleProductLemmas.lean`](Papers/arxiv_2402_19130/TripleProductLemmas.lean) | Characterizations of $0$, rank-one operators, and nonzero scalar multiples of rank-one idempotents (`Lemmas 2.7–2.9`) |
| [`PencilAndAdjacency.lean`](Papers/arxiv_2402_19130/PencilAndAdjacency.lean) | Characterizations of affine operator pencils, linear dependence, and rank-one nilpotent adjacency (`Lemma 2.10`, `Corollary 2.11`, `Proposition 2.12`) |
| [`RankOneRays.lean`](Papers/arxiv_2402_19130/RankOneRays.lean) | Left/right rays of rank-one nilpotents and projectivization reduction (`Proposition 2.13`, Steps 1–4) |
| [`RankOneNilpotentPreserver.lean`](Papers/arxiv_2402_19130/RankOneNilpotentPreserver.lean) | Classification of adjacency-preserving bijections on rank-one nilpotents (`Proposition 2.13`, Step 5) |
| [`TriplePreserverReductions.lean`](Papers/arxiv_2402_19130/TriplePreserverReductions.lean) | Preserver predicates, Section 3 reductions (`0`, rank-one, $\mathcal{N}_1$, adjacency, ray-fixing), and reflexive pre-adjoint ascent/descent duality |
| [`MainTheorem.lean`](Papers/arxiv_2402_19130/MainTheorem.lean) | `Theorem 1.1` (Equations `(1.3)` and `(1.4)`) and non-vacuity checks |
