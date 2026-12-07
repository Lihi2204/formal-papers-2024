# Formalization of *LLL Algorithm for Lattice Basis Reduction* (`arXiv:2410.22196v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statements in Alex Kalbach and Ted Chinburg, *LLL Algorithm for Lattice Basis Reduction* (`arXiv:2410.22196v2`, `main.tex`) where the compiled formulation differs from the mathematically sharp statement under the paper's standing hypotheses.

### 1. Missing `v ≠ 0` hypothesis in Lemma 5.1 (`main.tex:644-646`)

- **Compiled statement** (`main.tex`, lines 644–646):
  > For any vector $\vec{v} \in \Lambda(B)$, there exists $\vec{b}_i^* \in B^*$ such that $\Vert \vec{b}_i^* \Vert \leq \Vert \vec{v} \Vert$.
- **Note**: As stated, $\vec{v} \in \Lambda(B)$ permits $\vec{v} = \vec{0}$, for which $\Vert \vec{0} \Vert = 0$. However, every Gram–Schmidt vector $\vec{b}_i^*$ of a linearly independent lattice basis $B$ is nonzero, so $\Vert \vec{b}_i^* \Vert > 0$ for every index $i$. The paper's proof (`main.tex:653`) implicitly uses $\vec{v} \neq \vec{0}$ by selecting the greatest index $m$ with nonzero integer coordinate $z_m \neq 0$.
- **Counterexample in Lean**: `Papers.arxiv_2410_22196.not_exists_gsoVec_norm_le_zero_stdPlanarBasis` in [`ShortestVector.lean`](Papers/arxiv_2410_22196/ShortestVector.lean) exhibits $\vec{0} \in \Lambda(\mathrm{stdPlanarBasis})$ in $\mathbb{R}^2$ and proves that no Gram–Schmidt vector satisfies $\Vert \vec{b}_i^* \Vert \le \Vert \vec{0} \Vert$.
- **Formalization**: `Papers.arxiv_2410_22196.exists_gsoVec_norm_le_of_mem_latticeOf` in [`ShortestVector.lean`](Papers/arxiv_2410_22196/ShortestVector.lean) restores the omitted `(hv0 : v ≠ 0)` hypothesis and completes the proof of Theorem 5.2 (`IsDeltaLLLReduced.rpow_mul_first_norm_le_shortestVector`), since the shortest nonzero vector $\lambda(B)$ satisfies $\lambda(B) \neq \vec{0}$.

## Source & Attribution

- **Title**: *LLL Algorithm for Lattice Basis Reduction*
- **Author(s)**: Alex Kalbach, Ted Chinburg
- **Copyright**: Copyright © 2024 Alex Kalbach, Ted Chinburg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22196 (`arXiv:2410.22196v2`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete Lean 4 formalization of Alex Kalbach and Ted Chinburg, *LLL Algorithm for Lattice Basis Reduction* (`arXiv:2410.22196v2`, `main.tex`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, propositions, lemmas, theorems, and worked numerical examples across Sections 1–6.1 are formalized in `namespace Papers.arxiv_2410_22196`:

- **Section 1 (Shortest vector problem)**: lattice definition (`latticeOf`), rank bound `n ≤ k`, shortest nonzero lattice vector existence (`shortestVector`), planar integer lattice $\mathbb{Z}^2$ (`stdPlanarBasis`), and the 4D lattice example (`fourDimExampleBasis`).
- **Section 2 (Motivation & $\delta$-LLL reduction)**: tie-toward-zero nearest integer (`nearestInt`), pairwise projection reduction (Proposition 2.1, `norm_sub_nearestInt_projectionCoeff_le`), Gram–Schmidt orthogonalization (`ZLattice.gsoVec`, `ZLattice.gsoMu`), `IsDeltaLLLReduced`, and the worked 3D example (`exampleBasis3D`, `reducedExampleBasis3D`).
- **Section 3 (LLL algorithm)**: iterative reduction and Lovász swap state machine (`lllReduceStep`, `lllStep`, `lllTrace`, `lllStopTime`, `lllOutput`), Gram–Schmidt invariance under size reduction (Lemma 3.1), output correctness (Proposition 3.2), and a computable exact-rational execution mirror (`lllRatTrace`) with the certified 6-step `exampleBasis3D` trace.
- **Section 4 (Polynomial-time analysis for integer and rational bases)**:
  - Basis determinant $D(B) = \sqrt{\det(B^T B)}$ and square/rectangular Gram–Schmidt determinant identities (Definition 4.1, Lemma 4.2, Proposition 4.3).
  - Size function $S(B)$, integrality/positivity on integer bases (Lemma 4.4), invariance under reduction (Lemma 4.5), strict $\delta$-shrinkage on swaps (Lemma 4.6), and Gram–Schmidt length bound $\|\vec{b}_i^*\| \le \|\vec{b}_i\|$ (Lemma 4.7).
  - Unconditional termination and polynomial iteration bounds: $O(k^4)$ iterations and $O(k^7)$ arithmetic operations for $c$-bit integer bases; denominator-clearing equivariance (Lemma 4.8) giving $O(k^5)$ iterations and $O(k^8)$ rational operations for $c$-bit rational bases.
  - Intermediate bit-size analysis via trace norm invariants and adjugate/Cramer Gram–Schmidt integrality, yielding $O(k^2)$ intermediate basis entry bounds, $O(k^3)$ intermediate Gram–Schmidt bit-size bounds, $O(k^9)$ per-iteration schoolbook bit complexity, and $O(k^{14})$ total rational bit complexity (Theorem 4.9, `lll_rational_polynomial_time`), instantiated on the non-integer rational basis `planarHalfRatBasis`.
- **Section 5 (Application to SVP)**: Gram–Schmidt lower bound on nonzero lattice vectors (Lemma 5.1, repaired with `v ≠ 0`; see `## Formalization Notes`) and the $(\delta - 1/4)^{(n - 1)/2}$ shortest-vector approximation guarantee (Theorem 5.2) wired directly to `lllOutput`.
- **Section 6.1 (Minimal polynomial search)**: general minimal-polynomial lattice construction (`minpolySearchBasis`, `coeffIntPoly`, exact-root criterion) and the worked $\sqrt{2} \approx 1.414$ example (`sqrtTwoApproxBasis`, `sqrtTwoReducedBasis`, and its 12-step certified LLL trace).

Section 6.2 of the paper is a brief expository survey of further literature applications (polynomial factorization, Diophantine approximation, Coppersmith's method, LWE/RLWE, and the disproof of Mertens' conjecture) containing no new proofs.

## Canonical Upstream Carriers

- `EuclideanSpace ℝ (Fin k)` (`Mathlib.Analysis.InnerProductSpace.PiL2`) for $\mathbb{R}^k$.
- `Submodule.span ℤ (Set.range B)` (`Mathlib.Algebra.Module.ZLattice.Basic`) for lattice $\Lambda(B)$.
- `ZLattice.gsoVec`, `ZLattice.gsoMu`, `ZLattice.IsSizeReduced`, `ZLattice.IsLovaszReduced`, `Matrix.colVec`, `Matrix.gramPrefix`, `Matrix.lllPotential`, `ZLattice.lovaszApproxBase`, and `ZLattice.IsLovaszReduced.first_norm_le` (`PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction` and `LLLApprox`).
- `Asymptotics.IsBigO` (`Mathlib.Analysis.Asymptotics.Defs`) for asymptotic complexity bounds along `Filter.atTop`.

## Module Map

- [`Papers/arxiv_2410_22196.lean`](Papers/arxiv_2410_22196/): root export module re-exporting all ten leaf modules.
- [`Defs.lean`](Papers/arxiv_2410_22196/Defs.lean): lattice definitions, shortest vector existence, `nearestInt`, Proposition 2.1, `IsDeltaLLLReduced`, `LLLState`, and Sections 1–2 examples.
- [`BasisDeterminant.lean`](Papers/arxiv_2410_22196/BasisDeterminant.lean): Definition 4.1, Lemma 4.2, Proposition 4.3, `basisSize`, Lemma 4.7, Lemma 4.8, and scalar-multiplication equivariance.
- [`LLLAlgorithm.lean`](Papers/arxiv_2410_22196/LLLAlgorithm.lean): Section 3 algorithm state machine, Lemma 3.1, Proposition 3.2, Lemma 4.5, and trace scalar equivariance.
- [`RatExecution.lean`](Papers/arxiv_2410_22196/RatExecution.lean): computable rational LLL execution mirror, real cast equivalence, and certified 6-step `exampleBasis3D` trace.
- [`SizeBitBounds.lean`](Papers/arxiv_2410_22196/SizeBitBounds.lean): Lemma 4.4, Lemma 4.6, logarithmic swap bound, binary bit-length arithmetic, and LCM denominator clearing.
- [`ShortestVector.lean`](Papers/arxiv_2410_22196/ShortestVector.lean): Lemma 5.1 (with `v = 0` counterexample and `v ≠ 0` repair), Theorem 5.2, and Section 6.1 minimal-polynomial search.
- [`IterationBound.lean`](Papers/arxiv_2410_22196/IterationBound.lean): swap counting, integer and rational termination, `O(k⁴)` / `O(k⁵)` iteration bounds, end-to-end SVP bound, and certified 12-step `sqrtTwoApproxBasis` trace.
- [`RatBitBounds.lean`](Papers/arxiv_2410_22196/RatBitBounds.lean): `ratBitSize`, trace norm invariants, `O(k²)` intermediate rational basis bit bounds, and Cramer/adjugate Gram–Schmidt integrality.
- [`BitComplexity.lean`](Papers/arxiv_2410_22196/BitComplexity.lean): `O(k³)` intermediate Gram–Schmidt/reduction bit bounds, `O(k³)` per-step arithmetic operation counts, and `O(k⁹)` per-step bit-operation cost.
- [`PolynomialTime.lean`](Papers/arxiv_2410_22196/PolynomialTime.lean): `O(k⁷)` integer and `O(k⁸)` rational total arithmetic operations, `O(k¹⁴)` total rational bit complexity, unified Theorem 4.9, and `planarHalfRatBasis` non-vacuity witness.

## Verification

Verified on frozen `HEAD` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2410_22196'`, and `lake exe axioms --module 'Papers.arxiv_2410_22196'`.
