# All Iterated Function Systems Are Lipschitz Up to an Equivalent Metric (`arXiv:2405.16977`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies observed while formalizing Michał Popławski's preprint *All iterated function systems are Lipschitz up to an equivalent metric* (`arXiv:2405.16977`, `main.tex`).

### 1. Boundedness Hypothesis in the Single-Map Formula (Theorem 4.1, `main.tex:241–245`)

- **Compiled statement**: Theorem 4.1 states that for any metric space $(X, d)$, any continuous self-map $f \colon (X, d) \to (X, d)$, and any $\varepsilon > 0$, the literal series
  $$
    d_{f,\varepsilon}(x, y) = d(x, y) + \sum_{n=1}^{\infty} \frac{d(f^n(x), f^n(y))}{(1 + \varepsilon)^n}
  $$
  defines an equivalent metric on $X$ with respect to which $f$ is $(1 + \varepsilon)$-Lipschitz.
- **Discrepancy & counterexample**: Without assuming that $(X, d)$ is bounded (or first replacing $d$ by the bounded equivalent metric $\tilde{d}(x, y) = d(x, y) / (d(x, y) + 1)$ as done in Section 3, `main.tex:204`), the series in the literal formula can diverge. For instance, on $(X, d) = (\mathbb{R}, |\cdot|)$ with the continuous map $f(x) = 3x$ and $\varepsilon = 1$, at $x = 1$ and $y = 0$ the $n$-th term is $|3^n - 0| / 2^n = (3/2)^n$, which is not summable. This divergence is formalized in `Papers.arxiv_2405_16977.oft_unbounded_counterexample`.
- **Formalized resolutions**: Both valid forms are formalized in [`Papers/arxiv_2405_16977/SingleMapAndIFS.lean`](Papers/arxiv_2405_16977/SingleMapAndIFS.lean):
  1. `oneFunctionMetric_of_isBounded` proves that the literal formula $d_{f,\varepsilon}$ defines a topologically equivalent metric making $f$ $(1 + \varepsilon)$-Lipschitz whenever $(X, d)$ is bounded (`Bornology.IsBounded (Set.univ : Set X)`).
  2. `oneFunctionBoundedMetric` proves that for an arbitrary (possibly unbounded) metric space $(X, d)$, replacing $d$ by $\tilde{d}(x, y) = d(x, y) / (d(x, y) + 1)$ in the series yields a well-defined topologically equivalent metric making $f$ $(1 + \varepsilon)$-Lipschitz.

### 2. Minor Terminology Note in Section 2 (Corollary 2.2 and Lemma 2.5, `main.tex:177–179, 195–197`)

- In Corollary 2.2 and Lemma 2.5, the source text writes "uniformly continuous" for a family $\mathcal{F}^n \subset C(X)$ of functions where uniform equicontinuity (`Set.UniformEquicontinuous`) is intended and used in the proof of Lemma 2.5. Both statements are formalized with `Set.UniformEquicontinuous` in [`Papers/arxiv_2405_16977/Equicontinuity.lean`](Papers/arxiv_2405_16977/Equicontinuity.lean) (`uniformEquicontinuous_familyPow` and `uniformEquicontinuous_familyPow_of_compactSpace`).

## Source & Attribution

- **Title**: *All iterated function systems are Lipschitz up to an equivalent metric*
- **Author(s)**: Michał Popławski
- **Copyright**: Copyright © 2024 Michał Popławski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16977 (`arXiv:2405.16977v1`); arXiv math.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of Michał Popławski's preprint *All iterated function systems are Lipschitz up to an equivalent metric* (`arXiv:2405.16977v1`, submitted May 27, 2024). Every definition, lemma, proposition, theorem, corollary, and mathematical remark in the paper is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Specifically, for any metric space $(X, d)$, any family $\mathcal{F} \subset C(X, X)$ whose iterates $\mathcal{F}^n$ are pointwise equicontinuous for every $n \in \mathbb{N}$, and any $\varepsilon > 0$, we construct the topologically equivalent metric
$$
  \rho_{\mathcal{F},\varepsilon}(x, y)
    = \tilde{d}(x, y) + \sum_{n=1}^{\infty} \frac{\sup \{ \tilde{d}(f(x), f(y)) \mid f \in \mathcal{F}^n \}}{(1 + \varepsilon)^n},
  \qquad \tilde{d}(x, y) = \frac{d(x, y)}{d(x, y) + 1},
$$
and prove that $L_{\rho_{\mathcal{F},\varepsilon}}(f) \le 1 + \varepsilon$ for every $f \in \mathcal{F}$. As consequences, every finite iterated function system (IFS) and every pointwise equicontinuous family on a compact metric space admits a topologically equivalent metric making every member $(1 + \varepsilon)$-Lipschitz, resolving Question 2 of Leśniak–Snigireva–Strobin–Vince.

## Module Map

- [`Papers/arxiv_2405_16977.lean`](Papers/arxiv_2405_16977/): Top-level module re-exporting all submodules below.
- [`Papers/arxiv_2405_16977/Defs.lean`](Papers/arxiv_2405_16977/Defs.lean): Lipschitz constants `lipConst` and `familyLipConst`, topological and Lipschitz equivalence of metrics (`AreTopEquivMetrics`, `AreLipEquivMetrics`), iterated function systems (`IsIFS`), Hutchinson operators (`hutchinsonOp`), attractors (`IsAttractor`), family compositions and iterates (`familyComp`, `familyPow`), the bounded metric `boundedDist` / `boundedMetric`, and the generalized joint spectral radius `genJointSpectralRadius`.
- [`Papers/arxiv_2405_16977/Equicontinuity.lean`](Papers/arxiv_2405_16977/Equicontinuity.lean): Section 2 equicontinuity results for compositions (`uniformEquicontinuous_familyComp`), iterates (`uniformEquicontinuous_familyPow`), unions (`equicontinuous_union`, `equicontinuous_biUnion_Icc`), finite families (`equicontinuous_of_finite`, `equicontinuous_familyPow_of_isIFS`), and compact domains (`uniformEquicontinuous_familyPow_of_compactSpace`).
- [`Papers/arxiv_2405_16977/Remetrization.lean`](Papers/arxiv_2405_16977/Remetrization.lean): Section 3 construction of `remetrizeMetric` and proof of the main remetrization theorem (`exists_topEquivMetric_lipConst_le`).
- [`Papers/arxiv_2405_16977/SingleMapAndIFS.lean`](Papers/arxiv_2405_16977/SingleMapAndIFS.lean): Single continuous self-map remetrization (`oneFunctionMetric_of_isBounded`, `oneFunctionBoundedMetric`, and the unbounded counterexample `oft_unbounded_counterexample`), Theorem 23 of Leśniak–Snigireva–Strobin–Vince (`lesniak_strobin_vince_theorem_23`), obstruction to contractive remetrization (`not_exists_complete_contraction_of_no_fixedPoint`, `not_exists_contraction_addCircle_half`), main IFS remetrization theorem (`exists_topEquivMetric_of_isIFS`), compact-space corollary (`exists_topEquivMetric_of_compact_equicontinuous`), and completeness preservation (`completeSpace_remetrizeMetric`).
- [`Papers/arxiv_2405_16977/SpectralRadius.lean`](Papers/arxiv_2405_16977/SpectralRadius.lean): Submultiplicativity of $L_d(\mathcal{F}^n)$, convergence of $(L_d(\mathcal{F}^n))^{1/n}$ to `genJointSpectralRadius`, Jachymski's theorem (`jachymski_corollary_3_4`), and the bound $r_{\rho_{\mathcal{F},\varepsilon}}(\mathcal{F}) \le 1 + \varepsilon$ (`genJointSpectralRadius_remetrizeMetric_le`).
