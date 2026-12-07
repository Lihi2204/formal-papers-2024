# Mixing and Ergodicity of Compositions of Inner Functions (`arXiv:2405.06411`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Radian Normalization in Corollary 6.2(iii)(a) (`main.tex`, line 504)

- **Source location**: Gustavo Rodrigues Ferreira and Artur Nicolau, *Mixing and ergodicity of compositions of inner functions* (`arXiv:2405.06411`), Section 6 ("Examples and counterexamples"), Corollary 6.2(iii)(a) (`main.tex`, line 504).
- **Note**: Throughout the paper, arguments $\arg g_n'(0)$ are measured in radians (so that $g_n'(0) = |g_n'(0)| e^{i \arg g_n'(0)}$ and $e^{i\theta} \in \partial\mathbb{D}$). In Corollary 6.2(iii)(a), the hypothesis on the limiting argument $\theta = \lim_{n \to \infty} \arg g_n'(0)$ is written as $\theta \in \mathbb{R} \setminus \mathbb{Q}$ rather than $\theta / (2\pi) \in \mathbb{R} \setminus \mathbb{Q}$. Equivalently, $e^{i\theta}$ must not be a root of unity, which holds if and only if $\theta / (2\pi)$ is irrational.
- **Counterexample (`Papers.arxiv_2405_06411.counterexample_cor_examples_iii_a_radian_literal`)**: Let $g_n(z) = -z$ for all $n$. Each $g_n$ is an inner function fixing $0$ with $g_n'(0) = -1$, so $\sum (1 - |g_n'(0)|) = 0 < \infty$ and $\arg g_n'(0) = \pi \in \mathbb{R} \setminus \mathbb{Q}$ (as $\pi$ is irrational). However, $G_n(z) = (-1)^n z$ is periodic of period $2$, so $(G_m^n)'(0)^2 = 1$ for all $m < n$ and $\{\widehat G_n\}$ is not ergodic on $(\partial\mathbb{D}, m)$.
- **Amended formalization (`Papers.arxiv_2405_06411.isErgodicSeq_of_tendsto_arg_irrational`)**: Formalized in `Papers/arxiv_2405_06411/Examples.lean` with the hypothesis `Irrational (θ / (2 * Real.pi))`.

### 2. Non-Vanishing Derivative Assumption `deriv (g n) 0 ≠ 0` in Theorem 1.3(iii) and Corollary 6.2(iii)

- **Source location**: Theorem 1.3(iii) (`main.tex`, Section 1 / Section 4) and Corollary 6.2(iii)(a)–(b) (`main.tex`, Section 6).
- **Note**: In the proof of Theorem 1.3(iii), when $\sum (1 - |g_n'(0)|) < \infty$, the paper remarks that one may discard finitely many initial maps $g_n$ so that $g_n'(0) \neq 0$ for all $n$. Without this non-vanishing condition, an initial factor with $g_0'(0) = 0$ (for example, $g_0(z) = z^2$ followed by $g_n(z) = e^{i\theta} z$ for $n \ge 1$ with $\theta / (2\pi) \notin \mathbb{Q}$) forces $G_n'(0) = 0$ for all $n \ge 1$, so $\arg G_n'(0)$ collapses to $0$ (and $\{e^{i\arg G_n'(0)}\}$ is not equidistributed) even though $\{\widehat G_n\}$ is ergodic.
- **Formalization convention**: `isErgodicSeq_innerBoundarySeq_iff_of_not_contracting` (`Papers/arxiv_2405_06411/Scenarios.lean`) includes the explicit hypothesis `hg_deriv : ∀ n, deriv (g n) 0 ≠ 0`. Similarly, `isErgodicSeq_of_tendsto_arg_irrational` and `ae_isErgodicSeq_of_iid_arg_nonAtomic` (`Papers/arxiv_2405_06411/Examples.lean`) retain `deriv (g n) 0 ≠ 0` (respectively almost surely) rather than discarding finitely many initial factors internally.

## Source & Attribution

- **Title**: *Mixing and ergodicity of compositions of inner functions*
- **Author(s)**: Gustavo Rodrigues Ferreira, Artur Nicolau
- **Copyright**: Copyright © 2024 Gustavo Rodrigues Ferreira, Artur Nicolau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.06411 (`arXiv:2405.06411v1`); DOI: https://doi.org/10.3934/dcds.2024157 (*Discrete and Continuous Dynamical Systems*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of *Mixing and ergodicity of compositions of inner functions* (`arXiv:2405.06411`, `main.tex`), proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, lemmas, propositions, theorems, and corollaries of the paper are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (such as `Complex.unitCircleMeasure`, `Complex.IsInnerFunction`, `Complex.innerRadialMap`, `Complex.diskHarmonicMeasure`, `Complex.blaschkeProduct`, and `CircleMethod.stdExp`) and isolated inside `namespace Papers.arxiv_2405_06411`.

## Module & Theorem Inventory

| Source Reference (`main.tex`) | Lean Module | Main Lean Declaration(s) |
|:--- |:--- |:--- |
| Definition 1.1 (ergodic and mixing sequences) & Eq. (1.1) (composition notation) | `Papers/arxiv_2405_06411/Defs.lean` | `nonautonomousComp`, `nonautonomousBlock`, `IsErgodicSeq`, `IsMixingSeq`, `IsUsualMixingSeq`, `IsRecurrentSeq`, `innerCompSeq`, `innerCompBlock`, `innerBoundarySeq`, `IsContractingInnerSeq` |
| Lemma 2.1 (Löwner's lemma) | `Papers/arxiv_2405_06411/ErgodicCriterion.lean` | `lowner_harmonicMeasure_eq`, `integral_comp_innerRadialMap_eq` |
| Theorem A(a)–(b) (contracting dichotomy) | `Papers/arxiv_2405_06411/ContractingDichotomy.lean` | `isContractingInnerSeq_iff_not_summable_one_sub_norm_deriv`, `tendsto_subseq_innerCompSeq_isInnerFunction`, `tendsto_subseq_innerCompSeq_unit_mul` |
| Lemma 3.1 (derivative of powers at 0) | `Papers/arxiv_2405_06411/ErgodicCriterion.lean` | `iteratedDeriv_pow_at_zero` |
| Lemma 3.2 (Cauchy–Fourier inner product) & Fourier coefficient formula | `Papers/arxiv_2405_06411/ErgodicCriterion.lean` | `integral_innerRadialMap_mul_star_pow_eq`, `integral_innerRadialMap_mul_pow_eq_zero`, `innerProduct_trigMonomial_comp_innerBoundarySeq` |
| Theorem 1.2 (spectral ergodicity criterion) | `Papers/arxiv_2405_06411/ErgodicCriterion.lean` | `isErgodicSeq_innerBoundarySeq_iff` |
| Lemma 4.2 (Cesàro sum equivalence) | `Papers/arxiv_2405_06411/BlockCriterion.lean` | `tendsto_cesaro_iff_of_tendsto_mul` |
| Theorem 4.1(a)–(b) (block-derivative criteria) | `Papers/arxiv_2405_06411/BlockCriterion.lean` | `isErgodicSeq_innerBoundarySeq_of_tendsto_block_avg`, `tendsto_block_deriv_avg_of_isErgodicSeq` |
| Corollary 1.4(a)–(b) (tail-product criteria) | `Papers/arxiv_2405_06411/BlockCriterion.lean` | `isErgodicSeq_innerBoundarySeq_of_tendsto_tail_prod`, `isMixingSeq_innerBoundarySeq_of_forall_tail_prod_lt` |
| Theorem 1.3(i)–(iii) (positive-derivative and non-contracting criteria) | `Papers/arxiv_2405_06411/Scenarios.lean` | `isErgodicSeq_innerBoundarySeq_iff_of_deriv_pos`, `isMixingSeq_innerBoundarySeq_iff_of_deriv_pos`, `isErgodicSeq_innerBoundarySeq_iff_of_not_contracting` |
| Lemma 5.1 (absolutely continuous mixing) | `Papers/arxiv_2405_06411/UsualMixing.lean` | `tendsto_measure_preimage_of_isUsualMixingSeq` |
| Theorem 5.2 (usual mixing equivalence) | `Papers/arxiv_2405_06411/UsualMixing.lean` | `isUsualMixingSeq_innerBoundarySeq_of_isContracting`, `isUsualMixingSeq_innerBoundarySeq_iff_isContracting` |
| Proposition 6.1 (contracting non-ergodic counterexample) | `Papers/arxiv_2405_06411/Counterexample.lean` | `counterexampleSeq`, `isContractingInnerSeq_counterexampleSeq`, `tendsto_cesaro_pow_deriv_counterexampleSeq`, `not_isErgodicSeq_innerBoundarySeq_counterexampleSeq` |
| Corollary 6.2(i)–(iii) (examples and stochastic criteria) | `Papers/arxiv_2405_06411/Examples.lean` | `exists_mixing_subseq_of_not_summable`, `isMixingSeq_of_uniform_density_deriv_le`, `isErgodicSeq_of_tendsto_arg_irrational`, `ae_isErgodicSeq_of_iid_arg_nonAtomic` |
| Corollary 1.5 (mixing subsequence dichotomy) | `Papers/arxiv_2405_06411/Examples.lean` | `isContractingInnerSeq_iff_exists_mixing_subseq` |
| Theorem 1.6(i)–(ii) (recurrence and dense orbits) | `Papers/arxiv_2405_06411/Recurrence.lean` | `isRecurrentSeq_of_exists_ergodic_subseq`, `ae_denseRange_of_exists_ergodic_subseq`, `isRecurrentSeq_and_ae_denseRange_of_exists_ergodic_subseq` |

## Indexing Convention

In the source paper, sequences of inner functions $\{g_n\}_{n \ge 1}$ are indexed from $1$, so that $G_n = g_n \circ \cdots \circ g_1$ ($n \ge 1$) and $G_m^n = g_n \circ \cdots \circ g_{m+1}$ ($n > m \ge 0$). In Lean, sequences `g : ℕ → ℂ → ℂ` are $0$-indexed, so `innerCompSeq g n` denotes $g_{n-1} \circ \cdots \circ g_0$ (`innerCompSeq g 0 = id`) and `innerCompBlock g m n` denotes $g_{n-1} \circ \cdots \circ g_m$ for $m \le n$.
