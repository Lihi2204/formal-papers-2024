# A Convergence Not Metrizable (`arXiv:2410.12792v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luis David Rivera, *A convergence not metrizable* (`arXiv:2410.12792v2`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

No mathematical discrepancies were found in the compiled statements of Luis David Rivera, *A convergence not metrizable* (`A_convergence_not_metrizable.tex`, `arXiv:2410.12792v2`).

### Minor Convention Alignments

1. **Terminology spelling**: The source text spells the defined property *"strongly second contable"* (`A_convergence_not_metrizable.tex`, lines 92–93, 97, 105, 117). The Lean formalization uses the standard English spelling `Papers.arxiv_2410_12792.IsStronglySecondCountable`.
2. **Indexing of $\mathbb{N}$**: The preprint sets $\mathbb{N} := \{1, 2, 3, \ldots\}$ (`A_convergence_not_metrizable.tex`, line 75), whereas Lean's `ℕ` starts at $0$. Shifting indices by $1$ leaves sequential convergence (`Filter.atTop`) unchanged, and the separation radius bound $\frac{1}{p} < \delta$ (`A_convergence_not_metrizable.tex`, line 168) is written `((p : ℝ) + 1)⁻¹ < δ` for `p : ℕ` so that the denominator is strictly positive for all `p : ℕ`.

## Source & Attribution

- **Title**: *A convergence not metrizable*
- **Author(s)**: Luis David Rivera
- **Copyright**: Copyright © 2025 Luis David Rivera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.12792 (`arXiv:2410.12792v2`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, examples, intermediate proof constructions, and the main non-metrizability theorem in `A_convergence_not_metrizable.tex` (`arXiv:2410.12792v2`):

- **Strongly second countable spaces** (`Papers.arxiv_2410_12792.IsStronglySecondCountable` in `Papers/arxiv_2410_12792/Defs.lean`): topological (in particular, metric) spaces $M$ possessing a countable dense subset $D \subseteq M$ whose complement $M \setminus D$ is also dense.
- **Structural properties and `ℝ` witness** (`Papers/arxiv_2410_12792/Defs.lean`):
  - `IsStronglySecondCountable.infinite` and `IsStronglySecondCountable.exists_injective_enumeration`: any nonempty $T_1$ (in particular, metric) strongly second countable space is infinite and admits an injective enumeration $e : \mathbb{N} \to M$ whose range is dense and co-dense.
  - `isStronglySecondCountable_real`: $\mathbb{R}$ is strongly second countable, witnessed by $\mathbb{Q}$ and $\mathbb{R} \setminus \mathbb{Q}$.
  - `exists_nontrivial_pathComponent_iff` and `exists_nontrivial_pathComponent_real`: equivalence between having a non-unitary path-component and having two distinct points joined by a continuous path, verified on $\mathbb{R}$.
- **Intermediate constructions and main proposition** (`Papers/arxiv_2410_12792/NonMetrizable.lean`):
  - `stepIndicator` and `not_continuousAt_stepIndicator`: the piecewise indicator $\varphi : M \to N$ taking distinct values $a \neq b$ on $D$ and $M \setminus D$ is discontinuous at every point of $M$.
  - `finitePrefixApprox` and `tendsto_finitePrefixApprox`: the finite-prefix functions $\varphi_n$ supported on $\{x_0, \ldots, x_n\}$ converge pointwise to $\varphi$.
  - `exists_continuous_tendsto_singleton_approx`, `exists_pairwiseDisjoint_ball_radius`, and `exists_continuous_tendsto_finitePrefixApprox`: Urysohn's lemma and a continuous path $\psi : [0, 1] \to N$ joining $b$ to $a$ yield sequences of continuous maps $f_m^n \in C(M, N)$ converging pointwise to $\varphi_n$ (both for the single-point $n = 1$ case and for general $n$).
  - `mem_closure_continuousFunSet_of_tendsto_pointwise` and `isBaireClassOne_of_mem_closure_continuousFunSet`: under a metric $d$ on $M \to N$ whose sequential convergence agrees with pointwise convergence, $\varphi$ lies in the $d$-closure of $C(M, N)$ and is therefore of Baire class one (`IsBaireClassOne`).
  - `isMeagre_setOf_not_continuousAt` and `not_isMeagre_univ_of_baireSpace`: the discontinuity set of a Baire class one map into a pseudometrizable space is meagre in $M$ (Lima, *Elementos de Topologia Geral*, Ch. VI, Prop. 15), contradicting the Baire Category Theorem on a nonempty complete metric space $M$.
  - `not_exists_metric_tendsto_iff_pointwise` and `not_exists_metric_tendsto_iff_pointwise_real`: main non-metrizability proposition for $\mathcal{F}(M, N) = (M \to N)$ and its unconditional specialization to $\mathbb{R} \to \mathbb{R}$.

## Files

- `Papers/arxiv_2410_12792.lean`: root module exporting `Defs` and `NonMetrizable`.
- `Papers/arxiv_2410_12792/Defs.lean`: strongly second countable spaces, enumeration properties, path-component characterization, and $\mathbb{R}$ examples.
- `Papers/arxiv_2410_12792/NonMetrizable.lean`: Urysohn approximations, Baire class one generic continuity, main non-metrizability theorem, and $\mathbb{R} \to \mathbb{R}$ corollary.
- `## Formalization Notes`: formalization notes on source conventions (`arXiv:2410.12792v2`).
