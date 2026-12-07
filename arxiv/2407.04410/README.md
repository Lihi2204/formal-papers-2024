# Formalization of `arXiv:2407.04410v5`

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title:** *On the Existence of an Extremal Function for the Delsarte Extremal Problem*
- **Author:** Mita Dimpho Ramabulana
- **Source:** `arXiv:2407.04410v5` (`https://arxiv.org/abs/2407.04410`)
- **Upstream Source License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`)

## Overview and Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Mita Dimpho Ramabulana's paper *On the Existence of an Extremal Function for the Delsarte Extremal Problem* (`arXiv:2407.04410v5`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For any Hausdorff locally compact abelian (LCA) group $G$ equipped with a regular Haar measure $\mu$ and any closed neighborhood $\Omega \subseteq G$ of $0$ with $\mu(\Omega) < \infty$, the formalization establishes:

1. Convexity, uniform $L^\infty$/$L^1$/$L^2$ bounds, nonemptiness characterization ($0 \in \mathrm{int}(\Omega)$), and positivity of the Delsarte constant $\mathcal{D}_G(\Omega)$ over the Delsarte function class $\mathcal{G}_G(\Omega)$.
2. Reduction from a general LCA group $G$ to an open $\sigma$-compact subgroup $H \le G$ containing $\Omega$ with $\mathcal{D}_G(\Omega) = \mathcal{D}_H(\Omega)$ via trivial zero-extension (Hewitt–Ross Theorem 32.43(a)) and coset counting.
3. Existence of an extremal function $f \in \mathcal{G}_G(\Omega)$ with $\int_G f \, \mathrm{d}\mu = \mathcal{D}_G(\Omega)$ and compact-uniform approximation by a $\mathcal{D}_G(\Omega)$-extremal sequence on $\sigma$-compact LCA groups (via weak $L^2$ sequential compactness, Mazur's lemma, Sasvári's continuous modification theorem, Fatou's lemma, dominated convergence, and the Raikov–Sasvári compact-uniform convergence theorem).
4. Extension to arbitrary Hausdorff LCA groups, together with an explicit instantiation on $(\mathbb{R}, \mathrm{vol}, [-1, 1])$.

## Module Structure

All declarations in `Papers/arxiv_2407_04410/` reside in `namespace Papers.arxiv_2407_04410`:

| Module | Paper Section | Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2407_04410.lean`](Papers/arxiv_2407_04410/) | Root export | Barrel re-export of all paper modules |
| [`DelsarteClass.lean`](Papers/arxiv_2407_04410/DelsarteClass.lean) | Introduction & Preliminaries | Positive/negative parts (`posPart`, `negPart`), Delsarte class `delsarteClass`, Delsarte constant `delsarteConstant`, `IsExtremalFunction`, `IsExtremalSequence`, convexity (`delsarteClass_convex`), $L^1$/$L^2$ bounds, nonemptiness iff $0 \in \mathrm{int}(\Omega)$ |
| [`SubgroupReduction.lean`](Papers/arxiv_2407_04410/SubgroupReduction.lean) | Existence of an Extremal Function (Part 1) | Lemma 1 (`extendZero_mem_delsarteClass_of_isOpen`), Lemma 2 (`sigmaCompactSpace_addSubgroup_closure_iUnion`, `isOpen_addSubgroup_closure_iUnion`), Theorem 3 (`exists_isOpen_isSigmaCompact_addSubgroup_delsarteConstant_eq`) |
| [`SigmaCompactExistence.lean`](Papers/arxiv_2407_04410/SigmaCompactExistence.lean) | Existence of an Extremal Function (Part 2) | Lemma 4 (`norm_sub_addGroupConv_indicator_sq_le`), Lemma 5 (`tendstoUniformlyOn_addGroupConv_of_tendsto_weak_of_norm_le`), Theorem 6 (`tendstoUniformlyOn_of_tendsto_weak_L2`, `tendstoUniformlyOn_real_of_tendsto_weak_L2`), Lemma 7 (`exists_mem_convexHull_tendsto_of_tendsto_weak`), Theorem 8 (`exists_extremal_of_sigmaCompact`) |
| [`MainTheorem.lean`](Papers/arxiv_2407_04410/MainTheorem.lean) | Existence of an Extremal Function (Part 3) | Theorem 9 (`exists_extremal`) and concrete instantiation on $(\mathbb{R}, \mathrm{vol}, [-1, 1])$ (`exists_extremal_real_Icc`) |

Reusable LCA-group harmonic analysis prerequisites are formalized in `PaperLib/Analysis/PositiveDefiniteGroup/`:
- `CompactConvergence` (group convolution, Sasvári Theorem 1.4.3 / Lemma 1.5.1, Raikov–Sasvári Theorem 1.5.2, and modulated-tent sharpness witness)
- `SubgroupExtension` (zero-extension from open subgroups, Hewitt–Ross Theorem 32.43(a), and normalized indicator autocorrelations)
- `BochnerIntegralNonneg` (nonnegativity of Bochner integrals of integrable continuous positive-definite functions via Bochner's theorem)
- `IntegrallyPosDef` (integrally positive-definite functions and closure under weak $L^2$ limits)
- `ContinuousModification` (Sasvári Theorem 1.7.3 continuous modification via GNS construction)

## Source & Attribution

- **Title**: *On the Existence of an Extremal Function for the Delsarte Extremal Problem*
- **Author(s)**: Mita Dimpho Ramabulana
- **Copyright**: Copyright © 2024 Mita Dimpho Ramabulana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.04410 (`arXiv:2407.04410v5`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
