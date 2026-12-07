# Activation functions enabling the addition of neurons and layers without altering outcomes (`arXiv:2410.12625`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Sergio López-Ureña, *"Activation functions enabling the addition of neurons and layers without altering outcomes"* (`arXiv:2410.12625`, DOI: `10.1016/j.cam.2025.116730`).

## Source & Attribution

- **Title**: *Activation functions enabling the addition of neurons and layers without altering outcomes*
- **Author(s)**: Sergio López-Ureña
- **Copyright**: Copyright © 2025 Sergio López-Ureña (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.12625 (`arXiv:2410.12625v2`); DOI: https://doi.org/10.1016/j.cam.2025.116730; *Journal of Computational and Applied Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, and network refinement algorithm in `refinable_NN.tex` (`arXiv:2410.12625`) is formalized unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry` placeholders.

## Module Overview

### Paper Modules (`namespace Papers.arxiv_2410_12625`)

- [`Papers/arxiv_2410_12625.lean`](Papers/arxiv_2410_12625/) — root export module importing all paper formalization leaves.
- [`Papers/arxiv_2410_12625/Basic.lean`](Papers/arxiv_2410_12625/Basic.lean) — Section 1 & Section 3.1 definitions and benchmarks: refinability (`IsRefinableWith`, `IsRefinable`), summing the identity (`SumsIdentityWith`, `SumsIdentityOn`), linear identity benchmarks, negative witnesses (`not_isRefinable_abs_add_sq`, `not_sumsIdentityOn_relu`), associated activations (`associatedActivation`), and single-layer multilayer perceptron operators (`layerOp`) over `TauCeti.Neuromanifold`.
- [`Papers/arxiv_2410_12625/NeuronSubdivision.lean`](Papers/arxiv_2410_12625/NeuronSubdivision.lean) — Section 2.1: function-preserving neuron splitting for a single neuron (`layerOp_comp_splitFirst`), an entire hidden layer (`layerOp_comp_splitAll`), and an arbitrary subset of neurons (`layerOp_comp_splitSubset`).
- [`Papers/arxiv_2410_12625/LayerInsertion.lean`](Papers/arxiv_2410_12625/LayerInsertion.lean) — Section 2.2: function-preserving pre-insertion (`layerOp_eq_comp_insertPre`) and post-insertion (`layerOp_eq_comp_insertPost`) of a hidden layer using activations that sum the identity, together with open-neighborhood scaling parameter selection (`exists_isOpen_subset_insertPreDomain`, `chooseBetaPre`, `exists_isOpen_subset_insertPostDomain`, `chooseBetaPost`).
- [`Papers/arxiv_2410_12625/SplineActivation.lean`](Papers/arxiv_2410_12625/SplineActivation.lean) — Section 1 spline examples and Section 3.1: spline activation functions `splineActivation d` ($\sigma_{B^d}$), support localization, $C^{d-1}$ regularity, odd symmetry, binomial refinability, monotonicity, identity-summing intervals, truncated-power closed forms, box-window convolution recurrence, derivatives, explicit degree-$1$ and degree-$2$ formulas, and backpropagation derivative identities (`prop_backpropagation`).
- [`Papers/arxiv_2410_12625/SubdivisionActivation.lean`](Papers/arxiv_2410_12625/SubdivisionActivation.lean) — Section 3.2: Laurent-series convolution identities (`lem:tecnico`), properties of activation functions constructed from basic limit functions of convergent binary subdivision schemes (`thm_sigma_properties`), and step-sequence subdivision limit approximation.
- [`Papers/arxiv_2410_12625/NetworkChain.lean`](Papers/arxiv_2410_12625/NetworkChain.lean) — Appendix A network representation: `ChainParams`, `evalChain`, `evalChainPrefix`, continuity of forward prefixes, and realization bridges to `TauCeti.Neuromanifold.MLPSpec`.
- [`Papers/arxiv_2410_12625/NetworkGrowLayer.lean`](Papers/arxiv_2410_12625/NetworkGrowLayer.lean) — Appendix A Algorithm 1 (`alg_grow_layer`): end-to-end network widening (`growLayerWidth`, `growLayerParams`, `evalChain_growLayer`, `mlpspec_realize_growLayer`).
- [`Papers/arxiv_2410_12625/NetworkInsertLayer.lean`](Papers/arxiv_2410_12625/NetworkInsertLayer.lean) — Appendix A Algorithms 2 and 3 (`alg_insert_layer_pre`, `alg_insert_layer_post`): end-to-end pre-insertion and post-insertion with training-set and open-neighborhood preservation (`evalChain_insertLayerPre_training`, `evalChain_insertLayerPost_training`, `mlpspec_realize_insertLayerPre`, `mlpspec_realize_insertLayerPost`).

### Supporting Library Modules (`PaperLib/NumericalAnalysis/Subdivision/`)

- [`PaperLib/NumericalAnalysis/Subdivision/Laurent.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/Subdivision/Laurent.lean) — Laurent polynomial symbols of finitely supported integer masks, unit evaluations, $(1 + z)$-factorization and support contraction, formal bilateral Laurent series, dyadic upsampling, and discrete Heaviside step series.
- [`PaperLib/NumericalAnalysis/Subdivision/CardinalBSpline.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/Subdivision/CardinalBSpline.lean) — univariate cardinal B-splines $\phi_{B^d}$, box-convolution recurrence, Cox–de Boor bridge, Schoenberg–Curry truncated-power expansion, $C^{d-1}$ regularity, open support $(0, d + 1)$, reflection symmetry, two-scale binomial refinement, and Marsden polynomial reproduction.
- [`PaperLib/NumericalAnalysis/Subdivision/Scheme.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/Subdivision/Scheme.lean) — stationary binary subdivision operators on $\ell^\infty(\mathbb{Z})$, difference schemes, uniform dyadic convergence, basic limit function expansion, two-scale refinability, Dyn–Levin necessary conditions, monotonicity preservation, and convergence of the degree-$d$ cardinal B-spline subdivision scheme for $d \ge 1$.
