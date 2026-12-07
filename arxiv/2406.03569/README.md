# Formalization of `arXiv:2406.03569`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All source locations refer to the compiled LaTeX of `main.tex`
(`arXiv:2406.03569`). Compiling counterexamples on duplicate-free Euclidean meshes in `ℝ` with
strictly unique nearest neighbours are provided in `Papers/arxiv_2406_03569/Errata.lean`.

### 1. Omitted Hidden-Layer Weight-Norm Product in Section 5.1.3 (Mapper Error Bound)

- **Source location**: Section 5.1.3 (`main.tex`, line 536) vs. Appendix A.7 (`subsec:error_mapper`,
  line 1186).
- **Note**: In Section 5.1.3, the multi-layer mapper super-/sub-resolution error bound is
  written as
  $$|\operatorname{map}(\boldsymbol{\mu})_i - \operatorname{enc}^{\mathcal{M}_o \to \mathcal{M}_n}(\mathbf{u}_{\mathcal{M}_n})_i| \le \alpha + \delta C^{P+1} \|\mathbf{W}^e\|_\infty,$$
  omitting the hidden-layer operator-norm product $\prod_{p=1}^P \|\mathbf{W}^{(p)}\|_\infty$
  that appears in the Appendix A.7 derivation (line 1186). For $P = 0$ the two expressions agree,
  but for $P \ge 1$ the display inequality in Section 5.1.3 does not hold when
  $\prod_{p=1}^P \|\mathbf{W}^{(p)}\|_\infty > 1$.
- **Counterexample**: `Papers.arxiv_2406_03569.erratum_mapper_bound_missing_hidden_prod`
  (`Errata.lean`), with $P = 1$, $\mathbf{W}^e = [1]$, $\mathbf{W}^{(1)} = [2]$, $\sigma = \mathrm{id}$
  ($C = 1$), $\alpha = 0$, $\delta = 1$, yielding actual error $2 > 1$.
- **Formalized statement**: `Papers.arxiv_2406_03569.gfn_mapper_error_bound` (`ErrorBounds.lean`),
  establishing the Appendix A.7 bound
  $\alpha + \delta C^{P+1} \|\mathbf{W}^e\|_\infty \prod_{p=1}^P \|\mathbf{W}^{(p)}\|_\infty$
  (and the sharper entrywise form `gfn_mapper_error_bound_entrywise`).

### 2. Omitted Hidden-Layer Weight-Norm Product in Section 5.1.4 (Autoencoder Error Bound)

- **Source location**: Section 5.1.4 (`main.tex`, line 548) vs. Appendix A.8 (`subsec:error_autoenc`,
  line 1238).
- **Note**: In Section 5.1.4, the multi-layer autoencoder error bound is written as
  $$|u(x_{i_{\mathcal{M}_n}}) - \operatorname{dec}^{\mathcal{M}_o \to \mathcal{M}_n}(\operatorname{enc}^{\mathcal{M}_o \to \mathcal{M}_n}(\mathbf{u}_{\mathcal{M}_n}))_{i_{\mathcal{M}_n}}| \le \beta + \delta + \delta C^{Q+1} \|\mathbf{W}^d\|_\infty \|\mathbf{W}^e\|_\infty,$$
  omitting the factor $\prod_{p=1}^Q \|\mathbf{W}^{(p)}\|_\infty$ present in Appendix A.8
  (line 1238). For $Q \ge 1$, the Section 5.1.4 display inequality fails when
  $\prod_{p=1}^Q \|\mathbf{W}^{(p)}\|_\infty > 1$.
- **Counterexample**: `Papers.arxiv_2406_03569.erratum_autoencoder_bound_missing_hidden_prod`
  (`Errata.lean`), with $Q = 1$, $\mathbf{W}^e = [1]$, $\mathbf{W}^{(1)} = [4]$,
  $\mathbf{W}^d = [1]$, $\sigma = \mathrm{id}$ ($C = 1$), $\beta = 0$, $\delta = 1$, yielding
  actual error $3 > 2$.
- **Formalized statement**: `Papers.arxiv_2406_03569.gfn_autoencoder_error_bound`
  (`ErrorBounds.lean`), establishing the Appendix A.8 bound
  $\beta + \delta + \delta C^{Q+1} \|\mathbf{W}^d\|_\infty \|\mathbf{W}^e\|_\infty \prod_{p=1}^Q \|\mathbf{W}^{(p)}\|_\infty$
  (and the sharper entrywise form `gfn_autoencoder_error_bound_entrywise`).

### 3. Auxiliary-Mesh Transition $\mathcal{M} \to \mathcal{M}_n$ Need Not Be Agglomerative

- **Source location**: Section 4.2.3 (`main.tex`, lines 443–463) and Appendix A.5
  (`app:gfn_decomp`, line 1078).
- **Note**: The algebraic two-step decomposition proved in Appendix A.5 — applying the
  expansive update formula from $\mathcal{M}_o$ to the auxiliary mesh $\mathcal{M}$ followed by
  the agglomerative update formula (`eq:gfn_agg`) from $\mathcal{M}$ to $\mathcal{M}_n$ — is exact
  and equals $\operatorname{GFN}^{\mathcal{M}_o \to \mathcal{M}_n}$ (proved in
  `Decomposition.lean`), and $\mathcal{M}_o \to \mathcal{M}$ is genuinely expansive. However,
  describing the decomposition as a composition of an expansive transform and an agglomerative
  transform does not mean that the mesh pair $\mathcal{M} \to \mathcal{M}_n$ satisfies the
  agglomerative condition (`eq:agg`, line 407) or that composing two general GFN transforms
  $\operatorname{GFN}^{\mathcal{M} \to \mathcal{M}_n} \circ \operatorname{GFN}^{\mathcal{M}_o \to \mathcal{M}}$
  reproduces $\operatorname{GFN}^{\mathcal{M}_o \to \mathcal{M}_n}$.
- **Counterexample**: `Papers.arxiv_2406_03569.erratum_auxMesh_not_agglomerative` and
  `Papers.arxiv_2406_03569.erratum_auxMesh_gfn_comp_ne` (`Errata.lean`), on tie-free 1D meshes
  $\mathcal{M}_o = \{0\}$ and $\mathcal{M}_n = \{1, 7/5\}$, where $\mathcal{M} = \{0, 7/5\}$ has
  nearest neighbour $7/5 \leftarrow_{\mathcal{M}} 1$ ($2/5 < 1$) while $7/5 \rightarrow_{\mathcal{M}_n} 7/5 \ne 1$,
  and $\operatorname{GFN}^{\mathcal{M} \to \mathcal{M}_n}(\operatorname{GFN}^{\mathcal{M}_o \to \mathcal{M}}(\mathbf{W}^e))_{0,0} = 3/4 \ne 1/2 = \operatorname{GFN}^{\mathcal{M}_o \to \mathcal{M}_n}(\mathbf{W}^e)_{0,0}$.
- **Formalized statement**: `Papers.arxiv_2406_03569.gfnEncLayer_eq_agglomerative_comp_expansive`,
  `gfnDecLayer_eq_agglomerative_comp_expansive`, and `gfnAlgo_eq_gfn` (`Decomposition.lean`),
  stating the exact algebraic composition of `expansive*` followed by `agglomerative*`.

### 4. Overwrite vs. Accumulation in Algorithm 2 (`Agglomerate`)

- **Source location**: Algorithm 2 (`\label{alg:gfn_agglomerate}`, `main.tex`, line 430) vs.
  `\label{eq:gfn_agg}` (line 413).
- **Note**: Line 430 of Algorithm 2 writes
  $\tilde{\mathbf{W}}^e[:, j_{\mathcal{M}_n}] \gets \mathbf{W}^e[:, i_{\mathcal{M}_o}]$, which
  overwrites column $j_{\mathcal{M}_n}$ instead of adding $\mathbf{W}^e[:, i_{\mathcal{M}_o}]$ to
  the running sum $\sum_{k_{\mathcal{M}_o} \rightarrow j_{\mathcal{M}_n}} W^e_{i k_{\mathcal{M}_o}}$
  defined in `eq:gfn_agg` (line 413).
- **Counterexample**: `Papers.arxiv_2406_03569.erratum_algorithm2_literal_overwrite`
  (`Errata.lean`), on tie-free agglomerative 1D meshes $\mathcal{M}_o = \{0, 3/2\}$ and
  $\mathcal{M}_n = \{1\}$ with $\mathbf{W}^e = [1, 2]$, where the literal overwrite yields $2$
  instead of $1 + 2 = 3$.
- **Formalized statement**: `Papers.arxiv_2406_03569.agglomerateAlgo_eq_agglomerative` and
  `agglomerateAlgo_eq_gfn` (`Transforms.lean`), using incremental addition
  $\tilde{\mathbf{W}}^e[:, j_{\mathcal{M}_n}] \gets \tilde{\mathbf{W}}^e[:, j_{\mathcal{M}_n}] + \mathbf{W}^e[:, i_{\mathcal{M}_o}]$.

## Source & Attribution

- **Title**: *GFN: A graph feedforward network for resolution-invariant reduced operator learning in multifidelity applications*
- **Author(s)**: Oisín M. Morrison, Federico Pichi, Jan S. Hesthaven
- **Copyright**: Copyright © 2024 Oisín M. Morrison, Federico Pichi, Jan S. Hesthaven (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03569 (`arXiv:2406.03569v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algorithmic equivalences, structural
theorems, super-/sub-resolution error bounds, neural-operator integral recasting, and adaptive
master-mesh properties from **Sections 4, 5, 6, and Appendix A** of `arXiv:2406.03569`, proved
entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero external axiom pillars.

**Out of scope**: Sections 1–3 provide expository background on intrusive/non-intrusive reduced
order models and resolution-invariant methods, and Section 7 + Appendix B report empirical
finite-element simulation benchmarks (Graetz, advection-dominated, and Stokes problems); these
expository and empirical sections contain no mathematical theorems and are not formalized.

Four statement discrepancies discovered during formalization (the omitted hidden-layer weight
norm products in Sections 5.1.3–5.1.4 vs. Appendices A.7–A.8, the non-agglomerativity of the
auxiliary mesh transition $\mathcal{M} \to \mathcal{M}_n$ in Section 4.2.3 / Appendix A.5, and
the overwrite-vs-sum slip in Algorithm 2 line 430) are documented in
`## Formalization Notes` with compiling counterexamples in [`Errata.lean`](Papers/arxiv_2406_03569/Errata.lean) and
verified amended statements in [`Transforms.lean`](Papers/arxiv_2406_03569/Transforms.lean),
[`Decomposition.lean`](Papers/arxiv_2406_03569/Decomposition.lean), and [`ErrorBounds.lean`](Papers/arxiv_2406_03569/ErrorBounds.lean).

## Module Overview

All declarations live inside `namespace Papers.arxiv_2406_03569` and are built directly on
Mathlib metric spaces, `Matrix.linftyOpNormedAddCommGroup`, `LipschitzWith`, Bochner integration
(`MeasureTheory`), and `NeuralNetwork.AffineLayer` / `NeuralNetwork.ANNChain`.

| Source section | Lean module | Main formalized results |
|:--- |:--- |:--- |
| §4 (`sec:GFN`), §4.1–4.2.2 | [`Mesh.lean`](Papers/arxiv_2406_03569/Mesh.lean) | `Mesh`, `IsNearestIn`, arrow relations (`LeftArrow`, `RightArrow`, `EitherArrow`, `BothArrow`), unique nearest neighbours, `IsExpansive`/`IsAgglomerative` duality, general/expansive/agglomerative GFN weight & bias transforms (`gfn*`, `expansive*`, `agglomerative*`), self-transform identity. |
| §4.1, §5 (`sec:GFN-ROM`), App. A.1 (`app:mult_layers`) | [`Autoencoder.lean`](Papers/arxiv_2406_03569/Autoencoder.lean) | `matLinftyNorm`, `HiddenStack`, multi-layer `GFNAutoencoder`, `gfnEncode`/`gfnDecode`/`gfnAutoencode`, `GFNAutoencoder.realize_toANNChain` bridge to `NeuralNetwork.ANNChain`, GFN-ROM losses (`reconLoss`, `mapLoss`, `totalLoss`). |
| §4.2.1–4.2.3, §5.1.1, App. A.2–A.4, Algs. 1–2 | [`Transforms.lean`](Papers/arxiv_2406_03569/Transforms.lean) | Expansive & agglomerative simplifications (`gfnEncLayer_eq_expansive`, `gfnDecLayer_eq_expansive`, `gfnEncLayer_eq_agglomerative`, `gfnDecLayer_eq_agglomerative`), hierarchical subsets (`isExpansive_of_nodes_subset`, `isAgglomerative_of_nodes_subset`), bijective reduction (`nnEquivOfExpansiveAgglomerative`), self-consistency (`gfnEncLayer_self_consistent`, `gfnDecLayer_self_consistent`), correctness of Algorithms 1–2 (`expandAlgo_eq_gfn`, `agglomerateAlgo_eq_gfn`). |
| §4.2.3 (`eq:master_mesh`, `alg:gfn_general`), §6.2 (`sec:adaptive_training`, `alg:gfn_train`), App. A.5 | [`Decomposition.lean`](Papers/arxiv_2406_03569/Decomposition.lean) | Auxiliary mesh `auxMesh`, cardinality bijections, exact two-step decomposition (`gfnEncLayer_eq_agglomerative_comp_expansive`, `gfnDecLayer_eq_agglomerative_comp_expansive`, `gfnAlgo_eq_gfn`), adaptive master-mesh monotonicity, expansivity, lossless self-consistency, and size bounds vs. naive union. |
| §5.1.2–5.1.4, App. A.6–A.8, §5 losses | [`ErrorBounds.lean`](Papers/arxiv_2406_03569/ErrorBounds.lean) | Single- and multi-layer super-/sub-resolution error bounds for GFN-ROM (`gfn_rom_error_bound`), mapper (`gfn_mapper_error_bound_entrywise`, `gfn_mapper_error_bound`), and autoencoder (`gfn_autoencoder_error_bound_entrywise`, `gfn_autoencoder_error_bound`), plus loss nonnegativity, vanishing criteria, and pointwise-to-$L^2$ bounds. |
| §5.2.2 (`subsec:nos` link) | [`NeuralOperator.lean`](Papers/arxiv_2406_03569/NeuralOperator.lean) | Voronoi partition integral operator recasting of the expansive GFN encoder (`noEncoder_eq_sum_voronoi_avg`, `noEncoder_discrete_eq_gfnEncode0`) and decoder (`noDecoder_eq_affine`, `noDecoder_eval_eq_gfnDecodeLast`), plus a concrete `(ℝ, volume)` joint non-vacuity witness (`noWitness_joint_nonvacuity`). |
| Discrepancies & non-vacuity | [`Errata.lean`](Papers/arxiv_2406_03569/Errata.lean) | Compiling Euclidean counterexamples for all four statement discrepancies in `## Formalization Notes` and a concrete multi-layer (`P = 1, Q = 2`) intended-domain joint non-vacuity witness (`multilayer_euclidean_joint_nonvacuity`). |
| Root export | [`../arxiv-2406.03569.lean`](Papers/arxiv_2406_03569/) | Imports and re-exports all seven modules. |
