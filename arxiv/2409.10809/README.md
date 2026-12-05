# Consensus in Models for Opinion Dynamics with Generalized-Bias (`arXiv:2409.10809v1`)

Lean 4 formalization of Juan Paz, Camilo Rocha, Luis Tobón, and Frank Valencia, *Consensus in Models for Opinion Dynamics with Generalized-Bias* (`arXiv:2409.10809v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record four statement-level discrepancies identified in the compiled LaTeX source of Juan Paz, Camilo Rocha, Luis Tobón, and Frank Valencia, *Consensus in Models for Opinion Dynamics with Generalized-Bias* (`arXiv:2409.10809v1`), together with compiling counterexamples on genuine carriers in [`Errata.lean`](Papers/arxiv_2409_10809/Errata.lean) and amended theorems in [`Consensus.lean`](Papers/arxiv_2409_10809/Consensus.lean) and [`Expressiveness.lean`](Papers/arxiv_2409_10809/Expressiveness.lean).

### 1. Matrix-Associated Graph Edge Condition (`prelimapp.tex:15`, Definition `def.prelim.graph`)

- **Compiled source statement**: Definition `def.prelim.graph` (`prelimapp.tex:11-16`) defines the directed graph $G_{\mathbf{A}} = (V_{\mathbf{A}}, E_{\mathbf{A}})$ associated to a matrix $\mathbf{A} = [a_{ij}] \in \mathbb{R}^{N \times N}$ by $E_{\mathbf{A}} = \{(i, j) \mid a_{ij} = 1\}$, and Theorem `thm.prelim.redstcon` (`prelimapp.tex:24-27`) states that $\mathbf{A}$ is irreducible iff $G_{\mathbf{A}}$ is strongly connected.
- **Note**: For a general nonnegative matrix, the directed graph governing irreducibility has edges $(i, j)$ whenever $a_{ij} \neq 0$ (equivalently $a_{ij} > 0$), rather than $a_{ij} = 1$. Under the literal condition $a_{ij} = 1$, the irreducible row-stochastic matrix
  $$\mathbf{A} = \begin{bmatrix} 0.5 & 0.5 \\ 0.5 & 0.5 \end{bmatrix}$$
  has no edges in $G_{\mathbf{A}}$, so $G_{\mathbf{A}}$ is not strongly connected.
- **Formalization**:
  - Counterexample (`Errata.lean`): `Papers.arxiv_2409_10809.unitEntryQuiver_not_stronglyConnected_counterexample`.
  - Amended theorem (`Consensus.lean`): `Papers.arxiv_2409_10809.isIrreducible_iff_stronglyConnected_adjMatQuiver`, using `adjMatQuiver A` with edges $\{(i, j) \mid A_{i,j} \neq 0\}$.

### 2. Positive Self-Influence in DeGroot Consensus (`model.tex:140-146`, Theorem `consensus-degroot`)

- **Compiled source statement**: Theorem `consensus-degroot` (`model.tex:140-146`) states that the DeGroot model on an influence graph $G = (A, E, I)$ converges to consensus if (1) $G$ is strongly connected and (2) for each $i \in A$, $\overline{I_{j,i}} < 1$ for some $j \in A_i$.
- **Note**: Condition (2) requires only that each agent have at least two inbound neighbors, omitting the positive self-influence requirement $I_{i,i} > 0$ mentioned in the preceding prose (`model.tex:137`). On the strongly connected self-loop-free $4$-cycle $0 \leftrightarrow 1 \leftrightarrow 2 \leftrightarrow 3 \leftrightarrow 0$ with edge weights $0.5$, every agent has two inbound neighbors with normalized weight $0.5 < 1$, yet alternating opinions $[1, 0, 1, 0]$ and $[0, 1, 0, 1]$ swap at every step and never converge to consensus.
- **Formalization**:
  - Counterexample (`Errata.lean`): `Papers.arxiv_2409_10809.degroot_no_selfLoop_oscillation_counterexample`.
  - Amended theorem (`Consensus.lean`): `Papers.arxiv_2409_10809.degroot_consensus`, assuming positive self-influence `∀ i, 0 < G.weight i i`.

### 3. Primitivity of $\mathbf{A}(\mathbf{x}^t)$ at Consensual States (`consensus.tex:36-42`, Lemma `lem.consensus.primmat`)

- **Compiled source statement**: Lemma `lem.consensus.primmat` (`consensus.tex:36-42`) states unconditionally that for any generalized-bias model on a strongly connected graph $G$, the update matrix $\mathbf{A}(\mathbf{x}^t)$ is primitive for every $t > 0$.
- **Note**: Definition `def.model.genbias` (`model.tex:193-194`) requires $\alpha_{i,j}(\mathbf{x}) > 0$ only when $\mathbf{x}_i \neq \mathbf{x}_j$. When the trajectory is at a consensual state $\mathbf{x}^t = c\mathbf{1}$ (for example, when initialized at $\mathbf{x}^0 = (0.5, 0.5)$ with $\alpha_{i,j}(\mathbf{x}) = 0.5 |x_j - x_i|$), all off-diagonal entries of $\mathbf{A}(\mathbf{x}^t)$ vanish and $\mathbf{A}(\mathbf{x}^t) = \mathbf{I}_2$, which is not primitive.
- **Formalization**:
  - Counterexample (`Errata.lean`): `Papers.arxiv_2409_10809.not_isPrimitive_updateMatrix_counterexample`.
  - Amended theorem (`Consensus.lean`): `Papers.arxiv_2409_10809.isPrimitive_updateMatrix_of_pos`, assuming $\alpha_{i,j}(\mathbf{x}) > 0$ on every edge $(j, i) \in E$. (The main consensus theorem `consensus_of_isGeneralizedBiasModel` holds without this extra assumption because non-consensual states already have a disagreeing edge with strictly positive weight.)

### 4. Continuity of Difference Quotients in Expressiveness Inclusion (`expr.tex:51-54, 65-69`, Theorem `thm.expr.strictincl` Part (1))

- **Compiled source statement**: Theorem `thm.expr.strictincl` Part (1) (`expr.tex:51-54`) states that every disagreement-bias model whose disagreement bias functions $\beta_{i,j}$ are continuous and take values in $\mathbf{R}$ has the same update function as some generalized-bias model; its proof (`expr.tex:65-69`) sets $\alpha_{i,j}(\mathbf{x}) = \beta_{i,j}(x_j - x_i)/(x_j - x_i)$ for $x_j \neq x_i$ and $\alpha_{i,j}(\mathbf{x}) = 0$ for $x_j = x_i$, asserting that $\alpha_{i,j}$ is continuous.
- **Note**: Extending the difference quotient by $0$ at $d = 0$ introduces a discontinuity whenever $\lim_{d \to 0} \beta_{i,j}(d)/d \neq 0$ (even for linear $\beta_1(d) = 0.5 d$, where the limit is $0.5 \neq 0$), and for the continuous disagreement bias $\beta_2(d) = 0.5 d (1 + 0.5 \sin(1/d))$ (with $\beta_2(0) = 0$), the difference quotient oscillates between $0.25$ and $0.75$ near $0$, so no continuous generalized-bias factor $\alpha_{i,j}$ can realize the update on $[0, 1]^2$.
- **Formalization**:
  - Counterexamples (`Errata.lean`): `Papers.arxiv_2409_10809.zero_extension_biasFactor_not_continuous` and `Papers.arxiv_2409_10809.no_continuous_genBias_lift_counterexample`.
  - Amended theorems (`Expressiveness.lean`): `Papers.arxiv_2409_10809.expressiveness_inclusion_of_continuousQuotient` and `Papers.arxiv_2409_10809.expressiveness_inclusion_model`, assuming a continuous extension $q_{i,j}$ of $d \mapsto \beta_{i,j}(d)/d$ on $[-1, 1]$ with $q_{i,j}(0) < 1$.

### Additional Formalization Notes

- **Sign convention in `eq.inter.update` (`inter.tex:127`)**: The disagreement factor in `inter.tex:127` is printed as $(\mathbf{x}_i - \mathbf{x}_j)$ rather than $(\mathbf{x}_j - \mathbf{x}_i)$ as in Equation `eq.model.scalarmap` (`model.tex:185`) and Equation `eq.model.update` (`model.tex:113`). `IntergroupBias.lean` uses the standard attractive sign $(\mathbf{x}_j - \mathbf{x}_i)$ from `eq.model.scalarmap`.
- **Attractor definition (`prelimapp.tex:135-146`, Definition `def.prelim.attractor`)**: `Papers.arxiv_2409_10809.IsAttractor` (`Defs.lean`) faithfully translates Definition `def.prelim.attractor` (`IsInvariantSet sys U ∧ ∀ x ∈ U, Tendsto (fun n ↦ Metric.infDist (sys.evol n x) U) atTop (𝓝 0)`). Because condition (2) quantifies over $x \in U$ rather than a neighborhood of $U$, and condition (1) already ensures $\phi_n(x) \in U$ for every $n \in \mathbb{N}$ (so $\operatorname{dist}(\phi_n(x), U) = 0$ identically), `IsAttractor` collapses to `IsInvariantSet` (and is not used in any theorem of the formalization).
- **Witness scalar in `eq.expr.exttpos` (`expr.tex:90`, Theorem `thm.expr.strictincl` Part (2))**: In `Expressiveness.lean`, `Papers.arxiv_2409_10809.twoAgentAlpha` adjusts the leading scalar of `eq.expr.exttpos` from `2` to `9/5` (`1.8`). With scalar `2`, at $\mathbf{x} = (0.5, 0.5)$ one obtains $\alpha(0.5, 0.5) = 2 \cdot 0.5 \cdot 1 = 1$, which violates condition (3) ($\exists j \in A_i,\, \alpha_{i,j}(\mathbf{x}) < 1$) of Definition `def.model.genbias` (`IsGeneralizedBiasFactor`) on the symmetric two-agent graph; with `9/5`, `twoAgentAlpha` takes values in $[9/200, 9/10] \subset (0, 1)$ everywhere on $[0, 1]^2$ while preserving strict separation between $\mathbf{y} = [0, 0.2]$ (`369/1000`) and $\mathbf{z} = [0.5, 0.7]$ (`369/500`).

## Source & Attribution

- **Title**: *Consensus in Models for Opinion Dynamics with Generalized-Bias*
- **Author(s)**: Juan Paz, Camilo Rocha, Luis Tobón, Frank Valencia
- **Copyright**: Copyright © 2024 Juan Paz, Camilo Rocha, Luis Tobón, Frank Valencia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.10809 (`arXiv:2409.10809v1`); arXiv cs.SI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Axioms**: Every theorem in this formalization is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source Discrepancies**: Four statement-level discrepancies in `arXiv:2409.10809v1` are documented in `## Formalization Notes` with compiling counterexamples on genuine carriers in [`Errata.lean`](Papers/arxiv_2409_10809/Errata.lean) and sharp amended theorems in [`Consensus.lean`](Papers/arxiv_2409_10809/Consensus.lean) and [`Expressiveness.lean`](Papers/arxiv_2409_10809/Expressiveness.lean).
- **Six-Agent Intergroup Bias Case Study**: In Section 4 (`inter.tex`), Example `exa.inter.example` / Figure `fig.inter.time` illustrates the six-agent graph without self-loops numerically. Our formalization proves both that adding positive self-influence yields convergence to consensus (`sixAgentSelfLoopIntergroupModel_convergesToConsensus`) and that on the self-loop-free bipartite graph of Figure `fig.inter.graph` the trajectory enters an invariant period-2 oscillation from step `t = 9` onward and therefore does not converge to consensus (`sixAgentIntergroupModel_not_convergesToConsensus`).

## Module Map

| Module | Source Sections | Main Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2409_10809.lean`](Papers/arxiv_2409_10809/) | All | Root module importing all components below |
| [`Defs.lean`](Papers/arxiv_2409_10809/Defs.lean) | Section 3 (`model.tex`), Appendix A (`prelimapp.tex`) | `InfluenceGraph`, `OpinionState`, `OpinionModel`, `OpinionModel.ConvergesToConsensus`, `InfluenceGraph.degrootUpdate`, `InfluenceGraph.IsGeneralizedBiasFactor`, `InfluenceGraph.generalizedBiasUpdate`, `InfluenceGraph.updateMatrix`, `DiscreteDynamicalSystem`, `IsAttractor`, `discreteOmegaLimitSet` |
| [`Consensus.lean`](Papers/arxiv_2409_10809/Consensus.lean) | Section 3 (`model.tex`), Section 4 (`consensus.tex`), Appendix A (`prelimapp.tex`), Appendix B (`Proofs.tex`) | `InfluenceGraph.updateMatrix_mem_rowStochastic`, `InfluenceGraph.generalizedBiasUpdate_const`, `InfluenceGraph.isIrreducible_updateMatrix_of_pos`, `InfluenceGraph.isPrimitive_updateMatrix_of_pos`, `consensus_of_rowStochastic_update`, `consensus_of_isGeneralizedBiasModel`, `degroot_consensus`, `isIrreducible_iff_stronglyConnected_adjMatQuiver`, `twoByTwoStochasticMatrix_spec`, `logisticMap_twoCycle_spec` |
| [`Expressiveness.lean`](Papers/arxiv_2409_10809/Expressiveness.lean) | Section 4 (`expr.tex`) | `disagreementRegion`, `InfluenceGraph.IsDisagreementBiasFunction`, `InfluenceGraph.disagreementBiasUpdate`, `disagreementBias_consensus`, `expressiveness_inclusion_of_continuousQuotient`, `expressiveness_inclusion_model`, `expressiveness_strict_separation`, `expressiveness_strict_separation_model` |
| [`IntergroupBias.lean`](Papers/arxiv_2409_10809/IntergroupBias.lean) | Section 5 (`inter.tex`) | `progressiveSet`, `moderateSet`, `conservativeSet`, `intergroupAssessment`, `intergroupAssessment_eq_clamp`, `continuousOn_intergroupAssessment`, `intergroupBiasFactor`, `intergroupBiasUpdate`, `intergroupBiasModel_convergesToConsensus`, `intergroupBiasModel_convergesToConsensus_of_selfWeight_pos`, `sixAgentInfluenceGraph`, `sixAgentIntergroupModel`, `sixAgentSelfLoopIntergroupModel_convergesToConsensus`, `sixAgentIntergroupModel_not_convergesToConsensus` |
| [`Errata.lean`](Papers/arxiv_2409_10809/Errata.lean) | `prelimapp.tex`, `model.tex`, `consensus.tex`, `expr.tex` | `unitEntryQuiver_not_stronglyConnected_counterexample`, `degroot_no_selfLoop_oscillation_counterexample`, `not_isPrimitive_updateMatrix_counterexample`, `zero_extension_biasFactor_not_continuous`, `no_continuous_genBias_lift_counterexample` |
