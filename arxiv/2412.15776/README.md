# Identifying Self-Amplifying Hypergraph Structures through Mathematical Optimization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Víctor Blanco, Gabriel González, and Praful Gagrani, *Identifying
Self-Amplifying Hypergraph Structures through Mathematical Optimization* (`arXiv:2412.15776v2`).

## Formalization Notes

This section records compiled mathematical statement discrepancies identified in Blanco, González,
and Gagrani, *Identifying Self-Amplifying Hypergraph Structures through Mathematical Optimization*
(`arXiv:2412.15776v2`), together with compiling counterexamples on `MultiDirectedHypergraph` and
the sharp amended statements formalized under standard Lean axioms. In the compiled preprint,
`lemma` shares the `[theorem]` counter with `theorem`, so Lemmas 1–3 in Section 2.2 are followed by
compiled Theorems 4, 5, and 6 in Sections 2.2, 3, and 4.2, respectively.

### 1. Running Example of Figure 1 (Section 2.1)

- **Compiled statement (`arXiv:2412.15776v2`)**: For the three-node, three-hyperarc hypergraph of
  Figure 1 with net incidence matrix
  $\mathbb{Q} = \begin{pmatrix} -2 & -1 & 3 \\ 1 & -1 & 0 \\ 0 & 1 & -1 \end{pmatrix}$,
  Section 2.1 evaluates $\mathbb{Q}(1, 2, 1)^\top$ as $(3, -1, 1)^\top$, and states that the
  hypergraph is minimally self-amplifying on its full node set $\{A, B, C\}$, citing the intensity
  vector $\mathbf{x} = (0, 0, 1)^\top$ with $\mathbb{Q}\mathbf{x} = (3, 0, -1)^\top$ and summing
  the three entries to $2 > 0$.
- **Note**: In fact $\mathbb{Q}(1, 2, 1)^\top = (-1, -1, 1)^\top$, and the strictly positive
  weight vector $y = (1, 2, 3)^\top$ satisfies $y^\top \mathbb{Q} = (0, 0, 0)$. By conservation
  duality, no nonnegative intensity vector can yield strictly positive net flow on all three nodes
  simultaneously (nor does $\mathbf{x} = (0, 0, 1)^\top$ satisfy $\mathbf{x} > 0$ or
  $(\mathbb{Q}\mathbf{x})_v > 0$ for all $v$). Hence on the full node set, the Maximal Amplification
  Factor equals $1$ and the hypergraph is not self-amplifying.
- **Counterexample and formalization**:
  - `Papers.arxiv_2412_15776.maxAmpFactor_cycleWitness_univ` and
    `Papers.arxiv_2412_15776.not_isSelfAmplifying_cycleWitness_univ`
    (`Papers/arxiv_2412_15776/AmplificationCharacterization.lean`) prove
    `maxAmpFactor cycleWitness Finset.univ = 1` and
    `¬ IsSelfAmplifying cycleWitness cycleWitness Finset.univ`.
  - `Papers.arxiv_2412_15776.isSelfAmplifying_cycleWitness_pair` proves that `cycleWitness` is
    self-amplifying on the proper subset $\{0, 2\}$ (representing $\{A, C\}$) and that the
    arc-induced subhypergraph `cycleWitness.induceArcs {1, 2}` is minimally self-amplifying on
    $\{0, 2\}$ with $1 < \alpha < \infty$.

### 2. Converse Self-Sufficiency in Lemma 3 and Theorem 4(2) Parenthetical (Section 2.2)

- **Compiled statement (`arXiv:2412.15776v2`)**: Lemma 3 asserts that if
  $0 < \alpha(\mathcal{H}', \mathcal{M}) < \infty$ (under the standing Section 2.2 hypotheses
  $\mathcal{H}' \subseteq \mathcal{H}$ and $\emptyset \neq \mathcal{M} \subset \mathcal{N}'$), then
  $\mathcal{H}'$ is entity-self-sufficient on $\mathcal{M}$; the accompanying proof and the
  parenthetical remark in Theorem 4(2) (*"self-sufficient (i.e.,
  $0 < \alpha(\mathcal{H}', \mathcal{M}) < \infty$)"*) further treat
  $0 < \alpha(\mathcal{H}', \mathcal{M}) < \infty$ as guaranteeing hyperarc self-sufficiency.
- **Note**: When $|\mathcal{M}| \ge 2$, the infimum over $v \in \mathcal{M}$ masks individual
  nodes or hyperarcs that fail self-sufficiency:
  1. *Entity self-sufficiency*: if one node $v_0 \in \mathcal{M}$ has zero input multiplicity and
     positive output multiplicity (ratio $+\infty$) while another node $v_1 \in \mathcal{M}$ has
     finite ratio $2$, then $\alpha(\mathcal{H}', \mathcal{M}) = 2 \in (0, \infty)$ even though
     $v_0$ is not consumed by any hyperarc.
  2. *Hyperarc self-sufficiency*: an additional waste hyperarc targeting only
     $\mathcal{N}' \setminus \mathcal{M}$ (zero output multiplicity in $\mathcal{M}$), or a food
     hyperarc sourced only from $\mathcal{N}' \setminus \mathcal{M}$ (zero input multiplicity in
     $\mathcal{M}$) whose outputs boost only a proper subset of $\mathcal{M}$, leaves
     $\alpha(\mathcal{H}', \mathcal{M}) = 2 \in (0, \infty)$ while violating $(A^a)$.
- **Counterexamples & adjusted formulations** (`Papers/arxiv_2412_15776/AmplificationCharacterization.lean`):
  - Counterexamples: `exists_counterexample_lemma_autonomous_entity` (3 nodes, 1 arc,
    $M = \{0, 1\} \subset \{0, 1, 2\}$, $\alpha = 2$),
    `exists_counterexample_arcSelfSufficient_zero_tgt`, and
    `exists_counterexample_arcSelfSufficient_zero_src`.
  - Adjusted formulations: unconditional singleton converses
    `isEntitySelfSufficient_singleton_of_pos_and_lt_top` and
    `isSelfSufficient_singleton_of_pos_and_lt_top`; general $|\mathcal{M}| \ge 1$ converses
    `isEntitySelfSufficient_of_exists_pos_inFlow_outFlow`,
    `isEntitySelfSufficient_of_pos_maxAmpFactor_and_inMult`, and
    `isArcSelfSufficient_of_lt_top_of_forall_outMult_pos`; and Theorem 4(2) stated directly from
    explicit `IsSelfSufficient H' M` and `1 < maxAmpFactor H' M`
    (`isSelfAmplifying_of_isSelfSufficient_and_one_lt_maxAmpFactor`).

### 3. Auxiliary MILP Constraint in Algorithm 2 (Section 4.2)

- **Compiled statement (`arXiv:2412.15776v2`)**: In Section 4.2 (Algorithm 2 and the preceding
  auxiliary subproblem display), the auxiliary subproblem maximizes $\rho \ge 0$ subject to
  $\rho \le (\mathbb{T}\mathbf{x})_v y_v - \alpha_{\mathrm{it}} (\mathbb{S}\mathbf{x})_v y_v$
  for **all** $v \in \mathcal{N}$ and $(\mathbf{x}, y) \in \mathcal{X}$, terminating with optimality
  when $\rho = 0$. (Algorithm 2's termination block also writes
  $\mathcal{A}' = \{a \in \mathcal{A} : x_a \ge 0\}$ rather than $x_a > 0$ as in Section 4.1.)
- **Note**: Whenever a feasible candidate omits at least one node $v \in \mathcal{N}$
  ($y_v = 0$), the $v$-th inequality simplifies to $\rho \le 0$. Combined with $\rho \ge 0$, every
  proper-subset candidate is forced to have $\rho = 0$. Consequently, if the full network admits no
  improvement over $\alpha_{\mathrm{it}}$ (even when a proper subhypergraph attains a strictly
  larger amplification factor), the literal auxiliary subproblem has optimal value $\rho^* = 0$ and
  terminates prematurely at a suboptimal value.
- **Counterexample & adjusted formulation** (`Papers/arxiv_2412_15776/OptimalSubhypergraphs.lean`):
  - Counterexamples: `alg3LiteralAux_rho_eq_zero_of_proper_subset` (collapse to $\rho = 0$ on any
    proper subset) and `exists_counterexample_alg3_literal_aux` on `MultiDirectedHypergraph.cycleWitness`
    with $\Delta = 4$, initialized at $\mathbf{x}_0 = (1, 1, 1)$, $y_0 = (1, 1, 1)$, $\alpha_0 = 1$:
    every feasible solution of the literal auxiliary subproblem has $\rho = 0$, whereas
    $\mathbf{x}^* = (0, 3, 2)$, $y^* = (1, 0, 1)$ is MINLP-feasible with $\alpha = 3/2 > 1$.
  - Adjusted formulation: evaluating the Dinkelbach residual strictly over the selected active nodes
    $\mathcal{M}(y) = \{v \in \mathcal{N} : y_v = 1\}$ (`jointResidual`, corresponding in MILP form
    to a big-$M$ deactivation on $y_v = 0$) restores exact $\rho = 0$ optimality
    (`jointResidual_eq_zero_iff_eq_optMINLPVal`), global q-linear contraction
    (`sub_jointAmpObj_le_pow_mul_of_isAlg3Seq`, `tendsto_jointAmpObj_of_isAlg3Seq`), and
    finite-set termination (`alg3_finite_termination_on_finset`).

### 4. Non-Amplifying Node Partition and One-Sided Arc-Zeroing Constraint (Section 4.3)

- **Compiled statement (`arXiv:2412.15776v2`)**:
  1. Section 4.3 sets $\mathcal{N}^-$ to the union of source and non-amplifying nodes, defines
     $\mathcal{N}^+ := \mathcal{N}' \setminus (\mathcal{M} \cup \mathcal{N}^-)$, and identifies
     $\mathcal{N}^+$ with the sink nodes (claiming all nodes in $\mathcal{N}^+$ are sink and
     strictly amplifying nodes).
  2. Under *"Subhypergraphs with specific non-amplifying nodes"* in Section 4.3, to enforce that a
     desired subset $\mathcal{B} \subset \mathcal{N}$ consists of non-amplifying nodes (defined as
     nodes in $\mathcal{N}' \setminus \mathcal{M}$ appearing in at least one source and at least one
     target of $\mathcal{A}'$ with $\sum_{a \in \mathcal{A}'} \mathbb{Q}_{va} x_a < 0$), the model
     imposes $t_v = 1$ for $v \in \mathcal{B}$, the one-sided arc-zeroing constraint $x_a = 0$
     whenever $\exists v \in \mathcal{B}$ with $v \in (T_a \setminus S_a) \cup (S_a \setminus T_a)$,
     and $\mathbb{Q}_v \mathbf{x} \le 0$ for $v \in \mathcal{B}$. (The preceding subhypergraph
     reconstruction display also writes $\mathcal{N}' = \{v \in \mathcal{N} : \bar y_v = 1\}$ and
     $\bar x_a \ge 0$ in place of $\bar t_v = 1$ and $\bar x_a > 0$.)
- **Note**:
  1. A node $v \in \mathcal{N}' \setminus \mathcal{M}$ that appears in both a source and a target
     of $\mathcal{A}'$ may have nonnegative net balance $\Phi^{\mathrm{net}}_{\mathcal{H}'}(x)_v \ge 0$
     (such as a net-neutral catalyst with $\Phi^{\mathrm{net}} = 0$, or `pi_c` in the 13-reaction
     *E. coli* subnetwork of Appendix A with net flow $+5343 > 0$); such a node lies in
     $\mathcal{N}' \setminus (\mathcal{M} \cup \mathcal{N}^-)$ without being a sink node.
  2. Imposing $x_a = 0$ whenever $v \in (T_a \setminus S_a) \cup (S_a \setminus T_a)$ forbids every
     hyperarc in which $v \in \mathcal{B}$ acts as a reactant without simultaneously appearing as a
     product of the *same* hyperarc (or vice versa). On any node with unit multiplicities
     ($\mathbb{S}_{va}, \mathbb{T}_{va} \le 1$), this forces $\mathbb{Q}_{va} x_a = 0$ on every
     hyperarc and hence $\Phi^{\mathrm{net}}(x)_v = 0$, precluding strict depletion
     $\Phi^{\mathrm{net}}(x)_v < 0$; and whenever every reaction incident to $v$ is one-sided in
     $v$ (as for a regenerated cofactor), it forces all incident intensities to $0$, contradicting
     activation $t_v = 1$.
- **Counterexamples & adjusted formulations** (`Papers/arxiv_2412_15776/StructuralFeatures.lean`,
  `Papers/arxiv_2412_15776/ChemicalReactionNetworks.lean`):
  - Partition counterexample & sharp characterization:
    `exists_counterexample_complementPlus_not_sink` (plus `ecoliAlg3Subnetwork_phosphate_flow` on
    `pi_c`), and `complementPlusNodes_eq_sinkNodes_iff` showing $\mathcal{N}^+ = \mathrm{sinkNodes}$
    on incident subhypergraphs if and only if every bidirectional node in
    $\mathcal{N}' \setminus \mathcal{M}$ has strictly negative net flow.
  - One-sided arc-zeroing constraint ($x_a = 0$ for
    $v \in (T_a \setminus S_a) \cup (S_a \setminus T_a)$) obstruction, counterexample & linear
    repair: `netFlow_eq_zero_of_isLiteralNonAmplifyingFeature_unitMult`,
    `exists_counterexample_literal_nonAmplifyingFeature`, and the repaired linear formulation
    `IsRepairedNonAmplifyingFeature` (requiring $t_v = 1$, $y_v = 0$, positive total input and
    output arc intensity $\ge \varepsilon$, and $\Phi^{\mathrm{net}}(x)_v \le -\varepsilon$), proved
    sound and complete (`isNonAmplifyingNode_of_isRepairedNonAmplifyingFeature`,
    `exists_isRepairedNonAmplifyingFeature_iff`) with compact attainment and joint non-vacuity for
    the combined $(\mathcal{F}, \mathcal{W}, \mathcal{B})$ model (`isCompact_featureMINLPDomain`,
    `exists_isMaxOn_featureMINLPDomain`, `exists_featureMINLPDomain_gt_one`).

## Source & Attribution

- **Title**: *Identifying Self-Amplifying Hypergraph Structures through Mathematical Optimization*
- **Author(s)**: Víctor Blanco, Gabriel González, Praful Gagrani
- **Copyright**: Copyright © 2025 Víctor Blanco, Gabriel González, Praful Gagrani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.15776 (`arXiv:2412.15776v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Axioms**: Every declaration in `Papers.arxiv_2412_15776` and its supporting `PaperLib`
  modules (`PaperLib.Combinatorics.Hypergraph.MultiDirected` and
  `PaperLib.Optimization.Fractional.GeneralizedDinkelbach`) is proved completely under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
  axioms or megatheorems.
- **Formalized mathematical content**: All definitions, characterizations, optimization models,
  iterative algorithms, convergence guarantees, dimensionality-reduction theorems, structural
  feature encodings, and analytical Chemical Reaction Network (CRN) case-study results from
  Sections 2, 3, 4, 6, and Appendix A of `arXiv:2412.15776v2` are formalized on the shared
  multi-directed hypergraph carrier `MultiDirectedHypergraph V A` and the Crouzeix–Ferland–Schaible
  parametric fractional programming framework `Optimization.Fractional.genFracObj` / `Optimization.Fractional.dinkelbachVal`.
  Four compiled statement discrepancies discovered during formalization are documented with
  compiling counterexamples and adjusted formulations in `## Formalization Notes`.
- **Non-theorem empirical scope**: Section 5 synthetic Gurobi CPU timing benchmarks (`Table 1` /
  Figures 2–5) and external dataset-wide exhaustive core enumerations (`SBbadger` and full BiGG
  model files not included in the TeX source) are empirical solver experiments outside mathematical
  theorem scope; the exact reaction networks listed in Appendix A (Formose Green, Blue, and Red
  cores; *E. coli* Green Core, embedded Orange Core 3, and the 13-reaction cooperative subnetwork)
  are formalized directly with exact algebraic MAF characterizations and strict ranking theorems.

## Module Map

(Note: `MAF_arxiv.tex` uses a shared `[theorem]` counter for `lemma` and `theorem`, so Lemmas 1–3
are followed by compiled Theorems 4, 5, and 6.)

| Module | Source section (`arXiv:2412.15776v2`) | Key contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_15776/Defs.lean` | §2.1–2.2 | `IsArcSelfSufficient`, `IsEntitySelfSufficient`, `IsSelfSufficient`, `IsNetPosRealizable`, `IsSelfAmplifying`, `IsMinimallySelfAmplifying`, `amplificationCore`, `IsGrowthTrajectory`, `IsProportionalGrowth`, `ampFactor`, `maxAmpFactor`, `ampFactorReal` |
| `Papers/arxiv_2412_15776/AmplificationCharacterization.lean` | §2.1–2.2 | Lemma 1 (`maxAmpFactor_pos_and_lt_top_of_isSelfSufficient`), Lemma 2 (`isNetPosRealizable_iff_one_lt_maxAmpFactor`), Lemma 3 counterexamples & adjusted formulations, Theorem 4 (`isSelfAmplifying_iff_one_lt_maxAmpFactor`), Figure 1 `cycleWitness` analysis |
| `Papers/arxiv_2412_15776/ComputingMAF.lean` | §3 | Epigraph program equivalence (`mafProgramVal_eq_maxAmpFactor`), unbounded non-attainment witness, compact domain `mafBoundedSet`, Algorithm 1 auxiliary LP equivalence, stopping criterion (`alg1_stopping_iff`), Theorem 5 global q-linear convergence (`alg1_linear_convergence`) |
| `Papers/arxiv_2412_15776/OptimalSubhypergraphs.lean` | §4.1–4.2 | MINLP constraints and linearizations (`nonlinear_eq5_iff_linear_eq5`, `linear_eq4_imp_nonlinear_eq4`, `isSelfSufficient_of_isMINLPStructural`, `isSelfAmplifying_of_isMINLPFeasible_gt_one`), Algorithm 2 literal auxiliary counterexample (`exists_counterexample_alg3_literal_aux`), repaired joint Dinkelbach MILP optimality, q-linear convergence (`sub_jointAmpObj_le_pow_mul_of_isAlg3Seq`), and finite-set termination (`alg3_finite_termination_on_finset`) |
| `Papers/arxiv_2412_15776/NetworkReductions.lean` | §4.2 | Iterative pruning operator `pruneNodesArcs` and greatest fixed point `reducedCore` (`subset_reducedCore_of_isSelfSufficient`), Theorem 6 connected-component decomposition (`optimalSubhypergraphMAF_eq_sup_components`, `optMINLPVal_eq_sup_components`) |
| `Papers/arxiv_2412_15776/StructuralFeatures.lean` | §4.3 | Source, sink, and non-amplifying node classification, activated-node encoding (`activatedNodes_eq_selectedSubhypergraph_nodes`), fixed source/sink soundness, non-amplifying constraint obstruction & linear repair (`IsRepairedNonAmplifyingFeature`), combined feature MINLP compactness and attainment |
| `Papers/arxiv_2412_15776/ChemicalReactionNetworks.lean` | §6 & App. A | Formose Green/Blue/Red cores (`α^7 - α^3 - 1 = 0`, `α^7 - α - 1 = 0`, `α^11 - α^7 - 1 = 0`) and strict ranking; steady-state conservation `MAF = 1` principle; *E. coli* Green Core (`α^3 - 2α - 3 = 0`), Orange Core 3 (`√2`), and 13-reaction synergistic subnetwork (`MAF ≥ 28377 / 10253`) |

## Building

```bash
lake build
```
