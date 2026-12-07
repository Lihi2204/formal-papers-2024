# Ferromagnetic Ising Model on Multiregular Random Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Diego Alberici, Pierluigi Contucci, Emanuele Mingione, and Filippo Zimmaro**, *Ferromagnetic Ising Model on multiregular random graphs*, `arXiv:2403.14307v1` (2024).

## Formalization Notes

While formalizing Diego Alberici, Pierluigi Contucci, Emanuele Mingione, and Filippo Zimmaro, *Ferromagnetic Ising Model on multiregular random graphs*, `arXiv:2403.14307v1` (`Draft2.tex`), three minor statement discrepancies were identified in the compiled text. Each item below is accompanied by a verified counterexample on non-degenerate multiregular carriers satisfying all standing and local assumptions in `Papers/arxiv_2403_14307/Errata.lean`, together with the sharp amended statement proved in the main formalization.

---

### 1. Off-Diagonal Pair Counting in Macroscopic Edge Correlation (Remark 2.6, Eq. (8))

- **Source location**: `Draft2.tex`, lines 197 and 204–208 (`\label{remark:convergence_average}`, `arXiv:2403.14307v1`).
- **Compiled statement**: Equation (8) writes the $L^r(\mathbb{P})$ limit of the normalized sum over undirected edges $N^{-1} \sum_{ij \in E_N} \langle \sigma_i \sigma_j \rangle_{G_N}$ as
  $$\sum_{(a, a') \in \mathcal{E}} \frac{\alpha_a k_{aa'}}{2^{\delta_{aa'}}} \tanh\!\Big(\beta_{aa'} + \tanh^{-1}\!\big(\tanh(\bar{z}_a^{(a')}) \tanh(\bar{z}_{a'}^{(a)})\big)\Big),$$
  noting that $\frac{\alpha_a k_{aa'}}{2^{\delta_{aa'}}} N$ is the number of undirected edges between $C_a$ and $C_{a'}$.
- **Note**: Because $\mathcal{E} = \{(a, b) \in \{1, \dots, n\}^2 : k_{ab} \neq 0\}$ consists of ordered pairs (Eq. (1), `Draft2.tex:146`), summing $\frac{\alpha_a k_{aa'}}{2^{\delta_{aa'}}}$ over all $(a, a') \in \mathcal{E}$ counts every off-diagonal unordered class pair $\{a, a'\}$ ($a \neq a'$) twice: once as $(a, a')$ with weight $\alpha_a k_{aa'}$ and once as $(a', a)$ with weight $\alpha_{a'} k_{a'a} = \alpha_a k_{aa'}$.
- **Counterexample (`Errata.lean`)**: `err1_counterexample_remark_convergence_average` instantiates $n = 2$, $\mathbf{k} = \bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 2 \end{smallmatrix}\bigr)$, $\boldsymbol{\alpha} = (1/2, 1/2)$, $\beta_{ab} = 2$, and $h_a = 1$, verifying all feasibility, non-cyclicity, and positive-field assumptions. Every graph $G \in \Omega_N$ has $|E_N| = \frac{3}{2} N$ undirected edges and satisfies $N^{-1} \sum_{ij \in E_N} \langle \sigma_i \sigma_j \rangle_G \le 3/2$, whereas the literal ordered-pair sum in Eq. (8) strictly exceeds $3/2$ (`err1_literal_and_repaired_bounds`), preventing $L^r(\mathbb{P})$ convergence (`err1_not_tendsto_literalAvgTwoPointCorrLimit`).
- **Formalized statement**: Restricting the sum to ordered pairs with $a \le a'$ (equivalently replacing $\alpha_a k_{aa'} / 2^{\delta_{aa'}}$ over $(a, a') \in \mathcal{E}$ by $\frac{1}{2} \sum_{(a, a') \in \mathcal{E}} \alpha_a k_{aa'} \bar{\gamma}_{aa'}$, `repairedAvgTwoPointCorrLimit_eq_ordered`) yields the exact $L^r(\mathbb{P})$ limit, proved as `main_avgTwoPointCorr_convergence` in `ThermodynamicLimit.lean`.

---

### 2. Omitted Vertex-Relabeling Clause in Definition A.2 ("Simply Cyclic") and Lemma 3.25

- **Source location**: `Draft2.tex`, lines 1596–1602 and lines 1033–1036 (`\label{lemma: irreducibility of M}`, `arXiv:2403.14307v1`).
- **Compiled statement**: In Definition A.2 (`Draft2.tex:1597`), the clause `, by properly renaming the vertices, we can have` is commented out with `%`, so the compiled text defines $\mathcal{G}$ to be *simply cyclic* only when $k_{ab} > 0 \iff a - (b \mp 1) \equiv 0 \pmod{n}$ holds in the given vertex numbering $\{1, \dots, n\}$. Lemma 3.25 then asserts that if $k_1, \dots, k_n \ge 2$ and $\mathcal{G}$ is not simply cyclic, the weighted non-backtracking matrix $\boldsymbol{M}$ is irreducible.
- **Note**: Irreducibility of $\boldsymbol{M}$ is invariant under relabeling the classes $\{1, \dots, n\}$, whereas the literal compiled predicate (`IsSimplyCyclicLiteral`) depends on the numbering when $n \ge 4$. Permuting the labels of a unit-weight $4$-cycle breaks the literal modular adjacency condition while leaving $\boldsymbol{M}$ reducible (its eight directed edges decompose into two disconnected directed $4$-cycles).
- **Counterexample (`Errata.lean`)**: `err2_counterexample_lemma_irreducibility` takes $n = 4$, $\boldsymbol{\alpha} = (1/4, 1/4, 1/4, 1/4)$, $\beta_{ab} = 1$, and $\mathbf{k}$ equal to the adjacency matrix of the $4$-cycle $0 - 2 - 1 - 3 - 0$ (`err2K`), proving `IsFeasibleMultiregular`, $k_a = 2$ for all $a$, `¬ IsSimplyCyclicLiteral err2K`, and `¬ (nonBacktrackingMatrix err2K err2Beta).IsIrreducible`.
- **Formalized statement**: Restoring the vertex-relabeling existential (`IsSimplyCyclic k := ∃ σ : Equiv.Perm (Fin n), IsSimplyCyclicLiteral (fun a b ↦ k (σ a) (σ b))`) makes Lemma 3.25 hold in full generality, proved as `unweightedNonBacktrackingMatrix_isIrreducible` and `nonBacktrackingMatrix_isIrreducible` in `StarWalks.lean`.

---

### 3. Mixed-Sign Fixed Points in Supercritical Zero-Field Recursion (Corollary 3.24(ii))

- **Source location**: `Draft2.tex`, lines 1016–1028 (`\label{prop: zero fields rho(M)>1}`, part (ii), `arXiv:2403.14307v1`).
- **Compiled statement**: For $h_1 = \dots = h_n = 0$, $k_1, \dots, k_n \ge 2$, $\mathcal{G}$ not simply cyclic, and $\rho(\boldsymbol{M}) > 1$, Corollary 3.24(ii) states that *"there exist exactly 3 fixed points of the recursion (22): $\bar{\boldsymbol{z}}, \boldsymbol{0}, -\bar{\boldsymbol{z}}$, where $\bar{\boldsymbol{z}}$ have all strictly positive components."*
- **Note**: The proof (`Draft2.tex:1041–1062`) establishes uniqueness of the fixed point $\bar{\boldsymbol{z}}$ within the strictly positive cone $(0, \infty)^{\mathcal{E}}$ (and by oddness, uniqueness of $-\bar{\boldsymbol{z}}$ within $(-\infty, 0)^{\mathcal{E}}$; furthermore, irreducibility of $\boldsymbol{M}$ rules out nonzero fixed points in $[0, \infty)^{\mathcal{E}} \setminus (0, \infty)^{\mathcal{E}}$). However, when $n \ge 2$ and intra-class couplings exceed inter-class couplings, additional *mixed-sign* fixed points exist in $\mathbb{R}^{\mathcal{E}}$ in which different classes carry opposite signs. Note that Theorem 2.9 (`main: phase transition`) is unaffected, as it characterizes $\bar{\boldsymbol{z}}^+$ solely as the unique fixed point with all positive components.
- **Counterexample (`Errata.lean`)**: `err3_counterexample_zero_fields_supercritical` takes $n = 2$, $\mathbf{k} = \bigl(\begin{smallmatrix} 3 & 1 \\ 1 & 3 \end{smallmatrix}\bigr)$, $\boldsymbol{\alpha} = (1/2, 1/2)$, $\beta_{11} = \beta_{22} = 2$, $\beta_{12} = \beta_{21} = 1/10$, and $\boldsymbol{h} = \boldsymbol{0}$, proving feasibility, $k_a = 4 \ge 2$, `¬ IsSimplyCyclic`, $\rho(\boldsymbol{M}) > 1$, and the existence of at least five pairwise distinct fixed points ($\boldsymbol{0}$, $\pm\bar{\boldsymbol{z}}^+$, and an explicit mixed-sign pair $\pm\boldsymbol{z}^*$ with $z^*_{(0,b)} > 0 > z^*_{(1,b)}$).
- **Formalized statement**: `bp_zero_fields_supercritical` in `SpectralPhase.lean` proves that for $\rho(\boldsymbol{M}) > 1$, there exists a unique all-positive fixed point $\bar{\boldsymbol{z}}^+$, globally attracting every strictly positive boundary initialization $\boldsymbol{h}_* \in (0, +\infty]^{\mathcal{E}}$, and that $\bar{\boldsymbol{z}}^+$, $\boldsymbol{0}$, and $-\bar{\boldsymbol{z}}^+$ are the unique *sign-definite* fixed points (i.e., the only fixed points satisfying $(\forall e, 0 \le z_e) \lor (\forall e, z_e \le 0)$).

## Source & Attribution

- **Title**: *Ferromagnetic Ising Model on multiregular random graphs*
- **Author(s)**: Diego Alberici, Pierluigi Contucci, Emanuele Mingione, Filippo Zimmaro
- **Copyright**: Copyright © 2024 Diego Alberici, Pierluigi Contucci, Emanuele Mingione, Filippo Zimmaro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.14307 (`arXiv:2403.14307v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

All definitions, intermediate lemmas, propositions, theorems, corollaries, and remarks of the compiled manuscript (`Draft2.tex`, `arXiv:2403.14307v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture hypotheses. Note that the arXiv `v1` source archive also contains an earlier June 2023 scratch file `main.tex`; `Draft2.tex` (paired with `Draft2.bbl`) is the compiled manuscript matching the published `arXiv:2403.14307v1` title, abstract, author affiliations, and theorem numbering.

Shared mathematical carriers from `Mathlib`, `TauCeti`, and `PaperLib` are used throughout:
- Finite-volume Ising Hamiltonians, Boltzmann weights, partition functions, pressures, Gibbs expectations, FKG and GKS correlation inequalities (`PaperLib.Probability.StatisticalMechanics.IsingModel`, `PaperLib.Probability.StatisticalMechanics.IsingCorrelation`), and the Griffiths–Hurst–Sherman (GHS) inequality (`PaperLib.Probability.StatisticalMechanics.GriffithsHurstSherman`).
- Nonnegative and irreducible matrices, Perron–Frobenius theory, and Gelfand's spectral-radius formula (`Mathlib.LinearAlgebra.Matrix.Irreducible.Defs`, `TauCeti.LinearAlgebra.Matrix.PerronFrobenius`, `Mathlib.Analysis.Normed.Algebra.GelfandFormula`).
- Simple graphs, trees, graph distances, and graph isomorphisms (`Mathlib.Combinatorics.SimpleGraph`), Bochner/Lebesgue integration and $L^r$ seminorms (`MeasureTheory.eLpNorm`), and the Banach-space Implicit Function Theorem (`Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain`).

Three minor statement discrepancies in `Draft2.tex` (`arXiv:2403.14307v1`) — an off-diagonal double-counting factor in the macroscopic correlation sum of Remark 2.6 (Eq. (8)), a commented-out vertex-relabeling clause in Definition A.2 affecting Lemma 3.25, and mixed-sign fixed points in the supercritical zero-field regime of Corollary 3.24(ii) — are documented with self-contained counterexamples and sharp amended statements in `## Formalization Notes` and `Papers/arxiv_2403_14307/Errata.lean`.

## Section-to-Module Mapping

| Source section (`Draft2.tex`, `arXiv:2403.14307v1`) | Lean 4 module(s) | Key declarations |
|:--- |:--- |:--- |
| §2 Definitions & model setup (Defs. 2.1, 2.2, 2.4, Rem. 2.3, eqs. (1)–(6), (9)–(12)) | `Defs.lean`, `KRegularExistence.lean` | `IsFeasibleMultiregular`, `IsAdmissibleN`, `admissibleFilter`, `IsKRegularGraph`, `randomKRegularMeasure`, `graphMagnetization`, `graphTwoPointCorr`, `graphPressure`, `cavityF`, `bpStep`, `bethePressure`, `nonBacktrackingMatrix`, `eventually_nonempty_kRegularGraphs` |
| §2 Main results: positive fields & macroscopic averages (Thm. 2.5, Rem. 2.6) | `ThermodynamicLimit.lean`, `KRegularExistence.lean` | `IsPositiveFieldRegime`, `bp_unique_nonneg_of_positiveFieldRegime`, `main_magnetization_convergence`, `main_twoPointCorr_convergence`, `same_dist_graphMagnetization`, `same_dist_graphTwoPointCorr`, `main_avgMagnetization_convergence`, `main_avgTwoPointCorr_convergence` |
| §2 & §4.2 Main result: Bethe free entropy / pressure (Thm. 2.7, Rem. 4.3) | `BetheIFT.lean`, `BetheDerivative.lean`, `FreeEnergy.lean` | `graphPressure_zero_beta_eq_bethePressure`, `twoSpinCorr_eq_edgeCorrelationLimit`, `isInvertible_id_sub_bpJacobian`, `hasFDerivAt_bethePressure_z_eq_zero`, `hasDerivAt_bethePressure_betaEntry`, `main_pressure_convergence`, `main_pressure_deriv_field_convergence` |
| §2 & §4.1 High temperature & zero-field phase transition (Thms. 2.8–2.9, Rem. 2.10, Fig. 1) | `PhaseTransition.lean`, `SpectralPhase.lean` | `main_highTemp_magnetization_convergence`, `spontaneousMagnetization`, `main_phaseTransition`, `spontaneousMagnetization_not_analyticAt_criticalBeta`, `criticalBeta_eq_artanh`, `criticalBeta_one_class`, `fig1_joint_nonvacuity` |
| §3.1 & App. A Recursion on general and $\mathbf{k}$-regular trees (Lems. 3.1 & 3.4, Rems. 3.2–3.3, 3.6, 3.8, Defs. 3.5 & 3.7, Prop. 3.9) | `GraphBalls.lean`, `TreeRecursion.lean`, `KRegularTrees.lean` | `general_tree_recursion`, `general_tree_twoPointCorr`, `isingPinnedExpect`, `KRegTreeVert`, `kRegTreeGraph_isTree`, `kRegSubtree_recursion_finite`, `kRegTree_recursion_finite` |
| §3.2–3.3 Fixed-point existence, concavity & uniqueness (Lems. 3.10–3.11, Rem. 3.12, Prop. 3.13, Cor. 3.14, Lem. 3.16, Prop. 3.18, Rem. 3.19, Prop. 3.20, Cor. 3.21) | `FixedPoints.lean` | `bpIterReal_bounds`, `monotone_bpIterReal_hStar`, `tendsto_bpIterReal_of_subsolution`, `bp_existence_zero_top_of_nonneg`, `concaveOn_bpIterReal_dir`, `bp_unique_of_strict_subsolution`, `bp_unique_of_spectralRadius_lt_one`, `bp_unique_nonneg_of_pos_fields` |
| §3.4 & App. A Non-backtracking `*walks`, tree reachability, irreducibility & zero-field bifurcation (Cors. 3.21–3.22, Lem. 3.23, Cor. 3.24, Lem. 3.25, Rem. A.1, Def. A.2) | `StarWalks.lean`, `SpectralPhase.lean` | `IsStarStep`, `exists_starWalk_to_class`, `exists_subtreeVert_cls_iff_starWalk`, `exists_subtreeVert_of_class`, `forall_exists_subtreeVert_of_class_iff`, `bp_unique_nonneg_of_nonneg_one_pos`, `nonBacktrackingMatrix_isIrreducible`, `bp_zero_fields_subcritical`, `bp_zero_fields_supercritical` |
| §4 & App. B Locally tree-like random graphs, ball bounds & GKS/GHS remarks (Prop. 4.1, Rem. 4.2, App. B) | `LocallyTreeLike.lean`, `TreeRecursion.lean`, `TreeBallIso.lean` | `prob_not_ballGraph_isTree_le`, `tendsto_prob_ball_isTree`, `tendsto_prob_edgeBall_isTree`, `exists_iso_kRegTree_ballGraph`, `exists_iso_kRegEdgeTree_edgeBallGraph`, `gks_ball_magnetization_bounds`, `fkg_ball_magnetization_bounds`, `kRegSubtree_magnetization_concaveOn_boundary_via_ghs` |
| Statement discrepancies & counterexamples | `Errata.lean` | `err1_counterexample_remark_convergence_average`, `err2_counterexample_lemma_irreducibility`, `err3_counterexample_zero_fields_supercritical` |
