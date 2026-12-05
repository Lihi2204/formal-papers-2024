# Vibrational Control of Complex Networks (`arXiv:2408.08263v2`)

Lean 4 formalization of *Vibrational Control of Complex Networks* by Yuzhen Qin, Fabio Pasqualetti,
Danielle S. Bassett, and Marcel van Gerven (`arXiv:2408.08263v2`, `arXiv math.OC (2025)`,
`2025-09-21`).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing *Vibrational Control of
Complex Networks* by Yuzhen Qin, Fabio Pasqualetti, Danielle S. Bassett, and Marcel van Gerven
(`arXiv:2408.08263v2`, `arXiv math.OC (2025)`, `2025-09-21`) in Lean 4, together with the verified
counterexamples and amended formulations proved under standard Lean axioms in
`Papers/arxiv_2408_08263/`.

---

### 1. Boundedness of Fundamental Matrices and Coordinate Transformation in Averaging (Lemma 1, Section III)

- **Source location (`arXiv:2408.08263v2`)**: `main.tex:162` and `main.tex:170–180` (Section III,
  Lemma 1, citing Bellman–Bentsman–Meerkov 1986 and Khalil, *Nonlinear Systems*, 3rd ed., Theorem
  10.4).
- **Statement in source**:
  1. At `main.tex:162`, the text states that because $V(t)$ is almost periodic and zero-mean, the
     fundamental matrix norms $\|\Psi(s)\|$ and $\|\Psi^{-1}(s)\|$ of $\dot{\hat{x}} = V(s)\hat{x}$
     are always bounded.
  2. In Lemma 1(i) (`main.tex:174–177`), for solutions $x(s)$ of
     $\frac{dx}{ds} = (\varepsilon A + V(s))x$ and $\bar{x}(s)$ of
     $\frac{d\bar{x}}{ds} = \varepsilon \bar{A}\bar{x}$ with $x(0) = \bar{x}(0)$, the bound is
     written directly in the original coordinates as
     $\|x(s) - \bar{x}(s)\| \le \mathcal{O}(\kappa(\varepsilon))$ on $[0, T/\varepsilon]$ for a
     class-$\mathcal{K}$ function $\kappa$.
- **Note**:
  1. Even for smooth $2\pi$-periodic zero-mean strictly off-diagonal admissible vibration matrices
     $V(s)$ (`∀ s i, V s i i = 0`) supported strictly on existing directed arcs of a
     negative-diagonal network $A$ (`∀ i, A i i < 0`), the fundamental matrix $\Psi(s)$ of
     $\Psi'(s) = V(s)\Psi(s)$ can grow unboundedly on $[0, \infty)$ when $V(s)$ does not commute
     with its integral. Specifically, on
     $A = \begin{bmatrix} -1 & 1 & 0 \\ 0 & -1 & 1 \\ 0 & 0 & -1 \end{bmatrix}$ with
     $V(s) = \begin{bmatrix} 0 & \cos s & 0 \\ 0 & 0 & \sin s \\ 0 & 0 & 0 \end{bmatrix}$, the
     principal state transition matrix entry $\Phi_{02}(s) = \sin s - \frac{1}{2}s - \frac{1}{4}\sin
     2s$ exhibits linear secular drift $-\frac{1}{2}s$, so every invertible fundamental matrix
     $\tilde{\Psi}(s)$ satisfies $\sup_{s \ge 0} \|\tilde{\Psi}(s)\| = \infty$
     (`Papers.arxiv_2408_08263.erratum_1_unbounded_fundamental_matrix`). Note that for all
     nilpotent-support sinusoidal controls constructed in Sections IV–VI, $\Psi(s) = I + P(s)$ and
     $\Psi^{-1}(s) = I - P(s)$ *are* uniformly bounded (`realizesAveragedMatrix_of_no_two_step`).
  2. Standard first-order averaging (Khalil, Theorem 10.4) applies to the transformed slow variable
     $z(s) = \Psi^{-1}(s)x(s)$ solving $\frac{dz}{ds} = \varepsilon \Psi^{-1}(s)A\Psi(s)z$, rather
     than directly to $x(s) = \Psi(s)z(s)$, which carries $\mathcal{O}(1)$ fast oscillations from
     $\Psi(s)$. For $A = \begin{bmatrix} -1 & 0 \\ 1 & -1 \end{bmatrix}$ and admissible
     $V(s) = \begin{bmatrix} 0 & 0 \\ 2\sin s & 0 \end{bmatrix}$, $V$ realizes $\bar{A} = A$ via
     the mean-identity fundamental matrix $\Psi(s) = \begin{bmatrix} 1 & 0 \\ -2\cos s & 1
     \end{bmatrix}$, while the principal transition matrix $\Phi(s) = \Psi(s)\Psi^{-1}(0) =
     \begin{bmatrix} 1 & 0 \\ 2 - 2\cos s & 1 \end{bmatrix}$ ($\Phi(0) = I$,
     $\Phi^{-1}(s)A\Phi(s) = A$) satisfies $\Phi^{-1}(s)x(s) = \bar{x}(s)$ identically for
     $x(0) = \bar{x}(0) = [1, 0]^\top$, yet
     $\lim_{\varepsilon \to 0^+} (x(\pi) - \bar{x}(\pi)) = [0, 4]^\top \neq 0$
     (`Papers.arxiv_2408_08263.erratum_1_original_coord_approximation_fails`).
- **Formalized statement**: `Papers.arxiv_2408_08263.lemma_averaged_repaired` (in
  `Papers/arxiv_2408_08263/Averaging.lean`) assumes uniform boundedness of $\Psi$ and $\Psi^{-1}$ on
  $[0, \infty)$ together with uniform Cesàro convergence of $\Psi^{-1}(s)A\Psi(s)$ to $\bar{A}$ on
  $[0, \infty)$ (`ODE.HasUniformZeroMean`, matching `main.tex:170` with initial time $s_0 \ge 0$ and
  Khalil Theorem 10.4, with zero extra bounded-primitive assumptions). Using Bogoliubov's
  moving-window primitive (`PaperLib.Analysis.ODE.BogoliubovAveraging`), it proves:
  - `(i)` for every $T \ge 0$, existence of a class-$\mathcal{K}$ function $\kappa$ (`ODE.IsClassK`)
    such that $\|\Psi^{-1}(s)x(s) - \bar{x}(s)\| \le \kappa(\varepsilon)\|\bar{x}(0)\|$ on
    $[0, T/\varepsilon]$ whenever $\Psi^{-1}(0)x(0) = \bar{x}(0)$; and
  - `(ii)` uniform exponential stability of both the original-timescale system
    $\dot{x} = (A + \varepsilon^{-1}V(t/\varepsilon))x$ and the fast-timescale system
    $\frac{dx}{ds} = (\varepsilon A + V(s))x$ for $\varepsilon \in (0, \varepsilon_0)$ when
    $\bar{A}$ is Hurwitz stable.
  In `RealizesAveragedMatrix` (`Defs.lean`), $\Psi(s)$ is normalized to unit Cesàro mean
  $\lim_{T \to \infty} \frac{1}{T}\int_0^T \Psi(s)\,ds = I$ (Bellman–Bentsman–Meerkov 1986 and
  Appendices A–C), which uniquely determines $\Psi$ and $\bar{A}$ from $(A, V)$
  (`RealizesAveragedMatrix.unique`) and forces $\bar{A} = A$ when $V = 0$
  (`realizesAveragedMatrix_zero_iff`).

---

### 2. Support Inclusion and Star Homogeneity in Simultaneous Joint Modification (Lemma 5, Section V)

- **Source location (`arXiv:2408.08263v2`)**: `main.tex:577–596` and `main.tex:912–966` (Section V,
  Lemma 5 and Appendix C).
- **Statement in source**: Lemma 5 states that an off-diagonal perturbation $\Delta$ is realized by
  same-frequency sinusoidal vibrations $v_{ij}(t) = u_{ij}\sin(\beta t)$ on $\delta_{ij} \neq 0$ if:
  - `(i)` only one edge $(j_0, i_0) \in \mathcal{E}_\Delta$ belongs to a 2-cycle in $\mathcal{G}(A)$,
    with $\mathrm{sgn}(\delta_{i_0 j_0}) = c^{\mathrm{uni}}_{i_0 j_0}$; and
  - `(iii)` "All the other edges in $\mathcal{E}_\Delta$ either enter $i_0$ or leave $j_0$."
- **Note**:
  1. **Support inclusion $\mathcal{E}_\Delta \subseteq \mathcal{E}(A)$**: Because Eq. (15) injects
     direct vibrations $v_{ij}(t)$ on every pair $(i, j)$ with $\delta_{ij} \neq 0$, the network
     support constraint Eq. (5) ($w_{ij}(t) = 0$ whenever $a_{ij} = 0$, `main.tex:129`) requires
     every edge of $\mathcal{E}_\Delta$ to already belong to $\mathcal{E}(A)$. Without
     $\mathcal{E}_\Delta \subseteq \mathcal{E}(A)$, for
     $A = \begin{bmatrix} 0 & 1 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & 0 \end{bmatrix}$ and
     $\Delta = \begin{bmatrix} 0 & 0 & 0 \\ -1 & 0 & 1 \\ 0 & 0 & 0 \end{bmatrix}$, literal
     conditions `(i)` and `(iii)` hold with $(j_0, i_0) = (1, 2)$ (0-indexed `(0, 1)`), yet node 3
     is isolated in $A$ and *no* admissible vibrational control $V$ of any waveform can realize
     $A + \Delta$ (`Papers.arxiv_2408_08263.erratum_2_missing_support_counterexample`).
  2. **Uniform star orientation (all enter $i_0$, or all leave $j_0$)**: Appendix C (`main.tex:914`)
     analyzes the two star configurations "(i) the edges in $\mathcal{E}_\Delta$ all enter the node
     $i_0$, and (ii) the edges in $\mathcal{E}_\Delta$ all leave the node $j_0$" (matching the
     caption of Figure 6(b) at `main.tex:538`), whereas condition `(iii)` in Lemma 5 can be read
     edgewise ($\forall (j, i) \in \mathcal{E}_\Delta,\, i = i_0 \vee j = j_0$). Mixing an incoming
     edge $(k, i_0)$ and an outgoing edge $(j_0, \ell)$ in the same same-frequency cluster creates an
     unintended cross-term $-\frac{1}{2\beta^2} u_{\ell j_0} a_{j_0 i_0} u_{i_0 k} =
     -\frac{\delta_{\ell j_0}\delta_{i_0 k}}{\delta_{i_0 j_0}} \neq 0$ at entry $(\ell, k)$, so by
     uniqueness (`RealizesAveragedMatrix.unique`) the prescribed control $V$ satisfies
     `¬ RealizesAveragedMatrix A V (A + Δ)`, verified on a 4-node network in
     `Papers.arxiv_2408_08263.erratum_2_mixed_enter_leave_counterexample`.
  3. *(Minor typographical notes)*: The itemization in `main.tex:579–582` skips label `(ii)`
     (`(i)` followed by `(iii)`), and the Appendix C display at `main.tex:945–946` writes an extra
     $\sin(\beta t)$ factor on the right-hand side of $u_{mk}/\beta$ (whereas Eq. (16) at
     `main.tex:591–594` states the constant amplitude-to-frequency ratio without $\sin(\beta t)$).
- **Formalized statement**: `Papers.arxiv_2408_08263.lemma_multi_joint_repaired` (in
  `Papers/arxiv_2408_08263/MultipleEdges.lean`) includes `(networkDigraph Δ).arcSet ⊆
  (networkDigraph A).arcSet` together with the uniform disjunction
  `(∀ j i, (networkDigraph Δ).Adj j i → i = i₀) ∨ (∀ j i, (networkDigraph Δ).Adj j i → j = j₀)`,
  matching Appendix C (`main.tex:914`) and Corollary 4(iii) (`main.tex:710`).

---

### 3. Vertex-Disjointness of Driver Sets in Multi-Cluster Composition (Algorithm 1 & Appendices D–E, Section VI)

- **Source location (`arXiv:2408.08263v2`)**: `main.tex:626–652`, `main.tex:715–722`, and
  `main.tex:968–1005` (Section VI, Theorem 3, inline superposition at `main.tex:637`, Algorithm 1,
  Theorem 4, and Appendices D–E).
- **Statement in source**: Theorems 3(iii), Algorithm 1 (`main.tex:648`), and Theorem 4(iii) assume
  that the $r$ driver edge sets, one for each cluster, are "mutually disjoint" (as edge sets).
  Algorithm 1 (`main.tex:639–652`) and `main.tex:637` prescribe superposing cluster vibrations
  $V = \sum_{p=1}^r V^{(p)}$ at *arbitrary* pairwise incommensurable inter-cluster frequencies
  $\beta_p$, and Appendix D (`main.tex:970–991`, invoked again in Appendix E at `main.tex:1004`)
  infers from mutual disjointness of the driver sets that a single node permutation $P$ puts the
  cluster perturbations, vibrational controls $V^{(p)}(t)$, and fundamental matrices $\Psi^{(p)}(t)$
  into simultaneous block-diagonal form $\mathrm{blkdiag}(V'_1(t), \dots, V'_r(t), \mathbf{0})$ so
  that $\bar{A} = A + \sum_{p=1}^r \Delta^{(p)}$ (and DAG-preserving edge removal in Theorem 4)
  holds for every pairwise incommensurable choice of $\beta_1, \dots, \beta_r$.
- **Note**: Simultaneous block-diagonalizability under a node permutation and additive
  superposition $\bar{A} = A + \sum_{p=1}^r \Delta^{(p)}$ at arbitrary pairwise incommensurable
  frequencies hold when distinct driver sets touch disjoint sets of *nodes* (vertex-disjointness),
  but fail when two edge-disjoint driver sets share a common node. Specifically, if driver edge
  $(0, 1)$ belongs to cluster 1 (at frequency $\beta_1 = 1$) and driver edge $(1, 2)$ belongs to
  cluster 2 (at incommensurable frequency $\beta_2 = \sqrt{3/2}$) on
  \[
    A = \begin{bmatrix} -1 & 1 & 1 \\ 1 & -1 & -6 \\ 0 & -6 & -1 \end{bmatrix},
  \]
  then:
  - every intrinsic diagonal entry satisfies $a_{ii} = -1 < 0$ (Assumption 1), and $A$ is unstable
    ($\det A = 30 > 0$);
  - both $E^{(1)} = \{(0, 1)\}$ and $E^{(2)} = \{(1, 2)\}$ are singleton directly removable clusters
    (Corollary 4(i)(a) and Corollary 3(i)) whose removal leaves a DAG, with $A + \Delta^{(1)} +
    \Delta^{(2)}$ Hurwitz stable, and their driver sets $\{(0, 1)\}$ and $\{(1, 2)\}$ are mutually
    edge-disjoint;
  - yet the Algorithm 1 control $V = V^{(1)} + V^{(2)}$ at incommensurable frequencies $\beta_1 = 1,
    \beta_2 = \sqrt{3/2}$ has non-nilpotent two-step product $V(s)^2 \neq 0$ at the shared
    intermediate node $1$, so $\Psi_{20}'(s) = v_{21}(s)\psi_{10}(s)$ introduces sum/difference
    frequencies $\beta_2 \pm \beta_1$, uniquely realizing the averaged matrix
    \[
      \bar{A} = \begin{bmatrix} -1 & 1 & 1 \\ 0 & -1 & -6 \\ -12 & 0 & -1 \end{bmatrix}
    \]
    (`¬ RealizesAveragedMatrix A V (A + ∑ p, Δ p)`), which creates an unintended edge $(0, 2)$ of
    weight $\bar{a}_{20} = -12 \neq 0$ (destroying the DAG structure in Appendix E) and remains
    unstable ($\det \bar{A} = 59 > 0$).
  This counterexample refutes Algorithm 1 (`main.tex:639–652`), the inline superposition claim
  (`main.tex:637`), and the simultaneous block-diagonalization / arbitrary-incommensurable-frequency
  proof step in Appendices D–E (`main.tex:970–991, 1004`), and is verified in
  `Papers.arxiv_2408_08263.erratum_3_edge_disjoint_shared_vertex_counterexample` (in
  `Papers/arxiv_2408_08263/StructuralExamples.lean`). (Note that on this specific $3 \times 3$
  matrix $A$, existential stabilizability `IsVibrationallyStabilizable A` itself still holds via
  alternative control choices; whether existential stabilizability can fail under mere
  edge-disjointness on larger networks is left open, while vertex-disjointness repairs both the
  constructive design in Algorithm 1 and the block-diagonalization proof of Theorems 3 and 4.)
  *(Note on Corollary 4(i)(b))*: In `main.tex:707`, condition `(i)(b)` writes $(j, i) \in
  \mathcal{E}_{\mathrm{rmv}}^{\mathrm{pat}}$ and $(j, i) \notin \mathcal{E}_{\mathrm{uni}}$; since
  $(j, i) \in \mathcal{E}(A)$, $(j, i) \notin \mathcal{E}_{\mathrm{uni}}$ is equivalent to
  $a_{ji} = 0$, matching Corollary 3(ii) (`main.tex:546`), and our proof of
  `exists_removal_cluster_path` (`SingleEdgeRemoval.lean`) establishes removability for *arbitrary*
  driver edge weights without needing extra driver non-unidirectionality assumptions by choosing the
  amplitude ratio $u_{pj}/u_{iq}$ to avoid accidental cancellation on existing reverse edges.
- **Formalized statement**: `Papers.arxiv_2408_08263.theorem_stabilizability_general_repaired`,
  `Papers.arxiv_2408_08263.algorithm_vibrational_control_design`, and
  `Papers.arxiv_2408_08263.theorem_structural_stabilizability_repaired` state multi-cluster
  disjointness via vertex-disjointness of driver sets (`IsVertexDisjointDriverSets`, matching all
  multi-cluster illustrations in the paper such as Example 2 and Example 3, and inhabited on the
  5-node unstable multi-cluster system in `example_vertex_disjoint_stabilization_witness`).

## Source & Attribution

- **Title**: *Vibrational Control of Complex Networks*
- **Author(s)**: Yuzhen Qin, Fabio Pasqualetti, Danielle S. Bassett, Marcel van Gerven
- **Copyright**: Copyright © 2025 Yuzhen Qin, Fabio Pasqualetti, Danielle S. Bassett, Marcel van Gerven (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.08263v2 (`arXiv:2408.08263v2`, `2025-09-21`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Indexing convention**: The paper indexes $n$-node networks over $\{1, \dots, n\}$ with directed
  edge $(j, i) \in \mathcal{E}(A)$ corresponding to matrix entry $a_{ij} \neq 0$ ($j \neq i$). All
  Lean declarations state matrices on canonical `Matrix (Fin n) (Fin n) ℝ`, real signs on canonical
  `Real.sign`, class-$\mathcal{K}$ comparison functions on canonical `ODE.IsClassK`, and loopless
  digraphs on `Digraph (Fin n)` (`networkDigraph A`, where `(networkDigraph A).Adj j i ↔ j ≠ i ∧
  A i j ≠ 0`), using 0-indexed `Fin n` coordinates in concrete finite-matrix examples.
- **Statement repairs & counterexamples**: Three mathematical statement discrepancies in Section III
  (Lemma 1), Section V (Lemma 5), and Section VI (Algorithm 1 and the block-diagonalization proof
  of Theorems 3 and 4) are documented in `## Formalization Notes`, accompanied by five
  machine-checked counterexamples on concrete network matrices and full proofs of the repaired
  theorems.
- **Numerical examples & unbundled external graphics**: Figure 1 (`example_fig1_functioning_network`)
  and Example 1 / Figure 4 (`example_single_edge_stabilization`) have their system matrices given
  inline in `main.tex` and are formalized directly, alongside a self-contained 5-node multi-cluster
  stabilization witness (`example_vertex_disjoint_stabilization_witness`) exercising both Theorem 3
  and Theorem 4. In Examples 2 and 3 (`main.tex:676–678, 753–761`), the weighted adjacency matrices
  of the 12-node and 5-node networks were placed inside external graphics files (`general_results`,
  `structural_original`) that are not bundled in the `arXiv:2408.08263v2` LaTeX source archive, so
  those two specific numerical plots are not reproduced verbatim.

## Module & Declaration Map

All paper-specific declarations reside inside `namespace Papers.arxiv_2408_08263` and are
re-exported by `Papers/arxiv_2408_08263.lean`:

| Module | Source section / label | Key Lean declarations |
|:--- |:--- |:--- |
| `PaperLib/Analysis/ODE/LinearAveraging.lean` | Bounded-primitive & residual ODE averaging, DAG Hurwitz stability | `ODE.HasBoundedPrimitive`, `ODE.HasUniformZeroMean`, `ODE.hasBoundedPrimitive_cos`, `ODE.hasBoundedPrimitive_cos_mul_cos`, `ODE.hasBoundedPrimitive_cos_sq_sub_half`, `ODE.HasBoundedPrimitive.tendsto_cesaroAverage`, `ODE.exists_norm_inv_apply_sub_le_with_residual`, `ODE.exists_eps_expDecay_of_isHurwitzStable_with_residual`, `Digraph.isHurwitzStable_of_isAcyclic_of_diag_neg` |
| `PaperLib/Analysis/ODE/BogoliubovAveraging.lean` | Bogoliubov moving-window primitive & class-$\mathcal{K}$ (`ODE.IsClassK`) averaging | `ODE.exists_bogoliubov_primitive_on_Ici`, `ODE.exists_classK_of_inf_linear_bound`, `Matrix.exists_classK_norm_inv_mulVec_sub_le`, `Matrix.exists_eps_expDecay_of_hasUniformZeroMean`, `Matrix.exists_eps_expDecay_rescaled_of_hasUniformZeroMean` |
| `Papers/arxiv_2408_08263/Defs.lean` | Section II, Definitions 1–7, Section VI definitions | `networkDigraph`, `sign_eq_iff_mul_pos`, `SignGraphSubset`, `HasTwoCycle`, `IsTrailThree`, `IsPathThree`, `LongestTrailLeOne`, `IsVibrationalControl`, `IsAdmissibleVibration`, `mkSinMatrix`, `IsExponentiallyStabilized`, `IsAsymptoticallyStabilized`, `IsVibrationallyStabilizable`, `RealizesAveragedMatrix`, `RealizesAveragedMatrix.unique`, `realizesAveragedMatrix_zero_iff`, `IsVibrationallyIncreasable`, `IsVibrationallyDecreasable`, `IsVibrationallyControllable`, `IsVibrationallyRemovableEdge`, `IsVibrationallyCreatable`, `unidirectionalEdges`, `unidirectionalMatrix`, `bidirectionalEdges`, `bidirectionalMatrix`, `directlyRemovableEdges`, `pathRemovableEdges`, `twoCycleRemovableEdges`, `IsVibrationallyRealizable`, `IsRemovableEdgeSet`, `IsVertexDisjointDriverSets` |
| `Papers/arxiv_2408_08263/Averaging.lean` | Section III, Lemma 1, Fig. 1 | `lemma_averaged_repaired`, `erratum_1_unbounded_fundamental_matrix`, `erratum_1_original_coord_approximation_fails`, `example_fig1_functioning_network` |
| `Papers/arxiv_2408_08263/IndividualEdges.lean` | Section IV & Appendix A: Theorem 1, Lemma 2, Corollary 1, Theorem 2, Lemma 3, Corollary 2, Example 1 / Fig. 4 | `sinusoidalAveragedMatrix`, `realizesAveragedMatrix_of_no_two_step`, `lemma_direct_design`, `theorem_direct_modifiability`, `corollary_direct_removal`, `lemma_joint_design`, `theorem_joint_controllability`, `corollary_creatability`, `example_single_edge_stabilization` |
| `Papers/arxiv_2408_08263/MultipleEdges.lean` | Section V & Appendices B–C: Corollary 3, Lemma 4, Lemma 5 | `corollary_single_edge_realizable`, `lemma_multi_direct`, `lemma_multi_joint_repaired`, `erratum_2_missing_support_counterexample`, `erratum_2_mixed_enter_leave_counterexample` |
| `Papers/arxiv_2408_08263/ClusterDesign.lean` | Section VI.A cluster realizability & sinusoidal design | `IsClusterRealizable`, `clusterAveragedMatrix`, `exists_sinusoidal_design_of_isClusterRealizable` |
| `Papers/arxiv_2408_08263/GeneralStabilizability.lean` | Section VI.A & Appendix D: Theorem 3, Algorithm 1, Remark 2 | `realizesAveragedMatrix_of_vertexDisjoint_designs`, `realizesAveragedMatrix_of_vertexDisjoint_banded_designs`, `theorem_stabilizability_general_repaired`, `algorithm_vibrational_control_design` |
| `Papers/arxiv_2408_08263/SingleEdgeRemoval.lean` | Section VI.B: Corollary 4(i)(a)–(c) | `exists_removal_cluster_direct`, `exists_removal_cluster_path`, `exists_removal_cluster_twoCycle_S2`, `exists_removal_cluster_twoCycle_S3` |
| `Papers/arxiv_2408_08263/RemovableClusters.lean` | Section VI.B & Appendix E: Corollary 4, Lemma 6, Theorem 4 | `IsRemovableCluster`, `IsRemovableWithDriverSet`, `isRemovableCluster_iff_exists_isRemovableWithDriverSet`, `corollary_removable_edge_sets`, `lemma_stable_dag`, `theorem_structural_stabilizability_repaired`, `theorem_structural_stabilizability_of_single_direct_clusters` |
| `Papers/arxiv_2408_08263/StructuralExamples.lean` | Section VI Note 3 counterexample & multi-cluster witness | `erratum_3_edge_disjoint_shared_vertex_counterexample`, `example_vertex_disjoint_stabilization_witness` |

## Minor Source Notation Notes

- At `main.tex:331` and `main.tex:348–349`, Definition 4 introduces $\mathcal{T}_{ij}$ for a trail
  from $i$ to $j$, whereas Theorem 2 (`main.tex:335`) writes $\mathcal{T}_{ji} = \{(j, p), (p, q),
  (q, i)\}$ and lines 348–349 write $\mathcal{T}_{ij}$ for the same trail from $j$ to $i$; Lean
  uses the explicit 4-node predicate `IsTrailThree A j p q i`.
- At `main.tex:359` (Lemma 3), the zero-support clause writes "$v_{k\ell}(t) = 0$ for any $k, \ell$
  that satisfy $k \neq i$ or $\ell \neq j$" (copied from Lemma 2) where the intended support is the
  pair of driver entries $(p, j)$ and $(i, q)$ from Eq. (13), as used throughout Appendix A
  (`main.tex:778–835`); `lemma_joint_design` states the support directly via
  `Matrix.single p j u_pj + Matrix.single i q u_iq`.
