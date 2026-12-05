# Networks of Pendula with Diffusive Interactions (`arXiv:2408.02352v1`)

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, and analytical
examples of *Networks of Pendula with Diffusive Interactions* by Riccardo Bonetto, Hildeberto
Jardón-Kojakhmetov, and Christian Kuehn (`arXiv:2408.02352v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
*Networks of Pendula with Diffusive Interactions* by Riccardo Bonetto, Hildeberto
Jardón-Kojakhmetov, and Christian Kuehn (`arXiv:2408.02352v1`). Each entry cites the compiled
manuscript location in `arXiv:2408.02352v1`, explains the mathematical discrepancy, points to a
compiling Lean 4 counterexample on genuine network carriers satisfying the standing assumptions of
the paper, and references the amended statement proved in the formalization.

---

### 1. Connectedness Requirement for the Centre-of-Mass Equilibrium on Odd-Balanced Partitions

- **Compiled source location (`arXiv:2408.02352v1`)**: Section 3.1, Proposition 2 (unlabelled in
  TeX, `sections/general_theory.tex`, lines 112–124): *"Let $\mathcal{A}$ be an anti-synchrony
  space associated to an odd-balanced matched partition. The configuration induced by $\mathcal{A}$
  is an equilibrium for the dynamics of the centre of mass (6), i.e., $(\bar{q},
  \bar{p})|_{\mathcal{A}} = 0$ for all $t$."*
- **Note**: The proof states that if $n$ nodes lie in a non-zero class $\mathcal{W}$, then
  another $n$ nodes lie in $-\mathcal{W}$. Definition 4 (`IsOddBalanced`) imposes degree-matching
  equalities across opposite parts, which force $|\mathcal{W}| = |-\mathcal{W}|$ whenever the
  underlying simple graph $\mathcal{G}$ is connected, but do not constrain relative part sizes across
  disconnected components. On the 3-node graph $K_2 \sqcup K_1$ (one edge $\{0, 1\}$ and isolated
  node $2$), the matched partition $\mathcal{W}_+ = \{0, 1\}$, $\mathcal{W}_- = \{2\}$,
  $\mathcal{W}_0 = \emptyset$ satisfies Definition 4 (`d_{\mathcal{W}_-}(0) = d_{\mathcal{W}_-}(1) =
  d_{\mathcal{W}_+}(2) = 0`), yet $|\mathcal{W}_+| = 2 \ne 1 = |\mathcal{W}_-|$ and the
  anti-synchrony state $q = (1, 1, -1)$, $p = (0, 0, 0)$ has $\bar{q} = 1/3 \ne 0$ and
  $\dot{\bar{p}} = -\frac{1}{3}\sin 1 \ne 0$.
- **Lean counterexamples**: `Papers.arxiv_2408_02352.disconnected_oddBalanced_unequal_card_counterexample`
  (`Papers/arxiv-2408.02352/AntiSynchrony.lean`) and
  `Papers.arxiv_2408_02352.disconnected_centerOfMass_nonzero_counterexample`
  (`Papers/arxiv-2408.02352/CenterOfMass.lean`).
- **Amended theorems**: `Papers.arxiv_2408_02352.IsOddBalanced.card_part_eq_card_part_neg_of_connected`
  (`Papers/arxiv-2408.02352/AntiSynchrony.lean`) proves $|\mathcal{W}| = |-\mathcal{W}|$ for every
  odd-balanced matched partition of a connected graph via a quotient-walk cardinality-ratio
  invariant, and `Papers.arxiv_2408_02352.centerOfMass_eq_zero_of_isOddBalanced_connected`
  (`Papers/arxiv-2408.02352/CenterOfMass.lean`) proves $(\bar{q}, \bar{p}) = (0, 0)$ and
  $(\dot{\bar{q}}, \dot{\bar{p}}) = (0, 0)$ along every anti-synchrony state and orbit on any
  connected graph.

---

### 2. Non-Degeneracy Condition $c_{10} \ne c_{01}$ and Generalized Eigenspace Direction at the Origin

- **Compiled source location (`arXiv:2408.02352v1`)**: Section 3, Lemma 2
  (`sections/general_theory.tex`, lines 291–299): *"Let $c_{10/01} < 0$, then the origin undergoes a
  bifurcation elliptic to mixed, or vice versa, for $\kappa = \kappa^{\textup{crit}}:=
  -\frac{1}{2 c_{10/01} \lambda_l}$, $l \in \{2, \dots, N\}$. The bifurcation takes place in a
  centre manifold that at the origin is tangent to the vector $(v_{l,1}, \dots, v_{l,N}, v_{l,1},
  \dots, v_{l,N})^\intercal$."*
- **Note**:
  1. By Proposition 4 and Remark 3 (`sections/general_theory.tex`, lines 199–285), the eigenvalues
     associated with $\lambda_l > 0$ at the origin satisfy $\mu^2 = -(1 + 2\kappa c_{01}\lambda_l)(1 +
     2\kappa c_{10}\lambda_l)$. In the symmetric case $c_{10} = c_{01} < 0$ — realized by the
     non-negative even analytic interaction $G(x, y) = (x^2 - \frac{1}{2})^2 + (y^2 -
     \frac{1}{2})^2$ (`c10 = c01 = -1`) — one has $\mu^2 = -(1 + 2\kappa c_{10}\lambda_l)^2 \le 0$
     for all $\kappa \in \mathbb{R}$ and $\mu^2 < 0$ for every $\kappa \ne \kappa^{\textup{crit}}$.
     Thus all eigenvalues remain strictly purely imaginary on both sides of $\kappa^{\textup{crit}}$,
     and no elliptic-to-mixed transition occurs. The sign change of $\mu^2$ across
     $\kappa^{\textup{crit}}$ requires $c_{10} \ne c_{01}$ (noted as the generic case on line 427).
  2. At $\kappa = -1/(2 c_{10} \lambda_l)$ with $c_{10} \ne c_{01}$, the Jacobian at the origin acts
     on $(a v_l, b v_l)$ by $J_0 (a v_l, b v_l) = ((1 - c_{01}/c_{10}) b v_l, 0)$. Hence the kernel
     eigenvector is $(v_l, 0)$ (and at $\kappa = -1/(2 c_{01}\lambda_l)$ is $(0, v_l)$), whereas
     $(v_l, v_l)$ satisfies $J_0 (v_l, v_l) \ne 0$ and $J_0^2 (v_l, v_l) = 0$, so $(v_l, v_l)$
     belongs to the two-dimensional generalized $0$-eigenspace $\mathrm{span}\{(v_l, 0), (0, v_l)\}$
     rather than $\ker J_0$.
- **Lean counterexamples**: `Papers.arxiv_2408_02352.degenerate_c10_eq_c01_no_sign_change`,
  `Papers.arxiv_2408_02352.degenerate_c10_eq_c01_completeGraph_two`, and
  `Papers.arxiv_2408_02352.jacobianMatrix_origin_mulVec_diag_ne_zero`
  (`Papers/arxiv-2408.02352/SynchronySpectrum.lean`).
- **Amended theorems**: `Papers.arxiv_2408_02352.zero_eigenspace_critKappa_c10`,
  `Papers.arxiv_2408_02352.zero_eigenspace_critKappa_c01`,
  `Papers.arxiv_2408_02352.origin_eigenvalue_sq_sign_change_c10`, and
  `Papers.arxiv_2408_02352.origin_eigenvalue_sq_sign_change_c01`
  (`Papers/arxiv-2408.02352/SynchronySpectrum.lean`).

---

### 3. Characterization of Odd-Balanced Partitions vs. Bivalent/Trivalent Graphs

- **Compiled source location (`arXiv:2408.02352v1`)**: Section 3, Proposition 5
  (`sections/general_theory.tex`, lines 312–352): *"A graph admits an
  odd-balanced partition if and only if it is bivalent or trivalent."*
- **Note**: Assuming as intended that trivial all-zero partitions ($\mathcal{W}_0 =
  \mathcal{V}$) and constant Laplacian eigenvectors ($\pm \mathbf{1}$ for eigenvalue $0$) are
  excluded (otherwise every nonempty graph trivially satisfies both sides), both directions require
  additional hypotheses:
  1. **Odd-balanced $\nRightarrow$ bivalent or trivalent**: Multi-letter odd-balanced matched
     partitions (with five or more parts) need not give rise to any non-constant Laplacian
     eigenvector taking values in $\{-1, 0, 1\}$. On the connected 5-vertex path graph $P_5$, the
     5-part matched partition $\mathcal{W}_0 = \{2\}$, $\mathcal{W}_{1,\pm} = \{0\}, \{4\}$,
     $\mathcal{W}_{2,\pm} = \{1\}, \{3\}$ is odd-balanced, whereas the nonzero Laplacian eigenvalues
     of $P_5$ are $\frac{3 \pm \sqrt{5}}{2}$ and $\frac{5 \pm \sqrt{5}}{2}$ (all irrational), so
     $P_5$ admits no non-constant eigenvector with entries in $\{-1, 0, 1\}$.
  2. **Trivalent $\nRightarrow$ odd-balanced**: A trivalent Laplacian eigenvector $v \in
     \{-1, 0, 1\}^N$ with eigenvalue $\lambda$ satisfies $2 d_{\mathcal{N}}(i) + d_{\mathcal{Z}}(i)
     = \lambda$ for $v_i = 1$, $2 d_{\mathcal{P}}(j) + d_{\mathcal{Z}}(j) = \lambda$ for $v_j = -1$,
     and $d_{\mathcal{P}}(z) = d_{\mathcal{N}}(z)$ for $v_z = 0$, which allows $d_{\mathcal{Z}}(i)$
     and $d_{\mathcal{N}}(i)$ to vary across $\mathcal{P}$ while keeping $2 d_{\mathcal{N}}(i) +
     d_{\mathcal{Z}}(i)$ constant. On the connected 7-vertex graph $H_7$ with edges
     $\{0,1\}, \{0,2\}, \{1,4\}, \{1,5\}, \{3,4\}, \{3,5\}, \{4,6\}$, the vector
     $v = (1, 1, -1, -1, 0, 0, 0)$ satisfies $L v = 2 v$, yet $d_{\mathcal{Z}}(0) = 0 \ne 2 =
     d_{\mathcal{Z}}(1)$ and $H_7$ admits no nontrivial odd-balanced matched partition at all.
- **Lean counterexamples**: `Papers.arxiv_2408_02352.pathGraph_five_oddBalanced_not_trivalent`,
  `Papers.arxiv_2408_02352.counterexampleH7_trivalent_not_oddBalanced`, and
  `Papers.arxiv_2408_02352.counterexampleH7_no_nontrivial_oddBalanced`
  (`Papers/arxiv-2408.02352/TrivalentReduction.lean`).
- **Amended theorems**: Every non-constant **bivalent** eigenvector ($\mathcal{Z} = \emptyset$, so
  $d_{\mathcal{Z}} \equiv 0$) induces a nontrivial odd-balanced matched partition
  (`Papers.arxiv_2408_02352.IsBivalentEigenvector.isOddBalanced`); a trivalent vector induces an odd-balanced
  3-part partition if and only if it is a Laplacian eigenvector with constant $d_{\mathcal{Z}}$ on
  $\mathcal{P} \cup \mathcal{N}$ (`Papers.arxiv_2408_02352.isOddBalanced_trivalentPartition_iff`); and every
  nontrivial **3-part** odd-balanced matched partition yields a trivalent Laplacian eigenvector
  (`Papers.arxiv_2408_02352.isOddBalanced_threePart_isTrivalentEigenvector`,
  `Papers/arxiv-2408.02352/TrivalentReduction.lean`).

---

### 4. Mixed Quartic Coefficient ($x^2 y^2$) in the Reduced Hamiltonian Expansion

- **Compiled source location (`arXiv:2408.02352v1`)**: Section 3, the reduced Hamiltonian expansion
  (`sections/general_theory.tex`, lines 401–406): expands $K(x, y) = \frac{y^2}{2} - \cos x +
  \kappa \frac{d_\pm}{2} G(2x, 2y) + \kappa d_0 G(x, y)$ with mixed quartic term
  $x^2 y^2 \kappa c_{11} \left(\frac{4}{3} d_\pm + \frac{1}{6} d_0\right)$.
- **Note**: Since $G(X, Y)$ contains $c_{11} X^2 Y^2$, substituting $(2x, 2y)$ gives
  $\frac{d_\pm}{2} c_{11} (2x)^2 (2y)^2 + d_0 c_{11} x^2 y^2 = c_{11} (8 d_\pm + d_0) x^2 y^2$
  (matching the factor $8 d_\pm + d_0$ on the $x^4$ and $y^4$ terms, without dividing by $\binom{4}{2}
  = 6$). For $G(x, y) = x^2 y^2$ ($c_{11} = 1$), $d_\pm = 1$, $d_0 = 0$, $\kappa = 1$, the true
  $x^2 y^2$ coefficient is $8$, whereas $\frac{4}{3} d_\pm + \frac{1}{6} d_0 = \frac{4}{3}$.
- **Lean counterexample**: `Papers.arxiv_2408_02352.xxyy_coeff_erratum_counterexample`
  (`Papers/arxiv-2408.02352/TrivalentReduction.lean`).
- **Formalized statement**: `Papers.arxiv_2408_02352.reducedHamiltonian_xxyy_coeff`
  (`Papers/arxiv-2408.02352/TrivalentReduction.lean`).

---

### 5. Critical Coupling Sign and Mixed-Derivative Sign in the Pitchfork Analysis (and $X_9$ Level-Set Sign)

- **Compiled source location (`arXiv:2408.02352v1`)**: Section 3, Proposition 6
  (`sections/general_theory.tex`, lines 415–465) and double-cusp unfolding
  prose (`sections/general_theory.tex`, lines 473–477).
- **Note**:
  1. Proposition 6 (and lines 407, 455, 460) writes $\kappa^{\textup{crit}} \in \left\{\frac{1}{2
     c_{10} \lambda}, \frac{1}{2 c_{01} \lambda}\right\}$, omitting the minus sign from Lemma 2
     ($\kappa^{\textup{crit}} = -\frac{1}{2 c_{10/01} \lambda} > 0$ for
     $c_{10/01} < 0$). Notably, the cubic jet formulas in lines 457 and 462 were evaluated using the
     negative expression $\kappa^{\textup{crit}} = -\frac{1}{2 c_{01/10} \lambda}$. In addition, for
     $g(x, 0, \kappa) = -\sin x - \kappa d_\pm G_{10}(2x, 0) - \kappa d_0 G_{10}(x, 0) = -(1 + 2\kappa
     c_{10}\lambda) x + O(x^3)$, the mixed partial derivative at $(0, 0, \kappa^{\textup{crit}})$ is
     $\frac{\partial^2 g}{\partial \kappa \partial x}(0, 0, \kappa^{\textup{crit}}) = -2\lambda
     c_{10}$ rather than $+2\lambda c_{10}$ (line 463), and pitchfork branching additionally requires
     non-vanishing of the cubic jet ($c_{02} \ne 0$ along $y$, and $1 + \frac{12 c_{20}}{\lambda
     c_{10}}(8 d_\pm + d_0) \ne 0$ along $x$, noted in lines 455–464).
  2. In line 476, for $F(x, y) = x^4 + y^4 + a x^2 y^2 + \alpha x^2 + \beta y^2$,
     the text writes *"so for $\alpha$ and $\beta$ negative only the origin belongs to the level-set
     [$F = 0$]"*; in fact $(0, 0)$ is the isolated root of $F = 0$ (for $a > -2$) when $\alpha > 0$
     and $\beta > 0$, whereas $\alpha < 0$ already produces nontrivial solutions $(\pm\sqrt{-\alpha},
     0)$ on $F = 0$ (as shown in Figure 3).
- **Lean counterexamples**: `Papers.arxiv_2408_02352.pitchfork_positive_sign_not_critical` and
  `Papers.arxiv_2408_02352.doubleCuspUnfolding_nontrivial_zero_of_neg_alpha`
  (`Papers/arxiv-2408.02352/PitchforkBifurcation.lean`).
- **Amended theorems**: `Papers.arxiv_2408_02352.reducedFSlice_pitchfork_jets`,
  `Papers.arxiv_2408_02352.reducedGSlice_pitchfork_jets`, `Papers.arxiv_2408_02352.reduced_pitchfork_y_of_nondeg`,
  `Papers.arxiv_2408_02352.reduced_pitchfork_x_of_nondeg`, `Papers.arxiv_2408_02352.network_trivalent_pitchfork_y`,
  `Papers.arxiv_2408_02352.network_trivalent_pitchfork_x`, and
  `Papers.arxiv_2408_02352.doubleCuspUnfolding_zero_levelSet_eq_singleton`
  (`Papers/arxiv-2408.02352/PitchforkBifurcation.lean`).

---

### 6. Upper Endpoint of the Critical Bifurcation Interval and Edge-Connectivity Cut Characterization

- **Compiled source location (`arXiv:2408.02352v1`)**: Section 4 (`sections/large_n.tex`),
  Proposition 7 (lines 9–21) and Theorem 2 (lines 29–31).
- **Note**:
  1. Proposition 7 states that for a graph on $N$ nodes with edge-connectivity $\kappa'$, all origin
     critical values $-\frac{1}{2 c \lambda_l}$ ($c \in \{c_{10}, c_{01}\}$) lie in
     $-\frac{1}{2c} \cdot \left[\frac{1}{N}, \frac{N}{2\kappa'}\right]$, citing a linear lower bound
     $\lambda_2 \ge 2\kappa'/N$ on algebraic connectivity. However, on path graphs $P_N$ ($\kappa' =
     1$), $\lambda_2(P_N) = 2 - 2\cos(\pi/N) \sim \pi^2 / N^2 = o(1/N)$ (as the paper itself notes in
     lines 33–36). Already for $N = 5$, $\lambda_2(P_5) = \frac{3 - \sqrt{5}}{2} \approx 0.38197 <
     \frac{2}{5} = \frac{2\kappa'}{N}$ (since $11^2 = 121 < 125 = (5\sqrt{5})^2$), so for $c = -1$
     (`doubleWellInteraction`) the critical value $\kappa^{\textup{crit}}(c_{10}, \lambda_2(P_5)) =
     \frac{1}{3 - \sqrt{5}} = \frac{3 + \sqrt{5}}{4} \approx 1.309 > 1.25 = -\frac{1}{2c}\cdot
     \frac{5}{2\kappa'}$ lies strictly outside the stated interval. Notably, the subsequent
     Lemma 4 (unlabelled in TeX, lines 23–25) — that when $\kappa' \ge \alpha N$ with $\alpha > 0$,
     the bifurcation critical values remain bounded in a finite interval as $N \to \infty$ — **is
     mathematically true**, because $k$-edge-connectivity implies the universal cubic-ratio Fiedler
     lower bound $\lambda_2(\mathcal{G}) \ge \frac{1}{36}(\kappa'/N)^3$.
  2. Theorem 2 (lines 29–31) states that a graph has edge-connectivity $\kappa' = M$ if and only if
     no nonempty proper vertex subset $\mathcal{W} \subset \mathcal{V}$ has fewer than $M$ boundary
     edges. That condition characterizes $M$-edge-connectivity ($\kappa' \ge M$), not equality
     $\kappa' = M$: for instance, on $K_4$ with $M = 1$, every nonempty proper vertex cut has at
     least $3 \ge 1$ edges while $\kappa'(K_4) = 3 \ne 1$.
- **Lean counterexamples**: `SimpleGraph.pathGraph_five_algebraicConnectivity_lt_two_div_card`
  (`PaperLib/Combinatorics/SpectralGraph/ConnectivityBounds.lean`),
  `Papers.arxiv_2408_02352.pathGraph_five_critKappa_not_mem_paper_interval`, and
  `Papers.arxiv_2408_02352.complete_four_edgeConnectivity_ne_one_counterexample`
  (`Papers/arxiv-2408.02352/LargeGraphs.lean`).
- **Amended theorems**: `Papers.arxiv_2408_02352.critKappa_mem_Icc_spectral`,
  `Papers.arxiv_2408_02352.critKappa_mem_Icc_edgeConnectivity` (via
  `SimpleGraph.algebraicConnectivity_ge_cube_ratio_of_isEdgeConnected`),
  `Papers.arxiv_2408_02352.tendsto_bifurcation_interval_bounded_of_linear_edgeConnectivity`,
  `Papers.arxiv_2408_02352.behzad_chartrand_ge_iff`, and `Papers.arxiv_2408_02352.behzad_chartrand_eq_iff`
  (`Papers/arxiv-2408.02352/LargeGraphs.lean`).

## Source & Attribution

- **Title**: Networks of Pendula with Diffusive Interactions
- **Authors**: Riccardo Bonetto, Hildeberto Jardón-Kojakhmetov, Christian Kuehn
- **Copyright**: Copyright © 2024 Riccardo Bonetto, Hildeberto Jardón-Kojakhmetov, Christian Kuehn (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2408.02352 (`arXiv:2408.02352v1`, `math.DS`, submitted 5 August 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed: https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: Provided without warranties of any kind as described in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2408.02352.lean` and `Papers/arxiv-2408.02352/*.lean`) together with `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint `arXiv:2408.02352v1`, translating its definitions, statements, and proofs into Lean 4 and documenting statement discrepancies encountered during formalization. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable mathematical definitions, lemmas, propositions, theorems, and analytical benchmark
computations in Sections 2–5 of `arXiv:2408.02352v1` are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no imported megatheorems and no open-conjecture
hypotheses:

- **Sections 2–4 (`sections/system.tex`, `sections/general_theory.tex`, `sections/large_n.tex`)**:
  Every definition, lemma, proposition, theorem, and asymptotic graph-family calculation ($P_N$ and
  $K_N$) is formalized (with statement discrepancies documented and repaired in `## Formalization Notes`).
- **Section 5 (`sections/simulations.tex`)**: All analytical statements — the double-well critical
  formula $\kappa^{\mathrm{crit}} = 1 / (2\lambda)$, the critical coupling values and transversal
  eigenvalues $\pm i \sqrt{\cos x}$ on $K_2$, and the critical coupling values on $K_3$ ($1/6$) and
  $P_3$ ($1/2$ and $1/6$) — are proved formally. The floating-point numerical trajectory plots
  (Figures 5, 7, and 8) and empirical finite-time Lyapunov exponent estimates (Table 1) are
  numerical simulations rather than formal mathematical theorems and are outside formalization
  scope.

## Section-to-Module Mapping

| Manuscript Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (`sections/system.tex`) | `Papers/arxiv-2408.02352/System.lean` | Even analytic non-negative interactions (`DiffusiveInteraction`), canonical critical coupling (`critKappa`), Hamiltonian and equations of motion (`hamiltonian`, `vectorField`, `vectorField_eq_hamiltonian_partials`, energy conservation `IsOrbit.hamiltonian_eq`), $\mathbb{Z}_2 \times \mathrm{Aut}(\mathcal{G})$ invariance and equivariance (`hamiltonian_symmAction`, `vectorField_symmAction`, Lemma 1), and bounded motion for $H \le 2 - N$ (`bounded_motion_of_hamiltonian_le`, Proposition 1). |
| Section 3.1 (`sections/general_theory.tex`, lines 12–90) | `Papers/arxiv-2408.02352/AntiSynchrony.lean` | Matched partitions (`MatchedPartition`), anti-synchrony subspaces (`antiSynchronySubspace`), odd-balanced partitions (`IsOddBalanced`, Definitions 1–4), connected opposite-part cardinality equality (`IsOddBalanced.card_part_eq_card_part_neg_of_connected`), Neuberger–Sieben–Swift flow invariance (`isOddBalanced_iff_mapsTo_oddDiffVectorField`, Theorem 1), and all four Figure 2 examples ($P_2$, $P_3$, $K_3$, $C_4$). |
| Section 3.1 (`sections/general_theory.tex`, lines 95–196) | `Papers/arxiv-2408.02352/CenterOfMass.lean` | Coupled-pendula anti-synchrony flow invariance (`IsOddBalanced.isOrbit_mem_pendulumAntiSynchronySubspace`), centre-of-mass ODEs (`hasDerivAt_centerOfMass_of_isOrbit`), equilibrium of the centre of mass on odd-balanced subspaces of connected graphs (`centerOfMass_eq_zero_of_isOddBalanced_connected`, Proposition 2), and the strong-coupling $\mu = 1/\kappa$ harmonic oscillator approximation (`rescaled_centerOfMass_harmonic_error_le`, `rescaled_centerOfMass_harmonic_isBigO`, Proposition 3). |
| Section 3 (`sections/general_theory.tex`, lines 197–304) & Section 5.1 | `Papers/arxiv-2408.02352/SynchronySpectrum.lean` | Complete synchrony subspace (`synchronySubspace`), weighted Laplacians and exact Fréchet derivative (`hasFDerivAt_vectorField_eq_jacobianMatrix`), synchronous characteristic polynomial and spectrum (`mem_spectrum_jacobianMatrix_synchronyState_iff`, Proposition 4), absence of Hamiltonian–Hopf bifurcations (`jacobianMatrix_synchronyState_purely_real_or_imag`), origin critical couplings and generalized eigenspace structure (`zero_eigenspace_critKappa_c10`, `origin_eigenvalue_sq_sign_change_c10`, Lemma 2), and $K_2$ transversal eigenvalues (`complete_two_antiSynchrony_transversal_eigenvalues`). |
| Section 3 (`sections/general_theory.tex`, lines 305–414) | `Papers/arxiv-2408.02352/TrivalentReduction.lean` | Bivalent and trivalent Laplacian eigenvectors (`IsBivalentEigenvector`, `IsTrivalentEigenvector`), three-part correspondence and counterexamples (`IsBivalentEigenvector.isOddBalanced`, `isOddBalanced_threePart_isTrivalentEigenvector`, `pathGraph_five_oddBalanced_not_trivalent`, `counterexampleH7_no_nontrivial_oddBalanced`, Proposition 5), eigenvalue identity $\lambda = 2 d_\pm + d_0$ (`laplacian_eigenvalue_eq_two_mul_add`, Lemma 3), and 1-d.o.f. reduced Hamiltonian and quartic Taylor expansion (`reducedHamiltonian_hasDerivAt`, `reducedHamiltonian_xxyy_coeff`). |
| Section 3 (`sections/general_theory.tex`, lines 415–502) & Section 5.1 | `Papers/arxiv-2408.02352/PitchforkBifurcation.lean` | Axis-slice pitchfork jet formulas (`reducedFSlice_pitchfork_jets`, `reducedGSlice_pitchfork_jets`), supercritical and subcritical 1-to-3 symmetric pitchfork bifurcations on the reduced system and full $N$-pendulum network (`reduced_pitchfork_y_of_nondeg`, `reduced_pitchfork_x_of_nondeg`, `network_trivalent_pitchfork_x`, Proposition 6), $K_2$ double-well supercritical pitchfork witness (`doubleWell_K2_pitchfork_witness`), and double-cusp ($X_9$) unfolding zero level-set (`doubleCuspUnfolding_zero_levelSet_eq_singleton`). |
| Section 4 (`sections/large_n.tex`) & Section 5 | `Papers/arxiv-2408.02352/LargeGraphs.lean` | Spectral and edge-connectivity critical-interval bounds (`critKappa_mem_Icc_spectral`, `critKappa_mem_Icc_edgeConnectivity`, Proposition 7), uniform boundedness under linear edge-connectivity scaling (`tendsto_bifurcation_interval_bounded_of_linear_edgeConnectivity`, Lemma 4), Behzad–Chartrand edge-cut characterization (`behzad_chartrand_ge_iff`, `behzad_chartrand_eq_iff`, Theorem 2), $P_N$ and $K_N$ asymptotics (`pathGraph_maxCritKappa_tendsto_atTop`, `pathGraph_minCritKappa_tendsto`, `completeGraph_critKappa_tendsto_zero`), and $K_2$, $K_3$, $P_3$ double-well critical couplings. |
| Reusable Spectral Graph Prerequisites | `PaperLib/Combinatorics/SpectralGraph/ConnectivityBounds.lean` | Universal Laplacian upper bound $\lambda_{\max}(G) \le |V|$ (`SimpleGraph.maxLapEigenvalue_le_card`), universal edge-connectivity Fiedler lower bound $a(G) \ge (\kappa'(G)/|V|)^3 / 36$ (`SimpleGraph.algebraicConnectivity_ge_cube_ratio_of_isEdgeConnected`), exact spectra and edge-connectivities of $K_n$ and $P_n$, and the $P_5$ sharpness witness $a(P_5) < 2\kappa'(P_5)/5$. |

## Verification

Build, lint, and audit the formalization from the repository root with:

```bash
lake build PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds
lake exe runLinter --no-build PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds
lake exe axioms --module 'Papers.arxiv_2408_02352'
```
