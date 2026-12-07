# Mathematical Program Networks (`arXiv:2404.03767v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Forrest Laine, *Mathematical Program Networks* (`arXiv:2404.03767v2`,
dated April 23, 2024; initial submission March 28, 2024).

## Formalization Notes

The notes below record compiled statement and algorithm discrepancies identified in Forrest Laine,
*Mathematical Program Networks* (`arXiv:2404.03767v2`, April 23, 2024), together with their
compiling genuine-carrier counterexamples and sharp mathematical repairs formalized under standard
Lean axioms inside `namespace Papers.arxiv_2404_03767`.

### 1. Slice of Joint Closure vs. Closure of Parameter Slice (`dev.tex:23-53, 146-200`)

- **Compiled locations**:
  - Lemma 1 (`dev.tex:23-43`, proof step at `dev.tex:52`),
  - Lemma 4 (`dev.tex:146-153`),
  - Corollary 3 (`dev.tex:173-178`),
  - Corollary 4 (`dev.tex:191-196`).
- **Mathematical note**:
  In the proof of Lemma 1 (`dev.tex:52`), the inclusion
  $(\overline{C})_{\mathbf{w}} \setminus C_{\mathbf{w}} \subset \partial(C_{\mathbf{w}})$ identifies
  the parameter slice of the joint closure $(\overline{C})_{\mathbf{w}} =
  \{\mathbf{x} \mid (\mathbf{x}, \mathbf{w}) \in \overline{C}\}$ with the closure of the parameter
  slice $\overline{C_{\mathbf{w}}}$. For a single mixed halfspace polyhedron $C$, every nonempty
  slice satisfies $\overline{C_{\mathbf{w}}} = (\overline{C})_{\mathbf{w}}$
  (`Convex.IsMixedPolyhedron.closure_slice_eq_of_nonempty`), so Lemma 1 holds **unconditionally**
  when $C$ is a mixed halfspace polyhedron (`parametricSolGraph_eq_closed_inter_of_isMixedPolyhedron`).
  For a finite union $U = \bigcup_{j \in J} U^j$ of mixed halfspace polyhedra, however, a point
  $(\mathbf{x}^*, \mathbf{w}) \in U$ can satisfy $(\mathbf{x}^*, \mathbf{w}) \in \overline{U^j}$
  ($j \in \gamma_U(\mathbf{x}^*, \mathbf{w})$) while the parameter slice $(U^j)_{\mathbf{w}}$ is
  empty: specifically, for $U^0 = \{(0, 0)\}$ and $U^1 = \{(x, w) \in \mathbb{R} \times \mathbb{R}
  \mid w > 0\}$ with continuous linear (and quadratic) cost $f(x, w) = x$, $(0, 0)$ is a local
  minimizer on $(U^0 \cup U^1)_0 = \{0\}$, yet $1 \in \gamma_U(0, 0)$ and
  $(\overline{U^1})_0 = \mathbb{R}$ admits no local minimizer of $f(\cdot, 0)$.
- **Counterexamples (`ParametricOpt.lean`)**:
  - `exists_counterexample_lemma_closure` (counterexample to $S = \hat{S} \cap C$ on the nonempty 2-piece
    polyhedral union $C = U^0 \cup U^1$),
  - `exists_counterexample_biUnion_activeClosurePieces` (counterexample to the $(\Rightarrow)$ implication of
    Lemma 4 and the $(\subseteq)$ inclusions of Corollaries 3 and 4 on two mixed-polyhedron
    pieces).
- **Repairs (`ParametricOpt.lean`, `QPNPolyhedral.lean`)**:
  - `closedParametricSolGraph_inter_subset` and
    `mem_parametricSolGraph_biUnion_of_forall_activeClosurePieces` establish the $(\supseteq)$ /
    $(\Leftarrow)$ directions unconditionally.
  - `parametricSolGraph_eq_closed_inter_of_slice_closure`,
    `mem_parametricSolGraph_biUnion_iff_of_slice_closure`,
    `parametricSolGraph_biUnion_eq_powerset_of_slice_closure`, and
    `exists_pos_parametricSolGraph_biUnion_inter_ball_eq_of_slice_closure` establish the full
    identities under slice-closure compatibility.
  - Replacing $\overline{U^j}$ membership by slice-closure membership
    `sliceClosureDomain (U j) = {p | p.1 ∈ closure (slice (U j) p.2)}` yields an **unconditional**
    mixed-polyhedron union formula (`mem_parametricSolGraph_biUnion_iff_of_isMixedPolyhedron`,
    `parametricSolGraph_biUnion_eq_of_isMixedPolyhedron`) whose domain sets remain mixed halfspace
    polyhedra by Fourier–Motzkin projection (`isMixedPolyhedron_sliceClosureDomain`), allowing
    Lemma 7 (`MPN.IsQPN.isPolyhedralUnion_solutionGraph`) and Corollary 5
    (`MPN.IsQPN.isPolyhedralUnion_equilibriumSet`) to hold **unconditionally** as stated.

### 2. Active-Set Partition, Linear Cost Term, and LICQ in Algorithm 2 (`comp.tex:51-93`)

- **Compiled location**: Algorithm 2 (`comp.tex:70, 74`) and
  accompanying discussion (`comp.tex:91-93`).
- **Mathematical notes**:
  1. Line 70 writes $I_a = I_{\mathrm{strong}} \cap \hat{I}$ for $\hat{I} \in
     \mathcal{P}(I_{\mathrm{weak}})$, whereas $I_{\mathrm{strong}}$ and $I_{\mathrm{weak}}$ are
     disjoint and the text on line 93 specifies $I_a = I_{\mathrm{strong}} \cup \hat{I}$.
  2. Line 74 writes stationarity as $\mathbf{Q}_J \mathbf{x} = (\mathbf{A}^\intercal)_J
     \boldsymbol{\lambda}$, omitting the linear cost term $+\mathbf{q}_J$ included in Algorithm 1
     (`comp.tex:41`) and Algorithm 4 (`comp.tex:220, 232`).
  3. Even with $I_a = I_{\mathrm{strong}} \cup \hat{I}$ and $+\mathbf{q}_J$ restored, enumerating
     $\hat{I} \in \mathcal{P}(I_{\mathrm{weak}})$ from a single dual multiplier certificate
     $\boldsymbol{\lambda}^*$ is locally complete around $\mathbf{x}^*$ when the active constraint
     rows restricted to decision coordinates $J$ are linearly independent (`HasDecisionLICQ`), so
     multipliers are unique; when active rows wrt $J$ are linearly dependent, a single positive
     certificate such as $\boldsymbol{\lambda}^* = (\tfrac{1}{2}, \tfrac{1}{2})$ for
     $\min_{x_0} \tfrac{1}{2}x_0^2 + x_0$ subject to $x_0 \ge 0$ and $x_0 - x_1 \ge 0$ at
     $\mathbf{x}^* = (0, 0)$ yields $I_{\mathrm{weak}} = \emptyset$ and collapses the union to
     $\{(0, 0)\}$.
- **Counterexamples (`LocalQP.lean`)**:
  - `zero_notMem_biUnion_inter_nonLICQCounterexampleQP` (line 70 $\cap$ vs. $\cup$),
  - `sol_notMem_omittedLinearCostPiece` (line 74 omitted $+\mathbf{q}_J$),
  - `ball_inter_localQPSolGraph_ne_nonLICQCounterexampleQP` (non-LICQ incompleteness from a single
    dual certificate).
- **Repairs (`LocalQP.lean`)**:
  - `QuadraticProgram.localQPSolGraph_subset_subvectorSolGraph` and
    `QuadraticProgram.mem_localQPSolGraph_self` (unconditional soundness and reference membership),
  - `QuadraticProgram.exists_ball_inter_localQPSolGraph_eq_of_hasDecisionLICQ` (local completeness
    under `HasDecisionLICQ`),
  - `QuadraticProgram.exists_ball_inter_activeSubsetsQPSolGraph_eq` (unconditional local
    completeness when ranging over all subsets of `activeConstraints xStar`).

### 3. Feasible-Set Restriction in Algorithm 3 (`comp.tex:121-151`)

- **Compiled location**: Algorithm 3 (`comp.tex:144-146`).
- **Mathematical note**:
  Line 146 defines $\tilde{S}^i = \bigcap_l Z^{i,l}$ with $Z^{i,l} = S^{i,l} \cup (C^l)'$ without
  intersecting with node $i$'s combined feasible set $U = C^i \cap \bigcap_{(i,j)\in E} S^j$ as in
  Corollary 4 (Eq. (33), `dev.tex:194`). Points outside every $C^l$ lie in
  every $(C^l)'$ and thus belong to the bare intersection $\bigcap_l Z^{i,l}$ even when infeasible
  and arbitrarily close to $\mathbf{x}^*$.
- **Counterexample (`LocalQP.lean`)**:
  - `ball_inter_qpnBarePieceInter_ne_nodeSolGraphStep` on `bareInterCounterexampleMPN`.
- **Repairs (`LocalQP.lean`)**:
  - `MPN.exists_ball_inter_qpnFeasiblePieceInter_eq_of_closure` and
    `MPN.exists_ball_inter_qpnFeasiblePieceInter_eq_of_isClosed` (intersecting with
    `M.nodeFeasibleSet S i` as `qpnFeasiblePieceInter`).

### 4. Dual Multiplier Upper Bounds in Algorithm 4 (`comp.tex:154-240`)

- **Compiled location**: Algorithm 4 (`comp.tex:193-195, 210, 214`).
- **Mathematical note**:
  Line 214 sets the third block of upper bounds in $\mathbf{u}$ to $\mathbf{0}_m$ alongside
  $\mathbf{l}_3 = \mathbf{0}_m$ (line 210) (and lines 193–195 write $\mathbf{A}^i_{J^i, J}$ for the
  $m^i \times n^i$ block $\mathbf{A}^i_{\cdot, J^i}$ whose transpose enters $-\tilde{\mathbf{A}}^\intercal$
  on line 220). Under the LMCP definition (`comp.tex:7-16`), setting $\mathbf{l}_3 = \mathbf{u}_3 =
  \mathbf{0}_m$ pins $\boldsymbol{\lambda} = \mathbf{0}_m$ and leaves $\mathbf{w}_{1,3} -
  \mathbf{w}_{2,3}$ unconstrained rather than enforcing $0 \le \boldsymbol{\lambda} \perp
  \mathbf{A}\mathbf{x} + \mathbf{b} \ge 0$. Setting $\mathbf{u}_3 = +\boldsymbol{\infty}_m$ yields
  the exact joint KKT system.
- **Counterexample (`EquilibriumSearch.lean`)**:
  - `exists_counterexample_nashQPLMCP_literalZeroUpper`.
- **Repair (`EquilibriumSearch.lean`)**:
  - `nashQPLMCP` and `nashQPLMCP_isSolution_iff_isEquilibrium`.

### 5. Descendant Decision Indices in Algorithm 5 (`comp.tex:246-280`)

- **Compiled location**: Algorithm 5 (`comp.tex:263, 268`).
- **Mathematical note**:
  Lines 263 and 268 write private decision indices $J^i$ when testing piece-wise optimality at
  layer $L_d$, whereas MPN node optimality (Section 3, `formulation.tex`), line 264, line 272, and
  Example 6.1 (`examples/ridge.tex:80`) optimize over all descendant decision indices
  $I^i = \bigcup_{j \in D^i} J^j$. Testing only $J^i$ at an ancestor node can accept non-equilibrium
  iterates when child solution graphs couple $x_{J^i}$ with child variables.
- **Counterexample (`EquilibriumSearch.lean`)**:
  - `MPN.exists_counterexample_layerCheck_privateDecisionIndices`.
- **Repair (`EquilibriumSearch.lean`)**:
  - `MPN.isEquilibrium_of_layerAgreement` (using `M.descendantDecisionIndices i`).

## Source & Attribution

- **Title**: *Mathematical Program Networks*
- **Author(s)**: Forrest Laine
- **Copyright**: Copyright © 2024 Forrest Laine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03767 (`arXiv:2404.03767v2`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, corollaries, algorithmic optimality characterizations, and analytical
example theorems in Sections 2–6 of `arXiv:2404.03767v2` are formalized inside
`namespace Papers.arxiv_2404_03767` and proved strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero
conditional conjecture or preprint hypotheses:

- **Shared polyhedral geometry (`PaperLib.Geometry.Convex.{MixedPolyhedron,FourierMotzkin}`)**:
  mixed halfspace polyhedra `Convex.IsMixedPolyhedron` extending `TauCeti.IsConvexPolyhedron`,
  nonempty polyhedral closures and parameter-slice closures, the Boolean algebra of finite
  polyhedral unions `Convex.IsPolyhedralUnion`, and Fourier–Motzkin coordinate projection for
  closed and mixed polyhedra.
- **Sections 2–3 (`Defs.lean`, `Formulation.lean`)**: Euclidean dual cones, finite conic hulls,
  closed and open halfspaces, subvector recombination and local-optimum solution graphs,
  Mathematical Program Networks (`MPN`), acyclic well-founded recursion for `MPN.solutionGraph`,
  equilibria `MPN.equilibriumSet`, Corollary 1 (source-node reduction), Corollary 2 (cyclic
  singleton solution-graph degeneracy), and Quadratic Program Networks (`MPN.IsQPN`).
- **Section 4 (`ParametricOpt.lean`, `QPNPolyhedral.lean`)**: parametric optimization closure and
  localization lemmas (Lemmas 1–4, Corollaries 3–4, including exact slice-closure
  characterizations and unconditional mixed-polyhedron union formulas), parametric convex QP
  solution-graph representations (Lemma 5), mixed-halfspace polyhedral closures (Lemma 6), and
  the unconditional polyhedral-union theorems for node solution graphs (Lemma 7) and equilibrium
  sets (Corollary 5) of arbitrary acyclic QPNs.
- **Section 5 (`LocalQP.lean`, `EquilibriumSearch.lean`)**: KKT validation for subvector QPs
  (Algorithm 1), primal-dual polyhedral projection for local QP solution graphs under both full
  active-subset enumeration and decision-variable LICQ (Algorithm 2), local QPN node piece
  intersection and closure filtering (Algorithm 3), Linear Mixed Complementarity Problems (`LMCP`)
  and unconnected QP Nash equilibrium characterization (Algorithm 4), topological depth mappings,
  and bottom-up equilibrium search soundness (Algorithm 5).
- **Section 6 (`Constellation.lean`, `Examples.lean`)**: exact closed-form solution graphs and
  equilibrium set for Example 6.1 (Simple Bilevel QPN), formulation and complete classification of
  all 47 non-isomorphic acyclic transitively-reduced 4-node network configurations in Example 6.2
  (Constellation Game, `example_graphs.tex`), and general `(2M + 1)`-node formulation and
  positive-expansion ↔ polyhedral-disjointness theorem for Example 6.3 (Robust Polyhedral
  Avoidance).

Empirical Monte Carlo cost-reduction statistics over 50,000 random Gaussian trials in Figure 5 and
illustrative numerical solver trajectory plots in Figures 1–4 and 6 are non-theorem empirical
illustrations outside formal theorem scope. Statement discrepancies and pseudocode edge cases
encountered during formalization are documented with compiling counterexamples and adjusted formulations in
`## Formalization Notes`.

## Module Overview

| Module | Source Coverage | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2404_03767/Defs.lean` | Sec. 2, Sec. 3 (`notation.tex`, `formulation.tex`) | `dualCone`, `conicHull`, `halfspaceGe`, `halfspaceGt`, `recombineByIndices`, `subvectorSolGraph`, `IsQuadraticFunc` |
| `Papers/arxiv_2404_03767/Formulation.lean` | Sec. 3 (`formulation.tex`) | `MPNNode`, `MPN`, `MPN.solutionGraph`, `MPN.equilibriumSet`, Cor. 1, Cor. 2, `MPN.IsQPN`, `QuadraticProgram` |
| `Papers/arxiv_2404_03767/ParametricOpt.lean` | Sec. 4.1 (`dev.tex:5-201`) | Lemmas 1–4, Corollaries 3–4, `sliceClosureDomain`, mixed-polyhedron union decomposition, counterexamples |
| `Papers/arxiv_2404_03767/QPNPolyhedral.lean` | Sec. 4.2 (`dev.tex:203-310`) | Lemma 5, Lemma 6, coordinate-split isometry, Lemma 7 (`isPolyhedralUnion_solutionGraph`), Corollary 5 (`isPolyhedralUnion_equilibriumSet`) |
| `Papers/arxiv_2404_03767/LocalQP.lean` | Sec. 5.1 (`comp.tex:21-151`) | Algorithms 1–3 (`IsKKTMultiplier`, `localQPSolGraph`, `activeSubsetsQPSolGraph`, `HasDecisionLICQ`, `qpnFeasiblePieceInter`), counterexamples |
| `Papers/arxiv_2404_03767/EquilibriumSearch.lean` | Sec. 5.2 (`comp.tex:7-17, 154-304`) | `LMCP`, Algorithm 4 (`nashQPLMCP`), `MPN.IsTopologicalDepthMap`, Algorithm 5 (`isEquilibrium_of_layerAgreement`), counterexamples |
| `Papers/arxiv_2404_03767/Constellation.lean` | Sec. 6.2 (`examples/constellation.tex`, `example_graphs.tex`) | `constellationMPN`, `IsTransitivelyReduced`, `ConstellationGraphEquiv`, 47 DAG configurations (`card_validConstellationGraphQuot`) |
| `Papers/arxiv_2404_03767/Examples.lean` | Sec. 6.1, Sec. 6.3 (`examples/ridge.tex`, `examples/robust_avoid.tex`) | `simpleBilevelMPN` closed-form solution graphs, `robustAvoidanceMPN`, positive-expansion ↔ non-collision equivalence |
