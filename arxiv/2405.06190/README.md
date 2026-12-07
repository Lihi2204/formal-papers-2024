# Geometric Approaches to Matrix Normalization and Graph Balancing (`arXiv:2405.06190`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tom Needham and Clayton Shonkwiler, *Geometric Approaches to Matrix
Normalization and Graph Balancing* (`arXiv:2405.06190`, *Forum of Mathematics, Sigma*, 2025).

## Formalization Notes

This document records two compiled-source statement discrepancies encountered while formalizing
Tom Needham and Clayton Shonkwiler, *Geometric Approaches to Matrix Normalization and Graph
Balancing* (`arXiv:2405.06190`, `main.tex`), together with the
corresponding machine-checked counterexamples and adjusted formulations in
`namespace Papers.arxiv_2405_06190`.

### 1. Differentiability of $s(A) = \sum_{i=1}^d |\lambda_i|^2$ on $\mathcal{U}_d$ (`lem:gradient dot product` and `lem:torus gradient dot product`)

- **Source location**: §3.1, `lem:gradient dot product` (`main.tex:483-512`), and §4.2,
  `lem:torus gradient dot product` (`main.tex:842-851`), in `arXiv:2405.06190`.
- **Source statement and proof step**: For arbitrary $A \in \mathcal{U}_d$, `lem:gradient dot
  product` states
  $$\langle -\mathrm{grad}\,\overline{E}(A), \mathrm{grad}\,s(A) \rangle = 8 s(A) \overline{E}(A)$$
  (and `lem:torus gradient dot product` states the analogous identity for $\overline{B}$), where
  $\mathrm{grad}\,s(A)$ is the intrinsic Riemannian gradient of $s(A) = \sum_{i=1}^d |\lambda_i|^2$
  in $\mathcal{U}_d$, computed in `main.tex:496-510` via the ambient gradient $\nabla s(A)$ and the
  directional derivative $D s(A)(A)$.
- **Discrepancy and counterexample**: Although $s : \mathbb{C}^{d \times d} \to \mathbb{R}$ is
  continuous everywhere (`continuous_eigNormSqSum`), it is not differentiable at matrices with
  non-semisimple repeated eigenvalues, either on $\mathbb{C}^{d \times d}$ or when restricted to
  $\mathcal{U}_d$. Concretely, for $d = 3$, at the real unit-norm matrix
  $$A = \frac{1}{\sqrt{2}}(E_{00} + E_{12}) \in \mathcal{U}_3,$$
  along the smooth curve $\gamma(t) = \sqrt{1 - t^2}\,A + t E_{21} \in \mathcal{U}_3$
  ($t \in (-1, 1)$), the characteristic polynomial of $\gamma(t)$ is
  $(X - \sqrt{(1 - t^2)/2})(X^2 - t\sqrt{(1 - t^2)/2})$, so
  $$s(\gamma(t)) = \frac{1 - t^2}{2} + 2 |t| \sqrt{\frac{1 - t^2}{2}},$$
  which has distinct one-sided derivatives $\pm\sqrt{2}$ at $t = 0$. This is formalized in
  `Papers.arxiv_2405_06190.exists_unitSphere_not_differentiableAt_eigNormSqSum`
  (`Papers/arxiv_2405_06190/UnitSphereFlow.lean`).
- **Formalization**: At every $A \in \mathcal{U}_d$ where $s$ is differentiable over $\mathbb{R}$,
  the Riemannian gradient identities hold verbatim
  (`Papers.arxiv_2405_06190.inner_neg_riemGradEnergy_riemGradEigNormSqSum` in
  `UnitSphereFlow.lean` and
  `Papers.arxiv_2405_06190.inner_neg_riemGradBenergy_riemGradEigNormSqSum` in
  `SphereGraphConvergence.lean`). Moreover, the orbital time derivatives
  $$\frac{d}{dt} s(\overline{\Phi}(A_0, t)) = 8 s(\overline{\Phi}(A_0, t)) \overline{E}(\overline{\Phi}(A_0, t))
    \quad\text{and}\quad
    \frac{d}{dt} s(\overline{\Psi}(A_0, t)) = 8 s(\overline{\Psi}(A_0, t)) \overline{B}(\overline{\Psi}(A_0, t))$$
  hold unconditionally for all $A_0 \in \mathcal{U}_d$ and $t > 0$ via the explicit
  $\mathrm{SL}_d(\mathbb{C}) \times \mathbb{R}_{>0}$ and
  $\mathrm{DSL}_d(\mathbb{C}) \times \mathbb{R}_{>0}$ orbit formulas
  (`hasDerivAt_eigNormSqSum_sphereEnergyFlow` and `hasDerivAt_eigNormSqSum_sphereBenergyFlow`), so
  `prop:non-nilpotency`, `thm:constrained gradient flow`, `prop:torus non-nilpotency`, and
  `thm:torus constrained gradient flow` hold without any additional hypothesis.

### 2. Nilpotent Unit-Norm Balanced Matrices and $d = 2$ Topology (`thm:topology_balanced_graphs`)

- **Source location**: §4.3, `thm:topology_balanced_graphs` (`main.tex:884-890`), in
  `arXiv:2405.06190`.
- **Source statement and proof step**: `thm:topology_balanced_graphs` states that
  $\mathcal{U}\mathcal{N}_d$ and $\mathcal{U}\mathcal{B}_d$ are homotopy equivalent, and similarly
  that $\mathcal{U}\mathcal{N}_d^{\mathbb{R}}$ and $\mathcal{U}\mathcal{B}_d^{\mathbb{R}}$ are
  homotopy equivalent. Its proof (`main.tex:889-890`) argues that by `thm:constrained gradient
  flow` and `thm:torus constrained gradient flow`, both spaces are deformation retracts of the
  space of non-nilpotent unit-norm matrices.
- **Discrepancy and counterexample**: Unlike unit-norm normal matrices (which satisfy
  $s(A) = \|A\|_{\mathrm{F}}^2 = 1 > 0$ and therefore lie in $\mathcal{M}_d$), unit-norm balanced
  matrices can be nilpotent whenever $d \ge 2$: embedding the $2 \times 2$ block
  $$\frac{1}{2}\begin{bmatrix} 1 & 1 \\ -1 & -1 \end{bmatrix}$$
  in the top-left corner yields $A \in \mathcal{U}\mathcal{B}_d^{\mathbb{R}} \subset
  \mathcal{U}\mathcal{B}_d$ with $\|A\|_{\mathrm{F}} = 1$, $B(A) = 0$, and $A^2 = 0$
  (`exists_nilpotent_mem_realUnitBalancedMatrices` and `exists_nilpotent_mem_unitBalancedMatrices`
  in `Papers/arxiv_2405_06190/SphereGraphConvergence.lean`), so $\mathcal{U}\mathcal{B}_d$ is not a
  subset of $\mathcal{U}_d \cap \mathcal{M}_d$. Both unrestricted homotopy-equivalence claims fail
  at $d = 2$:
  - Over $\mathbb{C}$, $\mathcal{U}\mathcal{N}_2 \simeq_{\mathrm{h}} \mathcal{M}_2$ admits a
    retraction-section pair onto $S^3 \subset \mathbb{R}^4$ via $A \mapsto
    (\mathrm{tr}\,A, \det A) / \|(\mathrm{tr}\,A, \det A)\|$, so $\pi_3(\mathcal{U}\mathcal{N}_2)$
    is nontrivial (`nontrivial_pi3_unitNormalMatrices_two` in
    `Papers/arxiv_2405_06190/ComplexBalancedTwo.lean`), whereas
    $\mathcal{U}\mathcal{B}_2 \cong S^3 \ast T^2$ is path-connected with trivial $\pi_3$
    (`pathConnectedSpace_unitBalancedMatrices_two` and `subsingleton_pi3_unitBalancedMatrices_two`
    in `ComplexBalancedTwo.lean`). Consequently, $\mathcal{U}\mathcal{N}_2$ and
    $\mathcal{U}\mathcal{B}_2$ are not homotopy equivalent
    (`not_homotopyEquiv_unitNormal_unitBalanced_two` in
    `Papers/arxiv_2405_06190/BalancedGraphTopology.lean`).
  - Over $\mathbb{R}$,
    $$\mathcal{U}\mathcal{B}_2^{\mathbb{R}} =
      \left\{\begin{bmatrix} a & b \\ c & e \end{bmatrix} \in \mathbb{R}^{2 \times 2}
      \;\middle|\; a^2 + b^2 + c^2 + e^2 = 1,\; b^2 = c^2\right\} \cong S^2 \cup_{S^1} S^2$$
    is simply connected (`simplyConnectedSpace_realUnitBalancedMatrices_two`), whereas
    $\mathcal{U}\mathcal{N}_2^{\mathbb{R}}$ is not simply connected
    (`not_simplyConnectedSpace_realUnitNormalMatrices_two`, matching the remark in `main.tex:640`).
    Consequently, $\mathcal{U}\mathcal{N}_2^{\mathbb{R}}$ and
    $\mathcal{U}\mathcal{B}_2^{\mathbb{R}}$ are not homotopy equivalent
    (`not_homotopyEquiv_realUnitNormal_realUnitBalanced_two` in
    `Papers/arxiv_2405_06190/BalancedGraphTopology.lean`).
- **Formalization**: Following the proof in `main.tex:889-890`, the unit-sphere gradient flows
  exhibit $\mathcal{U}\mathcal{N}_d$ and $\mathcal{U}\mathcal{B}_d \cap \mathcal{M}_d$ as strong
  deformation retracts of $\mathcal{U}_d \cap \mathcal{M}_d$, and
  $\mathcal{U}\mathcal{N}_d^{\mathbb{R}}$ and
  $\mathcal{U}\mathcal{B}_d^{\mathbb{R}} \cap \mathcal{M}_d^{\mathbb{R}}$ as strong deformation
  retracts of $\mathcal{U}_d^{\mathbb{R}} \cap \mathcal{M}_d^{\mathbb{R}}$, yielding the homotopy
  equivalences
  $$\mathcal{U}\mathcal{N}_d \simeq_{\mathrm{h}} (\mathcal{U}\mathcal{B}_d \cap \mathcal{M}_d)
    \quad\text{and}\quad
    \mathcal{U}\mathcal{N}_d^{\mathbb{R}} \simeq_{\mathrm{h}}
      (\mathcal{U}\mathcal{B}_d^{\mathbb{R}} \cap \mathcal{M}_d^{\mathbb{R}})$$
  for all $d \in \mathbb{N}$ (`unitNormalHomotopyEquivNonNilpotentUnitBalanced` and
  `realUnitNormalHomotopyEquivRealNonNilpotentUnitBalanced` in `BalancedGraphTopology.lean`). For
  $d \le 1$, every $d \times d$ matrix is both normal and balanced, so the unrestricted spaces are
  equal and homotopy equivalent (`unitNormalHomotopyEquivUnitBalancedOfLeOne` and
  `realUnitNormalHomotopyEquivRealUnitBalancedOfLeOne`).

## Source & Attribution

- **Title**: *Geometric approaches to matrix normalization and graph balancing*
- **Author(s)**: Tom Needham, Clayton Shonkwiler
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2405.06190 (`arXiv:2405.06190v2`); DOI: https://doi.org/10.1017/fms.2025.10105; Forum of Mathematics, Sigma
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, and constructive remarks
in `main.tex` are formalized inside
`namespace Papers.arxiv_2405_06190` (exported via `Papers/arxiv_2405_06190.lean`) under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external
megatheorems, and zero unproved hypotheses.

- **Source statement repairs**: Two statement discrepancies in the compiled preprint (`lem:gradient
  dot product` / `lem:torus gradient dot product` on differentiability of $s(A)$ on $\mathcal{U}_d$,
  and `thm:topology_balanced_graphs` on nilpotent unit-norm balanced matrices and the $d = 2$
  complex and real cases) are accompanied by machine-checked counterexamples and adjusted formulations; see
  `## Formalization Notes`.
- **Figures**: Figure 5 (`fig:2x2picture`, `main.tex:629-634`, referenced in `main.tex:640`),
  illustrating the failure of simple connectedness of $\mathcal{U}\mathcal{N}_2^{\mathbb{R}}$, is
  formalized in `NilpotentTopology.lean` (`exists_nontrivial_fundamentalGroup_realUnitNormalMatrices_two`,
  `not_simplyConnectedSpace_realUnitNormalMatrices_two`). Figure 2 (`fig:energyplot`,
  `main.tex:304-309`) plots $E$ on real $2 \times 2$ off-diagonal matrices to illustrate
  `rem:convexity`, whose algebraic counterexample and segment formula are formalized in
  `MomentumCritical.lean` (`nonNormalEnergy_counterexample_segment`,
  `not_quasiconvexOn_nonNormalEnergy`). Figures 1, 3, 4, and 6 (`fig:balancing` at
  `main.tex:195-200`, `fig:distance comparison` at `main.tex:406-413`, `fig:restricted distance
  comparison` at `main.tex:554-561`, and `fig:balanced graph` at `main.tex:873-878`) report
  empirical numerical experiments and graph visualizations rather than mathematical theorem
  statements.

## Module Map

| Module | Paper section(s) | Mathematical content |
|:--- |:--- |:--- |
| `Defs.lean` | §1–§4 | Matrix spaces ($\mathcal{N}_d$, $\mathcal{U}_d$, $\mathcal{U}\mathcal{N}_d$, $\mathcal{U}\mathcal{N}_d^{\mathbb{R}}$, $\mathcal{P}_d$, $\mathcal{M}_d$, $\mathcal{P}_d^{\mathbb{R}}$, $\mathcal{M}_d^{\mathbb{R}}$, $\mathcal{B}_d$, $\mathcal{U}\mathcal{B}_d$, $\mathcal{U}\mathcal{B}_d^{\mathbb{R}}$), energies ($E$, $\overline{E}$, $B$, $\overline{B}$), eigenvalue norm-square sum $s(A)$, gradients, `IsInvex`, and `IsHomotopyKConnected` |
| `MomentumMap.lean` | §2.1 | Henrici departure-from-normality bound and $\mathrm{SU}(d)$-equivariant symplectic momentum map $\mu(A) = [A, A^{\mathrm{H}}]$ |
| `MomentumCritical.lean` | §2.2 | Jacobson's commutator lemma, $\nabla E(A) = -4[A, [A, A^{\mathrm{H}}]]$, critical-point characterization, invexity, and $d \ge 2$ non-quasiconvexity |
| `LojasiewiczFlow.lean` | §2.3, §2.4 | Global $\theta = 3/4$ Łojasiewicz inequality for $E$, unconstrained gradient flow $\Phi$, $\mathrm{SL}_d(\mathbb{C})$ conjugation orbit, spectral preservation, nilpotent convergence to $0$, and quantitative distance bound |
| `SphereGradient.lean` | §3.1, §4.2 | Intrinsic Riemannian gradients $\mathrm{grad}\,\overline{E}$ and $\mathrm{grad}\,\overline{B}$, round-sphere `TauCeti.Manifold.mgradient` identification, and continuity plus radial Euler identity of $s(A)$ |
| `UnitSphereFlow.lean` | §3.1 | Unit-sphere flow $\overline{\Phi}$, $\mathrm{SL}_d(\mathbb{C}) \times \mathbb{R}_{>0}$ orbit formula, orbital derivative of $s(A)$, `lem:gradient dot product`, and $d = 3$ non-differentiability counterexample |
| `UnitSphereConvergence.lean` | §3.1, §4.3 | Nilpotency of non-minimizing critical points, spherical $\theta = 3/4$ Łojasiewicz bound, `thm:constrained gradient flow`, `cor:no local mins`, and spherical strong deformation retractions onto $\mathcal{U}\mathcal{N}_d$ and $\mathcal{U}\mathcal{N}_d^{\mathbb{R}}$ |
| `DeformationRetract.lean` | §3.2, §3.3 | Compactified unconstrained flow and strong deformation retractions $\mathcal{M}_d \to \mathcal{U}\mathcal{N}_d$ and $\mathcal{M}_d^{\mathbb{R}} \to \mathcal{U}\mathcal{N}_d^{\mathbb{R}}$ |
| `NilpotentVariety.lean` | §3.2 | Irreducibility and complex Krull dimension $d(d - 1)$ of the nilpotent cone $\mathcal{P}_d$ (`lem:nilpotent_variety`) |
| `NilpotentCone.lean` | §3.2, §3.3 | Smooth embedded Jordan-orbit submanifold stratifications of $\mathcal{P}_d^{\mathbb{R}}$ (codimension $\ge d$) and $\mathcal{P}_d$ (real codimension $\ge 2 d$) |
| `SubmanifoldPushoff.lean` | §3.2 | Relative cube push-off away from countable families of submanifold plaques |
| `ComplementHomotopy.lean` | §3.2, §3.3 | Homotopy groups of smooth submanifold complements (`lem:fundamental_group_complement`) and $k$-connectedness of $\mathcal{M}_d$ and $\mathcal{M}_d^{\mathbb{R}}$ |
| `NilpotentTopology.lean` | §3.2, §3.3 | Homotopy $k$-connectedness of $\mathcal{U}\mathcal{N}_d$ ($k + 2 \le 2 d$) and $\mathcal{U}\mathcal{N}_d^{\mathbb{R}}$ ($k + 2 \le d$), plus tightness at $d = 1$ and $d = 2$ |
| `TorusMomentMap.lean` | §4 | Maximal torus $\mathrm{DSU}(d) \subset \mathrm{SU}(d)$ and equivariant momentum map $\mu_\Delta(A) = \mathrm{diag}([A, A^{\mathrm{H}}])$ |
| `UnbalancedCritical.lean` | §4.1 | Euclidean gradient $\nabla B$, balanced critical points, invexity, $d \ge 3$ non-quasiconvexity, and global $\theta = 3/4$ Łojasiewicz bound for $B$ |
| `TorusBalancing.lean` | §4.1 | Unconstrained balancing flow $\Psi$, $\mathrm{DSL}_d(\mathbb{C})$ diagonal scaling, invariants, convergence, and nilpotent nonnegative (DAG) convergence to $0$ |
| `SphereGraphBalancing.lean` | §4.2 | Unit-sphere balancing flow $\overline{\Psi}$, $\mathrm{DSL}_d(\mathbb{C}) \times \mathbb{R}_{>0}$ entrywise scaling, support/real/nonnegativity preservation, and orbital derivative of $s(A)$ |
| `SphereGraphConvergence.lean` | §4.2, §4.3 | `lem:torus gradient dot product`, `prop:torus critical points`, `thm:torus constrained gradient flow`, nilpotent balanced counterexamples ($d \ge 2$), and spherical strong deformation retractions onto $\mathcal{U}\mathcal{B}_d \cap \mathcal{M}_d$ and $\mathcal{U}\mathcal{B}_d^{\mathbb{R}} \cap \mathcal{M}_d^{\mathbb{R}}$ |
| `ComplexBalancedTwo.lean` | §4.3 | Nontriviality of $\pi_3(\mathcal{U}\mathcal{N}_2)$ and path-connectedness plus vanishing $\pi_3$ of $\mathcal{U}\mathcal{B}_2$ |
| `BalancedGraphTopology.lean` | §4.3 | Non-nilpotent homotopy equivalences $\mathcal{U}\mathcal{N}_d \simeq_{\mathrm{h}} (\mathcal{U}\mathcal{B}_d \cap \mathcal{M}_d)$ and $\mathcal{U}\mathcal{N}_d^{\mathbb{R}} \simeq_{\mathrm{h}} (\mathcal{U}\mathcal{B}_d^{\mathbb{R}} \cap \mathcal{M}_d^{\mathbb{R}})$, $d \le 1$ equality, and $d = 2$ complex and real counterexamples |

## Key Theorem Correspondence

| Source label (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| §2.1 (`prop:henrici bound`) | `henrici_exists_normal_dist_le`, `henrici_dist_normal_le` |
| §2.1 (`prop:momentum_map`) | `su_conjugation_isEquivariantMomentMap`, `su_conjugation_momentMap_eq_tracelessHermitian` |
| §2.2 (`thm:critical points`, `lem:jacobson`, `rem:convexity`) | `criticalPoint_nonNormalEnergy_iff`, `jacobson_nilpotent_of_commute`, `isInvex_nonNormalEnergy`, `not_quasiconvexOn_nonNormalEnergy` |
| §2.3 (`thm:unconstrained gradient flow`, `cor:henrici`, `cor:nilpotent_flow_to_zero`) | `tendsto_energyFlow`, `energyFlowLimit_roots_charpoly`, `energyFlowLimit_isRealMatrix`, `norm_sq_sub_energyFlowLimit_eq_normalityDepartureSq`, `energyFlow_bounded_away_from_zero_of_not_isNilpotent`, `energyFlowLimit_eq_zero_of_isNilpotent` |
| §2.4 (`prop:Lojasiewicz inequality`, `prop:distance bound`) | `lojasiewicz_nonNormalEnergy`, `fisher_lojasiewicz_nonNormalEnergy`, `norm_sub_energyFlowLimit_le`, `exists_energyFlowLimit_dist_bound` |
| §3.1 (`thm:constrained gradient flow`, `cor:no local mins`, `prop:intrinsic gradient`, `lem:gradient dot product`, `prop:non-nilpotency`, `prop:critical points`) | `tendsto_sphereEnergyFlow`, `isStarNormal_of_isLocalMin_restrictedNonNormalEnergy`, `riemGradEnergy_eq_of_mem_unitSphere`, `mvfderiv_coe_mgradient_nonNormalEnergy_sphere`, `inner_neg_riemGradEnergy_riemGradEigNormSqSum`, `hasDerivAt_eigNormSqSum_sphereEnergyFlow`, `not_isNilpotent_sphereEnergyFlow`, `not_isNilpotent_sphereEnergyFlowLimit`, `isNilpotent_of_riemGradEnergy_eq_zero` |
| §3.2 (`cor:unit_normal_deformation_retract`, `thm:topology_unit_normal`, `lem:nilpotent_variety`, `lem:fundamental_group_complement`) | `unitNormalMatrices_strongDeformationRetract`, `unitNormalMatrices_isHomotopyKConnected`, `unitNormalMatrices_connectedSpace`, `unitNormalMatrices_simplyConnectedSpace`, `isIrreducible_nilpotentVariety`, `topologicalKrullDim_nilpotentVariety`, `submanifoldComplement_homotopyGroupMulEquiv` |
| §3.3 (`thm:topology_unit_normal_real`, `lem:nilpotent_cone_structure_real`, tightness remark) | `realUnitNormalMatrices_isHomotopyKConnected`, `real_nilpotentCone_union_submanifolds`, `not_pathConnectedSpace_realUnitNormalMatrices_one`, `not_simplyConnectedSpace_realUnitNormalMatrices_two` |
| §4 intro (`main.tex:689-694`) | `isMaximalTorus_diagSpecialUnitary`, `dsu_conjugation_isEquivariantMomentMap`, `dsu_linearActionMomentMap_apply` |
| §4.1 (`thm:torus critical points`, convexity remark, `thm:benergy flow`) | `criticalPoint_unbalancedEnergy_iff`, `isInvex_unbalancedEnergy`, `not_quasiconvexOn_unbalancedEnergy`, `lojasiewicz_unbalancedEnergy`, `tendsto_benergyFlow`, `benergyFlow_nilpotent_nonneg_tendsto_zero` |
| §4.2 (`thm:torus constrained gradient flow`, `prop:torus intrinsic gradient`, `lem:torus gradient dot product`, `prop:torus non-nilpotency`, `prop:torus critical points`) | `tendsto_sphereBenergyFlow`, `sphereBenergyFlowLimit_mem_unitBalancedMatrices`, `sphereBenergyFlowLimit_eq_zero_of_eq_zero`, `isRealMatrix_sphereBenergyFlowLimit`, `isNonnegMatrix_sphereBenergyFlowLimit`, `riemGradBenergy_eq_of_mem_unitSphere`, `inner_neg_riemGradBenergy_riemGradEigNormSqSum`, `not_isNilpotent_sphereBenergyFlow`, `isNilpotent_of_riemGradBenergy_eq_zero` |
| §4.3 (`thm:topology_balanced_graphs`) | `unitNormalHomotopyEquivNonNilpotentUnitBalanced`, `realUnitNormalHomotopyEquivRealNonNilpotentUnitBalanced`, `unitNormalHomotopyEquivUnitBalancedOfLeOne`, `realUnitNormalHomotopyEquivRealUnitBalancedOfLeOne`, `not_homotopyEquiv_unitNormal_unitBalanced_two`, `not_homotopyEquiv_realUnitNormal_realUnitBalanced_two` |
