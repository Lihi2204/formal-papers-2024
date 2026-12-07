# Duality of quantum geometries (`arXiv:2401.17908v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Naudts, *Duality of quantum geometries* (`arXiv:2401.17908v3`,
compiled source `alpha_arxiv_v3.tex`).

## Scope

- **Scope**: Formalizes all definitions, propositions, constructions, and examples in
  Sections 2–17 of `arXiv:2401.17908v3` (Definitions 3.1, 4.1, 13.1, 14.1; Propositions
  3.2, 4.2, 4.3, 5.1, 5.2, 9.1, 9.2, 9.3, 10.1, 11.1, 12.1, 12.2, 13.2, 14.2, 14.3;
  Assumption A5, with Assumption A6 satisfied on all of $\mathscr{H}$ via bounded operators;
  the quantum exponential family, Kubo transform, explicit GNS representation on
  $\mathbb{C}^N \otimes \mathbb{C}^N$, `U(1)` gauge invariance and the commutative flat
  m-connection from Section 17, and a non-degenerate intended-domain witness with nonzero
  holonomy and curvature; Sections 1 and 18 are expository introduction and conclusion). Five
  discrepancies found in the compiled preprint are repaired with sharp statements and
  accompanied by compiling counterexamples on genuine carriers; see [Formalization Notes](#formalization-notes).
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2401_17908`,
  re-exported by [`Papers/arxiv_2401_17908.lean`](Papers/arxiv_2401_17908/).

## Module Map

| Module | Sections | Contents |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2401_17908/Basic.lean) | Sec. 2 | `QuantumManifold`, Kubo–Mori inner product `kuboMoriInner`, CFC real-power lemmas, `kuboMoriInner_nondegenerate_iff`, `TangentPreHilbert`, `TangentHilbert`, `tangentHilbertEquiv`, `ParamPath`, `coordPath`. |
| [`QuantumConnection.lean`](Papers/arxiv_2401_17908/QuantumConnection.lean) | Secs. 3–6 | `QuantumConnection` (Def. 3.1), `hatTransport` / `hatTransportOp`, adjoint formula (Prop. 3.2), `IsDualConnection` (Def. 4.1), uniqueness and explicit formula (Prop. 4.2), existence `dualConnection` (Prop. 4.3), `IsUnitaryConnection`, Amari-like `alphaConnection` (Prop. 5.1), duality and `α = 0` self-duality (Prop. 5.2), `IsProductForm` (Sec. 6). |
| [`VectorPotential.lean`](Papers/arxiv_2401_17908/VectorPotential.lean) | Secs. 7–8 | `coordDeriv`, `vectorPotential` ($A_p$), `HasLinearVectorPotential` (Assumption A5), `schrodinger_eq_along_path`, `commutator`, `covDerivCoord` ($\nabla_p$) and `covDerivDir`, `connCoeffLower`, `connCoeffUpper`, `connCoeffUpperGram`, `gramMatrix`, `metricTensor` ($g_{pq}$), symmetry and positive semidefiniteness, `U(1)` gauge invariance `metricTensor_u1GaugeConnection`. |
| [`HolonomyAndCurvature.lean`](Papers/arxiv_2401_17908/HolonomyAndCurvature.lean) | Secs. 9–12 | `composedTransportDiff`, `holonomyOp` ($H_{pq}$), `forceFieldTensor` ($F_{pq}$), Prop. 9.1 (`holonomyOp_eq_forceField_sub_commutator`), Prop. 9.2 (`covDerivCoord_vectorPotential`), Prop. 9.3 (`holonomyOp_eq_zero_of_isProductForm`), repaired Prop. 10.1 (`composedTransportDiff_expansion`, `closedLoopTransport_expansion`), Prop. 11.1 (`curvatureOp_mul_I_hbar`), Prop. 12.1 (`dual_vectorPotential_rel`), Prop. 12.2 (`dual_holonomyOp_conj`, `holonomyOp_dual_eq_zero_iff`). |
| [`AutoparallelAndGeodesics.lean`](Papers/arxiv_2401_17908/AutoparallelAndGeodesics.lean) | Secs. 13–14 | `IsAutoparallel` (Def. 13.1), `autoparallelSubalgebra`, `autoparallelStarSubalgebra`, Prop. 13.2 (`isAutoparallel_alphaConnection`), `IsGeodesic` (Def. 14.1), Prop. 14.2(a) (`pathHamiltonian_const_of_isGeodesic`), repaired Prop. 14.2(b) (`deriv_vectorPotential_eq_commutator_iff`), repaired Prop. 14.2(c) (`geodesic_eq_connCoeffUpperGram`, `geodesic_eq_connCoeffUpper`), formal Heisenberg evolution (`vectorPotential_along_geodesic_eq_exp`), Prop. 14.3 (`metricTensor_quadForm_const_along_geodesic`). |
| [`QuantumExponential.lean`](Papers/arxiv_2401_17908/QuantumExponential.lean) | Secs. 15–16 | Quantum exponential family `expDensity`, `logPartition`, `kuboTransform`, Duhamel perturbation derivative (`hasDerivAt_perturbedDensity_zero`), four Kubo transform identities, explicit GNS Hilbert space `GnsHilbert N` ($\mathbb{C}^N \otimes \mathbb{C}^N$), `leftMatrixVonNeumann`, `gnsWaveVec`, `gns_expectation_eq_trace`, `densMatTransport`, `dualDensMatTransport`, `selfDualDensMatTransport`. |
| [`HolonomyWitness.lean`](Papers/arxiv_2401_17908/HolonomyWitness.lean) | Witness & Note 2 | Non-degenerate intended-domain witness `magManifold` / `magConnection` on $\mathbb{C}^2 \otimes \mathbb{C}^2$ with nontrivial modular metric operator $T_\theta \neq I$, non-commutative `leftMatrixVonNeumann 2`, separating `gnsWaveVec`, nonzero holonomy $H_{01} \neq 0$, nonzero dual holonomy, and nonzero curvature; plus `erratum_prop10_1_missing_factor`. |
| [`Counterexamples.lean`](Papers/arxiv_2401_17908/Counterexamples.lean) | Notes 1, 3–5 | Compiling counterexamples on genuine carriers for cyclicity vs. non-degeneracy (`erratum_cyclic_not_nondegenerate`), geodesic vector-potential evolution (`erratum_prop14_2b_geodesic_vectorPotential`), metric vs. Gram raising (`erratum_nabla_exp_and_prop14_2c_geodesicEq`), and density-matrix transport/duality/$\Pi_0$ formulas (`erratum_densmat_*`). |

## Source & Attribution

- **Title**: *Duality of quantum geometries*
- **Author(s)**: Jan Naudts
- **Copyright**: Copyright © 2024 Jan Naudts (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.17908 (`arXiv:2401.17908v3`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records mathematical discrepancies found in the compiled LaTeX source
(`alpha_arxiv_v3.tex`, `arXiv:2401.17908v3`) of
Jan Naudts, *Duality of quantum geometries*, together with compiling counterexamples
on genuine canonical carriers and the corresponding repaired results formalized in
`Papers/arxiv_2401_17908/`.

---

### 1. Cyclicity vs. non-degeneracy of the Kubo–Mori inner product

- **Compiled location**: Section 2 (*Tangent operators*, `alpha_arxiv_v3.tex:210-211`).
- **Source statement**:
  "It is also assumed that $\mathfrak{M}_\theta\Omega_\theta$ is dense in the Hilbert space
  $\mathscr H$. This implies that the inner product $(\cdot,\cdot)_\theta$ is
  non-degenerate."
- **Discrepancy**: Density of $\mathfrak{M}_\theta\Omega_\theta$ in $\mathscr H$
  (cyclicity of $\Omega_\theta$ for $\mathfrak{M}_\theta$) does not imply that
  $(X, X)_\theta = \|T_\theta X \Omega_\theta\|^2 = 0 \implies X = 0$ for
  $X \in \mathfrak{M}_\theta$. Since $T_\theta$ is bounded with bounded inverse,
  non-degeneracy of $(\cdot, \cdot)_\theta$ on $\mathfrak{M}_\theta$ is equivalent to
  $\Omega_\theta$ being a **separating** vector for $\mathfrak{M}_\theta$ (equivalently,
  cyclic for the commutant $\mathfrak{M}_\theta'$).
- **Counterexample**:
  `Papers.arxiv_2401_17908.erratum_cyclic_not_nondegenerate` in
  `Papers/arxiv_2401_17908/Counterexamples.lean` constructs a `QuantumManifold` on
  $\mathscr H = \mathbb{C}^2$ with $\mathfrak{M}_\theta = \mathcal{B}(\mathbb{C}^2)$,
  $\Omega_\theta = e_0$, and $T_\theta = I$, where $\Omega_\theta$ is cyclic for
  $\mathfrak{M}_\theta$, yet the nonzero projection $X = \mathrm{diag}(0, 1) \in
  \mathfrak{M}_\theta$ satisfies $(X, X)_\theta = 0$.
- **Repair**:
  `Papers.arxiv_2401_17908.kuboMoriInner_nondegenerate_iff` (`Basic.lean`) proves
  that non-degeneracy of `kuboMoriInner M θ` on `M.algebra θ` is equivalent to
  `(M.algebra θ).IsSeparatingVector (M.waveVec θ)`. Without assuming `Ω_θ` is
  separating, `TangentPreHilbert M θ` carries the Kubo–Mori seminorm and inner product,
  and its Hausdorff completion `TangentHilbert M θ` (`UniformSpace.Completion`) still
  identifies unitarily with `H` via `tangentHilbertEquiv` from cyclicity and
  invertibility of `T_θ`; separating `Ω_θ` is exactly what makes `kuboMoriInner`
  non-degenerate on `M.algebra θ`.

---

### 2. Missing factor $-i/\hbar$ in infinitesimal holonomy expansions

- **Compiled location**: Section 10 (*Holonomy*), Proposition 10.1, Eq. (29), and Eq. (30)
  (`alpha_arxiv_v3.tex:792-833`).
- **Source statement**: Proposition 10.1 writes (Eq. (29))
  $$\Pi(\gamma^{\theta+tg_q}_p)^s_0\,\Pi(\gamma^\theta_q)^t_0
    - \Pi(\gamma^{\theta+sg_p}_q)^t_0\,\Pi(\gamma^\theta_p)^s_0
    = st\,H_{pq}(\theta) + \mathrm{o}(s) + \mathrm{o}(t),$$
  and Eq. (30) writes
  $$\Pi(\gamma^\theta_p)^0_s\,\Pi(\gamma_q^{\theta+sg_p})^0_t\,
    \Pi(\gamma^{\theta+tg_q}_p)^s_0\,\Pi(\gamma^\theta_q)^t_0
    = \mathbb{I} + st\,H_{pq}(\theta) + \mathrm{o}(s) + \mathrm{o}(t).$$
- **Discrepancy**: By Eq. (24) in Section 9 (`alpha_arxiv_v3.tex:679-683`),
  $H_{pq}(\theta) = i\hbar \frac{\mathrm{d}}{\mathrm{d}s}\frac{\mathrm{d}}{\mathrm{d}t}
  \big(\Pi(\gamma^{\theta+tg_q}_p)^s_0\,\Pi(\gamma^\theta_q)^t_0
  - \Pi(\gamma^{\theta+sg_p}_q)^t_0\,\Pi(\gamma^\theta_p)^s_0\big)\big|_{s=t=0}$,
  so the $st$ coefficient in both Taylor expansions is
  $(i\hbar)^{-1} H_{pq}(\theta) = -\frac{i}{\hbar} H_{pq}(\theta)$, not $H_{pq}(\theta)$
  (and the sharp remainder is $o(\|(s, t)\|^2)$ rather than $o(s) + o(t)$).
- **Counterexample**:
  `Papers.arxiv_2401_17908.erratum_prop10_1_missing_factor` in
  `Papers/arxiv_2401_17908/HolonomyWitness.lean` shows on the genuine 2-parameter
  unitary quantum connection `magConnection` over $\mathbb{C}^2 \otimes \mathbb{C}^2$
  (with nontrivial modular metric operator $T_\theta \neq I$, separating wave vector,
  and $H_{01}(0) \neq 0$) that neither the open-rectangle difference minus $st H_{01}(0)$
  nor the closed-loop transport minus $(I + st H_{01}(0))$ is $o(\|(s, t)\|^2)$, while
  both expansions with factor $-i/\hbar$ hold.
- **Repair**:
  `Papers.arxiv_2401_17908.composedTransportDiff_expansion` and
  `Papers.arxiv_2401_17908.closedLoopTransport_expansion` (`HolonomyAndCurvature.lean`)
  establish both second-order expansions with coefficient $-\frac{i}{\hbar} s t H_{pq}(\theta)$
  and remainder $o(\|(s, t)\|^2)$.

---

### 3. Metric tensor $g$ vs. Gram matrix $G$ in covariant expansion and geodesic equation

- **Compiled location**: Section 8 (Eq. (22), `alpha_arxiv_v3.tex:646-656`)
  and Section 14 (Proposition 14.2(c) and Eq. (37),
  `alpha_arxiv_v3.tex:1078-1081, 1151-1165`).
- **Source statement**: With $\Gamma_{qp,s}(\theta) = \mathrm{Re}(\nabla_q A_p, A_s)_\theta$
  and $g_{pq}(\theta) = \mathrm{Re}[(A_p, A_q)_\theta - (A_p, \mathbb{I})_\theta(\mathbb{I}, A_q)_\theta]$,
  Eq. (22) defines $\Gamma^r_{qp} := g^{rs}\Gamma_{qp,s}$ and states that
  $\nabla_q A_p - \Gamma^r_{qp} A_r$ is orthogonal to each $A_s$ under
  $\mathrm{Re}(\cdot, \cdot)_\theta$; Proposition 14.2(c) then concludes that every
  geodesic satisfies $\ddot\gamma^s + \Gamma^s_{pq}\dot\gamma^p\dot\gamma^q = 0$.
- **Discrepancy**: Orthogonality $\mathrm{Re}(\nabla_q A_p - \tilde\Gamma^r_{qp} A_r, A_s)_\theta = 0$
  requires $\tilde\Gamma^r_{qp} G_{rs} = \Gamma_{qp,s}$ for the Gram matrix
  $G_{rs}(\theta) = \mathrm{Re}(A_r, A_s)_\theta$, rather than the covariance metric
  $g_{rs}(\theta) = G_{rs}(\theta) - \mathrm{Re}[(A_r, \mathbb{I})_\theta(\mathbb{I}, A_s)_\theta]$.
  Whenever the expectations $(A_p \Omega_\theta, \Omega_\theta)$ are nonzero, $g \neq G$,
  so raising $\Gamma_{qp,s}$ with $g^{-1}$ breaks both Eq. (22) and the
  geodesic equation Eq. (37).
- **Counterexample**:
  `Papers.arxiv_2401_17908.erratum_nabla_exp_and_prop14_2c_geodesicEq` in
  `Papers/arxiv_2401_17908/Counterexamples.lean` exhibits a 1-parameter unitary,
  self-dual, product-form quantum connection `diagExpConnection 2 0` on
  $\mathbb{C}^2 \otimes \mathbb{C}^2$ (with separating wave vector and invertible metric
  tensor $g_{00}(0) = 1$) and geodesic $\gamma(t) = \log t$ on $(0, \infty)$ for which
  both $\mathrm{Re}(\nabla_0 A_0 - \Gamma^0_{00} A_0, A_0)_0 \neq 0$ and
  $\ddot\gamma^0(1) + \Gamma^0_{00}(0)(\dot\gamma^0(1))^2 \neq 0$, whereas replacing
  $g^{-1}$ by $G^{-1}$ (`connCoeffUpperGram`) yields $0$.
- **Repair**:
  `re_kuboMoriInner_covDeriv_sub_gram_eq_zero` (`VectorPotential.lean`) and
  `geodesic_eq_connCoeffUpperGram` (`AutoparallelAndGeodesics.lean`) prove both results
  unconditionally for the Gram-raised coefficients `connCoeffUpperGram`. Under the
  vanishing-expectation gauge condition $(A_p \Omega_\theta, \Omega_\theta) = 0$ (which
  matches Proposition 14.3), $g = G$ and the metric-raised versions
  `re_kuboMoriInner_covDeriv_sub_metric_eq_zero` and `geodesic_eq_connCoeffUpper` hold.

---

### 4. Vector-potential evolution along a geodesic (Proposition 14.2(b))

- **Compiled location**: Section 14 (Proposition 14.2(b), Eq. (38),
  `alpha_arxiv_v3.tex:1070-1077, 1121-1148`).
- **Source statement**: For any geodesic $\gamma$ (Definition 14.1: $\dot\gamma^p A_p$
  is autoparallel along $\gamma$),
  $$\frac{\mathrm{d}}{\mathrm{d}t} A_p(\gamma_t)
    = \frac{i}{\hbar}\big[A_p, \dot\gamma^q A_q\big]_- .$$
  The proof asserts (`alpha_arxiv_v3.tex:1130-1133`) that along a geodesic,
  $\dot\gamma^q [\nabla_q A_p]_{\gamma_t} = 0$.
- **Discrepancy**: Definition 14.1 only constrains the contracted operator
  $H_\gamma(t) = \dot\gamma^p(t) A_p(\gamma_t)$ to be autoparallel (yielding
  $\ddot\gamma^p A_p + \dot\gamma^p \frac{\mathrm{d}}{\mathrm{d}t} A_p(\gamma_t) = 0$),
  not each individual component $A_p$. Along any path $\gamma$, the evolution identity
  $\frac{\mathrm{d}}{\mathrm{d}t} A_p(\gamma_t) = \frac{i}{\hbar}[A_p, H_\gamma]_-$ is
  in fact equivalent to $\dot\gamma^q [\nabla_q A_p]_{\gamma_t} = 0$.
- **Counterexample**:
  `Papers.arxiv_2401_17908.erratum_prop14_2b_geodesic_vectorPotential` in
  `Papers/arxiv_2401_17908/Counterexamples.lean` uses the unitary, self-dual,
  product-form connection `diagExpConnection 1 (-1)` on $\mathbb{C}^2 \otimes \mathbb{C}^2$
  (satisfying Assumption A5, separating wave vector, invertible metric tensor, and
  vanishing expectations $(A_0\Omega, \Omega) = 0$) with geodesic $\gamma(t) = \log t$:
  at $t = 1$, $\frac{\mathrm{d}}{\mathrm{d}t} A_0(\gamma_t)\big|_{t=1} = \mathrm{diag}(1, -1)\otimes\mathbb{I} \neq 0
  = \frac{i}{1}[A_0, H_\gamma]_-$.
- **Repair**:
  `deriv_vectorPotential_eq_commutator_iff` and
  `deriv_vectorPotential_eq_commutator_of_isAutoparallel` (`AutoparallelAndGeodesics.lean`)
  prove the exact equivalence with $\nabla_{\dot\gamma} A_p = 0$ (which holds whenever
  $A_p$ itself is autoparallel along $\gamma$), and `vectorPotential_along_geodesic_eq_exp`
  derives the Heisenberg-picture exponential solution Eq. (42) under that
  hypothesis.

---

### 5. Density-matrix example: metric operator, duality, and $\Pi_0$ formulas

- **Compiled location**: Section 16 (*A manifold of density matrices*, `alpha_arxiv_v3.tex:1308-1357`).
- **Source statement**: On $\mathscr H = \mathbb{C}^N \otimes \mathbb{C}^N$ with
  $\Omega_\theta = \sum_i \sqrt{p_i(\theta)}\,\psi_i^\theta \otimes \psi_i^\theta$ and
  $\Pi(\gamma)^t_s(\psi_i^s \otimes \psi_j^s) = p_i(\gamma_t)^{1/2} p_i(\gamma_s)^{-1/2}
  \psi_i^t \otimes \psi_j^t$, the section sets $T_\theta = \rho_\theta^{-1/4} \otimes \mathbb{I}$,
  computes $\Pi^\star(\gamma)^t_s(\psi_i^s \otimes \psi_j^s) = \psi_i^t \otimes \psi_j^t$
  from Eq. (7), and writes (`alpha_arxiv_v3.tex:1346-1357`)
  $$\Pi_0(\gamma)^t_s
    = T(\gamma_t)\,\Pi^\star(\gamma)^t_s\,T^{-1}(\gamma_s)
    = T^{-1}(\gamma_t)\,\Pi^\star(\gamma)^t_s\,T(\gamma_s)
    = (\rho_\theta^{1/4}\otimes\mathbb{I})\,\Pi(\gamma)^t_s\,(\rho_\theta^{-1/4}\otimes\mathbb{I}),$$
  $$\Pi_0(\gamma)^t_s(\psi_i^s\otimes\psi_j^s)
    = (p_i^t)^{-1/4}(p_i^s)^{1/4}\,\psi_i^t\otimes\psi_j^t.$$
- **Discrepancies**:
  1. For non-uniform eigenvalues $p_i(\theta)$, $T_\theta = \rho_\theta^{-1/4}\otimes\mathbb{I}$
     does not satisfy the standing Section 2 requirement $T_\theta\Omega_\theta = \Omega_\theta$
     (`alpha_arxiv_v3.tex:205-208`), unlike the modular operator
     $\rho_\theta^{1/4} \otimes \rho_\theta^{-1/4}$.
  2. For distinct densities, $(\Pi(\gamma)^s_t)^\dagger\Omega_s \neq \Omega_t$, and the
     unitary operator $\Pi^\star(\gamma)^t_s$ mapping $\psi_i^s\otimes\psi_j^s \mapsto
     \psi_i^t\otimes\psi_j^t$ neither maps $\Omega_s$ to $\Omega_t$ nor satisfies the
     Kubo–Mori duality identity Eq. (5) with $\Pi(\gamma)^t_s$.
  3. The three operator expressions equated for $\Pi_0(\gamma)^t_s$ at
     `alpha_arxiv_v3.tex:1346-1352` are pairwise distinct for distinct commuting densities:
     on $\psi_i^s \otimes \psi_j^s$ they yield eigenvalues $(p_i^t)^{-1/4}(p_i^s)^{1/4}$,
     $(p_i^t)^{1/4}(p_i^s)^{-1/4}$, and $(p_i^t)^{3/4}(p_i^s)^{-3/4}$, respectively. The
     algebraically self-dual operator under $T_t^{-2}(\cdot)^\dagger T_s^2$ is the middle
     expression $T_t^{-1}\Pi^\star T_s = T_t\Pi T_s^{-1}
     = (\rho_t^{-1/4}\otimes\mathbb{I})\Pi(\rho_s^{1/4}\otimes\mathbb{I})$.
- **Counterexamples**:
  `erratum_densmat_metricOp_ne_waveVec`, `erratum_densmat_adjoint_transport_ne_waveVec`,
  `erratum_densmat_dual_ne_waveVec`, `erratum_densmat_duality_inner_ne`, and
  `erratum_densmat_pi0_formulas_ne` in `Papers/arxiv_2401_17908/Counterexamples.lean`
  verify all five failures for $N = 2$ with $p_s = (1/3, 2/3)$ and $p_t = (2/3, 1/3)$.
- **Repair**:
  `Papers/arxiv_2401_17908/QuantumExponential.lean` proves all valid algebraic formulas
  for `densMatTransport`, `dualDensMatTransport`, and `selfDualDensMatTransport`
  (including unitarity of `dualDensMatTransport`, flatness in the commutative case,
  and algebraic self-duality `selfDualDensMatTransport_selfDual`), while
  `Papers/arxiv_2401_17908/HolonomyWitness.lean` instantiates a full `QuantumManifold`
  on $\mathbb{C}^2 \otimes \mathbb{C}^2$ using the modular metric operator
  $\rho^{1/4} \otimes \rho^{-1/4}$ that genuinely fixes $\Omega_\theta$.
