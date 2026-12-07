# Evolution of Functionals Under Extended Ricci Flow (`arXiv:2411.03353v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Evolution of Functionals Under Extended Ricci Flow* by Shouvik Datta
Choudhury (`arXiv:2411.03353v1`, `math.DG`, 2024). All results in this formalization are proved in
`namespace Papers.arxiv_2411_03353` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

### Source Paper formalization notes (`arXiv:2411.03353v1`)

While formalizing Shouvik Datta Choudhury, *Evolution of Functionals Under Extended Ricci Flow*
(`arXiv:2411.03353v1`, `main.tex`), four calculation discrepancies in
intermediate and displayed differential-geometric identities were identified. Each item below is
repaired in full generality so that every theorem of the paper holds on arbitrary smooth (or
compact boundaryless) Riemannian manifolds, and each item is accompanied by a machine-checked
counterexample theorem in `Papers/arxiv_2411_03353/FlowWitnesses.lean` proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Item 1: Time-Derivative Term in the Laplace–Beltrami Variation Formula

- **Source location**: Section 4 (*Mathematical Preliminaries*), item 7 (`main.tex`, line 57).
- **Printed formula**:
  $$\frac{\partial}{\partial t}\Delta\Phi = -\langle v, \mathrm{Hess}\,\Phi\rangle_g
    - g\bigl(\mathrm{div}\,v - \tfrac{1}{2} d(\mathrm{tr}_g v), d\Phi\bigr).$$
- **Context and repair**: In Besse (*Einstein Manifolds*, Springer, 1987, Theorem 1.174(e)), this
  formula is stated for a time-independent function $\Phi : M \to \mathbb{R}$. Whereas item 6
  (`main.tex`, line 56) explicitly includes $\nabla_i \nabla_j (\partial_t \Phi)$ for a
  time-dependent scalar field $\Phi(t, x)$, item 7 omits the corresponding trace term
  $\Delta_g (\partial_t \Phi)$ that is needed when applying item 7 to evolving functions in
  Section 5. Both forms are formalized in `MetricVariations.lean`:
  - `Papers.arxiv_2411_03353.hasDerivAt_laplaceBeltrami_variation` (time-dependent $\Phi(t, x)$,
    including $\Delta_g(\partial_t \Phi)$), and
  - `Papers.arxiv_2411_03353.hasDerivAt_laplaceBeltrami_const_fun` (time-independent $\Phi$,
    matching line 57 verbatim).
- **Counterexample theorem**:
  `Papers.arxiv_2411_03353.errata_item7_laplaceBeltrami_timeDependent_counterexample` shows that
  on $(\mathbb{R}, g_{\mathbb{R}})$ with static metric ($\partial_t g = 0$) and
  $\Phi(r, x) = r \|x\|^2$, $\partial_r(\Delta_{g(r)}\Phi(r))\big|_{r=0, x=0} = 2$, whereas the
  fixed-function right-hand side evaluates to $0 \neq 2$.

---

### Item 2: Quadratic Ricci, Scalar-Field Variation, and Lie-Derivative Terms in Theorem 1 Eq. (3)

- **Source location**: Section 5, Theorem 1, third equation (`main.tex`, lines 71–74; proof at
  lines 110–254).
- **Printed formula**:
  $$\begin{aligned}
  \frac{\partial R_{ij}}{\partial t} &= \Delta R_{ij} + 2 R_{ikjl} R^{kl}
    - 2 \nabla^k \Phi \nabla^l \Phi R_{ikjl}
    - 2 (\nabla_i \nabla^k \Phi)(\nabla_j \nabla_k \Phi) \\
  &\quad + 2(\nabla_i \Phi)(\nabla_j \Delta\Phi) + 2(\nabla_j \Phi)(\nabla_i \Delta\Phi)
    - \nabla_i \nabla_j |\nabla\Phi|^2 \\
  &\quad + \nabla_i \nabla_j Q - (\nabla_i R_{jk} + \nabla_j R_{ik}) W^k
    + R_{ik}\nabla_j W^k + R_{jk}\nabla_i W^k.
  \end{aligned}$$
- **Context and repair**: Comparing with Lichnerowicz's Ricci variation formula and Bernard List's
  extended Ricci flow curvature evolution (*Comm. Anal. Geom.* **18** (2010), 1079–1130, Lemma 2.5):
  1. The quadratic Ricci contraction $-2 R_{ik} R_j^k$ (which arises from the $\nabla^k \nabla_i$
     commutator in the general Lichnerowicz variation on `main.tex` line 110 upon substituting
     $v_{jk} = -2 R_{jk} + \cdots$) is omitted from the final display.
  2. Combining $-\frac{1}{2}\Delta(2 d\Phi \otimes d\Phi)$ with the divergence and trace-Hessian
     variations of $2 d\Phi \otimes d\Phi$ cancels the third-derivative terms $\nabla_i \Phi
     \nabla_j \Delta\Phi + \nabla_j \Phi \nabla_i \Delta\Phi$ against $\nabla^p \nabla_i(d\Phi
     \otimes d\Phi)_{jp} + \nabla^p \nabla_j(d\Phi \otimes d\Phi)_{ip} - \nabla_i\nabla_j
     |\nabla\Phi|^2$, leaving $+2(\Delta\Phi)\nabla_i\nabla_j \Phi - 2(\nabla_i\nabla_k\Phi)
     (\nabla_j\nabla^k\Phi)$.
  3. By diffeomorphism invariance of the Ricci tensor (`lichnerowicz_lieDerivMetricBilin`), the
     Lichnerowicz variation in direction $\mathcal{L}_W g$ equals the Lie derivative
     $(\mathcal{L}_W \mathrm{Ric})_{ij} = W^k \nabla_k R_{ij} + R_{ik}\nabla_j W^k +
     R_{jk}\nabla_i W^k$ rather than $\nabla_i\nabla_j Q - (\nabla_i R_{jk} + \nabla_j R_{ik})W^k
     + R_{ik}\nabla_j W^k + R_{jk}\nabla_i W^k$.
  Note that Theorem 1 Eq. (4) (`main.tex`, lines 75–76, evolution of scalar curvature $R$) is
  unaffected and holds verbatim (`IsSmoothDeTurckExtendedRicciFlowOn.hasDerivAt_scalarCurvature`).
  The repaired Ricci evolution is proved in `DeTurckRicciEvolution.lean` as
  `Papers.arxiv_2411_03353.IsSmoothDeTurckExtendedRicciFlowOn.hasDerivAt_ricciTensor` (and
  `IsSmoothExtendedRicciFlowOn.hasDerivAt_ricciTensor` for $W = 0$).
- **Counterexample theorem**:
  `Papers.arxiv_2411_03353.errata_thm1_ricciEvolution_counterexample` shows that on the compact
  boundaryless shrinking round 2-sphere $S^2$ (`sphereFlowMetric`, $\Phi = 0$, $W = 0$), which
  satisfies `IsSmoothDeTurckExtendedRicciFlowOn`, $\partial_t \mathrm{Ric}_{g(t)}(v, v)\big|_{t=0}
  = 0$ for every tangent vector $v$, whereas for any nonzero $v \in T_x S^2$ the literal
  right-hand side in lines 71–74 evaluates to $2\|v\|^2 > 0$.

---

### Item 3: Evolution of $\|\nabla\Phi\|^2$ and Extended Scalar Curvature $S = R - \|\nabla\Phi\|^2$

- **Source location**: Section 5, Theorem 2 proof (`main.tex`, line 414) and Theorem 3 proof
  (`main.tex`, lines 581, 587, 593).
- **Printed formula**:
  $$\frac{\partial S}{\partial t} = \Delta R + 2|\mathrm{Ric}|^2 - 2|\nabla^2\Phi|^2
    + 2(\Delta\Phi)^2 - 2\nabla_i(\Delta\Phi)\nabla^i\Phi - 4|\nabla\Phi|^4.$$
- **Context and repair**: On line 581, differentiating $|\nabla\Phi|^2 = g^{ij}\nabla_i\Phi
  \nabla_j\Phi$ inserts an extra factor of $2$ in front of $(\partial_t g^{ij})\nabla_i\Phi
  \nabla_j\Phi$, and on line 593 subtracting $\partial_t |\nabla\Phi|^2$ from $\partial_t R$ flips
  the sign of $+4\mathrm{Ric}(\nabla\Phi, \nabla\Phi) - 4|\nabla\Phi|^4$. Using the true gradient
  squared-norm variation (`hasDerivAt_gradNormSq_variation`),
  $$\partial_t \|\nabla\Phi\|_{g(t)}^2 = 2\langle\nabla\Delta\Phi, \nabla\Phi\rangle
    + 2\mathrm{Ric}(\nabla\Phi, \nabla\Phi) - 2\|\nabla\Phi\|^4,$$
  subtracting from $\partial_t R$ gives
  $$\partial_t S = \Delta R + 2|\mathrm{Ric}|^2 - 6\mathrm{Ric}(\nabla\Phi, \nabla\Phi)
    - 2|\nabla^2\Phi|^2 + 2(\Delta\Phi)^2 - 2\langle\nabla\Delta\Phi, \nabla\Phi\rangle
    + 2\|\nabla\Phi\|^4,$$
  formalized as `Papers.arxiv_2411_03353.IsSmoothExtendedRicciFlowOn.hasDerivAt_extendedScalarCurvature`
  and `extendedScalarCurvatureFlowRHS` in `ExtendedRicciEvolution.lean`.
- **Counterexample theorem**:
  `Papers.arxiv_2411_03353.errata_thm2_thm3_extendedScalarEvolution_counterexample` shows that
  along the exact global extended Ricci flow $(\mathbb{R}, (1 + 2r)g_{\mathbb{R}}, \Phi(r, x) = x)$
  (`isSmoothExtendedRicciFlowOn_lineFlow`), $\partial_r S(r, 0)\big|_{r=0} = +2$, whereas the
  printed formula in lines 414 and 593 evaluates to $-4 \neq 2$.

---

### Item 4: Coordinate Christoffel Residual and Domain Positivity in Theorems 2 and 3

- **Source location**: Section 5, Theorem 2 (`main.tex`, lines 365–374, 392, 402, 424, 501–505)
  and Theorem 3 (`main.tex`, lines 521–530, 547, 556, 598, 683–687).
- **Printed derivation and display**: Lines 392 and 547 expand $\partial_t(\nabla_i\nabla_j u)$ as
  $\nabla_i\nabla_j(\partial_t u) - (\partial_t \Gamma_{ij}^k)\nabla_k u - \Gamma_{ij}^k
  \partial_t(\nabla_k u)$, leaving a coordinate-dependent term
  $$\int_M F^n g^{ij}\!\left(\frac{\partial \Gamma_{ij}^k}{\partial t}\nabla_k u
    - \Gamma_{ij}^k \nabla_k F\right) d\mu$$
  in the final displays on lines 501–505 and 683–687, and write $F = -\Delta u + a u \log u + B S u$
  for smooth $u : M \times [0, T) \to \mathbb{R}$ without writing $u > 0$ explicitly.
- **Context and repair**:
  1. Since $\nabla_i \nabla_j u = \partial_i \partial_j u - \Gamma_{ij}^k \partial_k u$,
     differentiating in $t$ yields $\partial_t(\nabla_i\nabla_j u) = \partial_i\partial_j u_t
     - (\partial_t \Gamma_{ij}^k)\partial_k u - \Gamma_{ij}^k \partial_k u_t =
     \nabla_i\nabla_j u_t - (\partial_t \Gamma_{ij}^k)\nabla_k u$; the term $-\Gamma_{ij}^k
     \partial_k u_t$ is already part of $\nabla_i\nabla_j u_t$, so subtracting it a second time
     introduces the non-tensorial chart-dependent residual $-g^{ij}\Gamma_{ij}^k \nabla_k F$.
  2. Under $\partial_t g = -2S$, the intrinsic connection-variation trace is
     $g^{ij}(\partial_t \Gamma_{ij}^k)\nabla_k u = 2(\Delta\Phi)\langle\nabla\Phi, \nabla u\rangle$
     (`IsSmoothExtendedRicciFlowOn.hasDerivAt_laplaceBeltrami`), which combines with
     $2(\mathrm{div}\,S)(\nabla u) = \langle\nabla S, \nabla u\rangle - 2(\Delta\Phi)\langle
     \nabla\Phi, \nabla u\rangle$ (`integral_pow_mul_bilinHessianInner_extendedRicci`) to yield the
     intrinsic scalar integral $+\int_M F^n \langle\nabla S, \nabla u\rangle \, d\mu$.
  3. Positivity $u > 0$ is stated explicitly so that $u \log u$ is real-valued and smooth on
     $M$, with both the general-$u$ formula (`integral_functionalF_pow_mul_deriv_general`) and the
     $\partial_t u = -F$ specializations (`integral_functionalF_pow_five_mul_deriv`,
     `integral_functionalF_pow_five_mul_deriv_with_derivS`,
     `integral_functionalF_pow_seven_mul_deriv`,
     `integral_functionalF_pow_seven_mul_deriv_with_derivS`) formalized in
     `FunctionalEvolution.lean`.
- **Counterexample theorem**:
  `Papers.arxiv_2411_03353.errata_thm2_thm3_laplacianTimeDeriv_christoffel_counterexample` shows
  that on $(\mathbb{R}, e^{2x} dx^2)$ with static metric ($\partial_r g = 0$, $\partial_r \Gamma =
  0$) and $u(r, x) = 2 - r x$ ($\partial_r u = -F$ with $F(x) = x$), the coordinate Christoffel
  residual $-g^{11}(0)\Gamma_{11}^1(0)\partial_x F(0)$ equals $-1 \neq 0$, whereas
  $-\partial_r(\Delta_g u(r))(0)\big|_{r=0} = -\Delta_g(\partial_r u)(0)$ holds with zero residual.

## Source & Attribution

- **Title**: *Evolution of Functionals Under Extended Ricci Flow*
- **Author(s)**: Shouvik Datta Choudhury
- **Copyright**: Copyright © 2024 Shouvik Datta Choudhury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03353 (`arXiv:2411.03353v1`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Let $(M, g(t))$ be a smooth Riemannian manifold coupled to a smooth scalar field
$\Phi(t) : M \to \mathbb{R}$ evolving under Bernard List's extended Ricci flow
$$\partial_t g = -2(\mathrm{Ric}_g - d\Phi \otimes d\Phi), \qquad \partial_t \Phi = \Delta_g \Phi,$$
with extended Ricci tensor $S = \mathrm{Ric}_g - d\Phi \otimes d\Phi$ and extended scalar curvature
$S = \mathrm{tr}_g S = R_g - \|\nabla_g \Phi\|_g^2$. For constants $a, B \in \mathbb{R}$ and a
smooth positive function $u(t) : M \to (0, \infty)$, define the scalar functional
$$F = -\Delta_{g(t)} u + a u \log u + B S u.$$
This package formalizes:

1. **Section 4 (Mathematical Preliminaries, Besse's variation formulas 1–7)**: first-variation
   identities along any smooth 1-parameter family of Riemannian metrics $g(\tau)$ with
   $\partial_\tau g = h$ for the Levi-Civita connection, $(1,3)$ and $(0,4)$ Riemann curvature
   tensors, Ricci curvature, scalar curvature, Riemannian volume integrals, scalar Hessian,
   Laplace–Beltrami operator, and squared gradient norm.
2. **Section 5, Theorem 1 (Curvature evolution under DeTurck-modified and pure extended Ricci
   flow)**: DeTurck vector field $W(g, g_0) = \mathrm{tr}_g(\nabla^g - \nabla^{g_0})$, Lie
   derivative gauge variations $\mathcal{L}_W g$, $\mathcal{L}_W \mathrm{Ric}$, and $dR(W)$, List's
   Bianchi identity $\mathrm{div}\,S = \frac{1}{2} dS - (\Delta\Phi)\,d\Phi$, and the evolution
   equations for $\mathrm{Ric}_{g(t)}$, $R_{g(t)}$, $S_{g(t)}$, and $\Delta_{g(t)} u(t)$.
3. **Section 5, Theorems 2 and 3, and Section 2 ($F_3, F_5, F_7$ power functionals)**: joint
   $C^\infty$ smoothness of $F_{g(t)}$ on $U \times M$, pointwise evolution of $F$, compact
   boundaryless integration-by-parts identities, explicit integral formulas for
   $\int_M F^n (\partial_t F) \, d\mu_{g(t)}$ (general $n = k + 1 \ge 1$, $n = 5$ in Theorem 2,
   $n = 7$ in Theorem 3, and $n = 3$ for $F_3$, both before and after imposing $\partial_t u = -F$),
   non-positivity of the even-power gradient-dissipation integral
   $-(2m + 1)\int_M F^{2m}\|\nabla F\|^2\,d\mu \le 0$, and the full volume-coupled derivative
   $\frac{d}{dt}\bigl(\frac{1}{k+2}\int_M F_{g(t)}^{k+2}\,d\mu_{g(t)}\bigr)$.
4. **Intended-domain witnesses and formalization notes**: an explicit curved compact boundaryless joint
   witness on the shrinking round 2-sphere $S^2$, a global non-zero scalar-gradient witness on
   $\mathbb{R}$, and machine-checked counterexamples for four calculation discrepancies recorded in
   `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2411_03353.lean` | Root barrel module re-exporting all submodules |
| `Papers/arxiv_2411_03353/MetricVariations.lean` | Extended Ricci tensor/scalar definitions, tensor divergence, Hessian contractions, and Section 4 Besse variation formulas 1–7 |
| `Papers/arxiv_2411_03353/ExtendedRicciEvolution.lean` | `IsSmoothExtendedRicciFlowOn`, `IsSmoothDeTurckExtendedRicciFlowOn`, List's divergence identity, and evolution of $R$, $S$, and $\Delta_{g(t)} u(t)$ |
| `Papers/arxiv_2411_03353/DeTurckRicciEvolution.lean` | Rough Laplacian of $d\Phi \otimes d\Phi$, Lie-derivative gauge calculus, and Section 5, Theorem 1 Ricci and scalar curvature evolution equations |
| `Papers/arxiv_2411_03353/FunctionalPointwise.lean` | `functionalF`, intrinsic `metricFunctionalF`, joint $C^\infty$ family regularity, pointwise evolution of $F$, and compact boundaryless integration by parts |
| `Papers/arxiv_2411_03353/FunctionalEvolution.lean` | Section 5, Theorems 2 and 3, $F_3$ specialization, general-$n$ integral evolution, dissipation sign bound, and volume-coupled functional derivative |
| `Papers/arxiv_2411_03353/FlowWitnesses.lean` | Shrinking $S^2$ compact boundaryless joint witness, $\mathbb{R}$ non-zero gradient witness, and counterexample theorems for `## Formalization Notes` |

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2411_03353.*`) | Notes |
|:--- |:--- |:--- |
| Section 2 & Section 5 (`S = Ric - dΦ ⊗ dΦ`, `S = R - \|∇Φ\|²`, lines 43, 363, 519) | `extendedRicciTensor`, `extendedScalarCurvature`, `metricExtendedScalarCurvature` | Intrinsic `(0, 2)`-tensor and metric trace |
| Section 4, item 1 (`∂_t Γ`, line 51) | `hasDerivAt_leviCivita_variation` | First variation of Levi-Civita connection |
| Section 4, item 2 (`∂_t Rm`, line 52) | `hasDerivAt_riemannCurvature_variation`, `hasDerivAt_riemannCurvatureTensor_variation` | Both `(1, 3)` and `(0, 4)` curvature variations |
| Section 4, item 3 (`∂_t Ric`, line 53) | `hasDerivAt_ricci_variation` | Lichnerowicz Ricci variation formula |
| Section 4, item 4 (`∂_t R`, line 54) | `hasDerivAt_scalarCurvature_variation` | Scalar curvature variation |
| Section 4, item 5 (`∂_t dμ_g`, line 55) | `hasDerivAt_volume_variation` | Evolving Riemannian volume integral variation |
| Section 4, item 6 (`∂_t Hess Φ`, line 56) | `hasDerivAt_hessian_variation` | Time-dependent scalar Hessian variation |
| Section 4, item 7 (`∂_t ΔΦ`, line 57) | `hasDerivAt_laplaceBeltrami_variation`, `hasDerivAt_laplaceBeltrami_const_fun` | Includes `Δ(∂_t Φ)` for time-dependent `Φ` (see `## Formalization Notes` Item 1) |
| Section 5, Theorem 1 flow definitions (lines 68–70, 84–101) | `IsSmoothExtendedRicciFlowOn`, `IsSmoothDeTurckExtendedRicciFlowOn` | Pure and DeTurck-modified extended Ricci flow |
| Section 5, Theorem 1 Eq. (3) (`∂_t R_{ij}`, lines 71–74) | `IsSmoothDeTurckExtendedRicciFlowOn.hasDerivAt_ricciTensor`, `IsSmoothExtendedRicciFlowOn.hasDerivAt_ricciTensor` | Repaired quadratic Ricci, `dΦ ⊗ dΦ`, and `+ℒ_W Ric` terms (see `## Formalization Notes` Item 2) |
| Section 5, Theorem 1 Eq. (4) (`∂_t R`, lines 75–76) | `IsSmoothDeTurckExtendedRicciFlowOn.hasDerivAt_scalarCurvature`, `IsSmoothExtendedRicciFlowOn.hasDerivAt_scalarCurvature` | Matches compiled statement verbatim |
| Section 5, List Bianchi identity (`div S = ½ dS - (ΔΦ) dΦ`) | `tensorDivergence_extendedRicciTensor` | Contracted second Bianchi identity for `S` |
| Section 5, Theorems 2 & 3 `∂_t S` (lines 414, 572–593) | `IsSmoothExtendedRicciFlowOn.hasDerivAt_extendedScalarCurvature`, `extendedScalarCurvatureFlowRHS` | Repaired `-6 Ric(∇Φ, ∇Φ) + 2 ‖∇Φ‖⁴` coefficients (see `## Formalization Notes` Item 3) |
| Section 5, Theorems 2 & 3 `F` & `∂_t F` (lines 366, 420, 522, 598) | `functionalF`, `metricFunctionalF`, `hasDerivAt_functionalF`, `hasDerivAt_functionalF_conjugate` | Pointwise evolution of `F` for `u > 0` |
| Section 5, Theorem 2 (`I''(t) = ∫ F^5 ∂_t F dμ`, lines 352–507) | `integral_functionalF_pow_five_mul_deriv`, `integral_functionalF_pow_five_mul_deriv_with_derivS` | Intrinsic tensorial integral identity (see `## Formalization Notes` Item 4) |
| Section 5, Theorem 3 (`I'''(t) = ∫ F^7 ∂_t F dμ`, lines 508–689) | `integral_functionalF_pow_seven_mul_deriv`, `integral_functionalF_pow_seven_mul_deriv_with_derivS` | Intrinsic tensorial integral identity (see `## Formalization Notes` Item 4) |
| Section 5, Theorem 3 dissipation sign (lines 661–665) | `neg_odd_mul_integral_even_pow_mul_gradNormSq_nonpos`, `integral_pow_mul_laplaceBeltrami_nonpos` | Proved for all odd exponents `2m + 1` in both gradient-norm and Laplacian forms |
| Section 2 (`F_3` representative) & general `n` | `integral_functionalF_pow_three_mul_deriv`, `integral_functionalF_pow_mul_deriv`, `integral_functionalF_pow_mul_deriv_general`, `hasDerivAt_integral_metricFunctionalF_pow` | General exponent `n = k + 1 ≥ 1` and volume-coupled derivative |
| Intended-domain witnesses & formalization notes counterexamples | `sphereFlow_joint_witness`, `isSmoothExtendedRicciFlowOn_lineFlow`, `errata_*_counterexample` | Joint non-vacuity on $S^2$, non-zero `∇Φ` on $\mathbb{R}$, and 4 `## Formalization Notes` counterexamples |
