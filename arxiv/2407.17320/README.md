# The Copolarity of Pseudo-Cones (`arXiv:2407.17320v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Rolf Schneider**, *"The copolarity of pseudo-cones"*, `arXiv:2407.17320v1`
(`arXiv:2407.17320`, `math.MG`, submitted 2024-07-24).

## Formalization Notes

Source: Rolf Schneider, *"The copolarity of pseudo-cones"*, `arXiv:2407.17320v1`
(`main.tex`, submitted 2024-07-24).

All counterexamples below are constructed on genuine $C$-pseudo-cones in $\mathbb{R}^2$ and
$\mathbb{R}^3$ satisfying the standing assumptions of the paper ($C$ a pointed closed convex cone
with nonempty interior) and verified under standard Lean axioms.

---

### 1. Section 2, lines 174–180 (Eq. (2.1n)) and 196–197: Ray concavity of $-\frac{1}{2} h_K^2$ and Legendre transform of $\widetilde{h}_K$

- **Compiled statement**: Lines 174–180 define
  $\widetilde{h}_K(u) = -\frac{1}{2} h_K(u)^2$ on $C^\circ$ and $+\infty$ outside $C^\circ$, state
  that $-\frac{1}{2} h_K^2$ is convex on $C^\circ$ so that $\widetilde{h}_K$ is convex, and state
  $(\mathcal{L}\widetilde{h}_K)(x) = \widetilde{h}_{K^*}(x)$ (Eq. (2.1n)).
- **Mathematical note**: Because $h_K < 0$ on $\mathrm{int}\, C^\circ$ and $h_K$ is positively
  homogeneous of degree $1$, along every ray $u \in \mathrm{int}\, C^\circ$ one has
  $-\frac{1}{2} h_K(t u)^2 = -\frac{1}{2} h_K(u)^2 t^2$ ($t \ge 0$), which is strictly concave in
  $t$. Consequently, $-\frac{1}{2} h_K^2$ is never convex on $C^\circ$, $\mathrm{epi}\,
  \widetilde{h}_K$ is not convex, and for every $x \in \mathbb{R}^n$ and $u \in \mathrm{int}\,
  C^\circ$,
  $$\langle x, t u \rangle - \widetilde{h}_K(t u) = t \langle x, u \rangle + \tfrac{1}{2} h_K(u)^2 t^2 \to +\infty \quad (t \to +\infty),$$
  so $(\mathcal{L}\widetilde{h}_K)(x) = +\infty$ identically on $\mathbb{R}^n$, differing from
  $\widetilde{h}_{K^*}(x) = -\frac{1}{2} h_{K^*}(x)^2 \in (-\infty, 0]$ for every $x \in C$. In the
  derivation at lines 196–197, $\min_{a \in \mathbb{R}} \sup_{u \in C^\circ \setminus \{o\}}$ is
  equated with the joint supremum over $(a, u)$ with $-h_K(u) = a$ rather than the minimax value
  $\inf_{a > 0} \sup_{-h_K(u) = a}$.
- **Verified counterexamples** (`Papers/arxiv_2407_17320/SupportDuality.lean`):
  `not_convexOn_neg_half_sq_pseudoSupportFun`, `not_convex_epigraph_tildePseudoSupportFun`,
  `fenchelConjugate_tildePseudoSupportFun_eq_top`, `fenchelConjugate_tildePseudoSupportFun_ne`, and
  concrete planar witness `fenchelConjugate_tildePseudoSupportFun_ne_hyperbolaPseudoConeFinTwo`.
- **Verified repair** (`Papers/arxiv_2407_17320/SupportDuality.lean`):
  `tildePseudoSupportFun_copolar_eq_iInf_iSup`,
  `neg_half_sq_pseudoSupportFun_copolar_eq_sInf_sSup`, and
  `neg_half_sq_pseudoSupportFun_copolar_eq_sSup_sInf` establish the minimax and ray-saddle
  characterizations of $\widetilde{h}_{K^*}$.

---

### 2. Section 2, lines 183–189: Cone-domain restriction $x \in C$ for level-$-1$ and homogeneous-quotient suprema

- **Compiled statement**: Lines 183–189 state for $x \in \mathbb{R}^n$ that
  $$h_{K^*}(x) = \sup_{u \in C^\circ \setminus \{o\},\, h_K(u) = -1} \langle x, u \rangle = \sup_{u \in C^\circ \setminus \{o\}} \frac{\langle x, u \rangle}{-h_K(u)}.$$
- **Mathematical note**: For $x \in C$ both identities hold ($h_{K^*}(x) \le 0$). For $x \in
  \mathbb{R}^n \setminus C$, however, $h_{K^*}(x) = +\infty$ (line 202), whereas whenever $K
  \subseteq z + C$ for some $z \in \mathrm{int}\, C$ — for example $K = (1, 1) +
  \mathbb{R}_{\ge 0}^2$ — the level set $\{u \in C^\circ \mid h_K(u) = -1\}$ is compact, so both
  right-hand suprema are finite for every $x \in \mathbb{R}^n$. At $x = (1, -2) \notin
  \mathbb{R}_{\ge 0}^2$, $h_{K^*}(x) = +\infty$ while both right-hand suprema equal $2$ (attained
  at $u = (0, -1)$).
- **Verified counterexamples** (`Papers/arxiv_2407_17320/SupportDuality.lean`):
  `erealPseudoSupportFun_copolar_shiftedQuadrantFinTwo_one_neg_two`,
  `sSup_level_neg_one_shiftedQuadrantFinTwo_one_neg_two`, and
  `sSup_div_neg_shiftedQuadrantFinTwo_one_neg_two`.
- **Verified repair** (`Papers/arxiv_2407_17320/SupportDuality.lean`):
  `pseudoSupportFun_copolar_eq_sSup_level_neg_one` and
  `pseudoSupportFun_copolar_eq_sSup_div_neg_pseudoSupportFun` on $x \in C$.

---

### 3. Section 3, lines 215–219, 230, and 244: Copolar strict convexity inside $\mathrm{int}\, C^\circ$ and surjectivity of $f_K$ and $-\nabla(\frac{1}{2} F^2)$

- **Compiled statement**: Line 216 states that if a $C$-pseudo-cone $K$ is smooth and strictly
  convex inside $\mathrm{int}\, C$, then $K^*$ is smooth and strictly convex inside $\mathrm{int}\,
  C^\circ$ (printed `inside C^\circ`), line 219 writes $f_K^{-1}(x^*) = x$ on $\partial_i K^*$,
  line 230 deduces differentiability of $h_{K^*}$ on $\mathrm{int}\, C$ from strict convexity of
  $K^*$ inside $\mathrm{int}\, C^\circ$, and line 244 states that $-\nabla(\frac{1}{2} F^2)$ maps
  $\mathrm{int}\, C$ onto $\mathrm{int}\, C^\circ$.
- **Mathematical note**: When $\partial K \cap \partial C$ contains unbounded rays — for instance
  on the shifted hyperbola
  $K = \{(x_0, x_1) \in \mathbb{R}^2 \mid x_0 \ge 0,\, x_1 \ge 0,\, (x_0 + 1)(x_1 + 1) \ge 2\}$
  (`shiftedHyperbolaFinTwo`) with $C = \mathbb{R}_{\ge 0}^2$ — $K$ is smooth and strictly convex
  inside $\mathrm{int}\, C = \mathbb{R}_{>0}^2$, yet $K^*$ contains flat facet rays inside
  $\mathrm{int}\, C^\circ = \mathbb{R}_{<0}^2$ (`{(-1, t) | t ≤ -2}` and `{(t, -1) | t ≤ -2}`),
  and neither $f_K : \partial_i K \to \partial_i K^*$ nor $-\nabla(\frac{1}{2} F^2): \mathrm{int}\,
  C \to \mathrm{int}\, C^\circ$ is surjective (omitting e.g. $(-1, -3) \in \partial_i K^* \subseteq
  \mathrm{int}\, C^\circ$). Meanwhile, differentiability of $h_{K^*}$ and $F$ on $\mathrm{int}\, C$
  follows directly from `IsSmoothInside C K` (which gives uniqueness of maximizers of $\langle x,
  \cdot \rangle$ on $K^*$ for $x \in \mathrm{int}\, C$), and left-involutivity $f_{K^*} \circ f_K =
  \mathrm{id}_{\partial_i K}$ holds unconditionally.
- **Verified counterexamples** (`Papers/arxiv_2407_17320/GaugeWitnesses.lean`):
  `isSmoothInside_shiftedHyperbolaFinTwo`, `isStrictlyConvexInside_shiftedHyperbolaFinTwo`,
  `not_isStrictlyConvexInside_copolar_shiftedHyperbolaFinTwo`,
  `notMem_range_crucialDualMap_shiftedHyperbolaFinTwo`, and
  `not_surjOn_neg_gradient_half_sq_shiftedHyperbolaFinTwo`.
- **Verified repair** (`Papers/arxiv_2407_17320/CrucialPairs.lean`,
  `Papers/arxiv_2407_17320/GaugeDuality.lean`): `crucialDualMap_copolar_comp`,
  `existsUnique_isPseudoOuterNormal_copolar_crucialDualMap`,
  `differentiableAt_pseudoSupportFun_copolar`, `differentiableAt_pseudoGauge`, and
  `neg_gradient_half_sq_pseudoGauge_mem_interior_polarCone`.

---

### 4. Section 3, lines 251–257 and 262–266: Ray concavity of $-\frac{1}{2} F^2$ and summed-index notation in the Hessian identity

- **Compiled statement**: Lines 251–257 state that $f = -\frac{1}{2} F^2$ is convex on
  $\mathrm{int}\, C$ and invoke Eq. (2.1n) to write $\mathcal{L}(-\frac{1}{2} F^2) =
  -\frac{1}{2} H^2$ on $C^\circ$ in the proof of Eq. (3.2) ($F(x) = H(x^*)$). Lines 262 and
  264 print $\sum_{j=1}^n \frac{1}{2}\frac{\partial^2 F^2}{\partial x^i \partial x^j}(x) x^i =
  \frac{1}{2}\frac{\partial F^2}{\partial x^i}(x)$ (with factor $x^i$ rather than $x^j$), before
  summarizing at line 266 as $f_K(x) = -G(x) x$ (printed for $x \in \partial K$ rather than
  $x \in \partial_i K$).
- **Mathematical note**: Since $F > 0$ is positively $1$-homogeneous on $\mathrm{int}\, C$,
  $f = -\frac{1}{2} F^2$ is strictly concave along rays in $\mathrm{int}\, C$. Nevertheless, both
  numbered conclusions — the pointwise Legendre identity $\langle x, x^* \rangle - f(x) = f(x)$
  (Eq. (3.1)) and gauge equality $F(x) = H(x^*)$ (Eq. (3.2)) — hold for all crucial pairs
  $(x, x^*) \in \partial_i K \times \partial_i K^*$ directly from $\langle x, x^* \rangle = -1$ and
  crucial-pair copolar symmetry (`isCrucialPair_copolar_of_isCrucialPair`), and contracting
  $G_{ij}(x)$ against $x^j$ yields $f_K(x) = -G(x) x$ on $\partial_i K$.
- **Verified counterexamples** (`Papers/arxiv_2407_17320/GaugeDuality.lean`,
  `Papers/arxiv_2407_17320/GaugeWitnesses.lean`): `not_convexOn_neg_half_sq_pseudoGauge`,
  `not_convexOn_neg_half_sq_pseudoGauge_hyperbola`, and
  `hessian_sum_xi_ne_fderiv_hyperbolaPseudoConeFinTwo`.
- **Verified repair** (`Papers/arxiv_2407_17320/GaugeDuality.lean`):
  `half_sq_pseudoGauge_legendre_pointwise`, `pseudoGauge_copolar_eq_of_isCrucialPair`,
  `sum_hessian_half_sq_pseudoGauge_eq_fderiv`, and
  `crucialDualMap_eq_neg_gaugeHessianMatrix_mulVec`.

---

### 5. Section 4, lines 290, 292, and 319 (Eq. (4.7)): Spherical domain $\Omega_C$, outer-normal sign of $\det b / \det g$, and sign of the normal term in $X^*_\alpha$

- **Compiled statement**:
  1. Line 290 writes $\Omega_C := C \cap \mathrm{int}\, C$ as an open subset of $\mathbb{S}^{n-1}$.
  2. Line 292 writes $\kappa(K, X) = \det b / \det g$ with $N$ the outer unit normal and
     $b_{\alpha\beta} = -\langle N_\alpha, X_\beta \rangle$.
  3. Line 319 (Eq. (4.7)) writes
     $$X^*_\alpha = \frac{1}{-\langle X, N \rangle}\left(N_\alpha - \frac{\langle X, N_\alpha \rangle}{-\langle X, N \rangle} N\right).$$
- **Mathematical note**:
  1. At line 290, $C \cap \mathrm{int}\, C = \mathrm{int}\, C$ is a cone rather than a subset of
     $\mathbb{S}^{n-1}$ (a typographical slip for $\mathbb{S}^{n-1} \cap \mathrm{int}\, C$).
  2. With $N$ the outer unit normal of a convex set $K$, the shape operator is negative definite, so
     $\det b / \det g = \det S_{X, N}$ has sign $(-1)^{n-1}$ and is negative when the ambient
     dimension $n$ is even; positive Gauss curvature uses the unsigned absolute value
     $\kappa(K, X) = \lvert \det b / \det g \rvert$ matching Eq. (4.4).
  3. Differentiating $X^* = (-\langle X, N \rangle)^{-1} N$ using $\langle X_\alpha, N \rangle = 0$
     gives $\partial_\alpha(-\langle X, N \rangle) = -\langle X, N_\alpha \rangle$, hence a **plus**
     sign before $\frac{\langle X, N_\alpha \rangle}{-\langle X, N \rangle} N$ in Eq. (4.7).
     Because adding a multiple of $N$ does not alter $\det(N, X^*_1, \dots, X^*_{n-1})$, both
     Eq. (4.10) and the main reciprocity Eq. (4.1) remain unchanged.
- **Verified counterexamples** (`Papers/arxiv_2407_17320/CurvatureWitnesses.lean`):
  `inter_interior_nonnegQuadrantFinTwo_not_subset_sphere`,
  `sphere_inter_nonnegQuadrantFinTwo_ne_interior`,
  `hyperbolaFinTwo_sectionFour_nonvacuity_and_signedGaussCurvature_neg`, and
  `hyperbolaFinTwo_fderiv_copolarParam_ne_minus_formula`.
- **Verified repair** (`Papers/arxiv_2407_17320/FundamentalForms.lean`,
  `Papers/arxiv_2407_17320/RadialParametrization.lean`,
  `Papers/arxiv_2407_17320/GaussCurvature.lean`):
  `gaussCurvature_eq_abs_signedGaussCurvature`, `gaussCurvature_eq_abs_det_cons_div`,
  `fderiv_copolarParam_eq`, `det_cons_dual_tangent_eq`, and
  `equiaffineSupportFun_mul_dualEquiaffineSupportFun`.

---

### 6. Section 4, lines 281–283: Origin-center requirement for copolar preservation of proper Blaschke affine hyperspheres

- **Compiled statement**: Lines 281–283 state: *"A hypersurface of class $C^2_+$ on which the
  equiaffine support function is constant is known to be an affine hypersphere. Thus we can deduce
  from (4.1) the following observation: If $\partial K$ is an affine hypersphere, then also
  $\partial K^*$ is an affine hypersphere."*
- **Mathematical note**: Because Eq. (4.2) ($\varrho_{\mathrm{aff}}(K, x) = \langle x,
  \nu_K(x)\rangle / \kappa(K, x)^{1/(n+1)}$) measures Euclidean support relative to the **origin**
  $o$, constancy of $\varrho_{\mathrm{aff}}(K, \cdot)$ characterizes proper Blaschke affine
  hyperspheres **centered at the origin $o$**, for which Eq. (4.1) indeed implies that
  $\partial K^*$ is also an origin-centered proper Blaschke affine hypersphere. For a proper
  Blaschke affine hypersphere centered at $c_0 \ne o$, however, the shifted quantity
  $\langle x - c_0, \nu_K(x)\rangle / \kappa(K, x)^{1/(n+1)}$ is constant while
  $\varrho_{\mathrm{aff}}(K, \cdot)$ need not be, and $\partial K^*$ need not be an affine
  hypersphere at all. Specifically, on the translated three-dimensional Tzitzéica pseudo-cone
  $$K_3 = \bigl\{x \in \mathbb{R}^3 \;\big|\; x_0 > 1,\, x_1 > 1,\, x_2 > 1,\,
    (x_0 - 1)(x_1 - 1)(x_2 - 1) \ge 1\bigr\}$$
  over $C_3 = \mathbb{R}_{\ge 0}^3$, both $\partial K_3$ (`X(u, v) = (1 + u, 1 + v, 1 + (uv)⁻¹)`
  for $u, v > 0$) and $\partial K_3^*$ (`X*(u, v) = -(v, u, u²v²) / (u²v² + 3uv + u + v)`) are
  $C^\infty_+$ hypersurfaces, and $\partial K_3$ is a proper Blaschke affine hypersphere centered at
  $c_0 = (1, 1, 1)$ with principal curvature $\lambda = 3^{-3/4}$, whereas $\partial K_3^*$ is
  neither a proper Blaschke affine hypersphere (for any center $c^* \in \mathbb{R}^3$ and
  $\lambda^* \ne 0$) nor an improper Blaschke affine hypersphere.
- **Verified counterexample** (`Papers/arxiv_2407_17320/TzitzeicaCone.lean`,
  `Papers/arxiv_2407_17320/AffineSphereWitnesses.lean`):
  `isCPseudoCone_tzitzeicaTranslated` and
  `tzitzeica_primal_properAffineSphere_and_copolar_not_affineSphere`.
- **Verified repair** (`Papers/arxiv_2407_17320/AffineSpheres.lean`,
  `Papers/arxiv_2407_17320/CurvatureWitnesses.lean`):
  `equiaffineSupportFun_eq_neg_inv_abs_of_isProperAffineSphereOn`,
  `copolar_isProperAffineSphereOn_and_blaschke_of_primal`, and open-domain witness
  `hyperbolaFinTwo_properAffineSphere_on_Ioi`.

---

### 7. Section 5, lines 389 and 391: Typographical omissions in intermediate covariant-derivative pairings

- **Compiled statement**: Line 389 prints
  $\langle X^*_{\alpha\|\beta}, X_\gamma \rangle + \langle X^*_{\alpha\|\beta\|\gamma} \rangle = 0$
  (omitting the second inner-product slot `, X`), and line 391 prints
  $A_{\alpha\beta\gamma} = -\langle X_\gamma, X_{\alpha\|\beta} \rangle = \langle X^*_{\gamma\|\beta},
  X_\alpha \rangle = -\overline{A}_{\gamma\beta\alpha}$ (omitting the dual asterisk on $X^*_\gamma$
  in the first equality).
- **Mathematical note**: Restoring `, X` at line 389 gives $\langle X^*_{\alpha\|\beta}, X_\gamma
  \rangle + \langle X, X^*_{\alpha\|\beta\|\gamma} \rangle = 0$, and restoring the asterisk at line
  391 gives $A_{\alpha\beta\gamma} = -\langle X^*_\gamma, X_{\alpha\|\beta} \rangle = \langle
  X^*_{\gamma\|\beta}, X_\alpha \rangle = -\overline{A}_{\gamma\beta\alpha}$, from which total
  symmetry yields Eq. (5.2) ($A_{\alpha\beta\gamma} = -\overline{A}_{\alpha\beta\gamma}$) as
  stated. On $K = \{(x_0, x_1) \in \mathbb{R}_{\ge 0}^2 \mid x_0^2 x_1 \ge 1\}$ at $t = 1$,
  $A_{000} = 2$ whereas the unstarred expression $-\langle X_0, X_{0\|0} \rangle$ evaluates to $7$.
- **Verified counterexample** (`Papers/arxiv_2407_17320/CentroaffineWitnesses.lean`):
  `cubicParam_section5_witness`.
- **Verified repair** (`Papers/arxiv_2407_17320/CentroaffineForms.lean`):
  `inner_covDerivFrame_dual_add_inner_sndCovDerivFrame_dual`,
  `inner_fderiv_dual_covDerivFrame_symm`, `cubicFundamentalForm_eq_neg_inner_swap`, and
  `cubicFundamentalForm_copolar_eq_neg`.

## Source & Attribution

- **Title**: *The copolarity of pseudo-cones*
- **Author(s)**: Rolf Schneider
- **Copyright**: Copyright © 2024 Rolf Schneider (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.17320 (`arXiv:2407.17320v1` / `arXiv:2407.17320`); arXiv math.MG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, intermediate identity, and theorem across Sections 1–5
of `main.tex` (`arXiv:2407.17320v1`)
is formalized inside `namespace Papers.arxiv_2407_17320` and verified under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems or
conditional conjecture hypotheses. Where compiled statements or intermediate steps in
`arXiv:2407.17320v1` require mathematical adjustments or typographical repairs, both a concrete
counterexample on genuine pseudo-cone carriers and the corresponding sharp amended theorem are
proved; see `## Formalization Notes` for details.

## Canonical Shared Carriers

The formalization states all results on upstream geometric and analytic carriers from `Mathlib`,
`TauCeti`, and `PaperLib`:

- **Pseudo-cones, proper cones, and copolarity**
  (`PaperLib.Geometry.Convex.PseudoCone.{Basic,Radial,SphericalMap}`,
  `PaperLib.Optimization.Conic.ProperCone`):
  `Convex.polarCone`, `Convex.IsPseudoCone`, `Convex.IsCPseudoCone`, `Convex.copolar`,
  `Convex.pseudoSupportFun`, `Convex.pseudoRadialFun`, `Convex.radialConeDomain`,
  `Convex.IsPseudoOuterNormal`, `Convex.innerFrontier`, `Convex.singularBoundary`,
  `Convex.sphericalImageMap`, `Convex.pseudoSupportHyperplane`, `Convex.nonnegQuadrantFinTwo`,
  `Convex.shiftedQuadrantFinTwo`, and `ProperCone.nonnegOrthant`.
- **Convex analysis and Euclidean hypersurface geometry**
  (`TauCeti.Analysis.Convex.{Conjugate,Differentiability,Hessian}`,
  `TauCeti.Analysis.InnerProductSpace.ShapeOperator`):
  `TauCeti.fenchelConjugate`, `TauCeti.subdifferential`, `TauCeti.shapeOperator`, and
  `TauCeti.secondFundamentalForm`.
- **Equiaffine and centroaffine differential geometry**
  (`PaperLib.Geometry.AffineDifferentialGeometry.{AffineSphere,Centroaffine}`):
  `TauCeti.IsTransversalAt`, `TauCeti.IsEquiaffineAt`, `TauCeti.IsProperAffineSphereOn`,
  `TauCeti.IsImproperAffineSphereOn`, `TauCeti.centroaffineNormal`,
  `TauCeti.affineFundamentalForm`, `TauCeti.bilinFormDet`, and
  `TauCeti.Centroaffine.{IsCentroaffineAt,conormal,metric,connectionForm,AreConjugate,leviCivitaSymbol,differenceTensor,covDerivMetric,cubicForm,IsTotallySymmetric3}`.

## Module Map

| Module | Source Section | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2407_17320/Reciprocity.lean` | §1 & §2 ((1.1)) | Polar cone pointedness/interior duality (`salient_and_interior_nonempty_polarCone`), radial–copolar support reciprocity (`pseudoRadialFun_eq_neg_one_div_pseudoSupportFun_copolar`), extended-real support function `erealPseudoSupportFun`, and the self-copolar planar witness `hyperbolaPseudoConeFinTwo`. |
| `Papers/arxiv_2407_17320/SupportDuality.lean` | §2 ((2.1n)) | `tildePseudoSupportFun`, concavity analysis of $-\frac{1}{2} h_K^2$ and $\mathcal{L}\widetilde{h}_K \equiv +\infty$, cone-domain level-$-1$ and homogeneous-quotient suprema on $C$, variational minimax/ray-saddle dualities (`tildePseudoSupportFun_copolar_eq_iInf_iSup`, `neg_half_sq_pseudoSupportFun_copolar_eq_sInf_sSup`), and planar witnesses. |
| `Papers/arxiv_2407_17320/CrucialPairs.lean` | §3 | `IsSmoothInside`, `IsStrictlyConvexInside`, `IsCrucialPair`, crucial-pair copolar symmetry (`isCrucialPair_copolar_of_isCrucialPair`), interior dual-cone membership (`IsCrucialPair.xStar_mem_interior_polarCone`), and `crucialDualMap` ($f_K$) with left-involutivity `crucialDualMap_copolar_comp`. |
| `Papers/arxiv_2407_17320/GaugeDuality.lean` | §3 ((3.0)–(3.2)) | `pseudoGauge`, differentiability and gradient continuity of $h_{K^*}$ and $F$, boundary tangency, Euler homogeneity (`inner_gradient_half_sq_pseudoGauge_self`), $f_K = -\nabla(\frac{1}{2}F^2)$, pointwise Legendre identity (`half_sq_pseudoGauge_legendre_pointwise`), gauge equality $F(x) = H(x^*)$ (`pseudoGauge_copolar_eq_of_isCrucialPair`), and $C^2$ Hessian formula $f_K(x) = -G(x)x$ (`crucialDualMap_eq_neg_gaugeHessianMatrix_mulVec`). |
| `Papers/arxiv_2407_17320/GaugeWitnesses.lean` | §3 | Joint non-vacuity on `hyperbolaPseudoConeFinTwo`, boundary-facet counterexamples on `shiftedHyperbolaFinTwo` (`not_isStrictlyConvexInside_copolar_shiftedHyperbolaFinTwo`, `not_surjOn_neg_gradient_half_sq_shiftedHyperbolaFinTwo`), ray concavity of $-\frac{1}{2}F^2$, and Hessian summed-index witness. |
| `Papers/arxiv_2407_17320/FundamentalForms.lean` | §4 ((4.2), (4.4), (4.8)) | `firstFundFormMatrix`, `secondFundFormMatrix`, `dualSecondFundFormMatrix`, `gaussCurvature`, `signedGaussCurvature`, `dualGaussCurvature`, `equiaffineSupportFun`, `dualEquiaffineSupportFun`, and ambient Gram determinant ratios. |
| `Papers/arxiv_2407_17320/RadialParametrization.lean` | §4 ((4.5)–(4.7)) | Local $C^2$ radial parametrization `radialParam` ($X = \varrho_K(U)U$), `radialOuterNormal`, `copolarParam` ($X^* = \nabla h_{K^*}(U)$), `localRadialSetup_properties`, `radial_correspondence_four_five`, `fderiv_dualOuterNormal_eq`, and `fderiv_copolarParam_eq`. |
| `Papers/arxiv_2407_17320/GaussCurvature.lean` | §4 ((4.9), (4.10), (4.1)) | Dual determinant identities (`det_cons_dual_normal_eq`, `det_cons_dual_tangent_eq`), `dualGaussCurvature_pos`, `gaussCurvature_mul_dualGaussCurvature`, equiaffine support reciprocity (`equiaffineSupportFun_mul_dualEquiaffineSupportFun`), and constancy reciprocity (`dualEquiaffineSupportFun_eq_inv_of_const`). |
| `Papers/arxiv_2407_17320/AffineSpheres.lean` | §4 | Canonical `TauCeti` proper Blaschke affine hypersphere bridges (`isEquiaffineAt_and_isProperAffineSphereOn_of_equiaffineSupportFun_const`, `blaschke_volume_matching_of_equiaffineSupportFun_const`, `isProperAffineSphereOn_and_blaschke_of_inner_sub_center`), converse constancy (`equiaffineSupportFun_eq_neg_inv_abs_of_isProperAffineSphereOn`), and end-to-end origin-centered copolar reciprocity (`copolar_isProperAffineSphereOn_and_blaschke_of_primal`). |
| `Papers/arxiv_2407_17320/CurvatureWitnesses.lean` | §4 | Planar joint non-vacuity at $t = 1$ and open-domain origin-centered proper Blaschke affine-sphere witness on `Set.Ioi (0 : ℝ)` (`hyperbolaFinTwo_properAffineSphere_on_Ioi`), together with Section 4 counterexamples (`inter_interior_nonnegQuadrantFinTwo_not_subset_sphere`, `hyperbolaFinTwo_sectionFour_nonvacuity_and_signedGaussCurvature_neg`, `hyperbolaFinTwo_fderiv_copolarParam_ne_minus_formula`). |
| `Papers/arxiv_2407_17320/TzitzeicaCone.lean` | §4 | Three-dimensional translated Tzitzéica pseudo-cone `tzitzeicaTranslatedPseudoConeFinThree` ($x_i > 1$, $(x_0 - 1)(x_1 - 1)(x_2 - 1) \ge 1$), `isCPseudoCone_tzitzeicaTranslated`, boundary/spherical/copolar parametrizations, and implicit-function $C^2$ radial regularity (`contDiffAt_pseudoRadialFun_tzitzeica`). |
| `Papers/arxiv_2407_17320/AffineSphereWitnesses.lean` | §4 | Center-`c₀ ≠ 0` discrepancy witness proving $\partial K_3$ is a proper Blaschke affine hypersphere centered at $c_0 = (1, 1, 1)$ while $\partial K_3^*$ is neither a proper nor an improper Blaschke affine hypersphere (`tzitzeica_primal_properAffineSphere_and_copolar_not_affineSphere`). |
| `Papers/arxiv_2407_17320/CentroaffineMetric.lean` | §5 ((5.1)) | Crucial-pair centroaffine immersions (`isCentroaffineAt_of_crucialPair`), conormal `1`-forms, metric formulas, copolar metric invariance (`centroaffineMetric_copolar_eq`), Section 4 `radialParam` bridge, and equivalence of positive Gauss curvature, `det_metricMatrix_ne_zero`, and `Injective (fderiv ℝ XStar p)`. |
| `Papers/arxiv_2407_17320/CentroaffineForms.lean` | §5 ((5.2)) | Conjugacy of dual coordinate connections (`areConjugate_connectionSymbol`), Ricci identity (`covDerivMetric_leviCivita_eq_zero`), Koszul uniqueness (`eq_leviCivitaSymbolDual_of_covDerivMetric_eq_zero`), covariant frame pairings, total symmetry (`isTotallySymmetric3_cubicFundamentalForm`), and cubic fundamental form antisymmetry (`cubicFundamentalForm_copolar_eq_neg`). |
| `Papers/arxiv_2407_17320/CentroaffineWitnesses.lean` | §5 | Non-quadratic planar pseudo-cone `cubicHyperbolaPseudoConeFinTwo` ($x_0^2 x_1 \ge 1$) verifying all Section 5 hypotheses jointly with $A_{000} = 2 = -\overline{A}_{000} \ne 0$ (`cubicParam_section5_witness`). |
