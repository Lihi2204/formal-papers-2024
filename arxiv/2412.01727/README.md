# Ruled Surfaces and Hyper-Dual Tangent Sphere Bundle (`arXiv:2412.01727v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record formalization clarifications and verified statement or coordinate
discrepancies identified in the compiled preprint **Khadidja Derkaoui, Fouzi Hathout, Murat Bekar,
and Yusuf Yayli**, *Ruled surfaces and hyper-dual tangent sphere bundle*, `arXiv:2412.01727`
(`arXiv:2412.01727v1`, submitted 2024-12-02), together with the corresponding Lean 4 theorems and
counterexamples on non-degenerate Euclidean, dual, and hyper-dual carriers in
`namespace Papers.arxiv_2412_01727`. All theorem, proposition, corollary, example, and equation
numbers below follow the compiled preprint counters.

---

### 1. Section 3, Eq. (8)

- **Source statement (`arXiv:2412.01727v1`)**: For a hyper-dual vector
  $\mathbb{A}_2 = \mathbb{A} + \varepsilon^* \mathbb{A}^* = \mathbf{a}_0 + \varepsilon \mathbf{a}_1
  + \varepsilon^* \mathbf{a}_2 + \varepsilon\varepsilon^* \mathbf{a}_3$ with $\mathbf{a}_0 \neq 0$,
  Eq. (8) defines $|\mathbb{A}_2| = |\mathbb{A}| + \varepsilon^* \frac{\langle \mathbb{A},
  \mathbb{A}^* \rangle}{|\mathbb{A}|}$ and expands the $\varepsilon\varepsilon^*$ coefficient as
  $$\frac{\mathbf{a}_0 \cdot \mathbf{a}_3}{|\mathbf{a}_0|}
    + \frac{\mathbf{a}_1 \cdot \mathbf{a}_2}{|\mathbf{a}_0|}
    - \frac{\mathbf{a}_0 \cdot \mathbf{a}_1 + \mathbf{a}_0 \cdot \mathbf{a}_2}{|\mathbf{a}_0|^3}.$$
- **Note**: Because $|\mathbb{A}|^{-1} = |\mathbf{a}_0|^{-1} - \varepsilon
  \frac{\mathbf{a}_0 \cdot \mathbf{a}_1}{|\mathbf{a}_0|^3}$ in $D = \mathbb{R}[\varepsilon]$,
  multiplying $\langle \mathbb{A}, \mathbb{A}^* \rangle = \mathbf{a}_0 \cdot \mathbf{a}_2 +
  \varepsilon(\mathbf{a}_0 \cdot \mathbf{a}_3 + \mathbf{a}_1 \cdot \mathbf{a}_2)$ by
  $|\mathbb{A}|^{-1}$ yields the product $(\mathbf{a}_0 \cdot \mathbf{a}_1)(\mathbf{a}_0 \cdot
  \mathbf{a}_2)$ rather than the sum $\mathbf{a}_0 \cdot \mathbf{a}_1 + \mathbf{a}_0 \cdot
  \mathbf{a}_2$ in the $|\mathbf{a}_0|^3$ numerator. On the unit hyper-dual sphere
  $\mathbb{S}_{\mathbb{D}_2}^2$ where $\mathbf{a}_0 \cdot \mathbf{a}_1 = \mathbf{a}_0 \cdot
  \mathbf{a}_2 = 0$, both terms vanish, so Eq. (10) is unaffected.
- **Counterexample in Lean**:
  `Papers.arxiv_2412_01727.erratum_eq_2_4_printed_norm_counterexample`
  (`Papers/arxiv_2412_01727/DualHyperDualFoundations.lean`), exhibiting a hyper-dual vector with
  $|\mathbf{a}_0| = 1$ (`a₀ = a₁ = e₀`, `a₂ = e₁`, `a₃ = 0`) for which the printed expression
  differs from $|\mathbb{A}| + \varepsilon^* \frac{\langle \mathbb{A}, \mathbb{A}^*
  \rangle}{|\mathbb{A}|}$ and does not square to $\langle \mathbb{A}_2, \mathbb{A}_2 \rangle_2$.
- **Verified formula in Lean**:
  `Papers.arxiv_2412_01727.hyperDualVecNorm_snd_snd`,
  `Papers.arxiv_2412_01727.hyperDualVecNorm_eq_four_components`, and
  `Papers.arxiv_2412_01727.sq_hyperDualVecNorm`.

---

### 2. Section 4, Corollary 10

- **Source statement (`arXiv:2412.01727v1`)**: For a curve $\Gamma_2(t) = (\mathbb{A}(t),
  \mathbb{A}^*(t))$ in $\mathbb{S}_{\mathbb{D}_2}^2$, Corollary 10 states that the corresponding
  dual ruled surface $\Phi_2(t, \mathbb{U})$ is developable if and only if **(i)** $\Gamma_2$ and
  $\mathbb{A}(t)$ have the same arc-length parameter, or **(ii)** $\Gamma_2$ and $\mathbf{a}_0(t)$
  have the same arc-length parameter and the real ruled surface $\Phi(t, u)$ corresponding to
  $\mathbb{A}$ is developable.
- **Clarification**: The literal disjunction **(i) $\lor$ (ii)** in Corollary 10 is logically
  equivalent to dual developability of $\Phi_2$ (proved in
  `isDevelopableDual_iff_cor2_disjunction`). More sharply, by Eq. (15), condition **(i)** alone is
  already necessary and sufficient for $\Phi_2$ to be developable in $\mathbb{D}$, whereas by
  Eq. (16), condition **(ii)** characterizes the stronger conjunction that *both* $\Phi_2$ is
  developable in $\mathbb{D}$ *and* $\Phi$ is developable in $\mathbb{R}^3$; developability of
  $\Phi_2$ alone does not imply **(ii)** when $\Phi$ is non-developable.
- **Separating witness in Lean**:
  `Papers.arxiv_2412_01727.erratum_cor_2_part_ii_counterexample`
  (`Papers/arxiv_2412_01727/DualRuledSurfaces.lean`), using the smooth unit-speed curve
  $\mathbf{a}_0(t) = (\cos t, \sin t, 0)$, $\mathbf{a}_1(t) = t(-\sin t, \cos t, 0)$,
  $\mathbf{a}_2(t) = (0, 0, 1)$, $\mathbf{a}_3(t) = 0$ on $U\mathbb{S}_{\mathbb{D}_2}^2 \subseteq
  \mathbb{S}_{\mathbb{D}_2}^2$, for which $\Phi_2$ is developable in $\mathbb{D}$ while $\Phi$ is
  non-developable in $\mathbb{R}^3$ and the arc-length parameters of $\Gamma_2$ and $\mathbf{a}_0$
  differ at $t = 1$.
- **Formalized statements in Lean**:
  `Papers.arxiv_2412_01727.isDevelopableDual_iff_same_dual_arcLength` (part (i)),
  `Papers.arxiv_2412_01727.isDevelopableDual_iff_cor2_disjunction` (literal disjunction), and
  `Papers.arxiv_2412_01727.isDevelopableDual_and_real_iff_same_real_arcLength` (joint
  characterization for part (ii)).

---

### 3. Section 4, Proposition 12 and Eq. (17)

- **Source statement (`arXiv:2412.01727v1`)**: Proposition 12 asserts that to every curve
  $\Gamma_2(t)$ on $\mathbb{S}_{\mathbb{D}_2}^2$ there corresponds an infinite family of pairs of
  ruled surfaces in $\mathbb{R}^3$ (Eq. (17)),
  $$\overline{I}(t, u) = \mathbf{a}_0 \times \mathbf{a}_2 + f\mathbf{a}_0 + u\mathbf{a}_0, \qquad
    \overline{II}(t, u, u^*) = (\mathbf{a}_1 \times \mathbf{a}_2 + \mathbf{a}_0 \times \mathbf{a}_3)
      + u\mathbf{a}_1 + g\mathbf{a}_1 + u^*(t)\mathbf{a}_0,$$
  sharing a common base curve with orthogonal ruling directions $\mathbf{a}_0$ and $\mathbf{a}_1$,
  proposing $f(t) = \langle \mathbf{a}_1 \times \mathbf{a}_2, \mathbf{a}_0 \rangle + u^*(t)$ and
  $g(t) = \langle \mathbf{a}_0 \times (\mathbf{a}_2 - \mathbf{a}_3), \mathbf{a}_1 \rangle$ (with
  the proof ending mid-sentence).
- **Note**: Because $\mathbf{a}_0 \cdot \mathbf{a}_1 = 0$, scalar shifts along $\mathbf{a}_0$
  and $\mathbf{a}_1$ cannot alter the component of either base curve along the third orthogonal
  direction $\mathbf{a}_0 \times \mathbf{a}_1$. For $\mathbf{a}_1(t) \neq 0$, the projections of
  $\mathbf{a}_0 \times \mathbf{a}_2$ and $\mathbf{a}_1 \times \mathbf{a}_2 + \mathbf{a}_0 \times
  \mathbf{a}_3$ onto $\mathbf{a}_0 \times \mathbf{a}_1$ equal $\mathbf{a}_1 \cdot \mathbf{a}_2$ and
  $\mathbf{a}_1 \cdot \mathbf{a}_3$, respectively; thus functions $f, g$ equalizing the base curves
  at $u = 0$ exist if and only if $\mathbf{a}_1(t) \cdot \mathbf{a}_2(t) = \mathbf{a}_1(t) \cdot
  \mathbf{a}_3(t)$ for all $t$, with $g(t)$ normalized by $|\mathbf{a}_1(t)|^2$ when
  $|\mathbf{a}_1(t)| \neq 1$.
- **Counterexample in Lean**:
  `Papers.arxiv_2412_01727.erratum_prop_3_disjoint_planes_counterexample`
  (`Papers/arxiv_2412_01727/DualRuledSurfaces.lean`), using the smooth unit-speed curve
  $\mathbf{a}_0(t) = (\cos t, \sin t, 0)$, $\mathbf{a}_1(t) = (-\sin t, \cos t, 0)$,
  $\mathbf{a}_2(t) = (0, 0, 1)$, $\mathbf{a}_3(t) = (-\sin t, \cos t, 0)$ on
  $U\mathbb{S}_{\mathbb{D}_2}^2$ (with $|\mathbf{a}_1(t)| = 1$), for which $\overline{I}$ lies in
  the plane $z = 0$ and $\overline{II}$ lies in the plane $z = 1$ for all $f, g, u^*$.
- **Amended statements in Lean**:
  `Papers.arxiv_2412_01727.prop3_common_base_iff`,
  `Papers.arxiv_2412_01727.prop3_infinite_family`, and
  `Papers.arxiv_2412_01727.prop3_nondegenerate_unitSphere_witness`.

---

### 4. Section 5, Example 17

- **Source statement (`arXiv:2412.01727v1`)**: For the circular helix $K(t) = (r\cos t, r\sin t, ct)$
  with non-zero $r, c \in \mathbb{R}$, $\mathbf{t}_K = \frac{1}{\sqrt{r^2 + c^2}}(-r\sin t, r\cos t,
  c)$, and $\mathbf{n}_K = (-\cos t, -\sin t, 0)$:
  1. Example 17 describes both $\Phi_1(t, u) = K(t) + u\mathbf{t}_K$ and
     $\Phi_2(t, v) = K(t) + v\mathbf{n}_K = ((r - v)\cos t, (r - v)\sin t, ct)$ as developable
     surfaces.
  2. The displayed formula for the E. Study dual tangent vector $\mathbb{A} = \mathbf{t}_K +
     \varepsilon (K \times \mathbf{t}_K)$ is written as
     $$\mathbb{A} = \frac{1}{r^2 + c^2}\Big[(-r\sin t, r\cos t, c)
       + \varepsilon\big(cr(\sin t - t\cos t),\, cr(\cos t + t\sin t),\, r^2\big)\Big].$$
- **Note**:
  1. While the tangent surface $\Phi_1$ is developable for all $r, c$, the normal surface $\Phi_2$
     is a right helicoid satisfying $\det(K'(t), \mathbf{n}_K(t), \mathbf{n}_K'(t)) = c$ and
     Gaussian curvature $K_{\mathrm{Gauss}}(t, v) = -c^2 / ((r - v)^2 + c^2)^2 < 0$, so $\Phi_2$ is
     non-developable whenever $c \neq 0$ (including $r = c = 1$).
  2. In $\mathbb{A} = \mathbf{t}_K + \varepsilon (K \times \mathbf{t}_K)$, the normalization factor
     from $\mathbf{t}_K$ is $(r^2 + c^2)^{-1/2}$ rather than $(r^2 + c^2)^{-1}$, and the second
     coordinate of $K(t) \times (-r\sin t, r\cos t, c)$ is $-cr(\cos t + t\sin t)$ rather than
     $+cr(\cos t + t\sin t)$; with the printed sign, the primal and dual parts are not orthogonal at
     $t = 0$ ($\mathbf{a}_0(0) \cdot \mathbf{a}_1(0) = \frac{2cr^2}{(r^2 + c^2)^2} \neq 0$).
- **Counterexamples in Lean**:
  `Papers.arxiv_2412_01727.erratum_example_3_helicoid_not_developable`,
  `Papers.arxiv_2412_01727.erratum_example_3_helicoid_one_one_counterexample`,
  `Papers.arxiv_2412_01727.gaussCurvature_helixNormalSurface_neg`, and
  `Papers.arxiv_2412_01727.erratum_example_3_printed_dual_tangent_not_unit`
  (`Papers/arxiv_2412_01727/{AdaptedFrames,UnitSphereRuledPairs}.lean`).
- **Amended statements in Lean**:
  `Papers.arxiv_2412_01727.helixDualTangent_eq`,
  `Papers.arxiv_2412_01727.example3_circular_helix_ruled_pair`, and
  `Papers.arxiv_2412_01727.example3_circular_helix_one_one`.

## Source & Attribution

- **Title**: *Ruled surfaces and hyper-dual tangent sphere bundle*
- **Author(s)**: Khadidja Derkaoui, Fouzi Hathout, Murat Bekar, Yusuf Yayli
- **Copyright**: Copyright © 2024 Khadidja Derkaoui, Fouzi Hathout, Murat Bekar, Yusuf Yayli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.01727 (`arXiv:2412.01727`, `arXiv:2412.01727v1`, submitted 2024-12-02); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Overview

This directory formalizes `arXiv:2412.01727v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2412_01727` across the five
concrete modules under `Papers/arxiv_2412_01727/`. Every formalizable definition, theorem,
proposition, corollary, higher-order remark, and differential-geometric example from Sections 2–5
of the preprint is covered on canonical Euclidean, Riemannian manifold, and dual/hyper-dual
algebraic carriers:

- Euclidean `3`-space `EuclideanSpace ℝ (Fin 3)` and the round unit `2`-sphere
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, together with its smooth `TangentBundle`,
  unit tangent bundle `IntrinsicUnitTangentSphere2`, and `n`-fold iterated tangent bundles
  `TauCeti.Manifold.IteratedTangentBundle n (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)`.
- Dual numbers `DualNumber ℝ`, hyper-dual numbers `DualNumber (DualNumber ℝ)`, and `n`-th order
  hyper-dual rings `IteratedDualReal n`, together with `3`-vectors over each ring equipped with
  bilinear inner products, `3`-dimensional cross products, determinants, Fréchet derivatives, and
  interval integrals.
- Extrinsic differential geometry of space curves (`InnerProductGeometry.curveTangent`,
  `principalNormal`, `curveBinormal`, `frenetCurvature`, `frenetTorsion`, `darbouxVector`) and
  parametric surfaces (`ParametricSurface.gaussCurvature`, `normalCross`, `unitNormal`).

Formalization notes covering Eq. (8), Corollary 10, Proposition 12 / Eq. (17), and Example 17 are
documented with compiling Lean theorems and counterexamples in `## Formalization Notes`.

---

## Section-to-Module Mapping

| Paper section (`arXiv:2412.01727v1`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| **Section 2 & 2.1**: Sphere tangent bundles, ruled surfaces in $\mathbb{R}^3$, dual vectors $\mathbb{D}$, unit dual sphere $\mathbb{S}_{\mathbb{D}}^2$, E. Study map (Eqs. (1)–(5), Notation 1, Theorem 2) | `Papers/arxiv_2412_01727/DualHyperDualFoundations.lean` | `TangentSphere2`, `UnitTangentSphere2`, `intrinsicTangentSphereEquiv`, `intrinsicUnitTangentSphereEquiv`, `realRuledSurface`, `gaussCurvature_realRuledPatch_eq_zero_iff`, `dualVecNorm`, `unitDualSphereEquivTangentSphere`, `studyMapEquiv` |
| **Section 3**: Hyper-dual numbers $D_2$, hyper-dual vectors $\mathbb{D}_2$, unit spheres $\mathbb{S}_{\mathbb{D}_2}^2$ and $U\mathbb{S}_{\mathbb{D}_2}^2$, $T\mathbb{S}_{\mathbb{D}}^2 \simeq TT\mathbb{S}^2$, E. Study Hyper-Map, higher-order $\mathbb{D}_n$ (Eqs. (6)–(13), Theorems 3–4, Corollary 5, Remark 6) | `Papers/arxiv_2412_01727/DualHyperDualFoundations.lean`, `Papers/arxiv_2412_01727/HyperDualTangentBundle.lean` | `hyperDualVecNorm`, `isUnitHyperDualVec_iff_four_components`, `isUnitHyperDualUnitVec_iff_four_components`, `unitHyperDualSphereEquivTangentDualSphere`, `unitHyperDualSphereEquivDoubleTangentSphere`, `studyHyperMapEquiv`, `unitHyperDualUnitSphereEquivDualUnitTangent`, `unitIteratedDualSphereStepEquiv`, `iteratedStudyMapEquiv`, `unitIteratedDualSphereEquivIntrinsicIterated` |
| **Section 4**: Dual ruled surfaces in $\mathbb{D}$, curve correspondence, developability, arc-length parameters, real/dual congruence and shifted pairs (Definition 7, Theorem 8, Propositions 9, 11–12, Corollary 10, Eqs. (14)–(17)) | `Papers/arxiv_2412_01727/DualRuledSurfaces.lean` | `dualRuledSurface`, `hyperDualSphereCurveEquivCanonicalDualRuled`, `hyperDualSphereCurveEquivOrientedDualLineCongruence`, `isDevelopableDual_hyperDualCurve_iff`, `isDevelopableDual_iff_same_dual_arcLength`, `isDevelopableDual_and_real_iff_same_real_arcLength`, `prop2_real_surface_and_orthogonal_congruence`, `prop3_common_base_iff`, `prop3_infinite_family` |
| **Section 5**: Curves on $U\mathbb{S}_{\mathbb{D}_2}^2$, perpendicular ruled surface pairs with common base curve, Frenet frame, adapted Darboux frame & slant helices, converse lift, circular helix (Propositions 13, 16, Examples 14, 15, 17) | `Papers/arxiv_2412_01727/AdaptedFrames.lean`, `Papers/arxiv_2412_01727/UnitSphereRuledPairs.lean` | `prop4BasePoint1_eq_prop4BasePoint2`, `existsUnique_mem_studyLines`, `prop4_unitSphere_curve_ruled_pair`, `example1_frenet_unitSphere_ruled_pair`, `adaptedDarboux_eq_inv_norm_smul_darbouxVector`, `example2_adapted_unitSphere_ruled_pair`, `prop5_perp_unit_ruled_pair_roundTrip`, `unitSphereCurveEquivPerpRuledPair`, `example3_circular_helix_ruled_pair` |
