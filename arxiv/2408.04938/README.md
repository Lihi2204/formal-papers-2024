# Formalization of `arXiv:2408.04938v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Robbert W. Scholtens, Marcello Seri, Holger Waalkens, and Rien van de Weygaert, *Fundamental Cosmic Anisotropy and its Ramifications I: Killing vector fields and constructing their metric* (`arXiv:2408.04938v4`).

## Formalization Notes

**Source paper:** Robbert W. Scholtens, Marcello Seri, Holger Waalkens, and Rien van de Weygaert, *Fundamental Cosmic Anisotropy and its Ramifications I: Killing vector fields and constructing their metric*, `arXiv:2408.04938v4` (`results.tex`, `corollaries.tex`, `methodology.tex`).

Four minor, locally repairable mathematical discrepancies were identified in the compiled LaTeX source of `arXiv:2408.04938v4`. Each is accompanied below by a formalized counterexample/disproof and an adjusted formulation proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Table 1, Bianchi IV: Printed `r`-PDE (`results.tex:49`)

- **Compiled statement (`results.tex:49`, Table 1, Bianchi IV):** For a Bianchi IV pre-KLA with structure constants $C_{13}^1 = C_{23}^1 = C_{23}^2 = 1$, Table 1 lists the PDE $\xi_3(r) = e^r$ alongside $\xi_1(r) = 0$, $\xi_2(r) = 0$, and $X_1 = e^r \xi_1$.
- **Why the printed statement fails:** Computing $[\xi_3, X_1] = [\xi_3, e^r \xi_1] = (\xi_3(r) e^r - e^r)\xi_1$ shows that $[\xi_3, X_1] = 0$ requires $\xi_3(r) = 1$, not $e^r$. At any point $x$ where $r(x) \neq 0$, the printed equation $\xi_3(r) = e^r$ forces $[\xi_3, X_1](x) = e^{r(x)}(e^{r(x)} - 1)\xi_1(x) \neq 0$.
- **Disproofs in Lean (`Papers/arxiv_2408_04938/BianchiFrames.lean`):**
  - Universal disproof on arbitrary smooth manifolds: `Papers.arxiv_2408_04938.bianchiIV_printed_r_pde_bracket_ne_zero` and `Papers.arxiv_2408_04938.bianchiIV_printed_r_pde_disproof`.
  - Concrete 3D counterexample on `Fin 3 → ℝ`: `Papers.arxiv_2408_04938.bianchiIV3D_printed_r_pde_false` and `Papers.arxiv_2408_04938.bianchiIV3D_printed_r_pde_bracket_ne_zero`.
- **Adjusted formulation:** Replace $\xi_3(r) = e^r$ by $\xi_3(r) = 1$ (keeping $\xi_1(r) = \xi_2(r) = 0$ and the printed frame formula unchanged).
  - Repaired commutator, invariant frame, and Frobenius integrability (`Papers/arxiv_2408_04938/BianchiFramesPart1.lean`): `commute_bianchiIV`, `table2BianchiIVInvariantFrame`, `bianchiIV_pde_integrability`.
  - Concrete 3D non-vacuity witness (`Papers/arxiv_2408_04938/BianchiFrames.lean`): `bianchiIV3DPreKLA`, `bianchiIV3DInvariantFrame`.

---

### 2. Table 1, Bianchi $\mathrm{VII}_h$: Printed PDEs and $X_3$ Formula (`results.tex:52`)

- **Compiled statement (`results.tex:52`, Table 1, Bianchi $\mathrm{VII}_h$, $h^2 < 4$):** For structure constants $C_{13}^2 = C_{32}^1 = 1$, $C_{23}^2 = h$ (with $\Delta := \tfrac{1}{2}\sqrt{4 - h^2}$), Table 1 prints:
  1. $p$- and $q$-PDEs: $\xi_3(p) = q$, $\xi_2(q) = -1$, $\xi_3(q) = p + h q$ (with $\xi_1(p) = 1$, $\xi_2(p) = 0$, $\xi_1(q) = 0$);
  2. $r$-PDE: $\xi_3(r) = -\Delta^2(\tfrac{1}{4}h^2 + \Delta^2)^{-1}$ (with $\xi_1(r) = \xi_2(r) = 0$);
  3. Third frame vector: $X_3 = q\xi_1 - (p + q)\xi_2 + \xi_3$.
- **Why the printed statements fail:**
  1. Applying the Frobenius identity $[\xi_1, \xi_3](q) = \xi_2(q)$ to the printed $p, q$-PDEs yields $-1 = \xi_1(p + h q) - \xi_3(0) = 1$, a contradiction on any nonempty manifold.
  2. Since $\tfrac{1}{4}h^2 + \Delta^2 = 1$, the printed $r$-PDE simplifies to $\xi_3(r) = -\Delta^2 < 0$, whereas $[\xi_3, X_1] = 0$ forces $\xi_3(r) = 1$.
  3. Even with the repaired $(p, q)$-PDEs, the printed $X_3 = q\xi_1 - (p + q)\xi_2 + \xi_3$ fails to commute with $\xi_2$ whenever $h \neq 1$: $[\xi_2, X_3] = (h - 1)\xi_2 \neq 0$ (and with the printed $(p, q)$-PDEs it fails for every $h$).
- **Disproofs in Lean (`Papers/arxiv_2408_04938/BianchiFrames.lean`):**
  - Universal Frobenius disproof of the printed $(p, q)$-PDEs: `Papers.arxiv_2408_04938.bianchiVII_printed_pde_inconsistent`.
  - Universal and concrete 3D disproofs of the printed $r$-PDE: `Papers.arxiv_2408_04938.bianchiVII_printed_r_pde_disproof` and `Papers.arxiv_2408_04938.bianchiVII3D_printed_r_pde_false`.
  - Universal and concrete 3D disproofs of the printed $(p, q)$-PDEs and $X_3$: `Papers.arxiv_2408_04938.bianchiVII3D_printed_p_pde_false`, `Papers.arxiv_2408_04938.bianchiVII3D_printed_q_pde_false`, `Papers.arxiv_2408_04938.bianchiVII_printed_X3_disproof`, `Papers.arxiv_2408_04938.bianchiVII_printed_X3_with_printed_pdes_disproof`, `Papers.arxiv_2408_04938.bianchiVII3D_printed_X3_disproof`, and `Papers.arxiv_2408_04938.bianchiVII0_printed_X3_disproof`.
- **Adjusted formulation:** Replace the printed formulas by:
  - $X_3 = q\xi_1 - (p + h q)\xi_2 + \xi_3$,
  - $\xi_1(p) = 1,\ \xi_2(p) = 0,\ \xi_3(p) = -q$,
  - $\xi_1(q) = 0,\ \xi_2(q) = 1,\ \xi_3(q) = p + h q$,
  - $\xi_1(r) = 0,\ \xi_2(r) = 0,\ \xi_3(r) = 1$.
  - Repaired commutator, invariant frame, and Frobenius integrability (`Papers/arxiv_2408_04938/BianchiFramesPart2.lean`): `bianchiVIIMatrix`, `commute_bianchiVII`, `table2BianchiVIIInvariantFrame`, `bianchiVII_pde_integrability`.
  - Concrete 3D non-vacuity witness (`Papers/arxiv_2408_04938/BianchiFrames.lean`): `bianchiVII3DPreKLA`, `bianchiVII3DInvariantFrame`.

---

### 3. Table 1, Bianchi IX: Sign Discrepancy in Printed `r`-PDE (`results.tex:54`)

- **Compiled statement (`results.tex:54`, Table 1, Bianchi IX):** For structure constants $C_{23}^1 = C_{31}^2 = C_{12}^3 = 1$, Table 1 prints $\xi_3(r) = -\cos(p)/\cos(q)$ alongside $\xi_1(r) = 0$ and $\xi_2(r) = \sin(p)/\cos(q)$.
- **Why the printed statement fails:** Applying the Frobenius identities $[\xi_1, \xi_2](r) = \xi_3(r)$ and $[\xi_1, \xi_3](r) = -\xi_2(r)$ on any nonempty manifold with $\cos(q) \neq 0$ forces both $\cos(p) = 0$ and $\sin(p) = 0$, contradicting $\sin^2(p) + \cos^2(p) = 1$.
- **Disproofs in Lean (`Papers/arxiv_2408_04938/BianchiFrames.lean`):**
  - Universal Frobenius disproof: `Papers.arxiv_2408_04938.bianchiIX_printed_r_pde_inconsistent` and `Papers.arxiv_2408_04938.bianchiIX_printed_table2_disproof`.
  - Concrete 3D disproof on the open submanifold $U_{\mathrm{IX}} = \{x \in \mathbb{R}^3 \mid -\pi/2 < x^2 < \pi/2\}$ (`uIX`, i.e. `-(π / 2) < x 1 < π / 2` in 0-indexed Lean coordinates): `Papers.arxiv_2408_04938.bianchiIX3D_printed_r_pde_false`.
- **Adjusted formulation:** Replace $\xi_3(r) = -\cos(p)/\cos(q)$ by $\xi_3(r) = +\cos(p)/\cos(q)$ (leaving the printed frame matrix and the $p$- and $q$-PDEs unchanged).
  - Repaired commutator, invariant frame, and Frobenius integrability (`Papers/arxiv_2408_04938/BianchiFramesPart2.lean`): `commute_bianchiIX`, `table2BianchiIXInvariantFrame`, `bianchiIX_pde_integrability`.
  - Concrete 3D non-vacuity witness (`Papers/arxiv_2408_04938/BianchiFrames.lean`): `bianchiIX3DPreKLA`, `bianchiIX3DInvariantFrame`.

---

### 4. Section 3.2, Bianchi II Example: Non-Diffeomorphism Remark (`corollaries.tex:94`)

- **Compiled statement (`corollaries.tex:88-94`):** Comparing the Ryan–Shepley Bianchi II pre-KLA $\xi^{\mathrm{RS}}_1 = \partial_2$, $\xi^{\mathrm{RS}}_2 = \partial_3$, $\xi^{\mathrm{RS}}_3 = \partial_1 + x^3\partial_2$ and the Heisenberg Bianchi II pre-KLA $\xi^{\mathrm{H}}_1 = \partial_1$, $\xi^{\mathrm{H}}_2 = \partial_2 - \tfrac{1}{2}x^3\partial_1$, $\xi^{\mathrm{H}}_3 = \partial_3 + \tfrac{1}{2}x^2\partial_1$ on $\mathbb{R}^3$, the text writes down the pointwise frame transition matrix $\phi(x)$ mapping $\xi^{\mathrm{RS}}_I \mapsto \xi^{\mathrm{H}}_I$ and states: *"We note that this is not a Jacobian matrix; hence, there does not exist a diffeomorphism that connects the Lie algebras, despite both being of the same type."*
- **What holds and what fails:**
  - It is **true** that the specific pointwise matrix $\phi(x)$ printed at `corollaries.tex:92` is not a Jacobian matrix (`phiMatrix_not_jacobian`) and does not map $X^{\mathrm{RS}}$ to $X^{\mathrm{H}}$ (`phiMatrix_not_map_invariantFrame`), and it is **true** that no constant invertible $\mathrm{GL}(3)$ matrix transforms $\{\xi^{\mathrm{RS}}_a\}$ to $\{\xi^{\mathrm{H}}_a\}$ (`rs_no_gl3Transform_to_h`, `rs_no_invertible_gl3Transform_to_h`).
  - However, the claim that *"there does not exist a diffeomorphism that connects the Lie algebras"* (`corollaries.tex:94`) is **false**: the explicit global $C^\infty$ diffeomorphism $\Phi_{\mathrm{RSH}} : \mathbb{R}^3 \to \mathbb{R}^3$,
    $$\Phi_{\mathrm{RSH}}(x^1, x^2, x^3) = \bigl(x^2 - \tfrac{1}{2} x^1 x^3,\; x^3,\; x^1\bigr), \qquad \Phi_{\mathrm{RSH}}^{-1}(y^1, y^2, y^3) = \bigl(y^3,\; y^1 + \tfrac{1}{2} y^2 y^3,\; y^2\bigr),$$
    satisfies $(\Phi_{\mathrm{RSH}})_* \xi^{\mathrm{RS}}_a = \xi^{\mathrm{H}}_a$ for $a = 1, 2, 3$ and $(\Phi_{\mathrm{RSH}})_* X^{\mathrm{RS}}_i = X^{\mathrm{H}}_i$ for $i = 1, 2, 3$.
- **Disproof & witness in Lean (`Papers/arxiv_2408_04938/SeparatedBianchiII.lean`):**
  - `Papers.arxiv_2408_04938.phiRSH`, `Papers.arxiv_2408_04938.phiRSH_pushforward_rsXi`, `Papers.arxiv_2408_04938.phiRSH_pushforward_invariantFrame`, and the combined theorem `Papers.arxiv_2408_04938.bianchiII_diffeomorphism_disproof`.
  - Section 3.2's independent construction of the Ryan–Shepley and Heisenberg invariant frames, dual coframes, and spatial metrics (`eq:stb2-1` and `eq:stb2-2` in `corollaries.tex`) remains completely valid and is formalized in full in `SeparatedBianchiII.lean`. (Note: as documented in `SeparatedBianchiII.lean`, `spatialMetricRS` orders its diagonal coefficients $(a, b, c)$ along the dual coframe $(e^1, e^2, e^3)$, which swaps $a \leftrightarrow c$ relative to the printed coordinate-ordered form of `eq:stb2-1`; both conventions parameterize the same family of diagonal Bianchi II spatial metrics.)

## Source & Attribution

- **Title**: *Fundamental Cosmic Anisotropy and its Ramifications I: Killing vector fields and constructing their metric*
- **Author(s)**: Robbert W. Scholtens, Marcello Seri, Holger Waalkens, Rien van de Weygaert
- **Copyright**: Copyright © 2025 Robbert W. Scholtens, Marcello Seri, Holger Waalkens, Rien van de Weygaert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.04938 (`arXiv:2408.04938v4`); arXiv gr-qc (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the main results and supporting theory of `arXiv:2408.04938v4`, including Table 1 (`results.tex:40-59`, general invariant frames), Section 3.1 Example I Bianchi III (`corollaries.tex:3-33`), Section 3.2 Example II twice Bianchi II (`corollaries.tex:85-121`), Section 3.3 Separating the metric and Theorem 3.1 (`corollaries.tex:123-145`), and Section 4's definitions, Lemma 4.3, Table 2 (`methodology.tex:84-114`, Bianchi–Behr classification), and derivation/auxiliary theory (`methodology.tex:1-365`), with four minor, locally repairable mathematical discrepancies formally disproved and repaired (see [Formalization Notes](#formalization-notes)).

### Key Formalization Modeling Notes & Caveats

- **Naming convention (`table2*` declarations vs. Table 1 / Table 2):** In the compiled paper (`arXiv:2408.04938v4`), Table 1 (`results.tex:40-59`, `tab:forms`) tabulates the general Bianchi I–IX invariant frames, whereas Table 2 (`methodology.tex:84-114`, `tab:bianchis`) gives the Bianchi–Behr classification of 3D Lie algebras. Due to numbering carried over from an earlier draft, Lean declarations containing `table2` (for example `table2Section`, `table2InvariantFrame`, `table2BianchiIInvariantFrame`–`table2BianchiIXInvariantFrame`, `table2BianchiIVInvariantFrame`, `bianchiIX_printed_table2_disproof`, and `LieAlgebra.BianchiTable2Type` / `LieAlgebra.BianchiTable2Algebra` in `PaperLib`) formalize **Table 1** (`tab:forms` in `results.tex`), not Table 2 (`tab:bianchis` in `methodology.tex`). Table 2 is formalized by `LieAlgebra.BianchiType`, `LieAlgebra.BianchiParams`, and `LieAlgebra.BianchiAlgebra` in `PaperLib/Algebra/Lie/Bianchi/`.
- **Lemma 4.3 (`methodology.tex:39-55`) & Equation `(4.4)` (`methodology.tex:58-63`, `Symmetry.lean`):** Constancy of the stabilizer dimension over a surface of transitivity and the orbit–stabilizer dimension relation $r = q + s$ are formalized both directly for isometry subgroups and infinitesimal Killing orbits (`isotropySubgroupEquivOfEq`, `kerOrbitInfinitesimalEquiv`, `finrank_ker_orbitInfinitesimal_eq`, `finrank_lieAlgebra_eq_finrank_isotropy_add_dim`) and via the embedded Lie subgroup stabilizer bridge (`isEmbeddedLieSubgroup_comap_isotropySubgroup_top`, `finrank_lieSubalgebraOfSubgroup_stabilizer_eq_of_actsTransitivelyOn`, `finrank_lieAlgebra_eq_finrank_lieSubalgebra_stabilizer_add_dim`). For general pseudo-Riemannian signature, the Lie-group stabilizer theorems are parameterized by any Lie group `G` acting smoothly by pseudo-Riemannian isometries (`ρ : G →* PseudoRiemannianIsometry g` with `ContMDiffSMul J I ∞ G M`), while `ofRiemannianBundleIsometryEquiv` identifies the Riemannian bundle isometry group directly with `TauCeti.Isom`.
- **Definitions 4.4 & 4.5 (`methodology.tex:66-72`, `BianchiSpacetime.lean`):** Following the paper's synchronous/global-hyperbolicity splitting $\mathcal{M} = \mathbb{R} \times S$ (`methodology.tex:69`) and its use of purely spatial KVFs (`introduction.tex:180`, `corollaries.tex:132-136`), `SpatialKillingAlgebra`, `IsSpatiallyHomogeneous` (Definition 4.4), and `IsBianchiSpacetime` (Definition 4.5) are formalized on product spacetimes `ℝ × S` using a 3-dimensional transitive Lie algebra of purely spatial Killing fields (embedding canonically into `KillingField g cov` via `SpatialKillingField.toKillingFieldLieHom`). In `IsBianchiSpacetime`, the Bianchi requirement `dim(KLA) = 3` (`methodology.tex:70-72`) is directly captured, and `isBianchiSpacetime_of_finrank_killingField_le_three` proves that for a spatially homogeneous spacetime, $\dim(\mathrm{KillingField}) \le 3$ entails exact dimension 3.
- **Theorem 3.1 (`corollaries.tex:125-130`, `InvariantFrameExistence.lean`, `SeparatedMetric.lean`):** `separated_form_of_homogeneous_metric`, `separated_form_of_homogeneous_metric_at`, and `exists_separated_form_of_homogeneous_metric` derive the separated metric representation $g = g_{\mu\nu}(t)\,e^\mu e^\nu$ directly from `IsSpatiallyHomogeneous` without taking an invariant frame as an external assumption, obtaining global `(X, D)` from `exists_invariantFrame_dualFrame_of_simplyConnectedSpace` under `[I.Boundaryless] [SimplyConnectedSpace S]` (`results.tex:7`, `methodology.tex:8, 341`). `bianchiIMetric_separated_form_witness` provides a concrete non-vacuity witness.
- **Section 3.2 coefficient ordering (`SeparatedBianchiII.lean`):** In `spatialMetricRS` (formalizing the Ryan–Shepley Bianchi II metric `eq:stb2-1` in `corollaries.tex`), the diagonal coefficients $(a, b, c)$ are ordered according to the dual coframe $(e^1, e^2, e^3)$, corresponding to an $a \leftrightarrow c$ swap relative to the printed coordinate-ordered formula in `eq:stb2-1`.
- **Diagrams & Plots:** Inline TikZ schematics `fig:LieDrag` (`introduction.tex:78-163`) and `fig:constructionDiagram` (`methodology.tex:219-273`) illustrate Lie dragging along Killing fields and piecewise characteristic paths respectively; `fig:here` (`conclusion.tex:15-20`, `cmb_disc_spec.png`) is an illustrative CMB Sachs–Wolfe plot.

### Reusable `PaperLib` Foundations

Paper-independent algebraic and geometric infrastructure reused by this package resides in `PaperLib/`:

- `PaperLib/Algebra/Lie/Bianchi/` (namespace `LieAlgebra`):
  - `Defs.lean`: `BianchiType` (Classes A and B, Table 2), `BianchiParams`, `BianchiLie`, `BianchiAlgebra`, derived dimensions, and `BianchiTable2Type` / `BianchiTable2Algebra` (formalizing Table 1's structure constants).
  - `Equivalences.lean`: Explicit Lie algebra isomorphisms identifying Type II with Heisenberg, Type III with `AffineLine ℝ × ℝ`, Type IV with `JordanSolvable3`, Type VIII with `sl(2, ℝ)`, Type IX with `so(3, ℝ)`, and linking `BianchiAlgebra` to `BianchiTable2Algebra`.
  - `NonIsomorphism.lean`: Pairwise non-isomorphism `isEmpty_lieEquiv_of_ne` of all distinct Bianchi–Behr types.
  - `Classification.lean`: Existence and uniqueness classification of 3-dimensional real Lie algebras (`exists_bianchiType_lieEquiv`, `existsUnique_bianchiType_lieEquiv`).
- `PaperLib/Geometry/HomogeneousPseudoRiemannian/IsometryAction.lean`, `PaperLib/Geometry/PseudoRiemannian/Curvature.lean`, and `PaperLib/Geometry/Lie/EquivariantTangent.lean`: Pseudo-Riemannian isometries (`PseudoIsom`), curvature/connection helpers, and equivariant tangent vector fields.

### Paper Modules (`Papers/arxiv_2408_04938/`)

All declarations in `Papers/arxiv_2408_04938/` live inside `namespace Papers.arxiv_2408_04938` and are exported via `Papers/arxiv_2408_04938.lean`:

- `Symmetry.lean`: Section 4.1 (`methodology.tex:4-63`) — Pseudo-Riemannian isometries (`PseudoRiemannianIsometry`, `ofRiemannianBundleIsometryEquiv`), Killing vector fields and Killing Lie algebra (`KillingField`), transitivity and simple transitivity (`ActsTransitivelyOn`, `ActsSimplyTransitivelyOn`), Lemma 4.3 stabilizer conjugacy and Lie-group stabilizer bridge (`isotropySubgroupEquivOfEq`, `kerOrbitInfinitesimalEquiv`, `finrank_ker_orbitInfinitesimal_eq`, `isEmbeddedLieSubgroup_comap_isotropySubgroup_top`, `finrank_lieSubalgebraOfSubgroup_stabilizer_eq_of_actsTransitivelyOn`), and orbit–stabilizer dimension theorem $r = q + s$ (`finrank_lieAlgebra_eq_finrank_isotropy_add_dim`, `finrank_lieAlgebra_eq_finrank_lieSubalgebra_stabilizer_add_dim`).
- `BianchiSpacetime.lean`: Section 4.2 (`methodology.tex:64-138`) — Spatial lifts, spatial homogeneity (`SpatialKillingAlgebra`, `IsSpatiallyHomogeneous`), Bianchi models (`IsBianchiSpacetime`, `isBianchiSpacetime_of_finrank_killingField_le_three`, global spatial frame), Definition 4.8 Bianchi type $n$ metric classification (`IsBianchiTypeSpacetime`, `existsUnique_bianchiType_of_isBianchiSpacetime`), and concrete witnesses (`bianchiIMetric`, `bianchiISpacetime_witness`, `bianchiIMetric_isBianchiType_I`, `actsSimplyTransitivelyOn_bianchiIMetric`, `minkowski4_spatiallyHomogeneous_not_bianchi`).
- `InvariantFrame.lean`: Section 2 & Section 4.3 (`results.tex:8-37`, `methodology.tex:140-177`) — `PreKLA`, `InvariantFrame`, `DualFrame`, existence and uniqueness of the dual coframe (`existsUnique_dualFrame`), Lie derivative vanishing on coframes (`mlieDerivForm_dualFrame_eq_zero`, `lieDeriv_constSpatialBilin_eq_zero`, `isKillingField_spatialMetric`), general and synchronous time-dependent spacetime metrics (`generalSpacetimeMetric`, `isKillingField_liftSpatial_general`, `spacetimeMetric`, `isKillingField_liftSpatial`, `spacetimeMetric_eq_minkowski_synchronous`), and Bianchi V synchronous/non-synchronous metric witnesses (`bianchiVPreKLA`, `bianchiVGeneralNonSyncMetric`, `bianchiV_nonsync_metric_witness`).
- `InvariantFrameExistence.lean`: Global invariant frame existence (`results.tex:7`, `methodology.tex:178-216, 332-342`, `corollaries.tex:131-143`) — Frobenius ODE transport along piecewise coordinate paths and universal cover lifting on simply connected, boundaryless 3-manifolds (`exists_invariantFrame_at_of_simplyConnectedSpace`, `nonempty_invariantFrame_of_simplyConnectedSpace`, `exists_invariantFrame_dualFrame_of_simplyConnectedSpace`).
- `Characteristics.lean`: Section 4.3–4.4 (`methodology.tex:170-365`) — Determining PDE (`commute_iff_coords_pde`), characteristic ODE and matrix exponential (`coords_ode_along_integralCurve`, `coords_eq_matrixExp_along_integralCurve`, `adjointMatrix_eq_toMatrix_ad`, `adjointMatrix_eq_toMatrix_ad_preKLASubalgebra`, `adjointMatrix_bianchiV_eq_toMatrix_ad`, `coordDeriv_coords_eq_of_inverseFrame`), invariant frame structure constants and Bianchi type (`invariantFrame_structConst`, `invariantFrame_lieEquiv_preKLA`, `invariantFrame_same_bianchiType`), uniqueness (`invariantFrame_unique`), $\mathrm{GL}(3)$ equivariance (`invariantFrame_gl3_equivariance`), diffeomorphism naturality (`invariantFrame_pushforward`, `invariantFrame_pushforward_normalized`), and $\mathrm{GL}(3)$ naturality (`invariantFrame_gl3Transform_coords`, `invariantFrame_constScale_coords`, `preKLASubalgebra_gl3Transform_eq`).
- `BianchiFramesBase.lean`: Section 2 & Section 4.3 (`results.tex:40-59`, `methodology.tex:303-328` Remark 4.10) — Cartan/Maurer–Cartan equations and coframe role reversal (`cartanStructure_form_iff_mlieBracket`, `roleReversal_isKillingField_liftSpatial`), general Table 1 matrix-frame machinery (`table2Section`, `table2InvariantFrame`), and the Frobenius bracket identity (`mvfderiv_mlieBracket_preKLA`).
- `BianchiFramesPart1.lean`: Section 2 Table 1 (`results.tex:46-51`) — General invariant frames, commutator proofs, and Frobenius integrability for Bianchi Types I, II, III, IV (with repaired $\xi_3(r) = 1$), V, and $\mathrm{VI}_h$.
- `BianchiFramesPart2.lean`: Section 2 Table 1 (`results.tex:52-54`) — General invariant frames, commutator proofs, and Frobenius integrability for Bianchi Types $\mathrm{VII}_h$ (with repaired $X_3$ and $(p, q, r)$-PDEs), VIII, and IX (with repaired $\xi_3(r) = +\cos(p)/\cos(q)$).
- `BianchiFrames.lean`: Table 1 formalization notes disproofs & 3D witnesses — Universal and concrete 3-dimensional manifold counterexamples and non-vacuity witnesses for Types IV, $\mathrm{VII}_h$, and IX.
- `SeparatedBianchiIII.lean`: Section 3.1 (*Example I --- Bianchi III*, `corollaries.tex:3-33`) — Osetrin-adapted Bianchi III pre-KLA, $\mathrm{GL}(3)$ transformation $R$, $p$ and $r$ PDEs, invariant frame, dual coframe, general time-dependent metric (`bianchiIIIExGeneralMetric`), diagonal spacetime metric (`bianchiIIIExDiagMetric`), Killing verifications, and non-vacuity witness (`bianchiIIIExDiagMetric_witness`).
- `SeparatedBianchiII.lean`: Section 3.2 (*Example II --- twice Bianchi II*, `corollaries.tex:85-121`) — Ryan–Shepley and Heisenberg Bianchi II pre-KLAs, invariant frames, dual coframes, spatial metrics (`eq:stb2-1` with $a \leftrightarrow c$ coframe coefficient ordering, `eq:stb2-2`), non-Jacobian transition matrix $\phi$ (`phiMatrix_not_jacobian`, `phiMatrix_not_map_invariantFrame`), non-existence of constant $\mathrm{GL}(3)$ transformation (`rs_no_invertible_gl3Transform_to_h`), and the global diffeomorphism `phiRSH` (`bianchiII_diffeomorphism_disproof`).
- `SeparatedMetric.lean`: Section 3.3 (*Separating the metric*, `corollaries.tex:123-145`) — Theorem 3.1 (`separated_form_of_homogeneous_metric`, `separated_form_of_homogeneous_metric_at`, `exists_separated_form_of_homogeneous_metric`), non-vacuity witness (`bianchiIMetric_separated_form_witness`), and specializations to synchronous and spatial slice metrics (`homogeneous_synchronous_eq_spacetimeMetric`, `homogeneous_spatialSlice_eq_spatialMetric`).

## Paper-to-Lean Theorem Map

| Paper Item | Source Location | Lean Declaration(s) | Status |
|:--- |:--- |:--- |:--- |
| Def. 4.1 (Isometry & Killing Eq.) | `methodology.tex:5-14` | `PseudoRiemannianIsometry`, `ofRiemannianBundleIsometryEquiv`, `KillingField`, `KillingField.lieAlgebraOfIsLeviCivita` | Exact |
| Def. 4.2 (Transitivity & Simple Transitivity) | `methodology.tex:29-38` | `ActsTransitivelyOn`, `ActsSimplyTransitivelyOn`, `isotropySubgroup` | Exact |
| Lemma 4.3 (Constancy of $\dim\mathrm{Stab}$) | `methodology.tex:39-55` | `isotropySubgroupEquivOfEq`, `kerOrbitInfinitesimalEquiv`, `finrank_ker_orbitInfinitesimal_eq`, `finrank_lieSubalgebraOfSubgroup_stabilizer_eq_of_actsTransitivelyOn` | Exact (Lie-group bridge takes explicit `G →* PseudoRiemannianIsometry g`) |
| Eq. `(4.4)` Orbit–Stabilizer ($r = q + s$) | `methodology.tex:58-63` | `finrank_lieAlgebra_eq_finrank_isotropy_add_dim`, `finrank_lieAlgebra_eq_finrank_lieSubalgebra_stabilizer_add_dim` | Exact (explicit `G`-action) |
| Def. 4.4 & 4.5 (Spatial Homogeneity & Bianchi Model) | `methodology.tex:66-72` | `IsSpatiallyHomogeneous`, `IsBianchiSpacetime`, `isBianchiSpacetime_of_finrank_killingField_le_three`, `IsBianchiSpacetime.finrank_ker_evalAt_eq_zero`, `IsBianchiSpacetime.exists_spatialFrame` | Exact (purely spatial KLA on `ℝ × S`) |
| Table 2 & Bianchi–Behr Classification | `methodology.tex:83-126` | `LieAlgebra.BianchiType`, `LieAlgebra.existsUnique_bianchiType_lieEquiv` (`PaperLib.Algebra.Lie.Bianchi.*`) | Exact |
| Def. 4.8 (Bianchi Type $n$ Metric) | `methodology.tex:129-137` | `IsBianchiTypeSpacetime`, `existsUnique_bianchiType_of_isBianchiSpacetime` | Exact |
| Metric Frame & General Time-Dependent Form | `results.tex:14-37`, `methodology.tex:140-170` | `mlieDerivForm_dualFrame_eq_zero`, `isKillingField_spatialMetric`, `generalSpacetimeMetric`, `isKillingField_liftSpatial_general`, `bianchiV_nonsync_metric_witness`, `spacetimeMetric`, `isKillingField_liftSpatial`, `spacetimeMetric_eq_minkowski_synchronous` | Exact |
| Global Invariant Frame Existence | `results.tex:7-18`, `methodology.tex:178-216,332-342` | `exists_invariantFrame_at_of_simplyConnectedSpace`, `nonempty_invariantFrame_of_simplyConnectedSpace`, `exists_invariantFrame_dualFrame_of_simplyConnectedSpace` | Exact |
| Determining PDE & Method of Characteristics | `methodology.tex:171-301` | `commute_iff_coords_pde`, `coords_ode_along_integralCurve`, `coords_eq_matrixExp_along_integralCurve`, `adjointMatrix_eq_toMatrix_ad`, `adjointMatrix_eq_toMatrix_ad_preKLASubalgebra`, `coordDeriv_coords_eq_of_inverseFrame` | Exact |
| Lie Bracket of IF & Structure Constants | `methodology.tex:147-151,185-193` | `invariantFrame_structConst`, `invariantFrame_lieEquiv_preKLA`, `invariantFrame_same_bianchiType` | Exact |
| Remark 4.10 (Maurer–Cartan & Role Reversal) | `methodology.tex:303-328` | `cartanStructure_form_iff_mlieBracket`, `roleReversal_isKillingField_liftSpatial`, `adjointMatrix_eq_toMatrix_ad` | Exact |
| Aux. Results: Uniqueness, Diffeo & $\mathrm{GL}(3)$ Naturality | `methodology.tex:330-362` | `invariantFrame_unique`, `invariantFrame_pushforward`, `invariantFrame_gl3_equivariance`, `invariantFrame_gl3Transform_coords`, `preKLASubalgebra_gl3Transform_eq` | Exact |
| Table 1 (Types I, II, III, V, $\mathrm{VI}_h$, VIII) | `results.tex:46-48,50-51,53` | `table2Bianchi{I,II,III,V,VI,VIII}InvariantFrame`, `commute_bianchi{I,II,III,V,VI,VIII}` | Exact |
| Table 1 (Types IV, $\mathrm{VII}_h$, IX) | `results.tex:49,52,54` | `table2Bianchi{IV,VII,IX}InvariantFrame` + disproofs in `BianchiFrames.lean` | Repaired (see [Formalization Notes](#formalization-notes)) |
| Sec. 3.1 (Example I --- Bianchi III) | `corollaries.tex:3-33` | `bianchiIIIExPreKLA`, `bianchiIIIExPrimeIF`, `bianchiIIIExInvariantFrame`, `bianchiIIIExGeneralMetric`, `bianchiIIIExDiagMetric`, `bianchiIIIExDiagMetric_isKilling`, `bianchiIIIExDiagMetric_witness` | Exact |
| Sec. 3.2 (Example II --- twice Bianchi II) | `corollaries.tex:85-121` | `spatialMetricRS`, `spatialMetricH`, `phiMatrix_not_jacobian`, `phiMatrix_not_map_invariantFrame`, `bianchiII_diffeomorphism_disproof` | Repaired (`corollaries.tex:94`, see [Formalization Notes](#formalization-notes)) |
| Theorem 3.1 (Separated Form) | `corollaries.tex:123-145` | `separated_form_of_homogeneous_metric`, `separated_form_of_homogeneous_metric_at`, `exists_separated_form_of_homogeneous_metric`, `bianchiIMetric_separated_form_witness` | Exact (`SimplyConnectedSpace S`) |
