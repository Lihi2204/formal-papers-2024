# Formalization of `arXiv:2401.03957v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Krzysztof Stempak, *"Genuinely sharp estimates for heat kernels on some planar cones being Weyl chambers"*, targeting `main.tex` (`arXiv:2401.03957v1`).

## Source & Attribution

- **Title**: *Genuinely sharp estimates for heat kernels on some planar cones being Weyl chambers*
- **Author(s)**: Krzysztof Stempak
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2401.03957 (`arXiv:2401.03957v1`); DOI: https://doi.org/10.1016/j.jde.2024.05.052; *Journal of Differential Equations*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The Section 6 Appendix (A) dihedral conjecture is formalized purely as a named `Prop` hypothesis (`WeylChamber.DihedralChamberHeatKernelConjectureFor` and `WeylChamber.DihedralChamberHeatKernelConjecture` in `DihedralConjecture.lean`), together with an unconditional proof of its equivalence to the boundary-and-vertex distance formulation for `m ≥ 2` (`WeylChamber.dihedralChamberHeatKernelConjectureFor_iff_dist`). Cases `m = 1, 2, 3, 4` are proved unconditionally under standard Lean axioms (`dihedralChamberHeatKernelConjectureFor_small`); general `m ≥ 5` results in Appendix (B) and (C) (`wedge_heatKernel_comparable_of_conjecture`, `dihedralChamber_gsc_of_conjecture`) take `DihedralChamberHeatKernelConjectureFor m` as an explicit `Prop` hypothesis.

## Scope

- **Axiom footprint**: Every theorem in `Papers.arxiv_2401_03957.*` and `WeylChamber.*` depends strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Zero custom axioms, zero conjecture axioms, and zero `sorry`s are used.
- **Repaired source discrepancies**: All mathematical discrepancies identified in `arXiv:2401.03957v1` (numerical prefactors in $I_2(4)$ and $I_2(3)$ method-of-images formulas, local claims in Sections 4.3 and 5, and the Appendix (B) wedge root-system/duplicate-distance prints) are documented in [Formalization Notes](#formalization-notes), paired with explicit Lean refutation theorems and repaired proofs of all downstream results.

## Architecture

### Shared Reusable Foundations (`PaperLib/Analysis/PDE/WeylChamber/`, `namespace WeylChamber`)

| Module | Contents |
| :--- | :--- |
| `Comparability.lean` | `IsUniformlyComparableOn`, `IsQualitativelySharpGaussianOn`, `IsGenuinelySharpGaussianOn`, algebraic closure, rational/exponential/Gaussian-absorption equivalences, hyperbolic monotonicity (`strictAntiOn_sinh_mul_div_sinh`, `strictMonoOn_sinh_div_self`, `sinh_div_mul_sinh_div_lt`) |
| `RootSystem.lean` | `weylWall`, `weylReflection`, `IsFiniteEuclideanRootSystem`, `weylGroup`, `weylChamber`, simple-root cone generation (`weylSimpleRoots`), finiteness of `weylGroup`, chamber characterizations |
| `ChamberSeparation.lean` | `weylFacet`, `weylFacetInterior`, Weyl-group distance monotonicity `‖x - y‖ < ‖g x - y‖` for `g ≠ 1`, chamber separation from walls, orbit separation |
| `Kernel.lean` | Method-of-images `weylEtaHeatKernel`, smoothness (`ContDiff`), symmetry, equivariance, parabolic scaling, heat equation, Dirichlet/Neumann boundary conditions, sharp Neumann bound (Eq. 1.6), ball volume `|B(x, r) ∩ C_+| ≃ r^d`, convex Gaussian compatibility (`c = 1/4`) |
| `StandardSystems.lean` | Orthogonal root systems `orthogonalRootSystem` and chambers `orthogonalChamber`, dihedral root systems `dihedralRootSystem` (`I_2(m)`) and chambers `dihedralChamber`, Weyl group enumeration (`card = 2m`), complete classification of characters on `I_2(3)` and `I_2(4)` |
| `DihedralHarmonic.lean` | Harmonic profile `dihedralHarmonicProfile` (`h_m`), binomial & polar forms, `HarmonicOnNhd`, chamber positivity & boundary vanishing, cotangent slopes `dihedralRootSlope`, linear factors `dihedralHarmonicFactor` |
| `DihedralConjecture.lean` | Open conjecture `DihedralChamberHeatKernelConjectureFor` / `DihedralChamberHeatKernelConjecture`, exact `Metric.infDist` formulas to boundary rays and vertex, unconditional equivalence between the harmonic-factor and boundary-and-vertex distance formulations (`dihedralChamberHeatKernelConjectureFor_iff_dist`) |

### Paper Formalization (`Papers/arxiv-2401.03957/`, `namespace Papers.arxiv_2401_03957`)

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Orthogonal.lean` | Sec. 1 Prop. 1.1, Sec. 3 | `isUniformlyComparableOn_orthogonalHeatKernel`, `orthogonalHarmonicProfile`, `orthogonalVolumeProfile`, `isUniformlyComparableOn_orthogonalVolumeProfile`, `orthogonalDet_gaussian_{lower,upper}_bound`, `isQualitativelySharpGaussianOn_orthogonal_det`, `isUniformlyComparableOn_orthogonalHeatKernel_longTime`, `isUniformlyComparableOn_orthogonalHalfSpace_dirichlet`, `not_isUniformlyComparableOn_orthogonalHalfSpace_saloffCoste` |
| `DihedralFourMixed.lean` | Sec. 4, Sec. 4.1–4.2 | Repaired `(1)`–`(4)`, `(1)'`, `(2)'`, `dihedralFour_prefactor_erratum_ne`, `weylEtaHeatKernel_dihedralFour_domination`, Prop. 4.1 (`isUniformlyComparableOn_weylEtaHeatKernel_dihedralFourSignN2`), Prop. 4.2 (`isUniformlyComparableOn_weylEtaHeatKernel_dihedralFourSignN1`), boundary behavior |
| `DihedralFourDirichletClaims.lean` | Sec. 4.3 (Lem. 4.3, Claim 1) | `dihedralFourG`, `strictMonoOn_sinh_div_sinh_mul`, boundary limits & `not_tendsto_dihedralFourG_s_zero_right_zero`, `dihedralFourS`, `dihedralFourP`, `continuous_dihedralFourP`, `dihedralFourP_one_erratum_ne`, `isUniformlyComparableOn_dihedralFourG_claim1` (Eqs. 4.6, 4.9, 4.10) |
| `DihedralFourDirichlet.lean` | Sec. 4.3 (Claims 2–3, Thm. 1.3, Rmk. 4.4) | `dihedralFourL`, `isUniformlyComparableOn_dihedralFourL` (Eq. 4.12), `not_min_inv_add_one_div_le_two`, `isUniformlyComparableOn_ble_claim2` (Eq. 4.13), `isUniformlyComparableOn_deriv_dihedralFourG_claim2` (Eq. 4.11), `isUniformlyComparableOn_dihedralFourG_claim2` (Eq. 4.7), `isUniformlyComparableOn_dihedralFourG_claim3` (Eq. 4.8), `isUniformlyComparableOn_dihedralFour_ort` (Eq. 4.5), `isUniformlyComparableOn_weylEtaHeatKernel_dihedralFour_det` (Thm. 1.3 / Eq. 1.5), `weylEtaHeatKernel_dihedralFour_det_eq_zero_boundary`, `dihedralFour_longTime_decay_{triv,N1,N2,det}` (Rmk. 4.4) |
| `DihedralThreeSmallSeries.lean` | Sec. 5.1 setup | `dihedralThreeG`, `dihedralThreeSmallS`, `dihedralThreeTruncLayer`, `dihedralThreeSmallRegion`, `dihedralThreeSmallQ`, `dihedralThreeSmallR`, `dihedralThreeSmallPm`, `dihedralThreeSmallSm_eq`, `hasSum_dihedralThreeSmallSm` (Eqs. 5.7–5.9) |
| `DihedralThreeSmall.lean` | Sec. 5.1, App. (D) | `dihedralThreeSmallMajorant`, `abs_dihedralThreeSmallPm_le`, `dihedralThreeSmallP`, `continuous_dihedralThreeSmallP`, `dihedralThreeSmallS_eq`, `isUniformlyComparableOn_dihedralThreeG_small`, `dihedralThreeSmallPm_five_zero_ne`, boundary positivity items (1)–(4) |
| `DihedralThreeLargeSeries.lean` | Sec. 5.2 setup & Case (A) series | Case partition `dihedralThreeLargeCase{A,B,C,D}`, `dihedralThreeLargeS`, `dihedralThreeLargeQ`, `dihedralThreeLargePm`, `dihedralThreeLargeQ_three_one_zero_ne_eight`, `dihedralThreeLargePm_three_ne_four_mul`, `continuous_dihedralThreeLargeP`, `dihedralThreeLargeS_eq` (Eqs. 5.10, 5.11) |
| `DihedralThreeLargeCaseA.lean` | Sec. 5.2 Case (A) | Diffeomorphism `dihedralThreePhiStar`, `dihedralThreeLargeSStar_neg_one_limit_ne` (Eq. 5.13), `not_exists_continuousOn_closure_dihedralThreeLargePStar`, `dihedralThreeLargeGs_pos`, `isUniformlyComparableOn_dihedralThreeLargePStar` (Eq. 5.12), `isUniformlyComparableOn_dihedralThreeG_caseA` |
| `DihedralThreeLarge.lean` | Sec. 5.2 Cases (B)–(D) | `dihedralThreeLargeBond{L,R}`, `isUniformlyComparableOn_dihedralThreeG_case{B,C,D}`, `dihedralThreeLargeF_zero_one_one`, `dihedralThreeLargeF_corner_le`, global `isUniformlyComparableOn_dihedralThreeG` (Eq. 5.2) |
| `DihedralThree.lean` | Sec. 5, Thm. 1.2 | `dihedralThreePhiDet`, `weylEtaHeatKernel_dihedralThree_det_eq`, `dihedralThree_prefactor_erratum_ne`, `weylEtaHeatKernel_dihedralThree_det_pos`, frontier vanishing, `isUniformlyComparableOn_dihedralThree_est` (Eq. 5.1), `isUniformlyComparableOn_weylEtaHeatKernel_dihedralThree_det` (Thm. 1.2 / Eq. 1.4), `isUniformlyComparableOn_weylEtaHeatKernel_dihedralThree_det_largeTime` ($t^{-4}$ decay) |
| `AppendixWedge.lean` | Sec. 6 App. (B) | `wedgeRootSystem`, `wedgeNormal1`, `wedgeNormal2`, `wedgeChamber`, `wedgeFace{1,2}`, `wedgeEdge`, exact `Metric.infDist` formulas, `weylEtaHeatKernel_wedge_eq_mul_dihedral`, conditional `wedge_heatKernel_comparable_of_conjecture`, Discrepancy 5 `printedWedgeR_*` & `not_wedgeBoundRHS_comparable_printed` |
| `AppendixGeometry.lean` | Sec. 6 App. (A) & (C) | Table 1 (`m = 1..6`), unconditional `dihedralChamberHeatKernelConjectureFor_{one,two}`, `wedge_heatKernel_comparable_two`, sLd rotations, unconditional `dihedralChamber_uuu` (denominator comparability), conditional `dihedralChamber_gsc_of_conjecture` (qualitatively sharp Gaussian bound) |
| `Appendix.lean` | Sec. 1–2, App. (A)–(C) | `hyperbolic_{sin_sin,sin_cos,cos_cos}`, `neumannHeatKernel_comparable` (Eq. 1.6), `weylChamber_ballVolume_comparable`, `neumannHeatKernel_genuinelySharpGaussian`, unconditional `dihedralChamberHeatKernelConjectureFor_{three,four,small}`, `dihedralFour_det_three_factor_reformulation`, `wedge_heatKernel_comparable_{three,four}`, unconditional `dihedral{Three,Four}_gsc`, strict separation `not_dihedral{Three,Four}_comparable_gsc_quarter` |

The root umbrella [Papers/arxiv-2401.03957.lean](Papers/arxiv_2401_03957/) exports all 13 paper modules under `Papers.arxiv_2401_03957`.

## Paper-to-Lean Correspondence

- **Section 1**:
  - Proposition 1.1 (Eq. 1.3): `Papers.arxiv_2401_03957.isUniformlyComparableOn_orthogonalHeatKernel` (`Orthogonal.lean`).
  - Theorem 1.2 (Eq. 1.4): `Papers.arxiv_2401_03957.isUniformlyComparableOn_weylEtaHeatKernel_dihedralThree_det` (`DihedralThree.lean`).
  - Theorem 1.3 (Eq. 1.5): `Papers.arxiv_2401_03957.isUniformlyComparableOn_weylEtaHeatKernel_dihedralFour_det` (`DihedralFourDirichlet.lean`), plus the 3-factor reformulation (`main.tex:180–182`) in `dihedralFour_det_three_factor_reformulation` (`Appendix.lean`) and boundary vanishing in `weylEtaHeatKernel_dihedralThree_det_eq_zero_of_mem_frontier_left`, `weylEtaHeatKernel_dihedralThree_det_eq_zero_of_mem_frontier_right` (`DihedralThree.lean`), and `weylEtaHeatKernel_dihedralFour_det_eq_zero_boundary` (`DihedralFourDirichlet.lean`).
  - General Neumann bound (Eq. 1.6), chamber ball volume `|B(x, r) ∩ C_+| ≃ r^d`, and convex Gaussian rate `c = 1/4`: `WeylChamber.isUniformlyComparableOn_weylEtaHeatKernel_triv`, `isUniformlyComparableOn_measure_ball_inter_weylChamber`, `isGenuinelySharpGaussianOn_weylEtaHeatKernel_triv` (`Kernel.lean`) and specializations in `Appendix.lean`.
- **Section 2**:
  - Method-of-images kernel (Eq. 2.1), smoothness, PDE, boundary conditions, reflection-group distance monotonicity: `WeylChamber.weylEtaHeatKernel`, `RootSystem.lean`, `ChamberSeparation.lean`, `Kernel.lean`.
  - Hyperbolic product-to-sum identities (Eqs. 2.2–2.4): `hyperbolic_sin_sin`, `hyperbolic_sin_cos`, `hyperbolic_cos_cos` (`Appendix.lean`).
- **Section 3**:
  - Product formula (Eq. 3.1), Remark 3.1 (`V_{h^2}`, Eq. 3.2, Eq. 1.2), Remark 3.2 (long-time decay), half-space Dirichlet bound (Eq. 3.3), and explicit refutation of the half-space Saloff-Coste equivalence (Eq. 3.4): `Orthogonal.lean`.
- **Section 4**:
  - Formulas `(1)`–`(4)` (repaired prefactor + Discrepancy 1), `cosh` difference identity (Eq. 4.1), `(1)'`, `(2)'`, positivity, domination, `sinh` asymptotic (Eq. 4.2), Proposition 4.1 (Eq. 4.3), Proposition 4.2 (Eq. 4.4), and boundary behavior: `DihedralFourMixed.lean`.
  - Section 4.3: `dihedralFourG`, Lemma 4.3, boundary limits, Claim 1 (Eqs. 4.6, 4.9, 4.10), Claim 2 (Eqs. 4.7, 4.11–4.13), Claim 3 (Eq. 4.8), reduced ratio equivalence (Eq. 4.5), Theorem 1.3, and Remark 4.4: `DihedralFourDirichletClaims.lean`, `DihedralFourDirichlet.lean`.
- **Section 5**:
  - Method-of-images formula (Discrepancy 2 repair), positivity, frontier vanishing, reduced equivalences (Eqs. 5.1, 5.2), Theorem 1.2, long-time $t^{-4}$ decay, Section 5.1 (Eqs. 5.5–5.9, boundary items (1)–(4)), and Section 5.2 Cases (A)–(D) (Eqs. 5.10–5.18): `DihedralThreeSmallSeries.lean`, `DihedralThreeSmall.lean`, `DihedralThreeLargeSeries.lean`, `DihedralThreeLargeCaseA.lean`, `DihedralThreeLarge.lean`, `DihedralThree.lean`.
- **Section 6 (Appendix)**:
  - **(A)**: Harmonic profile `h_m`, factorizations (Eqs. 6.1–6.2), Table 1 (`m = 1..6`), Conjecture (Eq. 6.3), and equivalence between the harmonic-factor and boundary-and-vertex distance formulations (`DihedralHarmonic.lean`, `DihedralConjecture.lean`, `AppendixGeometry.lean`), plus unconditional proof of both formulations for `m = 1, 2, 3, 4` (`AppendixGeometry.lean`, `Appendix.lean`).
  - **(B)**: Wedge chamber `H_m ⊂ ℝ^d`, inward normals, distances to faces/edge, kernel factorization, conditional & unconditional (`m = 2, 3, 4`) wedge heat-kernel comparability, and Discrepancy 5 counterexamples (`AppendixWedge.lean`, `AppendixGeometry.lean`, `Appendix.lean`).
  - **(C)**: Special Lipschitz domain rotations, unconditional denominator comparability (`dihedralChamber_uuu`), conditional & unconditional (`m = 3, 4`) Gyrya–Saloff-Coste bounds, and strict separation proofs showing Theorem 1.2 (Eq. 1.4), Theorem 1.3 (Eq. 1.5), and the Conjecture (Eq. 6.3) are strictly stronger than the `c = 1/4` `h_m(x_{*,√t})` ratio (`AppendixGeometry.lean`, `Appendix.lean`).
  - **(D)**: Uniform M-test bounds on cubes `(-r, r)^3` and continuity of `P(s, X, Y)` (`DihedralThreeSmall.lean` and `DihedralFourDirichletClaims.lean`).

## Verification

All modules in `Papers.arxiv_2401_03957` and `PaperLib.Analysis.PDE.WeylChamber.*` compile
with zero `sorry`s, pass `runLinter` and `module-system`, and depend strictly on the standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Formalization Notes

Mathematical discrepancies identified in `main.tex` (`arXiv:2401.03957v1`, Krzysztof Stempak, *"Genuinely sharp estimates for heat kernels on some planar cones being Weyl chambers"*). All are local, repairable formula, prefactor, boundary, or proof-step discrepancies: every affected formula is repaired in the formalization, explicitly refuted under standard Lean axioms by a concrete Lean theorem in `namespace Papers.arxiv_2401_03957`, and all downstream propositions and main theorems (`Proposition 1.1`, `Theorem 1.2`, `Theorem 1.3`, `Proposition 4.1`, `Proposition 4.2`, `Remark 3.1–3.2`, `Remark 4.4`, and Appendix `(A)`–`(D)`) hold as stated.

---

### 1. Missing Numerical Prefactors in Method-of-Images Formulas (`main.tex:390, 555, 876`)

- **Source (`main.tex:390, 555`, Section 4 / 4.3, `arXiv:2401.03957v1`)**:
  Line 390 writes
  $$p_t^{\eta, C_+^{(4)}}(x, y) = \frac{1}{2\pi t} \exp\Big(-\frac{\|x-y\|^2}{4t}\Big)\exp\Big(-\frac{\langle x, y \rangle}{2t}\Big)\Psi_{t,\eta}(x,y),$$
  which is $1/2$ of the true value (since $4 p_t^{(2)}(x-y) = \frac{1}{\pi t} \exp(-\|x-y\|^2/(4t))$), and line 555 writes $p_t^{\det, C_+^{(4)}}(x,y) = e^{-\langle x,y\rangle/(2t)}\Psi_{t,\det}(x,y) p_t^{(2)}(x-y)$, which is $1/4$ of the true value.
  - **Refutation**: `Papers.arxiv_2401_03957.dihedralFour_prefactor_erratum_ne` (`DihedralFourMixed.lean`) exhibits $t = 1$, $x = y = (2, 1) \in C_+^{(4)}$, proving both the line 390 ratio ($1/2$) and the line 555 ratio ($1/4$) against `weylEtaHeatKernel`.
  - **Repair**: `four_mul_heatKernel_fin_two` and `weylEtaHeatKernel_dihedralFour_{det,SignN1,SignN2,triv}_eq` (`DihedralFourMixed.lean`) include the exact prefactor $4$. All comparability estimates remain unaffected because constant positive factors preserve `IsUniformlyComparableOn`.

- **Source (`main.tex:876`, Section 5, `arXiv:2401.03957v1`)**:
  Line 876 writes $p_t^{\det, C_+^{(3)}}(x,y) = e^{-\langle x,y\rangle/(2t)}\Phi_{t,\det}(x,y)p_t^{(2)}(x-y)$, omitting the overall factor of $2$.
  - **Refutation**: `Papers.arxiv_2401_03957.dihedralThree_prefactor_erratum_ne` (`DihedralThree.lean`) proves at $t = 1$, $x = y = (2, 0) \in C_+^{(3)}$ that the printed expression equals $\frac{1}{2} p_1^{\det, C_+^{(3)}}(x,y) \ne p_1^{\det, C_+^{(3)}}(x,y)$.
  - **Repair**: `weylEtaHeatKernel_dihedralThree_det_eq` (`DihedralThree.lean`) includes the exact factor $2$.

---

### 2. Section 4.3 ($I_2(4)$ Dirichlet Analysis: `main.tex:639, 721, 735, 782`)

- **Boundary limit $G(0^+, X, Y)$ (`main.tex:639`, `arXiv:2401.03957v1`)**:
  Line 639 writes $G(0^+, X, Y) = 0$ for $0 < Y < X$. In fact, $\frac{\sinh(s X)}{\sinh(s Y)} \to \frac{X}{Y}$ as $s \to 0^+$, so $\lim_{s \to 0^+} G(s, X, Y) = 1 - \frac{X \sinh Y}{Y \sinh X} > 0$.
  - **Refutation**: `Papers.arxiv_2401_03957.not_tendsto_dihedralFourG_s_zero_right_zero` (for all $0 < Y < X$) and `dihedralFourG_s_zero_limit_two_one_ne` (concrete value $1 - (\cosh 1)^{-1} \ne 0$ at $(X, Y) = (2, 1)$) in `DihedralFourDirichletClaims.lean`.
  - **Repair**: Exact right-hand limit `tendsto_dihedralFourG_s_zero_right` and positivity `dihedralFourG_s_zero_limit_pos` (`DihedralFourDirichletClaims.lean`).

- **Leading series term $P_1(s, X, Y)$ (`main.tex:721`, `arXiv:2401.03957v1`)**:
  Line 721 writes $P_1(s, X, Y) = 16$, whereas the $m = 1$ summand in Eq. (4.10) equals $P_1(s, X, Y) = \frac{1}{1!3!} \cdot (-2)(-2) \cdot 4 = \frac{8}{3}$ (since $\widehat{P}_{0,1}^{(1)}(X, Y) = -2$).
  - **Refutation & Repair**: `Papers.arxiv_2401_03957.dihedralFourP_one_erratum_ne` refutes $P_1 = 16$, and `dihedralFourPm_one` proves $P_1 = 8/3$ (`DihedralFourDirichletClaims.lean`), yielding the sharp positive lower bound $P(s, X, Y) \ge 8/3$ on $[0, 1] \times \{0 \le Y \le X \le 1\}$.

- **Proof of Claim 2 integral range (`main.tex:735`, `arXiv:2401.03957v1`)**:
  Line 735 argues $G(s, X, Y) = \int_Y^X \partial_T G(s, T, Y)\, dT \simeq (1-s)(X-Y)$ using Eq. (4.11) ($\partial_T G \simeq 1-s$), whose proof requires $T > 1$. When $0 < Y < 1 < X$, Eq. (4.11) does not apply on $[Y, 1]$.
  - **Repair**: `isUniformlyComparableOn_dihedralFourG_claim2` (`DihedralFourDirichlet.lean`) splits at $T = 1$ when $Y < 1$, combining Claim 1 at $(s, 1, Y)$ with the mean-value / `\eqref{new}` estimate on $[1, X]$.

- **Upper bound on $\min(1/s, 1 + 1/(1-s))$ (`main.tex:782`, `arXiv:2401.03957v1`)**:
  Line 782 writes $X \le \min\big(\frac{1}{s}, 1 + \frac{1}{1-s}\big) \le 2$ for $s \in (0, 1)$. On $(0, 1)$, $\min\big(\frac{1}{s}, 1 + \frac{1}{1-s}\big)$ attains its maximum $\frac{3 + \sqrt{5}}{2} \approx 2.618$ at $s = \frac{\sqrt{5}-1}{2}$ (and already equals $5/2 > 2$ at $s = 1/3$).
  - **Refutation & Repair**: `Papers.arxiv_2401_03957.not_min_inv_add_one_div_le_two` (`DihedralFourDirichlet.lean`) proves the concrete counterexample at $s = 1/3$ ($= 5/2 \not\le 2$) and the valid uniform bound $< 3$ used in `isUniformlyComparableOn_ble_claim2`.

---

### 3. Section 5 ($I_2(3)$ Dirichlet Analysis: `main.tex:1071, 1188, 1200, 1203, 1219, 1234, 1520`)

- **Boundary evaluation $P_m(s, X, 0)$ for odd $m \ge 3$ (`main.tex:1071`, `arXiv:2401.03957v1`)**:
  Line 1071 prints $P_m(s, X, 0) = \frac{Q_{m,0}(s)}{(m-1)!}$ for all odd $m \ge 3$, omitting the factor $X^{m-3}$ (present for both parities). For odd $m \ge 5$, $P_m(s, 0, 0) = 0$, so $P(s, 0, 0) = P_3(s, 0, 0) = 1/2$ rather than $\sum_{k=1}^\infty \frac{Q_{2k+1,0}(s)}{(2k)!}$; moreover, boundary positivity $P(\pm 1, X, 0) > 0$ for $X > 0$ cannot rely on $m \ge 5$ odd terms vanishing at $X = 0$ alone.
  - **Refutation**: `Papers.arxiv_2401_03957.dihedralThreeSmallPm_five_zero_ne` (`DihedralThreeSmall.lean`) evaluates $P_5(0, 1/2, 0) \ne \frac{Q_{5,0}(0)}{4!}$.
  - **Repair**: `dihedralThreeSmallPm_zero_right`, `dihedralThreeSmallP_zero_zero`, and boundary derivative analysis establishing `dihedralThreeSmallP_one_zero_pos` and `dihedralThreeSmallP_neg_one_zero_pos` (`DihedralThreeSmall.lean`).

- **Extraneous powers of $2$ in $Q_{m,j}(s)$ and missing factor $4$ in $P_m$ (`main.tex:1188, 1200, 1203`, `arXiv:2401.03957v1`)**:
  Line 1188 prints an extraneous factor $2^m$ in $Q_{m,j}(s)$ (making $Q_{3,1}(0) = 8$ rather than $1$), line 1200 omits the factor $4$ in the denominator of $P_m(s, X, Y)$, and line 1203 gives $P_3 = 4(X + Y)$ instead of $P_3(s, X, Y) = (X + Y)/8$. (The subsequent identity in Eq. (5.14) at line 1225, $S^*(s, T, U) = 4 T U P^*(s, T, U)$, holds as written and is proved in `dihedralThreeLargeSStar_eq`.)
  - **Refutation**: `Papers.arxiv_2401_03957.dihedralThreeLargeQ_three_one_zero_ne_eight` and `dihedralThreeLargePm_three_ne_four_mul` (`DihedralThreeLargeSeries.lean`).
  - **Repair**: Repaired formulas `dihedralThreeLargeQ`, `dihedralThreeLargePm`, and `dihedralThreeLargeS_eq` (`DihedralThreeLargeSeries.lean`).

- **Extension of $S^*$ at $s = -1$ (`main.tex:1219`, `arXiv:2401.03957v1`)**:
  Line 1219 (Eq. 5.13) prints $S^*(\pm 1, T, U) = (1 - e^{\mp T})(1 - e^{\mp U})$, which for $s = -1$ gives $(1 - e^T)(1 - e^U) = e^{T+U}(1 - e^{-T})(1 - e^{-U}) > (1 - e^{-T})(1 - e^{-U})$ (both factors are negative for $T, U > 0$, so their product is positive and strictly larger than the true limit $(1 - e^{-T})(1 - e^{-U})$).
  - **Refutation & Repair**: `Papers.arxiv_2401_03957.dihedralThreeLargeSStar_neg_one_limit_ne` refutes the printed $s = -1$ value at $T = U = 1/2$, and `tendsto_dihedralThreeLargeSStar_neg_one` proves the true limit (`DihedralThreeLargeCaseA.lean`).

- **Non-existence of continuous extension of $P^*$ to $\overline{\mathcal{R}^*}$ (`main.tex:1234`, `arXiv:2401.03957v1`)**:
  Line 1234 asserts that $P^* = P \circ \Phi$ extends continuously to $\overline{\mathcal{R}^*}$. Along rays $q_c(s) = (s, c(1-s), 1/2)$ ($c \ge 1$) approaching $(1, 0, 1/2) \in \partial \mathcal{R}^*$, $P^*(q_c(s))$ converges to distinct limits $\frac{1 - e^{-1/2}}{2} - e^{-1/2}\frac{1 - e^{-2c}}{8c}$ depending on $c$.
  - **Refutation**: `Papers.arxiv_2401_03957.not_exists_continuousOn_closure_dihedralThreeLargePStar` (`DihedralThreeLargeCaseA.lean`).
  - **Repair**: The intended estimate $P^* \simeq 1$ on $\mathcal{R}^*$ (Eq. 5.12) nevertheless holds and is proved directly via uniform bounds on `dihedralThreeLargeSStar` (`isUniformlyComparableOn_dihedralThreeLargePStar`, `DihedralThreeLargeCaseA.lean`).

- **Strict vs. non-strict corner inequality in Case (D) (`main.tex:1520`, `arXiv:2401.03957v1`)**:
  Line 1520 (Eq. 5.18) writes $F_s\big(\frac{1}{1-s}, \frac{1}{1+s}\big) < \frac{1}{\cosh 1}$ for all $(s, X, Y) \in \mathcal{R}$, whereas equality holds at $s = 0$: $F_0(1, 1) = \frac{1}{\cosh 1}$.
  - **Refutation & Repair**: `Papers.arxiv_2401_03957.dihedralThreeLargeF_zero_one_one` establishes equality at $s = 0$, while `dihedralThreeLargeF_corner_lt` ($s \ne 0$) and `dihedralThreeLargeF_corner_le` ($\le \frac{1}{\cosh 1}$ uniformly) repair Eq. (5.18) and establish `isUniformlyComparableOn_dihedralThreeG_caseD` (`DihedralThreeLarge.lean`).

---

### 4. Section 6 Appendix (B) & (C) (`main.tex:1696–1700, 1726, 1794`)

- **Printed wedge root system $R = R_1 \sqcup R_{2,m}$ (`main.tex:1696–1700`, `arXiv:2401.03957v1`)**:
  Lines 1697–1699 print $R_1 = \{\pm e_1, \dots, \pm e_{d-2}, 0, 0\}$ (containing $0$) and $R_{2,m}$ indexed over $j = 0, \dots, 2d-1$ with independent $\pm$ signs on $\cos(2\pi j/m)$ and $\sin(2\pi j/m)$ (depending on $d$ and failing to match the orthogonal embedding of $I_2(m)$ into the last two coordinates of $\mathbb{R}^d$).
  - **Refutation**: `zero_mem_printedWedgeR1`, `not_isFiniteEuclideanRootSystem_printedWedgeR1`, `not_isFiniteEuclideanRootSystem_printedWedgeR`, and `printedWedgeR_ne_wedgeRootSystem_d3_m4` (`AppendixWedge.lean`).
  - **Repair**: `WeylChamber` wedge root system `wedgeRootSystem d m = wedgeEmbed hd '' dihedralRootSystem m` (`0_{ℝ^{d-2}} × I_2(m) ⊆ ℝ^d`) is proved to be a genuine `IsFiniteEuclideanRootSystem` cutting out $H_m$ (`isFiniteEuclideanRootSystem_wedgeRootSystem`, `wedgeChamber_eq_halfSpace_inter`, `AppendixWedge.lean`).

- **Duplicate boundary-face distance factor in the wedge bound (`main.tex:1726`, `arXiv:2401.03957v1`)**:
  Line 1726 repeats $\big(1 \wedge \frac{\delta_{S_{1,m}}(x)\delta_{S_{1,m}}(y)}{t}\big)$ twice instead of pairing $\delta_{S_{1,m}}$ with $\delta_{S_{2,m}}$.
  - **Refutation**: `not_wedgeBoundRHS_comparable_printed` (`AppendixWedge.lean`, all $d \ge 3, m \ge 2$) and the unconditional kernel refutations `not_wedge_heatKernel_comparable_printed_duplicate_{two,three,four}` (`AppendixGeometry.lean`, `Appendix.lean`).
  - **Repair**: `wedgeBoundRHS` pairs `wedgeFace1` and `wedgeFace2`, verified conditionally for all $d \ge 3, m \ge 2$ (`wedge_heatKernel_comparable_of_conjecture`) and unconditionally for $m = 2, 3, 4$ (`wedge_heatKernel_comparable_{two,three,four}`).

- **Missing square in proof inequality (`main.tex:1794`, `arXiv:2401.03957v1`)**:
  Line 1794 prints $ab + 1 \le \max(1, 1/\tau)(a + \tau)(b + \tau)$ for $a, b, \tau > 0$, omitting the square on $1/\tau$ (at $a = b = \tau = 1/4 > 0$, $\frac{1}{4}\cdot\frac{1}{4} + 1 = \frac{17}{16} > 1 = \max(1, 4)(\frac{1}{4}+\frac{1}{4})(\frac{1}{4}+\frac{1}{4})$).
  - **Refutation**: `Papers.arxiv_2401_03957.not_mul_add_one_le_max_inv_mul_add_tau` (`AppendixGeometry.lean`) at $a = b = \tau = 1/4$.
  - **Repair**: The sharp factor $\max(1, 1/\tau^2)$ establishes the denominator comparability bound unconditionally in `dihedralChamber_uuu` (`AppendixGeometry.lean`).

---

### 5. Literature Discrepancy Explicitly Noted in Section 3 (`main.tex:373–377`)

- **Half-space Saloff-Coste formula (Eq. 3.4, `main.tex:373–377`, `arXiv:2401.03957v1`)**:
  As observed by the author in Section 3, the half-space formula from `[SC, Section 5]` (Eq. 3.4) is incompatible with Eq. (3.3) (`Proposition 1.1` for $k = 1, \eta = \mathrm{det}$). Formalized unconditionally for every $d \ge 1$ in `Papers.arxiv_2401_03957.not_isUniformlyComparableOn_orthogonalHalfSpace_saloffCoste` (`Orthogonal.lean`).

---

### 6. Minor Typographical Notes (No Mathematical Effect on Theorems)

- `main.tex:792–793`: writes lowercase $y, x$ in place of $X, Y$.
- `main.tex:1714`: writes $C_+^{}(m)$ instead of $C_+^{(m)}$.
- `main.tex:1827`: writes "$x_2$-axis" in the odd-$m$ sLd discussion where the symmetry direction is $\vec{v}_{2,m} = (1, 0)$ along the $x_1$-axis.
