# Differential Geometry of Curves in Dual Space (`arXiv:2411.19494v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rafael López, *Differential geometry of curves in dual space* (`arXiv:2411.19494v1`).

## Formalization Notes

The notes below record minor typographical discrepancies observed in the compiled LaTeX source `curves-dual-space.tex` of Rafael López, *Differential geometry of curves in dual space* (`arXiv:2411.19494v1`, https://arxiv.org/abs/2411.19494), together with the amended formulations and compiling Lean 4 counterexample witnesses in `namespace Papers.arxiv_2411_19494` (proved under standard Lean axioms).

---

### 1. Section 1, Line 131 — Bilinear Inner Product Display

- **Source location**: Section 1, unnumbered display on line 131 of `curves-dual-space.tex` (`arXiv:2411.19494v1`).
- **Statement note**: Line 130 defines the metric on $\mathbb{D}^3$ by extending the Euclidean inner product $\langle -,- \rangle$ of $\mathbb{R}^3$ $\mathbb{D}$-bilinearly, and line 174 uses $\langle \gamma'(t), \gamma'(t) \rangle = \langle \alpha'(t), \alpha'(t) \rangle + 2\varepsilon \langle \alpha'(t), \beta'(t) \rangle$. In the intermediate display on line 131, the real part of $\langle a_1 + \varepsilon b_1, a_2 + \varepsilon b_2 \rangle$ is printed as $\langle a_1, b_1 \rangle$ rather than $\langle a_1, a_2 \rangle$:
  $$\langle a_1 + \varepsilon b_1, a_2 + \varepsilon b_2 \rangle = \langle a_1, b_1 \rangle + \varepsilon(\langle a_1, b_2 \rangle + \langle b_1, a_2 \rangle).$$
- **Formalization & counterexample**: `dualInner` (`DualSpace.lean`) implements the $\mathbb{D}$-bilinear extension $\langle a_1, a_2 \rangle + \varepsilon(\langle a_1, b_2 \rangle + \langle b_1, a_2 \rangle)$. For $a_1 = a_2 = (1, 0, 0) \in \mathbb{R}^3$ and $b_1 = b_2 = 0$, the bilinear inner product has real part $1$ while $\langle a_1, b_1 \rangle = 0$; this is witnessed by `errata_sec1_bilinear_display_counterexample` (`PlanarExistence.lean`).

---

### 2. Section 4, Lines 419 and 447 — Theorem 4.1 Codomain Notation and Quadrature Sign

- **Source location**: Section 4, Theorem 4.1 (line 419) and the quadrature display immediately following `\end{proof}` of Theorem 4.1 (line 447, right after Eq. (4.4) on line 442) in `curves-dual-space.tex` (`arXiv:2411.19494v1`).
- **Statement note**:
  1. On line 419, the theorem statement writes "If $k_0\colon I\to\mathbb{R}$ is a smooth function with $\mathrm{Re}(k_0)>0$, then there exist a curve $\gamma\colon I\to\mathbb{D}^2$ whose curvature is $k_0(s)$", whereas lines 399 and 423 decompose $k_0(s) = k_1(s) + \varepsilon k_2(s)$ as a dual-valued function $k_0 : I \to \mathbb{D}$ (matching the section's setup $k_0, \tau_0 : I \to \mathbb{D}$ on line 399).
  2. In the proof of Theorem 4.1, Eq. (4.4) on line 442 derives
     $$\beta'(s) = \left(\int_{s_0}^s k_2(u)\,\mathrm{d}u\right)(-\sin\theta(s), \cos\theta(s)).$$
     The display on line 447 (immediately following `\end{proof}` of Theorem 4.1) integrates this identity with an extra leading minus sign,
     $$\beta(s) = -\int_{s_0}^s \left(\int_{s_0}^u k_2(w)\,\mathrm{d}w\right)(-\sin\theta(u), \cos\theta(u))\,\mathrm{d}u,$$
     which negates $\beta'(s)$ and yields dual curvature $k_1(s) - \varepsilon k_2(s)$ instead of $k_1(s) + \varepsilon k_2(s)$ whenever $k_2 \neq 0$.
- **Formalization & counterexample**: `exists_planar_dualCurve_of_dualCurvature` (`PlanarExistence.lean`) takes `k₀ : ℝ → DualNumber ℝ` with `0 < (k₀ s).fst`, and `planarDualCurve` integrates Eq. (4.4) without the extraneous minus sign. The sign flip for $k_1 = 1$, $k_2 = 1$, $s_0 = 0$ (giving dual curvature $1 - \varepsilon \neq 1 + \varepsilon$ on an arc-length planar dual curve) is witnessed by `errata_sec4_negated_planarDualCurve_counterexample` (`PlanarExistence.lean`).

---

### 3. Section 4, Lines 456–461 — Example 7 Integration Term and $a = 0$ Specialization

- **Source location**: Section 4, Example 7 (`curves-dual-space.tex`, lines 450–462, `arXiv:2411.19494v1`).
- **Statement note**: For $k_0(s) = 1/r + 2\varepsilon s$ ($r > 0$), $\theta(s) = s/r$, and $\alpha(s) = r(\sin(s/r), -\cos(s/r))$, we have $\alpha'(s) = (\cos(s/r), \sin(s/r))$ and $N_\alpha(s) = (-\sin(s/r), \cos(s/r))$. Integrating Eq. (4.4), $\beta'(s) = (s^2 + a)N_\alpha(s)$, yields
  $$\beta(s) = r(s^2 - 2r^2 + a)\bigl(\cos(s/r), \sin(s/r)\bigr) + 2r^2\bigl(-s\sin(s/r), s\cos(s/r)\bigr) = r(s^2 - 2r^2 + a)\alpha'(s) - 2rs\alpha(s).$$
  Line 456 prints $(r - s)\sin(s/r)$ instead of $-s\sin(s/r)$, adding the extraneous term $2r^3(\sin(s/r), 0)$ (and line 457 additionally writes $+2r^2$ instead of $-2r^2$ in the $\alpha'(s)$ coefficient). Adding $2r^3(\sin(s/r), 0)$ gives $\langle \alpha'(0), \beta_{\mathrm{print}}'(0) \rangle = 2r^2 \neq 0$, so the printed curve is not parametrized by dual arc length. In addition, the arc-length Euclidean curvature formula $\kappa_\beta(\sigma) = (\sqrt[3]{9}\, r\, \sigma^{2/3})^{-1}$ on line 461 corresponds to the $a = 0$ branch ($\sigma = s^3/3$), whereas for general $a \in \mathbb{R}$ the Euclidean curvature of $\beta(s)$ is $(r\lvert s^2 + a \rvert)^{-1}$ whenever $s^2 + a \neq 0$.
- **Formalization & counterexample**: `example7Curve` (`PlanarExamples.lean`) formalizes the exact antiderivative satisfying $\beta'(s) = (s^2 + a)N_\alpha(s)$, proves its moving-frame form `dualPartCurve_example7Curve_eq_movingFrame` and general-$a$ curvature `frenetCurvature_dualPartCurve_example7Curve`, and establishes unit speed and curvature $(\sqrt[3]{9}\, r\, \sigma^{2/3})^{-1}$ for the $a = 0$ arc-length reparametrization `example7BetaArcLength` (`norm_deriv_and_frenetCurvature_example7BetaArcLength`). Failure of arc-length orthogonality for `example7PrintedBeta` for every $r > 0$ and $a \in \mathbb{R}$ is witnessed by `errata_example7_printed_not_arcLength` (`PlanarExamples.lean`).

---

### 4. Section 4, Lines 469–473 — Example 8 Integration Direction and Dual-Part Curvature

- **Source location**: Section 4, Example 8 (`curves-dual-space.tex`, lines 464–474, `arXiv:2411.19494v1`).
- **Statement note**: For $k_0(s) = \frac{1}{s} + \frac{1}{s^2}\varepsilon$ on $I = (0, \infty)$ with $\theta(s) = \log s$, the real part $\alpha(s) = \frac{s}{2}\sin(\log s)(1, 1) + \frac{s}{2}\cos(\log s)(1, -1)$ has unit velocity $\alpha'(s) = (\cos\log s, \sin\log s)$ and principal normal $N_\alpha(s) = J(\alpha'(s)) = (-\sin\log s, \cos\log s)$, and Eq. (4.4) requires $\beta'(s) = (-1/s + a)N_\alpha(s)$. Since $\frac{\mathrm{d}}{\mathrm{d}s} J(\alpha(s)) = J(\alpha'(s)) = N_\alpha(s)$, integrating $a N_\alpha(s)$ adds $a J(\alpha(s)) = \frac{as}{2}(\cos\log s - \sin\log s, \cos\log s + \sin\log s)$; however, lines 469–470 subtract $a\alpha(s)$ instead, yielding $\beta_{\mathrm{print}}'(s) = -\frac{1}{s}N_\alpha(s) - a\alpha'(s)$ with $\langle \alpha'(s), \beta_{\mathrm{print}}'(s) \rangle = -a \neq 0$ for $a \neq 0$. Furthermore, for the repaired curve satisfying $\beta'(s) = (a - 1/s)N_\alpha(s)$, the positive Euclidean Frenet curvature of $\beta$ is $\lvert 1 - a s \rvert^{-1}$ (for $a s \neq 1$) rather than $(1 + a s)^{-1}$ on line 473.
- **Formalization & counterexamples**: `example8Curve` (`PlanarExamples.lean`) adds $a J(\alpha(s))$ so that `isArcLengthDualCurveOn_example8Curve` and `dualCurvature_example8Curve` hold on $(0, \infty)$, and `frenetCurvature_dualPartCurve_example8Curve` establishes $\kappa_\beta(s) = \lvert 1 - a s \rvert^{-1}$ for $a s \neq 1$. Non-orthogonality $\langle \alpha'(s), \beta_{\mathrm{print}}'(s) \rangle = -a$ and failure of `IsArcLengthDualCurveOn` for `example8PrintedBeta` whenever $a \neq 0$ are witnessed by `errata_example8_printed_not_arcLength`, and the curvature discrepancy at $a = 1, s = 2$ ($\lvert 1 - 1\cdot 2\rvert^{-1} = 1 \neq (1 + 1\cdot 2)^{-1} = 1/3$) is witnessed by `errata_example8_curvature_counterexample` (`PlanarExamples.lean`).

---

### 5. Section 5, Line 542 and Line 578 — Intermediate Display Typos in Examples 9 and 10

- **Source location**: Section 5, Example 9 (line 542) and Example 10 (line 578) of `curves-dual-space.tex` (`arXiv:2411.19494v1`).
- **Statement note**:
  1. In Example 9 ($\kappa(s) = 1$, $\tau(s) = \varepsilon s$ over $\alpha(s) = (\cos s, \sin s, 0)$), substituting $\kappa_\alpha = 1$, $\tau_\alpha = 0$, $k_2 = 0$, $\tau_2(s) = s$ into Eq. (4.8) gives $y'' + y = s$, which the paper solves on line 551 as $y(s) = s + c_2\cos s + c_3\sin s$. The intermediate display on line 542 duplicates $+ y$ as $s = y'' + y + y$.
  2. In Example 10, line 578 writes $N_\alpha(s) = -(\cos s, -\sin s, 0)$ in prose for the principal normal of $\alpha(s) = (\cos s, \sin s, 0)$, whereas the integrated curve Eq. (5.2) on lines 580–585 uses the true principal normal $N_\alpha(s) = -(\cos s, \sin s, 0)$.
- **Formalization & counterexamples**: `example9Curve` and `example10Curve` (`ZeroTorsion.lean`) formalize the curves on lines 555 and 580–585 and verify their dual curvatures and torsions. The two intermediate display discrepancies are witnessed by `errata_example9_ode_display_counterexample` and `errata_example10_principalNormal_counterexample` (`ZeroTorsion.lean`).

## Source & Attribution

- **Title**: *Differential geometry of curves in dual space*
- **Author(s)**: Rafael López
- **Copyright**: Copyright © 2024 Rafael López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19494 (`arXiv:2411.19494`, version `arXiv:2411.19494v1`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, proposition, theorem, corollary, remark, and numbered example in Sections 1–6 of `arXiv:2411.19494v1` (`curves-dual-space.tex`, up to `\end{document}` on line 771) is formalized inside `namespace Papers.arxiv_2411_19494` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero open-conjecture or preprint hypotheses.

- **Canonical carriers**: $n$-dimensional dual space $\mathbb{D}^n$ is modeled on Mathlib's `DualNumber ℝ` (`DualSpace n := Fin n → ℝ[ε]`) and `EuclideanSpace ℝ (Fin n)`. Open-interval geometry is imported from `PaperLib.Analysis.Real.OpenInterval`, planar quarter-turn geometry is imported from `PaperLib.Geometry.Euclidean.PlanarCurve`, classical Euclidean Frenet–Serret apparatus, circular helices, affine planarity, and proper rigid-motion uniqueness in $\mathbb{R}^3$ are imported from `PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem`, and global nonautonomous linear ODE existence/uniqueness is imported from `PaperLib.Analysis.ODE.NonautonomousFlow`.
- **Non-theorem boundaries**: Section 7 ("Conclusions and outlook") contains qualitative summary remarks without formalizable mathematical claims, and Figures 1–3 (`fig1.pdf`, `fig21.pdf`–`fig22.pdf`, `fig31.pdf`–`fig33.pdf`) are numerical curve plots illustrating the explicit parametrized curves formalized analytically in Sections 3, 5, and 6.
- **Source discrepancies**: Minor typographical formula discrepancies in `arXiv:2411.19494v1` (such as sign/integration typos in printed quadrature formulas) are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

| Module | Source Coverage (`curves-dual-space.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2411_19494/DualSpace.lean` | Sections 1–2 (lines 123–230) | `DualSpace`, `dualInner`, `dualNorm`, `studyLineVec`, `openInterval_exists_contDiff_diffeo_univ`, `IsArcLengthDualCurveOn`, Proposition 2.1 (`exists_arcLength_reparam`), Examples 1–2, Definition 1 (`IsNormalizedDualCurveOn`), Proposition 2.2 (`deriv_deriv_eq_zero_iff_eq_dualLine`) |
| `Papers/arxiv_2411_19494/FrenetFrame.lean` | Section 2 (lines 231–255) | Definitions 2–3 (`dualCurvature`, `dualNormal`, `dualBinormal`, `dualTorsion`), dual Frenet frame orthonormality, dual Frenet–Serret equations (`dual_frenet_equations`, Eq. (2.3)) |
| `Papers/arxiv_2411_19494/FrenetComponents.lean` | Section 2 (lines 256–290) | Proposition 2.3 and Eq. (2.4) (`prop23_frenet_formulas`), Corollary 2.3.1 (`cor_normalized_frenet_formulas`) |
| `Papers/arxiv_2411_19494/FrenetReductions.lean` | Sections 2 & 4 (lines 292–335, 490–517) | Examples 3–5 (`example3Curve`, `tangentDualCurve`, `helixAlpha`), Remark 1 (`dilateDualCurve`), proper dual rigid motions (`dualRigidMotion`), normal-plane ODE reduction (`dualInvariants_of_normal_binormal_ode`, Eqs. (4.7)–(4.8)) |
| `Papers/arxiv_2411_19494/PlanarCurves.lean` | Section 3 (lines 338–391) | Planar quarter-turn `EuclideanGeometry.rot90` lemmas, model curve `planarSpiralDualCurve` (Eqs. (3.1)–(3.2)), Theorem 3.1 (`planar_const_dualCurvature_classification`), log-aesthetic curvature (`frenetCurvature_planarSpiralBeta_reparam`, Eq. (3.3)), Remark 2 (`planar_const_dualCurvature_not_congruent`) |
| `Papers/arxiv_2411_19494/PlanarExistence.lean` | Section 4 (lines 394–448) | Example 6 (`example6Curve`), planar quadrature (`planarAngle`, `planarRealCurve`, `planarDualCurve`, `planarDualSpaceCurve`), Theorem 4.1 (`exists_planar_dualCurve_of_dualCurvature`) |
| `Papers/arxiv_2411_19494/PlanarExamples.lean` | Section 4 (lines 450–475) | Example 7 (`example7Curve`, `frenetCurvature_dualPartCurve_example7Curve`, `example7BetaArcLength`, `norm_deriv_and_frenetCurvature_example7BetaArcLength`), Example 8 (`example8Curve`, `frenetCurvature_dualPartCurve_example8Curve`) |
| `Papers/arxiv_2411_19494/SpatialExistence.lean` | Section 4 (lines 476–520) | Open-interval linear ODE solver (`exists_linear_ode_on_openInterval`), space-curve Frenet existence/uniqueness (`exists_unitSpeed_spaceCurve_of_frenet`, `exists_rigidMotion_spaceCurve_of_frenet_eq`), Theorem 4.2 (`exists_dualCurve_of_dualCurvature_dualTorsion`) |
| `Papers/arxiv_2411_19494/ZeroTorsion.lean` | Section 5 (lines 523–595) | Example 9 (`example9Curve`), Theorem 5.1 (`zero_dualTorsion_characterization`, `zero_dualTorsion_iff`), Example 10 (`example10Curve`, `planar_dualPartCurve_example10Curve_of_zero`, `not_planar_dualPartCurve_example10Curve`) |
| `Papers/arxiv_2411_19494/ConstantInvariants.lean` | Section 6 (lines 601–678) | Helix parameter inversion (`helixRadiusOfCurvTorsion`, `helixPitchOfCurvTorsion`, Eq. (6.1)), model family `constInvariantsDualCurve`, Theorem 6.1 (`const_dualCurvature_dualTorsion_classification`), Corollary 6.1.1 (`const_real_dualCurvature_pure_dualTorsion_classification`), Corollary 6.1.2 (`const_real_dualCurvature_real_dualTorsion_classification`, `planar_constInvariantsDualBeta_of_real_invariants`) |
| `Papers/arxiv_2411_19494.lean` | Umbrella export | Re-exports all ten modules above |

## Verification

To build and verify this formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2411_19494
lake exe axioms --module Papers.arxiv_2411_19494
```
