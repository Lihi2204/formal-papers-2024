# Focal Curves of Closed Toroidal Curves

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of C. L. Dinkova, R. P. Encheva, and A. A. Ali, *"Focal Curves of Closed Toroidal Curves"* (`arXiv:2410.13476v2`).

## Formalization Notes

The following three typographical discrepancies and one regularity hypothesis clarification appear in the compiled LaTeX source (`statiqSozopol1.tex`) of C. L. Dinkova, R. P. Encheva, and A. A. Ali, *"Focal Curves of Closed Toroidal Curves"* (`arXiv:2410.13476v2`). For each typographical discrepancy, the paper's surrounding proof derivation uses the mathematically intended formula, while the displayed equation statement contains a typographical omission or extra power.

### 1. Theorem IV.1, Eq. (8) (`statiqSozopol1.tex`, lines 240–242)

- **Printed statement (`arXiv:2410.13476v2`)**:
  $$T = \frac{\dot{s} + \dot{f}\vec{e}_3}{\sqrt{\dot{s}^2 + \dot{f}^2}}$$
  where $\dot{s} = \|\dot{\alpha}(t)\|$ is the scalar speed of the plane base curve $\alpha(t)$.
- **Note**: The first term in the numerator is printed as the scalar speed $\dot{s}$ (which is also incompatible in type with $\dot{f}\vec{e}_3 \in \mathbb{E}^3$) rather than the velocity vector $\dot{\alpha}(t)$ used in the proof immediately below (`statiqSozopol1.tex`, line 256: $\dot{\gamma} = \dot{\alpha} + \dot{f}\vec{e}_3$).
- **Counterexample**: [`Papers.arxiv_2410_13476.erratum_eq_T_counterexample`](Papers/arxiv_2410_13476/CylindricalFrenet.lean) evaluates the literal expression $(\dot{s}(0)\vec{e}_1 + \dot{f}(0)\vec{e}_3) / \sqrt{\dot{s}(0)^2 + \dot{f}(0)^2}$ on the regular circle $\alpha(t) = (2\cos t, 2\sin t)$ with $f(t) = t$ at $t = 0$ (where $\dot{\alpha}(0) = (0, 2)$ and $\dot{s}(0) = 2$) and proves it differs from $T_\gamma(0)$.
- **Formalized statement**: [`Papers.arxiv_2410_13476.curveTangent_cylindricalCurve`](Papers/arxiv_2410_13476/CylindricalFrenet.lean) proves
  $$T_\gamma(t) = \frac{\dot{\alpha}(t) + \dot{f}(t)\vec{e}_3}{\sqrt{\|\dot{\alpha}(t)\|^2 + \dot{f}(t)^2}}.$$

### 2. Theorem IV.1, Eq. (10) (`statiqSozopol1.tex`, lines 249–252)

- **Printed statement (`arXiv:2410.13476v2`)**:
  $$B = \frac{-J(\ddot{f}\dot{\alpha} - \dot{f}\ddot{\alpha}) + \dot{s}^6 K^2 \vec{e}_3}{\sqrt{\dot{s}^6 K^2 + \|\ddot{f}\dot{\alpha} - \dot{f}\ddot{\alpha}\|^2}}.$$
- **Note**: The coefficient of $\vec{e}_3$ in the numerator is printed squared as $\dot{s}^6 K^2$, whereas the cross-product calculation in the proof (`statiqSozopol1.tex`, lines 263 and 269: $\dot{\gamma} \times \ddot{\gamma} = \dot{s}^3 K \vec{e}_3 - J(\ddot{f}\dot{\alpha} - \dot{f}\ddot{\alpha})$) has $\dot{s}^3 K \vec{e}_3$ (preserving the sign of $K$ and ensuring $\|B\| = 1$).
- **Counterexample**: [`Papers.arxiv_2410_13476.erratum_eq_B_counterexample`](Papers/arxiv_2410_13476/CylindricalFrenet.lean) evaluates the literal printed formula on $\alpha(t) = (2\cos t, 2\sin t)$ with $f(t) = t$ at $t = 0$ (where $\dot{s}(0)^3 K(0) = 4$ while $\dot{s}(0)^6 K(0)^2 = 16$) and proves that the printed vector both disagrees with $B_\gamma(0)$ and fails to have unit norm.
- **Formalized statement**: [`Papers.arxiv_2410_13476.curveBinormal_cylindricalCurve`](Papers/arxiv_2410_13476/CylindricalFrenet.lean) proves
  $$B_\gamma(t) = \frac{-J(\ddot{f}(t)\dot{\alpha}(t) - \dot{f}(t)\ddot{\alpha}(t)) + \dot{s}(t)^3 K(t)\vec{e}_3}{\sqrt{\dot{s}(t)^6 K(t)^2 + \|\ddot{f}(t)\dot{\alpha}(t) - \dot{f}(t)\ddot{\alpha}(t)\|^2}}.$$

### 3. Theorem IV.2, Eq. (11) (`statiqSozopol1.tex`, lines 275–278)

- **Printed statement (`arXiv:2410.13476v2`)**:
  $$c_1(t) = \frac{\sqrt{\dot{s}^2 + \dot{f}^2}}{\sqrt{\dot{s}^6 K^2 + \|\ddot{f}\dot{\alpha} - \dot{f}\ddot{\alpha}\|^2}}.$$
- **Note**: In taking the reciprocal $c_1(t) = \varkappa_\gamma(t)^{-1}$ of Eq. (6) (`statiqSozopol1.tex`, lines 219–224), the exponent $3$ on $\sqrt{\dot{s}^2 + \dot{f}^2}$ in the numerator was omitted.
- **Counterexample**: [`Papers.arxiv_2410_13476.erratum_eq_c1_counterexample`](Papers/arxiv_2410_13476/FocalCurves.lean) evaluates the literal printed quotient on $\alpha(t) = (2\cos t, 2\sin t)$ with $f(t) = t$ at $t = 0$ (giving $\sqrt{5}/\sqrt{20} = 1/2$, whereas $c_1(0) = (\sqrt{5})^3/\sqrt{20} = 5/2$) and proves they are unequal.
- **Formalized statement**: [`Papers.arxiv_2410_13476.focalCurvatureOne_cylindricalCurve`](Papers/arxiv_2410_13476/FocalCurves.lean) proves
  $$c_1(t) = \frac{(\sqrt{\dot{s}(t)^2 + \dot{f}(t)^2})^3}{\sqrt{\dot{s}(t)^6 K(t)^2 + \|\ddot{f}(t)\dot{\alpha}(t) - \dot{f}(t)\ddot{\alpha}(t)\|^2}}.$$

### 4. Theorem IV.2, Eq. (12) — Regularity Hypothesis (`statiqSozopol1.tex`, lines 272–286)

- **Note**: Theorem IV.2 states $f(t) \in C^2$, whereas Eq. (12) for $c_2(t)$ explicitly involves the third derivative $\dddot{f}(t)$ (which is also needed when differentiating $c_1(t)$ and substituting $\tau(t)$ from Eq. (7)). Accordingly, [`Papers.arxiv_2410_13476.focalCurvatureTwo_cylindricalCurve`](Papers/arxiv_2410_13476/FocalCurves.lean) assumes `ContDiffAt ℝ 3 f t` (matching the $C^3$ hypothesis on $f$ stated in Theorems III.1 and IV.3).

## Source & Attribution

- **Title**: *Focal Curves of Closed Toroidal Curves*
- **Author(s)**: C. L. Dinkova, R. P. Encheva, A. A. Ali
- **Copyright**: Copyright © 2024 C. L. Dinkova, R. P. Encheva, A. A. Ali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.13476 (`arXiv:2410.13476v2`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, and concrete curve families in `arXiv:2410.13476v2` (Sections 1–5.5), including the Frenet–Serret frame, curvature, torsion, focal curvatures, focal curves, and generalized focal curves of cylindrical curves $\gamma(t) = \alpha(t) + f(t)\vec{e}_3$, closed toroidal curves obtained by intersecting a torus of revolution with right generalized cylinders, the toroidal helix, and closed toroidal epicycloids and hypocycloids (cardioid, nephroid, deltoid, and astroid cases).

All declarations reside in `namespace Papers.arxiv_2410_13476` and are proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three minor typographical discrepancies in `arXiv:2410.13476v2` (Eqs. (8), (10), and (11)) are amended in the main theorems and accompanied by formal counterexample proofs, and the $C^3$ regularity requirement for Eq. (12) is documented in `## Formalization Notes`.

## Module Map

| Paper Section | Source Reference (`statiqSozopol1.tex`) | Lean Module | Main Declarations |
|---|---|---|---|
| Root Export | Entire paper | [`Papers/arxiv_2410_13476.lean`](Papers/arxiv_2410_13476/) | Re-exports all submodules below |
| Sections 1–3 | Preliminaries & Theorem III.1, Eqs. (1)–(7) | [`Defs.lean`](Papers/arxiv_2410_13476/Defs.lean), [`CylindricalFrenet.lean`](Papers/arxiv_2410_13476/CylindricalFrenet.lean) | `embedPlane`, `projPlane`, `e3`, `cylindricalCurve`, `focalCurvatureOne`, `focalCurvatureTwo`, `focalCurve`, `generalizedFocalCurve`, `focalElevation`, `frenetCurvature_cylindricalCurve`, `frenetTorsion_cylindricalCurve` |
| Section 4 | Theorems IV.1–IV.3, Eqs. (8)–(14) | [`CylindricalFrenet.lean`](Papers/arxiv_2410_13476/CylindricalFrenet.lean), [`FocalCurves.lean`](Papers/arxiv_2410_13476/FocalCurves.lean) | `curveTangent_cylindricalCurve`, `principalNormal_cylindricalCurve`, `curveBinormal_cylindricalCurve`, `focalCurvatureOne_cylindricalCurve`, `focalCurvatureTwo_cylindricalCurve`, `generalizedFocalCurve_cylindricalCurve`, `focalElevation_cylindricalCurve`, `erratum_eq_T_counterexample`, `erratum_eq_B_counterexample`, `erratum_eq_c1_counterexample` |
| Sections 5.1–5.2 | Proposition V.1, Theorem V.2, Eq. (15), Toroidal Helix (`lines 314–364`) | [`ToroidalCurves.lean`](Papers/arxiv_2410_13476/ToroidalCurves.lean) | `torusParam`, `onTorus`, `onTorus_torusParam`, `toroidalElevation`, `contDiffAt_toroidalElevation`, `contDiffAt_toroidalCurve_pos`, `contDiffAt_toroidalCurve_neg`, `toroidalHelix`, `toroidalHelixProj`, `onTorus_toroidalHelix`, `generalizedFocalCurve_toroidalHelixProj_zero`, `generalizedFocalCurve_toroidalHelixProj_one`, `focalElevation_toroidalHelixProj` |
| Sections 5.3–5.5 | Toroidal Epicycloids & Hypocycloids (`lines 366–485`) | [`Cycloids.lean`](Papers/arxiv_2410_13476/Cycloids.lean) | `epicycloid`, `epicycloid_in_torus_annulus`, `toroidalCardioid`, `toroidalNephroid`, `hypocycloid`, `hypocycloid_in_torus_annulus`, `toroidalDeltoid`, `toroidalAstroid` and their parameter specialization identities |
