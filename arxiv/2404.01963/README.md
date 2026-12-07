# Triharmonic Curves in the 3-Dimensional Sol Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stefano Montaldo and Andrea Ratto, *Triharmonic curves in the 3-dimensional Sol space* (`arXiv:2404.01963v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2404.01963v1`), together with formal Lean 4 counterexamples on `TauCeti.Sol` and amended results.

### 1. Group Multiplication Exponential Signs in Section 2

- **Source location**: `main.tex:167` (`arXiv:2404.01963v1`), Section 2, unnumbered display.
- **Note**: The group operation on $\mathrm{Sol} = (\mathbb{R}^3, e^{2z}\,dx^2 + e^{-2z}\,dy^2 + dz^2)$ is written as
  $$(x, y, z) \cdot (x', y', z') = (e^z x' + x,\, e^{-z} y' + y,\, z' + z).$$
  With these signs in the horizontal exponential factors, left multiplication by $(0, 0, c)$ sends $(x', y', z') \mapsto (e^c x', e^{-c} y', z' + c)$ and scales $e^{2z}\,dx^2$ by $e^{4c}$ rather than leaving the metric invariant. Eq. (2.1) (`main.tex:174`) uses the actual left-translation isometry $(x, y, z) \mapsto (e^{-c} x, e^c y, z + c)$ corresponding to $(x, y, z) \cdot (x', y', z') = (e^{-z} x' + x,\, e^z y' + y,\, z' + z)$.
- **Formal counterexample**: `Papers.arxiv_2404_01963.switchedLeftMul` and `Papers.arxiv_2404_01963.not_inner_mfderiv_switchedLeftMul` (`Papers/arxiv_2404_01963/SolIsometries.lean`), proving that the differential of left multiplication by $(0, 0, 1)$ under `switchedLeftMul` does not preserve the Riemannian inner product of `Sol` at the identity along the unit first-coordinate tangent vector.
- **Formalized statement**: `Papers.arxiv_2404_01963.zDilatIsom` (`Papers/arxiv_2404_01963/SolIsometries.lean`), defined via `TauCeti.Sol.toIsom (mk 0 0 c)`, acts as $(x, y, z) \mapsto (e^{-c} x, e^c y, z + c)$ and is a Riemannian isometry of `Sol`.

### 2. Orientation Sign Lock in Section 4 and Refutation of Theorem 3.2

- **Source location**: `main.tex:279` (Section 2, Eq. (2.11), lines 279–281, and Proposition 2.1, Eqs. (2.12)–(2.14)), `main.tex:318` (Section 3, Theorem 3.2, line 318, and Eq. (3.1), line 321), and Section 4 (`main.tex:370`, Eq. (4.3), lines 370–373; Eqs. (4.6)–(4.7), lines 412–420; line 470; Eq. (4.14), lines 479–489; lines 496–499).
- **Note**: Under the paper's Riemann curvature convention $R(X, Y, Z, W) = \langle R(X, Y)W, Z \rangle$ (used throughout Eqs. (2.4)–(2.5) and (4.2)), Eq. (2.11),
  $$\tau_3(\gamma) = \nabla_T^5 T + R(\nabla_T^3 T, T) T - R(\nabla_T^2 T, \nabla_T T) T = 0,$$
  and Proposition 2.1 (Eqs. (2.12)–(2.14)) are already consistent with each other. However, in Section 4, for the exponential helix family (4.14), the Frenet orientation $B = T \times N$ locks $B_3 T_3 = -\sigma_x \sigma_y a$ (always opposite in sign to $b = \sigma_x \sigma_y (1 - c_1^2)$), whereas Section 4 omitted this orientation lock when treating $B_3 = \pm\sqrt{1 - c_1^2}$ independently of the signs of $T_3$ and $b$. Substituting the true product $B_3 T_3$ into Eq. (4.3) yields
  $$\mathrm{triharmonicEqN}(\gamma)(s) = 2 a c_1^2 (1 - c_1^2) > 0$$
  for all four sign branches $(\sigma_x, \sigma_y) \in \{-1, 1\}^2$ and all $c_1 \in (-1, 1) \setminus \{0\}$. In particular, neither Eq. (3.1) ($b = 1/2$) nor the $b = -1/2$ parametrization in Section 4 (lines 496–499) satisfies Eq. (2.11): both satisfy $\tau_3(\gamma_\pm)(s) = \frac{1}{4} N(s) \neq 0$, and no proper triharmonic Frenet helix exists in $\mathrm{Sol}$ under Eq. (2.11). Conversely, reversing the sign of only the $T$-orthogonal (normal-plane) projection $(\nabla_T^2 T)^\perp = \nabla_T^2 T - \langle \nabla_T^2 T, T \rangle T$ (`D2TPerp`, equal to $\kappa' N + \kappa \tau B$ along a Frenet curve) in the second curvature term—replacing $\tau_3(\gamma)$ with $\tau_3(\gamma) + 2 R((\nabla_T^2 T)^\perp, \nabla_T T) T$, while leaving the tangential part $-R(\langle \nabla_T^2 T, T \rangle T, \nabla_T T) T$ unchanged—flips $-2 a b B_3 T_3$ to $+2 a b B_3 T_3$ in Eq. (4.3), reducing the condition to $2 a c_1^2 (1 - c_1^2)(2 c_1^2 - 1) = 0 \iff c_1 = \pm 1/\sqrt{2} \iff (a, b) = (1/2, \pm 1/2)$.
- **Formal counterexamples**:
  - `Papers.arxiv_2404_01963.triharmonicEqN_expHelix_pos` and `Papers.arxiv_2404_01963.not_isProperTriharmonicHelix` (`Papers/arxiv_2404_01963/HelixClassification.lean`), proving that no Frenet helix in `Sol` satisfies `IsProperTriharmonicCurve` under Eq. (2.11).
  - `Papers.arxiv_2404_01963.curveTritension_canonicalHelixPlus_eq`, `Papers.arxiv_2404_01963.curveTritension_canonicalHelixMinus_eq`, `Papers.arxiv_2404_01963.not_isProperTriharmonicCurve_canonicalHelixPlus`, and `Papers.arxiv_2404_01963.not_isProperTriharmonicCurve_canonicalHelixMinus` (`Papers/arxiv_2404_01963/CanonicalHelices.lean`), proving $\tau_3(\gamma_\pm)(s) = \frac{1}{4}N(s) \neq 0$ for both canonical helices.
- **Formalized statement**: `Papers.arxiv_2404_01963.curveTritensionWithFlippedCurvatureSignWithin`, `Papers.arxiv_2404_01963.exists_isProperTriharmonicHelixWithFlippedCurvatureSign_iff`, `Papers.arxiv_2404_01963.exists_isom_eq_canonicalHelixPlus_of_flipped`, and `Papers.arxiv_2404_01963.exists_isom_eq_canonicalHelixMinus_of_flipped` (`Papers/arxiv_2404_01963/CanonicalHelices.lean`), proving that under the normal-projected sign-flipped operator, proper triharmonic Frenet helices exist in `Sol` if and only if $a = 1/2$ and $b = \pm 1/2$, realized up to isometries of `Sol` by `canonicalHelixPlus` ($b = 1/2$) and `canonicalHelixMinus` ($b = -1/2$).

### 3. Exponent Sign in the Third Killing Field $\mathcal{V}_3$ in Eq. (5.1)

- **Source location**: `main.tex:514` (`arXiv:2404.01963v1`), Section 5, Eq. (5.1).
- **Note**: Eq. (5.1) writes the third basis Killing vector field on $\mathrm{Sol}$ as
  $$\mathcal{V}_3 = -x e^z E_1 + y e^z E_2 + E_3 = -x\partial_x + y e^{2z}\partial_y + \partial_z,$$
  with $+z$ instead of $-z$ in the exponent multiplying $E_2$. That vector field does not preserve the metric $e^{2z}\,dx^2 + e^{-2z}\,dy^2 + dz^2$. Line 535 in the proof of Proposition 5.2(ii) uses the true Killing field $\mathcal{V}_3 = -x e^z E_1 + y e^{-z} E_2 + E_3 = -x\partial_x + y\partial_y + \partial_z$ (which has norm squared $x^2 e^{2z} + y^2 e^{-2z} + 1$).
- **Formal counterexample**: `Papers.arxiv_2404_01963.killingV3Erratum` and `Papers.arxiv_2404_01963.not_isKillingField_killingV3Erratum` (`Papers/arxiv_2404_01963/GeneralHelices.lean`), proving that `killingV3Erratum` fails the diagonal Killing equation $\langle \nabla_u \mathcal{V}_3^{\mathrm{err}}, u \rangle = 0$ at $(0, 1, 0)$ along $u = E_2 + E_3$.
- **Formalized statement**: `Papers.arxiv_2404_01963.killingV3`, `Papers.arxiv_2404_01963.isKillingField_killingV3`, and `Papers.arxiv_2404_01963.linearIndependent_killingV1_V2_V3` (`Papers/arxiv_2404_01963/GeneralHelices.lean`), establishing that $\mathcal{V}_3 = -x e^z E_1 + y e^{-z} E_2 + E_3$ is a Killing vector field linearly independent from $\mathcal{V}_1, \mathcal{V}_2$ everywhere on `Sol`.

## Source & Attribution

- **Title**: *Triharmonic curves in the 3-dimensional Sol space*
- **Author(s)**: Stefano Montaldo, Andrea Ratto
- **Copyright**: Copyright © 2024 Stefano Montaldo, Andrea Ratto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.01963 (`arXiv:2404.01963v1`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, lemmas, and theorems across Sections 1–5 of `arXiv:2404.01963v1` on the canonical 3-dimensional Riemannian manifold $\mathrm{Sol} = (\mathbb{R}^3, e^{2z}\,dx^2 + e^{-2z}\,dy^2 + dz^2)$ (`TauCeti.Sol`) and the polyharmonic curve hierarchy (`PaperLib.Geometry.Riemannian.PolyharmonicCurve`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1–2 (Preliminaries on polyharmonic curves and $\mathrm{Sol}$)**: polyharmonic curve $r$-tension fields (Eqs. (1.2) and (2.11)), explicit isometry families of $\mathrm{Sol}$ (Eqs. (2.1)–(2.2)), global orthonormal frame $\{E_1, E_2, E_3\}$, Levi-Civita connection (Eq. (2.3)), Riemann curvature tensor (Eqs. (2.4)–(2.5)), and Frenet-Serret invariants and equations (Eqs. (2.7), (2.9), (2.10)).
- **Section 2 & 4 (Iterated covariant derivatives and explicit $3$-tension decomposition)**: $\nabla_T^k T$ for $k \le 5$ (Eq. (4.1)), frame curvature identities (Eq. (4.2)), and Proposition 2.1 (Eqs. (2.12)–(2.14)).
- **Section 3 & 4 (Frenet helices and classification)**: Definition 3.1, Lemma 4.1 ($N_3 \equiv 0$ and constancy of $T_3, B_3$), ODE integration of the exponential helix family (Eqs. (4.8)–(4.14)), canonical parametrizations in Eq. (3.1) and Section 4 (lines 496–499), isometry equivalence, exact tritension evaluation, and Theorem 3.2.
- **Section 5 (General helices)**: Barros general helices (Definition 5.1), Killing vector field basis of $\mathrm{Sol}$ (Eq. (5.1)), and Proposition 5.2 (i) & (ii).

Three statement discrepancies in `arXiv:2404.01963v1` are documented in `## Formalization Notes` together with formal Lean counterexamples and amended statements: (1) switched horizontal exponential signs in the unnumbered group multiplication display on line 167 of Section 2; (2) the omitted orientation lock $B_3 T_3 = -\sigma_x \sigma_y a$ in Section 4 affecting Theorem 3.2 (under Eq. (2.11), both canonical helices in Eq. (3.1) and Section 4 (lines 496–499) satisfy $\tau_3(\gamma_\pm)(s) = \frac{1}{4}N(s) \neq 0$, whereas reversing the sign of only the normal-plane projection $(\nabla_T^2 T)^\perp$ in the second curvature term recovers Theorem 3.2 for $a = 1/2$, $b = \pm 1/2$); and (3) $+z$ instead of $-z$ in the $E_2$-coefficient of $\mathcal{V}_3$ in Eq. (5.1) (line 514).

## Section-to-Module Mapping

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 & 2 (Eqs. (1.2), (2.11)) | `PaperLib.Geometry.Riemannian.PolyharmonicCurve` | `curvePolyTensionWithin`, `curveTritensionWithin`, `IsTriharmonicCurveWithin`, `IsProperTriharmonicCurveWithin`, `RiemannianIsometry.isProperTriharmonicCurve_comp_iff` |
| Section 2 (Eqs. (2.1), (2.2)) | `Papers.arxiv_2404_01963.SolIsometries` | `xTransIsom`, `yTransIsom`, `zDilatIsom`, `xReflIsom`, `yReflIsom`, `xyNegIsom`, `xyNegSwapIsom`, `switchedLeftMul`, `not_inner_mfderiv_switchedLeftMul`, `e1`, `e2`, `e3`, `solOrientation`, `riemannianCross_sol_eq` |
| Section 2 & 4 (Eqs. (2.3)–(2.6), (2.8), (4.2)) | `Papers.arxiv_2404_01963.SolConnection` | `leviCivita_e1_e1`–`leviCivita_e3_e3`, `curvatureTensor_sol_eq`, `riemannFour`, `riemannFour_T_N_T_N`–`riemannFour_B_N_B_T`, `curveVelocityWithin_sol_eq`, `alongCurveWithin_sol_eq` |
| Section 2 (Eqs. (2.7), (2.9), (2.10)) | `Papers.arxiv_2404_01963.FrenetSol` | `solUnitTangent`, `solCovAccel`, `solGeodesicCurvature`, `IsSolFrenetCurveOn`, `solPrincipalNormal`, `solBinormal`, `solTorsion`, `alongCurveWithin_solUnitTangent`, `alongCurveWithin_solPrincipalNormal`, `alongCurveWithin_solBinormal` |
| Section 2 & 4 (Eq. (4.1), Proposition 2.1, Eqs. (2.12)–(2.14)) | `Papers.arxiv_2404_01963.TriharmonicFrenet` | `iteratedAlongCurveWithin_{zero..five}_solUnitTangent`, `triharmonicEqT`, `triharmonicEqN`, `triharmonicEqB`, `curveTritensionWithin_eq_frenet`, `isProperTriharmonicCurveWithin_iff_frenet` |
| Section 3 & 4 (Definition 3.1, Lemma 4.1, Eqs. (4.8)–(4.14)) | `Papers.arxiv_2404_01963.HelixClassification` | `IsSolFrenetHelixOn`, `triharmonicEqN_eq`, `triharmonicEqB_eq`, `frameCoord3_solPrincipalNormal_eq_zero`, `const_frameCoord3_of_isPreconnected`, `expHelix`, `isSolFrenetHelix_expHelix`, `eqOn_expHelix_of_frameCoord3_eq`, `not_isProperTriharmonicHelix` |
| Section 3 & 4 (Eq. (3.1), lines 496–499, Theorem 3.2) | `Papers.arxiv_2404_01963.CanonicalHelices` | `canonicalHelixPlus`, `canonicalHelixMinus`, `exists_isom_expHelix_eq`, `curveTritension_canonicalHelixPlus_eq`, `curveTritension_canonicalHelixMinus_eq`, `not_isProperTriharmonicCurve_canonicalHelixPlus`, `exists_isProperTriharmonicHelixWithFlippedCurvatureSign_iff` |
| Section 5 (Definition 5.1, Eq. (5.1), Proposition 5.2) | `Papers.arxiv_2404_01963.GeneralHelices` | `IsBarrosGeneralHelixOn`, `killingV1`, `killingV2`, `killingV3`, `killingV3Erratum`, `not_isKillingField_killingV3Erratum`, `not_isProperTriharmonicCurveWithin_of_const_killingV1`, `not_isProperTriharmonicCurveWithin_of_const_killingV2`, `isMIntegralCurve_canonicalHelixPlus`, `isMIntegralCurve_canonicalHelixMinus` |
