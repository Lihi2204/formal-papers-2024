# Ricci–Bourguignon Almost Solitons with Special Potential on Sasaki-like Almost Contact Complex Riemannian Manifolds

Lean 4 formalization of Mancho Manev's preprint `arXiv:2405.14364v1`, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formal verification of `arXiv:2405.14364v1` (`main.tex`), two structural adjustments in Theorems 3.2 and 3.3 (`IsAlmostEinsteinLike` vs. `IsEinsteinLike`) and two minor typographical coefficient/sign adjustments in the worked examples of Subsections 3.1.1 and 3.2.1 were identified and addressed.

### 1. Almost Einstein-Like Conclusion in Theorem 3.2 (Section 3.1)

- **Source location**: `main.tex`, Section 2.2 (Eq. (11)) and Section 3.1, Theorem 3.2 (Eq. (14)).
- **Note**: Section 2.2 (Eq. (11)) defines an accR manifold to be *Einstein-like* when $\rho = a g + b \tilde{g} + c \eta \otimes \eta$ for *constants* $(a, b, c)$, and *almost Einstein-like* when $a, b, c$ are functions on $\mathcal{M}$. Theorem 3.2 states that a Sasaki-like accR manifold admitting a $\beta$-RB-like almost soliton with conformal potential is Einstein-like with $\rho = \left(\frac{\tau}{2n} - 1\right)g + \left(\frac{\tilde{\tau}}{2n} - 1\right)\tilde{g}$ (Eq. (14)). Because the scalar curvatures $\tau$ and $\tilde{\tau}$ are functions on $\mathcal{M}$ in general (only their sum $\tau + \tilde{\tau} = 4n(n + 1)$ is guaranteed constant for a general almost soliton), the coefficients $a = \frac{\tau}{2n} - 1$ and $b = \frac{\tilde{\tau}}{2n} - 1$ need not be constant, so the proof establishes the *almost Einstein-like* property (`IsAlmostEinsteinLike`) rather than `IsEinsteinLike` unless $\tau$ and $\tilde{\tau}$ are constant. The formalization also makes explicit $n \ge 1$ (`1 ≤ S.halfDim`, implicit in dividing by $2n$) and assumes `[Nonempty M]` when characterizing `IsEinsteinLike`.
- **Formalized statements**: `Papers.arxiv_2405_14364.ricciTensor_eq_of_conformalPotential` and `Papers.arxiv_2405_14364.isAlmostEinsteinLike_of_conformalPotential` in [`Papers/arxiv_2405_14364/ConformalPotential.lean`](Papers/arxiv_2405_14364/ConformalPotential.lean) prove the pointwise Ricci formula and the `IsAlmostEinsteinLike` conclusion; `Papers.arxiv_2405_14364.isEinsteinLike_iff_const_scalarCurvatures_of_conformalPotential` proves that on a nonempty manifold the stronger `IsEinsteinLike` condition holds if and only if $\tau$ and $\tilde{\tau}$ are constant.

### 2. Missing `+ q` in the Contact-Homothetic Ricci Tensor (Subsection 3.1.1)

- **Source location**: `main.tex`, Subsection 3.1.1, lines 505–508 (`arXiv:2405.14364v1`).
- **Note**: For a $(2n+1)$-dimensional Sasaki-like accR manifold with an Einstein metric $\bar{g}$ (so $\bar{\rho} = 2n \bar{g}$) and contact homothetic metric $g = p\bar{g} + q\tilde{\bar{g}} + (1 - p - q)\eta \otimes \eta$ with $(p, q) \neq (0, 0)$, the preprint displays
  $$\rho = \frac{2n}{p^2 + q^2}\left\{p g - q \tilde{g} + (p^2 + q^2 - p)\eta \otimes \eta\right\}.$$
  Because $(g, \varphi, \xi, \eta)$ is again Sasaki-like, its Ricci tensor must satisfy $\rho(\xi, \xi) = 2n$. Since $g(\xi, \xi) = \tilde{g}(\xi, \xi) = \eta(\xi) = 1$, evaluating the printed expression at $(\xi, \xi)$ gives $\frac{2n}{p^2 + q^2}(p - q + p^2 + q^2 - p) = 2n\left(1 - \frac{q}{p^2 + q^2}\right) \neq 2n$ whenever $q \neq 0$; restoring $+q$ in the vertical coefficient gives $p^2 + q^2 - p + q$, canceling the $-q$ contributed by $-q\tilde{g}(\xi, \xi)$ so that $\rho(\xi, \xi) = 2n$. With the corrected $+q$ term included, the subsequent scalar curvature formulas $\tau = 2n\left(1 + \frac{2np}{p^2+q^2}\right)$ and $\tilde{\tau} = 2n\left(1 - \frac{2nq}{p^2+q^2}\right)$ (Eq. (27)) hold directly since $\operatorname{tr}_g(\tilde{g}) = \operatorname{tr}_g(\eta \otimes \eta) = 1$.
- **Lean counterexample**: `Papers.arxiv_2405_14364.source_erratum_contactHomothety_ricci_counterexample` in [`Papers/arxiv_2405_14364/ConformalPotential.lean`](Papers/arxiv_2405_14364/ConformalPotential.lean) proves that for any Sasaki-like accR manifold of dimension $2n+1 \ge 3$ and any $(p, q)$ with $p^2 + q^2 \neq 0$ and $q \neq 0$, the printed right-hand side differs from $\rho(\xi, \xi) = 2n$.
- **Formalized statement**: `TauCeti.Manifold.AlmostContactBMetricStructure.IsSasakiLike.contactHomothety_ricciTensor_of_isEinstein` in [`PaperLib/Geometry/Contact/SasakiLikeAssociated.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Contact/SasakiLikeAssociated.lean) establishes the corrected formula
  $$\rho = \frac{2n}{p^2 + q^2}\left(p g - q \tilde{g} + (p^2 + q^2 - p + q)\eta \otimes \eta\right),$$
  from which `Papers.arxiv_2405_14364.contactHomothetyExample_ricci_and_scalarCurvatures` derives the vanishing of the $\eta \otimes \eta$ component of $\rho$ on the circle $p^2 + q^2 - p + q = 0$.

### 3. Almost Einstein-Like Conclusion in Theorem 3.3 (Section 3.2)

- **Source location**: `main.tex`, Section 2.2 (Eq. (11)) and Section 3.2, Theorem 3.3 (Eq. (32)).
- **Note**: Theorem 3.3 states that a Sasaki-like accR manifold admitting a $\beta$-RB-like almost soliton with vertical potential $\vartheta = k\xi$ is Einstein-like with $\rho = \left(\frac{\tau}{2n} - 1\right)g + \left(\frac{\tilde{\tau}}{2n} - 1\right)\tilde{g} - \left\{\frac{\tau + \tilde{\tau}}{2n} - 2(n + 1)\right\}\eta \otimes \eta$ (Eq. (32)). As in Theorem 3.2, the coefficients $a = \frac{\tau}{2n} - 1$, $b = \frac{\tilde{\tau}}{2n} - 1$, and $c = -\frac{\tau + \tilde{\tau}}{2n} + 2(n + 1)$ depend on the scalar curvatures $\tau$ and $\tilde{\tau}$, which need not be constant for a general almost soliton; hence the proof yields *almost Einstein-like* (`IsAlmostEinsteinLike`) rather than `IsEinsteinLike` unless $\tau$ and $\tilde{\tau}$ are constant. The formalization also makes explicit $n \ge 1$ (`1 ≤ S.halfDim`) and the pointwise differentiability of $k$ (`∀ x, MDiffAt k x`, stated in Section 3.2).
- **Formalized statements**: `Papers.arxiv_2405_14364.ricciTensor_eq_of_verticalPotential` and `Papers.arxiv_2405_14364.isAlmostEinsteinLike_of_verticalPotential` in [`Papers/arxiv_2405_14364/VerticalPotential.lean`](Papers/arxiv_2405_14364/VerticalPotential.lean) establish the pointwise Ricci formula and the `IsAlmostEinsteinLike` conclusion.

### 4. Sign of the $\eta \otimes \eta$ Coefficient in $\mathcal{L}_\vartheta \tilde{g}$ (Subsection 3.2.1)

- **Source location**: `main.tex`, Subsection 3.2.1, lines 714–716 (`arXiv:2405.14364v1`).
- **Note**: On the 5-dimensional Sasaki-like Lie group ($n = 2$) with vertical potential $\vartheta = k\xi$, $k = -2t$ ($\eta = \mathrm{d}t$), and $h = -4\eta \otimes \eta$, substituting into Eq. (31), namely $\mathcal{L}_\vartheta \tilde{g} = h + 2k(g - \eta \otimes \eta)$, gives
  $$\mathcal{L}_\vartheta \tilde{g} = -4\eta \otimes \eta - 4t(g - \eta \otimes \eta) = -4t g + 4(t - 1)\eta \otimes \eta,$$
  whereas line 715 prints $-4t g + 4(t + 1)\eta \otimes \eta$ (copying the $+1$ sign from $\mathcal{L}_\vartheta g = 4t\tilde{g} - 4(t + 1)\eta \otimes \eta$). Note that in the $\beta$-RB-like soliton equation (Definition 3.1, Eq. (13)), the sum $\frac{1}{2}\mathcal{L}_\vartheta g + \frac{1}{2}\mathcal{L}_\vartheta \tilde{g} = 2t\tilde{g} - 2t g - 4\eta \otimes \eta$ still holds as required because $-4(t + 1) + 4(t - 1) = -8$.
- **Lean counterexample**: `Papers.arxiv_2405_14364.source_erratum_lieDerivAssociatedMetric_counterexample` in [`Papers/arxiv_2405_14364/LieGroupExample.lean`](Papers/arxiv_2405_14364/LieGroupExample.lean) proves that on `manevAccR5 p q`, evaluating $\mathcal{L}_\vartheta \tilde{g}$ at $(\xi, \xi)$ gives $-4 \neq +4$, giving a counterexample to the printed coefficient $4(t + 1)$.
- **Formalized statement**: `Papers.arxiv_2405_14364.manevAccR5_isRBLikeAlmostSoliton` in [`Papers/arxiv_2405_14364/LieGroupExample.lean`](Papers/arxiv_2405_14364/LieGroupExample.lean) proves the corrected identity $\mathcal{L}_\vartheta \tilde{g} = -4t g + 4(t - 1)\eta \otimes \eta$ and verifies that `manevAccR5 p q` is a global $\beta$-RB-like almost soliton for all $\beta \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Ricci--Bourguignon Almost Solitons with Special Potential on Sasaki-like Almost Contact Complex Riemannian Manifolds*
- **Author(s)**: Mancho Manev
- **Copyright**: Copyright © 2024 Mancho Manev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.14364 (`arXiv:2405.14364v1`); arXiv math.DG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, proof identities, and explicit examples in `arXiv:2405.14364v1` (Sections 1, 2, 3, 3.1, 3.1.1, 3.2, and 3.2.1) are formalized on canonical almost contact B-metric and pseudo-Riemannian manifold carriers under standard Lean axioms, without `sorry` or extra axioms. The almost Einstein-like adjustments in Theorems 3.2 and 3.3 (`IsAlmostEinsteinLike` vs. `IsEinsteinLike`) and two minor coefficient/sign adjustments in the worked examples (Subsections 3.1.1 and 3.2.1) are documented with compiling Lean statements and counterexamples in [Formalization Notes](#formalization-notes).

## Module Overview

- [`Papers/arxiv_2405_14364.lean`](Papers/arxiv_2405_14364/): Root module re-exporting all formalization components.
- [`Papers/arxiv_2405_14364/Defs.lean`](Papers/arxiv_2405_14364/Defs.lean):
  - Ricci–Bourguignon solitons and almost solitons (`IsRBAlmostSoliton`, `IsRBSoliton`, expanding/steady/shrinking/trivial classifications, and specializations to Ricci, Einstein, traceless Ricci, and Schouten almost solitons; Section 1, Eq. (1)).
  - Almost Einstein-like, almost $\eta$-Einstein, and almost Einstein almost contact complex Riemannian (accR) manifolds (`IsAlmostEinsteinLike`, `IsAlmostEtaEinstein`, `IsAlmostEinstein`, scalar curvature and Ricci operator formulas; Section 2.2, Eq. (11)).
  - $\eta$-RB almost solitons (`IsEtaRBAlmostSoliton`; Section 3, Eq. (12)).
  - $\beta$-RB-like (almost) solitons (`IsRBLikeAlmostSoliton`, `IsRBLikeSoliton`, trace identity `IsRBLikeAlmostSoliton.trace_eq`; Section 3, Definition 3.1, Eq. (13)).
  - Conformal and vertical potential predicates (`IsConformalField`, `IsVerticalField`; Sections 3.1–3.2).
- [`Papers/arxiv_2405_14364/ConformalPotential.lean`](Papers/arxiv_2405_14364/ConformalPotential.lean):
  - Characterization of Sasaki-like accR manifolds admitting $\beta$-RB-like almost solitons with conformal potential (`ricciTensor_eq_of_conformalPotential`, `isAlmostEinsteinLike_of_conformalPotential`, `scalarCurvature_add_associated_of_conformalPotential`, `scalarCurvature_eq_of_conformalPotential`, `potential_sum_eq_of_conformalPotential`, `potential_eq_one_of_conformalPotential_critical`, `isEinsteinLike_iff_const_scalarCurvatures_of_conformalPotential`; Theorem 3.2).
  - Contact homothetic family on Sasaki-like Einstein manifolds (`homothetyParamP`, `homothetyParamQ`, `contactHomothetyExample_ricci_and_scalarCurvatures`, `contactHomothetyExample_satisfies_conformal_relations`; Subsection 3.1.1) and counterexample `source_erratum_contactHomothety_ricci_counterexample`.
- [`Papers/arxiv_2405_14364/VerticalPotential.lean`](Papers/arxiv_2405_14364/VerticalPotential.lean):
  - Characterization of Sasaki-like accR manifolds admitting $\beta$-RB-like almost solitons with vertical potential $\vartheta = k\xi$ (`vertical_ricci_raw_form`, `deriv_potential_xi_raw`, `deriv_potential_eq_eta_smul`, `ricciTensor_eq_of_verticalPotential`, `isAlmostEinsteinLike_of_verticalPotential`, `scalarCurvature_eq_of_verticalPotential`, `deriv_potential_xi_eq_of_verticalPotential`, `critical_relations_of_verticalPotential`; Theorem 3.3).
- [`Papers/arxiv_2405_14364/LieGroupExample.lean`](Papers/arxiv_2405_14364/LieGroupExample.lean):
  - Explicit 5-dimensional solvable Lie group `ManevGroup5 p q` ($n = 2$) with left-invariant Sasaki-like accR structure `manevAccR5 p q`, full curvature tensor and $\eta$-Einstein verification (`manevAccR5_isSasakiLike`, `manevAccR5_curvature_and_ricci`), global $\beta$-RB-like almost soliton with vertical potential $\vartheta = -2t\xi$ (`manevAccR5_isRBLikeAlmostSoliton`; Subsection 3.2.1), and counterexample `source_erratum_lieDerivAssociatedMetric_counterexample`.
- [`PaperLib/Geometry/Contact/SasakiLikeAssociated.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Contact/SasakiLikeAssociated.lean):
  - General differential-geometric identities extracted for reuse: Levi-Civita connection and Ricci/scalar curvature of the associated B-metric $\tilde{g}(u, v) = g(u, \varphi v) + \eta(u)\eta(v)$, Lie derivatives $\mathcal{L}_{k\xi} g$ and $\mathcal{L}_{k\xi} \tilde{g}$ on Sasaki-like manifolds, and contact homothetic transformations of Sasaki-like B-metrics.
