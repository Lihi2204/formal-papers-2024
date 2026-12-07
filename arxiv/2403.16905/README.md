# Formalization of `arXiv:2403.16905`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Théophile Dolmaire and Juan J. L. Velázquez, *Properties of some dynamical systems for three collapsing inelastic particles* (`arXiv:2403.16905v1`, `DOI: 10.1016/j.physd.2024.134477`), implemented in `namespace Papers.arxiv_2403_16905` on canonical `Mathlib` carriers and proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Properties of some dynamical systems for three collapsing inelastic particles*
- **Author(s)**: Théophile Dolmaire, Juan J. L. Velázquez
- **Copyright**: Copyright © 2024 Théophile Dolmaire, Juan J. L. Velázquez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16905 (`arXiv:2403.16905v1`); DOI: https://doi.org/10.1016/j.physd.2024.134477
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: All six numbered/named Definitions (Definitions 1–6), five Propositions (Propositions 1–5), three Theorems (Theorems 1–3), associated Remarks (Remarks 1–9), explicit witnesses, and Appendix A–B calculations in `Article_formel.tex` are formalized.
- **Section 3.4 numerical observations & conjectures**: The global forward-invariant domain $\mathcal{D}$ of Section 3.4 (`Article_formel.tex:1015-1068`) is defined in `twoCollisionDomain` (`ReducedMappings.lean`), and its phase-portrait structure (Figure 1, `Images/IMAGETracePortrPhasePh1,2.pdf`) motivates the unproved general-$a \neq b$ conjectures in Section 3.4; the proved counterparts in the symmetric case ($a = b$) and the low-energy limit ($b \to 0^+$) are formalized in Sections 4 and 5 (`SymmetricCurves`, `SymmetricEquilibria`, `LowEnergyDerivation`, `LowEnergyLimit`).

## Formalization Notes

Several minor typographical and domain-boundary discrepancies in `Article_formel.tex` (`arXiv:2403.16905v1`) are documented below together with explicit counterexample theorems and sharp repairs proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

### 1. Future-Collision Condition on the Zhou–Kadanoff Parameter `ζ`

- **Location**: Section 2.2, Eqs. (2.6) and (2.14) (`Article_formel.tex:215-219, 299-300`).
- **Discrepancy**: The text states that $\eta_2 < 0$ together with $\zeta = \frac{d(2+d)|W_2|^2}{(1+d)^2 \eta_2^2} \ge 0$ constitutes necessary and sufficient conditions for a future `0`–`2` collision (`Article_formel.tex:219`). Because $\zeta \ge 0$ holds identically whenever $d > 0$ and $\eta_2 < 0$, this condition does not ensure a real square root $\sqrt{1 - \zeta}$ in Eq. (2.7) (`Article_formel.tex:223`) or future contact when $\zeta > 1$. (Definition 2 on `Article_formel.tex:258` already writes the strict interior condition $\zeta < 1$.)
- **Counterexample**: `Papers.arxiv_2403_16905.erratum_zeta_nonneg_insufficient` ([`BinaryCollisionLaw.lean`](Papers/arxiv_2403_16905/BinaryCollisionLaw.lean)) exhibits an explicit planar three-sphere configuration with $d = 1 > 0$, contact $\|x_1 - x_0\| = 1$, separation $\|x_2 - x_0\| = 1 + d$, $\|x_2 - x_1\| = 3 > 1$, separating `0`–`1` velocity, $\eta_2 < 0$, and $\zeta = 15/4 \ge 0$ whose free-flight distance satisfies $\|(x_2 + t v_2) - (x_0 + t v_0)\| > 1$ for all $t \ge 0$.
- **Sharp repair**: `Papers.arxiv_2403_16905.exists_pos_time_collision_iff` proves that future contact at some $t > 0$ occurs if and only if $\eta_2 < 0 \land \zeta \le 1$.

### 2. Proposition 3 Relevant Positivity Domain and Denominator Typo

- **Location**: Section 3.3, Proposition 3 (`Article_formel.tex:724-756`).
- **Discrepancy**:
  1. When grazing boundary zeros $\varphi_1' = 0$ (where $1 - 2 b \varphi_2 = 0$) are permitted under weak non-negativity $\varphi_1', \varphi_1'', \varphi_2', \varphi_2'' \ge 0$, the symmetric boundary fixed point $p_{\mathrm{up}} = (0, 1 / (2 b))$ has well-defined non-negative iterates while violating the upper bound of Proposition 3 whenever $\alpha > 0$.
  2. In rearranging $r \sqrt{1 - 2 b \varphi_2} \le \alpha ((\alpha + 1/T)\sqrt{1 - 2 b \varphi_2} - \varphi_1 - 1/T)$ at `Article_formel.tex:724-736`, the factor multiplying $\sqrt{1 - 2 b \varphi_2}$ is printed as $\alpha + 1/T - r$ rather than $\alpha(\alpha + 1/T) - r$.
- **Counterexample**: `Papers.arxiv_2403_16905.erratum_prop3_nonstrict_boundary_counterexample` ([`ReducedMappings.lean`](Papers/arxiv_2403_16905/ReducedMappings.lean)) verifies at genuine parameters $r = 1/25$, $a = b = 1$, $\theta = \arccos(-4/5)$ that $p_0 = (0, 1/2)$ is well-defined and fixed with non-negative iterates while exceeding $1/(2b) - \alpha^2(\varphi_1 + 1/T)^2 / (2b(\alpha + 1/T - r)^2)$.
- **Sharp repair**: Assuming strict first-coordinate positivity $0 < \varphi_1'$ and $0 < \varphi_1''$ (matching the non-grazing interior setup at `Article_formel.tex:681`), `Papers.arxiv_2403_16905.twoCollisionMap_relevant_domain_sharp` proves the exact bound with denominator $(\alpha(\alpha + 1/T) - r)^2$ (plus $0 \le \varphi_1 < \alpha$), and `Papers.arxiv_2403_16905.twoCollisionMap_relevant_domain` deduces the printed inequality since $\alpha \in (0, 1)$ implies $\alpha(\alpha + 1/T) - r \le \alpha + 1/T - r$.

### 3. Proposition 4 Forward-Invariance Claim and Discriminant Misprint

- **Location**: Section 3.3, Proposition 4 and preceding paragraph / Eq. (3.28) (`Article_formel.tex:810-834`).
- **Discrepancy**:
  1. `Article_formel.tex:810, 813` states that $[0, \alpha - r/\alpha) \times \{0\}$ is forward-invariant under the two-collision mapping. Because $f(x) = r/\alpha + (r^2/\alpha) / (\alpha(\alpha - x) - r) \to +\infty$ as $x \to (\alpha - r/\alpha)^-$, points in $[0, \alpha - r/\alpha)$ close to $\alpha - r/\alpha$ map strictly above $\alpha$.
  2. `Article_formel.tex:819, 822, 827` prints the discriminant as $\alpha^2 - r$ instead of $\alpha^2 - 4r$ (and repeats $\alpha^2 - r < 0$ in the third bullet), after writing $\alpha^2 - 4r$ at `Article_formel.tex:789`.
- **Counterexamples**:
  - `Papers.arxiv_2403_16905.erratum_prop4_interval_invariance_counterexample` ([`FlatSurfaceDynamics.lean`](Papers/arxiv_2403_16905/FlatSurfaceDynamics.lean)) shows at $r = 1/25$, $a = b = 1$, $\theta = \arccos(-4/5)$, $x_0 = 319/1000 \in [0, \alpha - r/\alpha)$ that `twoCollisionMap` maps $(x_0, 0)$ strictly above $\alpha$.
  - `Papers.arxiv_2403_16905.erratum_prop4_discriminant_counterexample` exhibits $\alpha^2 - r = 0$ ($r = 1/9, \theta = \arccos(-3/5)$) with no fixed point and $\alpha^2 - r > 0$ ($r = 1/25, \theta = \arccos(-4/5)$) with two distinct fixed points.
- **Sharp repair**: `[0, \alpha - r/\alpha)` is the one-step positivity interval (`flatSurfaceMap_pos_on_Ico`), whereas `[0, \varphi_1^+]` (and `[0, \varphi_1^+)`) are forward-invariant when $\alpha^2 \ge 4r$ (`flatSurfaceMap_mapsTo_Icc_flatFixedPlus`); the complete $\alpha^2 - 4r$ trichotomy is proved in `flatSurfaceMap_dynamics_subcritical`, `flatSurfaceMap_dynamics_critical`, and `flatSurfaceMap_dynamics_supercritical`.

### 4. Theorem 1 Boundary Angle $\overline{\theta} = \pi / 2$

- **Location**: Definition 4 (`Article_formel.tex:592`) and Section 3.3, Theorem 1 (`Article_formel.tex:846-849`).
- **Discrepancy**: Definition 4 allows $\overline{\theta} \in [\pi/2, \pi)$, and Theorem 1 does not exclude $\overline{\theta} = \pi/2$, where $\alpha = 0$, $\varphi_1^\pm = 0$, and $(x, 0) \notin \mathcal{D}$ (`twoCollisionDomain`) for every $x \in \mathbb{R}$.
- **Counterexample**: `Papers.arxiv_2403_16905.erratum_thm1_right_angle_counterexample` ([`LocalStability.lean`](Papers/arxiv_2403_16905/LocalStability.lean)) proves that at $\overline{\theta} = \pi/2 \in [\pi/2, \pi)$ and any $r \in (0, 1)$, $\alpha = 0$, $\varphi_1^- = \varphi_1^+ = 0$, and no point $(x, 0)$ lies in `twoCollisionDomain`.
- **Sharp repair**: `Papers.arxiv_2403_16905.twoCollisionMap_local_stability` proves Theorem 1 on $\overline{\theta} \in (\pi/2, \pi]$, and `twoCollisionMap_local_stability_of_rpow_sum_lt` proves the quantitative criterion $r^{1/3} + r^{2/3} < \alpha$.

### 5. Theorem 2 Hypotheses and Misprinted Fixed-Point Label

- **Location**: Section 4.1.1, Theorem 2 (`Article_formel.tex:1090-1099`).
- **Discrepancy**:
  1. `Article_formel.tex:1093-1096` states that in addition to $p_- = (\varphi_1^-, 0)$ and $p_+ = (\varphi_1^+, 0)$, there are no further fixed points when $r^{1/3} + r^{2/3} \ge \alpha$; when $\alpha^2 < 4r$, neither $p_-$ nor $p_+$ exists on $\varphi_2 = 0$, so $\{\varphi_1 > 0, \varphi_2 \ge 0\}$ contains no fixed points at all.
  2. `Article_formel.tex:1098` prints $p_- = (\varphi_1^+, 0)$ instead of $p_- = (\varphi_1^-, 0)$ in stating the equivalence with stability in $(\mathbb{R}_+)^2$.
- **Counterexamples**: `Papers.arxiv_2403_16905.erratum_thm2_no_flat_fixed_points_counterexample` ($r = 1/16, b = 1, \theta = \arccos(-12/17)$) and `Papers.arxiv_2403_16905.erratum_thm2_flatFixedPlus_unstable_counterexample` ($r = 1/64, b = 1, \theta = \arccos(-4/5)$) ([`SymmetricEquilibria.lean`](Papers/arxiv_2403_16905/SymmetricEquilibria.lean)).
- **Sharp repair**: `Papers.arxiv_2403_16905.fixedPoints_oneCollisionMap_symm_nonneg` classifies all fixed points in $\{\varphi_1 > 0, \varphi_2 \ge 0\}$ across $\alpha^2 < 4r$, $\alpha^2 = 4r$, $4r < \alpha^2 \le (r^{1/3} + r^{2/3})^2$, and $r^{1/3} + r^{2/3} < \alpha$; `Papers.arxiv_2403_16905.exists_pos_fixedPt_iff_lyapunovStable_flatFixedMinus` and `not_isLyapunovStableNonneg_flatFixedPlus` establish the exact stability equivalence for $p_- = (\varphi_1^-, 0)$ and unconditional instability of $p_+ = (\varphi_1^+, 0)$.

### 6. Theorem 3 Basin of Attraction in the Low-Energy Limit

- **Location**: Section 5.2, Theorem 3 (`Article_formel.tex:1393-1394`).
- **Discrepancy**: Theorem 3 states convergence to $(X^-, 0)$ for all initial data $(X_0, Y_0) \in [0, 1) \times [0, +\infty)$ when $C(R, \alpha) < 1$. Because $X^+ \in (1/2, 1 - R) \subset [0, 1)$ is a fixed point of $X'$, the point $(X^+, 0)$ is fixed (and the vertical ray $X = X^+$ is invariant, $X = 1 - R$ is singular, and $X_0 > X^+$ with $Y_0 > 0$ escapes $[0, \infty)^2$ or hits a singularity, as discussed in Remark 9 at `Article_formel.tex:1412`).
- **Counterexample**: `Papers.arxiv_2403_16905.erratum_thm3_initial_interval_counterexample` ([`LowEnergyLimit.lean`](Papers/arxiv_2403_16905/LowEnergyLimit.lean)) proves at $R = 7/64 \in (0, 1/4)$, $\alpha = 9/10 \in (0, 1)$ that $C(R, \alpha) < 1$ holds while $(X^+, 0) = (7/8, 0) \in [0, 1) \times [0, \infty)$ is fixed and never converges to $(X^-, 0) = (1/8, 0)$.
- **Sharp repair**: `Papers.arxiv_2403_16905.lowEnergyMap_dynamics` proves global exponential convergence to $(X^-, 0)$ on the exact sharp basin $[0, X^+) \times [0, \infty)$, complemented by vertical invariance on $X = X^-$ and $X = X^+$ (`lowEnergyMap_mapsTo_vertical_minus`, `lowEnergyMap_mapsTo_vertical_plus`) and escape for $X_0 > X^+, Y_0 > 0$ (`lowEnergyMap_escapes_of_gt_fixedPlus`).

### 7. Appendix B.3 Factorization of $P_r(x)$

- **Location**: Appendix B.3 (`Article_formel.tex:1596`, cubic–line intersection polynomial $P_r(x)$).
- **Discrepancy**: The explicit polynomial factorization prints $P_r(x) = Q_r(x)((6 - 486 r^2) x^2 - 436 r^2 x - 96 r^2)$ with linear coefficient $-436 r^2$ instead of $-432 r^2$.
- **Counterexample**: `Papers.arxiv_2403_16905.erratum_appendixB3_factor_counterexample` ([`SymmetricCurves.lean`](Papers/arxiv_2403_16905/SymmetricCurves.lean)) evaluates both sides at $r = 1/2, x = 1$ and proves inequality.
- **Sharp repair**: `Papers.arxiv_2403_16905.cubicLineCritPoly_factor` proves $P_r(x) = Q_r(x)((6 - 486 r^2) x^2 - 432 r^2 x - 96 r^2)$.

### Additional Minor Typographical Misprints

- **Eq. (3.13) approximation** (`Article_formel.tex:577`): prints $\sqrt{1 - 2 |W_2|^2 \varphi_2^2}$ instead of $\sqrt{1 - 2 |W_2|^2 \varphi_2}$ (written correctly in Definition 4 at `Article_formel.tex:597`).
- **Remark 7 eigenvalue at $\varphi_1 = 0$** (`Article_formel.tex:1008`): prints $\lambda_1(0) = r^2 / (\alpha^2 - r)$ instead of $r^2 / (\alpha^2 - r)^2$ (proved in `Papers.arxiv_2403_16905.twoCollisionEig1_zero`, [`LocalStability.lean`](Papers/arxiv_2403_16905/LocalStability.lean)).
- **Section 5.2 $C(R, \alpha)$ preview** (`Article_formel.tex:1379`): prints $(1 - X^- R)^2$ instead of $(1 - X^- - R)^2$ in the denominator (written correctly in Definition/Theorem 3 at `Article_formel.tex:1391`).

## Module Map

| File | Paper Sections / Results | Main Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2403_16905.lean`](Papers/arxiv_2403_16905/) | Root export umbrella | Re-exports all 12 submodules |
| [`BinaryCollisionLaw.lean`](Papers/arxiv_2403_16905/BinaryCollisionLaw.lean) | Sec. 2.1 Eq. (2.1), Sec. 2.2 Def. 1 (`ζ`), Eq. (2.7) `τ` | `postCollisionVelLeft`, `postCollisionVelRight`, `tangentialPart`, `zkParam`, `collisionTime`, `exists_pos_time_collision_iff`, `erratum_zeta_nonneg_insufficient` |
| [`CompleteCollisionMap.lean`](Papers/arxiv_2403_16905/CompleteCollisionMap.lean) | Sec. 2.2 Def. 2 (`Cc`), Eqs. (2.12)–(2.14), Rmk. 1 | `CollisionFrameState`, `swapParticles`, `IsAdmissibleCollisionState`, `completeCollisionMap`, `completeCollisionMap_derivation`, `completeCollisionMap_d_pos` |
| [`ReducedMappings.lean`](Papers/arxiv_2403_16905/ReducedMappings.lean) | Sec. 3.1 Def. 4 (`F¹`), Sec. 3.2 Def. 5 (`F²∘F¹`), App. A.1, Sec. 3.3 Prop. 3, Sec. 3.4 `𝒟` | `reducedAlpha`, `oneCollisionMap`, `twoCollisionMap`, `twoCollisionR1`, `twoCollisionDomain`, `twoCollisionMap_relevant_domain_sharp`, `twoCollisionMap_relevant_domain`, `erratum_prop3_nonstrict_boundary_counterexample` |
| [`NearlyLinearCollapse.lean`](Papers/arxiv_2403_16905/NearlyLinearCollapse.lean) | Sec. 2.1 flow, Sec. 2.3 Def. 3, Sec. 2.3.1 Prop. 1(1)–(2) | `InelasticThreeSphereFlow`, `IsNearlyLinearCollapse`, `tailState_succ_eq_swapParticles_completeCollisionMap`, `tendsto_pos_and_limDir`, `normalVel_step_contraction`, `vel_step_norm_le` |
| [`PlanarCollapseWitness.lean`](Papers/arxiv_2403_16905/PlanarCollapseWitness.lean) | Sec. 2.3–2.4 explicit planar witnesses | `flowOfIteratedCollisionState`, `exampleNearlyLinearCollapse`, `planarNonVanishingCollapseFlow`, `isNearlyLinearCollapse_planarNonVanishingCollapseFlow`, `norm_relVel_planarNonVanishingCollapseFlow_ge` |
| [`CollapseAsymptotics.lean`](Papers/arxiv_2403_16905/CollapseAsymptotics.lean) | Sec. 2.3.1 Prop. 1(3)–(4), Sec. 2.3.2 ZK bounds, Sec. 2.4 Prop. 2 & Rmk. 2 | `nearlyLinearCollapse_normalVel_decay`, `nearlyLinearCollapse_vel_tendsto`, `zkCriticalExist`, `zkCriticalStab`, `prop2_asymptotic_comparisons`, `remark2_asymptotic_comparisons`, `planarNonVanishingCollapseFlow_limTangentialVel_ne_zero` |
| [`FlatSurfaceDynamics.lean`](Papers/arxiv_2403_16905/FlatSurfaceDynamics.lean) | Sec. 3.3 invariant line `φ₂ = 0`, Prop. 4 | `flatSurfaceMap`, `flatFixedMinus`, `flatFixedPlus`, `flatSurfaceMap_dynamics_subcritical`, `flatSurfaceMap_dynamics_critical`, `flatSurfaceMap_dynamics_supercritical`, `erratum_prop4_interval_invariance_counterexample`, `erratum_prop4_discriminant_counterexample` |
| [`LocalStability.lean`](Papers/arxiv_2403_16905/LocalStability.lean) | Sec. 3.3 Thm. 1, Rmk. 6–7, App. A.2 Jacobians & `P_r` | `oneCollisionJacobian`, `twoCollisionJacobianFlat`, `hasFDerivAt_oneCollisionMap`, `hasFDerivAt_twoCollisionMap`, `stabilityCubic`, `twoCollisionMap_local_stability`, `twoCollisionMap_local_stability_of_rpow_sum_lt`, `IsLyapunovStableNonneg`, `oneCollisionMap_symm_lyapunovStable_iff`, `erratum_thm1_right_angle_counterexample` |
| [`SymmetricCurves.lean`](Papers/arxiv_2403_16905/SymmetricCurves.lean) | Sec. 4.1 `(x, w)` curves `ℋ`, `𝒞`, App. B.1–B.3 | `symmW`, `symmY`, `hyperbolaBranch`, `cubicBranch`, `cubicLineCritPoly_factor`, `existsUnique_cubic_inflection_point`, `existsUnique_symmCurvesInter`, `symmCurvesInterW_trichotomy`, `erratum_appendixB3_factor_counterexample` |
| [`SymmetricEquilibria.lean`](Papers/arxiv_2403_16905/SymmetricEquilibria.lean) | Sec. 4.1.1 Thm. 2 (`p_unstab^{ZK}`), Sec. 4.1.2 Prop. 5 (`p_up`) | `zkEquilibrium`, `zkEquilibrium_spec`, `fixedPoints_oneCollisionMap_symm_nonneg`, `zkJacobianMatrix_stability_ineq`, `zkEquilibrium_unstable`, `not_isLyapunovStableNonneg_flatFixedPlus`, `exists_pos_fixedPt_iff_lyapunovStable_flatFixedMinus`, `upperBoundaryFixedPt`, `upperBoundaryFixedPt_two_step_escape`, `erratum_thm2_no_flat_fixed_points_counterexample`, `erratum_thm2_flatFixedPlus_unstable_counterexample` |
| [`LowEnergyDerivation.lean`](Papers/arxiv_2403_16905/LowEnergyDerivation.lean) | Sec. 5.1 low-energy limit `b → 0⁺`, Def. 6 | `lowEnergyDimMap`, `tendsto_oneCollisionMap_lowEnergy`, `tendsto_twoCollisionMap_lowEnergy`, `lowEnergyFstMap`, `lowEnergyMap`, `lowEnergyDimMap_eq_scale_lowEnergyMap` |
| [`LowEnergyLimit.lean`](Papers/arxiv_2403_16905/LowEnergyLimit.lean) | Sec. 5.2 Thm. 3, Rmk. 8–9 | `lowEnergyFixedMinus`, `lowEnergyFixedPlus`, `lowEnergyRateConst`, `lowEnergyMap_dynamics`, `lowEnergyMap_mapsTo_vertical_minus`, `lowEnergyMap_mapsTo_vertical_plus`, `lowEnergyMap_snd_tendsto_atTop_of_one_lt`, `lowEnergyRateConst_lt_one_of_sq_lt`, `lowEnergyMap_escapes_of_gt_fixedPlus`, `erratum_thm3_initial_interval_counterexample` |
