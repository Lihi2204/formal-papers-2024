# Formalization of `arXiv:2402.13803v2`: *Collapse of inelastic hard spheres in dimension $d \geq 2$*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Collapse of inelastic hard spheres in dimension $d \geq 2$* by Théophile Dolmaire and Juan J. L. Velázquez (`arXiv:2402.13803v2`, DOI `10.1007/s00332-024-10082-y`).

## Source & Attribution

- **Title**: *Collapse of inelastic hard spheres in dimension $d \geq 2$*
- **Author(s)**: Théophile Dolmaire, Juan J. L. Velázquez
- **Copyright**: Copyright © 2024 Théophile Dolmaire, Juan J. L. Velázquez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.13803 (`arXiv:2402.13803v2`); DOI: https://doi.org/10.1007/s00332-024-10082-y (published in *Journal of Nonlinear Science*, Springer).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, and appendix results in `main.tex` (`arXiv:2402.13803v2`) are formalized in `Papers/arxiv_2402_13803/` strictly inside `namespace Papers.arxiv_2402_13803` using canonical `Mathlib` Euclidean inner product spaces (`EuclideanSpace ℝ (Fin d)`), matrices, polynomials, and asymptotic filters. Every declaration builds under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Four statement discrepancies in `arXiv:2402.13803v2` are accompanied by compiling counterexamples and sharp repaired formulations in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2402_13803/Errata.lean), and minor proof and notation adjustments are summarized in [Formalization Notes](#formalization-notes).

## Module Overview

### Section 2 — Hard-Sphere Dynamics and Single-Collision Reduction
- [`Model.lean`](Papers/arxiv_2402_13803/Model.lean): Unordered particle pairs `Pair`, three-particle states `ThreeBodyState d`, hard-sphere phase space `phaseSpace d`, and interior `phaseInterior d`.
- [`CollisionDynamics.lean`](Papers/arxiv_2402_13803/CollisionDynamics.lean): Contact vectors `contactDir`, normal/tangential velocity decomposition (`normalVel`, `tangVel`), `freeFlow`, `binaryCollision`, and kinetic-energy dissipation (`totalKineticEnergy_binaryCollision`, Lemma 1).
- [`HardSphereFlow.lean`](Papers/arxiv_2402_13803/HardSphereFlow.lean): Continuous-time three-body flow `IsHardSphereFlowOn` / `IsHardSphereFlowFrom`, energy monotonicity, velocity bounds, relabeling symmetry, and trajectory uniqueness.
- [`CollisionState.lean`](Papers/arxiv_2402_13803/CollisionState.lean): Reduced `(4d - 1)`-dimensional `CollisionState d`, Zhou–Kadanoff parameter `zkParam`, next-collision condition `IsNextCollision02`, and `collisionTime` estimates.
- [`CollisionMap.lean`](Papers/arxiv_2402_13803/CollisionMap.lean): Single-collision map `collisionMap`, `nextSep`, and colliding/spectator identities (`collisionMap_eta₁_collSpec`, `collisionMap_normSq_vel₁`).
- [`CollisionBridge.lean`](Papers/arxiv_2402_13803/CollisionBridge.lean): Equivalence bridge (`CollisionState.ofState` / `toState`, `flowStep_eq_collisionMap`) and 2D benchmark witness `witnessState2D`.

### Section 3 — General Collapse Properties and Asymptotic Regimes
- [`GeneralCollapse.lean`](Papers/arxiv_2402_13803/GeneralCollapse.lean): `IsInelasticCollapse`, summable collision intervals (Proposition 1), limiting contact geometry (Proposition 2), counting functions `countingFun`, maximal gaps `HasFiniteMaxGap`, square-summability of normal velocities (Proposition 3), and the singularity-order dichotomy (`collapse_order_classification`).
- [`AsymptoticComparison.lean`](Papers/arxiv_2402_13803/AsymptoticComparison.lean): Consecutive `(0, 1) → (0, 2)` subsequence bridge and Proposition 4 estimates for `τ_n`, `d_n`, `d'_n`, `η_{1,n}'`, `η_{2,n}'`.
- [`AsymptoticComparisonVel.lean`](Papers/arxiv_2402_13803/AsymptoticComparisonVel.lean): Proposition 4 estimates for `ω_i' - ω_i`, `W_i^⊥' - W_i^⊥`, repaired sharp exclusion `not_tang₂_isBigO_neg_eta₂` / `not_tang₂_isLittleO_neg_eta₂`, and second-order normal-velocity remainders.
- [`AsymptoticRegimes.lean`](Papers/arxiv_2402_13803/AsymptoticRegimes.lean): Section 3.3.2 non-vanishing regime (Proposition 5: `asymptotic_comparison_nonvanishing`, `asymptotic_comparison_nonvanishing_consecutive012`), Section 3.3.3 `τ ≪ η` approximations, and Section 3.3.4 Zhou–Kadanoff regime characterization (`IsZKRegime`).

### Section 4 — Nearly-Linear Collapse and Open Stable Initial Data
- [`NearlyLinearCollapse.lean`](Papers/arxiv_2402_13803/NearlyLinearCollapse.lean): `IsNearlyLinearCollapse`, limiting geometry (Proposition 6: `neg_inner_limit_ge`), exponential decay of normal velocities (Proposition 7: `exponential_decay_normalVel`), and convergence of tangential and relative velocities (Proposition 8).
- [`ZhouKadanoffThresholds.lean`](Papers/arxiv_2402_13803/ZhouKadanoffThresholds.lean): `2 × 2` limiting matrix `linearCollapseMat`, critical thresholds `rExist = 7 - 4√3` and `rStabi = 9 - 4√5`, and stability curve `zkStabilityCurve`.
- [`ZKRecurrence.lean`](Papers/arxiv_2402_13803/ZKRecurrence.lean): Homography fixed-point setup (`zkAlpha`, `zkPhiMinus`) and bootstrap constants (`zkDelta₁`–`zkDelta₅`, `zkCη`, `zkH₄`, `zkH₅`, `zkV₀`, `zkV₁`, `zkDeltaX`, `zkX₀Bound`, `zkDeltaTheta`, `zkZetaBar`, `zkSepBar`, `zkEtaBar`).
- [`ZKStep.lean`](Papers/arxiv_2402_13803/ZKStep.lean): Colliding/spectator discrete map `zkStep`, `zkStateSeq`, `ZKInitCond`, `ZKStepInv`, and one-step bootstrap bounds.
- [`ZKStepInduction.lean`](Papers/arxiv_2402_13803/ZKStepInduction.lean): Inductive invariance `ZKStepInv_forall`, orbit admissibility, and geometric contraction of normal speeds and `zkParam`.
- [`ZKOrbit.lean`](Papers/arxiv_2402_13803/ZKOrbit.lean): Galilean shift covariance, continuous-time collapse trajectory `zkTraj`, `isNearlyLinearCollapse_zkTraj`, and pre-collisional entry gluing `exists_isHardSphereFlowFrom_of_preCollision_zkInitCond`.
- [`StableCollapseSet.lean`](Papers/arxiv_2402_13803/StableCollapseSet.lean): First-hit time `firstHitTime01`, explicit open set `stableZKCollapseSet`, positive Lebesgue measure `stableZKCollapseSet_volume_pos`, and Theorem 1 (`stable_nearly_linear_collapse_open_set`).

### Section 5 & Appendix A — Triangular Collapse and Spectrum of $\overline{\mathfrak{A}}_\infty$
- [`TriangularCollapse.lean`](Papers/arxiv_2402_13803/TriangularCollapse.lean): `IsTriangularCollapse`, equilateral geometry (Proposition 9), ambient dimension bound `2 ≤ d`, eventual 3-periodic order (Theorem 2: `eventually_periodic_order`), complete dichotomy `eventually_periodic_two_or_three`, unconditional `IsInelasticCollapse.hasFiniteMaxGaps` and normal-velocity square-summability (Proposition 10), cycle velocity operator convergence (`exists_relabeled_cycle_evolution`), and dynamical non-existence `not_isTriangularCollapse`.
- [`LimitingMatrix.lean`](Papers/arxiv_2402_13803/LimitingMatrix.lean): Collision matrices `collisionMatrix{A,B,C}`, `limitingVelocityOp`, invariant subspaces `orthSubspace` and `planeSpanSubspace` (Proposition 11), coherent equilateral basis `equilateralPlaneBasis`, and `4 × 4` matrix `restrictedLimitingMat`.
- [`LimitingCubic.lean`](Papers/arxiv_2402_13803/LimitingCubic.lean): Characteristic polynomial factorization (`charpoly_restrictedLimitingMat`), cubic factor `limitingCubicPoly`, reciprocity, real root localization, and Viète root bounds (Section 5.3 & Appendix A).
- [`LimitingMatrixSpectrum.lean`](Papers/arxiv_2402_13803/LimitingMatrixSpectrum.lean): Theorem 3 full spectral characterization (distinct eigenvalues, open-unit-disk gap, simple eigenspaces, `1`-eigenspace `eigenspace_restrictedLimitingOp_one`) and admissible pre-collisional cones `admissibleCone₁`, `admissibleCone₂`.

### Counterexample Witnesses
- [`Errata.lean`](Papers/arxiv_2402_13803/Errata.lean): Machine-checked counterexamples on canonical three-particle states and equilateral configurations for the four statement discrepancies catalogued in [Formalization Notes](#formalization-notes).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2402_13803
lake exe axioms --module Papers.arxiv_2402_13803
```

## Formalization Notes

### Statement Discrepancies and Sharp Repairs (`arXiv:2402.13803v2`)

This section records four statement discrepancies identified during the Lean 4 formalization of Théophile Dolmaire and Juan J. L. Velázquez, *Collapse of inelastic hard spheres in dimension $d \geq 2$* (`arXiv:2402.13803v2`). Each item is paired with a compiling counterexample in [`Errata.lean`](Papers/arxiv_2402_13803/Errata.lean) satisfying the standing and local assumptions of `arXiv:2402.13803v2`, together with the sharp repaired statement verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Proposition 4: Unguarded Exclusion of $|W_{2,n}^\perp| = \mathcal{O}(-\eta_{2,n})$

- **Compiled location**: Section 3.3, Proposition 4 (tangential-velocity exclusion; `main.tex`, lines 754–757).
- **Printed statement**: Under the general hypotheses of Proposition 4 (infinitely many consecutive `(0, 1)`, `(0, 2)` collisions and finite maximal gaps of types `(0, 1)` and `(0, 2)`), the proposition rules out $|W_{2,n}^\perp| = o(-\eta_{2,n})$ and $|W_{2,n}^\perp| = \mathcal{O}(-\eta_{2,n})$.
- **Discrepancy**: In a purely collinear collapse where both relative velocities vanish and the Zhou–Kadanoff parameter satisfies $\zeta_n = 0$, the tangential velocity $W_{2,n}^\perp$ is identically $0$, so both $|W_{2,n}^\perp| = o(-\eta_{2,n})$ and $|W_{2,n}^\perp| = \mathcal{O}(-\eta_{2,n})$ hold.
- **Lean counterexample**: `Papers.arxiv_2402_13803.counterexample_prop3_3_tangVel_not_bigO` in [`Errata.lean`](Papers/arxiv_2402_13803/Errata.lean) constructs an explicit two-dimensional self-similar collinear collapse `collinearCollapseTraj` at $r = 1/20$ and $\tau^* = 16/11$ satisfying `IsInelasticCollapse`, `HasFiniteMaxGap` for `(0, 1)` and `(0, 2)`, and alternating `(0, 1) → (0, 2)` collisions, along which `tang₂ = 0`.
- **Sharp repair**: `IsInelasticCollapse.not_tang₂_isBigO_neg_eta₂` and `IsInelasticCollapse.not_tang₂_isLittleO_neg_eta₂` in [`AsymptoticComparisonVel.lean`](Papers/arxiv_2402_13803/AsymptoticComparisonVel.lean) establish the exclusion under the sharp assumption `¬ Tendsto vel₂ 0 ∨ ¬ Tendsto zkParam 0` (also holding whenever the limiting contact directions are non-collinear).

---

### 2. Theorem 1: Reversed Stability Inequality on $-\cos\theta_0$

- **Compiled location**: Section 4.3, Theorem 1 (stability condition on $-\cos\theta_0$; `main.tex`, lines 1180–1187).
- **Printed statement**: For $0 < r < r_{\mathrm{stabi}} = 9 - 4\sqrt{5}$ and $\theta_0 \in (\pi/2, \pi]$, Theorem 1 assumes
  $$0 < -\cos\theta_0 < \frac{2 r^{1/3}(1 + r^{1/3})}{1 + r}.$$
- **Discrepancy**: Both Zhou and Kadanoff's stability criterion recalled in Section 4.2 (`main.tex`, line 1117) and the fixed-point stability estimates in the proof of Theorem 1 require the opposite strict lower bound
  $$\frac{2 r^{1/3}(1 + r^{1/3})}{1 + r} < -\cos\theta_0 \le 1.$$
  Moreover, along any eventually alternating collapse, the limiting angle satisfies $-\cos\overline{\theta} \ge \frac{4\sqrt{r}}{1+r} > \frac{2r^{1/3}(1+r^{1/3})}{1+r}$ for $0 < r < r_{\mathrm{stabi}}$, so no collapsing trajectory can reach angles below the Zhou–Kadanoff curve.
- **Lean counterexample**: `Papers.arxiv_2402_13803.four_mul_sqrt_div_le_neg_inner_of_alternating_collapse` and `Papers.arxiv_2402_13803.counterexample_thm4_1_reversed_theta_bound` in [`Errata.lean`](Papers/arxiv_2402_13803/Errata.lean) prove for every $d \ge 2$ at $r = 1/20$, $\theta_0 = \arccos(-2\sqrt{r}/(1+r))$, and $\delta_\theta = \sqrt{r}/(1+r)$ that all printed inequalities hold (and $\theta_0$ is realized by unit vectors in $\mathbb{R}^d$), yet no eventually alternating collapse satisfies $|-\cos\overline{\theta} - (-\cos\theta_0)| \le \delta_\theta$.
- **Sharp repair**: `Papers.arxiv_2402_13803.stable_nearly_linear_collapse_open_set` in [`StableCollapseSet.lean`](Papers/arxiv_2402_13803/StableCollapseSet.lean) establishes Theorem 1 under `zkStabilityCurve r < -Real.cos θ₀`.

---

### 3. Theorem 3: Orientation Sign of the Basis Vector $\omega_{2,\infty}^\perp$

- **Compiled location**: Section 5.4, Theorem 3 (matrix representation $\overline{\mathfrak{A}}_\infty$ and $1$-eigenspace; `main.tex`, lines 1936–1944 and 1972).
- **Printed statement**: For the orthonormal bases $\{\omega_{1,\infty}, \omega_{1,\infty}^\perp\}$ and $\{\omega_{2,\infty}, \omega_{2,\infty}^\perp\}$ of $\mathrm{span}(\omega_{1,\infty}, \omega_{2,\infty})$, Theorem 3 states both $\omega_{1,\infty}^\perp \cdot \omega_{2,\infty} > 0$ and $\omega_{2,\infty}^\perp \cdot \omega_{1,\infty} > 0$ alongside the displayed $4 \times 4$ matrix representation $\overline{\mathfrak{A}}_\infty$ and the $1$-eigenspace $\mathrm{span}((0, 1, 0, 1))$.
- **Discrepancy**: In an equilateral limit configuration where $\omega_{1,\infty} \cdot \omega_{2,\infty} = 1/2$ and $\omega_{1,\infty}^\perp \cdot \omega_{2,\infty} = +\sqrt{3}/2$, the displayed matrix entries of $\overline{\mathfrak{A}}_\infty$ and the $(0, 1, 0, 1)$ eigenvector correspond to $\omega_{2,\infty}^\perp$ oriented with $\omega_{2,\infty}^\perp \cdot \omega_{1,\infty} = -\sqrt{3}/2 < 0$ (rotating $\omega_{1,\infty}^\perp$ into $\omega_{2,\infty}^\perp$ by $+\pi/3$). With $\omega_{2,\infty}^\perp \cdot \omega_{1,\infty} > 0$, the sign of the fourth column/row changes and $(0, 1, 0, 1)$ is no longer fixed by $\overline{\mathfrak{A}}_\infty$.
- **Lean counterexample**: `Papers.arxiv_2402_13803.counterexample_thm3_5_pos_inner_basis` in [`Errata.lean`](Papers/arxiv_2402_13803/Errata.lean) verifies this on the explicit equilateral pair `(equilateralUnit₁, equilateralUnit₂)` in $\mathbb{R}^2$ at $r = 1/2$ using the unique unit vector satisfying $\omega_{2,\infty}^\perp \cdot \omega_{1,\infty} > 0$.
- **Sharp repair**: `Papers.arxiv_2402_13803.exists_coherentEquilateralBasis`, `equilateralPlaneBasis`, `toMatrix_restrictedLimitingOp` ([`LimitingMatrix.lean`](Papers/arxiv_2402_13803/LimitingMatrix.lean)), and `eigenspace_restrictedLimitingOp_one` ([`LimitingMatrixSpectrum.lean`](Papers/arxiv_2402_13803/LimitingMatrixSpectrum.lean)) establish the exact matrix representation and $1$-eigenspace with $\omega_{2,\infty}^\perp \cdot \omega_{1,\infty} = -\sqrt{3}/2 < 0$.

---

### 4. Section 4.3, Eq. (4.12): Coefficient $\frac{(1+r)^2}{2}$ vs $\frac{(1+r)^2}{4}$ in $|W_{c,n+1}|^2$

- **Compiled location**: Section 4.3, Eq. (4.12) (`main.tex`, line 1317).
- **Printed statement**: The expansion of $|W_{c,n+1}|^2 = |W_{s,n} - \frac{1+r}{2}(W_{c,n} \cdot \omega_{c,n+1})\omega_{c,n+1}|^2$ displays the third term as $\frac{(1+r)^2}{2}(W_{c,n} \cdot \omega_{c,n+1})^2$.
- **Discrepancy**: Expanding the squared norm gives the coefficient $\frac{(1+r)^2}{4}(W_{c,n} \cdot \omega_{c,n+1})^2$ rather than $\frac{(1+r)^2}{2}(W_{c,n} \cdot \omega_{c,n+1})^2$.
- **Lean counterexample**: `Papers.arxiv_2402_13803.counterexample_eq4_12_normSq_vel₁_coeff` in [`Errata.lean`](Papers/arxiv_2402_13803/Errata.lean) exhibits the inequality on the two-dimensional admissible collision state `witnessState2D` at $r = 1/2$.
- **Sharp repair**: `Papers.arxiv_2402_13803.collisionMap_normSq_vel₁` in [`CollisionMap.lean`](Papers/arxiv_2402_13803/CollisionMap.lean) proves the exact identity with `(1 + r) ^ 2 / 4`.

---

### Additional Proof and Notation Notes

- **Proposition 5 (Section 3.3.2)**: The proof of $d'_n = \mathcal{O}(\eta_{1,n}\tau_n)$ requires $-\eta_{2,n} = \mathcal{O}(\eta_{1,n})$, which is supplied unconditionally in [`AsymptoticRegimes.lean`](Papers/arxiv_2402_13803/AsymptoticRegimes.lean) via `eventually_prev_p02`, `neg_eta₂_le_of_prev_p02`, and `not_isTriangularCollapse`.
- **Theorem 1 bootstrap constants**: Internal bootstrap-constant adjustments in the proof of Theorem 1 are formalized in [`ZKRecurrence.lean`](Papers/arxiv_2402_13803/ZKRecurrence.lean) and [`ZKStepInduction.lean`](Papers/arxiv_2402_13803/ZKStepInduction.lean).
- **Triangular collapse non-existence**: Proposition 9, Theorem 2, and Proposition 10 are proved directly from `IsTriangularCollapse` in [`TriangularCollapse.lean`](Papers/arxiv_2402_13803/TriangularCollapse.lean) prior to deriving dynamical impossibility (`not_isTriangularCollapse`).
- **Minor typographical slips**: Isolated index and sign slips inside proofs and remarks of `main.tex` (lines 294, 550, 821, 834, 838, 1750, and 1995) are handled directly in the corresponding Lean proofs.
