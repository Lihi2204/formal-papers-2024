# Formalization of *On the phenomenon of topological chaos and statistical triviality* (`arXiv:2408.00285`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All compiled mathematical statements in `main.tex` (`arXiv:2408.00285`, published in *Journal of Mathematical Analysis and Applications*, 2025, DOI `10.1016/j.jmaa.2025.129229`) have been verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Below are the three mathematical statement discrepancies identified against the literal compiled TeX, together with compiling Lean counterexamples and adjusted formulations.

---

### 1. Literal Clause (3) in the Minimal Attracting Center Definition (`main.tex`, Section 2.1, lines 331–342)

- **Source statement**: Clause (3) defines an attracting center $C$ to be minimal if *(1) it is compact, (2) $\phi_t(C) = C$ for all $t \in \mathbb{R}$, and (3) there is no proper subset of $C$ satisfying both (1) and (2)*.
- **Note**: For every nonempty subset $C \subseteq M$, the empty set $\emptyset \subsetneq C$ is compact and satisfies $\phi_t(\emptyset) = \emptyset$ for all $t \in \mathbb{R}$. Consequently, no subset $C$ of any nonempty compact Riemannian manifold satisfies literal clause (3), contradicting Lemma 2.3 (Section 2.1, `main.tex` lines 347–350).
- **Lean counterexamples**:
  - `Papers.arxiv_2408_00285.not_isLiteralMinimalAttractingCenter_of_nonempty` (`Defs.lean`): no subset $C$ of a nonempty pseudometric space satisfies `IsLiteralMinimalAttractingCenter`.
  - `Papers.arxiv_2408_00285.not_isLiteralMinimalAttractingCenter_univ_unitAddCircleRotFlow` paired with `ergodicSupportClosure_unitAddCircleRotFlow` and `isMinimalAttractingCenter_univ_unitAddCircleRotFlow` (`Defs.lean`, `AttractingCenter.lean`): on `UnitAddCircle` under the smooth unit-speed rotation flow, $\overline{\bigcup_{\mu \in \mathcal{M}_{\mathrm{erg},\phi}} \mathrm{supp}(\mu)} = \mathbb{T}$ fails the literal clause while satisfying the amended definition.
  - `Papers.arxiv_2408_00285.not_isLiteralMinimalAttractingCenter_stepOneVectorField` paired with `isMinimalAttractingCenter_stepOneVectorField` (`MainTheorem.lean`): on the 5-dimensional compact connected smooth Riemannian manifold `SuspensionManifold` with the $C^\infty$ flow of `stepOneVectorField`, $\{p\}$ is the closure of ergodic supports yet fails literal clause (3).
- **Formalization**: Require in clause (3) that no proper subset $C' \subsetneq C$ is **an attracting center** satisfying (1) and (2) (`IsMinimalAttractingCenter` in `Defs.lean`), matching Beboutov–Stepanov and Zhou (`isMinimalAttractingCenter_iff_eq_ergodicSupportClosure` in `AttractingCenter.lean`).

---

### 2. Unpunctured Origin in Conditions (1) and (3) for $\beta^\theta$ (`main.tex`, Section 3, Step 2, lines 673–685)

- **Source statement**: Lines 673–685 specify a family of smooth functions $\beta^\theta : \mathbb{R} \to \mathbb{R}$ ($\theta \in (0, 1)$) satisfying simultaneously *(1) $\beta^\theta(\tau) < \tau^2$ for $\tau \in (-\theta/2, \theta/2)$*, *(2) $\beta^\theta(\tau) = 0 \iff \tau = 0$*, and *(3) $\beta^{\theta_1}(\tau) < \beta^{\theta_2}(\tau)$ for all $\theta_1 < \theta_2$ and $\tau \in (-\theta_1/2, \theta_1/2)$*.
- **Note**: Because $0 \in (-\theta/2, \theta/2)$ for every $\theta > 0$, condition (2) forces $\beta^\theta(0) = 0$, which contradicts both condition (1) ($0 < 0^2$) and condition (3) ($0 < 0$) at $\tau = 0$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2408_00285.not_exists_stepTwoBetaFamily_literal` (`MainTheorem.lean`): proves that no family $\beta : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ satisfying condition (2) on $(0, 1)$ can satisfy either literal condition (1) or literal condition (3).
  - `Papers.arxiv_2408_00285.stepTwoBetaRepaired` and `exists_stepTwoBetaFamily_repaired` (`MainTheorem.lean`): construct an explicit $C^\infty$ family satisfying the sharp punctured-interval repair ($\tau \in (-\theta/2, \theta/2) \setminus \{0\}$ and $\tau \in (-\theta_1/2, \theta_1/2) \setminus \{0\}$) together with exterior normalization $\beta^\theta = 1$ off $(-\theta, \theta)$, the zero locus characterization, and $\lim_{\theta \to 0^+} \beta^\theta(\tau) = 1$ for all $\tau \ne 0$.

---

### 3. Dimension Claim for the 1-Parameter Curve $\mathcal{A}(X) = \mathcal{A}_2(X) \cup \{X\}$ (`main.tex`, Section 3, Step 2, lines 686–712)

- **Source statement**: After proving $\dim \mathcal{A}_1(X) = \infty$ via the linearly independent sequence $Y_2, Y_4, Y_6, \dots \in \mathcal{A}_1(X)$ (lines 645–672), lines 698–712 form the 1-parameter subset $\mathcal{A}_2(X) = \{Y^\theta \mid \theta \in (0, 1)\}$ and state that $\mathcal{A}(X) = \mathcal{A}_2(X) \cup \{X\}$ is a connected set of infinite dimension.
- **Note**: A continuous injective 1-parameter curve $\gamma : [0, 1] \to \mathcal{X}^r(M)$ into a Hausdorff space (and hence any half-open arc $\gamma([0, 1))$) has topological covering dimension at most $1$, not infinite dimension.
- **Counterexample and formalization**:
  - `Papers.arxiv_2408_00285.coveringDim_continuousOn_injOn_Ico_le_one` (`MainTheorem.lean`): proves `coveringDim ↥(γ '' Ico 0 1) ≤ 1` (`≠ ⊤`) for any continuous injective map $\gamma$ on $[0, 1]$ into a Hausdorff topological space.
  - `Papers.arxiv_2408_00285.coveringDim_twoPointCurve_mainChaoticFamily_le_one` (`MainTheorem.lean`): exhibits an explicit connected 1-parameter curve $t \mapsto (1 - t) Y_2 + t Y_4$ ($t \in [0, 1)$) inside $\mathcal{T}^r(\Omega)$ having covering dimension at most $1$.
  - **Formalization**: Use the convex hull $\mathcal{A}^r = \mathrm{conv}\{Y_{2(k+1)} \mid k \in \mathbb{N}\}$ (`connectedChaoticFamily` / `mainChaoticFamily r`) or the convex dominated-multiplier cone $\mathcal{A}_1^r$ (`dominatedMultiplierFamily` / `mainConeChaoticFamily r`) inside $\mathcal{A}_1(X) \subseteq \mathcal{T}^r(\Omega)$, both of which are connected, contain arbitrary finite-dimensional simplices of linearly independent fields, and satisfy `coveringDim = ⊤` as well as infinite-dimensional linear span (`ConnectedFamily.lean`, `MainTheorem.lean`).

## Source & Attribution

- **Title**: *On the phenomenon of topological chaos and statistical triviality*
- **Author(s)**: Chao Liang, Xiankun Ren, Wenxiang Sun, Edson Vargas
- **Copyright**: Copyright © 2025 Chao Liang, Xiankun Ren, Wenxiang Sun, Edson Vargas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.00285 (`arXiv:2408.00285v1`); DOI: https://doi.org/10.1016/j.jmaa.2025.129229; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview and Scope

This Lean 4 formalization establishes all mathematical definitions, lemmas, propositions, claims, and theorems compiled in `main.tex` (`arXiv:2408.00285`), strictly inside `namespace Papers.arxiv_2408_00285` and verified solely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or sorrys.

**Main result (`main_theorem`, `main_theorem_riemannian`, `mainTheorem_on_suspensionManifold`)**: There exists a 5-dimensional compact connected boundaryless smooth Riemannian manifold $\Omega$ (`SuspensionManifold`) such that for every regularity order $r \in \{1, 2, \dots, +\infty\}$ (`1 ≤ r` in `ℕ∞`), there exists a subset $\mathcal{A}^r \subseteq \mathcal{T}^r(\Omega)$ (`mainChaoticFamily r`) of $C^r$ vector fields satisfying:
1. Every $Y \in \mathcal{A}^r$ induces a global flow that is topologically chaotic (admits a dense orbit) and statistically trivial (has a unique fixed point $p$ with $\mathcal{M}_{\mathrm{erg}, \phi_Y} = \{\delta_p\}$).
2. Under the canonical compact-derivative $C^r$ vector-bundle section topology (`canonicalTopology`), $\mathcal{A}^r$ is connected, has infinite Lebesgue covering dimension (`coveringDim ↥𝒜 = ⊤`), and spans an infinite-dimensional real subspace (`¬ FiniteDimensional ℝ (Submodule.span ℝ 𝒜)`).

### Formalization Notes

- **Step 1 base diffeomorphism (`SuspensionConstruction.lean`)**: Section 3, Step 1 constructs its general ergodic disintegration and return-time divergence criterion (`ergodicFlowMeasures_eq_singleton_dirac_of_lintegral_returnTime_eq_top`) for any minimal smooth diffeomorphism on a compact infinite manifold, and instantiates the 5-dimensional Riemannian suspension manifold `SuspensionManifold` (`SmoothMappingTorus` over `UnitAddTorus (Fin 4)` via the non-resonant Liouville translation `liouvilleTranslationDiffeomorph 4 ∞`). This supplies the smooth minimal 5-dimensional Riemannian suspension required by Theorem 1.2 directly under standard Lean axioms, without needing positive topological entropy of Herman's $SL(2, \mathbb{R})/\Gamma$ diffeomorphism (whose entropy is not used in proving $\mathcal{A}^r \subseteq \mathcal{T}^r(\Omega)$).
- **Uniform ball measure bound (`MinimalBallBound.lean`)**: `exists_pos_nat_ball_measure_ge_of_minimal` establishes the positive lower bound $1 / L(\varepsilon) \le \mu(B(x, \varepsilon))$ uniformly over all $f$-invariant Borel probability measures $\mu$ as well as $x \in M$, matching the uniform application across ergodic measures in Step 1.
- **Attracting-center radius limit (`Defs.lean`)**: Since $B(C, \delta) = \emptyset$ for $\delta \le 0$, the limit $\lim_{\delta \to 0}$ in the definition of attracting center (`IsAttractingCenter`) is taken as the right-hand limit along positive radii (`𝓝[>] 0`).
- **Statement discrepancies (`## Formalization Notes`)**: Three literal statement issues in `main.tex` (clause (3) of minimal attracting center in Section 2.1, the unpunctured $\tau = 0$ domain of $\beta^\theta$ in Step 2, and the dimension claim for the 1-parameter curve $\mathcal{A}_2(X) \cup \{X\}$) are documented with compiling Lean counterexamples and adjusted formulations in `## Formalization Notes`.

---

## Module Map

| Module | Summary | Source Correspondence |
|:--- |:--- |:--- |
| `Papers/arxiv-2408.00285.lean` | Umbrella re-exporting all formalization submodules | Full paper (`arXiv:2408.00285`) |
| `Papers/arxiv-2408.00285/Defs.lean` | Continuous/$C^r$ flows, invariant & ergodic measures, Def 1.1 (`IsTopChaoticStatTrivial`), $\mathcal{T}^r(M)$, `canonicalTopology`, attracting centers, reparameterization cocycles | Section 1 (`def.top chaos and stat trivial`), Section 2.1–2.2 |
| `Papers/arxiv-2408.00285/SmoothBump.lean` | Rapid-decay smooth radial cutoffs, smooth even-power radial cutoffs, linear independence, infinite covering dimension of convex hulls | Lemma 3.2 (`exifunofpr`), Section 3 Step 2 |
| `Papers/arxiv-2408.00285/MinimalBallBound.lean` | Uniform positive lower bounds on ball measures for minimal homeomorphisms, non-atomicity, minimal smooth translations on $\mathbb{T}^4$ | Lemma 3.1 (`lenth`), Section 3 Step 1 |
| `Papers/arxiv-2408.00285/AttractingCenter.lean` | Zhou's minimal attracting center characterization, Krein–Milman ergodic support conullness, Dirac equilibrium equivalence | Lemma 2.3 (`lem.zhou`), Section 3 Step 2 (`est1`) |
| `Papers/arxiv-2408.00285/TimeReparam.lean` | Rohlin's reparameterization cocycle, integral norm-ratio formula, ODE time-change for $\alpha \bullet X$, weighted invariant/ergodic measure densities | Lemma 2.4 (`lem:1`), Prop 2.5 (`pro:3`), Section 3 |
| `Papers/arxiv-2408.00285/ConnectedFamily.lean` | Normal-coordinate even-power vector fields $Y_{2(k+1)}$, hitting-time lower bound $> 2$, attracting-center transfer, `connectedChaoticFamily` & `dominatedMultiplierFamily` | Claims 3.4–3.5 (`claim. hit time `, `claim.attracting center`), Section 3 Step 2 |
| `Papers/arxiv-2408.00285/SuspensionConstruction.lean` | Suspension topology & time vector field, Condition (H), return time $\gamma$, ergodic disintegration, sufficiency criterion, 5D `SuspensionManifold` & `stepOneVectorField` | Lemma 3.3 (`sufficientcondition`), Section 3 Step 1 |
| `Papers/arxiv-2408.00285/MainTheorem.lean` | Assembly of Step 1 and Step 2 (`mainTheorem_on_suspensionManifold`, `main_theorem`), intended-domain instantiations, compiling formalization notes witnesses | Theorem 1.2, Section 2–3 |

---

## Main Theorems

| Paper Statement | Lean Declaration | Module |
|:--- |:--- |:--- |
| Definition 1.1 | `IsTopChaoticStatTrivial` | `Defs.lean` |
| Theorem 1.2 | `main_theorem`, `main_theorem_riemannian`, `mainTheorem_on_suspensionManifold` | `MainTheorem.lean` |
| Lemma 2.3 (Minimal attracting center) | `isMinimalAttractingCenter_iff_eq_ergodicSupportClosure` | `AttractingCenter.lean` |
| Lemma 2.4 (Rohlin cocycle) | `exists_isReparamCocycle_of_isFlowEquivalence` | `TimeReparam.lean` |
| Proposition 2.5 (Integral norm-ratio) | `reparam_eq_integral_norm_div_of_isNaturalTimeChangedFlow` | `TimeReparam.lean` |
| Lemma 3.1 (Minimal ball bound) | `exists_pos_nat_ball_measure_ge_of_minimal` | `MinimalBallBound.lean` |
| Lemma 3.2 (Rapid-decay radial cutoff) | `exists_contDiff_rapidDecayCutoff` | `SmoothBump.lean` |
| Lemma 3.3 (Suspension sufficiency) | `ergodicFlowMeasures_eq_singleton_dirac_of_lintegral_returnTime_eq_top` | `SuspensionConstruction.lean` |
| Step 1 chaotic flow | `isTopChaoticStatTrivial_stepOneVectorField` | `SuspensionConstruction.lean` |
| Claim 3.4 (Hitting-time bound) | `exists_inner_radius_frontier_hitting_time_gt_two_of_norm_le_sq` | `ConnectedFamily.lean` |
| Claim 3.5 (Attracting center transfer) | `isAttractingCenter_singleton_toFlow_smul` | `ConnectedFamily.lean` |
| Connected infinite-dimensional family | `exists_connected_infiniteDim_chaoticStatTrivial_of_smooth` | `ConnectedFamily.lean` |
