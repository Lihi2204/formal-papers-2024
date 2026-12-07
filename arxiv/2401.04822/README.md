# Formalization of *On minimizers in the liquid drop model* (`arXiv:2401.04822v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Otis Chodosh and Ian Ruohoniemi,
*On minimizers in the liquid drop model* (`arXiv:2401.04822v2`), organized under
`Papers/arxiv_2401_04822/` (`Papers.arxiv_2401_04822`). All declarations in
`OuterMinimizing.lean`, `SantaloEstimates.lean`, `CoulombVariation.lean`, and
`FirstVariation.lean` depend only on Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), while the regularity, continuation, and Minkowski-rigidity results in
`Roundness.lean` and `BindingEnergy.lean` additionally rely on three published external theorems
axiomatized in `PaperLib` (detailed in `## Axioms` below).

## Formalization Notes

Each note below records the exact source location, mathematical explanation, compiling Lean
witnesses (where applicable), and the corresponding formalized Lean theorems.

---

### 1. Missing Finite-Excess Hypothesis `$|\hat{\Omega} \setminus \Omega| < \infty$` in Outer-Minimality

1. **Source location**: `Chodosh_Ruohoniemi_-_Liquid_Drop.tex`,
   Section 3, line 357 (and Proposition 4, lines 360–364).
2. **Mathematical explanation**: Line 357 defines a measurable Caccioppoli set
   $\Omega \subseteq \mathbb{R}^3$ to be *outer-minimizing* if every measurable
   $\hat{\Omega} \supseteq \Omega$ satisfies $P(\Omega) \le P(\hat{\Omega})$, and *strictly
   outer-minimizing* if every measurable $\hat{\Omega} \supseteq \Omega$ with
   $P(\hat{\Omega}) \le P(\Omega)$ satisfies $|\hat{\Omega} \setminus \Omega| = 0$, without
   requiring $|\hat{\Omega} \setminus \Omega| < \infty$ (even though line 364 immediately writes
   $|\hat{\Omega}| = \frac{4}{3}\pi R^3(1 + \alpha^3)$ for a finite $\alpha \ge 0$, implicitly
   assuming $|\hat{\Omega}| < \infty$). Without finite excess volume, the ambient space
   $\hat{\Omega} = \mathbb{R}^3$ is measurable with $\Omega \subseteq \mathbb{R}^3$,
   $P(\mathbb{R}^3) = 0$, and $|\mathbb{R}^3 \setminus \Omega| = \infty$, whereas the
   three-dimensional De Giorgi isoperimetric inequality forces $P(\Omega) > 0$ whenever
   $0 < |\Omega| < \infty$; thus no measurable set of positive finite volume (not even a nonempty
   round ball of volume $\le 1$) satisfies the literal unrestricted definitions.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2401_04822/OuterMinimizing.lean`):
   - `Papers.arxiv_2401_04822.not_unrestricted_outerMinimizing_of_pos_volume`
   - `Papers.arxiv_2401_04822.not_unrestricted_outerMinimizing_ball`
   - `Papers.arxiv_2401_04822.not_unrestricted_outerMinimizing_closedBall_le_one`
4. **Sharp amended Lean theorems** (`Papers/arxiv_2401_04822/OuterMinimizing.lean`, using
   `TauCeti.PDE.IsOuterMinimizing` and `TauCeti.PDE.IsStrictlyOuterMinimizing` with
   `volume (F \ Ω) ≠ ⊤`):
   - `Papers.arxiv_2401_04822.isStrictlyOuterMinimizing_of_isLiquidDropMinimizer`
   - `Papers.arxiv_2401_04822.isOuterMinimizing_of_isLiquidDropMinimizer`
   - `Papers.arxiv_2401_04822.isStrictlyOuterMinimizing_of_liquidDropEnergy_eq`
   - `Papers.arxiv_2401_04822.isStrictlyOuterMinimizing_of_isLiquidDropMinimizer_radius`

---

### 2. Boundary Connectedness Without Domain Connectedness in Proposition 14

1. **Source location**: `Chodosh_Ruohoniemi_-_Liquid_Drop.tex`,
   Section 5, Proposition 14, lines 590–602.
2. **Mathematical explanation**: Proposition 14 states that if
   $\Omega \subseteq \mathbb{R}^3$ is a compact set with smooth boundary stationary with respect to
   $\mathcal{E}(\cdot)$ for variations fixing $|\Omega| = V \le \frac{4}{3}(10/3)^{1/2} \approx 2.43$,
   then $\partial\Omega$ is connected and has positive mean curvature $H_{\partial\Omega} > 0$.
   - The strict curvature bound $H_{\partial\Omega} > 0$ on $\partial\Omega$ (lines 594–599) and
     exterior connectedness $\mathbb{R}^3 \setminus \Omega$ connected (ruling out bounded open
     cavities $\Gamma \subseteq \mathbb{R}^3 \setminus \Omega$) hold **unconditionally** for all
     such stationary $\Omega$.
   - At $V = 0$, however, $\Omega = \emptyset$ satisfies every literal hypothesis of Proposition 14
     ($\emptyset$ is compact with smooth boundary, stationary under smooth
     ambient variations, and has $|\emptyset| = 0 \le \frac{4}{3}(10/3)^{1/2}$), yet
     $\partial\emptyset = \emptyset$ is not connected (`IsConnected` requires nonemptiness).
   - Furthermore, line 601 asserts purely topologically that if $\partial\Omega$ has more than one
     connected component, then some component $\Sigma$ bounds a bounded open component $\Gamma$ of
     $\mathbb{R}^3 \setminus \Omega$. On disconnected domains $\Omega$, this topological step fails:
     two strictly separated small closed balls $\Omega = \overline{B(c_1, r)} \cup \overline{B(c_2, r)}$
     with $0 < |\Omega| \le \frac{4}{3}(10/3)^{1/2}$ have smooth compact boundary, $H_{\partial\Omega} > 0$
     everywhere, and connected exterior $\mathbb{R}^3 \setminus \Omega$ (zero bounded open cavities),
     yet disconnected two-sphere boundary $\partial\Omega$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2401_04822/FirstVariation.lean` &
   `PaperLib/Geometry/SmoothBoundary/BoundaryConnected.lean`):
   - `Papers.arxiv_2401_04822.not_isConnected_frontier_empty_stationary` (satisfies all literal hypotheses of
     Proposition 14 at $\Omega = \emptyset$, $V = 0$, and refutes
     `IsConnected (frontier ∅)`)
   - `Papers.arxiv_2401_04822.exists_disconnected_frontier_of_strictlyMeanConvex_small_volume` and
     `TauCeti.PDE.not_isConnected_frontier_union_closedBalls` (refute the line 601 topological
     deduction on disconnected strictly mean-convex domains of positive volume $\le 2.43$)
4. **Sharp amended Lean theorems** (`Papers/arxiv_2401_04822/FirstVariation.lean`):
   - `Papers.arxiv_2401_04822.isStrictlyMeanConvex_of_stationary_le` (unconditional $H_{\partial\Omega} > 0$)
   - `Papers.arxiv_2401_04822.isConnected_compl_of_stationary_le` (unconditional connected exterior
     $\mathbb{R}^3 \setminus \Omega$)
   - `Papers.arxiv_2401_04822.isConnected_frontier_iff_isConnected_of_stationary_le` (unconditional
     equivalence `IsConnected (frontier Ω) ↔ IsConnected Ω`)
   - `Papers.arxiv_2401_04822.isConnected_frontier_and_isStrictlyMeanConvex_of_stationary_le` (sharp
     connected-droplet Proposition 14 under `IsConnected Ω`)

---

### 3. Degenerate Empty-Set Boundary Case (`$\Omega = \emptyset$`, `$V = 0$`) in Theorem 15 and Proposition 16

1. **Source location**: `Chodosh_Ruohoniemi_-_Liquid_Drop.tex`,
   Section 6, Theorem 15 (line 611) and Proposition 16 (line 616).
2. **Mathematical explanation**: In $\mathbb{R}^3$, $\Omega = \emptyset$ is compact,
   outer-minimizing, and has smooth empty boundary, attaining $0 = 0$ in the Minkowski inequality
   $(16\pi P(\Omega))^{1/2} \le \int_{\partial\Omega} H_{\partial\Omega}\,d\sigma$; however, every
   nonnegative-radius closed ball $\overline{B(c, R)}$ ($R \ge 0$) contains its center $c$ and is
   therefore nonempty ($\emptyset \neq \overline{B(c, R)}$). Similarly, in Proposition 16,
   at $V = 0$ the unique compact smooth-boundary minimizer
   is $\Omega = \emptyset$, which coincides up to null sets with the open radius-$0$ ball
   $B(c, 0) = \emptyset$ (and lines 621–629 divide by $|\Omega|$ and $P(\Omega)$, requiring
   $V > 0$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2401_04822/Roundness.lean` &
   `PaperLib/Geometry/Euclidean/SmoothBoundary/HuiskenMinkowski.lean`):
   - `Papers.arxiv_2401_04822.empty_minkowski_eq_and_not_closedBall`
   - `PaperLib.SmoothBoundary.minkowski_equality_empty` and
     `PaperLib.SmoothBoundary.not_exists_closedBall_pos_eq_empty`
4. **Sharp amended Lean theorems** (`Papers/arxiv_2401_04822/Roundness.lean`):
   - `Papers.arxiv_2401_04822.huisken_minkowski_inequality` (unconditional for all $\Omega$, including
     $\emptyset$)
   - `Papers.arxiv_2401_04822.huisken_minkowski_eq_iff_closedBall` (for `Ω.Nonempty`) and
     `Papers.arxiv_2401_04822.huisken_minkowski_eq_iff_empty_or_closedBall` (unconditional `↔` for all $\Omega$)
   - `Papers.arxiv_2401_04822.eq_closedBall_of_isLiquidDropMinimizer_of_minkowski` (literal `closedBall`
     equality for $0 < V \le 1$) and
     `Papers.arxiv_2401_04822.ae_eq_ball_of_isLiquidDropMinimizer_of_minkowski` (almost-everywhere `ball`
     equality for all $0 \le V \le 1$)

---

### 4. Missing Finite-Volume Hypothesis and Dilation Scale-Invariance Failure in Lemma 18

1. **Source location**: `Chodosh_Ruohoniemi_-_Liquid_Drop.tex`,
   Appendix B, Lemma 18, lines 730 and 734.
2. **Mathematical explanation**:
   - **Infinite-volume failure (line 730)**: Line 730 states
     $|\Omega|^3 \le \frac{27}{4 e_*^3} P(\Omega)^2 D(\Omega)$ for arbitrary measurable
     $\Omega \subseteq \mathbb{R}^3$ without requiring $|\Omega| < \infty$. For $\Omega = \mathbb{R}^3$,
     $|\mathbb{R}^3| = \infty$ and $P(\mathbb{R}^3) = 0$, so in $[0, \infty]$ the left-hand side is
     $\infty$ whereas the right-hand side is $0 \cdot \infty = 0$ under standard measure-theoretic
     extended-real arithmetic.
   - **Forward equality direction failure under dilation (line 734)**: Line 734 claims that equality
     holds in $|\Omega|^3 \le \frac{27}{4 e_*^3} P(\Omega)^2 D(\Omega)$ if and only if
     $\mathcal{E}(\Omega) = e_*|\Omega|$. Both $|\Omega|^3$ and $P(\Omega)^2 D(\Omega)$ scale as
     $r^9$ under positive dilation $\Omega \mapsto r\Omega$ ($r > 0$), so the cubic equality is
     scale-invariant, whereas $\mathcal{E}(r\Omega)/|r\Omega| = r^{-1} P(\Omega)/|\Omega| + r^2 D(\Omega)/|\Omega|$
     is strictly convex in $r$ and attains $e_*$ only at the unique virial scale where
     $P(r\Omega) = 2 D(r\Omega)$. Dilating any smooth $e_*$-minimizer $\Omega_*$ by $r = 2$ preserves
     cubic equality while strictly increasing specific energy $\mathcal{E}(2\Omega_*)/|2\Omega_*| > e_*$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2401_04822/BindingEnergy.lean`):
   - `Papers.arxiv_2401_04822.not_volume_pow_three_le_univ` (infinite-volume counterexample $\Omega = \mathbb{R}^3$)
   - `Papers.arxiv_2401_04822.exists_cubic_equality_and_liquidDropEnergyReal_ne` (smooth nonempty domain
     $\Omega = 2 \cdot \Omega_*$ attaining cubic equality with $\mathcal{E}(\Omega) \neq e_*|\Omega|$)
4. **Sharp amended Lean theorems** (`Papers/arxiv_2401_04822/BindingEnergy.lean`):
   - `Papers.arxiv_2401_04822.volume_pow_three_le_specificBindingEnergy`,
     `Papers.arxiv_2401_04822.mul_volume_pow_three_le_perimeter_sq_coulombEnergy`, and
     `Papers.arxiv_2401_04822.volume_real_pow_three_le_specificBindingEnergy` (valid for all measurable
     finite-volume sets)
   - `Papers.arxiv_2401_04822.volume_real_pow_three_eq_of_liquidDropEnergyReal_eq` (unconditional backward
     implication $\mathcal{E}(\Omega) = e_*|\Omega| \Rightarrow$ cubic equality)
   - `Papers.arxiv_2401_04822.volume_real_pow_three_eq_specificBindingEnergy_iff` (sharp `↔` up to positive
     dilation $r > 0$) and
     `Papers.arxiv_2401_04822.liquidDropEnergyReal_eq_specificBindingEnergy_mul_volume_real_iff` (sharp `↔`
     at unit scale via cubic equality + virial equipartition $P(\Omega) = 2 D(\Omega)$)

---

### 5. Numerical Decimal Approximation Typos (Lines 299 and 739)

1. **Source locations**:
   - Section 1, line 299: writes $V_N \le 8 \approx 2.38 V_*$. Since
     $V_* = 5 \frac{2 - 2^{2/3}}{2^{2/3} - 1} \in (3.51, 3.52)$, the true ratio is
     $8 / V_* \in (2.272, 2.280) \approx 2.28$ (not $2.38$).
   - Appendix B, Corollary 19, line 739: writes
     $e_* > (36\pi)^{1/3} \approx 3.836$, dropping $1$ in the units digit; in fact
     $(36\pi)^{1/3} = 4.83597586\ldots \approx 4.836$.
2. **Verified Lean bounds** (`Papers/arxiv_2401_04822/Roundness.lean` &
   `Papers/arxiv_2401_04822/BindingEnergy.lean`):
   - `Papers.arxiv_2401_04822.ballFissionMass_approx` (`ballFissionMass ∈ Set.Ioo 3.51 3.52`)
   - `Papers.arxiv_2401_04822.three_six_pi_rpow_lt_specificBindingEnergy`,
     `Papers.arxiv_2401_04822.three_six_pi_rpow_bounds` (`(36 * π) ^ (1 / 3) ∈ Set.Ioo 4.835 4.836`), and
     `Papers.arxiv_2401_04822.four_point_eight_three_five_lt_specificBindingEnergy` (`4.835 < e_*`)

## Source & Attribution

- **Title**: *On minimizers in the liquid drop model*
- **Author(s)**: Otis Chodosh, Ian Ruohoniemi
- **Copyright**: Copyright © 2024 Otis Chodosh, Ian Ruohoniemi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.04822 (`arXiv:2401.04822v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Architecture

The formalization builds directly on canonical `Mathlib` and `TauCeti` carriers
(`EuclideanSpace ℝ (Fin 3)`, `MeasureTheory.volume`, `TauCeti.perimeter`) across two shared
`PaperLib` topics and six paper-specific modules:

### Reusable `PaperLib/` Infrastructure

1. **`PaperLib/Analysis/Calculus/LiquidDrop/`**:
   - `Basic.lean`: `PaperLib.LiquidDrop.coulombInteraction`, `PaperLib.LiquidDrop.coulombEnergy`,
     `PaperLib.LiquidDrop.coulombEnergyReal`, `PaperLib.LiquidDrop.liquidDropEnergy`,
     `PaperLib.LiquidDrop.liquidDropEnergyReal`, translation/orthogonal invariance, positive
     dilation scaling, disjoint splitting, Riesz symmetric-decreasing ball rearrangement, and
     Lieb-type screening lower bounds.
   - `NewtonianBall.lean`: exact three-dimensional ball Coulomb energy `(16 * π ^ 2 / 15) * R ^ 5`,
     spherical profiles `PaperLib.LiquidDrop.ballRadiusOfVolume`,
     `PaperLib.LiquidDrop.ballPerimeterOfVolume`, `PaperLib.LiquidDrop.ballCoulombOfVolume`,
     `PaperLib.LiquidDrop.ballLiquidDropOfVolume`, critical mass `5 / 2`, symmetric fission mass
     `PaperLib.LiquidDrop.ballFissionMass`, and cubic interpolation inequalities.
   - `Variational.lean`: pointwise Newtonian potential `PaperLib.LiquidDrop.newtonianPotential`,
     exact interior and exterior ball formulas, bathtub bound `v_Ω(x) ≤ 2 * π * R ^ 2`, ground-state
     curve `PaperLib.LiquidDrop.liquidDropGroundState`, `PaperLib.LiquidDrop.IsLiquidDropMinimizer`,
     canonical open conjecture `PaperLib.LiquidDrop.LiquidDropConjecture : Prop`, and minimal
     specific binding energy `PaperLib.LiquidDrop.specificBindingEnergy`.
   - `RegularityExistence.lean`: continuity of `newtonianPotential` and `liquidDropGroundState`,
     `PaperLib.LiquidDrop.sphericalOptimalityThreshold`, virial equipartition on
     `(0, sphericalOptimalityThreshold)`, `V = 0` and super-fission sharpness witnesses, proved
     existence/compactness theorems (`frankNam_exists_isLiquidDropMinimizer`,
     `frankLieb_exists_specificBindingEnergy_minimizer`,
     `frankLieb_subfission_compactness_mod_translation`), and axiomatized published literature
     theorems for Bonacini–Cristoferi `C^∞` regularity and uniform quantitative ball stability under
     small isoperimetric deficit (yielding Knüpfer–Muratov small-volume uniqueness and
     Bonacini–Cristoferi local `L¹` ball uniqueness as derived corollaries).
2. **`PaperLib/Geometry/SmoothBoundary/` & `PaperLib/Geometry/Euclidean/SmoothBoundary/`**:
   - `Basic.lean`, `OuterMinimizing.lean`, `MeanCurvature.lean`, `Comparison.lean`,
     `BoundaryConnected.lean`, `FirstVariation.lean`, `Stationarity.lean`, `Santalo.lean`,
     `ChordSantalo.lean`, `ChordMoments.lean`, and
     `PaperLib/Geometry/Euclidean/SmoothBoundary/HuiskenMinkowski.lean`: smooth bounded and compact
     smooth-boundary domains (`TauCeti.PDE.IsCompactSmoothDomain`), outward/inward unit normals,
     surface Hausdorff measure, Gauss–Green theorem, De Giorgi perimeter identification, sum of
     principal curvatures `TauCeti.PDE.boundaryMeanCurvature`, sphere-touching comparison, exterior
     and boundary connectedness, surface divergence theorem, first variation of volume and perimeter,
     Lagrange-multiplier / CMC characterization, Santaló's kinematic formula and power-chord moments
     in `ℝⁿ` (`n ≥ 2`), and Huisken's Minkowski inequality (`PaperLib.SmoothBoundary`, via
     Agostiniani–Fogagnolo–Mazzieri 2022).

### `Papers/arxiv_2401_04822/` Paper Modules

| Module | Paper Sections & Results | Highlights |
|:--- |:--- |:--- |
| `OuterMinimizing.lean` | §2, §3: Eq. (6), Lemma 2, Lemma 3, Proposition 4 | Piecewise Newtonian ball potential, Riesz–Talenti bound, finite-excess sharpness counterexamples, derivative-free proof of conditional strict outer-minimality for `V ≤ 1` |
| `SantaloEstimates.lean` | §4, App. A: Eq. (10), Theorem 6 (Eqs. (11)–(12)), Theorem 8, Proposition 9, Corollary 10, Lemma 11, Lemma 12 | Standard Lean axioms Santaló kinematic pushforward, power-chord moments, strict bulk Coulomb bound, and sharp boundary Coulomb bound with `↔` closed-ball equality rigidity |
| `CoulombVariation.lean` | §5 Coulomb variation (Lemma 13) | Standard Lean axioms `C¹` first variation of `coulombEnergyReal` via smoothed-kernel Gauss–Green and Pohozaev–Coulomb identity `∫_{∂Ω} v_Ω ⟪x, ν_out⟫ dσ = 5 D(Ω)` |
| `FirstVariation.lean` | §5: Lemma 13, Proposition 14 | Standard Lean axioms Euler–Lagrange equation `H_{∂Ω} + v_Ω = 2 P / (3 |Ω|) + 5 D / (3 |Ω|)` (`↔`), integrated boundary identity, unconditional `H_{∂Ω} > 0` & `IsConnected Ωᶜ`, and connected-droplet boundary connectedness + formalization notes counterexamples |
| `Roundness.lean` | §1, §6, §7: Eqs. (1)–(4), Conjecture 1, Theorem 1, Eq. (13), Theorem 15, Proposition 16, Eq. (14), Eq. (15), Lemma 17 | Standard Lean axioms polynomial proof of conditional Minkowski roundness for `V ≤ 1`, `1 < sphericalOptimalityThreshold`, Theorem 1 (`0 ≤ V ≤ 1` and `0 ≤ V ≤ 1 + ε`), and joint `V = 1 / 2` non-vacuity witness |
| `BindingEnergy.lean` | App. B: Eq. (16), Lemma 18, Corollary 19, Remark 20 | `IsLeast` characterization of `specificBindingEnergy`, repaired `↔` cubic equality characterizations + counterexamples, `(36 * π) ^ (1 / 3) < e_*` (`4.835 < e_*`), KMN comparison, and spherical optimization |

## Axioms

Verified by `lake exe axioms --root Papers` across all 373 declarations in `Papers.arxiv_2401_04822`:

- Lean standard foundational axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Three published external theorems axiomatized in `PaperLib`:
  1. `PaperLib.LiquidDrop.bonaciniCristoferi_smoothRegularity_of_isLiquidDropMinimizer`
     (Knüpfer–Muratov 2014; Bonacini–Cristoferi 2014, Theorem 2.7: smooth regularity of
     positive-volume liquid-drop minimizers).
  2. `PaperLib.LiquidDrop.uniform_quantitative_ball_stability_of_small_isoperimetric_deficit`
     (Fusco–Maggi–Pratelli 2008; Figalli–Maggi–Pratelli 2010; Bonacini–Cristoferi 2014,
     Theorem 2.10 & Corollary 2.11; Figalli–Fusco–Maggi–Millot–Morini 2015, Theorems 1.1–1.2:
     uniform quantitative ball stability below the quadrupolar instability threshold `V_c = 10`).
  3. `PaperLib.SmoothBoundary.agostinianiFogagnoloMazzieri_minkowski_strict_of_ne_closedBall`
     (Huisken; Agostiniani–Fogagnolo–Mazzieri 2022, Theorem 1.1 & Corollary 1.3: strict Euclidean
     Minkowski inequality for nonempty non-ball outer-minimizing smooth domains in `ℝⁿ`, `n ≥ 3`).
