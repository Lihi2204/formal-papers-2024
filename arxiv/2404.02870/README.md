# Random Approximation of Convex Bodies in Hausdorff Metric (`arxiv-2404.02870`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`, `module` system) formalization of
J. Prochno, C. Schütt, M. Sonnleitner, and E. M. Werner,
*Random approximation of convex bodies in Hausdorff metric*, arXiv:2404.02870v1
(`2024-04-03_convex-app-hausdorff.tex`).

- **Umbrella module**: `Papers.arxiv_2404_02870` (`Papers/arxiv_2404_02870.lean`)
- **Shared prerequisite library**: `PaperLib.Geometry.RandomPolytope`
  (`PaperLib/Geometry/RandomPolytope.lean`, `PaperLib/Geometry/RandomPolytope`)
- **Formalization notes**: [Formalization Notes](#formalization-notes)

## Formalization Notes

Source file: `2024-04-03_convex-app-hausdorff.tex`.

### Note 1: Cone-tangent intercept range (Lemma 7)

#### 1. Exact source location
`2024-04-03_convex-app-hausdorff.tex`, Section 2 (Lemma 7),
lines 407–409 (and proof lines 410–424):

> Let $C$ be the cone in $\mathbb{R}^2$ spanned by vectors $u, v \in \mathbb{R}^2$ of unit length
> and enclosing an angle $\alpha \in (0, \pi)$. For any $r > 0$, the tangent line to
> $B_2^2(0, r) \cap C$ which intersects one edge in $tu$, where $t \ge r$, passes through
> $r h(t/r, \alpha) v$, where $h$ is as in Theorem 1.

#### 2. Mathematical counterexample and explanation
The claim requires only $t \ge r$, which fails in two distinct ways depending on $\alpha$:

* **Non-existence for right and obtuse angles ($\alpha \in [\pi/2, \pi)$ and $r \le t \le r (\sin \alpha)^{-1}$)**:
  for every $s > 0$, the open segment $(tu, sv) \subset C$ meets the open ball $B_2^2(0, r)$.
* **Boundary non-uniqueness for acute angles ($\alpha \in (0, \pi/2)$ at $t = r$)**: the line
  through $r u$ and $s v$ for $s = r (\cos \alpha)^{-1} = r h(1, \alpha)$ is
  $\{z : \langle z, u \rangle = r\}$ (tangent to $B_2^2(0, r)$ everywhere), and in fact every
  $s \ge r (\cos \alpha)^{-1}$ yields $\mathrm{aff}\{r u, s v\} \cap C$ avoiding the open ball
  $B_2^2(0, r)$, so uniqueness of cone-supporting lines fails at $t = r$ (whereas the strict
  threshold $t > r = r \ell_\alpha$ restores uniqueness).

Concrete counterexample for the non-existence regime:

* Take $\alpha = \pi/2$, $r = 1$, $t = 1$ (so $t \ge r$ holds) and orthonormal vectors $u, v$ in
  $\mathbb{R}^2$.
* Any point $z = (1 - \lambda) u + \lambda s v$ ($\lambda \in (0, 1)$, $s > 0$) on the open
  segment joining $u$ and $sv$ inside the cone $C$ has squared Euclidean norm
  $$\|z\|^2 = (1 - \lambda)^2 + \lambda^2 s^2 < 1$$
  for sufficiently small $\lambda > 0$ (explicitly $\lambda = \frac{1}{1 + s^2} \in (0, 1)$,
  giving $\|z\|^2 = \frac{s^2}{1 + s^2} < 1$). Thus **no** line through $u$ and $sv$ ($s > 0$)
  avoids the open unit ball $B_2^2(0, 1)$ inside $C$.
* Moreover, at $y = t/r = 1$ and $\alpha = \pi/2$, the source formula in Equation (5) (Theorem 1) is
  outside its stated domain $y > (\sin \alpha)^{-1} = 1$ and has a $0/0$ indeterminate ratio
  $y \frac{\sin\alpha \sqrt{y^2 - 1} - \cos\alpha}{\sin^2\alpha \, y^2 - 1} = \frac{0}{0}$
  (totalizing to $0$ in Lean, whereas no positive intercept exists).
* More generally, for obtuse angles $\alpha \ge \pi/2$, the line through $tu$ tangent to
  $B_2^2(0, r)$ on the side entering $C$ only intersects the positive ray $\{sv : s > 0\}$ when
  $t > r (\sin \alpha)^{-1} = r \ell_\alpha$; for $r \le t \le r (\sin \alpha)^{-1}$ the tangent
  line diverges from or runs parallel to the ray $\{sv : s \ge 0\}$.

**Note on removable singularity of $h(y, \alpha)$ in Equation (5)**: For acute angles
$\alpha \in (0, \pi/2)$, the formula
$$h(y, \alpha) = y \frac{\sin\alpha \sqrt{y^2 - 1} - \cos\alpha}{\sin^2\alpha \, y^2 - 1}$$
on $y \in [1, (\cos\alpha)^{-1}]$ also has a removable $0/0$ point at $y = (\sin\alpha)^{-1}$
when $\alpha \in (\pi/4, \pi/2)$ (where $(\sin\alpha)^{-1} < (\cos\alpha)^{-1}$). Multiplying
numerator and denominator by $\sin\alpha \sqrt{y^2 - 1} + \cos\alpha$ gives the everywhere smooth
equivalent expression
$$\frac{y}{\sin\alpha \sqrt{y^2 - 1} + \cos\alpha}$$
(`Metric.wedgeIntercept` in `PaperLib.Geometry.RandomPolytope.HausdorffAttainment`), which
agrees with `paperWedgeIntercept` at every $y \ne (\sin\alpha)^{-1}$
(`paperWedgeIntercept_eq_wedgeIntercept`) and Lebesgue-a.e. on $(\ell_\alpha, \infty)$
(`paperWedgeIntercept_ae_eq_wedgeIntercept`), so the integrals in Equation (3) (Theorem 1) and
the limiting distribution in Equation (8) are completely unaffected.

#### 3. Compiling Lean counterexample
`Papers.arxiv_2404_02870.not_exists_tangent_intercept_obtuse_at_r` in
`Papers/arxiv_2404_02870/PolygonGeometry.lean`:

For the fixed standard basis vectors `u = EuclideanSpace.single 0 1` and
`v = EuclideanSpace.single 1 1` in `E₂ := EuclideanSpace ℝ (Fin 2)`, cone
`C := {z : E₂ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • u + b • v}`, `α = π / 2`, `r = 1`, and
`t = 1` (verifying `‖u‖ = 1`, `‖v‖ = 1`, `α ∈ Set.Ioo 0 Real.pi`, `⟪u, v⟫ = Real.cos α`,
`0 < r`, and `r ≤ t`), the theorem proves both:
1. `paperWedgeIntercept (t / r) α = 0`, and
2. `¬ ∃ s : ℝ, 0 < s ∧ ∀ z ∈ (affineSpan ℝ ({t • u, s • v} : Set E₂) : Set E₂) ∩ C, r ≤ ‖z‖`.

#### 4. Sharp amended theorem
`Papers.arxiv_2404_02870.cone_tangent_intercept_iff` and
`Papers.arxiv_2404_02870.existsUnique_cone_tangent_intercept` in
`Papers/arxiv_2404_02870/PolygonGeometry.lean`:

Under the exact sharp hypothesis `r * Metric.wedgeThreshold α < t` (i.e. $t > r \ell_\alpha$,
matching the exact integration lower limit $\ell_\alpha$ in Equation (4) and Equation (3) of
Theorem 1), for any unit vectors $u, v$ at angle $\alpha \in (0, \pi)$ and $r > 0$,
a positive intercept $s > 0$ makes the affine line $\mathrm{aff}\{t u, s v\}$ touch
$B_2^2(0, r) \cap C$ and satisfy $r \le \|z\|$ on $\mathrm{aff}\{t u, s v\} \cap C$ **if and only
if** $s = r \cdot \mathrm{wedgeIntercept}(t/r, \alpha)$ (and equals $r h(t/r, \alpha)$ away from the
single removable point $t/r = (\sin\alpha)^{-1}$). Furthermore, the full boundary-disjointness
equivalence for all $t, s \ge 0$ is proved unconditionally in
`Metric.disjoint_segment_closedBall_iff_wedge`
(`PaperLib.Geometry.RandomPolytope.HausdorffAttainment`).

## Source & Attribution

- **Title**: *Random approximation of convex bodies in Hausdorff metric*
- **Author(s)**: Joscha Prochno, Carsten Schütt, Mathias Sonnleitner, Elisabeth M. Werner
- **Copyright**: Copyright © 2024 Joscha Prochno, Carsten Schütt, Mathias Sonnleitner, Elisabeth M. Werner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02870v1 (`arXiv:2404.02870v1`); DOI: https://doi.org/10.1007/s00208-025-03186-7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture

### Shared Library — `PaperLib.Geometry.RandomPolytope`
Domain-agnostic reusable random-polytope infrastructure built on canonical `Mathlib` and `TauCeti`
carriers (`ConvexBody`, `Polygon`, `MeasureTheory.Measure.euclideanHausdorffMeasure`,
`Metric.hausdorffDist`):
- `HausdorffAttainment.lean`: finite-hull Hausdorff vertex attainment, triangle altitudes, and
  planar vertex-wedge ball-tangent geometry (`Metric.wedgeThreshold`, `Metric.wedgeIntercept`,
  `Metric.disjoint_segment_closedBall_iff_wedge`).
- `SmoothCurvature.lean`: `ConvexBody.IsC3Plus`, `ConvexBody.gaussKroneckerCurvature`, Walther's
  Lipschitz normal / rolling-ball geometry, Ahlfors boundary regularity, and the deterministic
  Dümbgen–Walther quadratic $\delta$-net bound.
- `BoundarySample.lean`: `Convex.randomBoundaryHull`, `Convex.boundaryUniformMeasure`,
  `Convex.boundarySampleMeasure`, measurability/integrability of $\delta_H(K, K_n)^q$, Bárány's
  polytope rate $\Theta(n^{-1/(d-1)})$, and the exact $d = 1$ segment exponential rate.
- `DumbgenWalther.lean`: stochastic Dümbgen–Walther exponential tail bounds, uniform $L^q$-moment
  bounds, and convergence-in-probability to $L^p$-moment / expectation bridges.
- `BoundaryCap.lean`: boundary caps (`ConvexBody.boundaryCap`), outer rolling-ball diameter
  estimates, second-order support-function Taylor bounds, and bi-Lipschitz tangential projections
  (`ConvexBody.capProj`).
- `CapMeasure.lean`: tangent Hessian ellipsoids (`ConvexBody.tangentEllipsoid`,
  `ConvexBody.volume_tangentEllipsoid`), uniform ellipsoid sandwiches, and uniform
  $(d - 1)$-dimensional Hausdorff and weighted-density cap measure asymptotics.
- `CapCovering.lean`: global sphere covering nets and local separated packings, boundary-cap
  Hausdorff distance criteria, and the second-moment disjoint-avoidance bound.
- `GlasauerSchneider.lean`: weighted boundary density sampling, `ConvexBody.glasauerSchneiderConst`,
  the proof of `ConvexBody.tendsto_in_prob_glasauer_schneider` under standard Lean axioms, uniform
  boundary corollaries (`tendsto_in_prob_glasauer_schneider_uniform`,
  `tendsto_integral_rpow_glasauer_schneider_uniform`, `tendsto_integral_glasauer_schneider_uniform`),
  and unit-disk and polytope-divergence witnesses under standard Lean axioms.

### Paper Formalization — `Papers/arxiv_2404_02870/`
- `GeneralBodies.lean`: smooth $C^3_+$ expected Hausdorff asymptotics (Proposition 1),
  equal-radius triangle altitude (Equation (19), proof of Proposition 2), Bárány's polytope rate
  (Proposition 2), and unit-disk / unit-square / $d = 1$ witnesses.
- `PolygonGeometry.lean`: vertex unit directions and interior angles, 1D Hausdorff perimeter
  measure, `paperWedgeIntercept`, vertex attainment (Lemma 5), triangle altitude (Lemma 6),
  cone-tangent counterexample and adjusted formulation (Lemma 7), and deterministic vertex-wedge
  localization.
- `PolygonAsymptotics.lean`: inclusion-exclusion constant $A(Q)$, obtuse-angle integral bounds
  `(1 / 5) * A(Q) ≤ I(Q) ≤ A(Q)`, harmonic-sum regular-$M$-gon bounds, and unit-square witness.
- `PolygonPointProcess.lean`: uniform boundary measure of local half-edges, good-sample event with
  exponential failure decay, and joint Poisson convergence for vertex-avoidance and `wedgeStepBin`
  events.
- `PolygonDistribution.lean`: `vertexTailProb`, `polygonLimitCdf`, monotone step-function sandwich,
  and distributional convergence (Equation (8), proof of Theorem 1).
- `PolygonLimit.lean`: uniform exponential tail bound, higher-moment convergence (higher-moment
  remark), expected Hausdorff distance convergence (Theorem 1), obtuse-angle and regular $M$-gon
  corollaries (Corollary 3, Corollary 4), and an active joint witness on `Polygon.regular 4 0 1 0`.

## Source Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Proposition 1 (`2024-04-03_convex-app-hausdorff.tex`:109–116, proof 651–718) | `Papers.arxiv_2404_02870.proposition_smooth_expected_hausdorffDist`, `proposition_smooth_rpow_hausdorffDist`, `proposition_smooth_unitBall_two`, `proposition_smooth_polytope_divergence` (`GeneralBodies.lean`) | Source assumes $K \subset \mathbb{R}^d$ ($d \ge 2$) of class $C^3_+$ with $n$ i.i.d. uniform boundary points. Lean takes any finite-dimensional real inner product space `E` with `2 ≤ finrank ℝ E` and `hK : K.IsC3Plus`, adding no extraneous hypotheses. | Source concludes $(n / \log n)^{2/(d-1)} \mathbb{E}[\delta_H(K, K_n)] \to c_K \in (0, \infty)$. Lean proves exact convergence to `K.glasauerSchneiderUniformConst` with `0 < c_K`, generalizes to all $p \ge 1$ moments, evaluates $c_{B_2^2} = \pi^2 / 2$, and exhibits polytope divergence. | Uses canonical `ConvexBody E`, `ConvexBody.IsC3Plus`, `Convex.boundarySampleMeasure`, `Convex.randomBoundaryHull`, and `ConvexBody.glasauerSchneiderUniformConst` via the theorem `ConvexBody.tendsto_in_prob_glasauer_schneider` under standard Lean axioms. | Checked canonical carriers, quantifier order, non-vacuity on `unitBall 2`, sharpness against polytopes, and derivation under standard Lean axioms. | GENERALIZES |
| Proposition 2 (`2024-04-03_convex-app-hausdorff.tex`:151–156, proof 720–773) | `Papers.arxiv_2404_02870.proposition_barany_polytope_lower_tail`, `proposition_barany_polytope_hausdorffDist`, `proposition_barany_convexBody_polytope_hausdorffDist`, `proposition_barany_unitSquare_witness`, `proposition_barany_dim_one_sharpness` (`GeneralBodies.lean`) | Source takes a convex polytope $Q \subset \mathbb{R}^d$ ($d \ge 2$) and $n$ i.i.d. uniform points on $\partial Q$. Lean takes any full-dimensional polytope (`Convex.IsPolytope Q`, `(interior Q).Nonempty`) in a real inner product space with `2 ≤ finrank ℝ E` (and a `ConvexBody E` specialization). | Source states $\mathbb{E}[\delta_H(Q, Q_n)] \asymp n^{-1/(d-1)}$. Lean proves uniform constants $0 < c_1 \le c_2$ such that $c_1 n^{-1/(d-1)} \le \mathbb{E}[\delta_H(Q, Q_n)] \le c_2 n^{-1/(d-1)}$ for all $n \ge 1$, plus the uniform lower tail bound, unit-square witness, and $d = 1$ sharpness. | Uses canonical `Convex.IsPolytope`, `ConvexBody`, `Convex.boundarySampleMeasure`, `Convex.randomBoundaryHull`, and `Metric.hausdorffDist` under standard Lean axioms. | Checked quantifier order (constants $c_1, c_2$ independent of $n$), boundary guard $n \ge 1$, active witnesses in $d = 2$ and $d = 1$, and zero custom axioms. | FAITHFUL |
| Equation (19), proof of Proposition 2 (`2024-04-03_convex-app-hausdorff.tex`:769–771) | `Papers.arxiv_2404_02870.infDist_affineSpan_pair_eq_of_equal_dist`, `infDist_segment_eq_of_equal_dist` (`GeneralBodies.lean`) | Source takes $x, y$ at distance $\rho > 0$ from $v$ enclosing angle $\alpha \in (0, \pi)$. Lean takes `‖x - v‖ = ρ`, `‖y - v‖ = ρ`, `0 < ρ`, `α ∈ Ioo 0 π`, and `⟪x - v, y - v⟫ = ρ ^ 2 * cos α` in any real inner product space `E`. | Source states the altitude from $v$ to the line through $x, y$ is $\rho \sqrt{1 + \cos \alpha} / \sqrt{2}$. Lean proves exact equality for both `Metric.infDist v (affineSpan ℝ {x, y})` and `Metric.infDist v (segment ℝ x y)`. | Uses `Metric.infDist`, `affineSpan`, `segment`, and real inner product on an arbitrary `InnerProductSpace ℝ E`. | Checked dimension-free generality, exact equality on both affine line and segment, and guard $\alpha \in (0, \pi)$ avoiding collinear degeneracy. | GENERALIZES |
| Lemma 5 (`2024-04-03_convex-app-hausdorff.tex`:375–381) | `Papers.arxiv_2404_02870.hausdorffDist_polytope_eq_sup_vertices`, `hausdorffDist_hull_eq_sup_vertices`, `hausdorffDist_hull_le_iff` (`PolygonGeometry.lean`) | Source takes $d \ge 2$, a convex polytope $Q = \mathrm{conv}\{v_1, \dots, v_M\} \subset \mathbb{R}^d$, and a nonempty convex $K \subseteq Q$. Lean generalizes to any real normed space `E` (any dimension, no inner product required), `[NeZero M]`, `Convex.IsPolytope Q`, `Q.extremePoints ℝ = Set.range v` (or `poly : Polygon E M`), and nonempty convex `K ⊆ Q` (`hKc : Convex ℝ K`, `hKne : K.Nonempty`). | Source concludes $\delta_H(Q, K) = \max_{1 \le i \le M} \mathrm{dist}(v_i, K)$. Lean proves exact equality with `Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.infDist (v i) K)` and gives the polygon specialization and `≤ r` `iff` characterization. | Uses `Metric.hausdorffDist`, `Convex.IsPolytope`, `Set.extremePoints`, `Metric.infDist`, and `Polygon.hull` from `Mathlib`/`TauCeti`. | Checked `NeZero M` nonemptiness guard, exact equality (no weakening), convexity of `K` retained, and strictly weaker ambient space hypotheses (arbitrary real normed space of any dimension, dropping $d \ge 2$ and Euclidean structure). | GENERALIZES |
| Lemma 6 (`2024-04-03_convex-app-hausdorff.tex`:385–390) | `Papers.arxiv_2404_02870.triangle_altitude_eq`, `triangle_segment_altitude_eq` (`PolygonGeometry.lean`) | Source takes a planar triangle with sides $b, c > 0$ enclosing angle $\alpha \in (0, \pi)$ and opposite side $a$. Lean takes arbitrary points `p₀, p₁, p₂` in any real inner product space `E` with `0 < dist p₁ p₀`, `0 < dist p₂ p₀`, `α ∈ Set.Ioo 0 Real.pi`, and `⟪p₁ - p₀, p₂ - p₀⟫ = dist p₁ p₀ * dist p₂ p₀ * Real.cos α` (plus the two non-obtuse projection inequalities `dist p₂ p₀ * Real.cos α ≤ dist p₁ p₀` and `dist p₁ p₀ * Real.cos α ≤ dist p₂ p₀` for `triangle_segment_altitude_eq`). | Source states the altitude to side $a$ equals $bc \sin \alpha / \sqrt{b^2 + c^2 - 2bc \cos \alpha}$. Lean proves exact equality for `Metric.infDist p₀ (affineSpan ℝ ({p₁, p₂} : Set E) : Set E)` and (under the two non-obtuse projection inequalities) `Metric.infDist p₀ (segment ℝ p₁ p₂)`. | Uses `Metric.infDist`, `affineSpan`, `segment`, and `Metric.infDist_affineSpan_pair_eq` / `Metric.infDist_segment_eq_of_le_mul_cos` from `PaperLib`. | Checked nonzero denominator from `0 < dist p₁ p₀`, `0 < dist p₂ p₀`, and `α ∈ Ioo 0 π`, exact formula match, and generalization to arbitrary real inner product spaces. | GENERALIZES |
| Lemma 7 (`2024-04-03_convex-app-hausdorff.tex`:407–409, proof 410–424) | `Papers.arxiv_2404_02870.not_exists_tangent_intercept_obtuse_at_r`, `cone_tangent_intercept_iff`, `existsUnique_cone_tangent_intercept` (`PolygonGeometry.lean`) | Source assumes unit vectors $u, v$ at angle $\alpha \in (0, \pi)$, $r > 0$, and $t \ge r$. As shown in `## Formalization Notes`, existence fails for $\alpha \in [\pi/2, \pi)$ and $r \le t \le r (\sin \alpha)^{-1}$, while for acute $\alpha \in (0, \pi/2)$ uniqueness of cone-supporting lines fails at the boundary $t = r$; the sharp amended hypothesis is $t > r \ell_\alpha$ (`r * Metric.wedgeThreshold α < t`). | Counterexample `not_exists_tangent_intercept_obtuse_at_r` disproves the $t \ge r$ claim at $\alpha = \pi/2, r = t = 1$ on `aff{t • u, s • v} ∩ C`; adjusted formulation `cone_tangent_intercept_iff` proves that for $t > r \ell_\alpha$, $s > 0$ gives the supporting tangent line to $B_2^2(0, r) \cap C$ iff $s = r \cdot \mathrm{wedgeIntercept}(t/r, \alpha)$ (agreeing with $r h(t/r, \alpha)$ away from the removable $0/0$ point $t/r = (\sin\alpha)^{-1}$). | Uses `affineSpan`, `Metric.closedBall`, `Metric.wedgeThreshold`, `Metric.wedgeIntercept`, and `paperWedgeIntercept`. | Checked formalization notes in `## Formalization Notes`, compiling counterexample under original hypotheses, full `iff` and `∃!` repair, and arbitrary inner product space generality. | REPAIRED (with counterexample in `## Formalization Notes`) |
| Equation (8), proof of Theorem 1 (`2024-04-03_convex-app-hausdorff.tex`:431–440, proof 470–565) | `Papers.arxiv_2404_02870.tendsto_boundarySampleMeasure_hausdorffDist_le_toReal`, `tendsto_boundarySampleMeasure_hausdorffDist_le`, `tendsto_boundarySampleMeasure_hausdorffDist_le_of_perimeter_eq_one` (`PolygonDistribution.lean`) | Source takes a convex $M$-gon $Q \subset \mathbb{R}^2$ normalized to $\lvert\partial Q\rvert = 1$ and $r > 0$. Lean takes any strictly positively convex polygon `poly : Polygon (EuclideanSpace ℝ (Fin 2)) M` (`poly.IsStrictlyPosConvex o`, arbitrary positive perimeter) and `r > 0`, plus the explicit `poly.perimeter = 1` specialization. | Source states $\lim_{n \to \infty} \mathbb{P}(n \delta_H(Q, Q_n) \le r) = \prod_{i=1}^M (1 - q_i(r))$. Lean proves convergence to `polygonLimitCdf poly (r / poly.perimeter)` (and `polygonLimitCdf poly r` when `poly.perimeter = 1`) in both `ℝ` and `ℝ≥0∞`, with `vertexTailProb_eq_paperWedgeIntercept` matching the source formula. | Uses `Polygon.IsStrictlyPosConvex`, `Convex.boundarySampleMeasure`, `vertexTailProb`, `polygonLimitCdf`, and `paperWedgeIntercept`. | Checked no scaling-assumption loss, exact match of interior angles and 1D Hausdorff perimeter measure, measurability of all events, and proof under standard Lean axioms. | GENERALIZES |
| Theorem 1, Equations (3)–(5) (`2024-04-03_convex-app-hausdorff.tex`:164–188, proof 442–565) | `Papers.arxiv_2404_02870.tendsto_mul_integral_hausdorffDist_polygon`, `tendsto_mul_integral_hausdorffDist_paperWedgeIntercept`, `tendsto_mul_integral_hausdorffDist_polygon_limUnder`, `polygonLimitConst_eq_paperWedgeIntercept` (`PolygonLimit.lean`) | Source takes a convex polygon $Q \subset \mathbb{R}^2$ with $M \ge 3$ vertices, interior angles $\alpha_i \in (0, \pi)$, perimeter $\lvert\partial Q\rvert$, and $n$ i.i.d. uniform boundary points. Lean takes `hpoly : poly.IsStrictlyPosConvex o` (which canonically captures convex $M$-gons with $M \ge 3$ and $\alpha_i \in (0, \pi)$). | Source states $\lim_{n \to \infty} n \mathbb{E}[\delta_H(Q, Q_n)] = \lvert\partial Q\rvert \int_0^\infty (1 - \prod_{i=1}^M (1 - r \int_{\ell_{\alpha_i}}^\infty e^{-r(y + h(y, \alpha_i))}\,dy))\,dr$. Lean proves both `Filter.Tendsto` and `Filter.limUnder` convergence directly to both `polygonLimitConst poly` and the verbatim `paperWedgeIntercept` integral. | Uses `Polygon.IsStrictlyPosConvex`, `Polygon.perimeter`, `vertexAngle`, `Metric.wedgeThreshold`, `paperWedgeIntercept`, `Convex.boundarySampleMeasure`, and Bochner integral. | Checked exact formula agreement with Equations (3), (4), and (5), non-vacuity witness on `Polygon.regular 4 0 1 0`, and proof under standard Lean axioms. | FAITHFUL |
| Higher-moment remark (`2024-04-03_convex-app-hausdorff.tex`:326–337) | `Papers.arxiv_2404_02870.tendsto_rpow_mul_integral_hausdorffDist_polygon`, `tendsto_rpow_mul_integral_hausdorffDist_paperWedgeIntercept`, `polygonLimitMomentConst_eq_paperWedgeIntercept` (`PolygonLimit.lean`) | Source takes a convex polygon $Q$ as in Theorem 1 and any real $\gamma > 0$. Lean takes `hpoly : poly.IsStrictlyPosConvex o` and `hγ : 0 < γ`. | Source states $\lim_{n \to \infty} n^\gamma \mathbb{E}[\delta_H(Q, Q_n)^\gamma] = \gamma \lvert\partial Q\rvert^\gamma \int_0^\infty r^{\gamma - 1} (1 - \prod_{i=1}^M (1 - r \int_{\ell_{\alpha_i}}^\infty e^{-r(y + h(y, \alpha_i))}\,dy))\,dr$. Lean proves full convergence to `polygonLimitMomentConst poly γ` and to the verbatim `paperWedgeIntercept` formula. | Uses `polygonLimitMomentConst`, `Real.rpow`, `Metric.wedgeThreshold`, `paperWedgeIntercept`, and dominated convergence from uniform exponential tails. | Checked all $\gamma > 0$ (including $0 < \gamma < 1$), exact integrand integrability, and verbatim formula equivalence. | FAITHFUL |
| Corollary 3 (`2024-04-03_convex-app-hausdorff.tex`:261–273, proof 570–649) | `Papers.arxiv_2404_02870.corollary_asymptotics_polygon`, `corollary_asymptotics_polygon_limUnder`, `polygon_obtuse_limit_integral_bounds`, `polygonObtuseAsymptoticConst` (`PolygonAsymptotics.lean`, `PolygonLimit.lean`) | Source takes a convex polygon $Q$ with $M \ge 3$ and all interior angles $\alpha_1, \dots, \alpha_M \ge \pi/2$. Lean takes `hpoly : poly.IsStrictlyPosConvex o` and `hα : ∀ i : Fin M, Real.pi / 2 ≤ vertexAngle poly i`. | Source concludes $\frac{1}{5} A(Q) \le \lim_{n \to \infty} n \mathbb{E}[\delta_H(Q, Q_n)] \le A(Q)$ where $A(Q) = \lvert\partial Q\rvert \sum_{k=1}^M (-1)^{k+1} \sum_{1 \le i_1 < \dots < i_k \le M} (\sum_{j=1}^k (\sin \alpha_{i_j})^{-1})^{-1}$. Lean proves both limit existence and the exact $\frac{1}{5} A(Q)$ and $A(Q)$ bounds in `Filter.Tendsto` and `Filter.limUnder` forms. | Uses `obtuseAsymptoticSum`, `polygonObtuseAsymptoticConst`, `polygonLimitConst`, and `Finset.powersetCard` matching strictly ordered $k$-subsets. | Checked exact inclusion-exclusion indexing (`Finset.powersetCard k univ` equals $\sum_{1 \le i_1 < \dots < i_k \le M}$), exact constants $1/5$ and $1$, and active square witness `regular_four_strictlyPosConvex_and_limit`. | FAITHFUL |
| Corollary 4 (`2024-04-03_convex-app-hausdorff.tex`:277–303) | `Papers.arxiv_2404_02870.corollary_regular_polygon_asymptotics`, `corollary_regular_polygon_asymptotics_limUnder`, `corollary_regular_polygon_exists_constants`, `regular_four_strictlyPosConvex_and_limit` (`PolygonAsymptotics.lean`, `PolygonLimit.lean`) | Source takes any regular $M$-gon $Q_M^{\mathrm{reg}}$ with $M \ge 4$ vertices. Lean takes `hM : 4 ≤ M`, `hnd : poly.HasNondegenerateEdges`, and `hreg : poly.IsRegular o` (covering both clockwise and counterclockwise orientations). | Source concludes $\lim_{n \to \infty} n \mathbb{E}[\delta_H(Q_M^{\mathrm{reg}}, Q_{M,n})] \asymp \lvert\partial Q_M^{\mathrm{reg}}\rvert \frac{\log M}{M}$. Lean proves explicit absolute constants $4/5$ and $4\pi$ independent of $M$ and `poly`, an existential uniform-constant theorem (`corollary_regular_polygon_exists_constants`), and a concrete unit-square witness. | Uses `Polygon.IsRegular`, `Polygon.HasNondegenerateEdges`, `Polygon.perimeter`, `Real.log`, and `isStrictlyPosConvex_or_neg_of_isRegular`. | Checked quantifier order (constants $c_1, c_2$ strictly outside $\forall M \ge 4, \forall o, \forall \mathrm{poly}$), orientation independence, nondegeneracy guard ruling out zero-radius degenerate regular polygons, and proof under standard Lean axioms. | FAITHFUL |
