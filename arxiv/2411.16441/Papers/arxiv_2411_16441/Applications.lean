module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, Sanjoy Kumar Jhawar, Martin
   Haenggi, "Line-constrained nearest-neighbor distance distributions and two-turn bounds for
   Poisson line Cox processes", arXiv:2411.16441 (v3), https://arxiv.org/abs/2411.16441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.ContactDistribution.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Layercake
public import Papers.arxiv_2411_16441.Estimation
public import Papers.arxiv_2411_16441.IntersectionTurn
public import Papers.arxiv_2411_16441.TwoTurn
public import TauCeti.Probability.StochasticOrder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# OpenStreetMap-Calibrated Urban Accessibility, Service Bounds, and Surrogate Bias (Section 8)

Formalization of Section 8 (`sections/07_urban_accessibility.tex`) and the service-screening rules
of Section 4.3 (`sections/04_typical_intersection_distribution.tex`) of `arXiv:2411.16441v3`:

1. **Section 8.1: Calibration from a Street-Network Window (`eq:osm-calibration`)**:
   - Exact expected chord length on a disk of radius $R \ge 0$
     (`expectedTotalChordLength_disk_def1PLP`), Crofton line-intensity inversion
     `trueStreetIntensity` ($\lambda = \text{street\_density} / \pi$), and expectation consistency
     with `directLineIntensityEstimator` (`osm_calibration_expected_eq`,
     `osm_calibration_disk_eq`).
2. **Section 8.2: Pickup-Distance and Service-Guarantee Functionals (`eq:urban-means`,
   `eq:urban-two-turn-bracket`, `eq:urban-two-turn-means`)**:
   - Tail-integral expectation `expectedPickupDistance` and layercake identity
     (`expectedPickupDistance_eq_integral_tail`), zero-turn benchmarks $1 / (2\mu)$ and
     $1 / (4\mu)$ (`integrableOn_exp_neg_two_mu`, `expectedPickupDistance_zeroTurnPoint`,
     `integrableOn_exp_neg_four_mu`, `expectedPickupDistance_zeroTurnIntersection`), and
     one-turn typical-point and random-angle typical-intersection upper bounds
     (`expectedPickupDistance_typicalPoint_le_zeroTurn`,
     `expectedPickupDistance_spatial_typicalPoint_le_zeroTurn`,
     `expectedPickupDistance_typicalIntersection_le_zeroTurn`,
     `expectedPickupDistance_spatial_typicalIntersection_le_zeroTurn`).
   - Service-reliability screening rules (`serviceReliabilityConstraint`,
     `serviceReliability_intersection_sufficient_of_zeroTurn`,
     `serviceReliability_intersection_impossible_of_upperBound`,
     `serviceReliability_intersection_mono_mu`) and constant-speed distance-to-time conversion
     (`timeBasedReliability_event_eq`, `timeBasedReliability_prob_eq`).
   - Two-turn service bracket (`urban_twoTurn_service_bracket`,
     `serviceReliability_twoTurn_sufficient_of_nearestGateway`,
     `serviceReliability_twoTurn_impossible_of_euclideanPalm`) and mean-distance ordering
     $\mathbb{E}[R] \le \mathbb{E}[D_2] \le \mathbb{E}[D_{\mathrm{G}}] \le
     \mathbb{E}[D_{\mathrm{P}}]$ (`urban_twoTurn_analytical_mean_ordering`,
     `urban_twoTurn_mean_ordering`).
3. **Section 8.3: Bias of a Matched-Intensity Planar Poisson Surrogate (`eq:matched-PPP`,
   Theorem 8.1 `thm:unique-crossing`, `eq:crossing-order`)**:
   - Matched planar PPP intensity `matchedPPPIntensity`, nearest-neighbor law
     `planarPPPNearestCDF`, and identification with the 2D Poisson spherical contact distribution
     (`planarPPPNearestCDF_eq_sphericalContact`).
   - Exact exponent $A(t)$ (`typicalPointExponent`), crossing difference
     $g(t) = \pi^2\lambda\mu t^2 - A(t)$ (`crossingDiffFunc`), derivatives $g'(t)$ and
     $g''(t) = 2\lambda\mu(\pi^2 - 4e^{-2\mu t}) > 0$ (`crossingDiffSecondDeriv_ge_and_pos`),
     strict convexity on $[0, \infty)$ (`strictConvexOn_crossingDiffFunc`), **Theorem 8.1**
     (`theorem8_1_existsUnique_pos_root`, `theorem8_1_crossing_order`,
     `theorem8_1_unique_crossing`), and first-order stochastic non-comparability
     (`theorem8_1_not_stochastically_comparable`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2411_16441

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Papers.arxiv_2411_16441

/-! ## Section 8.1: Calibration from a Street-Network Window (`eq:osm-calibration`) -/

/-- Under a planar Poisson line process of intensity $\lambda$, the expected total chord length
inside a disk of radius $R \ge 0$ equals $\pi \lambda (\pi R^2)$. -/
theorem expectedTotalChordLength_disk_def1PLP {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam R : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) (hR : 0 ≤ R) :
    ∫ ω, (∫⁻ p : ℝ × ℝ, Geometry.planarChordLengthENN
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) p.1 p.2 ∂Φ_L ω).toReal ∂P =
      π * lam * (π * R ^ 2) := by
  rw [integral_totalChordLength_def1PLP h measurableSet_closedBall measure_closedBall_lt_top.ne,
    Measure.real, EuclideanSpace.volume_closedBall_fin_two 0 R, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal pi_pos.le,
    mul_comm (R ^ 2) π]

/-- Crofton line-intensity inversion $\lambda = \text{street\_density} / \pi$ corresponding to
mean line-length density $\pi \lambda$ (`arXiv:2411.16441v3`, eq. `eq:osm-calibration`). -/
noncomputable def trueStreetIntensity (streetDensity : ℝ) : ℝ :=
  streetDensity / π

theorem trueStreetIntensity_def (streetDensity : ℝ) :
    trueStreetIntensity streetDensity = streetDensity / π := by
  unfold trueStreetIntensity; rfl

theorem trueStreetIntensity_eq_lam {streetDensity lam : ℝ} (h : streetDensity = π * lam) :
    trueStreetIntensity streetDensity = lam := by
  rw [trueStreetIntensity_def, h, mul_div_cancel_left₀ _ pi_ne_zero]

theorem trueStreetIntensity_pos {streetDensity : ℝ} (h : 0 < streetDensity) :
    0 < trueStreetIntensity streetDensity := by
  rw [trueStreetIntensity_def]
  exact div_pos h pi_pos

theorem trueStreetIntensity_strictMono : StrictMono trueStreetIntensity := by
  intro x y hxy
  rw [trueStreetIntensity_def, trueStreetIntensity_def]
  exact div_lt_div_of_pos_right hxy pi_pos

theorem trueStreetIntensity_div_area (L_W areaW : ℝ) :
    trueStreetIntensity (L_W / areaW) = L_W / (π * areaW) := by
  rw [trueStreetIntensity_def, div_div, mul_comm areaW π]

/-- **OSM Calibration Consistency** (`arXiv:2411.16441v3`, eq. `eq:osm-calibration`):
for any measurable finite-area window $W$ with $|W| > 0$, the expected direct line-intensity
estimator $\mathbb{E}[\widehat\lambda] = \mathbb{E}[L_W / (\pi |W|)]$ agrees with applying
`trueStreetIntensity` to the expected street-length density $\mathbb{E}[L_W] / |W|$ (both equal
$\lambda$). -/
theorem osm_calibration_expected_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : MeasurableSet W)
    (hW_fin : volume W ≠ ∞) (hW_pos : 0 < volume.real W) :
    ∫ ω, directLineIntensityEstimator (totalChordLength W (Φ_L ω)) (volume.real W) ∂P =
      trueStreetIntensity
        ((∫ ω, (∫⁻ p : ℝ × ℝ, Geometry.planarChordLengthENN W p.1 p.2 ∂Φ_L ω).toReal ∂P) /
          volume.real W) := by
  rw [directLineIntensityEstimator_unbiased h hW hW_fin hW_pos,
    integral_totalChordLength_def1PLP h hW hW_fin, mul_div_cancel_right₀ _ hW_pos.ne',
    trueStreetIntensity_eq_lam rfl]

/-- Disk specialization of `eq:osm-calibration`: dividing the expected total chord length in a
disk of radius $R > 0$ by the disk area $\pi R^2$ and applying `trueStreetIntensity` recovers
$\lambda$. -/
theorem osm_calibration_disk_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam R : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) (hR : 0 < R) :
    trueStreetIntensity
      ((∫ ω, (∫⁻ p : ℝ × ℝ, Geometry.planarChordLengthENN
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) p.1 p.2 ∂Φ_L ω).toReal ∂P) /
        (π * R ^ 2)) = lam := by
  rw [expectedTotalChordLength_disk_def1PLP h hR.le,
    mul_div_cancel_right₀ _ (by positivity : π * R ^ 2 ≠ 0), trueStreetIntensity_eq_lam rfl]

/-! ## Section 8.2: Pickup-Distance and Service-Guarantee Functionals -/

/-- The expected pickup distance $\mathbb{E}[D] = \int_0^\infty S(t)\,\mathrm{d}t$
(`arXiv:2411.16441v3`, eq. `eq:urban-means`). -/
noncomputable def expectedPickupDistance (survival : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), survival t

theorem expectedPickupDistance_def (survival : ℝ → ℝ) :
    expectedPickupDistance survival = ∫ t in Ioi (0 : ℝ), survival t := by
  unfold expectedPickupDistance; rfl

/-- Layercake tail-integral identity: for any integrable almost-everywhere nonnegative pickup
distance $D$ on $(\Omega, P)$, $\mathbb{E}[D] = \int_0^\infty \mathbb{P}(D > t)\,\mathrm{d}t$. -/
theorem expectedPickupDistance_eq_integral_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {D : Ω → ℝ} (hD_int : Integrable D P) (hD_nn : 0 ≤ᵐ[P] D) :
    ∫ ω, D ω ∂P = expectedPickupDistance (fun t ↦ P.real {ω | t < D ω}) := by
  rw [expectedPickupDistance_def]
  exact hD_int.integral_eq_integral_meas_lt hD_nn

private theorem aestronglyMeasurable_of_antitoneOn_Ici {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 0)) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  let g : ℝ → ℝ := fun t ↦ if 0 ≤ t then f t else f 0
  have hg_anti : Antitone g := by
    intro x y hxy
    dsimp only [g]
    split_ifs with hy hx hx
    · exact hf hx hy hxy
    · exact hf self_mem_Ici hy hy
    · linarith
    · exact le_rfl
  refine hg_anti.measurable.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp [g, le_of_lt ht]

private theorem integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ exp (-c * t)) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0

private theorem expectedPickupDistance_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    expectedPickupDistance (fun t ↦ exp (-c * t)) = 1 / c := by
  rw [expectedPickupDistance_def, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0]
  simp

/-- For $\mu > 0$, the zero-turn typical-point survival function $t \mapsto \exp(-2\mu t)$ is
integrable on $(0, \infty)$. -/
theorem integrableOn_exp_neg_two_mu {mu : ℝ} (hmu : 0 < mu) :
    IntegrableOn (fun t : ℝ ↦ exp (-2 * mu * t)) (Ioi 0) := by
  simpa [neg_mul, mul_assoc] using integrableOn_exp_neg_mul_Ioi (by linarith : 0 < 2 * mu)

/-- Direct-line zero-turn benchmark from a typical point:
$\int_0^\infty e^{-2\mu t}\,\mathrm{d}t = \frac{1}{2\mu}$ (Section 8.2). -/
theorem expectedPickupDistance_zeroTurnPoint {mu : ℝ} (hmu : 0 < mu) :
    expectedPickupDistance (fun t ↦ exp (-2 * mu * t)) = 1 / (2 * mu) := by
  simpa [neg_mul, mul_assoc] using expectedPickupDistance_exp_neg_mul (by linarith : 0 < 2 * mu)

/-- For $\mu > 0$, the zero-turn typical-intersection survival function $t \mapsto \exp(-4\mu t)$
is integrable on $(0, \infty)$. -/
theorem integrableOn_exp_neg_four_mu {mu : ℝ} (hmu : 0 < mu) :
    IntegrableOn (fun t : ℝ ↦ exp (-4 * mu * t)) (Ioi 0) := by
  simpa [neg_mul, mul_assoc] using integrableOn_exp_neg_mul_Ioi (by linarith : 0 < 4 * mu)

/-- Direct-line zero-turn benchmark from a typical intersection:
$\int_0^\infty e^{-4\mu t}\,\mathrm{d}t = \frac{1}{4\mu}$ (Section 8.2). -/
theorem expectedPickupDistance_zeroTurnIntersection {mu : ℝ} (hmu : 0 < mu) :
    expectedPickupDistance (fun t ↦ exp (-4 * mu * t)) = 1 / (4 * mu) := by
  simpa [neg_mul, mul_assoc] using expectedPickupDistance_exp_neg_mul (by linarith : 0 < 4 * mu)

/-- For $\lambda \ge 0$ and $\mu > 0$, the typical-point one-turn survival function
`typicalPointSurvival lam mu` is integrable on $(0, \infty)$. -/
theorem integrableOn_typicalPointSurvival {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    IntegrableOn (typicalPointSurvival lam mu) (Ioi 0) := by
  refine (integrableOn_exp_neg_two_mu hmu).mono'
    (continuous_typicalPointSurvival lam mu).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_of_nonneg (typicalPointSurvival_pos lam mu t).le]
  exact typicalPointSurvival_le_exp_neg_two_mu hlam hmu.le

/-- Typical-point one-turn expected pickup distance is bounded above by the direct-line benchmark
$\frac{1}{2\mu}$ (`arXiv:2411.16441v3`, eq. `eq:urban-means`). -/
theorem expectedPickupDistance_typicalPoint_le_zeroTurn {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    expectedPickupDistance (typicalPointSurvival lam mu) ≤ 1 / (2 * mu) := by
  rw [← expectedPickupDistance_zeroTurnPoint hmu, expectedPickupDistance_def,
    expectedPickupDistance_def]
  exact setIntegral_mono_on (integrableOn_typicalPointSurvival hlam hmu)
    (integrableOn_exp_neg_two_mu hmu) measurableSet_Ioi fun _ _ ↦
      typicalPointSurvival_le_exp_neg_two_mu hlam hmu.le

/-- Spatial version of $\mathbb{E}[D_{\mathrm{P}}] \le \frac{1}{2\mu}$ on any genuine spatial
typical-point PLCP `IsTypicalPointPLCP` with $\mu > 0$. -/
theorem expectedPickupDistance_spatial_typicalPoint_le_zeroTurn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) (hmu : 0 < mu) :
    expectedPickupDistance (fun t ↦ P.real ({ω | Φ_x ω (Icc (-t) t) = 0} ∩
        {ω | Φ_branches ω (singleTurnBranchReachableSet t (Φ_L ω)) = 0})) ≤
      1 / (2 * mu) := by
  have heq : expectedPickupDistance (fun t ↦ P.real ({ω | Φ_x ω (Icc (-t) t) = 0} ∩
        {ω | Φ_branches ω (singleTurnBranchReachableSet t (Φ_L ω)) = 0})) =
      expectedPickupDistance (typicalPointSurvival lam mu) := by
    rw [expectedPickupDistance_def, expectedPickupDistance_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      theorem3_1_typicalPoint_survival h hmu ht.le
  rw [heq]
  exact expectedPickupDistance_typicalPoint_le_zeroTurn h.lam_nonneg hmu

/-- For $\lambda \ge 0$ and $\mu > 0$, the random-angle typical-intersection survival function
`typicalIntersectionSurvival lam mu` is integrable on $(0, \infty)$. -/
theorem integrableOn_typicalIntersectionSurvival {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    IntegrableOn (typicalIntersectionSurvival lam mu) (Ioi 0) := by
  have hanti : AntitoneOn (typicalIntersectionSurvival lam mu) (Ici 0) :=
    fun _ ht₁ _ _ hle ↦ typicalIntersectionSurvival_antitone_t hlam hmu.le ht₁ hle
  refine (integrableOn_exp_neg_four_mu hmu).mono'
    (aestronglyMeasurable_of_antitoneOn_Ici hanti) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (typicalIntersectionSurvival_nonneg lam mu t)]
  have hbd := (proposition4_3_intersection_bounds hlam hmu.le ht.le).1
  rw [typicalIntersectionCDF_def] at hbd
  linarith

/-- Typical-intersection one-turn expected pickup distance is bounded above by the direct-line
benchmark $\frac{1}{4\mu}$ (`arXiv:2411.16441v3`, eq. `eq:urban-means`). -/
theorem expectedPickupDistance_typicalIntersection_le_zeroTurn {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    expectedPickupDistance (typicalIntersectionSurvival lam mu) ≤ 1 / (4 * mu) := by
  rw [← expectedPickupDistance_zeroTurnIntersection hmu, expectedPickupDistance_def,
    expectedPickupDistance_def]
  refine setIntegral_mono_on (integrableOn_typicalIntersectionSurvival hlam hmu)
    (integrableOn_exp_neg_four_mu hmu) measurableSet_Ioi fun t ht ↦ ?_
  have hbd := (proposition4_3_intersection_bounds hlam hmu.le ht.le).1
  rw [typicalIntersectionCDF_def] at hbd
  linarith

/-- Spatial version of $\mathbb{E}[D_{\mathrm{I}}] \le \frac{1}{4\mu}$ on any genuine spatial
random-angle typical-intersection PLCP `IsRandomAngleTypicalIntersectionPLCP` with $\mu > 0$. -/
theorem expectedPickupDistance_spatial_typicalIntersection_le_zeroTurn {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {lam mu : ℝ} {Θ : Ω → ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x Φ_y : Ω → Measure ℝ}
    (h : IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y) (hmu : 0 < mu) :
    expectedPickupDistance (fun t ↦ P.real ({ω | Φ_x ω (Icc (-t) t) = 0} ∩
        {ω | Φ_y ω (Icc (-t) t) = 0} ∩
        {ω | Φ_branches ω (intersectionBranchReachableSet t (Θ ω) (Φ_L ω)) = 0})) ≤
      1 / (4 * mu) := by
  have heq : expectedPickupDistance (fun t ↦ P.real ({ω | Φ_x ω (Icc (-t) t) = 0} ∩
        {ω | Φ_y ω (Icc (-t) t) = 0} ∩
        {ω | Φ_branches ω (intersectionBranchReachableSet t (Θ ω) (Φ_L ω)) = 0})) =
      expectedPickupDistance (typicalIntersectionSurvival lam mu) := by
    rw [expectedPickupDistance_def, expectedPickupDistance_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      theorem4_2_typicalIntersection_survival h hmu.le ht.le
  rw [heq]
  exact expectedPickupDistance_typicalIntersection_le_zeroTurn h.lam_nonneg hmu

/-! ### Service-Reliability Screening Rules and Time Conversion -/

/-- Service-reliability target $\mathbb{P}(D \le d_0) \ge \eta$ for threshold $d_0$ and
reliability level $\eta$ (`arXiv:2411.16441v3`, Sections 4.3 and 8.2). -/
def serviceReliabilityConstraint (F_D : ℝ → ℝ) (d₀ η : ℝ) : Prop :=
  η ≤ F_D d₀

theorem serviceReliabilityConstraint_def (F_D : ℝ → ℝ) (d₀ η : ℝ) :
    serviceReliabilityConstraint F_D d₀ η ↔ η ≤ F_D d₀ := by
  unfold serviceReliabilityConstraint; rfl

/-- **Sufficient screening rule** (Sections 4.3 and 8.2): if the direct-line lower bound satisfies
$\eta \le 1 - \exp(-4\mu d_0)$, then the typical-intersection target
$\mathbb{P}(D_{\mathrm{I}} \le d_0) \ge \eta$ is certified without evaluating the integral
`eq:SI`. -/
theorem serviceReliability_intersection_sufficient_of_zeroTurn {lam mu d₀ η : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hd₀ : 0 ≤ d₀) (hη : η ≤ 1 - exp (-4 * mu * d₀)) :
    serviceReliabilityConstraint (typicalIntersectionCDF lam mu) d₀ η := by
  rw [serviceReliabilityConstraint_def]
  exact hη.trans (proposition4_3_intersection_bounds hlam hmu hd₀).1

/-- **Impossibility screening rule** (Sections 4.3 and 8.2): if the worst-case exponential upper
bound $1 - \exp(-(4\mu + 4\sqrt{2}\lambda)d_0)$ falls strictly below $\eta$, then the
typical-intersection target $\mathbb{P}(D_{\mathrm{I}} \le d_0) \ge \eta$ cannot be met. -/
theorem serviceReliability_intersection_impossible_of_upperBound {lam mu d₀ η : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hd₀ : 0 ≤ d₀)
    (hη : 1 - exp (-(4 * mu + 4 * √2 * lam) * d₀) < η) :
    ¬ serviceReliabilityConstraint (typicalIntersectionCDF lam mu) d₀ η := by
  rw [serviceReliabilityConstraint_def]
  exact not_le_of_gt (lt_of_le_of_lt (proposition4_3_simple_upper_bound hlam hmu hd₀) hη)

/-- Monotonicity of the typical-intersection service guarantee in vehicle density $\mu$: if the
target holds at $\mu_1 \ge 0$, it holds for every $\mu_2 \ge \mu_1$. -/
theorem serviceReliability_intersection_mono_mu {lam mu₁ mu₂ d₀ η : ℝ}
    (hlam : 0 ≤ lam) (hmu₁ : 0 ≤ mu₁) (hmu : mu₁ ≤ mu₂) (hd₀ : 0 ≤ d₀)
    (hrel : serviceReliabilityConstraint (typicalIntersectionCDF lam mu₁) d₀ η) :
    serviceReliabilityConstraint (typicalIntersectionCDF lam mu₂) d₀ η := by
  rw [serviceReliabilityConstraint_def] at hrel ⊢
  exact hrel.trans (typicalIntersectionCDF_mono_mu hlam hmu₁ hmu hd₀)

/-- Constant-speed distance-to-time event conversion (`arXiv:2411.16441v3`, Section 8.2): for
$v > 0$, $T = D / v$, and $t_0 = d_0 / v$, the events $\{T \le t_0\}$ and $\{D \le d_0\}$
coincide. -/
theorem timeBasedReliability_event_eq {Ω : Type*} (D : Ω → ℝ) {v d₀ : ℝ} (hv : 0 < v) :
    {ω | D ω / v ≤ d₀ / v} = {ω | D ω ≤ d₀} := by
  ext ω
  simp [div_le_div_iff_of_pos_right hv]

theorem timeBasedReliability_prob_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → ℝ) {v d₀ : ℝ} (hv : 0 < v) :
    P.real {ω | D ω / v ≤ d₀ / v} = P.real {ω | D ω ≤ d₀} := by
  rw [timeBasedReliability_event_eq D hv]

/-! ### Two-Turn Service Bracket (`eq:urban-two-turn-bracket`) and Mean Ordering
(`eq:urban-two-turn-means`) -/

/-- **Two-turn service bracket** (`arXiv:2411.16441v3`, eq. `eq:urban-two-turn-bracket`):
on any `IsTypicalPointPLCP` with $\mu > 0$ and $d_0 \ge 0$,
$F_{\mathrm{G}}(d_0) \le \mathbb{P}(D_2 \le d_0) \le F_{\mathrm{E}}(d_0)$. -/
theorem urban_twoTurn_service_bracket {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu d₀ : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) (hmu : 0 < mu) (hd₀ : 0 ≤ d₀) :
    nearestGatewayCDF lam mu d₀ ≤ P.real (twoTurnReachEvent d₀ Φ_L Φ_branches Φ_x) ∧
      P.real (twoTurnReachEvent d₀ Φ_L Φ_branches Φ_x) ≤ euclideanPalmCDF lam mu d₀ :=
  let ⟨_, hG, hE⟩ := theorem5_1_twoTurn_sandwich h hmu hd₀
  ⟨hG, hE⟩

/-- Analytic two-turn service guarantee: if the nearest-gateway lower bound meets target $\eta$ at
distance $d_0 \ge 0$, then the exact two-turn reachability probability meets $\eta$. -/
theorem serviceReliability_twoTurn_sufficient_of_nearestGateway {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu d₀ η : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) (hmu : 0 < mu) (hd₀ : 0 ≤ d₀)
    (hη : serviceReliabilityConstraint (nearestGatewayCDF lam mu) d₀ η) :
    η ≤ P.real (twoTurnReachEvent d₀ Φ_L Φ_branches Φ_x) :=
  hη.trans (urban_twoTurn_service_bracket h hmu hd₀).1

/-- Analytic two-turn impossibility rule: if the Euclidean Palm upper bound falls strictly below
$\eta$ at $d_0 \ge 0$, then the exact two-turn reachability probability cannot reach $\eta$. -/
theorem serviceReliability_twoTurn_impossible_of_euclideanPalm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu d₀ η : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) (hmu : 0 < mu) (hd₀ : 0 ≤ d₀)
    (hη : euclideanPalmCDF lam mu d₀ < η) :
    ¬ (η ≤ P.real (twoTurnReachEvent d₀ Φ_L Φ_branches Φ_x)) :=
  not_le_of_gt (lt_of_le_of_lt (urban_twoTurn_service_bracket h hmu hd₀).2 hη)

/-- Spatial two-turn void probability equals $1 - \mathbb{P}(\text{twoTurnReachEvent } t)$. -/
theorem twoTurnVoid_prob_eq_one_sub_reach {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu t : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) :
    P.real ({ω | Φ_x ω (Icc (-t) t) = 0} ∩
        {ω | Φ_branches ω (twoTurnBranchReachableSet t (Φ_L ω)) = 0}) =
      1 - P.real (twoTurnReachEvent t Φ_L Φ_branches Φ_x) := by
  obtain ⟨E, hE, hEB, hEq⟩ := exists_twoTurnBranchWitness t
  have hae : ∀ᵐ ω ∂P, twoTurnBranchReachableSet t (Φ_L ω) = {z | (Φ_L ω, z) ∈ E} := by
    filter_upwards [ae_singleTurnBox_lt_top h.isPlanarPoissonLineProcess t] with ω hω
    exact hEq (Φ_L ω) hω
  have hreach := reachEvent_prob_eq_one_sub_voidEvent h (twoTurnBranchReachableSet t) hE hEB
    (plcpDirectedMeasure_closedBall_lt_top mu h.isPlanarPoissonLineProcess t) hae
  rw [twoTurnReachEvent_eq, hreach]
  ring

private theorem singleTurnBranchReachableSet_mono {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (μ_L : Measure (ℝ × ℝ)) :
    singleTurnBranchReachableSet t₁ μ_L ⊆ singleTurnBranchReachableSet t₂ μ_L := by
  intro z hz
  rw [singleTurnBranchReachableSet_def] at hz ⊢
  obtain ⟨q, hq, hqm, hrel⟩ := hz
  refine ⟨q, ?_, hqm, ?_⟩
  · rw [mem_singleTurnBox_iff] at hq ⊢
    exact ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  · rw [singleTurnBranchRel_def] at hrel ⊢
    rcases hrel with ⟨h1, h2, h3⟩
    exact ⟨h1, by nlinarith [abs_nonneg (cos q.1)], Metric.closedBall_subset_closedBall ht h3⟩

private theorem nearestGatewayBranchReachableSet_mono {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (μ_L : Measure (ℝ × ℝ)) :
    nearestGatewayBranchReachableSet t₁ μ_L ⊆ nearestGatewayBranchReachableSet t₂ μ_L := by
  rw [nearestGatewayBranchReachableSet_eq_union, nearestGatewayBranchReachableSet_eq_union]
  refine union_subset_union (singleTurnBranchReachableSet_mono ht μ_L) fun z hz ↦ ?_
  rw [mem_nearestGatewaySecondStepSet_iff] at hz ⊢
  obtain ⟨n, q₁, hq₁, q₂, hq₂, hm₁, hm₂, hclose, hrel⟩ := hz
  have hq₁' : q₁ ∈ singleTurnBox t₂ := by
    rw [mem_singleTurnBox_iff] at hq₁ ⊢
    exact ⟨hq₁.1, by linarith [hq₁.2.1], by linarith [hq₁.2.2]⟩
  have hq₂' : q₂ ∈ singleTurnBox t₂ := by
    rw [mem_singleTurnBox_iff] at hq₂ ⊢
    exact ⟨hq₂.1, by linarith [hq₂.2.1], by linarith [hq₂.2.2]⟩
  have hc₁ := twoTurnPairRelN_cos_ge hrel
  have hs₁₂ := twoTurnPairRelN_sin_ge hrel
  have hmem := twoTurnPairRelN_mem_line hrel
  have hlen := (mem_twoTurnPairRelN_iff hc₁ hs₁₂ hmem).mp hrel
  exact ⟨n, q₁, hq₁', q₂, hq₂', hm₁, hm₂, hclose,
    (mem_twoTurnPairRelN_iff hc₁ hs₁₂ hmem).mpr (hlen.trans ht)⟩

/-- For $\lambda \ge 0$ and $\mu \ge 0$, `euclideanPalmSurvival lam mu` is antitone on
$[0, \infty)$. -/
theorem antitoneOn_euclideanPalmSurvival {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    AntitoneOn (euclideanPalmSurvival lam mu) (Ici 0) := by
  obtain ⟨Ω, _, P, Φ_L, Φ_branches, Φ_x, hPLCP⟩ := exists_typicalPointPLCP hlam hmu
  have := hPLCP.isProbabilityMeasure
  intro t₁ ht₁ t₂ ht₂ hle
  rw [← theorem5_1_euclideanPalm_survival hPLCP ht₁, ← theorem5_1_euclideanPalm_survival hPLCP ht₂]
  refine measureReal_mono fun ω ⟨hx, hb⟩ ↦ ⟨?_, ?_⟩
  · exact measure_mono_null (Icc_subset_Icc (by linarith) hle) hx
  · exact measure_mono_null (Metric.closedBall_subset_closedBall hle) hb

/-- For $\lambda \ge 0$ and $\mu > 0$, `euclideanPalmSurvival lam mu` is integrable on
$(0, \infty)$. -/
theorem integrableOn_euclideanPalmSurvival {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    IntegrableOn (euclideanPalmSurvival lam mu) (Ioi 0) := by
  refine (integrableOn_exp_neg_two_mu hmu).mono'
    (aestronglyMeasurable_of_antitoneOn_Ici (antitoneOn_euclideanPalmSurvival hlam hmu.le)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hpos : 0 ≤ euclideanPalmSurvival lam mu t := by
    rw [euclideanPalmSurvival_def]; exact (exp_pos _).le
  rw [Real.norm_of_nonneg hpos]
  have ⟨h1, h2⟩ := theorem5_1_analytical_sandwich hlam hmu ht.le
  rw [typicalPointCDF_eq_one_sub, nearestGatewayCDF_eq_one_sub] at h1
  rw [nearestGatewayCDF_eq_one_sub, euclideanPalmCDF_eq_one_sub] at h2
  exact (by linarith : euclideanPalmSurvival lam mu t ≤ typicalPointSurvival lam mu t).trans
    (typicalPointSurvival_le_exp_neg_two_mu hlam hmu.le)

/-- For $\lambda \ge 0$ and $\mu \ge 0$, `nearestGatewaySurvival lam mu` is antitone on
$[0, \infty)$. -/
theorem antitoneOn_nearestGatewaySurvival {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    AntitoneOn (nearestGatewaySurvival lam mu) (Ici 0) := by
  obtain ⟨Ω, _, P, Φ_L, Φ_branches, Φ_x, hPLCP⟩ := exists_typicalPointPLCP hlam hmu
  have := hPLCP.isProbabilityMeasure
  intro t₁ ht₁ t₂ ht₂ hle
  rw [← theorem5_1_nearestGateway_survival hPLCP ht₁,
    ← theorem5_1_nearestGateway_survival hPLCP ht₂, nearestGatewayVoidEvent_eq,
    nearestGatewayVoidEvent_eq]
  refine measureReal_mono fun ω ⟨hx, hb⟩ ↦ ⟨?_, ?_⟩
  · exact measure_mono_null (Icc_subset_Icc (by linarith) hle) hx
  · exact measure_mono_null (nearestGatewayBranchReachableSet_mono hle (Φ_L ω)) hb

/-- For $\lambda \ge 0$ and $\mu > 0$, `nearestGatewaySurvival lam mu` is integrable on
$(0, \infty)$. -/
theorem integrableOn_nearestGatewaySurvival {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    IntegrableOn (nearestGatewaySurvival lam mu) (Ioi 0) := by
  refine (integrableOn_exp_neg_two_mu hmu).mono'
    (aestronglyMeasurable_of_antitoneOn_Ici (antitoneOn_nearestGatewaySurvival hlam hmu.le)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ⟨h1, h2⟩ := theorem5_1_analytical_sandwich hlam hmu ht.le
  rw [typicalPointCDF_eq_one_sub, nearestGatewayCDF_eq_one_sub] at h1
  rw [nearestGatewayCDF_eq_one_sub, euclideanPalmCDF_eq_one_sub] at h2
  have hpos : 0 ≤ nearestGatewaySurvival lam mu t := by
    have he : 0 ≤ euclideanPalmSurvival lam mu t := by
      rw [euclideanPalmSurvival_def]; exact (exp_pos _).le
    linarith
  rw [Real.norm_of_nonneg hpos]
  exact (by linarith : nearestGatewaySurvival lam mu t ≤ typicalPointSurvival lam mu t).trans
    (typicalPointSurvival_le_exp_neg_two_mu hlam hmu.le)

/-- Pure analytical two-turn mean-distance ordering
$\mathbb{E}[R] \le \mathbb{E}[D_{\mathrm{G}}] \le \mathbb{E}[D_{\mathrm{P}}]$
for all $\lambda \ge 0$ and $\mu > 0$ (`arXiv:2411.16441v3`, eq. `eq:urban-two-turn-means`). -/
theorem urban_twoTurn_analytical_mean_ordering {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    expectedPickupDistance (euclideanPalmSurvival lam mu) ≤
        expectedPickupDistance (nearestGatewaySurvival lam mu) ∧
      expectedPickupDistance (nearestGatewaySurvival lam mu) ≤
        expectedPickupDistance (typicalPointSurvival lam mu) := by
  rw [expectedPickupDistance_def, expectedPickupDistance_def, expectedPickupDistance_def]
  refine ⟨setIntegral_mono_on (integrableOn_euclideanPalmSurvival hlam hmu)
      (integrableOn_nearestGatewaySurvival hlam hmu) measurableSet_Ioi fun t ht ↦ ?_,
    setIntegral_mono_on (integrableOn_nearestGatewaySurvival hlam hmu)
      (integrableOn_typicalPointSurvival hlam hmu) measurableSet_Ioi fun t ht ↦ ?_⟩
  · have h2 := (theorem5_1_analytical_sandwich hlam hmu ht.le).2
    rw [nearestGatewayCDF_eq_one_sub, euclideanPalmCDF_eq_one_sub] at h2
    linarith
  · have h1 := (theorem5_1_analytical_sandwich hlam hmu ht.le).1
    rw [typicalPointCDF_eq_one_sub, nearestGatewayCDF_eq_one_sub] at h1
    linarith

/-- **Full Two-Turn Mean-Distance Ordering** (`arXiv:2411.16441v3`, eq. `eq:urban-two-turn-means`):
on any genuine spatial `IsTypicalPointPLCP` with $\mu > 0$, any a.e.-nonnegative `AEMeasurable`
two-turn nearest-neighbor distance $D_2$ whose distribution function matches
`twoTurnReachEvent` on $[0, \infty)$ is integrable and satisfies
$\mathbb{E}[R] \le \mathbb{E}[D_2] \le \mathbb{E}[D_{\mathrm{G}}] \le
\mathbb{E}[D_{\mathrm{P}}]$, with $\mathbb{E}[D_2] = \int_0^\infty (1 -
\mathbb{P}(\text{twoTurnReachEvent } t))\,\mathrm{d}t$. -/
theorem urban_twoTurn_mean_ordering {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) (hmu : 0 < mu)
    {D₂ : Ω → ℝ} (hD₂_meas : AEMeasurable D₂ P) (hD₂_nn : 0 ≤ᵐ[P] D₂)
    (hD₂_cdf : ∀ t, 0 ≤ t →
      P.real {ω | D₂ ω ≤ t} = P.real (twoTurnReachEvent t Φ_L Φ_branches Φ_x)) :
    Integrable D₂ P ∧
      ∫ ω, D₂ ω ∂P =
        expectedPickupDistance (fun t ↦ 1 - P.real (twoTurnReachEvent t Φ_L Φ_branches Φ_x)) ∧
      expectedPickupDistance (euclideanPalmSurvival lam mu) ≤ ∫ ω, D₂ ω ∂P ∧
      ∫ ω, D₂ ω ∂P ≤ expectedPickupDistance (nearestGatewaySurvival lam mu) ∧
      expectedPickupDistance (nearestGatewaySurvival lam mu) ≤
        expectedPickupDistance (typicalPointSurvival lam mu) := by
  have := h.isProbabilityMeasure
  have htail_eq : ∀ t, 0 ≤ t →
      P.real {ω | t < D₂ ω} = 1 - P.real (twoTurnReachEvent t Φ_L Φ_branches Φ_x) := by
    intro t ht
    have hms : NullMeasurableSet {ω | D₂ ω ≤ t} P := hD₂_meas.nullMeasurable measurableSet_Iic
    have hcompl : {ω | t < D₂ ω} = {ω | D₂ ω ≤ t}ᶜ := by ext ω; simp [not_le]
    rw [hcompl, probReal_compl_eq_one_sub₀ hms, hD₂_cdf t ht]
  have hanti_tail : Antitone (fun t : ℝ ↦ P.real {ω | t < D₂ ω}) := fun t₁ t₂ hle ↦
    measureReal_mono fun _ hω ↦ lt_of_le_of_lt hle hω
  have hbounds : ∀ t ∈ Ioi (0 : ℝ),
      euclideanPalmSurvival lam mu t ≤ P.real {ω | t < D₂ ω} ∧
        P.real {ω | t < D₂ ω} ≤ nearestGatewaySurvival lam mu t := by
    intro t ht
    rw [htail_eq t ht.le]
    obtain ⟨_, hG, hE⟩ := theorem5_1_twoTurn_sandwich h hmu ht.le
    rw [nearestGatewayCDF_eq_one_sub] at hG
    rw [euclideanPalmCDF_eq_one_sub] at hE
    exact ⟨by linarith, by linarith⟩
  have htail_int : IntegrableOn (fun t : ℝ ↦ P.real {ω | t < D₂ ω}) (Ioi 0) := by
    refine (integrableOn_nearestGatewaySurvival h.lam_nonneg hmu).mono'
      hanti_tail.measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (hbounds t ht).2
  have hD₂_int : Integrable D₂ P := by
    refine ⟨hD₂_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∫⁻ ω, ‖D₂ ω‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (D₂ ω) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hD₂_nn] with ω hω
      rw [Real.eNorm_eq_ofReal hω]
    rw [hnorm, lintegral_eq_lintegral_meas_lt P hD₂_nn hD₂_meas]
    have hofReal :
        (∫⁻ t in Ioi (0 : ℝ), P {ω | t < D₂ ω}) =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (P.real {ω | t < D₂ ω}) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    rw [hofReal]
    exact htail_int.lintegral_lt_top
  have hE_eq : ∫ ω, D₂ ω ∂P =
      expectedPickupDistance (fun t ↦ 1 - P.real (twoTurnReachEvent t Φ_L Φ_branches Φ_x)) := by
    rw [expectedPickupDistance_eq_integral_tail P hD₂_int hD₂_nn, expectedPickupDistance_def,
      expectedPickupDistance_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ htail_eq t ht.le
  have hE_tail : ∫ ω, D₂ ω ∂P = ∫ t in Ioi (0 : ℝ), P.real {ω | t < D₂ ω} := by
    rw [expectedPickupDistance_eq_integral_tail P hD₂_int hD₂_nn, expectedPickupDistance_def]
  have hRG : expectedPickupDistance (euclideanPalmSurvival lam mu) ≤ ∫ ω, D₂ ω ∂P := by
    rw [hE_tail, expectedPickupDistance_def]
    exact setIntegral_mono_on (integrableOn_euclideanPalmSurvival h.lam_nonneg hmu)
      htail_int measurableSet_Ioi fun t ht ↦ (hbounds t ht).1
  have hGD : ∫ ω, D₂ ω ∂P ≤ expectedPickupDistance (nearestGatewaySurvival lam mu) := by
    rw [hE_tail, expectedPickupDistance_def]
    exact setIntegral_mono_on htail_int
      (integrableOn_nearestGatewaySurvival h.lam_nonneg hmu) measurableSet_Ioi fun t ht ↦
        (hbounds t ht).2
  exact ⟨hD₂_int, hE_eq, hRG, hGD,
    (urban_twoTurn_analytical_mean_ordering h.lam_nonneg hmu).2⟩

/-! ## Section 8.3: Bias of a Matched-Intensity Planar Poisson Surrogate (Theorem 8.1) -/

/-- Matched-intensity planar PPP areal intensity $\rho = \pi \lambda \mu$
(`arXiv:2411.16441v3`, eq. `eq:planar-intensity`). -/
noncomputable def matchedPPPIntensity (lam mu : ℝ) : ℝ :=
  π * lam * mu

theorem matchedPPPIntensity_def (lam mu : ℝ) :
    matchedPPPIntensity lam mu = π * lam * mu := by
  unfold matchedPPPIntensity; rfl

/-- Nearest-neighbor distribution function $F_{\mathrm{PPP}}(t) = 1 - \exp(-\pi^2\lambda\mu t^2)$
of a matched-intensity planar PPP (`arXiv:2411.16441v3`, eq. `eq:matched-PPP`). -/
noncomputable def planarPPPNearestCDF (lam mu t : ℝ) : ℝ :=
  1 - exp (-π ^ 2 * lam * mu * t ^ 2)

theorem planarPPPNearestCDF_def (lam mu t : ℝ) :
    planarPPPNearestCDF lam mu t = 1 - exp (-π ^ 2 * lam * mu * t ^ 2) := by
  unfold planarPPPNearestCDF; rfl

/-- Identification of `planarPPPNearestCDF` with the 2D Poisson spherical contact distribution
at intensity $\pi\lambda\mu \cdot \mathrm{vol}$. -/
theorem planarPPPNearestCDF_eq_sphericalContact {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_PPP : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P Φ_PPP
      (((NNReal.pi * ⟨lam, hlam⟩ * ⟨mu, hmu⟩ : ℝ≥0) : ℝ≥0∞) •
        (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (x : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    (P.sphericalContact Φ_PPP x t).toReal = planarPPPNearestCDF lam mu t := by
  rw [hPPP.toReal_sphericalContact_smul_volume x ht, planarPPPNearestCDF_def]
  have hvol : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = π := by
    rw [Measure.real, EuclideanSpace.volume_closedBall_fin_two 0 1]
    simp [pi_pos.le]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
    finrank_euclideanSpace_fin
  have hrate : ((NNReal.pi * ⟨lam, hlam⟩ * ⟨mu, hmu⟩ : ℝ≥0) : ℝ) = π * lam * mu := rfl
  rw [hvol, hdim, hrate]
  congr 2
  ring

/-- Exponent $A(t) = 2\mu t + 4\lambda t - \frac{2\lambda}{\mu}(1 - e^{-2\mu t})$ (with $0$ at
$\mu = 0$) of the typical-point one-turn survival law $S_{\mathrm{P}}(t) = e^{-A(t)}$
(`arXiv:2411.16441v3`, Theorem 8.1). -/
noncomputable def typicalPointExponent (lam mu t : ℝ) : ℝ :=
  if mu = 0 then 0 else 2 * mu * t + 4 * lam * t - (2 * lam / mu) * (1 - exp (-2 * mu * t))

theorem typicalPointExponent_of_ne_zero {lam mu : ℝ} (hmu : mu ≠ 0) (t : ℝ) :
    typicalPointExponent lam mu t =
      2 * mu * t + 4 * lam * t - (2 * lam / mu) * (1 - exp (-2 * mu * t)) := by
  unfold typicalPointExponent; simp [hmu]

@[simp]
theorem typicalPointExponent_mu_zero (lam t : ℝ) :
    typicalPointExponent lam 0 t = 0 := by
  unfold typicalPointExponent; simp

@[simp]
theorem typicalPointExponent_zero (lam mu : ℝ) :
    typicalPointExponent lam mu 0 = 0 := by
  unfold typicalPointExponent
  split_ifs <;> simp

theorem typicalPointSurvival_eq_exp_neg_exponent (lam mu t : ℝ) :
    typicalPointSurvival lam mu t = exp (-typicalPointExponent lam mu t) := by
  by_cases hmu : mu = 0
  · subst hmu
    simp [typicalPointSurvival_mu_zero]
  · rw [typicalPointSurvival_of_ne_zero hmu, typicalPointExponent_of_ne_zero hmu]
    congr 1
    ring

/-- Crossing difference function $g(t) = \pi^2\lambda\mu t^2 - A(t)$ from **Theorem 8.1**
(`arXiv:2411.16441v3`, `thm:unique-crossing`). -/
noncomputable def crossingDiffFunc (lam mu t : ℝ) : ℝ :=
  π ^ 2 * lam * mu * t ^ 2 - typicalPointExponent lam mu t

theorem crossingDiffFunc_def (lam mu t : ℝ) :
    crossingDiffFunc lam mu t = π ^ 2 * lam * mu * t ^ 2 - typicalPointExponent lam mu t := by
  unfold crossingDiffFunc; rfl

theorem crossingDiffFunc_of_ne_zero {lam mu : ℝ} (hmu : mu ≠ 0) (t : ℝ) :
    crossingDiffFunc lam mu t =
      π ^ 2 * lam * mu * t ^ 2 - (2 * mu + 4 * lam) * t +
        (2 * lam / mu) * (1 - exp (-2 * mu * t)) := by
  rw [crossingDiffFunc_def, typicalPointExponent_of_ne_zero hmu]
  ring

@[simp]
theorem crossingDiffFunc_zero (lam mu : ℝ) :
    crossingDiffFunc lam mu 0 = 0 := by
  simp [crossingDiffFunc_def]

/-- First derivative $g'(t) = 2\pi^2\lambda\mu t - (2\mu + 4\lambda) + 4\lambda e^{-2\mu t}$
of `crossingDiffFunc lam mu` for $\mu \neq 0$. -/
noncomputable def crossingDiffDeriv (lam mu t : ℝ) : ℝ :=
  2 * π ^ 2 * lam * mu * t - (2 * mu + 4 * lam) + 4 * lam * exp (-2 * mu * t)

theorem crossingDiffDeriv_def (lam mu t : ℝ) :
    crossingDiffDeriv lam mu t =
      2 * π ^ 2 * lam * mu * t - (2 * mu + 4 * lam) + 4 * lam * exp (-2 * mu * t) := by
  unfold crossingDiffDeriv; rfl

@[simp]
theorem crossingDiffDeriv_zero (lam mu : ℝ) :
    crossingDiffDeriv lam mu 0 = -2 * mu := by
  rw [crossingDiffDeriv_def]
  simp

/-- Second derivative $g''(t) = 2\lambda\mu(\pi^2 - 4 e^{-2\mu t})$ from the proof of
**Theorem 8.1** (`arXiv:2411.16441v3`, Section 8.3). -/
noncomputable def crossingDiffSecondDeriv (lam mu t : ℝ) : ℝ :=
  2 * lam * mu * (π ^ 2 - 4 * exp (-2 * mu * t))

theorem crossingDiffSecondDeriv_def (lam mu t : ℝ) :
    crossingDiffSecondDeriv lam mu t = 2 * lam * mu * (π ^ 2 - 4 * exp (-2 * mu * t)) := by
  unfold crossingDiffSecondDeriv; rfl

/-- For $\mu \neq 0$, `crossingDiffFunc lam mu` has derivative `crossingDiffDeriv lam mu t`
at $t$. -/
theorem hasDerivAt_crossingDiffFunc {lam mu : ℝ} (hmu : mu ≠ 0) (t : ℝ) :
    HasDerivAt (crossingDiffFunc lam mu) (crossingDiffDeriv lam mu t) t := by
  have heq : crossingDiffFunc lam mu = fun τ ↦
      π ^ 2 * lam * mu * τ ^ 2 - (2 * mu + 4 * lam) * τ +
        (2 * lam / mu) * (1 - exp (-2 * mu * τ)) :=
    funext (crossingDiffFunc_of_ne_zero hmu)
  rw [heq, crossingDiffDeriv_def]
  have h1 : HasDerivAt (fun τ : ℝ ↦ π ^ 2 * lam * mu * τ ^ 2) (2 * π ^ 2 * lam * mu * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul (π ^ 2 * lam * mu) using 1; ring
  have h2 : HasDerivAt (fun τ : ℝ ↦ (2 * mu + 4 * lam) * τ) (2 * mu + 4 * lam) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * mu + 4 * lam)
  have h3 : HasDerivAt (fun τ : ℝ ↦ (2 * lam / mu) * (1 - exp (-2 * mu * τ)))
      (4 * lam * exp (-2 * mu * t)) t := by
    have hexp : HasDerivAt (fun τ : ℝ ↦ exp (-2 * mu * τ)) (-2 * mu * exp (-2 * mu * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 * mu)).exp
    convert ((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul (2 * lam / mu) using 1
    field_simp [hmu]
    ring
  exact (h1.sub h2).add h3

/-- `crossingDiffDeriv lam mu` has derivative `crossingDiffSecondDeriv lam mu t` at $t$. -/
theorem hasDerivAt_crossingDiffDeriv (lam mu t : ℝ) :
    HasDerivAt (crossingDiffDeriv lam mu) (crossingDiffSecondDeriv lam mu t) t := by
  have heq : crossingDiffDeriv lam mu = fun τ ↦
      2 * π ^ 2 * lam * mu * τ - (2 * mu + 4 * lam) + 4 * lam * exp (-2 * mu * τ) :=
    funext (crossingDiffDeriv_def lam mu)
  rw [heq, crossingDiffSecondDeriv_def]
  have h1 : HasDerivAt (fun τ : ℝ ↦ 2 * π ^ 2 * lam * mu * τ - (2 * mu + 4 * lam))
      (2 * π ^ 2 * lam * mu) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * π ^ 2 * lam * mu)).sub_const (2 * mu + 4 * lam)
  have h2 : HasDerivAt (fun τ : ℝ ↦ 4 * lam * exp (-2 * mu * τ))
      (-8 * lam * mu * exp (-2 * mu * t)) t := by
    have hexp : HasDerivAt (fun τ : ℝ ↦ exp (-2 * mu * τ)) (-2 * mu * exp (-2 * mu * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 * mu)).exp
    convert hexp.const_mul (4 * lam) using 1; ring
  convert h1.add h2 using 1; ring

private theorem two_lt_pi_aux : 2 < π := by
  refine lt_of_le_of_ne two_le_pi fun h ↦ ?_
  have h1 : sin 1 < 1 := sin_lt zero_lt_one
  have h2 : sin (π / 2) = 1 := sin_pi_div_two
  rw [← h] at h2
  norm_num at h2
  linarith

/-- For $\lambda > 0$, $\mu > 0$, and $t \ge 0$,
$g''(t) = 2\lambda\mu(\pi^2 - 4 e^{-2\mu t}) \ge 2\lambda\mu(\pi^2 - 4) > 0$. -/
theorem crossingDiffSecondDeriv_ge_and_pos {lam mu t : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (ht : 0 ≤ t) :
    2 * lam * mu * (π ^ 2 - 4) ≤ crossingDiffSecondDeriv lam mu t ∧
      0 < crossingDiffSecondDeriv lam mu t := by
  rw [crossingDiffSecondDeriv_def]
  have hexp : exp (-2 * mu * t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hlm : 0 < lam * mu := mul_pos hlam hmu
  have hpi2 : 4 < π ^ 2 := by nlinarith [two_lt_pi_aux]
  have hge : 2 * lam * mu * (π ^ 2 - 4) ≤
      2 * lam * mu * (π ^ 2 - 4 * exp (-2 * mu * t)) := by nlinarith
  have hpos : 0 < 2 * lam * mu * (π ^ 2 - 4) := by nlinarith
  exact ⟨hge, lt_of_lt_of_le hpos hge⟩

/-- $g'$ is strictly increasing on $[0, \infty)$ for $\lambda > 0$ and $\mu > 0$. -/
theorem strictMonoOn_crossingDiffDeriv {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    StrictMonoOn (crossingDiffDeriv lam mu) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact Continuous.continuousOn
      (by simp_rw [show crossingDiffDeriv lam mu = _ from funext (crossingDiffDeriv_def lam mu)]
          fun_prop)
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hasDerivAt_crossingDiffDeriv lam mu t).deriv]
    exact (crossingDiffSecondDeriv_ge_and_pos hlam hmu ht.le).2

/-- For $\lambda > 0$ and $\mu > 0$, `crossingDiffFunc lam mu` is strictly convex on $[0, \infty)$.
-/
theorem strictConvexOn_crossingDiffFunc {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    StrictConvexOn ℝ (Ici 0) (crossingDiffFunc lam mu) := by
  have hEq : deriv (crossingDiffFunc lam mu) = crossingDiffDeriv lam mu :=
    funext fun s ↦ (hasDerivAt_crossingDiffFunc hmu.ne' s).deriv
  have hmono : StrictMonoOn (deriv (crossingDiffFunc lam mu)) (interior (Ici 0)) := by
    rw [hEq, interior_Ici]
    exact (strictMonoOn_crossingDiffDeriv hlam hmu).mono Ioi_subset_Ici_self
  exact hmono.strictConvexOn_of_deriv (convex_Ici 0)
    (Continuous.continuousOn
      (by simp_rw [show crossingDiffFunc lam mu = _ from
            funext (crossingDiffFunc_of_ne_zero hmu.ne')]
          fun_prop))

/-- Equality of $F_{\mathrm{P}}(t)$ and $F_{\mathrm{PPP}}(t)$ is equivalent to $g(t) = 0$. -/
theorem theorem8_1_crossing_iff (lam mu t : ℝ) :
    typicalPointCDF lam mu t = planarPPPNearestCDF lam mu t ↔
      crossingDiffFunc lam mu t = 0 := by
  rw [typicalPointCDF_eq_one_sub, typicalPointSurvival_eq_exp_neg_exponent,
    planarPPPNearestCDF_def, crossingDiffFunc_def, sub_right_inj, exp_eq_exp]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- $F_{\mathrm{P}}(t) > F_{\mathrm{PPP}}(t)$ if and only if $g(t) < 0$. -/
theorem typicalPointCDF_gt_planarPPPNearestCDF_iff (lam mu t : ℝ) :
    planarPPPNearestCDF lam mu t < typicalPointCDF lam mu t ↔
      crossingDiffFunc lam mu t < 0 := by
  rw [typicalPointCDF_eq_one_sub, typicalPointSurvival_eq_exp_neg_exponent,
    planarPPPNearestCDF_def, crossingDiffFunc_def, sub_lt_sub_iff_left, exp_lt_exp]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- $F_{\mathrm{P}}(t) < F_{\mathrm{PPP}}(t)$ if and only if $g(t) > 0$. -/
theorem typicalPointCDF_lt_planarPPPNearestCDF_iff (lam mu t : ℝ) :
    typicalPointCDF lam mu t < planarPPPNearestCDF lam mu t ↔
      0 < crossingDiffFunc lam mu t := by
  rw [typicalPointCDF_eq_one_sub, typicalPointSurvival_eq_exp_neg_exponent,
    planarPPPNearestCDF_def, crossingDiffFunc_def, sub_lt_sub_iff_left, exp_lt_exp]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem sign_of_strictConvexOn_zero_root {f : ℝ → ℝ} {tStar : ℝ}
    (hconv : StrictConvexOn ℝ (Ici 0) f) (hf0 : f 0 = 0) (htStar : 0 < tStar)
    (hroot : f tStar = 0) :
    (∀ t, 0 < t → t < tStar → f t < 0) ∧ (∀ t, tStar < t → 0 < f t) := by
  have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := self_mem_Ici
  constructor
  · intro t ht0 htt
    have ha : 0 < t / tStar := div_pos ht0 htStar
    have hb : 0 < 1 - t / tStar := by rw [sub_pos, div_lt_one htStar]; exact htt
    have hcomb : (1 - t / tStar) • (0 : ℝ) + (t / tStar) • tStar = t := by
      simp [smul_eq_mul, div_mul_cancel₀ t htStar.ne']
    have hineq := hconv.2 h0_mem htStar.le htStar.ne hb ha (sub_add_cancel 1 (t / tStar))
    rw [hcomb, hf0, hroot] at hineq
    simpa using hineq
  · intro t htt
    have ht0 : 0 < t := lt_trans htStar htt
    have ha : 0 < tStar / t := div_pos htStar ht0
    have hb : 0 < 1 - tStar / t := by rw [sub_pos, div_lt_one ht0]; exact htt
    have hcomb : (1 - tStar / t) • (0 : ℝ) + (tStar / t) • t = tStar := by
      simp [smul_eq_mul, div_mul_cancel₀ tStar ht0.ne']
    have hineq := hconv.2 h0_mem ht0.le ht0.ne hb ha (sub_add_cancel 1 (tStar / t))
    rw [hcomb, hf0, hroot] at hineq
    simp only [smul_eq_mul, mul_zero, zero_add] at hineq
    exact (mul_pos_iff_of_pos_left ha).mp hineq

/-- **Theorem 8.1 (Existence & Uniqueness of Positive Root)** (`arXiv:2411.16441v3`,
`thm:unique-crossing`): for $\lambda > 0$ and $\mu > 0$, there exists a unique $t^\star > 0$
such that $F_{\mathrm{P}}(t^\star) = F_{\mathrm{PPP}}(t^\star)$. -/
theorem theorem8_1_existsUnique_pos_root {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    ∃! tStar : ℝ, 0 < tStar ∧
      typicalPointCDF lam mu tStar = planarPPPNearestCDF lam mu tStar := by
  set t₁ : ℝ := 1 / (2 * π ^ 2 * lam)
  set t₂ : ℝ := (2 * mu + 4 * lam + 1) / (π ^ 2 * lam * mu)
  have hpi : 0 < π := pi_pos
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; positivity
  have ht₁_lt_t₂ : t₁ < t₂ := by
    dsimp [t₁, t₂]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpl : 0 < π ^ 2 * lam := by positivity
    nlinarith
  have hanti : StrictAntiOn (crossingDiffFunc lam mu) (Icc 0 t₁) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 t₁)
    · exact Continuous.continuousOn
        (by simp_rw [show crossingDiffFunc lam mu = _ from
              funext (crossingDiffFunc_of_ne_zero hmu.ne')]
            fun_prop)
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_crossingDiffFunc hmu.ne' t).deriv, crossingDiffDeriv_def]
      have hexp : exp (-2 * mu * t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [ht.1])
      have hmul : 2 * π ^ 2 * lam * mu * t < 2 * π ^ 2 * lam * mu * t₁ :=
        mul_lt_mul_of_pos_left ht.2 (by positivity)
      have ht₁_eval : 2 * π ^ 2 * lam * mu * t₁ = mu := by
        dsimp [t₁]; field_simp [hpi.ne', hlam.ne']
      nlinarith
  have hneg : crossingDiffFunc lam mu t₁ < 0 := by
    have hlt := hanti (left_mem_Icc.mpr ht₁_pos.le) (right_mem_Icc.mpr ht₁_pos.le) ht₁_pos
    rwa [crossingDiffFunc_zero] at hlt
  have hpos : 0 < crossingDiffFunc lam mu t₂ := by
    have ht₂_pos : 0 < t₂ := lt_trans ht₁_pos ht₁_lt_t₂
    rw [crossingDiffFunc_of_ne_zero hmu.ne']
    have hexp : 0 ≤ (2 * lam / mu) * (1 - exp (-2 * mu * t₂)) :=
      mul_nonneg (by positivity)
        (by linarith [exp_le_one_iff.mpr (by nlinarith : -2 * mu * t₂ ≤ 0)])
    have hquad : π ^ 2 * lam * mu * t₂ ^ 2 - (2 * mu + 4 * lam) * t₂ = t₂ := by
      have h1 : π ^ 2 * lam * mu * t₂ = 2 * mu + 4 * lam + 1 := by
        dsimp [t₂]; field_simp [hpi.ne', hlam.ne', hmu.ne']
      calc π ^ 2 * lam * mu * t₂ ^ 2 - (2 * mu + 4 * lam) * t₂
          = (π ^ 2 * lam * mu * t₂ - (2 * mu + 4 * lam)) * t₂ := by ring
        _ = t₂ := by rw [h1]; ring
    linarith
  have hcont : ContinuousOn (crossingDiffFunc lam mu) (Icc t₁ t₂) :=
    Continuous.continuousOn
      (by simp_rw [show crossingDiffFunc lam mu = _ from
            funext (crossingDiffFunc_of_ne_zero hmu.ne')]
          fun_prop)
  obtain ⟨tStar, htStar_mem, htStar_root⟩ :=
    intermediate_value_Icc ht₁_lt_t₂.le hcont ⟨hneg.le, hpos.le⟩
  have htStar_pos : 0 < tStar := lt_of_lt_of_le ht₁_pos htStar_mem.1
  refine ⟨tStar, ⟨htStar_pos, (theorem8_1_crossing_iff lam mu tStar).mpr htStar_root⟩, ?_⟩
  rintro t ⟨ht_pos, ht_cross⟩
  have ht_root := (theorem8_1_crossing_iff lam mu t).mp ht_cross
  have hsign := sign_of_strictConvexOn_zero_root (strictConvexOn_crossingDiffFunc hlam hmu)
    (crossingDiffFunc_zero lam mu) htStar_pos htStar_root
  rcases lt_trichotomy t tStar with hlt | rfl | hgt
  · exact False.elim ((ne_of_lt (hsign.1 t ht_pos hlt)) ht_root)
  · rfl
  · exact False.elim ((ne_of_gt (hsign.2 t hgt)) ht_root)

/-- **Theorem 8.1 (Crossing Order, `eq:crossing-order`)**: at the positive crossing point
$t^\star > 0$, $F_{\mathrm{P}}(t) > F_{\mathrm{PPP}}(t)$ for $0 < t < t^\star$ and
$F_{\mathrm{P}}(t) < F_{\mathrm{PPP}}(t)$ for $t > t^\star$. -/
theorem theorem8_1_crossing_order {lam mu tStar : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (htStar : 0 < tStar)
    (hcross : typicalPointCDF lam mu tStar = planarPPPNearestCDF lam mu tStar) :
    (∀ t, 0 < t → t < tStar → planarPPPNearestCDF lam mu t < typicalPointCDF lam mu t) ∧
      (∀ t, tStar < t → typicalPointCDF lam mu t < planarPPPNearestCDF lam mu t) := by
  have hroot := (theorem8_1_crossing_iff lam mu tStar).mp hcross
  have hsign := sign_of_strictConvexOn_zero_root (strictConvexOn_crossingDiffFunc hlam hmu)
    (crossingDiffFunc_zero lam mu) htStar hroot
  exact ⟨fun t ht0 htt ↦ (typicalPointCDF_gt_planarPPPNearestCDF_iff lam mu t).mpr
      (hsign.1 t ht0 htt),
    fun t htt ↦ (typicalPointCDF_lt_planarPPPNearestCDF_iff lam mu t).mpr (hsign.2 t htt)⟩

/-- **Theorem 8.1 (Unique Crossing with the Planar Surrogate)** (`arXiv:2411.16441v3`,
`thm:unique-crossing`, eq. `eq:crossing-order`): for $\lambda > 0$ and $\mu > 0$, there exists a
unique $t^\star > 0$ such that $F_{\mathrm{P}}(t) > F_{\mathrm{PPP}}(t)$ for $0 < t < t^\star$
and $F_{\mathrm{P}}(t) < F_{\mathrm{PPP}}(t)$ for $t > t^\star$. -/
theorem theorem8_1_unique_crossing {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    ∃! tStar : ℝ, 0 < tStar ∧
      (∀ t, 0 < t → t < tStar → planarPPPNearestCDF lam mu t < typicalPointCDF lam mu t) ∧
      (∀ t, tStar < t → typicalPointCDF lam mu t < planarPPPNearestCDF lam mu t) := by
  obtain ⟨tStar, ⟨htStar_pos, htStar_cross⟩, _⟩ := theorem8_1_existsUnique_pos_root hlam hmu
  obtain ⟨hlt_part, hgt_part⟩ := theorem8_1_crossing_order hlam hmu htStar_pos htStar_cross
  refine ⟨tStar, ⟨htStar_pos, hlt_part, hgt_part⟩, ?_⟩
  rintro t' ⟨ht'_pos, hlt', hgt'⟩
  rcases lt_trichotomy t' tStar with hlt | rfl | hgt
  · have hm : 0 < (t' + tStar) / 2 := by linarith
    have h1 := hlt_part ((t' + tStar) / 2) hm (by linarith)
    have h2 := hgt' ((t' + tStar) / 2) (by linarith)
    exact False.elim (not_lt.mpr h1.le h2)
  · rfl
  · have hm : 0 < (tStar + t') / 2 := by linarith
    have h1 := hlt' ((tStar + t') / 2) hm (by linarith)
    have h2 := hgt_part ((tStar + t') / 2) (by linarith)
    exact False.elim (not_lt.mpr h1.le h2)

/-- Relating the law CDF `cdf μ t` to the event probability `P.real {ω | D ω ≤ t}` via
`ProbabilityTheory.cdf_eq_real`. -/
theorem cdf_hasLaw_eq_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Ω → ℝ} {μ : Measure ℝ} (hD : HasLaw D μ P) (t : ℝ) :
    cdf μ t = P.real {ω | D ω ≤ t} := by
  have : IsProbabilityMeasure μ :=
    hD.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  rw [cdf_eq_real, ← hD.map_eq, Measure.real,
    Measure.map_apply_of_aemeasurable hD.aemeasurable measurableSet_Iic, ← Measure.real_def]
  rfl

/-- **First-Order Stochastic Non-Comparability** (`arXiv:2411.16441v3`, Section 8.3): for any
$\lambda > 0$ and $\mu > 0$, random variables $D_{\mathrm{PLCP}}$ and $D_{\mathrm{PPP}}$ whose
laws match `typicalPointCDF lam mu` and `planarPPPNearestCDF lam mu` on $[0, \infty)$ are not
ordered by first-order stochastic dominance and cannot satisfy either
$D_{\mathrm{PLCP}} \le D_{\mathrm{PPP}}$ a.s. or $D_{\mathrm{PPP}} \le D_{\mathrm{PLCP}}$ a.s.
-/
theorem theorem8_1_not_stochastically_comparable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {D_PLCP D_PPP : Ω → ℝ} {μ_PLCP μ_PPP : Measure ℝ}
    (hPLCP : HasLaw D_PLCP μ_PLCP P) (hPPP : HasLaw D_PPP μ_PPP P)
    (hcdf_PLCP : ∀ t, 0 ≤ t → cdf μ_PLCP t = typicalPointCDF lam mu t)
    (hcdf_PPP : ∀ t, 0 ≤ t → cdf μ_PPP t = planarPPPNearestCDF lam mu t) :
    ¬ (∀ x, cdf μ_PPP x ≤ cdf μ_PLCP x) ∧
      ¬ (∀ x, cdf μ_PLCP x ≤ cdf μ_PPP x) ∧
      ¬ (∀ᵐ ω ∂P, D_PLCP ω ≤ D_PPP ω) ∧
      ¬ (∀ᵐ ω ∂P, D_PPP ω ≤ D_PLCP ω) := by
  obtain ⟨tStar, ⟨htStar_pos, hlt_part, hgt_part⟩, _⟩ := theorem8_1_unique_crossing hlam hmu
  have h1 : cdf μ_PPP (tStar / 2) < cdf μ_PLCP (tStar / 2) := by
    rw [hcdf_PPP _ (half_pos htStar_pos).le, hcdf_PLCP _ (half_pos htStar_pos).le]
    exact hlt_part (tStar / 2) (half_pos htStar_pos) (half_lt_self htStar_pos)
  have h2 : cdf μ_PLCP (tStar + 1) < cdf μ_PPP (tStar + 1) := by
    rw [hcdf_PLCP _ (by linarith), hcdf_PPP _ (by linarith)]
    exact hgt_part (tStar + 1) (lt_add_one tStar)
  exact ⟨fun hle ↦ absurd (hle (tStar + 1)) (not_le_of_gt h2),
    fun hle ↦ absurd (hle (tStar / 2)) (not_le_of_gt h1),
    fun hae ↦ absurd (hPLCP.cdf_le_of_ae_le hPPP hae (tStar + 1)) (not_le_of_gt h2),
    fun hae ↦ absurd (hPPP.cdf_le_of_ae_le hPLCP hae (tStar / 2)) (not_le_of_gt h1)⟩

end Papers.arxiv_2411_16441
