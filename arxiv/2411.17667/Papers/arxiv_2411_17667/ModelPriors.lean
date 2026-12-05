module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17667.ModelOperators
public import PaperLib.Geometry.IsotropicConvex.LogConcaveDensity
public import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic

/-!
# Continuous Uniform and Discrete Lattice Priors on `(S^d_1)^K`

Formalizes the product `ℓ¹`-ball `(S^d_1)^K`, continuous uniform prior measure and density, and
discrete lattice prior PMF of Section 2 and Section 3.1 of `arXiv:2411.17667`
(`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`, lines 250--293).

## Main declarations

- `Papers.«arxiv-2411.17667».productL1Ball`,
  `Papers.«arxiv-2411.17667».continuousPriorDensity`,
  `Papers.«arxiv-2411.17667».continuousPriorMeasure`.
- `Papers.«arxiv-2411.17667».discreteL1Ball`,
  `Papers.«arxiv-2411.17667».discreteL1BallProd`,
  `Papers.«arxiv-2411.17667».discretePriorPMF`.
- Unit `ℓ¹`-ball API lemmas `mem_unitLpBall_one_iff`, `volume_real_pos_unitLpBall_one`, and
  `isProbabilityMeasure_uniformBodyMeasure_unitLpBall`.

## Source correspondence

- Equations (253), (257), (264), (268), (274): product `ℓ¹`-ball, continuous uniform prior, and
  discrete `M`-lattice prior.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

section ProductL1Ball

theorem mem_unitLpBall_one_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ unitLpBall d 1 ↔ ∑ j : Fin d, |u j| ≤ 1 := by simp [mem_unitLpBall_iff]

/-- The $K$-fold product of unit $\ell^1$ balls $(S^d_1)^K \subset \mathbb{R}^{Kd}$. -/
def productL1Ball (K d : ℕ) : Set (EuclideanSpace ℝ (Fin K × Fin d)) :=
  {w : EuclideanSpace ℝ (Fin K × Fin d) | ∀ k : Fin K, neuronBlock k w ∈ unitLpBall d 1}

theorem productL1Ball_def (K d : ℕ) : productL1Ball K d =
    {w : EuclideanSpace ℝ (Fin K × Fin d) | ∀ k : Fin K, neuronBlock k w ∈ unitLpBall d 1} := rfl

@[simp, grind =] theorem mem_productL1Ball_iff {K d : ℕ} {w : EuclideanSpace ℝ (Fin K × Fin d)} :
    w ∈ productL1Ball K d ↔ ∀ k : Fin K, neuronBlock k w ∈ unitLpBall d 1 := Iff.rfl

theorem mem_productL1Ball_iff_sum_abs {K d : ℕ} {w : EuclideanSpace ℝ (Fin K × Fin d)} :
    w ∈ productL1Ball K d ↔ ∀ k : Fin K, ∑ j : Fin d, |w (k, j)| ≤ 1 := by simp

theorem zero_mem_productL1Ball (K d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin K × Fin d)) ∈ productL1Ball K d := by simp

@[grind =] theorem neg_mem_productL1Ball_iff {K d : ℕ}
    {w : EuclideanSpace ℝ (Fin K × Fin d)} :
    -w ∈ productL1Ball K d ↔ w ∈ productL1Ball K d := by simp

theorem convex_unitLpBall_one (d : ℕ) : Convex ℝ (unitLpBall d 1) := by
  intro u hu v hv a b ha hb hab; rw [mem_unitLpBall_one_iff] at hu hv ⊢
  calc ∑ j : Fin d, |(a • u + b • v) j|
      ≤ ∑ j : Fin d, (a * |u j| + b * |v j|) := Finset.sum_le_sum fun j _ ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a * (∑ j : Fin d, |u j|) + b * (∑ j : Fin d, |v j|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

theorem convex_productL1Ball (K d : ℕ) : Convex ℝ (productL1Ball K d) := by
  intro u hu v hv a b ha hb hab k; rw [mem_productL1Ball_iff] at hu hv
  simpa only [map_add, map_smul] using convex_unitLpBall_one d (hu k) (hv k) ha hb hab

theorem isClosed_productL1Ball (K d : ℕ) : IsClosed (productL1Ball K d) := by
  rw [show productL1Ball K d = ⋂ k : Fin K, neuronBlock k ⁻¹' unitLpBall d 1 by ext; simp]
  exact isClosed_iInter fun k ↦
    (isClosed_unitLpBall d zero_le_one).preimage (neuronBlock k).continuous

theorem measurableSet_productL1Ball (K d : ℕ) : MeasurableSet (productL1Ball K d) :=
  (isClosed_productL1Ball K d).measurableSet

theorem productL1Ball_subset_closedBall_sqrt (K d : ℕ) :
    productL1Ball K d ⊆ Metric.closedBall 0 √(K : ℝ) := by
  intro w hw; rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_; rw [Fintype.sum_prod_type]
  calc ∑ k : Fin K, ∑ j : Fin d, ‖w (k, j)‖ ^ 2
      ≤ ∑ k : Fin K, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
        have hk := (mem_productL1Ball_iff_sum_abs.mp hw) k
        calc ∑ j : Fin d, ‖w (k, j)‖ ^ 2
            ≤ ∑ j : Fin d, |w (k, j)| := Finset.sum_le_sum fun j _ ↦ by
              rw [Real.norm_eq_abs]
              have hle : |w (k, j)| ≤ 1 :=
                (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans hk
              nlinarith [abs_nonneg (w (k, j))]
          _ ≤ 1 := hk
    _ = (K : ℝ) := by simp

theorem norm_le_sqrt_of_mem_productL1Ball {K d : ℕ} {w : EuclideanSpace ℝ (Fin K × Fin d)}
    (hw : w ∈ productL1Ball K d) : ‖w‖ ≤ √(K : ℝ) := by
  simpa [Metric.mem_closedBall, dist_zero_right] using productL1Ball_subset_closedBall_sqrt K d hw

theorem productL1Ball_subset_closedBall (K d : ℕ) :
    productL1Ball K d ⊆ Metric.closedBall 0 (K : ℝ) := by
  refine (productL1Ball_subset_closedBall_sqrt K d).trans (Metric.closedBall_subset_closedBall ?_)
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · exact Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [show (1 : ℝ) ≤ K from by exact_mod_cast hK]⟩

theorem norm_le_of_mem_productL1Ball {K d : ℕ} {w : EuclideanSpace ℝ (Fin K × Fin d)}
    (hw : w ∈ productL1Ball K d) : ‖w‖ ≤ (K : ℝ) := by
  simpa [Metric.mem_closedBall, dist_zero_right] using productL1Ball_subset_closedBall K d hw

theorem isCompact_productL1Ball (K d : ℕ) : IsCompact (productL1Ball K d) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin K × Fin d)) √(K : ℝ)).of_isClosed_subset
    (isClosed_productL1Ball K d) (productL1Ball_subset_closedBall_sqrt K d)

theorem ball_subset_unitLpBall_one (d : ℕ) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / ((d : ℝ) + 1)) ⊆ unitLpBall d 1 := by
  intro u hu; rw [Metric.mem_ball, dist_zero_right] at hu; rw [mem_unitLpBall_one_iff]
  have hle (j : Fin d) : |u j| ≤ 1 / ((d : ℝ) + 1) := by
    have hsq : |u j| ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, sq_abs (u j)]
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact ((Real.sqrt_sq (abs_nonneg _)).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (norm_nonneg u)))).trans hu.le
  calc ∑ j : Fin d, |u j| ≤ ∑ _ : Fin d, (1 / ((d : ℝ) + 1)) := Finset.sum_le_sum fun j _ ↦ hle j
    _ = (d : ℝ) / ((d : ℝ) + 1) := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)

theorem ball_subset_productL1Ball (K d : ℕ) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin K × Fin d)) (1 / ((d : ℝ) + 1)) ⊆
      productL1Ball K d := fun w hw k ↦
  ball_subset_unitLpBall_one d (by
    simpa [Metric.mem_ball, dist_zero_right] using
      (norm_neuronBlock_le k w).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw))

theorem zero_mem_interior_unitLpBall_one (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (unitLpBall d 1) := by
  refine interior_mono (ball_subset_unitLpBall_one d) ?_
  rw [(Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin d)))).interior_eq]
  exact Metric.mem_ball_self (by positivity)

theorem zero_mem_interior_productL1Ball (K d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin K × Fin d)) ∈ interior (productL1Ball K d) := by
  refine interior_mono (ball_subset_productL1Ball K d) ?_
  rw [(Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin K × Fin d)))).interior_eq]
  exact Metric.mem_ball_self (by positivity)

theorem volume_pos_unitLpBall_one (d : ℕ) : 0 < volume (unitLpBall d 1) :=
  (isOpen_interior.measure_pos volume ⟨0, zero_mem_interior_unitLpBall_one d⟩).trans_le
    (measure_mono interior_subset)

theorem volume_real_pos_unitLpBall_one (d : ℕ) : 0 < volume.real (unitLpBall d 1) :=
  ENNReal.toReal_pos (volume_pos_unitLpBall_one d).ne' (volume_unitLpBall_lt_top d zero_lt_one).ne

theorem volume_real_unitLpBall_one (d : ℕ) :
    volume.real (unitLpBall d 1) = (2 : ℝ) ^ d / (d.factorial : ℝ) := by
  rw [volume_real_unitLpBall d zero_lt_one]
  simp only [div_one, one_pow, Real.Gamma_one, mul_one]
  rw [add_comm 1 (d : ℝ), Real.Gamma_nat_eq_factorial]; ring

private theorem preimage_piToWeight_productL1Ball (K d : ℕ) :
    (fun v : Fin K → EuclideanSpace ℝ (Fin d) ↦ (weightEquivPiLp K d).symm (WithLp.toLp 2 v)) ⁻¹'
      productL1Ball K d = Set.univ.pi (fun _ : Fin K ↦ unitLpBall d 1) := by ext; simp

theorem volume_productL1Ball (K d : ℕ) :
    volume (productL1Ball K d) = volume (unitLpBall d 1) ^ K := by
  rw [← (measurePreserving_piToWeight K d).measure_preimage
      (measurableSet_productL1Ball K d).nullMeasurableSet,
    preimage_piToWeight_productL1Ball, MeasureTheory.volume_pi, Measure.pi_pi]
  simp

theorem volume_pos_productL1Ball (K d : ℕ) : 0 < volume (productL1Ball K d) := by
  rw [volume_productL1Ball]; exact ENNReal.pow_pos (volume_pos_unitLpBall_one d) K

theorem volume_lt_top_productL1Ball (K d : ℕ) : volume (productL1Ball K d) < ⊤ :=
  (isCompact_productL1Ball K d).measure_lt_top

theorem volume_real_productL1Ball (K d : ℕ) :
    volume.real (productL1Ball K d) = volume.real (unitLpBall d 1) ^ K := by
  simp [Measure.real, volume_productL1Ball, ENNReal.toReal_pow]

theorem volume_real_pos_productL1Ball (K d : ℕ) : 0 < volume.real (productL1Ball K d) :=
  ENNReal.toReal_pos (volume_pos_productL1Ball K d).ne' (volume_lt_top_productL1Ball K d).ne

theorem abs_inner_le_one_of_mem_unitLpBall {d : ℕ} {u z : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ unitLpBall d 1) (hz : ∀ j : Fin d, |z j| ≤ 1) : |⟪u, z⟫| ≤ 1 := by
  rw [PiLp.inner_apply]
  calc |∑ j : Fin d, inner ℝ (u j) (z j)|
      ≤ ∑ j : Fin d, |inner ℝ (u j) (z j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, |u j| * |z j| := Finset.sum_congr rfl fun j _ ↦ by
        simp [RCLike.inner_apply, abs_mul, mul_comm]
    _ ≤ ∑ j : Fin d, |u j| * 1 := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
    _ = ∑ j : Fin d, |u j| := by simp
    _ ≤ 1 := mem_unitLpBall_one_iff.mp hu

theorem abs_inner_le_one_of_mem_productL1Ball {K d : ℕ} {w : EuclideanSpace ℝ (Fin K × Fin d)}
    (hw : w ∈ productL1Ball K d) (k : Fin K) {z : EuclideanSpace ℝ (Fin d)}
    (hz : ∀ j : Fin d, |z j| ≤ 1) : |⟪neuronBlock k w, z⟫| ≤ 1 :=
  abs_inner_le_one_of_mem_unitLpBall (hw k) hz

end ProductL1Ball

section ContinuousAndDiscretePriors

/-- Continuous uniform prior density on `(S^d_1)^K` (eq. 274). -/
def continuousPriorDensity (K d : ℕ) (w : EuclideanSpace ℝ (Fin K × Fin d)) : ℝ :=
  (productL1Ball K d).indicator (fun _ ↦ (volume.real (productL1Ball K d))⁻¹) w

theorem continuousPriorDensity_def (K d : ℕ) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    continuousPriorDensity K d w =
      (productL1Ball K d).indicator (fun _ ↦ (volume.real (productL1Ball K d))⁻¹) w := rfl

@[simp, grind =] theorem continuousPriorDensity_of_mem {K d : ℕ}
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∈ productL1Ball K d) :
    continuousPriorDensity K d w = (volume.real (productL1Ball K d))⁻¹ := by
  rw [continuousPriorDensity_def, Set.indicator_of_mem hw]

@[simp, grind =] theorem continuousPriorDensity_of_notMem {K d : ℕ}
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∉ productL1Ball K d) :
    continuousPriorDensity K d w = 0 := by
  rw [continuousPriorDensity_def, Set.indicator_of_notMem hw]

@[simp, grind =] theorem continuousPriorDensity_neg {K d : ℕ}
    (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    continuousPriorDensity K d (-w) = continuousPriorDensity K d w := by
  by_cases hw : w ∈ productL1Ball K d
  · rw [continuousPriorDensity_of_mem (neg_mem_productL1Ball_iff.mpr hw),
      continuousPriorDensity_of_mem hw]
  · rw [continuousPriorDensity_of_notMem (mt neg_mem_productL1Ball_iff.mp hw),
      continuousPriorDensity_of_notMem hw]

theorem continuousPriorDensity_nonneg (K d : ℕ) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    0 ≤ continuousPriorDensity K d w :=
  Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr ENNReal.toReal_nonneg) w

theorem measurable_continuousPriorDensity (K d : ℕ) : Measurable (continuousPriorDensity K d) := by
  rw [show continuousPriorDensity K d =
      (productL1Ball K d).indicator (fun _ ↦ (volume.real (productL1Ball K d))⁻¹) from
    funext (continuousPriorDensity_def K d)]
  exact measurable_const.indicator (measurableSet_productL1Ball K d)

theorem continuousPriorDensity_eq_prod (K d : ℕ) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    continuousPriorDensity K d w =
      ∏ k : Fin K, (unitLpBall d 1).indicator (fun _ ↦ (volume.real (unitLpBall d 1))⁻¹)
        (neuronBlock k w) := by
  by_cases hw : w ∈ productL1Ball K d
  · rw [continuousPriorDensity_of_mem hw, volume_real_productL1Ball, ← inv_pow]
    exact (Finset.prod_congr rfl fun k _ ↦ Set.indicator_of_mem (hw k) _).trans
      (by simp) |>.symm
  · rw [continuousPriorDensity_of_notMem hw]
    simp only [mem_productL1Ball_iff, not_forall] at hw; obtain ⟨k, hk⟩ := hw
    exact (Finset.prod_eq_zero (Finset.mem_univ k) (Set.indicator_of_notMem hk _)).symm

/-- Continuous uniform prior measure on `(S^d_1)^K`. -/
def continuousPriorMeasure (K d : ℕ) : Measure (EuclideanSpace ℝ (Fin K × Fin d)) :=
  Convex.uniformBodyMeasure (productL1Ball K d)

theorem continuousPriorMeasure_def (K d : ℕ) :
    continuousPriorMeasure K d = Convex.uniformBodyMeasure (productL1Ball K d) := rfl

theorem isProbabilityMeasure_uniformBodyMeasure_unitLpBall (d : ℕ) :
    IsProbabilityMeasure (Convex.uniformBodyMeasure (unitLpBall d 1)) :=
  Convex.isProbabilityMeasure_uniformBodyMeasure (volume_pos_unitLpBall_one d).ne'
    (volume_unitLpBall_lt_top d zero_lt_one).ne

instance instIsProbabilityMeasureContinuousPriorMeasure (K d : ℕ) :
    IsProbabilityMeasure (continuousPriorMeasure K d) :=
  Convex.isProbabilityMeasure_uniformBodyMeasure (volume_pos_productL1Ball K d).ne'
    (volume_lt_top_productL1Ball K d).ne

theorem isProbabilityMeasure_continuousPriorMeasure (K d : ℕ) :
    IsProbabilityMeasure (continuousPriorMeasure K d) := inferInstance

theorem isLogConcaveMeasure_continuousPriorMeasure (K d : ℕ) :
    IsLogConcaveMeasure (continuousPriorMeasure K d) :=
  (convex_productL1Ball K d).isLogConcaveMeasure_uniformBodyMeasure (isCompact_productL1Ball K d)
    ⟨0, zero_mem_interior_productL1Ball K d⟩

theorem continuousPriorMeasure_eq_withDensity (K d : ℕ) :
    continuousPriorMeasure K d =
      volume.withDensity (fun w ↦ ENNReal.ofReal (continuousPriorDensity K d w)) := by
  rw [continuousPriorMeasure_def, Convex.uniformBodyMeasure_def]
  have hof : (fun w ↦ ENNReal.ofReal (continuousPriorDensity K d w)) =
      (productL1Ball K d).indicator (fun _ ↦ (volume (productL1Ball K d))⁻¹) := by
    ext w; by_cases hw : w ∈ productL1Ball K d
    · rw [continuousPriorDensity_of_mem hw, Set.indicator_of_mem hw,
        ENNReal.ofReal_inv_of_pos (volume_real_pos_productL1Ball K d), Measure.real,
        ENNReal.ofReal_toReal (volume_lt_top_productL1Ball K d).ne]
    · rw [continuousPriorDensity_of_notMem hw, Set.indicator_of_notMem hw, ENNReal.ofReal_zero]
  rw [hof, withDensity_indicator (measurableSet_productL1Ball K d), withDensity_const]

theorem isLogConcaveDensity_continuousPriorDensity (K d : ℕ) :
    IsLogConcaveDensity (continuousPriorDensity K d) := by
  have hu := (isProbabilityMeasure_continuousPriorMeasure K d).measure_univ
  rw [continuousPriorMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hu
  have hnn := continuousPriorDensity_nonneg K d
  have hint : Integrable (continuousPriorDensity K d) volume := by
    refine ⟨(measurable_continuousPriorDensity K d).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hl : (∫⁻ w, ‖continuousPriorDensity K d w‖ₑ) = 1 := by
      simpa only [Real.eNorm_eq_ofReal (hnn _)] using hu
    rw [hl]; exact ENNReal.one_lt_top
  have hint1 : ∫ w, continuousPriorDensity K d w = 1 := by
    have hof := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)
    rw [hu, ← ENNReal.ofReal_one] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).mp hof
  refine isLogConcaveDensity_iff.mpr ⟨⟨hnn, hint, hint1⟩, ?_⟩
  have hof : (fun w ↦ ENNReal.ofReal (continuousPriorDensity K d w)) = (productL1Ball K d).indicator
      (fun _ ↦ ENNReal.ofReal (volume.real (productL1Ball K d))⁻¹) := by
    ext w; by_cases hw : w ∈ productL1Ball K d <;> simp [hw]
  rw [hof]; exact (convex_productL1Ball K d).logConcave_indicator _

@[simp] theorem continuousPriorMeasure_productL1Ball (K d : ℕ) :
    continuousPriorMeasure K d (productL1Ball K d) = 1 := by
  rw [continuousPriorMeasure_def, Convex.uniformBodyMeasure_def, smul_apply,
    Measure.restrict_apply (measurableSet_productL1Ball K d), Set.inter_self, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (volume_pos_productL1Ball K d).ne'
    (volume_lt_top_productL1Ball K d).ne

theorem ae_mem_productL1Ball_continuousPriorMeasure (K d : ℕ) :
    ∀ᵐ w ∂continuousPriorMeasure K d, w ∈ productL1Ball K d := by
  rw [ae_iff]; change continuousPriorMeasure K d (productL1Ball K d)ᶜ = 0
  rw [prob_compl_eq_zero_iff (measurableSet_productL1Ball K d),
    continuousPriorMeasure_productL1Ball]

/-- Pushing `continuousPriorMeasure K d` forward via `neuronBlock` gives `Measure.pi` of
`Convex.uniformBodyMeasure (unitLpBall d 1)`. -/
theorem continuousPriorMeasure_map_neuronBlock (K d : ℕ) :
    (continuousPriorMeasure K d).map (fun w k ↦ neuronBlock k w) =
      Measure.pi (fun _ : Fin K ↦ Convex.uniformBodyMeasure (unitLpBall d 1)) := by
  let e := piToWeightMeasEquiv K d
  have hvol_mp : MeasurePreserving e.symm volume (Measure.pi fun _ : Fin K ↦ volume) :=
    measurePreserving_weightToPi K d
  have he_symm (w : EuclideanSpace ℝ (Fin K × Fin d)) (k : Fin K) :
      e.symm w k = neuronBlock k w := rfl
  have hres : (volume.restrict (productL1Ball K d)).map e.symm =
      (Measure.pi fun _ : Fin K ↦ volume).restrict
        (Set.univ.pi fun _ : Fin K ↦ unitLpBall d 1) := by
    ext s hs
    have he_eq : e.symm ⁻¹' s ∩ productL1Ball K d =
        e.symm ⁻¹' (s ∩ Set.univ.pi fun _ : Fin K ↦ unitLpBall d 1) := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        mem_productL1Ball_iff, he_symm]
    rw [Measure.map_apply e.symm.measurable hs,
      Measure.restrict_apply (e.symm.measurable hs), Measure.restrict_apply hs, he_eq,
      ← Measure.map_apply e.symm.measurable (hs.inter
        (MeasurableSet.univ_pi fun _ ↦ (isClosed_unitLpBall d zero_le_one).measurableSet)),
      hvol_mp.map_eq]
  have : IsProbabilityMeasure (Convex.uniformBodyMeasure (unitLpBall d 1)) :=
    isProbabilityMeasure_uniformBodyMeasure_unitLpBall d
  have hpi_smul : (volume (productL1Ball K d))⁻¹ •
      Measure.pi (fun _ : Fin K ↦ volume.restrict (unitLpBall d 1)) =
      Measure.pi (fun _ : Fin K ↦ Convex.uniformBodyMeasure (unitLpBall d 1)) := by
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [smul_apply, Measure.pi_pi, smul_eq_mul, volume_productL1Ball, ENNReal.inv_pow]
    calc (volume (unitLpBall d 1))⁻¹ ^ K * ∏ i : Fin K, (volume.restrict (unitLpBall d 1)) (s i)
        = (∏ _ : Fin K, (volume (unitLpBall d 1))⁻¹) *
            ∏ i : Fin K, (volume.restrict (unitLpBall d 1)) (s i) := by simp
      _ = ∏ i : Fin K, ((volume (unitLpBall d 1))⁻¹ * (volume.restrict (unitLpBall d 1)) (s i)) :=
          Finset.prod_mul_distrib.symm
  rw [continuousPriorMeasure_def, Convex.uniformBodyMeasure_def]
  change ((volume (productL1Ball K d))⁻¹ • volume.restrict (productL1Ball K d)).map e.symm = _
  rw [Measure.map_smul _ e.symm.measurable.aemeasurable, hres, Measure.restrict_pi_pi, hpi_smul]

theorem continuousPriorMeasure_map_neuronBlock_single (K d : ℕ) (k : Fin K) :
    (continuousPriorMeasure K d).map (neuronBlock k) =
      Convex.uniformBodyMeasure (unitLpBall d 1) := by
  have : IsProbabilityMeasure (Convex.uniformBodyMeasure (unitLpBall d 1)) :=
    isProbabilityMeasure_uniformBodyMeasure_unitLpBall d
  have hm : Measurable (fun w (k' : Fin K) ↦ neuronBlock k' w) :=
    (piToWeightMeasEquiv K d).symm.measurable
  rw [show ⇑(neuronBlock (K := K) (d := d) k) =
      Function.eval k ∘ (fun w k' ↦ neuronBlock k' w) from rfl,
    ← Measure.map_map (measurable_pi_apply k) hm, continuousPriorMeasure_map_neuronBlock,
    Measure.pi_map_eval, Finset.prod_eq_one, one_smul]
  intro _ _; exact measure_univ

/-- `continuousPriorMeasure K d` is the pushforward of `Measure.pi` along
`fun v ↦ (weightEquivPiLp K d).symm (WithLp.toLp 2 v)`. -/
theorem continuousPriorMeasure_eq_map_pi (K d : ℕ) :
    continuousPriorMeasure K d =
      (Measure.pi (fun _ : Fin K ↦ Convex.uniformBodyMeasure (unitLpBall d 1))).map
        (fun v : Fin K → EuclideanSpace ℝ (Fin d) ↦
          (weightEquivPiLp K d).symm (WithLp.toLp 2 v)) := by
  let e := piToWeightMeasEquiv K d
  have hcomp : ((continuousPriorMeasure K d).map e.symm).map e = continuousPriorMeasure K d := by
    rw [Measure.map_map e.measurable e.symm.measurable]; simp
  have he_eq : (⇑e.symm) = fun w k ↦ neuronBlock k w := rfl
  have he_fwd : (⇑e) = fun v ↦ (weightEquivPiLp K d).symm (WithLp.toLp 2 v) := by
    ext v ⟨k, j⟩; rfl
  rw [← hcomp, he_eq, he_fwd, continuousPriorMeasure_map_neuronBlock]

theorem continuousPriorMeasure_map_weightEquivPiLp (K d : ℕ) :
    (continuousPriorMeasure K d).map (weightEquivPiLp K d) =
      (Measure.pi (fun _ : Fin K ↦ Convex.uniformBodyMeasure (unitLpBall d 1))).map
        (WithLp.toLp 2) := by
  have hm : Measurable (fun v : Fin K → EuclideanSpace ℝ (Fin d) ↦
      (weightEquivPiLp K d).symm (WithLp.toLp 2 v)) :=
    (weightEquivPiLp K d).symm.continuous.measurable.comp (WithLp.measurable_toLp 2 _)
  rw [continuousPriorMeasure_eq_map_pi,
    Measure.map_map (weightEquivPiLp K d).continuous.measurable hm]
  congr 1

/-- Discrete $\ell^1$ lattice ball $S^d_{1, M}$ (eq. 280). -/
def discreteL1Ball (d M : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w : EuclideanSpace ℝ (Fin d) | w ∈ unitLpBall d 1 ∧
    ∀ j : Fin d, ∃ m : ℤ, -(M : ℤ) ≤ m ∧ m ≤ (M : ℤ) ∧ w j = (m : ℝ) / M}

theorem discreteL1Ball_def (d M : ℕ) : discreteL1Ball d M = {w : EuclideanSpace ℝ (Fin d) |
    w ∈ unitLpBall d 1 ∧
      ∀ j : Fin d, ∃ m : ℤ, -(M : ℤ) ≤ m ∧ m ≤ (M : ℤ) ∧ w j = (m : ℝ) / M} := rfl

@[simp, grind =] theorem mem_discreteL1Ball_iff {d M : ℕ} {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ discreteL1Ball d M ↔ w ∈ unitLpBall d 1 ∧
      ∀ j : Fin d, ∃ m : ℤ, -(M : ℤ) ≤ m ∧ m ≤ (M : ℤ) ∧ w j = (m : ℝ) / M := Iff.rfl

theorem mem_discreteL1Ball_iff_mul {d M : ℕ} (hM : 1 ≤ M) {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ discreteL1Ball d M ↔ w ∈ unitLpBall d 1 ∧
      ∀ j : Fin d, ∃ m : ℤ, -(M : ℤ) ≤ m ∧ m ≤ (M : ℤ) ∧ (M : ℝ) * w j = m := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [mem_discreteL1Ball_iff]
  refine ⟨fun ⟨hw, hc⟩ ↦ ⟨hw, fun j ↦ let ⟨m, h1, h2, hj⟩ := hc j;
      ⟨m, h1, h2, by rw [hj, mul_div_cancel₀ _ hM0]⟩⟩,
    fun ⟨hw, hc⟩ ↦ ⟨hw, fun j ↦ let ⟨m, h1, h2, hj⟩ := hc j;
      ⟨m, h1, h2, (eq_div_iff hM0).mpr (by linarith)⟩⟩⟩

theorem zero_mem_discreteL1Ball (d M : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ discreteL1Ball d M :=
  ⟨zero_mem_unitLpBall d zero_lt_one, fun _ ↦ ⟨0, by omega, by omega, by simp⟩⟩

theorem finite_discreteL1Ball (d M : ℕ) : (discreteL1Ball d M).Finite := by
  let φ : (Fin d → Set.Icc (-(M : ℤ)) (M : ℤ)) → EuclideanSpace ℝ (Fin d) :=
    fun m ↦ WithLp.toLp 2 (fun j ↦ ((m j).1 : ℝ) / M)
  refine (Set.finite_range φ).subset fun w hw ↦ ?_
  rw [mem_discreteL1Ball_iff] at hw; choose m hm1 hm2 hwj using hw.2
  refine ⟨fun j ↦ ⟨m j, hm1 j, hm2 j⟩, ?_⟩; ext j; exact (hwj j).symm

theorem ncard_discreteL1Ball_pos (d M : ℕ) : 0 < (discreteL1Ball d M).ncard :=
  (Set.ncard_pos (finite_discreteL1Ball d M)).mpr ⟨0, zero_mem_discreteL1Ball d M⟩

/-- Product of discrete $\ell^1$ lattice balls $(S^d_{1, M})^K$. -/
def discreteL1BallProd (K d M : ℕ) : Set (EuclideanSpace ℝ (Fin K × Fin d)) :=
  {w : EuclideanSpace ℝ (Fin K × Fin d) | ∀ k : Fin K, neuronBlock k w ∈ discreteL1Ball d M}

theorem discreteL1BallProd_def (K d M : ℕ) : discreteL1BallProd K d M =
    {w : EuclideanSpace ℝ (Fin K × Fin d) | ∀ k : Fin K, neuronBlock k w ∈ discreteL1Ball d M} :=
  rfl

@[simp, grind =] theorem mem_discreteL1BallProd_iff {K d M : ℕ}
    {w : EuclideanSpace ℝ (Fin K × Fin d)} :
    w ∈ discreteL1BallProd K d M ↔ ∀ k : Fin K, neuronBlock k w ∈ discreteL1Ball d M := Iff.rfl

theorem zero_mem_discreteL1BallProd (K d M : ℕ) :
    (0 : EuclideanSpace ℝ (Fin K × Fin d)) ∈ discreteL1BallProd K d M := fun _ ↦ by
  simpa using zero_mem_discreteL1Ball d M

theorem discreteL1BallProd_subset_productL1Ball (K d M : ℕ) :
    discreteL1BallProd K d M ⊆ productL1Ball K d := fun _ hw k ↦ (hw k).1

theorem finite_discreteL1BallProd (K d M : ℕ) : (discreteL1BallProd K d M).Finite := by
  let φ : (Fin K → discreteL1Ball d M) → EuclideanSpace ℝ (Fin K × Fin d) :=
    fun v ↦ (weightEquivPiLp K d).symm (WithLp.toLp 2 (fun k ↦ (v k).1))
  have : Finite (discreteL1Ball d M) := (finite_discreteL1Ball d M).to_subtype
  refine (Set.finite_range φ).subset fun w hw ↦ ⟨fun k ↦ ⟨neuronBlock k w, hw k⟩, ?_⟩
  ext ⟨k, j⟩; rfl

theorem ncard_discreteL1BallProd (K d M : ℕ) :
    (discreteL1BallProd K d M).ncard = (discreteL1Ball d M).ncard ^ K := by
  have : Finite (discreteL1Ball d M) := (finite_discreteL1Ball d M).to_subtype
  have : Finite (discreteL1BallProd K d M) := (finite_discreteL1BallProd K d M).to_subtype
  let e : discreteL1BallProd K d M ≃ (Fin K → discreteL1Ball d M) :=
    { toFun := fun w k ↦ ⟨neuronBlock k w.1, w.2 k⟩
      invFun := fun v ↦ ⟨(weightEquivPiLp K d).symm (WithLp.toLp 2 fun k ↦ (v k).1),
        fun k ↦ by simp [(v k).2]⟩
      left_inv := fun w ↦ Subtype.ext (by ext ⟨k, j⟩; rfl)
      right_inv := fun v ↦ funext fun k ↦ Subtype.ext (by ext j; rfl) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_fun, Nat.card_coe_set_eq, Nat.card_fin]

/-- Probability mass function of the discrete uniform prior on $(S^d_{1, M})^K$ (eq. 284). -/
def discretePriorPMF (K d M : ℕ) (w : EuclideanSpace ℝ (Fin K × Fin d)) : ℝ :=
  ∏ k : Fin K, (discreteL1Ball d M).indicator
    (fun _ ↦ ((discreteL1Ball d M).ncard : ℝ)⁻¹) (neuronBlock k w)

theorem discretePriorPMF_def (K d M : ℕ) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    discretePriorPMF K d M w = ∏ k : Fin K, (discreteL1Ball d M).indicator
      (fun _ ↦ ((discreteL1Ball d M).ncard : ℝ)⁻¹) (neuronBlock k w) := rfl

@[simp, grind =] theorem discretePriorPMF_of_mem {K d M : ℕ}
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∈ discreteL1BallProd K d M) :
    discretePriorPMF K d M w = ((discreteL1BallProd K d M).ncard : ℝ)⁻¹ := by
  rw [discretePriorPMF_def, ncard_discreteL1BallProd, Nat.cast_pow, ← inv_pow]
  exact (Finset.prod_congr rfl fun k _ ↦ Set.indicator_of_mem (hw k) _).trans (by simp)

@[simp, grind =] theorem discretePriorPMF_of_notMem {K d M : ℕ}
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∉ discreteL1BallProd K d M) :
    discretePriorPMF K d M w = 0 := by
  rw [discretePriorPMF_def]; simp only [mem_discreteL1BallProd_iff, not_forall] at hw
  obtain ⟨k, hk⟩ := hw
  exact Finset.prod_eq_zero (Finset.mem_univ k) (Set.indicator_of_notMem hk _)

theorem discretePriorPMF_eq_indicator (K d M : ℕ) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    discretePriorPMF K d M w = (discreteL1BallProd K d M).indicator
      (fun _ ↦ ((discreteL1BallProd K d M).ncard : ℝ)⁻¹) w := by
  by_cases hw : w ∈ discreteL1BallProd K d M
  · rw [discretePriorPMF_of_mem hw, Set.indicator_of_mem hw]
  · rw [discretePriorPMF_of_notMem hw, Set.indicator_of_notMem hw]

theorem discretePriorPMF_nonneg (K d M : ℕ) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    0 ≤ discretePriorPMF K d M w := by
  rw [discretePriorPMF_eq_indicator]; exact Set.indicator_nonneg (fun _ _ ↦ by positivity) w

theorem sum_discretePriorPMF_eq_one (K d M : ℕ) :
    ∑ w ∈ (finite_discreteL1BallProd K d M).toFinset, discretePriorPMF K d M w = 1 := by
  have hne : (discreteL1BallProd K d M).ncard ≠ 0 := by
    rw [ncard_discreteL1BallProd]; exact pow_ne_zero K (ncard_discreteL1Ball_pos d M).ne'
  calc ∑ w ∈ (finite_discreteL1BallProd K d M).toFinset, discretePriorPMF K d M w
      = ∑ _ ∈ (finite_discreteL1BallProd K d M).toFinset,
          ((discreteL1BallProd K d M).ncard : ℝ)⁻¹ := Finset.sum_congr rfl fun w hw ↦
        discretePriorPMF_of_mem ((finite_discreteL1BallProd K d M).mem_toFinset.mp hw)
    _ = ((finite_discreteL1BallProd K d M).toFinset.card : ℝ) *
          ((discreteL1BallProd K d M).ncard : ℝ)⁻¹ := by simp
    _ = 1 := by
        rw [← Set.ncard_eq_toFinset_card _ (finite_discreteL1BallProd K d M)]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hne)

end ContinuousAndDiscretePriors

end Papers.arxiv_2411_17667

end
