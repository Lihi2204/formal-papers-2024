module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian Geometry Approach to Deep Neural Networks III. Piecewise Differentiable
   Layers and Random Walks on $n$-dimensional Classes", arXiv:2404.06104,
   https://arxiv.org/abs/2404.06104v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06104.NullCurvesAndDistance
public import PaperLib.Analysis.SpecialFunctions.LogSumExpActivation.Activations
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Monotone and Piecewise-Affine Non-Smooth Layers

This module formalizes Sections 5.1 and 5.2 of Alessandro Benfenati and Alessio Marta, "A singular
Riemannian Geometry Approach to Deep Neural Networks III. Piecewise Differentiable Layers and
Random Walks on $n$-dimensional Classes" (`arXiv:2404.06104`).

## Main declarations

- `dirichletFun`, `not_continuousAt_dirichletFun`, `not_differentiableAt_dirichletFun`,
  `IsAeC1On`, `IsAeC1RealOn`, `not_isAeC1RealOn_dirichletFun`,
  `not_differentiableAt_relu_zero`, `contDiffOn_relu_compl_zero`, `isAeC1RealOn_relu`,
- `finrank_ker_eq_sub_one`, `volume_ker_eq_zero`, `volume_affineHyperplane_eq_zero`,
  `isAeC1On_relu_comp`, `reluExLinear`, `reluExMap`, `reluExFiber_of_pos`,
  `reluExFiber_of_nonpos`, `reluExNegOctant_subset_fiber`, `reluExPosOpens`, `reluExNegOpens`,
  `reluExPullbackPos`, `reluExPullbackNeg`, `reluExPullbackPos_toMatrix`,
  `reluExPullbackNeg_toMatrix`, `exists_nonconst_nullCurve_reluExNeg`.
- `ordConnected_preimage_singleton`, `monotone_fiber_structure`, `monotone_layer_fiber_dichotomy`,
  `finrank_vectorSpan_eq_of_ball_subset`, `lineCurve_mem_fiber_of_eq`,
  `deriv_comp_lineCurve_eq_zero`, `IsAdmissibleNullCurveOn`,
  `isAdmissibleNullCurveOn_lineCurve_of_eq`, `isNullCurve_pullback_implies_isAdmissibleNullCurveOn`,
  `halfZeroAct`, `eq_of_null_halfZeroAct`,
  `eq_of_isAdmissibleNullCurveOn_halfZeroAct`, `not_isAdmissibleNullCurveOn_reluEx_of_pos_nonpos`,
  `upperZeroAct`, `monotone_or_antitone_upperZeroAct`, `eq_of_null_upperZeroAct`,
  `eq_of_isAdmissibleNullCurveOn_upperZeroAct`, `fiber_iff_isAdmissibleNullCurveOn_upperZeroAct`,
  `absLinearNonMono`, `absLinearNonMono_counterexample`, `piecewiseAffine`,
  `continuous_piecewiseAffine`, `continuous_and_monotone_piecewiseAffine`,
  `eq_of_null_piecewiseAffine`, `eq_of_null_piecewiseAffine_of_constDeriv`,
  `fiber_iff_isAdmissibleNullCurveOn_halfZeroAct`,
  `fiber_iff_isAdmissibleNullCurveOn_piecewiseAffine`, `piecewiseAffine_threePiece_witness`,
  `leakyReluEx`, `leakyReluEx_eq_leakyReluFn`, `isAeC1RealOn_leakyRelu`, `leakyExLinear`,
  `leakyExPosOpens`, `leakyExNegOpens`, `leakyExPullbackPos`, `leakyExPullbackNeg`,
  `leakyExPullbackPos_toMatrix`, `leakyExPullbackNeg_toMatrix`.

## Source correspondence

- `subsec:continuous_1`, `ex:relu_1`, `ex:relu_2`: `dirichletFun`, `IsAeC1On`, `reluExMap`,
  `reluExPullbackPos`, `reluExPullbackNeg`, `exists_nonconst_nullCurve_reluExNeg`,
  `not_isAdmissibleNullCurveOn_reluEx_of_pos_nonpos`
- `prop:1d-monotone-funct`: `monotone_fiber_structure`, `monotone_layer_fiber_dichotomy`,
  `finrank_vectorSpan_eq_of_ball_subset`
- `cor:same_class`: `lineCurve_mem_fiber_of_eq`, `deriv_comp_lineCurve_eq_zero`
- `prop:null_continuous_1`: `halfZeroAct`, `eq_of_null_halfZeroAct`, `upperZeroAct`,
  `eq_of_null_upperZeroAct`
- `example:leaky_pullback`: `leakyReluEx`, `leakyReluEx_eq_leakyReluFn`, `isAeC1RealOn_leakyRelu`,
  `leakyExLinear`, `leakyExPullbackPos_toMatrix`, `leakyExPullbackNeg_toMatrix`
- `prop:null_continuous_2`: `piecewiseAffine`, `continuous_piecewiseAffine`,
  `continuous_and_monotone_piecewiseAffine`, `eq_of_null_piecewiseAffine`,
  `eq_of_null_piecewiseAffine_of_constDeriv`
- `prop:one_dimensional_non_smooth_layer`: `fiber_iff_isAdmissibleNullCurveOn_halfZeroAct`,
  `fiber_iff_isAdmissibleNullCurveOn_upperZeroAct`,
  `fiber_iff_isAdmissibleNullCurveOn_piecewiseAffine`, `piecewiseAffine_threePiece_witness`
-/

@[expose] public section

namespace Papers.arxiv_2404_06104

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal Pointwise

noncomputable section

/-! ### Dirichlet function, `ae-C^1` maps, and ReLU pullback examples -/

section ContinuousAndReLU

/-- The Dirichlet indicator function of `ℚ ⊆ ℝ`, equal to `1` on rationals and `0` on
irrationals. -/
def dirichletFun (x : ℝ) : ℝ :=
  Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ ↦ 1) x

/-- On rational inputs, `dirichletFun` takes value `1`. -/
@[simp]
lemma dirichletFun_rat (q : ℚ) : dirichletFun (q : ℝ) = 1 :=
  Set.indicator_of_mem (Set.mem_range_self q) _

/-- On irrational inputs, `dirichletFun` takes value `0`. -/
lemma dirichletFun_of_irrational {x : ℝ} (hx : Irrational x) : dirichletFun x = 0 :=
  Set.indicator_of_notMem hx _

/-- The Dirichlet function is nowhere continuous on `ℝ`. -/
theorem not_continuousAt_dirichletFun (x : ℝ) : ¬ ContinuousAt dirichletFun x := by
  intro hc
  have hmem : {y : ℝ | |y - dirichletFun x| < (1 / 2 : ℝ)} ∈ 𝓝 (dirichletFun x) :=
    Metric.mem_nhds_iff.2 ⟨1 / 2, by norm_num, fun y hy ↦ by simpa [Real.dist_eq] using hy⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds hmem)
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
  · obtain ⟨y, hy_irr, hxy, _⟩ := exists_irrational_btwn (lt_add_of_pos_right x hδ)
    have hval := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hxy)]; linarith)
    change |dirichletFun y - dirichletFun x| < 1 / 2 at hval
    rw [dirichletFun_of_irrational hy_irr,
      show dirichletFun x = 1 from Set.indicator_of_mem hx _] at hval; norm_num at hval
  · obtain ⟨q, hxq, _⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ)
    have hval := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hxq)]; linarith)
    change |dirichletFun (q : ℝ) - dirichletFun x| < 1 / 2 at hval
    rw [dirichletFun_rat, show dirichletFun x = 0 from Set.indicator_of_notMem hx _] at hval
    norm_num at hval

/-- The Dirichlet function is nowhere differentiable on `ℝ`. -/
theorem not_differentiableAt_dirichletFun (x : ℝ) : ¬ DifferentiableAt ℝ dirichletFun x :=
  fun h ↦ not_continuousAt_dirichletFun x h.continuousAt

/-- A map `f : ℝ^d → ℝ^m` belongs to `ae-C^1(Ω)` if it is continuous on `Ω` and `C^1` on an open
co-null subset `Ω \ Z` for some null subset `Z ⊆ Ω`. -/
def IsAeC1On {d m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ Z ⊆ Ω, IsOpen (Ω \ Z) ∧ volume Z = 0 ∧ ContinuousOn f Ω ∧ ContDiffOn ℝ 1 f (Ω \ Z)

/-- One-dimensional `ae-C^1(Ω)` regularity predicate for scalar functions `f : ℝ → ℝ`. -/
def IsAeC1RealOn (Ω : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ Z ⊆ Ω, IsOpen (Ω \ Z) ∧ volume Z = 0 ∧ ContinuousOn f Ω ∧ ContDiffOn ℝ 1 f (Ω \ Z)

/-- The Dirichlet function is not `ae-C^1` on `ℝ`. -/
theorem not_isAeC1RealOn_dirichletFun : ¬ IsAeC1RealOn Set.univ dirichletFun := by
  rintro ⟨_, _, _, _, hcont, _⟩
  exact not_continuousAt_dirichletFun 0 (continuousOn_univ.1 hcont).continuousAt

/-- ReLU is not differentiable at `0`. -/
theorem not_differentiableAt_relu_zero : ¬ DifferentiableAt ℝ NeuralNetwork.relu 0 := by
  intro hd
  have h1 : HasDerivWithinAt NeuralNetwork.relu 1 (Ici (0 : ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦
        NeuralNetwork.relu_eq_self_of_nonneg hx) (mem_Ici.2 le_rfl)
  have h0 : HasDerivWithinAt NeuralNetwork.relu 0 (Iic (0 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦
        NeuralNetwork.relu_eq_zero_of_nonpos hx) (mem_Iic.2 le_rfl)
  have hc1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) hd.hasDerivAt.hasDerivWithinAt h1
  have hc0 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv (Iic 0) hd.hasDerivAt.hasDerivWithinAt h0
  linarith

/-- ReLU is smooth (`ContDiffOn ℝ ⊤`) away from `0`. -/
theorem contDiffOn_relu_compl_zero : ContDiffOn ℝ ⊤ NeuralNetwork.relu ({(0 : ℝ)}ᶜ) := by
  intro x hx; rcases lt_or_gt_of_ne (by simpa using hx) with hn | hp
  · exact (contDiffAt_const (c := (0 : ℝ))).contDiffWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hn)) fun _ hy ↦
        NeuralNetwork.relu_eq_zero_of_nonpos hy.le) (NeuralNetwork.relu_eq_zero_of_nonpos hn.le)
  · exact contDiffAt_id.contDiffWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hp)) fun _ hy ↦
        NeuralNetwork.relu_eq_self_of_nonneg hy.le) (NeuralNetwork.relu_eq_self_of_nonneg hp.le)

/-- ReLU belongs to `ae-C^1(ℝ)`. -/
theorem isAeC1RealOn_relu : IsAeC1RealOn Set.univ NeuralNetwork.relu := by
  refine ⟨{(0 : ℝ)}, subset_univ _, ?_, Real.volume_singleton,
    NeuralNetwork.continuous_relu.continuousOn, ?_⟩
  · rw [← compl_eq_univ_sdiff]; exact isClosed_singleton.isOpen_compl
  · rw [← compl_eq_univ_sdiff]; exact contDiffOn_relu_compl_zero.of_le le_top

/-- Any nonzero linear functional `A : ℝ^d → ℝ` has kernel of dimension `d - 1`. -/
theorem finrank_ker_eq_sub_one {d : ℕ} {A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ} (hA : A ≠ 0) :
    Module.finrank ℝ (LinearMap.ker A) = d - 1 := by
  obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by by_contra h; push Not at h; exact hA (LinearMap.ext h)
  have hrange : LinearMap.range A = ⊤ := Submodule.eq_top_iff'.2 fun r ↦
    ⟨(r / A v) • v, by simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker A
  rw [hrange, finrank_top, finrank_euclideanSpace_fin, Module.finrank_self] at hrk; omega

/-- The kernel of a nonzero linear functional `A : ℝ^d → ℝ` has Lebesgue measure zero. -/
theorem volume_ker_eq_zero {d : ℕ} {A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ} (hA : A ≠ 0) :
    volume (LinearMap.ker A : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
  Measure.addHaar_submodule volume (LinearMap.ker A) fun h ↦ hA (LinearMap.ext fun v ↦ by
    simpa using (h ▸ Submodule.mem_top : v ∈ LinearMap.ker A))

/-- Any affine hyperplane `{x | α x + β = 0}` for a nonzero linear functional `α : ℝ^m → ℝ` has
Lebesgue measure zero. -/
theorem volume_affineHyperplane_eq_zero {m : ℕ}
    {α : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ} (hα : α ≠ 0) (β : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin m) | α x + β = 0} = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, α v ≠ 0 := by by_contra h; push Not at h; exact hα (LinearMap.ext h)
  let x₀ : EuclideanSpace ℝ (Fin m) := ((-β) / α v) • v
  have hx₀ : α x₀ = -β := by simp [x₀, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  have heq : {x : EuclideanSpace ℝ (Fin m) | α x + β = 0} =
      x₀ +ᵥ (LinearMap.ker α : Set (EuclideanSpace ℝ (Fin m))) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, vadd_eq_add, SetLike.mem_coe,
      LinearMap.mem_ker]
    exact ⟨fun h ↦ ⟨x - x₀, by rw [map_sub, hx₀]; linarith, add_sub_cancel x₀ x⟩,
      fun ⟨u, hu, h⟩ ↦ by rw [← h, map_add, hu, add_zero, hx₀, neg_add_cancel]⟩
  rw [heq, MeasureTheory.measure_vadd]; exact volume_ker_eq_zero hα

/-- Composition of ReLU with a nonzero linear functional `A : ℝ^d → ℝ` lies in `ae-C^1(ℝ^d)`. -/
theorem isAeC1On_relu_comp {d : ℕ} {A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ} (hA : A ≠ 0) :
    IsAeC1On Set.univ (fun x ↦ EuclideanSpace.single (0 : Fin 1) (NeuralNetwork.relu (A x))) := by
  have hfun : (fun x ↦ EuclideanSpace.single (0 : Fin 1) (NeuralNetwork.relu (A x))) =
      fun x ↦ NeuralNetwork.relu (A x) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext x i; simp [PiLp.single_apply]
  have hopen : IsOpen (Set.univ \ (LinearMap.ker A : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [← compl_eq_univ_sdiff]
    exact (isClosed_singleton (x := (0 : ℝ))).isOpen_compl.preimage
      A.toContinuousLinearMap.continuous
  refine ⟨(LinearMap.ker A : Set _), subset_univ _, hopen, volume_ker_eq_zero hA, ?_, ?_⟩ <;>
    rw [hfun]
  · exact ((NeuralNetwork.continuous_relu.comp A.toContinuousLinearMap.continuous).smul
      continuous_const).continuousOn
  · rw [← compl_eq_univ_sdiff]
    exact ((contDiffOn_relu_compl_zero.comp A.toContinuousLinearMap.contDiff.contDiffOn
      fun x hx ↦ by simpa [SetLike.mem_coe, LinearMap.mem_ker] using hx).smul
        contDiffOn_const).of_le le_top

/-- Linear functional `A(x) = 3 x_0` on `ℝ^3` for the 3D ReLU layer examples. -/
def reluExLinear : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ where
  toFun x := 3 * x 0
  map_add' _ _ := by simp [mul_add]
  map_smul' _ _ := by simp; ring

/-- Coordinate formula for `reluExLinear`. -/
@[simp] lemma reluExLinear_apply (p : EuclideanSpace ℝ (Fin 3)) : reluExLinear p = 3 * p 0 := rfl

/-- The kernel of `reluExLinear` is 2-dimensional. -/
theorem finrank_ker_reluExLinear : Module.finrank ℝ (LinearMap.ker reluExLinear) = 2 :=
  finrank_ker_eq_sub_one fun h ↦ by
    have h0 : reluExLinear (EuclideanSpace.single 0 1) = 0 := by rw [h]; rfl
    simp at h0

/-- Single-neuron ReLU layer `f₃ = relu ∘ reluExLinear` on `ℝ^3`. -/
def reluExMap (x : EuclideanSpace ℝ (Fin 3)) : ℝ := NeuralNetwork.relu (reluExLinear x)

/-- On `{A p > 0}`, the fiber of `reluExMap` is the 2D affine hyperplane `p +ᵥ Ker(A)`. -/
theorem reluExFiber_of_pos {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < reluExLinear p) :
    {q | reluExMap q = reluExMap p} =
      p +ᵥ (LinearMap.ker reluExLinear : Set (EuclideanSpace ℝ (Fin 3))) := by
  ext q; simp only [Set.mem_ofPred_eq, reluExMap, NeuralNetwork.relu_eq_self_of_nonneg hp.le,
    Set.mem_vadd_set, vadd_eq_add]
  refine ⟨fun hq ↦ ?_, fun ⟨v, hv, h⟩ ↦ ?_⟩
  · rcases le_total (reluExLinear q) 0 with hqn | hqp
    · rw [NeuralNetwork.relu_eq_zero_of_nonpos hqn] at hq; linarith
    · rw [NeuralNetwork.relu_eq_self_of_nonneg hqp] at hq
      exact ⟨q - p, by rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hq, sub_self],
        add_sub_cancel p q⟩
  · subst h; simp only [SetLike.mem_coe, LinearMap.mem_ker] at hv
    rw [map_add, hv, add_zero, NeuralNetwork.relu_eq_self_of_nonneg hp.le]

/-- On `{A p ≤ 0}`, the fiber of `reluExMap` is the closed halfspace `{A q ≤ 0}`. -/
theorem reluExFiber_of_nonpos {p : EuclideanSpace ℝ (Fin 3)} (hp : reluExLinear p ≤ 0) :
    {q | reluExMap q = reluExMap p} = {q | reluExLinear q ≤ 0} := by
  ext q; simp only [Set.mem_ofPred_eq, reluExMap, NeuralNetwork.relu_eq_zero_of_nonpos hp]
  refine ⟨fun hq ↦ by_contra fun hlt ↦ ?_, fun hq ↦ NeuralNetwork.relu_eq_zero_of_nonpos hq⟩
  rw [NeuralNetwork.relu_eq_self_of_nonneg (not_le.1 hlt).le] at hq; linarith [not_le.1 hlt]

/-- The open negative octant lies inside the inactive fiber `{A q ≤ 0}`. -/
theorem reluExNegOctant_subset_fiber {p : EuclideanSpace ℝ (Fin 3)} (hp : reluExLinear p ≤ 0) :
    {q : EuclideanSpace ℝ (Fin 3) | ∀ i, q i < 0} ⊆ {q | reluExMap q = reluExMap p} := by
  rw [reluExFiber_of_nonpos hp]
  exact fun q hq ↦ by simp only [Set.mem_ofPred_eq, reluExLinear_apply]; linarith [hq 0]

/-- Open active halfspace `{x ∈ ℝ^3 | reluExLinear x > 0}`. -/
def reluExPosRegion : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 < reluExLinear x}
/-- Open inactive halfspace `{x ∈ ℝ^3 | reluExLinear x < 0}`. -/
def reluExNegRegion : Set (EuclideanSpace ℝ (Fin 3)) := {x | reluExLinear x < 0}
lemma isOpen_reluExPosRegion : IsOpen reluExPosRegion :=
  isOpen_lt continuous_const reluExLinear.toContinuousLinearMap.continuous
lemma isOpen_reluExNegRegion : IsOpen reluExNegRegion :=
  isOpen_lt reluExLinear.toContinuousLinearMap.continuous continuous_const
lemma contDiffOn_reluExMap_pos : ContDiffOn ℝ (⊤ + 1) reluExMap reluExPosRegion :=
  (reluExLinear.toContinuousLinearMap.contDiff.contDiffOn).congr fun _ hx ↦
    NeuralNetwork.relu_eq_self_of_nonneg (le_of_lt hx)
lemma contDiffOn_reluExMap_neg : ContDiffOn ℝ (⊤ + 1) reluExMap reluExNegRegion :=
  contDiffOn_const.congr fun _ hx ↦ NeuralNetwork.relu_eq_zero_of_nonpos (le_of_lt hx)
/-- Open active halfspace `{x ∈ ℝ^3 | reluExLinear x > 0}` as an `Opens` subset. -/
def reluExPosOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨reluExPosRegion, isOpen_reluExPosRegion⟩
/-- Open inactive halfspace `{x ∈ ℝ^3 | reluExLinear x < 0}` as an `Opens` subset. -/
def reluExNegOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨reluExNegRegion, isOpen_reluExNegRegion⟩
/-- Pullback metric `(f₃)^* g_ℝ` on the active open halfspace `{x | 0 < 3 x_0}`. -/
def reluExPullbackPos :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ⊤ reluExPosOpens :=
  pullbackFromAmbient reluExPosOpens reluExMap
    (show ContDiffOn ℝ (⊤ + 1) reluExMap reluExPosOpens from contDiffOn_reluExMap_pos)
    (ofEuclidean ℝ ⊤)
/-- Pullback metric `(f₃)^* g_ℝ` on the inactive open halfspace `{x | 3 x_0 < 0}`. -/
def reluExPullbackNeg :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ⊤ reluExNegOpens :=
  pullbackFromAmbient reluExNegOpens reluExMap
    (show ContDiffOn ℝ (⊤ + 1) reluExMap reluExNegOpens from contDiffOn_reluExMap_neg)
    (ofEuclidean ℝ ⊤)

private lemma fderiv_reluExMap_pos {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ reluExPosRegion) :
    fderiv ℝ reluExMap x = reluExLinear.toContinuousLinearMap := by
  have hnhds : reluExMap =ᶠ[𝓝 x] reluExLinear := Filter.eventually_of_mem
    (isOpen_reluExPosRegion.mem_nhds hx) fun _ hy ↦ NeuralNetwork.relu_eq_self_of_nonneg hy.le
  rw [hnhds.fderiv_eq]; exact reluExLinear.toContinuousLinearMap.fderiv

private lemma fderiv_reluExMap_neg {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ reluExNegRegion) :
    fderiv ℝ reluExMap x = 0 := by
  have hnhds : reluExMap =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := Filter.eventually_of_mem
    (isOpen_reluExNegRegion.mem_nhds hx) fun _ hy ↦ NeuralNetwork.relu_eq_zero_of_nonpos hy.le
  rw [hnhds.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)

/-- Coordinate pullback matrix on the active region equals `diag(9, 0, 0)`, with 2D kernel. -/
theorem reluExPullbackPos_toMatrix {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ reluExPosRegion) :
    toMatrix reluExPullbackPos ⟨x, hx⟩ =
        Matrix.of (fun i j ↦ if i = 0 ∧ j = 0 then (9 : ℝ) else 0) ∧
      Submodule.map (tangentToAmbient (⟨x, hx⟩ : reluExPosOpens)).toLinearMap
          (reluExPullbackPos.nullSubspace ⟨x, hx⟩) = LinearMap.ker reluExLinear := by
  let p : reluExPosOpens := ⟨x, hx⟩
  change toMatrix reluExPullbackPos p = _ ∧
    Submodule.map (tangentToAmbient p).toLinearMap (reluExPullbackPos.nullSubspace p) = _
  refine ⟨?_, ?_⟩
  · ext i j; rw [reluExPullbackPos, toMatrix_apply, pullbackFromAmbient_ofEuclidean_form,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    change inner ℝ (fderiv ℝ reluExMap x _) (fderiv ℝ reluExMap x _) = _
    rw [fderiv_reluExMap_pos hx]; simp only [LinearMap.coe_toContinuousLinearMap',
      reluExLinear_apply, PiLp.single_apply, Matrix.of_apply, Real.inner_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [reluExPullbackPos, nullSubspace_pullbackFromAmbient_eq_ker_fderiv reluExPosOpens reluExMap
      _ (ofEuclidean ℝ ⊤) (isPosDef_ofEuclidean ⊤) p]
    change (fderiv ℝ reluExMap x).ker = LinearMap.ker reluExLinear
    rw [fderiv_reluExMap_pos hx]; ext v; simp

/-- Coordinate pullback matrix on the inactive region vanishes identically (`rank = 0`). -/
theorem reluExPullbackNeg_toMatrix {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ reluExNegRegion) :
    toMatrix reluExPullbackNeg ⟨x, hx⟩ = 0 ∧
      Submodule.map (tangentToAmbient (⟨x, hx⟩ : reluExNegOpens)).toLinearMap
          (reluExPullbackNeg.nullSubspace ⟨x, hx⟩) = ⊤ := by
  let p : reluExNegOpens := ⟨x, hx⟩
  change toMatrix reluExPullbackNeg p = 0 ∧
    Submodule.map (tangentToAmbient p).toLinearMap (reluExPullbackNeg.nullSubspace p) = ⊤
  refine ⟨?_, ?_⟩
  · ext i j; rw [reluExPullbackNeg, toMatrix_apply, pullbackFromAmbient_ofEuclidean_form]
    change inner ℝ (fderiv ℝ reluExMap x _) (fderiv ℝ reluExMap x _) = 0
    rw [fderiv_reluExMap_neg hx]; simp
  · rw [reluExPullbackNeg, nullSubspace_pullbackFromAmbient_eq_ker_fderiv reluExNegOpens reluExMap
      _ (ofEuclidean ℝ ⊤) (isPosDef_ofEuclidean ⊤) p]
    change (fderiv ℝ reluExMap x).ker = ⊤; rw [fderiv_reluExMap_neg hx]; ext v; simp

/-- Explicit non-constant null curve in `reluExNegOpens` for `reluExPullbackNeg` (`ex:relu_2`). -/
theorem exists_nonconst_nullCurve_reluExNeg :
    ∃ γ : ℝ → reluExNegOpens, IsNullCurve reluExPullbackNeg γ 0 1 ∧ γ 0 ≠ γ 1 := by
  let p₀ : EuclideanSpace ℝ (Fin 3) := -EuclideanSpace.single 0 1
  let p₁ : EuclideanSpace ℝ (Fin 3) := (-2 : ℝ) • EuclideanSpace.single 0 1
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, lineCurve p₀ p₁ t ∈ reluExNegOpens := fun t ht ↦ by
    change reluExLinear (lineCurve p₀ p₁ t) < 0
    rw [lineCurve_def]
    simp only [p₀, p₁, map_add, map_neg, map_smul, map_sub, reluExLinear_apply,
      PiLp.single_apply, ↓reduceIte, mul_one, smul_eq_mul]
    linarith [ht.1]
  let γ : ℝ → reluExNegOpens := lineCurveOpens reluExNegOpens hseg
  have hγ_pc := isPiecewiseContMDiffOn_lineCurveOpens reluExNegOpens hseg
  obtain ⟨k, τ, hτ0, hτlast, hτstrict, hpieces⟩ := hγ_pc.exists_partition
  refine ⟨γ, ?_, ?_⟩
  · rw [isNullCurve_def]
    refine ⟨hγ_pc, k, τ, hτ0, hτlast, hτstrict, fun i ↦ ⟨hpieces i, fun s _ ↦ ?_⟩⟩
    rw [reluExPullbackNeg, mem_nullSubspace_pullbackFromAmbient_iff reluExNegOpens reluExMap _
      (ofEuclidean ℝ ⊤) (isPosDef_ofEuclidean ⊤) (γ s), fderiv_reluExMap_neg (γ s).2]
    simp
  · intro heq
    have h0 := congrArg (fun x : reluExNegOpens ↦ (x : EuclideanSpace ℝ (Fin 3)) 0) heq
    simp only [γ, lineCurveOpens_zero, lineCurveOpens_one] at h0
    simp [p₀, p₁] at h0

end ContinuousAndReLU

/-! ### Monotone activations composed with linear functionals (`prop:1d-monotone-funct`,
`cor:same_class`) -/

section MonotoneLayers

/-- Any fiber `σ⁻¹({y})` of a monotone or antitone map is order-connected (and convex). -/
lemma ordConnected_preimage_singleton {σ : ℝ → ℝ} (hmono : Monotone σ ∨ Antitone σ) (y : ℝ) :
    (σ ⁻¹' {y}).OrdConnected := by
  refine ⟨fun a ha b hb z hz ↦ ?_⟩
  simp only [mem_preimage, mem_singleton_iff] at ha hb ⊢
  rcases hmono with hm | hm
  · exact le_antisymm ((hm hz.2).trans_eq hb) (ha.symm.trans_le (hm hz.1))
  · exact le_antisymm ((hm hz.1).trans_eq ha) (hb.symm.trans_le (hm hz.2))

/-- For continuous monotone or antitone `σ : ℝ → ℝ`, every fiber `σ⁻¹({y})` is closed,
order-connected, convex, and either empty, a singleton, or has nonempty interior. -/
theorem monotone_fiber_structure {σ : ℝ → ℝ} (hcont : Continuous σ)
    (hmono : Monotone σ ∨ Antitone σ) (y : ℝ) :
    IsClosed (σ ⁻¹' {y}) ∧ (σ ⁻¹' {y}).OrdConnected ∧ Convex ℝ (σ ⁻¹' {y}) ∧
      (σ ⁻¹' {y} = ∅ ∨ (∃ t, σ ⁻¹' {y} = {t}) ∨ (interior (σ ⁻¹' {y})).Nonempty) := by
  have hord := ordConnected_preimage_singleton hmono y
  refine ⟨isClosed_singleton.preimage hcont, hord, hord.convex, ?_⟩
  by_cases hne : (σ ⁻¹' {y}).Nonempty
  · obtain ⟨t, ht⟩ := hne
    by_cases hsing : ∀ s ∈ σ ⁻¹' {y}, s = t
    · exact Or.inr (Or.inl ⟨t, Set.eq_singleton_iff_unique_mem.2 ⟨ht, hsing⟩⟩)
    · push Not at hsing; obtain ⟨s, hs, hst⟩ := hsing
      have hsub : Ioo (min s t) (max s t) ⊆ σ ⁻¹' {y} := fun z hz ↦ by
        rcases lt_or_gt_of_ne hst with h | h
        · exact hord.out hs ht
            ⟨(min_eq_left h.le ▸ hz.1).le, (max_eq_right h.le ▸ hz.2).le⟩
        · exact hord.out ht hs
            ⟨(min_eq_right h.le ▸ hz.1).le, (max_eq_left h.le ▸ hz.2).le⟩
      exact Or.inr (Or.inr ⟨(min s t + max s t) / 2, interior_maximal hsub isOpen_Ioo
        ⟨by linarith [min_lt_max.2 hst], by linarith [min_lt_max.2 hst]⟩⟩)
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 hne)

/-- Repaired `prop:1d-monotone-funct`: for any nonzero linear functional `A : ℝ^n → ℝ` and
continuous monotone or antitone `σ : ℝ → ℝ`, every fiber `(σ ∘ A)⁻¹({(σ ∘ A) p})` is closed and
is either an `(n - 1)`-dimensional affine translate of `Ker(A)` or has nonempty `n`-dimensional
interior. -/
theorem monotone_layer_fiber_dichotomy {n : ℕ} {A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ}
    (hA : A ≠ 0) {σ : ℝ → ℝ} (hcont : Continuous σ) (hmono : Monotone σ ∨ Antitone σ)
    (p : EuclideanSpace ℝ (Fin n)) :
    IsClosed ((σ ∘ A) ⁻¹' {(σ ∘ A) p}) ∧
      (((σ ∘ A) ⁻¹' {(σ ∘ A) p} = {q | q - p ∈ LinearMap.ker A} ∧
        Module.finrank ℝ (LinearMap.ker A) = n - 1) ∨
        (∃ q ∈ (σ ∘ A) ⁻¹' {(σ ∘ A) p},
          ∃ r > 0, Metric.ball q r ⊆ (σ ∘ A) ⁻¹' {(σ ∘ A) p})) := by
  obtain ⟨hclosed, _, _, htri⟩ := monotone_fiber_structure hcont hmono (σ (A p))
  refine ⟨hclosed.preimage A.toContinuousLinearMap.continuous, ?_⟩
  rcases htri with hempty | ⟨t, ht⟩ | ⟨u, hu⟩
  · exact absurd (Set.eq_empty_iff_forall_notMem.1 hempty (A p) rfl) not_false
  · left; refine ⟨?_, finrank_ker_eq_sub_one hA⟩; ext q
    have htap : A p = t := by
      have hp_mem : A p ∈ σ ⁻¹' {σ (A p)} := rfl
      simpa [ht] using hp_mem
    simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, Set.mem_ofPred_eq,
      LinearMap.mem_ker, map_sub]
    refine ⟨fun hq ↦ ?_, fun h ↦ by rw [sub_eq_zero.1 h]⟩
    have hqt : A q = t := by
      have hq_mem : A q ∈ σ ⁻¹' {σ (A p)} := hq
      simpa [ht] using hq_mem
    rw [hqt, htap, sub_self]
  · right
    obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by by_contra h; push Not at h; exact hA (LinearMap.ext h)
    let q : EuclideanSpace ℝ (Fin n) := (u / A v) • v
    have hAq : A q = u := by simp [q, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
    have hq_int : A q ∈ interior (σ ⁻¹' {σ (A p)}) := by simpa only [hAq] using hu
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (isOpen_interior.preimage A.toContinuousLinearMap.continuous) q hq_int
    exact ⟨q, (interior_subset hq_int : A q ∈ σ ⁻¹' {σ (A p)}), r, hr, fun x hx ↦
      (interior_subset (hball hx) : A x ∈ σ ⁻¹' {σ (A p)})⟩

/-- Any subset `S ⊆ ℝ^n` containing a nonempty open ball has `n`-dimensional `vectorSpan`. -/
theorem finrank_vectorSpan_eq_of_ball_subset {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {q : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hball : Metric.ball q r ⊆ S) :
    Module.finrank ℝ (vectorSpan ℝ S) = n := by
  have htop : vectorSpan ℝ S = ⊤ := Submodule.eq_top_iff'.2 fun v ↦ by
    by_cases hv : v = 0
    · exact hv ▸ Submodule.zero_mem _
    · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
      let t : ℝ := r / (2 * ‖v‖)
      have ht : 0 < t := by positivity
      have hmem : q + t • v ∈ Metric.ball q r := by
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.le]
        dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * ‖v‖)]
        nlinarith [hr, hnv]
      have hvs := vsub_mem_vectorSpan ℝ (hball hmem) (hball (Metric.mem_ball_self hr))
      rw [vsub_eq_sub, add_sub_cancel_left] at hvs
      simpa [inv_smul_smul₀ ht.ne'] using Submodule.smul_mem (vectorSpan ℝ S) t⁻¹ hvs
  rw [htop, finrank_top, finrank_euclideanSpace_fin]

private lemma lineCurve_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (t : ℝ) : lineCurve x y t = x + t • (y - x) := lineCurve_def x y t

/-- Corollary `cor:same_class` (part 1): `lineCurve p q` stays inside the common fiber of `σ ∘ A`
on `[0, 1]`. -/
theorem lineCurve_mem_fiber_of_eq {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) {σ : ℝ → ℝ}
    (hmono : Monotone σ ∨ Antitone σ) {p q : EuclideanSpace ℝ (Fin n)} (hpq : σ (A p) = σ (A q))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : σ (A (lineCurve p q t)) = σ (A p) := by
  have hAff : A (lineCurve p q t) = (1 - t) * A p + t * A q := by
    rw [lineCurve_eq, map_add, map_smul, map_sub, smul_eq_mul]; ring
  rcases le_total (A p) (A q) with h | h
  · exact (ordConnected_preimage_singleton hmono (σ (A p))).out rfl hpq.symm
      (by rw [hAff]; exact ⟨by nlinarith [ht.1, ht.2, h], by nlinarith [ht.1, ht.2, h]⟩)
  · exact (ordConnected_preimage_singleton hmono (σ (A p))).out hpq.symm rfl
      (by rw [hAff]; exact ⟨by nlinarith [ht.1, ht.2, h], by nlinarith [ht.1, ht.2, h]⟩)

/-- Corollary `cor:same_class` (part 2): at every `s ∈ [0, 1]` where `σ` is differentiable at
`A (lineCurve p q s)`, the derivative of `t ↦ σ (A (lineCurve p q t))` vanishes. -/
theorem deriv_comp_lineCurve_eq_zero {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) {σ : ℝ → ℝ}
    (hmono : Monotone σ ∨ Antitone σ) {p q : EuclideanSpace ℝ (Fin n)} (hpq : σ (A p) = σ (A q))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hd : DifferentiableAt ℝ σ (A (lineCurve p q s))) :
    deriv (fun t ↦ σ (A (lineCurve p q t))) s = 0 := by
  let φ : ℝ → ℝ := fun t ↦ σ (A (lineCurve p q t))
  have hAγ : HasDerivAt (fun t ↦ A (lineCurve p q t)) (A (q - p)) s := by
    simpa [Function.comp_def] using
      A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_lineCurve p q s)
  have hφ_diff : HasDerivAt φ (deriv σ (A (lineCurve p q s)) * A (q - p)) s :=
    hd.hasDerivAt.comp s hAγ
  have hφ_const : HasDerivWithinAt φ 0 (Icc (0 : ℝ) 1) s :=
    (hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (σ (A p))).congr
      (fun _ ht ↦ lineCurve_mem_fiber_of_eq A hmono hpq ht)
      (lineCurve_mem_fiber_of_eq A hmono hpq hs)
  rw [hφ_diff.deriv]
  exact (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv (Icc 0 1)
    hφ_diff.hasDerivWithinAt hφ_const

end MonotoneLayers

/-! ### Admissible null curves, `prop:null_continuous_1`, `prop:null_continuous_2`, and
`prop:one_dimensional_non_smooth_layer` -/

section AdmissibleNullCurves

/-- A piecewise `C^1` curve `γ` on `[u₀, u₁]` is an admissible null curve for `σ ∘ A` if it admits
a `C^1` partition such that on each open piece `(τ_i, τ_{i+1})`, whenever `σ` is differentiable at
`A (γ s)`, the directional derivative `(σ ∘ A ∘ γ)'(s)` vanishes. -/
def IsAdmissibleNullCurveOn {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (σ : ℝ → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (u₀ u₁ : ℝ) : Prop :=
  TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 γ u₀ u₁ ∧
    ∃ (k : ℕ) (τ : Fin (k + 2) → ℝ),
      τ 0 = u₀ ∧ τ (Fin.last (k + 1)) = u₁ ∧ (∀ i : Fin (k + 1), τ i.castSucc < τ i.succ) ∧
      ∀ i : Fin (k + 1),
        ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 γ (Icc (τ i.castSucc) (τ i.succ)) ∧
        ∀ s ∈ Ioo (τ i.castSucc) (τ i.succ), DifferentiableAt ℝ σ (A (γ s)) →
          deriv (fun t ↦ σ (A (γ t))) s = 0

/-- Chain-rule factorization `(σ ∘ A ∘ γ)'(s) = σ'(A (γ s)) * (A ∘ γ)'(s)`. -/
lemma deriv_comp_eq_mul_deriv {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) {σ : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {s : ℝ} (hγ : DifferentiableAt ℝ γ s)
    (hσ : DifferentiableAt ℝ σ (A (γ s))) :
    deriv (fun t ↦ σ (A (γ t))) s = deriv σ (A (γ s)) * deriv (A ∘ γ) s :=
  (HasDerivAt.comp s hσ.hasDerivAt
    (A.toContinuousLinearMap.differentiableAt.comp s hγ).hasDerivAt).deriv

/-- The segment `lineCurve p q` between points in the same fiber is an admissible null curve. -/
theorem isAdmissibleNullCurveOn_lineCurve_of_eq {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    {σ : ℝ → ℝ} (hmono : Monotone σ ∨ Antitone σ) {p q : EuclideanSpace ℝ (Fin n)}
    (hpq : σ (A p) = σ (A q)) :
    IsAdmissibleNullCurveOn A σ (lineCurve p q) 0 1 := by
  refine ⟨.of_contMDiffOn zero_lt_one (contDiff_lineCurve p q).contMDiff.contMDiffOn,
    0, ![0, 1], rfl, rfl, Fin.forall_fin_one.2 (by simp), Fin.forall_fin_one.2
      ⟨(contDiff_lineCurve p q).contMDiff.contMDiffOn, fun s hs hd ↦
        deriv_comp_lineCurve_eq_zero A hmono hpq (Ioo_subset_Icc_self hs) hd⟩⟩

/-- Any null curve for the pullback metric of `σ ∘ A` on an open `C^1` locus `A⁻¹'(U)` is an
admissible null curve. -/
theorem isNullCurve_pullback_implies_isAdmissibleNullCurveOn {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) {σ : ℝ → ℝ} (U : TopologicalSpace.Opens ℝ)
    (hσU : ContDiffOn ℝ (0 + 1) (σ ∘ A) (A ⁻¹' (U : Set ℝ)))
    {γ : ℝ → (⟨A ⁻¹' (U : Set ℝ), U.isOpen.preimage A.toContinuousLinearMap.continuous⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))}
    {u₀ u₁ : ℝ}
    (hnull : IsNullCurve (pullbackFromAmbient
      ⟨A ⁻¹' (U : Set ℝ), U.isOpen.preimage A.toContinuousLinearMap.continuous⟩
      (σ ∘ A) hσU (ofEuclidean ℝ 0)) γ u₀ u₁) :
    IsAdmissibleNullCurveOn A σ (Subtype.val ∘ γ) u₀ u₁ := by
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨A ⁻¹' (U : Set ℝ), U.isOpen.preimage A.toContinuousLinearMap.continuous⟩
  rw [isNullCurve_def] at hnull; rcases hnull with ⟨hnull_pc, k, τ, hτ0, hτlast, hτstrict, hpieces⟩
  refine ⟨Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_comp_contMDiff hnull_pc
    (contMDiff_subtype_val.of_le le_top), k, τ, hτ0, hτlast, hτstrict, fun i ↦ ?_⟩
  have hpiece_val : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (Subtype.val ∘ γ)
      (Icc (τ i.castSucc) (τ i.succ)) :=
    ((contMDiff_subtype_val (U := V)).of_le le_top).comp_contMDiffOn (hpieces i).1
  refine ⟨hpiece_val, fun s hs _ ↦ ?_⟩
  have hγ_diff : DifferentiableAt ℝ (Subtype.val ∘ γ) s :=
    ((contMDiffOn_iff_contDiffOn.1 hpiece_val).contDiffAt
      (Icc_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero
  have hker_fd : fderiv ℝ (σ ∘ A) ((γ s).1)
      (tangentToAmbient (γ s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ s 1)) = 0 :=
    (mem_nullSubspace_pullbackFromAmbient_iff V (σ ∘ A) hσU (ofEuclidean ℝ 0)
      (isPosDef_ofEuclidean 0) (γ s) _).1 ((hpieces i).2 s hs)
  have hvel : tangentToAmbient (γ s)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ s 1) = deriv (Subtype.val ∘ γ) s := by
    have h_id := mfderiv_restrictToAmbient_apply V (id : EuclideanSpace ℝ (Fin n) → _)
      (γ s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ s 1)
    rw [fderiv_id, ContinuousLinearMap.id_apply, tangentToAmbient_apply,
      tangentToAmbient_apply] at h_id
    have hcomp := congrArg (fun L ↦ L 1) (mfderiv_comp s
      (((contMDiff_restrictToAmbient V id contDiffOn_id) (γ s)).mdifferentiableAt one_ne_zero)
      ((((hpieces i).1 s (Ioo_subset_Icc_self hs)).contMDiffAt
        (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt one_ne_zero))
    have hfun : restrictToAmbient V id ∘ γ = Subtype.val ∘ γ :=
      funext fun t ↦ restrictToAmbient_apply V id (γ t)
    have hlhs : mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (restrictToAmbient V id ∘ γ) s 1 =
        deriv (Subtype.val ∘ γ) s := by
      rw [hfun, mfderiv_eq_fderiv, hγ_diff.hasFDerivAt.fderiv]; rfl
    exact h_id.symm.trans (hcomp.symm.trans hlhs)
  rw [hvel] at hker_fd
  have hc := ((hσU.contDiffAt ((U.isOpen.preimage A.toContinuousLinearMap.continuous).mem_nhds
    (γ s).2)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s hγ_diff.hasDerivAt
  change deriv ((σ ∘ A) ∘ (Subtype.val ∘ γ)) s = 0; rw [hc.deriv, hker_fd]

lemma mem_iUnion_Icc_of_partition {k : ℕ} {τ : Fin (k + 2) → ℝ} {u₀ u₁ w : ℝ}
    (hτ0 : τ 0 = u₀) (hτlast : τ (Fin.last (k + 1)) = u₁) (hw : w ∈ Icc u₀ u₁) :
    ∃ i : Fin (k + 1), w ∈ Icc (τ i.castSucc) (τ i.succ) := by
  let Q : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ τ i.castSucc ≤ w
  have hQ : Q.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [hτ0] using hw.1⟩⟩
  refine ⟨Q.max' hQ, (Finset.mem_filter.1 (Q.max'_mem hQ)).2, ?_⟩
  by_cases hlast : Q.max' hQ = Fin.last k
  · simpa [hlast, Fin.succ_last, hτlast] using hw.2
  · have hlt_k : (Q.max' hQ).1 < k :=
      lt_of_le_of_ne (Nat.lt_succ_iff.1 (Q.max' hQ).2) fun e ↦ hlast (Fin.ext e)
    let j : Fin (k + 1) := ⟨(Q.max' hQ).1 + 1, by omega⟩
    by_contra hnot; push Not at hnot
    have hle := Finset.le_max' Q j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot.le⟩)
    change (Q.max' hQ).1 + 1 ≤ (Q.max' hQ).1 at hle; omega

theorem piecewise_const_on_open_value {ψ : ℝ → ℝ} {u₀ u₁ : ℝ}
    (hψ_cont : ContinuousOn ψ (Icc u₀ u₁)) {k : ℕ} {τ : Fin (k + 2) → ℝ} (hτ0 : τ 0 = u₀)
    (hτlast : τ (Fin.last (k + 1)) = u₁)
    (hpieces : ∀ i : Fin (k + 1), DifferentiableOn ℝ ψ (Ioo (τ i.castSucc) (τ i.succ)))
    {U : Set ℝ} (hU : IsOpen U) {h : ℝ → ℝ} (hinj : InjOn h U) (hh : DifferentiableOn ℝ h U)
    (hderiv : ∀ i : Fin (k + 1), ∀ s ∈ Ioo (τ i.castSucc) (τ i.succ),
      ψ s ∈ U → deriv h (ψ s) * deriv ψ s = 0)
    {y : ℝ} (hy : y ∈ U) (hy_hit : ∃ s₁ ∈ Icc u₀ u₁, ψ s₁ = y) :
    ∀ s ∈ Icc u₀ u₁, ψ s = y := by
  let S : Set (Icc u₀ u₁) := {s | ψ s.1 = y}
  have hS_closed : IsClosed S :=
    isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.1 hψ_cont)
  have hseg : ∀ a b : ℝ, a < b → Icc a b ⊆ Icc u₀ u₁ → (∀ j : Fin (k + 2), τ j ∉ Ioo a b) →
      (∀ w ∈ Icc a b, ψ w ∈ U) → ψ a = ψ b := by
    intro a b hab hsub_icc hno_j hU_sub
    obtain ⟨i, hi1, hi2⟩ := mem_iUnion_Icc_of_partition hτ0 hτlast
      (hsub_icc (⟨by linarith, by linarith⟩ : (a + b) / 2 ∈ Icc a b))
    have hi_sub : Ioo a b ⊆ Ioo (τ i.castSucc) (τ i.succ) := fun r hr ↦
      ⟨by_contra fun hle ↦ hno_j i.castSucc ⟨lt_of_lt_of_le hr.1 (not_lt.1 hle),
        lt_of_le_of_lt hi1 (by linarith [hr.2])⟩,
       by_contra fun hle ↦ hno_j i.succ ⟨lt_of_lt_of_le (by linarith [hr.1]) hi2,
        lt_of_le_of_lt (not_lt.1 hle) hr.2⟩⟩
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope (h ∘ ψ) (fun _ ↦ 0) hab
      (hh.continuousOn.comp (hψ_cont.mono hsub_icc) fun w hw ↦ hU_sub w hw) fun w hw ↦ by
        have h' := (hh.differentiableAt (hU.mem_nhds
          (hU_sub w (Ioo_subset_Icc_self hw)))).hasDerivAt.comp w
          ((hpieces i).differentiableAt (isOpen_Ioo.mem_nhds (hi_sub hw))).hasDerivAt
        simpa [hderiv i w (hi_sub hw) (hU_sub w (Ioo_subset_Icc_self hw))] using h'
    have heq_h : h (ψ a) = h (ψ b) := by
      rcases div_eq_zero_iff.1 hc.symm with h0 | h0
      · change h (ψ b) - h (ψ a) = 0 at h0; linarith
      · exact absurd h0 (sub_ne_zero.2 hab.ne')
    exact hinj (hU_sub a (left_mem_Icc.2 hab.le)) (hU_sub b (right_mem_Icc.2 hab.le)) heq_h
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; intro s hs; have hψs : ψ s.1 = y := hs
    obtain ⟨δ₁, hδ₁, hball₁⟩ :=
      Metric.mem_nhdsWithin_iff.1 (hψ_cont s.1 s.2 (hU.mem_nhds (hψs ▸ hy)))
    let P : Finset (Fin (k + 2)) := Finset.univ.filter fun j ↦ τ j ≠ s.1
    let δ : ℝ := if hP : P.Nonempty then min δ₁ (P.inf' hP fun j ↦ |τ j - s.1|) else δ₁
    have hδ : 0 < δ := by
      dsimp only [δ]; split_ifs with hP
      · exact lt_min hδ₁ ((Finset.lt_inf'_iff hP).2 fun j hj ↦
          abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hj).2))
      · exact hδ₁
    have hno_part : ∀ j : Fin (k + 2), τ j ∈ Ioo (s.1 - δ) (s.1 + δ) → τ j = s.1 := fun j hj ↦
      by_contra fun hne ↦ by
        have hjP : j ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
        have hinf : δ ≤ |τ j - s.1| := by
          dsimp only [δ]; split_ifs with hP
          exacts [(min_le_right _ _).trans (Finset.inf'_le _ hjP), absurd ⟨j, hjP⟩ hP]
        exact absurd (abs_lt.2 ⟨by linarith [hj.1], by linarith [hj.2]⟩) (not_lt.2 hinf)
    have hδ_le : δ ≤ δ₁ := by dsimp only [δ]; split_ifs; exacts [min_le_left _ _, le_rfl]
    have hU_oo : ∀ w ∈ Icc u₀ u₁ ∩ Ioo (s.1 - δ) (s.1 + δ), ψ w ∈ U := fun w ⟨hw1, hw2⟩ ↦
      hball₁ ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                 exact ⟨by linarith [hw2.1], by linarith [hw2.2]⟩, hw1⟩
    refine Filter.mem_of_superset (((isOpen_Ioo (a := s.1 - δ) (b := s.1 + δ)).preimage
      continuous_subtype_val).mem_nhds ⟨by linarith, by linarith⟩) fun t ht ↦ ?_
    rcases lt_trichotomy t.1 s.1 with h | he | h
    · exact (hseg t.1 s.1 h (Icc_subset_Icc t.2.1 s.2.2)
        (fun j hj ↦ by
          have := hno_part j ⟨lt_of_lt_of_le ht.1 hj.1.le, hj.2.trans_le (by linarith)⟩
          linarith [hj.2])
        fun w hw ↦ hU_oo w ⟨Icc_subset_Icc t.2.1 s.2.2 hw,
          lt_of_lt_of_le ht.1 hw.1, lt_of_le_of_lt hw.2 (by linarith)⟩).trans hψs
    · change ψ t.1 = y; rw [he, hψs]
    · exact (hseg s.1 t.1 h (Icc_subset_Icc s.2.1 t.2.2)
        (fun j hj ↦ by
          have := hno_part j ⟨(by linarith : s.1 - δ < s.1).trans hj.1, hj.2.trans_le ht.2.le⟩
          linarith [hj.1])
        fun w hw ↦ hU_oo w ⟨Icc_subset_Icc s.2.1 t.2.2 hw,
          lt_of_lt_of_le (by linarith) hw.1, lt_of_le_of_lt hw.2 ht.2⟩).symm.trans hψs
  rcases @isClopen_iff _ _ (Subtype.preconnectedSpace isPreconnected_Icc) S |>.1
      ⟨hS_closed, hS_open⟩ with hE | hU_all
  · obtain ⟨s₁, hs₁, hψ₁⟩ := hy_hit
    exact absurd (hE ▸ hψ₁ : (⟨s₁, hs₁⟩ : Icc u₀ u₁) ∈ (∅ : Set (Icc u₀ u₁))) (notMem_empty _)
  · intro s hs; exact (by rw [hU_all]; trivial : (⟨s, hs⟩ : Icc u₀ u₁) ∈ S)

/-- ReLU-type activation vanishing on `(-∞, a]` and given by `h` on `(a, ∞)`. -/
def halfZeroAct (a : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ a then 0 else h x

lemma halfZeroAct_of_le {a : ℝ} {h : ℝ → ℝ} {x : ℝ} (hx : x ≤ a) :
    halfZeroAct a h x = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hx h

lemma halfZeroAct_of_gt {a : ℝ} {h : ℝ → ℝ} {x : ℝ} (hx : a < x) :
    halfZeroAct a h x = h x := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hx)

/-- Monotonicity or antitonicity of `halfZeroAct a h` from continuity at `a` and strict
monotonicity or antitonicity of `h` on `(a, ∞)`. -/
lemma monotone_or_antitone_halfZeroAct {a : ℝ} {h : ℝ → ℝ}
    (hcont_a : ContinuousAt (halfZeroAct a h) a)
    (hmono : StrictMonoOn h (Ioi a) ∨ StrictAntiOn h (Ioi a)) :
    Monotone (halfZeroAct a h) ∨ Antitone (halfZeroAct a h) := by
  have hlim : Tendsto h (𝓝[>] a) (𝓝 0) := by
    have hc : Tendsto (halfZeroAct a h) (𝓝[>] a) (𝓝 0) := by
      simpa only [ContinuousWithinAt, halfZeroAct_of_le le_rfl] using
        hcont_a.continuousWithinAt (s := Ioi a)
    exact hc.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx; exact halfZeroAct_of_gt hx)
  rcases hmono with hs | hs
  · left
    have hnn : ∀ x > a, 0 ≤ h x := fun x hx ↦ le_of_tendsto hlim <| Filter.eventually_of_mem
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hx))) fun _ hy ↦
        hs.monotoneOn hy.1 hx hy.2.le
    intro x y hxy; rcases le_or_gt x a with hx | hx
    · rw [halfZeroAct_of_le hx]; rcases le_or_gt y a with hy | hy
      exacts [(halfZeroAct_of_le hy).ge, (halfZeroAct_of_gt hy).symm ▸ hnn y hy]
    · rw [halfZeroAct_of_gt hx, halfZeroAct_of_gt (hx.trans_le hxy)]
      exact hs.monotoneOn hx (hx.trans_le hxy) hxy
  · right
    have hnp : ∀ x > a, h x ≤ 0 := fun x hx ↦ ge_of_tendsto hlim <| Filter.eventually_of_mem
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hx))) fun _ hy ↦
        hs.antitoneOn hy.1 hx hy.2.le
    intro x y hxy; rcases le_or_gt x a with hx | hx
    · rw [halfZeroAct_of_le hx]; rcases le_or_gt y a with hy | hy
      exacts [(halfZeroAct_of_le hy).le, (halfZeroAct_of_gt hy).symm ▸ hnp y hy]
    · rw [halfZeroAct_of_gt hx, halfZeroAct_of_gt (hx.trans_le hxy)]
      exact hs.antitoneOn hx (hx.trans_le hxy) hxy

/-- Proposition `prop:null_continuous_1` (form (a)): any piecewise `C^1` curve whose velocity lies
in the pullback kernel on the active region `{A x > a}` keeps `(halfZeroAct a h ∘ A)(γ s)`
constant along `[u₀, u₁]`. -/
theorem eq_of_null_halfZeroAct {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    {a : ℝ} {h : ℝ → ℝ} (hh : DifferentiableOn ℝ h (Ioi a))
    (hmono : StrictMonoOn h (Ioi a) ∨ StrictAntiOn h (Ioi a))
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {u₀ u₁ : ℝ} (hu : u₀ < u₁)
    (hγ_cont : ContinuousOn γ (Icc u₀ u₁)) {k : ℕ} {τ : Fin (k + 2) → ℝ} (hτ0 : τ 0 = u₀)
    (hτlast : τ (Fin.last (k + 1)) = u₁)
    (hpieces : ∀ i : Fin (k + 1),
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 γ (Icc (τ i.castSucc) (τ i.succ)) ∧
      ∀ s ∈ Ioo (τ i.castSucc) (τ i.succ),
        a < A (γ s) → deriv h (A (γ s)) * deriv (A ∘ γ) s = 0) :
    ∀ s ∈ Icc u₀ u₁, halfZeroAct a h (A (γ s)) = halfZeroAct a h (A (γ u₀)) := by
  have hinj : InjOn h (Ioi a) := by rcases hmono with hs | hs <;> exact hs.injOn
  have hψ_cont : ContinuousOn (A ∘ γ) (Icc u₀ u₁) :=
    A.toContinuousLinearMap.continuous.comp_continuousOn hγ_cont
  have hψ_diff : ∀ i : Fin (k + 1), DifferentiableOn ℝ (A ∘ γ) (Ioo (τ i.castSucc) (τ i.succ)) :=
    fun i s hs ↦ (A.toContinuousLinearMap.differentiableAt.comp s
      (((contMDiffOn_iff_contDiffOn.1 (hpieces i).1).contDiffAt
        (Icc_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero)).differentiableWithinAt
  by_cases hex : ∃ s₁ ∈ Icc u₀ u₁, a < A (γ s₁)
  · obtain ⟨s₁, hs₁, ha₁⟩ := hex
    have hconst := piecewise_const_on_open_value hψ_cont hτ0 hτlast hψ_diff
      isOpen_Ioi hinj hh (fun i s hs hsa ↦ (hpieces i).2 s hs hsa) ha₁ ⟨s₁, hs₁, rfl⟩
    intro s hs; change halfZeroAct a h ((A ∘ γ) s) = halfZeroAct a h ((A ∘ γ) u₀)
    rw [hconst s hs, hconst u₀ (left_mem_Icc.2 hu.le)]
  · push Not at hex
    intro s hs; rw [halfZeroAct_of_le (hex s hs), halfZeroAct_of_le (hex u₀ (left_mem_Icc.2 hu.le))]

/-- Corollary of `prop:null_continuous_1` (form (a)) for `IsAdmissibleNullCurveOn`. -/
theorem eq_of_isAdmissibleNullCurveOn_halfZeroAct {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) {a : ℝ} {h : ℝ → ℝ}
    (hh : DifferentiableOn ℝ h (Ioi a)) (hmono : StrictMonoOn h (Ioi a) ∨ StrictAntiOn h (Ioi a))
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {u₀ u₁ : ℝ}
    (hγ : IsAdmissibleNullCurveOn A (halfZeroAct a h) γ u₀ u₁) :
    ∀ s ∈ Icc u₀ u₁, halfZeroAct a h (A (γ s)) = halfZeroAct a h (A (γ u₀)) := by
  rcases hγ with ⟨hγ_pc, k, τ, hτ0, hτlast, _, hpieces⟩
  refine eq_of_null_halfZeroAct A hh hmono hγ_pc.lt hγ_pc.continuousOn hτ0 hτlast
    (fun i ↦ ⟨(hpieces i).1, fun s hs hsa ↦ ?_⟩)
  have hnhds : halfZeroAct a h =ᶠ[𝓝 (A (γ s))] h := by
    filter_upwards [Ioi_mem_nhds hsa] with y hy; exact halfZeroAct_of_gt hy
  have hσs : DifferentiableAt ℝ (halfZeroAct a h) (A (γ s)) :=
    (hh.differentiableAt (Ioi_mem_nhds hsa)).congr_of_eventuallyEq hnhds
  have hγs := ((contMDiffOn_iff_contDiffOn.1 (hpieces i).1).contDiffAt
    (Icc_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero
  have h0 := (hpieces i).2 s hs hσs
  rwa [deriv_comp_eq_mul_deriv A hγs hσs, hnhds.deriv_eq] at h0

/-- No admissible null curve for `reluExMap` connects `{3 x₀ > 0}` to `{3 x₀ ≤ 0}` (`ex:relu_2`).
-/
theorem not_isAdmissibleNullCurveOn_reluEx_of_pos_nonpos
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : 0 < reluExLinear p) (hq : reluExLinear q ≤ 0) :
    ¬ ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      IsAdmissibleNullCurveOn reluExLinear NeuralNetwork.relu γ 0 1 ∧ γ 0 = p ∧ γ 1 = q := by
  rintro ⟨γ, hγ, rfl, rfl⟩
  have hrelu : NeuralNetwork.relu = halfZeroAct 0 id := funext fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · rw [NeuralNetwork.relu_eq_zero_of_nonpos hx, halfZeroAct_of_le hx]
    · rw [NeuralNetwork.relu_eq_self_of_nonneg hx.le, halfZeroAct_of_gt hx, id]
  have hconst := eq_of_isAdmissibleNullCurveOn_halfZeroAct reluExLinear differentiableOn_id
    (Or.inl (strictMono_id.strictMonoOn _)) (hrelu ▸ hγ) 1 (right_mem_Icc.2 zero_le_one)
  rw [halfZeroAct_of_le hq, halfZeroAct_of_gt hp, id] at hconst; linarith

/-- Symmetric half-zero activation (`prop:null_continuous_1`, form (b)), vanishing on `[b, ∞)`
and given by `h` on `(-∞, b)`. -/
def upperZeroAct (b : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ := if b ≤ x then 0 else h x

lemma upperZeroAct_of_ge {b : ℝ} {h : ℝ → ℝ} {x : ℝ} (hx : b ≤ x) :
    upperZeroAct b h x = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hx h

lemma upperZeroAct_of_lt {b : ℝ} {h : ℝ → ℝ} {x : ℝ} (hx : x < b) :
    upperZeroAct b h x = h x := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hx)

lemma upperZeroAct_eq_halfZeroAct_neg (b : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    upperZeroAct b h x = halfZeroAct (-b) (fun t ↦ h (-t)) (-x) := by
  by_cases hx : b ≤ x
  · rw [upperZeroAct_of_ge hx, halfZeroAct_of_le (neg_le_neg hx)]
  · push Not at hx
    rw [upperZeroAct_of_lt hx, halfZeroAct_of_gt (neg_lt_neg hx), neg_neg]

private lemma strictMono_or_anti_neg {b : ℝ} {h : ℝ → ℝ}
    (hmono : StrictMonoOn h (Iio b) ∨ StrictAntiOn h (Iio b)) :
    StrictMonoOn (fun t ↦ h (-t)) (Ioi (-b)) ∨ StrictAntiOn (fun t ↦ h (-t)) (Ioi (-b)) := by
  rcases hmono with hm | hm
  · exact Or.inr fun x hx y hy hxy ↦ hm (mem_Iio.2 (neg_lt.1 hy)) (mem_Iio.2 (neg_lt.1 hx))
      (neg_lt_neg hxy)
  · exact Or.inl fun x hx y hy hxy ↦ hm (mem_Iio.2 (neg_lt.1 hy)) (mem_Iio.2 (neg_lt.1 hx))
      (neg_lt_neg hxy)

/-- Monotonicity or antitonicity of `upperZeroAct b h` by reflection `x ↦ -x` from
`halfZeroAct`. -/
lemma monotone_or_antitone_upperZeroAct {b : ℝ} {h : ℝ → ℝ}
    (hcont_b : ContinuousAt (upperZeroAct b h) b)
    (hmono : StrictMonoOn h (Iio b) ∨ StrictAntiOn h (Iio b)) :
    Monotone (upperZeroAct b h) ∨ Antitone (upperZeroAct b h) := by
  have heq : (fun t ↦ upperZeroAct b h (-t)) = halfZeroAct (-b) (fun t ↦ h (-t)) :=
    funext fun t ↦ by rw [upperZeroAct_eq_halfZeroAct_neg, neg_neg]
  have hcont_neg : ContinuousAt (halfZeroAct (-b) (fun t ↦ h (-t))) (-b) := by
    rw [← heq]
    exact (by simpa only [neg_neg] using hcont_b : ContinuousAt (upperZeroAct b h) (-(-b))).comp
      continuous_neg.continuousAt
  rcases monotone_or_antitone_halfZeroAct hcont_neg (strictMono_or_anti_neg hmono) with hm | ha
  · exact Or.inr fun x y hxy ↦ by
      simp only [upperZeroAct_eq_halfZeroAct_neg]; exact hm (neg_le_neg hxy)
  · exact Or.inl fun x y hxy ↦ by
      simp only [upperZeroAct_eq_halfZeroAct_neg]; exact ha (neg_le_neg hxy)

/-- Proposition `prop:null_continuous_1` (form (b)): reflection `x ↦ -x` reduction to
`eq_of_null_halfZeroAct`. -/
theorem eq_of_null_upperZeroAct {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    {b : ℝ} {h : ℝ → ℝ} (hh : DifferentiableOn ℝ h (Iio b))
    (hmono : StrictMonoOn h (Iio b) ∨ StrictAntiOn h (Iio b))
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {u₀ u₁ : ℝ} (hu : u₀ < u₁)
    (hγ_cont : ContinuousOn γ (Icc u₀ u₁)) {k : ℕ} {τ : Fin (k + 2) → ℝ} (hτ0 : τ 0 = u₀)
    (hτlast : τ (Fin.last (k + 1)) = u₁)
    (hpieces : ∀ i : Fin (k + 1),
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 γ (Icc (τ i.castSucc) (τ i.succ)) ∧
      ∀ s ∈ Ioo (τ i.castSucc) (τ i.succ),
        A (γ s) < b → deriv h (A (γ s)) * deriv (A ∘ γ) s = 0) :
    ∀ s ∈ Icc u₀ u₁, upperZeroAct b h (A (γ s)) = upperZeroAct b h (A (γ u₀)) := by
  have hh_neg : DifferentiableOn ℝ (fun t ↦ h (-t)) (Ioi (-b)) :=
    hh.comp differentiable_neg.differentiableOn fun t ht ↦ mem_Iio.2 (neg_lt.1 ht)
  have hres := eq_of_null_halfZeroAct (-A) hh_neg (strictMono_or_anti_neg hmono) hu hγ_cont
    hτ0 hτlast (fun i ↦ ⟨(hpieces i).1, fun s hs hsa ↦ ?_⟩)
  · intro s hs; simpa only [upperZeroAct_eq_halfZeroAct_neg, LinearMap.neg_apply] using hres s hs
  · have hsa' : A (γ s) < b := by have : -b < -A (γ s) := hsa; linarith
    have hdh : deriv (fun t ↦ h (-t)) ((-A) (γ s)) = -deriv h (A (γ s)) := by
      have hd : HasDerivAt h (deriv h (A (γ s))) (-((-A) (γ s))) := by
        simpa only [LinearMap.neg_apply, neg_neg] using
          (hh.differentiableAt (Iio_mem_nhds hsa')).hasDerivAt
      have hc := (hd.comp ((-A) (γ s)) (hasDerivAt_neg ((-A) (γ s)))).deriv
      change deriv (fun t ↦ h (-t)) ((-A) (γ s)) =
        deriv h (A (γ s)) * -1 at hc; rw [hc, mul_neg_one]
    have hdA : deriv ((-A) ∘ γ) s = -deriv (A ∘ γ) s := by
      change deriv (fun t ↦ -(A ∘ γ) t) s = -deriv (A ∘ γ) s; exact deriv.neg
    rw [hdh, hdA, neg_mul_neg]; exact (hpieces i).2 s hs hsa'

/-- Corollary of `prop:null_continuous_1` (form (b)) for `IsAdmissibleNullCurveOn`. -/
theorem eq_of_isAdmissibleNullCurveOn_upperZeroAct {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) {b : ℝ} {h : ℝ → ℝ}
    (hh : DifferentiableOn ℝ h (Iio b)) (hmono : StrictMonoOn h (Iio b) ∨ StrictAntiOn h (Iio b))
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {u₀ u₁ : ℝ}
    (hγ : IsAdmissibleNullCurveOn A (upperZeroAct b h) γ u₀ u₁) :
    ∀ s ∈ Icc u₀ u₁, upperZeroAct b h (A (γ s)) = upperZeroAct b h (A (γ u₀)) := by
  rcases hγ with ⟨hγ_pc, k, τ, hτ0, hτlast, _, hpieces⟩
  refine eq_of_null_upperZeroAct A hh hmono hγ_pc.lt hγ_pc.continuousOn hτ0 hτlast
    (fun i ↦ ⟨(hpieces i).1, fun s hs hsb ↦ ?_⟩)
  have hnhds : upperZeroAct b h =ᶠ[𝓝 (A (γ s))] h := by
    filter_upwards [Iio_mem_nhds hsb] with y hy; exact upperZeroAct_of_lt hy
  have hσs : DifferentiableAt ℝ (upperZeroAct b h) (A (γ s)) :=
    (hh.differentiableAt (Iio_mem_nhds hsb)).congr_of_eventuallyEq hnhds
  have hγs := ((contMDiffOn_iff_contDiffOn.1 (hpieces i).1).contDiffAt
    (Icc_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero
  have h0 := (hpieces i).2 s hs hσs
  rwa [deriv_comp_eq_mul_deriv A hγs hσs, hnhds.deriv_eq] at h0

/-- Proposition `prop:one_dimensional_non_smooth_layer` (symmetric upper-zero case). -/
theorem fiber_iff_isAdmissibleNullCurveOn_upperZeroAct {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) {b : ℝ} {h : ℝ → ℝ}
    (hcont_b : ContinuousAt (upperZeroAct b h) b) (hh : DifferentiableOn ℝ h (Iio b))
    (hmono : StrictMonoOn h (Iio b) ∨ StrictAntiOn h (Iio b))
    (p q : EuclideanSpace ℝ (Fin n)) :
    upperZeroAct b h (A p) = upperZeroAct b h (A q) ↔
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
        IsAdmissibleNullCurveOn A (upperZeroAct b h) γ 0 1 ∧ γ 0 = p ∧ γ 1 = q := by
  refine ⟨fun hpq ↦ ⟨lineCurve p q, isAdmissibleNullCurveOn_lineCurve_of_eq A
    (monotone_or_antitone_upperZeroAct hcont_b hmono) hpq, lineCurve_zero p q, lineCurve_one p q⟩,
    ?_⟩
  rintro ⟨γ, hγ, h0, h1⟩
  have hc :=
    eq_of_isAdmissibleNullCurveOn_upperZeroAct A hh hmono hγ 1 (right_mem_Icc.2 zero_le_one)
  simpa [h0, h1] using hc.symm

/-- Non-monotone asymmetric V-shaped activation `x ↦ -x` (`x ≤ 0`) and `2x` (`x > 0`). -/
def absLinearNonMono (x : ℝ) : ℝ := if x ≤ 0 then -x else 2 * x

/-- `absLinearNonMono` is neither monotone nor antitone, yet has nonzero derivative off `0`. -/
theorem absLinearNonMono_counterexample :
    ¬ Monotone absLinearNonMono ∧ ¬ Antitone absLinearNonMono ∧
      (∀ x ≠ 0, deriv absLinearNonMono x ≠ 0) ∧
      absLinearNonMono (-2) = absLinearNonMono 1 ∧
      absLinearNonMono (lineCurve (-2) 1 (2 / 3 : ℝ)) ≠ absLinearNonMono (-2) := by
  refine ⟨fun hm ↦ ?_, fun ha ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
  · have h := hm (show (-2 : ℝ) ≤ 0 by norm_num); simp [absLinearNonMono] at h; norm_num at h
  · have h := ha (show (0 : ℝ) ≤ 1 by norm_num); simp [absLinearNonMono] at h; norm_num at h
  · rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hnhds : absLinearNonMono =ᶠ[𝓝 x] (fun t : ℝ ↦ -t) := Filter.eventually_of_mem
        (Iio_mem_nhds hlt) fun _ hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy.le h
      rw [hnhds.deriv_eq]; simp
    · have hnhds : absLinearNonMono =ᶠ[𝓝 x] (fun t : ℝ ↦ 2 * t) := Filter.eventually_of_mem
        (Ioi_mem_nhds hgt) fun _ hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hy)
      rw [hnhds.deriv_eq]; simp
  · simp [absLinearNonMono]
  · rw [lineCurve_eq]; simp [absLinearNonMono]; norm_num

/-- Piecewise affine activation with `k` breakpoints `b : Fin k → ℝ` and `k + 1` affine pieces
`m i * x + q i`. -/
def piecewiseAffine {k : ℕ} (b : Fin k → ℝ) (m q : Fin (k + 1) → ℝ) (x : ℝ) : ℝ :=
  let idx : Fin (k + 1) :=
    ⟨(Finset.univ.filter fun j : Fin k ↦ b j ≤ x).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin k))⟩
  m idx * x + q idx

private def pieceIdx {k : ℕ} (b : Fin k → ℝ) (x : ℝ) : Fin (k + 1) :=
  ⟨(Finset.univ.filter fun j : Fin k ↦ b j ≤ x).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin k))⟩

private lemma pieceIdx_le_iff_lt {k : ℕ} {b : Fin k → ℝ} (hb : StrictMono b) (x : ℝ) (i : Fin k) :
    (pieceIdx b x).1 ≤ i.1 ↔ x < b i := by
  refine ⟨fun hle ↦ by_contra fun hnot ↦ ?_, fun hlt ↦ ?_⟩
  · push Not at hnot
    have hsub : Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ i.1) ⊆
        Finset.univ.filter (fun j : Fin k ↦ b j ≤ x) := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hb.monotone (Fin.le_def.2 hj)).trans hnot
    have hcard : i.1 + 1 ≤ (pieceIdx b x).1 := by
      have hc := Finset.card_le_card hsub
      have hfin : (Finset.univ.filter fun j : Fin k ↦ j.1 ≤ i.1).card = i.1 + 1 := by
        rw [show (Finset.univ.filter fun j : Fin k ↦ j.1 ≤ i.1) = Finset.Iic i by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
            Fin.le_def], Fin.card_Iic]
      exact hfin ▸ hc
    omega
  · have hsub : Finset.univ.filter (fun j : Fin k ↦ b j ≤ x) ⊆
        Finset.univ.filter (fun j : Fin k ↦ j.1 < i.1) := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact Fin.lt_def.1 (hb.lt_iff_lt.1 (hj.trans_lt hlt))
    have hfin : (Finset.univ.filter fun j : Fin k ↦ j.1 < i.1).card = i.1 := by
      rw [show (Finset.univ.filter fun j : Fin k ↦ j.1 < i.1) = Finset.Iio i by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
          Fin.lt_def], Fin.card_Iio]
    exact (Finset.card_le_card hsub).trans_eq hfin

private lemma pieceIdx_at_breakpoint {k : ℕ} {b : Fin k → ℝ} (hb : StrictMono b) (i : Fin k) :
    pieceIdx b (b i) = i.succ := by
  apply Fin.ext; simp only [Fin.val_succ]
  have hgt : i.1 < (pieceIdx b (b i)).1 :=
    not_le.1 fun h ↦ lt_irrefl (b i) ((pieceIdx_le_iff_lt hb (b i) i).1 h)
  by_cases htop : i.1 + 1 < k
  · have hle := (pieceIdx_le_iff_lt hb (b i) ⟨i.1 + 1, htop⟩).2
      (hb (Fin.lt_def.2 (Nat.lt_succ_self i.1)))
    dsimp at hle; omega
  · have hlt := (pieceIdx b (b i)).2; omega

private lemma pieceIdx_left_of_breakpoint {k : ℕ} {b : Fin k → ℝ} (hb : StrictMono b) (i : Fin k)
    {x : ℝ} (hxi : x < b i) (hprev : ∀ j : Fin k, j < i → b j ≤ x) :
    pieceIdx b x = i.castSucc := by
  apply Fin.ext; simp only [Fin.val_castSucc]
  have hle := (pieceIdx_le_iff_lt hb x i).2 hxi
  by_cases hi0 : i.1 = 0
  · omega
  · let i' : Fin k := ⟨i.1 - 1, by omega⟩
    have hgt : i'.1 < (pieceIdx b x).1 :=
      not_le.1 fun h ↦ lt_irrefl x ((pieceIdx_le_iff_lt hb x i').1 h |>.trans_le (hprev i'
        (Fin.lt_def.2 (by dsimp [i']; omega))))
    dsimp [i'] at hgt; omega

private lemma piecewiseAffine_eventuallyEq {k : ℕ} (b : Fin k → ℝ) (m q : Fin (k + 1) → ℝ)
    {x : ℝ} (hx : x ∉ Set.range b) :
    piecewiseAffine b m q =ᶠ[𝓝 x] (fun y ↦ m (pieceIdx b x) * y + q (pieceIdx b x)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (Set.finite_range b).isClosed.isOpen_compl x hx
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  have hfilt : (Finset.univ.filter fun j : Fin k ↦ b j ≤ y) =
      Finset.univ.filter fun j : Fin k ↦ b j ≤ x := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hbj_not : ¬ |b j - x| < ε := fun hmem ↦ hball hmem ⟨j, rfl⟩
    have hbj := le_abs.1 (not_lt.1 hbj_not)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    rcases le_or_gt (b j) x with hbx | hbx
    · exact ⟨fun _ ↦ hbx, fun _ ↦ by rcases hbj with h | h <;> linarith⟩
    · exact ⟨fun hyb ↦ absurd (by linarith : b j < x + ε)
        (not_lt.2 (by rcases hbj with h | h <;> linarith)), fun hxb ↦ absurd hxb (not_le.2 hbx)⟩
  exact congrArg (fun idx ↦ m idx * y + q idx) (Fin.ext (by simp [pieceIdx, hfilt]))

lemma piecewiseAffine_differentiableAt_and_deriv {k : ℕ} (b : Fin k → ℝ) (m q : Fin (k + 1) → ℝ)
    {x : ℝ} (hx : x ∉ Set.range b) :
    DifferentiableAt ℝ (piecewiseAffine b m q) x ∧
      ∃ i : Fin (k + 1), deriv (piecewiseAffine b m q) x = m i := by
  have hnhds := piecewiseAffine_eventuallyEq b m q hx
  refine ⟨(((differentiableAt_id (𝕜 := ℝ)).const_mul _).add_const _).congr_of_eventuallyEq hnhds,
    pieceIdx b x, ?_⟩
  rw [hnhds.deriv_eq]; simp

private lemma exists_nhds_breakpoint_pieceIdx {k : ℕ} {b : Fin k → ℝ} (hb : StrictMono b)
    (i : Fin k) :
    ∃ δ > 0, (∀ y ∈ Ioo (b i - δ) (b i), pieceIdx b y = i.castSucc ∧ y ∉ Set.range b) ∧
      (∀ y ∈ Ico (b i) (b i + δ), pieceIdx b y = i.succ) ∧
      (∀ y ∈ Ioo (b i) (b i + δ), y ∉ Set.range b) := by
  let P : Finset (Fin k) := Finset.univ.filter (· ≠ i)
  let δ : ℝ := if hP : P.Nonempty then P.inf' hP fun j ↦ |b j - b i| else 1
  have hδ : 0 < δ := by
    dsimp only [δ]; split_ifs with hP
    · exact (Finset.lt_inf'_iff hP).2 fun j hj ↦
        abs_pos.2 (sub_ne_zero.2 (hb.injective.ne (Finset.mem_filter.1 hj).2))
    · exact zero_lt_one
  have hδ_le : ∀ j : Fin k, j ≠ i → δ ≤ |b j - b i| := fun j hji ↦ by
    have hjP : j ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, hji⟩
    dsimp only [δ]; split_ifs with hP; exacts [Finset.inf'_le _ hjP, absurd ⟨j, hjP⟩ hP]
  have hnot : ∀ y ∈ Ioo (b i - δ) (b i + δ), y ≠ b i → y ∉ Set.range b := fun y hy hne ⟨j, hj⟩ ↦
    absurd (abs_lt.2 ⟨by linarith [hy.1, hj], by linarith [hy.2, hj]⟩)
      (not_lt.2 (hδ_le j fun h ↦ hne (hj ▸ congrArg b h)))
  refine ⟨δ, hδ, fun y hy ↦ ⟨pieceIdx_left_of_breakpoint hb i hy.2 fun j hj ↦ by
    have := hδ_le j hj.ne; rw [abs_of_neg (sub_neg.2 (hb hj))] at this; linarith [hy.1],
    hnot y ⟨hy.1, hy.2.trans (lt_add_of_pos_right _ hδ)⟩ hy.2.ne⟩, fun y hy ↦ ?_,
    fun y hy ↦ hnot y ⟨(sub_lt_self _ hδ).trans hy.1, hy.2⟩ hy.1.ne'⟩
  apply Fin.ext; simp only [Fin.val_succ]
  have hgt : i.1 < (pieceIdx b y).1 :=
    not_le.1 fun h ↦ not_lt.2 hy.1 ((pieceIdx_le_iff_lt hb y i).1 h)
  by_cases htop : i.1 + 1 < k
  · let i' : Fin k := ⟨i.1 + 1, htop⟩
    have hd := hδ_le i' (Fin.ne_of_gt (Fin.lt_def.2 (Nat.lt_succ_self i.1)))
    rw [abs_of_pos (sub_pos.2 (hb (Fin.lt_def.2 (Nat.lt_succ_self i.1))))] at hd
    have hle := (pieceIdx_le_iff_lt hb y i').2 (by linarith [hy.2]); dsimp [i'] at hle; omega
  · have hlt := (pieceIdx b y).2; omega

/-- Continuity of `piecewiseAffine` under strictly increasing breakpoints and gluing. -/
theorem continuous_piecewiseAffine {k : ℕ} (b : Fin k → ℝ) (m q : Fin (k + 1) → ℝ)
    (hb : StrictMono b)
    (hglue : ∀ i : Fin k, m i.castSucc * b i + q i.castSucc = m i.succ * b i + q i.succ) :
    Continuous (piecewiseAffine b m q) := continuous_iff_continuousAt.2 fun x₀ ↦ by
  by_cases hrange : x₀ ∈ Set.range b
  · obtain ⟨i, rfl⟩ := hrange
    obtain ⟨δ, hδ, hL, hR, _⟩ := exists_nhds_breakpoint_pieceIdx hb i
    have hval : piecewiseAffine b m q (b i) = m i.succ * b i + q i.succ := by
      change m (pieceIdx b (b i)) * b i + q (pieceIdx b (b i)) = _
      rw [pieceIdx_at_breakpoint hb i]
    have hcL : ContinuousWithinAt (fun y ↦ m i.castSucc * y + q i.castSucc) (Iio (b i)) (b i) :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousWithinAt
    have hcR : ContinuousWithinAt (fun y ↦ m i.succ * y + q i.succ) (Ici (b i)) (b i) :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousWithinAt
    exact continuousAt_iff_continuous_left'_right'.2
      ⟨hcL.congr_of_eventuallyEq (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Ioi_mem_nhds (sub_lt_self (b i) hδ)))) fun y hy ↦ by
        change m (pieceIdx b y) * y + q (pieceIdx b y) = _; rw [(hL y ⟨hy.2, hy.1⟩).1])
        (hval.trans (hglue i).symm),
       (hcR.congr_of_eventuallyEq (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_of_pos_right (b i) hδ)))) fun y hy ↦ by
        change m (pieceIdx b y) * y + q (pieceIdx b y) = _; rw [hR y ⟨hy.1, hy.2⟩]) hval).mono
        Ioi_subset_Ici_self⟩
  · exact (piecewiseAffine_differentiableAt_and_deriv b m q hrange).1.continuousAt

/-- Gluing lemma for `piecewiseAffine`: if breakpoints `b` are strictly increasing, affine pieces
agree at each `b i` (`m i * b i + q i = m (i + 1) * b i + q (i + 1)`), and all slopes `m i > 0`,
then `piecewiseAffine b m q` is continuous, strictly increasing, and monotone on `ℝ`. -/
theorem continuous_and_monotone_piecewiseAffine {k : ℕ} (b : Fin k → ℝ)
    (m q : Fin (k + 1) → ℝ) (hb : StrictMono b)
    (hglue : ∀ i : Fin k, m i.castSucc * b i + q i.castSucc = m i.succ * b i + q i.succ)
    (hm : ∀ i : Fin (k + 1), 0 < m i) :
    Continuous (piecewiseAffine b m q) ∧ StrictMono (piecewiseAffine b m q) ∧
      Monotone (piecewiseAffine b m q) := by
  have hstrict : StrictMono (piecewiseAffine b m q) := by
    have haux : ∀ d : ℕ, ∀ x y : ℝ, x ≤ y → (pieceIdx b y).1 - (pieceIdx b x).1 = d →
        piecewiseAffine b m q x ≤ piecewiseAffine b m q y ∧
          (x < y → piecewiseAffine b m q x < piecewiseAffine b m q y) := by
      intro d; induction d with
      | zero =>
        intro x y hxy hd
        have hle_idx : (pieceIdx b x).1 ≤ (pieceIdx b y).1 := by
          dsimp only [pieceIdx]; exact Finset.card_le_card fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans hxy
        have hidx : pieceIdx b x = pieceIdx b y := Fin.ext (by omega)
        change m (pieceIdx b x) * x + q (pieceIdx b x) ≤ m (pieceIdx b y) * y + q (pieceIdx b y) ∧
          (x < y → m (pieceIdx b x) * x + q (pieceIdx b x) < m (pieceIdx b y) * y +
            q (pieceIdx b y))
        rw [hidx]
        exact ⟨by nlinarith [hm (pieceIdx b y), hxy],
          fun hlt ↦ by nlinarith [hm (pieceIdx b y), hlt]⟩
      | succ n ih =>
        intro x y hxy hd
        have hlt_idx : (pieceIdx b x).1 < (pieceIdx b y).1 := by omega
        let i : Fin k :=
          ⟨(pieceIdx b x).1, lt_of_lt_of_le hlt_idx (Nat.lt_succ_iff.1 (pieceIdx b y).2)⟩
        have hxi : x < b i := (pieceIdx_le_iff_lt hb x i).1 le_rfl
        have hiy : b i ≤ y := not_lt.1 fun h ↦ not_lt.2 ((pieceIdx_le_iff_lt hb y i).2 h) hlt_idx
        have hidx_x : pieceIdx b x = i.castSucc := pieceIdx_left_of_breakpoint hb i hxi
          fun j hj ↦ not_lt.1 fun hxj ↦ not_lt.2 ((pieceIdx_le_iff_lt hb x j).2 hxj)
            (Fin.lt_def.1 hj)
        have hidx_bi : pieceIdx b (b i) = i.succ := pieceIdx_at_breakpoint hb i
        have hstep1 : piecewiseAffine b m q x < piecewiseAffine b m q (b i) := by
          change m (pieceIdx b x) * x + q (pieceIdx b x) <
            m (pieceIdx b (b i)) * b i + q (pieceIdx b (b i))
          rw [hidx_x, hidx_bi, ← hglue i]; nlinarith [hm i.castSucc, hxi]
        have hstep2 := (ih (b i) y hiy (by rw [hidx_bi]; dsimp [i] at hd ⊢; omega)).1
        exact ⟨hstep1.le.trans hstep2, fun _ ↦ lt_of_lt_of_le hstep1 hstep2⟩
    intro x y hxy; exact (haux ((pieceIdx b y).1 - (pieceIdx b x).1) x y hxy.le rfl).2 hxy
  exact ⟨continuous_piecewiseAffine b m q hb hglue, hstrict, hstrict.monotone⟩

private lemma ivt_of_ne {ψ : ℝ → ℝ} {u₀ u₁ s : ℝ} (hs : s ∈ Icc u₀ u₁)
    (hψ : ContinuousOn ψ (Icc u₀ u₁)) (hne : ψ u₀ ≠ ψ s) {z : ℝ}
    (hz : z ∈ Ioo (min (ψ u₀) (ψ s)) (max (ψ u₀) (ψ s))) :
    ∃ t ∈ Icc u₀ u₁, ψ t = z := by
  have hsub := hψ.mono (Icc_subset_Icc_right hs.2)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc hs.1 hsub
      (by simpa [min_eq_left hlt.le, max_eq_right hlt.le] using Ioo_subset_Icc_self hz)
    exact ⟨t, Icc_subset_Icc_right hs.2 ht, hteq⟩
  · obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' hs.1 hsub
      (by simpa [min_eq_right hlt.le, max_eq_left hlt.le] using Ioo_subset_Icc_self hz)
    exact ⟨t, Icc_subset_Icc_right hs.2 ht, hteq⟩

private lemma const_of_piecewise_deriv_zero_compl_range {n k p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (b : Fin k → ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {u₀ u₁ : ℝ} (hu : u₀ < u₁)
    (hγ_cont : ContinuousOn γ (Icc u₀ u₁)) {τ : Fin (p + 2) → ℝ} (hτ0 : τ 0 = u₀)
    (hτlast : τ (Fin.last (p + 1)) = u₁)
    (hpieces : ∀ i : Fin (p + 1),
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 γ (Icc (τ i.castSucc) (τ i.succ)))
    (hzero : ∀ i : Fin (p + 1), ∀ s ∈ Ioo (τ i.castSucc) (τ i.succ),
      A (γ s) ∉ Set.range b → deriv (A ∘ γ) s = 0) :
    ∀ s ∈ Icc u₀ u₁, A (γ s) = A (γ u₀) := fun s hs ↦ by_contra fun hne ↦ by
  have hψ_cont : ContinuousOn (A ∘ γ) (Icc u₀ u₁) :=
    A.toContinuousLinearMap.continuous.comp_continuousOn hγ_cont
  have hψ_diff : ∀ i : Fin (p + 1),
      DifferentiableOn ℝ (A ∘ γ) (Ioo (τ i.castSucc) (τ i.succ)) := fun i t ht ↦
    (A.toContinuousLinearMap.differentiableAt.comp t
      (((contMDiffOn_iff_contDiffOn.1 (hpieces i)).contDiffAt
        (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero)).differentiableWithinAt
  obtain ⟨y, hy_oo, hy_not⟩ :=
    ((Ioo_infinite (min_lt_max.2 (Ne.symm hne))).sdiff (finite_range b)).nonempty
  have hall := piecewise_const_on_open_value hψ_cont hτ0 hτlast hψ_diff
    (Set.finite_range b).isClosed.isOpen_compl (Set.injOn_id _) differentiableOn_id
    (fun i t ht htU ↦ by rw [deriv_id, one_mul]; exact hzero i t ht htU)
    hy_not (ivt_of_ne hs hψ_cont (Ne.symm hne) hy_oo)
  have hu0_eq : A (γ u₀) = y := hall u₀ (left_mem_Icc.2 hu.le)
  rcases lt_or_gt_of_ne (Ne.symm hne) with hlt | hlt
  · have h1 := hy_oo.1; rw [min_eq_left hlt.le, hu0_eq] at h1; exact lt_irrefl _ h1
  · have h2 := hy_oo.2; rw [max_eq_left hlt.le, hu0_eq] at h2; exact lt_irrefl _ h2

/-- Proposition `prop:null_continuous_2`: for a piecewise affine activation with nonzero slopes
`m i ≠ 0`, any admissible null curve keeps `A (γ s)` and `(σ ∘ A)(γ s)` constant on `[u₀, u₁]`. -/
theorem eq_of_null_piecewiseAffine {n k : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
    (b : Fin k → ℝ) (m q : Fin (k + 1) → ℝ) (hm : ∀ i, m i ≠ 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {u₀ u₁ : ℝ}
    (hγ : IsAdmissibleNullCurveOn A (piecewiseAffine b m q) γ u₀ u₁) :
    ∀ s ∈ Icc u₀ u₁,
      A (γ s) = A (γ u₀) ∧ piecewiseAffine b m q (A (γ s)) = piecewiseAffine b m q (A (γ u₀)) := by
  rcases hγ with ⟨hγ_pc, p, τ, hτ0, hτlast, _, hpieces⟩
  have hconst_A := const_of_piecewise_deriv_zero_compl_range A b hγ_pc.lt hγ_pc.continuousOn
    hτ0 hτlast (fun i ↦ (hpieces i).1) fun i t ht htU ↦ by
    obtain ⟨hdσ, idx, hderivσ⟩ := piecewiseAffine_differentiableAt_and_deriv b m q htU
    have hγt := ((contMDiffOn_iff_contDiffOn.1 (hpieces i).1).contDiffAt
      (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero
    have h0 := (hpieces i).2 t ht hdσ
    rw [deriv_comp_eq_mul_deriv A hγt hdσ] at h0
    change deriv (piecewiseAffine b m q) (A (γ t)) * deriv (A ∘ γ) t = 0 at h0
    rw [hderivσ] at h0; exact (mul_eq_zero.1 h0).resolve_left (hm idx)
  intro s hs; exact ⟨hconst_A s hs, congrArg (piecewiseAffine b m q) (hconst_A s hs)⟩

/-- Proposition `prop:null_continuous_2` allowing flat pieces (`m i = 0`): for continuous glued
`piecewiseAffine` with distinct adjacent slopes, any piecewise `C^1` null curve along which
`(piecewiseAffine b m q)'(A (γ s))` is constant away from breakpoints preserves output on
`[u₀, u₁]`. -/
theorem eq_of_null_piecewiseAffine_of_constDeriv {n k p : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (b : Fin k → ℝ) (m q : Fin (k + 1) → ℝ)
    (hb : StrictMono b)
    (hglue : ∀ i : Fin k, m i.castSucc * b i + q i.castSucc = m i.succ * b i + q i.succ)
    (hm_diff : ∀ i : Fin k, m i.castSucc ≠ m i.succ)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {u₀ u₁ : ℝ} (hu : u₀ < u₁)
    (hγ_cont : ContinuousOn γ (Icc u₀ u₁)) {τ : Fin (p + 2) → ℝ} (hτ0 : τ 0 = u₀)
    (hτlast : τ (Fin.last (p + 1)) = u₁)
    (hconstDeriv : ∃ c : ℝ, ∀ i : Fin (p + 1), ∀ s ∈ Ioo (τ i.castSucc) (τ i.succ),
      A (γ s) ∉ Set.range b → deriv (piecewiseAffine b m q) (A (γ s)) = c)
    (hpieces : ∀ i : Fin (p + 1),
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 γ (Icc (τ i.castSucc) (τ i.succ)) ∧
      ∀ s ∈ Ioo (τ i.castSucc) (τ i.succ), A (γ s) ∉ Set.range b →
        deriv (piecewiseAffine b m q) (A (γ s)) * deriv (A ∘ γ) s = 0) :
    ∀ s ∈ Icc u₀ u₁,
      piecewiseAffine b m q (A (γ s)) = piecewiseAffine b m q (A (γ u₀)) := by
  obtain ⟨c, hc⟩ := hconstDeriv
  by_cases hc0 : c = 0
  · subst hc0; intro s hs; by_cases hxs : A (γ u₀) = A (γ s)
    · rw [hxs]
    · have hψ_cont : ContinuousOn (A ∘ γ) (Icc u₀ u₁) :=
        A.toContinuousLinearMap.continuous.comp_continuousOn hγ_cont
      let a₀ := min (A (γ u₀)) (A (γ s)); let b₀ := max (A (γ u₀)) (A (γ s))
      have hm0 : ∀ y ∈ Ioo a₀ b₀, y ∉ Set.range b → m (pieceIdx b y) = 0 := fun y hy hy_not ↦ by
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 <| inter_mem
          (inter_mem (isOpen_Ioo.mem_nhds hy)
            ((Set.finite_range b).isClosed.isOpen_compl.mem_nhds hy_not))
          (piecewiseAffine_eventuallyEq b m q hy_not).eventually_nhds
        obtain ⟨z, hz_oo, hz_tau⟩ := ((Ioo_infinite (by linarith : y - ε < y + ε)).sdiff
          (finite_range fun j : Fin (p + 2) ↦ A (γ (τ j)))).nonempty
        have hz_ball : z ∈ Metric.ball y ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz_oo.1, hz_oo.2]
        obtain ⟨⟨hz_ab, hz_not⟩, hz_nhds⟩ := hball hz_ball
        obtain ⟨t, ht, htz⟩ := ivt_of_ne hs hψ_cont hxs hz_ab
        change A (γ t) = z at htz
        obtain ⟨i, hi1, hi2⟩ := mem_iUnion_Icc_of_partition hτ0 hτlast ht
        have hti : t ∈ Ioo (τ i.castSucc) (τ i.succ) :=
          ⟨lt_of_le_of_ne hi1 fun h ↦ hz_tau ⟨i.castSucc, by simp [h, htz]⟩,
           lt_of_le_of_ne hi2 fun h ↦ hz_tau ⟨i.succ, by simp [← h, htz]⟩⟩
        have hdz := hc i t hti (htz.symm ▸ hz_not)
        have hz_ev : piecewiseAffine b m q =ᶠ[𝓝 z]
            fun w ↦ m (pieceIdx b y) * w + q (pieceIdx b y) := hz_nhds
        rw [htz, hz_ev.deriv_eq] at hdz; simpa using hdz
      have hno_b : ∀ j : Fin k, b j ∉ Ioo a₀ b₀ := fun j hj ↦ by
        obtain ⟨δ, hδ, hL, hR, hR_not⟩ := exists_nhds_breakpoint_pieceIdx hb j
        let δ' := min δ (min (b j - a₀) (b₀ - b j))
        have hδ' : 0 < δ' := lt_min hδ (lt_min (sub_pos.2 hj.1) (sub_pos.2 hj.2))
        have hL_p := hL (b j - δ' / 2)
          ⟨by linarith [min_le_left δ (min (b j - a₀) (b₀ - b j))], by linarith⟩
        have hmL : m j.castSucc = 0 := hL_p.1 ▸ hm0 _
          ⟨by linarith [(min_le_right δ (min (b j - a₀) (b₀ - b j))).trans (min_le_left _ _)],
            by linarith [hj.2]⟩ hL_p.2
        have hmR : m j.succ = 0 := hR (b j + δ' / 2)
          ⟨by linarith, by linarith [min_le_left δ (min (b j - a₀) (b₀ - b j))]⟩ ▸
          hm0 _ ⟨by linarith [hj.1],
            by linarith [(min_le_right δ (min (b j - a₀) (b₀ - b j))).trans (min_le_right _ _)]⟩
            (hR_not _ ⟨by linarith, by linarith [min_le_left δ (min (b j - a₀) (b₀ - b j))]⟩)
        exact hm_diff j (hmL.trans hmR.symm)
      have hab₀ : a₀ < b₀ := min_lt_max.2 hxs
      let y₀ := (a₀ + b₀) / 2
      have hy₀ : y₀ ∈ Ioo a₀ b₀ := ⟨by dsimp [y₀]; linarith, by dsimp [y₀]; linarith⟩
      have hm_y₀ : m (pieceIdx b y₀) = 0 := hm0 y₀ hy₀ fun ⟨j, hj⟩ ↦ hno_b j (hj ▸ hy₀)
      have ha_idx : pieceIdx b a₀ = pieceIdx b y₀ := by
        apply Fin.ext; dsimp only [pieceIdx]; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.trans hy₀.1.le,
          fun h ↦ by_contra fun hnot ↦ hno_b j ⟨not_le.1 hnot, h.trans_lt hy₀.2⟩⟩
      have hpb₀ : piecewiseAffine b m q b₀ = q (pieceIdx b y₀) := by
        change m (pieceIdx b b₀) * b₀ + q (pieceIdx b b₀) = _
        by_cases hb₀ : b₀ ∈ Set.range b
        · obtain ⟨j₀, hbj₀⟩ := hb₀
          have hy₀_idx := pieceIdx_left_of_breakpoint hb j₀ (hbj₀ ▸ hy₀.2) fun j hj ↦
            (by_contra fun hnot ↦ hno_b j ⟨not_le.1 hnot, (hb hj).trans_eq hbj₀⟩ : b j ≤ a₀).trans
              hy₀.1.le
          rw [← hbj₀, pieceIdx_at_breakpoint hb j₀, ← hglue j₀, ← hy₀_idx, hm_y₀, zero_mul,
            zero_add]
        · have hb_idx : pieceIdx b b₀ = pieceIdx b y₀ := by
            apply Fin.ext; dsimp only [pieceIdx]; congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ (by_contra fun hnot ↦ hno_b j ⟨not_le.1 hnot,
              lt_of_le_of_ne h fun heq ↦ hb₀ ⟨j, heq⟩⟩ : b j ≤ a₀).trans hy₀.1.le,
              fun h ↦ h.trans hy₀.2.le⟩
          rw [hb_idx, hm_y₀, zero_mul, zero_add]
      have heq_ab : piecewiseAffine b m q a₀ = piecewiseAffine b m q b₀ := by
        change m (pieceIdx b a₀) * a₀ + q (pieceIdx b a₀) = _
        rw [ha_idx, hm_y₀, zero_mul, zero_add, hpb₀]
      rcases le_total (A (γ u₀)) (A (γ s)) with hle | hle
      · simpa [a₀, b₀, min_eq_left hle, max_eq_right hle] using heq_ab.symm
      · simpa [a₀, b₀, min_eq_right hle, max_eq_left hle] using heq_ab
  · have hconst_A := const_of_piecewise_deriv_zero_compl_range A b hu hγ_cont hτ0 hτlast
      (fun i ↦ (hpieces i).1) fun i t ht htU ↦ by
      have h0 := (hpieces i).2 t ht htU; rw [hc i t ht htU] at h0
      exact (mul_eq_zero.1 h0).resolve_left hc0
    intro s hs; rw [hconst_A s hs]

/-- Proposition `prop:one_dimensional_non_smooth_layer` (half-zero case). -/
theorem fiber_iff_isAdmissibleNullCurveOn_halfZeroAct {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) {a : ℝ} {h : ℝ → ℝ}
    (hcont_a : ContinuousAt (halfZeroAct a h) a) (hh : DifferentiableOn ℝ h (Ioi a))
    (hmono : StrictMonoOn h (Ioi a) ∨ StrictAntiOn h (Ioi a))
    (p q : EuclideanSpace ℝ (Fin n)) :
    halfZeroAct a h (A p) = halfZeroAct a h (A q) ↔
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
        IsAdmissibleNullCurveOn A (halfZeroAct a h) γ 0 1 ∧ γ 0 = p ∧ γ 1 = q := by
  refine ⟨fun hpq ↦ ⟨lineCurve p q, isAdmissibleNullCurveOn_lineCurve_of_eq A
    (monotone_or_antitone_halfZeroAct hcont_a hmono) hpq, lineCurve_zero p q, lineCurve_one p q⟩,
    ?_⟩
  rintro ⟨γ, hγ, h0, h1⟩
  have hc := eq_of_isAdmissibleNullCurveOn_halfZeroAct A hh hmono hγ 1 (right_mem_Icc.2 zero_le_one)
  simpa [h0, h1] using hc.symm

/-- Proposition `prop:one_dimensional_non_smooth_layer` (monotone/antitone piecewise-affine
case). -/
theorem fiber_iff_isAdmissibleNullCurveOn_piecewiseAffine {n k : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (b : Fin k → ℝ) (m q : Fin (k + 1) → ℝ)
    (hm : ∀ i, m i ≠ 0)
    (hmono : Monotone (piecewiseAffine b m q) ∨ Antitone (piecewiseAffine b m q))
    (x y : EuclideanSpace ℝ (Fin n)) :
    piecewiseAffine b m q (A x) = piecewiseAffine b m q (A y) ↔
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
        IsAdmissibleNullCurveOn A (piecewiseAffine b m q) γ 0 1 ∧ γ 0 = x ∧ γ 1 = y := by
  refine ⟨fun hxy ↦ ⟨lineCurve x y, isAdmissibleNullCurveOn_lineCurve_of_eq A hmono hxy,
    lineCurve_zero x y, lineCurve_one x y⟩, ?_⟩
  rintro ⟨γ, hγ, h0, h1⟩
  have hc := (eq_of_null_piecewiseAffine A b m q hm hγ 1 (right_mem_Icc.2 zero_le_one)).2
  simpa [h0, h1] using hc.symm

/-- Concrete 3-piece continuous strictly increasing `piecewiseAffine` witness (`k = 2`,
breakpoints `0, 1`, slopes `1, 2, 3`, intercepts `0, 0, -1`) witnessing non-vacuity of
`continuous_and_monotone_piecewiseAffine` and
`fiber_iff_isAdmissibleNullCurveOn_piecewiseAffine`. -/
theorem piecewiseAffine_threePiece_witness :
    let b : Fin 2 → ℝ := ![0, 1]
    let m : Fin 3 → ℝ := ![1, 2, 3]
    let q : Fin 3 → ℝ := ![0, 0, -1]
    let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 5]
    Continuous (piecewiseAffine b m q) ∧ StrictMono (piecewiseAffine b m q) ∧
      (¬ ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        IsAdmissibleNullCurveOn A (piecewiseAffine b m q) γ 0 1 ∧ γ 0 = x ∧ γ 1 = y) ∧
      (∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        IsAdmissibleNullCurveOn A (piecewiseAffine b m q) γ 0 1 ∧ γ 0 = y ∧ γ 1 = z) := by
  intro b m q A x y z
  have hb : StrictMono b := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [b]
  have hglue : ∀ i : Fin 2, m i.castSucc * b i + q i.castSucc = m i.succ * b i + q i.succ := by
    intro i; fin_cases i <;> simp [b, m, q]; norm_num
  have hm_pos : ∀ i : Fin 3, 0 < m i := fun i ↦ by fin_cases i <;> simp [m]
  obtain ⟨hcont, hstrict, hmono⟩ := continuous_and_monotone_piecewiseAffine b m q hb hglue hm_pos
  have hm_ne : ∀ i : Fin 3, m i ≠ 0 := fun i ↦ (hm_pos i).ne'
  refine ⟨hcont, hstrict, ?_, ?_⟩
  · rw [← fiber_iff_isAdmissibleNullCurveOn_piecewiseAffine A b m q hm_ne (Or.inl hmono)]
    exact (hstrict (by simp [A, x, y]; norm_num : A x < A y)).ne
  · rw [← fiber_iff_isAdmissibleNullCurveOn_piecewiseAffine A b m q hm_ne (Or.inl hmono),
      show A y = A z by simp [A, y, z]]

/-- Leaky ReLU example (`example:leaky_pullback`) with negative slope `-0.1` and positive slope
`1`. -/
def leakyReluEx (x : ℝ) : ℝ := if x < 0 then (-0.1 : ℝ) * x else x

lemma leakyReluEx_def (x : ℝ) : leakyReluEx x = if x < 0 then (-0.1 : ℝ) * x else x := rfl

/-- Bridge between `leakyReluEx` and `SpecialActivation.leakyReluFn (-0.1)`. -/
theorem leakyReluEx_eq_leakyReluFn : leakyReluEx = SpecialActivation.leakyReluFn (-0.1) := by
  ext x; rw [leakyReluEx, SpecialActivation.leakyReluFn_def]
  split_ifs <;> first | rfl | linarith

/-- Every leaky ReLU activation `SpecialActivation.leakyReluFn α` belongs to `ae-C^1(ℝ)`. -/
theorem isAeC1RealOn_leakyRelu (α : ℝ) :
    IsAeC1RealOn Set.univ (SpecialActivation.leakyReluFn α) := by
  refine ⟨{(0 : ℝ)}, subset_univ _, ?_, Real.volume_singleton,
    (SpecialActivation.lipschitzWith_leakyReluFn α).continuous.continuousOn, ?_⟩
  · rw [← compl_eq_univ_sdiff]; exact isClosed_singleton.isOpen_compl
  · rw [← compl_eq_univ_sdiff]; intro x hx
    rcases lt_or_gt_of_ne (by simpa using hx) with hn | hp
    · exact ((contDiffAt_const.mul contDiffAt_id).contDiffWithinAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hn)) fun y hy ↦
          SpecialActivation.leakyReluFn_of_neg α hy) (SpecialActivation.leakyReluFn_of_neg α hn)
    · exact (contDiffAt_id.contDiffWithinAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hp)) fun y hy ↦
          SpecialActivation.leakyReluFn_of_nonneg α hy.le)
        (SpecialActivation.leakyReluFn_of_nonneg α hp.le)

/-- Linear functional `A(x) = x_0 + x_1 + x_2` on `ℝ^3` for `example:leaky_pullback`. -/
def leakyExLinear : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ where
  toFun x := x 0 + x 1 + x 2
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

@[simp]
lemma leakyExLinear_apply (x : EuclideanSpace ℝ (Fin 3)) : leakyExLinear x = x 0 + x 1 + x 2 := rfl

/-- Open positive halfspace `{x ∈ ℝ^3 | A x > 0}` for `leakyExLinear`. -/
def leakyExPosRegion : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 < leakyExLinear x}
/-- Open negative halfspace `{x ∈ ℝ^3 | A x < 0}` for `leakyExLinear`. -/
def leakyExNegRegion : Set (EuclideanSpace ℝ (Fin 3)) := {x | leakyExLinear x < 0}

lemma mem_leakyExPosRegion_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ leakyExPosRegion ↔ 0 < leakyExLinear x := Iff.rfl

lemma mem_leakyExNegRegion_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ leakyExNegRegion ↔ leakyExLinear x < 0 := Iff.rfl

lemma isOpen_leakyExPosRegion : IsOpen leakyExPosRegion :=
  isOpen_lt continuous_const leakyExLinear.toContinuousLinearMap.continuous

lemma isOpen_leakyExNegRegion : IsOpen leakyExNegRegion :=
  isOpen_lt leakyExLinear.toContinuousLinearMap.continuous continuous_const

lemma contDiffOn_leakyExPos :
    ContDiffOn ℝ (⊤ + 1) (leakyReluEx ∘ leakyExLinear) leakyExPosRegion :=
  (leakyExLinear.toContinuousLinearMap.contDiff.contDiffOn).congr fun _ hx ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hx.le)

lemma contDiffOn_leakyExNeg :
    ContDiffOn ℝ (⊤ + 1) (leakyReluEx ∘ leakyExLinear) leakyExNegRegion :=
  (contDiff_const.mul leakyExLinear.toContinuousLinearMap.contDiff).contDiffOn.congr fun _ hx ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Open positive halfspace `{x ∈ ℝ^3 | A x > 0}` as an `Opens` subset. -/
def leakyExPosOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨leakyExPosRegion, isOpen_leakyExPosRegion⟩

/-- Open negative halfspace `{x ∈ ℝ^3 | A x < 0}` as an `Opens` subset. -/
def leakyExNegOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨leakyExNegRegion, isOpen_leakyExNegRegion⟩

/-- Pullback metric of `leakyReluEx ∘ leakyExLinear` on `{A x > 0}`. -/
def leakyExPullbackPos :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ⊤ leakyExPosOpens :=
  pullbackFromAmbient leakyExPosOpens (leakyReluEx ∘ leakyExLinear)
    (show ContDiffOn ℝ (⊤ + 1) (leakyReluEx ∘ leakyExLinear) leakyExPosOpens from
      contDiffOn_leakyExPos) (ofEuclidean ℝ ⊤)

/-- Pullback metric of `leakyReluEx ∘ leakyExLinear` on `{A x < 0}`. -/
def leakyExPullbackNeg :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ⊤ leakyExNegOpens :=
  pullbackFromAmbient leakyExNegOpens (leakyReluEx ∘ leakyExLinear)
    (show ContDiffOn ℝ (⊤ + 1) (leakyReluEx ∘ leakyExLinear) leakyExNegOpens from
      contDiffOn_leakyExNeg) (ofEuclidean ℝ ⊤)

/-- On `{A x > 0}`, the pullback matrix is all-ones with 2D kernel `Ker(leakyExLinear)`. -/
theorem leakyExPullbackPos_toMatrix {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ leakyExPosRegion) :
    toMatrix leakyExPullbackPos ⟨x, hx⟩ = Matrix.of (fun _ _ ↦ (1 : ℝ)) ∧
      Submodule.map (tangentToAmbient (⟨x, hx⟩ : leakyExPosOpens)).toLinearMap
          (leakyExPullbackPos.nullSubspace ⟨x, hx⟩) = LinearMap.ker leakyExLinear := by
  let p : leakyExPosOpens := ⟨x, hx⟩
  change toMatrix leakyExPullbackPos p = _ ∧
    Submodule.map (tangentToAmbient p).toLinearMap (leakyExPullbackPos.nullSubspace p) = _
  have hnhds : (leakyReluEx ∘ leakyExLinear) =ᶠ[𝓝 x] leakyExLinear :=
    Filter.eventually_of_mem (isOpen_leakyExPosRegion.mem_nhds hx) fun _ hy ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hy.le)
  have hfd : fderiv ℝ (leakyReluEx ∘ leakyExLinear) x = leakyExLinear.toContinuousLinearMap := by
    rw [hnhds.fderiv_eq]; exact leakyExLinear.toContinuousLinearMap.fderiv
  refine ⟨?_, ?_⟩
  · ext i j
    rw [leakyExPullbackPos, toMatrix_apply, pullbackFromAmbient_ofEuclidean_form,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    change inner ℝ (fderiv ℝ (leakyReluEx ∘ leakyExLinear) x _)
        (fderiv ℝ (leakyReluEx ∘ leakyExLinear) x _) = _
    rw [hfd]; simp only [LinearMap.coe_toContinuousLinearMap', RCLike.inner_apply, conj_trivial,
      Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [leakyExLinear]
  · rw [leakyExPullbackPos, nullSubspace_pullbackFromAmbient_eq_ker_fderiv leakyExPosOpens
      (leakyReluEx ∘ leakyExLinear) _ (ofEuclidean ℝ ⊤) (isPosDef_ofEuclidean ⊤) p]
    change (fderiv ℝ (leakyReluEx ∘ leakyExLinear) x).ker = LinearMap.ker leakyExLinear
    rw [hfd]; ext v; simp

/-- On `{A x < 0}`, the pullback matrix is constant `0.01` with identical 2D kernel. -/
theorem leakyExPullbackNeg_toMatrix {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ leakyExNegRegion) :
    toMatrix leakyExPullbackNeg ⟨x, hx⟩ = Matrix.of (fun _ _ ↦ (0.01 : ℝ)) ∧
      Submodule.map (tangentToAmbient (⟨x, hx⟩ : leakyExNegOpens)).toLinearMap
          (leakyExPullbackNeg.nullSubspace ⟨x, hx⟩) = LinearMap.ker leakyExLinear := by
  let p : leakyExNegOpens := ⟨x, hx⟩
  change toMatrix leakyExPullbackNeg p = _ ∧
    Submodule.map (tangentToAmbient p).toLinearMap (leakyExPullbackNeg.nullSubspace p) = _
  have hnhds : (leakyReluEx ∘ leakyExLinear) =ᶠ[𝓝 x] (fun y ↦ (-0.1 : ℝ) * leakyExLinear y) :=
    Filter.eventually_of_mem (isOpen_leakyExNegRegion.mem_nhds hx) fun _ hy ↦
      ite_eq_left_iff.mpr fun h ↦ absurd hy h
  have hfd : fderiv ℝ (leakyReluEx ∘ leakyExLinear) x =
      (-0.1 : ℝ) • leakyExLinear.toContinuousLinearMap := by
    rw [hnhds.fderiv_eq]
    exact (leakyExLinear.toContinuousLinearMap.hasFDerivAt.const_mul (-0.1 : ℝ)).fderiv
  refine ⟨?_, ?_⟩
  · ext i j
    rw [leakyExPullbackNeg, toMatrix_apply, pullbackFromAmbient_ofEuclidean_form,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    change inner ℝ (fderiv ℝ (leakyReluEx ∘ leakyExLinear) x _)
        (fderiv ℝ (leakyReluEx ∘ leakyExLinear) x _) = _
    rw [hfd]; simp only [neg_smul, neg_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
      smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_neg, neg_mul, neg_neg, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [leakyExLinear] <;> norm_num
  · rw [leakyExPullbackNeg, nullSubspace_pullbackFromAmbient_eq_ker_fderiv leakyExNegOpens
      (leakyReluEx ∘ leakyExLinear) _ (ofEuclidean ℝ ⊤) (isPosDef_ofEuclidean ⊤) p]
    change (fderiv ℝ (leakyReluEx ∘ leakyExLinear) x).ker = LinearMap.ker leakyExLinear
    rw [hfd]; ext v; change (-0.1 : ℝ) * leakyExLinear v = 0 ↔ leakyExLinear v = 0; simp; norm_num

end AdmissibleNullCurves

end

end Papers.arxiv_2404_06104
