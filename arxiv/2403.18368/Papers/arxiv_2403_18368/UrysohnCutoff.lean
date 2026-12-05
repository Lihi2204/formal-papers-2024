module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann, "The
   Mercer-Young Theorem for Matrix-Valued Kernels on Separable Metric Spaces", arXiv:2403.18368,
   https://arxiv.org/abs/2403.18368, DOI: https://doi.org/10.1007/s11117-025-01123-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18368.MatrixKernels

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.UrysohnsLemma

/-!
# Urysohn Cutoff Construction and Integral-to-Discrete Positivity (`(ii) ⇒ (i)`)

This module proves the `(ii) ⇒ (i)` direction of the matrix-valued Mercer–Young theorem on
separable metric spaces: any continuous bounded matrix-valued kernel that is integrally positive
definite with respect to continuous `L¹` functions against a locally finite full-support Borel
measure is positive definite.

## Main declarations

* **Distinct-point reduction**: `Papers.arxiv_2403_18368.exists_injective_quadForm_eq`.
* **Urysohn metric-ball cutoff**: `Papers.arxiv_2403_18368.urysohnBallCutoff`,
  `Papers.arxiv_2403_18368.urysohnBallCutoff_mem_Icc`,
  `Papers.arxiv_2403_18368.urysohnBallCutoff_nonneg`,
  `Papers.arxiv_2403_18368.urysohnBallCutoff_le_one`,
  `Papers.arxiv_2403_18368.urysohnBallCutoff_eq_one_of_mem_closedBall`,
  `Papers.arxiv_2403_18368.urysohnBallCutoff_eq_zero_of_notMem_ball`,
  `Papers.arxiv_2403_18368.urysohnBallCutoff_eq_zero_of_notMem_closedBall`.
* **Closed-ball measure positivity and right-continuity**:
  `Papers.arxiv_2403_18368.measureReal_closedBall_pos_of_support_eq_univ`,
  `Papers.arxiv_2403_18368.tendsto_measureReal_closedBall_nhdsWithin`,
  `Papers.arxiv_2403_18368.tendsto_measureReal_prod_diff_closedBall_nhdsWithin`.
* **Cutoff vector and integral estimates**: `Papers.arxiv_2403_18368.urysohnCutoffVec`,
  `Papers.arxiv_2403_18368.urysohnCutoffVec_def`,
  `Papers.arxiv_2403_18368.urysohnCutoffVec_apply`,
  `Papers.arxiv_2403_18368.urysohnCutoffVec_eq_zero_of_notMem_closedBall`,
  `Papers.arxiv_2403_18368.urysohnCutoffVec_eq_of_mem_closedBall`,
  `Papers.arxiv_2403_18368.urysohnCutoffVec_eq_of_mem_inner_closedBall`,
  `Papers.arxiv_2403_18368.integrable_urysohnCutoffVec`,
  `Papers.arxiv_2403_18368.quadForm_urysohnCutoffVec_eq_on_closedBall_prod`,
  `Papers.arxiv_2403_18368.abs_quadForm_urysohnCutoffVec_le_on_closedBall_prod`,
  `Papers.arxiv_2403_18368.quadForm_urysohnCutoffVec_eq_zero_of_notMem_closedBall_prod`,
  `Papers.arxiv_2403_18368.integral_integral_quadForm_urysohnCutoffVec`,
  `Papers.arxiv_2403_18368.abs_sum_integral_sdiff_quadForm_urysohnCutoffVec_le`.
* **Main implication `(ii) ⇒ (i)`**:
  `Papers.arxiv_2403_18368.isPosDefRealMatrixKernel_of_isIntegrallyPosDefContinuous`.

## Source correspondence

Anchored to `mercer-young.tex` (E. Neuman and S. Tuschmann,
*The Mercer-Young Theorem for Matrix-Valued Kernels on Separable Metric Spaces*,
`arXiv:2403.18368`):

* `(2.2)` — disjoint metric balls chosen around distinct sample points in
  `Papers.arxiv_2403_18368.isPosDefRealMatrixKernel_of_isIntegrallyPosDefContinuous`.
* `(2.3)` — local finiteness of closed balls around the sample points in
  `Papers.arxiv_2403_18368.isPosDefRealMatrixKernel_of_isIntegrallyPosDefContinuous`.
* `(2.4)` — `Papers.arxiv_2403_18368.urysohnBallCutoff` and its `[0, 1]`-valued
  boundary lemmas.
* `(2.5)` — the product boxes `Q_{ij}`, `q_{ij}`, and annuli `r_{ij}` formed
  from `Metric.closedBall`, together with
  `Papers.arxiv_2403_18368.tendsto_measureReal_prod_diff_closedBall_nhdsWithin`.
* `(2.6)` — `Papers.arxiv_2403_18368.urysohnCutoffVec` and
  `Papers.arxiv_2403_18368.integrable_urysohnCutoffVec`.
* `(2.7)` —
  `Papers.arxiv_2403_18368.quadForm_urysohnCutoffVec_eq_on_closedBall_prod`,
  `Papers.arxiv_2403_18368.abs_quadForm_urysohnCutoffVec_le_on_closedBall_prod`, and
  `Papers.arxiv_2403_18368.quadForm_urysohnCutoffVec_eq_zero_of_notMem_closedBall_prod`.
* `(2.8)` —
  `Papers.arxiv_2403_18368.integral_integral_quadForm_urysohnCutoffVec`.
* `(2.9)` — `Papers.arxiv_2403_18368.abs_sum_integral_sdiff_quadForm_urysohnCutoffVec_le`.
* `(2.10)`, `(2.11)`, `(2.12)`, and `(2.13)` — contradiction argument in
  `Papers.arxiv_2403_18368.isPosDefRealMatrixKernel_of_isIntegrallyPosDefContinuous`.

Note: Choosing `\delta + \varepsilon < r₀` inside disjoint open `r₀`-balls ensures pairwise
disjointness of the closed balls `\overline{B_{\delta+\varepsilon}(x_i)}` used in
`(2.7)` and `(2.8)`; `Papers.arxiv_2403_18368.exists_injective_quadForm_eq` handles point
coalescing in general by fiberwise summation.
-/

public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric Set TopologicalSpace
open scoped Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2403_18368

/-! ### Distinct-point reduction for finite quadratic sums -/

section DistinctPoints

/-- Reduction of a finite quadratic sum for a matrix-valued kernel to an injective tuple of
sample points by summing coefficients over identical points. -/
theorem exists_injective_quadForm_eq {X : Type*} {N n : ℕ}
    (K : X × X → Matrix (Fin N) (Fin N) ℝ) (x : Fin n → X) (c : Fin n → Fin N → ℝ) :
    ∃ (m : ℕ) (x' : Fin m → X) (c' : Fin m → Fin N → ℝ),
      Function.Injective x' ∧
        ∑ i : Fin n, ∑ j : Fin n, c i ⬝ᵥ (K (x i, x j) *ᵥ c j) =
          ∑ i : Fin m, ∑ j : Fin m, c' i ⬝ᵥ (K (x' i, x' j) *ᵥ c' j) := by
  classical
  let s : Finset X := Finset.univ.image x
  let m : ℕ := Fintype.card s
  let e : s ≃ Fin m := Fintype.equivFin s
  let x' : Fin m → X := fun k ↦ (e.symm k).1
  have hx'_inj : Function.Injective x' := fun k l h ↦
    e.symm.injective (Subtype.ext h)
  let φ : Fin n → Fin m := fun i ↦ e ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  have hφ_eq (i : Fin n) : x' (φ i) = x i := by
    simp [x', φ]
  let c' : Fin m → Fin N → ℝ := fun k ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ φ i = k), c i
  refine ⟨m, x', c', hx'_inj, ?_⟩
  have hterm (k l : Fin m) :
      c' k ⬝ᵥ (K (x' k, x' l) *ᵥ c' l) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ φ i = k),
          ∑ j ∈ Finset.univ.filter (fun j ↦ φ j = l),
            c i ⬝ᵥ (K (x i, x j) *ᵥ c j) := by
    dsimp [c']
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Matrix.mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hik : φ i = k := (Finset.mem_filter.mp hi).2
    have hjl : φ j = l := (Finset.mem_filter.mp hj).2
    rw [← hik, ← hjl, hφ_eq i, hφ_eq j]
  symm
  calc
    ∑ k : Fin m, ∑ l : Fin m, c' k ⬝ᵥ (K (x' k, x' l) *ᵥ c' l)
        = ∑ k : Fin m, ∑ l : Fin m,
            ∑ i ∈ Finset.univ.filter (fun i ↦ φ i = k),
              ∑ j ∈ Finset.univ.filter (fun j ↦ φ j = l),
                c i ⬝ᵥ (K (x i, x j) *ᵥ c j) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ hterm k l
    _ = ∑ k : Fin m, ∑ i ∈ Finset.univ.filter (fun i ↦ φ i = k),
          ∑ l : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ φ j = l),
            c i ⬝ᵥ (K (x i, x j) *ᵥ c j) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = ∑ k : Fin m, ∑ i ∈ Finset.univ.filter (fun i ↦ φ i = k),
          ∑ j : Fin n, c i ⬝ᵥ (K (x i, x j) *ᵥ c j) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          exact Finset.sum_fiberwise Finset.univ φ (fun j ↦ c i ⬝ᵥ (K (x i, x j) *ᵥ c j))
    _ = ∑ i : Fin n, ∑ j : Fin n, c i ⬝ᵥ (K (x i, x j) *ᵥ c j) := by
          exact Finset.sum_fiberwise Finset.univ φ
            (fun i ↦ ∑ j : Fin n, c i ⬝ᵥ (K (x i, x j) *ᵥ c j))

end DistinctPoints

/-! ### Urysohn metric-ball cutoff functions -/

section UrysohnCutoff

private theorem exists_urysohnBallCutoff {X : Type*} [MetricSpace X] (x₀ : X) (δ ε : ℝ)
    (hε : 0 < ε) :
    ∃ f : C(X, ℝ),
      EqOn f 0 (Metric.ball x₀ (δ + ε))ᶜ ∧
        EqOn f 1 (Metric.closedBall x₀ δ) ∧
          ∀ y : X, f y ∈ Set.Icc (0 : ℝ) 1 := by
  have hs : IsClosed (Metric.ball x₀ (δ + ε))ᶜ := Metric.isOpen_ball.isClosed_compl
  have ht : IsClosed (Metric.closedBall x₀ δ) := Metric.isClosed_closedBall
  have hd : Disjoint (Metric.ball x₀ (δ + ε))ᶜ (Metric.closedBall x₀ δ) :=
    Set.disjoint_compl_left_iff_subset.mpr
      (Metric.closedBall_subset_ball (lt_add_of_pos_right δ hε))
  exact exists_continuous_zero_one_of_isClosed hs ht hd

/-- Continuous `[0, 1]`-valued Urysohn cutoff function equal to `1` on `Metric.closedBall x₀ δ`
and `0` outside `Metric.ball x₀ (δ + ε)`. -/
def urysohnBallCutoff {X : Type*} [MetricSpace X] (x₀ : X) (δ ε : ℝ) (hε : 0 < ε) : C(X, ℝ) :=
  (exists_urysohnBallCutoff x₀ δ ε hε).choose

/-- Values of `MeasureTheory.urysohnBallCutoff` lie in `[0, 1]`. -/
theorem urysohnBallCutoff_mem_Icc {X : Type*} [MetricSpace X] (x₀ : X) (δ ε : ℝ) (hε : 0 < ε)
    (y : X) : urysohnBallCutoff x₀ δ ε hε y ∈ Set.Icc (0 : ℝ) 1 :=
  (exists_urysohnBallCutoff x₀ δ ε hε).choose_spec.2.2 y

/-- `MeasureTheory.urysohnBallCutoff` is everywhere nonnegative. -/
theorem urysohnBallCutoff_nonneg {X : Type*} [MetricSpace X] (x₀ : X) (δ ε : ℝ) (hε : 0 < ε)
    (y : X) : 0 ≤ urysohnBallCutoff x₀ δ ε hε y :=
  (urysohnBallCutoff_mem_Icc x₀ δ ε hε y).1

/-- `MeasureTheory.urysohnBallCutoff` is everywhere bounded above by `1`. -/
theorem urysohnBallCutoff_le_one {X : Type*} [MetricSpace X] (x₀ : X) (δ ε : ℝ) (hε : 0 < ε)
    (y : X) : urysohnBallCutoff x₀ δ ε hε y ≤ 1 :=
  (urysohnBallCutoff_mem_Icc x₀ δ ε hε y).2

/-- `MeasureTheory.urysohnBallCutoff` equals `1` on `Metric.closedBall x₀ δ`. -/
theorem urysohnBallCutoff_eq_one_of_mem_closedBall {X : Type*} [MetricSpace X] (x₀ : X) (δ ε : ℝ)
    (hε : 0 < ε) {y : X} (hy : y ∈ Metric.closedBall x₀ δ) :
    urysohnBallCutoff x₀ δ ε hε y = 1 :=
  (exists_urysohnBallCutoff x₀ δ ε hε).choose_spec.2.1 hy

/-- `MeasureTheory.urysohnBallCutoff` equals `0` outside `Metric.ball x₀ (δ + ε)`. -/
theorem urysohnBallCutoff_eq_zero_of_notMem_ball {X : Type*} [MetricSpace X] (x₀ : X) (δ ε : ℝ)
    (hε : 0 < ε) {y : X} (hy : y ∉ Metric.ball x₀ (δ + ε)) :
    urysohnBallCutoff x₀ δ ε hε y = 0 :=
  (exists_urysohnBallCutoff x₀ δ ε hε).choose_spec.1 hy

/-- `MeasureTheory.urysohnBallCutoff` equals `0` outside `Metric.closedBall x₀ (δ + ε)`. -/
theorem urysohnBallCutoff_eq_zero_of_notMem_closedBall {X : Type*} [MetricSpace X] (x₀ : X)
    (δ ε : ℝ) (hε : 0 < ε) {y : X} (hy : y ∉ Metric.closedBall x₀ (δ + ε)) :
    urysohnBallCutoff x₀ δ ε hε y = 0 :=
  urysohnBallCutoff_eq_zero_of_notMem_ball x₀ δ ε hε
    (fun hball ↦ hy (Metric.ball_subset_closedBall hball))

end UrysohnCutoff

/-! ### Closed-ball measure positivity and right-continuity -/

section BallMeasureContinuity

/-- When `μ` has full support, any closed ball of positive radius and finite measure has
strictly positive real measure. -/
theorem measureReal_closedBall_pos_of_support_eq_univ {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ_supp : μ.support = Set.univ) (x₀ : X) {δ : ℝ}
    (hδ : 0 < δ) (hfin : μ (Metric.closedBall x₀ δ) < ⊤) :
    0 < μ.real (Metric.closedBall x₀ δ) := by
  have hopen : μ.IsOpenPosMeasure := isOpenPosMeasure_iff_support_eq_univ.mpr hμ_supp
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos μ x₀ hδ).ne' hfin.ne

/-- Right-continuity of the real measure of closed balls `ε ↦ μ.real (Metric.closedBall x₀ (δ + ε))`
as `ε → 0⁺`, assuming `μ (Metric.closedBall x₀ (δ + r₀)) < ⊤` for some `r₀ > 0`. -/
theorem tendsto_measureReal_closedBall_nhdsWithin {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} (x₀ : X) (δ : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hfin : μ (Metric.closedBall x₀ (δ + r₀)) < ⊤) :
    Tendsto (fun ε ↦ μ.real (Metric.closedBall x₀ (δ + ε))) (𝓝[Set.Ioi 0] 0)
      (𝓝 (μ.real (Metric.closedBall x₀ δ))) := by
  have hmeas : ∀ r > (0 : ℝ), NullMeasurableSet (Metric.closedBall x₀ (δ + r)) μ :=
    fun r _ ↦ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
  have hmono : ∀ i j : ℝ, 0 < i → i ≤ j →
      Metric.closedBall x₀ (δ + i) ⊆ Metric.closedBall x₀ (δ + j) :=
    fun _ _ _ hij ↦ Metric.closedBall_subset_closedBall (by gcongr)
  have hbiInter :
      (⋂ r > (0 : ℝ), Metric.closedBall x₀ (δ + r)) = Metric.closedBall x₀ δ := by
    ext y
    simp only [Set.mem_iInter, Metric.mem_closedBall]
    rw [le_iff_forall_pos_lt_add]
    constructor
    · intro hy ε hε
      exact (hy (ε / 2) (half_pos hε)).trans_lt (by linarith)
    · intro hy ε hε
      exact (hy ε hε).le
  have htend :
      Tendsto (fun ε ↦ μ (Metric.closedBall x₀ (δ + ε))) (𝓝[Set.Ioi 0] 0)
        (𝓝 (μ (Metric.closedBall x₀ δ))) := by
    have h := tendsto_measure_biInter_gt (μ := μ) hmeas hmono ⟨r₀, hr₀, hfin.ne⟩
    rwa [hbiInter] at h
  have hδ_ne_top : μ (Metric.closedBall x₀ δ) ≠ ⊤ :=
    (measure_mono (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right hr₀.le))).trans_lt
      hfin |>.ne
  exact (ENNReal.tendsto_toReal hδ_ne_top).comp htend

/-- As `ε → 0⁺`, the product measure of the closed-ball annulus
`closedBall xᵢ (δ + ε) ×ˢ closedBall xⱼ (δ + ε) \ (closedBall xᵢ δ ×ˢ closedBall xⱼ δ)`
converges to `0`. -/
theorem tendsto_measureReal_prod_diff_closedBall_nhdsWithin {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [SFinite μ]
    (xᵢ xⱼ : X) (δ : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hfinᵢ : μ (Metric.closedBall xᵢ (δ + r₀)) < ⊤)
    (hfinⱼ : μ (Metric.closedBall xⱼ (δ + r₀)) < ⊤) :
    Tendsto
      (fun ε ↦ (μ.prod μ).real
        ((Metric.closedBall xᵢ (δ + ε) ×ˢ Metric.closedBall xⱼ (δ + ε)) \
          (Metric.closedBall xᵢ δ ×ˢ Metric.closedBall xⱼ δ)))
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  have hi := tendsto_measureReal_closedBall_nhdsWithin (μ := μ) xᵢ δ hr₀ hfinᵢ
  have hj := tendsto_measureReal_closedBall_nhdsWithin (μ := μ) xⱼ δ hr₀ hfinⱼ
  have hprod :
      Tendsto
        (fun ε ↦ μ.real (Metric.closedBall xᵢ (δ + ε)) * μ.real (Metric.closedBall xⱼ (δ + ε)) -
          μ.real (Metric.closedBall xᵢ δ) * μ.real (Metric.closedBall xⱼ δ))
        (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa only [sub_self] using (hi.mul hj).sub
      (tendsto_const_nhds
        (x := μ.real (Metric.closedBall xᵢ δ) * μ.real (Metric.closedBall xⱼ δ)))
  refine hprod.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) r₀ ∈ 𝓝[Set.Ioi 0] 0 :=
    inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hr₀)
  filter_upwards [hmem] with ε hε
  have hq_sub :
      Metric.closedBall xᵢ δ ×ˢ Metric.closedBall xⱼ δ ⊆
        Metric.closedBall xᵢ (δ + ε) ×ˢ Metric.closedBall xⱼ (δ + ε) :=
    Set.prod_mono
      (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right hε.1.le))
      (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right hε.1.le))
  have hq_meas : MeasurableSet (Metric.closedBall xᵢ δ ×ˢ Metric.closedBall xⱼ δ) :=
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have hQ_ne_top :
      (μ.prod μ) (Metric.closedBall xᵢ (δ + ε) ×ˢ Metric.closedBall xⱼ (δ + ε)) ≠ ⊤ := by
    rw [Measure.prod_prod]
    have h1 : μ (Metric.closedBall xᵢ (δ + ε)) < ⊤ :=
      (measure_mono (Metric.closedBall_subset_closedBall (by linarith [hε.2]))).trans_lt hfinᵢ
    have h2 : μ (Metric.closedBall xⱼ (δ + ε)) < ⊤ :=
      (measure_mono (Metric.closedBall_subset_closedBall (by linarith [hε.2]))).trans_lt hfinⱼ
    exact (ENNReal.mul_lt_top h1 h2).ne
  rw [measureReal_sdiff hq_sub hq_meas hQ_ne_top, measureReal_prod_prod, measureReal_prod_prod]

end BallMeasureContinuity

/-! ### Continuous integrable cutoff vector and integral decomposition -/

section CutoffVector

/-- The continuous test vector `f_{δ,ε} : C(X, Fin N → ℝ)` constructed from the Urysohn cutoff
functions around `x₀, ..., x_{m-1}` weighted by `(μ.real (closedBall (x i) δ))⁻¹ • c i`. -/
@[expose] def urysohnCutoffVec {X : Type*} [MetricSpace X] [MeasurableSpace X] {N m : ℕ}
    (μ : Measure X) (x : Fin m → X) (c : Fin m → Fin N → ℝ) (δ ε : ℝ) (hε : 0 < ε) :
    C(X, Fin N → ℝ) where
  toFun z := ∑ i : Fin m,
    (μ.real (Metric.closedBall (x i) δ))⁻¹ • (urysohnBallCutoff (x i) δ ε hε z • c i)
  continuous_toFun := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    fun_prop

/-- Definitional identity for `MeasureTheory.urysohnCutoffVec`. -/
theorem urysohnCutoffVec_def {X : Type*} [MetricSpace X] [MeasurableSpace X] {N m : ℕ}
    (μ : Measure X) (x : Fin m → X) (c : Fin m → Fin N → ℝ) (δ ε : ℝ) (hε : 0 < ε) :
    ⇑(urysohnCutoffVec μ x c δ ε hε) = fun z ↦ ∑ i : Fin m,
      (μ.real (Metric.closedBall (x i) δ))⁻¹ • (urysohnBallCutoff (x i) δ ε hε z • c i) := by
  rfl

@[simp, grind =]
theorem urysohnCutoffVec_apply {X : Type*} [MetricSpace X] [MeasurableSpace X] {N m : ℕ}
    (μ : Measure X) (x : Fin m → X) (c : Fin m → Fin N → ℝ) (δ ε : ℝ) (hε : 0 < ε) (z : X) :
    urysohnCutoffVec μ x c δ ε hε z = ∑ i : Fin m,
      (μ.real (Metric.closedBall (x i) δ))⁻¹ • (urysohnBallCutoff (x i) δ ε hε z • c i) := by
  rfl

/-- Outside all closed balls `Metric.closedBall (x i) (δ + ε)`, `urysohnCutoffVec` vanishes. -/
theorem urysohnCutoffVec_eq_zero_of_notMem_closedBall {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {N m : ℕ} (μ : Measure X) (x : Fin m → X) (c : Fin m → Fin N → ℝ)
    {δ ε : ℝ} (hε : 0 < ε) {z : X} (hz : ∀ i : Fin m, z ∉ Metric.closedBall (x i) (δ + ε)) :
    urysohnCutoffVec μ x c δ ε hε z = 0 := by
  simp only [urysohnCutoffVec_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [urysohnBallCutoff_eq_zero_of_notMem_closedBall (x i) δ ε hε (hz i), zero_smul, smul_zero]

/-- On `Metric.closedBall (x i) (δ + ε)` when the closed balls are pairwise disjoint,
`urysohnCutoffVec` reduces to the single `i`-th summand. -/
theorem urysohnCutoffVec_eq_of_mem_closedBall {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {N m : ℕ} (μ : Measure X) {x : Fin m → X} (c : Fin m → Fin N → ℝ) {δ ε : ℝ} (hε : 0 < ε)
    (hdisj : Pairwise (Disjoint on fun k : Fin m ↦ Metric.closedBall (x k) (δ + ε)))
    {i : Fin m} {z : X} (hz : z ∈ Metric.closedBall (x i) (δ + ε)) :
    urysohnCutoffVec μ x c δ ε hε z =
      (μ.real (Metric.closedBall (x i) δ))⁻¹ • (urysohnBallCutoff (x i) δ ε hε z • c i) := by
  simp only [urysohnCutoffVec_apply]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hki ↦ ?_
  have hnot : z ∉ Metric.closedBall (x k) (δ + ε) :=
    Set.disjoint_left.mp (hdisj hki.symm) hz
  rw [urysohnBallCutoff_eq_zero_of_notMem_closedBall (x k) δ ε hε hnot, zero_smul, smul_zero]

/-- On the inner closed ball `Metric.closedBall (x i) δ`, when the `(δ + ε)`-closed balls are
pairwise disjoint, `urysohnCutoffVec` equals `(μ.real (Metric.closedBall (x i) δ))⁻¹ • c i`. -/
theorem urysohnCutoffVec_eq_of_mem_inner_closedBall {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {N m : ℕ} (μ : Measure X) {x : Fin m → X} (c : Fin m → Fin N → ℝ) {δ ε : ℝ} (hε : 0 < ε)
    (hdisj : Pairwise (Disjoint on fun k : Fin m ↦ Metric.closedBall (x k) (δ + ε)))
    {i : Fin m} {z : X} (hz : z ∈ Metric.closedBall (x i) δ) :
    urysohnCutoffVec μ x c δ ε hε z = (μ.real (Metric.closedBall (x i) δ))⁻¹ • c i := by
  have hz_outer : z ∈ Metric.closedBall (x i) (δ + ε) :=
    Metric.closedBall_subset_closedBall (le_add_of_nonneg_right hε.le) hz
  rw [urysohnCutoffVec_eq_of_mem_closedBall μ c hε hdisj hz_outer,
    urysohnBallCutoff_eq_one_of_mem_closedBall (x i) δ ε hε hz, one_smul]

/-- The constructed continuous vector `urysohnCutoffVec` is `μ`-integrable whenever each closed
ball `Metric.closedBall (x i) (δ + ε)` has finite measure. -/
theorem integrable_urysohnCutoffVec {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {N m : ℕ} {μ : Measure X} {x : Fin m → X}
    (c : Fin m → Fin N → ℝ) {δ ε : ℝ} (hε : 0 < ε)
    (hfin : ∀ i : Fin m, μ (Metric.closedBall (x i) (δ + ε)) < ⊤) :
    Integrable (urysohnCutoffVec μ x c δ ε hε) μ := by
  let S : Set X := ⋃ i : Fin m, Metric.closedBall (x i) (δ + ε)
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iUnion fun _ ↦ Metric.isClosed_closedBall.measurableSet
  have hS_lt_top : μ S < ⊤ := by
    calc
      μ S ≤ ∑' i : Fin m, μ (Metric.closedBall (x i) (δ + ε)) := measure_iUnion_le _
      _ = ∑ i : Fin m, μ (Metric.closedBall (x i) (δ + ε)) := tsum_fintype _
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun i _ ↦ hfin i
  let B : ℝ := ∑ i : Fin m, (μ.real (Metric.closedBall (x i) δ))⁻¹ * ‖c i‖
  have hbound (z : X) : ‖urysohnCutoffVec μ x c δ ε hε z‖ ≤ B := by
    rw [urysohnCutoffVec_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg),
      Real.norm_of_nonneg (urysohnBallCutoff_nonneg (x i) δ ε hε z)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
    exact mul_le_of_le_one_left (norm_nonneg _) (urysohnBallCutoff_le_one (x i) δ ε hε z)
  have hint_on : IntegrableOn (urysohnCutoffVec μ x c δ ε hε) S μ :=
    IntegrableOn.of_bound hS_lt_top
      (urysohnCutoffVec μ x c δ ε hε).continuous.aestronglyMeasurable.restrict
      B (Eventually.of_forall fun z ↦ hbound z)
  have hind : S.indicator (urysohnCutoffVec μ x c δ ε hε) = urysohnCutoffVec μ x c δ ε hε := by
    ext1 z
    by_cases hz : z ∈ S
    · simp [hz]
    · simp only [Set.indicator_of_notMem hz, S, Set.mem_iUnion, not_exists] at hz ⊢
      exact (urysohnCutoffVec_eq_zero_of_notMem_closedBall μ x c hε hz).symm
  rw [← hind]
  exact (integrable_indicator_iff hS_meas).mpr hint_on

/-- On the inner product box `q_{ij} = closedBall (x i) δ ×ˢ closedBall (x j) δ`, the quadratic
form of `urysohnCutoffVec` equals `((μ.prod μ).real q_{ij})⁻¹ * (c i ⬝ᵥ (K p *ᵥ c j))`. -/
theorem quadForm_urysohnCutoffVec_eq_on_closedBall_prod {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {N m : ℕ} {μ : Measure X} [SFinite μ]
    (K : X × X → Matrix (Fin N) (Fin N) ℝ) {x : Fin m → X} (c : Fin m → Fin N → ℝ)
    {δ ε : ℝ} (hε : 0 < ε)
    (hdisj : Pairwise (Disjoint on fun k : Fin m ↦ Metric.closedBall (x k) (δ + ε)))
    {i j : Fin m} {p : X × X}
    (hp : p ∈ Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ) :
    urysohnCutoffVec μ x c δ ε hε p.1 ⬝ᵥ
        (K p *ᵥ urysohnCutoffVec μ x c δ ε hε p.2) =
      ((μ.prod μ).real (Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ))⁻¹ *
        (c i ⬝ᵥ (K p *ᵥ c j)) := by
  rw [urysohnCutoffVec_eq_of_mem_inner_closedBall μ c hε hdisj hp.1,
    urysohnCutoffVec_eq_of_mem_inner_closedBall μ c hε hdisj hp.2,
    measureReal_prod_prod, _root_.mul_inv_rev,
    mul_comm (μ.real (Metric.closedBall (x j) δ))⁻¹]
  simp only [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

/-- On the outer product box `Q_{ij} = closedBall (x i) (δ + ε) ×ˢ closedBall (x j) (δ + ε)`,
and hence on the annulus `r_{ij}`, the quadratic form of `urysohnCutoffVec` satisfies the
Frobenius-norm bound. -/
theorem abs_quadForm_urysohnCutoffVec_le_on_closedBall_prod {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {N m : ℕ} {μ : Measure X} [SFinite μ]
    (K : X × X → Matrix (Fin N) (Fin N) ℝ) {x : Fin m → X} (c : Fin m → Fin N → ℝ)
    {δ ε : ℝ} (hε : 0 < ε)
    (hdisj : Pairwise (Disjoint on fun k : Fin m ↦ Metric.closedBall (x k) (δ + ε)))
    {i j : Fin m} {p : X × X}
    (hp : p ∈ Metric.closedBall (x i) (δ + ε) ×ˢ Metric.closedBall (x j) (δ + ε)) :
    |urysohnCutoffVec μ x c δ ε hε p.1 ⬝ᵥ
        (K p *ᵥ urysohnCutoffVec μ x c δ ε hε p.2)| ≤
      ((μ.prod μ).real (Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ))⁻¹ *
        (√(∑ l : Fin N, c i l ^ 2) * ‖K p‖ * √(∑ l : Fin N, c j l ^ 2)) := by
  rw [urysohnCutoffVec_eq_of_mem_closedBall μ c hε hdisj hp.1,
    urysohnCutoffVec_eq_of_mem_closedBall μ c hε hdisj hp.2]
  set α : ℝ := (μ.real (Metric.closedBall (x i) δ))⁻¹ * urysohnBallCutoff (x i) δ ε hε p.1
  set β : ℝ := (μ.real (Metric.closedBall (x j) δ))⁻¹ * urysohnBallCutoff (x j) δ ε hε p.2
  have hα_nonneg : 0 ≤ α :=
    mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (urysohnBallCutoff_nonneg _ _ _ _ _)
  have hβ_nonneg : 0 ≤ β :=
    mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (urysohnBallCutoff_nonneg _ _ _ _ _)
  have hα_le : α ≤ (μ.real (Metric.closedBall (x i) δ))⁻¹ :=
    mul_le_of_le_one_right (inv_nonneg.mpr measureReal_nonneg) (urysohnBallCutoff_le_one _ _ _ _ _)
  have hβ_le : β ≤ (μ.real (Metric.closedBall (x j) δ))⁻¹ :=
    mul_le_of_le_one_right (inv_nonneg.mpr measureReal_nonneg) (urysohnBallCutoff_le_one _ _ _ _ _)
  have hrew :
      ((μ.real (Metric.closedBall (x i) δ))⁻¹ •
          (urysohnBallCutoff (x i) δ ε hε p.1 • c i)) ⬝ᵥ
        (K p *ᵥ
          ((μ.real (Metric.closedBall (x j) δ))⁻¹ •
            (urysohnBallCutoff (x j) δ ε hε p.2 • c j))) =
        (α * β) * (c i ⬝ᵥ (K p *ᵥ c j)) := by
    rw [smul_dotProduct, smul_dotProduct, Matrix.mulVec_smul, Matrix.mulVec_smul,
      dotProduct_smul, dotProduct_smul]
    simp only [α, β, smul_eq_mul]
    ring
  rw [hrew, abs_mul, abs_of_nonneg (mul_nonneg hα_nonneg hβ_nonneg), measureReal_prod_prod,
    _root_.mul_inv_rev, mul_comm (μ.real (Metric.closedBall (x j) δ))⁻¹]
  exact mul_le_mul (mul_le_mul hα_le hβ_le hβ_nonneg (inv_nonneg.mpr measureReal_nonneg))
    (abs_dotProduct_mulVec_le_frobenius (c i) (K p) (c j))
    (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (inv_nonneg.mpr measureReal_nonneg))

/-- Outside `⋃ i, ⋃ j, Metric.closedBall (x i) (δ + ε) ×ˢ Metric.closedBall (x j) (δ + ε)`, the
quadratic form of `urysohnCutoffVec` vanishes identically. -/
theorem quadForm_urysohnCutoffVec_eq_zero_of_notMem_closedBall_prod {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {N m : ℕ} (μ : Measure X)
    (K : X × X → Matrix (Fin N) (Fin N) ℝ) (x : Fin m → X) (c : Fin m → Fin N → ℝ)
    {δ ε : ℝ} (hε : 0 < ε) {p : X × X}
    (hp : p ∉ ⋃ i : Fin m, ⋃ j : Fin m,
      Metric.closedBall (x i) (δ + ε) ×ˢ Metric.closedBall (x j) (δ + ε)) :
    urysohnCutoffVec μ x c δ ε hε p.1 ⬝ᵥ
      (K p *ᵥ urysohnCutoffVec μ x c δ ε hε p.2) = 0 := by
  simp only [Set.mem_iUnion, Set.mem_prod, not_exists, not_and] at hp
  by_cases hp1 : ∃ i : Fin m, p.1 ∈ Metric.closedBall (x i) (δ + ε)
  · obtain ⟨i, hi⟩ := hp1
    have hp2 : ∀ j : Fin m, p.2 ∉ Metric.closedBall (x j) (δ + ε) := fun j hj ↦ hp i j hi hj
    rw [urysohnCutoffVec_eq_zero_of_notMem_closedBall μ x c hε hp2, Matrix.mulVec_zero,
      dotProduct_zero]
  · push Not at hp1
    rw [urysohnCutoffVec_eq_zero_of_notMem_closedBall μ x c hε hp1, zero_dotProduct]

/-- Integral decomposition for the quadratic form of `urysohnCutoffVec` over `q_{ij}` and
`r_{ij} = Q_{ij} \ q_{ij}`. -/
theorem integral_integral_quadForm_urysohnCutoffVec {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {N m : ℕ} {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK_cont : Continuous K)
    (hK_bdd : IsBoundedMatrixKernel K) {x : Fin m → X} (c : Fin m → Fin N → ℝ)
    {δ ε : ℝ} (hε : 0 < ε)
    (hdisj : Pairwise (Disjoint on fun k : Fin m ↦ Metric.closedBall (x k) (δ + ε)))
    (hfin : ∀ i : Fin m, μ (Metric.closedBall (x i) (δ + ε)) < ⊤) :
    (∫ a, ∫ b,
        urysohnCutoffVec μ x c δ ε hε a ⬝ᵥ
          (K (a, b) *ᵥ urysohnCutoffVec μ x c δ ε hε b) ∂μ ∂μ) =
      (∑ i : Fin m, ∑ j : Fin m,
        ((μ.prod μ).real (Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ))⁻¹ *
          ∫ p in Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ,
            c i ⬝ᵥ (K p *ᵥ c j) ∂(μ.prod μ)) +
      (∑ i : Fin m, ∑ j : Fin m,
        ∫ p in (Metric.closedBall (x i) (δ + ε) ×ˢ Metric.closedBall (x j) (δ + ε)) \
            (Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ),
          urysohnCutoffVec μ x c δ ε hε p.1 ⬝ᵥ
            (K p *ᵥ urysohnCutoffVec μ x c δ ε hε p.2) ∂(μ.prod μ)) := by
  have hsf : SigmaFinite μ := sigmaFinite_of_separable_isLocallyFinite μ
  let f := urysohnCutoffVec μ x c δ ε hε
  let g : X × X → ℝ := fun p ↦ f p.1 ⬝ᵥ (K p *ᵥ f p.2)
  have hf_int : Integrable f μ := integrable_urysohnCutoffVec c hε hfin
  have hg_int : Integrable g (μ.prod μ) :=
    integrable_prod_kernel_quadForm hK_cont hK_bdd hf_int
  let Q : Fin m × Fin m → Set (X × X) :=
    fun p ↦ Metric.closedBall (x p.1) (δ + ε) ×ˢ Metric.closedBall (x p.2) (δ + ε)
  let q : Fin m × Fin m → Set (X × X) :=
    fun p ↦ Metric.closedBall (x p.1) δ ×ˢ Metric.closedBall (x p.2) δ
  have hQ_meas (p : Fin m × Fin m) : MeasurableSet (Q p) :=
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have hq_meas (p : Fin m × Fin m) : MeasurableSet (q p) :=
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have hQ_disj : Pairwise (Disjoint on Q) := by
    intro p₁ p₂ hne
    by_cases h1 : p₁.1 = p₂.1
    · have h2 : p₁.2 ≠ p₂.2 := fun h2 ↦ hne (Prod.ext h1 h2)
      exact Set.disjoint_prod.mpr (.inr (hdisj h2))
    · exact Set.disjoint_prod.mpr (.inl (hdisj h1))
  have hcompl_zero : ∀ p : X × X, p ∉ (⋃ idx : Fin m × Fin m, Q idx) → g p = 0 := by
    intro p hp
    refine quadForm_urysohnCutoffVec_eq_zero_of_notMem_closedBall_prod μ K x c hε ?_
    simpa [Q, Set.mem_iUnion] using hp
  have h_eq_iUnion :
      (∫ a, ∫ b, f a ⬝ᵥ (K (a, b) *ᵥ f b) ∂μ ∂μ) =
        ∫ p in ⋃ idx : Fin m × Fin m, Q idx, g p ∂(μ.prod μ) := by
    rw [← integral_prod_kernel_quadForm hK_cont hK_bdd hf_int]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_zero).symm
  have h_sum_Q :
      (∫ p in ⋃ idx : Fin m × Fin m, Q idx, g p ∂(μ.prod μ)) =
        ∑ idx : Fin m × Fin m, ∫ p in Q idx, g p ∂(μ.prod μ) :=
    integral_iUnion_fintype hQ_meas hQ_disj fun idx ↦ hg_int.integrableOn
  have h_split (idx : Fin m × Fin m) :
      (∫ p in Q idx, g p ∂(μ.prod μ)) =
        (((μ.prod μ).real (q idx))⁻¹ *
            ∫ p in q idx, c idx.1 ⬝ᵥ (K p *ᵥ c idx.2) ∂(μ.prod μ)) +
          ∫ p in Q idx \ q idx, g p ∂(μ.prod μ) := by
    have hq_sub : q idx ⊆ Q idx :=
      Set.prod_mono
        (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right hε.le))
        (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right hε.le))
    have hinter : Q idx ∩ q idx = q idx := Set.inter_eq_right.mpr hq_sub
    have hadd :=
      integral_inter_add_sdiff (s := Q idx) (μ := μ.prod μ) (hq_meas idx) hg_int.integrableOn
    rw [hinter] at hadd
    rw [← hadd]
    congr 1
    have hcongr :
        (∫ p in q idx, g p ∂(μ.prod μ)) =
          ∫ p in q idx, ((μ.prod μ).real (q idx))⁻¹ * (c idx.1 ⬝ᵥ (K p *ᵥ c idx.2)) ∂(μ.prod μ) :=
      setIntegral_congr_fun (hq_meas idx) fun p hp ↦
        quadForm_urysohnCutoffVec_eq_on_closedBall_prod K c hε hdisj hp
    rw [hcongr, integral_const_mul]
  rw [h_eq_iUnion, h_sum_Q]
  simp_rw [h_split, Finset.sum_add_distrib, Fintype.sum_prod_type]
  dsimp only [Q, q, f, g]

/-- Frobenius-norm bound on the sum of annulus integrals of `urysohnCutoffVec`. -/
theorem abs_sum_integral_sdiff_quadForm_urysohnCutoffVec_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {N m : ℕ} {μ : Measure X} [SFinite μ]
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} {M : ℝ} (hK_norm : ∀ p : X × X, ‖K p‖ ≤ M)
    {x : Fin m → X} (c : Fin m → Fin N → ℝ) {δ ε : ℝ} (hε : 0 < ε)
    (hdisj : Pairwise (Disjoint on fun k : Fin m ↦ Metric.closedBall (x k) (δ + ε)))
    (hfin : ∀ i : Fin m, μ (Metric.closedBall (x i) (δ + ε)) < ⊤) :
    |∑ i : Fin m, ∑ j : Fin m,
        ∫ p in (Metric.closedBall (x i) (δ + ε) ×ˢ Metric.closedBall (x j) (δ + ε)) \
            (Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ),
          urysohnCutoffVec μ x c δ ε hε p.1 ⬝ᵥ
            (K p *ᵥ urysohnCutoffVec μ x c δ ε hε p.2) ∂(μ.prod μ)| ≤
      ∑ i : Fin m, ∑ j : Fin m,
        ((μ.prod μ).real
          ((Metric.closedBall (x i) (δ + ε) ×ˢ Metric.closedBall (x j) (δ + ε)) \
            (Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ)) /
          (μ.prod μ).real (Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ)) *
          (√(∑ l : Fin N, c i l ^ 2) * M * √(∑ l : Fin N, c j l ^ 2)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  let Q := Metric.closedBall (x i) (δ + ε) ×ˢ Metric.closedBall (x j) (δ + ε)
  let q := Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ
  have hr_lt_top : (μ.prod μ) (Q \ q) < ⊤ := by
    refine (measure_mono Set.sdiff_subset).trans_lt ?_
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (hfin i) (hfin j)
  let B : ℝ :=
    ((μ.prod μ).real q)⁻¹ * (√(∑ l : Fin N, c i l ^ 2) * M * √(∑ l : Fin N, c j l ^ 2))
  have hpoint : ∀ p ∈ Q \ q,
      ‖urysohnCutoffVec μ x c δ ε hε p.1 ⬝ᵥ
          (K p *ᵥ urysohnCutoffVec μ x c δ ε hε p.2)‖ ≤ B := by
    intro p hp
    rw [Real.norm_eq_abs]
    have hle := abs_quadForm_urysohnCutoffVec_le_on_closedBall_prod (μ := μ) K c hε hdisj hp.1
    refine hle.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (hK_norm p) (Real.sqrt_nonneg _)
  have hnorm := norm_setIntegral_le_of_norm_le_const (μ := μ.prod μ) hr_lt_top hpoint
  rw [Real.norm_eq_abs] at hnorm
  refine hnorm.trans_eq ?_
  dsimp [B]
  rw [div_eq_mul_inv]
  ring

end CutoffVector

/-! ### Main `(ii) ⇒ (i)` theorem -/

section MainTheorem

private theorem exists_pos_disjoint_ball_finite_closedBall {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {m : ℕ} (hm_pos : 0 < m) {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {x : Fin m → X} (hx_inj : Function.Injective x) :
    ∃ r₀ > 0,
      Pairwise (Disjoint on fun i : Fin m ↦ Metric.ball (x i) r₀) ∧
        ∀ i : Fin m, μ (Metric.closedBall (x i) r₀) < ⊤ := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let d : Fin m × Fin m → ℝ := fun p ↦ if p.1 = p.2 then 1 else dist (x p.1) (x p.2) / 2
  have hd_pos (p : Fin m × Fin m) : 0 < d p := by
    dsimp [d]
    split_ifs with hp
    · exact zero_lt_one
    · exact half_pos (dist_pos.mpr (hx_inj.ne hp))
  let r₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty d
  have hr₁_pos : 0 < r₁ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hd_pos p
  have hr₁_disj : Pairwise (Disjoint on fun i : Fin m ↦ Metric.ball (x i) r₁) := by
    intro i j hij
    refine Metric.ball_disjoint_ball ?_
    have hle : r₁ ≤ d (i, j) := Finset.inf'_le d (Finset.mem_univ (i, j))
    have hdd : d (i, j) = dist (x i) (x j) / 2 := by simp [d, hij]
    linarith
  have hloc (i : Fin m) : ∃ ρ > 0, μ (Metric.closedBall (x i) ρ) < ⊤ := by
    obtain ⟨U, hU_nhds, hU_fin⟩ := μ.finiteAt_nhds (x i)
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU_nhds
    exact ⟨ρ, hρ_pos, (measure_mono hρ_sub).trans_lt hU_fin⟩
  choose ρ hρ_pos hρ_fin using hloc
  let r₂ : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ
  have hr₂_pos : 0 < r₂ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hρ_pos i
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, ?_, ?_⟩
  · intro i j hij
    exact (hr₁_disj hij).mono
      (Metric.ball_subset_ball (min_le_left r₁ r₂))
      (Metric.ball_subset_ball (min_le_left r₁ r₂))
  · intro i
    have hle : min r₁ r₂ ≤ ρ i :=
      (min_le_right r₁ r₂).trans (Finset.inf'_le ρ (Finset.mem_univ i))
    exact (measure_mono (Metric.closedBall_subset_closedBall hle)).trans_lt (hρ_fin i)

private theorem continuous_quadForm_matrixKernel {X : Type*} [MetricSpace X] {N : ℕ}
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK_cont : Continuous K) (u v : Fin N → ℝ) :
    Continuous (fun p : X × X ↦ u ⬝ᵥ (K p *ᵥ v)) := by
  have hsum : (fun p : X × X ↦ u ⬝ᵥ (K p *ᵥ v)) =
      fun p ↦ ∑ a : Fin N, ∑ b : Fin N, u a * K p a b * v b := by
    ext p
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [hsum]
  exact continuous_finsetSum Finset.univ fun a _ ↦ continuous_finsetSum Finset.univ fun b _ ↦
    (continuous_const.mul (hK_cont.matrix_elem a b)).mul continuous_const

private theorem exists_pos_delta_quadForm_close {X : Type*} [MetricSpace X] {N m : ℕ}
    (hm_pos : 0 < m) {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK_cont : Continuous K)
    (x : Fin m → X) (c : Fin m → Fin N → ℝ) {r₀ C : ℝ} (hr₀ : 0 < r₀) (hC : 0 < C) :
    ∃ δ > 0, δ < r₀ / 2 ∧ ∀ (i j : Fin m) {p : X × X},
      p ∈ Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ →
        |c i ⬝ᵥ (K p *ᵥ c j) - c i ⬝ᵥ (K (x i, x j) *ᵥ c j)| ≤ C / (2 * (m : ℝ) ^ 2) := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hη (p : Fin m × Fin m) :
      ∃ η > 0, ∀ z : X × X, dist z (x p.1, x p.2) < η →
        |c p.1 ⬝ᵥ (K z *ᵥ c p.2) - c p.1 ⬝ᵥ (K (x p.1, x p.2) *ᵥ c p.2)| ≤
          C / (2 * (m : ℝ) ^ 2) := by
    have htol : 0 < C / (2 * (m : ℝ) ^ 2) := by
      have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      positivity
    obtain ⟨η, hη_pos, hη_ball⟩ :=
      Metric.continuousAt_iff.mp
        (continuous_quadForm_matrixKernel hK_cont (c p.1) (c p.2)).continuousAt
        (C / (2 * (m : ℝ) ^ 2)) htol
    exact ⟨η, hη_pos, fun z hz ↦ (Real.dist_eq _ _ ▸ hη_ball hz).le⟩
  choose η hη_pos hη_bound using hη
  let η₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty η
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hη_pos p
  let δ : ℝ := min (r₀ / 3) (η₀ / 2)
  refine ⟨δ, lt_min (by positivity) (by positivity), (min_le_left _ _).trans_lt (by linarith), ?_⟩
  intro i j p hp
  refine hη_bound (i, j) p ?_
  have hdist : dist p (x i, x j) ≤ δ := max_le hp.1 hp.2
  have hδ_lt_η : δ < η (i, j) :=
    (min_le_right _ _).trans_lt
      (lt_of_lt_of_le (half_lt_self hη₀_pos) (Finset.inf'_le η (Finset.mem_univ (i, j))))
  exact hdist.trans_lt hδ_lt_η

private theorem sum_inv_measure_integral_closedBall_le {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] {N m : ℕ} (hm_pos : 0 < m)
    {μ : Measure X} [IsLocallyFiniteMeasure μ] (hμ_supp : μ.support = Set.univ)
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK_cont : Continuous K)
    (hK_bdd : IsBoundedMatrixKernel K) {x : Fin m → X} {c : Fin m → Fin N → ℝ}
    {δ C : ℝ} (hδ_pos : 0 < δ) (hfin_δ : ∀ i : Fin m, μ (Metric.closedBall (x i) δ) < ⊤)
    (hsum_neg : ∑ i : Fin m, ∑ j : Fin m, c i ⬝ᵥ (K (x i, x j) *ᵥ c j) ≤ -C)
    (hδ_bound : ∀ (i j : Fin m) {p : X × X},
      p ∈ Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ →
        |c i ⬝ᵥ (K p *ᵥ c j) - c i ⬝ᵥ (K (x i, x j) *ᵥ c j)| ≤ C / (2 * (m : ℝ) ^ 2)) :
    (∑ i : Fin m, ∑ j : Fin m,
      ((μ.prod μ).real (Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ))⁻¹ *
        ∫ p in Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ,
          c i ⬝ᵥ (K p *ᵥ c j) ∂(μ.prod μ)) ≤ -C / 2 := by
  have hsf : SigmaFinite μ := sigmaFinite_of_separable_isLocallyFinite μ
  have hq_pos (i j : Fin m) :
      0 < (μ.prod μ).real (Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ) := by
    rw [measureReal_prod_prod]
    exact mul_pos
      (measureReal_closedBall_pos_of_support_eq_univ hμ_supp (x i) hδ_pos (hfin_δ i))
      (measureReal_closedBall_pos_of_support_eq_univ hμ_supp (x j) hδ_pos (hfin_δ j))
  have hterm (i j : Fin m) :
      ((μ.prod μ).real (Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ))⁻¹ *
          ∫ p in Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ,
            c i ⬝ᵥ (K p *ᵥ c j) ∂(μ.prod μ) ≤
        c i ⬝ᵥ (K (x i, x j) *ᵥ c j) + C / (2 * (m : ℝ) ^ 2) := by
    let q := Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ
    have hq_meas : MeasurableSet q :=
      Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
    have hq_lt_top : (μ.prod μ) q < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (hfin_δ i) (hfin_δ j)
    have hint_lhs : IntegrableOn (fun p ↦ c i ⬝ᵥ (K p *ᵥ c j)) q (μ.prod μ) := by
      obtain ⟨M_e, hM_e0, hM_e⟩ := hK_bdd.exists_nonneg_entry_bound
      refine IntegrableOn.of_bound hq_lt_top
        (continuous_quadForm_matrixKernel hK_cont (c i) (c j)).aestronglyMeasurable.restrict
        (((N : ℝ) ^ 2 * M_e) * ‖c i‖ * ‖c j‖) (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      exact abs_dotProduct_mulVec_le_of_entry_bound hM_e0 (hM_e p) (c i) (c j)
    have hint_rhs :
        IntegrableOn (fun _ : X × X ↦ c i ⬝ᵥ (K (x i, x j) *ᵥ c j) + C / (2 * (m : ℝ) ^ 2))
          q (μ.prod μ) :=
      integrableOn_const hq_lt_top.ne
    have hmono :
        ∫ p in q, c i ⬝ᵥ (K p *ᵥ c j) ∂(μ.prod μ) ≤
          ∫ _ in q, c i ⬝ᵥ (K (x i, x j) *ᵥ c j) + C / (2 * (m : ℝ) ^ 2) ∂(μ.prod μ) := by
      refine setIntegral_mono_on hint_lhs hint_rhs hq_meas fun p hp ↦ ?_
      linarith [(abs_le.mp (hδ_bound i j hp)).2]
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_pos.mpr (hq_pos i j)).le
    have hinv : ((μ.prod μ).real q)⁻¹ * ((μ.prod μ).real q *
        (c i ⬝ᵥ (K (x i, x j) *ᵥ c j) + C / (2 * (m : ℝ) ^ 2))) =
        c i ⬝ᵥ (K (x i, x j) *ᵥ c j) + C / (2 * (m : ℝ) ^ 2) := by
      rw [← mul_assoc, inv_mul_cancel₀ (hq_pos i j).ne', one_mul]
    exact hmul.trans_eq hinv
  calc
    (∑ i : Fin m, ∑ j : Fin m,
        ((μ.prod μ).real (Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ))⁻¹ *
          ∫ p in Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ,
            c i ⬝ᵥ (K p *ᵥ c j) ∂(μ.prod μ))
        ≤ ∑ i : Fin m, ∑ j : Fin m, (c i ⬝ᵥ (K (x i, x j) *ᵥ c j) + C / (2 * (m : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (∑ i : Fin m, ∑ j : Fin m, c i ⬝ᵥ (K (x i, x j) *ᵥ c j)) +
          ∑ _i : Fin m, ∑ _j : Fin m, C / (2 * (m : ℝ) ^ 2) := by
        simp [Finset.sum_add_distrib]
    _ ≤ -C + C / 2 := by
        refine add_le_add hsum_neg (le_of_eq ?_)
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
    _ = -C / 2 := by ring

/-- **Mercer–Young `(ii) ⇒ (i)` for matrix-valued kernels**: on a separable metric space `X`
equipped with a locally finite full-support Borel measure `μ`, every continuous bounded
matrix-valued kernel that is integrally positive definite with respect to continuous `L¹`
functions is positive definite. -/
theorem isPosDefRealMatrixKernel_of_isIntegrallyPosDefContinuous
    {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {N : ℕ} {μ : Measure X} [IsLocallyFiniteMeasure μ]
    (hμ_supp : μ.support = Set.univ)
    {K : X × X → Matrix (Fin N) (Fin N) ℝ}
    (hK_cont : Continuous K) (hK_bdd : IsBoundedMatrixKernel K)
    (hK_ipd : IsIntegrallyPosDefContinuous μ K) :
    IsPosDefRealMatrixKernel K := by
  rw [isPosDefRealMatrixKernel_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨n, x0, c0, hneg0⟩ := hnot
  obtain ⟨m, x, c, hx_inj, hsum_eq⟩ := exists_injective_quadForm_eq K x0 c0
  have hneg : ∑ i : Fin m, ∑ j : Fin m, c i ⬝ᵥ (K (x i, x j) *ᵥ c j) < 0 := by
    rwa [← hsum_eq]
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm_zero
    simp at hneg
  let C : ℝ := -(∑ i : Fin m, ∑ j : Fin m, c i ⬝ᵥ (K (x i, x j) *ᵥ c j))
  have hC : 0 < C := neg_pos.mpr hneg
  have hsum_neg : ∑ i : Fin m, ∑ j : Fin m, c i ⬝ᵥ (K (x i, x j) *ᵥ c j) ≤ -C := by simp [C]
  obtain ⟨r₀, hr₀_pos, hr₀_disj, hr₀_fin⟩ :=
    exists_pos_disjoint_ball_finite_closedBall hm_pos (μ := μ) hx_inj
  obtain ⟨δ, hδ_pos, hδ_lt_half, hδ_bound⟩ :=
    exists_pos_delta_quadForm_close hm_pos hK_cont x c hr₀_pos hC
  have hfin_δ (k : Fin m) : μ (Metric.closedBall (x k) δ) < ⊤ :=
    (measure_mono (Metric.closedBall_subset_closedBall (by linarith))).trans_lt (hr₀_fin k)
  have hmain_bound := sum_inv_measure_integral_closedBall_le hm_pos hμ_supp hK_cont hK_bdd
    hδ_pos hfin_δ hsum_neg hδ_bound
  have hsf : SigmaFinite μ := sigmaFinite_of_separable_isLocallyFinite μ
  obtain ⟨M, _, hKM⟩ := hK_bdd.exists_frobenius_bound
  let E : ℝ → ℝ := fun ε ↦ ∑ i : Fin m, ∑ j : Fin m,
    ((μ.prod μ).real
      ((Metric.closedBall (x i) (δ + ε) ×ˢ Metric.closedBall (x j) (δ + ε)) \
        (Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ)) /
      (μ.prod μ).real (Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ)) *
      (√(∑ l : Fin N, c i l ^ 2) * M * √(∑ l : Fin N, c j l ^ 2))
  have hE_tendsto : Tendsto E (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have hterm_lim (i j : Fin m) :
        Tendsto (fun ε ↦
          ((μ.prod μ).real
            ((Metric.closedBall (x i) (δ + ε) ×ˢ Metric.closedBall (x j) (δ + ε)) \
              (Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ)) /
            (μ.prod μ).real (Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ)) *
            (√(∑ l : Fin N, c i l ^ 2) * M * √(∑ l : Fin N, c j l ^ 2)))
          (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
      have hfin_half (k : Fin m) : μ (Metric.closedBall (x k) (δ + r₀ / 2)) < ⊤ :=
        (measure_mono (Metric.closedBall_subset_closedBall (by linarith))).trans_lt (hr₀_fin k)
      have hdiff := tendsto_measureReal_prod_diff_closedBall_nhdsWithin (μ := μ)
        (x i) (x j) δ (half_pos hr₀_pos) (hfin_half i) (hfin_half j)
      simpa using (hdiff.div_const _).mul_const _
    simpa [E] using tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ hterm_lim i j
  have hmem_half : Set.Ioo (0 : ℝ) (r₀ / 2) ∈ 𝓝[Set.Ioi 0] 0 :=
    inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds (half_pos hr₀_pos))
  have hmem_lt : {ε : ℝ | E ε < C / 2} ∈ 𝓝[Set.Ioi 0] 0 :=
    hE_tendsto.eventually (Iio_mem_nhds (half_pos hC))
  have hne_nhds : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hev : ∀ᶠ ε in 𝓝[Set.Ioi 0] 0, ε ∈ Set.Ioo (0 : ℝ) (r₀ / 2) ∧ E ε < C / 2 :=
    Filter.inter_mem hmem_half hmem_lt
  obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hE_lt⟩ := hev.exists
  have hδ_ε_lt : δ + ε < r₀ := by linarith
  have hdisj_ε : Pairwise (Disjoint on fun k : Fin m ↦ Metric.closedBall (x k) (δ + ε)) :=
    fun i j hij ↦ (hr₀_disj hij).mono
      (Metric.closedBall_subset_ball hδ_ε_lt) (Metric.closedBall_subset_ball hδ_ε_lt)
  have hfin_ε (k : Fin m) : μ (Metric.closedBall (x k) (δ + ε)) < ⊤ :=
    (measure_mono (Metric.closedBall_subset_closedBall hδ_ε_lt.le)).trans_lt (hr₀_fin k)
  let f := urysohnCutoffVec μ x c δ ε hε_pos
  have hf_int : Integrable f μ := integrable_urysohnCutoffVec c hε_pos hfin_ε
  have hipd := isIntegrallyPosDefContinuous_iff.mp hK_ipd f hf_int
  have hdecomp := integral_integral_quadForm_urysohnCutoffVec hK_cont hK_bdd c hε_pos hdisj_ε hfin_ε
  have herr_bound :=
    abs_sum_integral_sdiff_quadForm_urysohnCutoffVec_le (μ := μ) hKM c hε_pos hdisj_ε hfin_ε
  have herr_le :
      (∑ i : Fin m, ∑ j : Fin m,
        ∫ p in (Metric.closedBall (x i) (δ + ε) ×ˢ Metric.closedBall (x j) (δ + ε)) \
            (Metric.closedBall (x i) δ ×ˢ Metric.closedBall (x j) δ),
          f p.1 ⬝ᵥ (K p *ᵥ f p.2) ∂(μ.prod μ)) ≤ E ε :=
    (le_abs_self _).trans herr_bound
  linarith

end MainTheorem

end Papers.arxiv_2403_18368
