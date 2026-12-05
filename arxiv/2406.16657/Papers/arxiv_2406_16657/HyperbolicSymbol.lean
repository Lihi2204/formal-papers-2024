module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Ruben Weinmann, "The Coherent State
   Transform and an Application to the Hyperbolic Laplacian", arXiv:2406.16657 (v2),
   https://arxiv.org/abs/2406.16657v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16657.HyperbolicTransform

/-!
# Covariant Symbol of the Hyperbolic Laplacian (Lemma 3.1)

Formalization of Section 3.2 (`main.tex` lines `280–310`), specifically `Lemma 3.1`
(`\label{symbol}`, `main.tex` lines `284–286`, proof at lines `287–310`), of Timon Ruben Weinmann,
*The Coherent State Transform and an Application to the Hyperbolic Laplacian*
(`arXiv:2406.16657v2`), computing
`⟪e_{ξ,y}, (-∂_{x₁}² - e^{2x₁} Δ_{\tilde{x}}) e_{ξ,y}⟫_{L²(ℝⁿ⁺¹)}`
(`inner_coherentState_hyperbolic`, `hyperbolicEnergy_coherentStateFun`, and `exp0_split`) under
standard Lean axioms.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set Topology TopologicalSpace
open scoped Distributions ENNReal FourierTransform InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2406_16657

/-! ### Lemma 3.1: Covariant Symbol of `H = -∂_{x₁}² - e^{2x₁} Δ_{\tilde{x}}` -/

section HyperbolicCoherentSymbol

/-- Pointwise action `(H e_{ξ,y})(x)` on `ℝⁿ⁺¹`. -/
def hyperbolicCoherentFun {n : ℕ} (g : CoherentWindow (n + 1))
    (ξ y x : EuclideanSpace ℝ (Fin (n + 1))) : ℂ :=
  -partialCoordComplex (partialCoordComplex (coherentStateFun g ξ y) 0) 0 x -
    ∑ j : Fin n, (↑(Real.exp (2 * x 0)) : ℂ) *
      partialCoordComplex (partialCoordComplex (coherentStateFun g ξ y) j.succ) j.succ x

/-- Coordinate partial derivatives reduce `ContDiff` regularity order by one (real-valued). -/
lemma contDiff_partialCoord {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (m + 1) f) (j : Fin d) :
    ContDiff ℝ m (partialCoord f j) :=
  (hf.fderiv_right (m := m) le_rfl).clm_apply contDiff_const

/-- Coordinate partial derivatives reduce `ContDiff` regularity order by one (complex-valued). -/
lemma contDiff_partialCoordComplex {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ (m + 1) f) (j : Fin d) :
    ContDiff ℝ m (partialCoordComplex f j) :=
  (hf.fderiv_right (m := m) le_rfl).clm_apply contDiff_const

private lemma contDiff_coherentStateFun {d : ℕ} (m : ℕ) (g : CoherentWindow d)
    (ξ y : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ m (coherentStateFun g ξ y) := by
  have hg : ContDiff ℝ m g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (innerSL ℝ ξ).contDiff)).cexp).mul
    (Complex.ofRealCLM.contDiff.comp (hg.comp (contDiff_id.sub contDiff_const)))

/-- Compact support is preserved by coordinate partial differentiation. -/
lemma hasCompactSupport_partialCoord {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : HasCompactSupport u) (j : Fin d) :
    HasCompactSupport (partialCoord u j) := by
  refine hu.of_isClosed_subset (isClosed_tsupport _)
    ((isClosed_tsupport _).closure_subset_iff.mpr fun z hz ↦ ?_)
  by_contra hnot
  simp [partialCoord_def, (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq] at hz

private lemma memLp_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self _ _))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- `L²(ℝⁿ⁺¹)` membership of `(H e_{ξ,y})`. -/
lemma memLp_hyperbolicCoherentFun {n : ℕ} (g : CoherentWindow (n + 1))
    (ξ y : EuclideanSpace ℝ (Fin (n + 1))) :
    MemLp (hyperbolicCoherentFun g ξ y) 2
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) := by
  refine (memLp_coordSecondDerivFun g ξ y 0).neg.sub (memLp_finset_sum_aux _ fun j _ ↦ ?_)
  obtain ⟨R, hR⟩ := g.compactSupport.isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin (n + 1)))
  let R₀ : ℝ := max R 0 + ‖y‖
  have hcont_d2 : Continuous
      (partialCoordComplex (partialCoordComplex (coherentStateFun g ξ y) j.succ) j.succ) :=
    (contDiff_partialCoordComplex
      (contDiff_partialCoordComplex (contDiff_coherentStateFun 2 g ξ y) j.succ) j.succ).continuous
  refine MemLp.mono' (g := fun x ↦ Real.exp (2 * R₀) *
      ‖partialCoordComplex (partialCoordComplex (coherentStateFun g ξ y) j.succ) j.succ x‖)
    ((memLp_coordSecondDerivFun g ξ y j.succ).norm.const_mul _)
    (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [norm_mul]
  by_cases hball : x ∈ Metric.closedBall y (max R 0)
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine Real.exp_le_exp.mpr ?_
    have hxy : ‖x - y‖ ≤ max R 0 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hball
    have hx_norm : ‖x‖ ≤ R₀ := by
      calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
        _ ≤ R₀ := by dsimp [R₀]; linarith
    have hx0 : x 0 ≤ R₀ := (le_abs_self _).trans
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0).trans hx_norm)
    linarith
  · have hnot_s : x - y ∉ tsupport g := fun h ↦ hball (by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hR h : ‖x - y‖ ≤ R).trans
        (le_max_left R 0))
    have hcs_nhds : coherentStateFun g ξ y =ᶠ[𝓝 x] 0 := by
      filter_upwards [(continuous_sub_right y).continuousAt.preimage_mem_nhds
        (notMem_tsupport_iff_eventuallyEq.mp hnot_s)] with w hw
      simp [coherentStateFun_apply, show g (w - y) = 0 from hw]
    have hd1_nhds : partialCoordComplex (coherentStateFun g ξ y) j.succ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hcs_nhds.eventuallyEq_nhds] with w hw
      simp [partialCoordComplex_def, hw.fderiv_eq]
    have hd2_zero : partialCoordComplex
        (partialCoordComplex (coherentStateFun g ξ y) j.succ) j.succ x = 0 := by
      simp [partialCoordComplex_def, hd1_nhds.fderiv_eq]
    rw [hd2_zero, norm_zero, mul_zero, mul_zero]

/-- `H e_{ξ,y}` as an element of `Lp ℂ 2 volume`. -/
def hyperbolicCoherentLp {n : ℕ} (g : CoherentWindow (n + 1))
    (ξ y : EuclideanSpace ℝ (Fin (n + 1))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :=
  (memLp_hyperbolicCoherentFun g ξ y).toLp (hyperbolicCoherentFun g ξ y)

private lemma partialCoordComplex_exp_mul {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 1 h)
    (ξ y x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    partialCoordComplex (fun w ↦ Complex.exp (Complex.I * ↑⟪ξ, w⟫_ℝ) * ↑(h (w - y))) j x =
      Complex.I * ↑(ξ j) * (Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(h (x - y))) +
        Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(partialCoord h j (x - y)) := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (Complex.I * ↑⟪ξ, z⟫_ℝ))
      (Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) •
        (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ ξ)))) x :=
    ((Complex.ofRealCLM.comp (innerSL ℝ ξ)).hasFDerivAt.const_mul Complex.I).cexp
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (h (z - y) : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ h (x - y)).comp (ContinuousLinearMap.id ℝ _))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      ((hh.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y))
  rw [partialCoordComplex_def]
  change (fderiv ℝ ((fun z ↦ Complex.exp (Complex.I * ↑⟪ξ, z⟫_ℝ)) *
    fun z ↦ (h (z - y) : ℂ)) x) (EuclideanSpace.single j 1) = _
  rw [(h1.mul h2).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    starRingEnd_apply, star_trivial, one_mul, smul_eq_mul, partialCoord_def]
  ring

private lemma partialCoordComplex_second_coherentStateFun {d : ℕ} (g : CoherentWindow d)
    (ξ y x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    partialCoordComplex (partialCoordComplex (coherentStateFun g ξ y) j) j x =
      -(↑(ξ j) ^ 2) * coherentStateFun g ξ y x +
        2 * Complex.I * ↑(ξ j) * Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) *
          ↑(partialCoord g j (x - y)) +
        Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(partialCoord (partialCoord g j) j (x - y)) := by
  have hg1 : ContDiff ℝ 1 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hdg : ContDiff ℝ 1 (partialCoord g j) :=
    contDiff_partialCoord (g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)) j
  have h1_fn : partialCoordComplex (coherentStateFun g ξ y) j =
      (fun w ↦ (Complex.I * ↑(ξ j)) * coherentStateFun g ξ y w) +
      (fun w ↦ Complex.exp (Complex.I * ↑⟪ξ, w⟫_ℝ) * ↑(partialCoord g j (w - y))) := by
    ext w; exact partialCoordComplex_exp_mul hg1 ξ y w j
  have hd1 : DifferentiableAt ℝ (coherentStateFun g ξ y) x :=
    ((contDiff_coherentStateFun 1 g ξ y).differentiable one_ne_zero).differentiableAt
  have hd2 : DifferentiableAt ℝ
      (fun w ↦ Complex.exp (Complex.I * ↑⟪ξ, w⟫_ℝ) * ↑(partialCoord g j (w - y))) x :=
    ((((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (innerSL ℝ ξ).contDiff)).cexp).mul
      (Complex.ofRealCLM.contDiff.comp (hdg.comp (contDiff_id.sub contDiff_const)))).differentiable
        one_ne_zero).differentiableAt
  rw [partialCoordComplex_def, h1_fn, fderiv_add (hd1.const_mul _) hd2,
    add_apply, fderiv_const_mul hd1, smul_apply, smul_eq_mul]
  change (Complex.I * ↑(ξ j)) *
      partialCoordComplex (fun w ↦ Complex.exp (Complex.I * ↑⟪ξ, w⟫_ℝ) * ↑(g (w - y))) j x +
    partialCoordComplex
      (fun w ↦ Complex.exp (Complex.I * ↑⟪ξ, w⟫_ℝ) * ↑(partialCoord g j (w - y))) j x = _
  rw [partialCoordComplex_exp_mul hg1, partialCoordComplex_exp_mul hdg]
  simp only [coherentStateFun_apply]
  calc Complex.I * ↑(ξ j) *
        (Complex.I * ↑(ξ j) * (Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(g (x - y))) +
          Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(partialCoord g j (x - y))) +
      (Complex.I * ↑(ξ j) * (Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(partialCoord g j (x - y))) +
        Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(partialCoord (partialCoord g j) j (x - y)))
      = (Complex.I * Complex.I) * (↑(ξ j) ^ 2 *
          (Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(g (x - y)))) +
        2 * Complex.I * ↑(ξ j) * Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) *
          ↑(partialCoord g j (x - y)) +
        Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) *
          ↑(partialCoord (partialCoord g j) j (x - y)) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

private lemma integrable_exp0_mul_compact {n : ℕ} {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : Continuous f) (hsupp : HasCompactSupport f) :
    Integrable (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.exp (2 * z 0) * f z) volume :=
  (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
    Real.exp (2 * z 0) * f z).integrable_of_hasCompactSupport hsupp.mul_left

private lemma integral_ofReal_exp0_sub_right {n : ℕ} {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : Continuous f) (hsupp : HasCompactSupport f) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (∫ x, (↑(Real.exp (2 * (x - y) 0) * f (x - y)) : ℂ)) =
      ↑(∫ z, Real.exp (2 * z 0) * f z) := by
  rw [integral_sub_right_eq_self (fun z ↦ (↑(Real.exp (2 * z 0) * f z) : ℂ)) y]
  simp_rw [← Complex.ofRealCLM_apply]
  rw [Complex.ofRealCLM.integral_comp_comm (integrable_exp0_mul_compact hf hsupp)]

/-- Exponential splitting identity `exp(2x₀) = exp(2y₀) * exp(2(x₀ - y₀))`. -/
lemma exp0_split {n : ℕ} (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    Real.exp (2 * x 0) = Real.exp (2 * y 0) * Real.exp (2 * (x - y) 0) := by
  rw [← Real.exp_add]; congr 1; simp only [PiLp.sub_apply]; ring

/-- Compact support of pointwise coherent states `coherentStateFun g ξ y`. -/
lemma hasCompactSupport_coherentStateFun {d : ℕ} (g : CoherentWindow d)
    (ξ y : EuclideanSpace ℝ (Fin d)) : HasCompactSupport (coherentStateFun g ξ y) := by
  obtain ⟨R, hR⟩ := g.compactSupport.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine (isCompact_closedBall y R).of_isClosed_subset (isClosed_tsupport _)
    (Metric.isClosed_closedBall.closure_subset_iff.mpr fun x hx ↦ ?_)
  by_contra hnot
  have hcs : coherentStateFun g ξ y =ᶠ[𝓝 x] 0 := by
    filter_upwards [(continuous_sub_right y).continuousAt.preimage_mem_nhds
      (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hnot (by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hR h))] with w hw
    simp [coherentStateFun_apply, show g (w - y) = 0 from hw]
  exact hx (by simp [hcs.eq_of_nhds])

/-- Quadratic-form covariant symbol of `H` on coherent states:
`∫ (|∂_{x₀} e_{ξ,y}|² + e^{2x₀} ∑_j |∂_{x_{j+1}} e_{ξ,y}|²) dx =`
`ξ₀² + e^{2y₀}|ξ̃|² c₃(g) + e^{2y₀} c₂(g) + c₁(g)`. -/
theorem hyperbolicEnergy_coherentStateFun {n : ℕ} (g : CoherentWindow (n + 1))
    (ξ y : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ x, (‖partialCoordComplex (coherentStateFun g ξ y) 0 x‖ ^ 2 +
      Real.exp (2 * x 0) * ∑ j : Fin n,
        ‖partialCoordComplex (coherentStateFun g ξ y) j.succ x‖ ^ 2) =
      (ξ 0) ^ 2 + Real.exp (2 * y 0) * (∑ j : Fin n, (ξ j.succ) ^ 2) * windowMomentC3 g +
        Real.exp (2 * y 0) * windowMomentC2 g + windowMomentC1 g := by
  have hg0 : ContDiff ℝ 1 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have h0_int : Integrable (fun x ↦
      ‖partialCoordComplex (coherentStateFun g ξ y) 0 x‖ ^ 2) volume := by
    have hcont := (contDiff_partialCoordComplex (contDiff_coherentStateFun 1 g ξ y) 0).continuous
    obtain ⟨R, hR⟩ := g.compactSupport.isBounded.subset_closedBall
      (0 : EuclideanSpace ℝ (Fin (n + 1)))
    refine (hcont.norm.pow 2).integrable_of_hasCompactSupport
      ((isCompact_closedBall y R).of_isClosed_subset (isClosed_tsupport _)
        (Metric.isClosed_closedBall.closure_subset_iff.mpr fun x hx ↦ ?_))
    by_contra hnot
    have hcs : coherentStateFun g ξ y =ᶠ[𝓝 x] 0 := by
      filter_upwards [(continuous_sub_right y).continuousAt.preimage_mem_nhds
        (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hnot (by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hR h))] with w hw
      simp [coherentStateFun_apply, show g (w - y) = 0 from hw]
    exact hx (by simp [partialCoordComplex_def, hcs.fderiv_eq])
  have hj_term : ∀ j : Fin n,
      Integrable (fun x ↦ Real.exp (2 * x 0) *
        ‖partialCoordComplex (coherentStateFun g ξ y) j.succ x‖ ^ 2) volume ∧
      (∫ x, Real.exp (2 * x 0) *
        ‖partialCoordComplex (coherentStateFun g ξ y) j.succ x‖ ^ 2) =
        Real.exp (2 * y 0) * (ξ j.succ) ^ 2 * windowMomentC3 g +
          Real.exp (2 * y 0) * ∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2 := by
    intro j
    have hpt : (fun x ↦ Real.exp (2 * x 0) *
        ‖partialCoordComplex (coherentStateFun g ξ y) j.succ x‖ ^ 2) =
        fun x ↦ (Real.exp (2 * y 0) * (ξ j.succ) ^ 2) *
          (Real.exp (2 * (x - y) 0) * g (x - y) ^ 2) +
          Real.exp (2 * y 0) *
            (Real.exp (2 * (x - y) 0) * (partialCoord g j.succ (x - y)) ^ 2) := by
      ext x
      have hderiv : partialCoordComplex (coherentStateFun g ξ y) j.succ x =
          Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) *
            (↑(partialCoord g j.succ (x - y)) + ↑(ξ j.succ * g (x - y)) * Complex.I) := by
        change partialCoordComplex
            (fun w ↦ Complex.exp (Complex.I * ↑⟪ξ, w⟫_ℝ) * ↑(g (w - y))) j.succ x = _
        rw [partialCoordComplex_exp_mul hg0]; push_cast; ring
      rw [hderiv, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, exp0_split x y]; ring
    have hcont_dg := (contDiff_partialCoord hg0 j.succ).continuous
    have hiA := ((integrable_exp0_mul_compact (by fun_prop : Continuous fun z ↦ g z ^ 2)
      (g.compactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2)
        (by norm_num))).comp_sub_right y).const_mul (Real.exp (2 * y 0) * (ξ j.succ) ^ 2)
    have hiB := ((integrable_exp0_mul_compact
      (by fun_prop : Continuous fun z ↦ (partialCoord g j.succ z) ^ 2)
      ((hasCompactSupport_partialCoord g.compactSupport j.succ).comp_left
        (g := fun t : ℝ ↦ t ^ 2) (by norm_num))).comp_sub_right y).const_mul (Real.exp (2 * y 0))
    rw [hpt]; refine ⟨hiA.add hiB, ?_⟩
    rw [integral_add hiA hiB, integral_const_mul, integral_const_mul,
      integral_sub_right_eq_self (fun z ↦ Real.exp (2 * z 0) * g z ^ 2) y,
      integral_sub_right_eq_self (fun z ↦ Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2) y]
    rfl
  have hsum_int : Integrable (fun x ↦ Real.exp (2 * x 0) * ∑ j : Fin n,
      ‖partialCoordComplex (coherentStateFun g ξ y) j.succ x‖ ^ 2) volume := by
    simp_rw [Finset.mul_sum]; exact integrable_finset_sum_aux _ fun j _ ↦ (hj_term j).1
  rw [integral_add h0_int hsum_int, integral_norm_partialCoordComplex_coherentStateFun_sq g ξ y 0]
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum_aux _ fun j _ ↦ (hj_term j).1,
    Finset.sum_congr rfl fun j _ ↦ (hj_term j).2, Finset.sum_add_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [windowMomentC1_def, windowMomentC2_def]; ring

/-- Weighted 1D integration by parts along coordinate `i : Fin (n + 1)` when `wgt` is independent
of coordinate `i`. -/
private lemma integral_weight_partialCoord_ibp {n : ℕ}
    {wgt : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hwgt_cont : Continuous wgt)
    {u v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_supp : HasCompactSupport u)
    (hv : ContDiff ℝ 1 v) (hv_supp : HasCompactSupport v) (i : Fin (n + 1))
    (hwgt_indep : ∀ (w : Fin n → ℝ) (t₁ t₂ : ℝ),
      wgt (WithLp.toLp 2 (i.insertNth t₁ w)) = wgt (WithLp.toLp 2 (i.insertNth t₂ w))) :
    ∫ z, wgt z * (partialCoord u i z * v z + u z * partialCoord v i z) = 0 := by
  obtain ⟨R₀, hR₀⟩ := (hu_supp.union hv_supp).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin (n + 1)))
  let R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by linarith [le_max_right R₀ 1]
  have hR₀_lt : R₀ < R := by linarith [le_max_left R₀ 1]
  let slice (w : Fin n → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (i.insertNth t w)
  have hslice_line (w : Fin n → ℝ) (t : ℝ) :
      slice w t = slice w 0 + t • EuclideanSpace.single i 1 := by
    ext k; rcases lt_trichotomy k i with hlt | rfl | hgt
    · simp [slice, Fin.insertNth_apply_below hlt, hlt.ne]
    · simp [slice]
    · simp [slice, Fin.insertNth_apply_above hgt, hgt.ne']
  have hslice_out (w : Fin n → ℝ) {t : ℝ} (ht : R ≤ |t|) :
      u (slice w t) = 0 ∧ v (slice w t) = 0 ∧
        partialCoord u i (slice w t) = 0 ∧ partialCoord v i (slice w t) = 0 := by
    have hnot_ball : slice w t ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R₀ := by
      have hcoord : |t| ≤ ‖slice w t‖ := by
        simpa [slice, Real.norm_eq_abs] using PiLp.norm_apply_le (slice w t) i
      simpa [Metric.mem_closedBall, dist_zero_right] using (by linarith : R₀ < ‖slice w t‖)
    have hu0 : u =ᶠ[𝓝 (slice w t)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hnot_ball (hR₀ (Or.inl h))
    have hv0 : v =ᶠ[𝓝 (slice w t)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hnot_ball (hR₀ (Or.inr h))
    exact ⟨hu0.eq_of_nhds, hv0.eq_of_nhds, by simp [partialCoord_def, hu0.fderiv_eq],
      by simp [partialCoord_def, hv0.fderiv_eq]⟩
  have hline_int (w : Fin n → ℝ) :
      (∫ t : ℝ, partialCoord u i (slice w t) * v (slice w t) +
        u (slice w t) * partialCoord v i (slice w t)) = 0 := by
    have hcompl_zero : ∀ t ∉ Set.Ioc (-R) R,
        partialCoord u i (slice w t) * v (slice w t) +
          u (slice w t) * partialCoord v i (slice w t) = 0 := by
      intro t ht; rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      obtain ⟨hu0, hv0, hdu0, hdv0⟩ := hslice_out w (by
        rcases ht with h1 | h2
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl h2.le))
      simp [hu0, hv0, hdu0, hdv0]
    have hslice_deriv (t : ℝ) : HasDerivAt (slice w) (EuclideanSpace.single i 1) t := by
      rw [funext (hslice_line w)]
      simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
        (slice w 0)
    have hslice_cont : Continuous (slice w) := by rw [funext (hslice_line w)]; fun_prop
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_zero,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    simp_rw [partialCoord_def]
    rw [intervalIntegral.integral_deriv_mul_eq_sub
      (u := fun s ↦ u (slice w s)) (v := fun s ↦ v (slice w s))
      (fun t _ ↦ ((hu.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt
        t (hslice_deriv t))
      (fun t _ ↦ ((hv.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt
        t (hslice_deriv t))
      (((contDiff_partialCoord hu i).continuous.comp hslice_cont).intervalIntegrable _ _)
      (((contDiff_partialCoord hv i).continuous.comp hslice_cont).intervalIntegrable _ _)]
    obtain ⟨huR, hvR, _, _⟩ := hslice_out w (by rw [abs_of_pos hR_pos])
    obtain ⟨humR, hvmR, _, _⟩ := hslice_out w (by rw [abs_neg, abs_of_pos hR_pos])
    simp [huR, hvR, humR, hvmR]
  let eSplit : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
    (PiLp.homeomorph 2 (fun _ : Fin (n + 1) ↦ ℝ)).toMeasurableEquiv.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
  have hmp : MeasurePreserving eSplit volume (volume.prod volume) :=
    (PiLp.volume_preserving_ofLp (Fin (n + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦
    wgt z * (partialCoord u i z * v z + u z * partialCoord v i z)
  have hcont_du := (contDiff_partialCoord hu i).continuous
  have hcont_dv := (contDiff_partialCoord hv i).continuous
  have hF_int : Integrable F volume :=
    (by fun_prop : Continuous F).integrable_of_hasCompactSupport
      (((hasCompactSupport_partialCoord hu_supp i).mul_right.add
        (hasCompactSupport_partialCoord hv_supp i).mul_left).mul_left)
  let G : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ F (slice p.2 p.1)
  have hG_comp : ∀ z, G (eSplit z) = F z := fun z ↦ by
    change F (WithLp.toLp 2 (Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ ℝ) i
      ((Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ ℝ) i).symm z.ofLp))) = F z
    rw [Equiv.apply_symm_apply, WithLp.toLp_ofLp]
  have hG_int : Integrable G (volume.prod volume) := by
    rw [← hmp.integrable_comp_emb eSplit.measurableEmbedding]
    simpa [Function.comp_def, hG_comp] using hF_int
  have hint_eq : (∫ z, F z) = ∫ z, G (eSplit z) := by congr 1; ext z; exact (hG_comp z).symm
  change ∫ z, F z = 0
  rw [hint_eq, hmp.integral_comp' G, integral_prod_symm _ hG_int]
  refine integral_eq_zero_of_ae (.of_forall fun w ↦ ?_)
  have hG_w : (fun t : ℝ ↦ G (t, w)) = fun t : ℝ ↦ wgt (slice w 0) *
      (partialCoord u i (slice w t) * v (slice w t) +
        u (slice w t) * partialCoord v i (slice w t)) := by
    ext t
    have h := hwgt_indep w t 0
    dsimp only [G, F, slice]
    rw [h]
  change (∫ t : ℝ, G (t, w)) = 0
  rw [hG_w, integral_const_mul, hline_int w, mul_zero]

/-- Orthogonal vanishing `∫ (∂_{z₀} g) g = 0` for a coherent window `g`. -/
lemma integral_partialCoord0_mul_self_eq_zero {n : ℕ} (g : CoherentWindow (n + 1)) :
    ∫ z, partialCoord g 0 z * g z = 0 := by
  have hg1 : ContDiff ℝ 1 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have h := integral_weight_partialCoord_ibp (wgt := fun _ ↦ (1 : ℝ)) continuous_const
    hg1 g.compactSupport hg1 g.compactSupport 0 fun _ _ _ ↦ rfl
  have h2 : (fun z ↦ (1 : ℝ) * (partialCoord g 0 z * g z + g z * partialCoord g 0 z)) =
      fun z ↦ 2 * (partialCoord g 0 z * g z) := by ext z; ring
  rw [h2, integral_const_mul] at h; linarith

/-- Weighted orthogonal vanishing `∫ e^{2z₀} (∂_{z_{j+1}} g) g = 0` for a coherent window `g`. -/
lemma integral_exp_partialCoord_mul_self_eq_zero {n : ℕ}
    (g : CoherentWindow (n + 1)) (j : Fin n) :
    ∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z * g z) = 0 := by
  have hg1 : ContDiff ℝ 1 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have h := integral_weight_partialCoord_ibp
    (wgt := fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.exp (2 * z 0)) (by fun_prop)
    hg1 g.compactSupport hg1 g.compactSupport j.succ fun w t₁ t₂ ↦ by congr 2
  have h2 : (fun z ↦ Real.exp (2 * z 0) * (partialCoord g j.succ z * g z +
      g z * partialCoord g j.succ z)) =
      fun z ↦ 2 * (Real.exp (2 * z 0) * (partialCoord g j.succ z * g z)) := by ext z; ring
  rw [h2, integral_const_mul] at h; linarith

private lemma integral_exp_partialCoord_second_mul_self {n : ℕ} (g : CoherentWindow (n + 1))
    (j : Fin n) :
    ∫ z, Real.exp (2 * z 0) * (partialCoord (partialCoord g j.succ) j.succ z * g z) =
      -∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2 := by
  have hg0 : ContDiff ℝ 1 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg1 : ContDiff ℝ 1 (partialCoord g j.succ) :=
    contDiff_partialCoord (g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)) j.succ
  have hsupp_dg := hasCompactSupport_partialCoord g.compactSupport j.succ
  have h := integral_weight_partialCoord_ibp
    (wgt := fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.exp (2 * z 0)) (by fun_prop)
    hg1 hsupp_dg hg0 g.compactSupport j.succ fun w t₁ t₂ ↦ by congr 2
  have hcont_d1 := (contDiff_partialCoord hg0 j.succ).continuous
  have hcont_d2 := (contDiff_partialCoord hg1 j.succ).continuous
  have hint1 := integrable_exp0_mul_compact
    (by fun_prop : Continuous fun z ↦ partialCoord (partialCoord g j.succ) j.succ z * g z)
    ((hasCompactSupport_partialCoord hsupp_dg j.succ).mul_right)
  have hint2 := integrable_exp0_mul_compact
    (by fun_prop : Continuous fun z ↦ (partialCoord g j.succ z) ^ 2)
    (hsupp_dg.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num))
  simp_rw [mul_add, ← sq] at h
  rw [integral_add hint1 hint2] at h; linarith

/-- Covariant symbol of `H` in complex inner-product form:
`⟪e_{ξ,y}, H e_{ξ,y}⟫_{L²(ℝⁿ⁺¹)} = ξ₀² + e^{2y₀}|ξ̃|² c₃(g) + e^{2y₀} c₂(g) + c₁(g)`. -/
theorem inner_coherentState_hyperbolic {n : ℕ} (g : CoherentWindow (n + 1))
    (ξ y : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪coherentState g ξ y, hyperbolicCoherentLp g ξ y⟫_ℂ =
      ↑((ξ 0) ^ 2 + Real.exp (2 * y 0) * (∑ j : Fin n, (ξ j.succ) ^ 2) * windowMomentC3 g +
        Real.exp (2 * y 0) * windowMomentC2 g + windowMomentC1 g) := by
  have hg2 : ContDiff ℝ 2 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg1 : ContDiff ℝ 1 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hj_inner : ∀ j : Fin n,
      Integrable (fun x ↦ ⟪(coherentState g ξ y : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x,
        -(↑(Real.exp (2 * x 0)) : ℂ) *
          partialCoordComplex
            (partialCoordComplex (coherentStateFun g ξ y) j.succ) j.succ x⟫_ℂ) volume ∧
      (∫ x, ⟪(coherentState g ξ y : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x,
        -(↑(Real.exp (2 * x 0)) : ℂ) *
          partialCoordComplex
            (partialCoordComplex (coherentStateFun g ξ y) j.succ) j.succ x⟫_ℂ) =
        ↑(Real.exp (2 * y 0) * (ξ j.succ) ^ 2 * windowMomentC3 g +
          Real.exp (2 * y 0) * ∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2) := by
    intro j
    have hae : (fun x ↦ ⟪(coherentState g ξ y : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x,
        -(↑(Real.exp (2 * x 0)) : ℂ) *
          partialCoordComplex
            (partialCoordComplex (coherentStateFun g ξ y) j.succ) j.succ x⟫_ℂ) =ᵐ[volume]
        fun x ↦
          ↑(Real.exp (2 * y 0) * (ξ j.succ) ^ 2) *
            (↑(Real.exp (2 * (x - y) 0) * g (x - y) ^ 2) : ℂ) -
          (2 * Complex.I * ↑(ξ j.succ) * ↑(Real.exp (2 * y 0))) *
            (↑(Real.exp (2 * (x - y) 0) * (partialCoord g j.succ (x - y) * g (x - y))) : ℂ) -
          ↑(Real.exp (2 * y 0)) *
            (↑(Real.exp (2 * (x - y) 0) *
              (partialCoord (partialCoord g j.succ) j.succ (x - y) * g (x - y))) : ℂ) := by
      filter_upwards [coeFn_coherentState g ξ y] with x hx
      rw [RCLike.inner_apply, hx, partialCoordComplex_second_coherentStateFun,
        coherentStateFun_apply, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, Complex.conj_ofReal, exp0_split x y]
      have hexpC : Complex.exp (-Complex.I * ↑⟪ξ, x⟫_ℝ) *
          Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) = 1 := by
        rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]
      calc (-(↑(Real.exp (2 * y 0)) * ↑(Real.exp (2 * (x - y) 0))) *
            (-(↑(ξ j.succ) ^ 2) * (Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(g (x - y))) +
              2 * Complex.I * ↑(ξ j.succ) * Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) *
                ↑(partialCoord g j.succ (x - y)) +
              Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) *
                ↑(partialCoord (partialCoord g j.succ) j.succ (x - y)))) *
            (Complex.exp (-Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(g (x - y)))
          = (Complex.exp (-Complex.I * ↑⟪ξ, x⟫_ℝ) * Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ)) *
              (↑(Real.exp (2 * y 0)) * ↑(ξ j.succ) ^ 2 *
                (↑(Real.exp (2 * (x - y) 0)) * ↑(g (x - y)) ^ 2) -
              2 * Complex.I * ↑(ξ j.succ) * ↑(Real.exp (2 * y 0)) *
                (↑(Real.exp (2 * (x - y) 0)) *
                  (↑(partialCoord g j.succ (x - y)) * ↑(g (x - y)))) -
              ↑(Real.exp (2 * y 0)) * (↑(Real.exp (2 * (x - y) 0)) *
                (↑(partialCoord (partialCoord g j.succ) j.succ (x - y)) * ↑(g (x - y))))) := by
            ring
        _ = _ := by rw [hexpC, one_mul]
    have hsupp_dg := hasCompactSupport_partialCoord g.compactSupport j.succ
    have hcont_d1 := (contDiff_partialCoord hg1 j.succ).continuous
    have hcont_d2 := (contDiff_partialCoord (contDiff_partialCoord hg2 j.succ) j.succ).continuous
    let f1 : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun x ↦
      ↑(Real.exp (2 * y 0) * (ξ j.succ) ^ 2) *
        (↑(Real.exp (2 * (x - y) 0) * g (x - y) ^ 2) : ℂ)
    let f2 : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun x ↦
      (2 * Complex.I * ↑(ξ j.succ) * ↑(Real.exp (2 * y 0))) *
        (↑(Real.exp (2 * (x - y) 0) * (partialCoord g j.succ (x - y) * g (x - y))) : ℂ)
    let f3 : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun x ↦
      ↑(Real.exp (2 * y 0)) * (↑(Real.exp (2 * (x - y) 0) *
        (partialCoord (partialCoord g j.succ) j.succ (x - y) * g (x - y))) : ℂ)
    have hi1 : Integrable f1 volume :=
      ((Complex.ofRealCLM.integrable_comp (integrable_exp0_mul_compact
        (by fun_prop : Continuous fun z ↦ g z ^ 2)
        (g.compactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)))).comp_sub_right
          y).const_mul _
    have hi2 : Integrable f2 volume :=
      ((Complex.ofRealCLM.integrable_comp (integrable_exp0_mul_compact
        (by fun_prop : Continuous fun z ↦ partialCoord g j.succ z * g z)
        hsupp_dg.mul_right)).comp_sub_right y).const_mul _
    have hi3 : Integrable f3 volume :=
      ((Complex.ofRealCLM.integrable_comp (integrable_exp0_mul_compact
        (by fun_prop : Continuous fun z ↦ partialCoord (partialCoord g j.succ) j.succ z * g z)
        (hasCompactSupport_partialCoord hsupp_dg j.succ).mul_right)).comp_sub_right
          y).const_mul _
    have hi12 : Integrable (fun a ↦ f1 a - f2 a) volume := hi1.sub hi2
    refine ⟨(hi12.sub hi3).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_sub hi12 hi3, integral_sub hi1 hi2]
    have hsupp_g2 : HasCompactSupport (fun z ↦ g z ^ 2) :=
      g.compactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      integral_ofReal_exp0_sub_right (by fun_prop) hsupp_g2 y,
      integral_ofReal_exp0_sub_right
        (by fun_prop : Continuous fun z ↦ partialCoord g j.succ z * g z) hsupp_dg.mul_right y,
      integral_ofReal_exp0_sub_right
        (by fun_prop : Continuous fun z ↦ partialCoord (partialCoord g j.succ) j.succ z * g z)
        (hasCompactSupport_partialCoord hsupp_dg j.succ).mul_right y,
      integral_exp_partialCoord_mul_self_eq_zero g j,
      integral_exp_partialCoord_second_mul_self g j]
    rw [windowMomentC3_def]
    simp only [Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg]; ring
  rw [L2.inner_def]
  have hae_main : (fun x ↦ ⟪(coherentState g ξ y : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x,
      (hyperbolicCoherentLp g ξ y : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x⟫_ℂ) =ᵐ[volume]
      fun x ↦ ⟪(coherentState g ξ y : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x,
        -(coordSecondDerivLp g ξ y 0 : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x⟫_ℂ +
        ∑ j : Fin n, ⟪(coherentState g ξ y : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x,
          -(↑(Real.exp (2 * x 0)) : ℂ) *
            partialCoordComplex
              (partialCoordComplex (coherentStateFun g ξ y) j.succ) j.succ x⟫_ℂ := by
    filter_upwards [(memLp_hyperbolicCoherentFun g ξ y).coeFn_toLp,
      (memLp_coordSecondDerivFun g ξ y 0).coeFn_toLp] with x h1 h3
    dsimp only [hyperbolicCoherentLp]; simp_rw [coordSecondDerivLp_def]
    rw [h1, h3, hyperbolicCoherentFun, sub_eq_add_neg, inner_add_right,
      ← Finset.sum_neg_distrib, inner_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [RCLike.inner_apply]
  have hint_0 : Integrable (fun x ↦ ⟪(coherentState g ξ y : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x,
      -(coordSecondDerivLp g ξ y 0 : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x⟫_ℂ) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (coherentState g ξ y) (-coordSecondDerivLp g ξ y 0)).congr
      ((Lp.coeFn_neg (coordSecondDerivLp g ξ y 0)).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.neg_apply])
  have hint_0_eq : (∫ x, ⟪(coherentState g ξ y : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x,
      -(coordSecondDerivLp g ξ y 0 : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x⟫_ℂ) =
      ⟪coherentState g ξ y, -coordSecondDerivLp g ξ y 0⟫_ℂ := by
    rw [L2.inner_def]
    exact integral_congr_ae
      ((Lp.coeFn_neg (coordSecondDerivLp g ξ y 0)).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.neg_apply])
  rw [integral_congr_ae hae_main,
    integral_add hint_0 (integrable_finset_sum_aux _ fun j _ ↦ (hj_inner j).1),
    hint_0_eq, inner_coherentState_neg_coordSecondDeriv g ξ y 0,
    integral_finset_sum_aux _ fun j _ ↦ (hj_inner j).1]
  simp_rw [(hj_inner _).2, ← Complex.ofReal_sum, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [windowMomentC1_def, windowMomentC2_def]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]; ring

end HyperbolicCoherentSymbol


end Papers.arxiv_2406_16657
