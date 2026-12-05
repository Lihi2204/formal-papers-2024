module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younes Belkouchi, Jean-Christophe Pesquet,
   Audrey Repetti, Hugues Talbot, "Learning truly monotone operators with applications to
   nonlinear inverse problems", arXiv:2404.00390 (v1), https://arxiv.org/abs/2404.00390v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2404_00390.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Measurement Models, Saturation Operator, and Smoothed Total Variation

Analytic and monotonicity properties of the saturation function, nonlinear and linearized
measurement operators, least-squares symmetrizations, and smoothed total variation regularization
for Belkouchi, Pesquet, Repetti, and Talbot, *Learning truly monotone operators with applications
to nonlinear inverse problems* (`arXiv:2404.00390v1`), proved under standard Lean axioms.

## Main declarations

- Saturation function & measurement models:
  `Papers.arxiv_2404_00390.saturationScalar_half`,
  `Papers.arxiv_2404_00390.hasDerivAt_saturationScalar`,
  `Papers.arxiv_2404_00390.deriv_saturationScalar_half`,
  `Papers.arxiv_2404_00390.saturationScalar_mem_Ioo`,
  `Papers.arxiv_2404_00390.strictMono_saturationScalar`,
  `Papers.arxiv_2404_00390.monotone_saturationScalar`,
  `Papers.arxiv_2404_00390.continuous_saturationScalar`,
  `Papers.arxiv_2404_00390.continuous_saturationOp`,
  `Papers.arxiv_2404_00390.isMonotoneOperator_saturationOp`,
  `Papers.arxiv_2404_00390.continuous_measurementOp`,
  `Papers.arxiv_2404_00390.measurementAff_eq_measurementLin_of_one`.
- Monotonicity of least-squares models, PSD sufficient conditions, and counterexamples:
  `Papers.arxiv_2404_00390.isMonotoneOperator_adjoint_comp`,
  `Papers.arxiv_2404_00390.isMonotoneOperator_adjoint_comp_self`,
  `Papers.arxiv_2404_00390.isMonotoneOperator_adjoint_comp_saturationOp`,
  `Papers.arxiv_2404_00390.isMonotoneOperator_measurementLin_adjoint_comp_measurementOp_one`,
  `Papers.arxiv_2404_00390.isMonotoneOperator_measurementLin_of_posSemidef`,
  `Papers.arxiv_2404_00390.isMonotoneOperator_measurementAff_of_posSemidef`,
  `Papers.arxiv_2404_00390.exists_nonmonotone_measurement_models`.
- Smoothed total variation regularization & gradient erratum counterexample:
  `Papers.arxiv_2404_00390.convexOn_smoothTV`,
  `Papers.arxiv_2404_00390.hasGradientAt_smoothTV_repaired`,
  `Papers.arxiv_2404_00390.gradient_smoothTV_eq_repaired`,
  `Papers.arxiv_2404_00390.differentiable_smoothTV`,
  `Papers.arxiv_2404_00390.continuous_smoothTVGradRepaired`,
  `Papers.arxiv_2404_00390.isMonotoneOperator_smoothTVGradRepaired`,
  `Papers.arxiv_2404_00390.smoothTVGradPaper_ne_gradient_counterexample`.

## Source correspondence

Corresponds to `arXiv:2404.00390v1` (`main_learning_monotone.tex`):
- Appendix A (`\label{Sec:SaturationFunction}`, `\eqref{e:SaturationUpsilonDef}`) & Section 4.1
  (`\eqref{e:generalF}`, `\eqref{e:generalFaff}`, `\eqref{e:generalFlinear}`):
  `saturationScalar_half`, `hasDerivAt_saturationScalar`, `deriv_saturationScalar_half`,
  `saturationScalar_mem_Ioo`, `strictMono_saturationScalar`, `monotone_saturationScalar`,
  `continuous_saturationScalar`, `continuous_saturationOp`, `isMonotoneOperator_saturationOp`,
  `continuous_measurementOp`, `measurementAff_eq_measurementLin_of_one`.
- Section 4.2, Remark 4.3(ii), and Table 1:
  `isMonotoneOperator_adjoint_comp`, `isMonotoneOperator_adjoint_comp_self`,
  `isMonotoneOperator_adjoint_comp_saturationOp`,
  `isMonotoneOperator_measurementLin_adjoint_comp_measurementOp_one`,
  `isMonotoneOperator_measurementLin_of_posSemidef`,
  `isMonotoneOperator_measurementAff_of_posSemidef`, `exists_nonmonotone_measurement_models`.
- Appendix C:
  `convexOn_smoothTV`, `hasGradientAt_smoothTV_repaired`, `gradient_smoothTV_eq_repaired`,
  `differentiable_smoothTV`, `continuous_smoothTVGradRepaired`,
  `isMonotoneOperator_smoothTVGradRepaired`, `smoothTVGradPaper_ne_gradient_counterexample`.

## Formalization Notes

Appendix C (`main_learning_monotone.tex:2307`) prints the smoothed TV gradient with the
normalization factor $\sqrt{[\nabla_h x]_i^2 + [\nabla_v x]_i^2 + \varepsilon}$ outside the
adjoint operators (`smoothTVGradPaper`). `hasGradientAt_smoothTV_repaired` establishes the exact
gradient `smoothTVGradRepaired`, and `smoothTVGradPaper_ne_gradient_counterexample` exhibits a
concrete forward-difference counterexample on `EuclideanSpace ℝ (Fin 2)` where the printed
expression differs from the true gradient.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2404_00390

/-! ### Saturation Function and Measurement Models -/

section SaturationAndMeasurements

private theorem hasDerivAt_tanh (u : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh u ^ 2) u := by
  have hdiv :
      HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
        ((Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u) / Real.cosh u ^ 2) u :=
    (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
  have hfun : (fun t ↦ Real.sinh t / Real.cosh t) = Real.tanh := by
    ext t
    exact (Real.tanh_eq_sinh_div_cosh t).symm
  rw [hfun] at hdiv
  convert hdiv using 1
  have hsq := Real.cosh_sq_sub_sinh_sq u
  have hnum : Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u = 1 := by
    nlinarith
  rw [hnum]

/-- The scalar saturation function fixes the midpoint `1 / 2`. -/
theorem saturationScalar_half (δ : ℝ) : saturationScalar δ (1 / 2) = 1 / 2 := by
  rw [saturationScalar_def]
  have h0 : δ * (2 * (1 / 2 : ℝ) - 1) = 0 := by ring
  rw [h0, Real.tanh_zero]
  norm_num

/-- Derivative of the scalar saturation function at any real point. -/
theorem hasDerivAt_saturationScalar (δ x : ℝ) :
    HasDerivAt (saturationScalar δ) (δ / Real.cosh (δ * (2 * x - 1)) ^ 2) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ δ * (2 * t - 1)) (δ * 2) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) (2 * 1) x :=
      ((hasDerivAt_id x).const_mul 2).sub_const 1
    simpa [mul_one] using h1.const_mul δ
  have htanh :
      HasDerivAt (fun t : ℝ ↦ Real.tanh (δ * (2 * t - 1)))
        (1 / Real.cosh (δ * (2 * x - 1)) ^ 2 * (δ * 2)) x := by
    simpa [Function.comp_def] using (hasDerivAt_tanh (δ * (2 * x - 1))).comp x hlin
  have hsat :
      HasDerivAt (fun t : ℝ ↦ (Real.tanh (δ * (2 * t - 1)) + 1) / 2)
        ((1 / Real.cosh (δ * (2 * x - 1)) ^ 2 * (δ * 2)) / 2) x :=
    (htanh.add_const 1).div_const 2
  have hfun : (fun t : ℝ ↦ (Real.tanh (δ * (2 * t - 1)) + 1) / 2) = saturationScalar δ := by
    ext t
    exact (saturationScalar_def δ t).symm
  rw [hfun] at hsat
  convert hsat using 1
  ring

/-- The derivative of `saturationScalar δ` at `1 / 2` equals `δ`, matching the slope of the
first-order affine approximation. -/
theorem deriv_saturationScalar_half (δ : ℝ) :
    deriv (saturationScalar δ) (1 / 2) = δ := by
  rw [(hasDerivAt_saturationScalar δ (1 / 2)).deriv]
  have h0 : δ * (2 * (1 / 2 : ℝ) - 1) = 0 := by ring
  rw [h0, Real.cosh_zero]
  norm_num

/-- The scalar saturation function maps `ℝ` strictly into the open unit interval `(0, 1)`. -/
theorem saturationScalar_mem_Ioo (δ x : ℝ) :
    saturationScalar δ x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [saturationScalar_def, Real.tanh_eq_sinh_div_cosh]
  set u : ℝ := δ * (2 * x - 1)
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  have hsq : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  have hlt : Real.sinh u < Real.cosh u := by
    by_contra h
    push Not at h
    nlinarith
  have hgt : -Real.cosh u < Real.sinh u := by
    by_contra h
    push Not at h
    nlinarith
  have ht1 : Real.sinh u / Real.cosh u < 1 := (div_lt_one hc).mpr hlt
  have ht2 : -1 < Real.sinh u / Real.cosh u := by
    rw [lt_div_iff₀ hc]
    linarith
  constructor <;> linarith

/-- For positive scaling parameter `δ > 0`, `saturationScalar δ` is strictly increasing. -/
theorem strictMono_saturationScalar {δ : ℝ} (hδ : 0 < δ) :
    StrictMono (saturationScalar δ) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_saturationScalar δ x).deriv]
  exact div_pos hδ (sq_pos_of_pos (Real.cosh_pos _))

/-- For nonnegative scaling parameter `δ ≥ 0`, `saturationScalar δ` is monotone nondecreasing. -/
theorem monotone_saturationScalar {δ : ℝ} (hδ : 0 ≤ δ) :
    Monotone (saturationScalar δ) := by
  rcases hδ.eq_or_lt with rfl | hpos
  · intro x y _
    simp [saturationScalar_def]
  · exact (strictMono_saturationScalar hpos).monotone

/-- The scalar saturation function is continuous for every `δ : ℝ`. -/
theorem continuous_saturationScalar (δ : ℝ) : Continuous (saturationScalar δ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_saturationScalar δ x).continuousAt

/-- The coordinatewise saturation operator is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_saturationOp {n : ℕ} (δ : ℝ) :
    Continuous (saturationOp (n := n) δ) := by
  have hfun :
      saturationOp (n := n) δ =
        fun x ↦ WithLp.toLp 2 fun i : Fin n ↦ saturationScalar δ (x.ofLp i) := by
    ext x i
    rfl
  rw [hfun]
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (continuous_saturationScalar δ).comp (PiLp.continuous_apply 2 _ i))

/-- For nonnegative `δ ≥ 0`, the coordinatewise saturation operator is monotone on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isMonotoneOperator_saturationOp {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    IsMonotoneOperator (saturationOp (n := n) δ) := by
  rw [isMonotoneOperator_iff]
  intro x y
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [PiLp.sub_apply, saturationOp_apply, Real.inner_apply]
  rcases le_total (x.ofLp i) (y.ofLp i) with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (monotone_saturationScalar hδ hxy)) (sub_nonpos.mpr hxy)
  · exact mul_nonneg
      (sub_nonneg.mpr (monotone_saturationScalar hδ hyx)) (sub_nonneg.mpr hyx)

/-- The nonlinear composite measurement operator is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_measurementOp {n K : ℕ} (δ : ℝ)
    (L : Fin K → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Continuous (measurementOp δ L) := by
  have hfun :
      measurementOp δ L =
        fun x ↦ (1 / (K : ℝ)) • ∑ k : Fin K, saturationOp δ (L k x) := by
    ext x i
    rfl
  rw [hfun]
  have hsum : ∀ s : Finset (Fin K), Continuous (fun x ↦ ∑ k ∈ s, saturationOp δ (L k x)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      have hterm : Continuous (fun x ↦ saturationOp δ (L a x)) :=
        (continuous_saturationOp δ).comp (L a).continuous
      simpa only [Finset.sum_cons, Pi.add_def] using hterm.add ih
  exact (hsum Finset.univ).const_smul (1 / (K : ℝ))

/-- When `δ = 1`, the affine approximation introduces no bias and coincides with the linear
approximation. -/
theorem measurementAff_eq_measurementLin_of_one {n K : ℕ}
    (L : Fin K → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    measurementAff 1 L x = measurementLin 1 L x := by
  ext i
  simp [measurementAff_def]

end SaturationAndMeasurements

/-! ### Least-Squares Monotonicity, PSD Conditions, and Non-Monotonicity Counterexample -/

section MonotonicityOfModels

/-- Pre- and post-composing a monotone operator with a continuous linear map and its adjoint
preserves monotonicity. -/
theorem isMonotoneOperator_adjoint_comp {n : ℕ}
    (L₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hT : IsMonotoneOperator T) :
    IsMonotoneOperator (fun x ↦ L₁.adjoint (T (L₁ x))) := by
  rw [isMonotoneOperator_iff] at hT ⊢
  intro x y
  rw [← map_sub, ContinuousLinearMap.adjoint_inner_left, map_sub]
  exact hT (L₁ x) (L₁ y)

/-- For any continuous linear operator `Flin`, the symmetrized least-squares linear operator
`x ↦ Flin.adjoint (Flin x)` is monotone. -/
theorem isMonotoneOperator_adjoint_comp_self {n : ℕ}
    (Flin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsMonotoneOperator (fun x ↦ Flin.adjoint (Flin x)) := by
  refine isMonotoneOperator_adjoint_comp (T := id) Flin ?_
  rw [isMonotoneOperator_iff]
  intro x y
  exact real_inner_self_nonneg

/-- For `δ ≥ 0` and any continuous linear map `L₁`, the composite operator
`x ↦ L₁.adjoint (saturationOp δ (L₁ x))` is monotone. -/
theorem isMonotoneOperator_adjoint_comp_saturationOp {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (L₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsMonotoneOperator (fun x ↦ L₁.adjoint (saturationOp δ (L₁ x))) :=
  isMonotoneOperator_adjoint_comp L₁ (isMonotoneOperator_saturationOp hδ)

/-- In the single-kernel case `K = 1` with `δ ≥ 0`, the least-squares composite operator
`x ↦ (measurementLin δ L).adjoint (measurementOp δ L x)` is monotone. -/
theorem isMonotoneOperator_measurementLin_adjoint_comp_measurementOp_one {n : ℕ}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (L : Fin 1 → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsMonotoneOperator (fun x ↦ (measurementLin δ L).adjoint (measurementOp δ L x)) := by
  have hlin : measurementLin δ L = δ • L 0 := by
    ext x i
    simp [measurementLin_apply]
  have hop : ∀ x, measurementOp δ L x = saturationOp δ (L 0 x) := by
    intro x
    simp [measurementOp_def]
  have hbase :=
    isMonotoneOperator_iff.mp (isMonotoneOperator_adjoint_comp_saturationOp hδ (L 0))
  rw [isMonotoneOperator_iff]
  intro x y
  rw [hlin, hop x, hop y, map_smul]
  simp only [smul_apply, ← smul_sub, real_inner_smul_left]
  exact mul_nonneg hδ (hbase x y)

/-- If `δ ≥ 0` and every linear filter `L k` is positive semidefinite, then the linear
approximation `measurementLin δ L` is monotone. -/
theorem isMonotoneOperator_measurementLin_of_posSemidef {n K : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (L : Fin K → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : ∀ k, ∀ x, 0 ≤ ⟪x, L k x⟫_ℝ) :
    IsMonotoneOperator (measurementLin δ L) := by
  rw [isMonotoneOperator_iff]
  intro x y
  rw [← map_sub, measurementLin_apply, real_inner_smul_left, sum_inner]
  refine mul_nonneg (div_nonneg hδ (Nat.cast_nonneg K)) ?_
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [real_inner_comm]
  exact hL k (x - y)

/-- If `δ ≥ 0` and every linear filter `L k` is positive semidefinite, then the affine
approximation `measurementAff δ L` is monotone. -/
theorem isMonotoneOperator_measurementAff_of_posSemidef {n K : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (L : Fin K → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : ∀ k, ∀ x, 0 ≤ ⟪x, L k x⟫_ℝ) :
    IsMonotoneOperator (measurementAff δ L) := by
  have hlin := isMonotoneOperator_iff.mp (isMonotoneOperator_measurementLin_of_posSemidef hδ L hL)
  rw [isMonotoneOperator_iff]
  intro x y
  simpa only [measurementAff_def, add_sub_add_right_eq_sub] using hlin x y

/-- Non-monotonicity counterexample: there exists an entrywise nonnegative, row-sum-`1`
continuous linear swap operator `L₀` on `EuclideanSpace ℝ (Fin 2)` for which `measurementOp`,
`measurementLin`, and `measurementAff` (with `K = 1`, `δ = 1`) all fail to be monotone. -/
theorem exists_nonmonotone_measurement_models :
    ∃ L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ i j, 0 ≤ jacobianMatrix L₀ i j) ∧
      (∀ i, ∑ j, jacobianMatrix L₀ i j = 1) ∧
      ¬ IsMonotoneOperator (measurementOp (1 : ℝ) (fun _ : Fin 1 ↦ L₀)) ∧
      ¬ IsMonotoneOperator (measurementLin (1 : ℝ) (fun _ : Fin 1 ↦ L₀)) ∧
      ¬ IsMonotoneOperator (measurementAff (1 : ℝ) (fun _ : Fin 1 ↦ L₀)) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i ↦ if i = 0 then p₁ else p₀)
  have hL₀_apply : ∀ z : EuclideanSpace ℝ (Fin 2),
      (L₀ z).ofLp 0 = z.ofLp 1 ∧ (L₀ z).ofLp 1 = z.ofLp 0 := by
    intro z
    constructor <;> simp [L₀, e, p₀, p₁]
  have hjac : ∀ i j : Fin 2, jacobianMatrix L₀ i j = if i = j then 0 else 1 := by
    intro i j
    rw [jacobianMatrix_def, LinearMap.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
    fin_cases i <;> fin_cases j <;>
      simp [(hL₀_apply _).1, (hL₀_apply _).2, EuclideanSpace.basisFun_apply]
  have hnonneg : ∀ i j : Fin 2, 0 ≤ jacobianMatrix L₀ i j := by
    intro i j
    rw [hjac i j]
    split_ifs <;> norm_num
  have hrowsum : ∀ i : Fin 2, ∑ j : Fin 2, jacobianMatrix L₀ i j = 1 := by
    intro i
    simp only [Fin.sum_univ_two, hjac]
    fin_cases i <;> norm_num
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hLx : (L₀ x).ofLp 0 = 0 ∧ (L₀ x).ofLp 1 = 1 := by
    simpa [x] using hL₀_apply x
  have hLy : (L₀ y).ofLp 0 = 1 ∧ (L₀ y).ofLp 1 = 0 := by
    simpa [y] using hL₀_apply y
  have hnot_op : ¬ IsMonotoneOperator (measurementOp (1 : ℝ) (fun _ : Fin 1 ↦ L₀)) := by
    intro hmono
    have hineq := (isMonotoneOperator_iff.mp hmono) x y
    have hlt : saturationScalar 1 0 < saturationScalar 1 1 :=
      strictMono_saturationScalar one_pos zero_lt_one
    have heval :
        ⟪measurementOp (1 : ℝ) (fun _ : Fin 1 ↦ L₀) x -
          measurementOp (1 : ℝ) (fun _ : Fin 1 ↦ L₀) y, x - y⟫_ℝ =
          2 * (saturationScalar 1 0 - saturationScalar 1 1) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [measurementOp_def, Fin.sum_univ_one, Nat.cast_one, div_one, one_smul,
        star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, saturationOp_apply,
        hLx.1, hLx.2, hLy.1, hLy.2, x, y, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [heval] at hineq
    linarith
  have hnot_lin : ¬ IsMonotoneOperator (measurementLin (1 : ℝ) (fun _ : Fin 1 ↦ L₀)) := by
    intro hmono
    have hineq := (isMonotoneOperator_iff.mp hmono) x y
    have heval :
        ⟪measurementLin (1 : ℝ) (fun _ : Fin 1 ↦ L₀) x -
          measurementLin (1 : ℝ) (fun _ : Fin 1 ↦ L₀) y, x - y⟫_ℝ = -2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [measurementLin_apply, Fin.sum_univ_one, Nat.cast_one, div_one, one_smul,
        star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply,
        hLx.1, hLx.2, hLy.1, hLy.2, x, y, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [heval] at hineq
    linarith
  have hnot_aff : ¬ IsMonotoneOperator (measurementAff (1 : ℝ) (fun _ : Fin 1 ↦ L₀)) := by
    intro hmono
    apply hnot_lin
    rw [isMonotoneOperator_iff] at hmono ⊢
    intro u v
    simpa only [measurementAff_eq_measurementLin_of_one] using hmono u v
  exact ⟨L₀, hnonneg, hrowsum, hnot_op, hnot_lin, hnot_aff⟩

end MonotonicityOfModels

/-! ### Smoothed Total Variation Regularization and Gradient Erratum Counterexample -/

section SmoothTV

private theorem norm_triple_eq_sqrt (a b c : ℝ) (hc : 0 ≤ c) :
    ‖(WithLp.toLp 2 ![a, b, Real.sqrt c] : EuclideanSpace ℝ (Fin 3))‖ =
      Real.sqrt (a ^ 2 + b ^ 2 + c) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, Real.sq_sqrt hc]

/-- The smoothed total variation functional `smoothTV Dh Dv ε` is convex on
`EuclideanSpace ℝ (Fin n)` for every `ε ≥ 0`. -/
theorem convexOn_smoothTV {n : ℕ}
    (Dh Dv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 ≤ ε) :
    ConvexOn ℝ Set.univ (smoothTV Dh Dv ε) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smoothTV_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let u : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![(Dh x).ofLp i, (Dv x).ofLp i, Real.sqrt ε]
  let v : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![(Dh y).ofLp i, (Dv y).ofLp i, Real.sqrt ε]
  have hcomb :
      a • u + b • v =
        WithLp.toLp 2 ![(Dh (a • x + b • y)).ofLp i, (Dv (a • x + b • y)).ofLp i,
          Real.sqrt ε] := by
    ext j
    fin_cases j
    · simp [u, v, map_add, map_smul]
    · simp [u, v, map_add, map_smul]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, v]
      change a * Real.sqrt ε + b * Real.sqrt ε = Real.sqrt ε
      calc
        a * Real.sqrt ε + b * Real.sqrt ε = (a + b) * Real.sqrt ε := by ring
        _ = Real.sqrt ε := by rw [hab, one_mul]
  have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
    calc
      ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
      _ = ‖a‖ * ‖u‖ + ‖b‖ * ‖v‖ := by rw [norm_smul, norm_smul]
      _ = a * ‖u‖ + b * ‖v‖ := by
        rw [Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rw [hcomb, norm_triple_eq_sqrt _ _ ε hε, norm_triple_eq_sqrt _ _ ε hε,
    norm_triple_eq_sqrt _ _ ε hε] at htri
  exact htri

/-- Exact gradient of the smoothed total variation functional `smoothTV Dh Dv ε` for `ε > 0`. -/
theorem hasGradientAt_smoothTV_repaired {n : ℕ}
    (Dh Dv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (smoothTV Dh Dv ε) (smoothTVGradRepaired Dh Dv ε x) x := by
  rw [PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL]
  let proj : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  let q : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i z ↦ (Dh z).ofLp i ^ 2 + (Dv z).ofLp i ^ 2 + ε
  let dq : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun i ↦ (2 * (Dh x).ofLp i) • ((proj i).comp Dh) +
      (2 * (Dv x).ofLp i) • ((proj i).comp Dv)
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun z ↦ Real.sqrt (q i z))
        ((1 / (2 * Real.sqrt (q i x))) • dq i) x := by
    intro i
    have hdh : HasFDerivAt (fun z ↦ (Dh z).ofLp i) ((proj i).comp Dh) x :=
      ((proj i).comp Dh).hasFDerivAt
    have hdv : HasFDerivAt (fun z ↦ (Dv z).ofLp i) ((proj i).comp Dv) x :=
      ((proj i).comp Dv).hasFDerivAt
    have hdh2 : HasFDerivAt (fun z ↦ (Dh z).ofLp i ^ 2)
        ((2 * (Dh x).ofLp i) • ((proj i).comp Dh)) x := by
      have hp := (hasDerivAt_pow 2 ((Dh x).ofLp i)).comp_hasFDerivAt x hdh
      simpa [Function.comp_def, Nat.cast_ofNat, pow_one] using hp
    have hdv2 : HasFDerivAt (fun z ↦ (Dv z).ofLp i ^ 2)
        ((2 * (Dv x).ofLp i) • ((proj i).comp Dv)) x := by
      have hp := (hasDerivAt_pow 2 ((Dv x).ofLp i)).comp_hasFDerivAt x hdv
      simpa [Function.comp_def, Nat.cast_ofNat, pow_one] using hp
    have hq : HasFDerivAt (q i) (dq i) x := (hdh2.add hdv2).add_const ε
    have hq_pos : 0 < q i x := by
      dsimp only [q]
      positivity
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (q i x))) (q i x) :=
      Real.hasDerivAt_sqrt hq_pos.ne'
    simpa [Function.comp_def] using hsqrt.comp_hasFDerivAt x hq
  have hsum :
      HasFDerivAt (smoothTV Dh Dv ε)
        (∑ i : Fin n, (1 / (2 * Real.sqrt (q i x))) • dq i) x := by
    have hfun : smoothTV Dh Dv ε = fun z ↦ ∑ i : Fin n, Real.sqrt (q i z) := by
      ext z
      rfl
    rw [hfun]
    exact HasFDerivAt.fun_sum fun i _ ↦ hterm i
  convert hsum using 1
  ext v
  simp only [innerSL_apply_apply, smoothTVGradRepaired_def, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, sum_apply, smul_apply, PiLp.inner_apply,
    Real.inner_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hq_pos : 0 < q i x := by
    dsimp only [q]
    positivity
  have hsqrt_ne : Real.sqrt (q i x) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
  dsimp only [dq, proj, q]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_eq_mul]
  field_simp [hsqrt_ne]

/-- The gradient of `smoothTV Dh Dv ε` equals `smoothTVGradRepaired Dh Dv ε` everywhere for
`ε > 0`. -/
theorem gradient_smoothTV_eq_repaired {n : ℕ}
    (Dh Dv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (smoothTV Dh Dv ε) x = smoothTVGradRepaired Dh Dv ε x :=
  (hasGradientAt_smoothTV_repaired Dh Dv hε x).gradient

/-- The smoothed total variation functional `smoothTV Dh Dv ε` is everywhere Fréchet
differentiable for `ε > 0`. -/
theorem differentiable_smoothTV {n : ℕ}
    (Dh Dv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    Differentiable ℝ (smoothTV Dh Dv ε) :=
  fun x ↦ (hasGradientAt_smoothTV_repaired Dh Dv hε x).differentiableAt

/-- The exact gradient `smoothTVGradRepaired Dh Dv ε` is continuous on
`EuclideanSpace ℝ (Fin n)` for `ε > 0`. -/
theorem continuous_smoothTVGradRepaired {n : ℕ}
    (Dh Dv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    Continuous (smoothTVGradRepaired Dh Dv ε) := by
  have hdenom : ∀ i : Fin n,
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 + ε)) := by
    intro i
    have hdh : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (Dh x).ofLp i) :=
      (PiLp.continuous_apply 2 _ i).comp Dh.continuous
    have hdv : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (Dv x).ofLp i) :=
      (PiLp.continuous_apply 2 _ i).comp Dv.continuous
    exact Real.continuous_sqrt.comp (((hdh.pow 2).add (hdv.pow 2)).add continuous_const)
  have hdenom_ne : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)),
      Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 + ε) ≠ 0 := by
    intro i x
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hfun :
      smoothTVGradRepaired Dh Dv ε =
        fun x ↦
          Dh.adjoint (WithLp.toLp 2 fun i : Fin n ↦
              (Dh x).ofLp i / Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 + ε)) +
            Dv.adjoint (WithLp.toLp 2 fun i : Fin n ↦
              (Dv x).ofLp i / Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 + ε)) := by
    ext x i
    rfl
  rw [hfun]
  have hpartH :
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        Dh.adjoint (WithLp.toLp 2 fun i : Fin n ↦
          (Dh x).ofLp i / Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 + ε))) :=
    Dh.adjoint.continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      ((PiLp.continuous_apply 2 _ i).comp Dh.continuous).div (hdenom i) (hdenom_ne i)))
  have hpartV :
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        Dv.adjoint (WithLp.toLp 2 fun i : Fin n ↦
          (Dv x).ofLp i / Real.sqrt ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 + ε))) :=
    Dv.adjoint.continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      ((PiLp.continuous_apply 2 _ i).comp Dv.continuous).div (hdenom i) (hdenom_ne i)))
  exact hpartH.add hpartV

/-- The exact gradient `smoothTVGradRepaired Dh Dv ε` is a monotone operator on
`EuclideanSpace ℝ (Fin n)` for `ε > 0`. -/
theorem isMonotoneOperator_smoothTVGradRepaired {n : ℕ}
    (Dh Dv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    IsMonotoneOperator (smoothTVGradRepaired Dh Dv ε) := by
  rw [isMonotoneOperator_iff]
  intro x y
  have hmono :=
    (PaperLib.Optimization.FirstOrder.convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      (fun z _ ↦ hasGradientAt_smoothTV_repaired Dh Dv hε z)).mp
      (convexOn_smoothTV Dh Dv hε.le)
  exact hmono y (Set.mem_univ y) x (Set.mem_univ x)

/-- Counterexample showing that the printed gradient expression `smoothTVGradPaper` disagrees
with the exact gradient of `smoothTV` on a two-pixel forward-difference operator with `Dv = 0`
and `ε = 1`. -/
theorem smoothTVGradPaper_ne_gradient_counterexample :
    ∃ (Dh : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      (∀ z, (Dh z).ofLp 0 = z.ofLp 0 - z.ofLp 1 ∧ (Dh z).ofLp 1 = 0) ∧
      x = WithLp.toLp 2 ![(1 : ℝ), 0] ∧
      gradient (smoothTV Dh 0 1) x = WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)] ∧
      smoothTVGradPaper Dh 0 1 x = WithLp.toLp 2 ![1 / Real.sqrt 2, -1] ∧
      smoothTVGradPaper Dh 0 1 x ≠ gradient (smoothTV Dh 0 1) x := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let Dh : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    e.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ if i = 0 then p₀ - p₁ else 0)
  have hDh_apply : ∀ z : EuclideanSpace ℝ (Fin 2),
      (Dh z).ofLp 0 = z.ofLp 0 - z.ofLp 1 ∧ (Dh z).ofLp 1 = 0 := by
    intro z
    constructor <;> simp [Dh, e, p₀, p₁]
  have hDh_adj : ∀ y : EuclideanSpace ℝ (Fin 2),
      (Dh.adjoint y).ofLp 0 = y.ofLp 0 ∧ (Dh.adjoint y).ofLp 1 = -y.ofLp 0 := by
    intro y
    have hvec : Dh.adjoint y = WithLp.toLp 2 ![y.ofLp 0, -y.ofLp 0] := by
      apply ext_inner_right ℝ
      intro v
      rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, (hDh_apply v).1, (hDh_apply v).2,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hvec]
    simp
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hDhx : (Dh x).ofLp 0 = 1 ∧ (Dh x).ofLp 1 = 0 := by
    have h := hDh_apply x
    simpa [x] using h
  have hzero_adj : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).adjoint = 0 :=
    map_zero _
  have hgrad :
      gradient (smoothTV Dh 0 1) x = WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)] := by
    rw [gradient_smoothTV_eq_repaired Dh 0 one_pos x, smoothTVGradRepaired_def]
    simp only [hzero_adj, zero_apply, add_zero]
    ext i
    fin_cases i
    · change (Dh.adjoint _).ofLp 0 = 1 / Real.sqrt 2
      rw [(hDh_adj _).1]
      simp [hDhx.1]
      norm_num
    · change (Dh.adjoint _).ofLp 1 = -(1 / Real.sqrt 2)
      rw [(hDh_adj _).2]
      simp [hDhx.1]
      norm_num
  have hpaper :
      smoothTVGradPaper Dh 0 1 x = WithLp.toLp 2 ![1 / Real.sqrt 2, -1] := by
    ext i
    fin_cases i
    · change (Dh.adjoint (Dh x) +
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).adjoint
            ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x)).ofLp 0 /
          Real.sqrt ((Dh x).ofLp 0 ^ 2 +
            ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x).ofLp 0 ^ 2 + 1) =
        1 / Real.sqrt 2
      simp only [hzero_adj, zero_apply, add_zero, (hDh_adj (Dh x)).1, hDhx.1, PiLp.zero_apply]
      norm_num
    · change (Dh.adjoint (Dh x) +
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).adjoint
            ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x)).ofLp 1 /
          Real.sqrt ((Dh x).ofLp 1 ^ 2 +
            ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x).ofLp 1 ^ 2 + 1) = -1
      simp only [hzero_adj, zero_apply, add_zero, (hDh_adj (Dh x)).2, hDhx.1, hDhx.2,
        PiLp.zero_apply]
      norm_num
  have hne : smoothTVGradPaper Dh 0 1 x ≠ gradient (smoothTV Dh 0 1) x := by
    rw [hpaper, hgrad]
    intro heq
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
    change (-1 : ℝ) = -(1 / Real.sqrt 2) at h1
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hsqrt2_eq : Real.sqrt 2 = 1 := by
      have hdiv : (1 : ℝ) / Real.sqrt 2 = 1 := by linarith
      rw [div_eq_iff hsqrt2_pos.ne'] at hdiv
      linarith
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    rw [hsqrt2_eq] at hsq
    norm_num at hsq
  exact ⟨Dh, x, hDh_apply, rfl, hgrad, hpaper, hne⟩

end SmoothTV

end Papers.arxiv_2404_00390
