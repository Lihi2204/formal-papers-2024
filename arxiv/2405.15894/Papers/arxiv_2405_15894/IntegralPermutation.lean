module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Iutzeler, Edouard Pauwels, Samuel
   Vaiter, "Derivatives of Stochastic Gradient Descent in parametric optimization",
   arXiv:2405.15894 (v1), https://arxiv.org/abs/2405.15894. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2405_15894.Setup

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Calculus.Gradient

/-!
# Integral-Derivative Permutation up to Order Two and Standing-Assumption Counterexample

Justification of permuting Bochner expectation and joint `(x, θ)` derivatives up to order two via
the rescaled auxiliary objective `g(z; ξ) = f(z; ξ) / (‖z - z₀‖² + 1)`, together with a genuine
probability-measure counterexample to the unamended standing-assumption claim from Franck Iutzeler,
Edouard Pauwels, and Samuel Vaiter, *Derivatives of Stochastic Gradient Descent in parametric
optimization* (`arXiv:2405.15894`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_15894.appendixCounterexampleMeasure`,
  `Papers.arxiv_2405_15894.appendixCounterexampleObj`,
  `Papers.arxiv_2405_15894.exists_appendix_permutation_counterexample`: geometric probability
  measure on `ℕ` and sample objective `f(x, θ; n) = (1/2) ‖x‖² + 2ⁿ ‖θ‖²` on `ℝ¹ × ℝ¹` satisfying
  `IsParametricSgdObj Set.univ f 0 1 1`, basepoint integrability at `(0, 0)`, and zero variance at
  `x⋆(θ) = 0`, while `f(x, θ; ·)` and `∇_{(x,θ)} f(x, θ; ·)` fail to be integrable for `θ ≠ 0` and
  `∇²_{(x,θ)} f(x, θ; ·)` fails to be integrable for all `(x, θ)`.
* `Papers.arxiv_2405_15894.rescaledJointObj`,
  `Papers.arxiv_2405_15894.abs_sub_joint_le_of_lipschitz_gradient`,
  `Papers.arxiv_2405_15894.abs_rescaledJointObj_le`,
  `Papers.arxiv_2405_15894.hasGradientAt_rescaledJointObj`,
  `Papers.arxiv_2405_15894.norm_gradient_rescaledJointObj_le`: rescaled auxiliary objective and
  uniform `L¹(P)` domination bounds on convex `Θ`.
* `Papers.arxiv_2405_15894.integrable_obj_of_lipschitz_joint_gradient`,
  `Papers.arxiv_2405_15894.integrable_gradient_joint_of_lipschitz_joint_gradient`,
  `Papers.arxiv_2405_15894.integrable_jointHessianMatrix_of_lipschitz_joint_gradient`,
  `Papers.arxiv_2405_15894.hasGradientAt_integral_joint_of_lipschitz_joint_gradient`,
  `Papers.arxiv_2405_15894.gradient_integral_joint_eq`,
  `Papers.arxiv_2405_15894.jointHessianMatrix_integral_eq`,
  `Papers.arxiv_2405_15894.contDiffOn_integral_joint_of_lipschitz_joint_gradient`: repaired
  integrability and first- and second-order expectation-derivative permutation on `ℝ^d × Θ`.

## Source correspondence

* `Parts/appendices.tex`, Section A, and
  `Parts/setup.tex` (line 133).

## Formalization Notes

* In `Parts/setup.tex` (line 133) and `Parts/appendices.tex` (Appendix A, lines 1–41) of
  `arXiv:2405.15894v1`, the proof applies the quadratic descent bound to the concatenated
  gradient `∇_{(x,θ)} f` along segments in `ℝ^d × Θ`, whereas Assumption 1(b) only assumes
  `∇_x f` is `L`-Lipschitz and `Θ` is open. Under Assumption 1 and Assumption 2 alone,
  integrability of `f`, `∇_{(x,θ)} f`, and `∇²_{(x,θ)} f` fails globally
  (`exists_appendix_permutation_counterexample`). Assuming `Convex ℝ Θ` and
  `L_joint`-Lipschitzness of `∇_{(x,θ)} f` (with `2 |g(z; ξ)|` in place of `2 g(z; ξ)` in
  Eq. (24)) validates the rescaling argument verbatim.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2405_15894

/-! ### 1. Standing-Assumption Counterexample on Geometric Sample Space -/

/-- Geometric probability measure `∑_{n ≥ 0} 2^{-(n+1)} δ_n` on `ℕ`. -/
def appendixCounterexampleMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n

/-- Defining formula for `appendixCounterexampleMeasure`. -/
theorem appendixCounterexampleMeasure_def :
    appendixCounterexampleMeasure =
      Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n := by rfl

/-- `appendixCounterexampleMeasure` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_appendixCounterexampleMeasure :
    IsProbabilityMeasure appendixCounterexampleMeasure := by
  have heq : appendixCounterexampleMeasure =
      Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac n := by
    rw [appendixCounterexampleMeasure_def]; congr with n
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [heq]
  refine HasSum.isProbabilityMeasure_sum_dirac (d := id) (fun _ ↦ by positivity) ?_
  refine (hasSum_geometric_two' (1 : ℝ)).congr_fun fun n ↦ ?_
  rw [pow_succ', one_div, inv_pow]; ring

/-- Parametric quadratic sample objective `f(x, θ; n) = (1/2) ‖x‖² + 2ⁿ ‖θ‖²` on `ℝ¹ × ℝ¹ × ℕ`. -/
def appendixCounterexampleObj (x θ : EuclideanSpace ℝ (Fin 1)) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 + (2 : ℝ) ^ n * ‖θ‖ ^ 2

/-- Defining formula for `appendixCounterexampleObj`. -/
theorem appendixCounterexampleObj_def :
    appendixCounterexampleObj = fun x θ n ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + (2 : ℝ) ^ n * ‖θ‖ ^ 2 := by rfl

/-- Pointwise evaluation of `appendixCounterexampleObj`. -/
@[simp, grind =]
theorem appendixCounterexampleObj_apply (x θ : EuclideanSpace ℝ (Fin 1)) (n : ℕ) :
    appendixCounterexampleObj x θ n = (1 / 2 : ℝ) * ‖x‖ ^ 2 + (2 : ℝ) ^ n * ‖θ‖ ^ 2 := by rfl

private def counterexampleGradCLM (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 1))).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).prod
      (((2 : ℝ) * (2 : ℝ) ^ n) •
        WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))

private lemma counterexampleGradCLM_apply (n : ℕ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    counterexampleGradCLM n z = WithLp.toLp 2 (z.ofLp.1, ((2 : ℝ) * (2 : ℝ) ^ n) • z.ofLp.2) := rfl

private lemma hasGradientAt_appendixCounterexampleObj_joint (n : ℕ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    HasGradientAt (fun w : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
      appendixCounterexampleObj w.ofLp.1 w.ofLp.2 n) (counterexampleGradCLM n z) z := by
  let fstL := WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  let sndL := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (toDual ℝ _ z.ofLp.1) z.ofLp.1 := by
    have hg := TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 z.ofLp.1
    simp only [add_zero, one_smul] at hg; exact hasGradientAt_iff_hasFDerivAt.mp hg
  have h2 : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) ^ n * ‖θ'‖ ^ 2)
      (toDual ℝ _ (((2 : ℝ) * (2 : ℝ) ^ n) • z.ofLp.2)) z.ofLp.2 := by
    have hg := TauCeti.hasGradientAt_mul_norm_sq_add ((2 : ℝ) * (2 : ℝ) ^ n) 0 z.ofLp.2
    have hmul : ((2 : ℝ) * (2 : ℝ) ^ n) / 2 = (2 : ℝ) ^ n := by ring
    simp only [hmul, add_zero] at hg; exact hasGradientAt_iff_hasFDerivAt.mp hg
  have heq : (fun w : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
      appendixCounterexampleObj w.ofLp.1 w.ofLp.2 n) =
      ((fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) ∘ fstL) + ((fun θ' ↦ (2 : ℝ) ^ n * ‖θ'‖ ^ 2) ∘ sndL) := by
    ext w; simp [appendixCounterexampleObj_apply, fstL, sndL]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  refine ((h1.comp z fstL.hasFDerivAt).add (h2.comp z sndL.hasFDerivAt)).congr_fderiv ?_
  ext w; simp [fstL, sndL, counterexampleGradCLM_apply, WithLp.prod_inner_apply,
    real_inner_smul_left]

private lemma gradient_appendixCounterexampleObj_joint (n : ℕ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
      appendixCounterexampleObj w.ofLp.1 w.ofLp.2 n) z = counterexampleGradCLM n z :=
  (hasGradientAt_appendixCounterexampleObj_joint n z).gradient

private lemma paramGrad_appendixCounterexampleObj (x θ : EuclideanSpace ℝ (Fin 1)) (n : ℕ) :
    paramGrad appendixCounterexampleObj x θ n = x := by
  have hd :=
    (hasGradientAt_appendixCounterexampleObj_joint n (WithLp.toLp 2 (x, θ))).differentiableAt
  rw [paramGrad_eq_fst_gradient hd, gradient_appendixCounterexampleObj_joint,
    counterexampleGradCLM_apply]

private lemma paramHessianXTheta_appendixCounterexampleObj (x θ : EuclideanSpace ℝ (Fin 1))
    (n : ℕ) : paramHessianXTheta appendixCounterexampleObj x θ n = 0 := by
  ext i j; rw [Matrix.zero_apply, paramHessianXTheta_def, jacobianMatrix_apply]
  rw [show (fun θ' ↦ paramGrad appendixCounterexampleObj x θ' n) = fun _ ↦ x from
    funext fun θ' ↦ paramGrad_appendixCounterexampleObj x θ' n]; simp

private lemma jointHessianMatrix_appendixCounterexampleObj_eq (x θ : EuclideanSpace ℝ (Fin 1))
    (n : ℕ) (a b : Fin 1 ⊕ Fin 1) :
    jointHessianMatrix appendixCounterexampleObj x θ n a b =
      ⟪counterexampleGradCLM n (jointBasisVec b), jointBasisVec a⟫_ℝ := by
  rw [jointHessianMatrix_apply]
  have hg : gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
      appendixCounterexampleObj z.ofLp.1 z.ofLp.2 n) = counterexampleGradCLM n :=
    funext fun z ↦ gradient_appendixCounterexampleObj_joint n z
  rw [hg, ContinuousLinearMap.fderiv]

/-- `appendixCounterexampleObj` satisfies `IsParametricSgdObj Set.univ` with `M = 0`, `L = 1`,
and `μ = 1`. -/
theorem isParametricSgdObj_appendixCounterexampleObj :
    IsParametricSgdObj Set.univ appendixCounterexampleObj 0 1 1 := by
  open scoped Matrix.Norms.Frobenius in
  rw [isParametricSgdObj_iff]
  refine ⟨isOpen_univ, le_rfl, zero_lt_one, zero_lt_one, fun n ↦ ?_, fun x₁ x₂ θ₁ _ θ₂ _ n ↦ ?_,
    fun x₁ x₂ θ₁ _ θ₂ _ n ↦ ?_, fun θ _ n ↦ ?_, fun _ _ _ ↦ measurable_of_countable _⟩
  · let fstL := WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
    let sndL := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
    have hc : ContDiff ℝ 2 (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
        (1 / 2 : ℝ) * ‖fstL z‖ ^ 2 + (2 : ℝ) ^ n * ‖sndL z‖ ^ 2) :=
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp fstL.contDiff)).add
        (contDiff_const.mul ((contDiff_norm_sq ℝ).comp sndL.contDiff))
    exact hc.contDiffOn.congr fun z _ ↦ appendixCounterexampleObj_apply z.ofLp.1 z.ofLp.2 n
  · have hsub : jointHessianMatrix appendixCounterexampleObj x₁ θ₁ n -
        jointHessianMatrix appendixCounterexampleObj x₂ θ₂ n = 0 := by
      ext a b; rw [Matrix.sub_apply, Matrix.zero_apply,
        jointHessianMatrix_appendixCounterexampleObj_eq,
        jointHessianMatrix_appendixCounterexampleObj_eq, sub_self]
    simp [hsub]
  · rw [paramGrad_appendixCounterexampleObj, paramGrad_appendixCounterexampleObj, one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x₁ - x₂‖ ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 + ‖θ₁ - θ₂‖ ^ 2
    linarith [sq_nonneg ‖θ₁ - θ₂‖]
  · rw [strongConvexOn_iff_convex]
    have hcongr : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        appendixCounterexampleObj x θ n - 1 / (2 : ℝ) * ‖x‖ ^ 2) =
        fun _ ↦ (2 : ℝ) ^ n * ‖θ‖ ^ 2 := by ext x; rw [appendixCounterexampleObj_apply]; ring
    rw [hcongr]; exact convexOn_const _ convex_univ

private lemma not_integrable_appendixCounterexampleMeasure {E : Type*} [NormedAddCommGroup E]
    {g : ℕ → E} {c : ℝ} (hc : 0 < c) (hg : ∀ n, c * (2 : ℝ) ^ (n + 1) ≤ ‖g n‖) :
    ¬ Integrable g appendixCounterexampleMeasure := by
  intro hi
  rw [appendixCounterexampleMeasure_def] at hi
  have hs := hi.summable_of_dirac (x := id)
  have hle : ∀ n, c ≤ ((1 / 2 : ℝ≥0∞) ^ (n + 1)).toReal * ‖g (id n)‖ := fun n ↦ by
    have hto : ((1 / 2 : ℝ≥0∞) ^ (n + 1)).toReal = (1 / 2 : ℝ) ^ (n + 1) := by
      rw [ENNReal.toReal_pow]; norm_num
    rw [hto, id_eq]
    calc
      c = (1 / 2 : ℝ) ^ (n + 1) * (c * (2 : ℝ) ^ (n + 1)) := by
        rw [one_div, inv_pow]; field_simp [pow_ne_zero (n + 1) (two_ne_zero' ℝ)]
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) * ‖g n‖ := mul_le_mul_of_nonneg_left (hg n) (by positivity)
  linarith [ge_of_tendsto' hs.tendsto_atTop_zero hle]

/-- For every `θ ≠ 0` and `x ∈ ℝ¹`, `n ↦ appendixCounterexampleObj x θ n` is not integrable with
respect to `appendixCounterexampleMeasure`. -/
theorem not_integrable_appendixCounterexampleObj_of_ne_zero
    (x θ : EuclideanSpace ℝ (Fin 1)) (hθ : θ ≠ 0) :
    ¬ Integrable (fun n ↦ appendixCounterexampleObj x θ n) appendixCounterexampleMeasure := by
  refine not_integrable_appendixCounterexampleMeasure (c := ‖θ‖ ^ 2 / 2)
    (by positivity [norm_pos_iff.mpr hθ]) fun n ↦ ?_
  rw [appendixCounterexampleObj_apply, Real.norm_of_nonneg (by positivity), pow_succ' (2 : ℝ) n]
  have hmul : ‖θ‖ ^ 2 / 2 * (2 * (2 : ℝ) ^ n) = (2 : ℝ) ^ n * ‖θ‖ ^ 2 := by ring
  linarith [hmul, sq_nonneg ‖x‖]

/-- For every `θ ≠ 0` and `x ∈ ℝ¹`, the joint `(x, θ)`-gradient of `appendixCounterexampleObj` is
not integrable with respect to `appendixCounterexampleMeasure`. -/
theorem not_integrable_gradient_appendixCounterexampleObj_of_ne_zero
    (x θ : EuclideanSpace ℝ (Fin 1)) (hθ : θ ≠ 0) :
    ¬ Integrable (fun n ↦ gradient
        (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
          appendixCounterexampleObj z.ofLp.1 z.ofLp.2 n) (WithLp.toLp 2 (x, θ)))
      appendixCounterexampleMeasure := by
  refine not_integrable_appendixCounterexampleMeasure (c := ‖θ‖) (norm_pos_iff.mpr hθ) fun n ↦ ?_
  rw [gradient_appendixCounterexampleObj_joint, counterexampleGradCLM_apply]
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change (‖θ‖ * (2 : ℝ) ^ (n + 1)) ^ 2 ≤ ‖x‖ ^ 2 + ‖((2 : ℝ) * (2 : ℝ) ^ n) • θ‖ ^ 2
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← pow_succ']
  nlinarith [sq_nonneg ‖x‖]

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace in
open scoped Matrix.Norms.Frobenius in
/-- At every `(x, θ) ∈ ℝ¹ × ℝ¹` (including `(0, 0)`), `jointHessianMatrix` of
`appendixCounterexampleObj` is not integrable with respect to `appendixCounterexampleMeasure`. -/
theorem not_integrable_jointHessianMatrix_appendixCounterexampleObj
    (x θ : EuclideanSpace ℝ (Fin 1)) :
    ¬ Integrable (fun n ↦ jointHessianMatrix appendixCounterexampleObj x θ n)
        appendixCounterexampleMeasure := by
  refine not_integrable_appendixCounterexampleMeasure (c := 1) zero_lt_one fun n ↦ ?_
  rw [one_mul]
  have heq : jointHessianMatrix appendixCounterexampleObj x θ n (Sum.inr 0) (Sum.inr 0) =
      (2 : ℝ) ^ (n + 1) := by
    rw [jointHessianMatrix_appendixCounterexampleObj_eq, jointBasisVec_inr,
      counterexampleGradCLM_apply, WithLp.prod_inner_apply]
    simp [EuclideanSpace.inner_single_right, pow_succ']
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum, Fintype.sum_sum_type]
  have h1 : 0 ≤ ∑ i : Fin 1, ∑ b : Fin 1 ⊕ Fin 1,
      (jointHessianMatrix appendixCounterexampleObj x θ n (Sum.inl i) b) ^ 2 := by positivity
  have h2 : ((2 : ℝ) ^ (n + 1)) ^ 2 ≤ ∑ j : Fin 1, ∑ b : Fin 1 ⊕ Fin 1,
      (jointHessianMatrix appendixCounterexampleObj x θ n (Sum.inr j) b) ^ 2 := by
    rw [Fin.sum_univ_one, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one, heq]
    linarith [sq_nonneg (jointHessianMatrix appendixCounterexampleObj x θ n (Sum.inr 0)
      (Sum.inl 0))]
  linarith

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace in
open scoped Matrix.Norms.Frobenius in
/-- Genuine probability-space counterexample on `ℝ¹ × ℝ¹ × ℕ` showing that smooth `x`-gradients,
Lipschitz joint Hessians, strong convexity in `x`, basepoint integrability of `f(x₀, θ₀; ·)` and
`∇_{(x,θ)} f(x₀, θ₀; ·)`, and zero optimal-point variance do not imply integrability of
`f(x, θ; ·)`, `∇_{(x,θ)} f(x, θ; ·)`, or `∇²_{(x,θ)} f(x, θ; ·)` across `ℝ^d × Θ`. -/
theorem exists_appendix_permutation_counterexample :
    ∃ (P : Measure ℕ) (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℕ → ℝ)
      (xStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure P ∧ IsParametricSgdObj Set.univ f 0 1 1 ∧
      Integrable (fun n ↦ f 0 0 n) P ∧
      Integrable (fun n ↦ gradient
        (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
          f z.ofLp.1 z.ofLp.2 n) (WithLp.toLp 2 (0, 0))) P ∧
      (∀ θ : EuclideanSpace ℝ (Fin 1),
        (∀ x : EuclideanSpace ℝ (Fin 1), ∀ n : ℕ, f (xStar θ) θ n ≤ f x θ n) ∧
        jacobianMatrix xStar θ = 0 ∧
        (∀ n : ℕ, paramGrad f (xStar θ) θ n = 0 ∧
          paramHessianXX f (xStar θ) θ n * jacobianMatrix xStar θ +
            paramHessianXTheta f (xStar θ) θ n = 0) ∧
        Integrable (fun n ↦ ‖paramGrad f (xStar θ) θ n‖ ^ 2) P ∧
        ∫ n, ‖paramGrad f (xStar θ) θ n‖ ^ 2 ∂P = 0 ∧
        Integrable (fun n ↦ ‖paramHessianXX f (xStar θ) θ n * jacobianMatrix xStar θ +
          paramHessianXTheta f (xStar θ) θ n‖ ^ 2) P ∧
        ∫ n, ‖paramHessianXX f (xStar θ) θ n * jacobianMatrix xStar θ +
          paramHessianXTheta f (xStar θ) θ n‖ ^ 2 ∂P = 0) ∧
      (∀ x θ : EuclideanSpace ℝ (Fin 1), θ ≠ 0 →
        ¬ Integrable (fun n ↦ f x θ n) P ∧
        ¬ Integrable (fun n ↦ gradient
          (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
            f z.ofLp.1 z.ofLp.2 n) (WithLp.toLp 2 (x, θ))) P) ∧
      (∀ x θ : EuclideanSpace ℝ (Fin 1), ¬ Integrable (fun n ↦ jointHessianMatrix f x θ n) P) := by
  refine ⟨appendixCounterexampleMeasure, appendixCounterexampleObj, fun _ ↦ 0,
    isProbabilityMeasure_appendixCounterexampleMeasure,
    isParametricSgdObj_appendixCounterexampleObj, ?_, ?_, fun θ ↦ ?_,
    fun x θ hθ ↦ ⟨not_integrable_appendixCounterexampleObj_of_ne_zero x θ hθ,
      not_integrable_gradient_appendixCounterexampleObj_of_ne_zero x θ hθ⟩,
    not_integrable_jointHessianMatrix_appendixCounterexampleObj⟩
  · exact (integrable_zero _ _ _).congr (Eventually.of_forall fun n ↦ by simp)
  · refine (integrable_zero _ _ _).congr (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [Pi.zero_apply, gradient_appendixCounterexampleObj_joint, counterexampleGradCLM_apply]
    simp; rfl
  · have hjac : jacobianMatrix (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        θ = 0 := by ext i j; simp [jacobianMatrix_apply]
    have hpgrad : ∀ n, paramGrad appendixCounterexampleObj 0 θ n = 0 :=
      paramGrad_appendixCounterexampleObj 0 θ
    have hphess : ∀ n, paramHessianXX appendixCounterexampleObj 0 θ n * 0 +
        paramHessianXTheta appendixCounterexampleObj 0 θ n = 0 := fun n ↦ by
      rw [Matrix.mul_zero, zero_add, paramHessianXTheta_appendixCounterexampleObj]
    refine ⟨fun x n ↦ ?_, hjac, fun n ↦ ⟨hpgrad n, by rw [hjac, hphess]⟩, ?_, ?_, ?_, ?_⟩
    · simp only [appendixCounterexampleObj_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_add]
      linarith [sq_nonneg ‖x‖]
    · simp_rw [hpgrad, norm_zero, zero_pow two_ne_zero]; exact integrable_zero _ _ _
    · simp_rw [hpgrad, norm_zero, zero_pow two_ne_zero, integral_zero]
    · simp_rw [hjac, hphess, norm_zero, zero_pow two_ne_zero]; exact integrable_zero _ _ _
    · simp_rw [hjac, hphess, norm_zero, zero_pow two_ne_zero, integral_zero]

/-! ### 2. Rescaled Auxiliary Objective and Uniform Domination Bounds -/

/-- Rescaled joint sample objective `g(z; ξ) = f(z; ξ) / (‖z - z₀‖² + 1)` centered at
`z₀ = (x₀, θ₀)`. -/
def rescaledJointObj {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin m))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) (ξ : Ξ) : ℝ :=
  f z.ofLp.1 z.ofLp.2 ξ / (‖z - WithLp.toLp 2 (x₀, θ₀)‖ ^ 2 + 1)

/-- Defining formula for `rescaledJointObj`. -/
theorem rescaledJointObj_def {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin m)) :
    rescaledJointObj f x₀ θ₀ =
      fun z ξ ↦ f z.ofLp.1 z.ofLp.2 ξ / (‖z - WithLp.toLp 2 (x₀, θ₀)‖ ^ 2 + 1) := by rfl

/-- Pointwise evaluation of `rescaledJointObj`. -/
@[simp, grind =]
theorem rescaledJointObj_apply {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin m))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) (ξ : Ξ) :
    rescaledJointObj f x₀ θ₀ z ξ =
      f z.ofLp.1 z.ofLp.2 ξ / (‖z - WithLp.toLp 2 (x₀, θ₀)‖ ^ 2 + 1) := by rfl

/-- Inverse algebraic identity recovering `f(z; ξ)` from `rescaledJointObj`. -/
theorem rescaledJointObj_mul_norm_sub_sq_add_one {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin m))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) (ξ : Ξ) :
    rescaledJointObj f x₀ θ₀ z ξ * (‖z - WithLp.toLp 2 (x₀, θ₀)‖ ^ 2 + 1) =
      f z.ofLp.1 z.ofLp.2 ξ := by
  rw [rescaledJointObj_apply]; exact div_mul_cancel₀ _ (by positivity)

private lemma isOpen_jointDomain {d m : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : IsOpen Θ) :
    IsOpen (WithLp.ofLp ⁻¹'
      (Set.univ ×ˢ Θ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
      Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))) :=
  (isOpen_univ.prod hΘ).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).continuous

section RescaledBounds

variable {d m : ℕ} {Ξ : Type*} {Θ : Set (EuclideanSpace ℝ (Fin m))}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
  {L_joint : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {θ₀ : EuclideanSpace ℝ (Fin m)}
  {z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))} {ξ : Ξ}
  (hΘ : IsOpen Θ) (hConv : Convex ℝ Θ) (hL_joint : 0 ≤ L_joint)
  (hf : ContDiffOn ℝ 2
    (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
      f w.ofLp.1 w.ofLp.2 ξ) (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ)))
  (hLipJoint : ∀ (x₁ x₂ : EuclideanSpace ℝ (Fin d)), ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
    ‖gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x₁, θ₁)) -
      gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x₂, θ₂))‖ ≤
      L_joint * ‖WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)‖)

include hΘ hf in
private lemma contDiffAt_joint (hz : z.ofLp.2 ∈ Θ) :
    ContDiffAt ℝ 2
      (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f w.ofLp.1 w.ofLp.2 ξ) z :=
  (hf z ⟨trivial, hz⟩).contDiffAt ((isOpen_jointDomain hΘ).mem_nhds ⟨trivial, hz⟩)

include hΘ hConv hf hLipJoint in
/-- Convex-domain quadratic descent bound for a sample objective whose full joint `(x, θ)`-gradient
is `L_joint`-Lipschitz on `ℝ^d × Θ`. -/
theorem abs_sub_joint_le_of_lipschitz_gradient (hθ₀ : θ₀ ∈ Θ) (hz : z.ofLp.2 ∈ Θ) :
    |f z.ofLp.1 z.ofLp.2 ξ - f x₀ θ₀ ξ| ≤
      ‖gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x₀, θ₀))‖ * ‖z - WithLp.toLp 2 (x₀, θ₀)‖ +
        (L_joint / 2) * ‖z - WithLp.toLp 2 (x₀, θ₀)‖ ^ 2 := by
  let Z := WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))
  let F : Z → ℝ := fun w ↦ f w.ofLp.1 w.ofLp.2 ξ
  let z₀ : Z := WithLp.toLp 2 (x₀, θ₀)
  let γ : ℝ → Z := fun t ↦ z₀ + t • (z - z₀)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).ofLp.2 ∈ Θ := fun t ht ↦ by
    have heq : (γ t).ofLp.2 = (1 - t) • θ₀ + t • z.ofLp.2 := by
      ext j
      change θ₀.ofLp j + t * (z.ofLp.2.ofLp j - θ₀.ofLp j) =
        (1 - t) * θ₀.ofLp j + t * z.ofLp.2.ofLp j
      ring
    rw [heq]; exact hConv hθ₀ hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let φ : ℝ → ℝ := fun t ↦ F (γ t) - F z₀ - t * ⟪gradient F z₀, z - z₀⟫_ℝ
  let φ' : ℝ → ℝ := fun t ↦ ⟪gradient F (γ t) - gradient F z₀, z - z₀⟫_ℝ
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hF_diff : DifferentiableAt ℝ F (γ t) :=
      (contDiffAt_joint hΘ hf (hγ_mem t ht)).differentiableAt (by norm_num)
    have hγ_deriv : HasDerivAt γ (z - z₀) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (z - z₀)).const_add z₀
    have hc : HasDerivAt (fun s ↦ F (γ s)) ⟪gradient F (γ t), z - z₀⟫_ℝ t :=
      HasFDerivAt.comp_hasDerivAt t hF_diff.hasGradientAt.hasFDerivAt hγ_deriv
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient F z₀, z - z₀⟫_ℝ)
        ⟪gradient F z₀, z - z₀⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient F z₀, z - z₀⟫_ℝ
    have hsub_deriv : HasDerivAt φ (⟪gradient F (γ t), z - z₀⟫_ℝ - ⟪gradient F z₀, z - z₀⟫_ℝ) t :=
      (hc.sub_const (F z₀)).sub hlin
    dsimp [φ']; rwa [inner_sub_left]
  let B : ℝ → ℝ := fun t ↦ (L_joint / 2) * ‖z - z₀‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ L_joint * ‖z - z₀‖ ^ 2 * t
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) ((2 : ℝ) * t) t := by simpa using hasDerivAt_pow 2 t
    convert hp.const_mul ((L_joint / 2) * ‖z - z₀‖ ^ 2) using 1; dsimp [B']; ring
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖φ' t‖ ≤ B' t := fun t ht ↦ by
    have hlip := hLipJoint (γ t).ofLp.1 x₀ (γ t).ofLp.2 (hγ_mem t ⟨ht.1, ht.2.le⟩) θ₀ hθ₀
    have hnorm_sub : WithLp.toLp 2 ((γ t).ofLp.1 - x₀, (γ t).ofLp.2 - θ₀) = t • (z - z₀) := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective; apply Prod.ext
      · ext i
        change (x₀.ofLp i + t * (z.ofLp.1.ofLp i - x₀.ofLp i)) - x₀.ofLp i =
          t * (z.ofLp.1.ofLp i - x₀.ofLp i)
        ring
      · ext j
        change (θ₀.ofLp j + t * (z.ofLp.2.ofLp j - θ₀.ofLp j)) - θ₀.ofLp j =
          t * (z.ofLp.2.ofLp j - θ₀.ofLp j)
        ring
    rw [show WithLp.toLp 2 ((γ t).ofLp.1, (γ t).ofLp.2) = γ t from rfl, hnorm_sub, norm_smul,
      Real.norm_of_nonneg ht.1] at hlip
    calc
      ‖φ' t‖ ≤ ‖gradient F (γ t) - gradient F z₀‖ * ‖z - z₀‖ := by
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
      _ ≤ (L_joint * (t * ‖z - z₀‖)) * ‖z - z₀‖ :=
        mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ = B' t := by dsimp [B']; ring
  have hquad : ‖φ 1‖ ≤ B 1 :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      (by simp [φ, γ, B]) hB hbound ⟨zero_le_one, le_rfl⟩
  have hγ1 : γ 1 = z := by simp [γ]
  rw [Real.norm_eq_abs] at hquad; simp only [φ, hγ1, one_mul, B, one_pow, mul_one] at hquad
  calc
    |F z - F z₀| ≤ |F z - F z₀ - ⟪gradient F z₀, z - z₀⟫_ℝ| + |⟪gradient F z₀, z - z₀⟫_ℝ| := by
      simpa [sub_add_cancel] using abs_add_le (F z - F z₀ - ⟪gradient F z₀, z - z₀⟫_ℝ)
        ⟪gradient F z₀, z - z₀⟫_ℝ
    _ ≤ (L_joint / 2) * ‖z - z₀‖ ^ 2 + ‖gradient F z₀‖ * ‖z - z₀‖ :=
      add_le_add hquad (abs_real_inner_le_norm _ _)
    _ = ‖gradient F z₀‖ * ‖z - z₀‖ + (L_joint / 2) * ‖z - z₀‖ ^ 2 := add_comm _ _

include hΘ hConv hL_joint hf hLipJoint in
/-- Uniform pointwise bound on `|rescaledJointObj f x₀ θ₀ z ξ|` across `z` with `z.ofLp.2 ∈ Θ`. -/
theorem abs_rescaledJointObj_le (hθ₀ : θ₀ ∈ Θ) (hz : z.ofLp.2 ∈ Θ) :
    |rescaledJointObj f x₀ θ₀ z ξ| ≤
      |f x₀ θ₀ ξ| +
        ‖gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x₀, θ₀))‖ + L_joint / 2 := by
  let z₀ := WithLp.toLp 2 (x₀, θ₀)
  let r := ‖z - z₀‖
  have hden_pos : 0 < r ^ 2 + 1 := by positivity
  have hdesc := abs_sub_joint_le_of_lipschitz_gradient (x₀ := x₀) hΘ hConv hf hLipJoint hθ₀ hz
  have htri : |f z.ofLp.1 z.ofLp.2 ξ| ≤ |f x₀ θ₀ ξ| + |f z.ofLp.1 z.ofLp.2 ξ - f x₀ θ₀ ξ| := by
    simpa [add_sub_cancel] using abs_add_le (f x₀ θ₀ ξ) (f z.ofLp.1 z.ofLp.2 ξ - f x₀ θ₀ ξ)
  rw [rescaledJointObj_apply, abs_div, show |‖z - z₀‖ ^ 2 + 1| = r ^ 2 + 1 from abs_of_pos hden_pos,
    div_le_iff₀ hden_pos]
  have hr_le : r ≤ r ^ 2 + 1 := by nlinarith [sq_nonneg (r - 1 / 2)]
  have hg_nn : 0 ≤ ‖gradient (fun w : WithLp 2 _ ↦ f w.ofLp.1 w.ofLp.2 ξ) z₀‖ := norm_nonneg _
  nlinarith [hL_joint, abs_nonneg (f x₀ θ₀ ξ), sq_nonneg r,
    mul_le_mul_of_nonneg_left hr_le hg_nn]

include hΘ hf in
/-- Explicit joint gradient formula for `rescaledJointObj` at `z` with `z.ofLp.2 ∈ Θ`. -/
theorem hasGradientAt_rescaledJointObj (hz : z.ofLp.2 ∈ Θ) :
    HasGradientAt (fun w ↦ rescaledJointObj f x₀ θ₀ w ξ)
      ((‖z - WithLp.toLp 2 (x₀, θ₀)‖ ^ 2 + 1)⁻¹ •
          gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
            f w.ofLp.1 w.ofLp.2 ξ) z -
        (2 * rescaledJointObj f x₀ θ₀ z ξ / (‖z - WithLp.toLp 2 (x₀, θ₀)‖ ^ 2 + 1)) •
          (z - WithLp.toLp 2 (x₀, θ₀))) z := by
  let Z := WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))
  let F : Z → ℝ := fun w ↦ f w.ofLp.1 w.ofLp.2 ξ
  let z₀ : Z := WithLp.toLp 2 (x₀, θ₀)
  let q : Z → ℝ := fun w ↦ ‖w - z₀‖ ^ 2 + 1
  have hqz_ne : q z ≠ 0 := by dsimp [q]; positivity
  have hF : HasFDerivAt F (toDual ℝ Z (gradient F z)) z :=
    ((contDiffAt_joint hΘ hf hz).differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt
  have hinv : HasFDerivAt (fun w ↦ (q w)⁻¹)
      (toDual ℝ Z (-((q z) ^ 2)⁻¹ • ((2 : ℝ) • (z - z₀)))) z :=
    hasGradientAt_iff_hasFDerivAt.mp
      ((hasDerivAt_inv hqz_ne).comp_hasGradientAt
        ((TauCeti.hasGradientAt_norm_sq_sub z₀ z).add_const 1))
  have heq_fn : (fun w ↦ rescaledJointObj f x₀ θ₀ w ξ) = fun w ↦ F w * (q w)⁻¹ := by
    ext w; rw [rescaledJointObj_apply, div_eq_mul_inv]
  rw [heq_fn, hasGradientAt_iff_hasFDerivAt]
  refine (hF.mul hinv).congr_fderiv ?_
  ext v
  change F z * ⟪-((q z) ^ 2)⁻¹ • ((2 : ℝ) • (z - z₀)), v⟫_ℝ + (q z)⁻¹ * ⟪gradient F z, v⟫_ℝ =
    ⟪(q z)⁻¹ • gradient F z - (2 * rescaledJointObj f x₀ θ₀ z ξ / q z) • (z - z₀), v⟫_ℝ
  simp only [inner_sub_left, real_inner_smul_left, rescaledJointObj_apply]
  change F z * (-((q z) ^ 2)⁻¹ * (2 * (⟪z, v⟫_ℝ - ⟪z₀, v⟫_ℝ))) + (q z)⁻¹ * ⟪gradient F z, v⟫_ℝ =
    (q z)⁻¹ * ⟪gradient F z, v⟫_ℝ - 2 * (F z / q z) / q z * (⟪z, v⟫_ℝ - ⟪z₀, v⟫_ℝ)
  field_simp [hqz_ne]; ring

include hΘ hf in
private lemma gradient_joint_eq_rescaled (hz : z.ofLp.2 ∈ Θ) :
    gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f w.ofLp.1 w.ofLp.2 ξ) z =
      (‖z - WithLp.toLp 2 (x₀, θ₀)‖ ^ 2 + 1) •
          gradient (fun w ↦ rescaledJointObj f x₀ θ₀ w ξ) z +
        (2 * rescaledJointObj f x₀ θ₀ z ξ) • (z - WithLp.toLp 2 (x₀, θ₀)) := by
  let d₀ := ‖z - WithLp.toLp 2 (x₀, θ₀)‖ ^ 2 + 1
  have hd₀ : d₀ ≠ 0 := by dsimp [d₀]; positivity
  rw [(hasGradientAt_rescaledJointObj (x₀ := x₀) (θ₀ := θ₀) hΘ hf hz).gradient]
  change _ = d₀ • (d₀⁻¹ • _ - (2 * rescaledJointObj f x₀ θ₀ z ξ / d₀) • _) + _
  rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hd₀, one_smul, mul_div_cancel₀ _ hd₀,
    sub_add_cancel]

include hΘ hConv hL_joint hf hLipJoint in
/-- Uniform pointwise norm bound on the joint gradient of `rescaledJointObj` across `z` with
`z.ofLp.2 ∈ Θ`. -/
theorem norm_gradient_rescaledJointObj_le (hθ₀ : θ₀ ∈ Θ) (hz : z.ofLp.2 ∈ Θ) :
    ‖gradient (fun w ↦ rescaledJointObj f x₀ θ₀ w ξ) z‖ ≤
      3 * ‖gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
            f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x₀, θ₀))‖ +
        2 * L_joint + 2 * |f x₀ θ₀ ξ| := by
  let Z := WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))
  let F : Z → ℝ := fun w ↦ f w.ofLp.1 w.ofLp.2 ξ
  let z₀ : Z := WithLp.toLp 2 (x₀, θ₀)
  let r : ℝ := ‖z - z₀‖
  have hden_pos : 0 < r ^ 2 + 1 := by positivity
  have hr_div_le : r / (r ^ 2 + 1) ≤ 1 :=
    (div_le_one hden_pos).mpr (by nlinarith [sq_nonneg (r - 1 / 2)])
  have h1_div_le : (r ^ 2 + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg r])
  rw [(hasGradientAt_rescaledJointObj (x₀ := x₀) (θ₀ := θ₀) hΘ hf hz).gradient]
  have hsplit : (r ^ 2 + 1)⁻¹ • gradient F z =
      (r ^ 2 + 1)⁻¹ • gradient F z₀ + (r ^ 2 + 1)⁻¹ • (gradient F z - gradient F z₀) := by
    rw [← smul_add, add_sub_cancel]
  change ‖(r ^ 2 + 1)⁻¹ • gradient F z -
      (2 * rescaledJointObj f x₀ θ₀ z ξ / (r ^ 2 + 1)) • (z - z₀)‖ ≤
    3 * ‖gradient F z₀‖ + 2 * L_joint + 2 * |f x₀ θ₀ ξ|
  rw [hsplit]
  have hlip : ‖gradient F z - gradient F z₀‖ ≤ L_joint * r :=
    hLipJoint z.ofLp.1 x₀ z.ofLp.2 hz θ₀ hθ₀
  have ht1 : ‖(r ^ 2 + 1)⁻¹ • gradient F z₀‖ ≤ ‖gradient F z₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) h1_div_le
  have ht2 : ‖(r ^ 2 + 1)⁻¹ • (gradient F z - gradient F z₀)‖ ≤ L_joint := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le)]
    calc
      (r ^ 2 + 1)⁻¹ * ‖gradient F z - gradient F z₀‖ ≤ (r ^ 2 + 1)⁻¹ * (L_joint * r) :=
        mul_le_mul_of_nonneg_left hlip (by positivity)
      _ = L_joint * (r / (r ^ 2 + 1)) := by ring
      _ ≤ L_joint := by simpa using mul_le_mul_of_nonneg_left hr_div_le hL_joint
  have ht3 : ‖(2 * rescaledJointObj f x₀ θ₀ z ξ / (r ^ 2 + 1)) • (z - z₀)‖ ≤
      2 * |rescaledJointObj f x₀ θ₀ z ξ| := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hden_pos]
    calc
      2 * |rescaledJointObj f x₀ θ₀ z ξ| / (r ^ 2 + 1) * r
          = (2 * |rescaledJointObj f x₀ θ₀ z ξ|) * (r / (r ^ 2 + 1)) := by ring
      _ ≤ 2 * |rescaledJointObj f x₀ θ₀ z ξ| := by
        simpa using mul_le_mul_of_nonneg_left hr_div_le (by positivity)
  have hg_bound := abs_rescaledJointObj_le (x₀ := x₀) hΘ hConv hL_joint hf hLipJoint hθ₀ hz
  have htri : ‖(r ^ 2 + 1)⁻¹ • gradient F z₀ + (r ^ 2 + 1)⁻¹ • (gradient F z - gradient F z₀) -
      (2 * rescaledJointObj f x₀ θ₀ z ξ / (r ^ 2 + 1)) • (z - z₀)‖ ≤
      ‖(r ^ 2 + 1)⁻¹ • gradient F z₀‖ + ‖(r ^ 2 + 1)⁻¹ • (gradient F z - gradient F z₀)‖ +
        ‖(2 * rescaledJointObj f x₀ θ₀ z ξ / (r ^ 2 + 1)) • (z - z₀)‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

end RescaledBounds

/-! ### 3. Sample Measurability and Repaired Joint `C^2` Integral-Derivative Permutation -/

private lemma measurable_deriv_along_jointBasisVec {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : IsOpen Θ)
    (Φ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → Ξ → ℝ)
    (hΦ : ∀ z, z.ofLp.2 ∈ Θ → Measurable (Φ z))
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) (hz₀ : z₀.ofLp.2 ∈ Θ)
    (a : Fin d ⊕ Fin m) {ψ : Ξ → ℝ}
    (hderiv : ∀ ξ, HasDerivAt (fun t : ℝ ↦ Φ (z₀ + t • jointBasisVec a) ξ) (ψ ξ) 0) :
    Measurable ψ := by
  let ea := jointBasisVec (d := d) (m := m) a
  have hnorm_ea : ‖ea‖ = 1 := by
    dsimp [ea]
    rw [← jointEuclideanEquiv_symm_single, LinearIsometryEquiv.norm_map, PiLp.norm_single, norm_one]
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_jointDomain (d := d) hΘ) z₀ ⟨trivial, hz₀⟩
  obtain ⟨N, hN⟩ := exists_nat_gt r⁻¹
  have hmem_step : ∀ n : ℕ, (z₀ + ((n + N : ℝ) + 1)⁻¹ • ea).ofLp.2 ∈ Θ := fun n ↦ by
    refine (hr_sub ?_).2
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hnorm_ea, mul_one,
      Real.norm_of_nonneg (by positivity)]
    have : (N : ℝ) ≤ (n : ℝ) + N := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact inv_lt_of_inv_lt₀ hr_pos (by linarith)
  have hseq : Tendsto (fun n : ℕ ↦ ((n + N : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds),
      Eventually.of_forall fun _ ↦ ne_of_gt (inv_pos.mpr (by positivity))⟩
  refine measurable_of_tendsto_metrizable
    (fun n ↦ (measurable_const : Measurable fun _ : Ξ ↦ (n + N : ℝ) + 1).mul
      ((hΦ _ (hmem_step n)).sub (hΦ z₀ hz₀)))
    (tendsto_pi_nhds.mpr fun ξ ↦ ?_)
  refine ((hasDerivAt_iff_tendsto_slope.mp (hderiv ξ)).comp hseq).congr fun n ↦ ?_
  simp [ea, slope_def_field, mul_comm]

/-- Sample measurability of the joint `(x, θ)`-gradient under `IsParametricSgdObj`. -/
theorem IsParametricSgdObj.measurable_gradient_joint {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ : ℝ} (h : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    Measurable fun ξ ↦
      gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ) (WithLp.toLp 2 (x, θ)) := by
  let Z := WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))
  let z₀ : Z := WithLp.toLp 2 (x, θ)
  have hcoord : ∀ a : Fin d ⊕ Fin m, Measurable fun ξ ↦
      (jointEuclideanEquiv d m (gradient (fun z : Z ↦ f z.ofLp.1 z.ofLp.2 ξ) z₀)).ofLp a :=
    fun a ↦ measurable_deriv_along_jointBasisVec h.isOpen (fun z ξ ↦ f z.ofLp.1 z.ofLp.2 ξ)
      (fun z hz ↦ h.measurable z.ofLp.1 hz) z₀ hθ a fun ξ ↦ by
        rw [ofLp_jointEuclideanEquiv_apply]
        have hdiff :=
          (contDiffAt_joint (z := z₀) h.isOpen (h.contDiffOn ξ) hθ).differentiableAt (by norm_num)
        have hseg : HasDerivAt (fun t : ℝ ↦ z₀ + t • jointBasisVec a) (jointBasisVec a) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (jointBasisVec a)).const_add z₀
        have hfd0 : HasFDerivAt (fun z : Z ↦ f z.ofLp.1 z.ofLp.2 ξ)
            (toDual ℝ _ (gradient (fun z : Z ↦ f z.ofLp.1 z.ofLp.2 ξ) z₀))
            (z₀ + (0 : ℝ) • jointBasisVec a) := by
          simpa using hdiff.hasGradientAt.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt 0 hfd0 hseg
  have hequiv : Measurable fun ξ ↦
      jointEuclideanEquiv d m (gradient (fun z : Z ↦ f z.ofLp.1 z.ofLp.2 ξ) z₀) :=
    (WithLp.measurable_toLp 2 (Fin d ⊕ Fin m → ℝ)).comp (measurable_pi_iff.mpr hcoord)
  simpa [Function.comp_def] using (jointEuclideanEquiv d m).symm.continuous.measurable.comp hequiv

/-- Sample measurability of `jointHessianMatrix` under `IsParametricSgdObj`. -/
theorem IsParametricSgdObj.measurable_jointHessianMatrix {d m : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ : ℝ} (h : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    Measurable fun ξ ↦ jointHessianMatrix f x θ ξ := by
  let Z := WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))
  let z₀ : Z := WithLp.toLp 2 (x, θ)
  refine Measurable.of_eval_matrix _ fun a b ↦
    measurable_deriv_along_jointBasisVec h.isOpen
      (fun w ξ ↦ ⟪gradient (fun z : Z ↦ f z.ofLp.1 z.ofLp.2 ξ) w, jointBasisVec a⟫_ℝ)
      (fun w hw ↦ ((continuous_id.inner (continuous_const (y := jointBasisVec a))).measurable).comp
        (h.measurable_gradient_joint w.ofLp.1 hw)) z₀ hθ b fun ξ ↦ ?_
  let G : Z → Z := gradient fun z ↦ f z.ofLp.1 z.ofLp.2 ξ
  have hg_diff : DifferentiableAt ℝ G z₀ :=
    ((contDiffAt_joint (z := z₀) h.isOpen (h.contDiffOn ξ) hθ).gradient_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hseg : HasDerivAt (fun t : ℝ ↦ z₀ + t • jointBasisVec b) (jointBasisVec b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (jointBasisVec b)).const_add z₀
  have hlin : HasFDerivAt (fun v ↦ ⟪v, jointBasisVec (d := d) (m := m) a⟫_ℝ)
      (toDual ℝ _ (jointBasisVec a)) (G z₀) := by
    have heq : (fun v ↦ ⟪v, jointBasisVec (d := d) (m := m) a⟫_ℝ) =
        toDual ℝ _ (jointBasisVec a) := by ext v; simp [real_inner_comm]
    rw [heq]; exact (toDual ℝ _ (jointBasisVec a)).hasFDerivAt
  have hcomp : HasFDerivAt (fun z ↦ ⟪G z, jointBasisVec a⟫_ℝ)
      ((toDual ℝ _ (jointBasisVec a)).comp (fderiv ℝ G z₀)) (z₀ + (0 : ℝ) • jointBasisVec b) := by
    rw [zero_smul, add_zero]; exact hlin.comp z₀ hg_diff.hasFDerivAt
  have hc := hcomp.comp_hasDerivAt 0 hseg
  have hval : ((toDual ℝ _ (jointBasisVec a)).comp (fderiv ℝ G z₀)) (jointBasisVec b) =
      jointHessianMatrix f x θ ξ a b := by
    simp [jointHessianMatrix_apply, G, z₀, real_inner_comm]; rfl
  rwa [hval] at hc

private lemma norm_fderiv_gradient_joint_le {d m : ℕ} {Ξ : Type*}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {L_joint : ℝ} {x : EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin m)} {ξ : Ξ}
    (hΘ : IsOpen Θ) (hL_joint : 0 ≤ L_joint)
    (hLipJoint : ∀ (x₁ x₂ : EuclideanSpace ℝ (Fin d)), ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      ‖gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x₁, θ₁)) -
        gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x₂, θ₂))‖ ≤
        L_joint * ‖WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)‖)
    (hθ : θ ∈ Θ) :
    ‖fderiv ℝ (gradient fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
      f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x, θ))‖ ≤ L_joint := by
  refine norm_fderiv_le_of_lip' ℝ hL_joint ?_
  filter_upwards [(isOpen_jointDomain (d := d) hΘ).mem_nhds ⟨trivial, hθ⟩] with z hz
  exact hLipJoint z.ofLp.1 x z.ofLp.2 hz.2 θ hθ

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm bound `‖jointHessianMatrix f x θ ξ‖ ≤ √(d + m) * L_joint` when the joint
`(x, θ)`-gradient is `L_joint`-Lipschitz on `ℝ^d × Θ`. -/
theorem frobenius_jointHessianMatrix_le_of_lipschitz_gradient {d m : ℕ} {Ξ : Type*}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {L_joint : ℝ} {x : EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin m)} {ξ : Ξ}
    (hΘ : IsOpen Θ) (hL_joint : 0 ≤ L_joint)
    (hLipJoint : ∀ (x₁ x₂ : EuclideanSpace ℝ (Fin d)), ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      ‖gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x₁, θ₁)) -
        gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x₂, θ₂))‖ ≤
        L_joint * ‖WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)‖)
    (hθ : θ ∈ Θ) :
    ‖jointHessianMatrix f x θ ξ‖ ≤ Real.sqrt (d + m) * L_joint := by
  have hop : @Norm.norm (Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ)
      Matrix.instL2OpNormedAddCommGroup.toNorm (jointHessianMatrix f x θ ξ) ≤ L_joint := by
    rw [← norm_euclideanCLM, euclideanCLM_eq_toEuclideanCLM, toEuclideanCLM_jointHessianMatrix]
    refine ContinuousLinearMap.opNorm_le_bound _ hL_joint fun w ↦ ?_
    let e := jointEuclideanEquiv d m
    simpa [e.symm.norm_map] using
      (ContinuousLinearMap.le_opNorm _ (e.symm w)).trans
        (mul_le_mul_of_nonneg_right
          (norm_fderiv_gradient_joint_le (x := x) hΘ hL_joint hLipJoint hθ) (norm_nonneg _))
  calc
    ‖jointHessianMatrix f x θ ξ‖ ≤ Real.sqrt (Fintype.card (Fin d ⊕ Fin m) : ℝ) *
        @Norm.norm (Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ)
          Matrix.instL2OpNormedAddCommGroup.toNorm (jointHessianMatrix f x θ ξ) :=
      Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm _
    _ ≤ Real.sqrt (d + m) * L_joint := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add]
      exact mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _)

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace in
open scoped Matrix.Norms.Frobenius in
private lemma aestronglyMeasurable_matrix {ι Ξ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ξ] {P : Measure Ξ} {M : Ξ → Matrix ι ι ℝ} (hM : Measurable M) :
    AEStronglyMeasurable M P := by
  have hsum : AEStronglyMeasurable
      (fun ξ ↦ ∑ i : ι, ∑ j : ι, M ξ i j • Matrix.single i j (1 : ℝ)) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        hM.eval_matrix.aestronglyMeasurable.smul_const _
  exact hsum.congr (Eventually.of_forall fun ξ ↦ by
    ext a b; simp [Matrix.sum_apply, Matrix.single, ite_and])

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace in
open scoped Matrix.Norms.Frobenius in
private def matrixToJointCLM (d m : ℕ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ →L[ℝ]
      (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦
        (jointEuclideanEquiv d m).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp
            (jointEuclideanEquiv d m).toContinuousLinearEquiv.toContinuousLinearMap)
      map_add' := fun _ _ ↦ by ext z; simp
      map_smul' := fun _ _ ↦ by ext z; simp }

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace in
open scoped Matrix.Norms.Frobenius in
private lemma matrixToJointCLM_jointHessianMatrix {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    matrixToJointCLM d m (jointHessianMatrix f x θ ξ) =
      fderiv ℝ (gradient fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ) (WithLp.toLp 2 (x, θ)) := by
  ext z
  change (jointEuclideanEquiv d m).symm
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (jointHessianMatrix f x θ ξ) (jointEuclideanEquiv d m z)) = _
  rw [toEuclideanCLM_jointHessianMatrix]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.symm_apply_apply]

section RepairedPermutation

variable {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
  {Θ : Set (EuclideanSpace ℝ (Fin m))}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
  {M L μ L_joint : ℝ}
  (hObj : IsParametricSgdObj Θ f M L μ) (hConv : Convex ℝ Θ) (hL_joint : 0 ≤ L_joint)
  (hLipJoint : ∀ (x₁ x₂ : EuclideanSpace ℝ (Fin d)), ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ ξ : Ξ,
    ‖gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x₁, θ₁)) -
      gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x₂, θ₂))‖ ≤
      L_joint * ‖WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)‖)
  (hInt₀ : ∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ θ₀ ∈ Θ,
    Integrable (fun ξ ↦ f x₀ θ₀ ξ) P ∧
    Integrable (fun ξ ↦ gradient
      (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x₀, θ₀))) P)

include hObj in
private lemma measurable_gradient_rescaledJointObj
    (x₀ : EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin m))
    {z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))} (hz : z.ofLp.2 ∈ Θ) :
    Measurable fun ξ ↦ gradient (fun w ↦ rescaledJointObj f x₀ θ₀ w ξ) z := by
  have hres : Measurable (fun ξ ↦ rescaledJointObj f x₀ θ₀ z ξ) := by
    simp_rw [rescaledJointObj_apply]; exact (hObj.measurable z.ofLp.1 hz).div_const _
  have hm1 : Measurable fun ξ ↦
      (‖z - WithLp.toLp 2 (x₀, θ₀)‖ ^ 2 + 1)⁻¹ •
        gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          f w.ofLp.1 w.ofLp.2 ξ) z :=
    (hObj.measurable_gradient_joint z.ofLp.1 hz).const_smul
      (‖z - WithLp.toLp 2 (x₀, θ₀)‖ ^ 2 + 1)⁻¹
  have hm2 : Measurable fun ξ ↦
      (2 * rescaledJointObj f x₀ θ₀ z ξ / (‖z - WithLp.toLp 2 (x₀, θ₀)‖ ^ 2 + 1)) •
        (z - WithLp.toLp 2 (x₀, θ₀)) :=
    ((hres.const_mul 2).div_const _).smul_const (z - WithLp.toLp 2 (x₀, θ₀))
  have heq : (fun ξ ↦
      (‖z - WithLp.toLp 2 (x₀, θ₀)‖ ^ 2 + 1)⁻¹ •
        gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          f w.ofLp.1 w.ofLp.2 ξ) z -
      (2 * rescaledJointObj f x₀ θ₀ z ξ / (‖z - WithLp.toLp 2 (x₀, θ₀)‖ ^ 2 + 1)) •
        (z - WithLp.toLp 2 (x₀, θ₀))) =
      fun ξ ↦ gradient (fun w ↦ rescaledJointObj f x₀ θ₀ w ξ) z :=
    funext fun ξ ↦
      (hasGradientAt_rescaledJointObj (x₀ := x₀) (θ₀ := θ₀) hObj.isOpen (hObj.contDiffOn ξ)
        hz).gradient.symm
  exact Eq.mp (congrArg Measurable heq) (hm1.sub hm2)

include hObj hConv hL_joint hLipJoint in
private lemma integrable_rescaledJointObj
    {x₀ : EuclideanSpace ℝ (Fin d)} {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ₀ ∈ Θ)
    (hf₀ : Integrable (fun ξ ↦ f x₀ θ₀ ξ) P)
    (hg₀ : Integrable (fun ξ ↦ gradient
      (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x₀, θ₀))) P)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))} (hz : z.ofLp.2 ∈ Θ) :
    Integrable (fun ξ ↦ rescaledJointObj f x₀ θ₀ z ξ) P := by
  have hmeas : Measurable (fun ξ ↦ rescaledJointObj f x₀ θ₀ z ξ) := by
    simp_rw [rescaledJointObj_apply]; exact (hObj.measurable z.ofLp.1 hz).div_const _
  refine ((hf₀.abs.add hg₀.norm).add (integrable_const (L_joint / 2))).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_rescaledJointObj_le (x₀ := x₀) hObj.isOpen hConv hL_joint (hObj.contDiffOn ξ)
    (fun x₁ x₂ θ₁ h₁ θ₂ h₂ ↦ hLipJoint x₁ x₂ θ₁ h₁ θ₂ h₂ ξ) hθ₀ hz

include hObj hConv hL_joint hLipJoint in
private lemma integrable_gradient_rescaledJointObj
    {x₀ : EuclideanSpace ℝ (Fin d)} {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ₀ ∈ Θ)
    (hf₀ : Integrable (fun ξ ↦ f x₀ θ₀ ξ) P)
    (hg₀ : Integrable (fun ξ ↦ gradient
      (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x₀, θ₀))) P)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))} (hz : z.ofLp.2 ∈ Θ) :
    Integrable (fun ξ ↦ gradient (fun w ↦ rescaledJointObj f x₀ θ₀ w ξ) z) P := by
  refine (((hg₀.norm.const_mul 3).add (integrable_const (2 * L_joint))).add
      (hf₀.abs.const_mul 2)).mono'
    (measurable_gradient_rescaledJointObj hObj x₀ θ₀ hz).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  exact norm_gradient_rescaledJointObj_le (x₀ := x₀) hObj.isOpen hConv hL_joint
    (hObj.contDiffOn ξ) (fun x₁ x₂ θ₁ h₁ θ₂ h₂ ↦ hLipJoint x₁ x₂ θ₁ h₁ θ₂ h₂ ξ) hθ₀ hz

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace in
open scoped Matrix.Norms.Frobenius in
include hObj hL_joint hLipJoint in
/-- Under `IsParametricSgdObj` and `L_joint`-Lipschitz full joint gradient, `ξ ↦ jointHessianMatrix
f x θ ξ` is `P`-integrable for every `x ∈ ℝ^d` and `θ ∈ Θ`. -/
theorem integrable_jointHessianMatrix_of_lipschitz_joint_gradient
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    Integrable (fun ξ ↦ jointHessianMatrix f x θ ξ) P :=
  (integrable_const (μ := P) (Real.sqrt (d + m) * L_joint)).mono'
    (aestronglyMeasurable_matrix (hObj.measurable_jointHessianMatrix x hθ))
    (Eventually.of_forall fun ξ ↦ frobenius_jointHessianMatrix_le_of_lipschitz_gradient
      hObj.isOpen hL_joint (fun x₁ x₂ θ₁ h₁ θ₂ h₂ ↦ hLipJoint x₁ x₂ θ₁ h₁ θ₂ h₂ ξ) hθ)

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace in
open scoped Matrix.Norms.Frobenius in
include hObj hL_joint hLipJoint in
private lemma integrable_fderiv_gradient_joint
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    Integrable (fun ξ ↦ fderiv ℝ
      (gradient fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x, θ))) P :=
  ((matrixToJointCLM d m).integrable_comp
    (integrable_jointHessianMatrix_of_lipschitz_joint_gradient (P := P) hObj hL_joint hLipJoint
      x hθ)).congr (Eventually.of_forall fun ξ ↦ matrixToJointCLM_jointHessianMatrix f x θ ξ)

section FullRepaired

include hObj hConv hL_joint hLipJoint hInt₀

/-- Under convex `Θ`, `L_joint`-Lipschitz full joint gradient, and basepoint integrability at some
`(x₀, θ₀) ∈ ℝ^d × Θ`, `ξ ↦ f x θ ξ` is `P`-integrable for every `x ∈ ℝ^d` and `θ ∈ Θ`. -/
theorem integrable_obj_of_lipschitz_joint_gradient
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    Integrable (fun ξ ↦ f x θ ξ) P := by
  obtain ⟨x₀, θ₀, hθ₀, hf₀, hg₀⟩ := hInt₀
  let z := WithLp.toLp 2 (x, θ)
  exact ((integrable_rescaledJointObj hObj hConv hL_joint hLipJoint hθ₀ hf₀ hg₀
      (z := z) hθ).mul_const (‖z - WithLp.toLp 2 (x₀, θ₀)‖ ^ 2 + 1)).congr
    (Eventually.of_forall fun ξ ↦ rescaledJointObj_mul_norm_sub_sq_add_one f x₀ θ₀ z ξ)

/-- Under convex `Θ`, `L_joint`-Lipschitz full joint gradient, and basepoint integrability at some
`(x₀, θ₀) ∈ ℝ^d × Θ`, the joint gradient `ξ ↦ ∇_{(x,θ)} f(x, θ; ξ)` is `P`-integrable for every
`x ∈ ℝ^d` and `θ ∈ Θ`. -/
theorem integrable_gradient_joint_of_lipschitz_joint_gradient
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    Integrable (fun ξ ↦ gradient
      (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x, θ))) P := by
  obtain ⟨x₀, θ₀, hθ₀, hf₀, hg₀⟩ := hInt₀
  let z := WithLp.toLp 2 (x, θ)
  have hg_int := integrable_rescaledJointObj hObj hConv hL_joint hLipJoint hθ₀ hf₀ hg₀ (z := z) hθ
  have hdg_int := integrable_gradient_rescaledJointObj hObj hConv hL_joint hLipJoint hθ₀ hf₀ hg₀
    (z := z) hθ
  exact ((hdg_int.smul (‖z - WithLp.toLp 2 (x₀, θ₀)‖ ^ 2 + 1)).add
      ((hg_int.const_mul 2).smul_const (z - WithLp.toLp 2 (x₀, θ₀)))).congr
    (Eventually.of_forall fun ξ ↦
      (gradient_joint_eq_rescaled (x₀ := x₀) (θ₀ := θ₀) hObj.isOpen (hObj.contDiffOn ξ) hθ).symm)

/-- First-order expectation-gradient permutation on `ℝ^d × Θ` proved via differentiation under the
integral of `rescaledJointObj` and the product identity `F(z) = G(z) (‖z - z₀‖² + 1)`. -/
theorem hasGradientAt_integral_joint_of_lipschitz_joint_gradient
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    HasGradientAt
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        ∫ ξ, f z.ofLp.1 z.ofLp.2 ξ ∂P)
      (∫ ξ, gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x, θ)) ∂P)
      (WithLp.toLp 2 (x, θ)) := by
  obtain ⟨x₀, θ₀, hθ₀, hf₀, hg₀⟩ := hInt₀
  let Z := WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))
  let U : Set Z := WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ)
  let z₀ : Z := WithLp.toLp 2 (x₀, θ₀)
  let z : Z := WithLp.toLp 2 (x, θ)
  let G : Z → ℝ := fun w ↦ ∫ ξ, rescaledJointObj f x₀ θ₀ w ξ ∂P
  have hU : U ∈ 𝓝 z := (isOpen_jointDomain hObj.isOpen).mem_nhds ⟨trivial, hθ⟩
  have hB : Integrable (fun ξ ↦ 3 * ‖gradient (fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ξ) z₀‖ +
      2 * L_joint + 2 * |f x₀ θ₀ ξ|) P :=
    ((hg₀.norm.const_mul 3).add (integrable_const _)).add (hf₀.abs.const_mul 2)
  have hG_fderiv : HasFDerivAt G
      (∫ ξ, toDual ℝ Z (gradient (fun u ↦ rescaledJointObj f x₀ θ₀ u ξ) z) ∂P) z := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun w ξ ↦ rescaledJointObj f x₀ θ₀ w ξ)
      (F' := fun w ξ ↦ toDual ℝ Z (gradient (fun u ↦ rescaledJointObj f x₀ θ₀ u ξ) w))
      (s := U) hU ?_ (integrable_rescaledJointObj hObj hConv hL_joint hLipJoint hθ₀ hf₀ hg₀ hθ)
      ((toDual ℝ Z).continuous.comp_aestronglyMeasurable
        (measurable_gradient_rescaledJointObj hObj x₀ θ₀ hθ).aestronglyMeasurable) ?_ hB ?_
    · filter_upwards [hU] with w hw
      have hres : Measurable (fun ξ ↦ rescaledJointObj f x₀ θ₀ w ξ) := by
        simp_rw [rescaledJointObj_apply]; exact (hObj.measurable w.ofLp.1 hw.2).div_const _
      exact hres.aestronglyMeasurable
    · exact Eventually.of_forall fun ξ w hw ↦ by
        rw [LinearIsometryEquiv.norm_map]
        exact norm_gradient_rescaledJointObj_le (x₀ := x₀) hObj.isOpen hConv hL_joint
          (hObj.contDiffOn ξ) (fun x₁ x₂ θ₁ h₁ θ₂ h₂ ↦ hLipJoint x₁ x₂ θ₁ h₁ θ₂ h₂ ξ) hθ₀ hw.2
    · exact Eventually.of_forall fun ξ w hw ↦
        hasGradientAt_iff_hasFDerivAt.mp
          (hasGradientAt_rescaledJointObj (x₀ := x₀) (θ₀ := θ₀) hObj.isOpen (hObj.contDiffOn ξ)
            hw.2).differentiableAt.hasGradientAt
  have hdg_int := integrable_gradient_rescaledJointObj hObj hConv hL_joint hLipJoint hθ₀ hf₀ hg₀
    (z := z) hθ
  have hg_int := integrable_rescaledJointObj hObj hConv hL_joint hLipJoint hθ₀ hf₀ hg₀ (z := z) hθ
  have hcomm : (∫ ξ, toDual ℝ Z (gradient (fun u ↦ rescaledJointObj f x₀ θ₀ u ξ) z) ∂P) =
      toDual ℝ Z (∫ ξ, gradient (fun u ↦ rescaledJointObj f x₀ θ₀ u ξ) z ∂P) :=
    (toDual ℝ Z).toContinuousLinearEquiv.integral_comp_comm
      (μ := P) (fun ξ ↦ gradient (fun u ↦ rescaledJointObj f x₀ θ₀ u ξ) z)
  rw [hcomm] at hG_fderiv
  have hq : HasFDerivAt (fun w : Z ↦ ‖w - z₀‖ ^ 2 + 1)
      (toDual ℝ Z ((2 : ℝ) • (z - z₀))) z :=
    hasGradientAt_iff_hasFDerivAt.mp ((TauCeti.hasGradientAt_norm_sq_sub z₀ z).add_const 1)
  have heq_F : (fun w : Z ↦ ∫ ξ, f w.ofLp.1 w.ofLp.2 ξ ∂P) =
      fun w ↦ G w * (‖w - z₀‖ ^ 2 + 1) := by
    ext w; simp_rw [← rescaledJointObj_mul_norm_sub_sq_add_one f x₀ θ₀ w, integral_mul_const]; rfl
  rw [heq_F, hasGradientAt_iff_hasFDerivAt]
  refine (hG_fderiv.mul hq).congr_fderiv ?_
  have hint_eq : (‖z - z₀‖ ^ 2 + 1) • ∫ ξ, gradient (fun u ↦ rescaledJointObj f x₀ θ₀ u ξ) z ∂P +
      G z • ((2 : ℝ) • (z - z₀)) =
      ∫ ξ, gradient (fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ξ) z ∂P := by
    have h1 : (‖z - z₀‖ ^ 2 + 1) • ∫ ξ, gradient (fun u ↦ rescaledJointObj f x₀ θ₀ u ξ) z ∂P =
        ∫ ξ, (‖z - z₀‖ ^ 2 + 1) • gradient (fun u ↦ rescaledJointObj f x₀ θ₀ u ξ) z ∂P :=
      (integral_smul _ _).symm
    have h2 : G z • ((2 : ℝ) • (z - z₀)) =
        ∫ ξ, (2 * rescaledJointObj f x₀ θ₀ z ξ) • (z - z₀) ∂P :=
      (integral_smul_const _ _).symm.trans (integral_congr_ae (Eventually.of_forall fun ξ ↦ by
        dsimp only; rw [smul_smul, mul_comm]))
    have h1_int : Integrable (fun ξ ↦ (‖z - z₀‖ ^ 2 + 1) •
        gradient (fun u ↦ rescaledJointObj f x₀ θ₀ u ξ) z) P :=
      hdg_int.smul (‖z - z₀‖ ^ 2 + 1)
    rw [h1, h2, ← integral_add h1_int ((hg_int.const_mul 2).smul_const _)]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦
      (gradient_joint_eq_rescaled (x₀ := x₀) (θ₀ := θ₀) hObj.isOpen (hObj.contDiffOn ξ) hθ).symm)
  ext v
  change G z * ⟪(2 : ℝ) • (z - z₀), v⟫_ℝ +
      (‖z - z₀‖ ^ 2 + 1) * ⟪∫ ξ, gradient (fun u ↦ rescaledJointObj f x₀ θ₀ u ξ) z ∂P, v⟫_ℝ =
    ⟪∫ ξ, gradient (fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ξ) z ∂P, v⟫_ℝ
  simp only [← hint_eq, inner_add_left, real_inner_smul_left]
  ring

/-- Exact equality `∇_{(x,θ)} (∫ f) = ∫ ∇_{(x,θ)} f` for every `x ∈ ℝ^d` and `θ ∈ Θ`. -/
theorem gradient_integral_joint_eq
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        ∫ ξ, f z.ofLp.1 z.ofLp.2 ξ ∂P) (WithLp.toLp 2 (x, θ)) =
      ∫ ξ, gradient (fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x, θ)) ∂P :=
  (hasGradientAt_integral_joint_of_lipschitz_joint_gradient hObj hConv hL_joint hLipJoint hInt₀
    x hθ).gradient

private lemma hasFDerivAt_gradient_integral_joint
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    HasFDerivAt
      (gradient fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        ∫ ξ, f z.ofLp.1 z.ofLp.2 ξ ∂P)
      (∫ ξ, fderiv ℝ
        (gradient fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x, θ)) ∂P)
      (WithLp.toLp 2 (x, θ)) := by
  let Z := WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))
  let U : Set Z := WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ)
  let z₀ : Z := WithLp.toLp 2 (x, θ)
  have hU : U ∈ 𝓝 z₀ := (isOpen_jointDomain hObj.isOpen).mem_nhds ⟨trivial, hθ⟩
  have hH_int := integrable_fderiv_gradient_joint (P := P) hObj hL_joint hLipJoint x hθ
  have hG₁ : HasFDerivAt
      (fun z : Z ↦ ∫ ξ, gradient (fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ξ) z ∂P)
      (∫ ξ, fderiv ℝ (gradient fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ξ) z₀ ∂P) z₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun z ξ ↦ gradient (fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ξ) z)
      (F' := fun z ξ ↦ fderiv ℝ (gradient fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ξ) z)
      (s := U) (bound := fun _ ↦ L_joint) hU ?_
      (integrable_gradient_joint_of_lipschitz_joint_gradient hObj hConv hL_joint hLipJoint
        hInt₀ x hθ)
      hH_int.aestronglyMeasurable ?_ (integrable_const (μ := P) L_joint) ?_
    · filter_upwards [hU] with z hz
      exact (hObj.measurable_gradient_joint z.ofLp.1 hz.2).aestronglyMeasurable
    · exact Eventually.of_forall fun ξ z hz ↦
        norm_fderiv_gradient_joint_le (x := z.ofLp.1) hObj.isOpen hL_joint
          (fun x₁ x₂ θ₁ h₁ θ₂ h₂ ↦ hLipJoint x₁ x₂ θ₁ h₁ θ₂ h₂ ξ) hz.2
    · exact Eventually.of_forall fun ξ z hz ↦
        (((contDiffAt_joint (z := z) hObj.isOpen (hObj.contDiffOn ξ) hz.2).gradient_right
          (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  refine hG₁.congr_of_eventuallyEq ?_
  filter_upwards [hU] with z hz
  exact gradient_integral_joint_eq hObj hConv hL_joint hLipJoint hInt₀ z.ofLp.1 hz.2

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace in
open scoped Matrix.Norms.Frobenius in
/-- Second-order expectation-Hessian permutation `∇²_{(x,θ)} (∫ f) = ∫ ∇²_{(x,θ)} f` for every
`x ∈ ℝ^d` and `θ ∈ Θ`. -/
theorem jointHessianMatrix_integral_eq
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    jointHessianMatrix (fun x' θ' (_ : Unit) ↦ ∫ ξ, f x' θ' ξ ∂P) x θ () =
      ∫ ξ, jointHessianMatrix f x θ ξ ∂P := by
  have hH_int := integrable_jointHessianMatrix_of_lipschitz_joint_gradient (P := P) hObj hL_joint
    hLipJoint x hθ
  have hfd := (hasFDerivAt_gradient_integral_joint hObj hConv hL_joint hLipJoint hInt₀ x hθ).fderiv
  have hcomm' : (∫ ξ, fderiv ℝ
      (gradient fun w : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f w.ofLp.1 w.ofLp.2 ξ) (WithLp.toLp 2 (x, θ)) ∂P) =
      matrixToJointCLM d m (∫ ξ, jointHessianMatrix f x θ ξ ∂P) :=
    (integral_congr_ae (Eventually.of_forall fun ξ ↦
      (matrixToJointCLM_jointHessianMatrix f x θ ξ).symm)).trans
      ((matrixToJointCLM d m).integral_comp_comm hH_int)
  ext a b
  rw [jointHessianMatrix_apply, hfd, hcomm']
  let A := ∫ ξ, jointHessianMatrix f x θ ξ ∂P
  change ⟪(jointEuclideanEquiv d m).symm
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A (jointEuclideanEquiv d m (jointBasisVec b))),
    jointBasisVec a⟫_ℝ = A a b
  have hb : jointEuclideanEquiv d m (jointBasisVec b) = EuclideanSpace.single b 1 := by
    rw [← jointEuclideanEquiv_symm_single, LinearIsometryEquiv.apply_symm_apply]
  rw [hb, ← jointEuclideanEquiv_symm_single a, LinearIsometryEquiv.inner_map_map,
    EuclideanSpace.inner_single_right, one_mul, Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct]

/-- Full joint `C^2` regularity of the expected objective `z ↦ ∫ ξ, f(z; ξ) ∂P` on
`WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ)`. -/
theorem contDiffOn_integral_joint_of_lipschitz_joint_gradient :
    ContDiffOn ℝ 2
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        ∫ ξ, f z.ofLp.1 z.ofLp.2 ξ ∂P)
      (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ)) := by
  let Z := WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))
  let U : Set Z := WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ)
  let F : Z → ℝ := fun z ↦ ∫ ξ, f z.ofLp.1 z.ofLp.2 ξ ∂P
  have hU_open : IsOpen U := isOpen_jointDomain hObj.isOpen
  have hH_int : ∀ z : Z, z.ofLp.2 ∈ Θ →
      Integrable (fun ξ ↦ fderiv ℝ (gradient fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ξ) z) P :=
    fun z hz ↦ integrable_fderiv_gradient_joint (P := P) hObj hL_joint hLipJoint z.ofLp.1 hz
  have hcont_hess : ContinuousOn (fderiv ℝ (gradient F)) U := by
    rw [Metric.continuousOn_iff]
    intro z₁ hz₁ ε hε
    refine ⟨ε / (M + 1), div_pos hε (by linarith [hObj.M_nonneg]), fun z₂ hz₂ hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    have hfd1 := (hasFDerivAt_gradient_integral_joint hObj hConv hL_joint hLipJoint hInt₀
      z₁.ofLp.1 hz₁.2).fderiv
    have hfd2 := (hasFDerivAt_gradient_integral_joint hObj hConv hL_joint hLipJoint hInt₀
      z₂.ofLp.1 hz₂.2).fderiv
    change ‖fderiv ℝ (gradient F) z₂ - fderiv ℝ (gradient F) z₁‖ < ε
    rw [show z₁ = WithLp.toLp 2 (z₁.ofLp.1, z₁.ofLp.2) from rfl,
      show z₂ = WithLp.toLp 2 (z₂.ofLp.1, z₂.ofLp.2) from rfl, hfd1, hfd2,
      ← integral_sub (hH_int z₂ hz₂.2) (hH_int z₁ hz₁.2)]
    have hle : ‖∫ ξ, (fderiv ℝ (gradient fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ξ) z₂ -
        fderiv ℝ (gradient fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ξ) z₁) ∂P‖ ≤ M * ‖z₂ - z₁‖ := by
      open scoped Matrix.Norms.Frobenius in
      calc
        ‖∫ ξ, (fderiv ℝ (gradient fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ξ) z₂ -
            fderiv ℝ (gradient fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ξ) z₁) ∂P‖
            ≤ ∫ ξ, ‖fderiv ℝ (gradient fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ξ) z₂ -
                fderiv ℝ (gradient fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ξ) z₁‖ ∂P :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Ξ, M * ‖z₂ - z₁‖ ∂P :=
          integral_mono ((hH_int z₂ hz₂.2).sub (hH_int z₁ hz₁.2)).norm (integrable_const _)
            fun ξ ↦ (norm_fderiv_gradient_sub_le_jointHessianMatrix f z₂.ofLp.1 z₁.ofLp.1
              z₂.ofLp.2 z₁.ofLp.2 ξ).trans
              (hObj.lipschitz_jointHessian z₂.ofLp.1 z₁.ofLp.1 hz₂.2 hz₁.2 ξ)
        _ = M * ‖z₂ - z₁‖ := by simp
    have hlt : (M + 1) * ‖z₂ - z₁‖ < ε :=
      (lt_div_iff₀' (by linarith [hObj.M_nonneg])).mp hdist
    linarith [norm_nonneg (z₂ - z₁)]
  have hc1_grad : ContDiffOn ℝ 1 (gradient F) U := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU_open]
    refine ⟨fun z hz ↦ (hasFDerivAt_gradient_integral_joint hObj hConv hL_joint hLipJoint hInt₀
      z.ofLp.1 hz.2).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr hcont_hess⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU_open]
  refine ⟨fun z hz ↦ (hasGradientAt_integral_joint_of_lipschitz_joint_gradient hObj hConv hL_joint
    hLipJoint hInt₀ z.ofLp.1 hz.2).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ((toDual ℝ Z).toContinuousLinearEquiv.contDiff.comp_contDiffOn hc1_grad).congr
    fun z hz ↦ ?_
  have hgrad := hasGradientAt_integral_joint_of_lipschitz_joint_gradient hObj hConv hL_joint
    hLipJoint hInt₀ z.ofLp.1 hz.2
  dsimp only [Function.comp_apply, F]
  rw [show z = WithLp.toLp 2 (z.ofLp.1, z.ofLp.2) from rfl, hgrad.hasFDerivAt.fderiv,
    hgrad.gradient]
  rfl

end FullRepaired

end RepairedPermutation

end Papers.arxiv_2405_15894
