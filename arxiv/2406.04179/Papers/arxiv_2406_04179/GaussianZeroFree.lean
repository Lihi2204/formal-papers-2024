module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the zeros of
   partition functions with multi-spin interactions", arXiv:2406.04179,
   https://arxiv.org/abs/2406.04179, DOI: https://doi.org/10.4171/aihpd/228. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04179.AngleInequalities
public import Papers.arxiv_2406_04179.GaussianLogLipschitz
public import Papers.arxiv_2406_04179.TrigGaussianBounds

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Gaussian Multi-Spin Partition Function Zero-Free Region and Radial Truncation Convergence

Formalization of Theorem `(1.2)`, bounds `(1.2.1)`–`(1.2.2)`, and the radial truncation and
Hurwitz limit argument of Section `(3.1)` of Alexander Barvinok, *On the zeros of partition
functions with multi-spin interactions* (`arXiv:2406.04179`,
`main.tex`).

## Main declarations

* **Gaussian log-Lipschitz parameter**:
  `Papers.arxiv_2406_04179.gaussianLogLipParam`,
  `Papers.arxiv_2406_04179.gaussianLogLipParam_def`,
  `Papers.arxiv_2406_04179.gaussianLogLipParam_nonneg`,
  `Papers.arxiv_2406_04179.gaussianLogLipParam_le_pi_div_six`,
  `Papers.arxiv_2406_04179.gaussianLogLipParam_sq_mul_lt_one`,
  `Papers.arxiv_2406_04179.exp_neg_pi_sq_div_thirtytwo_le_sqrt_gaussianLogLipParam`.
* **Gaussian marginal induction**:
  `Papers.arxiv_2406_04179.continuous_condExpFinset_gaussian_exp_sum`,
  `Papers.arxiv_2406_04179.condExpFinset_gaussian_ne_zero_and_local_step`,
  `Papers.arxiv_2406_04179.norm_condExpFinset_gaussian_ge`.
* **Zero-free disc and magnitude bounds on `stdGaussianPi` and `stdGaussian`**:
  `Papers.arxiv_2406_04179.integral_exp_sum_ne_zero_stdGaussianPi_of_le`,
  `Papers.arxiv_2406_04179.integral_exp_sum_ne_zero_stdGaussianPi`,
  `Papers.arxiv_2406_04179.norm_integral_exp_sum_bounds_stdGaussianPi`,
  `Papers.arxiv_2406_04179.IsEuclideanOneLipschitzL1`,
  `Papers.arxiv_2406_04179.DependsOnEuclideanCoords`,
  `Papers.arxiv_2406_04179.integral_exp_sum_ne_zero_stdGaussian`,
  `Papers.arxiv_2406_04179.norm_integral_exp_sum_bounds_stdGaussian`.
* **Section `(3.1)` entireness and quantitative radial truncation convergence**:
  `Papers.arxiv_2406_04179.differentiable_integral_exp_sum_stdGaussianPi`,
  `Papers.arxiv_2406_04179.norm_integral_exp_sum_sub_radialProjBall_le_stdGaussianPi`,
  `Papers.arxiv_2406_04179.tendstoLocallyUniformly_stdGaussianPi_radialProjBall`.
* **Non-vacuity witness**:
  `Papers.arxiv_2406_04179.exists_nondegenerate_stdGaussian_zeroFree_witness`.

## Source correspondence

In `main.tex` (`arXiv:2406.04179`):
* Theorem `(1.2)` and bounds `(1.2.1)`–`(1.2.2)` (lines 69–87):
  `integral_exp_sum_ne_zero_stdGaussianPi`, `norm_integral_exp_sum_bounds_stdGaussianPi`,
  `integral_exp_sum_ne_zero_stdGaussian`, `norm_integral_exp_sum_bounds_stdGaussian`.
* Section `(3.1)` radial truncation convergence, entireness, and Hurwitz zero-freeness
  (lines 347–366): `differentiable_integral_exp_sum_stdGaussianPi`,
  `norm_integral_exp_sum_sub_radialProjBall_le_stdGaussianPi`,
  `tendstoLocallyUniformly_stdGaussianPi_radialProjBall`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04179

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Real Topology

/-! ### 1. Gaussian Log-Lipschitz Parameter -/

section GaussianLogLipParam

/-- Single-coordinate Gaussian log-Lipschitz constant
`Θ(r) = (1 / (6 * √(r - 1))) * exp ((r - 1) * π ^ 2 / (32 * r))` governing the inductive
propagation of complex exponential step bounds across Gaussian marginals. -/
noncomputable def gaussianLogLipParam (r : ℕ) : ℝ :=
  (1 / (6 * Real.sqrt ((r : ℝ) - 1))) * Real.exp (((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ)))

/-- Definitional equation for `gaussianLogLipParam`. -/
theorem gaussianLogLipParam_def (r : ℕ) :
    gaussianLogLipParam r =
      (1 / (6 * Real.sqrt ((r : ℝ) - 1))) *
        Real.exp (((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ))) := by
  rfl

/-- For every `r : ℕ`, `0 ≤ gaussianLogLipParam r`. -/
theorem gaussianLogLipParam_nonneg (r : ℕ) : 0 ≤ gaussianLogLipParam r := by
  rw [gaussianLogLipParam_def]; positivity

/-- For `2 ≤ r`, `gaussianLogLipParam r ≤ π / 6`. -/
theorem gaussianLogLipParam_le_pi_div_six {r : ℕ} (hr : 2 ≤ r) :
    gaussianLogLipParam r ≤ Real.pi / 6 := by
  rw [gaussianLogLipParam_def]; exact (exp_neg_pi_sq_div_thirtytwo_le_sqrt_gaussian hr).2.1

/-- For `2 ≤ r`, `Θ ^ 2 * (1 + Θ) ^ 2 < 1` where `Θ = gaussianLogLipParam r`. -/
theorem gaussianLogLipParam_sq_mul_lt_one {r : ℕ} (hr : 2 ≤ r) :
    gaussianLogLipParam r ^ 2 * (1 + gaussianLogLipParam r) ^ 2 < 1 := by
  have h0 : 0 ≤ gaussianLogLipParam r := gaussianLogLipParam_nonneg r
  have hub : gaussianLogLipParam r ≤ 0.524 :=
    (gaussianLogLipParam_le_pi_div_six hr).trans (by linarith [Real.pi_lt_d4])
  have hsq : gaussianLogLipParam r ^ 2 ≤ 0.275 := by nlinarith
  have h1sq : (1 + gaussianLogLipParam r) ^ 2 ≤ 2.33 := by nlinarith
  nlinarith

/-- For `2 ≤ r`, `exp (-π ^ 2 / (32 * r)) ≤ √(1 - Θ ^ 2 * (1 + Θ) ^ 2)` where
`Θ = gaussianLogLipParam r`. -/
theorem exp_neg_pi_sq_div_thirtytwo_le_sqrt_gaussianLogLipParam {r : ℕ} (hr : 2 ≤ r) :
    Real.exp (-Real.pi ^ 2 / (32 * (r : ℝ))) ≤
      Real.sqrt (1 - gaussianLogLipParam r ^ 2 * (1 + gaussianLogLipParam r) ^ 2) := by
  rw [gaussianLogLipParam_def]; exact (exp_neg_pi_sq_div_thirtytwo_le_sqrt_gaussian hr).2.2

end GaussianLogLipParam

/-! ### 2. Continuous Gaussian Marginal Induction -/

section GaussianMarginalInduction

private lemma sum_dite_mem_eq_subtype' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (g : S → ℝ) :
    (∑ j : ι, if hj : j ∈ S then g ⟨j, hj⟩ else 0) = ∑ j : S, g j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have hzero :
      ∑ j ∈ Finset.univ.filter (· ∉ S), (if hj : j ∈ S then g ⟨j, hj⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2])

private lemma sum_abs_updateFinset_le' {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (x₀ : ι → ℝ) (y : S → ℝ) :
    ∑ j : ι, |Function.updateFinset x₀ S y j| ≤ (∑ j : ι, |x₀ j|) + ∑ j : S, |y j| := by
  calc
    ∑ j : ι, |Function.updateFinset x₀ S y j|
        ≤ ∑ j : ι, (|x₀ j| + if hj : j ∈ S then |y ⟨j, hj⟩| else 0) :=
          Finset.sum_le_sum fun j _ ↦ by
            by_cases hj : j ∈ S <;> simp [Function.updateFinset_def, hj]
    _ = (∑ j : ι, |x₀ j|) + ∑ j : ι, (if hj : j ∈ S then |y ⟨j, hj⟩| else 0) :=
          Finset.sum_add_distrib
    _ = (∑ j : ι, |x₀ j|) + ∑ j : S, |y j| := by
          rw [sum_dite_mem_eq_subtype' S fun j ↦ |y j|]

private lemma sum_abs_update_sub_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (k : ι) (a b : ℝ) :
    ∑ j : ι, |Function.update x k b j - Function.update x k a j| = |a - b| := by
  have h1 : ∑ j : ι, |Function.update x k b j - Function.update x k a j| =
      |Function.update x k b k - Function.update x k a k| :=
    Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun j _ hjk ↦ by
      simp [Function.update_of_ne hjk]
  rw [h1, Function.update_self, Function.update_self, abs_sub_comm]

private lemma norm_sum_lip_le {ι κ : Type*} [Fintype ι] {s : Finset κ} {φ : κ → (ι → ℝ) → ℂ}
    (hlip : ∀ i ∈ s, IsOneLipschitzL1 (φ i)) (y : ι → ℝ) :
    ‖∑ i ∈ s, φ i y‖ ≤ (∑ i ∈ s, ‖φ i 0‖) + (s.card : ℝ) * ∑ j : ι, |y j| :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦
    (hlip i hi).norm_le_norm_zero_add_sum_abs y).trans_eq (by
    simp [Finset.sum_add_distrib, nsmul_eq_mul]))

private lemma continuous_updateFinset_right {ι : Type*} [DecidableEq ι] (x : ι → ℝ)
    (S : Finset ι) : Continuous (fun w : S → ℝ ↦ Function.updateFinset x S w) :=
  continuous_pi_iff.mpr fun j ↦ by
    by_cases hj : j ∈ S
    · simpa [Function.updateFinset_def, hj] using continuous_apply (⟨j, hj⟩ : S)
    · simpa [Function.updateFinset_def, hj] using continuous_const

private lemma norm_exp_mul_sum_updateFinset_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset κ} {φ : κ → (ι → ℝ) → ℂ} (hlip : ∀ i ∈ s, IsOneLipschitzL1 (φ i))
    (z : ℂ) (T : Finset ι) (y : ι → ℝ) (u : T → ℝ) :
    ‖Complex.exp (z * ∑ i ∈ s, φ i (Function.updateFinset y T u))‖ ≤
      Real.exp (‖z‖ * ((∑ i ∈ s, ‖φ i 0‖) + (s.card : ℝ) * ∑ j : ι, |y j|)) *
      Real.exp (‖z‖ * (s.card : ℝ) * ∑ j : T, |u j|) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 := norm_sum_lip_le hlip (Function.updateFinset y T u)
  have h2 := sum_abs_updateFinset_le' T y u
  have h3 : (z * ∑ i ∈ s, φ i (Function.updateFinset y T u)).re ≤
      ‖z‖ * ‖∑ i ∈ s, φ i (Function.updateFinset y T u)‖ :=
    (Complex.re_le_norm _).trans (norm_mul _ _).le
  have h4 : ‖z‖ * ‖∑ i ∈ s, φ i (Function.updateFinset y T u)‖ ≤
      ‖z‖ * ((∑ i ∈ s, ‖φ i 0‖) + (s.card : ℝ) * ((∑ j : ι, |y j|) + ∑ j : T, |u j|)) := by
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith [show (0 : ℝ) ≤ (s.card : ℝ) from Nat.cast_nonneg _]
  linarith [show ‖z‖ * ((∑ i ∈ s, ‖φ i 0‖) + (s.card : ℝ) * ((∑ j : ι, |y j|) + ∑ j : T, |u j|)) =
      ‖z‖ * ((∑ i ∈ s, ‖φ i 0‖) + (s.card : ℝ) * ∑ j : ι, |y j|) +
      ‖z‖ * (s.card : ℝ) * ∑ j : T, |u j| by ring]

/-- For any finite sum of `IsOneLipschitzL1` potentials `φ i` and any coordinate subset `S`, the
Gaussian conditional expectation `x ↦ condExpFinset (fun _ ↦ gaussianReal 0 1) S (fun y ↦ exp (z *
∑ i ∈ s, φ i y)) x` is continuous on `ι → ℝ`. -/
theorem continuous_condExpFinset_gaussian_exp_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset κ} {φ : κ → (ι → ℝ) → ℂ} (hlip : ∀ i ∈ s, IsOneLipschitzL1 (φ i))
    (z : ℂ) (S : Finset ι) :
    Continuous (condExpFinset (fun _ : ι ↦ gaussianReal 0 1) S
      (fun y : ι → ℝ ↦ Complex.exp (z * ∑ i ∈ s, φ i y))) := by
  rw [continuous_iff_continuousAt]; intro x₀
  let μS : Measure (S → ℝ) := stdGaussianPi S
  let F : (ι → ℝ) → (S → ℝ) → ℂ := fun x y ↦
    Complex.exp (z * ∑ i ∈ s, φ i (Function.updateFinset x S y))
  have hF_bound : ∀ᶠ x in 𝓝 x₀, ∀ᵐ y ∂μS, ‖F x y‖ ≤
      Real.exp (‖z‖ * ((∑ i ∈ s, ‖φ i 0‖) + (s.card : ℝ) * ((∑ j : ι, |x₀ j|) +
        (Fintype.card ι : ℝ)))) * Real.exp (‖z‖ * (s.card : ℝ) * ∑ j : S, |y j|) := by
    filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    refine ae_of_all _ fun y ↦ (norm_exp_mul_sum_updateFinset_le hlip z S x y).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have hsum : ∑ j : ι, |x j| ≤ (∑ j : ι, |x₀ j|) + (Fintype.card ι : ℝ) := by
      calc
        ∑ j : ι, |x j| ≤ ∑ j : ι, (|x₀ j| + 1) := Finset.sum_le_sum fun j _ ↦ by
          have h1 : |x j - x₀ j| ≤ 1 := (norm_le_pi_norm (x - x₀) j).trans hx.le
          linarith [abs_sub_abs_le_abs_sub (x j) (x₀ j)]
        _ = (∑ j : ι, |x₀ j|) + (Fintype.card ι : ℝ) := by
              simp [Finset.sum_add_distrib, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith [show (0 : ℝ) ≤ (s.card : ℝ) from Nat.cast_nonneg _]
  have hF_lim : ∀ᵐ y ∂μS, Tendsto (fun x ↦ F x y) (𝓝 x₀) (𝓝 (F x₀ y)) := ae_of_all _ fun y ↦ by
    have hupd : Continuous (fun x : ι → ℝ ↦ Function.updateFinset x S y) :=
      continuous_pi_iff.mpr fun j ↦ by
        by_cases hj : j ∈ S
        · simpa [Function.updateFinset_def, hj] using continuous_const
        · simpa [Function.updateFinset_def, hj] using continuous_apply j
    exact (Complex.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum s fun i hi ↦ (hlip i hi).continuous.comp hupd))).continuousAt.tendsto
  convert continuousAt_of_dominated (Eventually.of_forall fun x ↦
    (IsOneLipschitzL1.integrable_exp_mul_sum_updateFinset_stdGaussianPi hlip z S x).1)
    hF_bound ((integrable_exp_mul_sum_abs_stdGaussianPi (ι := S)
      (‖z‖ * (s.card : ℝ))).const_mul _) hF_lim using 1
  ext x; rw [condExpFinset_def, ← stdGaussianPi_def]

private lemma condExpFinset_gaussian_norm_step {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset κ} {φ : κ → (ι → ℝ) → ℂ} {r : ℕ} (hr : 2 ≤ r)
    (hlip : ∀ i ∈ s, IsOneLipschitzL1 (φ i))
    {z : ℂ} {S : Finset ι} {j₀ : ι} (hj₀ : j₀ ∈ S)
    (hstep_prev : ∀ x : ι → ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ a b : ℝ, |a - b| ≤ δ → ∃ d : ℂ,
        condExpFinset (fun _ : ι ↦ gaussianReal 0 1) (S.erase j₀)
          (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) (Function.update x j₀ b) =
        condExpFinset (fun _ : ι ↦ gaussianReal 0 1) (S.erase j₀)
          (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) (Function.update x j₀ a) * Complex.exp d ∧
        ‖d‖ ≤ (gaussianLogLipParam r + ε) * |a - b|)
    (hne_prev : ∀ x : ι → ℝ,
      condExpFinset (fun _ : ι ↦ gaussianReal 0 1) (S.erase j₀)
        (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) x ≠ 0)
    (x : ι → ℝ) :
    Real.sqrt (1 - gaussianLogLipParam r ^ 2 * (1 + gaussianLogLipParam r) ^ 2) *
      condExpFinset (fun _ : ι ↦ gaussianReal 0 1) {j₀}
        (fun y ↦ ‖condExpFinset (fun _ : ι ↦ gaussianReal 0 1) (S.erase j₀)
          (fun w ↦ Complex.exp (z * ∑ i ∈ s, φ i w)) y‖) x ≤
      ‖condExpFinset (fun _ : ι ↦ gaussianReal 0 1) S
        (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) x‖ ∧
    condExpFinset (fun _ : ι ↦ gaussianReal 0 1) S
      (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) x ≠ 0 := by
  let μ : ι → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let f : (ι → ℝ) → ℂ := fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)
  have hupd_cont : Continuous (fun t : ℝ ↦ Function.update x j₀ t) :=
    continuous_pi_iff.mpr fun j ↦ by
      by_cases hj : j = j₀
      · subst hj
        have hfun : (fun t : ℝ ↦ Function.update x j t j) = id :=
          funext fun t ↦ Function.update_self j t x
        rw [hfun]; exact continuous_id
      · have hfun : (fun t : ℝ ↦ Function.update x j₀ t j) = fun _ ↦ x j :=
          funext fun t ↦ Function.update_of_ne hj t x
        rw [hfun]; exact continuous_const
  have hFc : Continuous (fun t : ℝ ↦ condExpFinset μ (S.erase j₀) f (Function.update x j₀ t)) :=
    (continuous_condExpFinset_gaussian_exp_sum hlip z (S.erase j₀)).comp hupd_cont
  have hf_int_S : Integrable (fun w : S → ℝ ↦ f (Function.updateFinset x S w))
      (Measure.pi fun _ : S ↦ gaussianReal 0 1) := by
    rw [← stdGaussianPi_def]
    exact IsOneLipschitzL1.integrable_exp_mul_sum_updateFinset_stdGaussianPi hlip z S x
  rw [condExpFinset_erase μ hj₀ hf_int_S, condExpFinset_singleton]
  exact ⟨norm_integral_gaussianReal_ge_of_local_exp_step (gaussianLogLipParam_nonneg r)
      (gaussianLogLipParam_sq_mul_lt_one hr).le hFc (fun t ↦ hne_prev _) (hstep_prev x),
    integral_gaussianReal_ne_zero_of_local_exp_step (gaussianLogLipParam_nonneg r)
      (gaussianLogLipParam_sq_mul_lt_one hr) hFc (fun t ↦ hne_prev _) (hstep_prev x)⟩

private lemma integrable_norm_condExpFinset_gaussian_updateFinset
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset κ} {φ : κ → (ι → ℝ) → ℂ} (hlip : ∀ i ∈ s, IsOneLipschitzL1 (φ i))
    (z : ℂ) (S T : Finset ι) (x : ι → ℝ) :
    Integrable (fun w : S → ℝ ↦
      ‖condExpFinset (fun _ : ι ↦ gaussianReal 0 1) T
        (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) (Function.updateFinset x S w)‖)
      (Measure.pi fun _ : S ↦ gaussianReal 0 1) := by
  let I_T : ℝ := ∫ u : T → ℝ, Real.exp (‖z‖ * (s.card : ℝ) * ∑ j : T, |u j|) ∂stdGaussianPi T
  have hI_T_nn : 0 ≤ I_T := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  rw [← stdGaussianPi_def]
  refine ((integrable_exp_mul_sum_abs_stdGaussianPi (ι := S) (‖z‖ * (s.card : ℝ))).const_mul
    (Real.exp (‖z‖ * ((∑ i ∈ s, ‖φ i 0‖) + (s.card : ℝ) * ∑ j : ι, |x j|)) * I_T)).mono'
    ((continuous_norm.comp (continuous_condExpFinset_gaussian_exp_sum hlip z T)).comp
      (continuous_updateFinset_right x S)).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), condExpFinset_def, ← stdGaussianPi_def]
  have hbound_y : ‖∫ u : T → ℝ,
      Complex.exp (z * ∑ i ∈ s, φ i (Function.updateFinset (Function.updateFinset x S w) T u))
      ∂stdGaussianPi T‖ ≤
      Real.exp (‖z‖ * ((∑ i ∈ s, ‖φ i 0‖) + (s.card : ℝ) *
        ∑ j : ι, |Function.updateFinset x S w j|)) * I_T := by
    rw [← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (integral_mono
      (IsOneLipschitzL1.integrable_exp_mul_sum_updateFinset_stdGaussianPi hlip z T _).norm
      ((integrable_exp_mul_sum_abs_stdGaussianPi (ι := T) (‖z‖ * (s.card : ℝ))).const_mul _)
      fun u ↦ norm_exp_mul_sum_updateFinset_le hlip z T _ u)
  refine hbound_y.trans ?_
  rw [mul_right_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hI_T_nn
  have h1 := sum_abs_updateFinset_le' S x w
  have h2 : ‖z‖ * ((∑ i ∈ s, ‖φ i 0‖) + (s.card : ℝ) * ∑ j : ι, |Function.updateFinset x S w j|) ≤
      ‖z‖ * ((∑ i ∈ s, ‖φ i 0‖) + (s.card : ℝ) * ((∑ j : ι, |x j|) + ∑ j : S, |w j|)) := by
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith [show (0 : ℝ) ≤ (s.card : ℝ) from Nat.cast_nonneg _]
  linarith [show ‖z‖ * ((∑ i ∈ s, ‖φ i 0‖) + (s.card : ℝ) * ((∑ j : ι, |x j|) + ∑ j : S, |w j|)) =
      ‖z‖ * ((∑ i ∈ s, ‖φ i 0‖) + (s.card : ℝ) * ∑ j : ι, |x j|) +
      ‖z‖ * (s.card : ℝ) * ∑ j : S, |w j| by ring]

/-- Lower bound on
`‖condExpFinset (fun _ ↦ gaussianReal 0 1) S (fun y ↦ exp (z * ∑ i ∈ s, φ i y)) x‖`
obtained by peeling off a subset `S₀ ⊆ S` one coordinate at a time. -/
theorem norm_condExpFinset_gaussian_ge {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset κ} {φ : κ → (ι → ℝ) → ℂ} {r : ℕ} (hr : 2 ≤ r)
    (hlip : ∀ i ∈ s, IsOneLipschitzL1 (φ i)) (z : ℂ)
    {S S₀ : Finset ι} (hS₀S : S₀ ⊆ S)
    (hstep_all : ∀ T : Finset ι, T ⊂ S → ∀ k ∉ T, ∀ x : ι → ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a b : ℝ, |a - b| ≤ δ → ∃ d : ℂ,
        condExpFinset (fun _ : ι ↦ gaussianReal 0 1) T
          (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) (Function.update x k b) =
        condExpFinset (fun _ : ι ↦ gaussianReal 0 1) T
          (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) (Function.update x k a) * Complex.exp d ∧
        ‖d‖ ≤ (gaussianLogLipParam r + ε) * |a - b|)
    (hne_all : ∀ T : Finset ι, T ⊂ S → ∀ x : ι → ℝ,
      condExpFinset (fun _ : ι ↦ gaussianReal 0 1) T
        (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) x ≠ 0)
    (x : ι → ℝ) :
    Real.exp (-(S₀.card : ℝ) * Real.pi ^ 2 / (32 * (r : ℝ))) *
      condExpFinset (fun _ : ι ↦ gaussianReal 0 1) S₀
        (fun y ↦ ‖condExpFinset (fun _ : ι ↦ gaussianReal 0 1) (S \ S₀)
          (fun w ↦ Complex.exp (z * ∑ i ∈ s, φ i w)) y‖) x ≤
      ‖condExpFinset (fun _ : ι ↦ gaussianReal 0 1) S
        (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) x‖ := by
  let μ : ι → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let f : (ι → ℝ) → ℂ := fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)
  let c₀ : ℝ := Real.exp (-Real.pi ^ 2 / (32 * (r : ℝ)))
  have hsqrt_ge := exp_neg_pi_sq_div_thirtytwo_le_sqrt_gaussianLogLipParam hr
  suffices h : ∀ (m : ℕ) (S₀ : Finset ι), S₀.card = m → S₀ ⊆ S → ∀ x : ι → ℝ,
      c₀ ^ m * condExpFinset μ S₀ (fun y ↦ ‖condExpFinset μ (S \ S₀) f y‖) x ≤
        ‖condExpFinset μ S f x‖ by
    have h1 := h S₀.card S₀ rfl hS₀S x
    rwa [show c₀ ^ S₀.card = Real.exp (-(S₀.card : ℝ) * Real.pi ^ 2 / (32 * (r : ℝ))) by
      dsimp [c₀]; rw [← Real.exp_nat_mul]; congr 1; ring] at h1
  intro m; induction m with
  | zero => intro S₀ hc _ x; rw [Finset.card_eq_zero.mp hc]; simp
  | succ m ih =>
    intro S₀ hc hS₀S x
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
    let S₁ : Finset ι := S₀.erase j₀
    have hS₁S : S₁ ⊆ S := (Finset.erase_subset _ _).trans hS₀S
    let T : Finset ι := S \ S₁
    have hj₀_T : j₀ ∈ T := Finset.mem_sdiff.mpr ⟨hS₀S hj₀, Finset.notMem_erase j₀ S₀⟩
    have hT_erase : T.erase j₀ = S \ S₀ := by
      ext j; simp only [T, S₁, Finset.mem_erase, Finset.mem_sdiff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, fun h4 ↦ h3 ⟨h1, h4⟩⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (h ▸ hj₀), h1, fun h ↦ h2 h.2⟩⟩
    have hT_ssub : T.erase j₀ ⊂ S := (Finset.erase_ssubset hj₀_T).trans_subset Finset.sdiff_subset
    have h1step : ∀ y : ι → ℝ,
        c₀ * condExpFinset μ {j₀} (fun w ↦ ‖condExpFinset μ (S \ S₀) f w‖) y ≤
          ‖condExpFinset μ T f y‖ := fun y ↦ by
      have hg := (condExpFinset_gaussian_norm_step hr hlip hj₀_T
        (hstep_all _ hT_ssub j₀ (Finset.notMem_erase j₀ T)) (hne_all _ hT_ssub) y).1
      rw [hT_erase] at hg
      refine (mul_le_mul_of_nonneg_right hsqrt_ge ?_).trans hg
      rw [condExpFinset_singleton]; exact integral_nonneg fun _ ↦ norm_nonneg _
    have hS₀_eq : insert j₀ S₁ = S₀ := Finset.insert_erase hj₀
    have hint_ins : Integrable (fun w : ↥(insert j₀ S₁) → ℝ ↦
        ‖condExpFinset μ (S \ S₀) f (Function.updateFinset x (insert j₀ S₁) w)‖)
        (Measure.pi fun _ : ↥(insert j₀ S₁) ↦ gaussianReal 0 1) :=
      integrable_norm_condExpFinset_gaussian_updateFinset hlip z (insert j₀ S₁) (S \ S₀) x
    have hfub : condExpFinset μ S₀ (fun y ↦ ‖condExpFinset μ (S \ S₀) f y‖) x =
        condExpFinset μ S₁ (condExpFinset μ {j₀} (fun y ↦ ‖condExpFinset μ (S \ S₀) f y‖)) x := by
      have h1 : condExpFinset μ (insert j₀ S₁) (fun y ↦ ‖condExpFinset μ (S \ S₀) f y‖) x =
          condExpFinset μ S₁ (fun y ↦ ∫ v : ℝ,
            ‖condExpFinset μ (S \ S₀) f (Function.update y j₀ v)‖ ∂μ j₀) x :=
        condExpFinset_insert' μ (Finset.notMem_erase j₀ S₀) hint_ins
      rw [hS₀_eq] at h1
      rw [h1]; congr 1; ext y
      exact (condExpFinset_singleton μ j₀ (fun w ↦ ‖condExpFinset μ (S \ S₀) f w‖) y).symm
    have hmono : condExpFinset μ S₁ (fun y ↦
        c₀ * condExpFinset μ {j₀} (fun u ↦ ‖condExpFinset μ (S \ S₀) f u‖) y) x ≤
        condExpFinset μ S₁ (fun y ↦ ‖condExpFinset μ T f y‖) x := by
      rw [condExpFinset_def, condExpFinset_def]
      refine integral_mono_of_nonneg (ae_of_all _ fun w ↦ mul_nonneg (Real.exp_pos _).le ?_)
        (integrable_norm_condExpFinset_gaussian_updateFinset hlip z S₁ T x)
        (ae_of_all _ fun w ↦ h1step _)
      rw [condExpFinset_singleton]; exact integral_nonneg fun _ ↦ norm_nonneg _
    calc
      c₀ ^ (m + 1) * condExpFinset μ S₀ (fun y ↦ ‖condExpFinset μ (S \ S₀) f y‖) x
          = c₀ ^ m * (c₀ * condExpFinset μ S₁ (condExpFinset μ {j₀}
              (fun y ↦ ‖condExpFinset μ (S \ S₀) f y‖)) x) := by rw [hfub, pow_succ]; ring
      _ = c₀ ^ m * condExpFinset μ S₁ (fun y ↦
            c₀ * condExpFinset μ {j₀} (fun u ↦ ‖condExpFinset μ (S \ S₀) f u‖) y) x := by
            congr 1; exact (condExpFinset_smul μ S₁ c₀ _ x).symm
      _ ≤ c₀ ^ m * condExpFinset μ S₁ (fun y ↦ ‖condExpFinset μ T f y‖) x :=
            mul_le_mul_of_nonneg_left hmono (pow_nonneg (Real.exp_pos _).le m)
      _ ≤ ‖condExpFinset μ S f x‖ :=
            ih S₁ (by rw [Finset.card_erase_of_mem hj₀, hc]; simp) hS₁S x

private lemma norm_condExpFinset_gaussian_sub_le_of_single_flip
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {s : Finset κ} {φ : κ → (ι → ℝ) → ℂ} {J : κ → Finset ι} {r : ℕ} (hr : 2 ≤ r)
    (hlip : ∀ i ∈ s, IsOneLipschitzL1 (φ i)) (hdep : ∀ i ∈ s, DependsOnCoords (J i) (φ i))
    {z : ℂ} {S : Finset ι} {k : ι} {m : κ} (hmJ : k ∈ J m) (hmcard : (J m).card ≤ r)
    (a b : ℝ)
    (hstep_all : ∀ T : Finset ι, T ⊂ S → ∀ j ∉ T, ∀ x : ι → ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ, |u - v| ≤ δ → ∃ d : ℂ,
        condExpFinset (fun _ : ι ↦ gaussianReal 0 1) T
          (fun y ↦ Complex.exp (z * ∑ i ∈ s,
            (if i = m then φ m (Function.update y k a) else φ i y))) (Function.update x j v) =
        condExpFinset (fun _ : ι ↦ gaussianReal 0 1) T
          (fun y ↦ Complex.exp (z * ∑ i ∈ s,
            (if i = m then φ m (Function.update y k a) else φ i y))) (Function.update x j u) *
          Complex.exp d ∧
        ‖d‖ ≤ (gaussianLogLipParam r + ε) * |u - v|)
    (hne_all : ∀ T : Finset ι, T ⊂ S → ∀ x : ι → ℝ,
      condExpFinset (fun _ : ι ↦ gaussianReal 0 1) T
        (fun y ↦ Complex.exp (z * ∑ i ∈ s,
          (if i = m then φ m (Function.update y k a) else φ i y))) x ≠ 0)
    (x : ι → ℝ) :
    let φ' : κ → (ι → ℝ) → ℂ := fun i y ↦ if i = m then φ m (Function.update y k a) else φ i y
    let φ'' : κ → (ι → ℝ) → ℂ := fun i y ↦ if i = m then φ m (Function.update y k b) else φ i y
    ‖condExpFinset (fun _ : ι ↦ gaussianReal 0 1) S
        (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ'' i y)) x -
      condExpFinset (fun _ : ι ↦ gaussianReal 0 1) S
        (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ' i y)) x‖ ≤
      (‖z‖ * |a - b| * Real.exp (‖z‖ * |a - b|) *
        Real.exp (((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ)))) *
      ‖condExpFinset (fun _ : ι ↦ gaussianReal 0 1) S
        (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ' i y)) x‖ := by
  intro φ' φ''
  by_cases hms : m ∈ s
  · let μ : ι → Measure ℝ := fun _ ↦ gaussianReal 0 1
    let f' : (ι → ℝ) → ℂ := fun y ↦ Complex.exp (z * ∑ i ∈ s, φ' i y)
    let f'' : (ι → ℝ) → ℂ := fun y ↦ Complex.exp (z * ∑ i ∈ s, φ'' i y)
    let g_diff : (ι → ℝ) → ℂ := fun y ↦
      Complex.exp (z * (φ m (Function.update y k b) - φ m (Function.update y k a))) - 1
    have hlip' : ∀ i ∈ s, IsOneLipschitzL1 (φ' i) := fun i hi ↦ by
      by_cases him : i = m
      · subst him; simpa [φ'] using (hlip i hi).fix_coord k a
      · simp only [φ', him, ite_false]; exact hlip i hi
    have hlip'' : ∀ i ∈ s, IsOneLipschitzL1 (φ'' i) := fun i hi ↦ by
      by_cases him : i = m
      · subst him; simpa [φ''] using (hlip i hi).fix_coord k b
      · simp only [φ'', him, ite_false]; exact hlip i hi
    have hf''_eq : f'' = fun y ↦ (g_diff y + 1) * f' y := by
      ext y
      have hzero_i : ∀ i ∈ s, i ≠ m → φ'' i y - φ' i y = 0 := fun i _ him ↦ by
        dsimp only [φ', φ'']; simp [him]
      have hsum_diff : (∑ i ∈ s, φ'' i y) - (∑ i ∈ s, φ' i y) =
          φ m (Function.update y k b) - φ m (Function.update y k a) := by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.sum_eq_single_of_mem m hms hzero_i).trans (by dsimp only [φ', φ'']; simp)
      have hsum_eq : ∑ i ∈ s, φ'' i y =
          (φ m (Function.update y k b) - φ m (Function.update y k a)) + ∑ i ∈ s, φ' i y := by
        linear_combination hsum_diff
      dsimp only [f'', f', g_diff]
      rw [sub_add_cancel, hsum_eq, mul_add, Complex.exp_add]
    have hg_bound : ∀ y : ι → ℝ, ‖g_diff y‖ ≤ ‖z‖ * |a - b| * Real.exp (‖z‖ * |a - b|) := fun y ↦ by
      have harg : ‖z * (φ m (Function.update y k b) - φ m (Function.update y k a))‖ ≤
          ‖z‖ * |a - b| := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (((isOneLipschitzL1_iff _).mp (hlip m hms) _ _).trans_eq
          (sum_abs_update_sub_update y k a b)) (norm_nonneg _)
      exact (norm_exp_sub_one_le_mul_exp _).trans
        (mul_le_mul harg (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (by positivity))
    let S₀ : Finset ι := S ∩ (J m).erase k
    have hS₀S : S₀ ⊆ S := Finset.inter_subset_left
    have hdisj : Disjoint ((J m).erase k) (S \ S₀) := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hj2).1, hj1⟩)
    have hsplit : S₀ ∪ (S \ S₀) = S := Finset.union_sdiff_of_subset hS₀S
    have hdisj_S₀ : Disjoint S₀ (S \ S₀) := Finset.disjoint_sdiff
    have hdep_g1 : DependsOnCoords ((J m).erase k) (fun w ↦ g_diff w + 1) :=
      (((hdep m hms).fix_coord k b).sub ((hdep m hms).fix_coord k a) |>.const_mul z |>.comp
        (fun w : ℂ ↦ Complex.exp w - 1)).add (dependsOnCoords_const _ 1)
    have hcond_f' : condExpFinset μ S f' x =
        condExpFinset μ S₀ (condExpFinset μ (S \ S₀) f') x := by
      have hu := condExpFinset_union μ (f := f') (x := x) hdisj_S₀ (by
        rw [hsplit, ← stdGaussianPi_def]
        exact IsOneLipschitzL1.integrable_exp_mul_sum_updateFinset_stdGaussianPi hlip' z S x)
      rwa [hsplit] at hu
    have hcond_f'' : condExpFinset μ S f'' x =
        condExpFinset μ S₀ (fun y ↦ (g_diff y + 1) * condExpFinset μ (S \ S₀) f' y) x := by
      have hu := condExpFinset_union μ (f := f'') (x := x) hdisj_S₀ (by
        rw [hsplit, ← stdGaussianPi_def]
        exact IsOneLipschitzL1.integrable_exp_mul_sum_updateFinset_stdGaussianPi hlip'' z S x)
      rw [hsplit] at hu; rw [hu]; congr 1; ext y
      simpa only [hf''_eq] using condExpFinset_mul_of_dependsOnCoords μ (f := f') hdep_g1 hdisj y
    let C_step : ℝ := ‖z‖ * |a - b| * Real.exp (‖z‖ * |a - b|)
    have hint_inner : Integrable (fun w : S₀ → ℝ ↦
        ‖condExpFinset μ (S \ S₀) f' (Function.updateFinset x S₀ w)‖)
        (Measure.pi fun j : S₀ ↦ μ j) :=
      integrable_norm_condExpFinset_gaussian_updateFinset hlip' z S₀ (S \ S₀) x
    have hupd_S₀ := continuous_updateFinset_right x S₀
    have h2_int : Integrable (fun w : S₀ → ℝ ↦
        condExpFinset μ (S \ S₀) f' (Function.updateFinset x S₀ w))
        (Measure.pi fun j : S₀ ↦ μ j) :=
      hint_inner.mono'
        ((continuous_condExpFinset_gaussian_exp_sum hlip' z (S \ S₀)).comp
          hupd_S₀).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ le_rfl)
    have hg1_cont : Continuous (fun w : ι → ℝ ↦ g_diff w + 1) :=
      ((Complex.continuous_exp.comp (continuous_const.mul
        (((hlip m hms).fix_coord k b).continuous.sub
          ((hlip m hms).fix_coord k a).continuous))).sub continuous_const).add continuous_const
    have h1_int : Integrable (fun w : S₀ → ℝ ↦
        (g_diff (Function.updateFinset x S₀ w) + 1) *
          condExpFinset μ (S \ S₀) f' (Function.updateFinset x S₀ w))
        (Measure.pi fun j : S₀ ↦ μ j) :=
      (hint_inner.const_mul (C_step + 1)).mono'
        ((hg1_cont.comp hupd_S₀).mul
          ((continuous_condExpFinset_gaussian_exp_sum hlip' z (S \ S₀)).comp
            hupd_S₀)).aestronglyMeasurable
        (ae_of_all _ fun w ↦ by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact (norm_add_le _ 1).trans (by
            rw [norm_one]; linarith [hg_bound (Function.updateFinset x S₀ w)]))
    have hnorm_sub : ‖condExpFinset μ S f'' x - condExpFinset μ S f' x‖ ≤
        C_step * condExpFinset μ S₀ (fun y ↦ ‖condExpFinset μ (S \ S₀) f' y‖) x := by
      rw [hcond_f'', hcond_f', condExpFinset_def, condExpFinset_def, condExpFinset_def,
        ← integral_sub h1_int h2_int, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ norm_nonneg _) (hint_inner.const_mul C_step) (ae_of_all _ fun w ↦ ?_))
      dsimp only
      have hring : (g_diff (Function.updateFinset x S₀ w) + 1) *
          condExpFinset μ (S \ S₀) f' (Function.updateFinset x S₀ w) -
          condExpFinset μ (S \ S₀) f' (Function.updateFinset x S₀ w) =
          g_diff (Function.updateFinset x S₀ w) *
            condExpFinset μ (S \ S₀) f' (Function.updateFinset x S₀ w) := by ring
      rw [hring, norm_mul]
      exact mul_le_mul_of_nonneg_right (hg_bound _) (norm_nonneg _)
    have hS₀_card : (S₀.card : ℝ) ≤ (r : ℝ) - 1 := by
      have hle1 : S₀.card ≤ ((J m).erase k).card := Finset.card_le_card Finset.inter_subset_right
      have herase : ((J m).erase k).card = (J m).card - 1 := Finset.card_erase_of_mem hmJ
      have h1 : 1 ≤ (J m).card := Finset.card_pos.mpr ⟨k, hmJ⟩
      have hle2 : (S₀.card : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : S₀.card + 1 ≤ r)
      linarith
    have hexp_ge : Real.exp (-((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ))) ≤
        Real.exp (-(S₀.card : ℝ) * Real.pi ^ 2 / (32 * (r : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hr_pos : (0 : ℝ) < 32 * (r : ℝ) := by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      rw [div_le_div_iff_of_pos_right hr_pos]
      nlinarith [Real.pi_pos]
    have hlower_r : Real.exp (-((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ))) *
        condExpFinset μ S₀ (fun y ↦ ‖condExpFinset μ (S \ S₀) f' y‖) x ≤
        ‖condExpFinset μ S f' x‖ :=
      (mul_le_mul_of_nonneg_right hexp_ge (by
        rw [condExpFinset_def]; exact integral_nonneg fun _ ↦ norm_nonneg _)).trans
        (norm_condExpFinset_gaussian_ge hr hlip' z hS₀S hstep_all hne_all x)
    have hexp_inv : Real.exp (((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ))) *
        Real.exp (-((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ))) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero; ring
    refine hnorm_sub.trans ?_
    calc
      C_step * condExpFinset μ S₀ (fun y ↦ ‖condExpFinset μ (S \ S₀) f' y‖) x
          = C_step * (Real.exp (((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ))) *
              Real.exp (-((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ)))) *
              condExpFinset μ S₀ (fun y ↦ ‖condExpFinset μ (S \ S₀) f' y‖) x := by
            rw [hexp_inv, mul_one]
      _ = (C_step * Real.exp (((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ)))) *
            (Real.exp (-((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ))) *
              condExpFinset μ S₀ (fun y ↦ ‖condExpFinset μ (S \ S₀) f' y‖) x) := by ring
      _ ≤ (C_step * Real.exp (((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ)))) *
            ‖condExpFinset μ S f' x‖ := mul_le_mul_of_nonneg_left hlower_r (by positivity)
  · have heq_f : (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ'' i y)) =
        (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ' i y)) := funext fun y ↦ congrArg Complex.exp
      (congrArg (z * ·) (Finset.sum_congr rfl fun i hi ↦ by
        have him : i ≠ m := fun h ↦ hms (h ▸ hi)
        dsimp only [φ', φ'']; simp only [him, ite_false]))
    rw [heq_f, sub_self, norm_zero]; positivity

private lemma condExpFinset_update_of_notMem {ι : Type*} [DecidableEq ι]
    (μ : ι → Measure ℝ) {S : Finset ι} {k : ι} (hkS : k ∉ S)
    (g : (ι → ℝ) → ℂ) (x : ι → ℝ) (v : ℝ) :
    condExpFinset μ S (fun y ↦ g (Function.update y k v)) x =
      condExpFinset μ S g (Function.update x k v) := by
  simp only [condExpFinset_def]; congr 1; ext w; congr 1; ext j
  by_cases hjk : j = k
  · subst hjk; simp [Function.updateFinset_def, hkS, Function.update_self]
  · by_cases hjS : j ∈ S <;> simp [Function.updateFinset_def, hjS, Function.update_of_ne hjk]

/-- **Inductive nonvanishing and local exponential-step estimate for Gaussian marginals.**
For any `r ≥ 2`, `c ≥ 1`, complex `z` with `‖z‖ ≤ 1 / (6 * c * √(r - 1))`, and family of
`1`-Lipschitz potentials `φ i` (`i ∈ s`) supported on `J i` with `(J i).card ≤ r` and coordinate
multiplicity `≤ c`, every conditional expectation `condExpFinset (fun _ ↦ gaussianReal 0 1) S
(fun y ↦ exp (z * ∑ i ∈ s, φ i y))` is everywhere nonzero and admits local exponential step
increments bounded by `(gaussianLogLipParam r + ε) * |a - b|`. -/
theorem condExpFinset_gaussian_ne_zero_and_local_step
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset κ} {φ : κ → (ι → ℝ) → ℂ} {J : κ → Finset ι} {r c : ℕ} {z : ℂ}
    (hr : 2 ≤ r) (hc : 1 ≤ c)
    (hz : ‖z‖ ≤ 1 / (6 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hlip : ∀ i ∈ s, IsOneLipschitzL1 (φ i))
    (hdep : ∀ i ∈ s, DependsOnCoords (J i) (φ i))
    (hcard : ∀ i ∈ s, (J i).card ≤ r)
    (hdeg : ∀ j : ι, (s.filter fun i ↦ j ∈ J i).card ≤ c)
    (S : Finset ι) :
    (∀ x : ι → ℝ, condExpFinset (fun _ : ι ↦ gaussianReal 0 1) S
      (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) x ≠ 0) ∧
    (∀ k ∉ S, ∀ x : ι → ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ a b : ℝ, |a - b| ≤ δ → ∃ d : ℂ,
        condExpFinset (fun _ : ι ↦ gaussianReal 0 1) S
          (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) (Function.update x k b) =
        condExpFinset (fun _ : ι ↦ gaussianReal 0 1) S
          (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) (Function.update x k a) * Complex.exp d ∧
        ‖d‖ ≤ (gaussianLogLipParam r + ε) * |a - b|) := by
  classical
  let μ : ι → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt ((r : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
  have hz_mul_c : ‖z‖ * (c : ℝ) ≤ gaussianLogLipParam r := by
    have h1 : ‖z‖ * (c : ℝ) ≤ 1 / (6 * Real.sqrt ((r : ℝ) - 1)) := by
      have hmul := mul_le_mul_of_nonneg_right hz hc_pos.le
      rwa [show 1 / (6 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)) * (c : ℝ) =
        1 / (6 * Real.sqrt ((r : ℝ) - 1)) by field_simp [hc_pos.ne']] at hmul
    have hr1 : 0 ≤ (r : ℝ) - 1 := by linarith
    rw [gaussianLogLipParam_def]
    exact h1.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  suffices hmain : ∀ (m : ℕ) (S : Finset ι), S.card ≤ m →
      ∀ (φ : κ → (ι → ℝ) → ℂ) (J : κ → Finset ι),
        (∀ i ∈ s, IsOneLipschitzL1 (φ i)) → (∀ i ∈ s, DependsOnCoords (J i) (φ i)) →
        (∀ i ∈ s, (J i).card ≤ r) → (∀ j : ι, (s.filter fun i ↦ j ∈ J i).card ≤ c) →
        (∀ x : ι → ℝ, condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) x ≠ 0) ∧
        (∀ k ∉ S, ∀ x : ι → ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ a b : ℝ, |a - b| ≤ δ → ∃ d : ℂ,
            condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) (Function.update x k b) =
            condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) (Function.update x k a) *
              Complex.exp d ∧
            ‖d‖ ≤ (gaussianLogLipParam r + ε) * |a - b|) from
    hmain S.card S le_rfl φ J hlip hdep hcard hdeg
  intro m; induction m with
  | zero =>
    intro S hcard φ J hlip hdep _ hdegJ
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]
    refine ⟨fun x ↦ by simp only [condExpFinset_empty]; exact Complex.exp_ne_zero _,
      fun k _ x ε hε ↦ ⟨1, zero_lt_one, fun a b _ ↦ ?_⟩⟩
    refine ⟨z * (∑ i ∈ s, φ i (Function.update x k b) - ∑ i ∈ s, φ i (Function.update x k a)),
      by simp only [condExpFinset_empty, ← Complex.exp_add]; congr 1; ring, ?_⟩
    let I : Finset κ := s.filter fun i ↦ k ∈ J i
    have hsum_diff : ∑ i ∈ s, φ i (Function.update x k b) - ∑ i ∈ s, φ i (Function.update x k a) =
        ∑ i ∈ I, (φ i (Function.update x k b) - φ i (Function.update x k a)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not s (fun i ↦ k ∈ J i)]
      have h0 : ∑ i ∈ s.filter (fun i ↦ k ∉ J i),
          (φ i (Function.update x k b) - φ i (Function.update x k a)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hm := Finset.mem_filter.mp hi
          rw [(hdep i hm.1).apply_update_of_notMem hm.2 x b,
            (hdep i hm.1).apply_update_of_notMem hm.2 x a, sub_self]
      rw [h0, add_zero]
    rw [norm_mul, hsum_diff]
    have hns : ‖∑ i ∈ I, (φ i (Function.update x k b) - φ i (Function.update x k a))‖ ≤
        (c : ℝ) * |a - b| :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦
        ((isOneLipschitzL1_iff _).mp (hlip i (Finset.mem_filter.mp hi).1) _ _).trans_eq
          (sum_abs_update_sub_update x k a b)).trans (by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdegJ k) (abs_nonneg _)))
    calc
      ‖z‖ * ‖∑ i ∈ I, (φ i (Function.update x k b) - φ i (Function.update x k a))‖
          ≤ (‖z‖ * (c : ℝ)) * |a - b| := by nlinarith [norm_nonneg z]
      _ ≤ (gaussianLogLipParam r + ε) * |a - b| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  | succ m ih =>
    intro S hcard φ J hlip hdep hcardJ hdegJ
    rcases Nat.lt_or_eq_of_le hcard with hlt | heq
    · exact ih S (Nat.lt_succ_iff.mp hlt) φ J hlip hdep hcardJ hdegJ
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have herase_card : (S.erase j₀).card ≤ m := by rw [Finset.card_erase_of_mem hj₀, heq]; simp
    have hprev := ih (S.erase j₀) herase_card φ J hlip hdep hcardJ hdegJ
    refine ⟨fun x ↦ (condExpFinset_gaussian_norm_step hr hlip hj₀
        (hprev.2 j₀ (Finset.notMem_erase j₀ S)) hprev.1 x).2, ?_⟩
    intro k hkS x ε hε
    let I : Finset κ := s.filter fun i ↦ k ∈ J i
    let Θ : ℝ := gaussianLogLipParam r
    have hΘ_nn : 0 ≤ Θ := gaussianLogLipParam_nonneg r
    let ε₁ : ℝ := ε / (2 * (c : ℝ))
    have hε₁_pos : 0 < ε₁ := by positivity
    let η : ℝ := (Θ + ε₁) / (c : ℝ)
    have hη_pos : 0 < η := by positivity
    let γ : ℝ := (Θ + ε / (c : ℝ)) / (c : ℝ)
    have hγ_pos : 0 < γ := by positivity
    have hη_lt_γ : η < γ := by
      have hε_half : ε₁ < ε / (c : ℝ) := by
        dsimp only [ε₁]; rw [div_lt_div_iff₀ (by positivity) hc_pos]; nlinarith
      dsimp only [η, γ]; rw [div_lt_div_iff_of_pos_right hc_pos]; linarith
    let δ_exp : ℝ := Real.log (1 + ε₁ / (Θ + ε₁)) / (‖z‖ + 1)
    have hlog_pos : 0 < Real.log (1 + ε₁ / (Θ + ε₁)) :=
      Real.log_pos (by linarith [div_pos hε₁_pos (by positivity : 0 < Θ + ε₁)])
    let δ_den : ℝ := (1 - η / γ) / (η + 1)
    have hδ_den_pos : 0 < δ_den := div_pos (sub_pos.mpr ((div_lt_one hγ_pos).mpr hη_lt_γ))
      (by positivity)
    refine ⟨min δ_exp δ_den, lt_min (by positivity) hδ_den_pos, fun a b hab ↦ ?_⟩
    have hη_ab_le : η * |a - b| ≤ 1 - η / γ := by
      have h1 : η * |a - b| ≤ (η / (η + 1)) * (1 - η / γ) := by
        calc
          η * |a - b| ≤ η * δ_den :=
                mul_le_mul_of_nonneg_left (hab.trans (min_le_right _ _)) hη_pos.le
          _ = (η / (η + 1)) * (1 - η / γ) := by dsimp [δ_den]; ring
      exact h1.trans (mul_le_of_le_one_left (sub_nonneg.mpr ((div_le_one hγ_pos).mpr hη_lt_γ.le))
        ((div_le_one (by positivity : 0 < η + 1)).mpr (by linarith)))
    have hη_ab_lt : η * |a - b| < 1 := by linarith [div_pos hη_pos hγ_pos]
    have hexp_zab : Real.exp (‖z‖ * |a - b|) ≤ 1 + ε₁ / (Θ + ε₁) := by
      have hz1 : ‖z‖ + 1 ≠ 0 := by linarith [norm_nonneg z]
      have h1 : ‖z‖ * |a - b| ≤ Real.log (1 + ε₁ / (Θ + ε₁)) := by
        calc
          ‖z‖ * |a - b| ≤ (‖z‖ + 1) * δ_exp :=
                mul_le_mul (by linarith [norm_nonneg z]) (hab.trans (min_le_left _ _))
                  (abs_nonneg _) (by positivity)
          _ = Real.log (1 + ε₁ / (Θ + ε₁)) := by dsimp [δ_exp]; field_simp [hz1]
      exact (Real.exp_le_exp.mpr h1).trans_eq
        (Real.exp_log (by linarith [div_pos hε₁_pos (by positivity : 0 < Θ + ε₁)]))
    have hratio_le : ‖z‖ * Real.exp (‖z‖ * |a - b|) *
        Real.exp (((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ))) ≤ η := by
      have hzc_exp :
          ‖z‖ * Real.exp (((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ))) ≤ Θ / (c : ℝ) := by
        rw [le_div_iff₀ hc_pos]; dsimp only [Θ]; rw [gaussianLogLipParam_def]
        have hzc : ‖z‖ * (c : ℝ) ≤ 1 / (6 * Real.sqrt ((r : ℝ) - 1)) := by
          have hmul := mul_le_mul_of_nonneg_right hz hc_pos.le
          rwa [show 1 / (6 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)) * (c : ℝ) =
            1 / (6 * Real.sqrt ((r : ℝ) - 1)) by field_simp [hc_pos.ne']] at hmul
        calc
          ‖z‖ * Real.exp (((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ))) * (c : ℝ)
              = (‖z‖ * (c : ℝ)) * Real.exp (((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ))) := by ring
          _ ≤ (1 / (6 * Real.sqrt ((r : ℝ) - 1))) *
                Real.exp (((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ))) :=
              mul_le_mul_of_nonneg_right hzc (Real.exp_pos _).le
      calc
        ‖z‖ * Real.exp (‖z‖ * |a - b|) *
            Real.exp (((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ)))
            = (‖z‖ * Real.exp (((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ)))) *
                Real.exp (‖z‖ * |a - b|) := by ring
        _ ≤ (Θ / (c : ℝ)) * (1 + ε₁ / (Θ + ε₁)) :=
              mul_le_mul hzc_exp hexp_zab (Real.exp_pos _).le (by positivity)
        _ = (Θ * (Θ + 2 * ε₁)) / ((c : ℝ) * (Θ + ε₁)) := by
              field_simp [hc_pos.ne', show Θ + ε₁ ≠ 0 by positivity]; ring
        _ ≤ η := by
              dsimp only [η]; rw [div_le_div_iff₀ (by positivity) hc_pos]
              calc
                Θ * (Θ + 2 * ε₁) * (c : ℝ)
                    ≤ Θ * (Θ + 2 * ε₁) * (c : ℝ) + (c : ℝ) * ε₁ ^ 2 :=
                      le_add_of_nonneg_right (mul_nonneg hc_pos.le (sq_nonneg ε₁))
                _ = (Θ + ε₁) * ((c : ℝ) * (Θ + ε₁)) := by ring
    have hstep_T : ∀ (T' : Finset κ), T' ⊆ I →
        ∃ d : ℂ,
          condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s,
            if i ∈ T' then φ i (Function.update y k b) else φ i (Function.update y k a))) x =
          condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i (Function.update y k a))) x *
            Complex.exp d ∧
          ‖d‖ ≤ (T'.card : ℝ) * γ * |a - b| := by
      intro T'; induction T' using Finset.induction_on with
      | empty => intro _; exact ⟨0, by simp, by simp⟩
      | @insert m₀ T' hm₀ ih_T =>
        intro hsub_ins
        have hm₀_I : m₀ ∈ I := hsub_ins (Finset.mem_insert_self m₀ T')
        obtain ⟨d₁, hd₁_eq, hd₁_norm⟩ := ih_T ((Finset.subset_insert m₀ T').trans hsub_ins)
        let φ_prev : κ → (ι → ℝ) → ℂ :=
          fun i y ↦ if i ∈ T' then φ i (Function.update y k b) else φ i (Function.update y k a)
        let φ_step : κ → (ι → ℝ) → ℂ := fun i y ↦ if i = m₀ then φ m₀ y else φ_prev i y
        have hlip_prev : ∀ i ∈ s, IsOneLipschitzL1 (φ_prev i) := fun i hi ↦ by
          dsimp only [φ_prev]; split_ifs
          · exact (hlip i hi).fix_coord k b
          · exact (hlip i hi).fix_coord k a
        have hlip_step : ∀ i ∈ s, IsOneLipschitzL1 (φ_step i) := fun i hi ↦ by
          by_cases him₀ : i = m₀
          · subst him₀; simpa [φ_step] using hlip i hi
          · simp only [φ_step, him₀, ite_false]; exact hlip_prev i hi
        have hdep_prev : ∀ i ∈ s, DependsOnCoords (J i) (φ_prev i) := fun i hi ↦ by
          dsimp only [φ_prev]; split_ifs
          · exact ((hdep i hi).fix_coord k b).mono (Finset.erase_subset k (J i))
          · exact ((hdep i hi).fix_coord k a).mono (Finset.erase_subset k (J i))
        have hdep_step : ∀ i ∈ s, DependsOnCoords (J i) (φ_step i) := fun i hi ↦ by
          by_cases him₀ : i = m₀
          · subst him₀; simpa [φ_step] using hdep i hi
          · simp only [φ_step, him₀, ite_false]; exact hdep_prev i hi
        have hprev_sub : ∀ T₀ : Finset ι, T₀ ⊂ S →
            (∀ y : ι → ℝ, condExpFinset μ T₀
              (fun w ↦ Complex.exp (z * ∑ i ∈ s, φ_prev i w)) y ≠ 0) ∧
            (∀ j ∉ T₀, ∀ y : ι → ℝ, ∀ ε' : ℝ, 0 < ε' → ∃ δ' : ℝ, 0 < δ' ∧
              ∀ u v : ℝ, |u - v| ≤ δ' → ∃ d : ℂ,
                condExpFinset μ T₀
                  (fun w ↦ Complex.exp (z * ∑ i ∈ s, φ_prev i w)) (Function.update y j v) =
                condExpFinset μ T₀
                  (fun w ↦ Complex.exp (z * ∑ i ∈ s, φ_prev i w)) (Function.update y j u) *
                  Complex.exp d ∧
                ‖d‖ ≤ (gaussianLogLipParam r + ε') * |u - v|) := fun T₀ hT₀ ↦
          ih T₀ (Nat.lt_succ_iff.mp (lt_of_lt_of_eq (Finset.card_lt_card hT₀) heq))
            φ_prev J hlip_prev hdep_prev hcardJ hdegJ
        have hG_prev_ne : condExpFinset μ S
            (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ_prev i y)) x ≠ 0 := by
          have hS_prev := ih (S.erase j₀) herase_card φ_prev J hlip_prev hdep_prev hcardJ hdegJ
          exact (condExpFinset_gaussian_norm_step hr hlip_prev hj₀
            (hS_prev.2 j₀ (Finset.notMem_erase j₀ S)) hS_prev.1 x).2
        have hsum_prev : ∀ w : ι → ℝ,
            (∑ i ∈ s, if i = m₀ then φ_step m₀ (Function.update w k a) else φ_step i w) =
              ∑ i ∈ s, φ_prev i w := fun w ↦
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases him₀ : i = m₀
            · subst him₀; dsimp only [φ_step, φ_prev]; simp only [hm₀, ite_true, ite_false]
            · simp only [φ_step, him₀, ite_false]
        have hsingle := norm_condExpFinset_gaussian_sub_le_of_single_flip hr hlip_step hdep_step
          (Finset.mem_filter.mp hm₀_I).2 (hcardJ m₀ (Finset.mem_filter.mp hm₀_I).1) a b
          (by simp_rw [hsum_prev]; exact fun T₀ hT₀ ↦ (hprev_sub T₀ hT₀).2)
          (by simp_rw [hsum_prev]; exact fun T₀ hT₀ ↦ (hprev_sub T₀ hT₀).1) x
        simp_rw [hsum_prev] at hsingle
        have hsum_next : ∀ w : ι → ℝ,
            (∑ i ∈ s, if i ∈ insert m₀ T' then φ i (Function.update w k b)
              else φ i (Function.update w k a)) =
              ∑ i ∈ s, if i = m₀ then φ_step m₀ (Function.update w k b) else φ_step i w := fun w ↦
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases him₀ : i = m₀
            · subst him₀; dsimp only [φ_step]; simp only [Finset.mem_insert_self, ite_true]
            · simp [Finset.mem_insert, him₀, φ_step, φ_prev]
        simp_rw [hsum_next]
        have hbound_step :
            ‖condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s,
                if i = m₀ then φ_step m₀ (Function.update y k b) else φ_step i y)) x -
              condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ_prev i y)) x‖ ≤
              (η * |a - b|) *
                ‖condExpFinset μ S (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ_prev i y)) x‖ :=
          hsingle.trans (mul_le_mul_of_nonneg_right (by
            calc
              ‖z‖ * |a - b| * Real.exp (‖z‖ * |a - b|) *
                  Real.exp (((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ)))
                  = (‖z‖ * Real.exp (‖z‖ * |a - b|) *
                      Real.exp (((r : ℝ) - 1) * Real.pi ^ 2 / (32 * (r : ℝ)))) * |a - b| := by ring
              _ ≤ η * |a - b| := mul_le_mul_of_nonneg_right hratio_le (abs_nonneg _))
            (norm_nonneg _))
        obtain ⟨d₂, hd₂_eq, hd₂_norm⟩ :=
          exists_mul_exp_eq_of_norm_sub_le hG_prev_ne hη_ab_lt hbound_step
        refine ⟨d₁ + d₂, by rw [hd₂_eq, hd₁_eq, mul_assoc, ← Complex.exp_add], ?_⟩
        have hd₂_le : ‖d₂‖ ≤ γ * |a - b| :=
          hd₂_norm.trans ((div_le_div_of_nonneg_left (by positivity) (div_pos hη_pos hγ_pos)
            (by linarith)).trans_eq (by field_simp [hη_pos.ne', hγ_pos.ne']))
        calc
          ‖d₁ + d₂‖ ≤ ‖d₁‖ + ‖d₂‖ := norm_add_le _ _
          _ ≤ (T'.card : ℝ) * γ * |a - b| + γ * |a - b| := add_le_add hd₁_norm hd₂_le
          _ = ((insert m₀ T').card : ℝ) * γ * |a - b| := by
                rw [Finset.card_insert_of_notMem hm₀, Nat.cast_add, Nat.cast_one]; ring
    obtain ⟨d, hd_eq, hd_norm⟩ := hstep_T I (Finset.Subset.refl I)
    have hphi_b_eq : ∀ y : ι → ℝ,
        (∑ i ∈ s, if i ∈ I then φ i (Function.update y k b) else φ i (Function.update y k a)) =
          ∑ i ∈ s, φ i (Function.update y k b) := fun y ↦
      Finset.sum_congr rfl fun i hi ↦ by
        split_ifs with hmem
        · rfl
        · have hnotJ : k ∉ J i := fun hkJ ↦ hmem (Finset.mem_filter.mpr ⟨hi, hkJ⟩)
          rw [(hdep i hi).apply_update_of_notMem hnotJ y a,
            (hdep i hi).apply_update_of_notMem hnotJ y b]
    simp_rw [hphi_b_eq] at hd_eq
    rw [condExpFinset_update_of_notMem μ hkS (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) x b,
      condExpFinset_update_of_notMem μ hkS (fun y ↦ Complex.exp (z * ∑ i ∈ s, φ i y)) x a] at hd_eq
    refine ⟨d, hd_eq, ?_⟩
    have hI_real : (I.card : ℝ) ≤ (c : ℝ) := by exact_mod_cast hdegJ k
    calc
      ‖d‖ ≤ (I.card : ℝ) * γ * |a - b| := hd_norm
      _ ≤ (c : ℝ) * γ * |a - b| := by gcongr
      _ = (Θ + ε / (c : ℝ)) * |a - b| := by dsimp [γ]; field_simp [hc_pos.ne']
      _ ≤ (Θ + ε) * |a - b| := by
            have heps_le : ε / (c : ℝ) ≤ ε := div_le_self hε.le hc1
            gcongr

end GaussianMarginalInduction

/-! ### 3. Zero-Free Disc and Magnitude Bounds on `stdGaussianPi` and `stdGaussian` -/

section GaussianZeroFree

/-- **Gaussian partition function zero-freeness on `stdGaussianPi ι` (closed disc).**
If `r ≥ 2`, `c ≥ 1`, `‖z‖ ≤ 1 / (6 * c * √(r - 1))`, and each `φ i` (`i ∈ s`) is `1`-Lipschitz
in the `ℓ¹` metric and depends on at most `r` coordinates with every coordinate in at most `c`
supports, then `∫ x, exp (z * ∑ i ∈ s, φ i x) ∂stdGaussianPi ι ≠ 0`. -/
theorem integral_exp_sum_ne_zero_stdGaussianPi_of_le
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset κ} {φ : κ → (ι → ℝ) → ℂ} {J : κ → Finset ι} {r c : ℕ} {z : ℂ}
    (hr : 2 ≤ r) (hc : 1 ≤ c)
    (hz : ‖z‖ ≤ 1 / (6 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hlip : ∀ i ∈ s, IsOneLipschitzL1 (φ i))
    (hdep : ∀ i ∈ s, DependsOnCoords (J i) (φ i))
    (hcard : ∀ i ∈ s, (J i).card ≤ r)
    (hdeg : ∀ j : ι, (s.filter fun i ↦ j ∈ J i).card ≤ c) :
    ∫ x : ι → ℝ, Complex.exp (z * ∑ i ∈ s, φ i x) ∂stdGaussianPi ι ≠ 0 := by
  have hne := (condExpFinset_gaussian_ne_zero_and_local_step hr hc hz hlip hdep hcard hdeg
    Finset.univ).1 (fun _ ↦ 0)
  rwa [condExpFinset_univ, ← stdGaussianPi_def] at hne

/-- **Gaussian partition function zero-freeness on `stdGaussianPi ι` (open disc).**
Strict-inequality form `‖z‖ < 1 / (6 * c * √(r - 1))` for the Gaussian zero-free theorem. -/
theorem integral_exp_sum_ne_zero_stdGaussianPi
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset κ} {φ : κ → (ι → ℝ) → ℂ} {J : κ → Finset ι} {r c : ℕ} {z : ℂ}
    (hr : 2 ≤ r) (hc : 1 ≤ c)
    (hz : ‖z‖ < 1 / (6 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hlip : ∀ i ∈ s, IsOneLipschitzL1 (φ i))
    (hdep : ∀ i ∈ s, DependsOnCoords (J i) (φ i))
    (hcard : ∀ i ∈ s, (J i).card ≤ r)
    (hdeg : ∀ j : ι, (s.filter fun i ↦ j ∈ J i).card ≤ c) :
    ∫ x : ι → ℝ, Complex.exp (z * ∑ i ∈ s, φ i x) ∂stdGaussianPi ι ≠ 0 :=
  integral_exp_sum_ne_zero_stdGaussianPi_of_le hr hc hz.le hlip hdep hcard hdeg

/-- **Two-sided magnitude bounds on `stdGaussianPi ι`.**
Under `‖φ i x‖ ≤ L` and `‖z‖ ≤ 1 / (6 * c * √(r - 1))`, the Gaussian partition
function `Z(z) = ∫ x, exp (z * ∑ i : κ, φ i x) ∂stdGaussianPi ι` satisfies
`exp (-‖z‖ * |κ| * L) * exp (-π ^ 2 * |ι| / (32 * r)) ≤ ‖Z(z)‖ ≤ exp (‖z‖ * |κ| * L)`. -/
theorem norm_integral_exp_sum_bounds_stdGaussianPi
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {φ : κ → (ι → ℝ) → ℂ} {J : κ → Finset ι} {r c : ℕ} {L : ℝ} {z : ℂ}
    (hr : 2 ≤ r) (hc : 1 ≤ c)
    (hz : ‖z‖ ≤ 1 / (6 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hlip : ∀ i : κ, IsOneLipschitzL1 (φ i))
    (hdep : ∀ i : κ, DependsOnCoords (J i) (φ i))
    (hcard : ∀ i : κ, (J i).card ≤ r)
    (hdeg : ∀ j : ι, (Finset.univ.filter fun i : κ ↦ j ∈ J i).card ≤ c)
    (hbound : ∀ (i : κ) (x : ι → ℝ), ‖φ i x‖ ≤ L) :
    Real.exp (-‖z‖ * (Fintype.card κ : ℝ) * L) *
        Real.exp (-Real.pi ^ 2 * (Fintype.card ι : ℝ) / (32 * (r : ℝ))) ≤
      ‖∫ x : ι → ℝ, Complex.exp (z * ∑ i : κ, φ i x) ∂stdGaussianPi ι‖ ∧
    ‖∫ x : ι → ℝ, Complex.exp (z * ∑ i : κ, φ i x) ∂stdGaussianPi ι‖ ≤
      Real.exp (‖z‖ * (Fintype.card κ : ℝ) * L) := by
  have hexp_pt : ∀ x : ι → ℝ,
      Real.exp (-‖z‖ * (Fintype.card κ : ℝ) * L) ≤ ‖Complex.exp (z * ∑ i : κ, φ i x)‖ ∧
        ‖Complex.exp (z * ∑ i : κ, φ i x)‖ ≤ Real.exp (‖z‖ * (Fintype.card κ : ℝ) * L) := by
    intro x; rw [Complex.norm_exp]
    have hre : |(z * ∑ i : κ, φ i x).re| ≤ ‖z‖ * (Fintype.card κ : ℝ) * L := by
      calc
        |(z * ∑ i : κ, φ i x).re| ≤ ‖z‖ * ‖∑ i : κ, φ i x‖ :=
              (Complex.abs_re_le_norm _).trans (norm_mul _ _).le
        _ ≤ ‖z‖ * ((Fintype.card κ : ℝ) * L) :=
              mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
                hbound i x).trans (by simp [nsmul_eq_mul]))) (norm_nonneg _)
        _ = ‖z‖ * (Fintype.card κ : ℝ) * L := by ring
    obtain ⟨h1, h2⟩ := abs_le.mp hre
    exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr h2⟩
  have hint : Integrable (fun x : ι → ℝ ↦ Complex.exp (z * ∑ i : κ, φ i x)) (stdGaussianPi ι) :=
    IsOneLipschitzL1.integrable_exp_mul_sum_stdGaussianPi (s := Finset.univ) (fun i _ ↦ hlip i) z
  refine ⟨?_, (norm_integral_le_integral_norm _).trans
    ((integral_mono hint.norm (integrable_const _) fun x ↦ (hexp_pt x).2).trans_eq (by simp))⟩
  have hge := norm_condExpFinset_gaussian_ge (s := Finset.univ) (φ := φ) hr
    (fun i _ ↦ hlip i) z (Finset.Subset.refl Finset.univ)
    (fun T _ k hkT y ε hε ↦ (condExpFinset_gaussian_ne_zero_and_local_step (s := Finset.univ)
      hr hc hz (fun i _ ↦ hlip i) (fun i _ ↦ hdep i) (fun i _ ↦ hcard i) hdeg T).2 k hkT y ε hε)
    (fun T _ y ↦ (condExpFinset_gaussian_ne_zero_and_local_step (s := Finset.univ)
      hr hc hz (fun i _ ↦ hlip i) (fun i _ ↦ hdep i) (fun i _ ↦ hcard i) hdeg T).1 y)
    (fun _ ↦ 0)
  rw [condExpFinset_univ, ← stdGaussianPi_def, Finset.sdiff_self, Finset.card_univ] at hge
  have hinner : (fun y : ι → ℝ ↦ ‖condExpFinset (fun _ : ι ↦ gaussianReal 0 1) ∅
      (fun w ↦ Complex.exp (z * ∑ i : κ, φ i w)) y‖) =
      fun y : ι → ℝ ↦ ‖Complex.exp (z * ∑ i : κ, φ i y)‖ := funext fun y ↦ by
    simp only [condExpFinset_empty]
  rw [hinner, condExpFinset_univ, ← stdGaussianPi_def] at hge
  have hint_lb : Real.exp (-‖z‖ * (Fintype.card κ : ℝ) * L) ≤
      ∫ x : ι → ℝ, ‖Complex.exp (z * ∑ i : κ, φ i x)‖ ∂stdGaussianPi ι :=
    (by simp : Real.exp (-‖z‖ * (Fintype.card κ : ℝ) * L) =
      ∫ _x : ι → ℝ, Real.exp (-‖z‖ * (Fintype.card κ : ℝ) * L) ∂stdGaussianPi ι).trans_le
      (integral_mono (integrable_const _) hint.norm fun x ↦ (hexp_pt x).1)
  rw [show -(Fintype.card ι : ℝ) * Real.pi ^ 2 / (32 * (r : ℝ)) =
    -Real.pi ^ 2 * (Fintype.card ι : ℝ) / (32 * (r : ℝ)) by ring] at hge
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hint_lb (Real.exp_pos _).le).trans hge

/-- Predicate expressing that `φ : EuclideanSpace ℝ (Fin n) → ℂ` is `1`-Lipschitz in the `ℓ¹`
coordinate metric `∑ j, |x j - y j|`. -/
def IsEuclideanOneLipschitzL1 {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin n), ‖φ x - φ y‖ ≤ ∑ j : Fin n, |x j - y j|

/-- Definitional characterization of `IsEuclideanOneLipschitzL1`. -/
theorem isEuclideanOneLipschitzL1_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ) :
    IsEuclideanOneLipschitzL1 φ ↔
      ∀ x y : EuclideanSpace ℝ (Fin n), ‖φ x - φ y‖ ≤ ∑ j : Fin n, |x j - y j| := by
  rfl

/-- Characterization of `IsEuclideanOneLipschitzL1` for simplification and `grind`. -/
@[simp, grind =]
theorem isEuclideanOneLipschitzL1_iff {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ) :
    IsEuclideanOneLipschitzL1 φ ↔
      ∀ x y : EuclideanSpace ℝ (Fin n), ‖φ x - φ y‖ ≤ ∑ j : Fin n, |x j - y j| := by
  rfl

/-- Equivalence between `IsEuclideanOneLipschitzL1` on `EuclideanSpace ℝ (Fin n)` and
`IsOneLipschitzL1` on `Fin n → ℝ` via `WithLp.toLp 2`. -/
theorem isEuclideanOneLipschitzL1_iff_isOneLipschitzL1 {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) :
    IsEuclideanOneLipschitzL1 φ ↔ IsOneLipschitzL1 (fun x : Fin n → ℝ ↦ φ (WithLp.toLp 2 x)) := by
  rw [isEuclideanOneLipschitzL1_iff, isOneLipschitzL1_iff]
  exact ⟨fun h x y ↦ by simpa using h (WithLp.toLp 2 x) (WithLp.toLp 2 y),
    fun h x y ↦ by simpa using h (WithLp.ofLp x) (WithLp.ofLp y)⟩

/-- Predicate expressing that `φ : EuclideanSpace ℝ (Fin n) → α` depends only on the coordinates in
`J : Finset (Fin n)`. -/
def DependsOnEuclideanCoords {n : ℕ} {α : Type*} (J : Finset (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → α) : Prop :=
  ∀ ⦃x y : EuclideanSpace ℝ (Fin n)⦄, (∀ j ∈ J, x j = y j) → φ x = φ y

/-- Definitional characterization of `DependsOnEuclideanCoords`. -/
theorem dependsOnEuclideanCoords_def {n : ℕ} {α : Type*} (J : Finset (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → α) :
    DependsOnEuclideanCoords J φ ↔
      ∀ ⦃x y : EuclideanSpace ℝ (Fin n)⦄, (∀ j ∈ J, x j = y j) → φ x = φ y := by
  rfl

/-- Characterization of `DependsOnEuclideanCoords` for simplification and `grind`. -/
@[simp, grind =]
theorem dependsOnEuclideanCoords_iff {n : ℕ} {α : Type*} (J : Finset (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → α) :
    DependsOnEuclideanCoords J φ ↔
      ∀ ⦃x y : EuclideanSpace ℝ (Fin n)⦄, (∀ j ∈ J, x j = y j) → φ x = φ y := by
  rfl

/-- Equivalence between `DependsOnEuclideanCoords` on `EuclideanSpace ℝ (Fin n)` and
`DependsOnCoords` on `Fin n → ℝ` via `WithLp.toLp 2`. -/
theorem dependsOnEuclideanCoords_iff_dependsOnCoords {n : ℕ} {α : Type*} (J : Finset (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → α) :
    DependsOnEuclideanCoords J φ ↔ DependsOnCoords J (fun x : Fin n → ℝ ↦ φ (WithLp.toLp 2 x)) := by
  rw [dependsOnEuclideanCoords_iff, dependsOnCoords_iff]
  exact ⟨fun h x y hxy ↦ h fun j hj ↦ by simpa using hxy j hj,
    fun h x y hxy ↦ h fun j hj ↦ by simpa using hxy j hj⟩

/-- **Gaussian partition function zero-freeness on `EuclideanSpace ℝ (Fin n)` under
`ProbabilityTheory.stdGaussian`.**
If `φ : Fin m → EuclideanSpace ℝ (Fin n) → ℂ` are `1`-Lipschitz in the `ℓ¹` metric, each `φ i`
depends on a subset `J i ⊆ Finset.univ` of size at most `r ≥ 2`, each coordinate belongs to at
most `c ≥ 1` sets `J i`, and `‖z‖ < 1 / (6 * c * √(r - 1))`, then
`∫ x, exp (z * ∑ i : Fin m, φ i x) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≠ 0`. -/
theorem integral_exp_sum_ne_zero_stdGaussian
    {n m r c : ℕ} {φ : Fin m → EuclideanSpace ℝ (Fin n) → ℂ} {J : Fin m → Finset (Fin n)}
    {z : ℂ} (hr : 2 ≤ r) (hc : 1 ≤ c)
    (hz : ‖z‖ < 1 / (6 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hlip : ∀ i : Fin m, IsEuclideanOneLipschitzL1 (φ i))
    (hdep : ∀ i : Fin m, DependsOnEuclideanCoords (J i) (φ i))
    (hcard : ∀ i : Fin m, (J i).card ≤ r)
    (hdeg : ∀ j : Fin n, (Finset.univ.filter fun i : Fin m ↦ j ∈ J i).card ≤ c) :
    ∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (z * ∑ i : Fin m, φ i x)
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≠ 0 := by
  rw [integral_stdGaussian_eq_integral_stdGaussianPi]
  exact integral_exp_sum_ne_zero_stdGaussianPi (s := Finset.univ) hr hc hz
    (fun i _ ↦ (isEuclideanOneLipschitzL1_iff_isOneLipschitzL1 (φ i)).mp (hlip i))
    (fun i _ ↦ (dependsOnEuclideanCoords_iff_dependsOnCoords (J i) (φ i)).mp (hdep i))
    (fun i _ ↦ hcard i) hdeg

/-- **Two-sided magnitude bounds on `EuclideanSpace ℝ (Fin n)` under
`ProbabilityTheory.stdGaussian`.**
Under `‖φ i x‖ ≤ L` and `‖z‖ ≤ 1 / (6 * c * √(r - 1))`,
`exp (-‖z‖ * m * L) * exp (-π ^ 2 * n / (32 * r)) ≤ ‖∫ x, exp (z * ∑ i, φ i x) ∂stdGaussian‖ ≤
exp (‖z‖ * m * L)`. -/
theorem norm_integral_exp_sum_bounds_stdGaussian
    {n m r c : ℕ} {φ : Fin m → EuclideanSpace ℝ (Fin n) → ℂ} {J : Fin m → Finset (Fin n)}
    {L : ℝ} {z : ℂ} (hr : 2 ≤ r) (hc : 1 ≤ c)
    (hz : ‖z‖ ≤ 1 / (6 * (c : ℝ) * Real.sqrt ((r : ℝ) - 1)))
    (hlip : ∀ i : Fin m, IsEuclideanOneLipschitzL1 (φ i))
    (hdep : ∀ i : Fin m, DependsOnEuclideanCoords (J i) (φ i))
    (hcard : ∀ i : Fin m, (J i).card ≤ r)
    (hdeg : ∀ j : Fin n, (Finset.univ.filter fun i : Fin m ↦ j ∈ J i).card ≤ c)
    (hbound : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin n)), ‖φ i x‖ ≤ L) :
    Real.exp (-‖z‖ * (m : ℝ) * L) *
        Real.exp (-Real.pi ^ 2 * (n : ℝ) / (32 * (r : ℝ))) ≤
      ‖∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (z * ∑ i : Fin m, φ i x)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))‖ ∧
    ‖∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (z * ∑ i : Fin m, φ i x)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))‖ ≤
      Real.exp (‖z‖ * (m : ℝ) * L) := by
  rw [integral_stdGaussian_eq_integral_stdGaussianPi]
  simpa using norm_integral_exp_sum_bounds_stdGaussianPi (φ := fun i x ↦ φ i (WithLp.toLp 2 x))
    hr hc hz
    (fun i ↦ (isEuclideanOneLipschitzL1_iff_isOneLipschitzL1 (φ i)).mp (hlip i))
    (fun i ↦ (dependsOnEuclideanCoords_iff_dependsOnCoords (J i) (φ i)).mp (hdep i))
    hcard hdeg (fun i x ↦ hbound i (WithLp.toLp 2 x))

end GaussianZeroFree

/-! ### 4. Section `(3.1)` Entireness and Quantitative Radial Truncation Convergence -/

section RadialTruncationConvergence

/-- For any finite sum of `IsOneLipschitzL1` potentials `φ i` (`i ∈ s`), the Gaussian partition
function `w ↦ ∫ x, Complex.exp (w * ∑ i ∈ s, φ i x) ∂stdGaussianPi ι` is entire on `ℂ`. -/
theorem differentiable_integral_exp_sum_stdGaussianPi {ι κ : Type*} [Fintype ι]
    {s : Finset κ} {φ : κ → (ι → ℝ) → ℂ} (hlip : ∀ i ∈ s, IsOneLipschitzL1 (φ i)) :
    Differentiable ℂ
      (fun w : ℂ ↦ ∫ x : ι → ℝ, Complex.exp (w * ∑ i ∈ s, φ i x) ∂stdGaussianPi ι) := by
  intro w₀
  let C₀ : ℝ := ∑ i ∈ s, ‖φ i 0‖
  let K₁ : ℝ := (‖w₀‖ + 1) * (s.card : ℝ)
  have hsum_cont : Continuous (fun x : ι → ℝ ↦ ∑ i ∈ s, φ i x) :=
    continuous_finsetSum s fun i hi ↦ (hlip i hi).continuous
  have hF'_meas : AEStronglyMeasurable
      (fun x : ι → ℝ ↦ (∑ i ∈ s, φ i x) * Complex.exp (w₀ * ∑ i ∈ s, φ i x))
      (stdGaussianPi ι) :=
    (hsum_cont.mul (Complex.continuous_exp.comp
      (continuous_const.mul hsum_cont))).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w x ↦ Complex.exp (w * ∑ i ∈ s, φ i x))
    (F' := fun w x ↦ (∑ i ∈ s, φ i x) * Complex.exp (w * ∑ i ∈ s, φ i x))
    (Metric.ball_mem_nhds w₀ one_pos)
    (Eventually.of_forall fun w ↦ (Complex.continuous_exp.comp
      ((continuous_const (y := w)).mul hsum_cont)).aestronglyMeasurable)
    (IsOneLipschitzL1.integrable_exp_mul_sum_stdGaussianPi hlip w₀)
    hF'_meas
    (ae_of_all _ fun x w hw ↦ ?_)
    ((((integrable_exp_mul_sum_abs_stdGaussianPi (ι := ι) K₁).const_mul C₀).add
      ((integrable_abs_pow_sum_abs_stdGaussianPi (ι := ι) 1 K₁).const_mul
        (s.card : ℝ))).const_mul (Real.exp ((‖w₀‖ + 1) * C₀)))
    (ae_of_all _ fun x w _ ↦ ?_)).2.differentiableAt
  · rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_norm : ‖w‖ ≤ ‖w₀‖ + 1 := by
      calc ‖w‖ = ‖(w - w₀) + w₀‖ := by abel_nf
        _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
        _ ≤ ‖w₀‖ + 1 := by linarith
    have hsum_x := norm_sum_lip_le hlip x
    have hexp_le : ‖Complex.exp (w * ∑ i ∈ s, φ i x)‖ ≤
        Real.exp ((‖w₀‖ + 1) * C₀) * Real.exp (K₁ * ∑ j, |x j|) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (w * ∑ i ∈ s, φ i x).re ≤ ‖w‖ * ‖∑ i ∈ s, φ i x‖ :=
        (Complex.re_le_norm _).trans (norm_mul _ _).le
      have h2 : ‖w‖ * ‖∑ i ∈ s, φ i x‖ ≤ (‖w₀‖ + 1) * (C₀ + (s.card : ℝ) * ∑ j, |x j|) :=
        mul_le_mul hw_norm hsum_x (norm_nonneg _) (by positivity)
      linarith [show (‖w₀‖ + 1) * (C₀ + (s.card : ℝ) * ∑ j, |x j|) =
        (‖w₀‖ + 1) * C₀ + K₁ * ∑ j, |x j| by dsimp [K₁]; ring]
    simp only [Pi.add_apply]
    rw [norm_mul, pow_one]
    calc
      ‖∑ i ∈ s, φ i x‖ * ‖Complex.exp (w * ∑ i ∈ s, φ i x)‖
          ≤ (C₀ + (s.card : ℝ) * ∑ j, |x j|) *
              (Real.exp ((‖w₀‖ + 1) * C₀) * Real.exp (K₁ * ∑ j, |x j|)) :=
            mul_le_mul hsum_x hexp_le (norm_nonneg _) (by positivity)
      _ = Real.exp ((‖w₀‖ + 1) * C₀) *
            (C₀ * Real.exp (K₁ * ∑ j, |x j|) +
              (s.card : ℝ) * ((∑ j, |x j|) * Real.exp (K₁ * ∑ j, |x j|))) := by ring
  · have hd : HasDerivAt (fun u : ℂ ↦ u * ∑ i ∈ s, φ i x) (1 * ∑ i ∈ s, φ i x) w :=
      (hasDerivAt_id w).mul_const (∑ i ∈ s, φ i x)
    simpa [mul_comm] using hd.cexp

/-- **Quantitative radial truncation tail bound on `stdGaussianPi ι`.**
Let `φ₀ i x = φ i x - φ i 0` be centered `IsOneLipschitzL1` potentials and
`φ_{i, L} x = radialProjBall L (φ₀ i x)`. For `0 ≤ L`, `0 ≤ R`, and `‖w‖ ≤ R`,
`‖∫ x, exp (w * ∑ i ∈ s, φ₀ i x) ∂stdGaussianPi ι - ∫ x, exp (w * ∑ i ∈ s, φ_{i, L} x)
∂stdGaussianPi ι‖ ≤ 2 * Real.exp (-L) * ∫ x, Real.exp ((R * s.card + 1) * ∑ j, |x j|)
∂stdGaussianPi ι`. -/
theorem norm_integral_exp_sum_sub_radialProjBall_le_stdGaussianPi
    {ι κ : Type*} [Fintype ι] {s : Finset κ} {φ : κ → (ι → ℝ) → ℂ}
    (hlip : ∀ i ∈ s, IsOneLipschitzL1 (φ i))
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖(∫ x : ι → ℝ, Complex.exp (w * ∑ i ∈ s, (φ i x - φ i 0)) ∂stdGaussianPi ι) -
      ∫ x : ι → ℝ, Complex.exp (w * ∑ i ∈ s, radialProjBall L (φ i x - φ i 0))
        ∂stdGaussianPi ι‖ ≤
      2 * Real.exp (-L) *
        ∫ x : ι → ℝ, Real.exp ((R * (s.card : ℝ) + 1) * ∑ j : ι, |x j|) ∂stdGaussianPi ι := by
  let μ : Measure (ι → ℝ) := stdGaussianPi ι
  let φ₀ : κ → (ι → ℝ) → ℂ := fun i x ↦ φ i x - φ i 0
  let φL : κ → (ι → ℝ) → ℂ := fun i x ↦ radialProjBall L (φ₀ i x)
  have hlip₀ : ∀ i ∈ s, IsOneLipschitzL1 (φ₀ i) := fun i hi ↦ (hlip i hi).sub_apply 0
  have hφ₀_bound : ∀ i ∈ s, ∀ x : ι → ℝ, ‖φ₀ i x‖ ≤ ∑ j : ι, |x j| := fun i hi x ↦
    (hlip₀ i hi).norm_le_sum_abs_of_zero (sub_self _) x
  have h0_int := IsOneLipschitzL1.integrable_exp_mul_sum_stdGaussianPi hlip₀ w
  have hL_int := IsOneLipschitzL1.integrable_exp_mul_sum_stdGaussianPi
    (fun i hi ↦ (hlip₀ i hi).radialProjBall hL) w
  rw [← integral_sub h0_int hL_int, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (h0_int.sub hL_int).norm
    ((integrable_exp_mul_sum_abs_stdGaussianPi (ι := ι) (R * (s.card : ℝ) + 1)).const_mul _)
    fun x ↦ ?_)
  by_cases hx : ∑ j : ι, |x j| ≤ L
  · have hsum_eq : ∑ i ∈ s, φL i x = ∑ i ∈ s, φ₀ i x := Finset.sum_congr rfl fun i hi ↦
      radialProjBall_eq_self ((hφ₀_bound i hi x).trans hx)
    rw [hsum_eq, sub_self, norm_zero]; positivity
  · have hlt : L < ∑ j : ι, |x j| := lt_of_not_ge hx
    have hexp_le : ∀ ψ : κ → (ι → ℝ) → ℂ, (∀ i ∈ s, ‖ψ i x‖ ≤ ∑ j : ι, |x j|) →
        ‖Complex.exp (w * ∑ i ∈ s, ψ i x)‖ ≤ Real.exp (R * (s.card : ℝ) * ∑ j : ι, |x j|) :=
      fun ψ hψ ↦ by
        rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
        have h1 : (w * ∑ i ∈ s, ψ i x).re ≤ ‖w‖ * ‖∑ i ∈ s, ψ i x‖ :=
          (Complex.re_le_norm _).trans (norm_mul _ _).le
        have h2 : ‖∑ i ∈ s, ψ i x‖ ≤ (s.card : ℝ) * ∑ j : ι, |x j| :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum hψ).trans (by simp [nsmul_eq_mul]))
        have h3 : ‖w‖ * ‖∑ i ∈ s, ψ i x‖ ≤ R * ((s.card : ℝ) * ∑ j : ι, |x j|) :=
          mul_le_mul hw h2 (norm_nonneg _) hR
        linarith [show R * ((s.card : ℝ) * ∑ j : ι, |x j|) =
          R * (s.card : ℝ) * ∑ j : ι, |x j| by ring]
    have h1 := hexp_le φ₀ fun i hi ↦ hφ₀_bound i hi x
    have h2 := hexp_le φL fun i hi ↦ (norm_radialProjBall_le_norm hL _).trans (hφ₀_bound i hi x)
    have hexp_markov : 1 ≤ Real.exp (-L) * Real.exp (∑ j : ι, |x j|) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc
      ‖Complex.exp (w * ∑ i ∈ s, φ₀ i x) - Complex.exp (w * ∑ i ∈ s, φL i x)‖
          ≤ ‖Complex.exp (w * ∑ i ∈ s, φ₀ i x)‖ + ‖Complex.exp (w * ∑ i ∈ s, φL i x)‖ :=
            norm_sub_le _ _
      _ ≤ (2 * Real.exp (R * (s.card : ℝ) * ∑ j : ι, |x j|)) * 1 := by linarith
      _ ≤ (2 * Real.exp (R * (s.card : ℝ) * ∑ j : ι, |x j|)) *
            (Real.exp (-L) * Real.exp (∑ j : ι, |x j|)) :=
            mul_le_mul_of_nonneg_left hexp_markov (by positivity)
      _ = 2 * Real.exp (-L) *
            (Real.exp (R * (s.card : ℝ) * ∑ j : ι, |x j|) * Real.exp (∑ j : ι, |x j|)) := by ring
      _ = 2 * Real.exp (-L) * Real.exp ((R * (s.card : ℝ) + 1) * ∑ j : ι, |x j|) := by
            rw [← Real.exp_add]; congr 2; ring

/-- **Locally uniform convergence of radially truncated Gaussian partition functions.**
For any finite family of `IsOneLipschitzL1` potentials `φ i` (`i ∈ s`), as `L → ∞` in `atTop`,
the truncated partition functions
`w ↦ ∫ x, Complex.exp (w * ∑ i ∈ s, radialProjBall L (φ i x - φ i 0)) ∂stdGaussianPi ι`
converge locally uniformly on `ℂ` to
`w ↦ ∫ x, Complex.exp (w * ∑ i ∈ s, (φ i x - φ i 0)) ∂stdGaussianPi ι`. -/
theorem tendstoLocallyUniformly_stdGaussianPi_radialProjBall
    {ι κ : Type*} [Fintype ι] {s : Finset κ} {φ : κ → (ι → ℝ) → ℂ}
    (hlip : ∀ i ∈ s, IsOneLipschitzL1 (φ i)) :
    TendstoLocallyUniformly
      (fun L : ℝ ↦ fun w : ℂ ↦
        ∫ x : ι → ℝ, Complex.exp (w * ∑ i ∈ s, radialProjBall L (φ i x - φ i 0))
          ∂stdGaussianPi ι)
      (fun w : ℂ ↦ ∫ x : ι → ℝ, Complex.exp (w * ∑ i ∈ s, (φ i x - φ i 0)) ∂stdGaussianPi ι)
      atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R₀ : ℝ := max R 0
  let M : ℝ := 2 * ∫ x : ι → ℝ, Real.exp ((R₀ * (s.card : ℝ) + 1) * ∑ j : ι, |x j|)
    ∂stdGaussianPi ι
  have hlim : Tendsto (fun L : ℝ ↦ M * Real.exp (-L)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hlim.eventually_lt_const hε] with L hL hL_lt w hw
  rw [dist_eq_norm]
  have hw_le : ‖w‖ ≤ R₀ := by
    have hmem := hR hw; rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  have htail := norm_integral_exp_sum_sub_radialProjBall_le_stdGaussianPi hlip hL (le_max_right R 0)
    hw_le
  rw [show 2 * Real.exp (-L) * ∫ x : ι → ℝ, Real.exp ((R₀ * (s.card : ℝ) + 1) * ∑ j : ι, |x j|)
    ∂stdGaussianPi ι = M * Real.exp (-L) by dsimp [M]; ring] at htail
  exact htail.trans_lt hL_lt

end RadialTruncationConvergence

/-! ### 5. Joint Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 3)` -/

section NonVacuityWitness

/-- Concrete non-degenerate `1`-Lipschitz bounded potentials on `EuclideanSpace ℝ (Fin 3)`
(`n = 3, m = 2, r = 2, c = 2`) with `z = 1 / 13 ≠ 0` inside the disc `‖z‖ < 1 / (6 * c * √(r - 1))`,
witnessing that all hypotheses of `integral_exp_sum_ne_zero_stdGaussian` and
`norm_integral_exp_sum_bounds_stdGaussian` are jointly consistent and non-vacuous. -/
theorem exists_nondegenerate_stdGaussian_zeroFree_witness :
    ∃ (φ : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℂ) (J : Fin 2 → Finset (Fin 3))
      (z : ℂ) (L : ℝ),
      z ≠ 0 ∧ 0 < L ∧
      ‖z‖ < 1 / (6 * (2 : ℝ) * Real.sqrt ((2 : ℝ) - 1)) ∧
      (∀ i : Fin 2, IsEuclideanOneLipschitzL1 (φ i)) ∧
      (∀ i : Fin 2, DependsOnEuclideanCoords (J i) (φ i)) ∧
      (∀ i : Fin 2, (J i).card ≤ 2) ∧
      (∀ j : Fin 3, (Finset.univ.filter fun i : Fin 2 ↦ j ∈ J i).card ≤ 2) ∧
      (∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 3)), ‖φ i x‖ ≤ L) ∧
      ∫ x : EuclideanSpace ℝ (Fin 3), Complex.exp (z * ∑ i : Fin 2, φ i x)
        ∂stdGaussian (EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℂ := fun i x ↦
    if i = 0 then radialProjBall 1 ((x 0 : ℂ) - (x 1 : ℂ))
    else radialProjBall 1 ((x 1 : ℂ) + Complex.I * (x 2 : ℂ))
  let J : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0, 1} else {1, 2}
  let z : ℂ := (1 / 13 : ℝ)
  have hz_lt : ‖z‖ < 1 / (6 * (2 : ℝ) * Real.sqrt ((2 : ℝ) - 1)) := by
    dsimp [z]; rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hlip : ∀ i : Fin 2, IsEuclideanOneLipschitzL1 (φ i) := fun i ↦
    (isEuclideanOneLipschitzL1_iff _).mpr fun x y ↦ by
      fin_cases i
      · dsimp only [φ]
        refine (radialProjBall_lip zero_le_one _ _).trans ?_
        rw [show ((x 0 : ℂ) - (x 1 : ℂ)) - ((y 0 : ℂ) - (y 1 : ℂ)) =
          ((x 0 - y 0 : ℝ) : ℂ) - ((x 1 - y 1 : ℝ) : ℂ) by push_cast; ring, Fin.sum_univ_three]
        calc ‖((x 0 - y 0 : ℝ) : ℂ) - ((x 1 - y 1 : ℝ) : ℂ)‖
            ≤ ‖((x 0 - y 0 : ℝ) : ℂ)‖ + ‖((x 1 - y 1 : ℝ) : ℂ)‖ := norm_sub_le _ _
          _ = |x 0 - y 0| + |x 1 - y 1| := by
                rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ |x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| := by linarith [abs_nonneg (x 2 - y 2)]
      · dsimp only [φ]
        refine (radialProjBall_lip zero_le_one _ _).trans ?_
        rw [show ((x 1 : ℂ) + Complex.I * (x 2 : ℂ)) - ((y 1 : ℂ) + Complex.I * (y 2 : ℂ)) =
          ((x 1 - y 1 : ℝ) : ℂ) + Complex.I * ((x 2 - y 2 : ℝ) : ℂ) by push_cast; ring,
          Fin.sum_univ_three]
        calc ‖((x 1 - y 1 : ℝ) : ℂ) + Complex.I * ((x 2 - y 2 : ℝ) : ℂ)‖
            ≤ ‖((x 1 - y 1 : ℝ) : ℂ)‖ + ‖Complex.I * ((x 2 - y 2 : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = |x 1 - y 1| + |x 2 - y 2| := by
                rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ |x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| := by linarith [abs_nonneg (x 0 - y 0)]
  have hdep : ∀ i : Fin 2, DependsOnEuclideanCoords (J i) (φ i) := fun i ↦
    (dependsOnEuclideanCoords_iff _ _).mpr fun x y hxy ↦ by
      fin_cases i
      · have h0 : x 0 = y 0 := hxy 0 (by simp [J])
        have h1 : x 1 = y 1 := hxy 1 (by simp [J])
        dsimp only [φ]; simp only [Fin.zero_eta, ite_true, h0, h1]
      · have h1 : x 1 = y 1 := hxy 1 (by simp [J])
        have h2 : x 2 = y 2 := hxy 2 (by simp [J])
        dsimp only [φ]; simp only [Fin.mk_one, Fin.reduceEq, ite_false, h1, h2]
  have hcard : ∀ i : Fin 2, (J i).card ≤ 2 := fun i ↦ by fin_cases i <;> simp [J]
  have hdeg : ∀ j : Fin 3, (Finset.univ.filter fun i : Fin 2 ↦ j ∈ J i).card ≤ 2 := fun j ↦
    (Finset.card_filter_le _ _).trans (by simp)
  have hbound : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 3)), ‖φ i x‖ ≤ 1 := fun i x ↦ by
    fin_cases i <;> exact norm_radialProjBall_le zero_le_one _
  exact ⟨φ, J, z, 1, by simp [z], zero_lt_one, hz_lt, hlip, hdep, hcard, hdeg, hbound,
    integral_exp_sum_ne_zero_stdGaussian (by norm_num) (by norm_num) hz_lt hlip hdep hcard hdeg⟩

end NonVacuityWitness

end Papers.arxiv_2406_04179
