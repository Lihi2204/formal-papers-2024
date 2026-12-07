module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Starnes, Guannan Zhang, Viktor
   Reshniak, Clayton Webster, "Anisotropic Gaussian Smoothing for Gradient-based Optimization",
   arXiv:2411.11747, https://arxiv.org/abs/2411.11747. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.SilverStepsize
public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Papers.arxiv_2411_11747.GaussianDifferentiation
public import Papers.arxiv_2411_11747.GaussianMoments
public import Papers.arxiv_2411_11747.SmoothingProperties
public import Mathlib.Probability.ProductMeasure

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Anisotropic Gaussian Smoothing Stochastic Gradient Descent (AGS-SGD)

Stochastic trajectory construction on the canonical i.i.d. uniform product space, one-step expected
smooth descent, and non-convex convergence bounds for Anisotropic Gaussian Smoothing Stochastic
Gradient Descent (AGS-SGD) on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `Papers.arxiv_2411_11747.unifSampleMeasure`: canonical i.i.d. uniform product probability
  measure on `ℕ → Fin K` (`1 ≤ K`).
* `Papers.arxiv_2411_11747.exists_prefix_fun_of_rec`,
  `Papers.arxiv_2411_11747.integral_unifSampleMeasure_prefix_eval`,
  `Papers.arxiv_2411_11747.integrable_of_prefix_fun`: prefix representation, integrability,
  and one-step uniform expectation factorization on `unifSampleMeasure K hK`.
* `Papers.arxiv_2411_11747.gaussianSmooth_finAvg`,
  `Papers.arxiv_2411_11747.gaussianSmoothGrad_finAvg_of_bounded_grad`: finite-sum expectation
  linearity `f_S(x) = K⁻¹ ∑_k f_{k, S}(x)` and gradient counterpart under bounded component
  gradients.
* `Papers.arxiv_2411_11747.agssgdIter`: recursive stochastic iterate sequence `x_t` of AGS-SGD
  (Algorithm 2, `main.tex:489`).
* `Papers.arxiv_2411_11747.agssgd_weighted_sum_grad_sq_le`,
  `Papers.arxiv_2411_11747.agssgd_convergence`: step-weighted expected squared smoothed
  gradient bound and variable-step convergence rate.
* `Papers.arxiv_2411_11747.agssgd_paper_unsquared_lam_counterexample`: concrete counterexample
  refuting the un-squared second-moment bound `≤ lam` in Theorem 4.1 (`main.tex:512-528`).
* `Papers.arxiv_2411_11747.agssgd_witness`: concrete `K = 2` non-quadratic finite-sum
  intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

From `main.tex` (`arXiv:2411.11747v1`), Section 2, Section 4, and
Appendix C:

* Section 2 finite-sum smoothing identity `f_S(x) = 𝔼[f_{k, S}(x)]`: `gaussianSmooth_finAvg`,
  `gaussianSmoothGrad_finAvg_of_bounded_grad`.
* Algorithm 2 (`main.tex:489`): `agssgdIter`.
* Theorem 4.1 (`main.tex:512`): `agssgd_weighted_sum_grad_sq_le`, `agssgd_convergence`,
  `agssgd_paper_unsquared_lam_counterexample`.

## Formalization Notes

* In Theorem 4.1 (`main.tex:512-528`), the second-moment assumption is stated with `lam ^ 2`
  matching Appendix C (`main.tex:1485`, `𝔼[‖∇ f_{k,Σ}‖²] ≤ 2 λ² + ...`) rather than the
  un-squared `λ` in the theorem display (refuted by `agssgd_paper_unsquared_lam_counterexample`),
  and zero-padded initial smoothing matrix `S₀ = 0` is made explicit in `B (S0 (t + 1)) (S0 t)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_11747

section SampleMeasure

/-- Canonical i.i.d. uniform product probability measure on `ℕ → Fin K` for `1 ≤ K`. -/
def unifSampleMeasure (K : ℕ) (hK : 1 ≤ K) : Measure (ℕ → Fin K) :=
  Measure.infinitePi fun _ ↦ ProbabilityTheory.uniformFinMeasure K hK

/-- Definitional equation for `unifSampleMeasure`. -/
theorem unifSampleMeasure_def (K : ℕ) (hK : 1 ≤ K) :
    unifSampleMeasure K hK =
      Measure.infinitePi fun _ ↦ ProbabilityTheory.uniformFinMeasure K hK := by
  rfl

instance instIsProbabilityMeasureUnifSampleMeasure (K : ℕ) (hK : 1 ≤ K) :
    IsProbabilityMeasure (unifSampleMeasure K hK) := by
  dsimp only [unifSampleMeasure]
  infer_instance

/-- Prefix representation of a finite-horizon recursion `y 0 ω = y0`,
`y (t + 1) ω = step t (y t ω) (ω t)`. -/
lemma exists_prefix_fun_of_rec {α β : Type*} (y0 : β) (step : ℕ → β → α → β) :
    ∀ t : ℕ, ∃ g : (Fin t → α) → β, ∀ ω : ℕ → α,
      (Nat.rec y0 (fun k prev ↦ step k prev (ω k)) t : β) = g (fun i : Fin t ↦ ω i.1) := by
  intro t
  induction t with
  | zero => exact ⟨fun _ ↦ y0, fun _ ↦ rfl⟩
  | succ t ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨fun p ↦ step t (g (fun i : Fin t ↦ p ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
      (p ⟨t, Nat.lt_succ_self t⟩), fun ω ↦ ?_⟩
    simp only
    rw [hg ω]

/-- Any real-valued function on `ℕ → Fin K` that factors through the first `t` coordinates is
measurable and integrable under `unifSampleMeasure K hK`. -/
lemma integrable_of_prefix_fun {K : ℕ} (hK : 1 ≤ K) (t : ℕ) (φ : (ℕ → Fin K) → ℝ)
    (hpref : ∃ g : (Fin t → Fin K) → ℝ, ∀ ω, φ ω = g (fun i : Fin t ↦ ω i.1)) :
    Integrable φ (unifSampleMeasure K hK) := by
  obtain ⟨g, hg⟩ := hpref
  have hmeas : Measurable φ := by
    rw [show φ = g ∘ (fun ω (i : Fin t) ↦ ω i.1) from funext hg]
    exact Measurable.of_discrete.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)
  refine (integrable_const (∑ p : Fin t → Fin K, |g p|)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, hg ω]
  exact Finset.single_le_sum (f := fun p : Fin t → Fin K ↦ |g p|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)

/-- Independence and expectation factorization over the coordinate `ω t` for any function of the
first `t + 1` coordinates under `unifSampleMeasure K hK`. -/
lemma integral_unifSampleMeasure_prefix_eval {K : ℕ} (hK : 1 ≤ K) (t : ℕ) {β : Type*}
    {Z : (ℕ → Fin K) → Fin K → β} (F : (ℕ → Fin K) → β)
    (hZ_eq : ∀ ω k, Z ω k = F (Function.update ω t k))
    (hF_prefix : ∃ g : (Fin (t + 1) → Fin K) → β, ∀ ω, F ω = g (fun i : Fin (t + 1) ↦ ω i.1))
    (φ : β → ℝ) :
    ∫ ω, φ (Z ω (ω t)) ∂(unifSampleMeasure K hK) =
      ∫ ω, ((K : ℝ)⁻¹ * ∑ k : Fin K, φ (Z ω k)) ∂(unifSampleMeasure K hK) := by
  obtain ⟨g, hg⟩ := hF_prefix
  have hZk_pref : ∀ k : Fin K, ∃ gk : (Fin t → Fin K) → ℝ,
      ∀ ω, φ (Z ω k) = gk (fun i : Fin t ↦ ω i.1) := fun k ↦ by
    refine ⟨fun p ↦ φ (g (fun i : Fin (t + 1) ↦
      if h : i.1 < t then p ⟨i.1, h⟩ else k)), fun ω ↦ ?_⟩
    rw [hZ_eq, hg]
    congr 2; ext i
    by_cases hi : i.1 < t
    · simp [hi, Function.update_of_ne hi.ne]
    · have hit : i.1 = t := by omega
      simp [hit]
  let ind : Fin K → (ℕ → Fin K) → ℝ :=
    fun k ω ↦ ({k} : Set (Fin K)).indicator (fun _ ↦ (1 : ℝ)) (ω t)
  have hind_indep : ∀ k : Fin K, IndepFun (ind k) (fun ω ↦ φ (Z ω k))
      (unifSampleMeasure K hK) := fun k ↦ by
    obtain ⟨gk, hgk⟩ := hZk_pref k
    let gk' : (Finset.range t → Fin K) → ℝ :=
      fun p ↦ gk (fun i : Fin t ↦ p ⟨i.1, Finset.mem_range.2 i.2⟩)
    have hpref : (fun ω ↦ φ (Z ω k)) = gk' ∘ (fun ω (j : Finset.range t) ↦ ω j.1) := by
      ext ω; simp [gk', hgk]
    have hind := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ProbabilityTheory.uniformFinMeasure K hK)
      (X := fun _ (m : Fin K) ↦ m) (fun _ ↦ measurable_id)).indepFun_finset
      {t} (Finset.range t) (Finset.disjoint_singleton_left.2 Finset.notMem_range_self)
      (fun _ ↦ measurable_pi_apply _)
    have hcomp := hind.comp
      (φ := fun h : ({t} : Finset ℕ) → Fin K ↦
        ({k} : Set (Fin K)).indicator (fun _ ↦ (1 : ℝ)) (h ⟨t, Finset.mem_singleton_self t⟩))
      (ψ := gk') Measurable.of_discrete Measurable.of_discrete
    rwa [← hpref] at hcomp
  have hind_meas : ∀ k : Fin K, Measurable (ind k) := fun k ↦
    (measurable_const.indicator (measurableSet_singleton k)).comp (measurable_pi_apply t)
  have hind_int : ∀ k : Fin K, Integrable (ind k) (unifSampleMeasure K hK) := fun k ↦
    (integrable_const (1 : ℝ)).mono' (hind_meas k).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by dsimp only [ind]; by_cases h : ω t = k <;> simp [h])
  have hZk_int : ∀ k : Fin K, Integrable (fun ω ↦ φ (Z ω k)) (unifSampleMeasure K hK) := fun k ↦
    integrable_of_prefix_fun hK t _ (hZk_pref k)
  have hsplit : (fun ω : ℕ → Fin K ↦ φ (Z ω (ω t))) =
      fun ω ↦ ∑ k : Fin K, (ind k * fun ω' ↦ φ (Z ω' k)) ω := by
    ext ω; simp only [Pi.mul_apply]
    rw [Finset.sum_eq_single (ω t)]
    · simp [ind]
    · intro k _ hk; simp [ind, hk.symm]
    · intro hmem; exact absurd (Finset.mem_univ (ω t)) hmem
  rw [hsplit, integral_finsetSum Finset.univ
      (fun k _ ↦ IndepFun.integrable_mul (hind_indep k) (hind_int k) (hZk_int k))]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun k _ ↦ (hZk_int k).const_mul (K : ℝ)⁻¹]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hZk_meas : Measurable (fun ω ↦ φ (Z ω k)) := by
    obtain ⟨gk, hgk⟩ := hZk_pref k
    rw [show (fun ω ↦ φ (Z ω k)) = gk ∘ (fun ω (i : Fin t) ↦ ω i.1) from funext fun ω ↦ hgk ω]
    exact Measurable.of_discrete.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)
  simp only [Pi.mul_apply]
  rw [(hind_indep k).integral_fun_mul_eq_mul_integral (hind_meas k).aestronglyMeasurable
    hZk_meas.aestronglyMeasurable, integral_const_mul]
  congr 1
  have hpre : ind k = ((fun ω : ℕ → Fin K ↦ ω t) ⁻¹' {k}).indicator (1 : (ℕ → Fin K) → ℝ) := by
    ext ω; by_cases h : ω t = k <;> simp [ind, h]
  dsimp only [unifSampleMeasure]
  rw [hpre, integral_indicator_one ((measurable_pi_apply t) (measurableSet_singleton k)),
    measureReal_def, ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton k),
    Measure.infinitePi_map_eval _ t, ProbabilityTheory.uniformFinMeasure_apply_singleton,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

end SampleMeasure

section AGSSGD

variable {d K : ℕ}

/-- Recursive stochastic iterate sequence `x_t` of Anisotropic Gaussian Smoothing Stochastic
Gradient Descent (AGS-SGD): `x₀` at `t = 0`, and
`x_{t+1} ω = x_t ω - eta t • ∇ f_{ω t, S t}(x_t ω)`. -/
def agssgdIter (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin K) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x0
  | t + 1 =>
      let x := agssgdIter S f eta x0 ω t
      x - eta t • gradient (gaussianSmooth (S t) (f (ω t))) x

/-- Definitional equation for `agssgdIter`. -/
theorem agssgdIter_def (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin K) (t : ℕ) :
    agssgdIter S f eta x0 ω t = match t with
      | 0 => x0
      | k + 1 =>
          let x := agssgdIter S f eta x0 ω k
          x - eta k • gradient (gaussianSmooth (S k) (f (ω k))) x := by
  cases t <;> rfl

@[simp]
theorem agssgdIter_zero (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin K) :
    agssgdIter S f eta x0 ω 0 = x0 := by
  simp [agssgdIter]

@[simp]
theorem agssgdIter_succ (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (ω : ℕ → Fin K) (t : ℕ) :
    agssgdIter S f eta x0 ω (t + 1) =
      agssgdIter S f eta x0 ω t -
        eta t • gradient (gaussianSmooth (S t) (f (ω t))) (agssgdIter S f eta x0 ω t) := by
  simp [agssgdIter]

/-- Average objective `f(x) = K⁻¹ ∑ k, f_k(x)` is `L`-smooth whenever each `f_k` is `L`-smooth. -/
lemma hasLipschitzGrad_finAvg (hK : 1 ≤ K) {L : ℝ}
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradf k)) :
    TauCeti.HasLipschitzGrad L
      (fun x ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k x)
      (fun x ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k x) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨(hf ⟨0, hK⟩).nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum : HasFDerivAt (fun z ↦ ∑ k : Fin K, f k z)
        (∑ k : Fin K, innerSL ℝ (gradf k x)) x :=
      HasFDerivAt.fun_sum fun k _ ↦ (hf k).hasFDerivAt x
    refine (hsum.const_mul (K : ℝ)⁻¹).congr_fderiv ?_
    ext v
    simp only [smul_apply, sum_apply, smul_eq_mul, innerSL_apply_apply]
    rw [real_inner_smul_left, sum_inner]
  · calc ‖(K : ℝ)⁻¹ • ∑ k : Fin K, gradf k x - (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y‖
        = (K : ℝ)⁻¹ * ‖∑ k : Fin K, (gradf k x - gradf k y)‖ := by
          rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 hK_pos.le)]
      _ ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradf k x - gradf k y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hK_pos.le)
      _ ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, L * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ (hf k).lipschitz x y)
            (inv_nonneg.2 hK_pos.le)
      _ = L * ‖x - y‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]

/-- Linearity of `gaussianSmoothGrad` over `Fin K` averages of `L`-smooth components. -/
lemma gaussianSmoothGrad_finAvg (hK : 1 ≤ K) (S : Matrix (Fin d) (Fin d) ℝ) {L : ℝ}
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradf k))
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmoothGrad S (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y) x =
      (K : ℝ)⁻¹ • ∑ k : Fin K, gaussianSmoothGrad S (gradf k) x := by
  have heq : gaussianSmooth S (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y) =
      fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, gaussianSmooth S (f k) y := by
    ext y
    have hintW : ∀ k : Fin K, Integrable
        (fun u : EuclideanSpace ℝ (Fin d) ↦ f k (y + S.toEuclideanLin u))
        (gaussianWeightMeasure d) := fun k ↦
      integrable_gaussianWeight_of_mul_exp_neg_norm_sq
        (integrable_gaussianSmooth_of_hasLipschitzGrad (hf k) S y)
    rw [gaussianSmooth_eq_integral_gaussianWeightMeasure]
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hintW k).const_mul (K : ℝ)⁻¹]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, ← gaussianSmooth_eq_integral_gaussianWeightMeasure]
  have hd_lhs := hasFDerivAt_gaussianSmooth_of_hasLipschitzGrad (hasLipschitzGrad_finAvg hK hf) S x
  have hd_rhs := (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
    hasFDerivAt_gaussianSmooth_of_hasLipschitzGrad (hf k) S x).const_mul (K : ℝ)⁻¹
  rw [heq] at hd_lhs
  have huniq := hd_lhs.unique hd_rhs
  set lhs := gaussianSmoothGrad S (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y) x
  set rhs := (K : ℝ)⁻¹ • ∑ k : Fin K, gaussianSmoothGrad S (gradf k) x
  have hinner : ∀ v : EuclideanSpace ℝ (Fin d), ⟪lhs - rhs, v⟫ = 0 := fun v ↦ by
    have hv := ContinuousLinearMap.ext_iff.1 huniq v
    simp only [smul_apply, sum_apply, smul_eq_mul, innerSL_apply_apply] at hv
    rw [inner_sub_left, hv, real_inner_smul_left, sum_inner, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (hinner (lhs - rhs)))

/-- Linearity of `gaussianSmooth S` over `Fin K` averages under component Gaussian
integrability. -/
theorem gaussianSmooth_finAvg (S : Matrix (Fin d) (Fin d) ℝ)
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} (x : EuclideanSpace ℝ (Fin d))
    (hf_int : ∀ k : Fin K, Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      f k (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume) :
    gaussianSmooth S (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y) x =
      (K : ℝ)⁻¹ * ∑ k : Fin K, gaussianSmooth S (f k) x := by
  have hintW : ∀ k : Fin K,
      Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ f k (x + S.toEuclideanLin u))
        (gaussianWeightMeasure d) := fun k ↦
    integrable_gaussianWeight_of_mul_exp_neg_norm_sq (hf_int k)
  rw [gaussianSmooth_eq_integral_gaussianWeightMeasure]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun k _ ↦ (hintW k).const_mul (K : ℝ)⁻¹]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, ← gaussianSmooth_eq_integral_gaussianWeightMeasure]

/-- Linearity of `gaussianSmooth S` over `Fin K` averages when each `f_k` is measurable and
uniformly bounded below and the average is Gaussian-integrable. -/
theorem gaussianSmooth_finAvg_of_bddBelow (hK : 1 ≤ K) (S : Matrix (Fin d) (Fin d) ℝ)
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    (hf_meas : ∀ k : Fin K, Measurable (f k))
    (hf_bdd : ∀ k : Fin K, ∀ y, c ≤ f k y)
    (x : EuclideanSpace ℝ (Fin d))
    (havg_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      ((K : ℝ)⁻¹ * ∑ k : Fin K, f k (x + S.toEuclideanLin u)) * Real.exp (-‖u‖ ^ 2)) volume) :
    gaussianSmooth S (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y) x =
      (K : ℝ)⁻¹ * ∑ k : Fin K, gaussianSmooth S (f k) x := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hexp_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖u‖ ^ 2)) volume := by
    simpa using integrable_mul_exp_neg_norm_sq_of_gaussianWeight
      (integrable_const (1 : ℝ) (μ := gaussianWeightMeasure d))
  have hint_k : ∀ k : Fin K, Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      f k (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume := fun k ↦ by
    have hc : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ c * Real.exp (-‖u‖ ^ 2)) volume :=
      hexp_int.const_mul c
    have habs_c : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        |c| * Real.exp (-‖u‖ ^ 2)) volume := hexp_int.const_mul |c|
    have hbd_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        (K : ℝ) * (((K : ℝ)⁻¹ * ∑ j : Fin K, (f j (x + S.toEuclideanLin u) - c)) *
          Real.exp (-‖u‖ ^ 2)) + |c| * Real.exp (-‖u‖ ^ 2)) volume := by
      have hsub : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
          ((K : ℝ)⁻¹ * ∑ j : Fin K, (f j (x + S.toEuclideanLin u) - c)) *
            Real.exp (-‖u‖ ^ 2)) volume := by
        have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦
            ((K : ℝ)⁻¹ * ∑ j : Fin K, (f j (x + S.toEuclideanLin u) - c)) *
              Real.exp (-‖u‖ ^ 2)) =
            fun u ↦ ((K : ℝ)⁻¹ * ∑ j : Fin K, f j (x + S.toEuclideanLin u)) *
              Real.exp (-‖u‖ ^ 2) - c * Real.exp (-‖u‖ ^ 2) := by
          ext u
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          field_simp [hK_pos.ne']
        rw [heq]
        exact havg_int.sub hc
      exact (hsub.const_mul K).add habs_c
    have hmeas_k : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦
        f k (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) volume :=
      (((hf_meas k).comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    refine hbd_int.mono' hmeas_k (.of_forall fun u ↦ ?_)
    have henn : 0 ≤ Real.exp (-‖u‖ ^ 2) := (Real.exp_pos _).le
    have hk_le : f k (x + S.toEuclideanLin u) - c ≤
        ∑ j : Fin K, (f j (x + S.toEuclideanLin u) - c) :=
      Finset.single_le_sum (f := fun j : Fin K ↦ f j (x + S.toEuclideanLin u) - c)
        (fun j _ ↦ sub_nonneg.2 (hf_bdd j _)) (Finset.mem_univ k)
    have hcsum_eq : (K : ℝ) * (((K : ℝ)⁻¹ * ∑ j : Fin K, (f j (x + S.toEuclideanLin u) - c)) *
        Real.exp (-‖u‖ ^ 2)) =
        (∑ j : Fin K, (f j (x + S.toEuclideanLin u) - c)) * Real.exp (-‖u‖ ^ 2) := by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul]
    have hcsum_nn : 0 ≤ (K : ℝ) * (((K : ℝ)⁻¹ * ∑ j : Fin K, (f j (x + S.toEuclideanLin u) - c)) *
        Real.exp (-‖u‖ ^ 2)) := by
      rw [hcsum_eq]
      exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ sub_nonneg.2 (hf_bdd j _)) henn
    have hlower : -((K : ℝ) * (((K : ℝ)⁻¹ * ∑ j : Fin K, (f j (x + S.toEuclideanLin u) - c)) *
          Real.exp (-‖u‖ ^ 2)) + |c| * Real.exp (-‖u‖ ^ 2)) ≤
        f k (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2) := by
      have h1 : (-|c|) * Real.exp (-‖u‖ ^ 2) ≤ c * Real.exp (-‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (neg_abs_le c) henn
      have h2 : c * Real.exp (-‖u‖ ^ 2) ≤ f k (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hf_bdd k _) henn
      linarith
    have hupper : f k (x + S.toEuclideanLin u) * Real.exp (-‖u‖ ^ 2) ≤
        (K : ℝ) * (((K : ℝ)⁻¹ * ∑ j : Fin K, (f j (x + S.toEuclideanLin u) - c)) *
          Real.exp (-‖u‖ ^ 2)) + |c| * Real.exp (-‖u‖ ^ 2) := by
      rw [hcsum_eq]
      have h1 : (f k (x + S.toEuclideanLin u) - c) * Real.exp (-‖u‖ ^ 2) ≤
          (∑ j : Fin K, (f j (x + S.toEuclideanLin u) - c)) * Real.exp (-‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hk_le henn
      have h2 : c * Real.exp (-‖u‖ ^ 2) ≤ |c| * Real.exp (-‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self c) henn
      linarith
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hlower, hupper⟩
  exact gaussianSmooth_finAvg S x hint_k

/-- Linearity of `gaussianSmooth S` over `Fin K` averages of `L`-smooth components. -/
theorem gaussianSmooth_finAvg_of_hasLipschitzGrad (S : Matrix (Fin d) (Fin d) ℝ)
    {L : ℝ} {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradf k))
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmooth S (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y) x =
      (K : ℝ)⁻¹ * ∑ k : Fin K, gaussianSmooth S (f k) x :=
  gaussianSmooth_finAvg S x fun k ↦ integrable_gaussianSmooth_of_hasLipschitzGrad (hf k) S x

/-- Linearity of `gaussianSmooth S` over `Fin K` averages of differentiable components with
uniformly bounded gradients. -/
theorem gaussianSmooth_finAvg_of_bounded_grad (S : Matrix (Fin d) (Fin d) ℝ)
    {M : ℝ} {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, ∀ y, HasGradientAt (f k) (gradf k y) y)
    (hM : ∀ k y, ‖gradf k y‖ ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmooth S (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y) x =
      (K : ℝ)⁻¹ * ∑ k : Fin K, gaussianSmooth S (f k) x :=
  gaussianSmooth_finAvg S x fun k ↦ integrable_gaussianSmooth_of_bounded_grad (hf k) (hM k) S x

/-- Linearity of `gaussianSmoothGrad S` over `Fin K` averages of bounded measurable gradient
fields (requiring only `HasGradientAt`, without componentwise `L`-smoothness). -/
theorem gaussianSmoothGrad_finAvg_of_bounded_grad (S : Matrix (Fin d) (Fin d) ℝ)
    {M : ℝ} {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, ∀ y, HasGradientAt (f k) (gradf k y) y)
    (hM : ∀ k y, ‖gradf k y‖ ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmoothGrad S (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y) x =
      (K : ℝ)⁻¹ • ∑ k : Fin K, gaussianSmoothGrad S (gradf k) x := by
  have hexp_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖u‖ ^ 2)) volume := by
    simpa using integrable_mul_exp_neg_norm_sq_of_gaussianWeight
      (integrable_const (1 : ℝ) (μ := gaussianWeightMeasure d))
  have hint : ∀ k : Fin K, Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-‖u‖ ^ 2) • gradf k (x + S.toEuclideanLin u)) volume := fun k ↦ by
    have hmeas := measurable_of_hasGradientAt (hf k)
    refine (hexp_int.const_mul M).mono'
      (((continuous_exp.comp (by fun_prop)).measurable).smul
        (hmeas.comp (by fun_prop))).aestronglyMeasurable (.of_forall fun u ↦ ?_)
    have hle : ‖gradf k (x + S.toEuclideanLin u)‖ * Real.exp (-‖u‖ ^ 2) ≤
        M * Real.exp (-‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (hM k _) (Real.exp_pos _).le
    rwa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  rw [gaussianSmoothGrad_def]
  have hcongr : (fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-‖u‖ ^ 2) • ((K : ℝ)⁻¹ • ∑ k : Fin K, gradf k (x + S.toEuclideanLin u))) =
      fun u ↦ (K : ℝ)⁻¹ • ∑ k : Fin K,
        Real.exp (-‖u‖ ^ 2) • gradf k (x + S.toEuclideanLin u) := by
    ext u
    rw [smul_comm, Finset.smul_sum, Finset.smul_sum]
  rw [hcongr, integral_smul, integral_finsetSum Finset.univ fun k _ ↦ hint k,
    smul_comm, Finset.smul_sum]
  refine congrArg ((K : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← gaussianSmoothGrad_def]

/-- Prefix representation of `agssgdIter S f eta x0 ω t`. -/
lemma agssgdIter_prefix (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (eta : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∃ g : (Fin t → Fin K) → EuclideanSpace ℝ (Fin d), ∀ ω : ℕ → Fin K,
      agssgdIter S f eta x0 ω t = g (fun i : Fin t ↦ ω i.1) := by
  let step : ℕ → EuclideanSpace ℝ (Fin d) → Fin K → EuclideanSpace ℝ (Fin d) :=
    fun k x j ↦ x - eta k • gradient (gaussianSmooth (S k) (f j)) x
  have hrec : ∀ n ω, agssgdIter S f eta x0 ω n =
      Nat.rec x0 (fun k prev ↦ step k prev (ω k)) n := by
    intro n ω
    induction n with
    | zero => rfl
    | succ n ih => simp [agssgdIter_succ, step, ih]
  obtain ⟨g, hg⟩ := exists_prefix_fun_of_rec x0 step t
  exact ⟨g, fun ω ↦ (hrec t ω).trans (hg ω)⟩

private lemma norm_gaussianSmoothGrad_sq_le_weighted_integral {M : ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg_meas : Measurable gradf) (hM : ∀ y, ‖gradf y‖ ≤ M)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gaussianSmoothGrad S gradf x‖ ^ 2 ≤
      ∫ u : EuclideanSpace ℝ (Fin d),
        ‖gradf (x + S.toEuclideanLin u)‖ ^ 2 ∂(gaussianWeightMeasure d) := by
  let μ := gaussianWeightMeasure d
  have hmeas : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ gradf (x + S.toEuclideanLin u)) :=
    hg_meas.comp (by fun_prop)
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ gradf (x + S.toEuclideanLin u)) μ :=
    (integrable_const M).mono' hmeas.aestronglyMeasurable
      (.of_forall fun u ↦ hM (x + S.toEuclideanLin u))
  have hint_norm : Integrable
      (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖gradf (x + S.toEuclideanLin u)‖) μ :=
    hint.norm
  have hint_sq : Integrable
      (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖gradf (x + S.toEuclideanLin u)‖ ^ 2) μ := by
    refine (integrable_const (M ^ 2)).mono' (hmeas.norm.pow_const 2).aestronglyMeasurable
      (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM (x + S.toEuclideanLin u)) 2
  have heq : gaussianSmoothGrad S gradf x =
      ∫ u : EuclideanSpace ℝ (Fin d), gradf (x + S.toEuclideanLin u) ∂μ := by
    rw [gaussianSmoothGrad_def, integral_gaussianWeightMeasure]
  have h1 : ‖gaussianSmoothGrad S gradf x‖ ≤
      ∫ u : EuclideanSpace ℝ (Fin d), ‖gradf (x + S.toEuclideanLin u)‖ ∂μ := by
    rw [heq]
    exact norm_integral_le_integral_norm _
  have hsq1 : ‖gaussianSmoothGrad S gradf x‖ ^ 2 ≤
      (∫ u : EuclideanSpace ℝ (Fin d), ‖gradf (x + S.toEuclideanLin u)‖ ∂μ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  set m : ℝ := ∫ u : EuclideanSpace ℝ (Fin d), ‖gradf (x + S.toEuclideanLin u)‖ ∂μ
  have hvar_nn : 0 ≤ ∫ u : EuclideanSpace ℝ (Fin d),
      (‖gradf (x + S.toEuclideanLin u)‖ ^ 2 -
        2 * m * ‖gradf (x + S.toEuclideanLin u)‖ + m ^ 2) ∂μ := by
    refine integral_nonneg_of_ae (.of_forall fun u ↦ ?_)
    simp only [Pi.zero_apply]
    nlinarith [sq_nonneg (‖gradf (x + S.toEuclideanLin u)‖ - m)]
  have hint_var : (∫ u : EuclideanSpace ℝ (Fin d),
        (‖gradf (x + S.toEuclideanLin u)‖ ^ 2 -
          2 * m * ‖gradf (x + S.toEuclideanLin u)‖ + m ^ 2) ∂μ) =
      (∫ u : EuclideanSpace ℝ (Fin d), ‖gradf (x + S.toEuclideanLin u)‖ ^ 2 ∂μ) - m ^ 2 := by
    rw [integral_add (f := fun u ↦ ‖gradf (x + S.toEuclideanLin u)‖ ^ 2 -
          2 * m * ‖gradf (x + S.toEuclideanLin u)‖)
        (g := fun _ ↦ m ^ 2) (hint_sq.sub (hint_norm.const_mul (2 * m))) (integrable_const _),
      integral_sub (f := fun u ↦ ‖gradf (x + S.toEuclideanLin u)‖ ^ 2)
        (g := fun u ↦ 2 * m * ‖gradf (x + S.toEuclideanLin u)‖) hint_sq
        (hint_norm.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change (∫ u, ‖gradf (x + S.toEuclideanLin u)‖ ^ 2 ∂μ) - 2 * m * m + m ^ 2 =
      (∫ u, ‖gradf (x + S.toEuclideanLin u)‖ ^ 2 ∂μ) - m ^ 2
    ring
  linarith

private lemma agssgd_step_pointwise_avg (hK : 1 ≤ K) {L lam : ℝ}
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, ∀ x, HasGradientAt (f k) (gradf k x) x)
    (hfBar : TauCeti.HasLipschitzGrad L
      (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y)
      (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y))
    (hgrad_bd : ∀ x, (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradf k x‖ ^ 2 ≤ lam ^ 2)
    (S : Matrix (Fin d) (Fin d) ℝ)
    (eta : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
    let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
    (K : ℝ)⁻¹ * ∑ k : Fin K,
        gaussianSmooth S fBar (x - eta • gradient (gaussianSmooth S (f k)) x) ≤
      gaussianSmooth S fBar x - eta * ‖gaussianSmoothGrad S gradfBar x‖ ^ 2 +
        (L * lam ^ 2 / 2) * eta ^ 2 := by
  intro fBar gradfBar
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  let M : ℝ := Real.sqrt (K : ℝ) * |lam|
  have hM_bound : ∀ k y, ‖gradf k y‖ ≤ M := fun k y ↦ by
    have hsingle : ‖gradf k y‖ ^ 2 ≤ ∑ j : Fin K, ‖gradf j y‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin K ↦ ‖gradf j y‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have hmul : ‖gradf k y‖ ^ 2 ≤ (K : ℝ) * lam ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (hgrad_bd y) hK_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at h1
      exact hsingle.trans h1
    have hsq_M : ‖gradf k y‖ ^ 2 ≤ M ^ 2 := by
      dsimp only [M]
      rw [mul_pow, Real.sq_sqrt hK_pos.le, sq_abs]
      exact hmul
    exact (abs_le_of_sq_le_sq' hsq_M (by positivity)).2
  have hSBar := gaussianSmooth_hasLipschitzGrad hfBar S
  have havg_grad : (K : ℝ)⁻¹ • ∑ k : Fin K, gaussianSmoothGrad S (gradf k) x =
      gaussianSmoothGrad S gradfBar x :=
    (gaussianSmoothGrad_finAvg_of_bounded_grad S hf hM_bound x).symm
  have hpt : ∀ k : Fin K,
      gaussianSmooth S fBar (x - eta • gradient (gaussianSmooth S (f k)) x) ≤
        gaussianSmooth S fBar x -
          eta * ⟪gaussianSmoothGrad S gradfBar x, gaussianSmoothGrad S (gradf k) x⟫ +
          (L * eta ^ 2 / 2) * ‖gaussianSmoothGrad S (gradf k) x‖ ^ 2 := fun k ↦ by
    have hk_grad : gradient (gaussianSmooth S (f k)) x = gaussianSmoothGrad S (gradf k) x :=
      gradient_gaussianSmooth_of_bounded_grad (hf k) (hM_bound k) S x
    have hdesc := hSBar.apply_le_add_inner_add_div_norm_sq x
      (x - eta • gradient (gaussianSmooth S (f k)) x)
    have hsub : (x - eta • gradient (gaussianSmooth S (f k)) x) - x =
        (-eta) • gaussianSmoothGrad S (gradf k) x := by
      rw [hk_grad, neg_smul]; abel
    rw [hsub, real_inner_smul_right, norm_smul, norm_neg, Real.norm_eq_abs,
      mul_pow, sq_abs] at hdesc
    linarith
  have havg_le : (K : ℝ)⁻¹ * ∑ k : Fin K,
      gaussianSmooth S fBar (x - eta • gradient (gaussianSmooth S (f k)) x) ≤
      (K : ℝ)⁻¹ * ∑ k : Fin K, (gaussianSmooth S fBar x -
        eta * ⟪gaussianSmoothGrad S gradfBar x, gaussianSmoothGrad S (gradf k) x⟫ +
        (L * eta ^ 2 / 2) * ‖gaussianSmoothGrad S (gradf k) x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpt k) (inv_nonneg.2 hK_pos.le)
  have hsecond : (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gaussianSmoothGrad S (gradf k) x‖ ^ 2 ≤ lam ^ 2 := by
    let μ := gaussianWeightMeasure d
    have hmeas : ∀ k : Fin K,
        Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ gradf k (x + S.toEuclideanLin u)) :=
      fun k ↦ (measurable_of_hasGradientAt (hf k)).comp (by fun_prop)
    have hint_sq : ∀ k : Fin K, Integrable
        (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖gradf k (x + S.toEuclideanLin u)‖ ^ 2) μ := fun k ↦ by
      refine (integrable_const (M ^ 2)).mono'
        ((hmeas k).norm.pow_const 2).aestronglyMeasurable (.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM_bound k (x + S.toEuclideanLin u)) 2
    have h1 : ∑ k : Fin K, ‖gaussianSmoothGrad S (gradf k) x‖ ^ 2 ≤
        ∑ k : Fin K, ∫ u : EuclideanSpace ℝ (Fin d), ‖gradf k (x + S.toEuclideanLin u)‖ ^ 2 ∂μ :=
      Finset.sum_le_sum fun k _ ↦
        norm_gaussianSmoothGrad_sq_le_weighted_integral
          (measurable_of_hasGradientAt (hf k)) (hM_bound k) S x
    have h2 : (K : ℝ)⁻¹ * ∑ k : Fin K,
          ∫ u : EuclideanSpace ℝ (Fin d), ‖gradf k (x + S.toEuclideanLin u)‖ ^ 2 ∂μ =
        ∫ u : EuclideanSpace ℝ (Fin d),
          ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradf k (x + S.toEuclideanLin u)‖ ^ 2) ∂μ := by
      rw [← integral_finsetSum Finset.univ (fun k _ ↦ hint_sq k), ← integral_const_mul]
    have hint_avg : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradf k (x + S.toEuclideanLin u)‖ ^ 2) μ :=
      (integrable_finsetSum Finset.univ fun k _ ↦ hint_sq k).const_mul (K : ℝ)⁻¹
    have h3 : (∫ u : EuclideanSpace ℝ (Fin d),
        ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradf k (x + S.toEuclideanLin u)‖ ^ 2) ∂μ) ≤ lam ^ 2 := by
      have hmono := integral_mono hint_avg (integrable_const (lam ^ 2)) fun u ↦
        hgrad_bd (x + S.toEuclideanLin u)
      rwa [integral_const, probReal_univ, one_smul] at hmono
    have hmul1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hK_pos.le)
    exact hmul1.trans (h2 ▸ h3)
  have hsum_simp : (K : ℝ)⁻¹ * ∑ k : Fin K,
      (gaussianSmooth S fBar x -
        eta * ⟪gaussianSmoothGrad S gradfBar x, gaussianSmoothGrad S (gradf k) x⟫ +
        (L * eta ^ 2 / 2) * ‖gaussianSmoothGrad S (gradf k) x‖ ^ 2) =
      gaussianSmooth S fBar x - eta * ‖gaussianSmoothGrad S gradfBar x‖ ^ 2 +
        (L * eta ^ 2 / 2) * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖gaussianSmoothGrad S (gradf k) x‖ ^ 2) := by
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hinner : ∑ k : Fin K, ⟪gaussianSmoothGrad S gradfBar x, gaussianSmoothGrad S (gradf k) x⟫ =
        (K : ℝ) * ‖gaussianSmoothGrad S gradfBar x‖ ^ 2 := by
      rw [← inner_sum, ← real_inner_self_eq_norm_sq, ← havg_grad, real_inner_smul_right]
      field_simp [hK_pos.ne']
    rw [hinner]
    field_simp [hK_pos.ne']
  have hmul_second := mul_le_mul_of_nonneg_left hsecond
    (div_nonneg (mul_nonneg hfBar.nonneg (sq_nonneg eta)) zero_le_two)
  linarith

/-- Expected one-step smooth descent for AGS-SGD on `unifSampleMeasure K hK`. -/
private lemma agssgd_expected_step_descent (hK : 1 ≤ K) {L lam : ℝ}
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, ∀ x, HasGradientAt (f k) (gradf k x) x)
    (hfBar : TauCeti.HasLipschitzGrad L
      (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y)
      (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y))
    (hgrad_bd : ∀ x, (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradf k x‖ ^ 2 ≤ lam ^ 2)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (eta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let P := unifSampleMeasure K hK
    let x := agssgdIter S f eta x0
    let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
    let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
    ∫ ω, gaussianSmooth (S t) fBar (x ω (t + 1)) ∂P ≤
      ∫ ω, gaussianSmooth (S t) fBar (x ω t) ∂P -
        eta t * ∫ ω, ‖gaussianSmoothGrad (S t) gradfBar (x ω t)‖ ^ 2 ∂P +
        eta t ^ 2 * (L * lam ^ 2 +
          (L ^ 3 * ((3 + (d : ℝ)) ^ 3) / 8) * ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2) := by
  intro P x fBar gradfBar
  obtain ⟨g, hg⟩ := agssgdIter_prefix S f eta x0 t
  let stepPoint : EuclideanSpace ℝ (Fin d) → Fin K → EuclideanSpace ℝ (Fin d) :=
    fun y k ↦ y - eta t • gradient (gaussianSmooth (S t) (f k)) y
  have hfact : ∫ ω, gaussianSmooth (S t) fBar (x ω (t + 1)) ∂P =
      ∫ ω, ((K : ℝ)⁻¹ * ∑ k : Fin K,
        gaussianSmooth (S t) fBar (stepPoint (x ω t) k)) ∂P := by
    refine integral_unifSampleMeasure_prefix_eval hK t
      (Z := fun ω k ↦ stepPoint (x ω t) k) (F := fun ω ↦ stepPoint (x ω t) (ω t))
      (fun ω k ↦ ?_) ?_ (gaussianSmooth (S t) fBar)
    · simp only [stepPoint, Function.update_self]
      have hx_upd : x (Function.update ω t k) t = x ω t := by
        dsimp only [x]
        rw [hg (Function.update ω t k), hg ω]
        congr 1; ext i; simp [Function.update_of_ne i.isLt.ne]
      rw [hx_upd]
    · refine ⟨fun p ↦ stepPoint (g (fun i : Fin t ↦ p ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
        (p ⟨t, Nat.lt_succ_self t⟩), fun ω ↦ ?_⟩
      dsimp only [stepPoint, x]
      rw [hg ω]
  have hint_fn : ∀ (ψ : EuclideanSpace ℝ (Fin d) → ℝ),
      Integrable (fun ω ↦ ψ (x ω t)) P := fun ψ ↦
    integrable_of_prefix_fun hK t _ ⟨fun p ↦ ψ (g p), fun ω ↦ congrArg ψ (hg ω)⟩
  let err : ℝ := eta t ^ 2 * (L * lam ^ 2 +
    (L ^ 3 * ((3 + (d : ℝ)) ^ 3) / 8) * ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2)
  have herr_ge : (L * lam ^ 2 / 2) * eta t ^ 2 ≤ err := by
    dsimp only [err]
    have hL_nn : 0 ≤ L := hfBar.nonneg
    have hnn : 0 ≤ L * lam ^ 2 * eta t ^ 2 := by positivity
    have h2 : 0 ≤ eta t ^ 2 *
        ((L ^ 3 * ((3 + (d : ℝ)) ^ 3) / 8) * ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2) := by
      positivity
    linarith [show (L * lam ^ 2 / 2) * eta t ^ 2 = (1 / 2 : ℝ) * (L * lam ^ 2 * eta t ^ 2)
      by ring]
  have hsub_int : Integrable (fun ω ↦ gaussianSmooth (S t) fBar (x ω t) -
      eta t * ‖gaussianSmoothGrad (S t) gradfBar (x ω t)‖ ^ 2) P :=
    (hint_fn (gaussianSmooth (S t) fBar)).sub
      ((hint_fn (fun y ↦ ‖gaussianSmoothGrad (S t) gradfBar y‖ ^ 2)).const_mul (eta t))
  have h2 : Integrable (fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
      gaussianSmooth (S t) fBar (stepPoint (x ω t) k)) P :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      hint_fn (fun y ↦ gaussianSmooth (S t) fBar (stepPoint y k))).const_mul (K : ℝ)⁻¹
  have hmono := integral_mono h2 (hsub_int.add (integrable_const err)) fun ω ↦
    (agssgd_step_pointwise_avg hK hf hfBar hgrad_bd (S t) (eta t) (x ω t)).trans
      (add_le_add_right herr_ge _)
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add hsub_int (integrable_const err),
    integral_sub (hint_fn (gaussianSmooth (S t) fBar))
      ((hint_fn (fun y ↦ ‖gaussianSmoothGrad (S t) gradfBar y‖ ^ 2)).const_mul (eta t)),
    integral_const_mul (eta t), integral_const, probReal_univ, one_smul] at hmono
  exact hfact.le.trans hmono

/-- Step-weighted expected squared smoothed gradient bound for AGS-SGD:
for any horizon `T : ℕ` with differentiable components `f_k` and `L`-smooth average `f`,
`∑ t ∈ Finset.range T, eta t * 𝔼[‖∇ f_{S t}(x_t)‖ ^ 2] ≤
(f x0 - fStar) + L * lam ^ 2 * ∑ t ∈ Finset.range T, eta t ^ 2 +
(L ^ 3 * (3 + d) ^ 3 / 8) * ∑ t ∈ Finset.range T, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 * eta t ^ 2 +
∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t)`. -/
theorem agssgd_weighted_sum_grad_sq_le (hK : 1 ≤ K) {L lam : ℝ}
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, ∀ x, HasGradientAt (f k) (gradf k x) x)
    (hfBar : TauCeti.HasLipschitzGrad L
      (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y)
      (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y))
    {fStar : ℝ} (hfStar : ∀ x, fStar ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, f k x)
    (hgrad_bd : ∀ x, (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradf k x‖ ^ 2 ≤ lam ^ 2)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (eta : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    {B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hB : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
      ∀ s t x, |gaussianSmooth (S0 s) fBar x - gaussianSmooth (S0 t) fBar x| ≤
        B (S0 s) (S0 t))
    (T : ℕ) :
    let P := unifSampleMeasure K hK; let x := agssgdIter S f eta x0
    let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
    let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
    let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
    ∑ t ∈ Finset.range T, eta t * ∫ ω, ‖gaussianSmoothGrad (S t) gradfBar (x ω t)‖ ^ 2 ∂P ≤
      (fBar x0 - fStar) +
        L * lam ^ 2 * ∑ t ∈ Finset.range T, eta t ^ 2 +
        (L ^ 3 * ((3 + (d : ℝ)) ^ 3) / 8) *
          ∑ t ∈ Finset.range T, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 * eta t ^ 2 +
        ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t) := by
  intro P x S0 fBar gradfBar
  have hint_S0 : ∀ s n, Integrable (fun ω ↦ gaussianSmooth (S0 s) fBar (x ω n)) P := fun s n ↦ by
    obtain ⟨g, hg⟩ := agssgdIter_prefix S f eta x0 n
    exact integrable_of_prefix_fun hK n _ ⟨fun p ↦ gaussianSmooth (S0 s) fBar (g p),
      fun ω ↦ congrArg (gaussianSmooth (S0 s) fBar) (hg ω)⟩
  have hstep : ∀ t : ℕ,
      eta t * ∫ ω, ‖gaussianSmoothGrad (S t) gradfBar (x ω t)‖ ^ 2 ∂P ≤
        (∫ ω, gaussianSmooth (S0 t) fBar (x ω t) ∂P -
          ∫ ω, gaussianSmooth (S0 (t + 1)) fBar (x ω (t + 1)) ∂P) +
          eta t ^ 2 * (L * lam ^ 2 +
            (L ^ 3 * ((3 + (d : ℝ)) ^ 3) / 8) * ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2) +
          B (S0 (t + 1)) (S0 t) := fun t ↦ by
    have hdesc : ∫ ω, gaussianSmooth (S0 (t + 1)) fBar (x ω (t + 1)) ∂P ≤
        ∫ ω, gaussianSmooth (S0 (t + 1)) fBar (x ω t) ∂P -
          eta t * ∫ ω, ‖gaussianSmoothGrad (S t) gradfBar (x ω t)‖ ^ 2 ∂P +
          eta t ^ 2 * (L * lam ^ 2 +
            (L ^ 3 * ((3 + (d : ℝ)) ^ 3) / 8) * ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2) :=
      agssgd_expected_step_descent hK hf hfBar hgrad_bd S eta x0 t
    have hsw_int : ∫ ω, gaussianSmooth (S0 (t + 1)) fBar (x ω t) ∂P ≤
        ∫ ω, gaussianSmooth (S0 t) fBar (x ω t) ∂P + B (S0 (t + 1)) (S0 t) := by
      have h1 := integral_mono (hint_S0 (t + 1) t)
        ((hint_S0 t t).add (integrable_const (B (S0 (t + 1)) (S0 t)))) fun ω ↦ by
          have habs : |gaussianSmooth (S0 (t + 1)) fBar (x ω t) -
              gaussianSmooth (S0 t) fBar (x ω t)| ≤ B (S0 (t + 1)) (S0 t) :=
            hB (t + 1) t (x ω t)
          change gaussianSmooth (S0 (t + 1)) fBar (x ω t) ≤
            gaussianSmooth (S0 t) fBar (x ω t) + B (S0 (t + 1)) (S0 t)
          linarith [(le_abs_self _).trans habs]
      dsimp only [Pi.add_apply] at h1
      rw [integral_add (hint_S0 t t) (integrable_const (B (S0 (t + 1)) (S0 t))), integral_const,
        probReal_univ, one_smul] at h1
      exact h1
    dsimp only [P, x, fBar, gradfBar] at hdesc hsw_int ⊢
    linarith
  have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
  simp_rw [Finset.sum_add_distrib] at hsum_le
  rw [Finset.sum_range_sub' (fun t ↦ ∫ ω, gaussianSmooth (S0 t) fBar (x ω t) ∂P) T] at hsum_le
  have h0 : ∫ ω, gaussianSmooth (S0 0) fBar (x ω 0) ∂P = fBar x0 := by
    have hfn : (fun ω ↦ gaussianSmooth (S0 0) fBar (x ω 0)) = fun _ ↦ fBar x0 := by
      ext ω; exact gaussianSmooth_zero_matrix fBar x0
    rw [hfn, integral_const, probReal_univ, one_smul]
  have hT_ge : fStar ≤ ∫ ω, gaussianSmooth (S0 T) fBar (x ω T) ∂P := by
    have hpt : ∀ ω, fStar ≤ gaussianSmooth (S0 T) fBar (x ω T) := fun ω ↦ by
      rw [← gaussianSmooth_const (S0 T) fStar (x ω T),
        gaussianSmooth_eq_integral_gaussianWeightMeasure,
        gaussianSmooth_eq_integral_gaussianWeightMeasure]
      exact integral_mono (integrable_const fStar)
        (integrable_gaussianWeight_of_mul_exp_neg_norm_sq
          (integrable_gaussianSmooth_of_hasLipschitzGrad hfBar (S0 T) (x ω T)))
        fun u ↦ hfStar _
    have h1 := integral_mono (integrable_const fStar) (hint_S0 T T) hpt
    rwa [integral_const, probReal_univ, one_smul] at h1
  rw [h0] at hsum_le
  have halg : ∑ t ∈ Finset.range T, eta t ^ 2 * (L * lam ^ 2 +
        (L ^ 3 * ((3 + (d : ℝ)) ^ 3) / 8) * ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2) =
      L * lam ^ 2 * ∑ t ∈ Finset.range T, eta t ^ 2 +
        (L ^ 3 * ((3 + (d : ℝ)) ^ 3) / 8) *
          ∑ t ∈ Finset.range T, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 * eta t ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun t _ ↦ by ring
  linarith

/-- Non-convex finite-horizon convergence rate of AGS-SGD: for a finite-sum `L`-smooth objective
`f = K⁻¹ ∑_{k=1}^K f_k` with differentiable components bounded below by `fStar` and
`K⁻¹ ∑_{k=1}^K ‖∇ f_k(x)‖^2 ≤ lam ^ 2`, nonnegative step sizes `eta t` with
`0 < ∑ t ∈ Finset.range T, eta t`, and smoothing matrices `S t`, there exists `nu < T` such that
`𝔼[‖∇ f_{S nu}(x_nu)‖^2]` satisfies the stated upper bound. -/
theorem agssgd_convergence (hK : 1 ≤ K) {L lam : ℝ}
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, ∀ x, HasGradientAt (f k) (gradf k x) x)
    (hfBar : TauCeti.HasLipschitzGrad L
      (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y)
      (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y))
    {fStar : ℝ} (hfStar : ∀ x, fStar ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, f k x)
    (hgrad_bd : ∀ x, (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradf k x‖ ^ 2 ≤ lam ^ 2)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (eta : ℕ → ℝ) (heta_nn : ∀ t, 0 ≤ eta t)
    (x0 : EuclideanSpace ℝ (Fin d))
    {B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hB : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
      ∀ s t x, |gaussianSmooth (S0 s) fBar x - gaussianSmooth (S0 t) fBar x| ≤
        B (S0 s) (S0 t))
    {T : ℕ} (hT : 0 < T) (heta_sum : 0 < ∑ t ∈ Finset.range T, eta t) :
    let P := unifSampleMeasure K hK; let x := agssgdIter S f eta x0
    let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
    let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
    let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
    ∃ nu < T,
      ∫ ω, ‖gaussianSmoothGrad (S nu) gradfBar (x ω nu)‖ ^ 2 ∂P ≤
        ((fBar x0 - fStar) +
          L * lam ^ 2 * ∑ t ∈ Finset.range T, eta t ^ 2 +
          (L ^ 3 * ((3 + (d : ℝ)) ^ 3) / 8) *
            ∑ t ∈ Finset.range T, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 * eta t ^ 2 +
          ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t)) / ∑ t ∈ Finset.range T, eta t := by
  intro P x S0 fBar gradfBar
  let phi : ℕ → ℝ := fun t ↦ ∫ ω, ‖gaussianSmoothGrad (S t) gradfBar (x ω t)‖ ^ 2 ∂P
  obtain ⟨nu, hnu_mem, hnu_min⟩ :=
    Finset.exists_min_image (Finset.range T) phi ⟨0, Finset.mem_range.2 hT⟩
  have hmul : (∑ t ∈ Finset.range T, eta t) * phi nu ≤ ∑ t ∈ Finset.range T, eta t * phi t := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hnu_min t ht) (heta_nn t)
  have hdiv := div_le_div_of_nonneg_right
    (hmul.trans (agssgd_weighted_sum_grad_sq_le hK hf hfBar hfStar hgrad_bd S eta x0 hB T))
    heta_sum.le
  rw [mul_div_cancel_left₀ _ heta_sum.ne'] at hdiv
  exact ⟨nu, Finset.mem_range.1 hnu_mem, hdiv⟩

/-- Specialization of `agssgd_convergence` when every component `f_k` is individually `L`-smooth. -/
theorem agssgd_convergence_of_finAvg_smooth (hK : 1 ≤ K) {L lam : ℝ}
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradf k))
    {fStar : ℝ} (hfStar : ∀ x, fStar ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, f k x)
    (hgrad_bd : ∀ x, (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradf k x‖ ^ 2 ≤ lam ^ 2)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (eta : ℕ → ℝ) (heta_nn : ∀ t, 0 ≤ eta t)
    (x0 : EuclideanSpace ℝ (Fin d))
    {B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hB : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
      ∀ s t x, |gaussianSmooth (S0 s) fBar x - gaussianSmooth (S0 t) fBar x| ≤
        B (S0 s) (S0 t))
    {T : ℕ} (hT : 0 < T) (heta_sum : 0 < ∑ t ∈ Finset.range T, eta t) :
    let P := unifSampleMeasure K hK; let x := agssgdIter S f eta x0
    let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
    let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
    let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
    ∃ nu < T,
      ∫ ω, ‖gaussianSmoothGrad (S nu) gradfBar (x ω nu)‖ ^ 2 ∂P ≤
        ((fBar x0 - fStar) +
          L * lam ^ 2 * ∑ t ∈ Finset.range T, eta t ^ 2 +
          (L ^ 3 * ((3 + (d : ℝ)) ^ 3) / 8) *
            ∑ t ∈ Finset.range T, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 * eta t ^ 2 +
          ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t)) / ∑ t ∈ Finset.range T, eta t :=
  agssgd_convergence hK
    (fun k x ↦ hasGradientAt_iff_hasFDerivAt.2 (((hf k).hasFDerivAt x).congr_fderiv
      (by ext v; simp)))
    (hasLipschitzGrad_finAvg hK hf) hfStar hgrad_bd S eta heta_nn x0 hB hT heta_sum

private lemma abs_huberDeriv_one_le (t : ℝ) : |Optimization.huberDeriv 1 t| ≤ 1 := by
  rw [Optimization.huberDeriv_def]
  exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma abs_huberDeriv_one_sub_le (s t : ℝ) :
    |Optimization.huberDeriv 1 s - Optimization.huberDeriv 1 t| ≤ |s - t| := by
  simpa [Real.norm_eq_abs, one_mul] using
    (TauCeti.hasLipschitzGrad_iff.1 (Optimization.hasLipschitzGrad_huber zero_le_one)).2.2 s t

lemma huber2D_hasLipschitzGrad {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha2 : a ≤ 2) (hb2 : b ≤ 2) :
    TauCeti.HasLipschitzGrad 2
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        a * Optimization.huber 1 (x 0) + b * Optimization.huber 1 (x 1))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2
          ![a * Optimization.huberDeriv 1 (x 0), b * Optimization.huberDeriv 1 (x 1)]) := by
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd0 := ((Optimization.hasDerivAt_huber zero_le_one (x 0)).comp_hasFDerivAt x
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x))).const_mul a
    have hd1 := ((Optimization.hasDerivAt_huber zero_le_one (x 1)).comp_hasFDerivAt x
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x))).const_mul b
    refine (hd0.add hd1).congr_fderiv ?_
    ext v
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    ring
  · have hsq : ‖(WithLp.toLp 2 ![a * Optimization.huberDeriv 1 (x 0),
          b * Optimization.huberDeriv 1 (x 1)] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![a * Optimization.huberDeriv 1 (y 0),
          b * Optimization.huberDeriv 1 (y 1)]‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hcoord : ∀ c u v : ℝ, 0 ≤ c → c ≤ 2 →
          (c * (Optimization.huberDeriv 1 u - Optimization.huberDeriv 1 v)) ^ 2 ≤
            4 * (u - v) ^ 2 := by
        intro c u v hc hc2
        have huv : (Optimization.huberDeriv 1 u - Optimization.huberDeriv 1 v) ^ 2 ≤
            (u - v) ^ 2 := by
          have h0 := abs_huberDeriv_one_sub_le u v
          simpa [sq_abs] using sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2
        have hc_sq : c ^ 2 ≤ 4 := by nlinarith
        nlinarith [sq_nonneg (Optimization.huberDeriv 1 u - Optimization.huberDeriv 1 v)]
      linarith [hcoord a (x 0) (y 0) ha ha2, hcoord b (x 1) (y 1) hb hb2]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Intended-domain non-vacuity witness for `agssgd_convergence` on `EuclideanSpace ℝ (Fin 2)` with
`K = 2` asymmetric Huber-type finite-sum components, bounded gradients everywhere (`lam = 3`),
Lipschitz constant `L = 2`, non-scalar diagonal smoothing `S t = diag(1/(t+2), 1/(t+3))`, and step
sizes `eta t = 1/(t+1)`, verifying all hypotheses and invoking `agssgd_convergence`. -/
theorem agssgd_witness :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun k x ↦
      if k = 0 then 2 * Optimization.huber 1 (x 0) + 1 * Optimization.huber 1 (x 1)
      else 1 * Optimization.huber 1 (x 0) + 2 * Optimization.huber 1 (x 1)
    let gradf : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun k x ↦
      if k = 0 then
        WithLp.toLp 2 ![2 * Optimization.huberDeriv 1 (x 0), 1 * Optimization.huberDeriv 1 (x 1)]
      else
        WithLp.toLp 2 ![1 * Optimization.huberDeriv 1 (x 0), 2 * Optimization.huberDeriv 1 (x 1)]
    let S : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
      Matrix.diagonal ![((t : ℝ) + 2)⁻¹, ((t : ℝ) + 3)⁻¹]
    let eta : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1)⁻¹
    let S0 : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
    let B : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun S₁ S₂ ↦ (2 * (2 : ℝ) / 4) * (‖S₁‖ ^ 2 + ‖S₂‖ ^ 2)
    let fBar := fun y ↦ (2 : ℝ)⁻¹ * ∑ k : Fin 2, f k y
    let gradfBar := fun y ↦ (2 : ℝ)⁻¹ • ∑ k : Fin 2, gradf k y
    (∀ k : Fin 2, TauCeti.HasLipschitzGrad 2 (f k) (gradf k)) ∧
      (∀ x, (0 : ℝ) ≤ fBar x) ∧
      (∀ x, (2 : ℝ)⁻¹ * ∑ k : Fin 2, ‖gradf k x‖ ^ 2 ≤ (3 : ℝ) ^ 2) ∧
      (∀ t, (S t).IsSymm ∧ (S t).det ≠ 0) ∧
      (∀ t, 0 ≤ eta t) ∧
      (∃ nu < 5,
        ∫ ω, ‖gaussianSmoothGrad (S nu) gradfBar
            (agssgdIter S f eta (WithLp.toLp 2 ![1, -1]) ω nu)‖ ^ 2
            ∂(unifSampleMeasure 2 (by norm_num)) ≤
          ((fBar (WithLp.toLp 2 ![1, -1]) - 0) +
            2 * (3 : ℝ) ^ 2 * ∑ t ∈ Finset.range 5, eta t ^ 2 +
            ((2 : ℝ) ^ 3 * ((3 + (2 : ℝ)) ^ 3) / 8) *
              ∑ t ∈ Finset.range 5, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 * eta t ^ 2 +
            ∑ t ∈ Finset.range 5, B (S0 (t + 1)) (S0 t)) / ∑ t ∈ Finset.range 5, eta t) := by
  intro f gradf S eta S0 B fBar gradfBar
  have hsmooth : ∀ k : Fin 2, TauCeti.HasLipschitzGrad 2 (f k) (gradf k) := fun k ↦ by
    fin_cases k
    · exact huber2D_hasLipschitzGrad (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact huber2D_hasLipschitzGrad (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf_diff : ∀ k : Fin 2, ∀ x, HasGradientAt (f k) (gradf k x) x := fun k x ↦
    hasGradientAt_iff_hasFDerivAt.2 (((hsmooth k).hasFDerivAt x).congr_fderiv (by ext v; simp))
  have hfBar : TauCeti.HasLipschitzGrad 2 fBar gradfBar :=
    hasLipschitzGrad_finAvg (by norm_num : 1 ≤ 2) hsmooth
  have hmin : ∀ x, (0 : ℝ) ≤ fBar x := fun x ↦ by
    dsimp only [fBar, f]
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    linarith [Optimization.huber_nonneg zero_le_one (x 0),
      Optimization.huber_nonneg zero_le_one (x 1)]
  have hbd : ∀ x, (2 : ℝ)⁻¹ * ∑ k : Fin 2, ‖gradf k x‖ ^ 2 ≤ (3 : ℝ) ^ 2 := fun x ↦ by
    rw [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [gradf, Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h0 : Optimization.huberDeriv 1 (x 0) ^ 2 ≤ 1 := by
      simpa [sq_abs] using sq_le_sq' (abs_le.1 (abs_huberDeriv_one_le (x 0))).1
        (abs_le.1 (abs_huberDeriv_one_le (x 0))).2
    have h1 : Optimization.huberDeriv 1 (x 1) ^ 2 ≤ 1 := by
      simpa [sq_abs] using sq_le_sq' (abs_le.1 (abs_huberDeriv_one_le (x 1))).1
        (abs_le.1 (abs_huberDeriv_one_le (x 1))).2
    nlinarith
  have hS : ∀ t, (S t).IsSymm ∧ (S t).det ≠ 0 := fun t ↦ by
    refine ⟨Matrix.isSymm_diagonal _, ?_⟩
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ne_eq, mul_eq_zero, inv_eq_zero, not_or]
    constructor <;> positivity
  have hB : ∀ s t x, |gaussianSmooth (S0 s) fBar x - gaussianSmooth (S0 t) fBar x| ≤
      B (S0 s) (S0 t) := by
    intro s t x
    have hs := abs_gaussianSmooth_sub_le hfBar (S0 s) x
    have ht := abs_gaussianSmooth_sub_le hfBar (S0 t) x
    have htri := abs_sub_le (gaussianSmooth (S0 s) fBar x) (fBar x)
      (gaussianSmooth (S0 t) fBar x)
    rw [abs_sub_comm (fBar x)] at htri
    dsimp only [B]
    linarith [show ((2 : ℝ) * ((2 : ℕ) : ℝ) / 4) = 2 * 2 / 4 by norm_num]
  have heta_sum : 0 < ∑ t ∈ Finset.range 5, eta t :=
    Finset.sum_pos (fun t _ ↦ by dsimp only [eta]; positivity) ⟨0, Finset.mem_range.2 (by norm_num)⟩
  have hconv := agssgd_convergence (by norm_num : 1 ≤ 2) hf_diff hfBar hmin hbd S eta
    (fun t ↦ by positivity) (WithLp.toLp 2 ![1, -1]) hB (by norm_num : 0 < 5) heta_sum
  exact ⟨hsmooth, hmin, hbd, hS, fun t ↦ by positivity, hconv⟩

private lemma matrix_fin1_opNorm (M : Matrix (Fin 1) (Fin 1) ℝ) : ‖M‖ = |M 0 0| := by
  have hM : M = Matrix.diagonal ![M 0 0] := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  rw [hM, Matrix.l2_opNorm_diagonal, Pi.norm_def]; simp

private lemma huber1D_tenth_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad (1 / 10 : ℝ)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 10 : ℝ) * Optimization.huber 1 (x 0))
      (fun x ↦ WithLp.toLp 2 ![(1 / 10 : ℝ) * Optimization.huberDeriv 1 (x 0)]) := by
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := ((Optimization.hasDerivAt_huber zero_le_one (x 0)).comp_hasFDerivAt x
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := x))).const_mul (1 / 10 : ℝ)
    refine hd.congr_fderiv ?_
    ext v; simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; ring
  · have hsq : ‖(WithLp.toLp 2 ![(1 / 10 : ℝ) * Optimization.huberDeriv 1 (x 0)] :
          EuclideanSpace ℝ (Fin 1)) -
        WithLp.toLp 2 ![(1 / 10 : ℝ) * Optimization.huberDeriv 1 (y 0)]‖ ^ 2 ≤
        ((1 / 10 : ℝ) * ‖x - y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
        Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero]
      have huv : (Optimization.huberDeriv 1 (x 0) - Optimization.huberDeriv 1 (y 0)) ^ 2 ≤
          (x 0 - y 0) ^ 2 := by
        have h0 := abs_huberDeriv_one_sub_le (x 0) (y 0)
        simpa [sq_abs] using sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2
      have hfactor : ((1 / 10 : ℝ) * Optimization.huberDeriv 1 (x 0) -
          (1 / 10 : ℝ) * Optimization.huberDeriv 1 (y 0)) ^ 2 =
          (1 / 100 : ℝ) * (Optimization.huberDeriv 1 (x 0) -
            Optimization.huberDeriv 1 (y 0)) ^ 2 := by ring
      rw [hfactor]
      nlinarith
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Genuine-carrier counterexample showing that the un-squared second-moment assumption
`K⁻¹ ∑_k ‖gradf k x‖^2 ≤ lam` does not support the `L * lam^2` AGS-SGD rate bound when `lam < 1`:
on `d = 1`, `K = 2` with `f k x = (1/10) * Optimization.huber 1 (x 0)` (`L = 1/10`, `fStar = 0`),
`lam = 1/100`, `x0 = e₀`, `S t = diag(1/1000)`, `eta t = 10`, and `T = 1`, all hypotheses under
unsquared `lam` hold yet `𝔼[‖∇ f_{S 0}(x₀)‖^2]` strictly exceeds the upper bound containing
`L * lam ^ 2`. -/
theorem agssgd_paper_unsquared_lam_counterexample :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ x ↦ (1 / 10 : ℝ) * Optimization.huber 1 (x 0)
    let gradf : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ WithLp.toLp 2 ![(1 / 10 : ℝ) * Optimization.huberDeriv 1 (x 0)]
    let lam : ℝ := 1 / 100
    let S : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.diagonal ![1 / 1000]
    let S0 : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
    let B : Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun S₁ S₂ ↦
      if S₁ = S₂ then 0 else ((1 / 10 : ℝ) * (1 : ℝ) / 4) * (‖S₁‖ ^ 2 + ‖S₂‖ ^ 2)
    let eta : ℕ → ℝ := fun _ ↦ 10
    let x0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let fBar := fun y ↦ (2 : ℝ)⁻¹ * ∑ k : Fin 2, f k y
    let gradfBar := fun y ↦ (2 : ℝ)⁻¹ • ∑ k : Fin 2, gradf k y
    (∀ k : Fin 2, TauCeti.HasLipschitzGrad (1 / 10) (f k) (gradf k)) ∧
      (∀ x, (0 : ℝ) ≤ fBar x) ∧
      (∀ x, (2 : ℝ)⁻¹ * ∑ k : Fin 2, ‖gradf k x‖ ^ 2 ≤ lam) ∧
      (∀ t, (S t).IsSymm ∧ (S t).det ≠ 0) ∧ (∀ t, 0 ≤ eta t) ∧
      (∀ s t x, |gaussianSmooth (S0 s) fBar x - gaussianSmooth (S0 t) fBar x| ≤
        B (S0 s) (S0 t)) ∧
      (0 < ∑ t ∈ Finset.range 1, eta t) ∧
      ¬ (∃ nu < 1,
          ∫ ω, ‖gaussianSmoothGrad (S nu) gradfBar
              (agssgdIter S f eta x0 ω nu)‖ ^ 2 ∂(unifSampleMeasure 2 (by norm_num)) ≤
            ((fBar x0 - 0) +
              (1 / 10 : ℝ) * lam ^ 2 * ∑ t ∈ Finset.range 1, eta t ^ 2 +
              ((1 / 10 : ℝ) ^ 3 * ((3 + (1 : ℝ)) ^ 3) / 8) *
                ∑ t ∈ Finset.range 1, ‖S t‖ ^ 4 * ‖(S t)⁻¹‖ ^ 2 * eta t ^ 2 +
              ∑ t ∈ Finset.range 1, B (S0 (t + 1)) (S0 t)) / ∑ t ∈ Finset.range 1, eta t) := by
  intro f gradf lam S S0 B eta x0 fBar gradfBar
  have hf : ∀ k : Fin 2, TauCeti.HasLipschitzGrad (1 / 10) (f k) (gradf k) :=
    fun _ ↦ huber1D_tenth_hasLipschitzGrad
  have hfBar : TauCeti.HasLipschitzGrad (1 / 10) fBar gradfBar :=
    hasLipschitzGrad_finAvg (by norm_num : 1 ≤ 2) hf
  have hmin : ∀ x, (0 : ℝ) ≤ fBar x := fun x ↦ by
    dsimp only [fBar, f]
    rw [Fin.sum_univ_two]
    linarith [Optimization.huber_nonneg zero_le_one (x 0)]
  have hbd : ∀ x, (2 : ℝ)⁻¹ * ∑ k : Fin 2, ‖gradf k x‖ ^ 2 ≤ lam := fun x ↦ by
    rw [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq]
    simp only [gradf, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero]
    have h0 : Optimization.huberDeriv 1 (x 0) ^ 2 ≤ 1 := by
      simpa [sq_abs] using sq_le_sq' (abs_le.1 (abs_huberDeriv_one_le (x 0))).1
        (abs_le.1 (abs_huberDeriv_one_le (x 0))).2
    have hsq : ((1 / 10 : ℝ) * Optimization.huberDeriv 1 (x 0)) ^ 2 ≤ 1 / 100 := by nlinarith
    dsimp only [lam]
    linarith
  have hS : ∀ t, (S t).IsSymm ∧ (S t).det ≠ 0 := fun _ ↦
    ⟨Matrix.isSymm_diagonal _, by rw [Matrix.det_diagonal]; simp⟩
  have hB : ∀ s t x, |gaussianSmooth (S0 s) fBar x - gaussianSmooth (S0 t) fBar x| ≤
      B (S0 s) (S0 t) := by
    intro s t x
    dsimp only [B]
    split_ifs with hst
    · rw [hst, sub_self, abs_zero]
    · have hs := abs_gaussianSmooth_sub_le hfBar (S0 s) x
      have ht := abs_gaussianSmooth_sub_le hfBar (S0 t) x
      have htri : |gaussianSmooth (S0 s) fBar x - gaussianSmooth (S0 t) fBar x| ≤
          |gaussianSmooth (S0 s) fBar x - fBar x| +
            |gaussianSmooth (S0 t) fBar x - fBar x| := by
        have h := abs_sub_le (gaussianSmooth (S0 s) fBar x) (fBar x)
          (gaussianSmooth (S0 t) fBar x)
        rwa [abs_sub_comm (fBar x)] at h
      rw [Nat.cast_one] at hs ht
      linarith
  have heta_sum : 0 < ∑ t ∈ Finset.range 1, eta t := by simp [eta]
  refine ⟨hf, hmin, hbd, hS, fun _ ↦ by norm_num, hB, heta_sum, ?_⟩
  rintro ⟨nu, hnu, hle⟩
  have hnu0 : nu = 0 := by omega
  subst hnu0
  have hx0_coord : x0 0 = 1 := by simp [x0]
  have hgradBar_x0 : gradfBar x0 = WithLp.toLp 2 ![1 / 10] := by
    ext i
    rw [Subsingleton.elim i 0]
    dsimp only [gradfBar, gradf]
    rw [Fin.sum_univ_two]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Matrix.cons_val_zero, hx0_coord,
      Optimization.huberDeriv_of_le zero_le_one (le_refl 1)]
    norm_num
  have hgrad_norm : ‖gradfBar x0‖ = 1 / 10 := by
    rw [hgradBar_x0, EuclideanSpace.norm_eq]
    simp
  have happrox : ‖gaussianSmoothGrad (S 0) gradfBar x0 - gradfBar x0‖ ≤ 1 / 10000 := by
    have h1 := norm_gaussianSmoothGrad_sub_le_firstOrder hfBar (S 0) x0
    have hSn : ‖S 0‖ = 1 / 1000 := by rw [matrix_fin1_opNorm]; simp [S]
    have hsqrt : Real.sqrt ((1 : ℝ) / 2) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
    rw [hSn, Nat.cast_one] at h1
    nlinarith
  have hsmooth_ge : (999 / 10000 : ℝ) ≤ ‖gaussianSmoothGrad (S 0) gradfBar x0‖ := by
    have hrev := norm_sub_norm_le (gradfBar x0) (gaussianSmoothGrad (S 0) gradfBar x0)
    rw [norm_sub_rev, hgrad_norm] at hrev
    linarith
  have hlhs_ge : (999 / 10000 : ℝ) ^ 2 ≤
      ∫ ω, ‖gaussianSmoothGrad (S 0) gradfBar (agssgdIter S f eta x0 ω 0)‖ ^ 2
        ∂(unifSampleMeasure 2 (by norm_num)) := by
    have hconst : (fun ω : ℕ → Fin 2 ↦
        ‖gaussianSmoothGrad (S 0) gradfBar (agssgdIter S f eta x0 ω 0)‖ ^ 2) =
        fun _ ↦ ‖gaussianSmoothGrad (S 0) gradfBar x0‖ ^ 2 := by
      ext ω; simp
    rw [hconst, integral_const, probReal_univ, one_smul]
    exact pow_le_pow_left₀ (by norm_num) hsmooth_ge 2
  have hfBar_x0 : fBar x0 = 1 / 20 := by
    dsimp only [fBar, f]
    rw [Fin.sum_univ_two]
    simp only [hx0_coord, Optimization.huber_of_abs_le (by norm_num : |(1 : ℝ)| ≤ 1)]
    norm_num
  have hSn : ‖S 0‖ = 1 / 1000 := by rw [matrix_fin1_opNorm]; simp [S]
  have hSinv : ‖(S 0)⁻¹‖ = 1000 := by rw [matrix_fin1_opNorm]; simp [S]
  have hB10 : B (S0 1) (S0 0) = 1 / 40000000 := by
    have hS01 : S0 1 = S 0 := rfl
    have hS00 : S0 0 = 0 := rfl
    have hne : S 0 ≠ 0 := fun h ↦ by
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
      norm_num [S] at h00
    dsimp only [B]
    rw [hS01, hS00, ite_eq_right_iff.2 fun h ↦ absurd h hne,
      norm_zero, zero_pow two_ne_zero, add_zero, hSn]
    norm_num
  rw [Finset.sum_range_one, Finset.sum_range_one, Finset.sum_range_one, hfBar_x0, hSn, hSinv,
    hB10] at hle
  dsimp only [lam, eta] at hle
  linarith

end AGSSGD

end Papers.arxiv_2411_11747

end
