module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinho Chewi, Austin J. Stromme, "The
   ballistic limit of the log-Sobolev constant equals the Polyak-{\L}ojasiewicz constant",
   arXiv:2411.11415, https://arxiv.org/abs/2411.11415. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2411_11415.Tightening

import PaperLib.Probability.LogSobolev.BakryEmery
import PaperLib.Probability.LogSobolev.Entropy
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Concentration.Poincare.Linear

/-!
# Counterexample to Unrestricted Defective Log-Sobolev Tightening

This module constructs an explicit, rigorous counterexample refuting the literal unrestricted
statement of `Lemma~\ref{lem:improved_tightening}`
(`main.tex:486–496`),
which claims that every probability measure $\mu$ on $\mathbb{R}^d$ with $\cp(\mu) < \infty$
satisfying a $(C, D)$-defective log-Sobolev inequality obeys
$\cls(\mu) \le C + \frac{D}{2}\cp(\mu)$ for all $C, D \ge 0$.

Taking the symmetric two-component Gaussian mixture
$$\mu = \frac{1}{2}\mathcal{N}(-2, 1) + \frac{1}{2}\mathcal{N}(2, 1)$$
on $\mathbb{R}$, we prove:

1. `isProbabilityMeasure_twoGaussianMixture`: $\mu$ is a Borel probability measure on $\mathbb{R}$.
2. `defectiveLogSobolevInequality_twoGaussianMixture`: $\mu$ satisfies a $(1, \log 2)$-defective
   log-Sobolev inequality (`DefectiveLogSobolevInequality twoGaussianMixture 1 (Real.log 2)`).
3. `five_le_poincareConstant_twoGaussianMixture`: $\cp(\mu) \ge 5$, witnessed by the linear
   coordinate test function $x \mapsto x$ (`Var_\mu(\mathrm{id}) = 5`).
4. `poincareConstant_twoGaussianMixture_ne_top`: $\cp(\mu) < \infty$, obtained by identifying
   $\mu$ with the Gibbs measure $\propto e^{-U(x)}\,dx$ for
   $U(x) = \frac{1}{2}x^2 - \log\cosh(2x)$ and applying the exterior-ball Bakry–Émery criterion
   (`Measure.logSobolevInequality_tilted_of_deriv2_ge_exterior`).
5. `not_improved_tightening_twoGaussianMixture` and
   `exists_counterexample_unrestricted_defective_tightening`: since $\cls(\mu) \ge \cp(\mu) \ge 5$
   while $1 + \frac{\log 2}{2}\cp(\mu) < 1 + \frac{1}{2}\cp(\mu)$, the claimed bound
   $\cls(\mu) \le C + \frac{D}{2}\cp(\mu)$ fails for $C = 1$ and $D = \log 2$.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Metric ProbabilityTheory Real Set TauCeti Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2411_11415

section TwoGaussianMixture

/-- The symmetric two-component Gaussian mixture
$\mu = \frac{1}{2}\mathcal{N}(-2, 1) + \frac{1}{2}\mathcal{N}(2, 1)$ on $\mathbb{R}$. -/
@[expose] def twoGaussianMixture : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • gaussianReal (-2) 1 + (2⁻¹ : ℝ≥0∞) • gaussianReal 2 1

theorem twoGaussianMixture_def :
    twoGaussianMixture =
      (2⁻¹ : ℝ≥0∞) • gaussianReal (-2) 1 + (2⁻¹ : ℝ≥0∞) • gaussianReal 2 1 := rfl

/-- `twoGaussianMixture` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_twoGaussianMixture :
    IsProbabilityMeasure twoGaussianMixture where
  measure_univ := by
    simp [twoGaussianMixture_def, ENNReal.inv_two_add_inv_two]

private lemma integrable_twoGaussianMixture {f : ℝ → ℝ}
    (hf₁ : Integrable f (gaussianReal (-2) 1)) (hf₂ : Integrable f (gaussianReal 2 1)) :
    Integrable f twoGaussianMixture := by
  rw [twoGaussianMixture_def]
  exact (hf₁.smul_measure (c := (2⁻¹ : ℝ≥0∞)) (by simp)).add_measure
    (hf₂.smul_measure (c := (2⁻¹ : ℝ≥0∞)) (by simp))

private lemma lt_top_of_mul_lt_top {x y : ℝ≥0∞} (hx0 : x ≠ 0) (hy : x * y < ⊤) : y < ⊤ := by
  rcases ENNReal.mul_lt_top_iff.mp hy with ⟨_, hy'⟩ | h0 | hy0
  · exact hy'
  · exact absurd h0 hx0
  · simp [hy0]

private lemma integrable_of_two_inv_smul {f : ℝ → ℝ} {μ : Measure ℝ}
    (hf : Integrable f ((2⁻¹ : ℝ≥0∞) • μ)) : Integrable f μ := by
  refine ⟨hf.1.mono_ac (Measure.absolutelyContinuous_smul (by simp)), ?_⟩
  have hfin : (2⁻¹ : ℝ≥0∞) * ∫⁻ a, ‖f a‖ₑ ∂μ < ⊤ := by
    simpa [HasFiniteIntegral, lintegral_smul_measure] using hf.2
  exact lt_top_of_mul_lt_top (by simp) hfin

private lemma integrable_left_of_twoGaussianMixture {f : ℝ → ℝ}
    (hf : Integrable f twoGaussianMixture) :
    Integrable f (gaussianReal (-2) 1) := by
  rw [twoGaussianMixture_def] at hf
  exact integrable_of_two_inv_smul hf.left_of_add_measure

private lemma integrable_right_of_twoGaussianMixture {f : ℝ → ℝ}
    (hf : Integrable f twoGaussianMixture) :
    Integrable f (gaussianReal 2 1) := by
  rw [twoGaussianMixture_def] at hf
  exact integrable_of_two_inv_smul hf.right_of_add_measure

private lemma memLp_left_of_twoGaussianMixture {f : ℝ → ℝ}
    (hf : MemLp f 2 twoGaussianMixture) :
    MemLp f 2 (gaussianReal (-2) 1) := by
  rw [twoGaussianMixture_def] at hf
  have h1 : eLpNorm f 2 ((2⁻¹ : ℝ≥0∞) • gaussianReal (-2) 1) < ⊤ :=
    lt_of_le_of_lt (eLpNorm_mono_measure _ (Measure.le_add_right le_rfl)) hf.eLpNorm_lt_top
  rw [eLpNorm_smul_measure_of_ne_zero (by simp), smul_eq_mul] at h1
  exact lt_top_of_mul_lt_top (by simp) h1

private lemma memLp_right_of_twoGaussianMixture {f : ℝ → ℝ}
    (hf : MemLp f 2 twoGaussianMixture) :
    MemLp f 2 (gaussianReal 2 1) := by
  rw [twoGaussianMixture_def] at hf
  have h2 : eLpNorm f 2 ((2⁻¹ : ℝ≥0∞) • gaussianReal 2 1) < ⊤ :=
    lt_of_le_of_lt (eLpNorm_mono_measure _ (Measure.le_add_left le_rfl)) hf.eLpNorm_lt_top
  rw [eLpNorm_smul_measure_of_ne_zero (by simp), smul_eq_mul] at h2
  exact lt_top_of_mul_lt_top (by simp) h2

private lemma integral_twoGaussianMixture {f : ℝ → ℝ}
    (hf₁ : Integrable f (gaussianReal (-2) 1)) (hf₂ : Integrable f (gaussianReal 2 1)) :
    ∫ x, f x ∂twoGaussianMixture =
      (1 / 2 : ℝ) * ∫ x, f x ∂gaussianReal (-2) 1 +
        (1 / 2 : ℝ) * ∫ x, f x ∂gaussianReal 2 1 := by
  rw [twoGaussianMixture_def,
    integral_add_measure (hf₁.smul_measure (c := (2⁻¹ : ℝ≥0∞)) (by simp))
      (hf₂.smul_measure (c := (2⁻¹ : ℝ≥0∞)) (by simp)),
    integral_smul_measure, integral_smul_measure]
  simp [smul_eq_mul]

end TwoGaussianMixture

section DefectiveLSIWitness

private lemma scalar_two_point_entropy_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 / 2 : ℝ) * (a * Real.log a - a * Real.log ((1 / 2 : ℝ) * (a + b))) +
        (1 / 2 : ℝ) * (b * Real.log b - b * Real.log ((1 / 2 : ℝ) * (a + b))) ≤
      Real.log 2 * ((1 / 2 : ℝ) * (a + b)) := by
  set m : ℝ := (1 / 2 : ℝ) * (a + b)
  have hm : 0 ≤ m := by positivity
  rcases eq_or_lt_of_le hm with hm0 | hmpos
  · have hm_zero : (1 / 2 : ℝ) * (a + b) = 0 := hm0.symm
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [← hm0, ha0, hb0]
  · have hterm (t : ℝ) (ht0 : 0 ≤ t) (ht2m : t ≤ 2 * m) :
        t * Real.log t - t * Real.log m ≤ Real.log 2 * t := by
      rcases eq_or_lt_of_le ht0 with rfl | htpos
      · simp
      · have hlog : Real.log t ≤ Real.log 2 + Real.log m := by
          calc Real.log t ≤ Real.log (2 * m) := Real.log_le_log htpos ht2m
            _ = Real.log 2 + Real.log m := Real.log_mul two_ne_zero hmpos.ne'
        calc t * Real.log t - t * Real.log m
            = t * (Real.log t - Real.log m) := by ring
          _ ≤ t * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith) ht0
          _ = Real.log 2 * t := mul_comm t (Real.log 2)
    have ha2m : a ≤ 2 * m := by simp only [m]; linarith
    have hb2m : b ≤ 2 * m := by simp only [m]; linarith
    have h1 := hterm a ha ha2m
    have h2 := hterm b hb hb2m
    calc (1 / 2 : ℝ) * (a * Real.log a - a * Real.log m) +
          (1 / 2 : ℝ) * (b * Real.log b - b * Real.log m)
        ≤ (1 / 2 : ℝ) * (Real.log 2 * a) + (1 / 2 : ℝ) * (Real.log 2 * b) := by linarith
      _ = Real.log 2 * m := by simp only [m]; ring

private lemma entropy_twoGaussianMixture_le {g : ℝ → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg : Integrable g twoGaussianMixture)
    (hglog : Integrable (fun x ↦ g x * Real.log (g x)) twoGaussianMixture) :
    twoGaussianMixture.entropy g ≤
      (1 / 2 : ℝ) * (gaussianReal (-2) 1).entropy g +
        (1 / 2 : ℝ) * (gaussianReal 2 1).entropy g +
        Real.log 2 * ∫ x, g x ∂twoGaussianMixture := by
  let μ₁ : Measure ℝ := gaussianReal (-2) 1
  let μ₂ : Measure ℝ := gaussianReal 2 1
  have hg₁ : Integrable g μ₁ := integrable_left_of_twoGaussianMixture hg
  have hg₂ : Integrable g μ₂ := integrable_right_of_twoGaussianMixture hg
  have hglog₁ : Integrable (fun x ↦ g x * Real.log (g x)) μ₁ :=
    integrable_left_of_twoGaussianMixture hglog
  have hglog₂ : Integrable (fun x ↦ g x * Real.log (g x)) μ₂ :=
    integrable_right_of_twoGaussianMixture hglog
  set a : ℝ := ∫ x, g x ∂μ₁
  set b : ℝ := ∫ x, g x ∂μ₂
  set m : ℝ := ∫ x, g x ∂twoGaussianMixture
  have hm_eq : m = (1 / 2 : ℝ) * (a + b) := by
    have h := integral_twoGaussianMixture hg₁ hg₂
    dsimp only [m, a, b, μ₁, μ₂]
    linarith
  have hd_int₁ : Integrable (fun x ↦ entropyDefect m (g x)) μ₁ :=
    μ₁.integrable_entropyDefect hg₁ hglog₁ m
  have hd_int₂ : Integrable (fun x ↦ entropyDefect m (g x)) μ₂ :=
    μ₂.integrable_entropyDefect hg₂ hglog₂ m
  have hent_m : twoGaussianMixture.entropy g =
      (1 / 2 : ℝ) * ∫ x, entropyDefect m (g x) ∂μ₁ +
        (1 / 2 : ℝ) * ∫ x, entropyDefect m (g x) ∂μ₂ := by
    rw [twoGaussianMixture.entropy_eq_integral_entropyDefect hg hglog]
    exact integral_twoGaussianMixture hd_int₁ hd_int₂
  have hent₁ : μ₁.entropy g = ∫ x, entropyDefect a (g x) ∂μ₁ :=
    μ₁.entropy_eq_integral_entropyDefect hg₁ hglog₁
  have hent₂ : μ₂.entropy g = ∫ x, entropyDefect b (g x) ∂μ₂ :=
    μ₂.entropy_eq_integral_entropyDefect hg₂ hglog₂
  have hdiff₁ : ∫ x, entropyDefect m (g x) ∂μ₁ - μ₁.entropy g =
      a * Real.log a - a * Real.log m + m - a := by
    rw [hent₁, μ₁.integral_entropyDefect_eq hg₁ hglog₁ m,
      μ₁.integral_entropyDefect_eq hg₁ hglog₁ a]
    dsimp only [a]
    ring
  have hdiff₂ : ∫ x, entropyDefect m (g x) ∂μ₂ - μ₂.entropy g =
      b * Real.log b - b * Real.log m + m - b := by
    rw [hent₂, μ₂.integral_entropyDefect_eq hg₂ hglog₂ m,
      μ₂.integral_entropyDefect_eq hg₂ hglog₂ b]
    dsimp only [b]
    ring
  have hcomb : twoGaussianMixture.entropy g -
      ((1 / 2 : ℝ) * μ₁.entropy g + (1 / 2 : ℝ) * μ₂.entropy g) =
      (1 / 2 : ℝ) * (a * Real.log a - a * Real.log m) +
        (1 / 2 : ℝ) * (b * Real.log b - b * Real.log m) := by
    linarith [hent_m, hdiff₁, hdiff₂, hm_eq]
  have ha_nonneg : 0 ≤ a := integral_nonneg hg_nonneg
  have hb_nonneg : 0 ≤ b := integral_nonneg hg_nonneg
  have hscalar := scalar_two_point_entropy_bound ha_nonneg hb_nonneg
  change (1 / 2 : ℝ) * (a * Real.log a - a * Real.log ((1 / 2 : ℝ) * (a + b))) +
      (1 / 2 : ℝ) * (b * Real.log b - b * Real.log ((1 / 2 : ℝ) * (a + b))) ≤
    Real.log 2 * ((1 / 2 : ℝ) * (a + b)) at hscalar
  rw [← hm_eq] at hscalar
  linarith [hcomb, hscalar]

/-- The symmetric two-component Gaussian mixture $\frac{1}{2}\mathcal{N}(-2, 1) +
\frac{1}{2}\mathcal{N}(2, 1)$ satisfies a $(1, \log 2)$-defective log-Sobolev inequality. -/
theorem defectiveLogSobolevInequality_twoGaussianMixture :
    DefectiveLogSobolevInequality twoGaussianMixture 1 (Real.log 2) := by
  rw [defectiveLogSobolevInequality_def]
  intro u hu hdu hu2 hu2log
  have hlsi₁ : (gaussianReal (-2) 1).LogSobolevInequality 1 := by
    have h := ProbabilityTheory.logSobolevInequality_gaussianReal (-2) 1
    rwa [NNReal.coe_one] at h
  have hlsi₂ : (gaussianReal 2 1).LogSobolevInequality 1 := by
    have h := ProbabilityTheory.logSobolevInequality_gaussianReal 2 1
    rwa [NNReal.coe_one] at h
  have hdu₁ := memLp_left_of_twoGaussianMixture hdu
  have hdu₂ := memLp_right_of_twoGaussianMixture hdu
  have hu2₁ := integrable_left_of_twoGaussianMixture hu2
  have hu2₂ := integrable_right_of_twoGaussianMixture hu2
  have hu2log₁ := integrable_left_of_twoGaussianMixture hu2log
  have hu2log₂ := integrable_right_of_twoGaussianMixture hu2log
  have hb₁ := hlsi₁.apply u hu hdu₁ hu2₁ hu2log₁
  have hb₂ := hlsi₂.apply u hu hdu₂ hu2₂ hu2log₂
  have hgrad_eq : ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂twoGaussianMixture =
      (1 / 2 : ℝ) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂gaussianReal (-2) 1 +
        (1 / 2 : ℝ) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂gaussianReal 2 1 :=
    integral_twoGaussianMixture hdu₁.integrable_sq hdu₂.integrable_sq
  have hent := entropy_twoGaussianMixture_le (fun _ ↦ sq_nonneg _) hu2 hu2log
  linarith

end DefectiveLSIWitness

section PoincareLowerBound

private lemma memLp_id_twoGaussianMixture : MemLp (fun x : ℝ ↦ x) 2 twoGaussianMixture := by
  have h1 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal (-2) 1) :=
    ProbabilityTheory.memLp_id_gaussianReal (2 : ℝ≥0)
  have h2 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 2 1) :=
    ProbabilityTheory.memLp_id_gaussianReal (2 : ℝ≥0)
  rw [twoGaussianMixture_def]
  exact (h1.smul_measure (c := (2⁻¹ : ℝ≥0∞)) (by simp)).add_measure
    (h2.smul_measure (c := (2⁻¹ : ℝ≥0∞)) (by simp))

private lemma integral_id_twoGaussianMixture : ∫ x : ℝ, x ∂twoGaussianMixture = 0 := by
  have h1 : Integrable (fun x : ℝ ↦ x) (gaussianReal (-2) 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal (2 : ℝ≥0)).integrable one_le_two
  have h2 : Integrable (fun x : ℝ ↦ x) (gaussianReal 2 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal (2 : ℝ≥0)).integrable one_le_two
  rw [integral_twoGaussianMixture h1 h2,
    ProbabilityTheory.integral_id_gaussianReal, ProbabilityTheory.integral_id_gaussianReal]
  norm_num

private lemma integral_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal m v = (v : ℝ) + m ^ 2 := by
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal m v) :=
    ProbabilityTheory.memLp_id_gaussianReal (2 : ℝ≥0)
  have hvar := ProbabilityTheory.variance_eq_sub hmem
  dsimp only [id, Pi.pow_apply] at hvar
  rw [ProbabilityTheory.variance_id_gaussianReal, ProbabilityTheory.integral_id_gaussianReal]
    at hvar
  linarith

private lemma integral_sq_twoGaussianMixture : ∫ x : ℝ, x ^ 2 ∂twoGaussianMixture = 5 := by
  have h1 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal (-2) 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal (2 : ℝ≥0)).integrable_sq
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 2 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal (2 : ℝ≥0)).integrable_sq
  rw [integral_twoGaussianMixture h1 h2, integral_sq_gaussianReal, integral_sq_gaussianReal]
  norm_num

private lemma variance_id_twoGaussianMixture :
    variance (fun x : ℝ ↦ x) twoGaussianMixture = 5 := by
  rw [ProbabilityTheory.variance_eq_sub memLp_id_twoGaussianMixture]
  change (∫ x : ℝ, x ^ 2 ∂twoGaussianMixture) - (∫ x : ℝ, x ∂twoGaussianMixture) ^ 2 = 5
  rw [integral_sq_twoGaussianMixture, integral_id_twoGaussianMixture]
  norm_num

/-- The Poincaré constant of `twoGaussianMixture` is at least `5`, witnessed by the linear
coordinate function `x ↦ x` (`Var(id) = 5`). -/
theorem five_le_poincareConstant_twoGaussianMixture :
    (5 : ℝ≥0∞) ≤ Measure.poincareConstant twoGaussianMixture := by
  refine Measure.le_poincareConstant fun C hP ↦ ?_
  have hinner_eq : (fun x : ℝ ↦ inner ℝ (1 : ℝ) x) = (fun x : ℝ ↦ x) := by
    ext x; simp
  have hv : (5 : ℝ) ≤ (C : ℝ) := by
    have h := hP.variance_inner_le (1 : ℝ) (hinner_eq ▸ memLp_id_twoGaussianMixture)
    rw [hinner_eq, variance_id_twoGaussianMixture] at h
    simpa using h
  exact_mod_cast hv

end PoincareLowerBound

section PoincareFiniteness

private def mixturePotential (x : ℝ) : ℝ :=
  x ^ 2 / 2 - Real.log (Real.cosh (2 * x))

private lemma exp_neg_mixturePotential (x : ℝ) :
    Real.exp (-mixturePotential x) =
      Real.sqrt (2 * π) * Real.exp 2 *
        ((1 / 2 : ℝ) * gaussianPDFReal (-2) 1 x + (1 / 2 : ℝ) * gaussianPDFReal 2 1 x) := by
  have hcosh_pos : 0 < Real.cosh (2 * x) := Real.cosh_pos (2 * x)
  have hsqrt_ne : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hneg_u : -mixturePotential x = -x ^ 2 / 2 + Real.log (Real.cosh (2 * x)) := by
    simp only [mixturePotential]; ring
  rw [hneg_u, Real.exp_add, Real.exp_log hcosh_pos, Real.cosh_eq,
    gaussianPDFReal_def, gaussianPDFReal_def]
  have he1 : Real.exp 2 * Real.exp (-(x - -2) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) =
      Real.exp (-x ^ 2 / 2) * Real.exp (-(2 * x)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; norm_num; ring
  have he2 : Real.exp 2 * Real.exp (-(x - 2) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) =
      Real.exp (-x ^ 2 / 2) * Real.exp (2 * x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; norm_num; ring
  calc Real.exp (-x ^ 2 / 2) * ((Real.exp (2 * x) + Real.exp (-(2 * x))) / 2)
      = (1 / 2 : ℝ) * (Real.exp (-x ^ 2 / 2) * Real.exp (-(2 * x))) +
          (1 / 2 : ℝ) * (Real.exp (-x ^ 2 / 2) * Real.exp (2 * x)) := by ring
    _ = (1 / 2 : ℝ) * (Real.exp 2 * Real.exp (-(x - -2) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))) +
          (1 / 2 : ℝ) * (Real.exp 2 * Real.exp (-(x - 2) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))) := by
        rw [he1, he2]
    _ = Real.sqrt (2 * π) * Real.exp 2 *
          ((1 / 2 : ℝ) *
              ((Real.sqrt (2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ *
                Real.exp (-(x - -2) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))) +
            (1 / 2 : ℝ) *
              ((Real.sqrt (2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ *
                Real.exp (-(x - 2) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))))) := by
        simp only [NNReal.coe_one, mul_one]
        calc (1 / 2 : ℝ) * (Real.exp 2 * Real.exp (-(x - -2) ^ 2 / 2)) +
              (1 / 2 : ℝ) * (Real.exp 2 * Real.exp (-(x - 2) ^ 2 / 2))
            = (Real.sqrt (2 * π) * (Real.sqrt (2 * π))⁻¹) *
                ((1 / 2 : ℝ) * (Real.exp 2 * Real.exp (-(x - -2) ^ 2 / 2)) +
                  (1 / 2 : ℝ) * (Real.exp 2 * Real.exp (-(x - 2) ^ 2 / 2))) := by
              rw [mul_inv_cancel₀ hsqrt_ne, one_mul]
          _ = Real.sqrt (2 * π) * Real.exp 2 *
                ((1 / 2 : ℝ) * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(x - -2) ^ 2 / 2)) +
                  (1 / 2 : ℝ) * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(x - 2) ^ 2 / 2))) := by
              ring

private lemma integral_exp_neg_mixturePotential :
    ∫ x, Real.exp (-mixturePotential x) ∂(volume : Measure ℝ) =
      Real.sqrt (2 * π) * Real.exp 2 := by
  have hfn : (fun x ↦ Real.exp (-mixturePotential x)) =
      fun x ↦ Real.sqrt (2 * π) * Real.exp 2 *
        ((1 / 2 : ℝ) * gaussianPDFReal (-2) 1 x + (1 / 2 : ℝ) * gaussianPDFReal 2 1 x) :=
    funext exp_neg_mixturePotential
  rw [hfn, integral_const_mul,
    integral_add ((integrable_gaussianPDFReal (-2) 1).const_mul _)
      ((integrable_gaussianPDFReal 2 1).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_gaussianPDFReal_eq_one (-2) one_ne_zero,
    integral_gaussianPDFReal_eq_one 2 one_ne_zero]
  ring

private lemma twoGaussianMixture_eq_tilted :
    twoGaussianMixture = (volume : Measure ℝ).tilted (fun x ↦ -mixturePotential x) := by
  have hnorm_pos : 0 < Real.sqrt (2 * π) * Real.exp 2 :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos 2)
  ext s hs
  rw [twoGaussianMixture_def, add_apply, smul_apply, smul_apply,
    gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    withDensity_apply _ hs, withDensity_apply _ hs,
    tilted_apply' (volume : Measure ℝ) (fun x ↦ -mixturePotential x) hs]
  have hcoe : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]
    norm_num
  rw [hcoe, smul_eq_mul, smul_eq_mul, ← lintegral_const_mul _ (measurable_gaussianPDF (-2) 1),
    ← lintegral_const_mul _ (measurable_gaussianPDF 2 1),
    ← lintegral_add_left ((measurable_gaussianPDF (-2) 1).const_mul _)]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [gaussianPDF_def, gaussianPDF_def,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _)),
    exp_neg_mixturePotential, integral_exp_neg_mixturePotential,
    mul_div_cancel_left₀ _ hnorm_pos.ne']

private lemma contDiff_mixturePotential : ContDiff ℝ 2 mixturePotential := by
  unfold mixturePotential
  exact ((contDiff_id.pow 2).div_const 2).sub
    ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).log
      fun x ↦ (Real.cosh_pos (2 * x)).ne')

private lemma deriv_mixturePotential :
    deriv mixturePotential = fun x ↦ x - 2 * Real.sinh (2 * x) / Real.cosh (2 * x) := by
  ext x
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
    simpa using (hasDerivAt_pow 2 x).div_const 2
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h3 : HasDerivAt (fun y : ℝ ↦ Real.cosh (2 * y)) (Real.sinh (2 * x) * 2) x :=
    (Real.hasDerivAt_cosh (2 * x)).comp x h2
  have h4 : HasDerivAt (fun y : ℝ ↦ Real.log (Real.cosh (2 * y)))
      (Real.sinh (2 * x) * 2 / Real.cosh (2 * x)) x :=
    h3.log (Real.cosh_pos (2 * x)).ne'
  have hsub : HasDerivAt mixturePotential (x - Real.sinh (2 * x) * 2 / Real.cosh (2 * x)) x :=
    h1.sub h4
  rw [hsub.deriv]
  ring

private lemma deriv2_mixturePotential (x : ℝ) :
    deriv (deriv mixturePotential) x = 1 - 4 / Real.cosh (2 * x) ^ 2 := by
  rw [deriv_mixturePotential]
  have hcosh_ne : Real.cosh (2 * x) ≠ 0 := (Real.cosh_pos (2 * x)).ne'
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hnum : HasDerivAt (fun y : ℝ ↦ 2 * Real.sinh (2 * y))
      (2 * (Real.cosh (2 * x) * 2)) x :=
    ((Real.hasDerivAt_sinh (2 * x)).comp x h2).const_mul 2
  have hden : HasDerivAt (fun y : ℝ ↦ Real.cosh (2 * y)) (Real.sinh (2 * x) * 2) x :=
    (Real.hasDerivAt_cosh (2 * x)).comp x h2
  have hquot : HasDerivAt (fun y : ℝ ↦ 2 * Real.sinh (2 * y) / Real.cosh (2 * y))
      ((2 * (Real.cosh (2 * x) * 2) * Real.cosh (2 * x) -
        2 * Real.sinh (2 * x) * (Real.sinh (2 * x) * 2)) / Real.cosh (2 * x) ^ 2) x :=
    hnum.div hden hcosh_ne
  have hsub : HasDerivAt (fun y : ℝ ↦ y - 2 * Real.sinh (2 * y) / Real.cosh (2 * y))
      (1 - (2 * (Real.cosh (2 * x) * 2) * Real.cosh (2 * x) -
        2 * Real.sinh (2 * x) * (Real.sinh (2 * x) * 2)) / Real.cosh (2 * x) ^ 2) x :=
    (hasDerivAt_id x).sub hquot
  rw [hsub.deriv]
  have hid := Real.cosh_sq_sub_sinh_sq (2 * x)
  have hnum_eq : 2 * (Real.cosh (2 * x) * 2) * Real.cosh (2 * x) -
      2 * Real.sinh (2 * x) * (Real.sinh (2 * x) * 2) = 4 := by
    linear_combination 4 * hid
  rw [hnum_eq]

private lemma deriv2_mixturePotential_ge {x : ℝ} (hx : 2 < |x|) :
    (9 / 25 : ℝ) ≤ deriv (deriv mixturePotential) x := by
  have hcosh_ge : (5 / 2 : ℝ) ≤ Real.cosh (2 * x) := by
    rw [Real.cosh_eq]
    rcases lt_abs.mp hx with hx2 | hxm2
    · have hexp : (5 : ℝ) ≤ Real.exp (2 * x) := by
        linarith [Real.add_one_le_exp 4, Real.exp_le_exp.mpr (by linarith : (4 : ℝ) ≤ 2 * x)]
      linarith [Real.exp_pos (-(2 * x))]
    · have hexp : (5 : ℝ) ≤ Real.exp (-(2 * x)) := by
        linarith [Real.add_one_le_exp 4, Real.exp_le_exp.mpr (by linarith : (4 : ℝ) ≤ -(2 * x))]
      linarith [Real.exp_pos (2 * x)]
  have hsq : (25 / 4 : ℝ) ≤ Real.cosh (2 * x) ^ 2 := by nlinarith
  have hdiv : 4 / Real.cosh (2 * x) ^ 2 ≤ 16 / 25 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [deriv2_mixturePotential]
  linarith

/-- The Poincaré constant of `twoGaussianMixture` is finite (`≠ ⊤`), by exterior-ball
Bakry–Émery curvature-dimension applied to $U(x) = \frac{1}{2}x^2 - \log\cosh(2x)$. -/
theorem poincareConstant_twoGaussianMixture_ne_top :
    Measure.poincareConstant twoGaussianMixture ≠ ⊤ := by
  obtain ⟨C, hC, hLSI⟩ :=
    Measure.logSobolevInequality_tilted_of_deriv2_ge_exterior
      contDiff_mixturePotential (by norm_num : (0 : ℝ) < 9 / 25)
      (fun _ hx ↦ deriv2_mixturePotential_ge hx)
  rw [← twoGaussianMixture_eq_tilted] at hLSI
  let C' : ℝ≥0 := ⟨C, hC.le⟩
  have hP : twoGaussianMixture.PoincareInequality C' := hLSI.toPoincareInequality
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top hP.poincareConstant_le

end PoincareFiniteness

section Disproof

/-- **Counterexample to the literal unrestricted defective LSI tightening bound**:
`twoGaussianMixture` is a probability measure on `ℝ` with finite Poincaré constant (`≥ 5`) that
satisfies a `(1, log 2)`-defective log-Sobolev inequality, yet violates
$\cls(\mu) \le C + \frac{D}{2}\cp(\mu)$ for $C = 1$ and $D = \log 2$. -/
theorem not_improved_tightening_twoGaussianMixture :
    ¬ (Measure.logSobolevConstant twoGaussianMixture ≤
        ENNReal.ofReal 1 + ENNReal.ofReal (Real.log 2 / 2) *
          Measure.poincareConstant twoGaussianMixture) := by
  intro hbound
  have hpc_le_lsi : Measure.poincareConstant twoGaussianMixture ≤
      Measure.logSobolevConstant twoGaussianMixture :=
    Measure.poincareConstant_le_logSobolevConstant twoGaussianMixture
  have hpc_le : Measure.poincareConstant twoGaussianMixture ≤
      ENNReal.ofReal 1 + ENNReal.ofReal (Real.log 2 / 2) *
        Measure.poincareConstant twoGaussianMixture :=
    hpc_le_lsi.trans hbound
  have hfive := five_le_poincareConstant_twoGaussianMixture
  lift Measure.poincareConstant twoGaussianMixture to ℝ≥0 using
    poincareConstant_twoGaussianMixture_ne_top with C₀ hC₀
  have h5_real : (5 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hfive
  have hlog2_nonneg : 0 ≤ Real.log 2 / 2 :=
    div_nonneg (Real.log_nonneg one_le_two) zero_le_two
  have hlog2_lt_one : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    linarith [Real.add_one_lt_exp one_ne_zero]
  have hrhs : ENNReal.ofReal 1 + ENNReal.ofReal (Real.log 2 / 2) * (C₀ : ℝ≥0∞) =
      ENNReal.ofReal (1 + (Real.log 2 / 2) * C₀) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hlog2_nonneg,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg hlog2_nonneg C₀.coe_nonneg)]
  rw [hrhs, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hpc_le
  have hmul : (Real.log 2 / 2) * (C₀ : ℝ) ≤ (1 / 2 : ℝ) * (C₀ : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) C₀.coe_nonneg
  linarith

/-- Existential witness refuting the universal quantification over all probability measures
$\mu$ on $\mathbb{R}$ with $\cp(\mu) < \infty$ and all $C, D \ge 0$ in the literal statement of
$\cls(\mu) \le C + \frac{D}{2}\cp(\mu)$. -/
theorem exists_counterexample_unrestricted_defective_tightening :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (C D : ℝ),
      0 ≤ C ∧ 0 ≤ D ∧ Measure.poincareConstant μ ≠ ⊤ ∧
      DefectiveLogSobolevInequality μ C D ∧
      ¬ (Measure.logSobolevConstant μ ≤
          ENNReal.ofReal C + ENNReal.ofReal (D / 2) * Measure.poincareConstant μ) :=
  ⟨twoGaussianMixture, isProbabilityMeasure_twoGaussianMixture, 1, Real.log 2,
    zero_le_one, Real.log_nonneg one_le_two, poincareConstant_twoGaussianMixture_ne_top,
    defectiveLogSobolevInequality_twoGaussianMixture, not_improved_tightening_twoGaussianMixture⟩

end Disproof

end Papers.arxiv_2411_11415
