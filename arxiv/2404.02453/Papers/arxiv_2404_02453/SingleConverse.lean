module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Shen, Matthew A. Psioda, Luiz M.
   Carvalho, Joseph G. Ibrahim, "ANPP: the Adapted Normalized Power Prior for Borrowing
   Information from Multiple Historical Datasets in Clinical Trials", arXiv:2404.02453 (v2),
   https://arxiv.org/abs/2404.02453. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02453.SingleDataset
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Proper-Hyperprior Limit and Theorem 2.1 Converse

Formalization of:
1. The flat-hyperprior limit (`ν² → ∞`) of the proper-hyperprior single-dataset BHM
   (`singleBHMProperMarginalPosterior`) to the flat-hyperprior BHM / NPP posterior, and a
   non-vacuous finite-`ν²` counterexample showing that finite `ν²` fails exact NPP matching.
2. The converse ("only if") direction and full `iff` statement of **Theorem 2.1**
   (`arXiv:2404.02453v2`, `paper2_JBS.tex`) via Laplace transform determinacy on `ℝ≥0`
   (`TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq`) and 1D pushforward invariance
   (`TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul`), including both the a.e. and
   continuous-prior versions.

## Main results

- `Papers.«arxiv-2404.02453».tendsto_singleBHMProperMarginalPosterior_atTop`: DCT convergence
  of the proper-hyperprior BHM marginal posterior $\pi(\theta \mid y, y_0)$ with
  $\mu \sim N(\alpha, \nu^2)$ as $\nu^2 \to \infty$ to `singleBHMMarginalPosterior` (and hence
  to `singleNPPMarginalPosterior`).
- `singleBHMProperMarginalPosterior_ne_singleNPPMarginalPosterior_of_finite_nuSq`:
  non-vacuous counterexample showing finite $\nu^2 > 0$ fails NPP equivalence even at
  $\alpha = 0$.
- `Papers.«arxiv-2404.02453».singleInducedPriorV_ae_eq_of_marginalPosterior_eq`,
  `Papers.«arxiv-2404.02453».singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_iff`,
  `Papers.«arxiv-2404.02453».singleInducedPriorV_eq_of_continuousOn_marginalPosterior_eq`:
  converse and full if-and-only-if characterization of **Theorem 2.1**.
-/

public section

namespace Papers.arxiv_2404_02453

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Part 1: Proper-Hyperprior BHM Flat Limit (`ν² → ∞`) and Finite-`ν²` Counterexample -/

private lemma singleBHMProperJointKernel_eq_mul_exp (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    (σ₀sq y₀Bar α νsq : ℝ) (π_v : ℝ → ℝ) (θ θ₀ μ v : ℝ) :
    singleBHMProperJointKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ θ₀ μ v =
      singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v *
        rexp (-(μ - α) ^ 2 / (2 * νsq)) := by
  rw [singleBHMProperJointKernel_def, singleBHMJointKernel_def]
  have hexp :
      -(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) -
          ((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v) - (μ - α) ^ 2 / (2 * νsq) =
        (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) -
          ((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v)) + (-(μ - α) ^ 2 / (2 * νsq)) := by ring
  rw [hexp, Real.exp_add]
  ring

private lemma continuous_singleBHMProperJointKernel_mu (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    (σ₀sq y₀Bar α νsq : ℝ) (π_v : ℝ → ℝ) (θ θ₀ v : ℝ) :
    Continuous fun μ : ℝ ↦
      singleBHMProperJointKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ θ₀ μ v := by
  simp_rw [singleBHMProperJointKernel_def]
  fun_prop

private lemma integrable_singleBHMJointKernel_mu (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    (σ₀sq y₀Bar : ℝ) (π_v : ℝ → ℝ) (θ θ₀ : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable fun μ : ℝ ↦ singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v := by
  have ha : 0 < 2 / v := by positivity
  have hv' : v ≠ 0 := hv.ne'
  have hrew : (fun μ : ℝ ↦ singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v) =
      fun μ : ℝ ↦ ((1 / v) * π_v v * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
          (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq))) *
        rexp (-(1 / 2) * ((2 / v) * μ ^ 2 - 2 * ((θ + θ₀) / v) * μ) +
          (-(θ ^ 2 + θ₀ ^ 2) / (2 * v))) := by
    ext μ
    rw [singleBHMJointKernel_def]
    have hexp :
        -(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) -
            ((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v) =
          (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq)) +
            (-(1 / 2) * ((2 / v) * μ ^ 2 - 2 * ((θ + θ₀) / v) * μ) +
              (-(θ ^ 2 + θ₀ ^ 2) / (2 * v))) := by
      field_simp; ring
    rw [hexp, Real.exp_add]
    ring
  rw [hrew]
  exact (integrable_exp_neg_half_quad ha).const_mul _

private lemma integral_singleBHMJointKernel_mu_eq (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    (σ₀sq y₀Bar : ℝ) (π_v : ℝ → ℝ) (θ θ₀ : ℝ) {v : ℝ} (hv : 0 < v) :
    (∫ μ : ℝ, singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v) =
      ((1 / v) * √(π * v) * π_v v * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) *
        rexp (-(n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) - (θ - θ₀) ^ 2 / (4 * v)) := by
  have ha : 0 < 2 / v := by positivity
  have hv' : v ≠ 0 := hv.ne'
  have hrew : (fun μ : ℝ ↦ singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v) =
      fun μ : ℝ ↦ ((1 / v) * π_v v * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
          (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq))) *
        rexp (-(1 / 2) * ((2 / v) * μ ^ 2 - 2 * ((θ + θ₀) / v) * μ) +
          (-(θ ^ 2 + θ₀ ^ 2) / (2 * v))) := by
    ext μ
    rw [singleBHMJointKernel_def]
    have hexp :
        -(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) -
            ((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v) =
          (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq)) +
            (-(1 / 2) * ((2 / v) * μ ^ 2 - 2 * ((θ + θ₀) / v) * μ) +
              (-(θ ^ 2 + θ₀ ^ 2) / (2 * v))) := by
      field_simp; ring
    rw [hexp, Real.exp_add]
    ring
  rw [hrew, integral_const_mul, integral_exp_neg_half_quad ha]
  have hrpow : √(2 * π) * (2 / v) ^ (-(1 / 2 : ℝ)) = √(π * v) := by
    rw [Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div,
      ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hexp1 : ((θ + θ₀) / v) ^ 2 / (2 * (2 / v)) + (-(θ ^ 2 + θ₀ ^ 2) / (2 * v)) =
      -(θ - θ₀) ^ 2 / (4 * v) := by field_simp; ring
  have hexp2 : (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq)) +
      (-(θ - θ₀) ^ 2 / (4 * v)) =
      (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) +
        (-(n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) - (θ - θ₀) ^ 2 / (4 * v)) := by ring
  rw [hexp1, ← mul_assoc, mul_assoc (_ * _ * _), hrpow]
  calc ((1 / v) * π_v v * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
          (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq))) *
        (√(π * v) * rexp (-(θ - θ₀) ^ 2 / (4 * v)))
      = ((1 / v) * √(π * v) * π_v v) *
          (rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
            (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq)) *
            rexp (-(θ - θ₀) ^ 2 / (4 * v))) := by ring
    _ = ((1 / v) * √(π * v) * π_v v) *
          (rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) *
            rexp (-(n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) - (θ - θ₀) ^ 2 / (4 * v))) := by
          rw [← Real.exp_add, hexp2, Real.exp_add]
    _ = _ := by ring

private lemma integrable_integral_singleBHMJointKernel_mu (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar : ℝ) (π_v : ℝ → ℝ) (θ : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable fun θ₀ : ℝ ↦
      ∫ μ : ℝ, singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v := by
  have ha : 0 < (n₀ : ℝ) / σ₀sq + 1 / (2 * v) :=
    add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hσ₀' : σ₀sq ≠ 0 := hσ₀sq.ne'
  have hv' : v ≠ 0 := hv.ne'
  have hrew : (fun θ₀ : ℝ ↦
        ∫ μ : ℝ, singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v) =
      fun θ₀ : ℝ ↦ ((1 / v) * √(π * v) * π_v v * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) *
        rexp (-(1 / 2) * (((n₀ : ℝ) / σ₀sq + 1 / (2 * v)) * θ₀ ^ 2 -
          2 * ((n₀ : ℝ) * y₀Bar / σ₀sq + θ / (2 * v)) * θ₀) +
          (-(n₀ : ℝ) * y₀Bar ^ 2 / (2 * σ₀sq) - θ ^ 2 / (4 * v))) := by
    ext θ₀
    rw [integral_singleBHMJointKernel_mu_eq n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ hv]
    congr 2; field_simp; ring
  rw [hrew]
  exact (integrable_exp_neg_half_quad ha).const_mul _

private lemma integral_singleBHMProperJointKernel_mu_eq (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    (σ₀sq y₀Bar α : ℝ) {νsq v : ℝ} (hνsq : 0 < νsq) (hv : 0 < v)
    (π_v : ℝ → ℝ) (θ θ₀ : ℝ) :
    (∫ μ : ℝ, singleBHMProperJointKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ θ₀ μ v) =
      ((1 / v) * π_v v * √(2 * π) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ)) *
        rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - θ ^ 2 / (2 * v) - α ^ 2 / (2 * νsq))) *
        rexp (-(n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) - θ₀ ^ 2 / (2 * v) +
          ((θ + θ₀) / v + α / νsq) ^ 2 / (2 * singleBHMU v νsq)) := by
  have hv' : v ≠ 0 := hv.ne'
  have hν' : νsq ≠ 0 := hνsq.ne'
  have hU' : (singleBHMU v νsq) ≠ 0 := (singleBHMU_pos hv hνsq).ne'
  have hsplit : (fun μ : ℝ ↦
        singleBHMProperJointKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ θ₀ μ v) =
      fun μ : ℝ ↦ ((1 / v) * π_v v * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
          (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq))) *
        rexp (-((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v) - (μ - α) ^ 2 / (2 * νsq)) := by
    ext μ
    rw [singleBHMProperJointKernel_def]
    have hmul : ((1 / v) * π_v v * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
          (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq))) *
          rexp (-((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v) - (μ - α) ^ 2 / (2 * νsq)) =
        (1 / v) * (rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
          (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq)) *
          rexp (-((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v) - (μ - α) ^ 2 / (2 * νsq))) *
          π_v v := by ring
    rw [hmul, ← Real.exp_add]; congr 3; ring
  rw [hsplit, integral_const_mul, integral_singleBHM_mu hv hνsq θ θ₀ α]
  have hexp : (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq)) +
        (((θ + θ₀) / v + α / νsq) ^ 2 / (2 * singleBHMU v νsq) -
          (θ ^ 2 + θ₀ ^ 2) / (2 * v) - α ^ 2 / (2 * νsq)) =
      (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - θ ^ 2 / (2 * v) - α ^ 2 / (2 * νsq)) +
        (-(n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) - θ₀ ^ 2 / (2 * v) +
          ((θ + θ₀) / v + α / νsq) ^ 2 / (2 * singleBHMU v νsq)) := by ring
  calc ((1 / v) * π_v v * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
        (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq))) *
        (√(2 * π) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ)) *
          rexp (((θ + θ₀) / v + α / νsq) ^ 2 / (2 * singleBHMU v νsq) -
            (θ ^ 2 + θ₀ ^ 2) / (2 * v) - α ^ 2 / (2 * νsq)))
      = ((1 / v) * π_v v * √(2 * π) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ))) *
          (rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
            (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq)) *
          rexp (((θ + θ₀) / v + α / νsq) ^ 2 / (2 * singleBHMU v νsq) -
            (θ ^ 2 + θ₀ ^ 2) / (2 * v) - α ^ 2 / (2 * νsq))) := by ring
    _ = ((1 / v) * π_v v * √(2 * π) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ))) *
          (rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - θ ^ 2 / (2 * v) - α ^ 2 / (2 * νsq)) *
          rexp (-(n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) - θ₀ ^ 2 / (2 * v) +
            ((θ + θ₀) / v + α / νsq) ^ 2 / (2 * singleBHMU v νsq))) := by
          rw [← Real.exp_add, hexp, Real.exp_add]
    _ = _ := by ring

private lemma singleBHMProperThetaVKernel_norm_le_abs (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar α : ℝ) {νsq v : ℝ} (hνsq : 0 < νsq) (hv : 0 < v)
    (π_v : ℝ → ℝ) (θ : ℝ) :
    ‖singleBHMProperThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ v‖ ≤
      singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar (fun x ↦ |π_v x|) θ v := by
  let F : ℝ → ℝ → ℝ := fun θ₀ μ ↦
    singleBHMProperJointKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ θ₀ μ v
  let G : ℝ → ℝ → ℝ := fun θ₀ μ ↦
    singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar (fun x ↦ |π_v x|) θ θ₀ μ v
  have hF_le : ∀ θ₀ μ : ℝ, ‖F θ₀ μ‖ ≤ G θ₀ μ := fun θ₀ μ ↦ by
    dsimp [F, G]
    rw [singleBHMProperJointKernel_eq_mul_exp]
    have hexp : rexp (-(μ - α) ^ 2 / (2 * νsq)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have habs : |singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v| =
        singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar (fun x ↦ |π_v x|) θ θ₀ μ v := by
      rw [singleBHMJointKernel_def, singleBHMJointKernel_def, abs_mul,
        abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr hv.le) (Real.exp_pos _).le)]
    calc ‖singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v *
          rexp (-(μ - α) ^ 2 / (2 * νsq))‖
        = |singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v| *
            rexp (-(μ - α) ^ 2 / (2 * νsq)) := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ |singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v| * 1 := by gcongr
      _ = G θ₀ μ := by rw [mul_one]; exact habs
  have hmu_le : ∀ θ₀ : ℝ, ‖∫ μ : ℝ, F θ₀ μ‖ ≤ ∫ μ : ℝ, G θ₀ μ := fun θ₀ ↦ by
    have hF_m : AEStronglyMeasurable (F θ₀) volume :=
      (continuous_singleBHMProperJointKernel_mu n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v
        θ θ₀ v).aestronglyMeasurable
    have hG_i := integrable_singleBHMJointKernel_mu n σsq yBar n₀ σ₀sq y₀Bar
      (fun x ↦ |π_v x|) θ θ₀ hv
    have hF_i : Integrable (F θ₀) := hG_i.mono' hF_m (Eventually.of_forall (hF_le θ₀))
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans
      (integral_mono hF_i.norm hG_i (hF_le θ₀))
  have hθ₀_F : Integrable fun θ₀ : ℝ ↦ ∫ μ : ℝ, F θ₀ μ := by
    refine (integrable_integral_singleBHMJointKernel_mu n σsq yBar n₀ hσ₀sq y₀Bar
      (fun x ↦ |π_v x|) θ hv).mono' ?_ (Eventually.of_forall hmu_le)
    have heq : (fun θ₀ : ℝ ↦ ∫ μ : ℝ, F θ₀ μ) = fun θ₀ : ℝ ↦
        ((1 / v) * π_v v * √(2 * π) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ)) *
          rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - θ ^ 2 / (2 * v) - α ^ 2 / (2 * νsq))) *
          rexp (-(n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) - θ₀ ^ 2 / (2 * v) +
            ((θ + θ₀) / v + α / νsq) ^ 2 / (2 * singleBHMU v νsq)) := by
      ext θ₀; exact integral_singleBHMProperJointKernel_mu_eq n σsq yBar n₀ σ₀sq y₀Bar α hνsq hv
        π_v θ θ₀
    rw [heq]
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have hθ₀_G := integrable_integral_singleBHMJointKernel_mu n σsq yBar n₀ hσ₀sq y₀Bar
    (fun x ↦ |π_v x|) θ hv
  rw [singleBHMProperThetaVKernel_def, singleBHMThetaVKernel_def]
  exact (MeasureTheory.norm_integral_le_integral_norm _).trans
    (integral_mono hθ₀_F.norm hθ₀_G hmu_le)

private lemma singleBHMProperThetaVKernel_norm_le (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar α : ℝ) {νsq : ℝ} (hνsq : 0 < νsq)
    (π_v : ℝ → ℝ) (θ : ℝ) :
    ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)),
      ‖singleBHMProperThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ v‖ ≤
        (2 * π * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) * |π_v v| := by
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_
  have hv_pos : 0 < v := hv
  have h1 := singleBHMProperThetaVKernel_norm_le_abs n σsq yBar n₀ hσ₀sq y₀Bar α hνsq hv_pos π_v θ
  have hf_pos : 0 < singleDiscountMap n₀ σ₀sq v := singleDiscountMap_pos n₀ hσ₀sq hv_pos
  have hf_le : singleDiscountMap n₀ σ₀sq v ≤ 1 := by
    rw [singleDiscountMap_def, div_le_one (add_pos_of_nonneg_of_pos (by positivity) zero_lt_one)]
    linarith [show (0 : ℝ) ≤ 2 * v * (n₀ : ℝ) / σ₀sq by positivity]
  have hsqrt : √(singleDiscountMap n₀ σ₀sq v) ≤ 1 := Real.sqrt_le_one.mpr hf_le
  have hexp2 :
      rexp (-(n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    rw [neg_mul, neg_mul, neg_nonpos]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hf_pos.le) (sq_nonneg _)
  have hexp_split :
      rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
        (n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq)) =
      rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) *
        rexp (-(n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [singleBHMThetaVKernel_eq n σsq yBar n₀ y₀Bar (fun x ↦ |π_v x|) θ hσ₀sq hv_pos,
    hexp_split] at h1
  have hpi_nn : 0 ≤ (2 * π : ℝ) := by positivity
  have hexp1_nn : 0 ≤ rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) := (Real.exp_pos _).le
  have habs_nn : 0 ≤ |π_v v| := abs_nonneg _
  calc ‖singleBHMProperThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ v‖
      ≤ 2 * π * √(singleDiscountMap n₀ σ₀sq v) *
          (rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) *
            rexp (-(n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq))) *
          |π_v v| := h1
    _ ≤ 2 * π * 1 * (rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) * 1) * |π_v v| := by gcongr
    _ = (2 * π * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) * |π_v v| := by ring

private lemma tendsto_singleBHMProperThetaVKernel_atTop (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar α : ℝ) (π_v : ℝ → ℝ) (θ : ℝ) {v : ℝ} (hv : 0 < v) :
    Tendsto (fun νsq : ℝ ↦ singleBHMProperThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ v)
      atTop (𝓝 (singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ v)) := by
  rw [singleBHMThetaVKernel_def]
  simp_rw [singleBHMProperThetaVKernel_def]
  have hinner : ∀ θ₀ : ℝ, Tendsto
      (fun νsq : ℝ ↦ ∫ μ : ℝ, singleBHMProperJointKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v
        θ θ₀ μ v)
      atTop (𝓝 (∫ μ : ℝ, singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v)) := by
    intro θ₀
    refine tendsto_integral_filter_of_dominated_convergence
      (fun μ : ℝ ↦ singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar (fun x ↦ |π_v x|) θ θ₀ μ v)
      (Eventually.of_forall fun νsq ↦ (continuous_singleBHMProperJointKernel_mu n σsq yBar n₀
        σ₀sq y₀Bar α νsq π_v θ θ₀ v).aestronglyMeasurable)
      (eventually_atTop.mpr ⟨1, fun νsq hν ↦ Eventually.of_forall fun μ ↦ by
        have hν_pos : 0 < νsq := by linarith
        rw [singleBHMProperJointKernel_eq_mul_exp]
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : rexp (-(μ - α) ^ 2 / (2 * νsq)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        have habs : |singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v| =
            singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar (fun x ↦ |π_v x|) θ θ₀ μ v := by
          rw [singleBHMJointKernel_def, singleBHMJointKernel_def, abs_mul,
            abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr hv.le) (Real.exp_pos _).le)]
        calc |singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v| *
              rexp (-(μ - α) ^ 2 / (2 * νsq))
            ≤ |singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v| * 1 := by gcongr
          _ = singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar (fun x ↦ |π_v x|) θ θ₀ μ v := by
              rw [mul_one]; exact habs⟩)
      (integrable_singleBHMJointKernel_mu n σsq yBar n₀ σ₀sq y₀Bar (fun x ↦ |π_v x|) θ θ₀ hv)
      (Eventually.of_forall fun μ ↦ by
        simp_rw [singleBHMProperJointKernel_eq_mul_exp]
        have hzero : Tendsto (fun νsq : ℝ ↦ -(μ - α) ^ 2 / (2 * νsq)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
        have hexp := (Real.continuous_exp.tendsto 0).comp hzero
        rw [Real.exp_zero] at hexp
        simpa [mul_one] using tendsto_const_nhds.mul hexp)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun θ₀ : ℝ ↦ ∫ μ : ℝ, singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar (fun x ↦ |π_v x|)
      θ θ₀ μ v)
    (eventually_atTop.mpr ⟨1, fun νsq hν ↦ by
      have hν_pos : 0 < νsq := by linarith
      have heq : (fun θ₀ : ℝ ↦ ∫ μ : ℝ,
            singleBHMProperJointKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ θ₀ μ v) =
          fun θ₀ : ℝ ↦ ((1 / v) * π_v v * √(2 * π) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ)) *
            rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - θ ^ 2 / (2 * v) - α ^ 2 / (2 * νsq))) *
            rexp (-(n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) - θ₀ ^ 2 / (2 * v) +
              ((θ + θ₀) / v + α / νsq) ^ 2 / (2 * singleBHMU v νsq)) := by
        ext θ₀; exact integral_singleBHMProperJointKernel_mu_eq n σsq yBar n₀ σ₀sq y₀Bar α hν_pos
          hv π_v θ θ₀
      rw [heq]
      exact Continuous.aestronglyMeasurable (by fun_prop)⟩)
    (eventually_atTop.mpr ⟨1, fun νsq hν ↦ Eventually.of_forall fun θ₀ ↦ by
      have hν_pos : 0 < νsq := by linarith
      have hG_i := integrable_singleBHMJointKernel_mu n σsq yBar n₀ σ₀sq y₀Bar
        (fun x ↦ |π_v x|) θ θ₀ hv
      have hF_m : AEStronglyMeasurable (fun μ : ℝ ↦
          singleBHMProperJointKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ θ₀ μ v) volume :=
        (continuous_singleBHMProperJointKernel_mu n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v
          θ θ₀ v).aestronglyMeasurable
      have hF_le : ∀ μ : ℝ,
          ‖singleBHMProperJointKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ θ₀ μ v‖ ≤
            singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar (fun x ↦ |π_v x|) θ θ₀ μ v := fun μ ↦ by
        rw [singleBHMProperJointKernel_eq_mul_exp]
        have hexp : rexp (-(μ - α) ^ 2 / (2 * νsq)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        have habs : |singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v| =
            singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar (fun x ↦ |π_v x|) θ θ₀ μ v := by
          rw [singleBHMJointKernel_def, singleBHMJointKernel_def, abs_mul,
            abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr hv.le) (Real.exp_pos _).le)]
        calc ‖singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v *
              rexp (-(μ - α) ^ 2 / (2 * νsq))‖
            = |singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v| *
                rexp (-(μ - α) ^ 2 / (2 * νsq)) := by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          _ ≤ |singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v| * 1 := by gcongr
          _ = singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar (fun x ↦ |π_v x|) θ θ₀ μ v := by
              rw [mul_one]; exact habs
      have hF_i : Integrable (fun μ : ℝ ↦
          singleBHMProperJointKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ θ₀ μ v) :=
        hG_i.mono' hF_m (Eventually.of_forall hF_le)
      exact (MeasureTheory.norm_integral_le_integral_norm _).trans
        (integral_mono hF_i.norm hG_i hF_le)⟩)
    (integrable_integral_singleBHMJointKernel_mu n σsq yBar n₀ hσ₀sq y₀Bar
      (fun x ↦ |π_v x|) θ hv)
    (Eventually.of_forall hinner)

private lemma aestronglyMeasurable_singleBHMProperThetaVKernel (n : ℕ) {σsq : ℝ} (hσsq : 0 < σsq)
    (yBar : ℝ) (n₀ : ℕ) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar α : ℝ) {νsq : ℝ} (hνsq : 0 < νsq)
    {π_v : ℝ → ℝ} (hπ_int : IntegrableOn π_v (Ioi (0 : ℝ))) (θ : ℝ) :
    AEStronglyMeasurable (singleBHMProperThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ)
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hcongr : EqOn (singleBHMProperThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ)
      (fun v ↦ (2 * π / v) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ)) *
        (singleBHMW n₀ σ₀sq v νsq) ^ (-(1 / 2 : ℝ)) *
        rexp (-(n : ℝ) * yBar ^ 2 / (2 * σsq) - (n₀ : ℝ) * y₀Bar ^ 2 / (2 * σ₀sq) -
          α ^ 2 / (2 * νsq) + (α / νsq) ^ 2 / (2 * singleBHMU v νsq) +
          ((n₀ : ℝ) * y₀Bar / σ₀sq + (α / (v * νsq)) / singleBHMU v νsq) ^ 2 /
            (2 * singleBHMW n₀ σ₀sq v νsq)) *
        rexp (-(1 / 2) * (singleBHMA n σsq n₀ σ₀sq v νsq * θ ^ 2 -
          2 * singleBHMB n σsq yBar n₀ σ₀sq y₀Bar α v νsq * θ)) * π_v v)
      (Ioi (0 : ℝ)) := fun v hv ↦ by
    rw [singleBHMProperThetaVKernel_eq n hσsq yBar n₀ hσ₀sq y₀Bar α hνsq hv π_v θ]
    ring
  have hcontU : ContinuousOn (fun v : ℝ ↦ singleBHMU v νsq) (Ioi (0 : ℝ)) := by
    simp_rw [singleBHMU_def]
    refine (continuousOn_const.div continuousOn_id fun v hv ↦ (mem_Ioi.mp hv).ne').add
      continuousOn_const
  have hcontW : ContinuousOn (fun v : ℝ ↦ singleBHMW n₀ σ₀sq v νsq) (Ioi (0 : ℝ)) := by
    simp_rw [singleBHMW_def]
    refine (continuousOn_const.add (continuousOn_const.div continuousOn_id fun v hv ↦
      (mem_Ioi.mp hv).ne')).sub ((continuousOn_const.div (continuousOn_id.pow 2) fun v hv ↦
        (sq_pos_of_pos (mem_Ioi.mp hv)).ne').div hcontU fun v hv ↦
          (singleBHMU_pos (mem_Ioi.mp hv) hνsq).ne')
  have hcontA : ContinuousOn (fun v : ℝ ↦ singleBHMA n σsq n₀ σ₀sq v νsq) (Ioi (0 : ℝ)) := by
    simp_rw [singleBHMA_def]
    have h1 : ContinuousOn (fun v : ℝ ↦ v ^ 2 * singleBHMU v νsq) (Ioi (0 : ℝ)) :=
      (continuousOn_id.pow 2).mul hcontU
    refine ((continuousOn_const.add (continuousOn_const.div continuousOn_id fun v hv ↦
        (mem_Ioi.mp hv).ne')).sub (continuousOn_const.div h1 fun v hv ↦
          (mul_pos (sq_pos_of_pos (mem_Ioi.mp hv)) (singleBHMU_pos hv hνsq)).ne')).sub
      (continuousOn_const.div ((h1.pow 2).mul hcontW) fun v hv ↦
        (mul_pos (sq_pos_of_pos (mul_pos (sq_pos_of_pos (mem_Ioi.mp hv))
          (singleBHMU_pos hv hνsq))) (singleBHMW_pos n₀ hσ₀sq hv hνsq)).ne')
  have hcontB :
      ContinuousOn (fun v : ℝ ↦ singleBHMB n σsq yBar n₀ σ₀sq y₀Bar α v νsq) (Ioi (0 : ℝ)) := by
    simp_rw [singleBHMB_def]
    refine (continuousOn_const.add (continuousOn_const.div
        ((continuousOn_id.mul continuousOn_const).mul hcontU) fun v hv ↦
          (mul_pos (mul_pos (mem_Ioi.mp hv) hνsq) (singleBHMU_pos hv hνsq)).ne')).add
      ((continuousOn_const.add (continuousOn_const.div
          ((continuousOn_id.mul continuousOn_const).mul hcontU) fun v hv ↦
            (mul_pos (mul_pos (mem_Ioi.mp hv) hνsq) (singleBHMU_pos hv hνsq)).ne')).div
        (((continuousOn_id.pow 2).mul hcontU).mul hcontW) fun v hv ↦
          (mul_pos (mul_pos (sq_pos_of_pos (mem_Ioi.mp hv)) (singleBHMU_pos hv hνsq))
            (singleBHMW_pos n₀ hσ₀sq hv hνsq)).ne')
  have hcont_pre : ContinuousOn (fun v : ℝ ↦ (2 * π / v) *
      (singleBHMU v νsq) ^ (-(1 / 2 : ℝ)) * (singleBHMW n₀ σ₀sq v νsq) ^ (-(1 / 2 : ℝ)))
      (Ioi (0 : ℝ)) :=
    ((continuousOn_const.div continuousOn_id fun v hv ↦ (mem_Ioi.mp hv).ne').mul
      (hcontU.rpow_const fun v hv ↦ Or.inl (singleBHMU_pos hv hνsq).ne')).mul
      (hcontW.rpow_const fun v hv ↦ Or.inl (singleBHMW_pos n₀ hσ₀sq hv hνsq).ne')
  have hcont_e1 : ContinuousOn (fun v : ℝ ↦
      rexp (-(n : ℝ) * yBar ^ 2 / (2 * σsq) - (n₀ : ℝ) * y₀Bar ^ 2 / (2 * σ₀sq) -
        α ^ 2 / (2 * νsq) + (α / νsq) ^ 2 / (2 * singleBHMU v νsq) +
        ((n₀ : ℝ) * y₀Bar / σ₀sq + (α / (v * νsq)) / singleBHMU v νsq) ^ 2 /
          (2 * singleBHMW n₀ σ₀sq v νsq))) (Ioi (0 : ℝ)) := by
    have hterm1 : ContinuousOn (fun v : ℝ ↦ (α / νsq) ^ 2 / (2 * singleBHMU v νsq))
        (Ioi (0 : ℝ)) :=
      continuousOn_const.div (continuousOn_const.mul hcontU) fun v hv ↦
        (mul_pos two_pos (singleBHMU_pos hv hνsq)).ne'
    have hnum2 : ContinuousOn (fun v : ℝ ↦
        ((n₀ : ℝ) * y₀Bar / σ₀sq + (α / (v * νsq)) / singleBHMU v νsq) ^ 2) (Ioi (0 : ℝ)) :=
      (continuousOn_const.add ((continuousOn_const.div (continuousOn_id.mul continuousOn_const)
        fun v hv ↦ (mul_pos (mem_Ioi.mp hv) hνsq).ne').div hcontU fun v hv ↦
          (singleBHMU_pos hv hνsq).ne')).pow 2
    have hterm2 : ContinuousOn (fun v : ℝ ↦
        ((n₀ : ℝ) * y₀Bar / σ₀sq + (α / (v * νsq)) / singleBHMU v νsq) ^ 2 /
          (2 * singleBHMW n₀ σ₀sq v νsq)) (Ioi (0 : ℝ)) :=
      hnum2.div (continuousOn_const.mul hcontW) fun v hv ↦
        (mul_pos two_pos (singleBHMW_pos n₀ hσ₀sq hv hνsq)).ne'
    exact ((continuousOn_const.add hterm1).add hterm2).rexp
  have hcont_e2 : ContinuousOn (fun v : ℝ ↦
      rexp (-(1 / 2) * (singleBHMA n σsq n₀ σ₀sq v νsq * θ ^ 2 -
        2 * singleBHMB n σsq yBar n₀ σ₀sq y₀Bar α v νsq * θ))) (Ioi (0 : ℝ)) :=
    (continuousOn_const.mul ((hcontA.mul continuousOn_const).sub
      ((continuousOn_const.mul hcontB).mul continuousOn_const))).rexp
  have hcont_f : ContinuousOn (fun v : ℝ ↦ (2 * π / v) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ)) *
      (singleBHMW n₀ σ₀sq v νsq) ^ (-(1 / 2 : ℝ)) *
      rexp (-(n : ℝ) * yBar ^ 2 / (2 * σsq) - (n₀ : ℝ) * y₀Bar ^ 2 / (2 * σ₀sq) -
        α ^ 2 / (2 * νsq) + (α / νsq) ^ 2 / (2 * singleBHMU v νsq) +
        ((n₀ : ℝ) * y₀Bar / σ₀sq + (α / (v * νsq)) / singleBHMU v νsq) ^ 2 /
          (2 * singleBHMW n₀ σ₀sq v νsq)) *
      rexp (-(1 / 2) * (singleBHMA n σsq n₀ σ₀sq v νsq * θ ^ 2 -
        2 * singleBHMB n σsq yBar n₀ σ₀sq y₀Bar α v νsq * θ))) (Ioi (0 : ℝ)) :=
    (hcont_pre.mul hcont_e1).mul hcont_e2
  exact ((hcont_f.aestronglyMeasurable measurableSet_Ioi).mul hπ_int.aestronglyMeasurable).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ (hcongr hv).symm)

private lemma singleBHMProperMarginalKernel_norm_le {n : ℕ} {σsq : ℝ} (hσsq : 0 < σsq)
    (yBar : ℝ) (n₀ : ℕ) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar α : ℝ) {νsq : ℝ} (hνsq : 0 < νsq)
    {π_v : ℝ → ℝ} (hπ_int : IntegrableOn π_v (Ioi (0 : ℝ))) (θ : ℝ) :
    ‖singleBHMProperMarginalKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ‖ ≤
      (2 * π * ∫ v in Ioi (0 : ℝ), |π_v v|) * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) := by
  rw [singleBHMProperMarginalKernel_def]
  have hint_g : IntegrableOn (fun v ↦ (2 * π * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) *
      |π_v v|) (Ioi (0 : ℝ)) :=
    hπ_int.abs.const_mul _
  have hmeas := aestronglyMeasurable_singleBHMProperThetaVKernel n hσsq yBar n₀ hσ₀sq y₀Bar α
    hνsq hπ_int θ
  have hbound := singleBHMProperThetaVKernel_norm_le n σsq yBar n₀ hσ₀sq y₀Bar α hνsq π_v θ
  have hint : IntegrableOn (singleBHMProperThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ)
      (Ioi (0 : ℝ)) :=
    hint_g.mono' hmeas hbound
  have hmono := (MeasureTheory.norm_integral_le_integral_norm
    (singleBHMProperThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ : ℝ → ℝ)).trans
    (integral_mono_ae hint.norm hint_g hbound)
  calc ‖∫ v in Ioi (0 : ℝ), singleBHMProperThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ v‖
      ≤ ∫ v in Ioi (0 : ℝ),
          (2 * π * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) * |π_v v| := hmono
    _ = (2 * π * ∫ v in Ioi (0 : ℝ), |π_v v|) * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) := by
        rw [integral_const_mul]; ring

private lemma continuous_singleBHMProperMarginalKernel {n : ℕ} {σsq : ℝ} (hσsq : 0 < σsq)
    (yBar : ℝ) (n₀ : ℕ) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar α : ℝ) {νsq : ℝ} (hνsq : 0 < νsq)
    {π_v : ℝ → ℝ} (hπ_int : IntegrableOn π_v (Ioi (0 : ℝ))) :
    Continuous (singleBHMProperMarginalKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v) := by
  rw [show singleBHMProperMarginalKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v = fun θ ↦
      ∫ v in Ioi (0 : ℝ), singleBHMProperThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ v from
    funext (singleBHMProperMarginalKernel_def n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v)]
  refine continuous_of_dominated (bound := fun v ↦ 2 * π * |π_v v|)
    (aestronglyMeasurable_singleBHMProperThetaVKernel n hσsq yBar n₀ hσ₀sq y₀Bar α hνsq hπ_int)
    ?_ (hπ_int.abs.const_mul (2 * π)) ?_
  · intro θ
    filter_upwards [singleBHMProperThetaVKernel_norm_le n σsq yBar n₀ hσ₀sq y₀Bar α hνsq π_v θ]
      with v hv
    have hexp1 : rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      rw [neg_mul, neg_nonpos]; positivity
    calc ‖singleBHMProperThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ v‖
        ≤ (2 * π * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) * |π_v v| := hv
      _ ≤ (2 * π * 1) * |π_v v| := by gcongr
      _ = 2 * π * |π_v v| := by ring
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_
    have hv_pos : 0 < v := hv
    have heq : (fun θ : ℝ ↦ singleBHMProperThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ v) =
        fun θ : ℝ ↦ (2 * π / v) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ)) *
          (singleBHMW n₀ σ₀sq v νsq) ^ (-(1 / 2 : ℝ)) * π_v v *
          rexp (-(n : ℝ) * yBar ^ 2 / (2 * σsq) - (n₀ : ℝ) * y₀Bar ^ 2 / (2 * σ₀sq) -
            α ^ 2 / (2 * νsq) + (α / νsq) ^ 2 / (2 * singleBHMU v νsq) +
            ((n₀ : ℝ) * y₀Bar / σ₀sq + (α / (v * νsq)) / singleBHMU v νsq) ^ 2 /
              (2 * singleBHMW n₀ σ₀sq v νsq)) *
          rexp (-(1 / 2) * (singleBHMA n σsq n₀ σ₀sq v νsq * θ ^ 2 -
            2 * singleBHMB n σsq yBar n₀ σ₀sq y₀Bar α v νsq * θ)) := by
      ext θ
      exact singleBHMProperThetaVKernel_eq n hσsq yBar n₀ hσ₀sq y₀Bar α hνsq hv_pos π_v θ
    rw [heq]; fun_prop

theorem tendsto_singleBHMProperMarginalKernel_atTop (n : ℕ) {σsq : ℝ} (hσsq : 0 < σsq)
    (yBar : ℝ) (n₀ : ℕ) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar α : ℝ)
    {π_v : ℝ → ℝ} (hπ_int : IntegrableOn π_v (Ioi (0 : ℝ))) (θ : ℝ) :
    Tendsto (fun νsq : ℝ ↦ singleBHMProperMarginalKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ)
      atTop (𝓝 (singleBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ)) := by
  simp_rw [singleBHMProperMarginalKernel_def, singleBHMMarginalPosteriorKernel_def]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v ↦ (2 * π * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) * |π_v v|)
    (eventually_atTop.mpr ⟨1, fun νsq hν ↦
      aestronglyMeasurable_singleBHMProperThetaVKernel n hσsq yBar n₀ hσ₀sq y₀Bar α
        (by linarith) hπ_int θ⟩)
    (eventually_atTop.mpr ⟨1, fun νsq hν ↦
      singleBHMProperThetaVKernel_norm_le n σsq yBar n₀ hσ₀sq y₀Bar α (by linarith) π_v θ⟩)
    (hπ_int.abs.const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦
      tendsto_singleBHMProperThetaVKernel_atTop n σsq yBar n₀ hσ₀sq y₀Bar α π_v θ hv)

/-- Flat-hyperprior limit (`ν² → ∞`) of the proper-hyperprior single-dataset BHM marginal
posterior (`\label{post_bhm}`) to `singleBHMMarginalPosterior`. -/
theorem tendsto_singleBHMProperMarginalPosterior_atTop {n : ℕ} (hn : n ≠ 0)
    {σsq : ℝ} (hσsq : 0 < σsq) (yBar : ℝ) (n₀ : ℕ) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq)
    (y₀Bar α : ℝ) {π_v : ℝ → ℝ} (hπ_int : IntegrableOn π_v (Ioi (0 : ℝ)))
    (hπ_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v) (hπ_pos : 0 < ∫ v in Ioi (0 : ℝ), π_v v) (θ : ℝ) :
    Tendsto (fun νsq : ℝ ↦ singleBHMProperMarginalPosterior n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ)
      atTop (𝓝 (singleBHMMarginalPosterior n σsq yBar n₀ σ₀sq y₀Bar π_v θ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hdom : Integrable (fun θ' : ℝ ↦ (2 * π * ∫ v in Ioi (0 : ℝ), |π_v v|) *
      rexp (-(n : ℝ) * (yBar - θ') ^ 2 / (2 * σsq))) := by
    refine Integrable.const_mul ?_ _
    have hrew : (fun θ' : ℝ ↦ rexp (-(n : ℝ) * (yBar - θ') ^ 2 / (2 * σsq))) =
        fun θ' : ℝ ↦ rexp (-((n : ℝ) / (2 * σsq)) * (θ' - yBar) ^ 2) := by
      ext θ'; congr 1; ring
    rw [hrew]
    exact (integrable_exp_neg_mul_sq (div_pos hn_pos (by positivity))).comp_sub_right yBar
  have hden_lim : Tendsto (fun νsq : ℝ ↦
        ∫ θ' : ℝ, singleBHMProperMarginalKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ')
      atTop (𝓝 (∫ θ' : ℝ, singleBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ')) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun θ' : ℝ ↦ (2 * π * ∫ v in Ioi (0 : ℝ), |π_v v|) *
        rexp (-(n : ℝ) * (yBar - θ') ^ 2 / (2 * σsq)))
      (eventually_atTop.mpr ⟨1, fun νsq hν ↦
        (continuous_singleBHMProperMarginalKernel hσsq yBar n₀ hσ₀sq y₀Bar α (by linarith)
          hπ_int).aestronglyMeasurable⟩)
      (eventually_atTop.mpr ⟨1, fun νsq hν ↦ Eventually.of_forall fun θ' ↦
        singleBHMProperMarginalKernel_norm_le hσsq yBar n₀ hσ₀sq y₀Bar α (by linarith) hπ_int θ'⟩)
      hdom
      (Eventually.of_forall fun θ' ↦
        tendsto_singleBHMProperMarginalKernel_atTop n hσsq yBar n₀ hσ₀sq y₀Bar α hπ_int θ')
  have hZ := (integral_singleBHMMarginalPosteriorKernel_pos hn hσsq yBar n₀ hσ₀sq y₀Bar
    hπ_int hπ_nn hπ_pos).ne'
  simp_rw [singleBHMProperMarginalPosterior_def, singleBHMMarginalPosterior_def]
  exact (tendsto_singleBHMProperMarginalKernel_atTop n hσsq yBar n₀ hσ₀sq y₀Bar α hπ_int θ).div
    hden_lim hZ

private lemma single_prior_a0_props_of_prior_v {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {π_a₀ π_v : ℝ → ℝ} (hπ_int : IntegrableOn π_v (Ioi (0 : ℝ)))
    (hπ_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v) (hπ_pos : 0 < ∫ v in Ioi (0 : ℝ), π_v v)
    {c : ℝ} (hc : 0 < c)
    (hπ : ∀ v > 0, π_v v = c * singleInducedPriorV n₀ (σ₀ ^ 2) π_a₀ v) :
    IntegrableOn π_a₀ (Ioo (0 : ℝ) 1) ∧ (∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_a₀ a₀) ∧
      0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀ := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  have hσ₀sq : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ₀
  have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (singleDiscountMap n₀ (σ₀ ^ 2))
      (-singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v) (Ioi (0 : ℝ)) v :=
    fun v hv ↦ (hasDerivAt_singleDiscountMap n₀ hσ₀sq hv).hasDerivWithinAt
  have hinj : InjOn (singleDiscountMap n₀ (σ₀ ^ 2)) (Ioi (0 : ℝ)) :=
    (singleDiscountMap_bijOn hn₀ hσ₀sq).injOn
  have hpull_eq : ∀ v ∈ Ioi (0 : ℝ),
      |-singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v| • π_a₀ (singleDiscountMap n₀ (σ₀ ^ 2) v) =
        ((2 * (n₀ : ℝ) / σ₀ ^ 2) / c) * π_v v := fun v hv ↦ by
    have hv_pos : 0 < v := hv
    have habs_nn : 0 ≤ singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v := by
      rw [singleDiscountAbsDeriv_def, singleDiscountJacobianFactor_def]; positivity
    rw [abs_neg, abs_of_nonneg habs_nn, smul_eq_mul, singleDiscountAbsDeriv_def,
      hπ v hv_pos, singleInducedPriorV_def]
    have hc' : c ≠ 0 := hc.ne'
    field_simp
  refine ⟨?_, fun a₀ ha₀ ↦ ?_, ?_⟩
  · rw [← image_singleDiscountMap_Ioi hn₀ hσ₀sq]
    refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
      π_a₀).mpr ?_
    have hmul_int : IntegrableOn (fun v ↦ ((2 * (n₀ : ℝ) / σ₀ ^ 2) / c) * π_v v)
        (Ioi (0 : ℝ)) :=
      hπ_int.const_mul ((2 * (n₀ : ℝ) / σ₀ ^ 2) / c)
    exact hmul_int.congr_fun (fun v hv ↦ (hpull_eq v hv).symm) measurableSet_Ioi
  · have hv_pos : 0 < singleDiscountMapInv n₀ (σ₀ ^ 2) a₀ :=
      singleDiscountMapInv_pos hn₀ hσ₀sq ha₀
    have heq := hπ _ hv_pos
    rw [singleInducedPriorV_def, singleDiscountMap_singleDiscountMapInv hn₀ hσ₀sq ha₀] at heq
    have hden_pos : 0 < 2 * singleDiscountMapInv n₀ (σ₀ ^ 2) a₀ * (n₀ : ℝ) / σ₀ ^ 2 + 1 :=
      add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
    have hjac_pos : 0 < singleDiscountJacobianFactor n₀ (σ₀ ^ 2)
        (singleDiscountMapInv n₀ (σ₀ ^ 2) a₀) := by
      rw [singleDiscountJacobianFactor_def]; exact zpow_pos hden_pos (-2)
    have hdiv : 0 ≤ π_v (singleDiscountMapInv n₀ (σ₀ ^ 2) a₀) /
        (c * singleDiscountJacobianFactor n₀ (σ₀ ^ 2)
          (singleDiscountMapInv n₀ (σ₀ ^ 2) a₀)) :=
      div_nonneg (hπ_nn _ hv_pos) (mul_pos hc hjac_pos).le
    rwa [heq, ← mul_assoc, mul_div_cancel_left₀ _ (mul_pos hc hjac_pos).ne'] at hdiv
  · rw [← image_singleDiscountMap_Ioi hn₀ hσ₀sq,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj π_a₀,
      setIntegral_congr_fun measurableSet_Ioi hpull_eq, integral_const_mul]
    exact mul_pos (by positivity) hπ_pos

/-- Flat-hyperprior limit (`ν² → ∞`) linking the proper-hyperprior BHM marginal posterior directly
to the NPP marginal posterior under the prior-matching condition of **Theorem 2.1**. -/
theorem tendsto_singleBHMProperMarginalPosterior_eq_singleNPP_atTop {n n₀ : ℕ}
    (hn : n ≠ 0) (hn₀ : n₀ ≠ 0) (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq)
    (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (α : ℝ)
    {π_a₀ π_v : ℝ → ℝ} (hπ_int : IntegrableOn π_v (Ioi (0 : ℝ)))
    (hπ_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v) (hπ_pos : 0 < ∫ v in Ioi (0 : ℝ), π_v v)
    {c : ℝ} (hc : 0 < c)
    (hπ : ∀ v > 0, π_v v = c * singleInducedPriorV n₀ (σ₀ ^ 2) π_a₀ v) (θ : ℝ) :
    Tendsto (fun νsq : ℝ ↦ singleBHMProperMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2)
        (sampleMean y₀) α νsq π_v θ)
      atTop (𝓝 (singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ)) := by
  have hσ₀sq : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ₀
  obtain ⟨hπa_int, hπa_nn, hπa_pos⟩ :=
    single_prior_a0_props_of_prior_v hn₀ hσ₀ hπ_int hπ_nn hπ_pos hc hπ
  rw [(singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_const hn hn₀ y hσsq y₀ hσ₀
    π_a₀ π_v hc hπa_int hπa_nn hπa_pos hπ).1 θ]
  exact tendsto_singleBHMProperMarginalPosterior_atTop hn hσsq (sampleMean y) n₀ hσ₀sq
    (sampleMean y₀) α hπ_int hπ_nn hπ_pos θ

private lemma singleBHMA_sub_singleBHMB_symm_pos {v νsq : ℝ} (hv : 0 < v) (hνsq : 0 < νsq) :
    0 < singleBHMA 1 1 1 1 v νsq - singleBHMB 1 1 1 1 1 1 0 v νsq := by
  have hU := singleBHMU_pos hv hνsq
  have hW := singleBHMW_pos 1 one_pos hv hνsq
  have hv' : v ≠ 0 := hv.ne'
  have hν' : νsq ≠ 0 := hνsq.ne'
  have hU' : singleBHMU v νsq ≠ 0 := hU.ne'
  let P : ℝ := v ^ 2 * singleBHMU v νsq
  let d : ℝ := 1 / v - 1 / P
  have hP : 0 < P := mul_pos (sq_pos_of_pos hv) hU
  have hdP : d * P = 1 + v / νsq := by
    dsimp [d, P]; rw [singleBHMU_def] at hU' ⊢; field_simp; ring
  have hW_eq : singleBHMW 1 1 v νsq = 1 + d := by
    dsimp [d, P]; rw [singleBHMW_def, Nat.cast_one, div_one, div_div]; ring
  have hden : 0 < P ^ 2 * singleBHMW 1 1 v νsq := mul_pos (sq_pos_of_pos hP) hW
  have hdiff : singleBHMA 1 1 1 1 v νsq - singleBHMB 1 1 1 1 1 1 0 v νsq =
      d - (P + 1) / (P ^ 2 * singleBHMW 1 1 v νsq) := by
    rw [singleBHMA_def, singleBHMB_def]
    simp only [Nat.cast_one, mul_one, div_one, zero_div, add_zero, one_div]
    dsimp [d, P]
    have hP' : v ^ 2 * singleBHMU v νsq ≠ 0 := hP.ne'
    have hW' : singleBHMW 1 1 v νsq ≠ 0 := hW.ne'
    field_simp
    ring
  rw [hdiff, lt_sub_iff_add_lt, zero_add, div_lt_iff₀ hden, ← sub_pos]
  have hnum : d * (P ^ 2 * singleBHMW 1 1 v νsq) - (P + 1) =
      (v / νsq) * (P + 2 + v / νsq) := by
    rw [hW_eq]
    calc d * (P ^ 2 * (1 + d)) - (P + 1)
        = (d * P) * (P + d * P) - (P + 1) := by ring
      _ = (1 + v / νsq) * (P + (1 + v / νsq)) - (P + 1) := by rw [hdP]
      _ = (v / νsq) * (P + 2 + v / νsq) := by ring
  rw [hnum]
  exact mul_pos (div_pos hv hνsq) (by linarith [div_pos hv hνsq])

private lemma singleBHMProperMarginalPosterior_zero_symm_lt
    {νsq : ℝ} (hνsq : 0 < νsq) {π_v : ℝ → ℝ}
    (hπv_int : IntegrableOn π_v (Ioi (0 : ℝ)))
    (hπv_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v)
    (hπv_pos : 0 < ∫ v in Ioi (0 : ℝ), π_v v) :
    singleBHMProperMarginalPosterior 1 1 1 1 1 1 0 νsq π_v 2 <
      singleBHMProperMarginalPosterior 1 1 1 1 1 1 0 νsq π_v 0 := by
  have hm₀ := aestronglyMeasurable_singleBHMProperThetaVKernel 1 one_pos 1 1 one_pos 1 0
    hνsq hπv_int 0
  have hm₂ := aestronglyMeasurable_singleBHMProperThetaVKernel 1 one_pos 1 1 one_pos 1 0
    hνsq hπv_int 2
  have hnorm₀ := singleBHMProperThetaVKernel_norm_le 1 1 1 1 one_pos 1 0 hνsq π_v 0
  have hnorm₂ := singleBHMProperThetaVKernel_norm_le 1 1 1 1 one_pos 1 0 hνsq π_v 2
  have hi₀ : IntegrableOn (singleBHMProperThetaVKernel 1 1 1 1 1 1 0 νsq π_v 0) (Ioi 0) :=
    (hπv_int.abs.const_mul _).mono' hm₀ hnorm₀
  have hi₂ : IntegrableOn (singleBHMProperThetaVKernel 1 1 1 1 1 1 0 νsq π_v 2) (Ioi 0) :=
    (hπv_int.abs.const_mul _).mono' hm₂ hnorm₂
  have hdiff_nn : ∀ v ∈ Ioi (0 : ℝ),
      0 ≤ singleBHMProperThetaVKernel 1 1 1 1 1 1 0 νsq π_v 0 v -
        singleBHMProperThetaVKernel 1 1 1 1 1 1 0 νsq π_v 2 v := by
    intro v hv
    have hv_pos : 0 < v := hv
    rw [singleBHMProperThetaVKernel_eq 1 one_pos 1 1 one_pos 1 0 hνsq hv_pos π_v 0,
      singleBHMProperThetaVKernel_eq 1 one_pos 1 1 one_pos 1 0 hνsq hv_pos π_v 2]
    have hU := singleBHMU_pos hv_pos hνsq
    have hW := singleBHMW_pos 1 one_pos hv_pos hνsq
    have hexp_lt :
        rexp (-(1 / 2) * (singleBHMA 1 1 1 1 v νsq * 2 ^ 2 -
          2 * singleBHMB 1 1 1 1 1 1 0 v νsq * 2)) <
        rexp (-(1 / 2) * (singleBHMA 1 1 1 1 v νsq * 0 ^ 2 -
          2 * singleBHMB 1 1 1 1 1 1 0 v νsq * 0)) := by
      rw [Real.exp_lt_exp]
      linarith [singleBHMA_sub_singleBHMB_symm_pos hv_pos hνsq]
    have hfac_nn : 0 ≤ (2 * π / v) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ)) *
        (singleBHMW 1 1 v νsq) ^ (-(1 / 2 : ℝ)) * π_v v *
        rexp (-(1 : ℝ) * 1 ^ 2 / (2 * 1) - (1 : ℝ) * 1 ^ 2 / (2 * 1) -
          0 ^ 2 / (2 * νsq) + (0 / νsq) ^ 2 / (2 * singleBHMU v νsq) +
          ((1 : ℝ) * 1 / 1 + (0 / (v * νsq)) / singleBHMU v νsq) ^ 2 /
            (2 * singleBHMW 1 1 v νsq)) := by
      have hπv := hπv_nn v hv
      positivity
    nlinarith [hexp_lt, hfac_nn]
  have hI_pos : 0 < ∫ v in Ioi (0 : ℝ),
      (singleBHMProperThetaVKernel 1 1 1 1 1 1 0 νsq π_v 0 v -
        singleBHMProperThetaVKernel 1 1 1 1 1 1 0 νsq π_v 2 v) := by
    refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioi hdiff_nn) ?_
    intro hzero
    have hae_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun v ↦ singleBHMProperThetaVKernel 1 1 1 1 1 1 0 νsq π_v 0 v -
          singleBHMProperThetaVKernel 1 1 1 1 1 1 0 νsq π_v 2 v :=
      ae_restrict_of_forall_mem measurableSet_Ioi hdiff_nn
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hae_nn (hi₀.sub hi₂)).mp hzero.symm
    have hae_pi : ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)), π_v v = 0 := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with v hv_eq hv_mem
      have hv_pos : 0 < v := hv_mem
      rw [Pi.zero_apply,
        singleBHMProperThetaVKernel_eq 1 one_pos 1 1 one_pos 1 0 hνsq hv_pos π_v 0,
        singleBHMProperThetaVKernel_eq 1 one_pos 1 1 one_pos 1 0 hνsq hv_pos π_v 2] at hv_eq
      have hU := singleBHMU_pos hv_pos hνsq
      have hW := singleBHMW_pos 1 one_pos hv_pos hνsq
      have hexp_lt :
          rexp (-(1 / 2) * (singleBHMA 1 1 1 1 v νsq * 2 ^ 2 -
            2 * singleBHMB 1 1 1 1 1 1 0 v νsq * 2)) <
          rexp (-(1 / 2) * (singleBHMA 1 1 1 1 v νsq * 0 ^ 2 -
            2 * singleBHMB 1 1 1 1 1 1 0 v νsq * 0)) := by
        rw [Real.exp_lt_exp]
        linarith [singleBHMA_sub_singleBHMB_symm_pos hv_pos hνsq]
      have hC_pos : 0 < (2 * π / v) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ)) *
          (singleBHMW 1 1 v νsq) ^ (-(1 / 2 : ℝ)) *
          rexp (-(1 : ℝ) * 1 ^ 2 / (2 * 1) - (1 : ℝ) * 1 ^ 2 / (2 * 1) -
            0 ^ 2 / (2 * νsq) + (0 / νsq) ^ 2 / (2 * singleBHMU v νsq) +
            ((1 : ℝ) * 1 / 1 + (0 / (v * νsq)) / singleBHMU v νsq) ^ 2 /
              (2 * singleBHMW 1 1 v νsq)) := by positivity
      have hprod : ((2 * π / v) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ)) *
          (singleBHMW 1 1 v νsq) ^ (-(1 / 2 : ℝ)) *
          rexp (-(1 : ℝ) * 1 ^ 2 / (2 * 1) - (1 : ℝ) * 1 ^ 2 / (2 * 1) -
            0 ^ 2 / (2 * νsq) + (0 / νsq) ^ 2 / (2 * singleBHMU v νsq) +
            ((1 : ℝ) * 1 / 1 + (0 / (v * νsq)) / singleBHMU v νsq) ^ 2 /
              (2 * singleBHMW 1 1 v νsq)) *
          (rexp (-(1 / 2) * (singleBHMA 1 1 1 1 v νsq * 0 ^ 2 -
            2 * singleBHMB 1 1 1 1 1 1 0 v νsq * 0)) -
           rexp (-(1 / 2) * (singleBHMA 1 1 1 1 v νsq * 2 ^ 2 -
            2 * singleBHMB 1 1 1 1 1 1 0 v νsq * 2)))) * π_v v = 0 := by
        simp only [Nat.cast_one] at hv_eq
        linear_combination hv_eq
      exact (mul_eq_zero.mp hprod).resolve_left (mul_pos hC_pos (sub_pos.mpr hexp_lt)).ne'
    linarith [integral_eq_zero_of_ae hae_pi]
  have hK_lt : singleBHMProperMarginalKernel 1 1 1 1 1 1 0 νsq π_v 2 <
      singleBHMProperMarginalKernel 1 1 1 1 1 1 0 νsq π_v 0 := by
    rw [singleBHMProperMarginalKernel_def, singleBHMProperMarginalKernel_def]
    linarith [integral_sub hi₀ hi₂]
  have hZ_pos : 0 < ∫ θ' : ℝ, singleBHMProperMarginalKernel 1 1 1 1 1 1 0 νsq π_v θ' := by
    have hcont := continuous_singleBHMProperMarginalKernel (n := 1) one_pos 1 1 one_pos 1 0
      hνsq hπv_int
    have hint_Z : Integrable (singleBHMProperMarginalKernel 1 1 1 1 1 1 0 νsq π_v) := by
      have hdom : Integrable (fun θ' : ℝ ↦ (2 * π * ∫ v in Ioi (0 : ℝ), |π_v v|) *
          rexp (-(1 : ℝ) * (1 - θ') ^ 2 / (2 * 1))) := by
        refine Integrable.const_mul ?_ _
        have hrew : (fun θ' : ℝ ↦ rexp (-(1 : ℝ) * (1 - θ') ^ 2 / (2 * 1))) =
            fun θ' : ℝ ↦ rexp (-((1 : ℝ) / 2) * (θ' - 1) ^ 2) := by ext θ'; congr 1; ring
        rw [hrew]; exact (integrable_exp_neg_mul_sq one_half_pos).comp_sub_right 1
      exact hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun θ' ↦ by
        simpa using singleBHMProperMarginalKernel_norm_le (n := 1) one_pos 1 1 one_pos 1 0 hνsq
          hπv_int θ')
    have hK_nn : ∀ θ' : ℝ, 0 ≤ singleBHMProperMarginalKernel 1 1 1 1 1 1 0 νsq π_v θ' := fun θ' ↦ by
      rw [singleBHMProperMarginalKernel_def]
      refine setIntegral_nonneg measurableSet_Ioi fun v hv ↦ ?_
      have hv_pos : 0 < v := hv
      rw [singleBHMProperThetaVKernel_eq 1 one_pos 1 1 one_pos 1 0 hνsq hv_pos π_v θ']
      have hU := singleBHMU_pos hv_pos hνsq
      have hW := singleBHMW_pos 1 one_pos hv_pos hνsq
      have hπv := hπv_nn v hv
      positivity
    have hK0_pos : 0 < singleBHMProperMarginalKernel 1 1 1 1 1 1 0 νsq π_v 0 := by
      have hK2_nn := hK_nn 2
      linarith
    exact integral_pos_of_integrable_nonneg_ne_zero hcont hint_Z hK_nn hK0_pos.ne'
  rw [singleBHMProperMarginalPosterior_def, singleBHMProperMarginalPosterior_def]
  exact div_lt_div_of_pos_right hK_lt hZ_pos

/-- Necessity of the flat-hyperprior limit (`ν² → ∞`) in **Theorem 2.1**: for ANY hyperprior
mean `α : ℝ` and ANY finite hyperprior variance `ν² > 0`, on the unit data `y = ![α + 1]`,
`y₀ = ![α + 1]`, `σ² = σ₀² = 1`, and ANY priors `π_a₀` and proper non-trivial `π_v`, the NPP
marginal posterior satisfies `π_NPP(α + 2) = π_NPP(α)` by symmetry, whereas the proper-hyperprior
BHM shrinks toward `α` so `π_BHM(α + 2) < π_BHM(α)`. -/
theorem singleBHMProperMarginalPosterior_ne_singleNPPMarginalPosterior_of_finite_nuSq
    (α : ℝ) {νsq : ℝ} (hνsq : 0 < νsq) {π_a₀ π_v : ℝ → ℝ}
    (hπv_int : IntegrableOn π_v (Ioi (0 : ℝ)))
    (hπv_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v)
    (hπv_pos : 0 < ∫ v in Ioi (0 : ℝ), π_v v) :
    let y : Fin 1 → ℝ := fun _ ↦ α + 1
    let y₀ : Fin 1 → ℝ := fun _ ↦ α + 1
    ∃ θ : ℝ,
      singleBHMProperMarginalPosterior 1 1 (sampleMean y) 1 1 (sampleMean y₀) α νsq π_v θ ≠
        singleNPPMarginalPosterior y 1 y₀ 1 π_a₀ θ := by
  intro y y₀
  have hy_mean : sampleMean y = α + 1 := by simp [y, sampleMean_apply]
  have hnpp_eq : singleNPPMarginalPosterior y 1 y₀ 1 π_a₀ (α + 2) =
      singleNPPMarginalPosterior y 1 y₀ 1 π_a₀ α := by
    have hkern_eq : singleNPPMarginalPosteriorKernel y 1 y₀ 1 π_a₀ (α + 2) =
        singleNPPMarginalPosteriorKernel y 1 y₀ 1 π_a₀ α := by
      rw [singleNPPMarginalPosteriorKernel_def, singleNPPMarginalPosteriorKernel_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun a₀ _ ↦ ?_
      rw [singleNPPJointPosteriorKernel_def, singleNPPJointPosteriorKernel_def,
        singleNPPJointPriorKernel_def, singleNPPJointPriorKernel_def,
        currentNormalLikelihood_def, currentNormalLikelihood_def,
        singleHistDiscountedLikelihood_def, singleHistDiscountedLikelihood_def]
      have hy : y₀ = y := rfl
      have hss_y : sumSqSub y (α + 2) = sumSqSub y α := by simp [sumSqSub_def, y]; ring
      rw [hy, hss_y]
    rw [singleNPPMarginalPosterior_def, singleNPPMarginalPosterior_def, hkern_eq]
  have htv_shift : ∀ θ' v : ℝ,
      singleBHMProperThetaVKernel 1 1 (α + 1) 1 1 (α + 1) α νsq π_v (α + θ') v =
        singleBHMProperThetaVKernel 1 1 1 1 1 1 0 νsq π_v θ' v := fun θ' v ↦ by
    rw [singleBHMProperThetaVKernel_def, singleBHMProperThetaVKernel_def,
      ← MeasureTheory.integral_add_left_eq_self (fun θ₀ : ℝ ↦
        ∫ μ : ℝ, singleBHMProperJointKernel 1 1 (α + 1) 1 1 (α + 1) α νsq π_v
          (α + θ') θ₀ μ v) α]
    refine integral_congr_ae (Eventually.of_forall fun θ₀ ↦ ?_)
    dsimp only
    rw [← MeasureTheory.integral_add_left_eq_self (fun μ : ℝ ↦
      singleBHMProperJointKernel 1 1 (α + 1) 1 1 (α + 1) α νsq π_v
        (α + θ') (α + θ₀) μ v) α]
    refine integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
    simp only [singleBHMProperJointKernel_def, add_sub_add_left_eq_sub, add_sub_cancel_left,
      sub_zero]
  have hmk_shift : ∀ θ' : ℝ,
      singleBHMProperMarginalKernel 1 1 (α + 1) 1 1 (α + 1) α νsq π_v (α + θ') =
        singleBHMProperMarginalKernel 1 1 1 1 1 1 0 νsq π_v θ' := fun θ' ↦ by
    simp_rw [singleBHMProperMarginalKernel_def, htv_shift θ']
  have hZ_shift :
      (∫ θ'' : ℝ, singleBHMProperMarginalKernel 1 1 (α + 1) 1 1 (α + 1) α νsq π_v θ'') =
        ∫ θ'' : ℝ, singleBHMProperMarginalKernel 1 1 1 1 1 1 0 νsq π_v θ'' := by
    rw [← MeasureTheory.integral_add_left_eq_self
      (singleBHMProperMarginalKernel 1 1 (α + 1) 1 1 (α + 1) α νsq π_v) α]
    simp_rw [hmk_shift]
  have hP_lt :
      singleBHMProperMarginalPosterior 1 1 (sampleMean y) 1 1 (sampleMean y₀) α νsq π_v (α + 2) <
        singleBHMProperMarginalPosterior 1 1 (sampleMean y) 1 1 (sampleMean y₀) α νsq π_v α := by
    rw [hy_mean]
    have hα0 : singleBHMProperMarginalPosterior 1 1 (α + 1) 1 1 (α + 1) α νsq π_v α =
        singleBHMProperMarginalPosterior 1 1 1 1 1 1 0 νsq π_v 0 := by
      rw [singleBHMProperMarginalPosterior_def, singleBHMProperMarginalPosterior_def,
        ← hmk_shift 0, add_zero, hZ_shift]
    have hα2 : singleBHMProperMarginalPosterior 1 1 (α + 1) 1 1 (α + 1) α νsq π_v (α + 2) =
        singleBHMProperMarginalPosterior 1 1 1 1 1 1 0 νsq π_v 2 := by
      rw [singleBHMProperMarginalPosterior_def, singleBHMProperMarginalPosterior_def,
        hmk_shift 2, hZ_shift]
    rw [hα2, hα0]
    exact singleBHMProperMarginalPosterior_zero_symm_lt hνsq hπv_int hπv_nn hπv_pos
  by_contra hAll
  push Not at hAll
  linarith [hP_lt, hnpp_eq, hAll (α + 2), hAll α]

/-! ### Part 2: Converse and Full Equivalence of Theorem 2.1 (`\label{single}`) -/

private lemma singleNPPMarginalPosteriorKernel_eq_mul_laplace {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0)
    (y : Fin n → ℝ) (σsq : ℝ) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (π_a₀ : ℝ → ℝ) (θ : ℝ) :
    singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀ θ =
      (rexp (-(sumSq y - (n : ℝ) * sampleMean y ^ 2) / (2 * σsq)) *
        (√(2 * π * σ₀ ^ 2 / (n₀ : ℝ)))⁻¹) *
        rexp (-(n : ℝ) * (sampleMean y - θ) ^ 2 / (2 * σsq)) *
        ∫ a₀ in Ioo (0 : ℝ) 1,
          rexp (-((n₀ : ℝ) * (sampleMean y₀ - θ) ^ 2 / (2 * σ₀ ^ 2)) * a₀) *
            (√a₀ * π_a₀ a₀) := by
  rw [singleNPPMarginalPosteriorKernel_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun a₀ ha₀ ↦ ?_
  rw [singleNPPJointPosteriorKernel_def, currentNormalLikelihood_def,
    sumSqSub_eq_Centered_add_sq hn y θ, singleNPPJointPriorKernel_div_eq hn₀ y₀ hσ₀ π_a₀ θ ha₀.1]
  have hexp : -(1 / (2 * σsq)) *
        ((sumSq y - (n : ℝ) * sampleMean y ^ 2) + (n : ℝ) * (sampleMean y - θ) ^ 2) =
      (-(sumSq y - (n : ℝ) * sampleMean y ^ 2) / (2 * σsq)) +
        (-(n : ℝ) * (sampleMean y - θ) ^ 2 / (2 * σsq)) := by ring
  rw [hexp, Real.exp_add]
  have hexp2 : -(n₀ : ℝ) * a₀ * (sampleMean y₀ - θ) ^ 2 / (2 * σ₀ ^ 2) =
      -((n₀ : ℝ) * (sampleMean y₀ - θ) ^ 2 / (2 * σ₀ ^ 2)) * a₀ := by ring
  rw [hexp2]
  ring

private lemma singleBHMMarginalPosteriorKernel_eq_mul_laplace (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar : ℝ) (π_v : ℝ → ℝ) (θ : ℝ) :
    singleBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ =
      (2 * π) * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) *
        ∫ v in Ioi (0 : ℝ),
          rexp (-((n₀ : ℝ) * (y₀Bar - θ) ^ 2 / (2 * σ₀sq)) * singleDiscountMap n₀ σ₀sq v) *
            (√(singleDiscountMap n₀ σ₀sq v) * π_v v) := by
  rw [singleBHMMarginalPosteriorKernel_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have hv_pos : 0 < v := hv
  rw [singleBHMThetaVKernel_eq n σsq yBar n₀ y₀Bar π_v θ hσ₀sq hv_pos]
  have hexp :
      -(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
        (n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq) =
      (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) +
        (-((n₀ : ℝ) * (y₀Bar - θ) ^ 2 / (2 * σ₀sq)) * singleDiscountMap n₀ σ₀sq v) := by ring
  rw [hexp, Real.exp_add]
  ring

private lemma measurable_singleDiscountMap (n₀ : ℕ) (σ₀sq : ℝ) :
    Measurable (singleDiscountMap n₀ σ₀sq) := by
  have hfun : singleDiscountMap n₀ σ₀sq = fun v ↦ 1 / (2 * v * (n₀ : ℝ) / σ₀sq + 1) :=
    funext (singleDiscountMap_def n₀ σ₀sq)
  rw [hfun]
  fun_prop

private lemma measurable_singleDiscountMapInv (n₀ : ℕ) (σ₀sq : ℝ) :
    Measurable (singleDiscountMapInv n₀ σ₀sq) := by
  have hfun : singleDiscountMapInv n₀ σ₀sq =
      fun a₀ ↦ σ₀sq / (2 * (n₀ : ℝ)) * (1 / a₀ - 1) :=
    funext (singleDiscountMapInv_def n₀ σ₀sq)
  rw [hfun]
  fun_prop

/-- **Theorem 2.1 (Converse / "only if" direction)** (`\label{single}`): if the normalized marginal
posteriors for $\theta$ under the NPP (`singleNPPMarginalPosterior`) and flat-hyperprior BHM
(`singleBHMMarginalPosterior`) coincide for all $\theta \in \mathbb{R}$, then there exists a
constant $c > 0$ such that
$\pi(v) = c \left(\frac{2 v n_0}{\sigma_0^2} + 1\right)^{-2} \pi(f(v))$ for a.e. $v > 0$. -/
theorem singleInducedPriorV_ae_eq_of_marginalPosterior_eq {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0)
    (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {π_a₀ π_v : ℝ → ℝ}
    (hπa_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1))
    (hπa_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_a₀ a₀)
    (hπa_pos : 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀)
    (hπv_int : IntegrableOn π_v (Ioi (0 : ℝ)))
    (hπv_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v)
    (hπv_pos : 0 < ∫ v in Ioi (0 : ℝ), π_v v)
    (heq : ∀ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ =
      singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v θ) :
    ∃ c > 0, ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)),
      π_v v = c * singleInducedPriorV n₀ (σ₀ ^ 2) π_a₀ v := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  have hσ₀sq : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ₀
  have hZn_pos : 0 < ∫ θ' : ℝ, singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀ θ' :=
    integral_singleNPPMarginalPosteriorKernel_pos hn hn₀ y hσsq y₀ hσ₀ hπa_int hπa_nn hπa_pos
  have hZb_pos : 0 < ∫ θ' : ℝ, singleBHMMarginalPosteriorKernel n σsq (sampleMean y) n₀
      (σ₀ ^ 2) (sampleMean y₀) π_v θ' :=
    integral_singleBHMMarginalPosteriorKernel_pos hn hσsq (sampleMean y) n₀ hσ₀sq
      (sampleMean y₀) hπv_int hπv_nn hπv_pos
  let Z_n := ∫ θ' : ℝ, singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀ θ'
  let Z_b := ∫ θ' : ℝ, singleBHMMarginalPosteriorKernel n σsq (sampleMean y) n₀
      (σ₀ ^ 2) (sampleMean y₀) π_v θ'
  let K₁ : ℝ := (rexp (-(sumSq y - (n : ℝ) * sampleMean y ^ 2) / (2 * σsq)) *
      (√(2 * π * σ₀ ^ 2 / (n₀ : ℝ)))⁻¹) / Z_n
  let K₂ : ℝ := (2 * π) / Z_b
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  let f : ℝ → ℝ := singleDiscountMap n₀ (σ₀ ^ 2)
  let g₁ : ℝ → ℝ := fun a₀ ↦ K₁ * √a₀ * π_a₀ a₀
  let g₂ : ℝ → ℝ := fun v ↦ K₂ * √(f v) * π_v v
  have hlaplace : ∀ t : ℝ, 0 ≤ t →
      (∫ a₀ in Ioo (0 : ℝ) 1, rexp (-t * a₀) * g₁ a₀) =
        ∫ v in Ioi (0 : ℝ), rexp (-t * f v) * g₂ v := by
    intro t ht
    let θ : ℝ := sampleMean y₀ + √(2 * σ₀ ^ 2 * t / (n₀ : ℝ))
    have ht_eq : (n₀ : ℝ) * (sampleMean y₀ - θ) ^ 2 / (2 * σ₀ ^ 2) = t := by
      have hsub : (sampleMean y₀ - θ) ^ 2 = 2 * σ₀ ^ 2 * t / (n₀ : ℝ) := by
        dsimp [θ]
        rw [sub_add_cancel_left, neg_sq, Real.sq_sqrt (by positivity)]
      rw [hsub]
      field_simp
    have hθ := heq θ
    rw [singleNPPMarginalPosterior_def, singleBHMMarginalPosterior_def,
      singleNPPMarginalPosteriorKernel_eq_mul_laplace hn hn₀ y σsq y₀ hσ₀ π_a₀ θ,
      singleBHMMarginalPosteriorKernel_eq_mul_laplace n σsq (sampleMean y) n₀ hσ₀sq
        (sampleMean y₀) π_v θ, ht_eq] at hθ
    have hexp_ne : rexp (-(n : ℝ) * (sampleMean y - θ) ^ 2 / (2 * σsq)) ≠ 0 :=
      (Real.exp_pos _).ne'
    have hleft :
        (rexp (-(sumSq y - (n : ℝ) * sampleMean y ^ 2) / (2 * σsq)) *
            (√(2 * π * σ₀ ^ 2 / (n₀ : ℝ)))⁻¹ *
            rexp (-(n : ℝ) * (sampleMean y - θ) ^ 2 / (2 * σsq)) *
            ∫ a₀ in Ioo (0 : ℝ) 1, rexp (-t * a₀) * (√a₀ * π_a₀ a₀)) / Z_n =
          rexp (-(n : ℝ) * (sampleMean y - θ) ^ 2 / (2 * σsq)) *
            ∫ a₀ in Ioo (0 : ℝ) 1, rexp (-t * a₀) * g₁ a₀ := by
      calc (rexp (-(sumSq y - (n : ℝ) * sampleMean y ^ 2) / (2 * σsq)) *
              (√(2 * π * σ₀ ^ 2 / (n₀ : ℝ)))⁻¹ *
              rexp (-(n : ℝ) * (sampleMean y - θ) ^ 2 / (2 * σsq)) *
              ∫ a₀ in Ioo (0 : ℝ) 1, rexp (-t * a₀) * (√a₀ * π_a₀ a₀)) / Z_n
          = rexp (-(n : ℝ) * (sampleMean y - θ) ^ 2 / (2 * σsq)) *
              (K₁ * ∫ a₀ in Ioo (0 : ℝ) 1, rexp (-t * a₀) * (√a₀ * π_a₀ a₀)) := by
            dsimp [K₁]; ring
        _ = rexp (-(n : ℝ) * (sampleMean y - θ) ^ 2 / (2 * σsq)) *
              ∫ a₀ in Ioo (0 : ℝ) 1, rexp (-t * a₀) * g₁ a₀ := by
            rw [← integral_const_mul]
            congr 1
            refine setIntegral_congr_fun measurableSet_Ioo fun a₀ _ ↦ ?_
            dsimp [g₁]; ring
    have hright :
        (2 * π * rexp (-(n : ℝ) * (sampleMean y - θ) ^ 2 / (2 * σsq)) *
            ∫ v in Ioi (0 : ℝ), rexp (-t * f v) * (√(f v) * π_v v)) / Z_b =
          rexp (-(n : ℝ) * (sampleMean y - θ) ^ 2 / (2 * σsq)) *
            ∫ v in Ioi (0 : ℝ), rexp (-t * f v) * g₂ v := by
      calc (2 * π * rexp (-(n : ℝ) * (sampleMean y - θ) ^ 2 / (2 * σsq)) *
              ∫ v in Ioi (0 : ℝ), rexp (-t * f v) * (√(f v) * π_v v)) / Z_b
          = rexp (-(n : ℝ) * (sampleMean y - θ) ^ 2 / (2 * σsq)) *
              (K₂ * ∫ v in Ioi (0 : ℝ), rexp (-t * f v) * (√(f v) * π_v v)) := by
            dsimp [K₂]; ring
        _ = rexp (-(n : ℝ) * (sampleMean y - θ) ^ 2 / (2 * σsq)) *
              ∫ v in Ioi (0 : ℝ), rexp (-t * f v) * g₂ v := by
            rw [← integral_const_mul]
            congr 1
            refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
            dsimp [g₂, f]; ring
    rw [hleft, hright] at hθ
    exact mul_left_cancel₀ hexp_ne hθ
  have hg₁_int : IntegrableOn g₁ (Ioo (0 : ℝ) 1) := by
    refine (hπa_int.abs.const_mul K₁).mono' ?_ ?_
    · exact (by fun_prop : Continuous fun a₀ : ℝ ↦ K₁ * √a₀).aestronglyMeasurable.mul
        hπa_int.aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun a₀ ha₀ ↦ ?_
      dsimp [g₁]
      simp only [abs_mul, abs_of_pos hK₁_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq : √a₀ ≤ 1 := Real.sqrt_le_one.mpr ha₀.2.le
      calc K₁ * √a₀ * |π_a₀ a₀| ≤ K₁ * 1 * |π_a₀ a₀| := by gcongr
        _ = K₁ * |π_a₀ a₀| := by ring
  have hg₂_int : IntegrableOn g₂ (Ioi (0 : ℝ)) := by
    refine (hπv_int.abs.const_mul K₂).mono' ?_ ?_
    · have hf_m : Measurable f := measurable_singleDiscountMap n₀ (σ₀ ^ 2)
      exact (hf_m.sqrt.const_mul K₂).aestronglyMeasurable.mul hπv_int.aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_
      have hv_pos : 0 < v := hv
      have hf_mem := singleDiscountMap_mem_Ioo hn₀ hσ₀sq hv_pos
      dsimp [g₂]
      simp only [abs_mul, abs_of_pos hK₂_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq : √(f v) ≤ 1 := Real.sqrt_le_one.mpr hf_mem.2.le
      calc K₂ * √(f v) * |π_v v| ≤ K₂ * 1 * |π_v v| := by gcongr
        _ = K₂ * |π_v v| := by ring
  let ν₁ : Measure ℝ :=
    (volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun a₀ ↦ ENNReal.ofReal (g₁ a₀)
  let ν₂ : Measure ℝ :=
    (volume.restrict (Ioi (0 : ℝ))).withDensity fun v ↦ ENNReal.ofReal (g₂ v)
  have hν₁_fin : IsFiniteMeasure ν₁ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hg₁_int.hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hν₂_fin : IsFiniteMeasure ν₂ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hg₂_int.hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  let μ₁ : Measure ℝ≥0 := ν₁.map Real.toNNReal
  let μ₂ : Measure ℝ≥0 := ν₂.map (Real.toNNReal ∘ f)
  have hμ₁_fin : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map ν₁ Real.toNNReal
  have hμ₂_fin : IsFiniteMeasure μ₂ := Measure.isFiniteMeasure_map ν₂ (Real.toNNReal ∘ f)
  have hf_m : Measurable f := measurable_singleDiscountMap n₀ (σ₀ ^ 2)
  have hg₁_m : AEMeasurable (fun a₀ ↦ ENNReal.ofReal (g₁ a₀)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hg₁_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hg₂_m : AEMeasurable (fun v ↦ ENNReal.ofReal (g₂ v)) (volume.restrict (Ioi (0 : ℝ))) :=
    hg₂_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hμ_eq : μ₁ = μ₂ := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ ?_
    have hcont_t : Continuous (fun x : ℝ≥0 ↦ rexp (-t * (x : ℝ))) := by fun_prop
    have h1 : (∫ x : ℝ≥0, rexp (-t * (x : ℝ)) ∂μ₁) =
        ∫ a₀ in Ioo (0 : ℝ) 1, rexp (-t * a₀) * g₁ a₀ := by
      dsimp [μ₁]
      rw [integral_map measurable_real_toNNReal.aemeasurable hcont_t.aestronglyMeasurable]
      dsimp [ν₁]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hg₁_m (Eventually.of_forall fun _ ↦
        ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun measurableSet_Ioo fun a₀ ha₀ ↦ ?_
      have hg_nn : 0 ≤ g₁ a₀ := mul_nonneg (mul_nonneg hK₁_pos.le (Real.sqrt_nonneg _))
        (hπa_nn a₀ ha₀)
      simp only [smul_eq_mul, ENNReal.toReal_ofReal hg_nn, max_eq_left ha₀.1.le, mul_comm]
    have h2 : (∫ x : ℝ≥0, rexp (-t * (x : ℝ)) ∂μ₂) =
        ∫ v in Ioi (0 : ℝ), rexp (-t * f v) * g₂ v := by
      dsimp [μ₂]
      rw [integral_map (measurable_real_toNNReal.comp hf_m).aemeasurable
        hcont_t.aestronglyMeasurable]
      dsimp [ν₂]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hg₂_m (Eventually.of_forall fun _ ↦
        ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
      have hv_pos : 0 < v := hv
      have hf_pos : 0 < f v := singleDiscountMap_pos n₀ hσ₀sq hv_pos
      have hg_nn : 0 ≤ g₂ v := mul_nonneg (mul_nonneg hK₂_pos.le (Real.sqrt_nonneg _))
        (hπv_nn v hv)
      simp only [smul_eq_mul, ENNReal.toReal_ofReal hg_nn, max_eq_left hf_pos.le, mul_comm]
    rw [h1, h2, hlaplace t ht]
  have hν_eq : ν₁ = ν₂.map f := by
    have hmap := congrArg (Measure.map ((↑) : ℝ≥0 → ℝ)) hμ_eq
    have hL : μ₁.map ((↑) : ℝ≥0 → ℝ) = ν₁ := by
      dsimp [μ₁]
      rw [Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
      have hae_id : ∀ᵐ a₀ ∂ν₁, ((↑) : ℝ≥0 → ℝ) (Real.toNNReal a₀) = id a₀ := by
        have hmem_ν : ∀ᵐ a₀ ∂ν₁, a₀ ∈ Ioo (0 : ℝ) 1 := by
          dsimp [ν₁]
          rw [ae_iff]
          change ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity fun a₀ ↦ ENNReal.ofReal (g₁ a₀))
            (Ioo (0 : ℝ) 1)ᶜ = 0
          rw [withDensity_apply _ measurableSet_Ioo.compl,
            Measure.restrict_restrict measurableSet_Ioo.compl, Set.compl_inter_self,
            Measure.restrict_empty, lintegral_zero_measure]
        filter_upwards [hmem_ν] with a₀ ha₀
        exact Real.coe_toNNReal a₀ ha₀.1.le
      exact (Measure.map_congr hae_id).trans Measure.map_id
    have hR : μ₂.map ((↑) : ℝ≥0 → ℝ) = ν₂.map f := by
      dsimp [μ₂]
      rw [Measure.map_map measurable_coe_nnreal_real (measurable_real_toNNReal.comp hf_m)]
      refine Measure.map_congr ?_
      have hmem_ν : ∀ᵐ v ∂ν₂, v ∈ Ioi (0 : ℝ) := by
        dsimp [ν₂]
        rw [ae_iff]
        change ((volume.restrict (Ioi (0 : ℝ))).withDensity fun v ↦ ENNReal.ofReal (g₂ v))
          (Ioi (0 : ℝ))ᶜ = 0
        rw [withDensity_apply _ measurableSet_Ioi.compl,
          Measure.restrict_restrict measurableSet_Ioi.compl, Set.compl_inter_self,
          Measure.restrict_empty, lintegral_zero_measure]
      filter_upwards [hmem_ν] with v hv
      exact Real.coe_toNNReal (f v) (singleDiscountMap_pos n₀ hσ₀sq hv).le
    rw [hL, hR] at hmap
    exact hmap
  let ν₁' : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun v ↦
    ENNReal.ofReal (singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v * g₁ (f v))
  have hν₁'_map : ν₁'.map f = ν₁ := by
    have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt f
        (-singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v) (Ioi (0 : ℝ)) v :=
      fun v hv ↦ (hasDerivAt_singleDiscountMap n₀ hσ₀sq hv).hasDerivWithinAt
    have hinj : InjOn f (Ioi (0 : ℝ)) := (singleDiscountMap_bijOn hn₀ hσ₀sq).injOn
    have hmp := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
      (f := fun a₀ ↦ ENNReal.ofReal (g₁ a₀)) measurableSet_Ioi hderiv hinj
    rw [image_singleDiscountMap_Ioi hn₀ hσ₀sq] at hmp
    convert hmp using 2
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := hv
    have habs_nn : 0 ≤ singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v := by
      rw [singleDiscountAbsDeriv_def, singleDiscountJacobianFactor_def]; positivity
    have habs : |-singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v| = singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v := by
      rw [abs_neg, abs_of_nonneg habs_nn]
    rw [habs, ENNReal.ofReal_mul habs_nn]
  have hmap_eq : ν₁'.map f = ν₂.map f := hν₁'_map.trans hν_eq
  have hν₁'_eq_ν₂ : ν₁' = ν₂ := by
    ext s hs
    have hA_m : MeasurableSet (s ∩ Ioi (0 : ℝ)) := hs.inter measurableSet_Ioi
    let finv : ℝ → ℝ := singleDiscountMapInv n₀ (σ₀ ^ 2)
    have hfinv_m : Measurable finv := measurable_singleDiscountMapInv n₀ (σ₀ ^ 2)
    have himg_eq : f '' (s ∩ Ioi (0 : ℝ)) = (finv ⁻¹' (s ∩ Ioi (0 : ℝ))) ∩ Ioo (0 : ℝ) 1 := by
      ext a₀
      constructor
      · rintro ⟨v, ⟨hvs, hv⟩, rfl⟩
        refine ⟨?_, singleDiscountMap_mem_Ioo hn₀ hσ₀sq hv⟩
        change finv (f v) ∈ s ∩ Ioi (0 : ℝ)
        dsimp [finv, f]
        rw [singleDiscountMapInv_singleDiscountMap hn₀ hσ₀sq hv]
        exact ⟨hvs, hv⟩
      · rintro ⟨ha_pre, ha_mem⟩
        refine ⟨finv a₀, ha_pre, singleDiscountMap_singleDiscountMapInv hn₀ hσ₀sq ha_mem⟩
    have himg_m : MeasurableSet (f '' (s ∩ Ioi (0 : ℝ))) := by
      rw [himg_eq]
      exact (hfinv_m hA_m).inter measurableSet_Ioo
    have hpre_eq : f ⁻¹' (f '' (s ∩ Ioi (0 : ℝ))) ∩ Ioi (0 : ℝ) = s ∩ Ioi (0 : ℝ) := by
      ext v
      constructor
      · rintro ⟨⟨w, hw, hfw⟩, hv⟩
        have hwv : w = v := (singleDiscountMap_bijOn hn₀ hσ₀sq).injOn hw.2 hv hfw
        exact hwv ▸ hw
      · intro hv
        exact ⟨⟨v, hv, rfl⟩, hv.2⟩
    have h_res : ∀ (w : ℝ → ℝ≥0∞) (t : Set ℝ), MeasurableSet t →
        ((volume.restrict (Ioi (0 : ℝ))).withDensity w) t =
          ((volume.restrict (Ioi (0 : ℝ))).withDensity w) (t ∩ Ioi (0 : ℝ)) := by
      intro w t ht_m
      rw [withDensity_apply w ht_m, withDensity_apply w (ht_m.inter measurableSet_Ioi),
        Measure.restrict_restrict ht_m, Measure.restrict_restrict (ht_m.inter measurableSet_Ioi),
        Set.inter_assoc, Set.inter_self]
    have h1 : ν₁' s = (ν₁'.map f) (f '' (s ∩ Ioi (0 : ℝ))) := by
      rw [Measure.map_apply hf_m himg_m]
      dsimp [ν₁']
      rw [h_res _ s hs, h_res _ (f ⁻¹' (f '' (s ∩ Ioi (0 : ℝ)))) (hf_m himg_m), hpre_eq]
    have h2 : ν₂ s = (ν₂.map f) (f '' (s ∩ Ioi (0 : ℝ))) := by
      rw [Measure.map_apply hf_m himg_m]
      dsimp [ν₂]
      rw [h_res _ s hs, h_res _ (f ⁻¹' (f '' (s ∩ Ioi (0 : ℝ)))) (hf_m himg_m), hpre_eq]
    rw [h1, h2, hmap_eq]
  have hw_m :
      AEMeasurable (fun v ↦ ENNReal.ofReal (singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v * g₁ (f v)))
        (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 : Measurable (singleDiscountAbsDeriv n₀ (σ₀ ^ 2)) := by
      have hfun : singleDiscountAbsDeriv n₀ (σ₀ ^ 2) = fun v ↦
          (2 * (n₀ : ℝ) / σ₀ ^ 2) * (2 * v * (n₀ : ℝ) / σ₀ ^ 2 + 1) ^ (-2 : ℤ) := by
        ext v; rw [singleDiscountAbsDeriv_def, singleDiscountJacobianFactor_def]
      rw [hfun]; fun_prop
    have h2 : AEMeasurable (fun v ↦ g₁ (f v)) (volume.restrict (Ioi (0 : ℝ))) := by
      have hsub : AEMeasurable (fun v ↦ K₁ * √(f v)) (volume.restrict (Ioi (0 : ℝ))) :=
        (hf_m.sqrt.const_mul K₁).aemeasurable
      have hpi_img : AEMeasurable (fun v ↦ π_a₀ (f v)) (volume.restrict (Ioi (0 : ℝ))) := by
        have hpi_int_f : IntegrableOn (fun v ↦
            singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v * π_a₀ (f v)) (Ioi (0 : ℝ)) := by
          have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt f
              (-singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v) (Ioi (0 : ℝ)) v :=
            fun v hv ↦ (hasDerivAt_singleDiscountMap n₀ hσ₀sq hv).hasDerivWithinAt
          have hinj : InjOn f (Ioi (0 : ℝ)) := (singleDiscountMap_bijOn hn₀ hσ₀sq).injOn
          have hint_eq := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
            hderiv hinj π_a₀).mp (by rwa [image_singleDiscountMap_Ioi hn₀ hσ₀sq])
          refine hint_eq.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
          have habs_nn : 0 ≤ singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v := by
            rw [singleDiscountAbsDeriv_def, singleDiscountJacobianFactor_def]; positivity
          dsimp only
          rw [smul_eq_mul, abs_neg, abs_of_nonneg habs_nn]
        have hderiv_pos : ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)),
            0 < singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          have hv_pos : 0 < v := hv
          rw [singleDiscountAbsDeriv_def, singleDiscountJacobianFactor_def]
          have hden : 0 < 2 * v * (n₀ : ℝ) / σ₀ ^ 2 + 1 :=
            add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
          positivity
        have hquot := (hpi_int_f.aestronglyMeasurable.aemeasurable).div h1.aemeasurable
        refine hquot.congr ?_
        filter_upwards [hderiv_pos] with v hdv
        dsimp
        field_simp [hdv.ne']
      exact hsub.mul hpi_img
    exact (h1.aemeasurable.mul h2).ennreal_ofReal
  have hae_dens := (withDensity_eq_iff_of_sigmaFinite hw_m hg₂_m).mp hν₁'_eq_ν₂
  let c : ℝ := (2 * (n₀ : ℝ) / σ₀ ^ 2) * K₁ / K₂
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [hae_dens, ae_restrict_mem measurableSet_Ioi] with v hv_eq hv_mem
  have hv_pos : 0 < v := hv_mem
  have hf_mem := singleDiscountMap_mem_Ioo hn₀ hσ₀sq hv_pos
  have h1_nn : 0 ≤ singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v * g₁ (f v) := by
    have hd_nn : 0 ≤ singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v := by
      rw [singleDiscountAbsDeriv_def, singleDiscountJacobianFactor_def]; positivity
    have hg1_nn : 0 ≤ g₁ (f v) := mul_nonneg (mul_nonneg hK₁_pos.le (Real.sqrt_nonneg _))
      (hπa_nn (f v) hf_mem)
    exact mul_nonneg hd_nn hg1_nn
  have h2_nn : 0 ≤ g₂ v := mul_nonneg (mul_nonneg hK₂_pos.le (Real.sqrt_nonneg _)) (hπv_nn v hv_mem)
  have hreal_eq : singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v * g₁ (f v) = g₂ v :=
    (ENNReal.ofReal_eq_ofReal_iff h1_nn h2_nn).mp hv_eq
  dsimp [g₁, g₂] at hreal_eq
  rw [singleDiscountAbsDeriv_def] at hreal_eq
  have hsqrt_ne : √(f v) ≠ 0 := (Real.sqrt_pos.mpr hf_mem.1).ne'
  have hreal_eq' :
      (2 * (n₀ : ℝ) / σ₀ ^ 2 * K₁ * (singleDiscountJacobianFactor n₀ (σ₀ ^ 2) v * π_a₀ (f v))) *
        √(f v) = (K₂ * π_v v) * √(f v) := by
    linear_combination hreal_eq
  have hreal_eq'' := mul_right_cancel₀ hsqrt_ne hreal_eq'
  rw [singleInducedPriorV_def]
  change π_v v = c * (singleDiscountJacobianFactor n₀ (σ₀ ^ 2) v * π_a₀ (f v))
  dsimp [c]
  calc π_v v = (K₂ * π_v v) / K₂ := (mul_div_cancel_left₀ (π_v v) hK₂_pos.ne').symm
    _ = (2 * (n₀ : ℝ) / σ₀ ^ 2 * K₁ *
          (singleDiscountJacobianFactor n₀ (σ₀ ^ 2) v * π_a₀ (f v))) / K₂ := by rw [hreal_eq'']
    _ = 2 * (n₀ : ℝ) / σ₀ ^ 2 * K₁ / K₂ *
          (singleDiscountJacobianFactor n₀ (σ₀ ^ 2) v * π_a₀ (f v)) := by ring

/-- Forward extension of Theorem 2.1 when the prior matching relation holds a.e. on
$(0, \infty)$. -/
theorem singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_ae_const
    {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0) (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq)
    (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (π_a₀ π_v : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hπa_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1))
    (hπa_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_a₀ a₀)
    (hπa_pos : 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀)
    (hπ : ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)),
      π_v v = c * singleInducedPriorV n₀ (σ₀ ^ 2) π_a₀ v) :
    (∀ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ =
      singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v θ) ∧
    (∫ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ = 1) ∧
    (∫ θ : ℝ, singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀)
      π_v θ = 1) := by
  let π_v' : ℝ → ℝ := fun v ↦ c * singleInducedPriorV n₀ (σ₀ ^ 2) π_a₀ v
  have hkern_eq : ∀ θ' : ℝ,
      singleBHMMarginalPosteriorKernel n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v θ' =
        singleBHMMarginalPosteriorKernel n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀)
          π_v' θ' := fun θ' ↦ by
    rw [singleBHMMarginalPosteriorKernel_def, singleBHMMarginalPosteriorKernel_def]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hπ] with v hv hv_mem
    have hv_pos : 0 < v := hv_mem
    rw [singleBHMThetaVKernel_eq n σsq (sampleMean y) n₀ (sampleMean y₀) π_v θ'
        (sq_pos_of_pos hσ₀) hv_pos,
      singleBHMThetaVKernel_eq n σsq (sampleMean y) n₀ (sampleMean y₀) π_v' θ'
        (sq_pos_of_pos hσ₀) hv_pos, hv hv_mem]
  have hmain := singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_const hn hn₀ y hσsq y₀
    hσ₀ π_a₀ π_v' hc hπa_int hπa_nn hπa_pos (fun v _ ↦ rfl)
  have hpost_eq : ∀ θ : ℝ,
      singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v θ =
        singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v' θ := by
    intro θ
    rw [singleBHMMarginalPosterior_def, singleBHMMarginalPosterior_def, hkern_eq θ]
    simp_rw [hkern_eq]
  refine ⟨fun θ ↦ (hpost_eq θ).symm ▸ hmain.1 θ, hmain.2.1, ?_⟩
  have hfun : singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v =
      singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v' :=
    funext hpost_eq
  rw [hfun]
  exact hmain.2.2

/-- **Theorem 2.1 (Full If-and-Only-If Characterization)** (`\label{single}`): under regular
integrable non-negative non-trivial priors `π_a₀` on $(0, 1)$ and `π_v` on $(0, \infty)$, the NPP
and flat-hyperprior BHM marginal posteriors for $\theta$ agree everywhere if and only if
$\pi(v) = c \left(\frac{2 v n_0}{\sigma_0^2} + 1\right)^{-2} \pi(f(v))$ a.e. on $(0, \infty)$ for
some constant $c > 0$. -/
theorem singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_iff
    {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0) (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq)
    (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (π_a₀ π_v : ℝ → ℝ)
    (hπa_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1))
    (hπa_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_a₀ a₀)
    (hπa_pos : 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀)
    (hπv_int : IntegrableOn π_v (Ioi (0 : ℝ)))
    (hπv_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v)
    (hπv_pos : 0 < ∫ v in Ioi (0 : ℝ), π_v v) :
    (∀ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ =
      singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v θ) ↔
      ∃ c > 0, ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)),
        π_v v = c * singleInducedPriorV n₀ (σ₀ ^ 2) π_a₀ v := by
  refine ⟨singleInducedPriorV_ae_eq_of_marginalPosterior_eq hn hn₀ y hσsq y₀ hσ₀ hπa_int hπa_nn
    hπa_pos hπv_int hπv_nn hπv_pos, ?_⟩
  rintro ⟨c, hc, hπ⟩ θ
  exact (singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_ae_const hn hn₀ y hσsq y₀ hσ₀
    π_a₀ π_v hc hπa_int hπa_nn hπa_pos hπ).1 θ

private lemma eqOn_Ioi_of_ae_eq_of_continuousOn {p q : ℝ → ℝ}
    (hp : ContinuousOn p (Ioi (0 : ℝ))) (hq : ContinuousOn q (Ioi (0 : ℝ)))
    (hae : ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)), p v = q v) :
    ∀ v > 0, p v = q v := by
  intro v hv
  by_contra hne
  have hp_at : ContinuousAt p v := hp.continuousAt (isOpen_Ioi.mem_nhds hv)
  have hq_at : ContinuousAt q v := hq.continuousAt (isOpen_Ioi.mem_nhds hv)
  have hdiff_at : ContinuousAt (fun x ↦ |p x - q x|) v := (hp_at.sub hq_at).abs
  have hpos_at : 0 < |p v - q v| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hdiff_at (|p v - q v| / 2) (half_pos hpos_at)
  let r := min (δ / 2) (v / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hv)
  have hsub : Ioo (v - r) (v + r) ⊆ {x ∈ Ioi (0 : ℝ) | p x ≠ q x} := by
    intro x hx
    have hrx : 0 < x := by dsimp [r] at hx; linarith [hx.1, min_le_right (δ / 2) (v / 2)]
    refine ⟨hrx, ?_⟩
    have hdist : dist x v < δ := by
      rw [Real.dist_eq, abs_lt]
      dsimp [r] at hx
      constructor <;> linarith [hx.1, hx.2, min_le_left (δ / 2) (v / 2)]
    have hd := hδ hdist
    rw [Real.dist_eq] at hd
    have hlt := (abs_lt.mp hd).1
    intro hpeq
    rw [hpeq, sub_self, abs_zero] at hlt
    linarith
  have hzero : volume.restrict (Ioi (0 : ℝ)) {x | p x ≠ q x} = 0 := ae_iff.mp hae
  have hvol_le : volume (Ioo (v - r) (v + r)) ≤
      volume.restrict (Ioi (0 : ℝ)) {x | p x ≠ q x} := by
    rw [Measure.restrict_apply' measurableSet_Ioi]
    exact measure_mono fun x hx ↦ ⟨(hsub hx).2, (hsub hx).1⟩
  have hvol_pos : 0 < volume (Ioo (v - r) (v + r)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  rw [hzero] at hvol_le
  exact absurd hvol_le (not_le.mpr hvol_pos)

private lemma continuousOn_singleInducedPriorV {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq : ℝ}
    (hσ₀sq : 0 < σ₀sq) {π_a₀ : ℝ → ℝ} (hπa_cont : ContinuousOn π_a₀ (Ioo (0 : ℝ) 1)) :
    ContinuousOn (singleInducedPriorV n₀ σ₀sq π_a₀) (Ioi (0 : ℝ)) := by
  have hlin : ContinuousOn (fun v : ℝ ↦ 2 * v * (n₀ : ℝ) / σ₀sq + 1) (Ioi (0 : ℝ)) :=
    (((continuousOn_const.mul continuousOn_id).mul continuousOn_const).div_const
      σ₀sq).add continuousOn_const
  have hlin_ne : ∀ v ∈ Ioi (0 : ℝ), (2 * v * (n₀ : ℝ) / σ₀sq + 1) ≠ 0 := fun v hv ↦
    (add_pos_of_nonneg_of_pos
      (div_nonneg (mul_nonneg (mul_nonneg two_pos.le (mem_Ioi.mp hv).le) (Nat.cast_nonneg _))
        hσ₀sq.le)
      zero_lt_one).ne'
  have hjac : ContinuousOn (singleDiscountJacobianFactor n₀ σ₀sq) (Ioi (0 : ℝ)) := by
    have hfun : singleDiscountJacobianFactor n₀ σ₀sq =
        fun v ↦ (2 * v * (n₀ : ℝ) / σ₀sq + 1) ^ (-2 : ℤ) :=
      funext (singleDiscountJacobianFactor_def n₀ σ₀sq)
    rw [hfun]
    exact hlin.zpow₀ (-2) fun v hv ↦ Or.inl (hlin_ne v hv)
  have hmap : ContinuousOn (singleDiscountMap n₀ σ₀sq) (Ioi (0 : ℝ)) := by
    have hfun : singleDiscountMap n₀ σ₀sq = fun v ↦ 1 / (2 * v * (n₀ : ℝ) / σ₀sq + 1) :=
      funext (singleDiscountMap_def n₀ σ₀sq)
    rw [hfun]
    exact continuousOn_const.div hlin hlin_ne
  have hcomp : ContinuousOn (fun v ↦ π_a₀ (singleDiscountMap n₀ σ₀sq v)) (Ioi (0 : ℝ)) :=
    hπa_cont.comp hmap fun v hv ↦ singleDiscountMap_mem_Ioo hn₀ hσ₀sq hv
  have hfun : singleInducedPriorV n₀ σ₀sq π_a₀ =
      fun v ↦ singleDiscountJacobianFactor n₀ σ₀sq v * π_a₀ (singleDiscountMap n₀ σ₀sq v) :=
    funext (singleInducedPriorV_def n₀ σ₀sq π_a₀)
  rw [hfun]
  exact hjac.mul hcomp

/-- **Theorem 2.1 (Continuous-Prior Converse)** (`\label{single}`): when `π_a₀` is continuous on
$(0, 1)$ and `π_v` is continuous on $(0, \infty)$, equality of the normalized marginal posteriors
forces $\pi(v) = c \left(\frac{2 v n_0}{\sigma_0^2} + 1\right)^{-2} \pi(f(v))$ pointwise for
every $v > 0$. -/
theorem singleInducedPriorV_eq_of_continuousOn_marginalPosterior_eq {n n₀ : ℕ} (hn : n ≠ 0)
    (hn₀ : n₀ ≠ 0) (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) {π_a₀ π_v : ℝ → ℝ}
    (hπa_cont : ContinuousOn π_a₀ (Ioo (0 : ℝ) 1))
    (hπa_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1))
    (hπa_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_a₀ a₀)
    (hπa_pos : 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀)
    (hπv_cont : ContinuousOn π_v (Ioi (0 : ℝ)))
    (hπv_int : IntegrableOn π_v (Ioi (0 : ℝ)))
    (hπv_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v)
    (hπv_pos : 0 < ∫ v in Ioi (0 : ℝ), π_v v)
    (heq : ∀ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ =
      singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v θ) :
    ∃ c > 0, ∀ v > 0, π_v v = c * singleInducedPriorV n₀ (σ₀ ^ 2) π_a₀ v := by
  obtain ⟨c, hc, hae⟩ := singleInducedPriorV_ae_eq_of_marginalPosterior_eq hn hn₀ y hσsq y₀ hσ₀
    hπa_int hπa_nn hπa_pos hπv_int hπv_nn hπv_pos heq
  refine ⟨c, hc, eqOn_Ioi_of_ae_eq_of_continuousOn hπv_cont ?_ hae⟩
  exact continuousOn_const.mul
    (continuousOn_singleInducedPriorV hn₀ (sq_pos_of_pos hσ₀) hπa_cont)

/-- **Theorem 2.1 (Continuous-Prior Full Equivalence)** (`\label{single}`). -/
theorem singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_iff_of_continuousOn
    {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0) (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq)
    (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (π_a₀ π_v : ℝ → ℝ)
    (hπa_cont : ContinuousOn π_a₀ (Ioo (0 : ℝ) 1))
    (hπa_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1))
    (hπa_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_a₀ a₀)
    (hπa_pos : 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀)
    (hπv_cont : ContinuousOn π_v (Ioi (0 : ℝ)))
    (hπv_int : IntegrableOn π_v (Ioi (0 : ℝ)))
    (hπv_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v)
    (hπv_pos : 0 < ∫ v in Ioi (0 : ℝ), π_v v) :
    (∀ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ =
      singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v θ) ↔
      ∃ c > 0, ∀ v > 0, π_v v = c * singleInducedPriorV n₀ (σ₀ ^ 2) π_a₀ v := by
  refine ⟨singleInducedPriorV_eq_of_continuousOn_marginalPosterior_eq hn hn₀ y hσsq y₀ hσ₀
    hπa_cont hπa_int hπa_nn hπa_pos hπv_cont hπv_int hπv_nn hπv_pos, ?_⟩
  rintro ⟨c, hc, hπ⟩ θ
  exact (singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_const hn hn₀ y hσsq y₀ hσ₀
    π_a₀ π_v hc hπa_int hπa_nn hπa_pos hπ).1 θ

end Papers.arxiv_2404_02453
