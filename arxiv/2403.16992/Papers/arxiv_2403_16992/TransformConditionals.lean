module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Green, Jonathan Lindbloom, Anne Gelb,
   "Complex-Valued Signal Recovery using the Bayesian LASSO", arXiv:2403.16992,
   https://arxiv.org/abs/2403.16992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2403_16992.CVBLConditionals
public import Papers.arxiv_2403_16992.ForwardOperators
public import Papers.arxiv_2403_16992.VonMisesSampling

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.ConditionalProbability

/-!
# Complex-Valued Bayesian LASSO: Transform-Domain Conditionals and Gibbs Invariance

Formalization of the transform-domain complex-valued Bayesian LASSO (CVBL) posterior, its
Gaussian–exponential scale-mixture marginalization, all full conditional distributions, the
point-mass hyperprior, the composite-LASSO ADMM surrogate, the 1D piecewise smooth test function,
and measure-level Gibbs coordinate-update invariance from Green, Lindbloom, and Gelb
(`arXiv:2403.16992v1`) under standard Lean axioms.

## Main declarations

* **Prior integrability & hierarchical posterior**: `integral_rvblPriorKernel_mul_hyperprior`,
  `integrable_sparseTransformPriorKernel`, `integral_sparseTransformPriorKernel_pos`,
  `cvblEdgePosteriorKernel`, `cvblEdgeJointPosteriorKernel`,
  `integral_cvblEdgeJointPosteriorKernel_tauSq`.
* **Transform-domain full conditionals & torus bridge**:
  `cvblEdge_g_cond_eq_const_mul_magpostKernel`, `multivariateGaussian_posOrthant_pos`,
  `cond_multivariateGaussian_posOrthant_eq_tilted_cvblEdge_g`,
  `cvblEdge_tauInv_cond_eq_const_mul_inverseGaussianPDFReal`,
  `cvblEdge_tau_cond_zero_eq_const_mul_gammaPDFReal`,
  `cvblEdge_etaInvSq_cond_eq_const_mul_gammaPDFReal`, `unitTorusEmbed`,
  `mul_diagonal_mulVec_unitTorusEmbed`, `cvblEdge_phase_cond_eq_vonMises`,
  `cvblEdge_phase_of_unitary_eq_pi_vonMisesAngleMeasure`,
  `map_bestFisherProposalAngle_add_loc_eq_wrappedCauchyMeasure`.
* **Point-mass hyperprior, ADMM surrogate, test function & Gibbs invariance**:
  `deltaHyperpriorMeasure`, `integral_deltaHyperpriorMeasure`, `phaseSignDiag`,
  `compositeLassoSurrogate_self_eq_generalizedLassoObj`, `sparseEdgeTestFunc`,
  `deriv_sparseEdgeTestFunc_ne_zero`, `gibbs_fst_step_invariant`, `gibbs_snd_step_invariant`,
  `rvbl_x_gibbs_step_invariant`, `cvblSparseMag_a_gibbs_step_invariant`,
  `cvblSparseMag_b_gibbs_step_invariant`.

## Source correspondence

* `2_preliminaries.tex`: `\label{eq:prior_edge}`, `\label{eq:delta_hyper}`,
  `\label{eqn:joint_to_marginal}`, `\label{alg:gibbs_laplace}`.
* `3_proposed_methods.tex`: `\label{alg:gibbs_signalL1}`, `\label{eq:post1norm}`,
  `\label{eq:posterior_edgeL1}`, `\label{eq:magpost}`, `\label{rem:little_pos_mass}`,
  `\label{eq:tau_posterior_complex}`, `\label{rem:gammaforconditional}`, `\label{eq:edge_postphi}`,
  `\label{eq:edge_posttheta}`, `\label{alg:rejAccCauchy}`, `\label{alg:propMethod}`.
* `4_numerical_results.tex`: composite-LASSO ADMM surrogate (`lines 85–92`) and
  `\label{eq:1D_sparseedge_testfunct}` (`lines 244–251`).

## Formalization notes

* `cvblEdge_phase_cond_eq_vonMises` uses the repaired single-coordinate von Mises parameters from
  `PhasePosterior` (`\label{thm:cond_vonmises}`, `\label{eq:kappamu}`), and
  `map_bestFisherProposalAngle_add_loc_eq_wrappedCauchyMeasure` includes the `+ μ` location shift
  omitted in Step 5 of `\label{alg:rejAccCauchy}`.
-/

public section

namespace Papers.arxiv_2403_16992

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Matrix Topology
open scoped ENNReal NNReal ComplexConjugate ProbabilityTheory Matrix RealInnerProductSpace

local instance instFactTwoPiPosTransform : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### RVBL prior marginalization (`eqn:joint_to_marginal`) & `sparseTransformPriorKernel` -/

/-- Marginalizing `rvblPriorKernel L τSq x * rvblTauSqHyperpriorPDF (η⁻¹ ^ 2) τSq` over
`τSq ∈ (0, ∞)^k` for `0 < η` recovers `(2π)^(k/2)` times the product of Laplace densities at
`(L *ᵥ x) i`. -/
theorem integral_rvblPriorKernel_mul_hyperprior {k n : ℕ} {η : ℝ} (hη : 0 < η)
    (L : Matrix (Fin k) (Fin n) ℝ) (x : Fin n → ℝ) :
    ∫ τSq in Set.univ.pi (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)),
        rvblPriorKernel L τSq x * rvblTauSqHyperpriorPDF (η⁻¹ ^ 2) τSq =
      (2 * Real.pi) ^ ((k : ℝ) / 2) *
        ∏ i : Fin k, TauCeti.Probability.laplacePDFReal 0 η ((L *ᵥ x) i) := by
  have hcongr :
      EqOn (fun τSq : Fin k → ℝ ↦ rvblPriorKernel L τSq x * rvblTauSqHyperpriorPDF (η⁻¹ ^ 2) τSq)
        (fun s ↦ (2 * Real.pi) ^ ((k : ℝ) / 2) *
          (((2 * Real.pi) ^ ((k : ℝ) / 2) * Real.sqrt (Matrix.diagonal s).det)⁻¹ *
            Real.exp (-2⁻¹ * ((L *ᵥ x) ⬝ᵥ (Matrix.diagonal s)⁻¹ *ᵥ (L *ᵥ x))) *
            ((2 ^ k * η ^ (2 * k))⁻¹ * Real.exp (-(∑ i, s i) / (2 * η ^ 2)))))
        (Set.univ.pi (fun _ : Fin k ↦ Set.Ioi (0 : ℝ))) := by
    intro s hs
    have hspos : ∀ j, 0 < s j := fun j ↦ hs j trivial
    have hdet_pos : 0 < (Matrix.diagonal s).det := by
      rw [Matrix.det_diagonal]; exact Finset.prod_pos fun j _ ↦ hspos j
    have hdet_rpow : (Matrix.diagonal s).det ^ (-(1 : ℝ) / 2) =
        (Real.sqrt (Matrix.diagonal s).det)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdet_pos.le]; congr 1; ring
    have hinv_diag : Matrix.diagonal (fun j ↦ (s j)⁻¹) = (Matrix.diagonal s)⁻¹ := by
      symm; apply Matrix.inv_eq_left_inv; rw [Matrix.diagonal_mul_diagonal]; ext i j
      by_cases hij : i = j
      · subst hij; simp [(hspos i).ne']
      · simp [Matrix.diagonal_apply_ne, hij]
    have hexp_prod : rvblTauSqHyperpriorPDF (η⁻¹ ^ 2) s =
        (2 ^ k * η ^ (2 * k))⁻¹ * Real.exp (-(∑ i, s i) / (2 * η ^ 2)) := by
      rw [rvblTauSqHyperpriorPDF_of_pos (by positivity)]
      have hterm : ∀ j : Fin k,
          ProbabilityTheory.exponentialPDFReal (2⁻¹ * (η⁻¹ ^ 2)) (s j) =
            (2 * η ^ 2)⁻¹ * Real.exp (-(s j) / (2 * η ^ 2)) := fun j ↦ by
        rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal,
          ite_eq_left (hspos j).le, Real.rpow_one, Real.Gamma_one, div_one, sub_self,
          Real.rpow_zero, mul_one]
        congr 1; · field_simp [hη.ne']
        · congr 1; field_simp [hη.ne']
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Real.exp_sum]
      rw [← Finset.sum_div, ← Finset.sum_neg_distrib, inv_pow, mul_pow, pow_mul]
    dsimp only
    rw [rvblPriorKernel_of_pos L hspos, hdet_rpow, hinv_diag, hexp_prod, mul_inv]
    field_simp [(Real.rpow_pos_of_pos (by positivity) ((k : ℝ) / 2)).ne',
      (Real.sqrt_pos.mpr hdet_pos).ne']
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) hcongr,
    integral_const_mul, ← prod_laplace_eq_integral_prod hη L x]

private lemma exists_pos_norm_le_sum_abs_mulVec {k n : ℕ} (hn : 0 < n)
    {L : Matrix (Fin k) (Fin n) ℝ} (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : Fin n → ℝ, c * ‖g‖ ≤ ∑ i : Fin k, |(L *ᵥ g) i| := by
  let f : (Fin n → ℝ) → ℝ := fun g ↦ ∑ i : Fin k, |(L *ᵥ g) i|
  have hf_cont : Continuous f := by
    dsimp [f, Matrix.mulVec, dotProduct]
    fun_prop
  have hne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ⟨fun _ ↦ 1, by simp [pi_norm_const]⟩
  obtain ⟨g₀, hg₀_mem, hg₀_min⟩ :=
    (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hne hf_cont.continuousOn
  have hg₀_ne : g₀ ≠ 0 := fun h ↦ by simp [h] at hg₀_mem
  have hLg₀ : L *ᵥ g₀ ≠ 0 := fun h ↦
    hg₀_ne (LinearMap.ker_eq_bot'.mp hL g₀ (by simpa [Matrix.mulVecLin_apply] using h))
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hLg₀
  refine ⟨f g₀, Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨i₀, Finset.mem_univ _, abs_pos.mpr hi₀⟩,
    fun g ↦ ?_⟩
  by_cases hg : g = 0
  · subst hg; simp [f]
  · have hnorm_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    let u : Fin n → ℝ := ‖g‖⁻¹ • g
    have hu_mem : u ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hfu : f u = ‖g‖⁻¹ * f g := by
      dsimp [f, u]; rw [Matrix.mulVec_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hnorm_pos)]
    have hle : f g₀ ≤ f u := hg₀_min hu_mem
    rw [hfu, le_inv_mul_iff₀' hnorm_pos] at hle
    dsimp [f] at hle ⊢; linarith

/-- When `0 < η` and `L` has trivial kernel (rank `n`), `sparseTransformPriorKernel η L` is
integrable over `Fin n → ℝ`. -/
theorem integrable_sparseTransformPriorKernel {n k : ℕ} {η : ℝ} (hη : 0 < η)
    {L : Matrix (Fin k) (Fin n) ℝ} (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥) :
    Integrable (sparseTransformPriorKernel η L) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show sparseTransformPriorKernel η L = fun _ ↦ sparseTransformPriorKernel η L 0 from
      funext fun g ↦ congrArg (sparseTransformPriorKernel η L) (Subsingleton.elim g 0)]
    exact integrable_const _
  · obtain ⟨c, hc_pos, hbound⟩ := exists_pos_norm_le_sum_abs_mulVec hn hL
    let r : ℝ := c / ((n : ℝ) * η)
    have hr_pos : 0 < r := div_pos hc_pos (mul_pos (Nat.cast_pos.mpr hn) hη)
    have h1d : Integrable (fun t : ℝ ↦ Real.exp (-r * |t|)) := by
      have hlap :=
        (TauCeti.Probability.integrable_laplacePDFReal (b := r⁻¹) 0).const_mul (2 * r⁻¹)
      refine hlap.congr (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [TauCeti.Probability.laplacePDFReal_of_pos (inv_pos.mpr hr_pos), sub_zero,
        ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, div_inv_eq_mul]
      congr 1; ring
    have hprod : Integrable (fun g : Fin n → ℝ ↦
        (2 * η)⁻¹ ^ k * ∏ j : Fin n, Real.exp (-r * |g j|)) := by
      rw [volume_pi]
      exact (Integrable.fintype_prod (f := fun _ : Fin n ↦ fun t : ℝ ↦ Real.exp (-r * |t|))
        (fun _ ↦ h1d)).const_mul _
    refine hprod.mono' (measurable_sparseTransformPriorKernel η L).aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_of_nonneg (sparseTransformPriorKernel_nonneg η L g),
      sparseTransformPriorKernel_def]
    split_ifs with h
    · rw [← Real.exp_sum]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsum_abs : ∑ j : Fin n, |g j| ≤ (n : ℝ) * ‖g‖ :=
        (Finset.sum_le_sum fun j _ ↦ norm_le_pi_norm g j).trans_eq (by simp)
      rw [← Finset.mul_sum, show -r * ∑ j, |g j| = -(c * (∑ j, |g j|) / ((n : ℝ) * η)) by
        dsimp [r]; ring, neg_div, neg_le_neg_iff]
      calc
        c * (∑ j : Fin n, |g j|) / ((n : ℝ) * η)
            ≤ c * ((n : ℝ) * ‖g‖) / ((n : ℝ) * η) := by gcongr
        _ = c * ‖g‖ / η := by field_simp [(Nat.cast_pos.mpr hn).ne', hη.ne']
        _ ≤ (∑ i : Fin k, |(L *ᵥ g) i|) / η := by gcongr; exact hbound g
    · positivity

/-- When `0 < η` and `L` has trivial kernel, `∫ g, sparseTransformPriorKernel η L g > 0`. -/
theorem integral_sparseTransformPriorKernel_pos {n k : ℕ} {η : ℝ} (hη : 0 < η)
    {L : Matrix (Fin k) (Fin n) ℝ} (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥) :
    0 < ∫ g : Fin n → ℝ, sparseTransformPriorKernel η L g := by
  rw [integral_pos_iff_support_of_nonneg (sparseTransformPriorKernel_nonneg η L)
    (integrable_sparseTransformPriorKernel hη hL)]
  have hsub : Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) ⊆
      Function.support (sparseTransformPriorKernel η L) := fun g hg ↦ by
    rw [Function.mem_support, sparseTransformPriorKernel_of_pos hη L (fun j ↦ (hg j trivial).1)]
    positivity
  have hpos : 0 < (volume : Measure (Fin n → ℝ))
      (Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)) := by
    rw [volume_pi_pi]; simp [Real.volume_Ioo]
  exact hpos.trans_le (measure_mono hsub)

/-! ### Transform-domain CVBL posteriors & scale-mixture marginalization (`subsec:edgeL1`) -/

/-- Unnormalized transform-domain CVBL posterior kernel over `(g, φ, η)` before gamma hyperprior
weighting. -/
def cvblEdgePosteriorKernel {m n k : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℂ)
    (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ) (g φ : Fin n → ℝ) (η : ℝ) : ℝ :=
  complexLikelihood σ F (splitMagPhase g φ) y *
    sparseTransformPriorKernel η L g * uniformPhasePriorPDF φ

/-- Defining formula for `cvblEdgePosteriorKernel`. -/
theorem cvblEdgePosteriorKernel_def {m n k : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℂ)
    (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ) (g φ : Fin n → ℝ) (η : ℝ) :
    cvblEdgePosteriorKernel σ F L y g φ η =
      complexLikelihood σ F (splitMagPhase g φ) y *
        sparseTransformPriorKernel η L g * uniformPhasePriorPDF φ := by
  rw [cvblEdgePosteriorKernel]

/-- `cvblEdgePosteriorKernel` is nonnegative everywhere. -/
theorem cvblEdgePosteriorKernel_nonneg {m n k : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℂ)
    (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ) (g φ : Fin n → ℝ) (η : ℝ) :
    0 ≤ cvblEdgePosteriorKernel σ F L y g φ η := by
  rw [cvblEdgePosteriorKernel_def]
  exact mul_nonneg (mul_nonneg (complexLikelihood_nonneg _ _ _ _)
    (sparseTransformPriorKernel_nonneg _ _ _)) (uniformPhasePriorPDF_nonneg _)

/-- `cvblEdgePosteriorKernel` vanishes outside the positive orthant `0 < g`. -/
@[simp]
theorem cvblEdgePosteriorKernel_of_not_pos {m n k : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℂ)
    (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ) {g : Fin n → ℝ} (hg : ¬ ∀ j, 0 < g j)
    (φ : Fin n → ℝ) (η : ℝ) :
    cvblEdgePosteriorKernel σ F L y g φ η = 0 := by
  rw [cvblEdgePosteriorKernel_def, sparseTransformPriorKernel_def,
    ite_eq_right (fun h ↦ hg h.2), mul_zero, zero_mul]

/-- Explicit exponential form of `cvblEdgePosteriorKernel` on `0 < g` and `φ ∈ [-π, π)^n` when
`0 < σ` and `0 < η`. -/
theorem cvblEdgePosteriorKernel_of_pos {m n k : ℕ} {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (F : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ)
    {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) {φ : Fin n → ℝ}
    (hφ : ∀ i, φ i ∈ Set.Ico (-Real.pi) Real.pi) :
    cvblEdgePosteriorKernel σ F L y g φ η =
      ((Real.pi ^ m * σ ^ (2 * m))⁻¹ * (2 * η)⁻¹ ^ k * (2 * Real.pi)⁻¹ ^ n) *
        Real.exp (-‖WithLp.toLp 2 (y - F *ᵥ splitMagPhase g φ)‖ ^ 2 / σ ^ 2 -
          (∑ i, |(L *ᵥ g) i|) / η) := by
  have hnorm : ∑ i, ‖(y - F *ᵥ splitMagPhase g φ) i‖ ^ 2 =
      ‖WithLp.toLp 2 (y - F *ᵥ splitMagPhase g φ)‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
  rw [cvblEdgePosteriorKernel_def, complexLikelihood_of_pos hσ,
    sparseTransformPriorKernel_of_pos hη L hg,
    uniformPhasePriorPDF_of_mem (Set.mem_univ_pi.mpr hφ), hnorm, one_div]
  calc
    (Real.pi ^ m * σ ^ (2 * m))⁻¹ *
        Real.exp (-(‖WithLp.toLp 2 (y - F *ᵥ splitMagPhase g φ)‖ ^ 2) / σ ^ 2) *
        ((2 * η)⁻¹ ^ k * Real.exp (-(∑ i, |(L *ᵥ g) i|) / η)) * (2 * Real.pi)⁻¹ ^ n
      = ((Real.pi ^ m * σ ^ (2 * m))⁻¹ * (2 * η)⁻¹ ^ k * (2 * Real.pi)⁻¹ ^ n) *
          (Real.exp (-(‖WithLp.toLp 2 (y - F *ᵥ splitMagPhase g φ)‖ ^ 2) / σ ^ 2) *
            Real.exp (-(∑ i, |(L *ᵥ g) i|) / η)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- Hierarchical joint posterior kernel for the transform-domain CVBL model over
`(g, φ, τSq, ηInvSq)`. -/
def cvblEdgeJointPosteriorKernel {m n k : ℕ} (r δ σ : ℝ) (F : Matrix (Fin m) (Fin n) ℂ)
    (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ) (g φ : Fin n → ℝ) (τSq : Fin k → ℝ)
    (ηInvSq : ℝ) : ℝ :=
  if ∀ j, 0 < g j then
    complexLikelihood σ F (splitMagPhase g φ) y * uniformPhasePriorPDF φ *
      rvblPriorKernel L τSq g * rvblTauSqHyperpriorPDF ηInvSq τSq *
      gammaHyperpriorPDF r δ ηInvSq
  else 0

/-- Defining formula for `cvblEdgeJointPosteriorKernel`. -/
theorem cvblEdgeJointPosteriorKernel_def {m n k : ℕ} (r δ σ : ℝ) (F : Matrix (Fin m) (Fin n) ℂ)
    (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ) (g φ : Fin n → ℝ) (τSq : Fin k → ℝ)
    (ηInvSq : ℝ) :
    cvblEdgeJointPosteriorKernel r δ σ F L y g φ τSq ηInvSq =
      if ∀ j, 0 < g j then
        complexLikelihood σ F (splitMagPhase g φ) y * uniformPhasePriorPDF φ *
          rvblPriorKernel L τSq g * rvblTauSqHyperpriorPDF ηInvSq τSq *
          gammaHyperpriorPDF r δ ηInvSq
      else 0 := by rw [cvblEdgeJointPosteriorKernel]

/-- Explicit formula for `cvblEdgeJointPosteriorKernel` when `∀ j, 0 < g j`. -/
@[simp]
theorem cvblEdgeJointPosteriorKernel_of_pos {m n k : ℕ} (r δ σ : ℝ)
    (F : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ)
    {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) (φ : Fin n → ℝ) (τSq : Fin k → ℝ) (ηInvSq : ℝ) :
    cvblEdgeJointPosteriorKernel r δ σ F L y g φ τSq ηInvSq =
      complexLikelihood σ F (splitMagPhase g φ) y * uniformPhasePriorPDF φ *
        rvblPriorKernel L τSq g * rvblTauSqHyperpriorPDF ηInvSq τSq *
        gammaHyperpriorPDF r δ ηInvSq := by
  rw [cvblEdgeJointPosteriorKernel_def, ite_eq_left hg]

/-- `cvblEdgeJointPosteriorKernel` vanishes outside the positive orthant `0 < g`. -/
@[simp]
theorem cvblEdgeJointPosteriorKernel_of_not_pos {m n k : ℕ} (r δ σ : ℝ)
    (F : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ)
    {g : Fin n → ℝ} (hg : ¬ ∀ j, 0 < g j) (φ : Fin n → ℝ) (τSq : Fin k → ℝ) (ηInvSq : ℝ) :
    cvblEdgeJointPosteriorKernel r δ σ F L y g φ τSq ηInvSq = 0 := by
  rw [cvblEdgeJointPosteriorKernel_def, ite_eq_right hg]

/-- `cvblEdgeJointPosteriorKernel` is nonnegative everywhere. -/
theorem cvblEdgeJointPosteriorKernel_nonneg {m n k : ℕ} (r δ σ : ℝ)
    (F : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ)
    (g φ : Fin n → ℝ) (τSq : Fin k → ℝ) (ηInvSq : ℝ) :
    0 ≤ cvblEdgeJointPosteriorKernel r δ σ F L y g φ τSq ηInvSq := by
  rw [cvblEdgeJointPosteriorKernel_def]
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (complexLikelihood_nonneg _ _ _ _) (uniformPhasePriorPDF_nonneg _))
      (rvblPriorKernel_nonneg _ _ _)) (rvblTauSqHyperpriorPDF_nonneg _ _))
      (gammaHyperpriorPDF_nonneg _ _ _)
  · exact le_rfl

/-- Integrating `cvblEdgeJointPosteriorKernel` at `ηInvSq = η⁻¹ ^ 2` over `τSq ∈ (0, ∞)^k`
recovers `(2π)^(k/2) * cvblEdgePosteriorKernel σ F L y g φ η * gammaHyperpriorPDF r δ (η⁻¹ ^ 2)`.
-/
theorem integral_cvblEdgeJointPosteriorKernel_tauSq {m n k : ℕ} (r δ σ : ℝ)
    (F : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ)
    (g φ : Fin n → ℝ) {η : ℝ} (hη : 0 < η) :
    ∫ τSq in Set.univ.pi (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)),
        cvblEdgeJointPosteriorKernel r δ σ F L y g φ τSq (η⁻¹ ^ 2) =
      (2 * Real.pi) ^ ((k : ℝ) / 2) *
        cvblEdgePosteriorKernel σ F L y g φ η * gammaHyperpriorPDF r δ (η⁻¹ ^ 2) := by
  by_cases hg : ∀ j, 0 < g j
  · have hfn : (fun τSq : Fin k → ℝ ↦
        cvblEdgeJointPosteriorKernel r δ σ F L y g φ τSq (η⁻¹ ^ 2)) =
        fun τSq ↦ (complexLikelihood σ F (splitMagPhase g φ) y * uniformPhasePriorPDF φ *
            gammaHyperpriorPDF r δ (η⁻¹ ^ 2)) *
          (rvblPriorKernel L τSq g * rvblTauSqHyperpriorPDF (η⁻¹ ^ 2) τSq) := by
      funext τSq; rw [cvblEdgeJointPosteriorKernel_of_pos _ _ _ _ _ _ hg]; ring
    rw [hfn, integral_const_mul, integral_rvblPriorKernel_mul_hyperprior hη L g,
      ← sparseTransformPriorKernel_eq_prod_laplacePDFReal hη L hg, cvblEdgePosteriorKernel_def]
    ring
  · simp [hg]

/-! ### Full conditionals of `cvblEdgeJointPosteriorKernel` (`alg:propMethod`) -/

/-- Multiplying `phaseDiag φ` by a real vector `g` (coerced to `ℂ`) recovers `splitMagPhase g φ`. -/
@[simp]
theorem phaseDiag_mulVec_ofReal {n : ℕ} (g φ : Fin n → ℝ) :
    phaseDiag φ *ᵥ (fun j ↦ (g j : ℂ)) = splitMagPhase g φ := by
  ext j; rw [phaseDiag_def, Matrix.mulVec_diagonal, splitMagPhase_apply]; ring_nf

/-- Full conditional of `g` in the transform-domain CVBL model: as a function of `g`,
`cvblEdgeJointPosteriorKernel` is a positive multiple of the positive-orthant indicator of
`magpostKernel L F σ τSq φ y g`. -/
theorem cvblEdge_g_cond_eq_const_mul_magpostKernel {m n k : ℕ} {r δ σ ηInvSq : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ)
    {φ : Fin n → ℝ} (hφ : ∀ i, φ i ∈ Set.Ico (-Real.pi) Real.pi)
    {τSq : Fin k → ℝ} (hτ : ∀ j, 0 < τSq j) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Fin n → ℝ,
      cvblEdgeJointPosteriorKernel r δ σ F L y g φ τSq ηInvSq =
        C * (if ∀ j, 0 < g j then magpostKernel L F σ τSq φ y g else 0) := by
  have hdet : 0 < (Matrix.diagonal τSq).det := by
    rw [Matrix.det_diagonal]; exact Finset.prod_pos fun j _ ↦ hτ j
  have htau_pos : 0 < rvblTauSqHyperpriorPDF ηInvSq τSq := by
    rw [rvblTauSqHyperpriorPDF_of_pos hη]
    exact Finset.prod_pos fun j _ ↦
      ProbabilityTheory.exponentialPDFReal_pos (by positivity) (hτ j)
  have hgam_pos : 0 < gammaHyperpriorPDF r δ ηInvSq := by
    rw [gammaHyperpriorPDF_of_pos hr hδ]; exact ProbabilityTheory.gammaPDFReal_pos hr hδ hη
  let C : ℝ := (Real.pi ^ m * σ ^ (2 * m))⁻¹ * (2 * Real.pi)⁻¹ ^ n *
    (Matrix.diagonal τSq).det ^ (-(1 : ℝ) / 2) *
    rvblTauSqHyperpriorPDF ηInvSq τSq * gammaHyperpriorPDF r δ ηInvSq
  refine ⟨C, by positivity, fun g ↦ ?_⟩
  by_cases hg : ∀ j, 0 < g j
  · have hvec : F *ᵥ splitMagPhase g φ = (F * phaseDiag φ) *ᵥ fun j ↦ (g j : ℂ) := by
      rw [← Matrix.mulVec_mulVec, phaseDiag_mulVec_ofReal]
    set A := ‖WithLp.toLp 2 y - WithLp.toLp 2 ((F * phaseDiag φ) *ᵥ fun j ↦ (g j : ℂ))‖ ^ 2
    have hnorm : ∑ i, ‖(y - F *ᵥ splitMagPhase g φ) i‖ ^ 2 = A := by
      dsimp [A]; rw [hvec, PiLp.norm_sq_eq_of_L2]; rfl
    rw [cvblEdgeJointPosteriorKernel_of_pos _ _ _ _ _ _ hg, ite_eq_left hg,
      complexLikelihood_of_pos hσ, uniformPhasePriorPDF_of_mem (Set.mem_univ_pi.mpr hφ),
      rvblPriorKernel_of_pos L hτ, hnorm, magpostKernel_def, magpostLogKernel_def, one_div]
    dsimp [C]
    set B := (L *ᵥ g) ⬝ᵥ (Matrix.diagonal (fun j ↦ (τSq j)⁻¹) *ᵥ (L *ᵥ g))
    have hexp : Real.exp (-A / σ ^ 2) * Real.exp (-2⁻¹ * B) =
        Real.exp (-A / σ ^ 2 - (1 / 2 : ℝ) * B) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (Real.pi ^ m * σ ^ (2 * m))⁻¹ * Real.exp (-A / σ ^ 2) * (2 * Real.pi)⁻¹ ^ n *
          ((Matrix.diagonal τSq).det ^ (-(1 : ℝ) / 2) * Real.exp (-2⁻¹ * B)) *
          rvblTauSqHyperpriorPDF ηInvSq τSq * gammaHyperpriorPDF r δ ηInvSq
        = (Real.pi ^ m * σ ^ (2 * m))⁻¹ * (2 * Real.pi)⁻¹ ^ n *
            (Matrix.diagonal τSq).det ^ (-(1 : ℝ) / 2) *
            rvblTauSqHyperpriorPDF ηInvSq τSq * gammaHyperpriorPDF r δ ηInvSq *
            (Real.exp (-A / σ ^ 2) * Real.exp (-2⁻¹ * B)) := by ring
      _ = _ := by rw [hexp]
  · simp [hg]

private lemma isOpen_posOrthant_euclidean (n : ℕ) :
    IsOpen {g : EuclideanSpace ℝ (Fin n) | ∀ j, 0 < g.ofLp j} := by
  rw [show {g : EuclideanSpace ℝ (Fin n) | ∀ j, 0 < g.ofLp j} =
    ⋂ j : Fin n, (fun g : EuclideanSpace ℝ (Fin n) ↦ g.ofLp j) ⁻¹' Set.Ioi 0 by ext; simp]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ j)

/-- A non-degenerate multivariate Gaussian `N(m, S)` (`S.PosDef`) assigns strictly positive
probability mass to the positive orthant `{g | ∀ j, 0 < g_j}`. -/
theorem multivariateGaussian_posOrthant_pos {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    0 < (ProbabilityTheory.multivariateGaussian m S)
      {g : EuclideanSpace ℝ (Fin n) | ∀ j, 0 < g.ofLp j} := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {g | ∀ j, 0 < g.ofLp j}
  have hU_open : IsOpen U := isOpen_posOrthant_euclidean n
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
    withDensity_apply _ hU_open.measurableSet,
    lintegral_pos_iff_support (TauCeti.Probability.measurable_multivariateGaussianPDF m S),
    show Function.support (TauCeti.Probability.multivariateGaussianPDF m S) = Set.univ from
      Set.ext fun g ↦ ⟨fun _ ↦ trivial,
        fun _ ↦ (TauCeti.Probability.multivariateGaussianPDF_pos hS.det_pos m g).ne'⟩,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact hU_open.measure_pos volume ⟨WithLp.toLp 2 (fun _ ↦ 1), fun _ ↦ one_pos⟩

private lemma tilted_restrict_log_eq_tilted_of_eq_const_mul_exp {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {S : Set α} (hS : MeasurableSet S) {f h : α → ℝ} {C : ℝ} (hC : 0 < C)
    (heq : ∀ x ∈ S, f x = C * Real.exp (h x)) :
    (μ.restrict S).tilted (fun x ↦ Real.log (f x)) = (μ.restrict S).tilted h := by
  have hexp : EqOn (fun x ↦ Real.exp (Real.log (f x))) (fun x ↦ C * Real.exp (h x)) S :=
    fun x hx ↦ by
      dsimp only
      rw [Real.exp_log (by rw [heq x hx]; exact mul_pos hC (Real.exp_pos _)), heq x hx]
  have hint : ∫ y in S, Real.exp (Real.log (f y)) ∂μ = C * ∫ y in S, Real.exp (h y) ∂μ := by
    rw [setIntegral_congr_fun hS hexp, integral_const_mul]
  rw [Measure.tilted, Measure.tilted]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  have hexp_x : Real.exp (Real.log (f x)) = C * Real.exp (h x) := hexp hx
  rw [hexp_x, hint, mul_div_mul_left _ _ hC.ne']

/-- Exactness of positive-orthant rejection sampling: conditioning
`multivariateGaussian (WithLp.toLp 2 ḡ) Γ⁻¹` on `{g | ∀ j, 0 < g_j}` yields the restricted
Lebesgue measure tilted by `log (cvblEdgeJointPosteriorKernel ...)`. -/
theorem cond_multivariateGaussian_posOrthant_eq_tilted_cvblEdge_g {m n k : ℕ}
    {r δ σ ηInvSq : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin m) (Fin n) ℂ) {L : Matrix (Fin k) (Fin n) ℝ}
    (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥) (y : Fin m → ℂ)
    {φ : Fin n → ℝ} (hφ : ∀ i, φ i ∈ Set.Ico (-Real.pi) Real.pi)
    {τSq : Fin k → ℝ} (hτ : ∀ j, 0 < τSq j) :
    let U : Set (EuclideanSpace ℝ (Fin n)) := {g | ∀ j, 0 < g.ofLp j}
    (ProbabilityTheory.multivariateGaussian
      (WithLp.toLp 2 (cvblMagMean L F σ τSq φ y))
      (cvblMagPrecision L F σ τSq φ)⁻¹)[|U] =
      (volume.restrict U).tilted (fun g ↦
        Real.log (cvblEdgeJointPosteriorKernel r δ σ F L y g.ofLp φ τSq ηInvSq)) := by
  intro U
  have hU : MeasurableSet U := (isOpen_posOrthant_euclidean n).measurableSet
  set gbar := WithLp.toLp 2 (cvblMagMean L F σ τSq φ y)
  set Γinv := (cvblMagPrecision L F σ τSq φ)⁻¹
  have hΓinv : Γinv.PosDef := (posDef_cvblMagPrecision L F hσ hτ hL φ).inv
  set p := TauCeti.Probability.multivariateGaussianPDFReal gbar Γinv
  obtain ⟨C₁, hC₁, hg_cond⟩ :=
    cvblEdge_g_cond_eq_const_mul_magpostKernel hr hδ hσ hη F L y hφ hτ
  have hC : 0 < C₁ * magpostConst L F σ τSq φ y :=
    mul_pos hC₁ (magpostConst_pos L F hσ hτ hL φ y)
  have hp_pos : ∀ g, 0 < p g := fun g ↦
    TauCeti.Probability.multivariateGaussianPDFReal_pos hΓinv.det_pos gbar g
  have hker_eq : ∀ g ∈ U,
      cvblEdgeJointPosteriorKernel r δ σ F L y g.ofLp φ τSq ηInvSq =
        (C₁ * magpostConst L F σ τSq φ y) * Real.exp (Real.log (p g)) := fun g hg ↦ by
    have hg' : ∀ j, 0 < g.ofLp j := hg
    rw [hg_cond g.ofLp, ite_eq_left hg',
      magpost_eq_const_mul_multivariateGaussianPDFReal L F hσ hτ hL φ y g.ofLp,
      Real.exp_log (hp_pos g)]
    dsimp [p]; ring
  rw [tilted_restrict_log_eq_tilted_of_eq_const_mul_exp volume hU hC hker_eq]
  have hν : ProbabilityTheory.multivariateGaussian gbar Γinv =
      volume.withDensity (fun g ↦ ENNReal.ofReal (p g)) := by
    simpa only [TauCeti.Probability.multivariateGaussianPDF_def] using
      TauCeti.Probability.multivariateGaussian_eq_withDensity hΓinv gbar
  have hint_U : IntegrableOn p U volume :=
    (TauCeti.Probability.integrable_of_eq_withDensity hν
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal gbar Γinv).aemeasurable
      (ae_of_all _ fun g ↦ (hp_pos g).le)).integrableOn
  have hmass_eq : (ProbabilityTheory.multivariateGaussian gbar Γinv) U =
      ENNReal.ofReal (∫ x in U, p x) := by
    rw [hν, withDensity_apply _ hU,
      ← ofReal_integral_eq_lintegral_ofReal hint_U (ae_of_all _ fun x ↦ (hp_pos x).le)]
  have hint_pos : 0 < ∫ x in U, p x :=
    ENNReal.ofReal_pos.mp (hmass_eq ▸ multivariateGaussian_posOrthant_pos gbar hΓinv)
  rw [ProbabilityTheory.cond, hmass_eq, hν, restrict_withDensity hU, Measure.tilted,
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hint_pos).ne')]
  congr 1; funext g
  have hexp_p : (fun x ↦ Real.exp (Real.log (p x))) = p := funext fun x ↦ Real.exp_log (hp_pos x)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos hint_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hint_pos.le), inv_mul_eq_div, hexp_p,
    Real.exp_log (hp_pos g)]

private lemma cvblEdge_eq_const_mul_rvbl {m n k : ℕ} {σ : ℝ} (hσ : 0 < σ) (r δ : ℝ)
    (F : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ)
    {g : Fin n → ℝ} (hg : ∀ i, 0 < g i) {φ : Fin n → ℝ}
    (hφ : ∀ i, φ i ∈ Set.Ico (-Real.pi) Real.pi) :
    let c₀ := complexLikelihood σ F (splitMagPhase g φ) y * uniformPhasePriorPDF φ /
      rvblLikelihoodPDF 1 (0 : Matrix (Fin 1) (Fin n) ℝ) g 0
    0 < c₀ ∧ ∀ (τSq : Fin k → ℝ) (ηInvSq : ℝ),
      cvblEdgeJointPosteriorKernel r δ σ F L y g φ τSq ηInvSq =
        c₀ * rvblJointPosteriorKernel r δ 1 (0 : Matrix (Fin 1) (Fin n) ℝ) L 0 g τSq ηInvSq := by
  intro c₀
  have hlike1 : 0 < complexLikelihood σ F (splitMagPhase g φ) y := by
    rw [complexLikelihood_of_pos hσ]; positivity
  have hphase : 0 < uniformPhasePriorPDF φ := by
    rw [uniformPhasePriorPDF_of_mem (Set.mem_univ_pi.mpr hφ)]; positivity
  have hlike2 : 0 < rvblLikelihoodPDF 1 (0 : Matrix (Fin 1) (Fin n) ℝ) g 0 := by
    rw [rvblLikelihoodPDF_of_pos one_pos]; positivity
  refine ⟨div_pos (mul_pos hlike1 hphase) hlike2, fun τSq ηInvSq ↦ ?_⟩
  rw [cvblEdgeJointPosteriorKernel_of_pos _ _ _ _ _ _ hg, rvblJointPosteriorKernel_def]
  dsimp [c₀]; field_simp [hlike2.ne']

/-- Full conditional density for `ν_j² = (τ_j²)⁻¹` in the transform-domain CVBL model when
`(L *ᵥ g) j ≠ 0`. -/
theorem cvblEdge_tauInv_cond_eq_const_mul_inverseGaussianPDFReal {m n k : ℕ}
    {r δ σ ηInvSq : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ)
    {g : Fin n → ℝ} (hg : ∀ i, 0 < g i) {φ : Fin n → ℝ}
    (hφ : ∀ i, φ i ∈ Set.Ico (-Real.pi) Real.pi) {τSq : Fin k → ℝ} (j : Fin k)
    (hτ : ∀ i ≠ j, 0 < τSq i) (hlg : (L *ᵥ g) j ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ νSq : ℝ,
      cvblEdgeJointPosteriorKernel r δ σ F L y g φ (Function.update τSq j νSq⁻¹) ηInvSq *
          νSq ^ (-2 : ℝ) =
        C * TauCeti.Probability.inverseGaussianPDFReal
          (Real.sqrt (ηInvSq / (L *ᵥ g) j ^ 2)) ηInvSq νSq := by
  obtain ⟨C₁, hC₁, hrvbl⟩ := rvbl_tauInv_cond_eq_const_mul_inverseGaussianPDFReal
    hr hδ one_pos hη (0 : Matrix (Fin 1) (Fin n) ℝ) L 0 g j hτ hlg
  obtain ⟨hc₀, hbridge⟩ := cvblEdge_eq_const_mul_rvbl hσ r δ F L y hg hφ
  refine ⟨_ * C₁, mul_pos hc₀ hC₁, fun νSq ↦ ?_⟩
  rw [hbridge (Function.update τSq j νSq⁻¹) ηInvSq, mul_assoc, hrvbl νSq, ← mul_assoc]

/-- Degenerate `Gamma(1/2, ηInvSq / 2)` conditional for `τ_j²` in the transform-domain CVBL model
when `(L *ᵥ g) j = 0`. -/
theorem cvblEdge_tau_cond_zero_eq_const_mul_gammaPDFReal {m n k : ℕ}
    {r δ σ ηInvSq : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ)
    {g : Fin n → ℝ} (hg : ∀ i, 0 < g i) {φ : Fin n → ℝ}
    (hφ : ∀ i, φ i ∈ Set.Ico (-Real.pi) Real.pi) {τSq : Fin k → ℝ} (j : Fin k)
    (hτ : ∀ i ≠ j, 0 < τSq i) (hlg : (L *ᵥ g) j = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ τjSq : ℝ,
      cvblEdgeJointPosteriorKernel r δ σ F L y g φ (Function.update τSq j τjSq) ηInvSq =
        C * ProbabilityTheory.gammaPDFReal (1 / 2) (ηInvSq / 2) τjSq := by
  obtain ⟨C₁, hC₁, hrvbl⟩ := rvbl_tau_cond_zero_eq_const_mul_gammaPDFReal
    hr hδ one_pos hη (0 : Matrix (Fin 1) (Fin n) ℝ) L 0 g j hτ hlg
  obtain ⟨hc₀, hbridge⟩ := cvblEdge_eq_const_mul_rvbl hσ r δ F L y hg hφ
  refine ⟨_ * C₁, mul_pos hc₀ hC₁, fun τjSq ↦ ?_⟩
  rw [hbridge (Function.update τSq j τjSq) ηInvSq, hrvbl τjSq, ← mul_assoc]

/-- Conjugate `Gamma(r + k, δ + 2⁻¹ * ∑ j, τSq j)` conditional for `η⁻²` in the transform-domain
CVBL model. -/
theorem cvblEdge_etaInvSq_cond_eq_const_mul_gammaPDFReal {m n k : ℕ}
    {r δ σ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ)
    (F : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ)
    {g : Fin n → ℝ} (hg : ∀ i, 0 < g i) {φ : Fin n → ℝ}
    (hφ : ∀ i, φ i ∈ Set.Ico (-Real.pi) Real.pi) {τSq : Fin k → ℝ} (hτ : ∀ j, 0 < τSq j) :
    ∃ C : ℝ, 0 < C ∧ ∀ ηInvSq : ℝ, 0 < ηInvSq →
      cvblEdgeJointPosteriorKernel r δ σ F L y g φ τSq ηInvSq =
        C * ProbabilityTheory.gammaPDFReal (r + k) (δ + 2⁻¹ * ∑ j, τSq j) ηInvSq := by
  obtain ⟨C₁, hC₁, hrvbl⟩ := rvbl_etaInvSq_cond_eq_const_mul_gammaPDFReal
    hr hδ one_pos (0 : Matrix (Fin 1) (Fin n) ℝ) L 0 g hτ
  obtain ⟨hc₀, hbridge⟩ := cvblEdge_eq_const_mul_rvbl hσ r δ F L y hg hφ
  refine ⟨_ * C₁, mul_pos hc₀ hC₁, fun ηInvSq hη ↦ ?_⟩
  rw [hbridge τSq ηInvSq, hrvbl ηInvSq hη, ← mul_assoc]

/-- Coordinatewise unit-torus map `φ ↦ (j ↦ Circle.exp (φ j))` realizing `θ = e^{iφ}` on `Circle`.
-/
def unitTorusEmbed {n : ℕ} (φ : Fin n → ℝ) : Fin n → Circle := fun j ↦ Circle.exp (φ j)

/-- Defining formula for `unitTorusEmbed`. -/
theorem unitTorusEmbed_def {n : ℕ} (φ : Fin n → ℝ) :
    unitTorusEmbed φ = fun j ↦ Circle.exp (φ j) := by
  ext j; rw [unitTorusEmbed]

/-- Coordinate evaluation of `unitTorusEmbed`. -/
@[simp]
theorem unitTorusEmbed_apply {n : ℕ} (φ : Fin n → ℝ) (j : Fin n) :
    unitTorusEmbed φ j = Circle.exp (φ j) := by rw [unitTorusEmbed_def]

/-- Complex coercion of `unitTorusEmbed φ j` equals `exp (φ_j i)`. -/
theorem coe_unitTorusEmbed_apply {n : ℕ} (φ : Fin n → ℝ) (j : Fin n) :
    ((unitTorusEmbed φ j : Circle) : ℂ) = Complex.exp ((φ j : ℂ) * Complex.I) := by
  rw [unitTorusEmbed_apply, Circle.coe_exp]

/-- Applying `F₂ = F * diag(g)` to the unit-torus realization `unitTorusEmbed φ` recovers
`F *ᵥ splitMagPhase g φ`. -/
theorem mul_diagonal_mulVec_unitTorusEmbed {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ)
    (g φ : Fin n → ℝ) :
    (F * Matrix.diagonal (fun j ↦ (g j : ℂ))) *ᵥ (fun j ↦ (unitTorusEmbed φ j : ℂ)) =
      F *ᵥ splitMagPhase g φ := by
  rw [← Matrix.mulVec_mulVec]; congr 1; ext j
  rw [Matrix.mulVec_diagonal, coe_unitTorusEmbed_apply, splitMagPhase_apply]; ring_nf

private lemma cvblEdge_phase_const_mul_exp {m n k : ℕ} {r δ σ ηInvSq : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ)
    {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) {τSq : Fin k → ℝ} (hτ : ∀ j, 0 < τSq j) :
    ∃ C : ℝ, 0 < C ∧ ∀ ψ : Fin n → ℝ,
      (∀ j, ψ j ∈ Set.Ico (-Real.pi) Real.pi) →
        cvblEdgeJointPosteriorKernel r δ σ F L y g ψ τSq ηInvSq =
          C * Real.exp (-‖WithLp.toLp 2
            (y - (F * Matrix.diagonal (fun s ↦ (g s : ℂ))) *ᵥ phaseVec ψ)‖ ^ 2 / σ ^ 2) := by
  have hdet : 0 < (Matrix.diagonal τSq).det := by
    rw [Matrix.det_diagonal]; exact Finset.prod_pos fun j _ ↦ hτ j
  have hprior : 0 < rvblPriorKernel L τSq g := by rw [rvblPriorKernel_of_pos L hτ]; positivity
  have htau : 0 < rvblTauSqHyperpriorPDF ηInvSq τSq := by
    rw [rvblTauSqHyperpriorPDF_of_pos hη]
    exact Finset.prod_pos fun j _ ↦
      ProbabilityTheory.exponentialPDFReal_pos (by positivity) (hτ j)
  have hgam : 0 < gammaHyperpriorPDF r δ ηInvSq := by
    rw [gammaHyperpriorPDF_of_pos hr hδ]; exact ProbabilityTheory.gammaPDFReal_pos hr hδ hη
  let C : ℝ := (Real.pi ^ m * σ ^ (2 * m))⁻¹ * (2 * Real.pi)⁻¹ ^ n *
    rvblPriorKernel L τSq g * rvblTauSqHyperpriorPDF ηInvSq τSq * gammaHyperpriorPDF r δ ηInvSq
  refine ⟨C, by positivity, fun ψ hψ ↦ ?_⟩
  have hvec : (F * Matrix.diagonal (fun s ↦ (g s : ℂ))) *ᵥ phaseVec ψ =
      F *ᵥ splitMagPhase g ψ := by rw [← mul_diagonal_mulVec_unitTorusEmbed]; rfl
  have hnorm : ∑ i, ‖(y - F *ᵥ splitMagPhase g ψ) i‖ ^ 2 =
      ‖WithLp.toLp 2 (y - (F * Matrix.diagonal (fun s ↦ (g s : ℂ))) *ᵥ phaseVec ψ)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, hvec]
  rw [cvblEdgeJointPosteriorKernel_of_pos _ _ _ _ _ _ hg, complexLikelihood_of_pos hσ,
    uniformPhasePriorPDF_of_mem (Set.mem_univ_pi.mpr hψ), hnorm, one_div, neg_div]
  dsimp [C]; ring

/-- Single-coordinate conditional of `cvblEdgeJointPosteriorKernel` for `ϕ_i` on `[-π, π)` equals
`vonMisesAngleMeasure (condVonMisesMu u v) (condVonMisesKappa u v)`. -/
theorem cvblEdge_phase_cond_eq_vonMises {m n k : ℕ} {r δ σ ηInvSq : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℂ)
    {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) {τSq : Fin k → ℝ} (hτ : ∀ j, 0 < τSq j)
    (a α : Fin n → Fin n → ℝ) (q φ₀ : Fin n → ℝ)
    (hA_polar : ∀ j l, ((F * Matrix.diagonal (fun s ↦ (g s : ℂ)))ᴴ *
        (F * Matrix.diagonal (fun s ↦ (g s : ℂ)))) j l =
      (a j l : ℂ) * Complex.exp ((α j l : ℂ) * Complex.I))
    (hq_polar : (F * Matrix.diagonal (fun s ↦ (g s : ℂ)))ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ₀ j : ℂ) * Complex.I))
    {ϕ : Fin n → ℝ} (i : Fin n) (hϕ : ∀ j ≠ i, ϕ j ∈ Set.Ico (-Real.pi) Real.pi) :
    let u := condVonMisesU σ a α q φ₀ ϕ i
    let v := condVonMisesV σ a α q φ₀ ϕ i
    (volume.restrict (Set.Ico (-Real.pi) Real.pi)).tilted
        (fun t ↦ Real.log (cvblEdgeJointPosteriorKernel r δ σ F L y g
          (Function.update ϕ i t) τSq ηInvSq)) =
      TauCeti.Probability.vonMisesAngleMeasure
        (condVonMisesMu u v : AddCircle (2 * Real.pi)) (condVonMisesKappa u v) := by
  intro u v
  obtain ⟨C, hC, hker⟩ := cvblEdge_phase_const_mul_exp hr hδ hσ hη F L y hg hτ
  have hmem : ∀ t ∈ Set.Ico (-Real.pi) Real.pi, ∀ j,
      Function.update ϕ i t j ∈ Set.Ico (-Real.pi) Real.pi := fun t ht j ↦ by
    by_cases hij : j = i
    · subst hij; simpa using ht
    · simpa [hij] using hϕ j hij
  rw [tilted_restrict_log_eq_tilted_of_eq_const_mul_exp volume measurableSet_Ico hC
    (fun t ht ↦ hker (Function.update ϕ i t) (hmem t ht))]
  exact (cond_phase_density_eq_vonMises F g y σ a α q φ₀ hA_polar hq_polar ϕ i).2.2

/-- Joint phase conditional of `cvblEdgeJointPosteriorKernel` on `[-π, π)^n` for unitary `F`
equals the product of independent von Mises laws `Measure.pi (fun i ↦ vonMisesAngleMeasure ...)`.
-/
theorem cvblEdge_phase_of_unitary_eq_pi_vonMisesAngleMeasure {n k : ℕ} {r δ σ ηInvSq : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < ηInvSq)
    (F : Matrix (Fin n) (Fin n) ℂ) (hF : Fᴴ * F = 1)
    (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin n → ℂ)
    {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) {τSq : Fin k → ℝ} (hτ : ∀ j, 0 < τSq j)
    (q φ₀ : Fin n → ℝ) (hq_nonneg : ∀ i, 0 ≤ q i)
    (hq : (F * Matrix.diagonal (fun j ↦ (g j : ℂ)))ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ₀ j : ℂ) * Complex.I)) :
    (volume.restrict (Set.univ.pi (fun _ : Fin n ↦ Set.Ico (-Real.pi) Real.pi))).tilted
        (fun ψ ↦ Real.log (cvblEdgeJointPosteriorKernel r δ σ F L y g ψ τSq ηInvSq)) =
      Measure.pi (fun i ↦
        TauCeti.Probability.vonMisesAngleMeasure
          (φ₀ i : AddCircle (2 * Real.pi)) (2 / σ ^ 2 * q i)) := by
  obtain ⟨C, hC, hker⟩ := cvblEdge_phase_const_mul_exp hr hδ hσ hη F L y hg hτ
  let S : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n ↦ Set.Ico (-Real.pi) Real.pi)
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hnorm_eq : ∀ ψ ∈ S, cvblEdgeJointPosteriorKernel r δ σ F L y g ψ τSq ηInvSq =
      C * Real.exp (-(∑ j, ‖y j - ((F * Matrix.diagonal (fun s ↦ (g s : ℂ))) *ᵥ
        fun s ↦ Complex.exp ((ψ s : ℂ) * Complex.I)) j‖ ^ 2) / σ ^ 2) := fun ψ hψ ↦ by
    rw [hker ψ (Set.mem_univ_pi.mp hψ), PiLp.norm_sq_eq_of_L2, phaseVec_def]
    simp only [Pi.sub_apply, neg_div]
  rw [tilted_restrict_log_eq_tilted_of_eq_const_mul_exp volume hS hC hnorm_eq]
  exact tilted_phase_of_unitary_eq_pi_vonMisesAngleMeasure F hF g y q φ₀ hq_nonneg hq σ

/-- Pushing `rademacherMeasure.prod (uniformMeasure 0 1)` forward along the `+ μ`-shifted
Best–Fisher proposal `p ↦ (bestFisherProposalAngle κ p.1 p.2 + μ : AddCircle (2π))` for `0 < κ`
yields `wrappedCauchyMeasure μ (bestFisherGamma κ)`. -/
theorem map_bestFisherProposalAngle_add_loc_eq_wrappedCauchyMeasure {κ : ℝ} (hκ : 0 < κ)
    (μ : ℝ) :
    (TauCeti.Probability.rademacherMeasure.prod (TauCeti.Probability.uniformMeasure 0 1)).map
        (fun p : ℝ × ℝ ↦
          ((bestFisherProposalAngle κ p.1 p.2 + μ : ℝ) : AddCircle (2 * Real.pi))) =
      TauCeti.Probability.wrappedCauchyMeasure
        (μ : AddCircle (2 * Real.pi)) (bestFisherGamma κ) := by
  have hprop_m : Measurable (fun p : ℝ × ℝ ↦ bestFisherProposalAngle κ p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ bestFisherProposalAngle κ p.1 p.2) = fun p ↦ p.1 * Real.arccos
        ((1 + bestFisherR κ * Real.cos (Real.pi * p.2)) /
          (bestFisherR κ + Real.cos (Real.pi * p.2))) from
      funext fun p ↦ bestFisherProposalAngle_def κ p.1 p.2]
    fun_prop
  have hcoe_angle : (TauCeti.Probability.wrappedCauchyAngleMeasure 0 (bestFisherGamma κ)).map
      ((↑) : ℝ → AddCircle (2 * Real.pi)) =
      TauCeti.Probability.wrappedCauchyMeasure 0 (bestFisherGamma κ) := by
    have hm1 : Measurable (fun θ : AddCircle (2 * Real.pi) ↦
        (AddCircle.equivIco (2 * Real.pi) (-Real.pi) θ : ℝ)) :=
      measurable_subtype_coe.comp
        (AddCircle.measurableEquivIco (2 * Real.pi) (-Real.pi)).measurable
    rw [TauCeti.Probability.wrappedCauchyAngleMeasure_def, Measure.map_map (by fun_prop) hm1,
      show (((↑) : ℝ → AddCircle (2 * Real.pi)) ∘
          fun θ ↦ (AddCircle.equivIco (2 * Real.pi) (-Real.pi) θ : ℝ)) = id from
        funext fun θ ↦ AddCircle.coe_equivIco, Measure.map_id]
  rw [show (fun p : ℝ × ℝ ↦
        ((bestFisherProposalAngle κ p.1 p.2 + μ : ℝ) : AddCircle (2 * Real.pi))) =
      ((· + (μ : AddCircle (2 * Real.pi))) ∘ ((↑) : ℝ → AddCircle (2 * Real.pi))) ∘
        (fun p : ℝ × ℝ ↦ bestFisherProposalAngle κ p.1 p.2) from
      funext fun p ↦ by simp [Function.comp_def],
    ← Measure.map_map (by fun_prop) hprop_m,
    map_bestFisherProposalAngle_eq_wrappedCauchyAngleMeasure hκ,
    ← Measure.map_map (by fun_prop) (by fun_prop), hcoe_angle,
    TauCeti.Probability.map_add_right_wrappedCauchyMeasure, zero_add]

/-! ### Point-mass hyperprior, composite-LASSO surrogate, test signal & Gibbs invariance -/

/-- Dirac point-mass hyperprior `δ(η - η̂)` on `ℝ`. -/
def deltaHyperpriorMeasure (ηHat : ℝ) : Measure ℝ := Measure.dirac ηHat

/-- Defining formula for `deltaHyperpriorMeasure`. -/
theorem deltaHyperpriorMeasure_def (ηHat : ℝ) :
    deltaHyperpriorMeasure ηHat = Measure.dirac ηHat := by rw [deltaHyperpriorMeasure]

/-- `deltaHyperpriorMeasure ηHat` is a probability measure. -/
instance isProbabilityMeasure_deltaHyperpriorMeasure (ηHat : ℝ) :
    IsProbabilityMeasure (deltaHyperpriorMeasure ηHat) := by
  rw [deltaHyperpriorMeasure_def]; infer_instance

/-- Integrating any function against `deltaHyperpriorMeasure ηHat` evaluates it at `ηHat`. -/
@[simp]
theorem integral_deltaHyperpriorMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ηHat : ℝ) (f : ℝ → E) :
    ∫ η, f η ∂deltaHyperpriorMeasure ηHat = f ηHat := by
  rw [deltaHyperpriorMeasure_def, integral_dirac]

/-- Diagonal unit-modulus phase matrix `Θ(z)` with `Θ_{jj} = z_j / ‖z_j‖` for `z_j ≠ 0` and `1`
at `z_j = 0`, used in the composite-LASSO ADMM surrogate. -/
def phaseSignDiag {n : ℕ} (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun j ↦ if z j = 0 then 1 else z j / (‖z j‖ : ℂ)

/-- Defining formula for `phaseSignDiag`. -/
theorem phaseSignDiag_def {n : ℕ} (z : Fin n → ℂ) :
    phaseSignDiag z = Matrix.diagonal fun j ↦ if z j = 0 then 1 else z j / (‖z j‖ : ℂ) := by
  rw [phaseSignDiag]

/-- Entrywise evaluation of `phaseSignDiag`. -/
@[simp]
theorem phaseSignDiag_apply {n : ℕ} (z : Fin n → ℂ) (i j : Fin n) :
    phaseSignDiag z i j =
      if i = j then (if z i = 0 then 1 else z i / (‖z i‖ : ℂ)) else 0 := by
  rw [phaseSignDiag_def, Matrix.diagonal_apply]

/-- `phaseSignDiag z` is unitary: `(phaseSignDiag z)ᴴ * phaseSignDiag z = 1`. -/
@[simp]
theorem phaseSignDiag_conjTranspose_mul_self {n : ℕ} (z : Fin n → ℂ) :
    (phaseSignDiag z)ᴴ * phaseSignDiag z = 1 := by
  rw [phaseSignDiag_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; ext j; simp only [Pi.star_apply]
  by_cases hz : z j = 0
  · simp [hz]
  · have hnorm : (‖z j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [ite_eq_right hz, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
      Complex.conj_mul', ← sq, div_self (pow_ne_zero 2 hnorm)]

/-- Multiplying `(phaseSignDiag z)ᴴ` by `z` extracts the coordinate moduli `j ↦ (‖z j‖ : ℂ)`. -/
@[simp]
theorem phaseSignDiag_conjTranspose_mulVec_self {n : ℕ} (z : Fin n → ℂ) :
    (phaseSignDiag z)ᴴ *ᵥ z = fun j ↦ (‖z j‖ : ℂ) := by
  ext j
  rw [phaseSignDiag_def, Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal, Pi.star_apply]
  by_cases hz : z j = 0
  · simp [hz]
  · have hnorm : (‖z j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [ite_eq_right hz, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
      Complex.conj_mul', sq, mul_div_cancel_right₀ _ hnorm]

/-- At a fixed point `Θ = phaseSignDiag z`, the composite-LASSO ADMM surrogate objective coincides
with `generalizedLassoObj F L y lam z`. -/
theorem compositeLassoSurrogate_self_eq_generalizedLassoObj {m n k : ℕ}
    (F : Matrix (Fin m) (Fin n) ℂ) (L : Matrix (Fin k) (Fin n) ℝ)
    (y : Fin m → ℂ) (lam : ℝ) (z : Fin n → ℂ) :
    ‖WithLp.toLp 2 (F *ᵥ z - y)‖ ^ 2 +
        lam * ∑ i, ‖((L.map Complex.ofReal) *ᵥ ((phaseSignDiag z)ᴴ *ᵥ z)) i‖ =
      generalizedLassoObj F L y lam z := by
  rw [phaseSignDiag_conjTranspose_mulVec_self, generalizedLassoObj_def]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcast : ((L.map Complex.ofReal) *ᵥ fun j ↦ (‖z j‖ : ℂ)) i =
      (((L *ᵥ fun j ↦ ‖z j‖) i : ℝ) : ℂ) := by simp [Matrix.mulVec, dotProduct]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

/-- 1D piecewise constant and piecewise smooth magnitude test function `f(t)`. -/
def sparseEdgeTestFunc (t : ℝ) : ℝ :=
  if -2.8 ≤ t ∧ t ≤ -2.1 then 2
  else if -1.6 ≤ t ∧ t ≤ -1.3 then 1.5
  else if 0 < t then 1 + (3 / 2 : ℝ) * Real.exp (((t - Real.pi / 2) / (2 / 3 : ℝ)) ^ 2)
  else 1

/-- Defining formula for `sparseEdgeTestFunc`. -/
theorem sparseEdgeTestFunc_def (t : ℝ) :
    sparseEdgeTestFunc t =
      if -2.8 ≤ t ∧ t ≤ -2.1 then 2
      else if -1.6 ≤ t ∧ t ≤ -1.3 then 1.5
      else if 0 < t then 1 + (3 / 2 : ℝ) * Real.exp (((t - Real.pi / 2) / (2 / 3 : ℝ)) ^ 2)
      else 1 := by rw [sparseEdgeTestFunc]

/-- `sparseEdgeTestFunc` is strictly positive everywhere on `ℝ`. -/
theorem sparseEdgeTestFunc_pos (t : ℝ) : 0 < sparseEdgeTestFunc t := by
  rw [sparseEdgeTestFunc_def]; split_ifs <;> positivity

/-- `sparseEdgeTestFunc` is locally constant (`HasDerivAt _ 0 t`) on `(-2.8, -2.1)`. -/
theorem hasDerivAt_sparseEdgeTestFunc_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-2.8) (-2.1)) :
    HasDerivAt sparseEdgeTestFunc 0 t := by
  have hev : sparseEdgeTestFunc =ᶠ[𝓝 t] fun _ ↦ (2 : ℝ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    rw [sparseEdgeTestFunc_def, ite_eq_left ⟨hx.1.le, hx.2.le⟩]
  exact (hasDerivAt_const t (2 : ℝ)).congr_of_eventuallyEq hev

/-- On `{t | 0 < t ∧ t ≠ π / 2}`, `sparseEdgeTestFunc` has nonzero derivative, confirming
non-sparsity in the first-order gradient domain for `t > 0`. -/
theorem deriv_sparseEdgeTestFunc_ne_zero {t : ℝ} (ht : 0 < t) (hne : t ≠ Real.pi / 2) :
    deriv sparseEdgeTestFunc t ≠ 0 := by
  have hev : sparseEdgeTestFunc =ᶠ[𝓝 t]
      fun x ↦ 1 + (3 / 2 : ℝ) *
        Real.exp (((x - Real.pi / 2) / (2 / 3 : ℝ)) * ((x - Real.pi / 2) / (2 / 3 : ℝ))) := by
    filter_upwards [Ioi_mem_nhds ht] with x (hx : 0 < x)
    rw [sparseEdgeTestFunc_def, ite_eq_right (fun h ↦ by linarith [h.2]),
      ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left hx, sq]
  have hlin : HasDerivAt (fun x : ℝ ↦ (x - Real.pi / 2) / (2 / 3 : ℝ)) (1 / (2 / 3 : ℝ)) t :=
    ((hasDerivAt_id t).sub_const (Real.pi / 2)).div_const (2 / 3 : ℝ)
  have hinner := hlin.mul hlin
  have hexp_d := (((Real.hasDerivAt_exp _).comp t hinner).const_mul (3 / 2 : ℝ)).const_add 1
  rw [(hexp_d.congr_of_eventuallyEq hev).deriv]
  intro h0
  simp only [Pi.mul_apply, ← sq] at h0
  have hprod : (27 / 4 : ℝ) * (t - Real.pi / 2) *
      Real.exp (((t - Real.pi / 2) / (2 / 3 : ℝ)) ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h1 | h2
  · rcases mul_eq_zero.mp h1 with h3 | h4
    · norm_num at h3
    · exact sub_ne_zero.mpr hne h4
  · exact (Real.exp_pos _).ne' h2

/-! ### Measure-level Gibbs coordinate-update invariance -/

/-- **Gibbs first-coordinate update invariance**: for `SFinite` base measures `μ₁, μ₂`, measurable
joint kernel `p : α × β → ℝ≥0∞`, and a measurable finite-measure transition family
`κ : β → Measure α` satisfying `(∫⁻ a, p (a, b) ∂μ₁) • κ b = μ₁.withDensity (fun a ↦ p (a, b))`,
resampling the first coordinate from `κ x.2` leaves `P = (μ₁.prod μ₂).withDensity p` invariant. -/
theorem gibbs_fst_step_invariant {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₁] [SFinite μ₂]
    {p : α × β → ℝ≥0∞} (hp : Measurable p) {κ : β → Measure α} (hκ_meas : Measurable κ)
    (hκ_fin : ∀ b, IsFiniteMeasure (κ b))
    (hκ_cond : ∀ b, (∫⁻ a, p (a, b) ∂μ₁) • κ b = μ₁.withDensity (fun a ↦ p (a, b))) :
    let P := (μ₁.prod μ₂).withDensity p
    P.bind (fun x : α × β ↦ (κ x.2).map (fun a' ↦ (a', x.2))) = P := by
  intro P
  let K : Kernel β α := ⟨κ, hκ_meas⟩
  have hsec_meas : ∀ {E : Set (α × β)}, MeasurableSet E →
      Measurable (fun b : β ↦ κ b ((fun a' ↦ (a', b)) ⁻¹' E)) := fun {E} hE ↦ by
    change Measurable (fun b : β ↦ K b (Prod.mk b ⁻¹' (Prod.swap ⁻¹' E)))
    exact Kernel.measurable_kernel_prodMk_left_of_finite (measurable_swap hE) hκ_fin
  have hstep_meas : Measurable (fun x : α × β ↦ (κ x.2).map (fun a' ↦ (a', x.2))) := by
    refine (Measure.measurable_of_measurable_coe
      (fun b : β ↦ (κ b).map (fun a' ↦ (a', b))) fun E hE ↦ ?_).comp measurable_snd
    rw [show (fun b : β ↦ ((κ b).map (fun a' ↦ (a', b))) E) =
        fun b ↦ κ b ((fun a' ↦ (a', b)) ⁻¹' E) from
      funext fun b ↦ Measure.map_apply (measurable_id.prodMk measurable_const) hE]
    exact hsec_meas hE
  ext E hE
  have hf_meas : Measurable (fun x : α × β ↦ ((κ x.2).map (fun a' ↦ (a', x.2))) E) := by
    rw [show (fun x : α × β ↦ ((κ x.2).map (fun a' ↦ (a', x.2))) E) =
        fun x ↦ κ x.2 ((fun a' ↦ (a', x.2)) ⁻¹' E) from
      funext fun x ↦ Measure.map_apply (measurable_id.prodMk measurable_const) hE]
    exact (hsec_meas hE).comp measurable_snd
  rw [Measure.bind_apply hE hstep_meas.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hp hf_meas]
  change ∫⁻ x : α × β, p x * ((κ x.2).map (fun a' ↦ (a', x.2))) E ∂(μ₁.prod μ₂) = P E
  rw [lintegral_prod_symm (fun x : α × β ↦ p x * ((κ x.2).map (fun a' ↦ (a', x.2))) E)
    (hp.mul hf_meas).aemeasurable]
  have hinner : ∀ b : β,
      ∫⁻ a, p (a, b) * ((κ b).map (fun a' ↦ (a', b))) E ∂μ₁ =
        ∫⁻ a, E.indicator p (a, b) ∂μ₁ := fun b ↦ by
    have hmk : Measurable (fun a' : α ↦ (a', b)) := measurable_id.prodMk measurable_const
    have hp_sec : Measurable (fun a : α ↦ p (a, b)) := hp.comp hmk
    rw [Measure.map_apply hmk hE, lintegral_mul_const _ hp_sec]
    have hcond_b := congrArg (fun ν : Measure α ↦ ν ((fun a' ↦ (a', b)) ⁻¹' E)) (hκ_cond b)
    simp only [smul_apply, smul_eq_mul, withDensity_apply _ (hmk hE)] at hcond_b
    rw [hcond_b, ← lintegral_indicator (hmk hE)]
    refine lintegral_congr fun a ↦ ?_
    by_cases ha : (a, b) ∈ E <;> simp [ha]
  simp_rw [hinner]
  rw [← lintegral_prod_symm (E.indicator p) (hp.indicator hE).aemeasurable,
    lintegral_indicator hE, ← withDensity_apply _ hE]

/-- **Gibbs second-coordinate update invariance**: symmetric counterpart of
`gibbs_fst_step_invariant` for resampling the second coordinate `b'` from `κ x.1`. -/
theorem gibbs_snd_step_invariant {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₁] [SFinite μ₂]
    {p : α × β → ℝ≥0∞} (hp : Measurable p) {κ : α → Measure β} (hκ_meas : Measurable κ)
    (hκ_fin : ∀ a, IsFiniteMeasure (κ a))
    (hκ_cond : ∀ a, (∫⁻ b, p (a, b) ∂μ₂) • κ a = μ₂.withDensity (fun b ↦ p (a, b))) :
    let P := (μ₁.prod μ₂).withDensity p
    P.bind (fun x : α × β ↦ (κ x.1).map (fun b' ↦ (x.1, b'))) = P := by
  let e : α × β ≃ᵐ β × α := MeasurableEquiv.prodComm
  intro P
  let p' : β × α → ℝ≥0∞ := p ∘ e.symm
  have hp' : Measurable p' := hp.comp e.symm.measurable
  have hmap_prod : (μ₂.prod μ₁).withDensity p' = P.map e := by
    symm
    rw [e.map_withDensity, show (e : α × β → β × α) = Prod.swap from rfl, Measure.prod_swap]
    rfl
  have hinv := gibbs_fst_step_invariant (μ₁ := μ₂) (μ₂ := μ₁) hp' hκ_meas hκ_fin hκ_cond
  dsimp only at hinv
  have hmap_back := congrArg (fun ν : Measure (β × α) ↦ ν.map e.symm) hinv
  have hpi_back : ((μ₂.prod μ₁).withDensity p').map e.symm = P := by
    rw [hmap_prod, Measure.map_map e.symm.measurable e.measurable,
      show (e.symm : β × α → α × β) ∘ e = id from funext e.symm_apply_apply, Measure.map_id]
  rw [hpi_back] at hmap_back
  have hstep_meas : Measurable (fun y : β × α ↦ (κ y.2).map (fun b' ↦ (b', y.2))) := by
    let K : Kernel α β := ⟨κ, hκ_meas⟩
    refine (Measure.measurable_of_measurable_coe
      (fun a : α ↦ (κ a).map (fun b' ↦ (b', a))) fun E hE ↦ ?_).comp measurable_snd
    rw [show (fun a : α ↦ ((κ a).map (fun b' ↦ (b', a))) E) =
        fun a ↦ K a (Prod.mk a ⁻¹' (Prod.swap ⁻¹' E)) from
      funext fun a ↦ Measure.map_apply (measurable_id.prodMk measurable_const) hE]
    exact Kernel.measurable_kernel_prodMk_left_of_finite (measurable_swap hE) hκ_fin
  have hf_step : Measurable (fun a : α × β ↦ (κ (e a).2).map (fun b' ↦ (b', (e a).2))) :=
    hstep_meas.comp e.measurable
  rw [hmap_prod, Measure.bind_map e.measurable.aemeasurable hstep_meas.aemeasurable,
    Measure.map_bind hf_step.aemeasurable e.symm.measurable.aemeasurable] at hmap_back
  refine Eq.trans ?_ hmap_back
  congr 1; funext x
  have hmk : Measurable (fun b' : β ↦ (b', (e x).2)) := measurable_id.prodMk measurable_const
  rw [Measure.map_map e.symm.measurable hmk]; rfl

private lemma smul_multivariateGaussian_eq_withDensity_of_const_mul {n : ℕ}
    {m : EuclideanSpace ℝ (Fin n)} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, f x = C * TauCeti.Probability.multivariateGaussianPDFReal m Q x) :
    (∫⁻ x, ENNReal.ofReal (f x)) • ProbabilityTheory.multivariateGaussian m Q =
      volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  have hν : ProbabilityTheory.multivariateGaussian m Q =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF m Q) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hQ m
  have hfn : (fun x ↦ ENNReal.ofReal (f x)) =
      fun x ↦ ENNReal.ofReal C * TauCeti.Probability.multivariateGaussianPDF m Q x := by
    funext x; rw [hf x, ENNReal.ofReal_mul hC, TauCeti.Probability.multivariateGaussianPDF_def]
  have hmass : ∫⁻ x, TauCeti.Probability.multivariateGaussianPDF m Q x = 1 := by
    have huniv := withDensity_apply (TauCeti.Probability.multivariateGaussianPDF m Q)
      (MeasurableSet.univ (α := EuclideanSpace ℝ (Fin n))) (μ := volume)
    rw [← hν, Measure.restrict_univ, measure_univ] at huniv; exact huniv.symm
  rw [hfn, lintegral_const_mul _ (TauCeti.Probability.measurable_multivariateGaussianPDF m Q),
    hmass, mul_one, hν, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]; rfl

private lemma tilted_log_eq_multivariateGaussian_aux {n : ℕ}
    {m : EuclideanSpace ℝ (Fin n)} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} (hC : 0 < C)
    (hf : ∀ x, f x = C * TauCeti.Probability.multivariateGaussianPDFReal m Q x) :
    volume.tilted (fun x ↦ Real.log (f x)) = ProbabilityTheory.multivariateGaussian m Q := by
  have hpos : ∀ x, 0 < f x := fun x ↦ by
    rw [hf x]; exact mul_pos hC (TauCeti.Probability.multivariateGaussianPDFReal_pos hQ.det_pos m x)
  have hν : ProbabilityTheory.multivariateGaussian m Q =
      volume.withDensity (fun x ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m Q x)) := by
    simpa only [TauCeti.Probability.multivariateGaussianPDF_def] using
      TauCeti.Probability.multivariateGaussian_eq_withDensity hQ m
  have hint : ∫ x : EuclideanSpace ℝ (Fin n),
      TauCeti.Probability.multivariateGaussianPDFReal m Q x = 1 := by
    have h1 := TauCeti.Probability.integrable_of_eq_withDensity hν
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal m Q).aemeasurable
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m Q))
    have hlint : ∫⁻ x, ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal m Q x) = 1 := by
      have huniv := withDensity_apply
        (fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m Q x))
        (MeasurableSet.univ (α := EuclideanSpace ℝ (Fin n))) (μ := volume)
      rw [← hν, Measure.restrict_univ, measure_univ] at huniv; exact huniv.symm
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦
      TauCeti.Probability.multivariateGaussianPDFReal_nonneg m Q _) zero_le_one).mp
      (by rw [ofReal_integral_eq_lintegral_ofReal h1
            (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m Q)),
          hlint, ENNReal.ofReal_one])
  have hexp : ∀ x, Real.exp (Real.log (f x)) = f x := fun x ↦ Real.exp_log (hpos x)
  have hZ : ∫ x, Real.exp (Real.log (f x)) = C := by
    simp_rw [hexp, hf, integral_const_mul, hint, mul_one]
  rw [Measure.tilted, hν]; congr 1; funext x
  rw [hexp x, hZ, hf x, mul_div_cancel_left₀ _ hC.ne']

private lemma measurable_exponentialPDFReal_two {α : Type*} [MeasurableSpace α]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ ProbabilityTheory.exponentialPDFReal (f a) (g a)) := by
  rw [show (fun a ↦ ProbabilityTheory.exponentialPDFReal (f a) (g a)) =
      fun a ↦ if 0 ≤ g a then (f a) ^ (1 : ℝ) / Real.Gamma 1 * (g a) ^ ((1 : ℝ) - 1) *
        Real.exp (-(f a * g a)) else 0 from funext fun _ ↦ rfl]
  exact Measurable.ite (measurableSet_Ici.preimage hg)
    ((((hf.pow_const _).div_const _).mul (hg.pow_const _)).mul ((hf.mul hg).neg.exp))
    measurable_const

private lemma measurable_rvblJointPosteriorKernel_prod {m n k : ℕ} (r δ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (F : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin k) (Fin n) ℝ)
    (y : Fin m → ℝ) :
    Measurable (fun s : (Fin n → ℝ) × (Fin k → ℝ) × ℝ ↦
      rvblJointPosteriorKernel r δ σ F L y s.1 s.2.1 s.2.2) := by
  have hlike : Continuous (fun s : (Fin n → ℝ) × (Fin k → ℝ) × ℝ ↦
      (2 * Real.pi * σ ^ 2) ^ (-(m : ℝ) / 2) *
        Real.exp (-(2 * σ ^ 2)⁻¹ * ∑ i : Fin m, (y i - ∑ j : Fin n, F i j * s.1 j) ^ 2)) := by
    fun_prop
  have hlike_m : Measurable (fun s : (Fin n → ℝ) × (Fin k → ℝ) × ℝ ↦
      rvblLikelihoodPDF σ F s.1 y) := by
    simpa [rvblLikelihoodPDF_of_pos hσ, Matrix.mulVec, dotProduct] using hlike.measurable
  have hprior_m : Measurable (fun s : (Fin n → ℝ) × (Fin k → ℝ) × ℝ ↦
      rvblPriorKernel L s.2.1 s.1) := by
    have hset : {s : (Fin n → ℝ) × (Fin k → ℝ) × ℝ | ∀ j, 0 < s.2.1 j} =
        (fun s ↦ s.2.1) ⁻¹' Set.univ.pi (fun _ : Fin k ↦ Set.Ioi 0) := by ext; simp
    refine Measurable.ite (by rw [hset]; exact (MeasurableSet.univ_pi fun _ ↦
        measurableSet_Ioi).preimage (measurable_fst.comp measurable_snd)) ?_ measurable_const
    have hdet : Continuous (fun s : (Fin n → ℝ) × (Fin k → ℝ) × ℝ ↦ ∏ j : Fin k, s.2.1 j) := by
      fun_prop
    have hquad : Measurable (fun s : (Fin n → ℝ) × (Fin k → ℝ) × ℝ ↦
        (L *ᵥ s.1) ⬝ᵥ (Matrix.diagonal (fun j ↦ (s.2.1 j)⁻¹) *ᵥ (L *ᵥ s.1))) := by
      rw [show (fun s : (Fin n → ℝ) × (Fin k → ℝ) × ℝ ↦
          (L *ᵥ s.1) ⬝ᵥ (Matrix.diagonal (fun j ↦ (s.2.1 j)⁻¹) *ᵥ (L *ᵥ s.1))) =
          fun s ↦ ∑ l : Fin k, (∑ j : Fin n, L l j * s.1 j) *
            ((s.2.1 l)⁻¹ * ∑ j : Fin n, L l j * s.1 j) from
        funext fun s ↦ by
          rw [dotProduct]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Matrix.mulVec_diagonal]; simp only [Matrix.mulVec, dotProduct]]
      refine Finset.measurable_sum _ fun l _ ↦ ?_
      have hrow : Continuous (fun s : (Fin n → ℝ) × (Fin k → ℝ) × ℝ ↦
          ∑ j : Fin n, L l j * s.1 j) := by fun_prop
      exact hrow.measurable.mul
        ((((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd)).inv).mul
          hrow.measurable)
    rw [show (fun s : (Fin n → ℝ) × (Fin k → ℝ) × ℝ ↦
        (Matrix.diagonal s.2.1).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-2⁻¹ * ((L *ᵥ s.1) ⬝ᵥ (Matrix.diagonal (fun j ↦ (s.2.1 j)⁻¹) *ᵥ (L *ᵥ s.1))))) =
        fun s ↦ (∏ j : Fin k, s.2.1 j) ^ (-(1 : ℝ) / 2) *
          Real.exp (-2⁻¹ * ((L *ᵥ s.1) ⬝ᵥ (Matrix.diagonal (fun j ↦ (s.2.1 j)⁻¹) *ᵥ (L *ᵥ s.1))))
      from funext fun s ↦ by rw [Matrix.det_diagonal]]
    exact (hdet.measurable.pow_const _).mul ((measurable_const.mul hquad).exp)
  have htau_m : Measurable (fun s : (Fin n → ℝ) × (Fin k → ℝ) × ℝ ↦
      rvblTauSqHyperpriorPDF s.2.2 s.2.1) :=
    Measurable.ite (measurableSet_Ioi.preimage (measurable_snd.comp measurable_snd))
      (Finset.measurable_prod _ fun j _ ↦ measurable_exponentialPDFReal_two
        (measurable_const.mul (measurable_snd.comp measurable_snd))
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)))
      measurable_const
  exact ((hlike_m.mul hprior_m).mul htau_m).mul
    ((measurable_gammaHyperpriorPDF r δ).comp (measurable_snd.comp measurable_snd))

/-- Conditional Gaussian transition kernel for the signal `x`-update of RVBL. -/
def rvblXStepKernel {m n k : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℝ)
    (q : (Fin k → ℝ) × ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  if ∀ j, 0 < q.1 j then
    ProbabilityTheory.multivariateGaussian
      (WithLp.toLp 2 (rvblMean σ F L q.1 y)) (rvblPrecision σ F L q.1)⁻¹
  else Measure.dirac 0

/-- Defining formula for `rvblXStepKernel`. -/
theorem rvblXStepKernel_def {m n k : ℕ} (σ : ℝ) (F : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin k) (Fin n) ℝ) (y : Fin m → ℝ) (q : (Fin k → ℝ) × ℝ) :
    rvblXStepKernel σ F L y q =
      if ∀ j, 0 < q.1 j then
        ProbabilityTheory.multivariateGaussian
          (WithLp.toLp 2 (rvblMean σ F L q.1 y)) (rvblPrecision σ F L q.1)⁻¹
      else Measure.dirac 0 := by rw [rvblXStepKernel]

/-- The RVBL conditional Gaussian `x`-update kernel leaves the RVBL joint posterior measure
invariant. -/
theorem rvbl_x_gibbs_step_invariant {m n k : ℕ} {r δ σ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ)
    (F : Matrix (Fin m) (Fin n) ℝ) {L : Matrix (Fin k) (Fin n) ℝ}
    (hL : LinearMap.ker (Matrix.mulVecLin L) = ⊥) (y : Fin m → ℝ) :
    let P : Measure (EuclideanSpace ℝ (Fin n) × ((Fin k → ℝ) × ℝ)) :=
      (volume.prod volume).withDensity (fun s ↦
        ENNReal.ofReal (rvblJointPosteriorKernel r δ σ F L y s.1.ofLp s.2.1 s.2.2))
    P.bind (fun s ↦ (rvblXStepKernel σ F L y s.2).map (fun x' ↦ (x', s.2))) = P := by
  intro P
  have hm_base := measurable_rvblJointPosteriorKernel_prod r δ hσ F L y
  have hm_one := measurable_rvblJointPosteriorKernel_prod 1 1 hσ F L y
  have hp_meas : Measurable (fun s : EuclideanSpace ℝ (Fin n) × ((Fin k → ℝ) × ℝ) ↦
      ENNReal.ofReal (rvblJointPosteriorKernel r δ σ F L y s.1.ofLp s.2.1 s.2.2)) :=
    (hm_base.comp (((PiLp.continuous_ofLp 2 _).measurable.comp measurable_fst).prodMk
      measurable_snd)).ennreal_ofReal
  have hκ_meas : Measurable (rvblXStepKernel σ F L y) := by
    have hfun : rvblXStepKernel σ F L y = fun q ↦
        if ∀ j, 0 < q.1 j then
          volume.tilted (fun x : EuclideanSpace ℝ (Fin n) ↦
            Real.log (rvblJointPosteriorKernel 1 1 σ F L y x.ofLp q.1 1))
        else Measure.dirac 0 := by
      funext q; rw [rvblXStepKernel_def]
      by_cases hq : ∀ j, 0 < q.1 j
      · obtain ⟨C, hC, hprop⟩ := rvbl_x_cond_eq_const_mul_multivariateGaussianPDFReal
          one_pos one_pos hσ one_pos F hq hL y
        rw [ite_eq_left hq, ite_eq_left hq,
          tilted_log_eq_multivariateGaussian_aux (posDef_rvblPrecision hσ F hq hL).inv hC hprop]
      · simp [hq]
    rw [hfun]
    have hS : MeasurableSet {q : (Fin k → ℝ) × ℝ | ∀ j, 0 < q.1 j} := by
      have hS_eq : {q : (Fin k → ℝ) × ℝ | ∀ j, 0 < q.1 j} =
          (fun q : (Fin k → ℝ) × ℝ ↦ q.1) ⁻¹' Set.univ.pi (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)) := by
        ext; simp
      rw [hS_eq]
      exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi).preimage measurable_fst
    let g_arg : ((Fin k → ℝ) × ℝ) × EuclideanSpace ℝ (Fin n) →
        (Fin n → ℝ) × (Fin k → ℝ) × ℝ :=
      fun p ↦ (p.2.ofLp, p.1.1, (1 : ℝ))
    have hg_arg : Measurable g_arg :=
      ((PiLp.continuous_ofLp 2 _).measurable.comp measurable_snd).prodMk
        ((measurable_fst.comp measurable_fst).prodMk (measurable_const (a := (1 : ℝ))))
    have hker_comp : Measurable (Function.uncurry fun (q : (Fin k → ℝ) × ℝ)
        (x : EuclideanSpace ℝ (Fin n)) ↦
        rvblJointPosteriorKernel 1 1 σ F L y x.ofLp q.1 1) := by
      rw [show (Function.uncurry fun (q : (Fin k → ℝ) × ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦
          rvblJointPosteriorKernel 1 1 σ F L y x.ofLp q.1 1) =
          (fun s : (Fin n → ℝ) × (Fin k → ℝ) × ℝ ↦
            rvblJointPosteriorKernel 1 1 σ F L y s.1 s.2.1 s.2.2) ∘ g_arg from
        funext fun ⟨_, _⟩ ↦ rfl]
      exact hm_one.comp hg_arg
    have hlog : Measurable (Function.uncurry fun (q : (Fin k → ℝ) × ℝ)
        (x : EuclideanSpace ℝ (Fin n)) ↦
        Real.log (rvblJointPosteriorKernel 1 1 σ F L y x.ofLp q.1 1)) :=
      Real.measurable_log.comp hker_comp
    exact Measurable.ite hS (volume.measurable_tilted hlog) measurable_const
  have hκ_fin : ∀ q, IsFiniteMeasure (rvblXStepKernel σ F L y q) := fun q ↦ by
    rw [rvblXStepKernel_def]; split_ifs <;> infer_instance
  refine gibbs_fst_step_invariant hp_meas hκ_meas hκ_fin fun q ↦ ?_
  by_cases hq : (∀ j, 0 < q.1 j) ∧ 0 < q.2
  · rw [rvblXStepKernel_def, ite_eq_left hq.1]
    obtain ⟨C, hC, hprop⟩ :=
      rvbl_x_cond_eq_const_mul_multivariateGaussianPDFReal hr hδ hσ hq.2 F hq.1 hL y
    exact smul_multivariateGaussian_eq_withDensity_of_const_mul
      (posDef_rvblPrecision hσ F hq.1 hL).inv hC.le hprop
  · have hzero : ∀ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (rvblJointPosteriorKernel r δ σ F L y x.ofLp q.1 q.2) = 0 := fun x ↦ by
      rw [rvblJointPosteriorKernel_def]
      by_cases h1 : ∀ j, 0 < q.1 j
      · rw [rvblTauSqHyperpriorPDF_def, ite_eq_right (fun h2 ↦ hq ⟨h1, h2⟩), mul_zero, zero_mul,
          ENNReal.ofReal_zero]
      · rw [rvblPriorKernel_def, ite_eq_right h1, mul_zero, zero_mul, zero_mul,
          ENNReal.ofReal_zero]
    simp [hzero]

private lemma measurable_cvblSparseMagJointPosteriorKernel_prod {m n : ℕ} (r δ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (F : Matrix (Fin m) (Fin n) ℂ) (y : Fin m → ℂ) :
    Measurable (fun s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦
      cvblSparseMagJointPosteriorKernel r δ σ F y s.1 s.2.1 s.2.2.1 s.2.2.2) := by
  have hlike_c : Continuous (fun s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦
      1 / (Real.pi ^ m * σ ^ (2 * m)) * Real.exp (-(∑ i : Fin m,
        ‖y i - ∑ j : Fin n, F i j * ((s.1 j : ℂ) + (s.2.1 j : ℂ) * Complex.I)‖ ^ 2) / σ ^ 2)) := by
    fun_prop
  have hlike : Measurable (fun s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦
      complexLikelihood σ F (fun j ↦ (s.1 j : ℂ) + (s.2.1 j : ℂ) * Complex.I) y) := by
    simpa [complexLikelihood_of_pos hσ, Matrix.mulVec, dotProduct] using hlike_c.measurable
  have hgam : Measurable (fun s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦
      gammaHyperpriorPDF r δ s.2.2.2) :=
    (measurable_gammaHyperpriorPDF r δ).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hprod : Measurable (fun s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦
      ∏ j : Fin n, if 0 < s.2.2.1 j then
        (s.2.2.1 j) ^ (-(1 : ℝ) / 2) * Real.exp (-(s.1 j ^ 2 + s.2.1 j ^ 2) / (2 * s.2.2.1 j)) *
          ProbabilityTheory.exponentialPDFReal (2⁻¹ * s.2.2.2) (s.2.2.1 j) else 0) := by
    refine Finset.measurable_prod _ fun j _ ↦ ?_
    have hτj : Measurable (fun s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ s.2.2.1 j) :=
      (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have haj : Measurable (fun s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ s.1 j) :=
      (measurable_pi_apply j).comp measurable_fst
    have hbj : Measurable (fun s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ s.2.1 j) :=
      (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    have hηs : Measurable (fun s : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ s.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    exact Measurable.ite (measurableSet_Ioi.preimage hτj)
      (((hτj.pow_const _).mul
        ((((haj.pow_const 2).add (hbj.pow_const 2)).neg.div
          (measurable_const.mul hτj)).exp)).mul
        (measurable_exponentialPDFReal_two (measurable_const.mul hηs) hτj))
      measurable_const
  simp only [cvblSparseMagJointPosteriorKernel_def]
  exact (hlike.mul hgam).mul hprod

/-- Conditional Gaussian transition kernel for the real-part `a`-update of sparse-magnitude CVBL.
-/
def cvblSparseMagAStepKernel {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ) (σ : ℝ)
    (y : Fin m → ℂ) (q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  if ∀ j, 0 < q.2.1 j then
    ProbabilityTheory.multivariateGaussian
      (WithLp.toLp 2 (cvblSparseMagMeanA F σ q.2.1 y q.1.ofLp))
      (cvblSparseMagPrecision F σ q.2.1)⁻¹
  else Measure.dirac 0

/-- Defining formula for `cvblSparseMagAStepKernel`. -/
theorem cvblSparseMagAStepKernel_def {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ) (σ : ℝ)
    (y : Fin m → ℂ) (q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × ℝ) :
    cvblSparseMagAStepKernel F σ y q =
      if ∀ j, 0 < q.2.1 j then
        ProbabilityTheory.multivariateGaussian
          (WithLp.toLp 2 (cvblSparseMagMeanA F σ q.2.1 y q.1.ofLp))
          (cvblSparseMagPrecision F σ q.2.1)⁻¹
      else Measure.dirac 0 := by rw [cvblSparseMagAStepKernel]

/-- Conditional Gaussian transition kernel for the imaginary-part `b`-update of sparse-magnitude
CVBL. -/
def cvblSparseMagBStepKernel {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ) (σ : ℝ)
    (y : Fin m → ℂ) (q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  if ∀ j, 0 < q.2.1 j then
    ProbabilityTheory.multivariateGaussian
      (WithLp.toLp 2 (cvblSparseMagMeanB F σ q.2.1 y q.1.ofLp))
      (cvblSparseMagPrecision F σ q.2.1)⁻¹
  else Measure.dirac 0

/-- Defining formula for `cvblSparseMagBStepKernel`. -/
theorem cvblSparseMagBStepKernel_def {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℂ) (σ : ℝ)
    (y : Fin m → ℂ) (q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × ℝ) :
    cvblSparseMagBStepKernel F σ y q =
      if ∀ j, 0 < q.2.1 j then
        ProbabilityTheory.multivariateGaussian
          (WithLp.toLp 2 (cvblSparseMagMeanB F σ q.2.1 y q.1.ofLp))
          (cvblSparseMagPrecision F σ q.2.1)⁻¹
      else Measure.dirac 0 := by rw [cvblSparseMagBStepKernel]

private lemma cvblSparseMag_nonpos_eta_zero {m n : ℕ} {r δ σ : ℝ}
    (F : Matrix (Fin m) (Fin n) ℂ) (y : Fin m → ℂ) (a b τSq : Fin n → ℝ) {ηInvSq : ℝ}
    (hη : ¬0 < ηInvSq) (hn : 0 < n) :
    cvblSparseMagJointPosteriorKernel r δ σ F y a b τSq ηInvSq = 0 := by
  rw [cvblSparseMagJointPosteriorKernel_def]
  rcases lt_or_eq_of_le (not_lt.mp hη) with hlt | rfl
  · have hgam : gammaHyperpriorPDF r δ ηInvSq = 0 := by
      rw [gammaHyperpriorPDF_def]; split_ifs
      · rw [ProbabilityTheory.gammaPDFReal, ite_eq_right (not_le.mpr hlt)]
      · rfl
    rw [hgam, mul_zero, zero_mul]
  · have h0 : (∏ j : Fin n, if 0 < τSq j then
        (τSq j) ^ (-(1 : ℝ) / 2) * Real.exp (-(a j ^ 2 + b j ^ 2) / (2 * τSq j)) *
          ProbabilityTheory.exponentialPDFReal (2⁻¹ * 0) (τSq j) else 0) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) ?_
      split_ifs with hτ0
      · rw [mul_zero, ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal,
          ite_eq_left hτ0.le, Real.zero_rpow one_ne_zero, zero_div, zero_mul, zero_mul, mul_zero]
      · rfl
    rw [h0, mul_zero]

private lemma multivariateGaussianPDFReal_fin_zero
    (m : EuclideanSpace ℝ (Fin 0)) (Q : Matrix (Fin 0) (Fin 0) ℝ)
    (x : EuclideanSpace ℝ (Fin 0)) :
    TauCeti.Probability.multivariateGaussianPDFReal m Q x = 1 := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [Fintype.card_fin, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul,
    Matrix.det_fin_zero, Real.one_rpow, one_mul,
    Subsingleton.elim (x - m) 0, inner_zero_left, neg_zero, zero_div, Real.exp_zero]

/-- The conditional Gaussian `a`-update kernel leaves the sparse-magnitude CVBL joint posterior
measure invariant. -/
theorem cvblSparseMag_a_gibbs_step_invariant {m n : ℕ} {r δ σ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ)
    (F : Matrix (Fin m) (Fin n) ℂ) (y : Fin m → ℂ) :
    let P : Measure (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × ℝ)) :=
      (volume.prod volume).withDensity (fun s ↦ ENNReal.ofReal
        (cvblSparseMagJointPosteriorKernel r δ σ F y s.1.ofLp s.2.1.ofLp s.2.2.1 s.2.2.2))
    P.bind (fun s ↦ (cvblSparseMagAStepKernel F σ y s.2).map (fun a' ↦ (a', s.2))) = P := by
  intro P
  have hm_base := measurable_cvblSparseMagJointPosteriorKernel_prod r δ hσ F y
  have hm_one := measurable_cvblSparseMagJointPosteriorKernel_prod 1 1 hσ F y
  have hp_meas : Measurable (fun s : EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × ℝ) ↦ ENNReal.ofReal
        (cvblSparseMagJointPosteriorKernel r δ σ F y s.1.ofLp s.2.1.ofLp s.2.2.1 s.2.2.2)) :=
    (hm_base.comp (((PiLp.continuous_ofLp 2 _).measurable.comp measurable_fst).prodMk
      (((PiLp.continuous_ofLp 2 _).measurable.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))).ennreal_ofReal
  have hκ_meas : Measurable (cvblSparseMagAStepKernel F σ y) := by
    have hfun : cvblSparseMagAStepKernel F σ y = fun q ↦
        if ∀ j, 0 < q.2.1 j then volume.tilted (fun a : EuclideanSpace ℝ (Fin n) ↦
          Real.log (cvblSparseMagJointPosteriorKernel 1 1 σ F y a.ofLp q.1.ofLp q.2.1 1))
        else Measure.dirac 0 := by
      funext q; rw [cvblSparseMagAStepKernel_def]
      by_cases hq : ∀ j, 0 < q.2.1 j
      · rw [ite_eq_left hq, ite_eq_left hq,
          tilted_cvblSparseMag_a_eq_multivariateGaussian one_pos one_pos hσ one_pos F y _ hq]
      · simp [hq]
    rw [hfun]
    have hS : MeasurableSet {q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × ℝ |
        ∀ j, 0 < q.2.1 j} := by
      have hS_eq : {q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × ℝ | ∀ j, 0 < q.2.1 j} =
          (fun q ↦ q.2.1) ⁻¹' Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)) := by ext; simp
      rw [hS_eq]
      exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi).preimage
        (measurable_fst.comp measurable_snd)
    let g_arg : (EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × ℝ) × EuclideanSpace ℝ (Fin n) →
        (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ :=
      fun p ↦ (p.2.ofLp, p.1.1.ofLp, p.1.2.1, (1 : ℝ))
    have hg_arg : Measurable g_arg :=
      ((PiLp.continuous_ofLp 2 _).measurable.comp measurable_snd).prodMk
        (((PiLp.continuous_ofLp 2 _).measurable.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
            (measurable_const (a := (1 : ℝ)))))
    have hlog : Measurable (Function.uncurry fun
        (q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × ℝ) (a : EuclideanSpace ℝ (Fin n)) ↦
        Real.log (cvblSparseMagJointPosteriorKernel 1 1 σ F y a.ofLp q.1.ofLp q.2.1 1)) :=
      Real.measurable_log.comp (hm_one.comp hg_arg)
    exact Measurable.ite hS (volume.measurable_tilted hlog) measurable_const
  have hκ_fin : ∀ q, IsFiniteMeasure (cvblSparseMagAStepKernel F σ y q) := fun q ↦ by
    rw [cvblSparseMagAStepKernel_def]; split_ifs <;> infer_instance
  refine gibbs_fst_step_invariant hp_meas hκ_meas hκ_fin fun q ↦ ?_
  by_cases hτ : ∀ j, 0 < q.2.1 j
  · rw [cvblSparseMagAStepKernel_def, ite_eq_left hτ]
    have hP := (posDef_cvblSparseMagPrecision F hσ hτ).inv
    by_cases hη : 0 < q.2.2
    · obtain ⟨C, hC, hprop⟩ := cvblSparseMag_a_cond_eq_const_mul_multivariateGaussianPDFReal
        hr hδ hσ hη F y q.1.ofLp hτ
      exact smul_multivariateGaussian_eq_withDensity_of_const_mul hP hC.le hprop
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact smul_multivariateGaussian_eq_withDensity_of_const_mul hP
          (cvblSparseMagJointPosteriorKernel_nonneg r δ σ F y 0 q.1.ofLp q.2.1 q.2.2)
          fun x ↦ by rw [multivariateGaussianPDFReal_fin_zero, mul_one, Subsingleton.elim x.ofLp 0]
      · exact smul_multivariateGaussian_eq_withDensity_of_const_mul hP le_rfl fun x ↦ by
          rw [cvblSparseMag_nonpos_eta_zero F y x.ofLp q.1.ofLp q.2.1 hη hn, zero_mul]
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp hτ
    have hzero : ∀ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal
        (cvblSparseMagJointPosteriorKernel r δ σ F y x.ofLp q.1.ofLp q.2.1 q.2.2) = 0 := fun x ↦ by
      rw [cvblSparseMagJointPosteriorKernel_def,
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), mul_zero, ENNReal.ofReal_zero]
    simp [hzero]

/-- The conditional Gaussian `b`-update kernel leaves the sparse-magnitude CVBL joint posterior
measure invariant (instantiating `gibbs_snd_step_invariant`). -/
theorem cvblSparseMag_b_gibbs_step_invariant {m n : ℕ} {r δ σ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hσ : 0 < σ)
    (F : Matrix (Fin m) (Fin n) ℂ) (y : Fin m → ℂ) :
    let P : Measure ((EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × ℝ) × EuclideanSpace ℝ (Fin n)) :=
      (volume.prod volume).withDensity (fun s ↦ ENNReal.ofReal
        (cvblSparseMagJointPosteriorKernel r δ σ F y s.1.1.ofLp s.2.ofLp s.1.2.1 s.1.2.2))
    P.bind (fun s ↦ (cvblSparseMagBStepKernel F σ y s.1).map (fun b' ↦ (s.1, b'))) = P := by
  intro P
  have hm_base := measurable_cvblSparseMagJointPosteriorKernel_prod r δ hσ F y
  have hm_one := measurable_cvblSparseMagJointPosteriorKernel_prod 1 1 hσ F y
  have hp_meas : Measurable (fun s : (EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × ℝ) ×
      EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal
        (cvblSparseMagJointPosteriorKernel r δ σ F y s.1.1.ofLp s.2.ofLp s.1.2.1 s.1.2.2)) :=
    (hm_base.comp (((PiLp.continuous_ofLp 2 _).measurable.comp
        (measurable_fst.comp measurable_fst)).prodMk
      (((PiLp.continuous_ofLp 2 _).measurable.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)))).ennreal_ofReal
  have hκ_meas : Measurable (cvblSparseMagBStepKernel F σ y) := by
    have hfun : cvblSparseMagBStepKernel F σ y = fun q ↦
        if ∀ j, 0 < q.2.1 j then volume.tilted (fun b : EuclideanSpace ℝ (Fin n) ↦
          Real.log (cvblSparseMagJointPosteriorKernel 1 1 σ F y q.1.ofLp b.ofLp q.2.1 1))
        else Measure.dirac 0 := by
      funext q; rw [cvblSparseMagBStepKernel_def]
      by_cases hq : ∀ j, 0 < q.2.1 j
      · rw [ite_eq_left hq, ite_eq_left hq,
          tilted_cvblSparseMag_b_eq_multivariateGaussian one_pos one_pos hσ one_pos F y _ hq]
      · simp [hq]
    rw [hfun]
    have hS : MeasurableSet {q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × ℝ |
        ∀ j, 0 < q.2.1 j} := by
      have hS_eq : {q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × ℝ | ∀ j, 0 < q.2.1 j} =
          (fun q ↦ q.2.1) ⁻¹' Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)) := by ext; simp
      rw [hS_eq]
      exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi).preimage
        (measurable_fst.comp measurable_snd)
    let g_arg : (EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × ℝ) × EuclideanSpace ℝ (Fin n) →
        (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × ℝ :=
      fun p ↦ (p.1.1.ofLp, p.2.ofLp, p.1.2.1, (1 : ℝ))
    have hg_arg : Measurable g_arg :=
      ((PiLp.continuous_ofLp 2 _).measurable.comp (measurable_fst.comp measurable_fst)).prodMk
        (((PiLp.continuous_ofLp 2 _).measurable.comp measurable_snd).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
            (measurable_const (a := (1 : ℝ)))))
    have hlog : Measurable (Function.uncurry fun
        (q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × ℝ) (b : EuclideanSpace ℝ (Fin n)) ↦
        Real.log (cvblSparseMagJointPosteriorKernel 1 1 σ F y q.1.ofLp b.ofLp q.2.1 1)) :=
      Real.measurable_log.comp (hm_one.comp hg_arg)
    exact Measurable.ite hS (volume.measurable_tilted hlog) measurable_const
  have hκ_fin : ∀ q, IsFiniteMeasure (cvblSparseMagBStepKernel F σ y q) := fun q ↦ by
    rw [cvblSparseMagBStepKernel_def]; split_ifs <;> infer_instance
  refine gibbs_snd_step_invariant hp_meas hκ_meas hκ_fin fun q ↦ ?_
  by_cases hτ : ∀ j, 0 < q.2.1 j
  · rw [cvblSparseMagBStepKernel_def, ite_eq_left hτ]
    have hP := (posDef_cvblSparseMagPrecision F hσ hτ).inv
    by_cases hη : 0 < q.2.2
    · obtain ⟨C, hC, hprop⟩ := cvblSparseMag_b_cond_eq_const_mul_multivariateGaussianPDFReal
        hr hδ hσ hη F y q.1.ofLp hτ
      exact smul_multivariateGaussian_eq_withDensity_of_const_mul hP hC.le hprop
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact smul_multivariateGaussian_eq_withDensity_of_const_mul hP
          (cvblSparseMagJointPosteriorKernel_nonneg r δ σ F y q.1.ofLp 0 q.2.1 q.2.2)
          fun x ↦ by rw [multivariateGaussianPDFReal_fin_zero, mul_one, Subsingleton.elim x.ofLp 0]
      · exact smul_multivariateGaussian_eq_withDensity_of_const_mul hP le_rfl fun x ↦ by
          rw [cvblSparseMag_nonpos_eta_zero F y q.1.ofLp x.ofLp q.2.1 hη hn, zero_mul]
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp hτ
    have hzero : ∀ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal
        (cvblSparseMagJointPosteriorKernel r δ σ F y q.1.ofLp x.ofLp q.2.1 q.2.2) = 0 := fun x ↦ by
      rw [cvblSparseMagJointPosteriorKernel_def,
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), mul_zero, ENNReal.ofReal_zero]
    simp [hzero]

end

end Papers.arxiv_2403_16992

end
