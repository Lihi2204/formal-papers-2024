module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolga Dimlioglu, Anna Choromanska, "GRAWA:
   Gradient-based Weighted Averaging for Distributed Training of Deep Learning Models",
   arXiv:2403.04206 (v1), https://arxiv.org/abs/2403.04206. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2403_04206.Weights

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Non-Convex Convergence Analysis for GRAWA and MGRAWA

Formalization of the non-convex stochastic gradient convergence guarantees for Gradient-based
Weighted Averaging (`GRAWA`) and Model-level GRAWA (`MGRAWA`) from `arXiv:2403.04206v1`
(Section 3.3.3, Appendix E.3, and Appendix E.4), proved under standard Lean axioms.

## Main declarations

* **Auxiliary expectation inequalities (Appendix E.3)**:
  `Papers.«arxiv-2403.04206».nonconvex_cross_grad_bound`,
  `Papers.«arxiv-2403.04206».nonconvex_cross_grad_bound_of_unbiased`,
  `Papers.«arxiv-2403.04206».nonconvex_stoc_full_grad_sq_bound`,
  `Papers.«arxiv-2403.04206».nonconvex_cross_consensus_bound`.
* **One-step `L`-smooth descent bounds (Appendix E.3)**:
  `Papers.«arxiv-2403.04206».nonconvex_one_step_descent`,
  `Papers.«arxiv-2403.04206».nonconvex_one_step_descent_of_inner_nonpos`,
  `Papers.«arxiv-2403.04206».nonconvex_one_step_descent_unbiased`,
  `Papers.«arxiv-2403.04206».nonconvex_one_step_descent_unbiased_of_inner_nonpos`.
* **Multi-step ergodic stationarity rates (Section 3.3.3, Appendix E.3)**:
  `Papers.«arxiv-2403.04206».grawa_nonconvex_avg_grad_sq_bound`,
  `Papers.«arxiv-2403.04206».grawa_nonconvex_avg_grad_sq_bound_of_inner_nonpos`,
  `Papers.«arxiv-2403.04206».grawa_nonconvex_avg_grad_sq_bound_unbiased`,
  `Papers.«arxiv-2403.04206».grawa_nonconvex_avg_grad_sq_bound_unbiased_of_inner_nonpos`.
* **Non-degenerate consensus deviation from weight and iterate moments (Appendix E.4)**:
  `Papers.«arxiv-2403.04206».grawa_consensus_sq_bound_of_inner_lower`,
  `Papers.«arxiv-2403.04206».grawa_consensus_sq_bound_repaired`,
  `Papers.«arxiv-2403.04206».grawaCenter_consensus_sq_bound_of_inner_lower`,
  `Papers.«arxiv-2403.04206».grawaCenter_consensus_sq_bound_repaired`,
  `Papers.«arxiv-2403.04206».exists_nontrivial_consensus_sq_bound_witness`.

## Source correspondence

* Appendix E.3 (`\label{nonconvex:1}`, `appendix.tex:744-750`):
  `nonconvex_cross_grad_bound_of_unbiased` (conditionally unbiased local-gradient version matching
  `appendix.tex:748`) and `nonconvex_cross_grad_bound` (general estimator version).
* Appendix E.3 (`\label{nonconvex:2}`, `appendix.tex:754-761`):
  `nonconvex_stoc_full_grad_sq_bound`.
* Appendix E.3 (`\label{nonconvex:3}`, `appendix.tex:767-774`):
  `nonconvex_cross_consensus_bound`.
* Appendix E.3, Theorem 8 (`\label{appendix:nonconvex}`, `appendix.tex:697-814`) &
  Section 3.3.3, Theorem 3 (`main.tex:223-234`):
  `nonconvex_one_step_descent_unbiased`, `nonconvex_one_step_descent_unbiased_of_inner_nonpos`,
  `grawa_nonconvex_avg_grad_sq_bound_unbiased`,
  `grawa_nonconvex_avg_grad_sq_bound_unbiased_of_inner_nonpos` (achieving the exact
  `(3 / 2) * (zeta ^ 2 + lam * rho ^ 2)` constant floor without an extraneous `(3 / 2) * sigma ^ 2`
  term and with the repaired `N * eta` denominator), alongside general biased-estimator versions
  `nonconvex_one_step_descent`, `nonconvex_one_step_descent_of_inner_nonpos`,
  `grawa_nonconvex_avg_grad_sq_bound`, `grawa_nonconvex_avg_grad_sq_bound_of_inner_nonpos`.
* Appendix E.4 (`appendix.tex:816-857`): `grawa_consensus_sq_bound_repaired` and
  `grawaCenter_consensus_sq_bound_repaired` (proving `≤ rho ^ 2 + 4 * y ^ 2` under the paper's
  exact assumptions without extra lower-bound hypotheses), plus parameterized
  `grawa_consensus_sq_bound_of_inner_lower`, `grawaCenter_consensus_sq_bound_of_inner_lower`, and
  non-collapsing witness `exists_nontrivial_consensus_sq_bound_witness`.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_04206

/-! ### Auxiliary Inner-Product and Variance Expectation Bounds (Appendix E.3) -/

section AuxiliaryBounds

variable {Ω E : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- General cross inner-product bound:
`- ∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ ≤ (1 / 2) * (∫ ω, ‖gradF (x ω) - gStoc ω‖ ^ 2 ∂ℙ -
∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ)`, obtained from `2 * ⟪u, v⟫ = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2`
and `0 ≤ ‖gStoc ω‖ ^ 2`. -/
theorem nonconvex_cross_grad_bound {gradF : E → E} {x gStoc : Ω → E}
    (hint_inner : Integrable (fun ω ↦ ⟪gradF (x ω), gStoc ω⟫) ℙ)
    (hint_diff : Integrable (fun ω ↦ ‖gradF (x ω) - gStoc ω‖ ^ 2) ℙ)
    (hint_grad : Integrable (fun ω ↦ ‖gradF (x ω)‖ ^ 2) ℙ) :
    - ∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ ≤
      (1 / 2) * (∫ ω, ‖gradF (x ω) - gStoc ω‖ ^ 2 ∂ℙ -
        ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ) := by
  have hpt : ∀ ω, - ⟪gradF (x ω), gStoc ω⟫ ≤
      (1 / 2) * (‖gradF (x ω) - gStoc ω‖ ^ 2 - ‖gradF (x ω)‖ ^ 2) := by
    intro ω
    have hsq := norm_sub_sq_real (gradF (x ω)) (gStoc ω)
    have hg : 0 ≤ ‖gStoc ω‖ ^ 2 := sq_nonneg _
    linarith
  have hint_rhs : Integrable
      (fun ω ↦ (1 / 2) * (‖gradF (x ω) - gStoc ω‖ ^ 2 - ‖gradF (x ω)‖ ^ 2)) ℙ :=
    (hint_diff.sub hint_grad).const_mul (1 / 2)
  calc - ∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ
      = ∫ ω, - ⟪gradF (x ω), gStoc ω⟫ ∂ℙ := (integral_neg _).symm
    _ ≤ ∫ ω, (1 / 2) * (‖gradF (x ω) - gStoc ω‖ ^ 2 - ‖gradF (x ω)‖ ^ 2) ∂ℙ :=
        integral_mono hint_inner.neg hint_rhs hpt
    _ = (1 / 2) * (∫ ω, ‖gradF (x ω) - gStoc ω‖ ^ 2 ∂ℙ -
          ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ) := by
        rw [integral_const_mul, integral_sub hint_diff hint_grad]

/-- Conditionally unbiased local-gradient cross bound (`\label{nonconvex:1}`,
`appendix.tex:744-750`): when `gStoc` satisfies `𝔼[⟪∇F(x), gStoc⟫] = 𝔼[⟪∇F(x), ∇f_m(x)⟫]` (e.g.
via conditional unbiasedness `𝔼[gStoc | x] = ∇f_m(x)`) and worker heterogeneity satisfies
`∫ ω, ‖gradLocal (x ω) - gradF (x ω)‖ ^ 2 ∂ℙ ≤ zeta ^ 2`, we obtain
`- ∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ ≤ (1 / 2) * (zeta ^ 2 - ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ)` without any
`sigma ^ 2` variance term. -/
theorem nonconvex_cross_grad_bound_of_unbiased {gradF gradLocal : E → E}
    {x gStoc : Ω → E} {zeta : ℝ}
    (hint_ig_loc : Integrable (fun ω ↦ ⟪gradF (x ω), gradLocal (x ω)⟫) ℙ)
    (hint_loc_diff : Integrable (fun ω ↦ ‖gradLocal (x ω) - gradF (x ω)‖ ^ 2) ℙ)
    (hint_grad : Integrable (fun ω ↦ ‖gradF (x ω)‖ ^ 2) ℙ)
    (hunbiased : ∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ = ∫ ω, ⟪gradF (x ω), gradLocal (x ω)⟫ ∂ℙ)
    (hzeta : ∫ ω, ‖gradLocal (x ω) - gradF (x ω)‖ ^ 2 ∂ℙ ≤ zeta ^ 2) :
    - ∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ ≤
      (1 / 2) * (zeta ^ 2 - ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ) := by
  have hint_diff' : Integrable (fun ω ↦ ‖gradF (x ω) - gradLocal (x ω)‖ ^ 2) ℙ := by
    simpa only [norm_sub_rev] using hint_loc_diff
  have hbase := nonconvex_cross_grad_bound hint_ig_loc hint_diff' hint_grad
  have hzeta' : ∫ ω, ‖gradF (x ω) - gradLocal (x ω)‖ ^ 2 ∂ℙ ≤ zeta ^ 2 := by
    simpa only [norm_sub_rev] using hzeta
  rw [hunbiased]
  linarith

/-- Stochastic-to-global gradient variance decomposition (`\label{nonconvex:2}`,
`appendix.tex:754-761`): when the stochastic gradient noise `gStoc ω - gradLocal (x ω)` is
orthogonal in expectation to the worker-to-global gradient discrepancy
`gradLocal (x ω) - gradF (x ω)`, their squared norms combine additively to yield
`∫ ω, ‖gStoc ω - gradF (x ω)‖ ^ 2 ∂ℙ ≤ sigma ^ 2 + zeta ^ 2`. -/
theorem nonconvex_stoc_full_grad_sq_bound {gradF gradLocal : E → E} {x gStoc : Ω → E}
    {sigma zeta : ℝ}
    (hint_stoc : Integrable (fun ω ↦ ‖gStoc ω - gradLocal (x ω)‖ ^ 2) ℙ)
    (hint_cross : Integrable
      (fun ω ↦ ⟪gStoc ω - gradLocal (x ω), gradLocal (x ω) - gradF (x ω)⟫) ℙ)
    (hint_loc : Integrable (fun ω ↦ ‖gradLocal (x ω) - gradF (x ω)‖ ^ 2) ℙ)
    (horth : ∫ ω, ⟪gStoc ω - gradLocal (x ω), gradLocal (x ω) - gradF (x ω)⟫ ∂ℙ = 0)
    (hsigma : ∫ ω, ‖gStoc ω - gradLocal (x ω)‖ ^ 2 ∂ℙ ≤ sigma ^ 2)
    (hzeta : ∫ ω, ‖gradLocal (x ω) - gradF (x ω)‖ ^ 2 ∂ℙ ≤ zeta ^ 2) :
    ∫ ω, ‖gStoc ω - gradF (x ω)‖ ^ 2 ∂ℙ ≤ sigma ^ 2 + zeta ^ 2 := by
  have hint12 : Integrable
      (fun ω ↦ ‖gStoc ω - gradLocal (x ω)‖ ^ 2 +
        2 * ⟪gStoc ω - gradLocal (x ω), gradLocal (x ω) - gradF (x ω)⟫) ℙ :=
    hint_stoc.add (hint_cross.const_mul 2)
  have hpt : (fun ω ↦ ‖gStoc ω - gradF (x ω)‖ ^ 2) =
      fun ω ↦ (‖gStoc ω - gradLocal (x ω)‖ ^ 2 +
        2 * ⟪gStoc ω - gradLocal (x ω), gradLocal (x ω) - gradF (x ω)⟫) +
        ‖gradLocal (x ω) - gradF (x ω)‖ ^ 2 := by
    ext ω
    have hsplit : gStoc ω - gradF (x ω) =
        (gStoc ω - gradLocal (x ω)) + (gradLocal (x ω) - gradF (x ω)) := by abel
    rw [hsplit, norm_add_sq_real]
  rw [hpt, integral_add hint12 hint_loc, integral_add hint_stoc (hint_cross.const_mul 2),
    integral_const_mul, horth]
  linarith

/-- Cross consensus-deviation inner-product bound (`\label{nonconvex:3}`, `appendix.tex:767-774`):
when `∫ ω, ‖x ω - xc ω‖ ^ 2 ∂ℙ ≤ rho ^ 2`, completing the square with
`0 ≤ ‖gradF (x ω) + (x ω - xc ω)‖ ^ 2` gives
`- ∫ ω, ⟪gradF (x ω), x ω - xc ω⟫ ∂ℙ ≤ (1 / 2) * ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ + rho ^ 2 / 2`. -/
theorem nonconvex_cross_consensus_bound {gradF : E → E} {x xc : Ω → E} {rho : ℝ}
    (hint_inner : Integrable (fun ω ↦ ⟪gradF (x ω), x ω - xc ω⟫) ℙ)
    (hint_grad : Integrable (fun ω ↦ ‖gradF (x ω)‖ ^ 2) ℙ)
    (hint_diff : Integrable (fun ω ↦ ‖x ω - xc ω‖ ^ 2) ℙ)
    (hrho : ∫ ω, ‖x ω - xc ω‖ ^ 2 ∂ℙ ≤ rho ^ 2) :
    - ∫ ω, ⟪gradF (x ω), x ω - xc ω⟫ ∂ℙ ≤
      (1 / 2) * ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ + rho ^ 2 / 2 := by
  have hpt : ∀ ω, - ⟪gradF (x ω), x ω - xc ω⟫ ≤
      (1 / 2) * (‖gradF (x ω)‖ ^ 2 + ‖x ω - xc ω‖ ^ 2) := by
    intro ω
    have hsq := norm_add_sq_real (gradF (x ω)) (x ω - xc ω)
    have hnonneg : 0 ≤ ‖gradF (x ω) + (x ω - xc ω)‖ ^ 2 := sq_nonneg _
    linarith
  have hint_rhs : Integrable (fun ω ↦ (1 / 2) * (‖gradF (x ω)‖ ^ 2 + ‖x ω - xc ω‖ ^ 2)) ℙ :=
    (hint_grad.add hint_diff).const_mul (1 / 2)
  have hmono : - ∫ ω, ⟪gradF (x ω), x ω - xc ω⟫ ∂ℙ ≤
      (1 / 2) * (∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ + ∫ ω, ‖x ω - xc ω‖ ^ 2 ∂ℙ) := by
    calc - ∫ ω, ⟪gradF (x ω), x ω - xc ω⟫ ∂ℙ
        = ∫ ω, - ⟪gradF (x ω), x ω - xc ω⟫ ∂ℙ := (integral_neg _).symm
      _ ≤ ∫ ω, (1 / 2) * (‖gradF (x ω)‖ ^ 2 + ‖x ω - xc ω‖ ^ 2) ∂ℙ :=
          integral_mono hint_inner.neg hint_rhs hpt
      _ = (1 / 2) * (∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ + ∫ ω, ‖x ω - xc ω‖ ^ 2 ∂ℙ) := by
          rw [integral_const_mul, integral_add hint_grad hint_diff]
  linarith

end AuxiliaryBounds

/-! ### One-Step `L`-Smooth Descent Bounds (Appendix E.3) -/

section OneStepDescent

variable {Ω E : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma integral_norm_stoc_le {gradF : E → E} {x gStoc : Ω → E}
    (hint_stoc : Integrable (fun ω ↦ ‖gStoc ω‖ ^ 2) ℙ)
    (hint_var : Integrable (fun ω ↦ ‖gradF (x ω) - gStoc ω‖ ^ 2) ℙ)
    (hint_ig : Integrable (fun ω ↦ ⟪gradF (x ω), gStoc ω⟫) ℙ) :
    ∫ ω, ‖gStoc ω‖ ^ 2 ∂ℙ ≤
      ∫ ω, ‖gradF (x ω) - gStoc ω‖ ^ 2 ∂ℙ + 2 * ∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ := by
  have hpt : ∀ ω, ‖gStoc ω‖ ^ 2 ≤
      ‖gradF (x ω) - gStoc ω‖ ^ 2 + 2 * ⟪gradF (x ω), gStoc ω⟫ := by
    intro ω
    have hsq := norm_sub_sq_real (gradF (x ω)) (gStoc ω)
    have hg : 0 ≤ ‖gradF (x ω)‖ ^ 2 := sq_nonneg _
    linarith
  calc ∫ ω, ‖gStoc ω‖ ^ 2 ∂ℙ
      ≤ ∫ ω, (‖gradF (x ω) - gStoc ω‖ ^ 2 + 2 * ⟪gradF (x ω), gStoc ω⟫) ∂ℙ :=
        integral_mono hint_stoc (hint_var.add (hint_ig.const_mul 2)) hpt
    _ = ∫ ω, ‖gradF (x ω) - gStoc ω‖ ^ 2 ∂ℙ + 2 * ∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ := by
        rw [integral_add hint_var (hint_ig.const_mul 2), integral_const_mul]

private lemma nonconvex_smooth_step_integral_le {L eta lam : ℝ}
    {F : E → ℝ} {gradF : E → E} {x xc gStoc xNext : Ω → E}
    (hF : TauCeti.HasLipschitzGrad L F gradF) (hL : 0 < L)
    (hstep : ∀ ω, xNext ω = x ω - eta • gStoc ω - (eta * lam) • (x ω - xc ω))
    (hint_Fx : Integrable (fun ω ↦ F (x ω)) ℙ)
    (hint_FxNext : Integrable (fun ω ↦ F (xNext ω)) ℙ)
    (hint_stoc : Integrable (fun ω ↦ ‖gStoc ω‖ ^ 2) ℙ)
    (hint_cons : Integrable (fun ω ↦ ‖x ω - xc ω‖ ^ 2) ℙ)
    (hint_ig : Integrable (fun ω ↦ ⟪gradF (x ω), gStoc ω⟫) ℙ)
    (hint_ic : Integrable (fun ω ↦ ⟪gradF (x ω), x ω - xc ω⟫) ℙ) :
    ∫ ω, F (xNext ω) ∂ℙ ≤ ∫ ω, F (x ω) ∂ℙ -
      eta * ∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ -
      (eta * lam) * ∫ ω, ⟪gradF (x ω), x ω - xc ω⟫ ∂ℙ +
      L * eta ^ 2 * ∫ ω, ‖gStoc ω‖ ^ 2 ∂ℙ +
      L * eta ^ 2 * lam ^ 2 * ∫ ω, ‖x ω - xc ω‖ ^ 2 ∂ℙ := by
  have hpt_smooth : ∀ ω, F (xNext ω) ≤ (F (x ω) -
      eta * ⟪gradF (x ω), gStoc ω⟫ - (eta * lam) * ⟪gradF (x ω), x ω - xc ω⟫ +
      L * eta ^ 2 * ‖gStoc ω‖ ^ 2) + L * eta ^ 2 * lam ^ 2 * ‖x ω - xc ω‖ ^ 2 := by
    intro ω
    have hquad := hF.apply_le_add_inner_add_div_norm_sq (x ω) (xNext ω)
    have hdiff : xNext ω - x ω = -(eta • gStoc ω + (eta * lam) • (x ω - xc ω)) := by
      rw [hstep ω]; module
    have hinner : ⟪gradF (x ω), xNext ω - x ω⟫ =
        -eta * ⟪gradF (x ω), gStoc ω⟫ - (eta * lam) * ⟪gradF (x ω), x ω - xc ω⟫ := by
      rw [hdiff, inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      ring
    have hnorm_sq : ‖xNext ω - x ω‖ ^ 2 ≤
        2 * eta ^ 2 * ‖gStoc ω‖ ^ 2 + 2 * eta ^ 2 * lam ^ 2 * ‖x ω - xc ω‖ ^ 2 := by
      rw [hdiff, norm_neg]
      have hsub := sq_nonneg ‖eta • gStoc ω - (eta * lam) • (x ω - xc ω)‖
      have hadd := norm_add_sq_real (eta • gStoc ω) ((eta * lam) • (x ω - xc ω))
      have hmin := norm_sub_sq_real (eta • gStoc ω) ((eta * lam) • (x ω - xc ω))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs] at hadd hmin
      linarith
    have hL_half : 0 ≤ L / 2 := div_nonneg hL.le zero_le_two
    nlinarith
  have hi1 : Integrable (fun ω ↦ F (x ω) - eta * ⟪gradF (x ω), gStoc ω⟫) ℙ :=
    hint_Fx.sub (hint_ig.const_mul eta)
  have hi2 : Integrable (fun ω ↦ (F (x ω) - eta * ⟪gradF (x ω), gStoc ω⟫) -
      (eta * lam) * ⟪gradF (x ω), x ω - xc ω⟫) ℙ :=
    hi1.sub (hint_ic.const_mul (eta * lam))
  have hi3 : Integrable (fun ω ↦ (F (x ω) - eta * ⟪gradF (x ω), gStoc ω⟫ -
      (eta * lam) * ⟪gradF (x ω), x ω - xc ω⟫) + L * eta ^ 2 * ‖gStoc ω‖ ^ 2) ℙ :=
    hi2.add (hint_stoc.const_mul (L * eta ^ 2))
  have hi4 : Integrable (fun ω ↦ (F (x ω) - eta * ⟪gradF (x ω), gStoc ω⟫ -
      (eta * lam) * ⟪gradF (x ω), x ω - xc ω⟫ + L * eta ^ 2 * ‖gStoc ω‖ ^ 2) +
      L * eta ^ 2 * lam ^ 2 * ‖x ω - xc ω‖ ^ 2) ℙ :=
    hi3.add (hint_cons.const_mul (L * eta ^ 2 * lam ^ 2))
  calc ∫ ω, F (xNext ω) ∂ℙ
      ≤ ∫ ω, ((F (x ω) - eta * ⟪gradF (x ω), gStoc ω⟫ -
          (eta * lam) * ⟪gradF (x ω), x ω - xc ω⟫ +
          L * eta ^ 2 * ‖gStoc ω‖ ^ 2) +
          L * eta ^ 2 * lam ^ 2 * ‖x ω - xc ω‖ ^ 2) ∂ℙ :=
        integral_mono hint_FxNext hi4 hpt_smooth
    _ = ∫ ω, F (x ω) ∂ℙ - eta * ∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ -
          (eta * lam) * ∫ ω, ⟪gradF (x ω), x ω - xc ω⟫ ∂ℙ +
          L * eta ^ 2 * ∫ ω, ‖gStoc ω‖ ^ 2 ∂ℙ +
          L * eta ^ 2 * lam ^ 2 * ∫ ω, ‖x ω - xc ω‖ ^ 2 ∂ℙ := by
        rw [integral_add hi3 (hint_cons.const_mul (L * eta ^ 2 * lam ^ 2)),
          integral_add hi2 (hint_stoc.const_mul (L * eta ^ 2)),
          integral_sub hi1 (hint_ic.const_mul (eta * lam)),
          integral_sub hint_Fx (hint_ig.const_mul eta),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

private lemma nonconvex_smooth_step_integral_le_of_exact_norm {L eta lam : ℝ}
    {F : E → ℝ} {gradF : E → E} {x xc gStoc xNext : Ω → E}
    (hF : TauCeti.HasLipschitzGrad L F gradF)
    (hstep : ∀ ω, xNext ω = x ω - eta • gStoc ω - (eta * lam) • (x ω - xc ω))
    (hint_Fx : Integrable (fun ω ↦ F (x ω)) ℙ)
    (hint_FxNext : Integrable (fun ω ↦ F (xNext ω)) ℙ)
    (hint_stoc : Integrable (fun ω ↦ ‖gStoc ω‖ ^ 2) ℙ)
    (hint_cons : Integrable (fun ω ↦ ‖x ω - xc ω‖ ^ 2) ℙ)
    (hint_ig : Integrable (fun ω ↦ ⟪gradF (x ω), gStoc ω⟫) ℙ)
    (hint_ic : Integrable (fun ω ↦ ⟪gradF (x ω), x ω - xc ω⟫) ℙ)
    (hint_sc : Integrable (fun ω ↦ ⟪gStoc ω, x ω - xc ω⟫) ℙ) :
    ∫ ω, F (xNext ω) ∂ℙ ≤ ∫ ω, F (x ω) ∂ℙ -
      eta * ∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ -
      (eta * lam) * ∫ ω, ⟪gradF (x ω), x ω - xc ω⟫ ∂ℙ +
      (L * eta ^ 2 / 2) * ∫ ω, ‖gStoc ω‖ ^ 2 ∂ℙ +
      (L * eta ^ 2 * lam) * ∫ ω, ⟪gStoc ω, x ω - xc ω⟫ ∂ℙ +
      (L * eta ^ 2 * lam ^ 2 / 2) * ∫ ω, ‖x ω - xc ω‖ ^ 2 ∂ℙ := by
  have hpt_smooth : ∀ ω, F (xNext ω) ≤ (F (x ω) -
      eta * ⟪gradF (x ω), gStoc ω⟫ - (eta * lam) * ⟪gradF (x ω), x ω - xc ω⟫ +
      (L * eta ^ 2 / 2) * ‖gStoc ω‖ ^ 2 +
      (L * eta ^ 2 * lam) * ⟪gStoc ω, x ω - xc ω⟫) +
      (L * eta ^ 2 * lam ^ 2 / 2) * ‖x ω - xc ω‖ ^ 2 := by
    intro ω
    have hquad := hF.apply_le_add_inner_add_div_norm_sq (x ω) (xNext ω)
    have hdiff : xNext ω - x ω = -(eta • gStoc ω + (eta * lam) • (x ω - xc ω)) := by
      rw [hstep ω]; module
    have hinner : ⟪gradF (x ω), xNext ω - x ω⟫ =
        -eta * ⟪gradF (x ω), gStoc ω⟫ - (eta * lam) * ⟪gradF (x ω), x ω - xc ω⟫ := by
      rw [hdiff, inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      ring
    have hnorm_sq : ‖xNext ω - x ω‖ ^ 2 =
        eta ^ 2 * ‖gStoc ω‖ ^ 2 + 2 * eta ^ 2 * lam * ⟪gStoc ω, x ω - xc ω⟫ +
        eta ^ 2 * lam ^ 2 * ‖x ω - xc ω‖ ^ 2 := by
      rw [hdiff, norm_neg, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hinner, hnorm_sq] at hquad
    linarith
  have hi1 : Integrable (fun ω ↦ F (x ω) - eta * ⟪gradF (x ω), gStoc ω⟫) ℙ :=
    hint_Fx.sub (hint_ig.const_mul eta)
  have hi2 : Integrable (fun ω ↦ (F (x ω) - eta * ⟪gradF (x ω), gStoc ω⟫) -
      (eta * lam) * ⟪gradF (x ω), x ω - xc ω⟫) ℙ :=
    hi1.sub (hint_ic.const_mul (eta * lam))
  have hi3 : Integrable (fun ω ↦ (F (x ω) - eta * ⟪gradF (x ω), gStoc ω⟫ -
      (eta * lam) * ⟪gradF (x ω), x ω - xc ω⟫) +
      (L * eta ^ 2 / 2) * ‖gStoc ω‖ ^ 2) ℙ :=
    hi2.add (hint_stoc.const_mul (L * eta ^ 2 / 2))
  have hi4 : Integrable (fun ω ↦ (F (x ω) - eta * ⟪gradF (x ω), gStoc ω⟫ -
      (eta * lam) * ⟪gradF (x ω), x ω - xc ω⟫ +
      (L * eta ^ 2 / 2) * ‖gStoc ω‖ ^ 2) +
      (L * eta ^ 2 * lam) * ⟪gStoc ω, x ω - xc ω⟫) ℙ :=
    hi3.add (hint_sc.const_mul (L * eta ^ 2 * lam))
  have hi5 : Integrable (fun ω ↦ (F (x ω) - eta * ⟪gradF (x ω), gStoc ω⟫ -
      (eta * lam) * ⟪gradF (x ω), x ω - xc ω⟫ +
      (L * eta ^ 2 / 2) * ‖gStoc ω‖ ^ 2 +
      (L * eta ^ 2 * lam) * ⟪gStoc ω, x ω - xc ω⟫) +
      (L * eta ^ 2 * lam ^ 2 / 2) * ‖x ω - xc ω‖ ^ 2) ℙ :=
    hi4.add (hint_cons.const_mul (L * eta ^ 2 * lam ^ 2 / 2))
  calc ∫ ω, F (xNext ω) ∂ℙ
      ≤ ∫ ω, ((F (x ω) - eta * ⟪gradF (x ω), gStoc ω⟫ -
          (eta * lam) * ⟪gradF (x ω), x ω - xc ω⟫ +
          (L * eta ^ 2 / 2) * ‖gStoc ω‖ ^ 2 +
          (L * eta ^ 2 * lam) * ⟪gStoc ω, x ω - xc ω⟫) +
          (L * eta ^ 2 * lam ^ 2 / 2) * ‖x ω - xc ω‖ ^ 2) ∂ℙ :=
        integral_mono hint_FxNext hi5 hpt_smooth
    _ = ∫ ω, F (x ω) ∂ℙ - eta * ∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ -
          (eta * lam) * ∫ ω, ⟪gradF (x ω), x ω - xc ω⟫ ∂ℙ +
          (L * eta ^ 2 / 2) * ∫ ω, ‖gStoc ω‖ ^ 2 ∂ℙ +
          (L * eta ^ 2 * lam) * ∫ ω, ⟪gStoc ω, x ω - xc ω⟫ ∂ℙ +
          (L * eta ^ 2 * lam ^ 2 / 2) * ∫ ω, ‖x ω - xc ω‖ ^ 2 ∂ℙ := by
        rw [integral_add hi4 (hint_cons.const_mul (L * eta ^ 2 * lam ^ 2 / 2)),
          integral_add hi3 (hint_sc.const_mul (L * eta ^ 2 * lam)),
          integral_add hi2 (hint_stoc.const_mul (L * eta ^ 2 / 2)),
          integral_sub hi1 (hint_ic.const_mul (eta * lam)),
          integral_sub hint_Fx (hint_ig.const_mul eta),
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul]

private lemma nonconvex_one_step_master {α β eta lam sigma zeta rho : ℝ}
    {F : E → ℝ} {gradF : E → E} {x xc gStoc xNext : Ω → E}
    (hα_nonneg : 0 ≤ α) (heta_pos : 0 < eta) (hlam_nonneg : 0 ≤ lam)
    (hα_eta : α * eta ≤ 1 / 3 - lam)
    (hint_grad : Integrable (fun ω ↦ ‖gradF (x ω)‖ ^ 2) ℙ)
    (hint_stoc : Integrable (fun ω ↦ ‖gStoc ω‖ ^ 2) ℙ)
    (hint_var : Integrable (fun ω ↦ ‖gradF (x ω) - gStoc ω‖ ^ 2) ℙ)
    (hint_cons : Integrable (fun ω ↦ ‖x ω - xc ω‖ ^ 2) ℙ)
    (hint_ig : Integrable (fun ω ↦ ⟪gradF (x ω), gStoc ω⟫) ℙ)
    (hint_ic : Integrable (fun ω ↦ ⟪gradF (x ω), x ω - xc ω⟫) ℙ)
    (hint_ineq : ∫ ω, F (xNext ω) ∂ℙ ≤ ∫ ω, F (x ω) ∂ℙ -
      eta * ∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ -
      (eta * lam) * ∫ ω, ⟪gradF (x ω), x ω - xc ω⟫ ∂ℙ +
      (α * eta ^ 2 / 2) * ∫ ω, ‖gStoc ω‖ ^ 2 ∂ℙ +
      (α * eta ^ 2 * lam ^ 2 / 2) * ∫ ω, ‖x ω - xc ω‖ ^ 2 ∂ℙ)
    (hcross_g : -∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ ≤
      (1 / 2) * (β - ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ))
    (hvar : ∫ ω, ‖gStoc ω - gradF (x ω)‖ ^ 2 ∂ℙ ≤ sigma ^ 2 + zeta ^ 2)
    (hcons : ∫ ω, ‖x ω - xc ω‖ ^ 2 ∂ℙ ≤ rho ^ 2) :
    ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ ≤
      (3 / eta) * (∫ ω, F (x ω) ∂ℙ - ∫ ω, F (xNext ω) ∂ℙ +
        ((eta - α * eta ^ 2) / 2) * β +
        (α * eta ^ 2 / 2) * (sigma ^ 2 + zeta ^ 2) +
        (eta * lam / 2 + α * eta ^ 2 * lam ^ 2 / 2) * rho ^ 2) := by
  have hcoeff_nonneg : 0 ≤ eta - α * eta ^ 2 := by
    have h1 : α * eta ≤ 1 := by linarith
    nlinarith
  have hcross_c := nonconvex_cross_consensus_bound hint_ic hint_grad hint_cons hcons
  have hvar' : ∫ ω, ‖gradF (x ω) - gStoc ω‖ ^ 2 ∂ℙ ≤ sigma ^ 2 + zeta ^ 2 := by
    simpa only [norm_sub_rev] using hvar
  have hgrad_nonneg : 0 ≤ ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ := integral_nonneg fun _ ↦ sq_nonneg _
  have hmul_g := mul_le_mul_of_nonneg_left hcross_g hcoeff_nonneg
  have hmul_c := mul_le_mul_of_nonneg_left hcross_c (mul_nonneg heta_pos.le hlam_nonneg)
  have hmul_v := mul_le_mul_of_nonneg_left hvar'
    (div_nonneg (mul_nonneg hα_nonneg (sq_nonneg eta)) zero_le_two)
  have hmul_rho := mul_le_mul_of_nonneg_left hcons
    (div_nonneg (mul_nonneg (mul_nonneg hα_nonneg (sq_nonneg eta)) (sq_nonneg lam)) zero_le_two)
  have hmul_stoc := mul_le_mul_of_nonneg_left
    (integral_norm_stoc_le hint_stoc hint_var hint_ig)
    (div_nonneg (mul_nonneg hα_nonneg (sq_nonneg eta)) zero_le_two)
  have hstep_comb : (eta * (1 - lam - α * eta) / 2) * ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ ≤
      ∫ ω, F (x ω) ∂ℙ - ∫ ω, F (xNext ω) ∂ℙ +
        ((eta - α * eta ^ 2) / 2) * β +
        (α * eta ^ 2 / 2) * (sigma ^ 2 + zeta ^ 2) +
        (eta * lam / 2 + α * eta ^ 2 * lam ^ 2 / 2) * rho ^ 2 := by linarith
  have hthird : (eta / 3) * ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ ≤
      (eta * (1 - lam - α * eta) / 2) * ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ := by
    refine mul_le_mul_of_nonneg_right ?_ hgrad_nonneg
    nlinarith
  have hfinal := mul_le_mul_of_nonneg_left (hthird.trans hstep_comb)
    (div_pos three_pos heta_pos).le
  have hcancel : (3 / eta) * ((eta / 3) * ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ) =
      ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ := by field_simp [heta_pos.ne']
  linarith

/-- General one-step expected descent inequality for `L`-smooth non-convex objectives (without
requiring conditional unbiasedness of `gStoc` for `gradLocal`) under the GRAWA update
`xNext ω = x ω - eta • gStoc ω - (eta * lam) • (x ω - xc ω)`: for `0 < eta ≤ (1 / 3 - lam) /
(2 * L)`, `∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ ≤ (3 / eta) * (∫ ω, F (x ω) ∂ℙ - ∫ ω, F (xNext ω) ∂ℙ +
(eta / 2) * (sigma ^ 2 + zeta ^ 2) + (eta * lam / 2 + eta ^ 2 * lam ^ 2 * L) * rho ^ 2)`. -/
theorem nonconvex_one_step_descent {L eta lam sigma zeta rho : ℝ}
    {F : E → ℝ} {gradF : E → E} {x xc gStoc xNext : Ω → E}
    (hF : TauCeti.HasLipschitzGrad L F gradF) (hL : 0 < L)
    (heta_pos : 0 < eta) (hlam_nonneg : 0 ≤ lam)
    (heta_le : eta ≤ (1 / 3 - lam) / (2 * L))
    (hstep : ∀ ω, xNext ω = x ω - eta • gStoc ω - (eta * lam) • (x ω - xc ω))
    (hint_Fx : Integrable (fun ω ↦ F (x ω)) ℙ)
    (hint_FxNext : Integrable (fun ω ↦ F (xNext ω)) ℙ)
    (hint_grad : Integrable (fun ω ↦ ‖gradF (x ω)‖ ^ 2) ℙ)
    (hint_stoc : Integrable (fun ω ↦ ‖gStoc ω‖ ^ 2) ℙ)
    (hint_var : Integrable (fun ω ↦ ‖gradF (x ω) - gStoc ω‖ ^ 2) ℙ)
    (hint_cons : Integrable (fun ω ↦ ‖x ω - xc ω‖ ^ 2) ℙ)
    (hint_ig : Integrable (fun ω ↦ ⟪gradF (x ω), gStoc ω⟫) ℙ)
    (hint_ic : Integrable (fun ω ↦ ⟪gradF (x ω), x ω - xc ω⟫) ℙ)
    (hvar : ∫ ω, ‖gStoc ω - gradF (x ω)‖ ^ 2 ∂ℙ ≤ sigma ^ 2 + zeta ^ 2)
    (hcons : ∫ ω, ‖x ω - xc ω‖ ^ 2 ∂ℙ ≤ rho ^ 2) :
    ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ ≤
      (3 / eta) * (∫ ω, F (x ω) ∂ℙ - ∫ ω, F (xNext ω) ∂ℙ +
        (eta / 2) * (sigma ^ 2 + zeta ^ 2) +
        (eta * lam / 2 + eta ^ 2 * lam ^ 2 * L) * rho ^ 2) := by
  have h2Leta : (2 * L) * eta ≤ 1 / 3 - lam := by
    have hmul := (le_div_iff₀ (mul_pos zero_lt_two hL)).mp heta_le
    linarith
  have hint_ineq := nonconvex_smooth_step_integral_le hF hL hstep hint_Fx hint_FxNext
    hint_stoc hint_cons hint_ig hint_ic
  have hvar' : ∫ ω, ‖gradF (x ω) - gStoc ω‖ ^ 2 ∂ℙ ≤ sigma ^ 2 + zeta ^ 2 := by
    simpa only [norm_sub_rev] using hvar
  have hcross_g : -∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ ≤
      (1 / 2) * ((sigma ^ 2 + zeta ^ 2) - ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ) := by
    linarith [nonconvex_cross_grad_bound hint_ig hint_var hint_grad]
  have hm := nonconvex_one_step_master (F := F) (xNext := xNext)
    (α := 2 * L) (β := sigma ^ 2 + zeta ^ 2)
    (by positivity) heta_pos hlam_nonneg h2Leta hint_grad hint_stoc hint_var hint_cons
    hint_ig hint_ic (by linarith) hcross_g hvar hcons
  have hcancel : (3 / eta) * (∫ ω, F (x ω) ∂ℙ - ∫ ω, F (xNext ω) ∂ℙ +
        ((eta - 2 * L * eta ^ 2) / 2) * (sigma ^ 2 + zeta ^ 2) +
        (2 * L * eta ^ 2 / 2) * (sigma ^ 2 + zeta ^ 2) +
        (eta * lam / 2 + 2 * L * eta ^ 2 * lam ^ 2 / 2) * rho ^ 2) =
      (3 / eta) * (∫ ω, F (x ω) ∂ℙ - ∫ ω, F (xNext ω) ∂ℙ +
        (eta / 2) * (sigma ^ 2 + zeta ^ 2) +
        (eta * lam / 2 + eta ^ 2 * lam ^ 2 * L) * rho ^ 2) := by ring
  linarith

/-- General one-step descent inequality under nonpositive expected cross inner product
`∫ ω, ⟪gStoc ω, x ω - xc ω⟫ ∂ℙ ≤ 0` and step size `0 < eta ≤ (1 / 3 - lam) / L` (without requiring
conditional unbiasedness of `gStoc` for `gradLocal`). -/
theorem nonconvex_one_step_descent_of_inner_nonpos {L eta lam sigma zeta rho : ℝ}
    {F : E → ℝ} {gradF : E → E} {x xc gStoc xNext : Ω → E}
    (hF : TauCeti.HasLipschitzGrad L F gradF) (hL : 0 < L)
    (heta_pos : 0 < eta) (hlam_nonneg : 0 ≤ lam)
    (heta_le : eta ≤ (1 / 3 - lam) / L)
    (hstep : ∀ ω, xNext ω = x ω - eta • gStoc ω - (eta * lam) • (x ω - xc ω))
    (hint_Fx : Integrable (fun ω ↦ F (x ω)) ℙ)
    (hint_FxNext : Integrable (fun ω ↦ F (xNext ω)) ℙ)
    (hint_grad : Integrable (fun ω ↦ ‖gradF (x ω)‖ ^ 2) ℙ)
    (hint_stoc : Integrable (fun ω ↦ ‖gStoc ω‖ ^ 2) ℙ)
    (hint_var : Integrable (fun ω ↦ ‖gradF (x ω) - gStoc ω‖ ^ 2) ℙ)
    (hint_cons : Integrable (fun ω ↦ ‖x ω - xc ω‖ ^ 2) ℙ)
    (hint_ig : Integrable (fun ω ↦ ⟪gradF (x ω), gStoc ω⟫) ℙ)
    (hint_ic : Integrable (fun ω ↦ ⟪gradF (x ω), x ω - xc ω⟫) ℙ)
    (hint_sc : Integrable (fun ω ↦ ⟪gStoc ω, x ω - xc ω⟫) ℙ)
    (hcross_sc : ∫ ω, ⟪gStoc ω, x ω - xc ω⟫ ∂ℙ ≤ 0)
    (hvar : ∫ ω, ‖gStoc ω - gradF (x ω)‖ ^ 2 ∂ℙ ≤ sigma ^ 2 + zeta ^ 2)
    (hcons : ∫ ω, ‖x ω - xc ω‖ ^ 2 ∂ℙ ≤ rho ^ 2) :
    ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ ≤
      (3 / eta) * (∫ ω, F (x ω) ∂ℙ - ∫ ω, F (xNext ω) ∂ℙ +
        (eta / 2) * (sigma ^ 2 + zeta ^ 2) +
        (eta * lam / 2 + eta ^ 2 * lam ^ 2 * L / 2) * rho ^ 2) := by
  have hLeta : L * eta ≤ 1 / 3 - lam := by
    have hmul := (le_div_iff₀ hL).mp heta_le
    linarith
  have hint_ineq := nonconvex_smooth_step_integral_le_of_exact_norm hF hstep hint_Fx hint_FxNext
    hint_stoc hint_cons hint_ig hint_ic hint_sc
  have hmul_sc := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg hL.le (sq_nonneg eta)) hlam_nonneg) hcross_sc
  have hvar' : ∫ ω, ‖gradF (x ω) - gStoc ω‖ ^ 2 ∂ℙ ≤ sigma ^ 2 + zeta ^ 2 := by
    simpa only [norm_sub_rev] using hvar
  have hcross_g : -∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ ≤
      (1 / 2) * ((sigma ^ 2 + zeta ^ 2) - ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ) := by
    linarith [nonconvex_cross_grad_bound hint_ig hint_var hint_grad]
  have hm := nonconvex_one_step_master (F := F) (xNext := xNext)
    (α := L) (β := sigma ^ 2 + zeta ^ 2)
    hL.le heta_pos hlam_nonneg hLeta hint_grad hint_stoc hint_var hint_cons
    hint_ig hint_ic (by linarith) hcross_g hvar hcons
  have hcancel : (3 / eta) * (∫ ω, F (x ω) ∂ℙ - ∫ ω, F (xNext ω) ∂ℙ +
        ((eta - L * eta ^ 2) / 2) * (sigma ^ 2 + zeta ^ 2) +
        (L * eta ^ 2 / 2) * (sigma ^ 2 + zeta ^ 2) +
        (eta * lam / 2 + L * eta ^ 2 * lam ^ 2 / 2) * rho ^ 2) =
      (3 / eta) * (∫ ω, F (x ω) ∂ℙ - ∫ ω, F (xNext ω) ∂ℙ +
        (eta / 2) * (sigma ^ 2 + zeta ^ 2) +
        (eta * lam / 2 + eta ^ 2 * lam ^ 2 * L / 2) * rho ^ 2) := by ring
  linarith

/-- Conditionally unbiased one-step expected descent inequality (`appendix.tex:733-801`,
unconditional step size `0 < eta ≤ (1 / 3 - lam) / (2 * L)`): when `gStoc` is conditionally
unbiased for `gradLocal (x ω)` (`𝔼[⟪∇F(x), gStoc⟫] = 𝔼[⟪∇F(x), ∇f_m(x)⟫]`), the `O(eta)` variance
term `(eta / 2) * sigma ^ 2` vanishes and stochastic noise enters purely at order `O(eta ^ 2)`. -/
theorem nonconvex_one_step_descent_unbiased {L eta lam sigma zeta rho : ℝ}
    {F : E → ℝ} {gradF gradLocal : E → E} {x xc gStoc xNext : Ω → E}
    (hF : TauCeti.HasLipschitzGrad L F gradF) (hL : 0 < L)
    (heta_pos : 0 < eta) (hlam_nonneg : 0 ≤ lam)
    (heta_le : eta ≤ (1 / 3 - lam) / (2 * L))
    (hstep : ∀ ω, xNext ω = x ω - eta • gStoc ω - (eta * lam) • (x ω - xc ω))
    (hint_Fx : Integrable (fun ω ↦ F (x ω)) ℙ)
    (hint_FxNext : Integrable (fun ω ↦ F (xNext ω)) ℙ)
    (hint_grad : Integrable (fun ω ↦ ‖gradF (x ω)‖ ^ 2) ℙ)
    (hint_stoc : Integrable (fun ω ↦ ‖gStoc ω‖ ^ 2) ℙ)
    (hint_var : Integrable (fun ω ↦ ‖gradF (x ω) - gStoc ω‖ ^ 2) ℙ)
    (hint_loc_diff : Integrable (fun ω ↦ ‖gradLocal (x ω) - gradF (x ω)‖ ^ 2) ℙ)
    (hint_cons : Integrable (fun ω ↦ ‖x ω - xc ω‖ ^ 2) ℙ)
    (hint_ig : Integrable (fun ω ↦ ⟪gradF (x ω), gStoc ω⟫) ℙ)
    (hint_ig_loc : Integrable (fun ω ↦ ⟪gradF (x ω), gradLocal (x ω)⟫) ℙ)
    (hint_ic : Integrable (fun ω ↦ ⟪gradF (x ω), x ω - xc ω⟫) ℙ)
    (hunbiased : ∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ = ∫ ω, ⟪gradF (x ω), gradLocal (x ω)⟫ ∂ℙ)
    (hzeta : ∫ ω, ‖gradLocal (x ω) - gradF (x ω)‖ ^ 2 ∂ℙ ≤ zeta ^ 2)
    (hvar : ∫ ω, ‖gStoc ω - gradF (x ω)‖ ^ 2 ∂ℙ ≤ sigma ^ 2 + zeta ^ 2)
    (hcons : ∫ ω, ‖x ω - xc ω‖ ^ 2 ∂ℙ ≤ rho ^ 2) :
    ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ ≤
      (3 / eta) * (∫ ω, F (x ω) ∂ℙ - ∫ ω, F (xNext ω) ∂ℙ +
        (eta / 2) * zeta ^ 2 + L * eta ^ 2 * sigma ^ 2 +
        (eta * lam / 2 + eta ^ 2 * lam ^ 2 * L) * rho ^ 2) := by
  have h2Leta : (2 * L) * eta ≤ 1 / 3 - lam := by
    have hmul := (le_div_iff₀ (mul_pos zero_lt_two hL)).mp heta_le
    linarith
  have hint_ineq := nonconvex_smooth_step_integral_le hF hL hstep hint_Fx hint_FxNext
    hint_stoc hint_cons hint_ig hint_ic
  have hm := nonconvex_one_step_master (F := F) (xNext := xNext)
    (α := 2 * L) (β := zeta ^ 2)
    (by positivity) heta_pos hlam_nonneg h2Leta hint_grad hint_stoc hint_var hint_cons
    hint_ig hint_ic (by linarith)
    (nonconvex_cross_grad_bound_of_unbiased hint_ig_loc hint_loc_diff hint_grad hunbiased hzeta)
    hvar hcons
  have hcancel : (3 / eta) * (∫ ω, F (x ω) ∂ℙ - ∫ ω, F (xNext ω) ∂ℙ +
        ((eta - 2 * L * eta ^ 2) / 2) * zeta ^ 2 +
        (2 * L * eta ^ 2 / 2) * (sigma ^ 2 + zeta ^ 2) +
        (eta * lam / 2 + 2 * L * eta ^ 2 * lam ^ 2 / 2) * rho ^ 2) =
      (3 / eta) * (∫ ω, F (x ω) ∂ℙ - ∫ ω, F (xNext ω) ∂ℙ +
        (eta / 2) * zeta ^ 2 + L * eta ^ 2 * sigma ^ 2 +
        (eta * lam / 2 + eta ^ 2 * lam ^ 2 * L) * rho ^ 2) := by ring
  linarith

/-- Sharp conditionally unbiased one-step expected descent inequality (`appendix.tex:801`) under
`∫ ω, ⟪gStoc ω, x ω - xc ω⟫ ∂ℙ ≤ 0` and step size `0 < eta ≤ (1 / 3 - lam) / L`, eliminating the
`O(eta)` `sigma ^ 2` term and matching `(1 / 2) * eta ^ 2 * lam ^ 2 * L * rho ^ 2`. -/
theorem nonconvex_one_step_descent_unbiased_of_inner_nonpos {L eta lam sigma zeta rho : ℝ}
    {F : E → ℝ} {gradF gradLocal : E → E} {x xc gStoc xNext : Ω → E}
    (hF : TauCeti.HasLipschitzGrad L F gradF) (hL : 0 < L)
    (heta_pos : 0 < eta) (hlam_nonneg : 0 ≤ lam)
    (heta_le : eta ≤ (1 / 3 - lam) / L)
    (hstep : ∀ ω, xNext ω = x ω - eta • gStoc ω - (eta * lam) • (x ω - xc ω))
    (hint_Fx : Integrable (fun ω ↦ F (x ω)) ℙ)
    (hint_FxNext : Integrable (fun ω ↦ F (xNext ω)) ℙ)
    (hint_grad : Integrable (fun ω ↦ ‖gradF (x ω)‖ ^ 2) ℙ)
    (hint_stoc : Integrable (fun ω ↦ ‖gStoc ω‖ ^ 2) ℙ)
    (hint_var : Integrable (fun ω ↦ ‖gradF (x ω) - gStoc ω‖ ^ 2) ℙ)
    (hint_loc_diff : Integrable (fun ω ↦ ‖gradLocal (x ω) - gradF (x ω)‖ ^ 2) ℙ)
    (hint_cons : Integrable (fun ω ↦ ‖x ω - xc ω‖ ^ 2) ℙ)
    (hint_ig : Integrable (fun ω ↦ ⟪gradF (x ω), gStoc ω⟫) ℙ)
    (hint_ig_loc : Integrable (fun ω ↦ ⟪gradF (x ω), gradLocal (x ω)⟫) ℙ)
    (hint_ic : Integrable (fun ω ↦ ⟪gradF (x ω), x ω - xc ω⟫) ℙ)
    (hint_sc : Integrable (fun ω ↦ ⟪gStoc ω, x ω - xc ω⟫) ℙ)
    (hcross_sc : ∫ ω, ⟪gStoc ω, x ω - xc ω⟫ ∂ℙ ≤ 0)
    (hunbiased : ∫ ω, ⟪gradF (x ω), gStoc ω⟫ ∂ℙ = ∫ ω, ⟪gradF (x ω), gradLocal (x ω)⟫ ∂ℙ)
    (hzeta : ∫ ω, ‖gradLocal (x ω) - gradF (x ω)‖ ^ 2 ∂ℙ ≤ zeta ^ 2)
    (hvar : ∫ ω, ‖gStoc ω - gradF (x ω)‖ ^ 2 ∂ℙ ≤ sigma ^ 2 + zeta ^ 2)
    (hcons : ∫ ω, ‖x ω - xc ω‖ ^ 2 ∂ℙ ≤ rho ^ 2) :
    ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂ℙ ≤
      (3 / eta) * (∫ ω, F (x ω) ∂ℙ - ∫ ω, F (xNext ω) ∂ℙ +
        (eta / 2) * zeta ^ 2 + (L * eta ^ 2 / 2) * sigma ^ 2 +
        (eta * lam / 2 + eta ^ 2 * lam ^ 2 * L / 2) * rho ^ 2) := by
  have hLeta : L * eta ≤ 1 / 3 - lam := by
    have hmul := (le_div_iff₀ hL).mp heta_le
    linarith
  have hint_ineq := nonconvex_smooth_step_integral_le_of_exact_norm hF hstep hint_Fx hint_FxNext
    hint_stoc hint_cons hint_ig hint_ic hint_sc
  have hmul_sc := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg hL.le (sq_nonneg eta)) hlam_nonneg) hcross_sc
  have hm := nonconvex_one_step_master (F := F) (xNext := xNext)
    (α := L) (β := zeta ^ 2)
    hL.le heta_pos hlam_nonneg hLeta hint_grad hint_stoc hint_var hint_cons
    hint_ig hint_ic (by linarith)
    (nonconvex_cross_grad_bound_of_unbiased hint_ig_loc hint_loc_diff hint_grad hunbiased hzeta)
    hvar hcons
  have hcancel : (3 / eta) * (∫ ω, F (x ω) ∂ℙ - ∫ ω, F (xNext ω) ∂ℙ +
        ((eta - L * eta ^ 2) / 2) * zeta ^ 2 +
        (L * eta ^ 2 / 2) * (sigma ^ 2 + zeta ^ 2) +
        (eta * lam / 2 + L * eta ^ 2 * lam ^ 2 / 2) * rho ^ 2) =
      (3 / eta) * (∫ ω, F (x ω) ∂ℙ - ∫ ω, F (xNext ω) ∂ℙ +
        (eta / 2) * zeta ^ 2 + (L * eta ^ 2 / 2) * sigma ^ 2 +
        (eta * lam / 2 + eta ^ 2 * lam ^ 2 * L / 2) * rho ^ 2) := by ring
  linarith

end OneStepDescent

/-! ### Multi-Step Ergodic Non-Convex Convergence Rate (Section 3.3.3, Appendix E.3) -/

section MultiStepConvergence

variable {ι Ω E : Type*} [Fintype ι] [Nonempty ι]
variable [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private lemma grawa_nonconvex_telescope_avg {N : ℕ} (hN : 0 < N)
    {eta FStar C : ℝ} {F : E → ℝ} {gradF : E → E} {x₀ : E}
    {x : ℕ → ι → Ω → E}
    (heta_pos : 0 < eta)
    (hx₀ : ∀ m, ∫ ω, F (x 0 m ω) ∂ℙ ≤ F x₀)
    (hmin : ∀ y, FStar ≤ F y)
    (hint_FN : ∀ m, Integrable (fun ω ↦ F (x N m ω)) ℙ)
    (hstep_bound : ∀ m, ∀ t ∈ range N,
      ∫ ω, ‖gradF (x t m ω)‖ ^ 2 ∂ℙ ≤
        (3 / eta) * (∫ ω, F (x t m ω) ∂ℙ - ∫ ω, F (x (t + 1) m ω) ∂ℙ) + C) :
    (1 / ((Fintype.card ι : ℝ) * (N : ℝ))) *
        ∑ m : ι, ∑ t ∈ range N, ∫ ω, ‖gradF (x t m ω)‖ ^ 2 ∂ℙ ≤
      (3 * (F x₀ - FStar)) / ((N : ℝ) * eta) + C := by
  have hworker : ∀ m : ι, ∑ t ∈ range N, ∫ ω, ‖gradF (x t m ω)‖ ^ 2 ∂ℙ ≤
      (3 / eta) * (F x₀ - FStar) + (N : ℝ) * C := by
    intro m
    have hsum := sum_le_sum fun t ht ↦ hstep_bound m t ht
    rw [sum_add_distrib, ← mul_sum,
      sum_range_sub' (fun t ↦ ∫ ω, F (x t m ω) ∂ℙ) N,
      sum_const, card_range, nsmul_eq_mul] at hsum
    have hFStar : FStar ≤ ∫ ω, F (x N m ω) ∂ℙ := by
      have hconst : ∫ _ : Ω, FStar ∂ℙ = FStar := by simp
      rw [← hconst]
      exact integral_mono (integrable_const FStar) (hint_FN m) (fun ω ↦ hmin (x N m ω))
    have h3eta_nonneg : 0 ≤ 3 / eta := div_nonneg three_pos.le heta_pos.le
    have hF_diff : ∫ ω, F (x 0 m ω) ∂ℙ - ∫ ω, F (x N m ω) ∂ℙ ≤ F x₀ - FStar := by
      linarith [hx₀ m]
    nlinarith
  have hM_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hMN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) * (N : ℝ) := mul_pos hM_pos hN_pos
  have htot : ∑ m : ι, ∑ t ∈ range N, ∫ ω, ‖gradF (x t m ω)‖ ^ 2 ∂ℙ ≤
      (Fintype.card ι : ℝ) * ((3 / eta) * (F x₀ - FStar) + (N : ℝ) * C) := by
    calc ∑ m : ι, ∑ t ∈ range N, ∫ ω, ‖gradF (x t m ω)‖ ^ 2 ∂ℙ
        ≤ ∑ _m : ι, ((3 / eta) * (F x₀ - FStar) + (N : ℝ) * C) :=
          sum_le_sum fun m _ ↦ hworker m
      _ = (Fintype.card ι : ℝ) * ((3 / eta) * (F x₀ - FStar) + (N : ℝ) * C) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
  have hdiv := mul_le_mul_of_nonneg_left htot (div_nonneg zero_le_one hMN_pos.le)
  have hdiv_rhs : (1 / ((Fintype.card ι : ℝ) * (N : ℝ))) *
      ((Fintype.card ι : ℝ) * ((3 / eta) * (F x₀ - FStar) + (N : ℝ) * C)) =
      (3 * (F x₀ - FStar)) / ((N : ℝ) * eta) + C := by
    field_simp [hM_pos.ne', hN_pos.ne', heta_pos.ne']
  linarith

/-- General multi-step ergodic non-convex convergence rate for GRAWA (without assuming conditional
unbiasedness of `gStoc` for `gradLocal`, using the repaired `N * eta` denominator; see
`Errata.lean` for the refutation of `M * N * eta` in `appendix.tex:807`). -/
theorem grawa_nonconvex_avg_grad_sq_bound {N : ℕ} (hN : 0 < N)
    {L eta lam sigma zeta rho FStar : ℝ}
    {F : E → ℝ} {gradF : E → E} {x₀ : E}
    {x : ℕ → ι → Ω → E} {xc : ℕ → Ω → E} {gStoc : ℕ → ι → Ω → E}
    (hF : TauCeti.HasLipschitzGrad L F gradF) (hL : 0 < L)
    (heta_pos : 0 < eta) (hlam_nonneg : 0 ≤ lam)
    (heta_le : eta ≤ (1 / 3 - lam) / (2 * L))
    (hstep : ∀ m, ∀ t ∈ range N, ∀ ω,
      x (t + 1) m ω = x t m ω - eta • gStoc t m ω - (eta * lam) • (x t m ω - xc t ω))
    (hx₀ : ∀ m, ∫ ω, F (x 0 m ω) ∂ℙ ≤ F x₀)
    (hmin : ∀ y, FStar ≤ F y)
    (hint_F : ∀ m, ∀ t ∈ range (N + 1), Integrable (fun ω ↦ F (x t m ω)) ℙ)
    (hint_grad : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ‖gradF (x t m ω)‖ ^ 2) ℙ)
    (hint_stoc : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ‖gStoc t m ω‖ ^ 2) ℙ)
    (hint_var : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ‖gradF (x t m ω) - gStoc t m ω‖ ^ 2) ℙ)
    (hint_cons : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ‖x t m ω - xc t ω‖ ^ 2) ℙ)
    (hint_ig : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ⟪gradF (x t m ω), gStoc t m ω⟫) ℙ)
    (hint_ic : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ⟪gradF (x t m ω), x t m ω - xc t ω⟫) ℙ)
    (hvar : ∀ m, ∀ t ∈ range N,
      ∫ ω, ‖gStoc t m ω - gradF (x t m ω)‖ ^ 2 ∂ℙ ≤ sigma ^ 2 + zeta ^ 2)
    (hcons : ∀ m, ∀ t ∈ range N, ∫ ω, ‖x t m ω - xc t ω‖ ^ 2 ∂ℙ ≤ rho ^ 2) :
    (1 / ((Fintype.card ι : ℝ) * (N : ℝ))) *
        ∑ m : ι, ∑ t ∈ range N, ∫ ω, ‖gradF (x t m ω)‖ ^ 2 ∂ℙ ≤
      (3 * (F x₀ - FStar)) / ((N : ℝ) * eta) +
        (3 / 2) * (sigma ^ 2 + zeta ^ 2 + lam * rho ^ 2) +
        3 * lam ^ 2 * rho ^ 2 * L * eta := by
  have hbound : ∀ m, ∀ t ∈ range N, ∫ ω, ‖gradF (x t m ω)‖ ^ 2 ∂ℙ ≤
      (3 / eta) * (∫ ω, F (x t m ω) ∂ℙ - ∫ ω, F (x (t + 1) m ω) ∂ℙ) +
        ((3 / 2) * (sigma ^ 2 + zeta ^ 2 + lam * rho ^ 2) +
          3 * lam ^ 2 * rho ^ 2 * L * eta) := by
    intro m t ht
    have ht_lt : t < N := mem_range.mp ht
    have h1 := nonconvex_one_step_descent hF hL heta_pos hlam_nonneg heta_le
      (hstep m t ht)
      (hint_F m t (mem_range.mpr (by omega)))
      (hint_F m (t + 1) (mem_range.mpr (by omega)))
      (hint_grad m t ht) (hint_stoc m t ht) (hint_var m t ht)
      (hint_cons m t ht) (hint_ig m t ht) (hint_ic m t ht)
      (hvar m t ht) (hcons m t ht)
    have hrew : (3 / eta) * (∫ ω, F (x t m ω) ∂ℙ - ∫ ω, F (x (t + 1) m ω) ∂ℙ +
          (eta / 2) * (sigma ^ 2 + zeta ^ 2) +
          (eta * lam / 2 + eta ^ 2 * lam ^ 2 * L) * rho ^ 2) =
        (3 / eta) * (∫ ω, F (x t m ω) ∂ℙ - ∫ ω, F (x (t + 1) m ω) ∂ℙ) +
          ((3 / 2) * (sigma ^ 2 + zeta ^ 2 + lam * rho ^ 2) +
            3 * lam ^ 2 * rho ^ 2 * L * eta) := by
      field_simp [heta_pos.ne']
      ring
    linarith
  have hres := grawa_nonconvex_telescope_avg hN heta_pos hx₀ hmin
    (fun m ↦ hint_F m N (mem_range.mpr (by omega))) hbound
  linarith

/-- General multi-step ergodic non-convex rate under nonpositive cross inner products
`∫ ω, ⟪gStoc t m ω, x t m ω - xc t ω⟫ ∂ℙ ≤ 0` and step size `0 < eta ≤ (1 / 3 - lam) / L`
(without assuming conditional unbiasedness of `gStoc` for `gradLocal`). -/
theorem grawa_nonconvex_avg_grad_sq_bound_of_inner_nonpos {N : ℕ} (hN : 0 < N)
    {L eta lam sigma zeta rho FStar : ℝ}
    {F : E → ℝ} {gradF : E → E} {x₀ : E}
    {x : ℕ → ι → Ω → E} {xc : ℕ → Ω → E} {gStoc : ℕ → ι → Ω → E}
    (hF : TauCeti.HasLipschitzGrad L F gradF) (hL : 0 < L)
    (heta_pos : 0 < eta) (hlam_nonneg : 0 ≤ lam)
    (heta_le : eta ≤ (1 / 3 - lam) / L)
    (hstep : ∀ m, ∀ t ∈ range N, ∀ ω,
      x (t + 1) m ω = x t m ω - eta • gStoc t m ω - (eta * lam) • (x t m ω - xc t ω))
    (hx₀ : ∀ m, ∫ ω, F (x 0 m ω) ∂ℙ ≤ F x₀)
    (hmin : ∀ y, FStar ≤ F y)
    (hint_F : ∀ m, ∀ t ∈ range (N + 1), Integrable (fun ω ↦ F (x t m ω)) ℙ)
    (hint_grad : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ‖gradF (x t m ω)‖ ^ 2) ℙ)
    (hint_stoc : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ‖gStoc t m ω‖ ^ 2) ℙ)
    (hint_var : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ‖gradF (x t m ω) - gStoc t m ω‖ ^ 2) ℙ)
    (hint_cons : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ‖x t m ω - xc t ω‖ ^ 2) ℙ)
    (hint_ig : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ⟪gradF (x t m ω), gStoc t m ω⟫) ℙ)
    (hint_ic : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ⟪gradF (x t m ω), x t m ω - xc t ω⟫) ℙ)
    (hint_sc : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ⟪gStoc t m ω, x t m ω - xc t ω⟫) ℙ)
    (hcross_sc : ∀ m, ∀ t ∈ range N, ∫ ω, ⟪gStoc t m ω, x t m ω - xc t ω⟫ ∂ℙ ≤ 0)
    (hvar : ∀ m, ∀ t ∈ range N,
      ∫ ω, ‖gStoc t m ω - gradF (x t m ω)‖ ^ 2 ∂ℙ ≤ sigma ^ 2 + zeta ^ 2)
    (hcons : ∀ m, ∀ t ∈ range N, ∫ ω, ‖x t m ω - xc t ω‖ ^ 2 ∂ℙ ≤ rho ^ 2) :
    (1 / ((Fintype.card ι : ℝ) * (N : ℝ))) *
        ∑ m : ι, ∑ t ∈ range N, ∫ ω, ‖gradF (x t m ω)‖ ^ 2 ∂ℙ ≤
      (3 * (F x₀ - FStar)) / ((N : ℝ) * eta) +
        (3 / 2) * (sigma ^ 2 + zeta ^ 2 + lam * rho ^ 2) +
        (3 / 2) * lam ^ 2 * rho ^ 2 * L * eta := by
  have hbound : ∀ m, ∀ t ∈ range N, ∫ ω, ‖gradF (x t m ω)‖ ^ 2 ∂ℙ ≤
      (3 / eta) * (∫ ω, F (x t m ω) ∂ℙ - ∫ ω, F (x (t + 1) m ω) ∂ℙ) +
        ((3 / 2) * (sigma ^ 2 + zeta ^ 2 + lam * rho ^ 2) +
          (3 / 2) * lam ^ 2 * rho ^ 2 * L * eta) := by
    intro m t ht
    have ht_lt : t < N := mem_range.mp ht
    have h1 := nonconvex_one_step_descent_of_inner_nonpos hF hL heta_pos hlam_nonneg heta_le
      (hstep m t ht)
      (hint_F m t (mem_range.mpr (by omega)))
      (hint_F m (t + 1) (mem_range.mpr (by omega)))
      (hint_grad m t ht) (hint_stoc m t ht) (hint_var m t ht)
      (hint_cons m t ht) (hint_ig m t ht) (hint_ic m t ht)
      (hint_sc m t ht) (hcross_sc m t ht)
      (hvar m t ht) (hcons m t ht)
    have hrew : (3 / eta) * (∫ ω, F (x t m ω) ∂ℙ - ∫ ω, F (x (t + 1) m ω) ∂ℙ +
          (eta / 2) * (sigma ^ 2 + zeta ^ 2) +
          (eta * lam / 2 + eta ^ 2 * lam ^ 2 * L / 2) * rho ^ 2) =
        (3 / eta) * (∫ ω, F (x t m ω) ∂ℙ - ∫ ω, F (x (t + 1) m ω) ∂ℙ) +
          ((3 / 2) * (sigma ^ 2 + zeta ^ 2 + lam * rho ^ 2) +
            (3 / 2) * lam ^ 2 * rho ^ 2 * L * eta) := by
      field_simp [heta_pos.ne']
      ring
    linarith
  have hres := grawa_nonconvex_telescope_avg hN heta_pos hx₀ hmin
    (fun m ↦ hint_F m N (mem_range.mpr (by omega))) hbound
  linarith

/-- Repaired multi-step ergodic non-convex convergence rate for conditionally unbiased local
stochastic gradients (`0 < eta ≤ (1 / 3 - lam) / (2 * L)`): recovers the exact heterogeneity/pulling
floor `(3 / 2) * (zeta ^ 2 + lam * rho ^ 2)` of `appendix.tex:807` (with zero `sigma ^ 2` floor
term) and the repaired `N * eta` denominator. -/
theorem grawa_nonconvex_avg_grad_sq_bound_unbiased {N : ℕ} (hN : 0 < N)
    {L eta lam sigma zeta rho FStar : ℝ}
    {F : E → ℝ} {gradF : E → E} {gradLocal : ι → E → E} {x₀ : E}
    {x : ℕ → ι → Ω → E} {xc : ℕ → Ω → E} {gStoc : ℕ → ι → Ω → E}
    (hF : TauCeti.HasLipschitzGrad L F gradF) (hL : 0 < L)
    (heta_pos : 0 < eta) (hlam_nonneg : 0 ≤ lam)
    (heta_le : eta ≤ (1 / 3 - lam) / (2 * L))
    (hstep : ∀ m, ∀ t ∈ range N, ∀ ω,
      x (t + 1) m ω = x t m ω - eta • gStoc t m ω - (eta * lam) • (x t m ω - xc t ω))
    (hx₀ : ∀ m, ∫ ω, F (x 0 m ω) ∂ℙ ≤ F x₀)
    (hmin : ∀ y, FStar ≤ F y)
    (hint_F : ∀ m, ∀ t ∈ range (N + 1), Integrable (fun ω ↦ F (x t m ω)) ℙ)
    (hint_grad : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ‖gradF (x t m ω)‖ ^ 2) ℙ)
    (hint_stoc : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ‖gStoc t m ω‖ ^ 2) ℙ)
    (hint_var : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ‖gradF (x t m ω) - gStoc t m ω‖ ^ 2) ℙ)
    (hint_loc_diff : ∀ m, ∀ t ∈ range N,
      Integrable (fun ω ↦ ‖gradLocal m (x t m ω) - gradF (x t m ω)‖ ^ 2) ℙ)
    (hint_cons : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ‖x t m ω - xc t ω‖ ^ 2) ℙ)
    (hint_ig : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ⟪gradF (x t m ω), gStoc t m ω⟫) ℙ)
    (hint_ig_loc : ∀ m, ∀ t ∈ range N,
      Integrable (fun ω ↦ ⟪gradF (x t m ω), gradLocal m (x t m ω)⟫) ℙ)
    (hint_ic : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ⟪gradF (x t m ω), x t m ω - xc t ω⟫) ℙ)
    (hunbiased : ∀ m, ∀ t ∈ range N,
      ∫ ω, ⟪gradF (x t m ω), gStoc t m ω⟫ ∂ℙ =
        ∫ ω, ⟪gradF (x t m ω), gradLocal m (x t m ω)⟫ ∂ℙ)
    (hzeta : ∀ m, ∀ t ∈ range N,
      ∫ ω, ‖gradLocal m (x t m ω) - gradF (x t m ω)‖ ^ 2 ∂ℙ ≤ zeta ^ 2)
    (hvar : ∀ m, ∀ t ∈ range N,
      ∫ ω, ‖gStoc t m ω - gradF (x t m ω)‖ ^ 2 ∂ℙ ≤ sigma ^ 2 + zeta ^ 2)
    (hcons : ∀ m, ∀ t ∈ range N, ∫ ω, ‖x t m ω - xc t ω‖ ^ 2 ∂ℙ ≤ rho ^ 2) :
    (1 / ((Fintype.card ι : ℝ) * (N : ℝ))) *
        ∑ m : ι, ∑ t ∈ range N, ∫ ω, ‖gradF (x t m ω)‖ ^ 2 ∂ℙ ≤
      (3 * (F x₀ - FStar)) / ((N : ℝ) * eta) +
        (3 / 2) * (zeta ^ 2 + lam * rho ^ 2) +
        3 * (L * sigma ^ 2 + lam ^ 2 * rho ^ 2 * L) * eta := by
  have hbound : ∀ m, ∀ t ∈ range N, ∫ ω, ‖gradF (x t m ω)‖ ^ 2 ∂ℙ ≤
      (3 / eta) * (∫ ω, F (x t m ω) ∂ℙ - ∫ ω, F (x (t + 1) m ω) ∂ℙ) +
        ((3 / 2) * (zeta ^ 2 + lam * rho ^ 2) +
          3 * (L * sigma ^ 2 + lam ^ 2 * rho ^ 2 * L) * eta) := by
    intro m t ht
    have ht_lt : t < N := mem_range.mp ht
    have h1 := nonconvex_one_step_descent_unbiased hF hL heta_pos hlam_nonneg heta_le
      (hstep m t ht)
      (hint_F m t (mem_range.mpr (by omega)))
      (hint_F m (t + 1) (mem_range.mpr (by omega)))
      (hint_grad m t ht) (hint_stoc m t ht) (hint_var m t ht)
      (hint_loc_diff m t ht) (hint_cons m t ht)
      (hint_ig m t ht) (hint_ig_loc m t ht) (hint_ic m t ht)
      (hunbiased m t ht) (hzeta m t ht) (hvar m t ht) (hcons m t ht)
    have hrew : (3 / eta) * (∫ ω, F (x t m ω) ∂ℙ - ∫ ω, F (x (t + 1) m ω) ∂ℙ +
          (eta / 2) * zeta ^ 2 + L * eta ^ 2 * sigma ^ 2 +
          (eta * lam / 2 + eta ^ 2 * lam ^ 2 * L) * rho ^ 2) =
        (3 / eta) * (∫ ω, F (x t m ω) ∂ℙ - ∫ ω, F (x (t + 1) m ω) ∂ℙ) +
          ((3 / 2) * (zeta ^ 2 + lam * rho ^ 2) +
            3 * (L * sigma ^ 2 + lam ^ 2 * rho ^ 2 * L) * eta) := by
      field_simp [heta_pos.ne']
      ring
    linarith
  have hres := grawa_nonconvex_telescope_avg hN heta_pos hx₀ hmin
    (fun m ↦ hint_F m N (mem_range.mpr (by omega))) hbound
  linarith

/-- Sharp conditionally unbiased multi-step ergodic non-convex rate (`appendix.tex:807` with
repaired `N * eta` denominator) under `∫ ω, ⟪gStoc t m ω, x t m ω - xc t ω⟫ ∂ℙ ≤ 0` and step size
`0 < eta ≤ (1 / 3 - lam) / L`, matching `(3 / 2) * (zeta ^ 2 + lam * rho ^ 2) +
(3 / 2) * (2 * L * zeta ^ 2 + L * sigma ^ 2 + lam ^ 2 * rho ^ 2 * L) * eta` term-for-term. -/
theorem grawa_nonconvex_avg_grad_sq_bound_unbiased_of_inner_nonpos {N : ℕ} (hN : 0 < N)
    {L eta lam sigma zeta rho FStar : ℝ}
    {F : E → ℝ} {gradF : E → E} {gradLocal : ι → E → E} {x₀ : E}
    {x : ℕ → ι → Ω → E} {xc : ℕ → Ω → E} {gStoc : ℕ → ι → Ω → E}
    (hF : TauCeti.HasLipschitzGrad L F gradF) (hL : 0 < L)
    (heta_pos : 0 < eta) (hlam_nonneg : 0 ≤ lam)
    (heta_le : eta ≤ (1 / 3 - lam) / L)
    (hstep : ∀ m, ∀ t ∈ range N, ∀ ω,
      x (t + 1) m ω = x t m ω - eta • gStoc t m ω - (eta * lam) • (x t m ω - xc t ω))
    (hx₀ : ∀ m, ∫ ω, F (x 0 m ω) ∂ℙ ≤ F x₀)
    (hmin : ∀ y, FStar ≤ F y)
    (hint_F : ∀ m, ∀ t ∈ range (N + 1), Integrable (fun ω ↦ F (x t m ω)) ℙ)
    (hint_grad : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ‖gradF (x t m ω)‖ ^ 2) ℙ)
    (hint_stoc : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ‖gStoc t m ω‖ ^ 2) ℙ)
    (hint_var : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ‖gradF (x t m ω) - gStoc t m ω‖ ^ 2) ℙ)
    (hint_loc_diff : ∀ m, ∀ t ∈ range N,
      Integrable (fun ω ↦ ‖gradLocal m (x t m ω) - gradF (x t m ω)‖ ^ 2) ℙ)
    (hint_cons : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ‖x t m ω - xc t ω‖ ^ 2) ℙ)
    (hint_ig : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ⟪gradF (x t m ω), gStoc t m ω⟫) ℙ)
    (hint_ig_loc : ∀ m, ∀ t ∈ range N,
      Integrable (fun ω ↦ ⟪gradF (x t m ω), gradLocal m (x t m ω)⟫) ℙ)
    (hint_ic : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ⟪gradF (x t m ω), x t m ω - xc t ω⟫) ℙ)
    (hint_sc : ∀ m, ∀ t ∈ range N, Integrable (fun ω ↦ ⟪gStoc t m ω, x t m ω - xc t ω⟫) ℙ)
    (hcross_sc : ∀ m, ∀ t ∈ range N, ∫ ω, ⟪gStoc t m ω, x t m ω - xc t ω⟫ ∂ℙ ≤ 0)
    (hunbiased : ∀ m, ∀ t ∈ range N,
      ∫ ω, ⟪gradF (x t m ω), gStoc t m ω⟫ ∂ℙ =
        ∫ ω, ⟪gradF (x t m ω), gradLocal m (x t m ω)⟫ ∂ℙ)
    (hzeta : ∀ m, ∀ t ∈ range N,
      ∫ ω, ‖gradLocal m (x t m ω) - gradF (x t m ω)‖ ^ 2 ∂ℙ ≤ zeta ^ 2)
    (hvar : ∀ m, ∀ t ∈ range N,
      ∫ ω, ‖gStoc t m ω - gradF (x t m ω)‖ ^ 2 ∂ℙ ≤ sigma ^ 2 + zeta ^ 2)
    (hcons : ∀ m, ∀ t ∈ range N, ∫ ω, ‖x t m ω - xc t ω‖ ^ 2 ∂ℙ ≤ rho ^ 2) :
    (1 / ((Fintype.card ι : ℝ) * (N : ℝ))) *
        ∑ m : ι, ∑ t ∈ range N, ∫ ω, ‖gradF (x t m ω)‖ ^ 2 ∂ℙ ≤
      (3 * (F x₀ - FStar)) / ((N : ℝ) * eta) +
        (3 / 2) * (zeta ^ 2 + lam * rho ^ 2) +
        (3 / 2) * (2 * L * zeta ^ 2 + L * sigma ^ 2 + lam ^ 2 * rho ^ 2 * L) * eta := by
  have hbound : ∀ m, ∀ t ∈ range N, ∫ ω, ‖gradF (x t m ω)‖ ^ 2 ∂ℙ ≤
      (3 / eta) * (∫ ω, F (x t m ω) ∂ℙ - ∫ ω, F (x (t + 1) m ω) ∂ℙ) +
        ((3 / 2) * (zeta ^ 2 + lam * rho ^ 2) +
          (3 / 2) * (L * sigma ^ 2 + lam ^ 2 * rho ^ 2 * L) * eta) := by
    intro m t ht
    have ht_lt : t < N := mem_range.mp ht
    have h1 := nonconvex_one_step_descent_unbiased_of_inner_nonpos hF hL heta_pos hlam_nonneg
      heta_le (hstep m t ht)
      (hint_F m t (mem_range.mpr (by omega)))
      (hint_F m (t + 1) (mem_range.mpr (by omega)))
      (hint_grad m t ht) (hint_stoc m t ht) (hint_var m t ht)
      (hint_loc_diff m t ht) (hint_cons m t ht)
      (hint_ig m t ht) (hint_ig_loc m t ht) (hint_ic m t ht)
      (hint_sc m t ht) (hcross_sc m t ht)
      (hunbiased m t ht) (hzeta m t ht) (hvar m t ht) (hcons m t ht)
    have hrew : (3 / eta) * (∫ ω, F (x t m ω) ∂ℙ - ∫ ω, F (x (t + 1) m ω) ∂ℙ +
          (eta / 2) * zeta ^ 2 + (L * eta ^ 2 / 2) * sigma ^ 2 +
          (eta * lam / 2 + eta ^ 2 * lam ^ 2 * L / 2) * rho ^ 2) =
        (3 / eta) * (∫ ω, F (x t m ω) ∂ℙ - ∫ ω, F (x (t + 1) m ω) ∂ℙ) +
          ((3 / 2) * (zeta ^ 2 + lam * rho ^ 2) +
            (3 / 2) * (L * sigma ^ 2 + lam ^ 2 * rho ^ 2 * L) * eta) := by
      field_simp [heta_pos.ne']
      ring
    linarith
  have hres := grawa_nonconvex_telescope_avg hN heta_pos hx₀ hmin
    (fun m ↦ hint_F m N (mem_range.mpr (by omega))) hbound
  have hextra : 0 ≤ (3 / 2 : ℝ) * (2 * L * zeta ^ 2) * eta := by positivity
  linarith

end MultiStepConvergence

/-! ### Relating GRAWA and MGRAWA Weights to Consensus Deviation (Appendix E.4) -/

section ConsensusFromWeights

variable {ι Ω E : Type*} [Fintype ι] [Nonempty ι]
variable [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma integrable_sum {κ : Type*} (s : Finset κ) {f : κ → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) ℙ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) ℙ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact sum_insert ha
    rw [hfun]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integral_sum {κ : Type*} (s : Finset κ) {f : κ → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) ℙ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂ℙ = ∑ i ∈ s, ∫ ω, f i ω ∂ℙ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact sum_insert ha
    rw [hfun, integral_add (hf a (mem_insert_self a s))
      (integrable_sum s fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (mem_insert_of_mem hi)), sum_insert ha]

/-- Parameterized consensus-deviation second-moment bound: when all pairwise worker inner products
satisfy `∫ ω, ⟪x ω i, x ω j⟫ ∂ℙ ≤ y ^ 2` (`y ≠ 0`), worker `m` satisfies the lower inner-product
bound `c ≤ ∫ ω, ⟪x ω m, x ω i⟫ ∂ℙ` (for any `c : ℝ`, genuinely non-collapsing whenever `c < y ^ 2`),
simplex weights `beta ω i ≥ 0` (`∑ i, beta ω i = 1`) satisfy
`∫ ω, beta ω i * beta ω j ∂ℙ ≤ (rho ^ 2 + y ^ 2) / (y ^ 2 * M ^ 2)`, and weight products decouple
from iterate inner products in expectation,
`∫ ω, ‖x ω m - ∑ i, beta ω i • x ω i‖ ^ 2 ∂ℙ ≤ rho ^ 2 + 2 * (y ^ 2 - c)`. -/
theorem grawa_consensus_sq_bound_of_inner_lower {y rho c : ℝ} (hy : y ≠ 0)
    {x : Ω → ι → E} {beta : Ω → ι → ℝ} (m : ι)
    (hbeta_nonneg : ∀ ω i, 0 ≤ beta ω i)
    (hbeta_sum : ∀ ω, ∑ i, beta ω i = 1)
    (hint_beta : ∀ i, Integrable (fun ω ↦ beta ω i) ℙ)
    (hint_norm : Integrable (fun ω ↦ ‖x ω m‖ ^ 2) ℙ)
    (hint_cross : ∀ i, Integrable (fun ω ↦ beta ω i * ⟪x ω m, x ω i⟫) ℙ)
    (hint_quad : ∀ i j, Integrable (fun ω ↦ (beta ω i * beta ω j) * ⟪x ω i, x ω j⟫) ℙ)
    (hindep_cross : ∀ i,
      ∫ ω, beta ω i * ⟪x ω m, x ω i⟫ ∂ℙ =
        (∫ ω, beta ω i ∂ℙ) * (∫ ω, ⟪x ω m, x ω i⟫ ∂ℙ))
    (hindep_quad : ∀ i j,
      ∫ ω, (beta ω i * beta ω j) * ⟪x ω i, x ω j⟫ ∂ℙ =
        (∫ ω, beta ω i * beta ω j ∂ℙ) * (∫ ω, ⟪x ω i, x ω j⟫ ∂ℙ))
    (hinner_upper : ∀ i j, ∫ ω, ⟪x ω i, x ω j⟫ ∂ℙ ≤ y ^ 2)
    (hinner_lower : ∀ i, c ≤ ∫ ω, ⟪x ω m, x ω i⟫ ∂ℙ)
    (hbeta_sq : ∀ i j,
      ∫ ω, beta ω i * beta ω j ∂ℙ ≤ (rho ^ 2 + y ^ 2) / (y ^ 2 * (Fintype.card ι : ℝ) ^ 2)) :
    ∫ ω, ‖x ω m - ∑ i, beta ω i • x ω i‖ ^ 2 ∂ℙ ≤ rho ^ 2 + 2 * (y ^ 2 - c) := by
  have hexp_pt : (fun ω ↦ ‖x ω m - ∑ i, beta ω i • x ω i‖ ^ 2) =
      fun ω ↦ (‖x ω m‖ ^ 2 - 2 * ∑ i, beta ω i * ⟪x ω m, x ω i⟫) +
        ∑ i, ∑ j, (beta ω i * beta ω j) * ⟪x ω i, x ω j⟫ := by
    ext ω
    rw [norm_sub_sq_real, inner_sum, ← real_inner_self_eq_norm_sq (∑ i, beta ω i • x ω i),
      sum_inner]
    have h1 : ∑ i, ⟪x ω m, beta ω i • x ω i⟫ = ∑ i, beta ω i * ⟪x ω m, x ω i⟫ :=
      sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
    have h2 : ∑ i, ⟪beta ω i • x ω i, ∑ j, beta ω j • x ω j⟫ =
        ∑ i, ∑ j, (beta ω i * beta ω j) * ⟪x ω i, x ω j⟫ := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, inner_sum, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, mul_assoc]
    rw [h1, h2]
  have hint_sum1 : Integrable (fun ω ↦ ∑ i, beta ω i * ⟪x ω m, x ω i⟫) ℙ :=
    integrable_sum univ fun i _ ↦ hint_cross i
  have hint_sub1 : Integrable (fun ω ↦ ‖x ω m‖ ^ 2 - 2 * ∑ i, beta ω i * ⟪x ω m, x ω i⟫) ℙ :=
    hint_norm.sub (hint_sum1.const_mul 2)
  have hint_sum2 : Integrable (fun ω ↦ ∑ i, ∑ j, (beta ω i * beta ω j) * ⟪x ω i, x ω j⟫) ℙ :=
    integrable_sum univ fun i _ ↦ integrable_sum univ fun j _ ↦ hint_quad i j
  have hexp_int : ∫ ω, ‖x ω m - ∑ i, beta ω i • x ω i‖ ^ 2 ∂ℙ =
      ∫ ω, ‖x ω m‖ ^ 2 ∂ℙ - 2 * ∑ i, ∫ ω, beta ω i * ⟪x ω m, x ω i⟫ ∂ℙ +
        ∑ i, ∑ j, ∫ ω, (beta ω i * beta ω j) * ⟪x ω i, x ω j⟫ ∂ℙ := by
    rw [hexp_pt, integral_add hint_sub1 hint_sum2,
      integral_sub hint_norm (hint_sum1.const_mul 2), integral_const_mul,
      integral_sum univ fun i _ ↦ hint_cross i,
      integral_sum univ fun i _ ↦ integrable_sum univ fun j _ ↦ hint_quad i j]
    congr 2
    funext i
    exact integral_sum univ fun j _ ↦ hint_quad i j
  have hm_sq : ∫ ω, ‖x ω m‖ ^ 2 ∂ℙ ≤ y ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using hinner_upper m m
  have hsum_ebeta : ∑ i, ∫ ω, beta ω i ∂ℙ = 1 := by
    rw [← integral_sum univ fun i _ ↦ hint_beta i]
    simp_rw [hbeta_sum]
    simp
  have hcross_bound : c ≤ ∑ i, ∫ ω, beta ω i * ⟪x ω m, x ω i⟫ ∂ℙ := by
    calc c
        = ∑ i, (∫ ω, beta ω i ∂ℙ) * c := by rw [← sum_mul, hsum_ebeta, one_mul]
      _ ≤ ∑ i, (∫ ω, beta ω i ∂ℙ) * (∫ ω, ⟪x ω m, x ω i⟫ ∂ℙ) :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hinner_lower i)
            (integral_nonneg fun ω ↦ hbeta_nonneg ω i)
      _ = ∑ i, ∫ ω, beta ω i * ⟪x ω m, x ω i⟫ ∂ℙ :=
          sum_congr rfl fun i _ ↦ (hindep_cross i).symm
  have hM_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hy2_pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hquad_bound : ∑ i, ∑ j, ∫ ω, (beta ω i * beta ω j) * ⟪x ω i, x ω j⟫ ∂ℙ ≤
      rho ^ 2 + y ^ 2 := by
    calc ∑ i, ∑ j, ∫ ω, (beta ω i * beta ω j) * ⟪x ω i, x ω j⟫ ∂ℙ
        = ∑ i, ∑ j, (∫ ω, beta ω i * beta ω j ∂ℙ) * (∫ ω, ⟪x ω i, x ω j⟫ ∂ℙ) :=
          sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ hindep_quad i j
      _ ≤ ∑ i, ∑ j, (∫ ω, beta ω i * beta ω j ∂ℙ) * y ^ 2 :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hinner_upper i j)
              (integral_nonneg fun ω ↦ mul_nonneg (hbeta_nonneg ω i) (hbeta_nonneg ω j))
      _ ≤ ∑ _i : ι, ∑ _j : ι,
            ((rho ^ 2 + y ^ 2) / (y ^ 2 * (Fintype.card ι : ℝ) ^ 2)) * y ^ 2 :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hbeta_sq i j) hy2_pos.le
      _ = rho ^ 2 + y ^ 2 := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
          field_simp [hy2_pos.ne', hM_pos.ne']
  linarith

/-- Sharp repaired consensus-deviation second-moment bound under the exact Appendix E.4 hypotheses
(`appendix.tex:821-827`, without requiring any extra lower inner-product assumption): since
`∀ i, ∫ ω, ‖x ω i‖ ^ 2 ∂ℙ ≤ y ^ 2` automatically implies `-y ^ 2 ≤ ∫ ω, ⟪x ω m, x ω i⟫ ∂ℙ` via
`0 ≤ ‖x ω m + x ω i‖ ^ 2`, we obtain
`∫ ω, ‖x ω m - ∑ i, beta ω i • x ω i‖ ^ 2 ∂ℙ ≤ rho ^ 2 + 4 * y ^ 2`. -/
theorem grawa_consensus_sq_bound_repaired {y rho : ℝ} (hy : y ≠ 0)
    {x : Ω → ι → E} {beta : Ω → ι → ℝ} (m : ι)
    (hbeta_nonneg : ∀ ω i, 0 ≤ beta ω i)
    (hbeta_sum : ∀ ω, ∑ i, beta ω i = 1)
    (hint_beta : ∀ i, Integrable (fun ω ↦ beta ω i) ℙ)
    (hint_norm : ∀ i, Integrable (fun ω ↦ ‖x ω i‖ ^ 2) ℙ)
    (hint_inner : ∀ i, Integrable (fun ω ↦ ⟪x ω m, x ω i⟫) ℙ)
    (hint_cross : ∀ i, Integrable (fun ω ↦ beta ω i * ⟪x ω m, x ω i⟫) ℙ)
    (hint_quad : ∀ i j, Integrable (fun ω ↦ (beta ω i * beta ω j) * ⟪x ω i, x ω j⟫) ℙ)
    (hindep_cross : ∀ i,
      ∫ ω, beta ω i * ⟪x ω m, x ω i⟫ ∂ℙ =
        (∫ ω, beta ω i ∂ℙ) * (∫ ω, ⟪x ω m, x ω i⟫ ∂ℙ))
    (hindep_quad : ∀ i j,
      ∫ ω, (beta ω i * beta ω j) * ⟪x ω i, x ω j⟫ ∂ℙ =
        (∫ ω, beta ω i * beta ω j ∂ℙ) * (∫ ω, ⟪x ω i, x ω j⟫ ∂ℙ))
    (hinner_upper : ∀ i j, ∫ ω, ⟪x ω i, x ω j⟫ ∂ℙ ≤ y ^ 2)
    (hbeta_sq : ∀ i j,
      ∫ ω, beta ω i * beta ω j ∂ℙ ≤ (rho ^ 2 + y ^ 2) / (y ^ 2 * (Fintype.card ι : ℝ) ^ 2)) :
    ∫ ω, ‖x ω m - ∑ i, beta ω i • x ω i‖ ^ 2 ∂ℙ ≤ rho ^ 2 + 4 * y ^ 2 := by
  have hinner_lower : ∀ i, -y ^ 2 ≤ ∫ ω, ⟪x ω m, x ω i⟫ ∂ℙ := by
    intro i
    have hpt : ∀ ω, -(1 / 2 : ℝ) * (‖x ω m‖ ^ 2 + ‖x ω i‖ ^ 2) ≤ ⟪x ω m, x ω i⟫ := by
      intro ω
      have hsq := norm_add_sq_real (x ω m) (x ω i)
      have h0 : 0 ≤ ‖x ω m + x ω i‖ ^ 2 := sq_nonneg _
      linarith
    have hint_lhs : Integrable (fun ω ↦ -(1 / 2 : ℝ) * (‖x ω m‖ ^ 2 + ‖x ω i‖ ^ 2)) ℙ :=
      ((hint_norm m).add (hint_norm i)).const_mul (-(1 / 2 : ℝ))
    have hmono := integral_mono hint_lhs (hint_inner i) hpt
    rw [integral_const_mul, integral_add (hint_norm m) (hint_norm i)] at hmono
    have hm : ∫ ω, ‖x ω m‖ ^ 2 ∂ℙ ≤ y ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using hinner_upper m m
    have hi : ∫ ω, ‖x ω i‖ ^ 2 ∂ℙ ≤ y ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using hinner_upper i i
    linarith
  have h := grawa_consensus_sq_bound_of_inner_lower hy m hbeta_nonneg hbeta_sum hint_beta
    (hint_norm m) hint_cross hint_quad hindep_cross hindep_quad hinner_upper hinner_lower hbeta_sq
  linarith

/-- Specialization of `grawa_consensus_sq_bound_of_inner_lower` to `grawaCenter g (x ω)` when all
workers have nonzero gradients `g (x ω i) ≠ 0`. -/
theorem grawaCenter_consensus_sq_bound_of_inner_lower {y rho c : ℝ} (hy : y ≠ 0)
    {g : E → E} {x : Ω → ι → E} (m : ι)
    (hg : ∀ ω i, g (x ω i) ≠ 0)
    (hint_beta : ∀ i, Integrable (fun ω ↦ grawaWeight g (x ω) i) ℙ)
    (hint_norm : Integrable (fun ω ↦ ‖x ω m‖ ^ 2) ℙ)
    (hint_cross : ∀ i, Integrable (fun ω ↦ grawaWeight g (x ω) i * ⟪x ω m, x ω i⟫) ℙ)
    (hint_quad : ∀ i j,
      Integrable (fun ω ↦ (grawaWeight g (x ω) i * grawaWeight g (x ω) j) * ⟪x ω i, x ω j⟫) ℙ)
    (hindep_cross : ∀ i,
      ∫ ω, grawaWeight g (x ω) i * ⟪x ω m, x ω i⟫ ∂ℙ =
        (∫ ω, grawaWeight g (x ω) i ∂ℙ) * (∫ ω, ⟪x ω m, x ω i⟫ ∂ℙ))
    (hindep_quad : ∀ i j,
      ∫ ω, (grawaWeight g (x ω) i * grawaWeight g (x ω) j) * ⟪x ω i, x ω j⟫ ∂ℙ =
        (∫ ω, grawaWeight g (x ω) i * grawaWeight g (x ω) j ∂ℙ) * (∫ ω, ⟪x ω i, x ω j⟫ ∂ℙ))
    (hinner_upper : ∀ i j, ∫ ω, ⟪x ω i, x ω j⟫ ∂ℙ ≤ y ^ 2)
    (hinner_lower : ∀ i, c ≤ ∫ ω, ⟪x ω m, x ω i⟫ ∂ℙ)
    (hbeta_sq : ∀ i j,
      ∫ ω, grawaWeight g (x ω) i * grawaWeight g (x ω) j ∂ℙ ≤
        (rho ^ 2 + y ^ 2) / (y ^ 2 * (Fintype.card ι : ℝ) ^ 2)) :
    ∫ ω, ‖x ω m - grawaCenter g (x ω)‖ ^ 2 ∂ℙ ≤ rho ^ 2 + 2 * (y ^ 2 - c) := by
  simpa only [grawaCenter_def] using
    grawa_consensus_sq_bound_of_inner_lower hy m
      (fun ω i ↦ (grawaWeight_pos (hg ω) i).le)
      (fun ω ↦ sum_grawaWeight_eq_one (hg ω))
      hint_beta hint_norm hint_cross hint_quad hindep_cross hindep_quad
      hinner_upper hinner_lower hbeta_sq

/-- Specialization of `grawa_consensus_sq_bound_repaired` to `grawaCenter g (x ω)` when all
workers have nonzero gradients `g (x ω i) ≠ 0`. -/
theorem grawaCenter_consensus_sq_bound_repaired {y rho : ℝ} (hy : y ≠ 0)
    {g : E → E} {x : Ω → ι → E} (m : ι)
    (hg : ∀ ω i, g (x ω i) ≠ 0)
    (hint_beta : ∀ i, Integrable (fun ω ↦ grawaWeight g (x ω) i) ℙ)
    (hint_norm : ∀ i, Integrable (fun ω ↦ ‖x ω i‖ ^ 2) ℙ)
    (hint_inner : ∀ i, Integrable (fun ω ↦ ⟪x ω m, x ω i⟫) ℙ)
    (hint_cross : ∀ i, Integrable (fun ω ↦ grawaWeight g (x ω) i * ⟪x ω m, x ω i⟫) ℙ)
    (hint_quad : ∀ i j,
      Integrable (fun ω ↦ (grawaWeight g (x ω) i * grawaWeight g (x ω) j) * ⟪x ω i, x ω j⟫) ℙ)
    (hindep_cross : ∀ i,
      ∫ ω, grawaWeight g (x ω) i * ⟪x ω m, x ω i⟫ ∂ℙ =
        (∫ ω, grawaWeight g (x ω) i ∂ℙ) * (∫ ω, ⟪x ω m, x ω i⟫ ∂ℙ))
    (hindep_quad : ∀ i j,
      ∫ ω, (grawaWeight g (x ω) i * grawaWeight g (x ω) j) * ⟪x ω i, x ω j⟫ ∂ℙ =
        (∫ ω, grawaWeight g (x ω) i * grawaWeight g (x ω) j ∂ℙ) * (∫ ω, ⟪x ω i, x ω j⟫ ∂ℙ))
    (hinner_upper : ∀ i j, ∫ ω, ⟪x ω i, x ω j⟫ ∂ℙ ≤ y ^ 2)
    (hbeta_sq : ∀ i j,
      ∫ ω, grawaWeight g (x ω) i * grawaWeight g (x ω) j ∂ℙ ≤
        (rho ^ 2 + y ^ 2) / (y ^ 2 * (Fintype.card ι : ℝ) ^ 2)) :
    ∫ ω, ‖x ω m - grawaCenter g (x ω)‖ ^ 2 ∂ℙ ≤ rho ^ 2 + 4 * y ^ 2 := by
  simpa only [grawaCenter_def] using
    grawa_consensus_sq_bound_repaired hy m
      (fun ω i ↦ (grawaWeight_pos (hg ω) i).le)
      (fun ω ↦ sum_grawaWeight_eq_one (hg ω))
      hint_beta hint_norm hint_inner hint_cross hint_quad hindep_cross hindep_quad
      hinner_upper hbeta_sq

/-- Non-collapsing witness for `grawaCenter_consensus_sq_bound_of_inner_lower`: for two distinct
workers `x _ = ![(1 : ℝ), 1 / 2]` (`x () 0 ≠ x () 1`) under `g = id`, `y = 1`, `c = 1 / 2 < y ^ 2`,
and `rho = 1`, all assumptions hold with strictly positive consensus deviation
`0 < ∫ ω, ‖x ω 0 - grawaCenter id (x ω)‖ ^ 2 ∂P = 1 / 9 ≤ 2 = rho ^ 2 + 2 * (y ^ 2 - c)`. -/
theorem exists_nontrivial_consensus_sq_bound_witness :
    let P : Measure Unit := Measure.dirac ()
    let x : Unit → Fin 2 → ℝ := fun _ ↦ ![(1 : ℝ), (1 / 2 : ℝ)]
    let y : ℝ := 1
    let c : ℝ := 1 / 2
    let rho : ℝ := 1
    x () 0 ≠ x () 1 ∧
      c < y ^ 2 ∧
      (∀ i j, ∫ ω, ⟪x ω i, x ω j⟫ ∂P ≤ y ^ 2) ∧
      (∀ i, c ≤ ∫ ω, ⟪x ω 0, x ω i⟫ ∂P) ∧
      (∀ i j, ∫ ω, grawaWeight id (x ω) i * grawaWeight id (x ω) j ∂P ≤
        (rho ^ 2 + y ^ 2) / (y ^ 2 * (Fintype.card (Fin 2) : ℝ) ^ 2)) ∧
      0 < ∫ ω, ‖x ω 0 - grawaCenter id (x ω)‖ ^ 2 ∂P ∧
      ∫ ω, ‖x ω 0 - grawaCenter id (x ω)‖ ^ 2 ∂P ≤ rho ^ 2 + 2 * (y ^ 2 - c) := by
  intro P x y c rho
  have htheta : grawaTheta id (x ()) = 1 / 3 := by
    rw [grawaTheta_def, invNormTheta_def, Fin.prod_univ_two, Fin.sum_univ_two]
    simp [x]
    norm_num
  have hw0 : grawaWeight id (x ()) 0 = 1 / 3 := by
    rw [grawaWeight_def, invNormWeight_def, ← grawaTheta_def, htheta]
    simp [x]
  have hw1 : grawaWeight id (x ()) 1 = 2 / 3 := by
    rw [grawaWeight_def, invNormWeight_def, ← grawaTheta_def, htheta]
    simp [x]
    norm_num
  have hcenter : grawaCenter id (x ()) = 2 / 3 := by
    rw [grawaCenter_def, Fin.sum_univ_two, hw0, hw1]
    simp [x]
    norm_num
  have hhalf_le : (2 : ℝ)⁻¹ ≤ 1 := by norm_num
  have hquarter_le : ((2 : ℝ) ^ 2)⁻¹ ≤ 1 := by norm_num
  refine ⟨by simp [x], by norm_num [c, y], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [integral_dirac]
    fin_cases i <;> fin_cases j <;> simp [x, y, hhalf_le, hquarter_le]
  · intro i
    rw [integral_dirac]
    fin_cases i <;> simp [x, c, hhalf_le]
  · intro i j
    rw [integral_dirac]
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    rw [hcard]
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j
    · change grawaWeight id (x ()) 0 * grawaWeight id (x ()) 0 ≤ _; rw [hw0]; norm_num [rho, y]
    · change grawaWeight id (x ()) 0 * grawaWeight id (x ()) 1 ≤ _
      rw [hw0, hw1]; norm_num [rho, y]
    · change grawaWeight id (x ()) 1 * grawaWeight id (x ()) 0 ≤ _
      rw [hw1, hw0]; norm_num [rho, y]
    · change grawaWeight id (x ()) 1 * grawaWeight id (x ()) 1 ≤ _; rw [hw1]; norm_num [rho, y]
  · rw [integral_dirac, hcenter]
    simp [x]
    norm_num
  · rw [integral_dirac, hcenter]
    simp [x, rho, y, c]
    norm_num

end ConsensusFromWeights

end Papers.arxiv_2403_04206

end
