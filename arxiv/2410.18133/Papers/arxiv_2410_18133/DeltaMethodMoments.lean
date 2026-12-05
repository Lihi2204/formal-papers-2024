module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Lanoiselée, Gianni Pagnini, Agnieszka
   Wyłomańska, "Super-resolved anomalous diffusion: deciphering the joint distribution of
   anomalous exponent and diffusion coefficient", arXiv:2410.18133 (v1),
   https://arxiv.org/abs/2410.18133, DOI: https://doi.org/10.1103/y5pn-5ynd. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18133.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delta-Method Moments, Estimator Derivatives, and Log-Normal Moments of `D̂`

Formalization of the delta-method moment formulas, explicit gradients and Hessians of the log-log
estimators `α̂`, `h`, `Ŷ`, and `D̂`, and exact log-normal mean and variance identities for `D̂`.

## Main declarations

- `taylorPolyOne` and `taylorPolyTwo`: first- and second-order multivariate Taylor polynomials
  around a mean vector `μ`.
- `integral_taylorPolyTwo`, `integral_taylorPolyTwo_trace`, `covariance_taylorPolyOne`, and
  `variance_taylorPolyOne`: exact expectation of a second-order Taylor polynomial and exact
  covariance and variance of first-order Taylor approximations in terms of the covariance matrix
  `Λ`.
- `alphaWeight` and `alphaHat_eq_sum_alphaWeight`: exact linear representation of `α̂` in `ln M(τ)`.
- `meanLogTamsdGrad`, `meanLogTamsdHess`, `alphaHatGrad`, `alphaHatHess`, `yHatGrad`, `yHatHess`,
  `dHatGrad`, and `dHatHess`: explicit first- and second-order partial derivatives of `h`, `α̂`,
  `Ŷ`, and `D̂`, together with Fréchet differentiability theorems (`hasFDerivAt_*`).
- `covariance_alphaHat_yHat_grad`: exact covariance decomposition between `α̂` and `Ŷ`.
- `mean_dHat_logNormal` and `variance_dHat_logNormal`: exact log-normal expectation and variance of
  `D̂ = (1 / 2) exp(Ŷ)` when `Ŷ` is Gaussian.

## Source correspondence

- `taylorPolyTwo`, `integral_taylorPolyTwo`, `integral_taylorPolyTwo_trace`:
  `eq:Taylor_Expansion_function_of_TAMSD` and `eq:expectation_fun_quad_form` (Annex Sec. II.A,
  lines 553–577 of `main_arXiv_Final_2col.tex`).
- `taylorPolyOne`, `covariance_taylorPolyOne`, `variance_taylorPolyOne`:
  `eq:covar_estimator_general` and `eq:var_estimator_general` (Annex Sec. II.B, lines 583–615).
- `alphaWeight`, `alphaHat_eq_sum_alphaWeight`, `hasFDerivAt_*`, `covariance_alphaHat_yHat_grad`:
  `eq:expectation_alpha_Y` and `eq:variances_covariance_alpha_Y` (Annex Sec. III, lines 625–683).
- `mean_dHat_logNormal`, `variance_dHat_logNormal`, `hasFDerivAt_dHat`:
  Annex Sec. IV (lines 730–755).
-/

namespace Papers.arxiv_2410_18133

open scoped Matrix

public section

/-! ### Multivariate Taylor polynomials and delta-method moments -/

/-- First-order multivariate Taylor polynomial `f(μ) + ∑_i (x_i - μ_i) ∂_i f(μ)`. -/
noncomputable def taylorPolyOne {ι : Type*} [Fintype ι]
    (f0 : ℝ) (grad μ x : ι → ℝ) : ℝ :=
  f0 + ∑ i, (x i - μ i) * grad i

/-- Unfolding lemma for `taylorPolyOne`. -/
theorem taylorPolyOne_def {ι : Type*} [Fintype ι]
    (f0 : ℝ) (grad μ x : ι → ℝ) :
    taylorPolyOne f0 grad μ x = f0 + ∑ i, (x i - μ i) * grad i := by
  unfold taylorPolyOne; rfl

/-- Evaluating `taylorPolyOne` at the expansion center `μ` returns `f0`. -/
@[simp]
theorem taylorPolyOne_self {ι : Type*} [Fintype ι]
    (f0 : ℝ) (grad μ : ι → ℝ) :
    taylorPolyOne f0 grad μ μ = f0 := by
  simp [taylorPolyOne_def]

/-- Second-order multivariate Taylor polynomial
`f(μ) + ∑_i (x_i - μ_i) ∂_i f(μ) + (1 / 2) ∑_{i,j} (x_i - μ_i) ∂_{ij} f(μ) (x_j - μ_j)`. -/
noncomputable def taylorPolyTwo {ι : Type*} [Fintype ι]
    (f0 : ℝ) (grad μ : ι → ℝ) (hess : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  f0 + ∑ i, (x i - μ i) * grad i +
    (1 / 2 : ℝ) * ∑ i, ∑ j, (x i - μ i) * hess i j * (x j - μ j)

/-- Unfolding lemma for `taylorPolyTwo`. -/
theorem taylorPolyTwo_def {ι : Type*} [Fintype ι]
    (f0 : ℝ) (grad μ : ι → ℝ) (hess : Matrix ι ι ℝ) (x : ι → ℝ) :
    taylorPolyTwo f0 grad μ hess x =
      f0 + ∑ i, (x i - μ i) * grad i +
        (1 / 2 : ℝ) * ∑ i, ∑ j, (x i - μ i) * hess i j * (x j - μ j) := by
  unfold taylorPolyTwo; rfl

/-- Evaluating `taylorPolyTwo` at the expansion center `μ` returns `f0`. -/
@[simp]
theorem taylorPolyTwo_self {ι : Type*} [Fintype ι]
    (f0 : ℝ) (grad μ : ι → ℝ) (hess : Matrix ι ι ℝ) :
    taylorPolyTwo f0 grad μ hess μ = f0 := by
  simp [taylorPolyTwo_def]

/-- Matrix trace identity `Tr(Λᵀ H) = ∑_{i,j} H_{ij} Λ_{ij}`. -/
theorem trace_transpose_mul_eq_sum {ι : Type*} [Fintype ι] (Λ hess : Matrix ι ι ℝ) :
    Matrix.trace (Λᵀ * hess) = ∑ i, ∑ j, hess i j * Λ i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem integrable_finset_sum_fun {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) P) :
    MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hrew : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_fun {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha]
    have ha_int : MeasureTheory.Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs_int : MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [MeasureTheory.integral_add ha_int hs_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem memLp_finset_sum_fun {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.MemLp (f i) 2 P) :
    MeasureTheory.MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hrew : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Exact expectation of the second-order Taylor polynomial of a random vector `M` with mean `μ`
and covariance matrix `Λ`: `𝔼[T₂(M)] = f(μ) + (1 / 2) ∑_{i,j} H_{ij} Λ_{ij}`. -/
theorem integral_taylorPolyTwo {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] [Fintype ι]
    (f0 : ℝ) (grad μ : ι → ℝ) (hess : Matrix ι ι ℝ) (Λ : Matrix ι ι ℝ) (M : Ω → ι → ℝ)
    (hM : ∀ i, MeasureTheory.MemLp (fun ω ↦ M ω i) 2 P)
    (hμ : ∀ i, μ i = ∫ ω, M ω i ∂P)
    (hΛ : ∀ i j, Λ i j = ProbabilityTheory.covariance (fun ω ↦ M ω i) (fun ω ↦ M ω j) P) :
    ∫ ω, taylorPolyTwo f0 grad μ hess (M ω) ∂P =
      f0 + (1 / 2 : ℝ) * ∑ i, ∑ j, hess i j * Λ i j := by
  have hM_int : ∀ i, MeasureTheory.Integrable (fun ω ↦ M ω i) P :=
    fun i ↦ (hM i).integrable one_le_two
  have hcent_lp : ∀ i, MeasureTheory.MemLp (fun ω ↦ M ω i - μ i) 2 P :=
    fun i ↦ (hM i).sub (MeasureTheory.memLp_const (μ i))
  have hcent_int : ∀ i, MeasureTheory.Integrable (fun ω ↦ M ω i - μ i) P :=
    fun i ↦ (hcent_lp i).integrable one_le_two
  have hcent_mean : ∀ i, ∫ ω, (M ω i - μ i) ∂P = 0 := by
    intro i
    rw [MeasureTheory.integral_sub (hM_int i) (MeasureTheory.integrable_const (μ i)),
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul, ← hμ i, sub_self]
  have hprod_int : ∀ i j, MeasureTheory.Integrable (fun ω ↦ (M ω i - μ i) * (M ω j - μ j)) P :=
    fun i j ↦ (hcent_lp i).integrable_mul (hcent_lp j)
  have hprod_mean : ∀ i j, ∫ ω, (M ω i - μ i) * (M ω j - μ j) ∂P = Λ i j := by
    intro i j
    have hcov :
        ProbabilityTheory.covariance (fun ω ↦ M ω i) (fun ω ↦ M ω j) P =
          ProbabilityTheory.covariance (fun ω ↦ M ω i - μ i) (fun ω ↦ M ω j - μ j) P := by
      rw [← ProbabilityTheory.covariance_sub_const_left (hM_int i) (μ i),
        ← ProbabilityTheory.covariance_sub_const_right (hM_int j) (μ j)]
    rw [hΛ i j, hcov, ProbabilityTheory.covariance_eq_sub (hcent_lp i) (hcent_lp j)]
    simp [hcent_mean]
  have hterm_int : ∀ i j,
      MeasureTheory.Integrable (fun ω ↦ (M ω i - μ i) * hess i j * (M ω j - μ j)) P := by
    intro i j
    have hrew : (fun ω ↦ (M ω i - μ i) * hess i j * (M ω j - μ j)) =
        fun ω ↦ hess i j * ((M ω i - μ i) * (M ω j - μ j)) := by
      ext ω; ring
    rw [hrew]
    exact (hprod_int i j).const_mul (hess i j)
  have hlin_int : MeasureTheory.Integrable (fun ω ↦ ∑ i, (M ω i - μ i) * grad i) P :=
    integrable_finset_sum_fun Finset.univ fun i _ ↦ (hcent_int i).mul_const (grad i)
  have hquad_inner_int : ∀ i,
      MeasureTheory.Integrable (fun ω ↦ ∑ j, (M ω i - μ i) * hess i j * (M ω j - μ j)) P :=
    fun i ↦ integrable_finset_sum_fun Finset.univ fun j _ ↦ hterm_int i j
  have hquad_int :
      MeasureTheory.Integrable
        (fun ω ↦ (1 / 2 : ℝ) * ∑ i, ∑ j, (M ω i - μ i) * hess i j * (M ω j - μ j)) P :=
    (integrable_finset_sum_fun Finset.univ fun i _ ↦ hquad_inner_int i).const_mul (1 / 2 : ℝ)
  have hlin_zero : ∫ ω, ∑ i, (M ω i - μ i) * grad i ∂P = 0 := by
    rw [integral_finset_sum_fun Finset.univ fun i _ ↦ (hcent_int i).mul_const (grad i)]
    simp [MeasureTheory.integral_mul_const, hcent_mean]
  have hquad_eval :
      ∫ ω, (1 / 2 : ℝ) * ∑ i, ∑ j, (M ω i - μ i) * hess i j * (M ω j - μ j) ∂P =
        (1 / 2 : ℝ) * ∑ i, ∑ j, hess i j * Λ i j := by
    rw [MeasureTheory.integral_const_mul,
      integral_finset_sum_fun Finset.univ fun i _ ↦ hquad_inner_int i]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_fun Finset.univ fun j _ ↦ hterm_int i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrew : (fun ω ↦ (M ω i - μ i) * hess i j * (M ω j - μ j)) =
        fun ω ↦ hess i j * ((M ω i - μ i) * (M ω j - μ j)) := by
      ext ω; ring
    rw [hrew, MeasureTheory.integral_const_mul, hprod_mean i j]
  calc ∫ ω, taylorPolyTwo f0 grad μ hess (M ω) ∂P
      = ∫ ω, ((f0 + ∑ i, (M ω i - μ i) * grad i) +
          (1 / 2 : ℝ) * ∑ i, ∑ j, (M ω i - μ i) * hess i j * (M ω j - μ j)) ∂P := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        exact taylorPolyTwo_def f0 grad μ hess (M ω)
    _ = (∫ ω, (f0 + ∑ i, (M ω i - μ i) * grad i) ∂P) +
          ∫ ω, (1 / 2 : ℝ) * ∑ i, ∑ j, (M ω i - μ i) * hess i j * (M ω j - μ j) ∂P :=
        MeasureTheory.integral_add ((MeasureTheory.integrable_const f0).add hlin_int) hquad_int
    _ = ((∫ _, f0 ∂P) + ∫ ω, ∑ i, (M ω i - μ i) * grad i ∂P) +
          ∫ ω, (1 / 2 : ℝ) * ∑ i, ∑ j, (M ω i - μ i) * hess i j * (M ω j - μ j) ∂P := by
        rw [MeasureTheory.integral_add (MeasureTheory.integrable_const f0) hlin_int]
    _ = f0 + (1 / 2 : ℝ) * ∑ i, ∑ j, hess i j * Λ i j := by
        rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
          hlin_zero, add_zero, hquad_eval]

/-- Trace form of `integral_taylorPolyTwo`: `𝔼[T₂(M)] = f(μ) + (1 / 2) Tr(Λᵀ H)`. -/
theorem integral_taylorPolyTwo_trace {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] [Fintype ι]
    (f0 : ℝ) (grad μ : ι → ℝ) (hess : Matrix ι ι ℝ) (Λ : Matrix ι ι ℝ) (M : Ω → ι → ℝ)
    (hM : ∀ i, MeasureTheory.MemLp (fun ω ↦ M ω i) 2 P)
    (hμ : ∀ i, μ i = ∫ ω, M ω i ∂P)
    (hΛ : ∀ i j, Λ i j = ProbabilityTheory.covariance (fun ω ↦ M ω i) (fun ω ↦ M ω j) P) :
    ∫ ω, taylorPolyTwo f0 grad μ hess (M ω) ∂P =
      f0 + (1 / 2 : ℝ) * Matrix.trace (Λᵀ * hess) := by
  rw [integral_taylorPolyTwo f0 grad μ hess Λ M hM hμ hΛ, trace_transpose_mul_eq_sum]

/-- Exact covariance of two first-order Taylor approximations around `μ`:
`cov(T₁^f(M), T₁^g(M)) = ∑_{i,j} ∂_i f(μ) Λ_{ij} ∂_j g(μ)`. -/
theorem covariance_taylorPolyOne {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] [Fintype ι]
    (f0 g0 : ℝ) (gradF gradG μ : ι → ℝ) (Λ : Matrix ι ι ℝ) (M : Ω → ι → ℝ)
    (hM : ∀ i, MeasureTheory.MemLp (fun ω ↦ M ω i) 2 P)
    (hΛ : ∀ i j, Λ i j = ProbabilityTheory.covariance (fun ω ↦ M ω i) (fun ω ↦ M ω j) P) :
    ProbabilityTheory.covariance
        (fun ω ↦ taylorPolyOne f0 gradF μ (M ω))
        (fun ω ↦ taylorPolyOne g0 gradG μ (M ω)) P =
      ∑ i, ∑ j, gradF i * Λ i j * gradG j := by
  have hM_int : ∀ i, MeasureTheory.Integrable (fun ω ↦ M ω i) P :=
    fun i ↦ (hM i).integrable one_le_two
  have htermF : ∀ i, MeasureTheory.MemLp (fun ω ↦ (M ω i - μ i) * gradF i) 2 P :=
    fun i ↦ ((hM i).sub (MeasureTheory.memLp_const (μ i))).mul_const (gradF i)
  have htermG : ∀ j, MeasureTheory.MemLp (fun ω ↦ (M ω j - μ j) * gradG j) 2 P :=
    fun j ↦ ((hM j).sub (MeasureTheory.memLp_const (μ j))).mul_const (gradG j)
  have hsumF_int : MeasureTheory.Integrable (fun ω ↦ ∑ i, (M ω i - μ i) * gradF i) P :=
    integrable_finset_sum_fun Finset.univ fun i _ ↦ (htermF i).integrable one_le_two
  have hsumG_int : MeasureTheory.Integrable (fun ω ↦ ∑ j, (M ω j - μ j) * gradG j) P :=
    integrable_finset_sum_fun Finset.univ fun j _ ↦ (htermG j).integrable one_le_two
  simp_rw [taylorPolyOne_def]
  rw [ProbabilityTheory.covariance_const_add_left hsumF_int f0,
    ProbabilityTheory.covariance_const_add_right hsumG_int g0,
    ProbabilityTheory.covariance_fun_sum_fun_sum htermF htermG]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ProbabilityTheory.covariance_mul_const_left (gradF i),
    ProbabilityTheory.covariance_mul_const_right (gradG j),
    ProbabilityTheory.covariance_sub_const_left (hM_int i) (μ i),
    ProbabilityTheory.covariance_sub_const_right (hM_int j) (μ j),
    ← hΛ i j]
  ring

/-- Exact variance of a first-order Taylor approximation around `μ`:
`Var(T₁^f(M)) = ∑_{i,j} ∂_i f(μ) Λ_{ij} ∂_j f(μ)`. -/
theorem variance_taylorPolyOne {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] [Fintype ι]
    (f0 : ℝ) (gradF μ : ι → ℝ) (Λ : Matrix ι ι ℝ) (M : Ω → ι → ℝ)
    (hM : ∀ i, MeasureTheory.MemLp (fun ω ↦ M ω i) 2 P)
    (hΛ : ∀ i j, Λ i j = ProbabilityTheory.covariance (fun ω ↦ M ω i) (fun ω ↦ M ω j) P) :
    ProbabilityTheory.variance (fun ω ↦ taylorPolyOne f0 gradF μ (M ω)) P =
      ∑ i, ∑ j, gradF i * Λ i j * gradF j := by
  have hlp : MeasureTheory.MemLp (fun ω ↦ taylorPolyOne f0 gradF μ (M ω)) 2 P := by
    simp_rw [taylorPolyOne_def]
    refine (MeasureTheory.memLp_const f0).add ?_
    exact memLp_finset_sum_fun Finset.univ fun i _ ↦
      ((hM i).sub (MeasureTheory.memLp_const (μ i))).mul_const (gradF i)
  rw [← ProbabilityTheory.covariance_self hlp.aemeasurable]
  exact covariance_taylorPolyOne f0 f0 gradF gradF μ Λ M hM hΛ

/-! ### Linear-in-log decomposition, gradients, and Hessians of `α̂`, `h`, `Ŷ`, and `D̂` -/

/-- Linear log-regression weight `w_i` in `α̂ = ∑_{i=1}^{τ_max} w_i ln M(i)`. -/
noncomputable def alphaWeight {τMax : ℕ} (i : Fin τMax) : ℝ :=
  (Real.log ((i.1 : ℝ) + 1) -
    (if i.1 = 0 then ∑ r : Fin τMax, Real.log ((r.1 : ℝ) + 1) else 0)) /
    lagLogSqSum τMax

/-- Unfolding lemma for `alphaWeight`. -/
theorem alphaWeight_def {τMax : ℕ} (i : Fin τMax) :
    alphaWeight i =
      (Real.log ((i.1 : ℝ) + 1) -
        (if i.1 = 0 then ∑ r : Fin τMax, Real.log ((r.1 : ℝ) + 1) else 0)) /
        lagLogSqSum τMax := by
  unfold alphaWeight; rfl

/-- Exact linear representation `α̂(M) = ∑_i w_i ln M(i)` whenever `0 < τMax` and `0 < M i` for all
`i`. -/
theorem alphaHat_eq_sum_alphaWeight {τMax : ℕ} (hτ : 0 < τMax) {M : Fin τMax → ℝ}
    (hpos : ∀ i : Fin τMax, 0 < M i) :
    alphaHat M = ∑ i : Fin τMax, alphaWeight i * Real.log (M i) := by
  rw [alphaHat_of_pos hτ]
  simp_rw [alphaWeight_def, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  have hlog_div : ∀ i : Fin τMax,
      Real.log (M i / M ⟨0, hτ⟩) = Real.log (M i) - Real.log (M ⟨0, hτ⟩) :=
    fun i ↦ Real.log_div (hpos i).ne' (hpos ⟨0, hτ⟩).ne'
  simp_rw [hlog_div, mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.sum_mul]
  have hzero :
      (∑ i : Fin τMax,
        (if i.1 = 0 then ∑ r : Fin τMax, Real.log ((r.1 : ℝ) + 1) else 0) * Real.log (M i)) =
      (∑ r : Fin τMax, Real.log ((r.1 : ℝ) + 1)) * Real.log (M ⟨0, hτ⟩) := by
    rw [Finset.sum_eq_single ⟨0, hτ⟩]
    · simp
    · intro i _ hi
      have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [hi0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  exact hzero.symm

/-- Gradient `∂_i h(μ) = (τ_max μ_i)⁻¹` of `h(M) = τ_max⁻¹ ∑_i ln M_i`. -/
noncomputable def meanLogTamsdGrad {τMax : ℕ} (μ : Fin τMax → ℝ) (i : Fin τMax) : ℝ :=
  ((τMax : ℝ) * μ i)⁻¹

/-- Unfolding lemma for `meanLogTamsdGrad`. -/
theorem meanLogTamsdGrad_def {τMax : ℕ} (μ : Fin τMax → ℝ) (i : Fin τMax) :
    meanLogTamsdGrad μ i = ((τMax : ℝ) * μ i)⁻¹ := by
  unfold meanLogTamsdGrad; rfl

/-- Hessian matrix `∂_{ij} h(μ) = -δ_{ij} (τ_max μ_i²)⁻¹` of `h(M)`. -/
noncomputable def meanLogTamsdHess {τMax : ℕ} (μ : Fin τMax → ℝ) (i j : Fin τMax) : ℝ :=
  if i = j then -(((τMax : ℝ) * μ i ^ 2)⁻¹) else 0

/-- Unfolding lemma for `meanLogTamsdHess`. -/
theorem meanLogTamsdHess_def {τMax : ℕ} (μ : Fin τMax → ℝ) (i j : Fin τMax) :
    meanLogTamsdHess μ i j = if i = j then -(((τMax : ℝ) * μ i ^ 2)⁻¹) else 0 := by
  unfold meanLogTamsdHess; rfl

/-- Gradient `∂_i α̂(μ) = w_i / μ_i` of the anomalous exponent estimator `α̂`. -/
noncomputable def alphaHatGrad {τMax : ℕ} (μ : Fin τMax → ℝ) (i : Fin τMax) : ℝ :=
  alphaWeight i / μ i

/-- Unfolding lemma for `alphaHatGrad`. -/
theorem alphaHatGrad_def {τMax : ℕ} (μ : Fin τMax → ℝ) (i : Fin τMax) :
    alphaHatGrad μ i = alphaWeight i / μ i := by
  unfold alphaHatGrad; rfl

/-- Hessian matrix `∂_{ij} α̂(μ) = -δ_{ij} w_i / μ_i²` of `α̂`. -/
noncomputable def alphaHatHess {τMax : ℕ} (μ : Fin τMax → ℝ) (i j : Fin τMax) : ℝ :=
  if i = j then -(alphaWeight i / μ i ^ 2) else 0

/-- Unfolding lemma for `alphaHatHess`. -/
theorem alphaHatHess_def {τMax : ℕ} (μ : Fin τMax → ℝ) (i j : Fin τMax) :
    alphaHatHess μ i j = if i = j then -(alphaWeight i / μ i ^ 2) else 0 := by
  unfold alphaHatHess; rfl

/-- Gradient `∂_i Ŷ(μ) = ∂_i h(μ) - B ∂_i α̂(μ)` of the log-intercept estimator `Ŷ`. -/
noncomputable def yHatGrad {τMax : ℕ} (dt : ℝ) (μ : Fin τMax → ℝ) (i : Fin τMax) : ℝ :=
  meanLogTamsdGrad μ i - meanLogLag τMax dt * alphaHatGrad μ i

/-- Unfolding lemma for `yHatGrad`. -/
theorem yHatGrad_def {τMax : ℕ} (dt : ℝ) (μ : Fin τMax → ℝ) (i : Fin τMax) :
    yHatGrad dt μ i = meanLogTamsdGrad μ i - meanLogLag τMax dt * alphaHatGrad μ i := by
  unfold yHatGrad; rfl

/-- Hessian matrix `∂_{ij} Ŷ(μ) = ∂_{ij} h(μ) - B ∂_{ij} α̂(μ)` of `Ŷ`. -/
noncomputable def yHatHess {τMax : ℕ} (dt : ℝ) (μ : Fin τMax → ℝ) (i j : Fin τMax) : ℝ :=
  meanLogTamsdHess μ i j - meanLogLag τMax dt * alphaHatHess μ i j

/-- Unfolding lemma for `yHatHess`. -/
theorem yHatHess_def {τMax : ℕ} (dt : ℝ) (μ : Fin τMax → ℝ) (i j : Fin τMax) :
    yHatHess dt μ i j = meanLogTamsdHess μ i j - meanLogLag τMax dt * alphaHatHess μ i j := by
  unfold yHatHess; rfl

/-- Gradient `∂_i D̂(μ) = D̂(μ) ∂_i Ŷ(μ)` of the diffusion coefficient estimator `D̂`. -/
noncomputable def dHatGrad {τMax : ℕ} (dt : ℝ) (μ : Fin τMax → ℝ) (i : Fin τMax) : ℝ :=
  dHat dt μ * yHatGrad dt μ i

/-- Unfolding lemma for `dHatGrad`. -/
theorem dHatGrad_def {τMax : ℕ} (dt : ℝ) (μ : Fin τMax → ℝ) (i : Fin τMax) :
    dHatGrad dt μ i = dHat dt μ * yHatGrad dt μ i := by
  unfold dHatGrad; rfl

/-- Hessian matrix `∂_{ij} D̂(μ) = D̂(μ) (∂_i Ŷ(μ) ∂_j Ŷ(μ) + ∂_{ij} Ŷ(μ))` of `D̂`. -/
noncomputable def dHatHess {τMax : ℕ} (dt : ℝ) (μ : Fin τMax → ℝ) (i j : Fin τMax) : ℝ :=
  dHat dt μ * (yHatGrad dt μ i * yHatGrad dt μ j + yHatHess dt μ i j)

/-- Unfolding lemma for `dHatHess`. -/
theorem dHatHess_def {τMax : ℕ} (dt : ℝ) (μ : Fin τMax → ℝ) (i j : Fin τMax) :
    dHatHess dt μ i j = dHat dt μ * (yHatGrad dt μ i * yHatGrad dt μ j + yHatHess dt μ i j) := by
  unfold dHatHess; rfl

/-- Continuous linear functional `v ↦ ∑_i grad_i v_i` on `Fin τMax → ℝ` represented by a
gradient vector `grad`. -/
noncomputable def gradLinearMap {τMax : ℕ} (grad : Fin τMax → ℝ) :
    (Fin τMax → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin τMax, grad i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin τMax ↦ ℝ) i

/-- Unfolding lemma for `gradLinearMap`. -/
theorem gradLinearMap_def {τMax : ℕ} (grad : Fin τMax → ℝ) :
    gradLinearMap grad =
      ∑ i : Fin τMax, grad i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin τMax ↦ ℝ) i := by
  unfold gradLinearMap; rfl

/-- Evaluation of `gradLinearMap` at a tangent vector `v`. -/
@[simp]
theorem gradLinearMap_apply {τMax : ℕ} (grad v : Fin τMax → ℝ) :
    gradLinearMap grad v = ∑ i : Fin τMax, grad i * v i := by
  simp [gradLinearMap_def, sum_apply, smul_eq_mul]

private theorem hasFDerivAt_log_coord {τMax : ℕ} {μ : Fin τMax → ℝ} (hμ : ∀ i, 0 < μ i)
    (i : Fin τMax) :
    HasFDerivAt (fun M : Fin τMax → ℝ ↦ Real.log (M i))
      ((μ i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin τMax ↦ ℝ) i) μ :=
  (hasFDerivAt_apply (𝕜 := ℝ) i μ).log (hμ i).ne'

/-- Fréchet derivative of `meanLogTamsd` at any strictly positive vector `μ`. -/
theorem hasFDerivAt_meanLogTamsd {τMax : ℕ} {μ : Fin τMax → ℝ} (hμ : ∀ i, 0 < μ i) :
    HasFDerivAt meanLogTamsd (gradLinearMap (meanLogTamsdGrad μ)) μ := by
  have hsum :
      HasFDerivAt (fun M : Fin τMax → ℝ ↦ ∑ i : Fin τMax, Real.log (M i))
        (∑ i : Fin τMax,
          (μ i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin τMax ↦ ℝ) i) μ := by
    convert HasFDerivAt.sum fun i _ ↦ hasFDerivAt_log_coord hμ i using 1
    ext M
    simp
  have hmul :
      HasFDerivAt meanLogTamsd
        (((τMax : ℝ))⁻¹ •
          ∑ i : Fin τMax,
            (μ i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin τMax ↦ ℝ) i) μ := by
    convert hsum.const_mul ((τMax : ℝ))⁻¹ using 1
    ext M
    exact meanLogTamsd_def M
  refine hmul.congr_fderiv ?_
  ext v
  simp only [gradLinearMap_apply, meanLogTamsdGrad_def, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_inv_rev]
  ring

/-- Fréchet derivative of `alphaHat` at any strictly positive vector `μ`. -/
theorem hasFDerivAt_alphaHat {τMax : ℕ} {μ : Fin τMax → ℝ} (hμ : ∀ i, 0 < μ i) :
    HasFDerivAt alphaHat (gradLinearMap (alphaHatGrad μ)) μ := by
  by_cases hτ : 0 < τMax
  · have hlin :
        HasFDerivAt (fun M : Fin τMax → ℝ ↦ ∑ i : Fin τMax, alphaWeight i * Real.log (M i))
          (gradLinearMap (alphaHatGrad μ)) μ := by
      have hsum :
          HasFDerivAt (fun M : Fin τMax → ℝ ↦ ∑ i : Fin τMax, alphaWeight i * Real.log (M i))
            (∑ i : Fin τMax,
              alphaWeight i •
                ((μ i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin τMax ↦ ℝ) i))
            μ := by
        convert HasFDerivAt.sum fun i _ ↦
          (hasFDerivAt_log_coord hμ i).const_mul (alphaWeight i) using 1
        ext M
        simp
      refine hsum.congr_fderiv ?_
      ext v
      simp only [gradLinearMap_apply, alphaHatGrad_def, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hev : ∀ᶠ M in nhds μ, ∀ i : Fin τMax, 0 < M i := by
      rw [Filter.eventually_all]
      intro i
      exact continuousAt_const.eventually_lt (continuous_apply i).continuousAt (hμ i)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [hev] with M hM
    exact alphaHat_eq_sum_alphaWeight hτ hM
  · have hτ0 : τMax = 0 := Nat.eq_zero_of_not_pos hτ
    subst hτ0
    have hconst : alphaHat = fun _ : Fin 0 → ℝ ↦ alphaHat (default : Fin 0 → ℝ) := by
      ext M
      congr 1
      exact Subsingleton.elim M default
    rw [hconst]
    convert hasFDerivAt_const (alphaHat (default : Fin 0 → ℝ)) μ using 2
    ext v
    simp

/-- Fréchet derivative of `yHat dt` at any strictly positive vector `μ`. -/
theorem hasFDerivAt_yHat {τMax : ℕ} (dt : ℝ) {μ : Fin τMax → ℝ} (hμ : ∀ i, 0 < μ i) :
    HasFDerivAt (yHat dt) (gradLinearMap (yHatGrad dt μ)) μ := by
  have hsub :
      HasFDerivAt (yHat dt)
        (gradLinearMap (meanLogTamsdGrad μ) -
          meanLogLag τMax dt • gradLinearMap (alphaHatGrad μ)) μ := by
    convert (hasFDerivAt_meanLogTamsd hμ).sub
      ((hasFDerivAt_alphaHat hμ).const_mul (meanLogLag τMax dt)) using 1
    ext M
    rw [yHat_def dt M, mul_comm (alphaHat M) (meanLogLag τMax dt)]
    rfl
  refine hsub.congr_fderiv ?_
  ext v
  simp only [gradLinearMap_apply, yHatGrad_def, sub_apply, smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Fréchet derivative of `dHat dt` at any strictly positive vector `μ`. -/
theorem hasFDerivAt_dHat {τMax : ℕ} (dt : ℝ) {μ : Fin τMax → ℝ} (hμ : ∀ i, 0 < μ i) :
    HasFDerivAt (dHat dt) (gradLinearMap (dHatGrad dt μ)) μ := by
  have hexp :
      HasFDerivAt (dHat dt)
        ((1 / 2 : ℝ) • (Real.exp (yHat dt μ) • gradLinearMap (yHatGrad dt μ))) μ := by
    convert ((hasFDerivAt_yHat dt hμ).exp).const_mul (1 / 2 : ℝ) using 1
    ext M
    exact dHat_def dt M
  refine hexp.congr_fderiv ?_
  ext v
  simp only [gradLinearMap_apply, dHatGrad_def, dHat_def, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem hasFDerivAt_inv_coord {τMax : ℕ} {μ : Fin τMax → ℝ} (hμ : ∀ i, 0 < μ i)
    (i : Fin τMax) :
    HasFDerivAt (fun M : Fin τMax → ℝ ↦ (M i)⁻¹)
      (-((μ i ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin τMax ↦ ℝ) i) μ := by
  have hcomp := (hasFDerivAt_inv (𝕜 := ℝ) (hμ i).ne').comp μ (hasFDerivAt_apply (𝕜 := ℝ) i μ)
  refine hcomp.congr_fderiv ?_
  ext v
  simp [smul_eq_mul, mul_comm]

/-- Fréchet derivative of the `i`-th partial derivative `M ↦ ∂_i h(M)` at `μ`, yielding the `i`-th
row of the Hessian `meanLogTamsdHess μ`. -/
theorem hasFDerivAt_meanLogTamsdGrad_coord {τMax : ℕ} {μ : Fin τMax → ℝ} (hμ : ∀ i, 0 < μ i)
    (i : Fin τMax) :
    HasFDerivAt (fun M : Fin τMax → ℝ ↦ meanLogTamsdGrad M i)
      (gradLinearMap (fun j ↦ meanLogTamsdHess μ i j)) μ := by
  have hrew : (fun M : Fin τMax → ℝ ↦ meanLogTamsdGrad M i) =
      fun M : Fin τMax → ℝ ↦ ((τMax : ℝ))⁻¹ * (M i)⁻¹ := by
    ext M
    rw [meanLogTamsdGrad_def, mul_inv_rev, mul_comm]
  rw [hrew]
  refine ((hasFDerivAt_inv_coord hμ i).const_mul ((τMax : ℝ))⁻¹).congr_fderiv ?_
  ext v
  simp only [gradLinearMap_apply, meanLogTamsdHess_def, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [mul_inv_rev, mul_comm (τMax : ℝ)⁻¹]
  ring

/-- Fréchet derivative of the `i`-th partial derivative `M ↦ ∂_i α̂(M)` at `μ`, yielding the `i`-th
row of the Hessian `alphaHatHess μ`. -/
theorem hasFDerivAt_alphaHatGrad_coord {τMax : ℕ} {μ : Fin τMax → ℝ} (hμ : ∀ i, 0 < μ i)
    (i : Fin τMax) :
    HasFDerivAt (fun M : Fin τMax → ℝ ↦ alphaHatGrad M i)
      (gradLinearMap (fun j ↦ alphaHatHess μ i j)) μ := by
  have hrew : (fun M : Fin τMax → ℝ ↦ alphaHatGrad M i) =
      fun M : Fin τMax → ℝ ↦ alphaWeight i * (M i)⁻¹ := by
    ext M
    rw [alphaHatGrad_def, div_eq_mul_inv]
  rw [hrew]
  refine ((hasFDerivAt_inv_coord hμ i).const_mul (alphaWeight i)).congr_fderiv ?_
  ext v
  simp only [gradLinearMap_apply, alphaHatHess_def, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    div_eq_mul_inv]
  ring

/-- Fréchet derivative of the `i`-th partial derivative `M ↦ ∂_i Ŷ(M)` at `μ`, yielding the `i`-th
row of the Hessian `yHatHess dt μ`. -/
theorem hasFDerivAt_yHatGrad_coord {τMax : ℕ} (dt : ℝ) {μ : Fin τMax → ℝ} (hμ : ∀ i, 0 < μ i)
    (i : Fin τMax) :
    HasFDerivAt (fun M : Fin τMax → ℝ ↦ yHatGrad dt M i)
      (gradLinearMap (fun j ↦ yHatHess dt μ i j)) μ := by
  have hsub :
      HasFDerivAt (fun M : Fin τMax → ℝ ↦ yHatGrad dt M i)
        (gradLinearMap (fun j ↦ meanLogTamsdHess μ i j) -
          meanLogLag τMax dt • gradLinearMap (fun j ↦ alphaHatHess μ i j)) μ := by
    convert (hasFDerivAt_meanLogTamsdGrad_coord hμ i).sub
      ((hasFDerivAt_alphaHatGrad_coord hμ i).const_mul (meanLogLag τMax dt)) using 1
    ext M
    exact yHatGrad_def dt M i
  refine hsub.congr_fderiv ?_
  ext v
  simp only [gradLinearMap_apply, yHatHess_def, sub_apply, smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Fréchet derivative of the `i`-th partial derivative `M ↦ ∂_i D̂(M)` at `μ`, yielding the `i`-th
row of the Hessian `dHatHess dt μ`. -/
theorem hasFDerivAt_dHatGrad_coord {τMax : ℕ} (dt : ℝ) {μ : Fin τMax → ℝ} (hμ : ∀ i, 0 < μ i)
    (i : Fin τMax) :
    HasFDerivAt (fun M : Fin τMax → ℝ ↦ dHatGrad dt M i)
      (gradLinearMap (fun j ↦ dHatHess dt μ i j)) μ := by
  have hmul :
      HasFDerivAt (fun M : Fin τMax → ℝ ↦ dHatGrad dt M i)
        (dHat dt μ • gradLinearMap (fun j ↦ yHatHess dt μ i j) +
          yHatGrad dt μ i • gradLinearMap (dHatGrad dt μ)) μ := by
    convert (hasFDerivAt_dHat dt hμ).mul (hasFDerivAt_yHatGrad_coord dt hμ i) using 1
    ext M
    exact dHatGrad_def dt M i
  refine hmul.congr_fderiv ?_
  ext v
  simp only [gradLinearMap_apply, dHatHess_def, add_apply, smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [dHatGrad_def]
  ring

/-- Exact covariance identity between `α̂` and `Ŷ` in the first-order delta-method approximation
(`eq:variances_covariance_alpha_Y`):
`(∂α̂)ᵀ Λ (∂Ŷ) = (∂α̂)ᵀ Λ (∂h) - ((∂α̂)ᵀ Λ (∂α̂)) B`. -/
theorem covariance_alphaHat_yHat_grad {τMax : ℕ} (dt : ℝ) (μ : Fin τMax → ℝ)
    (Λ : Matrix (Fin τMax) (Fin τMax) ℝ) :
    ∑ i, ∑ j, alphaHatGrad μ i * Λ i j * yHatGrad dt μ j =
      (∑ i, ∑ j, alphaHatGrad μ i * Λ i j * meanLogTamsdGrad μ j) -
        (∑ i, ∑ j, alphaHatGrad μ i * Λ i j * alphaHatGrad μ j) * meanLogLag τMax dt := by
  simp_rw [yHatGrad_def, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### Exact log-normal mean and variance of `D̂` -/

/-- Exact expectation `𝔼[D̂] = (1 / 2) exp(μ_Y + v_Y / 2)` when `Ŷ` is Gaussian with mean `μ_Y`
and variance `v_Y`. -/
theorem mean_dHat_logNormal (μY : ℝ) (vY : NNReal) :
    ∫ y, (1 / 2 : ℝ) * Real.exp y ∂(ProbabilityTheory.gaussianReal μY vY) =
      (1 / 2 : ℝ) * Real.exp (μY + (vY : ℝ) / 2) := by
  rw [MeasureTheory.integral_const_mul]
  congr 1
  have hmap :
      ∫ x, id x ∂((ProbabilityTheory.gaussianReal μY vY).map Real.exp) =
        ∫ y, Real.exp y ∂(ProbabilityTheory.gaussianReal μY vY) :=
    MeasureTheory.integral_map Real.measurable_exp.aemeasurable
      stronglyMeasurable_id.aestronglyMeasurable
  rw [← hmap, ← TauCeti.Probability.logNormalMeasure_map_exp μY vY]
  simp only [id_eq]
  exact TauCeti.Probability.integral_id_logNormalMeasure μY vY

/-- Exact variance `Var(D̂) = (1 / 4) (exp(v_Y) - 1) exp(2 μ_Y + v_Y)` when `Ŷ` is Gaussian with
mean `μ_Y` and variance `v_Y`. -/
theorem variance_dHat_logNormal (μY : ℝ) (vY : NNReal) :
    ProbabilityTheory.variance (fun y ↦ (1 / 2 : ℝ) * Real.exp y)
        (ProbabilityTheory.gaussianReal μY vY) =
      (1 / 4 : ℝ) * (Real.exp (vY : ℝ) - 1) * Real.exp (2 * μY + (vY : ℝ)) := by
  rw [ProbabilityTheory.variance_const_mul,
    ← ProbabilityTheory.variance_id_map Real.measurable_exp.aemeasurable,
    ← TauCeti.Probability.logNormalMeasure_map_exp μY vY,
    TauCeti.Probability.variance_id_logNormalMeasure μY vY]
  ring

/-- When `Ŷ(M)` has Gaussian distribution `gaussianReal μY vY` under `P`, `2 D̂(M)` has log-normal
distribution `logNormalMeasure μY vY`. -/
theorem hasLaw_two_mul_dHat_of_hasLaw_yHat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} {τMax : ℕ} {dt μY : ℝ} {vY : NNReal} {M : Ω → Fin τMax → ℝ}
    (hY : ProbabilityTheory.HasLaw (fun ω ↦ yHat dt (M ω))
      (ProbabilityTheory.gaussianReal μY vY) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ 2 * dHat dt (M ω))
      (TauCeti.Probability.logNormalMeasure μY vY) P := by
  have hfun : (fun ω ↦ 2 * dHat dt (M ω)) = Real.exp ∘ (fun ω ↦ yHat dt (M ω)) := by
    ext ω
    simp only [Function.comp_apply, dHat_def]
    ring
  rw [hfun, TauCeti.Probability.logNormalMeasure_map_exp μY vY]
  exact (ProbabilityTheory.hasLaw_map Real.measurable_exp.aemeasurable).comp hY

/-- Exact expectation `𝔼[D̂(M)] = (1 / 2) exp(μ_Y + v_Y / 2)` when `Ŷ(M)` has law
`gaussianReal μY vY`. -/
theorem integral_dHat_of_hasLaw_yHat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} {τMax : ℕ} {dt μY : ℝ} {vY : NNReal} {M : Ω → Fin τMax → ℝ}
    (hY : ProbabilityTheory.HasLaw (fun ω ↦ yHat dt (M ω))
      (ProbabilityTheory.gaussianReal μY vY) P) :
    ∫ ω, dHat dt (M ω) ∂P = (1 / 2 : ℝ) * Real.exp (μY + (vY : ℝ) / 2) := by
  have hrew : (fun ω ↦ dHat dt (M ω)) =
      (fun y ↦ (1 / 2 : ℝ) * Real.exp y) ∘ (fun ω ↦ yHat dt (M ω)) := by
    ext ω
    simp [dHat_def]
  have hf : MeasureTheory.AEStronglyMeasurable (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.exp y)
      (ProbabilityTheory.gaussianReal μY vY) :=
    (Real.continuous_exp.const_mul (1 / 2 : ℝ)).aestronglyMeasurable
  rw [hrew, hY.integral_comp hf, mean_dHat_logNormal]

/-- Exact variance `Var(D̂(M)) = (1 / 4) (exp(v_Y) - 1) exp(2 μ_Y + v_Y)` when `Ŷ(M)` has law
`gaussianReal μY vY`. -/
theorem variance_dHat_of_hasLaw_yHat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} {τMax : ℕ} {dt μY : ℝ} {vY : NNReal} {M : Ω → Fin τMax → ℝ}
    (hY : ProbabilityTheory.HasLaw (fun ω ↦ yHat dt (M ω))
      (ProbabilityTheory.gaussianReal μY vY) P) :
    ProbabilityTheory.variance (fun ω ↦ dHat dt (M ω)) P =
      (1 / 4 : ℝ) * (Real.exp (vY : ℝ) - 1) * Real.exp (2 * μY + (vY : ℝ)) := by
  have hrew : (fun ω ↦ dHat dt (M ω)) =
      (fun y ↦ (1 / 2 : ℝ) * Real.exp y) ∘ (fun ω ↦ yHat dt (M ω)) := by
    ext ω
    simp [dHat_def]
  have hf : AEMeasurable (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.exp y)
      (ProbabilityTheory.gaussianReal μY vY) :=
    (Real.measurable_exp.const_mul (1 / 2 : ℝ)).aemeasurable
  have hlaw := (ProbabilityTheory.hasLaw_map hf).comp hY
  rw [hrew, hlaw.variance_eq, ProbabilityTheory.variance_id_map hf, variance_dHat_logNormal]

end

end Papers.arxiv_2410_18133
