module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddy Kwessi, "Information Theory in a
   Darwinian Evolution Population Dynamics Model", arXiv:2403.05044 (v1),
   https://arxiv.org/abs/2403.05044. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.ExponentialDistribution
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Multi-Trait Darwinian Population Dynamics and Fisher Information

Formalization of the single-species, multi-trait discrete Darwinian evolutionary population
dynamics model, its Fisher information matrix, nontrivial fixed-point characterization on
codimension-one ellipsoids, two-trait specialization, and equilibrium density factorization.

## Main declarations

- `Papers.arxiv_2403_05044.MultiTraitParams`: parameter bundle `(b₀, c₀, w, κ, u, Σ)` for an
  $n$-trait single-species Darwinian dynamical system with arbitrary evolutionary matrix $\Sigma$.
- `Papers.arxiv_2403_05044.multiTraitBirth`, `multiTraitComp`, `multiTraitG`,
  `multiTraitLogG`, `multiTraitScoreG`, `multiTraitHessG`, `multiTraitStep`,
  `multiTraitOrbit`: model functions under hypotheses $H_1, H_2, H_3$, partial-derivative
  identities for the score vector and Hessian matrix, and discrete-time iteration.
- `Papers.arxiv_2403_05044.multiTraitComp_eq_c₀_of_eq`: maximal competition identity
  $c_{\mathbf{U}}(\mathbf{U}) = c_0$.
- `Papers.arxiv_2403_05044.multiTraitGamma`, `multiTraitFisherMatrix`,
  `appendixB_integral_formula`, `multiTraitFisherMatrix_isSymm`,
  `multiTraitFisherMatrix_posDef`, `neg_integral_multiTraitHessG_expMeasure`:
  Fisher information matrix $I(\Theta)$, integral evaluation on $(0, \infty)$, symmetry,
  positive definiteness, and exponential-law Hessian expectation.
- `Papers.arxiv_2403_05044.rowRatio`, `rowNu`, `rowDiscriminant`, `multiTraitEquilX`,
  `nontrivial_fixedPoint_equilX`, `nontrivial_fixedPoint_ellipsoid`,
  `nontrivial_fixedPoint_trichotomy_neg`, `nontrivial_fixedPoint_trichotomy_zero`,
  `nontrivial_fixedPoint_trichotomy_pos`, `nontrivial_fixedPoint_of_rankOne_row`,
  `nontrivial_fixedPoint_zero_iff_of_rankOne`:
  equilibrium population density $x_*$, ellipsoid equation, discriminant trichotomy, and
  rank-one converse.
- `Papers.arxiv_2403_05044.twoTraitMu1`, `twoTraitMu2`, `twoTraitNu`,
  `twoTraitDiscriminant`, `twoTraitSemiAxisA`, `twoTraitSemiAxisB`,
  `twoTrait_det_eq_zero_iff_mu_prod`, `twoTrait_trichotomy_neg`,
  `twoTrait_trichotomy_zero`, `twoTrait_fixedPoint_zero_iff`, `twoTrait_trichotomy_pos`,
  `twoTrait_row1_row2_ellipse_invariance`, `twoTrait_numerical_example_fixedPoint`,
  `twoTrait_nu_zero_counterexample`:
  two-trait specialization, row-1/row-2 ellipse invariance, explicit equilibrium on the
  two-trait numerical parameter set, and $\nu = 0$ non-degeneracy sharpness.
- `Papers.arxiv_2403_05044.twoTraitEquilDensity`, `twoTraitParaboloid`,
  `twoTraitEquilDensity_eq_factorization`, `discussion_fstar_maximizer_counterexample`:
  two-trait equilibrium density factorization and constrained counterexample on a Corollary 3.8
  ellipse showing the constrained maximizer of $f_*(u, v)$ need not maximize $f(u, v)$.

## Source correspondence

- `Paper1_edited.tex` (`arXiv:2403.05044v1`, Section 3.2 and
  Appendices B, C):
  - Section 3.2 (Equations (3.7) and (3.8), $H_1, H_2, H_3$): `MultiTraitParams`,
    `multiTraitBirth`, `multiTraitComp`, `multiTraitG`, `multiTraitLogG`, `multiTraitScoreG`,
    `multiTraitHessG`, `multiTraitStep`, `multiTraitOrbit`.
  - Remark 3.5: `multiTraitComp_eq_c₀_of_eq`.
  - Theorem 3.6 (Equation (3.9)) and Appendix B:
    `multiTraitGamma`, `multiTraitFisherMatrix`, `integral_Ioi_mul_multiTraitG`,
    `appendixB_integral_formula`, `multiTraitFisherMatrix_isSymm`,
    `multiTraitFisherMatrix_posDef`, `neg_integral_multiTraitHessG_expMeasure`.
  - Proposition 3.7 (Equations (3.10) and (3.11)) and Appendix C:
    `rowRatio`, `rowNu`, `rowDiscriminant`, `multiTraitEquilX`,
    `nontrivial_fixedPoint_equilX`, `nontrivial_fixedPoint_ellipsoid`,
    `nontrivial_fixedPoint_trichotomy_neg`, `nontrivial_fixedPoint_trichotomy_zero`,
    `nontrivial_fixedPoint_trichotomy_pos`, `nontrivial_fixedPoint_of_rankOne_row`,
    `nontrivial_fixedPoint_zero_iff_of_rankOne`.
  - Corollary 3.8 (Equations (3.12)–(3.15)) and Appendix C:
    `twoTraitMu1`, `twoTraitMu2`, `twoTraitNu`,
    `twoTraitDiscriminant`, `twoTraitSemiAxisA`, `twoTraitSemiAxisB`,
    `twoTrait_det_eq_zero_iff_mu_prod`, `twoTrait_trichotomy_neg`,
    `twoTrait_trichotomy_zero`, `twoTrait_fixedPoint_zero_iff`, `twoTrait_trichotomy_pos`,
    `twoTrait_row1_row2_ellipse_invariance`, `twoTrait_numerical_example_fixedPoint`,
    `twoTrait_nu_zero_counterexample`.
  - Section 3.2 Discussion (Equation (3.16)): `twoTraitEquilDensity`,
    `twoTraitParaboloid`, `twoTraitEquilDensity_eq_factorization`,
    `discussion_fstar_maximizer_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2403_05044

section MultiTraitModel

/-- Parameters of the single-species $n$-trait discrete Darwinian evolutionary model:
baseline birth rate $b_0$, baseline competition rate $c_0$, trait standard deviations $w$,
competition sensitivities $\kappa$, reference trait vector $\mathbf{U} = u$, and evolutionary
matrix $\Sigma$ (not assumed symmetric). -/
@[ext]
structure MultiTraitParams (n : ℕ) where
  /-- Baseline birth rate $b_0$. -/
  b₀ : ℝ
  /-- Baseline competition rate $c_0$. -/
  c₀ : ℝ
  /-- Trait standard deviations $w_1, \dots, w_n$. -/
  w : Fin n → ℝ
  /-- Competition sensitivity coefficients $\kappa_1, \dots, \kappa_n$. -/
  κ : Fin n → ℝ
  /-- Reference trait vector $\mathbf{U} = (u_1, \dots, u_n)$. -/
  u : Fin n → ℝ
  /-- Evolutionary matrix $\Sigma \in \mathbb{R}^{n \times n}$. -/
  «Σ» : Matrix (Fin n) (Fin n) ℝ

/-- Multi-trait birth function $b(\Theta) = b_0 \exp(-\sum_{i=1}^n \theta_i^2 / (2 w_i^2))$
under hypothesis $H_1$. -/
@[expose] noncomputable def multiTraitBirth {n : ℕ} (p : MultiTraitParams n)
    (Θ : Fin n → ℝ) : ℝ :=
  p.b₀ * Real.exp (-∑ i : Fin n, (Θ i) ^ 2 / (2 * (p.w i) ^ 2))

/-- Definitional unfolding of `multiTraitBirth`. -/
lemma multiTraitBirth_def {n : ℕ} (p : MultiTraitParams n) (Θ : Fin n → ℝ) :
    multiTraitBirth p Θ = p.b₀ * Real.exp (-∑ i : Fin n, (Θ i) ^ 2 / (2 * (p.w i) ^ 2)) := rfl

/-- Evaluation lemma for `multiTraitBirth`. -/
@[simp] lemma multiTraitBirth_apply {n : ℕ} (p : MultiTraitParams n) (Θ : Fin n → ℝ) :
    multiTraitBirth p Θ = p.b₀ * Real.exp (-∑ i : Fin n, (Θ i) ^ 2 / (2 * (p.w i) ^ 2)) := rfl

/-- Multi-trait competition function $c_{\mathbf{U}}(\Theta) =
c_0 \exp(-\sum_{i=1}^n \kappa_i(\theta_i - u_i))$ under hypothesis $H_2$. -/
@[expose] noncomputable def multiTraitComp {n : ℕ} (p : MultiTraitParams n)
    (Θ : Fin n → ℝ) : ℝ :=
  p.c₀ * Real.exp (-∑ i : Fin n, p.κ i * (Θ i - p.u i))

/-- Definitional unfolding of `multiTraitComp`. -/
lemma multiTraitComp_def {n : ℕ} (p : MultiTraitParams n) (Θ : Fin n → ℝ) :
    multiTraitComp p Θ = p.c₀ * Real.exp (-∑ i : Fin n, p.κ i * (Θ i - p.u i)) := rfl

/-- Evaluation lemma for `multiTraitComp`. -/
@[simp] lemma multiTraitComp_apply {n : ℕ} (p : MultiTraitParams n) (Θ : Fin n → ℝ) :
    multiTraitComp p Θ = p.c₀ * Real.exp (-∑ i : Fin n, p.κ i * (Θ i - p.u i)) := rfl

/-- Multi-trait Darwinian fitness function
$G(x, \Theta) = b(\Theta) \exp(-c_{\mathbf{U}}(\Theta) x)$ under hypothesis $H_3$. -/
@[expose] noncomputable def multiTraitG {n : ℕ} (p : MultiTraitParams n) (x : ℝ)
    (Θ : Fin n → ℝ) : ℝ :=
  multiTraitBirth p Θ * Real.exp (-multiTraitComp p Θ * x)

/-- Definitional unfolding of `multiTraitG`. -/
lemma multiTraitG_def {n : ℕ} (p : MultiTraitParams n) (x : ℝ) (Θ : Fin n → ℝ) :
    multiTraitG p x Θ = multiTraitBirth p Θ * Real.exp (-multiTraitComp p Θ * x) := rfl

/-- Evaluation lemma for `multiTraitG`. -/
@[simp] lemma multiTraitG_apply {n : ℕ} (p : MultiTraitParams n) (x : ℝ) (Θ : Fin n → ℝ) :
    multiTraitG p x Θ = multiTraitBirth p Θ * Real.exp (-multiTraitComp p Θ * x) := rfl

/-- Log-fitness function $\lambda(x, \Theta) = \ln G(x, \Theta)$. -/
@[expose] noncomputable def multiTraitLogG {n : ℕ} (p : MultiTraitParams n) (x : ℝ)
    (Θ : Fin n → ℝ) : ℝ :=
  Real.log (multiTraitG p x Θ)

/-- Definitional unfolding of `multiTraitLogG`. -/
lemma multiTraitLogG_def {n : ℕ} (p : MultiTraitParams n) (x : ℝ) (Θ : Fin n → ℝ) :
    multiTraitLogG p x Θ = Real.log (multiTraitG p x Θ) := rfl

/-- Evaluation lemma for `multiTraitLogG`. -/
@[simp] lemma multiTraitLogG_apply {n : ℕ} (p : MultiTraitParams n) (x : ℝ) (Θ : Fin n → ℝ) :
    multiTraitLogG p x Θ = Real.log (multiTraitG p x Θ) := rfl

/-- Score vector $g(x, \Theta) = \nabla_\Theta \ln G(x, \Theta)$ with $i$-th entry
$-\theta_i / w_i^2 + \kappa_i c_{\mathbf{U}}(\Theta) x$. -/
@[expose] noncomputable def multiTraitScoreG {n : ℕ} (p : MultiTraitParams n) (x : ℝ)
    (Θ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ -Θ i / (p.w i) ^ 2 + p.κ i * multiTraitComp p Θ * x

/-- Definitional unfolding of `multiTraitScoreG`. -/
lemma multiTraitScoreG_def {n : ℕ} (p : MultiTraitParams n) (x : ℝ) (Θ : Fin n → ℝ) :
    multiTraitScoreG p x Θ = fun i ↦ -Θ i / (p.w i) ^ 2 + p.κ i * multiTraitComp p Θ * x := rfl

/-- Entrywise evaluation lemma for `multiTraitScoreG`. -/
@[simp] lemma multiTraitScoreG_apply {n : ℕ} (p : MultiTraitParams n) (x : ℝ) (Θ : Fin n → ℝ)
    (i : Fin n) :
    multiTraitScoreG p x Θ i = -Θ i / (p.w i) ^ 2 + p.κ i * multiTraitComp p Θ * x := rfl

/-- Hessian matrix $h(x, \Theta) = \nabla_\Theta^2 \ln G(x, \Theta)$ with $(i, j)$-entry
$-\delta_{ij}/w_i^2 - \kappa_i \kappa_j c_{\mathbf{U}}(\Theta) x$. -/
@[expose] noncomputable def multiTraitHessG {n : ℕ} (p : MultiTraitParams n) (x : ℝ)
    (Θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then -1 / (p.w i) ^ 2 else 0) - p.κ i * p.κ j * multiTraitComp p Θ * x

/-- Definitional unfolding of `multiTraitHessG`. -/
lemma multiTraitHessG_def {n : ℕ} (p : MultiTraitParams n) (x : ℝ) (Θ : Fin n → ℝ) :
    multiTraitHessG p x Θ = Matrix.of fun i j ↦
      (if i = j then -1 / (p.w i) ^ 2 else 0) - p.κ i * p.κ j * multiTraitComp p Θ * x := rfl

/-- Entrywise evaluation lemma for `multiTraitHessG`. -/
@[simp] lemma multiTraitHessG_apply {n : ℕ} (p : MultiTraitParams n) (x : ℝ) (Θ : Fin n → ℝ)
    (i j : Fin n) :
    multiTraitHessG p x Θ i j =
      (if i = j then -1 / (p.w i) ^ 2 else 0) - p.κ i * p.κ j * multiTraitComp p Θ * x := rfl

/-- One-step update map $(x, \Theta) \mapsto (x G(x, \Theta), \Theta + \Sigma g(x, \Theta))$
of the discrete multi-trait Darwinian dynamical system. -/
@[expose] noncomputable def multiTraitStep {n : ℕ} (p : MultiTraitParams n)
    (state : ℝ × (Fin n → ℝ)) : ℝ × (Fin n → ℝ) :=
  (state.1 * multiTraitG p state.1 state.2,
    state.2 + p.«Σ».mulVec (multiTraitScoreG p state.1 state.2))

/-- Definitional unfolding of `multiTraitStep`. -/
lemma multiTraitStep_def {n : ℕ} (p : MultiTraitParams n) (state : ℝ × (Fin n → ℝ)) :
    multiTraitStep p state =
      (state.1 * multiTraitG p state.1 state.2,
        state.2 + p.«Σ».mulVec (multiTraitScoreG p state.1 state.2)) := rfl

/-- Evaluation lemma for `multiTraitStep`. -/
@[simp] lemma multiTraitStep_apply {n : ℕ} (p : MultiTraitParams n) (x : ℝ) (Θ : Fin n → ℝ) :
    multiTraitStep p (x, Θ) =
      (x * multiTraitG p x Θ, Θ + p.«Σ».mulVec (multiTraitScoreG p x Θ)) := rfl

/-- The $t$-step discrete orbit $s_t = T^t(s_0)$ of the multi-trait Darwinian system. -/
@[expose] noncomputable def multiTraitOrbit {n : ℕ} (p : MultiTraitParams n)
    (s₀ : ℝ × (Fin n → ℝ)) (t : ℕ) : ℝ × (Fin n → ℝ) :=
  Nat.iterate (multiTraitStep p) t s₀

/-- At $t = 0$, the multi-trait orbit equals the initial state $s_0$. -/
@[simp] lemma multiTraitOrbit_zero {n : ℕ} (p : MultiTraitParams n) (s₀ : ℝ × (Fin n → ℝ)) :
    multiTraitOrbit p s₀ 0 = s₀ := rfl

/-- At step $t + 1$, the multi-trait orbit applies `multiTraitStep` to the state at step $t$. -/
@[simp] lemma multiTraitOrbit_succ {n : ℕ} (p : MultiTraitParams n) (s₀ : ℝ × (Fin n → ℝ))
    (t : ℕ) :
    multiTraitOrbit p s₀ (t + 1) = multiTraitStep p (multiTraitOrbit p s₀ t) :=
  Function.iterate_succ_apply' (multiTraitStep p) t s₀

/-- Positivity of `multiTraitBirth p Θ` when $0 < b_0$. -/
theorem multiTraitBirth_pos {n : ℕ} {p : MultiTraitParams n} (hb : 0 < p.b₀) (Θ : Fin n → ℝ) :
    0 < multiTraitBirth p Θ :=
  mul_pos hb (Real.exp_pos _)

/-- Positivity of `multiTraitComp p Θ` when $0 < c_0$. -/
theorem multiTraitComp_pos {n : ℕ} {p : MultiTraitParams n} (hc : 0 < p.c₀) (Θ : Fin n → ℝ) :
    0 < multiTraitComp p Θ :=
  mul_pos hc (Real.exp_pos _)

/-- Positivity of `multiTraitG p x Θ` when $0 < b_0$. -/
theorem multiTraitG_pos {n : ℕ} {p : MultiTraitParams n} (hb : 0 < p.b₀) (x : ℝ)
    (Θ : Fin n → ℝ) : 0 < multiTraitG p x Θ :=
  mul_pos (multiTraitBirth_pos hb Θ) (Real.exp_pos _)

/-- Expanded formula for `multiTraitLogG p x Θ` when $0 < b_0$. -/
theorem multiTraitLogG_eq {n : ℕ} {p : MultiTraitParams n} (hb : 0 < p.b₀) (x : ℝ)
    (Θ : Fin n → ℝ) :
    multiTraitLogG p x Θ =
      Real.log p.b₀ - ∑ i : Fin n, (Θ i) ^ 2 / (2 * (p.w i) ^ 2) - multiTraitComp p Θ * x := by
  rw [multiTraitLogG_apply, multiTraitG_apply,
    Real.log_mul (multiTraitBirth_pos hb Θ).ne' (Real.exp_pos _).ne', multiTraitBirth_apply,
    Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  ring

private lemma hasDerivAt_multiTraitComp_update {n : ℕ} (p : MultiTraitParams n)
    (Θ : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t ↦ multiTraitComp p (Function.update Θ j t))
      (-p.κ j * multiTraitComp p Θ) (Θ j) := by
  classical
  have hsum : ∀ t : ℝ, ∑ k : Fin n, p.κ k * (Function.update Θ j t k - p.u k) =
      p.κ j * (t - p.u j) + ∑ k ∈ Finset.univ.erase j, p.κ k * (Θ k - p.u k) := by
    intro t
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  set rest : ℝ := ∑ k ∈ Finset.univ.erase j, p.κ k * (Θ k - p.u k)
  have hlin0 : HasDerivAt (fun t : ℝ ↦ p.κ j * (t - p.u j) + rest) (p.κ j) (Θ j) := by
    simpa using (((hasDerivAt_id (Θ j)).sub_const (p.u j)).const_mul (p.κ j)).add_const rest
  have hlin : HasDerivAt (fun t : ℝ ↦ -(p.κ j * (t - p.u j) + rest)) (-p.κ j) (Θ j) :=
    hlin0.neg
  have hexp := (Real.hasDerivAt_exp _).comp (Θ j) hlin
  have hmul := hexp.const_mul p.c₀
  refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [Function.comp_apply, multiTraitComp_apply, hsum t, rest]
  · rw [← hsum (Θ j), Function.update_eq_self]
    simp only [multiTraitComp_apply]
    ring

/-- The $i$-th component of `multiTraitScoreG p x Θ` is the partial derivative of
`multiTraitLogG p x` with respect to the $i$-th coordinate $\theta_i$ when $0 < b_0$. -/
theorem hasDerivAt_multiTraitLogG_update {n : ℕ} {p : MultiTraitParams n} (hb : 0 < p.b₀)
    (x : ℝ) (Θ : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t ↦ multiTraitLogG p x (Function.update Θ i t))
      (multiTraitScoreG p x Θ i) (Θ i) := by
  classical
  have hsum : ∀ t : ℝ, ∑ k : Fin n, (Function.update Θ i t k) ^ 2 / (2 * (p.w k) ^ 2) =
      t ^ 2 / (2 * (p.w i) ^ 2) +
        ∑ k ∈ Finset.univ.erase i, (Θ k) ^ 2 / (2 * (p.w k) ^ 2) := by
    intro t
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hquad : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * (p.w i) ^ 2) +
      ∑ k ∈ Finset.univ.erase i, (Θ k) ^ 2 / (2 * (p.w k) ^ 2))
      (Θ i / (p.w i) ^ 2) (Θ i) := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * Θ i) (Θ i) := by
      simpa using hasDerivAt_pow 2 (Θ i)
    have hdiv := hpow.div_const (2 * (p.w i) ^ 2)
    have hsimpl : 2 * Θ i / (2 * (p.w i) ^ 2) = Θ i / (p.w i) ^ 2 :=
      mul_div_mul_left _ _ two_ne_zero
    rw [hsimpl] at hdiv
    exact hdiv.add_const _
  have hcomp := (hasDerivAt_multiTraitComp_update p Θ i).mul_const x
  have hall := ((hasDerivAt_const (Θ i) (Real.log p.b₀)).sub hquad).sub hcomp
  refine (hall.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply]
    rw [multiTraitLogG_eq hb x (Function.update Θ i t), hsum t]
  · simp only [multiTraitScoreG_apply]
    ring

/-- The $i$-th entry of `multiTraitScoreG p x Θ` equals the partial derivative
$\partial \lambda(x, \Theta) / \partial \theta_i$ when $0 < b_0$. -/
theorem deriv_multiTraitLogG_update {n : ℕ} {p : MultiTraitParams n} (hb : 0 < p.b₀)
    (x : ℝ) (Θ : Fin n → ℝ) (i : Fin n) :
    deriv (fun t ↦ multiTraitLogG p x (Function.update Θ i t)) (Θ i) =
      multiTraitScoreG p x Θ i :=
  (hasDerivAt_multiTraitLogG_update hb x Θ i).deriv

/-- Differentiability statement for `multiTraitHessG p x Θ i j` as the partial derivative of
`multiTraitScoreG p x · i` in coordinate $j$. -/
theorem hasDerivAt_multiTraitScoreG_update {n : ℕ} (p : MultiTraitParams n) (x : ℝ)
    (Θ : Fin n → ℝ) (i j : Fin n) :
    HasDerivAt (fun t ↦ multiTraitScoreG p x (Function.update Θ j t) i)
      (multiTraitHessG p x Θ i j) (Θ j) := by
  have hcomp : HasDerivAt (fun t ↦ p.κ i * multiTraitComp p (Function.update Θ j t) * x)
      (p.κ i * (-p.κ j * multiTraitComp p Θ) * x) (Θ j) :=
    ((hasDerivAt_multiTraitComp_update p Θ j).const_mul (p.κ i)).mul_const x
  by_cases hij : i = j
  · subst hij
    have hfirst : HasDerivAt (fun t : ℝ ↦ -Function.update Θ i t i / (p.w i) ^ 2)
        (-1 / (p.w i) ^ 2) (Θ i) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t / (p.w i) ^ 2) (-1 / (p.w i) ^ 2) (Θ i) :=
        (hasDerivAt_id (Θ i)).neg.div_const ((p.w i) ^ 2)
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      simp [Function.update_self]
    refine (hfirst.add hcomp).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      |>.congr_deriv ?_
    · simp only [multiTraitScoreG_apply, Pi.add_apply]
    · simp only [multiTraitHessG_apply, ↓reduceIte]
      ring
  · have hfirst : HasDerivAt (fun t : ℝ ↦ -Function.update Θ j t i / (p.w i) ^ 2) 0 (Θ j) := by
      have h1 : HasDerivAt (fun _ : ℝ ↦ -Θ i / (p.w i) ^ 2) 0 (Θ j) := hasDerivAt_const _ _
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [Function.update_of_ne hij]
    refine (hfirst.add hcomp).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      |>.congr_deriv ?_
    · simp only [multiTraitScoreG_apply, Pi.add_apply]
    · simp only [multiTraitHessG_apply, hij, ↓reduceIte]
      ring

/-- The $(i, j)$-entry of `multiTraitHessG p x Θ` equals the second partial derivative
$\partial g_i(x, \Theta) / \partial \theta_j$. -/
theorem deriv_multiTraitScoreG_update {n : ℕ} (p : MultiTraitParams n) (x : ℝ)
    (Θ : Fin n → ℝ) (i j : Fin n) :
    deriv (fun t ↦ multiTraitScoreG p x (Function.update Θ j t) i) (Θ j) =
      multiTraitHessG p x Θ i j :=
  (hasDerivAt_multiTraitScoreG_update p x Θ i j).deriv

/-- When the trait vector coincides with the reference vector $\mathbf{U}$, competition is
maximal and $c_{\mathbf{U}}(\mathbf{U}) = c_0$. -/
theorem multiTraitComp_eq_c₀_of_eq {n : ℕ} (p : MultiTraitParams n) :
    multiTraitComp p p.u = p.c₀ := by
  simp [multiTraitComp_apply]

end MultiTraitModel

section FisherInformationMatrix

/-- Birth-to-competition ratio $\Gamma_{\mathbf{U}}(\Theta) = b(\Theta) / c_{\mathbf{U}}(\Theta)$.
-/
@[expose] noncomputable def multiTraitGamma {n : ℕ} (p : MultiTraitParams n)
    (Θ : Fin n → ℝ) : ℝ :=
  multiTraitBirth p Θ / multiTraitComp p Θ

/-- Definitional unfolding of `multiTraitGamma`. -/
lemma multiTraitGamma_def {n : ℕ} (p : MultiTraitParams n) (Θ : Fin n → ℝ) :
    multiTraitGamma p Θ = multiTraitBirth p Θ / multiTraitComp p Θ :=
  rfl

/-- Evaluation lemma for `multiTraitGamma`. -/
@[simp]
lemma multiTraitGamma_apply {n : ℕ} (p : MultiTraitParams n) (Θ : Fin n → ℝ) :
    multiTraitGamma p Θ = multiTraitBirth p Θ / multiTraitComp p Θ :=
  rfl

/-- Fisher information matrix $I(\Theta) \in \mathbb{R}^{n \times n}$ of the multi-trait
Darwinian system with $(i, j)$-entry
$\delta_{ij}/w_i^2 + \kappa_i \kappa_j \Gamma_{\mathbf{U}}(\Theta)$. -/
@[expose] noncomputable def multiTraitFisherMatrix {n : ℕ} (p : MultiTraitParams n)
    (Θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then 1 / (p.w i) ^ 2 else 0) + p.κ i * p.κ j * multiTraitGamma p Θ

/-- Definitional unfolding of `multiTraitFisherMatrix`. -/
lemma multiTraitFisherMatrix_def {n : ℕ} (p : MultiTraitParams n) (Θ : Fin n → ℝ) :
    multiTraitFisherMatrix p Θ = Matrix.of fun i j ↦
      (if i = j then 1 / (p.w i) ^ 2 else 0) + p.κ i * p.κ j * multiTraitGamma p Θ :=
  rfl

/-- Entrywise evaluation lemma for `multiTraitFisherMatrix`. -/
@[simp]
lemma multiTraitFisherMatrix_apply {n : ℕ} (p : MultiTraitParams n) (Θ : Fin n → ℝ)
    (i j : Fin n) :
    multiTraitFisherMatrix p Θ i j =
      (if i = j then 1 / (p.w i) ^ 2 else 0) + p.κ i * p.κ j * multiTraitGamma p Θ :=
  rfl

/-- Positivity of $\Gamma_{\mathbf{U}}(\Theta)$ when $0 < b_0$ and $0 < c_0$. -/
theorem multiTraitGamma_pos {n : ℕ} {p : MultiTraitParams n} (hb : 0 < p.b₀) (hc : 0 < p.c₀)
    (Θ : Fin n → ℝ) : 0 < multiTraitGamma p Θ :=
  div_pos (multiTraitBirth_pos hb Θ) (multiTraitComp_pos hc Θ)

/-- First-moment integral of $x G(x, \Theta)$ on $(0, \infty)$:
$\int_0^\infty x G(x, \Theta)\,dx = b(\Theta) / c_{\mathbf{U}}(\Theta)^2$ when $0 < c_0$. -/
theorem integral_Ioi_mul_multiTraitG {n : ℕ} (p : MultiTraitParams n) (hc : 0 < p.c₀)
    (Θ : Fin n → ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), x * multiTraitG p x Θ =
      multiTraitBirth p Θ / (multiTraitComp p Θ) ^ 2 := by
  have hcpos : 0 < multiTraitComp p Θ := multiTraitComp_pos hc Θ
  have hc0 : multiTraitComp p Θ ≠ 0 := hcpos.ne'
  have hrewrite : (fun x : ℝ ↦ x * multiTraitG p x Θ) =
      fun x : ℝ ↦ (multiTraitBirth p Θ / multiTraitComp p Θ) *
        ((multiTraitComp p Θ * Real.exp (-(multiTraitComp p Θ * x))) • x) := by
    ext x
    simp only [multiTraitG_apply, smul_eq_mul]
    field_simp [hc0]
  rw [hrewrite, MeasureTheory.integral_const_mul,
    ← TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hcpos (fun x : ℝ ↦ x),
    TauCeti.Probability.integral_id_expMeasure hcpos]
  field_simp [hc0]

/-- Integral formula for Theorem 3.6 (Equation (3.9))
evaluating the $(i, j)$-entry of `multiTraitFisherMatrix p Θ` via $\int_0^\infty x G(x, \Theta)\,dx$
when $0 < c_0$. -/
theorem appendixB_integral_formula {n : ℕ} (p : MultiTraitParams n) (hc : 0 < p.c₀)
    (Θ : Fin n → ℝ) (i j : Fin n) :
    (if i = j then 1 / (p.w i) ^ 2 else 0) +
        p.κ i * p.κ j * multiTraitComp p Θ * ∫ x in Set.Ioi (0 : ℝ), x * multiTraitG p x Θ =
      multiTraitFisherMatrix p Θ i j := by
  have hc0 : multiTraitComp p Θ ≠ 0 := (multiTraitComp_pos hc Θ).ne'
  rw [integral_Ioi_mul_multiTraitG p hc Θ, multiTraitFisherMatrix_apply, multiTraitGamma_apply]
  congr 1
  field_simp [hc0]

/-- Symmetry of the multi-trait Fisher information matrix $I(\Theta)$. -/
theorem multiTraitFisherMatrix_isSymm {n : ℕ} (p : MultiTraitParams n) (Θ : Fin n → ℝ) :
    (multiTraitFisherMatrix p Θ).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · simp [Matrix.transpose_apply, multiTraitFisherMatrix_apply, hij, Ne.symm hij, mul_comm]

/-- Positive definiteness of the multi-trait Fisher information matrix $I(\Theta)$ whenever
$0 < b_0$, $0 < c_0$, and $w_i \neq 0$ for all $i$. -/
theorem multiTraitFisherMatrix_posDef {n : ℕ} (p : MultiTraitParams n) (hb : 0 < p.b₀)
    (hc : 0 < p.c₀) (hw : ∀ i, p.w i ≠ 0) (Θ : Fin n → ℝ) :
    (multiTraitFisherMatrix p Θ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · simp [Matrix.conjTranspose_apply, multiTraitFisherMatrix_apply, hij, Ne.symm hij, mul_comm]
  · have hquad : star v ⬝ᵥ ((multiTraitFisherMatrix p Θ) *ᵥ v) =
        (∑ i : Fin n, (v i / p.w i) ^ 2) +
          multiTraitGamma p Θ * (∑ i : Fin n, p.κ i * v i) ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, multiTraitFisherMatrix_apply]
      have hsplit : ∀ i : Fin n,
          v i * ∑ j : Fin n,
            ((if i = j then 1 / (p.w i) ^ 2 else 0) + p.κ i * p.κ j * multiTraitGamma p Θ) * v j =
          (v i / p.w i) ^ 2 +
            (multiTraitGamma p Θ * ∑ j : Fin n, p.κ j * v j) * (p.κ i * v i) := by
        intro i
        have hdiag : ∑ j : Fin n, (if i = j then 1 / (p.w i) ^ 2 else 0) * v j =
            (1 / (p.w i) ^ 2) * v i := by
          simp
        have hcross : v i * ∑ j : Fin n, p.κ i * p.κ j * multiTraitGamma p Θ * v j =
            (multiTraitGamma p Θ * ∑ j : Fin n, p.κ j * v j) * (p.κ i * v i) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [Finset.sum_congr rfl fun j _ ↦ add_mul _ _ (v j), Finset.sum_add_distrib,
          mul_add, hdiag, hcross]
        ring
      rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib, ← Finset.mul_sum, sq]
      ring
    rw [hquad]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v i₀ ≠ 0 := Function.ne_iff.mp hv
    have hterm_pos : 0 < (v i₀ / p.w i₀) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hi₀ (hw i₀))
    have hsum_pos : 0 < ∑ i : Fin n, (v i / p.w i) ^ 2 :=
      lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i / p.w i)) (Finset.mem_univ i₀))
    have hrank1_nonneg : 0 ≤ multiTraitGamma p Θ * (∑ i : Fin n, p.κ i * v i) ^ 2 :=
      mul_nonneg (multiTraitGamma_pos hb hc Θ).le (sq_nonneg _)
    linarith

/-- Under the normalized exponential distribution
`ProbabilityTheory.expMeasure (multiTraitComp p Θ)` with $0 < c_0$, the negated expected
Hessian of $\ln G$ equals $\delta_{ij}/w_i^2 + \kappa_i \kappa_j$. -/
theorem neg_integral_multiTraitHessG_expMeasure {n : ℕ} (p : MultiTraitParams n) (hc : 0 < p.c₀)
    (Θ : Fin n → ℝ) (i j : Fin n) :
    -(∫ x, multiTraitHessG p x Θ i j ∂ProbabilityTheory.expMeasure (multiTraitComp p Θ)) =
      (if i = j then 1 / (p.w i) ^ 2 else 0) + p.κ i * p.κ j := by
  have hcpos : 0 < multiTraitComp p Θ := multiTraitComp_pos hc Θ
  have hc0 : multiTraitComp p Θ ≠ 0 := hcpos.ne'
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (multiTraitComp p Θ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hcpos
  set d : ℝ := if i = j then -1 / (p.w i) ^ 2 else 0
  set k : ℝ := p.κ i * p.κ j * multiTraitComp p Θ
  have hint_d : Integrable (fun _ : ℝ ↦ d) (ProbabilityTheory.expMeasure (multiTraitComp p Θ)) :=
    integrable_const d
  have hint_kx : Integrable (fun x : ℝ ↦ k * x)
      (ProbabilityTheory.expMeasure (multiTraitComp p Θ)) :=
    ((TauCeti.Probability.memLp_id_expMeasure hcpos).integrable one_le_two).const_mul k
  have hfn : (fun x : ℝ ↦ multiTraitHessG p x Θ i j) = fun x : ℝ ↦ d - k * x := by
    ext x
    simp only [multiTraitHessG_apply, d, k]
  rw [hfn, integral_sub hint_d hint_kx, integral_const, probReal_univ, one_smul,
    integral_const_mul, TauCeti.Probability.integral_id_expMeasure hcpos]
  simp only [d, k]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    field_simp [hc0]
    ring
  · simp only [hij, ↓reduceIte]
    field_simp [hc0]
    ring

/-- Bridge between the normalized exponential Fisher information
`(InformationTheory.fisherInfo ProbabilityTheory.expMeasure (multiTraitComp p Θ)).toReal` and
the rank-one term of `multiTraitFisherMatrix p Θ` when $0 < c_0$. -/
theorem multiTraitFisherMatrix_eq_toReal_fisherInfo_expMeasure {n : ℕ} (p : MultiTraitParams n)
    (hc : 0 < p.c₀) (Θ : Fin n → ℝ) (i j : Fin n) :
    multiTraitFisherMatrix p Θ i j =
      (if i = j then 1 / (p.w i) ^ 2 else 0) +
        p.κ i * p.κ j * multiTraitBirth p Θ * multiTraitComp p Θ *
          (InformationTheory.fisherInfo ProbabilityTheory.expMeasure
            (multiTraitComp p Θ)).toReal := by
  have hcpos : 0 < multiTraitComp p Θ := multiTraitComp_pos hc Θ
  have hc0 : multiTraitComp p Θ ≠ 0 := hcpos.ne'
  have _ := InformationTheory.hasScoreAt_expMeasure hcpos
  rw [multiTraitFisherMatrix_apply, multiTraitGamma_apply,
    InformationTheory.toReal_fisherInfo_expMeasure hcpos]
  congr 1
  field_simp [hc0]

end FisherInformationMatrix

section GeneralFixedPoints

/-- Row-normalized matrix ratio $\tilde{\mu}_{ji} = \sigma_{ji} / \sigma_{jj}$. -/
@[expose] noncomputable def rowRatio {n : ℕ} (p : MultiTraitParams n) (j i : Fin n) : ℝ :=
  p.«Σ» j i / p.«Σ» j j

/-- Definitional unfolding of `rowRatio`. -/
lemma rowRatio_def {n : ℕ} (p : MultiTraitParams n) (j i : Fin n) :
    rowRatio p j i = p.«Σ» j i / p.«Σ» j j := rfl

/-- Evaluation lemma for `rowRatio`. -/
@[simp] lemma rowRatio_apply {n : ℕ} (p : MultiTraitParams n) (j i : Fin n) :
    rowRatio p j i = p.«Σ» j i / p.«Σ» j j := rfl

/-- Weighted sensitivity sum $\nu_j = \sum_{i=1}^n \tilde{\mu}_{ji} \kappa_i$. -/
@[expose] noncomputable def rowNu {n : ℕ} (p : MultiTraitParams n) (j : Fin n) : ℝ :=
  ∑ i : Fin n, rowRatio p j i * p.κ i

/-- Definitional unfolding of `rowNu`. -/
lemma rowNu_def {n : ℕ} (p : MultiTraitParams n) (j : Fin n) :
    rowNu p j = ∑ i : Fin n, rowRatio p j i * p.κ i := rfl

/-- Evaluation lemma for `rowNu`. -/
@[simp] lemma rowNu_apply {n : ℕ} (p : MultiTraitParams n) (j : Fin n) :
    rowNu p j = ∑ i : Fin n, rowRatio p j i * p.κ i := rfl

/-- When $\sigma_{jj} \neq 0$, $\nu_j = \kappa_j + \sum_{i \neq j} \tilde{\mu}_{ji} \kappa_i$. -/
theorem rowNu_eq_add_sum_erase {n : ℕ} {p : MultiTraitParams n} {j : Fin n}
    (hdiag : p.«Σ» j j ≠ 0) :
    rowNu p j = p.κ j + ∑ i ∈ Finset.univ.erase j, rowRatio p j i * p.κ i := by
  classical
  rw [rowNu_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), rowRatio_apply,
    div_self hdiag, one_mul]

/-- Row discriminant $\xi_{nj} = \frac{1}{\nu_j^2} \sum_{i=1}^n \frac{\tilde{\mu}_{ji}^2}{w_i^2} +
2 \ln(b_0)$. -/
@[expose] noncomputable def rowDiscriminant {n : ℕ} (p : MultiTraitParams n) (j : Fin n) : ℝ :=
  (1 / (rowNu p j) ^ 2) * ∑ i : Fin n, (rowRatio p j i) ^ 2 / (p.w i) ^ 2 + 2 * Real.log p.b₀

/-- Definitional unfolding of `rowDiscriminant`. -/
lemma rowDiscriminant_def {n : ℕ} (p : MultiTraitParams n) (j : Fin n) :
    rowDiscriminant p j =
      (1 / (rowNu p j) ^ 2) * ∑ i : Fin n, (rowRatio p j i) ^ 2 / (p.w i) ^ 2 +
        2 * Real.log p.b₀ := rfl

/-- Evaluation lemma for `rowDiscriminant`. -/
@[simp] lemma rowDiscriminant_apply {n : ℕ} (p : MultiTraitParams n) (j : Fin n) :
    rowDiscriminant p j =
      (1 / (rowNu p j) ^ 2) * ∑ i : Fin n, (rowRatio p j i) ^ 2 / (p.w i) ^ 2 +
        2 * Real.log p.b₀ := rfl

/-- Equilibrium population density $x_*(\Theta) = (\ln b_0 - \sum_{i=1}^n \theta_i^2 / (2 w_i^2)) /
c_{\mathbf{U}}(\Theta)$. -/
@[expose] noncomputable def multiTraitEquilX {n : ℕ} (p : MultiTraitParams n)
    (Θ : Fin n → ℝ) : ℝ :=
  (Real.log p.b₀ - ∑ i : Fin n, (Θ i) ^ 2 / (2 * (p.w i) ^ 2)) / multiTraitComp p Θ

/-- Definitional unfolding of `multiTraitEquilX`. -/
lemma multiTraitEquilX_def {n : ℕ} (p : MultiTraitParams n) (Θ : Fin n → ℝ) :
    multiTraitEquilX p Θ =
      (Real.log p.b₀ - ∑ i : Fin n, (Θ i) ^ 2 / (2 * (p.w i) ^ 2)) / multiTraitComp p Θ := rfl

/-- Evaluation lemma for `multiTraitEquilX`. -/
@[simp] lemma multiTraitEquilX_apply {n : ℕ} (p : MultiTraitParams n) (Θ : Fin n → ℝ) :
    multiTraitEquilX p Θ =
      (Real.log p.b₀ - ∑ i : Fin n, (Θ i) ^ 2 / (2 * (p.w i) ^ 2)) / multiTraitComp p Θ := rfl

/-- Characterization of $G(x, \Theta) = 1$ via $x = x_*(\Theta)$ when $0 < b_0$ and $0 < c_0$. -/
theorem multiTraitG_eq_one_iff {n : ℕ} {p : MultiTraitParams n} (hb : 0 < p.b₀) (hc : 0 < p.c₀)
    (x : ℝ) (Θ : Fin n → ℝ) :
    multiTraitG p x Θ = 1 ↔ x = multiTraitEquilX p Θ := by
  have hc0 : multiTraitComp p Θ ≠ 0 := (multiTraitComp_pos hc Θ).ne'
  have hgpos : 0 < multiTraitG p x Θ := multiTraitG_pos hb x Θ
  constructor
  · intro hg1
    have hlog0 : multiTraitLogG p x Θ = 0 := by
      rw [multiTraitLogG_apply, hg1, Real.log_one]
    rw [multiTraitLogG_eq hb x Θ] at hlog0
    rw [multiTraitEquilX_apply, eq_div_iff hc0]
    linarith
  · rintro rfl
    have hlog0 : multiTraitLogG p (multiTraitEquilX p Θ) Θ = 0 := by
      rw [multiTraitLogG_eq hb (multiTraitEquilX p Θ) Θ, multiTraitEquilX_apply,
        mul_div_cancel₀ _ hc0]
      ring
    rw [multiTraitLogG_apply] at hlog0
    exact (Real.exp_log hgpos).symm.trans (by rw [hlog0, Real.exp_zero])

/-- At any nontrivial fixed point $(x, \Theta)$ with $x \neq 0$ and $0 < c_0$, the population
component satisfies $x = x_*(\Theta)$. -/
theorem nontrivial_fixedPoint_equilX {n : ℕ} {p : MultiTraitParams n} (hc : 0 < p.c₀)
    {x : ℝ} {Θ : Fin n → ℝ} (hx : x ≠ 0) (hfix : multiTraitStep p (x, Θ) = (x, Θ)) :
    x = multiTraitEquilX p Θ := by
  have hxG : x * multiTraitG p x Θ = x := congrArg Prod.fst hfix
  have hG1 : multiTraitG p x Θ = 1 := mul_left_cancel₀ hx (hxG.trans (mul_one x).symm)
  have hb : 0 < p.b₀ := by
    by_contra! hble
    have hGle : multiTraitG p x Θ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hble (Real.exp_nonneg _)) (Real.exp_nonneg _)
    linarith
  exact (multiTraitG_eq_one_iff hb hc x Θ).mp hG1

private lemma rowRatio_dot_scoreG_eq_completing_square {n : ℕ} (p : MultiTraitParams n)
    (hc : 0 < p.c₀) (Θ : Fin n → ℝ) (j : Fin n) (hν : rowNu p j ≠ 0) :
    ∑ i : Fin n, rowRatio p j i * multiTraitScoreG p (multiTraitEquilX p Θ) Θ i =
      -(rowNu p j / 2) *
        ((∑ i : Fin n, (1 / (p.w i) ^ 2) * (Θ i + rowRatio p j i / rowNu p j) ^ 2) -
          rowDiscriminant p j) := by
  have hc0 : multiTraitComp p Θ ≠ 0 := (multiTraitComp_pos hc Θ).ne'
  have hcx : multiTraitComp p Θ * multiTraitEquilX p Θ =
      Real.log p.b₀ - ∑ i : Fin n, (Θ i) ^ 2 / (2 * (p.w i) ^ 2) := by
    rw [multiTraitEquilX_apply, mul_div_cancel₀ _ hc0]
  have hterm : ∀ i : Fin n,
      rowRatio p j i * multiTraitScoreG p (multiTraitEquilX p Θ) Θ i =
        -(rowRatio p j i * Θ i / (p.w i) ^ 2) +
          (rowRatio p j i * p.κ i) * (multiTraitComp p Θ * multiTraitEquilX p Θ) := by
    intro i
    simp only [multiTraitScoreG_apply]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← rowNu_apply, hcx]
  have hsq : ∀ i : Fin n,
      -(rowNu p j / 2) * ((1 / (p.w i) ^ 2) * (Θ i + rowRatio p j i / rowNu p j) ^ 2) =
        -(rowRatio p j i * Θ i / (p.w i) ^ 2) - rowNu p j * ((Θ i) ^ 2 / (2 * (p.w i) ^ 2)) -
          (1 / (2 * rowNu p j)) * ((rowRatio p j i) ^ 2 / (p.w i) ^ 2) := by
    intro i
    field_simp [hν]
    ring
  rw [rowDiscriminant_apply, mul_sub (-(rowNu p j / 2)), Finset.mul_sum,
    Finset.sum_congr rfl fun i _ ↦ hsq i,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  field_simp [hν]
  ring

/-- At any nontrivial fixed point $(x, \Theta)$ with $x \neq 0$ and $0 < c_0$, every row $j$
with $\nu_j \neq 0$ yields the ellipsoid equation
$\sum_{i=1}^n w_i^{-2}(\theta_i + \tilde{\mu}_{ji}/\nu_j)^2 = \xi_{nj}$, where
$\tilde{\mu}_{ji} = \sigma_{ji}/\sigma_{jj}$ (correcting the swapped index $\sigma_{ij}/\sigma_{ii}$
printed in the main-text statement, matching Appendix C). -/
theorem nontrivial_fixedPoint_ellipsoid {n : ℕ} {p : MultiTraitParams n} (hc : 0 < p.c₀)
    {x : ℝ} {Θ : Fin n → ℝ} (hx : x ≠ 0) (hfix : multiTraitStep p (x, Θ) = (x, Θ))
    {j : Fin n} (hν : rowNu p j ≠ 0) :
    ∑ i : Fin n, (1 / (p.w i) ^ 2) * (Θ i + rowRatio p j i / rowNu p j) ^ 2 =
      rowDiscriminant p j := by
  have hx_eq : x = multiTraitEquilX p Θ := nontrivial_fixedPoint_equilX hc hx hfix
  have hΘ_eq : Θ + p.«Σ».mulVec (multiTraitScoreG p x Θ) = Θ := congrArg Prod.snd hfix
  have hmul : p.«Σ».mulVec (multiTraitScoreG p (multiTraitEquilX p Θ) Θ) = 0 := by
    rw [← hx_eq]
    exact add_eq_left.mp hΘ_eq
  have hrow : ∑ i : Fin n, p.«Σ» j i * multiTraitScoreG p (multiTraitEquilX p Θ) Θ i = 0 :=
    congrFun hmul j
  have hdiag : p.«Σ» j j ≠ 0 := by
    intro h0
    apply hν
    simp [rowNu_apply, rowRatio_apply, h0]
  have hratio :
      ∑ i : Fin n, rowRatio p j i * multiTraitScoreG p (multiTraitEquilX p Θ) Θ i = 0 := by
    have hdiv :
        (∑ i : Fin n, p.«Σ» j i * multiTraitScoreG p (multiTraitEquilX p Θ) Θ i) /
          p.«Σ» j j = 0 := by
      rw [hrow, div_eq_zero_iff]; exact Or.inl rfl
    simpa only [Finset.sum_div, rowRatio_apply, div_mul_eq_mul_div] using hdiv
  rw [rowRatio_dot_scoreG_eq_completing_square p hc Θ j hν] at hratio
  have hhalf : -(rowNu p j / 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hν two_ne_zero)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hratio).resolve_left hhalf)

/-- Negative-discriminant branch of the multi-trait fixed-point trichotomy: if $\xi_{nj} < 0$,
no nontrivial fixed point $(x, \Theta)$ with $x \neq 0$ exists. -/
theorem nontrivial_fixedPoint_trichotomy_neg {n : ℕ} {p : MultiTraitParams n} (hc : 0 < p.c₀)
    {j : Fin n} (hν : rowNu p j ≠ 0) (hξ : rowDiscriminant p j < 0) :
    ¬∃ s : ℝ × (Fin n → ℝ), s.1 ≠ 0 ∧ multiTraitStep p s = s := by
  rintro ⟨⟨x, Θ⟩, hx, hfix⟩
  have hell := nontrivial_fixedPoint_ellipsoid hc hx hfix hν
  have hnonneg :
      0 ≤ ∑ i : Fin n, (1 / (p.w i) ^ 2) * (Θ i + rowRatio p j i / rowNu p j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  linarith

/-- Zero-discriminant branch of the multi-trait fixed-point trichotomy: if $\xi_{nj} = 0$,
any nontrivial fixed point $(x, \Theta)$ with $x \neq 0$ has unique trait vector
$\theta_i = -\tilde{\mu}_{ji}/\nu_j$ and population $x = x_*(\Theta)$. -/
theorem nontrivial_fixedPoint_trichotomy_zero {n : ℕ} {p : MultiTraitParams n} (hc : 0 < p.c₀)
    (hw : ∀ i, p.w i ≠ 0) {j : Fin n} (hν : rowNu p j ≠ 0)
    (hξ : rowDiscriminant p j = 0) {s : ℝ × (Fin n → ℝ)} (hs : s.1 ≠ 0)
    (hfix : multiTraitStep p s = s) :
    (∀ i : Fin n, s.2 i = -rowRatio p j i / rowNu p j) ∧ s.1 = multiTraitEquilX p s.2 := by
  rcases s with ⟨x, Θ⟩
  have hell := nontrivial_fixedPoint_ellipsoid hc hs hfix hν
  rw [hξ] at hell
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (by positivity) (sq_nonneg (Θ i + rowRatio p j i / rowNu p j))).mp hell
  refine ⟨fun i ↦ ?_, nontrivial_fixedPoint_equilX hc hs hfix⟩
  have hi := hall_zero i (Finset.mem_univ i)
  have hwpos : 1 / (p.w i) ^ 2 ≠ 0 := one_div_ne_zero (pow_ne_zero 2 (hw i))
  have hsq0 : (Θ i + rowRatio p j i / rowNu p j) ^ 2 = 0 :=
    (mul_eq_zero.mp hi).resolve_left hwpos
  have hlin0 : Θ i + rowRatio p j i / rowNu p j = 0 := sq_eq_zero_iff.mp hsq0
  linarith [neg_div (rowNu p j) (rowRatio p j i)]

/-- Positive-discriminant branch of the multi-trait fixed-point trichotomy: if $0 < \xi_{nj}$,
any nontrivial fixed point $(x, \Theta)$ with $x \neq 0$ satisfies $x = x_*(\Theta)$ and lies
on the ellipsoid $\sum_{i=1}^n w_i^{-2}(\theta_i + \tilde{\mu}_{ji}/\nu_j)^2 = \xi_{nj}$. -/
theorem nontrivial_fixedPoint_trichotomy_pos {n : ℕ} {p : MultiTraitParams n} (hc : 0 < p.c₀)
    {j : Fin n} (hν : rowNu p j ≠ 0) {s : ℝ × (Fin n → ℝ)} (hs : s.1 ≠ 0)
    (hfix : multiTraitStep p s = s) :
    s.1 = multiTraitEquilX p s.2 ∧
      ∑ i : Fin n, (1 / (p.w i) ^ 2) * (s.2 i + rowRatio p j i / rowNu p j) ^ 2 =
        rowDiscriminant p j :=
  ⟨nontrivial_fixedPoint_equilX hc hs hfix,
    nontrivial_fixedPoint_ellipsoid hc hs hfix hν⟩

/-- Rank-one converse: when every row of $\Sigma$ is a scalar multiple of row $j$, any trait
vector $\Theta$ satisfying the ellipsoid equation produces a fixed point
$(x_*(\Theta), \Theta)$ of `multiTraitStep p` (which is nontrivial whenever
$x_*(\Theta) \neq 0$). -/
theorem nontrivial_fixedPoint_of_rankOne_row {n : ℕ} {p : MultiTraitParams n} (hb : 0 < p.b₀)
    (hc : 0 < p.c₀) {j : Fin n} (hdiag : p.«Σ» j j ≠ 0) (hν : rowNu p j ≠ 0)
    (hrank : ∀ r c : Fin n, p.«Σ» r c = (p.«Σ» r j / p.«Σ» j j) * p.«Σ» j c)
    {Θ : Fin n → ℝ}
    (hell : ∑ i : Fin n, (1 / (p.w i) ^ 2) * (Θ i + rowRatio p j i / rowNu p j) ^ 2 =
      rowDiscriminant p j) :
    multiTraitStep p (multiTraitEquilX p Θ, Θ) = (multiTraitEquilX p Θ, Θ) := by
  have hG1 : multiTraitG p (multiTraitEquilX p Θ) Θ = 1 :=
    (multiTraitG_eq_one_iff hb hc (multiTraitEquilX p Θ) Θ).mpr rfl
  have hratio0 :
      ∑ i : Fin n, rowRatio p j i * multiTraitScoreG p (multiTraitEquilX p Θ) Θ i = 0 := by
    rw [rowRatio_dot_scoreG_eq_completing_square p hc Θ j hν, hell, sub_self, mul_zero]
  have hrow0 : ∑ i : Fin n, p.«Σ» j i * multiTraitScoreG p (multiTraitEquilX p Θ) Θ i = 0 := by
    have hmul := congrArg (· * p.«Σ» j j) hratio0
    rw [Finset.sum_mul, zero_mul] at hmul
    have hterm : ∀ i : Fin n,
        rowRatio p j i * multiTraitScoreG p (multiTraitEquilX p Θ) Θ i * p.«Σ» j j =
          p.«Σ» j i * multiTraitScoreG p (multiTraitEquilX p Θ) Θ i := fun i ↦ by
      rw [rowRatio_apply, mul_right_comm, div_mul_cancel₀ _ hdiag]
    rwa [Finset.sum_congr rfl fun i _ ↦ hterm i] at hmul
  have hmulVec0 : p.«Σ».mulVec (multiTraitScoreG p (multiTraitEquilX p Θ) Θ) = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hterm : ∀ c : Fin n,
        p.«Σ» r c * multiTraitScoreG p (multiTraitEquilX p Θ) Θ c =
          (p.«Σ» r j / p.«Σ» j j) *
            (p.«Σ» j c * multiTraitScoreG p (multiTraitEquilX p Θ) Θ c) := fun c ↦ by
      rw [hrank r c, mul_assoc]
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c, ← Finset.mul_sum, hrow0, mul_zero]
  simp only [multiTraitStep_apply, hG1, mul_one, hmulVec0, add_zero]

/-- Zero-discriminant existence and uniqueness in Proposition 3.7 (`Paper1_edited.tex:600`):
when $\mathrm{rank}(\Sigma) = 1$ (every row is a scalar multiple of row $j$ with
$\sigma_{jj} \neq 0$, $\nu_j \neq 0$) and $\xi_{nj} = 0$, the unique nontrivial fixed point of
`multiTraitStep p` is $(x_*(\Theta_*), \Theta_*)$ with $\theta_{*i} = -\tilde{\mu}_{ji}/\nu_j$
and $x_*(\Theta_*) < 0$ (hence $x_*(\Theta_*) \neq 0$). -/
theorem nontrivial_fixedPoint_zero_iff_of_rankOne {n : ℕ} {p : MultiTraitParams n}
    (hb : 0 < p.b₀) (hc : 0 < p.c₀) (hw : ∀ i, p.w i ≠ 0) {j : Fin n}
    (hdiag : p.«Σ» j j ≠ 0) (hν : rowNu p j ≠ 0) (hξ : rowDiscriminant p j = 0)
    (hrank : ∀ r c : Fin n, p.«Σ» r c = (p.«Σ» r j / p.«Σ» j j) * p.«Σ» j c) :
    let ΘStar : Fin n → ℝ := fun i ↦ -rowRatio p j i / rowNu p j
    multiTraitEquilX p ΘStar < 0 ∧
      multiTraitEquilX p ΘStar ≠ 0 ∧
      ∀ s : ℝ × (Fin n → ℝ),
        (s.1 ≠ 0 ∧ multiTraitStep p s = s) ↔ s = (multiTraitEquilX p ΘStar, ΘStar) := by
  dsimp only
  set ΘStar : Fin n → ℝ := fun i ↦ -rowRatio p j i / rowNu p j
  set Ssum : ℝ := ∑ i : Fin n, (rowRatio p j i) ^ 2 / (p.w i) ^ 2
  have hS_pos : 0 < Ssum := by
    have hj : 0 < (rowRatio p j j) ^ 2 / (p.w j) ^ 2 := by
      rw [rowRatio_apply, div_self hdiag, one_pow]
      exact div_pos one_pos (sq_pos_of_ne_zero (hw j))
    exact lt_of_lt_of_le hj
      (Finset.single_le_sum (f := fun i ↦ (rowRatio p j i) ^ 2 / (p.w i) ^ 2)
        (fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j))
  have hlog : Real.log p.b₀ = -(1 / (2 * (rowNu p j) ^ 2)) * Ssum := by
    have h0 := hξ
    rw [rowDiscriminant_apply] at h0
    have hhalf : (1 / (rowNu p j) ^ 2) * Ssum = 2 * ((1 / (2 * (rowNu p j) ^ 2)) * Ssum) := by
      ring
    change (1 / (rowNu p j) ^ 2) * Ssum + 2 * Real.log p.b₀ = 0 at h0
    linarith
  have hsum_sq : ∑ i : Fin n, (ΘStar i) ^ 2 / (2 * (p.w i) ^ 2) =
      (1 / (2 * (rowNu p j) ^ 2)) * Ssum := by
    have hterm : ∀ i : Fin n,
        (ΘStar i) ^ 2 / (2 * (p.w i) ^ 2) =
          (1 / (2 * (rowNu p j) ^ 2)) * ((rowRatio p j i) ^ 2 / (p.w i) ^ 2) := by
      intro i
      simp only [ΘStar]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]
  have hx_neg : multiTraitEquilX p ΘStar < 0 := by
    rw [multiTraitEquilX_apply, hlog, hsum_sq]
    refine div_neg_of_neg_of_pos ?_ (multiTraitComp_pos hc ΘStar)
    have hnum : -(1 / (2 * (rowNu p j) ^ 2)) * Ssum - (1 / (2 * (rowNu p j) ^ 2)) * Ssum =
        -(Ssum / (rowNu p j) ^ 2) := by ring
    rw [hnum]
    exact neg_neg_iff_pos.mpr (div_pos hS_pos (sq_pos_of_ne_zero hν))
  have hx_ne : multiTraitEquilX p ΘStar ≠ 0 := hx_neg.ne
  refine ⟨hx_neg, hx_ne, fun ⟨x, Θ⟩ ↦ ?_⟩
  constructor
  · rintro ⟨hx, hfix⟩
    obtain ⟨hcoords, hx_eq⟩ := nontrivial_fixedPoint_trichotomy_zero hc hw hν hξ hx hfix
    have hΘ : Θ = ΘStar := funext hcoords
    have hx' : x = multiTraitEquilX p ΘStar := hΘ ▸ hx_eq
    exact Prod.ext hx' hΘ
  · intro heq
    cases heq
    refine ⟨hx_ne, nontrivial_fixedPoint_of_rankOne_row hb hc hdiag hν hrank ?_⟩
    have hterm0 : ∀ i : Fin n,
        (1 / (p.w i) ^ 2) * (ΘStar i + rowRatio p j i / rowNu p j) ^ 2 = 0 := by
      intro i
      simp [ΘStar, neg_div]
    rw [Finset.sum_eq_zero fun i _ ↦ hterm0 i, hξ]

end GeneralFixedPoints

section TwoTraitSpecialization

/-- Two-trait cross-sensitivity ratio $\mu_1 = \sigma_{21} / \sigma_{22}$. -/
@[expose] noncomputable def twoTraitMu1 (p : MultiTraitParams 2) : ℝ :=
  p.«Σ» 1 0 / p.«Σ» 1 1

/-- Definitional unfolding of `twoTraitMu1`. -/
lemma twoTraitMu1_def (p : MultiTraitParams 2) : twoTraitMu1 p = p.«Σ» 1 0 / p.«Σ» 1 1 := rfl

/-- Evaluation lemma for `twoTraitMu1`. -/
@[simp]
lemma twoTraitMu1_apply (p : MultiTraitParams 2) : twoTraitMu1 p = p.«Σ» 1 0 / p.«Σ» 1 1 := rfl

/-- Two-trait cross-sensitivity ratio $\mu_2 = \sigma_{12} / \sigma_{11}$. -/
@[expose] noncomputable def twoTraitMu2 (p : MultiTraitParams 2) : ℝ :=
  p.«Σ» 0 1 / p.«Σ» 0 0

/-- Definitional unfolding of `twoTraitMu2`. -/
lemma twoTraitMu2_def (p : MultiTraitParams 2) : twoTraitMu2 p = p.«Σ» 0 1 / p.«Σ» 0 0 := rfl

/-- Evaluation lemma for `twoTraitMu2`. -/
@[simp]
lemma twoTraitMu2_apply (p : MultiTraitParams 2) : twoTraitMu2 p = p.«Σ» 0 1 / p.«Σ» 0 0 := rfl

/-- Row-1 weighted sensitivity $\nu = \kappa_1 + \mu_2 \kappa_2$ in the two-trait model. -/
@[expose] noncomputable def twoTraitNu (p : MultiTraitParams 2) : ℝ :=
  p.κ 0 + twoTraitMu2 p * p.κ 1

/-- Definitional unfolding of `twoTraitNu`. -/
lemma twoTraitNu_def (p : MultiTraitParams 2) : twoTraitNu p = p.κ 0 + twoTraitMu2 p * p.κ 1 := rfl

/-- Evaluation lemma for `twoTraitNu`. -/
@[simp] lemma twoTraitNu_apply (p : MultiTraitParams 2) :
    twoTraitNu p = p.κ 0 + twoTraitMu2 p * p.κ 1 := rfl

/-- Two-trait discriminant $\xi_2 = \nu^{-2}(w_1^{-2} + \mu_2^2 w_2^{-2}) + 2 \ln(b_0)$. -/
@[expose] noncomputable def twoTraitDiscriminant (p : MultiTraitParams 2) : ℝ :=
  (1 / (twoTraitNu p) ^ 2) * (1 / (p.w 0) ^ 2 + (twoTraitMu2 p) ^ 2 / (p.w 1) ^ 2) +
    2 * Real.log p.b₀

/-- Definitional unfolding of `twoTraitDiscriminant`. -/
lemma twoTraitDiscriminant_def (p : MultiTraitParams 2) :
    twoTraitDiscriminant p =
      (1 / (twoTraitNu p) ^ 2) * (1 / (p.w 0) ^ 2 + (twoTraitMu2 p) ^ 2 / (p.w 1) ^ 2) +
        2 * Real.log p.b₀ := rfl

/-- Evaluation lemma for `twoTraitDiscriminant`. -/
@[simp] lemma twoTraitDiscriminant_apply (p : MultiTraitParams 2) :
    twoTraitDiscriminant p =
      (1 / (twoTraitNu p) ^ 2) * (1 / (p.w 0) ^ 2 + (twoTraitMu2 p) ^ 2 / (p.w 1) ^ 2) +
        2 * Real.log p.b₀ := rfl

/-- First semi-axis $a = |w_1|\sqrt{\xi_2}$ of the two-trait equilibrium ellipse. -/
@[expose] noncomputable def twoTraitSemiAxisA (p : MultiTraitParams 2) : ℝ :=
  |p.w 0| * Real.sqrt (twoTraitDiscriminant p)

/-- Definitional unfolding of `twoTraitSemiAxisA`. -/
lemma twoTraitSemiAxisA_def (p : MultiTraitParams 2) :
    twoTraitSemiAxisA p = |p.w 0| * Real.sqrt (twoTraitDiscriminant p) := rfl

/-- Evaluation lemma for `twoTraitSemiAxisA`. -/
@[simp] lemma twoTraitSemiAxisA_apply (p : MultiTraitParams 2) :
    twoTraitSemiAxisA p = |p.w 0| * Real.sqrt (twoTraitDiscriminant p) := rfl

/-- Second semi-axis $b = |w_2|\sqrt{\xi_2}$ of the two-trait equilibrium ellipse. -/
@[expose] noncomputable def twoTraitSemiAxisB (p : MultiTraitParams 2) : ℝ :=
  |p.w 1| * Real.sqrt (twoTraitDiscriminant p)

/-- Definitional unfolding of `twoTraitSemiAxisB`. -/
lemma twoTraitSemiAxisB_def (p : MultiTraitParams 2) :
    twoTraitSemiAxisB p = |p.w 1| * Real.sqrt (twoTraitDiscriminant p) := rfl

/-- Evaluation lemma for `twoTraitSemiAxisB`. -/
@[simp] lemma twoTraitSemiAxisB_apply (p : MultiTraitParams 2) :
    twoTraitSemiAxisB p = |p.w 1| * Real.sqrt (twoTraitDiscriminant p) := rfl

/-- Determinant vanishing for a $2 \times 2$ matrix $\Sigma$ with nonzero diagonal entries:
$\det \Sigma = 0 \iff \sigma_{11}\sigma_{22} = \sigma_{12}\sigma_{21}$. -/
theorem twoTrait_det_eq_zero_iff_cross_mul (p : MultiTraitParams 2) :
    (p.«Σ»).det = 0 ↔ p.«Σ» 0 0 * p.«Σ» 1 1 = p.«Σ» 0 1 * p.«Σ» 1 0 := by
  rw [Matrix.det_fin_two, sub_eq_zero]

/-- Determinant vanishing for a $2 \times 2$ matrix $\Sigma$ with $\sigma_{11}, \sigma_{22} \neq 0$
is equivalent to $\mu_1 \mu_2 = 1$. -/
theorem twoTrait_det_eq_zero_iff_mu_prod {p : MultiTraitParams 2} (h00 : p.«Σ» 0 0 ≠ 0)
    (h11 : p.«Σ» 1 1 ≠ 0) :
    (p.«Σ»).det = 0 ↔ twoTraitMu1 p * twoTraitMu2 p = 1 := by
  rw [twoTrait_det_eq_zero_iff_cross_mul, twoTraitMu1_apply, twoTraitMu2_apply]
  constructor
  · intro h
    calc
      (p.«Σ» 1 0 / p.«Σ» 1 1) * (p.«Σ» 0 1 / p.«Σ» 0 0) =
          (p.«Σ» 0 1 * p.«Σ» 1 0) / (p.«Σ» 0 0 * p.«Σ» 1 1) := by ring
      _ = (p.«Σ» 0 0 * p.«Σ» 1 1) / (p.«Σ» 0 0 * p.«Σ» 1 1) := by rw [← h]
      _ = 1 := div_self (mul_ne_zero h00 h11)
  · intro h
    have hmul := congrArg (· * (p.«Σ» 0 0 * p.«Σ» 1 1)) h
    field_simp [h00, h11] at hmul
    linarith

private lemma rowNu_zero_eq_twoTraitNu {p : MultiTraitParams 2} (h00 : p.«Σ» 0 0 ≠ 0) :
    rowNu p 0 = twoTraitNu p := by
  rw [rowNu_apply, Fin.sum_univ_two, rowRatio_apply, rowRatio_apply, div_self h00, one_mul,
    twoTraitNu_apply, twoTraitMu2_apply]

private lemma rowDiscriminant_zero_eq_twoTraitDiscriminant {p : MultiTraitParams 2}
    (h00 : p.«Σ» 0 0 ≠ 0) :
    rowDiscriminant p 0 = twoTraitDiscriminant p := by
  rw [rowDiscriminant_apply, Fin.sum_univ_two, rowRatio_apply, rowRatio_apply, div_self h00,
    one_pow, rowNu_zero_eq_twoTraitNu h00, twoTraitDiscriminant_apply, twoTraitMu2_apply]

private lemma twoTrait_rankOne_row_zero {p : MultiTraitParams 2} (h00 : p.«Σ» 0 0 ≠ 0)
    (hdet : (p.«Σ»).det = 0) (r c : Fin 2) :
    p.«Σ» r c = (p.«Σ» r 0 / p.«Σ» 0 0) * p.«Σ» 0 c := by
  have hcross : p.«Σ» 0 0 * p.«Σ» 1 1 = p.«Σ» 0 1 * p.«Σ» 1 0 :=
    (twoTrait_det_eq_zero_iff_cross_mul p).mp hdet
  fin_cases r <;> fin_cases c
  · simp [div_mul_cancel₀ _ h00]
  · simp [div_self h00]
  · simp [div_mul_cancel₀ _ h00]
  · simp only [Fin.mk_one]
    calc
      p.«Σ» 1 1 = (p.«Σ» 0 0 * p.«Σ» 1 1) / p.«Σ» 0 0 := (mul_div_cancel_left₀ _ h00).symm
      _ = (p.«Σ» 0 1 * p.«Σ» 1 0) / p.«Σ» 0 0 := by rw [hcross]
      _ = (p.«Σ» 1 0 / p.«Σ» 0 0) * p.«Σ» 0 1 := by ring

/-- Negative-discriminant branch in two traits: when $\xi_2 < 0$, no nontrivial fixed point
exists. -/
theorem twoTrait_trichotomy_neg {p : MultiTraitParams 2} (hc : 0 < p.c₀)
    (h00 : p.«Σ» 0 0 ≠ 0) (hν : twoTraitNu p ≠ 0)
    (hξ : twoTraitDiscriminant p < 0) :
    ¬∃ s : ℝ × (Fin 2 → ℝ), s.1 ≠ 0 ∧ multiTraitStep p s = s := by
  have hν0 : rowNu p 0 ≠ 0 := by rwa [rowNu_zero_eq_twoTraitNu h00]
  have hξ0 : rowDiscriminant p 0 < 0 := by rwa [rowDiscriminant_zero_eq_twoTraitDiscriminant h00]
  exact nontrivial_fixedPoint_trichotomy_neg hc hν0 hξ0

/-- Zero-discriminant branch in two traits: when $\xi_2 = 0$, any nontrivial fixed point has
unique trait coordinates $(-1/\nu, -\mu_2/\nu)$ and density $x_*(\Theta)$. -/
theorem twoTrait_trichotomy_zero {p : MultiTraitParams 2} (hc : 0 < p.c₀) (hw0 : p.w 0 ≠ 0)
    (hw1 : p.w 1 ≠ 0) (h00 : p.«Σ» 0 0 ≠ 0) (hν : twoTraitNu p ≠ 0)
    (hξ : twoTraitDiscriminant p = 0) {s : ℝ × (Fin 2 → ℝ)} (hs : s.1 ≠ 0)
    (hfix : multiTraitStep p s = s) :
    s.2 0 = -1 / twoTraitNu p ∧ s.2 1 = -twoTraitMu2 p / twoTraitNu p ∧
      s.1 = multiTraitEquilX p s.2 := by
  have hw : ∀ i : Fin 2, p.w i ≠ 0 := fun i ↦ by fin_cases i <;> assumption
  have hν0 : rowNu p 0 ≠ 0 := by rwa [rowNu_zero_eq_twoTraitNu h00]
  have hξ0 : rowDiscriminant p 0 = 0 := by rwa [rowDiscriminant_zero_eq_twoTraitDiscriminant h00]
  obtain ⟨hcoords, hx⟩ := nontrivial_fixedPoint_trichotomy_zero hc hw hν0 hξ0 hs hfix
  refine ⟨?_, ?_, hx⟩
  · simpa [rowRatio_apply, div_self h00, rowNu_zero_eq_twoTraitNu h00] using hcoords 0
  · have h1 := hcoords 1
    rw [rowRatio_apply, rowNu_zero_eq_twoTraitNu h00] at h1
    rwa [twoTraitMu2_apply]

/-- Zero-discriminant existence and uniqueness in Corollary 3.8 (`Paper1_edited.tex:649`):
when $\sigma_{11} \neq 0$, $\det \Sigma = 0$, $\nu \neq 0$, and $\xi_2 = 0$, the unique
nontrivial fixed point of the two-trait system (Equation (3.12)) is $(x_*(\Theta_*), \Theta_*)$
with $\Theta_* = (-1/\nu, -\mu_2/\nu)$ and $x_*(\Theta_*) < 0$ (hence $x_*(\Theta_*) \neq 0$). -/
theorem twoTrait_fixedPoint_zero_iff {p : MultiTraitParams 2} (hb : 0 < p.b₀) (hc : 0 < p.c₀)
    (hw0 : p.w 0 ≠ 0) (hw1 : p.w 1 ≠ 0) (h00 : p.«Σ» 0 0 ≠ 0) (hdet : (p.«Σ»).det = 0)
    (hν : twoTraitNu p ≠ 0) (hξ : twoTraitDiscriminant p = 0) :
    let ΘStar : Fin 2 → ℝ := fun i ↦
      if i = 0 then -1 / twoTraitNu p else -twoTraitMu2 p / twoTraitNu p
    multiTraitEquilX p ΘStar < 0 ∧
      multiTraitEquilX p ΘStar ≠ 0 ∧
      ∀ s : ℝ × (Fin 2 → ℝ),
        (s.1 ≠ 0 ∧ multiTraitStep p s = s) ↔ s = (multiTraitEquilX p ΘStar, ΘStar) := by
  dsimp only
  have hw : ∀ i : Fin 2, p.w i ≠ 0 := fun i ↦ by fin_cases i <;> assumption
  have hν0 : rowNu p 0 ≠ 0 := by rwa [rowNu_zero_eq_twoTraitNu h00]
  have hξ0 : rowDiscriminant p 0 = 0 := by rwa [rowDiscriminant_zero_eq_twoTraitDiscriminant h00]
  have hmain := nontrivial_fixedPoint_zero_iff_of_rankOne hb hc hw h00 hν0 hξ0
    (twoTrait_rankOne_row_zero h00 hdet)
  have hΘ_eq : (fun i : Fin 2 ↦ -rowRatio p 0 i / rowNu p 0) =
      fun i : Fin 2 ↦ if i = 0 then -1 / twoTraitNu p else -twoTraitMu2 p / twoTraitNu p := by
    rw [rowNu_zero_eq_twoTraitNu h00]
    ext i
    fin_cases i
    · simp [rowRatio_apply, div_self h00]
    · simp [rowRatio_apply, twoTraitMu2_apply]
  simpa only [hΘ_eq] using hmain

/-- Positive-discriminant ellipse characterization in two traits: when $0 < \xi_2$,
$\det \Sigma = 0$, and $x_*(\Theta) \neq 0$, $(x_*(\Theta), \Theta)$ is a fixed point if and only
if $\Theta$ lies on the ellipse $(\theta_1 + 1/\nu)^2 / a^2 + (\theta_2 + \mu_2/\nu)^2 / b^2 = 1$.
-/
theorem twoTrait_trichotomy_pos {p : MultiTraitParams 2} (hb : 0 < p.b₀) (hc : 0 < p.c₀)
    (hw0 : p.w 0 ≠ 0) (hw1 : p.w 1 ≠ 0) (h00 : p.«Σ» 0 0 ≠ 0) (hdet : (p.«Σ»).det = 0)
    (hν : twoTraitNu p ≠ 0) (hξ : 0 < twoTraitDiscriminant p) (Θ : Fin 2 → ℝ) :
    multiTraitStep p (multiTraitEquilX p Θ, Θ) = (multiTraitEquilX p Θ, Θ) ↔
      (Θ 0 + 1 / twoTraitNu p) ^ 2 / (twoTraitSemiAxisA p) ^ 2 +
        (Θ 1 + twoTraitMu2 p / twoTraitNu p) ^ 2 / (twoTraitSemiAxisB p) ^ 2 = 1 := by
  have hν0 : rowNu p 0 ≠ 0 := by rwa [rowNu_zero_eq_twoTraitNu h00]
  have hξ0 : rowDiscriminant p 0 = twoTraitDiscriminant p :=
    rowDiscriminant_zero_eq_twoTraitDiscriminant h00
  have ha2 : (twoTraitSemiAxisA p) ^ 2 = (p.w 0) ^ 2 * twoTraitDiscriminant p := by
    rw [twoTraitSemiAxisA_apply, mul_pow, sq_abs, Real.sq_sqrt hξ.le]
  have hb2 : (twoTraitSemiAxisB p) ^ 2 = (p.w 1) ^ 2 * twoTraitDiscriminant p := by
    rw [twoTraitSemiAxisB_apply, mul_pow, sq_abs, Real.sq_sqrt hξ.le]
  have hξne : twoTraitDiscriminant p ≠ 0 := hξ.ne'
  have hell_iff :
      (∑ i : Fin 2, (1 / (p.w i) ^ 2) * (Θ i + rowRatio p 0 i / rowNu p 0) ^ 2 =
        rowDiscriminant p 0) ↔
      (Θ 0 + 1 / twoTraitNu p) ^ 2 / (twoTraitSemiAxisA p) ^ 2 +
        (Θ 1 + twoTraitMu2 p / twoTraitNu p) ^ 2 / (twoTraitSemiAxisB p) ^ 2 = 1 := by
    rw [Fin.sum_univ_two, hξ0, ha2, hb2]
    simp only [rowRatio_apply, div_self h00, rowNu_zero_eq_twoTraitNu h00, twoTraitMu2_apply]
    constructor
    · intro h
      have hdiv := congrArg (· / twoTraitDiscriminant p) h
      rw [div_self hξne] at hdiv
      calc
        (Θ 0 + 1 / twoTraitNu p) ^ 2 / ((p.w 0) ^ 2 * twoTraitDiscriminant p) +
            (Θ 1 + (p.«Σ» 0 1 / p.«Σ» 0 0) / twoTraitNu p) ^ 2 /
              ((p.w 1) ^ 2 * twoTraitDiscriminant p) =
            (1 / (p.w 0) ^ 2 * (Θ 0 + 1 / twoTraitNu p) ^ 2 +
              1 / (p.w 1) ^ 2 * (Θ 1 + (p.«Σ» 0 1 / p.«Σ» 0 0) / twoTraitNu p) ^ 2) /
              twoTraitDiscriminant p := by
          field_simp [hw0, hw1, hξne]
        _ = 1 := hdiv
    · intro h
      have hmul := congrArg (· * twoTraitDiscriminant p) h
      rw [one_mul] at hmul
      calc
        1 / (p.w 0) ^ 2 * (Θ 0 + 1 / twoTraitNu p) ^ 2 +
            1 / (p.w 1) ^ 2 * (Θ 1 + (p.«Σ» 0 1 / p.«Σ» 0 0) / twoTraitNu p) ^ 2 =
            ((Θ 0 + 1 / twoTraitNu p) ^ 2 / ((p.w 0) ^ 2 * twoTraitDiscriminant p) +
              (Θ 1 + (p.«Σ» 0 1 / p.«Σ» 0 0) / twoTraitNu p) ^ 2 /
                ((p.w 1) ^ 2 * twoTraitDiscriminant p)) * twoTraitDiscriminant p := by
          field_simp [hw0, hw1, hξne]
        _ = twoTraitDiscriminant p := hmul
  rw [← hell_iff]
  refine ⟨fun hfix ↦ ?_, fun hell ↦
    nontrivial_fixedPoint_of_rankOne_row hb hc h00 hν0 (twoTrait_rankOne_row_zero h00 hdet) hell⟩
  have hmulVec0 : p.«Σ».mulVec (multiTraitScoreG p (multiTraitEquilX p Θ) Θ) = 0 :=
    add_eq_left.mp (congrArg Prod.snd hfix)
  have hrow0 : ∑ i : Fin 2, p.«Σ» 0 i * multiTraitScoreG p (multiTraitEquilX p Θ) Θ i = 0 :=
    congrFun hmulVec0 0
  have hratio0 :
      ∑ i : Fin 2, rowRatio p 0 i * multiTraitScoreG p (multiTraitEquilX p Θ) Θ i = 0 := by
    have hdiv :
        (∑ i : Fin 2, p.«Σ» 0 i * multiTraitScoreG p (multiTraitEquilX p Θ) Θ i) /
          p.«Σ» 0 0 = 0 := by
      rw [hrow0, zero_div]
    simpa only [Finset.sum_div, rowRatio_apply, div_mul_eq_mul_div] using hdiv
  rw [rowRatio_dot_scoreG_eq_completing_square p hc Θ 0 hν0] at hratio0
  have hhalf : -(rowNu p 0 / 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hν0 two_ne_zero)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hratio0).resolve_left hhalf)

/-- Row-1 vs row-2 ellipse invariance in Appendix C: when $\sigma_{11}, \sigma_{22} \neq 0$,
$\det \Sigma = 0$, and $\nu \neq 0$, the row-2 weighted sensitivity
$\nu_* = \mu_1 \kappa_1 + \kappa_2$, discriminant
$\xi_* = \nu_*^{-2}(\mu_1^2 w_1^{-2} + w_2^{-2}) + 2\ln(b_0)$, center
$(-\mu_1/\nu_*, -1/\nu_*)$, and semi-axes $(|w_1|\sqrt{\xi_*}, |w_2|\sqrt{\xi_*})$ coincide
with their row-1 counterparts. -/
theorem twoTrait_row1_row2_ellipse_invariance {p : MultiTraitParams 2} (h00 : p.«Σ» 0 0 ≠ 0)
    (h11 : p.«Σ» 1 1 ≠ 0) (hdet : (p.«Σ»).det = 0) (hν : twoTraitNu p ≠ 0) :
    let νStar := twoTraitMu1 p * p.κ 0 + p.κ 1
    let ξStar := (1 / νStar ^ 2) * ((twoTraitMu1 p) ^ 2 / (p.w 0) ^ 2 + 1 / (p.w 1) ^ 2) +
      2 * Real.log p.b₀
    twoTraitNu p = twoTraitMu2 p * νStar ∧
      (-1 / twoTraitNu p = -twoTraitMu1 p / νStar ∧
        -twoTraitMu2 p / twoTraitNu p = -1 / νStar) ∧
      twoTraitDiscriminant p = ξStar ∧
      twoTraitSemiAxisA p = |p.w 0| * Real.sqrt ξStar ∧
      twoTraitSemiAxisB p = |p.w 1| * Real.sqrt ξStar := by
  intro νStar ξStar
  have hprod : twoTraitMu1 p * twoTraitMu2 p = 1 :=
    (twoTrait_det_eq_zero_iff_mu_prod h00 h11).mp hdet
  have hμ1 : twoTraitMu1 p ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hμ2 : twoTraitMu2 p ≠ 0 := right_ne_zero_of_mul_eq_one hprod
  have hν_eq : twoTraitNu p = twoTraitMu2 p * νStar := by
    calc
      twoTraitNu p = p.κ 0 + twoTraitMu2 p * p.κ 1 := rfl
      _ = (twoTraitMu1 p * twoTraitMu2 p) * p.κ 0 + twoTraitMu2 p * p.κ 1 := by rw [hprod, one_mul]
      _ = twoTraitMu2 p * νStar := by dsimp [νStar]; ring
  have hνStar : νStar ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hν_eq
    exact hν hν_eq
  have hc1 : -1 / twoTraitNu p = -twoTraitMu1 p / νStar := by
    rw [hν_eq]
    calc
      -1 / (twoTraitMu2 p * νStar) =
          -(twoTraitMu1 p * twoTraitMu2 p) / (twoTraitMu2 p * νStar) := by
        rw [hprod]
      _ = -twoTraitMu1 p / νStar := by field_simp [hμ2, hνStar]
  have hc2 : -twoTraitMu2 p / twoTraitNu p = -1 / νStar := by
    rw [hν_eq]
    field_simp [hμ2, hνStar]
  have hξ_eq : twoTraitDiscriminant p = ξStar := by
    rw [twoTraitDiscriminant_apply, hν_eq]
    dsimp [ξStar]
    congr 1
    calc
      1 / (twoTraitMu2 p * νStar) ^ 2 * (1 / (p.w 0) ^ 2 + (twoTraitMu2 p) ^ 2 / (p.w 1) ^ 2) =
          1 / νStar ^ 2 * ((1 / (twoTraitMu2 p) ^ 2) / (p.w 0) ^ 2 + 1 / (p.w 1) ^ 2) := by
        field_simp [hμ2, hνStar]
      _ = 1 / νStar ^ 2 *
          (((twoTraitMu1 p * twoTraitMu2 p) ^ 2 / (twoTraitMu2 p) ^ 2) / (p.w 0) ^ 2 +
            1 / (p.w 1) ^ 2) := by rw [hprod, one_pow]
      _ = 1 / νStar ^ 2 * ((twoTraitMu1 p) ^ 2 / (p.w 0) ^ 2 + 1 / (p.w 1) ^ 2) := by
        field_simp [hμ2, hνStar]
  refine ⟨hν_eq, ⟨hc1, hc2⟩, hξ_eq, ?_, ?_⟩
  · rw [twoTraitSemiAxisA_apply, hξ_eq]
  · rw [twoTraitSemiAxisB_apply, hξ_eq]

/-- Explicit non-vacuity witness on the two-trait numerical parameter set
$(w_1, w_2) = (4, 1)$, $(\kappa_1, \kappa_2) = (3, 0.5)$, $\Sigma = \begin{pmatrix} 1 & 2 \\ 1 & 2
\end{pmatrix}$, $(u_1, u_2) = (3, 0)$, $b_0 = 10$, $c_0 = 0.1$: $\det \Sigma = 0$, $\nu = 4$,
$0 < \xi_2$, and the top vertex $\Theta_* = (-1/4, -1/2 + \sqrt{\xi_2})$ yields a genuine
positive nontrivial equilibrium $(x_*(\Theta_*), \Theta_*)$ on the ellipse. -/
theorem twoTrait_numerical_example_fixedPoint :
    let p : MultiTraitParams 2 := {
      b₀ := 10
      c₀ := 1 / 10
      w := fun i ↦ if i = 0 then 4 else 1
      κ := fun i ↦ if i = 0 then 3 else 1 / 2
      u := fun i ↦ if i = 0 then 3 else 0
      «Σ» := Matrix.of fun _ j ↦ if j = 0 then 1 else 2
    }
    let ΘStar : Fin 2 → ℝ := fun i ↦
      if i = 0 then -1 / 4 else -1 / 2 + Real.sqrt (twoTraitDiscriminant p)
    (p.«Σ»).det = 0 ∧
      twoTraitNu p = 4 ∧
      0 < twoTraitDiscriminant p ∧
      0 < multiTraitEquilX p ΘStar ∧
      multiTraitStep p (multiTraitEquilX p ΘStar, ΘStar) = (multiTraitEquilX p ΘStar, ΘStar) := by
  intro p ΘStar
  have hdet : (p.«Σ»).det = 0 := by
    rw [Matrix.det_fin_two]
    norm_num [p]
  have hν : twoTraitNu p = 4 := by
    norm_num [twoTraitNu_apply, twoTraitMu2_apply, p]
  have hlog10 : 1 < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hξ_val : twoTraitDiscriminant p = 65 / 256 + 2 * Real.log 10 := by
    norm_num [twoTraitDiscriminant_apply, hν, twoTraitMu2_apply, p]
  have hξ_pos : 0 < twoTraitDiscriminant p := by linarith
  have hsqrt_gt_one : 1 < Real.sqrt (twoTraitDiscriminant p) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hnum_eq :
      Real.log p.b₀ - ∑ i : Fin 2, (ΘStar i) ^ 2 / (2 * (p.w i) ^ 2) =
        (1 / 2) * Real.sqrt (twoTraitDiscriminant p) - 65 / 256 := by
    rw [Fin.sum_univ_two]
    have hsq : (Real.sqrt (twoTraitDiscriminant p)) ^ 2 = twoTraitDiscriminant p :=
      Real.sq_sqrt hξ_pos.le
    have hw0 : p.w 0 = 4 := rfl
    have hw1 : p.w 1 = 1 := rfl
    have hb0 : p.b₀ = 10 := rfl
    have h0 : ΘStar 0 = -1 / 4 := rfl
    have h1 : ΘStar 1 = -1 / 2 + Real.sqrt (twoTraitDiscriminant p) := rfl
    rw [hw0, hw1, hb0, h0, h1]
    have hcalc :
        Real.log 10 - ((-1 / 4 : ℝ) ^ 2 / (2 * 4 ^ 2) +
          (-1 / 2 + Real.sqrt (twoTraitDiscriminant p)) ^ 2 / (2 * 1 ^ 2)) =
        Real.log 10 - 65 / 512 - (1 / 2) * (Real.sqrt (twoTraitDiscriminant p)) ^ 2 +
          (1 / 2) * Real.sqrt (twoTraitDiscriminant p) := by
      ring
    rw [hcalc, hsq, hξ_val]
    ring
  have hx_pos : 0 < multiTraitEquilX p ΘStar := by
    rw [multiTraitEquilX_apply, hnum_eq]
    exact div_pos (by linarith) (multiTraitComp_pos (by norm_num [p]) ΘStar)
  have hell :
      (ΘStar 0 + 1 / twoTraitNu p) ^ 2 / (twoTraitSemiAxisA p) ^ 2 +
        (ΘStar 1 + twoTraitMu2 p / twoTraitNu p) ^ 2 / (twoTraitSemiAxisB p) ^ 2 = 1 := by
    have ha2 : (twoTraitSemiAxisA p) ^ 2 = 16 * twoTraitDiscriminant p := by
      rw [twoTraitSemiAxisA_apply, mul_pow, Real.sq_sqrt hξ_pos.le]
      norm_num [p]
    have hb2 : (twoTraitSemiAxisB p) ^ 2 = twoTraitDiscriminant p := by
      rw [twoTraitSemiAxisB_apply, mul_pow, Real.sq_sqrt hξ_pos.le]
      norm_num [p]
    have hμ2 : twoTraitMu2 p = 2 := by norm_num [twoTraitMu2_apply, p]
    have h0 : ΘStar 0 = -1 / 4 := rfl
    have h1 : ΘStar 1 = -1 / 2 + Real.sqrt (twoTraitDiscriminant p) := rfl
    rw [ha2, hb2, hν, hμ2, h0, h1]
    have hnum0 : (-1 / 4 : ℝ) + 1 / 4 = 0 := by ring
    have hnum1 : (-1 / 2 + Real.sqrt (twoTraitDiscriminant p)) + 2 / 4 =
        Real.sqrt (twoTraitDiscriminant p) := by ring
    rw [hnum0, hnum1, Real.sq_sqrt hξ_pos.le, div_self hξ_pos.ne']
    ring
  have hfix := (twoTrait_trichotomy_pos (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) hdet (by linarith) hξ_pos ΘStar).mpr hell
  exact ⟨hdet, hν, hξ_pos, hx_pos, hfix⟩

/-- Sharpness of the non-degeneracy hypothesis `twoTraitNu p ≠ 0` in Corollary 3.8
(`Paper1_edited.tex:637`): even when $\kappa_1, \kappa_2 > 0$, $\sigma_{11}, \sigma_{22} \neq 0$,
and $\det \Sigma = 0$, taking $\kappa = (1, 1)$ and $\Sigma = \begin{pmatrix} 1 & -1 \\ -1 & 1
\end{pmatrix}$ yields $\nu = 0$ and an entire unbounded line of nontrivial equilibria
$(x_*(t, t), (t, t))$. -/
theorem twoTrait_nu_zero_counterexample :
    let p : MultiTraitParams 2 := {
      b₀ := Real.exp 1
      c₀ := 1
      w := fun _ ↦ 1
      κ := fun _ ↦ 1
      u := fun _ ↦ 0
      «Σ» := Matrix.of fun i j ↦ if i = j then 1 else -1
    }
    0 < p.b₀ ∧ 0 < p.c₀ ∧ p.w 0 ≠ 0 ∧ p.w 1 ≠ 0 ∧ 0 < p.κ 0 ∧ 0 < p.κ 1 ∧
      p.«Σ» 0 0 ≠ 0 ∧ p.«Σ» 1 1 ≠ 0 ∧ (p.«Σ»).det = 0 ∧ twoTraitNu p = 0 ∧
      0 < multiTraitEquilX p (fun _ ↦ 0) ∧
      ∀ t : ℝ, multiTraitStep p (multiTraitEquilX p (fun _ ↦ t), fun _ ↦ t) =
        (multiTraitEquilX p (fun _ ↦ t), fun _ ↦ t) := by
  intro p
  have hb0 : 0 < p.b₀ := Real.exp_pos 1
  have hc0 : 0 < p.c₀ := by norm_num [p]
  have hdet : (p.«Σ»).det = 0 := by
    rw [Matrix.det_fin_two]
    norm_num [p]
  have hν0 : twoTraitNu p = 0 := by
    norm_num [twoTraitNu_apply, twoTraitMu2_apply, p]
  have hx0_pos : 0 < multiTraitEquilX p (fun _ ↦ 0) := by
    simp [multiTraitEquilX_apply, multiTraitComp_apply, p]
  refine ⟨hb0, hc0, by norm_num [p], by norm_num [p], by norm_num [p], by norm_num [p],
    by norm_num [p], by norm_num [p], hdet, hν0, hx0_pos, fun t ↦ ?_⟩
  have hG1 : multiTraitG p (multiTraitEquilX p (fun _ ↦ t)) (fun _ ↦ t) = 1 :=
    (multiTraitG_eq_one_iff hb0 hc0 (multiTraitEquilX p (fun _ ↦ t)) (fun _ ↦ t)).mpr rfl
  have hmulVec0 :
      p.«Σ».mulVec (multiTraitScoreG p (multiTraitEquilX p (fun _ ↦ t)) (fun _ ↦ t)) = 0 := by
    ext i
    fin_cases i <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, multiTraitScoreG_apply,
        Pi.zero_apply, p]
      norm_num
  simp only [multiTraitStep_apply, hG1, mul_one, hmulVec0, add_zero]

end TwoTraitSpecialization

section DiscussionFactorization

/-- Two-trait equilibrium density function
$f(u, v) = (\ln(b_0) - u^2/(2 w_1^2) - v^2/(2 w_2^2)) / (c_0 \exp(-\kappa_1(u - u_1) -
\kappa_2(v - u_2)))$. -/
@[expose] noncomputable def twoTraitEquilDensity (p : MultiTraitParams 2) (u v : ℝ) : ℝ :=
  (Real.log p.b₀ - u ^ 2 / (2 * (p.w 0) ^ 2) - v ^ 2 / (2 * (p.w 1) ^ 2)) /
    (p.c₀ * Real.exp (-p.κ 0 * (u - p.u 0) - p.κ 1 * (v - p.u 1)))

/-- Definitional unfolding of `twoTraitEquilDensity`. -/
lemma twoTraitEquilDensity_def (p : MultiTraitParams 2) (u v : ℝ) :
    twoTraitEquilDensity p u v =
      (Real.log p.b₀ - u ^ 2 / (2 * (p.w 0) ^ 2) - v ^ 2 / (2 * (p.w 1) ^ 2)) /
        (p.c₀ * Real.exp (-p.κ 0 * (u - p.u 0) - p.κ 1 * (v - p.u 1))) := rfl

/-- Evaluation lemma for `twoTraitEquilDensity`. -/
@[simp] lemma twoTraitEquilDensity_apply (p : MultiTraitParams 2) (u v : ℝ) :
    twoTraitEquilDensity p u v =
      (Real.log p.b₀ - u ^ 2 / (2 * (p.w 0) ^ 2) - v ^ 2 / (2 * (p.w 1) ^ 2)) /
        (p.c₀ * Real.exp (-p.κ 0 * (u - p.u 0) - p.κ 1 * (v - p.u 1))) := rfl

/-- Downward-bending paraboloid $f_*(u, v) = \ln(b_0) - u^2/(2 w_1^2) - v^2/(2 w_2^2)$. -/
@[expose] noncomputable def twoTraitParaboloid (p : MultiTraitParams 2) (u v : ℝ) : ℝ :=
  Real.log p.b₀ - u ^ 2 / (2 * (p.w 0) ^ 2) - v ^ 2 / (2 * (p.w 1) ^ 2)

/-- Definitional unfolding of `twoTraitParaboloid`. -/
lemma twoTraitParaboloid_def (p : MultiTraitParams 2) (u v : ℝ) :
    twoTraitParaboloid p u v =
      Real.log p.b₀ - u ^ 2 / (2 * (p.w 0) ^ 2) - v ^ 2 / (2 * (p.w 1) ^ 2) := rfl

/-- Evaluation lemma for `twoTraitParaboloid`. -/
@[simp] lemma twoTraitParaboloid_apply (p : MultiTraitParams 2) (u v : ℝ) :
    twoTraitParaboloid p u v =
      Real.log p.b₀ - u ^ 2 / (2 * (p.w 0) ^ 2) - v ^ 2 / (2 * (p.w 1) ^ 2) := rfl

/-- Agreement of `twoTraitEquilDensity p u v` with `multiTraitEquilX p` evaluated at the trait
vector $(u, v)$. -/
theorem twoTraitEquilDensity_eq_multiTraitEquilX (p : MultiTraitParams 2) (u v : ℝ) :
    twoTraitEquilDensity p u v = multiTraitEquilX p (fun i ↦ if i = 0 then u else v) := by
  rw [twoTraitEquilDensity_apply, multiTraitEquilX_apply, multiTraitComp_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [↓reduceIte, one_ne_zero, sub_sub]
  congr 2
  ring_nf

/-- Exact factorization $f(u, v) = c_0^{-1} f_*(u, v) \exp(\kappa_1(u - u_1) + \kappa_2(v - u_2))$.
-/
theorem twoTraitEquilDensity_eq_factorization (p : MultiTraitParams 2) (u v : ℝ) :
    twoTraitEquilDensity p u v =
      p.c₀⁻¹ * twoTraitParaboloid p u v *
        Real.exp (p.κ 0 * (u - p.u 0) + p.κ 1 * (v - p.u 1)) := by
  rw [twoTraitEquilDensity_apply, twoTraitParaboloid_apply, div_eq_mul_inv, mul_inv,
    ← Real.exp_neg]
  have hexp : -(-p.κ 0 * (u - p.u 0) - p.κ 1 * (v - p.u 1)) =
      p.κ 0 * (u - p.u 0) + p.κ 1 * (v - p.u 1) := by ring
  rw [hexp]; ring

/-- Positivity of the exponential factor
$(u, v) \mapsto \exp(\kappa_1(u - u_1) + \kappa_2(v - u_2))$. -/
theorem twoTraitExpFactor_pos (p : MultiTraitParams 2) (u v : ℝ) :
    0 < Real.exp (p.κ 0 * (u - p.u 0) + p.κ 1 * (v - p.u 1)) :=
  Real.exp_pos (p.κ 0 * (u - p.u 0) + p.κ 1 * (v - p.u 1))

/-- Strict monotonicity of the exponential factor in $u$ when $\kappa_1 > 0$. -/
theorem twoTraitExpFactor_strictMono_left {p : MultiTraitParams 2} (hκ0 : 0 < p.κ 0) (v : ℝ) :
    StrictMono fun u ↦ Real.exp (p.κ 0 * (u - p.u 0) + p.κ 1 * (v - p.u 1)) := by
  intro u₁ u₂ hu; rw [Real.exp_lt_exp]; nlinarith

/-- Strict monotonicity of the exponential factor in $v$ when $\kappa_2 > 0$. -/
theorem twoTraitExpFactor_strictMono_right {p : MultiTraitParams 2} (hκ1 : 0 < p.κ 1) (u : ℝ) :
    StrictMono fun v ↦ Real.exp (p.κ 0 * (u - p.u 0) + p.κ 1 * (v - p.u 1)) := by
  intro v₁ v₂ hv; rw [Real.exp_lt_exp]; nlinarith

/-- Global upper bound $f_*(u, v) \le \ln(b_0)$ attained at $(0, 0)$. -/
theorem twoTraitParaboloid_le_zero_zero (p : MultiTraitParams 2) (u v : ℝ) :
    twoTraitParaboloid p u v ≤ twoTraitParaboloid p 0 0 := by
  have hu : 0 ≤ u ^ 2 / (2 * (p.w 0) ^ 2) := div_nonneg (sq_nonneg u) (by positivity)
  have hv : 0 ≤ v ^ 2 / (2 * (p.w 1) ^ 2) := div_nonneg (sq_nonneg v) (by positivity)
  simp only [twoTraitParaboloid_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero]
  linarith

/-- Strict global maximum of $f_*(u, v)$ at $(0, 0)$ when $w_1, w_2 \neq 0$. -/
theorem twoTraitParaboloid_lt_zero_zero_of_ne {p : MultiTraitParams 2} (hw0 : p.w 0 ≠ 0)
    (hw1 : p.w 1 ≠ 0) {u v : ℝ} (hne : u ≠ 0 ∨ v ≠ 0) :
    twoTraitParaboloid p u v < twoTraitParaboloid p 0 0 := by
  have hu : 0 ≤ u ^ 2 / (2 * (p.w 0) ^ 2) := div_nonneg (sq_nonneg u) (by positivity)
  have hv : 0 ≤ v ^ 2 / (2 * (p.w 1) ^ 2) := div_nonneg (sq_nonneg v) (by positivity)
  simp only [twoTraitParaboloid_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero]
  rcases hne with hu0 | hv0
  · have hpos : 0 < u ^ 2 / (2 * (p.w 0) ^ 2) := div_pos (sq_pos_of_ne_zero hu0) (by positivity)
    linarith
  · have hpos : 0 < v ^ 2 / (2 * (p.w 1) ^ 2) := div_pos (sq_pos_of_ne_zero hv0) (by positivity)
    linarith

/-- Constrained counterexample on a valid Corollary 3.8 equilibrium ellipse
(`Paper1_edited.tex:690-703`): for $b_0 = e^{24/25}$, $c_0 = 1$, $w = (1, 1)$, $\kappa = (4, 1)$,
$u = (0, 0)$, and $\Sigma = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$, $(4/5, 4/5)$ is the
unique constrained maximizer of $f_*$ on the Corollary 3.8 ellipse, yet $(6/5, 0)$ lies on the
same ellipse and gives strictly larger equilibrium density $f(6/5, 0) > f(4/5, 4/5) > 0$. -/
theorem discussion_fstar_maximizer_counterexample :
    let p : MultiTraitParams 2 := {
      b₀ := Real.exp (24 / 25)
      c₀ := 1
      w := fun _ ↦ 1
      κ := fun i ↦ if i = 0 then 4 else 1
      u := fun _ ↦ 0
      «Σ» := Matrix.of fun _ _ ↦ 1
    }
    let onEllipse : ℝ → ℝ → Prop := fun θ₁ θ₂ ↦
      (θ₁ + 1 / twoTraitNu p) ^ 2 / (twoTraitSemiAxisA p) ^ 2 +
        (θ₂ + twoTraitMu2 p / twoTraitNu p) ^ 2 / (twoTraitSemiAxisB p) ^ 2 = 1
    (p.«Σ» 0 0 ≠ 0 ∧ p.«Σ» 1 1 ≠ 0 ∧ (p.«Σ»).det = 0 ∧
        0 < p.κ 0 ∧ 0 < p.κ 1 ∧ twoTraitNu p ≠ 0 ∧ 0 < twoTraitDiscriminant p) ∧
      (onEllipse (4 / 5) (4 / 5) ∧ onEllipse (6 / 5) 0) ∧
      (∀ u v : ℝ, onEllipse u v →
        twoTraitParaboloid p u v ≤ twoTraitParaboloid p (4 / 5) (4 / 5)) ∧
      (∀ u v : ℝ, onEllipse u v → (u ≠ 4 / 5 ∨ v ≠ 4 / 5) →
        twoTraitParaboloid p u v < twoTraitParaboloid p (4 / 5) (4 / 5)) ∧
      (0 < twoTraitEquilDensity p (4 / 5) (4 / 5) ∧
        twoTraitEquilDensity p (4 / 5) (4 / 5) < twoTraitEquilDensity p (6 / 5) 0) := by
  intro p onEllipse
  have hdet : (p.«Σ»).det = 0 := by rw [Matrix.det_fin_two]; norm_num [p]
  have hμ2 : twoTraitMu2 p = 1 := by norm_num [twoTraitMu2_apply, p]
  have hν : twoTraitNu p = 5 := by norm_num [twoTraitNu_apply, hμ2, p]
  have hξ : twoTraitDiscriminant p = 2 := by norm_num [twoTraitDiscriminant_apply, hν, hμ2, p]
  have ha2 : (twoTraitSemiAxisA p) ^ 2 = 2 := by
    rw [twoTraitSemiAxisA_apply, mul_pow, Real.sq_sqrt (by linarith)]; norm_num [hξ, p]
  have hb2 : (twoTraitSemiAxisB p) ^ 2 = 2 := by
    rw [twoTraitSemiAxisB_apply, mul_pow, Real.sq_sqrt (by linarith)]; norm_num [hξ, p]
  have hell_iff : ∀ u v : ℝ, onEllipse u v ↔ (u + 1 / 5) ^ 2 + (v + 1 / 5) ^ 2 = 2 := by
    intro u v; simp only [onEllipse, hν, hμ2, ha2, hb2]
    constructor <;> intro h <;> linarith
  have hfstar_on : ∀ u v : ℝ, onEllipse u v → twoTraitParaboloid p u v = (u + v) / 5 := by
    intro u v hv
    have hcirc := (hell_iff u v).mp hv
    simp only [twoTraitParaboloid_apply, p, Real.log_exp]; linarith
  have hfstar_max : twoTraitParaboloid p (4 / 5) (4 / 5) = 8 / 25 := by
    simp [twoTraitParaboloid_apply, p]; norm_num
  have hfstar_le : ∀ u v : ℝ, onEllipse u v →
      twoTraitParaboloid p u v ≤ twoTraitParaboloid p (4 / 5) (4 / 5) := by
    intro u v hv; rw [hfstar_on u v hv, hfstar_max]
    have hcirc := (hell_iff u v).mp hv
    have hsq : (u + v + 2 / 5) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (u - v)]
    nlinarith
  have hfstar_lt : ∀ u v : ℝ, onEllipse u v → (u ≠ 4 / 5 ∨ v ≠ 4 / 5) →
      twoTraitParaboloid p u v < twoTraitParaboloid p (4 / 5) (4 / 5) := by
    intro u v hv hne; rw [hfstar_on u v hv, hfstar_max]
    have hcirc := (hell_iff u v).mp hv
    have hid : (u + v + 2 / 5) ^ 2 + (u - v) ^ 2 = 4 := by linarith
    have hne_diff : u + v + 2 / 5 ≠ 2 ∨ u - v ≠ 0 := by
      by_contra hcon; push Not at hcon
      rcases hne with h | h <;> apply h <;> linarith
    rcases hne_diff with h1 | h2
    · have hle : u + v + 2 / 5 ≤ 2 := by nlinarith [sq_nonneg (u - v)]
      linarith [lt_of_le_of_ne hle h1]
    · have hpos : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero h2
      nlinarith
  have hf1 : twoTraitEquilDensity p (4 / 5) (4 / 5) = (8 / 25) * Real.exp 4 := by
    rw [twoTraitEquilDensity_eq_factorization, hfstar_max]; simp [p]; ring_nf
  have hf2 : twoTraitEquilDensity p (6 / 5) 0 = (6 / 25) * Real.exp 4 * Real.exp (4 / 5) := by
    rw [twoTraitEquilDensity_eq_factorization]
    simp only [twoTraitParaboloid_apply, p, Real.log_exp]
    have hexp : Real.exp (24 / 5) = Real.exp 4 * Real.exp (4 / 5) := by
      rw [← Real.exp_add]; ring_nf
    norm_num; rw [hexp]; ring
  have hexp_gt : (4 : ℝ) / 3 < Real.exp (4 / 5) := by
    linarith [Real.add_one_lt_exp (by norm_num : (4 / 5 : ℝ) ≠ 0)]
  refine ⟨⟨by norm_num [p], by norm_num [p], hdet, by norm_num [p], by norm_num [p],
      by rw [hν]; norm_num, by rw [hξ]; norm_num⟩,
    ⟨(hell_iff _ _).mpr (by norm_num), (hell_iff _ _).mpr (by norm_num)⟩,
    hfstar_le, hfstar_lt, ?_, ?_⟩
  · rw [hf1]; positivity
  · rw [hf1, hf2]; nlinarith [Real.exp_pos 4]

end DiscussionFactorization

end Papers.arxiv_2403_05044
