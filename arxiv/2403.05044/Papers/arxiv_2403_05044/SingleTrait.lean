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
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Exponential

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Single-Species Single-Trait Darwinian Population Dynamics

Formalization of Section 3.1 (`\subsection{Single population model with one trait}`) and
Appendices $A_1$ and $A_2$ of Eddy Kwessi, *"Information Theory in a Darwinian Evolution Population
Dynamics Model"*, `arXiv:2403.05044v1` (`Paper1_edited.tex`,
lines 411–544 and 718–757).

## Main declarations

- `Papers.arxiv_2403_05044.OneTraitParams`: parameter record $(b_0, c_0, \kappa, w, u, \sigma)$
  for the single-species, single-trait Darwinian model (Equation (3.1)), with concrete benchmark
  instance `paperExampleParams`.
- `Papers.arxiv_2403_05044.oneTraitBirth`, `oneTraitComp`, `oneTraitG`, `oneTraitLogG`,
  `oneTraitScoreG`, `oneTraitHessG`, `oneTraitStep`, `oneTraitOrbit`: birth rate $b(\theta)$,
  competition rate $c_u(\theta)$, fitness kernel $G(x, \theta)$, log-fitness $\lambda(x, \theta)$,
  virtual-trait score $g(x, \theta)$, Hessian $h(x, \theta)$, discrete step, and $t$-step orbit.
- `Papers.arxiv_2403_05044.oneTraitStep_eq_self_iff`,
  `oneTraitStep_extinction_equilibrium`:
  equilibrium characterization (Equation (3.2)) and extinction equilibrium $(0, 0)$.
- `Papers.arxiv_2403_05044.thm_fishOneSpecOneTrait`, `integral_Ioi_mul_oneTraitG`,
  `neg_integral_oneTraitHessG_expMeasure`, `toReal_fisherInfo_expMeasure_oneTraitComp`:
  Theorem 3.1 (Equation (3.4)) and Appendix $A_1$.
- `Papers.arxiv_2403_05044.cor_fishOneSpecOneTrait_max`,
  `cor_fishOneSpecOneTrait_eq_max_iff`, `oneTraitFisherInfo_gaussian_kernel`:
  Corollary 3.2 (Equation (3.5)) and Appendix $A_2$.
- `Papers.arxiv_2403_05044.prop_oneTraitFixedPoints_neg`, `prop_oneTraitFixedPoints_zero`,
  `oneTraitEquilX_neg_of_discriminant_zero`, `prop_oneTraitFixedPoints_pos`,
  `oneTrait_cond_missing_deriv_counterexample`, `prop33_missing_square_counterexample`:
  Proposition 3.3 trichotomy, counterexample to Equation (3.3) without $b'(\theta)$ at a positive
  nontrivial equilibrium, and counterexample omitting $\theta_*^2$.
- `Papers.arxiv_2403_05044.expSpecial_cond_holds`, `expSpecialStep_equilibria`,
  `expSpecialStep_pole_tendsto_atTop`, `expSpecialStep_hasFDerivAt_equil`,
  `expSpecialStep_instability_threshold`, `expSpecialStep_local_oscillation`,
  `isMaxOn_iff_isMaxOn_log`, `deriv_log_eq_zero_iff_isMaxOn_of_concaveOn`,
  `discussion_argmin_log_counterexample`:
  exponential special case $b(\theta) = c_u(\theta) = \theta$, Remark 3.4 oscillatory
  instability threshold $|\sigma| > e\sqrt{2}$, and Section 3.1 Discussion optimality equivalence.

## Source correspondence

- `Paper1_edited.tex` (`arXiv:2403.05044v1`):
  - Lines 414–420 (Equation (3.1)): `OneTraitParams`, `oneTraitBirth`, `oneTraitComp`,
    `oneTraitG`, `oneTraitLogG`, `oneTraitScoreG`, `oneTraitHessG`, `oneTraitStep`,
    `oneTraitOrbit`.
  - Lines 421–427 (Equations (3.2) and (3.3)): `oneTraitStep_eq_self_iff`,
    `oneTraitStep_extinction_equilibrium`, `oneTrait_cond_missing_deriv_counterexample`.
  - Lines 429–434, 718–739 (Theorem 3.1, Appendix $A_1$):
    `oneTraitGamma`, `oneTraitFisherInfo`, `integral_Ioi_mul_oneTraitG`,
    `thm_fishOneSpecOneTrait`, `neg_integral_oneTraitHessG_expMeasure`,
    `toReal_fisherInfo_expMeasure_oneTraitComp`.
  - Lines 437–442, 740–757 (Corollary 3.2, Appendix $A_2$):
    `oneTraitThetaMax`, `oneTraitFisherInfoMax`, `cor_fishOneSpecOneTrait_max`,
    `cor_fishOneSpecOneTrait_eq_max_iff`, `oneTraitFisherInfo_gaussian_kernel`.
  - Lines 451–458 (Proposition 3.3): `oneTraitDiscriminant`,
    `oneTraitEquilThetaPlus`, `oneTraitEquilThetaMinus`, `oneTraitEquilX`,
    `prop_oneTraitFixedPoints_neg`, `prop_oneTraitFixedPoints_zero`,
    `oneTraitEquilX_neg_of_discriminant_zero`, `prop_oneTraitFixedPoints_pos`,
    `prop33_missing_square_counterexample`.
  - Lines 478–491, 528–530, 543 (Special case, Remark 3.4 & Discussion): `expSpecialG`,
    `expSpecialLogG`, `expSpecialScoreG`, `expSpecialHessG`, `expSpecialStep`,
    `expSpecial_cond_holds`, `expSpecialStep_equilibria`, `expSpecialStep_pole_tendsto_atTop`,
    `expSpecialStep_hasFDerivAt_equil`, `expSpecialStep_instability_threshold`,
    `expSpecialStep_local_oscillation`, `isMaxOn_iff_isMaxOn_log`,
    `deriv_log_eq_zero_iff_isMaxOn_of_concaveOn`, `discussion_argmin_log_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_05044

section ModelDefinitions

/-- Parameters of the single-species, single-trait discrete Darwinian evolutionary model
(Equation (3.1) in `Paper1_edited.tex:414-420`). -/
@[ext]
structure OneTraitParams where
  /-- Initial (baseline) birth rate $b_0$. -/
  b₀ : ℝ
  /-- Baseline competition constant $c_0$. -/
  c₀ : ℝ
  /-- Competition sensitivity $\kappa$ to trait deviations from $u$. -/
  κ : ℝ
  /-- Standard deviation $w$ of the Gaussian birth-rate distribution. -/
  w : ℝ
  /-- Reference trait value $u$ where competition equals $c_0$. -/
  u : ℝ
  /-- Evolutionary speed parameter $\sigma$ (additive genetic variance $\sigma^2$). -/
  σ : ℝ

/-- Concrete benchmark parameters from `Paper1_edited.tex:460` (`Figure 2`):
$w = 3$, $\kappa = 3$, $b_0 = 10$, $c_0 = 0.5$, $u = 1$, $\sigma = 5$. -/
@[expose] noncomputable def paperExampleParams : OneTraitParams where
  b₀ := 10
  c₀ := 1 / 2
  κ := 3
  w := 3
  u := 1
  σ := 5

/-- Gaussian per-capita birth rate $b(\theta) = b_0 \exp(-\theta^2 / (2 w^2))$. -/
@[expose] noncomputable def oneTraitBirth (p : OneTraitParams) (θ : ℝ) : ℝ :=
  p.b₀ * Real.exp (-θ ^ 2 / (2 * p.w ^ 2))

/-- Trait-dependent competition rate $c_u(\theta) = c_0 \exp(-\kappa (\theta - u))$. -/
@[expose] noncomputable def oneTraitComp (p : OneTraitParams) (θ : ℝ) : ℝ :=
  p.c₀ * Real.exp (-p.κ * (θ - p.u))

/-- Fitness / per-capita growth function $G(x, \theta) = b(\theta) \exp(-c_u(\theta) x)$. -/
@[expose] noncomputable def oneTraitG (p : OneTraitParams) (x θ : ℝ) : ℝ :=
  oneTraitBirth p θ * Real.exp (-oneTraitComp p θ * x)

/-- Log-fitness function $\lambda(x, \theta) = \ln G(x, \theta)$. -/
@[expose] noncomputable def oneTraitLogG (p : OneTraitParams) (x θ : ℝ) : ℝ :=
  Real.log (oneTraitG p x θ)

/-- Virtual-trait first derivative $g(x, \theta) = -\theta / w^2 + \kappa c_u(\theta) x$. -/
@[expose] noncomputable def oneTraitScoreG (p : OneTraitParams) (x θ : ℝ) : ℝ :=
  -θ / p.w ^ 2 + p.κ * oneTraitComp p θ * x

/-- Virtual-trait second derivative $h(x, \theta) = -1 / w^2 - \kappa^2 c_u(\theta) x$. -/
@[expose] noncomputable def oneTraitHessG (p : OneTraitParams) (x θ : ℝ) : ℝ :=
  -1 / p.w ^ 2 - p.κ ^ 2 * oneTraitComp p θ * x

/-- One discrete step $(x_t, \theta_t) \mapsto (x_{t+1}, \theta_{t+1})$ of Equation (3.1). -/
@[expose] noncomputable def oneTraitStep (p : OneTraitParams) (state : ℝ × ℝ) : ℝ × ℝ :=
  (state.1 * oneTraitG p state.1 state.2, state.2 + p.σ ^ 2 * oneTraitScoreG p state.1 state.2)

/-- The $t$-step orbit $(x_t, \theta_t) = \Phi^t(s_0)$ of the discrete system (Equation (3.1)). -/
@[expose] noncomputable def oneTraitOrbit (p : OneTraitParams) (t : ℕ) (s₀ : ℝ × ℝ) : ℝ × ℝ :=
  Nat.iterate (oneTraitStep p) t s₀

@[simp] lemma oneTraitBirth_apply (p : OneTraitParams) (θ : ℝ) :
    oneTraitBirth p θ = p.b₀ * Real.exp (-θ ^ 2 / (2 * p.w ^ 2)) := rfl

@[simp] lemma oneTraitComp_apply (p : OneTraitParams) (θ : ℝ) :
    oneTraitComp p θ = p.c₀ * Real.exp (-p.κ * (θ - p.u)) := rfl

@[simp] lemma oneTraitG_apply (p : OneTraitParams) (x θ : ℝ) :
    oneTraitG p x θ = oneTraitBirth p θ * Real.exp (-oneTraitComp p θ * x) := rfl

@[simp] lemma oneTraitLogG_apply (p : OneTraitParams) (x θ : ℝ) :
    oneTraitLogG p x θ = Real.log (oneTraitG p x θ) := rfl

@[simp] lemma oneTraitScoreG_apply (p : OneTraitParams) (x θ : ℝ) :
    oneTraitScoreG p x θ = -θ / p.w ^ 2 + p.κ * oneTraitComp p θ * x := rfl

@[simp] lemma oneTraitHessG_apply (p : OneTraitParams) (x θ : ℝ) :
    oneTraitHessG p x θ = -1 / p.w ^ 2 - p.κ ^ 2 * oneTraitComp p θ * x := rfl

@[simp] lemma oneTraitStep_apply (p : OneTraitParams) (state : ℝ × ℝ) :
    oneTraitStep p state =
      (state.1 * oneTraitG p state.1 state.2,
        state.2 + p.σ ^ 2 * oneTraitScoreG p state.1 state.2) := rfl

@[simp] lemma oneTraitOrbit_apply (p : OneTraitParams) (t : ℕ) (s₀ : ℝ × ℝ) :
    oneTraitOrbit p t s₀ = Nat.iterate (oneTraitStep p) t s₀ := rfl

@[simp] lemma oneTraitOrbit_zero (p : OneTraitParams) (s₀ : ℝ × ℝ) :
    oneTraitOrbit p 0 s₀ = s₀ := rfl

lemma oneTraitOrbit_succ (p : OneTraitParams) (t : ℕ) (s₀ : ℝ × ℝ) :
    oneTraitOrbit p (t + 1) s₀ = oneTraitStep p (oneTraitOrbit p t s₀) :=
  Function.iterate_succ_apply' (oneTraitStep p) t s₀

/-- Positivity of $b(\theta)$ when $0 < b_0$. -/
lemma oneTraitBirth_pos {p : OneTraitParams} (hb₀ : 0 < p.b₀) (θ : ℝ) :
    0 < oneTraitBirth p θ :=
  mul_pos hb₀ (Real.exp_pos _)

/-- Positivity of $c_u(\theta)$ when $0 < c_0$. -/
lemma oneTraitComp_pos {p : OneTraitParams} (hc₀ : 0 < p.c₀) (θ : ℝ) :
    0 < oneTraitComp p θ :=
  mul_pos hc₀ (Real.exp_pos _)

/-- Positivity of $G(x, \theta)$ when $0 < b_0$. -/
lemma oneTraitG_pos {p : OneTraitParams} (hb₀ : 0 < p.b₀) (x θ : ℝ) :
    0 < oneTraitG p x θ :=
  mul_pos (oneTraitBirth_pos hb₀ θ) (Real.exp_pos _)

/-- Expanded formula $\lambda(x, \theta) = \ln b_0 - \theta^2/(2 w^2) - c_u(\theta) x$
for $0 < b_0$. -/
theorem oneTraitLogG_eq {p : OneTraitParams} (hb₀ : 0 < p.b₀) (x θ : ℝ) :
    oneTraitLogG p x θ = Real.log p.b₀ - θ ^ 2 / (2 * p.w ^ 2) - oneTraitComp p θ * x := by
  rw [oneTraitLogG_apply, oneTraitG_apply, oneTraitBirth_apply,
    Real.log_mul (mul_ne_zero hb₀.ne' (Real.exp_ne_zero _)) (Real.exp_ne_zero _),
    Real.log_mul hb₀.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
  ring

/-- Derivative of $b(\theta)$ with respect to $\theta$. -/
theorem hasDerivAt_oneTraitBirth (p : OneTraitParams) (θ : ℝ) :
    HasDerivAt (oneTraitBirth p) (-θ / p.w ^ 2 * oneTraitBirth p θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * p.w ^ 2)) (-θ / p.w ^ 2) θ := by
    convert ((hasDerivAt_pow 2 θ).neg.div_const (2 * p.w ^ 2)) using 1
    ring
  convert (h1.exp.const_mul p.b₀) using 1
  · ext t; simp only [oneTraitBirth_apply]
  · simp only [oneTraitBirth_apply]; ring

/-- `deriv` form of `hasDerivAt_oneTraitBirth`. -/
theorem deriv_oneTraitBirth (p : OneTraitParams) (θ : ℝ) :
    deriv (oneTraitBirth p) θ = -θ / p.w ^ 2 * oneTraitBirth p θ :=
  (hasDerivAt_oneTraitBirth p θ).deriv

/-- Derivative of $c_u(\theta)$ with respect to $\theta$. -/
theorem hasDerivAt_oneTraitComp (p : OneTraitParams) (θ : ℝ) :
    HasDerivAt (oneTraitComp p) (-p.κ * oneTraitComp p θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -p.κ * (t - p.u)) (-p.κ) θ := by
    simpa using ((hasDerivAt_id θ).sub_const p.u).const_mul (-p.κ)
  convert (h1.exp.const_mul p.c₀) using 1
  · ext t; simp only [oneTraitComp_apply]
  · simp only [oneTraitComp_apply]; ring

/-- `deriv` form of `hasDerivAt_oneTraitComp`. -/
theorem deriv_oneTraitComp (p : OneTraitParams) (θ : ℝ) :
    deriv (oneTraitComp p) θ = -p.κ * oneTraitComp p θ :=
  (hasDerivAt_oneTraitComp p θ).deriv

/-- First trait derivative $\partial_\theta \lambda(x, \theta) = g(x, \theta)$ for $0 < b_0$. -/
theorem hasDerivAt_oneTraitLogG {p : OneTraitParams} (hb₀ : 0 < p.b₀) (x θ : ℝ) :
    HasDerivAt (fun t ↦ oneTraitLogG p x t) (oneTraitScoreG p x θ) θ := by
  have heq : (fun t ↦ oneTraitLogG p x t) =
      (fun t ↦ Real.log p.b₀ - t ^ 2 / (2 * p.w ^ 2) - oneTraitComp p t * x) :=
    funext (oneTraitLogG_eq hb₀ x)
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log p.b₀ - t ^ 2 / (2 * p.w ^ 2))
      (-θ / p.w ^ 2) θ := by
    convert (((hasDerivAt_pow 2 θ).div_const (2 * p.w ^ 2)).const_sub (Real.log p.b₀)) using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ oneTraitComp p t * x) (-p.κ * oneTraitComp p θ * x) θ :=
    (hasDerivAt_oneTraitComp p θ).mul_const x
  convert h1.sub h2 using 1
  dsimp only [oneTraitScoreG]
  ring

/-- `deriv` form of `hasDerivAt_oneTraitLogG`. -/
theorem deriv_oneTraitLogG {p : OneTraitParams} (hb₀ : 0 < p.b₀) (x θ : ℝ) :
    deriv (fun t ↦ oneTraitLogG p x t) θ = oneTraitScoreG p x θ :=
  (hasDerivAt_oneTraitLogG hb₀ x θ).deriv

/-- Second trait derivative $\partial_\theta g(x, \theta) = h(x, \theta)$. -/
theorem hasDerivAt_oneTraitScoreG (p : OneTraitParams) (x θ : ℝ) :
    HasDerivAt (fun t ↦ oneTraitScoreG p x t) (oneTraitHessG p x θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t / p.w ^ 2) (-1 / p.w ^ 2) θ := by
    simpa using (hasDerivAt_id θ).neg.div_const (p.w ^ 2)
  have h2 : HasDerivAt (fun t : ℝ ↦ p.κ * oneTraitComp p t * x)
      (-p.κ ^ 2 * oneTraitComp p θ * x) θ := by
    convert (((hasDerivAt_oneTraitComp p θ).const_mul p.κ).mul_const x) using 1
    ring
  convert h1.add h2 using 1
  · ext t; simp only [oneTraitScoreG_apply, Pi.add_apply]
  · simp only [oneTraitHessG_apply]; ring

/-- `deriv` form of `hasDerivAt_oneTraitScoreG`. -/
theorem deriv_oneTraitScoreG (p : OneTraitParams) (x θ : ℝ) :
    deriv (fun t ↦ oneTraitScoreG p x t) θ = oneTraitHessG p x θ :=
  (hasDerivAt_oneTraitScoreG p x θ).deriv

end ModelDefinitions

section EquilibriumEquations

/-- Exact fixed-point equivalence for Equations (3.1) and (3.2)
(`Paper1_edited.tex:421-425`) when $x \neq 0$, $0 < b_0$, and $\sigma \neq 0$. -/
theorem oneTraitStep_eq_self_iff {p : OneTraitParams} (hb₀ : 0 < p.b₀)
    {x θ : ℝ} (hx : x ≠ 0) (hσ : p.σ ≠ 0) :
    (oneTraitStep p (x, θ) = (x, θ) ↔ oneTraitG p x θ = 1 ∧ oneTraitScoreG p x θ = 0) ∧
      ((oneTraitG p x θ = 1 ∧ oneTraitScoreG p x θ = 0) ↔
        oneTraitComp p θ * x = Real.log (oneTraitBirth p θ) ∧
          deriv (oneTraitBirth p) θ / oneTraitBirth p θ = deriv (oneTraitComp p) θ * x) := by
  have hb_pos : 0 < oneTraitBirth p θ := oneTraitBirth_pos hb₀ θ
  have hb_ne : oneTraitBirth p θ ≠ 0 := hb_pos.ne'
  have hσ2 : p.σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have h1 : oneTraitStep p (x, θ) = (x, θ) ↔
      oneTraitG p x θ = 1 ∧ oneTraitScoreG p x θ = 0 := by
    simp only [oneTraitStep_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨hx_eq, hθ_eq⟩
      refine ⟨mul_left_cancel₀ hx (hx_eq.trans (mul_one x).symm), ?_⟩
      have hmul : p.σ ^ 2 * oneTraitScoreG p x θ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hσ2
    · rintro ⟨hG, hS⟩
      exact ⟨by rw [hG, mul_one], by rw [hS, mul_zero, add_zero]⟩
  have h2 : (oneTraitG p x θ = 1 ∧ oneTraitScoreG p x θ = 0) ↔
      oneTraitComp p θ * x = Real.log (oneTraitBirth p θ) ∧
        deriv (oneTraitBirth p) θ / oneTraitBirth p θ = deriv (oneTraitComp p) θ * x := by
    have hG_iff : oneTraitG p x θ = 1 ↔ oneTraitComp p θ * x = Real.log (oneTraitBirth p θ) := by
      constructor
      · intro hG
        have hlog := congrArg Real.log hG
        rw [oneTraitG_apply, Real.log_mul hb_ne (Real.exp_ne_zero _), Real.log_exp,
          Real.log_one] at hlog
        linarith
      · intro hcx
        rw [oneTraitG_apply,
          show -oneTraitComp p θ * x = -Real.log (oneTraitBirth p θ) by linarith,
          Real.exp_neg, Real.exp_log hb_pos, mul_inv_cancel₀ hb_ne]
    have hS_iff : oneTraitScoreG p x θ = 0 ↔
        deriv (oneTraitBirth p) θ / oneTraitBirth p θ = deriv (oneTraitComp p) θ * x := by
      rw [oneTraitScoreG_apply, deriv_oneTraitBirth, deriv_oneTraitComp,
        mul_div_cancel_right₀ _ hb_ne]
      constructor <;> intro h <;> linarith
    exact and_congr hG_iff hS_iff
  exact ⟨h1, h2⟩

/-- In the Gaussian birth-rate model (Equation (3.1)), $(0, 0)$ is a genuine singularity-free
extinction fixed point whenever $w \neq 0$. -/
theorem oneTraitStep_extinction_equilibrium (p : OneTraitParams) (_hw : p.w ≠ 0) :
    oneTraitStep p (0, 0) = (0, 0) := by
  have hscore : oneTraitScoreG p 0 0 = 0 := by
    rw [oneTraitScoreG_apply, neg_zero, zero_div, mul_zero, zero_add]
  rw [oneTraitStep_apply, zero_mul, hscore, mul_zero, add_zero]

end EquilibriumEquations

section Theorem31AndAppendixA1

/-- Ratio $\Gamma_u(\theta) = b(\theta) / c_u(\theta)$ from Theorem 3.1
(`Paper1_edited.tex:430`). -/
@[expose] noncomputable def oneTraitGamma (p : OneTraitParams) (θ : ℝ) : ℝ :=
  oneTraitBirth p θ / oneTraitComp p θ

/-- Fisher information $I(\theta) = 1 / w^2 + \kappa^2 \Gamma_u(\theta)$ (Equation (3.4),
`Paper1_edited.tex:432`). -/
@[expose] noncomputable def oneTraitFisherInfo (p : OneTraitParams) (θ : ℝ) : ℝ :=
  1 / p.w ^ 2 + p.κ ^ 2 * oneTraitGamma p θ

@[simp] lemma oneTraitGamma_apply (p : OneTraitParams) (θ : ℝ) :
    oneTraitGamma p θ = oneTraitBirth p θ / oneTraitComp p θ := rfl

@[simp] lemma oneTraitFisherInfo_apply (p : OneTraitParams) (θ : ℝ) :
    oneTraitFisherInfo p θ = 1 / p.w ^ 2 + p.κ ^ 2 * oneTraitGamma p θ := rfl

/-- Integrability of $x \mapsto x \, G(x, \theta)$ on $(0, \infty)$ when $0 < c_0$. -/
theorem integrableOn_Ioi_mul_oneTraitG {p : OneTraitParams} (hc₀ : 0 < p.c₀) (θ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x * oneTraitG p x θ) (Ioi 0) := by
  have hr : 0 < oneTraitComp p θ := oneTraitComp_pos hc₀ θ
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (oneTraitComp p θ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hid : Integrable id (ProbabilityTheory.expMeasure (oneTraitComp p θ)) :=
    (TauCeti.Probability.memLp_id_expMeasure hr).integrable one_le_two
  rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr] at hid
  have hsmul : IntegrableOn (fun x : ℝ ↦ (oneTraitBirth p θ / oneTraitComp p θ) *
      ((oneTraitComp p θ * Real.exp (-(oneTraitComp p θ * x))) • id x)) (Ioi 0) :=
    hid.const_mul _
  refine hsmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [id_eq, smul_eq_mul, oneTraitG_apply]
  have hr0 : oneTraitComp p θ ≠ 0 := hr.ne'
  calc
    (oneTraitBirth p θ / oneTraitComp p θ) *
        (oneTraitComp p θ * Real.exp (-(oneTraitComp p θ * x)) * x)
        = oneTraitBirth p θ * Real.exp (-(oneTraitComp p θ * x)) * x := by
          field_simp [hr0]
    _ = x * (oneTraitBirth p θ * Real.exp (-oneTraitComp p θ * x)) := by ring_nf

/-- Appendix $A_1$ integral identity (`Paper1_edited.tex:730-733`):
$\int_{(0,\infty)} x \, G(x, \theta) \, dx = b(\theta) / c_u(\theta)^2$. -/
theorem integral_Ioi_mul_oneTraitG {p : OneTraitParams} (hc₀ : 0 < p.c₀) (θ : ℝ) :
    ∫ x in Ioi (0 : ℝ), x * oneTraitG p x θ = oneTraitBirth p θ / (oneTraitComp p θ) ^ 2 := by
  have hr : 0 < oneTraitComp p θ := oneTraitComp_pos hc₀ θ
  have hr0 : oneTraitComp p θ ≠ 0 := hr.ne'
  have hid : ∫ x in Ioi (0 : ℝ),
      (oneTraitComp p θ * Real.exp (-(oneTraitComp p θ * x))) • x = (oneTraitComp p θ)⁻¹ := by
    rw [← TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr (fun x : ℝ ↦ x),
      TauCeti.Probability.integral_id_expMeasure hr]
  have hcongr : ∫ x in Ioi (0 : ℝ), x * oneTraitG p x θ =
      ∫ x in Ioi (0 : ℝ), (oneTraitBirth p θ / oneTraitComp p θ) *
        ((oneTraitComp p θ * Real.exp (-(oneTraitComp p θ * x))) • x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [smul_eq_mul, oneTraitG_apply]
    calc
      x * (oneTraitBirth p θ * Real.exp (-oneTraitComp p θ * x))
          = oneTraitBirth p θ * Real.exp (-(oneTraitComp p θ * x)) * x := by ring_nf
      _ = (oneTraitBirth p θ / oneTraitComp p θ) *
            (oneTraitComp p θ * Real.exp (-(oneTraitComp p θ * x)) * x) := by
          field_simp [hr0]
  rw [hcongr, integral_const_mul, hid]
  field_simp [hr0]

/-- Theorem 3.1 (Equation (3.4), `Paper1_edited.tex:429-434, 735-737`):
$1 / w^2 + \kappa^2 c_u(\theta) \int_{(0,\infty)} x G(x, \theta) \, dx = I(\theta)$. -/
theorem thm_fishOneSpecOneTrait {p : OneTraitParams} (hc₀ : 0 < p.c₀) (θ : ℝ) :
    1 / p.w ^ 2 + p.κ ^ 2 * oneTraitComp p θ * ∫ x in Ioi (0 : ℝ), x * oneTraitG p x θ =
      oneTraitFisherInfo p θ := by
  have hr0 : oneTraitComp p θ ≠ 0 := (oneTraitComp_pos hc₀ θ).ne'
  rw [integral_Ioi_mul_oneTraitG hc₀ θ, oneTraitFisherInfo_apply, oneTraitGamma_apply]
  field_simp [hr0]

/-- Normalized exponential-law expectation of $-h(X, \theta)$ under
`ProbabilityTheory.expMeasure (oneTraitComp p θ)` equals $1 / w^2 + \kappa^2$. -/
theorem neg_integral_oneTraitHessG_expMeasure {p : OneTraitParams} (hc₀ : 0 < p.c₀) (θ : ℝ) :
    -(∫ x, oneTraitHessG p x θ ∂ProbabilityTheory.expMeasure (oneTraitComp p θ)) =
      1 / p.w ^ 2 + p.κ ^ 2 := by
  have hr : 0 < oneTraitComp p θ := oneTraitComp_pos hc₀ θ
  have hr0 : oneTraitComp p θ ≠ 0 := hr.ne'
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (oneTraitComp p θ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hint_id : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.expMeasure (oneTraitComp p θ)) :=
    (TauCeti.Probability.memLp_id_expMeasure hr).integrable one_le_two
  have hint_eq : ∫ x, oneTraitHessG p x θ ∂ProbabilityTheory.expMeasure (oneTraitComp p θ) =
      ∫ x, (-1 / p.w ^ 2 - (p.κ ^ 2 * oneTraitComp p θ) * x)
        ∂ProbabilityTheory.expMeasure (oneTraitComp p θ) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [oneTraitHessG_apply]
  rw [hint_eq, integral_sub (integrable_const _) (hint_id.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    TauCeti.Probability.integral_id_expMeasure hr, mul_inv_cancel_right₀ hr0]
  ring

/-- Quadratic-mean differentiability (`HasScoreAt`) of the exponential competition law family
$t \mapsto \mathrm{expMeasure}(c_u(t))$ at $\theta$ when $0 < c_0$. -/
theorem hasScoreAt_expMeasure_oneTraitComp {p : OneTraitParams} (hc₀ : 0 < p.c₀) (θ : ℝ) :
    InformationTheory.HasScoreAt
      (fun t ↦ ProbabilityTheory.expMeasure (oneTraitComp p t)) θ
      ((-p.κ * oneTraitComp p θ) • InformationTheory.expScore (oneTraitComp p θ)) :=
  (InformationTheory.hasScoreAt_expMeasure (oneTraitComp_pos hc₀ θ)).comp_hasDerivAt
    (hasDerivAt_oneTraitComp p θ)

/-- Exact Fisher information of $t \mapsto \mathrm{expMeasure}(c_u(t))$ is $\kappa^2$
(in `ℝ≥0∞`) when $0 < c_0$. -/
theorem fisherInfo_expMeasure_oneTraitComp {p : OneTraitParams} (hc₀ : 0 < p.c₀) (θ : ℝ) :
    InformationTheory.fisherInfo
      (fun t ↦ ProbabilityTheory.expMeasure (oneTraitComp p t)) θ =
      ENNReal.ofReal (p.κ ^ 2) := by
  have hr : 0 < oneTraitComp p θ := oneTraitComp_pos hc₀ θ
  have hr0 : oneTraitComp p θ ≠ 0 := hr.ne'
  rw [(InformationTheory.hasScoreAt_expMeasure hr).fisherInfo_comp_hasDerivAt
    (hasDerivAt_oneTraitComp p θ), InformationTheory.fisherInfo_expMeasure hr,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp [hr0]

/-- Real-valued Fisher information of $t \mapsto \mathrm{expMeasure}(c_u(t))$ is $\kappa^2$
when $0 < c_0$. -/
theorem toReal_fisherInfo_expMeasure_oneTraitComp {p : OneTraitParams} (hc₀ : 0 < p.c₀) (θ : ℝ) :
    (InformationTheory.fisherInfo
      (fun t ↦ ProbabilityTheory.expMeasure (oneTraitComp p t)) θ).toReal = p.κ ^ 2 := by
  rw [fisherInfo_expMeasure_oneTraitComp hc₀ θ, ENNReal.toReal_ofReal (sq_nonneg _)]

end Theorem31AndAppendixA1

section Corollary32AndAppendixA2

/-- Maximizer trait $\theta_{\max} = w^2 \kappa$ from Corollary 3.2 (`Paper1_edited.tex:438`). -/
@[expose] def oneTraitThetaMax (p : OneTraitParams) : ℝ :=
  p.w ^ 2 * p.κ

/-- Maximum Fisher information
$I_{\max} = 1/w^2 + \kappa^2 (b_0/c_0) \exp((w\kappa)^2/2 - \kappa u)$
(Equation (3.5), `Paper1_edited.tex:440`). -/
@[expose] noncomputable def oneTraitFisherInfoMax (p : OneTraitParams) : ℝ :=
  1 / p.w ^ 2 + p.κ ^ 2 * (p.b₀ / p.c₀) * Real.exp ((p.w * p.κ) ^ 2 / 2 - p.κ * p.u)

@[simp] lemma oneTraitThetaMax_apply (p : OneTraitParams) :
    oneTraitThetaMax p = p.w ^ 2 * p.κ := rfl

@[simp] lemma oneTraitFisherInfoMax_apply (p : OneTraitParams) :
    oneTraitFisherInfoMax p =
      1 / p.w ^ 2 + p.κ ^ 2 * (p.b₀ / p.c₀) * Real.exp ((p.w * p.κ) ^ 2 / 2 - p.κ * p.u) := rfl

/-- Completing-the-square Gaussian form of $I(\theta)$ (`Paper1_edited.tex:752`)
for $0 < c_0$ and $w \neq 0$. -/
theorem oneTraitFisherInfo_eq_gaussian {p : OneTraitParams} (hc₀ : 0 < p.c₀)
    (hw : p.w ≠ 0) (θ : ℝ) :
    oneTraitFisherInfo p θ =
      1 / p.w ^ 2 + p.κ ^ 2 * (p.b₀ / p.c₀) * Real.exp ((p.w * p.κ) ^ 2 / 2 - p.κ * p.u) *
        Real.exp (-(θ - p.w ^ 2 * p.κ) ^ 2 / (2 * p.w ^ 2)) := by
  have hc₀_ne : p.c₀ ≠ 0 := hc₀.ne'
  have hw2 : p.w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  simp only [oneTraitFisherInfo_apply, oneTraitGamma_apply, oneTraitBirth_apply,
    oneTraitComp_apply]
  have hratio : p.b₀ * Real.exp (-θ ^ 2 / (2 * p.w ^ 2)) /
      (p.c₀ * Real.exp (-p.κ * (θ - p.u))) =
      (p.b₀ / p.c₀) * Real.exp (-θ ^ 2 / (2 * p.w ^ 2) + p.κ * (θ - p.u)) := by
    rw [mul_div_mul_comm, ← Real.exp_sub]
    ring_nf
  have hsq : -θ ^ 2 / (2 * p.w ^ 2) + p.κ * (θ - p.u) =
      ((p.w * p.κ) ^ 2 / 2 - p.κ * p.u) + -(θ - p.w ^ 2 * p.κ) ^ 2 / (2 * p.w ^ 2) := by
    field_simp [hw2]
    ring
  rw [hratio, hsq, Real.exp_add]
  ring

/-- Value of $I(\theta)$ at $\theta_{\max} = w^2 \kappa$ (Equation (3.5)). -/
theorem oneTraitFisherInfo_thetaMax {p : OneTraitParams} (hc₀ : 0 < p.c₀)
    (hw : p.w ≠ 0) :
    oneTraitFisherInfo p (oneTraitThetaMax p) = oneTraitFisherInfoMax p := by
  rw [oneTraitFisherInfo_eq_gaussian hc₀ hw (oneTraitThetaMax p), oneTraitThetaMax_apply,
    sub_self, oneTraitFisherInfoMax_apply]
  norm_num

/-- Corollary 3.2 (`Paper1_edited.tex:437-442`):
$I(\theta) \le I_{\max}$ for all $\theta \in \mathbb{R}$. -/
theorem cor_fishOneSpecOneTrait_max {p : OneTraitParams} (hb₀ : 0 < p.b₀) (hc₀ : 0 < p.c₀)
    (hw : p.w ≠ 0) (hκ : p.κ ≠ 0) (θ : ℝ) :
    oneTraitFisherInfo p θ ≤ oneTraitFisherInfoMax p := by
  rw [oneTraitFisherInfo_eq_gaussian hc₀ hw θ, oneTraitFisherInfoMax_apply]
  have hcoeff : 0 < p.κ ^ 2 * (p.b₀ / p.c₀) * Real.exp ((p.w * p.κ) ^ 2 / 2 - p.κ * p.u) := by
    have : 0 < p.κ ^ 2 := sq_pos_of_ne_zero hκ
    positivity
  have hexp_le : Real.exp (-(θ - p.w ^ 2 * p.κ) ^ 2 / (2 * p.w ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  nlinarith

/-- Strict uniqueness of the maximizer $\theta_{\max} = w^2 \kappa$ in Corollary 3.2:
$I(\theta) = I_{\max} \iff \theta = \theta_{\max}$. -/
theorem cor_fishOneSpecOneTrait_eq_max_iff {p : OneTraitParams} (hb₀ : 0 < p.b₀)
    (hc₀ : 0 < p.c₀) (hw : p.w ≠ 0) (hκ : p.κ ≠ 0) (θ : ℝ) :
    oneTraitFisherInfo p θ = oneTraitFisherInfoMax p ↔ θ = oneTraitThetaMax p := by
  constructor
  · intro heq
    rw [oneTraitFisherInfo_eq_gaussian hc₀ hw θ, oneTraitFisherInfoMax_apply] at heq
    have hcoeff : p.κ ^ 2 * (p.b₀ / p.c₀) * Real.exp ((p.w * p.κ) ^ 2 / 2 - p.κ * p.u) ≠ 0 := by
      have : 0 < p.κ ^ 2 := sq_pos_of_ne_zero hκ
      positivity
    have hexp1 : Real.exp (-(θ - p.w ^ 2 * p.κ) ^ 2 / (2 * p.w ^ 2)) = 1 := by
      have hmul : p.κ ^ 2 * (p.b₀ / p.c₀) * Real.exp ((p.w * p.κ) ^ 2 / 2 - p.κ * p.u) *
          Real.exp (-(θ - p.w ^ 2 * p.κ) ^ 2 / (2 * p.w ^ 2)) =
          p.κ ^ 2 * (p.b₀ / p.c₀) * Real.exp ((p.w * p.κ) ^ 2 / 2 - p.κ * p.u) * 1 := by
        linarith
      exact mul_left_cancel₀ hcoeff hmul
    rw [Real.exp_eq_one_iff, div_eq_zero_iff] at hexp1
    have hnum : -(θ - p.w ^ 2 * p.κ) ^ 2 = 0 :=
      hexp1.resolve_right (mul_ne_zero two_ne_zero (pow_ne_zero 2 hw))
    have hsub : θ - p.w ^ 2 * p.κ = 0 := sq_eq_zero_iff.mp (neg_eq_zero.mp hnum)
    rw [oneTraitThetaMax_apply]
    linarith
  · rintro rfl
    exact oneTraitFisherInfo_thetaMax hc₀ hw

/-- Appendix $A_2$ Gaussian-kernel identity (`Paper1_edited.tex:754-755`):
when $b_0 / c_0 = (|w| \kappa^2 \sqrt{2\pi})^{-1} \exp(\kappa u - (w\kappa)^2/2)$,
$I(\theta) = 1/w^2 + (|w| \sqrt{2\pi})^{-1} \exp(-(\theta - w^2\kappa)^2 / (2w^2))$. -/
theorem oneTraitFisherInfo_gaussian_kernel {p : OneTraitParams} (hc₀ : 0 < p.c₀)
    (hw : p.w ≠ 0) (hκ : p.κ ≠ 0)
    (hratio : p.b₀ / p.c₀ =
      (1 / (|p.w| * p.κ ^ 2 * Real.sqrt (2 * Real.pi))) *
        Real.exp (p.κ * p.u - (p.w * p.κ) ^ 2 / 2)) (θ : ℝ) :
    oneTraitFisherInfo p θ =
      1 / p.w ^ 2 + (1 / (|p.w| * Real.sqrt (2 * Real.pi))) *
        Real.exp (-(θ - p.w ^ 2 * p.κ) ^ 2 / (2 * p.w ^ 2)) := by
  rw [oneTraitFisherInfo_eq_gaussian hc₀ hw θ, hratio]
  have hκ2 : p.κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  have hexp_cancel :
      Real.exp (p.κ * p.u - (p.w * p.κ) ^ 2 / 2) *
        Real.exp ((p.w * p.κ) ^ 2 / 2 - p.κ * p.u) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  congr 1
  calc
    p.κ ^ 2 * ((1 / (|p.w| * p.κ ^ 2 * Real.sqrt (2 * Real.pi))) *
        Real.exp (p.κ * p.u - (p.w * p.κ) ^ 2 / 2)) *
        Real.exp ((p.w * p.κ) ^ 2 / 2 - p.κ * p.u) *
        Real.exp (-(θ - p.w ^ 2 * p.κ) ^ 2 / (2 * p.w ^ 2))
        = (p.κ ^ 2 * (1 / (|p.w| * p.κ ^ 2 * Real.sqrt (2 * Real.pi)))) *
            (Real.exp (p.κ * p.u - (p.w * p.κ) ^ 2 / 2) *
              Real.exp ((p.w * p.κ) ^ 2 / 2 - p.κ * p.u)) *
            Real.exp (-(θ - p.w ^ 2 * p.κ) ^ 2 / (2 * p.w ^ 2)) := by ring
    _ = (1 / (|p.w| * Real.sqrt (2 * Real.pi))) * 1 *
          Real.exp (-(θ - p.w ^ 2 * p.κ) ^ 2 / (2 * p.w ^ 2)) := by
          rw [hexp_cancel]
          congr 2
          field_simp [hκ2]
    _ = (1 / (|p.w| * Real.sqrt (2 * Real.pi))) *
          Real.exp (-(θ - p.w ^ 2 * p.κ) ^ 2 / (2 * p.w ^ 2)) := by ring

end Corollary32AndAppendixA2

section Proposition33

/-- Discriminant $\xi_1 = 1/\kappa^2 + 2 w^2 \ln b_0$ from Proposition 3.3
(`Paper1_edited.tex:452`). -/
@[expose] noncomputable def oneTraitDiscriminant (p : OneTraitParams) : ℝ :=
  1 / p.κ ^ 2 + 2 * p.w ^ 2 * Real.log p.b₀

/-- Upper equilibrium trait $\theta_{*+} = -1/\kappa + \sqrt{\xi_1}$ (`Paper1_edited.tex:457`). -/
@[expose] noncomputable def oneTraitEquilThetaPlus (p : OneTraitParams) : ℝ :=
  -1 / p.κ + Real.sqrt (oneTraitDiscriminant p)

/-- Lower equilibrium trait $\theta_{*-} = -1/\kappa - \sqrt{\xi_1}$ (`Paper1_edited.tex:457`). -/
@[expose] noncomputable def oneTraitEquilThetaMinus (p : OneTraitParams) : ℝ :=
  -1 / p.κ - Real.sqrt (oneTraitDiscriminant p)

/-- Equilibrium population density $x_*(\theta) = (\ln b_0 - \theta^2 / (2 w^2)) / c_u(\theta)$
(`Paper1_edited.tex:455, 457`). -/
@[expose] noncomputable def oneTraitEquilX (p : OneTraitParams) (θ : ℝ) : ℝ :=
  (Real.log p.b₀ - θ ^ 2 / (2 * p.w ^ 2)) / oneTraitComp p θ

@[simp] lemma oneTraitDiscriminant_apply (p : OneTraitParams) :
    oneTraitDiscriminant p = 1 / p.κ ^ 2 + 2 * p.w ^ 2 * Real.log p.b₀ := rfl

@[simp] lemma oneTraitEquilThetaPlus_apply (p : OneTraitParams) :
    oneTraitEquilThetaPlus p = -1 / p.κ + Real.sqrt (oneTraitDiscriminant p) := rfl

@[simp] lemma oneTraitEquilThetaMinus_apply (p : OneTraitParams) :
    oneTraitEquilThetaMinus p = -1 / p.κ - Real.sqrt (oneTraitDiscriminant p) := rfl

@[simp] lemma oneTraitEquilX_apply (p : OneTraitParams) (θ : ℝ) :
    oneTraitEquilX p θ = (Real.log p.b₀ - θ ^ 2 / (2 * p.w ^ 2)) / oneTraitComp p θ := rfl

private lemma equil_system_iff_sq {p : OneTraitParams} (hb₀ : 0 < p.b₀) (hc₀ : 0 < p.c₀)
    (hw : p.w ≠ 0) (hκ : p.κ ≠ 0) (x θ : ℝ) :
    (oneTraitG p x θ = 1 ∧ oneTraitScoreG p x θ = 0) ↔
      x = oneTraitEquilX p θ ∧ (θ + 1 / p.κ) ^ 2 = oneTraitDiscriminant p := by
  have hc_ne : oneTraitComp p θ ≠ 0 := (oneTraitComp_pos hc₀ θ).ne'
  have hw2 : p.w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hκ2 : p.κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  have hG_iff : oneTraitG p x θ = 1 ↔ x = oneTraitEquilX p θ := by
    have hb_pos : 0 < oneTraitBirth p θ := oneTraitBirth_pos hb₀ θ
    have hb_ne : oneTraitBirth p θ ≠ 0 := hb_pos.ne'
    constructor
    · intro hG
      have hlog := congrArg Real.log hG
      rw [oneTraitG_apply, Real.log_mul hb_ne (Real.exp_ne_zero _), Real.log_exp,
        Real.log_one] at hlog
      have hlogb : Real.log (oneTraitBirth p θ) = Real.log p.b₀ - θ ^ 2 / (2 * p.w ^ 2) := by
        rw [oneTraitBirth_apply, Real.log_mul hb₀.ne' (Real.exp_ne_zero _), Real.log_exp]
        ring
      rw [oneTraitEquilX_apply, eq_div_iff hc_ne]
      linarith
    · rintro rfl
      rw [oneTraitG_apply, oneTraitBirth_apply, oneTraitEquilX_apply,
        show -oneTraitComp p θ * ((Real.log p.b₀ - θ ^ 2 / (2 * p.w ^ 2)) / oneTraitComp p θ) =
          -(Real.log p.b₀ - θ ^ 2 / (2 * p.w ^ 2)) by field_simp [hc_ne],
        mul_assoc, ← Real.exp_add]
      have hexp0 : -θ ^ 2 / (2 * p.w ^ 2) + -(Real.log p.b₀ - θ ^ 2 / (2 * p.w ^ 2)) =
          -Real.log p.b₀ := by ring
      rw [hexp0, Real.exp_neg, Real.exp_log hb₀, mul_inv_cancel₀ hb₀.ne']
  constructor
  · rintro ⟨hG, hS⟩
    have hx := hG_iff.mp hG
    refine ⟨hx, ?_⟩
    rw [hx, oneTraitScoreG_apply, oneTraitEquilX_apply,
      show p.κ * oneTraitComp p θ * ((Real.log p.b₀ - θ ^ 2 / (2 * p.w ^ 2)) / oneTraitComp p θ) =
        p.κ * (Real.log p.b₀ - θ ^ 2 / (2 * p.w ^ 2)) by field_simp [hc_ne]] at hS
    rw [oneTraitDiscriminant_apply]
    have hmul : (-2 * p.w ^ 2 / p.κ) *
        (-θ / p.w ^ 2 + p.κ * (Real.log p.b₀ - θ ^ 2 / (2 * p.w ^ 2))) = 0 := by
      rw [hS, mul_zero]
    have halg : (-2 * p.w ^ 2 / p.κ) *
        (-θ / p.w ^ 2 + p.κ * (Real.log p.b₀ - θ ^ 2 / (2 * p.w ^ 2))) =
        (θ + 1 / p.κ) ^ 2 - (1 / p.κ ^ 2 + 2 * p.w ^ 2 * Real.log p.b₀) := by
      field_simp [hw2, hκ2]
      ring
    linarith
  · rintro ⟨hx, hsq⟩
    refine ⟨hG_iff.mpr hx, ?_⟩
    rw [hx, oneTraitScoreG_apply, oneTraitEquilX_apply,
      show p.κ * oneTraitComp p θ * ((Real.log p.b₀ - θ ^ 2 / (2 * p.w ^ 2)) / oneTraitComp p θ) =
        p.κ * (Real.log p.b₀ - θ ^ 2 / (2 * p.w ^ 2)) by field_simp [hc_ne]]
    rw [oneTraitDiscriminant_apply] at hsq
    have halg : (-2 * p.w ^ 2 / p.κ) *
        (-θ / p.w ^ 2 + p.κ * (Real.log p.b₀ - θ ^ 2 / (2 * p.w ^ 2))) =
        (θ + 1 / p.κ) ^ 2 - (1 / p.κ ^ 2 + 2 * p.w ^ 2 * Real.log p.b₀) := by
      field_simp [hw2, hκ2]
      ring
    have hmul : (-2 * p.w ^ 2 / p.κ) *
        (-θ / p.w ^ 2 + p.κ * (Real.log p.b₀ - θ ^ 2 / (2 * p.w ^ 2))) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (div_ne_zero (mul_ne_zero (by norm_num) hw2) hκ)

/-- Proposition 3.3, Case 1 (`Paper1_edited.tex:453`):
if $\xi_1 < 0$, the Darwinian system (Equation (3.1)) has no nontrivial ($x \neq 0$) fixed point. -/
theorem prop_oneTraitFixedPoints_neg {p : OneTraitParams} (hb₀ : 0 < p.b₀) (hc₀ : 0 < p.c₀)
    (hw : p.w ≠ 0) (hκ : p.κ ≠ 0) (hσ : p.σ ≠ 0) (hdisc : oneTraitDiscriminant p < 0) :
    ¬ ∃ state : ℝ × ℝ, state.1 ≠ 0 ∧ oneTraitStep p state = state := by
  rintro ⟨⟨x, θ⟩, hx, hstep⟩
  have hGs := ((oneTraitStep_eq_self_iff hb₀ hx hσ).1.mp hstep)
  have hsq := ((equil_system_iff_sq hb₀ hc₀ hw hκ x θ).mp hGs).2
  linarith [sq_nonneg (θ + 1 / p.κ)]

/-- Proposition 3.3, Case 2 (`Paper1_edited.tex:454-455`):
if $\xi_1 = 0$, the unique nontrivial ($x \neq 0$) fixed point is
$(x_*(-1/\kappa), -1/\kappa)$, and $x_*(-1/\kappa) \neq 0$. -/
theorem prop_oneTraitFixedPoints_zero {p : OneTraitParams} (hb₀ : 0 < p.b₀) (hc₀ : 0 < p.c₀)
    (hw : p.w ≠ 0) (hκ : p.κ ≠ 0) (hσ : p.σ ≠ 0) (hdisc : oneTraitDiscriminant p = 0) :
    oneTraitEquilX p (-1 / p.κ) ≠ 0 ∧
      ∀ state : ℝ × ℝ, (state.1 ≠ 0 ∧ oneTraitStep p state = state) ↔
        state = (oneTraitEquilX p (-1 / p.κ), -1 / p.κ) := by
  have hc_ne : oneTraitComp p (-1 / p.κ) ≠ 0 := (oneTraitComp_pos hc₀ _).ne'
  have hw2 : p.w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hκ2 : p.κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  have hlog : Real.log p.b₀ = -1 / (2 * p.w ^ 2 * p.κ ^ 2) := by
    rw [oneTraitDiscriminant_apply] at hdisc
    have hmul : (2 * p.w ^ 2) * Real.log p.b₀ = -1 / p.κ ^ 2 := by
      linarith [show -1 / p.κ ^ 2 = -(1 / p.κ ^ 2) by ring]
    calc
      Real.log p.b₀ = ((2 * p.w ^ 2) * Real.log p.b₀) / (2 * p.w ^ 2) := by field_simp [hw2]
      _ = (-1 / p.κ ^ 2) / (2 * p.w ^ 2) := by rw [hmul]
      _ = -1 / (2 * p.w ^ 2 * p.κ ^ 2) := by field_simp [hw2, hκ2]
  have hx_ne : oneTraitEquilX p (-1 / p.κ) ≠ 0 := by
    rw [oneTraitEquilX_apply, hlog]
    refine div_ne_zero ?_ hc_ne
    intro hnum
    have hzero : (-1 / (2 * p.w ^ 2 * p.κ ^ 2) - (-1 / p.κ) ^ 2 / (2 * p.w ^ 2)) *
        (p.w ^ 2 * p.κ ^ 2) = 0 := by rw [hnum, zero_mul]
    have hid : (-1 / (2 * p.w ^ 2 * p.κ ^ 2) - (-1 / p.κ) ^ 2 / (2 * p.w ^ 2)) *
        (p.w ^ 2 * p.κ ^ 2) = -1 := by
      field_simp [hw2, hκ2]
      ring
    linarith
  refine ⟨hx_ne, fun ⟨x, θ⟩ ↦ ?_⟩
  constructor
  · rintro ⟨hx, hstep⟩
    have ⟨hx_eq, hsq⟩ := (equil_system_iff_sq hb₀ hc₀ hw hκ x θ).mp
      ((oneTraitStep_eq_self_iff hb₀ hx hσ).1.mp hstep)
    rw [hdisc] at hsq
    have hθ0 := sq_eq_zero_iff.mp hsq
    have hθ : θ = -1 / p.κ := by linarith [show -1 / p.κ = -(1 / p.κ) by ring]
    subst hθ
    rw [hx_eq]
  · intro heq
    cases heq
    refine ⟨hx_ne, (oneTraitStep_eq_self_iff hb₀ hx_ne hσ).1.mpr ?_⟩
    exact (equil_system_iff_sq hb₀ hc₀ hw hκ _ _).mpr ⟨rfl, by rw [hdisc]; ring⟩

/-- In the zero-discriminant branch $\xi_1 = 0$ of Proposition 3.3, the unique equilibrium
density $x_*(-1/\kappa)$ is strictly negative. -/
theorem oneTraitEquilX_neg_of_discriminant_zero {p : OneTraitParams} (hc₀ : 0 < p.c₀)
    (hw : p.w ≠ 0) (hκ : p.κ ≠ 0) (hdisc : oneTraitDiscriminant p = 0) :
    oneTraitEquilX p (-1 / p.κ) < 0 := by
  have hc_pos : 0 < oneTraitComp p (-1 / p.κ) := oneTraitComp_pos hc₀ _
  have hw2 : p.w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hκ2 : p.κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  have hlog : Real.log p.b₀ = -1 / (2 * p.w ^ 2 * p.κ ^ 2) := by
    rw [oneTraitDiscriminant_apply] at hdisc
    have hmul : (2 * p.w ^ 2) * Real.log p.b₀ = -1 / p.κ ^ 2 := by
      linarith [show -1 / p.κ ^ 2 = -(1 / p.κ ^ 2) by ring]
    calc
      Real.log p.b₀ = ((2 * p.w ^ 2) * Real.log p.b₀) / (2 * p.w ^ 2) := by field_simp [hw2]
      _ = (-1 / p.κ ^ 2) / (2 * p.w ^ 2) := by rw [hmul]
      _ = -1 / (2 * p.w ^ 2 * p.κ ^ 2) := by field_simp [hw2, hκ2]
  rw [oneTraitEquilX_apply, hlog]
  refine div_neg_of_neg_of_pos ?_ hc_pos
  have hnum : -1 / (2 * p.w ^ 2 * p.κ ^ 2) - (-1 / p.κ) ^ 2 / (2 * p.w ^ 2) =
      -(1 / (p.w ^ 2 * p.κ ^ 2)) := by
    field_simp [hw2, hκ2]
    ring
  rw [hnum]
  exact neg_neg_iff_pos.mpr (by positivity)

/-- Proposition 3.3, Case 3 (`Paper1_edited.tex:456-457`):
if $\xi_1 > 0$, the solutions to $G(x, \theta) = 1 \wedge g(x, \theta) = 0$ are precisely
$(x_{*+}, \theta_{*+})$ and $(x_{*-}, \theta_{*-})$, which are distinct and both nontrivial
($x \neq 0$) whenever $b_0 \neq 1$. -/
theorem prop_oneTraitFixedPoints_pos {p : OneTraitParams} (hb₀ : 0 < p.b₀) (hc₀ : 0 < p.c₀)
    (hw : p.w ≠ 0) (hκ : p.κ ≠ 0) (hdisc : 0 < oneTraitDiscriminant p) :
    (oneTraitEquilX p (oneTraitEquilThetaPlus p), oneTraitEquilThetaPlus p) ≠
        (oneTraitEquilX p (oneTraitEquilThetaMinus p), oneTraitEquilThetaMinus p) ∧
      (∀ x θ : ℝ, (oneTraitG p x θ = 1 ∧ oneTraitScoreG p x θ = 0) ↔
        (x, θ) = (oneTraitEquilX p (oneTraitEquilThetaPlus p), oneTraitEquilThetaPlus p) ∨
          (x, θ) = (oneTraitEquilX p (oneTraitEquilThetaMinus p), oneTraitEquilThetaMinus p)) ∧
      (p.b₀ ≠ 1 →
        oneTraitEquilX p (oneTraitEquilThetaPlus p) ≠ 0 ∧
          oneTraitEquilX p (oneTraitEquilThetaMinus p) ≠ 0) := by
  have hsqrt_pos : 0 < Real.sqrt (oneTraitDiscriminant p) := Real.sqrt_pos.mpr hdisc
  have hne : (oneTraitEquilX p (oneTraitEquilThetaPlus p), oneTraitEquilThetaPlus p) ≠
      (oneTraitEquilX p (oneTraitEquilThetaMinus p), oneTraitEquilThetaMinus p) := by
    intro heq
    have hθ := congrArg Prod.snd heq
    simp only [oneTraitEquilThetaPlus_apply, oneTraitEquilThetaMinus_apply] at hθ
    linarith
  have hsol : ∀ x θ : ℝ, (oneTraitG p x θ = 1 ∧ oneTraitScoreG p x θ = 0) ↔
      (x, θ) = (oneTraitEquilX p (oneTraitEquilThetaPlus p), oneTraitEquilThetaPlus p) ∨
        (x, θ) = (oneTraitEquilX p (oneTraitEquilThetaMinus p), oneTraitEquilThetaMinus p) := by
    intro x θ
    rw [equil_system_iff_sq hb₀ hc₀ hw hκ x θ, ← Real.sq_sqrt hdisc.le,
      sq_eq_sq_iff_eq_or_eq_neg]
    simp only [Prod.mk.injEq, oneTraitEquilThetaPlus_apply, oneTraitEquilThetaMinus_apply]
    have hneg : -1 / p.κ = -(1 / p.κ) := by ring
    constructor
    · rintro ⟨hx, hplus | hminus⟩
      · left
        have hθ : θ = -1 / p.κ + Real.sqrt (oneTraitDiscriminant p) := by linarith
        exact ⟨by rw [hx, hθ], hθ⟩
      · right
        have hθ : θ = -1 / p.κ - Real.sqrt (oneTraitDiscriminant p) := by linarith
        exact ⟨by rw [hx, hθ], hθ⟩
    · rintro (⟨hx, hθ⟩ | ⟨hx, hθ⟩)
      · subst hθ; exact ⟨hx, Or.inl (by ring)⟩
      · subst hθ; exact ⟨hx, Or.inr (by ring)⟩
  have hnontriv : p.b₀ ≠ 1 →
      oneTraitEquilX p (oneTraitEquilThetaPlus p) ≠ 0 ∧
        oneTraitEquilX p (oneTraitEquilThetaMinus p) ≠ 0 := by
    intro hb1
    have hlog_ne : Real.log p.b₀ ≠ 0 := by
      intro h
      have hexp := congrArg Real.exp h
      rw [Real.exp_log hb₀, Real.exp_zero] at hexp
      exact hb1 hexp
    have hzero_x : ∀ θ : ℝ, oneTraitScoreG p 0 θ = 0 → oneTraitEquilX p θ = 0 → False := by
      intro θ hS hx0
      rw [oneTraitScoreG_apply, mul_zero, add_zero, div_eq_zero_iff] at hS
      have hθ0 : θ = 0 := neg_eq_zero.mp (hS.resolve_right (pow_ne_zero 2 hw))
      rw [hθ0, oneTraitEquilX_apply, div_eq_zero_iff] at hx0
      have hnum0 : Real.log p.b₀ - 0 ^ 2 / (2 * p.w ^ 2) = 0 :=
        hx0.resolve_right (oneTraitComp_pos hc₀ 0).ne'
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        sub_zero] at hnum0
      exact hlog_ne hnum0
    refine ⟨fun hx0 ↦ ?_, fun hx0 ↦ ?_⟩
    · have hS := ((hsol _ _).mpr (Or.inl rfl)).2
      rw [hx0] at hS
      exact hzero_x _ hS hx0
    · have hS := ((hsol _ _).mpr (Or.inr rfl)).2
      rw [hx0] at hS
      exact hzero_x _ hS hx0
  exact ⟨hne, hsol, hnontriv⟩

/-- Joint non-vacuity check on `paperExampleParams`
(`w = 3, κ = 3, b₀ = 10, c₀ = 0.5, u = 1, σ = 5`): all standing regularity hypotheses hold,
$\xi_1 > 0$, and both equilibria are distinct nontrivial fixed points of
`oneTraitStep paperExampleParams`. -/
theorem paperExampleParams_joint_nonvacuity :
    0 < paperExampleParams.b₀ ∧ 0 < paperExampleParams.c₀ ∧
      paperExampleParams.w ≠ 0 ∧ paperExampleParams.κ ≠ 0 ∧ paperExampleParams.σ ≠ 0 ∧
      0 < oneTraitDiscriminant paperExampleParams ∧
      oneTraitEquilX paperExampleParams (oneTraitEquilThetaPlus paperExampleParams) ≠ 0 ∧
      oneTraitEquilX paperExampleParams (oneTraitEquilThetaMinus paperExampleParams) ≠ 0 ∧
      oneTraitStep paperExampleParams
        (oneTraitEquilX paperExampleParams (oneTraitEquilThetaPlus paperExampleParams),
          oneTraitEquilThetaPlus paperExampleParams) =
        (oneTraitEquilX paperExampleParams (oneTraitEquilThetaPlus paperExampleParams),
          oneTraitEquilThetaPlus paperExampleParams) ∧
      oneTraitStep paperExampleParams
        (oneTraitEquilX paperExampleParams (oneTraitEquilThetaMinus paperExampleParams),
          oneTraitEquilThetaMinus paperExampleParams) =
        (oneTraitEquilX paperExampleParams (oneTraitEquilThetaMinus paperExampleParams),
          oneTraitEquilThetaMinus paperExampleParams) := by
  have hb₀ : 0 < paperExampleParams.b₀ := by simp [paperExampleParams]
  have hc₀ : 0 < paperExampleParams.c₀ := by simp [paperExampleParams]
  have hw : paperExampleParams.w ≠ 0 := by simp [paperExampleParams]
  have hκ : paperExampleParams.κ ≠ 0 := by simp [paperExampleParams]
  have hσ : paperExampleParams.σ ≠ 0 := by simp [paperExampleParams]
  have hb1 : paperExampleParams.b₀ ≠ 1 := by simp [paperExampleParams]
  have hlog_pos : 0 < Real.log paperExampleParams.b₀ := by
    simp only [paperExampleParams]
    exact Real.log_pos (by norm_num)
  have hdisc : 0 < oneTraitDiscriminant paperExampleParams := by
    rw [oneTraitDiscriminant_apply]
    have hw2 : 0 < paperExampleParams.w ^ 2 := sq_pos_of_ne_zero hw
    have hκ2 : 0 < paperExampleParams.κ ^ 2 := sq_pos_of_ne_zero hκ
    positivity
  obtain ⟨_, hsol, hnontriv⟩ := prop_oneTraitFixedPoints_pos hb₀ hc₀ hw hκ hdisc
  obtain ⟨hx_plus, hx_minus⟩ := hnontriv hb1
  refine ⟨hb₀, hc₀, hw, hκ, hσ, hdisc, hx_plus, hx_minus, ?_, ?_⟩
  · exact (oneTraitStep_eq_self_iff hb₀ hx_plus hσ).1.mpr ((hsol _ _).mpr (Or.inl rfl))
  · exact (oneTraitStep_eq_self_iff hb₀ hx_minus hσ).1.mpr ((hsol _ _).mpr (Or.inr rfl))

/-- Counterexample showing that Equation (3.3) written without $b'(\theta)$
(`Paper1_edited.tex:427`) fails at a genuine positive nontrivial equilibrium of the Gaussian
birth-rate model, namely `paperExampleParams` at $(x_{*+}, \theta_{*+})$. -/
theorem oneTrait_cond_missing_deriv_counterexample :
    let p : OneTraitParams := paperExampleParams
    let θ : ℝ := oneTraitEquilThetaPlus p
    let x : ℝ := oneTraitEquilX p θ
    0 < p.b₀ ∧ 0 < p.c₀ ∧ p.w ≠ 0 ∧ p.κ ≠ 0 ∧ p.σ ≠ 0 ∧
      0 < x ∧ oneTraitStep p (x, θ) = (x, θ) ∧
      Real.log (oneTraitBirth p θ) / oneTraitComp p θ ≠
        1 / (oneTraitBirth p θ * deriv (oneTraitComp p) θ) := by
  dsimp only
  obtain ⟨hb₀, hc₀, hw, hκ, hσ, _, hx_ne, _, hstep, _⟩ := paperExampleParams_joint_nonvacuity
  set p : OneTraitParams := paperExampleParams
  set θ : ℝ := oneTraitEquilThetaPlus p
  set x : ℝ := oneTraitEquilX p θ
  have hGs := (oneTraitStep_eq_self_iff hb₀ hx_ne hσ).1.mp hstep
  have hlogb_pos : 0 < Real.log p.b₀ := by
    simp only [p, paperExampleParams]
    exact Real.log_pos (by norm_num)
  have hκ_pos : 0 < p.κ := by norm_num [p, paperExampleParams]
  have hw2_pos : 0 < p.w ^ 2 := sq_pos_of_ne_zero hw
  have hdisc_gt : 1 / p.κ ^ 2 < oneTraitDiscriminant p := by
    rw [oneTraitDiscriminant_apply]
    linarith [mul_pos (by positivity : 0 < 2 * p.w ^ 2) hlogb_pos]
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    rw [oneTraitEquilThetaPlus_apply]
    have hsqrt_gt : 1 / p.κ < Real.sqrt (oneTraitDiscriminant p) := by
      have hsq : Real.sqrt (1 / p.κ ^ 2) = 1 / p.κ := by
        rw [one_div, Real.sqrt_inv, Real.sqrt_sq hκ_pos.le, one_div]
      rw [← hsq]
      exact Real.sqrt_lt_sqrt (by positivity) hdisc_gt
    rw [neg_div]
    linarith
  have hc_pos : 0 < oneTraitComp p θ := oneTraitComp_pos hc₀ θ
  have hx_pos : 0 < x := by
    have hscore := hGs.2
    rw [oneTraitScoreG_apply, neg_div] at hscore
    have hmul : p.κ * oneTraitComp p θ * x = θ / p.w ^ 2 := by linarith
    have hmul_pos : 0 < p.κ * oneTraitComp p θ * x := hmul ▸ div_pos hθ_pos hw2_pos
    exact pos_of_mul_pos_right hmul_pos (mul_pos hκ_pos hc_pos).le
  have hlhs_pos : 0 < Real.log (oneTraitBirth p θ) / oneTraitComp p θ := by
    have hcx := ((oneTraitStep_eq_self_iff hb₀ hx_ne hσ).2.mp hGs).1
    rw [← hcx, mul_div_cancel_left₀ _ hc_pos.ne']
    exact hx_pos
  have hrhs_neg : 1 / (oneTraitBirth p θ * deriv (oneTraitComp p) θ) < 0 := by
    rw [deriv_oneTraitComp]
    have hden_neg : oneTraitBirth p θ * (-p.κ * oneTraitComp p θ) < 0 :=
      mul_neg_of_pos_of_neg (oneTraitBirth_pos hb₀ θ)
        (mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr hκ_pos) hc_pos)
    exact div_neg_of_pos_of_neg one_pos hden_neg
  exact ⟨hb₀, hc₀, hw, hκ, hσ, hx_pos, hstep, ne_of_gt (lt_trans hrhs_neg hlhs_pos)⟩

/-- Counterexample showing that omitting the square on $\theta_*^2$ in the numerator of $x_*$
(`Paper1_edited.tex:455, 457`) violates $G(x_*, \theta_*) = 1$, e.g. at
$w = 1, \kappa = 1, b_0 = e^{-1/2}, c_0 = 1, u = 0$. -/
theorem prop33_missing_square_counterexample :
    let p : OneTraitParams := ⟨Real.exp (-1 / 2), 1, 1, 1, 0, 1⟩
    let θStar : ℝ := -1 / p.κ
    let xBuggy : ℝ := (Real.log p.b₀ - θStar / (2 * p.w ^ 2)) / oneTraitComp p θStar
    0 < p.b₀ ∧ 0 < p.c₀ ∧ p.w ≠ 0 ∧ p.κ ≠ 0 ∧ p.σ ≠ 0 ∧
      oneTraitDiscriminant p = 0 ∧
      oneTraitG p xBuggy θStar ≠ 1 := by
  dsimp only
  refine ⟨Real.exp_pos _, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [oneTraitDiscriminant_apply, Real.log_exp]
    norm_num
  · rw [Real.log_exp]
    simp only [oneTraitG_apply, oneTraitBirth_apply, oneTraitComp_apply]
    norm_num [← Real.exp_add]

end Proposition33

section ExponentialSpecialCaseAndDiscussion

/-- Fitness function $G(x, \theta) = \theta e^{-\theta x}$ in the exponential special case
$b(\theta) = c_u(\theta) = \theta$ (`Paper1_edited.tex:480-483`). -/
@[expose] noncomputable def expSpecialG (x θ : ℝ) : ℝ :=
  θ * Real.exp (-θ * x)

/-- Log-fitness $\lambda(x, \theta) = \ln(\theta e^{-\theta x})$ (`Paper1_edited.tex:484`). -/
@[expose] noncomputable def expSpecialLogG (x θ : ℝ) : ℝ :=
  Real.log (expSpecialG x θ)

/-- Score function $g(x, \theta) = \theta^{-1} - x$ (`Paper1_edited.tex:485`). -/
@[expose] noncomputable def expSpecialScoreG (x θ : ℝ) : ℝ :=
  θ⁻¹ - x

/-- Second trait derivative $h(x, \theta) = -\theta^{-2}$ (`Paper1_edited.tex:486`). -/
@[expose] noncomputable def expSpecialHessG (_x θ : ℝ) : ℝ :=
  -(θ ^ 2)⁻¹

/-- Discrete evolutionary step for $b(\theta) = c_u(\theta) = \theta$ (`Paper1_edited.tex:491`). -/
@[expose] noncomputable def expSpecialStep (σ : ℝ) (state : ℝ × ℝ) : ℝ × ℝ :=
  (state.1 * expSpecialG state.1 state.2, state.2 + σ ^ 2 * expSpecialScoreG state.1 state.2)

@[simp] lemma expSpecialG_apply (x θ : ℝ) :
    expSpecialG x θ = θ * Real.exp (-θ * x) := rfl

@[simp] lemma expSpecialLogG_apply (x θ : ℝ) :
    expSpecialLogG x θ = Real.log (expSpecialG x θ) := rfl

@[simp] lemma expSpecialScoreG_apply (x θ : ℝ) :
    expSpecialScoreG x θ = θ⁻¹ - x := rfl

@[simp] lemma expSpecialHessG_apply (x θ : ℝ) :
    expSpecialHessG x θ = -(θ ^ 2)⁻¹ := rfl

@[simp] lemma expSpecialStep_apply (σ : ℝ) (state : ℝ × ℝ) :
    expSpecialStep σ state =
      (state.1 * expSpecialG state.1 state.2,
        state.2 + σ ^ 2 * expSpecialScoreG state.1 state.2) := rfl

/-- Expanded log-fitness $\lambda(x, \theta) = \ln \theta - \theta x$ for $\theta > 0$. -/
theorem expSpecialLogG_eq {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    expSpecialLogG x θ = Real.log θ - θ * x := by
  rw [expSpecialLogG_apply, expSpecialG_apply, Real.log_mul hθ.ne' (Real.exp_ne_zero _),
    Real.log_exp]
  ring

/-- Trait derivatives $\partial_\theta \lambda(x, \theta) = g(x, \theta)$ and
$\partial_\theta g(x, \theta) = h(x, \theta)$ for $\theta > 0$ (`Paper1_edited.tex:484-486`). -/
theorem deriv_expSpecialLogG_and_scoreG {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    deriv (fun t ↦ expSpecialLogG x t) θ = expSpecialScoreG x θ ∧
      deriv (fun t ↦ expSpecialScoreG x t) θ = expSpecialHessG x θ := by
  have hlog_eq : (fun t ↦ expSpecialLogG x t) =ᶠ[𝓝 θ] (fun t ↦ Real.log t - t * x) := by
    filter_upwards [eventually_gt_nhds hθ] with t ht
    exact expSpecialLogG_eq ht x
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log t - t * x) (θ⁻¹ - x) θ := by
    convert (Real.hasDerivAt_log hθ.ne').sub ((hasDerivAt_id θ).mul_const x) using 1
    · ext t; simp [Pi.sub_apply]
    · ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ t⁻¹ - x) (-(θ ^ 2)⁻¹) θ := by
    convert (hasDerivAt_inv hθ.ne').sub_const x using 1
  exact ⟨(hd1.congr_of_eventuallyEq hlog_eq).deriv, hd2.deriv⟩

/-- Condition (Equation (3.3)) holds for $b(\theta) = c_u(\theta) = \theta$ at
$\theta_* = e$ (`Paper1_edited.tex:480`). -/
theorem expSpecial_cond_holds :
    Real.log (Real.exp 1) / Real.exp 1 =
      1 / (Real.exp 1 * deriv (fun t : ℝ ↦ t) (Real.exp 1)) := by
  rw [Real.log_exp, deriv_id'', mul_one, one_div]

/-- Fisher information $I(\theta) = -\mathbb{E}_X[h(X, \theta)] = \theta^{-2}$ for $\theta > 0$
in the exponential special case (`Paper1_edited.tex:489`). -/
theorem expSpecial_fisherInfo {θ : ℝ} (hθ : 0 < θ) :
    -(∫ x, expSpecialHessG x θ ∂ProbabilityTheory.expMeasure θ) = (θ ^ 2)⁻¹ ∧
      (InformationTheory.fisherInfo ProbabilityTheory.expMeasure θ).toReal = (θ ^ 2)⁻¹ := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure θ) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hθ
  refine ⟨?_, InformationTheory.toReal_fisherInfo_expMeasure hθ⟩
  simp only [expSpecialHessG_apply, integral_const, probReal_univ, one_smul, neg_neg]

/-- Interior equilibrium $E_1 = (e^{-1}, e)$ and extinction-population invariance for $\theta > 0$
in the exponential special case (`Paper1_edited.tex:491`). Note that $\theta = 0$ is a pole of
$g(x, \theta) = \theta^{-1} - x$ (`expSpecialStep_pole_tendsto_atTop`), whereas $(0, 0)$ is a
genuine singularity-free equilibrium in the Gaussian birth model
(`oneTraitStep_extinction_equilibrium`). -/
theorem expSpecialStep_equilibria (σ : ℝ) :
    expSpecialStep σ (Real.exp (-1), Real.exp 1) = (Real.exp (-1), Real.exp 1) ∧
      ∀ θ : ℝ, 0 < θ → (expSpecialStep σ (0, θ)).1 = 0 := by
  refine ⟨?_, fun θ _ ↦ ?_⟩
  · simp only [expSpecialStep_apply, expSpecialG_apply, expSpecialScoreG_apply]
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [show -Real.exp 1 * Real.exp (-1) = -1 by linarith, hprod, mul_one,
      Real.exp_neg 1, sub_self, mul_zero, add_zero]
  · simp only [expSpecialStep_apply, zero_mul]

/-- Singularity of the exponential special case at $(0, 0)$ (`Paper1_edited.tex:491`):
whenever $\sigma \neq 0$, the trait update $\theta + \sigma^2(\theta^{-1} - 0)$ diverges to
$+\infty$ as $\theta \to 0^+$. -/
theorem expSpecialStep_pole_tendsto_atTop {σ : ℝ} (hσ : σ ≠ 0) :
    Tendsto (fun θ : ℝ ↦ (expSpecialStep σ (0, θ)).2) (𝓝[>] 0) atTop := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hform : (fun θ : ℝ ↦ (expSpecialStep σ (0, θ)).2) =
      fun θ : ℝ ↦ θ + σ ^ 2 * θ⁻¹ := by
    ext θ; simp [expSpecialStep_apply, expSpecialScoreG_apply]
  rw [hform]
  refine tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) ?_
    (Tendsto.const_mul_atTop hσ2 tendsto_inv_nhdsGT_zero)
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  exact le_add_of_nonneg_left hθ.le

/-- Jacobian of `expSpecialStep σ` at the interior equilibrium $E_1 = (e^{-1}, e)$
(`Paper1_edited.tex:528-530`, Remark 3.4):
$D\Phi(e^{-1}, e)(\Delta x, \Delta \theta) =
  (0, -\sigma^2 \Delta x + (1 - \sigma^2 e^{-2}) \Delta \theta)$. -/
theorem expSpecialStep_hasFDerivAt_equil (σ : ℝ) :
    HasFDerivAt (expSpecialStep σ)
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod
        (-(σ ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 - σ ^ 2 / (Real.exp 1) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (Real.exp (-1), Real.exp 1) := by
  let p₀ : ℝ × ℝ := (Real.exp (-1), Real.exp 1)
  have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hprod1 : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p₀ :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ :=
    hasFDerivAt_snd
  have hexpArg : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.2 * p.1)
      (-(p₀.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p₀.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p₀ := by
    convert (hsnd.mul hfst).neg using 1
    · ext p; simp [neg_mul]
    · apply ContinuousLinearMap.ext; rintro ⟨dx, dθ⟩
      simp [add_comm]
  have hexp : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.exp (-p.2 * p.1))
      (Real.exp (-p₀.2 * p₀.1) •
        (-(p₀.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p₀.2 • ContinuousLinearMap.fst ℝ ℝ ℝ))) p₀ :=
    hexpArg.exp
  have hG : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 * Real.exp (-p.2 * p.1))
      (p₀.2 • (Real.exp (-p₀.2 * p₀.1) •
          (-(p₀.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p₀.2 • ContinuousLinearMap.fst ℝ ℝ ℝ))) +
        Real.exp (-p₀.2 * p₀.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ :=
    hsnd.mul hexp
  have hF1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * (p.2 * Real.exp (-p.2 * p.1)))
      (p₀.1 • (p₀.2 • (Real.exp (-p₀.2 * p₀.1) •
          (-(p₀.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p₀.2 • ContinuousLinearMap.fst ℝ ℝ ℝ))) +
        Real.exp (-p₀.2 * p₀.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (p₀.2 * Real.exp (-p₀.2 * p₀.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p₀ :=
    hfst.mul hG
  have hF1_zero : HasFDerivAt (fun p : ℝ × ℝ ↦ (expSpecialStep σ p).1)
      (0 : ℝ × ℝ →L[ℝ] ℝ) p₀ := by
    convert hF1 using 1
    · ext p; simp [expSpecialStep_apply, expSpecialG_apply]
    · apply ContinuousLinearMap.ext; rintro ⟨dx, dθ⟩
      have hpe : Real.exp (-p₀.2 * p₀.1) = Real.exp (-1) := by
        simp only [p₀, neg_mul, hprod1]
      simp only [zero_apply, add_apply, smul_apply, neg_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, hpe]
      simp only [p₀, Real.exp_neg 1]
      field_simp [he_ne]
      ring
  have hinv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2⁻¹)
      (-((p₀.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ :=
    (hasDerivAt_inv he_ne).comp_hasFDerivAt p₀ hsnd
  have hF2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (expSpecialStep σ p).2)
      (-(σ ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 - σ ^ 2 / (Real.exp 1) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
    convert hsnd.add ((hinv.sub hfst).const_mul (σ ^ 2)) using 1
    · ext p; simp [expSpecialStep_apply, expSpecialScoreG_apply]
    · apply ContinuousLinearMap.ext; rintro ⟨dx, dθ⟩
      simp only [add_apply, smul_apply, sub_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, p₀]
      ring
  exact hF1_zero.prodMk hF2

/-- Remark 3.4 (`Paper1_edited.tex:528-530`): the nontrivial eigenvalue of the Jacobian of
`expSpecialStep σ` at $(e^{-1}, e)$ is $\lambda(\sigma) = 1 - \sigma^2 e^{-2}$, which satisfies
$|\lambda(\sigma)| > 1$ (linear oscillatory instability) if and only if $|\sigma| > e\sqrt{2}$,
and $|\lambda(\sigma)| < 1$ if and only if $0 < |\sigma| < e\sqrt{2}$. -/
theorem expSpecialStep_instability_threshold (σ : ℝ) :
    (1 < |1 - σ ^ 2 / (Real.exp 1) ^ 2| ↔ Real.exp 1 * Real.sqrt 2 < |σ|) ∧
      (|1 - σ ^ 2 / (Real.exp 1) ^ 2| < 1 ↔
        0 < |σ| ∧ |σ| < Real.exp 1 * Real.sqrt 2) := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he2_pos : 0 < (Real.exp 1) ^ 2 := sq_pos_of_ne_zero he_pos.ne'
  have hrhs_nonneg : 0 ≤ Real.exp 1 * Real.sqrt 2 := mul_nonneg he_pos.le (Real.sqrt_nonneg 2)
  have hrhs_sq : (Real.exp 1 * Real.sqrt 2) ^ 2 = 2 * (Real.exp 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hratio_nonneg : 0 ≤ σ ^ 2 / (Real.exp 1) ^ 2 := div_nonneg (sq_nonneg σ) he2_pos.le
  have hsq_lt : (Real.exp 1 * Real.sqrt 2 < |σ|) ↔ 2 * (Real.exp 1) ^ 2 < σ ^ 2 := by
    rw [← hrhs_sq, ← sq_abs σ, sq_lt_sq, abs_of_nonneg hrhs_nonneg, abs_abs]
  have hsq_gt : (|σ| < Real.exp 1 * Real.sqrt 2) ↔ σ ^ 2 < 2 * (Real.exp 1) ^ 2 := by
    rw [← hrhs_sq, ← sq_abs σ, sq_lt_sq, abs_of_nonneg hrhs_nonneg, abs_abs]
  constructor
  · rw [hsq_lt]
    have h1 : 1 < |1 - σ ^ 2 / (Real.exp 1) ^ 2| ↔ 2 < σ ^ 2 / (Real.exp 1) ^ 2 := by
      rw [lt_abs]
      constructor
      · rintro (h | h) <;> linarith
      · intro h; right; linarith
    rw [h1, lt_div_iff₀ he2_pos]
  · rw [hsq_gt]
    have h1 : |1 - σ ^ 2 / (Real.exp 1) ^ 2| < 1 ↔
        0 < σ ^ 2 / (Real.exp 1) ^ 2 ∧ σ ^ 2 / (Real.exp 1) ^ 2 < 2 := by
      rw [abs_lt]
      constructor
      · rintro ⟨hlo, hhi⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h0, h2⟩; exact ⟨by linarith, by linarith⟩
    rw [h1, div_pos_iff_of_pos_right he2_pos, div_lt_iff₀ he2_pos, sq_pos_iff, abs_pos]

/-- Nonlinear oscillatory instability in Remark 3.4 (`Paper1_edited.tex:528-530`): when
$|\sigma| > e\sqrt{2}$, small trait perturbations $\delta \neq 0$ around $E_1 = (e^{-1}, e)$
reverse sign and amplify in a single step of `expSpecialStep σ`. -/
theorem expSpecialStep_local_oscillation {σ : ℝ} (hσ : Real.exp 1 * Real.sqrt 2 < |σ|) :
    ∀ᶠ δ : ℝ in 𝓝[≠] 0,
      ((expSpecialStep σ (Real.exp (-1), Real.exp 1 + δ)).2 - Real.exp 1) / δ < -1 ∧
        |δ| < |(expSpecialStep σ (Real.exp (-1), Real.exp 1 + δ)).2 - Real.exp 1| := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hthr := (expSpecialStep_instability_threshold σ).1.mpr hσ
  have hlam : 1 - σ ^ 2 / (Real.exp 1) ^ 2 < -1 := by
    have hle : 1 - σ ^ 2 / (Real.exp 1) ^ 2 ≤ 1 := by
      have : 0 ≤ σ ^ 2 / (Real.exp 1) ^ 2 := div_nonneg (sq_nonneg σ) (sq_nonneg _)
      linarith
    rw [lt_abs] at hthr
    rcases hthr with h | h <;> linarith
  have htend : Tendsto (fun δ : ℝ ↦ 1 - σ ^ 2 / (Real.exp 1 * (Real.exp 1 + δ)))
      (𝓝[≠] 0) (𝓝 (1 - σ ^ 2 / (Real.exp 1) ^ 2)) := by
    have hden : Tendsto (fun δ : ℝ ↦ Real.exp 1 * (Real.exp 1 + δ))
        (𝓝[≠] 0) (𝓝 ((Real.exp 1) ^ 2)) := by
      have hadd : Tendsto (fun δ : ℝ ↦ Real.exp 1 + δ) (𝓝 0) (𝓝 (Real.exp 1 + 0)) :=
        tendsto_const_nhds.add tendsto_id
      have hmul := (tendsto_const_nhds (x := Real.exp 1)).mul hadd
      rw [add_zero, ← sq] at hmul
      exact hmul.mono_left nhdsWithin_le_nhds
    have hdiv := (tendsto_const_nhds (x := σ ^ 2)).div hden (sq_pos_of_ne_zero he_pos.ne').ne'
    exact tendsto_const_nhds.sub hdiv
  have hev_lt : ∀ᶠ δ : ℝ in 𝓝[≠] 0, 1 - σ ^ 2 / (Real.exp 1 * (Real.exp 1 + δ)) < -1 :=
    htend (Iio_mem_nhds hlam)
  have hev_pos : ∀ᶠ δ : ℝ in 𝓝[≠] 0, 0 < Real.exp 1 + δ :=
    (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
      (Ioi_mem_nhds (by simpa using he_pos))
  filter_upwards [self_mem_nhdsWithin, hev_lt, hev_pos] with δ (hδ0 : δ ≠ 0) hlt hpos
  have hdiff : ((expSpecialStep σ (Real.exp (-1), Real.exp 1 + δ)).2 - Real.exp 1) / δ =
      1 - σ ^ 2 / (Real.exp 1 * (Real.exp 1 + δ)) := by
    simp only [expSpecialStep_apply, expSpecialScoreG_apply]
    rw [Real.exp_neg 1]
    have hsub : (Real.exp 1 + δ)⁻¹ - (Real.exp 1)⁻¹ =
        -δ / (Real.exp 1 * (Real.exp 1 + δ)) := by
      field_simp [he_pos.ne', hpos.ne']
      ring
    calc
      (Real.exp 1 + δ + σ ^ 2 * ((Real.exp 1 + δ)⁻¹ - (Real.exp 1)⁻¹) - Real.exp 1) / δ
          = (δ + σ ^ 2 * (-δ / (Real.exp 1 * (Real.exp 1 + δ)))) / δ := by rw [hsub]; ring_nf
      _ = 1 - σ ^ 2 / (Real.exp 1 * (Real.exp 1 + δ)) := by
          field_simp [hδ0, he_pos.ne', hpos.ne']
          ring
  refine ⟨hdiff ▸ hlt, ?_⟩
  have h1 : 1 < |((expSpecialStep σ (Real.exp (-1), Real.exp 1 + δ)).2 - Real.exp 1) / δ| := by
    rw [hdiff, lt_abs]
    right
    linarith
  rw [abs_div, one_lt_div (abs_pos.mpr hδ0)] at h1
  exact h1

/-- Monotonicity of $\ln$ equates global maximizers of a positive function $G(x, \cdot)$ on $\Omega$
with global maximizers of $\ln G(x, \cdot)$ on $\Omega$. -/
theorem isMaxOn_iff_isMaxOn_log {G : ℝ → ℝ → ℝ} {x : ℝ} {Ω : Set ℝ} {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ω) (hpos : ∀ θ ∈ Ω, 0 < G x θ) :
    IsMaxOn (fun θ ↦ G x θ) Ω θ₀ ↔ IsMaxOn (fun θ ↦ Real.log (G x θ)) Ω θ₀ := by
  refine ⟨fun hmax θ hθ ↦ ?_, fun hmax θ hθ ↦ ?_⟩
  · exact (Real.log_le_log_iff (hpos θ hθ) (hpos θ₀ hθ₀)).mpr (hmax hθ)
  · exact (Real.log_le_log_iff (hpos θ hθ) (hpos θ₀ hθ₀)).mp (hmax hθ)

/-- When $\ln G(x, \cdot)$ is concave on an open set $\Omega$ and differentiable at
$\theta_0 \in \Omega$, critical points of $\ln G(x, \cdot)$ are precisely global maximizers
of $G(x, \cdot)$ on $\Omega$. -/
theorem deriv_log_eq_zero_iff_isMaxOn_of_concaveOn {G : ℝ → ℝ → ℝ} {x : ℝ} {Ω : Set ℝ} {θ₀ : ℝ}
    (hΩ : IsOpen Ω) (hθ₀ : θ₀ ∈ Ω) (hpos : ∀ θ ∈ Ω, 0 < G x θ)
    (hconc : ConcaveOn ℝ Ω (fun θ ↦ Real.log (G x θ)))
    (hdiff : DifferentiableAt ℝ (fun θ ↦ Real.log (G x θ)) θ₀) :
    deriv (fun θ ↦ Real.log (G x θ)) θ₀ = 0 ↔ IsMaxOn (fun θ ↦ G x θ) Ω θ₀ := by
  rw [isMaxOn_iff_isMaxOn_log hθ₀ hpos]
  let f : ℝ → ℝ := fun θ ↦ Real.log (G x θ)
  change deriv f θ₀ = 0 ↔ IsMaxOn f Ω θ₀
  constructor
  · intro hderiv θ hθ
    by_cases hθ_eq : θ = θ₀
    · subst hθ_eq; exact le_rfl
    · have hline : HasDerivAt (fun t : ℝ ↦ θ₀ + t * (θ - θ₀)) (θ - θ₀) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (θ - θ₀)).const_add θ₀
      have hdiff' : HasDerivAt f (deriv f θ₀) (θ₀ + 0 * (θ - θ₀)) := by
        simpa [f] using hdiff.hasDerivAt
      have hcomp : HasDerivAt (fun t : ℝ ↦ f (θ₀ + t * (θ - θ₀))) (deriv f θ₀ * (θ - θ₀)) 0 := by
        simpa [Function.comp_def] using hdiff'.comp (0 : ℝ) hline
      have hslope : Tendsto (fun t : ℝ ↦ (f (θ₀ + t * (θ - θ₀)) - f θ₀) / t)
          (𝓝[>] 0) (𝓝 0) := by
        rw [hderiv, zero_mul, hasDerivAt_iff_tendsto_slope_zero] at hcomp
        simpa [div_eq_inv_mul] using
          hcomp.mono_left (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht))
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, f θ - f θ₀ ≤ (f (θ₀ + t * (θ - θ₀)) - f θ₀) / t := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have ht0 : 0 < t := ht.1
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
        have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
        have hcomb := hconc.2 hθ₀ hθ h1t ht0.le hsum
        have hpt : (1 - t) • θ₀ + t • θ = θ₀ + t * (θ - θ₀) := by
          simp only [smul_eq_mul]; ring
        rw [hpt] at hcomb
        simp only [smul_eq_mul] at hcomb
        rw [le_div_iff₀ ht0]
        linarith
      exact sub_nonpos.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hslope hev)
  · intro hmax
    exact (hmax.isLocalMax (hΩ.mem_nhds hθ₀)).hasDerivAt_eq_zero hdiff.hasDerivAt

/-- Counterexample showing that the Section 3.1 Discussion claim
$\mathrm{Argmax}_{\theta \in \Omega} G(x, \theta) =
  \mathrm{Argmin}_{\theta \in \Omega} \ln G(x, \theta)$
(`Paper1_edited.tex:543`) is false: at $x = 1$, $\theta = 1$ maximizes $\theta e^{-\theta}$ and
$\ln(\theta e^{-\theta})$ on $(0, \infty)$, and therefore does not minimize
$\ln(\theta e^{-\theta})$. -/
theorem discussion_argmin_log_counterexample :
    IsMaxOn (fun θ : ℝ ↦ θ * Real.exp (-θ * 1)) (Ioi (0 : ℝ)) 1 ∧
      IsMaxOn (fun θ : ℝ ↦ Real.log (θ * Real.exp (-θ * 1))) (Ioi (0 : ℝ)) 1 ∧
      ¬ IsMinOn (fun θ : ℝ ↦ Real.log (θ * Real.exp (-θ * 1))) (Ioi (0 : ℝ)) 1 := by
  have hmaxG : IsMaxOn (fun θ : ℝ ↦ θ * Real.exp (-θ * 1)) (Ioi (0 : ℝ)) 1 := by
    intro θ (_ : 0 < θ)
    have hle : θ ≤ Real.exp (θ - 1) := by
      linarith [Real.add_one_le_exp (θ - 1)]
    calc
      θ * Real.exp (-θ * 1) = θ * Real.exp (-θ) := by ring_nf
      _ ≤ Real.exp (θ - 1) * Real.exp (-θ) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = 1 * Real.exp (-1 * 1) := by
          rw [← Real.exp_add]
          ring_nf
  have hmaxLog : IsMaxOn (fun θ : ℝ ↦ Real.log (θ * Real.exp (-θ * 1))) (Ioi (0 : ℝ)) 1 :=
    (isMaxOn_iff_isMaxOn_log (G := fun x θ ↦ θ * Real.exp (-θ * x)) (x := 1)
      (by norm_num : (1 : ℝ) ∈ Ioi (0 : ℝ))
      (fun θ (hθ : 0 < θ) ↦ mul_pos hθ (Real.exp_pos _))).mp hmaxG
  refine ⟨hmaxG, hmaxLog, fun hmin ↦ ?_⟩
  have hle : Real.log (1 * Real.exp (-1 * 1)) ≤ Real.log (2 * Real.exp (-2 * 1)) :=
    hmin (show (2 : ℝ) ∈ Ioi (0 : ℝ) by norm_num)
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_one, Real.log_exp,
    Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hle
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  linarith

end ExponentialSpecialCaseAndDiscussion

end Papers.arxiv_2403_05044
