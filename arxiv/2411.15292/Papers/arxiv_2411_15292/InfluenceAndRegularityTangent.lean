module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Eaton, "Influence functions and
   regularity tangents for efficient active learning", arXiv:2411.15292 (v2),
   https://arxiv.org/abs/2411.15292. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Variance

/-!
# Influence Functions, Regularity Tangents, and Active Learning Heuristics

This module formalizes Sections 2.4, 3.1, 3.3 (the total influence identity), and 3.4 of
Frederik Eaton, *"Influence functions and regularity tangents for efficient active learning"*
(`arXiv:2411.15292v2`).

## Main declarations

* `Papers.arxiv_2411_15292.extremumSensitivity`,
  `Papers.arxiv_2411_15292.hasStrictFDerivAt_implicitOptimizer`: implicit-function sensitivity
  `dθ*/dt = -H⁻¹ v` of stationary points via `HasStrictFDerivAt.implicitFunctionOfProdDomain`.
* `Papers.arxiv_2411_15292.upweightParamInfluence`,
  `Papers.arxiv_2411_15292.upweightLossInfluence`,
  `Papers.arxiv_2411_15292.upweightLossInfluence_symm`,
  `Papers.arxiv_2411_15292.loocvPerturbationApprox`,
  `Papers.arxiv_2411_15292.upweightLossInfluence_hessian_vs_inv_counterexample`: Koh–Liang parameter
  and loss influence functions, symmetry under self-adjoint inverse Hessian, and leave-one-out
  cross-validation perturbation approximation `G_pert(s)`.
* `Papers.arxiv_2411_15292.olsLinearQueryHeuristic_eq_zero`,
  `Papers.arxiv_2411_15292.olsSquaredTotalInfluence_expectation`: exact Gaussian label
  expectations under `ProbabilityTheory.gaussianReal μ v`, showing the linear query heuristic
  vanishes (`Q(x) = 0`) while the squared total influence has expectation `4 v ⟪σ_T, H⁻¹ x⟫²`.
* `Papers.arxiv_2411_15292.regularityTangent`,
  `Papers.arxiv_2411_15292.lossRegularityDeriv`,
  `Papers.arxiv_2411_15292.squaredLossDerivative`,
  `Papers.arxiv_2411_15292.regularityInfluence`,
  `Papers.arxiv_2411_15292.regularityTangent_duality`,
  `Papers.arxiv_2411_15292.twoParam_extremum_duality`,
  `Papers.arxiv_2411_15292.bilinear_extremum_duality`,
  `Papers.arxiv_2411_15292.restrictedL2_regularityInfluence_eq`: regularity tangent
  `θ̇* = -H⁻¹ ρ`, adjoint duality `dL(z, θ*)/ds = I_{up,reg}(z)`, two-parameter extremum
  duality, and restricted `L₂` regularizer specialization.
* `Papers.arxiv_2411_15292.totalInfluence_eq_neg_regularityTangent`,
  `Papers.arxiv_2411_15292.squaredTotalInfluence_eq_sq_sld`: equality between total dataset
  influence `∑ᵢ I_{up,loss}(z, zᵢ)` and `-s · dL(z, θ*)/ds` at stationarity.
* `Papers.arxiv_2411_15292.sharedTemplate_regularityTangent_chain`,
  `Papers.arxiv_2411_15292.multiUserRegularizer`,
  `Papers.arxiv_2411_15292.multiUser_regularityTangent_duality`: hierarchical shared-template
  chain rule and block-separable per-user sub-regularity duality.

## Source correspondence

* `rt-preprint.tex` Section 2.4 (`sec:defs`, lines 567–871): implicit-function extremum
  sensitivity, Koh–Liang influence functions `I_{up,params}` and `I_{up,loss}`, LOOCV perturbation
  `G_pert(s)` (`sec:for-cv`, lines 649–708), and active learning Gaussian expectations
  (`sec:in-active`, lines 710–871).
* `rt-preprint.tex` Section 3.1 (`sec:reg-tans`, lines 876–1003): regularity tangents, loss
  regularity derivative, squared loss derivative heuristic, two-parameter extremum duality, and
  restricted `L₂` complexity gradient.
* `rt-preprint.tex` Section 3.3 (`sec:obs`, lines 1132–1187; also Section 2.4, lines 823–851):
  total influence equals negative regularity tangent at stationarity, and `H⁻¹` omission in
  Section 3.3 `I_{up,loss}` display formulas.
* `rt-preprint.tex` Section 3.4 (`sec:reg-multi-user`, lines 1212–1505): shared-template
  regularity tangent decomposition and per-user sub-regularity objective.
-/

public section

open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2411_15292

section ExtremumSensitivity

/-- First-order extremum sensitivity `-H⁻¹ v` of a stationary point with Hessian `H` and mixed
second derivative `v = ∂²f / (∂θ ∂t)`. -/
noncomputable def extremumSensitivity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E →L[ℝ] E) (v : E) : E :=
  -(H.inverse v)

theorem extremumSensitivity_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E →L[ℝ] E) (v : E) :
    extremumSensitivity H v = -(H.inverse v) := by
  unfold extremumSensitivity; rfl

/-- When `H` is invertible, `H (extremumSensitivity H v) = -v`. -/
theorem apply_extremumSensitivity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E →L[ℝ] E} (hH : H.IsInvertible) (v : E) :
    H (extremumSensitivity H v) = -v := by
  rw [extremumSensitivity_def, map_neg, neg_inj]
  exact ((hH.inverse_apply_eq (x := H.inverse v) (y := v)).mp rfl).symm

/-- Symmetry of the second Fréchet derivative of a scalar objective `f : E → ℝ` implies symmetry
of any continuous linear Hessian operator `H` representing `fderiv ℝ (fderiv ℝ f) θ`. -/
theorem isSymmetric_hessian_of_isSymmSndFDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {θ : E} (hf : IsSymmSndFDerivAt ℝ f θ)
    {H : E →L[ℝ] E} (hH : ∀ u v : E, ⟪H u, v⟫_ℝ = fderiv ℝ (fderiv ℝ f) θ u v) :
    (H : E →ₗ[ℝ] E).IsSymmetric := by
  intro u v
  rw [ContinuousLinearMap.coe_coe, hH u v, hf.eq u v, ← hH v u, real_inner_comm]

/-- The inverse of a symmetric invertible continuous linear operator is symmetric. -/
theorem isSymmetric_inverse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : E →L[ℝ] E} (hSymm : (H : E →ₗ[ℝ] E).IsSymmetric) (hInv : H.IsInvertible) :
    (H.inverse : E →ₗ[ℝ] E).IsSymmetric := by
  intro u v
  have hu : H (H.inverse u) = u :=
    ((hInv.inverse_apply_eq (x := H.inverse u) (y := u)).mp rfl).symm
  have hv : H (H.inverse v) = v :=
    ((hInv.inverse_apply_eq (x := H.inverse v) (y := v)).mp rfl).symm
  calc
    ⟪H.inverse u, v⟫_ℝ
        = ⟪H.inverse u, H (H.inverse v)⟫_ℝ := by rw [hv]
    _ = ⟪H (H.inverse u), H.inverse v⟫_ℝ :=
          (hSymm.apply_clm (H.inverse u) (H.inverse v)).symm
    _ = ⟪u, H.inverse v⟫_ℝ := by rw [hu]

/-- Cauchy's extremum sensitivity formula via the implicit function theorem: if `g (t, θ)` is
strictly differentiable at `(t₀, θStar)` with `g (t₀, θStar) = 0` and invertible parameter
Jacobian `H = dg ∘L .inr ℝ ℝ E`, then near `t₀` there is an implicit stationary curve `θCurve`
with `θCurve t₀ = θStar`, `g (t, θCurve t) = 0`, and derivative `-H⁻¹ (dg (1, 0))` at `t₀`. -/
theorem hasStrictFDerivAt_implicitOptimizer {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ × E → E} {dg : ℝ × E →L[ℝ] E}
    {t₀ : ℝ} {θStar : E} (hg0 : g (t₀, θStar) = 0)
    (dfu : HasStrictFDerivAt g dg (t₀, θStar))
    (hH : (dg ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible) :
    ∃ θCurve : ℝ → E,
      (∀ᶠ t in 𝓝 t₀, g (t, θCurve t) = 0) ∧
      θCurve t₀ = θStar ∧
      HasStrictFDerivAt θCurve
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (extremumSensitivity (dg ∘L ContinuousLinearMap.inr ℝ ℝ E) (dg (1, 0)))) t₀ ∧
      deriv θCurve t₀ =
        extremumSensitivity (dg ∘L ContinuousLinearMap.inr ℝ ℝ E) (dg (1, 0)) := by
  let θCurve : ℝ → E := dfu.implicitFunctionOfProdDomain hH
  have hev : ∀ᶠ t in 𝓝 t₀, g (t, θCurve t) = 0 := by
    filter_upwards [dfu.eventually_apply_implicitFunctionOfProdDomain hH] with t ht
    exact ht.trans hg0
  have h0 : θCurve t₀ = θStar :=
    ((dfu.eventually_apply_eq_iff_implicitFunctionOfProdDomain hH).self_of_nhds).mp rfl
  have hd_raw := dfu.hasStrictFDerivAt_implicitFunctionOfProdDomain hH
  have hlin : -(dg ∘L ContinuousLinearMap.inr ℝ ℝ E).inverse ∘L
      (dg ∘L ContinuousLinearMap.inl ℝ ℝ E) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (extremumSensitivity (dg ∘L ContinuousLinearMap.inr ℝ ℝ E) (dg (1, 0))) := by
    refine ContinuousLinearMap.ext fun s ↦ ?_
    have hs : (s, (0 : E)) = s • ((1 : ℝ), (0 : E)) := by ext <;> simp
    simp only [ContinuousLinearMap.coe_comp, neg_apply,
      Function.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, extremumSensitivity_def]
    rw [hs, map_smul, map_smul, smul_neg]
  have hd : HasStrictFDerivAt θCurve
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (extremumSensitivity (dg ∘L ContinuousLinearMap.inr ℝ ℝ E) (dg (1, 0)))) t₀ := by
    simpa [hlin] using hd_raw
  have hderiv : deriv θCurve t₀ =
      extremumSensitivity (dg ∘L ContinuousLinearMap.inr ℝ ℝ E) (dg (1, 0)) := by
    simpa using hd.hasFDerivAt.hasDerivAt.deriv
  exact ⟨θCurve, hev, h0, hd, hderiv⟩

end ExtremumSensitivity

section KohLiangInfluenceAndLOOCV

/-- Koh–Liang parameter upweighting influence `I_{up,params}(z) = -H⁻¹ ∇_θ L(z, θ*)`. -/
def upweightParamInfluence {p : ℕ}
    (HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (gradL : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  -(HInv gradL)

theorem upweightParamInfluence_def {p : ℕ}
    (HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (gradL : EuclideanSpace ℝ (Fin p)) :
    upweightParamInfluence HInv gradL = -(HInv gradL) := by
  unfold upweightParamInfluence; rfl

/-- Koh–Liang loss upweighting influence
`I_{up,loss}(z, z_test) = ⟪∇_θ L(z_test, θ*), I_{up,params}(z)⟫`. -/
noncomputable def upweightLossInfluence {p : ℕ}
    (HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (gradLTest gradLZ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ⟪gradLTest, upweightParamInfluence HInv gradLZ⟫_ℝ

/-- Explicit bilinear-form expansion `I_{up,loss}(z, z_test) = -⟪∇_θ L(z_test), H⁻¹ ∇_θ L(z)⟫`. -/
theorem upweightLossInfluence_eq_neg_inner {p : ℕ}
    (HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (gradLTest gradLZ : EuclideanSpace ℝ (Fin p)) :
    upweightLossInfluence HInv gradLTest gradLZ = -⟪gradLTest, HInv gradLZ⟫_ℝ := by
  rw [upweightLossInfluence, upweightParamInfluence_def, inner_neg_right]

/-- Commutativity of `I_{up,loss}` when `H⁻¹` is symmetric:
`I_{up,loss}(z, z_test) = I_{up,loss}(z_test, z)`. -/
theorem upweightLossInfluence_symm {p : ℕ}
    {HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hHInv : (HInv : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).IsSymmetric)
    (gradLTest gradLZ : EuclideanSpace ℝ (Fin p)) :
    upweightLossInfluence HInv gradLTest gradLZ =
      upweightLossInfluence HInv gradLZ gradLTest := by
  calc
    upweightLossInfluence HInv gradLTest gradLZ
        = -⟪gradLTest, HInv gradLZ⟫_ℝ := upweightLossInfluence_eq_neg_inner HInv gradLTest gradLZ
    _ = -⟪HInv gradLTest, gradLZ⟫_ℝ := by rw [← hHInv.apply_clm]
    _ = -⟪gradLZ, HInv gradLTest⟫_ℝ := by rw [real_inner_comm]
    _ = upweightLossInfluence HInv gradLZ gradLTest :=
          (upweightLossInfluence_eq_neg_inner HInv gradLZ gradLTest).symm

/-- First-order LOOCV perturbation approximation
`G_pert(s) = f(θ*(s)) + ∑ j, ⟪σ j, H⁻¹ (σ j)⟫` for sample loss gradients `σ j`. -/
noncomputable def loocvPerturbationApprox {n p : ℕ} (fStar : ℝ)
    (HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (σ : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  fStar + ∑ j : Fin n, ⟪σ j, HInv (σ j)⟫_ℝ

theorem loocvPerturbationApprox_def {n p : ℕ} (fStar : ℝ)
    (HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (σ : Fin n → EuclideanSpace ℝ (Fin p)) :
    loocvPerturbationApprox fStar HInv σ = fStar + ∑ j : Fin n, ⟪σ j, HInv (σ j)⟫_ℝ := by
  unfold loocvPerturbationApprox; rfl

/-- Exact sign-flip algebra in the LOOCV leave-one-out Taylor step:
`L(zⱼ, θ*) - ⟪I_{up,params}(zⱼ), σⱼ⟫ = L(zⱼ, θ*) + ⟪σⱼ, H⁻¹ σⱼ⟫`. -/
theorem loocv_firstOrder_term_eq {p : ℕ}
    (HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (LStar : ℝ) (σj : EuclideanSpace ℝ (Fin p)) :
    LStar - ⟪upweightParamInfluence HInv σj, σj⟫_ℝ = LStar + ⟪σj, HInv σj⟫_ℝ := by
  rw [upweightParamInfluence_def, inner_neg_left, real_inner_comm, sub_neg_eq_add]

/-- 1D witness (`H = 2`, `H⁻¹ = 1/2`, `σ = 1`) showing `⟪σ, H σ⟫ = 2 ≠ 1/2 = ⟪σ, H⁻¹ σ⟫`,
contrasting the Hessian quadratic form with the inverse-Hessian form in
`loocvPerturbationApprox` (in `arXiv:2411.15292v2`, `G_pert` at `rt-preprint.tex` lines 669, 672,
and 676 includes `H⁻¹`, whereas `⁻¹` is omitted in `I_{up,loss}` at lines 1142, 1146, 1151). -/
theorem loocv_selfInfluence_hessian_vs_inv_counterexample :
    let H : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let HInv : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let σ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    ⟪σ, H σ⟫_ℝ = 2 ∧ ⟪σ, HInv σ⟫_ℝ = (1 / 2 : ℝ) ∧ ⟪σ, H σ⟫_ℝ ≠ ⟪σ, HInv σ⟫_ℝ := by
  intro H HInv σ
  have hσ : ⟪σ, σ⟫_ℝ = 1 := by
    rw [PiLp.inner_apply]
    simp [σ]
  have h1 : ⟪σ, H σ⟫_ℝ = 2 := by
    dsimp [H]
    rw [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right, hσ]
    norm_num
  have h2 : ⟪σ, HInv σ⟫_ℝ = (1 / 2 : ℝ) := by
    dsimp [HInv]
    rw [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right, hσ]
    norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- 1D witness (`H = 2`, `H⁻¹ = 1/2`, `σ = 1`) showing `-⟪σ, H σ⟫ = -2 ≠ -1/2 = -⟪σ, H⁻¹ σ⟫`,
documenting the typographical omission of `⁻¹` in Section 3.3 (`I_{up,loss}`,
`I_{\overline{up},loss}`, and `I_{\overline{\overline{up}},loss}` at `rt-preprint.tex`,
lines 1142, 1146, and 1151) as contrasted with `upweightLossInfluence` (`rt-preprint.tex`,
line 637). -/
theorem upweightLossInfluence_hessian_vs_inv_counterexample :
    let H : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1));
    let HInv : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1));
    let σ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ));
    (-⟪σ, H σ⟫_ℝ = -(2 : ℝ) ∧ -⟪σ, HInv σ⟫_ℝ = -(1 / 2 : ℝ)) ∧
      -⟪σ, H σ⟫_ℝ ≠ -⟪σ, HInv σ⟫_ℝ := by
  obtain ⟨h1, h2, hne⟩ := loocv_selfInfluence_hessian_vs_inv_counterexample
  exact ⟨⟨by rw [h1], by rw [h2]⟩, fun h ↦ hne (neg_inj.mp h)⟩

end KohLiangInfluenceAndLOOCV

section ActiveLearningGaussianExpectations

/-- Under the OLS Gaussian label model `y ~ N(⟪θ, x⟫, v)`, the unlabeled linear query heuristic
`Q(x) = E[⟪σ_T, H⁻¹ (2 (⟪θ, x⟫ - y) x)⟫]` vanishes identically. -/
theorem olsLinearQueryHeuristic_eq_zero {p : ℕ}
    (HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (σT θ x : EuclideanSpace ℝ (Fin p)) (v : ℝ≥0) :
    ∫ y : ℝ, ⟪σT, HInv ((2 * (⟪θ, x⟫_ℝ - y)) • x)⟫_ℝ
      ∂(ProbabilityTheory.gaussianReal ⟪θ, x⟫_ℝ v) = 0 := by
  set μ : ℝ := ⟪θ, x⟫_ℝ
  set c : ℝ := ⟪σT, HInv x⟫_ℝ
  have hpoint : ∀ y : ℝ,
      ⟪σT, HInv ((2 * (μ - y)) • x)⟫_ℝ = (2 * c) * (μ - y) := by
    intro y
    rw [map_smul, inner_smul_right]
    dsimp [c]
    ring
  simp_rw [hpoint]
  have hint_const : MeasureTheory.Integrable (fun _ : ℝ ↦ μ)
      (ProbabilityTheory.gaussianReal μ v) :=
    MeasureTheory.integrable_const μ
  have hint_id : MeasureTheory.Integrable (fun y : ℝ ↦ y)
      (ProbabilityTheory.gaussianReal μ v) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hint_const hint_id,
    MeasureTheory.integral_const, ProbabilityTheory.integral_id_gaussianReal]
  simp

/-- Under the OLS Gaussian label model `y ~ N(⟪θ, x⟫, v)`, the squared total influence query
heuristic has analytical expectation `4 v ⟪σ_T, H⁻¹ x⟫²`. -/
theorem olsSquaredTotalInfluence_expectation {p : ℕ}
    (HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (σT θ x : EuclideanSpace ℝ (Fin p)) (v : ℝ≥0) :
    ∫ y : ℝ, (⟪σT, HInv ((2 * (⟪θ, x⟫_ℝ - y)) • x)⟫_ℝ) ^ 2
      ∂(ProbabilityTheory.gaussianReal ⟪θ, x⟫_ℝ v) =
      4 * (v : ℝ) * (⟪σT, HInv x⟫_ℝ) ^ 2 := by
  set μ : ℝ := ⟪θ, x⟫_ℝ
  set c : ℝ := ⟪σT, HInv x⟫_ℝ
  have hpoint : ∀ y : ℝ,
      (⟪σT, HInv ((2 * (μ - y)) • x)⟫_ℝ) ^ 2 = (4 * c ^ 2) * (y - μ) ^ 2 := by
    intro y
    rw [map_smul, inner_smul_right]
    dsimp [c]
    ring
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul]
  have hvar : ∫ y : ℝ, (y - μ) ^ 2 ∂(ProbabilityTheory.gaussianReal μ v) = (v : ℝ) := by
    have hv := ProbabilityTheory.variance_fun_id_gaussianReal (μ := μ) (v := v)
    rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
      ProbabilityTheory.integral_id_gaussianReal] at hv
    exact hv
  rw [hvar]
  dsimp [c]
  ring

end ActiveLearningGaussianExpectations

section RegularityTangentsAndDuality

/-- Regularity tangent vector `θ̇* = dθ*/ds = -H⁻¹ ρ` induced by complexity gradient
`ρ = ∂²f / (∂θ ∂s)`. -/
def regularityTangent {p : ℕ}
    (HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (ρ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  -(HInv ρ)

theorem regularityTangent_def {p : ℕ}
    (HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (ρ : EuclideanSpace ℝ (Fin p)) :
    regularityTangent HInv ρ = -(HInv ρ) := by
  unfold regularityTangent; rfl

/-- Loss regularity derivative `dL(z, θ*)/ds = ⟪∇_θ L(z, θ*), θ̇*⟫`. -/
noncomputable def lossRegularityDeriv {p : ℕ}
    (gradLZ θDot : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ⟪gradLZ, θDot⟫_ℝ

theorem lossRegularityDeriv_def {p : ℕ}
    (gradLZ θDot : EuclideanSpace ℝ (Fin p)) :
    lossRegularityDeriv gradLZ θDot = ⟪gradLZ, θDot⟫_ℝ := by
  unfold lossRegularityDeriv; rfl

/-- Squared loss derivative (SLD) active learning heuristic `(dL(z, θ*)/ds)²`. -/
noncomputable def squaredLossDerivative {p : ℕ}
    (gradLZ θDot : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (lossRegularityDeriv gradLZ θDot) ^ 2

theorem squaredLossDerivative_def {p : ℕ}
    (gradLZ θDot : EuclideanSpace ℝ (Fin p)) :
    squaredLossDerivative gradLZ θDot = (lossRegularityDeriv gradLZ θDot) ^ 2 := by
  unfold squaredLossDerivative; rfl

/-- Regularity influence `I_{up,reg}(z) = ⟪ρ, I_{up,params}(z)⟫`, measuring the first-order
change in `∂R/∂s` from upweighting `z`. -/
noncomputable def regularityInfluence {p : ℕ}
    (ρ gradLZ : EuclideanSpace ℝ (Fin p))
    (HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) : ℝ :=
  ⟪ρ, upweightParamInfluence HInv gradLZ⟫_ℝ

theorem regularityInfluence_def {p : ℕ}
    (ρ gradLZ : EuclideanSpace ℝ (Fin p))
    (HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    regularityInfluence ρ gradLZ HInv = ⟪ρ, upweightParamInfluence HInv gradLZ⟫_ℝ := by
  unfold regularityInfluence; rfl

/-- Core adjoint duality (`rt-preprint.tex`, lines 944–947): when `H⁻¹` is symmetric,
`dL(z, θ*)/ds = I_{up,reg}(z)`. -/
theorem regularityTangent_duality {p : ℕ}
    {HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hHInv : (HInv : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).IsSymmetric)
    (ρ gradLZ : EuclideanSpace ℝ (Fin p)) :
    lossRegularityDeriv gradLZ (regularityTangent HInv ρ) =
      regularityInfluence ρ gradLZ HInv := by
  rw [lossRegularityDeriv, regularityTangent_def, regularityInfluence,
    upweightParamInfluence_def, inner_neg_right, inner_neg_right, ← hHInv.apply_clm,
    real_inner_comm]

/-- General two-parameter extremum duality (Footnote, lines 964–985): for `θ*(a, b) = argmin_θ
F(θ, a, b)` with mixed partials `F_aθ`, `F_bθ` and symmetric `H⁻¹`,
`-⟪F_aθ, H⁻¹ F_bθ⟫ = -⟪F_bθ, H⁻¹ F_aθ⟫`. -/
theorem twoParam_extremum_duality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {HInv : E →L[ℝ] E} (hHInv : (HInv : E →ₗ[ℝ] E).IsSymmetric) (F_aθ F_bθ : E) :
    -⟪F_aθ, HInv F_bθ⟫_ℝ = -⟪F_bθ, HInv F_aθ⟫_ℝ := by
  rw [← hHInv.apply_clm, real_inner_comm]

/-- Bilinear specialization of two-parameter extremum duality (Footnote, lines 980–982):
for `F(θ, a, b) = a M(θ) + b N(θ)`, `dM(θ*)/db = dN(θ*)/da`. -/
theorem bilinear_extremum_duality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {HInv : E →L[ℝ] E} (hHInv : (HInv : E →ₗ[ℝ] E).IsSymmetric) (gradM gradN : E) :
    ⟪gradM, -(HInv gradN)⟫_ℝ = ⟪gradN, -(HInv gradM)⟫_ℝ := by
  rw [inner_neg_right, inner_neg_right, twoParam_extremum_duality hHInv]

/-- Coordinate projection `θ_M` zeroing out coordinates outside `M : Finset (Fin p)`. -/
noncomputable def restrictCoords {p : ℕ} (M : Finset (Fin p))
    (θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun k : Fin p ↦ if k ∈ M then θ k else 0)

@[simp]
theorem restrictCoords_apply {p : ℕ} (M : Finset (Fin p))
    (θ : EuclideanSpace ℝ (Fin p)) (k : Fin p) :
    restrictCoords M θ k = if k ∈ M then θ k else 0 := by
  unfold restrictCoords; rfl

/-- Restricted `L₂` complexity `‖θ_M‖² = ∑ k ∈ M, θ k ^ 2`. -/
def restrictedL2Complexity {p : ℕ} (M : Finset (Fin p))
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ k ∈ M, θ k ^ 2

theorem restrictedL2Complexity_def {p : ℕ} (M : Finset (Fin p))
    (θ : EuclideanSpace ℝ (Fin p)) :
    restrictedL2Complexity M θ = ∑ k ∈ M, θ k ^ 2 := by
  unfold restrictedL2Complexity; rfl

/-- Complexity gradient `ρ = ∂/∂θ (‖θ_M‖²) = 2 θ_M` for the restricted `L₂` regularizer. -/
noncomputable def restrictedL2ComplexityGradient {p : ℕ} (M : Finset (Fin p))
    (θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (2 : ℝ) • restrictCoords M θ

theorem restrictedL2ComplexityGradient_def {p : ℕ} (M : Finset (Fin p))
    (θ : EuclideanSpace ℝ (Fin p)) :
    restrictedL2ComplexityGradient M θ = (2 : ℝ) • restrictCoords M θ := by
  unfold restrictedL2ComplexityGradient; rfl

/-- Specialization of regularity tangent duality to the restricted `L₂` regularizer
`s ‖θ_M‖²` (`rt-preprint.tex`, lines 993–1003): `dL(z, θ*)/ds` equals
`2 ∑ k ∈ M, θ k · I_{up,params}(z)_k`. -/
theorem restrictedL2_regularityInfluence_eq {p : ℕ}
    {HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hHInv : (HInv : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).IsSymmetric)
    (M : Finset (Fin p)) (θ gradLZ : EuclideanSpace ℝ (Fin p)) :
    lossRegularityDeriv gradLZ
        (regularityTangent HInv (restrictedL2ComplexityGradient M θ)) =
      2 * ∑ k ∈ M, θ k * (upweightParamInfluence HInv gradLZ) k := by
  rw [regularityTangent_duality hHInv, regularityInfluence,
    restrictedL2ComplexityGradient_def, inner_smul_left, RCLike.conj_to_real]
  congr 1
  rw [PiLp.inner_apply]
  have hterm : ∀ k : Fin p,
      ⟪(restrictCoords M θ) k, (upweightParamInfluence HInv gradLZ) k⟫_ℝ =
        if k ∈ M then θ k * (upweightParamInfluence HInv gradLZ) k else 0 := by
    intro k
    by_cases hk : k ∈ M <;> simp [hk, mul_comm]
  simp only [hterm, Finset.sum_ite_mem, Finset.univ_inter]

end RegularityTangentsAndDuality

section TotalInfluenceIdentity

/-- Total influence identity (`rt-preprint.tex`, Section 2.4, lines 823–851, and Section 3.3,
lines 1178–1187): at a stationary point where `∑ i, σ i + s • ρ = 0` and `H⁻¹` is symmetric, the
sum of labeled loss influences equals `-s` times the loss regularity derivative:
`∑ i, I_{up,loss}(z, zᵢ) = -(s * dL(z, θ*)/ds)`. -/
theorem totalInfluence_eq_neg_regularityTangent {n p : ℕ}
    {HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hHInv : (HInv : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).IsSymmetric)
    (σ : Fin n → EuclideanSpace ℝ (Fin p)) (ρ gradLZ : EuclideanSpace ℝ (Fin p)) (s : ℝ)
    (hstat : ∑ i : Fin n, σ i + s • ρ = 0) :
    ∑ i : Fin n, upweightLossInfluence HInv (σ i) gradLZ =
      -(s * lossRegularityDeriv gradLZ (regularityTangent HInv ρ)) := by
  have hsum : ∑ i : Fin n, σ i = -(s • ρ) := eq_neg_of_add_eq_zero_left hstat
  calc
    ∑ i : Fin n, upweightLossInfluence HInv (σ i) gradLZ
        = ∑ i : Fin n, -⟪σ i, HInv gradLZ⟫_ℝ := by
          simp_rw [upweightLossInfluence_eq_neg_inner]
    _ = -⟪∑ i : Fin n, σ i, HInv gradLZ⟫_ℝ := by
          rw [Finset.sum_neg_distrib, sum_inner]
    _ = -⟪-(s • ρ), HInv gradLZ⟫_ℝ := by rw [hsum]
    _ = s * ⟪ρ, HInv gradLZ⟫_ℝ := by
          rw [inner_neg_left, neg_neg, inner_smul_left, RCLike.conj_to_real]
    _ = -(s * regularityInfluence ρ gradLZ HInv) := by
          rw [regularityInfluence, upweightParamInfluence_def, inner_neg_right]
          ring
    _ = -(s * lossRegularityDeriv gradLZ (regularityTangent HInv ρ)) := by
          rw [regularityTangent_duality hHInv]

/-- Squared total influence (STI) equals `s²` times the squared loss derivative (SLD)
heuristic at stationarity: `(∑ i, I_{up,loss}(z, zᵢ))² = s² * (dL(z, θ*)/ds)²`. -/
theorem squaredTotalInfluence_eq_sq_sld {n p : ℕ}
    {HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hHInv : (HInv : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).IsSymmetric)
    (σ : Fin n → EuclideanSpace ℝ (Fin p)) (ρ gradLZ : EuclideanSpace ℝ (Fin p)) (s : ℝ)
    (hstat : ∑ i : Fin n, σ i + s • ρ = 0) :
    (∑ i : Fin n, upweightLossInfluence HInv (σ i) gradLZ) ^ 2 =
      s ^ 2 * squaredLossDerivative gradLZ (regularityTangent HInv ρ) := by
  rw [totalInfluence_eq_neg_regularityTangent hHInv σ ρ gradLZ s hstat, squaredLossDerivative]
  ring

end TotalInfluenceIdentity

section MultiUserRegularization

/-- Shared-template multi-user regularity tangent chain rule (`rt-preprint.tex`, line 1262): if a
user's optimal parameter `θ(θ₀, s)` depends on a shared template `θ₀(s)` and directly on `s` with
partial Jacobian `J_θ0` and partial `s`-derivative `θDotPartial`, then
`dθ/ds = J_θ0 (dθ₀/ds) + (dθ/ds)_{(θ₀)}`. -/
theorem sharedTemplate_regularityTangent_chain {E₀ E : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θMap : E₀ → ℝ → E} {θ0Curve : ℝ → E₀} {J_θ0 : E₀ →L[ℝ] E}
    {θDotPartial : E} {θ0Dot : E₀} {s : ℝ}
    (hθ : HasFDerivAt (Function.uncurry θMap)
      (J_θ0.coprod (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) θDotPartial))
      (θ0Curve s, s))
    (hθ0 : HasDerivAt θ0Curve θ0Dot s) :
    HasDerivAt (fun t ↦ θMap (θ0Curve t) t) (J_θ0 θ0Dot + θDotPartial) s ∧
      deriv (fun t ↦ θMap (θ0Curve t) t) s = J_θ0 θ0Dot + θDotPartial := by
  have hθ' : HasFDerivAt (fun q : E₀ × ℝ ↦ θMap q.1 q.2)
      (J_θ0.coprod (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) θDotPartial))
      (θ0Curve s, s) := hθ
  have hp : HasDerivAt (fun t : ℝ ↦ (θ0Curve t, t)) (θ0Dot, (1 : ℝ)) s :=
    hθ0.prodMk (hasDerivAt_id s)
  have hcomp : HasDerivAt (fun t ↦ θMap (θ0Curve t) t)
      ((J_θ0.coprod (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) θDotPartial)) (θ0Dot, 1)) s :=
    HasFDerivAt.comp_hasDerivAt_of_eq s hθ' hp rfl
  have heval : (J_θ0.coprod (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) θDotPartial))
      (θ0Dot, 1) = J_θ0 θ0Dot + θDotPartial := by
    simp
  rw [heval] at hcomp
  exact ⟨hcomp, hcomp.deriv⟩

/-- Hierarchical multi-user regularizer with per-user precision coefficients `cᵢ` and disjoint
parameter index blocks `Mᵢ` (`rt-preprint.tex`, line 1317):
`R(s, (c, θ, α)) = s ∑ᵢ cᵢ² + ∑ᵢ (α cᵢ ‖θ_{Mᵢ}‖² - (|Mᵢ| / 2) log (α cᵢ))`. -/
noncomputable def multiUserRegularizer {m p : ℕ} (M : Fin m → Finset (Fin p))
    (s α : ℝ) (c : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  s * ∑ i : Fin m, c i ^ 2 +
    ∑ i : Fin m, (α * c i * restrictedL2Complexity (M i) θ -
      ((M i).card : ℝ) / 2 * Real.log (α * c i))

theorem multiUserRegularizer_def {m p : ℕ} (M : Fin m → Finset (Fin p))
    (s α : ℝ) (c : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    multiUserRegularizer M s α c θ =
      s * ∑ i : Fin m, c i ^ 2 +
        ∑ i : Fin m, (α * c i * restrictedL2Complexity (M i) θ -
          ((M i).card : ℝ) / 2 * Real.log (α * c i)) := by
  unfold multiUserRegularizer; rfl

/-- Exact partial derivative `∂R / ∂cᵢ = 2 s cᵢ + α ‖θ_{Mᵢ}‖² - |Mᵢ| / (2 cᵢ)` of
`multiUserRegularizer` with respect to user `i`'s precision `cᵢ > 0` for `α > 0`. -/
theorem hasDerivAt_multiUserRegularizer_coord {m p : ℕ} (M : Fin m → Finset (Fin p))
    (s : ℝ) {α : ℝ} (hα : 0 < α) (c : Fin m → ℝ) (i : Fin m) (hci : 0 < c i)
    (θ : EuclideanSpace ℝ (Fin p)) :
    HasDerivAt (fun t ↦ multiUserRegularizer M s α (Function.update c i t) θ)
      (2 * s * c i + α * restrictedL2Complexity (M i) θ - ((M i).card : ℝ) / (2 * c i))
      (c i) := by
  let g₁ : Fin m → ℝ → ℝ := fun j t ↦ Function.update c i t j ^ 2
  let g₂ : Fin m → ℝ → ℝ := fun j t ↦
    α * Function.update c i t j * restrictedL2Complexity (M j) θ -
      ((M j).card : ℝ) / 2 * Real.log (α * Function.update c i t j)
  have hg₁ : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (g₁ j) (if j = i then 2 * c i else 0) (c i) := by
    intro j _
    by_cases hj : j = i
    · subst hj
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * c j ^ (2 - 1)) (c j) :=
        hasDerivAt_pow 2 (c j)
      simpa [g₁] using hsq
    · simpa [g₁, hj] using hasDerivAt_const (c i) (c j ^ 2)
  have hg₂ : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (g₂ j)
        (if j = i then α * restrictedL2Complexity (M i) θ - ((M i).card : ℝ) / (2 * c i) else 0)
        (c i) := by
    intro j _
    by_cases hj : j = i
    · subst hj
      have hlin : HasDerivAt (fun t : ℝ ↦ α * t * restrictedL2Complexity (M j) θ)
          (α * 1 * restrictedL2Complexity (M j) θ) (c j) :=
        ((hasDerivAt_id (c j)).const_mul α).mul_const (restrictedL2Complexity (M j) θ)
      have harg : HasDerivAt (fun t : ℝ ↦ α * t) (α * 1) (c j) :=
        (hasDerivAt_id (c j)).const_mul α
      have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (α * t)) ((α * c j)⁻¹ * (α * 1)) (c j) :=
        Real.hasDerivAt_log (mul_pos hα hci).ne' |>.comp (c j) harg
      have hlogc : HasDerivAt (fun t : ℝ ↦ ((M j).card : ℝ) / 2 * Real.log (α * t))
          (((M j).card : ℝ) / 2 * ((α * c j)⁻¹ * (α * 1))) (c j) :=
        hlog.const_mul (((M j).card : ℝ) / 2)
      have hsub := hlin.fun_sub hlogc
      have hval : α * 1 * restrictedL2Complexity (M j) θ -
          ((M j).card : ℝ) / 2 * ((α * c j)⁻¹ * (α * 1)) =
          α * restrictedL2Complexity (M j) θ - ((M j).card : ℝ) / (2 * c j) := by
        field_simp [hα.ne', hci.ne']
      rw [hval] at hsub
      simpa [g₂] using hsub
    · simpa [g₂, hj] using
        hasDerivAt_const (c i)
          (α * c j * restrictedL2Complexity (M j) θ - ((M j).card : ℝ) / 2 * Real.log (α * c j))
  have hsum₁ := (HasDerivAt.sum hg₁).const_mul s
  have hsum₂ := HasDerivAt.sum hg₂
  have htot := hsum₁.fun_add hsum₂
  have hval : s * ∑ j : Fin m, (if j = i then 2 * c i else 0) +
      ∑ j : Fin m,
        (if j = i then α * restrictedL2Complexity (M i) θ - ((M i).card : ℝ) / (2 * c i) else 0) =
      2 * s * c i + α * restrictedL2Complexity (M i) θ - ((M i).card : ℝ) / (2 * c i) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hval] at htot
  simpa [multiUserRegularizer, g₁, g₂] using htot

/-- Multi-user block-decoupled regularity tangent duality (`rt-preprint.tex`, lines 1400–1424):
for a differentiable user-precision trajectory `cCurve : ℝ → ℝ` with `HasDerivAt cCurve cDot s`
and a loss trajectory `lossOfC : ℝ → ℝ` whose sensitivity `dL / dcᵢ` with respect to user `i`'s
precision `cᵢ` equals the pre-duality extremum sensitivity
`⟪gradLZ, -HInv (α • restrictedL2ComplexityGradient (M i) θ)⟫_ℝ =`
`-⟪gradLZ, HInv (α • restrictedL2ComplexityGradient (M i) θ)⟫_ℝ` of `multiUserRegularizer`,
symmetry of `H⁻¹` yields the total regularity derivative `dL / ds` equal to
`(2 * α * ∑ k ∈ M i, θ k * (upweightParamInfluence HInv gradLZ) k) * cDot`. -/
theorem multiUser_regularityTangent_duality {m p : ℕ} (M : Fin m → Finset (Fin p))
    (i : Fin m) (α s cDot : ℝ)
    (HInv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hSymm : (HInv : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).IsSymmetric)
    (θ gradLZ : EuclideanSpace ℝ (Fin p))
    {cCurve lossOfC : ℝ → ℝ}
    (hc : HasDerivAt cCurve cDot s)
    (hL : HasDerivAt lossOfC
      (-⟪gradLZ, HInv (α • restrictedL2ComplexityGradient (M i) θ)⟫_ℝ) (cCurve s)) :
    HasDerivAt (fun t ↦ lossOfC (cCurve t))
        ((2 * α * ∑ k ∈ M i, θ k * (upweightParamInfluence HInv gradLZ) k) * cDot) s ∧
      deriv (fun t ↦ lossOfC (cCurve t)) s =
        (2 * α * ∑ k ∈ M i, θ k * (upweightParamInfluence HInv gradLZ) k) * cDot := by
  have hcomp : HasDerivAt (fun t ↦ lossOfC (cCurve t))
      ((-⟪gradLZ, HInv (α • restrictedL2ComplexityGradient (M i) θ)⟫_ℝ) * cDot) s :=
    hL.comp s hc
  have hdual : -⟪gradLZ, HInv (α • restrictedL2ComplexityGradient (M i) θ)⟫_ℝ =
      2 * α * ∑ k ∈ M i, θ k * (upweightParamInfluence HInv gradLZ) k := by
    calc
      -⟪gradLZ, HInv (α • restrictedL2ComplexityGradient (M i) θ)⟫_ℝ
          = -⟪HInv (α • restrictedL2ComplexityGradient (M i) θ), gradLZ⟫_ℝ := by
            rw [real_inner_comm]
      _ = -⟪α • restrictedL2ComplexityGradient (M i) θ, HInv gradLZ⟫_ℝ := by
            rw [hSymm.apply_clm]
      _ = -(α * ⟪restrictedL2ComplexityGradient (M i) θ, HInv gradLZ⟫_ℝ) := by
            rw [inner_smul_left, starRingEnd_apply, star_trivial]
      _ = α * (-⟪restrictedL2ComplexityGradient (M i) θ, HInv gradLZ⟫_ℝ) := by ring
      _ = α * regularityInfluence (restrictedL2ComplexityGradient (M i) θ) gradLZ HInv := by
            rw [regularityInfluence, upweightParamInfluence_def, inner_neg_right]
      _ = α * lossRegularityDeriv gradLZ
            (regularityTangent HInv (restrictedL2ComplexityGradient (M i) θ)) := by
            rw [regularityTangent_duality hSymm]
      _ = α * (2 * ∑ k ∈ M i, θ k * (upweightParamInfluence HInv gradLZ) k) := by
            rw [restrictedL2_regularityInfluence_eq hSymm (M i) θ gradLZ]
      _ = 2 * α * ∑ k ∈ M i, θ k * (upweightParamInfluence HInv gradLZ) k := by ring
  rw [hdual] at hcomp
  exact ⟨hcomp, hcomp.deriv⟩

end MultiUserRegularization

end Papers.arxiv_2411_15292

end
