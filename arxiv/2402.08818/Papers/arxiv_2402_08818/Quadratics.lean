module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Dherin, Mihaela Rosca, "Corridor
   Geometry in Gradient-Based Optimization", arXiv:2402.08818 (v1),
   https://arxiv.org/abs/2402.08818v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08818.Corridors
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quadratic Losses Do Not Possess Corridors

This module formalizes Example 2.7, the Section 4.1 comparison between convexity and corridors,
and Appendix C of Benoit Dherin and Mihaela Rosca, *"Corridor Geometry in Gradient-Based
Optimization"* (`arXiv:2402.08818v1`), under standard Lean axioms.

We analyze both the standard isotropic quadratic loss `E(θ) = ‖θ‖² / 2` (and its one-dimensional
specialization `E(θ) = θ² / 2`) and general symmetric quadratic losses
`E(θ) = ⟪θ, A θ⟫ / 2 + ⟪b, θ⟫ + c` on a real Hilbert space `V`:

1. For `E(θ) = ‖θ‖² / 2`, the gradient flow trajectories `θ(t) = e^{-t} θ₀` are straight rays
   toward the origin traveled at non-constant exponential speed, `H(θ) g(θ) = θ` vanishes only at
   `0`, and no open set containing a nonzero point can be a corridor.
2. For a general quadratic loss `E(θ) = ⟪θ, A θ⟫ / 2 + ⟪b, θ⟫ + c` with symmetric operator `A`,
   we establish `∇ E(θ) = A θ + b`, `∇² E(θ) = A`, and `H(θ) g(θ) = A(A θ + b)`. Given an
   orthonormal eigenbasis `(uᵢ)` of `A` with eigenvalues `(λᵢ)`, we derive the spectral expansion
   `A(A θ + b) = ∑ᵢ (λᵢ² ⟪uᵢ, θ⟫ + λᵢ ⟪uᵢ, b⟫) uᵢ`, the eigenmode dichotomy
   `λᵢ = 0 ∨ λᵢ ⟪uᵢ, θ⟫ + ⟪uᵢ, b⟫ = 0`, the constant gradient formula
   `∇ E(θ) = ∑_{λᵢ = 0} ⟪uᵢ, b⟫ uᵢ`, and the coordinate-free theorem that any quadratic function
   satisfying `A(A θ + b) = 0` on `U` is affine on `U` (with `A = 0` whenever `U` is a nonempty
   open corridor).
3. As noted in Section 4.1 comparing the Corridor Learning Rate and Polyak step size assumptions,
   the classes of convex functions and corridors are incomparable: `halfNormSqLoss` is smooth and
   convex on `V` yet admits no nonempty open corridor, whereas `concaveConeLoss 1 0` is concave
   and non-convex on `V` yet forms a corridor on `{0}ᶜ`.

## Main declarations

* `Papers.arxiv_2402_08818.halfNormSqLoss`, `Papers.arxiv_2402_08818.halfNormSqGFTraj`,
  `Papers.arxiv_2402_08818.not_isConstantSpeedLineOn_halfNormSqGFTraj`, and
  `Papers.arxiv_2402_08818.not_isCorridor_halfNormSqLoss_of_exists_ne_zero`: the isotropic
  quadratic counterexample `E(θ) = ‖θ‖² / 2` and its exponential gradient flow trajectories.
* `Papers.arxiv_2402_08818.halfSqLoss1D` and
  `Papers.arxiv_2402_08818.not_isCorridor_halfSqLoss1D_of_exists_ne_zero`: the one-dimensional
  quadratic loss `E(θ) = θ² / 2`.
* `Papers.arxiv_2402_08818.quadraticLoss`,
  `Papers.arxiv_2402_08818.lossGrad_quadraticLoss`,
  `Papers.arxiv_2402_08818.lossHessian_quadraticLoss`, and
  `Papers.arxiv_2402_08818.lossHessian_apply_lossGrad_quadraticLoss`: general quadratic loss
  `E(θ) = ⟪θ, A θ⟫ / 2 + ⟪b, θ⟫ + c` and its gradient and Hessian for symmetric `A`.
* `Papers.arxiv_2402_08818.quadraticLoss_hessian_grad_eigenbasis`,
  `Papers.arxiv_2402_08818.quadraticLoss_hessian_grad_eq_zero_iff_eigenbasis`,
  `Papers.arxiv_2402_08818.quadraticLoss_eq_affine_of_forall_eigenvalue_eq_zero`, and
  `Papers.arxiv_2402_08818.lossGrad_quadraticLoss_eigenbasis_of_hessian_grad_eq_zero`: spectral
  eigenbasis expansions and constant-gradient reduction in Appendix C.
* `Papers.arxiv_2402_08818.quadraticLoss_eq_affine_on_of_hessian_grad_eq_zero`,
  `Papers.arxiv_2402_08818.IsCorridor.quadraticLoss_eq_affine_on`, and
  `Papers.arxiv_2402_08818.isCorridor_quadraticLoss_open_iff_eq_zero`: coordinate-free proof
  that any quadratic function displaying a corridor is affine on that corridor and has `A = 0` on
  any nonempty open corridor.
* `Papers.arxiv_2402_08818.convex_not_corridor_and_concave_corridor_witness`: separation between
  convex functions and corridors.

## Source correspondence

* Section 2.1, Example 2.7 → `halfNormSqLoss`, `halfNormSqGFTraj`,
  `isGFSolutionOn_halfNormSqGFTraj`, `not_isConstantSpeedLineOn_halfNormSqGFTraj`,
  `not_isCorridor_halfNormSqLoss_of_exists_ne_zero`, `halfSqLoss1D`
* Section 4.1 (`The CLT and Polyak assumptions`) → `convexOn_halfNormSqLoss`,
  `not_isCorridor_halfNormSqLoss_of_nonempty`, `not_convexOn_concaveConeLoss`,
  `convex_not_corridor_and_concave_corridor_witness`
* Appendix C (, Equations (20)–(21)) → `quadraticLoss`,
  `lossGrad_quadraticLoss`, `lossHessian_quadraticLoss`,
  `quadraticLoss_hessian_grad_eigenbasis`,
  `quadraticLoss_hessian_grad_eq_zero_iff_eigenbasis`,
  `quadraticLoss_eq_affine_of_forall_eigenvalue_eq_zero`,
  `lossGrad_quadraticLoss_eigenbasis_of_hessian_grad_eq_zero`,
  `IsCorridor.quadraticLoss_eq_affine_on`, `isCorridor_quadraticLoss_open_iff_eq_zero`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_08818

open Filter InnerProductSpace Set
open scoped Gradient RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ### Isotropic Quadratic Counterexample -/

/-- The standard isotropic quadratic loss `E(θ) = ‖θ‖² / 2` on a real Hilbert space `V`. -/
def halfNormSqLoss (θ : V) : ℝ :=
  ‖θ‖ ^ 2 / 2

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem halfNormSqLoss_def (θ : V) : halfNormSqLoss θ = ‖θ‖ ^ 2 / 2 :=
  rfl

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
@[simp]
theorem halfNormSqLoss_zero : halfNormSqLoss (0 : V) = 0 := by
  simp [halfNormSqLoss]

/-- The isotropic quadratic loss `E(θ) = ‖θ‖² / 2` has gradient `θ` at every `θ ∈ V`. -/
theorem hasGradientAt_halfNormSqLoss (θ : V) :
    HasGradientAt halfNormSqLoss θ θ := by
  have h := TauCeti.hasGradientAt_mul_norm_sq_add (E := V) 1 0 θ
  have hfun : (fun y : V ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0) = halfNormSqLoss := by
    ext y
    simp [halfNormSqLoss, div_eq_inv_mul]
  rwa [hfun, one_smul] at h

@[simp]
theorem lossGrad_halfNormSqLoss (θ : V) :
    lossGrad halfNormSqLoss θ = θ :=
  HasGradientAt.lossGrad (hasGradientAt_halfNormSqLoss θ)

/-- The loss gradient of `E(θ) = ‖θ‖² / 2` is the identity map, so its Fréchet derivative is
`ContinuousLinearMap.id ℝ V`. -/
theorem hasFDerivAt_lossGrad_halfNormSqLoss (θ : V) :
    HasFDerivAt (lossGrad (halfNormSqLoss : V → ℝ)) (ContinuousLinearMap.id ℝ V) θ := by
  have h : lossGrad (halfNormSqLoss : V → ℝ) = id := funext lossGrad_halfNormSqLoss
  rw [h]
  exact hasFDerivAt_id θ

@[simp]
theorem lossHessian_halfNormSqLoss (θ : V) :
    lossHessian (halfNormSqLoss : V → ℝ) θ = ContinuousLinearMap.id ℝ V :=
  HasFDerivAt.lossHessian (hasFDerivAt_lossGrad_halfNormSqLoss θ)

theorem lossHessian_apply_lossGrad_halfNormSqLoss (θ : V) :
    lossHessian halfNormSqLoss θ (lossGrad halfNormSqLoss θ) = θ := by
  simp

theorem lossHessian_apply_lossGrad_halfNormSqLoss_eq_zero_iff (θ : V) :
    lossHessian halfNormSqLoss θ (lossGrad halfNormSqLoss θ) = 0 ↔ θ = 0 := by
  simp

/-- The gradient flow trajectory `θ(t) = e^{-t} • θ₀` for the quadratic loss `E(θ) = ‖θ‖² / 2`
starting at `θ₀`. -/
def halfNormSqGFTraj (θ₀ : V) (t : ℝ) : V :=
  Real.exp (-t) • θ₀

omit [CompleteSpace V] in
theorem halfNormSqGFTraj_def (θ₀ : V) (t : ℝ) :
    halfNormSqGFTraj θ₀ t = Real.exp (-t) • θ₀ :=
  rfl

omit [CompleteSpace V] in
@[simp]
theorem halfNormSqGFTraj_zero (θ₀ : V) :
    halfNormSqGFTraj θ₀ 0 = θ₀ := by
  simp [halfNormSqGFTraj]

omit [CompleteSpace V] in
/-- The exponential trajectory `θ(t) = e^{-t} • θ₀` has time derivative `-(e^{-t} • θ₀)`. -/
theorem hasDerivAt_halfNormSqGFTraj (θ₀ : V) (t : ℝ) :
    HasDerivAt (halfNormSqGFTraj θ₀) (-(Real.exp (-t) • θ₀)) t := by
  unfold halfNormSqGFTraj
  have h := ((hasDerivAt_id t).neg.exp).smul_const θ₀
  simpa using h

/-- The exponential trajectory `θ(t) = e^{-t} • θ₀` solves the gradient flow equation
`θ'(t) = -∇ E(θ(t))` for `E(θ) = ‖θ‖² / 2` on any time domain `I ⊆ ℝ`. -/
theorem isGFSolutionOn_halfNormSqGFTraj (θ₀ : V) (I : Set ℝ) :
    IsGFSolutionOn halfNormSqLoss (halfNormSqGFTraj θ₀) I := by
  intro t _
  simpa [halfNormSqGFTraj] using hasDerivAt_halfNormSqGFTraj θ₀ t

omit [CompleteSpace V] in
/-- For any nonzero initial parameter `θ₀ ≠ 0`, the gradient flow trajectory
`θ(t) = e^{-t} • θ₀` is traveled at non-constant speed and is not a constant-speed straight line
on `ℝ`. -/
theorem not_isConstantSpeedLineOn_halfNormSqGFTraj {θ₀ : V} (hθ₀ : θ₀ ≠ 0) :
    ¬IsConstantSpeedLineOn (halfNormSqGFTraj θ₀) Set.univ := by
  rintro ⟨v, hv⟩
  have h1 : Real.exp (-1 : ℝ) • θ₀ = θ₀ + v := by
    simpa [halfNormSqGFTraj] using hv 1 (mem_univ 1)
  have h2 : Real.exp (-2 : ℝ) • θ₀ = θ₀ + (2 : ℝ) • v := by
    simpa [halfNormSqGFTraj] using hv 2 (mem_univ 2)
  have hv_eq : v = (Real.exp (-1 : ℝ) - 1) • θ₀ := by
    rw [sub_smul, one_smul, eq_sub_iff_add_eq', h1]
  have h2' : Real.exp (-2 : ℝ) • θ₀ = (1 + 2 * (Real.exp (-1 : ℝ) - 1)) • θ₀ := by
    rw [h2, hv_eq, smul_smul, add_smul, one_smul]
  have hscalar_zero : Real.exp (-2 : ℝ) - (1 + 2 * (Real.exp (-1 : ℝ) - 1)) = 0 := by
    have hsub : (Real.exp (-2 : ℝ) - (1 + 2 * (Real.exp (-1 : ℝ) - 1))) • θ₀ = 0 := by
      rw [sub_smul, h2', sub_self]
    exact (smul_eq_zero.mp hsub).resolve_right hθ₀
  have hexp2 : Real.exp (-2 : ℝ) = Real.exp (-1 : ℝ) * Real.exp (-1 : ℝ) := by
    rw [← Real.exp_add]
    norm_num
  have hsq : (Real.exp (-1 : ℝ) - 1) ^ 2 = 0 := by
    nlinarith [hscalar_zero, hexp2]
  have hexp1 : Real.exp (-1 : ℝ) = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- No open subset `U ⊆ V` containing a nonzero point `θ ≠ 0` is a corridor for the quadratic loss
`E(θ) = ‖θ‖² / 2`. -/
theorem not_isCorridor_halfNormSqLoss_of_exists_ne_zero {U : Set V}
    (hOpen : IsOpen U) {θ : V} (hθU : θ ∈ U) (hθ : θ ≠ 0) :
    ¬IsCorridor halfNormSqLoss U := by
  intro hC
  have hHg := hC.lossHessian_apply_lossGrad_eq_zero hOpen
    (fun x _ ↦ (hasFDerivAt_lossGrad_halfNormSqLoss x).differentiableAt) θ hθU
  simp only [lossHessian_halfNormSqLoss, lossGrad_halfNormSqLoss,
    ContinuousLinearMap.id_apply] at hHg
  exact hθ hHg

/-- The one-dimensional quadratic loss `E(θ) = θ² / 2` on `ℝ`. -/
def halfSqLoss1D (θ : ℝ) : ℝ :=
  θ ^ 2 / 2

theorem halfSqLoss1D_def (θ : ℝ) : halfSqLoss1D θ = θ ^ 2 / 2 :=
  rfl

theorem halfSqLoss1D_eq_halfNormSqLoss :
    (halfSqLoss1D : ℝ → ℝ) = halfNormSqLoss := by
  ext θ
  simp [halfSqLoss1D, halfNormSqLoss]

@[simp]
theorem lossGrad_halfSqLoss1D (θ : ℝ) :
    lossGrad halfSqLoss1D θ = θ := by
  rw [halfSqLoss1D_eq_halfNormSqLoss, lossGrad_halfNormSqLoss]

@[simp]
theorem lossHessian_halfSqLoss1D (θ : ℝ) :
    lossHessian halfSqLoss1D θ = ContinuousLinearMap.id ℝ ℝ := by
  rw [halfSqLoss1D_eq_halfNormSqLoss, lossHessian_halfNormSqLoss]

theorem lossHessian_apply_lossGrad_halfSqLoss1D (θ : ℝ) :
    lossHessian halfSqLoss1D θ (lossGrad halfSqLoss1D θ) = θ := by
  simp

/-- No open subset `U ⊆ ℝ` containing a nonzero point `θ ≠ 0` is a corridor for `E(θ) = θ² / 2`. -/
theorem not_isCorridor_halfSqLoss1D_of_exists_ne_zero {U : Set ℝ}
    (hOpen : IsOpen U) {θ : ℝ} (hθU : θ ∈ U) (hθ : θ ≠ 0) :
    ¬IsCorridor halfSqLoss1D U := by
  rw [halfSqLoss1D_eq_halfNormSqLoss]
  exact not_isCorridor_halfNormSqLoss_of_exists_ne_zero hOpen hθU hθ

/-! ### General Symmetric Quadratic Losses (Appendix C) -/

/-- The general quadratic loss function `E(θ) = ⟪θ, A θ⟫ / 2 + ⟪b, θ⟫ + c` on a real Hilbert
space `V`, parameterized by a continuous linear operator `A : V →L[ℝ] V`, a linear term `b : V`,
and a scalar offset `c : ℝ`. -/
def quadraticLoss (A : V →L[ℝ] V) (b : V) (c : ℝ) (θ : V) : ℝ :=
  ⟪θ, A θ⟫_ℝ / 2 + ⟪b, θ⟫_ℝ + c

omit [CompleteSpace V] in
theorem quadraticLoss_def (A : V →L[ℝ] V) (b : V) (c : ℝ) (θ : V) :
    quadraticLoss A b c θ = ⟪θ, A θ⟫_ℝ / 2 + ⟪b, θ⟫_ℝ + c :=
  rfl

omit [CompleteSpace V] in
@[simp]
theorem quadraticLoss_zero (A : V →L[ℝ] V) (b : V) (c : ℝ) :
    quadraticLoss A b c 0 = c := by
  simp [quadraticLoss]

/-- When `A : V →L[ℝ] V` is symmetric, the quadratic loss `E(θ) = ⟪θ, A θ⟫ / 2 + ⟪b, θ⟫ + c` has
gradient `∇ E(θ) = A θ + b` at every `θ ∈ V`. -/
theorem hasGradientAt_quadraticLoss {A : V →L[ℝ] V}
    (hA : (A : V →ₗ[ℝ] V).IsSymmetric) (b : V) (c : ℝ) (θ : V) :
    HasGradientAt (quadraticLoss A b c) (A θ + b) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hquad := ((hasFDerivAt_id θ).inner ℝ A.hasFDerivAt).const_mul (2⁻¹ : ℝ)
  have hlin : HasFDerivAt (fun x : V ↦ ⟪b, x⟫_ℝ) (innerSL ℝ b) θ :=
    (innerSL ℝ b).hasFDerivAt
  have hsum := (hquad.add hlin).add_const c
  have hfun : (fun x : V ↦ ((fun y : V ↦ (2⁻¹ : ℝ) * ⟪id y, A y⟫_ℝ) +
      fun x : V ↦ ⟪b, x⟫_ℝ) x + c) = quadraticLoss A b c := by
    ext x
    simp [quadraticLoss, div_eq_inv_mul]
  rw [hfun] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, innerSL_apply_apply,
    toDual_apply_apply, smul_eq_mul, inner_add_left]
  have hsymm : ⟪A θ, v⟫_ℝ = ⟪θ, A v⟫_ℝ := hA θ v
  have hcomm : ⟪v, A θ⟫_ℝ = ⟪A θ, v⟫_ℝ := real_inner_comm (A θ) v
  linarith

/-- For symmetric `A`, `lossGrad (quadraticLoss A b c) θ = A θ + b`. -/
theorem lossGrad_quadraticLoss {A : V →L[ℝ] V}
    (hA : (A : V →ₗ[ℝ] V).IsSymmetric) (b : V) (c : ℝ) (θ : V) :
    lossGrad (quadraticLoss A b c) θ = A θ + b :=
  HasGradientAt.lossGrad (hasGradientAt_quadraticLoss hA b c θ)

/-- For symmetric `A`, the loss gradient `θ ↦ A θ + b` of `quadraticLoss A b c` has Fréchet
derivative `A` at every `θ ∈ V`. -/
theorem hasFDerivAt_lossGrad_quadraticLoss {A : V →L[ℝ] V}
    (hA : (A : V →ₗ[ℝ] V).IsSymmetric) (b : V) (c : ℝ) (θ : V) :
    HasFDerivAt (lossGrad (quadraticLoss A b c)) A θ := by
  have h : lossGrad (quadraticLoss A b c) = fun x : V ↦ A x + b :=
    funext (lossGrad_quadraticLoss hA b c)
  rw [h]
  exact A.hasFDerivAt.add_const b

/-- For symmetric `A`, `lossHessian (quadraticLoss A b c) θ = A`. -/
theorem lossHessian_quadraticLoss {A : V →L[ℝ] V}
    (hA : (A : V →ₗ[ℝ] V).IsSymmetric) (b : V) (c : ℝ) (θ : V) :
    lossHessian (quadraticLoss A b c) θ = A :=
  HasFDerivAt.lossHessian (hasFDerivAt_lossGrad_quadraticLoss hA b c θ)

/-- For symmetric `A`, `H(θ) g(θ) = A(A θ + b)` for the quadratic loss `quadraticLoss A b c`. -/
theorem lossHessian_apply_lossGrad_quadraticLoss {A : V →L[ℝ] V}
    (hA : (A : V →ₗ[ℝ] V).IsSymmetric) (b : V) (c : ℝ) (θ : V) :
    lossHessian (quadraticLoss A b c) θ (lossGrad (quadraticLoss A b c) θ) = A (A θ + b) := by
  rw [lossHessian_quadraticLoss hA b c θ, lossGrad_quadraticLoss hA b c θ]

/-! ### Spectral Eigenbasis Expansion of Quadratic Losses -/

section Eigenbasis

variable {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℝ V)
  {A : V →L[ℝ] V} {lam : ι → ℝ}

omit [CompleteSpace V] in
/-- If `(uᵢ)` is an orthonormal eigenbasis of `A` with eigenvalues `(λᵢ)`, then
`⟪uᵢ, A x⟫ = λᵢ ⟪uᵢ, x⟫` for every `i` and `x ∈ V`. -/
theorem inner_eigenbasis_apply (hu : ∀ i, A (u i) = lam i • u i) (i : ι) (x : V) :
    ⟪u i, A x⟫_ℝ = lam i * ⟪u i, x⟫_ℝ := by
  classical
  conv_lhs => rw [← u.sum_repr x]
  rw [map_sum, inner_sum]
  have hterm : ∀ j ∈ Finset.univ, ⟪u i, A ((u.repr x j) • u j)⟫_ℝ =
      if j = i then lam i * ⟪u i, x⟫_ℝ else 0 := by
    intro j _
    rw [ContinuousLinearMap.map_smul, hu j, smul_smul, real_inner_smul_right,
      u.repr_apply_apply]
    rcases eq_or_ne j i with rfl | hji
    · simp [u.orthonormal.1 j, mul_comm]
    · simp [hji, u.orthonormal.2 hji.symm]
  rw [Finset.sum_congr rfl hterm]
  simp

omit [CompleteSpace V] in
/-- Any continuous linear operator `A : V →L[ℝ] V` diagonalized by an orthonormal eigenbasis `(uᵢ)`
with real eigenvalues `(λᵢ)` is symmetric. -/
theorem isSymmetric_of_orthonormalBasis_eigenvalues (hu : ∀ i, A (u i) = lam i • u i) :
    (A : V →ₗ[ℝ] V).IsSymmetric := by
  intro x y
  change ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ
  rw [← u.sum_inner_mul_inner (A x) y, ← u.sum_inner_mul_inner x (A y)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ⟪A x, u i⟫_ℝ = lam i * ⟪x, u i⟫_ℝ := by
    rw [real_inner_comm (u i) (A x), inner_eigenbasis_apply u hu i x, real_inner_comm (u i) x]
  have h2 : ⟪u i, A y⟫_ℝ = lam i * ⟪u i, y⟫_ℝ :=
    inner_eigenbasis_apply u hu i y
  rw [h1, h2]
  ring

omit [CompleteSpace V] in
/-- Spectral expansion of `A(A θ + b)` in an orthonormal eigenbasis `(uᵢ)` of `A` with eigenvalues
`(λᵢ)`: `A(A θ + b) = ∑ᵢ (λᵢ² ⟪uᵢ, θ⟫ + λᵢ ⟪uᵢ, b⟫) uᵢ`. -/
theorem quadraticLoss_hessian_grad_eigenbasis (hu : ∀ i, A (u i) = lam i • u i) (b θ : V) :
    A (A θ + b) = ∑ i : ι, ((lam i) ^ 2 * ⟪u i, θ⟫_ℝ + lam i * ⟪u i, b⟫_ℝ) • u i := by
  conv_lhs => rw [← u.sum_repr (A (A θ + b))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [u.repr_apply_apply, inner_eigenbasis_apply u hu i (A θ + b), inner_add_right,
    inner_eigenbasis_apply u hu i θ]
  congr 1
  ring

omit [CompleteSpace V] in
/-- In an orthonormal eigenbasis `(uᵢ)` of `A` with eigenvalues `(λᵢ)`, the corridor condition
`A(A θ + b) = 0` holds at `θ` if and only if for every eigenmode `i`, either `λᵢ = 0` or
`λᵢ ⟪uᵢ, θ⟫ + ⟪uᵢ, b⟫ = 0`. -/
theorem quadraticLoss_hessian_grad_eq_zero_iff_eigenbasis
    (hu : ∀ i, A (u i) = lam i • u i) (b θ : V) :
    A (A θ + b) = 0 ↔ ∀ i : ι, lam i = 0 ∨ lam i * ⟪u i, θ⟫_ℝ + ⟪u i, b⟫_ℝ = 0 := by
  have h_zero_iff : A (A θ + b) = 0 ↔ ∀ i : ι, ⟪u i, A (A θ + b)⟫_ℝ = 0 := by
    constructor
    · intro h i
      simp [h]
    · intro h
      rw [← u.sum_repr (A (A θ + b))]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [u.repr_apply_apply, h i, zero_smul]
  rw [h_zero_iff]
  refine forall_congr' fun i ↦ ?_
  rw [inner_eigenbasis_apply u hu i (A θ + b), inner_add_right,
    inner_eigenbasis_apply u hu i θ, mul_eq_zero]

omit [CompleteSpace V] in
/-- If all eigenvalues `λᵢ` of `A` in an orthonormal eigenbasis `(uᵢ)` vanish, then `A = 0`. -/
theorem eq_zero_of_forall_eigenvalue_eq_zero
    (hu : ∀ i, A (u i) = lam i • u i) (hlam : ∀ i : ι, lam i = 0) :
    A = 0 := by
  ext x
  rw [← u.sum_repr x, map_sum]
  simp [hu, hlam]

omit [CompleteSpace V] in
/-- If all eigenvalues `λᵢ` of `A` in an orthonormal eigenbasis `(uᵢ)` vanish, then the quadratic
loss reduces to the affine function `E(θ) = ⟪b, θ⟫ + c`. -/
theorem quadraticLoss_eq_affine_of_forall_eigenvalue_eq_zero
    (hu : ∀ i, A (u i) = lam i • u i) (hlam : ∀ i : ι, lam i = 0)
    (b : V) (c : ℝ) (θ : V) :
    quadraticLoss A b c θ = ⟪b, θ⟫_ℝ + c := by
  rw [eq_zero_of_forall_eigenvalue_eq_zero u hu hlam]
  simp [quadraticLoss]

/-- When `A(A θ + b) = 0`, the gradient `∇ E(θ) = A θ + b` of `quadraticLoss A b c` reduces in an
orthonormal eigenbasis `(uᵢ)` of `A` to the `θ`-independent constant vector
`∑_{i : λᵢ = 0} ⟪uᵢ, b⟫ uᵢ`. -/
theorem lossGrad_quadraticLoss_eigenbasis_of_hessian_grad_eq_zero
    (hu : ∀ i, A (u i) = lam i • u i) (b : V) (c : ℝ) {θ : V} (hθ : A (A θ + b) = 0) :
    lossGrad (quadraticLoss A b c) θ =
      ∑ i ∈ Finset.univ.filter (fun i ↦ lam i = 0), ⟪u i, b⟫_ℝ • u i := by
  have hA : (A : V →ₗ[ℝ] V).IsSymmetric :=
    isSymmetric_of_orthonormalBasis_eigenvalues u hu
  have hmode := (quadraticLoss_hessian_grad_eq_zero_iff_eigenbasis u hu b θ).mp hθ
  rw [lossGrad_quadraticLoss hA b c θ, ← u.sum_repr (A θ + b), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [u.repr_apply_apply, inner_add_right, inner_eigenbasis_apply u hu i θ]
  by_cases hlam : lam i = 0
  · simp [hlam]
  · have hzero : lam i * ⟪u i, θ⟫_ℝ + ⟪u i, b⟫_ℝ = 0 :=
      (hmode i).resolve_left hlam
    simp [hlam, hzero]

end Eigenbasis

/-! ### Coordinate-Free Characterization of Quadratic Losses on Corridors -/

omit [CompleteSpace V] in
/-- For a symmetric operator `A : V →L[ℝ] V`, any two points `θ₁, θ₂ ∈ V` satisfying the corridor
equation `A(A θ₁ + b) = 0` and `A(A θ₂ + b) = 0` have the same image `A θ₁ = A θ₂`. -/
theorem apply_eq_of_isSymmetric_of_hessian_grad_eq_zero {A : V →L[ℝ] V}
    (hA : (A : V →ₗ[ℝ] V).IsSymmetric) {b θ₁ θ₂ : V}
    (h₁ : A (A θ₁ + b) = 0) (h₂ : A (A θ₂ + b) = 0) :
    A θ₁ = A θ₂ := by
  have hA2 : A (A (θ₁ - θ₂)) = 0 := by
    have hcalc : A (A (θ₁ - θ₂)) = A (A θ₁ + b) - A (A θ₂ + b) := by
      simp only [map_sub, map_add]
      abel
    rw [hcalc, h₁, h₂, sub_self]
  have hinner : ⟪A (θ₁ - θ₂), A (θ₁ - θ₂)⟫_ℝ = 0 := by
    have hsymm : ⟪A (θ₁ - θ₂), A (θ₁ - θ₂)⟫_ℝ = ⟪θ₁ - θ₂, A (A (θ₁ - θ₂))⟫_ℝ :=
      hA (θ₁ - θ₂) (A (θ₁ - θ₂))
    rw [hsymm, hA2, inner_zero_right]
  have hsub : A (θ₁ - θ₂) = 0 := inner_self_eq_zero.mp hinner
  rwa [map_sub, sub_eq_zero] at hsub

/-- If `A` is symmetric and `A(A θ + b) = 0` for all `θ ∈ U`, then the loss gradient
`lossGrad (quadraticLoss A b c)` is constant on `U`. -/
theorem lossGrad_quadraticLoss_const_of_hessian_grad_eq_zero {A : V →L[ℝ] V}
    (hA : (A : V →ₗ[ℝ] V).IsSymmetric) (b : V) (c : ℝ) {U : Set V}
    (hU : ∀ θ ∈ U, A (A θ + b) = 0) {θ₁ θ₂ : V} (h₁ : θ₁ ∈ U) (h₂ : θ₂ ∈ U) :
    lossGrad (quadraticLoss A b c) θ₁ = lossGrad (quadraticLoss A b c) θ₂ := by
  rw [lossGrad_quadraticLoss hA b c θ₁, lossGrad_quadraticLoss hA b c θ₂,
    apply_eq_of_isSymmetric_of_hessian_grad_eq_zero hA (hU θ₁ h₁) (hU θ₂ h₂)]

/-- If `A` is symmetric and `A(A θ + b) = 0` on a nonempty set `U ⊆ V`, then `quadraticLoss A b c`
has a constant gradient `g₀` on `U` and coincides with the affine function `θ ↦ ⟪g₀, θ⟫ + c₀` on
`U`. -/
theorem quadraticLoss_eq_affine_on_of_hessian_grad_eq_zero {A : V →L[ℝ] V}
    (hA : (A : V →ₗ[ℝ] V).IsSymmetric) (b : V) (c : ℝ) {U : Set V}
    (hne : U.Nonempty) (hU : ∀ θ ∈ U, A (A θ + b) = 0) :
    ∃ (g₀ : V) (c₀ : ℝ),
      (∀ θ ∈ U, lossGrad (quadraticLoss A b c) θ = g₀) ∧
      (∀ θ ∈ U, quadraticLoss A b c θ = ⟪g₀, θ⟫_ℝ + c₀) := by
  rcases hne with ⟨θ₀, hθ₀⟩
  refine ⟨A θ₀ + b, c - ⟪θ₀, A θ₀⟫_ℝ / 2, fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
  · rw [lossGrad_quadraticLoss hA b c θ,
      apply_eq_of_isSymmetric_of_hessian_grad_eq_zero hA (hU θ hθ) (hU θ₀ hθ₀)]
  · have hAθ : A θ = A θ₀ :=
      apply_eq_of_isSymmetric_of_hessian_grad_eq_zero hA (hU θ hθ) (hU θ₀ hθ₀)
    have hinner1 : ⟪θ, A θ⟫_ℝ = ⟪A θ₀, θ⟫_ℝ := by
      rw [hAθ, real_inner_comm]
    have hsymm : ⟪A θ, θ₀⟫_ℝ = ⟪θ, A θ₀⟫_ℝ := hA θ θ₀
    have hinner2 : ⟪θ, A θ⟫_ℝ = ⟪θ₀, A θ₀⟫_ℝ := by
      calc ⟪θ, A θ⟫_ℝ = ⟪θ, A θ₀⟫_ℝ := by rw [hAθ]
        _ = ⟪A θ, θ₀⟫_ℝ := hsymm.symm
        _ = ⟪A θ₀, θ₀⟫_ℝ := by rw [hAθ]
        _ = ⟪θ₀, A θ₀⟫_ℝ := real_inner_comm θ₀ (A θ₀)
    simp only [quadraticLoss, inner_add_left]
    linarith

/-- On any nonempty open corridor `U ⊆ V` of a symmetric quadratic loss `quadraticLoss A b c`, the
loss gradient is constant and the quadratic loss coincides with an affine function
`θ ↦ ⟪g₀, θ⟫ + c₀` on `U`. -/
theorem IsCorridor.quadraticLoss_eq_affine_on {A : V →L[ℝ] V}
    (hA : (A : V →ₗ[ℝ] V).IsSymmetric) (b : V) (c : ℝ) {U : Set V}
    (hOpen : IsOpen U) (hne : U.Nonempty) (hC : IsCorridor (quadraticLoss A b c) U) :
    ∃ (g₀ : V) (c₀ : ℝ),
      (∀ θ ∈ U, lossGrad (quadraticLoss A b c) θ = g₀) ∧
      (∀ θ ∈ U, quadraticLoss A b c θ = ⟪g₀, θ⟫_ℝ + c₀) := by
  refine quadraticLoss_eq_affine_on_of_hessian_grad_eq_zero hA b c hne fun θ hθ ↦ ?_
  have hHg := hC.lossHessian_apply_lossGrad_eq_zero hOpen
    (fun x _ ↦ (hasFDerivAt_lossGrad_quadraticLoss hA b c x).differentiableAt) θ hθ
  rwa [lossHessian_apply_lossGrad_quadraticLoss hA b c θ] at hHg

/-- When `A = 0`, any subset `U ⊆ V` is a corridor for the affine loss
`quadraticLoss 0 b c = (θ ↦ ⟪b, θ⟫ + c)`. -/
theorem isCorridor_quadraticLoss_zero (b : V) (c : ℝ) (U : Set V) :
    IsCorridor (quadraticLoss (0 : V →L[ℝ] V) b c) U := by
  have hA : ((0 : V →L[ℝ] V) : V →ₗ[ℝ] V).IsSymmetric := fun _ _ ↦ by simp
  have hH : lossHessian (quadraticLoss (0 : V →L[ℝ] V) b c) = fun _ ↦ 0 :=
    funext (lossHessian_quadraticLoss hA b c)
  refine isCorridor_of_lossHessian_apply_lossGrad_eq_zero
    (fun θ _ ↦ (hasFDerivAt_lossGrad_quadraticLoss hA b c θ).differentiableAt)
    (by rw [hH]; exact continuousOn_const)
    (fun θ _ ↦ by simp [lossHessian_apply_lossGrad_quadraticLoss hA b c θ])

/-- A nonempty open set `U ⊆ V` is a corridor for a symmetric quadratic loss
`E(θ) = ⟪θ, A θ⟫ / 2 + ⟪b, θ⟫ + c` if and only if `A = 0` (so that `E` is globally affine). -/
theorem isCorridor_quadraticLoss_open_iff_eq_zero {A : V →L[ℝ] V}
    (hA : (A : V →ₗ[ℝ] V).IsSymmetric) (b : V) (c : ℝ) {U : Set V}
    (hOpen : IsOpen U) (hne : U.Nonempty) :
    IsCorridor (quadraticLoss A b c) U ↔ A = 0 := by
  constructor
  · intro hC
    rcases hne with ⟨θ₀, hθ₀⟩
    have hU : ∀ θ ∈ U, A (A θ + b) = 0 := by
      intro θ hθ
      have hHg := hC.lossHessian_apply_lossGrad_eq_zero hOpen
        (fun x _ ↦ (hasFDerivAt_lossGrad_quadraticLoss hA b c x).differentiableAt) θ hθ
      rwa [lossHessian_apply_lossGrad_quadraticLoss hA b c θ] at hHg
    ext v
    have hcont : Continuous (fun r : ℝ ↦ θ₀ + r • v) := by fun_prop
    have hnhds : (fun r : ℝ ↦ θ₀ + r • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hOpen.mem_nhds hθ₀)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let r : ℝ := ε / 2
    have hr_pos : 0 < r := half_pos hε
    have hr_mem : r ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact half_lt_self hε
    have hθr : θ₀ + r • v ∈ U := hball hr_mem
    have hA_eq : A (θ₀ + r • v) = A θ₀ :=
      apply_eq_of_isSymmetric_of_hessian_grad_eq_zero hA (hU (θ₀ + r • v) hθr) (hU θ₀ hθ₀)
    have hsmul : r • A v = 0 := by
      have : A θ₀ + r • A v = A θ₀ + 0 := by
        rw [← map_smul, ← map_add, hA_eq, add_zero]
      exact add_left_cancel this
    simpa [hr_pos.ne'] using hsmul
  · rintro rfl
    exact isCorridor_quadraticLoss_zero b c U

/-! ### Section 4.1 Separation Between Convex Functions and Corridors -/

omit [CompleteSpace V] in
/-- The quadratic loss `E(θ) = ‖θ‖² / 2` is convex on `V`. -/
theorem convexOn_halfNormSqLoss :
    ConvexOn ℝ Set.univ (halfNormSqLoss : V → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [halfNormSqLoss, smul_eq_mul]
  have h1 : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm y x, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have h2 : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg ‖x - y‖
  have h3 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm y x, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have h4 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2
        = a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 -
            (a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2) := by
          rw [hab, mul_one, mul_one, h1]
      _ = a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by ring
      _ = a * b * ‖x - y‖ ^ 2 := by rw [h3]
  have h5 : 0 ≤ a * b * ‖x - y‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) h2
  linarith

/-- On a nontrivial Hilbert space `V`, no nonempty open set `U ⊆ V` is a corridor for the convex
quadratic loss `E(θ) = ‖θ‖² / 2`. -/
theorem not_isCorridor_halfNormSqLoss_of_nonempty [Nontrivial V] {U : Set V}
    (hOpen : IsOpen U) (hne : U.Nonempty) :
    ¬IsCorridor (halfNormSqLoss : V → ℝ) U := by
  rcases hne with ⟨θ₀, hθ₀⟩
  rcases ne_or_eq θ₀ 0 with hne0 | rfl
  · exact not_isCorridor_halfNormSqLoss_of_exists_ne_zero hOpen hθ₀ hne0
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hθ₀)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    let θ : V := ((ε / 2) / ‖v‖) • v
    have hθ_ne : θ ≠ 0 :=
      smul_ne_zero (div_ne_zero (half_pos hε).ne' (norm_ne_zero_iff.mpr hv)) hv
    have hθ_norm : ‖θ‖ = ε / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (half_pos hε).le (norm_nonneg v)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
    have hθ_mem : θ ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, hθ_norm]
      exact half_lt_self hε
    exact not_isCorridor_halfNormSqLoss_of_exists_ne_zero hOpen hθ_mem hθ_ne

omit [CompleteSpace V] in
/-- On a nontrivial normed space `V`, the inverted cone loss `E(θ) = β - α ‖θ‖` with `α > 0` is
not convex on `V`. -/
theorem not_convexOn_concaveConeLoss [Nontrivial V] {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ¬ConvexOn ℝ Set.univ (concaveConeLoss α β : V → ℝ) := by
  intro hConv
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hmid := hConv.2 (mem_univ v) (mem_univ (-v))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hzero : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [hzero, concaveConeLoss_zero] at hmid
  simp only [concaveConeLoss_def, smul_eq_mul, norm_neg] at hmid
  have hpos : 0 < α * ‖v‖ := mul_pos hα (norm_pos_iff.mpr hv)
  linarith

/-- The set of convex loss functions and the set of functions admitting corridors have non-empty
symmetric difference:
* `halfNormSqLoss` (`E(θ) = ‖θ‖² / 2`) is smooth and convex on `V`, yet admits no nonempty open
  corridor;
* `concaveConeLoss 1 0` (`E(θ) = -‖θ‖`) is concave and not convex on `V`, yet `{0}ᶜ` is an open
  corridor for it. -/
theorem convex_not_corridor_and_concave_corridor_witness [Nontrivial V] :
    (ConvexOn ℝ Set.univ (halfNormSqLoss : V → ℝ) ∧
      ∀ U : Set V, IsOpen U → U.Nonempty → ¬IsCorridor (halfNormSqLoss : V → ℝ) U) ∧
    (ConcaveOn ℝ Set.univ (concaveConeLoss 1 0 : V → ℝ) ∧
      IsCorridor (concaveConeLoss 1 0 : V → ℝ) {0}ᶜ ∧
      ¬ConvexOn ℝ Set.univ (concaveConeLoss 1 0 : V → ℝ)) :=
  ⟨⟨convexOn_halfNormSqLoss, fun _ hOpen hne ↦ not_isCorridor_halfNormSqLoss_of_nonempty hOpen hne⟩,
   ⟨concaveOn_concaveConeLoss zero_le_one 0,
    isCorridor_concaveConeLoss_compl_zero 1 0,
    not_convexOn_concaveConeLoss zero_lt_one 0⟩⟩

end Papers.arxiv_2402_08818

end
