module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Wei Li, Alberto F. Martín,
   "Adaptive Finite Element Interpolated Neural Networks", arXiv:2403.14054 (v2),
   https://arxiv.org/abs/2403.14054v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.MinimalResidual
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.PetrovGalerkin

/-!
# Continuous and Petrov–Galerkin Weak Formulations and Discrete Riesz Residuals

This module formalizes Sections 2.1–2.2 and the discrete Riesz/basis residual operators of
Section 2.4 of Badia, Li, and Martín (`arXiv:2403.14054v2`), establishing the continuous lifted
weak PDE problem, continuous and discrete inf–sup well-posedness, the discrete finite element
residual `R_h`, its discrete Riesz projection `r_h = B_h⁻¹ R_h`, coordinate residual vectors,
and spectrally equivalent Riesz preconditioning.

## Main declarations

- `Papers.arxiv_2403_14054.IsWeakSolution`, `Papers.arxiv_2403_14054.pdeResidual`,
  `Papers.arxiv_2403_14054.existsUnique_weakSolution`: continuous lifted weak PDE problem,
  residual functional, and Nečas–Babuška well-posedness.
- `Papers.arxiv_2403_14054.IsPetrovGalerkinSol`,
  `Papers.arxiv_2403_14054.existsUnique_petrovGalerkinSol`: Petrov–Galerkin discretisation and
  equal-dimension inf–sup well-posedness.
- `Papers.arxiv_2403_14054.feResidual`, `Papers.arxiv_2403_14054.rieszResidual`,
  `Papers.arxiv_2403_14054.residualBasisEquiv`,
  `Papers.arxiv_2403_14054.rieszPreconditionedLoss_bounds`: discrete weak residual, discrete
  Riesz projector, basis isomorphism, and Riesz preconditioner equivalence.

## Source correspondence

- `method.tex` (`arXiv:2403.14054v2`):
  - `\label{subsec:method-contprob}`,
    `\label{eq:conv_diff_react_weak_residual}`: `restrictedForm`, `shiftedRhs`, `liftedState`,
    `IsWeakSolution`, `pdeResidual`, `pdeResidual_eq_zero_iff`, `existsUnique_weakSolution`,
    `abs_apply_le_of_apply_le`.
  - `\label{subsec:method-fem}`,
    `\label{eq:discrete-infsup}`: `discreteShiftedRhs`, `IsPetrovGalerkinSol`,
    `existsUnique_petrovGalerkinSol`, `feResidual`, `rieszResidual`.
  - `\label{subsec:method-feinn}`, Remark 2.3: `norm_rieszResidual_eq_norm_feResidual`,
    `residualBasisEquiv`, `rieszPreconditionedLoss_bounds`.

## Formalization Notes

None in Sections 2.1–2.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_14054

open scoped InnerProductSpace

/-! ### 1. Continuous Weak Formulation (`subsec:method-contprob`) -/

section ContinuousProblem

variable {Utilde : Type*} [NormedAddCommGroup Utilde] [InnerProductSpace ℝ Utilde]

/-- Restriction `U →L[ℝ] U →L[ℝ] ℝ` of an ambient continuous bilinear form
`a : Utilde →L[ℝ] U →L[ℝ] ℝ` to the zero-trace trial subspace `U ≤ Utilde`. -/
def restrictedForm (U : Submodule ℝ Utilde) (a : Utilde →L[ℝ] U →L[ℝ] ℝ) :
    U →L[ℝ] U →L[ℝ] ℝ :=
  a.comp U.subtypeL

lemma restrictedForm_def (U : Submodule ℝ Utilde) (a : Utilde →L[ℝ] U →L[ℝ] ℝ) :
    restrictedForm U a = a.comp U.subtypeL := by rfl

@[simp]
lemma restrictedForm_apply (U : Submodule ℝ Utilde) (a : Utilde →L[ℝ] U →L[ℝ] ℝ) (u v : U) :
    restrictedForm U a u v = a (U.subtypeL u) v := by rfl

/-- Continuous shifted right-hand side `v ↦ ℓ v - a ubar v` on `U` accounting for a Dirichlet
lifting `ubar ∈ Utilde`. -/
def shiftedRhs (U : Submodule ℝ Utilde) (a : Utilde →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ubar : Utilde) : StrongDual ℝ U :=
  ℓ - a ubar

lemma shiftedRhs_def (U : Submodule ℝ Utilde) (a : Utilde →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ubar : Utilde) :
    shiftedRhs U a ℓ ubar = ℓ - a ubar := by rfl

@[simp]
lemma shiftedRhs_apply (U : Submodule ℝ Utilde) (a : Utilde →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ubar : Utilde) (v : U) :
    shiftedRhs U a ℓ ubar v = ℓ v - a ubar v := by rfl

/-- Full lifted trial state `(u : Utilde) + ubar ∈ Utilde` combining the homogeneous component
`u ∈ U` with the Dirichlet lifting `ubar ∈ Utilde`. -/
def liftedState (U : Submodule ℝ Utilde) (ubar : Utilde) (u : U) : Utilde :=
  (u : Utilde) + ubar

lemma liftedState_def (U : Submodule ℝ Utilde) (ubar : Utilde) (u : U) :
    liftedState U ubar u = (u : Utilde) + ubar := by rfl

@[simp]
lemma liftedState_zero_lifting (U : Submodule ℝ Utilde) (u : U) :
    liftedState U 0 u = (u : Utilde) :=
  add_zero _

/-- Abstract continuous weak PDE problem: `u ∈ U` satisfies `a(u, v) = ℓ(v) - a(ubar, v)` for all
`v ∈ U`. -/
def IsWeakSolution (U : Submodule ℝ Utilde) (a : Utilde →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ubar : Utilde) (u : U) : Prop :=
  ∀ v : U, a (U.subtypeL u) v = ℓ v - a ubar v

lemma isWeakSolution_def (U : Submodule ℝ Utilde) (a : Utilde →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (ubar : Utilde) (u : U) :
    IsWeakSolution U a ℓ ubar u = (∀ v : U, a (U.subtypeL u) v = ℓ v - a ubar v) := by rfl

@[simp]
lemma isWeakSolution_iff {U : Submodule ℝ Utilde} {a : Utilde →L[ℝ] U →L[ℝ] ℝ}
    {ℓ : StrongDual ℝ U} {ubar : Utilde} {u : U} :
    IsWeakSolution U a ℓ ubar u ↔ ∀ v : U, a (U.subtypeL u) v = ℓ v - a ubar v := by rfl

/-- Continuous weak PDE residual functional `R(w) = ℓ(·) - a(w + ubar, ·) ∈ U'`. -/
def pdeResidual (U : Submodule ℝ Utilde) (a : Utilde →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ubar : Utilde) (w : U) : StrongDual ℝ U :=
  ℓ - a (liftedState U ubar w)

lemma pdeResidual_def (U : Submodule ℝ Utilde) (a : Utilde →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ubar : Utilde) (w : U) :
    pdeResidual U a ℓ ubar w = ℓ - a (liftedState U ubar w) := by rfl

@[simp]
lemma pdeResidual_apply (U : Submodule ℝ Utilde) (a : Utilde →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ubar : Utilde) (w v : U) :
    pdeResidual U a ℓ ubar w v = ℓ v - a ((w : Utilde) + ubar) v := by rfl

/-- The continuous PDE residual vanishes at `u ∈ U` if and only if `u` solves the abstract weak
formulation. -/
theorem pdeResidual_eq_zero_iff {U : Submodule ℝ Utilde} {a : Utilde →L[ℝ] U →L[ℝ] ℝ}
    {ℓ : StrongDual ℝ U} {ubar : Utilde} {u : U} :
    pdeResidual U a ℓ ubar u = 0 ↔ IsWeakSolution U a ℓ ubar u := by
  rw [ContinuousLinearMap.ext_iff, isWeakSolution_iff]
  refine forall_congr' fun v ↦ ?_
  simp only [pdeResidual_apply, zero_apply, map_add, add_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype]
  constructor <;> intro h <;> linarith

/-- By linearity, a one-sided bilinear continuity bound `B u v ≤ γ * ‖u‖ * ‖v‖` on real normed
spaces is equivalent to the two-sided bound `|B u v| ≤ γ * ‖u‖ * ‖v‖`. -/
theorem abs_apply_le_of_apply_le {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] F →L[ℝ] ℝ) {γ : ℝ}
    (hB : ∀ u : E, ∀ v : F, B u v ≤ γ * ‖u‖ * ‖v‖) (u : E) (v : F) :
    |B u v| ≤ γ * ‖u‖ * ‖v‖ := by
  refine abs_le.mpr ⟨?_, hB u v⟩
  have hneg := hB (-u) v
  simp only [map_neg, neg_apply, norm_neg] at hneg
  linarith

/-- Well-posedness of the abstract continuous weak PDE problem on a complete trial space `U` under
the continuous inf–sup condition and adjoint nondegeneracy. -/
theorem existsUnique_weakSolution (U : Submodule ℝ Utilde) [CompleteSpace U]
    (a : Utilde →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (ubar : Utilde) {β₀ : ℝ}
    (hβ₀ : (restrictedForm U a).SatisfiesInfSupWith β₀)
    (hnd : (restrictedForm U a).IsAdjointNondegenerate) :
    ∃! u : U, IsWeakSolution U a ℓ ubar u := by
  simpa [IsWeakSolution, restrictedForm_apply, shiftedRhs_apply] using
    (restrictedForm U a).existsUnique_of_satisfiesInfSupWith hβ₀ hnd (shiftedRhs U a ℓ ubar)

/-- Discrete shifted right-hand side `v ↦ ℓ v - a ubar_h v` induced by a finite element lifting
`ubar_h ∈ Utilde`. -/
def discreteShiftedRhs (U : Submodule ℝ Utilde) (a : Utilde →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U)
    (ubar_h : Utilde) : StrongDual ℝ U :=
  ℓ - a ubar_h

lemma discreteShiftedRhs_def (U : Submodule ℝ Utilde) (a : Utilde →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (ubar_h : Utilde) :
    discreteShiftedRhs U a ℓ ubar_h = ℓ - a ubar_h := by rfl

@[simp]
lemma discreteShiftedRhs_apply (U : Submodule ℝ Utilde) (a : Utilde →L[ℝ] U →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ U) (ubar_h : Utilde) (v : U) :
    discreteShiftedRhs U a ℓ ubar_h v = ℓ v - a ubar_h v := by rfl

/-- When the discrete Dirichlet lifting coincides with `ubar`, the discrete and continuous shifted
right-hand sides agree. -/
theorem discreteShiftedRhs_eq_shiftedRhs_of_eq (U : Submodule ℝ Utilde)
    (a : Utilde →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) {ubar ubar_h : Utilde}
    (h : ubar_h = ubar) :
    discreteShiftedRhs U a ℓ ubar_h = shiftedRhs U a ℓ ubar := by
  subst h; rfl

end ContinuousProblem

/-! ### 2. Petrov–Galerkin Discretisation and Discrete Riesz Projector (`subsec:method-fem`) -/

section DiscreteResidual

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Petrov–Galerkin discrete weak problem on `U_h × V_h`: `u_h ∈ U_h` satisfies
`B u_h v_h = ℓbar v_h` for all `v_h ∈ V_h`. -/
def IsPetrovGalerkinSol (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (U_h V_h : Submodule ℝ U) (u_h : U) : Prop :=
  u_h ∈ U_h ∧ ∀ v_h ∈ V_h, B u_h v_h = ℓbar v_h

lemma isPetrovGalerkinSol_def (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (U_h V_h : Submodule ℝ U) (u_h : U) :
    IsPetrovGalerkinSol B ℓbar U_h V_h u_h =
      (u_h ∈ U_h ∧ ∀ v_h ∈ V_h, B u_h v_h = ℓbar v_h) := by rfl

@[simp]
lemma isPetrovGalerkinSol_iff {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {U_h V_h : Submodule ℝ U} {u_h : U} :
    IsPetrovGalerkinSol B ℓbar U_h V_h u_h ↔
      u_h ∈ U_h ∧ ∀ v_h ∈ V_h, B u_h v_h = ℓbar v_h := by rfl

/-- Well-posedness of the Petrov–Galerkin finite element problem when `dim U_h = dim V_h` and the
discrete inf–sup condition holds on `U_h × V_h`. -/
theorem existsUnique_petrovGalerkinSol (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (U_h V_h : Submodule ℝ U) [FiniteDimensional ℝ U_h] [FiniteDimensional ℝ V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (hdim : Module.finrank ℝ U_h = Module.finrank ℝ V_h) :
    ∃! u_h : U, IsPetrovGalerkinSol B ℓbar U_h V_h u_h := by
  let B_h := B.bilinearComp U_h.subtypeL V_h.subtypeL
  have hnd : B_h.IsAdjointNondegenerate := B_h.isAdjointNondegenerate_of_finrank_eq hβ hdim
  obtain ⟨u_sub, hu_sub, huniq⟩ :=
    B_h.existsUnique_of_satisfiesInfSupWith hβ hnd (ℓbar.comp V_h.subtypeL)
  refine ⟨u_sub.1, ⟨u_sub.2, fun v_h hv_h ↦ hu_sub ⟨v_h, hv_h⟩⟩, fun w ⟨hw, hgal⟩ ↦ ?_⟩
  have hsub : (⟨w, hw⟩ : U_h) = u_sub := huniq ⟨w, hw⟩ fun ⟨v_h, hv_h⟩ ↦ hgal v_h hv_h
  exact congrArg Subtype.val hsub

/-- Restricted finite element residual `R_h(w) ∈ V_h'` defined by
`v_h ↦ ℓbar(v_h) - B(w, v_h)`. -/
def feResidual (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U)
    (w : U) : StrongDual ℝ V_h :=
  (ℓbar - B w).comp V_h.subtypeL

lemma feResidual_def (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U)
    (w : U) :
    feResidual B ℓbar V_h w = (ℓbar - B w).comp V_h.subtypeL := by rfl

@[simp]
lemma feResidual_apply (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U)
    (w : U) (v_h : V_h) :
    feResidual B ℓbar V_h w v_h = ℓbar (V_h.subtypeL v_h) - B w (V_h.subtypeL v_h) := by rfl

lemma feResidual_sub (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U)
    (w₁ w₂ : U) :
    feResidual B ℓbar V_h w₁ - feResidual B ℓbar V_h w₂ = (B (w₂ - w₁)).comp V_h.subtypeL := by
  ext v_h
  simp only [sub_apply, feResidual_apply, ContinuousLinearMap.comp_apply, map_sub]
  ring

/-- `feResidual B ℓbar V_h : U → StrongDual ℝ V_h` is continuous. -/
theorem continuous_feResidual (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (V_h : Submodule ℝ U) :
    Continuous (feResidual B ℓbar V_h) := by
  have h : feResidual B ℓbar V_h = fun w ↦ (ℓbar - B w).comp V_h.subtypeL := by
    ext w v_h; rfl
  rw [h]
  fun_prop

/-- Discrete Riesz projection `r_h(w) = B_h⁻¹ R_h(w) ∈ V_h` characterized by
`(r_h(w), v_h)_U = ℓbar(v_h) - B(w, v_h)` for all `v_h ∈ V_h`. -/
def rieszResidual (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U)
    [CompleteSpace V_h] (w : U) : U :=
  V_h.subtypeL ((InnerProductSpace.toDual ℝ V_h).symm (feResidual B ℓbar V_h w))

lemma rieszResidual_def (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U)
    [CompleteSpace V_h] (w : U) :
    rieszResidual B ℓbar V_h w =
      V_h.subtypeL ((InnerProductSpace.toDual ℝ V_h).symm (feResidual B ℓbar V_h w)) := by rfl

@[simp]
lemma rieszResidual_mem (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U)
    [CompleteSpace V_h] (w : U) :
    rieszResidual B ℓbar V_h w ∈ V_h :=
  Subtype.prop _

/-- Defining Riesz identity `(r_h(w), v_h)_U = ℓbar(v_h) - B(w, v_h)` for all `v_h ∈ V_h`. -/
@[simp]
theorem inner_rieszResidual (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] (w : U) {v_h : U} (hv_h : v_h ∈ V_h) :
    ⟪rieszResidual B ℓbar V_h w, v_h⟫_ℝ = ℓbar v_h - B w v_h := by
  change ⟪(InnerProductSpace.toDual ℝ V_h).symm (feResidual B ℓbar V_h w),
    (⟨v_h, hv_h⟩ : V_h)⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- Uniqueness characterization of `rieszResidual` inside `V_h`. -/
theorem eq_rieszResidual_of_inner (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] {w r : U} (hr : r ∈ V_h)
    (hinner : ∀ v_h ∈ V_h, ⟪r, v_h⟫_ℝ = ℓbar v_h - B w v_h) :
    r = rieszResidual B ℓbar V_h w := by
  have hdiff : r - rieszResidual B ℓbar V_h w ∈ V_h :=
    V_h.sub_mem hr (rieszResidual_mem B ℓbar V_h w)
  have horth : ⟪r - rieszResidual B ℓbar V_h w, r - rieszResidual B ℓbar V_h w⟫_ℝ = 0 := by
    rw [inner_sub_left, hinner _ hdiff, inner_rieszResidual B ℓbar V_h w hdiff, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp horth)

/-- The primal `U`-norm of the discrete Riesz residual equals the dual norm `‖R_h(w)‖_{V_h'}`. -/
@[simp]
theorem norm_rieszResidual_eq_norm_feResidual (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] (w : U) :
    ‖rieszResidual B ℓbar V_h w‖ = ‖feResidual B ℓbar V_h w‖ := by
  rw [rieszResidual_def, Submodule.coe_subtypeL, Submodule.coe_subtype, Submodule.norm_coe,
    LinearIsometryEquiv.norm_map]

/-- `rieszResidual B ℓbar V_h : U → U` is continuous. -/
theorem continuous_rieszResidual (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] :
    Continuous (rieszResidual B ℓbar V_h) := by
  have h : rieszResidual B ℓbar V_h =
      fun w ↦ V_h.subtypeL ((InnerProductSpace.toDual ℝ V_h).symm (feResidual B ℓbar V_h w)) := by
    ext w : 1; rfl
  rw [h]
  exact V_h.subtypeL.continuous.comp
    ((InnerProductSpace.toDual ℝ V_h).symm.continuous.comp (continuous_feResidual B ℓbar V_h))

/-- Difference identity `(r_h(w₁) - r_h(w₂), v_h)_U = -B(w₁ - w₂, v_h)` for `v_h ∈ V_h`. -/
theorem inner_rieszResidual_sub (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] (w₁ w₂ : U) {v_h : U} (hv_h : v_h ∈ V_h) :
    ⟪rieszResidual B ℓbar V_h w₁ - rieszResidual B ℓbar V_h w₂, v_h⟫_ℝ =
      -B (w₁ - w₂) v_h := by
  rw [inner_sub_left, inner_rieszResidual B ℓbar V_h w₁ hv_h,
    inner_rieszResidual B ℓbar V_h w₂ hv_h, map_sub, sub_apply]
  ring

/-- On `U_h`, the discrete Riesz residual vanishes if and only if `u_h` solves the Petrov–Galerkin
problem. -/
theorem rieszResidual_eq_zero_iff {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {U_h V_h : Submodule ℝ U} [CompleteSpace V_h] {u_h : U} (hu_h : u_h ∈ U_h) :
    rieszResidual B ℓbar V_h u_h = 0 ↔ IsPetrovGalerkinSol B ℓbar U_h V_h u_h := by
  rw [← norm_eq_zero, norm_rieszResidual_eq_norm_feResidual, norm_eq_zero,
    ContinuousLinearMap.ext_iff, isPetrovGalerkinSol_iff]
  constructor
  · intro h
    refine ⟨hu_h, fun v_h hv_h ↦ ?_⟩
    have hv := h ⟨v_h, hv_h⟩
    simp only [feResidual_apply, Submodule.coe_subtypeL, Submodule.coe_subtype, zero_apply] at hv
    linarith
  · rintro ⟨_, hgal⟩ ⟨v_h, hv_h⟩
    simp only [feResidual_apply, Submodule.coe_subtypeL, Submodule.coe_subtype, zero_apply]
    linarith [hgal v_h hv_h]

/-- Linear isomorphism between the discrete residual space `V_h'` and coordinate residual vectors
`ι → ℝ` relative to a finite basis `φ` of `V_h`. -/
def residualBasisEquiv {ι : Type*} [Fintype ι] {V_h : Submodule ℝ U}
    (φ : Module.Basis ι ℝ V_h) : StrongDual ℝ V_h ≃ₗ[ℝ] (ι → ℝ) :=
  let _ : FiniteDimensional ℝ V_h := Module.Finite.of_basis φ
  { toFun := fun R i ↦ R (φ i)
    map_add' := fun _ _ ↦ by ext i; rfl
    map_smul' := fun _ _ ↦ by ext i; rfl
    invFun := fun r ↦ (φ.constr ℝ r).toContinuousLinearMap
    left_inv := fun R ↦ by
      ext v
      have hsum : R v = ∑ i : ι, (φ.repr v i) * R (φ i) := by
        conv_lhs => rw [← φ.sum_repr v]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul]
      simp [hsum]
    right_inv := fun r ↦ by
      classical
      ext i
      simp }

@[simp]
lemma residualBasisEquiv_apply {ι : Type*} [Fintype ι] {V_h : Submodule ℝ U}
    (φ : Module.Basis ι ℝ V_h) (R : StrongDual ℝ V_h) (i : ι) :
    residualBasisEquiv φ R i = R (φ i) := by rfl

@[simp]
lemma residualBasisEquiv_symm_apply {ι : Type*} [Fintype ι] {V_h : Submodule ℝ U}
    (φ : Module.Basis ι ℝ V_h) (r : ι → ℝ) (v : V_h) :
    (residualBasisEquiv φ).symm r v = ∑ i : ι, φ.repr v i * r i := by
  let _ : FiniteDimensional ℝ V_h := Module.Finite.of_basis φ
  change (φ.constr ℝ r).toContinuousLinearMap v = _
  simp [Module.Basis.constr_apply_fintype]

/-- Replacing the exact Riesz projector `B_h⁻¹` by any spectrally equivalent Riesz preconditioner
`M_h : V_h' →L[ℝ] V_h` produces a dual loss uniformly equivalent to `‖r_h(w)‖_U`. -/
theorem rieszPreconditionedLoss_bounds (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] {M_h : StrongDual ℝ V_h →L[ℝ] V_h} {c₁ c₂ : ℝ}
    (hM : M_h.IsRieszPreconditioner c₁ c₂) (w : U) :
    Real.sqrt c₁ * ‖rieszResidual B ℓbar V_h w‖ ≤
        M_h.rieszDualNorm (feResidual B ℓbar V_h w) ∧
      M_h.rieszDualNorm (feResidual B ℓbar V_h w) ≤
        Real.sqrt c₂ * ‖rieszResidual B ℓbar V_h w‖ := by
  rw [norm_rieszResidual_eq_norm_feResidual]
  exact ⟨hM.mul_norm_le_rieszDualNorm _, hM.rieszDualNorm_le_mul_norm _⟩

end DiscreteResidual

end Papers.arxiv_2403_14054
