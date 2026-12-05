module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Kwang Hak Kim, Mamadou Diagne, and Miroslav Krstić,
"Robust Control Barrier Function Design for High Relative Degree Systems:
Application to Unknown Moving Obstacle Collision Avoidance", arXiv:2412.03678
(2024-12-04), https://arxiv.org/abs/2412.03678. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Data.EReal.Operations

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Control Barrier, Robust CBF, and Smooth RCBF Definitions

Core mathematical definitions, APIs, smoothness lemmas, bridge implications, and
`EuclideanSpace ℝ (Fin 2)` active and negative witnesses for Section 2 (`\label{prelim}`) and
the smooth disturbance regularization in Sections 4–5 of Kwang Hak Kim, Mamadou Diagne, and
Miroslav Krstić, *Robust Control Barrier Function Design for High Relative Degree Systems:
Application to Unknown Moving Obstacle Collision Avoidance* (`arXiv:2412.03678`).

## Main declarations

* **Lie derivatives & control-affine vector fields**: `ODE.lieDeriv`, `ODE.lieDerivMap`,
  `ODE.lieDerivDual`, `ODE.controlAffineRHS`, `ODE.disturbedControlAffineRHS`,
  `ODE.controlAffineRHS_eq_controlAffineField`, `ContDiff.lieDeriv`, `ContDiff.lieDerivMap`,
  `ContDiff.lieDerivDual`.
* **Safe sets, barrier candidates, and gradient condition**: `ODE.safeSet`,
  `ODE.safeSet_eq_barrierSafeSet`, `ODE.IsBarrierCandidate`,
  `ODE.isBarrierCandidate_iff_exists`, `ODE.HasNonzeroSafeGradient`.
* **Extended class $\mathcal{K}_\infty$**: `ODE.IsExtendedClassKInf`,
  `ODE.IsExtendedClassKInf.toIsClassKInf`, `ODE.isExtendedClassKInf_id`,
  `ODE.isExtendedClassKInf_mul_left`, `ODE.IsExtendedClassKInf.comp`,
  `ODE.IsExtendedClassKInf.neg_conj`.
* **CBF, RCBF, smooth regularization, and sRCBF**: `ODE.IsControlBarrier`,
  `ODE.isControlBarrier_iff_exists`, `ODE.IsRobustControlBarrier`,
  `ODE.isRobustControlBarrier_iff_exists`, `ODE.smoothRegNorm`,
  `ODE.norm_lieDerivMap_le_smoothRegNorm`, `ODE.norm_lieDerivMap_lt_smoothRegNorm`,
  `ContDiff.smoothRegNorm`, `ODE.IsSmoothRobustControlBarrier`,
  `ODE.isSmoothRobustControlBarrier_iff_exists`,
  `ODE.IsSmoothRobustControlBarrier.isRobustControlBarrier`,
  `ODE.IsRobustControlBarrier.isControlBarrier`,
  `ODE.IsSmoothRobustControlBarrier.isControlBarrier`,
  `ODE.IsRobustControlBarrier.exists_disturbed_le`,
  `ODE.isVectorControlBarrier_of_linear_cbf`.
* **Concrete `EuclideanSpace ℝ (Fin 2)` positive and negative witnesses**:
  `ODE.not_isExtendedClassKInf_div_one_add_abs`, `ODE.isClassKInf_max_zero_and_not_extended`,
  `ODE.isBarrierCandidate_norm_sq_sub_one`, `ODE.hasNonzeroSafeGradient_norm_sq_sub_one`,
  `ODE.exists_srcbf_rcbf_cbf_witness_fin_two`, `ODE.not_isBarrierCandidate_const`,
  `ODE.not_hasNonzeroSafeGradient_const_nonneg`, `ODE.exists_rcbf_threshold_witness_fin_two`.

## Source correspondence

- Specification file: `root.tex`, Section 2 (`\label{prelim}`),
  Assumption 1 (`\label{assume1}`), and Section 4 (`\label{extention}`).
- Control-affine and disturbed systems (eqs. `\eqref{affine}`, `\eqref{dist_affine}`):
  `ODE.controlAffineRHS`, `ODE.disturbedControlAffineRHS`.
- Definition 1 (`line 113`): `ODE.safeSet`, `ODE.IsBarrierCandidate`.
- Assumption 1 (`\label{assume1}`, `line 193`): `ODE.HasNonzeroSafeGradient`.
- Definition 2 (`lines 123–130`, `\eqref{cbf_cond}`): `ODE.lieDeriv`, `ODE.lieDerivMap`,
  `ODE.IsExtendedClassKInf`, `ODE.IsControlBarrier`.
- Definition 3 (`lines 138–141`, `\eqref{rcbf_cond}`): `ODE.IsRobustControlBarrier`.
- Smooth upper bound (eq. `145`) and $\delta_k$ (`line 253`): `ODE.smoothRegNorm`,
  `ODE.norm_lieDerivMap_le_smoothRegNorm`, `ContDiff.smoothRegNorm`.
- Definition 4 (`lines 149–154`, `\eqref{srcbf_cond}`): `ODE.IsSmoothRobustControlBarrier`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology ODE
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_03678

/-! ## 1. Lie Derivatives and Control-Affine Vector Fields -/

section LieDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scalar Lie derivative `L_f h(x) = D h(x) (f x)` of `h : E → ℝ` along `f : E → E`. -/
def lieDeriv (f : E → E) (h : E → ℝ) (x : E) : ℝ := fderiv ℝ h x (f x)
theorem lieDeriv_def (f : E → E) (h : E → ℝ) (x : E) :
    lieDeriv f h x = fderiv ℝ h x (f x) := rfl
@[simp, grind =] theorem lieDeriv_apply (f : E → E) (h : E → ℝ) (x : E) :
    lieDeriv f h x = fderiv ℝ h x (f x) := rfl

/-- The Lie derivative of a constant function vanishes. -/
theorem lieDeriv_const (f : E → E) (c : ℝ) (x : E) : lieDeriv f (fun _ ↦ c) x = 0 := by
  simp [lieDeriv_apply]

/-- Negation rule for `ODE.lieDeriv`. -/
theorem lieDeriv_neg (f : E → E) (h : E → ℝ) (x : E) :
    lieDeriv f (fun y ↦ -h y) x = -lieDeriv f h x := by
  simp [lieDeriv_apply, fderiv_fun_neg]

/-- Additivity of `ODE.lieDeriv` in the scalar function at a point of differentiability. -/
theorem lieDeriv_add {f : E → E} {h₁ h₂ : E → ℝ} {x : E}
    (hh₁ : DifferentiableAt ℝ h₁ x) (hh₂ : DifferentiableAt ℝ h₂ x) :
    lieDeriv f (fun y ↦ h₁ y + h₂ y) x = lieDeriv f h₁ x + lieDeriv f h₂ x := by
  simp [lieDeriv_apply, fderiv_fun_add hh₁ hh₂]

/-- Subtraction rule for `ODE.lieDeriv` in the scalar function at a point of differentiability. -/
theorem lieDeriv_sub {f : E → E} {h₁ h₂ : E → ℝ} {x : E}
    (hh₁ : DifferentiableAt ℝ h₁ x) (hh₂ : DifferentiableAt ℝ h₂ x) :
    lieDeriv f (fun y ↦ h₁ y - h₂ y) x = lieDeriv f h₁ x - lieDeriv f h₂ x := by
  simp [lieDeriv_apply, fderiv_fun_sub hh₁ hh₂]

/-- Scalar multiplication rule for `ODE.lieDeriv` in the scalar function. -/
theorem lieDeriv_const_mul {f : E → E} {h : E → ℝ} {x : E} (c : ℝ)
    (hh : DifferentiableAt ℝ h x) :
    lieDeriv f (fun y ↦ c * h y) x = c * lieDeriv f h x := by
  simp [lieDeriv_apply, fderiv_const_mul hh]

/-- The Lie derivative along the zero vector field vanishes. -/
theorem lieDeriv_zero_field (h : E → ℝ) (x : E) : lieDeriv (fun _ ↦ 0) h x = 0 := by
  simp [lieDeriv_apply]

/-- Additivity of `ODE.lieDeriv` in the vector field argument. -/
theorem lieDeriv_add_field (f₁ f₂ : E → E) (h : E → ℝ) (x : E) :
    lieDeriv (fun y ↦ f₁ y + f₂ y) h x = lieDeriv f₁ h x + lieDeriv f₂ h x := by
  simp [lieDeriv_apply]

/-- Scalar homogeneity of `ODE.lieDeriv` in the vector field argument. -/
theorem lieDeriv_smul_field (c : ℝ) (f : E → E) (h : E → ℝ) (x : E) :
    lieDeriv (fun y ↦ c • f y) h x = c * lieDeriv f h x := by
  simp [lieDeriv_apply, smul_eq_mul]

/-- Chain rule for `ODE.lieDeriv` along a curve with right/within derivative `v (γ t)`. -/
theorem hasDerivWithinAt_comp_lieDeriv {v : E → E} {h : E → ℝ} {γ : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (v (γ t)) s t) (hh : DifferentiableAt ℝ h (γ t)) :
    HasDerivWithinAt (h ∘ γ) (lieDeriv v h (γ t)) s t :=
  hh.hasFDerivAt.comp_hasDerivWithinAt t hγ

/-- Chain rule for `ODE.lieDeriv` along a differentiable curve with derivative `v (γ t)`. -/
theorem hasDerivAt_comp_lieDeriv {v : E → E} {h : E → ℝ} {γ : ℝ → E} {t : ℝ}
    (hγ : HasDerivAt γ (v (γ t)) t) (hh : DifferentiableAt ℝ h (γ t)) :
    HasDerivAt (h ∘ γ) (lieDeriv v h (γ t)) t :=
  hh.hasFDerivAt.comp_hasDerivAt t hγ

/-- Continuous linear functional Lie derivative `L_g h(x) = D h(x) ∘ g x` for an operator-valued
field `g : E → K →L[ℝ] E`. -/
def lieDerivMap {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (g : E → K →L[ℝ] E) (h : E → ℝ) (x : E) : K →L[ℝ] ℝ := (fderiv ℝ h x).comp (g x)
theorem lieDerivMap_def {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (g : E → K →L[ℝ] E) (h : E → ℝ) (x : E) :
    lieDerivMap g h x = (fderiv ℝ h x).comp (g x) := rfl
@[simp, grind =] theorem lieDerivMap_apply {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (g : E → K →L[ℝ] E) (h : E → ℝ) (x : E) (v : K) :
    lieDerivMap g h x v = fderiv ℝ h x (g x v) := rfl

/-- Evaluating `ODE.lieDerivMap g h x` at `v` coincides with the directional Lie derivative
`ODE.lieDeriv (fun y ↦ g y v) h x`. -/
theorem lieDerivMap_eq_lieDeriv {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (g : E → K →L[ℝ] E) (h : E → ℝ) (x : E) (v : K) :
    lieDerivMap g h x v = lieDeriv (fun y ↦ g y v) h x := rfl

/-- `ODE.lieDerivMap` vanishes on constant scalar functions. -/
theorem lieDerivMap_const {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (g : E → K →L[ℝ] E) (c : ℝ) (x : E) : lieDerivMap g (fun _ ↦ c) x = 0 := by
  ext v; simp

/-- Negation rule for `ODE.lieDerivMap`. -/
theorem lieDerivMap_neg {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (g : E → K →L[ℝ] E) (h : E → ℝ) (x : E) :
    lieDerivMap g (fun y ↦ -h y) x = -lieDerivMap g h x := by
  ext v; simp [fderiv_fun_neg]

/-- Additivity of `ODE.lieDerivMap` at a point of differentiability. -/
theorem lieDerivMap_add {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {g : E → K →L[ℝ] E} {h₁ h₂ : E → ℝ} {x : E}
    (hh₁ : DifferentiableAt ℝ h₁ x) (hh₂ : DifferentiableAt ℝ h₂ x) :
    lieDerivMap g (fun y ↦ h₁ y + h₂ y) x = lieDerivMap g h₁ x + lieDerivMap g h₂ x := by
  ext v; simp [fderiv_fun_add hh₁ hh₂]

/-- Subtraction rule for `ODE.lieDerivMap` at a point of differentiability. -/
theorem lieDerivMap_sub {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {g : E → K →L[ℝ] E} {h₁ h₂ : E → ℝ} {x : E}
    (hh₁ : DifferentiableAt ℝ h₁ x) (hh₂ : DifferentiableAt ℝ h₂ x) :
    lieDerivMap g (fun y ↦ h₁ y - h₂ y) x = lieDerivMap g h₁ x - lieDerivMap g h₂ x := by
  ext v; simp [fderiv_fun_sub hh₁ hh₂]

/-- Scalar multiplication rule for `ODE.lieDerivMap`. -/
theorem lieDerivMap_const_mul {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {g : E → K →L[ℝ] E} {h : E → ℝ} {x : E} (c : ℝ) (hh : DifferentiableAt ℝ h x) :
    lieDerivMap g (fun y ↦ c * h y) x = c • lieDerivMap g h x := by
  ext v; simp [fderiv_const_mul hh]

/-- Operator-norm bound `|L_p h(x) d| ≤ ‖L_p h(x)‖ * ‖d‖`. -/
theorem abs_lieDerivMap_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p : E → W →L[ℝ] E) (h : E → ℝ) (x : E) (d : W) :
    |lieDerivMap p h x d| ≤ ‖lieDerivMap p h x‖ * ‖d‖ := by
  simpa only [Real.norm_eq_abs] using (lieDerivMap p h x).le_opNorm d

/-- Worst-case lower bound `-‖L_p h(x)‖ * M ≤ L_p h(x) d` whenever `‖d‖ ≤ M`. -/
theorem neg_norm_lieDerivMap_mul_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {p : E → W →L[ℝ] E} {h : E → ℝ} {M : ℝ} {d : W} (hd : ‖d‖ ≤ M) (x : E) :
    -(‖lieDerivMap p h x‖ * M) ≤ lieDerivMap p h x d := by
  have h1 : |lieDerivMap p h x d| ≤ ‖lieDerivMap p h x‖ * M :=
    (abs_lieDerivMap_le p h x d).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  exact neg_le_of_abs_le h1

/-- Worst-case upper bound `L_p h(x) d ≤ ‖L_p h(x)‖ * M` whenever `‖d‖ ≤ M`. -/
theorem lieDerivMap_le_norm_mul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {p : E → W →L[ℝ] E} {h : E → ℝ} {M : ℝ} {d : W} (hd : ‖d‖ ≤ M) (x : E) :
    lieDerivMap p h x d ≤ ‖lieDerivMap p h x‖ * M :=
  (le_abs_self _).trans
    ((abs_lieDerivMap_le p h x d).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))

/-- Fréchet–Riesz dual vector `(L_g h(x))^\top` in a real Hilbert space `U`. -/
def lieDerivDual {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (g : E → U →L[ℝ] E) (h : E → ℝ) (x : E) : U :=
  (InnerProductSpace.toDual ℝ U).symm (lieDerivMap g h x)
theorem lieDerivDual_def {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] (g : E → U →L[ℝ] E) (h : E → ℝ) (x : E) :
    lieDerivDual g h x = (InnerProductSpace.toDual ℝ U).symm (lieDerivMap g h x) := rfl
@[simp] theorem inner_lieDerivDual {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] (g : E → U →L[ℝ] E) (h : E → ℝ) (x : E) (u : U) :
    ⟪lieDerivDual g h x, u⟫ = lieDerivMap g h x u :=
  InnerProductSpace.toDual_symm_apply

/-- Isometry between `ODE.lieDerivDual` and operator norm of `ODE.lieDerivMap`. -/
theorem norm_lieDerivDual {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] (g : E → U →L[ℝ] E) (h : E → ℝ) (x : E) :
    ‖lieDerivDual g h x‖ = ‖lieDerivMap g h x‖ :=
  (InnerProductSpace.toDual ℝ U).symm.norm_map (lieDerivMap g h x)

/-- Vanishing of `ODE.lieDerivDual` is equivalent to vanishing of `ODE.lieDerivMap`. -/
theorem lieDerivDual_eq_zero_iff {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] (g : E → U →L[ℝ] E) (h : E → ℝ) (x : E) :
    lieDerivDual g h x = 0 ↔ lieDerivMap g h x = 0 :=
  (InnerProductSpace.toDual ℝ U).symm.map_eq_zero_iff

/-- Evaluating `ODE.lieDerivMap g h x` on its Riesz dual yields `‖ODE.lieDerivMap g h x‖ ^ 2`. -/
theorem lieDerivMap_apply_lieDerivDual {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] (g : E → U →L[ℝ] E) (h : E → ℝ) (x : E) :
    lieDerivMap g h x (lieDerivDual g h x) = ‖lieDerivMap g h x‖ ^ 2 := by
  rw [← inner_lieDerivDual, real_inner_self_eq_norm_sq, norm_lieDerivDual]

/-- Control-affine vector field `f x + g x u`. -/
def controlAffineRHS {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (u : U) (x : E) : E := f x + g x u
theorem controlAffineRHS_def {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (u : U) (x : E) :
    controlAffineRHS f g u x = f x + g x u := rfl
@[simp, grind =] theorem controlAffineRHS_apply {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (u : U) (x : E) :
    controlAffineRHS f g u x = f x + g x u := rfl

/-- Lie derivative along a control-affine vector field splits as `L_f h(x) + L_g h(x) u`. -/
theorem lieDeriv_controlAffineRHS {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) (u : U) (x : E) :
    lieDeriv (controlAffineRHS f g u) h x = lieDeriv f h x + lieDerivMap g h x u := by
  simp [lieDeriv_apply, lieDerivMap_apply]

/-- Bridge between `ODE.controlAffineRHS` on `EuclideanSpace ℝ (Fin m₁)` and
`ODE.controlAffineField` via the canonical basis `EuclideanSpace.single ℓ 1`. -/
theorem controlAffineRHS_eq_controlAffineField {m₁ : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m₁) →L[ℝ] E) (u : EuclideanSpace ℝ (Fin m₁)) (x : E) :
    controlAffineRHS f g u x =
      controlAffineField f (fun ℓ y ↦ g y (EuclideanSpace.single ℓ (1 : ℝ)))
        (fun ℓ ↦ u ℓ) x := by
  have hu : u = ∑ ℓ : Fin m₁, u ℓ • EuclideanSpace.single ℓ (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  rw [controlAffineRHS_apply, controlAffineField_apply]
  conv_lhs => rw [hu, map_sum]
  simp [map_smul]

/-- Disturbed control-affine vector field `f x + g x u + p x d`. -/
def disturbedControlAffineRHS {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E) (u : U) (d : W) (x : E) : E :=
  f x + g x u + p x d
theorem disturbedControlAffineRHS_def {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E) (u : U) (d : W) (x : E) :
    disturbedControlAffineRHS f g p u d x = f x + g x u + p x d := rfl
@[simp, grind =] theorem disturbedControlAffineRHS_apply {U W : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E) (u : U) (d : W) (x : E) :
    disturbedControlAffineRHS f g p u d x = f x + g x u + p x d := rfl
theorem disturbedControlAffineRHS_zero_dist {U W : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E) (u : U) (x : E) :
    disturbedControlAffineRHS f g p u 0 x = controlAffineRHS f g u x := by
  simp [disturbedControlAffineRHS_apply, controlAffineRHS_apply]

/-- Lie derivative along a disturbed control-affine vector field splits as
`L_f h(x) + L_g h(x) u + L_p h(x) d`. -/
theorem lieDeriv_disturbedControlAffineRHS {U W : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (h : E → ℝ) (u : U) (d : W) (x : E) :
    lieDeriv (disturbedControlAffineRHS f g p u d) h x =
      lieDeriv f h x + lieDerivMap g h x u + lieDerivMap p h x d := by
  simp [lieDeriv_apply, lieDerivMap_apply, add_assoc]

private noncomputable def dualSymmCLM (U : Type*) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] : (U →L[ℝ] ℝ) →L[ℝ] U where
  toFun := (InnerProductSpace.toDual ℝ U).symm
  map_add' x y := map_add _ x y
  map_smul' r x := by
    change (InnerProductSpace.toDual ℝ U).symm (r • x) = r • (InnerProductSpace.toDual ℝ U).symm x
    simp
  cont := (InnerProductSpace.toDual ℝ U).symm.continuous

/-- Smoothness preservation for `lieDeriv`: if `h` is `C^{m+1}` and `f` is `C^m`, then
`lieDeriv f h` is `C^m`. -/
theorem ContDiff.lieDeriv {f : E → E} {h : E → ℝ} {m : ℕ}
    (hh : ContDiff ℝ (m + 1) h) (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (lieDeriv f h) := by
  have hfd : ContDiff ℝ m (fderiv ℝ h) := hh.fderiv_right (le_refl _)
  exact hfd.clm_apply hf

/-- Smoothness preservation for `lieDerivMap`: if `h` is `C^{m+1}` and `g` is `C^m`, then
`lieDerivMap g h` is `C^m`. -/
theorem ContDiff.lieDerivMap {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {g : E → K →L[ℝ] E} {h : E → ℝ} {m : ℕ}
    (hh : ContDiff ℝ (m + 1) h) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (lieDerivMap g h) := by
  have hfd : ContDiff ℝ m (fderiv ℝ h) := hh.fderiv_right (le_refl _)
  exact hfd.clm_comp hg

/-- Smoothness preservation for `lieDerivDual`: if `h` is `C^{m+1}` and `g` is `C^m` on a
real Hilbert space `U`, then `lieDerivDual g h` is `C^m`. -/
theorem ContDiff.lieDerivDual {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U]
    {g : E → U →L[ℝ] E} {h : E → ℝ} {m : ℕ}
    (hh : ContDiff ℝ (m + 1) h) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (lieDerivDual g h) :=
  (dualSymmCLM U).contDiff.comp (ContDiff.lieDerivMap hh hg)

end LieDerivatives

/-! ## 2. Safe Sets, Barrier Candidates, Gradients, and Extended Class $\mathcal{K}_\infty$ -/

section BarrierCandidate

/-- Safe set `{x | 0 ≤ h x}` associated with a barrier function `h : E → ℝ`. -/
def safeSet {E : Type*} (h : E → ℝ) : Set E := {x | 0 ≤ h x}
theorem safeSet_def {E : Type*} (h : E → ℝ) : safeSet h = {x | 0 ≤ h x} := rfl
@[simp, grind =] theorem mem_safeSet_iff {E : Type*} {h : E → ℝ} {x : E} :
    x ∈ safeSet h ↔ 0 ≤ h x := Iff.rfl

/-- `ODE.safeSet h` is closed whenever `h` is continuous. -/
theorem isClosed_safeSet {E : Type*} [TopologicalSpace E] {h : E → ℝ} (hh : Continuous h) :
    IsClosed (safeSet h) :=
  isClosed_Ici.preimage hh

/-- Exact bridge between `ODE.safeSet` and `ODE.barrierSafeSet`. -/
theorem safeSet_eq_barrierSafeSet {E : Type*} (h : E → ℝ) :
    safeSet h = barrierSafeSet (fun _ : Unit ↦ fun x ↦ -h x) (fun j : Empty ↦ j.elim) := by
  ext x; simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Barrier Function (BF) candidate** predicate: `h` is differentiable on `E` and takes both
strictly negative and strictly positive values, guarded by `EReal` extrema. -/
def IsBarrierCandidate (h : E → ℝ) : Prop :=
  Differentiable ℝ h ∧ (⨅ x, (h x : EReal)) < 0 ∧ 0 < (⨆ x, (h x : EReal))
theorem isBarrierCandidate_def (h : E → ℝ) :
    IsBarrierCandidate h =
      (Differentiable ℝ h ∧ (⨅ x, (h x : EReal)) < 0 ∧ 0 < (⨆ x, (h x : EReal))) := rfl
@[simp, grind =] theorem isBarrierCandidate_iff {h : E → ℝ} :
    IsBarrierCandidate h ↔
      Differentiable ℝ h ∧ (⨅ x, (h x : EReal)) < 0 ∧ 0 < (⨆ x, (h x : EReal)) := Iff.rfl

/-- Existential characterization of `ODE.IsBarrierCandidate` avoiding `EReal` infima/suprema. -/
theorem isBarrierCandidate_iff_exists {h : E → ℝ} :
    IsBarrierCandidate h ↔ Differentiable ℝ h ∧ (∃ x, h x < 0) ∧ (∃ x, 0 < h x) := by
  rw [isBarrierCandidate_iff, iInf_lt_iff, lt_iSup_iff]
  simp only [← EReal.coe_zero, EReal.coe_lt_coe_iff]

namespace IsBarrierCandidate

variable {h : E → ℝ}

theorem differentiable (hc : IsBarrierCandidate h) : Differentiable ℝ h := hc.1
theorem exists_neg (hc : IsBarrierCandidate h) : ∃ x, h x < 0 :=
  (isBarrierCandidate_iff_exists.mp hc).2.1
theorem exists_pos (hc : IsBarrierCandidate h) : ∃ x, 0 < h x :=
  (isBarrierCandidate_iff_exists.mp hc).2.2

/-- Every barrier function candidate has a nonempty safe set. -/
theorem nonempty_safeSet (hc : IsBarrierCandidate h) : (safeSet h).Nonempty := by
  obtain ⟨x, hx⟩ := hc.exists_pos
  exact ⟨x, hx.le⟩

end IsBarrierCandidate

/-- Non-degenerate safe-set gradient condition: `fderiv ℝ h x ≠ 0` at every `x ∈ safeSet h`. -/
def HasNonzeroSafeGradient (h : E → ℝ) : Prop := ∀ x ∈ safeSet h, fderiv ℝ h x ≠ 0
theorem hasNonzeroSafeGradient_def (h : E → ℝ) :
    HasNonzeroSafeGradient h = (∀ x ∈ safeSet h, fderiv ℝ h x ≠ 0) := rfl
@[simp, grind =] theorem hasNonzeroSafeGradient_iff {h : E → ℝ} :
    HasNonzeroSafeGradient h ↔ ∀ x ∈ safeSet h, fderiv ℝ h x ≠ 0 := Iff.rfl

theorem HasNonzeroSafeGradient.fderiv_ne_zero {h : E → ℝ} (hg : HasNonzeroSafeGradient h)
    {x : E} (hx : x ∈ safeSet h) : fderiv ℝ h x ≠ 0 :=
  hg x hx

end BarrierCandidate

section ExtendedClassKInf

/-- Extended class $\mathcal{K}_\infty$: continuous on `ℝ`, vanishing at `0`, strictly increasing on
`ℝ`, diverging to `+∞` at `+∞`, and diverging to `-∞` at `-∞`. -/
def IsExtendedClassKInf (α : ℝ → ℝ) : Prop :=
  Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧ Tendsto α atTop atTop ∧ Tendsto α atBot atBot
theorem isExtendedClassKInf_def (α : ℝ → ℝ) :
    IsExtendedClassKInf α =
      (Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧ Tendsto α atTop atTop ∧ Tendsto α atBot atBot) :=
  rfl
@[simp, grind =] theorem isExtendedClassKInf_iff {α : ℝ → ℝ} :
    IsExtendedClassKInf α ↔
      Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧ Tendsto α atTop atTop ∧ Tendsto α atBot atBot :=
  Iff.rfl

namespace IsExtendedClassKInf

variable {α α₁ α₂ : ℝ → ℝ}

theorem continuous (h : IsExtendedClassKInf α) : Continuous α := h.1
theorem map_zero (h : IsExtendedClassKInf α) : α 0 = 0 := h.2.1
theorem strictMono (h : IsExtendedClassKInf α) : StrictMono α := h.2.2.1
theorem monotone (h : IsExtendedClassKInf α) : Monotone α := h.strictMono.monotone
theorem tendsto_atTop (h : IsExtendedClassKInf α) : Tendsto α atTop atTop := h.2.2.2.1
theorem tendsto_atBot (h : IsExtendedClassKInf α) : Tendsto α atBot atBot := h.2.2.2.2

theorem nonneg_iff (h : IsExtendedClassKInf α) {r : ℝ} : 0 ≤ α r ↔ 0 ≤ r := by
  simpa only [h.map_zero] using h.strictMono.le_iff_le (a := 0) (b := r)

theorem pos_iff (h : IsExtendedClassKInf α) {r : ℝ} : 0 < α r ↔ 0 < r := by
  simpa only [h.map_zero] using h.strictMono.lt_iff_lt (a := 0) (b := r)

theorem neg_iff (h : IsExtendedClassKInf α) {r : ℝ} : α r < 0 ↔ r < 0 := by
  simpa only [h.map_zero] using h.strictMono.lt_iff_lt (a := r) (b := 0)

theorem nonpos_iff (h : IsExtendedClassKInf α) {r : ℝ} : α r ≤ 0 ↔ r ≤ 0 := by
  simpa only [h.map_zero] using h.strictMono.le_iff_le (a := r) (b := 0)

/-- Restriction of an extended class $\mathcal{K}_\infty$ function to `[0, ∞)` yields an
`ODE.IsClassKInf` function. -/
theorem toIsClassKInf (h : IsExtendedClassKInf α) : IsClassKInf α :=
  ⟨⟨h.continuous.continuousOn, h.map_zero, h.strictMono.strictMonoOn _⟩, h.tendsto_atTop⟩

/-- Extended class $\mathcal{K}_\infty$ is closed under composition. -/
theorem comp (h₁ : IsExtendedClassKInf α₁) (h₂ : IsExtendedClassKInf α₂) :
    IsExtendedClassKInf (α₁ ∘ α₂) :=
  ⟨h₁.continuous.comp h₂.continuous, by simp [h₂.map_zero, h₁.map_zero],
    h₁.strictMono.comp h₂.strictMono, h₁.tendsto_atTop.comp h₂.tendsto_atTop,
    h₁.tendsto_atBot.comp h₂.tendsto_atBot⟩

/-- Extended class $\mathcal{K}_\infty$ is closed under positive scalar multiplication. -/
theorem const_mul (h : IsExtendedClassKInf α) {c : ℝ} (hc : 0 < c) :
    IsExtendedClassKInf (fun r ↦ c * α r) :=
  ⟨continuous_const.mul h.continuous, by simp [h.map_zero],
    fun _ _ hab ↦ mul_lt_mul_of_pos_left (h.strictMono hab) hc,
    Tendsto.const_mul_atTop hc h.tendsto_atTop,
    Tendsto.const_mul_atBot hc h.tendsto_atBot⟩

/-- Extended class $\mathcal{K}_\infty$ is closed under pointwise addition. -/
theorem add (h₁ : IsExtendedClassKInf α₁) (h₂ : IsExtendedClassKInf α₂) :
    IsExtendedClassKInf (fun r ↦ α₁ r + α₂ r) :=
  ⟨h₁.continuous.add h₂.continuous, by simp [h₁.map_zero, h₂.map_zero],
    h₁.strictMono.add h₂.strictMono,
    Filter.tendsto_atTop.mpr fun b ↦ by
      filter_upwards [h₁.tendsto_atTop.eventually_ge_atTop b,
        h₂.tendsto_atTop.eventually_ge_atTop 0] with r hr₁ hr₂
      linarith,
    Filter.tendsto_atBot.mpr fun b ↦ by
      filter_upwards [h₁.tendsto_atBot.eventually_le_atBot b,
        h₂.tendsto_atBot.eventually_le_atBot 0] with r hr₁ hr₂
      linarith⟩

/-- Reflection conjugation `r ↦ -α (-r)` preserves extended class $\mathcal{K}_\infty$. -/
theorem neg_conj (h : IsExtendedClassKInf α) :
    IsExtendedClassKInf (fun r ↦ -α (-r)) :=
  ⟨(h.continuous.comp continuous_neg).neg, by simp [h.map_zero],
    fun _ _ hab ↦ neg_lt_neg (h.strictMono (neg_lt_neg hab)),
    tendsto_neg_atBot_atTop.comp (h.tendsto_atBot.comp tendsto_neg_atTop_atBot),
    tendsto_neg_atTop_atBot.comp (h.tendsto_atTop.comp tendsto_neg_atBot_atTop)⟩

end IsExtendedClassKInf

/-- The identity belongs to extended class $\mathcal{K}_\infty$. -/
theorem isExtendedClassKInf_id : IsExtendedClassKInf (id : ℝ → ℝ) :=
  ⟨continuous_id, rfl, strictMono_id, tendsto_id, tendsto_id⟩

/-- Positive linear gains `r ↦ c * r` (`0 < c`) belong to extended class $\mathcal{K}_\infty$. -/
theorem isExtendedClassKInf_mul_left {c : ℝ} (hc : 0 < c) :
    IsExtendedClassKInf (fun r ↦ c * r) :=
  isExtendedClassKInf_id.const_mul hc

end ExtendedClassKInf

/-! ## 3. CBF, RCBF, Smooth Norm Regularization, and sRCBF -/

section ControlBarriers

private lemma coe_le_iSup_add_linear_iff {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : U →L[ℝ] ℝ) (a b : ℝ) :
    (a : EReal) ≤ (⨆ u : U, ((b + L u : ℝ) : EReal)) ↔ ∃ u : U, a ≤ b + L u := by
  constructor
  · intro hsup
    by_cases hL : L = 0
    · refine ⟨0, ?_⟩
      have hconst : (⨆ u : U, ((b + L u : ℝ) : EReal)) = (b : EReal) := by
        simp [hL]
      rw [hconst, EReal.coe_le_coe_iff] at hsup
      simpa [hL] using hsup
    · obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hL
      refine ⟨((a - b) / L v) • v, ?_⟩
      simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  · rintro ⟨u, hu⟩
    exact (EReal.coe_le_coe_iff.mpr hu).trans (le_iSup (fun v : U ↦ ((b + L v : ℝ) : EReal)) u)

section CBF

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Control Barrier Function (CBF)**: `h` is `C^1` and there exists an extended class
$\mathcal{K}_\infty$ function `α` such that `sup_u (L_f h(x) + L_g h(x) u) ≥ -α (h x)`
everywhere on `E`. -/
def IsControlBarrier (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ ∃ α, IsExtendedClassKInf α ∧
    ∀ x, (-(α (h x)) : EReal) ≤ ⨆ u : U, ((lieDeriv f h x + lieDerivMap g h x u : ℝ) : EReal)
theorem isControlBarrier_def (f : E → E) (g : E → U →L[ℝ] E) (h : E → ℝ) :
    IsControlBarrier f g h = (ContDiff ℝ 1 h ∧ ∃ α, IsExtendedClassKInf α ∧
      ∀ x, (-(α (h x)) : EReal) ≤
        ⨆ u : U, ((lieDeriv f h x + lieDerivMap g h x u : ℝ) : EReal)) := rfl
@[simp, grind =] theorem isControlBarrier_iff {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ} :
    IsControlBarrier f g h ↔ ContDiff ℝ 1 h ∧ ∃ α, IsExtendedClassKInf α ∧
      ∀ x, (-(α (h x)) : EReal) ≤
        ⨆ u : U, ((lieDeriv f h x + lieDerivMap g h x u : ℝ) : EReal) := Iff.rfl

/-- Existential control-input characterization of `ODE.IsControlBarrier`. -/
theorem isControlBarrier_iff_exists {f : E → E} {g : E → U →L[ℝ] E} {h : E → ℝ} :
    IsControlBarrier f g h ↔ ContDiff ℝ 1 h ∧ ∃ α, IsExtendedClassKInf α ∧
      ∀ x, ∃ u : U, -α (h x) ≤ lieDeriv f h x + lieDerivMap g h x u := by
  refine and_congr_right fun _ ↦ exists_congr fun α ↦ and_congr_right fun _ ↦ ?_
  exact forall_congr' fun x ↦ coe_le_iSup_add_linear_iff (lieDerivMap g h x) (-α (h x))
    (lieDeriv f h x)

end CBF

section SmoothRegNorm

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Smooth disturbance-norm regularization `δ(x) = √(ε + ‖L_p h(x)‖²)`. -/
def smoothRegNorm (p : E → W →L[ℝ] E) (h : E → ℝ) (ε : ℝ) (x : E) : ℝ :=
  Real.sqrt (ε + ‖lieDerivMap p h x‖ ^ 2)
theorem smoothRegNorm_def (p : E → W →L[ℝ] E) (h : E → ℝ) (ε : ℝ) (x : E) :
    smoothRegNorm p h ε x = Real.sqrt (ε + ‖lieDerivMap p h x‖ ^ 2) := rfl
@[simp, grind =] theorem smoothRegNorm_apply (p : E → W →L[ℝ] E) (h : E → ℝ) (ε : ℝ) (x : E) :
    smoothRegNorm p h ε x = Real.sqrt (ε + ‖lieDerivMap p h x‖ ^ 2) := rfl

/-- `ODE.smoothRegNorm` is everywhere nonnegative. -/
theorem smoothRegNorm_nonneg (p : E → W →L[ℝ] E) (h : E → ℝ) (ε : ℝ) (x : E) :
    0 ≤ smoothRegNorm p h ε x :=
  Real.sqrt_nonneg _

/-- For `0 < ε`, `ODE.smoothRegNorm` is everywhere strictly positive. -/
theorem smoothRegNorm_pos {ε : ℝ} (hε : 0 < ε) (p : E → W →L[ℝ] E) (h : E → ℝ) (x : E) :
    0 < smoothRegNorm p h ε x :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (sq_nonneg _))

/-- Smooth upper bound `‖L_p h(x)‖ ≤ √(ε + ‖L_p h(x)‖²)` for `0 ≤ ε`. -/
theorem norm_lieDerivMap_le_smoothRegNorm (p : E → W →L[ℝ] E) (h : E → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (x : E) :
    ‖lieDerivMap p h x‖ ≤ smoothRegNorm p h ε x :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left hε)

/-- Strict smooth upper bound `‖L_p h(x)‖ < √(ε + ‖L_p h(x)‖²)` for `0 < ε`. -/
theorem norm_lieDerivMap_lt_smoothRegNorm (p : E → W →L[ℝ] E) (h : E → ℝ) {ε : ℝ}
    (hε : 0 < ε) (x : E) :
    ‖lieDerivMap p h x‖ < smoothRegNorm p h ε x := by
  calc
    ‖lieDerivMap p h x‖ = Real.sqrt (‖lieDerivMap p h x‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ < Real.sqrt (ε + ‖lieDerivMap p h x‖ ^ 2) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_left _ hε)

end SmoothRegNorm

section SmoothRegNormContDiff

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Smoothness of `smoothRegNorm`: on a real Hilbert disturbance space `W`, if `0 < ε`,
`h` is `C^{m+1}`, and `p` is `C^m`, then `smoothRegNorm p h ε` is `C^m`. -/
theorem ContDiff.smoothRegNorm {p : E → W →L[ℝ] E} {h : E → ℝ} {ε : ℝ} {m : ℕ}
    (hε : 0 < ε) (hh : ContDiff ℝ (m + 1) h) (hp : ContDiff ℝ m p) :
    ContDiff ℝ m (smoothRegNorm p h ε) := by
  have hdual : ContDiff ℝ m
      (fun x ↦ (InnerProductSpace.toDual ℝ W).symm (Papers.arxiv_2412_03678.lieDerivMap p h x)) :=
    (dualSymmCLM W).contDiff.comp (ContDiff.lieDerivMap hh hp)
  have hnorm_sq : ContDiff ℝ m (fun x ↦ ‖Papers.arxiv_2412_03678.lieDerivMap p h x‖ ^ 2) := by
    simpa only [(InnerProductSpace.toDual ℝ W).symm.norm_map] using hdual.norm_sq ℝ
  exact (contDiff_const.add hnorm_sq).sqrt fun x ↦
    (add_pos_of_pos_of_nonneg hε (sq_nonneg _)).ne'

end SmoothRegNormContDiff

section RCBF

variable {E U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Robust Control Barrier Function (RCBF)**: `h` is `C^1` and there exists an extended class
$\mathcal{K}_\infty$ function `α` such that
`sup_u (L_f h(x) + L_g h(x) u - ‖L_p h(x)‖ M) ≥ -α (h x)` everywhere on `E`. -/
def IsRobustControlBarrier (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (M : ℝ) (h : E → ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ ∃ α, IsExtendedClassKInf α ∧
    ∀ x, (-(α (h x)) : EReal) ≤
      ⨆ u : U, ((lieDeriv f h x + lieDerivMap g h x u - ‖lieDerivMap p h x‖ * M : ℝ) : EReal)
theorem isRobustControlBarrier_def (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (M : ℝ) (h : E → ℝ) :
    IsRobustControlBarrier f g p M h = (ContDiff ℝ 1 h ∧ ∃ α, IsExtendedClassKInf α ∧
      ∀ x, (-(α (h x)) : EReal) ≤
        ⨆ u : U,
          ((lieDeriv f h x + lieDerivMap g h x u - ‖lieDerivMap p h x‖ * M : ℝ) : EReal)) := rfl
@[simp, grind =] theorem isRobustControlBarrier_iff {f : E → E} {g : E → U →L[ℝ] E}
    {p : E → W →L[ℝ] E} {M : ℝ} {h : E → ℝ} :
    IsRobustControlBarrier f g p M h ↔ ContDiff ℝ 1 h ∧ ∃ α, IsExtendedClassKInf α ∧
      ∀ x, (-(α (h x)) : EReal) ≤
        ⨆ u : U,
          ((lieDeriv f h x + lieDerivMap g h x u - ‖lieDerivMap p h x‖ * M : ℝ) : EReal) :=
  Iff.rfl

/-- Existential control-input characterization of `ODE.IsRobustControlBarrier`. -/
theorem isRobustControlBarrier_iff_exists {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M : ℝ} {h : E → ℝ} :
    IsRobustControlBarrier f g p M h ↔ ContDiff ℝ 1 h ∧ ∃ α, IsExtendedClassKInf α ∧
      ∀ x, ∃ u : U, -α (h x) ≤ lieDeriv f h x + lieDerivMap g h x u - ‖lieDerivMap p h x‖ * M := by
  refine and_congr_right fun _ ↦ exists_congr fun α ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun x ↦ ?_
  simpa only [add_sub_right_comm, ← EReal.coe_neg] using
    coe_le_iSup_add_linear_iff (lieDerivMap g h x)
      (-α (h x)) (lieDeriv f h x - ‖lieDerivMap p h x‖ * M)

/-- **Smooth Robust Control Barrier Function (sRCBF)**: `0 < ε`, `h` is `C^1`, and there exists an
extended class $\mathcal{K}_\infty$ function `α` such that
`sup_u (L_f h(x) + L_g h(x) u - M * √(ε + ‖L_p h(x)‖²)) ≥ -α (h x)` everywhere on `E`. -/
def IsSmoothRobustControlBarrier (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (M ε : ℝ) (h : E → ℝ) : Prop :=
  0 < ε ∧ ContDiff ℝ 1 h ∧ ∃ α, IsExtendedClassKInf α ∧
    ∀ x, (-(α (h x)) : EReal) ≤
      ⨆ u : U, ((lieDeriv f h x + lieDerivMap g h x u - M * smoothRegNorm p h ε x : ℝ) : EReal)
theorem isSmoothRobustControlBarrier_def (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (M ε : ℝ) (h : E → ℝ) :
    IsSmoothRobustControlBarrier f g p M ε h =
      (0 < ε ∧ ContDiff ℝ 1 h ∧ ∃ α, IsExtendedClassKInf α ∧
        ∀ x, (-(α (h x)) : EReal) ≤
          ⨆ u : U,
            ((lieDeriv f h x + lieDerivMap g h x u - M * smoothRegNorm p h ε x : ℝ) : EReal)) :=
  rfl
@[simp, grind =] theorem isSmoothRobustControlBarrier_iff {f : E → E} {g : E → U →L[ℝ] E}
    {p : E → W →L[ℝ] E} {M ε : ℝ} {h : E → ℝ} :
    IsSmoothRobustControlBarrier f g p M ε h ↔
      0 < ε ∧ ContDiff ℝ 1 h ∧ ∃ α, IsExtendedClassKInf α ∧
        ∀ x, (-(α (h x)) : EReal) ≤
          ⨆ u : U,
            ((lieDeriv f h x + lieDerivMap g h x u - M * smoothRegNorm p h ε x : ℝ) : EReal) :=
  Iff.rfl

/-- Existential control-input characterization of `ODE.IsSmoothRobustControlBarrier`. -/
theorem isSmoothRobustControlBarrier_iff_exists {f : E → E} {g : E → U →L[ℝ] E}
    {p : E → W →L[ℝ] E} {M ε : ℝ} {h : E → ℝ} :
    IsSmoothRobustControlBarrier f g p M ε h ↔
      0 < ε ∧ ContDiff ℝ 1 h ∧ ∃ α, IsExtendedClassKInf α ∧
        ∀ x, ∃ u : U, -α (h x) ≤ lieDeriv f h x + lieDerivMap g h x u -
          M * smoothRegNorm p h ε x := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun α ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun x ↦ ?_
  simpa only [add_sub_right_comm, ← EReal.coe_neg] using
    coe_le_iSup_add_linear_iff (lieDerivMap g h x)
      (-α (h x)) (lieDeriv f h x - M * smoothRegNorm p h ε x)

/-- For `0 ≤ M`, every smooth Robust CBF is a Robust CBF. -/
theorem IsSmoothRobustControlBarrier.isRobustControlBarrier {f : E → E} {g : E → U →L[ℝ] E}
    {p : E → W →L[ℝ] E} {M ε : ℝ} {h : E → ℝ}
    (hs : IsSmoothRobustControlBarrier f g p M ε h) (hM : 0 ≤ M) :
    IsRobustControlBarrier f g p M h := by
  rw [isSmoothRobustControlBarrier_iff_exists] at hs
  rw [isRobustControlBarrier_iff_exists]
  rcases hs with ⟨hε, hc1, α, hα, hcond⟩
  refine ⟨hc1, α, hα, fun x ↦ ?_⟩
  obtain ⟨u, hu⟩ := hcond x
  refine ⟨u, hu.trans ?_⟩
  have hnorm : ‖lieDerivMap p h x‖ * M ≤ M * smoothRegNorm p h ε x := by
    rw [mul_comm ‖lieDerivMap p h x‖ M]
    exact mul_le_mul_of_nonneg_left (norm_lieDerivMap_le_smoothRegNorm p h hε.le x) hM
  linarith

/-- For `0 ≤ M`, every Robust CBF is a CBF. -/
theorem IsRobustControlBarrier.isControlBarrier {f : E → E} {g : E → U →L[ℝ] E}
    {p : E → W →L[ℝ] E} {M : ℝ} {h : E → ℝ}
    (hr : IsRobustControlBarrier f g p M h) (hM : 0 ≤ M) :
    IsControlBarrier f g h := by
  rw [isRobustControlBarrier_iff_exists] at hr
  rw [isControlBarrier_iff_exists]
  rcases hr with ⟨hc1, α, hα, hcond⟩
  refine ⟨hc1, α, hα, fun x ↦ ?_⟩
  obtain ⟨u, hu⟩ := hcond x
  exact ⟨u, hu.trans (sub_le_self _ (mul_nonneg (norm_nonneg _) hM))⟩

/-- For `0 ≤ M`, every smooth Robust CBF is a CBF. -/
theorem IsSmoothRobustControlBarrier.isControlBarrier {f : E → E} {g : E → U →L[ℝ] E}
    {p : E → W →L[ℝ] E} {M ε : ℝ} {h : E → ℝ}
    (hs : IsSmoothRobustControlBarrier f g p M ε h) (hM : 0 ≤ M) :
    IsControlBarrier f g h :=
  (hs.isRobustControlBarrier hM).isControlBarrier hM

/-- A Robust CBF admits at every state a control input enforcing the CBF decay inequality against
every disturbance `d` with `‖d‖ ≤ M`. -/
theorem IsRobustControlBarrier.exists_disturbed_le {f : E → E} {g : E → U →L[ℝ] E}
    {p : E → W →L[ℝ] E} {M : ℝ} {h : E → ℝ} (hr : IsRobustControlBarrier f g p M h) :
    ∃ α, IsExtendedClassKInf α ∧ ∀ x, ∃ u : U, ∀ d : W, ‖d‖ ≤ M →
      -α (h x) ≤ lieDeriv (disturbedControlAffineRHS f g p u d) h x := by
  rw [isRobustControlBarrier_iff_exists] at hr
  rcases hr with ⟨_, α, hα, hcond⟩
  refine ⟨α, hα, fun x ↦ ?_⟩
  obtain ⟨u, hu⟩ := hcond x
  refine ⟨u, fun d hd ↦ ?_⟩
  rw [lieDeriv_disturbedControlAffineRHS]
  linarith [neg_norm_lieDerivMap_mul_le (p := p) (h := h) hd x]

/-- Bridge from a linear-rate CBF inequality on `EuclideanSpace ℝ (Fin m₁)` to
`ODE.IsVectorControlBarrier` for the barrier `-h`. -/
theorem isVectorControlBarrier_of_linear_cbf {m₁ : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m₁) →L[ℝ] E} {h : E → ℝ} {c : ℝ}
    (hc : 0 < c) (hh : Differentiable ℝ h)
    (hcond : ∀ x, ∃ u : EuclideanSpace ℝ (Fin m₁),
      -c * h x ≤ lieDeriv f h x + lieDerivMap g h x u) :
    IsVectorControlBarrier f (fun ℓ y ↦ g y (EuclideanSpace.single ℓ (1 : ℝ)))
      (fun _ : Unit ↦ fun x ↦ -h x) (fun j : Empty ↦ j.elim) c univ univ := by
  refine ⟨hc, fun x _ ↦ ⟨fun _ ↦ (hh x).neg, fun j ↦ j.elim⟩, fun x _ ↦ ?_⟩
  obtain ⟨u, hu⟩ := hcond x
  refine ⟨fun ℓ ↦ u ℓ, mem_univ _, fun _ ↦ ?_, fun j ↦ j.elim⟩
  have hvec : controlAffineField f (fun ℓ y ↦ g y (EuclideanSpace.single ℓ (1 : ℝ)))
      (fun ℓ ↦ u ℓ) x = controlAffineRHS f g u x :=
    (controlAffineRHS_eq_controlAffineField f g u x).symm
  rw [hvec, fderiv_fun_neg, neg_apply, ← lieDeriv_apply,
    lieDeriv_controlAffineRHS]
  linarith

end RCBF

end ControlBarriers

/-! ## 4. Concrete `EuclideanSpace ℝ (Fin 2)` Positive and Negative Witnesses -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Negative witness separating bounded strictly increasing maps from extended class
$\mathcal{K}_\infty$: `r ↦ r / (1 + |r|)` fails `Tendsto ... atTop atTop`. -/
theorem not_isExtendedClassKInf_div_one_add_abs :
    ¬ IsExtendedClassKInf (fun r : ℝ ↦ r / (1 + |r|)) := by
  intro h
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (h.tendsto_atTop.eventually_ge_atTop (1 : ℝ))
  let r : ℝ := max R 0
  have hr_ge : 1 ≤ r / (1 + |r|) := hR r (le_max_left R 0)
  have hden : 0 < 1 + |r| := by positivity
  have hlt : r / (1 + |r|) < 1 := (div_lt_one hden).mpr (by linarith [le_abs_self r])
  linarith

/-- Negative witness separating `ODE.IsClassKInf` from `ODE.IsExtendedClassKInf`:
`r ↦ max r 0` satisfies `ODE.IsClassKInf` yet fails `StrictMono` on `ℝ`. -/
theorem isClassKInf_max_zero_and_not_extended :
    IsClassKInf (fun r : ℝ ↦ max r 0) ∧ ¬ IsExtendedClassKInf (fun r : ℝ ↦ max r 0) := by
  refine ⟨⟨⟨(continuous_id.max continuous_const).continuousOn, by simp,
    fun a ha b hb hab ↦ ?_⟩, Filter.tendsto_atTop.mpr fun b ↦
      Filter.eventually_atTop.mpr ⟨b, fun r hr ↦ hr.trans (le_max_left r 0)⟩⟩, fun h ↦ ?_⟩
  · dsimp only
    rwa [max_eq_left (Set.mem_Ici.mp ha), max_eq_left (Set.mem_Ici.mp hb)]
  · have hlt := h.strictMono (a := (-2 : ℝ)) (b := (-1 : ℝ)) (by norm_num)
    norm_num at hlt

/-- Positive witness for `ODE.IsBarrierCandidate`: the radial obstacle function
`x ↦ ‖x‖² - 1` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBarrierCandidate_norm_sq_sub_one :
    IsBarrierCandidate (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 - 1) := by
  rw [isBarrierCandidate_iff_exists]
  refine ⟨(Differentiable.norm_sq ℝ differentiable_id).sub_const 1, ?_, ?_⟩
  · exact ⟨0, by norm_num⟩
  · refine ⟨(2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), PiLp.norm_single, norm_one, mul_one]
    norm_num

/-- Positive witness for `ODE.HasNonzeroSafeGradient`: the radial obstacle function
`x ↦ ‖x‖² - 1` on `EuclideanSpace ℝ (Fin 2)` has nonzero gradient on `{x | 0 ≤ ‖x‖² - 1}`. -/
theorem hasNonzeroSafeGradient_norm_sq_sub_one :
    HasNonzeroSafeGradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 - 1) := by
  intro x hx hzero
  have hmem : 1 ≤ ‖x‖ ^ 2 := by
    have hx' : 0 ≤ ‖x‖ ^ 2 - 1 := mem_safeSet_iff.mp hx
    linarith
  have hsub : HasFDerivAt (fun y : E2 ↦ ‖y‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
  have hfderiv : fderiv ℝ (fun y : E2 ↦ ‖y‖ ^ 2 - 1) x = 2 • innerSL ℝ x := hsub.fderiv
  have heval : fderiv ℝ (fun y : E2 ↦ ‖y‖ ^ 2 - 1) x x = 0 := by rw [hzero]; rfl
  rw [hfderiv, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, nsmul_eq_mul] at heval
  norm_num at heval
  rw [heval, norm_zero] at hmem
  norm_num at hmem

private noncomputable def proj0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
private noncomputable def e0 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private lemma proj0_e0 : proj0 e0 = 1 := by
  simp [proj0, e0]

private lemma norm_proj0_eq_one : ‖proj0‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    change |v.ofLp 0| ≤ 1 * ‖v‖
    simpa only [one_mul, Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 2)
  · have he : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
    have hle := proj0.le_opNorm e0
    rw [proj0_e0, norm_one, he, mul_one] at hle
    exact hle

/-- Active `EuclideanSpace ℝ (Fin 2)` witness satisfying `ODE.IsBarrierCandidate`,
`ODE.HasNonzeroSafeGradient`, `ODE.IsSmoothRobustControlBarrier`, `ODE.IsRobustControlBarrier`,
and `ODE.IsControlBarrier`. -/
theorem exists_srcbf_rcbf_cbf_witness_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsBarrierCandidate h ∧ HasNonzeroSafeGradient h ∧
      IsSmoothRobustControlBarrier f g p 1 1 h ∧
      IsRobustControlBarrier f g p 1 h ∧
      IsControlBarrier f g h := by
  let f : E2 → E2 := fun x ↦ -(‖x‖ ^ 2) • x
  let g : E2 → E2 →L[ℝ] E2 := fun _ ↦ ContinuousLinearMap.id ℝ E2
  let p : E2 → E2 →L[ℝ] E2 := fun _ ↦ ContinuousLinearMap.id ℝ E2
  let h : E2 → ℝ := fun x ↦ proj0 x
  have hc1 : ContDiff ℝ 1 h := proj0.contDiff
  have hcand : IsBarrierCandidate h := by
    rw [isBarrierCandidate_iff_exists]
    refine ⟨proj0.differentiable, ⟨(-1 : ℝ) • e0, ?_⟩, ⟨e0, ?_⟩⟩
    · simp [h, proj0_e0]
    · simp [h, proj0_e0]
  have hgrad : HasNonzeroSafeGradient h := fun x _ hzero ↦ by
    have hev : fderiv ℝ h x e0 = 0 := by rw [hzero]; rfl
    rw [proj0.hasFDerivAt.fderiv] at hev
    simp [proj0_e0] at hev
  have hsrcbf : IsSmoothRobustControlBarrier f g p 1 1 h := by
    rw [isSmoothRobustControlBarrier_iff_exists]
    refine ⟨zero_lt_one, hc1, id, isExtendedClassKInf_id, fun x ↦ ?_⟩
    have hmap : lieDerivMap g h x e0 = 1 := by
      rw [lieDerivMap_apply, proj0.hasFDerivAt.fderiv]
      exact proj0_e0
    refine ⟨(-(h x) - lieDeriv f h x + 1 * smoothRegNorm p h 1 x) • e0, ?_⟩
    rw [map_smul, smul_eq_mul, hmap, mul_one]
    dsimp only [id]
    linarith
  exact ⟨f, g, p, h, hcand, hgrad, hsrcbf, hsrcbf.isRobustControlBarrier zero_le_one,
    hsrcbf.isControlBarrier zero_le_one⟩

/-- Negative witness for `ODE.IsBarrierCandidate`: every constant function on
`EuclideanSpace ℝ (Fin 2)` fails `ODE.IsBarrierCandidate`. -/
theorem not_isBarrierCandidate_const (c : ℝ) :
    ¬ IsBarrierCandidate (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) := by
  rw [isBarrierCandidate_iff_exists]
  rintro ⟨_, ⟨x, hx⟩, ⟨y, hy⟩⟩
  linarith

/-- Negative witness for `ODE.HasNonzeroSafeGradient`: every nonnegative constant function on
`EuclideanSpace ℝ (Fin 2)` fails `ODE.HasNonzeroSafeGradient`. -/
theorem not_hasNonzeroSafeGradient_const_nonneg {c : ℝ} (hc : 0 ≤ c) :
    ¬ HasNonzeroSafeGradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) := by
  intro hg
  have h0 : (0 : E2) ∈ safeSet (fun _ : E2 ↦ c) := hc
  exact hg 0 h0 (fderiv_const_apply c)

/-- Threshold sharpness witness on `EuclideanSpace ℝ (Fin 2)`: with restoring drift
`f x = -x + e₀`, zero control `g = 0`, identity disturbance map `p = id`, and `h x = x 0`,
`ODE.IsControlBarrier f g h` holds and `ODE.IsRobustControlBarrier f g p M h` holds iff `M ≤ 1`,
while `ODE.IsSmoothRobustControlBarrier f g p 1 ε h` fails for every `ε > 0`. -/
theorem exists_rcbf_threshold_witness_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsControlBarrier f g h ∧
      (∀ M ≤ (1 : ℝ), IsRobustControlBarrier f g p M h) ∧
      (∀ M > (1 : ℝ), ¬ IsRobustControlBarrier f g p M h) ∧
      (∀ ε > (0 : ℝ), ¬ IsSmoothRobustControlBarrier f g p 1 ε h) := by
  let f : E2 → E2 := fun x ↦ -x + e0
  let g : E2 → E2 →L[ℝ] E2 := 0
  let p : E2 → E2 →L[ℝ] E2 := fun _ ↦ ContinuousLinearMap.id ℝ E2
  let h : E2 → ℝ := fun x ↦ proj0 x
  have hlie_f : ∀ x : E2, lieDeriv f h x = -h x + 1 := fun x ↦ by
    rw [lieDeriv_apply, proj0.hasFDerivAt.fderiv]
    simp [f, h, proj0_e0]
  have hlie_g : ∀ x u : E2, lieDerivMap g h x u = 0 := fun x u ↦ by
    simp [g, lieDerivMap_apply]
  have hnorm_p : ∀ x : E2, ‖lieDerivMap p h x‖ = 1 := fun x ↦ by
    have heq : lieDerivMap p h x = proj0 := by
      ext v
      rw [lieDerivMap_apply, proj0.hasFDerivAt.fderiv]
      rfl
    rw [heq, norm_proj0_eq_one]
  have hrcbf_le : ∀ M ≤ (1 : ℝ), IsRobustControlBarrier f g p M h := fun M hM ↦ by
    rw [isRobustControlBarrier_iff_exists]
    refine ⟨proj0.contDiff, id, isExtendedClassKInf_id, fun x ↦ ⟨0, ?_⟩⟩
    rw [hlie_f, hlie_g, hnorm_p]
    dsimp only [id]
    linarith
  have hcbf : IsControlBarrier f g h :=
    (hrcbf_le 0 zero_le_one).isControlBarrier le_rfl
  have hrcbf_gt : ∀ M > (1 : ℝ), ¬ IsRobustControlBarrier f g p M h := fun M hM hrob ↦ by
    rw [isRobustControlBarrier_iff_exists] at hrob
    rcases hrob with ⟨_, α, hα, hcond⟩
    obtain ⟨u, hu⟩ := hcond 0
    have hz : h 0 = 0 := by simp [h, proj0]
    rw [hz, hα.map_zero, neg_zero, hlie_f 0, hz, neg_zero, zero_add, hlie_g, hnorm_p] at hu
    linarith
  have hsrcbf_fail : ∀ ε > (0 : ℝ), ¬ IsSmoothRobustControlBarrier f g p 1 ε h :=
    fun ε hε hsrob ↦ by
      rw [isSmoothRobustControlBarrier_iff_exists] at hsrob
      rcases hsrob with ⟨_, _, α, hα, hcond⟩
      obtain ⟨u, hu⟩ := hcond 0
      have hz : h 0 = 0 := by simp [h, proj0]
      have hreg : 1 < smoothRegNorm p h ε 0 := by
        simpa only [hnorm_p 0] using norm_lieDerivMap_lt_smoothRegNorm p h hε 0
      rw [hz, hα.map_zero, neg_zero, hlie_f 0, hz, neg_zero, zero_add, hlie_g, one_mul] at hu
      linarith
  exact ⟨f, g, p, h, hcbf, hrcbf_le, hrcbf_gt, hsrcbf_fail⟩

end Witnesses

end Papers.arxiv_2412_03678
