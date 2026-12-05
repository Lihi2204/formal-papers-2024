/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Dmitrii Sheptunov, Xin Geng,
   "On induced L-infinity action of diffeomorphisms on Cochains", arXiv:2406.17922,
   https://arxiv.org/abs/2406.17922, DOI: https://doi.org/10.1016/j.geomphys.2025.105723.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.ExteriorCalculus.CartanCalculus
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Regularity

import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Periodic Complexified Forms and Vector Fields on the Circle

Smooth (`C^∞`), `2π`-periodic `ℂ`-valued differential forms and complexified vector fields on
`S¹ = ℝ / 2πℤ`, formalizing the geometric Cartan calculus and Witt Lie algebra for Section 4 of
Losev–Sheptunov–Geng (`arXiv:2406.17922`).

## Main declarations

* `Papers.arxiv_2406_17922.Circle.CircleForm`, `CircleForm0`, `CircleForm1`, `CircleForms`,
  `circleDt`, `coeff0`, `coeff1`, `form0OfFun`, `form1OfFun`, `circleExtDeriv0`, `circleD`.
* `Papers.arxiv_2406_17922.Circle.CircleVectorField`, `wittGen`, `lie_wittGen`.
* `Papers.arxiv_2406_17922.Circle.circleInterior0`, `circleInterior`, `circleLieDerivForm`,
  `circleLieDeriv`, `circleLieDeriv_eq_cartan`, `circleD_comp_circleLieDeriv`,
  `circleLieDerivHom`.

## Source correspondence

Corresponds to Section 4 (`Circle`) of `arXiv:2406.17922`:
* Eq. (52): `wittGen` (`v_k = e^{i k t} ∂/∂t`).
* Eqs. (53)–(54): `lie_wittGen` (`[v_k, v_l] = i(l - k) v_{k+l}`).
* Eq. (55): general complexified vector field `CircleVectorField`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ContinuousAlternatingMap
open scoped Topology

namespace Papers.arxiv_2406_17922.Circle

/-! ### 1. Periodicity and calculus helpers -/

private lemma periodic_fderiv_of_differentiable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {T : ℝ} (hf : Function.Periodic f T)
    (hdiff : Differentiable ℝ f) (t : ℝ) : fderiv ℝ f (t + T) = fderiv ℝ f t := by
  have hcomp : HasFDerivAt (fun y : ℝ ↦ f (y + T)) (fderiv ℝ f (t + T)) t := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      (hdiff (t + T)).hasFDerivAt.comp t ((hasFDerivAt_id t).add_const T)
  rw [show (fun y : ℝ ↦ f (y + T)) = f from funext hf] at hcomp
  exact hcomp.fderiv.symm

/-! ### 2. Smooth `2π`-periodic `ℂ`-valued differential forms on `S¹` -/

/-- Smooth (`C^∞`), `2π`-periodic `ℂ`-valued differential `k`-forms on `ℝ` (modeling
complexified forms on `S¹ = ℝ / 2πℤ`). -/
@[ext]
structure CircleForm (k : ℕ) where
  /-- Underlying `ℂ`-valued `k`-form on `ℝ`. -/
  toFun : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℂ
  /-- Infinitely differentiable (`C^∞`) regularity. -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) toFun
  /-- `2π`-periodicity on `ℝ`. -/
  periodic : Function.Periodic toFun (2 * Real.pi)

/-- Smooth `2π`-periodic `ℂ`-valued `0`-forms on `S¹`. -/
abbrev CircleForm0 := CircleForm 0

/-- Smooth `2π`-periodic `ℂ`-valued `1`-forms on `S¹`. -/
abbrev CircleForm1 := CircleForm 1

/-- Graded complex `CircleForm0 × CircleForm1` of smooth `2π`-periodic `ℂ`-valued forms on `S¹`. -/
abbrev CircleForms := CircleForm0 × CircleForm1

namespace CircleForm

instance instCoeFun (k : ℕ) : CoeFun (CircleForm k) (fun _ ↦ ℝ → ℝ [⋀^Fin k]→L[ℝ] ℂ) :=
  ⟨CircleForm.toFun⟩

@[simp] theorem coe_mk {k : ℕ} (f : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℂ) (hs : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : Function.Periodic f (2 * Real.pi)) (t : ℝ) :
    (⟨f, hs, hp⟩ : CircleForm k) t = f t := rfl

instance instZero (k : ℕ) : Zero (CircleForm k) := ⟨⟨0, contDiff_const, fun _ ↦ rfl⟩⟩

instance instAdd (k : ℕ) : Add (CircleForm k) :=
  ⟨fun a b ↦
    ⟨a.toFun + b.toFun, a.smooth.add b.smooth, fun t ↦ by simp [a.periodic t, b.periodic t]⟩⟩

instance instNeg (k : ℕ) : Neg (CircleForm k) :=
  ⟨fun a ↦ ⟨-a.toFun, a.smooth.neg, fun t ↦ by simp [a.periodic t]⟩⟩

instance instSub (k : ℕ) : Sub (CircleForm k) :=
  ⟨fun a b ↦
    ⟨a.toFun - b.toFun, a.smooth.sub b.smooth, fun t ↦ by simp [a.periodic t, b.periodic t]⟩⟩

instance instSMulComplex (k : ℕ) : SMul ℂ (CircleForm k) :=
  ⟨fun c a ↦ ⟨fun t ↦ c • a.toFun t,
    (c • ContinuousLinearMap.id ℝ (ℝ [⋀^Fin k]→L[ℝ] ℂ)).contDiff.comp a.smooth,
    fun t ↦ by simp [a.periodic t]⟩⟩

instance instAddCommGroup (k : ℕ) : AddCommGroup (CircleForm k) where
  add_assoc _ _ _ := by apply CircleForm.ext; funext _; exact add_assoc _ _ _
  zero_add _ := by apply CircleForm.ext; funext _; exact zero_add _
  add_zero _ := by apply CircleForm.ext; funext _; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by apply CircleForm.ext; funext _; exact neg_add_cancel _
  add_comm _ _ := by apply CircleForm.ext; funext _; exact add_comm _ _
  sub_eq_add_neg _ _ := by apply CircleForm.ext; funext _; exact sub_eq_add_neg _ _

instance instModuleComplex (k : ℕ) : Module ℂ (CircleForm k) where
  one_smul _ := by apply CircleForm.ext; funext _; exact one_smul _ _
  mul_smul _ _ _ := by apply CircleForm.ext; funext _; exact mul_smul _ _ _
  smul_zero _ := by apply CircleForm.ext; funext _; exact smul_zero _
  smul_add _ _ _ := by apply CircleForm.ext; funext _; exact smul_add _ _ _
  add_smul _ _ _ := by apply CircleForm.ext; funext _; exact add_smul _ _ _
  zero_smul _ := by apply CircleForm.ext; funext _; exact zero_smul _ _

@[simp] theorem zero_apply {k : ℕ} (t : ℝ) : (0 : CircleForm k) t = 0 := rfl
@[simp] theorem add_apply {k : ℕ} (a b : CircleForm k) (t : ℝ) : (a + b) t = a t + b t := rfl
@[simp] theorem neg_apply {k : ℕ} (a : CircleForm k) (t : ℝ) : (-a) t = -a t := rfl
@[simp] theorem sub_apply {k : ℕ} (a b : CircleForm k) (t : ℝ) : (a - b) t = a t - b t := rfl
@[simp] theorem smul_apply {k : ℕ} (c : ℂ) (a : CircleForm k) (t : ℝ) :
    (c • a) t = c • a t := rfl

end CircleForm

/-- The canonical coordinate `1`-form `dt` on `ℝ` with complex values. -/
def circleDt : ℝ [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℂ (0 : Fin 1)
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℂ))

@[simp] theorem circleDt_apply (v : Fin 1 → ℝ) : circleDt v = (v 0 : ℂ) := by
  simp [circleDt, Complex.real_smul]

/-- Scalar coefficient function `g : ℝ → ℂ` of a periodic `0`-form `a`. -/
def coeff0 (a : CircleForm0) (t : ℝ) : ℂ := a t ![]

/-- Smoothness of `coeff0 a`. -/
theorem contDiff_coeff0 (a : CircleForm0) : ContDiff ℝ (⊤ : ℕ∞) (coeff0 a) :=
  (ContinuousAlternatingMap.apply ℝ ℝ ℂ ![]).contDiff.comp a.smooth

/-- `2π`-periodicity of `coeff0 a`. -/
theorem periodic_coeff0 (a : CircleForm0) : Function.Periodic (coeff0 a) (2 * Real.pi) :=
  fun t ↦ by simp [coeff0, a.periodic t]

@[simp] theorem coeff0_zero (t : ℝ) : coeff0 (0 : CircleForm0) t = 0 := rfl
@[simp] theorem coeff0_add (a b : CircleForm0) (t : ℝ) :
    coeff0 (a + b) t = coeff0 a t + coeff0 b t := rfl
@[simp] theorem coeff0_neg (a : CircleForm0) (t : ℝ) : coeff0 (-a) t = -coeff0 a t := rfl
@[simp] theorem coeff0_sub (a b : CircleForm0) (t : ℝ) :
    coeff0 (a - b) t = coeff0 a t - coeff0 b t := rfl
@[simp] theorem coeff0_smul (c : ℂ) (a : CircleForm0) (t : ℝ) :
    coeff0 (c • a) t = c * coeff0 a t := rfl

/-- Scalar coefficient function `f : ℝ → ℂ` of a periodic `1`-form `a = f(t) dt`. -/
def coeff1 (a : CircleForm1) (t : ℝ) : ℂ := a t (fun _ ↦ 1)

/-- Smoothness of `coeff1 a`. -/
theorem contDiff_coeff1 (a : CircleForm1) : ContDiff ℝ (⊤ : ℕ∞) (coeff1 a) :=
  (ContinuousAlternatingMap.apply ℝ ℝ ℂ (fun _ : Fin 1 ↦ (1 : ℝ))).contDiff.comp a.smooth

/-- `2π`-periodicity of `coeff1 a`. -/
theorem periodic_coeff1 (a : CircleForm1) : Function.Periodic (coeff1 a) (2 * Real.pi) :=
  fun t ↦ by simp [coeff1, a.periodic t]

@[simp] theorem coeff1_zero (t : ℝ) : coeff1 (0 : CircleForm1) t = 0 := rfl
@[simp] theorem coeff1_add (a b : CircleForm1) (t : ℝ) :
    coeff1 (a + b) t = coeff1 a t + coeff1 b t := rfl
@[simp] theorem coeff1_neg (a : CircleForm1) (t : ℝ) : coeff1 (-a) t = -coeff1 a t := rfl
@[simp] theorem coeff1_sub (a b : CircleForm1) (t : ℝ) :
    coeff1 (a - b) t = coeff1 a t - coeff1 b t := rfl
@[simp] theorem coeff1_smul (c : ℂ) (a : CircleForm1) (t : ℝ) :
    coeff1 (c • a) t = c * coeff1 a t := rfl

/-- Constructs a `CircleForm0` from a smooth `2π`-periodic function `g : ℝ → ℂ`. -/
def form0OfFun (g : ℝ → ℂ) (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_per : Function.Periodic g (2 * Real.pi)) : CircleForm0 where
  toFun t := ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (g t)
  smooth := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℝ ℂ (Fin 0)).contDiff.comp hg_sm
  periodic t := by simp [hg_per t]

@[simp] theorem coeff0_form0OfFun (g : ℝ → ℂ) (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_per : Function.Periodic g (2 * Real.pi)) (t : ℝ) :
    coeff0 (form0OfFun g hg_sm hg_per) t = g t := rfl

/-- Constructs a `CircleForm1` representing `f(t) dt` from a smooth `2π`-periodic `f : ℝ → ℂ`. -/
def form1OfFun (f : ℝ → ℂ) (hf_sm : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_per : Function.Periodic f (2 * Real.pi)) : CircleForm1 where
  toFun t := f t • circleDt
  smooth := ((ContinuousLinearMap.id ℝ ℂ).smulRight circleDt).contDiff.comp hf_sm
  periodic t := by simp [hf_per t]

@[simp] theorem coeff1_form1OfFun (f : ℝ → ℂ) (hf_sm : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (t : ℝ) :
    coeff1 (form1OfFun f hf_sm hf_per) t = f t := by simp [form1OfFun, coeff1]

/-- Extensionality for `CircleForm0` via `coeff0`. -/
theorem circleForm0_ext_coeff0 {a b : CircleForm0} (h : coeff0 a = coeff0 b) : a = b := by
  apply CircleForm.ext; funext t; apply ContinuousAlternatingMap.ext; intro v
  rw [Subsingleton.elim v ![]]; exact congrFun h t

/-- Extensionality for `CircleForm1` via `coeff1`. -/
theorem circleForm1_ext_coeff1 {a b : CircleForm1} (h : coeff1 a = coeff1 b) : a = b := by
  apply CircleForm.ext; funext t; apply ContinuousAlternatingMap.ext; intro v
  have hv : v = Function.update (fun _ : Fin 1 ↦ (1 : ℝ)) 0 (v 0 • (1 : ℝ)) := by
    ext i; fin_cases i; simp
  have h1 : Function.update (fun _ : Fin 1 ↦ (1 : ℝ)) 0 (1 : ℝ) = fun _ ↦ (1 : ℝ) := by
    ext i; fin_cases i; simp
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [(a t).map_update_smul, (b t).map_update_smul, h1]
  exact congrArg (v 0 • ·) (congrFun h t)

/-- Any `2`-alternating `ℝ`-multilinear form on `ℝ` vanishes. -/
private lemma alternating_fin2_real_eq_zero (A : ℝ [⋀^Fin 2]→L[ℝ] ℂ) : A = 0 := by
  apply ContinuousAlternatingMap.ext; intro v
  have hv : v =
      Function.update (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (v 1)) 0 (v 0 • 1) := by
    ext i; fin_cases i <;> simp
  have h10 : Function.update (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (v 1)) 0 (1 : ℝ) =
      Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (v 1 • (1 : ℝ)) := by
    ext i; fin_cases i <;> simp
  have hdiag : Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 1 (1 : ℝ) = fun _ ↦ (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [hv, A.map_update_smul, h10, A.map_update_smul, hdiag,
    A.map_eq_zero_of_eq (fun _ ↦ 1) (i := 0) (j := 1) rfl (by decide)]
  simp

/-- The exterior derivative of every `1`-form on `ℝ` vanishes identically. -/
theorem extDeriv_circleForm1_eq_zero (a : CircleForm1) : extDeriv a.toFun = 0 :=
  funext fun t ↦ alternating_fin2_real_eq_zero (extDeriv a.toFun t)

/-- Exterior derivative `d : CircleForm0 →ₗ[ℂ] CircleForm1` built from `TauCeti.extDeriv`. -/
def circleExtDeriv0 : CircleForm0 →ₗ[ℂ] CircleForm1 where
  toFun a :=
    { toFun := extDeriv a.toFun
      smooth := TauCeti.contDiff_extDeriv a.smooth (by simp)
      periodic := fun t ↦ by
        simp only [extDeriv,
          periodic_fderiv_of_differentiable a.periodic (a.smooth.differentiable (by simp))] }
  map_add' a b := by
    apply CircleForm.ext; funext t
    exact extDeriv_add (a.smooth.differentiable (by simp) t)
      (b.smooth.differentiable (by simp) t)
  map_smul' c a := by
    apply CircleForm.ext; funext t
    exact TauCeti.extDeriv_smul_field c a.toFun

@[simp] theorem circleExtDeriv0_apply (a : CircleForm0) (t : ℝ) :
    (circleExtDeriv0 a) t = extDeriv a.toFun t := rfl

/-- Scalar coefficient of `d a` for a periodic `0`-form `a` is `deriv (coeff0 a)`. -/
@[simp] theorem coeff1_circleExtDeriv0 (a : CircleForm0) (t : ℝ) :
    coeff1 (circleExtDeriv0 a) t = deriv (coeff0 a) t := by
  change extDeriv a.toFun t (fun _ ↦ 1) = deriv (coeff0 a) t
  rw [extDeriv_apply (a.smooth.differentiable (by simp) t), Fin.sum_univ_one]
  have heq : (fun y : ℝ ↦ a.toFun y ((0 : Fin 1).removeNth (fun _ : Fin 1 ↦ (1 : ℝ)))) =
      coeff0 a := by funext y; rw [Subsingleton.elim ((0 : Fin 1).removeNth _) ![]]; rfl
  simp only [Fin.val_zero, pow_zero, heq, _root_.fderiv_eq_smul_deriv, one_smul]

/-- Total de Rham differential `d : CircleForms →ₗ[ℂ] CircleForms` on
`CircleForm0 × CircleForm1`. -/
def circleD : CircleForms →ₗ[ℂ] CircleForms where
  toFun a := (0, circleExtDeriv0 a.1)
  map_add' _ _ := by apply Prod.ext <;> simp
  map_smul' _ _ := by apply Prod.ext <;> simp

@[simp] theorem circleD_apply (a : CircleForms) : circleD a = (0, circleExtDeriv0 a.1) := rfl
@[simp] theorem circleD_comp_circleD : circleD ∘ₗ circleD = 0 := by
  apply LinearMap.ext; intro a; simp

/-! ### 3. Complexified vector fields `Vect(S¹)`, Lie bracket, and Witt basis -/

/-- Smooth (`C^∞`), `2π`-periodic complexified vector fields `ν(t) ∂/∂t` on `S¹`. -/
@[ext]
structure CircleVectorField where
  /-- Complexified coefficient function `ν : ℝ → ℂ`. -/
  toFun : ℝ → ℂ
  /-- Infinitely differentiable (`C^∞`) regularity. -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) toFun
  /-- `2π`-periodicity on `ℝ`. -/
  periodic : Function.Periodic toFun (2 * Real.pi)

namespace CircleVectorField

instance instCoeFun : CoeFun CircleVectorField (fun _ ↦ ℝ → ℂ) := ⟨CircleVectorField.toFun⟩

@[simp] theorem coe_mk (f : ℝ → ℂ) (hs : ContDiff ℝ (⊤ : ℕ∞) f)
    (hp : Function.Periodic f (2 * Real.pi)) (t : ℝ) :
    (⟨f, hs, hp⟩ : CircleVectorField) t = f t := rfl

instance instZero : Zero CircleVectorField := ⟨⟨0, contDiff_const, fun _ ↦ rfl⟩⟩

instance instAdd : Add CircleVectorField :=
  ⟨fun V W ↦
    ⟨V.toFun + W.toFun, V.smooth.add W.smooth, fun t ↦ by simp [V.periodic t, W.periodic t]⟩⟩

instance instNeg : Neg CircleVectorField :=
  ⟨fun V ↦ ⟨-V.toFun, V.smooth.neg, fun t ↦ by simp [V.periodic t]⟩⟩

instance instSub : Sub CircleVectorField :=
  ⟨fun V W ↦
    ⟨V.toFun - W.toFun, V.smooth.sub W.smooth, fun t ↦ by simp [V.periodic t, W.periodic t]⟩⟩

instance instSMulComplex : SMul ℂ CircleVectorField :=
  ⟨fun c V ↦ ⟨fun t ↦ c * V.toFun t, contDiff_const.mul V.smooth, fun t ↦ by simp [V.periodic t]⟩⟩

instance instAddCommGroup : AddCommGroup CircleVectorField where
  add_assoc _ _ _ := by apply CircleVectorField.ext; funext _; exact add_assoc _ _ _
  zero_add _ := by apply CircleVectorField.ext; funext _; exact zero_add _
  add_zero _ := by apply CircleVectorField.ext; funext _; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by apply CircleVectorField.ext; funext _; exact neg_add_cancel _
  add_comm _ _ := by apply CircleVectorField.ext; funext _; exact add_comm _ _
  sub_eq_add_neg _ _ := by apply CircleVectorField.ext; funext _; exact sub_eq_add_neg _ _

instance instModuleComplex : Module ℂ CircleVectorField where
  one_smul _ := by apply CircleVectorField.ext; funext _; exact one_mul _
  mul_smul _ _ _ := by apply CircleVectorField.ext; funext _; exact mul_assoc _ _ _
  smul_zero _ := by apply CircleVectorField.ext; funext _; exact mul_zero _
  smul_add _ _ _ := by apply CircleVectorField.ext; funext _; exact mul_add _ _ _
  add_smul _ _ _ := by apply CircleVectorField.ext; funext _; exact add_mul _ _ _
  zero_smul _ := by apply CircleVectorField.ext; funext _; exact zero_mul _

@[simp] theorem zero_apply (t : ℝ) : (0 : CircleVectorField) t = 0 := rfl
@[simp] theorem add_apply (V W : CircleVectorField) (t : ℝ) : (V + W) t = V t + W t := rfl
@[simp] theorem neg_apply (V : CircleVectorField) (t : ℝ) : (-V) t = -V t := rfl
@[simp] theorem sub_apply (V W : CircleVectorField) (t : ℝ) : (V - W) t = V t - W t := rfl
@[simp] theorem smul_apply (c : ℂ) (V : CircleVectorField) (t : ℝ) : (c • V) t = c * V t := rfl

/-- Real part of `V` as a real vector field `ℝ → ℝ`. -/
def reFun (V : CircleVectorField) (t : ℝ) : ℝ := (V t).re
/-- Imaginary part of `V` as a real vector field `ℝ → ℝ`. -/
def imFun (V : CircleVectorField) (t : ℝ) : ℝ := (V t).im
/-- Smoothness of `V.reFun`. -/
theorem contDiff_reFun (V : CircleVectorField) : ContDiff ℝ (⊤ : ℕ∞) V.reFun :=
  Complex.reCLM.contDiff.comp V.smooth
/-- Smoothness of `V.imFun`. -/
theorem contDiff_imFun (V : CircleVectorField) : ContDiff ℝ (⊤ : ℕ∞) V.imFun :=
  Complex.imCLM.contDiff.comp V.smooth
/-- `2π`-periodicity of `V.reFun`. -/
theorem periodic_reFun (V : CircleVectorField) : Function.Periodic V.reFun (2 * Real.pi) :=
  fun t ↦ by simp [reFun, V.periodic t]
/-- `2π`-periodicity of `V.imFun`. -/
theorem periodic_imFun (V : CircleVectorField) : Function.Periodic V.imFun (2 * Real.pi) :=
  fun t ↦ by simp [imFun, V.periodic t]

/-- Embeds a smooth `2π`-periodic real vector field `v : ℝ → ℝ` into `CircleVectorField`. -/
def ofReal (v : ℝ → ℝ) (hv_sm : ContDiff ℝ (⊤ : ℕ∞) v)
    (hv_per : Function.Periodic v (2 * Real.pi)) : CircleVectorField where
  toFun t := (v t : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp hv_sm
  periodic t := by simp [hv_per t]

@[simp] theorem ofReal_apply (v : ℝ → ℝ) (hv_sm : ContDiff ℝ (⊤ : ℕ∞) v)
    (hv_per : Function.Periodic v (2 * Real.pi)) (t : ℝ) :
    ofReal v hv_sm hv_per t = (v t : ℂ) := rfl

private lemma deriv_bracket_formula (V W : CircleVectorField) (t : ℝ) :
    deriv (fun s ↦ V s * deriv W s - W s * deriv V s) t =
      deriv V t * deriv W t + V t * deriv (deriv W) t -
        (deriv W t * deriv V t + W t * deriv (deriv V) t) :=
  (((V.smooth.differentiable (by simp) t).hasDerivAt.mul
    ((contDiff_infty_iff_deriv.mp W.smooth).2.differentiable (by simp) t).hasDerivAt).sub
    ((W.smooth.differentiable (by simp) t).hasDerivAt.mul
    ((contDiff_infty_iff_deriv.mp V.smooth).2.differentiable
      (by simp) t).hasDerivAt)).deriv

instance instBracket : Bracket CircleVectorField CircleVectorField where
  bracket V W :=
    { toFun := fun t ↦ V t * deriv W t - W t * deriv V t
      smooth := (V.smooth.mul (contDiff_infty_iff_deriv.mp W.smooth).2).sub
        (W.smooth.mul (contDiff_infty_iff_deriv.mp V.smooth).2)
      periodic := fun t ↦ by
        have hdW :=
          periodic_fderiv_of_differentiable W.periodic (W.smooth.differentiable (by simp)) t
        have hdV :=
          periodic_fderiv_of_differentiable V.periodic (V.smooth.differentiable (by simp)) t
        simp only [deriv, V.periodic t, W.periodic t, hdW, hdV] }

@[simp] theorem bracket_apply (V W : CircleVectorField) (t : ℝ) :
    ⁅V, W⁆ t = V t * deriv W t - W t * deriv V t := rfl

instance instLieRing : LieRing CircleVectorField where
  add_lie U V W := by
    apply CircleVectorField.ext; funext t; simp only [bracket_apply, add_apply]
    rw [show (⇑(U + V)) = U.toFun + V.toFun from rfl,
      deriv_add (U.smooth.differentiable (by simp) t) (V.smooth.differentiable (by simp) t)]; ring
  lie_add U V W := by
    apply CircleVectorField.ext; funext t; simp only [bracket_apply, add_apply]
    rw [show (⇑(V + W)) = V.toFun + W.toFun from rfl,
      deriv_add (V.smooth.differentiable (by simp) t) (W.smooth.differentiable (by simp) t)]; ring
  lie_self V := by apply CircleVectorField.ext; funext t; simp [bracket_apply]
  leibniz_lie U V W := by
    apply CircleVectorField.ext; funext t; simp only [bracket_apply]
    change U t * deriv (fun s ↦ V s * deriv W s - W s * deriv V s) t -
        (V t * deriv W t - W t * deriv V t) * deriv U t =
      (U t * deriv V t - V t * deriv U t) * deriv W t -
        W t * deriv (fun s ↦ U s * deriv V s - V s * deriv U s) t +
      (V t * deriv (fun s ↦ U s * deriv W s - W s * deriv U s) t -
        (U t * deriv W t - W t * deriv U t) * deriv V t)
    rw [deriv_bracket_formula V W t, deriv_bracket_formula U V t, deriv_bracket_formula U W t]; ring

instance instLieAlgebraComplex : LieAlgebra ℂ CircleVectorField where
  lie_smul c V W := by
    apply CircleVectorField.ext; funext t; simp only [bracket_apply, smul_apply]
    rw [show (⇑(c • W)) = c • W.toFun from rfl,
      deriv_const_smul c (W.smooth.differentiable (by simp) t), smul_eq_mul]; ring

end CircleVectorField

/-- Witt Lie-algebra generator `v_k = e^{i k t} ∂/∂t` on `S¹` (`k ∈ ℤ`, Eq. (52)). -/
def wittGen (k : ℤ) : CircleVectorField where
  toFun t := Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))
  smooth := ((Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ).comp
    (((contDiff_const (𝕜 := ℝ) : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ ↦ (k : ℂ) * Complex.I)).mul
      Complex.ofRealCLM.contDiff)
  periodic t := by
    dsimp only
    rw [show (k : ℂ) * Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * Complex.I * (t : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp] theorem wittGen_apply (k : ℤ) (t : ℝ) :
    wittGen k t = Complex.exp ((k : ℂ) * Complex.I * (t : ℂ)) := rfl

/-- Derivative of `wittGen k` is `i k · wittGen k`. -/
theorem deriv_wittGen (k : ℤ) (t : ℝ) :
    deriv (wittGen k) t = (k : ℂ) * Complex.I * wittGen k t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (k : ℂ) * Complex.I * (s : ℂ)) ((k : ℂ) * Complex.I) t := by
    simpa [Function.comp_def] using
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul
        ((k : ℂ) * Complex.I))
  change deriv (fun s : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (s : ℂ))) t = _
  simpa only [wittGen_apply, mul_comm] using h1.cexp.deriv

/-- **Witt Lie-algebra structure constants** (Eqs. (53)–(54)):
`[v_k, v_l] = i (l - k) v_{k + l}` for all `k, l ∈ ℤ`. -/
theorem lie_wittGen (k l : ℤ) :
    ⁅wittGen k, wittGen l⁆ = (Complex.I * ((l : ℂ) - (k : ℂ))) • wittGen (k + l) := by
  apply CircleVectorField.ext; funext t
  rw [CircleVectorField.bracket_apply, CircleVectorField.smul_apply, deriv_wittGen, deriv_wittGen,
    wittGen_apply, wittGen_apply, wittGen_apply]
  have hexp : Complex.exp ((k : ℂ) * Complex.I * (t : ℂ)) *
      Complex.exp ((l : ℂ) * Complex.I * (t : ℂ)) =
      Complex.exp (((k + l : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← hexp]; ring

/-! ### 4. Interior product and Cartan Lie derivative via `TauCeti.lieDerivForm` -/

private lemma lieDerivForm_smul_complex {k : ℕ} (v : ℝ → ℝ) (c : ℂ)
    (a : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℂ) (ha : Differentiable ℝ a) (t : ℝ) :
    TauCeti.lieDerivForm v (fun s ↦ c • a s) t = c • TauCeti.lieDerivForm v a t := by
  let L : (ℝ [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] (ℝ [⋀^Fin k]→L[ℝ] ℂ) := c • ContinuousLinearMap.id ℝ _
  have hfd : fderiv ℝ (fun s ↦ c • a s) t = L.comp (fderiv ℝ a t) :=
    (L.hasFDerivAt.comp t (ha t).hasFDerivAt).fderiv
  apply ContinuousAlternatingMap.ext; intro w
  rw [ContinuousAlternatingMap.smul_apply, TauCeti.lieDerivForm_apply, TauCeti.lieDerivForm_apply,
    hfd, ContinuousLinearMap.comp_apply]
  simp only [L, _root_.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousAlternatingMap.smul_apply, Finset.smul_sum, smul_add]

private lemma lieDerivForm_periodic {k : ℕ} {v : ℝ → ℝ} {a : ℝ → ℝ [⋀^Fin k]→L[ℝ] ℂ}
    (hv_sm : ContDiff ℝ (⊤ : ℕ∞) v) (hv_per : Function.Periodic v (2 * Real.pi))
    (ha_sm : ContDiff ℝ (⊤ : ℕ∞) a) (ha_per : Function.Periodic a (2 * Real.pi)) :
    Function.Periodic (TauCeti.lieDerivForm v a) (2 * Real.pi) := fun t ↦ by
  rw [TauCeti.lieDerivForm_def, TauCeti.lieDerivForm_def, hv_per t, ha_per t,
    periodic_fderiv_of_differentiable ha_per (ha_sm.differentiable (by simp)) t,
    periodic_fderiv_of_differentiable hv_per (hv_sm.differentiable (by simp)) t]

private lemma complex_re_add_I_im_mul (z w : ℂ) :
    (z.re : ℂ) * w + Complex.I * ((z.im : ℂ) * w) = z * w := by
  calc (z.re : ℂ) * w + Complex.I * ((z.im : ℂ) * w)
      = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) * w := by ring
    _ = z * w := by rw [Complex.re_add_im z]

/-- Interior product `ι_V : CircleForm1 →ₗ[ℂ] CircleForm0`. -/
def circleInterior0 (V : CircleVectorField) : CircleForm1 →ₗ[ℂ] CircleForm0 where
  toFun a :=
    { toFun := fun t ↦ (a t).curryLeft (V.reFun t) + Complex.I • (a t).curryLeft (V.imFun t)
      smooth := by
        let L := (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := ℝ) (F := ℂ)
          (n := 0)).toContinuousLinearMap
        let S : (ℝ [⋀^Fin 0]→L[ℝ] ℂ) →L[ℝ] (ℝ [⋀^Fin 0]→L[ℝ] ℂ) :=
          Complex.I • ContinuousLinearMap.id ℝ _
        exact ((L.contDiff.comp a.smooth).clm_apply V.contDiff_reFun).add
          (S.contDiff.comp ((L.contDiff.comp a.smooth).clm_apply V.contDiff_imFun))
      periodic := fun t ↦ by simp [a.periodic t, V.periodic_reFun t, V.periodic_imFun t] }
  map_add' a b := by
    apply CircleForm.ext; funext t; apply ContinuousAlternatingMap.ext; intro v
    simp only [CircleForm.add_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.curryLeft_add, _root_.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_add]
    abel
  map_smul' c a := by
    apply CircleForm.ext; funext t; apply ContinuousAlternatingMap.ext; intro v
    simp only [CircleForm.smul_apply, RingHom.id_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, curryLeft_apply_apply, smul_eq_mul]
    change (c * (a.toFun t) (Matrix.vecCons (V.reFun t) v)) +
        Complex.I * (c * (a.toFun t) (Matrix.vecCons (V.imFun t) v)) =
      c * ((a.toFun t) (Matrix.vecCons (V.reFun t) v) +
        Complex.I * (a.toFun t) (Matrix.vecCons (V.imFun t) v))
    ring

@[simp] theorem coeff0_circleInterior0 (V : CircleVectorField) (a : CircleForm1) (t : ℝ) :
    coeff0 (circleInterior0 V a) t = V t * coeff1 a t := by
  have hval : ∀ r : ℝ, a t (Matrix.vecCons r (![] : Fin 0 → ℝ)) = (r : ℂ) * coeff1 a t :=
    fun r ↦ by
      have h1 : Matrix.vecCons r (![] : Fin 0 → ℝ) =
          Function.update (fun _ : Fin 1 ↦ (1 : ℝ)) 0 (r • (1 : ℝ)) := by
        ext i; fin_cases i; simp
      have h2 : Function.update (fun _ : Fin 1 ↦ (1 : ℝ)) 0 (1 : ℝ) = fun _ ↦ (1 : ℝ) := by
        ext i; fin_cases i; simp
      rw [h1, (a t).map_update_smul, h2, ← coeff1, Complex.real_smul]
  dsimp only [coeff0, circleInterior0, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    curryLeft_apply_apply, smul_eq_mul, hval]
  exact complex_re_add_I_im_mul (V t) (coeff1 a t)

/-- Interior product `ι_V : CircleForms →ₗ[ℂ] CircleForms`. -/
def circleInterior (V : CircleVectorField) : CircleForms →ₗ[ℂ] CircleForms where
  toFun a := (circleInterior0 V a.2, 0)
  map_add' _ _ := by apply Prod.ext <;> simp
  map_smul' _ _ := by apply Prod.ext <;> simp

@[simp] theorem circleInterior_apply (V : CircleVectorField) (a : CircleForms) :
    circleInterior V a = (circleInterior0 V a.2, 0) := rfl

/-- Lie derivative `L_V : CircleForm k →ₗ[ℂ] CircleForm k` extending `TauCeti.lieDerivForm`
`ℂ`-linearly along `V.reFun` and `V.imFun`. -/
def circleLieDerivForm {k : ℕ} (V : CircleVectorField) : CircleForm k →ₗ[ℂ] CircleForm k where
  toFun a :=
    { toFun := fun t ↦
        TauCeti.lieDerivForm V.reFun a.toFun t + Complex.I • TauCeti.lieDerivForm V.imFun a.toFun t
      smooth := by
        let S : (ℝ [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] (ℝ [⋀^Fin k]→L[ℝ] ℂ) :=
          Complex.I • ContinuousLinearMap.id ℝ _
        have hre := ExteriorCalculus.contDiff_lieDerivForm a.smooth V.contDiff_reFun
          (r := (⊤ : ℕ∞)) (p := (⊤ : ℕ∞)) (q := (⊤ : ℕ∞)) le_rfl le_rfl
        have him := ExteriorCalculus.contDiff_lieDerivForm a.smooth V.contDiff_imFun
          (r := (⊤ : ℕ∞)) (p := (⊤ : ℕ∞)) (q := (⊤ : ℕ∞)) le_rfl le_rfl
        exact hre.add (S.contDiff.comp him)
      periodic := fun t ↦ by
        dsimp only
        rw [lieDerivForm_periodic V.contDiff_reFun V.periodic_reFun a.smooth a.periodic t,
          lieDerivForm_periodic V.contDiff_imFun V.periodic_imFun a.smooth a.periodic t] }
  map_add' a b := by
    apply CircleForm.ext; funext t
    have ha := a.smooth.differentiable (by simp) t
    have hb := b.smooth.differentiable (by simp) t
    change TauCeti.lieDerivForm V.reFun (a.toFun + b.toFun) t +
        Complex.I • TauCeti.lieDerivForm V.imFun (a.toFun + b.toFun) t =
      (TauCeti.lieDerivForm V.reFun a.toFun t +
        Complex.I • TauCeti.lieDerivForm V.imFun a.toFun t) +
      (TauCeti.lieDerivForm V.reFun b.toFun t +
        Complex.I • TauCeti.lieDerivForm V.imFun b.toFun t)
    rw [TauCeti.lieDerivForm_add ha hb, TauCeti.lieDerivForm_add ha hb, smul_add]; abel
  map_smul' c a := by
    apply CircleForm.ext; funext t
    have ha := a.smooth.differentiable (by simp)
    change TauCeti.lieDerivForm V.reFun (fun s ↦ c • a.toFun s) t +
        Complex.I • TauCeti.lieDerivForm V.imFun (fun s ↦ c • a.toFun s) t =
      c • (TauCeti.lieDerivForm V.reFun a.toFun t +
        Complex.I • TauCeti.lieDerivForm V.imFun a.toFun t)
    rw [lieDerivForm_smul_complex V.reFun c a.toFun ha t,
      lieDerivForm_smul_complex V.imFun c a.toFun ha t, smul_add, smul_comm c Complex.I]

/-- On real periodic vector fields, `circleLieDerivForm` agrees with `TauCeti.lieDerivForm`. -/
theorem circleLieDerivForm_ofReal {k : ℕ} (v : ℝ → ℝ) (hv_sm : ContDiff ℝ (⊤ : ℕ∞) v)
    (hv_per : Function.Periodic v (2 * Real.pi)) (a : CircleForm k) :
    (circleLieDerivForm (CircleVectorField.ofReal v hv_sm hv_per) a).toFun =
      TauCeti.lieDerivForm v a.toFun := by
  have hre : (CircleVectorField.ofReal v hv_sm hv_per).reFun = v :=
    funext fun _ ↦ Complex.ofReal_re _
  have him : (CircleVectorField.ofReal v hv_sm hv_per).imFun = 0 :=
    funext fun _ ↦ Complex.ofReal_im _
  funext t; simp [circleLieDerivForm, hre, him, ExteriorCalculus.lieDerivForm_zero_left]

/-- Degree-`0` Lie derivative formula: `(L_V g)(t) = V(t) g'(t)`. -/
@[simp] theorem coeff0_circleLieDerivForm (V : CircleVectorField) (a : CircleForm0) (t : ℝ) :
    coeff0 (circleLieDerivForm V a) t = V t * deriv (coeff0 a) t := by
  have hev : ∀ v : ℝ → ℝ, TauCeti.lieDerivForm v a.toFun t ![] =
      (v t : ℂ) * deriv (coeff0 a) t := by
    intro v
    rw [TauCeti.lieDerivForm_eq_curryLeft_extDeriv, curryLeft_apply_apply,
      extDeriv_apply (a.smooth.differentiable (by simp) t), Fin.sum_univ_one]
    have hvec : Matrix.vecCons (v t) (![] : Fin 0 → ℝ) = fun _ : Fin 1 ↦ v t := by
      ext i; fin_cases i; rfl
    have hrem : (0 : Fin 1).removeNth (fun _ : Fin 1 ↦ v t) = ![] :=
      Subsingleton.elim _ _
    simp only [Fin.val_zero, pow_zero, one_zsmul, hvec, hrem, _root_.fderiv_eq_smul_deriv,
      Complex.real_smul]; rfl
  dsimp only [coeff0, circleLieDerivForm, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    hev, smul_eq_mul]
  exact complex_re_add_I_im_mul (V t) (deriv (coeff0 a) t)

/-- Degree-`1` Lie derivative formula: `(L_V (f dt))(t) = (V f)'(t) dt`. -/
@[simp] theorem coeff1_circleLieDerivForm (V : CircleVectorField) (a : CircleForm1) (t : ℝ) :
    coeff1 (circleLieDerivForm V a) t = deriv (fun s ↦ V s * coeff1 a s) t := by
  have hev : ∀ v : ℝ → ℝ, TauCeti.lieDerivForm v a.toFun t (fun _ ↦ 1) =
      (v t : ℂ) * deriv (coeff1 a) t + ↑(deriv v t) * coeff1 a t := by
    intro v
    rw [TauCeti.lieDerivForm_apply]
    have h1 : fderiv ℝ a.toFun t (v t) (fun _ ↦ 1) = (v t : ℂ) * deriv (coeff1 a) t := by
      rw [← ContinuousLinearMap.apply_apply (𝕜 := ℝ) (f := fderiv ℝ a.toFun t) (v t)]
      have hfd : fderiv ℝ (coeff1 a) t (v t) = (v t : ℂ) * deriv (coeff1 a) t := by
        rw [_root_.fderiv_eq_smul_deriv, Complex.real_smul]
      rw [← hfd]
      exact (fderiv_continuousAlternatingMap_apply_const_apply
        (a.smooth.differentiable (by simp) t) (fun _ ↦ 1) (v t)).symm
    have h2 : ∑ i : Fin 1, a.toFun t (Function.update (fun _ ↦ (1 : ℝ)) i (fderiv ℝ v t 1)) =
        ↑(deriv v t) * coeff1 a t := by
      rw [Fin.sum_univ_one]
      have hupd : Function.update (fun _ : Fin 1 ↦ (1 : ℝ)) 0 (fderiv ℝ v t 1) =
          Function.update (fun _ : Fin 1 ↦ (1 : ℝ)) 0 (deriv v t • (1 : ℝ)) := by
        ext i; fin_cases i; simp [_root_.fderiv_eq_smul_deriv]
      have hupd1 : Function.update (fun _ : Fin 1 ↦ (1 : ℝ)) 0 (1 : ℝ) = fun _ ↦ (1 : ℝ) := by
        ext i; fin_cases i; simp
      rw [hupd, (a.toFun t).map_update_smul, hupd1, Complex.real_smul]; rfl
    rw [h1, h2]
  have hV := V.smooth.differentiable (by simp) t
  have ha := (contDiff_coeff1 a).differentiable (by simp) t
  dsimp only [coeff1, circleLieDerivForm, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    hev, smul_eq_mul]
  change (V.reFun t : ℂ) * deriv (coeff1 a) t + ↑(deriv V.reFun t) * coeff1 a t +
      Complex.I * ((V.imFun t : ℂ) * deriv (coeff1 a) t + ↑(deriv V.imFun t) * coeff1 a t) =
    deriv (fun s ↦ V s * coeff1 a s) t
  rw [show (fun s ↦ V s * coeff1 a s) = V.toFun * coeff1 a from rfl, deriv_mul hV ha,
    show V.reFun = Complex.reCLM ∘ V.toFun from rfl,
    show V.imFun = Complex.imCLM ∘ V.toFun from rfl,
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hV.hasDerivAt).deriv,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hV.hasDerivAt).deriv]
  calc ((V t).re : ℂ) * deriv (coeff1 a) t + ↑(deriv V t).re * coeff1 a t +
        Complex.I * (((V t).im : ℂ) * deriv (coeff1 a) t + ↑(deriv V t).im * coeff1 a t)
      = (((V t).re : ℂ) * deriv (coeff1 a) t +
          Complex.I * (((V t).im : ℂ) * deriv (coeff1 a) t)) +
        (↑(deriv V t).re * coeff1 a t + Complex.I * (↑(deriv V t).im * coeff1 a t)) := by ring
    _ = deriv V t * coeff1 a t + V t * deriv (coeff1 a) t := by
        rw [complex_re_add_I_im_mul (V t), complex_re_add_I_im_mul (deriv V t)]; ring

/-- Total Lie derivative `L_V : CircleForms →ₗ[ℂ] CircleForms`. -/
def circleLieDeriv (V : CircleVectorField) : CircleForms →ₗ[ℂ] CircleForms where
  toFun a := (circleLieDerivForm V a.1, circleLieDerivForm V a.2)
  map_add' _ _ := by apply Prod.ext <;> simp
  map_smul' _ _ := by apply Prod.ext <;> simp

@[simp] theorem circleLieDeriv_apply (V : CircleVectorField) (a : CircleForms) :
    circleLieDeriv V a = (circleLieDerivForm V a.1, circleLieDerivForm V a.2) := rfl

/-- **Cartan's magic formula** on `S¹`: `L_V = d ∘ ι_V + ι_V ∘ d`. -/
theorem circleLieDeriv_eq_cartan (V : CircleVectorField) :
    circleLieDeriv V = circleD ∘ₗ circleInterior V + circleInterior V ∘ₗ circleD := by
  apply LinearMap.ext; intro a; apply Prod.ext
  · apply circleForm0_ext_coeff0; funext t; simp
  · apply circleForm1_ext_coeff1; funext t
    simp only [LinearMap.add_apply, LinearMap.comp_apply, circleLieDeriv_apply,
      circleD_apply, circleInterior_apply, Prod.snd_add, add_zero,
      coeff1_circleLieDerivForm, coeff1_circleExtDeriv0]
    exact congrArg (fun f ↦ deriv f t) (funext fun s ↦ (coeff0_circleInterior0 V a.2 s).symm)

/-- **Commutativity of `d` and `L_V`** on `S¹`: `d ∘ L_V = L_V ∘ d`. -/
theorem circleD_comp_circleLieDeriv (V : CircleVectorField) :
    circleD ∘ₗ circleLieDeriv V = circleLieDeriv V ∘ₗ circleD := by
  apply LinearMap.ext; intro a; apply Prod.ext
  · simp
  · apply circleForm1_ext_coeff1; funext t
    simp only [LinearMap.comp_apply, circleD_apply, circleLieDeriv_apply,
      coeff1_circleExtDeriv0, coeff1_circleLieDerivForm]
    exact congrArg (fun f ↦ deriv f t) (funext fun s ↦ coeff0_circleLieDerivForm V a.1 s)

private lemma deriv_nested_lie1 {V W : CircleVectorField} {f : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t : ℝ) :
    deriv (fun s ↦ V s * deriv (fun u ↦ W u * f u) s) t =
      deriv V t * (deriv W t * f t + W t * deriv f t) +
        V t * (deriv (deriv W) t * f t + 2 * deriv W t * deriv f t + W t * deriv (deriv f) t) := by
  have hV := V.smooth.differentiable (by simp) t
  have hW := W.smooth.differentiable (by simp) t
  have hdW := (contDiff_infty_iff_deriv.mp W.smooth).2.differentiable (by simp) t
  have hfd := hf.differentiable (by simp) t
  have hdf := (contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) t
  have hinner : (fun u ↦ deriv (fun x ↦ W x * f x) u) =
      fun u ↦ deriv W u * f u + W u * deriv f u :=
    funext fun u ↦ deriv_mul (W.smooth.differentiable (by simp) u) (hf.differentiable (by simp) u)
  have hdiff_in : DifferentiableAt ℝ (fun u ↦ deriv (fun x ↦ W x * f x) u) t := by
    rw [hinner]; exact (hdW.mul hfd).add (hW.mul hdf)
  rw [show (fun s ↦ V s * deriv (fun u ↦ W u * f u) s) =
      V.toFun * fun u ↦ deriv (fun x ↦ W x * f x) u from rfl,
    deriv_mul hV hdiff_in, congrFun hinner t, hinner,
    show (fun u ↦ deriv W u * f u + W u * deriv f u) =
      (deriv W.toFun * f) + (W.toFun * deriv f) from rfl,
    deriv_add (hdW.mul hfd) (hW.mul hdf),
    deriv_mul hdW hfd, deriv_mul hW hdf]
  ring

section
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Lie-algebra representation property** of `circleLieDeriv`: `[L_V, L_W] = L_{[V, W]}`. -/
def circleLieDerivHom : CircleVectorField →ₗ⁅ℂ⁆ Module.End ℂ CircleForms where
  toFun := circleLieDeriv
  map_add' V W := by
    apply LinearMap.ext; intro a; apply Prod.ext
    · apply circleForm0_ext_coeff0; funext t; simp [add_mul]
    · apply circleForm1_ext_coeff1; funext t
      simp only [circleLieDeriv_apply, LinearMap.add_apply, Prod.snd_add, coeff1_add,
        coeff1_circleLieDerivForm, CircleVectorField.add_apply, add_mul]
      rw [show (fun s ↦ V.toFun s * coeff1 a.2 s + W.toFun s * coeff1 a.2 s) =
          V.toFun * coeff1 a.2 + W.toFun * coeff1 a.2 from rfl]
      exact deriv_add ((V.smooth.differentiable (by simp) t).mul
        ((contDiff_coeff1 a.2).differentiable (by simp) t))
        ((W.smooth.differentiable (by simp) t).mul
          ((contDiff_coeff1 a.2).differentiable (by simp) t))
  map_smul' c V := by
    apply LinearMap.ext; intro a; apply Prod.ext
    · apply circleForm0_ext_coeff0; funext t; simp [mul_assoc]
    · apply circleForm1_ext_coeff1; funext t
      simp only [circleLieDeriv_apply, LinearMap.smul_apply, Prod.smul_snd, RingHom.id_apply,
        coeff1_smul, coeff1_circleLieDerivForm, CircleVectorField.smul_apply, mul_assoc]
      rw [show (fun s ↦ c * (V.toFun s * coeff1 a.2 s)) =
          fun s ↦ c * (V.toFun * coeff1 a.2) s from rfl]
      exact deriv_const_mul c ((V.smooth.differentiable (by simp) t).mul
        ((contDiff_coeff1 a.2).differentiable (by simp) t))
  map_lie' {V W} := by
    rw [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    apply LinearMap.ext; intro a; apply Prod.ext
    · apply circleForm0_ext_coeff0; funext t
      have hdg := (contDiff_infty_iff_deriv.mp (contDiff_coeff0 a.1)).2.differentiable
        (by simp) t
      simp only [circleLieDeriv_apply, LinearMap.sub_apply, LinearMap.comp_apply, Prod.fst_sub,
        coeff0_sub, coeff0_circleLieDerivForm, CircleVectorField.bracket_apply]
      rw [show coeff0 (circleLieDerivForm W a.1) = fun s ↦ W s * deriv (coeff0 a.1) s from
          funext (coeff0_circleLieDerivForm W a.1),
        show coeff0 (circleLieDerivForm V a.1) = fun s ↦ V s * deriv (coeff0 a.1) s from
          funext (coeff0_circleLieDerivForm V a.1),
        show (fun s ↦ W s * deriv (coeff0 a.1) s) = W.toFun * deriv (coeff0 a.1) from rfl,
        deriv_mul (W.smooth.differentiable (by simp) t) hdg,
        show (fun s ↦ V s * deriv (coeff0 a.1) s) = V.toFun * deriv (coeff0 a.1) from rfl,
        deriv_mul (V.smooth.differentiable (by simp) t) hdg]; ring
    · apply circleForm1_ext_coeff1; funext t
      have hV := V.smooth.differentiable (by simp) t
      have hW := W.smooth.differentiable (by simp) t
      have hdV := (contDiff_infty_iff_deriv.mp V.smooth).2.differentiable (by simp) t
      have hdW := (contDiff_infty_iff_deriv.mp W.smooth).2.differentiable (by simp) t
      have hf := (contDiff_coeff1 a.2).differentiable (by simp) t
      simp only [circleLieDeriv_apply, LinearMap.sub_apply, LinearMap.comp_apply, Prod.snd_sub,
        coeff1_sub, coeff1_circleLieDerivForm, CircleVectorField.bracket_apply]
      change deriv (fun s ↦ (V s * deriv W s - W s * deriv V s) * coeff1 a.2 s) t =
        deriv (fun s ↦ V s * deriv (fun u ↦ W u * coeff1 a.2 u) s) t -
          deriv (fun s ↦ W s * deriv (fun u ↦ V u * coeff1 a.2 u) s) t
      have hbr : HasDerivAt (fun s ↦ (V s * deriv W s - W s * deriv V s) * coeff1 a.2 s)
          ((deriv V t * deriv W t + V t * deriv (deriv W) t -
            (deriv W t * deriv V t + W t * deriv (deriv V) t)) * coeff1 a.2 t +
            (V t * deriv W t - W t * deriv V t) * deriv (coeff1 a.2) t) t :=
        ((hV.hasDerivAt.mul hdW.hasDerivAt).sub
          (hW.hasDerivAt.mul hdV.hasDerivAt)).mul hf.hasDerivAt
      rw [deriv_nested_lie1 (contDiff_coeff1 a.2) t, deriv_nested_lie1 (contDiff_coeff1 a.2) t,
        hbr.deriv]; ring

@[simp] theorem circleLieDerivHom_apply (V : CircleVectorField) :
    circleLieDerivHom V = circleLieDeriv V := rfl

/-- Commutator identity `L_{[V, W]} = L_V ∘ L_W - L_W ∘ L_V` on `CircleForms`. -/
theorem circleLieDeriv_bracket (V W : CircleVectorField) :
    circleLieDeriv ⁅V, W⁆ =
      circleLieDeriv V ∘ₗ circleLieDeriv W - circleLieDeriv W ∘ₗ circleLieDeriv V := by
  have h := circleLieDerivHom.map_lie (x := V) (y := W)
  rw [circleLieDerivHom_apply, circleLieDerivHom_apply, circleLieDerivHom_apply,
    LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp, Module.End.mul_eq_comp] at h
  exact h

end

end Papers.arxiv_2406_17922.Circle

end
