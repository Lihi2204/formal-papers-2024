module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bielli, Christian Ferko, Liam
   Smith, Gabriele Tartaglino-Mazzucchelli, "T-Duality and $T \overline{T}$-like Deformations of
   Sigma Models", arXiv:2407.11636 (v2), https://arxiv.org/abs/2407.11636. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.MaurerCartan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
public import TauCeti.Geometry.Lie.Exponential.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField

/-!
# Worldsheet Lightcone Calculus and Auxiliary Field Sigma Model

Formalization of the first half of Section III of Bielli, Ferko, Smith, and
Tartaglino-Mazzucchelli (`arXiv:2407.11636v2`, `arxiv_v2.tex`),
verified under standard Lean axioms:

1. **Lightcone calculus & invariant trace**: `lcDerivPlus`, `lcDerivMinus`, mixed partials,
   `maurerCartanCurvature_lcPlus_lcMinus`, `etaLC`, and `IsInvariantTrace` (`trBilin_lie_assoc`).
2. **PCM & AFSM Lagrangians and EOMs**: `pcmLagrangian`, `afsmLagrangian`, auxiliary EOM, PCM
   recovery at `E = 0`, group variation `hasDerivAt_pullbackMaurerCartan_mulInvariantExp`, and
   `afsm_action_variation_eq_zero_iff_eom`.

Source: `arxiv_v2.tex:826-862` (`\label{secIII}`, Eqs. (7)--(9): `\label{PCM-action}`).
-/

public section
noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff GroupLieAlgebra Manifold Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2407_11636

/-! ### 1. Worldsheet Lightcone Calculus and Lie Algebra Invariant Trace -/

section LightconeCalculus

/-- Lightcone frame vector $\partial_+ = \partial_\tau + \partial_\sigma$ on `ℝ × ℝ`. -/
def lcPlusVec : ℝ × ℝ := (1, 1)
/-- Lightcone frame vector $\partial_- = \partial_\tau - \partial_\sigma$ on `ℝ × ℝ`. -/
def lcMinusVec : ℝ × ℝ := (1, -1)
/-- Definitional formula for `lcPlusVec`. -/
theorem lcPlusVec_def : lcPlusVec = (1, 1) := by rw [lcPlusVec]
/-- Definitional formula for `lcMinusVec`. -/
theorem lcMinusVec_def : lcMinusVec = (1, -1) := by rw [lcMinusVec]
/-- First coordinate of `lcPlusVec`. -/
@[simp, grind =] theorem lcPlusVec_fst : lcPlusVec.1 = 1 := by rw [lcPlusVec_def]
/-- Second coordinate of `lcPlusVec`. -/
@[simp, grind =] theorem lcPlusVec_snd : lcPlusVec.2 = 1 := by rw [lcPlusVec_def]
/-- First coordinate of `lcMinusVec`. -/
@[simp, grind =] theorem lcMinusVec_fst : lcMinusVec.1 = 1 := by rw [lcMinusVec_def]
/-- Second coordinate of `lcMinusVec`. -/
@[simp, grind =] theorem lcMinusVec_snd : lcMinusVec.2 = -1 := by rw [lcMinusVec_def]

/-- Lightcone directional derivative $\partial_+ f(x) = Df(x)(1, 1)$. -/
def lcDerivPlus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (x : ℝ × ℝ) : F := fderiv ℝ f x lcPlusVec
/-- Lightcone directional derivative $\partial_- f(x) = Df(x)(1, -1)$. -/
def lcDerivMinus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (x : ℝ × ℝ) : F := fderiv ℝ f x lcMinusVec
/-- Definitional formula for `lcDerivPlus`. -/
theorem lcDerivPlus_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (x : ℝ × ℝ) : lcDerivPlus f x = fderiv ℝ f x lcPlusVec := by rw [lcDerivPlus]
/-- Definitional formula for `lcDerivMinus`. -/
theorem lcDerivMinus_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (x : ℝ × ℝ) :
    lcDerivMinus f x = fderiv ℝ f x lcMinusVec := by rw [lcDerivMinus]

/-- Mixed lightcone derivatives commute at any $C^2$ point. -/
theorem lcDerivPlus_lcDerivMinus_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {x : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f x) :
    lcDerivPlus (lcDerivMinus f) x = lcDerivMinus (lcDerivPlus f) x := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdir (u : ℝ × ℝ) :
      fderiv ℝ (fun y ↦ fderiv ℝ f y u) x = (fderiv ℝ (fderiv ℝ f) x).flip u := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      (hD.hasFDerivAt.clm_apply (hasFDerivAt_const (x := x) u)).fderiv
  rw [lcDerivPlus_def, lcDerivMinus_def]
  change fderiv ℝ (fun y ↦ fderiv ℝ f y lcMinusVec) x lcPlusVec =
    fderiv ℝ (fun y ↦ fderiv ℝ f y lcPlusVec) x lcMinusVec
  rw [hdir lcMinusVec, hdir lcPlusVec]; exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- Lightcone `+` component of a 1-form on `ℝ × ℝ`. -/
def lcPlusComp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) F 1) (x : ℝ × ℝ) : F := A.1 x ![lcPlusVec]
/-- Lightcone `-` component of a 1-form on `ℝ × ℝ`. -/
def lcMinusComp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) F 1) (x : ℝ × ℝ) : F := A.1 x ![lcMinusVec]
/-- Definitional formula for `lcPlusComp`. -/
theorem lcPlusComp_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) F 1) (x : ℝ × ℝ) :
    lcPlusComp A x = A.1 x ![lcPlusVec] := by rw [lcPlusComp]
/-- Definitional formula for `lcMinusComp`. -/
theorem lcMinusComp_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) F 1) (x : ℝ × ℝ) :
    lcMinusComp A x = A.1 x ![lcMinusVec] := by rw [lcMinusComp]

/-- Smoothness of evaluating a smooth `1`-form on `ℝ × ℝ` at a constant tangent vector. -/
theorem contDiff_smoothForm_apply_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) F 1) (u : ℝ × ℝ) :
    ContDiff ℝ ∞ (fun x ↦ A.1 x ![u]) := by
  rw [contDiff_iff_contDiffAt]; intro x₀
  have hc := A.isSmoothForm.contDiffWithinAt_inChartAt_self x₀
  rw [show range (𝓘(ℝ, ℝ × ℝ) : ℝ × ℝ → ℝ × ℝ) = univ by simp, contDiffWithinAt_univ] at hc
  have heq : TauCeti.RoughForm.inChartAt (I := 𝓘(ℝ, ℝ × ℝ)) A.1 x₀ = A.1 := by
    ext y v; rw [TauCeti.RoughForm.inChartAt_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id,
      mfderivWithin_univ, mfderiv_id]; rfl
  rw [heq, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] at hc
  exact (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) F ![u]).contDiff.contDiffAt.comp x₀ hc

/-- Smoothness of `lcPlusComp A`. -/
theorem contDiff_lcPlusComp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) F 1) : ContDiff ℝ ∞ (lcPlusComp A) :=
  (show lcPlusComp A = fun x ↦ A.1 x ![lcPlusVec] from funext (lcPlusComp_def A)) ▸
    contDiff_smoothForm_apply_const A lcPlusVec
/-- Smoothness of `lcMinusComp A`. -/
theorem contDiff_lcMinusComp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) F 1) : ContDiff ℝ ∞ (lcMinusComp A) :=
  (show lcMinusComp A = fun x ↦ A.1 x ![lcMinusVec] from funext (lcMinusComp_def A)) ▸
    contDiff_smoothForm_apply_const A lcMinusVec

/-- Lightcone evaluation of the Maurer--Cartan curvature 2-form on `ℝ × ℝ`. -/
theorem maurerCartanCurvature_lcPlus_lcMinus
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (A : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (GroupLieAlgebra I G) 1) (x : ℝ × ℝ) :
    (GroupLieAlgebra.maurerCartanCurvature I G A).1 x ![lcPlusVec, lcMinusVec] =
      lcDerivPlus (lcMinusComp A) x - lcDerivMinus (lcPlusComp A) x +
        ⁅lcPlusComp A x, lcMinusComp A x⁆ := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  let V : (y : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) y := fun _ ↦ lcPlusVec
  let W : (y : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) y := fun _ ↦ lcMinusVec
  have hmd (u : ℝ × ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent (fun y : ℝ × ℝ ↦
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm (y, u) :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) x :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const
      𝓘(ℝ, ℝ × ℝ) u ∞).mdifferentiable (by simp) x
  have hbr : VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) V W x = 0 := by
    refine (congrFun (VectorField.mlieBracket_eq_lieBracket (𝕜 := ℝ) (F := ℝ × ℝ)
      (V := V) (W := W)) x).trans ?_
    change fderiv ℝ (fun _ : ℝ × ℝ ↦ lcMinusVec) x lcPlusVec -
      fderiv ℝ (fun _ : ℝ × ℝ ↦ lcPlusVec) x lcMinusVec = 0; simp
  have hd := TauCeti.mextDeriv_apply_one (V := V) (W := W) (A.mdifferentiableAt x)
    (hmd lcPlusVec) (hmd lcMinusVec)
  rw [hbr, (A.1 x).map_coord_zero (0 : Fin 1) rfl, sub_zero,
    show (fun y ↦ A.1 y ![W y]) = lcMinusComp A from funext fun y ↦ (lcMinusComp_def A y).symm,
    show (fun y ↦ A.1 y ![V y]) = lcPlusComp A from funext fun y ↦ (lcPlusComp_def A y).symm,
    mvfderiv_eq_fderiv, mvfderiv_eq_fderiv] at hd
  rw [GroupLieAlgebra.maurerCartanCurvature_apply A x (V x) (W x), hd]
  change (fderiv ℝ (lcMinusComp A) x lcPlusVec - fderiv ℝ (lcPlusComp A) x lcMinusVec) +
      ⁅A.1 x ![lcPlusVec], A.1 x ![lcMinusVec]⁆ = _
  rw [lcDerivPlus_def, lcDerivMinus_def, lcPlusComp_def, lcMinusComp_def]

/-- Bilinear evaluation of the 2D Minkowski metric `ds² = -dτ² + dσ²` on `ℝ × ℝ`. -/
def lcMetricBilin (u v : ℝ × ℝ) : ℝ := -u.1 * v.1 + u.2 * v.2
/-- Definitional formula for `lcMetricBilin`. -/
theorem lcMetricBilin_def (u v : ℝ × ℝ) : lcMetricBilin u v = -u.1 * v.1 + u.2 * v.2 := by
  rw [lcMetricBilin]
/-- Worldsheet Minkowski metric in lightcone frame `(lcPlusVec, lcMinusVec)`. -/
def etaLC : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  lcMetricBilin (if i = 0 then lcPlusVec else lcMinusVec)
    (if j = 0 then lcPlusVec else lcMinusVec)
/-- Inverse lightcone metric `η^{+-} = η^{-+} = -1/2`. -/
def etaLCInv : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -(1 / 2 : ℝ); -(1 / 2 : ℝ), (0 : ℝ)]
/-- Definitional formula for `etaLC`. -/
theorem etaLC_def : etaLC = Matrix.of fun i j ↦ lcMetricBilin
    (if i = 0 then lcPlusVec else lcMinusVec) (if j = 0 then lcPlusVec else lcMinusVec) := by
  rw [etaLC]
/-- Definitional formula for `etaLCInv`. -/
theorem etaLCInv_def : etaLCInv = !![(0 : ℝ), -(1 / 2 : ℝ); -(1 / 2 : ℝ), (0 : ℝ)] := by
  rw [etaLCInv]
/-- `(+, +)` component `η_{++} = 0`. -/
@[simp, grind =] theorem etaLC_zero_zero : etaLC 0 0 = 0 := by simp [etaLC_def, lcMetricBilin_def]
/-- `(+, -)` component `η_{+-} = -2`. -/
@[simp, grind =] theorem etaLC_zero_one : etaLC 0 1 = -2 := by
  simp [etaLC_def, lcMetricBilin_def]; norm_num
/-- `(-, +)` component `η_{-+} = -2`. -/
@[simp, grind =] theorem etaLC_one_zero : etaLC 1 0 = -2 := by
  simp [etaLC_def, lcMetricBilin_def]; norm_num
/-- `(-, -)` component `η_{--} = 0`. -/
@[simp, grind =] theorem etaLC_one_one : etaLC 1 1 = 0 := by simp [etaLC_def, lcMetricBilin_def]
/-- Matrix product `etaLC * etaLCInv = 1`. -/
@[simp, grind =] theorem etaLC_mul_etaLCInv : etaLC * etaLCInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, etaLCInv_def]
/-- Matrix product `etaLCInv * etaLC = 1`. -/
@[simp, grind =] theorem etaLCInv_mul_etaLC : etaLCInv * etaLC = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, etaLCInv_def]
/-- The inverse of `etaLC` is `etaLCInv`. -/
@[simp, grind =] theorem inv_etaLC : etaLC⁻¹ = etaLCInv :=
  Matrix.inv_eq_right_inv etaLC_mul_etaLCInv

/-- Symmetric, adjoint-invariant, nondegenerate bilinear trace on `GroupLieAlgebra I G`. -/
class IsInvariantTrace {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (trBilin : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ) : Prop where
  /-- Symmetry of the bilinear pairing. -/
  symm : ∀ X Y : GroupLieAlgebra I G, trBilin X Y = trBilin Y X
  /-- Invariance under the group adjoint action. -/
  adjoint_invariant : ∀ (g : G) (X Y : GroupLieAlgebra I G),
    trBilin (TauCeti.Lie.adjointContinuousLinearMap (I := I) g X)
      (TauCeti.Lie.adjointContinuousLinearMap (I := I) g Y) = trBilin X Y
  /-- Nondegeneracy of the bilinear pairing. -/
  nondegenerate : trBilin.toBilinForm.Nondegenerate

section InvariantTraceAPI

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {trBilin : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ}

local notation "gAlg" => GroupLieAlgebra I G

/-- Characterization of `IsInvariantTrace`. -/
@[simp, grind =] theorem isInvariantTrace_iff :
    IsInvariantTrace I G trBilin ↔ (∀ X Y : gAlg, trBilin X Y = trBilin Y X) ∧
      (∀ (g : G) (X Y : gAlg), trBilin (TauCeti.Lie.adjointContinuousLinearMap (I := I) g X)
        (TauCeti.Lie.adjointContinuousLinearMap (I := I) g Y) = trBilin X Y) ∧
      trBilin.toBilinForm.Nondegenerate :=
  ⟨fun h ↦ ⟨h.symm, h.adjoint_invariant, h.nondegenerate⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
/-- Symmetry of an invariant trace. -/
theorem trBilin_symm [IsInvariantTrace I G trBilin] (X Y : gAlg) :
    trBilin X Y = trBilin Y X := IsInvariantTrace.symm X Y
/-- Adjoint invariance of an invariant trace. -/
theorem trBilin_adjoint [IsInvariantTrace I G trBilin] (g : G) (X Y : gAlg) :
    trBilin (TauCeti.Lie.adjointContinuousLinearMap (I := I) g X)
      (TauCeti.Lie.adjointContinuousLinearMap (I := I) g Y) = trBilin X Y :=
  IsInvariantTrace.adjoint_invariant g X Y
/-- Left-separating nondegeneracy of an invariant trace. -/
theorem trBilin_eq_zero_of_forall_right [IsInvariantTrace I G trBilin] {X : gAlg}
    (h : ∀ Y : gAlg, trBilin X Y = 0) : X = 0 :=
  (IsInvariantTrace.nondegenerate (I := I) (G := G) (trBilin := trBilin)).1 X h
/-- Right-separating nondegeneracy of an invariant trace. -/
theorem trBilin_eq_zero_of_forall_left [IsInvariantTrace I G trBilin] {Y : gAlg}
    (h : ∀ X : gAlg, trBilin X Y = 0) : Y = 0 :=
  trBilin_eq_zero_of_forall_right (I := I) (G := G) (trBilin := trBilin) fun X ↦
    (trBilin_symm Y X).trans (h X)

/-- Associativity of an invariant trace with the Lie bracket: `tr([X, Y], Z) = tr(X, [Y, Z])`. -/
theorem trBilin_lie_assoc [IsInvariantTrace I G trBilin] (X Y Z : gAlg) :
    trBilin ⁅X, Y⁆ Z = trBilin X ⁅Y, Z⁆ := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  have hinv := TauCeti.Lie.lieInvariant_of_adjoint_invariant
    (I := I) (G := G) (b := trBilin) IsInvariantTrace.adjoint_invariant Y X Z
  simp only [ContinuousLinearMap.toBilinForm_apply] at hinv
  rw [← lie_skew Y X, map_neg, neg_apply] at hinv; linarith

/-- Self-pairing with an adjoint bracket vanishes: `tr(Y, [X, Y]) = 0`. -/
theorem trBilin_lie_self_right [IsInvariantTrace I G trBilin] (X Y : gAlg) :
    trBilin Y ⁅X, Y⁆ = 0 := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  have h1 := (trBilin_lie_assoc (trBilin := trBilin) Y X Y).symm
  have h2 : trBilin ⁅Y, X⁆ Y = -trBilin ⁅X, Y⁆ Y := by rw [← lie_skew Y X, map_neg, neg_apply]
  rw [trBilin_symm Y ⁅X, Y⁆] at h1 ⊢; linarith

end InvariantTraceAPI

section LightconeDerivAPI

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linearity of `lcDerivPlus` under addition. -/
theorem lcDerivPlus_add {f g : ℝ × ℝ → F} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    lcDerivPlus (fun y ↦ f y + g y) x = lcDerivPlus f x + lcDerivPlus g x := by
  rw [lcDerivPlus_def, lcDerivPlus_def, lcDerivPlus_def, fderiv_fun_add hf hg, add_apply]
/-- Linearity of `lcDerivPlus` under subtraction. -/
theorem lcDerivPlus_sub {f g : ℝ × ℝ → F} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    lcDerivPlus (fun y ↦ f y - g y) x = lcDerivPlus f x - lcDerivPlus g x := by
  rw [lcDerivPlus_def, lcDerivPlus_def, lcDerivPlus_def, fderiv_fun_sub hf hg, sub_apply]
/-- Linearity of `lcDerivPlus` under scalar multiplication. -/
theorem lcDerivPlus_smul (c : ℝ) {f : ℝ × ℝ → F} {x : ℝ × ℝ} (hf : DifferentiableAt ℝ f x) :
    lcDerivPlus (fun y ↦ c • f y) x = c • lcDerivPlus f x := by
  rw [lcDerivPlus_def, lcDerivPlus_def, show (fun y ↦ c • f y) = c • f from rfl,
    (hf.hasFDerivAt.const_smul c).fderiv, smul_apply]
/-- `lcDerivPlus` of a constant function vanishes. -/
@[simp] theorem lcDerivPlus_const (c : F) (x : ℝ × ℝ) : lcDerivPlus (fun _ ↦ c) x = 0 := by
  rw [lcDerivPlus_def, fderiv_const_apply, zero_apply]
/-- Linearity of `lcDerivMinus` under addition. -/
theorem lcDerivMinus_add {f g : ℝ × ℝ → F} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    lcDerivMinus (fun y ↦ f y + g y) x = lcDerivMinus f x + lcDerivMinus g x := by
  rw [lcDerivMinus_def, lcDerivMinus_def, lcDerivMinus_def, fderiv_fun_add hf hg, add_apply]
/-- Linearity of `lcDerivMinus` under subtraction. -/
theorem lcDerivMinus_sub {f g : ℝ × ℝ → F} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    lcDerivMinus (fun y ↦ f y - g y) x = lcDerivMinus f x - lcDerivMinus g x := by
  rw [lcDerivMinus_def, lcDerivMinus_def, lcDerivMinus_def, fderiv_fun_sub hf hg, sub_apply]
/-- Linearity of `lcDerivMinus` under scalar multiplication. -/
theorem lcDerivMinus_smul (c : ℝ) {f : ℝ × ℝ → F} {x : ℝ × ℝ} (hf : DifferentiableAt ℝ f x) :
    lcDerivMinus (fun y ↦ c • f y) x = c • lcDerivMinus f x := by
  rw [lcDerivMinus_def, lcDerivMinus_def, show (fun y ↦ c • f y) = c • f from rfl,
    (hf.hasFDerivAt.const_smul c).fderiv, smul_apply]
/-- `lcDerivMinus` of a constant function vanishes. -/
@[simp] theorem lcDerivMinus_const (c : F) (x : ℝ × ℝ) : lcDerivMinus (fun _ ↦ c) x = 0 := by
  rw [lcDerivMinus_def, fderiv_const_apply, zero_apply]

/-- Product rule for `lcDerivPlus` across a continuous bilinear pairing `B`. -/
theorem lcDerivPlus_bilin {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : ℝ × ℝ → F₁} {g : ℝ × ℝ → F₂} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    lcDerivPlus (fun y ↦ B (f y) (g y)) x =
      B (lcDerivPlus f x) (g x) + B (f x) (lcDerivPlus g x) := by
  rw [lcDerivPlus_def, (ContinuousLinearMap.hasFDerivAt_of_bilinear B hf.hasFDerivAt
    hg.hasFDerivAt).fderiv, lcDerivPlus_def, lcDerivPlus_def, add_apply, add_comm]; rfl

/-- Product rule for `lcDerivMinus` across a continuous bilinear pairing `B`. -/
theorem lcDerivMinus_bilin {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : ℝ × ℝ → F₁} {g : ℝ × ℝ → F₂} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    lcDerivMinus (fun y ↦ B (f y) (g y)) x =
      B (lcDerivMinus f x) (g x) + B (f x) (lcDerivMinus g x) := by
  rw [lcDerivMinus_def, (ContinuousLinearMap.hasFDerivAt_of_bilinear B hf.hasFDerivAt
    hg.hasFDerivAt).fderiv, lcDerivMinus_def, lcDerivMinus_def, add_apply, add_comm]; rfl

private lemma deriv_fst_slice {f : ℝ × ℝ → F} {t s : ℝ} (hf : DifferentiableAt ℝ f (t, s)) :
    deriv (fun τ ↦ f (τ, s)) t = fderiv ℝ f (t, s) (1, 0) := by
  simpa only [Function.comp_def, ContinuousLinearMap.inl_apply] using
    (hf.hasFDerivAt.comp_hasDerivAt t (hasFDerivAt_prodMk_left t s).hasDerivAt).deriv

private lemma deriv_snd_slice {f : ℝ × ℝ → F} {t s : ℝ} (hf : DifferentiableAt ℝ f (t, s)) :
    deriv (fun σ ↦ f (t, σ)) s = fderiv ℝ f (t, s) (0, 1) := by
  simpa only [Function.comp_def, ContinuousLinearMap.inr_apply] using
    (hf.hasFDerivAt.comp_hasDerivAt s (hasFDerivAt_prodMk_right t s).hasDerivAt).deriv

/-- Coordinate decomposition `∂_+ f(t, s) = ∂_t f(t, s) + ∂_s f(t, s)`. -/
theorem lcDerivPlus_eq_add_partials {f : ℝ × ℝ → F} {t s : ℝ} (hf : DifferentiableAt ℝ f (t, s)) :
    lcDerivPlus f (t, s) = deriv (fun τ ↦ f (τ, s)) t + deriv (fun σ ↦ f (t, σ)) s := by
  rw [lcDerivPlus_def, lcPlusVec_def, deriv_fst_slice hf, deriv_snd_slice hf,
    show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) from by ext <;> norm_num, map_add]

/-- Coordinate decomposition `∂_- f(t, s) = ∂_t f(t, s) - ∂_s f(t, s)`. -/
theorem lcDerivMinus_eq_sub_partials {f : ℝ × ℝ → F} {t s : ℝ}
    (hf : DifferentiableAt ℝ f (t, s)) :
    lcDerivMinus f (t, s) = deriv (fun τ ↦ f (τ, s)) t - deriv (fun σ ↦ f (t, σ)) s := by
  rw [lcDerivMinus_def, lcMinusVec_def, deriv_fst_slice hf, deriv_snd_slice hf,
    show ((1 : ℝ), (-1 : ℝ)) = (1, 0) - (0, 1) from by ext <;> norm_num, map_sub]

private lemma integral_lc_eq_zero {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hba : ∀ s ∈ Icc c d, f (a, s) = 0 ∧ f (b, s) = 0)
    (hdc : ∀ t ∈ Icc a b, f (t, c) = 0 ∧ f (t, d) = 0) (s : ℝ) {g : ℝ × ℝ → ℝ}
    (hg : ∀ z, g z = deriv (fun τ ↦ f (τ, z.2)) z.1 + s * deriv (fun σ ↦ f (z.1, σ)) z.2) :
    (∫ z in Icc a b ×ˢ Icc c d, g z) = 0 := by
  have hdt : Continuous fun z : ℝ × ℝ ↦ deriv (fun τ ↦ f (τ, z.2)) z.1 := by
    rw [show (fun z : ℝ × ℝ ↦ deriv (fun τ ↦ f (τ, z.2)) z.1) = fun z ↦ fderiv ℝ f z (1, 0)
      from funext fun z ↦ deriv_fst_slice (hf.differentiable one_ne_zero z)]
    exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hds : Continuous fun z : ℝ × ℝ ↦ deriv (fun σ ↦ f (z.1, σ)) z.2 := by
    rw [show (fun z : ℝ × ℝ ↦ deriv (fun σ ↦ f (z.1, σ)) z.2) = fun z ↦ fderiv ℝ f z (0, 1)
      from funext fun z ↦ deriv_snd_slice (hf.differentiable one_ne_zero z)]
    exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hK : IsCompact (Icc a b ×ˢ Icc c d) :=
    (isCompact_Icc : IsCompact (Icc a b)).prod (isCompact_Icc : IsCompact (Icc c d))
  have hdt_int : IntegrableOn (fun z : ℝ × ℝ ↦ deriv (fun τ ↦ f (τ, z.2)) z.1)
      (Icc a b ×ˢ Icc c d) volume := hdt.continuousOn.integrableOn_compact hK
  have hds_int : IntegrableOn (fun z : ℝ × ℝ ↦ deriv (fun σ ↦ f (z.1, σ)) z.2)
      (Icc a b ×ˢ Icc c d) volume := hds.continuousOn.integrableOn_compact hK
  have hp1 : (∫ z in Icc a b ×ˢ Icc c d, deriv (fun τ ↦ f (τ, z.2)) z.1) = 0 := by
    have hsw : IntegrableOn (fun z : ℝ × ℝ ↦ deriv (fun τ ↦ f (τ, z.1)) z.2)
        (Icc c d ×ˢ Icc a b) volume :=
      (hdt.comp continuous_swap).continuousOn.integrableOn_compact
        ((isCompact_Icc : IsCompact (Icc c d)).prod (isCompact_Icc : IsCompact (Icc a b)))
    rw [Measure.volume_eq_prod] at hsw ⊢
    rw [← setIntegral_prod_swap (Icc a b) (Icc c d) _]; dsimp only [Prod.swap]
    rw [setIntegral_prod _ hsw]
    simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
      have hd1 : ∀ τ ∈ uIcc a b,
          HasDerivAt (fun e ↦ f (e, u)) (deriv (fun e ↦ f (e, u)) τ) τ := fun τ _ ↦
        ((hf.differentiable one_ne_zero (τ, u)).hasFDerivAt.comp_hasDerivAt τ
          (hasFDerivAt_prodMk_left τ u).hasDerivAt).differentiableAt.hasDerivAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
          ((hdt.comp (continuous_id.prodMk continuous_const)).continuousOn.intervalIntegrable),
        (hba u (Ioc_subset_Icc_self hu)).1, (hba u (Ioc_subset_Icc_self hu)).2, sub_self]
  have hp2 : (∫ z in Icc a b ×ˢ Icc c d, deriv (fun σ ↦ f (z.1, σ)) z.2) = 0 := by
    rw [Measure.volume_eq_prod] at hds_int ⊢; rw [setIntegral_prod _ hds_int]
    simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      have hd2 : ∀ σ ∈ uIcc c d,
          HasDerivAt (fun e ↦ f (t, e)) (deriv (fun e ↦ f (t, e)) σ) σ := fun σ _ ↦
        ((hf.differentiable one_ne_zero (t, σ)).hasFDerivAt.comp_hasDerivAt σ
          (hasFDerivAt_prodMk_right t σ).hasDerivAt).differentiableAt.hasDerivAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
          ((hds.comp (continuous_const.prodMk continuous_id)).continuousOn.intervalIntegrable),
        (hdc t (Ioc_subset_Icc_self ht)).1, (hdc t (Ioc_subset_Icc_self ht)).2, sub_self]
  simp_rw [hg]; rw [integral_add hdt_int (hds_int.const_mul s), integral_const_mul, hp1, hp2,
    mul_zero, add_zero]

/-- Integral of `lcDerivPlus f` over `[a, b] × [c, d]` vanishes if `f` vanishes on boundary. -/
theorem integral_lcDerivPlus_eq_zero {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hba : ∀ s ∈ Icc c d, f (a, s) = 0 ∧ f (b, s) = 0)
    (hdc : ∀ t ∈ Icc a b, f (t, c) = 0 ∧ f (t, d) = 0) :
    (∫ z in Icc a b ×ˢ Icc c d, lcDerivPlus f z) = 0 :=
  integral_lc_eq_zero hf hab hcd hba hdc 1 fun z ↦ by
    rw [lcDerivPlus_eq_add_partials (hf.differentiable one_ne_zero z), one_mul]
/-- Integral of `lcDerivMinus f` over `[a, b] × [c, d]` vanishes if `f` vanishes on boundary. -/
theorem integral_lcDerivMinus_eq_zero {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hba : ∀ s ∈ Icc c d, f (a, s) = 0 ∧ f (b, s) = 0)
    (hdc : ∀ t ∈ Icc a b, f (t, c) = 0 ∧ f (t, d) = 0) :
    (∫ z in Icc a b ×ˢ Icc c d, lcDerivMinus f z) = 0 :=
  integral_lc_eq_zero hf hab hcd hba hdc (-1) fun z ↦ by
    rw [lcDerivMinus_eq_sub_partials (hf.differentiable one_ne_zero z)]; ring

end LightconeDerivAPI

end LightconeCalculus

/-! ### 2. Principal Chiral Model and Auxiliary Field Sigma Model -/

section AFSMDefs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

local notation "gAlg" => GroupLieAlgebra I G
local notation "TrB" => GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ

/-- Undeformed Principal Chiral Model (PCM) Lagrangian `-(1/2) tr(j_+ j_-)`. -/
def pcmLagrangian (trBilin : TrB) (jp jm : gAlg) : ℝ := -(1 / 2 : ℝ) * trBilin jp jm
/-- Definitional formula for `pcmLagrangian`. -/
theorem pcmLagrangian_def (trBilin : TrB) (jp jm : gAlg) :
    pcmLagrangian trBilin jp jm = -(1 / 2 : ℝ) * trBilin jp jm := by rw [pcmLagrangian]
/-- Quartic invariant `ν = tr(v_+ v_+) tr(v_- v_-)` entering the AFSM interaction `E(ν)`. -/
def afsmNu (trBilin : TrB) (vp vm : gAlg) : ℝ := trBilin vp vp * trBilin vm vm
/-- Definitional formula for `afsmNu`. -/
theorem afsmNu_def (trBilin : TrB) (vp vm : gAlg) :
    afsmNu trBilin vp vm = trBilin vp vp * trBilin vm vm := by rw [afsmNu]
/-- Auxiliary Field Sigma Model (AFSM) Lagrangian `L_PCM^E`. -/
def afsmLagrangian (trBilin : TrB) (Efn : ℝ → ℝ) (vp vm jp jm : gAlg) : ℝ :=
  trBilin ((1 / 2 : ℝ) • jp) jm + trBilin vp vm + trBilin jp vm + trBilin jm vp +
    Efn (afsmNu trBilin vp vm)
/-- Definitional formula for `afsmLagrangian`. -/
theorem afsmLagrangian_def (trBilin : TrB) (Efn : ℝ → ℝ) (vp vm jp jm : gAlg) :
    afsmLagrangian trBilin Efn vp vm jp jm =
      trBilin ((1 / 2 : ℝ) • jp) jm + trBilin vp vm + trBilin jp vm + trBilin jm vp +
        Efn (afsmNu trBilin vp vm) := by rw [afsmLagrangian]
/-- Deformed lightcone `+` current `𝔍_+ = -(j_+ + 2 v_+)`. -/
def afsmCurrentPlus (jp vp : gAlg) : gAlg := -(jp + (2 : ℝ) • vp)
/-- Deformed lightcone `-` current `𝔍_- = -(j_- + 2 v_-)`. -/
def afsmCurrentMinus (jm vm : gAlg) : gAlg := -(jm + (2 : ℝ) • vm)
/-- Definitional formula for `afsmCurrentPlus`. -/
theorem afsmCurrentPlus_def (jp vp : gAlg) :
    afsmCurrentPlus jp vp = -(jp + (2 : ℝ) • vp) := by rw [afsmCurrentPlus]
/-- Definitional formula for `afsmCurrentMinus`. -/
theorem afsmCurrentMinus_def (jm vm : gAlg) :
    afsmCurrentMinus jm vm = -(jm + (2 : ℝ) • vm) := by rw [afsmCurrentMinus]

end AFSMDefs

private def lieToModel {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type*)
    [TopologicalSpace G] [ChartedSpace H G] [Group G] : GroupLieAlgebra I G ≃L[ℝ] E where
  toFun v := v; invFun v := v; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := continuous_id; continuous_invFun := continuous_id

private lemma withLieInsts {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {P : Prop}
    (h : [CompleteSpace E] → [LieGroup I (minSmoothness ℝ 3) G] →
      [BoundarylessManifold I G] → [T2Space G] → P) : P := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := minSmoothness ℝ 3) (by simp)
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  exact h

private lemma pair_flip_add_eq_zero_iff
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {trBilin : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ}
    [IsInvariantTrace I G trBilin] (a b : GroupLieAlgebra I G) :
    (trBilin.flip a).comp
        (ContinuousLinearMap.fst ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G)) +
      (trBilin.flip b).comp
        (ContinuousLinearMap.snd ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G)) = 0 ↔
      a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ⟨trBilin_eq_zero_of_forall_left (I := I) (G := G) (trBilin := trBilin) fun δ ↦
    ?_, trBilin_eq_zero_of_forall_left (I := I) (G := G) (trBilin := trBilin) fun δ ↦ ?_⟩,
    fun ⟨ha, hb⟩ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [ha, hb]⟩
  · simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', map_zero, add_zero, ContinuousLinearMap.flip_apply,
      zero_apply] using congrArg (· (δ, 0)) h
  · simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', map_zero, zero_add, ContinuousLinearMap.flip_apply,
      zero_apply] using congrArg (· (0, δ)) h

section AFSM

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "gAlg" => GroupLieAlgebra I G
local notation "TrB" => GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ

/-- Exact Fréchet derivative of `afsmLagrangian` with respect to `(v_+, v_-)`. -/
theorem hasFDerivAt_afsmLagrangian_aux {trBilin : TrB} [IsInvariantTrace I G trBilin]
    {Efn : ℝ → ℝ} {dE : ℝ} (vp vm jp jm : gAlg) (hE : HasDerivAt Efn dE (afsmNu trBilin vp vm)) :
    HasFDerivAt (fun p : gAlg × gAlg ↦ afsmLagrangian trBilin Efn p.1 p.2 jp jm)
      ((trBilin.flip (vm + jm + (2 * dE * trBilin vm vm) • vp)).comp
          (ContinuousLinearMap.fst ℝ gAlg gAlg) +
        (trBilin.flip (vp + jp + (2 * dE * trBilin vp vp) • vm)).comp
          (ContinuousLinearMap.snd ℝ gAlg gAlg)) (vp, vm) := by
  let fst := ContinuousLinearMap.fst ℝ gAlg gAlg; let snd := ContinuousLinearMap.snd ℝ gAlg gAlg
  have h5 := hE.comp_hasFDerivAt (vp, vm) ((((trBilin.isBoundedBilinearMap.hasFDerivAt
    (vp, vp)).comp (vp, vm) (fst.hasFDerivAt.prodMk fst.hasFDerivAt)).mul
    ((trBilin.isBoundedBilinearMap.hasFDerivAt (vm, vm)).comp (vp, vm)
      (snd.hasFDerivAt.prodMk snd.hasFDerivAt))).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ afsmNu_def trBilin p.1 p.2))
  refine ((((((hasFDerivAt_const (𝕜 := ℝ) (trBilin ((1 / 2 : ℝ) • jp) jm) (vp, vm)).add
    (trBilin.isBoundedBilinearMap.hasFDerivAt (vp, vm))).add
    ((trBilin jp).hasFDerivAt.comp (vp, vm) snd.hasFDerivAt)).add
    ((trBilin jm).hasFDerivAt.comp (vp, vm) fst.hasFDerivAt)).add h5).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ by simp only [afsmLagrangian_def]; rfl)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨δ₁, δ₂⟩ ↦ ?_)
  simp only [add_apply, zero_add, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.prod_apply, IsBoundedBilinearMap.deriv_apply, smul_apply, smul_eq_mul,
    map_add, map_smul, fst, snd]
  rw [trBilin_symm vp δ₂, trBilin_symm jp δ₂, trBilin_symm jm δ₁, trBilin_symm vm δ₂,
    trBilin_symm vp δ₁]; ring

/-- Auxiliary EOM: `δ_{v_±} L_PCM^E = 0` iff `j_± = -v_± - 2 E' tr(v_± v_±) v_∓`. -/
theorem fderiv_afsmLagrangian_aux_eq_zero_iff {trBilin : TrB} [IsInvariantTrace I G trBilin]
    {Efn : ℝ → ℝ} {dE : ℝ} (vp vm jp jm : gAlg) (hE : HasDerivAt Efn dE (afsmNu trBilin vp vm)) :
    fderiv ℝ (fun p : gAlg × gAlg ↦ afsmLagrangian trBilin Efn p.1 p.2 jp jm) (vp, vm) = 0 ↔
      jp = -vp - (2 * dE * trBilin vp vp) • vm ∧ jm = -vm - (2 * dE * trBilin vm vm) • vp := by
  rw [(hasFDerivAt_afsmLagrangian_aux vp vm jp jm hE).fderiv, pair_flip_add_eq_zero_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨eq_of_sub_eq_zero (by rw [← h2]; abel),
      eq_of_sub_eq_zero (by rw [← h1]; abel)⟩,
    fun ⟨hp, hm⟩ ↦ ⟨by rw [hm]; abel, by rw [hp]; abel⟩⟩

/-- At `E = 0`, solving the auxiliary field EOM recovers `v_± = -j_±` and `L_PCM^0 = L_PCM`. -/
theorem afsmLagrangian_zero_eq_pcm {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (vp vm jp jm : gAlg) (heom : fderiv ℝ (fun p : gAlg × gAlg ↦
      afsmLagrangian trBilin (fun _ ↦ 0) p.1 p.2 jp jm) (vp, vm) = 0) :
    vp = -jp ∧ vm = -jm ∧
      afsmLagrangian trBilin (fun _ ↦ 0) vp vm jp jm = pcmLagrangian trBilin jp jm := by
  have hiff := (fderiv_afsmLagrangian_aux_eq_zero_iff (Efn := fun _ ↦ 0) (dE := 0)
    vp vm jp jm (hasDerivAt_const _ 0)).mp heom
  simp only [mul_zero, zero_mul, zero_smul, sub_zero] at hiff
  have hvp := neg_eq_iff_eq_neg.mp hiff.1.symm
  have hvm := neg_eq_iff_eq_neg.mp hiff.2.symm
  refine ⟨hvp, hvm, ?_⟩
  rw [afsmLagrangian_def, pcmLagrangian_def, hvp, hvm]
  simp only [map_neg, neg_apply, neg_neg, map_smul, smul_apply, smul_eq_mul]
  rw [trBilin_symm jm jp]; ring

/-- Target-group variation family `g_t(y) = g(y) exp(t η(y))`. -/
def variedGroupMap (g : ℝ × ℝ → G) (η : ℝ × ℝ → gAlg) (t : ℝ) (y : ℝ × ℝ) : G :=
  let _ := FiniteDimensional.completeSpace ℝ E
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := minSmoothness ℝ 3) (by simp)
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  g y * mulInvariantExp (I := I) (G := G) (t • η y)

/-- Definitional formula for `variedGroupMap`. -/
theorem variedGroupMap_def (g : ℝ × ℝ → G) (η : ℝ × ℝ → gAlg) (t : ℝ) (y : ℝ × ℝ) :
    let _ := FiniteDimensional.completeSpace ℝ E
    let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
    let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := minSmoothness ℝ 3) (by simp)
    let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    variedGroupMap g η t y = g y * mulInvariantExp (I := I) (G := G) (t • η y) := by
  rw [variedGroupMap]

/-- At `t = 0`, `variedGroupMap g η 0 = g`. -/
@[simp] theorem variedGroupMap_zero (g : ℝ × ℝ → G) (η : ℝ × ℝ → gAlg) :
    variedGroupMap g η 0 = g := by
  refine withLieInsts (I := I) (G := G) ?_; intro _ _ _ _
  exact funext fun y ↦ by rw [variedGroupMap_def, zero_smul, mulInvariantExp_zero, mul_one]

/-- Smoothness of `variedGroupMap g η t` on `ℝ × ℝ`. -/
theorem contMDiff_variedGroupMap (g : ℝ × ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g)
    (η : ℝ × ℝ → gAlg) (hη : ContDiff ℝ ∞ η) (t : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (variedGroupMap g η t) := by
  refine withLieInsts (I := I) (G := G) ?_; intro _ _ _ _
  rw [show variedGroupMap g η t = fun y ↦ g y * mulInvariantExp (I := I) (G := G) (t • η y) from
    funext fun y ↦ variedGroupMap_def g η t y]
  exact hg.mul ((contMDiff_mulInvariantExp (I := I) (G := G)).comp
    (contDiff_const.smul hη).contMDiff)

private lemma pullbackMaurerCartan_apply_congr {f₁ f₂ : ℝ × ℝ → G}
    (hf₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f₁) (hf₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f₂)
    (h : f₁ = f₂) (x u : ℝ × ℝ) :
    ((GroupLieAlgebra.pullbackMaurerCartan f₁ hf₁).1 x ![u] : gAlg) =
      (GroupLieAlgebra.pullbackMaurerCartan f₂ hf₂).1 x ![u] := by subst h; rfl

/-- First variation of pullback Maurer--Cartan 1-form under `g_t = g exp(t η)` at `t = 0`. -/
theorem hasDerivAt_pullbackMaurerCartan_mulInvariantExp (g : ℝ × ℝ → G)
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (η : ℝ × ℝ → gAlg) (hη : ContDiff ℝ ∞ η) (x u : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((GroupLieAlgebra.pullbackMaurerCartan (variedGroupMap g η t)
        (contMDiff_variedGroupMap g hg η hη t)).1 x ![u] : gAlg))
      (fderiv ℝ η x u + ⁅(GroupLieAlgebra.pullbackMaurerCartan g hg).1 x ![u], η x⁆) 0 := by
  refine withLieInsts (I := I) (G := G) ?_; intro _ _ _ _
  let toE := lieToModel I G
  let h_map : ℝ → ℝ × ℝ → G := fun t y ↦ mulInvariantExp (I := I) (G := G) (t • η y)
  have hh : ∀ t, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (h_map t) := fun t ↦
    (contMDiff_mulInvariantExp (I := I) (G := G)).comp (contDiff_const.smul hη).contMDiff
  have hmul : (fun t : ℝ ↦ ((GroupLieAlgebra.pullbackMaurerCartan (variedGroupMap g η t)
        (contMDiff_variedGroupMap g hg η hη t)).1 x ![u] : gAlg)) =
      fun t : ℝ ↦ TauCeti.Lie.adjointContinuousLinearMap (I := I) (h_map t x)⁻¹
        ((GroupLieAlgebra.pullbackMaurerCartan g hg).1 x ![u]) +
        (GroupLieAlgebra.pullbackMaurerCartan (h_map t) (hh t)).1 x ![u] := funext fun t ↦ by
    rw [pullbackMaurerCartan_apply_congr (contMDiff_variedGroupMap g hg η hη t) (hg.mul (hh t))
      (funext fun y ↦ variedGroupMap_def g η t y) x u]
    exact (congrArg (fun φ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) gAlg 1 ↦ φ.1 x ![u])
      (GroupLieAlgebra.pullbackMaurerCartan_mul g (h_map t) hg (hh t))).trans
      (by simp [GroupLieAlgebra.adjointMapForm_apply])
  rw [hmul]
  let j_u : gAlg := (GroupLieAlgebra.pullbackMaurerCartan g hg).1 x ![u]
  let br : gAlg := ⁅j_u, η x⁆
  have hterm1_E : HasDerivAt
      (fun t : ℝ ↦ toE (TauCeti.Lie.adjointContinuousLinearMap (I := I) (h_map t x)⁻¹ j_u))
      (toE br) 0 := by
    refine ((TauCeti.Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := I) (G := G)
      (-η x) j_u).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv
      (congrArg toE (by rw [neg_lie, ← lie_skew, neg_neg]))
    change toE (TauCeti.Lie.adjointContinuousLinearMap (I := I) (h_map t x)⁻¹ j_u) =
      toE (TauCeti.Lie.tangentAd (I := I) (mulInvariantExp (I := I) (G := G) (t • (-η x))) j_u)
    congr 1; rw [show (h_map t x)⁻¹ = mulInvariantExp (I := I) (G := G) (t • (-η x)) by
      simp [h_map, smul_neg, mulInvariantExp_neg], ← TauCeti.Lie.tangentAd_apply]
  let F : ℝ × (ℝ × ℝ) → G := fun p ↦ (h_map p.1 x)⁻¹ * h_map p.1 p.2
  have hF_coord (t : ℝ) : toE ((GroupLieAlgebra.pullbackMaurerCartan (h_map t) (hh t)).1 x ![u]) =
      fderiv ℝ (fun y ↦ extChartAt I (1 : G) (F (t, y))) x u := by
    let ψ : ℝ × ℝ → G := (fun x₁ ↦ (h_map t x)⁻¹ * x₁) ∘ h_map t
    let u' : TangentSpace 𝓘(ℝ, ℝ × ℝ) x := u
    have hcomp := mfderiv_comp_apply_of_eq x (mdifferentiableAt_extChartAt
      (mem_chart_source H (1 : G))) (mdifferentiableAt_mul_left.comp x
        ((hh t).mdifferentiable (by simp) x)) (inv_mul_cancel (h_map t x)) u'
    rw [mfderiv_extChartAt_self] at hcomp
    have hL : toE ((GroupLieAlgebra.pullbackMaurerCartan (h_map t) (hh t)).1 x ![u']) =
        toE (mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ x u') := by
      rw [GroupLieAlgebra.pullbackMaurerCartan_apply,
        ← mfderiv_comp_apply x mdifferentiableAt_mul_left ((hh t).mdifferentiable (by simp) x) u']
    exact hL.trans (hcomp.symm.trans (by rw [mfderiv_eq_fderiv]; rfl))
  let G_map : ℝ × (ℝ × ℝ) → E := fun p ↦ extChartAt I (1 : G) (F p)
  have hF_mdiff : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) I ∞ F :=
    ((contMDiff_inv I ∞).comp ((contMDiff_mulInvariantExp (I := I) (G := G)).comp
      ((contDiff_fst.smul (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × (ℝ × ℝ) ↦
        toE (η x))).contMDiff))).mul ((contMDiff_mulInvariantExp (I := I) (G := G)).comp
      ((contDiff_fst.smul ((toE.contDiff.comp hη).comp contDiff_snd)).contMDiff))
  have hG_cd : ContDiffAt ℝ (minSmoothness ℝ 2) G_map (0, x) :=
    ((show ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I (1 : G)) (F (0, x)) by
      rw [show F (0, x) = 1 from inv_mul_cancel (h_map 0 x)]; exact contMDiffAt_extChartAt).comp
      (0, x) hF_mdiff.contMDiffAt).contDiffAt.of_le (by simp)
  have hvel : ∀ᶠ z in 𝓝 x, HasDerivAt (fun t ↦ G_map (t, z)) (toE (-η x) + toE (η z)) 0 :=
    Eventually.of_forall fun z ↦ by
      have hraw := (hasFDerivAt_extChartAt_mulInvariantExp_smul_mul_mulInvariantExp_smul_zero
        (I := I) (G := G) (-η x) (η z)).hasDerivAt
      rw [show (fun t : ℝ ↦ extChartAt I (1 : G) (mulInvariantExp (I := I) (G := G) (t • (-η x)) *
          mulInvariantExp (I := I) (G := G) (t • η z))) = fun t ↦ G_map (t, z) from
        funext fun t ↦ by simp only [G_map, F, h_map, smul_neg, mulInvariantExp_neg]] at hraw
      exact hraw.congr_deriv
        (by simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]; rfl)
  have hterm2_E : HasDerivAt
      (fun t : ℝ ↦ toE ((GroupLieAlgebra.pullbackMaurerCartan (h_map t) (hh t)).1 x ![u]))
      (toE (fderiv ℝ η x u)) 0 := by
    have hadd : fderiv ℝ (fun z ↦ toE (-η x) + toE (η z)) x u = toE (fderiv ℝ η x u) := by
      rw [fderiv_const_add]
      exact (toE.hasFDerivAt.comp x (hη.differentiable (by simp) x).hasFDerivAt).fderiv.symm ▸ rfl
    simpa only [map_zero, add_zero, show (fun t : ℝ ↦ fderiv ℝ (fun z ↦ G_map (t, z)) x u) =
      fun t ↦ toE ((GroupLieAlgebra.pullbackMaurerCartan (h_map t) (hh t)).1 x ![u]) from
      funext fun t ↦ (hF_coord t).symm, hadd] using
      (ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt hG_cd hvel).clm_apply
        (hasDerivAt_const 0 u)
  have hsum_E := (hterm1_E.add hterm2_E).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (map_add toE _ _).symm) |>.congr_deriv
    (by rw [← map_add, add_comm] : toE br + toE (fderiv ℝ η x u) = toE (fderiv ℝ η x u + br))
  exact (toE.symm.hasFDerivAt.comp_hasDerivAt 0 hsum_E).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ toE.symm_apply_apply _) |>.congr_deriv (toE.symm_apply_apply _)

/-- Pointwise first variation of `afsmLagrangian` under `g_t = g exp(t η)` at `t = 0`. -/
theorem hasDerivAt_afsmLagrangian_field {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (Efn : ℝ → ℝ) (g : ℝ × ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g)
    (vp vm η : ℝ × ℝ → gAlg) (hvp : ContDiff ℝ ∞ vp) (hvm : ContDiff ℝ ∞ vm)
    (hη : ContDiff ℝ ∞ η) (x : ℝ × ℝ) :
    let j := GroupLieAlgebra.pullbackMaurerCartan g hg
    let jp := lcPlusComp j; let jm := lcMinusComp j
    let Jp := fun y ↦ afsmCurrentPlus (jp y) (vp y)
    let Jm := fun y ↦ afsmCurrentMinus (jm y) (vm y)
    HasDerivAt
      (fun t : ℝ ↦ afsmLagrangian trBilin Efn (vp x) (vm x)
        (lcPlusComp (GroupLieAlgebra.pullbackMaurerCartan (variedGroupMap g η t)
          (contMDiff_variedGroupMap g hg η hη t)) x)
        (lcMinusComp (GroupLieAlgebra.pullbackMaurerCartan (variedGroupMap g η t)
          (contMDiff_variedGroupMap g hg η hη t)) x))
      (-(1 / 2 : ℝ) * (lcDerivPlus (fun y ↦ trBilin (η y) (Jm y)) x +
          lcDerivMinus (fun y ↦ trBilin (η y) (Jp y)) x) +
        (1 / 2 : ℝ) * trBilin (η x) (lcDerivPlus Jm x + lcDerivMinus Jp x +
          (2 : ℝ) • (⁅vp x, jm x⁆ + ⁅vm x, jp x⁆))) 0 := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  dsimp only; let j := GroupLieAlgebra.pullbackMaurerCartan g hg
  let jp := lcPlusComp j; let jm := lcMinusComp j
  let Jp := fun y ↦ afsmCurrentPlus (jp y) (vp y)
  let Jm := fun y ↦ afsmCurrentMinus (jm y) (vm y)
  let fst := ContinuousLinearMap.fst ℝ gAlg gAlg; let snd := ContinuousLinearMap.snd ℝ gAlg gAlg
  have hL : HasFDerivAt (fun p : gAlg × gAlg ↦ afsmLagrangian trBilin Efn (vp x) (vm x) p.1 p.2)
      ((trBilin.flip ((1 / 2 : ℝ) • jm x + vm x)).comp fst +
        (trBilin.flip ((1 / 2 : ℝ) • jp x + vp x)).comp snd) (jp x, jm x) := by
    refine ((((((trBilin.isBoundedBilinearMap.hasFDerivAt (jp x, jm x)).const_mul
      (1 / 2 : ℝ)).add (hasFDerivAt_const (𝕜 := ℝ) (trBilin (vp x) (vm x)) (jp x, jm x))).add
      ((trBilin.flip (vm x)).hasFDerivAt.comp (jp x, jm x) fst.hasFDerivAt)).add
      ((trBilin.flip (vp x)).hasFDerivAt.comp (jp x, jm x) snd.hasFDerivAt)).add
      (hasFDerivAt_const (𝕜 := ℝ) (Efn (afsmNu trBilin (vp x) (vm x)))
        (jp x, jm x))).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      simp only [afsmLagrangian_def, Pi.add_apply, Function.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        map_smul, smul_apply, smul_eq_mul, fst, snd]) |>.congr_fderiv
      (ContinuousLinearMap.ext fun ⟨δ₁, δ₂⟩ ↦ by
        simp only [add_apply, add_zero, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul,
          trBilin.isBoundedBilinearMap.deriv_apply, fst, snd, map_add, map_smul]
        rw [trBilin_symm (jp x) δ₂]; ring)
  have hjp0 := pullbackMaurerCartan_apply_congr (contMDiff_variedGroupMap g hg η hη 0) hg
    (variedGroupMap_zero g η) x lcPlusVec
  have hjm0 := pullbackMaurerCartan_apply_congr (contMDiff_variedGroupMap g hg η hη 0) hg
    (variedGroupMap_zero g η) x lcMinusVec
  refine (hL.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_pullbackMaurerCartan_mulInvariantExp g hg η hη x lcPlusVec).hasFDerivAt.prodMk
      (hasDerivAt_pullbackMaurerCartan_mulInvariantExp
        g hg η hη x lcMinusVec).hasFDerivAt).hasDerivAt
    (Prod.ext hjp0.symm hjm0.symm)).congr_deriv ?_
  have hJ_half_m : (1 / 2 : ℝ) • jm x + vm x = -(1 / 2 : ℝ) • Jm x := by
    simp only [Jm, afsmCurrentMinus_def, smul_neg, smul_add, smul_smul]; norm_num; abel
  have hJ_half_p : (1 / 2 : ℝ) • jp x + vp x = -(1 / 2 : ℝ) • Jp x := by
    simp only [Jp, afsmCurrentPlus_def, smul_neg, smul_add, smul_smul]; norm_num; abel
  have hbr : trBilin (Jm x) ⁅jp x, η x⁆ + trBilin (Jp x) ⁅jm x, η x⁆ =
      -trBilin (η x) ((2 : ℝ) • (⁅vp x, jm x⁆ + ⁅vm x, jp x⁆)) := by
    rw [trBilin_symm (Jm x) _, trBilin_symm (Jp x) _, ← lie_skew (jp x) (η x),
      ← lie_skew (jm x) (η x), map_neg, map_neg, neg_apply, neg_apply, trBilin_lie_assoc,
      trBilin_lie_assoc, ← neg_add, ← map_add]
    have h1 : ⁅jp x, Jm x⁆ + ⁅jm x, Jp x⁆ = (2 : ℝ) • (⁅vp x, jm x⁆ + ⁅vm x, jp x⁆) := by
      simp only [Jm, Jp, afsmCurrentMinus_def, afsmCurrentPlus_def, lie_neg, lie_add, lie_smul]
      rw [← lie_skew (jm x) (jp x), ← lie_skew (jp x) (vm x), ← lie_skew (jm x) (vp x)]
      simp only [smul_neg, smul_add]; abel
    rw [h1]
  have hJm_d : DifferentiableAt ℝ Jm x := by
    rw [show Jm = fun y ↦ -(jm y + (2 : ℝ) • vm y) from funext fun y ↦ afsmCurrentMinus_def _ _]
    exact ((contDiff_lcMinusComp j).differentiable (by simp) x |>.add
      ((hvm.differentiable (by simp) x).const_smul (2 : ℝ))).neg
  have hJp_d : DifferentiableAt ℝ Jp x := by
    rw [show Jp = fun y ↦ -(jp y + (2 : ℝ) • vp y) from funext fun y ↦ afsmCurrentPlus_def _ _]
    exact ((contDiff_lcPlusComp j).differentiable (by simp) x |>.add
      ((hvp.differentiable (by simp) x).const_smul (2 : ℝ))).neg
  have hdivP := lcDerivPlus_bilin trBilin (hη.differentiable (by simp) x) hJm_d
  have hdivM := lcDerivMinus_bilin trBilin (hη.differentiable (by simp) x) hJp_d
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, ContinuousLinearMap.flip_apply,
    add_apply, fst, snd, hJ_half_m, hJ_half_p, neg_smul, map_neg, neg_apply, map_smul, smul_apply,
    smul_eq_mul, map_add] at hbr ⊢
  dsimp only [Jm, Jp, jm, jp, j] at hbr hdivP hdivM ⊢
  rw [← lcDerivPlus_def η x, ← lcDerivMinus_def η x, ← lcPlusComp_def, ← lcMinusComp_def,
    trBilin_symm ⁅lcPlusComp (GroupLieAlgebra.pullbackMaurerCartan g hg) x, η x⁆ _,
    trBilin_symm ⁅lcMinusComp (GroupLieAlgebra.pullbackMaurerCartan g hg) x, η x⁆ _]; linarith

private lemma exists_bump_test_on_rect {trBilin : TrB} [IsInvariantTrace I G trBilin]
    {EOM : ℝ × ℝ → gAlg} (hEOM_cont : Continuous EOM) {a b c d : ℝ} {x₀ : ℝ × ℝ}
    (hx₀ : x₀ ∈ Ioo a b ×ˢ Ioo c d) (hne : EOM x₀ ≠ 0) :
    ∃ (η : ℝ × ℝ → gAlg), ContDiff ℝ ∞ η ∧
      (∀ s ∈ Icc c d, η (a, s) = 0 ∧ η (b, s) = 0) ∧
      (∀ t ∈ Icc a b, η (t, c) = 0 ∧ η (t, d) = 0) ∧
      (∫ x in Icc a b ×ˢ Icc c d, trBilin (η x) (EOM x)) ≠ 0 := by
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : gAlg, trBilin W₀ (EOM x₀) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (trBilin_eq_zero_of_forall_left (I := I) (G := G) (trBilin := trBilin) hall)
  let W : gAlg := if 0 < trBilin W₀ (EOM x₀) then W₀ else -W₀
  have hWpos : 0 < trBilin W (EOM x₀) := by
    dsimp only [W]; split_ifs with h
    · exact h
    · rw [map_neg, neg_apply]; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hW₀)
  have hcontW : Continuous (fun y ↦ trBilin W (EOM y)) := (trBilin W).continuous.comp hEOM_cont
  obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcontW) x₀ hWpos
  let δ := min (min (x₀.1 - a) (b - x₀.1)) (min (min (x₀.2 - c) (d - x₀.2)) r)
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr hx₀.1.1) (sub_pos.mpr hx₀.1.2))
    (lt_min (lt_min (sub_pos.mpr hx₀.2.1) (sub_pos.mpr hx₀.2.2)) hr_pos)
  let b₁ : ContDiffBump x₀.1 := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let b₂ : ContDiffBump x₀.2 := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let η : ℝ × ℝ → gAlg := fun y ↦ (b₁ y.1 * b₂ y.2) • W
  have hδr : δ ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have hδx : δ ≤ x₀.1 - a ∧ δ ≤ b - x₀.1 := le_min_iff.mp (min_le_left _ _)
  have hδy : δ ≤ x₀.2 - c ∧ δ ≤ d - x₀.2 :=
    le_min_iff.mp ((min_le_right _ _).trans (min_le_left _ _))
  have hb (z u : ℝ) (bu : ContDiffBump u) (hR : bu.rOut = δ) (hle : δ ≤ |z - u|) : bu z = 0 :=
    bu.zero_of_le_dist (by rw [Real.dist_eq, hR]; exact hle)
  have hb1a := hb a x₀.1 b₁ rfl (by rw [abs_of_neg (sub_neg.mpr hx₀.1.1), neg_sub]; exact hδx.1)
  have hb1b := hb b x₀.1 b₁ rfl (by rw [abs_of_pos (sub_pos.mpr hx₀.1.2)]; exact hδx.2)
  have hb2c := hb c x₀.2 b₂ rfl (by rw [abs_of_neg (sub_neg.mpr hx₀.2.1), neg_sub]; exact hδy.1)
  have hb2d := hb d x₀.2 b₂ rfl (by rw [abs_of_pos (sub_pos.mpr hx₀.2.2)]; exact hδy.2)
  refine ⟨η, ((b₁.contDiff.comp contDiff_fst).mul (b₂.contDiff.comp contDiff_snd)).smul
      contDiff_const, fun s _ ↦ by simp [η, hb1a, hb1b], fun t _ ↦ by simp [η, hb2c, hb2d], ?_⟩
  let φ : ℝ × ℝ → ℝ := fun y ↦ (b₁ y.1 * b₂ y.2) * trBilin W (EOM y)
  have hφ_nn : ∀ y : ℝ × ℝ, 0 ≤ φ y := fun y ↦ by
    by_cases hy : dist y x₀ < δ
    · exact mul_nonneg (mul_nonneg b₁.nonneg b₂.nonneg) (le_of_lt (hr (lt_of_lt_of_le hy hδr)))
    · rcases le_max_iff.mp (le_of_not_gt hy) with h1 | h2 <;>
        [simp [φ, b₁.zero_of_le_dist h1]; simp [φ, b₂.zero_of_le_dist h2]]
  have hpos : 0 < ∫ x in Icc a b ×ˢ Icc c d, φ x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hφ_nn)
      ((((b₁.continuous.comp continuous_fst).mul (b₂.continuous.comp continuous_snd)).mul
        hcontW).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
    refine (Metric.measure_ball_pos volume x₀ (half_pos hδ)).trans_le (measure_mono fun y hy ↦ ?_)
    have h1 : dist y.1 x₀.1 < δ / 2 := lt_of_le_of_lt (le_max_left _ _) hy
    have h2 : dist y.2 x₀.2 < δ / 2 := lt_of_le_of_lt (le_max_right _ _) hy
    have h1d : |y.1 - x₀.1| < δ := by simpa only [Real.dist_eq] using h1.trans (half_lt_self hδ)
    have h2d : |y.2 - x₀.2| < δ := by simpa only [Real.dist_eq] using h2.trans (half_lt_self hδ)
    refine ⟨?_, ⟨⟨by linarith [abs_lt.mp h1d, hδx.1], by linarith [abs_lt.mp h1d, hδx.2]⟩,
      ⟨by linarith [abs_lt.mp h2d, hδy.1], by linarith [abs_lt.mp h2d, hδy.2]⟩⟩⟩
    simp only [Function.mem_support, φ, b₁.one_of_mem_closedBall h1.le,
      b₂.one_of_mem_closedBall h2.le, mul_one, one_mul]
    exact ne_of_gt (hr ((hy.trans (half_lt_self hδ)).trans_le hδr))
  rw [show (fun x ↦ trBilin (η x) (EOM x)) = φ from funext fun y ↦ by
    simp only [η, map_smul, smul_apply, smul_eq_mul, φ]]
  exact ne_of_gt hpos

/-- Variational characterization of the dynamical AFSM EOM on `[a, b] × [c, d]`:
`δ S = 0` for all boundary-vanishing smooth `η` iff
`∂_+ 𝔍_- + ∂_- 𝔍_+ = -2 ([v_+, j_-] + [v_-, j_+])`. -/
theorem afsm_action_variation_eq_zero_iff_eom {trBilin : TrB} [IsInvariantTrace I G trBilin]
    (Efn : ℝ → ℝ) (g : ℝ × ℝ → G) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g)
    (vp vm : ℝ × ℝ → gAlg) (hvp : ContDiff ℝ ∞ vp) (hvm : ContDiff ℝ ∞ vm)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    (∀ (η : ℝ × ℝ → gAlg) (_ : ContDiff ℝ ∞ η),
      (∀ s ∈ Icc c d, η (a, s) = 0 ∧ η (b, s) = 0) →
      (∀ t ∈ Icc a b, η (t, c) = 0 ∧ η (t, d) = 0) →
      (∫ x in Icc a b ×ˢ Icc c d,
        deriv (fun t : ℝ ↦ afsmLagrangian trBilin Efn (vp x) (vm x)
          (lcPlusComp (GroupLieAlgebra.pullbackMaurerCartan (variedGroupMap g η t)
            (contMDiff_variedGroupMap g hg η ‹_› t)) x)
          (lcMinusComp (GroupLieAlgebra.pullbackMaurerCartan (variedGroupMap g η t)
            (contMDiff_variedGroupMap g hg η ‹_› t)) x)) 0) = 0) ↔
      ∀ x ∈ Icc a b ×ˢ Icc c d,
        let j := GroupLieAlgebra.pullbackMaurerCartan g hg
        let jp := lcPlusComp j; let jm := lcMinusComp j
        let Jp := fun y ↦ afsmCurrentPlus (jp y) (vp y)
        let Jm := fun y ↦ afsmCurrentMinus (jm y) (vm y)
        lcDerivPlus Jm x + lcDerivMinus Jp x = -(2 : ℝ) • (⁅vp x, jm x⁆ + ⁅vm x, jp x⁆) := by
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  let j := GroupLieAlgebra.pullbackMaurerCartan g hg
  let B := GroupLieAlgebra.lieContinuousBilin I G
  let jp := lcPlusComp j; let jm := lcMinusComp j
  let Jp := fun y ↦ afsmCurrentPlus (jp y) (vp y)
  let Jm := fun y ↦ afsmCurrentMinus (jm y) (vm y)
  let EOM : ℝ × ℝ → gAlg := fun y ↦
    lcDerivPlus Jm y + lcDerivMinus Jp y + (2 : ℝ) • (⁅vp y, jm y⁆ + ⁅vm y, jp y⁆)
  have hJp_cd : ContDiff ℝ ∞ Jp := ((contDiff_lcPlusComp j).add (contDiff_const.smul hvp)).neg
  have hJm_cd : ContDiff ℝ ∞ Jm := ((contDiff_lcMinusComp j).add (contDiff_const.smul hvm)).neg
  have hEOM_cont : Continuous EOM := by
    have hlie : Continuous (fun y ↦ ⁅vp y, jm y⁆ + ⁅vm y, jp y⁆) := by
      rw [show (fun y ↦ ⁅vp y, jm y⁆ + ⁅vm y, jp y⁆) = fun y ↦ B (vp y) (jm y) + B (vm y) (jp y)
        from funext fun y ↦ by simp only [B, GroupLieAlgebra.lieContinuousBilin_apply]]
      exact ((B.continuous.comp hvp.continuous).clm_apply (contDiff_lcMinusComp j).continuous).add
        ((B.continuous.comp hvm.continuous).clm_apply (contDiff_lcPlusComp j).continuous)
    exact (((hJm_cd.continuous_fderiv (by simp)).clm_apply continuous_const).add
      ((hJp_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).add
      (continuous_const.smul hlie)
  let Ldot (η : ℝ × ℝ → gAlg) (hη : ContDiff ℝ ∞ η) (x : ℝ × ℝ) : ℝ :=
    deriv (fun t : ℝ ↦ afsmLagrangian trBilin Efn (vp x) (vm x)
      (lcPlusComp (GroupLieAlgebra.pullbackMaurerCartan (variedGroupMap g η t)
        (contMDiff_variedGroupMap g hg η hη t)) x)
      (lcMinusComp (GroupLieAlgebra.pullbackMaurerCartan (variedGroupMap g η t)
        (contMDiff_variedGroupMap g hg η hη t)) x)) 0
  have hvar_eq (η : ℝ × ℝ → gAlg) (hη : ContDiff ℝ ∞ η)
      (hba : ∀ s ∈ Icc c d, η (a, s) = 0 ∧ η (b, s) = 0)
      (hdc : ∀ t ∈ Icc a b, η (t, c) = 0 ∧ η (t, d) = 0) :
      (∫ x in Icc a b ×ˢ Icc c d, Ldot η hη x) =
        (1 / 2 : ℝ) * ∫ x in Icc a b ×ˢ Icc c d, trBilin (η x) (EOM x) := by
    have hf1_cd : ContDiff ℝ ∞ fun y ↦ trBilin (η y) (Jm y) :=
      (trBilin.contDiff.comp (hη.of_le (by simp))).clm_apply hJm_cd
    have hf2_cd : ContDiff ℝ ∞ fun y ↦ trBilin (η y) (Jp y) :=
      (trBilin.contDiff.comp (hη.of_le (by simp))).clm_apply hJp_cd
    have hint_d {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (u : ℝ × ℝ) :
        IntegrableOn (fun y ↦ fderiv ℝ f y u) (Icc a b ×ˢ Icc c d) volume :=
      ((hf.continuous_fderiv (by simp)).clm_apply
        continuous_const).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hint1 : IntegrableOn (lcDerivPlus (fun y ↦ trBilin (η y) (Jm y)))
        (Icc a b ×ˢ Icc c d) volume := by
      rw [show lcDerivPlus (fun y ↦ trBilin (η y) (Jm y)) =
        fun y ↦ fderiv ℝ (fun z ↦ trBilin (η z) (Jm z)) y lcPlusVec from
          funext fun y ↦ lcDerivPlus_def _ y]
      exact hint_d hf1_cd lcPlusVec
    have hint2 : IntegrableOn (lcDerivMinus (fun y ↦ trBilin (η y) (Jp y)))
        (Icc a b ×ˢ Icc c d) volume := by
      rw [show lcDerivMinus (fun y ↦ trBilin (η y) (Jp y)) =
        fun y ↦ fderiv ℝ (fun z ↦ trBilin (η z) (Jp z)) y lcMinusVec from
          funext fun y ↦ lcDerivMinus_def _ y]
      exact hint_d hf2_cd lcMinusVec
    have hint_bulk : IntegrableOn (fun x ↦ trBilin (η x) (EOM x)) (Icc a b ×ˢ Icc c d) volume :=
      ((trBilin.continuous.comp hη.continuous).clm_apply
        hEOM_cont).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hI0 : (∫ x in Icc a b ×ˢ Icc c d, lcDerivPlus (fun y ↦ trBilin (η y) (Jm y)) x +
        lcDerivMinus (fun y ↦ trBilin (η y) (Jp y)) x) = 0 := by
      have hsum : (∫ x in Icc a b ×ˢ Icc c d, lcDerivPlus (fun y ↦ trBilin (η y) (Jm y)) x +
          lcDerivMinus (fun y ↦ trBilin (η y) (Jp y)) x) =
          (∫ x in Icc a b ×ˢ Icc c d, lcDerivPlus (fun y ↦ trBilin (η y) (Jm y)) x) +
          (∫ x in Icc a b ×ˢ Icc c d, lcDerivMinus (fun y ↦ trBilin (η y) (Jp y)) x) :=
        integral_add hint1 hint2
      rw [hsum,
        integral_lcDerivPlus_eq_zero (hf1_cd.of_le (by simp)) hab.le hcd.le
          (fun s hs ↦ by simp [hba s hs]) (fun t ht ↦ by simp [hdc t ht]),
        integral_lcDerivMinus_eq_zero (hf2_cd.of_le (by simp)) hab.le hcd.le
          (fun s hs ↦ by simp [hba s hs]) (fun t ht ↦ by simp [hdc t ht]), add_zero]
    have hL_eq : (∫ x in Icc a b ×ˢ Icc c d, Ldot η hη x) =
        ∫ x in Icc a b ×ˢ Icc c d, -(1 / 2 : ℝ) * (lcDerivPlus (fun y ↦ trBilin (η y) (Jm y)) x +
          lcDerivMinus (fun y ↦ trBilin (η y) (Jp y)) x) + (1 / 2 : ℝ) * trBilin (η x) (EOM x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        (hasDerivAt_afsmLagrangian_field Efn g hg vp vm η hvp hvm hη x).deriv)
    have hadd2 : (∫ x in Icc a b ×ˢ Icc c d, -(1 / 2 : ℝ) *
          (lcDerivPlus (fun y ↦ trBilin (η y) (Jm y)) x +
            lcDerivMinus (fun y ↦ trBilin (η y) (Jp y)) x) +
          (1 / 2 : ℝ) * trBilin (η x) (EOM x)) =
        (∫ x in Icc a b ×ˢ Icc c d, -(1 / 2 : ℝ) *
          (lcDerivPlus (fun y ↦ trBilin (η y) (Jm y)) x +
            lcDerivMinus (fun y ↦ trBilin (η y) (Jp y)) x)) +
        (∫ x in Icc a b ×ˢ Icc c d, (1 / 2 : ℝ) * trBilin (η x) (EOM x)) :=
      integral_add ((hint1.add hint2).const_mul _) (hint_bulk.const_mul _)
    rw [hL_eq, hadd2, integral_const_mul, integral_const_mul, hI0, mul_zero, zero_add]
  refine ⟨fun hvar ↦ ?_, fun heom η hη hba hdc ↦ ?_⟩
  · have hIoo : ∀ x₀ ∈ Ioo a b ×ˢ Ioo c d, EOM x₀ = 0 := fun x₀ hx₀ ↦ by
      by_contra hne
      obtain ⟨η, hη, hba, hdc, hne_int⟩ :=
        exists_bump_test_on_rect (trBilin := trBilin) hEOM_cont hx₀ hne
      have h0 := hvar η hη hba hdc; rw [hvar_eq η hη hba hdc] at h0; exact hne_int (by linarith)
    intro x hx
    have hcl : Icc a b ×ˢ Icc c d ⊆ closure (Ioo a b ×ˢ Ioo c d) := by
      rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]
    have hx0 := (isClosed_eq hEOM_cont continuous_const).closure_subset_iff.mpr hIoo (hcl hx)
    dsimp only [EOM, Jm, Jp, jm, jp, j] at hx0
    exact (eq_neg_iff_add_eq_zero.mpr hx0).trans (neg_smul (2 : ℝ) _).symm
  · rw [show (fun x ↦ _) = Ldot η hη from rfl, hvar_eq η hη hba hdc,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_, mul_zero]
    have h := heom x hx; dsimp only [j, jp, jm, Jp, Jm] at h
    rw [show trBilin (η x) (EOM x) = 0 by
      have h0 : EOM x = 0 := by
        dsimp only [EOM, Jm, Jp, jm, jp, j]; rw [h, ← add_smul]; norm_num
      rw [h0, map_zero]]

end AFSM

end Papers.arxiv_2407_11636
