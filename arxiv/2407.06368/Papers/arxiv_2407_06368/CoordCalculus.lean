/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Perletti, Ian A. B. Strachan, "Regular
   F -manifolds with eventual identities", arXiv:2407.06368v1, https://arxiv.org/abs/2407.06368,
   DOI: https://doi.org/10.1088/1751-8121/ad8793. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.FAlgebroid.EventualIdentity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.VectorField.Derivation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.RingTheory.Coprime.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Smooth Coordinate Calculus on Open Euclidean Domains

Foundational smooth coordinate functions, constant coordinate vector fields, coordinate component
extraction, partial derivative derivations, Schwarz symmetry, open domain restrictions, and the
constant-structure-constant Hertling–Manin and Euler criteria on open domains `U ⊆ ℝ^ι`.

## Main declarations

* `Papers.arxiv_2407_06368.tangentOpenEuclEquiv`, `Papers.arxiv_2407_06368.coordFun`,
  `Papers.arxiv_2407_06368.coordField`, `Papers.arxiv_2407_06368.compFun`,
  `Papers.arxiv_2407_06368.compLinearMap`,
  `Papers.arxiv_2407_06368.sum_compFun_smul_coordField`,
  `Papers.arxiv_2407_06368.coordSection_ext_iff`: coordinate functions, frame fields, and
  expansions.
* `Papers.arxiv_2407_06368.coordDeriv`, `Papers.arxiv_2407_06368.coordDeriv_comm`,
  `Papers.arxiv_2407_06368.bracket_coordField_eq_zero`,
  `Papers.arxiv_2407_06368.compFun_bracket`:
  partial derivatives, Schwarz symmetry, and Lie brackets in coordinates.
* `Papers.arxiv_2407_06368.restrictSmoothFun`, `Papers.arxiv_2407_06368.restrictVectorField`:
  open-domain restrictions of smooth functions and vector fields.
* `Papers.arxiv_2407_06368.fManifold_hertlingManin_of_const_coordField`,
  `Papers.arxiv_2407_06368.isEulerField_coordEuler_of_const_coordField`:
  frame criteria for Hertling–Manin and canonical linear Euler vector fields.

## Source correspondence

* `main.tex` (`arXiv:2407.06368v1`), Section 1 (lines 110–196):
  coordinate calculus underlying generalized canonical coordinates on open subsets of `ℝ^n`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Bundle FiberBundle Manifold TauCeti TopologicalSpace
open PaperLib.Manifold PaperLib.Manifold.FManifold
open scoped ContDiff Topology

namespace Papers.arxiv_2407_06368

section CoordCalculus

variable {ι : Type*} [Fintype ι]

local notation "Eucl" => EuclideanSpace ℝ ι
local notation "IEucl" => 𝓘(ℝ, EuclideanSpace ℝ ι)

private theorem contMDiff_tangentSection_opens_iff {U : Opens Eucl}
    {X : ∀ x : U, TangentSpace IEucl x} :
    CMDiff ∞ (T% X) ↔ ContMDiff IEucl IEucl ∞ (fun x : U ↦ (show Eucl from X x)) := by
  have hAt (x : U) :
      CMDiffAt ∞ (T% X) x ↔ ContMDiffAt IEucl IEucl ∞ (fun y : U ↦ (show Eucl from X y)) x := by
    rw [Bundle.contMDiffAt_section_iff]
    refine Filter.EventuallyEq.contMDiffAt_iff ?_
    filter_upwards [
      (trivializationAt Eucl (TangentSpace IEucl : U → Type _) x).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt Eucl (TangentSpace IEucl : U → Type _) x),
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := IEucl) x] with y hyU hsymm
    let eU := trivializationAt Eucl (TangentSpace IEucl : U → Type _) x
    let z : Eucl := eU.continuousLinearMapAt ℝ y (X y)
    have hz_snd : (eU ⟨y, X y⟩).2 = z :=
      (eU.continuousLinearMapAt_apply_of_mem (R := ℝ) hyU (X y)).symm
    have hz_symm : eU.symmL ℝ y z = X y := eU.symmL_continuousLinearMapAt (R := ℝ) hyU (X y)
    have hE := hsymm z; rw [hz_symm] at hE
    have htriv :
        (trivializationAt Eucl (TangentSpace IEucl : Eucl → Type _) (x : Eucl)).symmL ℝ
          (y : Eucl) z = z := by
      rw [TangentBundle.symmL_trivializationAt_eq_core (by simp)]
      exact DFunLike.congr_fun
        (tangentBundleCore_coordChange_model_space (I := IEucl) (x : Eucl) (y : Eucl) (y : Eucl))
        z
    have hEq : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := IEucl) y (X y) : Eucl) = z :=
      congrArg (fun w : TangentSpace IEucl (y : Eucl) ↦ (show Eucl from w)) (hE.trans htriv)
    have hX : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := IEucl) y (X y) : Eucl) =
        (show Eucl from X y) :=
      congrArg (fun w : TangentSpace IEucl (y : Eucl) ↦ (show Eucl from w))
        (TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := IEucl) y (X y))
    exact hz_snd.trans (hEq.symm.trans hX)
  exact ⟨fun h x ↦ (hAt x).1 (h x), fun h x ↦ (hAt x).2 (h x)⟩

/-- Canonical `ℝ`-linear equivalence identifying the tangent space of `U ⊆ EuclideanSpace ℝ ι`
at `x` with `EuclideanSpace ℝ ι`. -/
def tangentOpenEuclEquiv {U : Opens Eucl} (x : U) : TangentSpace IEucl x ≃ₗ[ℝ] Eucl :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := IEucl) x).toLinearEquiv.trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Eucl)).toLinearEquiv

@[simp]
theorem tangentOpenEuclEquiv_apply {U : Opens Eucl} (x : U) (v : TangentSpace IEucl x) :
    tangentOpenEuclEquiv x v = (show Eucl from v) := by
  dsimp [tangentOpenEuclEquiv]
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  exact NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (x : Eucl) _

/-- Smooth `i`-th coordinate function `x ↦ x_i` on an open domain `U ⊆ EuclideanSpace ℝ ι`. -/
def coordFun (U : Opens Eucl) (i : ι) : C^∞⟮IEucl, U; ℝ⟯ :=
  ⟨fun x ↦ (x : Eucl) i, (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp contMDiff_subtype_val⟩

/-- Definitional unfolding of `coordFun`. -/
theorem coordFun_def (U : Opens Eucl) (i : ι) :
    coordFun U i = ⟨fun x ↦ (x : Eucl) i,
      (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp contMDiff_subtype_val⟩ := (rfl)

@[simp, grind =]
theorem coordFun_apply (U : Opens Eucl) (i : ι) (x : U) : coordFun U i x = (x : Eucl) i := (rfl)

/-- Constant `i`-th coordinate vector field `∂_i` on an open domain `U ⊆ EuclideanSpace ℝ ι`. -/
def coordField (U : Opens Eucl) (i : ι) :
    Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯ :=
  ⟨fun _ ↦ (EuclideanSpace.basisFun ι ℝ i : Eucl),
    contMDiff_tangentSection_opens_iff.2 contMDiff_const⟩

/-- Definitional unfolding of the underlying section map of `coordField`. -/
theorem coordField_def (U : Opens Eucl) (i : ι) :
    (coordField U i : ∀ x : U, TangentSpace IEucl x) =
      fun _ ↦ (EuclideanSpace.basisFun ι ℝ i : Eucl) := (rfl)

@[simp, grind =]
theorem coordField_apply (U : Opens Eucl) (i : ι) (x : U) :
    (show Eucl from coordField U i x) = EuclideanSpace.basisFun ι ℝ i := (rfl)

/-- Pointwise evaluation of `coordField` as `EuclideanSpace.single i 1` when `[DecidableEq ι]`. -/
theorem coordField_apply_single [DecidableEq ι] (U : Opens Eucl) (i : ι) (x : U) :
    (show Eucl from coordField U i x) = EuclideanSpace.single i 1 := by
  rw [coordField_apply, EuclideanSpace.basisFun_apply]

/-- Smooth `i`-th component function `x ↦ (X x)_i` of a smooth vector field `X` on `U`. -/
def compFun {U : Opens Eucl}
    (X : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) (i : ι) : C^∞⟮IEucl, U; ℝ⟯ :=
  ⟨fun x ↦ (show Eucl from X x) i,
    (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp
      (contMDiff_tangentSection_opens_iff.1 X.contMDiff)⟩

/-- Definitional unfolding of the underlying map of `compFun`. -/
theorem compFun_def {U : Opens Eucl}
    (X : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) (i : ι) :
    (compFun X i : U → ℝ) = fun x ↦ (show Eucl from X x) i := (rfl)

@[simp, grind =]
theorem compFun_apply {U : Opens Eucl}
    (X : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) (i : ι) (x : U) :
    compFun X i x = (show Eucl from X x) i := (rfl)

@[simp]
theorem compFun_add {U : Opens Eucl}
    (X Y : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) (i : ι) :
    compFun (X + Y) i = compFun X i + compFun Y i := by
  ext x; simp only [compFun_apply, ContMDiffMap.coe_add, Pi.add_apply]
  exact PiLp.add_apply (p := 2) (β := fun _ ↦ ℝ) (show Eucl from X x) (show Eucl from Y x) i

@[simp]
theorem compFun_sub {U : Opens Eucl}
    (X Y : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) (i : ι) :
    compFun (X - Y) i = compFun X i - compFun Y i := by
  ext x; simp only [compFun_apply, ContMDiffMap.coe_sub, Pi.sub_apply]
  exact PiLp.sub_apply (p := 2) (β := fun _ ↦ ℝ) (show Eucl from X x) (show Eucl from Y x) i

@[simp]
theorem compFun_neg {U : Opens Eucl}
    (X : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) (i : ι) :
    compFun (-X) i = -compFun X i := by
  ext x; simp only [compFun_apply, ContMDiffMap.coe_neg, Pi.neg_apply]
  exact PiLp.neg_apply (p := 2) (β := fun _ ↦ ℝ) (show Eucl from X x) i

@[simp]
theorem compFun_zero (U : Opens Eucl) (i : ι) :
    compFun (0 : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) i = 0 := by
  ext x; simp only [compFun_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  exact PiLp.zero_apply (p := 2) (β := fun _ ↦ ℝ) i

@[simp]
theorem compFun_smul {U : Opens Eucl} (f : C^∞⟮IEucl, U; ℝ⟯)
    (X : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) (i : ι) :
    compFun (f • X) i = f * compFun X i := by
  ext x; simp only [compFun_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  have h := congrArg (fun v : TangentSpace IEucl x ↦ (show Eucl from v) i)
    (ContMDiffSection.smul_apply f X x)
  exact h.trans (PiLp.smul_apply (p := 2) (β := fun _ ↦ ℝ) (f x) (show Eucl from X x) i)

@[simp]
theorem compFun_const_smul {U : Opens Eucl} (c : ℝ)
    (X : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) (i : ι) :
    compFun (c • X) i = c • compFun X i := by
  ext x; simp only [compFun_apply, ContMDiffMap.coe_smul, Pi.smul_apply]
  exact PiLp.smul_apply (p := 2) (β := fun _ ↦ ℝ) c (show Eucl from X x) i

/-- Extraction of the `i`-th coordinate component bundled as a `C^∞(U, ℝ)`-linear map. -/
def compLinearMap (U : Opens Eucl) (i : ι) :
    Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯ →ₗ[C^∞⟮IEucl, U; ℝ⟯] C^∞⟮IEucl, U; ℝ⟯ where
  toFun X := compFun X i
  map_add' X Y := compFun_add X Y i
  map_smul' f X := compFun_smul f X i

/-- Definitional unfolding of `compLinearMap`. -/
theorem compLinearMap_def (U : Opens Eucl) (i : ι) :
    compLinearMap U i =
      { toFun := fun X ↦ compFun X i
        map_add' := fun X Y ↦ compFun_add X Y i
        map_smul' := fun f X ↦ compFun_smul f X i } := (rfl)

@[simp, grind =]
theorem compLinearMap_apply (U : Opens Eucl) (i : ι)
    (X : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) :
    compLinearMap U i X = compFun X i := (rfl)

@[simp]
theorem compFun_sum {U : Opens Eucl} {α : Type*} (s : Finset α)
    (X : α → Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) (i : ι) :
    compFun (∑ a ∈ s, X a) i = ∑ a ∈ s, compFun (X a) i :=
  map_sum (compLinearMap U i) X s

/-- Component functions of `coordField U i` equal Kronecker deltas. -/
@[simp]
theorem compFun_coordField [DecidableEq ι] (U : Opens Eucl) (i j : ι) :
    compFun (coordField U i) j = if j = i then 1 else 0 := by
  ext x; rw [compFun_apply, coordField_apply_single, PiLp.single_apply]; split_ifs <;> rfl

/-- Self-component of `coordField U i` equals `1`. -/
theorem compFun_coordField_self (U : Opens Eucl) (i : ι) :
    compFun (coordField U i) i = 1 := by
  classical simp

/-- Off-diagonal component of `coordField U i` vanishes when `j ≠ i`. -/
theorem compFun_coordField_of_ne (U : Opens Eucl) {i j : ι} (h : j ≠ i) :
    compFun (coordField U i) j = 0 := by
  classical simp [h]

/-- Two smooth vector fields on `U` are equal iff all their coordinate components agree. -/
theorem coordSection_ext_iff {U : Opens Eucl}
    {X Y : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯} :
    X = Y ↔ ∀ i : ι, compFun X i = compFun Y i := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ContMDiffSection.ext fun x ↦ ?_⟩
  exact PiLp.ext (x := show Eucl from X x) (y := show Eucl from Y x) fun i ↦ congrArg (· x) (h i)

/-- Every smooth vector field on `U` expands uniquely in the coordinate frame `coordField U`. -/
@[simp]
theorem sum_compFun_smul_coordField {U : Opens Eucl}
    (X : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) :
    ∑ i : ι, compFun X i • coordField U i = X := by
  classical rw [coordSection_ext_iff]; intro j; simp

/-- Partial derivative derivation `∂_i` on `C^∞(U, ℝ)` along `coordField U i`. -/
def coordDeriv {U : Opens Eucl} (i : ι) : Derivation ℝ C^∞⟮IEucl, U; ℝ⟯ C^∞⟮IEucl, U; ℝ⟯ :=
  vectorFieldDerivation ((LieAlgebroid.tangent IEucl U).anchorField (coordField U i))

/-- Definitional unfolding of `coordDeriv`. -/
theorem coordDeriv_def {U : Opens Eucl} (i : ι) :
    coordDeriv (U := U) i =
      vectorFieldDerivation ((LieAlgebroid.tangent IEucl U).anchorField (coordField U i)) :=
  (rfl)

private theorem anchorDeriv_coordField_eq_coordDeriv {U : Opens Eucl} (i : ι)
    (f : C^∞⟮IEucl, U; ℝ⟯) :
    (LieAlgebroid.tangent IEucl U).anchorDeriv (coordField U i) f = coordDeriv i f := by
  ext x; rw [LieAlgebroid.anchorDeriv_apply, coordDeriv_def,
    ContMDiffSection.vectorFieldDerivation_apply_apply, LieAlgebroid.anchorField_apply]

/-- Pointwise evaluation of `coordDeriv i f` via `fderiv ℝ g` whenever `g : EuclideanSpace ℝ ι → ℝ`
agrees with `f` near `x`. -/
theorem coordDeriv_apply_of_eventuallyEq {U : Opens Eucl} (i : ι) (f : C^∞⟮IEucl, U; ℝ⟯)
    {x : U} {g : Eucl → ℝ} (hfg : (g ∘ Subtype.val : U → ℝ) =ᶠ[𝓝 x] f) :
    coordDeriv i f x = fderiv ℝ g (x : Eucl) (EuclideanSpace.basisFun ι ℝ i) := by
  have hg_cmd : ContMDiffAt IEucl 𝓘(ℝ) ∞ g (x : Eucl) :=
    contMDiffAt_subtype_iff.1 (hfg.contMDiffAt_iff.2 f.contMDiff.contMDiffAt)
  have hg_diff : DifferentiableAt ℝ g (x : Eucl) :=
    (contMDiffAt_iff_contDiffAt.1 hg_cmd).differentiableAt (by simp)
  rw [coordDeriv_def, ContMDiffSection.vectorFieldDerivation_apply_apply,
    LieAlgebroid.anchorField_apply, LieAlgebroid.tangent_anchor_apply, hfg.symm.mvfderiv_eq,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hg_diff
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
    TauCeti.Manifold.mvfderiv_subtype_val_apply]
  exact congrArg (fderiv ℝ g (x : Eucl)) (coordField_apply U i x)

/-- Pointwise evaluation of `coordDeriv i f` along `EuclideanSpace.single i 1` when `g` agrees with
`f` near `x`. -/
theorem coordDeriv_apply_single_of_eventuallyEq [DecidableEq ι] {U : Opens Eucl} (i : ι)
    (f : C^∞⟮IEucl, U; ℝ⟯) {x : U} {g : Eucl → ℝ}
    (hfg : (g ∘ Subtype.val : U → ℝ) =ᶠ[𝓝 x] f) :
    coordDeriv i f x = fderiv ℝ g (x : Eucl) (EuclideanSpace.single i 1) := by
  rw [coordDeriv_apply_of_eventuallyEq i f hfg, EuclideanSpace.basisFun_apply]

private def extZeroSmoothFun {U : Opens Eucl} (f : C^∞⟮IEucl, U; ℝ⟯) : Eucl → ℝ := fun z ↦ by
  classical exact if hz : z ∈ U then f ⟨z, hz⟩ else 0

private theorem extZeroSmoothFun_comp_val {U : Opens Eucl} (f : C^∞⟮IEucl, U; ℝ⟯) :
    extZeroSmoothFun f ∘ (Subtype.val : U → Eucl) = f := by
  funext y; dsimp [extZeroSmoothFun]; exact dite_eq_left y.2

private theorem contDiffAt_extZeroSmoothFun {U : Opens Eucl} (f : C^∞⟮IEucl, U; ℝ⟯) (x : U) :
    ContDiffAt ℝ ∞ (extZeroSmoothFun f) (x : Eucl) :=
  contMDiffAt_iff_contDiffAt.1 <| contMDiffAt_subtype_iff.1 <| by
    change ContMDiffAt IEucl 𝓘(ℝ) ∞ (extZeroSmoothFun f ∘ Subtype.val) x
    rw [extZeroSmoothFun_comp_val]; exact f.contMDiff.contMDiffAt

@[simp]
theorem coordDeriv_coordFun [DecidableEq ι] (U : Opens Eucl) (i j : ι) :
    coordDeriv i (coordFun U j) = if j = i then 1 else 0 := by
  ext x
  have hproj : ((EuclideanSpace.proj (𝕜 := ℝ) j : Eucl → ℝ) ∘ (Subtype.val : U → Eucl)) =
      coordFun U j := rfl
  have h := coordDeriv_apply_single_of_eventuallyEq i (coordFun U j) (x := x)
    (g := EuclideanSpace.proj (𝕜 := ℝ) j) (Filter.EventuallyEq.of_eq hproj)
  rw [h, (EuclideanSpace.proj (𝕜 := ℝ) j).fderiv, EuclideanSpace.coe_proj]
  dsimp only; rw [PiLp.single_apply]; split_ifs <;> rfl

theorem coordDeriv_coordFun_self (U : Opens Eucl) (i : ι) :
    coordDeriv i (coordFun U i) = 1 := by
  classical simp

theorem coordDeriv_coordFun_of_ne (U : Opens Eucl) {i j : ι} (h : j ≠ i) :
    coordDeriv i (coordFun U j) = 0 := by
  classical simp [h]

@[simp]
theorem coordDeriv_const (U : Opens Eucl) (i : ι) (c : ℝ) :
    coordDeriv i (ContMDiffMap.const c : C^∞⟮IEucl, U; ℝ⟯) = 0 := by
  ext x
  have hconst : ((fun _ : Eucl ↦ c) ∘ (Subtype.val : U → Eucl)) =
      (ContMDiffMap.const c : C^∞⟮IEucl, U; ℝ⟯) := rfl
  rw [coordDeriv_apply_of_eventuallyEq i _ (Filter.EventuallyEq.of_eq hconst)]; simp

/-- Schwarz symmetry of mixed partial derivatives on `C^∞(U, ℝ)`. -/
theorem coordDeriv_comm {U : Opens Eucl} (i j : ι) (f : C^∞⟮IEucl, U; ℝ⟯) :
    coordDeriv i (coordDeriv j f) = coordDeriv j (coordDeriv i f) := by
  ext x
  let g : Eucl → ℝ := extZeroSmoothFun f
  let vi : Eucl := EuclideanSpace.basisFun ι ℝ i
  let vj : Eucl := EuclideanSpace.basisFun ι ℝ j
  have hgj : ((fun z ↦ fderiv ℝ g z vj) ∘ (Subtype.val : U → Eucl)) = coordDeriv j f := by
    funext y; exact (coordDeriv_apply_of_eventuallyEq j f
      (Filter.EventuallyEq.of_eq (extZeroSmoothFun_comp_val f))).symm
  have hgi : ((fun z ↦ fderiv ℝ g z vi) ∘ (Subtype.val : U → Eucl)) = coordDeriv i f := by
    funext y; exact (coordDeriv_apply_of_eventuallyEq i f
      (Filter.EventuallyEq.of_eq (extZeroSmoothFun_comp_val f))).symm
  have hg_cd : ContDiffAt ℝ ∞ g (x : Eucl) := contDiffAt_extZeroSmoothFun f x
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) (x : Eucl) :=
    (hg_cd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [coordDeriv_apply_of_eventuallyEq i (coordDeriv j f) (Filter.EventuallyEq.of_eq hgj),
    coordDeriv_apply_of_eventuallyEq j (coordDeriv i f) (Filter.EventuallyEq.of_eq hgi),
    fderiv_clm_apply hdf (differentiableAt_const vj),
    fderiv_clm_apply hdf (differentiableAt_const vi)]
  simpa using (hg_cd.isSymmSndFDerivAt (by simp)).eq vi vj

private theorem anchorDeriv_coordFun {U : Opens Eucl}
    (Z : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) (k : ι) :
    (LieAlgebroid.tangent IEucl U).anchorDeriv Z (coordFun U k) = compFun Z k := by
  ext x; rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply]
  have hproj : (coordFun U k : U → ℝ) =
      (EuclideanSpace.proj (𝕜 := ℝ) k : Eucl → ℝ) ∘ (Subtype.val : U → Eucl) := rfl
  rw [hproj, ContinuousLinearMap.mvfderiv_comp_apply (EuclideanSpace.proj (𝕜 := ℝ) k)
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
    TauCeti.Manifold.mvfderiv_subtype_val_apply]
  rfl

private theorem anchorDeriv_eq_sum_compFun_coordDeriv {U : Opens Eucl}
    (X : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) (f : C^∞⟮IEucl, U; ℝ⟯) :
    (LieAlgebroid.tangent IEucl U).anchorDeriv X f = ∑ i : ι, compFun X i * coordDeriv i f := by
  classical
  conv_lhs => rw [← sum_compFun_smul_coordField X]
  have hlin : ∀ (s : Finset ι),
      (LieAlgebroid.tangent IEucl U).anchorDeriv (∑ i ∈ s, compFun X i • coordField U i) f =
        ∑ i ∈ s, compFun X i * coordDeriv i f := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, LieAlgebroid.anchorDeriv_add_left,
        LieAlgebroid.anchorDeriv_smul_left, anchorDeriv_coordField_eq_coordDeriv, ih,
        Finset.sum_insert ha]
  exact hlin Finset.univ

/-- Coordinate formula for the Lie bracket of smooth vector fields on `U ⊆ EuclideanSpace ℝ ι`. -/
theorem compFun_bracket {U : Opens Eucl}
    (X Y : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) (k : ι) :
    compFun ((LieAlgebroid.tangent IEucl U).bracket X Y) k =
      ∑ i : ι, (compFun X i * coordDeriv i (compFun Y k) -
        compFun Y i * coordDeriv i (compFun X k)) := by
  rw [← anchorDeriv_coordFun, LieAlgebroid.anchorDeriv_bracket,
    anchorDeriv_coordFun, anchorDeriv_coordFun,
    anchorDeriv_eq_sum_compFun_coordDeriv, anchorDeriv_eq_sum_compFun_coordDeriv,
    ← Finset.sum_sub_distrib]

/-- Coordinate vector fields on `U ⊆ EuclideanSpace ℝ ι` commute. -/
@[simp]
theorem bracket_coordField_eq_zero (U : Opens Eucl) (i j : ι) :
    (LieAlgebroid.tangent IEucl U).bracket (coordField U i) (coordField U j) = 0 := by
  classical
  rw [coordSection_ext_iff]; intro k; rw [compFun_bracket, compFun_zero]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hc1 : coordDeriv s (compFun (coordField U j) k) = 0 := by
    by_cases h : k = j
    · subst h; rw [compFun_coordField_self]; simp
    · rw [compFun_coordField_of_ne U h]; simp
  have hc2 : coordDeriv s (compFun (coordField U i) k) = 0 := by
    by_cases h : k = i
    · subst h; rw [compFun_coordField_self]; simp
    · rw [compFun_coordField_of_ne U h]; simp
  rw [hc1, hc2]; simp

/-! #### Open Domain Restriction (`V ≤ U`) -/

/-- Restriction of smooth scalar functions along an open inclusion `V ≤ U` in `EuclideanSpace ℝ ι`,
bundled as an `ℝ`-algebra homomorphism. -/
def restrictSmoothFun {V U : Opens Eucl} (hVU : V ≤ U) :
    C^∞⟮IEucl, U; ℝ⟯ →ₐ[ℝ] C^∞⟮IEucl, V; ℝ⟯ where
  toRingHom := ContMDiffMap.restrictRingHom IEucl 𝓘(ℝ) ℝ hVU
  commutes' _ := rfl

/-- Definitional unfolding of `restrictSmoothFun`. -/
theorem restrictSmoothFun_def {V U : Opens Eucl} (hVU : V ≤ U) :
    restrictSmoothFun hVU =
      { toRingHom := ContMDiffMap.restrictRingHom IEucl 𝓘(ℝ) ℝ hVU
        commutes' := fun _ ↦ rfl } := (rfl)

@[simp, grind =]
theorem restrictSmoothFun_apply {V U : Opens Eucl} (hVU : V ≤ U) (f : C^∞⟮IEucl, U; ℝ⟯) (x : V) :
    restrictSmoothFun hVU f x = f (Opens.inclusion hVU x) := (rfl)

@[simp]
theorem restrictSmoothFun_const {V U : Opens Eucl} (hVU : V ≤ U) (c : ℝ) :
    restrictSmoothFun hVU (ContMDiffMap.const c) = ContMDiffMap.const c := by
  ext x; rfl

@[simp]
theorem restrictSmoothFun_coordFun {V U : Opens Eucl} (hVU : V ≤ U) (i : ι) :
    restrictSmoothFun hVU (coordFun U i) = coordFun V i := by
  ext x; rw [restrictSmoothFun_apply, coordFun_apply, coordFun_apply]

@[simp]
theorem restrictSmoothFun_coordDeriv {V U : Opens Eucl} (hVU : V ≤ U) (i : ι)
    (f : C^∞⟮IEucl, U; ℝ⟯) :
    restrictSmoothFun hVU (coordDeriv i f) = coordDeriv i (restrictSmoothFun hVU f) := by
  ext x
  have hU : (extZeroSmoothFun f ∘ (Subtype.val : U → Eucl)) =ᶠ[𝓝 (Opens.inclusion hVU x)] f :=
    Filter.EventuallyEq.of_eq (extZeroSmoothFun_comp_val f)
  have hV : (extZeroSmoothFun f ∘ (Subtype.val : V → Eucl)) =ᶠ[𝓝 x] restrictSmoothFun hVU f :=
    Filter.EventuallyEq.of_eq <| funext fun y ↦ by
      dsimp [extZeroSmoothFun]; exact dite_eq_left (hVU y.2)
  rw [restrictSmoothFun_apply, coordDeriv_apply_of_eventuallyEq i f hU,
    coordDeriv_apply_of_eventuallyEq i (restrictSmoothFun hVU f) hV]

/-- Restriction of smooth vector fields along an open inclusion `V ≤ U` in `EuclideanSpace ℝ ι`,
bundled as an `ℝ`-linear map. -/
def restrictVectorField {V U : Opens Eucl} (hVU : V ≤ U) :
    Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯ →ₗ[ℝ]
      Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : V → Type _)⟯ where
  toFun X :=
    ⟨fun x ↦ (show Eucl from X (Opens.inclusion hVU x)),
      contMDiff_tangentSection_opens_iff.2 <|
        (contMDiff_tangentSection_opens_iff.1 X.contMDiff).comp (contMDiff_inclusion hVU)⟩
  map_add' _ _ := ContMDiffSection.ext fun _ ↦ rfl
  map_smul' _ _ := ContMDiffSection.ext fun _ ↦ rfl

/-- Definitional unfolding of the underlying section map of `restrictVectorField`. -/
theorem restrictVectorField_def {V U : Opens Eucl} (hVU : V ≤ U)
    (X : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) :
    (restrictVectorField hVU X : ∀ x : V, TangentSpace IEucl x) =
      fun x ↦ (show Eucl from X (Opens.inclusion hVU x)) := (rfl)

@[simp, grind =]
theorem restrictVectorField_apply {V U : Opens Eucl} (hVU : V ≤ U)
    (X : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) (x : V) :
    (show Eucl from restrictVectorField hVU X x) =
      (show Eucl from X (Opens.inclusion hVU x)) := (rfl)

@[simp]
theorem compFun_restrictVectorField {V U : Opens Eucl} (hVU : V ≤ U)
    (X : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) (i : ι) :
    compFun (restrictVectorField hVU X) i = restrictSmoothFun hVU (compFun X i) := by
  ext x; rw [compFun_apply, restrictSmoothFun_apply, compFun_apply, restrictVectorField_apply]

@[simp]
theorem restrictVectorField_smul {V U : Opens Eucl} (hVU : V ≤ U) (f : C^∞⟮IEucl, U; ℝ⟯)
    (X : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) :
    restrictVectorField hVU (f • X) = restrictSmoothFun hVU f • restrictVectorField hVU X := by
  rw [coordSection_ext_iff]; intro i; simp

@[simp]
theorem restrictVectorField_coordField {V U : Opens Eucl} (hVU : V ≤ U) (i : ι) :
    restrictVectorField hVU (coordField U i) = coordField V i := by
  classical rw [coordSection_ext_iff]; intro j; simp

@[simp]
theorem restrictVectorField_bracket {V U : Opens Eucl} (hVU : V ≤ U)
    (X Y : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) :
    restrictVectorField hVU ((LieAlgebroid.tangent IEucl U).bracket X Y) =
      (LieAlgebroid.tangent IEucl V).bracket
        (restrictVectorField hVU X) (restrictVectorField hVU Y) := by
  rw [coordSection_ext_iff]; intro k; simp [compFun_bracket]

end CoordCalculus

/-! #### General Constant-Structure-Constant `F`-Manifold and Euler-Field Criteria -/

section AbstractFrameHM

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

private def hmDefect (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (X Y Z : Cₛ^∞⟮I; F, V⟯) : Cₛ^∞⟮I; F, V⟯ :=
  L.bracket X (C.mul Y Z) - C.mul (L.bracket X Y) Z - C.mul Y (L.bracket X Z)

private theorem hmDefect_comm (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (X Y Z : Cₛ^∞⟮I; F, V⟯) : hmDefect L C X Y Z = hmDefect L C X Z Y := by
  simp only [hmDefect, C.mul_comm Y Z, C.mul_comm (L.bracket X Y) Z, C.mul_comm Y (L.bracket X Z)]
  abel

private theorem hmDefect_zero_left (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (Y Z : Cₛ^∞⟮I; F, V⟯) : hmDefect L C 0 Y Z = 0 := by simp [hmDefect]

private theorem hmDefect_zero_mid (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (X Z : Cₛ^∞⟮I; F, V⟯) : hmDefect L C X 0 Z = 0 := by simp [hmDefect]

private theorem hmDefect_zero_right (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (X Y : Cₛ^∞⟮I; F, V⟯) : hmDefect L C X Y 0 = 0 := by simp [hmDefect]

private theorem hmDefect_add_left (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (X₁ X₂ Y Z : Cₛ^∞⟮I; F, V⟯) :
    hmDefect L C (X₁ + X₂) Y Z = hmDefect L C X₁ Y Z + hmDefect L C X₂ Y Z := by
  simp only [hmDefect, map_add, LinearMap.add_apply]; abel

private theorem hmDefect_add_mid (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (X Y₁ Y₂ Z : Cₛ^∞⟮I; F, V⟯) :
    hmDefect L C X (Y₁ + Y₂) Z = hmDefect L C X Y₁ Z + hmDefect L C X Y₂ Z := by
  simp only [hmDefect, map_add, LinearMap.add_apply]; abel

private theorem hmDefect_add_right (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (X Y Z₁ Z₂ : Cₛ^∞⟮I; F, V⟯) :
    hmDefect L C X Y (Z₁ + Z₂) = hmDefect L C X Y Z₁ + hmDefect L C X Y Z₂ := by
  simp only [hmDefect, map_add]; abel

private theorem hmDefect_const_smul_left (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (r : ℝ) (X Y Z : Cₛ^∞⟮I; F, V⟯) :
    hmDefect L C (r • X) Y Z = r • hmDefect L C X Y Z := by
  simp only [hmDefect, map_smul, LinearMap.smul_apply, C.mul_const_smul_left,
    C.mul_const_smul_right, smul_sub]

private theorem hmDefect_smul_mid (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (f : C^∞⟮I, M; ℝ⟯) (X Y Z : Cₛ^∞⟮I; F, V⟯) :
    hmDefect L C X (f • Y) Z = f • hmDefect L C X Y Z := by
  dsimp only [hmDefect]
  rw [C.mul_smul_left, L.bracket_smul_right, L.bracket_smul_right, map_add, LinearMap.add_apply]
  simp only [C.mul_smul_left, smul_sub]; abel

private theorem hmDefect_smul_right (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (f : C^∞⟮I, M; ℝ⟯) (X Y Z : Cₛ^∞⟮I; F, V⟯) :
    hmDefect L C X Y (f • Z) = f • hmDefect L C X Y Z := by
  rw [hmDefect_comm, hmDefect_smul_mid, hmDefect_comm]

private theorem hmDefect_smul_left (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (f : C^∞⟮I, M; ℝ⟯) (X Y Z : Cₛ^∞⟮I; F, V⟯) :
    hmDefect L C (f • X) Y Z =
      f • hmDefect L C X Y Z + L.anchorDeriv Y f • C.mul X Z +
        L.anchorDeriv Z f • C.mul Y X - L.anchorDeriv (C.mul Y Z) f • X := by
  dsimp only [hmDefect]
  rw [L.bracket_smul_left, L.bracket_smul_left, L.bracket_smul_left, map_sub, LinearMap.sub_apply,
    map_sub, C.mul_smul_left, C.mul_smul_left, C.mul_smul_right, C.mul_smul_right,
    smul_sub, smul_sub]
  abel

private def hmRelDefect (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (X Y Z W : Cₛ^∞⟮I; F, V⟯) : Cₛ^∞⟮I; F, V⟯ :=
  hmDefect L C (C.mul X Y) Z W - C.mul X (hmDefect L C Y Z W) - C.mul Y (hmDefect L C X Z W)

private theorem hmRelDefect_comm_first (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (X Y Z W : Cₛ^∞⟮I; F, V⟯) : hmRelDefect L C X Y Z W = hmRelDefect L C Y X Z W := by
  simp only [hmRelDefect, C.mul_comm X Y]; abel

private theorem hmRelDefect_zero_first (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (Y Z W : Cₛ^∞⟮I; F, V⟯) : hmRelDefect L C 0 Y Z W = 0 := by
  simp [hmRelDefect, hmDefect_zero_left]

private theorem hmRelDefect_add_first (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (X₁ X₂ Y Z W : Cₛ^∞⟮I; F, V⟯) :
    hmRelDefect L C (X₁ + X₂) Y Z W = hmRelDefect L C X₁ Y Z W + hmRelDefect L C X₂ Y Z W := by
  dsimp only [hmRelDefect]
  rw [map_add, LinearMap.add_apply, hmDefect_add_left, LinearMap.add_apply, hmDefect_add_left,
    map_add]
  abel

private theorem hmRelDefect_smul_first (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (f : C^∞⟮I, M; ℝ⟯) (X Y Z W : Cₛ^∞⟮I; F, V⟯) :
    hmRelDefect L C (f • X) Y Z W = f • hmRelDefect L C X Y Z W := by
  dsimp only [hmRelDefect]
  rw [C.mul_smul_left, hmDefect_smul_left, hmDefect_smul_left, C.mul_smul_left,
    map_sub, map_add, map_add, C.mul_smul_right, C.mul_smul_right, C.mul_smul_right,
    C.mul_smul_right, smul_sub, smul_sub]
  rw [C.mul_assoc X Y W, C.mul_comm X Y, C.mul_left_comm Y X W, C.mul_left_comm Y Z X]
  abel

private theorem hmDefect_sum_mid_right (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    {κ : Type*} (s : Finset κ) (E₀ : Cₛ^∞⟮I; F, V⟯) (a b : κ → C^∞⟮I, M; ℝ⟯)
    (B : κ → Cₛ^∞⟮I; F, V⟯)
    (hbasis : ∀ j k : κ, hmDefect L C E₀ (B j) (B k) = C.mul (B j) (B k)) :
    hmDefect L C E₀ (∑ j ∈ s, a j • B j) (∑ k ∈ s, b k • B k) =
      C.mul (∑ j ∈ s, a j • B j) (∑ k ∈ s, b k • B k) := by
  classical
  have hy (j : κ) (t : Finset κ) :
      hmDefect L C E₀ (B j) (∑ k ∈ t, b k • B k) = C.mul (B j) (∑ k ∈ t, b k • B k) := by
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, hmDefect_zero_right, map_zero]
    | insert k t hk iht =>
      rw [Finset.sum_insert hk, hmDefect_add_right, iht, map_add, hmDefect_smul_right,
        C.mul_smul_right, hbasis]
  have hx (u : Finset κ) :
      hmDefect L C E₀ (∑ j ∈ u, a j • B j) (∑ k ∈ s, b k • B k) =
        C.mul (∑ j ∈ u, a j • B j) (∑ k ∈ s, b k • B k) := by
    induction u using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, hmDefect_zero_mid, map_zero, LinearMap.zero_apply]
    | insert j u hj ih =>
      rw [Finset.sum_insert hj, hmDefect_add_mid, ih, map_add, LinearMap.add_apply,
        hmDefect_smul_mid, C.mul_smul_left, hy j s]
  exact hx s

end AbstractFrameHM

section FrameCriteria

variable {ι : Type*} [Fintype ι]

local notation "Eucl" => EuclideanSpace ℝ ι
local notation "IEucl" => 𝓘(ℝ, EuclideanSpace ℝ ι)

/-- Constant structure constants in coordinate vector fields automatically satisfy the
Hertling–Manin relation on `U ⊆ EuclideanSpace ℝ ι`. -/
theorem fManifold_hertlingManin_of_const_coordField {U : Opens Eucl}
    (C : CommAssocAlgebroid IEucl Eucl (TangentSpace IEucl : U → Type _))
    (hc : ∀ j k : ι, ∃ c : ι → ℝ, C.mul (coordField U j) (coordField U k) =
      ∑ i : ι, c i • coordField U i)
    (X Y Z W : Cₛ^∞⟮IEucl; Eucl, (TangentSpace IEucl : U → Type _)⟯) :
    (LieAlgebroid.tangent IEucl U).bracket (C.mul X Y) (C.mul Z W) -
        C.mul ((LieAlgebroid.tangent IEucl U).bracket (C.mul X Y) Z) W -
        C.mul Z ((LieAlgebroid.tangent IEucl U).bracket (C.mul X Y) W) =
      C.mul X ((LieAlgebroid.tangent IEucl U).bracket Y (C.mul Z W) -
          C.mul ((LieAlgebroid.tangent IEucl U).bracket Y Z) W -
          C.mul Z ((LieAlgebroid.tangent IEucl U).bracket Y W)) +
        C.mul Y ((LieAlgebroid.tangent IEucl U).bracket X (C.mul Z W) -
          C.mul ((LieAlgebroid.tangent IEucl U).bracket X Z) W -
          C.mul Z ((LieAlgebroid.tangent IEucl U).bracket X W)) := by
  let L := LieAlgebroid.tangent IEucl U
  have hbr0 (a j k : ι) :
      L.bracket (coordField U a) (C.mul (coordField U j) (coordField U k)) = 0 := by
    obtain ⟨c, hmul⟩ := hc j k
    rw [hmul, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, bracket_coordField_eq_zero, smul_zero]
  have hP0 (a b c : ι) :
      hmDefect L C (coordField U a) (coordField U b) (coordField U c) = 0 := by
    simp [hmDefect, hbr0, L]
  have hP_ZW (a : ι) : hmDefect L C (coordField U a) Z W = 0 := by
    conv_lhs => rw [← sum_compFun_smul_coordField Z, ← sum_compFun_smul_coordField W]
    have hz (s : Finset ι) :
        hmDefect L C (coordField U a) (∑ b ∈ s, compFun Z b • coordField U b)
          (∑ c : ι, compFun W c • coordField U c) = 0 := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [hmDefect_zero_mid]
      | insert b s hb ih =>
        rw [Finset.sum_insert hb, hmDefect_add_mid, ih, add_zero, hmDefect_smul_mid]
        have hw (t : Finset ι) :
            hmDefect L C (coordField U a) (coordField U b)
              (∑ c ∈ t, compFun W c • coordField U c) = 0 := by
          induction t using Finset.induction_on with
          | empty => simp [hmDefect_zero_right]
          | insert c t hc' iht =>
            rw [Finset.sum_insert hc', hmDefect_add_right, iht, add_zero, hmDefect_smul_right,
              hP0, smul_zero]
        rw [hw, smul_zero]
    exact hz Finset.univ
  have hD_basis (a b : ι) : hmRelDefect L C (coordField U a) (coordField U b) Z W = 0 := by
    obtain ⟨c, hmul⟩ := hc a b
    have hP_sum (s : Finset ι) : hmDefect L C (∑ i ∈ s, c i • coordField U i) Z W = 0 := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [hmDefect_zero_left]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, hmDefect_add_left, ih, add_zero, hmDefect_const_smul_left,
          hP_ZW, smul_zero]
    simp only [hmRelDefect, hmul, hP_sum, hP_ZW, map_zero, sub_zero]
  have hD_all : hmRelDefect L C X Y Z W = 0 := by
    conv_lhs => rw [← sum_compFun_smul_coordField X, ← sum_compFun_smul_coordField Y]
    have hx (s : Finset ι) :
        hmRelDefect L C (∑ a ∈ s, compFun X a • coordField U a)
          (∑ b : ι, compFun Y b • coordField U b) Z W = 0 := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [hmRelDefect_zero_first]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, hmRelDefect_add_first, ih, add_zero, hmRelDefect_smul_first]
        have hy (t : Finset ι) :
            hmRelDefect L C (coordField U a) (∑ b ∈ t, compFun Y b • coordField U b) Z W = 0 := by
          induction t using Finset.induction_on with
          | empty => rw [Finset.sum_empty, hmRelDefect_comm_first, hmRelDefect_zero_first]
          | insert b t hb iht =>
            rw [Finset.sum_insert hb, hmRelDefect_comm_first, hmRelDefect_add_first,
              hmRelDefect_smul_first, hmRelDefect_comm_first L C (coordField U b), hD_basis,
              smul_zero, zero_add, hmRelDefect_comm_first, iht]
        rw [hy, smul_zero]
    exact hx Finset.univ
  dsimp only [hmRelDefect, hmDefect, L] at hD_all
  linear_combination (norm := abel) hD_all

/-- For any constant-structure-constant `F`-manifold on `U ⊆ EuclideanSpace ℝ ι`, the canonical
linear vector field `∑ i, x_i ∂_i` is an Euler vector field. -/
theorem isEulerField_coordEuler_of_const_coordField {U : Opens Eucl}
    (FM : FManifold IEucl U)
    (hc : ∀ j k : ι, ∃ c : ι → ℝ, FM.mul (coordField U j) (coordField U k) =
      ∑ i : ι, c i • coordField U i) :
    FM.IsEulerField (∑ i : ι, coordFun U i • coordField U i) := by
  rw [isEulerField_iff, FAlgebroid.isEulerSection_iff]
  let L := LieAlgebroid.tangent IEucl U
  let C := FM.toCommAssocAlgebroid
  let E_eu := ∑ i : ι, coordFun U i • coordField U i
  have hbr_coord (k : ι) : L.bracket E_eu (coordField U k) = -coordField U k := by
    classical
    rw [LieAlgebroid.bracket_swap]
    have hsum : L.bracket (coordField U k) E_eu = coordField U k := by
      dsimp only [E_eu]; rw [map_sum]
      have hterm (i : ι) :
          L.bracket (coordField U k) (coordFun U i • coordField U i) =
            if i = k then coordField U k else 0 := by
        rw [LieAlgebroid.bracket_smul_right,
          show L.bracket (coordField U k) (coordField U i) = 0 from
            bracket_coordField_eq_zero U k i,
          smul_zero, zero_add, anchorDeriv_coordField_eq_coordDeriv, coordDeriv_coordFun]
        split_ifs with h
        · subst h; simp
        · simp
      simp [hterm]
    rw [hsum]
  have hP_basis (j k : ι) :
      hmDefect L C E_eu (coordField U j) (coordField U k) =
        C.mul (coordField U j) (coordField U k) := by
    obtain ⟨c, hmul⟩ := hc j k
    have hbr_mul : L.bracket E_eu (C.mul (coordField U j) (coordField U k)) =
        -C.mul (coordField U j) (coordField U k) := by
      change L.bracket E_eu (FM.mul (coordField U j) (coordField U k)) =
        -FM.mul (coordField U j) (coordField U k)
      rw [hmul, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hbr_coord, smul_neg]
    simp only [hmDefect, hbr_mul, hbr_coord, map_neg, LinearMap.neg_apply]; abel
  intro X Y
  rw [FM.tangentFAlgebroid.hertlingManinTensor_def]
  have hL : FM.tangentFAlgebroid.bracket = L.bracket :=
    congrArg LieAlgebroid.bracket FM.tangentFAlgebroid_toLieAlgebroid
  have hC : FM.tangentFAlgebroid.mul = C.mul :=
    congrArg CommAssocAlgebroid.mul FM.tangentFAlgebroid_toCommAssocAlgebroid
  rw [hL, hC]
  have hgoal := hmDefect_sum_mid_right L C Finset.univ E_eu (compFun X) (compFun Y) (coordField U)
    hP_basis
  have hgoal' : hmDefect L C E_eu X Y = C.mul X Y := by
    simpa only [sum_compFun_smul_coordField] using hgoal
  exact hgoal'

end FrameCriteria

end Papers.arxiv_2407_06368
