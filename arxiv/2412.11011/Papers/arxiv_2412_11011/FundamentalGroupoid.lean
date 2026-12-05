module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Santos Monteiro, "Algebraic
   Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces",
   arXiv:2412.11011 (v1), https://arxiv.org/abs/2412.11011v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11011.PastingHomotopy
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.CategoryTheory.Groupoid.Discrete

import Mathlib.Analysis.Real.Cardinality

/-!
# The Fundamental Groupoid and Fundamental Group of Limit Spaces

Relative path homotopies, currying/uncurrying on `[0, 1] × [0, 1]`, topological path-homotopy
comparison, Monteiro's `[0, 3]` three-fold path-pasting construction for associativity and
explicit unit/inverse homotopies, the fundamental groupoid `Π(X)` and functor `ConvCat ⥤ Grpd`
extending `TopCat ⥤ Grpd`, local uncountability of non-constant real paths and discreteness of
`Π(SeqReal)`, the fundamental group `π₁(X, x₀)`, and product isomorphisms for Section 3.3 of
`arXiv:2412.11011v1` (Rodrigo Santos Monteiro).

## Main declarations

- `Papers.arxiv_2412_11011.ConvergenceSpace.Path.Homotopy.uncurryEquiv`,
  `Path.ofTopPathEquiv`, `Path.Homotopy.ofTopHomotopyEquiv`, `Path.pathPasteThree`,
  `Path.Homotopy.hcomp`, `Path.Homotopy.transAssoc`, `Path.Homotopy.reflTrans`,
  `Path.Homotopy.transRefl`, `Path.Homotopy.transSymm`, `Path.Homotopy.symmTrans`,
  `Path.Homotopic.Quotient`: relative path homotopies and quotient operations.
- `Papers.arxiv_2412_11011.ConvergenceSpace.FundamentalGroupoid.instGroupoid`,
  `FundamentalGroupoid.map`, `FundamentalGroupoid.fundamentalGroupoidFunctor`,
  `FundamentalGroupoid.ofTopologicalSpaceIso`,
  `FundamentalGroupoid.fromTopCatCompFundamentalGroupoidFunctorIso`: groupoid structure,
  functoriality, and `TopCat` comparison isomorphism.
- `Papers.arxiv_2412_11011.Topology.exists_forall_nhds_not_countable_image`,
  `Topology.exists_forall_nhds_not_countable_image_of_continuous_real`,
  `Topology.SeqReal.path_apply_eq_source`,
  `Topology.SeqReal.seqRealFundamentalGroupoidIsoDiscrete`,
  `Topology.SeqReal.not_nonempty_seqRealFundamentalGroupoid_iso_real`: uncountable local image
  lemma and categorical discreteness of `Π(SeqReal)`.
- `Papers.arxiv_2412_11011.ConvergenceSpace.FundamentalGroup`,
  `FundamentalGroup.ofTopologicalSpaceMulEquiv`, `FundamentalGroupoid.prodEquivalence`,
  `FundamentalGroupoid.prodIso`, `FundamentalGroup.prodMulEquiv`: fundamental group and product
  isomorphisms.

## Source correspondence

- Preprint: Rodrigo Santos Monteiro, `arXiv:2412.11011v1` (`TCC-Arxiv.tex`, Section 3.3):
  `\label{sec3.3}`, `\label{gprod}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11011

open _root_.Filter _root_.Set _root_.Topology Topology
open scoped Filter

/-! ### Section 3.3: Relative Path Homotopies, `[0, 3]` Pasting, and Homotopy Quotient -/

section FundamentalGroupoidTheory

universe u v w

namespace ConvergenceSpace

open _root_.ConvergenceSpace

namespace Path

section TopBridgeAndUncurry

variable {X : Type u} [ConvergenceSpace X]

namespace Homotopy

/-- Uncurrying bijection between relative path homotopies `H : Path.Homotopy γ γ'` and
continuous maps `[0, 1] × [0, 1] → X` fixing `x` and `y` along vertical boundaries. -/
def uncurryEquiv {x y : X} {γ γ' : Path x y} :
    Path.Homotopy γ γ' ≃
      {K : @_root_.ConvergenceSpace.ContinuousMap (unitInterval × unitInterval) X
          (ofTopologicalSpace (unitInterval × unitInterval)) _ //
        (∀ s : unitInterval, K (0, s) = γ s) ∧ (∀ s : unitInterval, K (1, s) = γ' s) ∧
        (∀ t : unitInterval, K (t, 0) = x) ∧ (∀ t : unitInterval, K (t, 1) = y)} where
  toFun H :=
    let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
    let U := ConvergenceSpace.Homotopy.uncurryEquiv H.toHomotopy
    have hK : @IsContinuous (unitInterval × unitInterval) X
        (ofTopologicalSpace (unitInterval × unitInterval)) _ ⇑U.1 := by
      rw [ofTopologicalSpace_prod]; exact U.1.isContinuous
    ⟨@_root_.ConvergenceSpace.ContinuousMap.mk _ _
      (ofTopologicalSpace (unitInterval × unitInterval)) _ ⇑U.1 hK,
      U.2.1, U.2.2, H.prop_zero, H.prop_one⟩
  invFun K :=
    have hK0 : @IsContinuous (unitInterval × unitInterval) X
        (ofTopologicalSpace (unitInterval × unitInterval)) _ ⇑K.1 :=
      @_root_.ConvergenceSpace.ContinuousMap.isContinuous _ _
        (ofTopologicalSpace (unitInterval × unitInterval)) _ K.1
    let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
    have hK : @IsContinuous (unitInterval × unitInterval) X
        (@instConvergenceSpaceProd unitInterval unitInterval
          (ofTopologicalSpace unitInterval) (ofTopologicalSpace unitInterval)) _ ⇑K.1 := by
      rw [← ofTopologicalSpace_prod]; exact hK0
    { toHomotopy := ConvergenceSpace.Homotopy.uncurryEquiv.symm ⟨⟨⇑K.1, hK⟩, K.2.1, K.2.2.1⟩
      prop_zero := K.2.2.2.1
      prop_one := K.2.2.2.2 }
  left_inv _ := by ext t s; rfl
  right_inv _ := by apply Subtype.ext; ext ⟨t, s⟩; rfl

@[simp, grind =] theorem uncurryEquiv_apply {x y : X} {γ γ' : Path x y}
    (H : Path.Homotopy γ γ') (p : unitInterval × unitInterval) :
    (uncurryEquiv H).1 p = H p.1 p.2 := rfl

@[simp, grind =] theorem uncurryEquiv_symm_apply {x y : X} {γ γ' : Path x y}
    (K : {K : @_root_.ConvergenceSpace.ContinuousMap (unitInterval × unitInterval) X
        (ofTopologicalSpace (unitInterval × unitInterval)) _ //
      (∀ s : unitInterval, K (0, s) = γ s) ∧ (∀ s : unitInterval, K (1, s) = γ' s) ∧
      (∀ t : unitInterval, K (t, 0) = x) ∧ (∀ t : unitInterval, K (t, 1) = y)})
    (t s : unitInterval) : uncurryEquiv.symm K t s = K.1 (t, s) := rfl

/-- Construct a `Path.Homotopy` from an uncurried map `K : unitInterval × unitInterval → X`. -/
def ofUncurry {x y : X} {γ γ' : Path x y} (K : unitInterval × unitInterval → X)
    (hK : @IsContinuous (unitInterval × unitInterval) X
      (ofTopologicalSpace (unitInterval × unitInterval)) _ K)
    (h₀ : ∀ s : unitInterval, K (0, s) = γ s) (h₁ : ∀ s : unitInterval, K (1, s) = γ' s)
    (hx : ∀ t : unitInterval, K (t, 0) = x) (hy : ∀ t : unitInterval, K (t, 1) = y) :
    Path.Homotopy γ γ' :=
  uncurryEquiv.symm
    ⟨@_root_.ConvergenceSpace.ContinuousMap.mk _ _ (ofTopologicalSpace _) _ K hK,
      h₀, h₁, hx, hy⟩

@[simp, grind =] theorem ofUncurry_apply {x y : X} {γ γ' : Path x y}
    (K : unitInterval × unitInterval → X)
    (hK : @IsContinuous (unitInterval × unitInterval) X
      (ofTopologicalSpace (unitInterval × unitInterval)) _ K)
    (h₀ : ∀ s : unitInterval, K (0, s) = γ s) (h₁ : ∀ s : unitInterval, K (1, s) = γ' s)
    (hx : ∀ t : unitInterval, K (t, 0) = x) (hy : ∀ t : unitInterval, K (t, 1) = y)
    (t s : unitInterval) : ofUncurry K hK h₀ h₁ hx hy t s = K (t, s) := rfl

end Homotopy

/-- Bijection between paths in `(T, ofTopologicalSpace T)` and Mathlib's `_root_.Path a b`. -/
def ofTopPathEquiv {T : Type u} [TopologicalSpace T] {a b : T} :
    @ConvergenceSpace.Path T (ofTopologicalSpace T) a b ≃ _root_.Path a b where
  toFun γ :=
    let _ : ConvergenceSpace T := ofTopologicalSpace T
    { toFun := ⇑γ
      continuous_toFun := (isContinuous_ofTopologicalSpace_iff ⇑γ).mp γ.isContinuous
      source' := γ.source'
      target' := γ.target' }
  invFun p :=
    let _ : ConvergenceSpace T := ofTopologicalSpace T
    let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
    { toContinuousMap := ⟨⇑p, (isContinuous_ofTopologicalSpace_iff ⇑p).mpr p.continuous⟩
      source' := p.source
      target' := p.target }
  left_inv _ := by
    let _ : ConvergenceSpace T := ofTopologicalSpace T
    apply DFunLike.ext; intro _; rfl
  right_inv _ := by ext _; rfl

@[simp, grind =] theorem ofTopPathEquiv_apply {T : Type u} [TopologicalSpace T] {a b : T}
    (γ : @ConvergenceSpace.Path T (ofTopologicalSpace T) a b) (t : unitInterval) :
    ofTopPathEquiv γ t = @DFunLike.coe _ _ _ (@Path.instFunLike T (ofTopologicalSpace T) a b) γ t :=
  rfl

@[simp, grind =] theorem ofTopPathEquiv_symm_apply {T : Type u} [TopologicalSpace T] {a b : T}
    (p : _root_.Path a b) (t : unitInterval) :
    @DFunLike.coe _ _ _ (@Path.instFunLike T (ofTopologicalSpace T) a b) (ofTopPathEquiv.symm p) t =
      p t := rfl

@[simp] theorem ofTopPathEquiv_refl {T : Type u} [TopologicalSpace T] (a : T) :
    ofTopPathEquiv (@Path.refl T (ofTopologicalSpace T) a) = _root_.Path.refl a := by ext _; rfl

@[simp] theorem ofTopPathEquiv_symm {T : Type u} [TopologicalSpace T] {a b : T}
    (γ : @ConvergenceSpace.Path T (ofTopologicalSpace T) a b) :
    ofTopPathEquiv (@Path.symm T (ofTopologicalSpace T) a b γ) = (ofTopPathEquiv γ).symm := by
  ext _; rfl

@[simp] theorem ofTopPathEquiv_trans {T : Type u} [TopologicalSpace T] {a b c : T}
    (γ : @ConvergenceSpace.Path T (ofTopologicalSpace T) a b)
    (γ' : @ConvergenceSpace.Path T (ofTopologicalSpace T) b c) :
    ofTopPathEquiv (@Path.trans T (ofTopologicalSpace T) a b c γ γ') =
      (ofTopPathEquiv γ).trans (ofTopPathEquiv γ') := by
  let _ : ConvergenceSpace T := ofTopologicalSpace T
  ext t; rw [ofTopPathEquiv_apply, Path.trans_apply, _root_.Path.trans_apply, pathConcatFun_def]
  rfl

namespace Homotopy

/-- Bijection between limit-space relative path homotopies on `(T, ofTopologicalSpace T)` and
Mathlib topological `_root_.Path.Homotopy`. -/
def ofTopHomotopyEquiv {T : Type u} [TopologicalSpace T] {a b : T}
    {γ γ' : @ConvergenceSpace.Path T (ofTopologicalSpace T) a b} :
    @Path.Homotopy T (ofTopologicalSpace T) a b γ γ' ≃
      _root_.Path.Homotopy (ofTopPathEquiv γ) (ofTopPathEquiv γ') where
  toFun H :=
    let _ : ConvergenceSpace T := ofTopologicalSpace T
    let U := uncurryEquiv H
    have hU : @IsContinuous (unitInterval × unitInterval) T
        (ofTopologicalSpace (unitInterval × unitInterval)) (ofTopologicalSpace T) ⇑U.1 :=
      @_root_.ConvergenceSpace.ContinuousMap.isContinuous _ _
        (ofTopologicalSpace (unitInterval × unitInterval)) (ofTopologicalSpace T) U.1
    { toFun := ⇑U.1
      continuous_toFun := (isContinuous_ofTopologicalSpace_iff ⇑U.1).mp hU
      map_zero_left := U.2.1
      map_one_left := U.2.2.1
      prop' := fun t s hs ↦ by
        rcases hs with rfl | rfl
        · exact (U.2.2.2.1 t).trans γ.source'.symm
        · exact (U.2.2.2.2 t).trans γ.target'.symm }
  invFun F :=
    let _ : ConvergenceSpace T := ofTopologicalSpace T
    ofUncurry ⇑F ((isContinuous_ofTopologicalSpace_iff ⇑F).mpr F.continuous)
      (fun s ↦ F.apply_zero s) (fun s ↦ F.apply_one s)
      (fun t ↦ F.source t) (fun t ↦ F.target t)
  left_inv _ := by
    let _ : ConvergenceSpace T := ofTopologicalSpace T
    apply DFunLike.ext; intro t; ext s; rfl
  right_inv _ := by ext ⟨t, s⟩; rfl

end Homotopy

end TopBridgeAndUncurry

section PathPastingAndHomotopyOps

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [ConvergenceSpace X] [ConvergenceSpace Y] [ConvergenceSpace Z]

/-- Pairing of paths `γ₁ : Path x₀ x₁` and `γ₂ : Path y₀ y₁` into `Path (x₀, y₀) (x₁, y₁)`. -/
def prod {x₀ x₁ : X} {y₀ y₁ : Y} (γ₁ : Path x₀ x₁) (γ₂ : Path y₀ y₁) :
    Path (x₀, y₀) (x₁, y₁) where
  toContinuousMap :=
    let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
    ⟨fun t ↦ (γ₁ t, γ₂ t), γ₁.isContinuous.prodMk γ₂.isContinuous⟩
  source' := Prod.ext γ₁.source' γ₂.source'
  target' := Prod.ext γ₁.target' γ₂.target'

theorem prod_def {x₀ x₁ : X} {y₀ y₁ : Y} (γ₁ : Path x₀ x₁) (γ₂ : Path y₀ y₁) :
    ⇑(Path.prod γ₁ γ₂) = fun t ↦ (γ₁ t, γ₂ t) := rfl

@[simp, grind =] theorem prod_apply {x₀ x₁ : X} {y₀ y₁ : Y}
    (γ₁ : Path x₀ x₁) (γ₂ : Path y₀ y₁) (t : unitInterval) :
    Path.prod γ₁ γ₂ t = (γ₁ t, γ₂ t) := rfl

@[simp] theorem prod_refl (x : X) (y : Y) :
    Path.prod (Path.refl x) (Path.refl y) = Path.refl (x, y) := by
  apply DFunLike.ext; intro _; rfl

@[simp] theorem prod_trans {x₀ x₁ x₂ : X} {y₀ y₁ y₂ : Y}
    (γ₁ : Path x₀ x₁) (γ₁' : Path x₁ x₂) (γ₂ : Path y₀ y₁) (γ₂' : Path y₁ y₂) :
    Path.prod (γ₁.trans γ₁') (γ₂.trans γ₂') = (Path.prod γ₁ γ₂).trans (Path.prod γ₁' γ₂') := by
  apply DFunLike.ext; intro t; by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [prod_apply, trans_apply, trans_apply, trans_apply, pathConcatFun_of_le_half _ _ ht,
      pathConcatFun_of_le_half _ _ ht, pathConcatFun_of_le_half _ _ ht, prod_apply]
  · have ht' := not_le.mp ht
    rw [prod_apply, trans_apply, trans_apply, trans_apply, pathConcatFun_of_half_lt _ _ ht',
      pathConcatFun_of_half_lt _ _ ht', pathConcatFun_of_half_lt _ _ ht', prod_apply]

/-- Two-segment un-reparametrized pasting `[0, 2] → X` of `γ` on `[0, 1]` and `γ'(· - 1)` on
`[1, 2]`. -/
noncomputable def pathPasteTwo {w x y : X} (γ : Path w x) (γ' : Path x y)
    (t : Set.Icc (0 : ℝ) 2) : X :=
  if h : (t : ℝ) ≤ 1 then γ ⟨(t : ℝ), t.2.1, h⟩
  else γ' ⟨(t : ℝ) - 1, by linarith [not_le.mp h], by linarith [t.2.2]⟩

theorem pathPasteTwo_of_le_one {w x y : X} (γ : Path w x) (γ' : Path x y)
    {t : Set.Icc (0 : ℝ) 2} (ht : (t : ℝ) ≤ 1) :
    pathPasteTwo γ γ' t = γ ⟨(t : ℝ), t.2.1, ht⟩ :=
  dite_eq_left_of_eq_true (eq_true ht)

theorem pathPasteTwo_of_one_le {w x y : X} (γ : Path w x) (γ' : Path x y)
    {t : Set.Icc (0 : ℝ) 2} (ht : 1 ≤ (t : ℝ)) :
    pathPasteTwo γ γ' t = γ' ⟨(t : ℝ) - 1, by linarith, by linarith [t.2.2]⟩ := by
  by_cases hle : (t : ℝ) ≤ 1
  · rw [pathPasteTwo_of_le_one γ γ' hle,
      show (⟨(t : ℝ), t.2.1, hle⟩ : unitInterval) = 1 by ext; exact le_antisymm hle ht,
      show (⟨(t : ℝ) - 1, by linarith, by linarith [t.2.2]⟩ : unitInterval) = 0 by
        ext; change (t : ℝ) - 1 = 0; linarith,
      γ.apply_one, γ'.apply_zero]
  · exact dite_eq_right_of_eq_false (eq_false hle)

theorem isContinuous_pathPasteTwo {w x y : X} (γ : Path w x) (γ' : Path x y) :
    @IsContinuous ↥(Set.Icc (0 : ℝ) 2) X (ofTopologicalSpace _) _ (pathPasteTwo γ γ') := by
  let _ : ConvergenceSpace ↥(Set.Icc (0 : ℝ) 2) := ofTopologicalSpace _
  let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
  let A : Set ↥(Set.Icc (0 : ℝ) 2) := {t | (t : ℝ) ≤ 1}
  let B : Set ↥(Set.Icc (0 : ℝ) 2) := {t | 1 ≤ (t : ℝ)}
  refine isContinuous_of_isClosed_cover
    (isClosed_ofTopologicalSpace_iff.mpr (isClosed_le continuous_subtype_val continuous_const))
    (isClosed_ofTopologicalSpace_iff.mpr (isClosed_le continuous_const continuous_subtype_val))
    (eq_univ_of_forall fun t ↦ le_total (t : ℝ) 1) ?_ ?_
  · rw [subspace_ofTopologicalSpace]
    let _ : ConvergenceSpace ↥A := ofTopologicalSpace ↥A
    let pL : ↥A → unitInterval := fun t ↦ ⟨(t.1 : ℝ), t.1.2.1, t.2⟩
    rw [show A.domRestrict (pathPasteTwo γ γ') = ⇑γ ∘ pL from
      funext fun t ↦ pathPasteTwo_of_le_one γ γ' t.2]
    exact γ.isContinuous.comp ((isContinuous_ofTopologicalSpace_iff pL).mpr
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))
  · rw [subspace_ofTopologicalSpace]
    let _ : ConvergenceSpace ↥B := ofTopologicalSpace ↥B
    let pR : ↥B → unitInterval := fun t ↦
      ⟨(t.1 : ℝ) - 1, sub_nonneg.mpr t.2, by linarith [t.1.2.2]⟩
    rw [show B.domRestrict (pathPasteTwo γ γ') = ⇑γ' ∘ pR from
      funext fun t ↦ pathPasteTwo_of_one_le γ γ' t.2]
    exact γ'.isContinuous.comp ((isContinuous_ofTopologicalSpace_iff pR).mpr
      (Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const) _))

/-- Monteiro's three-segment un-reparametrized pasting `Γ : [0, 3] → X` (`TCC-Arxiv.tex:1924`). -/
noncomputable def pathPasteThree {w x y z : X} (γ : Path w x) (γ' : Path x y) (γ'' : Path y z)
    (t : Set.Icc (0 : ℝ) 3) : X :=
  if h : (t : ℝ) ≤ 2 then pathPasteTwo γ γ' ⟨(t : ℝ), t.2.1, h⟩
  else γ'' ⟨(t : ℝ) - 2, by linarith [not_le.mp h], by linarith [t.2.2]⟩

theorem pathPasteThree_of_le_one {w x y z : X} (γ : Path w x) (γ' : Path x y) (γ'' : Path y z)
    {t : Set.Icc (0 : ℝ) 3} (ht : (t : ℝ) ≤ 1) :
    pathPasteThree γ γ' γ'' t = γ ⟨(t : ℝ), t.2.1, ht⟩ := by
  rw [pathPasteThree, dite_eq_left_of_eq_true (eq_true (show (t : ℝ) ≤ 2 by linarith))]
  exact pathPasteTwo_of_le_one γ γ' ht

theorem pathPasteThree_of_one_le_le_two {w x y z : X} (γ : Path w x) (γ' : Path x y)
    (γ'' : Path y z) {t : Set.Icc (0 : ℝ) 3} (ht1 : 1 ≤ (t : ℝ)) (ht2 : (t : ℝ) ≤ 2) :
    pathPasteThree γ γ' γ'' t = γ' ⟨(t : ℝ) - 1, by linarith, by linarith⟩ := by
  rw [pathPasteThree, dite_eq_left_of_eq_true (eq_true ht2)]
  exact pathPasteTwo_of_one_le γ γ' ht1

theorem pathPasteThree_of_two_le {w x y z : X} (γ : Path w x) (γ' : Path x y) (γ'' : Path y z)
    {t : Set.Icc (0 : ℝ) 3} (ht : 2 ≤ (t : ℝ)) :
    pathPasteThree γ γ' γ'' t = γ'' ⟨(t : ℝ) - 2, by linarith, by linarith [t.2.2]⟩ := by
  by_cases hle : (t : ℝ) ≤ 2
  · rw [pathPasteThree_of_one_le_le_two γ γ' γ'' (by linarith) hle,
      show (⟨(t : ℝ) - 1, by linarith, by linarith⟩ : unitInterval) = 1 by
        ext; change (t : ℝ) - 1 = 1; linarith,
      show (⟨(t : ℝ) - 2, by linarith, by linarith [t.2.2]⟩ : unitInterval) = 0 by
        ext; change (t : ℝ) - 2 = 0; linarith,
      γ'.apply_one, γ''.apply_zero]
  · exact dite_eq_right_of_eq_false (eq_false hle)

/-- Continuity of Monteiro's three-segment pasted map `pathPasteThree γ γ' γ''` on `[0, 3]`. -/
theorem isContinuous_pathPasteThree {w x y z : X} (γ : Path w x) (γ' : Path x y)
    (γ'' : Path y z) :
    @IsContinuous ↥(Set.Icc (0 : ℝ) 3) X (ofTopologicalSpace _) _ (pathPasteThree γ γ' γ'') := by
  let _ : ConvergenceSpace ↥(Set.Icc (0 : ℝ) 2) := ofTopologicalSpace _
  let _ : ConvergenceSpace ↥(Set.Icc (0 : ℝ) 3) := ofTopologicalSpace _
  let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
  let A : Set ↥(Set.Icc (0 : ℝ) 3) := {t | (t : ℝ) ≤ 2}
  let B : Set ↥(Set.Icc (0 : ℝ) 3) := {t | 2 ≤ (t : ℝ)}
  refine isContinuous_of_isClosed_cover
    (isClosed_ofTopologicalSpace_iff.mpr (isClosed_le continuous_subtype_val continuous_const))
    (isClosed_ofTopologicalSpace_iff.mpr (isClosed_le continuous_const continuous_subtype_val))
    (eq_univ_of_forall fun t ↦ le_total (t : ℝ) 2) ?_ ?_
  · rw [subspace_ofTopologicalSpace]
    let _ : ConvergenceSpace ↥A := ofTopologicalSpace ↥A
    let pL : ↥A → Set.Icc (0 : ℝ) 2 := fun t ↦ ⟨(t.1 : ℝ), t.1.2.1, t.2⟩
    rw [show A.domRestrict (pathPasteThree γ γ' γ'') = pathPasteTwo γ γ' ∘ pL from
      funext fun t ↦ dite_eq_left_of_eq_true (eq_true t.2)]
    exact (isContinuous_pathPasteTwo γ γ').comp ((isContinuous_ofTopologicalSpace_iff pL).mpr
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))
  · rw [subspace_ofTopologicalSpace]
    let _ : ConvergenceSpace ↥B := ofTopologicalSpace ↥B
    let pR : ↥B → unitInterval := fun t ↦
      ⟨(t.1 : ℝ) - 2, sub_nonneg.mpr t.2, by linarith [t.1.2.2]⟩
    rw [show B.domRestrict (pathPasteThree γ γ' γ'') = ⇑γ'' ∘ pR from
      funext fun t ↦ pathPasteThree_of_two_le γ γ' γ'' t.2]
    exact γ''.isContinuous.comp ((isContinuous_ofTopologicalSpace_iff pR).mpr
      (Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const) _))

namespace Homotopy

/-- Constant relative path homotopy on `γ : Path x y`. -/
def refl {x y : X} (γ : Path x y) : Path.Homotopy γ γ where
  toHomotopy := @ConvergenceSpace.Homotopy.refl unitInterval X
    (ofTopologicalSpace unitInterval) _ γ.toContinuousMap
  prop_zero _ := γ.source'
  prop_one _ := γ.target'

@[simp, grind =] theorem refl_apply {x y : X} (γ : Path x y) (t s : unitInterval) :
    Path.Homotopy.refl γ t s = γ s := rfl

/-- Time-reversed relative path homotopy from `γ'` to `γ`. -/
def symm {x y : X} {γ γ' : Path x y} (H : Path.Homotopy γ γ') : Path.Homotopy γ' γ where
  toHomotopy := @ConvergenceSpace.Homotopy.symm unitInterval X
    (ofTopologicalSpace unitInterval) _ _ _ H.toHomotopy
  prop_zero t := H.prop_zero (unitInterval.symm t)
  prop_one t := H.prop_one (unitInterval.symm t)

@[simp, grind =] theorem symm_apply {x y : X} {γ γ' : Path x y} (H : Path.Homotopy γ γ')
    (t s : unitInterval) : H.symm t s = H (unitInterval.symm t) s := rfl

/-- Vertical concatenation of relative path homotopies. -/
noncomputable def trans {x y : X} {γ₁ γ₂ γ₃ : Path x y}
    (H : Path.Homotopy γ₁ γ₂) (G : Path.Homotopy γ₂ γ₃) : Path.Homotopy γ₁ γ₃ where
  toHomotopy := @ConvergenceSpace.Homotopy.trans unitInterval X
    (ofTopologicalSpace unitInterval) _ _ _ _ H.toHomotopy G.toHomotopy
  prop_zero t := by
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [@ConvergenceSpace.Homotopy.trans_of_le_half unitInterval X
        (ofTopologicalSpace unitInterval) _ _ _ _ H.toHomotopy G.toHomotopy _ ht]
      exact H.prop_zero _
    · rw [@ConvergenceSpace.Homotopy.trans_of_half_le unitInterval X
        (ofTopologicalSpace unitInterval) _ _ _ _ H.toHomotopy G.toHomotopy _ (not_le.mp ht).le]
      exact G.prop_zero _
  prop_one t := by
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [@ConvergenceSpace.Homotopy.trans_of_le_half unitInterval X
        (ofTopologicalSpace unitInterval) _ _ _ _ H.toHomotopy G.toHomotopy _ ht]
      exact H.prop_one _
    · rw [@ConvergenceSpace.Homotopy.trans_of_half_le unitInterval X
        (ofTopologicalSpace unitInterval) _ _ _ _ H.toHomotopy G.toHomotopy _ (not_le.mp ht).le]
      exact G.prop_one _

/-- Cast of `H : Path.Homotopy γ₀ γ₁` along path equalities `γ₀ = δ₀` and `γ₁ = δ₁`. -/
def cast {x y : X} {γ₀ γ₁ δ₀ δ₁ : Path x y} (H : Path.Homotopy γ₀ γ₁)
    (h₀ : γ₀ = δ₀) (h₁ : γ₁ = δ₁) : Path.Homotopy δ₀ δ₁ :=
  let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
  { toHomotopy := ⟨H.toHomotopy.toContinuousMap,
      H.toHomotopy.map_zero.trans (congrArg Path.toContinuousMap h₀),
      H.toHomotopy.map_one.trans (congrArg Path.toContinuousMap h₁)⟩
    prop_zero := H.prop_zero
    prop_one := H.prop_one }

@[simp, grind =] theorem cast_apply {x y : X} {γ₀ γ₁ δ₀ δ₁ : Path x y} (H : Path.Homotopy γ₀ γ₁)
    (h₀ : γ₀ = δ₀) (h₁ : γ₁ = δ₁) (t s : unitInterval) :
    H.cast h₀ h₁ t s = H t s := rfl

/-- Pushforward of `H : Path.Homotopy γ γ'` along `f : ContinuousMap X Y`. -/
def map {x y : X} {γ γ' : Path x y} (H : Path.Homotopy γ γ')
    (f : _root_.ConvergenceSpace.ContinuousMap X Y) :
    Path.Homotopy (Path.map f γ) (Path.map f γ') where
  toHomotopy := @ConvergenceSpace.Homotopy.compLeft unitInterval X Y
    (ofTopologicalSpace unitInterval) _ _ _ _ H.toHomotopy f
  prop_zero t := congrArg (⇑f) (H.prop_zero t)
  prop_one t := congrArg (⇑f) (H.prop_one t)

@[simp, grind =] theorem map_apply {x y : X} {γ γ' : Path x y} (H : Path.Homotopy γ γ')
    (f : _root_.ConvergenceSpace.ContinuousMap X Y) (t s : unitInterval) :
    H.map f t s = f (H t s) := rfl

/-- Path-reversal congruence `Path.Homotopy γ.symm γ'.symm` induced by `H`. -/
def symm₂ {x y : X} {γ γ' : Path x y} (H : Path.Homotopy γ γ') :
    Path.Homotopy γ.symm γ'.symm :=
  let _ : ConvergenceSpace (unitInterval × unitInterval) :=
    ofTopologicalSpace (unitInterval × unitInterval)
  have hcont : Continuous (fun p : unitInterval × unitInterval ↦ (p.1, unitInterval.symm p.2)) :=
    continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)
  ofUncurry (fun p ↦ (uncurryEquiv H).1 (p.1, unitInterval.symm p.2))
    ((uncurryEquiv H).1.isContinuous.comp ((isContinuous_ofTopologicalSpace_iff _).mpr hcont))
    (fun s ↦ (uncurryEquiv H).2.1 (unitInterval.symm s))
    (fun s ↦ (uncurryEquiv H).2.2.1 (unitInterval.symm s))
    (fun t ↦ by
      change H t (unitInterval.symm 0) = y; rw [unitInterval.symm_zero, H.apply_one_right])
    (fun t ↦ by
      change H t (unitInterval.symm 1) = x; rw [unitInterval.symm_one, H.apply_zero_right])

@[simp, grind =] theorem symm₂_apply {x y : X} {γ γ' : Path x y} (H : Path.Homotopy γ γ')
    (t s : unitInterval) : H.symm₂ t s = H t (unitInterval.symm s) := rfl

/-- Product of relative path homotopies. -/
def prod {x₀ x₁ : X} {y₀ y₁ : Y} {γ₁ γ₁' : Path x₀ x₁} {γ₂ γ₂' : Path y₀ y₁}
    (H₁ : Path.Homotopy γ₁ γ₁') (H₂ : Path.Homotopy γ₂ γ₂') :
    Path.Homotopy (Path.prod γ₁ γ₂) (Path.prod γ₁' γ₂') :=
  let _ : ConvergenceSpace (unitInterval × unitInterval) :=
    ofTopologicalSpace (unitInterval × unitInterval)
  ofUncurry (fun p ↦ ((uncurryEquiv H₁).1 p, (uncurryEquiv H₂).1 p))
    ((uncurryEquiv H₁).1.isContinuous.prodMk (uncurryEquiv H₂).1.isContinuous)
    (fun s ↦ Prod.ext ((uncurryEquiv H₁).2.1 s) ((uncurryEquiv H₂).2.1 s))
    (fun s ↦ Prod.ext ((uncurryEquiv H₁).2.2.1 s) ((uncurryEquiv H₂).2.2.1 s))
    (fun t ↦ Prod.ext (H₁.prop_zero t) (H₂.prop_zero t))
    (fun t ↦ Prod.ext (H₁.prop_one t) (H₂.prop_one t))

@[simp, grind =] theorem prod_apply {x₀ x₁ : X} {y₀ y₁ : Y} {γ₁ γ₁' : Path x₀ x₁}
    {γ₂ γ₂' : Path y₀ y₁} (H₁ : Path.Homotopy γ₁ γ₁') (H₂ : Path.Homotopy γ₂ γ₂')
    (t s : unitInterval) : H₁.prod H₂ t s = (H₁ t s, H₂ t s) := rfl

/-- Horizontal concatenation `G.hcomp H` (`t ↦ (G.evalAt t).trans (H.evalAt t)`,
`TCC-Arxiv.tex:1897-1907`), proved via the Pasting Lemma on `[0, 1] × [0, 1/2]` and
`[0, 1] × [1/2, 1]`. -/
noncomputable def hcomp {x y z : X} {γ γ' : Path x y} {ρ ρ' : Path y z}
    (G : Path.Homotopy γ γ') (H : Path.Homotopy ρ ρ') :
    Path.Homotopy (γ.trans ρ) (γ'.trans ρ') := by
  let I2 := unitInterval × unitInterval
  let _ : ConvergenceSpace I2 := ofTopologicalSpace I2
  let K : I2 → X := fun p ↦ ((G.evalAt p.1).trans (H.evalAt p.1)) p.2
  let A : Set I2 := {p | (p.2 : ℝ) ≤ 1 / 2}
  let B : Set I2 := {p | 1 / 2 ≤ (p.2 : ℝ)}
  have hfA : @IsContinuous ↥A X (subspace A) _ (A.domRestrict K) := by
    rw [subspace_ofTopologicalSpace]
    let _ : ConvergenceSpace ↥A := ofTopologicalSpace ↥A
    let pL : ↥A → I2 := fun q ↦
      (q.1.1, ⟨2 * (q.1.2 : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨q.1.2.2.1, q.2⟩⟩)
    rw [show A.domRestrict K = ⇑(uncurryEquiv G).1 ∘ pL from
      funext fun q ↦ Path.trans_of_le_half (G.evalAt q.1.1) (H.evalAt q.1.1) q.2]
    exact (uncurryEquiv G).1.isContinuous.comp ((isContinuous_ofTopologicalSpace_iff pL).mpr
      ((continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk
        (continuous_const.mul (continuous_snd.comp continuous_subtype_val).subtype_val) _)))
  have hfB : @IsContinuous ↥B X (subspace B) _ (B.domRestrict K) := by
    rw [subspace_ofTopologicalSpace]
    let _ : ConvergenceSpace ↥B := ofTopologicalSpace ↥B
    let pR : ↥B → I2 := fun q ↦
      (q.1.1, ⟨2 * (q.1.2 : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨q.2, q.1.2.2.2⟩⟩)
    rw [show B.domRestrict K = ⇑(uncurryEquiv H).1 ∘ pR from
      funext fun q ↦ Path.trans_of_half_le (G.evalAt q.1.1) (H.evalAt q.1.1) q.2]
    exact (uncurryEquiv H).1.isContinuous.comp ((isContinuous_ofTopologicalSpace_iff pR).mpr
      ((continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk
        ((continuous_const.mul (continuous_snd.comp continuous_subtype_val).subtype_val).sub
          continuous_const) _)))
  have hA : ConvergenceSpace.IsClosed A :=
    isClosed_ofTopologicalSpace_iff.mpr (isClosed_le continuous_snd.subtype_val continuous_const)
  have hB : ConvergenceSpace.IsClosed B :=
    isClosed_ofTopologicalSpace_iff.mpr (isClosed_le continuous_const continuous_snd.subtype_val)
  exact ofUncurry K
    (isContinuous_of_isClosed_cover hA hB
      (eq_univ_of_forall fun p ↦ le_total (p.2 : ℝ) (1 / 2)) hfA hfB)
    (fun s ↦ by dsimp only [K]; rw [G.evalAt_zero, H.evalAt_zero])
    (fun s ↦ by dsimp only [K]; rw [G.evalAt_one, H.evalAt_one])
    (fun t ↦ ((G.evalAt t).trans (H.evalAt t)).apply_zero)
    (fun t ↦ ((G.evalAt t).trans (H.evalAt t)).apply_one)

/-- Associativity relative homotopy `((γ * γ') * γ'') ≃_{w, z} (γ * (γ' * γ''))` constructed via
Monteiro's `[0, 3]` three-fold path-pasting map `pathPasteThree` (`TCC-Arxiv.tex:1921-1947`). -/
noncomputable def transAssoc {w x y z : X} (γ : Path w x) (γ' : Path x y) (γ'' : Path y z) :
    Path.Homotopy ((γ.trans γ').trans γ'') (γ.trans (γ'.trans γ'')) := by
  let _ : ConvergenceSpace ↥(Set.Icc (0 : ℝ) 3) := ofTopologicalSpace _
  let _ : ConvergenceSpace (unitInterval × unitInterval) := ofTopologicalSpace _
  let pL : unitInterval → Set.Icc (0 : ℝ) 3 := fun t ↦
    ⟨min (4 * (t : ℝ)) (2 * (t : ℝ) + 1),
      le_min (by linarith [t.2.1]) (by linarith [t.2.1]), min_le_of_right_le (by linarith [t.2.2])⟩
  let pR : unitInterval → Set.Icc (0 : ℝ) 3 := fun t ↦
    ⟨max (2 * (t : ℝ)) (4 * (t : ℝ) - 1),
      le_max_of_le_left (by linarith [t.2.1]), max_le (by linarith [t.2.2]) (by linarith [t.2.2])⟩
  have hpL : Continuous pL := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).min
      ((continuous_const.mul continuous_subtype_val).add continuous_const)) _
  have hpR : Continuous pR := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).max
      ((continuous_const.mul continuous_subtype_val).sub continuous_const)) _
  let F : unitInterval × unitInterval → Set.Icc (0 : ℝ) 3 := fun p ↦
    ⟨(1 - (p.1 : ℝ)) * (pL p.2 : ℝ) + (p.1 : ℝ) * (pR p.2 : ℝ),
      add_nonneg (mul_nonneg (by linarith [p.1.2.2]) (pL p.2).2.1)
        (mul_nonneg p.1.2.1 (pR p.2).2.1),
      by nlinarith [p.1.2.1, p.1.2.2, (pL p.2).2.2, (pR p.2).2.2]⟩
  have hF : Continuous F := Continuous.subtype_mk
    (((continuous_const.sub continuous_fst.subtype_val).mul (hpL.comp continuous_snd).subtype_val)
      |>.add (continuous_fst.subtype_val.mul (hpR.comp continuous_snd).subtype_val)) _
  refine ofUncurry (pathPasteThree γ γ' γ'' ∘ F)
    ((isContinuous_pathPasteThree γ γ' γ'').comp ((isContinuous_ofTopologicalSpace_iff F).mpr hF))
    (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
  · have hF0 : F (0, t) = pL t := by ext; change (1 - (0 : ℝ)) * _ + (0 : ℝ) * _ = _; ring
    change pathPasteThree γ γ' γ'' (F (0, t)) = _; rw [hF0]
    by_cases h2 : (t : ℝ) ≤ 1 / 2
    · have hmin : (pL t : ℝ) = 4 * (t : ℝ) := min_eq_left (by linarith)
      rw [Path.trans_of_le_half _ _ h2]
      by_cases h4 : (t : ℝ) ≤ 1 / 4
      · rw [pathPasteThree_of_le_one γ γ' γ'' (by linarith),
          Path.trans_of_le_half γ γ' (show 2 * (t : ℝ) ≤ 1 / 2 by linarith)]
        congr 1; ext; exact hmin.trans (by ring)
      · rw [pathPasteThree_of_one_le_le_two γ γ' γ'' (by linarith) (by linarith),
          Path.trans_of_half_le γ γ' (show 1 / 2 ≤ 2 * (t : ℝ) by linarith)]
        congr 1; ext; change (pL t : ℝ) - 1 = 2 * (2 * (t : ℝ)) - 1; rw [hmin]; ring
    · have hmin : (pL t : ℝ) = 2 * (t : ℝ) + 1 := min_eq_right (by linarith)
      rw [pathPasteThree_of_two_le γ γ' γ'' (by linarith),
        Path.trans_of_half_le _ _ (not_le.mp h2).le]
      congr 1; ext; change (pL t : ℝ) - 2 = 2 * (t : ℝ) - 1; rw [hmin]; ring
  · have hF1 : F (1, t) = pR t := by ext; change (1 - (1 : ℝ)) * _ + (1 : ℝ) * _ = _; ring
    change pathPasteThree γ γ' γ'' (F (1, t)) = _; rw [hF1]
    by_cases h2 : (t : ℝ) ≤ 1 / 2
    · have hmax : (pR t : ℝ) = 2 * (t : ℝ) := max_eq_left (by linarith)
      rw [pathPasteThree_of_le_one γ γ' γ'' (by linarith), Path.trans_of_le_half _ _ h2]
      congr 1; ext; exact hmax
    · have hmax : (pR t : ℝ) = 4 * (t : ℝ) - 1 := max_eq_right (by linarith)
      rw [Path.trans_of_half_le _ _ (not_le.mp h2).le]
      by_cases h34 : (t : ℝ) ≤ 3 / 4
      · rw [pathPasteThree_of_one_le_le_two γ γ' γ'' (by linarith) (by linarith),
          Path.trans_of_le_half γ' γ'' (show 2 * (t : ℝ) - 1 ≤ 1 / 2 by linarith)]
        congr 1; ext; change (pR t : ℝ) - 1 = 2 * (2 * (t : ℝ) - 1); rw [hmax]; ring
      · rw [pathPasteThree_of_two_le γ γ' γ'' (by linarith),
          Path.trans_of_half_le γ' γ'' (show 1 / 2 ≤ 2 * (t : ℝ) - 1 by linarith)]
        congr 1; ext; change (pR t : ℝ) - 2 = 2 * (2 * (t : ℝ) - 1) - 1; rw [hmax]; ring
  · have h0 : (F (t, 0) : ℝ) = 0 := by
      change (1 - (t : ℝ)) * min (4 * (0 : ℝ)) (2 * (0 : ℝ) + 1) +
        (t : ℝ) * max (2 * (0 : ℝ)) (4 * (0 : ℝ) - 1) = 0
      rw [min_eq_left (by norm_num), max_eq_left (by norm_num)]; ring
    change pathPasteThree γ γ' γ'' (F (t, 0)) = w
    rw [pathPasteThree_of_le_one γ γ' γ'' (by linarith)]
    exact (congrArg (⇑γ) (Subtype.ext h0)).trans γ.apply_zero
  · have h3 : (F (t, 1) : ℝ) = 3 := by
      change (1 - (t : ℝ)) * min (4 * (1 : ℝ)) (2 * (1 : ℝ) + 1) +
        (t : ℝ) * max (2 * (1 : ℝ)) (4 * (1 : ℝ) - 1) = 3
      rw [min_eq_right (by norm_num), max_eq_right (by norm_num)]; ring
    change pathPasteThree γ γ' γ'' (F (t, 1)) = z
    rw [pathPasteThree_of_two_le γ γ' γ'' (by linarith)]
    exact (congrArg (⇑γ'') (Subtype.ext (by
      change (F (t, 1) : ℝ) - 2 = 1; linarith))).trans γ''.apply_one

/-- Left-unit relative path homotopy `((Path.refl x).trans γ) ≃_{x, y} γ` (`TCC-Arxiv.tex:1949`). -/
noncomputable def reflTrans {x y : X} (γ : Path x y) :
    Path.Homotopy ((Path.refl x).trans γ) γ := by
  let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
  let _ : ConvergenceSpace (unitInterval × unitInterval) := ofTopologicalSpace _
  let r : unitInterval × unitInterval → unitInterval := fun p ↦
    ⟨max 0 ((2 * (p.2 : ℝ) + (p.1 : ℝ) - 1) / ((p.1 : ℝ) + 1)), le_max_left _ _,
      max_le zero_le_one ((div_le_one (by linarith [p.1.2.1])).mpr (by linarith [p.2.2.2]))⟩
  have hr : Continuous r := Continuous.subtype_mk (continuous_const.max
    ((((continuous_const.mul continuous_snd.subtype_val).add continuous_fst.subtype_val).sub
      continuous_const).div (continuous_fst.subtype_val.add continuous_const)
        fun p ↦ by change (p.1 : ℝ) + 1 ≠ 0; linarith [p.1.2.1])) _
  refine ofUncurry (⇑γ ∘ r) (γ.isContinuous.comp ((isContinuous_ofTopologicalSpace_iff r).mpr hr))
    (fun s ↦ ?_) (fun s ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
  · by_cases hs : (s : ℝ) ≤ 1 / 2
    · rw [Path.trans_of_le_half _ _ hs, Path.refl_apply]
      exact (congrArg (⇑γ) (Subtype.ext (max_eq_left
        (show (2 * (s : ℝ) + 0 - 1) / (0 + 1) ≤ 0 by linarith)))).trans γ.apply_zero
    · rw [Path.trans_of_half_le _ _ (not_le.mp hs).le]
      exact congrArg (⇑γ) (Subtype.ext (by
        change max 0 ((2 * (s : ℝ) + 0 - 1) / (0 + 1)) = 2 * (s : ℝ) - 1
        exact (max_eq_right (by linarith)).trans (by ring)))
  · exact congrArg (⇑γ) (Subtype.ext (by
      change max 0 ((2 * (s : ℝ) + 1 - 1) / (1 + 1)) = (s : ℝ)
      rw [show (2 * (s : ℝ) + 1 - 1) / (1 + 1) = (s : ℝ) by ring]; exact max_eq_right s.2.1))
  · exact (congrArg (⇑γ) (Subtype.ext (by
      change max 0 ((2 * (0 : ℝ) + (t : ℝ) - 1) / ((t : ℝ) + 1)) = 0
      exact max_eq_left
        (div_nonpos_of_nonpos_of_nonneg (by linarith [t.2.2]) (by linarith [t.2.1]))))).trans
      γ.apply_zero
  · exact (congrArg (⇑γ) (Subtype.ext (by
      change max 0 ((2 * (1 : ℝ) + (t : ℝ) - 1) / ((t : ℝ) + 1)) = 1
      rw [show 2 * (1 : ℝ) + (t : ℝ) - 1 = (t : ℝ) + 1 by ring, div_self (by linarith [t.2.1])]
      exact max_eq_right zero_le_one))).trans γ.apply_one

/-- Right-unit relative path homotopy `(γ.trans (Path.refl y)) ≃_{x, y} γ` (`TCC-Arxiv.tex:1957`).
-/
noncomputable def transRefl {x y : X} (γ : Path x y) :
    Path.Homotopy (γ.trans (Path.refl y)) γ := by
  let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
  let _ : ConvergenceSpace (unitInterval × unitInterval) := ofTopologicalSpace _
  let r : unitInterval × unitInterval → unitInterval := fun p ↦
    ⟨min 1 (2 * (p.2 : ℝ) / ((p.1 : ℝ) + 1)),
      le_min zero_le_one (div_nonneg (by linarith [p.2.2.1]) (by linarith [p.1.2.1])),
      min_le_left _ _⟩
  have hr : Continuous r := Continuous.subtype_mk (continuous_const.min
    ((continuous_const.mul continuous_snd.subtype_val).div
      (continuous_fst.subtype_val.add continuous_const)
      fun p ↦ by change (p.1 : ℝ) + 1 ≠ 0; linarith [p.1.2.1])) _
  refine ofUncurry (⇑γ ∘ r) (γ.isContinuous.comp ((isContinuous_ofTopologicalSpace_iff r).mpr hr))
    (fun s ↦ ?_) (fun s ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
  · by_cases hs : (s : ℝ) ≤ 1 / 2
    · rw [Path.trans_of_le_half _ _ hs]
      exact congrArg (⇑γ) (Subtype.ext (by
        change min 1 (2 * (s : ℝ) / (0 + 1)) = 2 * (s : ℝ)
        exact (min_eq_right (by linarith)).trans (by ring)))
    · rw [Path.trans_of_half_le _ _ (not_le.mp hs).le, Path.refl_apply]
      exact (congrArg (⇑γ) (Subtype.ext (min_eq_left
        (show 1 ≤ 2 * (s : ℝ) / (0 + 1) by linarith)))).trans γ.apply_one
  · exact congrArg (⇑γ) (Subtype.ext (by
      change min 1 (2 * (s : ℝ) / (1 + 1)) = (s : ℝ)
      rw [show 2 * (s : ℝ) / (1 + 1) = (s : ℝ) by ring]; exact min_eq_right s.2.2))
  · exact (congrArg (⇑γ) (Subtype.ext (by
      change min 1 (2 * (0 : ℝ) / ((t : ℝ) + 1)) = 0
      rw [mul_zero, zero_div]; exact min_eq_right zero_le_one))).trans γ.apply_zero
  · exact (congrArg (⇑γ) (Subtype.ext (by
      change min 1 (2 * (1 : ℝ) / ((t : ℝ) + 1)) = 1
      exact min_eq_left ((le_div_iff₀ (by linarith [t.2.1])).mpr (by linarith [t.2.2]))))).trans
      γ.apply_one

/-- Right-inverse relative path homotopy `(γ.trans γ.symm) ≃_{x, x} Path.refl x`
(`TCC-Arxiv.tex:1969-1974`). -/
noncomputable def transSymm {x y : X} (γ : Path x y) :
    Path.Homotopy (γ.trans γ.symm) (Path.refl x) := by
  let _ : ConvergenceSpace unitInterval := ofTopologicalSpace unitInterval
  let _ : ConvergenceSpace (unitInterval × unitInterval) := ofTopologicalSpace _
  let r : unitInterval × unitInterval → unitInterval := fun p ↦
    ⟨2 * (p.1 : ℝ) * min (p.2 : ℝ) (1 - (p.2 : ℝ)),
      mul_nonneg (by linarith [p.1.2.1]) (le_min p.2.2.1 (by linarith [p.2.2.2])), by
        have hm : min (p.2 : ℝ) (1 - (p.2 : ℝ)) ≤ 1 / 2 := by
          by_cases h : (p.2 : ℝ) ≤ 1 / 2
          · exact min_le_of_left_le h
          · exact min_le_of_right_le (by linarith)
        have hm0 : 0 ≤ min (p.2 : ℝ) (1 - (p.2 : ℝ)) := le_min p.2.2.1 (by linarith [p.2.2.2])
        nlinarith [p.1.2.1, p.1.2.2, hm, hm0]⟩
  have hr : Continuous r := Continuous.subtype_mk
    ((continuous_const.mul continuous_fst.subtype_val).mul
      (continuous_snd.subtype_val.min (continuous_const.sub continuous_snd.subtype_val))) _
  refine (ofUncurry (⇑γ ∘ r) (γ.isContinuous.comp ((isContinuous_ofTopologicalSpace_iff r).mpr hr))
    (fun s ↦ ?_) (fun s ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)).symm
  · exact (congrArg (⇑γ) (Subtype.ext (by change 2 * (0 : ℝ) * _ = 0; ring))).trans γ.apply_zero
  · by_cases hs : (s : ℝ) ≤ 1 / 2
    · rw [Path.trans_of_le_half _ _ hs]
      exact congrArg (⇑γ) (Subtype.ext (by
        change 2 * (1 : ℝ) * min (s : ℝ) (1 - (s : ℝ)) = 2 * (s : ℝ)
        rw [min_eq_left (by linarith)]; ring))
    · rw [Path.trans_of_half_le _ _ (not_le.mp hs).le, Path.symm_apply]
      exact congrArg (⇑γ) (Subtype.ext (by
        change 2 * (1 : ℝ) * min (s : ℝ) (1 - (s : ℝ)) = 1 - (2 * (s : ℝ) - 1)
        rw [min_eq_right (by linarith)]; ring))
  · exact (congrArg (⇑γ) (Subtype.ext (by
      change 2 * (t : ℝ) * min (0 : ℝ) (1 - 0) = 0
      rw [min_eq_left (by norm_num)]; ring))).trans γ.apply_zero
  · exact (congrArg (⇑γ) (Subtype.ext (by
      change 2 * (t : ℝ) * min (1 : ℝ) (1 - 1) = 0
      rw [min_eq_right (by norm_num)]; ring))).trans γ.apply_zero

/-- Left-inverse relative path homotopy `(γ.symm.trans γ) ≃_{y, y} Path.refl y`
(`TCC-Arxiv.tex:1969-1974`). -/
noncomputable def symmTrans {x y : X} (γ : Path x y) :
    Path.Homotopy (γ.symm.trans γ) (Path.refl y) :=
  (transSymm γ.symm).cast (by rw [γ.symm_symm]) rfl

end Homotopy

namespace Homotopic

theorem refl {x y : X} (γ : Path x y) : Path.Homotopic γ γ := ⟨Homotopy.refl γ⟩
theorem symm {x y : X} {γ γ' : Path x y} : Path.Homotopic γ γ' → Path.Homotopic γ' γ
  | ⟨H⟩ => ⟨H.symm⟩
theorem trans {x y : X} {γ₁ γ₂ γ₃ : Path x y} :
    Path.Homotopic γ₁ γ₂ → Path.Homotopic γ₂ γ₃ → Path.Homotopic γ₁ γ₃ | ⟨H⟩, ⟨G⟩ => ⟨H.trans G⟩
theorem equivalence (x y : X) : Equivalence (@Path.Homotopic X _ x y) :=
  ⟨Homotopic.refl, Homotopic.symm, Homotopic.trans⟩
theorem hcomp {x y z : X} {γ γ' : Path x y} {ρ ρ' : Path y z} :
    Path.Homotopic γ γ' → Path.Homotopic ρ ρ' → Path.Homotopic (γ.trans ρ) (γ'.trans ρ')
  | ⟨G⟩, ⟨H⟩ => ⟨G.hcomp H⟩
theorem symm₂ {x y : X} {γ γ' : Path x y} :
    Path.Homotopic γ γ' → Path.Homotopic γ.symm γ'.symm | ⟨H⟩ => ⟨H.symm₂⟩
theorem map {x y : X} {γ γ' : Path x y} (f : _root_.ConvergenceSpace.ContinuousMap X Y) :
    Path.Homotopic γ γ' → Path.Homotopic (Path.map f γ) (Path.map f γ') | ⟨H⟩ => ⟨H.map f⟩
theorem prod {x₀ x₁ : X} {y₀ y₁ : Y} {γ₁ γ₁' : Path x₀ x₁} {γ₂ γ₂' : Path y₀ y₁} :
    Path.Homotopic γ₁ γ₁' → Path.Homotopic γ₂ γ₂' →
      Path.Homotopic (Path.prod γ₁ γ₂) (Path.prod γ₁' γ₂') | ⟨H₁⟩, ⟨H₂⟩ => ⟨H₁.prod H₂⟩

/-- Setoid of relative path homotopies on `Path x y`. -/
def setoid (x y : X) : Setoid (Path x y) where
  r := Path.Homotopic
  iseqv := equivalence x y

/-- Equivalence classes `[γ]` of paths `γ : Path x y` modulo relative path homotopy. -/
def Quotient (x y : X) : Type u := _root_.Quotient (setoid x y)

namespace Quotient

/-- Canonical quotient map `Path x y → Path.Homotopic.Quotient x y`. -/
def mk {x y : X} (γ : Path x y) : Quotient x y := ⟦γ⟧

@[simp, grind =] theorem eq_iff {x y : X} {γ γ' : Path x y} :
    (⟦γ⟧ : Quotient x y) = ⟦γ'⟧ ↔ Path.Homotopic γ γ' := _root_.Quotient.eq

/-- Constant-path class `[x̂]` in `Path.Homotopic.Quotient x x`. -/
def refl (x : X) : Quotient x x := ⟦Path.refl x⟧

/-- Reversed-path operation `[γ] ↦ [γ⃖]` on `Path.Homotopic.Quotient`. -/
def symm {x y : X} : Quotient x y → Quotient y x :=
  _root_.Quotient.map Path.symm fun _ _ h ↦ h.symm₂

@[simp, grind =] theorem symm_mk {x y : X} (γ : Path x y) : symm ⟦γ⟧ = ⟦γ.symm⟧ := rfl

/-- Concatenation `[γ] * [ρ]` on `Path.Homotopic.Quotient` (`TCC-Arxiv.tex:1895-1907`). -/
noncomputable def trans {x y z : X} : Quotient x y → Quotient y z → Quotient x z :=
  _root_.Quotient.map₂ Path.trans fun _ _ h₁ _ _ h₂ ↦ h₁.hcomp h₂

@[simp, grind =] theorem trans_mk {x y z : X} (γ : Path x y) (ρ : Path y z) :
    trans ⟦γ⟧ ⟦ρ⟧ = ⟦γ.trans ρ⟧ := rfl

/-- Pushforward of path homotopy classes along `f : ContinuousMap X Y`. -/
def map {x y : X} (f : _root_.ConvergenceSpace.ContinuousMap X Y) :
    Quotient x y → Quotient (f x) (f y) :=
  _root_.Quotient.map (Path.map f) fun _ _ h ↦ h.map f

@[simp, grind =] theorem map_mk {x y : X} (f : _root_.ConvergenceSpace.ContinuousMap X Y)
    (γ : Path x y) : map f ⟦γ⟧ = ⟦Path.map f γ⟧ := rfl

/-- Pairing of path homotopy classes into `Quotient (x₀, y₀) (x₁, y₁)`. -/
def prod {x₀ x₁ : X} {y₀ y₁ : Y} :
    Quotient x₀ x₁ → Quotient y₀ y₁ → Quotient (x₀, y₀) (x₁, y₁) :=
  _root_.Quotient.map₂ Path.prod fun _ _ h₁ _ _ h₂ ↦ h₁.prod h₂

@[simp, grind =] theorem prod_mk {x₀ x₁ : X} {y₀ y₁ : Y} (γ₁ : Path x₀ x₁) (γ₂ : Path y₀ y₁) :
    prod ⟦γ₁⟧ ⟦γ₂⟧ = ⟦Path.prod γ₁ γ₂⟧ := rfl

@[simp] theorem refl_trans {x y : X} (p : Quotient x y) : trans (refl x) p = p := by
  rcases p with ⟨γ⟩; exact _root_.Quotient.sound ⟨Homotopy.reflTrans γ⟩

@[simp] theorem trans_refl {x y : X} (p : Quotient x y) : trans p (refl y) = p := by
  rcases p with ⟨γ⟩; exact _root_.Quotient.sound ⟨Homotopy.transRefl γ⟩

@[simp] theorem trans_symm {x y : X} (p : Quotient x y) : trans p (symm p) = refl x := by
  rcases p with ⟨γ⟩; exact _root_.Quotient.sound ⟨Homotopy.transSymm γ⟩

@[simp] theorem symm_trans {x y : X} (p : Quotient x y) : trans (symm p) p = refl y := by
  rcases p with ⟨γ⟩; exact _root_.Quotient.sound ⟨Homotopy.symmTrans γ⟩

theorem trans_assoc {w x y z : X} (p : Quotient w x) (q : Quotient x y) (r : Quotient y z) :
    trans (trans p q) r = trans p (trans q r) := by
  rcases p with ⟨γ⟩; rcases q with ⟨γ'⟩; rcases r with ⟨γ''⟩
  exact _root_.Quotient.sound ⟨Homotopy.transAssoc γ γ' γ''⟩

@[simp] theorem map_refl (f : _root_.ConvergenceSpace.ContinuousMap X Y) (x : X) :
    map f (refl x) = refl (f x) := rfl

@[simp] theorem map_trans {x y z : X} (f : _root_.ConvergenceSpace.ContinuousMap X Y)
    (p : Quotient x y) (q : Quotient y z) : map f (trans p q) = trans (map f p) (map f q) := by
  rcases p with ⟨γ⟩; rcases q with ⟨ρ⟩; exact congrArg _root_.Quotient.mk'' (Path.map_trans f γ ρ)

@[simp] theorem map_id {x y : X} (p : Quotient x y) :
    map (_root_.ConvergenceSpace.ContinuousMap.id X) p = p := by rcases p with ⟨γ⟩; rfl

theorem map_comp {x y : X} (g : _root_.ConvergenceSpace.ContinuousMap Y Z)
    (f : _root_.ConvergenceSpace.ContinuousMap X Y) (p : Quotient x y) :
    map (g.comp f) p = map g (map f p) := by rcases p with ⟨γ⟩; rfl

/-- Bijection between `@Path.Homotopic.Quotient T (ofTopologicalSpace T) a b` and Mathlib's
`_root_.Path.Homotopic.Quotient a b`. -/
def ofTopQuotientEquiv {T : Type u} [TopologicalSpace T] {a b : T} :
    @Quotient T (ofTopologicalSpace T) a b ≃ _root_.Path.Homotopic.Quotient a b where
  toFun :=
    let _ : ConvergenceSpace T := ofTopologicalSpace T
    _root_.Quotient.map ofTopPathEquiv fun _ _ ⟨H⟩ ↦ ⟨Homotopy.ofTopHomotopyEquiv H⟩
  invFun :=
    let _ : ConvergenceSpace T := ofTopologicalSpace T
    _root_.Quotient.map ofTopPathEquiv.symm fun p q ⟨F⟩ ↦
      ⟨Homotopy.ofTopHomotopyEquiv.symm (F.cast (ofTopPathEquiv.apply_symm_apply p).symm
        (ofTopPathEquiv.apply_symm_apply q).symm)⟩
  left_inv q := by
    let _ : ConvergenceSpace T := ofTopologicalSpace T
    rcases q with ⟨γ⟩; exact congrArg _root_.Quotient.mk'' (ofTopPathEquiv.symm_apply_apply γ)
  right_inv q := by
    let _ : ConvergenceSpace T := ofTopologicalSpace T
    rcases q with ⟨p⟩; exact congrArg _root_.Quotient.mk'' (ofTopPathEquiv.apply_symm_apply p)

@[simp] theorem ofTopQuotientEquiv_refl {T : Type u} [TopologicalSpace T] (a : T) :
    ofTopQuotientEquiv (@refl T (ofTopologicalSpace T) a) =
      _root_.Path.Homotopic.Quotient.refl a :=
  congrArg _root_.Quotient.mk'' (ofTopPathEquiv_refl a)

@[simp] theorem ofTopQuotientEquiv_trans {T : Type u} [TopologicalSpace T] {a b c : T}
    (p : @Quotient T (ofTopologicalSpace T) a b) (q : @Quotient T (ofTopologicalSpace T) b c) :
    ofTopQuotientEquiv (@trans T (ofTopologicalSpace T) a b c p q) =
      (ofTopQuotientEquiv p).trans (ofTopQuotientEquiv q) := by
  let _ : ConvergenceSpace T := ofTopologicalSpace T
  rcases p with ⟨γ⟩; rcases q with ⟨γ'⟩
  exact congrArg _root_.Quotient.mk'' (ofTopPathEquiv_trans γ γ')

end Quotient
end Homotopic
end PathPastingAndHomotopyOps
end Path

/-! ### Groupoid Structure, Functoriality, `TopCat` Extension, and Product Isomorphism -/

namespace FundamentalGroupoid

open _root_.CategoryTheory

/-- Groupoid structure on `ConvergenceSpace.FundamentalGroupoid X` (`TCC-Arxiv.tex:1891-1975`). -/
noncomputable instance instGroupoid {X : Type u} [ConvergenceSpace X] :
    Groupoid.{u} (FundamentalGroupoid X) where
  Hom a b := Path.Homotopic.Quotient a.as b.as
  id a := Path.Homotopic.Quotient.refl a.as
  comp p q := Path.Homotopic.Quotient.trans p q
  inv p := Path.Homotopic.Quotient.symm p
  id_comp := Path.Homotopic.Quotient.refl_trans
  comp_id := Path.Homotopic.Quotient.trans_refl
  assoc := Path.Homotopic.Quotient.trans_assoc
  inv_comp := Path.Homotopic.Quotient.symm_trans
  comp_inv := Path.Homotopic.Quotient.trans_symm

theorem id_eq_path_refl {X : Type u} [ConvergenceSpace X] (a : FundamentalGroupoid X) :
    𝟙 a = (⟦Path.refl a.as⟧ : a ⟶ a) := rfl

theorem comp_eq {X : Type u} [ConvergenceSpace X] {a b c : FundamentalGroupoid X}
    (p : a ⟶ b) (q : b ⟶ c) : p ≫ q = p.trans q := rfl

/-- Induced functor `Π(f) : Π(X) ⥤ Π(Y)` of a continuous map `f : ContinuousMap X Y`
(`TCC-Arxiv.tex:1975-1978`). -/
noncomputable def map {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y]
    (f : _root_.ConvergenceSpace.ContinuousMap X Y) :
    FundamentalGroupoid X ⥤ FundamentalGroupoid Y where
  obj a := ⟨f a.as⟩
  map p := Path.Homotopic.Quotient.map f p
  map_id a := Path.Homotopic.Quotient.map_refl f a.as
  map_comp p q := Path.Homotopic.Quotient.map_trans f p q

theorem map_def {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y]
    (f : _root_.ConvergenceSpace.ContinuousMap X Y) :
    (map f).obj = (fun a ↦ ⟨f a.as⟩) := rfl

@[simp, grind =] theorem map_obj {X : Type u} {Y : Type v} [ConvergenceSpace X]
    [ConvergenceSpace Y] (f : _root_.ConvergenceSpace.ContinuousMap X Y)
    (a : FundamentalGroupoid X) : (map f).obj a = ⟨f a.as⟩ := rfl

@[simp, grind =] theorem map_map {X : Type u} {Y : Type v} [ConvergenceSpace X]
    [ConvergenceSpace Y] (f : _root_.ConvergenceSpace.ContinuousMap X Y)
    {a b : FundamentalGroupoid X} (p : a ⟶ b) :
    (map f).map p = Path.Homotopic.Quotient.map f p := rfl

@[simp] theorem map_id (X : Type u) [ConvergenceSpace X] :
    map (_root_.ConvergenceSpace.ContinuousMap.id X) = 𝟭 (FundamentalGroupoid X) :=
  _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ p ↦
    (Path.Homotopic.Quotient.map_id p).trans ((Category.comp_id _).symm.trans
      (Category.id_comp _).symm)

theorem map_comp {X : Type u} {Y : Type v} {Z : Type w} [ConvergenceSpace X]
    [ConvergenceSpace Y] [ConvergenceSpace Z] (g : _root_.ConvergenceSpace.ContinuousMap Y Z)
    (f : _root_.ConvergenceSpace.ContinuousMap X Y) :
    map (g.comp f) = map f ⋙ map g :=
  _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ p ↦
    (Path.Homotopic.Quotient.map_comp g f p).trans
      ((Category.comp_id ((map f ⋙ map g).map p)).symm.trans (Category.id_comp _).symm)

/-- Fundamental groupoid functor `Π : ConvCat.{u} ⥤ Grpd.{u, u}` (`TCC-Arxiv.tex:1975`). -/
noncomputable def fundamentalGroupoidFunctor : CategoryTheory.ConvCat.{u} ⥤ Grpd.{u, u} where
  obj X := Grpd.of (FundamentalGroupoid X)
  map f := map f
  map_id X := map_id X
  map_comp f g := map_comp g f

@[simp, grind =] theorem fundamentalGroupoidFunctor_obj (X : CategoryTheory.ConvCat.{u}) :
    fundamentalGroupoidFunctor.{u}.obj X = Grpd.of (FundamentalGroupoid X) := rfl

@[simp, grind =] theorem fundamentalGroupoidFunctor_map {X Y : CategoryTheory.ConvCat.{u}}
    (f : X ⟶ Y) : fundamentalGroupoidFunctor.{u}.map f = map f := rfl

/-- Canonical isomorphism in `Grpd.{u, u}` between the limit-space fundamental groupoid on
`(T, ofTopologicalSpace T)` and Mathlib's topological `_root_.FundamentalGroupoid T`. -/
noncomputable def ofTopologicalSpaceIso (T : Type u) [TopologicalSpace T] :
    @Grpd.of (FundamentalGroupoid T) (@instGroupoid T (ofTopologicalSpace T)) ≅
      Grpd.of (_root_.FundamentalGroupoid T) :=
  let _ : ConvergenceSpace T := ofTopologicalSpace T
  let F : FundamentalGroupoid T ⥤ _root_.FundamentalGroupoid T :=
    { obj := fun a ↦ ⟨a.as⟩
      map := fun p ↦ Path.Homotopic.Quotient.ofTopQuotientEquiv p
      map_id := fun a ↦ Path.Homotopic.Quotient.ofTopQuotientEquiv_refl a.as
      map_comp := fun p q ↦ Path.Homotopic.Quotient.ofTopQuotientEquiv_trans p q }
  let G : _root_.FundamentalGroupoid T ⥤ FundamentalGroupoid T :=
    { obj := fun a ↦ ⟨a.as⟩
      map := fun p ↦ Path.Homotopic.Quotient.ofTopQuotientEquiv.symm p
      map_id := fun a ↦ Path.Homotopic.Quotient.ofTopQuotientEquiv.injective
        ((Path.Homotopic.Quotient.ofTopQuotientEquiv.apply_symm_apply _).trans
          (Path.Homotopic.Quotient.ofTopQuotientEquiv_refl a.as).symm)
      map_comp := fun p q ↦ Path.Homotopic.Quotient.ofTopQuotientEquiv.injective
        ((Path.Homotopic.Quotient.ofTopQuotientEquiv.apply_symm_apply _).trans
          ((Path.Homotopic.Quotient.ofTopQuotientEquiv_trans _ _).trans
            (congrArg₂ _root_.Path.Homotopic.Quotient.trans
              (Path.Homotopic.Quotient.ofTopQuotientEquiv.apply_symm_apply p)
              (Path.Homotopic.Quotient.ofTopQuotientEquiv.apply_symm_apply q))).symm) }
  { hom := F
    inv := G
    hom_inv_id := _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ p ↦
      (Path.Homotopic.Quotient.ofTopQuotientEquiv.symm_apply_apply p).trans
        ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
    inv_hom_id := _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ p ↦
      (Path.Homotopic.Quotient.ofTopQuotientEquiv.apply_symm_apply p).trans
        ((Category.comp_id _).symm.trans (Category.id_comp _).symm) }

/-- Natural isomorphism witnessing that `Π : ConvCat ⥤ Grpd` extends `TopCat ⥤ Grpd` along
`ConvCat.fromTopCat` (`TCC-Arxiv.tex:1978-1988`). -/
noncomputable def fromTopCatCompFundamentalGroupoidFunctorIso :
    CategoryTheory.ConvCat.fromTopCat.{u} ⋙ fundamentalGroupoidFunctor.{u} ≅
      _root_.FundamentalGroupoid.fundamentalGroupoidFunctor.{u} :=
  NatIso.ofComponents (fun T ↦ ofTopologicalSpaceIso T) fun {T₁ T₂} f ↦
    let _ : ConvergenceSpace T₁ := ofTopologicalSpace T₁
    let _ : ConvergenceSpace T₂ := ofTopologicalSpace T₂
    _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ p ↦
      (show ((ConvCat.fromTopCat ⋙ fundamentalGroupoidFunctor).map f ≫
          (ofTopologicalSpaceIso T₂).hom).map p =
          ((ofTopologicalSpaceIso T₁).hom ≫
            _root_.FundamentalGroupoid.fundamentalGroupoidFunctor.map f).map p by
        rcases p with ⟨γ⟩; rfl).trans
        ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

/-- Projection functor `(π_X, π_Y) : Π(X × Y) ⥤ Π(X) × Π(Y)` (`TCC-Arxiv.tex:2045-2056`). -/
noncomputable def prodToFactorFunctor (X : Type u) (Y : Type v)
    [ConvergenceSpace X] [ConvergenceSpace Y] :
    FundamentalGroupoid (X × Y) ⥤ FundamentalGroupoid X × FundamentalGroupoid Y :=
  (map ⟨Prod.fst, isContinuous_fst⟩).prod' (map ⟨Prod.snd, isContinuous_snd⟩)

/-- Pairing functor `Π(X) × Π(Y) ⥤ Π(X × Y)` inverse to `prodToFactorFunctor`. -/
noncomputable def factorToProdFunctor (X : Type u) (Y : Type v)
    [ConvergenceSpace X] [ConvergenceSpace Y] :
    FundamentalGroupoid X × FundamentalGroupoid Y ⥤ FundamentalGroupoid (X × Y) where
  obj a := ⟨(a.1.as, a.2.as)⟩
  map f := Path.Homotopic.Quotient.prod f.1 f.2
  map_id a := congrArg _root_.Quotient.mk'' (Path.prod_refl a.1.as a.2.as)
  map_comp f g := by
    rcases f with ⟨⟨γ₁⟩, ⟨γ₂⟩⟩; rcases g with ⟨⟨ρ₁⟩, ⟨ρ₂⟩⟩
    exact congrArg _root_.Quotient.mk'' (Path.prod_trans γ₁ ρ₁ γ₂ ρ₂)

theorem prodToFactor_comp_factorToProd (X : Type u) (Y : Type v)
    [ConvergenceSpace X] [ConvergenceSpace Y] :
    prodToFactorFunctor X Y ⋙ factorToProdFunctor X Y = 𝟭 (FundamentalGroupoid (X × Y)) :=
  _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦
    (show (factorToProdFunctor X Y).map ((prodToFactorFunctor X Y).map f) = f by
      rcases f with ⟨γ⟩; rfl).trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

theorem factorToProd_comp_prodToFactor (X : Type u) (Y : Type v)
    [ConvergenceSpace X] [ConvergenceSpace Y] :
    factorToProdFunctor X Y ⋙ prodToFactorFunctor X Y =
      𝟭 (FundamentalGroupoid X × FundamentalGroupoid Y) :=
  _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦
    (show (prodToFactorFunctor X Y).map ((factorToProdFunctor X Y).map f) = f by
      rcases f with ⟨⟨γ₁⟩, ⟨γ₂⟩⟩; rfl).trans
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

/-- Universe-polymorphic equivalence of groupoids `Π(X × Y) ≌ Π(X) × Π(Y)`
(`TCC-Arxiv.tex:2036-2058`). -/
noncomputable def prodEquivalence (X : Type u) (Y : Type v)
    [ConvergenceSpace X] [ConvergenceSpace Y] :
    FundamentalGroupoid (X × Y) ≌ FundamentalGroupoid X × FundamentalGroupoid Y :=
  CategoryTheory.Equivalence.mk (prodToFactorFunctor X Y) (factorToProdFunctor X Y)
    (eqToIso (prodToFactor_comp_factorToProd X Y).symm)
    (eqToIso (factorToProd_comp_prodToFactor X Y))

/-- Isomorphism `Π(X × Y) ≅ Π(X) × Π(Y)` in `Grpd.{u, u}` (`TCC-Arxiv.tex:2036`).
-/
noncomputable def prodIso (X Y : Type u) [ConvergenceSpace X] [ConvergenceSpace Y] :
    Grpd.of (FundamentalGroupoid (X × Y)) ≅
      Grpd.of (FundamentalGroupoid X × FundamentalGroupoid Y) where
  hom := prodToFactorFunctor X Y
  inv := factorToProdFunctor X Y
  hom_inv_id := prodToFactor_comp_factorToProd X Y
  inv_hom_id := factorToProd_comp_prodToFactor X Y

end FundamentalGroupoid

/-! ### Fundamental Group `π₁(X, x₀)` and Product Group Isomorphism -/

/-- Fundamental group `π₁(X, x₀)` of a pointed limit space, defined as the vertex automorphism
group `End (FundamentalGroupoid.mk x₀)` (`TCC-Arxiv.tex:2021`). -/
abbrev FundamentalGroup (X : Type u) [ConvergenceSpace X] (x₀ : X) : Type u :=
  _root_.CategoryTheory.End (FundamentalGroupoid.mk x₀)

namespace FundamentalGroup

open _root_.CategoryTheory

/-- Homomorphism `π₁(X, x₀) →* π₁(Y, f x₀)` induced by `f : ContinuousMap X Y`. -/
noncomputable def map {X : Type u} {Y : Type v} [ConvergenceSpace X] [ConvergenceSpace Y]
    (f : _root_.ConvergenceSpace.ContinuousMap X Y) (x₀ : X) :
    FundamentalGroup X x₀ →* FundamentalGroup Y (f x₀) :=
  (FundamentalGroupoid.map f).mapEnd (FundamentalGroupoid.mk x₀)

@[simp, grind =] theorem map_apply {X : Type u} {Y : Type v} [ConvergenceSpace X]
    [ConvergenceSpace Y] (f : _root_.ConvergenceSpace.ContinuousMap X Y) (x₀ : X)
    (p : FundamentalGroup X x₀) :
    map f x₀ p = .of (Path.Homotopic.Quotient.map f p.asHom) := rfl

/-- Group isomorphism between `@ConvergenceSpace.FundamentalGroup T (ofTopologicalSpace T) x₀` and
Mathlib's topological `_root_.FundamentalGroup T x₀`. -/
noncomputable def ofTopologicalSpaceMulEquiv (T : Type u) [TopologicalSpace T] (x₀ : T) :
    @FundamentalGroup T (ofTopologicalSpace T) x₀ ≃* _root_.FundamentalGroup T x₀ := by
  let _ : ConvergenceSpace T := ofTopologicalSpace T
  exact
    { toFun := fun p ↦ .of (Path.Homotopic.Quotient.ofTopQuotientEquiv p.asHom)
      invFun := fun q ↦ .of (Path.Homotopic.Quotient.ofTopQuotientEquiv.symm q.asHom)
      left_inv := fun p ↦ by
        ext; exact Path.Homotopic.Quotient.ofTopQuotientEquiv.symm_apply_apply p.asHom
      right_inv := fun q ↦ by
        ext; exact Path.Homotopic.Quotient.ofTopQuotientEquiv.apply_symm_apply q.asHom
      map_mul' := fun p q ↦ by
        ext; exact Path.Homotopic.Quotient.ofTopQuotientEquiv_trans q.asHom p.asHom }

/-- Group isomorphism `π₁(X × Y, (x₀, y₀)) ≃* π₁(X, x₀) × π₁(Y, y₀)` (`TCC-Arxiv.tex:2037`). -/
noncomputable def prodMulEquiv {X : Type u} {Y : Type v} [ConvergenceSpace X]
    [ConvergenceSpace Y] (x₀ : X) (y₀ : Y) :
    FundamentalGroup (X × Y) (x₀, y₀) ≃* FundamentalGroup X x₀ × FundamentalGroup Y y₀ where
  toFun p := (map ⟨Prod.fst, isContinuous_fst⟩ (x₀, y₀) p,
    map ⟨Prod.snd, isContinuous_snd⟩ (x₀, y₀) p)
  invFun q := .of (Path.Homotopic.Quotient.prod q.1.asHom q.2.asHom)
  left_inv p := by rcases p with ⟨⟨γ⟩⟩; rfl
  right_inv q := by rcases q with ⟨⟨⟨γ₁⟩⟩, ⟨⟨γ₂⟩⟩⟩; rfl
  map_mul' p q := Prod.ext
    ((map ⟨Prod.fst, isContinuous_fst⟩ (x₀, y₀)).map_mul p q)
    ((map ⟨Prod.snd, isContinuous_snd⟩ (x₀, y₀)).map_mul p q)

end FundamentalGroup
end ConvergenceSpace

/-! ### Uncountable Local Image, Lemma `\label{path}`, and Discrete `Π(SeqReal)` -/

namespace Topology

/-- If `X` is compact and `Set.range f` is uncountable, then there exists `x : X` every
neighborhood `V ∈ 𝓝 x` of which has uncountable image `f '' V` (`TCC-Arxiv.tex:1993-1999`). -/
theorem exists_forall_nhds_not_countable_image {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] {f : X → Y} (hf : ¬ (Set.range f).Countable) :
    ∃ x : X, ∀ V ∈ 𝓝 x, ¬ (f '' V).Countable := by
  by_contra! h
  choose V hV hcount using h
  choose U hUV hUopen hxU using fun x ↦ mem_nhds_iff.mp (hV x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUopen
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩
  refine hf ((s.countable_toSet.biUnion fun x _ ↦
    (hcount x).mono (Set.image_mono (hUV x))).mono ?_)
  rintro _ ⟨x, rfl⟩
  obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact Set.mem_iUnion₂.mpr ⟨i, his, x, hxi, rfl⟩

/-- Every non-constant continuous path `f : unitInterval → ℝ` admits a point `t : unitInterval`
every neighborhood `V ∈ 𝓝 t` of which has uncountable image (`TCC-Arxiv.tex:2001-2010`). -/
theorem exists_forall_nhds_not_countable_image_of_continuous_real {f : unitInterval → ℝ}
    (hf : Continuous f) (hnonconst : ∃ s t : unitInterval, f s ≠ f t) :
    ∃ t : unitInterval, ∀ V ∈ 𝓝 t, ¬ (f '' V).Countable := by
  refine exists_forall_nhds_not_countable_image fun hcount ↦ ?_
  obtain ⟨s, t, hst⟩ := hnonconst
  have hsub : Set.Ioo (min (f s) (f t)) (max (f s) (f t)) ⊆ Set.range f := by
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact Set.Ioo_subset_Icc_self.trans
        ((isPreconnected_range hf).Icc_subset (mem_range_self s) (mem_range_self t))
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      exact Set.Ioo_subset_Icc_self.trans
        ((isPreconnected_range hf).Icc_subset (mem_range_self t) (mem_range_self s))
  exact (min_lt_max.mpr hst).not_ge (Cardinal.Real.Ioo_countable_iff.mp (hcount.mono hsub))

namespace SeqReal

open _root_.CategoryTheory

/-- Every path `γ : ConvergenceSpace.Path x y` in `Topology.SeqReal` is constant, proved via
Monteiro's neighborhood-net uncountability contradiction (`TCC-Arxiv.tex:2012-2019`). -/
theorem path_apply_eq_source {x y : SeqReal} (γ : ConvergenceSpace.Path x y)
    (t : unitInterval) : γ t = x := by
  let _ : ConvergenceSpace unitInterval := _root_.ConvergenceSpace.ofTopologicalSpace unitInterval
  let _ : ConvergenceSpace ℝ := _root_.ConvergenceSpace.ofTopologicalSpace ℝ
  by_contra hne
  let f : unitInterval → ℝ := SeqReal.val ∘ ⇑γ
  have hf : Continuous f :=
    (_root_.ConvergenceSpace.isContinuous_ofTopologicalSpace_iff f).mp
      (SeqReal.isContinuous_val.comp γ.isContinuous)
  have hnonconst : ∃ s t' : unitInterval, f s ≠ f t' :=
    ⟨0, t, fun heq ↦ hne (SeqReal.ext ((congrArg SeqReal.val γ.apply_zero).symm.trans heq).symm)⟩
  obtain ⟨t₀, ht₀⟩ := exists_forall_nhds_not_countable_image_of_continuous_real hf hnonconst
  let φ : Net unitInterval := Net.ofFilter (𝓝 t₀)
  have hφ : _root_.ConvergenceSpace.Converges φ.inducedFilter t₀ := by
    rw [_root_.ConvergenceSpace.converges_ofTopologicalSpace_iff, Net.inducedFilter_ofFilter]
  obtain ⟨s, _, hmap⟩ := (SeqReal.converges_iff _ (γ t₀)).mp (γ.isContinuous φ.inducedFilter t₀ hφ)
  rw [Net.inducedFilter_ofFilter, Filter.map_map] at hmap
  have hmem : f ⁻¹' Set.range s ∈ 𝓝 t₀ :=
    Filter.mem_map.mp (hmap (Filter.mem_seqTailFilter_iff.mpr ⟨0, fun n _ ↦ Set.mem_range_self n⟩))
  exact ht₀ (f ⁻¹' Set.range s) hmem
    ((Set.countable_range s).mono (Set.image_preimage_subset f (Set.range s)))

/-- Every path in `Topology.SeqReal` has equal endpoints (`x = y`). -/
theorem path_source_eq_target {x y : SeqReal} (γ : ConvergenceSpace.Path x y) : x = y :=
  (path_apply_eq_source γ 1).symm.trans γ.apply_one

/-- Every loop in `Topology.SeqReal` equals `Path.refl x`. -/
theorem path_eq_refl {x : SeqReal} (γ : ConvergenceSpace.Path x x) :
    γ = ConvergenceSpace.Path.refl x := by
  apply DFunLike.ext; exact path_apply_eq_source γ

/-- Every morphism `g : a ⟶ b` in `ConvergenceSpace.FundamentalGroupoid SeqReal` forces `a = b`. -/
theorem fundamentalGroupoid_hom_eq_obj {a b : ConvergenceSpace.FundamentalGroupoid SeqReal}
    (g : a ⟶ b) : a = b := by
  rcases g with ⟨γ⟩; exact ConvergenceSpace.FundamentalGroupoid.ext (path_source_eq_target γ)

/-- Hom-sets in `ConvergenceSpace.FundamentalGroupoid SeqReal` are subsingletons. -/
instance instSubsingletonHomFundamentalGroupoid
    (a b : ConvergenceSpace.FundamentalGroupoid SeqReal) : Subsingleton (a ⟶ b) where
  allEq f g := by
    obtain rfl := fundamentalGroupoid_hom_eq_obj f
    rcases f with ⟨γ₁⟩; rcases g with ⟨γ₂⟩
    change (⟦γ₁⟧ : ConvergenceSpace.Path.Homotopic.Quotient a.as a.as) = ⟦γ₂⟧
    rw [path_eq_refl γ₁, path_eq_refl γ₂]

/-- Isomorphism in `Grpd.{0, 0}` between `Π(SeqReal)` and the discrete groupoid `Discrete SeqReal`
(`TCC-Arxiv.tex:2014`). -/
noncomputable def seqRealFundamentalGroupoidIsoDiscrete :
    Grpd.of (ConvergenceSpace.FundamentalGroupoid SeqReal) ≅ Grpd.of (Discrete SeqReal) :=
  let F : ConvergenceSpace.FundamentalGroupoid SeqReal ⥤ Discrete SeqReal :=
    { obj := fun a ↦ ⟨a.as⟩
      map := fun g ↦ Discrete.eqToHom
        (congrArg ConvergenceSpace.FundamentalGroupoid.as (fundamentalGroupoid_hom_eq_obj g))
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  let G : Discrete SeqReal ⥤ ConvergenceSpace.FundamentalGroupoid SeqReal :=
    { obj := fun a ↦ ⟨a.as⟩
      map := fun g ↦ eqToHom (congrArg ConvergenceSpace.FundamentalGroupoid.mk
        (Discrete.eq_of_hom g))
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  have hFG : F ⋙ G = 𝟭 (ConvergenceSpace.FundamentalGroupoid SeqReal) :=
    _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  have hGF : G ⋙ F = 𝟭 (Discrete SeqReal) :=
    _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  { hom := F, inv := G, hom_inv_id := hFG, inv_hom_id := hGF }

/-- `Π(SeqReal)` is not isomorphic in `Grpd.{0, 0}` to the topological fundamental groupoid
`_root_.FundamentalGroupoid ℝ` of its topological modification (`TCC-Arxiv.tex:2018`). -/
theorem not_nonempty_seqRealFundamentalGroupoid_iso_real :
    ¬ Nonempty (Grpd.of (ConvergenceSpace.FundamentalGroupoid SeqReal) ≅
      Grpd.of (_root_.FundamentalGroupoid ℝ)) := by
  rintro ⟨e⟩
  let p₀ : _root_.FundamentalGroupoid ℝ := ⟨0⟩
  let p₁ : _root_.FundamentalGroupoid ℝ := ⟨1⟩
  let linPath : _root_.Path (0 : ℝ) 1 :=
    { toFun := fun t ↦ (t : ℝ), continuous_toFun := continuous_subtype_val,
      source' := rfl, target' := rfl }
  have hobj : e.inv.obj p₀ = e.inv.obj p₁ :=
    fundamentalGroupoid_hom_eq_obj (e.inv.map (⟦linPath⟧ : p₀ ⟶ p₁))
  have hid₀ : (e.inv ≫ e.hom).obj p₀ = p₀ := by rw [e.inv_hom_id]; rfl
  have hid₁ : (e.inv ≫ e.hom).obj p₁ = p₁ := by rw [e.inv_hom_id]; rfl
  have hp : p₀ = p₁ := hid₀.symm.trans ((congrArg e.hom.obj hobj).trans hid₁)
  exact zero_ne_one (congrArg _root_.FundamentalGroupoid.as hp)

end SeqReal
end Topology
end FundamentalGroupoidTheory
end Papers.arxiv_2412_11011
