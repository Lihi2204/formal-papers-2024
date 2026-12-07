module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Byard, Brian Cai, Nathan P.
   Jones, Lucy H. Vuong, David N. Yetter, "On Profinite Quandles", arXiv:2406.15387v2,
   https://arxiv.org/abs/2406.15387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15387.Basic
public import Papers.arxiv_2406_15387.InverseSystem

/-!
# Products, Disjoint Unions, and Subquandles of Profinite Quandles

This module formalizes the categorical constructions and subobject theory for profinite quandles
from Byard, Cai, Jones, Vuong, and Yetter, *On Profinite Quandles* (`arXiv:2406.15387v2`), proved
under standard Lean axioms:

- **Binary products**: product inverse systems `QuandleInverseSystem.prod` over `Δ × Λ`, the
  topological quandle isomorphism `QuandleInverseSystem.limitProdEquiv` between
  `D₁.Limit × D₂.Limit` and `(D₁.prod D₂).Limit`, and `instIsProfiniteQuandleProd`.
- **Disjoint unions**: topological quandle structure `DisjointUnion.instIsTopologicalQuandle`,
  disjoint-union inverse systems `QuandleInverseSystem.disjointUnion`, the topological quandle
  isomorphism `QuandleInverseSystem.limitDisjointUnionEquiv`, and
  `DisjointUnion.instIsProfiniteQuandle`.
- **Arbitrary indexed products**: finitary product poset `PiSystemIndex Λ`, product inverse system
  `QuandleInverseSystem.pi`, the topological quandle isomorphism
  `QuandleInverseSystem.limitPiEquiv`, and `instIsProfiniteQuandlePi`.
- **Dense and profinite subobjects**: slim-basis characterization of dense subquandles
  (`QuandleInverseSystem.dense_subquandle_iff_surjective_proj_of_surjective`,
  `QuandleInverseSystem.dense_subquandle_iff_surjective_proj`), equivalence between profiniteness
  and closedness for subquandles (`isProfiniteQuandle_subquandle_iff_isClosed`) and subgroups
  (`isProfiniteGroup_subgroup_iff_isClosed`, `isProfiniteAddGroup_addSubgroup_iff_isClosed`),
  density of the image in the profinite completion
  (`dense_rackRange_toQuandleProfiniteCompletion`), and topological closure of subquandles
  (`subquandleTopologicalClosure`, `instIsProfiniteQuandleTopologicalClosure`).
- **Cantor quandle and closed-subquandle non-complementation**: the profinite trivial quandle
  `CantorQuandle` on `{0, 1}^ℕ`, its proper dense non-profinite countable subquandle
  `eventuallyFalseSubquandle`, complementation of singletons in `Subquandle CantorQuandle`, and
  non-existence of closed complements both in `Subquandle CantorQuandle` and in the complete
  lattice `ClosedSubquandle CantorQuandle`
  (`not_complementedLattice_closedSubquandle_cantorQuandle`).

## Main declarations

- `prodShelfHom`, `TopQuandleEquiv.prodCongr`, `QuandleInverseSystem.prod`,
  `QuandleInverseSystem.limitProdEquiv`, `instIsProfiniteQuandleProd`: binary products of inverse
  systems and profinite quandles.
- `DisjointUnion.instIsTopologicalQuandle`, `DisjointUnion.topQuandleEquivCongr`,
  `QuandleInverseSystem.disjointUnion`, `QuandleInverseSystem.limitDisjointUnionEquiv`,
  `DisjointUnion.instIsProfiniteQuandle`: disjoint unions of topological and profinite quandles.
- `TopQuandleEquiv.piCongrRight`, `PiSystemIndex`, `QuandleInverseSystem.pi`,
  `QuandleInverseSystem.limitPiEquiv`, `instIsProfiniteQuandlePi`: arbitrary indexed products of
  inverse systems and profinite quandles.
- `QuandleInverseSystem.dense_subquandle_iff_forall_proj_eq`,
  `QuandleInverseSystem.dense_subquandle_iff_surjective_proj_of_surjective`,
  `QuandleInverseSystem.dense_subquandle_iff_surjective_proj`: characterizations of dense
  subquandles of inverse limits.
- `isProfiniteQuandle_subquandle_iff_isClosed`, `not_isProfiniteQuandle_of_infinite_discrete`,
  `dense_rackRange_toQuandleProfiniteCompletion`,
  `isProfiniteQuandle_rackRange_toQuandleProfiniteCompletion_iff`,
  `isProfiniteGroup_subgroup_iff_isClosed`, `subquandleTopologicalClosure`,
  `instIsProfiniteQuandleTopologicalClosure`: closedness of profinite subquandles and subgroups and
  topological closures of subquandles.
- `instTopologicalSpaceTrivial`, `trivialHomeomorph`, `CantorQuandle`,
  `eventuallyFalseSubquandle`, `singletonSubquandle`, `ClosedSubquandle`,
  `not_exists_isClosed_complement_singletonSubquandle`,
  `not_complementedLattice_closedSubquandle_cantorQuandle`: Cantor quandle and non-complementation
  of closed subquandles.

## Source correspondence

- Section 3.3 (`main.tex`, lines 891--1025):
  - Binary products (`\label{binaryproducts}`, lines 893--922): `QuandleInverseSystem.prod`,
    `QuandleInverseSystem.limitProdEquiv`, `instIsProfiniteQuandleProd`.
  - Disjoint unions (lines 927--990): `DisjointUnion.instIsTopologicalQuandle`,
    `QuandleInverseSystem.disjointUnion`, `QuandleInverseSystem.limitDisjointUnionEquiv`,
    `DisjointUnion.instIsProfiniteQuandle`.
  - Arbitrary products (`\label{arbitraryproducts}`, lines 994--1025): `PiSystemIndex`,
    `QuandleInverseSystem.pi`, `QuandleInverseSystem.limitPiEquiv`, `instIsProfiniteQuandlePi`.
- Section 3.4 (`main.tex`, lines 1029--1105):
  - Non-profinite dense subquandle remarks (line 1033):
    `not_isProfiniteQuandle_of_infinite_discrete`, `not_isProfiniteQuandle_of_dense_ne_top`,
    `dense_rackRange_toQuandleProfiniteCompletion`,
    `isProfiniteQuandle_rackRange_toQuandleProfiniteCompletion_iff`, `eventuallyFalseSubquandle`.
  - Dense subquandles (`\label{density}`, lines 1037--1044):
    `QuandleInverseSystem.dense_subquandle_iff_surjective_proj_of_surjective`,
    `QuandleInverseSystem.dense_subquandle_iff_surjective_proj`.
  - Profinite subquandles iff closed (`\label{profinitesubisclosed}`, lines 1052--1085):
    `isProfiniteQuandle_subquandle_iff_isClosed`.
  - Profinite subgroups iff closed (`\label{profinitesubgroupisclosed}`, lines 1091--1093):
    `isProfiniteGroup_subgroup_iff_isClosed`, `isProfiniteAddGroup_addSubgroup_iff_isClosed`.
  - Topological closure of a subquandle (lines 1099--1105): `subquandleTopologicalClosure`,
    `instIsProfiniteQuandleTopologicalClosure`.
- Section 6 (`main.tex`, lines 1355--1358):
  - Cantor quandle and non-complementation of closed subquandles: `CantorQuandle`,
    `isCompl_singletonSubquandle_complSingletonSubquandle`,
    `not_exists_isClosed_complement_singletonSubquandle`, `ClosedSubquandle`,
    `not_complementedLattice_closedSubquandle_cantorQuandle`.
-/

@[expose] public section

open scoped Quandles Topology

namespace Papers.arxiv_2406_15387

universe u u' v v₁ v₂ w

/-! ### 1. Binary Products of Inverse Systems and Profinite Quandles -/

section BinaryProducts

/-- Coordinatewise product of two shelf homomorphisms `f : Q₁ →◃ Q₂` and `g : S₁ →◃ S₂`. -/
def prodShelfHom {Q₁ Q₂ S₁ S₂ : Type*} [Shelf Q₁] [Shelf Q₂] [Shelf S₁] [Shelf S₂]
    (f : Q₁ →◃ Q₂) (g : S₁ →◃ S₂) : Q₁ × S₁ →◃ Q₂ × S₂ where
  toFun p := (f p.1, g p.2)
  map_act' := Prod.ext f.map_act g.map_act

/-- Evaluation of `prodShelfHom f g` on a pair `p`. -/
@[simp, grind =] theorem prodShelfHom_apply {Q₁ Q₂ S₁ S₂ : Type*}
    [Shelf Q₁] [Shelf Q₂] [Shelf S₁] [Shelf S₂]
    (f : Q₁ →◃ Q₂) (g : S₁ →◃ S₂) (p : Q₁ × S₁) :
    prodShelfHom f g p = (f p.1, g p.2) := rfl

/-- Cartesian product of two topological quandle isomorphisms. -/
def TopQuandleEquiv.prodCongr {Q₁ Q₂ S₁ S₂ : Type*}
    [Quandle Q₁] [TopologicalSpace Q₁] [Quandle Q₂] [TopologicalSpace Q₂]
    [Quandle S₁] [TopologicalSpace S₁] [Quandle S₂] [TopologicalSpace S₂]
    (e₁ : TopQuandleEquiv Q₁ Q₂) (e₂ : TopQuandleEquiv S₁ S₂) :
    TopQuandleEquiv (Q₁ × S₁) (Q₂ × S₂) where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun p := (e₁.symm p.1, e₂.symm p.2)
  left_inv p := Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
  right_inv p := Prod.ext (e₁.apply_symm_apply p.1) (e₂.apply_symm_apply p.2)
  map_act' {p q} := Prod.ext (e₁.map_act p.1 q.1) (e₂.map_act p.2 q.2)
  continuous_toFun := e₁.continuous.prodMap e₂.continuous
  continuous_invFun := e₁.continuous_symm.prodMap e₂.continuous_symm

/-- Evaluation of `TopQuandleEquiv.prodCongr e₁ e₂`. -/
@[simp, grind =] theorem TopQuandleEquiv.prodCongr_apply {Q₁ Q₂ S₁ S₂ : Type*}
    [Quandle Q₁] [TopologicalSpace Q₁] [Quandle Q₂] [TopologicalSpace Q₂]
    [Quandle S₁] [TopologicalSpace S₁] [Quandle S₂] [TopologicalSpace S₂]
    (e₁ : TopQuandleEquiv Q₁ Q₂) (e₂ : TopQuandleEquiv S₁ S₂) (p : Q₁ × S₁) :
    TopQuandleEquiv.prodCongr e₁ e₂ p = (e₁ p.1, e₂ p.2) := rfl
/-- Evaluation of `(TopQuandleEquiv.prodCongr e₁ e₂).symm`. -/
@[simp, grind =] theorem TopQuandleEquiv.prodCongr_symm_apply {Q₁ Q₂ S₁ S₂ : Type*}
    [Quandle Q₁] [TopologicalSpace Q₁] [Quandle Q₂] [TopologicalSpace Q₂]
    [Quandle S₁] [TopologicalSpace S₁] [Quandle S₂] [TopologicalSpace S₂]
    (e₁ : TopQuandleEquiv Q₁ Q₂) (e₂ : TopQuandleEquiv S₁ S₂) (p : Q₂ × S₂) :
    (TopQuandleEquiv.prodCongr e₁ e₂).symm p = (e₁.symm p.1, e₂.symm p.2) := rfl

private theorem isDirected_prod {Δ : Type*} {Λ : Type*} [Preorder Δ] [Preorder Λ]
    [IsDirected Δ (· ≤ ·)] [IsDirected Λ (· ≤ ·)] : IsDirected (Δ × Λ) (· ≤ ·) where
  directed p q :=
    let ⟨δ, hδ₁, hδ₂⟩ := exists_ge_ge p.1 q.1
    let ⟨ξ, hξ₁, hξ₂⟩ := exists_ge_ge p.2 q.2
    ⟨(δ, ξ), ⟨hδ₁, hξ₁⟩, ⟨hδ₂, hξ₂⟩⟩

namespace QuandleInverseSystem

/-- Product inverse system over `Δ × Λ` with components `D₁.obj p.1 × D₂.obj p.2`. -/
def prod {Δ : Type u} [PartialOrder Δ] {Λ : Type u'} [PartialOrder Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ) :
    QuandleInverseSystem.{max u u', max v₁ v₂} (Δ × Λ) where
  obj p := D₁.obj p.1 × D₂.obj p.2
  map {_ _} h := prodShelfHom (D₁.map h.1) (D₂.map h.2)
  map_refl p := DFunLike.ext _ _ fun ⟨x, y⟩ ↦
    Prod.ext (D₁.map_refl_apply p.1 x) (D₂.map_refl_apply p.2 y)
  map_trans {_ _ _} h₁ h₂ := DFunLike.ext _ _ fun ⟨x, y⟩ ↦
    Prod.ext (D₁.map_trans_apply h₁.1 h₂.1 x) (D₂.map_trans_apply h₁.2 h₂.2 y)

/-- Component type of `D₁.prod D₂` at `p : Δ × Λ`. -/
theorem prod_obj {Δ : Type u} [PartialOrder Δ] {Λ : Type u'} [PartialOrder Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ) (p : Δ × Λ) :
    (D₁.prod D₂).obj p = (D₁.obj p.1 × D₂.obj p.2) := rfl
/-- Transition map formula for `D₁.prod D₂`. -/
@[simp, grind =] theorem prod_map_apply {Δ : Type u} [PartialOrder Δ] {Λ : Type u'} [PartialOrder Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ)
    {p q : Δ × Λ} (h : p ≤ q) (x : D₁.obj q.1 × D₂.obj q.2) :
    (D₁.prod D₂).map h x = (D₁.map h.1 x.1, D₂.map h.2 x.2) := rfl
/-- Finiteness of every component of `D₁.prod D₂` when `D₁` and `D₂` have finite components. -/
instance instFiniteProdObj {Δ : Type u} [PartialOrder Δ] {Λ : Type u'} [PartialOrder Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ)
    [∀ δ, Finite (D₁.obj δ)] [∀ ξ, Finite (D₂.obj ξ)] (p : Δ × Λ) :
    Finite ((D₁.prod D₂).obj p) := inferInstanceAs (Finite (D₁.obj p.1 × D₂.obj p.2))

/-- Canonical quandle homomorphism `D₁.Limit × D₂.Limit →◃ (D₁.prod D₂).Limit`. -/
def limitProdHom {Δ : Type u} [PartialOrder Δ] {Λ : Type u'} [PartialOrder Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ) :
    D₁.Limit × D₂.Limit →◃ (D₁.prod D₂).Limit :=
  (D₁.prod D₂).lift (fun p ↦ prodShelfHom (D₁.proj p.1) (D₂.proj p.2))
    (fun _ _ h ↦ DFunLike.ext _ _ fun ⟨x, y⟩ ↦ Prod.ext (D₁.map_proj h.1 x) (D₂.map_proj h.2 y))

/-- Coordinate evaluation of `limitProdHom D₁ D₂`. -/
@[simp, grind =] theorem limitProdHom_apply {Δ : Type u} [PartialOrder Δ]
    {Λ : Type u'} [PartialOrder Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ)
    (x : D₁.Limit × D₂.Limit) (p : Δ × Λ) :
    limitProdHom D₁ D₂ x p = (x.1 p.1, x.2 p.2) := rfl

/-- Continuity of `limitProdHom D₁ D₂`. -/
theorem continuous_limitProdHom {Δ : Type u} [PartialOrder Δ] {Λ : Type u'} [PartialOrder Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ) :
    Continuous (limitProdHom D₁ D₂) := by
  refine ((D₁.prod D₂).continuous_lift_iff _ _).mpr fun p ↦ ?_
  let _ : TopologicalSpace (D₁.obj p.1) := ⊥; let _ : TopologicalSpace (D₂.obj p.2) := ⊥
  have _ : DiscreteTopology (D₁.obj p.1) := ⟨rfl⟩; have _ : DiscreteTopology (D₂.obj p.2) := ⟨rfl⟩
  have hc : Continuous (fun x : D₁.Limit × D₂.Limit ↦ (x.1 p.1, x.2 p.2)) :=
    ((D₁.continuous_proj p.1).comp continuous_fst).prodMk
      ((D₂.continuous_proj p.2).comp continuous_snd)
  exact @continuous_def _ _ _ ⊥ _ |>.mpr fun U _ ↦
    (isOpen_discrete (α := D₁.obj p.1 × D₂.obj p.2) U).preimage hc

private theorem prod_limit_fst_indep {Δ : Type u} [PartialOrder Δ] {Λ : Type u'} [PartialOrder Λ]
    [IsDirected Λ (· ≤ ·)] (D₁ : QuandleInverseSystem.{u, v₁} Δ)
    (D₂ : QuandleInverseSystem.{u', v₂} Λ) (q : (D₁.prod D₂).Limit) (δ : Δ) (ξ₁ ξ₂ : Λ) :
    (q (δ, ξ₁)).1 = (q (δ, ξ₂)).1 := by
  obtain ⟨η, h₁, h₂⟩ := exists_ge_ge ξ₁ ξ₂
  have eq₁ := congrArg Prod.fst (q.2 (⟨le_refl δ, h₁⟩ : (δ, ξ₁) ≤ (δ, η)))
  have eq₂ := congrArg Prod.fst (q.2 (⟨le_refl δ, h₂⟩ : (δ, ξ₂) ≤ (δ, η)))
  change (q (δ, ξ₁)).1 = D₁.map (le_refl δ) (q (δ, η)).1 at eq₁
  change (q (δ, ξ₂)).1 = D₁.map (le_refl δ) (q (δ, η)).1 at eq₂
  rw [D₁.map_refl_apply] at eq₁ eq₂; exact eq₁.trans eq₂.symm

private theorem prod_limit_snd_indep {Δ : Type u} [PartialOrder Δ] {Λ : Type u'} [PartialOrder Λ]
    [IsDirected Δ (· ≤ ·)] (D₁ : QuandleInverseSystem.{u, v₁} Δ)
    (D₂ : QuandleInverseSystem.{u', v₂} Λ) (q : (D₁.prod D₂).Limit) (δ₁ δ₂ : Δ) (ξ : Λ) :
    (q (δ₁, ξ)).2 = (q (δ₂, ξ)).2 := by
  obtain ⟨γ, h₁, h₂⟩ := exists_ge_ge δ₁ δ₂
  have eq₁ := congrArg Prod.snd (q.2 (⟨h₁, le_refl ξ⟩ : (δ₁, ξ) ≤ (γ, ξ)))
  have eq₂ := congrArg Prod.snd (q.2 (⟨h₂, le_refl ξ⟩ : (δ₂, ξ) ≤ (γ, ξ)))
  change (q (δ₁, ξ)).2 = D₂.map (le_refl ξ) (q (γ, ξ)).2 at eq₁
  change (q (δ₂, ξ)).2 = D₂.map (le_refl ξ) (q (γ, ξ)).2 at eq₂
  rw [D₂.map_refl_apply] at eq₁ eq₂; exact eq₁.trans eq₂.symm

/-- Topological quandle isomorphism between `D₁.Limit × D₂.Limit` and `(D₁.prod D₂).Limit` over
nonempty directed posets `Δ` and `Λ`. -/
noncomputable def limitProdEquiv {Δ : Type u} [PartialOrder Δ] [IsDirected Δ (· ≤ ·)] [Nonempty Δ]
    {Λ : Type u'} [PartialOrder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ) :
    TopQuandleEquiv (D₁.Limit × D₂.Limit) (D₁.prod D₂).Limit :=
  let δ₀ : Δ := Classical.arbitrary Δ
  let ξ₀ : Λ := Classical.arbitrary Λ
  let fstCone : ∀ δ : Δ, (D₁.prod D₂).Limit →◃ D₁.obj δ :=
    fun δ ↦ (ShelfHom.fst _ _).comp ((D₁.prod D₂).proj (δ, ξ₀))
  let hfstCone : ∀ ⦃δ₁ δ₂ : Δ⦄ (h : δ₁ ≤ δ₂), (D₁.map h).comp (fstCone δ₂) = fstCone δ₁ :=
    fun δ₁ δ₂ h ↦ DFunLike.ext _ _ fun q ↦
      (congrArg Prod.fst (q.2 (⟨h, le_refl ξ₀⟩ : (δ₁, ξ₀) ≤ (δ₂, ξ₀)))).symm
  let sndCone : ∀ ξ : Λ, (D₁.prod D₂).Limit →◃ D₂.obj ξ :=
    fun ξ ↦ (ShelfHom.snd _ _).comp ((D₁.prod D₂).proj (δ₀, ξ))
  let hsndCone : ∀ ⦃ξ₁ ξ₂ : Λ⦄ (h : ξ₁ ≤ ξ₂), (D₂.map h).comp (sndCone ξ₂) = sndCone ξ₁ :=
    fun ξ₁ ξ₂ h ↦ DFunLike.ext _ _ fun q ↦
      (congrArg Prod.snd (q.2 (⟨le_refl δ₀, h⟩ : (δ₀, ξ₁) ≤ (δ₀, ξ₂)))).symm
  { toFun := limitProdHom D₁ D₂
    invFun := fun q ↦ (D₁.lift fstCone hfstCone q, D₂.lift sndCone hsndCone q)
    left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Limit.ext fun _ ↦ rfl) (Limit.ext fun _ ↦ rfl)
    right_inv := by
      intro q
      exact Limit.ext fun ⟨δ, ξ⟩ ↦ Prod.ext
        (prod_limit_fst_indep D₁ D₂ q δ ξ₀ ξ) (prod_limit_snd_indep D₁ D₂ q δ₀ δ ξ)
    map_act' := (limitProdHom D₁ D₂).map_act
    continuous_toFun := continuous_limitProdHom D₁ D₂
    continuous_invFun := by
      refine Continuous.prodMk
        ((D₁.continuous_lift_iff fstCone hfstCone).mpr fun δ ↦ ?_)
        ((D₂.continuous_lift_iff sndCone hsndCone).mpr fun ξ ↦ ?_)
      · let _ : TopologicalSpace ((D₁.prod D₂).obj (δ, ξ₀)) := ⊥
        have _ : DiscreteTopology ((D₁.prod D₂).obj (δ, ξ₀)) := ⟨rfl⟩
        exact @continuous_def _ _ _ ⊥ _ |>.mpr fun U _ ↦
          (isOpen_discrete (α := (D₁.prod D₂).obj (δ, ξ₀))
            (@Prod.fst (D₁.obj δ) (D₂.obj ξ₀) ⁻¹' U)).preimage
            ((D₁.prod D₂).continuous_proj (δ, ξ₀))
      · let _ : TopologicalSpace ((D₁.prod D₂).obj (δ₀, ξ)) := ⊥
        have _ : DiscreteTopology ((D₁.prod D₂).obj (δ₀, ξ)) := ⟨rfl⟩
        exact @continuous_def _ _ _ ⊥ _ |>.mpr fun U _ ↦
          (isOpen_discrete (α := (D₁.prod D₂).obj (δ₀, ξ))
            (@Prod.snd (D₁.obj δ₀) (D₂.obj ξ) ⁻¹' U)).preimage
            ((D₁.prod D₂).continuous_proj (δ₀, ξ)) }

/-- Forward evaluation of `limitProdEquiv D₁ D₂`. -/
@[simp, grind =] theorem limitProdEquiv_apply
    {Δ : Type u} [PartialOrder Δ] [IsDirected Δ (· ≤ ·)] [Nonempty Δ]
    {Λ : Type u'} [PartialOrder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ)
    (x : D₁.Limit × D₂.Limit) (p : Δ × Λ) :
    limitProdEquiv D₁ D₂ x p = (x.1 p.1, x.2 p.2) := rfl

/-- Inverse evaluation of `limitProdEquiv D₁ D₂` at coordinates `(δ, ξ)`. -/
theorem limitProdEquiv_symm_apply
    {Δ : Type u} [PartialOrder Δ] [IsDirected Δ (· ≤ ·)] [Nonempty Δ]
    {Λ : Type u'} [PartialOrder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ)
    (q : (D₁.prod D₂).Limit) (δ : Δ) (ξ : Λ) :
    (((limitProdEquiv D₁ D₂).symm q).1 δ, ((limitProdEquiv D₁ D₂).symm q).2 ξ) = q (δ, ξ) :=
  congrArg (fun w : (D₁.prod D₂).Limit ↦ w (δ, ξ)) ((limitProdEquiv D₁ D₂).apply_symm_apply q)

end QuandleInverseSystem

/-- Binary Cartesian product `Q × S` of profinite quandles is a profinite quandle. -/
instance instIsProfiniteQuandleProd {Q S : Type u} [Quandle Q] [TopologicalSpace Q]
    [hQ : IsProfiniteQuandle Q] [Quandle S] [TopologicalSpace S] [hS : IsProfiniteQuandle S] :
    IsProfiniteQuandle (Q × S) := by
  obtain ⟨Δ, _, _, _, D₁, _, ⟨e₁⟩⟩ := hQ.exists_limit_equiv
  obtain ⟨Λ, _, _, _, D₂, _, ⟨e₂⟩⟩ := hS.exists_limit_equiv
  have hDir : IsDirected (Δ × Λ) (· ≤ ·) := isDirected_prod
  exact ⟨Δ × Λ, inferInstance, hDir, inferInstance, D₁.prod D₂, inferInstance,
    ⟨(TopQuandleEquiv.prodCongr e₁ e₂).trans (QuandleInverseSystem.limitProdEquiv D₁ D₂)⟩⟩

end BinaryProducts

/-! ### 2. Disjoint Unions of Topological and Profinite Quandles -/

section DisjointUnions

namespace DisjointUnion

/-- Continuity of the left canonical inclusion `inl : Q → DisjointUnion Q S`. -/
theorem continuous_inl {Q S : Type*} [TopologicalSpace Q] [TopologicalSpace S] :
    Continuous (inl : Q → DisjointUnion Q S) :=
  (homeomorphSum Q S).symm.continuous.comp _root_.continuous_inl
/-- Continuity of the right canonical inclusion `inr : S → DisjointUnion Q S`. -/
theorem continuous_inr {Q S : Type*} [TopologicalSpace Q] [TopologicalSpace S] :
    Continuous (inr : S → DisjointUnion Q S) :=
  (homeomorphSum Q S).symm.continuous.comp _root_.continuous_inr

/-- Continuity out of `DisjointUnion Q S` via continuity on the left and right summands. -/
theorem continuous_iff {Q S Z : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [TopologicalSpace Z] {f : DisjointUnion Q S → Z} :
    Continuous f ↔ Continuous (fun q : Q ↦ f (inl q)) ∧ Continuous (fun s : S ↦ f (inr s)) :=
  ⟨fun hf ↦ ⟨hf.comp continuous_inl, hf.comp continuous_inr⟩, fun ⟨hl, hr⟩ ↦ by
    have heq : f = Sum.elim (fun q ↦ f (inl q)) (fun s ↦ f (inr s)) ∘ homeomorphSum Q S := by
      ext x; induction x using ind <;> rfl
    rw [heq]; exact (hl.sumElim hr).comp (homeomorphSum Q S).continuous⟩

/-- Every disjoint union of topological quandles is a topological quandle under the sum topology. -/
instance instIsTopologicalQuandle {Q S : Type*} [Quandle Q] [TopologicalSpace Q]
    [IsTopologicalQuandle Q] [Quandle S] [TopologicalSpace S] [IsTopologicalQuandle S] :
    IsTopologicalQuandle (DisjointUnion Q S) := by
  let eSum : DisjointUnion Q S × DisjointUnion Q S ≃ₜ
      ((Q × Q) ⊕ (Q × S)) ⊕ ((S × Q) ⊕ (S × S)) :=
    ((homeomorphSum Q S).prodCongr (homeomorphSum Q S)).trans <|
      Homeomorph.sumProdDistrib.trans <|
        Homeomorph.prodSumDistrib.sumCongr Homeomorph.prodSumDistrib
  refine ⟨?_, ?_⟩
  · have hg : Continuous (Sum.elim
        (Sum.elim (inl ∘ fun p : Q × Q ↦ p.1 ◃ p.2) (inr ∘ (@Prod.snd Q S)))
        (Sum.elim (inl ∘ (@Prod.snd S Q)) (inr ∘ fun p : S × S ↦ p.1 ◃ p.2))) :=
      ((continuous_inl.comp IsTopologicalQuandle.continuous_act).sumElim
        (continuous_inr.comp continuous_snd)).sumElim
      ((continuous_inl.comp continuous_snd).sumElim
        (continuous_inr.comp IsTopologicalQuandle.continuous_act))
    have heq : (fun p : DisjointUnion Q S × DisjointUnion Q S ↦ p.1 ◃ p.2) =
        Sum.elim
          (Sum.elim (inl ∘ fun p : Q × Q ↦ p.1 ◃ p.2) (inr ∘ (@Prod.snd Q S)))
          (Sum.elim (inl ∘ (@Prod.snd S Q)) (inr ∘ fun p : S × S ↦ p.1 ◃ p.2)) ∘ eSum := by
      ext ⟨x, y⟩; induction x using ind <;> induction y using ind <;> rfl
    rw [heq]; exact hg.comp eSum.continuous
  · have hg : Continuous (Sum.elim
        (Sum.elim (inl ∘ fun p : Q × Q ↦ p.1 ◃⁻¹ p.2) (inr ∘ (@Prod.snd Q S)))
        (Sum.elim (inl ∘ (@Prod.snd S Q)) (inr ∘ fun p : S × S ↦ p.1 ◃⁻¹ p.2))) :=
      ((continuous_inl.comp IsTopologicalQuandle.continuous_invAct).sumElim
        (continuous_inr.comp continuous_snd)).sumElim
      ((continuous_inl.comp continuous_snd).sumElim
        (continuous_inr.comp IsTopologicalQuandle.continuous_invAct))
    have heq : (fun p : DisjointUnion Q S × DisjointUnion Q S ↦ p.1 ◃⁻¹ p.2) =
        Sum.elim
          (Sum.elim (inl ∘ fun p : Q × Q ↦ p.1 ◃⁻¹ p.2) (inr ∘ (@Prod.snd Q S)))
          (Sum.elim (inl ∘ (@Prod.snd S Q)) (inr ∘ fun p : S × S ↦ p.1 ◃⁻¹ p.2)) ∘ eSum := by
      ext ⟨x, y⟩; induction x using ind <;> induction y using ind <;> rfl
    rw [heq]; exact hg.comp eSum.continuous

/-- Disjoint union of two topological quandle isomorphisms. -/
def topQuandleEquivCongr {Q₁ Q₂ S₁ S₂ : Type*}
    [Quandle Q₁] [TopologicalSpace Q₁] [Quandle Q₂] [TopologicalSpace Q₂]
    [Quandle S₁] [TopologicalSpace S₁] [Quandle S₂] [TopologicalSpace S₂]
    (e₁ : TopQuandleEquiv Q₁ Q₂) (e₂ : TopQuandleEquiv S₁ S₂) :
    TopQuandleEquiv (DisjointUnion Q₁ S₁) (DisjointUnion Q₂ S₂) where
  toFun := map e₁.toShelfHom e₂.toShelfHom
  invFun := map e₁.symm.toShelfHom e₂.symm.toShelfHom
  left_inv x := by
    induction x using ind with
    | hl q => exact congrArg inl (e₁.symm_apply_apply q)
    | hr s => exact congrArg inr (e₂.symm_apply_apply s)
  right_inv y := by
    induction y using ind with
    | hl q => exact congrArg inl (e₁.apply_symm_apply q)
    | hr s => exact congrArg inr (e₂.apply_symm_apply s)
  map_act' := (map e₁.toShelfHom e₂.toShelfHom).map_act
  continuous_toFun := continuous_iff.mpr
    ⟨continuous_inl.comp e₁.continuous, continuous_inr.comp e₂.continuous⟩
  continuous_invFun := continuous_iff.mpr
    ⟨continuous_inl.comp e₁.continuous_symm, continuous_inr.comp e₂.continuous_symm⟩

/-- Evaluation of `DisjointUnion.topQuandleEquivCongr` on `inl q`. -/
@[simp, grind =] theorem topQuandleEquivCongr_inl {Q₁ Q₂ S₁ S₂ : Type*}
    [Quandle Q₁] [TopologicalSpace Q₁] [Quandle Q₂] [TopologicalSpace Q₂]
    [Quandle S₁] [TopologicalSpace S₁] [Quandle S₂] [TopologicalSpace S₂]
    (e₁ : TopQuandleEquiv Q₁ Q₂) (e₂ : TopQuandleEquiv S₁ S₂) (q : Q₁) :
    topQuandleEquivCongr e₁ e₂ (inl q) = inl (e₁ q) := rfl
/-- Evaluation of `DisjointUnion.topQuandleEquivCongr` on `inr s`. -/
@[simp, grind =] theorem topQuandleEquivCongr_inr {Q₁ Q₂ S₁ S₂ : Type*}
    [Quandle Q₁] [TopologicalSpace Q₁] [Quandle Q₂] [TopologicalSpace Q₂]
    [Quandle S₁] [TopologicalSpace S₁] [Quandle S₂] [TopologicalSpace S₂]
    (e₁ : TopQuandleEquiv Q₁ Q₂) (e₂ : TopQuandleEquiv S₁ S₂) (s : S₁) :
    topQuandleEquivCongr e₁ e₂ (inr s) = inr (e₂ s) := rfl

end DisjointUnion

namespace QuandleInverseSystem

/-- Disjoint-union inverse system over `Δ × Λ` with components
`DisjointUnion (D₁.obj p.1) (D₂.obj p.2)`. -/
def disjointUnion {Δ : Type u} [PartialOrder Δ] {Λ : Type u'} [PartialOrder Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ) :
    QuandleInverseSystem.{max u u', max v₁ v₂} (Δ × Λ) where
  obj p := DisjointUnion (D₁.obj p.1) (D₂.obj p.2)
  map {_ _} h := DisjointUnion.map (D₁.map h.1) (D₂.map h.2)
  map_refl p := DFunLike.ext _ _ fun x ↦ by
    induction x using DisjointUnion.ind with
    | hl q => exact congrArg DisjointUnion.inl (D₁.map_refl_apply p.1 q)
    | hr s => exact congrArg DisjointUnion.inr (D₂.map_refl_apply p.2 s)
  map_trans {_ _ _} h₁ h₂ := DFunLike.ext _ _ fun x ↦ by
    induction x using DisjointUnion.ind with
    | hl q => exact congrArg DisjointUnion.inl (D₁.map_trans_apply h₁.1 h₂.1 q)
    | hr s => exact congrArg DisjointUnion.inr (D₂.map_trans_apply h₁.2 h₂.2 s)

/-- Component type of `D₁.disjointUnion D₂` at `p : Δ × Λ`. -/
theorem disjointUnion_obj {Δ : Type u} [PartialOrder Δ] {Λ : Type u'} [PartialOrder Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ) (p : Δ × Λ) :
    (D₁.disjointUnion D₂).obj p = DisjointUnion (D₁.obj p.1) (D₂.obj p.2) := rfl
/-- Evaluation of `(D₁.disjointUnion D₂).map h` on `DisjointUnion.inl q`. -/
@[simp, grind =] theorem disjointUnion_map_inl {Δ : Type u} [PartialOrder Δ]
    {Λ : Type u'} [PartialOrder Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ)
    {p p' : Δ × Λ} (h : p ≤ p') (q : D₁.obj p'.1) :
    (D₁.disjointUnion D₂).map h (DisjointUnion.inl q) = DisjointUnion.inl (D₁.map h.1 q) := rfl
/-- Evaluation of `(D₁.disjointUnion D₂).map h` on `DisjointUnion.inr s`. -/
@[simp, grind =] theorem disjointUnion_map_inr {Δ : Type u} [PartialOrder Δ]
    {Λ : Type u'} [PartialOrder Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ)
    {p p' : Δ × Λ} (h : p ≤ p') (s : D₂.obj p'.2) :
    (D₁.disjointUnion D₂).map h (DisjointUnion.inr s) = DisjointUnion.inr (D₂.map h.2 s) := rfl
/-- Finiteness of every component of `D₁.disjointUnion D₂` when `D₁` and `D₂` are finite. -/
instance instFiniteDisjointUnionObj {Δ : Type u} [PartialOrder Δ] {Λ : Type u'} [PartialOrder Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ)
    [∀ δ, Finite (D₁.obj δ)] [∀ ξ, Finite (D₂.obj ξ)] (p : Δ × Λ) :
    Finite ((D₁.disjointUnion D₂).obj p) :=
  inferInstanceAs (Finite (DisjointUnion (D₁.obj p.1) (D₂.obj p.2)))

/-- Canonical quandle homomorphism from `DisjointUnion D₁.Limit D₂.Limit` into
`(D₁.disjointUnion D₂).Limit`. -/
def limitDisjointUnionHom {Δ : Type u} [PartialOrder Δ] {Λ : Type u'} [PartialOrder Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ) :
    DisjointUnion D₁.Limit D₂.Limit →◃ (D₁.disjointUnion D₂).Limit :=
  let φl : D₁.Limit →◃ (D₁.disjointUnion D₂).Limit :=
    (D₁.disjointUnion D₂).lift
      (fun p ↦ (DisjointUnion.inlHom _ _).comp (D₁.proj p.1))
      (fun _ _ h ↦ DFunLike.ext _ _ fun x ↦ congrArg DisjointUnion.inl (D₁.map_proj h.1 x))
  let φr : D₂.Limit →◃ (D₁.disjointUnion D₂).Limit :=
    (D₁.disjointUnion D₂).lift
      (fun p ↦ (DisjointUnion.inrHom _ _).comp (D₂.proj p.2))
      (fun _ _ h ↦ DFunLike.ext _ _ fun y ↦ congrArg DisjointUnion.inr (D₂.map_proj h.2 y))
  DisjointUnion.lift φl φr fun _ _ ↦ ⟨Limit.ext fun _ ↦ rfl, Limit.ext fun _ ↦ rfl⟩

/-- Evaluation of `limitDisjointUnionHom D₁ D₂` on `DisjointUnion.inl x`. -/
@[simp, grind =] theorem limitDisjointUnionHom_inl {Δ : Type u} [PartialOrder Δ]
    {Λ : Type u'} [PartialOrder Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ)
    (x : D₁.Limit) (p : Δ × Λ) :
    limitDisjointUnionHom D₁ D₂ (DisjointUnion.inl x) p = DisjointUnion.inl (x p.1) := rfl
/-- Evaluation of `limitDisjointUnionHom D₁ D₂` on `DisjointUnion.inr y`. -/
@[simp, grind =] theorem limitDisjointUnionHom_inr {Δ : Type u} [PartialOrder Δ]
    {Λ : Type u'} [PartialOrder Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ)
    (y : D₂.Limit) (p : Δ × Λ) :
    limitDisjointUnionHom D₁ D₂ (DisjointUnion.inr y) p = DisjointUnion.inr (y p.2) := rfl

/-- Continuity of `limitDisjointUnionHom D₁ D₂`. -/
theorem continuous_limitDisjointUnionHom {Δ : Type u} [PartialOrder Δ]
    {Λ : Type u'} [PartialOrder Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ) :
    Continuous (limitDisjointUnionHom D₁ D₂) := by
  let _ : ∀ p : Δ × Λ, TopologicalSpace ((D₁.disjointUnion D₂).obj p) := fun _ ↦ ⊥
  refine DisjointUnion.continuous_iff.mpr ⟨?_, ?_⟩
  · rw [continuous_induced_rng, continuous_pi_iff]; intro p
    let _ : TopologicalSpace (D₁.obj p.1) := ⊥; have _ : DiscreteTopology (D₁.obj p.1) := ⟨rfl⟩
    exact @continuous_def _ _ _ ⊥ _ |>.mpr fun U _ ↦
      (isOpen_discrete (DisjointUnion.inl ⁻¹' U)).preimage (D₁.continuous_proj p.1)
  · rw [continuous_induced_rng, continuous_pi_iff]; intro p
    let _ : TopologicalSpace (D₂.obj p.2) := ⊥; have _ : DiscreteTopology (D₂.obj p.2) := ⟨rfl⟩
    exact @continuous_def _ _ _ ⊥ _ |>.mpr fun U _ ↦
      (isOpen_discrete (DisjointUnion.inr ⁻¹' U)).preimage (D₂.continuous_proj p.2)

private theorem disjointUnion_limit_all_inl {Δ : Type u} [PartialOrder Δ] [IsDirected Δ (· ≤ ·)]
    {Λ : Type u'} [PartialOrder Λ] [IsDirected Λ (· ≤ ·)]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ)
    (v : (D₁.disjointUnion D₂).Limit) {p₁ : Δ × Λ} {q₁ : D₁.obj p₁.1}
    (hv : v p₁ = DisjointUnion.inl q₁) (p₂ : Δ × Λ) :
    ∃ q₂ : D₁.obj p₂.1, v p₂ = DisjointUnion.inl q₂ := by
  obtain ⟨p₃, hp₁₃, hp₂₃⟩ := @exists_ge_ge (Δ × Λ) _ isDirected_prod p₁ p₂
  have h₁ := v.2 hp₁₃; have h₂ := v.2 hp₂₃
  rcases h₃ : (v p₃).toSum with q₃ | s₃
  · have h₃' : v p₃ = DisjointUnion.inl q₃ := by rw [← DisjointUnion.ofSum_toSum (v p₃), h₃]; rfl
    rw [h₃', disjointUnion_map_inl] at h₂; exact ⟨D₁.map hp₂₃.1 q₃, h₂⟩
  · have h₃' : v p₃ = DisjointUnion.inr s₃ := by rw [← DisjointUnion.ofSum_toSum (v p₃), h₃]; rfl
    rw [hv, h₃', disjointUnion_map_inr] at h₁; exact False.elim (DisjointUnion.inl_ne_inr _ _ h₁)

private theorem disjointUnion_limit_all_inr {Δ : Type u} [PartialOrder Δ] [IsDirected Δ (· ≤ ·)]
    {Λ : Type u'} [PartialOrder Λ] [IsDirected Λ (· ≤ ·)]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ)
    (v : (D₁.disjointUnion D₂).Limit) {p₁ : Δ × Λ} {s₁ : D₂.obj p₁.2}
    (hv : v p₁ = DisjointUnion.inr s₁) (p₂ : Δ × Λ) :
    ∃ s₂ : D₂.obj p₂.2, v p₂ = DisjointUnion.inr s₂ := by
  obtain ⟨p₃, hp₁₃, hp₂₃⟩ := @exists_ge_ge (Δ × Λ) _ isDirected_prod p₁ p₂
  have h₁ := v.2 hp₁₃; have h₂ := v.2 hp₂₃
  rcases h₃ : (v p₃).toSum with q₃ | s₃
  · have h₃' : v p₃ = DisjointUnion.inl q₃ := by rw [← DisjointUnion.ofSum_toSum (v p₃), h₃]; rfl
    rw [hv, h₃', disjointUnion_map_inl] at h₁; exact False.elim (DisjointUnion.inr_ne_inl _ _ h₁)
  · have h₃' : v p₃ = DisjointUnion.inr s₃ := by rw [← DisjointUnion.ofSum_toSum (v p₃), h₃]; rfl
    rw [h₃', disjointUnion_map_inr] at h₂; exact ⟨D₂.map hp₂₃.2 s₃, h₂⟩

/-- Bijectivity of `limitDisjointUnionHom D₁ D₂` over nonempty directed posets. -/
theorem bijective_limitDisjointUnionHom
    {Δ : Type u} [PartialOrder Δ] [IsDirected Δ (· ≤ ·)] [Nonempty Δ]
    {Λ : Type u'} [PartialOrder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ) :
    Function.Bijective (limitDisjointUnionHom D₁ D₂) := by
  classical
  let δ₀ : Δ := Classical.arbitrary Δ
  let ξ₀ : Λ := Classical.arbitrary Λ
  constructor
  · intro u₁ u₂ h
    induction u₁ using DisjointUnion.ind with
    | hl x₁ =>
      induction u₂ using DisjointUnion.ind with
      | hl x₂ =>
        refine congrArg DisjointUnion.inl
          (Limit.ext fun δ ↦ DisjointUnion.inl_injective (S := D₂.obj ξ₀) ?_)
        exact congrArg (fun w : (D₁.disjointUnion D₂).Limit ↦ w (δ, ξ₀)) h
      | hr _ =>
        have h₀ := congrArg (fun w : (D₁.disjointUnion D₂).Limit ↦ w (δ₀, ξ₀)) h
        exact False.elim (DisjointUnion.inl_ne_inr _ _ h₀)
    | hr y₁ =>
      induction u₂ using DisjointUnion.ind with
      | hl _ =>
        have h₀ := congrArg (fun w : (D₁.disjointUnion D₂).Limit ↦ w (δ₀, ξ₀)) h
        exact False.elim (DisjointUnion.inr_ne_inl _ _ h₀)
      | hr y₂ =>
        refine congrArg DisjointUnion.inr
          (Limit.ext fun ξ ↦ DisjointUnion.inr_injective (Q := D₁.obj δ₀) ?_)
        exact congrArg (fun w : (D₁.disjointUnion D₂).Limit ↦ w (δ₀, ξ)) h
  · intro v
    rcases hv₀ : (v (δ₀, ξ₀)).toSum with q₀ | s₀
    · have hv₀' : v (δ₀, ξ₀) = DisjointUnion.inl q₀ := by
        rw [← DisjointUnion.ofSum_toSum (v (δ₀, ξ₀)), hv₀]; rfl
      have hall := fun p ↦ disjointUnion_limit_all_inl D₁ D₂ v hv₀' p
      let xFun : ∀ δ : Δ, D₁.obj δ := fun δ ↦ (hall (δ, ξ₀)).choose
      have hx₀ : ∀ δ : Δ, v (δ, ξ₀) = DisjointUnion.inl (xFun δ) :=
        fun δ ↦ (hall (δ, ξ₀)).choose_spec
      have hxAll : ∀ (δ : Δ) (ξ : Λ), v (δ, ξ) = DisjointUnion.inl (xFun δ) := by
        intro δ ξ
        obtain ⟨η, h₁, h₂⟩ := exists_ge_ge ξ₀ ξ
        obtain ⟨qη, hqη⟩ := hall (δ, η)
        have e₁ := v.2 (⟨le_refl δ, h₁⟩ : (δ, ξ₀) ≤ (δ, η))
        have e₂ := v.2 (⟨le_refl δ, h₂⟩ : (δ, ξ) ≤ (δ, η))
        rw [hx₀ δ, hqη, disjointUnion_map_inl, map_refl_apply] at e₁
        rw [hqη, disjointUnion_map_inl, map_refl_apply, ← DisjointUnion.inl_injective e₁] at e₂
        exact e₂
      have hxCompat : ∀ ⦃δ₁ δ₂ : Δ⦄ (h : δ₁ ≤ δ₂), xFun δ₁ = D₁.map h (xFun δ₂) := by
        intro δ₁ δ₂ h
        have hp := v.2 (⟨h, le_refl ξ₀⟩ : (δ₁, ξ₀) ≤ (δ₂, ξ₀))
        rw [hx₀ δ₁, hx₀ δ₂, disjointUnion_map_inl] at hp
        exact DisjointUnion.inl_injective hp
      exact ⟨DisjointUnion.inl ⟨xFun, hxCompat⟩, Limit.ext fun ⟨δ, ξ⟩ ↦ (hxAll δ ξ).symm⟩
    · have hv₀' : v (δ₀, ξ₀) = DisjointUnion.inr s₀ := by
        rw [← DisjointUnion.ofSum_toSum (v (δ₀, ξ₀)), hv₀]; rfl
      have hall := fun p ↦ disjointUnion_limit_all_inr D₁ D₂ v hv₀' p
      let yFun : ∀ ξ : Λ, D₂.obj ξ := fun ξ ↦ (hall (δ₀, ξ)).choose
      have hy₀ : ∀ ξ : Λ, v (δ₀, ξ) = DisjointUnion.inr (yFun ξ) :=
        fun ξ ↦ (hall (δ₀, ξ)).choose_spec
      have hyAll : ∀ (δ : Δ) (ξ : Λ), v (δ, ξ) = DisjointUnion.inr (yFun ξ) := by
        intro δ ξ
        obtain ⟨γ, h₁, h₂⟩ := exists_ge_ge δ₀ δ
        obtain ⟨sγ, hsγ⟩ := hall (γ, ξ)
        have e₁ := v.2 (⟨h₁, le_refl ξ⟩ : (δ₀, ξ) ≤ (γ, ξ))
        have e₂ := v.2 (⟨h₂, le_refl ξ⟩ : (δ, ξ) ≤ (γ, ξ))
        rw [hy₀ ξ, hsγ, disjointUnion_map_inr, map_refl_apply] at e₁
        rw [hsγ, disjointUnion_map_inr, map_refl_apply, ← DisjointUnion.inr_injective e₁] at e₂
        exact e₂
      have hyCompat : ∀ ⦃ξ₁ ξ₂ : Λ⦄ (h : ξ₁ ≤ ξ₂), yFun ξ₁ = D₂.map h (yFun ξ₂) := by
        intro ξ₁ ξ₂ h
        have hp := v.2 (⟨le_refl δ₀, h⟩ : (δ₀, ξ₁) ≤ (δ₀, ξ₂))
        rw [hy₀ ξ₁, hy₀ ξ₂, disjointUnion_map_inr] at hp
        exact DisjointUnion.inr_injective hp
      exact ⟨DisjointUnion.inr ⟨yFun, hyCompat⟩, Limit.ext fun ⟨δ, ξ⟩ ↦ (hyAll δ ξ).symm⟩

/-- `limitDisjointUnionHom D₁ D₂` is an open map over nonempty directed posets. -/
theorem isOpenMap_limitDisjointUnionHom
    {Δ : Type u} [PartialOrder Δ] [IsDirected Δ (· ≤ ·)] [Nonempty Δ]
    {Λ : Type u'} [PartialOrder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ) :
    IsOpenMap (limitDisjointUnionHom D₁ D₂) := by
  classical
  let δ₀ : Δ := Classical.arbitrary Δ
  let ξ₀ : Λ := Classical.arbitrary Λ
  have hbij := bijective_limitDisjointUnionHom D₁ D₂
  intro W hW
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨u, huW, rfl⟩
  induction u using DisjointUnion.ind with
  | hl x =>
    have hWl : IsOpen (DisjointUnion.inl ⁻¹' W) := hW.preimage DisjointUnion.continuous_inl
    obtain ⟨_, ⟨δ, q, rfl⟩, hxB, hBW⟩ :=
      D₁.isTopologicalBasis_slimBasis.mem_nhds_iff.mp (hWl.mem_nhds huW)
    refine ⟨(D₁.disjointUnion D₂).proj (δ, ξ₀) ⁻¹' {DisjointUnion.inl q}, ?_,
      (D₁.disjointUnion D₂).isOpen_preimage_proj_singleton (δ, ξ₀) (DisjointUnion.inl q),
      congrArg DisjointUnion.inl hxB⟩
    intro v hv; obtain ⟨u', rfl⟩ := hbij.2 v
    induction u' using DisjointUnion.ind with
    | hl x' => exact ⟨DisjointUnion.inl x', hBW (DisjointUnion.inl_injective hv), rfl⟩
    | hr _ => exact False.elim (DisjointUnion.inr_ne_inl _ _ hv)
  | hr y =>
    have hWr : IsOpen (DisjointUnion.inr ⁻¹' W) := hW.preimage DisjointUnion.continuous_inr
    obtain ⟨_, ⟨ξ, s, rfl⟩, hyB, hBW⟩ :=
      D₂.isTopologicalBasis_slimBasis.mem_nhds_iff.mp (hWr.mem_nhds huW)
    refine ⟨(D₁.disjointUnion D₂).proj (δ₀, ξ) ⁻¹' {DisjointUnion.inr s}, ?_,
      (D₁.disjointUnion D₂).isOpen_preimage_proj_singleton (δ₀, ξ) (DisjointUnion.inr s),
      congrArg DisjointUnion.inr hyB⟩
    intro v hv; obtain ⟨u', rfl⟩ := hbij.2 v
    induction u' using DisjointUnion.ind with
    | hl _ => exact False.elim (DisjointUnion.inl_ne_inr _ _ hv)
    | hr y' => exact ⟨DisjointUnion.inr y', hBW (DisjointUnion.inr_injective hv), rfl⟩

/-- Topological quandle isomorphism between `DisjointUnion D₁.Limit D₂.Limit` and
`(D₁.disjointUnion D₂).Limit` over nonempty directed posets `Δ` and `Λ`. -/
noncomputable def limitDisjointUnionEquiv
    {Δ : Type u} [PartialOrder Δ] [IsDirected Δ (· ≤ ·)] [Nonempty Δ]
    {Λ : Type u'} [PartialOrder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ) :
    TopQuandleEquiv (DisjointUnion D₁.Limit D₂.Limit) (D₁.disjointUnion D₂).Limit :=
  let eAlg := ShelfEquiv.ofBijective (limitDisjointUnionHom D₁ D₂)
    (bijective_limitDisjointUnionHom D₁ D₂)
  { eAlg,
    eAlg.toEquiv.toHomeomorphOfContinuousOpen
      (continuous_limitDisjointUnionHom D₁ D₂)
      (isOpenMap_limitDisjointUnionHom D₁ D₂) with }

/-- Evaluation of `limitDisjointUnionEquiv D₁ D₂` on `DisjointUnion.inl x`. -/
@[simp, grind =] theorem limitDisjointUnionEquiv_inl
    {Δ : Type u} [PartialOrder Δ] [IsDirected Δ (· ≤ ·)] [Nonempty Δ]
    {Λ : Type u'} [PartialOrder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ)
    (x : D₁.Limit) (p : Δ × Λ) :
    limitDisjointUnionEquiv D₁ D₂ (DisjointUnion.inl x) p = DisjointUnion.inl (x p.1) := rfl
/-- Evaluation of `limitDisjointUnionEquiv D₁ D₂` on `DisjointUnion.inr y`. -/
@[simp, grind =] theorem limitDisjointUnionEquiv_inr
    {Δ : Type u} [PartialOrder Δ] [IsDirected Δ (· ≤ ·)] [Nonempty Δ]
    {Λ : Type u'} [PartialOrder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D₁ : QuandleInverseSystem.{u, v₁} Δ) (D₂ : QuandleInverseSystem.{u', v₂} Λ)
    (y : D₂.Limit) (p : Δ × Λ) :
    limitDisjointUnionEquiv D₁ D₂ (DisjointUnion.inr y) p = DisjointUnion.inr (y p.2) := rfl

end QuandleInverseSystem

/-- Disjoint union `DisjointUnion Q S` of profinite quandles is a profinite quandle. -/
instance DisjointUnion.instIsProfiniteQuandle {Q S : Type u} [Quandle Q] [TopologicalSpace Q]
    [hQ : IsProfiniteQuandle Q] [Quandle S] [TopologicalSpace S] [hS : IsProfiniteQuandle S] :
    IsProfiniteQuandle (DisjointUnion Q S) := by
  obtain ⟨Δ, _, _, _, D₁, _, ⟨e₁⟩⟩ := hQ.exists_limit_equiv
  obtain ⟨Λ, _, _, _, D₂, _, ⟨e₂⟩⟩ := hS.exists_limit_equiv
  have hDir : IsDirected (Δ × Λ) (· ≤ ·) := isDirected_prod
  exact ⟨Δ × Λ, inferInstance, hDir, inferInstance, D₁.disjointUnion D₂, inferInstance,
    ⟨(DisjointUnion.topQuandleEquivCongr e₁ e₂).trans
      (QuandleInverseSystem.limitDisjointUnionEquiv D₁ D₂)⟩⟩

end DisjointUnions

/-! ### 3. Arbitrary Indexed Products of Inverse Systems and Profinite Quandles -/

section ArbitraryProducts

/-- Indexed Cartesian product of topological quandle isomorphisms. -/
def TopQuandleEquiv.piCongrRight {ι : Type*} {Q₁ Q₂ : ι → Type*}
    [∀ i, Quandle (Q₁ i)] [∀ i, TopologicalSpace (Q₁ i)]
    [∀ i, Quandle (Q₂ i)] [∀ i, TopologicalSpace (Q₂ i)]
    (e : ∀ i, TopQuandleEquiv (Q₁ i) (Q₂ i)) :
    TopQuandleEquiv (∀ i, Q₁ i) (∀ i, Q₂ i) where
  toFun x i := e i (x i)
  invFun y i := (e i).symm (y i)
  left_inv x := funext fun i ↦ (e i).symm_apply_apply (x i)
  right_inv y := funext fun i ↦ (e i).apply_symm_apply (y i)
  map_act' {x y} := funext fun i ↦ (e i).map_act (x i) (y i)
  continuous_toFun := continuous_pi fun i ↦ (e i).continuous.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ (e i).continuous_symm.comp (continuous_apply i)

/-- Coordinate evaluation of `TopQuandleEquiv.piCongrRight e`. -/
@[simp, grind =] theorem TopQuandleEquiv.piCongrRight_apply {ι : Type*} {Q₁ Q₂ : ι → Type*}
    [∀ i, Quandle (Q₁ i)] [∀ i, TopologicalSpace (Q₁ i)]
    [∀ i, Quandle (Q₂ i)] [∀ i, TopologicalSpace (Q₂ i)]
    (e : ∀ i, TopQuandleEquiv (Q₁ i) (Q₂ i)) (x : ∀ i, Q₁ i) (i : ι) :
    TopQuandleEquiv.piCongrRight e x i = e i (x i) := rfl
/-- Coordinate evaluation of `(TopQuandleEquiv.piCongrRight e).symm`. -/
@[simp, grind =] theorem TopQuandleEquiv.piCongrRight_symm_apply {ι : Type*} {Q₁ Q₂ : ι → Type*}
    [∀ i, Quandle (Q₁ i)] [∀ i, TopologicalSpace (Q₁ i)]
    [∀ i, Quandle (Q₂ i)] [∀ i, TopologicalSpace (Q₂ i)]
    (e : ∀ i, TopQuandleEquiv (Q₁ i) (Q₂ i)) (y : ∀ i, Q₂ i) (i : ι) :
    (TopQuandleEquiv.piCongrRight e).symm y i = (e i).symm (y i) := rfl

/-- Index poset `Σ (J : Finset ι), ∀ i : J, Λ i.1` of finite index subsets and component indices
for an arbitrary product of inverse systems. -/
def PiSystemIndex {ι : Type u} (Λ : ι → Type v) : Type (max u v) :=
  Σ (J : Finset ι), ∀ i : J, Λ i.1

namespace PiSystemIndex

/-- Empty-subset base element of `PiSystemIndex Λ`. -/
def empty {ι : Type u} {Λ : ι → Type v} : PiSystemIndex Λ :=
  ⟨∅, fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)⟩
/-- `PiSystemIndex Λ` is always inhabited by `empty` (even when `ι` is empty). -/
instance instInhabited {ι : Type u} {Λ : ι → Type v} : Inhabited (PiSystemIndex Λ) := ⟨empty⟩

/-- Singleton element `({i}, α)` in `PiSystemIndex Λ`. -/
def singleton {ι : Type u} {Λ : ι → Type v} (i : ι) (α : Λ i) : PiSystemIndex Λ :=
  ⟨{i}, fun j ↦ Eq.recOn (Finset.mem_singleton.mp j.2).symm α⟩
/-- Base coordinate of `singleton i α` at `⟨i, Finset.mem_singleton_self i⟩` equals `α`. -/
theorem singleton_coord_self {ι : Type u} {Λ : ι → Type v} (i : ι) (α : Λ i) :
    (singleton i α).2 ⟨i, Finset.mem_singleton_self i⟩ = α := rfl

section Order
variable {ι : Type u} {Λ : ι → Type v} [∀ i, PartialOrder (Λ i)]

/-- Partial order on `PiSystemIndex Λ` by finite-subset inclusion and coordinatewise order. -/
instance instPartialOrder : PartialOrder (PiSystemIndex Λ) where
  le p q := ∃ hJK : p.1 ⊆ q.1, ∀ i : p.1, p.2 i ≤ q.2 ⟨i.1, hJK i.2⟩
  le_refl p := ⟨Finset.Subset.refl p.1, fun i ↦ le_refl (p.2 i)⟩
  le_trans _ _ _ := fun ⟨h₁₂, hf⟩ ⟨h₂₃, hg⟩ ↦
    ⟨h₁₂.trans h₂₃, fun i ↦ (hf i).trans (hg ⟨i.1, h₁₂ i.2⟩)⟩
  le_antisymm := by
    rintro ⟨J, f⟩ ⟨K, g⟩ ⟨hJK, hf⟩ ⟨hKJ, hg⟩
    have hEq : J = K := Finset.Subset.antisymm hJK hKJ
    subst hEq; congr; funext i; exact le_antisymm (hf i) (hg i)

/-- Explicit characterization of the partial order on `PiSystemIndex Λ`. -/
@[simp, grind =] theorem le_iff {p q : PiSystemIndex Λ} :
    p ≤ q ↔ ∃ hJK : p.1 ⊆ q.1, ∀ i : p.1, p.2 i ≤ q.2 ⟨i.1, hJK i.2⟩ := Iff.rfl
/-- Underlying finite-subset inclusion extracted from `p ≤ q` in `PiSystemIndex Λ`. -/
theorem subset_of_le {p q : PiSystemIndex Λ} (h : p ≤ q) : p.1 ⊆ q.1 := let ⟨hJK, _⟩ := h; hJK
/-- Coordinatewise inequality extracted from `p ≤ q` in `PiSystemIndex Λ`. -/
theorem le_coord_of_le {p q : PiSystemIndex Λ} (h : p ≤ q) (i : p.1) :
    p.2 i ≤ q.2 ⟨i.1, subset_of_le h i.2⟩ := let ⟨_, hf⟩ := h; hf i

/-- `PiSystemIndex Λ` is directed whenever every `Λ i` is directed. -/
instance instIsDirected [∀ i, IsDirected (Λ i) (· ≤ ·)] :
    IsDirected (PiSystemIndex Λ) (· ≤ ·) where
  directed := by
    rintro ⟨J, f⟩ ⟨K, g⟩; classical
    let ν : ∀ i : (J ∪ K : Finset ι), Λ i.1 := fun i ↦
      if hj : i.1 ∈ J then
        if hk : i.1 ∈ K then (exists_ge_ge (f ⟨i.1, hj⟩) (g ⟨i.1, hk⟩)).choose else f ⟨i.1, hj⟩
      else g ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hj⟩
    refine ⟨⟨J ∪ K, ν⟩, ⟨Finset.subset_union_left, fun i ↦ ?_⟩,
      ⟨Finset.subset_union_right, fun i ↦ ?_⟩⟩
    · dsimp only [ν]; split_ifs with hj hk
      · exact (exists_ge_ge (f ⟨i.1, hj⟩) (g ⟨i.1, hk⟩)).choose_spec.1
      · exact le_rfl
      · exact False.elim (hj i.2)
    · dsimp only [ν]; split_ifs with hj hk
      · exact (exists_ge_ge (f ⟨i.1, hj⟩) (g ⟨i.1, hk⟩)).choose_spec.2
      · exact False.elim (hk i.2)
      · exact le_rfl

/-- Monotonicity of `singleton i` in the second argument. -/
theorem singleton_mono {i : ι} {α β : Λ i} (h : α ≤ β) :
    singleton i α ≤ singleton i β := by
  refine ⟨Finset.Subset.refl {i}, ?_⟩; rintro ⟨j, hj⟩
  have hji : j = i := Finset.mem_singleton.mp hj; subst hji
  have hj_eq : hj = Finset.mem_singleton_self j := Subsingleton.elim _ _; subst hj_eq; exact h

/-- Every coordinate `j : p.1` of `p : PiSystemIndex Λ` bounds `singleton j.1 (p.2 j) ≤ p`. -/
theorem singleton_le (p : PiSystemIndex Λ) (j : p.1) :
    singleton j.1 (p.2 j) ≤ p := by
  refine ⟨Finset.singleton_subset_iff.mpr j.2, ?_⟩; rintro ⟨k, hk⟩
  have hkj : k = j.1 := Finset.mem_singleton.mp hk; subst hkj
  have hk_eq : hk = Finset.mem_singleton_self j.1 := Subsingleton.elim _ _; subst hk_eq
  exact le_rfl

end Order
end PiSystemIndex

namespace QuandleInverseSystem

/-- Inverse system of finitary subproducts over `PiSystemIndex Λ` for an indexed family of inverse
systems `D : ∀ i : ι, QuandleInverseSystem (Λ i)`. -/
def pi {ι : Type u} {Λ : ι → Type v} [∀ i, PartialOrder (Λ i)]
    (D : ∀ i : ι, QuandleInverseSystem.{v, w} (Λ i)) :
    QuandleInverseSystem.{max u v, max u w} (PiSystemIndex Λ) where
  obj p := ∀ j : p.1, (D j.1).obj (p.2 j)
  map {_ _} h :=
    { toFun := fun x j ↦
        (D j.1).map (PiSystemIndex.le_coord_of_le h j) (x ⟨j.1, PiSystemIndex.subset_of_le h j.2⟩)
      map_act' := funext fun j ↦ ((D j.1).map _).map_act }
  map_refl p := DFunLike.ext _ _ fun x ↦ funext fun j ↦ (D j.1).map_refl_apply (p.2 j) (x j)
  map_trans {_ _ _} h₁ h₂ := DFunLike.ext _ _ fun x ↦ funext fun j ↦
    (D j.1).map_trans_apply
      (PiSystemIndex.le_coord_of_le h₁ j)
      (PiSystemIndex.le_coord_of_le h₂ ⟨j.1, PiSystemIndex.subset_of_le h₁ j.2⟩)
      (x ⟨j.1, PiSystemIndex.subset_of_le (h₁.trans h₂) j.2⟩)

/-- Component type of `QuandleInverseSystem.pi D` at `p : PiSystemIndex Λ`. -/
@[simp] theorem pi_obj {ι : Type u} {Λ : ι → Type v} [∀ i, PartialOrder (Λ i)]
    (D : ∀ i : ι, QuandleInverseSystem.{v, w} (Λ i)) (p : PiSystemIndex Λ) :
    (pi D).obj p = (∀ j : p.1, (D j.1).obj (p.2 j)) := rfl
/-- Finiteness of every component of `QuandleInverseSystem.pi D` when all `(D i).obj α` are
finite. -/
instance instFinitePiObj {ι : Type u} {Λ : ι → Type v} [∀ i, PartialOrder (Λ i)]
    (D : ∀ i : ι, QuandleInverseSystem.{v, w} (Λ i))
    [∀ (i : ι) (α : Λ i), Finite ((D i).obj α)] (p : PiSystemIndex Λ) :
    Finite ((pi D).obj p) := inferInstanceAs (Finite (∀ j : p.1, (D j.1).obj (p.2 j)))

/-- Canonical quandle homomorphism `(∀ i : ι, (D i).Limit) →◃ (QuandleInverseSystem.pi D).Limit`. -/
def limitPiHom {ι : Type u} {Λ : ι → Type v} [∀ i, PartialOrder (Λ i)]
    (D : ∀ i : ι, QuandleInverseSystem.{v, w} (Λ i)) :
    (∀ i : ι, (D i).Limit) →◃ (pi D).Limit :=
  (pi D).lift
    (fun p ↦ { toFun := fun x j ↦ x j.1 (p.2 j), map_act' := funext fun _ ↦ rfl })
    (fun _ _ h ↦ DFunLike.ext _ _ fun x ↦ funext fun j ↦
      (D j.1).map_proj (PiSystemIndex.le_coord_of_le h j) (x j.1))

/-- Coordinate evaluation of `limitPiHom D`. -/
@[simp, grind =] theorem limitPiHom_apply {ι : Type u} {Λ : ι → Type v} [∀ i, PartialOrder (Λ i)]
    (D : ∀ i : ι, QuandleInverseSystem.{v, w} (Λ i))
    (x : ∀ i : ι, (D i).Limit) (p : PiSystemIndex Λ) (j : p.1) :
    limitPiHom D x p j = x j.1 (p.2 j) := rfl

/-- Topological quandle isomorphism between `∀ i : ι, (D i).Limit` and
`(QuandleInverseSystem.pi D).Limit`. -/
def limitPiEquiv {ι : Type u} {Λ : ι → Type v} [∀ i, PartialOrder (Λ i)]
    (D : ∀ i : ι, QuandleInverseSystem.{v, w} (Λ i)) :
    TopQuandleEquiv (∀ i : ι, (D i).Limit) (pi D).Limit :=
  let evalSing : ∀ (i : ι) (α : Λ i), (pi D).obj (PiSystemIndex.singleton i α) →◃ (D i).obj α :=
    fun i α ↦ ShelfHom.piEval
      (fun j : (PiSystemIndex.singleton i α).1 ↦ (D j.1).obj ((PiSystemIndex.singleton i α).2 j))
      ⟨i, Finset.mem_singleton_self i⟩
  let invCoord : ∀ (i : ι) (α : Λ i), (pi D).Limit →◃ (D i).obj α :=
    fun i α ↦ (evalSing i α).comp ((pi D).proj (PiSystemIndex.singleton i α))
  let hinvCoord : ∀ (i : ι) ⦃α β : Λ i⦄ (h : α ≤ β),
      ((D i).map h).comp (invCoord i β) = invCoord i α :=
    fun i _ _ h ↦ DFunLike.ext _ _ fun y ↦
      (congrFun (y.2 (PiSystemIndex.singleton_mono h)) ⟨i, Finset.mem_singleton_self i⟩).symm
  { toFun := limitPiHom D
    invFun := fun y i ↦ (D i).lift (invCoord i) (hinvCoord i) y
    left_inv := fun _ ↦ funext fun _ ↦ Limit.ext fun _ ↦ rfl
    right_inv := fun y ↦ Limit.ext fun p ↦ funext fun j ↦ by
      have hy := congrFun (y.2 (PiSystemIndex.singleton_le p j))
        ⟨j.1, Finset.mem_singleton_self j.1⟩
      change y (PiSystemIndex.singleton j.1 (p.2 j)) ⟨j.1, Finset.mem_singleton_self j.1⟩ = y p j
      rw [hy]; exact (D j.1).map_refl_apply (p.2 j) (y p j)
    map_act' := (limitPiHom D).map_act
    continuous_toFun := by
      refine ((pi D).continuous_lift_iff _ _).mpr fun p ↦ ?_
      let _ : ∀ j : p.1, TopologicalSpace ((D j.1).obj (p.2 j)) := fun _ ↦ ⊥
      have _ : ∀ j : p.1, DiscreteTopology ((D j.1).obj (p.2 j)) := fun _ ↦ ⟨rfl⟩
      have hc : Continuous (fun (x : ∀ i : ι, (D i).Limit) (j : p.1) ↦ x j.1 (p.2 j)) :=
        continuous_pi fun j ↦ ((D j.1).continuous_proj (p.2 j)).comp (continuous_apply j.1)
      exact @continuous_def _ _ _ ⊥ _ |>.mpr fun U _ ↦
        (isOpen_discrete (α := ∀ j : p.1, (D j.1).obj (p.2 j)) U).preimage hc
    continuous_invFun := by
      refine continuous_pi fun i ↦ ((D i).continuous_lift_iff _ _).mpr fun α ↦ ?_
      let _ : TopologicalSpace ((pi D).obj (PiSystemIndex.singleton i α)) := ⊥
      have _ : DiscreteTopology ((pi D).obj (PiSystemIndex.singleton i α)) := ⟨rfl⟩
      exact @continuous_def _ _ _ ⊥ _ |>.mpr fun U _ ↦
        (isOpen_discrete (evalSing i α ⁻¹' U)).preimage
          ((pi D).continuous_proj (PiSystemIndex.singleton i α)) }

/-- Forward evaluation of `limitPiEquiv D`. -/
@[simp, grind =] theorem limitPiEquiv_apply {ι : Type u} {Λ : ι → Type v} [∀ i, PartialOrder (Λ i)]
    (D : ∀ i : ι, QuandleInverseSystem.{v, w} (Λ i))
    (x : ∀ i : ι, (D i).Limit) (p : PiSystemIndex Λ) (j : p.1) :
    limitPiEquiv D x p j = x j.1 (p.2 j) := rfl

end QuandleInverseSystem

/-- Arbitrary indexed Cartesian product `∀ i : ι, Q i` of profinite quandles is a profinite
quandle. -/
instance instIsProfiniteQuandlePi {ι : Type u} {Q : ι → Type u}
    [∀ i, Quandle (Q i)] [∀ i, TopologicalSpace (Q i)] [hQ : ∀ i, IsProfiniteQuandle (Q i)] :
    IsProfiniteQuandle (∀ i : ι, Q i) := by
  classical
  choose Λ instPO instDir instNe D instFin hexists using fun i ↦ (hQ i).exists_limit_equiv
  let e : ∀ i : ι, TopQuandleEquiv (Q i) (D i).Limit := fun i ↦ (hexists i).some
  exact ⟨PiSystemIndex Λ, inferInstance, inferInstance, inferInstance,
    QuandleInverseSystem.pi D, inferInstance,
    ⟨(TopQuandleEquiv.piCongrRight e).trans (QuandleInverseSystem.limitPiEquiv D)⟩⟩

end ArbitraryProducts

/-! ### 4. Characterization of Dense Subquandles of Inverse Limits -/

section DenseSubquandles

namespace QuandleInverseSystem
variable {Λ : Type u} [PartialOrder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]

/-- Over a nonempty directed poset `Λ`, a subquandle `S ≤ D.Limit` is dense in `D.Limit` if and
only if every projection image `D.proj α q` of an element `q : D.Limit` is attained on `S`. -/
theorem dense_subquandle_iff_forall_proj_eq (D : QuandleInverseSystem.{u, v} Λ)
    (S : Subquandle D.Limit) :
    Dense (S : Set D.Limit) ↔ ∀ (α : Λ) (q : D.Limit), ∃ s : S, D.proj α s.1 = D.proj α q := by
  constructor
  · intro hD α q
    obtain ⟨s, hsU, hsS⟩ := hD.inter_open_nonempty _
      (D.isOpen_preimage_proj_singleton α (D.proj α q)) ⟨q, rfl⟩
    exact ⟨⟨s, hsS⟩, hsU⟩
  · intro hsurj; rw [dense_iff_inter_open]; intro U hU ⟨q, hqU⟩
    obtain ⟨_, ⟨α, x, rfl⟩, hqB, hBU⟩ :=
      D.isTopologicalBasis_slimBasis.mem_nhds_iff.mp (hU.mem_nhds hqU)
    obtain ⟨s, hs⟩ := hsurj α q
    have hsB : s.1 ∈ D.proj α ⁻¹' {x} := by change D.proj α s.1 = x; rw [hs]; exact hqB
    exact ⟨s.1, hBU hsB, s.2⟩

/-- When all projections `D.proj α : D.Limit → D.obj α` are surjective, a subquandle `S ≤ D.Limit`
is dense if and only if every restricted projection `S → D.obj α` is surjective. -/
theorem dense_subquandle_iff_surjective_proj_of_surjective (D : QuandleInverseSystem.{u, v} Λ)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) (S : Subquandle D.Limit) :
    Dense (S : Set D.Limit) ↔ ∀ α : Λ, Function.Surjective (fun x : S ↦ D.proj α x.1) := by
  rw [D.dense_subquandle_iff_forall_proj_eq S]
  exact ⟨fun h α y ↦ let ⟨q, hq⟩ := hproj α y; let ⟨s, hs⟩ := h α q; ⟨s, hs.trans hq⟩,
    fun h α q ↦ h α (D.proj α q)⟩

/-- For a surjective inverse system of finite quandles over a nonempty directed poset, a subquandle
`S ≤ D.Limit` is dense if and only if every restricted projection `S → D.obj α` is surjective. -/
theorem dense_subquandle_iff_surjective_proj (D : QuandleInverseSystem.{u, v} Λ)
    [∀ α, Finite (D.obj α)] (hsurj : D.IsSurjective) (S : Subquandle D.Limit) :
    Dense (S : Set D.Limit) ↔ ∀ α : Λ, Function.Surjective (fun x : S ↦ D.proj α x.1) :=
  D.dense_subquandle_iff_surjective_proj_of_surjective (D.surjective_proj hsurj) S

end QuandleInverseSystem
end DenseSubquandles

/-! ### 5. Profinite Subquandles and Subgroups iff Closed; Topological Closure -/

section SubquandlesAndClosure

/-- A subquandle `S` of a profinite quandle `Q` is profinite (under the subspace topology) if and
only if `S` is closed in `Q`. -/
theorem isProfiniteQuandle_subquandle_iff_isClosed {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [hQ : IsProfiniteQuandle Q] (S : Subquandle Q) :
    IsProfiniteQuandle S ↔ IsClosed (S : Set Q) := by
  constructor
  · intro _
    have _ : CompactSpace S := IsProfiniteQuandle.compactSpace
    have _ : T2Space Q := IsProfiniteQuandle.t2Space
    exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  · intro hClosed
    have _ : CompactSpace Q := IsProfiniteQuandle.compactSpace
    have _ : CompactSpace S := isCompact_iff_compactSpace.mp hClosed.isCompact
    obtain ⟨Λ, _, _, _, D, _, ⟨e⟩⟩ := hQ.exists_limit_equiv
    let f : ∀ α : Λ, S →◃ D.obj α := fun α ↦ (D.proj α).comp (e.toShelfHom.comp S.subtype)
    let D' : QuandleInverseSystem.{u, u} Λ :=
      { obj := fun α ↦ (f α).rackRange
        map := fun {α β} h ↦
          { toFun := fun y ↦ ⟨D.map h y.1, by
              obtain ⟨s, hs⟩ := (f β).mem_rackRange.mp y.2
              exact (f α).mem_rackRange.mpr ⟨s, by
                dsimp only [f, ShelfHom.comp_apply, Subrack.subtype_apply] at hs ⊢
                rw [← hs, D.map_proj h]⟩⟩
            map_act' := by intro x y; ext; exact (D.map h).map_act }
        map_refl := fun α ↦ by ext y; exact D.map_refl_apply α y.1
        map_trans := fun {_ _ _} h₁ h₂ ↦ by ext y; exact D.map_trans_apply h₁ h₂ y.1 }
    have _ : ∀ α : Λ, Finite (D'.obj α) := fun α ↦ inferInstanceAs (Finite (f α).rackRange)
    let cTo : ∀ α : Λ, S →◃ D'.obj α := fun α ↦ (f α).rackRangeRestrict
    have hcTo : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (D'.map h).comp (cTo β) = cTo α := by
      intro α β h; ext s; exact D.map_proj h (e s.1)
    let Ψ : S →◃ D'.Limit := D'.lift cTo hcTo
    have hΨ_cont : Continuous Ψ := by
      refine (D'.continuous_lift_iff cTo hcTo).mpr fun α ↦ ?_
      let _ : TopologicalSpace (D.obj α) := ⊥; let _ : TopologicalSpace (D'.obj α) := ⊥
      have _ : DiscreteTopology (D.obj α) := ⟨rfl⟩
      have hf_cont : Continuous (f α) :=
        (D.continuous_proj α).comp (e.continuous.comp continuous_subtype_val)
      refine continuous_def.mpr fun U _ ↦ ?_
      have heq : cTo α ⁻¹' U = f α ⁻¹' (Subtype.val '' U) := by
        ext s; simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun hs ↦ ⟨cTo α s, hs, rfl⟩,
          fun ⟨y, hyU, hy⟩ ↦ by have hsy : cTo α s = y := Subtype.ext hy.symm; rwa [hsy]⟩
      rw [heq]; exact (isOpen_discrete _).preimage hf_cont
    have hΨ_inj : Function.Injective Ψ := fun s₁ s₂ hΨeq ↦
      Subtype.ext <| e.injective <| D.eq_of_proj_eq fun α ↦
        congrArg Subtype.val (congrArg (fun w : D'.Limit ↦ w α) hΨeq)
    have hproj' : ∀ α : Λ, Function.Surjective (D'.proj α) := fun α y ↦
      let ⟨s, hs⟩ := (f α).surjective_rackRangeRestrict y; ⟨Ψ s, hs⟩
    have hDense : Dense (Ψ.rackRange : Set D'.Limit) :=
      (D'.dense_subquandle_iff_surjective_proj_of_surjective hproj' Ψ.rackRange).mpr fun α y ↦
        let ⟨s, hs⟩ := (f α).surjective_rackRangeRestrict y; ⟨Ψ.rackRangeRestrict s, hs⟩
    have hRangeClosed : IsClosed (Ψ.rackRange : Set D'.Limit) := by
      rw [Ψ.coe_rackRange]; exact (isCompact_range hΨ_cont).isClosed
    have hΨ_surj : Function.Surjective Ψ := fun q ↦ by
      have hmem : q ∈ (Ψ.rackRange : Set D'.Limit) := by
        rw [← hRangeClosed.closure_eq, hDense.closure_eq]; trivial
      exact Ψ.mem_rackRange.mp hmem
    exact ⟨Λ, inferInstance, inferInstance, inferInstance, D', inferInstance,
      ⟨TopQuandleEquiv.ofBijectiveContinuous Ψ ⟨hΨ_inj, hΨ_surj⟩ hΨ_cont⟩⟩

/-- No infinite quandle equipped with the discrete topology is profinite. -/
theorem not_isProfiniteQuandle_of_infinite_discrete {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [Infinite Q] [DiscreteTopology Q] : ¬ IsProfiniteQuandle Q := by
  intro _
  have _ : CompactSpace Q := IsProfiniteQuandle.compactSpace
  have _ : Finite Q := Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  exact not_finite Q

/-- Any proper dense subquandle of a profinite quandle is not profinite. -/
theorem not_isProfiniteQuandle_of_dense_ne_top {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] {S : Subquandle Q} (hDense : Dense (S : Set Q)) (hne : S ≠ ⊤) :
    ¬ IsProfiniteQuandle S := by
  rw [isProfiniteQuandle_subquandle_iff_isClosed]
  intro hClosed; apply hne; ext x; simp only [Subrack.mem_top, iff_true]
  change x ∈ (S : Set Q); rw [← hClosed.closure_eq, hDense.closure_eq]; trivial

/-- For every quandle `Q`, the image `(toQuandleProfiniteCompletion Q).rackRange` is dense in the
profinite completion `QuandleProfiniteCompletion Q`. -/
theorem dense_rackRange_toQuandleProfiniteCompletion (Q : Type u) [Quandle Q] :
    Dense ((toQuandleProfiniteCompletion Q).rackRange : Set (QuandleProfiniteCompletion Q)) := by
  have hproj : ∀ c : FiniteCongruence Q, Function.Surjective ((finiteQuotientSystem Q).proj c) :=
    fun c ↦ Quotient.ind fun q ↦ ⟨toQuandleProfiniteCompletion Q q, rfl⟩
  refine ((finiteQuotientSystem Q).dense_subquandle_iff_surjective_proj_of_surjective hproj _).mpr
    fun c ↦ Quotient.ind fun q ↦ ⟨(toQuandleProfiniteCompletion Q).rackRangeRestrict q, rfl⟩

/-- The canonical image of `Q` inside `QuandleProfiniteCompletion Q` is a profinite subquandle if
and only if `toQuandleProfiniteCompletion Q` is surjective (`rackRange = ⊤`). -/
theorem isProfiniteQuandle_rackRange_toQuandleProfiniteCompletion_iff (Q : Type u) [Quandle Q] :
    IsProfiniteQuandle (toQuandleProfiniteCompletion Q).rackRange ↔
      (toQuandleProfiniteCompletion Q).rackRange = ⊤ :=
  ⟨fun hProf ↦ by
      by_contra hne
      exact not_isProfiniteQuandle_of_dense_ne_top
        (dense_rackRange_toQuandleProfiniteCompletion Q) hne hProf,
    fun htop ↦ by
      rw [isProfiniteQuandle_subquandle_iff_isClosed, htop, Subrack.coe_top]
      exact isClosed_univ⟩

/-- A subgroup `S` of a profinite group `G` is profinite (under the subspace topology) if and only
if `S` is closed in `G`. -/
theorem isProfiniteGroup_subgroup_iff_isClosed {G : Type u} [Group G] [TopologicalSpace G]
    [IsProfiniteGroup G] (S : Subgroup G) :
    IsProfiniteGroup S ↔ IsClosed (S : Set G) := by
  have _ : CompactSpace G := IsProfiniteGroup.compactSpace
  have _ : T2Space G := IsProfiniteGroup.t2Space
  have _ : TotallyDisconnectedSpace G := IsProfiniteGroup.totallyDisconnectedSpace
  rw [isProfiniteGroup_iff]
  exact ⟨fun ⟨_, hComp, _⟩ ↦ (isCompact_iff_compactSpace.mpr hComp).isClosed,
    fun hClosed ↦ ⟨inferInstance, isCompact_iff_compactSpace.mp hClosed.isCompact,
      Subtype.totallyDisconnectedSpace⟩⟩

/-- An additive subgroup `S` of a profinite additive group `A` is profinite (under the subspace
topology) if and only if `S` is closed in `A`. -/
theorem isProfiniteAddGroup_addSubgroup_iff_isClosed {A : Type u} [AddGroup A]
    [TopologicalSpace A] [IsProfiniteAddGroup A] (S : AddSubgroup A) :
    IsProfiniteAddGroup S ↔ IsClosed (S : Set A) := by
  have _ : CompactSpace A := IsProfiniteAddGroup.compactSpace
  have _ : T2Space A := IsProfiniteAddGroup.t2Space
  have _ : TotallyDisconnectedSpace A := IsProfiniteAddGroup.totallyDisconnectedSpace
  rw [isProfiniteAddGroup_iff]
  exact ⟨fun ⟨_, hComp, _⟩ ↦ (isCompact_iff_compactSpace.mpr hComp).isClosed,
    fun hClosed ↦ ⟨inferInstance, isCompact_iff_compactSpace.mp hClosed.isCompact,
      Subtype.totallyDisconnectedSpace⟩⟩

/-- Topological closure of a subquandle `S` of a topological quandle `Q`, forming a closed
subquandle of `Q`. -/
def subquandleTopologicalClosure {Q : Type*} [Quandle Q] [TopologicalSpace Q]
    [IsTopologicalQuandle Q] (S : Subquandle Q) : Subquandle Q where
  carrier := closure (S : Set Q)
  act_mem' {x y} hx hy := by
    have hsub : (S : Set Q) ×ˢ (S : Set Q) ⊆
        (fun p : Q × Q ↦ p.1 ◃ p.2) ⁻¹' closure (S : Set Q) :=
      fun ⟨_, _⟩ ⟨hu, hv⟩ ↦ subset_closure (S.act_mem hu hv)
    have hmem : (x, y) ∈ closure ((S : Set Q) ×ˢ (S : Set Q)) := by
      rw [closure_prod_eq]; exact ⟨hx, hy⟩
    exact closure_minimal hsub (isClosed_closure.preimage IsTopologicalQuandle.continuous_act) hmem
  invAct_mem' {x y} hx hy := by
    have hsub : (S : Set Q) ×ˢ (S : Set Q) ⊆
        (fun p : Q × Q ↦ p.1 ◃⁻¹ p.2) ⁻¹' closure (S : Set Q) :=
      fun ⟨_, _⟩ ⟨hu, hv⟩ ↦ subset_closure (S.invAct_mem hu hv)
    have hmem : (x, y) ∈ closure ((S : Set Q) ×ˢ (S : Set Q)) := by
      rw [closure_prod_eq]; exact ⟨hx, hy⟩
    exact closure_minimal hsub
      (isClosed_closure.preimage IsTopologicalQuandle.continuous_invAct) hmem

/-- Underlying set of `subquandleTopologicalClosure S` is `closure (S : Set Q)`. -/
@[simp] theorem coe_subquandleTopologicalClosure {Q : Type*} [Quandle Q] [TopologicalSpace Q]
    [IsTopologicalQuandle Q] (S : Subquandle Q) :
    (subquandleTopologicalClosure S : Set Q) = closure (S : Set Q) := rfl
/-- Membership in `subquandleTopologicalClosure S` equals membership in `closure (S : Set Q)`. -/
@[simp, grind =] theorem mem_subquandleTopologicalClosure {Q : Type*} [Quandle Q]
    [TopologicalSpace Q] [IsTopologicalQuandle Q] {S : Subquandle Q} {x : Q} :
    x ∈ subquandleTopologicalClosure S ↔ x ∈ closure (S : Set Q) := Iff.rfl
/-- Every subquandle is contained in its topological closure. -/
theorem le_subquandleTopologicalClosure {Q : Type*} [Quandle Q] [TopologicalSpace Q]
    [IsTopologicalQuandle Q] (S : Subquandle Q) :
    S ≤ subquandleTopologicalClosure S := subset_closure
/-- The underlying set of `subquandleTopologicalClosure S` is closed in `Q`. -/
theorem isClosed_subquandleTopologicalClosure {Q : Type*} [Quandle Q] [TopologicalSpace Q]
    [IsTopologicalQuandle Q] (S : Subquandle Q) :
    IsClosed (subquandleTopologicalClosure S : Set Q) := isClosed_closure
/-- Minimality of `subquandleTopologicalClosure S` among closed subquandles containing `S`. -/
theorem subquandleTopologicalClosure_minimal {Q : Type*} [Quandle Q] [TopologicalSpace Q]
    [IsTopologicalQuandle Q] {S T : Subquandle Q} (hST : S ≤ T) (hT : IsClosed (T : Set Q)) :
    subquandleTopologicalClosure S ≤ T := closure_minimal hST hT
/-- A closed subquandle equals its own topological closure. -/
theorem subquandleTopologicalClosure_eq_of_isClosed {Q : Type*} [Quandle Q] [TopologicalSpace Q]
    [IsTopologicalQuandle Q] {S : Subquandle Q} (hS : IsClosed (S : Set Q)) :
    subquandleTopologicalClosure S = S := SetLike.coe_injective hS.closure_eq

/-- In a profinite quandle `Q`, the topological closure of any subquandle `S` is profinite. -/
instance instIsProfiniteQuandleTopologicalClosure {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] (S : Subquandle Q) :
    IsProfiniteQuandle (subquandleTopologicalClosure S) :=
  (isProfiniteQuandle_subquandle_iff_isClosed _).mpr (isClosed_subquandleTopologicalClosure S)

end SubquandlesAndClosure

/-! ### 6. Cantor Quandle and Non-Complementation of Closed Subquandles -/

section CantorQuandleAndComplementation

/-- Induced topology on `Shelf.Trivial X` transported from `X`. -/
scoped instance instTopologicalSpaceTrivial {X : Type*} [TopologicalSpace X] :
    TopologicalSpace (Shelf.Trivial X) :=
  TopologicalSpace.induced Shelf.Trivial.val ‹TopologicalSpace X›

/-- Canonical homeomorphism `Shelf.Trivial X ≃ₜ X`. -/
def trivialHomeomorph (X : Type*) [TopologicalSpace X] : Shelf.Trivial X ≃ₜ X where
  toEquiv := Shelf.Trivial.equiv X
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Evaluation of `trivialHomeomorph X`. -/
@[simp, grind =] theorem trivialHomeomorph_apply {X : Type*} [TopologicalSpace X]
    (x : Shelf.Trivial X) : trivialHomeomorph X x = x.val := rfl
/-- Evaluation of `(trivialHomeomorph X).symm`. -/
@[simp, grind =] theorem trivialHomeomorph_symm_apply {X : Type*} [TopologicalSpace X] (x : X) :
    (trivialHomeomorph X).symm x = Shelf.Trivial.ofVal x := rfl

/-- `Shelf.Trivial X` inherits discrete topology whenever `X` is discrete. -/
scoped instance instDiscreteTopologyTrivial {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] : DiscreteTopology (Shelf.Trivial X) :=
  discreteTopology_iff_forall_isOpen.mpr fun U ↦
    isOpen_induced_iff.mpr ⟨Shelf.Trivial.val '' U, isOpen_discrete _, by
      ext x; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨x₁, hx₁, heq⟩ ↦ Shelf.Trivial.ext heq ▸ hx₁, fun hx ↦ ⟨x, hx, rfl⟩⟩⟩

/-- `Shelf.Trivial X` is a topological quandle for every topological space `X`. -/
instance instIsTopologicalQuandleTrivial {X : Type*} [TopologicalSpace X] :
    IsTopologicalQuandle (Shelf.Trivial X) := ⟨continuous_snd, continuous_snd⟩

/-- Every finite discrete trivial quandle `Shelf.Trivial X` is a profinite quandle. -/
instance instIsProfiniteQuandleTrivialFinite {X : Type u} [TopologicalSpace X] [Finite X]
    [DiscreteTopology X] : IsProfiniteQuandle (Shelf.Trivial X) :=
  IsProfiniteQuandle.of_finite_discrete

/-- Singleton subquandle `{x}` of any quandle `Q`. -/
def singletonSubquandle {Q : Type*} [Quandle Q] (x : Q) : Subquandle Q where
  carrier := {x}
  act_mem' {u v} hu hv := by rw [Set.mem_singleton_iff] at hu hv ⊢; rw [hu, hv, Quandle.fix]
  invAct_mem' {u v} hu hv := by
    rw [Set.mem_singleton_iff] at hu hv ⊢
    rw [hu, hv, ← Rack.left_cancel x, Rack.act_invAct_eq, Quandle.fix]

/-- Underlying set of `singletonSubquandle x` is `{x}`. -/
@[simp] theorem coe_singletonSubquandle {Q : Type*} [Quandle Q] (x : Q) :
    (singletonSubquandle x : Set Q) = {x} := rfl
/-- Membership in `singletonSubquandle x`. -/
@[simp, grind =] theorem mem_singletonSubquandle {Q : Type*} [Quandle Q] {x y : Q} :
    y ∈ singletonSubquandle x ↔ y = x := Iff.rfl
/-- Every singleton subquandle of a `T1Space` quandle is closed. -/
theorem isClosed_singletonSubquandle {Q : Type*} [Quandle Q] [TopologicalSpace Q] [T1Space Q]
    (x : Q) : IsClosed (singletonSubquandle x : Set Q) := by
  rw [coe_singletonSubquandle]; exact isClosed_singleton

/-- Every singleton subquandle of a profinite quandle is profinite. -/
instance instIsProfiniteQuandleSingletonSubquandle {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] (x : Q) : IsProfiniteQuandle (singletonSubquandle x) := by
  have _ : T2Space Q := IsProfiniteQuandle.t2Space
  exact (isProfiniteQuandle_subquandle_iff_isClosed _).mpr (isClosed_singletonSubquandle x)

/-- In a trivial quandle (`Shelf.IsTrivial Q`), every subset `A : Set Q` forms a subquandle. -/
def trivialSubquandleOfSet {Q : Type*} [Quandle Q] (hQ : Shelf.IsTrivial Q) (A : Set Q) :
    Subquandle Q where
  carrier := A
  act_mem' {x y} _ hy := by rwa [hQ x y]
  invAct_mem' {x y} _ hy := by rwa [Rack.isTrivial_iff_invAct.mp hQ x y]

/-- Order isomorphism `Subquandle Q ≃o Set Q` between the subquandle lattice of a trivial quandle
and the Boolean algebra of all subsets of `Q`. -/
def trivialSubquandleOrderIsoSet {Q : Type*} [Quandle Q] (hQ : Shelf.IsTrivial Q) :
    Subquandle Q ≃o Set Q where
  toFun S := (S : Set Q)
  invFun A := trivialSubquandleOfSet hQ A
  left_inv S := by ext x; rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- In a trivial quandle, the join `S₁ ⊔ S₂` of two subquandles has underlying set `S₁ ∪ S₂`. -/
theorem coe_sup_of_isTrivial {Q : Type*} [Quandle Q] (hQ : Shelf.IsTrivial Q)
    (S₁ S₂ : Subquandle Q) :
    ((S₁ ⊔ S₂ : Subquandle Q) : Set Q) = (S₁ : Set Q) ∪ (S₂ : Set Q) :=
  (trivialSubquandleOrderIsoSet hQ).map_sup S₁ S₂

/-- The Cantor quandle `{0, 1}^ℕ`: countable product of the two-element trivial quandle
`Shelf.Trivial Bool` with the product Stone topology and trivial quandle operation. -/
abbrev CantorQuandle : Type := ℕ → Shelf.Trivial Bool

/-- `CantorQuandle` has trivial quandle action `x ◃ y = y`. -/
theorem isTrivial_cantorQuandle : Shelf.IsTrivial CantorQuandle := fun _ _ ↦ funext fun _ ↦ rfl
/-- `CantorQuandle` is a profinite quandle as an indexed product of finite discrete quandles. -/
theorem isProfiniteQuandle_cantorQuandle : IsProfiniteQuandle CantorQuandle := inferInstance

/-- `CantorQuandle` is infinite. -/
scoped instance instInfiniteCantorQuandle : Infinite CantorQuandle :=
  Infinite.of_injective
    (fun m : ℕ ↦ fun n : ℕ ↦ Shelf.Trivial.ofVal (decide (n = m)))
    (fun m₁ _ h ↦ by
      have hm := congrArg Shelf.Trivial.val (congrFun h m₁)
      simp only [decide_true, true_eq_decide_iff] at hm; exact hm)

/-- Subquandle of `CantorQuandle` consisting of sequences eventually equal to `false`, providing a
proper, dense, infinite, non-profinite subquandle of a profinite quandle. -/
def eventuallyFalseSubquandle : Subquandle CantorQuandle :=
  trivialSubquandleOfSet isTrivial_cantorQuandle
    { f : CantorQuandle | ∃ N : ℕ, ∀ n ≥ N, f n = Shelf.Trivial.ofVal false }

/-- `eventuallyFalseSubquandle` is infinite. -/
instance instInfiniteEventuallyFalseSubquandle : Infinite eventuallyFalseSubquandle :=
  Infinite.of_injective
    (fun m : ℕ ↦ ⟨fun n : ℕ ↦ Shelf.Trivial.ofVal (decide (n = m)), m + 1, fun n hn ↦ by
      have hne : n ≠ m := by omega
      simp [hne]⟩)
    (fun m₁ _ h ↦ by
      have hm := congrArg Shelf.Trivial.val (congrFun (congrArg Subtype.val h) m₁)
      simp only [decide_true, true_eq_decide_iff] at hm; exact hm)

/-- `eventuallyFalseSubquandle` is a proper subquandle of `CantorQuandle`. -/
theorem eventuallyFalseSubquandle_ne_top : eventuallyFalseSubquandle ≠ ⊤ := by
  intro htop
  have hmem : (fun _ : ℕ ↦ Shelf.Trivial.ofVal true) ∈ eventuallyFalseSubquandle := by
    rw [htop]; trivial
  obtain ⟨N, hN⟩ := hmem
  exact Bool.noConfusion (congrArg Shelf.Trivial.val (hN N le_rfl))

/-- `eventuallyFalseSubquandle` is dense in `CantorQuandle`. -/
theorem dense_eventuallyFalseSubquandle :
    Dense (eventuallyFalseSubquandle : Set CantorQuandle) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  rcases isOpen_pi_iff.mp hU x hxU with ⟨I, t, ht₁, ht₂⟩
  let N : ℕ := I.sup id + 1
  let y : CantorQuandle := fun n ↦ if n < N then x n else Shelf.Trivial.ofVal false
  have hyU : y ∈ U := ht₂ fun n hn ↦ by
    have hlt : n < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
    dsimp only [y]; split_ifs; exact (ht₁ n hn).2
  have hyS : y ∈ eventuallyFalseSubquandle := ⟨N, fun n hn ↦ by
    dsimp only [y]; split_ifs with hlt
    · omega
    · rfl⟩
  exact ⟨y, hyU, hyS⟩

/-- `eventuallyFalseSubquandle` is not a profinite quandle under the subspace topology. -/
theorem not_isProfiniteQuandle_eventuallyFalseSubquandle :
    ¬ IsProfiniteQuandle eventuallyFalseSubquandle :=
  not_isProfiniteQuandle_of_dense_ne_top
    dense_eventuallyFalseSubquandle eventuallyFalseSubquandle_ne_top

/-- Set-theoretic complement `{y : CantorQuandle | y ≠ x}` as a subquandle of `CantorQuandle`. -/
def complSingletonSubquandle (x : CantorQuandle) : Subquandle CantorQuandle :=
  trivialSubquandleOfSet isTrivial_cantorQuandle {x}ᶜ

/-- Every singleton subquandle `{x}` of `CantorQuandle` has a complement in the full subquandle
lattice `Subquandle CantorQuandle`, namely `complSingletonSubquandle x`. -/
theorem isCompl_singletonSubquandle_complSingletonSubquandle (x : CantorQuandle) :
    IsCompl (singletonSubquandle x) (complSingletonSubquandle x) := by
  refine IsCompl.of_eq ?_ ?_
  · ext y
    simp only [Subrack.mem_inf, mem_singletonSubquandle, Subrack.notMem_bot, iff_false, not_and]
    exact fun hyx hne ↦ hne hyx
  · apply SetLike.coe_injective
    rw [coe_sup_of_isTrivial isTrivial_cantorQuandle, coe_singletonSubquandle, Subrack.coe_top]
    exact Set.union_compl_self {x}

private theorem mem_closure_compl_singleton_cantorQuandle (x : CantorQuandle) :
    x ∈ closure ({x}ᶜ : Set CantorQuandle) := by
  rw [mem_closure_iff]
  intro U hU hxU
  rcases isOpen_pi_iff.mp hU x hxU with ⟨I, t, ht₁, ht₂⟩
  let m : ℕ := I.sup id + 1
  let y : CantorQuandle := Function.update x m (Shelf.Trivial.ofVal (!(x m).val))
  have hyU : y ∈ U := ht₂ fun n hn ↦ by
    have hle : n ≤ I.sup id := Finset.le_sup (f := id) hn
    have hne : n ≠ m := by omega
    dsimp only [y]; rw [Function.update_of_ne hne]; exact (ht₁ n hn).2
  have hyne : y ≠ x := fun hyx ↦ by
    have hm := congrArg (fun z : CantorQuandle ↦ (z m).val) hyx
    dsimp only [y] at hm; rw [Function.update_self] at hm
    exact Bool.not_ne_self (x m).val hm
  exact ⟨y, hyU, hyne⟩

/-- No singleton subquandle `{x}` of `CantorQuandle` admits a closed complement in
`Subquandle CantorQuandle`. -/
theorem not_exists_isClosed_complement_singletonSubquandle (x : CantorQuandle) :
    ¬ ∃ K : Subquandle CantorQuandle,
      IsClosed (K : Set CantorQuandle) ∧ Disjoint (singletonSubquandle x) K ∧
        singletonSubquandle x ⊔ K = ⊤ := by
  rintro ⟨K, hKclosed, hDisj, hSup⟩
  have hsub : ({x}ᶜ : Set CantorQuandle) ⊆ (K : Set CantorQuandle) := fun y hy ↦ by
    have htop : y ∈ (singletonSubquandle x ⊔ K : Subquandle CantorQuandle) := by
      rw [hSup]; trivial
    have hunion : y ∈ ({x} : Set CantorQuandle) ∪ (K : Set CantorQuandle) := by
      rwa [← coe_singletonSubquandle x, ← coe_sup_of_isTrivial isTrivial_cantorQuandle]
    exact hunion.resolve_left hy
  have hxK : x ∈ (K : Set CantorQuandle) := by
    rw [← hKclosed.closure_eq]
    exact closure_mono hsub (mem_closure_compl_singleton_cantorQuandle x)
  have hxBot : x ∈ (singletonSubquandle x ⊓ K : Subquandle CantorQuandle) := ⟨rfl, hxK⟩
  rw [hDisj.eq_bot] at hxBot; exact hxBot

/-- No singleton subquandle `{x}` of `CantorQuandle` admits a profinite complement in
`Subquandle CantorQuandle`. -/
theorem not_exists_isProfiniteQuandle_isCompl_singletonSubquandle (x : CantorQuandle) :
    ¬ ∃ K : Subquandle CantorQuandle,
      IsProfiniteQuandle K ∧ IsCompl (singletonSubquandle x) K := by
  rintro ⟨K, hKprof, hCompl⟩
  exact not_exists_isClosed_complement_singletonSubquandle x
    ⟨K, (isProfiniteQuandle_subquandle_iff_isClosed K).mp hKprof,
      hCompl.disjoint, hCompl.codisjoint.eq_top⟩

/-- Bundled closed subquandle of a topological quandle `Q`. -/
structure ClosedSubquandle (Q : Type*) [Quandle Q] [TopologicalSpace Q]
    [IsTopologicalQuandle Q] extends Subquandle Q where
  /-- Closedness of the underlying carrier in `Q`. -/
  isClosed' : IsClosed carrier

namespace ClosedSubquandle
variable {Q : Type*} [Quandle Q] [TopologicalSpace Q] [IsTopologicalQuandle Q]

/-- `SetLike` coercion identifying `ClosedSubquandle Q` with its underlying closed subset of `Q`. -/
instance instSetLike : SetLike (ClosedSubquandle Q) Q where
  coe S := (S.toSubrack : Set Q)
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr; exact SetLike.coe_injective h
/-- Partial order on `ClosedSubquandle Q` by set inclusion. -/
instance instPartialOrder : PartialOrder (ClosedSubquandle Q) := .ofSetLike (ClosedSubquandle Q)
/-- Two closed subquandles are equal iff they contain the same elements. -/
@[ext] theorem ext {S₁ S₂ : ClosedSubquandle Q} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h
/-- The underlying set of a `ClosedSubquandle Q` is closed in `Q`. -/
theorem isClosed (S : ClosedSubquandle Q) : IsClosed (S : Set Q) := S.isClosed'
/-- Top closed subquandle `⊤ = Set.univ`. -/
instance instTop : Top (ClosedSubquandle Q) where top := ⟨⊤, isClosed_univ⟩
/-- Bottom closed subquandle `⊥ = ∅`. -/
instance instBot : Bot (ClosedSubquandle Q) where bot := ⟨⊥, isClosed_empty⟩
/-- `ClosedSubquandle Q` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (ClosedSubquandle Q) := ⟨⊥⟩
/-- Binary intersection of closed subquandles. -/
instance instMin : Min (ClosedSubquandle Q) where
  min S₁ S₂ := ⟨S₁.toSubrack ⊓ S₂.toSubrack, S₁.isClosed.inter S₂.isClosed⟩
/-- Binary join in `ClosedSubquandle Q`: topological closure of the algebraic subquandle join. -/
instance instMax : Max (ClosedSubquandle Q) where
  max S₁ S₂ := ⟨subquandleTopologicalClosure (S₁.toSubrack ⊔ S₂.toSubrack),
    isClosed_subquandleTopologicalClosure _⟩
/-- Arbitrary intersection of closed subquandles. -/
instance instInfSet : InfSet (ClosedSubquandle Q) where
  sInf 𝒜 := ⟨sInf (ClosedSubquandle.toSubrack '' 𝒜), by
    change IsClosed ((sInf (ClosedSubquandle.toSubrack '' 𝒜) : Subquandle Q) : Set Q)
    rw [Subrack.coe_sInf, Set.biInter_image]
    exact isClosed_biInter fun S _ ↦ S.isClosed⟩
/-- Arbitrary join of closed subquandles: topological closure of the algebraic `sSup`. -/
instance instSupSet : SupSet (ClosedSubquandle Q) where
  sSup 𝒜 := ⟨subquandleTopologicalClosure (sSup (ClosedSubquandle.toSubrack '' 𝒜)),
    isClosed_subquandleTopologicalClosure _⟩

/-- Underlying set of `⊤ : ClosedSubquandle Q` is `Set.univ`. -/
@[simp] theorem coe_top : ((⊤ : ClosedSubquandle Q) : Set Q) = Set.univ := rfl
/-- Underlying set of `⊥ : ClosedSubquandle Q` is `∅`. -/
@[simp] theorem coe_bot : ((⊥ : ClosedSubquandle Q) : Set Q) = ∅ := rfl
/-- Underlying set of `S₁ ⊓ S₂` in `ClosedSubquandle Q`. -/
@[simp] theorem coe_inf (S₁ S₂ : ClosedSubquandle Q) :
    ((S₁ ⊓ S₂ : ClosedSubquandle Q) : Set Q) = (S₁ : Set Q) ∩ (S₂ : Set Q) := rfl
/-- Underlying set of `S₁ ⊔ S₂` in `ClosedSubquandle Q`. -/
@[simp] theorem coe_sup (S₁ S₂ : ClosedSubquandle Q) :
    ((S₁ ⊔ S₂ : ClosedSubquandle Q) : Set Q) =
      closure ((S₁.toSubrack ⊔ S₂.toSubrack : Subquandle Q) : Set Q) := rfl

/-- Complete lattice structure on `ClosedSubquandle Q`. -/
instance instCompleteLattice : CompleteLattice (ClosedSubquandle Q) where
  __ := instPartialOrder
  top := ⊤
  le_top _ _ _ := trivial
  bot := ⊥
  bot_le _ _ hx := False.elim hx
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  sup := (· ⊔ ·)
  le_sup_left S₁ S₂ := le_trans (α := Subquandle Q)
    (le_sup_left : S₁.toSubrack ≤ S₁.toSubrack ⊔ S₂.toSubrack)
    (le_subquandleTopologicalClosure _)
  le_sup_right S₁ S₂ := le_trans (α := Subquandle Q)
    (le_sup_right : S₂.toSubrack ≤ S₁.toSubrack ⊔ S₂.toSubrack)
    (le_subquandleTopologicalClosure _)
  sup_le _ _ T h₁ h₂ := subquandleTopologicalClosure_minimal (sup_le h₁ h₂) T.isClosed
  sInf := InfSet.sInf
  isGLB_sInf 𝒜 :=
    ⟨fun S hS ↦ sInf_le (α := Subquandle Q) (Set.mem_image_of_mem ClosedSubquandle.toSubrack hS),
      fun T hT ↦ le_sInf (α := Subquandle Q) (by rintro _ ⟨S, hS, rfl⟩; exact hT hS)⟩
  sSup := SupSet.sSup
  isLUB_sSup 𝒜 :=
    ⟨fun S hS ↦ le_trans (α := Subquandle Q)
        (le_sSup (α := Subquandle Q) (Set.mem_image_of_mem ClosedSubquandle.toSubrack hS))
        (le_subquandleTopologicalClosure _),
      fun T hT ↦ subquandleTopologicalClosure_minimal
        (sSup_le (α := Subquandle Q) (by rintro _ ⟨S, hS, rfl⟩; exact hT hS)) T.isClosed⟩

end ClosedSubquandle

/-- Singleton `{x}` bundled as an element of `ClosedSubquandle Q` for any `T1Space` topological
quandle `Q`. -/
def closedSingletonSubquandle {Q : Type*} [Quandle Q] [TopologicalSpace Q]
    [IsTopologicalQuandle Q] [T1Space Q] (x : Q) : ClosedSubquandle Q :=
  ⟨singletonSubquandle x, isClosed_singletonSubquandle x⟩

/-- No singleton closed subquandle `{x}` has a complement in `ClosedSubquandle CantorQuandle`. -/
theorem not_exists_isCompl_closedSingletonSubquandle (x : CantorQuandle) :
    ¬ ∃ K : ClosedSubquandle CantorQuandle, IsCompl (closedSingletonSubquandle x) K := by
  rintro ⟨K, hCompl⟩
  refine not_exists_isClosed_complement_singletonSubquandle x ⟨K.toSubrack, K.isClosed, ?_, ?_⟩
  · rw [disjoint_iff]
    apply SetLike.coe_injective
    exact congrArg (fun S : ClosedSubquandle CantorQuandle ↦ (S : Set CantorQuandle))
      hCompl.inf_eq_bot
  · apply SetLike.coe_injective
    have hSupEq := congrArg (fun S : ClosedSubquandle CantorQuandle ↦ (S : Set CantorQuandle))
      hCompl.sup_eq_top
    rw [ClosedSubquandle.coe_sup, ClosedSubquandle.coe_top,
      coe_sup_of_isTrivial isTrivial_cantorQuandle] at hSupEq
    have hcl : IsClosed (((closedSingletonSubquandle x).toSubrack : Set CantorQuandle) ∪
        (K.toSubrack : Set CantorQuandle)) := (isClosed_singletonSubquandle x).union K.isClosed
    rw [hcl.closure_eq] at hSupEq
    have hUnion : (singletonSubquandle x : Set CantorQuandle) ∪ (K.toSubrack : Set CantorQuandle) =
      Set.univ := hSupEq
    rw [coe_sup_of_isTrivial isTrivial_cantorQuandle, hUnion, Subrack.coe_top]

/-- The lattice `ClosedSubquandle CantorQuandle` of closed subquandles of the Cantor quandle is not
complemented. -/
theorem not_complementedLattice_closedSubquandle_cantorQuandle :
    ¬ ComplementedLattice (ClosedSubquandle CantorQuandle) := by
  intro _
  exact not_exists_isCompl_closedSingletonSubquandle (fun _ ↦ Shelf.Trivial.ofVal false)
    (ComplementedLattice.exists_isCompl _)

end CantorQuandleAndComplementation

end Papers.arxiv_2406_15387
