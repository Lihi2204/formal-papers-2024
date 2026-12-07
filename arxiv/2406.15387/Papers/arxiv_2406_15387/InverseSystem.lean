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

public import PaperLib.Algebra.Quandle.Basic
public import PaperLib.Algebra.Quandle.Quotient
public import PaperLib.Algebra.Quandle.Subrack
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits
public import Mathlib.Topology.Bases

/-!
# Inverse Systems, Stone Topology, and Profinite Quandle Foundations

This module formalizes the foundational inverse-limit and topological theory of profinite quandles
and profinite groups from `arXiv:2406.15387v2` under standard Lean axioms:

- Directed posets `IsDirectedPoset`, inverse systems of quandles `QuandleInverseSystem`, inverse
  limits `QuandleInverseSystem.Limit`, projections `proj`, and universal cone lifts `lift`.
- Topological quandles `IsTopologicalQuandle`, continuous homomorphisms `ContinuousQuandleHom`, and
  topological quandle equivalences `TopQuandleEquiv` (`TopQuandleEquiv.ofBijectiveContinuous`).
- The Stone subspace topology on `QuandleInverseSystem.Limit` inside the product of discrete
  factors, closedness, compactness, and the slim topological basis `QuandleInverseSystem.slimBasis`.
- Profinite quandles `IsProfiniteQuandle`, finite discrete quandles, residually finite quandles
  `IsResiduallyFiniteQuandle`, and the profinite completion `QuandleProfiniteCompletion`.
- Surjective transition systems `imageSystem` and Kurosh--Bourbaki projection surjectivity
  `surjective_proj`.
- Group/additive-group inverse systems `GroupInverseSystem`, `AddGroupInverseSystem`, profinite
  groups `IsProfiniteGroup`, `IsProfiniteAddGroup`, and `isProfiniteGroup_iff`,
  `isProfiniteAddGroup_iff`.

## Main declarations

- `IsDirectedPoset`, `QuandleInverseSystem`, `QuandleInverseSystem.Limit`,
  `QuandleInverseSystem.proj`, `QuandleInverseSystem.lift`: inverse systems and limits of quandles.
- `IsTopologicalQuandle`, `ContinuousQuandleHom`, `TopQuandleEquiv`,
  `TopQuandleEquiv.ofBijectiveContinuous`: topological quandles and continuous equivalences.
- `QuandleInverseSystem.isClosed_limit_range`, `QuandleInverseSystem.slimBasis`,
  `QuandleInverseSystem.isTopologicalBasis_slimBasis`: Stone topology and slim basis on limits.
- `IsProfiniteQuandle`, `IsProfiniteQuandle.of_finite_discrete`, `IsResiduallyFiniteQuandle`,
  `QuandleProfiniteCompletion`, `injective_toQuandleProfiniteCompletion_iff`.
- `QuandleInverseSystem.imageSystem`, `IsProfiniteQuandle.exists_surjective_limit_equiv`,
  `QuandleInverseSystem.surjective_proj`: surjective systems and projection surjectivity.
- `GroupInverseSystem`, `IsProfiniteGroup`, `isProfiniteGroup_iff`, `AddGroupInverseSystem`,
  `IsProfiniteAddGroup`, `isProfiniteAddGroup_iff`: group/additive-group inverse systems.

## Source correspondence

- Section 3.1 (lines 688--798): Definitions 3.1--3.3 (`IsDirectedPoset`, `QuandleInverseSystem`,
  `QuandleInverseSystem.Limit`), Proposition 3.4 (`QuandleInverseSystem.instQuandleLimit`),
  Definition 3.5 (`IsProfiniteQuandle`), Example 3.6 (`IsProfiniteQuandle.of_finite_discrete`),
  Example 3.7 (`QuandleProfiniteCompletion`, `injective_toQuandleProfiniteCompletion_iff`),
  Remark 3.8 (`QuandleInverseSystem.imageSystem`, `QuandleInverseSystem.surjective_proj`),
  Definition 3.9 (`GroupInverseSystem`, `IsProfiniteGroup`, `isProfiniteGroup_iff`).
- Section 3.2 (lines 829--889): Definition 3.16 (`IsTopologicalQuandle`), Stone topology on limits
  (`QuandleInverseSystem.isClosed_limit_range`), Proposition 3.18
  (`QuandleInverseSystem.isTopologicalBasis_slimBasis`).
-/

@[expose] public section
open scoped Quandles Topology
namespace Papers.arxiv_2406_15387
universe u v w
/-! ### Section 3.1: Directed Posets, Inverse Systems, and Inverse Limits of Quandles -/

/-- A directed poset is a nonempty partially ordered type where every pair has an upper bound. -/
abbrev IsDirectedPoset (Λ : Type*) [PartialOrder Λ] : Prop := Nonempty Λ ∧ IsDirected Λ (· ≤ ·)

/-- Explicit unfolding of `IsDirectedPoset`. -/
theorem isDirectedPoset_def (Λ : Type*) [PartialOrder Λ] :
    IsDirectedPoset Λ ↔ Nonempty Λ ∧ IsDirected Λ (· ≤ ·) := Iff.rfl

/-- An inverse system of quandles over `Λ`, with components `obj α` and maps `obj β →◃ obj α`. -/
structure QuandleInverseSystem (Λ : Type u) [PartialOrder Λ] : Type (max u (v + 1)) where
  /-- Component quandle at index `α : Λ`. -/
  obj : Λ → Type v
  /-- Quandle structure on each component `obj α`. -/
  [instQuandle : ∀ α, Quandle (obj α)]
  /-- Transition quandle homomorphism `obj β →◃ obj α` for `α ≤ β`. -/
  map : ∀ ⦃α β : Λ⦄, α ≤ β → (obj β →◃ obj α)
  /-- Transition map along `le_refl α` is the identity quandle homomorphism. -/
  map_refl : ∀ α : Λ, map (le_refl α) = ShelfHom.id (obj α)
  /-- Contravariant functoriality `(map hαβ).comp (map hβδ) = map (hαβ.trans hβδ)`. -/
  map_trans : ∀ ⦃α β δ : Λ⦄ (hαβ : α ≤ β) (hβδ : β ≤ δ),
    (map hαβ).comp (map hβδ) = map (hαβ.trans hβδ)

attribute [scoped instance] QuandleInverseSystem.instQuandle

namespace QuandleInverseSystem
section Algebraic
variable {Λ : Type u} [PartialOrder Λ] (D : QuandleInverseSystem.{u, v} Λ)

/-- Pointwise evaluation of `D.map (le_refl α)` is the identity. -/
@[simp, grind =] theorem map_refl_apply (α : Λ) (x : D.obj α) : D.map (le_refl α) x = x := by
  rw [D.map_refl, ShelfHom.id_apply]
/-- Pointwise contravariant composition of transition maps in `D`. -/
@[simp, grind =] theorem map_trans_apply ⦃α β δ : Λ⦄ (hαβ : α ≤ β) (hβδ : β ≤ δ) (x : D.obj δ) :
    D.map hαβ (D.map hβδ x) = D.map (hαβ.trans hβδ) x := by
  rw [← D.map_trans hαβ hβδ, ShelfHom.comp_apply]

/-- The inverse limit of an inverse system of quandles `D`. -/
def Limit : Type (max u v) :=
  { q : ∀ α : Λ, D.obj α // ∀ ⦃α β : Λ⦄ (h : α ≤ β), q α = D.map h (q β) }

/-- Function coercion evaluating an element of `D.Limit` at an index `α : Λ`. -/
instance instCoeFunLimit : CoeFun D.Limit (fun _ ↦ ∀ α : Λ, D.obj α) := ⟨Subtype.val⟩
/-- Compatibility identity `q α = D.map h (q β)` for `q : D.Limit` and `h : α ≤ β`. -/
theorem prop (q : D.Limit) ⦃α β : Λ⦄ (h : α ≤ β) : q α = D.map h (q β) := q.2 h
/-- Transition map applied to a coordinate of `q : D.Limit` recovers the lower coordinate. -/
@[simp, grind =] theorem map_limit_apply {D : QuandleInverseSystem.{u, v} Λ} ⦃α β : Λ⦄
    (h : α ≤ β) (q : D.Limit) : D.map h (q β) = q α := (q.2 h).symm
/-- Two elements of `D.Limit` are equal iff they agree at every coordinate `α : Λ`. -/
@[ext] theorem Limit.ext {D : QuandleInverseSystem.{u, v} Λ} {q s : D.Limit}
    (h : ∀ α : Λ, q α = s α) : q = s := Subtype.ext (funext h)

/-- Coordinatewise shelf structure on `D.Limit`. -/
instance instShelfLimit : Shelf D.Limit where
  act q s := ⟨fun α ↦ q α ◃ s α, fun _ _ h ↦ by rw [(D.map h).map_act, ← q.2 h, ← s.2 h]⟩
  self_distrib := Limit.ext fun _ ↦ Shelf.self_distrib

/-- Coordinatewise rack structure on `D.Limit`. -/
instance instRackLimit : Rack D.Limit where
  invAct q s := ⟨fun α ↦ q α ◃⁻¹ s α, fun _ _ h ↦ by rw [(D.map h).map_invAct, ← q.2 h, ← s.2 h]⟩
  left_inv q s := Limit.ext fun α ↦ Rack.left_inv (q α) (s α)
  right_inv q s := Limit.ext fun α ↦ Rack.right_inv (q α) (s α)

/-- Coordinatewise quandle structure on `D.Limit`. -/
instance instQuandleLimit : Quandle D.Limit where
  fix := Limit.ext fun _ ↦ Quandle.fix

/-- Coordinate evaluation of the quandle action `q ◃ s` in `D.Limit`. -/
@[simp, grind =] theorem act_apply {D : QuandleInverseSystem.{u, v} Λ} (q s : D.Limit) (α : Λ) :
    (q ◃ s) α = q α ◃ s α := rfl
/-- Coordinate evaluation of the inverse quandle action `q ◃⁻¹ s` in `D.Limit`. -/
@[simp, grind =] theorem invAct_apply {D : QuandleInverseSystem.{u, v} Λ} (q s : D.Limit) (α : Λ) :
    (q ◃⁻¹ s) α = q α ◃⁻¹ s α := rfl

/-- Canonical projection quandle homomorphism `D.Limit →◃ D.obj α` onto the `α`-th factor. -/
def proj (α : Λ) : D.Limit →◃ D.obj α := ⟨fun q ↦ q α, rfl⟩
/-- Evaluation of `D.proj α` on `q : D.Limit` equals `q α`. -/
@[grind =] theorem proj_apply (α : Λ) (q : D.Limit) : D.proj α q = q α := rfl
/-- Compatibility of projections with transition maps as quandle homomorphisms. -/
@[simp, grind =] theorem map_comp_proj ⦃α β : Λ⦄ (h : α ≤ β) :
    (D.map h).comp (D.proj β) = D.proj α := by ext q; exact (q.2 h).symm
/-- Pointwise compatibility `D.map h (D.proj β q) = D.proj α q` for `h : α ≤ β`. -/
@[simp, grind =] theorem map_proj ⦃α β : Λ⦄ (h : α ≤ β) (q : D.Limit) :
    D.map h (D.proj β q) = D.proj α q := (q.2 h).symm
/-- Projections from `D.Limit` jointly separate points. -/
theorem eq_of_proj_eq {q s : D.Limit} (h : ∀ α : Λ, D.proj α q = D.proj α s) : q = s :=
  Limit.ext h

/-- Universal cone lift into `D.Limit` from a compatible family `f α : X →◃ D.obj α`. -/
def lift {X : Type w} [Quandle X] (f : ∀ α : Λ, X →◃ D.obj α)
    (hf : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (D.map h).comp (f β) = f α) : X →◃ D.Limit where
  toFun x := ⟨fun α ↦ f α x, fun _ _ h ↦ (DFunLike.congr_fun (hf h) x).symm⟩
  map_act' := Limit.ext fun α ↦ (f α).map_act

/-- Coordinate evaluation of `D.lift f hf x` at `α : Λ`. -/
@[simp, grind =] theorem lift_apply {X : Type w} [Quandle X] (f : ∀ α : Λ, X →◃ D.obj α)
    (hf : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (D.map h).comp (f β) = f α) (x : X) (α : Λ) :
    D.lift f hf x α = f α x := rfl
/-- Composing `D.proj α` with `D.lift f hf` recovers `f α`. -/
@[simp, grind =] theorem proj_comp_lift {X : Type w} [Quandle X] (f : ∀ α : Λ, X →◃ D.obj α)
    (hf : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (D.map h).comp (f β) = f α) (α : Λ) :
    (D.proj α).comp (D.lift f hf) = f α := by ext x; rfl
/-- Pointwise evaluation `D.proj α (D.lift f hf x) = f α x`. -/
@[simp, grind =] theorem proj_lift {X : Type w} [Quandle X] (f : ∀ α : Λ, X →◃ D.obj α)
    (hf : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (D.map h).comp (f β) = f α) (α : Λ) (x : X) :
    D.proj α (D.lift f hf x) = f α x := rfl
/-- Uniqueness of the cone lift `X →◃ D.Limit` whose compositions with `D.proj α` equal `f α`. -/
theorem lift_unique {X : Type w} [Quandle X] (f : ∀ α : Λ, X →◃ D.obj α)
    (hf : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (D.map h).comp (f β) = f α) {Ψ : X →◃ D.Limit}
    (hΨ : ∀ α : Λ, (D.proj α).comp Ψ = f α) : Ψ = D.lift f hf := by
  ext x α; exact DFunLike.congr_fun (hΨ α) x
/-- Universal property of `D.Limit` for compatible families of quandle homomorphisms. -/
theorem existsUnique_lift {X : Type w} [Quandle X] (f : ∀ α : Λ, X →◃ D.obj α)
    (hf : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (D.map h).comp (f β) = f α) :
    ∃! Ψ : X →◃ D.Limit, ∀ α : Λ, (D.proj α).comp Ψ = f α :=
  ⟨D.lift f hf, D.proj_comp_lift f hf, fun _ hΨ ↦ D.lift_unique f hf hΨ⟩

end Algebraic
end QuandleInverseSystem

/-! ### Section 3.2: Topological Quandles, Continuous Morphisms, and Equivalences -/

/-- A topological quandle is a quandle with a topology making `◃` and `◃⁻¹` jointly continuous. -/
class IsTopologicalQuandle (Q : Type*) [Quandle Q] [TopologicalSpace Q] : Prop where
  /-- Joint continuity of `(x, y) ↦ x ◃ y`. -/
  continuous_act : Continuous fun p : Q × Q ↦ p.1 ◃ p.2
  /-- Joint continuity of `(x, y) ↦ x ◃⁻¹ y`. -/
  continuous_invAct : Continuous fun p : Q × Q ↦ p.1 ◃⁻¹ p.2

/-- Joint continuity of the flipped operations `(x, y) ↦ y ◃ x` and `(x, y) ↦ y ◃⁻¹ x` is
equivalent to `IsTopologicalQuandle Q`, matching left- and right-action conventions. -/
theorem isTopologicalQuandle_iff_swap (Q : Type*) [Quandle Q] [TopologicalSpace Q] :
    IsTopologicalQuandle Q ↔
      Continuous (fun p : Q × Q ↦ p.2 ◃ p.1) ∧ Continuous (fun p : Q × Q ↦ p.2 ◃⁻¹ p.1) :=
  ⟨fun h ↦ ⟨h.continuous_act.comp continuous_swap, h.continuous_invAct.comp continuous_swap⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨h₁.comp continuous_swap, h₂.comp continuous_swap⟩⟩

namespace IsTopologicalQuandle

/-- Continuity of `x ↦ f x ◃ g x` from continuity of `f` and `g`. -/
theorem continuous_act_of_continuous {X Q : Type*} [TopologicalSpace X] [Quandle Q]
    [TopologicalSpace Q] [IsTopologicalQuandle Q] {f g : X → Q}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x ◃ g x) :=
  continuous_act.comp (hf.prodMk hg)
/-- Continuity of `x ↦ f x ◃⁻¹ g x` from continuity of `f` and `g`. -/
theorem continuous_invAct_of_continuous {X Q : Type*} [TopologicalSpace X] [Quandle Q]
    [TopologicalSpace Q] [IsTopologicalQuandle Q] {f g : X → Q}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x ◃⁻¹ g x) :=
  continuous_invAct.comp (hf.prodMk hg)
/-- Every quandle equipped with the discrete topology is a topological quandle. -/
instance of_discreteTopology {Q : Type*} [Quandle Q] [TopologicalSpace Q] [DiscreteTopology Q] :
    IsTopologicalQuandle Q := ⟨continuous_of_discreteTopology, continuous_of_discreteTopology⟩
/-- Binary product of topological quandles is a topological quandle. -/
instance instProd {Q₁ Q₂ : Type*} [Quandle Q₁] [TopologicalSpace Q₁] [IsTopologicalQuandle Q₁]
    [Quandle Q₂] [TopologicalSpace Q₂] [IsTopologicalQuandle Q₂] :
    IsTopologicalQuandle (Q₁ × Q₂) :=
  ⟨(continuous_act_of_continuous (continuous_fst.comp continuous_fst)
      (continuous_fst.comp continuous_snd)).prodMk
    (continuous_act_of_continuous (continuous_snd.comp continuous_fst)
      (continuous_snd.comp continuous_snd)),
   (continuous_invAct_of_continuous (continuous_fst.comp continuous_fst)
      (continuous_fst.comp continuous_snd)).prodMk
    (continuous_invAct_of_continuous (continuous_snd.comp continuous_fst)
      (continuous_snd.comp continuous_snd))⟩
/-- Indexed product of topological quandles is a topological quandle. -/
instance instPi {ι : Type*} {Q : ι → Type*} [∀ i, Quandle (Q i)] [∀ i, TopologicalSpace (Q i)]
    [∀ i, IsTopologicalQuandle (Q i)] : IsTopologicalQuandle (∀ i, Q i) :=
  ⟨continuous_pi fun i ↦ continuous_act_of_continuous
      ((continuous_apply i).comp continuous_fst) ((continuous_apply i).comp continuous_snd),
   continuous_pi fun i ↦ continuous_invAct_of_continuous
      ((continuous_apply i).comp continuous_fst) ((continuous_apply i).comp continuous_snd)⟩

end IsTopologicalQuandle

/-- Every subquandle of a topological quandle is a topological quandle under subspace topology. -/
instance Subrack.instIsTopologicalQuandle {Q : Type*} [Quandle Q] [TopologicalSpace Q]
    [IsTopologicalQuandle Q] (S : Subquandle Q) : IsTopologicalQuandle S :=
  ⟨Continuous.subtype_mk (IsTopologicalQuandle.continuous_act_of_continuous
    (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)) _,
   Continuous.subtype_mk (IsTopologicalQuandle.continuous_invAct_of_continuous
    (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)) _⟩

/-- Bundled continuous quandle homomorphism between quandles equipped with topologies. -/
structure ContinuousQuandleHom (Q₁ Q₂ : Type*) [Quandle Q₁] [TopologicalSpace Q₁]
    [Quandle Q₂] [TopologicalSpace Q₂] extends Q₁ →◃ Q₂ where
  /-- Continuity of the underlying quandle homomorphism. -/
  continuous_toFun : Continuous toFun

namespace ContinuousQuandleHom
variable {Q₁ Q₂ Q₃ Q₄ : Type*} [Quandle Q₁] [TopologicalSpace Q₁]
  [Quandle Q₂] [TopologicalSpace Q₂] [Quandle Q₃] [TopologicalSpace Q₃]
  [Quandle Q₄] [TopologicalSpace Q₄]

/-- `FunLike` coercion for `ContinuousQuandleHom`. -/
instance instFunLike : FunLike (ContinuousQuandleHom Q₁ Q₂) Q₁ Q₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
/-- `ContinuousMapClass` instance for `ContinuousQuandleHom`. -/
instance instContinuousMapClass : ContinuousMapClass (ContinuousQuandleHom Q₁ Q₂) Q₁ Q₂ where
  map_continuous f := f.continuous_toFun
/-- Coercion of `f.toShelfHom` agrees with `f`. -/
@[simp] theorem coe_toShelfHom (f : ContinuousQuandleHom Q₁ Q₂) : ⇑f.toShelfHom = f := rfl
/-- `f.toFun` agrees with coercing `f` to a function. -/
@[simp] theorem toFun_eq_coe (f : ContinuousQuandleHom Q₁ Q₂) : f.toFun = f := rfl
/-- Two continuous quandle homomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : ContinuousQuandleHom Q₁ Q₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h
/-- Every continuous quandle homomorphism preserves `◃`. -/
@[simp, grind =] theorem map_act (f : ContinuousQuandleHom Q₁ Q₂) (x y : Q₁) :
    f (x ◃ y) = f x ◃ f y := f.toShelfHom.map_act
/-- Every continuous quandle homomorphism preserves `◃⁻¹`. -/
@[simp, grind =] theorem map_invAct (f : ContinuousQuandleHom Q₁ Q₂) (x y : Q₁) :
    f (x ◃⁻¹ y) = f x ◃⁻¹ f y := f.toShelfHom.map_invAct x y
/-- Continuity of a `ContinuousQuandleHom`. -/
protected theorem continuous (f : ContinuousQuandleHom Q₁ Q₂) : Continuous f := f.continuous_toFun
/-- Identity continuous quandle homomorphism on `Q`. -/
def id (Q : Type*) [Quandle Q] [TopologicalSpace Q] : ContinuousQuandleHom Q Q :=
  ⟨ShelfHom.id Q, continuous_id⟩
/-- `ContinuousQuandleHom Q Q` is inhabited by `id Q`. -/
instance instInhabited (Q : Type*) [Quandle Q] [TopologicalSpace Q] :
    Inhabited (ContinuousQuandleHom Q Q) := ⟨id Q⟩
/-- Evaluation of `ContinuousQuandleHom.id Q₁`. -/
@[simp, grind =] theorem id_apply (x : Q₁) : id Q₁ x = x := rfl
/-- Underlying shelf homomorphism of `ContinuousQuandleHom.id Q₁`. -/
@[simp] theorem toShelfHom_id : (id Q₁).toShelfHom = ShelfHom.id Q₁ := rfl
/-- Composition of continuous quandle homomorphisms. -/
def comp (g : ContinuousQuandleHom Q₂ Q₃) (f : ContinuousQuandleHom Q₁ Q₂) :
    ContinuousQuandleHom Q₁ Q₃ :=
  ⟨g.toShelfHom.comp f.toShelfHom, g.continuous_toFun.comp f.continuous_toFun⟩
/-- Pointwise evaluation of `g.comp f`. -/
@[simp, grind =] theorem comp_apply (g : ContinuousQuandleHom Q₂ Q₃)
    (f : ContinuousQuandleHom Q₁ Q₂) (x : Q₁) : (g.comp f) x = g (f x) := rfl
/-- Underlying shelf homomorphism of `g.comp f`. -/
@[simp] theorem toShelfHom_comp (g : ContinuousQuandleHom Q₂ Q₃) (f : ContinuousQuandleHom Q₁ Q₂) :
    (g.comp f).toShelfHom = g.toShelfHom.comp f.toShelfHom := rfl
/-- Right identity law for `ContinuousQuandleHom.comp`. -/
@[simp] theorem comp_id (f : ContinuousQuandleHom Q₁ Q₂) : f.comp (id Q₁) = f := by ext x; rfl
/-- Left identity law for `ContinuousQuandleHom.comp`. -/
@[simp] theorem id_comp (f : ContinuousQuandleHom Q₁ Q₂) : (id Q₂).comp f = f := by ext x; rfl
/-- Associativity of `ContinuousQuandleHom.comp`. -/
theorem comp_assoc (h : ContinuousQuandleHom Q₃ Q₄) (g : ContinuousQuandleHom Q₂ Q₃)
    (f : ContinuousQuandleHom Q₁ Q₂) : (h.comp g).comp f = h.comp (g.comp f) := by ext x; rfl

end ContinuousQuandleHom

/-- Bundled topological quandle isomorphism: a homeomorphism that is also a quandle isomorphism. -/
structure TopQuandleEquiv (Q₁ Q₂ : Type*) [Quandle Q₁] [TopologicalSpace Q₁]
    [Quandle Q₂] [TopologicalSpace Q₂] extends Q₁ ≃◃ Q₂, Q₁ ≃ₜ Q₂

/-- Underlying homeomorphism of a `TopQuandleEquiv`. -/
add_decl_doc TopQuandleEquiv.toHomeomorph

namespace TopQuandleEquiv
variable {Q₁ Q₂ Q₃ : Type*} [Quandle Q₁] [TopologicalSpace Q₁]
  [Quandle Q₂] [TopologicalSpace Q₂] [Quandle Q₃] [TopologicalSpace Q₃]

/-- `EquivLike` instance for `TopQuandleEquiv`. -/
instance instEquivLike : EquivLike (TopQuandleEquiv Q₁ Q₂) Q₁ Q₂ where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact ShelfEquiv.ext (congrFun h₁)
/-- `ContinuousMapClass` instance for `TopQuandleEquiv`. -/
instance instContinuousMapClass : ContinuousMapClass (TopQuandleEquiv Q₁ Q₂) Q₁ Q₂ where
  map_continuous e := e.continuous_toFun
/-- Coercion of `e.toShelfEquiv` agrees with `e`. -/
@[simp] theorem coe_toShelfEquiv (e : TopQuandleEquiv Q₁ Q₂) : ⇑e.toShelfEquiv = e := rfl
/-- Coercion of `e.toHomeomorph` agrees with `e`. -/
@[simp] theorem coe_toHomeomorph (e : TopQuandleEquiv Q₁ Q₂) : ⇑e.toHomeomorph = e := rfl
/-- `e.toFun` agrees with coercing `e` to a function. -/
@[simp] theorem toFun_eq_coe (e : TopQuandleEquiv Q₁ Q₂) : e.toFun = e := rfl
/-- Underlying continuous quandle homomorphism of `e : TopQuandleEquiv Q₁ Q₂`. -/
def toContinuousQuandleHom (e : TopQuandleEquiv Q₁ Q₂) : ContinuousQuandleHom Q₁ Q₂ :=
  ⟨e.toShelfHom, e.continuous_toFun⟩
/-- Coercion of `e.toContinuousQuandleHom` agrees with `e`. -/
@[simp] theorem coe_toContinuousQuandleHom (e : TopQuandleEquiv Q₁ Q₂) :
    ⇑e.toContinuousQuandleHom = e := rfl
/-- Two topological quandle equivalences are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : TopQuandleEquiv Q₁ Q₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Every topological quandle equivalence preserves `◃`. -/
@[simp, grind =] theorem map_act (e : TopQuandleEquiv Q₁ Q₂) (x y : Q₁) :
    e (x ◃ y) = e x ◃ e y := e.toShelfEquiv.map_act x y
/-- Every topological quandle equivalence preserves `◃⁻¹`. -/
@[simp, grind =] theorem map_invAct (e : TopQuandleEquiv Q₁ Q₂) (x y : Q₁) :
    e (x ◃⁻¹ y) = e x ◃⁻¹ e y := e.toShelfEquiv.map_invAct x y
/-- Continuity of `e : TopQuandleEquiv Q₁ Q₂`. -/
protected theorem continuous (e : TopQuandleEquiv Q₁ Q₂) : Continuous e := e.continuous_toFun
/-- Bijectivity of `e : TopQuandleEquiv Q₁ Q₂`. -/
protected theorem bijective (e : TopQuandleEquiv Q₁ Q₂) : Function.Bijective e :=
  EquivLike.bijective e
/-- Injectivity of `e : TopQuandleEquiv Q₁ Q₂`. -/
protected theorem injective (e : TopQuandleEquiv Q₁ Q₂) : Function.Injective e :=
  EquivLike.injective e
/-- Surjectivity of `e : TopQuandleEquiv Q₁ Q₂`. -/
protected theorem surjective (e : TopQuandleEquiv Q₁ Q₂) : Function.Surjective e :=
  EquivLike.surjective e
/-- Identity topological quandle equivalence on `Q`. -/
def refl (Q : Type*) [Quandle Q] [TopologicalSpace Q] : TopQuandleEquiv Q Q :=
  { ShelfEquiv.refl Q, Homeomorph.refl Q with }
/-- `TopQuandleEquiv Q Q` is inhabited by `refl Q`. -/
instance instInhabited (Q : Type*) [Quandle Q] [TopologicalSpace Q] :
    Inhabited (TopQuandleEquiv Q Q) := ⟨refl Q⟩
/-- Pointwise evaluation of `TopQuandleEquiv.refl Q₁`. -/
@[simp, grind =] theorem refl_apply (x : Q₁) : refl Q₁ x = x := rfl
/-- Inverse topological quandle equivalence. -/
@[symm] def symm (e : TopQuandleEquiv Q₁ Q₂) : TopQuandleEquiv Q₂ Q₁ :=
  { e.toShelfEquiv.symm, e.toHomeomorph.symm with }
/-- Continuity of `e.symm`. -/
protected theorem continuous_symm (e : TopQuandleEquiv Q₁ Q₂) : Continuous e.symm :=
  e.symm.continuous_toFun
/-- Double inverse `e.symm.symm = e`. -/
@[simp, grind =] theorem symm_symm (e : TopQuandleEquiv Q₁ Q₂) : e.symm.symm = e := rfl
/-- Left inverse cancellation `e.symm (e x) = x`. -/
@[simp, grind =] theorem symm_apply_apply (e : TopQuandleEquiv Q₁ Q₂) (x : Q₁) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply x
/-- Right inverse cancellation `e (e.symm y) = y`. -/
@[simp, grind =] theorem apply_symm_apply (e : TopQuandleEquiv Q₁ Q₂) (y : Q₂) :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply y
/-- Underlying homeomorphism of `e.symm` is `e.toHomeomorph.symm`. -/
@[simp] theorem toHomeomorph_symm (e : TopQuandleEquiv Q₁ Q₂) :
    e.symm.toHomeomorph = e.toHomeomorph.symm := rfl
/-- Underlying shelf equivalence of `e.symm` is `e.toShelfEquiv.symm`. -/
@[simp] theorem toShelfEquiv_symm (e : TopQuandleEquiv Q₁ Q₂) :
    e.symm.toShelfEquiv = e.toShelfEquiv.symm := rfl
/-- Characterization `e.symm x = y ↔ x = e y`. -/
theorem symm_apply_eq (e : TopQuandleEquiv Q₁ Q₂) {x : Q₂} {y : Q₁} : e.symm x = y ↔ x = e y :=
  e.toEquiv.symm_apply_eq
/-- Characterization `y = e.symm x ↔ e y = x`. -/
theorem eq_symm_apply (e : TopQuandleEquiv Q₁ Q₂) {x : Q₂} {y : Q₁} : y = e.symm x ↔ e y = x :=
  e.toEquiv.eq_symm_apply
/-- Composition of topological quandle equivalences in diagram order. -/
@[trans] def trans (e₁ : TopQuandleEquiv Q₁ Q₂) (e₂ : TopQuandleEquiv Q₂ Q₃) :
    TopQuandleEquiv Q₁ Q₃ :=
  { e₁.toShelfEquiv.trans e₂.toShelfEquiv, e₁.toHomeomorph.trans e₂.toHomeomorph with }
/-- Pointwise evaluation of `e₁.trans e₂`. -/
@[simp, grind =] theorem trans_apply (e₁ : TopQuandleEquiv Q₁ Q₂) (e₂ : TopQuandleEquiv Q₂ Q₃)
    (x : Q₁) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl
/-- Inverse of `e₁.trans e₂` applied to `z : Q₃`. -/
@[simp] theorem symm_trans_apply (e₁ : TopQuandleEquiv Q₁ Q₂) (e₂ : TopQuandleEquiv Q₂ Q₃)
    (z : Q₃) : (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl
/-- Right identity law for `TopQuandleEquiv.trans`. -/
@[simp, grind =] theorem trans_refl (e : TopQuandleEquiv Q₁ Q₂) : e.trans (refl Q₂) = e := by
  ext x; rfl
/-- Left identity law for `TopQuandleEquiv.trans`. -/
@[simp, grind =] theorem refl_trans (e : TopQuandleEquiv Q₁ Q₂) : (refl Q₁).trans e = e := by
  ext x; rfl
/-- Composing `e.symm` with `e` yields `refl Q₂`. -/
@[simp, grind =] theorem symm_trans_self (e : TopQuandleEquiv Q₁ Q₂) :
    e.symm.trans e = refl Q₂ := by ext x; simp
/-- Composing `e` with `e.symm` yields `refl Q₁`. -/
@[simp, grind =] theorem self_trans_symm (e : TopQuandleEquiv Q₁ Q₂) :
    e.trans e.symm = refl Q₁ := by ext x; simp
/-- Bijective continuous quandle homomorphism from compact to T2 upgrades to `TopQuandleEquiv`. -/
noncomputable def ofBijectiveContinuous [CompactSpace Q₁] [T2Space Q₂] (f : Q₁ →◃ Q₂)
    (hf_bij : Function.Bijective f) (hf_cont : Continuous f) : TopQuandleEquiv Q₁ Q₂ :=
  { ShelfEquiv.ofBijective f hf_bij,
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont with }
/-- Pointwise evaluation of `TopQuandleEquiv.ofBijectiveContinuous`. -/
@[simp, grind =] theorem ofBijectiveContinuous_apply [CompactSpace Q₁] [T2Space Q₂] (f : Q₁ →◃ Q₂)
    (hf_bij : Function.Bijective f) (hf_cont : Continuous f) (x : Q₁) :
    ofBijectiveContinuous f hf_bij hf_cont x = f x := rfl
/-- Coercion of `TopQuandleEquiv.ofBijectiveContinuous` agrees with `f`. -/
@[simp] theorem coe_ofBijectiveContinuous [CompactSpace Q₁] [T2Space Q₂] (f : Q₁ →◃ Q₂)
    (hf_bij : Function.Bijective f) (hf_cont : Continuous f) :
    ⇑(ofBijectiveContinuous f hf_bij hf_cont) = f := rfl

/-- Transport of `IsTopologicalQuandle` along a `TopQuandleEquiv`. -/
theorem isTopologicalQuandle (e : TopQuandleEquiv Q₁ Q₂) [IsTopologicalQuandle Q₁] :
    IsTopologicalQuandle Q₂ where
  continuous_act := by
    have h_eq : (fun p : Q₂ × Q₂ ↦ p.1 ◃ p.2) = fun p ↦ e (e.symm p.1 ◃ e.symm p.2) := by
      ext ⟨x, y⟩; rw [e.map_act, e.apply_symm_apply, e.apply_symm_apply]
    rw [h_eq]; exact e.continuous.comp (IsTopologicalQuandle.continuous_act_of_continuous
      (e.continuous_symm.comp continuous_fst) (e.continuous_symm.comp continuous_snd))
  continuous_invAct := by
    have h_eq : (fun p : Q₂ × Q₂ ↦ p.1 ◃⁻¹ p.2) = fun p ↦ e (e.symm p.1 ◃⁻¹ e.symm p.2) := by
      ext ⟨x, y⟩; rw [e.map_invAct, e.apply_symm_apply, e.apply_symm_apply]
    rw [h_eq]; exact e.continuous.comp (IsTopologicalQuandle.continuous_invAct_of_continuous
      (e.continuous_symm.comp continuous_fst) (e.continuous_symm.comp continuous_snd))

end TopQuandleEquiv

/-! ### Section 3.2 (cont.): Canonical Stone Topology and Slim Basis on `D.Limit` -/

namespace QuandleInverseSystem
section Topology
variable {Λ : Type u} [PartialOrder Λ] (D : QuandleInverseSystem.{u, v} Λ)

/-- Canonical subspace topology on `D.Limit` induced from the product of discrete topologies `⊥`. -/
instance instTopologicalSpaceLimit : TopologicalSpace D.Limit :=
  TopologicalSpace.induced Subtype.val (@Pi.topologicalSpace Λ D.obj (fun _ ↦ ⊥))

/-- The compatible-thread subset `{ q | ∀ α ≤ β, q α = D.map h (q β) }` is closed in `∀ α, D.obj α`
equipped with the product of discrete topologies. -/
theorem isClosed_limit_range :
    @IsClosed (∀ α : Λ, D.obj α) (@Pi.topologicalSpace Λ D.obj (fun _ ↦ ⊥))
      { q : ∀ α : Λ, D.obj α | ∀ ⦃α β : Λ⦄ (h : α ≤ β), q α = D.map h (q β) } := by
  let _ : ∀ α : Λ, TopologicalSpace (D.obj α) := fun _ ↦ ⊥
  have _ : ∀ α : Λ, DiscreteTopology (D.obj α) := fun _ ↦ ⟨rfl⟩
  have h_eq : { q : ∀ α : Λ, D.obj α | ∀ ⦃α β : Λ⦄ (h : α ≤ β), q α = D.map h (q β) } =
      ⋂ (α : Λ) (β : Λ) (h : α ≤ β), { q : ∀ γ : Λ, D.obj γ | q α = D.map h (q β) } := by
    ext q; simp
  rw [h_eq]; refine isClosed_iInter fun α ↦ isClosed_iInter fun β ↦ isClosed_iInter fun h ↦ ?_
  exact isClosed_eq (continuous_apply α) (continuous_of_discreteTopology.comp (continuous_apply β))

/-- `D.Limit` is Hausdorff under its induced product-of-discretes topology. -/
instance instT2SpaceLimit : T2Space D.Limit := by
  let _ : ∀ α : Λ, TopologicalSpace (D.obj α) := fun _ ↦ ⊥
  have _ : ∀ α : Λ, DiscreteTopology (D.obj α) := fun _ ↦ ⟨rfl⟩
  exact T2Space.of_injective_continuous Subtype.val_injective continuous_induced_dom

/-- `D.Limit` is totally disconnected under its induced product-of-discretes topology. -/
instance instTotallyDisconnectedSpaceLimit : TotallyDisconnectedSpace D.Limit := by
  let _ : ∀ α : Λ, TopologicalSpace (D.obj α) := fun _ ↦ ⊥
  have _ : ∀ α : Λ, DiscreteTopology (D.obj α) := fun _ ↦ ⟨rfl⟩
  exact Subtype.totallyDisconnectedSpace

/-- Every projection `D.proj α : D.Limit → D.obj α` is continuous when `D.obj α` is given `⊥`. -/
theorem continuous_proj (α : Λ) :
    @Continuous D.Limit (D.obj α) inferInstance ⊥ (D.proj α) := by
  let _ : ∀ β : Λ, TopologicalSpace (D.obj β) := fun _ ↦ ⊥
  exact (continuous_apply α).comp continuous_induced_dom

/-- `D.Limit` is a topological quandle under its induced product-of-discretes topology. -/
instance instIsTopologicalQuandleLimit : IsTopologicalQuandle D.Limit where
  continuous_act := by
    let _ : ∀ α : Λ, TopologicalSpace (D.obj α) := fun _ ↦ ⊥
    have _ : ∀ α : Λ, DiscreteTopology (D.obj α) := fun _ ↦ ⟨rfl⟩
    rw [continuous_induced_rng, continuous_pi_iff]; intro α
    exact (continuous_of_discreteTopology (f := fun p : D.obj α × D.obj α ↦ p.1 ◃ p.2)).comp
      (((D.continuous_proj α).comp continuous_fst).prodMk
        ((D.continuous_proj α).comp continuous_snd))
  continuous_invAct := by
    let _ : ∀ α : Λ, TopologicalSpace (D.obj α) := fun _ ↦ ⊥
    have _ : ∀ α : Λ, DiscreteTopology (D.obj α) := fun _ ↦ ⟨rfl⟩
    rw [continuous_induced_rng, continuous_pi_iff]; intro α
    exact (continuous_of_discreteTopology (f := fun p : D.obj α × D.obj α ↦ p.1 ◃⁻¹ p.2)).comp
      (((D.continuous_proj α).comp continuous_fst).prodMk
        ((D.continuous_proj α).comp continuous_snd))

/-- When all component quandles `D.obj α` are finite, `D.Limit` is compact (a Stone space). -/
instance instCompactSpaceLimit [∀ α, Finite (D.obj α)] : CompactSpace D.Limit := by
  let _ : ∀ α : Λ, TopologicalSpace (D.obj α) := fun _ ↦ ⊥
  have _ : ∀ α : Λ, DiscreteTopology (D.obj α) := fun _ ↦ ⟨rfl⟩
  exact isCompact_iff_compactSpace.mp D.isClosed_limit_range.isCompact

/-- Fiber `D.proj α ⁻¹' {x}` of a projection over a singleton is open in `D.Limit`. -/
theorem isOpen_preimage_proj_singleton (α : Λ) (x : D.obj α) : IsOpen (D.proj α ⁻¹' {x}) := by
  let _ : TopologicalSpace (D.obj α) := ⊥; have _ : DiscreteTopology (D.obj α) := ⟨rfl⟩
  exact (isOpen_discrete {x}).preimage (D.continuous_proj α)
/-- Fiber `D.proj α ⁻¹' {x}` of a projection over a singleton is closed in `D.Limit`. -/
theorem isClosed_preimage_proj_singleton (α : Λ) (x : D.obj α) : IsClosed (D.proj α ⁻¹' {x}) := by
  let _ : TopologicalSpace (D.obj α) := ⊥; have _ : DiscreteTopology (D.obj α) := ⟨rfl⟩
  exact (isClosed_discrete {x}).preimage (D.continuous_proj α)
/-- Fiber `D.proj α ⁻¹' {x}` of a projection over a singleton is clopen in `D.Limit`. -/
theorem isClopen_preimage_proj_singleton (α : Λ) (x : D.obj α) : IsClopen (D.proj α ⁻¹' {x}) :=
  ⟨D.isClosed_preimage_proj_singleton α x, D.isOpen_preimage_proj_singleton α x⟩

/-- Universal cone lift `D.lift f hf` is continuous iff every `f α` is continuous into `⊥`. -/
theorem continuous_lift_iff {X : Type w} [Quandle X] [TopologicalSpace X]
    (f : ∀ α : Λ, X →◃ D.obj α) (hf : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (D.map h).comp (f β) = f α) :
    Continuous (D.lift f hf) ↔ ∀ α : Λ, @Continuous X (D.obj α) inferInstance ⊥ (f α) := by
  let _ : ∀ α : Λ, TopologicalSpace (D.obj α) := fun _ ↦ ⊥
  rw [continuous_induced_rng, continuous_pi_iff]; rfl

/-- Slim basis `{ D.proj α ⁻¹' {x} | α : Λ, x : D.obj α }` of basic clopen fibers on `D.Limit`. -/
def slimBasis : Set (Set D.Limit) := { U | ∃ (α : Λ) (x : D.obj α), U = D.proj α ⁻¹' {x} }
/-- Membership characterization for `D.slimBasis`. -/
@[simp, grind =] theorem mem_slimBasis {U : Set D.Limit} :
    U ∈ D.slimBasis ↔ ∃ (α : Λ) (x : D.obj α), U = D.proj α ⁻¹' {x} := Iff.rfl

/-- Over a nonempty directed poset `Λ`, `D.slimBasis` forms a topological basis for `D.Limit`. -/
theorem isTopologicalBasis_slimBasis [IsDirected Λ (· ≤ ·)] [Nonempty Λ] :
    TopologicalSpace.IsTopologicalBasis D.slimBasis := by
  let _ : ∀ α : Λ, TopologicalSpace (D.obj α) := fun _ ↦ ⊥
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro U ⟨α, x, rfl⟩; exact D.isOpen_preimage_proj_singleton α x
  · intro q U hqU hU
    rw [isOpen_induced_iff] at hU; rcases hU with ⟨V, hV, rfl⟩
    rcases isOpen_pi_iff.mp hV q.1 hqU with ⟨I, t, ht₁, ht₂⟩
    obtain ⟨γ, hγ⟩ := I.exists_le
    refine ⟨D.proj γ ⁻¹' {q γ}, ⟨γ, q γ, rfl⟩, rfl, fun s hs ↦ ht₂ fun α hα ↦ ?_⟩
    change s α ∈ t α
    have h_eq : s α = q α := by
      rw [s.2 (hγ α hα), q.2 (hγ α hα)]; exact congrArg (D.map (hγ α hα)) hs
    rw [h_eq]; exact (ht₁ α hα).2

end Topology
end QuandleInverseSystem

/-! ### Section 3.1 (cont.): Profinite Quandles, Finite & Residually Finite Quandles, Remark 3.8 -/

/-- A topological quandle `Q` is profinite if it is isomorphic via `TopQuandleEquiv` to the inverse
limit `D.Limit` of an inverse system of finite quandles over a nonempty directed poset. -/
class IsProfiniteQuandle (Q : Type u) [Quandle Q] [TopologicalSpace Q] : Prop where
  /-- Existence of a nonempty directed poset, an inverse system of finite quandles, and a
  topological quandle isomorphism `Q ≃ D.Limit`. -/
  exists_limit_equiv :
    ∃ (Λ : Type u) (_ : PartialOrder Λ) (_ : IsDirected Λ (· ≤ ·)) (_ : Nonempty Λ)
      (D : QuandleInverseSystem.{u, u} Λ) (_ : ∀ α, Finite (D.obj α)),
      Nonempty (TopQuandleEquiv Q D.Limit)

namespace IsProfiniteQuandle
variable {Q : Type u} [Quandle Q] [TopologicalSpace Q]

/-- Every profinite quandle is a topological quandle. -/
instance isTopologicalQuandle [h : IsProfiniteQuandle Q] : IsTopologicalQuandle Q := by
  obtain ⟨_, _, _, _, _, _, ⟨e⟩⟩ := h.exists_limit_equiv; exact e.symm.isTopologicalQuandle
/-- Every profinite quandle is compact. -/
theorem compactSpace [h : IsProfiniteQuandle Q] : CompactSpace Q := by
  obtain ⟨_, _, _, _, _, _, ⟨e⟩⟩ := h.exists_limit_equiv; exact e.symm.toHomeomorph.compactSpace
/-- Every profinite quandle is Hausdorff. -/
theorem t2Space [h : IsProfiniteQuandle Q] : T2Space Q := by
  obtain ⟨_, _, _, _, _, _, ⟨e⟩⟩ := h.exists_limit_equiv; exact e.symm.toHomeomorph.t2Space
/-- Every profinite quandle is totally disconnected. -/
theorem totallyDisconnectedSpace [h : IsProfiniteQuandle Q] : TotallyDisconnectedSpace Q := by
  obtain ⟨_, _, _, _, _, _, ⟨e⟩⟩ := h.exists_limit_equiv
  exact e.symm.toHomeomorph.totallyDisconnectedSpace

end IsProfiniteQuandle

/-- Transport of `IsProfiniteQuandle` along a `TopQuandleEquiv`. -/
theorem TopQuandleEquiv.isProfiniteQuandle {Q₁ Q₂ : Type u} [Quandle Q₁] [TopologicalSpace Q₁]
    [Quandle Q₂] [TopologicalSpace Q₂] (e : TopQuandleEquiv Q₁ Q₂) [h : IsProfiniteQuandle Q₁] :
    IsProfiniteQuandle Q₂ :=
  ⟨by obtain ⟨Λ, instPO, instDir, instNe, D, instFin, ⟨e₁⟩⟩ := h.exists_limit_equiv
      exact ⟨Λ, instPO, instDir, instNe, D, instFin, ⟨e.symm.trans e₁⟩⟩⟩

/-- Invariance of `IsProfiniteQuandle` under `TopQuandleEquiv`. -/
theorem TopQuandleEquiv.isProfiniteQuandle_iff {Q₁ Q₂ : Type u} [Quandle Q₁] [TopologicalSpace Q₁]
    [Quandle Q₂] [TopologicalSpace Q₂] (e : TopQuandleEquiv Q₁ Q₂) :
    IsProfiniteQuandle Q₁ ↔ IsProfiniteQuandle Q₂ :=
  ⟨fun _ ↦ e.isProfiniteQuandle, fun _ ↦ e.symm.isProfiniteQuandle⟩

/-- Inverse limit of finite quandles over a nonempty directed poset is profinite. -/
instance QuandleInverseSystem.isProfiniteQuandle_limit {Λ : Type u} [PartialOrder Λ]
    [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (D : QuandleInverseSystem.{u, u} Λ)
    [∀ α, Finite (D.obj α)] : IsProfiniteQuandle D.Limit :=
  ⟨⟨Λ, inferInstance, inferInstance, inferInstance, D, inferInstance,
    ⟨TopQuandleEquiv.refl D.Limit⟩⟩⟩

/-- Constant inverse system over `PUnit` with object `Q` and identity transition map. -/
def QuandleInverseSystem.const (Q : Type u) [Quandle Q] :
    QuandleInverseSystem.{u, u} PUnit.{u + 1} where
  obj _ := Q; map {_ _} _ := ShelfHom.id Q; map_refl _ := rfl; map_trans {_ _ _} _ _ := by ext; rfl

/-- Canonical `TopQuandleEquiv` between a discrete quandle `Q` and `(const Q).Limit`. -/
def topQuandleEquivConst (Q : Type u) [Quandle Q] [TopologicalSpace Q] [DiscreteTopology Q] :
    TopQuandleEquiv Q (QuandleInverseSystem.const Q).Limit where
  toFun q := ⟨fun _ ↦ q, fun _ _ _ ↦ rfl⟩
  invFun q := q PUnit.unit
  left_inv _ := rfl
  right_inv q := by ext ⟨⟩; rfl
  map_act' := rfl
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := by
    have hbot : ‹TopologicalSpace Q› = ⊥ := DiscreteTopology.eq_bot
    subst hbot; exact (QuandleInverseSystem.const Q).continuous_proj PUnit.unit

/-- Every finite quandle equipped with the discrete topology is a profinite quandle. -/
theorem IsProfiniteQuandle.of_finite_discrete {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [Finite Q] [DiscreteTopology Q] : IsProfiniteQuandle Q :=
  ⟨⟨PUnit.{u + 1}, inferInstance, ⟨fun _ _ ↦ ⟨PUnit.unit, le_rfl, le_rfl⟩⟩, inferInstance,
    QuandleInverseSystem.const Q, fun _ ↦ ‹Finite Q›, ⟨topQuandleEquivConst Q⟩⟩⟩

/-- A quandle `Q` is residually finite if distinct elements are separated by finite quotients. -/
def IsResiduallyFiniteQuandle (Q : Type u) [Quandle Q] : Prop :=
  ∀ ⦃q r : Q⦄, q ≠ r → ∃ (Q' : Type u) (_ : Quandle Q') (_ : Finite Q') (f : Q →◃ Q'), f q ≠ f r

/-- Explicit unfolding of `IsResiduallyFiniteQuandle`. -/
@[simp, grind =] theorem isResiduallyFiniteQuandle_iff (Q : Type u) [Quandle Q] :
    IsResiduallyFiniteQuandle Q ↔
      ∀ ⦃q r : Q⦄, q ≠ r →
        ∃ (Q' : Type u) (_ : Quandle Q') (_ : Finite Q') (f : Q →◃ Q'), f q ≠ f r := Iff.rfl

/-- Every finite quandle is residually finite (witnessed by `ShelfHom.id Q`). -/
theorem IsResiduallyFiniteQuandle.of_finite (Q : Type u) [Quandle Q] [Finite Q] :
    IsResiduallyFiniteQuandle Q :=
  fun _ _ hne ↦ ⟨Q, inferInstance, inferInstance, ShelfHom.id Q, hne⟩

/-- Index poset of finite-quotient rack congruences on `Q`, ordered by reverse refinement. -/
def FiniteCongruence (Q : Type u) [Quandle Q] : Type u :=
  { c : Setoid Q // Rack.IsCongruence c ∧ Finite (Quotient c) }

/-- Rack congruence instance for `c : FiniteCongruence Q`. -/
scoped instance instIsCongruenceFiniteCongruence {Q : Type u} [Quandle Q]
    (c : FiniteCongruence Q) : Rack.IsCongruence c.1 := c.2.1
/-- Finite quotient instance for `c : FiniteCongruence Q`. -/
scoped instance instFiniteQuotientFiniteCongruence {Q : Type u} [Quandle Q]
    (c : FiniteCongruence Q) : Finite (Quotient c.1) := c.2.2

namespace FiniteCongruence
variable {Q : Type u} [Quandle Q]

/-- Partial order on `FiniteCongruence Q` given by reverse refinement `c₁ ≤ c₂ ↔ c₂.1 ≤ c₁.1`. -/
instance instPartialOrder : PartialOrder (FiniteCongruence Q) where
  le c₁ c₂ := c₂.1 ≤ c₁.1
  le_refl c := le_refl c.1
  le_trans _ _ _ h₁₂ h₂₃ := h₂₃.trans h₁₂
  le_antisymm _ _ h₁₂ h₂₁ := Subtype.ext (le_antisymm h₂₁ h₁₂)

/-- Explicit characterization of the order on `FiniteCongruence Q`. -/
@[simp, grind =] theorem le_iff {c₁ c₂ : FiniteCongruence Q} : c₁ ≤ c₂ ↔ c₂.1 ≤ c₁.1 := Iff.rfl

/-- The indiscrete congruence `⊤` as an element of `FiniteCongruence Q`. -/
def top : FiniteCongruence Q :=
  ⟨⊤, inferInstance, by
    have _ : Subsingleton (Quotient (⊤ : Setoid Q)) :=
      ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ Quotient.sound trivial⟩
    exact Finite.of_subsingleton⟩
/-- `FiniteCongruence Q` is nonempty (inhabited by `top`). -/
instance instInhabited : Inhabited (FiniteCongruence Q) := ⟨top⟩

/-- Binary intersection of finite-quotient congruences has a finite quotient. -/
private theorem finite_quotient_inf (c₁ c₂ : FiniteCongruence Q) :
    Finite (Quotient (c₁.1 ⊓ c₂.1)) := by
  let φ : Quotient (c₁.1 ⊓ c₂.1) → Quotient c₁.1 × Quotient c₂.1 :=
    Quotient.lift (fun x ↦ (Quotient.mk c₁.1 x, Quotient.mk c₂.1 x))
      (fun _ _ h ↦ Prod.ext (Quotient.sound h.1) (Quotient.sound h.2))
  refine Finite.of_injective φ fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ h ↦
    Quotient.sound ⟨Quotient.exact (congrArg Prod.fst h), Quotient.exact (congrArg Prod.snd h)⟩

/-- `FiniteCongruence Q` is directed: any `c₁, c₂` admit the common upper bound `c₁.1 ⊓ c₂.1`. -/
instance instIsDirected : IsDirected (FiniteCongruence Q) (· ≤ ·) where
  directed c₁ c₂ :=
    ⟨⟨c₁.1 ⊓ c₂.1,
      { act_rel := fun _ _ _ _ hx hy ↦ ⟨c₁.2.1.act_rel hx.1 hy.1, c₂.2.1.act_rel hx.2 hy.2⟩
        invAct_rel := fun _ _ _ _ hx hy ↦
          ⟨c₁.2.1.invAct_rel hx.1 hy.1, c₂.2.1.invAct_rel hx.2 hy.2⟩ },
      finite_quotient_inf c₁ c₂⟩,
     (inf_le_left : c₁.1 ⊓ c₂.1 ≤ c₁.1), (inf_le_right : c₁.1 ⊓ c₂.1 ≤ c₂.1)⟩

end FiniteCongruence

/-- Canonical inverse system of all finite quotient quandles `Quotient c.1` of `Q`. -/
def finiteQuotientSystem (Q : Type u) [Quandle Q] :
    QuandleInverseSystem.{u, u} (FiniteCongruence Q) where
  obj c := Quotient c.1
  map {_ c₂} h :=
    Shelf.quotientLift c₂.1 (Shelf.quotientMk _) fun _ _ hxy ↦ Quotient.sound (h hxy)
  map_refl _ := by ext q; exact Quotient.inductionOn q fun _ ↦ rfl
  map_trans {_ _ _} _ _ := by ext q; exact Quotient.inductionOn q fun _ ↦ rfl

/-- Every component of `finiteQuotientSystem Q` is finite. -/
instance instFiniteQuotientSystemObj (Q : Type u) [Quandle Q] (c : FiniteCongruence Q) :
    Finite ((finiteQuotientSystem Q).obj c) := c.2.2

/-- The profinite completion `Q̂` of a quandle `Q`. -/
abbrev QuandleProfiniteCompletion (Q : Type u) [Quandle Q] : Type u :=
  (finiteQuotientSystem Q).Limit
/-- `QuandleProfiniteCompletion Q` is a profinite quandle. -/
instance instIsProfiniteQuandleCompletion (Q : Type u) [Quandle Q] :
    IsProfiniteQuandle (QuandleProfiniteCompletion Q) :=
  (finiteQuotientSystem Q).isProfiniteQuandle_limit
/-- Canonical quandle homomorphism from `Q` into `QuandleProfiniteCompletion Q`. -/
def toQuandleProfiniteCompletion (Q : Type u) [Quandle Q] :
    Q →◃ QuandleProfiniteCompletion Q :=
  (finiteQuotientSystem Q).lift (fun c ↦ Shelf.quotientMk c.1) fun _ _ _ ↦ by ext x; rfl
/-- Evaluation of `toQuandleProfiniteCompletion Q` at `c : FiniteCongruence Q`. -/
@[simp, grind =] theorem toQuandleProfiniteCompletion_apply (Q : Type u) [Quandle Q] (x : Q)
    (c : FiniteCongruence Q) :
    toQuandleProfiniteCompletion Q x c = Quotient.mk c.1 x := rfl

/-- `toQuandleProfiniteCompletion Q` is injective iff `Q` is residually finite. -/
theorem injective_toQuandleProfiniteCompletion_iff (Q : Type u) [Quandle Q] :
    Function.Injective (toQuandleProfiniteCompletion Q) ↔ IsResiduallyFiniteQuandle Q := by
  constructor
  · intro hinj q r hne
    have hne' : toQuandleProfiniteCompletion Q q ≠ toQuandleProfiniteCompletion Q r :=
      fun h ↦ hne (hinj h)
    have hex : ∃ c : FiniteCongruence Q,
        toQuandleProfiniteCompletion Q q c ≠ toQuandleProfiniteCompletion Q r c := by
      by_contra hall; push Not at hall; exact hne' (QuandleInverseSystem.Limit.ext hall)
    obtain ⟨c, hc⟩ := hex
    exact ⟨Quotient c.1, inferInstance, inferInstance, Shelf.quotientMk c.1, hc⟩
  · intro hrf q r h; by_contra hne
    obtain ⟨Q', _, _, f, hfq⟩ := hrf hne
    have hfin : Finite (Quotient (Setoid.ker f)) :=
      Finite.of_equiv f.rackRange (ShelfHom.quotientKerEquivRackRange f).toEquiv.symm
    let c : FiniteCongruence Q := ⟨Setoid.ker f, inferInstance, hfin⟩
    exact hfq (Quotient.exact (congrArg (fun z : QuandleProfiniteCompletion Q ↦ z c) h))

/-! ### Remark 3.8: Surjective Inverse Systems and Kurosh--Bourbaki Projection Surjectivity -/

namespace QuandleInverseSystem
section Surjective
variable {Λ : Type u} [PartialOrder Λ] (D : QuandleInverseSystem.{u, v} Λ)

/-- An inverse system of quandles is surjective if every transition map `D.map h` is surjective. -/
def IsSurjective : Prop := ∀ ⦃α β : Λ⦄ (h : α ≤ β), Function.Surjective (D.map h)
/-- Explicit unfolding of `QuandleInverseSystem.IsSurjective`. -/
@[simp, grind =] theorem isSurjective_iff :
    D.IsSurjective ↔ ∀ ⦃α β : Λ⦄ (h : α ≤ β), Function.Surjective (D.map h) := Iff.rfl

/-- Associated surjective inverse system with components `(D.proj α).rackRange`. -/
def imageSystem : QuandleInverseSystem.{u, v} Λ where
  obj α := (D.proj α).rackRange
  map {α β} h :=
    { toFun := fun y ↦ ⟨D.map h y.1, by
        obtain ⟨q, hq⟩ := (D.proj β).mem_rackRange.mp y.2
        exact (D.proj α).mem_rackRange.mpr ⟨q, by rw [← hq, D.map_proj h]⟩⟩
      map_act' := by intro x y; ext; exact (D.map h).map_act }
  map_refl α := by ext y; exact D.map_refl_apply α y.1
  map_trans {_ _ _} hαβ hβδ := by ext y; exact D.map_trans_apply hαβ hβδ y.1

/-- When every `D.obj α` is finite, every component of `D.imageSystem` is finite. -/
instance instFiniteImageSystemObj [∀ α, Finite (D.obj α)] (α : Λ) :
    Finite (D.imageSystem.obj α) := Subtype.finite

/-- Every transition map of `D.imageSystem` is surjective. -/
theorem isSurjective_imageSystem : D.imageSystem.IsSurjective := by
  rintro α β h ⟨x, hx⟩; obtain ⟨q, rfl⟩ := (D.proj α).mem_rackRange.mp hx
  exact ⟨⟨D.proj β q, (D.proj β).mem_rackRange.mpr ⟨q, rfl⟩⟩, Subtype.ext (D.map_proj h q)⟩

/-- Canonical topological quandle isomorphism between `D.Limit` and `D.imageSystem.Limit`. -/
def topQuandleEquivImageSystem : TopQuandleEquiv D.Limit D.imageSystem.Limit :=
  let cTo : ∀ α : Λ, D.Limit →◃ D.imageSystem.obj α := fun α ↦ (D.proj α).rackRangeRestrict
  let hcTo : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (D.imageSystem.map h).comp (cTo β) = cTo α :=
    fun _ _ h ↦ by ext q; exact Subtype.ext (D.map_proj h q)
  let cInv : ∀ α : Λ, D.imageSystem.Limit →◃ D.obj α :=
    fun α ↦ ((D.proj α).rackRange.subtype).comp (D.imageSystem.proj α)
  let hcInv : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (D.map h).comp (cInv β) = cInv α :=
    fun _ _ h ↦ by ext s; exact congrArg Subtype.val (D.imageSystem.map_proj h s)
  { toFun := D.imageSystem.lift cTo hcTo
    invFun := D.lift cInv hcInv
    left_inv := fun q ↦ by ext α; rfl
    right_inv := fun s ↦ by ext α; rfl
    map_act' := (D.imageSystem.lift cTo hcTo).map_act
    continuous_toFun := (D.imageSystem.continuous_lift_iff cTo hcTo).mpr fun α ↦ by
      let _ : TopologicalSpace (D.imageSystem.obj α) := ⊥
      refine continuous_def.mpr fun U _ ↦ ?_
      have h_eq : cTo α ⁻¹' U = ⋃ y ∈ U, D.proj α ⁻¹' {(y : (D.proj α).rackRange).1} := by
        ext q; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
        exact ⟨fun hq ↦ ⟨cTo α q, hq, rfl⟩,
          fun ⟨y, hyU, hy⟩ ↦ by rwa [show cTo α q = y from Subtype.ext hy]⟩
      rw [h_eq]; exact isOpen_biUnion fun y _ ↦ D.isOpen_preimage_proj_singleton α y.1
    continuous_invFun := (D.continuous_lift_iff cInv hcInv).mpr fun α ↦ by
      let _ : TopologicalSpace (D.obj α) := ⊥
      let _ : TopologicalSpace (D.imageSystem.obj α) := ⊥
      have _ : DiscreteTopology (D.imageSystem.obj α) := ⟨rfl⟩
      exact (continuous_of_discreteTopology (f := fun y : D.imageSystem.obj α ↦ y.1)).comp
        (D.imageSystem.continuous_proj α) }

/-- Every projection `D.imageSystem.proj α` from `D.imageSystem.Limit` is surjective. -/
theorem surjective_proj_imageSystem (α : Λ) : Function.Surjective (D.imageSystem.proj α) := by
  intro y; obtain ⟨q, hq⟩ := (D.proj α).mem_rackRange.mp y.2
  refine ⟨D.topQuandleEquivImageSystem q, ?_⟩
  change (D.proj α).rackRangeRestrict q = y
  exact Subtype.ext hq

/-- Kurosh--Bourbaki surjectivity of projections for surjective finite quandle inverse systems. -/
theorem surjective_proj [IsDirected Λ (· ≤ ·)] [∀ α, Finite (D.obj α)]
    (hsurj : D.IsSurjective) (α : Λ) : Function.Surjective (D.proj α) := by
  intro x; classical
  let _ : ∀ β : Λ, TopologicalSpace (D.obj β) := fun _ ↦ ⊥
  have _ : ∀ β : Λ, DiscreteTopology (D.obj β) := fun _ ↦ ⟨rfl⟩
  have hne_obj : ∀ β : Λ, Nonempty (D.obj β) := fun β ↦ by
    obtain ⟨δ, hαδ, hβδ⟩ := exists_ge_ge α β; obtain ⟨w, _⟩ := hsurj hαδ x; exact ⟨D.map hβδ w⟩
  let I := { γ : Λ // α ≤ γ }; have _ : Nonempty I := ⟨⟨α, le_refl α⟩⟩
  let K : I → Set (∀ β : Λ, D.obj β) := fun i ↦
    { q | q α = x ∧ ∀ ⦃β₁ β₂ : Λ⦄ (h : β₁ ≤ β₂), β₂ ≤ i.1 → q β₁ = D.map h (q β₂) }
  have hK_dir : Directed (· ⊇ ·) K := by
    rintro ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩; obtain ⟨γ₃, h₁₃, h₂₃⟩ := exists_ge_ge γ₁ γ₂
    exact ⟨⟨γ₃, h₁.trans h₁₃⟩,
      fun _ ⟨hqα, hq⟩ ↦ ⟨hqα, fun _ _ h hβ₂ ↦ hq h (hβ₂.trans h₁₃)⟩,
      fun _ ⟨hqα, hq⟩ ↦ ⟨hqα, fun _ _ h hβ₂ ↦ hq h (hβ₂.trans h₂₃)⟩⟩
  have hK_ne : ∀ i : I, (K i).Nonempty := by
    rintro ⟨γ, hαγ⟩; obtain ⟨z, hz⟩ := hsurj hαγ x
    refine ⟨fun β ↦ if hβγ : β ≤ γ then D.map hβγ z else (hne_obj β).some,
      by simp only [hαγ, ↓reduceDIte, hz], fun β₁ β₂ h hβ₂ ↦ ?_⟩
    have hβ₁ : β₁ ≤ γ := h.trans hβ₂; simp only [hβ₁, hβ₂, ↓reduceDIte, D.map_trans_apply]
  have hK_closed : ∀ i : I, IsClosed (K i) := fun i ↦ by
    have h_eq : K i = { q : ∀ β : Λ, D.obj β | q α = x } ∩
        ⋂ (β₁ : Λ) (β₂ : Λ) (h : β₁ ≤ β₂) (_ : β₂ ≤ i.1),
          { q : ∀ β : Λ, D.obj β | q β₁ = D.map h (q β₂) } := by ext q; simp [K]
    rw [h_eq]; refine (isClosed_eq (continuous_apply α) continuous_const).inter ?_
    refine isClosed_iInter fun β₁ ↦ isClosed_iInter fun β₂ ↦
      isClosed_iInter fun h ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq (continuous_apply β₁)
      (continuous_of_discreteTopology.comp (continuous_apply β₂))
  obtain ⟨q, hq⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hK_dir hK_ne
      (fun i ↦ (hK_closed i).isCompact) hK_closed
  rw [Set.mem_iInter] at hq; refine ⟨⟨q, fun β₁ β₂ h ↦ ?_⟩, (hq ⟨α, le_refl α⟩).1⟩
  obtain ⟨γ, hαγ, hβ₂γ⟩ := exists_ge_ge α β₂; exact (hq ⟨γ, hαγ⟩).2 h hβ₂γ

end Surjective
end QuandleInverseSystem

/-- Every profinite quandle is isomorphic via `TopQuandleEquiv` to the inverse limit of a
surjective inverse system of finite quandles with surjective projections. -/
theorem IsProfiniteQuandle.exists_surjective_limit_equiv (Q : Type u) [Quandle Q]
    [TopologicalSpace Q] [h : IsProfiniteQuandle Q] :
    ∃ (Λ : Type u) (_ : PartialOrder Λ) (_ : IsDirected Λ (· ≤ ·)) (_ : Nonempty Λ)
      (D : QuandleInverseSystem.{u, u} Λ) (_ : ∀ α, Finite (D.obj α)),
      D.IsSurjective ∧ (∀ α, Function.Surjective (D.proj α)) ∧
        Nonempty (TopQuandleEquiv Q D.Limit) := by
  obtain ⟨Λ, instPO, instDir, instNe, D₀, instFin, ⟨e₀⟩⟩ := h.exists_limit_equiv
  exact ⟨Λ, instPO, instDir, instNe, D₀.imageSystem, inferInstance, D₀.isSurjective_imageSystem,
    D₀.surjective_proj_imageSystem, ⟨e₀.trans D₀.topQuandleEquivImageSystem⟩⟩

/-! ### Section 3.1 (cont.): Inverse Systems of Groups and `IsProfiniteGroup` -/

/-- An inverse system of groups over `Λ`, with components `obj α` and maps `obj β →* obj α`. -/
structure GroupInverseSystem (Λ : Type u) [PartialOrder Λ] : Type (max u (v + 1)) where
  /-- Component group at index `α : Λ`. -/
  obj : Λ → Type v
  /-- Group structure on each component `obj α`. -/
  [instGroup : ∀ α, Group (obj α)]
  /-- Transition group homomorphism `obj β →* obj α` for `α ≤ β`. -/
  map : ∀ ⦃α β : Λ⦄, α ≤ β → (obj β →* obj α)
  /-- Transition map along `le_refl α` is `MonoidHom.id (obj α)`. -/
  map_refl : ∀ α : Λ, map (le_refl α) = MonoidHom.id (obj α)
  /-- Contravariant functoriality `(map hαβ).comp (map hβδ) = map (hαβ.trans hβδ)`. -/
  map_trans : ∀ ⦃α β δ : Λ⦄ (hαβ : α ≤ β) (hβδ : β ≤ δ),
    (map hαβ).comp (map hβδ) = map (hαβ.trans hβδ)

attribute [scoped instance] GroupInverseSystem.instGroup

namespace GroupInverseSystem
variable {Λ : Type u} [PartialOrder Λ] (S : GroupInverseSystem.{u, v} Λ)

/-- Pointwise evaluation of `S.map (le_refl α)` is the identity. -/
@[simp, grind =] theorem map_refl_apply (α : Λ) (g : S.obj α) : S.map (le_refl α) g = g := by
  rw [S.map_refl, MonoidHom.id_apply]
/-- Pointwise contravariant composition of transition group homomorphisms. -/
@[simp, grind =] theorem map_trans_apply ⦃α β δ : Λ⦄ (hαβ : α ≤ β) (hβδ : β ≤ δ) (g : S.obj δ) :
    S.map hαβ (S.map hβδ g) = S.map (hαβ.trans hβδ) g := by
  rw [← S.map_trans hαβ hβδ, MonoidHom.comp_apply]

/-- Subgroup of compatible threads `{ g : ∀ α, S.obj α | ∀ α ≤ β, g α = S.map h (g β) }`. -/
def limitSubgroup : Subgroup (∀ α : Λ, S.obj α) where
  carrier := { g | ∀ ⦃α β : Λ⦄ (h : α ≤ β), g α = S.map h (g β) }
  one_mem' _ _ h := (S.map h).map_one.symm
  mul_mem' {g₁ g₂} hg₁ hg₂ α β h := by
    change g₁ α * g₂ α = S.map h (g₁ β * g₂ β); rw [(S.map h).map_mul, ← hg₁ h, ← hg₂ h]
  inv_mem' {g} hg α β h := by
    change (g α)⁻¹ = S.map h (g β)⁻¹; rw [(S.map h).map_inv, ← hg h]

/-- The inverse limit of an inverse system of groups `S`. -/
def Limit : Type (max u v) :=
  { g : ∀ α : Λ, S.obj α // ∀ ⦃α β : Λ⦄ (h : α ≤ β), g α = S.map h (g β) }

/-- Function coercion evaluating `g : S.Limit` at `α : Λ`. -/
instance instCoeFunLimit : CoeFun S.Limit (fun _ ↦ ∀ α : Λ, S.obj α) := ⟨Subtype.val⟩
/-- Compatibility identity `g α = S.map h (g β)` for `g : S.Limit`. -/
theorem prop (g : S.Limit) ⦃α β : Λ⦄ (h : α ≤ β) : g α = S.map h (g β) := g.2 h
/-- Transition map applied to a coordinate of `g : S.Limit` recovers the lower coordinate. -/
@[simp, grind =] theorem map_limit_apply {S : GroupInverseSystem.{u, v} Λ} ⦃α β : Λ⦄
    (h : α ≤ β) (g : S.Limit) : S.map h (g β) = g α := (g.2 h).symm
/-- Two elements of `S.Limit` are equal iff they agree at every coordinate `α : Λ`. -/
@[ext] theorem Limit.ext {S : GroupInverseSystem.{u, v} Λ} {g h : S.Limit}
    (heq : ∀ α : Λ, g α = h α) : g = h := Subtype.ext (funext heq)
/-- Coordinatewise group structure on `S.Limit`. -/
instance instGroupLimit : Group S.Limit := inferInstanceAs (Group S.limitSubgroup)
/-- Coordinate evaluation of `1 : S.Limit`. -/
theorem one_apply {S : GroupInverseSystem.{u, v} Λ} (α : Λ) : (1 : S.Limit) α = 1 := rfl
/-- Coordinate evaluation of `g₁ * g₂` in `S.Limit`. -/
@[simp, grind =] theorem mul_apply {S : GroupInverseSystem.{u, v} Λ} (g₁ g₂ : S.Limit) (α : Λ) :
    (g₁ * g₂) α = g₁ α * g₂ α := rfl
/-- Coordinate evaluation of `g⁻¹` in `S.Limit`. -/
@[simp, grind =] theorem inv_apply {S : GroupInverseSystem.{u, v} Λ} (g : S.Limit) (α : Λ) :
    g⁻¹ α = (g α)⁻¹ := rfl
/-- Coordinate evaluation of `g₁ / g₂` in `S.Limit`. -/
@[simp, grind =] theorem div_apply {S : GroupInverseSystem.{u, v} Λ} (g₁ g₂ : S.Limit) (α : Λ) :
    (g₁ / g₂) α = g₁ α / g₂ α := rfl

/-- Canonical projection group homomorphism `S.Limit →* S.obj α`. -/
def proj (α : Λ) : S.Limit →* S.obj α := ⟨⟨fun g ↦ g α, rfl⟩, fun _ _ ↦ rfl⟩
/-- Evaluation of `S.proj α` on `g : S.Limit`. -/
@[grind =] theorem proj_apply (α : Λ) (g : S.Limit) : S.proj α g = g α := rfl
/-- Compatibility of group projections with transition maps. -/
@[simp, grind =] theorem map_comp_proj ⦃α β : Λ⦄ (h : α ≤ β) :
    (S.map h).comp (S.proj β) = S.proj α := by ext g; exact (g.2 h).symm
/-- Pointwise compatibility `S.map h (S.proj β g) = S.proj α g`. -/
@[simp, grind =] theorem map_proj ⦃α β : Λ⦄ (h : α ≤ β) (g : S.Limit) :
    S.map h (S.proj β g) = S.proj α g := (g.2 h).symm

/-- Universal cone lift `H →* S.Limit` from a compatible family `f α : H →* S.obj α`. -/
def liftHom {H : Type w} [Group H] (f : ∀ α : Λ, H →* S.obj α)
    (hf : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (S.map h).comp (f β) = f α) : H →* S.Limit where
  toFun x := ⟨fun α ↦ f α x, fun _ _ h ↦ (DFunLike.congr_fun (hf h) x).symm⟩
  map_one' := Limit.ext fun α ↦ (f α).map_one
  map_mul' x y := Limit.ext fun α ↦ (f α).map_mul x y

/-- Coordinate evaluation of `S.liftHom f hf x` at `α : Λ`. -/
@[simp, grind =] theorem liftHom_apply {H : Type w} [Group H] (f : ∀ α : Λ, H →* S.obj α)
    (hf : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (S.map h).comp (f β) = f α) (x : H) (α : Λ) :
    S.liftHom f hf x α = f α x := rfl
/-- Composing `S.proj α` with `S.liftHom f hf` recovers `f α`. -/
@[simp, grind =] theorem proj_comp_liftHom {H : Type w} [Group H] (f : ∀ α : Λ, H →* S.obj α)
    (hf : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (S.map h).comp (f β) = f α) (α : Λ) :
    (S.proj α).comp (S.liftHom f hf) = f α := by ext x; rfl
/-- Pointwise evaluation `S.proj α (S.liftHom f hf x) = f α x`. -/
@[simp, grind =] theorem proj_liftHom {H : Type w} [Group H] (f : ∀ α : Λ, H →* S.obj α)
    (hf : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (S.map h).comp (f β) = f α) (α : Λ) (x : H) :
    S.proj α (S.liftHom f hf x) = f α x := rfl
/-- Uniqueness of the group cone lift `H →* S.Limit`. -/
theorem liftHom_unique {H : Type w} [Group H] (f : ∀ α : Λ, H →* S.obj α)
    (hf : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (S.map h).comp (f β) = f α) {Ψ : H →* S.Limit}
    (hΨ : ∀ α : Λ, (S.proj α).comp Ψ = f α) : Ψ = S.liftHom f hf := by
  ext x α; exact DFunLike.congr_fun (hΨ α) x
/-- Universal property of `S.Limit` in the category of groups. -/
theorem existsUnique_liftHom {H : Type w} [Group H] (f : ∀ α : Λ, H →* S.obj α)
    (hf : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (S.map h).comp (f β) = f α) :
    ∃! Ψ : H →* S.Limit, ∀ α : Λ, (S.proj α).comp Ψ = f α :=
  ⟨S.liftHom f hf, S.proj_comp_liftHom f hf, fun _ hΨ ↦ S.liftHom_unique f hf hΨ⟩

/-- Canonical subspace topology on `S.Limit` induced from the product of discrete topologies `⊥`. -/
instance instTopologicalSpaceLimit : TopologicalSpace S.Limit :=
  TopologicalSpace.induced Subtype.val (@Pi.topologicalSpace Λ S.obj (fun _ ↦ ⊥))

/-- Closedness of the compatible-thread locus of `S` in `∀ α, S.obj α`. -/
theorem isClosed_limit_range :
    @IsClosed (∀ α : Λ, S.obj α) (@Pi.topologicalSpace Λ S.obj (fun _ ↦ ⊥))
      { g : ∀ α : Λ, S.obj α | ∀ ⦃α β : Λ⦄ (h : α ≤ β), g α = S.map h (g β) } := by
  let _ : ∀ α : Λ, TopologicalSpace (S.obj α) := fun _ ↦ ⊥
  have _ : ∀ α : Λ, DiscreteTopology (S.obj α) := fun _ ↦ ⟨rfl⟩
  have h_eq : { g : ∀ α : Λ, S.obj α | ∀ ⦃α β : Λ⦄ (h : α ≤ β), g α = S.map h (g β) } =
      ⋂ (α : Λ) (β : Λ) (h : α ≤ β), { g : ∀ γ : Λ, S.obj γ | g α = S.map h (g β) } := by
    ext g; simp
  rw [h_eq]; refine isClosed_iInter fun α ↦ isClosed_iInter fun β ↦ isClosed_iInter fun h ↦ ?_
  exact isClosed_eq (continuous_apply α) (continuous_of_discreteTopology.comp (continuous_apply β))

/-- Projection `S.proj α : S.Limit →* S.obj α` is continuous into the discrete topology `⊥`. -/
theorem continuous_proj (α : Λ) :
    @Continuous S.Limit (S.obj α) inferInstance ⊥ (S.proj α) := by
  let _ : ∀ β : Λ, TopologicalSpace (S.obj β) := fun _ ↦ ⊥
  exact (continuous_apply α).comp continuous_induced_dom

/-- `S.Limit` is a topological group under its induced product-of-discretes topology. -/
instance instIsTopologicalGroupLimit : IsTopologicalGroup S.Limit where
  continuous_mul := by
    let _ : ∀ α : Λ, TopologicalSpace (S.obj α) := fun _ ↦ ⊥
    have _ : ∀ α : Λ, DiscreteTopology (S.obj α) := fun _ ↦ ⟨rfl⟩
    rw [continuous_induced_rng, continuous_pi_iff]; intro α
    exact (continuous_of_discreteTopology (f := fun p : S.obj α × S.obj α ↦ p.1 * p.2)).comp
      (((S.continuous_proj α).comp continuous_fst).prodMk
        ((S.continuous_proj α).comp continuous_snd))
  continuous_inv := by
    let _ : ∀ α : Λ, TopologicalSpace (S.obj α) := fun _ ↦ ⊥
    have _ : ∀ α : Λ, DiscreteTopology (S.obj α) := fun _ ↦ ⟨rfl⟩
    rw [continuous_induced_rng, continuous_pi_iff]; intro α
    exact (continuous_of_discreteTopology (f := Inv.inv)).comp (S.continuous_proj α)

/-- `S.Limit` is Hausdorff under its induced product-of-discretes topology. -/
instance instT2SpaceLimit : T2Space S.Limit := by
  let _ : ∀ α : Λ, TopologicalSpace (S.obj α) := fun _ ↦ ⊥
  have _ : ∀ α : Λ, DiscreteTopology (S.obj α) := fun _ ↦ ⟨rfl⟩
  exact T2Space.of_injective_continuous Subtype.val_injective continuous_induced_dom

/-- `S.Limit` is totally disconnected under its induced product-of-discretes topology. -/
instance instTotallyDisconnectedSpaceLimit : TotallyDisconnectedSpace S.Limit := by
  let _ : ∀ α : Λ, TopologicalSpace (S.obj α) := fun _ ↦ ⊥
  have _ : ∀ α : Λ, DiscreteTopology (S.obj α) := fun _ ↦ ⟨rfl⟩
  exact Subtype.totallyDisconnectedSpace

/-- When all component groups `S.obj α` are finite, `S.Limit` is compact. -/
instance instCompactSpaceLimit [∀ α, Finite (S.obj α)] : CompactSpace S.Limit := by
  let _ : ∀ α : Λ, TopologicalSpace (S.obj α) := fun _ ↦ ⊥
  have _ : ∀ α : Λ, DiscreteTopology (S.obj α) := fun _ ↦ ⟨rfl⟩
  exact isCompact_iff_compactSpace.mp S.isClosed_limit_range.isCompact

/-- Fiber `S.proj α ⁻¹' {x}` of a group projection over a singleton is open in `S.Limit`. -/
theorem isOpen_preimage_proj_singleton (α : Λ) (x : S.obj α) : IsOpen (S.proj α ⁻¹' {x}) := by
  let _ : TopologicalSpace (S.obj α) := ⊥; have _ : DiscreteTopology (S.obj α) := ⟨rfl⟩
  exact (isOpen_discrete {x}).preimage (S.continuous_proj α)
/-- Fiber `S.proj α ⁻¹' {x}` of a group projection over a singleton is closed in `S.Limit`. -/
theorem isClosed_preimage_proj_singleton (α : Λ) (x : S.obj α) : IsClosed (S.proj α ⁻¹' {x}) := by
  let _ : TopologicalSpace (S.obj α) := ⊥; have _ : DiscreteTopology (S.obj α) := ⟨rfl⟩
  exact (isClosed_discrete {x}).preimage (S.continuous_proj α)
/-- Continuity criterion for the group cone lift `S.liftHom f hf`. -/
theorem continuous_liftHom_iff {H : Type w} [Group H] [TopologicalSpace H]
    (f : ∀ α : Λ, H →* S.obj α) (hf : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (S.map h).comp (f β) = f α) :
    Continuous (S.liftHom f hf) ↔ ∀ α : Λ, @Continuous H (S.obj α) inferInstance ⊥ (f α) := by
  let _ : ∀ α : Λ, TopologicalSpace (S.obj α) := fun _ ↦ ⊥
  rw [continuous_induced_rng, continuous_pi_iff]; rfl

/-- Slim basis `{ S.proj α ⁻¹' {x} | α : Λ, x : S.obj α }` on `S.Limit`. -/
def slimBasis : Set (Set S.Limit) := { U | ∃ (α : Λ) (x : S.obj α), U = S.proj α ⁻¹' {x} }
/-- Membership characterization for `S.slimBasis`. -/
@[simp, grind =] theorem mem_slimBasis {U : Set S.Limit} :
    U ∈ S.slimBasis ↔ ∃ (α : Λ) (x : S.obj α), U = S.proj α ⁻¹' {x} := Iff.rfl

/-- Over a nonempty directed poset `Λ`, `S.slimBasis` forms a topological basis for `S.Limit`. -/
theorem isTopologicalBasis_slimBasis [IsDirected Λ (· ≤ ·)] [Nonempty Λ] :
    TopologicalSpace.IsTopologicalBasis S.slimBasis := by
  let _ : ∀ α : Λ, TopologicalSpace (S.obj α) := fun _ ↦ ⊥
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro U ⟨α, x, rfl⟩; exact S.isOpen_preimage_proj_singleton α x
  · intro g U hgU hU
    rw [isOpen_induced_iff] at hU; rcases hU with ⟨V, hV, rfl⟩
    rcases isOpen_pi_iff.mp hV g.1 hgU with ⟨I, t, ht₁, ht₂⟩
    obtain ⟨γ, hγ⟩ := I.exists_le
    refine ⟨S.proj γ ⁻¹' {g γ}, ⟨γ, g γ, rfl⟩, rfl, fun s hs ↦ ht₂ fun α hα ↦ ?_⟩
    change s α ∈ t α
    have h_eq : s α = g α := by
      rw [s.2 (hγ α hα), g.2 (hγ α hα)]; exact congrArg (S.map (hγ α hα)) hs
    rw [h_eq]; exact (ht₁ α hα).2

/-- An inverse system of groups is surjective if every `S.map h` is surjective. -/
def IsSurjective : Prop := ∀ ⦃α β : Λ⦄ (h : α ≤ β), Function.Surjective (S.map h)

/-- Kurosh--Bourbaki surjectivity of projections for surjective finite group inverse systems. -/
theorem surjective_proj [IsDirected Λ (· ≤ ·)] [∀ α, Finite (S.obj α)]
    (hsurj : S.IsSurjective) (α : Λ) : Function.Surjective (S.proj α) := by
  intro x; classical
  let _ : ∀ β : Λ, TopologicalSpace (S.obj β) := fun _ ↦ ⊥
  have _ : ∀ β : Λ, DiscreteTopology (S.obj β) := fun _ ↦ ⟨rfl⟩
  let I := { γ : Λ // α ≤ γ }; have _ : Nonempty I := ⟨⟨α, le_refl α⟩⟩
  let K : I → Set (∀ β : Λ, S.obj β) := fun i ↦
    { g | g α = x ∧ ∀ ⦃β₁ β₂ : Λ⦄ (h : β₁ ≤ β₂), β₂ ≤ i.1 → g β₁ = S.map h (g β₂) }
  have hK_dir : Directed (· ⊇ ·) K := by
    rintro ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩; obtain ⟨γ₃, h₁₃, h₂₃⟩ := exists_ge_ge γ₁ γ₂
    exact ⟨⟨γ₃, h₁.trans h₁₃⟩,
      fun _ ⟨hgα, hg⟩ ↦ ⟨hgα, fun _ _ h hβ₂ ↦ hg h (hβ₂.trans h₁₃)⟩,
      fun _ ⟨hgα, hg⟩ ↦ ⟨hgα, fun _ _ h hβ₂ ↦ hg h (hβ₂.trans h₂₃)⟩⟩
  have hK_ne : ∀ i : I, (K i).Nonempty := by
    rintro ⟨γ, hαγ⟩; obtain ⟨z, hz⟩ := hsurj hαγ x
    refine ⟨fun β ↦ if hβγ : β ≤ γ then S.map hβγ z else 1,
      by simp only [hαγ, ↓reduceDIte, hz], fun β₁ β₂ h hβ₂ ↦ ?_⟩
    have hβ₁ : β₁ ≤ γ := h.trans hβ₂; simp only [hβ₁, hβ₂, ↓reduceDIte, S.map_trans_apply]
  have hK_closed : ∀ i : I, IsClosed (K i) := fun i ↦ by
    have h_eq : K i = { g : ∀ β : Λ, S.obj β | g α = x } ∩
        ⋂ (β₁ : Λ) (β₂ : Λ) (h : β₁ ≤ β₂) (_ : β₂ ≤ i.1),
          { g : ∀ β : Λ, S.obj β | g β₁ = S.map h (g β₂) } := by ext g; simp [K]
    rw [h_eq]; refine (isClosed_eq (continuous_apply α) continuous_const).inter ?_
    refine isClosed_iInter fun β₁ ↦ isClosed_iInter fun β₂ ↦
      isClosed_iInter fun h ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq (continuous_apply β₁)
      (continuous_of_discreteTopology.comp (continuous_apply β₂))
  obtain ⟨g, hg⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hK_dir hK_ne
      (fun i ↦ (hK_closed i).isCompact) hK_closed
  rw [Set.mem_iInter] at hg; refine ⟨⟨g, fun β₁ β₂ h ↦ ?_⟩, (hg ⟨α, le_refl α⟩).1⟩
  obtain ⟨γ, hαγ, hβ₂γ⟩ := exists_ge_ge α β₂; exact (hg ⟨γ, hαγ⟩).2 h hβ₂γ

end GroupInverseSystem

/-- A topological group `G` is profinite if it is isomorphic via `≃ₜ*` to the inverse limit of an
inverse system of finite groups over a nonempty directed poset. -/
class IsProfiniteGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop where
  /-- Existence of a nonempty directed poset, finite group system `S`, and `G ≃ₜ* S.Limit`. -/
  exists_limit_equiv :
    ∃ (Λ : Type u) (_ : PartialOrder Λ) (_ : IsDirected Λ (· ≤ ·)) (_ : Nonempty Λ)
      (S : GroupInverseSystem.{u, u} Λ) (_ : ∀ α, Finite (S.obj α)),
      Nonempty (G ≃ₜ* S.Limit)

/-- Inverse limit of finite groups over a nonempty directed poset is profinite. -/
instance GroupInverseSystem.isProfiniteGroup_limit {Λ : Type u} [PartialOrder Λ]
    [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (S : GroupInverseSystem.{u, u} Λ)
    [∀ α, Finite (S.obj α)] : IsProfiniteGroup S.Limit :=
  ⟨⟨Λ, inferInstance, inferInstance, inferInstance, S, inferInstance,
    ⟨ContinuousMulEquiv.refl S.Limit⟩⟩⟩

namespace IsProfiniteGroup
variable {G : Type u} [Group G] [TopologicalSpace G]
/-- Every profinite group is a topological group. -/
theorem isTopologicalGroup [h : IsProfiniteGroup G] : IsTopologicalGroup G := by
  obtain ⟨_, _, _, _, _, _, ⟨e⟩⟩ := h.exists_limit_equiv
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · have h_eq : (fun p : G × G ↦ p.1 * p.2) = fun p ↦ e.symm (e p.1 * e p.2) := by
      ext ⟨x, y⟩; rw [← map_mul, e.symm_apply_apply]
    rw [h_eq]; exact e.symm.continuous.comp
      ((e.continuous.comp continuous_fst).mul (e.continuous.comp continuous_snd))
  · have h_eq : (fun x : G ↦ x⁻¹) = fun x ↦ e.symm (e x)⁻¹ := by
      ext x; rw [← map_inv, e.symm_apply_apply]
    rw [h_eq]; exact e.symm.continuous.comp e.continuous.inv
/-- Every profinite group is compact. -/
theorem compactSpace [h : IsProfiniteGroup G] : CompactSpace G := by
  obtain ⟨_, _, _, _, _, _, ⟨e⟩⟩ := h.exists_limit_equiv; exact e.symm.toHomeomorph.compactSpace
/-- Every profinite group is Hausdorff. -/
theorem t2Space [h : IsProfiniteGroup G] : T2Space G := by
  obtain ⟨_, _, _, _, _, _, ⟨e⟩⟩ := h.exists_limit_equiv; exact e.symm.toHomeomorph.t2Space
/-- Every profinite group is totally disconnected. -/
theorem totallyDisconnectedSpace [h : IsProfiniteGroup G] : TotallyDisconnectedSpace G := by
  obtain ⟨_, _, _, _, _, _, ⟨e⟩⟩ := h.exists_limit_equiv
  exact e.symm.toHomeomorph.totallyDisconnectedSpace
end IsProfiniteGroup

/-- Scoped topological group instance for profinite groups. -/
scoped instance instIsTopologicalGroupOfProfinite {G : Type u} [Group G] [TopologicalSpace G]
    [IsProfiniteGroup G] : IsTopologicalGroup G := IsProfiniteGroup.isTopologicalGroup

/-- Transport of `IsProfiniteGroup` along a topological group isomorphism `G₁ ≃ₜ* G₂`. -/
theorem ContinuousMulEquiv.isProfiniteGroup {G₁ G₂ : Type u} [Group G₁] [TopologicalSpace G₁]
    [Group G₂] [TopologicalSpace G₂] (e : G₁ ≃ₜ* G₂) [h : IsProfiniteGroup G₁] :
    IsProfiniteGroup G₂ :=
  ⟨by obtain ⟨Λ, instPO, instDir, instNe, S, instFin, ⟨e₁⟩⟩ := h.exists_limit_equiv
      exact ⟨Λ, instPO, instDir, instNe, S, instFin, ⟨e.symm.trans e₁⟩⟩⟩

/-- Wrapper equipping `OpenNormalSubgroup G` with the reverse-inclusion partial order. -/
private structure OpenNormalIndex (G : Type u) [Group G] [TopologicalSpace G] where
  /-- Underlying open normal subgroup. -/
  sub : OpenNormalSubgroup G

/-- Reverse-inclusion partial order on `OpenNormalIndex G`. -/
private instance instPartialOrderOpenNormalIndex {G : Type u} [Group G] [TopologicalSpace G] :
    PartialOrder (OpenNormalIndex G) where
  le α β := β.sub ≤ α.sub
  le_refl α := le_refl α.sub
  le_trans _ _ _ h₁₂ h₂₃ := h₂₃.trans h₁₂
  le_antisymm := fun ⟨_⟩ ⟨_⟩ h₁₂ h₂₁ ↦ congrArg OpenNormalIndex.mk (le_antisymm h₂₁ h₁₂)

/-- Equivalence between `IsProfiniteGroup G` and being a compact totally disconnected topological
group. -/
theorem isProfiniteGroup_iff (G : Type u) [Group G] [TopologicalSpace G] :
    IsProfiniteGroup G ↔ IsTopologicalGroup G ∧ CompactSpace G ∧ TotallyDisconnectedSpace G := by
  constructor
  · intro _
    exact ⟨inferInstance, IsProfiniteGroup.compactSpace,
      IsProfiniteGroup.totallyDisconnectedSpace⟩
  · rintro ⟨h_top, h_comp, h_tdisc⟩
    let P : ProfiniteGrp.{u} := @ProfiniteGrp.of G _ _ h_top h_comp h_tdisc
    let Λ : Type u := OpenNormalIndex P
    have hDir : IsDirected Λ (· ≤ ·) :=
      ⟨fun α β ↦ ⟨⟨α.sub ⊓ β.sub⟩,
        (show (⟨α.sub ⊓ β.sub⟩ : Λ).sub ≤ α.sub from inf_le_left),
        (show (⟨α.sub ⊓ β.sub⟩ : Λ).sub ≤ β.sub from inf_le_right)⟩⟩
    have hNe : Nonempty Λ := ⟨⟨{ toSubgroup := ⊤, isOpen' := isOpen_univ }⟩⟩
    let S : GroupInverseSystem.{u, u} Λ :=
      { obj := fun α ↦ P ⧸ α.sub.toSubgroup
        map := fun {_ _} h ↦ QuotientGroup.map _ _ (.id P) (by rw [Subgroup.comap_id]; exact h)
        map_refl := fun _ ↦ QuotientGroup.map_id _
        map_trans := fun {_ _ _} _ _ ↦ MonoidHom.ext fun x ↦
          QuotientGroup.induction_on x fun _ ↦ rfl }
    have hFin : ∀ α : Λ, Finite (S.obj α) := fun α ↦
      inferInstanceAs (Finite (((ProfiniteGrp.toFiniteQuotientFunctor P).obj α.sub :
        FiniteGrp.{u})))
    let fCone : ∀ α : Λ, ProfiniteGrp.limit (ProfiniteGrp.diagram P) →* S.obj α := fun α ↦
      ((ProfiniteGrp.limitCone (ProfiniteGrp.diagram P)).π.app α.sub).hom.toMonoidHom
    have hfCone : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (S.map h).comp (fCone β) = fCone α :=
      fun _ _ h ↦ MonoidHom.ext fun x ↦ x.2 (CategoryTheory.homOfLE (h : _ ≤ _))
    let φ : ProfiniteGrp.limit (ProfiniteGrp.diagram P) ≃* S.Limit :=
      { toFun := S.liftHom fCone hfCone
        invFun := fun g ↦ ⟨fun H ↦ g ⟨H⟩, fun _ _ π ↦ (g.2 (CategoryTheory.leOfHom π)).symm⟩
        left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
        right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
        map_mul' := (S.liftHom fCone hfCone).map_mul }
    have hφ_cont : Continuous φ :=
      (S.continuous_liftHom_iff fCone hfCone).mpr fun α ↦
        ((ProfiniteGrp.limitCone (ProfiniteGrp.diagram P)).π.app α.sub).hom.continuous_toFun
    let eLim : ProfiniteGrp.limit (ProfiniteGrp.diagram P) ≃ₜ* S.Limit :=
      { φ, Continuous.homeoOfEquivCompactToT2 (f := φ.toEquiv) hφ_cont with }
    exact ⟨⟨Λ, inferInstance, hDir, hNe, S, hFin,
      ⟨(ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor P).trans eLim⟩⟩⟩

/-! ### Additive Group Inverse Systems and `IsProfiniteAddGroup` -/

/-- An inverse system of additive groups over `Λ`, with maps `obj β →+ obj α` for `α ≤ β`. -/
structure AddGroupInverseSystem (Λ : Type u) [PartialOrder Λ] : Type (max u (v + 1)) where
  /-- Component additive group at index `α : Λ`. -/
  obj : Λ → Type v
  /-- Additive group structure on each component `obj α`. -/
  [instAddGroup : ∀ α, AddGroup (obj α)]
  /-- Transition additive group homomorphism `obj β →+ obj α` for `α ≤ β`. -/
  map : ∀ ⦃α β : Λ⦄, α ≤ β → (obj β →+ obj α)
  /-- Transition map along `le_refl α` is `AddMonoidHom.id (obj α)`. -/
  map_refl : ∀ α : Λ, map (le_refl α) = AddMonoidHom.id (obj α)
  /-- Contravariant functoriality `(map hαβ).comp (map hβδ) = map (hαβ.trans hβδ)`. -/
  map_trans : ∀ ⦃α β δ : Λ⦄ (hαβ : α ≤ β) (hβδ : β ≤ δ),
    (map hαβ).comp (map hβδ) = map (hαβ.trans hβδ)

attribute [scoped instance] AddGroupInverseSystem.instAddGroup

namespace AddGroupInverseSystem
variable {Λ : Type u} [PartialOrder Λ] (A : AddGroupInverseSystem.{u, v} Λ)

/-- Pointwise evaluation of `A.map (le_refl α)` is the identity. -/
@[simp, grind =] theorem map_refl_apply (α : Λ) (x : A.obj α) : A.map (le_refl α) x = x := by
  rw [A.map_refl, AddMonoidHom.id_apply]
/-- Pointwise contravariant composition of additive transition homomorphisms. -/
@[simp, grind =] theorem map_trans_apply ⦃α β δ : Λ⦄ (hαβ : α ≤ β) (hβδ : β ≤ δ) (x : A.obj δ) :
    A.map hαβ (A.map hβδ x) = A.map (hαβ.trans hβδ) x := by
  rw [← A.map_trans hαβ hβδ, AddMonoidHom.comp_apply]

/-- Additive subgroup of compatible threads in `∀ α : Λ, A.obj α`. -/
def limitAddSubgroup : AddSubgroup (∀ α : Λ, A.obj α) where
  carrier := { a | ∀ ⦃α β : Λ⦄ (h : α ≤ β), a α = A.map h (a β) }
  zero_mem' _ _ h := (A.map h).map_zero.symm
  add_mem' {a₁ a₂} ha₁ ha₂ α β h := by
    change a₁ α + a₂ α = A.map h (a₁ β + a₂ β); rw [(A.map h).map_add, ← ha₁ h, ← ha₂ h]
  neg_mem' {a} ha α β h := by
    change -a α = A.map h (-a β); rw [(A.map h).map_neg, ← ha h]

/-- The inverse limit of an inverse system of additive groups `A`. -/
def Limit : Type (max u v) :=
  { a : ∀ α : Λ, A.obj α // ∀ ⦃α β : Λ⦄ (h : α ≤ β), a α = A.map h (a β) }

/-- Function coercion evaluating `a : A.Limit` at `α : Λ`. -/
instance instCoeFunLimit : CoeFun A.Limit (fun _ ↦ ∀ α : Λ, A.obj α) := ⟨Subtype.val⟩
/-- Two elements of `A.Limit` are equal iff they agree at every coordinate `α : Λ`. -/
@[ext] theorem Limit.ext {A : AddGroupInverseSystem.{u, v} Λ} {a b : A.Limit}
    (heq : ∀ α : Λ, a α = b α) : a = b := Subtype.ext (funext heq)
/-- Coordinatewise additive group structure on `A.Limit`. -/
instance instAddGroupLimit : AddGroup A.Limit := inferInstanceAs (AddGroup A.limitAddSubgroup)
/-- Coordinate evaluation of `0 : A.Limit`. -/
theorem zero_apply {A : AddGroupInverseSystem.{u, v} Λ} (α : Λ) : (0 : A.Limit) α = 0 := rfl
/-- Coordinate evaluation of `a₁ + a₂` in `A.Limit`. -/
@[simp, grind =] theorem add_apply {A : AddGroupInverseSystem.{u, v} Λ} (a₁ a₂ : A.Limit) (α : Λ) :
    (a₁ + a₂) α = a₁ α + a₂ α := rfl
/-- Coordinate evaluation of `-a` in `A.Limit`. -/
@[simp, grind =] theorem neg_apply {A : AddGroupInverseSystem.{u, v} Λ} (a : A.Limit) (α : Λ) :
    (-a) α = -a α := rfl
/-- Coordinate evaluation of `a₁ - a₂` in `A.Limit`. -/
@[simp, grind =] theorem sub_apply {A : AddGroupInverseSystem.{u, v} Λ} (a₁ a₂ : A.Limit) (α : Λ) :
    (a₁ - a₂) α = a₁ α - a₂ α := rfl

/-- Canonical projection additive group homomorphism `A.Limit →+ A.obj α`. -/
def proj (α : Λ) : A.Limit →+ A.obj α := ⟨⟨fun a ↦ a α, rfl⟩, fun _ _ ↦ rfl⟩
/-- Compatibility of additive projections with transition maps. -/
@[simp, grind =] theorem map_comp_proj ⦃α β : Λ⦄ (h : α ≤ β) :
    (A.map h).comp (A.proj β) = A.proj α := by ext a; exact (a.2 h).symm
/-- Pointwise compatibility `A.map h (A.proj β a) = A.proj α a`. -/
@[simp, grind =] theorem map_proj ⦃α β : Λ⦄ (h : α ≤ β) (a : A.Limit) :
    A.map h (A.proj β a) = A.proj α a := (a.2 h).symm

/-- Universal cone lift `H →+ A.Limit` for additive groups. -/
def liftHom {H : Type w} [AddGroup H] (f : ∀ α : Λ, H →+ A.obj α)
    (hf : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (A.map h).comp (f β) = f α) : H →+ A.Limit where
  toFun x := ⟨fun α ↦ f α x, fun _ _ h ↦ (DFunLike.congr_fun (hf h) x).symm⟩
  map_zero' := Limit.ext fun α ↦ (f α).map_zero
  map_add' x y := Limit.ext fun α ↦ (f α).map_add x y

/-- Composing `A.proj α` with `A.liftHom f hf` recovers `f α`. -/
@[simp, grind =] theorem proj_comp_liftHom {H : Type w} [AddGroup H] (f : ∀ α : Λ, H →+ A.obj α)
    (hf : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (A.map h).comp (f β) = f α) (α : Λ) :
    (A.proj α).comp (A.liftHom f hf) = f α := by ext x; rfl

/-- Canonical subspace topology on `A.Limit` induced from the product of discrete topologies `⊥`. -/
instance instTopologicalSpaceLimit : TopologicalSpace A.Limit :=
  TopologicalSpace.induced Subtype.val (@Pi.topologicalSpace Λ A.obj (fun _ ↦ ⊥))
/-- Projection `A.proj α : A.Limit →+ A.obj α` is continuous into the discrete topology `⊥`. -/
theorem continuous_proj (α : Λ) :
    @Continuous A.Limit (A.obj α) inferInstance ⊥ (A.proj α) := by
  let _ : ∀ β : Λ, TopologicalSpace (A.obj β) := fun _ ↦ ⊥
  exact (continuous_apply α).comp continuous_induced_dom
/-- Continuity criterion for the additive group cone lift `A.liftHom f hf`. -/
theorem continuous_liftHom_iff {H : Type w} [AddGroup H] [TopologicalSpace H]
    (f : ∀ α : Λ, H →+ A.obj α) (hf : ∀ ⦃α β : Λ⦄ (h : α ≤ β), (A.map h).comp (f β) = f α) :
    Continuous (A.liftHom f hf) ↔ ∀ α : Λ, @Continuous H (A.obj α) inferInstance ⊥ (f α) := by
  let _ : ∀ α : Λ, TopologicalSpace (A.obj α) := fun _ ↦ ⊥
  rw [continuous_induced_rng, continuous_pi_iff]; rfl

/-- Associated multiplicative group inverse system obtained via `Multiplicative`. -/
def toMultiplicative (A : AddGroupInverseSystem.{u, v} Λ) : GroupInverseSystem.{u, v} Λ where
  obj α := Multiplicative (A.obj α)
  map {_ _} h := AddMonoidHom.toMultiplicative (A.map h)
  map_refl α := MonoidHom.ext fun x ↦
    congrArg Multiplicative.ofAdd (A.map_refl_apply α (Multiplicative.toAdd x))
  map_trans {_ _ _} hαβ hβδ := MonoidHom.ext fun x ↦
    congrArg Multiplicative.ofAdd (A.map_trans_apply hαβ hβδ (Multiplicative.toAdd x))

/-- Canonical topological group isomorphism between `Multiplicative A.Limit` and
`A.toMultiplicative.Limit`. -/
def limitToMultiplicativeEquiv (A : AddGroupInverseSystem.{u, v} Λ) :
    Multiplicative A.Limit ≃ₜ* A.toMultiplicative.Limit where
  toFun x := ⟨fun α ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x) α),
    fun _ _ h ↦ congrArg Multiplicative.ofAdd ((Multiplicative.toAdd x).2 h)⟩
  invFun y := Multiplicative.ofAdd ⟨fun α ↦ Multiplicative.toAdd (y α),
    fun _ _ h ↦ congrArg Multiplicative.toAdd (y.2 h)⟩
  left_inv _ := Limit.ext fun _ ↦ rfl
  right_inv _ := GroupInverseSystem.Limit.ext fun _ ↦ rfl
  map_mul' _ _ := GroupInverseSystem.Limit.ext fun _ ↦ rfl
  continuous_toFun := by
    let _ : ∀ α : Λ, TopologicalSpace (A.obj α) := fun _ ↦ ⊥
    let _ : ∀ α : Λ, TopologicalSpace (A.toMultiplicative.obj α) := fun _ ↦ ⊥
    refine continuous_induced_rng.mpr (continuous_pi fun α ↦ ?_)
    exact (@continuous_ofAdd (A.obj α) ⊥).comp ((A.continuous_proj α).comp continuous_toAdd)
  continuous_invFun := by
    let _ : ∀ α : Λ, TopologicalSpace (A.obj α) := fun _ ↦ ⊥
    let _ : ∀ α : Λ, TopologicalSpace (A.toMultiplicative.obj α) := fun _ ↦ ⊥
    refine continuous_ofAdd.comp (continuous_induced_rng.mpr (continuous_pi fun α ↦ ?_))
    exact (@continuous_toAdd (A.obj α) ⊥).comp (A.toMultiplicative.continuous_proj α)

/-- `A.Limit` is a topological additive group under its induced product-of-discretes topology. -/
instance instIsTopologicalAddGroupLimit : IsTopologicalAddGroup A.Limit where
  continuous_add := by
    let _ : ∀ α : Λ, TopologicalSpace (A.obj α) := fun _ ↦ ⊥
    have _ : ∀ α : Λ, DiscreteTopology (A.obj α) := fun _ ↦ ⟨rfl⟩
    rw [continuous_induced_rng, continuous_pi_iff]; intro α
    exact (continuous_of_discreteTopology (f := fun p : A.obj α × A.obj α ↦ p.1 + p.2)).comp
      (((A.continuous_proj α).comp continuous_fst).prodMk
        ((A.continuous_proj α).comp continuous_snd))
  continuous_neg := by
    let _ : ∀ α : Λ, TopologicalSpace (A.obj α) := fun _ ↦ ⊥
    have _ : ∀ α : Λ, DiscreteTopology (A.obj α) := fun _ ↦ ⟨rfl⟩
    rw [continuous_induced_rng, continuous_pi_iff]; intro α
    exact (continuous_of_discreteTopology (f := Neg.neg)).comp (A.continuous_proj α)

/-- `A.Limit` is Hausdorff under its induced product-of-discretes topology. -/
instance instT2SpaceLimit : T2Space A.Limit :=
  (Homeomorph.ofAdd.trans A.limitToMultiplicativeEquiv.toHomeomorph).symm.t2Space
/-- `A.Limit` is totally disconnected under its induced product-of-discretes topology. -/
instance instTotallyDisconnectedSpaceLimit : TotallyDisconnectedSpace A.Limit :=
  (Homeomorph.ofAdd.trans A.limitToMultiplicativeEquiv.toHomeomorph).symm.totallyDisconnectedSpace
/-- When all component additive groups `A.obj α` are finite, `A.Limit` is compact. -/
instance instCompactSpaceLimit [∀ α, Finite (A.obj α)] : CompactSpace A.Limit := by
  have _ : ∀ α : Λ, Finite (A.toMultiplicative.obj α) := fun α ↦
    Finite.of_equiv (A.obj α) Multiplicative.ofAdd
  exact (Homeomorph.ofAdd.trans A.limitToMultiplicativeEquiv.toHomeomorph).symm.compactSpace

end AddGroupInverseSystem

/-- Associated additive group inverse system obtained via `Additive`. -/
def GroupInverseSystem.toAdditive {Λ : Type u} [PartialOrder Λ]
    (S : GroupInverseSystem.{u, v} Λ) : AddGroupInverseSystem.{u, v} Λ where
  obj α := Additive (S.obj α)
  map {_ _} h := MonoidHom.toAdditive (S.map h)
  map_refl α := AddMonoidHom.ext fun x ↦
    congrArg Additive.ofMul (S.map_refl_apply α (Additive.toMul x))
  map_trans {_ _ _} hαβ hβδ := AddMonoidHom.ext fun x ↦
    congrArg Additive.ofMul (S.map_trans_apply hαβ hβδ (Additive.toMul x))

/-- Canonical topological additive group isomorphism `Additive S.Limit ≃ₜ+ S.toAdditive.Limit`. -/
def GroupInverseSystem.limitToAdditiveEquiv {Λ : Type u} [PartialOrder Λ]
    (S : GroupInverseSystem.{u, v} Λ) : Additive S.Limit ≃ₜ+ S.toAdditive.Limit where
  toFun x := ⟨fun α ↦ Additive.ofMul ((Additive.toMul x) α),
    fun _ _ h ↦ congrArg Additive.ofMul ((Additive.toMul x).2 h)⟩
  invFun y := Additive.ofMul ⟨fun α ↦ Additive.toMul (y α),
    fun _ _ h ↦ congrArg Additive.toMul (y.2 h)⟩
  left_inv _ := Limit.ext fun _ ↦ rfl
  right_inv _ := AddGroupInverseSystem.Limit.ext fun _ ↦ rfl
  map_add' _ _ := AddGroupInverseSystem.Limit.ext fun _ ↦ rfl
  continuous_toFun := by
    let _ : ∀ α : Λ, TopologicalSpace (S.obj α) := fun _ ↦ ⊥
    let _ : ∀ α : Λ, TopologicalSpace (S.toAdditive.obj α) := fun _ ↦ ⊥
    refine continuous_induced_rng.mpr (continuous_pi fun α ↦ ?_)
    exact (@continuous_ofMul (S.obj α) ⊥).comp ((S.continuous_proj α).comp continuous_toMul)
  continuous_invFun := by
    let _ : ∀ α : Λ, TopologicalSpace (S.obj α) := fun _ ↦ ⊥
    let _ : ∀ α : Λ, TopologicalSpace (S.toAdditive.obj α) := fun _ ↦ ⊥
    refine continuous_ofMul.comp (continuous_induced_rng.mpr (continuous_pi fun α ↦ ?_))
    exact (@continuous_toMul (S.obj α) ⊥).comp (S.toAdditive.continuous_proj α)

/-- A topological additive group `A` is profinite if it is isomorphic via `≃ₜ+` to the inverse limit
of an inverse system of finite additive groups over a nonempty directed poset. -/
class IsProfiniteAddGroup (A : Type u) [AddGroup A] [TopologicalSpace A] : Prop where
  /-- Existence of a nonempty directed poset, finite additive system `S`, and `A ≃ₜ+ S.Limit`. -/
  exists_limit_equiv :
    ∃ (Λ : Type u) (_ : PartialOrder Λ) (_ : IsDirected Λ (· ≤ ·)) (_ : Nonempty Λ)
      (S : AddGroupInverseSystem.{u, u} Λ) (_ : ∀ α, Finite (S.obj α)),
      Nonempty (A ≃ₜ+ S.Limit)

/-- Inverse limit of finite additive groups over a nonempty directed poset is profinite. -/
instance AddGroupInverseSystem.isProfiniteAddGroup_limit {Λ : Type u} [PartialOrder Λ]
    [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (A : AddGroupInverseSystem.{u, u} Λ)
    [∀ α, Finite (A.obj α)] : IsProfiniteAddGroup A.Limit :=
  ⟨⟨Λ, inferInstance, inferInstance, inferInstance, A, inferInstance,
    ⟨ContinuousAddEquiv.refl A.Limit⟩⟩⟩

/-- Bridge equivalence `IsProfiniteAddGroup A ↔ IsProfiniteGroup (Multiplicative A)`. -/
theorem isProfiniteAddGroup_iff_multiplicative (A : Type u) [AddGroup A] [TopologicalSpace A] :
    IsProfiniteAddGroup A ↔ IsProfiniteGroup (Multiplicative A) := by
  constructor
  · rintro ⟨Λ, instPO, instDir, instNe, S, instFin, ⟨e⟩⟩
    let eMul : Multiplicative A ≃ₜ* Multiplicative S.Limit :=
      { toFun := fun x ↦ Multiplicative.ofAdd (e (Multiplicative.toAdd x))
        invFun := fun y ↦ Multiplicative.ofAdd (e.symm (Multiplicative.toAdd y))
        left_inv := fun _ ↦ by simp
        right_inv := fun _ ↦ by simp
        map_mul' := fun x y ↦ e.map_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)
        continuous_toFun := continuous_ofAdd.comp (e.continuous.comp continuous_toAdd)
        continuous_invFun := continuous_ofAdd.comp (e.symm.continuous.comp continuous_toAdd) }
    exact ⟨⟨Λ, instPO, instDir, instNe, S.toMultiplicative,
      fun α ↦ @Finite.of_equiv _ _ (instFin α) Multiplicative.ofAdd,
      ⟨eMul.trans S.limitToMultiplicativeEquiv⟩⟩⟩
  · rintro ⟨Λ, instPO, instDir, instNe, T, instFin, ⟨e⟩⟩
    let eAdd : A ≃ₜ+ Additive T.Limit :=
      { toFun := fun a ↦ Additive.ofMul (e (Multiplicative.ofAdd a))
        invFun := fun y ↦ Multiplicative.toAdd (e.symm (Additive.toMul y))
        left_inv := fun _ ↦ by simp
        right_inv := fun _ ↦ by simp
        map_add' := fun a b ↦ e.map_mul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
        continuous_toFun := continuous_ofMul.comp (e.continuous.comp continuous_ofAdd)
        continuous_invFun := continuous_toAdd.comp (e.symm.continuous.comp continuous_toMul) }
    exact ⟨⟨Λ, instPO, instDir, instNe, T.toAdditive,
      fun α ↦ @Finite.of_equiv _ _ (instFin α) Additive.ofMul,
      ⟨eAdd.trans T.limitToAdditiveEquiv⟩⟩⟩

/-- Equivalence between `IsProfiniteAddGroup A` and being a compact totally disconnected
topological additive group. -/
theorem isProfiniteAddGroup_iff (A : Type u) [AddGroup A] [TopologicalSpace A] :
    IsProfiniteAddGroup A ↔
      IsTopologicalAddGroup A ∧ CompactSpace A ∧ TotallyDisconnectedSpace A := by
  rw [isProfiniteAddGroup_iff_multiplicative, isProfiniteGroup_iff]
  refine and_congr
    ⟨fun _ ↦ { continuous_add := continuous_toAdd.comp ((continuous_ofAdd.comp continuous_fst).mul
                 (continuous_ofAdd.comp continuous_snd))
               continuous_neg := continuous_toAdd.comp continuous_ofAdd.inv },
     fun _ ↦ { continuous_mul := continuous_ofAdd.comp ((continuous_toAdd.comp continuous_fst).add
                 (continuous_toAdd.comp continuous_snd))
               continuous_inv := continuous_ofAdd.comp continuous_toAdd.neg }⟩
    (and_congr ⟨fun _ ↦ Homeomorph.ofAdd.symm.compactSpace, fun _ ↦ inferInstance⟩
      ⟨fun _ ↦ Homeomorph.ofAdd.symm.totallyDisconnectedSpace,
       fun _ ↦ Homeomorph.ofAdd.totallyDisconnectedSpace⟩)

namespace IsProfiniteAddGroup
variable {A : Type u} [AddGroup A] [TopologicalSpace A]
/-- Every profinite additive group is a topological additive group. -/
theorem isTopologicalAddGroup [h : IsProfiniteAddGroup A] : IsTopologicalAddGroup A :=
  ((isProfiniteAddGroup_iff A).mp h).1
/-- Every profinite additive group is compact. -/
theorem compactSpace [h : IsProfiniteAddGroup A] : CompactSpace A :=
  ((isProfiniteAddGroup_iff A).mp h).2.1
/-- Every profinite additive group is totally disconnected. -/
theorem totallyDisconnectedSpace [h : IsProfiniteAddGroup A] : TotallyDisconnectedSpace A :=
  ((isProfiniteAddGroup_iff A).mp h).2.2
/-- Every profinite additive group is Hausdorff. -/
theorem t2Space [h : IsProfiniteAddGroup A] : T2Space A := by
  obtain ⟨_, _, _, _, _, _, ⟨e⟩⟩ := h.exists_limit_equiv; exact e.symm.toHomeomorph.t2Space
end IsProfiniteAddGroup

/-- Scoped topological additive group instance for profinite additive groups. -/
scoped instance instIsTopologicalAddGroupOfProfinite {A : Type u} [AddGroup A]
    [TopologicalSpace A] [IsProfiniteAddGroup A] : IsTopologicalAddGroup A :=
  IsProfiniteAddGroup.isTopologicalAddGroup

end Papers.arxiv_2406_15387
