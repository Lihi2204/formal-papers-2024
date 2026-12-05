module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier García-Martínez, Andrea Montoli,
   Diana Rodelo, Tim Van der Linden, "A comparison between weakly protomodular and protomodular
   objects in unital categories", arXiv:2409.19076, https://arxiv.org/abs/2409.19076. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Submonoid.Basic

/-!
# Free Unital Magmas and Reduced Normal-Form Single-Generator Coproduct (`arXiv:2409.19076`)

Reduced binary-tree constructions for free unital magmas (`FreeUM`) and for the binary coproduct
`CoprodFreeOne M` of a unital magma `M` (`[MulOneClass M]`) with one adjoined free generator, used
in the proof of Theorem `\label{Theorem Unital Magmas}` (`arXiv:2409.19076`, L120–125).

## Main declarations

- `Papers.arxiv_2409_19076.UMTree`, `Papers.arxiv_2409_19076.FreeUM`,
  `Papers.arxiv_2409_19076.FreeUM.of`, `Papers.arxiv_2409_19076.FreeUM.lift`,
  `Papers.arxiv_2409_19076.FreeUM.hom_ext`,
  `Papers.arxiv_2409_19076.FreeUM.instNontrivial`: reduced-tree model of free unital magmas.
- `Papers.arxiv_2409_19076.CoprodUMTree`, `Papers.arxiv_2409_19076.CoprodFreeOne`,
  `Papers.arxiv_2409_19076.CoprodFreeOne.gen`,
  `Papers.arxiv_2409_19076.CoprodFreeOne.inrHom`,
  `Papers.arxiv_2409_19076.CoprodFreeOne.mul_eq_gen_iff`,
  `Papers.arxiv_2409_19076.CoprodFreeOne.closure_gen_union_range_inrHom_eq_top`,
  `Papers.arxiv_2409_19076.CoprodFreeOne.desc`,
  `Papers.arxiv_2409_19076.CoprodFreeOne.coprodHom_ext`,
  `Papers.arxiv_2409_19076.CoprodFreeOne.fold`: reduced normal-form model of
  `FreeUM (ULift PUnit) ⨿ M` containing zero unreduced elements.

## Source correspondence

`Weakly_protomodular.tex` (`arXiv:2409.19076`):
- Construction of `F` and normal forms in `F + M` in `\label{Theorem Unital Magmas}` (L124).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_19076

universe u v

/-! ### Free Unital Magmas -/

/-- Non-associative syntax trees over variables `α` with constant `1` and binary `*`. -/
inductive UMTree (α : Type u) : Type u where
  /-- The identity constant `1`. -/
  | one : UMTree α
  /-- A generator variable `var a`. -/
  | var : α → UMTree α
  /-- Binary multiplication node. -/
  | mul : UMTree α → UMTree α → UMTree α

namespace UMTree

/-- Normal-form predicate on `UMTree α`: no multiplication node has `.one` as either child. -/
def IsReduced {α : Type u} : UMTree α → Prop
  | .one => True
  | .var _ => True
  | .mul u v => IsReduced u ∧ IsReduced v ∧ u ≠ .one ∧ v ≠ .one

/-- Multiplication on raw `UMTree α` trees contracting identity factors. -/
def mulTree {α : Type u} : UMTree α → UMTree α → UMTree α
  | .one, v => v
  | u, .one => u
  | u, v => .mul u v

/-- `UMTree.mulTree` preserves `UMTree.IsReduced`. -/
theorem isReduced_mulTree {α : Type u} {u v : UMTree α} (hu : u.IsReduced)
    (hv : v.IsReduced) : (mulTree u v).IsReduced := by
  cases u with
  | one => exact hv
  | var a =>
    cases v with
    | one => exact hu
    | var b => exact ⟨hu, hv, by simp, by simp⟩
    | mul v₁ v₂ => exact ⟨hu, hv, by simp, by simp⟩
  | mul u₁ u₂ =>
    cases v with
    | one => exact hu
    | var b => exact ⟨hu, hv, by simp, by simp⟩
    | mul v₁ v₂ => exact ⟨hu, hv, by simp, by simp⟩

end UMTree

/-- The free unital magma on `α`, modeled as reduced binary trees without unreduced unit
products. -/
@[ext]
structure FreeUM (α : Type u) : Type u where
  /-- Underlying reduced syntax tree. -/
  tree : UMTree α
  /-- Witness that `tree` contains no `.one` multiplication child. -/
  isReduced : tree.IsReduced

namespace FreeUM

/-- Canonical `MulOneClass` structure on `FreeUM α`. -/
instance instMulOneClass {α : Type u} : MulOneClass (FreeUM α) where
  one := ⟨.one, trivial⟩
  mul u v := ⟨UMTree.mulTree u.tree v.tree, UMTree.isReduced_mulTree u.isReduced v.isReduced⟩
  one_mul v := FreeUM.ext (by rcases v with ⟨_ | _ | _, _⟩ <;> rfl)
  mul_one u := FreeUM.ext (by rcases u with ⟨_ | _ | _, _⟩ <;> rfl)

/-- Generator insertion `α → FreeUM α`. -/
def of {α : Type u} (a : α) : FreeUM α :=
  ⟨.var a, trivial⟩

/-- Underlying tree evaluation for `FreeUM.lift`. -/
def evalTree {α : Type u} {M : Type v} [MulOneClass M] (f : α → M) : UMTree α → M
  | .one => 1
  | .var a => f a
  | .mul u v => evalTree f u * evalTree f v

/-- `FreeUM.evalTree` respects `UMTree.mulTree`. -/
theorem evalTree_mulTree {α : Type u} {M : Type v} [MulOneClass M] (f : α → M)
    (u v : UMTree α) :
    evalTree f (UMTree.mulTree u v) = evalTree f u * evalTree f v := by
  cases u <;> cases v <;> simp [UMTree.mulTree, evalTree]

/-- Universal property of `FreeUM α`: any function `f : α → M` extends uniquely to
`FreeUM α →* M`. -/
def lift {α : Type u} {M : Type v} [MulOneClass M] (f : α → M) : FreeUM α →* M where
  toFun u := evalTree f u.tree
  map_one' := rfl
  map_mul' u v := evalTree_mulTree f u.tree v.tree

/-- Applying `FreeUM.lift f` to `of a` yields `f a`. -/
@[simp] theorem lift_of {α : Type u} {M : Type v} [MulOneClass M] (f : α → M) (a : α) :
    lift f (of a) = f a := rfl

/-- Two `MulOneClass` homomorphisms out of `FreeUM α` agree iff they agree on all generators. -/
theorem hom_ext {α : Type u} {M : Type v} [MulOneClass M] {g₁ g₂ : FreeUM α →* M}
    (h : ∀ a : α, g₁ (of a) = g₂ (of a)) : g₁ = g₂ := by
  ext u
  rcases u with ⟨t, ht⟩
  induction t with
  | one => exact (map_one g₁).trans (map_one g₂).symm
  | var a => exact h a
  | mul u v ihu ihv =>
    rcases ht with ⟨hu, hv, hu1, hv1⟩
    have hmul : FreeUM.mk u hu * FreeUM.mk v hv = FreeUM.mk (.mul u v) ⟨hu, hv, hu1, hv1⟩ := by
      apply FreeUM.ext
      cases u with
      | one => exact absurd rfl hu1
      | var _ =>
        cases v with
        | one => exact absurd rfl hv1
        | var _ => rfl
        | mul _ _ => rfl
      | mul _ _ =>
        cases v with
        | one => exact absurd rfl hv1
        | var _ => rfl
        | mul _ _ => rfl
    rw [← hmul, map_mul, map_mul, ihu hu, ihv hv]

/-- Generator injection `FreeUM.of` is injective. -/
theorem of_injective {α : Type u} : Function.Injective (of (α := α)) := fun _ _ h ↦ by
  cases h
  rfl

/-- `FreeUM α` is nontrivial whenever `α` is nontrivial. -/
instance instNontrivial {α : Type u} [Nontrivial α] : Nontrivial (FreeUM α) :=
  ⟨let ⟨a, b, hab⟩ := exists_pair_ne α; ⟨of a, of b, fun h ↦ hab (of_injective h)⟩⟩

end FreeUM

/-! ### Reduced Normal-Form Single-Generator Coproduct in Unital Magmas -/

/-- Syntax trees for the coproduct `FreeUM (ULift PUnit) ⨿ M` of a unital magma `M` with one free
generator. -/
inductive CoprodUMTree (M : Type u) [MulOneClass M] : Type u where
  /-- The identity constant `1`. -/
  | one : CoprodUMTree M
  /-- The adjoined free generator. -/
  | gen : CoprodUMTree M
  /-- A non-identity element of `M`. -/
  | ofM : {m : M // m ≠ 1} → CoprodUMTree M
  /-- Binary product node. -/
  | mul : CoprodUMTree M → CoprodUMTree M → CoprodUMTree M

namespace CoprodUMTree

variable {M : Type u} [MulOneClass M]

/-- Normal-form predicate on `CoprodUMTree M`: no multiplication node has `.one` as a factor, and
no multiplication node combines two `ofM` leaves. -/
def IsReduced : CoprodUMTree M → Prop
  | .one => True
  | .gen => True
  | .ofM _ => True
  | .mul u v =>
    IsReduced u ∧ IsReduced v ∧ u ≠ .one ∧ v ≠ .one ∧ ∀ a b, u = .ofM a → v ≠ .ofM b

/-- Normalizing multiplication on `CoprodUMTree M`. -/
noncomputable def mulTree : CoprodUMTree M → CoprodUMTree M → CoprodUMTree M
  | .one, v => v
  | u, .one => u
  | .ofM a, .ofM b => by
    classical
    exact if h : a.1 * b.1 = 1 then .one else .ofM ⟨a.1 * b.1, h⟩
  | u, v => .mul u v

/-- `CoprodUMTree.mulTree` preserves `CoprodUMTree.IsReduced`. -/
theorem isReduced_mulTree {u v : CoprodUMTree M} (hu : u.IsReduced) (hv : v.IsReduced) :
    (mulTree u v).IsReduced := by
  cases u with
  | one => exact hv
  | gen =>
    cases v with
    | one => exact hu
    | gen => exact ⟨hu, hv, by simp, by simp, by simp⟩
    | ofM _ => exact ⟨hu, hv, by simp, by simp, by simp⟩
    | mul _ _ => exact ⟨hu, hv, by simp, by simp, by simp⟩
  | ofM a =>
    cases v with
    | one => exact hu
    | ofM b =>
      classical
      dsimp only [mulTree]
      split_ifs <;> trivial
    | gen => exact ⟨hu, hv, by simp, by simp, by simp⟩
    | mul _ _ => exact ⟨hu, hv, by simp, by simp, by simp⟩
  | mul u₁ u₂ =>
    cases v with
    | one => exact hu
    | gen => exact ⟨hu, hv, by simp, by simp, by simp⟩
    | ofM _ => exact ⟨hu, hv, by simp, by simp, by simp⟩
    | mul _ _ => exact ⟨hu, hv, by simp, by simp, by simp⟩

end CoprodUMTree

/-- Reduced normal-form coproduct `FreeUM (ULift PUnit) ⨿ M` in `UnitalMagmaCat`: reduced syntax
trees `CoprodUMTree M` satisfying `CoprodUMTree.IsReduced` (so zero unreduced elements inhabit the
carrier). -/
@[ext]
structure CoprodFreeOne (M : Type u) [MulOneClass M] : Type u where
  /-- Underlying reduced syntax tree. -/
  tree : CoprodUMTree M
  /-- Witness that `tree` is in reduced normal form. -/
  isReduced : tree.IsReduced

namespace CoprodFreeOne

variable {M : Type u} [MulOneClass M]

/-- Canonical `MulOneClass` structure on `CoprodFreeOne M`. -/
noncomputable instance instMulOneClass : MulOneClass (CoprodFreeOne M) where
  one := ⟨.one, trivial⟩
  mul u v := ⟨CoprodUMTree.mulTree u.tree v.tree,
    CoprodUMTree.isReduced_mulTree u.isReduced v.isReduced⟩
  one_mul v := CoprodFreeOne.ext (by rcases v with ⟨_ | _ | _ | _, _⟩ <;> rfl)
  mul_one u := CoprodFreeOne.ext (by rcases u with ⟨_ | _ | _ | _, _⟩ <;> rfl)

/-- The adjoined free generator in `CoprodFreeOne M`. -/
def gen : CoprodFreeOne M :=
  ⟨.gen, trivial⟩

/-- The unit `1` and free generator `gen` in `CoprodFreeOne M` are distinct. -/
theorem one_ne_gen : (1 : CoprodFreeOne M) ≠ gen := fun h ↦ by
  cases congrArg CoprodFreeOne.tree h

private lemma mul_of_reduced_mul {u v : CoprodUMTree M}
    (h : (CoprodUMTree.mul u v).IsReduced) :
    CoprodFreeOne.mk u h.1 * CoprodFreeOne.mk v h.2.1 = CoprodFreeOne.mk (.mul u v) h := by
  apply CoprodFreeOne.ext
  cases u with
  | one => exact absurd rfl h.2.2.1
  | gen =>
    cases v with
    | one => exact absurd rfl h.2.2.2.1
    | gen => rfl
    | ofM _ => rfl
    | mul _ _ => rfl
  | ofM a =>
    cases v with
    | one => exact absurd rfl h.2.2.2.1
    | ofM b => exact absurd rfl (h.2.2.2.2 a b rfl)
    | gen => rfl
    | mul _ _ => rfl
  | mul _ _ =>
    cases v with
    | one => exact absurd rfl h.2.2.2.1
    | gen => rfl
    | ofM _ => rfl
    | mul _ _ => rfl

/-- A product `u * v` in `CoprodFreeOne M` equals `gen` iff one factor is `1` and the other
is `gen`. -/
theorem mul_eq_gen_iff (u v : CoprodFreeOne M) :
    u * v = gen ↔ (u = 1 ∧ v = gen) ∨ (u = gen ∧ v = 1) := by
  constructor
  · intro huv
    have hval : CoprodUMTree.mulTree u.tree v.tree = .gen := congrArg CoprodFreeOne.tree huv
    rcases u with ⟨u, hu⟩
    rcases v with ⟨v, hv⟩
    cases u with
    | one => exact Or.inl ⟨rfl, CoprodFreeOne.ext hval⟩
    | gen =>
      cases v with
      | one => exact Or.inr ⟨rfl, rfl⟩
      | gen | ofM _ | mul _ _ => cases hval
    | ofM a =>
      cases v with
      | one => cases hval
      | ofM b =>
        classical
        dsimp only [CoprodUMTree.mulTree] at hval
        split_ifs at hval
      | gen | mul _ _ => cases hval
    | mul _ _ =>
      cases v with
      | one => cases hval
      | gen | ofM _ | mul _ _ => cases hval
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact one_mul gen
    · exact mul_one gen

/-- Underlying embedding `M → CoprodFreeOne M` sending `1` to `1` and `m ≠ 1` to `.ofM ⟨m, hm⟩`. -/
noncomputable def inrFun (m : M) : CoprodFreeOne M := by
  classical
  exact if h : m = 1 then 1 else ⟨.ofM ⟨m, h⟩, trivial⟩

/-- Applying `CoprodFreeOne.inrFun` to `1` yields `1`. -/
theorem inrFun_one : inrFun (1 : M) = 1 := by
  classical
  change (if h : (1 : M) = 1 then (1 : CoprodFreeOne M) else ⟨.ofM ⟨1, h⟩, trivial⟩) = 1
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Applying `CoprodFreeOne.inrFun` to `m ≠ 1` yields `.ofM ⟨m, hm⟩`. -/
theorem inrFun_of_ne {m : M} (hm : m ≠ 1) :
    inrFun m = ⟨.ofM ⟨m, hm⟩, trivial⟩ := by
  classical
  change (if h : m = 1 then (1 : CoprodFreeOne M) else ⟨.ofM ⟨m, h⟩, trivial⟩) =
    ⟨.ofM ⟨m, hm⟩, trivial⟩
  split_ifs with h
  · exact absurd h hm
  · rfl

/-- `CoprodFreeOne.inrFun` preserves multiplication. -/
theorem inrFun_mul (x y : M) : inrFun (x * y) = inrFun x * inrFun y := by
  by_cases hx : x = 1 <;> by_cases hy : y = 1
  · subst hx hy
    rw [mul_one, inrFun_one, one_mul]
  · subst hx
    rw [one_mul, inrFun_of_ne hy, inrFun_one, one_mul]
  · subst hy
    rw [mul_one, inrFun_of_ne hx, inrFun_one, mul_one]
  · rw [inrFun_of_ne hx, inrFun_of_ne hy]
    by_cases hxy : x * y = 1
    · have h1 : inrFun (x * y) = 1 := hxy ▸ inrFun_one
      rw [h1]
      apply CoprodFreeOne.ext
      classical
      change CoprodUMTree.one = CoprodUMTree.mulTree (.ofM ⟨x, hx⟩) (.ofM ⟨y, hy⟩)
      dsimp only [CoprodUMTree.mulTree]
      simp [hxy]
    · rw [inrFun_of_ne hxy]
      apply CoprodFreeOne.ext
      classical
      change CoprodUMTree.ofM ⟨x * y, hxy⟩ =
        CoprodUMTree.mulTree (.ofM ⟨x, hx⟩) (.ofM ⟨y, hy⟩)
      dsimp only [CoprodUMTree.mulTree]
      simp [hxy]

/-- Canonical insertion homomorphism `M →* CoprodFreeOne M`. -/
noncomputable def inrHom : M →* CoprodFreeOne M where
  toFun := inrFun
  map_one' := inrFun_one
  map_mul' := inrFun_mul

/-- Applying `CoprodFreeOne.inrHom` to `1` yields `1`. -/
@[simp] theorem inrHom_one : inrHom (1 : M) = 1 := inrFun_one

/-- Applying `CoprodFreeOne.inrHom` to `m ≠ 1` yields `.ofM ⟨m, hm⟩`. -/
@[simp] theorem inrHom_of_ne {m : M} (hm : m ≠ 1) :
    inrHom m = ⟨.ofM ⟨m, hm⟩, trivial⟩ := inrFun_of_ne hm

/-- Applying `CoprodFreeOne.inrHom` never hits `gen`. -/
theorem inrHom_ne_gen (x : M) : inrHom x ≠ gen := by
  by_cases hx : x = 1
  · subst hx
    rw [inrHom_one]
    exact one_ne_gen
  · rw [inrHom_of_ne hx]
    intro h
    cases congrArg CoprodFreeOne.tree h

/-- Every element of `CoprodFreeOne M` lies in the submonoid generated by `gen` and
`Set.range inrHom`. -/
theorem closure_gen_union_range_inrHom_eq_top :
    Submonoid.closure ({gen} ∪ Set.range (inrHom (M := M))) = ⊤ := by
  ext u
  simp only [Submonoid.mem_top, iff_true]
  rcases u with ⟨t, ht⟩
  induction t with
  | one => exact OneMemClass.one_mem _
  | gen => exact Submonoid.subset_closure (Or.inl rfl)
  | ofM a =>
    rw [← inrHom_of_ne a.2]
    exact Submonoid.subset_closure (Or.inr ⟨a.1, rfl⟩)
  | mul u v ihu ihv =>
    rw [← mul_of_reduced_mul ht]
    exact mul_mem (ihu ht.1) (ihv ht.2.1)

/-- Underlying tree evaluation for `CoprodFreeOne.desc`. -/
def descTree {N : Type v} [MulOneClass N] (g : M →* N) (n : N) : CoprodUMTree M → N
  | .one => 1
  | .gen => n
  | .ofM a => g a.1
  | .mul u v => descTree g n u * descTree g n v

/-- `CoprodFreeOne.descTree` respects `CoprodUMTree.mulTree`. -/
theorem descTree_mulTree {N : Type v} [MulOneClass N] (g : M →* N) (n : N)
    (u v : CoprodUMTree M) :
    descTree g n (CoprodUMTree.mulTree u v) = descTree g n u * descTree g n v := by
  cases u with
  | one => simp [CoprodUMTree.mulTree, descTree]
  | gen => cases v <;> simp [CoprodUMTree.mulTree, descTree]
  | ofM a =>
    cases v with
    | one => simp [CoprodUMTree.mulTree, descTree]
    | ofM b =>
      classical
      change descTree g n (if h : a.1 * b.1 = 1 then .one else .ofM ⟨a.1 * b.1, h⟩) =
        descTree g n (.ofM a) * descTree g n (.ofM b)
      split_ifs with h
      · simp [descTree, ← map_mul, h]
      · simp [descTree]
    | gen | mul _ _ => simp [CoprodUMTree.mulTree, descTree]
  | mul u₁ u₂ => cases v <;> simp [CoprodUMTree.mulTree, descTree]

/-- Universal copairing homomorphism `CoprodFreeOne M →* N` induced by `g : M →* N` and a
generator image `n : N`. -/
noncomputable def desc {N : Type v} [MulOneClass N] (g : M →* N) (n : N) :
    CoprodFreeOne M →* N where
  toFun u := descTree g n u.tree
  map_one' := rfl
  map_mul' u v := descTree_mulTree g n u.tree v.tree

/-- Evaluating `CoprodFreeOne.desc g n` at `gen` yields `n`. -/
@[simp] theorem desc_gen {N : Type v} [MulOneClass N] (g : M →* N) (n : N) :
    desc g n gen = n := rfl

/-- Evaluating `CoprodFreeOne.desc g n` at `inrHom x` yields `g x`. -/
@[simp] theorem desc_inrHom {N : Type v} [MulOneClass N] (g : M →* N) (n : N) (x : M) :
    desc g n (inrHom x) = g x := by
  by_cases hx : x = 1
  · subst hx
    rw [inrHom_one, map_one, map_one]
  · rw [inrHom_of_ne hx]
    rfl

/-- Two homomorphisms out of `CoprodFreeOne M` coincide iff they agree on `gen` and `inrHom`. -/
theorem coprodHom_ext {N : Type v} [MulOneClass N] {φ₁ φ₂ : CoprodFreeOne M →* N}
    (hgen : φ₁ gen = φ₂ gen) (hinr : ∀ x : M, φ₁ (inrHom x) = φ₂ (inrHom x)) : φ₁ = φ₂ := by
  refine MonoidHom.eq_of_eqOn_denseM closure_gen_union_range_inrHom_eq_top ?_
  rintro t (ht | ⟨x, rfl⟩)
  · rw [Set.mem_singleton_iff.mp ht]
    exact hgen
  · exact hinr x

/-- Fold homomorphism `CoprodFreeOne M →* M` sending `gen` to `m` and restricting to `1_M`. -/
noncomputable def fold (m : M) : CoprodFreeOne M →* M :=
  desc (MonoidHom.id M) m

/-- Evaluating `CoprodFreeOne.fold m` at `gen` yields `m`. -/
@[simp, grind =] theorem fold_gen (m : M) : fold m gen = m := rfl

/-- Composing `CoprodFreeOne.fold m` with `inrHom` yields `MonoidHom.id M`. -/
@[simp] theorem fold_inrHom (m : M) : (fold m).comp inrHom = MonoidHom.id M := by
  ext x
  exact desc_inrHom (MonoidHom.id M) m x

end CoprodFreeOne

end Papers.arxiv_2409_19076
