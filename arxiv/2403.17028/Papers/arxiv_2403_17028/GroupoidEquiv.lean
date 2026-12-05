module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Matczak, A. Mućka, A. B. Romanowska,
   "Finitely generated dyadic convex sets", arXiv:2403.17028, https://arxiv.org/abs/2403.17028v1,
   DOI: https://doi.org/10.1142/S0218196723500273. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17028.Polytope

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Dyadic Groupoid Isomorphisms, Minimal Generation, and Extension of Automorphisms

This file completes the groupoid-isomorphism and automorphism theory of Sections 2.4–2.5:

1. **`DyadicGroupoidEquiv`**:
   isomorphisms between algebraic dyadic convex sets (`DyadicGroupoid`), preserving
   `dyadicClosure`, finite generating bounds, and `IsDyadicWall`.
2. **Characterization of algebraic dyadic simplices (`L:simp`)**:
   an $n$-dimensional algebraic dyadic convex set ($n > 0$) is isomorphic to `stdDyadicSimplex n`
   iff it is $(n + 1)$-generated (`isDyadicGroupoidEquiv_stdDyadicSimplex_iff`).
3. **Extension to $\mathrm{GA}(n, \mathbb{D})$** (Section 2.5):
   every `DyadicGroupoidEquiv` between subgroupoids of $\mathbb{D}^n$ ($n > 0$) containing
   $n$-dimensional geometric dyadic simplices (in particular $n$-dimensional dyadic polytopes
   and semipolytopes) extends uniquely to a `DyadicAffineEquiv n`.

## Main declarations

- `DyadicGroupoidEquiv`, `IsMinimallyGeneratedBy`
- `dyadicDim_add_one_le_card_of_dyadicClosure_eq`
- `isDyadicGroupoidEquiv_stdDyadicSimplex_iff` (`L:simp`)
- `DyadicGroupoidEquiv.exists_dyadicAffineEquiv_of_contains_simplex`
- `exists_subsimplex_of_isGeometric_dyadicDim`
- `DyadicGroupoidEquiv.exists_dyadicAffineEquiv_of_isDyadicPolytope`

## Source correspondence

Formalizes Section 2.4 (`L:simp`) and Section 2.5 of K. Matczak, A. Mućka, and
A. B. Romanowska, *Finitely generated dyadic convex sets* (`arXiv:2403.17028v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Set
open scoped BigOperators Pointwise Affine

namespace Papers.arxiv_2403_17028

/-! ### Groupoid isomorphisms (`DyadicGroupoidEquiv`) -/

/-- An isomorphism between two algebraic dyadic convex sets (`DyadicGroupoid`), i.e. a bijection
preserving `dyadicMid`. -/
structure DyadicGroupoidEquiv {E F : Type*} [AddCommGroup E] [Module DyadicRat E]
    [AddCommGroup F] [Module DyadicRat F]
    (G₁ : DyadicGroupoid E) (G₂ : DyadicGroupoid F) where
  /-- Underlying forward map. -/
  toFun : G₁ → G₂
  /-- Underlying inverse map. -/
  invFun : G₂ → G₁
  /-- Left inverse property. -/
  left_inv : Function.LeftInverse invFun toFun
  /-- Right inverse property. -/
  right_inv : Function.RightInverse invFun toFun
  /-- Preservation of the binary dyadic midpoint operation. -/
  map_mid' : ∀ a b : G₁,
    toFun ⟨dyadicMid a.1 b.1, G₁.mid_mem a.2 b.2⟩ =
      ⟨dyadicMid (toFun a).1 (toFun b).1, G₂.mid_mem (toFun a).2 (toFun b).2⟩

namespace DyadicGroupoidEquiv

section Basic

variable {E F K : Type*} [AddCommGroup E] [Module DyadicRat E]
  [AddCommGroup F] [Module DyadicRat F] [AddCommGroup K] [Module DyadicRat K]

instance (G₁ : DyadicGroupoid E) (G₂ : DyadicGroupoid F) :
    CoeFun (DyadicGroupoidEquiv G₁ G₂) (fun _ ↦ G₁ → G₂) where
  coe := DyadicGroupoidEquiv.toFun

@[simp]
theorem left_inv_apply {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F}
    (e : DyadicGroupoidEquiv G₁ G₂) (x : G₁) : e.invFun (e x) = x :=
  e.left_inv x

@[simp]
theorem right_inv_apply {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F}
    (e : DyadicGroupoidEquiv G₁ G₂) (y : G₂) : e (e.invFun y) = y :=
  e.right_inv y

theorem injective {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F}
    (e : DyadicGroupoidEquiv G₁ G₂) : Function.Injective e :=
  e.left_inv.injective

theorem surjective {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F}
    (e : DyadicGroupoidEquiv G₁ G₂) : Function.Surjective e :=
  e.right_inv.surjective

@[ext]
theorem ext {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F}
    {e₁ e₂ : DyadicGroupoidEquiv G₁ G₂} (h : ∀ x : G₁, e₁ x = e₂ x) :
    e₁ = e₂ := by
  have hto : e₁.toFun = e₂.toFun := funext h
  have hinv : e₁.invFun = e₂.invFun := by
    funext y
    apply e₁.injective
    rw [e₁.right_inv_apply]
    symm
    rw [h (e₂.invFun y), e₂.right_inv_apply]
  cases e₁
  cases e₂
  subst hto
  subst hinv
  rfl

theorem map_mid {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F}
    (e : DyadicGroupoidEquiv G₁ G₂) (a b : G₁) :
    (e ⟨dyadicMid a.1 b.1, G₁.mid_mem a.2 b.2⟩).1 = dyadicMid (e a).1 (e b).1 :=
  congrArg Subtype.val (e.map_mid' a b)

/-- Reflexive isomorphism on `G`. -/
def refl (G : DyadicGroupoid E) : DyadicGroupoidEquiv G G where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_mid' _ _ := rfl

@[simp]
theorem refl_apply (G : DyadicGroupoid E) (x : G) : refl G x = x := rfl

/-- Inverse isomorphism. -/
def symm {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F}
    (e : DyadicGroupoidEquiv G₁ G₂) : DyadicGroupoidEquiv G₂ G₁ where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_mid' a b := by
    apply e.injective
    rw [e.right_inv_apply, e.map_mid']
    apply Subtype.ext
    change dyadicMid a.1 b.1 = dyadicMid (e (e.invFun a)).1 (e (e.invFun b)).1
    rw [e.right_inv_apply, e.right_inv_apply]

@[simp]
theorem symm_apply_apply {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F}
    (e : DyadicGroupoidEquiv G₁ G₂) (x : G₁) : e.symm (e x) = x :=
  e.left_inv x

@[simp]
theorem apply_symm_apply {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F}
    (e : DyadicGroupoidEquiv G₁ G₂) (y : G₂) : e (e.symm y) = y :=
  e.right_inv y

/-- Composition of groupoid isomorphisms. -/
def trans {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F} {G₃ : DyadicGroupoid K}
    (e₁ : DyadicGroupoidEquiv G₁ G₂) (e₂ : DyadicGroupoidEquiv G₂ G₃) :
    DyadicGroupoidEquiv G₁ G₃ where
  toFun := e₂ ∘ e₁
  invFun := e₁.invFun ∘ e₂.invFun
  left_inv x := by simp [e₁.left_inv_apply, e₂.left_inv_apply]
  right_inv y := by simp [e₁.right_inv_apply, e₂.right_inv_apply]
  map_mid' a b := by
    simp only [Function.comp_apply]
    have h1 := e₁.map_mid' a b
    have h2 := e₂.map_mid' (e₁ a) (e₁ b)
    rw [Subtype.ext_iff] at h1 h2 ⊢
    change (e₂ (e₁ ⟨dyadicMid a.1 b.1, G₁.mid_mem a.2 b.2⟩)).1 =
      dyadicMid (e₂ (e₁ a)).1 (e₂ (e₁ b)).1
    have heq : e₁ ⟨dyadicMid a.1 b.1, G₁.mid_mem a.2 b.2⟩ =
        ⟨dyadicMid (e₁ a).1 (e₁ b).1, G₂.mid_mem (e₁ a).2 (e₁ b).2⟩ := Subtype.ext h1
    rw [heq]
    exact h2

@[simp]
theorem trans_apply {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F} {G₃ : DyadicGroupoid K}
    (e₁ : DyadicGroupoidEquiv G₁ G₂) (e₂ : DyadicGroupoidEquiv G₂ G₃) (x : G₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) :=
  rfl

/-- Any injective $\mathbb{D}$-affine map restricting bijectively from `G₁` onto `G₂` induces a
`DyadicGroupoidEquiv`. -/
noncomputable def ofInjectiveAffineMap {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F}
    (f : E →ᵃ[DyadicRat] F) (hf_inj : Function.Injective f)
    (hf_img : f '' (G₁ : Set E) = (G₂ : Set F)) : DyadicGroupoidEquiv G₁ G₂ := by
  classical
  have hmem : ∀ x : G₁, f x.1 ∈ G₂ := fun x ↦ by
    change f x.1 ∈ (G₂ : Set F)
    rw [← hf_img]
    exact ⟨x.1, x.2, rfl⟩
  have hpre : ∀ y : G₂, ∃ x ∈ G₁, f x = y.1 := fun y ↦ by
    have hy : y.1 ∈ f '' (G₁ : Set E) := hf_img ▸ y.2
    exact hy
  let invF : G₂ → G₁ := fun y ↦ ⟨(hpre y).choose, (hpre y).choose_spec.1⟩
  refine
    { toFun := fun x ↦ ⟨f x.1, hmem x⟩
      invFun := invF
      left_inv := fun x ↦ by
        apply Subtype.ext
        exact hf_inj ((hpre ⟨f x.1, hmem x⟩).choose_spec.2)
      right_inv := fun y ↦ by
        apply Subtype.ext
        exact (hpre y).choose_spec.2
      map_mid' := fun a b ↦ by
        apply Subtype.ext
        exact affineMap_dyadicMid f a.1 b.1 }

/-- A `DyadicGroupoidEquiv` preserves `dyadicClosure` of subsets of `G₁`. -/
theorem image_dyadicClosure {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F}
    (e : DyadicGroupoidEquiv G₁ G₂) (S : Set E) (hS : S ⊆ G₁) :
    (fun x : G₁ ↦ (e x).1) '' {x : G₁ | x.1 ∈ dyadicClosure S} =
      (dyadicClosure ((fun x : G₁ ↦ (e x).1) '' {x : G₁ | x.1 ∈ S}) : Set F) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hex : ∃ hxG : x.1 ∈ G₁,
        (e ⟨x.1, hxG⟩).1 ∈
          dyadicClosure ((fun a : G₁ ↦ (e a).1) '' {a : G₁ | a.1 ∈ S}) := by
      refine dyadicClosure_induction (S := S)
        (p := fun z ↦ ∃ hzG : z ∈ G₁, (e ⟨z, hzG⟩).1 ∈
          dyadicClosure ((fun a : G₁ ↦ (e a).1) '' {a : G₁ | a.1 ∈ S}))
        (fun z hzS ↦ ⟨hS hzS, subset_dyadicClosure _ ⟨⟨z, hS hzS⟩, hzS, rfl⟩⟩)
        (fun a b ⟨haG, haC⟩ ⟨hbG, hbC⟩ ↦ ⟨G₁.mid_mem haG hbG, by
          rw [e.map_mid ⟨a, haG⟩ ⟨b, hbG⟩]
          exact (dyadicClosure _).mid_mem haC hbC⟩) hx
    exact hex.2
  · intro y hy
    refine dyadicClosure_induction
      (S := (fun a : G₁ ↦ (e a).1) '' {a : G₁ | a.1 ∈ S})
      (p := fun z ↦ z ∈ (fun x : G₁ ↦ (e x).1) '' {x : G₁ | x.1 ∈ dyadicClosure S})
      (fun z ⟨a, haS, haz⟩ ↦ ⟨a, subset_dyadicClosure S haS, haz⟩)
      (fun a b ⟨u, huC, hua⟩ ⟨v, hvC, hvb⟩ ↦ ?_) hy
    refine ⟨⟨dyadicMid u.1 v.1, G₁.mid_mem u.2 v.2⟩,
      (dyadicClosure S).mid_mem huC hvC, ?_⟩
    have hmid : (e ⟨dyadicMid u.1 v.1, G₁.mid_mem u.2 v.2⟩).1 = dyadicMid (e u).1 (e v).1 :=
      e.map_mid u v
    have hua' : (e u).1 = a := hua
    have hvb' : (e v).1 = b := hvb
    change (e ⟨dyadicMid u.1 v.1, G₁.mid_mem u.2 v.2⟩).1 = dyadicMid a b
    rw [hmid, hua', hvb']

/-- If `e : DyadicGroupoidEquiv G₁ G₂` and `G₁ = dyadicClosure S`, then `G₂` is generated by the
image of `S` under `e`. -/
theorem dyadicClosure_eq_of_equiv {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F}
    (e : DyadicGroupoidEquiv G₁ G₂) {S : Set E} (hS : (dyadicClosure S : Set E) = G₁) :
    (dyadicClosure ((fun x : G₁ ↦ (e x).1) '' {x : G₁ | x.1 ∈ S}) : Set F) = G₂ := by
  have hSsub : S ⊆ G₁ := (subset_dyadicClosure S).trans (by rw [hS])
  rw [← e.image_dyadicClosure S hSsub]
  ext y
  constructor
  · rintro ⟨x, _, rfl⟩
    exact (e x).2
  · intro hy
    refine ⟨e.invFun ⟨y, hy⟩, ?_, ?_⟩
    · change (e.invFun ⟨y, hy⟩).1 ∈ (dyadicClosure S : Set E)
      rw [hS]
      exact (e.invFun ⟨y, hy⟩).2
    · exact congrArg Subtype.val (e.right_inv_apply ⟨y, hy⟩)

/-- If `G₁` is generated by a finite set `S : Finset E`, then any isomorphic `G₂` is generated by
a finite set of cardinality at most `S.card`. -/
theorem exists_finset_dyadicClosure_of_equiv {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F}
    (e : DyadicGroupoidEquiv G₁ G₂) {S : Finset E}
    (hS : (dyadicClosure (S : Set E) : Set E) = G₁) :
    ∃ T : Finset F, T.card ≤ S.card ∧ (dyadicClosure (T : Set F) : Set F) = G₂ := by
  classical
  have hSsub : (S : Set E) ⊆ G₁ := (subset_dyadicClosure _).trans (by rw [hS])
  let T : Finset F := S.attach.image (fun x ↦ (e ⟨x.1, hSsub x.2⟩).1)
  refine ⟨T, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · have hTeq : (T : Set F) = (fun x : G₁ ↦ (e x).1) '' {x : G₁ | x.1 ∈ (S : Set E)} := by
      ext y
      constructor
      · intro hy
        rw [Finset.mem_coe, Finset.mem_image] at hy
        obtain ⟨⟨a, haS⟩, _, rfl⟩ := hy
        exact ⟨⟨a, hSsub haS⟩, haS, rfl⟩
      · rintro ⟨a, haS, rfl⟩
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨⟨a.1, haS⟩, Finset.mem_attach _ _, rfl⟩
    rw [hTeq]
    exact e.dyadicClosure_eq_of_equiv hS

/-- A `DyadicGroupoidEquiv` preserves walls. -/
theorem isDyadicWall_image_iff {G₁ : DyadicGroupoid E} {G₂ : DyadicGroupoid F}
    (e : DyadicGroupoidEquiv G₁ G₂) {W : Set G₁} :
    IsDyadicWall G₂ ((fun x : G₁ ↦ (e x).1) '' W) ↔
      IsDyadicWall G₁ (Subtype.val '' W) := by
  constructor
  · intro hW
    refine ⟨fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.2, fun a ha b hb ↦ ?_⟩
    constructor
    · rintro ⟨c, hcW, hc⟩
      have hceq : c = ⟨dyadicMid a b, G₁.mid_mem ha hb⟩ := Subtype.ext hc
      have heq : (e ⟨dyadicMid a b, G₁.mid_mem ha hb⟩).1 ∈
          (fun x : G₁ ↦ (e x).1) '' W := ⟨c, hcW, congrArg (fun x ↦ (e x).1) hceq⟩
      rw [e.map_mid ⟨a, ha⟩ ⟨b, hb⟩] at heq
      have hmid := (hW.mid_mem_iff (e ⟨a, ha⟩).2 (e ⟨b, hb⟩).2).mp heq
      rcases hmid with ⟨⟨u, huW, hu⟩, ⟨v, hvW, hv⟩⟩
      have hua : u = ⟨a, ha⟩ := e.injective (Subtype.ext hu)
      have hvb : v = ⟨b, hb⟩ := e.injective (Subtype.ext hv)
      exact ⟨⟨u, huW, by rw [hua]⟩, ⟨v, hvW, by rw [hvb]⟩⟩
    · rintro ⟨⟨u, huW, rfl⟩, ⟨v, hvW, rfl⟩⟩
      have h1 : (e u).1 ∈ (fun x : G₁ ↦ (e x).1) '' W := ⟨u, huW, rfl⟩
      have h2 : (e v).1 ∈ (fun x : G₁ ↦ (e x).1) '' W := ⟨v, hvW, rfl⟩
      have hmid := (hW.mid_mem_iff (e u).2 (e v).2).mpr ⟨h1, h2⟩
      rw [← e.map_mid u v] at hmid
      rcases hmid with ⟨c, hcW, hc⟩
      have hceq : c = ⟨dyadicMid u.1 v.1, G₁.mid_mem u.2 v.2⟩ := e.injective (Subtype.ext hc)
      exact ⟨c, hcW, by rw [hceq]⟩
  · intro hW
    refine ⟨fun _ ⟨a, _, ha⟩ ↦ ha ▸ (e a).2, fun a ha b hb ↦ ?_⟩
    constructor
    · intro hmid
      let a' := e.invFun ⟨a, ha⟩
      let b' := e.invFun ⟨b, hb⟩
      have ha' : (e a').1 = a := congrArg Subtype.val (e.right_inv_apply ⟨a, ha⟩)
      have hb' : (e b').1 = b := congrArg Subtype.val (e.right_inv_apply ⟨b, hb⟩)
      rw [← ha', ← hb', ← e.map_mid a' b'] at hmid
      rcases hmid with ⟨c, hcW, hc⟩
      have hceq : c = ⟨dyadicMid a'.1 b'.1, G₁.mid_mem a'.2 b'.2⟩ := e.injective (Subtype.ext hc)
      have hmid1 : dyadicMid a'.1 b'.1 ∈ Subtype.val '' W := ⟨c, hcW, by rw [hceq]⟩
      have h12 := (hW.mid_mem_iff a'.2 b'.2).mp hmid1
      rcases h12 with ⟨⟨u, huW, hu⟩, ⟨v, hvW, hv⟩⟩
      have hua : u = a' := Subtype.ext hu
      have hvb : v = b' := Subtype.ext hv
      refine ⟨⟨u, huW, ?_⟩, ⟨v, hvW, ?_⟩⟩
      · change (e u).1 = a; rw [hua]; exact ha'
      · change (e v).1 = b; rw [hvb]; exact hb'
    · rintro ⟨⟨u, huW, rfl⟩, ⟨v, hvW, rfl⟩⟩
      have h1 : u.1 ∈ Subtype.val '' W := ⟨u, huW, rfl⟩
      have h2 : v.1 ∈ Subtype.val '' W := ⟨v, hvW, rfl⟩
      have hmid := (hW.mid_mem_iff u.2 v.2).mpr ⟨h1, h2⟩
      rcases hmid with ⟨c, hcW, hc⟩
      have hceq : c = ⟨dyadicMid u.1 v.1, G₁.mid_mem u.2 v.2⟩ := Subtype.ext hc
      rw [← e.map_mid u v]
      exact ⟨c, hcW, by rw [hceq]⟩

end Basic

end DyadicGroupoidEquiv

/-! ### Minimal generation and simplex characterization (`L:simp`) -/

/-- A `DyadicGroupoid` `G` is **$k$-generated** (`IsMinimallyGeneratedBy G k`, Section 2.4) if it
has a finite generating set of cardinality `k` and no generating set of strictly smaller
cardinality. -/
def IsMinimallyGeneratedBy {E : Type*} [AddCommGroup E] [Module DyadicRat E]
    (G : DyadicGroupoid E) (k : ℕ) : Prop :=
  (∃ S : Finset E, S.card = k ∧ (dyadicClosure (S : Set E) : Set E) = G) ∧
    ¬ ∃ T : Finset E, T.card < k ∧ (dyadicClosure (T : Set E) : Set E) = G

theorem isMinimallyGeneratedBy_def {E : Type*} [AddCommGroup E] [Module DyadicRat E]
    (G : DyadicGroupoid E) (k : ℕ) :
    IsMinimallyGeneratedBy G k =
      ((∃ S : Finset E, S.card = k ∧ (dyadicClosure (S : Set E) : Set E) = G) ∧
        ¬ ∃ T : Finset E, T.card < k ∧ (dyadicClosure (T : Set E) : Set E) = G) :=
  rfl

/-- Any finite generating set `S` of a nonempty subgroupoid `G` in `Fin p → DyadicRat` with
`dyadicDim G = n` has cardinality at least `n + 1`. -/
theorem dyadicDim_add_one_le_card_of_dyadicClosure_eq {p n : ℕ}
    {G : DyadicGroupoid (Fin p → DyadicRat)} (hGne : (G : Set (Fin p → DyadicRat)).Nonempty)
    (hdim : dyadicDim (G : Set (Fin p → DyadicRat)) = n)
    {S : Finset (Fin p → DyadicRat)}
    (hS : (dyadicClosure (S : Set (Fin p → DyadicRat)) : Set (Fin p → DyadicRat)) =
      (G : Set (Fin p → DyadicRat))) :
    n + 1 ≤ S.card := by
  classical
  have hSdim : dyadicDim (S : Set (Fin p → DyadicRat)) = n := by
    rw [← dyadicDim_dyadicClosure, hS, hdim]
  have hSne : S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hem' : (dyadicClosure (S : Set (Fin p → DyadicRat)) : Set (Fin p → DyadicRat)) = ∅ := by
      rw [hem, Finset.coe_empty]
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact dyadicClosure_induction (S := (∅ : Set (Fin p → DyadicRat))) (p := fun _ ↦ False)
        (fun _ h ↦ h) (fun _ _ ha _ ↦ ha) hz
    rw [hS] at hem'
    exact hGne.ne_empty hem'
  obtain ⟨x₀, hx₀⟩ := hSne
  have hsp : vectorSpan ℝ (dyadicToRealVec p '' (S : Set (Fin p → DyadicRat))) ≤
      Submodule.span ℝ (Set.image (fun x ↦ dyadicToRealVec p x - dyadicToRealVec p x₀)
        ((S.erase x₀ : Finset _) : Set (Fin p → DyadicRat))) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨a, haS, rfl⟩, _, ⟨b, hbS, rfl⟩, rfl⟩
    have hmem : ∀ z ∈ S, dyadicToRealVec p z - dyadicToRealVec p x₀ ∈
        Submodule.span ℝ (Set.image (fun x ↦ dyadicToRealVec p x - dyadicToRealVec p x₀)
          ((S.erase x₀ : Finset _) : Set (Fin p → DyadicRat))) := by
      intro z hzS
      by_cases hzx : z = x₀
      · subst hzx
        rw [sub_self]
        exact (Submodule.span ℝ _).zero_mem
      · exact Submodule.subset_span ⟨z, Finset.mem_erase.mpr ⟨hzx, hzS⟩, rfl⟩
    have hsub_eq : dyadicToRealVec p a -ᵥ dyadicToRealVec p b =
        (dyadicToRealVec p a - dyadicToRealVec p x₀) -
          (dyadicToRealVec p b - dyadicToRealVec p x₀) := by
      rw [vsub_eq_sub]; abel
    change dyadicToRealVec p a -ᵥ dyadicToRealVec p b ∈
      Submodule.span ℝ ((fun x ↦ dyadicToRealVec p x - dyadicToRealVec p x₀) ''
        ((S.erase x₀ : Finset _) : Set (Fin p → DyadicRat)))
    rw [hsub_eq]
    exact Submodule.sub_mem _ (hmem a haS) (hmem b hbS)
  have hle_fr : n ≤ (S.erase x₀).card := by
    rw [← hSdim, dyadicDim_def]
    let T : Finset (Fin p → ℝ) :=
      (S.erase x₀).image (fun x ↦ dyadicToRealVec p x - dyadicToRealVec p x₀)
    have hTcoe : (T : Set (Fin p → ℝ)) =
        (fun x ↦ dyadicToRealVec p x - dyadicToRealVec p x₀) ''
          ((S.erase x₀ : Finset _) : Set (Fin p → DyadicRat)) := by
      simp [T]
    calc Module.finrank ℝ (vectorSpan ℝ (dyadicToRealVec p '' (S : Set _)))
        ≤ Module.finrank ℝ (Submodule.span ℝ (T : Set (Fin p → ℝ))) := by
            rw [hTcoe]; exact Submodule.finrank_mono hsp
      _ ≤ T.card := by
            simpa using (finrank_span_le_card (R := ℝ) (s := (T : Set (Fin p → ℝ))))
      _ ≤ (S.erase x₀).card := Finset.card_image_le
  have hcard_erase : (S.erase x₀).card + 1 = S.card := Finset.card_erase_add_one hx₀
  omega

/-- **Lemma 2.13 (`L:simp`)**: Let $C \subseteq \mathbb{D}^p$ be an $n$-dimensional algebraic
dyadic convex set ($n > 0$). Then $C$ is isomorphic (as a `DyadicGroupoid`) to `stdDyadicSimplex n`
if and only if $C$ is $(n + 1)$-generated (`IsMinimallyGeneratedBy C (n + 1)`). -/
theorem isDyadicGroupoidEquiv_stdDyadicSimplex_iff {p n : ℕ} (hn : 0 < n)
    (C : DyadicGroupoid (Fin p → DyadicRat))
    (hdim : dyadicDim (C : Set (Fin p → DyadicRat)) = n) :
    Nonempty (DyadicGroupoidEquiv C (stdDyadicSimplex n)) ↔
      IsMinimallyGeneratedBy C (n + 1) := by
  classical
  have hCne : (C : Set (Fin p → DyadicRat)).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    rw [hem, dyadicDim_def, Set.image_empty, vectorSpan_empty, finrank_bot] at hdim
    omega
  constructor
  · rintro ⟨e⟩
    have hstd_gen : (dyadicClosure ((Finset.univ.image (stdDyadicSimplexVerts n) : Finset _) :
        Set (Fin n → DyadicRat)) : Set (Fin n → DyadicRat)) = stdDyadicSimplex n := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, stdDyadicSimplex_def]
    obtain ⟨T, hTle, hTgen⟩ := e.symm.exists_finset_dyadicClosure_of_equiv hstd_gen
    have hTcard_le : T.card ≤ n + 1 :=
      hTle.trans (Finset.card_image_le.trans (by simp))
    have hTcard_ge : n + 1 ≤ T.card :=
      dyadicDim_add_one_le_card_of_dyadicClosure_eq hCne hdim hTgen
    refine ⟨⟨T, le_antisymm hTcard_le hTcard_ge, hTgen⟩, ?_⟩
    rintro ⟨U, hUlt, hUgen⟩
    have hUge := dyadicDim_add_one_le_card_of_dyadicClosure_eq hCne hdim hUgen
    omega
  · rintro ⟨⟨S, hScard, hSgen⟩, _⟩
    let eqv : Fin (n + 1) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hScard)).symm
    let x : Fin (n + 1) → Fin p → DyadicRat := fun j ↦ (eqv j).1
    have hxrange : Set.range x = (S : Set (Fin p → DyadicRat)) := by
      ext y
      simp only [Set.mem_range, Finset.mem_coe, x]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eqv j).2,
        fun hy ↦ ⟨eqv.symm ⟨y, hy⟩, by simp⟩⟩
    have hCeq : (dyadicClosure (Set.range x) : Set (Fin p → DyadicRat)) = C := by
      rw [hxrange, hSgen]
    have hxdim : dyadicDim (Set.range x) = n := by
      rw [← dyadicDim_dyadicClosure, hCeq, hdim]
    have hxind : AffineIndependent DyadicRat x := by
      rw [← affineIndependent_dyadicToRealVec_iff]
      have hsp : Set.range (fun j ↦ dyadicToRealVec p (x j)) =
          dyadicToRealVec p '' Set.range x := by
        ext y; simp [Set.mem_range]
      rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ (fun j ↦ dyadicToRealVec p (x j))
        (Fintype.card_fin (n + 1)), hsp, ← dyadicDim_def, hxdim]
    let f : (Fin n → DyadicRat) →ᵃ[DyadicRat] (Fin p → DyadicRat) :=
      { toFun := fun v ↦ (∑ i : Fin n, v i • (x i.succ - x 0)) + x 0
        linear :=
          { toFun := fun v ↦ ∑ i : Fin n, v i • (x i.succ - x 0)
            map_add' := fun u v ↦ by
              simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
            map_smul' := fun r v ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
        map_vadd' := fun q v ↦ by
          simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_smul,
            Finset.sum_add_distrib]
          abel }
    have hf_std : ∀ j : Fin (n + 1), f (stdDyadicSimplexVerts n j) = x j := by
      intro j
      cases j using Fin.cases with
      | zero => simp [f]
      | succ i =>
        simp only [f, stdDyadicSimplexVerts_succ, AffineMap.coe_mk]
        have hsum : ∑ k : Fin n, ((Pi.single i (1 : DyadicRat) : Fin n → DyadicRat) k) •
            (x k.succ - x 0) = x i.succ - x 0 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [Pi.single_eq_of_ne hki]
          · simp
        rw [hsum, sub_add_cancel]
    have hf_inj : Function.Injective f := by
      intro u v huv
      have hlin : f.linear (u - v) = 0 := by
        have h1 := f.linear_apply_vsub u v
        rw [huv, vsub_self, vsub_eq_sub] at h1
        exact h1
      have hsub : ∑ i : Fin n, (u i - v i) • (x i.succ - x 0) = 0 := hlin
      have hlinind := (affineIndependent_iff_linearIndependent_vsub DyadicRat x 0).mp hxind
      let w : {j : Fin (n + 1) // j ≠ 0} → DyadicRat :=
        fun j ↦ u (Fin.pred j.1 j.2) - v (Fin.pred j.1 j.2)
      have hsumw : ∑ j : {j : Fin (n + 1) // j ≠ 0}, w j • (x j.1 -ᵥ x 0) = 0 := by
        let eq0 : Fin n ≃ {j : Fin (n + 1) // j ≠ 0} :=
          { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
            invFun := fun j ↦ Fin.pred j.1 j.2
            left_inv := fun i ↦ Fin.pred_succ i
            right_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (Fin.succ_pred j hj) }
        rw [← Equiv.sum_comp eq0]
        simpa [eq0, w, vsub_eq_sub] using hsub
      have hw0 := linearIndependent_iff'.mp hlinind Finset.univ w (by simpa using hsumw)
      ext i
      have hi := hw0 ⟨i.succ, Fin.succ_ne_zero i⟩ (Finset.mem_univ _)
      simp only [w, Fin.pred_succ, sub_eq_zero] at hi
      exact congrArg (fun d : DyadicRat ↦ (d : ℚ)) hi
    have himg : f '' (stdDyadicSimplex n : Set (Fin n → DyadicRat)) = C := by
      rw [← hCeq]
      apply Set.Subset.antisymm
      · rintro _ ⟨v, hv, rfl⟩
        refine dyadicClosure_induction (S := Set.range (stdDyadicSimplexVerts n))
          (p := fun u ↦ f u ∈ dyadicClosure (Set.range x))
          (fun u ⟨j, hj⟩ ↦ by rw [← hj, hf_std]; exact subset_dyadicClosure _ ⟨j, rfl⟩)
          (fun a b ha hb ↦ by
            rw [affineMap_dyadicMid f]
            exact (dyadicClosure _).mid_mem ha hb) hv
      · intro y hy
        refine dyadicClosure_induction (S := Set.range x)
          (p := fun z ↦ z ∈ f '' (stdDyadicSimplex n : Set (Fin n → DyadicRat)))
          (fun z ⟨j, hj⟩ ↦ ⟨stdDyadicSimplexVerts n j,
            subset_dyadicClosure _ ⟨j, rfl⟩, by rw [hf_std, hj]⟩)
          (fun a b ⟨u, hu, hua⟩ ⟨v, hv, hvb⟩ ↦ ⟨dyadicMid u v,
            (stdDyadicSimplex n).mid_mem hu hv, by
            rw [affineMap_dyadicMid f, hua, hvb]⟩) hy
    exact ⟨(DyadicGroupoidEquiv.ofInjectiveAffineMap f hf_inj himg).symm⟩

private lemma extremePoints_convexHull_range_of_affineIndependent {p n : ℕ}
    {v : Fin (n + 1) → Fin p → ℝ} (hv : AffineIndependent ℝ v) :
    (convexHull ℝ (Set.range v)).extremePoints ℝ = Set.range v := by
  classical
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  rintro _ ⟨j, rfl⟩
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ _ ⟨j, rfl⟩, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
  have hrep : ∀ x ∈ convexHull ℝ (Set.range v),
      ∃ w : Fin (n + 1) → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • v i = x := by
    intro x hx
    have hx' : x ∈ convexHull ℝ
        ((Finset.univ.image v : Finset (Fin p → ℝ)) : Set (Fin p → ℝ)) := by
      simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hx
    rw [Finset.convexHull_eq] at hx'
    obtain ⟨u, hu0, hu1, rfl⟩ := hx'
    refine ⟨fun i ↦ u (v i),
      fun i ↦ hu0 (v i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_, ?_⟩
    · rw [← hu1]
      exact (Finset.sum_image fun a _ b _ hab ↦ hv.injective hab).symm
    · rw [Finset.centerMass_eq_of_sum_1 _ id hu1]
      exact (Finset.sum_image (f := fun y ↦ u y • y)
        fun a _ b _ hab ↦ hv.injective hab).symm
  obtain ⟨w₁, hw₁0, hw₁1, rfl⟩ := hrep x₁ hx₁
  obtain ⟨w₂, hw₂0, hw₂1, rfl⟩ := hrep x₂ hx₂
  rw [mem_openSegment_iff_div] at hseg
  obtain ⟨a, b, ha0, hb0, hab⟩ := hseg
  have hab_pos : 0 < a + b := add_pos ha0 hb0
  let s : ℝ := a / (a + b)
  let t : ℝ := b / (a + b)
  have hs0 : 0 < s := div_pos ha0 hab_pos
  have ht0 : 0 < t := div_pos hb0 hab_pos
  have hst1 : s + t = 1 := by
    dsimp [s, t]
    rw [← add_div, div_self hab_pos.ne']
  let c : Fin (n + 1) → ℝ := fun i ↦ s * w₁ i + t * w₂ i
  have hc1 : ∑ i, c i = 1 := by
    simp only [c, Finset.sum_add_distrib, ← Finset.mul_sum, hw₁1, hw₂1, mul_one]
    exact hst1
  have hcomb : ∑ i, c i • v i = v j := by
    simp only [c, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    exact hab
  have hzero : ∑ i : Fin (n + 1), c i • (v i -ᵥ v j) = 0 := by
    simp only [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, hcomb, ← Finset.sum_smul,
      hc1, one_smul, sub_self]
  have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ v j).mp hv
  let c' : {i : Fin (n + 1) // i ≠ j} → ℝ := fun i ↦ c i.1
  have hsum_sub : ∑ i : {i : Fin (n + 1) // i ≠ j}, c' i • (v i.1 -ᵥ v j) = 0 := by
    have h1 : ∑ i ∈ Finset.univ.erase j, c i • (v i -ᵥ v j) =
        ∑ i : {i : Fin (n + 1) // i ≠ j}, c' i • (v i.1 -ᵥ v j) := by
      refine (Finset.sum_bij (fun (i : {i : Fin (n + 1) // i ≠ j}) _ ↦ i.1)
        (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
        (fun a _ b _ hab ↦ Subtype.ext hab)
        (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [← h1]
    have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ c i • (v i -ᵥ v j))
      (Finset.mem_univ j)
    simp only [vsub_self, smul_zero, zero_add] at h2
    exact h2.symm ▸ hzero
  have hc'_zero := linearIndependent_iff'.mp hlin Finset.univ c' (by simpa using hsum_sub)
  have hw_zero : ∀ i ≠ j, w₁ i = 0 ∧ w₂ i = 0 := by
    intro i hi
    have hci : s * w₁ i + t * w₂ i = 0 := hc'_zero ⟨i, hi⟩ (Finset.mem_univ _)
    have h1 : 0 ≤ s * w₁ i := mul_nonneg hs0.le (hw₁0 i)
    have h2 : 0 ≤ t * w₂ i := mul_nonneg ht0.le (hw₂0 i)
    have hsw1 : s * w₁ i = 0 := by linarith
    have htw2 : t * w₂ i = 0 := by linarith
    exact ⟨(mul_eq_zero.mp hsw1).resolve_left hs0.ne',
      (mul_eq_zero.mp htw2).resolve_left ht0.ne'⟩
  have hw1j : w₁ j = 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ w₁ (Finset.mem_univ j)
    have hrest : ∑ i ∈ Finset.univ.erase j, w₁ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ (hw_zero i (Finset.ne_of_mem_erase hi)).1
    rw [hrest, add_zero] at hsplit
    exact hsplit.trans hw₁1
  have hw2j : w₂ j = 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ w₂ (Finset.mem_univ j)
    have hrest : ∑ i ∈ Finset.univ.erase j, w₂ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ (hw_zero i (Finset.ne_of_mem_erase hi)).2
    rw [hrest, add_zero] at hsplit
    exact hsplit.trans hw₂1
  refine ⟨?_, ?_⟩
  · have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ w₁ i • v i) (Finset.mem_univ j)
    have hrest : ∑ i ∈ Finset.univ.erase j, w₁ i • v i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [(hw_zero i (Finset.ne_of_mem_erase hi)).1, zero_smul]
    rw [← hsplit, hrest, add_zero, hw1j, one_smul]
  · have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ w₂ i • v i) (Finset.mem_univ j)
    have hrest : ∑ i ∈ Finset.univ.erase j, w₂ i • v i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [(hw_zero i (Finset.ne_of_mem_erase hi)).2, zero_smul]
    rw [← hsplit, hrest, add_zero, hw2j, one_smul]

/-- **Lemma 2.13 (`L:simp`, 3-way equivalence)**: For an $n$-dimensional algebraic dyadic
convex set $C \subseteq \mathbb{D}^p$ ($n > 0$), the following are equivalent:
1. $C$ is isomorphic as a `DyadicGroupoid` to `stdDyadicSimplex n`;
2. $C$ is $(n + 1)$-generated (`IsMinimallyGeneratedBy C (n + 1)`);
3. $C$ is generated by its $n + 1$ vertices (`extremePoints ℝ (realConvHull C)`). -/
theorem isDyadicGroupoidEquiv_stdDyadicSimplex_tfae {p n : ℕ} (hn : 0 < n)
    (C : DyadicGroupoid (Fin p → DyadicRat))
    (hdim : dyadicDim (C : Set (Fin p → DyadicRat)) = n) :
    [ Nonempty (DyadicGroupoidEquiv C (stdDyadicSimplex n)),
      IsMinimallyGeneratedBy C (n + 1),
      ∃ S : Finset (Fin p → DyadicRat), S.card = n + 1 ∧
        dyadicToRealVec p '' (S : Set (Fin p → DyadicRat)) =
          (realConvHull (C : Set (Fin p → DyadicRat))).extremePoints ℝ ∧
        (dyadicClosure (S : Set (Fin p → DyadicRat)) : Set (Fin p → DyadicRat)) = C ].TFAE := by
  classical
  have hCne : (C : Set (Fin p → DyadicRat)).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    rw [hem, dyadicDim_def, Set.image_empty, vectorSpan_empty, finrank_bot] at hdim
    omega
  tfae_have 1 ↔ 2 := isDyadicGroupoidEquiv_stdDyadicSimplex_iff hn C hdim
  tfae_have 2 → 3 := by
    rintro ⟨⟨S, hScard, hSgen⟩, _⟩
    let eqv : Fin (n + 1) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hScard)).symm
    let x : Fin (n + 1) → Fin p → DyadicRat := fun j ↦ (eqv j).1
    have hxrange : Set.range x = (S : Set (Fin p → DyadicRat)) := by
      ext y
      simp only [Set.mem_range, Finset.mem_coe, x]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eqv j).2, fun hy ↦ ⟨eqv.symm ⟨y, hy⟩, by simp⟩⟩
    have hCeq : (dyadicClosure (Set.range x) : Set (Fin p → DyadicRat)) = C := by
      rw [hxrange, hSgen]
    have hxdim : dyadicDim (Set.range x) = n := by
      rw [← dyadicDim_dyadicClosure, hCeq, hdim]
    have hxindR : AffineIndependent ℝ (fun j ↦ dyadicToRealVec p (x j)) := by
      have hsp : Set.range (fun j ↦ dyadicToRealVec p (x j)) =
          dyadicToRealVec p '' Set.range x := by
        ext y; simp [Set.mem_range]
      rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ (fun j ↦ dyadicToRealVec p (x j))
        (Fintype.card_fin (n + 1)), hsp, ← dyadicDim_def, hxdim]
    have hrc_eq : realConvHull (C : Set (Fin p → DyadicRat)) =
        convexHull ℝ (Set.range fun j ↦ dyadicToRealVec p (x j)) := by
      rw [← hSgen, realConvHull_dyadicClosure, realConvHull_def, ← hxrange]
      congr 1
      ext y
      simp [Set.mem_range]
    refine ⟨S, hScard, ?_, hSgen⟩
    rw [hrc_eq, extremePoints_convexHull_range_of_affineIndependent hxindR, ← hxrange]
    ext y
    simp [Set.mem_range]
  tfae_have 3 → 2 := by
    rintro ⟨S, hScard, _, hSgen⟩
    refine ⟨⟨S, hScard, hSgen⟩, fun ⟨T, hTlt, hTgen⟩ ↦ ?_⟩
    have hTge := dyadicDim_add_one_le_card_of_dyadicClosure_eq hCne hdim hTgen
    omega
  tfae_finish

/-! ### Section 2.5: Extending groupoid isomorphisms to `GA(n, D)` -/

private lemma affineMap_of_dyadicGroupoidEquiv_contains_simplex {n : ℕ} (hn : 0 < n)
    {A B : DyadicGroupoid (Fin n → DyadicRat)}
    (a : Fin n → DyadicRat) (k : ℕ)
    (hsub : (dyadicClosure (Set.range fun j ↦
      a + dyadicHalf ^ k • stdDyadicSimplexVerts n j) : Set (Fin n → DyadicRat)) ⊆
      (A : Set (Fin n → DyadicRat)))
    (ψ : DyadicGroupoidEquiv A B) :
    ∃ f : (Fin n → DyadicRat) →ᵃ[DyadicRat] (Fin n → DyadicRat),
      ∀ x : A, f x.1 = (ψ x).1 := by
  classical
  let v : Fin (n + 1) → Fin n → DyadicRat :=
    fun j ↦ a + dyadicHalf ^ k • stdDyadicSimplexVerts n j
  let S : DyadicGroupoid (Fin n → DyadicRat) := dyadicClosure (Set.range v)
  let eS : DyadicAffineEquiv n :=
    { toFun := fun u ↦ a + dyadicHalf ^ k • u
      invFun := fun u ↦ (2 : DyadicRat) ^ k • (u - a)
      left_inv := fun u ↦ by
        ext i
        simp only [add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← mul_pow, two_mul_dyadicHalf, one_pow, one_mul]
      right_inv := fun u ↦ by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [← mul_assoc, ← mul_pow, dyadicHalf_mul_two, one_pow, one_mul, add_sub_cancel]
      linear :=
        { toFun := fun u ↦ dyadicHalf ^ k • u
          invFun := fun u ↦ (2 : DyadicRat) ^ k • u
          map_add' := fun x y ↦ smul_add _ x y
          map_smul' := fun r x ↦ by simp only [RingHom.id_apply]; rw [smul_comm]
          left_inv := fun u ↦ by
            ext i
            simp only [Pi.smul_apply, smul_eq_mul]
            rw [← mul_assoc, ← mul_pow, two_mul_dyadicHalf, one_pow, one_mul]
          right_inv := fun u ↦ by
            ext i
            simp only [Pi.smul_apply, smul_eq_mul]
            rw [← mul_assoc, ← mul_pow, dyadicHalf_mul_two, one_pow, one_mul] }
      map_vadd' := fun p u ↦ by
        change a + dyadicHalf ^ k • (u + p) = dyadicHalf ^ k • u + (a + dyadicHalf ^ k • p)
        rw [smul_add]; abel }
  have hv_mem : ∀ j : Fin (n + 1), v j ∈ A := fun j ↦ hsub (subset_dyadicClosure _ ⟨j, rfl⟩)
  let w : Fin (n + 1) → Fin n → DyadicRat := fun j ↦ (ψ ⟨v j, hv_mem j⟩).1
  let f : (Fin n → DyadicRat) →ᵃ[DyadicRat] (Fin n → DyadicRat) :=
    (algebraicSimplexMap w).comp eS.symm.toAffineMap
  have hf_std : ∀ j : Fin (n + 1), f (v j) = w j := fun j ↦ by
    have hev : eS.symm (v j) = stdDyadicSimplexVerts n j := eS.symm_apply_apply _
    change algebraicSimplexMap w (eS.symm (v j)) = w j
    rw [hev, algebraicSimplexMap_std]
  have hS_eq : (S : Set (Fin n → DyadicRat)) =
      eS '' (stdDyadicSimplex n : Set (Fin n → DyadicRat)) := by
    have hr : Set.range v = eS '' Set.range (stdDyadicSimplexVerts n) := by
      ext u; simp [v, eS]
    rw [show S = dyadicClosure (Set.range v) from rfl, hr, stdDyadicSimplex_def,
      image_dyadicClosure_of_affineEquiv eS]
  have hf_on_S : ∀ x : A, x.1 ∈ S → f x.1 = (ψ x).1 := by
    intro x hxS
    have hxp : x.1 ∈ dyadicClosure (Set.range v) := hxS
    have hex : ∃ hxA : x.1 ∈ A, f x.1 = (ψ ⟨x.1, hxA⟩).1 := by
      refine dyadicClosure_induction (S := Set.range v)
        (p := fun z ↦ ∃ hzA : z ∈ A, f z = (ψ ⟨z, hzA⟩).1)
        (fun z ⟨j, hj⟩ ↦ ⟨hj ▸ hv_mem j, by subst hj; exact hf_std j⟩)
        (fun u₁ u₂ ⟨hu₁, hfu₁⟩ ⟨hu₂, hfu₂⟩ ↦ ⟨A.mid_mem hu₁ hu₂, by
          rw [affineMap_dyadicMid f, hfu₁, hfu₂, ← ψ.map_mid ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩]⟩) hxp
    have heq : (⟨x.1, hex.1⟩ : A) = x := Subtype.ext rfl
    rw [← heq]
    exact hex.2
  obtain ⟨m, hm⟩ := exists_nat_gt (n : ℝ)
  let c₀_std : Fin n → DyadicRat := fun _ ↦ dyadicHalf ^ (m + 1)
  have hc₀_pos : 0 < dyadicToReal (dyadicHalf ^ (m + 1)) := by
    rw [map_pow, dyadicToReal_dyadicHalf]; positivity
  have hsum_c₀ : (∑ _i : Fin n, dyadicToReal (dyadicHalf ^ (m + 1))) < 1 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, map_pow,
      dyadicToReal_dyadicHalf]
    have hpow : (n : ℝ) < (2 : ℝ) ^ (m + 1) := by
      have h1 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := m + 1)).le
      linarith
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact hpow
  let c₀ : Fin n → DyadicRat := eS c₀_std
  have hc₀_S : c₀ ∈ S := by
    change c₀ ∈ (S : Set (Fin n → DyadicRat))
    rw [hS_eq]
    refine ⟨c₀_std, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_stdDyadicSimplex_iff]
    refine ⟨fun _ ↦ by rw [← dyadicToReal_le_iff, map_zero]; exact hc₀_pos.le, ?_⟩
    rw [← dyadicToReal_le_iff, map_sum, map_one]
    exact hsum_c₀.le
  have hc₀_A : c₀ ∈ A := hsub hc₀_S
  refine ⟨f, fun x ↦ ?_⟩
  have hex_r : ∃ r : ℕ, (1 - dyadicHalf ^ r) • c₀ + dyadicHalf ^ r • x.1 ∈ S := by
    let diff : Fin n → ℝ := dyadicToRealVec n (eS.symm x.1) - dyadicToRealVec n c₀_std
    let δ : ℝ := min (dyadicToReal (dyadicHalf ^ (m + 1)))
      (1 - ∑ _i : Fin n, dyadicToReal (dyadicHalf ^ (m + 1)))
    have hδ_pos : 0 < δ := lt_min hc₀_pos (sub_pos.mpr hsum_c₀)
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt
      (show 0 < δ / (2 * (n : ℝ) * (1 + ‖diff‖)) by positivity)
    refine ⟨r + 1, ?_⟩
    change (1 - dyadicHalf ^ (r + 1)) • c₀ + dyadicHalf ^ (r + 1) • x.1 ∈
      (S : Set (Fin n → DyadicRat))
    rw [hS_eq]
    have himg_eq : (1 - dyadicHalf ^ (r + 1)) • c₀ + dyadicHalf ^ (r + 1) • x.1 =
        eS ((1 - dyadicHalf ^ (r + 1)) • c₀_std + dyadicHalf ^ (r + 1) • eS.symm x.1) := by
      let q : DyadicRat := dyadicHalf ^ (r + 1)
      have hlin : (1 - q) • eS c₀_std + q • eS (eS.symm x.1) =
          eS ((1 - q) • c₀_std + q • eS.symm x.1) := by
        refine funext fun i ↦ Subtype.ext ?_
        change (((1 - q) * (a i + dyadicHalf ^ k * c₀_std i) +
            q * (a i + dyadicHalf ^ k * (eS.symm x.1) i) : DyadicRat) : ℚ) =
          (((a i + dyadicHalf ^ k * ((1 - q) * c₀_std i + q * (eS.symm x.1) i)) :
            DyadicRat) : ℚ)
        push_cast
        ring
      simpa [c₀, eS.apply_symm_apply] using hlin
    rw [himg_eq]
    refine ⟨(1 - dyadicHalf ^ (r + 1)) • c₀_std + dyadicHalf ^ (r + 1) • eS.symm x.1, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_stdDyadicSimplex_iff]
    have hpow_lt : (1 : ℝ) / (2 : ℝ) ^ (r + 1) <
        δ / (2 * (n : ℝ) * (1 + ‖diff‖)) := by
      have h1 : (r : ℝ) + 1 ≤ (2 : ℝ) ^ (r + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := r + 1)).le
      have h2 : (1 : ℝ) / (2 : ℝ) ^ (r + 1) ≤ 1 / ((r : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) h1
      exact lt_of_le_of_lt h2 hr
    have hcoord_le : ∀ i : Fin n,
        (1 / (2 : ℝ) ^ (r + 1)) * |diff i| < δ / (2 * (n : ℝ)) := by
      intro i
      have hdi : |diff i| ≤ ‖diff‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm diff i
      have h1n : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hM : 0 < 1 + ‖diff‖ := by positivity
      calc (1 / (2 : ℝ) ^ (r + 1)) * |diff i|
          ≤ (1 / (2 : ℝ) ^ (r + 1)) * (1 + ‖diff‖) := by gcongr; linarith
        _ < (δ / (2 * (n : ℝ) * (1 + ‖diff‖))) * (1 + ‖diff‖) :=
            mul_lt_mul_of_pos_right hpow_lt hM
        _ = δ / (2 * (n : ℝ)) := by field_simp
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [← dyadicToReal_le_iff, map_zero, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_sub, map_one, map_pow,
        dyadicToReal_dyadicHalf]
      have hdiffi : dyadicToReal (eS.symm x.1 i) - dyadicToReal (c₀_std i) = diff i := rfl
      have hci : dyadicToReal (c₀_std i) = dyadicToReal (dyadicHalf ^ (m + 1)) := rfl
      have hle_abs := hcoord_le i
      have hle_delta : δ / (2 * (n : ℝ)) ≤ dyadicToReal (dyadicHalf ^ (m + 1)) := by
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        calc δ / (2 * (n : ℝ)) ≤ δ / 2 := by gcongr; linarith
          _ ≤ δ := by linarith
          _ ≤ dyadicToReal (dyadicHalf ^ (m + 1)) := min_le_left _ _
      have hcalc : (1 - (1 : ℝ) / (2 : ℝ) ^ (r + 1)) * dyadicToReal (c₀_std i) +
            ((1 : ℝ) / (2 : ℝ) ^ (r + 1)) * dyadicToReal (eS.symm x.1 i) =
          dyadicToReal (dyadicHalf ^ (m + 1)) + ((1 : ℝ) / (2 : ℝ) ^ (r + 1)) * diff i := by
        rw [← hdiffi, hci]; ring
      rw [show (1 / 2 : ℝ) ^ (r + 1) = (1 : ℝ) / (2 : ℝ) ^ (r + 1) from by rw [div_pow, one_pow],
        hcalc]
      have hneg : -((1 : ℝ) / (2 : ℝ) ^ (r + 1) * |diff i|) ≤
          (1 : ℝ) / (2 : ℝ) ^ (r + 1) * diff i := by
        have hmul := mul_le_mul_of_nonneg_left (neg_abs_le (diff i))
          (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ (r + 1))
        linarith
      linarith [hneg, hle_abs, hle_delta]
    · rw [← dyadicToReal_le_iff, map_sum, map_one]
      have hsum_eq : ∑ i : Fin n, dyadicToReal
            (((1 - dyadicHalf ^ (r + 1)) • c₀_std + dyadicHalf ^ (r + 1) • eS.symm x.1) i) =
          (∑ _i : Fin n, dyadicToReal (dyadicHalf ^ (m + 1))) +
            ((1 : ℝ) / (2 : ℝ) ^ (r + 1)) * ∑ i : Fin n, diff i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_add,
          map_mul, map_mul, map_sub, map_one, map_pow, dyadicToReal_dyadicHalf,
          show (1 / 2 : ℝ) ^ (r + 1) = (1 : ℝ) / (2 : ℝ) ^ (r + 1) from by rw [div_pow, one_pow]]
        have hdiffi : dyadicToReal (eS.symm x.1 i) - dyadicToReal (c₀_std i) = diff i := rfl
        have hci : dyadicToReal (c₀_std i) = dyadicToReal (dyadicHalf ^ (m + 1)) := rfl
        rw [← hdiffi, hci]; ring
      rw [hsum_eq]
      have hsum_bound : (1 / (2 : ℝ) ^ (r + 1)) * ∑ i : Fin n, diff i ≤ δ / 2 := by
        calc (1 / (2 : ℝ) ^ (r + 1)) * ∑ i : Fin n, diff i
            ≤ (1 / (2 : ℝ) ^ (r + 1)) * ∑ i : Fin n, |diff i| := by
                gcongr; exact le_abs_self _
          _ = ∑ i : Fin n, (1 / (2 : ℝ) ^ (r + 1)) * |diff i| := by rw [Finset.mul_sum]
          _ ≤ ∑ _i : Fin n, (δ / (2 * (n : ℝ))) :=
              Finset.sum_le_sum fun i _ ↦ (hcoord_le i).le
          _ = (n : ℝ) * (δ / (2 * (n : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = δ / 2 := by
              have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
              field_simp
      have hdelta_le : δ ≤ 1 - ∑ _i : Fin n, dyadicToReal (dyadicHalf ^ (m + 1)) :=
        min_le_right _ _
      linarith
  obtain ⟨r, hrS⟩ := hex_r
  let iter : ℕ → A := fun s ↦
    ⟨(1 - dyadicHalf ^ s) • c₀ + dyadicHalf ^ s • x.1, by
      have h0 : 0 ≤ dyadicHalf ^ s := by
        rw [← dyadicToReal_le_iff, map_zero, map_pow, dyadicToReal_dyadicHalf]; positivity
      have h1 : dyadicHalf ^ s ≤ 1 := by
        rw [← dyadicToReal_le_iff, map_one, map_pow, dyadicToReal_dyadicHalf]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      exact A.combo_mem hc₀_A x.2 h0 h1⟩
  have hiter_step : ∀ s : ℕ, (iter (s + 1)).1 = dyadicMid c₀ (iter s).1 := fun s ↦ by
    refine funext fun i ↦ ?_
    simp only [iter, dyadicMid_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
    have h2 : dyadicHalf + dyadicHalf = (1 : DyadicRat) := dyadicHalf_add_dyadicHalf
    calc (1 - dyadicHalf ^ s * dyadicHalf) * c₀ i + dyadicHalf ^ s * dyadicHalf * x.1 i
        = (dyadicHalf + dyadicHalf - dyadicHalf ^ s * dyadicHalf) * c₀ i +
            dyadicHalf ^ s * dyadicHalf * x.1 i := by rw [h2]
      _ = dyadicHalf * (c₀ i + ((1 - dyadicHalf ^ s) * c₀ i + dyadicHalf ^ s * x.1 i)) := by
          ring
  have hback : ∀ s : ℕ, f (iter (s + 1)).1 = (ψ (iter (s + 1))).1 →
      f (iter s).1 = (ψ (iter s)).1 := by
    intro s hs
    have hlhs : f (iter (s + 1)).1 = dyadicMid (f c₀) (f (iter s).1) := by
      rw [hiter_step s, affineMap_dyadicMid f]
    have hrhs : (ψ (iter (s + 1))).1 = dyadicMid (ψ ⟨c₀, hc₀_A⟩).1 (ψ (iter s)).1 := by
      have hmidA : iter (s + 1) = ⟨dyadicMid c₀ (iter s).1, A.mid_mem hc₀_A (iter s).2⟩ :=
        Subtype.ext (hiter_step s)
      rw [hmidA]
      exact ψ.map_mid ⟨c₀, hc₀_A⟩ (iter s)
    rw [hlhs, hrhs, hf_on_S ⟨c₀, hc₀_A⟩ hc₀_S] at hs
    exact dyadicMid_left_cancel hs
  have hbase : f (iter r).1 = (ψ (iter r)).1 := hf_on_S (iter r) hrS
  have hind_down : ∀ t : ℕ, t ≤ r → f (iter (r - t)).1 = (ψ (iter (r - t))).1 := by
    intro t
    induction t with
    | zero => intro _; simpa using hbase
    | succ t ih =>
      intro ht
      have hsucc : r - t = (r - (t + 1)) + 1 := by omega
      apply hback (r - (t + 1))
      rw [← hsucc]
      exact ih (by omega)
  have h0 := hind_down r le_rfl
  have hiter0 : iter 0 = x := by
    apply Subtype.ext
    simp [iter]
  simpa [hiter0] using h0

private lemma affineMap_eq_id_of_fixes_simplex {n : ℕ}
    (h : (Fin n → DyadicRat) →ᵃ[DyadicRat] (Fin n → DyadicRat))
    (a : Fin n → DyadicRat) (k : ℕ)
    (hverts : ∀ j : Fin (n + 1), h (a + dyadicHalf ^ k • stdDyadicSimplexVerts n j) =
      a + dyadicHalf ^ k • stdDyadicSimplexVerts n j) :
    ∀ x : Fin n → DyadicRat, h x = x := by
  have hha : h a = a := by simpa using hverts 0
  have hlin : ∀ i : Fin n, h.linear (Pi.single i (1 : DyadicRat)) = Pi.single i 1 := by
    intro i
    have hsucc := hverts i.succ
    rw [stdDyadicSimplexVerts_succ] at hsucc
    have hv := h.linear_apply_vsub (a + dyadicHalf ^ k • Pi.single i 1) a
    rw [hsucc, hha, vsub_eq_sub, add_sub_cancel_left] at hv
    have h2k := congrArg ((2 : DyadicRat) ^ k • ·) hv
    rw [← map_smul, smul_smul, ← mul_pow, two_mul_dyadicHalf, one_pow, one_smul] at h2k
    exact h2k
  have hlin_y : ∀ y : Fin n → DyadicRat, h.linear y = y := by
    intro y
    have hy_sum : y = ∑ i : Fin n, y i • Pi.single i (1 : DyadicRat) := by
      ext m; simp [Pi.single_apply]
    conv_lhs => rw [hy_sum, map_sum]
    conv_rhs => rw [hy_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hlin i]
  intro x
  have hv := h.linear_apply_vsub x a
  rw [hha, vsub_eq_sub] at hv
  have hmap_x : h x = h.linear (x - a) + a := eq_add_of_sub_eq hv.symm
  rw [hmap_x, hlin_y (x - a), sub_add_cancel]

/-- Any `DyadicGroupoidEquiv` between two subgroupoids `G₁, G₂` of `Fin n → DyadicRat` (`n > 0`)
such that each contains an `n`-dimensional geometric dyadic simplex extends uniquely to a
`DyadicAffineEquiv n`. This applies in particular to all `n`-dimensional dyadic polytopes and
semipolytopes (Section 2.5). -/
theorem DyadicGroupoidEquiv.exists_dyadicAffineEquiv_of_contains_simplex {n : ℕ} (hn : 0 < n)
    {G₁ G₂ : DyadicGroupoid (Fin n → DyadicRat)}
    (hS₁ : ∃ (a₁ : Fin n → DyadicRat) (k₁ : ℕ),
      (dyadicClosure (Set.range fun j ↦
        a₁ + dyadicHalf ^ k₁ • stdDyadicSimplexVerts n j) : Set (Fin n → DyadicRat)) ⊆
        (G₁ : Set (Fin n → DyadicRat)))
    (hS₂ : ∃ (a₂ : Fin n → DyadicRat) (k₂ : ℕ),
      (dyadicClosure (Set.range fun j ↦
        a₂ + dyadicHalf ^ k₂ • stdDyadicSimplexVerts n j) : Set (Fin n → DyadicRat)) ⊆
        (G₂ : Set (Fin n → DyadicRat)))
    (φ : DyadicGroupoidEquiv G₁ G₂) :
    ∃ e : DyadicAffineEquiv n,
      (∀ x : G₁, e x.1 = (φ x).1) ∧ e '' (G₁ : Set (Fin n → DyadicRat)) = (G₂ : Set _) := by
  classical
  obtain ⟨a₁, k₁, h1⟩ := hS₁
  obtain ⟨a₂, k₂, h2⟩ := hS₂
  obtain ⟨f, hf⟩ := affineMap_of_dyadicGroupoidEquiv_contains_simplex hn a₁ k₁ h1 φ
  obtain ⟨g, hg⟩ := affineMap_of_dyadicGroupoidEquiv_contains_simplex hn a₂ k₂ h2 φ.symm
  have hgf_on_S1 : ∀ x ∈ (dyadicClosure (Set.range fun j ↦
      a₁ + dyadicHalf ^ k₁ • stdDyadicSimplexVerts n j) : Set (Fin n → DyadicRat)),
      g (f x) = x := fun x hx ↦ by
    have hxG1 : x ∈ G₁ := h1 hx
    rw [hf ⟨x, hxG1⟩, hg (φ ⟨x, hxG1⟩)]
    exact congrArg Subtype.val (φ.left_inv_apply ⟨x, hxG1⟩)
  have hfg_on_S2 : ∀ y ∈ (dyadicClosure (Set.range fun j ↦
      a₂ + dyadicHalf ^ k₂ • stdDyadicSimplexVerts n j) : Set (Fin n → DyadicRat)),
      f (g y) = y := fun y hy ↦ by
    have hyG2 : y ∈ G₂ := h2 hy
    rw [hg ⟨y, hyG2⟩, hf (φ.symm ⟨y, hyG2⟩)]
    exact congrArg Subtype.val (φ.right_inv_apply ⟨y, hyG2⟩)
  have hgf_id : ∀ x, g (f x) = x :=
    affineMap_eq_id_of_fixes_simplex (g.comp f) a₁ k₁
      fun j ↦ hgf_on_S1 _ (subset_dyadicClosure _ ⟨j, rfl⟩)
  have hfg_id : ∀ y, f (g y) = y :=
    affineMap_eq_id_of_fixes_simplex (f.comp g) a₂ k₂
      fun j ↦ hfg_on_S2 _ (subset_dyadicClosure _ ⟨j, rfl⟩)
  have hgf0 : g (f 0) = 0 := hgf_id 0
  have hfg0 : f (g 0) = 0 := hfg_id 0
  let e : DyadicAffineEquiv n :=
    { toFun := f
      invFun := g
      left_inv := hgf_id
      right_inv := hfg_id
      linear :=
        { toLinearMap := f.linear
          invFun := g.linear
          left_inv := fun v ↦ by
            have h1 := congrArg (fun z ↦ z - g (f 0)) (hgf_id v)
            have hf0 : f v = f.linear v + f 0 := by
              have hv := f.linear_apply_vsub v 0
              rw [vsub_eq_sub, sub_zero] at hv
              exact eq_add_of_sub_eq hv.symm
            have hg_add : g (f.linear v + f 0) = g.linear (f.linear v) + g (f 0) := by
              have hv := g.linear_apply_vsub (f.linear v + f 0) (f 0)
              rw [vsub_eq_sub, add_sub_cancel_right] at hv
              exact eq_add_of_sub_eq hv.symm
            rw [hf0, hg_add, hgf0, sub_zero] at h1
            simpa using h1
          right_inv := fun v ↦ by
            have h1 := congrArg (fun z ↦ z - f (g 0)) (hfg_id v)
            have hg0 : g v = g.linear v + g 0 := by
              have hv := g.linear_apply_vsub v 0
              rw [vsub_eq_sub, sub_zero] at hv
              exact eq_add_of_sub_eq hv.symm
            have hf_add : f (g.linear v + g 0) = f.linear (g.linear v) + f (g 0) := by
              have hv := f.linear_apply_vsub (g.linear v + g 0) (g 0)
              rw [vsub_eq_sub, add_sub_cancel_right] at hv
              exact eq_add_of_sub_eq hv.symm
            rw [hg0, hf_add, hfg0, sub_zero] at h1
            simpa using h1 }
      map_vadd' := f.map_vadd }
  refine ⟨e, hf, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hxG1, rfl⟩
    change f x ∈ G₂
    rw [hf ⟨x, hxG1⟩]
    exact (φ ⟨x, hxG1⟩).2
  · intro hyG2
    refine ⟨g y, ?_, hfg_id y⟩
    change g y ∈ G₁
    rw [hg ⟨y, hyG2⟩]
    exact (φ.symm ⟨y, hyG2⟩).2

/-- Helper: every nonempty geometric dyadic convex set of full dimension `n > 0` contains a
translate-dilate of `stdDyadicSimplex n`, hence satisfies the hypothesis of
`exists_dyadicAffineEquiv_of_contains_simplex`. -/
theorem exists_subsimplex_of_isGeometric_dyadicDim {n : ℕ} (hn : 0 < n)
    {C : Set (Fin n → DyadicRat)} (hCne : C.Nonempty) (hCgeom : IsGeometricDyadic C)
    (hCdim : dyadicDim C = n) :
    ∃ (a : Fin n → DyadicRat) (k : ℕ),
      (dyadicClosure (Set.range fun j ↦
        a + dyadicHalf ^ k • stdDyadicSimplexVerts n j) : Set (Fin n → DyadicRat)) ⊆ C := by
  let G : DyadicGroupoid (Fin n → DyadicRat) :=
    ⟨C, fun hx hy ↦ hCgeom.mid_mem hx hy⟩
  obtain ⟨c₀, hc₀ne⟩ := hCne
  have hrc_ne : (realConvHull C).Nonempty :=
    ⟨dyadicToRealVec n c₀, subset_convexHull ℝ _ ⟨c₀, hc₀ne, rfl⟩⟩
  obtain ⟨p₀, hp₀int⟩ := hrc_ne.intrinsicInterior (convex_convexHull ℝ _)
  have hp₀_ev := hp₀int
  rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hp₀_ev
  have hsp_top : affineSpan ℝ (realConvHull C) = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin n → ℝ)
      (Fin n → ℝ) hrc_ne, ← direction_affineSpan, realConvHull_def, affineSpan_convexHull,
      direction_affineSpan]
    apply Submodule.eq_top_of_finrank_eq
    rw [← dyadicDim_def, hCdim, Module.finrank_fin_fun]
  have hnhds : ∀ᶠ y : Fin n → ℝ in nhds p₀, y ∈ realConvHull C := by
    filter_upwards [hp₀_ev.2] with y hy
    exact hy (hsp_top ▸ trivial)
  obtain ⟨ε, hεpos, hεball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨a, haC, ha_dist⟩ := exists_mem_dyadicGroupoid_near_convexHull (W := G)
    (intrinsicInterior_subset hp₀int) hεpos
  have ha_int : a ∈ dyadicInterior C := by
    rw [mem_dyadicInterior_iff, TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan DyadicRat C haC, subset_affineSpan ℝ _ (hεball ha_dist), ?_⟩
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp
      (Metric.isOpen_ball.mem_nhds ha_dist)
    exact Metric.mem_nhds_iff.mpr ⟨δ, hδpos, fun y hy _ ↦ hεball (hδsub hy)⟩
  obtain ⟨K, hK⟩ := exists_geometric_subsimplex_of_mem_interior hn hCgeom hCdim ha_int
  exact ⟨a, K, (hK K le_rfl).2.2⟩

/-- **Section 2.5**: Every `DyadicGroupoid` isomorphism between $n$-dimensional dyadic polytopes
in $\mathbb{D}^n$ ($n > 0$) extends to a dyadic affine equivalence in $\mathrm{GA}(n, \mathbb{D})$.
-/
theorem DyadicGroupoidEquiv.exists_dyadicAffineEquiv_of_isDyadicPolytope {n : ℕ} (hn : 0 < n)
    {P₁ P₂ : Set (Fin n → DyadicRat)} (hP₁ : IsDyadicPolytope P₁) (hP₂ : IsDyadicPolytope P₂)
    (hd₁ : dyadicDim P₁ = n) (hd₂ : dyadicDim P₂ = n)
    (φ : DyadicGroupoidEquiv hP₁.toDyadicGroupoid hP₂.toDyadicGroupoid) :
    ∃ e : DyadicAffineEquiv n, (∀ x : hP₁.toDyadicGroupoid, e x.1 = (φ x).1) ∧ e '' P₁ = P₂ := by
  have h1 : ∃ (a₁ : Fin n → DyadicRat) (k₁ : ℕ),
      (dyadicClosure (Set.range fun j ↦
        a₁ + dyadicHalf ^ k₁ • stdDyadicSimplexVerts n j) : Set (Fin n → DyadicRat)) ⊆
        (hP₁.toDyadicGroupoid : Set (Fin n → DyadicRat)) :=
    exists_subsimplex_of_isGeometric_dyadicDim hn hP₁.1 hP₁.2.1 hd₁
  have h2 : ∃ (a₂ : Fin n → DyadicRat) (k₂ : ℕ),
      (dyadicClosure (Set.range fun j ↦
        a₂ + dyadicHalf ^ k₂ • stdDyadicSimplexVerts n j) : Set (Fin n → DyadicRat)) ⊆
        (hP₂.toDyadicGroupoid : Set (Fin n → DyadicRat)) :=
    exists_subsimplex_of_isGeometric_dyadicDim hn hP₂.1 hP₂.2.1 hd₂
  exact DyadicGroupoidEquiv.exists_dyadicAffineEquiv_of_contains_simplex hn
    (G₁ := hP₁.toDyadicGroupoid) (G₂ := hP₂.toDyadicGroupoid) h1 h2 φ

/-- Uniqueness strengthening of
`DyadicGroupoidEquiv.exists_dyadicAffineEquiv_of_contains_simplex` (Section 2.5):
the extending dyadic affine equivalence $e \in \mathrm{GA}(n, \mathbb{D})$ is unique. -/
theorem DyadicGroupoidEquiv.existsUnique_dyadicAffineEquiv_of_contains_simplex
    {n : ℕ} (hn : 0 < n)
    {G₁ G₂ : DyadicGroupoid (Fin n → DyadicRat)}
    (hS₁ : ∃ (a₁ : Fin n → DyadicRat) (k₁ : ℕ),
      (dyadicClosure (Set.range fun j ↦
        a₁ + dyadicHalf ^ k₁ • stdDyadicSimplexVerts n j) : Set (Fin n → DyadicRat)) ⊆
        (G₁ : Set (Fin n → DyadicRat)))
    (hS₂ : ∃ (a₂ : Fin n → DyadicRat) (k₂ : ℕ),
      (dyadicClosure (Set.range fun j ↦
        a₂ + dyadicHalf ^ k₂ • stdDyadicSimplexVerts n j) : Set (Fin n → DyadicRat)) ⊆
        (G₂ : Set (Fin n → DyadicRat)))
    (φ : DyadicGroupoidEquiv G₁ G₂) :
    ∃! e : DyadicAffineEquiv n,
      (∀ x : G₁, e x.1 = (φ x).1) ∧ e '' (G₁ : Set (Fin n → DyadicRat)) = (G₂ : Set _) := by
  obtain ⟨e, he_eq, he_img⟩ :=
    DyadicGroupoidEquiv.exists_dyadicAffineEquiv_of_contains_simplex hn hS₁ hS₂ φ
  refine ⟨e, ⟨he_eq, he_img⟩, fun e' ⟨he'_eq, _⟩ ↦ ?_⟩
  obtain ⟨a₁, k₁, h1⟩ := hS₁
  have hfix : ∀ x : Fin n → DyadicRat,
      (e.symm.toAffineMap.comp e'.toAffineMap) x = x := by
    refine affineMap_eq_id_of_fixes_simplex _ a₁ k₁ fun j ↦ ?_
    have hjG : a₁ + dyadicHalf ^ k₁ • stdDyadicSimplexVerts n j ∈ G₁ :=
      h1 (subset_dyadicClosure _ ⟨j, rfl⟩)
    change e.symm (e' (a₁ + dyadicHalf ^ k₁ • stdDyadicSimplexVerts n j)) =
      a₁ + dyadicHalf ^ k₁ • stdDyadicSimplexVerts n j
    rw [he'_eq ⟨_, hjG⟩, ← he_eq ⟨_, hjG⟩, e.symm_apply_apply]
  apply AffineEquiv.ext
  intro x
  exact e.symm_apply_eq.mp (hfix x)

/-- **Section 2.5**: Every `DyadicGroupoid` isomorphism between $n$-dimensional dyadic
polytopes in $\mathbb{D}^n$ ($n > 0$) extends uniquely to a dyadic affine equivalence in
$\mathrm{GA}(n, \mathbb{D})$. -/
theorem DyadicGroupoidEquiv.existsUnique_dyadicAffineEquiv_of_isDyadicPolytope
    {n : ℕ} (hn : 0 < n)
    {P₁ P₂ : Set (Fin n → DyadicRat)} (hP₁ : IsDyadicPolytope P₁) (hP₂ : IsDyadicPolytope P₂)
    (hd₁ : dyadicDim P₁ = n) (hd₂ : dyadicDim P₂ = n)
    (φ : DyadicGroupoidEquiv hP₁.toDyadicGroupoid hP₂.toDyadicGroupoid) :
    ∃! e : DyadicAffineEquiv n,
      (∀ x : hP₁.toDyadicGroupoid, e x.1 = (φ x).1) ∧ e '' P₁ = P₂ :=
  DyadicGroupoidEquiv.existsUnique_dyadicAffineEquiv_of_contains_simplex hn
    (G₁ := hP₁.toDyadicGroupoid) (G₂ := hP₂.toDyadicGroupoid)
    (exists_subsimplex_of_isGeometric_dyadicDim hn hP₁.1 hP₁.2.1 hd₁)
    (exists_subsimplex_of_isGeometric_dyadicDim hn hP₂.1 hP₂.2.1 hd₂) φ

/-- **Section 2.5**: Every `DyadicGroupoid` automorphism of an $n$-dimensional dyadic
polytope $P \subseteq \mathbb{D}^n$ ($n > 0$) extends uniquely to a dyadic affine
automorphism in $\mathrm{GA}(n, \mathbb{D})$. -/
theorem DyadicGroupoidEquiv.existsUnique_dyadicAffineEquiv_aut_of_isDyadicPolytope
    {n : ℕ} (hn : 0 < n)
    {P : Set (Fin n → DyadicRat)} (hP : IsDyadicPolytope P) (hd : dyadicDim P = n)
    (φ : DyadicGroupoidEquiv hP.toDyadicGroupoid hP.toDyadicGroupoid) :
    ∃! e : DyadicAffineEquiv n,
      (∀ x : hP.toDyadicGroupoid, e x.1 = (φ x).1) ∧ e '' P = P :=
  DyadicGroupoidEquiv.existsUnique_dyadicAffineEquiv_of_isDyadicPolytope hn hP hP hd hd φ

/-- Non-vacuity witness for
`DyadicGroupoidEquiv.existsUnique_dyadicAffineEquiv_aut_of_isDyadicPolytope` on
`stdDyadicSimplex 1` with `φ = DyadicGroupoidEquiv.refl _`. -/
theorem nonvacuity_dyadicAffineEquiv_extension :
    let hP := isDyadicPolytope_stdDyadicSimplex 1
    let φ := DyadicGroupoidEquiv.refl hP.toDyadicGroupoid
    ∃! e : DyadicAffineEquiv 1,
      (∀ x : hP.toDyadicGroupoid, e x.1 = (φ x).1) ∧
        e '' (stdDyadicSimplex 1 : Set (Fin 1 → DyadicRat)) =
          (stdDyadicSimplex 1 : Set (Fin 1 → DyadicRat)) := by
  intro hP φ
  have hdim : dyadicDim (stdDyadicSimplex 1 : Set (Fin 1 → DyadicRat)) = 1 := by
    apply le_antisymm (dyadicDim_le _)
    rw [dyadicDim_def]
    by_contra hlt
    have h0 : Module.finrank ℝ
        (vectorSpan ℝ (dyadicToRealVec 1 '' (stdDyadicSimplex 1 : Set (Fin 1 → DyadicRat)))) =
        0 := by omega
    rw [Submodule.finrank_eq_zero] at h0
    have h0_mem : (0 : Fin 1 → DyadicRat) ∈
        (stdDyadicSimplex 1 : Set (Fin 1 → DyadicRat)) :=
      subset_dyadicClosure _ ⟨0, rfl⟩
    have h1_mem : (Pi.single 0 (1 : DyadicRat) : Fin 1 → DyadicRat) ∈
        (stdDyadicSimplex 1 : Set (Fin 1 → DyadicRat)) :=
      subset_dyadicClosure _ ⟨1, rfl⟩
    have hvsub : dyadicToRealVec 1 (Pi.single 0 (1 : DyadicRat)) -ᵥ
        dyadicToRealVec 1 (0 : Fin 1 → DyadicRat) ∈
        vectorSpan ℝ (dyadicToRealVec 1 '' (stdDyadicSimplex 1 : Set (Fin 1 → DyadicRat))) :=
      vsub_mem_vectorSpan ℝ ⟨_, h1_mem, rfl⟩ ⟨_, h0_mem, rfl⟩
    rw [h0, Submodule.mem_bot] at hvsub
    have h0val := congrFun hvsub 0
    simp [vsub_eq_sub] at h0val
  exact DyadicGroupoidEquiv.existsUnique_dyadicAffineEquiv_aut_of_isDyadicPolytope
    one_pos hP hdim φ

end Papers.arxiv_2403_17028
