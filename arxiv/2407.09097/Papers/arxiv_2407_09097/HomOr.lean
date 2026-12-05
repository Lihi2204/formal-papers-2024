module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Homomorphism OR-Construction (Section 3: Definitions and Lemmas 3.1–3.6)

This module defines the parameterized (`OR[A₁, A₂, W₁, W₂]`), tractable (`OR_T[A₁, A₂]`), and
intractable (`OR_NPC[A₁, A₂]`) homomorphism OR-constructions from Section 3 of `arXiv:2407.09097`
(`journalVersion.tex`), and proves Lemmas 3.1–3.6
(`lem:hom-or-construction-correct`, `lem:hom-or-embedd`, `lem:hom-or-extend`, `lem:hom-or-compose`,
`cor:hom-or-compose-simple`, `lem:hom-or-k-consistency`).
-/

public section

namespace Papers.arxiv_2407_09097

universe u v

open FirstOrder Language Structure Finset

/-! ### Helper for the Empty-Set Equation under Positive-Arity Vocabularies -/

/-- When `L` has no nullary relations, `partialHomFinset ∅` is the singleton `{PartialHom.empty}`,
so the empty-set sum equals `f PartialHom.empty`. -/
theorem sum_partialHomFinset_empty {L : Language.{u, v}} [IsEmpty (L.Relations 0)]
    {B A : Type*} [L.Structure B] [L.Structure A] [Finite A]
    (f : PartialHom L (B := B) (A := A) ∅ → ℚ) :
    ∑ g ∈ partialHomFinset (L := L) (B := B) (A := A) ∅, f g = f PartialHom.empty := by
  have hsing : partialHomFinset (L := L) (B := B) (A := A) ∅ = {PartialHom.empty} := by
    ext g
    simp only [mem_partialHomFinset, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim g PartialHom.empty
  rw [hsing, Finset.sum_singleton]

/-! ### Vocabulary and Structures for the Homomorphism OR-Construction -/

/-- Relation symbols of `τ₁ ⊔ τ₂ ⊔ {S}`, where `S` is a fresh binary relation symbol. -/
inductive OrRel (L₁ L₂ : Language.{u, v}) : ℕ → Type v where
  /-- A relation symbol from `τ₁`. -/
  | left {r : ℕ} (R : L₁.Relations r) : OrRel L₁ L₂ r
  /-- A relation symbol from `τ₂`. -/
  | right {r : ℕ} (R : L₂.Relations r) : OrRel L₁ L₂ r
  /-- The fresh binary relation symbol `S`. -/
  | sep : OrRel L₁ L₂ 2

/-- The disjoint-union-plus-`S` relational vocabulary `τ := τ₁ ⊔ τ₂ ⊔ {S}`. -/
@[expose]
def orLang (L₁ L₂ : Language.{u, v}) : Language.{u, v} where
  Functions _ := PEmpty
  Relations r := OrRel L₁ L₂ r

instance instIsRelationalOrLang (L₁ L₂ : Language.{u, v}) : (orLang L₁ L₂).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

instance instIsEmptyZeroOrRel (L₁ L₂ : Language.{u, v})
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)] :
    IsEmpty ((orLang L₁ L₂).Relations 0) :=
  ⟨fun R ↦ match R with
    | .left R₁ => isEmptyElim R₁
    | .right R₂ => isEmptyElim R₂⟩

instance instFiniteOrLang (L₁ L₂ : Language.{u, v})
    [Finite (Σ r, L₁.Relations r)] [Finite (Σ r, L₂.Relations r)] :
    Finite (Σ r, (orLang L₁ L₂).Relations r) := by
  let _ : Fintype (Σ r, L₁.Relations r) := Fintype.ofFinite _
  let _ : Fintype (Σ r, L₂.Relations r) := Fintype.ofFinite _
  let f : (Σ r, (orLang L₁ L₂).Relations r) →
      (Σ r, L₁.Relations r) ⊕ (Σ r, L₂.Relations r) ⊕ Unit := fun ⟨r, R⟩ ↦
    match R with
    | .left R₁ => .inl ⟨r, R₁⟩
    | .right R₂ => .inr (.inl ⟨r, R₂⟩)
    | .sep => .inr (.inr ())
  refine Finite.of_injective f fun ⟨r₁, R₁⟩ ⟨r₂, R₂⟩ h ↦ ?_
  cases R₁ <;> cases R₂ <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.mp h
    cases eq_of_heq h'; rfl
  · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.mp h
    cases eq_of_heq h'; rfl
  · rfl

/-- Universe `A₁ ⊔ A₂ ⊔ {c₁, c₂}` of the parameterized OR-template `OR[A₁, A₂, W₁, W₂]`. -/
inductive OrElem (A₁ A₂ : Type*) where
  /-- An element of `A₁`. -/
  | inl (a : A₁) : OrElem A₁ A₂
  /-- An element of `A₂`. -/
  | inr (a : A₂) : OrElem A₁ A₂
  /-- The fresh element `c₁`. -/
  | c1 : OrElem A₁ A₂
  /-- The fresh element `c₂`. -/
  | c2 : OrElem A₁ A₂
  deriving DecidableEq

/-- Equivalence `OrElem A₁ A₂ ≃ A₁ ⊕ A₂ ⊕ Bool`. -/
def orElemEquiv (A₁ A₂ : Type*) : OrElem A₁ A₂ ≃ A₁ ⊕ A₂ ⊕ Bool where
  toFun
    | .inl a => .inl a
    | .inr a => .inr (.inl a)
    | .c1 => .inr (.inr false)
    | .c2 => .inr (.inr true)
  invFun
    | .inl a => .inl a
    | .inr (.inl a) => .inr a
    | .inr (.inr false) => .c1
    | .inr (.inr true) => .c2
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with a | (a | b)
    · rfl
    · rfl
    · cases b <;> rfl

instance instFintypeOrElem (A₁ A₂ : Type*) [Fintype A₁] [Fintype A₂] :
    Fintype (OrElem A₁ A₂) :=
  Fintype.ofEquiv _ (orElemEquiv A₁ A₂).symm

/-- Cardinality of `OrElem A₁ A₂` is `|A₁| + |A₂| + 2`. -/
theorem card_orElem (A₁ A₂ : Type*) [Fintype A₁] [Fintype A₂] :
    Fintype.card (OrElem A₁ A₂) = Fintype.card A₁ + Fintype.card A₂ + 2 := by
  rw [Fintype.card_congr (orElemEquiv A₁ A₂)]
  simp [add_assoc]

/-- Parameterized template structure `OR[A₁, A₂, W₁, W₂]` on `OrElem A₁ A₂` (Section 3). -/
@[instance_reducible, expose]
def orTemplateStruct {L₁ L₂ : Language.{u, v}} {A₁ A₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] (W₁ : Set A₁) (W₂ : Set A₂) :
    (orLang L₁ L₂).Structure (OrElem A₁ A₂) where
  funMap fn := isEmptyElim fn
  RelMap {r} R t :=
    match R with
    | .left R₁ =>
      (∃ u : Fin r → A₁, t = OrElem.inl ∘ u ∧ RelMap R₁ u) ∨
      (∀ j, t j = .c1) ∨
      ((∀ j, t j = .c1 ∨ ∃ a, t j = .inl a) ∧
        (∃ j, ∃ a ∈ W₁, t j = .inl a) ∧ (∃ k, t k = .c1))
    | .right R₂ =>
      (∃ u : Fin r → A₂, t = OrElem.inr ∘ u ∧ RelMap R₂ u) ∨
      (∀ j, t j = .c2) ∨
      ((∀ j, t j = .c2 ∨ ∃ a, t j = .inr a) ∧
        (∃ j, ∃ a ∈ W₂, t j = .inr a) ∧ (∃ k, t k = .c2))
    | .sep =>
      ((∃ a₁, t 0 = .inl a₁) ∧ (t 1 = .c2 ∨ ∃ a₂ ∈ W₂, t 1 = .inr a₂)) ∨
      ((t 0 = .c1 ∨ ∃ a₁ ∈ W₁, t 0 = .inl a₁) ∧ (∃ a₂, t 1 = .inr a₂))

/-- Tractable OR-template `OR_T[A₁, A₂] := OR[A₁, A₂, ∅, ∅]`. -/
@[instance_reducible, expose]
def orTractableStruct {L₁ L₂ : Language.{u, v}} {A₁ A₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] : (orLang L₁ L₂).Structure (OrElem A₁ A₂) :=
  orTemplateStruct (∅ : Set A₁) (∅ : Set A₂)

/-- Intractable OR-template `OR_NPC[A₁, A₂] := OR[A₁, A₂, A₁, A₂]`. -/
@[instance_reducible, expose]
def orNPCStruct {L₁ L₂ : Language.{u, v}} {A₁ A₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] : (orLang L₁ L₂).Structure (OrElem A₁ A₂) :=
  orTemplateStruct (Set.univ : Set A₁) (Set.univ : Set A₂)

/-- OR-instance `OR[B₁, B₂]` on `B₁ ⊕ B₂` (Section 3). -/
@[instance_reducible, expose]
def orInstanceStruct {L₁ L₂ : Language.{u, v}} {B₁ B₂ : Type*}
    [L₁.Structure B₁] [L₂.Structure B₂] : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) where
  funMap fn := isEmptyElim fn
  RelMap {r} R t :=
    match R with
    | .left R₁ => ∃ u : Fin r → B₁, t = Sum.inl ∘ u ∧ RelMap R₁ u
    | .right R₂ => ∃ u : Fin r → B₂, t = Sum.inr ∘ u ∧ RelMap R₂ u
    | .sep => (∃ b₁, t 0 = Sum.inl b₁) ∧ (∃ b₂, t 1 = Sum.inr b₂)

/-! ### Domain Embeddings and Projections on `B₁ ⊕ B₂` -/

/-- Embed `X₁ ⊆ B₁` as a subset of `B₁ ⊕ B₂`. -/
@[expose]
def orEmbedLeft {B₁ B₂ : Type*} (X₁ : Finset B₁) : Finset (B₁ ⊕ B₂) :=
  X₁.map ⟨Sum.inl, Sum.inl_injective⟩

/-- Embed `X₂ ⊆ B₂` as a subset of `B₁ ⊕ B₂`. -/
@[expose]
def orEmbedRight {B₁ B₂ : Type*} (X₂ : Finset B₂) : Finset (B₁ ⊕ B₂) :=
  X₂.map ⟨Sum.inr, Sum.inr_injective⟩

/-- Project `X ⊆ B₁ ⊕ B₂` to `X ∩ B₁`. -/
@[expose]
noncomputable def orLeftProj {B₁ B₂ : Type*} (X : Finset (B₁ ⊕ B₂)) : Finset B₁ :=
  X.preimage Sum.inl Sum.inl_injective.injOn

/-- Project `X ⊆ B₁ ⊕ B₂` to `X ∩ B₂`. -/
@[expose]
noncomputable def orRightProj {B₁ B₂ : Type*} (X : Finset (B₁ ⊕ B₂)) : Finset B₂ :=
  X.preimage Sum.inr Sum.inr_injective.injOn

/-- Membership in `orEmbedLeft X₁`. -/
theorem mem_orEmbedLeft {B₁ B₂ : Type*} {X₁ : Finset B₁} {x : B₁ ⊕ B₂} :
    x ∈ orEmbedLeft (B₂ := B₂) X₁ ↔ ∃ b₁ ∈ X₁, x = Sum.inl b₁ := by simp [orEmbedLeft, eq_comm]

/-- Membership in `orEmbedRight X₂`. -/
theorem mem_orEmbedRight {B₁ B₂ : Type*} {X₂ : Finset B₂} {x : B₁ ⊕ B₂} :
    x ∈ orEmbedRight (B₁ := B₁) X₂ ↔ ∃ b₂ ∈ X₂, x = Sum.inr b₂ := by simp [orEmbedRight, eq_comm]

/-- Cardinality of `orEmbedLeft X₁`. -/
@[simp] theorem card_orEmbedLeft {B₁ B₂ : Type*} (X₁ : Finset B₁) :
    #(orEmbedLeft (B₂ := B₂) X₁) = #X₁ := Finset.card_map _

/-- Cardinality of `orEmbedRight X₂`. -/
@[simp] theorem card_orEmbedRight {B₁ B₂ : Type*} (X₂ : Finset B₂) :
    #(orEmbedRight (B₁ := B₁) X₂) = #X₂ := Finset.card_map _

/-- `orEmbedLeft` of the empty set is empty. -/
@[simp] theorem orEmbedLeft_empty {B₁ B₂ : Type*} :
    orEmbedLeft (B₂ := B₂) (∅ : Finset B₁) = ∅ := Finset.map_empty _

/-- `orEmbedRight` of the empty set is empty. -/
@[simp] theorem orEmbedRight_empty {B₁ B₂ : Type*} :
    orEmbedRight (B₁ := B₁) (∅ : Finset B₂) = ∅ := Finset.map_empty _

/-- Membership in `orLeftProj X`. -/
theorem mem_orLeftProj {B₁ B₂ : Type*} {X : Finset (B₁ ⊕ B₂)} {b₁ : B₁} :
    b₁ ∈ orLeftProj X ↔ Sum.inl b₁ ∈ X := Finset.mem_preimage

/-- Membership in `orRightProj X`. -/
theorem mem_orRightProj {B₁ B₂ : Type*} {X : Finset (B₁ ⊕ B₂)} {b₂ : B₂} :
    b₂ ∈ orRightProj X ↔ Sum.inr b₂ ∈ X := Finset.mem_preimage

/-- Cardinality of `orLeftProj X` is at most `#X`. -/
theorem card_orLeftProj_le {B₁ B₂ : Type*} (X : Finset (B₁ ⊕ B₂)) : #(orLeftProj X) ≤ #X := by
  have hsub : orEmbedLeft (B₂ := B₂) (orLeftProj X) ⊆ X := fun x hx ↦
    let ⟨b₁, hb₁, h⟩ := mem_orEmbedLeft.mp hx; h ▸ mem_orLeftProj.mp hb₁
  simpa [card_orEmbedLeft] using Finset.card_le_card hsub

/-- Cardinality of `orRightProj X` is at most `#X`. -/
theorem card_orRightProj_le {B₁ B₂ : Type*} (X : Finset (B₁ ⊕ B₂)) : #(orRightProj X) ≤ #X := by
  have hsub : orEmbedRight (B₁ := B₁) (orRightProj X) ⊆ X := fun x hx ↦
    let ⟨b₂, hb₂, h⟩ := mem_orEmbedRight.mp hx; h ▸ mem_orRightProj.mp hb₂
  simpa [card_orEmbedRight] using Finset.card_le_card hsub

/-- Monotonicity of `orLeftProj`. -/
theorem orLeftProj_mono {B₁ B₂ : Type*} {Y X : Finset (B₁ ⊕ B₂)} (h : Y ⊆ X) :
    orLeftProj Y ⊆ orLeftProj X :=
  fun _ hb ↦ mem_orLeftProj.mpr (h (mem_orLeftProj.mp hb))

/-- Monotonicity of `orRightProj`. -/
theorem orRightProj_mono {B₁ B₂ : Type*} {Y X : Finset (B₁ ⊕ B₂)} (h : Y ⊆ X) :
    orRightProj Y ⊆ orRightProj X :=
  fun _ hb ↦ mem_orRightProj.mpr (h (mem_orRightProj.mp hb))

/-- `orLeftProj` of `orEmbedLeft X₁ ∪ orEmbedRight X₂` is `X₁`. -/
theorem orLeftProj_embed_union {B₁ B₂ : Type*} [DecidableEq B₁] [DecidableEq B₂]
    (X₁ : Finset B₁) (X₂ : Finset B₂) :
    orLeftProj (orEmbedLeft (B₂ := B₂) X₁ ∪ orEmbedRight (B₁ := B₁) X₂) = X₁ := by
  ext b₁
  simp [mem_orLeftProj, mem_orEmbedLeft, mem_orEmbedRight]

/-- `orRightProj` of `orEmbedLeft X₁ ∪ orEmbedRight X₂` is `X₂`. -/
theorem orRightProj_embed_union {B₁ B₂ : Type*} [DecidableEq B₁] [DecidableEq B₂]
    (X₁ : Finset B₁) (X₂ : Finset B₂) :
    orRightProj (orEmbedLeft (B₂ := B₂) X₁ ∪ orEmbedRight (B₁ := B₁) X₂) = X₂ := by
  ext b₂
  simp [mem_orRightProj, mem_orEmbedLeft, mem_orEmbedRight]

/-- Every `X : Finset (B₁ ⊕ B₂)` decomposes as `orEmbedLeft (orLeftProj X) ∪`
`orEmbedRight (orRightProj X)`. -/
theorem orEmbed_proj_union {B₁ B₂ : Type*} [DecidableEq B₁] [DecidableEq B₂]
    (X : Finset (B₁ ⊕ B₂)) :
    orEmbedLeft (B₂ := B₂) (orLeftProj X) ∪ orEmbedRight (B₁ := B₁) (orRightProj X) = X := by
  ext x
  cases x with
  | inl b₁ => simp [mem_orEmbedLeft, mem_orEmbedRight, mem_orLeftProj]
  | inr b₂ => simp [mem_orEmbedLeft, mem_orEmbedRight, mem_orRightProj]

/-- Cardinality of `orEmbedLeft X₁ ∪ orEmbedRight X₂` is `#X₁ + #X₂`. -/
theorem card_orEmbed_union {B₁ B₂ : Type*} [DecidableEq B₁] [DecidableEq B₂]
    (X₁ : Finset B₁) (X₂ : Finset B₂) :
    #(orEmbedLeft (B₂ := B₂) X₁ ∪ orEmbedRight (B₁ := B₁) X₂) = #X₁ + #X₂ := by
  rw [Finset.card_union_of_disjoint]
  · simp [orEmbedLeft, orEmbedRight]
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := mem_orEmbedLeft.mp hx₁
    obtain ⟨_, _, h⟩ := mem_orEmbedRight.mp hx₂
    cases h

/-! ### Core Lemmas 3.1–3.6 (Parameterized OR-Construction) -/

/-- **Lemma 3.1 (`lem:hom-or-construction-correct`)**: For nonempty `B₁, B₂` over positive-arity
relational vocabularies and arbitrary `W₁ ⊆ A₁`, `W₂ ⊆ A₂`,
`OR[B₁, B₂] ∈ CSP(OR[A₁, A₂, W₁, W₂])` iff `B₁ ∈ CSP(A₁)` or `B₂ ∈ CSP(A₂)`. -/
theorem lem_hom_or_construction_correct {L₁ L₂ : Language.{u, v}}
    [L₁.IsRelational] [L₂.IsRelational]
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*} [L₁.Structure A₁] [L₂.Structure A₂]
    [L₁.Structure B₁] [L₂.Structure B₂] [Nonempty B₁] [Nonempty B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    InCSP (orLang L₁ L₂) (OrElem A₁ A₂) (B₁ ⊕ B₂) ↔ InCSP L₁ A₁ B₁ ∨ InCSP L₂ A₂ B₂ := by
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  simp only [inCSP_iff]
  constructor
  · rintro ⟨f⟩
    obtain ⟨b₁₀⟩ := ‹Nonempty B₁›
    obtain ⟨b₂₀⟩ := ‹Nonempty B₂›
    have hf1 : ∀ b₁ : B₁, (∃ a₁, f (Sum.inl b₁) = .inl a₁) ∨ f (Sum.inl b₁) = .c1 := by
      intro b₁
      have hs := f.map_rel' (.sep : (orLang L₁ L₂).Relations 2) ![Sum.inl b₁, Sum.inr b₂₀]
        ⟨⟨b₁, rfl⟩, ⟨b₂₀, rfl⟩⟩
      rcases hs with ⟨⟨a₁, ha₁⟩, _⟩ | ⟨hc | ⟨a₁, _, ha₁⟩, _⟩
      · exact Or.inl ⟨a₁, ha₁⟩
      · exact Or.inr hc
      · exact Or.inl ⟨a₁, ha₁⟩
    by_cases hc1 : ∃ b₁ : B₁, f (Sum.inl b₁) = .c1
    · obtain ⟨b₁, hb₁⟩ := hc1
      have hall2 : ∀ b₂ : B₂, ∃ a₂ : A₂, f (Sum.inr b₂) = .inr a₂ := by
        intro b₂
        have hs := f.map_rel' (.sep : (orLang L₁ L₂).Relations 2) ![Sum.inl b₁, Sum.inr b₂]
          ⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩⟩
        rcases hs with ⟨⟨a₁, ha₁⟩, _⟩ | ⟨_, ha₂⟩
        · exact absurd (hb₁.symm.trans ha₁) (by simp)
        · exact ha₂
      choose g hg using hall2
      right
      refine ⟨{ toFun := g
                map_fun' := fun fn ↦ isEmptyElim fn
                map_rel' := fun {r} R₂ t ht ↦ ?_ }⟩
      have hmap := f.map_rel' (.right R₂) (Sum.inr ∘ t) ⟨t, rfl, ht⟩
      rcases hmap with ⟨u, hu, hru⟩ | hc2 | ⟨_, _, k, hk⟩
      · have hgu : g ∘ t = u := funext fun j ↦ by
          have h1 : f (Sum.inr (t j)) = OrElem.inr (u j) := congrFun hu j
          rw [hg (t j)] at h1
          exact OrElem.inr.inj h1
        exact hgu.symm ▸ hru
      · cases r with
        | zero => exact isEmptyElim R₂
        | succ m =>
          have h1 : f (Sum.inr (t 0)) = .c2 := hc2 0
          rw [hg (t 0)] at h1
          exact absurd h1 (by simp)
      · have h1 : f (Sum.inr (t k)) = .c2 := hk
        rw [hg (t k)] at h1
        exact absurd h1 (by simp)
    · push Not at hc1
      have hall1 : ∀ b₁ : B₁, ∃ a₁ : A₁, f (Sum.inl b₁) = .inl a₁ := fun b₁ ↦
        (hf1 b₁).resolve_right (hc1 b₁)
      choose g hg using hall1
      left
      refine ⟨{ toFun := g
                map_fun' := fun fn ↦ isEmptyElim fn
                map_rel' := fun {r} R₁ t ht ↦ ?_ }⟩
      have hmap := f.map_rel' (.left R₁) (Sum.inl ∘ t) ⟨t, rfl, ht⟩
      rcases hmap with ⟨u, hu, hru⟩ | hc1' | ⟨_, _, k, hk⟩
      · have hgu : g ∘ t = u := funext fun j ↦ by
          have h1 : f (Sum.inl (t j)) = OrElem.inl (u j) := congrFun hu j
          rw [hg (t j)] at h1
          exact OrElem.inl.inj h1
        exact hgu.symm ▸ hru
      · cases r with
        | zero => exact isEmptyElim R₁
        | succ m =>
          have h1 : f (Sum.inl (t 0)) = .c1 := hc1' 0
          rw [hg (t 0)] at h1
          exact absurd h1 (by simp)
      · have h1 : f (Sum.inl (t k)) = .c1 := hk
        rw [hg (t k)] at h1
        exact absurd h1 (by simp)
  · intro h
    rcases h with h₁ | h₂
    · obtain ⟨f₁⟩ := h₁
      refine ⟨{ toFun := Sum.elim (OrElem.inl ∘ f₁) (fun _ ↦ .c2)
                map_fun' := fun fn ↦ isEmptyElim fn
                map_rel' := fun {r} R t ht ↦ ?_ }⟩
      cases R with
      | left R₁ =>
        obtain ⟨u, rfl, hru⟩ := ht
        exact Or.inl ⟨f₁ ∘ u, rfl, f₁.map_rel' R₁ u hru⟩
      | right R₂ =>
        obtain ⟨u, rfl, _⟩ := ht
        exact Or.inr (Or.inl fun _ ↦ rfl)
      | sep =>
        obtain ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ := ht
        exact Or.inl ⟨⟨f₁ b₁, by simp [hb₁]⟩, Or.inl (by simp [hb₂])⟩
    · obtain ⟨f₂⟩ := h₂
      refine ⟨{ toFun := Sum.elim (fun _ ↦ .c1) (OrElem.inr ∘ f₂)
                map_fun' := fun fn ↦ isEmptyElim fn
                map_rel' := fun {r} R t ht ↦ ?_ }⟩
      cases R with
      | left R₁ =>
        obtain ⟨u, rfl, _⟩ := ht
        exact Or.inr (Or.inl fun _ ↦ rfl)
      | right R₂ =>
        obtain ⟨u, rfl, hru⟩ := ht
        exact Or.inl ⟨f₂ ∘ u, rfl, f₂.map_rel' R₂ u hru⟩
      | sep =>
        obtain ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ := ht
        exact Or.inr ⟨Or.inl (by simp [hb₁]), ⟨f₂ b₂, by simp [hb₂]⟩⟩

/-- **Lemma 3.2 (`lem:hom-or-embedd`, left side)**: A partial homomorphism `f₁ : B₁[X₁] → A₁`
embeds as a partial homomorphism `OR[B₁, B₂][X₁] → OR[A₁, A₂, W₁, W₂]` landing in `A₁`. -/
def orEmbedPartialLeft {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) {X₁ : Finset B₁} (f₁ : PartialHom L₁ (B := B₁) (A := A₁) X₁) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft X₁) :=
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  { toFun := fun x ↦
      match h : x.1 with
      | Sum.inl b₁ =>
        have hb₁ : b₁ ∈ X₁ := by
          obtain ⟨b', hb', heq⟩ := mem_orEmbedLeft.mp (h ▸ x.2)
          exact Sum.inl.inj heq ▸ hb'
        OrElem.inl (f₁ ⟨b₁, hb₁⟩)
      | Sum.inr b₂ =>
        False.elim (by
          obtain ⟨_, _, heq⟩ := mem_orEmbedLeft.mp (h ▸ x.2)
          cases heq)
    map_rel' := fun {r} R t ht ↦ by
      cases R with
      | left R₁ =>
        obtain ⟨u, hu, hru⟩ := ht
        have huX : ∀ j, u j ∈ X₁ := fun j ↦ by
          have hmem := (t j).2
          have heq := congrFun hu j
          dsimp only [Function.comp_apply] at heq
          rw [heq] at hmem
          obtain ⟨b', hb', h'⟩ := mem_orEmbedLeft.mp hmem
          exact Sum.inl.inj h' ▸ hb'
        refine Or.inl ⟨fun j ↦ f₁ ⟨u j, huX j⟩, funext fun j ↦ ?_,
          f₁.map_rel R₁ (fun j ↦ ⟨u j, huX j⟩) hru⟩
        have heq := congrFun hu j
        dsimp only [Function.comp_apply] at heq ⊢
        split
        · rename_i b₁ hb₁
          have hbe : b₁ = u j := Sum.inl.inj (hb₁.symm.trans heq)
          subst hbe; rfl
        · rename_i b₂ hb₂
          cases hb₂.symm.trans heq
      | right R₂ =>
        obtain ⟨u, hu, _⟩ := ht
        cases r with
        | zero => exact Or.inr (Or.inl fun j ↦ j.elim0)
        | succ m =>
          have hmem := (t 0).2
          have heq := congrFun hu 0
          dsimp only [Function.comp_apply] at heq
          rw [heq] at hmem
          obtain ⟨_, _, h'⟩ := mem_orEmbedLeft.mp hmem
          cases h'
      | sep =>
        obtain ⟨_, ⟨b₂, hb₂⟩⟩ := ht
        dsimp only at hb₂
        have hmem := (t 1).2
        rw [hb₂] at hmem
        obtain ⟨_, _, h'⟩ := mem_orEmbedLeft.mp hmem
        cases h' }

/-- Value of `orEmbedPartialLeft` on `Sum.inl b₁`. -/
theorem orEmbedPartialLeft_apply {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) {X₁ : Finset B₁} (f₁ : PartialHom L₁ (B := B₁) (A := A₁) X₁)
    (b₁ : B₁) (hb₁ : b₁ ∈ X₁) (hx : (Sum.inl b₁ : B₁ ⊕ B₂) ∈ orEmbedLeft X₁) :
    orEmbedPartialLeft (L₂ := L₂) W₁ W₂ f₁ ⟨Sum.inl b₁, hx⟩ = OrElem.inl (f₁ ⟨b₁, hb₁⟩) := by
  unfold orEmbedPartialLeft; rfl

/-- **Lemma 3.2 (`lem:hom-or-embedd`, right side)**: A partial homomorphism `f₂ : B₂[X₂] → A₂`
embeds as a partial homomorphism `OR[B₁, B₂][X₂] → OR[A₁, A₂, W₁, W₂]` landing in `A₂`. -/
def orEmbedPartialRight {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) {X₂ : Finset B₂} (f₂ : PartialHom L₂ (B := B₂) (A := A₂) X₂) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight X₂) :=
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  { toFun := fun x ↦
      match h : x.1 with
      | Sum.inr b₂ =>
        have hb₂ : b₂ ∈ X₂ := by
          obtain ⟨b', hb', heq⟩ := mem_orEmbedRight.mp (h ▸ x.2)
          exact Sum.inr.inj heq ▸ hb'
        OrElem.inr (f₂ ⟨b₂, hb₂⟩)
      | Sum.inl b₁ =>
        False.elim (by
          obtain ⟨_, _, heq⟩ := mem_orEmbedRight.mp (h ▸ x.2)
          cases heq)
    map_rel' := fun {r} R t ht ↦ by
      cases R with
      | left R₁ =>
        obtain ⟨u, hu, _⟩ := ht
        cases r with
        | zero => exact Or.inr (Or.inl fun j ↦ j.elim0)
        | succ m =>
          have hmem := (t 0).2
          have heq := congrFun hu 0
          dsimp only [Function.comp_apply] at heq
          rw [heq] at hmem
          obtain ⟨_, _, h'⟩ := mem_orEmbedRight.mp hmem
          cases h'
      | right R₂ =>
        obtain ⟨u, hu, hru⟩ := ht
        have huX : ∀ j, u j ∈ X₂ := fun j ↦ by
          have hmem := (t j).2
          have heq := congrFun hu j
          dsimp only [Function.comp_apply] at heq
          rw [heq] at hmem
          obtain ⟨b', hb', h'⟩ := mem_orEmbedRight.mp hmem
          exact Sum.inr.inj h' ▸ hb'
        refine Or.inl ⟨fun j ↦ f₂ ⟨u j, huX j⟩, funext fun j ↦ ?_,
          f₂.map_rel R₂ (fun j ↦ ⟨u j, huX j⟩) hru⟩
        have heq := congrFun hu j
        dsimp only [Function.comp_apply] at heq ⊢
        split
        · rename_i b₂ hb₂
          have hbe : b₂ = u j := Sum.inr.inj (hb₂.symm.trans heq)
          subst hbe; rfl
        · rename_i b₁ hb₁
          cases hb₁.symm.trans heq
      | sep =>
        obtain ⟨⟨b₁, hb₁⟩, _⟩ := ht
        dsimp only at hb₁
        have hmem := (t 0).2
        rw [hb₁] at hmem
        obtain ⟨_, _, h'⟩ := mem_orEmbedRight.mp hmem
        cases h' }

/-- Value of `orEmbedPartialRight` on `Sum.inr b₂`. -/
theorem orEmbedPartialRight_apply {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) {X₂ : Finset B₂} (f₂ : PartialHom L₂ (B := B₂) (A := A₂) X₂)
    (b₂ : B₂) (hb₂ : b₂ ∈ X₂) (hx : (Sum.inr b₂ : B₁ ⊕ B₂) ∈ orEmbedRight X₂) :
    orEmbedPartialRight (L₁ := L₁) W₁ W₂ f₂ ⟨Sum.inr b₂, hx⟩ = OrElem.inr (f₂ ⟨b₂, hb₂⟩) := by
  unfold orEmbedPartialRight; rfl

/-- **Lemma 3.3 (`lem:hom-or-extend`, left partial extension)**: Extending a partial homomorphism
`f₁ : OR[B₁, B₂][X₁] → OR[A₁, A₂, W₁, W₂]` landing in `W₁ ∪ {c₁}` by mapping `Y₁ \ X₁` to `c₁`
yields a partial homomorphism on `Y₁ ⊇ X₁`. -/
noncomputable def orExtendLeft {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) {X₁ Y₁ : Finset B₁} (_hXY : X₁ ⊆ Y₁)
    (f₁ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft X₁))
    (himg : ∀ x : (orEmbedLeft (B₂ := B₂) X₁), f₁ x = .c1 ∨ ∃ a ∈ W₁, f₁ x = .inl a) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft Y₁) :=
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  let _ : DecidablePred (· ∈ orEmbedLeft (B₂ := B₂) X₁) := Classical.decPred _
  { toFun := fun x ↦ if hx : x.1 ∈ orEmbedLeft (B₂ := B₂) X₁ then f₁ ⟨x.1, hx⟩ else .c1
    map_rel' := fun {r} R t ht ↦ by
      cases R with
      | left R₁ =>
        by_cases hall : ∀ j, (t j).1 ∈ orEmbedLeft (B₂ := B₂) X₁
        · have heq : (fun j ↦ if hx : (t j).1 ∈ orEmbedLeft (B₂ := B₂) X₁ then f₁ ⟨(t j).1, hx⟩
              else .c1) = fun j ↦ f₁ ⟨(t j).1, hall j⟩ :=
            funext fun j ↦ dite_eq_left_of_eq_true (eq_true (hall j))
          rw [heq]
          exact f₁.map_rel (.left R₁) (fun j ↦ ⟨(t j).1, hall j⟩) ht
        · push Not at hall
          obtain ⟨k, hk⟩ := hall
          by_cases hallc : ∀ j, (if hx : (t j).1 ∈ orEmbedLeft (B₂ := B₂) X₁ then
              f₁ ⟨(t j).1, hx⟩ else .c1) = .c1
          · exact Or.inr (Or.inl hallc)
          · push Not at hallc
            obtain ⟨j, hj⟩ := hallc
            right; right
            refine ⟨fun m ↦ ?_, ⟨j, ?_⟩, ⟨k, dite_eq_right_of_eq_false (eq_false hk)⟩⟩
            · dsimp only
              by_cases hm : (t m).1 ∈ orEmbedLeft (B₂ := B₂) X₁
              · rw [dite_eq_left_of_eq_true (eq_true hm)]
                rcases himg ⟨(t m).1, hm⟩ with hc | ⟨a, _, ha⟩
                · exact Or.inl hc
                · exact Or.inr ⟨a, ha⟩
              · exact Or.inl (dite_eq_right_of_eq_false (eq_false hm))
            · dsimp only
              by_cases hjm : (t j).1 ∈ orEmbedLeft (B₂ := B₂) X₁
              · rw [dite_eq_left_of_eq_true (eq_true hjm)] at hj ⊢
                rcases himg ⟨(t j).1, hjm⟩ with hc | ⟨a, haW, ha⟩
                · exact absurd hc hj
                · exact ⟨a, haW, ha⟩
              · exact absurd (dite_eq_right_of_eq_false (eq_false hjm)) hj
      | right R₂ =>
        obtain ⟨u, hu, _⟩ := ht
        cases r with
        | zero => exact Or.inr (Or.inl fun j ↦ j.elim0)
        | succ m =>
          have hmem := (t 0).2
          have heq := congrFun hu 0
          dsimp only [Function.comp_apply] at heq
          rw [heq] at hmem
          obtain ⟨_, _, h'⟩ := mem_orEmbedLeft.mp hmem
          cases h'
      | sep =>
        obtain ⟨_, ⟨b₂, hb₂⟩⟩ := ht
        dsimp only at hb₂
        have hmem := (t 1).2
        rw [hb₂] at hmem
        obtain ⟨_, _, h'⟩ := mem_orEmbedLeft.mp hmem
        cases h' }

/-- Value of `orExtendLeft` on an element of `orEmbedLeft X₁`. -/
theorem orExtendLeft_apply_mem {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) {X₁ Y₁ : Finset B₁} (hXY : X₁ ⊆ Y₁)
    (f₁ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft X₁))
    (himg : ∀ x : (orEmbedLeft (B₂ := B₂) X₁), f₁ x = .c1 ∨ ∃ a ∈ W₁, f₁ x = .inl a)
    (x : orEmbedLeft (B₂ := B₂) Y₁) (hx : x.1 ∈ orEmbedLeft (B₂ := B₂) X₁) :
    orExtendLeft W₁ W₂ hXY f₁ himg x = f₁ ⟨x.1, hx⟩ := by
  let _ : DecidablePred (· ∈ orEmbedLeft (B₂ := B₂) X₁) := Classical.decPred _
  change (if h : x.1 ∈ orEmbedLeft (B₂ := B₂) X₁ then f₁ ⟨x.1, h⟩ else OrElem.c1) = f₁ ⟨x.1, hx⟩
  exact dite_eq_left_of_eq_true (eq_true hx)

/-- Value of `orExtendLeft` outside `orEmbedLeft X₁`. -/
theorem orExtendLeft_apply_notMem {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) {X₁ Y₁ : Finset B₁} (hXY : X₁ ⊆ Y₁)
    (f₁ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft X₁))
    (himg : ∀ x : (orEmbedLeft (B₂ := B₂) X₁), f₁ x = .c1 ∨ ∃ a ∈ W₁, f₁ x = .inl a)
    (x : orEmbedLeft (B₂ := B₂) Y₁) (hx : x.1 ∉ orEmbedLeft (B₂ := B₂) X₁) :
    orExtendLeft W₁ W₂ hXY f₁ himg x = .c1 := by
  let _ : DecidablePred (· ∈ orEmbedLeft (B₂ := B₂) X₁) := Classical.decPred _
  change (if h : x.1 ∈ orEmbedLeft (B₂ := B₂) X₁ then f₁ ⟨x.1, h⟩ else OrElem.c1) = OrElem.c1
  exact dite_eq_right_of_eq_false (eq_false hx)

/-- **Lemma 3.3 (`lem:hom-or-extend`, right partial extension)**: Symmetric extension by `c₂` on
`Y₂ \ X₂`. -/
noncomputable def orExtendRight {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) {X₂ Y₂ : Finset B₂} (_hXY : X₂ ⊆ Y₂)
    (f₂ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight X₂))
    (himg : ∀ x : (orEmbedRight (B₁ := B₁) X₂), f₂ x = .c2 ∨ ∃ a ∈ W₂, f₂ x = .inr a) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight Y₂) :=
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  let _ : DecidablePred (· ∈ orEmbedRight (B₁ := B₁) X₂) := Classical.decPred _
  { toFun := fun x ↦ if hx : x.1 ∈ orEmbedRight (B₁ := B₁) X₂ then f₂ ⟨x.1, hx⟩ else .c2
    map_rel' := fun {r} R t ht ↦ by
      cases R with
      | left R₁ =>
        obtain ⟨u, hu, _⟩ := ht
        cases r with
        | zero => exact Or.inr (Or.inl fun j ↦ j.elim0)
        | succ m =>
          have hmem := (t 0).2
          have heq := congrFun hu 0
          dsimp only [Function.comp_apply] at heq
          rw [heq] at hmem
          obtain ⟨_, _, h'⟩ := mem_orEmbedRight.mp hmem
          cases h'
      | right R₂ =>
        by_cases hall : ∀ j, (t j).1 ∈ orEmbedRight (B₁ := B₁) X₂
        · have heq : (fun j ↦ if hx : (t j).1 ∈ orEmbedRight (B₁ := B₁) X₂ then f₂ ⟨(t j).1, hx⟩
              else .c2) = fun j ↦ f₂ ⟨(t j).1, hall j⟩ :=
            funext fun j ↦ dite_eq_left_of_eq_true (eq_true (hall j))
          rw [heq]
          exact f₂.map_rel (.right R₂) (fun j ↦ ⟨(t j).1, hall j⟩) ht
        · push Not at hall
          obtain ⟨k, hk⟩ := hall
          by_cases hallc : ∀ j, (if hx : (t j).1 ∈ orEmbedRight (B₁ := B₁) X₂ then
              f₂ ⟨(t j).1, hx⟩ else .c2) = .c2
          · exact Or.inr (Or.inl hallc)
          · push Not at hallc
            obtain ⟨j, hj⟩ := hallc
            right; right
            refine ⟨fun m ↦ ?_, ⟨j, ?_⟩, ⟨k, dite_eq_right_of_eq_false (eq_false hk)⟩⟩
            · dsimp only
              by_cases hm : (t m).1 ∈ orEmbedRight (B₁ := B₁) X₂
              · rw [dite_eq_left_of_eq_true (eq_true hm)]
                rcases himg ⟨(t m).1, hm⟩ with hc | ⟨a, _, ha⟩
                · exact Or.inl hc
                · exact Or.inr ⟨a, ha⟩
              · exact Or.inl (dite_eq_right_of_eq_false (eq_false hm))
            · dsimp only
              by_cases hjm : (t j).1 ∈ orEmbedRight (B₁ := B₁) X₂
              · rw [dite_eq_left_of_eq_true (eq_true hjm)] at hj ⊢
                rcases himg ⟨(t j).1, hjm⟩ with hc | ⟨a, haW, ha⟩
                · exact absurd hc hj
                · exact ⟨a, haW, ha⟩
              · exact absurd (dite_eq_right_of_eq_false (eq_false hjm)) hj
      | sep =>
        obtain ⟨⟨b₁, hb₁⟩, _⟩ := ht
        dsimp only at hb₁
        have hmem := (t 0).2
        rw [hb₁] at hmem
        obtain ⟨_, _, h'⟩ := mem_orEmbedRight.mp hmem
        cases h' }

/-- Value of `orExtendRight` on an element of `orEmbedRight X₂`. -/
theorem orExtendRight_apply_mem {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) {X₂ Y₂ : Finset B₂} (hXY : X₂ ⊆ Y₂)
    (f₂ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight X₂))
    (himg : ∀ x : (orEmbedRight (B₁ := B₁) X₂), f₂ x = .c2 ∨ ∃ a ∈ W₂, f₂ x = .inr a)
    (y : orEmbedRight (B₁ := B₁) Y₂) (hy : y.1 ∈ orEmbedRight (B₁ := B₁) X₂) :
    orExtendRight W₁ W₂ hXY f₂ himg y = f₂ ⟨y.1, hy⟩ := by
  let _ : DecidablePred (· ∈ orEmbedRight (B₁ := B₁) X₂) := Classical.decPred _
  change (if h : y.1 ∈ orEmbedRight (B₁ := B₁) X₂ then f₂ ⟨y.1, h⟩ else OrElem.c2) = f₂ ⟨y.1, hy⟩
  exact dite_eq_left_of_eq_true (eq_true hy)

/-- Value of `orExtendRight` outside `orEmbedRight X₂`. -/
theorem orExtendRight_apply_notMem {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) {X₂ Y₂ : Finset B₂} (hXY : X₂ ⊆ Y₂)
    (f₂ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight X₂))
    (himg : ∀ x : (orEmbedRight (B₁ := B₁) X₂), f₂ x = .c2 ∨ ∃ a ∈ W₂, f₂ x = .inr a)
    (y : orEmbedRight (B₁ := B₁) Y₂) (hy : y.1 ∉ orEmbedRight (B₁ := B₁) X₂) :
    orExtendRight W₁ W₂ hXY f₂ himg y = .c2 := by
  let _ : DecidablePred (· ∈ orEmbedRight (B₁ := B₁) X₂) := Classical.decPred _
  change (if h : y.1 ∈ orEmbedRight (B₁ := B₁) X₂ then f₂ ⟨y.1, h⟩ else OrElem.c2) = OrElem.c2
  exact dite_eq_right_of_eq_false (eq_false hy)

private theorem eqRec_partialHom_apply {L : Language.{u, v}} {B A : Type*}
    [L.Structure B] [L.Structure A] {X Y : Finset B} (h : X = Y)
    (f : PartialHom L (B := B) (A := A) X) (x : B) (hxY : x ∈ Y) :
    (h ▸ f : PartialHom L (B := B) (A := A) Y) ⟨x, hxY⟩ = f ⟨x, h ▸ hxY⟩ := by
  subst h; rfl

/-- **Lemma 3.4 (`lem:hom-or-compose`)**: Combining partial homomorphisms `f₁` on `X₁ ⊆ B₁` and
`f₂` on `X₂ ⊆ B₂` yields a partial homomorphism on `X₁ ∪ X₂` whenever one side stays inside `A_i`
and the other stays inside `W_{3-i} ∪ {c_{3-i}}`. -/
def orCompose {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [DecidableEq B₁] [DecidableEq B₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) {X₁ : Finset B₁} {X₂ : Finset B₂}
    (f₁ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft X₁))
    (f₂ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight X₂))
    (hcompat :
      ((∀ x, ∃ a₁, f₁ x = .inl a₁) ∧ (∀ y, f₂ y = .c2 ∨ ∃ a₂ ∈ W₂, f₂ y = .inr a₂)) ∨
      ((∀ y, ∃ a₂, f₂ y = .inr a₂) ∧ (∀ x, f₁ x = .c1 ∨ ∃ a₁ ∈ W₁, f₁ x = .inl a₁))) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
      (orEmbedLeft X₁ ∪ orEmbedRight X₂) :=
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  { toFun := fun x ↦
      if hx : x.1 ∈ orEmbedLeft (B₂ := B₂) X₁ then f₁ ⟨x.1, hx⟩
      else f₂ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
    map_rel' := fun {r} R t ht ↦ by
      cases R with
      | left R₁ =>
        obtain ⟨u, hu, hru⟩ := ht
        have hall : ∀ j, (t j).1 ∈ orEmbedLeft (B₂ := B₂) X₁ := fun j ↦ by
          have hmem := (t j).2
          have heq := congrFun hu j
          dsimp only [Function.comp_apply] at heq
          rcases Finset.mem_union.mp hmem with h₁ | h₂
          · exact h₁
          · rw [heq] at h₂
            obtain ⟨_, _, h'⟩ := mem_orEmbedRight.mp h₂
            cases h'
        have heq : (fun j ↦ if hx : (t j).1 ∈ orEmbedLeft (B₂ := B₂) X₁ then f₁ ⟨(t j).1, hx⟩
            else f₂ ⟨(t j).1, (Finset.mem_union.mp (t j).2).resolve_left hx⟩) =
            fun j ↦ f₁ ⟨(t j).1, hall j⟩ :=
          funext fun j ↦ dite_eq_left_of_eq_true (eq_true (hall j))
        rw [heq]
        exact f₁.map_rel (.left R₁) (fun j ↦ ⟨(t j).1, hall j⟩) ⟨u, hu, hru⟩
      | right R₂ =>
        obtain ⟨u, hu, hru⟩ := ht
        have hnone : ∀ j, (t j).1 ∉ orEmbedLeft (B₂ := B₂) X₁ := fun j h₁ ↦ by
          have heq := congrFun hu j
          dsimp only [Function.comp_apply] at heq
          rw [heq] at h₁
          obtain ⟨_, _, h'⟩ := mem_orEmbedLeft.mp h₁
          cases h'
        have hall : ∀ j, (t j).1 ∈ orEmbedRight (B₁ := B₁) X₂ := fun j ↦
          (Finset.mem_union.mp (t j).2).resolve_left (hnone j)
        have heq : (fun j ↦ if hx : (t j).1 ∈ orEmbedLeft (B₂ := B₂) X₁ then f₁ ⟨(t j).1, hx⟩
            else f₂ ⟨(t j).1, (Finset.mem_union.mp (t j).2).resolve_left hx⟩) =
            fun j ↦ f₂ ⟨(t j).1, hall j⟩ :=
          funext fun j ↦ dite_eq_right_of_eq_false (eq_false (hnone j))
        rw [heq]
        exact f₂.map_rel (.right R₂) (fun j ↦ ⟨(t j).1, hall j⟩) ⟨u, hu, hru⟩
      | sep =>
        obtain ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ := ht
        dsimp only at hb₁ hb₂
        have h0 : (t 0).1 ∈ orEmbedLeft (B₂ := B₂) X₁ := by
          rcases Finset.mem_union.mp (t 0).2 with h₁ | h₂
          · exact h₁
          · rw [hb₁] at h₂
            obtain ⟨_, _, h'⟩ := mem_orEmbedRight.mp h₂
            cases h'
        have h1 : (t 1).1 ∉ orEmbedLeft (B₂ := B₂) X₁ := by
          intro h₁
          rw [hb₂] at h₁
          obtain ⟨_, _, h'⟩ := mem_orEmbedLeft.mp h₁
          cases h'
        have hv0 : (if hx : (t 0).1 ∈ orEmbedLeft (B₂ := B₂) X₁ then f₁ ⟨(t 0).1, hx⟩
            else f₂ ⟨(t 0).1, (Finset.mem_union.mp (t 0).2).resolve_left hx⟩) =
            f₁ ⟨(t 0).1, h0⟩ := dite_eq_left_of_eq_true (eq_true h0)
        have hv1 : (if hx : (t 1).1 ∈ orEmbedLeft (B₂ := B₂) X₁ then f₁ ⟨(t 1).1, hx⟩
            else f₂ ⟨(t 1).1, (Finset.mem_union.mp (t 1).2).resolve_left hx⟩) =
            f₂ ⟨(t 1).1, (Finset.mem_union.mp (t 1).2).resolve_left h1⟩ :=
          dite_eq_right_of_eq_false (eq_false h1)
        rcases hcompat with ⟨hL, hR⟩ | ⟨hR, hL⟩
        · left
          dsimp only
          rw [hv0, hv1]
          exact ⟨hL _, hR _⟩
        · right
          dsimp only
          rw [hv0, hv1]
          exact ⟨hL _, hR _⟩ }

/-- Evaluation of `orCompose` on `X₁`. -/
theorem orCompose_left {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [DecidableEq B₁] [DecidableEq B₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) {X₁ : Finset B₁} {X₂ : Finset B₂}
    (f₁ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft X₁))
    (f₂ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight X₂))
    (hcompat)
    (x : orEmbedLeft (B₂ := B₂) X₁) :
    orCompose (L₁ := L₁) (L₂ := L₂) W₁ W₂ f₁ f₂ hcompat
      ⟨x.1, Finset.mem_union_left _ x.2⟩ = f₁ x :=
  dite_eq_left_of_eq_true (eq_true x.2)

/-- Evaluation of `orCompose` on `X₂`. -/
theorem orCompose_right {L₁ L₂ : Language.{u, v}} {A₁ A₂ B₁ B₂ : Type*}
    [DecidableEq B₁] [DecidableEq B₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) {X₁ : Finset B₁} {X₂ : Finset B₂}
    (f₁ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedLeft X₁))
    (f₂ : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
          let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
          PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) (orEmbedRight X₂))
    (hcompat)
    (y : orEmbedRight (B₁ := B₁) X₂) :
    orCompose (L₁ := L₁) (L₂ := L₂) W₁ W₂ f₁ f₂ hcompat
      ⟨y.1, Finset.mem_union_right _ y.2⟩ = f₂ y := by
  have hnot : y.1 ∉ orEmbedLeft (B₂ := B₂) X₁ := by
    intro h₁
    obtain ⟨_, _, h⟩ := mem_orEmbedLeft.mp h₁
    obtain ⟨_, _, h'⟩ := mem_orEmbedRight.mp y.2
    cases h.symm.trans h'
  exact dite_eq_right_of_eq_false (eq_false hnot)

/-- **Corollary 3.5 (`cor:hom-or-compose-simple`, left side)**: A global homomorphism
`f₁ : B₁ → A₁` and a partial homomorphism `f₂ : B₂[X₂] → A₂` with image in `W₂` combine to a
global homomorphism `g : OR[B₁, B₂] → OR[A₁, A₂, W₁, W₂]` agreeing with `f₁` on `B₁` and `f₂`
on `X₂`. -/
theorem cor_hom_or_compose_simple_left {L₁ L₂ : Language.{u, v}}
    {A₁ A₂ B₁ B₂ : Type*} [Finite B₁] [Finite B₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂)
    (f₁ : B₁ →[L₁] A₁) {X₂ : Finset B₂} (f₂ : PartialHom L₂ (B := B₂) (A := A₂) X₂)
    (hW₂ : ∀ y, f₂ y ∈ W₂) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    ∃ g : (B₁ ⊕ B₂) →[orLang L₁ L₂] (OrElem A₁ A₂),
      (∀ b₁ : B₁, g (Sum.inl b₁) = OrElem.inl (f₁ b₁)) ∧
      (∀ y : X₂, g (Sum.inr y.1) = OrElem.inr (f₂ y)) := by
  classical
  let _ : Fintype B₁ := Fintype.ofFinite B₁
  let _ : Fintype B₂ := Fintype.ofFinite B₂
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  let e₁ := orEmbedPartialLeft (L₂ := L₂) (B₂ := B₂) W₁ W₂ (PartialHom.ofHom f₁ Finset.univ)
  let e₂ := orEmbedPartialRight (L₁ := L₁) (B₁ := B₁) W₁ W₂ f₂
  have he₂ : ∀ x : (orEmbedRight (B₁ := B₁) X₂), e₂ x = .c2 ∨ ∃ a ∈ W₂, e₂ x = .inr a := by
    intro x
    obtain ⟨b₂, hb₂, hEq⟩ := mem_orEmbedRight.mp x.2
    have hx : x = ⟨Sum.inr b₂, hEq ▸ x.2⟩ := Subtype.ext hEq
    rw [hx, orEmbedPartialRight_apply (L₁ := L₁) W₁ W₂ f₂ b₂ hb₂]
    exact Or.inr ⟨f₂ ⟨b₂, hb₂⟩, hW₂ ⟨b₂, hb₂⟩, rfl⟩
  let ext₂ := orExtendRight W₁ W₂ (Finset.subset_univ X₂) e₂ he₂
  have hext₂ : ∀ y : (orEmbedRight (B₁ := B₁) Finset.univ),
      ext₂ y = .c2 ∨ ∃ a ∈ W₂, ext₂ y = .inr a := by
    intro y
    by_cases hy : y.1 ∈ orEmbedRight (B₁ := B₁) X₂
    · rw [orExtendRight_apply_mem W₁ W₂ _ e₂ he₂ y hy]; exact he₂ ⟨y.1, hy⟩
    · exact Or.inl (orExtendRight_apply_notMem W₁ W₂ _ e₂ he₂ y hy)
  have he₁ : ∀ x : (orEmbedLeft (B₂ := B₂) Finset.univ), ∃ a₁, e₁ x = .inl a₁ := by
    intro x
    obtain ⟨b₁, hb₁, hEq⟩ := mem_orEmbedLeft.mp x.2
    have hx : x = ⟨Sum.inl b₁, hEq ▸ x.2⟩ := Subtype.ext hEq
    rw [hx, orEmbedPartialLeft_apply (L₂ := L₂) W₁ W₂ (PartialHom.ofHom f₁ Finset.univ) b₁ hb₁]
    exact ⟨f₁ b₁, rfl⟩
  let c := orCompose W₁ W₂ e₁ ext₂ (Or.inl ⟨he₁, hext₂⟩)
  have huniv : orEmbedLeft (B₂ := B₂) (Finset.univ : Finset B₁) ∪
      orEmbedRight (B₁ := B₁) (Finset.univ : Finset B₂) = Finset.univ := by
    ext x
    cases x with
    | inl b₁ => simp [mem_orEmbedLeft]
    | inr b₂ => simp [mem_orEmbedRight]
  refine ⟨PartialHom.toHom (huniv ▸ c), fun b₁ ↦ ?_, fun y ↦ ?_⟩
  · have hmem : (Sum.inl b₁ : B₁ ⊕ B₂) ∈ orEmbedLeft (B₂ := B₂) (Finset.univ : Finset B₁) :=
      mem_orEmbedLeft.mpr ⟨b₁, Finset.mem_univ b₁, rfl⟩
    have h1 : PartialHom.toHom (huniv ▸ c) (Sum.inl b₁) =
        c ⟨Sum.inl b₁, Finset.mem_union_left _ hmem⟩ :=
      eqRec_partialHom_apply huniv c (Sum.inl b₁) (Finset.mem_univ _)
    rw [h1, orCompose_left W₁ W₂ e₁ ext₂ (Or.inl ⟨he₁, hext₂⟩) ⟨Sum.inl b₁, hmem⟩]
    exact orEmbedPartialLeft_apply (L₂ := L₂) W₁ W₂ (PartialHom.ofHom f₁ Finset.univ) b₁
      (Finset.mem_univ b₁) hmem
  · have hmem : (Sum.inr y.1 : B₁ ⊕ B₂) ∈ orEmbedRight (B₁ := B₁) (Finset.univ : Finset B₂) :=
      mem_orEmbedRight.mpr ⟨y.1, Finset.mem_univ y.1, rfl⟩
    have hmemX : (Sum.inr y.1 : B₁ ⊕ B₂) ∈ orEmbedRight (B₁ := B₁) X₂ :=
      mem_orEmbedRight.mpr ⟨y.1, y.2, rfl⟩
    have h1 : PartialHom.toHom (huniv ▸ c) (Sum.inr y.1) =
        c ⟨Sum.inr y.1, Finset.mem_union_right _ hmem⟩ :=
      eqRec_partialHom_apply huniv c (Sum.inr y.1) (Finset.mem_univ _)
    rw [h1, orCompose_right W₁ W₂ e₁ ext₂ (Or.inl ⟨he₁, hext₂⟩) ⟨Sum.inr y.1, hmem⟩]
    rw [orExtendRight_apply_mem W₁ W₂ _ e₂ he₂ ⟨Sum.inr y.1, hmem⟩ hmemX]
    exact orEmbedPartialRight_apply (L₁ := L₁) W₁ W₂ f₂ y.1 y.2 hmemX

/-- **Corollary 3.5 (`cor:hom-or-compose-simple`, right side)**: Symmetric version with
`f₂ : B₂ → A₂` and `f₁ : B₁[X₁] → A₁` landing in `W₁`. -/
theorem cor_hom_or_compose_simple_right {L₁ L₂ : Language.{u, v}}
    {A₁ A₂ B₁ B₂ : Type*} [Finite B₁] [Finite B₂]
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂)
    (f₂ : B₂ →[L₂] A₂) {X₁ : Finset B₁} (f₁ : PartialHom L₁ (B := B₁) (A := A₁) X₁)
    (hW₁ : ∀ x, f₁ x ∈ W₁) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    ∃ g : (B₁ ⊕ B₂) →[orLang L₁ L₂] (OrElem A₁ A₂),
      (∀ b₂ : B₂, g (Sum.inr b₂) = OrElem.inr (f₂ b₂)) ∧
      (∀ x : X₁, g (Sum.inl x.1) = OrElem.inl (f₁ x)) := by
  classical
  let _ : Fintype B₁ := Fintype.ofFinite B₁
  let _ : Fintype B₂ := Fintype.ofFinite B₂
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  let e₂ := orEmbedPartialRight (L₁ := L₁) (B₁ := B₁) W₁ W₂ (PartialHom.ofHom f₂ Finset.univ)
  let e₁ := orEmbedPartialLeft (L₂ := L₂) (B₂ := B₂) W₁ W₂ f₁
  have he₁ : ∀ x : (orEmbedLeft (B₂ := B₂) X₁), e₁ x = .c1 ∨ ∃ a ∈ W₁, e₁ x = .inl a := by
    intro x
    obtain ⟨b₁, hb₁, hEq⟩ := mem_orEmbedLeft.mp x.2
    have hx : x = ⟨Sum.inl b₁, hEq ▸ x.2⟩ := Subtype.ext hEq
    rw [hx, orEmbedPartialLeft_apply (L₂ := L₂) W₁ W₂ f₁ b₁ hb₁]
    exact Or.inr ⟨f₁ ⟨b₁, hb₁⟩, hW₁ ⟨b₁, hb₁⟩, rfl⟩
  let ext₁ := orExtendLeft W₁ W₂ (Finset.subset_univ X₁) e₁ he₁
  have hext₁ : ∀ x : (orEmbedLeft (B₂ := B₂) Finset.univ),
      ext₁ x = .c1 ∨ ∃ a ∈ W₁, ext₁ x = .inl a := by
    intro x
    by_cases hx : x.1 ∈ orEmbedLeft (B₂ := B₂) X₁
    · rw [orExtendLeft_apply_mem W₁ W₂ _ e₁ he₁ x hx]; exact he₁ ⟨x.1, hx⟩
    · exact Or.inl (orExtendLeft_apply_notMem W₁ W₂ _ e₁ he₁ x hx)
  have he₂ : ∀ y : (orEmbedRight (B₁ := B₁) Finset.univ), ∃ a₂, e₂ y = .inr a₂ := by
    intro y
    obtain ⟨b₂, hb₂, hEq⟩ := mem_orEmbedRight.mp y.2
    have hy : y = ⟨Sum.inr b₂, hEq ▸ y.2⟩ := Subtype.ext hEq
    rw [hy, orEmbedPartialRight_apply (L₁ := L₁) W₁ W₂ (PartialHom.ofHom f₂ Finset.univ) b₂ hb₂]
    exact ⟨f₂ b₂, rfl⟩
  let c := orCompose W₁ W₂ ext₁ e₂ (Or.inr ⟨he₂, hext₁⟩)
  have huniv : orEmbedLeft (B₂ := B₂) (Finset.univ : Finset B₁) ∪
      orEmbedRight (B₁ := B₁) (Finset.univ : Finset B₂) = Finset.univ := by
    ext x
    cases x with
    | inl b₁ => simp [mem_orEmbedLeft]
    | inr b₂ => simp [mem_orEmbedRight]
  refine ⟨PartialHom.toHom (huniv ▸ c), fun b₂ ↦ ?_, fun x ↦ ?_⟩
  · have hmem : (Sum.inr b₂ : B₁ ⊕ B₂) ∈ orEmbedRight (B₁ := B₁) (Finset.univ : Finset B₂) :=
      mem_orEmbedRight.mpr ⟨b₂, Finset.mem_univ b₂, rfl⟩
    have h1 : PartialHom.toHom (huniv ▸ c) (Sum.inr b₂) =
        c ⟨Sum.inr b₂, Finset.mem_union_right _ hmem⟩ :=
      eqRec_partialHom_apply huniv c (Sum.inr b₂) (Finset.mem_univ _)
    rw [h1, orCompose_right W₁ W₂ ext₁ e₂ (Or.inr ⟨he₂, hext₁⟩) ⟨Sum.inr b₂, hmem⟩]
    exact orEmbedPartialRight_apply (L₁ := L₁) W₁ W₂ (PartialHom.ofHom f₂ Finset.univ) b₂
      (Finset.mem_univ b₂) hmem
  · have hmem : (Sum.inl x.1 : B₁ ⊕ B₂) ∈ orEmbedLeft (B₂ := B₂) (Finset.univ : Finset B₁) :=
      mem_orEmbedLeft.mpr ⟨x.1, Finset.mem_univ x.1, rfl⟩
    have hmemX : (Sum.inl x.1 : B₁ ⊕ B₂) ∈ orEmbedLeft (B₂ := B₂) X₁ :=
      mem_orEmbedLeft.mpr ⟨x.1, x.2, rfl⟩
    have h1 : PartialHom.toHom (huniv ▸ c) (Sum.inl x.1) =
        c ⟨Sum.inl x.1, Finset.mem_union_left _ hmem⟩ :=
      eqRec_partialHom_apply huniv c (Sum.inl x.1) (Finset.mem_univ _)
    rw [h1, orCompose_left W₁ W₂ ext₁ e₂ (Or.inr ⟨he₂, hext₁⟩) ⟨Sum.inl x.1, hmem⟩]
    rw [orExtendLeft_apply_mem W₁ W₂ _ e₁ he₁ ⟨Sum.inl x.1, hmem⟩ hmemX]
    exact orEmbedPartialLeft_apply (L₂ := L₂) W₁ W₂ f₁ x.1 x.2 hmemX

/-- Extract a `PartialHom L₁ (B := B₁) (A := A₁) (orLeftProj X)` from a partial hom
`f : OR[B₁, B₂][X] → A` that maps every left vertex of `X` into `A₁`. -/
noncomputable def orExtractLeft {L₁ L₂ : Language.{u, v}} [IsEmpty (L₁.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    {W₁ : Set A₁} {W₂ : Set A₂} {X : Finset (B₁ ⊕ B₂)}
    (f : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) X)
    (hL : ∀ (b₁ : B₁) (hb : b₁ ∈ orLeftProj X),
      ∃ a₁ : A₁, f ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁) :
    PartialHom L₁ (B := B₁) (A := A₁) (orLeftProj X) where
  toFun b := Classical.choose (hL b.1 b.2)
  map_rel' := fun {r} R₁ t ht ↦ by
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    have hg : ∀ j, f ⟨Sum.inl (t j).1, mem_orLeftProj.mp (t j).2⟩ =
        OrElem.inl (Classical.choose (hL (t j).1 (t j).2)) :=
      fun j ↦ Classical.choose_spec (hL (t j).1 (t j).2)
    have hmap := f.map_rel (.left R₁)
      (fun j ↦ ⟨Sum.inl (t j).1, mem_orLeftProj.mp (t j).2⟩)
      ⟨fun j ↦ (t j).1, rfl, ht⟩
    rcases hmap with ⟨u, hu, hru⟩ | hc1 | ⟨_, _, k, hk⟩
    · have hEq : (fun j ↦ Classical.choose (hL (t j).1 (t j).2)) = u := funext fun j ↦ by
        have h1 : f ⟨Sum.inl (t j).1, mem_orLeftProj.mp (t j).2⟩ = OrElem.inl (u j) :=
          congrFun hu j
        rw [hg j] at h1
        exact OrElem.inl.inj h1
      exact hEq.symm ▸ hru
    · cases r with
      | zero => exact isEmptyElim R₁
      | succ m =>
        have h1 : f ⟨Sum.inl (t 0).1, mem_orLeftProj.mp (t 0).2⟩ = .c1 := hc1 0
        rw [hg 0] at h1
        exact absurd h1 (by simp)
    · have h1 : f ⟨Sum.inl (t k).1, mem_orLeftProj.mp (t k).2⟩ = .c1 := hk
      rw [hg k] at h1
      exact absurd h1 (by simp)

/-- Specification of `orExtractLeft`: `OrElem.inl (orExtractLeft f hL b) = f (Sum.inl b)`. -/
theorem orExtractLeft_spec {L₁ L₂ : Language.{u, v}} [IsEmpty (L₁.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    {W₁ : Set A₁} {W₂ : Set A₂} {X : Finset (B₁ ⊕ B₂)}
    (f : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) X)
    (hL : ∀ (b₁ : B₁) (hb : b₁ ∈ orLeftProj X),
      ∃ a₁ : A₁, f ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁)
    (b : orLeftProj X) :
    OrElem.inl (orExtractLeft f hL b) = f ⟨Sum.inl b.1, mem_orLeftProj.mp b.2⟩ :=
  (Classical.choose_spec (hL b.1 b.2)).symm

/-- Extract a `PartialHom L₂ (B := B₂) (A := A₂) (orRightProj X)` from a partial hom
`f : OR[B₁, B₂][X] → A` that maps every right vertex of `X` into `A₂`. -/
noncomputable def orExtractRight {L₁ L₂ : Language.{u, v}} [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    {W₁ : Set A₁} {W₂ : Set A₂} {X : Finset (B₁ ⊕ B₂)}
    (f : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) X)
    (hR : ∀ (b₂ : B₂) (hb : b₂ ∈ orRightProj X),
      ∃ a₂ : A₂, f ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂) :
    PartialHom L₂ (B := B₂) (A := A₂) (orRightProj X) where
  toFun b := Classical.choose (hR b.1 b.2)
  map_rel' := fun {r} R₂ t ht ↦ by
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    have hg : ∀ j, f ⟨Sum.inr (t j).1, mem_orRightProj.mp (t j).2⟩ =
        OrElem.inr (Classical.choose (hR (t j).1 (t j).2)) :=
      fun j ↦ Classical.choose_spec (hR (t j).1 (t j).2)
    have hmap := f.map_rel (.right R₂)
      (fun j ↦ ⟨Sum.inr (t j).1, mem_orRightProj.mp (t j).2⟩)
      ⟨fun j ↦ (t j).1, rfl, ht⟩
    rcases hmap with ⟨u, hu, hru⟩ | hc2 | ⟨_, _, k, hk⟩
    · have hEq : (fun j ↦ Classical.choose (hR (t j).1 (t j).2)) = u := funext fun j ↦ by
        have h1 : f ⟨Sum.inr (t j).1, mem_orRightProj.mp (t j).2⟩ = OrElem.inr (u j) :=
          congrFun hu j
        rw [hg j] at h1
        exact OrElem.inr.inj h1
      exact hEq.symm ▸ hru
    · cases r with
      | zero => exact isEmptyElim R₂
      | succ m =>
        have h1 : f ⟨Sum.inr (t 0).1, mem_orRightProj.mp (t 0).2⟩ = .c2 := hc2 0
        rw [hg 0] at h1
        exact absurd h1 (by simp)
    · have h1 : f ⟨Sum.inr (t k).1, mem_orRightProj.mp (t k).2⟩ = .c2 := hk
      rw [hg k] at h1
      exact absurd h1 (by simp)

/-- Specification of `orExtractRight`: `OrElem.inr (orExtractRight f hR b) = f (Sum.inr b)`. -/
theorem orExtractRight_spec {L₁ L₂ : Language.{u, v}} [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    {W₁ : Set A₁} {W₂ : Set A₂} {X : Finset (B₁ ⊕ B₂)}
    (f : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) X)
    (hR : ∀ (b₂ : B₂) (hb : b₂ ∈ orRightProj X),
      ∃ a₂ : A₂, f ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂)
    (b : orRightProj X) :
    OrElem.inr (orExtractRight f hR b) = f ⟨Sum.inr b.1, mem_orRightProj.mp b.2⟩ :=
  (Classical.choose_spec (hR b.1 b.2)).symm

/-- **Lemma 3.6 (`lem:hom-or-k-consistency`, general form)**: If a partial homomorphism
`f : OR[B₁, B₂][X] → OR[A₁, A₂, W₁, W₂]` (`|X| ≤ k`) restricts on one side `i` into
`kConsistency L_i B_i A_i k (X ∩ B_i)` and maps the other side `X ∩ B_{3-i}` into
`W_{3-i} ∪ {c_{3-i}}`, then `f ∈ kConsistency (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) k X`. -/
theorem lem_hom_or_k_consistency {L₁ L₂ : Language.{u, v}}
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*}
    [L₁.Structure A₁] [L₂.Structure A₂] [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) (k : ℕ)
    (X : {S : Finset (B₁ ⊕ B₂) // #S ≤ k})
    (f : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) X.1)
    (hcond :
      (∃ hL : ∀ b₁ (hb : b₁ ∈ orLeftProj X.1),
          ∃ a₁, f ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁,
        orExtractLeft f hL ∈ kConsistency L₁ B₁ A₁ k
          ⟨orLeftProj X.1, (card_orLeftProj_le X.1).trans X.2⟩ ∧
        ∀ b₂ (hb : b₂ ∈ orRightProj X.1),
          f ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .c2 ∨
            ∃ a₂ ∈ W₂, f ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂) ∨
      (∃ hR : ∀ b₂ (hb : b₂ ∈ orRightProj X.1),
          ∃ a₂, f ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂,
        orExtractRight f hR ∈ kConsistency L₂ B₂ A₂ k
          ⟨orRightProj X.1, (card_orRightProj_le X.1).trans X.2⟩ ∧
        ∀ b₁ (hb : b₁ ∈ orLeftProj X.1),
          f ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .c1 ∨
            ∃ a₁ ∈ W₁, f ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁)) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    f ∈ kConsistency (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) k X := by
  classical
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  let H : KConsistencyFamily (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) k := fun Z ↦
    {g |
      (∃ hL : ∀ b₁ (hb : b₁ ∈ orLeftProj Z.1),
          ∃ a₁, g ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁,
        orExtractLeft g hL ∈ kConsistency L₁ B₁ A₁ k
          ⟨orLeftProj Z.1, (card_orLeftProj_le Z.1).trans Z.2⟩ ∧
        ∀ b₂ (hb : b₂ ∈ orRightProj Z.1),
          g ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .c2 ∨
            ∃ a₂ ∈ W₂, g ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂) ∨
      (∃ hR : ∀ b₂ (hb : b₂ ∈ orRightProj Z.1),
          ∃ a₂, g ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂,
        orExtractRight g hR ∈ kConsistency L₂ B₂ A₂ k
          ⟨orRightProj Z.1, (card_orRightProj_le Z.1).trans Z.2⟩ ∧
        ∀ b₁ (hb : b₁ ∈ orLeftProj Z.1),
          g ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .c1 ∨
            ∃ a₁ ∈ W₁, g ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁)}
  have hH_cons : IsKConsistent H := by
    rw [isKConsistent_iff]
    constructor
    · -- Forth-condition
      intro Z₂ Z₁ hsub g hg
      rcases hg with ⟨hL, hkc, hW⟩ | ⟨hR, hkc, hW⟩
      · obtain ⟨g₁, hg₁_mem, hg₁_res⟩ :=
          (isKConsistent_iff.mp (isKConsistent_kConsistency L₁ B₁ A₁ k)).1
            ⟨orLeftProj Z₂.1, (card_orLeftProj_le Z₂.1).trans Z₂.2⟩
            ⟨orLeftProj Z₁.1, (card_orLeftProj_le Z₁.1).trans Z₁.2⟩
            (orLeftProj_mono hsub) (orExtractLeft g hL) hkc
        have hRsub : orEmbedRight (B₁ := B₁) (orRightProj Z₁.1) ⊆ Z₁.1 := fun x hx ↦ by
          obtain ⟨b₂, hb₂, rfl⟩ := mem_orEmbedRight.mp hx; exact mem_orRightProj.mp hb₂
        let gR : PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
            (orEmbedRight (orRightProj Z₁.1)) := g.restrict hRsub
        have hgR_img : ∀ x : (orEmbedRight (B₁ := B₁) (orRightProj Z₁.1)),
            gR x = .c2 ∨ ∃ a₂ ∈ W₂, gR x = .inr a₂ := fun x ↦ by
          obtain ⟨b₂, hb₂, hEq⟩ := mem_orEmbedRight.mp x.2
          have : gR x = g ⟨Sum.inr b₂, mem_orRightProj.mp hb₂⟩ := by
            dsimp only [gR, PartialHom.restrict_apply]
            exact congrArg g (Subtype.ext hEq)
          rw [this]; exact hW b₂ hb₂
        let e₁ := orEmbedPartialLeft (L₂ := L₂) (B₂ := B₂) W₁ W₂ g₁
        let ext₂ := orExtendRight W₁ W₂ (orRightProj_mono hsub) gR hgR_img
        have he₁ : ∀ x, ∃ a₁, e₁ x = .inl a₁ := fun x ↦ by
          obtain ⟨b₁, hb₁, hEq⟩ := mem_orEmbedLeft.mp x.2
          have hx : x = ⟨Sum.inl b₁, hEq ▸ x.2⟩ := Subtype.ext hEq
          rw [hx, orEmbedPartialLeft_apply (L₂ := L₂) W₁ W₂ g₁ b₁ hb₁]
          exact ⟨g₁ ⟨b₁, hb₁⟩, rfl⟩
        have hext₂ : ∀ y, ext₂ y = .c2 ∨ ∃ a₂ ∈ W₂, ext₂ y = .inr a₂ := fun y ↦ by
          by_cases hy : y.1 ∈ orEmbedRight (B₁ := B₁) (orRightProj Z₁.1)
          · rw [orExtendRight_apply_mem W₁ W₂ _ gR hgR_img y hy]; exact hgR_img ⟨y.1, hy⟩
          · exact Or.inl (orExtendRight_apply_notMem W₁ W₂ _ gR hgR_img y hy)
        let g' : PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) Z₂.1 :=
          (orEmbed_proj_union Z₂.1) ▸ orCompose W₁ W₂ e₁ ext₂ (Or.inl ⟨he₁, hext₂⟩)
        have hg'_inl : ∀ b₁ (hb : b₁ ∈ orLeftProj Z₂.1),
            g' ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = OrElem.inl (g₁ ⟨b₁, hb⟩) := by
          intro b₁ hb
          have hmem : (Sum.inl b₁ : B₁ ⊕ B₂) ∈ orEmbedLeft (B₂ := B₂) (orLeftProj Z₂.1) :=
            mem_orEmbedLeft.mpr ⟨b₁, hb, rfl⟩
          have hcast : g' ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ =
              orCompose W₁ W₂ e₁ ext₂ (Or.inl ⟨he₁, hext₂⟩)
                ⟨Sum.inl b₁, Finset.mem_union_left _ hmem⟩ :=
            eqRec_partialHom_apply (orEmbed_proj_union Z₂.1) _ (Sum.inl b₁) _
          rw [hcast, orCompose_left W₁ W₂ e₁ ext₂ (Or.inl ⟨he₁, hext₂⟩) ⟨Sum.inl b₁, hmem⟩]
          exact orEmbedPartialLeft_apply (L₂ := L₂) W₁ W₂ g₁ b₁ hb hmem
        have hg'_inr : ∀ b₂ (hb : b₂ ∈ orRightProj Z₂.1),
            g' ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ =
              ext₂ ⟨Sum.inr b₂, mem_orEmbedRight.mpr ⟨b₂, hb, rfl⟩⟩ := by
          intro b₂ hb
          have hmem : (Sum.inr b₂ : B₁ ⊕ B₂) ∈ orEmbedRight (B₁ := B₁) (orRightProj Z₂.1) :=
            mem_orEmbedRight.mpr ⟨b₂, hb, rfl⟩
          have hcast : g' ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ =
              orCompose W₁ W₂ e₁ ext₂ (Or.inl ⟨he₁, hext₂⟩)
                ⟨Sum.inr b₂, Finset.mem_union_right _ hmem⟩ :=
            eqRec_partialHom_apply (orEmbed_proj_union Z₂.1) _ (Sum.inr b₂) _
          rw [hcast, orCompose_right W₁ W₂ e₁ ext₂ (Or.inl ⟨he₁, hext₂⟩) ⟨Sum.inr b₂, hmem⟩]
        refine ⟨g', ?_, ?_⟩
        · left
          have hL' : ∀ b₁ (hb : b₁ ∈ orLeftProj Z₂.1),
              ∃ a₁, g' ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁ :=
            fun b₁ hb ↦ ⟨g₁ ⟨b₁, hb⟩, hg'_inl b₁ hb⟩
          refine ⟨hL', ?_, fun b₂ hb ↦ ?_⟩
          · have hEq : orExtractLeft g' hL' = g₁ := by
              ext b
              exact OrElem.inl.inj (by
                change OrElem.inl (orExtractLeft g' hL' b) = OrElem.inl (g₁ b)
                rw [orExtractLeft_spec, hg'_inl b.1 b.2])
            rw [hEq]; exact hg₁_mem
          · rw [hg'_inr b₂ hb]; exact hext₂ _
        · ext ⟨x, hx⟩
          cases x with
          | inl b₁ =>
            have hb₁ : b₁ ∈ orLeftProj Z₁.1 := mem_orLeftProj.mpr hx
            have h1 := hg'_inl b₁ (orLeftProj_mono hsub hb₁)
            have h2 := congrArg (fun p : PartialHom L₁ (B := B₁) (A := A₁) (orLeftProj Z₁.1) ↦
              p ⟨b₁, hb₁⟩) hg₁_res
            dsimp only [PartialHom.restrict_apply] at h2 ⊢
            change g' ⟨Sum.inl b₁, hsub hx⟩ = g ⟨Sum.inl b₁, hx⟩
            rw [h1, h2, orExtractLeft_spec]
          | inr b₂ =>
            have hb₂ : b₂ ∈ orRightProj Z₁.1 := mem_orRightProj.mpr hx
            have h1 := hg'_inr b₂ (orRightProj_mono hsub hb₂)
            change g' ⟨Sum.inr b₂, hsub hx⟩ = g ⟨Sum.inr b₂, hx⟩
            rw [h1]
            have hmem : (Sum.inr b₂ : B₁ ⊕ B₂) ∈ orEmbedRight (B₁ := B₁) (orRightProj Z₁.1) :=
              mem_orEmbedRight.mpr ⟨b₂, hb₂, rfl⟩
            rw [orExtendRight_apply_mem W₁ W₂ _ gR hgR_img _ hmem]
            rfl
      · obtain ⟨g₂, hg₂_mem, hg₂_res⟩ :=
          (isKConsistent_iff.mp (isKConsistent_kConsistency L₂ B₂ A₂ k)).1
            ⟨orRightProj Z₂.1, (card_orRightProj_le Z₂.1).trans Z₂.2⟩
            ⟨orRightProj Z₁.1, (card_orRightProj_le Z₁.1).trans Z₁.2⟩
            (orRightProj_mono hsub) (orExtractRight g hR) hkc
        have hLsub : orEmbedLeft (B₂ := B₂) (orLeftProj Z₁.1) ⊆ Z₁.1 := fun x hx ↦ by
          obtain ⟨b₁, hb₁, rfl⟩ := mem_orEmbedLeft.mp hx; exact mem_orLeftProj.mp hb₁
        let gL : PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂)
            (orEmbedLeft (orLeftProj Z₁.1)) := g.restrict hLsub
        have hgL_img : ∀ x : (orEmbedLeft (B₂ := B₂) (orLeftProj Z₁.1)),
            gL x = .c1 ∨ ∃ a₁ ∈ W₁, gL x = .inl a₁ := fun x ↦ by
          obtain ⟨b₁, hb₁, hEq⟩ := mem_orEmbedLeft.mp x.2
          have : gL x = g ⟨Sum.inl b₁, mem_orLeftProj.mp hb₁⟩ := by
            dsimp only [gL, PartialHom.restrict_apply]
            exact congrArg g (Subtype.ext hEq)
          rw [this]; exact hW b₁ hb₁
        let e₂ := orEmbedPartialRight (L₁ := L₁) (B₁ := B₁) W₁ W₂ g₂
        let ext₁ := orExtendLeft W₁ W₂ (orLeftProj_mono hsub) gL hgL_img
        have he₂ : ∀ y, ∃ a₂, e₂ y = .inr a₂ := fun y ↦ by
          obtain ⟨b₂, hb₂, hEq⟩ := mem_orEmbedRight.mp y.2
          have hy : y = ⟨Sum.inr b₂, hEq ▸ y.2⟩ := Subtype.ext hEq
          rw [hy, orEmbedPartialRight_apply (L₁ := L₁) W₁ W₂ g₂ b₂ hb₂]
          exact ⟨g₂ ⟨b₂, hb₂⟩, rfl⟩
        have hext₁ : ∀ x, ext₁ x = .c1 ∨ ∃ a₁ ∈ W₁, ext₁ x = .inl a₁ := fun x ↦ by
          by_cases hx : x.1 ∈ orEmbedLeft (B₂ := B₂) (orLeftProj Z₁.1)
          · rw [orExtendLeft_apply_mem W₁ W₂ _ gL hgL_img x hx]; exact hgL_img ⟨x.1, hx⟩
          · exact Or.inl (orExtendLeft_apply_notMem W₁ W₂ _ gL hgL_img x hx)
        let g' : PartialHom (orLang L₁ L₂) (B := B₁ ⊕ B₂) (A := OrElem A₁ A₂) Z₂.1 :=
          (orEmbed_proj_union Z₂.1) ▸ orCompose W₁ W₂ ext₁ e₂ (Or.inr ⟨he₂, hext₁⟩)
        have hg'_inr : ∀ b₂ (hb : b₂ ∈ orRightProj Z₂.1),
            g' ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = OrElem.inr (g₂ ⟨b₂, hb⟩) := by
          intro b₂ hb
          have hmem : (Sum.inr b₂ : B₁ ⊕ B₂) ∈ orEmbedRight (B₁ := B₁) (orRightProj Z₂.1) :=
            mem_orEmbedRight.mpr ⟨b₂, hb, rfl⟩
          have hcast : g' ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ =
              orCompose W₁ W₂ ext₁ e₂ (Or.inr ⟨he₂, hext₁⟩)
                ⟨Sum.inr b₂, Finset.mem_union_right _ hmem⟩ :=
            eqRec_partialHom_apply (orEmbed_proj_union Z₂.1) _ (Sum.inr b₂) _
          rw [hcast, orCompose_right W₁ W₂ ext₁ e₂ (Or.inr ⟨he₂, hext₁⟩) ⟨Sum.inr b₂, hmem⟩]
          exact orEmbedPartialRight_apply (L₁ := L₁) W₁ W₂ g₂ b₂ hb hmem
        have hg'_inl : ∀ b₁ (hb : b₁ ∈ orLeftProj Z₂.1),
            g' ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ =
              ext₁ ⟨Sum.inl b₁, mem_orEmbedLeft.mpr ⟨b₁, hb, rfl⟩⟩ := by
          intro b₁ hb
          have hmem : (Sum.inl b₁ : B₁ ⊕ B₂) ∈ orEmbedLeft (B₂ := B₂) (orLeftProj Z₂.1) :=
            mem_orEmbedLeft.mpr ⟨b₁, hb, rfl⟩
          have hcast : g' ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ =
              orCompose W₁ W₂ ext₁ e₂ (Or.inr ⟨he₂, hext₁⟩)
                ⟨Sum.inl b₁, Finset.mem_union_left _ hmem⟩ :=
            eqRec_partialHom_apply (orEmbed_proj_union Z₂.1) _ (Sum.inl b₁) _
          rw [hcast, orCompose_left W₁ W₂ ext₁ e₂ (Or.inr ⟨he₂, hext₁⟩) ⟨Sum.inl b₁, hmem⟩]
        refine ⟨g', ?_, ?_⟩
        · right
          have hR' : ∀ b₂ (hb : b₂ ∈ orRightProj Z₂.1),
              ∃ a₂, g' ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂ :=
            fun b₂ hb ↦ ⟨g₂ ⟨b₂, hb⟩, hg'_inr b₂ hb⟩
          refine ⟨hR', ?_, fun b₁ hb ↦ ?_⟩
          · have hEq : orExtractRight g' hR' = g₂ := by
              ext b
              exact OrElem.inr.inj (by
                change OrElem.inr (orExtractRight g' hR' b) = OrElem.inr (g₂ b)
                rw [orExtractRight_spec, hg'_inr b.1 b.2])
            rw [hEq]; exact hg₂_mem
          · rw [hg'_inl b₁ hb]; exact hext₁ _
        · ext ⟨x, hx⟩
          cases x with
          | inr b₂ =>
            have hb₂ : b₂ ∈ orRightProj Z₁.1 := mem_orRightProj.mpr hx
            have h1 := hg'_inr b₂ (orRightProj_mono hsub hb₂)
            have h2 := congrArg (fun p : PartialHom L₂ (B := B₂) (A := A₂) (orRightProj Z₁.1) ↦
              p ⟨b₂, hb₂⟩) hg₂_res
            dsimp only [PartialHom.restrict_apply] at h2 ⊢
            change g' ⟨Sum.inr b₂, hsub hx⟩ = g ⟨Sum.inr b₂, hx⟩
            rw [h1, h2, orExtractRight_spec]
          | inl b₁ =>
            have hb₁ : b₁ ∈ orLeftProj Z₁.1 := mem_orLeftProj.mpr hx
            have h1 := hg'_inl b₁ (orLeftProj_mono hsub hb₁)
            change g' ⟨Sum.inl b₁, hsub hx⟩ = g ⟨Sum.inl b₁, hx⟩
            rw [h1]
            have hmem : (Sum.inl b₁ : B₁ ⊕ B₂) ∈ orEmbedLeft (B₂ := B₂) (orLeftProj Z₁.1) :=
              mem_orEmbedLeft.mpr ⟨b₁, hb₁, rfl⟩
            rw [orExtendLeft_apply_mem W₁ W₂ _ gL hgL_img _ hmem]
            rfl
    · -- Down-closure
      intro Z₂ Z₁ hsub g hg
      rcases hg with ⟨hL, hkc, hW⟩ | ⟨hR, hkc, hW⟩
      · left
        have hL' : ∀ b₁ (hb : b₁ ∈ orLeftProj Z₁.1),
            ∃ a₁, g.restrict hsub ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁ :=
          fun b₁ hb ↦ hL b₁ (orLeftProj_mono hsub hb)
        refine ⟨hL', ?_, fun b₂ hb ↦ hW b₂ (orRightProj_mono hsub hb)⟩
        have hEq : orExtractLeft (g.restrict hsub) hL' =
            (orExtractLeft g hL).restrict (orLeftProj_mono hsub) := by
          ext b
          exact OrElem.inl.inj (by
            change OrElem.inl (orExtractLeft (g.restrict hsub) hL' b) =
              OrElem.inl ((orExtractLeft g hL) ⟨b.1, orLeftProj_mono hsub b.2⟩)
            rw [orExtractLeft_spec, orExtractLeft_spec]
            rfl)
        rw [hEq]
        exact (isKConsistent_iff.mp (isKConsistent_kConsistency L₁ B₁ A₁ k)).2
          ⟨orLeftProj Z₂.1, (card_orLeftProj_le Z₂.1).trans Z₂.2⟩
          ⟨orLeftProj Z₁.1, (card_orLeftProj_le Z₁.1).trans Z₁.2⟩
          (orLeftProj_mono hsub) (orExtractLeft g hL) hkc
      · right
        have hR' : ∀ b₂ (hb : b₂ ∈ orRightProj Z₁.1),
            ∃ a₂, g.restrict hsub ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂ :=
          fun b₂ hb ↦ hR b₂ (orRightProj_mono hsub hb)
        refine ⟨hR', ?_, fun b₁ hb ↦ hW b₁ (orLeftProj_mono hsub hb)⟩
        have hEq : orExtractRight (g.restrict hsub) hR' =
            (orExtractRight g hR).restrict (orRightProj_mono hsub) := by
          ext b
          exact OrElem.inr.inj (by
            change OrElem.inr (orExtractRight (g.restrict hsub) hR' b) =
              OrElem.inr ((orExtractRight g hR) ⟨b.1, orRightProj_mono hsub b.2⟩)
            rw [orExtractRight_spec, orExtractRight_spec]
            rfl)
        rw [hEq]
        exact (isKConsistent_iff.mp (isKConsistent_kConsistency L₂ B₂ A₂ k)).2
          ⟨orRightProj Z₂.1, (card_orRightProj_le Z₂.1).trans Z₂.2⟩
          ⟨orRightProj Z₁.1, (card_orRightProj_le Z₁.1).trans Z₁.2⟩
          (orRightProj_mono hsub) (orExtractRight g hR) hkc
  exact le_kConsistency_of_isKConsistent hH_cons X hcond

/-- Lifted width-`k` assignment `Ψ` on `OR[B₁, B₂]` from `Φ` on `B₁` and a right-side map `h` on
`B₂` (Lemma 3.7, `i = 1`). -/
noncomputable def orLiftSolLeft {L₁ L₂ : Language.{u, v}} [IsEmpty (L₁.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*} [L₁.Structure A₁] [L₂.Structure A₂]
    [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) (k : ℕ)
    (Φ : CSPVar L₁ B₁ A₁ k → ℚ) (h : B₂ → OrElem A₁ A₂) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) k → ℚ :=
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  let _ := Classical.dec
  fun v ↦
    if hcond :
        (∀ b₁ (hb : b₁ ∈ orLeftProj v.1.1),
          ∃ a₁, v.2 ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁) ∧
        (∀ b₂ (hb : b₂ ∈ orRightProj v.1.1),
          v.2 ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = h b₂) then
      Φ ⟨⟨orLeftProj v.1.1, (card_orLeftProj_le v.1.1).trans v.1.2⟩,
        orExtractLeft v.2 hcond.1⟩
    else 0

/-- Lifted width-`k` assignment `Ψ` on `OR[B₁, B₂]` from `Φ` on `B₂` and a left-side map `h` on
`B₁` (Lemma 3.7, `i = 2`). -/
noncomputable def orLiftSolRight {L₁ L₂ : Language.{u, v}} [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*} [L₁.Structure A₁] [L₂.Structure A₂]
    [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) (k : ℕ)
    (Φ : CSPVar L₂ B₂ A₂ k → ℚ) (h : B₁ → OrElem A₁ A₂) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
    let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
    CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) k → ℚ :=
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
  let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
  let _ := Classical.dec
  fun v ↦
    if hcond :
        (∀ b₂ (hb : b₂ ∈ orRightProj v.1.1),
          ∃ a₂, v.2 ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂) ∧
        (∀ b₁ (hb : b₁ ∈ orLeftProj v.1.1),
          v.2 ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = h b₁) then
      Φ ⟨⟨orRightProj v.1.1, (card_orRightProj_le v.1.1).trans v.1.2⟩,
        orExtractRight v.2 hcond.1⟩
    else 0

/-- Evaluation of `orLiftSolLeft` when the lifting condition holds. -/
theorem orLiftSolLeft_apply_pos {L₁ L₂ : Language.{u, v}} [IsEmpty (L₁.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*} [L₁.Structure A₁] [L₂.Structure A₂]
    [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) (k : ℕ)
    (Φ : CSPVar L₁ B₁ A₁ k → ℚ) (h : B₂ → OrElem A₁ A₂)
    (v : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) k)
    (hL : ∀ b₁ (hb : b₁ ∈ orLeftProj v.1.1),
      ∃ a₁, v.2 ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁)
    (hR : ∀ b₂ (hb : b₂ ∈ orRightProj v.1.1),
      v.2 ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = h b₂) :
    orLiftSolLeft W₁ W₂ k Φ h v =
      Φ ⟨⟨orLeftProj v.1.1, (card_orLeftProj_le v.1.1).trans v.1.2⟩,
        orExtractLeft v.2 hL⟩ := by
  let _ := orTemplateStruct (L₁ := L₁) (L₂ := L₂) W₁ W₂
  let _ := orInstanceStruct (L₁ := L₁) (L₂ := L₂) (B₁ := B₁) (B₂ := B₂)
  unfold orLiftSolLeft; exact dite_eq_left_of_eq_true (eq_true ⟨hL, hR⟩)

/-- Evaluation of `orLiftSolLeft` when the lifting condition fails. -/
theorem orLiftSolLeft_apply_neg {L₁ L₂ : Language.{u, v}} [IsEmpty (L₁.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*} [L₁.Structure A₁] [L₂.Structure A₂]
    [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) (k : ℕ)
    (Φ : CSPVar L₁ B₁ A₁ k → ℚ) (h : B₂ → OrElem A₁ A₂)
    (v : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) k)
    (hneg : ¬ ((∀ b₁ (hb : b₁ ∈ orLeftProj v.1.1),
        ∃ a₁, v.2 ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = .inl a₁) ∧
      (∀ b₂ (hb : b₂ ∈ orRightProj v.1.1),
        v.2 ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = h b₂))) :
    orLiftSolLeft W₁ W₂ k Φ h v = 0 := by
  let _ := orTemplateStruct (L₁ := L₁) (L₂ := L₂) W₁ W₂
  let _ := orInstanceStruct (L₁ := L₁) (L₂ := L₂) (B₁ := B₁) (B₂ := B₂)
  unfold orLiftSolLeft; exact dite_eq_right_of_eq_false (eq_false hneg)

/-- Evaluation of `orLiftSolRight` when the lifting condition holds. -/
theorem orLiftSolRight_apply_pos {L₁ L₂ : Language.{u, v}} [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*} [L₁.Structure A₁] [L₂.Structure A₂]
    [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) (k : ℕ)
    (Φ : CSPVar L₂ B₂ A₂ k → ℚ) (h : B₁ → OrElem A₁ A₂)
    (v : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) k)
    (hR : ∀ b₂ (hb : b₂ ∈ orRightProj v.1.1),
      ∃ a₂, v.2 ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂)
    (hL : ∀ b₁ (hb : b₁ ∈ orLeftProj v.1.1),
      v.2 ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = h b₁) :
    orLiftSolRight W₁ W₂ k Φ h v =
      Φ ⟨⟨orRightProj v.1.1, (card_orRightProj_le v.1.1).trans v.1.2⟩,
        orExtractRight v.2 hR⟩ := by
  let _ := orTemplateStruct (L₁ := L₁) (L₂ := L₂) W₁ W₂
  let _ := orInstanceStruct (L₁ := L₁) (L₂ := L₂) (B₁ := B₁) (B₂ := B₂)
  unfold orLiftSolRight; exact dite_eq_left_of_eq_true (eq_true ⟨hR, hL⟩)

/-- Evaluation of `orLiftSolRight` when the lifting condition fails. -/
theorem orLiftSolRight_apply_neg {L₁ L₂ : Language.{u, v}} [IsEmpty (L₂.Relations 0)]
    {A₁ A₂ B₁ B₂ : Type*} [L₁.Structure A₁] [L₂.Structure A₂]
    [L₁.Structure B₁] [L₂.Structure B₂]
    (W₁ : Set A₁) (W₂ : Set A₂) (k : ℕ)
    (Φ : CSPVar L₂ B₂ A₂ k → ℚ) (h : B₁ → OrElem A₁ A₂)
    (v : let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTemplateStruct W₁ W₂
         let _ : (orLang L₁ L₂).Structure (B₁ ⊕ B₂) := orInstanceStruct
         CSPVar (orLang L₁ L₂) (B₁ ⊕ B₂) (OrElem A₁ A₂) k)
    (hneg : ¬ ((∀ b₂ (hb : b₂ ∈ orRightProj v.1.1),
        ∃ a₂, v.2 ⟨Sum.inr b₂, mem_orRightProj.mp hb⟩ = .inr a₂) ∧
      (∀ b₁ (hb : b₁ ∈ orLeftProj v.1.1),
        v.2 ⟨Sum.inl b₁, mem_orLeftProj.mp hb⟩ = h b₁))) :
    orLiftSolRight W₁ W₂ k Φ h v = 0 := by
  let _ := orTemplateStruct (L₁ := L₁) (L₂ := L₂) W₁ W₂
  let _ := orInstanceStruct (L₁ := L₁) (L₂ := L₂) (B₁ := B₁) (B₂ := B₂)
  unfold orLiftSolRight; exact dite_eq_right_of_eq_false (eq_false hneg)

end Papers.arxiv_2407_09097
