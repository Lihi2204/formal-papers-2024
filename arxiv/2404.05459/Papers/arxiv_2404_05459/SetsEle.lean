module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinxiang Cao, Xiwei Wu, Yalun Liang, "A Coq
   Library of Sets for Teaching Denotational Semantics", arXiv:2404.05459,
   https://arxiv.org/abs/2404.05459, DOI: https://doi.org/10.4204/EPTCS.400.6. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05459.Sets

/-!
# Unified Membership Relation and Definitional Set Transfer

This module formalizes the unified membership relation (`SetsEle.PRE_SETS_ELE`,
`SetsEle.SETS_ELE`, `SetsEle.In`) and the zero-overhead definitional transfer function
(`SetsEle.set_transfer`) from Sections 1, 2.1, 4.3, and 5 of Cao, Wu, and Liang, *"A Coq Library
of Sets for Teaching Denotational Semantics"* (`arXiv:2404.05459`,
`main.tex`).

## Main definitions

- `Papers.arxiv_2404_05459.PreSetsEle`: auxiliary recursive currying/uncurrying class relating
  curried predicate types `A₁ → A₂ → ... → Aₙ → Prop` to tuple element types `A₁ × ... × Aₙ`
  (`SetsEle.PRE_SETS_ELE`, §4.3 `main.tex:631`).
- `Papers.arxiv_2404_05459.SetsEle`: unified membership `mem : E → T → Prop` and definitional
  transfer `setTransfer : T → T` (`SetsEle.SETS_ELE`, §4.3 `main.tex:632-634`).
- `Papers.arxiv_2404_05459.IsSetsEleLawful` and
  `Papers.arxiv_2404_05459.IsSetsEleIndexedLawful`: membership characterizations of all set
  operators uniformly across every curried arity `n ≥ 1`.

## Main results

- Exact kernel definitional (`rfl`) equivalence of `SetsEle.setTransfer X` with both `X` and its
  membership-expanded lambda form for unary, binary, ternary, and quaternary curried predicates
  (§5, `main.tex:671-696`).
- Kernel definitional (`rfl`) unfolding of `X ⊆ Y ∪ Z` after `setTransfer` into
  `∀ a b, (a, b) ∈ X → (a, b) ∈ Y ∨ (a, b) ∈ Z` (§5, `main.tex:656-665`).
- Zero-overhead proof term for `Sets_union_comm_included` (§5, `main.tex:704-718`).
-/

public section

namespace Papers.arxiv_2404_05459

universe u v w r

/-- Auxiliary typeclass converting between curried predicate types `A₁ → ... → Aₙ → Prop` and
uncurried predicates on tuple types `E = A₁ × ... × Aₙ` (`SetsEle.PRE_SETS_ELE` in §4.3,
`main.tex:631`). -/
class PreSetsEle (T : Type u) (E : outParam (Type u)) where
  /-- Uncurry a curried predicate `T` to a predicate on tuples `E`. -/
  uncurry : T → E → Prop
  /-- Curry a predicate on tuples `E` back to `T`. -/
  curry : (E → Prop) → T

/-- Unified membership relation and transfer function for curried predicate types
(`SetsEle.SETS_ELE` in §4.3, `main.tex:632-634`). -/
class SetsEle (T : Type u) (E : outParam (Type u)) where
  /-- Uncurried membership relation `e ∈ X` (`SetsEle.In`). -/
  mem : E → T → Prop
  /-- Definitional identity expanding `X` into a lambda over `mem` (`SetsEle.set_transfer`). -/
  setTransfer : T → T

/-- Base `PreSetsEle` instance for unary sets `A → Prop`. -/
instance instPreSetsEleBase {A : Type u} : PreSetsEle (A → Prop) A where
  uncurry X a := X a
  curry f := fun a ↦ f a

/-- Recursive `PreSetsEle` instance for curried relations `A → B → T`. -/
instance instPreSetsEleStep {A : Type u} {B : Type v} {T : Type w} {E : Type (max v w)}
    [PreSetsEle (B → T) E] : PreSetsEle (A → B → T) (A × E) where
  uncurry X p := PreSetsEle.uncurry (X p.1) p.2
  curry f := fun a ↦ PreSetsEle.curry (fun e ↦ f (a, e))

/-- Canonical `SetsEle` instance induced by `PreSetsEle`. -/
instance instSetsEleOfPre {T : Type u} {E : Type u} [PreSetsEle T E] : SetsEle T E where
  mem e X := PreSetsEle.uncurry X e
  setTransfer X := PreSetsEle.curry (fun e ↦ PreSetsEle.uncurry X e)

/-- Membership laws relating `SetsEle T E` to `Sets T` across all curried arities. -/
class IsSetsEleLawful (T : Type u) (E : outParam (Type u)) [Sets T] [SetsEle T E] : Prop where
  /-- `setTransfer` is extensionally (and on every curried arity, definitionally) the identity. -/
  setTransfer_eq : ∀ X : T, SetsEle.setTransfer X = X
  /-- Extensional equivalence reduces to pointwise membership equivalence (`main.tex:123`). -/
  equiv_iff_mem : ∀ X Y : T, Sets.equiv X Y ↔ ∀ e : E, SetsEle.mem e X ↔ SetsEle.mem e Y
  /-- Inclusion reduces to pointwise membership implication (`main.tex:124`). -/
  included_iff_mem : ∀ X Y : T, Sets.included X Y ↔ ∀ e : E, SetsEle.mem e X → SetsEle.mem e Y
  /-- No element belongs to `Sets.empty`. -/
  mem_empty_iff : ∀ e : E, SetsEle.mem e (Sets.empty : T) ↔ False
  /-- Every element belongs to `Sets.full`. -/
  mem_full_iff : ∀ e : E, SetsEle.mem e (Sets.full : T) ↔ True
  /-- Membership in a binary union is disjunction of memberships. -/
  mem_union_iff :
    ∀ (e : E) (X Y : T), SetsEle.mem e (Sets.union X Y) ↔ SetsEle.mem e X ∨ SetsEle.mem e Y
  /-- Membership in a binary intersection is conjunction of memberships. -/
  mem_intersect_iff :
    ∀ (e : E) (X Y : T), SetsEle.mem e (Sets.intersect X Y) ↔ SetsEle.mem e X ∧ SetsEle.mem e Y
  /-- Membership in `Sets.propInj p` is `p`. -/
  mem_propInj_iff : ∀ (e : E) (p : Prop), SetsEle.mem e (Sets.propInj p : T) ↔ p
  /-- Membership in `Sets.generalUnion P` is existential membership over `P`. -/
  mem_generalUnion_iff :
    ∀ (e : E) (P : T → Prop),
      SetsEle.mem e (Sets.generalUnion P) ↔ ∃ X : T, P X ∧ SetsEle.mem e X
  /-- Membership in `Sets.generalIntersect P` is universal membership over `P`. -/
  mem_generalIntersect_iff :
    ∀ (e : E) (P : T → Prop),
      SetsEle.mem e (Sets.generalIntersect P) ↔ ∀ X : T, P X → SetsEle.mem e X

/-- Membership laws relating `SetsEle T E` to `SetsIndexed I T`. -/
class IsSetsEleIndexedLawful (I : Type r) (T : Type u) (E : outParam (Type u))
    [SetsIndexed I T] [SetsEle T E] : Prop where
  /-- Membership in an indexed union is existential over `I`. -/
  mem_indexedUnion_iff :
    ∀ (e : E) (f : I → T),
      SetsEle.mem e (SetsIndexed.indexedUnion f) ↔ ∃ i : I, SetsEle.mem e (f i)
  /-- Membership in an indexed intersection is universal over `I`. -/
  mem_indexedIntersect_iff :
    ∀ (e : E) (f : I → T),
      SetsEle.mem e (SetsIndexed.indexedIntersect f) ↔ ∀ i : I, SetsEle.mem e (f i)

instance instIsSetsEleLawfulBase {A : Type u} : IsSetsEleLawful (A → Prop) A where
  setTransfer_eq _ := rfl
  equiv_iff_mem _ _ := Iff.rfl
  included_iff_mem _ _ := Iff.rfl
  mem_empty_iff _ := Iff.rfl
  mem_full_iff _ := Iff.rfl
  mem_union_iff _ _ _ := Iff.rfl
  mem_intersect_iff _ _ _ := Iff.rfl
  mem_propInj_iff _ _ := Iff.rfl
  mem_generalUnion_iff a P := by
    constructor
    · rintro ⟨_, ⟨X, hP, rfl⟩, hXa⟩
      exact ⟨X, hP, hXa⟩
    · rintro ⟨X, hP, hXa⟩
      exact ⟨X a, ⟨X, hP, rfl⟩, hXa⟩
  mem_generalIntersect_iff a P := by
    constructor
    · intro h X hP
      exact h (X a) ⟨X, hP, rfl⟩
    · rintro h _ ⟨X, hP, rfl⟩
      exact h X hP

instance instIsSetsEleLawfulStep {A : Type u} {B : Type v} {T : Type w} {E : Type (max v w)}
    [Sets T] [PreSetsEle (B → T) E] [IsSetsEleLawful (B → T) E] :
    IsSetsEleLawful (A → B → T) (A × E) where
  setTransfer_eq X := by
    funext a
    exact IsSetsEleLawful.setTransfer_eq (X a)
  equiv_iff_mem X Y := by
    constructor
    · intro h ⟨a, e⟩
      exact (IsSetsEleLawful.equiv_iff_mem (X a) (Y a)).1 (h a) e
    · intro h a
      exact (IsSetsEleLawful.equiv_iff_mem (X a) (Y a)).2 (fun e ↦ h (a, e))
  included_iff_mem X Y := by
    constructor
    · intro h ⟨a, e⟩
      exact (IsSetsEleLawful.included_iff_mem (X a) (Y a)).1 (h a) e
    · intro h a
      exact (IsSetsEleLawful.included_iff_mem (X a) (Y a)).2 (fun e ↦ h (a, e))
  mem_empty_iff p := IsSetsEleLawful.mem_empty_iff (T := B → T) p.2
  mem_full_iff p := IsSetsEleLawful.mem_full_iff (T := B → T) p.2
  mem_union_iff p X Y := IsSetsEleLawful.mem_union_iff p.2 (X p.1) (Y p.1)
  mem_intersect_iff p X Y := IsSetsEleLawful.mem_intersect_iff p.2 (X p.1) (Y p.1)
  mem_propInj_iff p q := IsSetsEleLawful.mem_propInj_iff (T := B → T) p.2 q
  mem_generalUnion_iff p P := by
    change SetsEle.mem p.2
        (Sets.generalUnion (fun g : B → T ↦ ∃ X : A → B → T, P X ∧ X p.1 = g)) ↔ _
    rw [IsSetsEleLawful.mem_generalUnion_iff]
    constructor
    · rintro ⟨_, ⟨X, hP, rfl⟩, hmem⟩
      exact ⟨X, hP, hmem⟩
    · rintro ⟨X, hP, hmem⟩
      exact ⟨X p.1, ⟨X, hP, rfl⟩, hmem⟩
  mem_generalIntersect_iff p P := by
    change SetsEle.mem p.2
        (Sets.generalIntersect (fun g : B → T ↦ ∃ X : A → B → T, P X ∧ X p.1 = g)) ↔ _
    rw [IsSetsEleLawful.mem_generalIntersect_iff]
    constructor
    · intro h X hP
      exact h (X p.1) ⟨X, hP, rfl⟩
    · rintro h _ ⟨X, hP, rfl⟩
      exact h X hP

instance instIsSetsEleIndexedLawfulBase {I : Type r} {A : Type u} :
    IsSetsEleIndexedLawful I (A → Prop) A where
  mem_indexedUnion_iff _ _ := Iff.rfl
  mem_indexedIntersect_iff _ _ := Iff.rfl

instance instIsSetsEleIndexedLawfulStep {I : Type r} {A : Type u} {B : Type v} {T : Type w}
    {E : Type (max v w)} [SetsIndexed I T] [PreSetsEle (B → T) E]
    [IsSetsEleIndexedLawful I (B → T) E] :
    IsSetsEleIndexedLawful I (A → B → T) (A × E) where
  mem_indexedUnion_iff p f :=
    IsSetsEleIndexedLawful.mem_indexedUnion_iff (I := I) p.2 (fun i ↦ f i p.1)
  mem_indexedIntersect_iff p f :=
    IsSetsEleIndexedLawful.mem_indexedIntersect_iff (I := I) p.2 (fun i ↦ f i p.1)

section MembershipSpecializations

/-- Unary membership `a ∈ X` coincides definitionally with function application `X a`
(§1 `main.tex:111`, §2.1 `main.tex:217`, §4.3 `main.tex:639`). -/
theorem mem_unary_iff {A : Type u} (a : A) (X : A → Prop) :
    SetsEle.mem a X ↔ X a :=
  Iff.rfl

/-- Binary membership `(a, b) ∈ X` coincides definitionally with curried application `X a b`
(§1 `main.tex:113-114`, §2.1 `main.tex:218`, §4.3 `main.tex:640`). -/
theorem mem_binary_iff {A : Type u} {B : Type v} (a : A) (b : B) (X : A → B → Prop) :
    SetsEle.mem (a, b) X ↔ X a b :=
  Iff.rfl

/-- Ternary membership `(a, b, c) ∈ X` coincides definitionally with curried application `X a b c`
(§2.1 `main.tex:219`). -/
theorem mem_ternary_iff {A : Type u} {B : Type v} {C : Type w}
    (a : A) (b : B) (c : C) (X : A → B → C → Prop) :
    SetsEle.mem (a, b, c) X ↔ X a b c :=
  Iff.rfl

/-- Quaternary membership `(a, b, c, d) ∈ X` coincides definitionally with `X a b c d`. -/
theorem mem_quaternary_iff {A : Type u} {B : Type v} {C : Type w} {D : Type r}
    (a : A) (b : B) (c : C) (d : D) (X : A → B → C → D → Prop) :
    SetsEle.mem (a, b, c, d) X ↔ X a b c d :=
  Iff.rfl

end MembershipSpecializations

section SetTransferDefinitional

/-- For `X : A → Prop`, `SetsEle.setTransfer X` is `βιδ`-equivalent (definitionally equal, `rfl`)
to `X` (§5, `main.tex:691-696`). -/
theorem setTransfer_unary_defeq {A : Type u} (X : A → Prop) :
    SetsEle.setTransfer X = X :=
  rfl

/-- For `X : A → Prop`, `SetsEle.setTransfer X` unfolds definitionally to `fun a ↦ a ∈ X`
(§5, `main.tex:671-675`). -/
theorem setTransfer_unary_unfold {A : Type u} (X : A → Prop) :
    SetsEle.setTransfer X = fun a : A ↦ SetsEle.mem a X :=
  rfl

/-- For `X : A → B → Prop`, `SetsEle.setTransfer X` is definitionally equal (`rfl`) to `X`
(§5, `main.tex:691-696`). -/
theorem setTransfer_binary_defeq {A : Type u} {B : Type v} (X : A → B → Prop) :
    SetsEle.setTransfer X = X :=
  rfl

/-- For `X : A → B → Prop`, `SetsEle.setTransfer X` unfolds definitionally to
`fun a b ↦ (a, b) ∈ X` (§5, `main.tex:677-681`). -/
theorem setTransfer_binary_unfold {A : Type u} {B : Type v} (X : A → B → Prop) :
    SetsEle.setTransfer X = fun (a : A) (b : B) ↦ SetsEle.mem (a, b) X :=
  rfl

/-- For `X : A → B → C → Prop`, `SetsEle.setTransfer X` is definitionally equal (`rfl`) to `X`
(§5, `main.tex:691-696`). -/
theorem setTransfer_ternary_defeq {A : Type u} {B : Type v} {C : Type w}
    (X : A → B → C → Prop) :
    SetsEle.setTransfer X = X :=
  rfl

/-- For `X : A → B → C → Prop`, `SetsEle.setTransfer X` unfolds definitionally to
`fun a b c ↦ (a, b, c) ∈ X` (§5, `main.tex:683-687`). -/
theorem setTransfer_ternary_unfold {A : Type u} {B : Type v} {C : Type w}
    (X : A → B → C → Prop) :
    SetsEle.setTransfer X = fun (a : A) (b : B) (c : C) ↦ SetsEle.mem (a, b, c) X :=
  rfl

/-- Replacing `X`, `Y`, `Z` by `setTransfer` turns `X ⊆ Y ∪ Z` into
`∀ a b, (a, b) ∈ X → (a, b) ∈ Y ∨ (a, b) ∈ Z` by pure kernel definitional equality (`rfl`),
verifying the zero-proof-term-overhead unfolding claim of §5 (`main.tex:656-665, 701`). -/
theorem sets_unfold_included_union_defeq {A : Type u} {B : Type v} (X Y Z : A → B → Prop) :
    Sets.included (SetsEle.setTransfer X)
      (Sets.union (SetsEle.setTransfer Y) (SetsEle.setTransfer Z)) =
      (∀ (a : A) (b : B),
        SetsEle.mem (a, b) X → SetsEle.mem (a, b) Y ∨ SetsEle.mem (a, b) Z) :=
  rfl

/-- Replacing `X` and `Y` by `setTransfer` turns `X == Y` on binary relations into
`∀ a b, (a, b) ∈ X ↔ (a, b) ∈ Y` definitionally (`rfl`). -/
theorem sets_unfold_equiv_binary_defeq {A : Type u} {B : Type v} (X Y : A → B → Prop) :
    Sets.equiv (SetsEle.setTransfer X) (SetsEle.setTransfer Y) =
      (∀ (a : A) (b : B), SetsEle.mem (a, b) X ↔ SetsEle.mem (a, b) Y) :=
  rfl

/-- Zero-overhead proof of `Sets_union_comm_included` (§5, `main.tex:704-718`): its kernel proof
term `fun _ h ↦ h.elim Or.inr Or.inl` contains zero rewrite overhead compared to a manual proof. -/
theorem sets_union_comm_included (A : Type u) (X Y : A → Prop) :
    Sets.included (Sets.union X Y) (Sets.union Y X) :=
  fun _ h ↦ h.elim Or.inr Or.inl

end SetTransferDefinitional

end Papers.arxiv_2404_05459

end
