module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cass Alexandru, Vikraman Choudhury,
   Jurriaan Rot, Niels van der Weide, "Intrinsically Correct Sorting in Cubical Agda",
   arXiv:2412.08362, https://arxiv.org/abs/2412.08362, DOI:
   https://doi.org/10.1145/3703595.3705873. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Multiset.AddSub

/-!
# Finite Multisets, Indexed Family Combinators, and the `All` Predicate Transformer

This module formalizes Sections 3, 4.2, 4.3 (length well-foundedness), 4.4 (pointwise family
combinators), and 5.2 (sub-multiset length bounds) of *Intrinsically Correct Sorting in Cubical
Agda* (`arXiv:2412.08362`).

## Main definitions

- `freeCommMonoidLift`: unique commutative-monoid extension `f# : Multiset A → M` of `f : A → M`
  (Section 3.2).
- `multisetLength`: finite-multiset length as `freeCommMonoidLift (fun _ ↦ 1)`, agreeing with
  `Multiset.card` (Section 3.2).
- `lengthLt`: inverse-image order `xs.card < ys.card` on `Multiset A` (Section 4.3).
- `ProdFam`, `SumFam`, `famPair`, `famCopair`: pointwise products, coproducts, tupling, and
  cotupling on indexed type families (Section 4.4).
- `All`: predicate transformer lifting `P : A → Prop` to `Multiset A → Prop` together with
  `nilAll`, `consAll`, `unconsAll`, `appendAll`, `mapAll`, `leToAll`, and `leConsAll`
  (Section 4.2).

## Main results

- `freeCommMonoidLift_unique`: universal property of `Multiset A` as the free commutative monoid.
- `all_unique`: universal property of `All P` into `(Prop, ∧, True)`.
- `wf_lengthLt`, `lengthLt_cons`, `lengthLt_subL`, `lengthLt_subR`: well-foundedness of `lengthLt`
  and decrease lemmas used by list, search-tree, and heap coalgebra unfolds.
-/

public section

namespace Papers.arxiv_2412_08362

section FreeCommMonoid

universe u v

variable {A : Type u} {M : Type v}

/-- The unique extension `f# : Multiset A → M` of `f : A → M` to a commutative monoid `(M, *, 1)`,
witnessing that `Multiset A` is the free commutative monoid on `A` (Section 3.2). -/
def freeCommMonoidLift [CommMonoid M] (f : A → M) (s : Multiset A) : M :=
  (s.map f).prod

/-- The unique additive extension `f# : Multiset A → M` of `f : A → M` into an additive commutative
monoid `(M, +, 0)` (Section 3.2). -/
def freeAddCommMonoidLift [AddCommMonoid M] (f : A → M) (s : Multiset A) : M :=
  (s.map f).sum

/-- `f# [] = 1` (Section 3.2, `f#-nil`). -/
@[simp]
theorem freeCommMonoidLift_zero [CommMonoid M] (f : A → M) :
    freeCommMonoidLift f 0 = 1 := by
  simp [freeCommMonoidLift]

/-- `f# (x :: xs) = f x * f# xs` (Section 3.2). -/
@[simp]
theorem freeCommMonoidLift_cons [CommMonoid M] (f : A → M) (x : A) (xs : Multiset A) :
    freeCommMonoidLift f (x ::ₘ xs) = f x * freeCommMonoidLift f xs := by
  simp [freeCommMonoidLift]

/-- `f# (xs + ys) = f# xs * f# ys` (Section 3.2). -/
@[simp]
theorem freeCommMonoidLift_add [CommMonoid M] (f : A → M) (xs ys : Multiset A) :
    freeCommMonoidLift f (xs + ys) = freeCommMonoidLift f xs * freeCommMonoidLift f ys := by
  simp [freeCommMonoidLift]

/-- Uniqueness part of the free commutative monoid universal property for `Multiset A`:
any map `h : Multiset A → M` sending `0` to `1` and `x ::ₘ xs` to `f x * h xs` equals
`freeCommMonoidLift f` (Section 3.2). -/
theorem freeCommMonoidLift_unique [CommMonoid M] (f : A → M) (h : Multiset A → M)
    (h0 : h 0 = 1) (hcons : ∀ x xs, h (x ::ₘ xs) = f x * h xs) :
    ∀ s, h s = freeCommMonoidLift f s := by
  intro s
  induction s using Multiset.induction with
  | empty => simp [h0]
  | cons x xs ih => simp [hcons, ih]

/-- Additive `f# [] = 0` (Section 3.2). -/
@[simp]
theorem freeAddCommMonoidLift_zero [AddCommMonoid M] (f : A → M) :
    freeAddCommMonoidLift f 0 = 0 := by
  simp [freeAddCommMonoidLift]

/-- Additive `f# (x :: xs) = f x + f# xs` (Section 3.2). -/
@[simp]
theorem freeAddCommMonoidLift_cons [AddCommMonoid M] (f : A → M) (x : A) (xs : Multiset A) :
    freeAddCommMonoidLift f (x ::ₘ xs) = f x + freeAddCommMonoidLift f xs := by
  simp [freeAddCommMonoidLift]

/-- Additive `f# (xs + ys) = f# xs + f# ys` (Section 3.2). -/
@[simp]
theorem freeAddCommMonoidLift_add [AddCommMonoid M] (f : A → M) (xs ys : Multiset A) :
    freeAddCommMonoidLift f (xs + ys) =
      freeAddCommMonoidLift f xs + freeAddCommMonoidLift f ys := by
  simp [freeAddCommMonoidLift]

/-- Uniqueness of the additive extension `freeAddCommMonoidLift f` (Section 3.2). -/
theorem freeAddCommMonoidLift_unique [AddCommMonoid M] (f : A → M) (h : Multiset A → M)
    (h0 : h 0 = 0) (hcons : ∀ x xs, h (x ::ₘ xs) = f x + h xs) :
    ∀ s, h s = freeAddCommMonoidLift f s := by
  intro s
  induction s using Multiset.induction with
  | empty => simp [h0]
  | cons x xs ih => simp [hcons, ih]

/-- Finite-multiset length obtained by applying the free commutative monoid eliminator to the
constant map `fun _ ↦ 1 : A → ℕ` (Section 3.2). -/
def multisetLength (s : Multiset A) : ℕ :=
  freeAddCommMonoidLift (fun _ : A ↦ (1 : ℕ)) s

/-- `multisetLength` coincides with `Multiset.card`. -/
@[simp]
theorem multisetLength_eq_card (s : Multiset A) : multisetLength s = Multiset.card s := by
  induction s using Multiset.induction with
  | empty => simp [multisetLength]
  | cons x xs ih =>
    simp only [multisetLength, freeAddCommMonoidLift_cons, Multiset.card_cons] at ih ⊢
    omega

/-- `length [] = 0` (Section 3.2, `length-[]`). -/
theorem multisetLength_zero : multisetLength (0 : Multiset A) = 0 := by
  simp

/-- `length (x :: xs) = length xs + 1` (Section 3.2). -/
theorem multisetLength_cons (x : A) (xs : Multiset A) :
    multisetLength (x ::ₘ xs) = multisetLength xs + 1 := by
  simp

/-- `length (xs + ys) = length xs + length ys` (Section 3.2). -/
theorem multisetLength_add (xs ys : Multiset A) :
    multisetLength (xs + ys) = multisetLength xs + multisetLength ys := by
  simp [Multiset.card_add]

/-- Example of deep transposition inside a finite multiset via `Multiset.cons_swap`
(Section 3.2: `1 :: 2 :: 3 :: [] = 1 :: 3 :: 2 :: []`). -/
theorem multiset_swap_deep_example :
    (1 : ℕ) ::ₘ 2 ::ₘ 3 ::ₘ (0 : Multiset ℕ) = 1 ::ₘ 3 ::ₘ 2 ::ₘ 0 :=
  congrArg (1 ::ₘ ·) (Multiset.cons_swap 2 3 0)

end FreeCommMonoid

section LengthOrder

universe u

variable {A : Type u}

/-- The length comparison relation `<l` on `Multiset A`, defined as the inverse image of `<` on `ℕ`
under `multisetLength` (Section 4.3). -/
def lengthLt (xs ys : Multiset A) : Prop :=
  multisetLength xs < multisetLength ys

/-- Characterization of `lengthLt` in terms of `Multiset.card`. -/
theorem lengthLt_iff {xs ys : Multiset A} :
    lengthLt xs ys ↔ Multiset.card xs < Multiset.card ys := by
  simp [lengthLt]

/-- `lengthLt` is well-founded as the inverse image of `<` on `ℕ` under `multisetLength`
(Section 4.3). -/
theorem wf_lengthLt : WellFounded (@lengthLt A) :=
  InvImage.wf multisetLength Nat.lt_wfRel.wf

/-- `<l-::`: prepending an element strictly increases finite-multiset length (Section 4.3). -/
theorem lengthLt_cons (x : A) (xs : Multiset A) : lengthLt xs (x ::ₘ xs) := by
  rw [lengthLt_iff, Multiset.card_cons]
  exact Nat.lt_succ_self _

/-- `sub_l`: the left subtree multiset `g₁` is strictly shorter than `x ::ₘ (g₁ + g₂)`
(Section 5.2). -/
theorem lengthLt_subL (x : A) (g₁ g₂ : Multiset A) : lengthLt g₁ (x ::ₘ (g₁ + g₂)) := by
  rw [lengthLt_iff, Multiset.card_cons, Multiset.card_add]
  omega

/-- `sub_r`: the right subtree multiset `g₂` is strictly shorter than `x ::ₘ (g₁ + g₂)`
(Section 5.2). -/
theorem lengthLt_subR (x : A) (g₁ g₂ : Multiset A) : lengthLt g₂ (x ::ₘ (g₁ + g₂)) := by
  rw [lengthLt_iff, Multiset.card_cons, Multiset.card_add]
  omega

end LengthOrder

section IndexedFamilies

universe u v₁ v₂ v₃

variable {X : Type u}

/-- Pointwise product of two indexed type families (Section 4.4, `_×_`). -/
abbrev ProdFam (l : X → Type v₁) (r : X → Type v₂) (i : X) : Type (max v₁ v₂) :=
  l i × r i

/-- Pointwise coproduct of two indexed type families (Section 4.4, `_+_`). -/
abbrev SumFam (l : X → Type v₁) (r : X → Type v₂) (i : X) : Type (max v₁ v₂) :=
  l i ⊕ r i

/-- Pointwise tupling `⟨f, g⟩` of two index-preserving maps (Sections 2.3 and 4.4). -/
def famPair {r : X → Type v₁} {s : X → Type v₂} {t : X → Type v₃}
    (f : ∀ i, r i → s i) (g : ∀ i, r i → t i) (i : X) (x : r i) : ProdFam s t i :=
  (f i x, g i x)

/-- Pointwise cotupling `[f, g]` of two index-preserving maps (Sections 2.3 and 4.4). -/
def famCopair {r : X → Type v₁} {s : X → Type v₂} {t : X → Type v₃}
    (f : ∀ i, r i → t i) (g : ∀ i, s i → t i) (i : X) : SumFam r s i → t i
  | .inl x => f i x
  | .inr y => g i y

/-- Pointwise pair expansion of `famPair`. -/
theorem famPair_eq {r : X → Type v₁} {s : X → Type v₂} {t : X → Type v₃}
    (f : ∀ i, r i → s i) (g : ∀ i, r i → t i) (i : X) (x : r i) :
    famPair f g i x = (f i x, g i x) := by
  simp [famPair]

/-- First projection of `famPair`. -/
@[simp]
theorem famPair_fst {r : X → Type v₁} {s : X → Type v₂} {t : X → Type v₃}
    (f : ∀ i, r i → s i) (g : ∀ i, r i → t i) (i : X) (x : r i) :
    (famPair f g i x).1 = f i x := by
  simp [famPair]

/-- Second projection of `famPair`. -/
@[simp]
theorem famPair_snd {r : X → Type v₁} {s : X → Type v₂} {t : X → Type v₃}
    (f : ∀ i, r i → s i) (g : ∀ i, r i → t i) (i : X) (x : r i) :
    (famPair f g i x).2 = g i x := by
  simp [famPair]

/-- Evaluating `famCopair` on `Sum.inl`. -/
@[simp]
theorem famCopair_inl {r : X → Type v₁} {s : X → Type v₂} {t : X → Type v₃}
    (f : ∀ i, r i → t i) (g : ∀ i, s i → t i) (i : X) (x : r i) :
    famCopair f g i (.inl x) = f i x := by
  simp [famCopair]

/-- Evaluating `famCopair` on `Sum.inr`. -/
@[simp]
theorem famCopair_inr {r : X → Type v₁} {s : X → Type v₂} {t : X → Type v₃}
    (f : ∀ i, r i → t i) (g : ∀ i, s i → t i) (i : X) (y : s i) :
    famCopair f g i (.inr y) = g i y := by
  simp [famCopair]

end IndexedFamilies

section AllPredicate

universe u

variable {A : Type u}

/-- The `All` predicate transformer on finite multisets (Section 4.2), expressing that a predicate
`P : A → Prop` holds for every element of `g : Multiset A`. In Lean 4, `Prop` is proof-irrelevant
(corresponding to `hProp` in cubical Agda), and `All P` is the unique homomorphism from
`(Multiset A, +, 0)` to `(Prop, ∧, True)` extending `P`. -/
def All (P : A → Prop) (g : Multiset A) : Prop :=
  ∀ x ∈ g, P x

/-- Characterization of `All P g` via multiset membership. -/
theorem all_iff {P : A → Prop} {g : Multiset A} : All P g ↔ ∀ x ∈ g, P x :=
  Iff.rfl

/-- `[]-A`: every predicate holds vacuously on the empty multiset (Section 4.2). -/
theorem nilAll {P : A → Prop} : All P 0 := by
  intro x hx
  exact (Multiset.notMem_zero x hx).elim

/-- `_::-A_`: extending `All P` across cons (Section 4.2). -/
theorem consAll {P : A → Prop} {x : A} {xs : Multiset A} (hx : P x) (hxs : All P xs) :
    All P (x ::ₘ xs) := by
  intro y hy
  rcases Multiset.mem_cons.mp hy with rfl | hy'
  · exact hx
  · exact hxs y hy'

/-- `uncons-A`: decomposing `All P (x ::ₘ xs)` into `P x ∧ All P xs` (Section 4.2). -/
theorem unconsAll {P : A → Prop} {x : A} {xs : Multiset A} (h : All P (x ::ₘ xs)) :
    P x ∧ All P xs :=
  ⟨h x (Multiset.mem_cons_self x xs), fun y hy ↦ h y (Multiset.mem_cons_of_mem hy)⟩

/-- `_++-A_`: combining `All P` across multiset union (Section 4.2). -/
theorem appendAll {P : A → Prop} {xs ys : Multiset A} (hxs : All P xs) (hys : All P ys) :
    All P (xs + ys) := by
  intro z hz
  rcases Multiset.mem_add.mp hz with h | h
  · exact hxs z h
  · exact hys z h

/-- Splitting `All P (xs + ys)` into `All P xs ∧ All P ys`. -/
theorem unappendAll {P : A → Prop} {xs ys : Multiset A} (h : All P (xs + ys)) :
    All P xs ∧ All P ys :=
  ⟨fun z hz ↦ h z (Multiset.mem_add.mpr (.inl hz)),
    fun z hz ↦ h z (Multiset.mem_add.mpr (.inr hz))⟩

/-- `mapAll`: functorial action of `All` on predicate implications (Section 4.2). -/
theorem mapAll {P Q : A → Prop} (hPQ : ∀ {x}, P x → Q x) {xs : Multiset A} (h : All P xs) :
    All Q xs :=
  fun x hx ↦ hPQ (h x hx)

/-- `All P 0` is equivalent to `True`. -/
@[simp]
theorem all_zero_iff {P : A → Prop} : All P 0 ↔ True :=
  ⟨fun _ ↦ trivial, fun _ ↦ nilAll⟩

/-- `All P (x ::ₘ xs)` holds iff `P x` and `All P xs`. -/
theorem all_cons_iff {P : A → Prop} {x : A} {xs : Multiset A} :
    All P (x ::ₘ xs) ↔ P x ∧ All P xs :=
  ⟨unconsAll, fun ⟨hx, hxs⟩ ↦ consAll hx hxs⟩

/-- `All P (xs + ys)` holds iff `All P xs` and `All P ys`. -/
theorem all_add_iff {P : A → Prop} {xs ys : Multiset A} :
    All P (xs + ys) ↔ All P xs ∧ All P ys :=
  ⟨unappendAll, fun ⟨hxs, hys⟩ ↦ appendAll hxs hys⟩

/-- Universal property of `All P` as the unique extension of `P : A → Prop` to a monoid
homomorphism from `(Multiset A, +, 0)` to `(Prop, ∧, True)` (Section 4.2). -/
theorem all_unique (P : A → Prop) (H : Multiset A → Prop)
    (h0 : H 0 ↔ True) (hcons : ∀ x xs, H (x ::ₘ xs) ↔ P x ∧ H xs) :
    ∀ s, H s ↔ All P s := by
  intro s
  induction s using Multiset.induction with
  | empty => simp [h0]
  | cons x xs ih =>
    rw [hcons, all_cons_iff, ih]

/-- `≤-to-#`: if `a ≤ b` and `b` is below every element of `xs`, then `a` is below every element
of `xs` (Section 4.2). -/
theorem leToAll [Preorder A] {a b : A} {xs : Multiset A}
    (hab : a ≤ b) (hb : All (b ≤ ·) xs) : All (a ≤ ·) xs :=
  mapAll (le_trans hab) hb

/-- `_≤::#_`: if `a ≤ b` and `b` is below every element of `xs`, then `a` is below every element
of `b ::ₘ xs` (Section 4.2). -/
theorem leConsAll [Preorder A] {a b : A} {xs : Multiset A}
    (hab : a ≤ b) (hb : All (b ≤ ·) xs) : All (a ≤ ·) (b ::ₘ xs) :=
  consAll hab (leToAll hab hb)

end AllPredicate

end Papers.arxiv_2412_08362

end
