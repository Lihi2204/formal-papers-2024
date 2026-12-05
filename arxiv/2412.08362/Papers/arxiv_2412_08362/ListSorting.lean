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

public import Papers.arxiv_2412_08362.MultisetAll
public import Mathlib.Data.List.Sort

/-!
# Multiset-Indexed Lists, Final Coalgebra Semantics, and Insertion/Selection Sort

This module formalizes Sections 2.4, 4, and 8 of *Intrinsically Correct Sorting in Cubical Agda*
(`arXiv:2412.08362`).

## Main definitions

- `L`, `L₁`, `EIList`, `inL`, `outL`, `foldL`, `paraL`, `unfoldL`: multiset-indexed list base
  functor, initial algebra, and final coalgebra (Section 4.1).
- `O`, `O₁`, `OEIList`, `inO`, `outO`, `foldO`, `paraO`, `unfoldO`, `apoO`: multiset-indexed
  ordered list base functor, initial algebra, and well-founded final coalgebra (Sections 4.2–4.3).
- `swap`, `ins`, `sel`, `insertStep`, `selectStep`, `insertSort`, `selectSort`: distributive law
  and bialgebraic insertion sort and selection sort (Section 4.4).
- `EIList.toList`, `OEIList.toList`: conversions to ordinary lists (Section 8).

## Main results

- `foldL_spec`, `foldL_unique`: `EIList` is the initial `L`-algebra.
- `unfoldL_spec`, `unfoldL_unique`: `EIList` is the final `L`-coalgebra.
- `unfoldO_spec`, `unfoldO_unique`: `OEIList` is the final `O`-coalgebra (Section 4.3).
- `apoO_spec`, `apoO_unique`: universal property of `apoO`.
- `swap_natural`: naturality of the distributive law `swap` (Section 4.4).
- `OEIList.toList_sorted`, `OEIList.toList_multiset`, `sort_toList_perm`: intrinsic correctness
  implies sortedness and permutation preservation.
- `insertSort_eq_selectSort`: for a linear order, `insertSort` and `selectSort` coincide.
- `unindexed_const_coalgebra_no_list_hom`: unindexed list coalgebras need not terminate into
  inductive lists (Section 2.4).
-/

public section

namespace Papers.arxiv_2412_08362

section ListFunctor

universe u v w

variable {A : Type u}

/-- Base functor `L` for finite-multiset-indexed lists (Section 4.1). -/
inductive L (r : Multiset A → Type v) : Multiset A → Type (max u v)
  /-- Empty list layer at index `0`. -/
  | nil : L r 0
  /-- Cons layer prepending `x : A` to a recursive position at index `g`. -/
  | cons {g : Multiset A} (x : A) (rg : r g) : L r (x ::ₘ g)

/-- Action `L₁` of the functor `L` on index-preserving maps (Sections 2.3 and 4.4). -/
def L₁ {r : Multiset A → Type v} {s : Multiset A → Type w}
    (f : ∀ g, r g → s g) : ∀ g, L r g → L s g
  | _, .nil => .nil
  | _, .cons (g := g') x rg => .cons x (f g' rg)

/-- `L₁` on `L.nil`. -/
@[simp]
theorem L₁_nil {r : Multiset A → Type v} {s : Multiset A → Type w}
    (f : ∀ g, r g → s g) : L₁ f 0 .nil = .nil := by
  simp [L₁]

/-- `L₁` on `L.cons`. -/
@[simp]
theorem L₁_cons {r : Multiset A → Type v} {s : Multiset A → Type w}
    (f : ∀ g, r g → s g) {g : Multiset A} (x : A) (rg : r g) :
    L₁ f (x ::ₘ g) (.cons x rg) = .cons x (f g rg) := by
  simp [L₁]

/-- Functoriality of `L₁` on identity maps. -/
theorem L₁_id {r : Multiset A → Type v} (g : Multiset A) (x : L r g) :
    L₁ (fun _ ↦ id) g x = x := by
  cases x <;> rfl

/-- Functoriality of `L₁` on compositions. -/
theorem L₁_comp {r : Multiset A → Type v} {s : Multiset A → Type w} {t : Multiset A → Type*}
    (f : ∀ g, r g → s g) (h : ∀ g, s g → t g) (g : Multiset A) (x : L r g) :
    L₁ (fun g y ↦ h g (f g y)) g x = L₁ h g (L₁ f g x) := by
  cases x <;> rfl

/-- `L₁` commutes with multiset index transport. -/
theorem L₁_cast {r : Multiset A → Type v} {s : Multiset A → Type w}
    (f : ∀ g, r g → s g) {g₁ g₂ : Multiset A} (h : g₁ = g₂) (x : L r g₁) :
    L₁ f g₂ (h ▸ x) = h ▸ L₁ f g₁ x := by
  subst h
  rfl

/-- Element-indexed lists `EIList : Multiset A → Type u` (Section 4.1). -/
inductive EIList : Multiset A → Type u
  /-- Empty element-indexed list at multiset `0`. -/
  | nil : EIList 0
  /-- Cons element-indexed list prepending `x` to a tail with multiset `g`. -/
  | cons {g : Multiset A} (x : A) (xs : EIList g) : EIList (x ::ₘ g)

/-- Initial `L`-algebra structure map `inL : L EIList g → EIList g` (Sections 2.3 and 4.4). -/
def inL : ∀ (g : Multiset A), L EIList g → EIList g
  | _, .nil => .nil
  | _, .cons x xs => .cons x xs

/-- Coalgebra structure map `outL : EIList g → L EIList g`. -/
def outL : ∀ (g : Multiset A), EIList g → L EIList g
  | _, .nil => .nil
  | _, .cons x xs => .cons x xs

/-- `inL` on `L.nil`. -/
@[simp]
theorem inL_nil : inL (A := A) 0 .nil = .nil := by
  simp [inL]

/-- `inL` on `L.cons`. -/
@[simp]
theorem inL_cons {g : Multiset A} (x : A) (xs : EIList g) :
    inL (x ::ₘ g) (.cons x xs) = .cons x xs := by
  simp [inL]

/-- `outL` on `EIList.nil`. -/
@[simp]
theorem outL_nil : outL (A := A) 0 .nil = .nil := by
  simp [outL]

/-- `outL` on `EIList.cons`. -/
@[simp]
theorem outL_cons {g : Multiset A} (x : A) (xs : EIList g) :
    outL (x ::ₘ g) (.cons x xs) = .cons x xs := by
  simp [outL]

/-- `inL ∘ outL = id`. -/
@[simp]
theorem inL_outL (g : Multiset A) (xs : EIList g) : inL g (outL g xs) = xs := by
  cases xs <;> rfl

/-- `outL ∘ inL = id`. -/
@[simp]
theorem outL_inL (g : Multiset A) (x : L EIList g) : outL g (inL g x) = x := by
  cases x <;> rfl

/-- Fold (`foldL`) out of the initial `L`-algebra `EIList` (Section 4.4). -/
def foldL {r : Multiset A → Type v} (alg : ∀ g, L r g → r g) : ∀ g, EIList g → r g
  | _, .nil => alg 0 .nil
  | _, .cons (g := g') x xs => alg (x ::ₘ g') (.cons x (foldL alg g' xs))

/-- `foldL` on `EIList.nil`. -/
@[simp]
theorem foldL_nil {r : Multiset A → Type v} (alg : ∀ g, L r g → r g) :
    foldL alg 0 .nil = alg 0 .nil := by
  simp [foldL]

/-- `foldL` on `EIList.cons`. -/
@[simp]
theorem foldL_cons {r : Multiset A → Type v} (alg : ∀ g, L r g → r g)
    {g : Multiset A} (x : A) (xs : EIList g) :
    foldL alg (x ::ₘ g) (.cons x xs) = alg (x ::ₘ g) (.cons x (foldL alg g xs)) := by
  simp [foldL]

/-- `foldL alg` is an `L`-algebra homomorphism from `(EIList, inL)` to `(r, alg)`. -/
theorem foldL_spec {r : Multiset A → Type v} (alg : ∀ g, L r g → r g)
    (g : Multiset A) (x : L EIList g) :
    foldL alg g (inL g x) = alg g (L₁ (foldL alg) g x) := by
  cases x <;> simp

/-- Initiality of `(EIList, inL)`: `foldL alg` is the unique `L`-algebra homomorphism from
`(EIList, inL)` to `(r, alg)`. -/
theorem foldL_unique {r : Multiset A → Type v} (alg : ∀ g, L r g → r g)
    (h : ∀ g, EIList g → r g)
    (hh : ∀ g (x : L EIList g), h g (inL g x) = alg g (L₁ h g x)) :
    ∀ g (xs : EIList g), h g xs = foldL alg g xs := by
  intro g xs
  induction xs with
  | nil =>
    simpa using hh 0 .nil
  | cons x xs ih =>
    simpa [ih] using hh _ (.cons x xs)

/-- Paramorphism (`paraL`) out of `EIList` (Sections 2.2 and 4.4). -/
def paraL {r : Multiset A → Type v} (alg : ∀ g, L (ProdFam EIList r) g → r g) :
    ∀ g, EIList g → r g
  | _, .nil => alg 0 .nil
  | _, .cons (g := g') x xs => alg (x ::ₘ g') (.cons x (xs, paraL alg g' xs))

/-- `paraL` on `EIList.nil`. -/
@[simp]
theorem paraL_nil {r : Multiset A → Type v} (alg : ∀ g, L (ProdFam EIList r) g → r g) :
    paraL alg 0 .nil = alg 0 .nil := by
  simp [paraL]

/-- `paraL` on `EIList.cons`. -/
@[simp]
theorem paraL_cons {r : Multiset A → Type v} (alg : ∀ g, L (ProdFam EIList r) g → r g)
    {g : Multiset A} (x : A) (xs : EIList g) :
    paraL alg (x ::ₘ g) (.cons x xs) = alg (x ::ₘ g) (.cons x (xs, paraL alg g xs)) := by
  simp [paraL]

/-- Universal recursion equation for `paraL`. -/
theorem paraL_spec {r : Multiset A → Type v} (alg : ∀ g, L (ProdFam EIList r) g → r g)
    (g : Multiset A) (x : L EIList g) :
    paraL alg g (inL g x) = alg g (L₁ (famPair (fun _ ↦ id) (paraL alg)) g x) := by
  cases x with
  | nil => simp
  | cons a xs =>
    simp only [inL_cons, paraL_cons, L₁_cons, famPair_eq, id_eq]

private def unfoldLStep {r : Multiset A → Type v} :
    ∀ {g : Multiset A}, L r g → (∀ y, lengthLt y g → r y → EIList y) → EIList g
  | _, .nil, _ => .nil
  | _, .cons (g := g') x seed', ih => .cons x (ih g' (lengthLt_cons x g') seed')

/-- Unfold (`unfoldL`) of any `L`-coalgebra into `EIList` via well-founded induction on
`lengthLt`. -/
def unfoldL {r : Multiset A → Type v} (grow : ∀ g, r g → L r g) :
    ∀ g, r g → EIList g :=
  wf_lengthLt.fix (fun g ih seed ↦ unfoldLStep (grow g seed) ih)

/-- `unfoldL grow` is an `L`-coalgebra homomorphism into `(EIList, outL)`. -/
theorem unfoldL_spec {r : Multiset A → Type v} (grow : ∀ g, r g → L r g)
    (g : Multiset A) (seed : r g) :
    outL g (unfoldL grow g seed) = L₁ (unfoldL grow) g (grow g seed) := by
  rw [unfoldL, WellFounded.fix_eq]
  cases grow g seed <;> rfl

/-- Finality of `(EIList, outL)`: `unfoldL grow` is the unique `L`-coalgebra homomorphism from
`(r, grow)` into `(EIList, outL)` (initial-algebra / final-coalgebra coincidence for `L`). -/
theorem unfoldL_unique {r : Multiset A → Type v} (grow : ∀ g, r g → L r g)
    (h : ∀ g, r g → EIList g)
    (hh : ∀ g (seed : r g), outL g (h g seed) = L₁ h g (grow g seed)) :
    ∀ g (seed : r g), h g seed = unfoldL grow g seed := by
  intro g
  refine WellFounded.induction wf_lengthLt g
    (C := fun g ↦ ∀ seed : r g, h g seed = unfoldL grow g seed) fun g ih seed ↦ ?_
  rw [← inL_outL g (h g seed), hh g seed, unfoldL, WellFounded.fix_eq]
  generalize grow g seed = step
  cases step with
  | nil => rfl
  | cons x seed' =>
    simp only [L₁_cons, inL_cons, unfoldLStep]
    exact congrArg (EIList.cons x) (ih _ (lengthLt_cons x _) seed')

/-- Forget the multiset index of an `EIList` to obtain an ordinary `List A`. -/
def EIList.toList : ∀ {g : Multiset A}, EIList g → List A
  | _, .nil => []
  | _, .cons x xs => x :: xs.toList

/-- `EIList.toList` on `nil`. -/
@[simp]
theorem EIList.toList_nil : (EIList.nil : EIList (0 : Multiset A)).toList = [] := by
  simp [EIList.toList]

/-- `EIList.toList` on `cons`. -/
@[simp]
theorem EIList.toList_cons {g : Multiset A} (x : A) (xs : EIList g) :
    (EIList.cons x xs).toList = x :: xs.toList := by
  simp [EIList.toList]

/-- `EIList.toList` is invariant under multiset index transport. -/
@[simp]
theorem EIList.toList_cast {g₁ g₂ : Multiset A} (h : g₁ = g₂) (xs : EIList g₁) :
    (h ▸ xs).toList = xs.toList := by
  subst h
  rfl

/-- The multiset of elements of `xs.toList` recovers the index `g`. -/
theorem EIList.toList_multiset {g : Multiset A} (xs : EIList g) :
    (xs.toList : Multiset A) = g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [toList_cons, ← Multiset.cons_coe, ih]

/-- Lift an ordinary list `l : List A` to an element-indexed list `EIList (l : Multiset A)`. -/
def EIList.ofList : (l : List A) → EIList (l : Multiset A)
  | [] => .nil
  | x :: xs => .cons x (EIList.ofList xs)

/-- `EIList.ofList` followed by `EIList.toList` is the identity. -/
@[simp]
theorem EIList.ofList_toList (l : List A) : (EIList.ofList l).toList = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    exact congrArg (x :: ·) ih

private theorem EIList.heq_of_toList_eq {g₁ g₂ : Multiset A}
    {xs : EIList g₁} {ys : EIList g₂} (h : xs.toList = ys.toList) : HEq xs ys := by
  induction xs generalizing g₂ with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [toList_cons, List.cons.injEq] at h
      rcases h with ⟨rfl, htl⟩
      have hg : _ = _ :=
        xs.toList_multiset.symm.trans ((congrArg (fun l : List A ↦ (l : Multiset A)) htl).trans
          ys.toList_multiset)
      cases hg
      exact heq_of_eq (congrArg (EIList.cons x) (eq_of_heq (ih htl)))

/-- Two element-indexed lists with the same underlying list are equal. -/
theorem EIList.eq_of_toList_eq {g : Multiset A} {xs ys : EIList g}
    (h : xs.toList = ys.toList) : xs = ys :=
  eq_of_heq (EIList.heq_of_toList_eq h)

/-- Equivalence between `EIList g` and lists whose multiset of elements equals `g`. -/
def EIList.equivSubtype (g : Multiset A) : EIList g ≃ { l : List A // (l : Multiset A) = g } where
  toFun xs := ⟨xs.toList, xs.toList_multiset⟩
  invFun l := l.property ▸ EIList.ofList l.val
  left_inv xs := by
    apply EIList.eq_of_toList_eq
    simp
  right_inv l := by
    ext1
    simp

/-- Transport example `ex1 : EIList (1 :: 2 :: [])` from Section 4.1 (`subst EIList comm`). -/
def ex1 : EIList ((1 : ℕ) ::ₘ 2 ::ₘ (0 : Multiset ℕ)) :=
  Multiset.cons_swap 2 1 0 ▸ EIList.cons 2 (EIList.cons 1 .nil)

/-- The underlying list of `ex1` is `[2, 1]`. -/
theorem ex1_toList : ex1.toList = [2, 1] := by
  simp [ex1]

/-- Section 2.4 counterexample: for an unindexed list functor `X ↦ Unit ⊕ (A × X)`, the constant
stream coalgebra `c a () = inr (a, ())` admits no coalgebra homomorphism into inductive `List A`. -/
theorem unindexed_const_coalgebra_no_list_hom (a : A) :
    ¬ ∃ f : Unit → List A,
      (match f () with | [] => (Sum.inl () : Unit ⊕ (A × List A)) | x :: xs => Sum.inr (x, xs)) =
        Sum.inr (a, f ()) := by
  rintro ⟨f, hf⟩
  cases h : f () with
  | nil =>
    simp [h] at hf
  | cons x xs =>
    simp only [h, Sum.inr.injEq, Prod.mk.injEq] at hf
    have hlen : xs.length = (x :: xs).length := congrArg List.length hf.2
    simp at hlen

end ListFunctor

section OrderedListFunctor

universe u v w

variable {A : Type u}

/-- Base functor `O` for ordered, finite-multiset-indexed lists (Section 4.2). -/
inductive O [LE A] (r : Multiset A → Type v) : Multiset A → Type (max u v)
  /-- Empty ordered list layer at index `0`. -/
  | nil : O r 0
  /-- Ordered cons layer requiring `x ≤ y` for every `y ∈ g`. -/
  | cons {g : Multiset A} (x : A) (rg : r g) (h : All (x ≤ ·) g) : O r (x ::ₘ g)

/-- Action `O₁` of the functor `O` on index-preserving maps (Section 4.4). -/
def O₁ [LE A] {r : Multiset A → Type v} {s : Multiset A → Type w}
    (f : ∀ g, r g → s g) : ∀ g, O r g → O s g
  | _, .nil => .nil
  | _, .cons (g := g') x rg h => .cons x (f g' rg) h

/-- `O₁` on `O.nil`. -/
@[simp]
theorem O₁_nil [LE A] {r : Multiset A → Type v} {s : Multiset A → Type w}
    (f : ∀ g, r g → s g) : O₁ f 0 .nil = .nil := by
  simp [O₁]

/-- `O₁` on `O.cons`. -/
@[simp]
theorem O₁_cons [LE A] {r : Multiset A → Type v} {s : Multiset A → Type w}
    (f : ∀ g, r g → s g) {g : Multiset A} (x : A) (rg : r g) (h : All (x ≤ ·) g) :
    O₁ f (x ::ₘ g) (.cons x rg h) = .cons x (f g rg) h := by
  simp [O₁]

/-- Functoriality of `O₁` on identity maps. -/
theorem O₁_id [LE A] {r : Multiset A → Type v} (g : Multiset A) (x : O r g) :
    O₁ (fun _ ↦ id) g x = x := by
  cases x <;> rfl

/-- Functoriality of `O₁` on compositions. -/
theorem O₁_comp [LE A] {r : Multiset A → Type v} {s : Multiset A → Type w} {t : Multiset A → Type*}
    (f : ∀ g, r g → s g) (h : ∀ g, s g → t g) (g : Multiset A) (x : O r g) :
    O₁ (fun g y ↦ h g (f g y)) g x = O₁ h g (O₁ f g x) := by
  cases x <;> rfl

/-- `O₁` commutes with multiset index transport. -/
theorem O₁_cast [LE A] {r : Multiset A → Type v} {s : Multiset A → Type w}
    (f : ∀ g, r g → s g) {g₁ g₂ : Multiset A} (h : g₁ = g₂) (x : O r g₁) :
    O₁ f g₂ (h ▸ x) = h ▸ O₁ f g₁ x := by
  subst h
  rfl

/-- Ordered, element-indexed lists `OEIList : Multiset A → Type u` (Section 4.2). -/
inductive OEIList [LE A] : Multiset A → Type u
  /-- Empty ordered list at multiset `0`. -/
  | nil : OEIList 0
  /-- Ordered cons prepending `x` bounded below all elements in `g`. -/
  | cons {g : Multiset A} (x : A) (xs : OEIList g) (h : All (x ≤ ·) g) : OEIList (x ::ₘ g)

/-- Initial `O`-algebra structure map `inO : O OEIList g → OEIList g`. -/
def inO [LE A] : ∀ (g : Multiset A), O OEIList g → OEIList g
  | _, .nil => .nil
  | _, .cons x xs h => .cons x xs h

/-- Final `O`-coalgebra structure map `outO : OEIList g → O OEIList g` (Section 4.4). -/
def outO [LE A] : ∀ (g : Multiset A), OEIList g → O OEIList g
  | _, .nil => .nil
  | _, .cons x xs h => .cons x xs h

/-- `inO` on `O.nil`. -/
@[simp]
theorem inO_nil [LE A] : inO (A := A) 0 .nil = .nil := by
  simp [inO]

/-- `inO` on `O.cons`. -/
@[simp]
theorem inO_cons [LE A] {g : Multiset A} (x : A) (xs : OEIList g) (h : All (x ≤ ·) g) :
    inO (x ::ₘ g) (.cons x xs h) = .cons x xs h := by
  simp [inO]

/-- `outO` on `OEIList.nil`. -/
@[simp]
theorem outO_nil [LE A] : outO (A := A) 0 .nil = .nil := by
  simp [outO]

/-- `outO` on `OEIList.cons`. -/
@[simp]
theorem outO_cons [LE A] {g : Multiset A} (x : A) (xs : OEIList g) (h : All (x ≤ ·) g) :
    outO (x ::ₘ g) (.cons x xs h) = .cons x xs h := by
  simp [outO]

/-- `inO ∘ outO = id`. -/
@[simp]
theorem inO_outO [LE A] (g : Multiset A) (xs : OEIList g) : inO g (outO g xs) = xs := by
  cases xs <;> rfl

/-- `outO ∘ inO = id`. -/
@[simp]
theorem outO_inO [LE A] (g : Multiset A) (x : O OEIList g) : outO g (inO g x) = x := by
  cases x <;> rfl

/-- `inO` commutes with multiset index transport. -/
theorem inO_cast [LE A] {g₁ g₂ : Multiset A} (h : g₁ = g₂) (x : O OEIList g₁) :
    inO g₂ (h ▸ x) = h ▸ inO g₁ x := by
  subst h
  rfl

/-- Fold (`foldO`) out of the initial `O`-algebra `OEIList`. -/
def foldO [LE A] {r : Multiset A → Type v} (alg : ∀ g, O r g → r g) :
    ∀ g, OEIList g → r g
  | _, .nil => alg 0 .nil
  | _, .cons (g := g') x xs h => alg (x ::ₘ g') (.cons x (foldO alg g' xs) h)

/-- `foldO alg` is an `O`-algebra homomorphism from `(OEIList, inO)` to `(r, alg)`. -/
theorem foldO_spec [LE A] {r : Multiset A → Type v} (alg : ∀ g, O r g → r g)
    (g : Multiset A) (x : O OEIList g) :
    foldO alg g (inO g x) = alg g (O₁ (foldO alg) g x) := by
  cases x <;> rfl

/-- Initiality of `(OEIList, inO)`. -/
theorem foldO_unique [LE A] {r : Multiset A → Type v} (alg : ∀ g, O r g → r g)
    (h : ∀ g, OEIList g → r g)
    (hh : ∀ g (x : O OEIList g), h g (inO g x) = alg g (O₁ h g x)) :
    ∀ g (xs : OEIList g), h g xs = foldO alg g xs := by
  intro g xs
  induction xs with
  | nil =>
    simpa [foldO] using hh 0 .nil
  | cons x xs hx ih =>
    simpa [foldO, ih] using hh _ (.cons x xs hx)

private def unfoldOStep [LE A] {r : Multiset A → Type v} :
    ∀ {g : Multiset A}, O r g → (∀ y, lengthLt y g → r y → OEIList y) → OEIList g
  | _, .nil, _ => .nil
  | _, .cons (g := g') x seed' prf, ih =>
    .cons x (ih g' (lengthLt_cons x g') seed') prf

/-- `unfoldO`: unfold any `O`-coalgebra into the inductive datatype `OEIList` by well-founded
induction on finite-multiset length (Section 4.3). -/
def unfoldO [LE A] {r : Multiset A → Type v} (grow : ∀ g, r g → O r g) :
    ∀ g, r g → OEIList g :=
  wf_lengthLt.fix (fun g ih seed ↦ unfoldOStep (grow g seed) ih)

/-- `unfoldO grow` is an `O`-coalgebra homomorphism from `(r, grow)` to `(OEIList, outO)`
(Section 4.3). -/
theorem unfoldO_spec [LE A] {r : Multiset A → Type v} (grow : ∀ g, r g → O r g)
    (g : Multiset A) (seed : r g) :
    outO g (unfoldO grow g seed) = O₁ (unfoldO grow) g (grow g seed) := by
  rw [unfoldO, WellFounded.fix_eq]
  cases grow g seed <;> rfl

/-- Finality of `(OEIList, outO)`: `unfoldO grow` is the unique `O`-coalgebra homomorphism from
`(r, grow)` into `(OEIList, outO)` (Section 4.3). -/
theorem unfoldO_unique [LE A] {r : Multiset A → Type v} (grow : ∀ g, r g → O r g)
    (h : ∀ g, r g → OEIList g)
    (hh : ∀ g (seed : r g), outO g (h g seed) = O₁ h g (grow g seed)) :
    ∀ g (seed : r g), h g seed = unfoldO grow g seed := by
  intro g
  refine WellFounded.induction wf_lengthLt g
    (C := fun g ↦ ∀ seed : r g, h g seed = unfoldO grow g seed) fun g ih seed ↦ ?_
  rw [← inO_outO g (h g seed), hh g seed, unfoldO, WellFounded.fix_eq]
  generalize grow g seed = step
  cases step with
  | nil => rfl
  | cons x seed' prf =>
    simp only [O₁_cons, inO_cons, unfoldOStep]
    exact congrArg (fun tl ↦ OEIList.cons x tl prf) (ih _ (lengthLt_cons x _) seed')

private def apoOStep [LE A] {r : Multiset A → Type v} :
    ∀ {g : Multiset A}, O (SumFam OEIList r) g →
      (∀ y, lengthLt y g → r y → OEIList y) → OEIList g
  | _, .nil, _ => .nil
  | _, .cons (g := _) x (.inl xs) prf, _ => .cons x xs prf
  | _, .cons (g := g') x (.inr seed') prf, ih =>
    .cons x (ih g' (lengthLt_cons x g') seed') prf

/-- `apoO`: apomorphism (early-return unfold) into the final `O`-coalgebra `OEIList`
(Sections 2.1 and 4.4). -/
def apoO [LE A] {r : Multiset A → Type v} (grow : ∀ g, r g → O (SumFam OEIList r) g) :
    ∀ g, r g → OEIList g :=
  wf_lengthLt.fix (fun g ih seed ↦ apoOStep (grow g seed) ih)

/-- Universal corecursion equation for `apoO`. -/
theorem apoO_spec [LE A] {r : Multiset A → Type v}
    (grow : ∀ g, r g → O (SumFam OEIList r) g) (g : Multiset A) (seed : r g) :
    outO g (apoO grow g seed) = O₁ (famCopair (fun _ ↦ id) (apoO grow)) g (grow g seed) := by
  rw [apoO, WellFounded.fix_eq]
  cases grow g seed with
  | nil => rfl
  | cons x y prf =>
    cases y <;> simp [apoOStep]

/-- Uniqueness of solutions to the `apoO` corecursion equation. -/
theorem apoO_unique [LE A] {r : Multiset A → Type v}
    (grow : ∀ g, r g → O (SumFam OEIList r) g) (h : ∀ g, r g → OEIList g)
    (hh : ∀ g (seed : r g), outO g (h g seed) = O₁ (famCopair (fun _ ↦ id) h) g (grow g seed)) :
    ∀ g (seed : r g), h g seed = apoO grow g seed := by
  intro g
  refine WellFounded.induction wf_lengthLt g
    (C := fun g ↦ ∀ seed : r g, h g seed = apoO grow g seed) fun g ih seed ↦ ?_
  rw [← inO_outO g (h g seed), hh g seed, apoO, WellFounded.fix_eq]
  generalize grow g seed = step
  cases step with
  | nil => rfl
  | cons x y prf =>
    cases y with
    | inl xs => simp [apoOStep]
    | inr seed' =>
      simp only [O₁_cons, famCopair_inr, inO_cons, apoOStep]
      exact congrArg (fun tl ↦ OEIList.cons x tl prf) (ih _ (lengthLt_cons x _) seed')

/-- `OEIListToList`: convert an ordered element-indexed list back to an ordinary `List A`
(Section 8). -/
def OEIList.toList [LE A] : ∀ {g : Multiset A}, OEIList g → List A
  | _, .nil => []
  | _, .cons x xs _ => x :: xs.toList

/-- `OEIList.toList` on `nil`. -/
@[simp]
theorem OEIList.toList_nil [LE A] : (OEIList.nil : OEIList (0 : Multiset A)).toList = [] := by
  simp [OEIList.toList]

/-- `OEIList.toList` on `cons`. -/
@[simp]
theorem OEIList.toList_cons [LE A] {g : Multiset A} (x : A) (xs : OEIList g) (h : All (x ≤ ·) g) :
    (OEIList.cons x xs h).toList = x :: xs.toList := by
  simp [OEIList.toList]

/-- `OEIList.toList` is invariant under multiset index transport. -/
@[simp]
theorem OEIList.toList_cast [LE A] {g₁ g₂ : Multiset A} (h : g₁ = g₂) (xs : OEIList g₁) :
    (h ▸ xs).toList = xs.toList := by
  subst h
  rfl

/-- The multiset of elements of `xs.toList` recovers the index `g`. -/
theorem OEIList.toList_multiset [LE A] {g : Multiset A} (xs : OEIList g) :
    (xs.toList : Multiset A) = g := by
  induction xs with
  | nil => rfl
  | cons x xs _ ih =>
    rw [toList_cons, ← Multiset.cons_coe, ih]

/-- Every ordered element-indexed list projects to a `List.SortedLE` list. -/
theorem OEIList.toList_sorted [Preorder A] {g : Multiset A} (xs : OEIList g) :
    xs.toList.SortedLE := by
  induction xs with
  | nil => exact List.sortedLE_nil
  | cons x xs hx ih =>
    rw [toList_cons, List.sortedLE_iff_pairwise, List.pairwise_cons]
    refine ⟨?_, List.sortedLE_iff_pairwise.mp ih⟩
    intro b hb
    apply all_iff.mp hx b
    rw [← xs.toList_multiset, Multiset.mem_coe]
    exact hb

private theorem OEIList.heq_of_toList_eq [LE A] {g₁ g₂ : Multiset A}
    {xs : OEIList g₁} {ys : OEIList g₂} (h : xs.toList = ys.toList) : HEq xs ys := by
  induction xs generalizing g₂ with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ _ => simp at h
  | cons x xs hx ih =>
    cases ys with
    | nil => simp at h
    | cons y ys hy =>
      simp only [toList_cons, List.cons.injEq] at h
      rcases h with ⟨rfl, htl⟩
      have hg : _ = _ :=
        xs.toList_multiset.symm.trans ((congrArg (fun l : List A ↦ (l : Multiset A)) htl).trans
          ys.toList_multiset)
      cases hg
      exact heq_of_eq (congrArg (fun tl ↦ OEIList.cons x tl hx) (eq_of_heq (ih htl)))

/-- Two ordered element-indexed lists at the same multiset index with equal underlying lists
are equal. -/
theorem OEIList.eq_of_toList_eq [LE A] {g : Multiset A} {xs ys : OEIList g}
    (h : xs.toList = ys.toList) : xs = ys :=
  eq_of_heq (OEIList.heq_of_toList_eq h)

/-- Build an `OEIList (l : Multiset A)` from any `SortedLE` list `l`. -/
def OEIList.ofSortedList [Preorder A] : ∀ (l : List A), l.SortedLE → OEIList (l : Multiset A)
  | [], _ => .nil
  | x :: xs, h =>
    have hcons := List.pairwise_cons.mp (List.sortedLE_iff_pairwise.mp h)
    .cons x (OEIList.ofSortedList xs (List.sortedLE_iff_pairwise.mpr hcons.2))
      (all_iff.mpr fun b hb ↦ hcons.1 b (Multiset.mem_coe.mp hb))

/-- `OEIList.ofSortedList` followed by `OEIList.toList` is the identity. -/
@[simp]
theorem OEIList.ofSortedList_toList [Preorder A] (l : List A) (h : l.SortedLE) :
    (OEIList.ofSortedList l h).toList = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    exact congrArg (x :: ·) (ih _)

/-- Equivalence between `OEIList g` and sorted lists whose multiset of elements equals `g`. -/
def OEIList.equivSubtype [Preorder A] (g : Multiset A) :
    OEIList g ≃ { l : List A // l.SortedLE ∧ (l : Multiset A) = g } where
  toFun xs := ⟨xs.toList, xs.toList_sorted, xs.toList_multiset⟩
  invFun l := l.property.2 ▸ OEIList.ofSortedList l.val l.property.1
  left_inv xs := by
    apply OEIList.eq_of_toList_eq
    simp
  right_inv l := by
    ext1
    simp

/-- Any intrinsically correct sorting map `f : ∀ {g}, EIList g → OEIList g` produces a sorted
permutation of the input list. -/
theorem sort_toList_perm [Preorder A] (f : ∀ {g : Multiset A}, EIList g → OEIList g)
    {g : Multiset A} (xs : EIList g) :
    (f xs).toList.SortedLE ∧ (f xs).toList.Perm xs.toList := by
  refine ⟨(f xs).toList_sorted, ?_⟩
  rw [← Multiset.coe_eq_coe, (f xs).toList_multiset, xs.toList_multiset]

/-- In a linear order, any `OEIList g` projects to the unique sorted permutation of any
`EIList g`, agreeing with `List.insertionSort (· ≤ ·)`. -/
theorem OEIList.toList_eq_insertionSort [LinearOrder A] {g : Multiset A}
    (xs : EIList g) (ys : OEIList g) :
    ys.toList = xs.toList.insertionSort (· ≤ ·) := by
  have hperm : ys.toList.Perm (xs.toList.insertionSort (· ≤ ·)) := by
    have h1 : ys.toList.Perm xs.toList := by
      rw [← Multiset.coe_eq_coe, ys.toList_multiset, xs.toList_multiset]
    exact h1.trans (List.perm_insertionSort (· ≤ ·) xs.toList).symm
  exact hperm.eq_of_pairwise' (List.sortedLE_iff_pairwise.mp ys.toList_sorted)
    (List.sortedLE_iff_pairwise.mp (List.sortedLE_insertionSort (l := xs.toList)))

/-- In a linear order, `OEIList g` has at most one inhabitant. -/
theorem OEIList.subsingleton_of_linearOrder [LinearOrder A] {g : Multiset A}
    (xs ys : OEIList g) : xs = ys := by
  apply OEIList.eq_of_toList_eq
  have hperm : xs.toList.Perm ys.toList := by
    rw [← Multiset.coe_eq_coe, xs.toList_multiset, ys.toList_multiset]
  exact hperm.eq_of_pairwise' (List.sortedLE_iff_pairwise.mp xs.toList_sorted)
    (List.sortedLE_iff_pairwise.mp ys.toList_sorted)

end OrderedListFunctor

section InsertionSelectionSort

universe u v w

variable {A : Type u} [Preorder A] [Std.Total (α := A) (· ≤ ·)] [DecidableLE A]

private def swapCons {r : Multiset A → Type v} (a : A) :
    ∀ {g : Multiset A}, O r g → r g → O (SumFam r (L r)) (a ::ₘ g)
  | _, .nil, x => .cons a (.inl x) nilAll
  | _, .cons (g := g') b x' hb, x =>
    if hab : a ≤ b then
      .cons a (.inl x) (leConsAll hab hb)
    else
      have hba : b ≤ a := (Std.Total.total (r := (· ≤ ·)) a b).resolve_left hab
      Multiset.cons_swap b a g' ▸ .cons b (.inr (.cons a x')) (consAll hba hb)

/-- The distributive law `swap : L (r × O r) g → O (r + L r) g` underlying both insertion sort
and selection sort (Section 4.4). -/
def swap {r : Multiset A → Type v} :
    ∀ (g : Multiset A), L (ProdFam r (O r)) g → O (SumFam r (L r)) g
  | _, .nil => .nil
  | _, .cons a (x, o) => swapCons a o x

/-- `swap` on `L.nil`. -/
@[simp]
theorem swap_nil {r : Multiset A → Type v} : swap (A := A) (r := r) 0 .nil = .nil := by
  simp [swap]

/-- `swap` on a singleton layer `(a, (x, []))`. -/
theorem swap_cons_nil {r : Multiset A → Type v} (a : A) (x : r 0) :
    swap (a ::ₘ 0) (.cons a (x, .nil)) = .cons a (.inl x) nilAll := by
  simp [swap, swapCons]

/-- `swap` when `a ≤ b`: keeps `a` in front and returns early with `Sum.inl x`. -/
theorem swap_cons_cons_of_le {r : Multiset A → Type v} {g : Multiset A}
    (a b : A) (x : r (b ::ₘ g)) (x' : r g) (hb : All (b ≤ ·) g) (hab : a ≤ b) :
    swap (a ::ₘ b ::ₘ g) (.cons a (x, .cons b x' hb)) =
      .cons a (.inl x) (leConsAll hab hb) := by
  simp [swap, swapCons, hab]

/-- `swap` when `¬ a ≤ b`: swaps `b` in front and defers `(a, x')` via `Sum.inr`. -/
theorem swap_cons_cons_of_not_le {r : Multiset A → Type v} {g : Multiset A}
    (a b : A) (x : r (b ::ₘ g)) (x' : r g) (hb : All (b ≤ ·) g) (hab : ¬ a ≤ b) :
    swap (a ::ₘ b ::ₘ g) (.cons a (x, .cons b x' hb)) =
      Multiset.cons_swap b a g ▸
        .cons b (.inr (.cons a x'))
          (consAll ((Std.Total.total (r := (· ≤ ·)) a b).resolve_left hab) hb) := by
  simp [swap, swapCons, hab]

/-- Naturality of the distributive law `swap` with respect to index-preserving maps
`f : ∀ g, r g → s g` (Section 4.4). -/
theorem swap_natural {r : Multiset A → Type v} {s : Multiset A → Type w}
    (f : ∀ g, r g → s g) (g : Multiset A) (t : L (ProdFam r (O r)) g) :
    O₁ (fun g ↦ Sum.map (f g) (L₁ f g)) g (swap g t) =
      swap g (L₁ (fun g p ↦ (f g p.1, O₁ f g p.2)) g t) := by
  cases t with
  | nil => rfl
  | cons a p =>
    rcases p with ⟨x, o⟩
    cases o with
    | nil => rfl
    | cons b x' hb =>
      by_cases hab : a ≤ b
      · simp [swap, swapCons, hab]
      · simp [swap, swapCons, hab, O₁_cast]

/-- Coalgebraic insertion step `ins = swap ∘ L₁ ⟨id, outO⟩` (Sections 2.3 and 4.4). -/
def ins (g : Multiset A) (x : L OEIList g) : O (SumFam OEIList (L OEIList)) g :=
  swap g (L₁ (famPair (fun _ ↦ id) outO) g x)

/-- Algebraic selection step `sel = O₁ [id, inL] ∘ swap` (Sections 2.3 and 4.4). -/
def sel (g : Multiset A) (x : L (ProdFam EIList (O EIList)) g) : O EIList g :=
  O₁ (famCopair (fun _ ↦ id) inL) g (swap g x)

/-- Single-element insertion algebra `apoO ins : L OEIList g → OEIList g` (Sections 2.1 and 4.4). -/
def insertStep : ∀ (g : Multiset A), L OEIList g → OEIList g :=
  apoO ins

/-- Minimum-element selection coalgebra `paraL sel : EIList g → O EIList g`
(Sections 2.2 and 4.4). -/
def selectStep : ∀ (g : Multiset A), EIList g → O EIList g :=
  paraL sel

/-- Intrinsically correct insertion sort `insertSort = foldL (apoO ins)` (Section 4.4). -/
def insertSort {g : Multiset A} (xs : EIList g) : OEIList g :=
  foldL insertStep g xs

/-- Intrinsically correct selection sort `selectSort = unfoldO (paraL sel)` (Section 4.4). -/
def selectSort {g : Multiset A} (xs : EIList g) : OEIList g :=
  unfoldO selectStep g xs

/-- `insertStep` on `L.nil` produces `OEIList.nil`. -/
theorem insertStep_nil : insertStep (A := A) 0 .nil = .nil := by
  rw [← inO_outO 0 (insertStep 0 .nil), insertStep, apoO_spec]
  simp [ins]

/-- `insertStep` on `(a, [])` produces the singleton ordered list `[a]`. -/
theorem insertStep_cons_nil (a : A) :
    insertStep (a ::ₘ 0) (.cons a .nil) = .cons a .nil nilAll := by
  rw [← inO_outO _ (insertStep _ (.cons a .nil)), insertStep, apoO_spec]
  simp only [ins, L₁_cons, famPair_eq, id_eq, outO_nil, swap_cons_nil, O₁_cons,
    famCopair_inl, inO_cons]

/-- `insertStep` when `a ≤ b` prepends `a` without further recursion. -/
theorem insertStep_cons_cons_of_le {g : Multiset A} (a b : A) (xs : OEIList g)
    (hb : All (b ≤ ·) g) (hab : a ≤ b) :
    insertStep (a ::ₘ b ::ₘ g) (.cons a (.cons b xs hb)) =
      .cons a (.cons b xs hb) (leConsAll hab hb) := by
  rw [← inO_outO _ (insertStep _ _), insertStep, apoO_spec]
  simp only [ins, L₁_cons, famPair_eq, id_eq, outO_cons, swap_cons_cons_of_le _ _ _ _ _ hab,
    O₁_cons, famCopair_inl, inO_cons]

/-- `insertStep` when `¬ a ≤ b` emits `b` and recursively inserts `a` into `xs`. -/
theorem insertStep_cons_cons_of_not_le {g : Multiset A} (a b : A) (xs : OEIList g)
    (hb : All (b ≤ ·) g) (hab : ¬ a ≤ b) :
    insertStep (a ::ₘ b ::ₘ g) (.cons a (.cons b xs hb)) =
      Multiset.cons_swap b a g ▸
        .cons b (insertStep (a ::ₘ g) (.cons a xs))
          (consAll ((Std.Total.total (r := (· ≤ ·)) a b).resolve_left hab) hb) := by
  rw [← inO_outO _ (insertStep _ _), insertStep, apoO_spec]
  simp only [ins, L₁_cons, famPair_eq, id_eq, outO_cons,
    swap_cons_cons_of_not_le _ _ _ _ _ hab, O₁_cast, O₁_cons, famCopair_inr, inO_cast, inO_cons]

/-- `selectStep` on `EIList.nil` produces `O.nil`. -/
theorem selectStep_nil : selectStep (A := A) 0 .nil = .nil := by
  simp [selectStep, sel]

/-- Extrinsic correctness corollary for `insertSort`: output is sorted and a permutation of
the input. -/
theorem insertSort_correct {g : Multiset A} (xs : EIList g) :
    (insertSort xs).toList.SortedLE ∧ (insertSort xs).toList.Perm xs.toList :=
  sort_toList_perm insertSort xs

/-- Extrinsic correctness corollary for `selectSort`: output is sorted and a permutation of
the input. -/
theorem selectSort_correct {g : Multiset A} (xs : EIList g) :
    (selectSort xs).toList.SortedLE ∧ (selectSort xs).toList.Perm xs.toList :=
  sort_toList_perm selectSort xs

end InsertionSelectionSort

section LinearOrderComparison

universe u

variable {A : Type u} [LinearOrder A]

/-- On a linearly ordered type, `insertSort` and `selectSort` produce the exact same `OEIList`. -/
theorem insertSort_eq_selectSort {g : Multiset A} (xs : EIList g) :
    insertSort xs = selectSort xs :=
  OEIList.subsingleton_of_linearOrder _ _

/-- On a linearly ordered type, `(insertSort xs).toList` coincides with
`List.insertionSort (· ≤ ·) xs.toList`. -/
theorem insertSort_toList_eq_insertionSort {g : Multiset A} (xs : EIList g) :
    (insertSort xs).toList = xs.toList.insertionSort (· ≤ ·) :=
  OEIList.toList_eq_insertionSort xs (insertSort xs)

/-- On a linearly ordered type, `(selectSort xs).toList` coincides with
`List.insertionSort (· ≤ ·) xs.toList`. -/
theorem selectSort_toList_eq_insertionSort {g : Multiset A} (xs : EIList g) :
    (selectSort xs).toList = xs.toList.insertionSort (· ≤ ·) :=
  OEIList.toList_eq_insertionSort xs (selectSort xs)

/-- Concrete Section 8 example: `OEIListToList (insertSort (2 :: 1 :: [])) = [1, 2]`. -/
theorem insertSort_example_two_one :
    (insertSort (EIList.cons (2 : ℕ) (EIList.cons 1 .nil))).toList = [1, 2] := by
  rw [insertSort_toList_eq_insertionSort]
  simp [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_cons,
    List.orderedInsert_nil]

/-- Concrete example: `selectSort` on `[3, 1, 4, 1, 5]` yields `[1, 1, 3, 4, 5]`. -/
theorem selectSort_example_five :
    (selectSort (EIList.ofList ([3, 1, 4, 1, 5] : List ℕ))).toList = [1, 1, 3, 4, 5] := by
  rw [selectSort_toList_eq_insertionSort]
  simp [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_cons,
    List.orderedInsert_nil]

end LinearOrderComparison

end Papers.arxiv_2412_08362

end
