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

public import Papers.arxiv_2412_08362.ListSorting
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finset.Max

import Mathlib.Data.Finset.Insert

/-!
# Slice-Category Semantics: Ordered Lists as a Final Coalgebra

This module formalizes Section 6 and Appendix A of *Intrinsically Correct Sorting in Cubical Agda*
(`arXiv:2412.08362`), giving the 1-categorical semantics in the slice category
`Over (A →₀ ℕ)` (representing `Set / M(A)` where `M(A) = A →₀ ℕ` is the set of finitely
supported multisets over `A`).

## Main definitions

- `listFunctor`, `listIn`, `listAlg`: the endofunctor `L(X) = 1 + A × X` on `Type u` and the
  list algebra `(List A, in)` (Section 6, Appendix A.1).
- `eltAlg`, `elmts`: the multiset-insertion algebra `elt` and the unique `L`-algebra morphism
  `elmts : List A → (A →₀ ℕ)` (Definition A.1).
- `slicedListFunctor`, `slicedListAlg`, `slicedListCoalg`: the lifted endofunctor `L̂` on
  `Over (A →₀ ℕ)` with carrier `(List A, elmts)` (Section 6).
- `algSlicedListEquivOverElt`: category equivalence `Alg(L̂) ≌ Alg(L) / elt` (Appendix A.1).
- `finsuppLength`, `finsuppLengthLt`: multiset cardinality on `A →₀ ℕ` and its well-founded
  strict order (Appendix A.2).
- `OrderedList`: the subtype `{ l : List A // l.SortedLE }` of ordered lists (Definition A.2).
- `OrderedPair`, `slicedOrderedFunctor`, `slicedOrderedListCoalg`: the ordered-list endofunctor
  `Ô` on `Over (A →₀ ℕ)` and its final coalgebra `(OrderedList A, elmts)` (Section 6,
  Appendix A.2).
- `sliceSortOfIndexed`: lifts any multiset-indexed sorting algorithm `EIList g → OEIList g` to a
  slice morphism `(List A, elmts) ⟶ (OrderedList A, elmts)` in `Over (A →₀ ℕ)`.

## Main results

- `isInitial_listAlg`: Lemma A.1, `(List A, in)` is the initial `L`-algebra.
- `isInitial_slicedListAlg`: Lemma 6.1, `((List A, elmts), in)` is the initial `L̂`-algebra.
- `isTerminal_slicedListCoalg`: Theorem 6.2, `((List A, elmts), in⁻¹)` is the final
  `L̂`-coalgebra.
- `sortedLE_iff_adjacent`: equivalence of `List.SortedLE` with the adjacent-pair formulation of
  Definition A.2.
- `min_support_elmts_eq_toFinset_min`, `min'_support_elmts_eq_toFinset_min'`: Lemma A.2,
  `min { b | elmts(x)(b) ≠ 0 } = min { a₀, ..., a_{n-1} }`.
- `isTerminal_slicedOrderedListCoalg`: Theorem 6.3, `((OrderedList A, elmts), in⁻¹)` is the
  final `Ô`-coalgebra.
- `slice_sort_correct`, `sliceSort_unique`: slice morphisms `(List A, elmts) ⟶
  (OrderedList A, elmts)` are intrinsically correct sorting algorithms and are unique for a
  linear order.
-/

public section

namespace Papers.arxiv_2412_08362

open CategoryTheory

universe u

private theorem typeHom_ext {X Y : Type u} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g := by
  apply TypeCat.homEquiv.injective
  funext x
  exact h x

section UnindexedListAlgebra

/-- The unindexed list endofunctor `L : Type u ⥤ Type u`, `L(X) = 1 + A × X` (Section 6). -/
@[expose]
def listFunctor (A : Type u) : Type u ⥤ Type u where
  obj X := PUnit.{u + 1} ⊕ (A × X)
  map f := TypeCat.ofHom (Sum.map id (Prod.map id f))
  map_id _ := by
    apply typeHom_ext
    intro x
    cases x <;> rfl
  map_comp _ _ := by
    apply typeHom_ext
    intro x
    cases x <;> rfl

/-- The list constructor map `in = [nil, cons] : 1 + A × List A → List A` (Appendix A.1). -/
def listIn {A : Type u} : (listFunctor A).obj (List A) → List A
  | .inl _ => []
  | .inr (a, r) => a :: r

/-- The `listFunctor A`-algebra `(List A, in)` (Appendix A.1). -/
@[expose]
def listAlg (A : Type u) : Endofunctor.Algebra (listFunctor A) where
  a := List A
  str := TypeCat.ofHom listIn

private def listFoldAux {A : Type u} (B : Endofunctor.Algebra (listFunctor A)) :
    List A → B.a
  | [] => B.str (.inl .unit)
  | a :: r => B.str (.inr (a, listFoldAux B r))

/-- Lemma A.1: `(List A, in)` is the initial `listFunctor A`-algebra. -/
def isInitial_listAlg (A : Type u) : Limits.IsInitial (listAlg A) :=
  Limits.IsInitial.ofUniqueHom
    (fun B ↦
      { f := TypeCat.ofHom (listFoldAux B)
        h := by
          apply typeHom_ext
          intro x
          cases x with
          | inl u => cases u; rfl
          | inr p => rfl })
    (fun B m ↦ by
      apply Endofunctor.Algebra.ext
      apply typeHom_ext
      intro l
      induction l with
      | nil =>
        have h0 := CategoryTheory.types_congr_hom m.h (.inl .unit)
        exact h0.symm
      | cons a r ih =>
        have hc : B.str (.inr (a, m.f r)) = m.f (a :: r) :=
          CategoryTheory.types_congr_hom m.h (.inr (a, r))
        change m.f (a :: r) = B.str (.inr (a, listFoldAux B r))
        rw [← hc, ih]
        rfl)

/-- Notation A.1: unique catamorphism `(B)` from the initial `L`-algebra `listAlg A` to `B`. -/
def cataList {A : Type u} (B : Endofunctor.Algebra (listFunctor A)) : listAlg A ⟶ B :=
  (isInitial_listAlg A).to B

/-- Multiset-insertion map `elt = [0, λ (a, r). η(a) + r] : 1 + A × (A →₀ ℕ) → (A →₀ ℕ)`
(Definition A.1). -/
noncomputable def eltFun {A : Type u} : (listFunctor A).obj (A →₀ ℕ) → (A →₀ ℕ)
  | .inl _ => 0
  | .inr (a, r) => Finsupp.single a 1 + r

/-- Definition A.1: the `listFunctor A`-algebra `(A →₀ ℕ, elt)` for multiset insertion. -/
@[expose]
noncomputable def eltAlg (A : Type u) : Endofunctor.Algebra (listFunctor A) where
  a := A →₀ ℕ
  str := TypeCat.ofHom eltFun

/-- Definition A.1: the unique `L`-algebra morphism `elmts := (elt) : List A → (A →₀ ℕ)`. -/
noncomputable def elmtsHom (A : Type u) : listAlg A ⟶ eltAlg A :=
  cataList (eltAlg A)

/-- The underlying map `elmts : List A → (A →₀ ℕ)` sending a list to its finitely supported
multiset of elements (Section 6, Definition A.1). -/
noncomputable def elmts {A : Type u} (l : List A) : A →₀ ℕ :=
  (elmtsHom A).f l

/-- `elmts [] = 0`. -/
@[simp]
theorem elmts_nil {A : Type u} : elmts ([] : List A) = 0 :=
  (CategoryTheory.types_congr_hom (elmtsHom A).h (.inl .unit)).symm

/-- `elmts (a :: l) = Finsupp.single a 1 + elmts l`. -/
@[simp]
theorem elmts_cons {A : Type u} (a : A) (l : List A) :
    elmts (a :: l) = Finsupp.single a 1 + elmts l :=
  (CategoryTheory.types_congr_hom (elmtsHom A).h (.inr (a, l))).symm

/-- `elmts l` agrees with `Multiset.toFinsupp (l : Multiset A)`. -/
theorem elmts_eq_toFinsupp {A : Type u} [DecidableEq A] (l : List A) :
    elmts l = Multiset.toFinsupp (l : Multiset A) := by
  induction l with
  | nil => simp
  | cons a r ih =>
    rw [elmts_cons, ih, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

/-- Two lists have equal `elmts` iff they are permutations of each other. -/
theorem elmts_eq_iff_perm {A : Type u} {l₁ l₂ : List A} :
    elmts l₁ = elmts l₂ ↔ l₁.Perm l₂ := by
  classical
  rw [elmts_eq_toFinsupp, elmts_eq_toFinsupp]
  constructor
  · intro h
    exact Multiset.coe_eq_coe.mp (Multiset.toFinsupp.injective h)
  · intro h
    rw [Multiset.coe_eq_coe.mpr h]

end UnindexedListAlgebra

section SlicedListSemantics

/-- The lifted list endofunctor `L̂ : Over (A →₀ ℕ) ⥤ Over (A →₀ ℕ)` in the slice category
`Set / M(A)` (Section 6). -/
@[expose]
noncomputable def slicedListFunctor (A : Type u) : Over (A →₀ ℕ) ⥤ Over (A →₀ ℕ) where
  obj X :=
    Over.mk (TypeCat.ofHom (fun x : PUnit.{u + 1} ⊕ (A × X.left) ↦
      match x with
      | .inl _ => (0 : A →₀ ℕ)
      | .inr (a, y) => Finsupp.single a 1 + X.hom y))
  map {X Y} f :=
    Over.homMk (TypeCat.ofHom (Sum.map id (Prod.map id f.left))) (by
      apply typeHom_ext
      intro x
      cases x with
      | inl u => rfl
      | inr p =>
        have hw : Y.hom (f.left p.2) = X.hom p.2 := CategoryTheory.types_congr_hom f.w p.2
        exact congrArg (Finsupp.single p.1 1 + ·) hw)
  map_id X := by
    apply Over.OverMorphism.ext
    apply typeHom_ext
    intro x
    cases x <;> rfl
  map_comp f g := by
    apply Over.OverMorphism.ext
    apply typeHom_ext
    intro x
    cases x <;> rfl

/-- Appendix A.1 equivalence of categories `Alg(L̂) ≌ Alg(L) / elt` exchanging slice-map and
algebra-morphism components. -/
noncomputable def algSlicedListEquivOverElt (A : Type u) :
    Endofunctor.Algebra (slicedListFunctor A) ≌ Over (eltAlg A) where
  functor :=
    { obj := fun X ↦
        Over.mk
          (X := eltAlg A)
          (Y := ({ a := X.a.left, str := X.str.left } : Endofunctor.Algebra (listFunctor A)))
          { f := X.a.hom
            h := by
              apply typeHom_ext
              intro x
              cases x with
              | inl u =>
                exact (CategoryTheory.types_congr_hom X.str.w (.inl u)).symm
              | inr p =>
                exact (CategoryTheory.types_congr_hom X.str.w (.inr p)).symm }
      map := fun {X Y} f ↦
        Over.homMk
          { f := f.f.left
            h := congrArg CommaMorphism.left f.h }
          (by
            apply Endofunctor.Algebra.ext
            exact f.f.w) }
  inverse :=
    { obj := fun Y ↦
        { a := Over.mk Y.hom.f
          str := Over.homMk Y.left.str (by
            apply typeHom_ext
            intro x
            cases x with
            | inl u =>
              exact (CategoryTheory.types_congr_hom Y.hom.h (.inl u)).symm
            | inr p =>
              exact (CategoryTheory.types_congr_hom Y.hom.h (.inr p)).symm) }
      map := fun {X Y} f ↦
        { f := Over.homMk f.left.f (congrArg Endofunctor.Algebra.Hom.f f.w)
          h := by
            apply Over.OverMorphism.ext
            exact f.left.h } }
  unitIso :=
    NatIso.ofComponents
      (fun X ↦
        Endofunctor.Algebra.isoMk
          (Over.isoMk (Iso.refl X.a.left) (by simp))
          (by
            apply Over.OverMorphism.ext
            apply typeHom_ext
            intro x
            cases x <;> rfl))
      (fun _ ↦ by
        apply Endofunctor.Algebra.ext
        apply Over.OverMorphism.ext
        apply typeHom_ext
        intro x
        rfl)
  counitIso :=
    NatIso.ofComponents
      (fun Y ↦
        Over.isoMk
          (Endofunctor.Algebra.isoMk (Iso.refl Y.left.a) (by
            apply typeHom_ext
            intro x
            cases x <;> rfl))
          (by
            apply Endofunctor.Algebra.ext
            apply typeHom_ext
            intro x
            rfl))
      (fun _ ↦ by
        apply Over.OverMorphism.ext
        apply Endofunctor.Algebra.ext
        apply typeHom_ext
        intro x
        rfl)

/-- The object `(List A, elmts)` in the slice category `Over (A →₀ ℕ)` (Section 6). -/
@[expose]
noncomputable def slicedListObj (A : Type u) : Over (A →₀ ℕ) :=
  Over.mk (TypeCat.ofHom (elmts (A := A)))

/-- The structure map `in : L̂(List A, elmts) ⟶ (List A, elmts)` in `Over (A →₀ ℕ)`. -/
noncomputable def slicedListIn (A : Type u) :
    (slicedListFunctor A).obj (slicedListObj A) ⟶ slicedListObj A :=
  Over.homMk (TypeCat.ofHom listIn) (by
    apply typeHom_ext
    intro x
    cases x with
    | inl u => exact elmts_nil
    | inr p => exact elmts_cons p.1 p.2)

/-- The `L̂`-algebra `((List A, elmts), in)` (Lemma 6.1). -/
@[expose]
noncomputable def slicedListAlg (A : Type u) : Endofunctor.Algebra (slicedListFunctor A) where
  a := slicedListObj A
  str := slicedListIn A

/-- Lemma 6.1: `((List A, elmts), in)` is the initial `slicedListFunctor A`-algebra. -/
noncomputable def isInitial_slicedListAlg (A : Type u) : Limits.IsInitial (slicedListAlg A) :=
  Limits.IsInitial.ofUniqueHom
    (fun B ↦
      let B' : Endofunctor.Algebra (listFunctor A) := ⟨B.a.left, B.str.left⟩
      let gAlg : B' ⟶ eltAlg A :=
        { f := B.a.hom
          h := by
            apply typeHom_ext
            intro x
            cases x with
            | inl u => exact (CategoryTheory.types_congr_hom B.str.w (.inl u)).symm
            | inr p => exact (CategoryTheory.types_congr_hom B.str.w (.inr p)).symm }
      let fAlg : listAlg A ⟶ B' := cataList B'
      have hcomp : fAlg ≫ gAlg = elmtsHom A := (isInitial_listAlg A).hom_ext _ _
      { f := Over.homMk fAlg.f (congrArg Endofunctor.Algebra.Hom.f hcomp)
        h := by
          apply Over.OverMorphism.ext
          exact fAlg.h })
    (fun B m ↦ by
      apply Endofunctor.Algebra.ext
      apply Over.OverMorphism.ext
      let B' : Endofunctor.Algebra (listFunctor A) := ⟨B.a.left, B.str.left⟩
      let mAlg : listAlg A ⟶ B' :=
        { f := m.f.left
          h := congrArg CommaMorphism.left m.h }
      have huniq : mAlg = cataList B' := (isInitial_listAlg A).hom_ext _ _
      exact congrArg Endofunctor.Algebra.Hom.f huniq)

/-- The multiset length function `length(φ) = ∑ a, φ(a)` on `A →₀ ℕ` (Appendix A.2). -/
def finsuppLength {A : Type u} (φ : A →₀ ℕ) : ℕ :=
  φ.sum (fun _ n ↦ n)

/-- `finsuppLength 0 = 0`. -/
@[simp]
theorem finsuppLength_zero {A : Type u} : finsuppLength (0 : A →₀ ℕ) = 0 := by
  simp [finsuppLength]

/-- `finsuppLength (Finsupp.single a n) = n`. -/
@[simp]
theorem finsuppLength_single {A : Type u} (a : A) (n : ℕ) :
    finsuppLength (Finsupp.single a n) = n := by
  simp [finsuppLength]

/-- `finsuppLength` is additive on `A →₀ ℕ`. -/
@[simp]
theorem finsuppLength_add {A : Type u} (φ ψ : A →₀ ℕ) :
    finsuppLength (φ + ψ) = finsuppLength φ + finsuppLength ψ := by
  simp only [finsuppLength]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Adding a singleton strictly increases `finsuppLength` (Appendix A.2). -/
theorem finsuppLength_lt_single_add {A : Type u} (a : A) (φ : A →₀ ℕ) :
    finsuppLength φ < finsuppLength (Finsupp.single a 1 + φ) := by
  rw [finsuppLength_add, finsuppLength_single]
  omega

/-- The length relation `φ ≼ ψ := length φ < length ψ` on `A →₀ ℕ` (Appendix A.2). -/
def finsuppLengthLt {A : Type u} (φ ψ : A →₀ ℕ) : Prop :=
  finsuppLength φ < finsuppLength ψ

/-- `finsuppLengthLt` is well-founded as the inverse image of `<` on `ℕ` (Appendix A.2). -/
theorem wf_finsuppLengthLt {A : Type u} : WellFounded (@finsuppLengthLt A) :=
  InvImage.wf finsuppLength Nat.lt_wfRel.wf

/-- Pattern-matching destructor `in⁻¹ : List A → 1 + A × List A`. -/
def listOut {A : Type u} : List A → (listFunctor A).obj (List A)
  | [] => .inl .unit
  | a :: l => .inr (a, l)

/-- The slice morphism `in⁻¹ : (List A, elmts) ⟶ L̂(List A, elmts)` in `Over (A →₀ ℕ)`. -/
noncomputable def slicedListOut (A : Type u) :
    slicedListObj A ⟶ (slicedListFunctor A).obj (slicedListObj A) :=
  Over.homMk (TypeCat.ofHom listOut) (by
    apply typeHom_ext
    intro l
    cases l with
    | nil => exact elmts_nil.symm
    | cons a r => exact (elmts_cons a r).symm)

/-- `slicedListOut A` is the Lambek inverse `in⁻¹` of `slicedListIn A` (Appendix A.2). -/
theorem slicedListOut_eq_strInv (A : Type u) :
    slicedListOut A = Endofunctor.Algebra.Initial.strInv (isInitial_slicedListAlg A) := by
  have h1 : slicedListOut A ≫ slicedListIn A = 𝟙 (slicedListObj A) := by
    apply Over.OverMorphism.ext
    apply typeHom_ext
    intro l
    cases l <;> rfl
  have h2 : slicedListIn A ≫
        (Endofunctor.Algebra.Initial.strInv (isInitial_slicedListAlg A) :
          slicedListObj A ⟶ (slicedListFunctor A).obj (slicedListObj A)) =
      𝟙 ((slicedListFunctor A).obj (slicedListObj A)) :=
    Endofunctor.Algebra.Initial.right_inv (isInitial_slicedListAlg A)
  let inv : slicedListObj A ⟶ (slicedListFunctor A).obj (slicedListObj A) :=
    Endofunctor.Algebra.Initial.strInv (isInitial_slicedListAlg A)
  calc
    slicedListOut A = slicedListOut A ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = slicedListOut A ≫ (slicedListIn A ≫ inv) := by
      rw [← h2]
      rfl
    _ = (slicedListOut A ≫ slicedListIn A) ≫ inv := by rw [Category.assoc]
    _ = inv := by rw [h1, Category.id_comp]

/-- The `L̂`-coalgebra `((List A, elmts), in⁻¹)` (Theorem 6.2). -/
@[expose]
noncomputable def slicedListCoalg (A : Type u) : Endofunctor.Coalgebra (slicedListFunctor A) where
  V := slicedListObj A
  str := slicedListOut A

private theorem slicedListCoalg_w_inl {A : Type u}
    (C : Endofunctor.Coalgebra (slicedListFunctor A)) {s : C.V.left} {u : PUnit.{u + 1}}
    (hcs : C.str.left s = .inl u) : (0 : A →₀ ℕ) = C.V.hom s := by
  have hw := CategoryTheory.types_congr_hom C.str.w s
  rw [CategoryTheory.types_comp_apply, hcs] at hw
  exact hw

private theorem slicedListCoalg_w_inr {A : Type u}
    (C : Endofunctor.Coalgebra (slicedListFunctor A)) {s s' : C.V.left} {a : A}
    (hcs : C.str.left s = .inr (a, s')) :
    Finsupp.single a 1 + C.V.hom s' = C.V.hom s := by
  have hw := CategoryTheory.types_congr_hom C.str.w s
  rw [CategoryTheory.types_comp_apply, hcs] at hw
  exact hw

private noncomputable def unfoldSlicedListFiber {A : Type u}
    (C : Endofunctor.Coalgebra (slicedListFunctor A)) :
    (φ : A →₀ ℕ) → { s : C.V.left // C.V.hom s = φ } → { l : List A // elmts l = φ } :=
  wf_finsuppLengthLt.fix fun φ ih s ↦
    match hcs : C.str.left s.val with
    | .inl _ =>
      have hφ : 0 = φ := (slicedListCoalg_w_inl C hcs).trans s.property
      ⟨[], by simp [hφ]⟩
    | .inr (a, s') =>
      have hφ : Finsupp.single a 1 + C.V.hom s' = φ :=
        (slicedListCoalg_w_inr C hcs).trans s.property
      have hlt : finsuppLengthLt (C.V.hom s') φ := by
        rw [← hφ]
        exact finsuppLength_lt_single_add a (C.V.hom s')
      let tl := ih (C.V.hom s') hlt ⟨s', rfl⟩
      ⟨a :: tl.val, by rw [elmts_cons, tl.property, hφ]⟩

private noncomputable def unfoldSlicedListFun {A : Type u}
    (C : Endofunctor.Coalgebra (slicedListFunctor A)) (s : C.V.left) : List A :=
  (unfoldSlicedListFiber C (C.V.hom s) ⟨s, rfl⟩).val

private theorem unfoldSlicedListFun_elmts {A : Type u}
    (C : Endofunctor.Coalgebra (slicedListFunctor A)) (s : C.V.left) :
    elmts (unfoldSlicedListFun C s) = C.V.hom s :=
  (unfoldSlicedListFiber C (C.V.hom s) ⟨s, rfl⟩).property

private theorem unfoldSlicedListFun_eq {A : Type u}
    (C : Endofunctor.Coalgebra (slicedListFunctor A)) (s : C.V.left) :
    listOut (unfoldSlicedListFun C s) =
      Sum.map id (Prod.map id (unfoldSlicedListFun C)) (C.str.left s) := by
  unfold unfoldSlicedListFun unfoldSlicedListFiber
  rw [WellFounded.fix_eq]
  split
  · next u hcs =>
    cases u
    exact (congrArg (Sum.map id (Prod.map id (unfoldSlicedListFun C))) hcs).symm
  · next a s' hcs =>
    exact (congrArg (Sum.map id (Prod.map id (unfoldSlicedListFun C))) hcs).symm

private theorem listOut_injective {A : Type u} {l₁ l₂ : List A}
    (h : listOut l₁ = listOut l₂) : l₁ = l₂ := by
  cases l₁ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => exact nomatch h
  | cons a₁ r₁ =>
    cases l₂ with
    | nil => exact nomatch h
    | cons a₂ r₂ =>
      have hp := Prod.mk.inj (Sum.inr.inj h)
      rw [hp.1, hp.2]

/-- Theorem 6.2: `((List A, elmts), in⁻¹)` is the final `slicedListFunctor A`-coalgebra. -/
noncomputable def isTerminal_slicedListCoalg (A : Type u) :
    Limits.IsTerminal (slicedListCoalg A) :=
  Limits.IsTerminal.ofUniqueHom
    (fun C ↦
      { f := Over.homMk (TypeCat.ofHom (unfoldSlicedListFun C)) (by
          apply typeHom_ext
          intro s
          exact unfoldSlicedListFun_elmts C s)
        h := by
          apply Over.OverMorphism.ext
          apply typeHom_ext
          intro s
          exact (unfoldSlicedListFun_eq C s).symm })
    (fun C m ↦ by
      apply Endofunctor.Coalgebra.ext
      apply Over.OverMorphism.ext
      apply typeHom_ext
      intro s
      have hmain : ∀ (φ : A →₀ ℕ) (s : C.V.left), C.V.hom s = φ →
          m.f.left s = unfoldSlicedListFun C s := by
        intro φ
        refine WellFounded.induction wf_finsuppLengthLt φ
          (C := fun φ ↦ ∀ s : C.V.left, C.V.hom s = φ → m.f.left s = unfoldSlicedListFun C s)
          fun φ ih s hs ↦ ?_
        have hm : Sum.map id (Prod.map id m.f.left) (C.str.left s) = listOut (m.f.left s) :=
          CategoryTheory.types_congr_hom (congrArg CommaMorphism.left m.h) s
        apply listOut_injective
        rw [unfoldSlicedListFun_eq C s, ← hm]
        cases hcs : C.str.left s with
        | inl u => rfl
        | inr p =>
          rcases p with ⟨a, s'⟩
          have hφ : Finsupp.single a 1 + C.V.hom s' = φ :=
            (slicedListCoalg_w_inr C hcs).trans hs
          have hlt : finsuppLengthLt (C.V.hom s') φ := by
            rw [← hφ]
            exact finsuppLength_lt_single_add a (C.V.hom s')
          have ihs := ih (C.V.hom s') hlt s' rfl
          exact congrArg (fun tl ↦ Sum.inr (a, tl)) ihs
      exact hmain (C.V.hom s) s rfl)

end SlicedListSemantics

section SlicedOrderedListSemantics

/-- Definition A.2: ordered lists `A_≤^* = { l : List A // l.SortedLE }`. -/
abbrev OrderedList (A : Type u) [Preorder A] : Type u :=
  { l : List A // l.SortedLE }

/-- Equivalence between `List.SortedLE` and the adjacent-pair condition `∀ i, a_i ≤ a_{i+1}`
in Definition A.2. -/
theorem sortedLE_iff_adjacent {A : Type u} [Preorder A] (l : List A) :
    l.SortedLE ↔ ∀ (i : ℕ) (hi : i + 1 < l.length), l[i] ≤ l[i + 1] := by
  rw [List.sortedLE_iff_isChain, List.isChain_iff_getElem]

/-- Lemma A.2 (support equality): `{ b | elmts(x)(b) ≠ 0 } = x.toFinset`. -/
theorem support_elmts_eq_toFinset {A : Type u} [DecidableEq A] (l : List A) :
    (elmts l).support = l.toFinset := by
  induction l with
  | nil => simp
  | cons a r ih =>
    ext b
    simp only [elmts_cons, Finsupp.mem_support_iff, Finsupp.add_apply, List.toFinset_cons,
      Finset.mem_insert, ← ih, ne_eq, Nat.add_eq_zero_iff, not_and_or, Finsupp.single_apply]
    by_cases hba : a = b
    · subst hba
      simp
    · simp [hba, eq_comm]

/-- Lemma A.2: for any list `x`, `min { b | elmts(x)(b) ≠ 0 } = min { a₀, ..., a_{n-1} }` in
`WithTop A` (handling both empty and nonempty lists without junk values). -/
theorem min_support_elmts_eq_toFinset_min {A : Type u} [LinearOrder A] (l : List A) :
    (elmts l).support.min = l.toFinset.min := by
  rw [support_elmts_eq_toFinset]

/-- Lemma A.2 (nonempty `min'` form): for any nonempty list `l`, the minimum element of the
support of `elmts l` equals the minimum element of `l.toFinset`. -/
theorem min'_support_elmts_eq_toFinset_min' {A : Type u} [LinearOrder A]
    (l : List A) (hl : l ≠ []) :
    (elmts l).support.min'
        (by
          rw [support_elmts_eq_toFinset]
          cases l with
          | nil => exact (hl rfl).elim
          | cons a r => exact ⟨a, by simp⟩) =
      l.toFinset.min'
        (by
          cases l with
          | nil => exact (hl rfl).elim
          | cons a r => exact ⟨a, by simp⟩) := by
  have hne₂ : l.toFinset.Nonempty := by
    cases l with
    | nil => exact (hl rfl).elim
    | cons a r => exact ⟨a, by simp⟩
  have hne₁ : (elmts l).support.Nonempty := by
    rw [support_elmts_eq_toFinset]
    exact hne₂
  have hsub : (⟨(elmts l).support, hne₁⟩ : { s : Finset A // s.Nonempty }) = ⟨l.toFinset, hne₂⟩ :=
    Subtype.ext (support_elmts_eq_toFinset l)
  exact congrArg (fun p : { s : Finset A // s.Nonempty } ↦ p.1.min' p.2) hsub

/-- Characterization of `(a : WithTop A) ≤ φ.support.min`: it holds iff `a ≤ b` for every `b`
with `φ b ≠ 0`. -/
theorem coe_le_min_support_iff {A : Type u} [LinearOrder A] (a : A) (φ : A →₀ ℕ) :
    (a : WithTop A) ≤ φ.support.min ↔ ∀ b, φ b ≠ 0 → a ≤ b := by
  rw [Finset.le_min_iff]
  constructor
  · intro h b hb
    exact WithTop.coe_le_coe.mp (h b (Finsupp.mem_support_iff.mpr hb))
  · intro h b hb
    exact WithTop.coe_le_coe.mpr (h b (Finsupp.mem_support_iff.mp hb))

/-- Specialization of `coe_le_min_support_iff` to `elmts l` via Lemma A.2. -/
theorem coe_le_min_support_elmts_iff {A : Type u} [LinearOrder A] (a : A) (l : List A) :
    (a : WithTop A) ≤ (elmts l).support.min ↔ ∀ b ∈ l, a ≤ b := by
  rw [min_support_elmts_eq_toFinset_min, Finset.le_min_iff]
  constructor
  · intro h b hb
    exact WithTop.coe_le_coe.mp (h b (List.mem_toFinset.mpr hb))
  · intro h b hb
    exact WithTop.coe_le_coe.mpr (h b (List.mem_toFinset.mp hb))

/-- The restricted product `A ×_≤ X = { (a, x) ∈ A × X | a ≤ min { b | f(x)(b) ≠ 0 } }`
(Section 6). Using `Finset.min : Finset A → WithTop A` faithfully represents `a ≤ min ∅` as
`a ≤ ⊤` (true) when `f(x) = 0`. -/
abbrev OrderedPair (A : Type u) [LinearOrder A] (X : Over (A →₀ ℕ)) : Type u :=
  { p : A × X.left // (p.1 : WithTop A) ≤ (X.hom p.2).support.min }

/-- The ordered-list endofunctor `Ô : Over (A →₀ ℕ) ⥤ Over (A →₀ ℕ)` in the slice category
`Set / M(A)` (Section 6). -/
@[expose]
noncomputable def slicedOrderedFunctor (A : Type u) [LinearOrder A] :
    Over (A →₀ ℕ) ⥤ Over (A →₀ ℕ) where
  obj X :=
    Over.mk (TypeCat.ofHom (fun x : PUnit.{u + 1} ⊕ OrderedPair A X ↦
      match x with
      | .inl _ => (0 : A →₀ ℕ)
      | .inr p => Finsupp.single p.val.1 1 + X.hom p.val.2))
  map {X Y} f :=
    Over.homMk
      (TypeCat.ofHom (fun x : PUnit.{u + 1} ⊕ OrderedPair A X ↦
        match x with
        | .inl u => .inl u
        | .inr p =>
          .inr ⟨(p.val.1, f.left p.val.2), by
            have hw : Y.hom (f.left p.val.2) = X.hom p.val.2 :=
              CategoryTheory.types_congr_hom f.w p.val.2
            rw [hw]
            exact p.property⟩))
      (by
        apply typeHom_ext
        intro x
        cases x with
        | inl u => rfl
        | inr p =>
          have hw : Y.hom (f.left p.val.2) = X.hom p.val.2 :=
            CategoryTheory.types_congr_hom f.w p.val.2
          exact congrArg (Finsupp.single p.val.1 1 + ·) hw)
  map_id X := by
    apply Over.OverMorphism.ext
    apply typeHom_ext
    intro x
    cases x <;> rfl
  map_comp f g := by
    apply Over.OverMorphism.ext
    apply typeHom_ext
    intro x
    cases x <;> rfl

/-- The slice map `elmts : OrderedList A → (A →₀ ℕ)` forgetting order. -/
noncomputable def orderedElmts {A : Type u} [Preorder A] (l : OrderedList A) : A →₀ ℕ :=
  elmts l.val

/-- The object `(A_≤^*, elmts)` in `Over (A →₀ ℕ)` (Section 6, Theorem 6.3). -/
@[expose]
noncomputable def slicedOrderedListObj (A : Type u) [Preorder A] : Over (A →₀ ℕ) :=
  Over.mk (TypeCat.ofHom (orderedElmts (A := A)))

/-- Destructor `in⁻¹ : OrderedList A → 1 + (A ×_≤ OrderedList A)`. -/
noncomputable def orderedListOut {A : Type u} [LinearOrder A] (l : OrderedList A) :
    PUnit.{u + 1} ⊕ OrderedPair A (slicedOrderedListObj A) :=
  match l with
  | ⟨[], _⟩ => .inl .unit
  | ⟨a :: r, h⟩ =>
    have hcons := List.sortedLE_cons.mp h
    .inr ⟨(a, ⟨r, hcons.2⟩), (coe_le_min_support_elmts_iff a r).mpr hcons.1⟩

/-- Constructor `in : 1 + (A ×_≤ OrderedList A) → OrderedList A`. -/
noncomputable def orderedListIn {A : Type u} [LinearOrder A] :
    PUnit.{u + 1} ⊕ OrderedPair A (slicedOrderedListObj A) → OrderedList A
  | .inl _ => ⟨[], List.sortedLE_nil⟩
  | .inr ⟨(a, r), ha⟩ =>
    ⟨a :: r.val, List.sortedLE_cons.mpr ⟨(coe_le_min_support_elmts_iff a r.val).mp ha, r.property⟩⟩

/-- `orderedListIn ∘ orderedListOut = id`. -/
theorem orderedListIn_out {A : Type u} [LinearOrder A] (l : OrderedList A) :
    orderedListIn (orderedListOut l) = l := by
  rcases l with ⟨l, h⟩
  cases l <;> rfl

/-- The structure morphism `in⁻¹ : (A_≤^*, elmts) ⟶ Ô(A_≤^*, elmts)` in `Over (A →₀ ℕ)`. -/
noncomputable def slicedOrderedListOut (A : Type u) [LinearOrder A] :
    slicedOrderedListObj A ⟶ (slicedOrderedFunctor A).obj (slicedOrderedListObj A) :=
  Over.homMk (TypeCat.ofHom orderedListOut) (by
    apply typeHom_ext
    intro l
    rcases l with ⟨l, h⟩
    cases l with
    | nil => exact elmts_nil.symm
    | cons a r => exact (elmts_cons a r).symm)

/-- The `Ô`-coalgebra `((A_≤^*, elmts), in⁻¹)` (Theorem 6.3). -/
@[expose]
noncomputable def slicedOrderedListCoalg (A : Type u) [LinearOrder A] :
    Endofunctor.Coalgebra (slicedOrderedFunctor A) where
  V := slicedOrderedListObj A
  str := slicedOrderedListOut A

private theorem slicedOrderedCoalg_w_inl {A : Type u} [LinearOrder A]
    (C : Endofunctor.Coalgebra (slicedOrderedFunctor A)) {s : C.V.left} {u : PUnit.{u + 1}}
    (hcs : C.str.left s = .inl u) : (0 : A →₀ ℕ) = C.V.hom s := by
  have hw := CategoryTheory.types_congr_hom C.str.w s
  rw [CategoryTheory.types_comp_apply, hcs] at hw
  exact hw

private theorem slicedOrderedCoalg_w_inr {A : Type u} [LinearOrder A]
    (C : Endofunctor.Coalgebra (slicedOrderedFunctor A)) {s : C.V.left}
    {p : OrderedPair A C.V} (hcs : C.str.left s = .inr p) :
    Finsupp.single p.val.1 1 + C.V.hom p.val.2 = C.V.hom s := by
  have hw := CategoryTheory.types_congr_hom C.str.w s
  rw [CategoryTheory.types_comp_apply, hcs] at hw
  exact hw

private noncomputable def unfoldSlicedOrderedFiber {A : Type u} [LinearOrder A]
    (C : Endofunctor.Coalgebra (slicedOrderedFunctor A)) :
    (φ : A →₀ ℕ) → { s : C.V.left // C.V.hom s = φ } →
      { l : OrderedList A // orderedElmts l = φ } :=
  wf_finsuppLengthLt.fix fun φ ih s ↦
    match hcs : C.str.left s.val with
    | .inl _ =>
      have hφ : 0 = φ := (slicedOrderedCoalg_w_inl C hcs).trans s.property
      ⟨⟨[], List.sortedLE_nil⟩, by simp [orderedElmts, hφ]⟩
    | .inr p =>
      let a := p.val.1
      let s' := p.val.2
      have hφ : Finsupp.single a 1 + C.V.hom s' = φ :=
        (slicedOrderedCoalg_w_inr C hcs).trans s.property
      have hlt : finsuppLengthLt (C.V.hom s') φ := by
        rw [← hφ]
        exact finsuppLength_lt_single_add a (C.V.hom s')
      let tl := ih (C.V.hom s') hlt ⟨s', rfl⟩
      have htl : elmts tl.val.val = C.V.hom s' := tl.property
      have ha' : (a : WithTop A) ≤ (elmts tl.val.val).support.min := by
        rw [htl]
        exact p.property
      have hsorted : (a :: tl.val.val).SortedLE :=
        List.sortedLE_cons.mpr ⟨(coe_le_min_support_elmts_iff a tl.val.val).mp ha',
          tl.val.property⟩
      ⟨⟨a :: tl.val.val, hsorted⟩, by
        change elmts (a :: tl.val.val) = φ
        rw [elmts_cons, htl, hφ]⟩

private noncomputable def unfoldSlicedOrderedFun {A : Type u} [LinearOrder A]
    (C : Endofunctor.Coalgebra (slicedOrderedFunctor A)) (s : C.V.left) : OrderedList A :=
  (unfoldSlicedOrderedFiber C (C.V.hom s) ⟨s, rfl⟩).val

private theorem unfoldSlicedOrderedFun_elmts {A : Type u} [LinearOrder A]
    (C : Endofunctor.Coalgebra (slicedOrderedFunctor A)) (s : C.V.left) :
    orderedElmts (unfoldSlicedOrderedFun C s) = C.V.hom s :=
  (unfoldSlicedOrderedFiber C (C.V.hom s) ⟨s, rfl⟩).property

private noncomputable def mapOrderedStep {A : Type u} [LinearOrder A]
    (C : Endofunctor.Coalgebra (slicedOrderedFunctor A))
    (f : C.V.left → OrderedList A) (hf : ∀ s, orderedElmts (f s) = C.V.hom s)
    (x : PUnit.{u + 1} ⊕ OrderedPair A C.V) :
    PUnit.{u + 1} ⊕ OrderedPair A (slicedOrderedListObj A) :=
  match x with
  | .inl u => .inl u
  | .inr p =>
    .inr ⟨(p.val.1, f p.val.2), by
      change (p.val.1 : WithTop A) ≤ (orderedElmts (f p.val.2)).support.min
      rw [hf]
      exact p.property⟩

private theorem unfoldSlicedOrderedFun_eq {A : Type u} [LinearOrder A]
    (C : Endofunctor.Coalgebra (slicedOrderedFunctor A)) (s : C.V.left) :
    orderedListOut (unfoldSlicedOrderedFun C s) =
      mapOrderedStep C (unfoldSlicedOrderedFun C) (unfoldSlicedOrderedFun_elmts C)
        (C.str.left s) := by
  unfold unfoldSlicedOrderedFun unfoldSlicedOrderedFiber
  rw [WellFounded.fix_eq]
  split
  · next u hcs =>
    cases u
    exact (congrArg (mapOrderedStep C (unfoldSlicedOrderedFun C)
      (unfoldSlicedOrderedFun_elmts C)) hcs).symm
  · next p hcs =>
    exact (congrArg (mapOrderedStep C (unfoldSlicedOrderedFun C)
      (unfoldSlicedOrderedFun_elmts C)) hcs).symm

/-- Theorem 6.3: `((A_≤^*, elmts), in⁻¹)` is the final `slicedOrderedFunctor A`-coalgebra. -/
noncomputable def isTerminal_slicedOrderedListCoalg (A : Type u) [LinearOrder A] :
    Limits.IsTerminal (slicedOrderedListCoalg A) :=
  Limits.IsTerminal.ofUniqueHom
    (fun C ↦
      { f := Over.homMk (TypeCat.ofHom (unfoldSlicedOrderedFun C)) (by
          apply typeHom_ext
          intro s
          exact unfoldSlicedOrderedFun_elmts C s)
        h := by
          apply Over.OverMorphism.ext
          apply typeHom_ext
          intro s
          rw [Over.comp_left, Over.comp_left, CategoryTheory.types_comp_apply,
            CategoryTheory.types_comp_apply]
          let f : C.V ⟶ slicedOrderedListObj A :=
            Over.homMk (TypeCat.ofHom (unfoldSlicedOrderedFun C)) (by
              apply typeHom_ext
              intro x
              exact unfoldSlicedOrderedFun_elmts C x)
          change ((slicedOrderedFunctor A).map f).left (C.str.left s) =
            orderedListOut (unfoldSlicedOrderedFun C s)
          rw [unfoldSlicedOrderedFun_eq C s]
          cases C.str.left s <;> rfl })
    (fun C m ↦ by
      apply Endofunctor.Coalgebra.ext
      apply Over.OverMorphism.ext
      apply typeHom_ext
      intro s
      have hmain : ∀ (φ : A →₀ ℕ) (s : C.V.left), C.V.hom s = φ →
          m.f.left s = unfoldSlicedOrderedFun C s := by
        intro φ
        refine WellFounded.induction wf_finsuppLengthLt φ
          (C := fun φ ↦ ∀ s : C.V.left, C.V.hom s = φ →
            m.f.left s = unfoldSlicedOrderedFun C s)
          fun φ ih s hs ↦ ?_
        have hm := CategoryTheory.types_congr_hom (congrArg Over.Hom.left m.h) s
        rw [Over.comp_left, Over.comp_left, CategoryTheory.types_comp_apply,
          CategoryTheory.types_comp_apply] at hm
        have hmw : ∀ x : C.V.left, orderedElmts (m.f.left x) = C.V.hom x :=
          fun x ↦ CategoryTheory.types_congr_hom m.f.w x
        have hm' : mapOrderedStep C m.f.left hmw (C.str.left s) =
            orderedListOut (m.f.left s) := by
          refine Eq.trans ?_ hm
          cases C.str.left s <;> rfl
        have hord : ∀ l₁ l₂ : OrderedList A, orderedListOut l₁ = orderedListOut l₂ → l₁ = l₂ := by
          intro l₁ l₂ h
          rw [← orderedListIn_out l₁, ← orderedListIn_out l₂, h]
        apply hord
        rw [unfoldSlicedOrderedFun_eq C s, ← hm']
        cases hcs : C.str.left s with
        | inl u => rfl
        | inr p =>
          have hφ : Finsupp.single p.val.1 1 + C.V.hom p.val.2 = φ :=
            (slicedOrderedCoalg_w_inr C hcs).trans hs
          have hlt : finsuppLengthLt (C.V.hom p.val.2) φ := by
            rw [← hφ]
            exact finsuppLength_lt_single_add p.val.1 (C.V.hom p.val.2)
          have ihs := ih (C.V.hom p.val.2) hlt p.val.2 rfl
          exact congrArg Sum.inr (Subtype.ext (Prod.ext rfl ihs))
      exact hmain (C.V.hom s) s rfl)

/-- Any morphism `(List A, elmts) ⟶ (OrderedList A, elmts)` in the slice category `Over (A →₀ ℕ)`
is an intrinsically correct sorting function (Section 6). -/
theorem slice_sort_correct {A : Type u} [Preorder A]
    (s : slicedListObj A ⟶ slicedOrderedListObj A) (l : List A) :
    (s.left l).val.SortedLE ∧ (s.left l).val.Perm l := by
  refine ⟨(s.left l).property, ?_⟩
  have hw : elmts (s.left l).val = elmts l := CategoryTheory.types_congr_hom s.w l
  exact elmts_eq_iff_perm.mp hw

/-- Lift any multiset-indexed sorting algorithm `alg : ∀ {g}, EIList g → OEIList g` (such as
`insertSort`, `selectSort`, `treeSort`, `quickSort`, or `heapSort`) to a morphism
`(List A, elmts) ⟶ (OrderedList A, elmts)` in `Over (A →₀ ℕ)` (Section 6). -/
noncomputable def sliceSortOfIndexed {A : Type u} [Preorder A]
    (alg : ∀ {g : Multiset A}, EIList g → OEIList g) :
    slicedListObj A ⟶ slicedOrderedListObj A :=
  Over.homMk
    (TypeCat.ofHom fun l : List A ↦
      ⟨(alg (EIList.ofList l)).toList, (alg (EIList.ofList l)).toList_sorted⟩)
    (by
      apply typeHom_ext
      intro (l : List A)
      have hperm : (alg (EIList.ofList l)).toList.Perm l := by
        have h := (sort_toList_perm alg (EIList.ofList l)).2
        rw [EIList.ofList_toList] at h
        exact h
      exact elmts_eq_iff_perm.mpr hperm)

/-- On a linearly ordered type, there is a unique morphism
`(List A, elmts) ⟶ (OrderedList A, elmts)` in `Over (A →₀ ℕ)`. -/
theorem sliceSort_unique {A : Type u} [LinearOrder A]
    (s₁ s₂ : slicedListObj A ⟶ slicedOrderedListObj A) : s₁ = s₂ := by
  apply Over.OverMorphism.ext
  apply typeHom_ext
  intro l
  apply Subtype.ext
  have h1 := slice_sort_correct s₁ l
  have h2 := slice_sort_correct s₂ l
  exact (h1.2.trans h2.2.symm).eq_of_pairwise'
    (List.sortedLE_iff_pairwise.mp h1.1)
    (List.sortedLE_iff_pairwise.mp h2.1)

/-- Concrete non-vacuity witness on `ℤ` (including negative values and duplicates): applying
the slice-category sorting morphism induced by `insertSort` to `[-2, 5, -7, 0, -2]` yields
`[-7, -2, -2, 0, 5]`. -/
theorem sliceSort_int_witness :
    ((sliceSortOfIndexed (A := ℤ) insertSort).left [-2, 5, -7, 0, -2]).val =
      [-7, -2, -2, 0, 5] := by
  change (insertSort (EIList.ofList ([-2, 5, -7, 0, -2] : List ℤ))).toList = [-7, -2, -2, 0, 5]
  rw [insertSort_toList_eq_insertionSort]
  simp [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_cons,
    List.orderedInsert_nil]

end SlicedOrderedListSemantics

end Papers.arxiv_2412_08362

end
