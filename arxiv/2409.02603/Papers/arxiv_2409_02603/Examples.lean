module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Damato, Thorsten Altenkirch, Axel
   Ljungström, "Formalising Inductive and Coinductive Containers", arXiv:2409.02603 (v1),
   https://arxiv.org/abs/2409.02603. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02603.Background
public import Papers.arxiv_2409_02603.Containers
public import Papers.arxiv_2409_02603.FixedPointPos
public import Papers.arxiv_2409_02603.LeastFixedPoint
public import Papers.arxiv_2409_02603.GreatestFixedPoint

/-!
# Concrete Container Examples: Lists, Colists (`Cofin`), and Binary Trees

This module formalizes the concrete examples from Sections 2.3 and 4 of *Formalising Inductive
and Coinductive Containers* (`arXiv:2409.02603v1`), together with concrete non-vacuity
instantiations of the initial-algebra and terminal-coalgebra theorems:

- Concrete representation of the character list `['r', 'e', 'd']` in `listPFunctor.Obj Char`
  (Section 2.3).
- The list signature functor `listSigFunctor X` (`PUnit ⊕ (X × -)`), its natural isomorphism with
  `splitFunctor` on `(listParamPos0, listParamPos1)`, identification of the `W`-type initial
  algebra carrier `(posContainer _ (wAlg _ listParamPos1)).Obj (fun _ => X)` with
  `listPFunctor.Obj X` and `List X`, and concrete initiality of `List X`
  (`sections/fixedpoints.tex`).
- The inductive family `Cofin : ℕ∞ → Type` of finite and countably infinite position sets over
  conatural numbers `ℕ∞`, its equivalences `Cofin (n : ℕ∞) ≃ Fin n`, `Cofin ⊤ ≃ ℕ`, and
  `Cofin x ≃ { k : ℕ // (k : ℕ∞) < x }`, identification of
  `(posContainer _ (mAlg _ listParamPos1)).Obj (fun _ => X)` with the colist container
  `Σ x : ℕ∞, Cofin x → X`, and concrete terminality (`sections/fixedpoints.tex`).
- Non-vacuity instantiation of `leastFp_isInitialAlg` and `greatestFp_isTerminalCoalg` on a
  multi-parameter (`I = Bool`) labelled binary tree container.

## Main declarations

- `Papers.arxiv_2409_02603.redListContainer`: `listPFunctor.Obj Char` encoding `['r', 'e', 'd']`.
- `Papers.arxiv_2409_02603.listSigFunctor`,
  `Papers.arxiv_2409_02603.listSigFunctorIsoSplit`: list signature functor isomorphism.
- `Papers.arxiv_2409_02603.leastFpListEquivListPFunctor`,
  `Papers.arxiv_2409_02603.leastFpListEquivList`: concrete `List` fixed-point identification.
- `Papers.arxiv_2409_02603.Cofin`, `Papers.arxiv_2409_02603.cofinEquivSubtype`,
  `Papers.arxiv_2409_02603.cofinNatCastEquiv`, `Papers.arxiv_2409_02603.cofinTopEquiv`:
  inductive family of finite and countably infinite sets over `ℕ∞`.
- `Papers.arxiv_2409_02603.posMListEquivCofin`,
  `Papers.arxiv_2409_02603.greatestFpColistEquiv`: concrete colist container identification.

## Source correspondence

- `sections/background.tex` (line 256): `redListContainer`, `listPFunctorEquivList_red`.
- `sections/fixedpoints.tex` (lines 268–271): `listSigFunctor`, `listSigFunctorIsoSplit`,
  `leastFpListEquivListPFunctor`, `leastFpListEquivList`, `Cofin`, `cofinEquivSubtype`,
  `posMListEquivCofin`, `greatestFpColistEquiv`, `listLeastFp_isInitialAlg`,
  `colistGreatestFp_isTerminalCoalg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_02603

open CategoryTheory CategoryTheory.Limits

universe uX uY

section ConcreteRedList

/-- Concrete `listPFunctor.Obj Char` encoding of the three-character list `['r', 'e', 'd']`. -/
@[expose] def redListContainer : listPFunctor.Obj Char :=
  let n : ℕ := 3
  PFunctor.Obj.mk (P := listPFunctor) n fun i : Fin n =>
    match i.val with
    | 0 => 'r'
    | 1 => 'e'
    | _ => 'd'

/-- `listPFunctorEquivList Char` decodes `redListContainer` to `['r', 'e', 'd']`. -/
theorem listPFunctorEquivList_red :
    listPFunctorEquivList Char redListContainer = ['r', 'e', 'd'] :=
  rfl

/-- `listToListPFunctor` encodes `['r', 'e', 'd']` as `redListContainer`. -/
theorem listToListPFunctor_red :
    listToListPFunctor ['r', 'e', 'd'] = redListContainer := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · rfl
  · rfl
  · rfl
  · change k + 3 < 3 at hk
    exact False.elim (by omega)

end ConcreteRedList

section ListContainerExample

/-- Endofunctor `Y ↦ PUnit.{uX + 1} ⊕ (X × Y)` on `Type uX`, representing the signature functor
of `List X` and `Colist X`. -/
@[expose] def listSigFunctor (X : Type uX) : Type uX ⥤ Type uX where
  obj Y := PUnit.{uX + 1} ⊕ (X × Y)
  map g := ↾(Sum.map id (Prod.map id g))
  map_id _ := by
    ext x
    rcases x with u | ⟨a, y⟩ <;> rfl
  map_comp _ _ := by
    ext x
    rcases x with u | ⟨a, y⟩ <;> rfl

/-- Object action of `listSigFunctor X`. -/
lemma listSigFunctor_obj (X Y : Type uX) :
    (listSigFunctor X).obj Y = (PUnit.{uX + 1} ⊕ (X × Y)) :=
  rfl

@[simp]
lemma listSigFunctor_map_inl (X : Type uX) {Y₁ Y₂ : Type uX} (g : Y₁ ⟶ Y₂)
    (u : PUnit.{uX + 1}) :
    (listSigFunctor X).map g (Sum.inl u) = Sum.inl u :=
  rfl

@[simp]
lemma listSigFunctor_map_inr (X : Type uX) {Y₁ Y₂ : Type uX} (g : Y₁ ⟶ Y₂)
    (a : X) (y : Y₁) :
    (listSigFunctor X).map g (Sum.inr (a, y)) = Sum.inr (a, g y) :=
  rfl

/-- Componentwise equivalence between `(listSigFunctor X).obj Y` and the split container functor
`SplitObj (fun _ : PUnit => listParamPos0.{0, 0}) listParamPos1.{0, 0} (fun _ => X) Y`. -/
def listSigObjEquivSplit (X : Type uX) (Y : Type uY) :
    (PUnit.{uX + 1} ⊕ (X × Y)) ≃
      SplitObj (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0}) listParamPos1.{0, 0}
        (fun _ => X) Y :=
  (Equiv.sumCongr (Equiv.punitEquivPUnit.{uX + 1, 1}) (Equiv.refl (X × Y))).trans
    (listSplitEquiv.{uX, uY, 0, 0, 0} X Y)

/-- Natural isomorphism between `listSigFunctor X` and `splitFunctor` on the list container
`(listParamPos0, listParamPos1)`. -/
def listSigFunctorIsoSplit (X : Type uX) :
    listSigFunctor X ≅
      splitFunctor (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0}) listParamPos1.{0, 0}
        (fun _ => X) :=
  NatIso.ofComponents
    (fun Y => (listSigObjEquivSplit X Y).toIso)
    (fun {Y₁ Y₂} _ => by
      ext z
      rcases z with u | ⟨a, y⟩
      · change
          (⟨Sum.inl PUnit.unit,
              (fun _ p => PEmpty.elim p, PEmpty.elim)⟩ :
            SplitObj (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0}) listParamPos1.{0, 0}
              (fun _ => X) Y₂) =
          ⟨Sum.inl PUnit.unit, (fun _ p => PEmpty.elim p, _ ∘ PEmpty.elim)⟩
        refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
        funext p
        exact PEmpty.elim p
      · rfl)

/-- Position bijection between `natPFunctor.B` and `listParamPos1.{0, 0}`. -/
@[expose] def natBEquivListParamPos1 (s : PUnit.{1} ⊕ PUnit.{1}) :
    natPFunctor.B s ≃ listParamPos1.{0, 0} s :=
  match s with
  | Sum.inl _ => Equiv.refl PEmpty
  | Sum.inr _ => Equiv.refl PUnit

/-- Convert a well-founded tree in `(PFunctor.mk (PUnit ⊕ PUnit) listParamPos1).W` to `ℕ`. -/
@[expose] def wListToNat : (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).W → ℕ
  | ⟨Sum.inl _, _⟩ => 0
  | ⟨Sum.inr _, f⟩ => wListToNat (f PUnit.unit) + 1

/-- Convert a natural number `n : ℕ` into `(PFunctor.mk (PUnit ⊕ PUnit) listParamPos1).W`. -/
@[expose] def natToWList : ℕ → (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).W
  | 0 => WType.mk (Sum.inl PUnit.unit) PEmpty.elim
  | n + 1 => WType.mk (Sum.inr PUnit.unit) (fun _ => natToWList n)

@[simp]
theorem wListToNat_natToWList (n : ℕ) : wListToNat (natToWList n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [natToWList, wListToNat] using ih

@[simp]
theorem natToWList_wListToNat
    (w : (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).W) :
    natToWList (wListToNat w) = w := by
  induction w with
  | mk s f ih =>
    rcases s with ⟨⟩ | ⟨⟩
    · simp only [wListToNat, natToWList]
      congr 1
      funext p
      exact PEmpty.elim p
    · simp only [wListToNat, natToWList]
      congr 1
      funext u
      cases u
      exact ih PUnit.unit

/-- Equivalence `(PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).W ≃ ℕ`. -/
def wListEquivNat : (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).W ≃ ℕ where
  toFun := wListToNat
  invFun := natToWList
  left_inv := natToWList_wListToNat
  right_inv := wListToNat_natToWList

private def posWListToFin :
    ∀ w : (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).W,
      Pos (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
          (wAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) PUnit.unit w →
        Fin (wListToNat w)
  | WType.mk (Sum.inl _) _, .here p => PEmpty.elim p
  | WType.mk (Sum.inl _) _, .child q _ => PEmpty.elim q
  | WType.mk (Sum.inr _) _, .here _ => ⟨0, Nat.succ_pos _⟩
  | WType.mk (Sum.inr _) f, .child PUnit.unit p =>
      (posWListToFin (f PUnit.unit) p).succ

private def finToPosWList :
    ∀ w : (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).W,
      Fin (wListToNat w) →
        Pos (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
          (wAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) PUnit.unit w
  | WType.mk (Sum.inl _) _, i => Fin.elim0 i
  | WType.mk (Sum.inr PUnit.unit) f, ⟨0, _⟩ =>
      Pos.here (P := fun _ => listParamPos0.{0, 0})
        (ϕ := wAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})
        (c := (WType.mk (Sum.inr PUnit.unit) f :
          (wAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).carrier)) PUnit.unit
  | WType.mk (Sum.inr PUnit.unit) f, ⟨k + 1, hk⟩ =>
      Pos.child (P := fun _ => listParamPos0.{0, 0})
        (ϕ := wAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})
        (c := (WType.mk (Sum.inr PUnit.unit) f :
          (wAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).carrier)) PUnit.unit
        (finToPosWList (f PUnit.unit) ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

private theorem finToPosWList_posWListToFin :
    ∀ (w : (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).W)
      (p : Pos (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
        (wAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) PUnit.unit w),
      finToPosWList w (posWListToFin w p) = p
  | WType.mk (Sum.inl PUnit.unit) _, .here p => PEmpty.elim p
  | WType.mk (Sum.inl PUnit.unit) _, .child q _ => PEmpty.elim q
  | WType.mk (Sum.inr PUnit.unit) _, .here PUnit.unit => rfl
  | WType.mk (Sum.inr PUnit.unit) f, .child PUnit.unit p =>
      congrArg
        (Pos.child (P := fun _ => listParamPos0.{0, 0})
          (ϕ := wAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})
          (c := (WType.mk (Sum.inr PUnit.unit) f :
            (wAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).carrier)) PUnit.unit)
        (finToPosWList_posWListToFin (f PUnit.unit) p)

private theorem posWListToFin_finToPosWList :
    ∀ (w : (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).W)
      (i : Fin (wListToNat w)),
      posWListToFin w (finToPosWList w i) = i
  | WType.mk (Sum.inl PUnit.unit) _, i => Fin.elim0 i
  | WType.mk (Sum.inr PUnit.unit) _, ⟨0, _⟩ => rfl
  | WType.mk (Sum.inr PUnit.unit) f, ⟨k + 1, hk⟩ =>
      congrArg Fin.succ
        (posWListToFin_finToPosWList (f PUnit.unit) ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

/-- Equivalence between `Pos` on the list `W`-algebra and `Fin (wListEquivNat w)`. -/
def posWListEquivFin (w : (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).W) :
    Pos (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
        (wAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) PUnit.unit w ≃
      Fin (wListEquivNat w) where
  toFun := posWListToFin w
  invFun := finToPosWList w
  left_inv := finToPosWList_posWListToFin w
  right_inv := posWListToFin_finToPosWList w

private lemma sigma_obj_ext {A : Type*} {B : A → Type*} {X : Type uX} {a₁ a₂ : A} (ha : a₁ = a₂)
    {k₁ : B a₁ → X} {k₂ : B a₂ → X} (hk : ∀ b : B a₂, k₁ (ha.symm ▸ b) = k₂ b) :
    (⟨a₁, k₁⟩ : Σ a : A, B a → X) = ⟨a₂, k₂⟩ := by
  subst ha
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext b
  exact hk b

private lemma sigma_punit_obj_ext {A : Type*} {B : PUnit.{1} → A → Type*} {X : Type uX}
    {a₁ a₂ : A} (ha : a₁ = a₂) {k₁ : ∀ i : PUnit.{1}, B i a₁ → X}
    {k₂ : ∀ i : PUnit.{1}, B i a₂ → X}
    (hk : ∀ b : B PUnit.unit a₂, k₁ PUnit.unit (ha.symm ▸ b) = k₂ PUnit.unit b) :
    (⟨a₁, k₁⟩ : Σ a : A, ∀ i : PUnit.{1}, B i a → X) = ⟨a₂, k₂⟩ := by
  subst ha
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i b
  cases i
  exact hk b

private lemma fin_cast_posWListEquivFin_eq
    {w₁ w₂ : (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).W}
    (hw : w₁ = w₂) (hfin : wListEquivNat w₁ = wListEquivNat w₂)
    (p₁ : Pos (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
      (wAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) PUnit.unit w₁)
    (p₂ : Pos (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
      (wAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) PUnit.unit w₂)
    (hp : hw ▸ p₁ = p₂) :
    Fin.cast hfin (posWListEquivFin w₁ p₁) = posWListEquivFin w₂ p₂ := by
  subst hw
  subst hp
  rfl

/-- Carrier equivalence identifying the least fixed point of the list container with
`listPFunctor.Obj X` (`Σ n : ℕ, Fin n → X`). -/
def leastFpListEquivListPFunctor (X : Type uX) :
    (posContainer (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
        (wAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})).Obj (fun _ => X) ≃
      listPFunctor.Obj X where
  toFun z := ⟨wListEquivNat z.1, fun i => z.2 PUnit.unit ((posWListEquivFin z.1).symm i)⟩
  invFun z := ⟨wListEquivNat.symm z.1, fun _ p =>
    z.2 (Fin.cast (wListEquivNat.apply_symm_apply z.1)
      (posWListEquivFin (wListEquivNat.symm z.1) p))⟩
  left_inv z := by
    rcases z with ⟨w, k⟩
    dsimp only
    refine sigma_punit_obj_ext (wListEquivNat.symm_apply_apply w) (fun p => ?_)
    have heq := fin_cast_posWListEquivFin_eq (wListEquivNat.symm_apply_apply w)
      (wListEquivNat.apply_symm_apply (wListEquivNat w))
      ((wListEquivNat.symm_apply_apply w).symm ▸ p) p (by
        have h : ∀ {α : Type _} {P : α → Type _} {a b : α} (e : a = b) (x : P b),
            e ▸ (e.symm ▸ x) = x := by
          intro _ _ _ _ e x
          subst e
          rfl
        exact h _ _)
    refine congrArg (k PUnit.unit) ?_
    exact (Equiv.symm_apply_eq _).mpr heq
  right_inv z := by
    rcases z with ⟨n, f⟩
    dsimp only
    refine sigma_obj_ext (wListEquivNat.apply_symm_apply n) (fun i => ?_)
    have heq :
        Fin.cast (wListEquivNat.apply_symm_apply n)
          (posWListEquivFin (wListEquivNat.symm n)
            ((posWListEquivFin (wListEquivNat.symm n)).symm
              ((wListEquivNat.apply_symm_apply n).symm ▸ i))) = i := by
      rw [(posWListEquivFin (wListEquivNat.symm n)).apply_symm_apply]
      have hfin : ∀ {a b : ℕ} (e : a = b) (j : Fin b), Fin.cast e (e.symm ▸ j) = j := by
        intro a b e j
        subst e
        rfl
      exact hfin _ i
    exact congrArg (f : Fin n → X) heq

/-- Carrier equivalence identifying `(posContainer _ (wAlg _ listParamPos1)).Obj (fun _ => X)`
with `List X`. -/
def leastFpListEquivList (X : Type uX) :
    (posContainer (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
        (wAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})).Obj (fun _ => X) ≃
      List X :=
  (leastFpListEquivListPFunctor X).trans (listPFunctorEquivList X)

/-- Concrete initial-algebra theorem instantiated at the list container. -/
theorem listLeastFp_isInitialAlg (X : Type uX) :
    IsInitialPFunctorAlg.{uX, 0, uX, uY}
      (leastFpAlg (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0}) listParamPos1.{0, 0}
        (fun _ => X)) :=
  leastFp_isInitialAlg (fun _ => listParamPos0.{0, 0}) listParamPos1.{0, 0} (fun _ => X)

/-- Concrete categorical initial algebra instantiated at the list container. -/
def listLeastFp_isInitial (X : Type uX) :
    IsInitial
      (leastFpEndofunctorAlg (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
        listParamPos1.{0, 0} (fun _ => X)) :=
  leastFp_isInitial (fun _ => listParamPos0.{0, 0}) listParamPos1.{0, 0} (fun _ => X)

/-- Canonical `listSigFunctor X`-algebra on `List X` given by `[]` and `::`. -/
@[expose] def listEndofunctorAlg (X : Type uX) : Endofunctor.Algebra (listSigFunctor X) where
  a := List X
  str := ↾fun
    | Sum.inl _ => []
    | Sum.inr (a, xs) => a :: xs

/-- Direct proof that `listEndofunctorAlg X` is an initial `listSigFunctor X`-algebra. -/
def listEndofunctorAlg_isInitial (X : Type uX) : IsInitial (listEndofunctorAlg X) :=
  IsInitial.ofUniqueHom
    (fun B =>
      { f := ↾fun xs => List.rec (B.str (Sum.inl PUnit.unit))
          (fun a _ ih => B.str (Sum.inr (a, ih))) xs
        h := by
          ext z
          rcases z with u | ⟨a, xs⟩
          · cases u
            rfl
          · rfl })
    (fun B m => by
      ext xs
      induction xs with
      | nil =>
        have hm := congrArg (fun k => k (Sum.inl PUnit.unit)) m.h
        exact hm.symm
      | cons a xs ih =>
        have hm : B.str (Sum.inr (a, m.f xs)) = m.f (a :: xs) :=
          congrArg (fun k => k (Sum.inr (a, xs))) m.h
        change m.f (a :: xs) = B.str (Sum.inr (a, _))
        rw [← hm]
        exact congrArg (fun r => B.str (Sum.inr (a, r))) ih)

end ListContainerExample

section ColistContainerExample

local instance instSubsingletonListPos0 (s : PUnit.{1} ⊕ PUnit.{1}) :
    Subsingleton (listParamPos0.{0, 0} s) := by
  rcases s with ⟨⟩ | ⟨⟩
  · change Subsingleton PEmpty
    infer_instance
  · change Subsingleton PUnit.{1}
    infer_instance

local instance instSubsingletonListPos1 (s : PUnit.{1} ⊕ PUnit.{1}) :
    Subsingleton (listParamPos1.{0, 0} s) := by
  rcases s with ⟨⟩ | ⟨⟩
  · change Subsingleton PEmpty
    infer_instance
  · change Subsingleton PUnit.{1}
    infer_instance

/-- Inductive family `Cofin : ℕ∞ → Type` of finite and countably infinite position sets over
conatural numbers `ℕ∞`. -/
inductive Cofin : ℕ∞ → Type where
  /-- Zero position in any nonzero conatural `x`. -/
  | fzero {x : ℕ∞} : x ≠ 0 → Cofin x
  /-- Successor position lifted along `enatPred x = some y`. -/
  | fsucc {x y : ℕ∞} : enatPred x = some y → Cofin y → Cofin x

/-- Map an element of `Cofin x` to its natural number index. -/
@[expose] def Cofin.toNat : ∀ {x : ℕ∞}, Cofin x → ℕ
  | _, .fzero _ => 0
  | _, .fsucc _ c => c.toNat + 1

private theorem enatPred_eq_some_iff {x y : ℕ∞} :
    enatPred x = some y ↔
      x ≠ 0 ∧ ((x = ⊤ ∧ y = ⊤) ∨ (∃ n : ℕ, x = ((n + 1 : ℕ) : ℕ∞) ∧ y = n)) := by
  constructor
  · intro h
    by_cases hx0 : x = 0
    · simp [hx0] at h
    · refine ⟨hx0, ?_⟩
      by_cases hxtop : x = ⊤
      · simp [hxtop] at h
        exact Or.inl ⟨hxtop, h.symm⟩
      · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hxtop
        cases k with
        | zero => exact False.elim (hx0 rfl)
        | succ n =>
          simp only [enatPred_succ, Option.some.injEq] at h
          exact Or.inr ⟨n, rfl, h.symm⟩
  · rintro ⟨_, hcase⟩
    rcases hcase with ⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩
    · exact enatPred_top
    · exact enatPred_succ n

/-- Every `c : Cofin x` satisfies `(c.toNat : ℕ∞) < x`. -/
theorem Cofin.toNat_lt {x : ℕ∞} (c : Cofin x) : (c.toNat : ℕ∞) < x := by
  induction c with
  | @fzero x hx0 => exact bot_lt_iff_ne_bot.mpr hx0
  | @fsucc x y hpred c ih =>
    obtain ⟨_, hcase⟩ := enatPred_eq_some_iff.mp hpred
    rcases hcase with ⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩
    · exact ENat.natCast_lt_top (c.toNat + 1)
    · have hc' : c.toNat < n := ENat.natCast_lt_natCast.mp ih
      exact ENat.natCast_lt_natCast.mpr (Nat.succ_lt_succ hc')

private theorem enat_not_lt_zero (k : ℕ∞) : ¬ k < 0 :=
  not_lt.mpr (bot_le : (0 : ℕ∞) ≤ k)

private def natLtToCofin : ∀ (k : ℕ) {x : ℕ∞}, (k : ℕ∞) < x → Cofin x
  | 0, _, hx => Cofin.fzero (ne_of_gt hx)
  | k + 1, x, hx =>
    if hxtop : x = ⊤ then
      Cofin.fsucc (hxtop ▸ enatPred_top) (natLtToCofin k (hxtop ▸ ENat.natCast_lt_top k))
    else
      match hxpred : enatPred x with
      | none => False.elim (by
        have hx0 : x = 0 := by
          by_contra hxne
          obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hxtop
          cases m with
          | zero => exact hxne hm.symm
          | succ m =>
            rw [← hm, enatPred_succ] at hxpred
            cases hxpred
        subst hx0
        exact enat_not_lt_zero _ hx)
      | some y =>
        Cofin.fsucc hxpred (natLtToCofin k (by
          obtain ⟨_, hcase⟩ := enatPred_eq_some_iff.mp hxpred
          rcases hcase with ⟨rfl, _⟩ | ⟨n, rfl, rfl⟩
          · exact False.elim (hxtop rfl)
          · have hk : k + 1 < n + 1 := ENat.natCast_lt_natCast.mp hx
            exact ENat.natCast_lt_natCast.mpr (Nat.lt_of_succ_lt_succ hk)))

private theorem toNat_natLtToCofin :
    ∀ (k : ℕ) {x : ℕ∞} (hk : (k : ℕ∞) < x), (natLtToCofin k hk).toNat = k
  | 0, _, _ => rfl
  | k + 1, x, hx => by
    dsimp only [natLtToCofin]
    split_ifs with hxtop
    · exact congrArg Nat.succ (toNat_natLtToCofin k _)
    · split
      · contradiction
      · exact congrArg Nat.succ (toNat_natLtToCofin k _)

private lemma cofin_fsucc_cast_eq {x y z : ℕ∞} (hp₁ : enatPred x = some y)
    (hp₂ : enatPred x = some z) (e : y = z) {c₁ : Cofin y} {c₂ : Cofin z}
    (hc : e ▸ c₁ = c₂) :
    Cofin.fsucc hp₁ c₁ = Cofin.fsucc hp₂ c₂ := by
  subst e
  subst hc
  rfl

private theorem natLtToCofin_toNat_aux {x : ℕ∞} (c : Cofin x) :
    ∀ (h : (c.toNat : ℕ∞) < x), natLtToCofin c.toNat h = c := by
  induction c with
  | @fzero x hx0 =>
    intro _
    rfl
  | @fsucc x y hpred c ih =>
    intro h
    dsimp only [Cofin.toNat, natLtToCofin]
    split_ifs with hxtop
    · subst hxtop
      have hpred' : enatPred ⊤ = some y := hpred
      rw [enatPred_top] at hpred'
      cases hpred'
      exact congrArg (Cofin.fsucc hpred) (ih _)
    · obtain ⟨_, hcase⟩ := enatPred_eq_some_iff.mp hpred
      rcases hcase with ⟨rfl, _⟩ | ⟨n, rfl, rfl⟩
      · exact False.elim (hxtop rfl)
      · split
        · contradiction
        · rename_i z hpred'
          have hz : z = (n : ℕ∞) := Option.some.inj (hpred'.symm.trans hpred)
          refine cofin_fsucc_cast_eq hpred' hpred hz ?_
          subst hz
          exact ih _

/-- Equivalence `Cofin x ≃ { k : ℕ // (k : ℕ∞) < x }`. -/
def cofinEquivSubtype (x : ℕ∞) : Cofin x ≃ { k : ℕ // (k : ℕ∞) < x } where
  toFun c := ⟨c.toNat, c.toNat_lt⟩
  invFun k := natLtToCofin k.1 k.2
  left_inv c := natLtToCofin_toNat_aux c c.toNat_lt
  right_inv k := Subtype.ext (toNat_natLtToCofin k.1 k.2)

/-- `Cofin 0` is empty. -/
def cofinZeroEquiv : Cofin 0 ≃ Empty :=
  (cofinEquivSubtype 0).trans
    { toFun := fun ⟨k, hk⟩ => False.elim (enat_not_lt_zero (k : ℕ∞) hk)
      invFun := Empty.elim
      left_inv := fun ⟨k, hk⟩ => False.elim (enat_not_lt_zero (k : ℕ∞) hk)
      right_inv := fun e => Empty.elim e }

/-- `Cofin (n : ℕ∞)` is equivalent to `Fin n`. -/
def cofinNatCastEquiv (n : ℕ) : Cofin (n : ℕ∞) ≃ Fin n :=
  (cofinEquivSubtype (n : ℕ∞)).trans
    { toFun := fun ⟨k, hk⟩ => ⟨k, ENat.natCast_lt_natCast.mp hk⟩
      invFun := fun i => ⟨i.1, ENat.natCast_lt_natCast.mpr i.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- `Cofin ⊤` is equivalent to `ℕ`. -/
def cofinTopEquiv : Cofin ⊤ ≃ ℕ :=
  (cofinEquivSubtype ⊤).trans
    { toFun := fun k => k.1
      invFun := fun k => ⟨k, ENat.natCast_lt_top k⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }

local instance instSubsingletonNatB (s : natPFunctor.A) :
    Subsingleton (natPFunctor.B s) := by
  rcases s with ⟨⟩ | ⟨⟩
  · change Subsingleton PEmpty
    infer_instance
  · change Subsingleton PUnit.{1}
    infer_instance

private lemma m_children_eq_of_dest {F : PFunctor} {m : PFunctor.M F} {a : F.A}
    {f : F.B a → PFunctor.M F} (h : PFunctor.M.dest m = PFunctor.Obj.mk a f)
    (q : F.B (PFunctor.M.head m)) :
    PFunctor.M.children m q = f (cast (congrArg F.B (congrArg PFunctor.Obj.fst h)) q) := by
  rcases m with ⟨approx, consistent⟩
  have hd : PFunctor.M.dest ⟨approx, consistent⟩ =
      PFunctor.Obj.mk (PFunctor.M.head ⟨approx, consistent⟩)
        (PFunctor.M.children ⟨approx, consistent⟩) := rfl
  rw [hd] at h
  cases h
  rfl

private def mListToMNat :
    PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) →
      PFunctor.M natPFunctor :=
  PFunctor.M.corec (F := natPFunctor)
    (X := PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})) fun m =>
      PFunctor.Obj.mk (P := natPFunctor)
        (PFunctor.M.head (F := PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) m)
        (fun q =>
          PFunctor.M.children (F := PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) m
            (natBEquivListParamPos1
              (PFunctor.M.head (F := PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) m)
              q))

private def mNatToMList :
    PFunctor.M natPFunctor →
      PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) :=
  PFunctor.M.corec (F := PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})
    (X := PFunctor.M natPFunctor) fun m =>
      PFunctor.Obj.mk (P := PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})
        (PFunctor.M.head (F := natPFunctor) m)
        (fun q =>
          PFunctor.M.children (F := natPFunctor) m
            ((natBEquivListParamPos1 (PFunctor.M.head (F := natPFunctor) m)).symm q))

private theorem mListToMNat_head
    (m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})) :
    PFunctor.M.head (mListToMNat m) = PFunctor.M.head m := by
  change (PFunctor.M.dest (mListToMNat m)).fst = PFunctor.M.head m
  dsimp only [mListToMNat]
  rw [PFunctor.M.dest_corec]
  rfl

private theorem mListToMNat_children
    (m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}))
    (q : natPFunctor.B (PFunctor.M.head (mListToMNat m))) :
    PFunctor.M.children (mListToMNat m) q =
      mListToMNat (PFunctor.M.children m
        (natBEquivListParamPos1 (PFunctor.M.head m)
          (cast (congrArg natPFunctor.B (mListToMNat_head m)) q))) :=
  m_children_eq_of_dest (F := natPFunctor) (PFunctor.M.dest_corec _ m) q

private theorem mNatToMList_head (m : PFunctor.M natPFunctor) :
    PFunctor.M.head (mNatToMList m) = PFunctor.M.head m := by
  change (PFunctor.M.dest (mNatToMList m)).fst = PFunctor.M.head m
  dsimp only [mNatToMList]
  rw [PFunctor.M.dest_corec]
  rfl

private theorem mNatToMList_children (m : PFunctor.M natPFunctor)
    (q : listParamPos1.{0, 0} (PFunctor.M.head (mNatToMList m))) :
    PFunctor.M.children (mNatToMList m) q =
      mNatToMList (PFunctor.M.children m
        ((natBEquivListParamPos1 (PFunctor.M.head m)).symm
          (cast (congrArg listParamPos1.{0, 0} (mNatToMList_head m)) q))) :=
  m_children_eq_of_dest (F := PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})
    (PFunctor.M.dest_corec _ m) q

private theorem mNatToMList_mListToMNat
    (m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})) :
    mNatToMList (mListToMNat m) = m := by
  refine mCoind (fun a b => a = mNatToMList (mListToMNat b)) (fun {a b} hab => ?_) rfl
  subst hab
  refine ⟨(mNatToMList_head (mListToMNat b)).trans (mListToMNat_head b), fun q₀ q₁ _ => ?_⟩
  refine (mNatToMList_children (mListToMNat b) q₀).trans ?_
  refine (congrArg mNatToMList (mListToMNat_children b _)).trans ?_
  exact congrArg mNatToMList (congrArg mListToMNat (congrArg (PFunctor.M.children b)
    (Subsingleton.elim _ _)))

private theorem mListToMNat_mNatToMList (m : PFunctor.M natPFunctor) :
    mListToMNat (mNatToMList m) = m := by
  refine mCoind (fun a b => a = mListToMNat (mNatToMList b)) (fun {a b} hab => ?_) rfl
  subst hab
  refine ⟨(mListToMNat_head (mNatToMList b)).trans (mNatToMList_head b), fun q₀ q₁ _ => ?_⟩
  refine (mListToMNat_children (mNatToMList b) q₀).trans ?_
  refine (congrArg mListToMNat (mNatToMList_children b _)).trans ?_
  exact congrArg mListToMNat (congrArg mNatToMList (congrArg (PFunctor.M.children b)
    (Subsingleton.elim _ _)))

/-- Equivalence `PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) ≃ ℕ∞`. -/
noncomputable def mListEquivENat :
    PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) ≃ ℕ∞ :=
  Equiv.trans
    { toFun := mListToMNat
      invFun := mNatToMList
      left_inv := mNatToMList_mListToMNat
      right_inv := mListToMNat_mNatToMList }
    mNatEquivENat

private theorem mListEquivENat_head_inl
    {m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})}
    (hm : PFunctor.M.head m = Sum.inl PUnit.unit) :
    mListEquivENat m = 0 := by
  have hm' : PFunctor.M.head (mListToMNat m) = Sum.inl PUnit.unit :=
    (mListToMNat_head m).trans hm
  exact mNatToENat_eq_natCast_iff.mpr hm'

private theorem mListEquivENat_head_inr_ne_zero
    {m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})}
    (hm : PFunctor.M.head m = Sum.inr PUnit.unit) :
    mListEquivENat m ≠ 0 := by
  intro h0
  have hz : mNatHasZeroAt (mListToMNat m) 0 := mNatToENat_eq_natCast_iff.mp h0
  have hm' : PFunctor.M.head (mListToMNat m) = Sum.inr PUnit.unit :=
    (mListToMNat_head m).trans hm
  have hz' : PFunctor.M.head (mListToMNat m) = Sum.inl PUnit.unit := hz
  rw [hm'] at hz'
  cases hz'

private theorem mListEquivENat_enatPred_inr
    {m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})}
    (hm : PFunctor.M.head m = Sum.inr PUnit.unit) (q : listParamPos1.{0, 0} (PFunctor.M.head m)) :
    enatPred (mListEquivENat m) = some (mListEquivENat (PFunctor.M.children m q)) := by
  have hm' : PFunctor.M.head (mListToMNat m) = Sum.inr PUnit.unit :=
    (mListToMNat_head m).trans hm
  have hch :
      PFunctor.M.children (mListToMNat m) (natBInr hm') =
        mListToMNat (PFunctor.M.children m q) := by
    have heq := mListToMNat_children m (natBInr hm')
    have hq :
        natBEquivListParamPos1 (PFunctor.M.head m)
          (cast (congrArg natPFunctor.B (mListToMNat_head m)) (natBInr hm')) = q :=
      Subsingleton.elim _ _
    rw [hq] at heq
    exact heq
  change enatPred (mNatToENat (mListToMNat m)) =
    some (mNatToENat (mListToMNat (PFunctor.M.children m q)))
  by_cases hex : ∃ n : ℕ, mNatHasZeroAt (PFunctor.M.children (mListToMNat m) (natBInr hm')) n
  · obtain ⟨n, hn⟩ := hex
    have hc : mNatToENat (PFunctor.M.children (mListToMNat m) (natBInr hm')) = (n : ℕ∞) :=
      mNatToENat_eq_natCast_iff.mpr hn
    have hsucc : mNatToENat (mListToMNat m) = ((n + 1 : ℕ) : ℕ∞) :=
      mNatToENat_eq_natCast_iff.mpr ⟨hm', hn⟩
    rw [hsucc, enatPred_succ, ← hch, hc]
  · have hc : mNatToENat (PFunctor.M.children (mListToMNat m) (natBInr hm')) = ⊤ :=
      mNatToENat_eq_top_iff.mpr (not_exists.mp hex)
    have hnot : ∀ k : ℕ, ¬ mNatHasZeroAt (mListToMNat m) k := by
      intro k hk
      cases k with
      | zero =>
        have h0 : PFunctor.M.head (mListToMNat m) = Sum.inl PUnit.unit := hk
        rw [hm'] at h0
        cases h0
      | succ k =>
        obtain ⟨hm'', hk'⟩ := hk
        have hsub : natBInr hm'' = natBInr hm' := Subsingleton.elim _ _
        rw [hsub] at hk'
        exact hex ⟨k, hk'⟩
    have htop : mNatToENat (mListToMNat m) = ⊤ := mNatToENat_eq_top_iff.mpr hnot
    rw [htop, enatPred_top, ← hch, hc]

private lemma listMHead_inr_of_here
    {m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})}
    (p : listParamPos0.{0, 0} ((mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).xi₀ m)) :
    PFunctor.M.head m = Sum.inr PUnit.unit := by
  cases hm : PFunctor.M.head m with
  | inl u =>
    cases u
    have hp : listParamPos0.{0, 0} (Sum.inl PUnit.unit) := hm ▸ p
    exact PEmpty.elim hp
  | inr u =>
    cases u
    rfl

private lemma listMHead_inr_of_child
    {m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})}
    (q : listParamPos1.{0, 0} ((mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).xi₀ m)) :
    PFunctor.M.head m = Sum.inr PUnit.unit := by
  cases hm : PFunctor.M.head m with
  | inl u =>
    cases u
    have hq : listParamPos1.{0, 0} (Sum.inl PUnit.unit) := hm ▸ q
    exact PEmpty.elim hq
  | inr u =>
    cases u
    rfl

private noncomputable def posMListToCofin :
    ∀ {m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})},
      Pos (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
          (mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) PUnit.unit m →
        Cofin (mListEquivENat m)
  | _, .here p =>
      Cofin.fzero (mListEquivENat_head_inr_ne_zero (listMHead_inr_of_here p))
  | _, .child q p' =>
      Cofin.fsucc (mListEquivENat_enatPred_inr (listMHead_inr_of_child q) q)
        (posMListToCofin p')

private lemma listMHead_inr_of_ne_zero
    {m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})}
    (hx : mListEquivENat m ≠ 0) :
    PFunctor.M.head m = Sum.inr PUnit.unit := by
  cases hm : PFunctor.M.head m with
  | inl u =>
    cases u
    exact False.elim (hx (mListEquivENat_head_inl hm))
  | inr u =>
    cases u
    rfl

private def listMHerePos
    {m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})}
    (hm : PFunctor.M.head m = Sum.inr PUnit.unit) :
    listParamPos0.{0, 0} ((mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).xi₀ m) := by
  change listParamPos0.{0, 0} (PFunctor.M.head m)
  rw [hm]
  exact PUnit.unit

private def listMChildPos
    {m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})}
    (hm : PFunctor.M.head m = Sum.inr PUnit.unit) :
    listParamPos1.{0, 0} ((mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).xi₀ m) := by
  change listParamPos1.{0, 0} (PFunctor.M.head m)
  rw [hm]
  exact PUnit.unit

private noncomputable def cofinToPosMListAux :
    ∀ {x : ℕ∞}, Cofin x →
      ∀ m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}),
        mListEquivENat m = x →
        Pos (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
          (mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) PUnit.unit m
  | _, .fzero hx0, _, hx =>
      Pos.here (listMHerePos (listMHead_inr_of_ne_zero (hx ▸ hx0)))
  | _, .fsucc hpred c', m, hx =>
      Pos.child
        (listMChildPos (listMHead_inr_of_ne_zero (hx ▸ (enatPred_eq_some_iff.mp hpred).1)))
        (cofinToPosMListAux c'
          ((mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).xi₁ m
            (listMChildPos (listMHead_inr_of_ne_zero (hx ▸ (enatPred_eq_some_iff.mp hpred).1))))
          (Option.some.inj
            ((mListEquivENat_enatPred_inr
              (listMHead_inr_of_ne_zero (hx ▸ (enatPred_eq_some_iff.mp hpred).1))
              (listMChildPos
                (listMHead_inr_of_ne_zero (hx ▸ (enatPred_eq_some_iff.mp hpred).1)))).symm.trans
              (hx ▸ hpred))))

private lemma pos_child_congr
    {m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})}
    {q₁ q₂ : listParamPos1.{0, 0} ((mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).xi₀ m)}
    (hq : q₁ = q₂)
    {p₁ : Pos (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
      (mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) PUnit.unit
      ((mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).xi₁ m q₁)}
    {p₂ : Pos (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
      (mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) PUnit.unit
      ((mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).xi₁ m q₂)}
    (hp : hq ▸ p₁ = p₂) :
    Pos.child q₁ p₁ = Pos.child q₂ p₂ := by
  subst hq
  subst hp
  rfl

private lemma cofinToPosMListAux_child_cast
    {m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})}
    {q₁ q₂ : listParamPos1.{0, 0} ((mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).xi₀ m)}
    (hq : q₁ = q₂)
    {p' : Pos (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
      (mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) PUnit.unit
      ((mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).xi₁ m q₂)}
    {hx₁ : mListEquivENat ((mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).xi₁ m q₁) =
      mListEquivENat ((mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).xi₁ m q₂)}
    (ih : cofinToPosMListAux (posMListToCofin p')
      ((mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).xi₁ m q₂) rfl = p') :
    hq ▸ cofinToPosMListAux (posMListToCofin p')
      ((mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}).xi₁ m q₁) hx₁ = p' := by
  subst hq
  exact ih

private theorem cofinToPosMListAux_posMListToCofin :
    ∀ {m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})}
      (p : Pos (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
        (mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) PUnit.unit m),
      cofinToPosMListAux (posMListToCofin p) m rfl = p
  | _, .here p => congrArg Pos.here (Subsingleton.elim _ p)
  | _, .child q p' => by
    dsimp only [posMListToCofin, cofinToPosMListAux]
    exact pos_child_congr (Subsingleton.elim _ q)
      (cofinToPosMListAux_child_cast (Subsingleton.elim _ q)
        (cofinToPosMListAux_posMListToCofin p'))

private theorem posMListToCofin_cofinToPosMListAux :
    ∀ {x : ℕ∞} (c : Cofin x)
      (m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}))
      (hx : mListEquivENat m = x),
      hx ▸ posMListToCofin (cofinToPosMListAux c m hx) = c
  | _, .fzero _, _, hx => by
    subst hx
    rfl
  | _, .fsucc hpred c', m, hx => by
    subst hx
    dsimp only [cofinToPosMListAux, posMListToCofin]
    exact cofin_fsucc_cast_eq _ hpred _ (posMListToCofin_cofinToPosMListAux c' _ _)

/-- Equivalence between `Pos` on the list `M`-algebra and `Cofin (mListEquivENat m)`. -/
noncomputable def posMListEquivCofin
    (m : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})) :
    Pos (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
        (mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) PUnit.unit m ≃
      Cofin (mListEquivENat m) where
  toFun := posMListToCofin
  invFun c := cofinToPosMListAux c m rfl
  left_inv := cofinToPosMListAux_posMListToCofin
  right_inv c := posMListToCofin_cofinToPosMListAux c m rfl

private lemma enat_eq_posMListEquivCofin_eq
    {m₁ m₂ : PFunctor.M (PFunctor.mk (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})}
    (hm : m₁ = m₂) (henat : mListEquivENat m₁ = mListEquivENat m₂)
    (p₁ : Pos (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
      (mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) PUnit.unit m₁)
    (p₂ : Pos (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
      (mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0}) PUnit.unit m₂)
    (hp : hm ▸ p₁ = p₂) :
    henat ▸ posMListEquivCofin m₁ p₁ = posMListEquivCofin m₂ p₂ := by
  subst hm
  subst hp
  rfl

/-- Carrier equivalence identifying `(posContainer _ (mAlg _ listParamPos1)).Obj (fun _ => X)`
with the colist container `Σ x : ℕ∞, Cofin x → X`. -/
noncomputable def greatestFpColistEquiv (X : Type uX) :
    (posContainer (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
        (mAlg (PUnit.{1} ⊕ PUnit.{1}) listParamPos1.{0, 0})).Obj (fun _ => X) ≃
      (Σ x : ℕ∞, Cofin x → X) where
  toFun z := ⟨mListEquivENat z.1, fun c => z.2 PUnit.unit ((posMListEquivCofin z.1).symm c)⟩
  invFun z := ⟨mListEquivENat.symm z.1, fun _ p =>
    z.2 ((mListEquivENat.apply_symm_apply z.1) ▸
      posMListEquivCofin (mListEquivENat.symm z.1) p)⟩
  left_inv z := by
    rcases z with ⟨m, k⟩
    dsimp only
    refine sigma_punit_obj_ext (mListEquivENat.symm_apply_apply m) (fun p => ?_)
    have heq := enat_eq_posMListEquivCofin_eq (mListEquivENat.symm_apply_apply m)
      (mListEquivENat.apply_symm_apply (mListEquivENat m))
      ((mListEquivENat.symm_apply_apply m).symm ▸ p) p (by
        have h : ∀ {α : Type _} {P : α → Type _} {a b : α} (e : a = b) (x : P b),
            e ▸ (e.symm ▸ x) = x := by
          intro _ _ _ _ e x
          subst e
          rfl
        exact h _ _)
    refine congrArg (k PUnit.unit) ?_
    exact (Equiv.symm_apply_eq _).mpr heq
  right_inv z := by
    rcases z with ⟨x, f⟩
    dsimp only
    refine sigma_obj_ext (mListEquivENat.apply_symm_apply x) (fun c => ?_)
    change f ((mListEquivENat.apply_symm_apply x) ▸
      posMListEquivCofin (mListEquivENat.symm x)
        ((posMListEquivCofin (mListEquivENat.symm x)).symm
          ((mListEquivENat.apply_symm_apply x).symm ▸ c))) = f c
    rw [(posMListEquivCofin (mListEquivENat.symm x)).apply_symm_apply]
    have htr : ∀ {a b : ℕ∞} (e : a = b) (c' : Cofin b), e ▸ (e.symm ▸ c') = c' := by
      intro a b e c'
      subst e
      rfl
    rw [htr]

/-- Concrete terminal-coalgebra theorem instantiated at the list signature container. -/
theorem colistGreatestFp_isTerminalCoalg (X : Type uX) :
    IsTerminalPFunctorCoalg.{uX, 0, uY, uX}
      (greatestFpCoalg (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0}) listParamPos1.{0, 0}
        (fun _ => X)) :=
  greatestFp_isTerminalCoalg (fun _ => listParamPos0.{0, 0}) listParamPos1.{0, 0} (fun _ => X)

/-- Concrete categorical terminal coalgebra instantiated at the list signature container. -/
def colistGreatestFp_isTerminal (X : Type uX) :
    IsTerminal
      (greatestFpEndofunctorCoalg (I := PUnit.{1}) (fun _ => listParamPos0.{0, 0})
        listParamPos1.{0, 0} (fun _ => X)) :=
  greatestFp_isTerminal (fun _ => listParamPos0.{0, 0}) listParamPos1.{0, 0} (fun _ => X)

end ColistContainerExample

section MultiParameterNonVacuity

/-- Parameter position family for a `Bool`-indexed binary tree container: `false` indexes leaf
values and `true` indexes internal node labels. -/
@[expose] def binTreeParamPos : Bool → PUnit.{1} ⊕ PUnit.{1} → Type
  | false, Sum.inl _ => PUnit
  | false, Sum.inr _ => PEmpty
  | true, Sum.inl _ => PEmpty
  | true, Sum.inr _ => PUnit

/-- Recursive child position family for a `Bool`-indexed binary tree container: leaves have `PEmpty`
children and internal nodes have `Bool` (left/right) children. -/
@[expose] def binTreeRecPos : PUnit.{1} ⊕ PUnit.{1} → Type
  | Sum.inl _ => PEmpty
  | Sum.inr _ => Bool

/-- Non-vacuity instantiation of `leastFp_isInitialAlg` for the `Bool`-indexed binary tree
container (`|I| = 2`, distinct leaf/node payload types). -/
theorem binTree_isInitialAlg (X : Bool → Type uX) :
    IsInitialPFunctorAlg.{uX, 0, uX, uY}
      (leastFpAlg binTreeParamPos binTreeRecPos X) :=
  leastFp_isInitialAlg binTreeParamPos binTreeRecPos X

/-- Non-vacuity instantiation of `greatestFp_isTerminalCoalg` for the `Bool`-indexed binary tree
container (`|I| = 2`, distinct leaf/node payload types). -/
theorem binTree_isTerminalCoalg (X : Bool → Type uX) :
    IsTerminalPFunctorCoalg.{uX, 0, uY, uX}
      (greatestFpCoalg binTreeParamPos binTreeRecPos X) :=
  greatestFp_isTerminalCoalg binTreeParamPos binTreeRecPos X

/-- Concrete sum-of-labels algebra on a 2-parameter binary tree with `ℕ` leaf/node labels. -/
@[expose] def binTreeSumAlg : SplitObj binTreeParamPos binTreeRecPos (fun _ => ℕ) ℕ → ℕ
  | ⟨Sum.inl _, kx, _⟩ => kx false PUnit.unit
  | ⟨Sum.inr _, kx, ky⟩ => kx true PUnit.unit + ky false + ky true

/-- Concrete finite binary tree `node 10 (leaf 3) (leaf 4)` in the least fixed-point carrier. -/
@[expose] def sampleBinTree :
    (posContainer binTreeParamPos (wAlg (PUnit.{1} ⊕ PUnit.{1}) binTreeRecPos)).Obj (fun _ => ℕ) :=
  into binTreeParamPos binTreeRecPos (fun _ => ℕ)
    (SplitObj.mk (Sum.inr PUnit.unit)
      (fun
        | false, p => PEmpty.elim p
        | true, _ => 10)
      (fun
        | false =>
          into binTreeParamPos binTreeRecPos (fun _ => ℕ)
            (SplitObj.mk (Sum.inl PUnit.unit)
              (fun
                | false, _ => 3
                | true, p => PEmpty.elim p)
              PEmpty.elim)
        | true =>
          into binTreeParamPos binTreeRecPos (fun _ => ℕ)
            (SplitObj.mk (Sum.inl PUnit.unit)
              (fun
                | false, _ => 4
                | true, p => PEmpty.elim p)
              PEmpty.elim)))

/-- Concrete catamorphism evaluation on `sampleBinTree`: `10 + 3 + 4 = 17`. -/
theorem sampleBinTree_sum : fold binTreeSumAlg sampleBinTree = 17 := by
  dsimp only [sampleBinTree]
  rw [fold_comm]
  have hL :
      fold binTreeSumAlg
          (into binTreeParamPos binTreeRecPos (fun _ => ℕ)
            (SplitObj.mk (Sum.inl PUnit.unit)
              (fun
                | false, _ => 3
                | true, p => PEmpty.elim p)
              PEmpty.elim)) = 3 := by
    rw [fold_comm]
    rfl
  have hR :
      fold binTreeSumAlg
          (into binTreeParamPos binTreeRecPos (fun _ => ℕ)
            (SplitObj.mk (Sum.inl PUnit.unit)
              (fun
                | false, _ => 4
                | true, p => PEmpty.elim p)
              PEmpty.elim)) = 4 := by
    rw [fold_comm]
    rfl
  change binTreeSumAlg (SplitObj.mk (Sum.inr PUnit.unit) _ _) = 17
  dsimp only [binTreeSumAlg, Function.comp_def]
  rw [hL, hR]

/-- Distinct payload types indexed by `Bool`: `ℕ` for internal nodes and `String` for leaves. -/
abbrev binTreePayload : Bool → Type
  | false => String
  | true => ℕ

/-- Concrete non-well-founded binary-tree coalgebra alternating node labels by parity. -/
@[expose] def altBinTreeCoalg :
    Bool → SplitObj binTreeParamPos binTreeRecPos binTreePayload Bool
  | b =>
    SplitObj.mk (Sum.inr PUnit.unit)
      (fun
        | false, p => PEmpty.elim p
        | true, _ => if b then 1 else 0)
      (fun lr => xor b lr)

/-- Non-vacuity check: the root node label of `corecMap altBinTreeCoalg true` is `1`. -/
theorem altBinTree_root_label :
    (corecMap altBinTreeCoalg true).2 true
      (Pos.here (P := binTreeParamPos) (ϕ := mAlg _ binTreeRecPos) PUnit.unit) = 1 :=
  rfl

end MultiParameterNonVacuity

end Papers.arxiv_2409_02603
