module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystyna Mruczek-Nasieniewska, Mateusz
   Klonowski, "Decomposition of P{\l}onka sums into direct systems", arXiv:2402.14681,
   https://arxiv.org/abs/2402.14681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14681.DecompositionTheorem

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Appendix Examples (Boolean-Algebra Signature)

This module formalizes the Boolean-signature examples from the Appendix of Mruczek-Nasieniewska
and Klonowski, *Decomposition of Płonka sums into direct systems* (`arXiv:2402.14681`), using
standard Lean axioms only.

## Main declarations

- `BoolAlgOp`, `boolAlgLang`, `boolAlgLang_hasArityGE2`: signature `⟨∨, ∧, '⟩`.
- `ForkIdx`, `A1`, `a1EquivPlonkaSum`, `a1_isNontrivialPlonkaSum`, `a1_isoSub_eq`,
  `a1SubB3_not_isIsolated`, `a1Phi13_isPHom`, `a1Phi23_isPHom`: algebra `A₁`.
- `A2`, `a2EquivPlonkaSum`, `a2_isNontrivialPlonkaSum`, `a2_isoSub_eq`,
  `a2SubB2_not_isIsolated`, `a2SubB3_not_isIsolated`, `a2Phi12_isPHom`, `a2Phi23_isPHom`:
  algebra `A₂` (repaired at `(b, d) ↦ d` for `∧`).
- `A3`, `a3_isoSub_eq`, `a3Phi12_not_hom`, `a3Psi`, `a3Psi_not_isPHom`, `a3Chi_not_hom`,
  `a3ConstD_not_hom`, `a3_isolatedSystem_isEmpty`, `a3_not_isNontrivialPlonkaSum`: algebra `A₃`.

## Source correspondence

- Example 29 (`Przyklad1`, Table `Def.oper.A1`): `ForkIdx`, `A1`, `a1EquivPlonkaSum`,
  `a1_isNontrivialPlonkaSum`.
- Example 30 (`Przyklad2`, Table `Def.oper.A2`): `A2`, `a2EquivPlonkaSum`,
  `a2_isNontrivialPlonkaSum`.
- Example 31 (`splituje,brak homomorfizmu`, Table `Def.oper.A3`): `A3`, `a3Phi12_not_hom`,
  `a3ConstD_not_hom`, `a3Chi_not_hom`, `a3Psi`, `a3_hom_eq_psi`, `a3Psi_not_isPHom`,
  `a3_isolatedSystem_isEmpty`, `a3_not_isNontrivialPlonkaSum`.
- Example 32 (`Przyklad-Spl`): `a1SubB3_not_isIsolated`, `a1_isoSub_eq`,
  `a2SubB2_not_isIsolated`, `a2SubB3_not_isIsolated`, `a2_isoSub_eq`, `a3_isoSub_eq`.
- Example 36 (`Przyklad-P-hom`, Boolean-algebra clauses): `a1Phi13_isPHom`, `a1Phi23_isPHom`,
  `a2Phi12_isPHom`, `a2Phi23_isPHom`.

## Formalization notes

- Table `Def.oper.A2` in Example 30 prints `b ∧ d = c` instead of `b ∧ d = d`; `A2` uses the
  repaired entry `b ∧ d = d` (see `ErrataCounterexamples.lean` and
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2402_14681

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section BoolAlgLanguage

/-- Operation symbols for the Boolean-algebra signature `⟨∨, ∧, '⟩`. -/
inductive BoolAlgOp : ℕ → Type
  | compl : BoolAlgOp 1
  | meet : BoolAlgOp 2
  | join : BoolAlgOp 2
  deriving DecidableEq

/-- First-order algebraic language `⟨∨, ∧, '⟩` with unary complement and binary meet and join. -/
@[expose] def boolAlgLang : Language.{0, 0} where
  Functions := BoolAlgOp
  Relations _ := Empty

instance : boolAlgLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance : IsEmpty boolAlgLang.Constants where
  false f := nomatch f

/-- `boolAlgLang` has binary operation symbols (`∧`, `∨`), hence satisfies `HasArityGE2`. -/
theorem boolAlgLang_hasArityGE2 : HasArityGE2 boolAlgLang :=
  ⟨2, le_rfl, ⟨.meet⟩⟩

/-- Standard two-element Boolean algebra structure on `Bool` (`false = ⊥`, `true = ⊤`). -/
instance instBoolAlgBool : boolAlgLang.Structure Bool where
  funMap
    | .compl, a => !(a 0)
    | .meet, a => (a 0) && (a 1)
    | .join, a => (a 0) || (a 1)
  RelMap r _ := nomatch r

private lemma finset_sup'_fin1 {ι : Type*} [SemilatticeSup ι] (f : Fin 1 → ι) :
    Finset.sup' Finset.univ Finset.univ_nonempty f = f 0 := by
  simp

private lemma finset_sup'_fin2 {ι : Type*} [SemilatticeSup ι] (f : Fin 2 → ι) :
    Finset.sup' Finset.univ Finset.univ_nonempty f = f 0 ⊔ f 1 := by
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [h]

private lemma fin_isoSub_finite {L : Language.{0, 0}} {M : Type} [L.Structure M] [Finite M] :
    Finite (IsoSub L M) :=
  Finite.of_injective (fun B : IsoSub L M ↦ (B : Set M)) SetLike.coe_injective

private def subHomOfEq {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {B C : L.Substructure M} (h : B = C) : B →[L] C :=
  h ▸ Hom.id L B

private lemma subHomOfEq_coe {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {B C : L.Substructure M} (h : B = C) (x : B) :
    (subHomOfEq h x : M) = x.1 := by
  subst h; rfl

private lemma plonkaSum_const_ext {ι : Type} [SemilatticeSup ι] {M : Type} [boolAlgLang.Structure M]
    {f : ∀ i j : ι, i ≤ j → M →[boolAlgLang] M}
    {p q : PlonkaSum (L := boolAlgLang) (fun _ : ι ↦ M) f}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  PlonkaSum.eq_of_fst_eq h1 (by simpa using h2)

end BoolAlgLanguage

/-! ## Algebra `A₁` -/

section Example1

/-- Three-element join-semilattice `I = {1, 2, 3}` with `1, 2 ≤ 3` and `1, 2` incomparable. -/
inductive ForkIdx : Type
  | i1
  | i2
  | i3
  deriving DecidableEq

instance : PartialOrder ForkIdx where
  le x y := x = y ∨ y = .i3
  le_refl _ := Or.inl rfl
  le_trans := by rintro a b c (rfl | rfl) (rfl | rfl) <;> simp
  le_antisymm := by rintro a b (rfl | rfl) (h | h) <;> simp_all

instance : SemilatticeSup ForkIdx where
  sup x y := if x = y then x else .i3
  le_sup_left x y := by cases x <;> cases y <;> simp [LE.le]
  le_sup_right x y := by cases x <;> cases y <;> simp [LE.le]
  sup_le x y z := by cases x <;> cases y <;> cases z <;> simp [LE.le]

instance : Nontrivial ForkIdx := ⟨⟨.i1, .i2, by decide⟩⟩

/-- Direct system over `ForkIdx` with three two-element Boolean algebras `B₁, B₂, B₃` (`Bool`)
and identity transition homomorphisms `φ₁₃, φ₂₃`. -/
abbrev a1DSHom : ∀ i j : ForkIdx, i ≤ j → Bool →[boolAlgLang] Bool :=
  fun _ _ _ ↦ Hom.id boolAlgLang Bool

instance : DirectedSystem (fun _ : ForkIdx ↦ Bool) (fun _ _ h ↦ a1DSHom _ _ h) where
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

/-- Carrier of algebra `A₁`, indexed by `Fin 6` (`0 = a, 1 = b, 2 = c, 3 = d, 4 = e, 5 = f`). -/
@[ext]
structure A1 where
  /-- Index in `Fin 6` (`0 = a, 1 = b, 2 = c, 3 = d, 4 = e, 5 = f`). -/
  val : Fin 6
  deriving DecidableEq

instance : Nonempty A1 := ⟨⟨0⟩⟩

instance : Finite A1 := Finite.of_injective A1.val (fun _ _ h ↦ A1.ext h)

/-- Meet operation `∧` of `A₁`. -/
@[expose] def a1Meet (x y : Fin 6) : Fin 6 :=
  (match x with
    | 0 => (![0, 0, 4, 4, 4, 4] : Fin 6 → Fin 6)
    | 1 => ![0, 1, 4, 5, 4, 5]
    | 2 => ![4, 4, 2, 2, 4, 4]
    | 3 => ![4, 5, 2, 3, 4, 5]
    | 4 => ![4, 4, 4, 4, 4, 4]
    | 5 => ![4, 5, 4, 5, 4, 5]) y

/-- Join operation `∨` of `A₁`. -/
@[expose] def a1Join (x y : Fin 6) : Fin 6 :=
  (match x with
    | 0 => (![0, 1, 4, 5, 4, 5] : Fin 6 → Fin 6)
    | 1 => ![1, 1, 5, 5, 5, 5]
    | 2 => ![4, 5, 2, 3, 4, 5]
    | 3 => ![5, 5, 3, 3, 5, 5]
    | 4 => ![4, 5, 4, 5, 4, 5]
    | 5 => ![5, 5, 5, 5, 5, 5]) y

/-- Complement operation `'` of `A₁`. -/
@[expose] def a1Compl (x : Fin 6) : Fin 6 :=
  (![1, 0, 3, 2, 5, 4] : Fin 6 → Fin 6) x

instance instBoolAlgA1 : boolAlgLang.Structure A1 where
  funMap
    | .compl, a => ⟨a1Compl (a 0).val⟩
    | .meet, a => ⟨a1Meet (a 0).val (a 1).val⟩
    | .join, a => ⟨a1Join (a 0).val (a 1).val⟩
  RelMap r _ := nomatch r

private def a1ToPS (x : A1) : PlonkaSum (L := boolAlgLang) (fun _ : ForkIdx ↦ Bool) a1DSHom :=
  match x.val with
  | 0 => PlonkaSum.mk' .i1 false
  | 1 => PlonkaSum.mk' .i1 true
  | 2 => PlonkaSum.mk' .i2 false
  | 3 => PlonkaSum.mk' .i2 true
  | 4 => PlonkaSum.mk' .i3 false
  | 5 => PlonkaSum.mk' .i3 true

private def a1OfPS (p : PlonkaSum (L := boolAlgLang) (fun _ : ForkIdx ↦ Bool) a1DSHom) : A1 :=
  match p.fst, p.snd with
  | .i1, false => ⟨0⟩
  | .i1, true => ⟨1⟩
  | .i2, false => ⟨2⟩
  | .i2, true => ⟨3⟩
  | .i3, false => ⟨4⟩
  | .i3, true => ⟨5⟩

/-- `A₁` is isomorphic to the Płonka sum of `B₁, B₂, B₃` over `ForkIdx`. -/
def a1EquivPlonkaSum :
    A1 ≃[boolAlgLang] PlonkaSum (L := boolAlgLang) (fun _ : ForkIdx ↦ Bool) a1DSHom where
  toFun := a1ToPS
  invFun := a1OfPS
  left_inv x := by rcases x with ⟨v⟩; fin_cases v <;> rfl
  right_inv p := by rcases p with ⟨⟨i, b⟩⟩; cases i <;> cases b <;> rfl
  map_fun' {n} fn a := by
    cases n with
    | zero => exact isEmptyElim fn
    | succ k =>
      refine plonkaSum_const_ext ?_ ?_
      · rw [PlonkaSum.funMap_fst]
        cases fn with
        | compl =>
          rw [finset_sup'_fin1]; change (a1ToPS ⟨a1Compl (a 0).val⟩).fst = (a1ToPS (a 0)).fst
          rcases a 0 with ⟨x⟩; fin_cases x <;> rfl
        | meet =>
          rw [finset_sup'_fin2]
          change (a1ToPS ⟨a1Meet (a 0).val (a 1).val⟩).fst = (a1ToPS (a 0)).fst ⊔ (a1ToPS (a 1)).fst
          rcases a 0 with ⟨x⟩; rcases a 1 with ⟨y⟩; fin_cases x <;> fin_cases y <;> rfl
        | join =>
          rw [finset_sup'_fin2]
          change (a1ToPS ⟨a1Join (a 0).val (a 1).val⟩).fst = (a1ToPS (a 0)).fst ⊔ (a1ToPS (a 1)).fst
          rcases a 0 with ⟨x⟩; rcases a 1 with ⟨y⟩; fin_cases x <;> fin_cases y <;> rfl
      · rw [PlonkaSum.funMap_eq]
        cases fn with
        | compl =>
          change (a1ToPS ⟨a1Compl (a 0).val⟩).snd = !(a1ToPS (a 0)).snd
          rcases a 0 with ⟨x⟩; fin_cases x <;> rfl
        | meet =>
          change (a1ToPS ⟨a1Meet (a 0).val (a 1).val⟩).snd =
            ((a1ToPS (a 0)).snd && (a1ToPS (a 1)).snd)
          rcases a 0 with ⟨x⟩; rcases a 1 with ⟨y⟩; fin_cases x <;> fin_cases y <;> rfl
        | join =>
          change (a1ToPS ⟨a1Join (a 0).val (a 1).val⟩).snd =
            ((a1ToPS (a 0)).snd || (a1ToPS (a 1)).snd)
          rcases a 0 with ⟨x⟩; rcases a 1 with ⟨y⟩; fin_cases x <;> fin_cases y <;> rfl
  map_rel' r _ := nomatch r

/-- `A₁` is a non-trivial Płonka sum. -/
theorem a1_isNontrivialPlonkaSum : IsNontrivialPlonkaSum boolAlgLang A1 :=
  isNontrivialPlonkaSum_of_equiv_plonkaSum a1EquivPlonkaSum.symm

/-- Subalgebra `B₁ = {a, b}` of `A₁`. -/
def a1SubB1 : boolAlgLang.Substructure A1 where
  carrier := {x : A1 | x.val = 0 ∨ x.val = 1}
  fun_mem {n} fn a ha := by
    cases fn with
    | compl => rcases ha 0 with h | h <;> simp [funMap, a1Compl, h]
    | meet =>
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a1Meet, h0, h1]
    | join =>
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a1Join, h0, h1]

@[simp] theorem mem_a1SubB1 (x : A1) : x ∈ a1SubB1 ↔ x.val = 0 ∨ x.val = 1 := Iff.rfl

/-- Subalgebra `B₂ = {c, d}` of `A₁`. -/
def a1SubB2 : boolAlgLang.Substructure A1 where
  carrier := {x : A1 | x.val = 2 ∨ x.val = 3}
  fun_mem {n} fn a ha := by
    cases fn with
    | compl => rcases ha 0 with h | h <;> simp [funMap, a1Compl, h]
    | meet =>
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a1Meet, h0, h1]
    | join =>
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a1Join, h0, h1]

@[simp] theorem mem_a1SubB2 (x : A1) : x ∈ a1SubB2 ↔ x.val = 2 ∨ x.val = 3 := Iff.rfl

/-- Subalgebra `B₃ = {e, f}` of `A₁`. -/
def a1SubB3 : boolAlgLang.Substructure A1 where
  carrier := {x : A1 | x.val = 4 ∨ x.val = 5}
  fun_mem {n} fn a ha := by
    cases fn with
    | compl => rcases ha 0 with h | h <;> simp [funMap, a1Compl, h]
    | meet =>
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a1Meet, h0, h1]
    | join =>
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a1Join, h0, h1]

@[simp] theorem mem_a1SubB3 (x : A1) : x ∈ a1SubB3 ↔ x.val = 4 ∨ x.val = 5 := Iff.rfl

/-- Isolated subalgebra `{a, b}` of `A₁`. -/
def a1IsoB1 : IsoSub boolAlgLang A1 where
  toSubstructure := a1SubB1
  isIsolated := isIsolated_of_mem_of_funMap_mem ⟨⟨0⟩, Or.inl rfl⟩ fun {n} fn a hfa i ↦ by
    cases fn with
    | compl =>
      change (⟨a1Compl (a 0).val⟩ : A1) ∈ a1SubB1 at hfa
      rcases h0 : a 0 with ⟨x⟩; rw [h0] at hfa
      fin_cases i; change a 0 ∈ a1SubB1; rw [h0]
      fin_cases x <;> simp [a1Compl] at hfa ⊢
    | meet =>
      change (⟨a1Meet (a 0).val (a 1).val⟩ : A1) ∈ a1SubB1 at hfa
      rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hfa
      fin_cases i
      · change a 0 ∈ a1SubB1; rw [h0]; fin_cases x <;> fin_cases y <;> simp [a1Meet] at hfa ⊢
      · change a 1 ∈ a1SubB1; rw [h1]; fin_cases x <;> fin_cases y <;> simp [a1Meet] at hfa ⊢
    | join =>
      change (⟨a1Join (a 0).val (a 1).val⟩ : A1) ∈ a1SubB1 at hfa
      rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hfa
      fin_cases i
      · change a 0 ∈ a1SubB1; rw [h0]; fin_cases x <;> fin_cases y <;> simp [a1Join] at hfa ⊢
      · change a 1 ∈ a1SubB1; rw [h1]; fin_cases x <;> fin_cases y <;> simp [a1Join] at hfa ⊢

@[simp] theorem a1IsoB1_toSubstructure : a1IsoB1.toSubstructure = a1SubB1 :=
  Substructure.ext fun _ ↦ Iff.rfl

@[simp] theorem mem_a1IsoB1 (x : A1) : x ∈ a1IsoB1 ↔ x.val = 0 ∨ x.val = 1 := Iff.rfl

/-- Isolated subalgebra `{c, d}` of `A₁`. -/
def a1IsoB2 : IsoSub boolAlgLang A1 where
  toSubstructure := a1SubB2
  isIsolated := isIsolated_of_mem_of_funMap_mem ⟨⟨2⟩, Or.inl rfl⟩ fun {n} fn a hfa i ↦ by
    cases fn with
    | compl =>
      change (⟨a1Compl (a 0).val⟩ : A1) ∈ a1SubB2 at hfa
      rcases h0 : a 0 with ⟨x⟩; rw [h0] at hfa
      fin_cases i; change a 0 ∈ a1SubB2; rw [h0]
      fin_cases x <;> simp [a1Compl] at hfa ⊢
    | meet =>
      change (⟨a1Meet (a 0).val (a 1).val⟩ : A1) ∈ a1SubB2 at hfa
      rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hfa
      fin_cases i
      · change a 0 ∈ a1SubB2; rw [h0]; fin_cases x <;> fin_cases y <;> simp [a1Meet] at hfa ⊢
      · change a 1 ∈ a1SubB2; rw [h1]; fin_cases x <;> fin_cases y <;> simp [a1Meet] at hfa ⊢
    | join =>
      change (⟨a1Join (a 0).val (a 1).val⟩ : A1) ∈ a1SubB2 at hfa
      rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hfa
      fin_cases i
      · change a 0 ∈ a1SubB2; rw [h0]; fin_cases x <;> fin_cases y <;> simp [a1Join] at hfa ⊢
      · change a 1 ∈ a1SubB2; rw [h1]; fin_cases x <;> fin_cases y <;> simp [a1Join] at hfa ⊢

@[simp] theorem a1IsoB2_toSubstructure : a1IsoB2.toSubstructure = a1SubB2 :=
  Substructure.ext fun _ ↦ Iff.rfl

@[simp] theorem mem_a1IsoB2 (x : A1) : x ∈ a1IsoB2 ↔ x.val = 2 ∨ x.val = 3 := Iff.rfl

/-- `{e, f}` is not isolated with respect to `A₁`. -/
theorem a1SubB3_not_isIsolated : ¬IsIsolated boolAlgLang a1SubB3 := by
  intro h
  have ha : (⟨0⟩ : A1) ∈ a1SubB3 :=
    h.mem_of_funMap_mem (fn := .meet) ![⟨0⟩, ⟨2⟩] (Or.inl rfl) 0
  rcases ha with ha | ha <;> simp at ha

/-- The isolated subalgebras of `A₁` are precisely `{a, b}`, `{c, d}`, and
`⊤ = {a, b, c, d, e, f}`. -/
theorem a1_isoSub_eq (B : IsoSub boolAlgLang A1) :
    B = a1IsoB1 ∨ B = a1IsoB2 ∨ B = ⊤ := by
  have hcompl : ∀ x : A1, x ∈ B → (⟨a1Compl x.val⟩ : A1) ∈ B := fun x hx ↦
    B.toSubstructure.fun_mem (f := .compl) (x := ![x]) (fun i ↦ by fin_cases i; exact hx)
  have hmeet : ∀ x y : A1, x ∈ B → y ∈ B → (⟨a1Meet x.val y.val⟩ : A1) ∈ B := fun x y hx hy ↦
    B.toSubstructure.fun_mem (f := .meet) (x := ![x, y]) (fun i ↦ by fin_cases i; exacts [hx, hy])
  have he_top : (⟨4⟩ : A1) ∈ B → B = ⊤ := fun he ↦ by
    have ha : (⟨0⟩ : A1) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .meet) ![⟨0⟩, ⟨2⟩] he 0
    have hc : (⟨2⟩ : A1) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .meet) ![⟨0⟩, ⟨2⟩] he 1
    have hb : (⟨1⟩ : A1) ∈ B := hcompl ⟨0⟩ ha
    have hd : (⟨3⟩ : A1) ∈ B := hcompl ⟨2⟩ hc
    have hf : (⟨5⟩ : A1) ∈ B := hcompl ⟨4⟩ he
    ext ⟨v⟩; fin_cases v <;> simp only [top_toSubstructure, Substructure.mem_top, iff_true]
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    · exact hf
  by_cases ha : (⟨0⟩ : A1) ∈ B
  · have hb : (⟨1⟩ : A1) ∈ B := hcompl ⟨0⟩ ha
    by_cases hc : (⟨2⟩ : A1) ∈ B
    · exact Or.inr (Or.inr (he_top (hmeet ⟨0⟩ ⟨2⟩ ha hc)))
    · by_cases hd : (⟨3⟩ : A1) ∈ B
      · exact (hc (hcompl ⟨3⟩ hd)).elim
      · by_cases he : (⟨4⟩ : A1) ∈ B
        · exact Or.inr (Or.inr (he_top he))
        · by_cases hf : (⟨5⟩ : A1) ∈ B
          · exact Or.inr (Or.inr (he_top (hcompl ⟨5⟩ hf)))
          · left; ext ⟨v⟩; fin_cases v
            · exact iff_of_true ha (Or.inl rfl)
            · exact iff_of_true hb (Or.inr rfl)
            · exact iff_of_false hc (by simp)
            · exact iff_of_false hd (by simp)
            · exact iff_of_false he (by simp)
            · exact iff_of_false hf (by simp)
  · by_cases hb : (⟨1⟩ : A1) ∈ B
    · exact (ha (hcompl ⟨1⟩ hb)).elim
    · by_cases he : (⟨4⟩ : A1) ∈ B
      · exact Or.inr (Or.inr (he_top he))
      · by_cases hf : (⟨5⟩ : A1) ∈ B
        · exact Or.inr (Or.inr (he_top (hcompl ⟨5⟩ hf)))
        · by_cases hc : (⟨2⟩ : A1) ∈ B
          · have hd : (⟨3⟩ : A1) ∈ B := hcompl ⟨2⟩ hc
            right; left; ext ⟨v⟩; fin_cases v
            · exact iff_of_false ha (by simp)
            · exact iff_of_false hb (by simp)
            · exact iff_of_true hc (Or.inl rfl)
            · exact iff_of_true hd (Or.inr rfl)
            · exact iff_of_false he (by simp)
            · exact iff_of_false hf (by simp)
          · by_cases hd : (⟨3⟩ : A1) ∈ B
            · exact (hc (hcompl ⟨3⟩ hd)).elim
            · obtain ⟨⟨v⟩, hv⟩ := B.isIsolated.nonempty
              fin_cases v
              · exact (ha hv).elim
              · exact (hb hv).elim
              · exact (hc hv).elim
              · exact (hd hv).elim
              · exact (he hv).elim
              · exact (hf hv).elim

/-- Indexed family of component algebras `B₁, B₂, B₃` of `A₁`. -/
@[expose] def a1Comp : ForkIdx → boolAlgLang.Substructure A1
  | .i1 => a1SubB1
  | .i2 => a1SubB2
  | .i3 => a1SubB3

/-- Homomorphism `φ₁₃ : B₁ → B₃` (`a ↦ e, b ↦ f`) in `A₁`. -/
def a1Phi13 : a1Comp .i1 →[boolAlgLang] a1Comp .i3 where
  toFun x := ⟨⟨if x.1.val = 0 then 4 else 5⟩, by change _ = 4 ∨ _ = 5; split_ifs <;> decide⟩
  map_fun' {n} fn a := by
    apply Subtype.ext
    cases fn with
    | compl => rcases (a 0).2 with h | h <;> simp [funMap, a1Compl, h]
    | meet =>
      rcases (a 0).2 with h0 | h0 <;> rcases (a 1).2 with h1 | h1 <;> simp [funMap, a1Meet, h0, h1]
    | join =>
      rcases (a 0).2 with h0 | h0 <;> rcases (a 1).2 with h1 | h1 <;> simp [funMap, a1Join, h0, h1]
  map_rel' r _ := nomatch r

/-- Homomorphism `φ₂₃ : B₂ → B₃` (`c ↦ e, d ↦ f`) in `A₁`. -/
def a1Phi23 : a1Comp .i2 →[boolAlgLang] a1Comp .i3 where
  toFun x := ⟨⟨if x.1.val = 2 then 4 else 5⟩, by change _ = 4 ∨ _ = 5; split_ifs <;> decide⟩
  map_fun' {n} fn a := by
    apply Subtype.ext
    cases fn with
    | compl => rcases (a 0).2 with h | h <;> simp [funMap, a1Compl, h]
    | meet =>
      rcases (a 0).2 with h0 | h0 <;> rcases (a 1).2 with h1 | h1 <;> simp [funMap, a1Meet, h0, h1]
    | join =>
      rcases (a 0).2 with h0 | h0 <;> rcases (a 1).2 with h1 | h1 <;> simp [funMap, a1Join, h0, h1]
  map_rel' r _ := nomatch r

private lemma a1_piecewise_phi13 (x : A1) :
    piecewiseFun a1Phi13 x =
      ⟨if x.val = 0 then 4 else if x.val = 1 then 5 else x.val⟩ := by
  rcases x with ⟨v⟩; match v with
  | 0 => rw [piecewiseFun_of_mem _ (show (⟨0⟩ : A1) ∈ a1Comp .i1 from Or.inl rfl)]; rfl
  | 1 => rw [piecewiseFun_of_mem _ (show (⟨1⟩ : A1) ∈ a1Comp .i1 from Or.inr rfl)]; rfl
  | 2 => rw [piecewiseFun_of_not_mem _ (by simp [a1Comp])]; rfl
  | 3 => rw [piecewiseFun_of_not_mem _ (by simp [a1Comp])]; rfl
  | 4 => rw [piecewiseFun_of_not_mem _ (by simp [a1Comp])]; rfl
  | 5 => rw [piecewiseFun_of_not_mem _ (by simp [a1Comp])]; rfl

private lemma a1_piecewise_phi23 (x : A1) :
    piecewiseFun a1Phi23 x =
      ⟨if x.val = 2 then 4 else if x.val = 3 then 5 else x.val⟩ := by
  rcases x with ⟨v⟩; match v with
  | 0 => rw [piecewiseFun_of_not_mem _ (by simp [a1Comp])]; rfl
  | 1 => rw [piecewiseFun_of_not_mem _ (by simp [a1Comp])]; rfl
  | 2 => rw [piecewiseFun_of_mem _ (show (⟨2⟩ : A1) ∈ a1Comp .i2 from Or.inl rfl)]; rfl
  | 3 => rw [piecewiseFun_of_mem _ (show (⟨3⟩ : A1) ∈ a1Comp .i2 from Or.inr rfl)]; rfl
  | 4 => rw [piecewiseFun_of_not_mem _ (by simp [a1Comp])]; rfl
  | 5 => rw [piecewiseFun_of_not_mem _ (by simp [a1Comp])]; rfl

/-- `φ₁₃ : B₁ → B₃` is a P-homomorphism with respect to `A₁`. -/
theorem a1Phi13_isPHom : IsPHom a1Comp a1Phi13 := by
  refine ⟨Or.inr rfl, (fun h ↦ nomatch h), fun _ {n} fn a ⟨k, hk, hmem⟩ ↦ ?_⟩
  have hk3 : k = .i3 := by rcases hk with rfl | rfl <;> rfl
  subst hk3
  cases fn with
  | compl =>
    change (⟨a1Compl (a 0).val⟩ : A1) ∈ a1SubB3 at hmem
    change (⟨a1Compl (a 0).val⟩ : A1) = ⟨a1Compl (piecewiseFun a1Phi13 (a 0)).val⟩
    rw [a1_piecewise_phi13]; rcases h0 : a 0 with ⟨x⟩; rw [h0] at hmem
    fin_cases x <;> simp [a1Compl] at hmem ⊢
  | meet =>
    change (⟨a1Meet (a 0).val (a 1).val⟩ : A1) ∈ a1SubB3 at hmem
    change (⟨a1Meet (a 0).val (a 1).val⟩ : A1) =
      ⟨a1Meet (piecewiseFun a1Phi13 (a 0)).val (piecewiseFun a1Phi13 (a 1)).val⟩
    rw [a1_piecewise_phi13, a1_piecewise_phi13]
    rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hmem
    fin_cases x <;> fin_cases y <;> simp [a1Meet] at hmem ⊢
  | join =>
    change (⟨a1Join (a 0).val (a 1).val⟩ : A1) ∈ a1SubB3 at hmem
    change (⟨a1Join (a 0).val (a 1).val⟩ : A1) =
      ⟨a1Join (piecewiseFun a1Phi13 (a 0)).val (piecewiseFun a1Phi13 (a 1)).val⟩
    rw [a1_piecewise_phi13, a1_piecewise_phi13]
    rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hmem
    fin_cases x <;> fin_cases y <;> simp [a1Join] at hmem ⊢

/-- `φ₂₃ : B₂ → B₃` is a P-homomorphism with respect to `A₁`. -/
theorem a1Phi23_isPHom : IsPHom a1Comp a1Phi23 := by
  refine ⟨Or.inr rfl, (fun h ↦ nomatch h), fun _ {n} fn a ⟨k, hk, hmem⟩ ↦ ?_⟩
  have hk3 : k = .i3 := by rcases hk with rfl | rfl <;> rfl
  subst hk3
  cases fn with
  | compl =>
    change (⟨a1Compl (a 0).val⟩ : A1) ∈ a1SubB3 at hmem
    change (⟨a1Compl (a 0).val⟩ : A1) = ⟨a1Compl (piecewiseFun a1Phi23 (a 0)).val⟩
    rw [a1_piecewise_phi23]; rcases h0 : a 0 with ⟨x⟩; rw [h0] at hmem
    fin_cases x <;> simp [a1Compl] at hmem ⊢
  | meet =>
    change (⟨a1Meet (a 0).val (a 1).val⟩ : A1) ∈ a1SubB3 at hmem
    change (⟨a1Meet (a 0).val (a 1).val⟩ : A1) =
      ⟨a1Meet (piecewiseFun a1Phi23 (a 0)).val (piecewiseFun a1Phi23 (a 1)).val⟩
    rw [a1_piecewise_phi23, a1_piecewise_phi23]
    rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hmem
    fin_cases x <;> fin_cases y <;> simp [a1Meet] at hmem ⊢
  | join =>
    change (⟨a1Join (a 0).val (a 1).val⟩ : A1) ∈ a1SubB3 at hmem
    change (⟨a1Join (a 0).val (a 1).val⟩ : A1) =
      ⟨a1Join (piecewiseFun a1Phi23 (a 0)).val (piecewiseFun a1Phi23 (a 1)).val⟩
    rw [a1_piecewise_phi23, a1_piecewise_phi23]
    rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hmem
    fin_cases x <;> fin_cases y <;> simp [a1Join] at hmem ⊢

end Example1

/-! ## Algebra `A₂` -/

section Example2

/-- Direct system over the chain `Fin 3` (`0 ≤ 1 ≤ 2`) with three two-element Boolean algebras
and identity transition homomorphisms. -/
abbrev a2DSHom : ∀ i j : Fin 3, i ≤ j → Bool →[boolAlgLang] Bool :=
  fun _ _ _ ↦ Hom.id boolAlgLang Bool

instance : DirectedSystem (fun _ : Fin 3 ↦ Bool) (fun _ _ h ↦ a2DSHom _ _ h) where
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

/-- Carrier of algebra `A₂` (repaired at `(b, d) ↦ d` for `∧`), indexed by `Fin 6`
(`0 = a, 1 = b, 2 = c, 3 = d, 4 = e, 5 = f`). -/
@[ext]
structure A2 where
  /-- Index in `Fin 6` (`0 = a, 1 = b, 2 = c, 3 = d, 4 = e, 5 = f`). -/
  val : Fin 6
  deriving DecidableEq

instance : Nonempty A2 := ⟨⟨0⟩⟩

instance : Finite A2 := Finite.of_injective A2.val (fun _ _ h ↦ A2.ext h)

/-- Meet operation `∧` of `A₂` (repaired at `(b, d) = (1, 3) ↦ 3 = d`). -/
@[expose] def a2Meet (x y : Fin 6) : Fin 6 :=
  (match x with
    | 0 => (![0, 0, 2, 2, 4, 4] : Fin 6 → Fin 6)
    | 1 => ![0, 1, 2, 3, 4, 5]
    | 2 => ![2, 2, 2, 2, 4, 4]
    | 3 => ![2, 3, 2, 3, 4, 5]
    | 4 => ![4, 4, 4, 4, 4, 4]
    | 5 => ![4, 5, 4, 5, 4, 5]) y

/-- Join operation `∨` of `A₂`. -/
@[expose] def a2Join (x y : Fin 6) : Fin 6 :=
  (match x with
    | 0 => (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 6)
    | 1 => ![1, 1, 3, 3, 5, 5]
    | 2 => ![2, 3, 2, 3, 4, 5]
    | 3 => ![3, 3, 3, 3, 5, 5]
    | 4 => ![4, 5, 4, 5, 4, 5]
    | 5 => ![5, 5, 5, 5, 5, 5]) y

/-- Complement operation `'` of `A₂`. -/
@[expose] def a2Compl (x : Fin 6) : Fin 6 :=
  (![1, 0, 3, 2, 5, 4] : Fin 6 → Fin 6) x

instance instBoolAlgA2 : boolAlgLang.Structure A2 where
  funMap
    | .compl, a => ⟨a2Compl (a 0).val⟩
    | .meet, a => ⟨a2Meet (a 0).val (a 1).val⟩
    | .join, a => ⟨a2Join (a 0).val (a 1).val⟩
  RelMap r _ := nomatch r

private def a2ToPS (x : A2) : PlonkaSum (L := boolAlgLang) (fun _ : Fin 3 ↦ Bool) a2DSHom :=
  match x.val with
  | 0 => PlonkaSum.mk' 0 false
  | 1 => PlonkaSum.mk' 0 true
  | 2 => PlonkaSum.mk' 1 false
  | 3 => PlonkaSum.mk' 1 true
  | 4 => PlonkaSum.mk' 2 false
  | 5 => PlonkaSum.mk' 2 true

private def a2OfPS (p : PlonkaSum (L := boolAlgLang) (fun _ : Fin 3 ↦ Bool) a2DSHom) : A2 :=
  match p.fst, p.snd with
  | 0, false => ⟨0⟩
  | 0, true => ⟨1⟩
  | 1, false => ⟨2⟩
  | 1, true => ⟨3⟩
  | 2, false => ⟨4⟩
  | 2, true => ⟨5⟩

/-- `A₂` is isomorphic to the Płonka sum over the 3-element chain. -/
def a2EquivPlonkaSum :
    A2 ≃[boolAlgLang] PlonkaSum (L := boolAlgLang) (fun _ : Fin 3 ↦ Bool) a2DSHom where
  toFun := a2ToPS
  invFun := a2OfPS
  left_inv x := by rcases x with ⟨v⟩; fin_cases v <;> rfl
  right_inv p := by rcases p with ⟨⟨i, b⟩⟩; fin_cases i <;> cases b <;> rfl
  map_fun' {n} fn a := by
    cases n with
    | zero => exact isEmptyElim fn
    | succ k =>
      refine plonkaSum_const_ext ?_ ?_
      · rw [PlonkaSum.funMap_fst]
        cases fn with
        | compl =>
          rw [finset_sup'_fin1]; change (a2ToPS ⟨a2Compl (a 0).val⟩).fst = (a2ToPS (a 0)).fst
          rcases a 0 with ⟨x⟩; fin_cases x <;> rfl
        | meet =>
          rw [finset_sup'_fin2]
          change (a2ToPS ⟨a2Meet (a 0).val (a 1).val⟩).fst = (a2ToPS (a 0)).fst ⊔ (a2ToPS (a 1)).fst
          rcases a 0 with ⟨x⟩; rcases a 1 with ⟨y⟩; fin_cases x <;> fin_cases y <;> rfl
        | join =>
          rw [finset_sup'_fin2]
          change (a2ToPS ⟨a2Join (a 0).val (a 1).val⟩).fst = (a2ToPS (a 0)).fst ⊔ (a2ToPS (a 1)).fst
          rcases a 0 with ⟨x⟩; rcases a 1 with ⟨y⟩; fin_cases x <;> fin_cases y <;> rfl
      · rw [PlonkaSum.funMap_eq]
        cases fn with
        | compl =>
          change (a2ToPS ⟨a2Compl (a 0).val⟩).snd = !(a2ToPS (a 0)).snd
          rcases a 0 with ⟨x⟩; fin_cases x <;> rfl
        | meet =>
          change (a2ToPS ⟨a2Meet (a 0).val (a 1).val⟩).snd =
            ((a2ToPS (a 0)).snd && (a2ToPS (a 1)).snd)
          rcases a 0 with ⟨x⟩; rcases a 1 with ⟨y⟩; fin_cases x <;> fin_cases y <;> rfl
        | join =>
          change (a2ToPS ⟨a2Join (a 0).val (a 1).val⟩).snd =
            ((a2ToPS (a 0)).snd || (a2ToPS (a 1)).snd)
          rcases a 0 with ⟨x⟩; rcases a 1 with ⟨y⟩; fin_cases x <;> fin_cases y <;> rfl
  map_rel' r _ := nomatch r

/-- `A₂` is a non-trivial Płonka sum. -/
theorem a2_isNontrivialPlonkaSum : IsNontrivialPlonkaSum boolAlgLang A2 :=
  isNontrivialPlonkaSum_of_equiv_plonkaSum a2EquivPlonkaSum.symm

/-- Subalgebra `B₁ = {a, b}` of `A₂`. -/
def a2SubB1 : boolAlgLang.Substructure A2 where
  carrier := {x : A2 | x.val = 0 ∨ x.val = 1}
  fun_mem {n} fn a ha := by
    cases fn with
    | compl => rcases ha 0 with h | h <;> simp [funMap, a2Compl, h]
    | meet =>
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a2Meet, h0, h1]
    | join =>
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a2Join, h0, h1]

@[simp] theorem mem_a2SubB1 (x : A2) : x ∈ a2SubB1 ↔ x.val = 0 ∨ x.val = 1 := Iff.rfl

/-- Subalgebra `B₂ = {c, d}` of `A₂`. -/
def a2SubB2 : boolAlgLang.Substructure A2 where
  carrier := {x : A2 | x.val = 2 ∨ x.val = 3}
  fun_mem {n} fn a ha := by
    cases fn with
    | compl => rcases ha 0 with h | h <;> simp [funMap, a2Compl, h]
    | meet =>
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a2Meet, h0, h1]
    | join =>
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a2Join, h0, h1]

@[simp] theorem mem_a2SubB2 (x : A2) : x ∈ a2SubB2 ↔ x.val = 2 ∨ x.val = 3 := Iff.rfl

/-- Subalgebra `B₃ = {e, f}` of `A₂`. -/
def a2SubB3 : boolAlgLang.Substructure A2 where
  carrier := {x : A2 | x.val = 4 ∨ x.val = 5}
  fun_mem {n} fn a ha := by
    cases fn with
    | compl => rcases ha 0 with h | h <;> simp [funMap, a2Compl, h]
    | meet =>
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a2Meet, h0, h1]
    | join =>
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a2Join, h0, h1]

@[simp] theorem mem_a2SubB3 (x : A2) : x ∈ a2SubB3 ↔ x.val = 4 ∨ x.val = 5 := Iff.rfl

/-- Subalgebra `{a, b, c, d}` of `A₂`. -/
def a2SubB12 : boolAlgLang.Substructure A2 where
  carrier := {x : A2 | x.val.1 < 4}
  fun_mem {n} fn a ha := by
    cases fn with
    | compl =>
      have h0 := ha 0; rcases hx : a 0 with ⟨x⟩; rw [hx] at h0
      fin_cases x <;> simp [funMap, a2Compl, hx] at h0 ⊢
    | meet =>
      have h0 := ha 0; have h1 := ha 1
      rcases hx : a 0 with ⟨x⟩; rcases hy : a 1 with ⟨y⟩; rw [hx] at h0; rw [hy] at h1
      fin_cases x <;> fin_cases y <;> simp [funMap, a2Meet, hx, hy] at h0 h1 ⊢
    | join =>
      have h0 := ha 0; have h1 := ha 1
      rcases hx : a 0 with ⟨x⟩; rcases hy : a 1 with ⟨y⟩; rw [hx] at h0; rw [hy] at h1
      fin_cases x <;> fin_cases y <;> simp [funMap, a2Join, hx, hy] at h0 h1 ⊢

@[simp] theorem mem_a2SubB12 (x : A2) : x ∈ a2SubB12 ↔ x.val.1 < 4 := Iff.rfl

/-- Isolated subalgebra `{a, b}` of `A₂`. -/
def a2Iso1 : IsoSub boolAlgLang A2 where
  toSubstructure := a2SubB1
  isIsolated := isIsolated_of_mem_of_funMap_mem ⟨⟨0⟩, Or.inl rfl⟩ fun {n} fn a hfa i ↦ by
    cases fn with
    | compl =>
      change (⟨a2Compl (a 0).val⟩ : A2) ∈ a2SubB1 at hfa
      rcases h0 : a 0 with ⟨x⟩; rw [h0] at hfa
      fin_cases i; change a 0 ∈ a2SubB1; rw [h0]
      fin_cases x <;> simp [a2Compl] at hfa ⊢
    | meet =>
      change (⟨a2Meet (a 0).val (a 1).val⟩ : A2) ∈ a2SubB1 at hfa
      rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hfa
      fin_cases i
      · change a 0 ∈ a2SubB1; rw [h0]; fin_cases x <;> fin_cases y <;> simp [a2Meet] at hfa ⊢
      · change a 1 ∈ a2SubB1; rw [h1]; fin_cases x <;> fin_cases y <;> simp [a2Meet] at hfa ⊢
    | join =>
      change (⟨a2Join (a 0).val (a 1).val⟩ : A2) ∈ a2SubB1 at hfa
      rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hfa
      fin_cases i
      · change a 0 ∈ a2SubB1; rw [h0]; fin_cases x <;> fin_cases y <;> simp [a2Join] at hfa ⊢
      · change a 1 ∈ a2SubB1; rw [h1]; fin_cases x <;> fin_cases y <;> simp [a2Join] at hfa ⊢

@[simp] theorem a2Iso1_toSubstructure : a2Iso1.toSubstructure = a2SubB1 :=
  Substructure.ext fun _ ↦ Iff.rfl

@[simp] theorem mem_a2Iso1 (x : A2) : x ∈ a2Iso1 ↔ x.val = 0 ∨ x.val = 1 := Iff.rfl

/-- Isolated subalgebra `{a, b, c, d}` of `A₂`. -/
def a2Iso2 : IsoSub boolAlgLang A2 where
  toSubstructure := a2SubB12
  isIsolated :=
    isIsolated_of_mem_of_funMap_mem ⟨⟨0⟩, show (0 : Fin 6).1 < 4 by decide⟩ fun {n} fn a hfa i ↦ by
      cases fn with
      | compl =>
        change (⟨a2Compl (a 0).val⟩ : A2) ∈ a2SubB12 at hfa
        rcases h0 : a 0 with ⟨x⟩; rw [h0] at hfa
        fin_cases i; change a 0 ∈ a2SubB12; rw [h0]
        fin_cases x <;> simp [a2Compl] at hfa ⊢
      | meet =>
        change (⟨a2Meet (a 0).val (a 1).val⟩ : A2) ∈ a2SubB12 at hfa
        rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hfa
        fin_cases i
        · change a 0 ∈ a2SubB12; rw [h0]; fin_cases x <;> fin_cases y <;> simp [a2Meet] at hfa ⊢
        · change a 1 ∈ a2SubB12; rw [h1]; fin_cases x <;> fin_cases y <;> simp [a2Meet] at hfa ⊢
      | join =>
        change (⟨a2Join (a 0).val (a 1).val⟩ : A2) ∈ a2SubB12 at hfa
        rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hfa
        fin_cases i
        · change a 0 ∈ a2SubB12; rw [h0]; fin_cases x <;> fin_cases y <;> simp [a2Join] at hfa ⊢
        · change a 1 ∈ a2SubB12; rw [h1]; fin_cases x <;> fin_cases y <;> simp [a2Join] at hfa ⊢

@[simp] theorem a2Iso2_toSubstructure : a2Iso2.toSubstructure = a2SubB12 :=
  Substructure.ext fun _ ↦ Iff.rfl

@[simp] theorem mem_a2Iso2 (x : A2) : x ∈ a2Iso2 ↔ x.val.1 < 4 := Iff.rfl

/-- `{c, d}` is not isolated with respect to `A₂`. -/
theorem a2SubB2_not_isIsolated : ¬IsIsolated boolAlgLang a2SubB2 := by
  intro h
  have ha : (⟨0⟩ : A2) ∈ a2SubB2 :=
    h.mem_of_funMap_mem (fn := .meet) ![⟨0⟩, ⟨2⟩] (Or.inl rfl) 0
  rcases ha with ha | ha <;> simp at ha

/-- `{e, f}` is not isolated with respect to `A₂`. -/
theorem a2SubB3_not_isIsolated : ¬IsIsolated boolAlgLang a2SubB3 := by
  intro h
  have ha : (⟨0⟩ : A2) ∈ a2SubB3 :=
    h.mem_of_funMap_mem (fn := .meet) ![⟨0⟩, ⟨4⟩] (Or.inl rfl) 0
  rcases ha with ha | ha <;> simp at ha

/-- The isolated subalgebras of `A₂` are precisely `{a, b}`, `{a, b, c, d}`, and
`⊤ = {a, b, c, d, e, f}`. -/
theorem a2_isoSub_eq (B : IsoSub boolAlgLang A2) :
    B = a2Iso1 ∨ B = a2Iso2 ∨ B = ⊤ := by
  have hcompl : ∀ x : A2, x ∈ B → (⟨a2Compl x.val⟩ : A2) ∈ B := fun x hx ↦
    B.toSubstructure.fun_mem (f := .compl) (x := ![x]) (fun i ↦ by fin_cases i; exact hx)
  have he_top : (⟨4⟩ : A2) ∈ B → B = ⊤ := fun he ↦ by
    have ha : (⟨0⟩ : A2) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .meet) ![⟨0⟩, ⟨4⟩] he 0
    have hc : (⟨2⟩ : A2) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .meet) ![⟨2⟩, ⟨4⟩] he 0
    have hb : (⟨1⟩ : A2) ∈ B := hcompl ⟨0⟩ ha
    have hd : (⟨3⟩ : A2) ∈ B := hcompl ⟨2⟩ hc
    have hf : (⟨5⟩ : A2) ∈ B := hcompl ⟨4⟩ he
    ext ⟨v⟩; fin_cases v <;> simp only [top_toSubstructure, Substructure.mem_top, iff_true]
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    · exact hf
  by_cases he : (⟨4⟩ : A2) ∈ B
  · exact Or.inr (Or.inr (he_top he))
  · by_cases hf : (⟨5⟩ : A2) ∈ B
    · exact Or.inr (Or.inr (he_top (hcompl ⟨5⟩ hf)))
    · by_cases hc : (⟨2⟩ : A2) ∈ B
      · have ha : (⟨0⟩ : A2) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .meet) ![⟨0⟩, ⟨2⟩] hc 0
        have hb : (⟨1⟩ : A2) ∈ B := hcompl ⟨0⟩ ha
        have hd : (⟨3⟩ : A2) ∈ B := hcompl ⟨2⟩ hc
        right; left; ext ⟨v⟩; fin_cases v
        · exact iff_of_true ha (by simp)
        · exact iff_of_true hb (by simp)
        · exact iff_of_true hc (by simp)
        · exact iff_of_true hd (by simp)
        · exact iff_of_false he (by simp)
        · exact iff_of_false hf (by simp)
      · by_cases hd : (⟨3⟩ : A2) ∈ B
        · exact (hc (hcompl ⟨3⟩ hd)).elim
        · by_cases ha : (⟨0⟩ : A2) ∈ B
          · have hb : (⟨1⟩ : A2) ∈ B := hcompl ⟨0⟩ ha
            left; ext ⟨v⟩; fin_cases v
            · exact iff_of_true ha (Or.inl rfl)
            · exact iff_of_true hb (Or.inr rfl)
            · exact iff_of_false hc (by simp)
            · exact iff_of_false hd (by simp)
            · exact iff_of_false he (by simp)
            · exact iff_of_false hf (by simp)
          · by_cases hb : (⟨1⟩ : A2) ∈ B
            · exact (ha (hcompl ⟨1⟩ hb)).elim
            · obtain ⟨⟨v⟩, hv⟩ := B.isIsolated.nonempty
              fin_cases v
              · exact (ha hv).elim
              · exact (hb hv).elim
              · exact (hc hv).elim
              · exact (hd hv).elim
              · exact (he hv).elim
              · exact (hf hv).elim

/-- Indexed family of component algebras `B₁, B₂, B₃` of `A₂`. -/
@[expose] def a2Comp : Fin 3 → boolAlgLang.Substructure A2
  | 0 => a2SubB1
  | 1 => a2SubB2
  | 2 => a2SubB3

/-- Homomorphism `φ₁₂ : B₁ → B₂` (`a ↦ c, b ↦ d`) in `A₂`. -/
def a2Phi12 : a2Comp 0 →[boolAlgLang] a2Comp 1 where
  toFun x := ⟨⟨if x.1.val = 0 then 2 else 3⟩, by change _ = 2 ∨ _ = 3; split_ifs <;> decide⟩
  map_fun' {n} fn a := by
    apply Subtype.ext
    cases fn with
    | compl => rcases (a 0).2 with h | h <;> simp [funMap, a2Compl, h]
    | meet =>
      rcases (a 0).2 with h0 | h0 <;> rcases (a 1).2 with h1 | h1 <;> simp [funMap, a2Meet, h0, h1]
    | join =>
      rcases (a 0).2 with h0 | h0 <;> rcases (a 1).2 with h1 | h1 <;> simp [funMap, a2Join, h0, h1]
  map_rel' r _ := nomatch r

/-- Homomorphism `φ₂₃ : B₂ → B₃` (`c ↦ e, d ↦ f`) in `A₂`. -/
def a2Phi23 : a2Comp 1 →[boolAlgLang] a2Comp 2 where
  toFun x := ⟨⟨if x.1.val = 2 then 4 else 5⟩, by change _ = 4 ∨ _ = 5; split_ifs <;> decide⟩
  map_fun' {n} fn a := by
    apply Subtype.ext
    cases fn with
    | compl => rcases (a 0).2 with h | h <;> simp [funMap, a2Compl, h]
    | meet =>
      rcases (a 0).2 with h0 | h0 <;> rcases (a 1).2 with h1 | h1 <;> simp [funMap, a2Meet, h0, h1]
    | join =>
      rcases (a 0).2 with h0 | h0 <;> rcases (a 1).2 with h1 | h1 <;> simp [funMap, a2Join, h0, h1]
  map_rel' r _ := nomatch r

private lemma a2_piecewise_phi12 (x : A2) :
    piecewiseFun a2Phi12 x =
      ⟨if x.val = 0 then 2 else if x.val = 1 then 3 else x.val⟩ := by
  rcases x with ⟨v⟩; match v with
  | 0 => rw [piecewiseFun_of_mem _ (show (⟨0⟩ : A2) ∈ a2Comp 0 from Or.inl rfl)]; rfl
  | 1 => rw [piecewiseFun_of_mem _ (show (⟨1⟩ : A2) ∈ a2Comp 0 from Or.inr rfl)]; rfl
  | 2 => rw [piecewiseFun_of_not_mem _ (by simp [a2Comp])]; rfl
  | 3 => rw [piecewiseFun_of_not_mem _ (by simp [a2Comp])]; rfl
  | 4 => rw [piecewiseFun_of_not_mem _ (by simp [a2Comp])]; rfl
  | 5 => rw [piecewiseFun_of_not_mem _ (by simp [a2Comp])]; rfl

private lemma a2_piecewise_phi23 (x : A2) :
    piecewiseFun a2Phi23 x =
      ⟨if x.val = 2 then 4 else if x.val = 3 then 5 else x.val⟩ := by
  rcases x with ⟨v⟩; match v with
  | 0 => rw [piecewiseFun_of_not_mem _ (by simp [a2Comp])]; rfl
  | 1 => rw [piecewiseFun_of_not_mem _ (by simp [a2Comp])]; rfl
  | 2 => rw [piecewiseFun_of_mem _ (show (⟨2⟩ : A2) ∈ a2Comp 1 from Or.inl rfl)]; rfl
  | 3 => rw [piecewiseFun_of_mem _ (show (⟨3⟩ : A2) ∈ a2Comp 1 from Or.inr rfl)]; rfl
  | 4 => rw [piecewiseFun_of_not_mem _ (by simp [a2Comp])]; rfl
  | 5 => rw [piecewiseFun_of_not_mem _ (by simp [a2Comp])]; rfl

/-- `φ₁₂ : B₁ → B₂` is a P-homomorphism with respect to `A₂`. -/
theorem a2Phi12_isPHom : IsPHom a2Comp a2Phi12 := by
  refine ⟨by decide, fun h ↦ absurd h (by decide), fun _ {n} fn a ⟨k, hk, hmem⟩ ↦ ?_⟩
  have hmem' : 2 ≤ (funMap fn a).val.1 := by
    fin_cases k
    · exact absurd hk (by decide)
    · rcases hmem with h | h <;> simp [h]
    · rcases hmem with h | h <;> simp [h]
  cases fn with
  | compl =>
    change 2 ≤ (a2Compl (a 0).val).1 at hmem'
    change (⟨a2Compl (a 0).val⟩ : A2) = ⟨a2Compl (piecewiseFun a2Phi12 (a 0)).val⟩
    rw [a2_piecewise_phi12]; rcases h0 : a 0 with ⟨x⟩; rw [h0] at hmem'
    fin_cases x <;> simp [a2Compl] at hmem' ⊢
  | meet =>
    change 2 ≤ (a2Meet (a 0).val (a 1).val).1 at hmem'
    change (⟨a2Meet (a 0).val (a 1).val⟩ : A2) =
      ⟨a2Meet (piecewiseFun a2Phi12 (a 0)).val (piecewiseFun a2Phi12 (a 1)).val⟩
    rw [a2_piecewise_phi12, a2_piecewise_phi12]
    rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hmem'
    fin_cases x <;> fin_cases y <;> simp [a2Meet] at hmem' ⊢
  | join =>
    change 2 ≤ (a2Join (a 0).val (a 1).val).1 at hmem'
    change (⟨a2Join (a 0).val (a 1).val⟩ : A2) =
      ⟨a2Join (piecewiseFun a2Phi12 (a 0)).val (piecewiseFun a2Phi12 (a 1)).val⟩
    rw [a2_piecewise_phi12, a2_piecewise_phi12]
    rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hmem'
    fin_cases x <;> fin_cases y <;> simp [a2Join] at hmem' ⊢

/-- `φ₂₃ : B₂ → B₃` is a P-homomorphism with respect to `A₂`. -/
theorem a2Phi23_isPHom : IsPHom a2Comp a2Phi23 := by
  refine ⟨by decide, fun h ↦ absurd h (by decide), fun _ {n} fn a ⟨k, hk, hmem⟩ ↦ ?_⟩
  have hk2 : k = 2 := by fin_cases k <;> simp_all
  subst hk2
  cases fn with
  | compl =>
    change (⟨a2Compl (a 0).val⟩ : A2) ∈ a2SubB3 at hmem
    change (⟨a2Compl (a 0).val⟩ : A2) = ⟨a2Compl (piecewiseFun a2Phi23 (a 0)).val⟩
    rw [a2_piecewise_phi23]; rcases h0 : a 0 with ⟨x⟩; rw [h0] at hmem
    fin_cases x <;> simp [a2Compl] at hmem ⊢
  | meet =>
    change (⟨a2Meet (a 0).val (a 1).val⟩ : A2) ∈ a2SubB3 at hmem
    change (⟨a2Meet (a 0).val (a 1).val⟩ : A2) =
      ⟨a2Meet (piecewiseFun a2Phi23 (a 0)).val (piecewiseFun a2Phi23 (a 1)).val⟩
    rw [a2_piecewise_phi23, a2_piecewise_phi23]
    rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hmem
    fin_cases x <;> fin_cases y <;> simp [a2Meet] at hmem ⊢
  | join =>
    change (⟨a2Join (a 0).val (a 1).val⟩ : A2) ∈ a2SubB3 at hmem
    change (⟨a2Join (a 0).val (a 1).val⟩ : A2) =
      ⟨a2Join (piecewiseFun a2Phi23 (a 0)).val (piecewiseFun a2Phi23 (a 1)).val⟩
    rw [a2_piecewise_phi23, a2_piecewise_phi23]
    rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hmem
    fin_cases x <;> fin_cases y <;> simp [a2Join] at hmem ⊢

end Example2

/-! ## Algebra `A₃` -/

section Example3

/-- Carrier of algebra `A₃`, indexed by `Fin 4` (`0 = a, 1 = b, 2 = c, 3 = d`). -/
@[ext]
structure A3 where
  /-- Index in `Fin 4` (`0 = a, 1 = b, 2 = c, 3 = d`). -/
  val : Fin 4
  deriving DecidableEq

instance : Nonempty A3 := ⟨⟨0⟩⟩

instance : Finite A3 := Finite.of_injective A3.val (fun _ _ h ↦ A3.ext h)

/-- Meet operation `∧` of `A₃`. -/
@[expose] def a3Meet (x y : Fin 4) : Fin 4 :=
  (match x with
    | 0 => (![0, 0, 2, 2] : Fin 4 → Fin 4)
    | 1 => ![0, 1, 2, 2]
    | 2 => ![2, 2, 2, 2]
    | 3 => ![2, 2, 2, 3]) y

/-- Join operation `∨` of `A₃`. -/
@[expose] def a3Join (x y : Fin 4) : Fin 4 :=
  (match x with
    | 0 => (![0, 1, 2, 3] : Fin 4 → Fin 4)
    | 1 => ![1, 1, 2, 3]
    | 2 => ![2, 2, 2, 3]
    | 3 => ![3, 3, 3, 3]) y

/-- Complement operation `'` of `A₃`. -/
@[expose] def a3Compl (x : Fin 4) : Fin 4 :=
  (![1, 0, 3, 2] : Fin 4 → Fin 4) x

instance instBoolAlgA3 : boolAlgLang.Structure A3 where
  funMap
    | .compl, a => ⟨a3Compl (a 0).val⟩
    | .meet, a => ⟨a3Meet (a 0).val (a 1).val⟩
    | .join, a => ⟨a3Join (a 0).val (a 1).val⟩
  RelMap r _ := nomatch r

instance : Finite (IsoSub boolAlgLang A3) := fin_isoSub_finite

/-- Subalgebra `B₁ = {a, b}` of `A₃`. -/
def a3SubB1 : boolAlgLang.Substructure A3 where
  carrier := {x : A3 | x.val = 0 ∨ x.val = 1}
  fun_mem {n} fn a ha := by
    cases fn with
    | compl => rcases ha 0 with h | h <;> simp [funMap, a3Compl, h]
    | meet =>
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a3Meet, h0, h1]
    | join =>
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a3Join, h0, h1]

@[simp] theorem mem_a3SubB1 (x : A3) : x ∈ a3SubB1 ↔ x.val = 0 ∨ x.val = 1 := Iff.rfl

/-- Subalgebra `B₂ = {c, d}` of `A₃`. -/
def a3SubB2 : boolAlgLang.Substructure A3 where
  carrier := {x : A3 | x.val = 2 ∨ x.val = 3}
  fun_mem {n} fn a ha := by
    cases fn with
    | compl => rcases ha 0 with h | h <;> simp [funMap, a3Compl, h]
    | meet =>
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a3Meet, h0, h1]
    | join =>
      rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> simp [funMap, a3Join, h0, h1]

@[simp] theorem mem_a3SubB2 (x : A3) : x ∈ a3SubB2 ↔ x.val = 2 ∨ x.val = 3 := Iff.rfl

/-- Isolated subalgebra `{a, b}` of `A₃`. -/
def a3IsoB1 : IsoSub boolAlgLang A3 where
  toSubstructure := a3SubB1
  isIsolated := isIsolated_of_mem_of_funMap_mem ⟨⟨0⟩, Or.inl rfl⟩ fun {n} fn a hfa i ↦ by
    cases fn with
    | compl =>
      change (⟨a3Compl (a 0).val⟩ : A3) ∈ a3SubB1 at hfa
      rcases h0 : a 0 with ⟨x⟩; rw [h0] at hfa
      fin_cases i; change a 0 ∈ a3SubB1; rw [h0]
      fin_cases x <;> simp [a3Compl] at hfa ⊢
    | meet =>
      change (⟨a3Meet (a 0).val (a 1).val⟩ : A3) ∈ a3SubB1 at hfa
      rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hfa
      fin_cases i
      · change a 0 ∈ a3SubB1; rw [h0]; fin_cases x <;> fin_cases y <;> simp [a3Meet] at hfa ⊢
      · change a 1 ∈ a3SubB1; rw [h1]; fin_cases x <;> fin_cases y <;> simp [a3Meet] at hfa ⊢
    | join =>
      change (⟨a3Join (a 0).val (a 1).val⟩ : A3) ∈ a3SubB1 at hfa
      rcases h0 : a 0 with ⟨x⟩; rcases h1 : a 1 with ⟨y⟩; rw [h0, h1] at hfa
      fin_cases i
      · change a 0 ∈ a3SubB1; rw [h0]; fin_cases x <;> fin_cases y <;> simp [a3Join] at hfa ⊢
      · change a 1 ∈ a3SubB1; rw [h1]; fin_cases x <;> fin_cases y <;> simp [a3Join] at hfa ⊢

@[simp] theorem a3IsoB1_toSubstructure : a3IsoB1.toSubstructure = a3SubB1 :=
  Substructure.ext fun _ ↦ Iff.rfl

@[simp] theorem mem_a3IsoB1 (x : A3) : x ∈ a3IsoB1 ↔ x.val = 0 ∨ x.val = 1 := Iff.rfl

/-- The isolated subalgebras of `A₃` are precisely `{a, b}` and `⊤`. -/
theorem a3_isoSub_eq (B : IsoSub boolAlgLang A3) :
    B = a3IsoB1 ∨ B = ⊤ := by
  have hcompl : ∀ x : A3, x ∈ B → (⟨a3Compl x.val⟩ : A3) ∈ B := fun x hx ↦
    B.toSubstructure.fun_mem (f := .compl) (x := ![x]) (fun i ↦ by fin_cases i; exact hx)
  have hc_top : (⟨2⟩ : A3) ∈ B → B = ⊤ := fun hc ↦ by
    have ha : (⟨0⟩ : A3) ∈ B := B.isIsolated.mem_of_funMap_mem (fn := .meet) ![⟨0⟩, ⟨2⟩] hc 0
    have hb : (⟨1⟩ : A3) ∈ B := hcompl ⟨0⟩ ha
    have hd : (⟨3⟩ : A3) ∈ B := hcompl ⟨2⟩ hc
    ext ⟨v⟩; fin_cases v <;> simp only [top_toSubstructure, Substructure.mem_top, iff_true]
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  by_cases hc : (⟨2⟩ : A3) ∈ B
  · exact Or.inr (hc_top hc)
  · by_cases hd : (⟨3⟩ : A3) ∈ B
    · exact Or.inr (hc_top (hcompl ⟨3⟩ hd))
    · by_cases ha : (⟨0⟩ : A3) ∈ B
      · have hb : (⟨1⟩ : A3) ∈ B := hcompl ⟨0⟩ ha
        left; ext ⟨v⟩; fin_cases v
        · exact iff_of_true ha (Or.inl rfl)
        · exact iff_of_true hb (Or.inr rfl)
        · exact iff_of_false hc (by simp)
        · exact iff_of_false hd (by simp)
      · by_cases hb : (⟨1⟩ : A3) ∈ B
        · exact (ha (hcompl ⟨1⟩ hb)).elim
        · obtain ⟨⟨v⟩, hv⟩ := B.isIsolated.nonempty
          fin_cases v
          · exact (ha hv).elim
          · exact (hb hv).elim
          · exact (hc hv).elim
          · exact (hd hv).elim

/-- Indexed family `0 ↦ B₁, 1 ↦ B₂` for `A₃`. -/
@[expose] def a3Comp : Fin 2 → boolAlgLang.Substructure A3
  | 0 => a3SubB1
  | 1 => a3SubB2

/-- Constant function `φ₁₂(a) = c, φ₁₂(b) = c` from `B₁` to `B₂` in `A₃`. -/
def a3Phi12Fun (_ : a3SubB1) : a3SubB2 := ⟨⟨2⟩, Or.inl rfl⟩

/-- Function `χ(a) = d, χ(b) = c` from `B₁` to `B₂` in `A₃`. -/
def a3ChiFun (x : a3SubB1) : a3SubB2 :=
  ⟨⟨if x.1.val = 0 then 3 else 2⟩, by change _ = 2 ∨ _ = 3; split_ifs <;> decide⟩

/-- Constant function `a ↦ d, b ↦ d` from `B₁` to `B₂` in `A₃`. -/
def a3ConstDFun (_ : a3SubB1) : a3SubB2 := ⟨⟨3⟩, Or.inr rfl⟩

/-- `φ₁₂` (`a ↦ c, b ↦ c`) is not a homomorphism (`φ₁₂(a') = c ≠ d = φ₁₂(a)'`). -/
theorem a3Phi12_not_hom :
    ¬∃ f : a3SubB1 →[boolAlgLang] a3SubB2, ∀ x, f x = a3Phi12Fun x := by
  rintro ⟨f, hf⟩
  have h := f.map_fun (f := .compl) ![⟨⟨0⟩, Or.inl rfl⟩]
  have hval := congrArg (fun z : a3SubB2 ↦ z.1.val) h
  change (f ⟨⟨a3Compl 0⟩, _⟩).1.val = a3Compl (f ⟨⟨0⟩, Or.inl rfl⟩).1.val at hval
  simp only [hf, a3Phi12Fun] at hval
  exact (by decide : (2 : Fin 4) ≠ 3) hval

/-- The constant map `a, b ↦ d` is not a homomorphism (fails on `'`). -/
theorem a3ConstD_not_hom :
    ¬∃ f : a3SubB1 →[boolAlgLang] a3SubB2, ∀ x, f x = a3ConstDFun x := by
  rintro ⟨f, hf⟩
  have h := f.map_fun (f := .compl) ![⟨⟨0⟩, Or.inl rfl⟩]
  have hval := congrArg (fun z : a3SubB2 ↦ z.1.val) h
  change (f ⟨⟨a3Compl 0⟩, _⟩).1.val = a3Compl (f ⟨⟨0⟩, Or.inl rfl⟩).1.val at hval
  simp only [hf, a3ConstDFun] at hval
  exact (by decide : (3 : Fin 4) ≠ 2) hval

/-- `χ` (`a ↦ d, b ↦ c`) is not a homomorphism (`χ(a ∧ b) = d ≠ c = χ(a) ∧ χ(b)`). -/
theorem a3Chi_not_hom :
    ¬∃ f : a3SubB1 →[boolAlgLang] a3SubB2, ∀ x, f x = a3ChiFun x := by
  rintro ⟨f, hf⟩
  have h := f.map_fun (f := .meet) ![⟨⟨0⟩, Or.inl rfl⟩, ⟨⟨1⟩, Or.inr rfl⟩]
  have hval := congrArg (fun z : a3SubB2 ↦ z.1.val) h
  change (f ⟨⟨a3Meet 0 1⟩, _⟩).1.val =
    a3Meet (f ⟨⟨0⟩, Or.inl rfl⟩).1.val (f ⟨⟨1⟩, Or.inr rfl⟩).1.val at hval
  simp only [hf, a3ChiFun] at hval
  exact (by decide : (3 : Fin 4) ≠ 2) hval

/-- `ψ : B₁ → B₂` (`a ↦ c, b ↦ d`) is a homomorphism in `A₃`. -/
def a3Psi : a3SubB1 →[boolAlgLang] a3SubB2 where
  toFun x := ⟨⟨if x.1.val = 0 then 2 else 3⟩, by change _ = 2 ∨ _ = 3; split_ifs <;> decide⟩
  map_fun' {n} fn a := by
    apply Subtype.ext
    cases fn with
    | compl => rcases (a 0).2 with h | h <;> simp [funMap, a3Compl, h]
    | meet =>
      rcases (a 0).2 with h0 | h0 <;> rcases (a 1).2 with h1 | h1 <;> simp [funMap, a3Meet, h0, h1]
    | join =>
      rcases (a 0).2 with h0 | h0 <;> rcases (a 1).2 with h1 | h1 <;> simp [funMap, a3Join, h0, h1]
  map_rel' r _ := nomatch r

/-- `ψ` is the unique homomorphism from `B₁` to `B₂` in `A₃`. -/
theorem a3_hom_eq_psi (f : a3SubB1 →[boolAlgLang] a3SubB2) : f = a3Psi := by
  have ha : f ⟨⟨0⟩, Or.inl rfl⟩ = ⟨⟨2⟩, Or.inl rfl⟩ := by
    rcases (f ⟨⟨0⟩, Or.inl rfl⟩).2 with h0 | h0
    · exact Subtype.ext (A3.ext h0)
    · exfalso
      rcases (f ⟨⟨1⟩, Or.inr rfl⟩).2 with h1 | h1
      · refine a3Chi_not_hom ⟨f, fun ⟨⟨v⟩, hv⟩ ↦ ?_⟩
        rcases hv with h | h <;> (dsimp only at h; subst h; exact Subtype.ext (A3.ext ‹_›))
      · refine a3ConstD_not_hom ⟨f, fun ⟨⟨v⟩, hv⟩ ↦ ?_⟩
        rcases hv with h | h <;> (dsimp only at h; subst h; exact Subtype.ext (A3.ext ‹_›))
  have hb : f ⟨⟨1⟩, Or.inr rfl⟩ = ⟨⟨3⟩, Or.inr rfl⟩ := by
    rcases (f ⟨⟨1⟩, Or.inr rfl⟩).2 with h1 | h1
    · exfalso
      refine a3Phi12_not_hom ⟨f, fun ⟨⟨v⟩, hv⟩ ↦ ?_⟩
      rcases hv with h | h <;> (dsimp only at h; subst h)
      · exact ha
      · exact Subtype.ext (A3.ext h1)
    · exact Subtype.ext (A3.ext h1)
  ext ⟨⟨v⟩, hv⟩
  rcases hv with h | h <;> (dsimp only at h; subst h)
  · exact congrArg (fun z : a3SubB2 ↦ z.1.val.1) ha
  · exact congrArg (fun z : a3SubB2 ↦ z.1.val.1) hb

/-- `ψ` is not a P-homomorphism with respect to `A₃` (`b ∨ c = c ≠ d = ψ(b) ∨ c`). -/
theorem a3Psi_not_isPHom : ¬IsPHom a3Comp (i := 0) (j := 1) a3Psi := by
  intro h
  have hjoin := h.2.2 (by decide : (0 : Fin 2) < 1) (fn := .join) ![⟨1⟩, ⟨2⟩]
    ⟨1, le_rfl, Or.inl rfl⟩
  have hp0 : piecewiseFun a3Psi ⟨1⟩ = ⟨3⟩ := by
    rw [piecewiseFun_of_mem _ (show (⟨1⟩ : A3) ∈ a3SubB1 from Or.inr rfl)]; rfl
  have hp1 : piecewiseFun a3Psi ⟨2⟩ = ⟨2⟩ := by
    rw [piecewiseFun_of_not_mem _ (by simp)]
  have hval := congrArg A3.val hjoin
  change a3Join 1 2 = a3Join (piecewiseFun a3Psi ⟨1⟩).val (piecewiseFun a3Psi ⟨2⟩).val at hval
  rw [hp0, hp1] at hval
  exact (by decide : (2 : Fin 4) ≠ 3) hval

/-- `A₃` admits no system of isolated algebras. -/
theorem a3_isolatedSystem_isEmpty :
    IsEmpty (IsolatedSystem boolAlgLang_hasArityGE2 A3) := by
  refine ⟨fun S ↦ ?_⟩
  have hB1_ne_top : a3IsoB1 ≠ ⊤ := by
    intro h
    have hc : (⟨2⟩ : A3) ∈ a3IsoB1 := h ▸ trivial
    rcases hc with hc | hc <;> simp at hc
  have hB1_mem : a3IsoB1 ∈ S.frame.carrier := by
    obtain ⟨B, hB, C, hC, hBC⟩ := S.frame.nontrivial
    rcases a3_isoSub_eq B with rfl | rfl
    · exact hB
    · rcases a3_isoSub_eq C with rfl | rfl
      · exact hC
      · exact (hBC rfl).elim
  let i1 : S.frame.Elem := ⟨a3IsoB1, hB1_mem⟩
  let i2 : S.frame.Elem := ⊤
  have hlt : i1 < i2 := lt_of_le_of_ne le_top (fun h ↦ hB1_ne_top (congrArg Subtype.val h))
  have hcomp1 : S.frame.compSub boolAlgLang_hasArityGE2 i1 = a3SubB1 := by
    ext x
    rw [S.frame.mem_compSub_iff]
    constructor
    · exact fun h ↦ h.1
    · refine fun hx ↦ ⟨hx, fun j hj ↦ ?_⟩
      rcases a3_isoSub_eq j.1 with hj1 | hjtop
      · exact (ne_of_lt hj (Subtype.ext hj1)).elim
      · have hj_eq : j = ⊤ := Subtype.ext hjtop
        exact (not_lt_of_ge (hj_eq ▸ le_top) hj).elim
  have hcomp2 : S.frame.compSub boolAlgLang_hasArityGE2 i2 = a3SubB2 := by
    ext ⟨v⟩
    rw [S.frame.mem_compSub_iff]
    constructor
    · rintro ⟨_, hnot⟩
      have hnot1 : (⟨v⟩ : A3) ∉ a3SubB1 := hnot i1 hlt
      fin_cases v <;> simp at hnot1 ⊢
    · refine fun hx ↦ ⟨trivial, fun j hj hxj ↦ ?_⟩
      rcases a3_isoSub_eq j.1 with hj1 | hjtop
      · have hx1 : (⟨v⟩ : A3) ∈ a3SubB1 := by
          change (⟨v⟩ : A3) ∈ a3IsoB1
          rwa [← hj1]
        fin_cases v <;> simp at hx hx1
      · exact (ne_of_lt hj (Subtype.ext hjtop)).elim
  let φ : a3SubB1 →[boolAlgLang] a3SubB2 :=
    (subHomOfEq hcomp2).comp ((S.hom hlt.le).comp (subHomOfEq hcomp1.symm))
  have hφ : φ = a3Psi := a3_hom_eq_psi φ
  have hph := S.isPHom hlt.le
  have hjoin := hph.2.2 hlt (fn := .join) ![⟨1⟩, ⟨2⟩]
    ⟨i2, le_rfl, hcomp2.symm ▸ Or.inl rfl⟩
  have hp0 : piecewiseFun (S.hom hlt.le) ⟨1⟩ = ⟨3⟩ := by
    have hmem : (⟨1⟩ : A3) ∈ S.frame.compSub boolAlgLang_hasArityGE2 i1 := hcomp1.symm ▸ Or.inr rfl
    rw [piecewiseFun_of_mem _ hmem]
    have hval := congrArg (fun g : a3SubB1 →[boolAlgLang] a3SubB2 ↦ (g ⟨⟨1⟩, Or.inr rfl⟩).1) hφ
    have hsub : subHomOfEq hcomp1.symm ⟨⟨1⟩, Or.inr rfl⟩ = ⟨⟨1⟩, hmem⟩ :=
      Subtype.ext (subHomOfEq_coe _ _)
    have hcoe : (φ ⟨⟨1⟩, Or.inr rfl⟩ : A3) = (S.hom hlt.le ⟨⟨1⟩, hmem⟩ : A3) := by
      simp only [φ, Hom.comp_apply, subHomOfEq_coe, hsub]
    exact hcoe.symm.trans hval
  have hp1 : piecewiseFun (S.hom hlt.le) ⟨2⟩ = ⟨2⟩ := by
    rw [piecewiseFun_of_not_mem _ (by rw [hcomp1]; simp)]
  have hval := congrArg A3.val hjoin
  change a3Join 1 2 =
    a3Join (piecewiseFun (S.hom hlt.le) ⟨1⟩).val (piecewiseFun (S.hom hlt.le) ⟨2⟩).val at hval
  rw [hp0, hp1] at hval
  exact (by decide : (2 : Fin 4) ≠ 3) hval

/-- `A₃` is not a non-trivial Płonka sum. -/
theorem a3_not_isNontrivialPlonkaSum : ¬IsNontrivialPlonkaSum boolAlgLang A3 := by
  rw [isNontrivialPlonkaSum_iff_nonempty_isolatedSystem boolAlgLang_hasArityGE2]
  exact not_nonempty_iff.mpr a3_isolatedSystem_isEmpty

end Example3

end Papers.arxiv_2402_14681
