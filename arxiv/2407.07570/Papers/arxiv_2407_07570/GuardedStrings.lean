module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, "Completeness of Finitely
   Weighted Kleene Algebra With Tests", arXiv:2407.07570, https://arxiv.org/abs/2407.07570, DOI:
   https://doi.org/10.1007/978-3-031-62687-6_14. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2407_07570.WeightedAutomata
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.List

/-!
# `Φ`-Atoms and Guarded Strings

This module formalizes `Φ`-atoms (`At(Φ)`), Boolean partitions of unity in arbitrary Kleene
`S`-algebras with tests, and guarded strings (`Gs(Σ, Φ)`) with partial fusion product `⋄` from
Section 4.1 (`main.tex:228-245`) of Igor Sedlár, *Completeness of Finitely Weighted Kleene Algebra
With Tests* (`arXiv:2407.07570`).

## Main definitions

* `Atom Φ`: Boolean truth assignments `Φ → Bool` (`At(Φ)`, `main.tex:230`).
* `Atom.toLits`, `Atom.toWord`, `Atom.toKAExp`: canonical string and expression encodings of
  `Φ`-atoms.
* `GuardedString α Φ`: alternating sequences `G₁ a₁ G₂ ... a_{n-1} G_n` (`Gs(Σ, Φ)`), with
  `ofAtom`, `tail`, `fusion` (`⋄`), `takePrefix`, `dropSuffix`, and `toWord`.

## Main results

* `Atom.toWord_injective`, `GuardedString.toWord_injective`: injectivity of the word embeddings
  (including the case `Φ = Empty`).
* `evalAtom_mul_self`, `evalAtom_mul_ne`, `evalAtom_sum_eq_one`, `evalAtom_mul_pos`,
  `evalAtom_mul_neg`: Boolean-algebraic partition-of-unity laws for `Φ`-atoms in every
  `KleeneSAlgebraWithTests S X`.
* `GuardedString.fusion_takePrefix_dropSuffix`, `GuardedString.eq_takePrefix_dropSuffix_of_fusion`:
  exact bijection between fusion factorizations and prefix/suffix indices.
-/

public section

namespace Papers.arxiv_2407_07570

open scoped Computability

/-! ### `Φ`-Atoms (`main.tex:230`) -/

/-- A `Φ`-atom `G ∈ At(Φ)` (`main.tex:230`), representing a truth assignment `Φ → Bool`. -/
abbrev Atom (Φ : Type*) := Φ → Bool

namespace Atom

/-- The number of `Φ`-atoms is `2 ^ Fintype.card Φ`. -/
theorem card (Φ : Type*) [Fintype Φ] [DecidableEq Φ] :
    Fintype.card (Atom Φ) = 2 ^ Fintype.card Φ := by
  simp only [Atom, Fintype.card_fun, Fintype.card_bool]

/-- Fixed enumeration of `Φ` as a nodup list, used to represent atoms as strings over `Λ`. -/
noncomputable def phiList (Φ : Type*) [Fintype Φ] : List Φ :=
  (List.finRange (Fintype.card Φ)).map (Fintype.equivFin Φ).symm

/-- Every `p : Φ` occurs in `phiList Φ`. -/
theorem mem_phiList {Φ : Type*} [Fintype Φ] (p : Φ) : p ∈ phiList Φ := by
  simp only [phiList, List.mem_map, List.mem_finRange, true_and]
  exact ⟨Fintype.equivFin Φ p, (Fintype.equivFin Φ).symm_apply_apply p⟩

/-- `phiList Φ` has no duplicate elements. -/
theorem nodup_phiList (Φ : Type*) [Fintype Φ] : (phiList Φ).Nodup :=
  (List.nodup_finRange (Fintype.card Φ)).map (Fintype.equivFin Φ).symm.injective

/-- Length of `phiList Φ` equals `Fintype.card Φ`. -/
theorem length_phiList (Φ : Type*) [Fintype Φ] : (phiList Φ).length = Fintype.card Φ := by
  simp only [phiList, List.length_map, List.length_finRange]

/-- Literal list `a₁ ... aₙ` encoding a `Φ`-atom `G` (`main.tex:230`). -/
noncomputable def toLits {Φ : Type*} [Fintype Φ] (G : Atom Φ) : List (Lit Φ) :=
  (phiList Φ).map fun p ↦ if G p then .pos p else .neg p

/-- Word over `α ⊕ Lit Φ` representing a `Φ`-atom `G`. -/
noncomputable def toWord (α : Type*) {Φ : Type*} [Fintype Φ] (G : Atom Φ) :
    List (α ⊕ Lit Φ) :=
  G.toLits.map Sum.inr

/-- `(α ⊕ Lit Φ, S)`-expression representing a `Φ`-atom `G`. -/
noncomputable def toKAExp (α S : Type*) {Φ : Type*} [Fintype Φ] (G : Atom Φ) :
    KAExp (α ⊕ Lit Φ) S :=
  kaProd ((G.toWord α).map KAExp.char)

/-- Length of `G.toWord α` equals `Fintype.card Φ`. -/
theorem length_toWord (α : Type*) {Φ : Type*} [Fintype Φ] (G : Atom Φ) :
    (G.toWord α).length = Fintype.card Φ := by
  simp only [toWord, toLits, List.length_map, length_phiList]

/-- `toLits` is injective on `Atom Φ`. -/
theorem toLits_injective {Φ : Type*} [Fintype Φ] : Function.Injective (toLits (Φ := Φ)) := by
  intro G₁ G₂ h
  funext p
  have hmem : p ∈ phiList Φ := mem_phiList p
  have hmap : ∀ (l : List Φ), p ∈ l →
      (l.map fun q ↦ if G₁ q then Lit.pos q else Lit.neg q) =
      (l.map fun q ↦ if G₂ q then Lit.pos q else Lit.neg q) → G₁ p = G₂ p := by
    intro l
    induction l with
    | nil => intro hp; simp only [List.not_mem_nil] at hp
    | cons q l ih =>
      intro hp hcons
      simp only [List.map_cons, List.cons.injEq] at hcons
      rcases List.mem_cons.1 hp with rfl | hmem'
      · cases hg1 : G₁ p <;> cases hg2 : G₂ p
        · rfl
        · simp only [hg1, hg2, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hcons
          exact False.elim hcons.1
        · simp only [hg1, hg2, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hcons
          exact False.elim hcons.1
        · rfl
      · exact ih hmem' hcons.2
  exact hmap (phiList Φ) hmem h

/-- `toWord α` is injective on `Atom Φ`. -/
theorem toWord_injective (α : Type*) {Φ : Type*} [Fintype Φ] :
    Function.Injective (toWord α (Φ := Φ)) := by
  intro G₁ G₂ h
  exact toLits_injective (List.map_injective_iff.2 Sum.inr_injective h)

/-- Evaluating `G.toKAExp α S` under `stdLang` yields the monomial `1 · G.toWord α`. -/
theorem stdLang_toKAExp {α Φ S : Type*} [Fintype Φ] [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) (G : Atom Φ) :
    stdLang hidem (G.toKAExp α S) = FPS.single (G.toWord α) 1 := by
  let _instFPS : KleeneSAlgebra S (FPS (α ⊕ Lit Φ) S) := FPS.kleeneSAlgebraOfIdem hidem
  rw [toKAExp, stdLang_eq_evalKA, evalKA_kaProd, List.map_map]
  have hprod : ∀ w : List (α ⊕ Lit Φ),
      (w.map (evalKA (fun a : α ⊕ Lit Φ ↦ FPS.single [a] (1 : S)) ∘
        (KAExp.char (S := S)))).prod = FPS.single w 1 := by
    intro w
    induction w with
    | nil => simp only [List.map_nil, List.prod_nil, FPS.single_nil_one]
    | cons x w ih =>
      simp only [List.map_cons, List.prod_cons, Function.comp_apply, evalKA_char, ih,
        FPS.single_mul_single, List.singleton_append, one_mul]
  exact hprod (G.toWord α)

/-- Boolean satisfaction of a `TestExp Φ` by a `Φ`-atom `G`. -/
def evalTestBool {Φ : Type*} (G : Atom Φ) : TestExp Φ → Bool
  | .atom p => G p
  | .compl b => !(evalTestBool G b)
  | .add b c => evalTestBool G b || evalTestBool G c
  | .mul b c => evalTestBool G b && evalTestBool G c
  | .zero => false
  | .one => true

end Atom

/-! ### Evaluation of `Φ`-Atoms in Any `KleeneSAlgebraWithTests` -/

section AtomEvalInKAT

/-- Product of literals along a list `l : List Φ` evaluated at atom `G` under `hP`. -/
def evalAtomList {Φ X : Type*} (S : Type*) [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hP : Φ → X) (G : Atom Φ) : List Φ → X
  | [] => 1
  | p :: l =>
    (if G p then hP p else KleeneSAlgebraWithTests.testCompl (S := S) (hP p)) *
      evalAtomList S hP G l

@[simp] theorem evalAtomList_nil {Φ X : Type*} (S : Type*) [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hP : Φ → X) (G : Atom Φ) :
    evalAtomList S hP G [] = 1 := by rfl

@[simp] theorem evalAtomList_cons {Φ X : Type*} (S : Type*) [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hP : Φ → X) (G : Atom Φ) (p : Φ) (l : List Φ) :
    evalAtomList S hP G (p :: l) =
      (if G p then hP p else KleeneSAlgebraWithTests.testCompl (S := S) (hP p)) *
        evalAtomList S hP G l := by rfl

/-- Evaluating `kaToKAT (G.toKAExp α S)` equals `evalAtomList S hP G (Atom.phiList Φ)`. -/
theorem evalKAT_atom_eq_evalAtomList {α Φ S X : Type*} [Fintype Φ] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) (hP : Φ → X) (G : Atom Φ) :
    evalKAT hA hP (kaToKAT (G.toKAExp α S)) = evalAtomList S hP G (Atom.phiList Φ) := by
  rw [Atom.toKAExp, evalKAT_kaToKAT, evalKA_kaProd, Atom.toWord, Atom.toLits, List.map_map,
    List.map_map, List.map_map]
  have hgen : ∀ l : List Φ,
      (l.map ((evalKA (fun x : α ⊕ Lit Φ ↦ match x with
          | .inl a => hA a
          | .inr (.pos p) => hP p
          | .inr (.neg p) => KleeneSAlgebraWithTests.testCompl (S := S) (hP p)) ∘
        (KAExp.char (S := S))) ∘ Sum.inr ∘ fun p ↦ if G p then Lit.pos p else Lit.neg p)).prod =
        evalAtomList S hP G l := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, List.prod_nil, evalAtomList]
    | cons p l ih =>
      simp only [List.map_cons, List.prod_cons, Function.comp_apply, ih, evalAtomList]
      cases hGp : G p
      · simp only [Bool.false_eq_true, ↓reduceIte, evalKA_char]
      · simp only [↓reduceIte, evalKA_char]
  exact hgen (Atom.phiList Φ)

/-- Every `evalAtomList` lies in the Boolean test subalgebra. -/
theorem isTest_evalAtomList {Φ X : Type*} (S : Type*) [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p)) (G : Atom Φ) (l : List Φ) :
    KleeneSAlgebraWithTests.isTest (S := S) (evalAtomList S hP G l) := by
  induction l with
  | nil => exact KleeneSAlgebraWithTests.isTest_one (S := S)
  | cons p l ih =>
    refine KleeneSAlgebraWithTests.isTest_mul (S := S) ?_ ih
    cases G p
    · exact KleeneSAlgebraWithTests.isTest_compl (S := S) (hhP p)
    · exact hhP p

/-- Every evaluated `Φ`-atom lies in the Boolean test subalgebra. -/
theorem isTest_evalAtom {α Φ S X : Type*} [Fintype Φ] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p)) (G : Atom Φ) :
    KleeneSAlgebraWithTests.isTest (S := S) (evalKAT hA hP (kaToKAT (G.toKAExp α S))) := by
  rw [evalKAT_atom_eq_evalAtomList]
  exact isTest_evalAtomList S hhP G (Atom.phiList Φ)

/-- Evaluated atoms are idempotent: `G · G = G`. -/
theorem evalAtom_mul_self {α Φ S X : Type*} [Fintype Φ] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p)) (G : Atom Φ) :
    evalKAT hA hP (kaToKAT (G.toKAExp α S)) * evalKAT hA hP (kaToKAT (G.toKAExp α S)) =
      evalKAT hA hP (kaToKAT (G.toKAExp α S)) :=
  KleeneSAlgebraWithTests.test_mul_idem (S := S) (isTest_evalAtom hA hhP G)

private lemma evalAtomList_mul_lit_eq {Φ X : Type*} (S : Type*) [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p)) (G : Atom Φ) {p : Φ} {l : List Φ}
    (hp : p ∈ l) :
    evalAtomList S hP G l *
      (if G p then hP p else KleeneSAlgebraWithTests.testCompl (S := S) (hP p)) =
      evalAtomList S hP G l := by
  induction l with
  | nil => simp only [List.not_mem_nil] at hp
  | cons q l ih =>
    simp only [evalAtomList]
    have hq : KleeneSAlgebraWithTests.isTest (S := S)
        (if G q then hP q else KleeneSAlgebraWithTests.testCompl (S := S) (hP q)) := by
      cases G q
      · exact KleeneSAlgebraWithTests.isTest_compl (S := S) (hhP q)
      · exact hhP q
    have hl : KleeneSAlgebraWithTests.isTest (S := S) (evalAtomList S hP G l) :=
      isTest_evalAtomList S hhP G l
    rcases List.mem_cons.1 hp with rfl | hmem
    · rw [mul_assoc, test_mul_comm (S := S) hl hq, ← mul_assoc,
        KleeneSAlgebraWithTests.test_mul_idem (S := S) hq]
    · rw [mul_assoc, ih hmem]

private lemma evalAtomList_mul_lit_compl_eq_zero {Φ X : Type*} (S : Type*) [CopoSemiring S]
    [Fintype S] [KleeneSAlgebraWithTests S X] {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p)) (G : Atom Φ) {p : Φ} {l : List Φ}
    (hp : p ∈ l) :
    evalAtomList S hP G l *
      (if G p then KleeneSAlgebraWithTests.testCompl (S := S) (hP p) else hP p) = 0 := by
  have h1 := evalAtomList_mul_lit_eq S hhP G hp
  rw [← h1, mul_assoc]
  cases hGp : G p
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [test_compl_mul (S := S) (hhP p), mul_zero]
  · simp only [↓reduceIte]
    rw [KleeneSAlgebraWithTests.test_mul_compl (S := S) (hhP p), mul_zero]

/-- Distinct evaluated atoms are orthogonal: `G ≠ H → G · H = 0`. -/
theorem evalAtom_mul_ne {α Φ S X : Type*} [Fintype Φ] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p)) {G H : Atom Φ} (hne : G ≠ H) :
    evalKAT hA hP (kaToKAT (G.toKAExp α S)) * evalKAT hA hP (kaToKAT (H.toKAExp α S)) = 0 := by
  have hex : ∃ p : Φ, G p ≠ H p := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨p, hp⟩ := hex
  rw [evalKAT_atom_eq_evalAtomList, evalKAT_atom_eq_evalAtomList]
  have hpG := evalAtomList_mul_lit_eq S hhP G (Atom.mem_phiList p)
  have hpH := evalAtomList_mul_lit_eq S hhP H (Atom.mem_phiList p)
  have hH : KleeneSAlgebraWithTests.isTest (S := S) (evalAtomList S hP H (Atom.phiList Φ)) :=
    isTest_evalAtomList S hhP H _
  have hlitG : KleeneSAlgebraWithTests.isTest (S := S)
      (if G p then hP p else KleeneSAlgebraWithTests.testCompl (S := S) (hP p)) := by
    cases G p
    · exact KleeneSAlgebraWithTests.isTest_compl (S := S) (hhP p)
    · exact hhP p
  rw [← hpG, ← hpH, mul_assoc (evalAtomList S hP G _), ← mul_assoc _ (evalAtomList S hP H _),
    test_mul_comm (S := S) hlitG hH, mul_assoc (evalAtomList S hP H _)]
  have hpair :
      (if G p then hP p else KleeneSAlgebraWithTests.testCompl (S := S) (hP p)) *
      (if H p then hP p else KleeneSAlgebraWithTests.testCompl (S := S) (hP p)) = 0 := by
    cases h1 : G p <;> cases h2 : H p
    · exact absurd (h1.trans h2.symm) hp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact test_compl_mul (S := S) (hhP p)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact KleeneSAlgebraWithTests.test_mul_compl (S := S) (hhP p)
    · exact absurd (h1.trans h2.symm) hp
  rw [hpair, mul_zero, mul_zero]

/-- Evaluated atom absorbs matching atomic test `hP p`. -/
theorem evalAtom_mul_pos {α Φ S X : Type*} [Fintype Φ] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p)) (G : Atom Φ) (p : Φ) :
    evalKAT hA hP (kaToKAT (G.toKAExp α S)) * hP p =
      if G p then evalKAT hA hP (kaToKAT (G.toKAExp α S)) else 0 := by
  rw [evalKAT_atom_eq_evalAtomList]
  cases hGp : G p
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simpa only [hGp, Bool.false_eq_true, ↓reduceIte] using
      evalAtomList_mul_lit_compl_eq_zero S hhP G (Atom.mem_phiList p)
  · simp only [↓reduceIte]
    simpa only [hGp, ↓reduceIte] using
      evalAtomList_mul_lit_eq S hhP G (Atom.mem_phiList p)

/-- Evaluated atom absorbs matching negated atomic test `testCompl (hP p)`. -/
theorem evalAtom_mul_neg {α Φ S X : Type*} [Fintype Φ] [CopoSemiring S] [Fintype S]
    [KleeneSAlgebraWithTests S X] (hA : α → X) {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p)) (G : Atom Φ) (p : Φ) :
    evalKAT hA hP (kaToKAT (G.toKAExp α S)) *
      KleeneSAlgebraWithTests.testCompl (S := S) (hP p) =
      if G p then 0 else evalKAT hA hP (kaToKAT (G.toKAExp α S)) := by
  rw [evalKAT_atom_eq_evalAtomList]
  cases hGp : G p
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simpa only [hGp, Bool.false_eq_true, ↓reduceIte] using
      evalAtomList_mul_lit_eq S hhP G (Atom.mem_phiList p)
  · simp only [↓reduceIte]
    simpa only [hGp, ↓reduceIte] using
      evalAtomList_mul_lit_compl_eq_zero S hhP G (Atom.mem_phiList p)

/-- Partition of unity: the sum of all evaluated `Φ`-atoms equals `1`. -/
theorem evalAtom_sum_eq_one {α Φ S X : Type*} [Fintype Φ] [DecidableEq Φ] [CopoSemiring S]
    [Fintype S] [KleeneSAlgebraWithTests S X] (hA : α → X) {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p)) :
    (∑ G : Atom Φ, evalKAT hA hP (kaToKAT (G.toKAExp α S))) = 1 := by
  have hgen : ∀ l : List Φ, l.Nodup → (∑ G : Atom Φ, evalAtomList S hP G l) = 1 := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [evalAtomList]
      have hne : (Finset.univ : Finset (Atom Φ)).Nonempty := ⟨fun _ ↦ false, Finset.mem_univ _⟩
      refine le_antisymm (idem_sum_le fun _ _ ↦ le_rfl) ?_
      obtain ⟨G₀, hG₀⟩ := hne
      exact idem_single_le_sum (f := fun _ : Atom Φ ↦ (1 : X)) hG₀
    | cons p l ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      let posSet : Finset (Atom Φ) := Finset.univ.filter fun G ↦ G p = true
      let negSet : Finset (Atom Φ) := Finset.univ.filter fun G ↦ G p = false
      let flip : Atom Φ → Atom Φ := fun G q ↦ if q = p then !G p else G q
      have hflip_eval : ∀ G : Atom Φ, evalAtomList S hP (flip G) l = evalAtomList S hP G l := by
        intro G
        have hsub : ∀ l' : List Φ, p ∉ l' →
            evalAtomList S hP (flip G) l' = evalAtomList S hP G l' := by
          intro l'
          induction l' with
          | nil => intro _; rfl
          | cons q l' ihl =>
            intro hpl
            have hqp : q ≠ p := fun h ↦ hpl (List.mem_cons.2 (Or.inl h.symm))
            have hpl' : p ∉ l' := fun h ↦ hpl (List.mem_cons.2 (Or.inr h))
            simp only [evalAtomList, flip, hqp, ↓reduceIte, ihl hpl']
        exact hsub l hnd.1
      have hdisj : Disjoint posSet negSet := by
        rw [Finset.disjoint_left]
        intro G h1 h2
        simp only [posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1] at h2
        exact Bool.noConfusion h2
      have hunion : posSet ∪ negSet = Finset.univ := by
        ext G
        simp only [posSet, negSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases G p <;> simp
      have hbij : (∑ G ∈ posSet, evalAtomList S hP G l) = ∑ G ∈ negSet, evalAtomList S hP G l := by
        refine Finset.sum_nbij flip ?_ ?_ ?_ ?_
        · intro G hG
          simp only [posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
          simp only [flip, ↓reduceIte, hG, Bool.not_true]
        · intro G₁ _ G₂ _ h
          funext q
          have hq := congrFun h q
          by_cases hqp : q = p
          · subst hqp
            simp only [flip, ↓reduceIte, Bool.not_inj_iff] at hq
            exact hq
          · simp only [flip, hqp, ↓reduceIte] at hq
            exact hq
        · intro G hG
          simp only [posSet, negSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and] at hG ⊢
          refine ⟨flip G, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              flip, ↓reduceIte, hG, Bool.not_false]
          · funext q
            by_cases hqp : q = p
            · subst hqp; simp only [flip, ↓reduceIte, Bool.not_not]
            · simp only [flip, hqp, ↓reduceIte]
        · intro G _
          exact (hflip_eval G).symm
      have hhalf : (∑ G ∈ posSet, evalAtomList S hP G l) = 1 := by
        have htot : (∑ G ∈ posSet, evalAtomList S hP G l) + (∑ G ∈ negSet, evalAtomList S hP G l) =
            1 := by
          rw [← Finset.sum_union hdisj, hunion, ih hnd.2]
        rw [← hbij, add_idem] at htot
        exact htot
      have hhalf_neg : (∑ G ∈ negSet, evalAtomList S hP G l) = 1 := hbij.symm.trans hhalf
      rw [← hunion, Finset.sum_union hdisj]
      have hpos_sum : (∑ G ∈ posSet, evalAtomList S hP G (p :: l)) = hP p := by
        have hcong : (∑ G ∈ posSet, evalAtomList S hP G (p :: l)) =
            ∑ G ∈ posSet, hP p * evalAtomList S hP G l := by
          refine Finset.sum_congr rfl fun G hG ↦ ?_
          simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hG
          simp only [evalAtomList, hG, ↓reduceIte]
        rw [hcong, ← Finset.mul_sum, hhalf, mul_one]
      have hneg_sum : (∑ G ∈ negSet, evalAtomList S hP G (p :: l)) =
          KleeneSAlgebraWithTests.testCompl (S := S) (hP p) := by
        have hcong : (∑ G ∈ negSet, evalAtomList S hP G (p :: l)) =
            ∑ G ∈ negSet,
              KleeneSAlgebraWithTests.testCompl (S := S) (hP p) * evalAtomList S hP G l := by
          refine Finset.sum_congr rfl fun G hG ↦ ?_
          simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and] at hG
          simp only [evalAtomList, hG, Bool.false_eq_true, ↓reduceIte]
        rw [hcong, ← Finset.mul_sum, hhalf_neg, mul_one]
      rw [hpos_sum, hneg_sum, KleeneSAlgebraWithTests.test_add_compl (S := S) (hhP p)]
  have hcong : (∑ G : Atom Φ, evalKAT hA hP (kaToKAT (G.toKAExp α S))) =
      ∑ G : Atom Φ, evalAtomList S hP G (Atom.phiList Φ) :=
    Finset.sum_congr rfl fun G _ ↦ evalKAT_atom_eq_evalAtomList hA hP G
  rw [hcong]
  exact hgen (Atom.phiList Φ) (Atom.nodup_phiList Φ)

end AtomEvalInKAT

/-! ### Guarded Strings and Partial Fusion Product `⋄` (`main.tex:231-245`) -/

/-- A guarded string `G₁ a₁ G₂ ... a_{n-1} G_n ∈ Gs(Σ, Φ)` (`main.tex:231`). -/
@[ext]
structure GuardedString (α Φ : Type*) where
  /-- Leading `Φ`-atom `head(σ)`. -/
  head : Atom Φ
  /-- Alternating list of `(action, atom)` pairs `a₁ G₂ ... a_{n-1} G_n`. -/
  steps : List (α × Atom Φ)

namespace GuardedString

/-- Single-atom guarded string `G`. -/
@[expose] def ofAtom {α Φ : Type*} (G : Atom Φ) : GuardedString α Φ :=
  ⟨G, []⟩

/-- Head projection of `ofAtom`. -/
@[simp] theorem ofAtom_head {α Φ : Type*} (G : Atom Φ) : (ofAtom (α := α) G).head = G := rfl

/-- Steps projection of `ofAtom`. -/
@[simp] theorem ofAtom_steps {α Φ : Type*} (G : Atom Φ) : (ofAtom (α := α) G).steps = [] := rfl

/-- Last `Φ`-atom `tail(σ)` of a guarded string (`main.tex:233`). -/
@[expose] def tail {α Φ : Type*} (σ : GuardedString α Φ) : Atom Φ :=
  (σ.steps.getLast?.map Prod.snd).getD σ.head

@[simp] theorem tail_ofAtom {α Φ : Type*} (G : Atom Φ) :
    (ofAtom (α := α) G).tail = G := by rfl

/-- `tail` of a guarded string with empty steps equals its head. -/
theorem tail_eq_head_of_steps_nil {α Φ : Type*} {σ : GuardedString α Φ} (h : σ.steps = []) :
    σ.tail = σ.head := by
  simp only [tail, h, List.getLast?_nil, Option.map_none, Option.getD_none]

/-- `tail` shifts past the leading step in a nonempty step list. -/
theorem tail_cons {α Φ : Type*} (G : Atom Φ) (p : α × Atom Φ) (s : List (α × Atom Φ)) :
    (⟨G, p :: s⟩ : GuardedString α Φ).tail = (⟨p.2, s⟩ : GuardedString α Φ).tail := by
  cases s with
  | nil => rfl
  | cons q qs =>
    simp only [tail, List.getLast?_cons_cons,
      List.getLast?_eq_some_getLast (List.cons_ne_nil q qs), Option.map_some, Option.getD_some]

/-- `tail` of a 1-step guarded string `G a H` is `H`. -/
@[simp] theorem tail_singleton {α Φ : Type*} (G : Atom Φ) (a : α) (H : Atom Φ) :
    (⟨G, [(a, H)]⟩ : GuardedString α Φ).tail = H := rfl

/-- `tail` of a guarded string with appended steps. -/
theorem tail_append {α Φ : Type*} (G : Atom Φ) (s₁ s₂ : List (α × Atom Φ)) :
    (⟨G, s₁ ++ s₂⟩ : GuardedString α Φ).tail =
      (⟨(⟨G, s₁⟩ : GuardedString α Φ).tail, s₂⟩ : GuardedString α Φ).tail := by
  cases s₂ with
  | nil => simp only [List.append_nil, tail, List.getLast?_nil, Option.map_none, Option.getD_none]
  | cons x xs =>
    simp only [tail, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x xs),
      List.getLast?_eq_some_getLast (List.cons_ne_nil x xs), Option.map_some, Option.getD_some]

/-- Partial fusion product `σ₁ ⋄ σ₂` (`main.tex:234-239`). -/
noncomputable def fusion {α Φ : Type*} (σ₁ σ₂ : GuardedString α Φ) :
    Option (GuardedString α Φ) := by
  classical
  exact if σ₁.tail = σ₂.head then some ⟨σ₁.head, σ₁.steps ++ σ₂.steps⟩ else none

/-- Prefix of `σ` keeping the first `k` action-atom steps. -/
@[expose] def takePrefix {α Φ : Type*} (σ : GuardedString α Φ) (k : ℕ) : GuardedString α Φ :=
  ⟨σ.head, σ.steps.take k⟩

/-- Head projection of `takePrefix`. -/
@[simp] theorem takePrefix_head {α Φ : Type*} (σ : GuardedString α Φ) (k : ℕ) :
    (σ.takePrefix k).head = σ.head := rfl

/-- Steps projection of `takePrefix`. -/
@[simp] theorem takePrefix_steps {α Φ : Type*} (σ : GuardedString α Φ) (k : ℕ) :
    (σ.takePrefix k).steps = σ.steps.take k := rfl

/-- Suffix of `σ` starting from the atom after step `k`. -/
@[expose] def dropSuffix {α Φ : Type*} (σ : GuardedString α Φ) (k : ℕ) : GuardedString α Φ :=
  ⟨(σ.takePrefix k).tail, σ.steps.drop k⟩

/-- Head projection of `dropSuffix`. -/
@[simp] theorem dropSuffix_head {α Φ : Type*} (σ : GuardedString α Φ) (k : ℕ) :
    (σ.dropSuffix k).head = (σ.takePrefix k).tail := rfl

/-- Steps projection of `dropSuffix`. -/
@[simp] theorem dropSuffix_steps {α Φ : Type*} (σ : GuardedString α Φ) (k : ℕ) :
    (σ.dropSuffix k).steps = σ.steps.drop k := rfl

/-- Dropping any prefix preserves the tail atom of a guarded string. -/
@[simp] theorem tail_dropSuffix {α Φ : Type*} (σ : GuardedString α Φ) (k : ℕ) :
    (σ.dropSuffix k).tail = σ.tail := by
  have h := tail_append σ.head (σ.steps.take k) (σ.steps.drop k)
  rw [List.take_append_drop] at h
  exact h.symm

/-- `takePrefix 0` is the head atom. -/
@[simp] theorem takePrefix_zero {α Φ : Type*} (σ : GuardedString α Φ) :
    σ.takePrefix 0 = ofAtom σ.head := by rfl

/-- `dropSuffix 0` is `σ` itself. -/
@[simp] theorem dropSuffix_zero {α Φ : Type*} (σ : GuardedString α Φ) :
    σ.dropSuffix 0 = σ :=
  GuardedString.ext rfl (List.drop_zero)

/-- `takePrefix σ.steps.length` is `σ` itself. -/
@[simp] theorem takePrefix_length {α Φ : Type*} (σ : GuardedString α Φ) :
    σ.takePrefix σ.steps.length = σ :=
  GuardedString.ext rfl List.take_length

/-- `dropSuffix σ.steps.length` is the tail atom. -/
@[simp] theorem dropSuffix_length {α Φ : Type*} (σ : GuardedString α Φ) :
    σ.dropSuffix σ.steps.length = ofAtom σ.tail :=
  GuardedString.ext (by simp only [dropSuffix, takePrefix_length, ofAtom]) List.drop_length

/-- Every split `(takePrefix k, dropSuffix k)` fuses back to `σ`. -/
theorem fusion_takePrefix_dropSuffix {α Φ : Type*} (σ : GuardedString α Φ) (k : ℕ) :
    (σ.takePrefix k).fusion (σ.dropSuffix k) = some σ := by
  classical
  simp only [fusion, dropSuffix, ↓reduceIte]
  exact congrArg some (GuardedString.ext rfl (List.take_append_drop k σ.steps))

/-- Every fusion factorization `σ₁ ⋄ σ₂ = some σ` is uniquely `(takePrefix k, dropSuffix k)` for
`k = σ₁.steps.length`. -/
theorem eq_takePrefix_dropSuffix_of_fusion {α Φ : Type*} {σ₁ σ₂ σ : GuardedString α Φ}
    (h : σ₁.fusion σ₂ = some σ) :
    σ₁.steps.length ≤ σ.steps.length ∧
      σ₁ = σ.takePrefix σ₁.steps.length ∧ σ₂ = σ.dropSuffix σ₁.steps.length := by
  classical
  simp only [fusion] at h
  split_ifs at h with hth
  cases h
  exact ⟨by simp only [List.length_append]; omega,
    GuardedString.ext rfl List.take_left.symm,
    GuardedString.ext (by simp only [dropSuffix, takePrefix, List.take_left]; exact hth.symm)
      List.drop_left.symm⟩

/-- Nested `takePrefix` law. -/
theorem takePrefix_takePrefix {α Φ : Type*} (σ : GuardedString α Φ) {i j : ℕ} (hij : i ≤ j) :
    (σ.takePrefix j).takePrefix i = σ.takePrefix i :=
  GuardedString.ext rfl (by simp only [takePrefix, List.take_take, Nat.min_eq_left hij])

/-- Nested `dropSuffix` law. -/
theorem dropSuffix_dropSuffix {α Φ : Type*} (σ : GuardedString α Φ) (i j : ℕ) :
    (σ.dropSuffix i).dropSuffix j = σ.dropSuffix (i + j) := by
  refine GuardedString.ext ?_ (List.drop_drop)
  simp only [dropSuffix, takePrefix]
  have hsplit : σ.steps.take (i + j) = σ.steps.take i ++ (σ.steps.drop i).take j := List.take_add
  rw [hsplit, tail_append]

/-- `dropSuffix` of `takePrefix` equals `takePrefix` of `dropSuffix`. -/
theorem dropSuffix_takePrefix {α Φ : Type*} (σ : GuardedString α Φ) {i j : ℕ} (hij : i ≤ j) :
    (σ.takePrefix j).dropSuffix i = (σ.dropSuffix i).takePrefix (j - i) :=
  GuardedString.ext
    (by simp only [dropSuffix, takePrefix, List.take_take, Nat.min_eq_left hij])
    (by simp only [dropSuffix, takePrefix, List.drop_take])

/-- Embedding a guarded string into words over `α ⊕ Lit Φ` (`main.tex:231`). -/
@[expose] noncomputable def toWord {α Φ : Type*} [Fintype Φ] (σ : GuardedString α Φ) :
    List (α ⊕ Lit Φ) :=
  σ.head.toWord α ++ (σ.steps.flatMap fun p ↦ .inl p.1 :: p.2.toWord α)

/-- `toWord` of a single atom `ofAtom G` is `G.toWord α`. -/
@[simp] theorem toWord_ofAtom {α Φ : Type*} [Fintype Φ] (G : Atom Φ) :
    (ofAtom (α := α) G).toWord = G.toWord α := by
  simp only [toWord, ofAtom, List.flatMap_nil, List.append_nil]

/-- `toWord` of a guarded string with empty steps is `G.toWord α`. -/
theorem toWord_nil {α Φ : Type*} [Fintype Φ] (G : Atom Φ) :
    (⟨G, []⟩ : GuardedString α Φ).toWord = G.toWord α :=
  toWord_ofAtom G

/-- Recursive step equation for `toWord` on a nonempty step list. -/
theorem toWord_cons {α Φ : Type*} [Fintype Φ] (G : Atom Φ) (a : α) (H : Atom Φ)
    (s : List (α × Atom Φ)) :
    (⟨G, (a, H) :: s⟩ : GuardedString α Φ).toWord =
      G.toWord α ++ Sum.inl a :: (⟨H, s⟩ : GuardedString α Φ).toWord := by
  simp only [toWord, List.flatMap_cons, List.cons_append]

/-- `toWord` of a 1-step guarded string `G a H`. -/
theorem toWord_singleton {α Φ : Type*} [Fintype Φ] (G : Atom Φ) (a : α) (H : Atom Φ) :
    (⟨G, [(a, H)]⟩ : GuardedString α Φ).toWord =
      G.toWord α ++ [Sum.inl a] ++ H.toWord α := by
  rw [toWord_cons, toWord_nil]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

/-- Length of `σ.toWord` equals `|Φ| + σ.steps.length * (|Φ| + 1)`. -/
theorem length_toWord {α Φ : Type*} [Fintype Φ] (σ : GuardedString α Φ) :
    σ.toWord.length = Fintype.card Φ + σ.steps.length * (Fintype.card Φ + 1) := by
  rw [toWord, List.length_append, Atom.length_toWord]
  suffices h : (σ.steps.flatMap fun p ↦ Sum.inl p.1 :: p.2.toWord α).length =
      σ.steps.length * (Fintype.card Φ + 1) by omega
  induction σ.steps with
  | nil => simp only [List.flatMap_nil, List.length_nil, zero_mul]
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Atom.length_toWord, ih,
      Nat.add_mul, one_mul]
    omega

/-- `toWord` is injective on `GuardedString α Φ` (even when `Φ` is empty). -/
theorem toWord_injective {α Φ : Type*} [Fintype Φ] :
    Function.Injective (toWord (α := α) (Φ := Φ)) := by
  intro σ₁ σ₂ h
  cases σ₁ with | mk h₁ s₁ =>
  cases σ₂ with | mk h₂ s₂ =>
  induction s₁ generalizing h₁ h₂ s₂ with
  | nil =>
    have htake := congrArg (List.take (Fintype.card Φ)) h
    simp only [toWord, List.flatMap_nil, List.append_nil] at htake
    rw [List.take_of_length_le (Atom.length_toWord α h₁).le,
      List.take_left' (Atom.length_toWord α h₂)] at htake
    have hh : h₁ = h₂ := Atom.toWord_injective α htake
    subst hh
    simp only [toWord, List.flatMap_nil, List.append_nil] at h
    have hrest : (s₂.flatMap fun p ↦ Sum.inl p.1 :: p.2.toWord α) = [] :=
      List.append_cancel_left (h.symm.trans (List.append_nil _).symm)
    cases s₂ with
    | nil => rfl
    | cons x xs => simp only [List.flatMap_cons, List.cons_append, reduceCtorEq] at hrest
  | cons p₁ s₁ ih =>
    have htake := congrArg (List.take (Fintype.card Φ)) h
    simp only [toWord] at htake
    rw [List.take_left' (Atom.length_toWord α h₁),
      List.take_left' (Atom.length_toWord α h₂)] at htake
    have hh : h₁ = h₂ := Atom.toWord_injective α htake
    subst hh
    simp only [toWord] at h
    have hrest := List.append_cancel_left h
    cases s₂ with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, reduceCtorEq] at hrest
    | cons p₂ s₂ =>
      simp only [List.flatMap_cons, List.cons_append, List.cons.injEq, Sum.inl.injEq] at hrest
      have ha : p₁.1 = p₂.1 := hrest.1
      have hsub := ih (h₁ := p₁.2) (h₂ := p₂.2) (s₂ := s₂) hrest.2
      have hp2 : p₁.2 = p₂.2 := congrArg GuardedString.head hsub
      have hs : s₁ = s₂ := congrArg GuardedString.steps hsub
      have hp : p₁ = p₂ := Prod.ext ha hp2
      rw [hp, hs]

/-- `GuardedString α Φ` is always nonempty (inhabited by the constant-`false` atom). -/
instance {α Φ : Type*} : Nonempty (GuardedString α Φ) :=
  ⟨ofAtom (fun _ ↦ false)⟩

/-- `GuardedString α Φ` is countable whenever `α` and `Φ` are finite. -/
instance instCountable {α Φ : Type*} [Finite α] [Finite Φ] :
    Countable (GuardedString α Φ) := by
  classical
  let _ : Fintype Φ := Fintype.ofFinite Φ
  have _ : Countable (Atom Φ) := inferInstance
  have _ : Countable (α × Atom Φ) := inferInstance
  have hinj : Function.Injective (fun σ : GuardedString α Φ ↦ (σ.head, σ.steps)) := fun σ₁ σ₂ h ↦
    GuardedString.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact Function.Injective.countable hinj

end GuardedString

end Papers.arxiv_2407_07570
