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

public import Papers.arxiv_2407_07570.ProperGuardedSums
public import Papers.arxiv_2407_07570.WeightedAutomata

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.BigOperators

/-!
# Language Completeness for Finitely Weighted KAT (`thm:Lan` and `coro:Lan`)

This module formalizes the guarded-sum translation `e ↦ hat e` (Definition 9, `main.tex:338-353`),
Lemma 2 (`lem:hat`, `main.tex:355-365`), Theorem 2 (`thm:Lan`, `main.tex:367-388`), Corollary 2
(`coro:Lan`, `main.tex:390-393`), and compiling counterexamples to the uncoalesced literal form of
Definition 8 (`main.tex:332`) in Igor Sedlár, *Completeness of Finitely Weighted Kleene Algebra
With Tests* (`arXiv:2407.07570`).

## Main definitions

* `hatBNF`, `hat`: translation of `(α, Φ, S)`-expressions into guarded sums (`def:hat`,
  `main.tex:338-353`).
* `gStarLiteral`, `hatLiteral`: literal uncoalesced Definition 8 (`main.tex:332`) for the
  counterexample theorems.

## Main results

* `evalKAT_hat_eq`, `hat_katValid`, `isProper_hat`, `hat_stdLang_eq_stdGuardedLang` (**Lemma 2**,
  `lem:hat`, `main.tex:355-362`).
* `evalKAT_eq_of_stdGuardedLang_eq`, `stdGuardedLang_completeness` (**Corollary 2**, `coro:Lan`,
  `main.tex:390-393`).
* `language_completeness` (**Theorem 2**, `thm:Lan`, `main.tex:367-370`).
* `literal_gStar_not_proper`, `literal_hat_not_proper`: compiling counterexamples demonstrating
  why coalescing `f` in Definition 8 (`main.tex:332`) is required for Lemma 5 and Lemma 2(2).
-/

public section

namespace Papers.arxiv_2407_07570

open scoped Computability

universe u v w z

/-! ### Definition 9: Guarded-Sum Translation `hat` (`def:hat`, `main.tex:338-353`) -/

section DefHat

/-- Guarded-sum translation on BNF expressions `KAExp (α ⊕ Lit Φ) S` (`main.tex:338-353`). -/
noncomputable def hatBNF {α Φ S : Type*} [Fintype Φ] [One S] [Mul S] :
    KAExp (α ⊕ Lit Φ) S → GuardedSum α Φ S
  | .zero => gZero α Φ S
  | .one => gOne α Φ S
  | .char (.inl a) =>
      (allAtoms Φ).flatMap fun G ↦ (allAtoms Φ).map fun H ↦ .ext G (.char (.inl a)) H 1
  | .char (.inr (.pos p)) =>
      ((allAtoms Φ).filter fun G ↦ G p).map fun G ↦ .atom G 1
  | .char (.inr (.neg p)) =>
      ((allAtoms Φ).filter fun G ↦ !(G p)).map fun G ↦ .atom G 1
  | .add e f => gAdd (hatBNF e) (hatBNF f)
  | .mul e f => gMul (hatBNF e) (hatBNF f)
  | .sact e s => gSact (hatBNF e) s
  | .star e => gStar (hatBNF e)

/-- **Definition 9 (`def:hat`, `main.tex:338-353`)**: Guarded-sum translation `e ↦ ê` of any
`KATExp α Φ S` expression (converting Boolean subexpressions to BNF first, `main.tex:293`). -/
noncomputable def hat {α Φ S : Type*} [Fintype Φ] [One S] [Mul S] (e : KATExp α Φ S) :
    GuardedSum α Φ S :=
  hatBNF (katToBNF e)

end DefHat

/-! ### Lemma 2(1): `KAT(S) ⊨ e ≈ ê` (`lem:hat-1`, `main.tex:358`) -/

section HatEquiv

private lemma list_sum_flatMap {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

variable {α Φ S X : Type*} [Fintype Φ] [CopiSemiring S] [Fintype S]
  [KleeneSAlgebraWithTests S X]

/-- In any `KAT(S)`-model, `hatBNF e` evaluates identically to `kaToKAT e`. -/
theorem evalKAT_hatBNF_eq (hA : α → X) {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p)) (e : KAExp (α ⊕ Lit Φ) S) :
    evalKAT hA hP (kaToKAT (hatBNF e).toKAExp) = evalKAT hA hP (kaToKAT e) := by
  classical
  induction e with
  | zero =>
    rw [hatBNF, guardedSum_eval_gZero, evalKAT_kaToKAT, evalKA_zero]
  | one =>
    rw [hatBNF, guardedSum_eval_gOne hA hhP, evalKAT_kaToKAT, evalKA_one]
  | char x =>
    cases x with
    | inl a =>
      rw [hatBNF, GuardedSum.evalKAT_toKAExp, List.map_flatMap, list_sum_flatMap]
      have hinner : ∀ G : Atom Φ,
          (((allAtoms Φ).map fun H ↦ GuardedExpr.ext G (.char (.inl a)) H (1 : S)).map
            fun g ↦ evalKAT hA hP (kaToKAT g.toKAExp)).sum =
            evalKAT hA hP (kaToKAT (G.toKAExp α S)) * hA a := by
        intro G
        rw [List.map_map]
        have hcongr : ∀ H ∈ allAtoms Φ,
            ((fun g : GuardedExpr α Φ S ↦ evalKAT hA hP (kaToKAT g.toKAExp)) ∘
              fun H ↦ GuardedExpr.ext G (.char (.inl a)) H (1 : S)) H =
            evalKAT hA hP (kaToKAT (G.toKAExp α S)) * hA a *
              evalKAT hA hP (kaToKAT (H.toKAExp α S)) := by
          intro H _
          simp only [Function.comp_apply, GuardedExpr.toKAExp_ext, evalKAT_kaToKAT, evalKA_sact,
            evalKA_mul, evalKA_char, KleeneSAlgebra.sact_one]
        rw [List.map_congr_left hcongr, allAtoms_sum, ← Finset.mul_sum,
          evalAtom_sum_eq_one hA hhP, mul_one]
      have houter : ∀ G ∈ allAtoms Φ,
          (((allAtoms Φ).map fun H ↦ GuardedExpr.ext G (.char (.inl a)) H (1 : S)).map
            fun g ↦ evalKAT hA hP (kaToKAT g.toKAExp)).sum =
          evalKAT hA hP (kaToKAT (G.toKAExp α S)) * hA a := fun G _ ↦ hinner G
      rw [List.map_congr_left houter, allAtoms_sum, ← Finset.sum_mul,
        evalAtom_sum_eq_one hA hhP, one_mul, evalKAT_kaToKAT, evalKA_char]
    | inr l =>
      cases l with
      | pos p =>
        rw [hatBNF, GuardedSum.evalKAT_toKAExp, List.map_map]
        have hcongr1 : ∀ G ∈ (allAtoms Φ).filter (fun G ↦ G p),
            ((fun g : GuardedExpr α Φ S ↦ evalKAT hA hP (kaToKAT g.toKAExp)) ∘
              fun G ↦ GuardedExpr.atom G (1 : S)) G =
            evalKAT hA hP (kaToKAT (G.toKAExp α S)) := by
          intro G _
          simp only [Function.comp_apply, GuardedExpr.toKAExp_atom, evalKAT_kaToKAT, evalKA_sact,
            KleeneSAlgebra.sact_one]
        rw [List.map_congr_left hcongr1]
        have htoList : ∀ (l : List (Atom Φ)),
            ((l.filter fun G ↦ G p).map fun G ↦
              evalKAT hA hP (kaToKAT (G.toKAExp α S))).sum =
            (l.map fun G ↦ if G p then evalKAT hA hP (kaToKAT (G.toKAExp α S)) else 0).sum := by
          intro l
          induction l with
          | nil => rfl
          | cons G l ihl =>
            cases hGp : G p
            · simp only [List.filter_cons, hGp, Bool.false_eq_true, ↓reduceIte, List.map_cons,
                List.sum_cons, zero_add, ihl]
            · simp only [List.filter_cons, hGp, ↓reduceIte, List.map_cons, List.sum_cons, ihl]
        rw [htoList (allAtoms Φ)]
        have hcongr2 : ∀ G ∈ allAtoms Φ,
            (if G p then evalKAT hA hP (kaToKAT (G.toKAExp α S)) else 0) =
              evalKAT hA hP (kaToKAT (G.toKAExp α S)) * hP p :=
          fun G _ ↦ (evalAtom_mul_pos hA hhP G p).symm
        rw [List.map_congr_left hcongr2, allAtoms_sum, ← Finset.sum_mul,
          evalAtom_sum_eq_one hA hhP, one_mul, evalKAT_kaToKAT, evalKA_char]
      | neg p =>
        rw [hatBNF, GuardedSum.evalKAT_toKAExp, List.map_map]
        have hcongr1 : ∀ G ∈ (allAtoms Φ).filter (fun G ↦ !(G p)),
            ((fun g : GuardedExpr α Φ S ↦ evalKAT hA hP (kaToKAT g.toKAExp)) ∘
              fun G ↦ GuardedExpr.atom G (1 : S)) G =
            evalKAT hA hP (kaToKAT (G.toKAExp α S)) := by
          intro G _
          simp only [Function.comp_apply, GuardedExpr.toKAExp_atom, evalKAT_kaToKAT, evalKA_sact,
            KleeneSAlgebra.sact_one]
        rw [List.map_congr_left hcongr1]
        have htoList : ∀ (l : List (Atom Φ)),
            ((l.filter fun G ↦ !(G p)).map fun G ↦
              evalKAT hA hP (kaToKAT (G.toKAExp α S))).sum =
            (l.map fun G ↦ if G p then 0 else evalKAT hA hP (kaToKAT (G.toKAExp α S))).sum := by
          intro l
          induction l with
          | nil => rfl
          | cons G l ihl =>
            cases hGp : G p
            · simp only [List.filter_cons, hGp, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
                List.map_cons, List.sum_cons, ihl]
            · simp only [List.filter_cons, hGp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                List.map_cons, List.sum_cons, zero_add, ihl]
        rw [htoList (allAtoms Φ)]
        have hcongr2 : ∀ G ∈ allAtoms Φ,
            (if G p then 0 else evalKAT hA hP (kaToKAT (G.toKAExp α S))) =
              evalKAT hA hP (kaToKAT (G.toKAExp α S)) *
                KleeneSAlgebraWithTests.testCompl (S := S) (hP p) :=
          fun G _ ↦ (evalAtom_mul_neg hA hhP G p).symm
        rw [List.map_congr_left hcongr2, allAtoms_sum, ← Finset.sum_mul,
          evalAtom_sum_eq_one hA hhP, one_mul, evalKAT_kaToKAT, evalKA_char]
  | add e f ihe ihf =>
    rw [hatBNF, guardedSum_eval_gAdd, ihe, ihf]
    simp only [evalKAT_kaToKAT, evalKA_add]
  | mul e f ihe ihf =>
    rw [hatBNF, guardedSum_eval_gMul hA hhP, ihe, ihf]
    simp only [evalKAT_kaToKAT, evalKA_mul]
  | sact e s ihe =>
    rw [hatBNF, guardedSum_eval_gSact, ihe]
    simp only [evalKAT_kaToKAT, evalKA_sact]
  | star e ihe =>
    rw [hatBNF, guardedSum_eval_gStar hA hhP, ihe]
    simp only [evalKAT_kaToKAT, evalKA_star]

/-- **Lemma 2(1) (`lem:hat-1`, `main.tex:358`)**, universe-polymorphic form:
in every `KleeneSAlgebraWithTests S X`, `ê` evaluates identically to `e`. -/
theorem evalKAT_hat_eq (hA : α → X) {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p)) (e : KATExp α Φ S) :
    evalKAT hA hP (kaToKAT (hat e).toKAExp) = evalKAT hA hP e := by
  rw [hat, evalKAT_hatBNF_eq hA hhP, evalKAT_kaToKAT_katToBNF hA hP hhP]

end HatEquiv

/-- **Lemma 2(1) (`lem:hat-1`, `main.tex:358`)**: `KAT(S) ⊨ e ≈ ê`. -/
theorem hat_katValid {α : Type u} {Φ : Type v} {S : Type w}
    [Fintype Φ] [CopiSemiring S] [Fintype S] (e : KATExp α Φ S) :
    KATValid S e (kaToKAT (hat e).toKAExp) := by
  intro X _ hA hP hhP
  exact (evalKAT_hat_eq hA hhP e).symm

/-! ### Lemma 2(2), Theorem 2 (`thm:Lan`), and Corollary 2 (`coro:Lan`) -/

section LanguageCompleteness

/-- Every `hatBNF e` is a proper guarded sum. -/
theorem isProper_hatBNF {α Φ S : Type*} [Fintype Φ] [CopiSemiring S] [Fintype S]
    (e : KAExp (α ⊕ Lit Φ) S) : (hatBNF e).IsProper := by
  induction e with
  | zero => exact isProper_gZero
  | one => exact isProper_gOne
  | char x =>
    cases x with
    | inl a =>
      refine GuardedSum.isProper_of_forall fun g hg ↦ ?_
      simp only [hatBNF, List.mem_flatMap, List.mem_map] at hg
      obtain ⟨G, _, H, _, rfl⟩ := hg
      exact isProper_ext_char G H a
    | inr l =>
      cases l with
      | pos p =>
        refine GuardedSum.isProper_of_forall fun g hg ↦ ?_
        simp only [hatBNF, List.mem_map] at hg
        obtain ⟨G, _, rfl⟩ := hg
        exact isProper_atom G 1
      | neg p =>
        refine GuardedSum.isProper_of_forall fun g hg ↦ ?_
        simp only [hatBNF, List.mem_map] at hg
        obtain ⟨G, _, rfl⟩ := hg
        exact isProper_atom G 1
  | add e f ihe ihf => exact isProper_gAdd ihe ihf
  | mul e f ihe ihf => exact isProper_gMul ihe ihf
  | sact e s ihe => exact isProper_gSact ihe s
  | star e ihe => exact isProper_gStar ihe

/-- Every `hat e` is a proper guarded sum. -/
theorem isProper_hat {α Φ S : Type*} [Fintype Φ] [CopiSemiring S] [Fintype S]
    (e : KATExp α Φ S) : (hat e).IsProper :=
  isProper_hatBNF (katToBNF e)

/-- **Lemma 2(2) (`lem:hat-2`, `main.tex:359`)**: `ℒ(ê) = liftGuarded (𝒢(ê))`. -/
theorem hat_stdLang_eq_stdGuardedLang {α Φ S : Type*} [Fintype Φ] [CopiSemiring S] [Fintype S]
    (e : KATExp α Φ S) :
    stdLang CopiSemiring.add_idem (hat e).toKAExp =
      liftGuarded (stdGuardedLang CopiSemiring.add_idem (kaToKAT (hat e).toKAExp)) :=
  (isProper_hat e).stdLang_eq

/-- Combining Lemma 2(1) and Lemma 2(2): `ℒ(ê) = liftGuarded (𝒢(e))`. -/
theorem hat_stdLang_eq_liftGuarded_stdGuardedLang {α Φ S : Type*} [Fintype Φ]
    [CopiSemiring S] [Fintype S] (e : KATExp α Φ S) :
    stdLang CopiSemiring.add_idem (hat e).toKAExp =
      liftGuarded (stdGuardedLang CopiSemiring.add_idem e) := by
  rw [hat_stdLang_eq_stdGuardedLang]
  congr 1
  let _inst := GuardedSeries.kleeneSAlgebraWithTestsOfIdem
    (α := α) (Φ := Φ) (S := S) CopiSemiring.add_idem
  rw [stdGuardedLang_eq_evalKAT, stdGuardedLang_eq_evalKAT]
  exact evalKAT_hat_eq _ (fun p ↦ isTest_stdGuardedTest (α := α) (S := S) p) e

/-- Universe-polymorphic guarded-language completeness: if `𝒢(e) = 𝒢(f)`, then `e` and `f`
evaluate identically in EVERY `KleeneSAlgebraWithTests S X` (for any finite `CopiSemiring S` and
finite `α`, `Φ`). -/
theorem evalKAT_eq_of_stdGuardedLang_eq {α : Type u} {Φ : Type v} {S : Type w} {X : Type z}
    [Finite α] [Finite Φ] [CopiSemiring S] [Fintype S] [KleeneSAlgebraWithTests S X]
    {e f : KATExp α Φ S}
    (hG : stdGuardedLang CopiSemiring.add_idem e = stdGuardedLang CopiSemiring.add_idem f)
    (hA : α → X) {hP : Φ → X}
    (hhP : ∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p)) :
    evalKAT hA hP e = evalKAT hA hP f := by
  classical
  let _ : Fintype Φ := Fintype.ofFinite Φ
  have hL : stdLang CopiSemiring.add_idem (hat e).toKAExp =
      stdLang CopiSemiring.add_idem (hat f).toKAExp := by
    rw [hat_stdLang_eq_liftGuarded_stdGuardedLang, hat_stdLang_eq_liftGuarded_stdGuardedLang, hG]
  have : Finite (Lit Φ) := by
    refine Finite.of_equiv (Φ ⊕ Φ)
      { toFun := fun x ↦ match x with | .inl p => .pos p | .inr p => .neg p
        invFun := fun l ↦ match l with | .pos p => .inl p | .neg p => .inr p
        left_inv := fun x ↦ by cases x <;> rfl
        right_inv := fun l ↦ by cases l <;> rfl }
  have hHat : evalKAT hA hP (kaToKAT (hat e).toKAExp) =
      evalKAT hA hP (kaToKAT (hat f).toKAExp) := by
    rw [evalKAT_kaToKAT, evalKAT_kaToKAT]
    exact evalKA_eq_of_stdLang_eq CopiSemiring.add_idem hL _
  rw [← evalKAT_hat_eq hA hhP e, ← evalKAT_hat_eq hA hhP f, hHat]

/-- **Corollary 2 (`coro:Lan`, `main.tex:390-393`)**: For any finite copi-semiring `S` and finite
`α, Φ`, `KAT(S) ⊨ e ≈ f` if and only if `𝒢(e) = 𝒢(f)`. -/
theorem stdGuardedLang_completeness {α : Type u} {Φ : Type v} {S : Type w}
    [Finite α] [Finite Φ] [CopiSemiring S] [Fintype S] (e f : KATExp α Φ S) :
    KATValid S e f ↔
      stdGuardedLang CopiSemiring.add_idem e = stdGuardedLang CopiSemiring.add_idem f := by
  constructor
  · intro hvalid
    let _inst := GuardedSeries.kleeneSAlgebraWithTestsOfIdem
      (α := α) (Φ := Φ) (S := S) CopiSemiring.add_idem
    rw [stdGuardedLang_eq_evalKAT, stdGuardedLang_eq_evalKAT]
    exact hvalid (GuardedSeries α Φ S) (stdGuardedAct (α := α) (Φ := Φ) (S := S))
      (stdGuardedTest (α := α) (S := S)) (fun p ↦ isTest_stdGuardedTest (α := α) (S := S) p)
  · intro hG X _ hA hP hhP
    exact evalKAT_eq_of_stdGuardedLang_eq hG hA hhP

/-- **Theorem 2 (`thm:Lan`, `main.tex:367-370`)**: Language completeness for finitely weighted
Kleene algebra with tests: for any finite copi-semiring `S` and finite `α, Φ`,
`KAT(S) ⊨ e ≈ f` if and only if `S^{rat}⟨⟨Σ_Φ*⟩⟩ ⊨ e ≈ f`. -/
theorem language_completeness {α : Type u} {Φ : Type v} {S : Type w}
    [Finite α] [Finite Φ] [CopiSemiring S] [Fintype S] (e f : KATExp α Φ S) :
    KATValid S e f ↔ RationalGuardedSeriesValid CopiSemiring.add_idem e f := by
  constructor
  · intro hvalid hA hP hhP
    let _inst := RationalGuardedSeries.kleeneSAlgebraWithTestsOfIdem
      (α := α) (Φ := Φ) (S := S) CopiSemiring.add_idem
    exact hvalid (RationalGuardedSeries α Φ S) hA hP hhP
  · intro hrat
    rw [stdGuardedLang_completeness]
    let _inst := RationalGuardedSeries.kleeneSAlgebraWithTestsOfIdem
      (α := α) (Φ := Φ) (S := S) CopiSemiring.add_idem
    have hstd : stdGuardedLangRat CopiSemiring.add_idem e =
        stdGuardedLangRat CopiSemiring.add_idem f := by
      rw [stdGuardedLangRat_eq_evalKAT, stdGuardedLangRat_eq_evalKAT]
      exact hrat
        (fun a ↦ ⟨stdGuardedAct a, .of_poly (isPolynomial_stdGuardedAct a)⟩)
        (fun p ↦ ⟨stdGuardedTest p, .of_poly (isPolynomial_stdGuardedTest p)⟩)
        (fun p ↦ isTest_stdGuardedTest (α := α) (S := S) p)
    rw [← stdGuardedLangRat_val CopiSemiring.add_idem e,
      ← stdGuardedLangRat_val CopiSemiring.add_idem f, hstd]

end LanguageCompleteness

/-! ### Compiling Counterexamples for Uncoalesced Literal Definition 8 (`main.tex:332`) -/

section LiteralDef8Counterexample

/-- Literal uncoalesced `gStar` from `main.tex:332`, forming
`f = (head(g) · body(g) · e^{[*]} · head(g)) ⊙ weight(g)` by raw expression concatenation rather
than coalesced fusion. -/
noncomputable def gStarLiteral {α Φ S : Type*} [Fintype Φ] [Mul S] [One S] :
    GuardedSum α Φ S → GuardedSum α Φ S
  | [] => gOne α Φ S
  | [g] => gStarSingle g
  | g :: gs =>
      let eStar := gStarLiteral gs
      match g with
      | .zero => eStar
      | .atom _ _ => eStar
      | .ext G e₁ H s =>
          let f : GuardedExpr α Φ S :=
            .ext G (.mul (.mul e₁ (H.toKAExp α S)) eStar.toKAExp) G s
          gAdd eStar (gMul (gMul (gMul eStar (gStarSingle f)) [g]) eStar)

/-- Literal `hatBNF` using `gStarLiteral` from `main.tex:332`. -/
noncomputable def hatBNFLiteral {α Φ S : Type*} [Fintype Φ] [One S] [Mul S] :
    KAExp (α ⊕ Lit Φ) S → GuardedSum α Φ S
  | .zero => gZero α Φ S
  | .one => gOne α Φ S
  | .char (.inl a) =>
      (allAtoms Φ).flatMap fun G ↦ (allAtoms Φ).map fun H ↦ .ext G (.char (.inl a)) H 1
  | .char (.inr (.pos p)) =>
      ((allAtoms Φ).filter fun G ↦ G p).map fun G ↦ .atom G 1
  | .char (.inr (.neg p)) =>
      ((allAtoms Φ).filter fun G ↦ !(G p)).map fun G ↦ .atom G 1
  | .add e f => gAdd (hatBNFLiteral e) (hatBNFLiteral f)
  | .mul e f => gMul (hatBNFLiteral e) (hatBNFLiteral f)
  | .sact e s => gSact (hatBNFLiteral e) s
  | .star e => gStarLiteral (hatBNFLiteral e)

/-- Literal `hat` using `gStarLiteral` (`main.tex:332, 338-353`). -/
noncomputable def hatLiteral {α Φ S : Type*} [Fintype Φ] [One S] [Mul S] (e : KATExp α Φ S) :
    GuardedSum α Φ S :=
  hatBNFLiteral (katToBNF e)

private lemma atom_mem_gStarLiteral {α Φ S : Type*} [Fintype Φ] [Mul S] [One S]
    (gs : GuardedSum α Φ S) (G : Atom Φ) :
    GuardedExpr.atom (α := α) G (1 : S) ∈ gStarLiteral gs := by
  have hG : GuardedExpr.atom (α := α) G (1 : S) ∈ gOne α Φ S := mem_gOne_iff.2 ⟨G, rfl⟩
  induction gs with
  | nil => exact hG
  | cons g gs ih =>
    cases gs with
    | nil =>
      cases g with
      | zero => rw [gStarLiteral, gStarSingle_zero]; exact hG
      | atom _ _ => rw [gStarLiteral, gStarSingle_atom]; exact hG
      | ext G' e' H' s' =>
        by_cases hGH : G' = H'
        · subst hGH
          rw [gStarLiteral, gStarSingle_ext_self]
          exact List.mem_append_left _ hG
        · rw [gStarLiteral, gStarSingle_ext_ne hGH]
          exact List.mem_append_left _ hG
    | cons g' gs' =>
      cases g with
      | zero => exact ih
      | atom _ _ => exact ih
      | ext G' e' H' s' =>
        exact mem_gAdd_iff.2 (Or.inl ih)

private lemma stdLang_le_of_mem_guardedSum {α Φ S : Type*} [Fintype Φ] [CopiSemiring S]
    [Fintype S] {gs : GuardedSum α Φ S} {g : GuardedExpr α Φ S} (hg : g ∈ gs)
    (w : List (α ⊕ Lit Φ)) :
    (stdLang CopiSemiring.add_idem g.toKAExp).coeff w ≤
      (stdLang CopiSemiring.add_idem gs.toKAExp).coeff w := by
  rw [GuardedSum.stdLang_toKAExp, FPS.list_sum_coeff]
  induction gs with
  | nil => cases hg
  | cons g' gs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hg with rfl | hmem
    · exact copo_le_add_right _ _
    · exact (ih hmem).trans (copo_le_add_left _ _)

private lemma fps_mul_coeff_ge {β S : Type*} [CopoSemiring S]
    (p q : FPS β S) (u v : List β) :
    p.coeff u * q.coeff v ≤ (p * q).coeff (u ++ v) := by
  rw [FPS.mul_coeff]
  have hmem : u.length ∈ Finset.range ((u ++ v).length + 1) := by
    simp only [Finset.mem_range, List.length_append]
    omega
  have hle := copo_single_le_sum
    (f := fun k ↦ p.coeff ((u ++ v).take k) * q.coeff ((u ++ v).drop k)) hmem
  simpa only [List.take_left, List.drop_left] using hle

private lemma stdLang_mul_ge_one {β : Type*} {e₁ e₂ : KAExp β BoolSemiring} {u v : List β}
    (h₁ : (1 : BoolSemiring) ≤ (stdLang CopiSemiring.add_idem e₁).coeff u)
    (h₂ : (1 : BoolSemiring) ≤ (stdLang CopiSemiring.add_idem e₂).coeff v) :
    (1 : BoolSemiring) ≤ (stdLang CopiSemiring.add_idem (.mul e₁ e₂)).coeff (u ++ v) := by
  rw [stdLang_mul]
  calc (1 : BoolSemiring) = 1 * 1 := (one_mul 1).symm
    _ ≤ _ * _ := copo_mul_le_mul h₁ h₂
    _ ≤ _ := fps_mul_coeff_ge _ _ _ _

/-- Length of `σ.toWord` is `Fintype.card Φ + σ.steps.length * (Fintype.card Φ + 1)`. -/
private lemma length_guardedString_toWord {α Φ : Type*} [Fintype Φ] (σ : GuardedString α Φ) :
    σ.toWord.length = Fintype.card Φ + σ.steps.length * (Fintype.card Φ + 1) :=
  GuardedString.length_toWord σ

/-- Shared witness lemma: for any `G, H : Atom Bool` and nonempty
`rest : GuardedSum Unit Bool BoolSemiring`, `gStarLiteral (.ext G (.char (.inl ())) H 1 :: rest)`
is NOT proper (`wBad` has length `12 ≡ 0 (mod 3)`, whereas every guarded string over `Bool` has
word length `2 + 3k ≡ 2 (mod 3)`). -/
private lemma literal_gStar_cons_not_proper (G H : Atom Bool)
    (rest : GuardedSum Unit Bool BoolSemiring) (hrest : rest ≠ []) :
    stdLang CopiSemiring.add_idem
        (gStarLiteral (.ext G (.char (.inl ())) H 1 :: rest)).toKAExp ≠
      liftGuarded (stdGuardedLang CopiSemiring.add_idem
        (kaToKAT (gStarLiteral (.ext G (.char (.inl ())) H 1 :: rest)).toKAExp)) := by
  classical
  cases rest with
  | nil => exact absurd rfl hrest
  | cons g' gs' =>
    let rest' := g' :: gs'
    let eStar := gStarLiteral rest'
    let g := GuardedExpr.ext (α := Unit) (Φ := Bool) (S := BoolSemiring) G (.char (.inl ())) H 1
    let eLoop : KAExp (Unit ⊕ Lit Bool) BoolSemiring :=
      .mul (.mul (.char (.inl ())) (H.toKAExp Unit BoolSemiring)) eStar.toKAExp
    let f : GuardedExpr Unit Bool BoolSemiring := .ext G eLoop G 1
    let fStarBody : KAExp (Unit ⊕ Lit Bool) BoolSemiring :=
      .mul eLoop (.star (.sact (.mul (G.toKAExp Unit BoolSemiring) eLoop) 1))
    let gComb : GuardedExpr Unit Bool BoolSemiring :=
      .ext G (.mul (.mul fStarBody (G.toKAExp Unit BoolSemiring)) (.char (.inl ()))) H 1
    have hgComb_mem : gComb ∈ gStarLiteral (g :: rest') := by
      have hG_mem : GuardedExpr.atom (α := Unit) G (1 : BoolSemiring) ∈ eStar :=
        atom_mem_gStarLiteral rest' G
      have hH_mem : GuardedExpr.atom (α := Unit) H (1 : BoolSemiring) ∈ eStar :=
        atom_mem_gStarLiteral rest' H
      have hf_mem : GuardedExpr.ext G fStarBody G 1 ∈ gStarSingle f := by
        rw [gStarSingle_ext_self]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      have h1_mem : GuardedExpr.ext G fStarBody G 1 ∈ gMul eStar (gStarSingle f) := by
        rw [mem_gMul_iff]
        refine ⟨.atom G 1, hG_mem, .ext G fStarBody G 1, hf_mem, ?_⟩
        rw [GuardedExpr.fusion_atom_ext]
        simp only [↓reduceIte, one_mul]
      have h2_mem : gComb ∈ gMul (gMul eStar (gStarSingle f)) [g] := by
        rw [mem_gMul_iff]
        refine ⟨.ext G fStarBody G 1, h1_mem, g, List.mem_singleton_self _, ?_⟩
        rw [GuardedExpr.fusion_ext_ext]
        simp only [gComb, ↓reduceIte, one_mul]
      have h3_mem : gComb ∈ gMul (gMul (gMul eStar (gStarSingle f)) [g]) eStar := by
        rw [mem_gMul_iff]
        refine ⟨gComb, h2_mem, .atom H 1, hH_mem, ?_⟩
        rw [GuardedExpr.fusion_ext_atom]
        simp only [gComb, ↓reduceIte, mul_one]
      exact mem_gAdd_iff.2 (Or.inr h3_mem)
    let wBad : List (Unit ⊕ Lit Bool) :=
      G.toWord Unit ++ [.inl ()] ++ (H.toWord Unit ++ G.toWord Unit ++ G.toWord Unit) ++
        [.inl ()] ++ H.toWord Unit
    have h1_le : (1 : BoolSemiring) ≤ (stdLang CopiSemiring.add_idem gComb.toKAExp).coeff wBad := by
      have ha : (1 : BoolSemiring) ≤
          (stdLang CopiSemiring.add_idem
            (.char (.inl ()) : KAExp (Unit ⊕ Lit Bool) BoolSemiring)).coeff [.inl ()] := by
        simp only [stdLang_char, FPS.single_coeff, ↓reduceIte, le_refl]
      have hH_w : (1 : BoolSemiring) ≤
          (stdLang CopiSemiring.add_idem (H.toKAExp Unit BoolSemiring)).coeff (H.toWord Unit) := by
        simp only [Atom.stdLang_toKAExp, FPS.single_coeff, ↓reduceIte, le_refl]
      have hG_w : (1 : BoolSemiring) ≤
          (stdLang CopiSemiring.add_idem (G.toKAExp Unit BoolSemiring)).coeff (G.toWord Unit) := by
        simp only [Atom.stdLang_toKAExp, FPS.single_coeff, ↓reduceIte, le_refl]
      have heStar_G : (1 : BoolSemiring) ≤
          (stdLang CopiSemiring.add_idem eStar.toKAExp).coeff (G.toWord Unit) := by
        have hmem := stdLang_le_of_mem_guardedSum (atom_mem_gStarLiteral rest' G) (G.toWord Unit)
        simpa only [GuardedExpr.toKAExp_atom, stdLang_sact, Atom.stdLang_toKAExp,
          FPS.single_smulRight, one_mul, FPS.single_coeff, ↓reduceIte] using hmem
      have hstar_nil : (1 : BoolSemiring) ≤
          (stdLang CopiSemiring.add_idem
            (.star (.sact (.mul (G.toKAExp Unit BoolSemiring) eLoop) 1))).coeff [] := by
        rw [stdLang_star, FPS.kstar_coeff]
        have h0 := le_finSup (fun n : ℕ ↦
          ((stdLang CopiSemiring.add_idem
            (.sact (.mul (G.toKAExp Unit BoolSemiring) eLoop) 1)) ^ n).coeff []) 0
        simpa only [pow_zero, FPS.one_coeff, ↓reduceIte] using h0
      have heLoop : (1 : BoolSemiring) ≤
          (stdLang CopiSemiring.add_idem eLoop).coeff
            ([.inl ()] ++ H.toWord Unit ++ G.toWord Unit) :=
        stdLang_mul_ge_one (stdLang_mul_ge_one ha hH_w) heStar_G
      have hfBody : (1 : BoolSemiring) ≤
          (stdLang CopiSemiring.add_idem fStarBody).coeff
            ([.inl ()] ++ H.toWord Unit ++ G.toWord Unit) := by
        simpa only [List.append_nil] using stdLang_mul_ge_one heLoop hstar_nil
      have hmid : (1 : BoolSemiring) ≤
          (stdLang CopiSemiring.add_idem
            (.mul (.mul fStarBody (G.toKAExp Unit BoolSemiring)) (.char (.inl ())))).coeff
            ([.inl ()] ++ H.toWord Unit ++ G.toWord Unit ++ G.toWord Unit ++ [.inl ()]) :=
        stdLang_mul_ge_one (stdLang_mul_ge_one hfBody hG_w) ha
      have hw_eq : wBad =
          (G.toWord Unit ++
            ([.inl ()] ++ H.toWord Unit ++ G.toWord Unit ++ G.toWord Unit ++ [.inl ()])) ++
            H.toWord Unit := by
        simp only [wBad, List.append_assoc]
      rw [hw_eq, GuardedExpr.toKAExp_ext, stdLang_sact, FPS.smulRight_coeff, mul_one]
      exact stdLang_mul_ge_one (stdLang_mul_ge_one hG_w hmid) hH_w
    have hwBad_not_gs : ∀ σ : GuardedString Unit Bool, σ.toWord ≠ wBad := by
      intro σ hσ
      have hlen := congrArg List.length hσ
      rw [length_guardedString_toWord] at hlen
      simp only [wBad, List.length_append, List.length_singleton, Atom.length_toWord,
        Fintype.card_bool] at hlen
      omega
    intro heq
    have hcoeff := congrArg (fun p : FPS (Unit ⊕ Lit Bool) BoolSemiring ↦ p.coeff wBad) heq
    rw [liftGuarded_coeff_not_mem _ hwBad_not_gs] at hcoeff
    have hle : (1 : BoolSemiring) ≤ 0 :=
      (h1_le.trans (stdLang_le_of_mem_guardedSum hgComb_mem wBad)).trans_eq hcoeff
    have hzero : (1 : BoolSemiring) = 0 := le_antisymm hle (CopoSemiring.zero_le 1)
    exact Bool.noConfusion (congrArg BoolSemiring.val hzero)

/-- **Counterexample to uncoalesced Definition 8 (`main.tex:332`)**: on `BoolSemiring`, `α = Unit`,
`Φ = Bool`, `G₀ = fun _ ↦ true`, and `g = G₀ a G₀ ⊙ 1`, the literal `gStarLiteral [g, g]` is not
proper (`ℒ(gStarLiteral [g, g]) ≠ liftGuarded (𝒢(gStarLiteral [g, g]))`). -/
theorem literal_gStar_not_proper :
    let G₀ : Atom Bool := fun _ ↦ true
    let g : GuardedExpr Unit Bool BoolSemiring := .ext G₀ (.char (.inl ())) G₀ 1
    stdLang CopiSemiring.add_idem (gStarLiteral [g, g]).toKAExp ≠
      liftGuarded (stdGuardedLang CopiSemiring.add_idem (kaToKAT (gStarLiteral [g, g]).toKAExp)) :=
  literal_gStar_cons_not_proper (fun _ ↦ true) (fun _ ↦ true)
    [.ext (fun _ ↦ true) (.char (.inl ())) (fun _ ↦ true) 1] (List.cons_ne_nil _ _)

/-- **Counterexample to Lemma 2(2) under uncoalesced Definition 8 (`main.tex:332, 359`)**: on
`BoolSemiring`, `α = Unit`, `Φ = Bool`, for `e = a∗`, `hatLiteral e` fails Lemma 2(2)
(`ℒ(hatLiteral e) ≠ liftGuarded (𝒢(hatLiteral e))`). -/
theorem literal_hat_not_proper :
    stdLang CopiSemiring.add_idem
        (hatLiteral (.star (.act ()) : KATExp Unit Bool BoolSemiring)).toKAExp ≠
      liftGuarded (stdGuardedLang CopiSemiring.add_idem
        (kaToKAT (hatLiteral (.star (.act ()) : KATExp Unit Bool BoolSemiring)).toKAExp)) := by
  have hatoms_len : (allAtoms Bool).length = 4 := by
    rw [length_allAtoms, Atom.card]
    decide
  cases ha : allAtoms Bool with
  | nil => rw [ha] at hatoms_len; cases hatoms_len
  | cons G₁ restA =>
    cases restA with
    | nil => rw [ha] at hatoms_len; cases hatoms_len
    | cons G₂ restA' =>
      have hhat : hatLiteral (.star (.act ()) : KATExp Unit Bool BoolSemiring) =
          gStarLiteral (.ext G₁ (.char (.inl ())) G₁ 1 ::
            (.ext G₁ (.char (.inl ())) G₂ 1 ::
              (restA'.map (fun H ↦ GuardedExpr.ext G₁ (.char (.inl ())) H 1) ++
                (G₂ :: restA').flatMap fun G ↦
                  (G₁ :: G₂ :: restA').map fun H ↦
                    GuardedExpr.ext G (.char (.inl ())) H 1))) := by
        simp only [hatLiteral, katToBNF_star, katToBNF_act, hatBNFLiteral, ha, List.flatMap_cons,
          List.map_cons, List.cons_append]
      rw [hhat]
      exact literal_gStar_cons_not_proper G₁ G₁ _ (List.cons_ne_nil _ _)

end LiteralDef8Counterexample

end Papers.arxiv_2407_07570
