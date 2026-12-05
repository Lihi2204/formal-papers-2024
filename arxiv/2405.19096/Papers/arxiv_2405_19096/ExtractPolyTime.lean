module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Filippo De Bortoli,
   Patrick Koopmann, "The Precise Complexity of Reasoning in $\mathcal{ALC}$ with
   $\omega$-Admissible Concrete Domains (Extended Version)", arXiv:2405.19096,
   https://arxiv.org/abs/2405.19096. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19096.NormalizePolyTime

import Mathlib.Data.List.OfFn

/-!
# Polynomial-Time RPN Syntactic Extraction for $\mathcal{ALC}(\mathfrak{D})$ Ontologies

This module formalizes single-pass polynomial-time RPN extraction of the subconcept closure
$\mathcal{M}$, conjunction/existential/CD structure, signatures $\mathsf{N_R}(\mathcal{O})$,
$\mathsf{N_F}(\mathcal{O})$, $\mathsf{N_I}(\mathcal{A})$, and the successor bound $n_{\mathcal{O}}$
for the exponential-time type elimination algorithm (`UpperBound.lean`).

## Main definitions

* `ExtractState`, `rpnExtract`: single-pass RPN syntactic extractor.
* `ontClosureRPN`, `ontAndTriples`, `ontExTriples`, `ontCDEntries`, `ontRoles`, `ontFeats`,
  `ontInds`, `ontNO`: polynomial-time ontology extractors.

## Main results

* `mem_ontClosureRPN_iff`, `mem_ontAndTriples_iff`, `mem_ontExTriples_iff`,
  `mem_ontCDEntries_iff`, `mem_ontRoles_iff`, `mem_ontFeats_iff`, `mem_ontInds_iff`, `ontNO_eq`:
  exact semantic correspondence with the definitions in `TypeElimDefs.lean`.
* `computableInPolyTime_ontClosureRPN`, `computableInPolyTime_ontNO`: polynomial-time certificates.
-/

open FirstOrder FirstOrder.Language Cslib.Logic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

public section

namespace Papers.arxiv_2405_19096

/-! ### Polynomial-Time RPN Subconcept and Signature Extraction -/

/-- State of the single-pass RPN syntactic extractor:
`(stack, subs, andTriples, exTriples, cdEntries)`. -/
abbrev ExtractState : Type :=
  List (List ConceptToken) ×
  List (List ConceptToken) ×
  List (List ConceptToken × List ConceptToken × List ConceptToken) ×
  List (List ConceptToken × ℕ × List ConceptToken) ×
  List (List ConceptToken × ℕ × List FeaturePath)

/-- Encoding for `ExtractState`. -/
def encExtractState : ExtractState ↪ List Bool :=
  let encC := encList encConceptToken
  encPair (encList encC)
    (encPair (encList encC)
      (encPair (encList (encPair encC (encPair encC encC)))
        (encPair (encList (encPair encC (encPair encNat encC)))
          (encList (encPair encC (encPair encNat (encList encFeaturePath)))))))

/-- Single-token step of the RPN syntactic extractor. -/
def rpnExtractStep (st : ExtractState) (tok : ConceptToken) : ExtractState :=
  let (stack, subs, ands, exs, cds) := st
  let tg := tok.tag
  if tg == 0 || tg == 1 || tg == 8 then
    let c := [tok]
    (c :: stack, c :: subs, ands, exs, cds)
  else if tg == 7 then
    let c := [tok]
    (c :: stack, c :: subs, ands, exs, (c, tok.argNat, tok.argPaths) :: cds)
  else if tg == 2 || tg == 6 then
    let s := stack.headD []
    let c := s ++ [tok]
    (c :: stack.tail, c :: subs, ands, exs, cds)
  else if tg == 5 then
    let s := stack.headD []
    let c := s ++ [tok]
    (c :: stack.tail, c :: subs, ands, (c, tok.argNat, s) :: exs, cds)
  else if tg == 3 then
    let s₂ := stack.headD []
    let s₁ := stack.tail.headD []
    let c := s₁ ++ s₂ ++ [.and]
    (c :: stack.tail.tail, c :: subs, (c, s₁, s₂) :: ands, exs, cds)
  else
    let s₂ := stack.headD []
    let s₁ := stack.tail.headD []
    let c := s₁ ++ s₂ ++ [tok]
    (c :: stack.tail.tail, c :: subs, ands, exs, cds)

/-- Run the syntactic extractor over an RPN token list. -/
def rpnExtract (l : List ConceptToken) : ExtractState :=
  l.foldl rpnExtractStep ([], [], [], [], [])

private theorem rpnExtractStep_top (stk subs : List (List ConceptToken))
    (ands : List (List ConceptToken × List ConceptToken × List ConceptToken))
    (exs : List (List ConceptToken × ℕ × List ConceptToken))
    (cds : List (List ConceptToken × ℕ × List FeaturePath)) :
    rpnExtractStep (stk, subs, ands, exs, cds) .top =
      ([.top] :: stk, [.top] :: subs, ands, exs, cds) := by
  simp [rpnExtractStep]

private theorem rpnExtractStep_atom (stk subs : List (List ConceptToken))
    (ands : List (List ConceptToken × List ConceptToken × List ConceptToken))
    (exs : List (List ConceptToken × ℕ × List ConceptToken))
    (cds : List (List ConceptToken × ℕ × List FeaturePath)) (A : ℕ) :
    rpnExtractStep (stk, subs, ands, exs, cds) (.atom A) =
      ([.atom A] :: stk, [.atom A] :: subs, ands, exs, cds) := by
  simp [rpnExtractStep]

private theorem rpnExtractStep_neg (s : List ConceptToken) (stk subs : List (List ConceptToken))
    (ands : List (List ConceptToken × List ConceptToken × List ConceptToken))
    (exs : List (List ConceptToken × ℕ × List ConceptToken))
    (cds : List (List ConceptToken × ℕ × List FeaturePath)) :
    rpnExtractStep (s :: stk, subs, ands, exs, cds) .neg =
      ((s ++ [.neg]) :: stk, (s ++ [.neg]) :: subs, ands, exs, cds) := by
  simp [rpnExtractStep]

private theorem rpnExtractStep_and (s₂ s₁ : List ConceptToken) (stk subs : List (List ConceptToken))
    (ands : List (List ConceptToken × List ConceptToken × List ConceptToken))
    (exs : List (List ConceptToken × ℕ × List ConceptToken))
    (cds : List (List ConceptToken × ℕ × List FeaturePath)) :
    rpnExtractStep (s₂ :: s₁ :: stk, subs, ands, exs, cds) .and =
      ((s₁ ++ s₂ ++ [.and]) :: stk, (s₁ ++ s₂ ++ [.and]) :: subs,
        (s₁ ++ s₂ ++ [.and], s₁, s₂) :: ands, exs, cds) := by
  simp [rpnExtractStep]

private theorem rpnExtractStep_or (s₂ s₁ : List ConceptToken) (stk subs : List (List ConceptToken))
    (ands : List (List ConceptToken × List ConceptToken × List ConceptToken))
    (exs : List (List ConceptToken × ℕ × List ConceptToken))
    (cds : List (List ConceptToken × ℕ × List FeaturePath)) :
    rpnExtractStep (s₂ :: s₁ :: stk, subs, ands, exs, cds) .or =
      ((s₁ ++ s₂ ++ [.or]) :: stk, (s₁ ++ s₂ ++ [.or]) :: subs, ands, exs, cds) := by
  simp [rpnExtractStep]

private theorem rpnExtractStep_existsRole (s : List ConceptToken)
    (stk subs : List (List ConceptToken))
    (ands : List (List ConceptToken × List ConceptToken × List ConceptToken))
    (exs : List (List ConceptToken × ℕ × List ConceptToken))
    (cds : List (List ConceptToken × ℕ × List FeaturePath)) (r : ℕ) :
    rpnExtractStep (s :: stk, subs, ands, exs, cds) (.existsRole r) =
      ((s ++ [.existsRole r]) :: stk, (s ++ [.existsRole r]) :: subs,
        ands, (s ++ [.existsRole r], r, s) :: exs, cds) := by
  simp [rpnExtractStep]

private theorem rpnExtractStep_forallRole (s : List ConceptToken)
    (stk subs : List (List ConceptToken))
    (ands : List (List ConceptToken × List ConceptToken × List ConceptToken))
    (exs : List (List ConceptToken × ℕ × List ConceptToken))
    (cds : List (List ConceptToken × ℕ × List FeaturePath)) (r : ℕ) :
    rpnExtractStep (s :: stk, subs, ands, exs, cds) (.forallRole r) =
      ((s ++ [.forallRole r]) :: stk, (s ++ [.forallRole r]) :: subs, ands, exs, cds) := by
  simp [rpnExtractStep]

private theorem rpnExtractStep_existsCD (stk subs : List (List ConceptToken))
    (ands : List (List ConceptToken × List ConceptToken × List ConceptToken))
    (exs : List (List ConceptToken × ℕ × List ConceptToken))
    (cds : List (List ConceptToken × ℕ × List FeaturePath)) (p : ℕ) (ps : List FeaturePath) :
    rpnExtractStep (stk, subs, ands, exs, cds) (.existsCD p ps) =
      ([.existsCD p ps] :: stk, [.existsCD p ps] :: subs,
        ands, exs, ([.existsCD p ps], p, ps) :: cds) := by
  simp [rpnExtractStep]

private theorem rpnExtractStep_forallCD (stk subs : List (List ConceptToken))
    (ands : List (List ConceptToken × List ConceptToken × List ConceptToken))
    (exs : List (List ConceptToken × ℕ × List ConceptToken))
    (cds : List (List ConceptToken × ℕ × List FeaturePath)) (p : ℕ) (ps : List FeaturePath) :
    rpnExtractStep (stk, subs, ands, exs, cds) (.forallCD p ps) =
      ([.forallCD p ps] :: stk, [.forallCD p ps] :: subs, ands, exs, cds) := by
  simp [rpnExtractStep]

private theorem rpnExtractStep_foldl_toRPN {L : Language.{0, 0}} (v : Vocabulary L)
    (C : Concept L) :
    ∀ st : ExtractState,
      let res := (C.toRPN v).foldl rpnExtractStep st
      res.1 = C.toRPN v :: st.1 ∧
      (∀ r, r ∈ res.2.1 ↔ r ∈ st.2.1 ∨ ∃ D ∈ C.subconcepts, D.toRPN v = r) ∧
      (∀ t, t ∈ res.2.2.1 ↔ t ∈ st.2.2.1 ∨
        ∃ C₁ C₂, Concept.and C₁ C₂ ∈ C.subconcepts ∧
          t = ((Concept.and C₁ C₂).toRPN v, C₁.toRPN v, C₂.toRPN v)) ∧
      (∀ t, t ∈ res.2.2.2.1 ↔ t ∈ st.2.2.2.1 ∨
        ∃ r D, Concept.existsRole r D ∈ C.subconcepts ∧
          t = ((Concept.existsRole r D).toRPN v, r, D.toRPN v)) ∧
      (∀ t, t ∈ res.2.2.2.2 ↔ t ∈ st.2.2.2.2 ∨
        ∃ (k : ℕ) (P : L.Relations k) (ps : Fin k → FeaturePath),
          Concept.existsCD k P ps ∈ C.subconcepts ∧
          t = ((Concept.existsCD k P ps).toRPN v, v.index ⟨k, P⟩, List.ofFn ps)) := by
  induction C with
  | top =>
    intro ⟨stk, subs, ands, exs, cds⟩
    simp only [Concept.toRPN_top, List.foldl_cons, List.foldl_nil, rpnExtractStep_top,
      Concept.subconcepts_top, List.mem_singleton]
    refine ⟨trivial, fun r => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · simp only [List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact Or.inr ⟨.top, rfl, Concept.toRPN_top v⟩
        · exact Or.inl h
      · rintro (h | ⟨_, rfl, rfl⟩)
        · exact Or.inr h
        · exact Or.inl (Concept.toRPN_top v)
    · simp
    · simp
    · simp
  | atom A =>
    intro ⟨stk, subs, ands, exs, cds⟩
    simp only [Concept.toRPN_atom, List.foldl_cons, List.foldl_nil, rpnExtractStep_atom,
      Concept.subconcepts_atom, List.mem_singleton]
    refine ⟨trivial, fun r => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · simp only [List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact Or.inr ⟨.atom A, rfl, Concept.toRPN_atom v A⟩
        · exact Or.inl h
      · rintro (h | ⟨_, rfl, rfl⟩)
        · exact Or.inr h
        · exact Or.inl (Concept.toRPN_atom v A)
    · simp
    · simp
    · simp
  | neg C ih =>
    intro st
    simp only [Concept.toRPN_neg, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h := ih st
    rcases hst1 : (C.toRPN v).foldl rpnExtractStep st with ⟨stk, subs, ands, exs, cds⟩
    rw [hst1] at h
    rcases h with ⟨hstk, hsubs, hands, hexs, hcds⟩
    simp only at hstk hsubs hands hexs hcds
    subst hstk
    rw [rpnExtractStep_neg]
    refine ⟨rfl, fun r => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · simp only [List.mem_cons, hsubs, Concept.subconcepts_neg]
      constructor
      · rintro (rfl | hs | ⟨D, hD, rfl⟩)
        · exact Or.inr ⟨.neg C, Or.inl rfl, Concept.toRPN_neg v C⟩
        · exact Or.inl hs
        · exact Or.inr ⟨D, Or.inr hD, rfl⟩
      · rintro (hs | ⟨D, rfl | hD, rfl⟩)
        · exact Or.inr (Or.inl hs)
        · exact Or.inl (Concept.toRPN_neg v C)
        · exact Or.inr (Or.inr ⟨D, hD, rfl⟩)
    · simp only [hands, Concept.subconcepts_neg, List.mem_cons, reduceCtorEq, false_or]
    · simp only [hexs, Concept.subconcepts_neg, List.mem_cons, reduceCtorEq, false_or]
    · simp only [hcds, Concept.subconcepts_neg, List.mem_cons, reduceCtorEq, false_or]
  | and C₁ C₂ ih₁ ih₂ =>
    intro st
    simp only [Concept.toRPN_and, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h1 := ih₁ st
    rcases hst1 : (C₁.toRPN v).foldl rpnExtractStep st with ⟨stk₁, subs₁, ands₁, exs₁, cds₁⟩
    rw [hst1] at h1
    have h2 := ih₂ (stk₁, subs₁, ands₁, exs₁, cds₁)
    rcases hst2 : (C₂.toRPN v).foldl rpnExtractStep (stk₁, subs₁, ands₁, exs₁, cds₁) with
      ⟨stk₂, subs₂, ands₂, exs₂, cds₂⟩
    rw [hst2] at h2
    rcases h1 with ⟨hstk1, hsubs1, hands1, hexs1, hcds1⟩
    rcases h2 with ⟨hstk2, hsubs2, hands2, hexs2, hcds2⟩
    simp only at hstk1 hsubs1 hands1 hexs1 hcds1 hstk2 hsubs2 hands2 hexs2 hcds2
    subst hstk1; subst hstk2
    rw [rpnExtractStep_and]
    refine ⟨rfl, fun r => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · simp only [List.mem_cons, hsubs2, hsubs1, Concept.subconcepts_and, List.mem_append]
      constructor
      · rintro (rfl | (hs | ⟨D, hD, rfl⟩) | ⟨D, hD, rfl⟩)
        · exact Or.inr ⟨.and C₁ C₂, Or.inl rfl, Concept.toRPN_and v C₁ C₂⟩
        · exact Or.inl hs
        · exact Or.inr ⟨D, Or.inr (Or.inl hD), rfl⟩
        · exact Or.inr ⟨D, Or.inr (Or.inr hD), rfl⟩
      · rintro (hs | ⟨D, rfl | h1 | h2, rfl⟩)
        · exact Or.inr (Or.inl (Or.inl hs))
        · exact Or.inl (Concept.toRPN_and v C₁ C₂)
        · exact Or.inr (Or.inl (Or.inr ⟨D, h1, rfl⟩))
        · exact Or.inr (Or.inr ⟨D, h2, rfl⟩)
    · simp only [List.mem_cons, hands2, hands1, Concept.subconcepts_and, List.mem_append]
      constructor
      · rintro (rfl | (hs | ⟨D₁, D₂, hD, rfl⟩) | ⟨D₁, D₂, hD, rfl⟩)
        · exact Or.inr ⟨C₁, C₂, Or.inl rfl, rfl⟩
        · exact Or.inl hs
        · exact Or.inr ⟨D₁, D₂, Or.inr (Or.inl hD), by rw [Concept.toRPN_and]⟩
        · exact Or.inr ⟨D₁, D₂, Or.inr (Or.inr hD), by rw [Concept.toRPN_and]⟩
      · rintro (hs | ⟨D₁, D₂, hEq | h1 | h2, rfl⟩)
        · exact Or.inr (Or.inl (Or.inl hs))
        · cases hEq; exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr ⟨D₁, D₂, h1, by rw [Concept.toRPN_and]⟩))
        · exact Or.inr (Or.inr ⟨D₁, D₂, h2, by rw [Concept.toRPN_and]⟩)
    · simp only [hexs2, hexs1, Concept.subconcepts_and, List.mem_cons, List.mem_append,
        reduceCtorEq, false_or]
      constructor
      · rintro ((hs | ⟨r, D, hD, rfl⟩) | ⟨r, D, hD, rfl⟩)
        · exact Or.inl hs
        · exact Or.inr ⟨r, D, Or.inl hD, rfl⟩
        · exact Or.inr ⟨r, D, Or.inr hD, rfl⟩
      · rintro (hs | ⟨r, D, h1 | h2, rfl⟩)
        · exact Or.inl (Or.inl hs)
        · exact Or.inl (Or.inr ⟨r, D, h1, rfl⟩)
        · exact Or.inr ⟨r, D, h2, rfl⟩
    · simp only [hcds2, hcds1, Concept.subconcepts_and, List.mem_cons, List.mem_append,
        reduceCtorEq, false_or]
      constructor
      · rintro ((hs | ⟨k, P, ps, hD, rfl⟩) | ⟨k, P, ps, hD, rfl⟩)
        · exact Or.inl hs
        · exact Or.inr ⟨k, P, ps, Or.inl hD, rfl⟩
        · exact Or.inr ⟨k, P, ps, Or.inr hD, rfl⟩
      · rintro (hs | ⟨k, P, ps, h1 | h2, rfl⟩)
        · exact Or.inl (Or.inl hs)
        · exact Or.inl (Or.inr ⟨k, P, ps, h1, rfl⟩)
        · exact Or.inr ⟨k, P, ps, h2, rfl⟩
  | or C₁ C₂ ih₁ ih₂ =>
    intro st
    simp only [Concept.toRPN_or, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h1 := ih₁ st
    rcases hst1 : (C₁.toRPN v).foldl rpnExtractStep st with ⟨stk₁, subs₁, ands₁, exs₁, cds₁⟩
    rw [hst1] at h1
    have h2 := ih₂ (stk₁, subs₁, ands₁, exs₁, cds₁)
    rcases hst2 : (C₂.toRPN v).foldl rpnExtractStep (stk₁, subs₁, ands₁, exs₁, cds₁) with
      ⟨stk₂, subs₂, ands₂, exs₂, cds₂⟩
    rw [hst2] at h2
    rcases h1 with ⟨hstk1, hsubs1, hands1, hexs1, hcds1⟩
    rcases h2 with ⟨hstk2, hsubs2, hands2, hexs2, hcds2⟩
    simp only at hstk1 hsubs1 hands1 hexs1 hcds1 hstk2 hsubs2 hands2 hexs2 hcds2
    subst hstk1; subst hstk2
    rw [rpnExtractStep_or]
    refine ⟨rfl, fun r => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · simp only [List.mem_cons, hsubs2, hsubs1, Concept.subconcepts_or, List.mem_append]
      constructor
      · rintro (rfl | (hs | ⟨D, hD, rfl⟩) | ⟨D, hD, rfl⟩)
        · exact Or.inr ⟨.or C₁ C₂, Or.inl rfl, Concept.toRPN_or v C₁ C₂⟩
        · exact Or.inl hs
        · exact Or.inr ⟨D, Or.inr (Or.inl hD), rfl⟩
        · exact Or.inr ⟨D, Or.inr (Or.inr hD), rfl⟩
      · rintro (hs | ⟨D, rfl | h1 | h2, rfl⟩)
        · exact Or.inr (Or.inl (Or.inl hs))
        · exact Or.inl (Concept.toRPN_or v C₁ C₂)
        · exact Or.inr (Or.inl (Or.inr ⟨D, h1, rfl⟩))
        · exact Or.inr (Or.inr ⟨D, h2, rfl⟩)
    · simp only [hands2, hands1, Concept.subconcepts_or, List.mem_cons, List.mem_append,
        reduceCtorEq, false_or]
      constructor
      · rintro ((hs | ⟨D₁, D₂, hD, rfl⟩) | ⟨D₁, D₂, hD, rfl⟩)
        · exact Or.inl hs
        · exact Or.inr ⟨D₁, D₂, Or.inl hD, rfl⟩
        · exact Or.inr ⟨D₁, D₂, Or.inr hD, rfl⟩
      · rintro (hs | ⟨D₁, D₂, h1 | h2, rfl⟩)
        · exact Or.inl (Or.inl hs)
        · exact Or.inl (Or.inr ⟨D₁, D₂, h1, rfl⟩)
        · exact Or.inr ⟨D₁, D₂, h2, rfl⟩
    · simp only [hexs2, hexs1, Concept.subconcepts_or, List.mem_cons, List.mem_append,
        reduceCtorEq, false_or]
      constructor
      · rintro ((hs | ⟨r, D, hD, rfl⟩) | ⟨r, D, hD, rfl⟩)
        · exact Or.inl hs
        · exact Or.inr ⟨r, D, Or.inl hD, rfl⟩
        · exact Or.inr ⟨r, D, Or.inr hD, rfl⟩
      · rintro (hs | ⟨r, D, h1 | h2, rfl⟩)
        · exact Or.inl (Or.inl hs)
        · exact Or.inl (Or.inr ⟨r, D, h1, rfl⟩)
        · exact Or.inr ⟨r, D, h2, rfl⟩
    · simp only [hcds2, hcds1, Concept.subconcepts_or, List.mem_cons, List.mem_append,
        reduceCtorEq, false_or]
      constructor
      · rintro ((hs | ⟨k, P, ps, hD, rfl⟩) | ⟨k, P, ps, hD, rfl⟩)
        · exact Or.inl hs
        · exact Or.inr ⟨k, P, ps, Or.inl hD, rfl⟩
        · exact Or.inr ⟨k, P, ps, Or.inr hD, rfl⟩
      · rintro (hs | ⟨k, P, ps, h1 | h2, rfl⟩)
        · exact Or.inl (Or.inl hs)
        · exact Or.inl (Or.inr ⟨k, P, ps, h1, rfl⟩)
        · exact Or.inr ⟨k, P, ps, h2, rfl⟩
  | existsRole r C ih =>
    intro st
    simp only [Concept.toRPN_existsRole, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h := ih st
    rcases hst1 : (C.toRPN v).foldl rpnExtractStep st with ⟨stk, subs, ands, exs, cds⟩
    rw [hst1] at h
    rcases h with ⟨hstk, hsubs, hands, hexs, hcds⟩
    simp only at hstk hsubs hands hexs hcds
    subst hstk
    rw [rpnExtractStep_existsRole]
    refine ⟨rfl, fun x => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · simp only [List.mem_cons, hsubs, Concept.subconcepts_existsRole]
      constructor
      · rintro (rfl | hs | ⟨D, hD, rfl⟩)
        · exact Or.inr ⟨.existsRole r C, Or.inl rfl, Concept.toRPN_existsRole v r C⟩
        · exact Or.inl hs
        · exact Or.inr ⟨D, Or.inr hD, rfl⟩
      · rintro (hs | ⟨D, rfl | hD, rfl⟩)
        · exact Or.inr (Or.inl hs)
        · exact Or.inl (Concept.toRPN_existsRole v r C)
        · exact Or.inr (Or.inr ⟨D, hD, rfl⟩)
    · simp only [hands, Concept.subconcepts_existsRole, List.mem_cons, reduceCtorEq, false_or]
    · simp only [List.mem_cons, hexs, Concept.subconcepts_existsRole]
      constructor
      · rintro (rfl | hs | ⟨r', D, hD, rfl⟩)
        · exact Or.inr ⟨r, C, Or.inl rfl, rfl⟩
        · exact Or.inl hs
        · exact Or.inr ⟨r', D, Or.inr hD, by rw [Concept.toRPN_existsRole]⟩
      · rintro (hs | ⟨r', D, hEq | hD, rfl⟩)
        · exact Or.inr (Or.inl hs)
        · cases hEq; exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨r', D, hD, by rw [Concept.toRPN_existsRole]⟩)
    · simp only [hcds, Concept.subconcepts_existsRole, List.mem_cons, reduceCtorEq, false_or]
  | forallRole r C ih =>
    intro st
    simp only [Concept.toRPN_forallRole, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h := ih st
    rcases hst1 : (C.toRPN v).foldl rpnExtractStep st with ⟨stk, subs, ands, exs, cds⟩
    rw [hst1] at h
    rcases h with ⟨hstk, hsubs, hands, hexs, hcds⟩
    simp only at hstk hsubs hands hexs hcds
    subst hstk
    rw [rpnExtractStep_forallRole]
    refine ⟨rfl, fun x => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · simp only [List.mem_cons, hsubs, Concept.subconcepts_forallRole]
      constructor
      · rintro (rfl | hs | ⟨D, hD, rfl⟩)
        · exact Or.inr ⟨.forallRole r C, Or.inl rfl, Concept.toRPN_forallRole v r C⟩
        · exact Or.inl hs
        · exact Or.inr ⟨D, Or.inr hD, rfl⟩
      · rintro (hs | ⟨D, rfl | hD, rfl⟩)
        · exact Or.inr (Or.inl hs)
        · exact Or.inl (Concept.toRPN_forallRole v r C)
        · exact Or.inr (Or.inr ⟨D, hD, rfl⟩)
    · simp only [hands, Concept.subconcepts_forallRole, List.mem_cons, reduceCtorEq, false_or]
    · simp only [hexs, Concept.subconcepts_forallRole, List.mem_cons, reduceCtorEq, false_or]
    · simp only [hcds, Concept.subconcepts_forallRole, List.mem_cons, reduceCtorEq, false_or]
  | existsCD k P ps =>
    intro ⟨stk, subs, ands, exs, cds⟩
    simp only [Concept.toRPN_existsCD, List.foldl_cons, List.foldl_nil, rpnExtractStep_existsCD,
      Concept.subconcepts_existsCD, List.mem_singleton]
    refine ⟨trivial, fun r => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · simp only [List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact Or.inr ⟨.existsCD k P ps, rfl, Concept.toRPN_existsCD v P ps⟩
        · exact Or.inl h
      · rintro (h | ⟨_, rfl, rfl⟩)
        · exact Or.inr h
        · exact Or.inl (Concept.toRPN_existsCD v P ps)
    · simp
    · simp
    · simp only [List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact Or.inr ⟨k, P, ps, rfl, rfl⟩
        · exact Or.inl h
      · rintro (h | ⟨k', P', ps', hEq, rfl⟩)
        · exact Or.inr h
        · cases hEq; exact Or.inl rfl
  | forallCD k P ps =>
    intro ⟨stk, subs, ands, exs, cds⟩
    simp only [Concept.toRPN_forallCD, List.foldl_cons, List.foldl_nil, rpnExtractStep_forallCD,
      Concept.subconcepts_forallCD, List.mem_singleton]
    refine ⟨trivial, fun r => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · simp only [List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact Or.inr ⟨.forallCD k P ps, rfl, Concept.toRPN_forallCD v P ps⟩
        · exact Or.inl h
      · rintro (h | ⟨_, rfl, rfl⟩)
        · exact Or.inr h
        · exact Or.inl (Concept.toRPN_forallCD v P ps)
    · simp
    · simp
    · simp

private theorem computableInPolyTime_rpnExtractStep :
    ComputableInPolyTime (fun p : ExtractState × ConceptToken => rpnExtractStep p.1 p.2)
      (encPair encExtractState encConceptToken) encExtractState := by
  let encC := encList encConceptToken
  let encAnd := encPair encC (encPair encC encC)
  let encEx := encPair encC (encPair encNat encC)
  let encCD := encPair encC (encPair encNat (encList encFeaturePath))
  let encT2 := encPair (encList encEx) (encList encCD)
  let encT3 := encPair (encList encAnd) encT2
  let encT4 := encPair (encList encC) encT3
  let encRaw := encPair (encList encC) encT4
  let encP := encPair encExtractState encConceptToken
  have hunpack : ComputableInPolyTime (fun p : ExtractState × ConceptToken => p.1)
      encP encRaw := (of_eq (fun _ => rfl)).comp (fst encExtractState encConceptToken)
  have hstk : ComputableInPolyTime (fun p : ExtractState × ConceptToken => p.1.1)
      encP (encList encC) := (fst (encList encC) encT4).comp hunpack
  have hT4 := (snd (encList encC) encT4).comp hunpack
  have hsubs : ComputableInPolyTime (fun p : ExtractState × ConceptToken => p.1.2.1)
      encP (encList encC) := (fst (encList encC) encT3).comp hT4
  have hT3 := (snd (encList encC) encT3).comp hT4
  have hands : ComputableInPolyTime (fun p : ExtractState × ConceptToken => p.1.2.2.1)
      encP (encList encAnd) := (fst (encList encAnd) encT2).comp hT3
  have hT2 := (snd (encList encAnd) encT2).comp hT3
  have hexs : ComputableInPolyTime (fun p : ExtractState × ConceptToken => p.1.2.2.2.1)
      encP (encList encEx) := (fst (encList encEx) (encList encCD)).comp hT2
  have hcds : ComputableInPolyTime (fun p : ExtractState × ConceptToken => p.1.2.2.2.2)
      encP (encList encCD) := (snd (encList encEx) (encList encCD)).comp hT2
  have htok := snd encExtractState encConceptToken
  have htg := computableInPolyTime_tokenTag.comp htok
  have hargN := computableInPolyTime_tokenArgNat.comp htok
  have hargP := computableInPolyTime_tokenArgPaths.comp htok
  have htagEq (k : Fin 9) := ComputableInPolyTime.beq htg (const k)
  have hhead := (headD (encA := encC) ([] : List ConceptToken)).comp hstk
  have htail := (listTail encC).comp hstk
  have hhead2 := (headD (encA := encC) ([] : List ConceptToken)).comp htail
  have htail2 := (listTail encC).comp htail
  have hsing := (ComputableInPolyTime.cons encConceptToken).comp (htok.prod (const []))
  have hmkC_un := (listAppend encConceptToken).comp (hhead.prod hsing)
  have hmkC_and := (listAppend encConceptToken).comp
    (((listAppend encConceptToken).comp (hhead2.prod hhead)).prod (const [ConceptToken.and]))
  have hmkC_bin := (listAppend encConceptToken).comp
    (((listAppend encConceptToken).comp (hhead2.prod hhead)).prod hsing)
  have hc0 := bool_or' (bool_or' (htagEq 0) (htagEq 1)) (htagEq 8)
  have hc2 := bool_or' (htagEq 2) (htagEq 6)
  have hc7 := htagEq 7
  have hc5 := htagEq 5
  have hc3 := htagEq 3
  have hnewC := ite' (bool_or' hc0 hc7) hsing
    (ite' (bool_or' hc2 hc5) hmkC_un (ite' hc3 hmkC_and hmkC_bin))
  have hnewStk := ite' (bool_or' hc0 hc7)
    ((ComputableInPolyTime.cons encC).comp (hnewC.prod hstk))
    (ite' (bool_or' hc2 hc5)
      ((ComputableInPolyTime.cons encC).comp (hnewC.prod htail))
      ((ComputableInPolyTime.cons encC).comp (hnewC.prod htail2)))
  have hnewSubs := (ComputableInPolyTime.cons encC).comp (hnewC.prod hsubs)
  have hnewAnds := ite' hc3
    ((ComputableInPolyTime.cons encAnd).comp ((hmkC_and.prod (hhead2.prod hhead)).prod hands))
    hands
  have hnewExs := ite' hc5
    ((ComputableInPolyTime.cons encEx).comp ((hmkC_un.prod (hargN.prod hhead)).prod hexs))
    hexs
  have hnewCds := ite' hc7
    ((ComputableInPolyTime.cons encCD).comp ((hsing.prod (hargN.prod hargP)).prod hcds))
    hcds
  have hall : ComputableInPolyTime _ encP encExtractState :=
    (of_eq (fun _ => rfl)).comp
      (hnewStk.prod (hnewSubs.prod (hnewAnds.prod (hnewExs.prod hnewCds))))
  refine hall.of_enc_eq fun p => ?_
  unfold rpnExtractStep
  rcases htg : p.2.tag with ⟨t, ht⟩
  interval_cases t <;> simp [htg]

private theorem length_encExtractState_le_sum (st : ExtractState) :
    let encC := encList encConceptToken
    let encAnd := encPair encC (encPair encC encC)
    let encEx := encPair encC (encPair encNat encC)
    let encCD := encPair encC (encPair encNat (encList encFeaturePath))
    (encExtractState st).length ≤
      16 * ((encList encC st.1).length + (encList encC st.2.1).length +
        (encList encAnd st.2.2.1).length + (encList encEx st.2.2.2.1).length +
        (encList encCD st.2.2.2.2).length + 1) := by
  simp only [encExtractState, length_encPair]
  omega

theorem computableInPolyTime_rpnExtract :
    ComputableInPolyTime rpnExtract (encList encConceptToken) encExtractState := by
  let encC := encList encConceptToken
  let encAnd := encPair encC (encPair encC encC)
  let encEx := encPair encC (encPair encNat encC)
  let encCD := encPair encC (encPair encNat (encList encFeaturePath))
  let baseStep (l : List ConceptToken) : ℕ :=
    4 * (encC l).length + 4 * (encConceptToken .and).length + 20
  let inv (l consumed : List ConceptToken) (st : ExtractState) : Prop :=
    let i := consumed.length
    let A := baseStep l
    (encList encC st.1).length ≤ i * A ∧
    (encList encC st.2.1).length ≤ i * (16 * (i + 1) * A) ∧
    (encList encAnd st.2.2.1).length ≤ i * (16 * (i + 1) * A) ∧
    (encList encEx st.2.2.2.1).length ≤ i * (16 * (i + 1) * A) ∧
    (encList encCD st.2.2.2.2).length ≤ i * (16 * (i + 1) * A)
  refine (foldl_spec (encA := encConceptToken) (encB := encExtractState) (encL := encC)
    (list := id) (init := fun _ => ([], [], [], [], [])) (step := rpnExtractStep)
    id' (const ([], [], [], [], [])) computableInPolyTime_rpnExtractStep
    inv (fun _ => by simp [inv]) ?_
    (size := fun l =>
      16 * (5 * ((encC l).length + 1) * (16 * ((encC l).length + 2) * baseStep l) + 1))
    (by
      let K := 4 * (encConceptToken .and).length + 20
      refine PolyBounded.of_forall_le (16 * (5 * 32 * (4 + K) + 1)) 3 fun l => ?_
      have hA : baseStep l ≤ (4 + K) * ((encC l).length + 1) := by
        simp only [baseStep, K]; nlinarith
      have h2 : (encC l).length + 2 ≤ 2 * ((encC l).length + 1) := by omega
      have hprod : ((encC l).length + 1) * (16 * ((encC l).length + 2) * baseStep l) ≤
          32 * (4 + K) * ((encC l).length + 1) ^ 3 := by
        have hstep : 16 * ((encC l).length + 2) * baseStep l ≤
            32 * (4 + K) * ((encC l).length + 1) ^ 2 := by
          have := Nat.mul_le_mul h2 hA
          nlinarith
        have := Nat.mul_le_mul_left ((encC l).length + 1) hstep
        nlinarith
      have h1 : 1 ≤ ((encC l).length + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
      nlinarith)
    ?_).1
  · intro l consumed st tok hpref ⟨h1, h2, h3, h4, h5⟩
    have htok_mem : tok ∈ l := hpref.subset (by simp)
    have htok_le : (encConceptToken tok).length ≤ (encList encConceptToken l).length :=
      SizedListEncoding.length_elem_le (encA := encConceptToken)
        (encL := encList encConceptToken) l tok htok_mem
    have hargN_le : (encNat tok.argNat).length ≤ (encConceptToken tok).length :=
      length_argNat_le_token tok
    have hargP_le : (encList encFeaturePath tok.argPaths).length ≤ (encConceptToken tok).length :=
      length_argPaths_le_token tok
    have hhead_le :
        (encList encConceptToken (st.1.headD [])).length ≤
          (encList (encList encConceptToken) st.1).length := by
      cases st.1 with
      | nil => simp [encList_nil]
      | cons x xs =>
        simp only [List.headD_cons, encList_cons, List.length_append, length_frame]; omega
    have hhead2_le :
        (encList encConceptToken (st.1.tail.headD [])).length ≤
          (encList (encList encConceptToken) st.1).length := by
      cases st.1 with
      | nil => simp [encList_nil]
      | cons x xs =>
        cases xs with
        | nil => simp [encList_nil]
        | cons y ys =>
          simp only [List.tail_cons, List.headD_cons, encList_cons, List.length_append,
            length_frame]
          omega
    have hstk_un :
        (encList (encList encConceptToken) ((st.1.headD [] ++ [tok]) :: st.1.tail)).length ≤
          (encList (encList encConceptToken) st.1).length + baseStep l := by
      cases st.1 with
      | nil =>
        simp only [List.headD_nil, List.tail_nil, List.nil_append, encList_cons, encList_nil,
          List.length_append, List.length_nil, length_frame, baseStep, encC]
        omega
      | cons s rest =>
        simp only [List.headD_cons, List.tail_cons, encList_cons, encList_nil, List.length_append,
          List.length_nil, length_frame, length_encList_append, baseStep, encC]
        omega
    have hstk_and :
        (encList (encList encConceptToken)
          ((st.1.tail.headD [] ++ st.1.headD [] ++ [.and]) :: st.1.tail.tail)).length ≤
          (encList (encList encConceptToken) st.1).length + baseStep l := by
      cases st.1 with
      | nil =>
        simp only [List.headD_nil, List.tail_nil, List.nil_append, encList_cons, encList_nil,
          List.length_append, List.length_nil, length_frame, baseStep, encC]
        omega
      | cons s₂ rest =>
        cases rest with
        | nil =>
          simp only [List.headD_cons, List.headD_nil, List.tail_cons, List.tail_nil,
            List.nil_append, encList_cons, encList_nil, List.length_append, List.length_nil,
            length_frame, length_encList_append, baseStep, encC]
          omega
        | cons s₁ rest' =>
          simp only [List.headD_cons, List.tail_cons, encList_cons, encList_nil,
            List.length_append, List.length_nil, length_frame, length_encList_append, baseStep,
            encC]
          omega
    have hstk_bin :
        (encList (encList encConceptToken)
          ((st.1.tail.headD [] ++ st.1.headD [] ++ [tok]) :: st.1.tail.tail)).length ≤
          (encList (encList encConceptToken) st.1).length + baseStep l := by
      cases st.1 with
      | nil =>
        simp only [List.headD_nil, List.tail_nil, List.nil_append, encList_cons, encList_nil,
          List.length_append, List.length_nil, length_frame, baseStep, encC]
        omega
      | cons s₂ rest =>
        cases rest with
        | nil =>
          simp only [List.headD_cons, List.headD_nil, List.tail_cons, List.tail_nil,
            List.nil_append, encList_cons, encList_nil, List.length_append, List.length_nil,
            length_frame, length_encList_append, baseStep, encC]
          omega
        | cons s₁ rest' =>
          simp only [List.headD_cons, List.tail_cons, encList_cons, encList_nil,
            List.length_append, List.length_nil, length_frame, length_encList_append, baseStep,
            encC]
          omega
    dsimp only [encC, encAnd, encEx, encCD] at h1 h2 h3 h4 h5
    set i := consumed.length
    set A := baseStep l
    have hA_ge : 4 * (encList encConceptToken l).length +
        4 * (encConceptToken .and).length + 20 = A := rfl
    have hstep_mono : i * (16 * (i + 1) * A) + 16 * (i + 1) * A ≤
        (i + 1) * (16 * (i + 1 + 1) * A) := by nlinarith
    have hgrow {X : ℕ} (hX : X ≤ i * (16 * (i + 1) * A)) {d : ℕ} (hd : d ≤ 16 * (i + 1) * A) :
        d + X ≤ (i + 1) * (16 * (i + 1 + 1) * A) := by
      omega
    have hstay {X : ℕ} (hX : X ≤ i * (16 * (i + 1) * A)) :
        X ≤ (i + 1) * (16 * (i + 1 + 1) * A) := by
      omega
    have h1_step {Y : ℕ} (hY : Y ≤ (encList (encList encConceptToken) st.1).length + A) :
        Y ≤ (i + 1) * A := by
      nlinarith
    have hhd1 : (encList encConceptToken (st.1.headD [])).length ≤ i * A := hhead_le.trans h1
    have hhd2 : (encList encConceptToken (st.1.tail.headD [])).length ≤ i * A := hhead2_le.trans h1
    have h16 : 16 * (i + 1) * A = 16 * (i * A) + 16 * A := by ring
    simp only [inv, List.length_append, List.length_singleton]
    dsimp only [encC, encAnd, encEx, encCD]
    change _ ∧ _ ∧ _ ∧ _ ∧ _
    unfold rpnExtractStep
    dsimp only
    split_ifs
    · simp only [encList_cons, encList_nil, List.length_append, List.length_nil, length_frame]
      exact ⟨by nlinarith, hgrow h2 (by omega), hstay h3, hstay h4, hstay h5⟩
    · simp only [encList_cons, encList_nil, List.length_append, List.length_nil, length_frame,
        length_encPair]
      exact ⟨by nlinarith, hgrow h2 (by omega), hstay h3, hstay h4, hgrow h5 (by omega)⟩
    · simp only [encList_cons, encList_nil, List.length_append, List.length_nil, length_frame,
        length_encList_append]
      exact ⟨h1_step (by simpa only [encList_cons, encList_nil, List.length_append,
        List.length_nil, length_frame, length_encList_append] using hstk_un),
        hgrow h2 (by omega), hstay h3, hstay h4, hstay h5⟩
    · simp only [encList_cons, encList_nil, List.length_append, List.length_nil, length_frame,
        length_encList_append, length_encPair]
      exact ⟨h1_step (by simpa only [encList_cons, encList_nil, List.length_append,
        List.length_nil, length_frame, length_encList_append] using hstk_un),
        hgrow h2 (by omega), hstay h3, hgrow h4 (by omega), hstay h5⟩
    · simp only [encList_cons, encList_nil, List.length_append, List.length_nil, length_frame,
        length_encList_append, length_encPair]
      exact ⟨h1_step (by simpa only [encList_cons, encList_nil, List.length_append,
        List.length_nil, length_frame, length_encList_append] using hstk_and),
        hgrow h2 (by omega), hgrow h3 (by omega), hstay h4, hstay h5⟩
    · simp only [encList_cons, encList_nil, List.length_append, List.length_nil, length_frame,
        length_encList_append]
      exact ⟨h1_step (by simpa only [encList_cons, encList_nil, List.length_append,
        List.length_nil, length_frame, length_encList_append] using hstk_bin),
        hgrow h2 (by omega), hstay h3, hstay h4, hstay h5⟩
  · intro l consumed st hpref ⟨h1, h2, h3, h4, h5⟩
    have hlen : consumed.length ≤ (encC l).length :=
      hpref.length_le.trans (SizedListEncoding.length_le (encA := encConceptToken) (encL := encC) l)
    have hsum := length_encExtractState_le_sum st
    dsimp only at hsum
    have hb1 : (encList encC st.1).length ≤
        ((encC l).length + 1) * (16 * ((encC l).length + 2) * baseStep l) := by
      have : consumed.length * baseStep l ≤ (encC l).length * baseStep l :=
        Nat.mul_le_mul_right _ hlen
      nlinarith
    have hbig : consumed.length * (16 * (consumed.length + 1) * baseStep l) ≤
        ((encC l).length + 1) * (16 * ((encC l).length + 2) * baseStep l) := by
      have := Nat.mul_le_mul hlen (Nat.mul_le_mul_right (baseStep l)
        (Nat.mul_le_mul_left 16 (Nat.add_le_add_right hlen 1)))
      nlinarith
    exact hsum.trans (Nat.mul_le_mul_left 16 (by
      dsimp only [encC, encAnd, encEx, encCD] at *
      nlinarith))

/-! ### Ontology-Level RPN Extraction (`closureM`, Triples, Signatures, $n_{\mathcal{O}}$) -/

/-- List of top-level concept RPNs occurring in the ABox and TBox of `O`. -/
def ontTopConceptsRPN {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    List (List ConceptToken) :=
  (O.abox.flatMap fun
    | .concept C _ => [C.toRPN v]
    | .role _ _ _ => []) ++
  (O.tbox.flatMap fun g => [g.lhs.toRPN v, g.rhs.toRPN v])

/-- Deduplicated list of RPNs of all concepts in `O.subconcepts`. -/
def ontSubconceptsRPN {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    List (List ConceptToken) :=
  dedupByEq ((ontTopConceptsRPN v O).flatMap fun c => (rpnExtract c).2.1)

/-- Deduplicated list of RPNs of all concepts in `O.closureM` ($\mathcal{M}$). -/
def ontClosureRPN {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    List (List ConceptToken) :=
  let subs := ontSubconceptsRPN v O
  dedupByEq (subs ++ subs.map fun c => c ++ [.neg])

/-- List of all conjunction triples `(andRPN, lhsRPN, rhsRPN)` in `O.subconcepts`. -/
def ontAndTriples {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    List (List ConceptToken × List ConceptToken × List ConceptToken) :=
  dedupByEq ((ontTopConceptsRPN v O).flatMap fun c => (rpnExtract c).2.2.1)

/-- List of all existential role triples `(exRPN, r, bodyRPN)` in `O.subconcepts`. -/
def ontExTriples {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    List (List ConceptToken × ℕ × List ConceptToken) :=
  dedupByEq ((ontTopConceptsRPN v O).flatMap fun c => (rpnExtract c).2.2.2.1)

/-- List of all existential CD entries `(cdRPN, pIdx, ps)` in `O.subconcepts`. -/
def ontCDEntries {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    List (List ConceptToken × ℕ × List FeaturePath) :=
  dedupByEq ((ontTopConceptsRPN v O).flatMap fun c => (rpnExtract c).2.2.2.2)

/-- Roles occurring in an RPN token list. -/
def rpnRoles (l : List ConceptToken) : List ℕ :=
  l.flatMap fun t =>
    let tg := t.tag
    if tg == 5 || tg == 6 then [t.argNat]
    else if tg == 7 || tg == 8 then t.argPaths.flatMap FeaturePath.roles
    else []

/-- Features occurring in an RPN token list. -/
def rpnFeats (l : List ConceptToken) : List ℕ :=
  l.flatMap fun t =>
    let tg := t.tag
    if tg == 7 || tg == 8 then t.argPaths.map FeaturePath.featName
    else []

/-- Deduplicated list of role names $\mathsf{N_R}(\mathcal{O})$. -/
def ontRoles {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) : List ℕ :=
  dedupByEq <|
    (O.abox.flatMap fun
      | .concept C _ => rpnRoles (C.toRPN v)
      | .role r _ _ => [r]) ++
    (O.tbox.flatMap fun g => rpnRoles (g.lhs.toRPN v) ++ rpnRoles (g.rhs.toRPN v))

/-- Deduplicated list of feature names $\mathsf{N_F}(\mathcal{O})$. -/
def ontFeats {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) : List ℕ :=
  dedupByEq <|
    (O.abox.flatMap fun
      | .concept C _ => rpnFeats (C.toRPN v)
      | .role _ _ _ => []) ++
    (O.tbox.flatMap fun g => rpnFeats (g.lhs.toRPN v) ++ rpnFeats (g.rhs.toRPN v))

/-- Deduplicated list of ABox individual names $\mathsf{N_I}(\mathcal{A})$. -/
def ontInds {L : Language.{0, 0}} (O : Ontology L) : List ℕ :=
  dedupByEq <| O.abox.flatMap fun
    | .concept _ a => [a]
    | .role _ a b => [a, b]

/-- Extracted successor bound matching `O.nO v`. -/
def ontNO {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) : ℕ :=
  let nEx := (ontExTriples v O).length
  let cds := ontCDEntries v O
  let nCD := cds.length
  let nAr := cds.foldl (fun acc e => max acc e.2.2.length) 0
  nEx + nCD * nAr

/-! ### Exact Correspondence Lemmas for Extracted Lists -/

private theorem rpnRoles_append (l₁ l₂ : List ConceptToken) :
    rpnRoles (l₁ ++ l₂) = rpnRoles l₁ ++ rpnRoles l₂ :=
  List.flatMap_append

private theorem rpnFeats_append (l₁ l₂ : List ConceptToken) :
    rpnFeats (l₁ ++ l₂) = rpnFeats l₁ ++ rpnFeats l₂ :=
  List.flatMap_append

private theorem mem_rpnRoles_toRPN {L : Language.{0, 0}} (v : Vocabulary L) (C : Concept L)
    (r : ℕ) :
    r ∈ rpnRoles (C.toRPN v) ↔ r ∈ C.roles := by
  induction C with
  | top | atom _ => simp [rpnRoles]
  | neg C ih =>
    rw [Concept.toRPN_neg, rpnRoles_append, List.mem_append, ih, Concept.roles_neg]
    simp [rpnRoles]
  | and C₁ C₂ ih₁ ih₂ =>
    rw [Concept.toRPN_and, rpnRoles_append, rpnRoles_append, List.mem_append, List.mem_append,
      ih₁, ih₂, Concept.roles_and, List.mem_append]
    simp [rpnRoles]
  | or C₁ C₂ ih₁ ih₂ =>
    rw [Concept.toRPN_or, rpnRoles_append, rpnRoles_append, List.mem_append, List.mem_append,
      ih₁, ih₂, Concept.roles_or, List.mem_append]
    simp [rpnRoles]
  | existsRole s C ih =>
    rw [Concept.toRPN_existsRole, rpnRoles_append, List.mem_append, ih, Concept.roles_existsRole,
      List.mem_cons]
    simp only [rpnRoles, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ConceptToken.tag_existsRole, ConceptToken.argNat_existsRole]
    simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, List.mem_singleton]
    tauto
  | forallRole s C ih =>
    rw [Concept.toRPN_forallRole, rpnRoles_append, List.mem_append, ih, Concept.roles_forallRole,
      List.mem_cons]
    simp only [rpnRoles, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ConceptToken.tag_forallRole, ConceptToken.argNat_forallRole]
    simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte, List.mem_singleton]
    tauto
  | existsCD k P ps =>
    simp [rpnRoles]
  | forallCD k P ps =>
    simp [rpnRoles]

private theorem mem_rpnFeats_toRPN {L : Language.{0, 0}} (v : Vocabulary L) (C : Concept L)
    (f : ℕ) :
    f ∈ rpnFeats (C.toRPN v) ↔ f ∈ C.feats := by
  induction C with
  | top | atom _ => simp [rpnFeats]
  | neg C ih =>
    rw [Concept.toRPN_neg, rpnFeats_append, List.mem_append, ih, Concept.feats_neg]
    simp [rpnFeats]
  | and C₁ C₂ ih₁ ih₂ =>
    rw [Concept.toRPN_and, rpnFeats_append, rpnFeats_append, List.mem_append, List.mem_append,
      ih₁, ih₂, Concept.feats_and, List.mem_append]
    simp [rpnFeats]
  | or C₁ C₂ ih₁ ih₂ =>
    rw [Concept.toRPN_or, rpnFeats_append, rpnFeats_append, List.mem_append, List.mem_append,
      ih₁, ih₂, Concept.feats_or, List.mem_append]
    simp [rpnFeats]
  | existsRole s C ih =>
    rw [Concept.toRPN_existsRole, rpnFeats_append, List.mem_append, ih, Concept.feats_existsRole]
    simp [rpnFeats]
  | forallRole s C ih =>
    rw [Concept.toRPN_forallRole, rpnFeats_append, List.mem_append, ih, Concept.feats_forallRole]
    simp [rpnFeats]
  | existsCD k P ps => simp [rpnFeats]
  | forallCD k P ps => simp [rpnFeats]

private theorem mem_ontTopConceptsRPN_iff {L : Language.{0, 0}} (v : Vocabulary L)
    {O : Ontology L} {c : List ConceptToken} :
    c ∈ ontTopConceptsRPN v O ↔
      ∃ E : Concept L, E.toRPN v = c ∧
        ((∃ a, .concept E a ∈ O.abox) ∨ (∃ g ∈ O.tbox, E = g.lhs ∨ E = g.rhs)) := by
  unfold ontTopConceptsRPN
  simp only [List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨α, hα, hmem⟩ | ⟨g, hg, hmem⟩)
    · cases α with
      | concept E a =>
        simp only [List.mem_singleton] at hmem
        exact ⟨E, hmem.symm, Or.inl ⟨a, hα⟩⟩
      | role _ _ _ => simp at hmem
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨g.lhs, rfl, Or.inr ⟨g, hg, Or.inl rfl⟩⟩
      · exact ⟨g.rhs, rfl, Or.inr ⟨g, hg, Or.inr rfl⟩⟩
  · rintro ⟨E, rfl, ⟨a, hα⟩ | ⟨g, hg, rfl | rfl⟩⟩
    · exact Or.inl ⟨.concept E a, hα, by simp⟩
    · exact Or.inr ⟨g, hg, by simp⟩
    · exact Or.inr ⟨g, hg, by simp⟩

private theorem mem_subconcepts_of_top {L : Language.{0, 0}} {O : Ontology L} {E : Concept L}
    (h : (∃ a, .concept E a ∈ O.abox) ∨ (∃ g ∈ O.tbox, E = g.lhs ∨ E = g.rhs)) :
    E ∈ O.subconcepts := by
  rcases h with ⟨a, hα⟩ | ⟨g, hg, rfl | rfl⟩
  · exact O.mem_subconcepts_of_abox hα
  · exact O.lhs_mem_subconcepts_of_tbox hg
  · exact O.rhs_mem_subconcepts_of_tbox hg

theorem mem_ontSubconceptsRPN_iff {L : Language.{0, 0}} (v : Vocabulary L) {O : Ontology L}
    {r : List ConceptToken} :
    r ∈ ontSubconceptsRPN v O ↔ ∃ C ∈ O.subconcepts, C.toRPN v = r := by
  unfold ontSubconceptsRPN
  rw [mem_dedupByEq_iff, List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, hmem⟩
    obtain ⟨E, rfl, htop⟩ := (mem_ontTopConceptsRPN_iff v).mp hc
    rcases ((rpnExtractStep_foldl_toRPN v E ([], [], [], [], [])).2.1 r).mp hmem with
      hnil | ⟨D, hD, rfl⟩
    · simp at hnil
    · exact ⟨D, O.subconcepts_closed (mem_subconcepts_of_top htop) hD, rfl⟩
  · rintro ⟨C, hC, rfl⟩
    rw [Ontology.mem_subconcepts_iff] at hC
    rcases hC with ⟨E, a, hα, hmem⟩ | ⟨g, hg, h1 | h2⟩
    · exact ⟨E.toRPN v, (mem_ontTopConceptsRPN_iff v).mpr ⟨E, rfl, Or.inl ⟨a, hα⟩⟩,
        ((rpnExtractStep_foldl_toRPN v E ([], [], [], [], [])).2.1 _).mpr (Or.inr ⟨C, hmem, rfl⟩)⟩
    · exact ⟨g.lhs.toRPN v,
        (mem_ontTopConceptsRPN_iff v).mpr ⟨g.lhs, rfl, Or.inr ⟨g, hg, Or.inl rfl⟩⟩,
        ((rpnExtractStep_foldl_toRPN v g.lhs ([], [], [], [], [])).2.1 _).mpr (Or.inr ⟨C, h1, rfl⟩)⟩
    · exact ⟨g.rhs.toRPN v,
        (mem_ontTopConceptsRPN_iff v).mpr ⟨g.rhs, rfl, Or.inr ⟨g, hg, Or.inr rfl⟩⟩,
        ((rpnExtractStep_foldl_toRPN v g.rhs ([], [], [], [], [])).2.1 _).mpr (Or.inr ⟨C, h2, rfl⟩)⟩

theorem mem_ontClosureRPN_iff {L : Language.{0, 0}} (v : Vocabulary L) {O : Ontology L}
    {r : List ConceptToken} :
    r ∈ ontClosureRPN v O ↔ ∃ C ∈ O.closureM, C.toRPN v = r := by
  unfold ontClosureRPN
  rw [mem_dedupByEq_iff, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨s, hs, rfl⟩)
    · obtain ⟨C, hC, rfl⟩ := (mem_ontSubconceptsRPN_iff v).mp h
      exact ⟨C, Ontology.mem_closureM_iff.mpr (Or.inl hC), rfl⟩
    · obtain ⟨D, hD, rfl⟩ := (mem_ontSubconceptsRPN_iff v).mp hs
      exact ⟨.neg D, Ontology.mem_closureM_iff.mpr (Or.inr ⟨D, hD, rfl⟩), Concept.toRPN_neg v D⟩
  · rintro ⟨C, hC, rfl⟩
    rw [Ontology.mem_closureM_iff] at hC
    rcases hC with hsub | ⟨D, hD, rfl⟩
    · exact Or.inl ((mem_ontSubconceptsRPN_iff v).mpr ⟨C, hsub, rfl⟩)
    · exact Or.inr ⟨D.toRPN v, (mem_ontSubconceptsRPN_iff v).mpr ⟨D, hD, rfl⟩,
        (Concept.toRPN_neg v D).symm⟩

theorem mem_ontAndTriples_iff {L : Language.{0, 0}} (v : Vocabulary L) {O : Ontology L}
    {t : List ConceptToken × List ConceptToken × List ConceptToken} :
    t ∈ ontAndTriples v O ↔
      ∃ C₁ C₂ : Concept L, Concept.and C₁ C₂ ∈ O.closureM ∧
        t = ((Concept.and C₁ C₂).toRPN v, C₁.toRPN v, C₂.toRPN v) := by
  unfold ontAndTriples
  rw [mem_dedupByEq_iff, List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, hmem⟩
    obtain ⟨E, rfl, htop⟩ := (mem_ontTopConceptsRPN_iff v).mp hc
    rcases ((rpnExtractStep_foldl_toRPN v E ([], [], [], [], [])).2.2.1 t).mp hmem with
      hnil | ⟨C₁, C₂, hC, rfl⟩
    · simp at hnil
    · exact ⟨C₁, C₂, Ontology.mem_closureM_iff.mpr
        (Or.inl (O.subconcepts_closed (mem_subconcepts_of_top htop) hC)), rfl⟩
  · rintro ⟨C₁, C₂, hcl, rfl⟩
    rw [Ontology.mem_closureM_iff] at hcl
    rcases hcl with hsub | ⟨_, _, hEq⟩
    · rw [Ontology.mem_subconcepts_iff] at hsub
      rcases hsub with ⟨E, a, hα, hmem⟩ | ⟨g, hg, h1 | h2⟩
      · exact ⟨E.toRPN v, (mem_ontTopConceptsRPN_iff v).mpr ⟨E, rfl, Or.inl ⟨a, hα⟩⟩,
          ((rpnExtractStep_foldl_toRPN v E ([], [], [], [], [])).2.2.1 _).mpr
            (Or.inr ⟨C₁, C₂, hmem, rfl⟩)⟩
      · exact ⟨g.lhs.toRPN v,
          (mem_ontTopConceptsRPN_iff v).mpr ⟨g.lhs, rfl, Or.inr ⟨g, hg, Or.inl rfl⟩⟩,
          ((rpnExtractStep_foldl_toRPN v g.lhs ([], [], [], [], [])).2.2.1 _).mpr
            (Or.inr ⟨C₁, C₂, h1, rfl⟩)⟩
      · exact ⟨g.rhs.toRPN v,
          (mem_ontTopConceptsRPN_iff v).mpr ⟨g.rhs, rfl, Or.inr ⟨g, hg, Or.inr rfl⟩⟩,
          ((rpnExtractStep_foldl_toRPN v g.rhs ([], [], [], [], [])).2.2.1 _).mpr
            (Or.inr ⟨C₁, C₂, h2, rfl⟩)⟩
    · cases hEq

theorem mem_ontExTriples_iff {L : Language.{0, 0}} (v : Vocabulary L) {O : Ontology L}
    {t : List ConceptToken × ℕ × List ConceptToken} :
    t ∈ ontExTriples v O ↔
      ∃ (r : ℕ) (C : Concept L), Concept.existsRole r C ∈ O.closureM ∧
        t = ((Concept.existsRole r C).toRPN v, r, C.toRPN v) := by
  unfold ontExTriples
  rw [mem_dedupByEq_iff, List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, hmem⟩
    obtain ⟨E, rfl, htop⟩ := (mem_ontTopConceptsRPN_iff v).mp hc
    rcases ((rpnExtractStep_foldl_toRPN v E ([], [], [], [], [])).2.2.2.1 t).mp hmem with
      hnil | ⟨r, C, hC, rfl⟩
    · simp at hnil
    · exact ⟨r, C, Ontology.mem_closureM_iff.mpr
        (Or.inl (O.subconcepts_closed (mem_subconcepts_of_top htop) hC)), rfl⟩
  · rintro ⟨r, C, hcl, rfl⟩
    rw [Ontology.mem_closureM_iff] at hcl
    rcases hcl with hsub | ⟨_, _, hEq⟩
    · rw [Ontology.mem_subconcepts_iff] at hsub
      rcases hsub with ⟨E, a, hα, hmem⟩ | ⟨g, hg, h1 | h2⟩
      · exact ⟨E.toRPN v, (mem_ontTopConceptsRPN_iff v).mpr ⟨E, rfl, Or.inl ⟨a, hα⟩⟩,
          ((rpnExtractStep_foldl_toRPN v E ([], [], [], [], [])).2.2.2.1 _).mpr
            (Or.inr ⟨r, C, hmem, rfl⟩)⟩
      · exact ⟨g.lhs.toRPN v,
          (mem_ontTopConceptsRPN_iff v).mpr ⟨g.lhs, rfl, Or.inr ⟨g, hg, Or.inl rfl⟩⟩,
          ((rpnExtractStep_foldl_toRPN v g.lhs ([], [], [], [], [])).2.2.2.1 _).mpr
            (Or.inr ⟨r, C, h1, rfl⟩)⟩
      · exact ⟨g.rhs.toRPN v,
          (mem_ontTopConceptsRPN_iff v).mpr ⟨g.rhs, rfl, Or.inr ⟨g, hg, Or.inr rfl⟩⟩,
          ((rpnExtractStep_foldl_toRPN v g.rhs ([], [], [], [], [])).2.2.2.1 _).mpr
            (Or.inr ⟨r, C, h2, rfl⟩)⟩
    · cases hEq

theorem mem_ontCDEntries_iff {L : Language.{0, 0}} (v : Vocabulary L) {O : Ontology L}
    {t : List ConceptToken × ℕ × List FeaturePath} :
    t ∈ ontCDEntries v O ↔
      ∃ (k : ℕ) (P : L.Relations k) (ps : Fin k → FeaturePath),
        Concept.existsCD k P ps ∈ O.closureM ∧
        t = ((Concept.existsCD k P ps).toRPN v, v.index ⟨k, P⟩, List.ofFn ps) := by
  unfold ontCDEntries
  rw [mem_dedupByEq_iff, List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, hmem⟩
    obtain ⟨E, rfl, htop⟩ := (mem_ontTopConceptsRPN_iff v).mp hc
    rcases ((rpnExtractStep_foldl_toRPN v E ([], [], [], [], [])).2.2.2.2 t).mp hmem with
      hnil | ⟨k, P, ps, hC, rfl⟩
    · simp at hnil
    · exact ⟨k, P, ps, Ontology.mem_closureM_iff.mpr
        (Or.inl (O.subconcepts_closed (mem_subconcepts_of_top htop) hC)), rfl⟩
  · rintro ⟨k, P, ps, hcl, rfl⟩
    rw [Ontology.mem_closureM_iff] at hcl
    rcases hcl with hsub | ⟨_, _, hEq⟩
    · rw [Ontology.mem_subconcepts_iff] at hsub
      rcases hsub with ⟨E, a, hα, hmem⟩ | ⟨g, hg, h1 | h2⟩
      · exact ⟨E.toRPN v, (mem_ontTopConceptsRPN_iff v).mpr ⟨E, rfl, Or.inl ⟨a, hα⟩⟩,
          ((rpnExtractStep_foldl_toRPN v E ([], [], [], [], [])).2.2.2.2 _).mpr
            (Or.inr ⟨k, P, ps, hmem, rfl⟩)⟩
      · exact ⟨g.lhs.toRPN v,
          (mem_ontTopConceptsRPN_iff v).mpr ⟨g.lhs, rfl, Or.inr ⟨g, hg, Or.inl rfl⟩⟩,
          ((rpnExtractStep_foldl_toRPN v g.lhs ([], [], [], [], [])).2.2.2.2 _).mpr
            (Or.inr ⟨k, P, ps, h1, rfl⟩)⟩
      · exact ⟨g.rhs.toRPN v,
          (mem_ontTopConceptsRPN_iff v).mpr ⟨g.rhs, rfl, Or.inr ⟨g, hg, Or.inr rfl⟩⟩,
          ((rpnExtractStep_foldl_toRPN v g.rhs ([], [], [], [], [])).2.2.2.2 _).mpr
            (Or.inr ⟨k, P, ps, h2, rfl⟩)⟩
    · cases hEq

theorem mem_ontRoles_iff {L : Language.{0, 0}} (v : Vocabulary L) {O : Ontology L} {r : ℕ} :
    r ∈ ontRoles v O ↔ r ∈ O.roles := by
  unfold ontRoles
  rw [mem_dedupByEq_iff, Ontology.mem_roles_iff, Ontology.mem_rolesList_iff]
  simp only [List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨α, hα, hmem⟩ | ⟨g, hg, hmem⟩)
    · cases α with
      | concept C a => exact Or.inl ⟨C, a, hα, (mem_rpnRoles_toRPN v C r).mp hmem⟩
      | role s a b =>
        simp only [List.mem_singleton] at hmem; subst hmem
        exact Or.inr (Or.inl ⟨a, b, hα⟩)
    · rcases hmem with h1 | h2
      · exact Or.inr (Or.inr ⟨g, hg, Or.inl ((mem_rpnRoles_toRPN v g.lhs r).mp h1)⟩)
      · exact Or.inr (Or.inr ⟨g, hg, Or.inr ((mem_rpnRoles_toRPN v g.rhs r).mp h2)⟩)
  · rintro (⟨C, a, hα, hmem⟩ | ⟨a, b, hα⟩ | ⟨g, hg, h1 | h2⟩)
    · exact Or.inl ⟨.concept C a, hα, (mem_rpnRoles_toRPN v C r).mpr hmem⟩
    · exact Or.inl ⟨.role r a b, hα, by simp⟩
    · exact Or.inr ⟨g, hg, Or.inl ((mem_rpnRoles_toRPN v g.lhs r).mpr h1)⟩
    · exact Or.inr ⟨g, hg, Or.inr ((mem_rpnRoles_toRPN v g.rhs r).mpr h2)⟩

theorem mem_ontFeats_iff {L : Language.{0, 0}} (v : Vocabulary L) {O : Ontology L} {f : ℕ} :
    f ∈ ontFeats v O ↔ f ∈ O.feats := by
  unfold ontFeats
  rw [mem_dedupByEq_iff, Ontology.mem_feats_iff, Ontology.mem_featsList_iff]
  simp only [List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨α, hα, hmem⟩ | ⟨g, hg, hmem⟩)
    · cases α with
      | concept C a => exact Or.inl ⟨C, a, hα, (mem_rpnFeats_toRPN v C f).mp hmem⟩
      | role _ _ _ => simp at hmem
    · rcases hmem with h1 | h2
      · exact Or.inr ⟨g, hg, Or.inl ((mem_rpnFeats_toRPN v g.lhs f).mp h1)⟩
      · exact Or.inr ⟨g, hg, Or.inr ((mem_rpnFeats_toRPN v g.rhs f).mp h2)⟩
  · rintro (⟨C, a, hα, hmem⟩ | ⟨g, hg, h1 | h2⟩)
    · exact Or.inl ⟨.concept C a, hα, (mem_rpnFeats_toRPN v C f).mpr hmem⟩
    · exact Or.inr ⟨g, hg, Or.inl ((mem_rpnFeats_toRPN v g.lhs f).mpr h1)⟩
    · exact Or.inr ⟨g, hg, Or.inr ((mem_rpnFeats_toRPN v g.rhs f).mpr h2)⟩

theorem mem_ontInds_iff {L : Language.{0, 0}} {O : Ontology L} {a : ℕ} :
    a ∈ ontInds O ↔ a ∈ O.aboxInds := by
  unfold ontInds
  rw [mem_dedupByEq_iff, Ontology.mem_aboxInds_iff, Ontology.mem_aboxIndsList_iff]
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨α, hα, hmem⟩
    cases α with
    | concept C b =>
      simp only [List.mem_singleton] at hmem; subst hmem
      exact Or.inl ⟨C, hα⟩
    | role r b c =>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inr ⟨r, c, Or.inl hα⟩
      · exact Or.inr ⟨r, b, Or.inr hα⟩
  · rintro (⟨C, hα⟩ | ⟨r, b, hα | hα⟩)
    · exact ⟨.concept C a, hα, by simp⟩
    · exact ⟨.role r a b, hα, by simp⟩
    · exact ⟨.role r b a, hα, by simp⟩

theorem nodup_ontClosureRPN {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    (ontClosureRPN v O).Nodup := nodup_dedupByEq _

theorem nodup_ontRoles {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    (ontRoles v O).Nodup := nodup_dedupByEq _

theorem nodup_ontFeats {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    (ontFeats v O).Nodup := nodup_dedupByEq _

theorem nodup_ontInds {L : Language.{0, 0}} (O : Ontology L) :
    (ontInds O).Nodup := nodup_dedupByEq _

private theorem list_nodup_length_eq_of_map_bij {α β : Type*}
    {l₁ : List α} {l₂ : List β} (h1 : l₁.Nodup) (h2 : l₂.Nodup) (f : α → β)
    (hinj : ∀ x ∈ l₁, ∀ y ∈ l₁, f x = f y → x = y)
    (hmem : ∀ b, b ∈ l₂ ↔ ∃ a ∈ l₁, f a = b) :
    l₁.length = l₂.length := by
  have hmap_nd : (l₁.map f).Nodup := List.Nodup.map_on hinj h1
  have hperm : (l₁.map f).Perm l₂ := by
    rw [List.perm_ext_iff_of_nodup hmap_nd h2]
    intro b
    rw [List.mem_map, hmem]
  simpa only [List.length_map] using hperm.length_eq

theorem ontNO_eq {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    ontNO v O = O.nO v := by
  classical
  unfold ontNO
  rw [Ontology.nO_eq, Ontology.nEx_eq, Ontology.nCD_eq]
  have hEx : (ontExTriples v O).length = (O.exList v).length := by
    symm
    have hnd1 : (O.exList v).Nodup := O.exList_nodup v
    have hnd2 : (ontExTriples v O).Nodup := nodup_dedupByEq _
    refine list_nodup_length_eq_of_map_bij hnd1 hnd2
      (fun C => match C with | .existsRole r D => (C.toRPN v, r, D.toRPN v) | _ => ([], 0, []))
      ?_ ?_
    · intro x hx y hy hEq
      obtain ⟨r₁, D₁, rfl, _⟩ := O.mem_exList_exists v hx
      obtain ⟨r₂, D₂, rfl, _⟩ := O.mem_exList_exists v hy
      simp only [Prod.mk.injEq] at hEq
      exact Concept.toRPN_injective v hEq.1
    · intro t
      rw [mem_ontExTriples_iff]
      constructor
      · rintro ⟨r, C, hcl, rfl⟩
        exact ⟨.existsRole r C, (O.mem_exList_iff v).mpr hcl, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨r, C, rfl, hcl⟩ := O.mem_exList_exists v hx
        exact ⟨r, C, hcl, rfl⟩
  have hCD : (ontCDEntries v O).length = (O.cdList v).length := by
    symm
    have hnd1 : (O.cdList v).Nodup := O.cdList_nodup v
    have hnd2 : (ontCDEntries v O).Nodup := nodup_dedupByEq _
    refine list_nodup_length_eq_of_map_bij hnd1 hnd2
      (fun C => match C with
        | .existsCD k P ps => (C.toRPN v, v.index ⟨k, P⟩, List.ofFn ps)
        | _ => ([], 0, []))
      ?_ ?_
    · intro x hx y hy hEq
      obtain ⟨k₁, P₁, ps₁, rfl, _⟩ := O.mem_cdList_exists v hx
      obtain ⟨k₂, P₂, ps₂, rfl, _⟩ := O.mem_cdList_exists v hy
      simp only [Prod.mk.injEq] at hEq
      exact Concept.toRPN_injective v hEq.1
    · intro t
      rw [mem_ontCDEntries_iff]
      constructor
      · rintro ⟨k, P, ps, hcl, rfl⟩
        exact ⟨.existsCD k P ps, (O.mem_cdList_iff v).mpr hcl, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨k, P, ps, rfl, hcl⟩ := O.mem_cdList_exists v hx
        exact ⟨k, P, ps, hcl, rfl⟩
  have hAr : (ontCDEntries v O).foldl (fun acc e => max acc e.2.2.length) 0 = O.nAr v := by
    have hfold : ∀ {α : Type} (f : α → ℕ) (l : List α) (a : ℕ),
        (∀ x ∈ l, f x ≤ l.foldl (fun acc y => max acc (f y)) a) ∧
        a ≤ l.foldl (fun acc y => max acc (f y)) a ∧
        (l.foldl (fun acc y => max acc (f y)) a = a ∨
          ∃ x ∈ l, l.foldl (fun acc y => max acc (f y)) a = f x) := by
      intro α f l
      induction l with
      | nil => intro a; exact ⟨fun _ h => False.elim (List.not_mem_nil h), le_rfl, Or.inl rfl⟩
      | cons y ys ih =>
        intro a
        obtain ⟨h1, h2, h3⟩ := ih (max a (f y))
        refine ⟨fun x hx => ?_, (le_max_left a (f y)).trans h2, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact (le_max_right a (f x)).trans h2
          · exact h1 x hx'
        · rcases h3 with heq | ⟨x, hx, heq⟩
          · rcases max_choice a (f y) with hm | hm
            · exact Or.inl (heq.trans hm)
            · exact Or.inr ⟨y, List.mem_cons_self, heq.trans hm⟩
          · exact Or.inr ⟨x, List.mem_cons_of_mem y hx, heq⟩
    have hL := hfold (fun e : List ConceptToken × ℕ × List FeaturePath => e.2.2.length)
      (ontCDEntries v O) 0
    have hR := hfold (fun C : Concept L => match C with | .existsCD k _ _ => k | _ => 0)
      (O.cdList v) 0
    apply le_antisymm
    · rcases hL.2.2 with h0 | ⟨e, he, hEq⟩
      · rw [h0]; exact Nat.zero_le _
      · rw [hEq]
        obtain ⟨k, P, ps, hcl, rfl⟩ := (mem_ontCDEntries_iff v).mp he
        simpa only [List.length_ofFn] using O.arity_le_nAr v hcl
    · have hAr_fold : O.nAr v = (O.cdList v).foldl
          (fun acc y => max acc (match y with | .existsCD k _ _ => k | _ => 0)) 0 := by
        rw [O.nAr_eq v]
        congr 1
      rw [hAr_fold]
      rcases hR.2.2 with h0 | ⟨C, hC, hEq⟩
      · rw [h0]; exact Nat.zero_le _
      · rw [hEq]
        obtain ⟨k, P, ps, rfl, hcl⟩ := O.mem_cdList_exists v hC
        have hmem : ((Concept.existsCD k P ps).toRPN v, v.index ⟨k, P⟩, List.ofFn ps) ∈
            ontCDEntries v O :=
          (mem_ontCDEntries_iff v).mpr ⟨k, P, ps, hcl, rfl⟩
        simpa only [List.length_ofFn] using hL.1 _ hmem
  dsimp only
  rw [hEx, hCD, hAr]

/-! ### Polynomial-Time Certificates for All Extracted Ontology Components -/

theorem computableInPolyTime_ontTopConceptsRPN {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (ontTopConceptsRPN v) (encOntology v)
      (encList (encList encConceptToken)) := by
  let encC := encList encConceptToken
  have hA : ComputableInPolyTime
      (fun α : ABoxAssertion L => match α with
        | .concept C _ => [C.toRPN v]
        | .role _ _ _ => [])
      (encABoxAssertion v) (encList encC) := by
    have hL : ComputableInPolyTime (fun p : Concept L × ℕ => [p.1.toRPN v])
        (encPair (encConcept v) encNat) (encList encC) :=
      (ComputableInPolyTime.cons encC).comp
        (((computableInPolyTime_conceptToRPN v).comp (fst _ _)).prod (const []))
    refine ((sumElim hL (const [])).comp (computableInPolyTime_aboxAssertionToSum v)).of_enc_eq
      fun α => by cases α <;> simp
  have hT : ComputableInPolyTime
      (fun g : GCI L => [g.lhs.toRPN v, g.rhs.toRPN v])
      (encGCI v) (encList encC) := by
    have h1 := (computableInPolyTime_conceptToRPN v).comp
      ((fst _ _).comp (computableInPolyTime_gciToPair v))
    have h2 := (computableInPolyTime_conceptToRPN v).comp
      ((snd _ _).comp (computableInPolyTime_gciToPair v))
    exact (ComputableInPolyTime.cons encC).comp
      (h1.prod ((ComputableInPolyTime.cons encC).comp (h2.prod (const []))))
  have h1 := (flatten encC).comp
    ((map hA).comp ((fst _ _).comp (computableInPolyTime_ontologyToPair v)))
  have h2 := (flatten encC).comp
    ((map hT).comp ((snd _ _).comp (computableInPolyTime_ontologyToPair v)))
  exact (listAppend encC).comp (h1.prod h2)

theorem computableInPolyTime_ontSubconceptsRPN {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (ontSubconceptsRPN v) (encOntology v)
      (encList (encList encConceptToken)) := by
  let encC := encList encConceptToken
  have hex : ComputableInPolyTime (fun c : List ConceptToken => (rpnExtract c).2.1)
      encC (encList encC) :=
    ((fst _ _).comp ((snd _ _).comp ((of_eq (fun _ => rfl)).comp computableInPolyTime_rpnExtract)))
  exact (computableInPolyTime_dedupByEq encC).comp
    ((flatten encC).comp ((map hex).comp (computableInPolyTime_ontTopConceptsRPN v)))

theorem computableInPolyTime_ontClosureRPN {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (ontClosureRPN v) (encOntology v)
      (encList (encList encConceptToken)) := by
  let encC := encList encConceptToken
  have hsubs := computableInPolyTime_ontSubconceptsRPN v
  have hneg : ComputableInPolyTime (fun c : List ConceptToken => c ++ [.neg]) encC encC :=
    ((listAppend encConceptToken).comp (id'.prod (const [ConceptToken.neg]))).of_enc_eq
      fun _ => rfl
  exact (computableInPolyTime_dedupByEq encC).comp
    ((listAppend encC).comp (hsubs.prod ((map hneg).comp hsubs)))

theorem computableInPolyTime_ontAndTriples {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (ontAndTriples v) (encOntology v)
      (encList (encPair (encList encConceptToken)
        (encPair (encList encConceptToken) (encList encConceptToken)))) := by
  let encC := encList encConceptToken
  let encAnd := encPair encC (encPair encC encC)
  have hex : ComputableInPolyTime (fun c : List ConceptToken => (rpnExtract c).2.2.1)
      encC (encList encAnd) :=
    ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp
      ((of_eq (fun _ => rfl)).comp computableInPolyTime_rpnExtract))))
  exact (computableInPolyTime_dedupByEq encAnd).comp
    ((flatten encAnd).comp ((map hex).comp (computableInPolyTime_ontTopConceptsRPN v)))

theorem computableInPolyTime_ontExTriples {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (ontExTriples v) (encOntology v)
      (encList (encPair (encList encConceptToken) (encPair encNat (encList encConceptToken)))) := by
  let encC := encList encConceptToken
  let encEx := encPair encC (encPair encNat encC)
  have hex : ComputableInPolyTime (fun c : List ConceptToken => (rpnExtract c).2.2.2.1)
      encC (encList encEx) :=
    ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
      ((of_eq (fun _ => rfl)).comp computableInPolyTime_rpnExtract)))))
  exact (computableInPolyTime_dedupByEq encEx).comp
    ((flatten encEx).comp ((map hex).comp (computableInPolyTime_ontTopConceptsRPN v)))

theorem computableInPolyTime_ontCDEntries {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (ontCDEntries v) (encOntology v)
      (encList (encPair (encList encConceptToken) (encPair encNat (encList encFeaturePath)))) := by
  let encC := encList encConceptToken
  let encCD := encPair encC (encPair encNat (encList encFeaturePath))
  have hex : ComputableInPolyTime (fun c : List ConceptToken => (rpnExtract c).2.2.2.2)
      encC (encList encCD) :=
    ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
      ((of_eq (fun _ => rfl)).comp computableInPolyTime_rpnExtract)))))
  exact (computableInPolyTime_dedupByEq encCD).comp
    ((flatten encCD).comp ((map hex).comp (computableInPolyTime_ontTopConceptsRPN v)))

theorem computableInPolyTime_rpnRoles :
    ComputableInPolyTime rpnRoles (encList encConceptToken) (encList encNat) := by
  have htok : ComputableInPolyTime
      (fun t : ConceptToken =>
        let tg := t.tag
        if tg == 5 || tg == 6 then [t.argNat]
        else if tg == 7 || tg == 8 then t.argPaths.flatMap FeaturePath.roles
        else [])
      encConceptToken (encList encNat) := by
    have htg := computableInPolyTime_tokenTag
    have hargN := computableInPolyTime_tokenArgNat
    have hargP := computableInPolyTime_tokenArgPaths
    have hc1 := bool_or' (ComputableInPolyTime.beq htg (const (5 : Fin 9)))
      (ComputableInPolyTime.beq htg (const (6 : Fin 9)))
    have hc2 := bool_or' (ComputableInPolyTime.beq htg (const (7 : Fin 9)))
      (ComputableInPolyTime.beq htg (const (8 : Fin 9)))
    have hb1 := (ComputableInPolyTime.cons encNat).comp (hargN.prod (const []))
    have hb2 := (flatten encNat).comp ((map computableInPolyTime_featurePath_roles).comp hargP)
    exact ite' hc1 hb1 (ite' hc2 hb2 (const []))
  exact (flatten encNat).comp (map htok)

theorem computableInPolyTime_rpnFeats :
    ComputableInPolyTime rpnFeats (encList encConceptToken) (encList encNat) := by
  have htok : ComputableInPolyTime
      (fun t : ConceptToken =>
        let tg := t.tag
        if tg == 7 || tg == 8 then t.argPaths.map FeaturePath.featName
        else [])
      encConceptToken (encList encNat) := by
    have htg := computableInPolyTime_tokenTag
    have hargP := computableInPolyTime_tokenArgPaths
    have hc := bool_or' (ComputableInPolyTime.beq htg (const (7 : Fin 9)))
      (ComputableInPolyTime.beq htg (const (8 : Fin 9)))
    have hb := (map computableInPolyTime_featurePath_featName).comp hargP
    exact ite' hc hb (const [])
  exact (flatten encNat).comp (map htok)

theorem computableInPolyTime_ontRoles {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (ontRoles v) (encOntology v) (encList encNat) := by
  have hA : ComputableInPolyTime
      (fun α : ABoxAssertion L => match α with
        | .concept C _ => rpnRoles (C.toRPN v)
        | .role r _ _ => [r])
      (encABoxAssertion v) (encList encNat) := by
    have hL := computableInPolyTime_rpnRoles.comp
      ((computableInPolyTime_conceptToRPN v).comp (fst (encConcept v) encNat))
    have hR := (ComputableInPolyTime.cons encNat).comp
      ((fst encNat (encPair encNat encNat)).prod (const []))
    refine ((sumElim hL hR).comp (computableInPolyTime_aboxAssertionToSum v)).of_enc_eq
      fun α => by cases α <;> simp
  have hT : ComputableInPolyTime
      (fun g : GCI L => rpnRoles (g.lhs.toRPN v) ++ rpnRoles (g.rhs.toRPN v))
      (encGCI v) (encList encNat) := by
    have h1 := computableInPolyTime_rpnRoles.comp
      ((computableInPolyTime_conceptToRPN v).comp
        ((fst _ _).comp (computableInPolyTime_gciToPair v)))
    have h2 := computableInPolyTime_rpnRoles.comp
      ((computableInPolyTime_conceptToRPN v).comp
        ((snd _ _).comp (computableInPolyTime_gciToPair v)))
    exact (listAppend encNat).comp (h1.prod h2)
  have h1 := (flatten encNat).comp
    ((map hA).comp ((fst _ _).comp (computableInPolyTime_ontologyToPair v)))
  have h2 := (flatten encNat).comp
    ((map hT).comp ((snd _ _).comp (computableInPolyTime_ontologyToPair v)))
  exact (computableInPolyTime_dedupByEq encNat).comp ((listAppend encNat).comp (h1.prod h2))

theorem computableInPolyTime_ontFeats {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (ontFeats v) (encOntology v) (encList encNat) := by
  have hA : ComputableInPolyTime
      (fun α : ABoxAssertion L => match α with
        | .concept C _ => rpnFeats (C.toRPN v)
        | .role _ _ _ => [])
      (encABoxAssertion v) (encList encNat) := by
    have hL := computableInPolyTime_rpnFeats.comp
      ((computableInPolyTime_conceptToRPN v).comp (fst (encConcept v) encNat))
    refine ((sumElim hL (const [])).comp (computableInPolyTime_aboxAssertionToSum v)).of_enc_eq
      fun α => by cases α <;> simp
  have hT : ComputableInPolyTime
      (fun g : GCI L => rpnFeats (g.lhs.toRPN v) ++ rpnFeats (g.rhs.toRPN v))
      (encGCI v) (encList encNat) := by
    have h1 := computableInPolyTime_rpnFeats.comp
      ((computableInPolyTime_conceptToRPN v).comp
        ((fst _ _).comp (computableInPolyTime_gciToPair v)))
    have h2 := computableInPolyTime_rpnFeats.comp
      ((computableInPolyTime_conceptToRPN v).comp
        ((snd _ _).comp (computableInPolyTime_gciToPair v)))
    exact (listAppend encNat).comp (h1.prod h2)
  have h1 := (flatten encNat).comp
    ((map hA).comp ((fst _ _).comp (computableInPolyTime_ontologyToPair v)))
  have h2 := (flatten encNat).comp
    ((map hT).comp ((snd _ _).comp (computableInPolyTime_ontologyToPair v)))
  exact (computableInPolyTime_dedupByEq encNat).comp ((listAppend encNat).comp (h1.prod h2))

theorem computableInPolyTime_ontInds {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (ontInds (L := L)) (encOntology v) (encList encNat) := by
  have hA : ComputableInPolyTime
      (fun α : ABoxAssertion L => match α with
        | .concept _ a => [a]
        | .role _ a b => [a, b])
      (encABoxAssertion v) (encList encNat) := by
    have hL := (ComputableInPolyTime.cons encNat).comp ((snd (encConcept v) encNat).prod (const []))
    have hR := (ComputableInPolyTime.cons encNat).comp
      (((fst encNat encNat).comp (snd encNat (encPair encNat encNat))).prod
        ((ComputableInPolyTime.cons encNat).comp
          (((snd encNat encNat).comp (snd encNat (encPair encNat encNat))).prod (const []))))
    refine ((sumElim hL hR).comp (computableInPolyTime_aboxAssertionToSum v)).of_enc_eq
      fun α => by cases α <;> simp
  exact (computableInPolyTime_dedupByEq encNat).comp
    ((flatten encNat).comp ((map hA).comp ((fst _ _).comp (computableInPolyTime_ontologyToPair v))))

theorem computableInPolyTime_ontNO {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (ontNO v) (encOntology v) encUnary := by
  let encC := encList encConceptToken
  let encEx := encPair encC (encPair encNat encC)
  let encCD := encPair encC (encPair encNat (encList encFeaturePath))
  have hEx := (length_list encEx).comp (computableInPolyTime_ontExTriples v)
  have hCDs := computableInPolyTime_ontCDEntries v
  have hCD := (length_list encCD).comp hCDs
  have hAr : ComputableInPolyTime
      (fun O : Ontology L => (ontCDEntries v O).foldl (fun acc e => max acc e.2.2.length) 0)
      (encOntology v) encUnary := by
    have hstep : ComputableInPolyTime
        (fun p : ℕ × (List ConceptToken × ℕ × List FeaturePath) => max p.1 p.2.2.2.length)
        (encPair encUnary encCD) encUnary := by
      have hlen := (length_list encFeaturePath).comp
        ((snd _ _).comp ((snd _ _).comp (snd encUnary encCD)))
      exact unary_max.comp ((fst encUnary encCD).prod hlen)
    have hstep' : ComputableInPolyTime
        (fun p : (Bool × ℕ) × (List ConceptToken × ℕ × List FeaturePath) =>
          max p.1.2 p.2.2.2.length)
        (encPair (encPair encBool encUnary) encCD) encUnary :=
      hstep.comp ((fst _ _).snd'.prod (snd _ _))
    refine foldlWith_of_bounded_growth (encP := encBool) (encA := encCD) (encB := encUnary)
      (encL := encList encCD) (par := fun _ => false) (list := ontCDEntries v) (init := fun _ => 0)
      (step := fun _ acc e => max acc e.2.2.length) (const false) hCDs (const 0) hstep'
      (growth := fun O => (encList encCD (ontCDEntries v O)).length)
      hCDs.polyBounded_length ?_
    intro O acc e he
    have he_le : (encCD e).length ≤ (encList encCD (ontCDEntries v O)).length :=
      SizedListEncoding.length_elem_le (encA := encCD) (encL := encList encCD) _ e he
    have hps_le : e.2.2.length ≤ (encCD e).length := by
      have h1 : e.2.2.length ≤ (encList encFeaturePath e.2.2).length :=
        SizedListEncoding.length_le (encA := encFeaturePath) (encL := encList encFeaturePath) e.2.2
      have h2 : (encList encFeaturePath e.2.2).length ≤ (encCD e).length :=
        (length_le_encPair_right _ _ _).trans (length_le_encPair_right _ _ _)
      omega
    simp only [encUnary_apply, List.length_replicate]
    omega
  exact unary_add.comp (hEx.prod (unary_mul.comp (hCD.prod hAr)))

end Papers.arxiv_2405_19096
