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

public import Papers.arxiv_2405_19096.TypeElimDefs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

import Mathlib.Data.List.OfFn

/-!
# Polynomial-Time Normalization and Syntactic Extraction for $\mathcal{ALC}(\mathfrak{D})$

This module proves polynomial-time computability of concept and ontology normalization
(`normalizeConcept`, `normalizeOntology`) and of RPN-level syntactic extraction of the closure
$\mathcal{M}$, conjunction/existential/CD structure, signatures $\mathsf{N_R}(\mathcal{O})$,
$\mathsf{N_F}(\mathcal{O})$, $\mathsf{N_I}(\mathcal{A})$, and successor bound $n_{\mathcal{O}}$,
supporting the `EXP` upper bound (`UpperBound.lean`) and Section 4 reductions (`Assertions.lean`).

## Main definitions

* `dedupByEq`, `idxOfByEq`: polynomial-time list deduplication and index lookup.
* `rpnNorm`: polynomial-time RPN stack normalizer matching `normalizeConcept`.
* `rpnExtract`, `ontClosureRPN`, `ontAndTriples`, `ontExTriples`, `ontCDEntries`, `ontRoles`,
  `ontFeats`, `ontInds`: polynomial-time syntactic extraction on RPN-encoded ontologies.

## Main results

* `computableInPolyTime_normalizeConcept`, `computableInPolyTime_normalizeOntology`:
  normalization is computable in polynomial time (`main.tex:354-356`).
* `length_encList_append`: bit-length additivity helper for polynomial-time RPN stack bounds.
-/

open FirstOrder FirstOrder.Language Cslib.Logic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

public section

namespace Papers.arxiv_2405_19096

/-! ### Generic Polynomial-Time List Deduplication and Index Lookup -/

/-- Deduplicate a list preserving first occurrence order using `BEq`. -/
def dedupByEq {α : Type*} [BEq α] (l : List α) : List α :=
  l.foldl (fun acc x => if acc.any (· == x) then acc else acc ++ [x]) []

private theorem mem_dedupByEq_foldl {α : Type*} [BEq α] [LawfulBEq α]
    (l acc : List α) (y : α) :
    y ∈ l.foldl (fun a x => if a.any (· == x) then a else a ++ [x]) acc ↔ y ∈ acc ∨ y ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    split_ifs with h
    · simp only [List.any_eq_true, beq_iff_eq] at h
      rcases h with ⟨z, hz, rfl⟩
      constructor
      · rintro (ha | hx)
        · exact Or.inl ha
        · exact Or.inr (Or.inr hx)
      · rintro (ha | rfl | hx)
        · exact Or.inl ha
        · exact Or.inl hz
        · exact Or.inr hx
    · simp only [List.mem_append, List.mem_singleton]
      tauto

theorem mem_dedupByEq_iff {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {y : α} :
    y ∈ dedupByEq l ↔ y ∈ l := by
  simpa [dedupByEq] using mem_dedupByEq_foldl l [] y

private theorem nodup_dedupByEq_foldl {α : Type*} [BEq α] [LawfulBEq α]
    (l acc : List α) (hacc : acc.Nodup) :
    (l.foldl (fun a x => if a.any (· == x) then a else a ++ [x]) acc).Nodup := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    split_ifs with h
    · exact hacc
    · rw [List.nodup_append]
      refine ⟨hacc, List.nodup_singleton x, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb
      subst hab
      apply h
      rw [List.any_eq_true]
      exact ⟨a, ha, beq_self_eq_true a⟩

theorem nodup_dedupByEq {α : Type*} [BEq α] [LawfulBEq α] (l : List α) :
    (dedupByEq l).Nodup :=
  nodup_dedupByEq_foldl l [] List.nodup_nil

theorem length_encList_append {α : Type*} (enc : α ↪ List Bool) (l₁ l₂ : List α) :
    (encList enc (l₁ ++ l₂)).length = (encList enc l₁).length + (encList enc l₂).length := by
  simp only [encList_append, List.length_append]

private theorem length_encList_singleton {α : Type*} (enc : α ↪ List Bool) (x : α) :
    (encList enc [x]).length = 2 * (enc x).length + 1 := by
  simp [encList_cons, length_frame]

theorem computableInPolyTime_dedupByEq {α : Type} [BEq α] [LawfulBEq α]
    (enc : α ↪ List Bool) :
    ComputableInPolyTime (dedupByEq (α := α)) (encList enc) (encList enc) := by
  let step : List α → α → List α := fun acc x => if acc.any (· == x) then acc else acc ++ [x]
  have hstep : ComputableInPolyTime (fun p : List α × α => step p.1 p.2)
      (encPair (encList enc) enc) (encList enc) := by
    unfold step
    have hany : ComputableInPolyTime (fun p : List α × α => p.1.any (· == p.2))
        (encPair (encList enc) enc) encBool :=
      anyWith (encP := enc) (encA := enc) (test := fun q : α × α => q.2 == q.1)
        (by fun_prop) (snd (encList enc) enc) (fst (encList enc) enc)
    have hsnoc : ComputableInPolyTime (fun p : List α × α => p.1 ++ [p.2])
        (encPair (encList enc) enc) (encList enc) := by
      have hsing : ComputableInPolyTime (fun p : List α × α => [p.2])
          (encPair (encList enc) enc) (encList enc) :=
        ((ComputableInPolyTime.cons enc).comp
          ((snd (encList enc) enc).prod (const ([] : List α)))).of_enc_eq fun _ => rfl
      exact (listAppend enc).comp ((fst (encList enc) enc).prod hsing)
    exact ite' hany (fst (encList enc) enc) hsnoc
  have hstep' : ComputableInPolyTime
      (fun p : (Bool × List α) × α => step p.1.2 p.2)
      (encPair (encPair encBool (encList enc)) enc) (encList enc) :=
    hstep.comp ((fst (encPair encBool (encList enc)) enc).snd'.prod (snd _ _))
  refine foldlWith_of_bounded_growth (encP := encBool) (encA := enc) (encB := encList enc)
    (encL := encList enc) (par := fun _ => false) (list := id) (init := fun _ => [])
    (step := fun _ => step) (const false) id' (const []) hstep'
    (growth := fun l => 2 * (encList enc l).length + 1)
    (PolyBounded.of_forall_le 3 1 fun l => by simp; omega) ?_
  intro l st x hx
  have hle : (enc x).length ≤ (encList enc l).length :=
    SizedListEncoding.length_elem_le (encA := enc) (encL := encList enc) l x hx
  simp only [step]
  split_ifs
  · omega
  · rw [length_encList_append, length_encList_singleton]
    omega

/-- First index of `x` in `l` using `BEq` (returns `l.length` if absent). -/
def idxOfByEq {α : Type*} [BEq α] (l : List α) (x : α) : ℕ :=
  match l.zipIdx.find? (fun p => p.1 == x) with
  | some p => p.2
  | none => l.length

theorem idxOfByEq_spec {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x : α} (hx : x ∈ l) :
    ∃ h : idxOfByEq l x < l.length, l[idxOfByEq l x]'h = x := by
  unfold idxOfByEq
  cases hfind : l.zipIdx.find? (fun p => p.1 == x) with
  | none =>
    exfalso
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hmem : (l[i], i) ∈ l.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simp [hi]
    have hfalse := List.find?_eq_none.mp hfind (l[i], i) hmem
    simp at hfalse
  | some p =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [beq_iff_eq] at hpred
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    have hlt : p.2 < l.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hmem
      cases hmem
    refine ⟨hlt, ?_⟩
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hmem
    exact hmem.trans hpred

theorem idxOfByEq_lt_of_mem {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x : α} (hx : x ∈ l) :
    idxOfByEq l x < l.length :=
  (idxOfByEq_spec hx).1

theorem idxOfByEq_eq_length_of_not_mem {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x : α}
    (hx : x ∉ l) : idxOfByEq l x = l.length := by
  unfold idxOfByEq
  cases hfind : l.zipIdx.find? (fun p => p.1 == x) with
  | none => rfl
  | some p =>
    exfalso
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [beq_iff_eq] at hpred
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    exact hx (hpred ▸ List.mem_of_getElem? hmem)

theorem idxOfByEq_of_nodup_getElem {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hnodup : l.Nodup) {i : ℕ} (hi : i < l.length) :
    idxOfByEq l l[i] = i := by
  obtain ⟨hlt, heq⟩ := idxOfByEq_spec (List.getElem_mem hi)
  exact (List.Nodup.getElem_inj_iff hnodup).mp heq

theorem computableInPolyTime_idxOfByEq {α : Type} [BEq α] [LawfulBEq α]
    (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × α => idxOfByEq p.1 p.2)
      (encPair (encList enc) enc) encUnary := by
  unfold idxOfByEq
  have hzip : ComputableInPolyTime (fun p : List α × α => p.1.zipIdx)
      (encPair (encList enc) enc) (encList (encPair enc encUnary)) :=
    (ComputableInPolyTime.zipIdx enc).comp (fst (encList enc) enc)
  have hfind : ComputableInPolyTime
      (fun p : List α × α => p.1.zipIdx.find? (fun q => q.1 == p.2))
      (encPair (encList enc) enc) (encOption (encPair enc encUnary)) :=
    findWith (encP := enc) (encA := encPair enc encUnary)
      (test := fun r : α × (α × ℕ) => r.2.1 == r.1)
      (by fun_prop) (snd (encList enc) enc) hzip
  have hlen : ComputableInPolyTime (fun p : List α × α => p.1.length)
      (encPair (encList enc) enc) encUnary :=
    (length_list enc).comp (fst (encList enc) enc)
  have helim := optionElimWithInput (body := fun (_ : List α × α) (q : α × ℕ) => q.2)
    hfind hlen ((snd enc encUnary).comp (snd (encPair (encList enc) enc) (encPair enc encUnary)))
  refine helim.of_enc_eq fun p => ?_
  cases p.1.zipIdx.find? (fun q => q.1 == p.2) <;> rfl

/-! ### Polynomial-Time Primitives for Syntax and Encodings -/

theorem computableInPolyTime_featurePathEquiv :
    ComputableInPolyTime featurePathEquiv encFeaturePath (encSum encNat (encPair encNat encNat)) :=
  of_eq fun p => (encFeaturePath_apply p).symm

theorem computableInPolyTime_featurePathEquiv_symm :
    ComputableInPolyTime featurePathEquiv.symm
      (encSum encNat (encPair encNat encNat)) encFeaturePath :=
  of_eq fun s => by rw [encFeaturePath_apply, Equiv.apply_symm_apply]

theorem computableInPolyTime_featurePath_roles :
    ComputableInPolyTime FeaturePath.roles encFeaturePath (encList encNat) := by
  have hsum : ComputableInPolyTime
      (Sum.elim (fun _ : ℕ => ([] : List ℕ)) (fun p : ℕ × ℕ => [p.1]))
      (encSum encNat (encPair encNat encNat)) (encList encNat) := by
    apply sumElim (const [])
    exact ((ComputableInPolyTime.cons encNat).comp
      ((fst encNat encNat).prod (const ([] : List ℕ)))).of_enc_eq fun _ => rfl
  refine (hsum.comp computableInPolyTime_featurePathEquiv).of_enc_eq fun p => ?_
  cases p <;> simp

theorem computableInPolyTime_featurePath_featName :
    ComputableInPolyTime FeaturePath.featName encFeaturePath encNat := by
  have hsum : ComputableInPolyTime
      (Sum.elim (fun f : ℕ => f) (fun p : ℕ × ℕ => p.2))
      (encSum encNat (encPair encNat encNat)) encNat :=
    sumElim id' (snd encNat encNat)
  refine (hsum.comp computableInPolyTime_featurePathEquiv).of_enc_eq fun p => ?_
  cases p <;> simp

private theorem computableInPolyTime_tokenUnpack :
    ComputableInPolyTime (fun t : ConceptToken => (t.tag, (t.argNat, t.argPaths)))
      encConceptToken (encPair (encFinEnum (Fin 9)) (encPair encNat (encList encFeaturePath))) :=
  of_eq fun t => (encConceptToken_apply t).symm

theorem computableInPolyTime_tokenTag :
    ComputableInPolyTime ConceptToken.tag encConceptToken (encFinEnum (Fin 9)) :=
  (fst _ _).comp computableInPolyTime_tokenUnpack

theorem computableInPolyTime_tokenArgNat :
    ComputableInPolyTime ConceptToken.argNat encConceptToken encNat :=
  (fst _ _).comp ((snd _ _).comp computableInPolyTime_tokenUnpack)

theorem computableInPolyTime_tokenArgPaths :
    ComputableInPolyTime ConceptToken.argPaths encConceptToken (encList encFeaturePath) :=
  (snd _ _).comp ((snd _ _).comp computableInPolyTime_tokenUnpack)

theorem computableInPolyTime_mkExistsCD :
    ComputableInPolyTime (fun p : ℕ × List FeaturePath => ConceptToken.existsCD p.1 p.2)
      (encPair encNat (encList encFeaturePath)) encConceptToken := by
  have h : ComputableInPolyTime
      (fun p : ℕ × List FeaturePath => ((7 : Fin 9), (p.1, p.2)))
      (encPair encNat (encList encFeaturePath))
      (encPair (encFinEnum (Fin 9)) (encPair encNat (encList encFeaturePath))) :=
    (const (7 : Fin 9)).prod id'
  exact ((of_eq (fun _ => rfl)).comp h).of_enc_eq fun p => by
    rw [encConceptToken_apply]
    simp

theorem computableInPolyTime_conceptToRPN {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (Concept.toRPN v) (encConcept v) (encList encConceptToken) :=
  of_eq fun C => (encConcept_apply v C).symm

theorem computableInPolyTime_gciToPair {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun g : GCI L => (g.lhs, g.rhs))
      (encGCI v) (encPair (encConcept v) (encConcept v)) :=
  of_eq fun g => (encGCI_apply v g).symm

theorem computableInPolyTime_ontologyToPair {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun O : Ontology L => (O.abox, O.tbox))
      (encOntology v) (encPair (encList (encABoxAssertion v)) (encList (encGCI v))) :=
  of_eq fun O => (encOntology_apply v O).symm

/-- Unpack an `ABoxAssertion L` to its underlying sum representation. -/
def aboxAssertionToSum {L : Language.{0, 0}} :
    ABoxAssertion L → (Concept L × ℕ) ⊕ (ℕ × (ℕ × ℕ))
  | .concept C a => .inl (C, a)
  | .role r a b => .inr (r, (a, b))

@[simp]
theorem aboxAssertionToSum_concept {L : Language.{0, 0}} (C : Concept L) (a : ℕ) :
    aboxAssertionToSum (.concept C a) = .inl (C, a) := by rfl

@[simp]
theorem aboxAssertionToSum_role {L : Language.{0, 0}} (r a b : ℕ) :
    aboxAssertionToSum (L := L) (.role r a b) = .inr (r, (a, b)) := by rfl

theorem computableInPolyTime_aboxAssertionToSum {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (aboxAssertionToSum (L := L)) (encABoxAssertion v)
      (encSum (encPair (encConcept v) encNat) (encPair encNat (encPair encNat encNat))) :=
  of_eq fun α => by
    cases α with
    | concept C a => exact (encABoxAssertion_concept v C a).symm
    | role r a b => exact (encABoxAssertion_role v r a b).symm

/-! ### Polynomial-Time Normalization via RPN Stack Fold (`main.tex:354-356`) -/

/-- Big conjunction on RPN-serialized concepts matching `(bigAnd cs).toRPN v`. -/
def rpnBigAnd : List (List ConceptToken) → List ConceptToken
  | [] => [.top]
  | [c] => c
  | c :: rest => c ++ rpnBigAnd rest ++ [.and]

private theorem rpnBigAnd_map_toRPN {L : Language.{0, 0}} (v : Vocabulary L)
    (cs : List (Concept L)) :
    rpnBigAnd (cs.map (Concept.toRPN v)) = (bigAnd cs).toRPN v := by
  induction cs with
  | nil => simp [rpnBigAnd]
  | cons C rest ih =>
    cases rest with
    | nil => simp [rpnBigAnd]
    | cons C' rest' =>
      simp only [List.map_cons, rpnBigAnd, bigAnd_cons_cons, Concept.toRPN_and] at ih ⊢
      rw [ih]

/-- Normalize a single `.forallCD pIdx ps` token directly into an RPN token list using `v`. -/
def rpnNormForallCD {L : Language.{0, 0}} (v : Vocabulary L) (pIdx : ℕ)
    (ps : List FeaturePath) : List ConceptToken :=
  let k := ps.length
  let others := (List.finRange v.count).filterMap fun i =>
    if (v.symbol i).1 == k then
      if i.val == pIdx then none
      else some [ConceptToken.existsCD i.val ps, ConceptToken.neg]
    else none
  rpnBigAnd others

private theorem rpnNormForallCD_eq {L : Language.{0, 0}} (v : Vocabulary L) {k : ℕ}
    (P : L.Relations k) (ps : Fin k → FeaturePath) :
    rpnNormForallCD v (v.index ⟨k, P⟩) (List.ofFn ps) =
      (normalizeConcept v (.forallCD k P ps)).toRPN v := by
  rw [normalizeConcept_forallCD, ← rpnBigAnd_map_toRPN]
  unfold rpnNormForallCD
  dsimp only
  congr 1
  simp only [List.length_ofFn, List.map_filterMap]
  apply congrArg (fun f => List.filterMap f (List.finRange v.count))
  funext i
  by_cases h1 : (v.symbol i).1 = k
  · simp only [h1, beq_self_eq_true, ↓reduceIte, ↓reduceDIte]
    by_cases h2 : i.val == v.index ⟨k, P⟩
    · simp [h2]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, Option.map_some, Concept.toRPN_neg,
        Concept.toRPN_existsCD, List.cons_append, List.nil_append]
      congr 2
      have hsym : (⟨k, h1 ▸ (v.symbol i).2⟩ : Σ n, L.Relations n) = v.symbol i := by
        refine Sigma.ext h1.symm ?_
        exact eqRec_heq h1 (v.symbol i).2
      have hidx : v.index ⟨k, h1 ▸ (v.symbol i).2⟩ = i.val := by
        unfold Vocabulary.index
        rw [hsym, Equiv.symm_apply_apply]
      rw [hidx]
  · have hb : ((v.symbol i).1 == k) = false := beq_eq_false_iff_ne.mpr h1
    simp [h1, hb]

/-- One RPN stack step for normalizing a concept token stream. -/
def rpnNormStep {L : Language.{0, 0}} (v : Vocabulary L) (st : List (List ConceptToken))
    (tok : ConceptToken) : List (List ConceptToken) :=
  let tg := tok.tag
  if tg == 0 || tg == 1 || tg == 7 then [tok] :: st
  else if tg == 2 || tg == 5 then
    (st.headD [] ++ [tok]) :: st.tail
  else if tg == 3 then
    let s₂ := st.headD []
    let s₁ := st.tail.headD []
    (s₁ ++ s₂ ++ [.and]) :: st.tail.tail
  else if tg == 4 then
    let s₂ := st.headD []
    let s₁ := st.tail.headD []
    (s₁ ++ [.neg] ++ s₂ ++ [.neg, .and, .neg]) :: st.tail.tail
  else if tg == 6 then
    (st.headD [] ++ [.neg, .existsRole tok.argNat, .neg]) :: st.tail
  else
    rpnNormForallCD v tok.argNat tok.argPaths :: st

/-- Normalize an RPN-serialized concept. -/
def rpnNorm {L : Language.{0, 0}} (v : Vocabulary L) (l : List ConceptToken) : List ConceptToken :=
  (l.foldl (rpnNormStep v) []).headD []

private theorem rpnNormStep_foldl_toRPN {L : Language.{0, 0}} (v : Vocabulary L) (C : Concept L) :
    ∀ st : List (List ConceptToken),
      (C.toRPN v).foldl (rpnNormStep v) st = (normalizeConcept v C).toRPN v :: st := by
  induction C with
  | top => intro st; simp [rpnNormStep]
  | atom A => intro st; simp [rpnNormStep]
  | neg C ih =>
    intro st
    simp only [Concept.toRPN_neg, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      rpnNormStep, ConceptToken.tag_neg, List.headD_cons, List.tail_cons, normalizeConcept_neg]
    rfl
  | and C₁ C₂ ih₁ ih₂ =>
    intro st
    simp only [Concept.toRPN_and, List.foldl_append, ih₁, ih₂, List.foldl_cons, List.foldl_nil,
      rpnNormStep, ConceptToken.tag_and, List.headD_cons, List.tail_cons, normalizeConcept_and]
    rfl
  | or C₁ C₂ ih₁ ih₂ =>
    intro st
    simp only [Concept.toRPN_or, List.foldl_append, ih₁, ih₂, List.foldl_cons, List.foldl_nil,
      rpnNormStep, ConceptToken.tag_or, List.headD_cons, List.tail_cons, normalizeConcept_or,
      Concept.toRPN_neg, Concept.toRPN_and, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  | existsRole r C ih =>
    intro st
    simp only [Concept.toRPN_existsRole, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      rpnNormStep, ConceptToken.tag_existsRole, List.headD_cons, List.tail_cons,
      normalizeConcept_existsRole]
    rfl
  | forallRole r C ih =>
    intro st
    simp only [Concept.toRPN_forallRole, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      rpnNormStep, ConceptToken.tag_forallRole, ConceptToken.argNat_forallRole, List.headD_cons,
      List.tail_cons, normalizeConcept_forallRole, Concept.toRPN_neg, Concept.toRPN_existsRole,
      List.append_assoc, List.cons_append, List.nil_append]
    rfl
  | existsCD k P ps =>
    intro st
    simp [rpnNormStep]
  | forallCD k P ps =>
    intro st
    simp only [Concept.toRPN_forallCD, List.foldl_cons, List.foldl_nil, rpnNormStep,
      ConceptToken.tag_forallCD, ConceptToken.argNat_forallCD, ConceptToken.argPaths_forallCD]
    rw [rpnNormForallCD_eq]
    rfl

theorem rpnNorm_toRPN {L : Language.{0, 0}} (v : Vocabulary L) (C : Concept L) :
    rpnNorm v (C.toRPN v) = (normalizeConcept v C).toRPN v := by
  simp [rpnNorm, rpnNormStep_foldl_toRPN]

private theorem length_rpnBigAnd_le (cs : List (List ConceptToken)) :
    (encList encConceptToken (rpnBigAnd cs)).length ≤
      (encList (encList encConceptToken) cs).length +
        cs.length * (2 * (encConceptToken .and).length + 1) +
        (2 * (encConceptToken .top).length + 1) := by
  induction cs with
  | nil => simp [rpnBigAnd]
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [rpnBigAnd, encList_cons, List.length_append, length_frame, List.length_cons,
        List.length_nil]
      omega
    | cons c' rest' =>
      simp only [rpnBigAnd, length_encList_append, encList_cons, encList_nil, List.length_append,
        List.length_nil, length_frame, List.length_cons] at ih ⊢
      nlinarith

private theorem length_encConceptToken_existsCD_le (i : ℕ) (ps : List FeaturePath) :
    (encConceptToken (.existsCD i ps)).length ≤
      2 * (encFinEnum (Fin 9) 7).length + 2 * (encNat i).length +
        (encList encFeaturePath ps).length + 2 := by
  rw [encConceptToken_apply, length_encPair, length_encPair]
  simp only [ConceptToken.tag_existsCD, ConceptToken.argNat_existsCD,
    ConceptToken.argPaths_existsCD]
  omega

theorem length_argPaths_le_token (tok : ConceptToken) :
    (encList encFeaturePath tok.argPaths).length ≤ (encConceptToken tok).length := by
  rw [encConceptToken_apply]
  exact (length_le_encPair_right encNat (encList encFeaturePath) (tok.argNat, tok.argPaths)).trans
    (length_le_encPair_right (encFinEnum (Fin 9)) (encPair encNat (encList encFeaturePath))
      (tok.tag, (tok.argNat, tok.argPaths)))

theorem length_argNat_le_token (tok : ConceptToken) :
    (encNat tok.argNat).length ≤ (encConceptToken tok).length := by
  rw [encConceptToken_apply]
  exact (length_le_encPair_left encNat (encList encFeaturePath) (tok.argNat, tok.argPaths)).trans
    (length_le_encPair_right (encFinEnum (Fin 9)) (encPair encNat (encList encFeaturePath))
      (tok.tag, (tok.argNat, tok.argPaths)))

private theorem length_rpnNormForallCD_le {L : Language.{0, 0}} (v : Vocabulary L) :
    ∃ C : ℕ, ∀ pIdx ps,
      (encList encConceptToken (rpnNormForallCD v pIdx ps)).length ≤
        C * ((encList encFeaturePath ps).length + 1) := by
  let maxI := ((List.finRange v.count).map fun i => (encNat i.val).length).foldl max 0
  let B₀ := 2 * (encFinEnum (Fin 9) 7).length + 2 * maxI + 2 +
    (encConceptToken .neg).length + (encConceptToken .and).length +
    (encConceptToken .top).length + 10
  refine ⟨12 * (v.count + 1) * (B₀ + 1), fun pIdx ps => ?_⟩
  unfold rpnNormForallCD
  set others := (List.finRange v.count).filterMap fun i =>
    if (v.symbol i).1 == ps.length then
      if i.val == pIdx then none
      else some [ConceptToken.existsCD i.val ps, ConceptToken.neg]
    else none
  have hlen_others : others.length ≤ v.count := by
    calc others.length ≤ (List.finRange v.count).length := List.length_filterMap_le _ _
      _ = v.count := List.length_finRange
  have helem : ∀ c ∈ others,
      (encList encConceptToken c).length ≤ 2 * (encList encFeaturePath ps).length + 4 * B₀ := by
    intro c hc
    rw [List.mem_filterMap] at hc
    rcases hc with ⟨i, hi, heq⟩
    split_ifs at heq
    simp only [Option.some.injEq] at heq
    subst heq
    have hi_le : (encNat i.val).length ≤ maxI := by
      have hfold : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
        intro l
        induction l with
        | nil => intro a; simp
        | cons y ys ihy =>
          intro a
          obtain ⟨h1, h2⟩ := ihy (max a y)
          refine ⟨(le_max_left a y).trans h1, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact (le_max_right a x).trans h1
          · exact h2 x hx'
      exact (hfold _ 0).2 _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
    have hcd := length_encConceptToken_existsCD_le i.val ps
    simp only [encList_cons, encList_nil, List.append_nil, List.length_append, length_frame]
    omega
  have h1 := length_rpnBigAnd_le others
  have h2 := length_encList_le (encList encConceptToken) others helem
  have h3 : others.length * (2 * (2 * (encList encFeaturePath ps).length + 4 * B₀) + 1) ≤
      v.count * (4 * (encList encFeaturePath ps).length + 8 * B₀ + 1) :=
    Nat.mul_le_mul hlen_others (by omega)
  have h4 : others.length * (2 * (encConceptToken .and).length + 1) ≤
      v.count * (2 * B₀ + 1) :=
    Nat.mul_le_mul hlen_others (by omega)
  have htop : 2 * (encConceptToken .top).length + 1 ≤ 2 * B₀ + 1 := by omega
  have hsum : (encList encConceptToken (rpnBigAnd others)).length ≤
      v.count * (4 * (encList encFeaturePath ps).length + 8 * B₀ + 1) +
        v.count * (2 * B₀ + 1) + (2 * B₀ + 1) := by omega
  have hfin : v.count * (4 * (encList encFeaturePath ps).length + 8 * B₀ + 1) +
      v.count * (2 * B₀ + 1) + (2 * B₀ + 1) ≤
      12 * (v.count + 1) * (B₀ + 1) * ((encList encFeaturePath ps).length + 1) := by
    have hL : 4 * (encList encFeaturePath ps).length + 10 * B₀ + 2 ≤
        12 * (B₀ + 1) * ((encList encFeaturePath ps).length + 1) := by nlinarith
    have hmul : (v.count + 1) * (4 * (encList encFeaturePath ps).length + 10 * B₀ + 2) ≤
        (v.count + 1) * (12 * (B₀ + 1) * ((encList encFeaturePath ps).length + 1)) :=
      Nat.mul_le_mul_left _ hL
    have hleft : v.count * (4 * (encList encFeaturePath ps).length + 8 * B₀ + 1) +
        v.count * (2 * B₀ + 1) + (2 * B₀ + 1) ≤
        (v.count + 1) * (4 * (encList encFeaturePath ps).length + 10 * B₀ + 2) := by nlinarith
    linarith
  exact hsum.trans hfin

private theorem computableInPolyTime_rpnBigAnd :
    ComputableInPolyTime rpnBigAnd
      (encList (encList encConceptToken)) (encList encConceptToken) := by
  have heq : ∀ cs : List (List ConceptToken),
      rpnBigAnd cs = match cs.reverse with
        | [] => [.top]
        | c :: rest => rest.foldl (fun acc x => x ++ acc ++ [.and]) c := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      cases rest with
      | nil => simp [rpnBigAnd]
      | cons c' rest' =>
        simp only [rpnBigAnd]
        rw [List.reverse_cons (a := c), ih]
        cases hrev : (c' :: rest').reverse with
        | nil => simp at hrev
        | cons x xs =>
          simp only [List.cons_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  let step : List ConceptToken → List ConceptToken → List ConceptToken :=
    fun acc x => x ++ acc ++ [.and]
  have hstep : ComputableInPolyTime (fun p : List ConceptToken × List ConceptToken => step p.1 p.2)
      (encPair (encList encConceptToken) (encList encConceptToken)) (encList encConceptToken) := by
    unfold step
    have h1 := (listAppend encConceptToken).comp
      ((snd (encList encConceptToken) (encList encConceptToken)).prod (fst _ _))
    exact (listAppend encConceptToken).comp (h1.prod (const [ConceptToken.and]))
  have hfold : ComputableInPolyTime
      (fun l : List (List ConceptToken) => l.tail.foldl step (l.headD []))
      (encList (encList encConceptToken)) (encList encConceptToken) := by
    have hstep' : ComputableInPolyTime
        (fun p : (Bool × List ConceptToken) × List ConceptToken => step p.1.2 p.2)
        (encPair (encPair encBool (encList encConceptToken)) (encList encConceptToken))
        (encList encConceptToken) :=
      hstep.comp ((fst _ _).snd'.prod (snd _ _))
    refine foldlWith_of_bounded_growth (encP := encBool) (encA := encList encConceptToken)
      (encB := encList encConceptToken) (encL := encList (encList encConceptToken))
      (par := fun _ => false) (list := List.tail) (init := fun l => l.headD [])
      (step := fun _ => step) (const false) (listTail _) (headD []) hstep'
      (growth := fun l => (encList (encList encConceptToken) l).length +
        (encList encConceptToken [.and]).length)
      (PolyBounded.of_forall_le ((encList encConceptToken [.and]).length + 1) 1 fun l => by
        simp; nlinarith) ?_
    intro l st x hx
    have hx' : x ∈ l := List.mem_of_mem_tail hx
    have hle : (encList encConceptToken x).length ≤ (encList (encList encConceptToken) l).length :=
      SizedListEncoding.length_elem_le (encA := encList encConceptToken)
        (encL := encList (encList encConceptToken)) l x hx'
    simp only [step, length_encList_append]
    omega
  have hrev : ComputableInPolyTime
      (fun cs : List (List ConceptToken) =>
        if cs.isEmpty then [ConceptToken.top] else cs.reverse.tail.foldl step (cs.reverse.headD []))
      (encList (encList encConceptToken)) (encList encConceptToken) :=
    ite' (listIsEmpty' _) (const [ConceptToken.top]) (hfold.comp (listReverse _))
  refine hrev.of_enc_eq fun cs => ?_
  rw [heq cs]
  cases hcs : cs.reverse with
  | nil =>
    have : cs = [] := List.reverse_eq_nil_iff.mp hcs
    simp [this]
  | cons c rest =>
    have hne : cs ≠ [] := by
      intro h0
      simp [h0] at hcs
    simp [hne, List.isEmpty_iff, step]

private theorem computableInPolyTime_rpnNormForallCD {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun p : ℕ × List FeaturePath => rpnNormForallCD v p.1 p.2)
      (encPair encNat (encList encFeaturePath)) (encList encConceptToken) := by
  unfold rpnNormForallCD
  have hmap : ComputableInPolyTime
      (fun p : ℕ × List FeaturePath =>
        (List.finRange v.count).map fun i =>
          if (v.symbol i).1 == p.2.length then
            if i.val == p.1 then ([] : List (List ConceptToken))
            else [ [ConceptToken.existsCD i.val p.2, ConceptToken.neg] ]
          else [])
      (encPair encNat (encList encFeaturePath)) (encList (encList (encList encConceptToken))) := by
    apply mapConst (List.finRange v.count)
    intro i _
    have hlen : ComputableInPolyTime (fun p : ℕ × List FeaturePath => p.2.length)
        (encPair encNat (encList encFeaturePath)) encUnary :=
      (length_list encFeaturePath).comp (snd encNat (encList encFeaturePath))
    have hc1 : ComputableInPolyTime
        (fun p : ℕ × List FeaturePath => (v.symbol i).1 == p.2.length)
        (encPair encNat (encList encFeaturePath)) encBool :=
      unary_beq (const (v.symbol i).1) hlen
    have hc2 : ComputableInPolyTime
        (fun p : ℕ × List FeaturePath => i.val == p.1)
        (encPair encNat (encList encFeaturePath)) encBool :=
      ComputableInPolyTime.beq (encB := encNat) (const i.val) (fst encNat (encList encFeaturePath))
    have htok : ComputableInPolyTime
        (fun p : ℕ × List FeaturePath => ConceptToken.existsCD i.val p.2)
        (encPair encNat (encList encFeaturePath)) encConceptToken :=
      computableInPolyTime_mkExistsCD.comp ((const i.val).prod (snd _ _))
    have hpair : ComputableInPolyTime
        (fun p : ℕ × List FeaturePath => [ [ConceptToken.existsCD i.val p.2, ConceptToken.neg] ])
        (encPair encNat (encList encFeaturePath)) (encList (encList encConceptToken)) := by
      have h2 : ComputableInPolyTime
          (fun p : ℕ × List FeaturePath => [ConceptToken.existsCD i.val p.2, ConceptToken.neg])
          (encPair encNat (encList encFeaturePath)) (encList encConceptToken) :=
        ((ComputableInPolyTime.cons encConceptToken).comp
          (htok.prod (const [ConceptToken.neg]))).of_enc_eq fun _ => rfl
      exact ((ComputableInPolyTime.cons (encList encConceptToken)).comp
        (h2.prod (const []))).of_enc_eq fun _ => rfl
    exact ite' hc1 (ite' hc2 (const []) hpair) (const [])
  have hflat := computableInPolyTime_rpnBigAnd.comp ((flatten (encList encConceptToken)).comp hmap)
  refine hflat.of_enc_eq fun p => ?_
  dsimp only [Function.comp_apply]
  have haux : ∀ l : List (Fin v.count),
      (l.map fun i =>
        if (v.symbol i).1 == p.2.length then
          if i.val == p.1 then ([] : List (List ConceptToken))
          else [ [ConceptToken.existsCD i.val p.2, ConceptToken.neg] ]
        else []).flatten =
      l.filterMap fun i =>
        if (v.symbol i).1 == p.2.length then
          if i.val == p.1 then none
          else some [ConceptToken.existsCD i.val p.2, ConceptToken.neg]
        else none := by
    intro l
    induction l with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, List.flatten_cons, List.filterMap_cons]
      split_ifs <;> simp only [List.nil_append, List.cons_append, ih]
  exact congrArg (fun l => encList encConceptToken (rpnBigAnd l))
    (haux (List.finRange v.count)).symm

private theorem computableInPolyTime_rpnNormStep {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime
      (fun p : List (List ConceptToken) × ConceptToken => rpnNormStep v p.1 p.2)
      (encPair (encList (encList encConceptToken)) encConceptToken)
      (encList (encList encConceptToken)) := by
  let encS := encList (encList encConceptToken)
  let encC := encList encConceptToken
  let encP := encPair encS encConceptToken
  have hst : ComputableInPolyTime (fun p : List (List ConceptToken) × ConceptToken => p.1)
      encP encS := fst encS encConceptToken
  have htok : ComputableInPolyTime (fun p : List (List ConceptToken) × ConceptToken => p.2)
      encP encConceptToken := snd encS encConceptToken
  have htg : ComputableInPolyTime (fun p : List (List ConceptToken) × ConceptToken => p.2.tag)
      encP (encFinEnum (Fin 9)) := computableInPolyTime_tokenTag.comp htok
  have hargN : ComputableInPolyTime (fun p : List (List ConceptToken) × ConceptToken => p.2.argNat)
      encP encNat := computableInPolyTime_tokenArgNat.comp htok
  have hargP : ComputableInPolyTime
      (fun p : List (List ConceptToken) × ConceptToken => p.2.argPaths)
      encP (encList encFeaturePath) := computableInPolyTime_tokenArgPaths.comp htok
  have htagEq (k : Fin 9) : ComputableInPolyTime
      (fun p : List (List ConceptToken) × ConceptToken => p.2.tag == k) encP encBool :=
    ComputableInPolyTime.beq htg (const k)
  have hhead : ComputableInPolyTime
      (fun p : List (List ConceptToken) × ConceptToken => p.1.headD [])
      encP encC := (headD ([] : List ConceptToken)).comp hst
  have htail : ComputableInPolyTime (fun p : List (List ConceptToken) × ConceptToken => p.1.tail)
      encP encS := (listTail encC).comp hst
  have hhead2 : ComputableInPolyTime
      (fun p : List (List ConceptToken) × ConceptToken => p.1.tail.headD [])
      encP encC := (headD ([] : List ConceptToken)).comp htail
  have htail2 : ComputableInPolyTime
      (fun p : List (List ConceptToken) × ConceptToken => p.1.tail.tail)
      encP encS := (listTail encC).comp htail
  have hsing : ComputableInPolyTime (fun p : List (List ConceptToken) × ConceptToken => [p.2])
      encP encC := (ComputableInPolyTime.cons encConceptToken).comp (htok.prod (const []))
  have hb1 : ComputableInPolyTime (fun p : List (List ConceptToken) × ConceptToken => [p.2] :: p.1)
      encP encS := (ComputableInPolyTime.cons encC).comp (hsing.prod hst)
  have hb2 : ComputableInPolyTime
      (fun p : List (List ConceptToken) × ConceptToken => (p.1.headD [] ++ [p.2]) :: p.1.tail)
      encP encS :=
    (ComputableInPolyTime.cons encC).comp
      (((listAppend encConceptToken).comp (hhead.prod hsing)).prod htail)
  have hb3 : ComputableInPolyTime
      (fun p : List (List ConceptToken) × ConceptToken =>
        (p.1.tail.headD [] ++ p.1.headD [] ++ [.and]) :: p.1.tail.tail)
      encP encS := by
    have h12 := (listAppend encConceptToken).comp (hhead2.prod hhead)
    have h123 := (listAppend encConceptToken).comp (h12.prod (const [ConceptToken.and]))
    exact (ComputableInPolyTime.cons encC).comp (h123.prod htail2)
  have hb4 : ComputableInPolyTime
      (fun p : List (List ConceptToken) × ConceptToken =>
        (p.1.tail.headD [] ++ [.neg] ++ p.1.headD [] ++ [.neg, .and, .neg]) :: p.1.tail.tail)
      encP encS := by
    have h1 := (listAppend encConceptToken).comp (hhead2.prod (const [ConceptToken.neg]))
    have h2 := (listAppend encConceptToken).comp (h1.prod hhead)
    have h3 := (listAppend encConceptToken).comp
      (h2.prod (const [ConceptToken.neg, ConceptToken.and, ConceptToken.neg]))
    exact (ComputableInPolyTime.cons encC).comp (h3.prod htail2)
  have hmkExR : ComputableInPolyTime
      (fun p : List (List ConceptToken) × ConceptToken => ConceptToken.existsRole p.2.argNat)
      encP encConceptToken := by
    have h : ComputableInPolyTime
        (fun p : List (List ConceptToken) × ConceptToken =>
          ((5 : Fin 9), (p.2.argNat, ([] : List FeaturePath))))
        encP (encPair (encFinEnum (Fin 9)) (encPair encNat (encList encFeaturePath))) :=
      (const (5 : Fin 9)).prod (hargN.prod (const []))
    exact ((of_eq (fun _ => rfl)).comp h).of_enc_eq fun p => by
      rw [encConceptToken_apply]; simp
  have hb6 : ComputableInPolyTime
      (fun p : List (List ConceptToken) × ConceptToken =>
        (p.1.headD [] ++ [.neg, .existsRole p.2.argNat, .neg]) :: p.1.tail)
      encP encS := by
    have htailList : ComputableInPolyTime
        (fun p : List (List ConceptToken) × ConceptToken =>
          [ConceptToken.neg, ConceptToken.existsRole p.2.argNat, ConceptToken.neg])
        encP encC :=
      (ComputableInPolyTime.cons encConceptToken).comp
        ((const ConceptToken.neg).prod
          ((ComputableInPolyTime.cons encConceptToken).comp
            (hmkExR.prod (const [ConceptToken.neg]))))
    exact (ComputableInPolyTime.cons encC).comp
      (((listAppend encConceptToken).comp (hhead.prod htailList)).prod htail)
  have hb8 : ComputableInPolyTime
      (fun p : List (List ConceptToken) × ConceptToken =>
        rpnNormForallCD v p.2.argNat p.2.argPaths :: p.1)
      encP encS :=
    (ComputableInPolyTime.cons encC).comp
      (((computableInPolyTime_rpnNormForallCD v).comp (hargN.prod hargP)).prod hst)
  have hc1 := bool_or' (bool_or' (htagEq 0) (htagEq 1)) (htagEq 7)
  have hc2 := bool_or' (htagEq 2) (htagEq 5)
  exact ite' hc1 hb1 (ite' hc2 hb2 (ite' (htagEq 3) hb3 (ite' (htagEq 4) hb4
    (ite' (htagEq 6) hb6 hb8))))

theorem computableInPolyTime_rpnNorm {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (rpnNorm v) (encList encConceptToken) (encList encConceptToken) := by
  let encC := encList encConceptToken
  let encS := encList encC
  obtain ⟨Ccd, hCcd⟩ := length_rpnNormForallCD_le v
  let Bconst : ℕ := 20 * (Ccd + (encConceptToken .neg).length + (encConceptToken .and).length +
    (encFinEnum (Fin 9) 5).length + 20)
  have hstep' : ComputableInPolyTime
      (fun p : (Bool × List (List ConceptToken)) × ConceptToken => rpnNormStep v p.1.2 p.2)
      (encPair (encPair encBool encS) encConceptToken) encS :=
    (computableInPolyTime_rpnNormStep v).comp ((fst _ _).snd'.prod (snd _ _))
  have hfold : ComputableInPolyTime
      (fun l : List ConceptToken => l.foldl (rpnNormStep v) []) encC encS := by
    refine foldlWith_of_bounded_growth (encP := encBool) (encA := encConceptToken) (encB := encS)
      (encL := encC) (par := fun _ => false) (list := id) (init := fun _ => [])
      (step := fun _ => rpnNormStep v) (const false) id' (const []) hstep'
      (growth := fun l => Bconst * ((encC l).length + 1))
      (PolyBounded.of_forall_le Bconst 1 fun l => by simp) ?_
    intro l st tok htok
    have htok_le : (encConceptToken tok).length ≤ (encC l).length :=
      SizedListEncoding.length_elem_le (encA := encConceptToken) (encL := encC) l tok htok
    have hargN_le : (encNat tok.argNat).length ≤ (encConceptToken tok).length :=
      length_argNat_le_token tok
    have hargP_le : (encList encFeaturePath tok.argPaths).length ≤ (encConceptToken tok).length :=
      length_argPaths_le_token tok
    unfold rpnNormStep
    dsimp only [encC, encS, Bconst] at htok_le ⊢
    split_ifs
    · simp only [encList_cons, encList_nil, List.length_append, List.length_nil,
        length_frame]
      nlinarith
    · cases st with
      | nil =>
        simp only [List.headD_nil, List.tail_nil, List.nil_append, encList_cons,
          encList_nil, List.length_append, List.length_nil, length_frame]
        nlinarith
      | cons s rest =>
        simp only [List.headD_cons, List.tail_cons, encList_cons, encList_nil,
          List.length_append, List.length_nil, length_frame, length_encList_append]
        nlinarith
    · cases st with
      | nil =>
        simp only [List.headD_nil, List.tail_nil, List.nil_append, encList_cons,
          encList_nil, List.length_append, List.length_nil, length_frame]
        nlinarith
      | cons s₂ rest =>
        cases rest with
        | nil =>
          simp only [List.headD_cons, List.headD_nil, List.tail_cons, List.tail_nil,
            List.nil_append, encList_cons, encList_nil, List.length_append, List.length_nil,
            length_frame, length_encList_append]
          nlinarith
        | cons s₁ rest' =>
          simp only [List.headD_cons, List.tail_cons, encList_cons, encList_nil,
            List.length_append, List.length_nil, length_frame, length_encList_append]
          nlinarith
    · cases st with
      | nil =>
        simp only [List.headD_nil, List.tail_nil, List.nil_append, encList_cons,
          encList_nil, List.length_append, List.length_nil, length_frame, length_encList_append]
        nlinarith
      | cons s₂ rest =>
        cases rest with
        | nil =>
          simp only [List.headD_cons, List.headD_nil, List.tail_cons, List.tail_nil,
            List.nil_append, encList_cons, encList_nil, List.length_append, List.length_nil,
            length_frame, length_encList_append]
          nlinarith
        | cons s₁ rest' =>
          simp only [List.headD_cons, List.tail_cons, encList_cons, encList_nil,
            List.length_append, List.length_nil, length_frame, length_encList_append]
          nlinarith
    · have hexR : (encConceptToken (.existsRole tok.argNat)).length ≤
          2 * (encFinEnum (Fin 9) 5).length + 2 * (encNat tok.argNat).length + 2 := by
        rw [encConceptToken_apply, length_encPair, length_encPair]
        simp only [ConceptToken.tag_existsRole, ConceptToken.argNat_existsRole,
          ConceptToken.argPaths_existsRole, encList_nil, List.length_nil]
        omega
      cases st with
      | nil =>
        simp only [List.headD_nil, List.tail_nil, List.nil_append, encList_cons,
          encList_nil, List.length_append, List.length_nil, length_frame]
        nlinarith
      | cons s rest =>
        simp only [List.headD_cons, List.tail_cons, encList_cons, encList_nil,
          List.length_append, List.length_nil, length_frame, length_encList_append]
        nlinarith
    · have hcd := hCcd tok.argNat tok.argPaths
      simp only [encList_cons, List.length_append, length_frame]
      nlinarith
  exact (headD ([] : List ConceptToken)).comp hfold

/-- Concept normalization `normalizeConcept v` is computable in polynomial time. -/
theorem computableInPolyTime_normalizeConcept {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (normalizeConcept v) (encConcept v) (encConcept v) := by
  have h := (computableInPolyTime_rpnNorm v).comp (computableInPolyTime_conceptToRPN v)
  exact (of_eq (fun _ => rfl)).comp h |>.of_enc_eq fun C => by
    rw [encConcept_apply, ← rpnNorm_toRPN]
    rfl

/-- Ontology normalization `normalizeOntology v` is computable in polynomial time
(`main.tex:354-356`). -/
theorem computableInPolyTime_normalizeOntology {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (normalizeOntology v) (encOntology v) (encOntology v) := by
  have hnormAbox : ComputableInPolyTime
      (fun α : ABoxAssertion L => match α with
        | .concept C a => ABoxAssertion.concept (normalizeConcept v C) a
        | .role r a b => .role r a b)
      (encABoxAssertion v) (encABoxAssertion v) := by
    have hL : ComputableInPolyTime
        (fun p : Concept L × ℕ => ABoxAssertion.concept (normalizeConcept v p.1) p.2)
        (encPair (encConcept v) encNat) (encABoxAssertion v) := by
      have h1 := ((computableInPolyTime_normalizeConcept v).comp (fst (encConcept v) encNat)).prod
        (snd (encConcept v) encNat)
      have h2 :=
        (sumInl (encPair (encConcept v) encNat) (encPair encNat (encPair encNat encNat))).comp h1
      exact ((of_eq (fun _ => rfl)).comp h2).of_enc_eq fun p => by
        rw [encABoxAssertion_concept]
        rfl
    have hR : ComputableInPolyTime
        (fun p : ℕ × (ℕ × ℕ) => ABoxAssertion.role (L := L) p.1 p.2.1 p.2.2)
        (encPair encNat (encPair encNat encNat)) (encABoxAssertion v) := by
      have h2 := sumInr (encPair (encConcept v) encNat) (encPair encNat (encPair encNat encNat))
      exact ((of_eq (fun _ => rfl)).comp h2).of_enc_eq fun p => by
        rw [encABoxAssertion_role]
        rfl
    refine ((sumElim hL hR).comp (computableInPolyTime_aboxAssertionToSum v)).of_enc_eq fun α => ?_
    cases α <;> rfl
  have hnormGCI : ComputableInPolyTime
      (fun g : GCI L => GCI.mk (normalizeConcept v g.lhs) (normalizeConcept v g.rhs))
      (encGCI v) (encGCI v) := by
    have h1 := ((computableInPolyTime_normalizeConcept v).comp
      ((fst (encConcept v) (encConcept v)).comp (computableInPolyTime_gciToPair v))).prod
      ((computableInPolyTime_normalizeConcept v).comp
        ((snd (encConcept v) (encConcept v)).comp (computableInPolyTime_gciToPair v)))
    exact ((of_eq (fun _ => rfl)).comp h1).of_enc_eq fun g => by
      rw [encGCI_apply]
      rfl
  have habox := (map hnormAbox).comp ((fst _ _).comp (computableInPolyTime_ontologyToPair v))
  have htbox := (map hnormGCI).comp ((snd _ _).comp (computableInPolyTime_ontologyToPair v))
  exact ((of_eq (fun _ => rfl)).comp (habox.prod htbox)).of_enc_eq fun O => by
    rw [encOntology_apply, normalizeOntology_abox, normalizeOntology_tbox]
    rfl

end Papers.arxiv_2405_19096
