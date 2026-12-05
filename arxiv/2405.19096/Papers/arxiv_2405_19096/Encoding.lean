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

public import Papers.arxiv_2405_19096.Defs

import Mathlib.Data.List.OfFn

/-!
# Canonical RPN Bit-String Encodings for $\mathcal{ALC}(\mathfrak{D})$ Ontologies

This module defines injective bit-string encodings (`α ↪ List Bool`) for
$\mathcal{ALC}(\mathfrak{D})$ concepts, ontologies, predicate-assertion ontologies,
feature-assertion ontologies, and singleton-predicate ontologies via reverse Polish notation (RPN)
token streams, supporting the complexity results of `arXiv:2405.19096`.

## Main definitions

* `ConceptToken`, `encConceptToken`, `Concept.toRPN`, `encConcept`, `encGCI`, `encABoxAssertion`,
  `encOntology`: canonical encodings for $\mathcal{ALC}(\mathfrak{D})$ syntax.
* `encPredAssertion`, `encPredOntology`, `encFeatAssertion`, `encFeatOntology`,
  `SingConceptToken`, `encSingConceptToken`, `SingConcept.toRPN`, `encSingConcept`,
  `encSingOntology`, `encTuple`: canonical encodings for Section 4 extensions.
-/

open FirstOrder FirstOrder.Language Cslib.Logic Turing.MultiTapeTM

public section

namespace Papers.arxiv_2405_19096

/-- A flat token in the reverse Polish notation (RPN) serialization of a `Concept`. -/
inductive ConceptToken : Type
  | top
  | atom (A : ℕ)
  | neg
  | and
  | or
  | existsRole (r : ℕ)
  | forallRole (r : ℕ)
  | existsCD (predIdx : ℕ) (ps : List FeaturePath)
  | forallCD (predIdx : ℕ) (ps : List FeaturePath)
  deriving DecidableEq, Inhabited

/-- Tag in `Fin 9` identifying a `ConceptToken` constructor. -/
def ConceptToken.tag : ConceptToken → Fin 9
  | .top => 0
  | .atom _ => 1
  | .neg => 2
  | .and => 3
  | .or => 4
  | .existsRole _ => 5
  | .forallRole _ => 6
  | .existsCD _ _ => 7
  | .forallCD _ _ => 8

/-- Numeric payload of a `ConceptToken` (`0` when unused). -/
def ConceptToken.argNat : ConceptToken → ℕ
  | .atom A => A
  | .existsRole r => r
  | .forallRole r => r
  | .existsCD p _ => p
  | .forallCD p _ => p
  | _ => 0

/-- Feature-path list payload of a `ConceptToken` (`[]` when unused). -/
def ConceptToken.argPaths : ConceptToken → List FeaturePath
  | .existsCD _ ps => ps
  | .forallCD _ ps => ps
  | _ => []

/-- Canonical bit-string encoding of `ConceptToken`. -/
def encConceptToken : ConceptToken ↪ List Bool where
  toFun t :=
    encPair (encFinEnum (Fin 9)) (encPair encNat (encList encFeaturePath))
      (t.tag, (t.argNat, t.argPaths))
  inj' t₁ t₂ h := by
    have hp := (encPair (encFinEnum (Fin 9)) (encPair encNat (encList encFeaturePath))).injective h
    rcases t₁ with _ | _ | _ | _ | _ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases t₂ with _ | _ | _ | _ | _ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      simp_all [ConceptToken.tag, ConceptToken.argNat, ConceptToken.argPaths]

/-- Serialize a `Concept L` into reverse Polish notation (postfix tokens). -/
def Concept.toRPN {L : Language.{0, 0}} (v : Vocabulary L) : Concept L → List ConceptToken
  | .top => [.top]
  | .atom A => [.atom A]
  | .neg C => C.toRPN v ++ [.neg]
  | .and C₁ C₂ => C₁.toRPN v ++ C₂.toRPN v ++ [.and]
  | .or C₁ C₂ => C₁.toRPN v ++ C₂.toRPN v ++ [.or]
  | .existsRole r C => C.toRPN v ++ [.existsRole r]
  | .forallRole r C => C.toRPN v ++ [.forallRole r]
  | .existsCD k P ps => [.existsCD (v.index ⟨k, P⟩) (List.ofFn ps)]
  | .forallCD k P ps => [.forallCD (v.index ⟨k, P⟩) (List.ofFn ps)]

private theorem rev_toRPN_prefix_inj {L : Language.{0, 0}} (v : Vocabulary L) :
    ∀ (C₁ C₂ : Concept L) (r₁ r₂ : List ConceptToken),
      (C₁.toRPN v).reverse ++ r₁ = (C₂.toRPN v).reverse ++ r₂ → C₁ = C₂ ∧ r₁ = r₂ := by
  intro C₁
  induction C₁ with
  | top =>
    intro C₂ r₁ r₂ h
    cases C₂ <;> simp only [Concept.toRPN, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, reduceCtorEq,
      false_and, true_and] at h
    exact ⟨rfl, h⟩
  | atom A =>
    intro C₂ r₁ r₂ h
    cases C₂ <;> simp only [Concept.toRPN, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
      ConceptToken.atom.injEq, reduceCtorEq, false_and] at h
    exact ⟨congrArg Concept.atom h.1, h.2⟩
  | neg C ih =>
    intro C₂ r₁ r₂ h
    cases C₂ <;> simp only [Concept.toRPN, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, reduceCtorEq,
      false_and, true_and] at h
    obtain ⟨hC, hr⟩ := ih _ _ _ h
    exact ⟨congrArg Concept.neg hC, hr⟩
  | and C₁ C₂ ih₁ ih₂ =>
    intro D r₁ r₂ h
    cases D <;> simp only [Concept.toRPN, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, reduceCtorEq,
      false_and, true_and] at h
    obtain ⟨h₂, hmid⟩ := ih₂ _ _ _ h
    obtain ⟨h₁, hr⟩ := ih₁ _ _ _ hmid
    exact ⟨by rw [h₁, h₂], hr⟩
  | or C₁ C₂ ih₁ ih₂ =>
    intro D r₁ r₂ h
    cases D <;> simp only [Concept.toRPN, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, reduceCtorEq,
      false_and, true_and] at h
    obtain ⟨h₂, hmid⟩ := ih₂ _ _ _ h
    obtain ⟨h₁, hr⟩ := ih₁ _ _ _ hmid
    exact ⟨by rw [h₁, h₂], hr⟩
  | existsRole r C ih =>
    intro D r₁ r₂ h
    cases D <;> simp only [Concept.toRPN, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
      ConceptToken.existsRole.injEq, reduceCtorEq, false_and] at h
    obtain ⟨hrEq, hrest⟩ := h
    obtain ⟨hC, hrem⟩ := ih _ _ _ hrest
    exact ⟨by rw [hrEq, hC], hrem⟩
  | forallRole r C ih =>
    intro D r₁ r₂ h
    cases D <;> simp only [Concept.toRPN, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
      ConceptToken.forallRole.injEq, reduceCtorEq, false_and] at h
    obtain ⟨hrEq, hrest⟩ := h
    obtain ⟨hC, hrem⟩ := ih _ _ _ hrest
    exact ⟨by rw [hrEq, hC], hrem⟩
  | existsCD k P ps =>
    intro D r₁ r₂ h
    cases D <;> simp only [Concept.toRPN, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
      ConceptToken.existsCD.injEq, reduceCtorEq, false_and] at h
    rename_i k' P' ps'
    obtain ⟨⟨hidx, hps⟩, hrem⟩ := h
    have hsym : (⟨k, P⟩ : Σ n, L.Relations n) = ⟨k', P'⟩ :=
      v.symbol.symm.injective (Fin.ext hidx)
    cases hsym
    have hfun : ps = ps' := by
      funext i
      have hl := congrArg (fun l => l[i.val]?) hps
      simpa only [List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.some.injEq] using hl
    exact ⟨by rw [hfun], hrem⟩
  | forallCD k P ps =>
    intro D r₁ r₂ h
    cases D <;> simp only [Concept.toRPN, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
      ConceptToken.forallCD.injEq, reduceCtorEq, false_and] at h
    rename_i k' P' ps'
    obtain ⟨⟨hidx, hps⟩, hrem⟩ := h
    have hsym : (⟨k, P⟩ : Σ n, L.Relations n) = ⟨k', P'⟩ :=
      v.symbol.symm.injective (Fin.ext hidx)
    cases hsym
    have hfun : ps = ps' := by
      funext i
      have hl := congrArg (fun l => l[i.val]?) hps
      simpa only [List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.some.injEq] using hl
    exact ⟨by rw [hfun], hrem⟩

theorem Concept.toRPN_injective {L : Language.{0, 0}} (v : Vocabulary L) :
    Function.Injective (Concept.toRPN v) := by
  intro C₁ C₂ h
  have hr : (C₁.toRPN v).reverse ++ [] = (C₂.toRPN v).reverse ++ [] := by simp [h]
  exact (rev_toRPN_prefix_inj v C₁ C₂ [] [] hr).1

/-- Canonical bit-string encoding of `Concept L` via RPN tokens. -/
def encConcept {L : Language.{0, 0}} (v : Vocabulary L) : Concept L ↪ List Bool where
  toFun C := encList encConceptToken (C.toRPN v)
  inj' _ _ h := Concept.toRPN_injective v ((encList encConceptToken).injective h)

/-- Canonical bit-string encoding of a `GCI L`. -/
def encGCI {L : Language.{0, 0}} (v : Vocabulary L) : GCI L ↪ List Bool where
  toFun g := encPair (encConcept v) (encConcept v) (g.lhs, g.rhs)
  inj' g₁ g₂ h := by
    have hp := (encPair (encConcept v) (encConcept v)).injective h
    exact GCI.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- Canonical bit-string encoding of an `ABoxAssertion L`. -/
def encABoxAssertion {L : Language.{0, 0}} (v : Vocabulary L) : ABoxAssertion L ↪ List Bool where
  toFun
    | .concept C a =>
        encSum (encPair (encConcept v) encNat) (encPair encNat (encPair encNat encNat))
          (.inl (C, a))
    | .role r a b =>
        encSum (encPair (encConcept v) encNat) (encPair encNat (encPair encNat encNat))
          (.inr (r, (a, b)))
  inj' α₁ α₂ h := by
    cases α₁ <;> cases α₂
    · have hs := (encSum (encPair (encConcept v) encNat)
        (encPair encNat (encPair encNat encNat))).injective h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hs
      exact congrArg₂ ABoxAssertion.concept hs.1 hs.2
    · have hs := (encSum (encPair (encConcept v) encNat)
        (encPair encNat (encPair encNat encNat))).injective h
      cases hs
    · have hs := (encSum (encPair (encConcept v) encNat)
        (encPair encNat (encPair encNat encNat))).injective h
      cases hs
    · have hs := (encSum (encPair (encConcept v) encNat)
        (encPair encNat (encPair encNat encNat))).injective h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hs
      rw [hs.1, hs.2.1, hs.2.2]

/-- Canonical bit-string encoding of an `Ontology L`. -/
def encOntology {L : Language.{0, 0}} (v : Vocabulary L) : Ontology L ↪ List Bool where
  toFun O := encPair (encList (encABoxAssertion v)) (encList (encGCI v)) (O.abox, O.tbox)
  inj' O₁ O₂ h := by
    have hp := (encPair (encList (encABoxAssertion v)) (encList (encGCI v))).injective h
    exact Ontology.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- Canonical bit-string encoding of a `PredAssertion L`. -/
def encPredAssertion {L : Language.{0, 0}} (v : Vocabulary L) : PredAssertion L ↪ List Bool where
  toFun p :=
    encPair encNat (encPair (encList encNat) (encList encNat))
      (v.index ⟨p.arity, p.pred⟩, (List.ofFn p.feats, List.ofFn p.inds))
  inj' p₁ p₂ h := by
    have hp := (encPair encNat (encPair (encList encNat) (encList encNat))).injective h
    rw [Prod.mk.injEq, Prod.mk.injEq] at hp
    obtain ⟨hidx, hf, hi⟩ := hp
    have hsym : (⟨p₁.arity, p₁.pred⟩ : Σ n, L.Relations n) = ⟨p₂.arity, p₂.pred⟩ :=
      v.symbol.symm.injective (Fin.ext hidx)
    rcases p₁ with ⟨k₁, P₁, f₁, i₁⟩
    rcases p₂ with ⟨k₂, P₂, f₂, i₂⟩
    cases hsym
    simp only [PredAssertion.mk.injEq, heq_eq_eq, true_and]
    constructor <;> funext j
    · have hl := congrArg (fun l => l[j.val]?) hf
      simpa only [List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.some.injEq] using hl
    · have hl := congrArg (fun l => l[j.val]?) hi
      simpa only [List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.some.injEq] using hl

/-- Canonical bit-string encoding of a `PredOntology L`. -/
def encPredOntology {L : Language.{0, 0}} (v : Vocabulary L) : PredOntology L ↪ List Bool where
  toFun O := encPair (encOntology v) (encList (encPredAssertion v)) (O.base, O.preds)
  inj' O₁ O₂ h := by
    have hp := (encPair (encOntology v) (encList (encPredAssertion v))).injective h
    exact PredOntology.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- Canonical bit-string encoding of a `FeatAssertion D` given `encD : D ↪ List Bool`. -/
def encFeatAssertion {D : Type*} (encD : D ↪ List Bool) : FeatAssertion D ↪ List Bool where
  toFun fa := encPair encNat (encPair encNat encD) (fa.feat, (fa.ind, fa.val))
  inj' f₁ f₂ h := by
    have hp := (encPair encNat (encPair encNat encD)).injective h
    rw [Prod.mk.injEq, Prod.mk.injEq] at hp
    exact FeatAssertion.ext hp.1 hp.2.1 hp.2.2

/-- Canonical bit-string encoding of a `FeatOntology L D`. -/
def encFeatOntology {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*} (encD : D ↪ List Bool) :
    FeatOntology L D ↪ List Bool where
  toFun O := encPair (encOntology v) (encList (encFeatAssertion encD)) (O.base, O.feats)
  inj' O₁ O₂ h := by
    have hp := (encPair (encOntology v) (encList (encFeatAssertion encD))).injective h
    exact FeatOntology.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- Token for RPN serialization of `SingConcept L D`. -/
abbrev SingConceptToken (D : Type*) : Type _ :=
  ConceptToken ⊕ (Bool × FeaturePath × D)

/-- Canonical bit-string encoding of `SingConceptToken D`. -/
def encSingConceptToken {D : Type*} (encD : D ↪ List Bool) : SingConceptToken D ↪ List Bool :=
  encSum encConceptToken (encPair encBool (encPair encFeaturePath encD))

/-- Serialize a `SingConcept L D` into reverse Polish notation. -/
def SingConcept.toRPN {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*} :
    SingConcept L D → List (SingConceptToken D)
  | .top => [.inl .top]
  | .atom A => [.inl (.atom A)]
  | .neg C => C.toRPN v ++ [.inl .neg]
  | .and C₁ C₂ => C₁.toRPN v ++ C₂.toRPN v ++ [.inl .and]
  | .or C₁ C₂ => C₁.toRPN v ++ C₂.toRPN v ++ [.inl .or]
  | .existsRole r C => C.toRPN v ++ [.inl (.existsRole r)]
  | .forallRole r C => C.toRPN v ++ [.inl (.forallRole r)]
  | .existsCD k P ps => [.inl (.existsCD (v.index ⟨k, P⟩) (List.ofFn ps))]
  | .forallCD k P ps => [.inl (.forallCD (v.index ⟨k, P⟩) (List.ofFn ps))]
  | .existsSing p c => [.inr (false, (p, c))]
  | .forallSing p c => [.inr (true, (p, c))]

private theorem rev_singToRPN_prefix_inj {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*} :
    ∀ (C₁ C₂ : SingConcept L D) (r₁ r₂ : List (SingConceptToken D)),
      (C₁.toRPN v).reverse ++ r₁ = (C₂.toRPN v).reverse ++ r₂ → C₁ = C₂ ∧ r₁ = r₂ := by
  intro C₁
  induction C₁ with
  | top =>
    intro C₂ r₁ r₂ h
    cases C₂ <;> simp only [SingConcept.toRPN, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
      Sum.inl.injEq, reduceCtorEq, false_and, true_and] at h
    exact ⟨rfl, h⟩
  | atom A =>
    intro C₂ r₁ r₂ h
    cases C₂ <;> simp only [SingConcept.toRPN, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
      Sum.inl.injEq, ConceptToken.atom.injEq, reduceCtorEq, false_and] at h
    exact ⟨congrArg SingConcept.atom h.1, h.2⟩
  | neg C ih =>
    intro C₂ r₁ r₂ h
    cases C₂ <;> simp only [SingConcept.toRPN, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
      Sum.inl.injEq, reduceCtorEq, false_and, true_and] at h
    obtain ⟨hC, hr⟩ := ih _ _ _ h
    exact ⟨congrArg SingConcept.neg hC, hr⟩
  | and C₁ C₂ ih₁ ih₂ =>
    intro C' r₁ r₂ h
    cases C' <;> simp only [SingConcept.toRPN, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
      Sum.inl.injEq, reduceCtorEq, false_and, true_and] at h
    obtain ⟨h₂, hmid⟩ := ih₂ _ _ _ h
    obtain ⟨h₁, hr⟩ := ih₁ _ _ _ hmid
    exact ⟨by rw [h₁, h₂], hr⟩
  | or C₁ C₂ ih₁ ih₂ =>
    intro C' r₁ r₂ h
    cases C' <;> simp only [SingConcept.toRPN, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
      Sum.inl.injEq, reduceCtorEq, false_and, true_and] at h
    obtain ⟨h₂, hmid⟩ := ih₂ _ _ _ h
    obtain ⟨h₁, hr⟩ := ih₁ _ _ _ hmid
    exact ⟨by rw [h₁, h₂], hr⟩
  | existsRole r C ih =>
    intro C' r₁ r₂ h
    cases C' <;> simp only [SingConcept.toRPN, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
      Sum.inl.injEq, ConceptToken.existsRole.injEq, reduceCtorEq, false_and] at h
    obtain ⟨hrEq, hrest⟩ := h
    obtain ⟨hC, hrem⟩ := ih _ _ _ hrest
    exact ⟨by rw [hrEq, hC], hrem⟩
  | forallRole r C ih =>
    intro C' r₁ r₂ h
    cases C' <;> simp only [SingConcept.toRPN, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
      Sum.inl.injEq, ConceptToken.forallRole.injEq, reduceCtorEq, false_and] at h
    obtain ⟨hrEq, hrest⟩ := h
    obtain ⟨hC, hrem⟩ := ih _ _ _ hrest
    exact ⟨by rw [hrEq, hC], hrem⟩
  | existsCD k P ps =>
    intro C' r₁ r₂ h
    cases C' <;> simp only [SingConcept.toRPN, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
      Sum.inl.injEq, ConceptToken.existsCD.injEq, reduceCtorEq, false_and] at h
    rename_i k' P' ps'
    obtain ⟨⟨hidx, hps⟩, hrem⟩ := h
    have hsym : (⟨k, P⟩ : Σ n, L.Relations n) = ⟨k', P'⟩ :=
      v.symbol.symm.injective (Fin.ext hidx)
    cases hsym
    have hfun : ps = ps' := by
      funext i
      have hl := congrArg (fun l => l[i.val]?) hps
      simpa only [List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.some.injEq] using hl
    exact ⟨by rw [hfun], hrem⟩
  | forallCD k P ps =>
    intro C' r₁ r₂ h
    cases C' <;> simp only [SingConcept.toRPN, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
      Sum.inl.injEq, ConceptToken.forallCD.injEq, reduceCtorEq, false_and] at h
    rename_i k' P' ps'
    obtain ⟨⟨hidx, hps⟩, hrem⟩ := h
    have hsym : (⟨k, P⟩ : Σ n, L.Relations n) = ⟨k', P'⟩ :=
      v.symbol.symm.injective (Fin.ext hidx)
    cases hsym
    have hfun : ps = ps' := by
      funext i
      have hl := congrArg (fun l => l[i.val]?) hps
      simpa only [List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.some.injEq] using hl
    exact ⟨by rw [hfun], hrem⟩
  | existsSing p c =>
    intro C' r₁ r₂ h
    cases C' <;> simp only [SingConcept.toRPN, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
      Sum.inr.injEq, Prod.mk.injEq, Bool.false_eq_true, reduceCtorEq, false_and, true_and] at h
    exact ⟨by rw [h.1.1, h.1.2], h.2⟩
  | forallSing p c =>
    intro C' r₁ r₂ h
    cases C' <;> simp only [SingConcept.toRPN, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
      Sum.inr.injEq, Prod.mk.injEq, Bool.true_eq_false, reduceCtorEq, false_and, true_and] at h
    exact ⟨by rw [h.1.1, h.1.2], h.2⟩

theorem SingConcept.toRPN_injective {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*} :
    Function.Injective (SingConcept.toRPN v (D := D)) := by
  intro C₁ C₂ h
  have hr : (C₁.toRPN v).reverse ++ [] = (C₂.toRPN v).reverse ++ [] := by simp [h]
  exact (rev_singToRPN_prefix_inj v C₁ C₂ [] [] hr).1

/-- Canonical bit-string encoding of `SingConcept L D`. -/
def encSingConcept {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*} (encD : D ↪ List Bool) :
    SingConcept L D ↪ List Bool where
  toFun C := encList (encSingConceptToken encD) (C.toRPN v)
  inj' _ _ h :=
    SingConcept.toRPN_injective v ((encList (encSingConceptToken encD)).injective h)

/-- Canonical bit-string encoding of `SingGCI L D`. -/
def encSingGCI {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*} (encD : D ↪ List Bool) :
    SingGCI L D ↪ List Bool where
  toFun g := encPair (encSingConcept v encD) (encSingConcept v encD) (g.lhs, g.rhs)
  inj' g₁ g₂ h := by
    have hp := (encPair (encSingConcept v encD) (encSingConcept v encD)).injective h
    exact SingGCI.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- Canonical bit-string encoding of `SingABoxAssertion L D`. -/
def encSingABoxAssertion {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (encD : D ↪ List Bool) : SingABoxAssertion L D ↪ List Bool where
  toFun
    | .concept C a =>
        encSum (encPair (encSingConcept v encD) encNat) (encPair encNat (encPair encNat encNat))
          (.inl (C, a))
    | .role r a b =>
        encSum (encPair (encSingConcept v encD) encNat) (encPair encNat (encPair encNat encNat))
          (.inr (r, (a, b)))
  inj' α₁ α₂ h := by
    cases α₁ <;> cases α₂
    · have hs := (encSum (encPair (encSingConcept v encD) encNat)
        (encPair encNat (encPair encNat encNat))).injective h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hs
      exact congrArg₂ SingABoxAssertion.concept hs.1 hs.2
    · have hs := (encSum (encPair (encSingConcept v encD) encNat)
        (encPair encNat (encPair encNat encNat))).injective h
      cases hs
    · have hs := (encSum (encPair (encSingConcept v encD) encNat)
        (encPair encNat (encPair encNat encNat))).injective h
      cases hs
    · have hs := (encSum (encPair (encSingConcept v encD) encNat)
        (encPair encNat (encPair encNat encNat))).injective h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hs
      rw [hs.1, hs.2.1, hs.2.2]

/-- Canonical bit-string encoding of `SingOntology L D`. -/
def encSingOntology {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*} (encD : D ↪ List Bool) :
    SingOntology L D ↪ List Bool where
  toFun O :=
    encPair (encList (encSingABoxAssertion v encD)) (encList (encSingGCI v encD)) (O.abox, O.tbox)
  inj' O₁ O₂ h := by
    have hp := (encPair (encList (encSingABoxAssertion v encD))
      (encList (encSingGCI v encD))).injective h
    exact SingOntology.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- Canonical bit-string encoding of `k`-tuples of concrete domain values `Fin k → D`. -/
def encTuple {D : Type*} (encD : D ↪ List Bool) (k : ℕ) : (Fin k → D) ↪ List Bool where
  toFun t := encList encD (List.ofFn t)
  inj' t₁ t₂ h := by
    have hl := (encList encD).injective h
    funext i
    have hi := congrArg (fun l => l[i.val]?) hl
    simpa only [List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.some.injEq] using hi

theorem encConceptToken_apply (t : ConceptToken) :
    encConceptToken t =
      encPair (encFinEnum (Fin 9)) (encPair encNat (encList encFeaturePath))
        (t.tag, (t.argNat, t.argPaths)) := by
  rfl

theorem encConcept_apply {L : Language.{0, 0}} (v : Vocabulary L) (C : Concept L) :
    encConcept v C = encList encConceptToken (C.toRPN v) := by
  rfl

theorem encGCI_apply {L : Language.{0, 0}} (v : Vocabulary L) (g : GCI L) :
    encGCI v g = encPair (encConcept v) (encConcept v) (g.lhs, g.rhs) := by
  rfl

theorem encOntology_apply {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    encOntology v O =
      encPair (encList (encABoxAssertion v)) (encList (encGCI v)) (O.abox, O.tbox) := by
  rfl

theorem encPredOntology_apply {L : Language.{0, 0}} (v : Vocabulary L) (O : PredOntology L) :
    encPredOntology v O =
      encPair (encOntology v) (encList (encPredAssertion v)) (O.base, O.preds) := by
  rfl

theorem encFeatOntology_apply {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (encD : D ↪ List Bool) (O : FeatOntology L D) :
    encFeatOntology v encD O =
      encPair (encOntology v) (encList (encFeatAssertion encD)) (O.base, O.feats) := by
  rfl

theorem encSingOntology_apply {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (encD : D ↪ List Bool) (O : SingOntology L D) :
    encSingOntology v encD O =
      encPair (encList (encSingABoxAssertion v encD)) (encList (encSingGCI v encD))
        (O.abox, O.tbox) := by
  rfl

theorem encTuple_apply {D : Type*} (encD : D ↪ List Bool) {k : ℕ} (t : Fin k → D) :
    encTuple encD k t = encList encD (List.ofFn t) := by
  rfl

theorem encABoxAssertion_concept {L : Language.{0, 0}} (v : Vocabulary L) (C : Concept L) (a : ℕ) :
    encABoxAssertion v (.concept C a) =
      encSum (encPair (encConcept v) encNat) (encPair encNat (encPair encNat encNat))
        (.inl (C, a)) := by
  rfl

theorem encABoxAssertion_role {L : Language.{0, 0}} (v : Vocabulary L) (r a b : ℕ) :
    encABoxAssertion v (.role r a b) =
      encSum (encPair (encConcept v) encNat) (encPair encNat (encPair encNat encNat))
        (.inr (r, (a, b))) := by
  rfl

theorem encPredAssertion_apply {L : Language.{0, 0}} (v : Vocabulary L) (p : PredAssertion L) :
    encPredAssertion v p =
      encPair encNat (encPair (encList encNat) (encList encNat))
        (v.index ⟨p.arity, p.pred⟩, (List.ofFn p.feats, List.ofFn p.inds)) := by
  rfl

theorem encFeatAssertion_apply {D : Type*} (encD : D ↪ List Bool) (fa : FeatAssertion D) :
    encFeatAssertion encD fa =
      encPair encNat (encPair encNat encD) (fa.feat, (fa.ind, fa.val)) := by
  rfl

theorem encSingConceptToken_apply {D : Type*} (encD : D ↪ List Bool) (t : SingConceptToken D) :
    encSingConceptToken encD t =
      encSum encConceptToken (encPair encBool (encPair encFeaturePath encD)) t := by
  rfl

theorem encSingConcept_apply {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (encD : D ↪ List Bool) (C : SingConcept L D) :
    encSingConcept v encD C = encList (encSingConceptToken encD) (C.toRPN v) := by
  rfl

theorem encSingGCI_apply {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (encD : D ↪ List Bool) (g : SingGCI L D) :
    encSingGCI v encD g =
      encPair (encSingConcept v encD) (encSingConcept v encD) (g.lhs, g.rhs) := by
  rfl

theorem encSingABoxAssertion_concept {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (encD : D ↪ List Bool) (C : SingConcept L D) (a : ℕ) :
    encSingABoxAssertion v encD (.concept C a) =
      encSum (encPair (encSingConcept v encD) encNat) (encPair encNat (encPair encNat encNat))
        (.inl (C, a)) := by
  rfl

theorem encSingABoxAssertion_role {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (encD : D ↪ List Bool) (r a b : ℕ) :
    encSingABoxAssertion v encD (.role r a b) =
      encSum (encPair (encSingConcept v encD) encNat) (encPair encNat (encPair encNat encNat))
        (.inr (r, (a, b))) := by
  rfl

@[simp]
theorem ConceptToken.tag_top : ConceptToken.top.tag = 0 := by rfl
@[simp]
theorem ConceptToken.tag_atom (A : ℕ) : (ConceptToken.atom A).tag = 1 := by rfl
@[simp]
theorem ConceptToken.tag_neg : ConceptToken.neg.tag = 2 := by rfl
@[simp]
theorem ConceptToken.tag_and : ConceptToken.and.tag = 3 := by rfl
@[simp]
theorem ConceptToken.tag_or : ConceptToken.or.tag = 4 := by rfl
@[simp]
theorem ConceptToken.tag_existsRole (r : ℕ) : (ConceptToken.existsRole r).tag = 5 := by rfl
@[simp]
theorem ConceptToken.tag_forallRole (r : ℕ) : (ConceptToken.forallRole r).tag = 6 := by rfl
@[simp]
theorem ConceptToken.tag_existsCD (p : ℕ) (ps : List FeaturePath) :
    (ConceptToken.existsCD p ps).tag = 7 := by rfl
@[simp]
theorem ConceptToken.tag_forallCD (p : ℕ) (ps : List FeaturePath) :
    (ConceptToken.forallCD p ps).tag = 8 := by rfl

@[simp]
theorem ConceptToken.argNat_top : ConceptToken.top.argNat = 0 := by rfl
@[simp]
theorem ConceptToken.argNat_atom (A : ℕ) : (ConceptToken.atom A).argNat = A := by rfl
@[simp]
theorem ConceptToken.argNat_neg : ConceptToken.neg.argNat = 0 := by rfl
@[simp]
theorem ConceptToken.argNat_and : ConceptToken.and.argNat = 0 := by rfl
@[simp]
theorem ConceptToken.argNat_or : ConceptToken.or.argNat = 0 := by rfl
@[simp]
theorem ConceptToken.argNat_existsRole (r : ℕ) : (ConceptToken.existsRole r).argNat = r := by rfl
@[simp]
theorem ConceptToken.argNat_forallRole (r : ℕ) : (ConceptToken.forallRole r).argNat = r := by rfl
@[simp]
theorem ConceptToken.argNat_existsCD (p : ℕ) (ps : List FeaturePath) :
    (ConceptToken.existsCD p ps).argNat = p := by rfl
@[simp]
theorem ConceptToken.argNat_forallCD (p : ℕ) (ps : List FeaturePath) :
    (ConceptToken.forallCD p ps).argNat = p := by rfl

@[simp]
theorem ConceptToken.argPaths_top : ConceptToken.top.argPaths = [] := by rfl
@[simp]
theorem ConceptToken.argPaths_atom (A : ℕ) : (ConceptToken.atom A).argPaths = [] := by rfl
@[simp]
theorem ConceptToken.argPaths_neg : ConceptToken.neg.argPaths = [] := by rfl
@[simp]
theorem ConceptToken.argPaths_and : ConceptToken.and.argPaths = [] := by rfl
@[simp]
theorem ConceptToken.argPaths_or : ConceptToken.or.argPaths = [] := by rfl
@[simp]
theorem ConceptToken.argPaths_existsRole (r : ℕ) :
    (ConceptToken.existsRole r).argPaths = [] := by rfl
@[simp]
theorem ConceptToken.argPaths_forallRole (r : ℕ) :
    (ConceptToken.forallRole r).argPaths = [] := by rfl
@[simp]
theorem ConceptToken.argPaths_existsCD (p : ℕ) (ps : List FeaturePath) :
    (ConceptToken.existsCD p ps).argPaths = ps := by rfl
@[simp]
theorem ConceptToken.argPaths_forallCD (p : ℕ) (ps : List FeaturePath) :
    (ConceptToken.forallCD p ps).argPaths = ps := by rfl

@[simp]
theorem Concept.toRPN_top {L : Language.{0, 0}} (v : Vocabulary L) :
    (Concept.top : Concept L).toRPN v = [.top] := by rfl

@[simp]
theorem Concept.toRPN_atom {L : Language.{0, 0}} (v : Vocabulary L) (A : ℕ) :
    (Concept.atom A : Concept L).toRPN v = [.atom A] := by rfl

@[simp]
theorem Concept.toRPN_neg {L : Language.{0, 0}} (v : Vocabulary L) (C : Concept L) :
    (Concept.neg C).toRPN v = C.toRPN v ++ [.neg] := by rfl

@[simp]
theorem Concept.toRPN_and {L : Language.{0, 0}} (v : Vocabulary L) (C₁ C₂ : Concept L) :
    (Concept.and C₁ C₂).toRPN v = C₁.toRPN v ++ C₂.toRPN v ++ [.and] := by rfl

@[simp]
theorem Concept.toRPN_or {L : Language.{0, 0}} (v : Vocabulary L) (C₁ C₂ : Concept L) :
    (Concept.or C₁ C₂).toRPN v = C₁.toRPN v ++ C₂.toRPN v ++ [.or] := by rfl

@[simp]
theorem Concept.toRPN_existsRole {L : Language.{0, 0}} (v : Vocabulary L) (r : ℕ)
    (C : Concept L) :
    (Concept.existsRole r C).toRPN v = C.toRPN v ++ [.existsRole r] := by rfl

@[simp]
theorem Concept.toRPN_forallRole {L : Language.{0, 0}} (v : Vocabulary L) (r : ℕ)
    (C : Concept L) :
    (Concept.forallRole r C).toRPN v = C.toRPN v ++ [.forallRole r] := by rfl

@[simp]
theorem Concept.toRPN_existsCD {L : Language.{0, 0}} (v : Vocabulary L) {k : ℕ}
    (P : L.Relations k) (ps : Fin k → FeaturePath) :
    (Concept.existsCD k P ps).toRPN v = [.existsCD (v.index ⟨k, P⟩) (List.ofFn ps)] := by rfl

@[simp]
theorem Concept.toRPN_forallCD {L : Language.{0, 0}} (v : Vocabulary L) {k : ℕ}
    (P : L.Relations k) (ps : Fin k → FeaturePath) :
    (Concept.forallCD k P ps).toRPN v = [.forallCD (v.index ⟨k, P⟩) (List.ofFn ps)] := by rfl

@[simp]
theorem SingConcept.toRPN_top {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*} :
    (SingConcept.top : SingConcept L D).toRPN v = [.inl .top] := by rfl

@[simp]
theorem SingConcept.toRPN_atom {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*} (A : ℕ) :
    (SingConcept.atom A : SingConcept L D).toRPN v = [.inl (.atom A)] := by rfl

@[simp]
theorem SingConcept.toRPN_neg {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (C : SingConcept L D) :
    (SingConcept.neg C).toRPN v = C.toRPN v ++ [.inl .neg] := by rfl

@[simp]
theorem SingConcept.toRPN_and {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (C₁ C₂ : SingConcept L D) :
    (SingConcept.and C₁ C₂).toRPN v = C₁.toRPN v ++ C₂.toRPN v ++ [.inl .and] := by rfl

@[simp]
theorem SingConcept.toRPN_or {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (C₁ C₂ : SingConcept L D) :
    (SingConcept.or C₁ C₂).toRPN v = C₁.toRPN v ++ C₂.toRPN v ++ [.inl .or] := by rfl

@[simp]
theorem SingConcept.toRPN_existsRole {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*} (r : ℕ)
    (C : SingConcept L D) :
    (SingConcept.existsRole r C).toRPN v = C.toRPN v ++ [.inl (.existsRole r)] := by rfl

@[simp]
theorem SingConcept.toRPN_forallRole {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*} (r : ℕ)
    (C : SingConcept L D) :
    (SingConcept.forallRole r C).toRPN v = C.toRPN v ++ [.inl (.forallRole r)] := by rfl

@[simp]
theorem SingConcept.toRPN_existsCD {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*} {k : ℕ}
    (P : L.Relations k) (ps : Fin k → FeaturePath) :
    (SingConcept.existsCD k P ps : SingConcept L D).toRPN v =
      [.inl (.existsCD (v.index ⟨k, P⟩) (List.ofFn ps))] := by rfl

@[simp]
theorem SingConcept.toRPN_forallCD {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*} {k : ℕ}
    (P : L.Relations k) (ps : Fin k → FeaturePath) :
    (SingConcept.forallCD k P ps : SingConcept L D).toRPN v =
      [.inl (.forallCD (v.index ⟨k, P⟩) (List.ofFn ps))] := by rfl

@[simp]
theorem SingConcept.toRPN_existsSing {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (p : FeaturePath) (c : D) :
    (SingConcept.existsSing p c : SingConcept L D).toRPN v = [.inr (false, (p, c))] := by rfl

@[simp]
theorem SingConcept.toRPN_forallSing {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (p : FeaturePath) (c : D) :
    (SingConcept.forallSing p c : SingConcept L D).toRPN v = [.inr (true, (p, c))] := by rfl

end Papers.arxiv_2405_19096
