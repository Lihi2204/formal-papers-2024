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

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Polynomial-Time Syntax Constructors for $\mathcal{ALC}(\mathfrak{D})$

This module provides polynomial-time computability certificates for constructing
$\mathcal{ALC}(\mathfrak{D})$ feature paths, concepts, GCIs, ABox assertions, ontologies, and
Section 4 predicate/feature assertions under their canonical bit-string encodings.

## Main results

* `computableInPolyTime_featurePath_feat`, `computableInPolyTime_featurePath_roleFeat`:
  polynomial-time constructors for `FeaturePath`.
* `computableInPolyTime_concept_atom`, `computableInPolyTime_concept_neg`,
  `computableInPolyTime_concept_and`, `computableInPolyTime_concept_or`,
  `computableInPolyTime_concept_existsRole`, `computableInPolyTime_concept_forallRole`,
  `computableInPolyTime_concept_existsCD_fixed`, `computableInPolyTime_concept_forallCD_fixed`:
  polynomial-time constructors for `Concept L`.
* `computableInPolyTime_gci_mk`, `computableInPolyTime_aboxConcept_mk`,
  `computableInPolyTime_aboxRole_mk`, `computableInPolyTime_ontology_mk`:
  polynomial-time constructors for `GCI L`, `ABoxAssertion L`, and `Ontology L`.
* `computableInPolyTime_predAssertion_mk`, `computableInPolyTime_predOntology_mk`,
  `computableInPolyTime_featAssertion_mk`, `computableInPolyTime_featOntology_mk`:
  polynomial-time constructors for Section 4 predicate and feature ontologies.
-/

open FirstOrder FirstOrder.Language Cslib.Logic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

public section

namespace Papers.arxiv_2405_19096

/-- Constructing `FeaturePath.feat f` is polynomial-time. -/
theorem computableInPolyTime_featurePath_feat :
    ComputableInPolyTime FeaturePath.feat encNat encFeaturePath :=
  (sumInl encNat (encPair encNat encNat)).of_enc_eq fun f => by
    rw [encFeaturePath_apply, featurePathEquiv_feat]

/-- Constructing `FeaturePath.roleFeat r f` is polynomial-time. -/
theorem computableInPolyTime_featurePath_roleFeat :
    ComputableInPolyTime (fun p : ℕ × ℕ => FeaturePath.roleFeat p.1 p.2)
      (encPair encNat encNat) encFeaturePath :=
  (sumInr encNat (encPair encNat encNat)).of_enc_eq fun p => by
    rw [encFeaturePath_apply, featurePathEquiv_roleFeat]

private theorem computableInPolyTime_mkToken_atom :
    ComputableInPolyTime (fun A : ℕ => ConceptToken.atom A) encNat encConceptToken := by
  have h : ComputableInPolyTime (fun A : ℕ => ((1 : Fin 9), (A, ([] : List FeaturePath))))
      encNat (encPair (encFinEnum (Fin 9)) (encPair encNat (encList encFeaturePath))) :=
    (const (1 : Fin 9)).prod (id'.prod (const []))
  exact h.of_enc_eq fun A => by rw [encConceptToken_apply]; simp

private theorem computableInPolyTime_mkToken_existsRole :
    ComputableInPolyTime (fun r : ℕ => ConceptToken.existsRole r) encNat encConceptToken := by
  have h : ComputableInPolyTime (fun r : ℕ => ((5 : Fin 9), (r, ([] : List FeaturePath))))
      encNat (encPair (encFinEnum (Fin 9)) (encPair encNat (encList encFeaturePath))) :=
    (const (5 : Fin 9)).prod (id'.prod (const []))
  exact h.of_enc_eq fun r => by rw [encConceptToken_apply]; simp

private theorem computableInPolyTime_mkToken_forallRole :
    ComputableInPolyTime (fun r : ℕ => ConceptToken.forallRole r) encNat encConceptToken := by
  have h : ComputableInPolyTime (fun r : ℕ => ((6 : Fin 9), (r, ([] : List FeaturePath))))
      encNat (encPair (encFinEnum (Fin 9)) (encPair encNat (encList encFeaturePath))) :=
    (const (6 : Fin 9)).prod (id'.prod (const []))
  exact h.of_enc_eq fun r => by rw [encConceptToken_apply]; simp

/-- Constructing `ConceptToken.existsCD p ps` is polynomial-time. -/
theorem computableInPolyTime_mkToken_existsCD :
    ComputableInPolyTime (fun q : ℕ × List FeaturePath => ConceptToken.existsCD q.1 q.2)
      (encPair encNat (encList encFeaturePath)) encConceptToken := by
  have h : ComputableInPolyTime
      (fun q : ℕ × List FeaturePath => ((7 : Fin 9), (q.1, q.2)))
      (encPair encNat (encList encFeaturePath))
      (encPair (encFinEnum (Fin 9)) (encPair encNat (encList encFeaturePath))) :=
    (const (7 : Fin 9)).prod id'
  exact h.of_enc_eq fun q => by rw [encConceptToken_apply]; simp

/-- Constructing `ConceptToken.forallCD p ps` is polynomial-time. -/
theorem computableInPolyTime_mkToken_forallCD :
    ComputableInPolyTime (fun q : ℕ × List FeaturePath => ConceptToken.forallCD q.1 q.2)
      (encPair encNat (encList encFeaturePath)) encConceptToken := by
  have h : ComputableInPolyTime
      (fun q : ℕ × List FeaturePath => ((8 : Fin 9), (q.1, q.2)))
      (encPair encNat (encList encFeaturePath))
      (encPair (encFinEnum (Fin 9)) (encPair encNat (encList encFeaturePath))) :=
    (const (8 : Fin 9)).prod id'
  exact h.of_enc_eq fun q => by rw [encConceptToken_apply]; simp

/-- Constructing an atomic concept `Concept.atom A` is polynomial-time. -/
theorem computableInPolyTime_concept_atom {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (Concept.atom (L := L)) encNat (encConcept v) := by
  have h : ComputableInPolyTime (fun A : ℕ => [ConceptToken.atom A])
      encNat (encList encConceptToken) :=
    (ComputableInPolyTime.cons encConceptToken).comp
      (computableInPolyTime_mkToken_atom.prod (const []))
  exact h.of_enc_eq fun A => by rw [encConcept_apply]; simp

/-- Constructing `Concept.neg C` is polynomial-time. -/
theorem computableInPolyTime_concept_neg {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (Concept.neg (L := L)) (encConcept v) (encConcept v) := by
  have h : ComputableInPolyTime (fun C : Concept L => C.toRPN v ++ [.neg])
      (encConcept v) (encList encConceptToken) :=
    (listAppend encConceptToken).comp
      ((computableInPolyTime_conceptToRPN v).prod
        (const ([ConceptToken.neg] : List ConceptToken)))
  exact h.of_enc_eq fun C => by rw [encConcept_apply]; simp

/-- Constructing `Concept.and C₁ C₂` is polynomial-time. -/
theorem computableInPolyTime_concept_and {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun p : Concept L × Concept L => Concept.and p.1 p.2)
      (encPair (encConcept v) (encConcept v)) (encConcept v) := by
  have h1 := (computableInPolyTime_conceptToRPN v).comp (fst (encConcept v) (encConcept v))
  have h2 := (computableInPolyTime_conceptToRPN v).comp (snd (encConcept v) (encConcept v))
  have h : ComputableInPolyTime
      (fun p : Concept L × Concept L => p.1.toRPN v ++ p.2.toRPN v ++ [.and])
      (encPair (encConcept v) (encConcept v)) (encList encConceptToken) :=
    (listAppend encConceptToken).comp
      (((listAppend encConceptToken).comp (h1.prod h2)).prod
        (const ([ConceptToken.and] : List ConceptToken)))
  exact h.of_enc_eq fun p => by rw [encConcept_apply]; simp

/-- Constructing `Concept.or C₁ C₂` is polynomial-time. -/
theorem computableInPolyTime_concept_or {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun p : Concept L × Concept L => Concept.or p.1 p.2)
      (encPair (encConcept v) (encConcept v)) (encConcept v) := by
  have h1 := (computableInPolyTime_conceptToRPN v).comp (fst (encConcept v) (encConcept v))
  have h2 := (computableInPolyTime_conceptToRPN v).comp (snd (encConcept v) (encConcept v))
  have h : ComputableInPolyTime
      (fun p : Concept L × Concept L => p.1.toRPN v ++ p.2.toRPN v ++ [.or])
      (encPair (encConcept v) (encConcept v)) (encList encConceptToken) :=
    (listAppend encConceptToken).comp
      (((listAppend encConceptToken).comp (h1.prod h2)).prod
        (const ([ConceptToken.or] : List ConceptToken)))
  exact h.of_enc_eq fun p => by rw [encConcept_apply]; simp

/-- Constructing `Concept.existsRole r C` is polynomial-time. -/
theorem computableInPolyTime_concept_existsRole {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun p : ℕ × Concept L => Concept.existsRole p.1 p.2)
      (encPair encNat (encConcept v)) (encConcept v) := by
  have hr := (ComputableInPolyTime.cons encConceptToken).comp
    ((computableInPolyTime_mkToken_existsRole.comp (fst encNat (encConcept v))).prod (const []))
  have hC := (computableInPolyTime_conceptToRPN v).comp (snd encNat (encConcept v))
  have h : ComputableInPolyTime (fun p : ℕ × Concept L => p.2.toRPN v ++ [.existsRole p.1])
      (encPair encNat (encConcept v)) (encList encConceptToken) :=
    (listAppend encConceptToken).comp (hC.prod hr)
  exact h.of_enc_eq fun p => by rw [encConcept_apply]; simp

/-- Constructing `Concept.forallRole r C` is polynomial-time. -/
theorem computableInPolyTime_concept_forallRole {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun p : ℕ × Concept L => Concept.forallRole p.1 p.2)
      (encPair encNat (encConcept v)) (encConcept v) := by
  have hr := (ComputableInPolyTime.cons encConceptToken).comp
    ((computableInPolyTime_mkToken_forallRole.comp (fst encNat (encConcept v))).prod (const []))
  have hC := (computableInPolyTime_conceptToRPN v).comp (snd encNat (encConcept v))
  have h : ComputableInPolyTime (fun p : ℕ × Concept L => p.2.toRPN v ++ [.forallRole p.1])
      (encPair encNat (encConcept v)) (encList encConceptToken) :=
    (listAppend encConceptToken).comp (hC.prod hr)
  exact h.of_enc_eq fun p => by rw [encConcept_apply]; simp

/-- Constructing `Concept.existsCD k P ps` for a fixed predicate `P` given the path list
`List.ofFn ps` is polynomial-time. -/
theorem computableInPolyTime_concept_existsCD_fixed {L : Language.{0, 0}} (v : Vocabulary L)
    {k : ℕ} (P : L.Relations k) {α : Type} {encA : α ↪ List Bool}
    {ps : α → Fin k → FeaturePath}
    (hps : ComputableInPolyTime (fun a => List.ofFn (ps a)) encA (encList encFeaturePath)) :
    ComputableInPolyTime (fun a => Concept.existsCD k P (ps a)) encA (encConcept v) := by
  have htok : ComputableInPolyTime
      (fun a => [ConceptToken.existsCD (v.index ⟨k, P⟩) (List.ofFn (ps a))])
      encA (encList encConceptToken) :=
    (ComputableInPolyTime.cons encConceptToken).comp
      ((computableInPolyTime_mkToken_existsCD.comp
        ((const (v.index ⟨k, P⟩)).prod hps)).prod (const []))
  exact htok.of_enc_eq fun a => by rw [encConcept_apply]; simp

/-- Constructing `Concept.forallCD k P ps` for a fixed predicate `P` given the path list
`List.ofFn ps` is polynomial-time. -/
theorem computableInPolyTime_concept_forallCD_fixed {L : Language.{0, 0}} (v : Vocabulary L)
    {k : ℕ} (P : L.Relations k) {α : Type} {encA : α ↪ List Bool}
    {ps : α → Fin k → FeaturePath}
    (hps : ComputableInPolyTime (fun a => List.ofFn (ps a)) encA (encList encFeaturePath)) :
    ComputableInPolyTime (fun a => Concept.forallCD k P (ps a)) encA (encConcept v) := by
  have htok : ComputableInPolyTime
      (fun a => [ConceptToken.forallCD (v.index ⟨k, P⟩) (List.ofFn (ps a))])
      encA (encList encConceptToken) :=
    (ComputableInPolyTime.cons encConceptToken).comp
      ((computableInPolyTime_mkToken_forallCD.comp
        ((const (v.index ⟨k, P⟩)).prod hps)).prod (const []))
  exact htok.of_enc_eq fun a => by rw [encConcept_apply]; simp

/-- Constructing `GCI.mk C D` is polynomial-time. -/
theorem computableInPolyTime_gci_mk {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun p : Concept L × Concept L => GCI.mk p.1 p.2)
      (encPair (encConcept v) (encConcept v)) (encGCI v) :=
  id'.of_enc_eq fun p => by rw [encGCI_apply]

/-- Constructing `ABoxAssertion.concept C a` is polynomial-time. -/
theorem computableInPolyTime_aboxConcept_mk {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun p : Concept L × ℕ => ABoxAssertion.concept p.1 p.2)
      (encPair (encConcept v) encNat) (encABoxAssertion v) :=
  (sumInl (encPair (encConcept v) encNat) (encPair encNat (encPair encNat encNat))).of_enc_eq
    fun p => by rw [encABoxAssertion_concept]

/-- Constructing `ABoxAssertion.role r a b` is polynomial-time. -/
theorem computableInPolyTime_aboxRole_mk {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => ABoxAssertion.role (L := L) p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encNat)) (encABoxAssertion v) :=
  (sumInr (encPair (encConcept v) encNat) (encPair encNat (encPair encNat encNat))).of_enc_eq
    fun p => by rw [encABoxAssertion_role]

/-- Constructing `Ontology.mk abox tbox` is polynomial-time. -/
theorem computableInPolyTime_ontology_mk {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun p : List (ABoxAssertion L) × List (GCI L) => Ontology.mk p.1 p.2)
      (encPair (encList (encABoxAssertion v)) (encList (encGCI v))) (encOntology v) :=
  id'.of_enc_eq fun p => by rw [encOntology_apply]

/-- Constructing `PredOntology.mk base preds` is polynomial-time. -/
theorem computableInPolyTime_predOntology_mk {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun p : Ontology L × List (PredAssertion L) => PredOntology.mk p.1 p.2)
      (encPair (encOntology v) (encList (encPredAssertion v))) (encPredOntology v) :=
  id'.of_enc_eq fun p => by rw [encPredOntology_apply]

/-- Constructing `FeatAssertion.mk f a c` is polynomial-time. -/
theorem computableInPolyTime_featAssertion_mk {D : Type*} (encD : D ↪ List Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ × D => FeatAssertion.mk p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encD)) (encFeatAssertion encD) :=
  id'.of_enc_eq fun p => by rw [encFeatAssertion_apply]

/-- Constructing `FeatOntology.mk base feats` is polynomial-time. -/
theorem computableInPolyTime_featOntology_mk {L : Language.{0, 0}} (v : Vocabulary L) {D : Type*}
    (encD : D ↪ List Bool) :
    ComputableInPolyTime (fun p : Ontology L × List (FeatAssertion D) => FeatOntology.mk p.1 p.2)
      (encPair (encOntology v) (encList (encFeatAssertion encD))) (encFeatOntology v encD) :=
  id'.of_enc_eq fun p => by rw [encFeatOntology_apply]

end Papers.arxiv_2405_19096
