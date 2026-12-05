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

public import Papers.arxiv_2405_19096.BitElim
public import Papers.arxiv_2405_19096.ABoxBitElim

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
# Polynomial-Time Certificates for Bit-Vector Type Elimination Subroutines

This module establishes `ComputableInPolyTime` certificates for the ontology table encoding
`encOntTable`, table construction `mkOntTable`, the fixed-arity tuple codec (`decodeTuple`,
`encodeTuple`), constraint-system bit-vector decoding (`csListOfBits`, `varInCSBits`,
`checkCSComplete`, `mergeCSList`), and all bit-vector validators (`checkTypeBits`,
`checkAugLocalBits`, `checkPatchesBits`, `checkSetPatchedBits`, `checkABoxBits`).

## Main definitions

* `encOntTable`: canonical polynomial-time encoding of `OntTable` with unary indices.

## Main results

* `computableInPolyTime_mkOntTable`: constructing `OntTable` from an ontology takes polynomial time.
* `computableInPolyTime_checkAugLocalBits`, `computableInPolyTime_checkPatchesBits`,
  `computableInPolyTime_checkSetPatchedBits`, `computableInPolyTime_checkABoxBits`: polynomial-time
  certificates for the bit-vector validators parameterized by a polynomial-time CSP checker.
-/

open FirstOrder FirstOrder.Language Cslib.Logic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

public section

namespace Papers.arxiv_2405_19096

/-! ### Encoding of `OntTable` and Field Accessors -/

private abbrev OntTableTuple : Type :=
  ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ×
  List (ℕ × ℕ) ×
  List (ℕ × ℕ × ℕ) ×
  List (ℕ × ℕ) ×
  List (ℕ × ℕ × ℕ) ×
  List (ℕ × ℕ × List (Bool × ℕ × ℕ)) ×
  List (ℕ × ℕ) ×
  List (ℕ × ℕ × ℕ)

private def encOntTableTuple : OntTableTuple ↪ List Bool :=
  let encPairU := encPair encUnary encUnary
  let encTripleU := encPair encUnary encPairU
  let encPathSpec := encPair encBool encPairU
  let encCDIdx := encPair encUnary (encPair encUnary (encList encPathSpec))
  encPair encUnary
    (encPair encUnary
      (encPair encUnary
        (encPair encUnary
          (encPair encUnary
            (encPair encUnary
              (encPair (encList encPairU)
                (encPair (encList encTripleU)
                  (encPair (encList encPairU)
                    (encPair (encList encTripleU)
                      (encPair (encList encCDIdx)
                        (encPair (encList encPairU)
                          (encList encTripleU))))))))))))

private def ontTableToTuple (T : OntTable) : OntTableTuple :=
  (T.m, T.nR, T.nF, T.nI, T.n, T.topIdx, T.negPairs, T.andIdxs, T.gciIdxs, T.exIdxs,
    T.cdIdxs, T.aboxConceptIdxs, T.aboxRoleIdxs)

private theorem ontTableToTuple_injective : Function.Injective ontTableToTuple := by
  intro T₁ T₂ h
  cases T₁; cases T₂
  simp only [ontTableToTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- Canonical encoding of `OntTable` with all sizes and index entries in unary (`encUnary`). -/
def encOntTable : OntTable ↪ List Bool where
  toFun T := encOntTableTuple (ontTableToTuple T)
  inj' _ _ h := ontTableToTuple_injective (encOntTableTuple.injective h)

private theorem computableInPolyTime_ontTableToTuple :
    ComputableInPolyTime ontTableToTuple encOntTable encOntTableTuple :=
  of_eq fun _ => rfl

/-- Polynomial-time projection `OntTable.m`. -/
@[fun_prop]
theorem computableInPolyTime_ontTable_m :
    ComputableInPolyTime OntTable.m encOntTable encUnary :=
  (fst _ _).comp computableInPolyTime_ontTableToTuple

/-- Polynomial-time projection `OntTable.nR`. -/
@[fun_prop]
theorem computableInPolyTime_ontTable_nR :
    ComputableInPolyTime OntTable.nR encOntTable encUnary :=
  (fst _ _).comp ((snd _ _).comp computableInPolyTime_ontTableToTuple)

/-- Polynomial-time projection `OntTable.nF`. -/
@[fun_prop]
theorem computableInPolyTime_ontTable_nF :
    ComputableInPolyTime OntTable.nF encOntTable encUnary :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp computableInPolyTime_ontTableToTuple))

/-- Polynomial-time projection `OntTable.nI`. -/
@[fun_prop]
theorem computableInPolyTime_ontTable_nI :
    ComputableInPolyTime OntTable.nI encOntTable encUnary :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    computableInPolyTime_ontTableToTuple)))

/-- Polynomial-time projection `OntTable.n`. -/
@[fun_prop]
theorem computableInPolyTime_ontTable_n :
    ComputableInPolyTime OntTable.n encOntTable encUnary :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    computableInPolyTime_ontTableToTuple))))

/-- Polynomial-time projection `OntTable.topIdx`. -/
@[fun_prop]
theorem computableInPolyTime_ontTable_topIdx :
    ComputableInPolyTime OntTable.topIdx encOntTable encUnary :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    computableInPolyTime_ontTableToTuple)))))

/-- Polynomial-time projection `OntTable.negPairs`. -/
@[fun_prop]
theorem computableInPolyTime_ontTable_negPairs :
    ComputableInPolyTime OntTable.negPairs encOntTable (encList (encPair encUnary encUnary)) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    ((snd _ _).comp computableInPolyTime_ontTableToTuple))))))

/-- Polynomial-time projection `OntTable.andIdxs`. -/
@[fun_prop]
theorem computableInPolyTime_ontTable_andIdxs :
    ComputableInPolyTime OntTable.andIdxs encOntTable
      (encList (encPair encUnary (encPair encUnary encUnary))) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    ((snd _ _).comp ((snd _ _).comp computableInPolyTime_ontTableToTuple)))))))

/-- Polynomial-time projection `OntTable.gciIdxs`. -/
@[fun_prop]
theorem computableInPolyTime_ontTable_gciIdxs :
    ComputableInPolyTime OntTable.gciIdxs encOntTable (encList (encPair encUnary encUnary)) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
      computableInPolyTime_ontTableToTuple))))))))

/-- Polynomial-time projection `OntTable.exIdxs`. -/
@[fun_prop]
theorem computableInPolyTime_ontTable_exIdxs :
    ComputableInPolyTime OntTable.exIdxs encOntTable
      (encList (encPair encUnary (encPair encUnary encUnary))) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
      computableInPolyTime_ontTableToTuple)))))))))

/-- Polynomial-time projection `OntTable.cdIdxs`. -/
@[fun_prop]
theorem computableInPolyTime_ontTable_cdIdxs :
    ComputableInPolyTime OntTable.cdIdxs encOntTable
      (encList (encPair encUnary (encPair encUnary
        (encList (encPair encBool (encPair encUnary encUnary)))))) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
      computableInPolyTime_ontTableToTuple))))))))))

/-- Polynomial-time projection `OntTable.aboxConceptIdxs`. -/
@[fun_prop]
theorem computableInPolyTime_ontTable_aboxConceptIdxs :
    ComputableInPolyTime OntTable.aboxConceptIdxs encOntTable
      (encList (encPair encUnary encUnary)) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
      ((snd _ _).comp computableInPolyTime_ontTableToTuple)))))))))))

/-- Polynomial-time projection `OntTable.aboxRoleIdxs`. -/
@[fun_prop]
theorem computableInPolyTime_ontTable_aboxRoleIdxs :
    ComputableInPolyTime OntTable.aboxRoleIdxs encOntTable
      (encList (encPair encUnary (encPair encUnary encUnary))) :=
  (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
    ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp
      ((snd _ _).comp computableInPolyTime_ontTableToTuple)))))))))))

/-! ### Polynomial-Time Construction of `mkOntTable` -/

private theorem computableInPolyTime_negPairsAux :
    ComputableInPolyTime
      (fun cl : List (List ConceptToken) => cl.zipIdx.flatMap fun p =>
        let idxNeg := idxOfByEq cl (p.1 ++ [.neg])
        if idxNeg < cl.length then [(p.2, idxNeg)] else [])
      (encList (encList encConceptToken)) (encList (encPair encUnary encUnary)) := by
  let encC := encList encConceptToken
  let encPairU := encPair encUnary encUnary
  refine flatMapWithInput (ComputableInPolyTime.zipIdx encC) ?_
  have hcl1 := fst (encList encC) (encPair encC encUnary)
  have hp1 := (fst encC encUnary).comp (snd (encList encC) (encPair encC encUnary))
  have hp2 := (snd encC encUnary).comp (snd (encList encC) (encPair encC encUnary))
  have hsnoc : ComputableInPolyTime
      (fun q : List (List ConceptToken) × (List ConceptToken × ℕ) => q.2.1 ++ [.neg])
      (encPair (encList encC) (encPair encC encUnary)) encC :=
    (listAppend encConceptToken).comp (hp1.prod (const ([ConceptToken.neg] : List ConceptToken)))
  have hidxNeg : ComputableInPolyTime
      (fun q : List (List ConceptToken) × (List ConceptToken × ℕ) =>
        idxOfByEq q.1 (q.2.1 ++ [.neg]))
      (encPair (encList encC) (encPair encC encUnary)) encUnary :=
    (computableInPolyTime_idxOfByEq encC).comp (hcl1.prod hsnoc)
  have hcond : ComputableInPolyTime
      (fun q : List (List ConceptToken) × (List ConceptToken × ℕ) =>
        decide (idxOfByEq q.1 (q.2.1 ++ [.neg]) < q.1.length))
      (encPair (encList encC) (encPair encC encUnary)) encBool :=
    unary_lt.comp (hidxNeg.prod ((length_list encC).comp hcl1))
  have hnil : ComputableInPolyTime
      (fun _ : List (List ConceptToken) × (List ConceptToken × ℕ) => ([] : List (ℕ × ℕ)))
      (encPair (encList encC) (encPair encC encUnary)) (encList encPairU) :=
    const []
  have hsing : ComputableInPolyTime
      (fun q : List (List ConceptToken) × (List ConceptToken × ℕ) =>
        [(q.2.2, idxOfByEq q.1 (q.2.1 ++ [.neg]))])
      (encPair (encList encC) (encPair encC encUnary)) (encList encPairU) :=
    ((ComputableInPolyTime.cons encPairU).comp ((hp2.prod hidxNeg).prod hnil)).of_enc_eq
      fun _ => rfl
  refine (ite' hcond hsing hnil).of_enc_eq fun q => ?_
  by_cases h : idxOfByEq q.1 (q.2.1 ++ [.neg]) < q.1.length
  · simp only [h, decide_true, ↓reduceIte]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem computableInPolyTime_mkOntTable_cdIdxs {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun O => (mkOntTable v O).cdIdxs) (encOntology v)
      (encList (encPair encUnary (encPair encUnary
        (encList (encPair encBool (encPair encUnary encUnary)))))) := by
  let encC := encList encConceptToken
  let encPairU := encPair encUnary encUnary
  let encPathSpec := encPair encBool encPairU
  let encCD := encPair encC (encPair encNat (encList encFeaturePath))
  have hcl := computableInPolyTime_ontClosureRPN v
  have hroles := computableInPolyTime_ontRoles v
  have hfeats := computableInPolyTime_ontFeats v
  have hidxC := computableInPolyTime_idxOfByEq encC
  have hidxN := computableInPolyTime_idxOfByEq encNat
  refine mapWithInput (computableInPolyTime_ontCDEntries v) ?_
  have hcl1 := hcl.comp (fst (encOntology v) encCD)
  have he := snd (encOntology v) encCD
  have h1 := hidxC.comp (hcl1.prod ((fst _ _).comp he))
  have h2 := hidxN.comp ((const ((List.finRange v.count).map Fin.val)).prod
    ((fst _ _).comp ((snd _ _).comp he)))
  have h3 : ComputableInPolyTime
      (fun q : Ontology L × (List ConceptToken × ℕ × List FeaturePath) =>
        q.2.2.2.map fun fp => match fp with
          | .feat f => (false, 0, idxOfByEq (ontFeats v q.1) f)
          | .roleFeat r f =>
            (true, idxOfByEq (ontRoles v q.1) r, idxOfByEq (ontFeats v q.1) f))
      (encPair (encOntology v) encCD) (encList encPathSpec) := by
    refine mapWithInput ((snd _ _).comp ((snd _ _).comp he)) ?_
    have hfp := snd (encPair (encOntology v) encCD) encFeaturePath
    have hO := (fst (encOntology v) encCD).comp (fst (encPair (encOntology v) encCD) encFeaturePath)
    have hisR : ComputableInPolyTime
        (fun x : (Ontology L × (List ConceptToken × ℕ × List FeaturePath)) × FeaturePath =>
          match x.2 with | .feat _ => false | .roleFeat _ _ => true)
        (encPair (encPair (encOntology v) encCD) encFeaturePath) encBool := by
      have hsum : ComputableInPolyTime
          (Sum.elim (fun _ : ℕ => false) (fun _ : ℕ × ℕ => true))
          (encSum encNat (encPair encNat encNat)) encBool :=
        sumElim (const false) (const true)
      refine (hsum.comp (computableInPolyTime_featurePathEquiv.comp hfp)).of_enc_eq fun x => ?_
      rcases x with ⟨_, _ | _⟩ <;> simp
    have hrVal : ComputableInPolyTime
        (fun x : (Ontology L × (List ConceptToken × ℕ × List FeaturePath)) × FeaturePath =>
          match x.2 with | .feat _ => 0 | .roleFeat r _ => r)
        (encPair (encPair (encOntology v) encCD) encFeaturePath) encNat := by
      have hsum : ComputableInPolyTime
          (Sum.elim (fun _ : ℕ => (0 : ℕ)) (fun p : ℕ × ℕ => p.1))
          (encSum encNat (encPair encNat encNat)) encNat :=
        sumElim (const 0) (fst encNat encNat)
      refine (hsum.comp (computableInPolyTime_featurePathEquiv.comp hfp)).of_enc_eq fun x => ?_
      rcases x with ⟨_, _ | _⟩ <;> simp
    have hrIdx : ComputableInPolyTime
        (fun x : (Ontology L × (List ConceptToken × ℕ × List FeaturePath)) × FeaturePath =>
          if (match x.2 with | .feat _ => false | .roleFeat _ _ => true) then
            idxOfByEq (ontRoles v x.1.1) (match x.2 with | .feat _ => 0 | .roleFeat r _ => r)
          else 0)
        (encPair (encPair (encOntology v) encCD) encFeaturePath) encUnary :=
      ite' hisR (hidxN.comp ((hroles.comp hO).prod hrVal)) (const 0)
    have hfIdx : ComputableInPolyTime
        (fun x : (Ontology L × (List ConceptToken × ℕ × List FeaturePath)) × FeaturePath =>
          idxOfByEq (ontFeats v x.1.1) x.2.featName)
        (encPair (encPair (encOntology v) encCD) encFeaturePath) encUnary :=
      hidxN.comp ((hfeats.comp hO).prod (computableInPolyTime_featurePath_featName.comp hfp))
    refine (hisR.prod (hrIdx.prod hfIdx)).of_enc_eq fun x => ?_
    cases x.2 with
    | feat f => simp only [FeaturePath.featName_feat, Bool.false_eq_true, ↓reduceIte]; rfl
    | roleFeat r f => simp only [FeaturePath.featName_roleFeat, ↓reduceIte]; rfl
  exact h1.prod (h2.prod h3)

private theorem computableInPolyTime_mkOntTable_aboxConceptIdxs {L : Language.{0, 0}}
    (v : Vocabulary L) :
    ComputableInPolyTime (fun O => (mkOntTable v O).aboxConceptIdxs)
      (encOntology v) (encList (encPair encUnary encUnary)) := by
  let encC := encList encConceptToken
  let encPairU := encPair encUnary encUnary
  have hcl := computableInPolyTime_ontClosureRPN v
  have hinds := computableInPolyTime_ontInds v
  have hidxC := computableInPolyTime_idxOfByEq encC
  have hidxN := computableInPolyTime_idxOfByEq encNat
  refine flatMapWithInput ((fst _ _).comp (computableInPolyTime_ontologyToPair v)) ?_
  have hO := fst (encOntology v) (encABoxAssertion v)
  have hsum := (computableInPolyTime_aboxAssertionToSum v).comp
    (snd (encOntology v) (encABoxAssertion v))
  have hL : ComputableInPolyTime
      (fun q : Ontology L × (Concept L × ℕ) =>
        [(idxOfByEq (ontClosureRPN v q.1) (q.2.1.toRPN v), idxOfByEq (ontInds q.1) q.2.2)])
      (encPair (encOntology v) (encPair (encConcept v) encNat)) (encList encPairU) := by
    have h1 := hidxC.comp ((hcl.comp (fst (encOntology v) (encPair (encConcept v) encNat))).prod
      ((computableInPolyTime_conceptToRPN v).comp
        ((fst (encConcept v) encNat).comp (snd (encOntology v) (encPair (encConcept v) encNat)))))
    have h2 := hidxN.comp ((hinds.comp (fst (encOntology v) (encPair (encConcept v) encNat))).prod
      ((snd (encConcept v) encNat).comp (snd (encOntology v) (encPair (encConcept v) encNat))))
    exact (ComputableInPolyTime.cons encPairU).comp ((h1.prod h2).prod (const []))
  have hR : ComputableInPolyTime
      (fun _ : Ontology L × (ℕ × ℕ × ℕ) => ([] : List (ℕ × ℕ)))
      (encPair (encOntology v) (encPair encNat (encPair encNat encNat))) (encList encPairU) :=
    const []
  refine ((sumElimSnd
    (left := fun (O : Ontology L) (p : Concept L × ℕ) =>
      [(idxOfByEq (ontClosureRPN v O) (p.1.toRPN v), idxOfByEq (ontInds O) p.2)])
    (right := fun (_ : Ontology L) (_ : ℕ × ℕ × ℕ) => ([] : List (ℕ × ℕ)))
    hL hR).comp (hO.prod hsum)).of_enc_eq fun q => ?_
  rcases q with ⟨O, α⟩
  cases α <;> (simp only [Function.comp_apply, aboxAssertionToSum_concept, aboxAssertionToSum_role,
    Sum.elim_inl, Sum.elim_inr]; rfl)

private theorem computableInPolyTime_mkOntTable_aboxRoleIdxs {L : Language.{0, 0}}
    (v : Vocabulary L) :
    ComputableInPolyTime (fun O => (mkOntTable v O).aboxRoleIdxs)
      (encOntology v) (encList (encPair encUnary (encPair encUnary encUnary))) := by
  let encTripleU := encPair encUnary (encPair encUnary encUnary)
  have hroles := computableInPolyTime_ontRoles v
  have hinds := computableInPolyTime_ontInds v
  have hidxN := computableInPolyTime_idxOfByEq encNat
  refine flatMapWithInput ((fst _ _).comp (computableInPolyTime_ontologyToPair v)) ?_
  have hO := fst (encOntology v) (encABoxAssertion v)
  have hsum := (computableInPolyTime_aboxAssertionToSum v).comp
    (snd (encOntology v) (encABoxAssertion v))
  have hL : ComputableInPolyTime
      (fun _ : Ontology L × (Concept L × ℕ) => ([] : List (ℕ × ℕ × ℕ)))
      (encPair (encOntology v) (encPair (encConcept v) encNat)) (encList encTripleU) :=
    const []
  have hR : ComputableInPolyTime
      (fun q : Ontology L × (ℕ × ℕ × ℕ) =>
        [(idxOfByEq (ontRoles v q.1) q.2.1,
          idxOfByEq (ontInds q.1) q.2.2.1, idxOfByEq (ontInds q.1) q.2.2.2)])
      (encPair (encOntology v) (encPair encNat (encPair encNat encNat))) (encList encTripleU) := by
    let eR := encPair encNat (encPair encNat encNat)
    have hO' := fst (encOntology v) eR
    have hp' := snd (encOntology v) eR
    have h1 := hidxN.comp ((hroles.comp hO').prod ((fst encNat (encPair encNat encNat)).comp hp'))
    have h2 := hidxN.comp ((hinds.comp hO').prod
      ((fst encNat encNat).comp ((snd encNat (encPair encNat encNat)).comp hp')))
    have h3 := hidxN.comp ((hinds.comp hO').prod
      ((snd encNat encNat).comp ((snd encNat (encPair encNat encNat)).comp hp')))
    exact (ComputableInPolyTime.cons encTripleU).comp ((h1.prod (h2.prod h3)).prod (const []))
  refine ((sumElimSnd
    (left := fun (_ : Ontology L) (_ : Concept L × ℕ) => ([] : List (ℕ × ℕ × ℕ)))
    (right := fun (O : Ontology L) (p : ℕ × ℕ × ℕ) =>
      [(idxOfByEq (ontRoles v O) p.1, idxOfByEq (ontInds O) p.2.1,
        idxOfByEq (ontInds O) p.2.2)])
    hL hR).comp (hO.prod hsum)).of_enc_eq fun q => ?_
  rcases q with ⟨O, α⟩
  cases α <;> (simp only [Function.comp_apply, aboxAssertionToSum_concept, aboxAssertionToSum_role,
    Sum.elim_inl, Sum.elim_inr]; rfl)

/-- Constructing `mkOntTable v O` from an ontology `O` takes polynomial time. -/
theorem computableInPolyTime_mkOntTable {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (mkOntTable v) (encOntology v) encOntTable := by
  let encC := encList encConceptToken
  let encPairU := encPair encUnary encUnary
  let encTripleU := encPair encUnary encPairU
  have hcl := computableInPolyTime_ontClosureRPN v
  have hroles := computableInPolyTime_ontRoles v
  have hfeats := computableInPolyTime_ontFeats v
  have hinds := computableInPolyTime_ontInds v
  have hm : ComputableInPolyTime (fun O => (ontClosureRPN v O).length) (encOntology v) encUnary :=
    (length_list encC).comp hcl
  have hnR : ComputableInPolyTime (fun O => (ontRoles v O).length) (encOntology v) encUnary :=
    (length_list encNat).comp hroles
  have hnF : ComputableInPolyTime (fun O => (ontFeats v O).length) (encOntology v) encUnary :=
    (length_list encNat).comp hfeats
  have hnI : ComputableInPolyTime (fun O => (ontInds O).length) (encOntology v) encUnary :=
    (length_list encNat).comp hinds
  have hn : ComputableInPolyTime (ontNO v) (encOntology v) encUnary :=
    computableInPolyTime_ontNO v
  have hidxC := computableInPolyTime_idxOfByEq encC
  have hidxN := computableInPolyTime_idxOfByEq encNat
  have htop : ComputableInPolyTime (fun O => idxOfByEq (ontClosureRPN v O) [.top])
      (encOntology v) encUnary :=
    hidxC.comp (hcl.prod (const ([ConceptToken.top] : List ConceptToken)))
  have hneg : ComputableInPolyTime
      (fun O => (ontClosureRPN v O).zipIdx.flatMap fun p =>
        let idxNeg := idxOfByEq (ontClosureRPN v O) (p.1 ++ [.neg])
        if idxNeg < (ontClosureRPN v O).length then [(p.2, idxNeg)] else [])
      (encOntology v) (encList encPairU) :=
    computableInPolyTime_negPairsAux.comp hcl
  have hand : ComputableInPolyTime
      (fun O => (ontAndTriples v O).map fun t =>
        (idxOfByEq (ontClosureRPN v O) t.1,
          idxOfByEq (ontClosureRPN v O) t.2.1,
          idxOfByEq (ontClosureRPN v O) t.2.2))
      (encOntology v) (encList encTripleU) := by
    refine mapWithInput (computableInPolyTime_ontAndTriples v) ?_
    have hcl1 := hcl.comp (fst (encOntology v) (encPair encC (encPair encC encC)))
    have ht := snd (encOntology v) (encPair encC (encPair encC encC))
    exact (hidxC.comp (hcl1.prod ((fst _ _).comp ht))).prod
      ((hidxC.comp (hcl1.prod ((fst _ _).comp ((snd _ _).comp ht)))).prod
        (hidxC.comp (hcl1.prod ((snd _ _).comp ((snd _ _).comp ht)))))
  have hgci : ComputableInPolyTime
      (fun O => O.tbox.map fun g =>
        (idxOfByEq (ontClosureRPN v O) (g.lhs.toRPN v),
          idxOfByEq (ontClosureRPN v O) (g.rhs.toRPN v)))
      (encOntology v) (encList encPairU) := by
    refine mapWithInput ((snd _ _).comp (computableInPolyTime_ontologyToPair v)) ?_
    have hcl1 := hcl.comp (fst (encOntology v) (encGCI v))
    have hg := computableInPolyTime_gciToPair v |>.comp (snd (encOntology v) (encGCI v))
    have hlhs := (computableInPolyTime_conceptToRPN v).comp ((fst _ _).comp hg)
    have hrhs := (computableInPolyTime_conceptToRPN v).comp ((snd _ _).comp hg)
    exact (hidxC.comp (hcl1.prod hlhs)).prod (hidxC.comp (hcl1.prod hrhs))
  have hex : ComputableInPolyTime
      (fun O => (ontExTriples v O).map fun t =>
        (idxOfByEq (ontClosureRPN v O) t.1,
          idxOfByEq (ontRoles v O) t.2.1,
          idxOfByEq (ontClosureRPN v O) t.2.2))
      (encOntology v) (encList encTripleU) := by
    refine mapWithInput (computableInPolyTime_ontExTriples v) ?_
    have hcl1 := hcl.comp (fst (encOntology v) (encPair encC (encPair encNat encC)))
    have hr1 := hroles.comp (fst (encOntology v) (encPair encC (encPair encNat encC)))
    have ht := snd (encOntology v) (encPair encC (encPair encNat encC))
    exact (hidxC.comp (hcl1.prod ((fst _ _).comp ht))).prod
      ((hidxN.comp (hr1.prod ((fst _ _).comp ((snd _ _).comp ht)))).prod
        (hidxC.comp (hcl1.prod ((snd _ _).comp ((snd _ _).comp ht)))))
  have hcd := computableInPolyTime_mkOntTable_cdIdxs v
  have haboxC := computableInPolyTime_mkOntTable_aboxConceptIdxs v
  have haboxR := computableInPolyTime_mkOntTable_aboxRoleIdxs v
  have htup : ComputableInPolyTime (fun O => ontTableToTuple (mkOntTable v O))
      (encOntology v) encOntTableTuple :=
    hm.prod (hnR.prod (hnF.prod (hnI.prod (hn.prod (htop.prod (hneg.prod (hand.prod (hgci.prod
      (hex.prod (hcd.prod (haboxC.prod haboxR)))))))))))
  exact htup.of_enc_eq fun _ => rfl

/-! ### Polynomial-Time Tuple Codec and Bit-Length Functions -/

/-- Decoding a base-`V` tuple of fixed arity `k` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_decodeTuple (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => decodeTuple p.1 k p.2)
      (encPair encUnary encUnary) (encList encUnary) := by
  induction k with
  | zero => exact const []
  | succ k ih =>
    have hhead : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 % p.1)
        (encPair encUnary encUnary) encUnary :=
      unary_mod.comp ((snd _ _).prod (fst _ _))
    have htail : ComputableInPolyTime (fun p : ℕ × ℕ => decodeTuple p.1 k (p.2 / p.1))
        (encPair encUnary encUnary) (encList encUnary) :=
      ih.comp ((fst _ _).prod (unary_div.comp ((snd _ _).prod (fst _ _))))
    exact (ComputableInPolyTime.cons encUnary).comp (hhead.prod htail)

private def encodeTupleFixed : ℕ → ℕ → List ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, V, xs => xs.headD 0 + V * encodeTupleFixed k V xs.tail

private theorem encodeTuple_eq_fixed (k V : ℕ) (xs : List ℕ) (hlen : xs.length = k) :
    encodeTuple V xs = encodeTupleFixed k V xs := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [encodeTupleFixed, ih xs hlen]

private theorem computableInPolyTime_encodeTupleFixed (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List ℕ => encodeTupleFixed k p.1 p.2)
      (encPair encUnary (encList encUnary)) encUnary := by
  induction k with
  | zero => exact const 0
  | succ k ih =>
    have hhead : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.headD 0)
        (encPair encUnary (encList encUnary)) encUnary := by
      have hhd := listGetDWithInput (snd encUnary (encList encUnary)) (const 0) 0
      refine hhd.of_enc_eq fun p => ?_
      cases p.2 <;> rfl
    have htail : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.tail)
        (encPair encUnary (encList encUnary)) (encList encUnary) := by
      have hdrop := listDropWithInput (snd encUnary (encList encUnary)) (const 1)
      refine hdrop.of_enc_eq fun p => ?_
      cases p.2 <;> rfl
    have hrec := ih.comp ((fst _ _).prod htail)
    exact unary_add' hhead (unary_mul' (fst _ _) hrec)

/-- Encoding a list of fixed length `k` in base `V` is polynomial-time in unary. -/
theorem computableInPolyTime_encodeTuple_fixed {γ : Type} {encIn : γ ↪ List Bool}
    {V : γ → ℕ} {xs : γ → List ℕ} (k : ℕ)
    (hV : ComputableInPolyTime V encIn encUnary)
    (hxs : ComputableInPolyTime xs encIn (encList encUnary))
    (hlen : ∀ x, (xs x).length = k) :
    ComputableInPolyTime (fun x => encodeTuple (V x) (xs x)) encIn encUnary := by
  refine ((computableInPolyTime_encodeTupleFixed k).comp (hV.prod hxs)).of_enc_eq fun x => ?_
  exact congrArg encUnary (encodeTuple_eq_fixed k (V x) (xs x) (hlen x))

private theorem computableInPolyTime_sumPowList {L : Language.{0, 0}} (v : Vocabulary L)
    (l : List (Fin v.count)) :
    ComputableInPolyTime (fun V : ℕ => (l.map fun q => V ^ v.arity q).sum) encUnary encUnary := by
  induction l with
  | nil => exact const 0
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact unary_add' (unary_pow (v.arity q)) ih

/-- `predOffset v · p` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_predOffset {L : Language.{0, 0}} (v : Vocabulary L) (p : Fin v.count) :
    ComputableInPolyTime (fun V : ℕ => predOffset v V p) encUnary encUnary := by
  refine (computableInPolyTime_sumPowList v ((List.finRange v.count).take p.val)).of_enc_eq
    fun V => by rw [predOffset_eq_sum]

/-- `csBitLen v` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_csBitLen {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (csBitLen v) encUnary encUnary := by
  refine (computableInPolyTime_sumPowList v (List.finRange v.count)).of_enc_eq
    fun V => by rw [csBitLen_eq_sum]

/-- `localVarCount` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_localVarCount :
    ComputableInPolyTime localVarCount encOntTable encUnary := by
  change ComputableInPolyTime (fun T => localVarCount T) encOntTable encUnary
  simp_rw [localVarCount_eq]
  exact unary_mul' computableInPolyTime_ontTable_nF
    (unary_add' computableInPolyTime_ontTable_n (const 1))

/-- `aboxVarCount` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_aboxVarCount :
    ComputableInPolyTime aboxVarCount encOntTable encUnary := by
  change ComputableInPolyTime (fun T => aboxVarCount T) encOntTable encUnary
  simp_rw [aboxVarCount_eq]
  exact unary_mul' computableInPolyTime_ontTable_nI computableInPolyTime_localVarCount

/-- `augBitLen v` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_augBitLen {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (augBitLen v) encOntTable encUnary := by
  change ComputableInPolyTime (fun T => augBitLen v T) encOntTable encUnary
  simp_rw [augBitLen_eq]
  exact unary_add'
    (unary_add'
      (unary_mul' (unary_add' computableInPolyTime_ontTable_n (const 1))
        computableInPolyTime_ontTable_m)
      (unary_mul' computableInPolyTime_ontTable_nR computableInPolyTime_ontTable_n))
    ((computableInPolyTime_csBitLen v).comp computableInPolyTime_localVarCount)

/-- `aboxBitLen v` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_aboxBitLen {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (aboxBitLen v) encOntTable encUnary := by
  change ComputableInPolyTime (fun T => aboxBitLen v T) encOntTable encUnary
  simp_rw [aboxBitLen_eq]
  exact unary_add'
    (unary_add'
      (unary_mul' computableInPolyTime_ontTable_nI (computableInPolyTime_augBitLen v))
      (unary_mul' computableInPolyTime_ontTable_nR
        (unary_mul' computableInPolyTime_ontTable_nI computableInPolyTime_ontTable_nI)))
    ((computableInPolyTime_csBitLen v).comp computableInPolyTime_aboxVarCount)

/-- `augCSBits` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_augCSBits :
    ComputableInPolyTime (fun p : OntTable × List Bool => augCSBits p.1 p.2)
      (encPair encOntTable encBits) encBits := by
  simp_rw [augCSBits_eq]
  have hT := fst encOntTable encBits
  have hbs := snd encOntTable encBits
  have hoff : ComputableInPolyTime (fun p : OntTable × List Bool =>
      (p.1.n + 1) * p.1.m + p.1.nR * p.1.n) (encPair encOntTable encBits) encUnary :=
    unary_add'
      (unary_mul' (unary_add' (computableInPolyTime_ontTable_n.comp hT) (const 1))
        (computableInPolyTime_ontTable_m.comp hT))
      (unary_mul' (computableInPolyTime_ontTable_nR.comp hT)
        (computableInPolyTime_ontTable_n.comp hT))
  exact bitsDropWithInput hbs hoff

/-- `aboxAugSlice v` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_aboxAugSlice {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun p : OntTable × List Bool × ℕ => aboxAugSlice v p.1 p.2.1 p.2.2)
      (encPair encOntTable (encPair encBits encUnary)) encBits := by
  simp_rw [aboxAugSlice_eq]
  have hT := fst encOntTable (encPair encBits encUnary)
  have hab := (fst encBits encUnary).comp (snd encOntTable (encPair encBits encUnary))
  have ha := (snd encBits encUnary).comp (snd encOntTable (encPair encBits encUnary))
  have hlen := (computableInPolyTime_augBitLen v).comp hT
  exact bitsTakeWithInput (bitsDropWithInput hab (unary_mul' ha hlen)) hlen

/-- `aboxCSBits v` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_aboxCSBits {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun p : OntTable × List Bool => aboxCSBits v p.1 p.2)
      (encPair encOntTable encBits) encBits := by
  simp_rw [aboxCSBits_eq]
  have hT := fst encOntTable encBits
  have hab := snd encOntTable encBits
  have hnI := computableInPolyTime_ontTable_nI.comp hT
  have hoff := unary_add'
    (unary_mul' hnI ((computableInPolyTime_augBitLen v).comp hT))
    (unary_mul' (computableInPolyTime_ontTable_nR.comp hT) (unary_mul' hnI hnI))
  exact bitsDropWithInput hab hoff

/-! ### Polynomial-Time Constraint System Bit-Vector Decoding and Checks -/

/-- Decoding a bit vector into `FinConstraintSystem L` (`csListOfBits`) is polynomial-time. -/
theorem computableInPolyTime_csListOfBits {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun p : ℕ × List Bool => csListOfBits v p.1 p.2)
      (encPair encUnary encBits) (encConstraintSystem v) := by
  have hlist : ComputableInPolyTime (fun p : ℕ × List Bool => csListOfBits v p.1 p.2)
      (encPair encUnary encBits) (encList (encConstraint v)) := by
    simp_rw [csListOfBits_eq]
    refine flatMapConst (List.finRange v.count) fun p _ => ?_
    have hV := fst encUnary encBits
    have hbs := snd encUnary encBits
    have hrange : ComputableInPolyTime (fun q : ℕ × List Bool => List.range (q.1 ^ v.arity p))
        (encPair encUnary encBits) (encList encUnary) :=
      range.comp ((unary_pow (v.arity p)).comp hV)
    refine flatMapWithInput hrange ?_
    have hV1 := hV.comp (fst (encPair encUnary encBits) encUnary)
    have hbs1 := hbs.comp (fst (encPair encUnary encBits) encUnary)
    have hidx := snd (encPair encUnary encBits) encUnary
    have hoff := (computableInPolyTime_predOffset v p).comp hV1
    have hbit := bitsGetDWithInput hbs1 (unary_add' hoff hidx) false
    have hxs : ComputableInPolyTime
        (fun r : (ℕ × List Bool) × ℕ => decodeTuple r.1.1 (v.arity p) r.2)
        (encPair (encPair encUnary encBits) encUnary) (encList encUnary) :=
      (computableInPolyTime_decodeTuple (v.arity p)).comp (hV1.prod hidx)
    have hc : ComputableInPolyTime
        (fun r : (ℕ × List Bool) × ℕ =>
          (⟨v.arity p, (v.symbol p).2,
            fun j => (decodeTuple r.1.1 (v.arity p) r.2).getD j.val 0⟩ : Constraint L ℕ))
        (encPair (encPair encUnary encBits) encUnary) (encConstraint v) := by
      have hbin : ComputableInPolyTime
          (fun r : (ℕ × List Bool) × ℕ => (p.val, decodeTuple r.1.1 (v.arity p) r.2))
          (encPair (encPair encUnary encBits) encUnary) (encPair encNat (encList encNat)) :=
        (const p.val).prod
          (((map unary_to_binary).comp hxs).of_enc_eq fun _ => by simp)
      refine hbin.of_enc_eq fun r => ?_
      simp only [encConstraint_apply, Vocabulary.index, Vocabulary.arity, Sigma.eta,
        Equiv.symm_apply_apply, ofFn_getD_decodeTuple]
    have hsing := (ComputableInPolyTime.cons (encConstraint v)).comp (hc.prod (const []))
    exact ite' hbit hsing (const [])
  exact hlist.of_enc_eq fun _ => encConstraintSystem_apply v _

/-- `varInCSBits v` is polynomial-time. -/
theorem computableInPolyTime_varInCSBits {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => varInCSBits v p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encUnary)) encBool := by
  simp_rw [varInCSBits_eq]
  refine anyConst (List.finRange v.count) fun p _ => ?_
  have hV := fst encUnary (encPair encBits encUnary)
  have hrange := range.comp ((unary_pow (v.arity p)).comp hV)
  refine anyWithInput hrange ?_
  have h1 := fst (encPair encUnary (encPair encBits encUnary)) encUnary
  have hV1 := hV.comp h1
  have hbs1 := (fst encBits encUnary).comp ((snd encUnary (encPair encBits encUnary)).comp h1)
  have hu1 := (snd encBits encUnary).comp ((snd encUnary (encPair encBits encUnary)).comp h1)
  have hidx := snd (encPair encUnary (encPair encBits encUnary)) encUnary
  have hbit := bitsGetDWithInput hbs1
    (unary_add' ((computableInPolyTime_predOffset v p).comp hV1) hidx) false
  have hxs := (computableInPolyTime_decodeTuple (v.arity p)).comp (hV1.prod hidx)
  have hany : ComputableInPolyTime
      (fun r : (ℕ × List Bool × ℕ) × ℕ => (decodeTuple r.1.1 (v.arity p) r.2).any (· == r.1.2.2))
      (encPair (encPair encUnary (encPair encBits encUnary)) encUnary) encBool :=
    anyWithInput hxs (unary_beq (snd _ _) (hu1.comp (fst _ _)))
  exact bool_and' hbit hany

/-- `checkCSComplete v` is polynomial-time. -/
theorem computableInPolyTime_checkCSComplete {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime (fun p : ℕ × List Bool => checkCSComplete v p.1 p.2)
      (encPair encUnary encBits) encBool := by
  simp_rw [checkCSComplete_eq]
  refine allConst (List.finRange v.count) fun p₀ _ => ?_
  let k := v.arity p₀
  let sameK := (List.finRange v.count).filter fun q => v.arity q == k
  have hV := fst encUnary encBits
  have hrange := range.comp ((unary_pow k).comp hV)
  refine allWithInput hrange ?_
  have h1 := fst (encPair encUnary encBits) encUnary
  have hV1 := hV.comp h1
  have hbs1 := (snd encUnary encBits).comp h1
  have hidx := snd (encPair encUnary encBits) encUnary
  have hxs := (computableInPolyTime_decodeTuple k).comp (hV1.prod hidx)
  have hall : ComputableInPolyTime
      (fun r : (ℕ × List Bool) × ℕ => (decodeTuple r.1.1 k r.2).all (varInCSBits v r.1.1 r.1.2))
      (encPair (encPair encUnary encBits) encUnary) encBool :=
    allWithInput hxs ((computableInPolyTime_varInCSBits v).comp
      ((hV1.comp (fst _ _)).prod ((hbs1.comp (fst _ _)).prod (snd _ _))))
  have hcnt : ComputableInPolyTime
      (fun r : (ℕ × List Bool) × ℕ =>
        sameK.countP (fun q => r.1.2.getD (predOffset v r.1.1 q + r.2) false))
      (encPair (encPair encUnary encBits) encUnary) encUnary := by
    have hmap : ComputableInPolyTime
        (fun r : (ℕ × List Bool) × ℕ =>
          sameK.map (fun q => r.1.2.getD (predOffset v r.1.1 q + r.2) false))
        (encPair (encPair encUnary encBits) encUnary) (encList encBool) :=
      mapConst sameK fun q _ =>
        bitsGetDWithInput hbs1
          (unary_add' ((computableInPolyTime_predOffset v q).comp hV1) hidx) false
    have hcnt' : ComputableInPolyTime
        (fun r : (ℕ × List Bool) × ℕ =>
          (sameK.map (fun q => r.1.2.getD (predOffset v r.1.1 q + r.2) false)).countP id)
        (encPair (encPair encUnary encBits) encUnary) encUnary :=
      countPWith (encA := encBool) (encL := encList encBool) (encP := encBool)
        (test := fun q : Bool × Bool => q.2) (snd encBool encBool) (const false) hmap
    refine hcnt'.of_enc_eq fun r => ?_
    simp [List.countP_map]
  exact ite' hall (unary_beq hcnt (const 1)) (const true)

/-! ### Polynomial-Time Validators for Types, Augmented Types, Patching, and ABox Types -/

/-- `checkTypeBits` is polynomial-time. -/
theorem computableInPolyTime_checkTypeBits :
    ComputableInPolyTime (fun p : OntTable × List Bool × ℕ => checkTypeBits p.1 p.2.1 p.2.2)
      (encPair encOntTable (encPair encBits encUnary)) encBool := by
  simp_rw [checkTypeBits_eq]
  have hT := fst encOntTable (encPair encBits encUnary)
  have hbs := (fst encBits encUnary).comp (snd encOntTable (encPair encBits encUnary))
  have hoff := (snd encBits encUnary).comp (snd encOntTable (encPair encBits encUnary))
  have htop : ComputableInPolyTime
      (fun p : OntTable × List Bool × ℕ =>
        if p.1.topIdx < p.1.m then p.2.1.getD (p.2.2 + p.1.topIdx) false else true)
      (encPair encOntTable (encPair encBits encUnary)) encBool := by
    have hlt := unary_lt.comp ((computableInPolyTime_ontTable_topIdx.comp hT).prod
      (computableInPolyTime_ontTable_m.comp hT))
    have hbit := bitsGetDWithInput hbs
      (unary_add' hoff (computableInPolyTime_ontTable_topIdx.comp hT)) false
    refine (ite' hlt hbit (const true)).of_enc_eq fun p => ?_
    by_cases h : p.1.topIdx < p.1.m <;> simp [h]
  have hneg : ComputableInPolyTime
      (fun p : OntTable × List Bool × ℕ =>
        p.1.negPairs.all fun q =>
          p.2.1.getD (p.2.2 + q.1) false != p.2.1.getD (p.2.2 + q.2) false)
      (encPair encOntTable (encPair encBits encUnary)) encBool := by
    refine allWithInput (computableInPolyTime_ontTable_negPairs.comp hT) ?_
    have h1 := fst (encPair encOntTable (encPair encBits encUnary)) (encPair encUnary encUnary)
    have hq := snd (encPair encOntTable (encPair encBits encUnary)) (encPair encUnary encUnary)
    exact ComputableInPolyTime.bne
      (bitsGetDWithInput (hbs.comp h1) (unary_add' (hoff.comp h1) ((fst _ _).comp hq)) false)
      (bitsGetDWithInput (hbs.comp h1) (unary_add' (hoff.comp h1) ((snd _ _).comp hq)) false)
  have hand : ComputableInPolyTime
      (fun p : OntTable × List Bool × ℕ =>
        p.1.andIdxs.all fun t =>
          p.2.1.getD (p.2.2 + t.1) false ==
            (p.2.1.getD (p.2.2 + t.2.1) false && p.2.1.getD (p.2.2 + t.2.2) false))
      (encPair encOntTable (encPair encBits encUnary)) encBool := by
    refine allWithInput (computableInPolyTime_ontTable_andIdxs.comp hT) ?_
    have h1 := fst (encPair encOntTable (encPair encBits encUnary))
      (encPair encUnary (encPair encUnary encUnary))
    have ht := snd (encPair encOntTable (encPair encBits encUnary))
      (encPair encUnary (encPair encUnary encUnary))
    exact ComputableInPolyTime.beq
      (bitsGetDWithInput (hbs.comp h1) (unary_add' (hoff.comp h1) ((fst _ _).comp ht)) false)
      (bool_and'
        (bitsGetDWithInput (hbs.comp h1)
          (unary_add' (hoff.comp h1) ((fst _ _).comp ((snd _ _).comp ht))) false)
        (bitsGetDWithInput (hbs.comp h1)
          (unary_add' (hoff.comp h1) ((snd _ _).comp ((snd _ _).comp ht))) false))
  have hgci : ComputableInPolyTime
      (fun p : OntTable × List Bool × ℕ =>
        p.1.gciIdxs.all fun g =>
          !p.2.1.getD (p.2.2 + g.1) false || p.2.1.getD (p.2.2 + g.2) false)
      (encPair encOntTable (encPair encBits encUnary)) encBool := by
    refine allWithInput (computableInPolyTime_ontTable_gciIdxs.comp hT) ?_
    have h1 := fst (encPair encOntTable (encPair encBits encUnary)) (encPair encUnary encUnary)
    have hg := snd (encPair encOntTable (encPair encBits encUnary)) (encPair encUnary encUnary)
    exact bool_or'
      (bool_not.comp (bitsGetDWithInput (hbs.comp h1)
        (unary_add' (hoff.comp h1) ((fst _ _).comp hg)) false))
      (bitsGetDWithInput (hbs.comp h1) (unary_add' (hoff.comp h1) ((snd _ _).comp hg)) false)
  exact bool_and' (bool_and' (bool_and' htop hneg) hand) hgci

/-- `matchLocalPathVar` is polynomial-time. -/
theorem computableInPolyTime_matchLocalPathVar :
    ComputableInPolyTime
      (fun p : OntTable × List Bool × (Bool × ℕ × ℕ) × ℕ =>
        matchLocalPathVar p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encOntTable (encPair encBits
        (encPair (encPair encBool (encPair encUnary encUnary)) encUnary))) encBool := by
  simp_rw [matchLocalPathVar_eq]
  let encSpec := encPair encBool (encPair encUnary encUnary)
  let encIn := encPair encOntTable (encPair encBits (encPair encSpec encUnary))
  have hT := fst encOntTable (encPair encBits (encPair encSpec encUnary))
  have hbs := (fst encBits (encPair encSpec encUnary)).comp (snd encOntTable _)
  have hspec := (fst encSpec encUnary).comp ((snd encBits _).comp (snd encOntTable _))
  have hu := (snd encSpec encUnary).comp ((snd encBits _).comp (snd encOntTable _))
  have hcond := (fst encBool (encPair encUnary encUnary)).comp hspec
  have hrIdx := (fst encUnary encUnary).comp ((snd encBool _).comp hspec)
  have hfIdx := (snd encUnary encUnary).comp ((snd encBool _).comp hspec)
  have hthen : ComputableInPolyTime
      (fun p : OntTable × List Bool × (Bool × ℕ × ℕ) × ℕ =>
        (List.range p.1.n).any fun j =>
          p.2.1.getD ((p.1.n + 1) * p.1.m + p.2.2.1.2.1 * p.1.n + j) false &&
          (p.2.2.2 == p.2.2.1.2.2 * (p.1.n + 1) + (j + 1)))
      encIn encBool := by
    refine anyWithInput (range.comp (computableInPolyTime_ontTable_n.comp hT)) ?_
    have h1 := fst encIn encUnary
    have hj := snd encIn encUnary
    have hn1 := computableInPolyTime_ontTable_n.comp (hT.comp h1)
    have hm1 := computableInPolyTime_ontTable_m.comp (hT.comp h1)
    have hbit := bitsGetDWithInput (hbs.comp h1)
      (unary_add' (unary_add' (unary_mul' (unary_add' hn1 (const 1)) hm1)
        (unary_mul' (hrIdx.comp h1) hn1)) hj) false
    have heq := unary_beq (hu.comp h1)
      (unary_add' (unary_mul' (hfIdx.comp h1) (unary_add' hn1 (const 1)))
        (unary_add' hj (const 1)))
    exact bool_and' hbit heq
  have helse : ComputableInPolyTime
      (fun p : OntTable × List Bool × (Bool × ℕ × ℕ) × ℕ =>
        p.2.2.2 == p.2.2.1.2.2 * (p.1.n + 1))
      encIn encBool :=
    unary_beq hu (unary_mul' hfIdx (unary_add' (computableInPolyTime_ontTable_n.comp hT) (const 1)))
  exact ite' hcond hthen helse

/-- `checkAugLocalBits` is polynomial-time for any polynomial-time parameterized CSP checker. -/
theorem computableInPolyTime_checkAugLocalBits {L : Language.{0, 0}} (v : Vocabulary L)
    {γ : Type} {encIn : γ ↪ List Bool}
    {T : γ → OntTable} {cspCheck : γ → FinConstraintSystem L → Bool} {bs : γ → List Bool}
    (hT : ComputableInPolyTime T encIn encOntTable)
    (hcsp : ComputableInPolyTime (fun p : γ × FinConstraintSystem L => cspCheck p.1 p.2)
      (encPair encIn (encConstraintSystem v)) encBool)
    (hbs : ComputableInPolyTime bs encIn encBits) :
    ComputableInPolyTime (fun x => checkAugLocalBits v (T x) (cspCheck x) (bs x))
      encIn encBool := by
  simp_rw [checkAugLocalBits_eq]
  have hV := computableInPolyTime_localVarCount.comp hT
  have hcsB := computableInPolyTime_augCSBits.comp (hT.prod hbs)
  have h1 : ComputableInPolyTime
      (fun x => (List.range ((T x).n + 1)).all fun j =>
        checkTypeBits (T x) (bs x) (j * (T x).m)) encIn encBool := by
    refine allWithInput (range.comp (unary_add' (computableInPolyTime_ontTable_n.comp hT)
      (const 1))) ?_
    have hx := fst encIn encUnary
    have hj := snd encIn encUnary
    exact computableInPolyTime_checkTypeBits.comp
      ((hT.comp hx).prod ((hbs.comp hx).prod
        (unary_mul' hj (computableInPolyTime_ontTable_m.comp (hT.comp hx)))))
  have h2 : ComputableInPolyTime
      (fun x => checkCSComplete v (localVarCount (T x)) (augCSBits (T x) (bs x))) encIn encBool :=
    (computableInPolyTime_checkCSComplete v).comp (hV.prod hcsB)
  have h3 : ComputableInPolyTime
      (fun x => (List.finRange v.count).all fun p =>
        let off := predOffset v (localVarCount (T x)) p
        let k := v.arity p
        (T x).cdIdxs.all fun e =>
          if e.2.1 == p.val then
            (bs x).getD e.1 false ==
              (List.range (localVarCount (T x) ^ k)).any fun idx =>
                (augCSBits (T x) (bs x)).getD (off + idx) false &&
                ((decodeTuple (localVarCount (T x)) k idx).zip e.2.2).all fun us =>
                  matchLocalPathVar (T x) (bs x) us.2 us.1
          else true) encIn encBool := by
    refine allConst (List.finRange v.count) fun p _ => ?_
    let k := v.arity p
    let encSpec := encPair encBool (encPair encUnary encUnary)
    let encCDIdx := encPair encUnary (encPair encUnary (encList encSpec))
    refine allWithInput (computableInPolyTime_ontTable_cdIdxs.comp hT) ?_
    have hx := fst encIn encCDIdx
    have he := snd encIn encCDIdx
    have hcond := unary_beq ((fst _ _).comp ((snd _ _).comp he)) (const p.val)
    have hbitCD := bitsGetDWithInput (hbs.comp hx) ((fst _ _).comp he) false
    have hrange := range.comp ((unary_pow k).comp (hV.comp hx))
    have hany : ComputableInPolyTime
        (fun q : γ × (ℕ × ℕ × List (Bool × ℕ × ℕ)) =>
          (List.range (localVarCount (T q.1) ^ k)).any fun idx =>
            (augCSBits (T q.1) (bs q.1)).getD
              (predOffset v (localVarCount (T q.1)) p + idx) false &&
            ((decodeTuple (localVarCount (T q.1)) k idx).zip q.2.2.2).all fun us =>
              matchLocalPathVar (T q.1) (bs q.1) us.2 us.1)
        (encPair encIn encCDIdx) encBool := by
      refine anyWithInput hrange ?_
      have hq := fst (encPair encIn encCDIdx) encUnary
      have hidx := snd (encPair encIn encCDIdx) encUnary
      have hV2 := hV.comp (hx.comp hq)
      have hbit := bitsGetDWithInput (hcsB.comp (hx.comp hq))
        (unary_add' ((computableInPolyTime_predOffset v p).comp hV2) hidx) false
      have hzip : ComputableInPolyTime
          (fun r : (γ × (ℕ × ℕ × List (Bool × ℕ × ℕ))) × ℕ =>
            (decodeTuple (localVarCount (T r.1.1)) k r.2).zip r.1.2.2.2)
          (encPair (encPair encIn encCDIdx) encUnary) (encList (encPair encUnary encSpec)) :=
        (ComputableInPolyTime.zip encUnary encSpec).comp
          (((computableInPolyTime_decodeTuple k).comp (hV2.prod hidx)).prod
            ((snd _ _).comp ((snd _ _).comp (he.comp hq))))
      have hallM : ComputableInPolyTime
          (fun r : (γ × (ℕ × ℕ × List (Bool × ℕ × ℕ))) × ℕ =>
            ((decodeTuple (localVarCount (T r.1.1)) k r.2).zip r.1.2.2.2).all fun us =>
              matchLocalPathVar (T r.1.1) (bs r.1.1) us.2 us.1)
          (encPair (encPair encIn encCDIdx) encUnary) encBool := by
        refine allWithInput hzip ?_
        have hr := fst (encPair (encPair encIn encCDIdx) encUnary) (encPair encUnary encSpec)
        have hus := snd (encPair (encPair encIn encCDIdx) encUnary) (encPair encUnary encSpec)
        exact computableInPolyTime_matchLocalPathVar.comp
          ((hT.comp (hx.comp (hq.comp hr))).prod
            ((hbs.comp (hx.comp (hq.comp hr))).prod
              (((snd _ _).comp hus).prod ((fst _ _).comp hus))))
      exact bool_and' hbit hallM
    exact ite' hcond (ComputableInPolyTime.beq hbitCD hany) (const true)
  have h4 : ComputableInPolyTime
      (fun x => cspCheck x (csListOfBits v (localVarCount (T x)) (augCSBits (T x) (bs x))))
      encIn encBool :=
    hcsp.comp (id'.prod ((computableInPolyTime_csListOfBits v).comp (hV.prod hcsB)))
  have h5 : ComputableInPolyTime
      (fun x => (T x).exIdxs.all fun e =>
        (bs x).getD e.1 false ==
          (List.range (T x).n).any fun j =>
            (bs x).getD (((T x).n + 1) * (T x).m + e.2.1 * (T x).n + j) false &&
            (bs x).getD ((j + 1) * (T x).m + e.2.2) false) encIn encBool := by
    let encTripleU := encPair encUnary (encPair encUnary encUnary)
    refine allWithInput (computableInPolyTime_ontTable_exIdxs.comp hT) ?_
    have hx := fst encIn encTripleU
    have he := snd encIn encTripleU
    have hbit1 := bitsGetDWithInput (hbs.comp hx) ((fst _ _).comp he) false
    have hrange := range.comp (computableInPolyTime_ontTable_n.comp (hT.comp hx))
    have hany : ComputableInPolyTime
        (fun q : γ × (ℕ × ℕ × ℕ) =>
          (List.range (T q.1).n).any fun j =>
            (bs q.1).getD (((T q.1).n + 1) * (T q.1).m + q.2.2.1 * (T q.1).n + j) false &&
            (bs q.1).getD ((j + 1) * (T q.1).m + q.2.2.2) false)
        (encPair encIn encTripleU) encBool := by
      refine anyWithInput hrange ?_
      have hq := fst (encPair encIn encTripleU) encUnary
      have hj := snd (encPair encIn encTripleU) encUnary
      have hT2 := hT.comp (hx.comp hq)
      have hbs2 := hbs.comp (hx.comp hq)
      have hn2 := computableInPolyTime_ontTable_n.comp hT2
      have hm2 := computableInPolyTime_ontTable_m.comp hT2
      have hbA := bitsGetDWithInput hbs2
        (unary_add' (unary_add' (unary_mul' (unary_add' hn2 (const 1)) hm2)
          (unary_mul' ((fst _ _).comp ((snd _ _).comp (he.comp hq))) hn2)) hj) false
      have hbB := bitsGetDWithInput hbs2
        (unary_add' (unary_mul' (unary_add' hj (const 1)) hm2)
          ((snd _ _).comp ((snd _ _).comp (he.comp hq)))) false
      exact bool_and' hbA hbB
    exact ComputableInPolyTime.beq hbit1 hany
  exact bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5

/-- `mergeRightIdx` with binary variable index `u` (`encNat`) is polynomial-time. -/
theorem computableInPolyTime_mergeRightIdx_binary :
    ComputableInPolyTime (fun p : (OntTable × ℕ) × ℕ => mergeRightIdx p.1.1 p.1.2 p.2)
      (encPair (encPair encOntTable encUnary) encNat) encNat := by
  simp_rw [mergeRightIdx_eq]
  have h1 := fst (encPair encOntTable encUnary) encNat
  have hT := (fst encOntTable encUnary).comp h1
  have hi := (snd encOntTable encUnary).comp h1
  have hu := snd (encPair encOntTable encUnary) encNat
  have hn1B := unary_to_binary.comp (unary_add' (computableInPolyTime_ontTable_n.comp hT) (const 1))
  have hi1B := unary_to_binary.comp (unary_add' hi (const 1))
  have hVB := unary_to_binary.comp (computableInPolyTime_localVarCount.comp hT)
  have hmod := binary_mod' hu hn1B
  have hdiv := binary_div' hu hn1B
  have hcond := ComputableInPolyTime.beq hmod (const 0)
  have hthen := binary_add' (binary_mul' hdiv hn1B) hi1B
  have helse := binary_add' hVB hu
  exact ite' hcond hthen helse

/-- `mergeCSList v` is polynomial-time. -/
theorem computableInPolyTime_mergeCSList {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime
      (fun p : OntTable × ℕ × List Bool × List Bool => mergeCSList v p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encOntTable (encPair encUnary (encPair encBits encBits)))
      (encConstraintSystem v) := by
  simp_rw [mergeCSList_eq]
  have hT := fst encOntTable (encPair encUnary (encPair encBits encBits))
  have hi := (fst encUnary (encPair encBits encBits)).comp (snd encOntTable _)
  have hbs1 := (fst encBits encBits).comp ((snd encUnary _).comp (snd encOntTable _))
  have hbs2 := (snd encBits encBits).comp ((snd encUnary _).comp (snd encOntTable _))
  have hV := computableInPolyTime_localVarCount.comp hT
  have hcs1 : ComputableInPolyTime
      (fun p : OntTable × ℕ × List Bool × List Bool =>
        csListOfBits v (localVarCount p.1) p.2.2.1)
      (encPair encOntTable (encPair encUnary (encPair encBits encBits)))
      (encList (encConstraint v)) :=
    ((computableInPolyTime_csListOfBits v).comp (hV.prod hbs1)).of_enc_eq fun _ =>
      (encConstraintSystem_apply v _).symm
  have hcs2 : ComputableInPolyTime
      (fun p : OntTable × ℕ × List Bool × List Bool =>
        csListOfBits v (localVarCount p.1) p.2.2.2)
      (encPair encOntTable (encPair encUnary (encPair encBits encBits)))
      (encList (encConstraint v)) :=
    ((computableInPolyTime_csListOfBits v).comp (hV.prod hbs2)).of_enc_eq fun _ =>
      (encConstraintSystem_apply v _).symm
  have hmap : ComputableInPolyTime
      (fun p : OntTable × ℕ × List Bool × List Bool =>
        (csListOfBits v (localVarCount p.1) p.2.2.2).map fun c =>
          (⟨c.arity, c.pred, mergeRightIdx p.1 p.2.1 ∘ c.args⟩ : Constraint L ℕ))
      (encPair encOntTable (encPair encUnary (encPair encBits encBits)))
      (encList (encConstraint v)) := by
    refine mapWithInput hcs2 ?_
    have hp := fst (encPair encOntTable (encPair encUnary (encPair encBits encBits)))
      (encConstraint v)
    have hc := snd (encPair encOntTable (encPair encUnary (encPair encBits encBits)))
      (encConstraint v)
    have hcUnpack : ComputableInPolyTime
        (fun q : (OntTable × ℕ × List Bool × List Bool) × Constraint L ℕ =>
          (v.index ⟨q.2.arity, q.2.pred⟩, List.ofFn q.2.args))
        (encPair (encPair encOntTable (encPair encUnary (encPair encBits encBits)))
          (encConstraint v))
        (encPair encNat (encList encNat)) :=
      (of_eq (fun c => (encConstraint_apply v c).symm)).comp hc
    have hargs : ComputableInPolyTime
        (fun q : (OntTable × ℕ × List Bool × List Bool) × Constraint L ℕ =>
          (List.ofFn q.2.args).map (mergeRightIdx q.1.1 q.1.2.1))
        (encPair (encPair encOntTable (encPair encUnary (encPair encBits encBits)))
          (encConstraint v))
        (encList encNat) := by
      refine mapWithInput ((snd encNat (encList encNat)).comp hcUnpack) ?_
      have hq := fst (encPair (encPair encOntTable (encPair encUnary (encPair encBits encBits)))
        (encConstraint v)) encNat
      have hu := snd (encPair (encPair encOntTable (encPair encUnary (encPair encBits encBits)))
        (encConstraint v)) encNat
      exact computableInPolyTime_mergeRightIdx_binary.comp
        ((((hT.comp hp).comp hq).prod ((hi.comp hp).comp hq)).prod hu)
    refine (((fst encNat (encList encNat)).comp hcUnpack).prod hargs).of_enc_eq fun q => ?_
    simp only [encConstraint_apply, List.map_ofFn]
    rfl
  exact ((listAppend (encConstraint v)).comp (hcs1.prod hmap)).of_enc_eq fun _ =>
    encConstraintSystem_apply v _

/-- `checkPatchesBits` is polynomial-time for any polynomial-time parameterized CSP checker. -/
theorem computableInPolyTime_checkPatchesBits {L : Language.{0, 0}} (v : Vocabulary L)
    {γ : Type} {encIn : γ ↪ List Bool}
    {T : γ → OntTable} {cspCheck : γ → FinConstraintSystem L → Bool}
    {i : γ → ℕ} {bs₁ bs₂ : γ → List Bool}
    (hT : ComputableInPolyTime T encIn encOntTable)
    (hcsp : ComputableInPolyTime (fun p : γ × FinConstraintSystem L => cspCheck p.1 p.2)
      (encPair encIn (encConstraintSystem v)) encBool)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hbs₁ : ComputableInPolyTime bs₁ encIn encBits)
    (hbs₂ : ComputableInPolyTime bs₂ encIn encBits) :
    ComputableInPolyTime (fun x => checkPatchesBits v (T x) (cspCheck x) (i x) (bs₁ x) (bs₂ x))
      encIn encBool := by
  simp_rw [checkPatchesBits_eq]
  have hV := computableInPolyTime_localVarCount.comp hT
  have hcs1 := computableInPolyTime_augCSBits.comp (hT.prod hbs₁)
  have hcs2 := computableInPolyTime_augCSBits.comp (hT.prod hbs₂)
  have h1 : ComputableInPolyTime
      (fun x => (List.range (T x).m).all fun c =>
        (bs₂ x).getD c false == (bs₁ x).getD ((i x + 1) * (T x).m + c) false) encIn encBool := by
    refine allWithInput (range.comp (computableInPolyTime_ontTable_m.comp hT)) ?_
    have hx := fst encIn encUnary
    have hc := snd encIn encUnary
    exact ComputableInPolyTime.beq
      (bitsGetDWithInput (hbs₂.comp hx) hc false)
      (bitsGetDWithInput (hbs₁.comp hx)
        (unary_add' (unary_mul' (unary_add' (hi.comp hx) (const 1))
          (computableInPolyTime_ontTable_m.comp (hT.comp hx))) hc) false)
  have h2 : ComputableInPolyTime
      (fun x => cspCheck x (mergeCSList v (T x) (i x) (augCSBits (T x) (bs₁ x))
        (augCSBits (T x) (bs₂ x)))) encIn encBool :=
    hcsp.comp (id'.prod ((computableInPolyTime_mergeCSList v).comp
      (hT.prod (hi.prod (hcs1.prod hcs2)))))
  have h3 : ComputableInPolyTime
      (fun x => (List.range (T x).nF).all fun fIdx =>
        varInCSBits v (localVarCount (T x)) (augCSBits (T x) (bs₁ x))
            (fIdx * ((T x).n + 1) + (i x + 1)) ==
          varInCSBits v (localVarCount (T x)) (augCSBits (T x) (bs₂ x))
            (fIdx * ((T x).n + 1))) encIn encBool := by
    refine allWithInput (range.comp (computableInPolyTime_ontTable_nF.comp hT)) ?_
    have hx := fst encIn encUnary
    have hf := snd encIn encUnary
    have hn1 := unary_add' (computableInPolyTime_ontTable_n.comp (hT.comp hx)) (const 1)
    have hL := (computableInPolyTime_varInCSBits v).comp
      ((hV.comp hx).prod ((hcs1.comp hx).prod
        (unary_add' (unary_mul' hf hn1) (unary_add' (hi.comp hx) (const 1)))))
    have hR := (computableInPolyTime_varInCSBits v).comp
      ((hV.comp hx).prod ((hcs2.comp hx).prod (unary_mul' hf hn1)))
    exact ComputableInPolyTime.beq hL hR
  exact bool_and' (bool_and' h1 h2) h3

/-- `checkSetPatchedBits` is polynomial-time for any polynomial-time parameterized CSP checker. -/
theorem computableInPolyTime_checkSetPatchedBits {L : Language.{0, 0}} (v : Vocabulary L)
    {γ : Type} {encIn : γ ↪ List Bool}
    {T : γ → OntTable} {validAugs : γ → List (List Bool)} {alive : γ → List Bool}
    {cspCheck : γ → FinConstraintSystem L → Bool} {bs : γ → List Bool}
    (hT : ComputableInPolyTime T encIn encOntTable)
    (hvalid : ComputableInPolyTime validAugs encIn (encList encBits))
    (halive : ComputableInPolyTime alive encIn encBits)
    (hcsp : ComputableInPolyTime (fun p : γ × FinConstraintSystem L => cspCheck p.1 p.2)
      (encPair encIn (encConstraintSystem v)) encBool)
    (hbs : ComputableInPolyTime bs encIn encBits) :
    ComputableInPolyTime
      (fun x => checkSetPatchedBits v (T x) (validAugs x) (alive x) (cspCheck x) (bs x))
      encIn encBool := by
  simp_rw [checkSetPatchedBits_eq]
  refine allWithInput (range.comp (computableInPolyTime_ontTable_nR.comp hT)) ?_
  have hx1 := fst encIn encUnary
  have hrIdx := snd encIn encUnary
  refine allWithInput (range.comp (computableInPolyTime_ontTable_n.comp (hT.comp hx1))) ?_
  have hq := fst (encPair encIn encUnary) encUnary
  have hi := snd (encPair encIn encUnary) encUnary
  have hx2 := hx1.comp hq
  have hT2 := hT.comp hx2
  have hn2 := computableInPolyTime_ontTable_n.comp hT2
  have hm2 := computableInPolyTime_ontTable_m.comp hT2
  have hcond := bitsGetDWithInput (hbs.comp hx2)
    (unary_add' (unary_add' (unary_mul' (unary_add' hn2 (const 1)) hm2)
      (unary_mul' (hrIdx.comp hq) hn2)) hi) false
  have hzip : ComputableInPolyTime
      (fun r : (γ × ℕ) × ℕ => (validAugs r.1.1).zip (alive r.1.1))
      (encPair (encPair encIn encUnary) encUnary) (encList (encPair encBits encBool)) :=
    (ComputableInPolyTime.zip encBits encBool).comp
      ((hvalid.comp hx2).prod (bitsToList.comp (halive.comp hx2)))
  have hany : ComputableInPolyTime
      (fun r : (γ × ℕ) × ℕ =>
        ((validAugs r.1.1).zip (alive r.1.1)).any fun p =>
          p.2 && checkPatchesBits v (T r.1.1) (cspCheck r.1.1) r.2 (bs r.1.1) p.1)
      (encPair (encPair encIn encUnary) encUnary) encBool := by
    refine anyWithInput hzip ?_
    have hr := fst (encPair (encPair encIn encUnary) encUnary) (encPair encBits encBool)
    have hp := snd (encPair (encPair encIn encUnary) encUnary) (encPair encBits encBool)
    have hcsp' : ComputableInPolyTime
        (fun q : (((γ × ℕ) × ℕ) × List Bool × Bool) × FinConstraintSystem L =>
          cspCheck q.1.1.1.1 q.2)
        (encPair (encPair (encPair (encPair encIn encUnary) encUnary) (encPair encBits encBool))
          (encConstraintSystem v)) encBool :=
      hcsp.comp (((hx2.comp hr).comp (fst _ _)).prod (snd _ _))
    have hpatch := computableInPolyTime_checkPatchesBits v
      (cspCheck := fun (q : ((γ × ℕ) × ℕ) × List Bool × Bool) cs => cspCheck q.1.1.1 cs)
      (hT := hT2.comp hr)
      (hcsp := hcsp')
      (hi := hi.comp hr) (hbs₁ := (hbs.comp hx2).comp hr) (hbs₂ := (fst encBits encBool).comp hp)
    exact bool_and' ((snd encBits encBool).comp hp) hpatch
  exact ite' hcond hany (const true)

/-- `matchABoxPathVar v` is polynomial-time. -/
theorem computableInPolyTime_matchABoxPathVar {L : Language.{0, 0}} (v : Vocabulary L) :
    ComputableInPolyTime
      (fun p : OntTable × List Bool × ℕ × (Bool × ℕ × ℕ) × ℕ =>
        matchABoxPathVar v p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encOntTable (encPair encBits (encPair encUnary
        (encPair (encPair encBool (encPair encUnary encUnary)) encUnary)))) encBool := by
  simp_rw [matchABoxPathVar_eq]
  let encSpec := encPair encBool (encPair encUnary encUnary)
  let encTail2 := encPair encUnary (encPair encSpec encUnary)
  let encTail1 := encPair encBits encTail2
  let encIn := encPair encOntTable encTail1
  have hT := fst encOntTable encTail1
  have htail1 := snd encOntTable encTail1
  have hab := (fst encBits encTail2).comp htail1
  have htail2 := (snd encBits encTail2).comp htail1
  have haIdx := (fst encUnary (encPair encSpec encUnary)).comp htail2
  have htail3 := (snd encUnary (encPair encSpec encUnary)).comp htail2
  have hspec := (fst encSpec encUnary).comp htail3
  have hu := (snd encSpec encUnary).comp htail3
  have hV := computableInPolyTime_localVarCount.comp hT
  have haugA := (computableInPolyTime_aboxAugSlice v).comp (hT.prod (hab.prod haIdx))
  have hcond := (fst encBool (encPair encUnary encUnary)).comp hspec
  have hrIdx := (fst encUnary encUnary).comp ((snd encBool (encPair encUnary encUnary)).comp hspec)
  have hfIdx := (snd encUnary encUnary).comp ((snd encBool (encPair encUnary encUnary)).comp hspec)
  have hthen1 : ComputableInPolyTime
      (fun p : OntTable × List Bool × ℕ × (Bool × ℕ × ℕ) × ℕ =>
        (List.range p.1.nI).any fun bIdx =>
          p.2.1.getD (p.1.nI * augBitLen v p.1 + p.2.2.2.1.2.1 * (p.1.nI * p.1.nI) +
            p.2.2.1 * p.1.nI + bIdx) false &&
          (p.2.2.2.2 == bIdx * localVarCount p.1 + p.2.2.2.1.2.2 * (p.1.n + 1)))
      encIn encBool := by
    refine anyWithInput (range.comp (computableInPolyTime_ontTable_nI.comp hT)) ?_
    have h1 := fst encIn encUnary
    have hb := snd encIn encUnary
    have hT1 := hT.comp h1
    have hnI1 := computableInPolyTime_ontTable_nI.comp hT1
    have hn1 := computableInPolyTime_ontTable_n.comp hT1
    have hbit := bitsGetDWithInput (hab.comp h1)
      (unary_add' (unary_add' (unary_add'
        (unary_mul' hnI1 ((computableInPolyTime_augBitLen v).comp hT1))
        (unary_mul' (hrIdx.comp h1) (unary_mul' hnI1 hnI1)))
        (unary_mul' (haIdx.comp h1) hnI1)) hb) false
    have heq := unary_beq (hu.comp h1)
      (unary_add' (unary_mul' hb (hV.comp h1))
        (unary_mul' (hfIdx.comp h1) (unary_add' hn1 (const 1))))
    exact bool_and' hbit heq
  have hthen2 : ComputableInPolyTime
      (fun p : OntTable × List Bool × ℕ × (Bool × ℕ × ℕ) × ℕ =>
        (List.range p.1.n).any fun j =>
          (aboxAugSlice v p.1 p.2.1 p.2.2.1).getD
            ((p.1.n + 1) * p.1.m + p.2.2.2.1.2.1 * p.1.n + j) false &&
          (p.2.2.2.2 == p.2.2.1 * localVarCount p.1 + p.2.2.2.1.2.2 * (p.1.n + 1) + (j + 1)))
      encIn encBool := by
    refine anyWithInput (range.comp (computableInPolyTime_ontTable_n.comp hT)) ?_
    have h1 := fst encIn encUnary
    have hj := snd encIn encUnary
    have hT1 := hT.comp h1
    have hn1 := computableInPolyTime_ontTable_n.comp hT1
    have hm1 := computableInPolyTime_ontTable_m.comp hT1
    have hbit := bitsGetDWithInput (haugA.comp h1)
      (unary_add' (unary_add' (unary_mul' (unary_add' hn1 (const 1)) hm1)
        (unary_mul' (hrIdx.comp h1) hn1)) hj) false
    have heq := unary_beq (hu.comp h1)
      (unary_add' (unary_add' (unary_mul' (haIdx.comp h1) (hV.comp h1))
        (unary_mul' (hfIdx.comp h1) (unary_add' hn1 (const 1))))
        (unary_add' hj (const 1)))
    exact bool_and' hbit heq
  have helse : ComputableInPolyTime
      (fun p : OntTable × List Bool × ℕ × (Bool × ℕ × ℕ) × ℕ =>
        p.2.2.2.2 == p.2.2.1 * localVarCount p.1 + p.2.2.2.1.2.2 * (p.1.n + 1))
      encIn encBool :=
    unary_beq hu (unary_add' (unary_mul' haIdx hV)
      (unary_mul' hfIdx (unary_add' (computableInPolyTime_ontTable_n.comp hT) (const 1))))
  exact ite' hcond (bool_or' hthen1 hthen2) helse

/-- `checkABoxBits v` is polynomial-time for any polynomial-time parameterized CSP checker. -/
theorem computableInPolyTime_checkABoxBits {L : Language.{0, 0}} (v : Vocabulary L)
    {γ : Type} {encIn : γ ↪ List Bool}
    {T : γ → OntTable} {survivors : γ → List (List Bool)}
    {cspCheck : γ → FinConstraintSystem L → Bool} {ab : γ → List Bool}
    (hT : ComputableInPolyTime T encIn encOntTable)
    (hsurv : ComputableInPolyTime survivors encIn (encList encBits))
    (hcsp : ComputableInPolyTime (fun p : γ × FinConstraintSystem L => cspCheck p.1 p.2)
      (encPair encIn (encConstraintSystem v)) encBool)
    (hab : ComputableInPolyTime ab encIn encBits) :
    ComputableInPolyTime (fun x => checkABoxBits v (T x) (survivors x) (cspCheck x) (ab x))
      encIn encBool := by
  simp_rw [checkABoxBits_eq]
  have hV := computableInPolyTime_localVarCount.comp hT
  have hVa := computableInPolyTime_aboxVarCount.comp hT
  have hcsA := (computableInPolyTime_aboxCSBits v).comp (hT.prod hab)
  have hnI := computableInPolyTime_ontTable_nI.comp hT
  have hrOff := unary_mul' hnI ((computableInPolyTime_augBitLen v).comp hT)
  have h1 : ComputableInPolyTime
      (fun x => (List.range (T x).nI).all fun aIdx =>
        (survivors x).any (· == aboxAugSlice v (T x) (ab x) aIdx)) encIn encBool := by
    refine allWithInput (range.comp hnI) ?_
    have hx := fst encIn encUnary
    have ha := snd encIn encUnary
    have hslice := (computableInPolyTime_aboxAugSlice v).comp
      ((hT.comp hx).prod ((hab.comp hx).prod ha))
    exact anyWithInput (hsurv.comp hx) (ComputableInPolyTime.beq (snd _ _) (hslice.comp (fst _ _)))
  have h2 : ComputableInPolyTime
      (fun x => checkCSComplete v (aboxVarCount (T x)) (aboxCSBits v (T x) (ab x)))
      encIn encBool :=
    (computableInPolyTime_checkCSComplete v).comp (hVa.prod hcsA)
  have h3 : ComputableInPolyTime
      (fun x => cspCheck x (csListOfBits v (aboxVarCount (T x)) (aboxCSBits v (T x) (ab x))))
      encIn encBool :=
    hcsp.comp (id'.prod ((computableInPolyTime_csListOfBits v).comp (hVa.prod hcsA)))
  have h4 : ComputableInPolyTime
      (fun x => (T x).aboxConceptIdxs.all fun ca =>
        (aboxAugSlice v (T x) (ab x) ca.2).getD ca.1 false) encIn encBool := by
    refine allWithInput (computableInPolyTime_ontTable_aboxConceptIdxs.comp hT) ?_
    have hx := fst encIn (encPair encUnary encUnary)
    have hca := snd encIn (encPair encUnary encUnary)
    have hslice := (computableInPolyTime_aboxAugSlice v).comp
      ((hT.comp hx).prod ((hab.comp hx).prod ((snd _ _).comp hca)))
    exact bitsGetDWithInput hslice ((fst _ _).comp hca) false
  have h5 : ComputableInPolyTime
      (fun x => (T x).aboxRoleIdxs.all fun rab =>
        (ab x).getD ((T x).nI * augBitLen v (T x) +
          rab.1 * ((T x).nI * (T x).nI) + rab.2.1 * (T x).nI + rab.2.2) false)
      encIn encBool := by
    let encTripleU := encPair encUnary (encPair encUnary encUnary)
    refine allWithInput (computableInPolyTime_ontTable_aboxRoleIdxs.comp hT) ?_
    have hx := fst encIn encTripleU
    have hrab := snd encIn encTripleU
    have hnI1 := hnI.comp hx
    exact bitsGetDWithInput (hab.comp hx)
      (unary_add' (unary_add' (unary_add' (hrOff.comp hx)
        (unary_mul' ((fst _ _).comp hrab) (unary_mul' hnI1 hnI1)))
        (unary_mul' ((fst _ _).comp ((snd _ _).comp hrab)) hnI1))
        ((snd _ _).comp ((snd _ _).comp hrab))) false
  have h6 : ComputableInPolyTime
      (fun x => (List.range (T x).nI).all fun aIdx =>
        (List.range (T x).nI).all fun bIdx =>
          (T x).exIdxs.all fun e =>
            if !(aboxAugSlice v (T x) (ab x) aIdx).getD e.1 false &&
                (ab x).getD ((T x).nI * augBitLen v (T x) +
                  e.2.1 * ((T x).nI * (T x).nI) + aIdx * (T x).nI + bIdx) false
            then !(aboxAugSlice v (T x) (ab x) bIdx).getD e.2.2 false
            else true) encIn encBool := by
    let encTripleU := encPair encUnary (encPair encUnary encUnary)
    refine allWithInput (range.comp hnI) ?_
    have hx1 := fst encIn encUnary
    have ha := snd encIn encUnary
    refine allWithInput (range.comp (hnI.comp hx1)) ?_
    have hq := fst (encPair encIn encUnary) encUnary
    have hb := snd (encPair encIn encUnary) encUnary
    refine allWithInput (computableInPolyTime_ontTable_exIdxs.comp (hT.comp (hx1.comp hq))) ?_
    have hr := fst (encPair (encPair encIn encUnary) encUnary) encTripleU
    have he := snd (encPair (encPair encIn encUnary) encUnary) encTripleU
    have hx2 := (hx1.comp hq).comp hr
    have ha2 := (ha.comp hq).comp hr
    have hb2 := hb.comp hr
    have hT2 := hT.comp hx2
    have hab2 := hab.comp hx2
    have hnI2 := hnI.comp hx2
    have haugA := (computableInPolyTime_aboxAugSlice v).comp (hT2.prod (hab2.prod ha2))
    have haugB := (computableInPolyTime_aboxAugSlice v).comp (hT2.prod (hab2.prod hb2))
    have hcond := bool_and'
      (bool_not.comp (bitsGetDWithInput haugA ((fst _ _).comp he) false))
      (bitsGetDWithInput hab2
        (unary_add' (unary_add' (unary_add' (hrOff.comp hx2)
          (unary_mul' ((fst _ _).comp ((snd _ _).comp he)) (unary_mul' hnI2 hnI2)))
          (unary_mul' ha2 hnI2)) hb2) false)
    have hthen := bool_not.comp
      (bitsGetDWithInput haugB ((snd _ _).comp ((snd _ _).comp he)) false)
    exact ite' hcond hthen (const true)
  have h7 : ComputableInPolyTime
      (fun x => (List.range (T x).nI).all fun aIdx =>
        let csLoc := augCSBits (T x) (aboxAugSlice v (T x) (ab x) aIdx)
        (List.finRange v.count).all fun p =>
          let offL := predOffset v (localVarCount (T x)) p
          let offA := predOffset v (aboxVarCount (T x)) p
          let k := v.arity p
          (List.range (localVarCount (T x) ^ k)).all fun idx =>
            if csLoc.getD (offL + idx) false then
              (aboxCSBits v (T x) (ab x)).getD
                (offA + encodeTuple (aboxVarCount (T x))
                  ((decodeTuple (localVarCount (T x)) k idx).map
                    (aIdx * localVarCount (T x) + ·))) false
            else true) encIn encBool := by
    refine allWithInput (range.comp hnI) ?_
    have hx1 := fst encIn encUnary
    have ha := snd encIn encUnary
    refine allConst (List.finRange v.count) fun p _ => ?_
    let k := v.arity p
    refine allWithInput (range.comp ((unary_pow k).comp (hV.comp hx1))) ?_
    have hq := fst (encPair encIn encUnary) encUnary
    have hidx := snd (encPair encIn encUnary) encUnary
    have hx2 := hx1.comp hq
    have ha2 := ha.comp hq
    have hT2 := hT.comp hx2
    have hV2 := hV.comp hx2
    have hVa2 := hVa.comp hx2
    have hcsLoc := computableInPolyTime_augCSBits.comp
      (hT2.prod ((computableInPolyTime_aboxAugSlice v).comp
        (hT2.prod ((hab.comp hx2).prod ha2))))
    have hcond := bitsGetDWithInput hcsLoc
      (unary_add' ((computableInPolyTime_predOffset v p).comp hV2) hidx) false
    have hmapped : ComputableInPolyTime
        (fun r : (γ × ℕ) × ℕ =>
          (decodeTuple (localVarCount (T r.1.1)) k r.2).map
            (r.1.2 * localVarCount (T r.1.1) + ·))
        (encPair (encPair encIn encUnary) encUnary) (encList encUnary) := by
      refine mapWithInput ((computableInPolyTime_decodeTuple k).comp (hV2.prod hidx)) ?_
      have hr := fst (encPair (encPair encIn encUnary) encUnary) encUnary
      have hu := snd (encPair (encPair encIn encUnary) encUnary) encUnary
      exact unary_add' (unary_mul' (ha2.comp hr) (hV2.comp hr)) hu
    have henc := computableInPolyTime_encodeTuple_fixed k hVa2 hmapped fun r => by
      simp [length_decodeTuple]
    have hthen := bitsGetDWithInput (hcsA.comp hx2)
      (unary_add' ((computableInPolyTime_predOffset v p).comp hVa2) henc) false
    exact ite' hcond hthen (const true)
  have h8 : ComputableInPolyTime
      (fun x => (List.range (T x).nI).all fun aIdx =>
        let augA := aboxAugSlice v (T x) (ab x) aIdx
        (List.finRange v.count).all fun p =>
          let offA := predOffset v (aboxVarCount (T x)) p
          let k := v.arity p
          (T x).cdIdxs.all fun e =>
            if e.2.1 == p.val && !augA.getD e.1 false then
              (List.range (aboxVarCount (T x) ^ k)).all fun idx =>
                if (aboxCSBits v (T x) (ab x)).getD (offA + idx) false then
                  !((decodeTuple (aboxVarCount (T x)) k idx).zip e.2.2).all fun us =>
                    matchABoxPathVar v (T x) (ab x) aIdx us.2 us.1
                else true
            else true) encIn encBool := by
    let encSpec := encPair encBool (encPair encUnary encUnary)
    let encCDIdx := encPair encUnary (encPair encUnary (encList encSpec))
    refine allWithInput (range.comp hnI) ?_
    have hx1 := fst encIn encUnary
    have ha := snd encIn encUnary
    refine allConst (List.finRange v.count) fun p _ => ?_
    let k := v.arity p
    refine allWithInput (computableInPolyTime_ontTable_cdIdxs.comp (hT.comp hx1)) ?_
    have hq := fst (encPair encIn encUnary) encCDIdx
    have he := snd (encPair encIn encUnary) encCDIdx
    have hx2 := hx1.comp hq
    have ha2 := ha.comp hq
    have haugA := (computableInPolyTime_aboxAugSlice v).comp
      ((hT.comp hx2).prod ((hab.comp hx2).prod ha2))
    have hcond := bool_and'
      (unary_beq ((fst _ _).comp ((snd _ _).comp he)) (const p.val))
      (bool_not.comp (bitsGetDWithInput haugA ((fst _ _).comp he) false))
    have hallIdx : ComputableInPolyTime
        (fun r : (γ × ℕ) × (ℕ × ℕ × List (Bool × ℕ × ℕ)) =>
          (List.range (aboxVarCount (T r.1.1) ^ k)).all fun idx =>
            if (aboxCSBits v (T r.1.1) (ab r.1.1)).getD
                (predOffset v (aboxVarCount (T r.1.1)) p + idx) false then
              !((decodeTuple (aboxVarCount (T r.1.1)) k idx).zip r.2.2.2).all fun us =>
                matchABoxPathVar v (T r.1.1) (ab r.1.1) r.1.2 us.2 us.1
            else true)
        (encPair (encPair encIn encUnary) encCDIdx) encBool := by
      refine allWithInput (range.comp ((unary_pow k).comp (hVa.comp hx2))) ?_
      have hr := fst (encPair (encPair encIn encUnary) encCDIdx) encUnary
      have hidx := snd (encPair (encPair encIn encUnary) encCDIdx) encUnary
      have hx3 := hx2.comp hr
      have ha3 := ha2.comp hr
      have hVa3 := hVa.comp hx3
      have hbit := bitsGetDWithInput (hcsA.comp hx3)
        (unary_add' ((computableInPolyTime_predOffset v p).comp hVa3) hidx) false
      have hzip : ComputableInPolyTime
          (fun s : ((γ × ℕ) × (ℕ × ℕ × List (Bool × ℕ × ℕ))) × ℕ =>
            (decodeTuple (aboxVarCount (T s.1.1.1)) k s.2).zip s.1.2.2.2)
          (encPair (encPair (encPair encIn encUnary) encCDIdx) encUnary)
          (encList (encPair encUnary encSpec)) :=
        (ComputableInPolyTime.zip encUnary encSpec).comp
          (((computableInPolyTime_decodeTuple k).comp (hVa3.prod hidx)).prod
            ((snd _ _).comp ((snd _ _).comp (he.comp hr))))
      have hallM : ComputableInPolyTime
          (fun s : ((γ × ℕ) × (ℕ × ℕ × List (Bool × ℕ × ℕ))) × ℕ =>
            ((decodeTuple (aboxVarCount (T s.1.1.1)) k s.2).zip s.1.2.2.2).all fun us =>
              matchABoxPathVar v (T s.1.1.1) (ab s.1.1.1) s.1.1.2 us.2 us.1)
          (encPair (encPair (encPair encIn encUnary) encCDIdx) encUnary) encBool := by
        refine allWithInput hzip ?_
        have hs := fst (encPair (encPair (encPair encIn encUnary) encCDIdx) encUnary)
          (encPair encUnary encSpec)
        have hus := snd (encPair (encPair (encPair encIn encUnary) encCDIdx) encUnary)
          (encPair encUnary encSpec)
        exact (computableInPolyTime_matchABoxPathVar v).comp
          ((hT.comp (hx3.comp hs)).prod
            ((hab.comp (hx3.comp hs)).prod
              ((ha3.comp hs).prod (((snd _ _).comp hus).prod ((fst _ _).comp hus)))))
      exact ite' hbit (bool_not.comp hallM) (const true)
    exact ite' hcond hallIdx (const true)
  have h9 : ComputableInPolyTime
      (fun x => (List.range (T x).nI).all fun aIdx =>
        (List.range (localVarCount (T x))).all fun w =>
          varInCSBits v (aboxVarCount (T x)) (aboxCSBits v (T x) (ab x))
              (aIdx * localVarCount (T x) + w) ==
            varInCSBits v (localVarCount (T x))
              (augCSBits (T x) (aboxAugSlice v (T x) (ab x) aIdx)) w)
      encIn encBool := by
    refine allWithInput (range.comp hnI) ?_
    have hx1 := fst encIn encUnary
    have ha := snd encIn encUnary
    refine allWithInput (range.comp (hV.comp hx1)) ?_
    have hq := fst (encPair encIn encUnary) encUnary
    have hw := snd (encPair encIn encUnary) encUnary
    have hx2 := hx1.comp hq
    have ha2 := ha.comp hq
    have hT2 := hT.comp hx2
    have hV2 := hV.comp hx2
    have hcsLoc := computableInPolyTime_augCSBits.comp
      (hT2.prod ((computableInPolyTime_aboxAugSlice v).comp
        (hT2.prod ((hab.comp hx2).prod ha2))))
    have hL := (computableInPolyTime_varInCSBits v).comp
      ((hVa.comp hx2).prod ((hcsA.comp hx2).prod (unary_add' (unary_mul' ha2 hV2) hw)))
    have hR := (computableInPolyTime_varInCSBits v).comp (hV2.prod (hcsLoc.prod hw))
    exact ComputableInPolyTime.beq hL hR
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (bool_and' h1 h2) h3) h4) h5) h6) h7) h8) h9

end Papers.arxiv_2405_19096
