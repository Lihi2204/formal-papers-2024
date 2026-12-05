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

public import Papers.arxiv_2405_19096.SingAssertions

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Polynomial-Time Reduction for Additional Singleton Predicates (`theo:feature-assertions`)

This module proves polynomial-time computability of `singToFeatOntology` and combines it with
`singToFeatOntology_equiv` (`SingAssertions.lean`) to establish **Theorem 3**
(`theo:feature-assertions`, `main.tex:713-715`).

## Main results

* `computableInPolyTime_singToFeatOntology`: `singToFeatOntology v k₀ dnf encD` is computable in
  polynomial time.
* `theorem_feature_assertions`: **Theorem 3** (`theo:feature-assertions`, `main.tex:713-715`),
  `PolyTimeReducible (encSingOntology v encD) (encFeatOntology v encD) (ConsistentSing D)
  (ConsistentFeat D)`.
-/

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

public section

namespace Papers.arxiv_2405_19096

private theorem computableInPolyTime_idxOfByEnc {D : Type} (encD : D ↪ List Bool) :
    ComputableInPolyTime (fun p : List D × D => idxOfByEnc encD p.1 p.2)
      (encPair (encList encD) encD) encNat := by
  have hL := fst (encList encD) encD
  have hZ := (zipIdx encD).comp hL
  have hTest : ComputableInPolyTime
      (fun q : (List D × D) × (D × ℕ) => encD q.2.1 == encD q.1.2)
      (encPair (encPair (encList encD) encD) (encPair encD encUnary)) encBool := by
    have h1 : ComputableInPolyTime (fun q : (List D × D) × (D × ℕ) => encD q.2.1)
        (encPair (encPair (encList encD) encD) (encPair encD encUnary)) encBits :=
      (of_eq (encIn := encD) (encOut := encBits) fun _ => rfl).comp
        ((fst encD encUnary).comp (snd (encPair (encList encD) encD) (encPair encD encUnary)))
    have h2 : ComputableInPolyTime (fun q : (List D × D) × (D × ℕ) => encD q.1.2)
        (encPair (encPair (encList encD) encD) (encPair encD encUnary)) encBits :=
      (of_eq (encIn := encD) (encOut := encBits) fun _ => rfl).comp
        ((snd (encList encD) encD).comp (fst (encPair (encList encD) encD) (encPair encD encUnary)))
    exact h1.beq h2
  have hFind : ComputableInPolyTime
      (fun p : List D × D => p.1.zipIdx.find? fun q => encD q.1 == encD p.2)
      (encPair (encList encD) encD) (encOption (encPair encD encUnary)) :=
    findWithInput hZ hTest
  have hUnary : ComputableInPolyTime
      (fun p : List D × D =>
        (p.1.zipIdx.find? (fun q => encD q.1 == encD p.2)).elim p.1.length (fun q => q.2))
      (encPair (encList encD) encD) encUnary :=
    optionElimWithInput hFind ((length_list encD).comp hL)
      ((snd encD encUnary).comp (snd (encPair (encList encD) encD) (encPair encD encUnary)))
  exact (unary_to_binary.comp hUnary).of_enc_eq fun p => by rw [idxOfByEnc_eq]; rfl

private theorem computableInPolyTime_eqFeatConcept {L : Language.{0, 0}} (v : Vocabulary L)
    (k₀ : ℕ) (dnf : List (List (PosAtom2 L))) :
    ComputableInPolyTime (fun p : ℕ × ℕ => eqFeatConcept v k₀ dnf p.1 p.2)
      (encPair encNat encNat) (encConcept v) := by
  have hAnd := computableInPolyTime_concept_and v
  have hOr := computableInPolyTime_concept_or v
  have hClause : ∀ cl : List (PosAtom2 L),
      ComputableInPolyTime
        (fun p : ℕ × ℕ => bigAnd (cl.map fun a =>
          Concept.existsCD a.arity a.pred (fun i => .feat (if a.vars i = 0 then p.1 else p.2))))
        (encPair encNat encNat) (encConcept v) := by
    intro cl
    induction cl with
    | nil =>
      exact (const (encIn := encPair encNat encNat) (encOut := encConcept v)
        (Concept.top (L := L))).of_enc_eq fun _ => by simp
    | cons a rest ih =>
      have ha : ComputableInPolyTime
          (fun p : ℕ × ℕ => Concept.existsCD a.arity a.pred
            (fun i => .feat (if a.vars i = 0 then p.1 else p.2)))
          (encPair encNat encNat) (encConcept v) := by
        refine computableInPolyTime_concept_existsCD_fixed v a.pred ?_
        have hmap : ComputableInPolyTime
            (fun p : ℕ × ℕ => (List.finRange a.arity).map fun i =>
              FeaturePath.feat (if a.vars i = 0 then p.1 else p.2))
            (encPair encNat encNat) (encList encFeaturePath) :=
          mapConst (List.finRange a.arity) fun i _ =>
            if h0 : a.vars i = 0 then
              (computableInPolyTime_featurePath_feat.comp (fst encNat encNat)).of_enc_eq
                fun _ => by simp [h0]
            else
              (computableInPolyTime_featurePath_feat.comp (snd encNat encNat)).of_enc_eq
                fun _ => by simp [h0]
        exact hmap.of_enc_eq fun p => by
          congr 1; apply List.ext_getElem <;> simp
      cases rest with
      | nil => exact ha.of_enc_eq fun _ => by simp
      | cons a₂ rest' => exact (hAnd.comp (ha.prod ih)).of_enc_eq fun _ => by simp
  have hDNF : ∀ d : List (List (PosAtom2 L)),
      ComputableInPolyTime
        (fun p : ℕ × ℕ => bigOr (d.map fun cl =>
          bigAnd (cl.map fun a =>
            Concept.existsCD a.arity a.pred (fun i => .feat (if a.vars i = 0 then p.1 else p.2)))))
        (encPair encNat encNat) (encConcept v) := by
    intro d
    induction d with
    | nil =>
      exact (const (encIn := encPair encNat encNat) (encOut := encConcept v)
        (Concept.neg (L := L) .top)).of_enc_eq fun _ => by simp
    | cons cl rest ih =>
      cases rest with
      | nil => exact (hClause cl).of_enc_eq fun _ => by simp
      | cons cl₂ rest' => exact (hOr.comp ((hClause cl).prod ih)).of_enc_eq fun _ => by simp
  exact (hAnd.comp (((computableInPolyTime_existsFeatTop v k₀).comp (snd encNat encNat)).prod
    (hDNF dnf))).of_enc_eq fun p => by rw [eqFeatConcept_eq]; rfl

private theorem computableInPolyTime_propRoleConcept {L : Language.{0, 0}} (v : Vocabulary L)
    (dnf : List (List (PosAtom2 L))) :
    ComputableInPolyTime (fun p : ℕ × ℕ => propRoleConcept dnf p.1 p.2)
      (encPair encNat encNat) (encConcept v) := by
  have hAnd := computableInPolyTime_concept_and v
  have hOr := computableInPolyTime_concept_or v
  have hClause : ∀ cl : List (PosAtom2 L),
      ComputableInPolyTime
        (fun p : ℕ × ℕ => bigAnd (cl.map fun a =>
          Concept.forallCD a.arity a.pred
            (fun i => if a.vars i = 0 then .feat p.1 else .roleFeat p.2 p.1)))
        (encPair encNat encNat) (encConcept v) := by
    intro cl
    induction cl with
    | nil =>
      exact (const (encIn := encPair encNat encNat) (encOut := encConcept v)
        (Concept.top (L := L))).of_enc_eq fun _ => by simp
    | cons a rest ih =>
      have ha : ComputableInPolyTime
          (fun p : ℕ × ℕ => Concept.forallCD a.arity a.pred
            (fun i => if a.vars i = 0 then .feat p.1 else .roleFeat p.2 p.1))
          (encPair encNat encNat) (encConcept v) := by
        refine computableInPolyTime_concept_forallCD_fixed v a.pred ?_
        have hmap : ComputableInPolyTime
            (fun p : ℕ × ℕ => (List.finRange a.arity).map fun i =>
              if a.vars i = 0 then FeaturePath.feat p.1 else FeaturePath.roleFeat p.2 p.1)
            (encPair encNat encNat) (encList encFeaturePath) :=
          mapConst (List.finRange a.arity) fun i _ =>
            if h0 : a.vars i = 0 then
              (computableInPolyTime_featurePath_feat.comp (fst encNat encNat)).of_enc_eq
                fun _ => by simp [h0]
            else
              (computableInPolyTime_featurePath_roleFeat.comp
                ((snd encNat encNat).prod (fst encNat encNat))).of_enc_eq
                fun _ => by simp [h0]
        exact hmap.of_enc_eq fun p => by
          congr 1; apply List.ext_getElem <;> simp
      cases rest with
      | nil => exact ha.of_enc_eq fun _ => by simp
      | cons a₂ rest' => exact (hAnd.comp (ha.prod ih)).of_enc_eq fun _ => by simp
  have hDNF : ∀ d : List (List (PosAtom2 L)),
      ComputableInPolyTime
        (fun p : ℕ × ℕ => bigOr (d.map fun cl =>
          bigAnd (cl.map fun a =>
            Concept.forallCD a.arity a.pred
              (fun i => if a.vars i = 0 then .feat p.1 else .roleFeat p.2 p.1))))
        (encPair encNat encNat) (encConcept v) := by
    intro d
    induction d with
    | nil =>
      exact (const (encIn := encPair encNat encNat) (encOut := encConcept v)
        (Concept.neg (L := L) .top)).of_enc_eq fun _ => by simp
    | cons cl rest ih =>
      cases rest with
      | nil => exact (hClause cl).of_enc_eq fun _ => by simp
      | cons cl₂ rest' => exact (hOr.comp ((hClause cl).prod ih)).of_enc_eq fun _ => by simp
  exact (hDNF dnf).of_enc_eq fun p => by rw [propRoleConcept_eq]

private theorem computableInPolyTime_singTokenExtract {D : Type} (encD : D ↪ List Bool) :
    ComputableInPolyTime (singTokenRoles (D := D)) (encSingConceptToken encD) (encList encNat) ∧
    ComputableInPolyTime (singTokenFeats (D := D)) (encSingConceptToken encD) (encList encNat) ∧
    ComputableInPolyTime (singTokenConsts (D := D)) (encSingConceptToken encD) (encList encD) := by
  have hTokDecomp : ComputableInPolyTime
      (fun tok : ConceptToken => (tok.tag, (tok.argNat, tok.argPaths)))
      encConceptToken (encPair (encFinEnum (Fin 9)) (encPair encNat (encList encFeaturePath))) :=
    id'.of_enc_eq fun tok => by rw [encConceptToken_apply]
  have hTag := (fst (encFinEnum (Fin 9)) (encPair encNat (encList encFeaturePath))).comp hTokDecomp
  have hArgNat := (fst encNat (encList encFeaturePath)).comp
    ((snd (encFinEnum (Fin 9)) (encPair encNat (encList encFeaturePath))).comp hTokDecomp)
  have hArgPaths := (snd encNat (encList encFeaturePath)).comp
    ((snd (encFinEnum (Fin 9)) (encPair encNat (encList encFeaturePath))).comp hTokDecomp)
  have hFPToSum : ComputableInPolyTime featurePathEquiv encFeaturePath
      (encSum encNat (encPair encNat encNat)) :=
    id'.of_enc_eq fun p => by rw [encFeaturePath_apply]
  have hFPRoles : ComputableInPolyTime FeaturePath.roles encFeaturePath (encList encNat) := by
    have hL : ComputableInPolyTime (fun _ : ℕ => ([] : List ℕ)) encNat (encList encNat) := const []
    have hR : ComputableInPolyTime (fun q : ℕ × ℕ => [q.1]) (encPair encNat encNat)
        (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp ((fst encNat encNat).prod (const []))
    exact ((sumElim hL hR).comp hFPToSum).of_enc_eq fun p => by cases p <;> simp
  have hFPFeat : ComputableInPolyTime FeaturePath.featName encFeaturePath encNat :=
    ((sumElim (id' (encIn := encNat)) (snd encNat encNat)).comp hFPToSum).of_enc_eq
      fun p => by cases p <;> simp
  have hSingTokToSum : ComputableInPolyTime (id : SingConceptToken D → _)
      (encSingConceptToken encD)
      (encSum encConceptToken (encPair encBool (encPair encFeaturePath encD))) :=
    id'.of_enc_eq fun t => by rw [encSingConceptToken_apply]; rfl
  refine ⟨?_, ?_, ?_⟩
  · have hInl : ComputableInPolyTime
        (fun tok : ConceptToken => singTokenRoles (D := D) (.inl tok))
        encConceptToken (encList encNat) :=
      (ite' (bool_or' (hTag.beq (const (5 : Fin 9))) (hTag.beq (const (6 : Fin 9))))
        ((ComputableInPolyTime.cons encNat).comp (hArgNat.prod (const [])))
        (ite' (bool_or' (hTag.beq (const (7 : Fin 9))) (hTag.beq (const (8 : Fin 9))))
          ((flatten encNat).comp ((map hFPRoles).comp hArgPaths))
          (const []))).of_enc_eq fun tok => by rw [singTokenRoles_inl]; rfl
    have hInr : ComputableInPolyTime
        (fun q : Bool × FeaturePath × D => q.2.1.roles)
        (encPair encBool (encPair encFeaturePath encD)) (encList encNat) :=
      hFPRoles.comp ((fst encFeaturePath encD).comp (snd encBool (encPair encFeaturePath encD)))
    exact ((sumElim hInl hInr).comp hSingTokToSum).of_enc_eq fun t => by
      rcases t with tok | ⟨b, p, c⟩ <;> simp
  · have hInl : ComputableInPolyTime
        (fun tok : ConceptToken => singTokenFeats (D := D) (.inl tok))
        encConceptToken (encList encNat) :=
      (ite' (bool_or' (hTag.beq (const (7 : Fin 9))) (hTag.beq (const (8 : Fin 9))))
        ((map hFPFeat).comp hArgPaths) (const [])).of_enc_eq fun tok => by
          rw [singTokenFeats_inl]; rfl
    have hInr : ComputableInPolyTime
        (fun q : Bool × FeaturePath × D => [q.2.1.featName])
        (encPair encBool (encPair encFeaturePath encD)) (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp
        ((hFPFeat.comp ((fst encFeaturePath encD).comp
          (snd encBool (encPair encFeaturePath encD)))).prod (const []))
    exact ((sumElim hInl hInr).comp hSingTokToSum).of_enc_eq fun t => by
      rcases t with tok | ⟨b, p, c⟩ <;> simp
  · have hInl : ComputableInPolyTime (fun _ : ConceptToken => ([] : List D))
        encConceptToken (encList encD) := const []
    have hInr : ComputableInPolyTime
        (fun q : Bool × FeaturePath × D => [q.2.2])
        (encPair encBool (encPair encFeaturePath encD)) (encList encD) :=
      (ComputableInPolyTime.cons encD).comp
        (((snd encFeaturePath encD).comp (snd encBool (encPair encFeaturePath encD))).prod
          (const []))
    exact ((sumElim hInl hInr).comp hSingTokToSum).of_enc_eq fun t => by
      rcases t with tok | ⟨b, p, c⟩ <;> simp

private theorem computableInPolyTime_transSingToken {L : Language.{0, 0}} (v : Vocabulary L)
    (k₀ : ℕ) (dnf : List (List (PosAtom2 L))) {D : Type} (encD : D ↪ List Bool) :
    ComputableInPolyTime
      (fun q : (ℕ × List D) × SingConceptToken D =>
        transSingToken v k₀ dnf encD q.1.1 q.1.2 q.2)
      (encPair (encPair encNat (encList encD)) (encSingConceptToken encD))
      (encList encConceptToken) := by
  let encPar := encPair encNat (encList encD)
  have hSingTokToSum : ComputableInPolyTime (id : SingConceptToken D → _)
      (encSingConceptToken encD)
      (encSum encConceptToken (encPair encBool (encPair encFeaturePath encD))) :=
    id'.of_enc_eq fun t => by rw [encSingConceptToken_apply]; rfl
  have hFPToSum : ComputableInPolyTime featurePathEquiv encFeaturePath
      (encSum encNat (encPair encNat encNat)) :=
    id'.of_enc_eq fun p => by rw [encFeaturePath_apply]
  have hInl : ComputableInPolyTime (fun q : (ℕ × List D) × ConceptToken => [q.2])
      (encPair encPar encConceptToken) (encList encConceptToken) :=
    (ComputableInPolyTime.cons encConceptToken).comp
      ((snd encPar encConceptToken).prod (const []))
  have hInr : ComputableInPolyTime
      (fun q : (ℕ × List D) × (Bool × FeaturePath × D) =>
        let fc := q.1.1 + idxOfByEnc encD q.1.2 q.2.2.2
        (if q.2.1 then transForallSing v k₀ dnf fc q.2.2.1
          else transExistsSing v k₀ dnf fc q.2.2.1).toRPN v)
      (encPair encPar (encPair encBool (encPair encFeaturePath encD)))
      (encList encConceptToken) := by
    let encR := encPair encBool (encPair encFeaturePath encD)
    have hPar := fst encPar encR
    have hR := snd encPar encR
    have hFB := (fst encNat (encList encD)).comp hPar
    have hCs := (snd encNat (encList encD)).comp hPar
    have hB := (fst encBool (encPair encFeaturePath encD)).comp hR
    have hP := (fst encFeaturePath encD).comp ((snd encBool (encPair encFeaturePath encD)).comp hR)
    have hC := (snd encFeaturePath encD).comp ((snd encBool (encPair encFeaturePath encD)).comp hR)
    have hFc := binary_add' hFB ((computableInPolyTime_idxOfByEnc encD).comp (hCs.prod hC))
    have hEqF := computableInPolyTime_eqFeatConcept v k₀ dnf
    have hExTop := computableInPolyTime_existsFeatTop v k₀
    have hNeg := computableInPolyTime_concept_neg v
    have hOr := computableInPolyTime_concept_or v
    have hExR := computableInPolyTime_concept_existsRole v
    have hAllR := computableInPolyTime_concept_forallRole v
    have hExP : ComputableInPolyTime (fun z : ℕ × FeaturePath => transExistsSing v k₀ dnf z.1 z.2)
        (encPair encNat encFeaturePath) (encConcept v) := by
      have hL : ComputableInPolyTime (fun z : ℕ × ℕ => eqFeatConcept v k₀ dnf z.1 z.2)
          (encPair encNat encNat) (encConcept v) := hEqF
      have hR' : ComputableInPolyTime
          (fun z : ℕ × (ℕ × ℕ) => Concept.existsRole z.2.1 (eqFeatConcept v k₀ dnf z.1 z.2.2))
          (encPair encNat (encPair encNat encNat)) (encConcept v) :=
        hExR.comp (((fst encNat encNat).comp (snd encNat (encPair encNat encNat))).prod
          (hEqF.comp ((fst encNat (encPair encNat encNat)).prod
            ((snd encNat encNat).comp (snd encNat (encPair encNat encNat))))))
      exact ((sumElimSnd (left := fun fc f => eqFeatConcept v k₀ dnf fc f)
        (right := fun fc (rf : ℕ × ℕ) => Concept.existsRole rf.1 (eqFeatConcept v k₀ dnf fc rf.2))
        hL hR').comp ((fst encNat encFeaturePath).prod
          (hFPToSum.comp (snd encNat encFeaturePath)))).of_enc_eq fun z => by
            rcases z with ⟨fc, f | ⟨r, f⟩⟩ <;> simp
    have hAllP : ComputableInPolyTime
        (fun z : ℕ × FeaturePath => transForallSing v k₀ dnf z.1 z.2)
        (encPair encNat encFeaturePath) (encConcept v) := by
      have hL : ComputableInPolyTime
          (fun z : ℕ × ℕ => Concept.or (.neg (existsFeatTop v k₀ z.2))
            (eqFeatConcept v k₀ dnf z.1 z.2))
          (encPair encNat encNat) (encConcept v) :=
        hOr.comp ((hNeg.comp (hExTop.comp (snd encNat encNat))).prod hEqF)
      have hR' : ComputableInPolyTime
          (fun z : ℕ × (ℕ × ℕ) => Concept.forallRole z.2.1
            (.or (.neg (existsFeatTop v k₀ z.2.2)) (eqFeatConcept v k₀ dnf z.1 z.2.2)))
          (encPair encNat (encPair encNat encNat)) (encConcept v) :=
        have hfc1 := fst encNat (encPair encNat encNat)
        have hr1 := (fst encNat encNat).comp (snd encNat (encPair encNat encNat))
        have hf1 := (snd encNat encNat).comp (snd encNat (encPair encNat encNat))
        hAllR.comp (hr1.prod (hOr.comp ((hNeg.comp (hExTop.comp hf1)).prod
          (hEqF.comp (hfc1.prod hf1)))))
      exact ((sumElimSnd
        (left := fun fc f =>
          Concept.or (.neg (existsFeatTop v k₀ f)) (eqFeatConcept v k₀ dnf fc f))
        (right := fun fc (rf : ℕ × ℕ) => Concept.forallRole rf.1
          (.or (.neg (existsFeatTop v k₀ rf.2)) (eqFeatConcept v k₀ dnf fc rf.2)))
        hL hR').comp ((fst encNat encFeaturePath).prod
          (hFPToSum.comp (snd encNat encFeaturePath)))).of_enc_eq fun z => by
            rcases z with ⟨fc, f | ⟨r, f⟩⟩ <;> simp
    have hConcept := ite' hB (hAllP.comp (hFc.prod hP)) (hExP.comp (hFc.prod hP))
    exact (computableInPolyTime_conceptToRPN v).comp hConcept
  exact ((sumElimSnd (left := fun (_ : ℕ × List D) (tok : ConceptToken) => [tok])
    (right := fun (par : ℕ × List D) (r : Bool × FeaturePath × D) =>
      let fc := par.1 + idxOfByEnc encD par.2 r.2.2
      (if r.1 then transForallSing v k₀ dnf fc r.2.1
        else transExistsSing v k₀ dnf fc r.2.1).toRPN v)
    hInl hInr).comp ((fst encPar (encSingConceptToken encD)).prod
      (hSingTokToSum.comp (snd encPar (encSingConceptToken encD))))).of_enc_eq fun q => by
        rcases q with ⟨⟨fb, cs⟩, tok | ⟨b, p, c⟩⟩
        · simp
        · cases b <;> simp

/-- Polynomial-time computability of `singToFeatOntology`. -/
theorem computableInPolyTime_singToFeatOntology {L : Language.{0, 0}} (v : Vocabulary L)
    (k₀ : ℕ) (dnf : List (List (PosAtom2 L))) {D : Type} (encD : D ↪ List Bool) :
    ComputableInPolyTime (singToFeatOntology v k₀ dnf encD)
      (encSingOntology v encD) (encFeatOntology v encD) := by
  have ⟨hTokRoles, hTokFeats, hTokConsts⟩ := computableInPolyTime_singTokenExtract encD
  have hOPair : ComputableInPolyTime
      (fun O : SingOntology L D => (O.abox, O.tbox))
      (encSingOntology v encD)
      (encPair (encList (encSingABoxAssertion v encD)) (encList (encSingGCI v encD))) :=
    id'.of_enc_eq fun O => by rw [encSingOntology_apply]
  have hABox := (fst (encList (encSingABoxAssertion v encD))
    (encList (encSingGCI v encD))).comp hOPair
  have hTBox := (snd (encList (encSingABoxAssertion v encD))
    (encList (encSingGCI v encD))).comp hOPair
  have hCRPN : ComputableInPolyTime (SingConcept.toRPN v (D := D))
      (encSingConcept v encD) (encList (encSingConceptToken encD)) :=
    id'.of_enc_eq fun C => by rw [encSingConcept_apply]
  have hGCIPair : ComputableInPolyTime (fun g : SingGCI L D => (g.lhs, g.rhs))
      (encSingGCI v encD) (encPair (encSingConcept v encD) (encSingConcept v encD)) :=
    id'.of_enc_eq fun g => by rw [encSingGCI_apply]
  have hABoxSum : ComputableInPolyTime
      (fun α : SingABoxAssertion L D => match α with
        | .concept C a => Sum.inl (C, a)
        | .role r a b => Sum.inr (r, (a, b)))
      (encSingABoxAssertion v encD)
      (encSum (encPair (encSingConcept v encD) encNat) (encPair encNat (encPair encNat encNat))) :=
    id'.of_enc_eq fun α => by
      cases α with
      | concept C a => rw [encSingABoxAssertion_concept]
      | role r a b => rw [encSingABoxAssertion_role]
  have hRoles : ComputableInPolyTime (singOntRoles v (D := D))
      (encSingOntology v encD) (encList encNat) := by
    have hA : ComputableInPolyTime
        (fun α : SingABoxAssertion L D => match α with
          | .concept C _ => (C.toRPN v).flatMap singTokenRoles
          | .role r _ _ => [r])
        (encSingABoxAssertion v encD) (encList encNat) := by
      have hL := (flatten encNat).comp
        ((map hTokRoles).comp (hCRPN.comp (fst (encSingConcept v encD) encNat)))
      have hR := (ComputableInPolyTime.cons encNat).comp
        ((fst encNat (encPair encNat encNat)).prod (const []))
      exact ((sumElim hL hR).comp hABoxSum).of_enc_eq fun α => by cases α <;> rfl
    have hG : ComputableInPolyTime
        (fun g : SingGCI L D =>
          (g.lhs.toRPN v).flatMap singTokenRoles ++ (g.rhs.toRPN v).flatMap singTokenRoles)
        (encSingGCI v encD) (encList encNat) :=
      have hLhs := hCRPN.comp
        ((fst (encSingConcept v encD) (encSingConcept v encD)).comp hGCIPair)
      have hRhs := hCRPN.comp
        ((snd (encSingConcept v encD) (encSingConcept v encD)).comp hGCIPair)
      (listAppend encNat).comp
        (((flatten encNat).comp ((map hTokRoles).comp hLhs)).prod
          ((flatten encNat).comp ((map hTokRoles).comp hRhs)))
    exact ((listAppend encNat).comp
      (((flatten encNat).comp ((map hA).comp hABox)).prod
        ((flatten encNat).comp ((map hG).comp hTBox)))).of_enc_eq fun O => by
          rw [singOntRoles_eq]; rfl
  have hFeats : ComputableInPolyTime (singOntFeats v (D := D))
      (encSingOntology v encD) (encList encNat) := by
    have hA : ComputableInPolyTime
        (fun α : SingABoxAssertion L D => match α with
          | .concept C _ => (C.toRPN v).flatMap singTokenFeats
          | .role _ _ _ => [])
        (encSingABoxAssertion v encD) (encList encNat) := by
      have hL := (flatten encNat).comp
        ((map hTokFeats).comp (hCRPN.comp (fst (encSingConcept v encD) encNat)))
      exact ((sumElim hL (const [])).comp hABoxSum).of_enc_eq fun α => by cases α <;> rfl
    have hG : ComputableInPolyTime
        (fun g : SingGCI L D =>
          (g.lhs.toRPN v).flatMap singTokenFeats ++ (g.rhs.toRPN v).flatMap singTokenFeats)
        (encSingGCI v encD) (encList encNat) :=
      have hLhs := hCRPN.comp
        ((fst (encSingConcept v encD) (encSingConcept v encD)).comp hGCIPair)
      have hRhs := hCRPN.comp
        ((snd (encSingConcept v encD) (encSingConcept v encD)).comp hGCIPair)
      (listAppend encNat).comp
        (((flatten encNat).comp ((map hTokFeats).comp hLhs)).prod
          ((flatten encNat).comp ((map hTokFeats).comp hRhs)))
    exact ((listAppend encNat).comp
      (((flatten encNat).comp ((map hA).comp hABox)).prod
        ((flatten encNat).comp ((map hG).comp hTBox)))).of_enc_eq fun O => by
          rw [singOntFeats_eq]; rfl
  have hConsts : ComputableInPolyTime (singOntConsts v (D := D))
      (encSingOntology v encD) (encList encD) := by
    have hA : ComputableInPolyTime
        (fun α : SingABoxAssertion L D => match α with
          | .concept C _ => (C.toRPN v).flatMap singTokenConsts
          | .role _ _ _ => [])
        (encSingABoxAssertion v encD) (encList encD) := by
      have hL := (flatten encD).comp
        ((map hTokConsts).comp (hCRPN.comp (fst (encSingConcept v encD) encNat)))
      exact ((sumElim hL (const [])).comp hABoxSum).of_enc_eq fun α => by cases α <;> rfl
    have hG : ComputableInPolyTime
        (fun g : SingGCI L D =>
          (g.lhs.toRPN v).flatMap singTokenConsts ++ (g.rhs.toRPN v).flatMap singTokenConsts)
        (encSingGCI v encD) (encList encD) :=
      have hLhs := hCRPN.comp
        ((fst (encSingConcept v encD) (encSingConcept v encD)).comp hGCIPair)
      have hRhs := hCRPN.comp
        ((snd (encSingConcept v encD) (encSingConcept v encD)).comp hGCIPair)
      (listAppend encD).comp
        (((flatten encD).comp ((map hTokConsts).comp hLhs)).prod
          ((flatten encD).comp ((map hTokConsts).comp hRhs)))
    exact ((listAppend encD).comp
      (((flatten encD).comp ((map hA).comp hABox)).prod
        ((flatten encD).comp ((map hG).comp hTBox)))).of_enc_eq fun O => by
          rw [singOntConsts_eq]; rfl
  have hInds : ComputableInPolyTime (singOntInds (L := L) (D := D))
      (encSingOntology v encD) (encList encNat) := by
    have hA : ComputableInPolyTime
        (fun α : SingABoxAssertion L D => match α with
          | .concept _ a => [a]
          | .role _ a b => [a, b])
        (encSingABoxAssertion v encD) (encList encNat) := by
      have hL := (ComputableInPolyTime.cons encNat).comp
        ((snd (encSingConcept v encD) encNat).prod (const []))
      have hR := (ComputableInPolyTime.cons encNat).comp
        (((fst encNat encNat).comp (snd encNat (encPair encNat encNat))).prod
          ((ComputableInPolyTime.cons encNat).comp
            (((snd encNat encNat).comp (snd encNat (encPair encNat encNat))).prod (const []))))
      exact ((sumElim hL hR).comp hABoxSum).of_enc_eq fun α => by cases α <;> rfl
    exact ((ComputableInPolyTime.cons encNat).comp
      ((const 0).prod ((flatten encNat).comp ((map hA).comp hABox)))).of_enc_eq fun O => by
        rw [singOntInds_eq]; rfl
  have hFBase : ComputableInPolyTime (fun O : SingOntology L D => (singOntFeats v O).sum + 1)
      (encSingOntology v encD) encNat :=
    binary_add' (binary_sum.comp hFeats) (const 1)
  have hTransC : ComputableInPolyTime
      (fun q : SingOntology L D × SingConcept L D =>
        transSingConcept v k₀ dnf encD ((singOntFeats v q.1).sum + 1) (singOntConsts v q.1) q.2)
      (encPair (encSingOntology v encD) (encSingConcept v encD)) (encConcept v) := by
    have hflat : ComputableInPolyTime
        (fun q : SingOntology L D × SingConcept L D =>
          (q.2.toRPN v).flatMap
            (transSingToken v k₀ dnf encD ((singOntFeats v q.1).sum + 1) (singOntConsts v q.1)))
        (encPair (encSingOntology v encD) (encSingConcept v encD)) (encList encConceptToken) :=
      flatMapWith (encP := encPair encNat (encList encD))
        (encA := encSingConceptToken encD) (encB := encConceptToken)
        (computableInPolyTime_transSingToken v k₀ dnf encD)
        ((hFBase.prod hConsts).comp (fst (encSingOntology v encD) (encSingConcept v encD)))
        (hCRPN.comp (snd (encSingOntology v encD) (encSingConcept v encD)))
    exact hflat.of_enc_eq fun q => by
      rw [encConcept_apply, toRPN_transSingConcept]
  have hABox' : ComputableInPolyTime
      (fun O : SingOntology L D =>
        let fBase := (singOntFeats v O).sum + 1
        let consts := singOntConsts v O
        O.abox.map fun
          | .concept C a => ABoxAssertion.concept (transSingConcept v k₀ dnf encD fBase consts C) a
          | .role r a b => ABoxAssertion.role r a b)
      (encSingOntology v encD) (encList (encABoxAssertion v)) := by
    refine mapWithInput hABox ?_
    have hL : ComputableInPolyTime
        (fun q : SingOntology L D × (SingConcept L D × ℕ) =>
          ABoxAssertion.concept
            (transSingConcept v k₀ dnf encD ((singOntFeats v q.1).sum + 1)
              (singOntConsts v q.1) q.2.1) q.2.2)
        (encPair (encSingOntology v encD) (encPair (encSingConcept v encD) encNat))
        (encABoxAssertion v) :=
      (computableInPolyTime_aboxConcept_mk v).comp
        ((hTransC.comp ((fst _ _).prod ((fst _ _).comp (snd _ _)))).prod
          ((snd _ _).comp (snd _ _)))
    have hR : ComputableInPolyTime
        (fun q : SingOntology L D × (ℕ × ℕ × ℕ) =>
          ABoxAssertion.role (L := L) q.2.1 q.2.2.1 q.2.2.2)
        (encPair (encSingOntology v encD) (encPair encNat (encPair encNat encNat)))
        (encABoxAssertion v) :=
      (computableInPolyTime_aboxRole_mk v).comp (snd _ _)
    exact ((sumElimSnd
      (left := fun (O : SingOntology L D) (ca : SingConcept L D × ℕ) =>
        ABoxAssertion.concept
          (transSingConcept v k₀ dnf encD ((singOntFeats v O).sum + 1)
            (singOntConsts v O) ca.1) ca.2)
      (right := fun (_ : SingOntology L D) (rab : ℕ × ℕ × ℕ) =>
        ABoxAssertion.role (L := L) rab.1 rab.2.1 rab.2.2)
      hL hR).comp ((fst _ _).prod (hABoxSum.comp (snd _ _)))).of_enc_eq fun q => by
        rcases q with ⟨O, α⟩
        cases α <;> rfl
  have hTBoxOrig : ComputableInPolyTime
      (fun O : SingOntology L D =>
        let fBase := (singOntFeats v O).sum + 1
        let consts := singOntConsts v O
        O.tbox.map fun g =>
          GCI.mk (transSingConcept v k₀ dnf encD fBase consts g.lhs)
            (transSingConcept v k₀ dnf encD fBase consts g.rhs))
      (encSingOntology v encD) (encList (encGCI v)) := by
    refine mapWithInput hTBox ?_
    have hO := fst (encSingOntology v encD) (encSingGCI v encD)
    have hg := hGCIPair.comp (snd (encSingOntology v encD) (encSingGCI v encD))
    exact (computableInPolyTime_gci_mk v).comp
      ((hTransC.comp (hO.prod ((fst _ _).comp hg))).prod
        (hTransC.comp (hO.prod ((snd _ _).comp hg))))
  have hRangeC : ComputableInPolyTime
      (fun O : SingOntology L D => List.range (singOntConsts v O).length)
      (encSingOntology v encD) (encList encUnary) :=
    range.comp ((length_list encD).comp hConsts)
  have hTBoxTot : ComputableInPolyTime
      (fun O : SingOntology L D =>
        let fBase := (singOntFeats v O).sum + 1
        (List.range (singOntConsts v O).length).map fun i =>
          GCI.mk .top (existsFeatTop v k₀ (fBase + i)))
      (encSingOntology v encD) (encList (encGCI v)) := by
    refine mapWithInput hRangeC ?_
    have hfc := binary_add' (hFBase.comp (fst (encSingOntology v encD) encUnary))
      (unary_to_binary.comp (snd (encSingOntology v encD) encUnary))
    exact (computableInPolyTime_gci_mk v).comp
      ((const (Concept.top (L := L))).prod ((computableInPolyTime_existsFeatTop v k₀).comp hfc))
  have hTBoxProp : ComputableInPolyTime
      (fun O : SingOntology L D =>
        let fBase := (singOntFeats v O).sum + 1
        let roles := singOntRoles v O
        (List.range (singOntConsts v O).length).flatMap fun i =>
          roles.map fun r => GCI.mk .top (propRoleConcept dnf (fBase + i) r))
      (encSingOntology v encD) (encList (encGCI v)) := by
    refine flatMapWithInput hRangeC ?_
    refine mapWithInput (hRoles.comp (fst (encSingOntology v encD) encUnary)) ?_
    have hOi := fst (encPair (encSingOntology v encD) encUnary) encNat
    have hr := snd (encPair (encSingOntology v encD) encUnary) encNat
    have hfc := binary_add'
      (hFBase.comp ((fst (encSingOntology v encD) encUnary).comp hOi))
      (unary_to_binary.comp ((snd (encSingOntology v encD) encUnary).comp hOi))
    exact (computableInPolyTime_gci_mk v).comp
      ((const (Concept.top (L := L))).prod
        ((computableInPolyTime_propRoleConcept v dnf).comp (hfc.prod hr)))
  have hFeatAsserts : ComputableInPolyTime
      (fun O : SingOntology L D =>
        let fBase := (singOntFeats v O).sum + 1
        let inds := singOntInds O
        (singOntConsts v O).zipIdx.flatMap fun p =>
          inds.map fun a => FeatAssertion.mk (fBase + p.2) a p.1)
      (encSingOntology v encD) (encList (encFeatAssertion encD)) := by
    refine flatMapWithInput ((zipIdx encD).comp hConsts) ?_
    refine mapWithInput (hInds.comp (fst (encSingOntology v encD) (encPair encD encUnary))) ?_
    have hOp := fst (encPair (encSingOntology v encD) (encPair encD encUnary)) encNat
    have ha := snd (encPair (encSingOntology v encD) (encPair encD encUnary)) encNat
    have hO := (fst (encSingOntology v encD) (encPair encD encUnary)).comp hOp
    have hp := (snd (encSingOntology v encD) (encPair encD encUnary)).comp hOp
    have hfc := binary_add' (hFBase.comp hO)
      (unary_to_binary.comp ((snd encD encUnary).comp hp))
    have hc := (fst encD encUnary).comp hp
    exact (computableInPolyTime_featAssertion_mk encD).comp (hfc.prod (ha.prod hc))
  have hTBoxAll := (listAppend (encGCI v)).comp
    (((listAppend (encGCI v)).comp (hTBoxOrig.prod hTBoxTot)).prod hTBoxProp)
  have hOnt := (computableInPolyTime_ontology_mk v).comp (hABox'.prod hTBoxAll)
  exact ((computableInPolyTime_featOntology_mk v encD).comp
    (hOnt.prod hFeatAsserts)).of_enc_eq fun O => by rw [singToFeatOntology_eq]; rfl

/-- **Theorem 3 (`theo:feature-assertions`, `main.tex:713-715`)**: for any $\omega$-admissible
concrete domain $\mathfrak{D}$, ontology consistency in $\mathcal{ALC}(\mathfrak{D})$ with
additional singleton predicates polynomially reduces to ontology consistency in
$\mathcal{ALC}(\mathfrak{D})$ with feature assertions. -/
theorem theorem_feature_assertions {L : Language.{0, 0}} (v : Vocabulary L) {D : Type}
    [L.Structure D] (encD : D ↪ List Bool) (hdom : IsOmegaAdmissible v D) :
    PolyTimeReducible (encSingOntology v encD) (encFeatOntology v encD)
      (ConsistentSing D) (ConsistentFeat D) := by
  obtain ⟨k₀, P₀⟩ := hdom.sig.nonemptySig.some
  have hk₀ : 1 ≤ k₀ := by
    by_contra hlt
    have hk0 : k₀ = 0 := by omega
    subst hk0
    exact hdom.sig.noNullary.false P₀
  obtain ⟨dnf, hdnf⟩ := exists_posDNF_eq v hdom.sig hdom.patchwork.jepd hdom.patchwork.jd
  exact ⟨singToFeatOntology v k₀ dnf encD,
    computableInPolyTime_singToFeatOntology v k₀ dnf encD,
    singToFeatOntology_equiv v hk₀ ⟨P₀⟩ hdom.patchwork.jepd hdnf encD⟩

end Papers.arxiv_2405_19096
