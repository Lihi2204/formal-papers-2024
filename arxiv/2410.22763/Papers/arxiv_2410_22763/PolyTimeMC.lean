module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Logical Dynamics of Knowing and Forgetting", arXiv:2410.22763,
   https://arxiv.org/abs/2410.22763, DOI: https://doi.org/10.4204/EPTCS.409.12. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22763.QFreeEval
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Polynomial-Time Model Checking for Quantifier-Free Epistemic Skill Logics

Proves polynomial-time computability of the two-pass bitmask evaluator `valQFree` from `QFreeEval`,
establishing Section 3.2 of Xiaolong Liang and Yì N. Wáng, *Epistemic Skills: Logical Dynamics of
Knowing and Forgetting* (`arXiv:2410.22763`, EPTCS 409, 2024):

* Lemma `lem:mc-el` (`example.tex:627`): model checking for the basic language `L` is in `P`.
* Lemma `thm:complexity` (`example.tex:651`): model checking for every group-knowledge sublanguage
  `L_X` (`X ⊆ {C, D, E, F}`) is in `P`.
* Theorem (`example.tex:733`): model checking for every quantifier-free dynamic sublanguage `L_X`
  (`X ⊆ {C, D, E, F, +, -, =, ≡}`) is in `P`.

## Main results

* `Papers.arxiv_2410_22763.modelChecking_qfree_mem_P`: for every `ops ⊆ qfreeOps`,
  `ModelChecking ops ∈ P encModelCheckingInstance`.
* `Papers.arxiv_2410_22763.modelChecking_basic_mem_P`: Lemma `lem:mc-el`.
* `Papers.arxiv_2410_22763.modelChecking_group_mem_P`: Lemma `thm:complexity`.
* `Papers.arxiv_2410_22763.modelChecking_dynamic_mem_P`: Theorem (`example.tex:733`).
-/

public section

namespace Papers.arxiv_2410_22763

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime FinFormula

/-! ### Polynomial-time computability of `valQFree` -/

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem computableInPolyTime_listContains {l : γ → List ℕ} {a : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat))
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime (fun x => (l x).contains (a x)) encIn encBool := by
  have h : ComputableInPolyTime (fun x => (l x).any (· == a x)) encIn encBool :=
    anyWithInput hl (ComputableInPolyTime.beq (snd _ _) (ha.comp (fst _ _)))
  refine h.of_enc_eq fun x => congrArg encBool ?_
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, beq_iff_eq, List.contains_iff_mem, exists_eq_right]

private theorem computableInPolyTime_tokenAgents :
    ComputableInPolyTime tokenAgents FinFormula.encFinToken (encList encNat) := by
  change ComputableInPolyTime tokenAgents
    (encPair (encFinEnum (Fin 15)) (encPair encNat (encPair encNat (encList encNat))))
    (encList encNat)
  refine ComputableInPolyTime.finite_cases (tag := fun t : FinToken => t.1)
    (branch := fun tag t => tokenAgents (tag, t.2))
    (tagEncoding := encFinEnum (Fin 15)) (fst _ _) fun tag => ?_
  fin_cases tag <;> simp only [tokenAgents_eq_match] <;> fun_prop

private theorem computableInPolyTime_tokenSkills :
    ComputableInPolyTime tokenSkills FinFormula.encFinToken (encList encNat) := by
  change ComputableInPolyTime tokenSkills
    (encPair (encFinEnum (Fin 15)) (encPair encNat (encPair encNat (encList encNat))))
    (encList encNat)
  refine ComputableInPolyTime.finite_cases (tag := fun t : FinToken => t.1)
    (branch := fun tag t => tokenSkills (tag, t.2))
    (tagEncoding := encFinEnum (Fin 15)) (fst _ _) fun tag => ?_
  fin_cases tag <;> simp only [tokenSkills_eq_match] <;> fun_prop

attribute [local fun_prop] computableInPolyTime_tokenAgents computableInPolyTime_tokenSkills

private theorem computableInPolyTime_agentPool :
    ComputableInPolyTime (fun x : ModelCheckingInstance => agentPool x.model x.formula)
      encModelCheckingInstance (encList encNat) := by
  simp only [agentPool_eq_append]; fun_prop

private theorem computableInPolyTime_skillPool :
    ComputableInPolyTime (fun x : ModelCheckingInstance => skillPool x.model x.formula)
      encModelCheckingInstance (encList encNat) := by
  simp only [skillPool_eq_append]; fun_prop

private theorem computableInPolyTime_initCapBits :
    ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × FinModel => initCapBits p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encNat)) encFinModel) encBits := by
  let E := encPair (encPair (encList encNat) (encList encNat)) encFinModel
  have hlenA : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × FinModel => p.1.1.length) E encUnary :=
    (length_list _).comp ((fst _ _).comp (fst _ _))
  have hlenS : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × FinModel => p.1.2.length) E encUnary :=
    (length_list _).comp ((snd _ _).comp (fst _ _))
  have hrange : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × FinModel => List.range (p.1.1.length * p.1.2.length))
      E (encList encUnary) :=
    range.comp (unary_mul' hlenA hlenS)
  have hbody : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × FinModel) × ℕ =>
        let a := q.1.1.1.getD (q.2 / q.1.1.2.length) 0
        let s := q.1.1.2.getD (q.2 % q.1.1.2.length) 0
        q.1.2.caps.any fun p => p.1 == a && p.2.contains s)
      (encPair E encUnary) encBool := by
    have ha : ComputableInPolyTime
        (fun q : ((List ℕ × List ℕ) × FinModel) × ℕ => q.1.1.1.getD (q.2 / q.1.1.2.length) 0)
        (encPair E encUnary) encNat :=
      listGetDWithInput ((fst _ _).comp ((fst _ _).comp (fst _ _)))
        (unary_div' (snd _ _) (hlenS.comp (fst _ _))) 0
    have hs : ComputableInPolyTime
        (fun q : ((List ℕ × List ℕ) × FinModel) × ℕ => q.1.1.2.getD (q.2 % q.1.1.2.length) 0)
        (encPair E encUnary) encNat :=
      listGetDWithInput ((snd _ _).comp ((fst _ _).comp (fst _ _)))
        (unary_mod' (snd _ _) (hlenS.comp (fst _ _))) 0
    refine anyWithInput (encFinModel_caps_polyTime ((snd _ _).comp (fst _ _))) ?_
    have heq1 : ComputableInPolyTime
        (fun r : (((List ℕ × List ℕ) × FinModel) × ℕ) × (ℕ × List ℕ) =>
          r.2.1 == r.1.1.1.1.getD (r.1.2 / r.1.1.1.2.length) 0)
        (encPair (encPair E encUnary) (encPair encNat (encList encNat))) encBool :=
      ComputableInPolyTime.beq ((fst _ _).comp (snd _ _)) (ha.comp (fst _ _))
    have heq2 : ComputableInPolyTime
        (fun r : (((List ℕ × List ℕ) × FinModel) × ℕ) × (ℕ × List ℕ) =>
          r.2.2.contains (r.1.1.1.2.getD (r.1.2 % r.1.1.1.2.length) 0))
        (encPair (encPair E encUnary) (encPair encNat (encList encNat))) encBool :=
      computableInPolyTime_listContains ((snd _ _).comp (snd _ _)) (hs.comp (fst _ _))
    exact bool_and.comp (heq1.prod heq2)
  exact listToBits.comp (mapWithInput hrange hbody)

private theorem computableInPolyTime_getCapBit :
    ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × List Bool) × (ℕ × ℕ) =>
        getCapBit p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encList encNat) (encList encNat)) encBits)
        (encPair encNat encUnary)) encBool := by
  simp only [getCapBit_eq_ite]
  have hmem : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × List Bool) × (ℕ × ℕ) => decide (p.2.1 ∈ p.1.1.1))
      (encPair (encPair (encPair (encList encNat) (encList encNat)) encBits)
        (encPair encNat encUnary)) encBool := by
    have h : ComputableInPolyTime
        (fun p : ((List ℕ × List ℕ) × List Bool) × (ℕ × ℕ) => p.1.1.1.any (· == p.2.1))
        (encPair (encPair (encPair (encList encNat) (encList encNat)) encBits)
          (encPair encNat encUnary)) encBool :=
      anyWithInput ((fst _ _).comp ((fst _ _).comp (fst _ _)))
        (ComputableInPolyTime.beq (snd _ _) (((fst _ _).comp (snd _ _)).comp (fst _ _)))
    refine h.of_enc_eq fun p => congrArg encBool ?_
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq, exists_eq_right]
  have hidx : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × List Bool) × (ℕ × ℕ) =>
        p.1.1.1.idxOf p.2.1 * p.1.1.2.length + p.2.2)
      (encPair (encPair (encPair (encList encNat) (encList encNat)) encBits)
        (encPair encNat encUnary)) encUnary := by
    fun_prop
  exact hmem.ite'
    (bitsGetDWithInput ((snd _ _).comp (fst _ _)) hidx false)
    (const false)

private theorem computableInPolyTime_stepCapBits_body :
    ComputableInPolyTime
      (fun r : (((List ℕ × List ℕ) × List Bool) × FinToken) × ℕ =>
        let A₀ := r.1.1.1.1
        let S₀ := r.1.1.1.2
        let c := r.1.1.2
        let t := r.1.2
        let pos := r.2
        let tag := t.1.val
        let target := t.2.2.1
        let src := t.2.1
        let S := t.2.1 :: t.2.2.2
        let i := pos / S₀.length
        let k := pos % S₀.length
        if A₀.getD i 0 == target then
          if tag == 8 then c.getD pos false || S.contains (S₀.getD k 0)
          else if tag == 9 then c.getD pos false && !(S.contains (S₀.getD k 0))
          else if tag == 10 then S.contains (S₀.getD k 0)
          else getCapBit A₀ S₀ c src k
        else c.getD pos false)
      (encPair (encPair (encPair (encPair (encList encNat) (encList encNat)) encBits)
        FinFormula.encFinToken) encUnary) encBool := by
  let E := encPair (encPair (encList encNat) (encList encNat)) encBits
  let QT := ((List ℕ × List ℕ) × List Bool) × FinToken
  let Q := encPair E FinFormula.encFinToken
  let RT := QT × ℕ
  let R := encPair Q encUnary
  have hlenS : ComputableInPolyTime (fun r : RT => r.1.1.1.2.length) R encUnary :=
    (length_list _).comp ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have htagR : ComputableInPolyTime (fun r : RT => r.1.2.1.val) R encUnary :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 15)) (encOut := encUnary)
      Fin.val).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
  have hgetC : ComputableInPolyTime (fun r : RT => r.1.1.2.getD r.2 false) R encBool :=
    bitsGetDWithInput ((snd _ _).comp ((fst _ _).comp (fst _ _))) (snd _ _) false
  have hcond : ComputableInPolyTime
      (fun r : RT => r.1.1.1.1.getD (r.2 / r.1.1.1.2.length) 0 == r.1.2.2.2.1) R encBool :=
    ComputableInPolyTime.beq
      (listGetDWithInput ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
        (unary_div' (snd _ _) hlenS) 0)
      ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))))
  have hScont : ComputableInPolyTime
      (fun r : RT =>
        (r.1.2.2.1 :: r.1.2.2.2.2).contains (r.1.1.1.2.getD (r.2 % r.1.1.1.2.length) 0))
      R encBool := by
    have hS : ComputableInPolyTime (fun r : RT => r.1.2.2.1 :: r.1.2.2.2.2) R (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp
        (((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))).prod
          ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _))))))
    have hs : ComputableInPolyTime
        (fun r : RT => r.1.1.1.2.getD (r.2 % r.1.1.1.2.length) 0) R encNat :=
      listGetDWithInput ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
        (unary_mod' (snd _ _) hlenS) 0
    exact computableInPolyTime_listContains hS hs
  have hlearn : ComputableInPolyTime
      (fun r : RT => getCapBit r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2.2.1 (r.2 % r.1.1.1.2.length))
      R encBool :=
    computableInPolyTime_getCapBit.comp
      ((((fst _ _).comp (fst _ _))).prod
        (((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))).prod
          (unary_mod' (snd _ _) hlenS)))
  have h10 : ComputableInPolyTime
      (fun r : RT =>
        if r.1.2.1.val == 10 then
          (r.1.2.2.1 :: r.1.2.2.2.2).contains (r.1.1.1.2.getD (r.2 % r.1.1.1.2.length) 0)
        else getCapBit r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2.2.1 (r.2 % r.1.1.1.2.length))
      R encBool :=
    (ComputableInPolyTime.beq htagR (const 10)).ite' hScont hlearn
  have h9 : ComputableInPolyTime
      (fun r : RT =>
        if r.1.2.1.val == 9 then
          r.1.1.2.getD r.2 false &&
            !((r.1.2.2.1 :: r.1.2.2.2.2).contains (r.1.1.1.2.getD (r.2 % r.1.1.1.2.length) 0))
        else if r.1.2.1.val == 10 then
          (r.1.2.2.1 :: r.1.2.2.2.2).contains (r.1.1.1.2.getD (r.2 % r.1.1.1.2.length) 0)
        else getCapBit r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2.2.1 (r.2 % r.1.1.1.2.length))
      R encBool :=
    (ComputableInPolyTime.beq htagR (const 9)).ite'
      (bool_and.comp (hgetC.prod (bool_not.comp hScont))) h10
  have h8 : ComputableInPolyTime
      (fun r : RT =>
        if r.1.2.1.val == 8 then
          r.1.1.2.getD r.2 false ||
            (r.1.2.2.1 :: r.1.2.2.2.2).contains (r.1.1.1.2.getD (r.2 % r.1.1.1.2.length) 0)
        else if r.1.2.1.val == 9 then
          r.1.1.2.getD r.2 false &&
            !((r.1.2.2.1 :: r.1.2.2.2.2).contains (r.1.1.1.2.getD (r.2 % r.1.1.1.2.length) 0))
        else if r.1.2.1.val == 10 then
          (r.1.2.2.1 :: r.1.2.2.2.2).contains (r.1.1.1.2.getD (r.2 % r.1.1.1.2.length) 0)
        else getCapBit r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2.2.1 (r.2 % r.1.1.1.2.length))
      R encBool :=
    (ComputableInPolyTime.beq htagR (const 8)).ite'
      (bool_or.comp (hgetC.prod hScont)) h9
  exact hcond.ite' h8 hgetC

private theorem computableInPolyTime_stepCapBits :
    ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List Bool) × FinToken =>
        stepCapBits q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encList encNat) (encList encNat)) encBits)
        FinFormula.encFinToken) encBits := by
  let E := encPair (encPair (encList encNat) (encList encNat)) encBits
  let QT := ((List ℕ × List ℕ) × List Bool) × FinToken
  let Q := encPair E FinFormula.encFinToken
  simp only [stepCapBits_eq_ite]
  have htag : ComputableInPolyTime (fun q : QT => q.2.1.val) Q encUnary :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 15)) (encOut := encUnary)
      Fin.val).comp ((fst _ _).comp (snd _ _))
  have hisUpd : ComputableInPolyTime
      (fun q : QT => q.2.1.val == 8 || q.2.1.val == 9 || q.2.1.val == 10 || q.2.1.val == 11)
      Q encBool :=
    bool_or.comp ((bool_or.comp ((bool_or.comp
      ((ComputableInPolyTime.beq htag (const 8)).prod
        (ComputableInPolyTime.beq htag (const 9)))).prod
      (ComputableInPolyTime.beq htag (const 10)))).prod
      (ComputableInPolyTime.beq htag (const 11)))
  have hlenA : ComputableInPolyTime (fun q : QT => q.1.1.1.length) Q encUnary :=
    (length_list _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hlenS : ComputableInPolyTime (fun q : QT => q.1.1.2.length) Q encUnary :=
    (length_list _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hrange : ComputableInPolyTime
      (fun q : QT => List.range (q.1.1.1.length * q.1.1.2.length)) Q (encList encUnary) :=
    range.comp (unary_mul' hlenA hlenS)
  exact hisUpd.ite'
    (listToBits.comp (mapWithInput hrange computableInPolyTime_stepCapBits_body))
    ((snd _ _).comp (fst _ _))

private theorem computableInPolyTime_edgeContains :
    ComputableInPolyTime
      (fun p : FinModel × (ℕ × ℕ × ℕ) => edgeContains p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encFinModel (encPair encUnary (encPair encUnary encNat))) encBool := by
  let E := encPair encFinModel (encPair encUnary (encPair encUnary encNat))
  let E' := encPair E (encPair encNat (encPair encNat (encList encNat)))
  simp only [edgeContains_eq_any]
  refine anyWithInput (encFinModel_edges_polyTime (fst _ _)) ?_
  have hw : ComputableInPolyTime (fun p : (FinModel × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × List ℕ) => p.1.2.1)
      E' encNat :=
    unary_to_binary.comp (((fst _ _).comp (snd _ _)).comp (fst _ _))
  have hu : ComputableInPolyTime
      (fun p : (FinModel × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × List ℕ) => p.1.2.2.1) E' encNat :=
    unary_to_binary.comp (((fst _ _).comp ((snd _ _).comp (snd _ _))).comp (fst _ _))
  have hs : ComputableInPolyTime
      (fun p : (FinModel × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × List ℕ) => p.1.2.2.2) E' encNat :=
    ((snd _ _).comp ((snd _ _).comp (snd _ _))).comp (fst _ _)
  have ht1 : ComputableInPolyTime (fun p : (FinModel × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × List ℕ) => p.2.1)
      E' encNat := (fst _ _).comp (snd _ _)
  have ht2 : ComputableInPolyTime
      (fun p : (FinModel × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × List ℕ) => p.2.2.1) E' encNat :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have ht3 : ComputableInPolyTime
      (fun p : (FinModel × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × List ℕ) => p.2.2.2) E' (encList encNat) :=
    (snd _ _).comp ((snd _ _).comp (snd _ _))
  exact bool_and.comp
    ((bool_or.comp
      ((bool_and.comp ((ComputableInPolyTime.beq ht1 hw).prod
        (ComputableInPolyTime.beq ht2 hu))).prod
        (bool_and.comp ((ComputableInPolyTime.beq ht1 hu).prod
          (ComputableInPolyTime.beq ht2 hw))))).prod
      (computableInPolyTime_listContains ht3 hs))

private theorem computableInPolyTime_capSubEdge :
    ComputableInPolyTime
      (fun p : (FinModel × (List ℕ × List ℕ) × List Bool) × (ℕ × ℕ × ℕ) =>
        capSubEdge p.1.1 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encFinModel (encPair (encPair (encList encNat) (encList encNat)) encBits))
        (encPair encNat (encPair encUnary encUnary))) encBool := by
  let P := encPair
    (encPair encFinModel (encPair (encPair (encList encNat) (encList encNat)) encBits))
    (encPair encNat (encPair encUnary encUnary))
  let PT := (FinModel × (List ℕ × List ℕ) × List Bool) × (ℕ × ℕ × ℕ)
  simp only [capSubEdge_eq_all]
  have hS : ComputableInPolyTime (fun p : PT => List.range p.1.2.1.2.length)
      P (encList encUnary) :=
    range.comp ((length_list _).comp ((snd _ _).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))))
  refine allWithInput hS ?_
  have hbit : ComputableInPolyTime
      (fun r : PT × ℕ => getCapBit r.1.1.2.1.1 r.1.1.2.1.2 r.1.1.2.2 r.1.2.1 r.2)
      (encPair P encUnary) encBool :=
    computableInPolyTime_getCapBit.comp
      ((((snd _ _).comp ((fst _ _).comp (fst _ _)))).prod
        ((((fst _ _).comp ((snd _ _).comp (fst _ _)))).prod (snd _ _)))
  have hedge : ComputableInPolyTime
      (fun r : PT × ℕ =>
        edgeContains r.1.1.1 r.1.2.2.1 r.1.2.2.2 (r.1.1.2.1.2.getD r.2 0))
      (encPair P encUnary) encBool :=
    computableInPolyTime_edgeContains.comp
      ((((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod
        ((((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _))))).prod
          ((((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _))))).prod
            (listGetDWithInput
              ((snd _ _).comp ((fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))))
              (snd _ _) 0))))
  exact bool_or.comp ((bool_not.comp hbit).prod hedge)

private theorem computableInPolyTime_fieldSubEdge :
    ComputableInPolyTime
      (fun p : (FinModel × (List ℕ × List ℕ) × List Bool) × (List ℕ × ℕ × ℕ) =>
        fieldSubEdge p.1.1 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encFinModel (encPair (encPair (encList encNat) (encList encNat)) encBits))
        (encPair (encList encNat) (encPair encUnary encUnary))) encBool := by
  let P := encPair
    (encPair encFinModel (encPair (encPair (encList encNat) (encList encNat)) encBits))
    (encPair (encList encNat) (encPair encUnary encUnary))
  let PT := (FinModel × (List ℕ × List ℕ) × List Bool) × (List ℕ × ℕ × ℕ)
  simp only [fieldSubEdge_eq_all]
  have hS : ComputableInPolyTime (fun p : PT => List.range p.1.2.1.2.length)
      P (encList encUnary) :=
    range.comp ((length_list _).comp ((snd _ _).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))))
  refine allWithInput hS ?_
  have hall : ComputableInPolyTime
      (fun r : PT × ℕ => r.1.2.1.all fun a => getCapBit r.1.1.2.1.1 r.1.1.2.1.2 r.1.1.2.2 a r.2)
      (encPair P encUnary) encBool :=
    allWithInput ((fst _ _).comp ((snd _ _).comp (fst _ _)))
      (computableInPolyTime_getCapBit.comp
        ((((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))).prod
          ((snd _ _).prod ((snd _ _).comp (fst _ _)))))
  have hedge : ComputableInPolyTime
      (fun r : PT × ℕ =>
        edgeContains r.1.1.1 r.1.2.2.1 r.1.2.2.2 (r.1.1.2.1.2.getD r.2 0))
      (encPair P encUnary) encBool :=
    computableInPolyTime_edgeContains.comp
      ((((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod
        ((((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _))))).prod
          ((((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _))))).prod
            (listGetDWithInput
              ((snd _ _).comp ((fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))))
              (snd _ _) 0))))
  exact bool_or.comp ((bool_not.comp hall).prod hedge)

/-- `transClosure` is computable in polynomial time (unary `n`, raw-bit adjacency matrix). -/
theorem computableInPolyTime_transClosure :
    ComputableInPolyTime (fun p : ℕ × List Bool => transClosure p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hstep : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ =>
      tcStep q.1.1.1 q.1.1.2 q.1.2)
      (encPair (encPair (encPair encUnary encBits) encBits) encUnary) encBits := by
    have h1 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ =>
        tcStep q.1.1.1 q.1.1.2 q.1.2)
        (encPair (encPair (encPair encUnary encBits) encBits) encUnary) (encList encBool) := by
      simp only [tcStep_eq_map]; fun_prop
    exact ComputableInPolyTime.listToBits.comp h1
  have hB : PolyBounded (fun p : ℕ × List Bool => (encPair encUnary encBits p).length)
      (fun p => p.1 * p.1 + p.2.length) := by
    have h1 : PolyBounded (fun p : ℕ × List Bool => (encPair encUnary encBits p).length)
        (fun p => p.1) := (ComputableInPolyTime.fst encUnary encBits).polyBounded
    have h2 : PolyBounded (fun p : ℕ × List Bool => (encPair encUnary encBits p).length)
        (fun p => p.2.length) := by
      simpa [encBits_apply] using (ComputableInPolyTime.snd encUnary encBits).polyBounded_length
    exact (h1.mul h1).add h2
  refine ComputableInPolyTime.foldlWith
    (par := id) (list := fun p : ℕ × List Bool => List.range p.1)
    (init := fun p : ℕ × List Bool => p.2)
    (step := fun p r _ => tcStep p.1 p.2 r)
    (by fun_prop) (by fun_prop) (by fun_prop) hstep hB fun p i _ => ?_
  simp only [encBits_apply]
  cases i with
  | zero => simp
  | succ k =>
    have hlen : (((List.range p.1).take (k + 1)).foldl (fun r _ => tcStep p.1 p.2 r) p.2).length =
        p.1 * p.1 ∨
      (((List.range p.1).take (k + 1)).foldl (fun r _ => tcStep p.1 p.2 r) p.2).length =
        p.2.length := by
      cases h : ((List.range p.1).take (k + 1)) with
      | nil => right; simp
      | cons a l =>
        have hlast : ∀ (l : List ℕ) (r : List Bool),
            (l.foldl (fun r _ => tcStep p.1 p.2 r) r).length = p.1 * p.1 ∨
            (l.foldl (fun r _ => tcStep p.1 p.2 r) r).length = r.length := by
          intro l
          induction l with
          | nil => intro r; exact Or.inr rfl
          | cons _ t ih =>
            intro r
            rcases ih (tcStep p.1 p.2 r) with h1 | h2
            · exact Or.inl h1
            · exact Or.inl (h2.trans (by simp [tcStep_eq_map]))
        exact hlast (a :: l) p.2
    dsimp only [id]
    rcases hlen with h1 | h2 <;> omega

attribute [local fun_prop] computableInPolyTime_transClosure

private theorem computableInPolyTime_computeCapsAt :
    ComputableInPolyTime (fun x : ModelCheckingInstance => computeCapsAt x.model x.formula)
      encModelCheckingInstance (encList encBits) := by
  let parFn : ModelCheckingInstance → List ℕ × List ℕ :=
    fun x => (agentPool x.model x.formula, skillPool x.model x.formula)
  have hpar : ComputableInPolyTime parFn encModelCheckingInstance
      (encPair (encList encNat) (encList encNat)) :=
    computableInPolyTime_agentPool.prod computableInPolyTime_skillPool
  have hstep : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × (List (List Bool) × List (List Bool))) × FinToken =>
        pass1Step q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encList encNat) (encList encNat))
        (encPair (encList encBits) (encList encBits))) FinFormula.encFinToken)
      (encPair (encList encBits) (encList encBits)) := by
    let E1 := encPair (encPair (encList encNat) (encList encNat))
      (encPair (encList encBits) (encList encBits))
    let QT := ((List ℕ × List ℕ) × (List (List Bool) × List (List Bool))) × FinToken
    let Q := encPair E1 FinFormula.encFinToken
    simp only [pass1Step_eq_ite]
    have htag : ComputableInPolyTime (fun q : QT => q.2.1.val) Q encUnary :=
      (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 15)) (encOut := encUnary)
        Fin.val).comp ((fst _ _).comp (snd _ _))
    have hisUpd : ComputableInPolyTime
        (fun q : QT => q.2.1.val == 8 || q.2.1.val == 9 || q.2.1.val == 10 || q.2.1.val == 11)
        Q encBool :=
      bool_or.comp ((bool_or.comp ((bool_or.comp
        ((ComputableInPolyTime.beq htag (const 8)).prod
          (ComputableInPolyTime.beq htag (const 9)))).prod
        (ComputableInPolyTime.beq htag (const 10)))).prod
        (ComputableInPolyTime.beq htag (const 11)))
    have hc : ComputableInPolyTime (fun q : QT => q.1.2.1.headD []) Q encBits :=
      (headD (encA := encBits) []).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
    have hrest : ComputableInPolyTime (fun q : QT => q.1.2.1.tail) Q (encList encBits) :=
      (listTail encBits).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
    have hout : ComputableInPolyTime
        (fun q : QT => q.1.2.1.headD [] :: q.1.2.2) Q (encList encBits) :=
      (ComputableInPolyTime.cons encBits).comp (hc.prod ((snd _ _).comp ((snd _ _).comp (fst _ _))))
    have hpush := ((ComputableInPolyTime.cons encBits).comp (hc.prod hrest)).prod hout
    have hdup := ((ComputableInPolyTime.cons encBits).comp
      (hc.prod ((ComputableInPolyTime.cons encBits).comp (hc.prod hrest)))).prod hout
    have hupd : ComputableInPolyTime
        (fun q : QT =>
          (stepCapBits q.1.1.1 q.1.1.2 (q.1.2.1.headD []) q.2 :: q.1.2.1.tail,
            q.1.2.1.headD [] :: q.1.2.2)) Q (encPair (encList encBits) (encList encBits)) :=
      ((ComputableInPolyTime.cons encBits).comp
        ((computableInPolyTime_stepCapBits.comp
          ((((fst _ _).comp (fst _ _)).prod hc).prod (snd _ _))).prod hrest)).prod hout
    exact (ComputableInPolyTime.beq htag (const 0)).ite' (hrest.prod hout)
      ((ComputableInPolyTime.beq htag (const 2)).ite' hdup (hisUpd.ite' hupd hpush))
  have hinit : ComputableInPolyTime
      (fun x : ModelCheckingInstance =>
        ([initCapBits (agentPool x.model x.formula) (skillPool x.model x.formula) x.model],
          ([] : List (List Bool))))
      encModelCheckingInstance (encPair (encList encBits) (encList encBits)) :=
    ((ComputableInPolyTime.cons encBits).comp
      ((computableInPolyTime_initCapBits.comp
        (hpar.prod (encModelCheckingInstance_model_polyTime id'))).prod
        (const []))).prod (const [])
  have hinv : ∀ (A₀ S₀ : List ℕ) (c₀ : List Bool) (ts : List FinToken),
      c₀.length = A₀.length * S₀.length →
      let st := ts.foldl (pass1Step A₀ S₀) ([c₀], [])
      st.1.length ≤ 2 * ts.length + 1 ∧ st.2.length = ts.length ∧
      (∀ v ∈ st.1, v.length ≤ A₀.length * S₀.length) ∧
      (∀ v ∈ st.2, v.length ≤ A₀.length * S₀.length) := by
    intro A₀ S₀ c₀ ts hc₀
    have haux : ∀ (l : List FinToken) (st : List (List Bool) × List (List Bool)),
        (∀ v ∈ st.1, v.length ≤ A₀.length * S₀.length) →
        (∀ v ∈ st.2, v.length ≤ A₀.length * S₀.length) →
        let st' := l.foldl (pass1Step A₀ S₀) st
        st'.1.length ≤ st.1.length + 2 * l.length ∧
        st'.2.length = st.2.length + l.length ∧
        (∀ v ∈ st'.1, v.length ≤ A₀.length * S₀.length) ∧
        (∀ v ∈ st'.2, v.length ≤ A₀.length * S₀.length) := by
      intro l
      induction l with
      | nil => intro st h1 h2; exact ⟨by simp, by simp, h1, h2⟩
      | cons t tl ih =>
        intro st h1 h2
        have hhead : (st.1.headD []).length ≤ A₀.length * S₀.length := by
          cases h : st.1 with
          | nil => simp
          | cons a _ => exact h1 a (h ▸ List.mem_cons_self)
        have hstep_len : (pass1Step A₀ S₀ st t).1.length ≤ st.1.length + 2 ∧
            (pass1Step A₀ S₀ st t).2.length = st.2.length + 1 ∧
            (∀ v ∈ (pass1Step A₀ S₀ st t).1, v.length ≤ A₀.length * S₀.length) ∧
            (∀ v ∈ (pass1Step A₀ S₀ st t).2, v.length ≤ A₀.length * S₀.length) := by
          simp only [pass1Step_eq_ite]
          have hsc : (stepCapBits A₀ S₀ (st.1.headD []) t).length ≤ A₀.length * S₀.length := by
            simp only [stepCapBits_eq_ite]
            split_ifs
            all_goals first | exact hhead | simp only [List.length_map, List.length_range, le_refl]
          split_ifs
          · refine ⟨by cases st.1 <;> simp; omega, by simp,
              fun v hv => h1 v (List.mem_of_mem_tail hv),
              fun v hv => (List.mem_cons.1 hv).elim (fun h => h ▸ hhead) (h2 v)⟩
          · refine ⟨by cases st.1 <;> simp, by simp,
              fun v hv => by
                rcases List.mem_cons.1 hv with rfl | hv'
                · exact hhead
                · rcases List.mem_cons.1 hv' with rfl | hv''
                  · exact hhead
                  · exact h1 v (List.mem_of_mem_tail hv''),
              fun v hv => (List.mem_cons.1 hv).elim (fun h => h ▸ hhead) (h2 v)⟩
          · refine ⟨by cases st.1 <;> simp, by simp,
              fun v hv => by
                rcases List.mem_cons.1 hv with rfl | hv'
                · exact hsc
                · exact h1 v (List.mem_of_mem_tail hv'),
              fun v hv => (List.mem_cons.1 hv).elim (fun h => h ▸ hhead) (h2 v)⟩
          · refine ⟨by cases st.1 <;> simp, by simp,
              fun v hv => by
                rcases List.mem_cons.1 hv with rfl | hv'
                · exact hhead
                · exact h1 v (List.mem_of_mem_tail hv'),
              fun v hv => (List.mem_cons.1 hv).elim (fun h => h ▸ hhead) (h2 v)⟩
        obtain ⟨a1, a2, a3, a4⟩ := ih (pass1Step A₀ S₀ st t) hstep_len.2.2.1 hstep_len.2.2.2
        refine ⟨by simp [List.foldl_cons]; omega, by simp [List.foldl_cons]; omega, a3, a4⟩
    simpa [Nat.add_comm] using haux ts ([c₀], []) (by simp [hc₀]) (by simp)
  let B : ModelCheckingInstance → ℕ := fun x =>
    let W := (agentPool x.model x.formula).length * (skillPool x.model x.formula).length
    let L := x.formula.tokens.length
    2 * ((2 * L + 1) * (2 * W + 1)) + 1 + (L * (2 * W + 1))
  have hB : PolyBounded (fun x => (encModelCheckingInstance x).length) B := by
    have hL : PolyBounded (fun x : ModelCheckingInstance => (encModelCheckingInstance x).length)
        (fun x => x.formula.tokens.length) :=
      ((length_list _).comp (computableInPolyTime_tokens.comp
        (encModelCheckingInstance_formula_polyTime id'))).polyBounded
    have hA : PolyBounded (fun x : ModelCheckingInstance => (encModelCheckingInstance x).length)
        (fun x => (agentPool x.model x.formula).length) :=
      ((length_list _).comp computableInPolyTime_agentPool).polyBounded
    have hS : PolyBounded (fun x : ModelCheckingInstance => (encModelCheckingInstance x).length)
        (fun x => (skillPool x.model x.formula).length) :=
      ((length_list _).comp computableInPolyTime_skillPool).polyBounded
    have hW := hA.mul hS
    have hc1 : PolyBounded (fun x : ModelCheckingInstance => (encModelCheckingInstance x).length)
      (fun _ => 1) := PolyBounded.const 1
    have hc2 : PolyBounded (fun x : ModelCheckingInstance => (encModelCheckingInstance x).length)
      (fun _ => 2) := PolyBounded.const 2
    exact ((hc2.mul (((hc2.mul hL).add hc1).mul ((hc2.mul hW).add hc1))).add hc1).add
      (hL.mul ((hc2.mul hW).add hc1))
  have hfold : ComputableInPolyTime
      (fun x : ModelCheckingInstance =>
        x.formula.tokens.foldl (pass1Step (parFn x).1 (parFn x).2)
          ([initCapBits (parFn x).1 (parFn x).2 x.model], []))
      encModelCheckingInstance (encPair (encList encBits) (encList encBits)) := by
    refine ComputableInPolyTime.foldlWith (par := parFn)
      (list := fun x : ModelCheckingInstance => x.formula.tokens)
      (init := fun x : ModelCheckingInstance =>
        ([initCapBits (parFn x).1 (parFn x).2 x.model], []))
      (step := fun par st t => pass1Step par.1 par.2 st t)
      hpar (computableInPolyTime_tokens.comp (encModelCheckingInstance_formula_polyTime id'))
      hinit hstep hB fun x i _ => ?_
    obtain ⟨hl1, hl2, hv1, hv2⟩ := hinv (parFn x).1 (parFn x).2
      (initCapBits (parFn x).1 (parFn x).2 x.model) (x.formula.tokens.take i)
      (by simp [initCapBits_eq_map])
    have hlen_take : (x.formula.tokens.take i).length ≤ x.formula.tokens.length :=
      List.length_take_le' i x.formula.tokens
    simp only [length_encPair]
    have hb1 := length_encList_le encBits _ (by simpa [encBits_apply] using hv1)
    have hb2 := length_encList_le encBits _ (by simpa [encBits_apply] using hv2)
    have hb1' : ((encList encBits)
        (List.foldl (pass1Step (agentPool x.model x.formula) (skillPool x.model x.formula))
          ([initCapBits (agentPool x.model x.formula) (skillPool x.model x.formula) x.model], [])
          (List.take i x.formula.tokens)).1).length ≤
        (2 * x.formula.tokens.length + 1) *
          (2 * ((agentPool x.model x.formula).length *
            (skillPool x.model x.formula).length) + 1) := by
      dsimp only [parFn] at hl1 hb1
      exact hb1.trans (Nat.mul_le_mul_right _ (hl1.trans (by omega)))
    have hb2' : ((encList encBits)
        (List.foldl (pass1Step (agentPool x.model x.formula) (skillPool x.model x.formula))
          ([initCapBits (agentPool x.model x.formula) (skillPool x.model x.formula) x.model], [])
          (List.take i x.formula.tokens)).2).length ≤
        x.formula.tokens.length *
          (2 * ((agentPool x.model x.formula).length *
            (skillPool x.model x.formula).length) + 1) := by
      dsimp only [parFn] at hl2 hb2
      exact hb2.trans (Nat.mul_le_mul_right _ (hl2.symm ▸ hlen_take))
    dsimp only [B]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hb1') 1) hb2'
  simp only [computeCapsAt_eq_foldl]
  exact (ComputableInPolyTime.listReverse (enc := encBits)).comp
    ((ComputableInPolyTime.snd (encList encBits) (encList encBits)).comp hfold)

private theorem computableInPolyTime_pass2Step :
    ComputableInPolyTime
      (fun q : ((FinModel × (List ℕ × List ℕ)) × List (List Bool)) × (FinToken × List Bool) =>
        pass2Step q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair (encPair (encPair encFinModel (encPair (encList encNat) (encList encNat)))
        (encList encBits)) (encPair FinFormula.encFinToken encBits))
      (encList encBits) := by
  let E2 := encPair (encPair encFinModel (encPair (encList encNat) (encList encNat)))
    (encList encBits)
  let Q := encPair E2 (encPair FinFormula.encFinToken encBits)
  let QT := ((FinModel × (List ℕ × List ℕ)) × List (List Bool)) × (FinToken × List Bool)
  simp only [pass2Step_eq_ite]
  have hM : ComputableInPolyTime (fun q : QT => q.1.1.1) Q encFinModel :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hAS : ComputableInPolyTime (fun q : QT => q.1.1.2) Q
      (encPair (encList encNat) (encList encNat)) :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hstk : ComputableInPolyTime (fun q : QT => q.1.2) Q (encList encBits) :=
    (snd _ _).comp (fst _ _)
  have htok : ComputableInPolyTime (fun q : QT => q.2.1) Q FinFormula.encFinToken :=
    (fst _ _).comp (snd _ _)
  have hc : ComputableInPolyTime (fun q : QT => q.2.2) Q encBits :=
    (snd _ _).comp (snd _ _)
  have htag : ComputableInPolyTime (fun q : QT => q.2.1.1.val) Q encUnary :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 15)) (encOut := encUnary)
      Fin.val).comp ((fst _ _).comp htok)
  have hMAS := hM.prod (hAS.prod hc)
  have hn : ComputableInPolyTime (fun q : QT => q.1.1.1.numWorlds + 1) Q encUnary :=
    unary_add.comp ((encFinModel_numWorlds_polyTime hM).prod (const 1))
  have hrangeN : ComputableInPolyTime (fun q : QT => List.range (q.1.1.1.numWorlds + 1))
      Q (encList encUnary) := range.comp hn
  have hv1 : ComputableInPolyTime (fun q : QT => q.1.2.headD []) Q encBits :=
    (headD (encA := encBits) []).comp hstk
  have htail : ComputableInPolyTime (fun q : QT => q.1.2.tail) Q (encList encBits) :=
    (listTail encBits).comp hstk
  have hG : ComputableInPolyTime (fun q : QT => q.2.1.2.1 :: q.2.1.2.2.2) Q (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      (((fst _ _).comp ((snd _ _).comp htok)).prod
        ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp htok))))
  have hpush (f : QT → List Bool) (hf : ComputableInPolyTime f Q encBits) :
      ComputableInPolyTime (fun q => f q :: q.1.2.tail) Q (encList encBits) :=
    (ComputableInPolyTime.cons encBits).comp (hf.prod htail)
  have h0 : ComputableInPolyTime
      (fun q : QT =>
        ((List.range (q.1.1.1.numWorlds + 1)).map fun w =>
          q.1.1.1.vals.any fun p => p.1 == w && p.2.contains q.2.1.2.1) :: q.1.2)
      Q (encList encBits) :=
    (ComputableInPolyTime.cons encBits).comp
      ((listToBits.comp (mapWithInput hrangeN (anyWithInput
        (encFinModel_vals_polyTime (hM.comp (fst _ _)))
        (bool_and.comp
          ((ComputableInPolyTime.beq ((fst _ _).comp (snd _ _))
            (unary_to_binary.comp ((snd _ _).comp (fst _ _)))).prod
            (computableInPolyTime_listContains ((snd _ _).comp (snd _ _))
              (((fst _ _).comp ((snd _ _).comp (htok.comp (fst _ _)))).comp (fst _ _)))))))).prod
        hstk)
  have h1 : ComputableInPolyTime
      (fun q : QT => (q.1.2.headD []).map (!·) :: q.1.2.tail) Q (encList encBits) := by
    have hneg : ComputableInPolyTime (fun q : QT => (q.1.2.headD []).map (!·)) Q encBits := by
      have h := (bitsZipWith (fun b _ => !b)).comp (hv1.prod hv1)
      refine h.of_enc_eq fun q => congrArg encBits ?_
      dsimp only [Function.comp_def]
      generalize q.1.2.headD [] = l
      induction l with
      | nil => rfl
      | cons b tl ih => simp only [List.zipWith_cons_cons, List.map_cons, ih]
    exact hpush _ hneg
  have h2 : ComputableInPolyTime
      (fun q : QT =>
        ((List.range (q.1.1.1.numWorlds + 1)).map fun w =>
          !(q.1.2.headD []).getD w false || (q.1.2.tail.headD []).getD w false)
            :: q.1.2.tail.tail)
      Q (encList encBits) :=
    (ComputableInPolyTime.cons encBits).comp
      ((listToBits.comp (mapWithInput hrangeN (bool_or.comp
        ((bool_not.comp (bitsGetDWithInput (hv1.comp (fst _ _)) (snd _ _) false)).prod
          (bitsGetDWithInput (((headD (encA := encBits) []).comp htail).comp (fst _ _))
            (snd _ _) false))))).prod
        ((listTail encBits).comp htail))
  have h3 : ComputableInPolyTime
      (fun q : QT =>
        ((List.range (q.1.1.1.numWorlds + 1)).map fun w =>
          (List.range (q.1.1.1.numWorlds + 1)).all fun u =>
            !(capSubEdge q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2.2 q.2.1.2.1 w u) ||
              (q.1.2.headD []).getD u false) :: q.1.2.tail)
      Q (encList encBits) :=
    hpush _ (listToBits.comp (mapWithInput hrangeN (allWithInput (hrangeN.comp (fst _ _))
      (bool_or.comp
        ((bool_not.comp (computableInPolyTime_capSubEdge.comp
          (((hMAS.comp (fst _ _)).comp (fst _ _)).prod
            ((((fst _ _).comp ((snd _ _).comp (htok.comp (fst _ _)))).comp (fst _ _)).prod
              (((snd _ _).comp (fst _ _)).prod (snd _ _)))))).prod
          (bitsGetDWithInput ((hv1.comp (fst _ _)).comp (fst _ _)) (snd _ _) false))))))
  have h4 : ComputableInPolyTime
      (fun q : QT =>
        let n := q.1.1.1.numWorlds + 1
        let adj := (List.range (n * n)).map fun pos =>
          (q.2.1.2.1 :: q.2.1.2.2.2).any fun a =>
            capSubEdge q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2.2 a (pos / n) (pos % n)
        let reach := transClosure n adj
        ((List.range n).map fun w =>
          (List.range n).all fun u =>
            !(reach.getD (w * n + u) false) || (q.1.2.headD []).getD u false) :: q.1.2.tail)
      Q (encList encBits) := by
    have hadj : ComputableInPolyTime
        (fun q : QT =>
          (List.range ((q.1.1.1.numWorlds + 1) * (q.1.1.1.numWorlds + 1))).map fun pos =>
            (q.2.1.2.1 :: q.2.1.2.2.2).any fun a =>
              capSubEdge q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2.2 a
                (pos / (q.1.1.1.numWorlds + 1)) (pos % (q.1.1.1.numWorlds + 1))) Q encBits :=
      listToBits.comp (mapWithInput (range.comp (unary_mul' hn hn))
        (anyWithInput (hG.comp (fst _ _))
          (computableInPolyTime_capSubEdge.comp
            (((hMAS.comp (fst _ _)).comp (fst _ _)).prod
              ((snd _ _).prod
                ((unary_div' ((snd _ _).comp (fst _ _))
                  ((hn.comp (fst _ _)).comp (fst _ _))).prod
                  (unary_mod' ((snd _ _).comp (fst _ _))
                    ((hn.comp (fst _ _)).comp (fst _ _)))))))))
    have hreach := computableInPolyTime_transClosure.comp (hn.prod hadj)
    exact hpush _ (listToBits.comp (mapWithInput hrangeN (allWithInput (hrangeN.comp (fst _ _))
      (bool_or.comp
        ((bool_not.comp (bitsGetDWithInput ((hreach.comp (fst _ _)).comp (fst _ _))
          (unary_add.comp
            ((unary_mul' ((snd _ _).comp (fst _ _)) ((hn.comp (fst _ _)).comp (fst _ _))).prod
              (snd _ _))) false)).prod
          (bitsGetDWithInput ((hv1.comp (fst _ _)).comp (fst _ _)) (snd _ _) false))))))
  have h5 : ComputableInPolyTime
      (fun q : QT =>
        ((List.range (q.1.1.1.numWorlds + 1)).map fun w =>
          (List.range (q.1.1.1.numWorlds + 1)).all fun u =>
            !((q.2.1.2.1 :: q.2.1.2.2.2).all fun a =>
              capSubEdge q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2.2 a w u) ||
              (q.1.2.headD []).getD u false) :: q.1.2.tail)
      Q (encList encBits) :=
    hpush _ (listToBits.comp (mapWithInput hrangeN (allWithInput (hrangeN.comp (fst _ _))
      (bool_or.comp
        ((bool_not.comp (allWithInput ((hG.comp (fst _ _)).comp (fst _ _))
          (computableInPolyTime_capSubEdge.comp
            ((((hMAS.comp (fst _ _)).comp (fst _ _)).comp (fst _ _)).prod
              ((snd _ _).prod
                ((((snd _ _).comp (fst _ _)).comp (fst _ _)).prod
                  ((snd _ _).comp (fst _ _)))))))).prod
          (bitsGetDWithInput ((hv1.comp (fst _ _)).comp (fst _ _)) (snd _ _) false))))))
  have h6 : ComputableInPolyTime
      (fun q : QT =>
        ((List.range (q.1.1.1.numWorlds + 1)).map fun w =>
          (List.range (q.1.1.1.numWorlds + 1)).all fun u =>
            !((q.2.1.2.1 :: q.2.1.2.2.2).any fun a =>
              capSubEdge q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2.2 a w u) ||
              (q.1.2.headD []).getD u false) :: q.1.2.tail)
      Q (encList encBits) :=
    hpush _ (listToBits.comp (mapWithInput hrangeN (allWithInput (hrangeN.comp (fst _ _))
      (bool_or.comp
        ((bool_not.comp (anyWithInput ((hG.comp (fst _ _)).comp (fst _ _))
          (computableInPolyTime_capSubEdge.comp
            ((((hMAS.comp (fst _ _)).comp (fst _ _)).comp (fst _ _)).prod
              ((snd _ _).prod
                ((((snd _ _).comp (fst _ _)).comp (fst _ _)).prod
                  ((snd _ _).comp (fst _ _)))))))).prod
          (bitsGetDWithInput ((hv1.comp (fst _ _)).comp (fst _ _)) (snd _ _) false))))))
  have h7 : ComputableInPolyTime
      (fun q : QT =>
        ((List.range (q.1.1.1.numWorlds + 1)).map fun w =>
          (List.range (q.1.1.1.numWorlds + 1)).all fun u =>
            !(fieldSubEdge q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2.2 (q.2.1.2.1 :: q.2.1.2.2.2) w u) ||
              (q.1.2.headD []).getD u false) :: q.1.2.tail)
      Q (encList encBits) :=
    hpush _ (listToBits.comp (mapWithInput hrangeN (allWithInput (hrangeN.comp (fst _ _))
      (bool_or.comp
        ((bool_not.comp (computableInPolyTime_fieldSubEdge.comp
          (((hMAS.comp (fst _ _)).comp (fst _ _)).prod
            (((hG.comp (fst _ _)).comp (fst _ _)).prod
              (((snd _ _).comp (fst _ _)).prod (snd _ _)))))).prod
          (bitsGetDWithInput ((hv1.comp (fst _ _)).comp (fst _ _)) (snd _ _) false))))))
  exact (ComputableInPolyTime.beq htag (const 0)).ite' h0
    ((ComputableInPolyTime.beq htag (const 1)).ite' h1
      ((ComputableInPolyTime.beq htag (const 2)).ite' h2
        ((ComputableInPolyTime.beq htag (const 3)).ite' h3
          ((ComputableInPolyTime.beq htag (const 4)).ite' h4
            ((ComputableInPolyTime.beq htag (const 5)).ite' h5
              ((ComputableInPolyTime.beq htag (const 6)).ite' h6
                ((ComputableInPolyTime.beq htag (const 7)).ite' h7 hstk)))))))

private theorem pass2Step_inv (M : FinModel) (A₀ S₀ : List ℕ) (l : List (FinToken × List Bool)) :
    let stk := l.foldl (pass2Step M A₀ S₀) []
    stk.length ≤ l.length ∧ ∀ v ∈ stk, v.length ≤ M.numWorlds + 1 := by
  have haux : ∀ (l : List (FinToken × List Bool)) (stk : List (List Bool)),
      (∀ v ∈ stk, v.length ≤ M.numWorlds + 1) →
      (l.foldl (pass2Step M A₀ S₀) stk).length ≤ stk.length + l.length ∧
      ∀ v ∈ l.foldl (pass2Step M A₀ S₀) stk, v.length ≤ M.numWorlds + 1 := by
    intro l
    induction l with
    | nil => intro stk hs; exact ⟨by simp, hs⟩
    | cons tc tl ih =>
      intro stk hs
      have hstep_b : (pass2Step M A₀ S₀ stk tc).length ≤ stk.length + 1 ∧
          ∀ v ∈ pass2Step M A₀ S₀ stk tc, v.length ≤ M.numWorlds + 1 := by
        simp only [pass2Step_eq_ite]
        have hhead : (stk.headD []).length ≤ M.numWorlds + 1 := by
          cases h : stk with
          | nil => simp
          | cons a _ => exact hs a (h ▸ List.mem_cons_self)
        split_ifs
        · refine ⟨by simp, fun v hv => ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv'
          · simp
          · exact hs v hv'
        · refine ⟨by cases stk <;> simp, fun v hv => ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv'
          · simpa using hhead
          · exact hs v (List.mem_of_mem_tail hv')
        · refine ⟨by cases stk <;> simp; omega, fun v hv => ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv'
          · simp
          · exact hs v (List.mem_of_mem_tail (List.mem_of_mem_tail hv'))
        · refine ⟨by cases stk <;> simp, fun v hv => ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv'
          · simp
          · exact hs v (List.mem_of_mem_tail hv')
        · refine ⟨by cases stk <;> simp, fun v hv => ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv'
          · simp
          · exact hs v (List.mem_of_mem_tail hv')
        · refine ⟨by cases stk <;> simp, fun v hv => ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv'
          · simp
          · exact hs v (List.mem_of_mem_tail hv')
        · refine ⟨by cases stk <;> simp, fun v hv => ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv'
          · simp
          · exact hs v (List.mem_of_mem_tail hv')
        · refine ⟨by cases stk <;> simp, fun v hv => ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv'
          · simp
          · exact hs v (List.mem_of_mem_tail hv')
        · exact ⟨by omega, hs⟩
      obtain ⟨a1, a2⟩ := ih _ hstep_b.2
      exact ⟨by simp only [List.foldl_cons, List.length_cons]; omega, a2⟩
  simpa using haux l [] (by simp)

private theorem computableInPolyTime_valQFree (ops : Finset Op) :
    ComputableInPolyTime (valQFree ops) encModelCheckingInstance encBool := by
  have htag : ComputableInPolyTime (fun t : FinToken => qfreeTagOk ops t.1)
      FinFormula.encFinToken encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 15)) (encOut := encBool)
      (qfreeTagOk ops)).comp (fst _ _)
  let parFn : ModelCheckingInstance → FinModel × (List ℕ × List ℕ) :=
    fun x => (x.model, (agentPool x.model x.formula, skillPool x.model x.formula))
  have hpar : ComputableInPolyTime parFn encModelCheckingInstance
      (encPair encFinModel (encPair (encList encNat) (encList encNat))) :=
    (encModelCheckingInstance_model_polyTime id').prod
      (computableInPolyTime_agentPool.prod computableInPolyTime_skillPool)
  have hlist : ComputableInPolyTime
      (fun x : ModelCheckingInstance =>
        (x.formula.tokens.zip (computeCapsAt x.model x.formula)).reverse)
      encModelCheckingInstance (encList (encPair FinFormula.encFinToken encBits)) :=
    (listReverse _).comp ((ComputableInPolyTime.zip _ _).comp
      ((computableInPolyTime_tokens.comp (encModelCheckingInstance_formula_polyTime id')).prod
        computableInPolyTime_computeCapsAt))
  let B₂ : ModelCheckingInstance → ℕ := fun x =>
    x.formula.tokens.length * (2 * (x.model.numWorlds + 1) + 1)
  have hB₂ : PolyBounded (fun x => (encModelCheckingInstance x).length) B₂ := by
    have hL : PolyBounded (fun x : ModelCheckingInstance => (encModelCheckingInstance x).length)
        (fun x => x.formula.tokens.length) :=
      ((length_list _).comp (computableInPolyTime_tokens.comp
        (encModelCheckingInstance_formula_polyTime id'))).polyBounded
    have hN : PolyBounded (fun x : ModelCheckingInstance => (encModelCheckingInstance x).length)
        (fun x => x.model.numWorlds) :=
      (encFinModel_numWorlds_polyTime (encModelCheckingInstance_model_polyTime id')).polyBounded
    exact hL.mul (((PolyBounded.const 2).mul (hN.add (PolyBounded.const 1))).add
      (PolyBounded.const 1))
  have hfold2 : ComputableInPolyTime
      (fun x : ModelCheckingInstance =>
        (x.formula.tokens.zip (computeCapsAt x.model x.formula)).reverse.foldl
          (pass2Step (parFn x).1 (parFn x).2.1 (parFn x).2.2) [])
      encModelCheckingInstance (encList encBits) := by
    refine ComputableInPolyTime.foldlWith (par := parFn)
      (list := fun x : ModelCheckingInstance =>
        (x.formula.tokens.zip (computeCapsAt x.model x.formula)).reverse)
      (init := fun _ => ([] : List (List Bool)))
      (step := fun par st tc => pass2Step par.1 par.2.1 par.2.2 st tc)
      hpar hlist (const ([] : List (List Bool))) computableInPolyTime_pass2Step hB₂
      fun x i _ => ?_
    obtain ⟨hl, hv⟩ := pass2Step_inv x.model (agentPool x.model x.formula)
      (skillPool x.model x.formula)
      ((x.formula.tokens.zip (computeCapsAt x.model x.formula)).reverse.take i)
    have htake : ((x.formula.tokens.zip (computeCapsAt x.model x.formula)).reverse.take i).length ≤
        x.formula.tokens.length :=
      (List.length_take_le' _ _).trans (by simp [List.length_zip])
    have hb := length_encList_le encBits _ (by simpa [encBits_apply] using hv)
    dsimp [B₂]
    nlinarith
  have hlt : ComputableInPolyTime
      (fun x : ModelCheckingInstance => decide (x.world < x.model.numWorlds + 1))
      encModelCheckingInstance encBool := by
    have h : ComputableInPolyTime
        (fun x : ModelCheckingInstance =>
          (List.range (x.model.numWorlds + 1)).any (fun w => w == x.world))
        encModelCheckingInstance encBool :=
      anyWithInput
        (range.comp (unary_add.comp
          ((encFinModel_numWorlds_polyTime (encModelCheckingInstance_model_polyTime id')).prod
            (const 1))))
        (ComputableInPolyTime.beq (unary_to_binary.comp (snd _ _))
          ((encModelCheckingInstance_world_polyTime id').comp (fst _ _)))
    refine h.of_enc_eq fun x => congrArg encBool ?_
    rw [Bool.eq_iff_iff]
    simp [List.any_eq_true]
  have htags : ComputableInPolyTime
      (fun x : ModelCheckingInstance => x.formula.tokens.all (fun t => qfreeTagOk ops t.1))
      encModelCheckingInstance encBool :=
    allWithInput (computableInPolyTime_tokens.comp (encModelCheckingInstance_formula_polyTime id'))
      (htag.comp (snd _ _))
  have hres : ComputableInPolyTime
      (fun x : ModelCheckingInstance =>
        ((x.formula.tokens.zip (computeCapsAt x.model x.formula)).reverse.foldl
          (pass2Step x.model (agentPool x.model x.formula) (skillPool x.model x.formula))
          []).headD [] |>.getD x.world false)
      encModelCheckingInstance encBool :=
    listGetD_binary false ((headD (encA := encBits) []).comp hfold2)
      (encModelCheckingInstance_world_polyTime id')
  change ComputableInPolyTime (fun x => valQFree ops x) _ _
  simp only [valQFree_eq_ite]
  exact (bool_and.comp (hlt.prod htags)).ite' hres (const false)

end PolyTime

/-! ### Headline polynomial-time model checking theorems -/

/-- **Uniform polynomial-time model checking for quantifier-free sublogics**:
for every `ops ⊆ {C, D, E, F, +, -, =, ≡}`, `ModelChecking ops ∈ P encModelCheckingInstance`. -/
theorem modelChecking_qfree_mem_P {ops : Finset Op} (hops : ops ⊆ qfreeOps) :
    ModelChecking ops ∈ P encModelCheckingInstance :=
  mem_P.2 ⟨valQFree ops, computableInPolyTime_valQFree ops,
    fun x => (valQFree_eq_true_iff hops x).symm⟩

/-- **Lemma `lem:mc-el` (`example.tex:627`)**: model checking for the basic language `L` is in `P`.
-/
theorem modelChecking_basic_mem_P :
    ModelChecking ∅ ∈ P encModelCheckingInstance :=
  modelChecking_qfree_mem_P (Finset.empty_subset _)

/-- **Lemma `thm:complexity` (`example.tex:651`)**: model checking for every group-knowledge
sublanguage `L_X` (`X ⊆ {C, D, E, F}`) is in `P`. -/
theorem modelChecking_group_mem_P {ops : Finset Op}
    (hops : ops ⊆ {.C, .D, .E, .F}) :
    ModelChecking ops ∈ P encModelCheckingInstance :=
  modelChecking_qfree_mem_P (hops.trans (by intro o ho; simp [mem_qfreeOps_iff] at ho ⊢; tauto))

/-- **Theorem (`example.tex:733`)**: model checking for every quantifier-free dynamic sublanguage
`L_X` (`X ⊆ {C, D, E, F, +, -, =, ≡}`) is in `P`. -/
theorem modelChecking_dynamic_mem_P {ops : Finset Op}
    (hops : ops ⊆ {.C, .D, .E, .F, .add, .sub, .assign, .learn}) :
    ModelChecking ops ∈ P encModelCheckingInstance :=
  modelChecking_qfree_mem_P hops

end Papers.arxiv_2410_22763
