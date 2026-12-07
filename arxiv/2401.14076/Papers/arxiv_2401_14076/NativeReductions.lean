module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Shamsazad, "Quantum Resistant
   Ciphertext-Policy Attribute-Based Encryption Scheme with Flexible Access Structure",
   arXiv:2401.14076, https://arxiv.org/abs/2401.14076. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import Papers.arxiv_2401_14076.NativeWordDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT

/-!
# Certified Turing-Machine Strict-PPT Certificates for Theorem 5 Reductions

Derives `ModuleLWE.Distinguisher.IsPPT` for `nativeKeyHopReduction` and `nativeCtHopReduction`
directly from `WordCPABEAdversary.IsPPT`, `IsPPTOn` noise sampling, and polynomial-time parameter
computability.

## Main results

* `Papers.arxiv_2401_14076.isPPT_nativeKeyHopReduction`,
  `Papers.arxiv_2401_14076.isPPT_nativeCtHopReduction`: strict PPT certificates for both
  Ring-LWE reductions derived from `WordCPABEAdversary.IsPPT` and `IsPPTOn` noise sampling.
-/

public section

namespace Papers.arxiv_2401_14076

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

local instance instNeZeroParamsQ'' (P : ℕ → CPABEParams) (κ : ℕ) : NeZero (P κ).q :=
  (P κ).neZero_q

private noncomputable def keyHopCtWords
    (n q p U : ℕ) (a' pk0 : List ℕ) (pkAttr : List (List ℕ)) (chWord : WordChallenge)
    (bit : Bool) (r : List ℕ) (tailTape eLeaf : List (List ℕ)) (e2 e3 : List ℕ) : List Bool :=
  let msg := if bit then chWord.2.2 else chWord.2.1
  let cLeaf := computeLeafCiphertexts n q U pkAttr chWord.1 r tailTape
    (eLeaf.map (smulResidues n q p))
  let cPrime := addResiduesPad n q (Cslib.negacyclicMulResidues n q a' r)
    (smulResidues n q p e2)
  let cMain := addResiduesPad n q
    (addResiduesPad n q (Cslib.negacyclicMulResidues n q pk0 r) (smulResidues n q p e3))
    msg
  encWordCiphertext (chWord.1, cLeaf, cPrime, cMain)

private theorem computableInPolyTime_keyHopCtWords {γ : Type} {encIn : γ ↪ List Bool}
    {n q p U : γ → ℕ} {a' pk0 : γ → List ℕ} {pkAttr : γ → List (List ℕ)}
    {chWord : γ → WordChallenge} {bit : γ → Bool} {r : γ → List ℕ}
    {tailTape eLeaf : γ → List (List ℕ)} {e2 e3 : γ → List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hp : ComputableInPolyTime p encIn encNat)
    (hU : ComputableInPolyTime U encIn encUnary)
    (ha' : ComputableInPolyTime a' encIn (encList encNat))
    (hpk0 : ComputableInPolyTime pk0 encIn (encList encNat))
    (hpkAttr : ComputableInPolyTime pkAttr encIn (encList (encList encNat)))
    (hch : ComputableInPolyTime chWord encIn encWordChallenge)
    (hbit : ComputableInPolyTime bit encIn encBool)
    (hr : ComputableInPolyTime r encIn (encList encNat))
    (htape : ComputableInPolyTime tailTape encIn (encList (encList encNat)))
    (heLeaf : ComputableInPolyTime eLeaf encIn (encList (encList encNat)))
    (he2 : ComputableInPolyTime e2 encIn (encList encNat))
    (he3 : ComputableInPolyTime e3 encIn (encList encNat)) :
    ComputableInPolyTime
      (fun x => keyHopCtWords (n x) (q x) (p x) (U x) (a' x) (pk0 x) (pkAttr x)
        (chWord x) (bit x) (r x) (tailTape x) (eLeaf x) (e2 x) (e3 x))
      encIn encBits := by
  have hmsg : ComputableInPolyTime
      (fun x => if bit x = true then (chWord x).2.2 else (chWord x).2.1)
      encIn (encList encNat) :=
    ComputableInPolyTime.ite hbit hch.snd'.snd' hch.snd'.fst'
  have heLeafScaled := computableInPolyTime_scalePolyVecResidues hn hq hp heLeaf
  have hcLeaf := computableInPolyTime_computeLeafCiphertexts hn hq hU hpkAttr
    hch.fst' hr htape heLeafScaled
  have har := Cslib.computableInPolyTime_negacyclicMulResidues.comp
    ((hn.prod hq).prod (ha'.prod hr))
  have hpe2 := computableInPolyTime_smulResidues.comp ((hn.prod hq).prod (hp.prod he2))
  have hcPrime := computableInPolyTime_addResiduesPad.comp ((hn.prod hq).prod (har.prod hpe2))
  have hpk0r := Cslib.computableInPolyTime_negacyclicMulResidues.comp
    ((hn.prod hq).prod (hpk0.prod hr))
  have hpe3 := computableInPolyTime_smulResidues.comp ((hn.prod hq).prod (hp.prod he3))
  have hcM1 := computableInPolyTime_addResiduesPad.comp ((hn.prod hq).prod (hpk0r.prod hpe3))
  have hcMain := computableInPolyTime_addResiduesPad.comp ((hn.prod hq).prod (hcM1.prod hmsg))
  have hres := ComputableInPolyTime.encoding_comp
    (hch.fst'.prod (hcLeaf.prod (hcPrime.prod hcMain)))
  dsimp only [Function.comp_def] at hres
  exact hres

private noncomputable def phase2AdmissibleEval
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary)
    (κ : ℕ) (invAttrVec uVec skUVec : List (List ℕ)) (ops : List TreeOp)
    (st ctWords : List Bool) (log₁ : List (ℕ × ℕ)) (bit : Bool) : ProbComp Bool := do
  let n := (P κ).n
  let q := (P κ).q
  let p := (P κ).p
  let U := (P κ).numAttrs
  let qCnt := Q κ
  let p2Out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (keyGenWordOracle n q p U qCnt κ noiseWordSampler invAttrVec uVec skUVec))
    (adv.phase2 κ st ctWords)).run log₁
  if isLogAdmissibleWords qCnt ops p2Out.2 then
    return p2Out.1 == bit
  else
    return false

private abbrev Phase2State : Type :=
  ℕ × (List (List ℕ) × List (List ℕ) × List (List ℕ)) ×
    (List TreeOp × List Bool × List Bool) × (List (ℕ × ℕ) × Bool)

private abbrev encPhase2State : Phase2State ↪ List Bool :=
  encPair encUnary
    (encPair
      (encPair (encList (encList encNat))
        (encPair (encList (encList encNat)) (encList (encList encNat))))
      (encPair (encPair (encList encTreeOp) (encPair encBits encBits))
        (encPair (encList (encPair encNat encNat)) encBool)))

private theorem isPPTOn_phase2AdmissibleEval
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary)
    (hn : ComputableInPolyTime (fun κ => (P κ).n) encUnary encUnary)
    (hU : ComputableInPolyTime (fun κ => (P κ).numAttrs) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hp : ComputableInPolyTime (fun κ => (P κ).p) encUnary encNat)
    (hq : ComputableInPolyTime (fun κ => (P κ).q) encUnary encNat)
    (hnoise : IsPPTOn encUnary (encList encNat) noiseWordSampler)
    (hAdv : adv.IsPPT) :
    IsPPTOn encPhase2State encBool (fun x =>
      phase2AdmissibleEval P noiseWordSampler Q adv x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2
        x.2.2.1.1 x.2.2.1.2.1 x.2.2.1.2.2 x.2.2.2.1 x.2.2.2.2) := by
  dsimp only [phase2AdmissibleEval]
  have hid := (ComputableInPolyTime.id' :
    ComputableInPolyTime id encPhase2State encPhase2State)
  have hκ := hid.fst'
  have hinv := hid.snd'.fst'.fst'
  have hu := hid.snd'.fst'.snd'.fst'
  have hskU := hid.snd'.fst'.snd'.snd'
  have hops := hid.snd'.snd'.fst'.fst'
  have hst := hid.snd'.snd'.fst'.snd'.fst'
  have hctW := hid.snd'.snd'.fst'.snd'.snd'
  have hlog1 := hid.snd'.snd'.snd'.fst'
  have hbit := hid.snd'.snd'.snd'.snd'
  have hn' := hn.comp hκ
  have hq' := hq.comp hκ
  have hp' := hp.comp hκ
  have hU' := hU.comp hκ
  have hQ' := hQ.comp hκ
  have hprep2 := hκ.prod (hst.prod hctW)
  dsimp only [Function.comp_def] at hn' hq' hp' hU' hQ' hprep2
  refine (isPPTOn_run_keyGenWordOracle (encIn := encPhase2State) hAdv.phase2
    hn' hq' hp' hU' hQ' hκ hinv hu hskU hprep2 hlog1
    (fun x => (P x.1).hq.pos) hnoise).bind_with ?_
  have f1 := ComputableInPolyTime.fst encPhase2State
    (encPair encBool (encList (encPair encNat encNat)))
  have s1 := ComputableInPolyTime.snd encPhase2State
    (encPair encBool (encList (encPair encNat encNat)))
  have hadm2 := computableInPolyTime_isLogAdmissibleWords (hQ'.comp f1) (hops.comp f1) s1.snd'
  have heqOut := ComputableInPolyTime.beq s1.fst' (hbit.comp f1)
  dsimp only [Function.comp_def] at hadm2 heqOut
  exact IsPPTOn.cond hadm2 heqOut.isPPTOn (ComputableInPolyTime.const false).isPPTOn

private noncomputable def keyHopInnerTail
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary)
    (κ : ℕ) (a' pk0 : List ℕ) (pkAttr invAttrVec uVec skUVec : List (List ℕ))
    (chWord : WordChallenge) (st : List Bool) (log₁ : List (ℕ × ℕ)) (bit : Bool)
    (r : List ℕ) (tailTape : List (List ℕ)) : ProbComp Bool := do
  let n := (P κ).n
  let q := (P κ).q
  let p := (P κ).p
  let U := (P κ).numAttrs
  let e'' ← noiseWordSampler κ
  let e''' ← noiseWordSampler κ
  let eLeaf ← sampleNoiseList noiseWordSampler κ U
  let ctWords := keyHopCtWords n q p U a' pk0 pkAttr chWord bit r tailTape eLeaf e'' e'''
  phase2AdmissibleEval P noiseWordSampler Q adv κ invAttrVec uVec skUVec chWord.1 st ctWords log₁
    bit

private abbrev KeyHopInnerState : Type :=
  (ℕ × List ℕ × List ℕ) ×
    (List (List ℕ) × List (List ℕ) × List (List ℕ) × List (List ℕ)) ×
    ((WordChallenge × List Bool) × List (ℕ × ℕ)) ×
    (Bool × List ℕ × List (List ℕ))

private abbrev encKeyHopInnerState : KeyHopInnerState ↪ List Bool :=
  encPair (encPair encUnary (encPair (encList encNat) (encList encNat)))
    (encPair
      (encPair (encList (encList encNat))
        (encPair (encList (encList encNat))
          (encPair (encList (encList encNat)) (encList (encList encNat)))))
      (encPair (encPair (encPair encWordChallenge encBits) (encList (encPair encNat encNat)))
        (encPair encBool (encPair (encList encNat) (encList (encList encNat))))))

private theorem isPPTOn_keyHopInnerTail
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary)
    (hn : ComputableInPolyTime (fun κ => (P κ).n) encUnary encUnary)
    (hU : ComputableInPolyTime (fun κ => (P κ).numAttrs) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hp : ComputableInPolyTime (fun κ => (P κ).p) encUnary encNat)
    (hq : ComputableInPolyTime (fun κ => (P κ).q) encUnary encNat)
    (hnoise : IsPPTOn encUnary (encList encNat) noiseWordSampler)
    (hAdv : adv.IsPPT) :
    IsPPTOn encKeyHopInnerState encBool (fun x =>
      keyHopInnerTail P noiseWordSampler Q adv x.1.1 x.1.2.1 x.1.2.2
        x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2 x.2.2.1.1.1 x.2.2.1.1.2 x.2.2.1.2
        x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  dsimp only [keyHopInnerTail]
  have hid := (ComputableInPolyTime.id' :
    ComputableInPolyTime id encKeyHopInnerState encKeyHopInnerState)
  have hκ0 := hid.fst'.fst'
  refine IsPPTOn.bind_with (hnoise.preprocess hκ0) ?_
  let E1 := encPair encKeyHopInnerState (encList encNat)
  have f1 := ComputableInPolyTime.fst encKeyHopInnerState (encList encNat)
  have s1 := ComputableInPolyTime.snd encKeyHopInnerState (encList encNat)
  have hκ1 := hκ0.comp f1
  dsimp only [Function.comp_def] at hκ1
  refine IsPPTOn.bind_with (hnoise.preprocess hκ1) ?_
  let E2 := encPair E1 (encList encNat)
  have f2 := ComputableInPolyTime.fst E1 (encList encNat)
  have s2 := ComputableInPolyTime.snd E1 (encList encNat)
  have p2_in := f1.comp f2
  have hκ2 := hκ0.comp p2_in
  have hU2 := hU.comp hκ2
  dsimp only [Function.comp_def] at hκ2 hU2
  refine IsPPTOn.bind_with (isPPTOn_sampleNoiseList hnoise hκ2 hU2) ?_
  let E3 := encPair E2 (encList (encList encNat))
  have f3 := ComputableInPolyTime.fst E2 (encList (encList encNat))
  have s3 := ComputableInPolyTime.snd E2 (encList (encList encNat))
  have p3 := f1.comp (f2.comp f3)
  have hκ3 := p3.fst'.fst'
  have ha'3 := p3.fst'.snd'.fst'
  have hpk0_3 := p3.fst'.snd'.snd'
  have hpkAttr3 := p3.snd'.fst'.fst'
  have hinv3 := p3.snd'.fst'.snd'.fst'
  have hu3 := p3.snd'.fst'.snd'.snd'.fst'
  have hskU3 := p3.snd'.fst'.snd'.snd'.snd'
  have hp1_3 := p3.snd'.snd'.fst'
  have hch3 := hp1_3.fst'.fst'
  have hst3 := hp1_3.fst'.snd'
  have hlog3 := hp1_3.snd'
  have hbit3 := p3.snd'.snd'.snd'.fst'
  have hr3 := p3.snd'.snd'.snd'.snd'.fst'
  have htape3 := p3.snd'.snd'.snd'.snd'.snd'
  have he2_3 := s1.comp (f2.comp f3)
  have he3_3 := s2.comp f3
  have hn3 := hn.comp hκ3
  have hq3 := hq.comp hκ3
  have hp3 := hp.comp hκ3
  have hU3 := hU.comp hκ3
  dsimp only [Function.comp_def] at hn3 hq3 hp3 hU3 hκ3 ha'3 hpk0_3 hpkAttr3
  dsimp only [Function.comp_def] at hinv3 hu3 hskU3 hch3 hst3 hlog3 hbit3 hr3 htape3 he2_3 he3_3
  have hctW := computableInPolyTime_keyHopCtWords hn3 hq3 hp3 hU3 ha'3 hpk0_3 hpkAttr3
    hch3 hbit3 hr3 htape3 s3 he2_3 he3_3
  have hst : ComputableInPolyTime _ E3 encPhase2State :=
    hκ3.prod ((hinv3.prod (hu3.prod hskU3)).prod
      ((hch3.fst'.prod (hst3.prod hctW)).prod (hlog3.prod hbit3)))
  exact (isPPTOn_phase2AdmissibleEval P noiseWordSampler Q adv hn hU hQ hp hq hnoise
    hAdv).preprocess hst

private abbrev KeyHopState : Type :=
  (ℕ × List ℕ × List ℕ) ×
    (List (List ℕ) × List (List ℕ) × List (List ℕ) × List (List ℕ)) ×
    ((WordChallenge × List Bool) × List (ℕ × ℕ))

private abbrev encKeyHopState : KeyHopState ↪ List Bool :=
  encPair (encPair encUnary (encPair (encList encNat) (encList encNat)))
    (encPair
      (encPair (encList (encList encNat))
        (encPair (encList (encList encNat))
          (encPair (encList (encList encNat)) (encList (encList encNat)))))
      (encPair (encPair encWordChallenge encBits) (encList (encPair encNat encNat))))

private noncomputable def keyHopBranch
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary) (x : KeyHopState) : ProbComp Bool := do
  let bit ← ProbComp.uniform Bool
  let r ← samplePolyMod (sampleBitWidth (P x.1.1).q x.1.1) (P x.1.1).n (P x.1.1).q
  let tailTape ← samplePolyListMod (sampleBitWidth (P x.1.1).q x.1.1)
    (P x.1.1).n (P x.1.1).q (tailCountPreOrder x.2.2.1.1.1)
  keyHopInnerTail P noiseWordSampler Q adv x.1.1 x.1.2.1 x.1.2.2
    x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2 x.2.2.1.1 x.2.2.1.2 x.2.2.2
    bit r tailTape

private noncomputable def keyHopTailComp
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary) (x : KeyHopState) : ProbComp Bool :=
  if (isWellFormedPreOrder (P x.1.1).q (P x.1.1).numAttrs x.2.2.1.1.1 &&
      hasDistinctLeavesPreOrder x.2.2.1.1.1) &&
      isLogAdmissibleWords (Q x.1.1) x.2.2.1.1.1 x.2.2.2 then
    keyHopBranch P noiseWordSampler Q adv x
  else
    return false

private theorem isPPTOn_keyHopBranch
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary)
    (hn : ComputableInPolyTime (fun κ => (P κ).n) encUnary encUnary)
    (hU : ComputableInPolyTime (fun κ => (P κ).numAttrs) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hp : ComputableInPolyTime (fun κ => (P κ).p) encUnary encNat)
    (hq : ComputableInPolyTime (fun κ => (P κ).q) encUnary encNat)
    (hnoise : IsPPTOn encUnary (encList encNat) noiseWordSampler)
    (hAdv : adv.IsPPT) :
    IsPPTOn encKeyHopState encBool (fun x => keyHopBranch P noiseWordSampler Q adv x) := by
  dsimp only [keyHopBranch]
  have hid : ComputableInPolyTime id encKeyHopState encKeyHopState := ComputableInPolyTime.id'
  have hκ := hid.fst'.fst'
  have hops := hid.snd'.snd'.fst'.fst'.fst'
  have hn' := hn.comp hκ
  have hq' := hq.comp hκ
  refine IsPPTOn.bind_with (isPPTOn_uniform_bool _) ?_
  let E1 := encPair encKeyHopState encBool
  have f1 := ComputableInPolyTime.fst encKeyHopState encBool
  have s1 := ComputableInPolyTime.snd encKeyHopState encBool
  have hw1 := computableInPolyTime_sampleBitWidth (hq'.comp f1) (hκ.comp f1)
  have hn1 := hn'.comp f1
  have hq1 := hq'.comp f1
  dsimp only [Function.comp_def] at hw1 hn1 hq1
  refine IsPPTOn.bind_with (isPPTOn_samplePolyMod hw1 hn1 hq1) ?_
  let E2 := encPair E1 (encList encNat)
  have f2 := ComputableInPolyTime.fst E1 (encList encNat)
  have s2 := ComputableInPolyTime.snd E1 (encList encNat)
  have ht2 := computableInPolyTime_tailCountPreOrder.comp (hops.comp (f1.comp f2))
  have hw2 := hw1.comp f2
  have hn2 := hn1.comp f2
  have hq2 := hq1.comp f2
  dsimp only [Function.comp_def] at ht2 hw2 hn2 hq2
  refine IsPPTOn.bind_with (isPPTOn_samplePolyListMod hw2 hn2 hq2 ht2) ?_
  let E3 := encPair E2 (encList (encList encNat))
  have f3 := ComputableInPolyTime.fst E2 (encList (encList encNat))
  have s3 := ComputableInPolyTime.snd E2 (encList (encList encNat))
  have p3 := f1.comp (f2.comp f3)
  have bit3 := s1.comp (f2.comp f3)
  have r3 := s2.comp f3
  dsimp only [Function.comp_def] at p3 bit3 r3
  have hst : ComputableInPolyTime _ E3 encKeyHopInnerState :=
    p3.fst'.prod (p3.snd'.fst'.prod (p3.snd'.snd'.prod (bit3.prod (r3.prod s3))))
  exact (isPPTOn_keyHopInnerTail P noiseWordSampler Q adv hn hU hQ hp hq hnoise hAdv).preprocess
    hst

private theorem isPPTOn_keyHopTailComp
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary)
    (hn : ComputableInPolyTime (fun κ => (P κ).n) encUnary encUnary)
    (hU : ComputableInPolyTime (fun κ => (P κ).numAttrs) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hp : ComputableInPolyTime (fun κ => (P κ).p) encUnary encNat)
    (hq : ComputableInPolyTime (fun κ => (P κ).q) encUnary encNat)
    (hnoise : IsPPTOn encUnary (encList encNat) noiseWordSampler)
    (hAdv : adv.IsPPT) :
    IsPPTOn encKeyHopState encBool (fun x => keyHopTailComp P noiseWordSampler Q adv x) := by
  dsimp only [keyHopTailComp]
  have hid : ComputableInPolyTime id encKeyHopState encKeyHopState := ComputableInPolyTime.id'
  have hκ := hid.fst'.fst'
  have hp1 := hid.snd'.snd'
  have hops := hp1.fst'.fst'.fst'
  have hlog1 := hp1.snd'
  have hq' := hq.comp hκ
  have hU' := hU.comp hκ
  have hQ' := hQ.comp hκ
  have hwf := computableInPolyTime_isWellFormedPreOrder.comp ((hq'.prod hU').prod hops)
  have hdist := computableInPolyTime_hasDistinctLeavesPreOrder.comp hops
  have hadm1 := computableInPolyTime_isLogAdmissibleWords hQ' hops hlog1
  have hcond := ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hwf hdist) hadm1
  dsimp only [Function.comp_def] at hcond
  have hbranch := isPPTOn_keyHopBranch P noiseWordSampler Q adv hn hU hQ hp hq hnoise hAdv
  exact IsPPTOn.cond hcond hbranch (ComputableInPolyTime.const false).isPPTOn

/-- **PPT Certificate for Hop 1 Reduction**: `nativeKeyHopReduction` is a uniform strict PPT
Module-LWE distinguisher whenever the parameters `(n, numAttrs, Q, p, q)`, the noise sampler,
and the word adversary `adv` are PPT. -/
theorem isPPT_nativeKeyHopReduction
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary)
    (hn : ComputableInPolyTime (fun κ => (P κ).n) encUnary encUnary)
    (hU : ComputableInPolyTime (fun κ => (P κ).numAttrs) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hp : ComputableInPolyTime (fun κ => (P κ).p) encUnary encNat)
    (hq : ComputableInPolyTime (fun κ => (P κ).q) encUnary encNat)
    (hnoise : IsPPTOn encUnary (encList encNat) noiseWordSampler)
    (hAdv : adv.IsPPT) :
    (nativeKeyHopReduction P noiseWordSampler Q adv).IsPPT := by
  have hword : IsPPTOn (encPair encUnary encBits) encBool
      (fun x : ℕ × List Bool => nativeKeyHopWordReduction P noiseWordSampler Q adv x.1 x.2) := by
    have heq : (fun x : ℕ × List Bool =>
          nativeKeyHopWordReduction P noiseWordSampler Q adv x.1 x.2) =
        fun x : ℕ × List Bool => (do
          let n := (P x.1).n
          let q := (P x.1).q
          let p := (P x.1).p
          let U := (P x.1).numAttrs
          let qCnt := Q x.1
          let pair := ModuleLWE.sampleDecoder.decode x.2
          let aUnpack := decodeMatrixCol (1 + U + qCnt) n pair.1
          let bRaw := decodeVecChunk (1 + U + qCnt) n pair.2
          let bScaled := bRaw.map (smulResidues n q p)
          let aAttr := (aUnpack.drop 1).take U
          let uVec := aUnpack.drop (1 + U)
          let pk0 := bScaled.getD 0 (zerosList n)
          let pkAttr := (bScaled.drop 1).take U
          let skUVec := bScaled.drop (1 + U)
          let invAttrVec := computeInvAttrVec p n U aAttr
          let a' ← samplePolyMod (sampleBitWidth q x.1) n q
          let pkWords := encWordPublicKey (a', pk0, pkAttr)
          let p1Out ← (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (keyGenWordOracle n q p U qCnt x.1 noiseWordSampler invAttrVec uVec skUVec))
            (adv.phase1 x.1 pkWords)).run []
          keyHopTailComp P noiseWordSampler Q adv
            ((x.1, a', pk0), (pkAttr, invAttrVec, uVec, skUVec), p1Out)) := by
      funext x
      rw [nativeKeyHopWordReduction_eq]
      rfl
    rw [heq]
    have hid0 := (ComputableInPolyTime.id' :
      ComputableInPolyTime id (encPair encUnary encBits) (encPair encUnary encBits))
    have hκ0 := hid0.fst'
    have hw0 := hid0.snd'
    have hn0 := hn.comp hκ0
    have hq0 := hq.comp hκ0
    have hp0 := hp.comp hκ0
    have hU0 := hU.comp hκ0
    have hQ0 := hQ.comp hκ0
    have hwidth0 := computableInPolyTime_sampleBitWidth hq0 hκ0
    refine IsPPTOn.bind_with (isPPTOn_samplePolyMod hwidth0 hn0 hq0) ?_
    let E1 := encPair (encPair encUnary encBits) (encList encNat)
    have hid1 := (ComputableInPolyTime.id' : ComputableInPolyTime id E1 E1)
    have f1 := hid1.fst'
    have ha'1 := hid1.snd'
    have hκ1 := f1.fst'
    have hn1 := hn.comp hκ1
    have hq1 := hq.comp hκ1
    have hp1 := hp.comp hκ1
    have hU1 := hU.comp hκ1
    have hQ1 := hQ.comp hκ1
    have hpair1 := ModuleLWE.sampleDecoder.computableInPolyTime.comp f1.snd'
    have hm1 := (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hU1) hQ1)
    have haUnpack1 := computableInPolyTime_decodeMatrixCol hm1 hn1 hpair1.fst'
    have hbRaw1 := computableInPolyTime_decodeVecChunk hm1 hn1 hpair1.snd'
    have hbScaled1 := computableInPolyTime_scalePolyVecResidues hn1 hq1 hp1 hbRaw1
    have haAttr1 := ComputableInPolyTime.listTakeWithInput
      (ComputableInPolyTime.listDropWithInput haUnpack1 (ComputableInPolyTime.const 1)) hU1
    have huVec1 := ComputableInPolyTime.listDropWithInput haUnpack1
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hU1)
    have hpk0_1 := computableInPolyTime_listGetD_dyn hbScaled1
      (ComputableInPolyTime.const 0) (computableInPolyTime_zerosList.comp hn1)
    have hpkAttr1 := ComputableInPolyTime.listTakeWithInput
      (ComputableInPolyTime.listDropWithInput hbScaled1 (ComputableInPolyTime.const 1)) hU1
    have hskUVec1 := ComputableInPolyTime.listDropWithInput hbScaled1
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hU1)
    have hinv1 := computableInPolyTime_computeInvAttrVec hp1 hn1 hU1 haAttr1
    have hpkW1 : ComputableInPolyTime _ E1 encBits :=
      ComputableInPolyTime.encoding_comp (ha'1.prod (hpk0_1.prod hpkAttr1))
    refine (isPPTOn_run_keyGenWordOracle hAdv.phase1.on
      hn1 hq1 hp1 hU1 hQ1 hκ1 hinv1 huVec1 hskUVec1 (hκ1.prod hpkW1)
      (ComputableInPolyTime.const []) (fun s => (P s.1.1).hq.pos) hnoise).bind_with ?_
    let E2 := encPair E1
      (encPair (encPair encWordChallenge encBits) (encList (encPair encNat encNat)))
    have f2 := ComputableInPolyTime.fst E1
      (encPair (encPair encWordChallenge encBits) (encList (encPair encNat encNat)))
    have s2 := ComputableInPolyTime.snd E1
      (encPair (encPair encWordChallenge encBits) (encList (encPair encNat encNat)))
    have hst : ComputableInPolyTime _ E2 encKeyHopState :=
      ((hκ1.comp f2).prod ((ha'1.comp f2).prod (hpk0_1.comp f2))).prod
        (((hpkAttr1.comp f2).prod ((hinv1.comp f2).prod
          ((huVec1.comp f2).prod (hskUVec1.comp f2)))).prod s2)
    exact (isPPTOn_keyHopTailComp P noiseWordSampler Q adv hn hU hQ hp hq hnoise hAdv).preprocess
      hst
  dsimp only [ModuleLWE.Distinguisher.IsPPT]
  have hfn :
      (fun x : ModuleLWE.Input (fun κ => 1 + (P κ).numAttrs + Q κ) (fun _ => 1)
          (fun κ => (P κ).n) (fun κ => (P κ).q) =>
        nativeKeyHopReduction P noiseWordSampler Q adv x.secParam x.matrix x.target) =
      (fun x => nativeKeyHopWordReduction P noiseWordSampler Q adv x.words.1 x.words.2) :=
    funext fun x => nativeKeyHopReduction_eq P noiseWordSampler Q adv x.secParam x.matrix x.target
  rw [hfn]
  exact hword.preprocess (prepare := ModuleLWE.Input.words)
    (ComputableInPolyTime.of_eq (encIn := ModuleLWE.encInput _ _ _ _) fun _ => rfl)

private noncomputable def ctHopCtWords
    (n q U : ℕ) (dPrime dMain : List ℕ) (pkAttr dLeaf : List (List ℕ))
    (chWord : WordChallenge) (bit : Bool) (tailTape : List (List ℕ)) : List Bool :=
  let msg := if bit then chWord.2.2 else chWord.2.1
  let cLeaf := computeLeafCiphertexts n q U pkAttr chWord.1 (zerosList n) tailTape dLeaf
  let cPrime := dPrime
  let cMain := addResiduesPad n q dMain msg
  encWordCiphertext (chWord.1, cLeaf, cPrime, cMain)

private theorem computableInPolyTime_ctHopCtWords {γ : Type} {encIn : γ ↪ List Bool}
    {n q U : γ → ℕ} {dPrime dMain : γ → List ℕ} {pkAttr dLeaf : γ → List (List ℕ)}
    {chWord : γ → WordChallenge} {bit : γ → Bool} {tailTape : γ → List (List ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hU : ComputableInPolyTime U encIn encUnary)
    (hdPrime : ComputableInPolyTime dPrime encIn (encList encNat))
    (hdMain : ComputableInPolyTime dMain encIn (encList encNat))
    (hpkAttr : ComputableInPolyTime pkAttr encIn (encList (encList encNat)))
    (hdLeaf : ComputableInPolyTime dLeaf encIn (encList (encList encNat)))
    (hch : ComputableInPolyTime chWord encIn encWordChallenge)
    (hbit : ComputableInPolyTime bit encIn encBool)
    (htape : ComputableInPolyTime tailTape encIn (encList (encList encNat))) :
    ComputableInPolyTime
      (fun x => ctHopCtWords (n x) (q x) (U x) (dPrime x) (dMain x)
        (pkAttr x) (dLeaf x) (chWord x) (bit x) (tailTape x))
      encIn encBits := by
  have hmsg : ComputableInPolyTime
      (fun x => if bit x = true then (chWord x).2.2 else (chWord x).2.1)
      encIn (encList encNat) :=
    ComputableInPolyTime.ite hbit hch.snd'.snd' hch.snd'.fst'
  have hcLeaf := computableInPolyTime_computeLeafCiphertexts hn hq hU hpkAttr
    hch.fst' (computableInPolyTime_zerosList.comp hn) htape hdLeaf
  have hcMain := computableInPolyTime_addResiduesPad.comp ((hn.prod hq).prod (hdMain.prod hmsg))
  have hres := ComputableInPolyTime.encoding_comp
    (hch.fst'.prod (hcLeaf.prod (hdPrime.prod hcMain)))
  dsimp only [Function.comp_def] at hres
  exact hres

private abbrev CtHopState : Type :=
  (ℕ × List ℕ × List ℕ) ×
    (List (List ℕ) × List (List ℕ) × List (List ℕ) × List (List ℕ) × List (List ℕ)) ×
    ((WordChallenge × List Bool) × List (ℕ × ℕ))

private abbrev encCtHopState : CtHopState ↪ List Bool :=
  encPair (encPair encUnary (encPair (encList encNat) (encList encNat)))
    (encPair
      (encPair (encList (encList encNat))
        (encPair (encList (encList encNat))
          (encPair (encList (encList encNat))
            (encPair (encList (encList encNat)) (encList (encList encNat))))))
      (encPair (encPair encWordChallenge encBits) (encList (encPair encNat encNat))))

private noncomputable def ctHopBranch
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary) (x : CtHopState) : ProbComp Bool := do
  let bit ← ProbComp.uniform Bool
  let tailTape ← samplePolyListMod (sampleBitWidth (P x.1.1).q x.1.1)
    (P x.1.1).n (P x.1.1).q (tailCountPreOrder x.2.2.1.1.1)
  let ctWords := ctHopCtWords (P x.1.1).n (P x.1.1).q (P x.1.1).numAttrs
    x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2.1 x.2.2.1.1 bit tailTape
  phase2AdmissibleEval P noiseWordSampler Q adv x.1.1
    x.2.1.2.2.1 x.2.1.2.2.2.1 x.2.1.2.2.2.2 x.2.2.1.1.1 x.2.2.1.2 ctWords
    x.2.2.2 bit

private noncomputable def ctHopTailComp
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary) (x : CtHopState) : ProbComp Bool :=
  if (isWellFormedPreOrder (P x.1.1).q (P x.1.1).numAttrs x.2.2.1.1.1 &&
      hasDistinctLeavesPreOrder x.2.2.1.1.1) &&
      isLogAdmissibleWords (Q x.1.1) x.2.2.1.1.1 x.2.2.2 then
    ctHopBranch P noiseWordSampler Q adv x
  else
    return false

private theorem isPPTOn_ctHopBranch
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary)
    (hn : ComputableInPolyTime (fun κ => (P κ).n) encUnary encUnary)
    (hU : ComputableInPolyTime (fun κ => (P κ).numAttrs) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hp : ComputableInPolyTime (fun κ => (P κ).p) encUnary encNat)
    (hq : ComputableInPolyTime (fun κ => (P κ).q) encUnary encNat)
    (hnoise : IsPPTOn encUnary (encList encNat) noiseWordSampler)
    (hAdv : adv.IsPPT) :
    IsPPTOn encCtHopState encBool (fun x => ctHopBranch P noiseWordSampler Q adv x) := by
  dsimp only [ctHopBranch]
  have hid : ComputableInPolyTime id encCtHopState encCtHopState := ComputableInPolyTime.id'
  have hκ := hid.fst'.fst'
  have hdPrime := hid.fst'.snd'.fst'
  have hdMain := hid.fst'.snd'.snd'
  have hpkAttr := hid.snd'.fst'.fst'
  have hdLeaf := hid.snd'.fst'.snd'.fst'
  have hinv := hid.snd'.fst'.snd'.snd'.fst'
  have hu := hid.snd'.fst'.snd'.snd'.snd'.fst'
  have hskU := hid.snd'.fst'.snd'.snd'.snd'.snd'
  have hp1 := hid.snd'.snd'
  have hops := hp1.fst'.fst'.fst'
  have hlog1 := hp1.snd'
  have hn' := hn.comp hκ
  have hq' := hq.comp hκ
  have hU' := hU.comp hκ
  refine IsPPTOn.bind_with (isPPTOn_uniform_bool _) ?_
  let E1 := encPair encCtHopState encBool
  have f1 := ComputableInPolyTime.fst encCtHopState encBool
  have s1 := ComputableInPolyTime.snd encCtHopState encBool
  have hw1 := computableInPolyTime_sampleBitWidth (hq'.comp f1) (hκ.comp f1)
  have ht1 := computableInPolyTime_tailCountPreOrder.comp (hops.comp f1)
  have hn1 := hn'.comp f1
  have hq1 := hq'.comp f1
  dsimp only [Function.comp_def] at hw1 ht1 hn1 hq1
  refine IsPPTOn.bind_with (isPPTOn_samplePolyListMod hw1 hn1 hq1 ht1) ?_
  let E2 := encPair E1 (encList (encList encNat))
  have f2 := ComputableInPolyTime.fst E1 (encList (encList encNat))
  have s2 := ComputableInPolyTime.snd E1 (encList (encList encNat))
  have p2_st := f1.comp f2
  have p2_bit := s1.comp f2
  have hn2 := hn'.comp p2_st
  have hq2 := hq'.comp p2_st
  have hU2 := hU'.comp p2_st
  have hκ2 := hκ.comp p2_st
  have hops2 := hops.comp p2_st
  have hp1_2 := hp1.comp p2_st
  have hdPrime2 := hdPrime.comp p2_st
  have hdMain2 := hdMain.comp p2_st
  have hpkAttr2 := hpkAttr.comp p2_st
  have hdLeaf2 := hdLeaf.comp p2_st
  have hinv2 := hinv.comp p2_st
  have hu2 := hu.comp p2_st
  have hskU2 := hskU.comp p2_st
  have hlog2 := hlog1.comp p2_st
  dsimp only [Function.comp_def] at p2_st p2_bit hn2 hq2 hU2 hκ2 hops2 hp1_2
  dsimp only [Function.comp_def] at hdPrime2 hdMain2 hpkAttr2 hdLeaf2 hinv2 hu2 hskU2 hlog2
  have hctW := computableInPolyTime_ctHopCtWords hn2 hq2 hU2 hdPrime2 hdMain2 hpkAttr2 hdLeaf2
    hp1_2.fst'.fst' p2_bit s2
  have hst : ComputableInPolyTime _ E2 encPhase2State :=
    hκ2.prod ((hinv2.prod (hu2.prod hskU2)).prod
      ((hops2.prod (hp1_2.fst'.snd'.prod hctW)).prod (hlog2.prod p2_bit)))
  exact (isPPTOn_phase2AdmissibleEval P noiseWordSampler Q adv hn hU hQ hp hq hnoise
    hAdv).preprocess hst

private theorem isPPTOn_ctHopTailComp
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary)
    (hn : ComputableInPolyTime (fun κ => (P κ).n) encUnary encUnary)
    (hU : ComputableInPolyTime (fun κ => (P κ).numAttrs) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hp : ComputableInPolyTime (fun κ => (P κ).p) encUnary encNat)
    (hq : ComputableInPolyTime (fun κ => (P κ).q) encUnary encNat)
    (hnoise : IsPPTOn encUnary (encList encNat) noiseWordSampler)
    (hAdv : adv.IsPPT) :
    IsPPTOn encCtHopState encBool (fun x => ctHopTailComp P noiseWordSampler Q adv x) := by
  dsimp only [ctHopTailComp]
  have hid : ComputableInPolyTime id encCtHopState encCtHopState := ComputableInPolyTime.id'
  have hκ := hid.fst'.fst'
  have hp1 := hid.snd'.snd'
  have hops := hp1.fst'.fst'.fst'
  have hlog1 := hp1.snd'
  have hq' := hq.comp hκ
  have hU' := hU.comp hκ
  have hQ' := hQ.comp hκ
  have hwf := computableInPolyTime_isWellFormedPreOrder.comp ((hq'.prod hU').prod hops)
  have hdist := computableInPolyTime_hasDistinctLeavesPreOrder.comp hops
  have hadm1 := computableInPolyTime_isLogAdmissibleWords hQ' hops hlog1
  have hcond := ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hwf hdist) hadm1
  dsimp only [Function.comp_def] at hcond
  have hbranch := isPPTOn_ctHopBranch P noiseWordSampler Q adv hn hU hQ hp hq hnoise hAdv
  exact IsPPTOn.cond hcond hbranch (ComputableInPolyTime.const false).isPPTOn

/-- **PPT Certificate for Hop 2 Reduction**: `nativeCtHopReduction` is a uniform strict PPT
Module-LWE distinguisher whenever the parameters `(n, numAttrs, Q, p, q)`, the noise sampler,
and the word adversary `adv` are PPT. -/
theorem isPPT_nativeCtHopReduction
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary)
    (hn : ComputableInPolyTime (fun κ => (P κ).n) encUnary encUnary)
    (hU : ComputableInPolyTime (fun κ => (P κ).numAttrs) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hp : ComputableInPolyTime (fun κ => (P κ).p) encUnary encNat)
    (hq : ComputableInPolyTime (fun κ => (P κ).q) encUnary encNat)
    (hnoise : IsPPTOn encUnary (encList encNat) noiseWordSampler)
    (hAdv : adv.IsPPT) :
    (nativeCtHopReduction P noiseWordSampler Q adv).IsPPT := by
  have hword : IsPPTOn (encPair encUnary encBits) encBool
      (fun x : ℕ × List Bool => nativeCtHopWordReduction P noiseWordSampler Q adv x.1 x.2) := by
    have heq : (fun x : ℕ × List Bool =>
          nativeCtHopWordReduction P noiseWordSampler Q adv x.1 x.2) =
        fun x : ℕ × List Bool => (do
          let n := (P x.1).n
          let q := (P x.1).q
          let p := (P x.1).p
          let U := (P x.1).numAttrs
          let qCnt := Q x.1
          let width := sampleBitWidth q x.1
          let pair := ModuleLWE.sampleDecoder.decode x.2
          let cUnpack := decodeMatrixCol (2 + U) n pair.1
          let dRaw := decodeVecChunk (2 + U) n pair.2
          let dScaled := dRaw.map (smulResidues n q p)
          let a' := cUnpack.getD 0 (zerosList n)
          let pk0 := cUnpack.getD 1 (zerosList n)
          let pkAttr := cUnpack.drop 2
          let dPrime := dScaled.getD 0 (zerosList n)
          let dMain := dScaled.getD 1 (zerosList n)
          let dLeaf := dScaled.drop 2
          let aAttr ← samplePolyListMod width n q U
          let uVec ← samplePolyListMod width n q qCnt
          let skUVec ← samplePolyListMod width n q qCnt
          let invAttrVec := computeInvAttrVec p n U aAttr
          let pkWords := encWordPublicKey (a', pk0, pkAttr)
          let p1Out ← (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (keyGenWordOracle n q p U qCnt x.1 noiseWordSampler invAttrVec uVec skUVec))
            (adv.phase1 x.1 pkWords)).run []
          ctHopTailComp P noiseWordSampler Q adv
            ((x.1, dPrime, dMain), (pkAttr, dLeaf, invAttrVec, uVec, skUVec), p1Out)) := by
      funext x
      rw [nativeCtHopWordReduction_eq]
      rfl
    rw [heq]
    have hid0 := (ComputableInPolyTime.id' :
      ComputableInPolyTime id (encPair encUnary encBits) (encPair encUnary encBits))
    have hκ0 := hid0.fst'
    have hwidth0 := computableInPolyTime_sampleBitWidth (hq.comp hκ0) hκ0
    refine IsPPTOn.bind_with
      (isPPTOn_samplePolyListMod hwidth0 (hn.comp hκ0) (hq.comp hκ0) (hU.comp hκ0)) ?_
    let E1 := encPair (encPair encUnary encBits) (encList (encList encNat))
    have f1 := ComputableInPolyTime.fst (encPair encUnary encBits) (encList (encList encNat))
    have hκ1 := f1.fst'
    refine IsPPTOn.bind_with
      (isPPTOn_samplePolyListMod (computableInPolyTime_sampleBitWidth (hq.comp hκ1) hκ1)
        (hn.comp hκ1) (hq.comp hκ1) (hQ.comp hκ1)) ?_
    let E2 := encPair E1 (encList (encList encNat))
    have f2 := ComputableInPolyTime.fst E1 (encList (encList encNat))
    have hκ2 := hκ1.comp f2
    refine IsPPTOn.bind_with
      (isPPTOn_samplePolyListMod (computableInPolyTime_sampleBitWidth (hq.comp hκ2) hκ2)
        (hn.comp hκ2) (hq.comp hκ2) (hQ.comp hκ2)) ?_
    let E3 := encPair E2 (encList (encList encNat))
    have f3 := ComputableInPolyTime.fst E2 (encList (encList encNat))
    have s3 := ComputableInPolyTime.snd E2 (encList (encList encNat))
    have f3_1 := f1.comp (f2.comp f3)
    have hκ3 := f3_1.fst'
    have hn3 := hn.comp hκ3
    have hq3 := hq.comp hκ3
    have hp3 := hp.comp hκ3
    have hU3 := hU.comp hκ3
    have hQ3 := hQ.comp hκ3
    have hpair3 := ModuleLWE.sampleDecoder.computableInPolyTime.comp f3_1.snd'
    have hm3 := ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) hU3
    have hcUnpack3 := computableInPolyTime_decodeMatrixCol hm3 hn3 hpair3.fst'
    have hdRaw3 := computableInPolyTime_decodeVecChunk hm3 hn3 hpair3.snd'
    have hdScaled3 := computableInPolyTime_scalePolyVecResidues hn3 hq3 hp3 hdRaw3
    have hzeros3 := computableInPolyTime_zerosList.comp hn3
    have ha'3 := computableInPolyTime_listGetD_dyn hcUnpack3
      (ComputableInPolyTime.const 0) hzeros3
    have hpk0_3 := computableInPolyTime_listGetD_dyn hcUnpack3
      (ComputableInPolyTime.const 1) hzeros3
    have hpkAttr3 := ComputableInPolyTime.listDropWithInput hcUnpack3
      (ComputableInPolyTime.const 2)
    have hdPrime3 := computableInPolyTime_listGetD_dyn hdScaled3
      (ComputableInPolyTime.const 0) hzeros3
    have hdMain3 := computableInPolyTime_listGetD_dyn hdScaled3
      (ComputableInPolyTime.const 1) hzeros3
    have hdLeaf3 := ComputableInPolyTime.listDropWithInput hdScaled3
      (ComputableInPolyTime.const 2)
    have haAttr3 := ComputableInPolyTime.snd (encPair encUnary encBits) (encList (encList encNat))
      |>.comp (f2.comp f3)
    have huVec3 := (ComputableInPolyTime.snd E1 (encList (encList encNat))).comp f3
    have hskUVec3 := s3
    have hinv3 := computableInPolyTime_computeInvAttrVec hp3 hn3 hU3 haAttr3
    have hpkW3 : ComputableInPolyTime _ E3 encBits :=
      ComputableInPolyTime.encoding_comp (ha'3.prod (hpk0_3.prod hpkAttr3))
    refine (isPPTOn_run_keyGenWordOracle hAdv.phase1.on
      hn3 hq3 hp3 hU3 hQ3 hκ3 hinv3 huVec3 hskUVec3 (hκ3.prod hpkW3)
      (ComputableInPolyTime.const []) (fun s => (P s.1.1.1.1).hq.pos) hnoise).bind_with ?_
    let E4 := encPair E3
      (encPair (encPair encWordChallenge encBits) (encList (encPair encNat encNat)))
    have f4 := ComputableInPolyTime.fst E3
      (encPair (encPair encWordChallenge encBits) (encList (encPair encNat encNat)))
    have s4 := ComputableInPolyTime.snd E3
      (encPair (encPair encWordChallenge encBits) (encList (encPair encNat encNat)))
    have hst : ComputableInPolyTime _ E4 encCtHopState :=
      ((hκ3.comp f4).prod ((hdPrime3.comp f4).prod (hdMain3.comp f4))).prod
        (((hpkAttr3.comp f4).prod ((hdLeaf3.comp f4).prod ((hinv3.comp f4).prod
          ((huVec3.comp f4).prod (hskUVec3.comp f4))))).prod s4)
    exact (isPPTOn_ctHopTailComp P noiseWordSampler Q adv hn hU hQ hp hq hnoise hAdv).preprocess
      hst
  dsimp only [ModuleLWE.Distinguisher.IsPPT]
  have hfn :
      (fun x : ModuleLWE.Input (fun κ => 2 + (P κ).numAttrs) (fun _ => 1)
          (fun κ => (P κ).n) (fun κ => (P κ).q) =>
        nativeCtHopReduction P noiseWordSampler Q adv x.secParam x.matrix x.target) =
      (fun x => nativeCtHopWordReduction P noiseWordSampler Q adv x.words.1 x.words.2) :=
    funext fun x => nativeCtHopReduction_eq P noiseWordSampler Q adv x.secParam x.matrix x.target
  rw [hfn]
  exact hword.preprocess (prepare := ModuleLWE.Input.words)
    (ComputableInPolyTime.of_eq (encIn := ModuleLWE.encInput _ _ _ _) fun _ => rfl)

end Papers.arxiv_2401_14076
