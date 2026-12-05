module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2403_02543.AffineCubeRREF
public import Papers.arxiv_2403_02543.Defs
public import Papers.arxiv_2403_02543.Juggle
public import Papers.arxiv_2403_02543.JuggleHash
public import Papers.arxiv_2403_02543.JuggleHashCore
public import Papers.arxiv_2403_02543.PCPAlgebra
public import Papers.arxiv_2403_02543.PCPOuterCodec
public import Papers.arxiv_2403_02543.PDQMALowerCore
public import Papers.arxiv_2403_02543.PDQMAProtocol

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.AffineCubeInterpPoly
import Papers.arxiv_2403_02543.FiniteFieldInterp
import Papers.arxiv_2403_02543.JuggleCore
import Papers.arxiv_2403_02543.JuggleHashEscape
import Papers.arxiv_2403_02543.PDQMAFiber

/-!
# `DQP/qpoly = ALL` Verifier Construction and Advice-State Helpers

Defines the universal polynomial-time `DQPVerifier` (`allVerifier`), the multilinear-extension
quantum advice state (`allAdvice`), projective-line fiber encoding (`allFiberMapBits`), and the
line-extrapolation and visit-miss bounds used to prove `DQP/qpoly = ALL` in `DQPQPoly`.

## Main definitions

* `Papers.arxiv_2403_02543.allVerifier`: universal P-uniform `DQPVerifier` for `DQP/qpoly = ALL`.
* `Papers.arxiv_2403_02543.allAdvice`: unit-norm multilinear-extension advice state for `L`.

## Main results

* `Papers.arxiv_2403_02543.norm_allAdvice`: `‖allAdvice L n‖ = 1`.
* `Papers.arxiv_2403_02543.neg_sum_line_eval_eq`: exact line extrapolation along `w + t • e`.
* `Papers.arxiv_2403_02543.all_visit_miss_le`: fiber visit-miss decay `≤ 1 / 1000`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode
open Turing.MultiTapeTM ComputableInPolyTime Matrix Finset Real
open scoped BigOperators

/-- Prime field size `p(n) ∈ [max 10 (n + 3), 2 * max 10 (n + 3)]` for `DQP/qpoly = ALL`. -/
def allPrime (n : ℕ) : ℕ := nextPrime (max 10 (n + 3))

/-- Bit-width `b(n) = (allPrime n).size` for encoding elements of `ZMod (allPrime n)`. -/
def allElemBits (n : ℕ) : ℕ := (allPrime n).size

/-- Advice register width `(n + 1) * b(n)` encoding `(z, y) ∈ (ZMod p)^n × ZMod p`. -/
@[expose] def allWitLen (n : ℕ) : ℕ := (n + 1) * allElemBits n

theorem allWitLen_eq (n : ℕ) : allWitLen n = (n + 1) * allElemBits n := rfl

/-- Clean projective-line direction output width `1 + n * b(n)`. -/
@[expose] def allOutLen (n : ℕ) : ℕ := 1 + n * allElemBits n

theorem allOutLen_eq (n : ℕ) : allOutLen n = 1 + n * allElemBits n := rfl

/-- Hash output bitwidth `k(n) = (2 * allPrime n).size` satisfying `2 p ≤ 2^k ≤ 4 p`. -/
def allHashK (n : ℕ) : ℕ := (2 * allPrime n).size

/-- Number of hash-assisted juggling rounds `16 * p * (b + 30)` on each projective line fiber. -/
def allJuggleRounds (n : ℕ) : ℕ := 16 * allPrime n * (allElemBits n + 30)

theorem allJuggleRounds_eq (n : ℕ) :
    allJuggleRounds n = 16 * allPrime n * (allElemBits n + 30) := by
  unfold allJuggleRounds; rfl

/-- Total register width for the `DQP/qpoly = ALL` verifier. -/
@[expose] def allTotalWidth (outStart hashOutStart : ℕ → ℕ) (n : ℕ) : ℕ :=
  outStart n + allOutLen n +
    (hashOutStart (allWitLen n + allHashK n) + (allWitLen n + allHashK n))

theorem allTotalWidth_eq (outStart hashOutStart : ℕ → ℕ) (n : ℕ) :
    allTotalWidth outStart hashOutStart n =
      outStart n + allOutLen n +
        (hashOutStart (allWitLen n + allHashK n) + (allWitLen n + allHashK n)) := rfl

theorem allPrime_spec (n : ℕ) :
    (allPrime n).Prime ∧ 10 ≤ allPrime n ∧ n + 3 ≤ allPrime n := by
  unfold allPrime
  have hM : 2 ≤ max 10 (n + 3) := le_trans (by norm_num) (le_max_left _ _)
  obtain ⟨hp, hge, _⟩ := nextPrime_spec hM
  exact ⟨hp, le_trans (le_max_left _ _) hge, le_trans (le_max_right _ _) hge⟩

theorem allPrime_lt_two_pow (n : ℕ) : allPrime n < 2 ^ allElemBits n := by
  unfold allElemBits; exact Nat.lt_size_self _

theorem allHashK_bounds (n : ℕ) :
    2 * allPrime n ≤ 2 ^ allHashK n ∧ 2 ^ allHashK n ≤ 4 * allPrime n := by
  unfold allHashK
  have hpos : 0 < 2 * allPrime n := by have := (allPrime_spec n).2.1; omega
  have hlt : 2 * allPrime n < 2 ^ (2 * allPrime n).size := Nat.lt_size_self _
  have hs_pos : 1 ≤ (2 * allPrime n).size := by
    by_contra h0; have hz : (2 * allPrime n).size = 0 := by omega
    rw [hz] at hlt; omega
  have hge : 2 ^ ((2 * allPrime n).size - 1) ≤ 2 * allPrime n := by
    by_contra hlt'
    have hle : (2 * allPrime n).size ≤ (2 * allPrime n).size - 1 := Nat.size_le.mpr (by omega)
    omega
  have hpow : 2 ^ (2 * allPrime n).size = 2 * 2 ^ ((2 * allPrime n).size - 1) := by
    conv_lhs => rw [show (2 * allPrime n).size = ((2 * allPrime n).size - 1) + 1 by omega,
      pow_succ']
  exact ⟨hlt.le, by omega⟩

theorem computableInPolyTime_allPrime :
    ComputableInPolyTime allPrime encUnary encUnary := by
  unfold allPrime
  have h1 : ComputableInPolyTime (fun n : ℕ => n + 3) encUnary encUnary :=
    unary_add' id' (const 3)
  have hmax : ComputableInPolyTime (fun n : ℕ => max 10 (n + 3)) encUnary encUnary := by
    have hle := binary_le' (const 10) (unary_to_binary.comp h1)
    exact (hle.ite' h1 (const 10)).of_enc_eq fun n => congrArg encUnary <| by
      simp only [Function.comp_apply, decide_eq_true_eq]
      split_ifs with h <;> omega
  exact (computableInPolyTime_nextPrime.comp hmax).of_enc_eq fun _ => congrArg encUnary rfl

theorem computableInPolyTime_allElemBits :
    ComputableInPolyTime allElemBits encUnary encUnary := by
  exact (computableInPolyTime_natSize.comp computableInPolyTime_allPrime).of_enc_eq fun _ =>
    congrArg encUnary (by dsimp only [Function.comp_apply, allElemBits])

theorem computableInPolyTime_allWitLen :
    ComputableInPolyTime allWitLen encUnary encUnary :=
  (unary_mul' (unary_add' id' (const 1)) computableInPolyTime_allElemBits).of_enc_eq fun _ =>
    congrArg encUnary rfl

theorem computableInPolyTime_allOutLen :
    ComputableInPolyTime allOutLen encUnary encUnary :=
  (unary_add' (const 1) (unary_mul' id' computableInPolyTime_allElemBits)).of_enc_eq fun _ =>
    congrArg encUnary rfl

theorem computableInPolyTime_allHashK :
    ComputableInPolyTime allHashK encUnary encUnary := by
  exact (computableInPolyTime_natSize.comp
    (unary_mul' (const 2) computableInPolyTime_allPrime)).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply, allHashK])

theorem computableInPolyTime_allJuggleRounds :
    ComputableInPolyTime allJuggleRounds encUnary encUnary := by
  exact (unary_mul' (unary_mul' (const 16) computableInPolyTime_allPrime)
    (unary_add' computableInPolyTime_allElemBits (const 30))).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply, allJuggleRounds])

theorem computableInPolyTime_allTotalWidth {outStart hashOutStart : ℕ → ℕ}
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hHOS : ComputableInPolyTime hashOutStart encUnary encUnary) :
    ComputableInPolyTime (allTotalWidth outStart hashOutStart) encUnary encUnary := by
  have hWK := unary_add' computableInPolyTime_allWitLen computableInPolyTime_allHashK
  exact (unary_add' (unary_add' hOS computableInPolyTime_allOutLen)
    (unary_add' (hHOS.comp hWK) hWK)).of_enc_eq fun _ => congrArg encUnary rfl

/-- Bit-level projective-line fiber representative map `(n, inp ++ x) ↦ (ok && zOk) :: pack(e)`
computing `canonRepNat p [] wRaw zRaw` for the point `wRaw = x ∈ {0, 1}^n ⊆ (ZMod p)^n`. -/
@[expose] def allFiberMapBits (q : ℕ × List Bool) : List Bool :=
  let n := q.1
  let inp := q.2.take (allWitLen n)
  let x := q.2.drop (allWitLen n)
  let p := allPrime n
  let b := allElemBits n
  let wRaw := (List.range n).map fun i => if x.getD i false then 1 else 0
  let zRaw := unpackRawUnaryList p b n (inp.take (n * b))
  let zOk := zRaw.all fun a => decide (a < p)
  let res := canonRepNat p [] wRaw zRaw
  (res.1 && zOk) :: packNatList p b res.2

theorem allFiberMapBits_eq (q : ℕ × List Bool) :
    allFiberMapBits q =
      let n := q.1
      let inp := q.2.take (allWitLen n)
      let x := q.2.drop (allWitLen n)
      let p := allPrime n
      let b := allElemBits n
      let wRaw := (List.range n).map fun i => if x.getD i false then 1 else 0
      let zRaw := unpackRawUnaryList p b n (inp.take (n * b))
      let zOk := zRaw.all fun a => decide (a < p)
      let res := canonRepNat p [] wRaw zRaw
      (res.1 && zOk) :: packNatList p b res.2 := rfl

theorem computableInPolyTime_allFiberMapBits :
    ComputableInPolyTime allFiberMapBits (encPair encUnary encBits) encBits := by
  let encIn := encPair encUnary encBits
  let encL := encList encUnary
  have hn : ComputableInPolyTime (fun q : ℕ × List Bool => q.1) encIn encUnary := fst _ _
  have hbits : ComputableInPolyTime (fun q : ℕ × List Bool => q.2) encIn encBits := snd _ _
  have hp := computableInPolyTime_allPrime.comp hn
  have hb := computableInPolyTime_allElemBits.comp hn
  have hW := computableInPolyTime_allWitLen.comp hn
  have hinp := bitsTakeWithInput hbits hW
  have hx := bitsDropWithInput hbits hW
  have hnb := unary_mul' hn hb
  have hwRaw : ComputableInPolyTime
      (fun q : ℕ × List Bool =>
        (List.range q.1).map fun i => if (q.2.drop (allWitLen q.1)).getD i false then 1 else 0)
      encIn encL := by
    refine mapWithInput (f := fun q i =>
        if (q.2.drop (allWitLen q.1)).getD i false then 1 else 0) (range.comp hn) ?_
    have hbit := listGetDWithInput (bitsToList.comp (hx.comp (fst encIn encUnary)))
      (snd encIn encUnary) false
    exact (hbit.ite' (const 1) (const 0)).of_enc_eq fun _ => congrArg encUnary rfl
  have hzRaw := computableInPolyTime_unpackRawUnaryList hp hb hn (bitsTakeWithInput hinp hnb)
  have hzOk : ComputableInPolyTime
      (fun q : ℕ × List Bool =>
        (unpackRawUnaryList (allPrime q.1) (allElemBits q.1) q.1
          ((q.2.take (allWitLen q.1)).take (q.1 * allElemBits q.1))).all
          fun a => decide (a < allPrime q.1))
      encIn encBool :=
    allWith (binary_lt' (unary_to_binary.comp (snd encUnary encUnary))
      (unary_to_binary.comp (fst encUnary encUnary))) hp hzRaw
  have hres := computableInPolyTime_canonRepNat.comp
    (((hp.prod (const (encOut := encBasisNat) [])).prod hwRaw).prod hzRaw)
  have hflag := bool_and' ((fst encBool encL).comp hres) hzOk
  have hvecBin : ComputableInPolyTime
      (fun q : ℕ × List Bool =>
        (canonRepNat (allPrime q.1) []
          ((List.range q.1).map fun i => if (q.2.drop (allWitLen q.1)).getD i false then 1 else 0)
          (unpackRawUnaryList (allPrime q.1) (allElemBits q.1) q.1
            ((q.2.take (allWitLen q.1)).take (q.1 * allElemBits q.1)))).2)
      encIn (encList encNat) :=
    ((ComputableInPolyTime.map unary_to_binary).comp ((snd encBool encL).comp hres)).of_enc_eq
      fun _ => congrArg (encList encNat) (by simp)
  have hpack := computableInPolyTime_packNatList (unary_to_binary.comp hp) hb hvecBin
  exact (bitsCons hflag hpack).of_enc_eq fun _ => rfl

/-- Single nonzero-point lookup on the projective line `w + t • e` (`t ∈ {1, …, p - 1}`). -/
@[expose] def allLineEntry (p : ℕ) (w e : List ℕ) (zyList : List (List ℕ × ℕ)) (t : ℕ) :
    Bool × ℕ :=
  let zPt := vecAddMod p w (vecSmulMod p t e)
  let hits := zyList.filter fun zy => zy.1 == zPt
  let y0 := (hits.getD 0 ([], 0)).2
  (decide (1 ≤ hits.length), y0)

theorem allLineEntry_eq (p : ℕ) (w e : List ℕ) (zyList : List (List ℕ × ℕ)) (t : ℕ) :
    allLineEntry p w e zyList t =
      let zPt := vecAddMod p w (vecSmulMod p t e)
      let hits := zyList.filter fun zy => zy.1 == zPt
      let y0 := (hits.getD 0 ([], 0)).2
      (decide (1 ≤ hits.length), y0) := rfl

/-- Gate sequence of the `DQP/qpoly = ALL` verifier: empty for `n = 0`, and clean fiber
projection followed by `allJuggleRounds n` hash-juggling steps for `n ≥ 1`. -/
@[expose] def allGates (outStart : ℕ → ℕ) (gen hashGen : List Bool → List GateCode)
    (x : List Bool) : List DQPGate :=
  let n := x.length
  if n = 0 then []
  else
    let ancStart := outStart n + allOutLen n
    codesToDQPGates (gen x) ++
      repeatCircuit (allJuggleRounds n)
        (hashJuggleStep hashGen 0 (allWitLen n) (allHashK n) ancStart)

theorem allGates_eq (outStart : ℕ → ℕ) (gen hashGen : List Bool → List GateCode) (x : List Bool) :
    allGates outStart gen hashGen x =
      let n := x.length
      if n = 0 then []
      else
        let ancStart := outStart n + allOutLen n
        codesToDQPGates (gen x) ++
          repeatCircuit (allJuggleRounds n)
            (hashJuggleStep hashGen 0 (allWitLen n) (allHashK n) ancStart) := rfl

/-- Classical postprocessor for `DQP/qpoly = ALL`: reads the `y`-coordinate directly for `n = 0`,
and extrapolates `P_n(x) = - ∑_{t=1}^{p-1} P_n(x + t • e)` along the observed projective line
fiber for `n ≥ 1`. -/
@[expose] def allAcceptFn (outStart : ℕ → ℕ) (gen hashGen : List Bool → List GateCode)
    (p_in : List Bool × List (List Bool)) : Bool :=
  let x := p_in.1
  let hist := p_in.2
  let n := x.length
  let p := allPrime n
  let b := allElemBits n
  if n = 0 then
    decide (binaryValue ((hist.getD 0 []).take b) = 1)
  else
    let ancStart := outStart n + allOutLen n
    let t0 := (gen x).length
    let L_jug := (hashJuggleStep hashGen 0 (allWitLen n) (allHashK n) ancStart).length
    let R := allJuggleRounds n
    let OS := outStart n
    let S := (List.range (R + 1)).map fun r => hist.getD (t0 + r * L_jug) []
    let wRaw := (List.range n).map fun i => if x.getD i false then 1 else 0
    let eRaw := unpackRawUnaryList p b n (((S.getD 0 []).drop (OS + 1)).take (n * b))
    let zyList := S.map (decodeSampleZY p b n)
    let entries := (List.range (p - 1)).map fun j => allLineEntry p wRaw eRaw zyList (j + 1)
    let sumY := (entries.map (·.2)).sum
    let val0 := modUnary (p - modUnary sumY p) p
    (S.getD 0 []).getD OS false &&
      eRaw.all (fun a => decide (a < p)) &&
      allSamplesInRange p zyList &&
      entries.all (·.1) &&
      decide (val0 = 1)

theorem allAcceptFn_eq (outStart : ℕ → ℕ) (gen hashGen : List Bool → List GateCode)
    (p_in : List Bool × List (List Bool)) :
    allAcceptFn outStart gen hashGen p_in =
      let x := p_in.1
      let hist := p_in.2
      let n := x.length
      let p := allPrime n
      let b := allElemBits n
      if n = 0 then
        decide (binaryValue ((hist.getD 0 []).take b) = 1)
      else
        let ancStart := outStart n + allOutLen n
        let t0 := (gen x).length
        let L_jug := (hashJuggleStep hashGen 0 (allWitLen n) (allHashK n) ancStart).length
        let R := allJuggleRounds n
        let OS := outStart n
        let S := (List.range (R + 1)).map fun r => hist.getD (t0 + r * L_jug) []
        let wRaw := (List.range n).map fun i => if x.getD i false then 1 else 0
        let eRaw := unpackRawUnaryList p b n (((S.getD 0 []).drop (OS + 1)).take (n * b))
        let zyList := S.map (decodeSampleZY p b n)
        let entries := (List.range (p - 1)).map fun j => allLineEntry p wRaw eRaw zyList (j + 1)
        let sumY := (entries.map (·.2)).sum
        let val0 := modUnary (p - modUnary sumY p) p
        (S.getD 0 []).getD OS false &&
          eRaw.all (fun a => decide (a < p)) &&
          allSamplesInRange p zyList &&
          entries.all (·.1) &&
          decide (val0 = 1) := rfl

private def allJuggleStep (outStart : ℕ → ℕ) (hashGen : List Bool → List GateCode) (n : ℕ) :
    List DQPGate :=
  hashJuggleStep hashGen 0 (allWitLen n) (allHashK n) (outStart n + allOutLen n)

private def allSamples (outStart : ℕ → ℕ) (gen hashGen : List Bool → List GateCode)
    (q : List Bool × List (List Bool)) : List (List Bool) :=
  let n := q.1.length
  let t0 := (gen q.1).length
  let L_jug := (allJuggleStep outStart hashGen n).length
  (List.range (allJuggleRounds n + 1)).map fun r => q.2.getD (t0 + r * L_jug) []

private theorem computableInPolyTime_allJuggleStep {outStart : ℕ → ℕ}
    {hashGen : List Bool → List GateCode}
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hHgen : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime (allJuggleStep outStart hashGen) encUnary (encList encDQPGate) := by
  have hanc := unary_add' hOS computableInPolyTime_allOutLen
  exact ((computableInPolyTime_hashJuggleStep hHgen).comp
    (((const 0).prod computableInPolyTime_allWitLen).prod
      (computableInPolyTime_allHashK.prod hanc))).of_enc_eq fun _ =>
        congrArg (encList encDQPGate) (by dsimp only [Function.comp_apply, allJuggleStep])

theorem computableInPolyTime_allGates {outStart : ℕ → ℕ}
    {gen hashGen : List Bool → List GateCode}
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hgen : ComputableInPolyTime gen encBits (encList encGateCode))
    (hHgen : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime (allGates outStart gen hashGen) encBits (encList encDQPGate) := by
  have hn := length_bits
  have hcond := unary_beq hn (const 0)
  have hstep := (computableInPolyTime_allJuggleStep hOS hHgen).comp hn
  have hrep := computableInPolyTime_repeatCircuit (computableInPolyTime_allJuggleRounds.comp hn)
    hstep
  have hgenG := computableInPolyTime_codesToDQPGates hgen
  have hbody := (listAppend encDQPGate).comp (hgenG.prod hrep)
  exact (hcond.ite' (const []) hbody).of_enc_eq fun x => congrArg (encList encDQPGate) <| by
    unfold allGates allJuggleStep
    simp only [Function.comp_apply, beq_iff_eq]

private theorem computableInPolyTime_allSamples {outStart : ℕ → ℕ}
    {gen hashGen : List Bool → List GateCode}
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hgen : ComputableInPolyTime gen encBits (encList encGateCode))
    (hHgen : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime (allSamples outStart gen hashGen)
      (encPair encBits (encList encBits)) (encList encBits) := by
  let encIn := encPair encBits (encList encBits)
  have hx : ComputableInPolyTime (fun q : List Bool × List (List Bool) => q.1) encIn encBits :=
    fst _ _
  have hhist : ComputableInPolyTime (fun q : List Bool × List (List Bool) => q.2)
      encIn (encList encBits) := snd _ _
  have hn := length_bits.comp hx
  have ht0 : ComputableInPolyTime (fun q : List Bool × List (List Bool) => (gen q.1).length)
      encIn encUnary :=
    ((length_list encGateCode).comp (hgen.comp hx)).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply])
  have hLjug : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) =>
        (allJuggleStep outStart hashGen q.1.length).length) encIn encUnary :=
    ((length_list encDQPGate).comp
      ((computableInPolyTime_allJuggleStep hOS hHgen).comp hn)).of_enc_eq fun _ =>
        congrArg encUnary (by dsimp only [Function.comp_apply])
  have hR := computableInPolyTime_allJuggleRounds.comp hn
  have hq := fst encIn encUnary
  have hr := snd encIn encUnary
  have hbody : ComputableInPolyTime
      (fun qr : (List Bool × List (List Bool)) × ℕ =>
        qr.1.2.getD ((gen qr.1.1).length +
          qr.2 * (allJuggleStep outStart hashGen qr.1.1.length).length) [])
      (encPair encIn encUnary) encBits :=
    (listGetDWithInput (hhist.comp hq)
      (unary_add' (ht0.comp hq) (unary_mul' hr (hLjug.comp hq))) []).of_enc_eq fun _ =>
        congrArg encBits (by dsimp only [Function.comp_apply])
  have hlenR : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) => allJuggleRounds q.1.length + 1) encIn encUnary :=
    (unary_add' hR (const 1)).of_enc_eq fun _ =>
      congrArg encUnary (by dsimp only [Function.comp_apply])
  exact (mapWithInput (f := fun (q : List Bool × List (List Bool)) (r : ℕ) =>
      q.2.getD ((gen q.1).length + r * (allJuggleStep outStart hashGen q.1.length).length) [])
    (range.comp hlenR) hbody).of_enc_eq fun _ =>
      congrArg (encList encBits) (by dsimp only [Function.comp_apply, allSamples])

private def allEntries (outStart : ℕ → ℕ) (gen hashGen : List Bool → List GateCode)
    (q : List Bool × List (List Bool)) : List (Bool × ℕ) :=
  let n := q.1.length
  let p := allPrime n
  let b := allElemBits n
  let S := allSamples outStart gen hashGen q
  let wRaw := (List.range n).map fun i => if q.1.getD i false then 1 else 0
  let eRaw := unpackRawUnaryList p b n (((S.getD 0 []).drop (outStart n + 1)).take (n * b))
  let zyList := S.map (decodeSampleZY p b n)
  (List.range (p - 1)).map fun j => allLineEntry p wRaw eRaw zyList (j + 1)

private def allZYList (outStart : ℕ → ℕ) (gen hashGen : List Bool → List GateCode)
    (q : List Bool × List (List Bool)) : List (List ℕ × ℕ) :=
  let n := q.1.length
  (allSamples outStart gen hashGen q).map (decodeSampleZY (allPrime n) (allElemBits n) n)

private theorem computableInPolyTime_allZYList {outStart : ℕ → ℕ}
    {gen hashGen : List Bool → List GateCode}
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hgen : ComputableInPolyTime gen encBits (encList encGateCode))
    (hHgen : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime (allZYList outStart gen hashGen)
      (encPair encBits (encList encBits)) (encList (encPair (encList encUnary) encUnary)) := by
  let encIn := encPair encBits (encList encBits)
  let encZY := encPair (encList encUnary) encUnary
  have hx : ComputableInPolyTime (fun q : List Bool × List (List Bool) => q.1) encIn encBits :=
    fst _ _
  have hn := length_bits.comp hx
  have hp := computableInPolyTime_allPrime.comp hn
  have hb := computableInPolyTime_allElemBits.comp hn
  have hnb := unary_mul' hn hb
  have hS := computableInPolyTime_allSamples hOS hgen hHgen
  have hq := fst encIn encBits
  have hs := snd encIn encBits
  have hz := computableInPolyTime_unpackRawUnaryList (hp.comp hq) (hb.comp hq) (hn.comp hq)
    (bitsTakeWithInput hs (hnb.comp hq))
  have hy := binary_min_unary' (hp.comp hq) (bitsBinaryValue.comp
    (bitsTakeWithInput (bitsDropWithInput hs (hnb.comp hq)) (hb.comp hq)))
  have hbody : ComputableInPolyTime
      (fun qs : (List Bool × List (List Bool)) × List Bool =>
        decodeSampleZY (allPrime qs.1.1.length) (allElemBits qs.1.1.length) qs.1.1.length qs.2)
      (encPair encIn encBits) encZY :=
    (hz.prod hy).of_enc_eq fun _ => congrArg encZY rfl
  exact (mapWithInput (f := fun (q : List Bool × List (List Bool)) (s : List Bool) =>
      decodeSampleZY (allPrime q.1.length) (allElemBits q.1.length) q.1.length s)
    hS hbody).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_allEntries {outStart : ℕ → ℕ}
    {gen hashGen : List Bool → List GateCode}
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hgen : ComputableInPolyTime gen encBits (encList encGateCode))
    (hHgen : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime (allEntries outStart gen hashGen)
      (encPair encBits (encList encBits)) (encList (encPair encBool encUnary)) := by
  let encIn := encPair encBits (encList encBits)
  let encL := encList encUnary
  let encZY := encPair encL encUnary
  have hx : ComputableInPolyTime (fun q : List Bool × List (List Bool) => q.1) encIn encBits :=
    fst _ _
  have hn := length_bits.comp hx
  have hp := computableInPolyTime_allPrime.comp hn
  have hb := computableInPolyTime_allElemBits.comp hn
  have hOSx := hOS.comp hn
  have hnb := unary_mul' hn hb
  have hS := computableInPolyTime_allSamples hOS hgen hHgen
  have hS0 := listGetDWithInput hS (const 0) []
  have hwRaw : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) =>
        (List.range q.1.length).map fun i => if q.1.getD i false then 1 else 0)
      encIn encL := by
    have hbit := listGetDWithInput (bitsToList.comp (hx.comp (fst encIn encUnary)))
      (snd encIn encUnary) false
    have hbody : ComputableInPolyTime
        (fun qi : (List Bool × List (List Bool)) × ℕ => if qi.1.1.getD qi.2 false then 1 else 0)
        (encPair encIn encUnary) encUnary :=
      (hbit.ite' (const 1) (const 0)).of_enc_eq fun _ => congrArg encUnary rfl
    exact (mapWithInput (f := fun (q : List Bool × List (List Bool)) (i : ℕ) =>
        if q.1.getD i false then 1 else 0) (range.comp hn) hbody).of_enc_eq fun _ => rfl
  have heRaw : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) =>
        let n := q.1.length
        unpackRawUnaryList (allPrime n) (allElemBits n) n
          ((((allSamples outStart gen hashGen q).getD 0 []).drop (outStart n + 1)).take
            (n * allElemBits n)))
      encIn encL :=
    (computableInPolyTime_unpackRawUnaryList hp hb hn
      (bitsTakeWithInput (bitsDropWithInput hS0 (unary_add' hOSx (const 1))) hnb)).of_enc_eq
      fun _ => rfl
  have hzyList := computableInPolyTime_allZYList hOS hgen hHgen
  have hq := fst encIn encUnary
  have hj := snd encIn encUnary
  have hp' := hp.comp hq
  have ht := unary_add' hj (const 1)
  have hzPt := computableInPolyTime_vecAddMod.comp (hp'.prod ((hwRaw.comp hq).prod
    (computableInPolyTime_vecSmulMod.comp ((hp'.prod ht).prod (heRaw.comp hq)))))
  have hhits := filterWith (test := fun r : List ℕ × (List ℕ × ℕ) => r.2.1 == r.1)
    (ComputableInPolyTime.beq ((fst encL encUnary).comp (snd encL encZY)) (fst encL encZY))
    hzPt (hzyList.comp hq)
  have hlen := (length_list encZY).comp hhits
  have hok := binary_le' (const 1) (unary_to_binary.comp hlen)
  have hy0 := (snd encL encUnary).comp (listGetDWithInput hhits (const 0) ([], 0))
  have hbody : ComputableInPolyTime
      (fun qj : (List Bool × List (List Bool)) × ℕ =>
        let n := qj.1.1.length
        let p := allPrime n
        let b := allElemBits n
        let S := allSamples outStart gen hashGen qj.1
        let wRaw := (List.range n).map fun i => if qj.1.1.getD i false then 1 else 0
        let eRaw := unpackRawUnaryList p b n (((S.getD 0 []).drop (outStart n + 1)).take (n * b))
        allLineEntry p wRaw eRaw (allZYList outStart gen hashGen qj.1) (qj.2 + 1))
      (encPair encIn encUnary) (encPair encBool encUnary) :=
    (hok.prod hy0).of_enc_eq fun _ => congrArg (encPair encBool encUnary) rfl
  exact (mapWithInput (f := fun (q : List Bool × List (List Bool)) (j : ℕ) =>
      let n := q.1.length
      let p := allPrime n
      let b := allElemBits n
      let S := allSamples outStart gen hashGen q
      let wRaw := (List.range n).map fun i => if q.1.getD i false then 1 else 0
      let eRaw := unpackRawUnaryList p b n (((S.getD 0 []).drop (outStart n + 1)).take (n * b))
      allLineEntry p wRaw eRaw (allZYList outStart gen hashGen q) (j + 1))
    (range.comp (unary_sub' hp (const 1))) hbody).of_enc_eq fun _ => rfl

theorem computableInPolyTime_allAcceptFn {outStart : ℕ → ℕ}
    {gen hashGen : List Bool → List GateCode}
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hgen : ComputableInPolyTime gen encBits (encList encGateCode))
    (hHgen : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime (allAcceptFn outStart gen hashGen)
      (encPair encBits (encList encBits)) encBool := by
  let encIn := encPair encBits (encList encBits)
  let encL := encList encUnary
  let encZY := encPair encL encUnary
  have hx : ComputableInPolyTime (fun q : List Bool × List (List Bool) => q.1) encIn encBits :=
    fst _ _
  have hhist : ComputableInPolyTime (fun q : List Bool × List (List Bool) => q.2)
      encIn (encList encBits) := snd _ _
  have hn := length_bits.comp hx
  have hp := computableInPolyTime_allPrime.comp hn
  have hb := computableInPolyTime_allElemBits.comp hn
  have hOSx := hOS.comp hn
  have hnb := unary_mul' hn hb
  have h0branch : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) =>
        decide (binaryValue ((q.2.getD 0 []).take (allElemBits q.1.length)) = 1))
      encIn encBool :=
    (ComputableInPolyTime.beq (bitsBinaryValue.comp
      (bitsTakeWithInput (listGetDWithInput hhist (const 0) []) hb)) (const 1)).of_enc_eq
      fun _ => congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  have hS := computableInPolyTime_allSamples hOS hgen hHgen
  have hS0 := listGetDWithInput hS (const 0) []
  have heRaw : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) =>
        let n := q.1.length
        unpackRawUnaryList (allPrime n) (allElemBits n) n
          ((((allSamples outStart gen hashGen q).getD 0 []).drop (outStart n + 1)).take
            (n * allElemBits n)))
      encIn encL :=
    (computableInPolyTime_unpackRawUnaryList hp hb hn
      (bitsTakeWithInput (bitsDropWithInput hS0 (unary_add' hOSx (const 1))) hnb)).of_enc_eq
      fun _ => rfl
  have hzyList := computableInPolyTime_allZYList hOS hgen hHgen
  have hentries := computableInPolyTime_allEntries hOS hgen hHgen
  have hflag0 := listGetDWithInput (bitsToList.comp hS0) hOSx false
  have heOk := allWith (binary_lt' (unary_to_binary.comp (snd encUnary encUnary))
    (unary_to_binary.comp (fst encUnary encUnary))) hp heRaw
  have hsamplesOk : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) =>
        allSamplesInRange (allPrime q.1.length) (allZYList outStart gen hashGen q))
      encIn encBool := by
    have hpR := fst encUnary encZY
    have hzR := (fst encL encUnary).comp (snd encUnary encZY)
    have hyR := (snd encL encUnary).comp (snd encUnary encZY)
    have hzOk := allWith (binary_lt' (unary_to_binary.comp (snd encUnary encUnary))
      (unary_to_binary.comp (fst encUnary encUnary))) hpR hzR
    have hyOk := binary_lt' (unary_to_binary.comp hyR) (unary_to_binary.comp hpR)
    have htest : ComputableInPolyTime
        (fun r : ℕ × (List ℕ × ℕ) =>
          (r.2.1.all fun a => decide (a < r.1)) && decide (r.2.2 < r.1))
        (encPair encUnary encZY) encBool :=
      (bool_and' hzOk hyOk).of_enc_eq fun _ => rfl
    exact (allWith htest hp hzyList).of_enc_eq fun _ => rfl
  have hallEntOk := allWith ((fst encBool encUnary).comp (snd encBool (encPair encBool encUnary)))
    (const true) hentries
  have hsumY := binary_sum.comp ((ComputableInPolyTime.map
    (unary_to_binary.comp (snd encBool encUnary))).comp hentries)
  have hval0 := computableInPolyTime_modUnary
    (unary_sub' hp (computableInPolyTime_modUnary_of_binary hsumY hp)) hp
  have hvalEq : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) =>
        let p := allPrime q.1.length
        decide (modUnary (p - modUnary (((allEntries outStart gen hashGen q).map (·.2)).sum) p) p =
          1))
      encIn encBool :=
    (unary_beq hval0 (const 1)).of_enc_eq fun _ => congrArg encBool <| by
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply, beq_iff_eq, decide_eq_true_eq]
      rfl
  have hbody := bool_and' (bool_and' (bool_and' (bool_and' hflag0 heOk) hsamplesOk) hallEntOk)
    hvalEq
  have hcond := unary_beq hn (const 0)
  exact (hcond.ite' h0branch hbody).of_enc_eq fun q => congrArg encBool <| by
    unfold allAcceptFn allEntries allZYList allSamples allJuggleStep
    simp only [Function.comp_apply, beq_iff_eq]

theorem computableInPolyTime_allAncillaLength {outStart hashOutStart : ℕ → ℕ}
    (hOS : ComputableInPolyTime outStart encUnary encUnary)
    (hHOS : ComputableInPolyTime hashOutStart encUnary encUnary) :
    ComputableInPolyTime (fun n => allTotalWidth outStart hashOutStart n - allWitLen n)
      encUnary encUnary :=
  unary_sub' (computableInPolyTime_allTotalWidth hOS hHOS) computableInPolyTime_allWitLen

/-- The universal P-uniform `DQPVerifier` for `DQP/qpoly = ALL` (independent of `L`). -/
@[expose] def allVerifier (outStart hashOutStart : ℕ → ℕ) (gen hashGen : List Bool → List GateCode)
    (hOS_pt : ComputableInPolyTime outStart encUnary encUnary)
    (hHOS_pt : ComputableInPolyTime hashOutStart encUnary encUnary)
    (hgen_pt : ComputableInPolyTime gen encBits (encList encGateCode))
    (hHgen_pt : ComputableInPolyTime hashGen encBits (encList encGateCode))
    (hOS_ge : ∀ n, allWitLen n + n + 1 ≤ outStart n)
    (hgen_cls : ∀ x W, outStart x.length + allOutLen x.length ≤ W → IsClassical W (gen x))
    (hHOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hHcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x)) :
    DQPVerifier where
  witnessLength := allWitLen
  ancillaLength := fun n => allTotalWidth outStart hashOutStart n - allWitLen n
  gates := allGates outStart gen hashGen
  accept := allAcceptFn outStart gen hashGen
  computableInPolyTime_witnessLength := computableInPolyTime_allWitLen
  computableInPolyTime_ancillaLength := computableInPolyTime_allAncillaLength hOS_pt hHOS_pt
  computableInPolyTime_gates := computableInPolyTime_allGates hOS_pt hgen_pt hHgen_pt
  computableInPolyTime_accept := computableInPolyTime_allAcceptFn hOS_pt hgen_pt hHgen_pt
  wellFormed := fun x g hg => by
    have hle : allWitLen x.length ≤ allTotalWidth outStart hashOutStart x.length := by
      have := hOS_ge x.length; unfold allTotalWidth; omega
    rw [Nat.add_sub_of_le hle]
    unfold allGates at hg; dsimp only at hg
    split_ifs at hg with h0
    · simp at hg
    · rcases List.mem_append.mp hg with hg1 | hg2
      · exact wellFormed_codesToDQPGates (hgen_cls x _ (by unfold allTotalWidth; omega)) g hg1
      · refine wellFormed_repeatCircuit ?_ g hg2
        exact wellFormed_hashJuggleStep hHOS_ge hHcls
          (by have := hOS_ge x.length; omega) (by unfold allTotalWidth; omega)

/-- Honest multilinear-extension advice state `|ψ_n⟩` on `allWitLen n` qubits for language `L`. -/
@[expose] noncomputable def allAdvice (L : Set (List Bool)) (n : ℕ) : Qubits (allWitLen n) :=
  have : DecidablePred (· ∈ L) := Classical.decPred _
  let p := allPrime n
  have : Fact p.Prime := ⟨(allPrime_spec n).1⟩
  let hb_lt : p < 2 ^ allElemBits n := allPrime_lt_two_pow n
  let P_mle : MvPolynomial (Fin n) (ZMod p) :=
    multilinearExtension fun u : Fin n → Bool => if List.ofFn u ∈ L then (1 : ZMod p) else 0
  (((Real.sqrt ((p : ℝ) ^ n))⁻¹ : ℝ) : ℂ) •
    ∑ z : Fin n → ZMod p, ket (encZY hb_lt z (MvPolynomial.eval z P_mle))

theorem allAdvice_eq (L : Set (List Bool)) (n : ℕ) :
    allAdvice L n =
      have : DecidablePred (· ∈ L) := Classical.decPred _
      let p := allPrime n
      have : Fact p.Prime := ⟨(allPrime_spec n).1⟩
      let hb_lt : p < 2 ^ allElemBits n := allPrime_lt_two_pow n
      let P_mle : MvPolynomial (Fin n) (ZMod p) :=
        multilinearExtension fun u : Fin n → Bool => if List.ofFn u ∈ L then (1 : ZMod p) else 0
      (((Real.sqrt ((p : ℝ) ^ n))⁻¹ : ℝ) : ℂ) •
        ∑ z : Fin n → ZMod p, ket (encZY hb_lt z (MvPolynomial.eval z P_mle)) := rfl

theorem norm_allAdvice (L : Set (List Bool)) (n : ℕ) : ‖allAdvice L n‖ = 1 := by
  classical
  let p := allPrime n
  have hp_prime : p.Prime := (allPrime_spec n).1
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : 0 < p := hp_prime.pos
  have hb_lt : p < 2 ^ allElemBits n := allPrime_lt_two_pow n
  let P_mle : MvPolynomial (Fin n) (ZMod p) :=
    multilinearExtension fun u : Fin n → Bool => if List.ofFn u ∈ L then (1 : ZMod p) else 0
  let encH (z : Fin n → ZMod p) : Fin (allWitLen n) → Bool :=
    encZY hb_lt z (MvPolynomial.eval z P_mle)
  have hencH_inj : Function.Injective encH := fun z₁ z₂ h =>
    (Prod.mk.inj (encZY_injective hb_lt h)).1
  have hsq : ‖allAdvice L n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hoff (w : Fin (allWitLen n) → Bool) (hnot : ¬ ∃ z, encH z = w) :
        (allAdvice L n).ofLp w = 0 := by
      change ((((Real.sqrt ((p : ℝ) ^ n))⁻¹ : ℝ) : ℂ) •
          ∑ z : Fin n → ZMod p, ket (encH z)).ofLp w = 0
      simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, ket_apply]
      rw [Finset.sum_eq_zero fun z _ => by
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hnot ⟨z, h.symm⟩)], mul_zero]
    have hon (z : Fin n → ZMod p) :
        ‖(allAdvice L n).ofLp (encH z)‖ ^ 2 = 1 / (p : ℝ) ^ n := by
      have hamp : (allAdvice L n).ofLp (encH z) = (((Real.sqrt ((p : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by
        change ((((Real.sqrt ((p : ℝ) ^ n))⁻¹ : ℝ) : ℂ) •
            ∑ z₁ : Fin n → ZMod p, ket (encH z₁)).ofLp (encH z) = _
        simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, ket_apply]
        rw [Finset.sum_eq_single z (fun z₁ _ hne =>
            ite_eq_right_of_eq_false _ _ (eq_false fun h => hne (hencH_inj h.symm)))
          (fun h => absurd (Finset.mem_univ _) h),
          ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
      rw [hamp, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
        Real.sq_sqrt (by positivity), one_div]
    have hsub : (∑ w : Fin (allWitLen n) → Bool, ‖(allAdvice L n).ofLp w‖ ^ 2) =
        ∑ w ∈ Finset.univ.image encH, ‖(allAdvice L n).ofLp w‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun w _ hnot => ?_
      have hnex : ¬ ∃ z, encH z = w := fun ⟨z, hz⟩ =>
        hnot (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩)
      rw [hoff w hnex, norm_zero, zero_pow two_ne_zero]
    rw [hsub, Finset.sum_image (fun a _ b _ h => hencH_inj h)]
    simp_rw [hon, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, nsmul_eq_mul, Nat.cast_pow, mul_one_div]
    exact div_self (pow_ne_zero n (Nat.cast_ne_zero.mpr hp_pos.ne'))
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (allAdvice L n)])

/-- Univariate line extrapolation along `w + t • e` for any `n`-variate polynomial `P` of total
degree `≤ n ≤ p - 2`: `- ∑_{t ≠ 0} P(w + t • e) = P(w)`. -/
theorem neg_sum_line_eval_eq {n p : ℕ} [Fact p.Prime] (hnp : n + 1 < p)
    (P : MvPolynomial (Fin n) (ZMod p)) (hPdeg : P.totalDegree ≤ n)
    (w e : Fin n → ZMod p) :
    - (∑ t ∈ Finset.univ.erase (0 : ZMod p), MvPolynomial.eval (w + t • e) P) =
      MvPolynomial.eval w P := by
  let L : Fin n → MvPolynomial (Fin 1) (ZMod p) := fun j =>
    MvPolynomial.C (w j) + MvPolynomial.C (e j) * MvPolynomial.X 0
  let Q : MvPolynomial (Fin 1) (ZMod p) := MvPolynomial.eval₂Hom MvPolynomial.C L P
  have hQdeg : Q.totalDegree ≤ n :=
    (totalDegree_eval₂Hom_le_of_le_one L (fun j => by
      simpa [L, Fin.sum_univ_one] using totalDegree_affine_le_one (w j)
        (fun _ : Fin 1 => e j)) P).trans
      hPdeg
  let g : (Fin 1 → ZMod p) → ZMod p := fun u => MvPolynomial.eval (w + u 0 • e) P
  have hQev (u : Fin 1 → ZMod p) : MvPolynomial.eval u Q = g u := by
    dsimp only [Q, g]
    rw [eval_eval₂Hom_C]
    congr 2; funext j
    simp [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hext := extFromUnits_eq_of_mvPoly (r := 0) hnp g Q hQdeg (fun u _ => (hQev u).symm) 0
  have h0 : MvPolynomial.eval 0 Q = MvPolynomial.eval w P := by rw [hQev]; simp [g]
  rw [h0] at hext
  rw [← hext, extFromUnits_apply]
  simp only [Pi.zero_apply, ↓reduceIte]
  congr 1

/-- Exponential visit-miss decay on a fiber of size `< p`:
`p * (1 - 1 / (16 * p)) ^ (16 * p * (b + 30)) ≤ 1 / 1000` when `p < 2 ^ b`. -/
theorem all_visit_miss_le {p b : ℕ} (hp : 1 ≤ p) (hb_lt : p < 2 ^ b) :
    (p : ℝ) * (1 - 1 / (16 * (p : ℝ))) ^ (16 * p * (b + 30)) ≤ 1 / 1000 := by
  have hpr : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : 1 - 1 / (16 * (p : ℝ)) ≤ Real.exp (-(1 / (16 * (p : ℝ)))) := by
    linarith [Real.add_one_le_exp (-(1 / (16 * (p : ℝ))))]
  have hnn : 0 ≤ 1 - 1 / (16 * (p : ℝ)) := by
    have : 1 / (16 * (p : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hpow : (1 - 1 / (16 * (p : ℝ))) ^ (16 * p * (b + 30)) ≤
      Real.exp (-((b + 30 : ℕ) : ℝ)) := by
    calc _ ≤ (Real.exp (-(1 / (16 * (p : ℝ))))) ^ (16 * p * (b + 30)) :=
          pow_le_pow_left₀ hnn h1 _
      _ = Real.exp (((16 * p * (b + 30) : ℕ) : ℝ) * -(1 / (16 * (p : ℝ)))) :=
          (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((b + 30 : ℕ) : ℝ)) := by
          congr 1; push_cast
          have hpne : (p : ℝ) ≠ 0 := by positivity
          field_simp [hpne]
  have h2e : (2 : ℝ) * Real.exp (-1) ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 1)]; exact h2
  have he30 : Real.exp (-30 : ℝ) ≤ 1 / 1000 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hi : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2
    calc Real.exp (-30 : ℝ) = Real.exp ((30 : ℕ) * (-1 : ℝ)) := by norm_num
      _ = (Real.exp (-1 : ℝ)) ^ 30 := Real.exp_nat_mul (-1) 30
      _ ≤ (1 / 2 : ℝ) ^ 30 := pow_le_pow_left₀ (Real.exp_pos _).le hi 30
      _ ≤ 1 / 1000 := by norm_num
  have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hb_lt.le
  calc (p : ℝ) * (1 - 1 / (16 * (p : ℝ))) ^ (16 * p * (b + 30))
      ≤ (2 : ℝ) ^ b * Real.exp (-((b + 30 : ℕ) : ℝ)) :=
        mul_le_mul hp_le hpow (pow_nonneg hnn _) (by positivity)
    _ = ((2 : ℝ) * Real.exp (-1)) ^ b * Real.exp (-30 : ℝ) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    _ ≤ 1 ^ b * (1 / 1000 : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h2e _) he30 (Real.exp_pos _).le (by norm_num)
    _ = 1 / 1000 := by simp

end Papers.arxiv_2403_02543
