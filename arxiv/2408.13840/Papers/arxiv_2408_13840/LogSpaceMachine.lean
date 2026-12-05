module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Marcin Kozik, Florent
   Madelaine, Barnaby Martin, Michal Wrona, "Model-checking positive equality free logic on a
   fixed structure (direttissima)", arXiv:2408.13840, https://arxiv.org/abs/2408.13840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13840.LogSpaceTable
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.Space

/-!
# Pointer-Free Logspace Query Machine (`lem:easy`)

Defines the zero-stack pointer-free `Turing.QueryMachine` (`logMachine`), its linear-in-state
space certificates, register bounds (`RegsBounded`), and single-step transition lemmas used by
`LogSpaceSubroutines.lean`, `LogSpaceNav.lean`, and `LogSpace.lean` to prove Lemma `lem:easy`
(`main.tex:287-293`).
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Zero-stack pointer-free `QueryMachine` over `encPEFSentence v` -/

section LogMachineDef

/-- Finite control modes of the zero-stack Polish-tree evaluator. -/
inductive LogMode : Type where
  | dfsDown0 | dfsDown1 | dfsDown2
  | dfsUp | dfsUpKind0 | dfsUpKind1 | dfsUpKind2 | dfsUpFirst
  | skipTok
  | subCheck | subKind0 | subKind1 | subKind2 | subSkip
  | parLoop | parAfterSub
  | relIdxMark | relIdxBit
  | argInit | ancLoop | ancKind0 | ancKind1 | ancKind2 | ancAfterSub
  | cmpMarkA | cmpMarkB | cmpBitA | cmpBitB
  | argSkip
  | done
  deriving DecidableEq

/-- Finite return continuation for shared `skipTok` and `subScan` subroutines. -/
inductive LogRet : Type where
  | toDfsDown
  | toDfsUpRight
  | toParAfterSub
  | toParNext
  | toDfsUpFirst
  | toAncAfterSub
  | toAncNext
  deriving DecidableEq

/-- Finite register-expression selector for `QueryMachine` query and transitions. -/
inductive NatOp : Type where
  | zero | one
  | cur | cur3 | cur7 | cur11 | cur15
  | p | p3 | p7 | p11 | p15
  | q | q1 | q2 | q3 | q4 | q7 | q11
  | need | needInc | needDec
  | best | best3 | best7 | best11
  | argPos | argPos2 | argPos4
  | cmpA | cmpA2 | cmpA4
  | cmpB | cmpB2 | cmpB4
  deriving DecidableEq

instance instFiniteLogMode : Finite LogMode := by
  have : Fintype LogMode :=
    ⟨{ .dfsDown0, .dfsDown1, .dfsDown2, .dfsUp, .dfsUpKind0, .dfsUpKind1, .dfsUpKind2,
       .dfsUpFirst, .skipTok, .subCheck, .subKind0, .subKind1, .subKind2, .subSkip, .parLoop,
       .parAfterSub, .relIdxMark, .relIdxBit, .argInit, .ancLoop, .ancKind0, .ancKind1,
       .ancKind2, .ancAfterSub, .cmpMarkA, .cmpMarkB, .cmpBitA, .cmpBitB, .argSkip, .done },
     fun m => by cases m <;> simp⟩
  infer_instance

instance instFiniteLogRet : Finite LogRet := by
  have : Fintype LogRet :=
    ⟨{ .toDfsDown, .toDfsUpRight, .toParAfterSub, .toParNext, .toDfsUpFirst,
       .toAncAfterSub, .toAncNext },
     fun r => by cases r <;> simp⟩
  infer_instance

instance instFiniteNatOp : Finite NatOp := by
  have : Fintype NatOp :=
    ⟨{ .zero, .one, .cur, .cur3, .cur7, .cur11, .cur15, .p, .p3, .p7, .p11, .p15,
       .q, .q1, .q2, .q3, .q4, .q7, .q11, .need, .needInc, .needDec,
       .best, .best3, .best7, .best11, .argPos, .argPos2, .argPos4,
       .cmpA, .cmpA2, .cmpA4, .cmpB, .cmpB2, .cmpB4 },
     fun o => by cases o <;> simp⟩
  infer_instance

/-- Finite control tuple of the logspace evaluator (`O(1)` bits independent of input length):
`(mode, ret, val, b0, b1, bestKind, candKind, relIdx, pow2, argIdx, bindKind)`. -/
abbrev LogCtrl {L : Language.{0, 0}} (v : Vocabulary L) : Type :=
  LogMode × LogRet × Bool × Bool × Bool × Bool × Bool ×
    Fin (v.count + 1) × Fin (v.count + 2) × Fin (logMaxArity v + 1) ×
    (Fin (logMaxArity v) → Bool)

/-- Eight `ℕ` cursor registers `((cur, p, q, need), (best, argPos, cmpA, cmpB), bindPos)`. -/
abbrev LogRegs : Type :=
  ((ℕ × ℕ) × (ℕ × ℕ)) × (((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ)

/-- Full configuration state of `logMachine`. -/
abbrev LogState {L : Language.{0, 0}} (v : Vocabulary L) : Type :=
  LogCtrl v × LogRegs

/-- Binary encoding of `LogRegs`. -/
abbrev encLogRegs : LogRegs ↪ List Bool :=
  encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
    (encPair (encPair (encPair encNat encNat) (encPair encNat encNat)) (encList encNat))

/-- Binary encoding of `LogState v`. -/
noncomputable abbrev encLogState {L : Language.{0, 0}} (v : Vocabulary L) :
    LogState v ↪ List Bool :=
  encPair (encFinite (LogCtrl v)) encLogRegs

/-- Extract individual fields of `LogRegs`. -/
@[expose] def rCur (r : LogRegs) : ℕ := r.1.1.1
/-- Extract scanner cursor `p` from `LogRegs`. -/
@[expose] def rP (r : LogRegs) : ℕ := r.1.1.2
/-- Extract scratch cursor `q` from `LogRegs`. -/
@[expose] def rQ (r : LogRegs) : ℕ := r.1.2.1
/-- Extract Polish slot counter `need` from `LogRegs`. -/
@[expose] def rNeed (r : LogRegs) : ℕ := r.1.2.2
/-- Extract best ancestor cursor `best` from `LogRegs`. -/
@[expose] def rBest (r : LogRegs) : ℕ := r.2.1.1.1
/-- Extract argument cursor `argPos` from `LogRegs`. -/
@[expose] def rArgPos (r : LogRegs) : ℕ := r.2.1.1.2
/-- Extract comparison cursor `cmpA` from `LogRegs`. -/
@[expose] def rCmpA (r : LogRegs) : ℕ := r.2.1.2.1
/-- Extract comparison cursor `cmpB` from `LogRegs`. -/
@[expose] def rCmpB (r : LogRegs) : ℕ := r.2.1.2.2
/-- Extract bound-position list `bindPos` from `LogRegs`. -/
@[expose] def rBindPos (r : LogRegs) : List ℕ := r.2.2

/-- Construct `LogRegs` from its 9 components. -/
@[expose] def mkRegs (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) : LogRegs :=
  (((cur, p), (q, need)), (((best, argPos), (cmpA, cmpB)), bindPos))

/-- Evaluate a `NatOp` selector against `LogRegs`. -/
@[expose] def evalNatOp (r : LogRegs) : NatOp → ℕ
  | .zero => 0
  | .one => 1
  | .cur => rCur r
  | .cur3 => rCur r + 3
  | .cur7 => rCur r + 7
  | .cur11 => rCur r + 11
  | .cur15 => rCur r + 15
  | .p => rP r
  | .p3 => rP r + 3
  | .p7 => rP r + 7
  | .p11 => rP r + 11
  | .p15 => rP r + 15
  | .q => rQ r
  | .q1 => rQ r + 1
  | .q2 => rQ r + 2
  | .q3 => rQ r + 3
  | .q4 => rQ r + 4
  | .q7 => rQ r + 7
  | .q11 => rQ r + 11
  | .need => rNeed r
  | .needInc => rNeed r + 1
  | .needDec => rNeed r - 1
  | .best => rBest r
  | .best3 => rBest r + 3
  | .best7 => rBest r + 7
  | .best11 => rBest r + 11
  | .argPos => rArgPos r
  | .argPos2 => rArgPos r + 2
  | .argPos4 => rArgPos r + 4
  | .cmpA => rCmpA r
  | .cmpA2 => rCmpA r + 2
  | .cmpA4 => rCmpA r + 4
  | .cmpB => rCmpB r
  | .cmpB2 => rCmpB r + 2
  | .cmpB4 => rCmpB r + 4

/-- Finite flag bundle summarizing all register comparisons and the atom lookup value. -/
abbrev LogFlags : Type := Option Bool × Bool × Bool × Bool × Bool × Bool × Bool

/-- Helper extracting the `AtomSig v` from control state and `bindPos`. -/
@[expose] def extractAtomSig {L : Language.{0, 0}} (v : Vocabulary L)
    (relIdx : Fin (v.count + 1)) (bindKind : Fin (logMaxArity v) → Bool)
    (bindPos : List ℕ) : Option (AtomSig v) :=
  if h : relIdx.1 < v.count then
    let idx : Fin v.count := ⟨relIdx.1, h⟩
    some (idx,
      fun i => if i.1 < (v.symbol idx).1 then bindKind i else false,
      fun i j =>
        if i.1 < (v.symbol idx).1 then
          if j.1 < (v.symbol idx).1 then
            cmp3 (bindPos.getD i.1 0) (bindPos.getD j.1 0)
          else 1
        else 1)
  else none

/-- Compute the finite flag bundle for a single step of `logMachine`. -/
@[expose] noncomputable def evalFlags {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (p : LogState v × Option Bool) : LogFlags :=
  let c := p.1.1
  let r := p.1.2
  let relIdx := c.2.2.2.2.2.2.2.1
  let bindKind := c.2.2.2.2.2.2.2.2.2.2
  let atomVal := match extractAtomSig v relIdx bindKind (rBindPos r) with
    | some sig => atomTruthTable v B sig
    | none => false
  (p.2,
   decide (rCur r = 0),
   decide (rNeed r = 0),
   decide (rP r < rCur r),
   decide (rCur r < rQ r),
   decide (rQ r = rCur r),
   atomVal)

/-- Query bit offset selector depending only on `LogMode`. -/
@[expose] def queryOp : LogMode → NatOp
  | .dfsDown0 => .cur3
  | .dfsDown1 => .cur7
  | .dfsDown2 => .cur11
  | .dfsUpKind0 => .best3
  | .dfsUpKind1 => .best7
  | .dfsUpKind2 => .best11
  | .skipTok => .q
  | .subKind0 => .q3
  | .subKind1 => .q7
  | .subKind2 => .q11
  | .subSkip => .q
  | .relIdxMark => .q
  | .relIdxBit => .q2
  | .ancKind0 => .p3
  | .ancKind1 => .p7
  | .ancKind2 => .p11
  | .cmpMarkA => .cmpA
  | .cmpMarkB => .cmpB
  | .cmpBitA => .cmpA2
  | .cmpBitB => .cmpB2
  | .argSkip => .q
  | _ => .zero

/-- Finite transition action returned by the control table: new `LogCtrl`, 8 `NatOp` updates,
plus a flag saying whether to reset `bindPos` to zeros or update `bindPos[argIdx] := best`. -/
abbrev LogAction {L : Language.{0, 0}} (v : Vocabulary L) : Type :=
  LogCtrl v × (NatOp × NatOp × NatOp × NatOp × NatOp × NatOp × NatOp × NatOp) × Fin 3

/-- Purely finite transition dispatch table for `logMachine`. -/
@[expose] def dispatchAction {L : Language.{0, 0}} (v : Vocabulary L)
    (c : LogCtrl v) (f : LogFlags) : LogAction v :=
  let (mode, ret, val, b0, b1, bestKind, candKind, relIdx, pow2, argIdx, bindKind) := c
  let (ob, cCur0, cNeed0, cPLt, cQGt, cQEq, atomVal) := f
  let bit := ob == some true
  let keepOps : NatOp × NatOp × NatOp × NatOp × NatOp × NatOp × NatOp × NatOp :=
    (.cur, .p, .q, .need, .best, .argPos, .cmpA, .cmpB)
  let mkC (m' : LogMode) (ret' : LogRet := ret) (val' : Bool := val)
      (b0' : Bool := b0) (b1' : Bool := b1) (bk' : Bool := bestKind) (ck' : Bool := candKind)
      (ri' : Fin (v.count + 1) := relIdx) (pw' : Fin (v.count + 2) := pow2)
      (ai' : Fin (logMaxArity v + 1) := argIdx) (bks' : Fin (logMaxArity v) → Bool := bindKind) :
      LogCtrl v :=
    (m', ret', val', b0', b1', bk', ck', ri', pw', ai', bks')
  match mode with
  | .dfsDown0 => (mkC .dfsDown1 (b0' := bit), keepOps, 0)
  | .dfsDown1 => (mkC .dfsDown2 (b1' := bit), keepOps, 0)
  | .dfsDown2 =>
    if !b0 then
      (mkC .relIdxMark (ri' := ⟨0, Nat.zero_lt_succ _⟩)
        (pw' := ⟨min 1 (v.count + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩),
       (.cur, .p, .cur15, .need, .best, .argPos, .cmpA, .cmpB), 0)
    else
      (mkC .skipTok (ret' := .toDfsDown),
       (.cur, .p, .cur, .need, .best, .argPos, .cmpA, .cmpB), 0)
  | .dfsUp =>
    if cCur0 then (mkC .done, keepOps, 0)
    else (mkC .parLoop, (.cur, .zero, .q, .need, .zero, .argPos, .cmpA, .cmpB), 0)
  | .parLoop =>
    if cPLt then
      (mkC .subCheck (ret' := .toParAfterSub),
       (.cur, .p, .p, .one, .best, .argPos, .cmpA, .cmpB), 0)
    else
      (mkC .dfsUpKind0, keepOps, 0)
  | .parAfterSub =>
    let bestOp := if cQGt then NatOp.p else NatOp.best
    (mkC .skipTok (ret' := .toParNext),
     (.cur, .p, .p, .need, bestOp, .argPos, .cmpA, .cmpB), 0)
  | .dfsUpKind0 => (mkC .dfsUpKind1 (b0' := bit), keepOps, 0)
  | .dfsUpKind1 => (mkC .dfsUpKind2 (b1' := bit), keepOps, 0)
  | .dfsUpKind2 =>
    (mkC .skipTok (ret' := .toDfsUpFirst) (bk' := bit),
     (.cur, .p, .best, .need, .best, .argPos, .cmpA, .cmpB), 0)
  | .dfsUpFirst =>
    if b1 then
      (mkC .dfsUp, (.best, .p, .q, .need, .best, .argPos, .cmpA, .cmpB), 0)
    else if !bestKind then
      if cQEq then
        if val then
          (mkC .subCheck (ret' := .toDfsUpRight),
           (.cur, .p, .cur, .one, .best, .argPos, .cmpA, .cmpB), 0)
        else
          (mkC .dfsUp (val' := false),
           (.best, .p, .q, .need, .best, .argPos, .cmpA, .cmpB), 0)
      else
        (mkC .dfsUp, (.best, .p, .q, .need, .best, .argPos, .cmpA, .cmpB), 0)
    else
      if cQEq then
        if !val then
          (mkC .subCheck (ret' := .toDfsUpRight),
           (.cur, .p, .cur, .one, .best, .argPos, .cmpA, .cmpB), 0)
        else
          (mkC .dfsUp (val' := true),
           (.best, .p, .q, .need, .best, .argPos, .cmpA, .cmpB), 0)
      else
        (mkC .dfsUp, (.best, .p, .q, .need, .best, .argPos, .cmpA, .cmpB), 0)
  | .skipTok =>
    if bit then
      (mkC .skipTok, (.cur, .p, .q2, .need, .best, .argPos, .cmpA, .cmpB), 0)
    else
      match ret with
      | .toDfsDown => (mkC .dfsDown0, (.q1, .p, .q1, .need, .best, .argPos, .cmpA, .cmpB), 0)
      | .toParNext => (mkC .parLoop, (.cur, .q1, .q1, .need, .best, .argPos, .cmpA, .cmpB), 0)
      | .toDfsUpFirst =>
        (mkC .dfsUpFirst, (.cur, .p, .q1, .need, .best, .argPos, .cmpA, .cmpB), 0)
      | .toAncNext => (mkC .ancLoop, (.cur, .q1, .q1, .need, .best, .argPos, .cmpA, .cmpB), 0)
      | _ => (mkC .done, keepOps, 0)
  | .subCheck =>
    if cNeed0 then
      match ret with
      | .toDfsUpRight =>
        (mkC .dfsDown0, (.q, .p, .q, .need, .best, .argPos, .cmpA, .cmpB), 0)
      | .toParAfterSub => (mkC .parAfterSub, keepOps, 0)
      | .toAncAfterSub => (mkC .ancAfterSub, keepOps, 0)
      | _ => (mkC .done, keepOps, 0)
    else
      (mkC .subKind0, keepOps, 0)
  | .subKind0 => (mkC .subKind1 (b0' := bit), keepOps, 0)
  | .subKind1 => (mkC .subKind2 (b1' := bit), keepOps, 0)
  | .subKind2 =>
    let needOp := if !b0 then NatOp.needDec else if b1 then NatOp.need else NatOp.needInc
    (mkC .subSkip, (.cur, .p, .q, needOp, .best, .argPos, .cmpA, .cmpB), 0)
  | .subSkip =>
    if bit then
      (mkC .subSkip, (.cur, .p, .q2, .need, .best, .argPos, .cmpA, .cmpB), 0)
    else
      (mkC .subCheck, (.cur, .p, .q1, .need, .best, .argPos, .cmpA, .cmpB), 0)
  | .relIdxMark =>
    if bit then (mkC .relIdxBit, keepOps, 0)
    else
      (mkC .argInit (ai' := ⟨0, Nat.zero_lt_succ _⟩) (bks' := fun _ => false),
       (.cur, .p, .q2, .need, .best, .q2, .cmpA, .cmpB), 1)
  | .relIdxBit =>
    let ri' : Fin (v.count + 1) :=
      ⟨min (relIdx.1 + if bit then pow2.1 else 0) v.count,
        Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    let pw' : Fin (v.count + 2) :=
      ⟨min (2 * pow2.1) (v.count + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    (mkC .relIdxMark (ri' := ri') (pw' := pw'),
     (.cur, .p, .q4, .need, .best, .argPos, .cmpA, .cmpB), 0)
  | .argInit =>
    let ar := if h : relIdx.1 < v.count then (v.symbol ⟨relIdx.1, h⟩).1 else 0
    if argIdx.1 < ar then
      (mkC .ancLoop (bk' := false),
       (.cur, .zero, .q, .need, .zero, .argPos, .cmpA, .cmpB), 0)
    else
      (mkC .dfsUp (val' := atomVal), keepOps, 0)
  | .ancLoop =>
    if cPLt then (mkC .ancKind0, keepOps, 0)
    else
      let bks' : Fin (logMaxArity v) → Bool := fun j =>
        if j.1 = argIdx.1 then bestKind else bindKind j
      (mkC .argSkip (bks' := bks'),
       (.cur, .p, .argPos, .need, .best, .argPos, .cmpA, .cmpB), 2)
  | .ancKind0 => (mkC .ancKind1 (b0' := bit), keepOps, 0)
  | .ancKind1 => (mkC .ancKind2 (b1' := bit), keepOps, 0)
  | .ancKind2 =>
    if b0 && b1 then
      (mkC .subCheck (ret' := .toAncAfterSub) (ck' := bit),
       (.cur, .p, .p, .one, .best, .argPos, .cmpA, .cmpB), 0)
    else
      (mkC .skipTok (ret' := .toAncNext),
       (.cur, .p, .p, .need, .best, .argPos, .cmpA, .cmpB), 0)
  | .ancAfterSub =>
    if cQGt then
      (mkC .cmpMarkA,
       (.cur, .p, .q, .need, .best, .argPos, .p15, .argPos), 0)
    else
      (mkC .skipTok (ret' := .toAncNext),
       (.cur, .p, .p, .need, .best, .argPos, .cmpA, .cmpB), 0)
  | .cmpMarkA => (mkC .cmpMarkB (b0' := bit), keepOps, 0)
  | .cmpMarkB =>
    if !b0 && !bit then
      (mkC .skipTok (ret' := .toAncNext) (bk' := candKind),
       (.cur, .p, .p, .need, .p, .argPos, .cmpA, .cmpB), 0)
    else if b0 && bit then
      (mkC .cmpBitA, keepOps, 0)
    else
      (mkC .skipTok (ret' := .toAncNext),
       (.cur, .p, .p, .need, .best, .argPos, .cmpA, .cmpB), 0)
  | .cmpBitA => (mkC .cmpBitB (b0' := bit), keepOps, 0)
  | .cmpBitB =>
    if b0 == bit then
      (mkC .cmpMarkA,
       (.cur, .p, .q, .need, .best, .argPos, .cmpA4, .cmpB4), 0)
    else
      (mkC .skipTok (ret' := .toAncNext),
       (.cur, .p, .p, .need, .best, .argPos, .cmpA, .cmpB), 0)
  | .argSkip =>
    if bit then
      (mkC .argSkip, (.cur, .p, .q4, .need, .best, .argPos, .cmpA, .cmpB), 0)
    else
      let ai' : Fin (logMaxArity v + 1) :=
        ⟨min (argIdx.1 + 1) (logMaxArity v), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
      (mkC .argInit (ai' := ai'),
       (.cur, .p, .q2, .need, .best, .q2, .cmpA, .cmpB), 0)
  | .done => (c, keepOps, 0)

/-- Apply a `LogAction v` to the current register bank `r`. -/
@[expose] def applyAction {L : Language.{0, 0}} (v : Vocabulary L)
    (argIdx : ℕ) (r : LogRegs) (act : LogAction v) : LogState v :=
  let (c', (oCur, oP, oQ, oNeed, oBest, oArgPos, oCmpA, oCmpB), bMode) := act
  let bindPos' :=
    if bMode = 1 then List.replicate (logMaxArity v) 0
    else if bMode = 2 then (rBindPos r).set argIdx (rBest r)
    else rBindPos r
  (c', mkRegs (evalNatOp r oCur) (evalNatOp r oP) (evalNatOp r oQ) (evalNatOp r oNeed)
    (evalNatOp r oBest) (evalNatOp r oArgPos) (evalNatOp r oCmpA) (evalNatOp r oCmpB) bindPos')

/-- Initial control state of `logMachine`. -/
@[expose] def initLogCtrl {L : Language.{0, 0}} (v : Vocabulary L) : LogCtrl v :=
  (.dfsDown0, .toDfsDown, false, false, false, false, false,
   ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, fun _ => false)

/-- Initial register bank of `logMachine`. -/
@[expose] def initLogRegs {L : Language.{0, 0}} (v : Vocabulary L) : LogRegs :=
  mkRegs 0 0 0 0 0 0 0 0 (List.replicate (logMaxArity v) 0)

/-- The zero-stack pointer-free `QueryMachine` evaluating closed PEF sentences over `(v, B)`. -/
@[expose] noncomputable def logMachine {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] : QueryMachine (LogState v) where
  init := (initLogCtrl v, initLogRegs v)
  query s := evalNatOp s.2 (queryOp s.1.1)
  next p :=
    let act := dispatchAction v p.1.1 (evalFlags v B p)
    applyAction v p.1.1.2.2.2.2.2.2.2.2.2.1.1 p.1.2 act
  emit _ := []
  halted s := decide (s.1.1 = .done)
  finish s := encBool s.1.2.2.1

/-! ### Linear-in-state space certificates for `logMachine` -/

private theorem computableInSpace_finFun {α β : Type} [Finite β] {enc : α ↪ List Bool}
    {Bs : α → ℕ} :
    ∀ {n : ℕ} (f : Fin n → α → β),
      (∀ i, ComputableInSpace (f i) enc (encFinite β) Bs) →
      ComputableInSpace (fun a i => f i a) enc (encFinite (Fin n → β)) Bs
  | 0, _, _ =>
    (ComputableInSpace.budget_const (fun i : Fin 0 => Fin.elim0 i)).of_enc_eq fun _ => by
      congr 1; funext i; exact Fin.elim0 i
  | n + 1, f, hf => by
    have hinit := computableInSpace_finFun (fun i : Fin n => f i.castSucc) fun i => hf i.castSucc
    have hlast := hf (Fin.last n)
    have hcomb := ComputableInSpace.budget_finite
      (encC := encFinite (Fin (n + 1) → β))
      (g := fun p : (Fin n → β) × β => Fin.snoc p.1 p.2) (hinit.budget_prod hlast)
    exact hcomb.of_enc_eq fun a => by
      congr 1; funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

private theorem computableInSpace_evalNatOp {α : Type} {enc : α ↪ List Bool} {Bs : α → ℕ}
    {fr : α → LogRegs} {fo : α → NatOp}
    (hr : ComputableInSpace fr enc encLogRegs Bs)
    (ho : ComputableInSpace fo enc (encFinite NatOp) Bs) :
    ComputableInSpace (fun a => evalNatOp (fr a) (fo a)) enc encNat Bs := by
  have h1 := hr.fst'
  have h2 := hr.snd'
  have hCur := h1.fst'.fst'
  have hP := h1.fst'.snd'
  have hQ := h1.snd'.fst'
  have hNeed := h1.snd'.snd'
  have hBest := h2.fst'.fst'.fst'
  have hArgPos := h2.fst'.fst'.snd'
  have hCmpA := h2.fst'.snd'.fst'
  have hCmpB := h2.fst'.snd'.snd'
  let eval1 (op : NatOp) : ComputableInSpace (fun a => evalNatOp (fr a) op) enc encNat Bs :=
    match op with
    | .zero => ComputableInSpace.budget_const 0
    | .one => ComputableInSpace.budget_const 1
    | .cur => hCur
    | .cur3 => ComputableInSpace.budget_natAdd hCur (ComputableInSpace.budget_const 3)
    | .cur7 => ComputableInSpace.budget_natAdd hCur (ComputableInSpace.budget_const 7)
    | .cur11 => ComputableInSpace.budget_natAdd hCur (ComputableInSpace.budget_const 11)
    | .cur15 => ComputableInSpace.budget_natAdd hCur (ComputableInSpace.budget_const 15)
    | .p => hP
    | .p3 => ComputableInSpace.budget_natAdd hP (ComputableInSpace.budget_const 3)
    | .p7 => ComputableInSpace.budget_natAdd hP (ComputableInSpace.budget_const 7)
    | .p11 => ComputableInSpace.budget_natAdd hP (ComputableInSpace.budget_const 11)
    | .p15 => ComputableInSpace.budget_natAdd hP (ComputableInSpace.budget_const 15)
    | .q => hQ
    | .q1 => ComputableInSpace.budget_natAdd hQ (ComputableInSpace.budget_const 1)
    | .q2 => ComputableInSpace.budget_natAdd hQ (ComputableInSpace.budget_const 2)
    | .q3 => ComputableInSpace.budget_natAdd hQ (ComputableInSpace.budget_const 3)
    | .q4 => ComputableInSpace.budget_natAdd hQ (ComputableInSpace.budget_const 4)
    | .q7 => ComputableInSpace.budget_natAdd hQ (ComputableInSpace.budget_const 7)
    | .q11 => ComputableInSpace.budget_natAdd hQ (ComputableInSpace.budget_const 11)
    | .need => hNeed
    | .needInc => ComputableInSpace.budget_natAdd hNeed (ComputableInSpace.budget_const 1)
    | .needDec => ComputableInSpace.budget_natSub hNeed (ComputableInSpace.budget_const 1)
    | .best => hBest
    | .best3 => ComputableInSpace.budget_natAdd hBest (ComputableInSpace.budget_const 3)
    | .best7 => ComputableInSpace.budget_natAdd hBest (ComputableInSpace.budget_const 7)
    | .best11 => ComputableInSpace.budget_natAdd hBest (ComputableInSpace.budget_const 11)
    | .argPos => hArgPos
    | .argPos2 => ComputableInSpace.budget_natAdd hArgPos (ComputableInSpace.budget_const 2)
    | .argPos4 => ComputableInSpace.budget_natAdd hArgPos (ComputableInSpace.budget_const 4)
    | .cmpA => hCmpA
    | .cmpA2 => ComputableInSpace.budget_natAdd hCmpA (ComputableInSpace.budget_const 2)
    | .cmpA4 => ComputableInSpace.budget_natAdd hCmpA (ComputableInSpace.budget_const 4)
    | .cmpB => hCmpB
    | .cmpB2 => ComputableInSpace.budget_natAdd hCmpB (ComputableInSpace.budget_const 2)
    | .cmpB4 => ComputableInSpace.budget_natAdd hCmpB (ComputableInSpace.budget_const 4)
  have haux : ∀ (ops : List NatOp),
      ComputableInSpace
        (fun a => ops.foldr (fun op acc => if fo a = op then evalNatOp (fr a) op else acc) 0)
        enc encNat Bs := by
    intro ops
    induction ops with
    | nil => exact ComputableInSpace.budget_const 0
    | cons op ops ih =>
      have hcond : ComputableInSpace (fun a => decide (fo a = op)) enc encBool Bs :=
        ComputableInSpace.budget_finite (g := fun x : NatOp => decide (x = op)) ho
      exact (ComputableInSpace.budget_ite hcond (eval1 op) ih).of_enc_eq fun a => by
        simp [List.foldr_cons]
  let hall : List (NatOp) :=
    [ .zero, .one, .cur, .cur3, .cur7, .cur11, .cur15, .p, .p3, .p7, .p11, .p15,
      .q, .q1, .q2, .q3, .q4, .q7, .q11, .need, .needInc, .needDec,
      .best, .best3, .best7, .best11, .argPos, .argPos2, .argPos4,
      .cmpA, .cmpA2, .cmpA4, .cmpB, .cmpB2, .cmpB4 ]
  exact (haux hall).of_enc_eq fun a => by
    congr 1; cases fo a <;> simp [hall]

/-- Query component of `logMachine` runs in space linear in encoded state length. -/
theorem logMachine_query_inSpace {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] :
    ComputableInSpace (logMachine v B).query (encLogState v) encNat
      fun s => (encLogState v s).length := by
  have hId := ComputableInSpace.budget_id (enc := encLogState v) (BigOLe.refl _)
  have hCtrl := hId.fst'
  have hRegs := hId.snd'
  have hOp : ComputableInSpace (fun s : LogState v => queryOp s.1.1) (encLogState v)
      (encFinite NatOp) fun s => (encLogState v s).length :=
    ComputableInSpace.budget_finite (g := fun c : LogCtrl v => queryOp c.1) hCtrl
  exact computableInSpace_evalNatOp hRegs hOp

/-- Transition component of `logMachine` runs in space linear in encoded state length. -/
theorem logMachine_next_inSpace {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] :
    ComputableInSpace (logMachine v B).next (QueryMachine.encStateRead (encLogState v))
      (encLogState v) fun p => (QueryMachine.encStateRead (encLogState v) p).length := by
  set encIn := QueryMachine.encStateRead (encLogState v)
  set S : LogState v × Option Bool → ℕ := fun p => (encIn p).length
  have hId := ComputableInSpace.budget_id (enc := encIn) (BigOLe.refl _)
  have hState := hId.fst'
  have hOpt := hId.snd'
  have hCtrl := hState.fst'
  have hRegs := hState.snd'
  have hCur := hRegs.fst'.fst'.fst'
  have hP := hRegs.fst'.fst'.snd'
  have hQ := hRegs.fst'.snd'.fst'
  have hNeed := hRegs.fst'.snd'.snd'
  have hBest := hRegs.snd'.fst'.fst'.fst'
  have hBindPos := hRegs.snd'.snd'
  -- Compute pairwise `cmp3` table on `bindPos` in space `S`
  have hOrd : ComputableInSpace
      (fun p : LogState v × Option Bool => fun i j : Fin (logMaxArity v) =>
        cmp3 ((rBindPos p.1.2).getD i.1 0) ((rBindPos p.1.2).getD j.1 0))
      encIn (encFinite (Fin (logMaxArity v) → Fin (logMaxArity v) → Fin 3)) S := by
    refine computableInSpace_finFun _ fun i => computableInSpace_finFun _ fun j => ?_
    have hi := ComputableInSpace.budget_getD hBindPos (ComputableInSpace.budget_const i.1)
    have hj := ComputableInSpace.budget_getD hBindPos (ComputableInSpace.budget_const j.1)
    have hlt := ComputableInSpace.budget_natLt hi hj
    have heq := ComputableInSpace.budget_natEq hi hj
    exact (ComputableInSpace.budget_finite (encC := encFinite (Fin 3))
      (g := fun b : Bool × Bool => if b.1 then (0 : Fin 3) else if b.2 then 1 else 2)
      (hlt.budget_prod heq)).of_enc_eq fun p => by
        congr 1
        dsimp only [rBindPos]
        rcases lt_trichotomy (p.1.2.2.2.getD i.1 0) (p.1.2.2.2.getD j.1 0) with hlt | heq | hgt
        · rw [cmp3_of_lt hlt, decide_eq_true hlt]; rfl
        · rw [heq, cmp3_self, decide_eq_false (Nat.lt_irrefl _), decide_eq_true rfl]; rfl
        · rw [cmp3_of_gt hgt, decide_eq_false (Nat.not_lt_of_gt hgt),
            decide_eq_false (Nat.ne_of_gt hgt)]
          rfl
  have hAtomVal : ComputableInSpace
      (fun p : LogState v × Option Bool =>
        match extractAtomSig v p.1.1.2.2.2.2.2.2.2.1 p.1.1.2.2.2.2.2.2.2.2.2.2 (rBindPos p.1.2) with
        | some sig => atomTruthTable v B sig
        | none => false)
      encIn encBool S := by
    have hcomb := ComputableInSpace.budget_finite (encC := encBool)
      (g := fun q : LogCtrl v × (Fin (logMaxArity v) → Fin (logMaxArity v) → Fin 3) =>
        let relIdx := q.1.2.2.2.2.2.2.2.1
        let bindKind := q.1.2.2.2.2.2.2.2.2.2.2
        if h : relIdx.1 < v.count then
          let idx : Fin v.count := ⟨relIdx.1, h⟩
          atomTruthTable v B (idx,
            fun i => if i.1 < (v.symbol idx).1 then bindKind i else false,
            fun i j => if i.1 < (v.symbol idx).1 then if j.1 < (v.symbol idx).1 then q.2 i j else 1
              else 1)
        else false)
      (hCtrl.budget_prod hOrd)
    exact hcomb.of_enc_eq fun p => by
      congr 1; dsimp only [extractAtomSig]
      split_ifs <;> rfl
  have hFlags : ComputableInSpace (evalFlags v B) encIn (encFinite LogFlags) S := by
    have hCur0 := ComputableInSpace.budget_natIsZero hCur
    have hNeed0 := ComputableInSpace.budget_natIsZero hNeed
    have hPLt := ComputableInSpace.budget_natLt hP hCur
    have hQGt := ComputableInSpace.budget_natLt hCur hQ
    have hQEq := ComputableInSpace.budget_natEq hQ hCur
    have hOptF : ComputableInSpace (fun p : LogState v × Option Bool => p.2) encIn
        (encFinite (Option Bool)) S :=
      ComputableInSpace.budget_finite (g := id) hOpt
    have hProd := hOptF.budget_prod (hCur0.budget_prod (hNeed0.budget_prod
      (hPLt.budget_prod (hQGt.budget_prod (hQEq.budget_prod hAtomVal)))))
    exact (ComputableInSpace.budget_finite (encC := encFinite LogFlags)
      (g := id) hProd).of_enc_eq fun _ => rfl
  have hAct : ComputableInSpace
      (fun p : LogState v × Option Bool => dispatchAction v p.1.1 (evalFlags v B p))
      encIn (encFinite (LogAction v)) S :=
    ComputableInSpace.budget_finite (g := fun q : LogCtrl v × LogFlags => dispatchAction v q.1 q.2)
      (hCtrl.budget_prod hFlags)
  have hCtrl' : ComputableInSpace
      (fun p : LogState v × Option Bool => (dispatchAction v p.1.1 (evalFlags v B p)).1)
      encIn (encFinite (LogCtrl v)) S :=
    ComputableInSpace.budget_finite (g := fun a : LogAction v => a.1) hAct
  have hOp (proj : LogAction v → NatOp) :
      ComputableInSpace (fun p => evalNatOp p.1.2 (proj (dispatchAction v p.1.1 (evalFlags v B p))))
        encIn encNat S :=
    computableInSpace_evalNatOp hRegs (ComputableInSpace.budget_finite (g := proj) hAct)
  have hNewCur := hOp fun a => a.2.1.1
  have hNewP := hOp fun a => a.2.1.2.1
  have hNewQ := hOp fun a => a.2.1.2.2.1
  have hNewNeed := hOp fun a => a.2.1.2.2.2.1
  have hNewBest := hOp fun a => a.2.1.2.2.2.2.1
  have hNewArgPos := hOp fun a => a.2.1.2.2.2.2.2.1
  have hNewCmpA := hOp fun a => a.2.1.2.2.2.2.2.2.1
  have hNewCmpB := hOp fun a => a.2.1.2.2.2.2.2.2.2
  have hArgIdxNat : ComputableInSpace
      (fun p : LogState v × Option Bool => p.1.1.2.2.2.2.2.2.2.2.2.1.1) encIn encNat S :=
    ComputableInSpace.budget_finite (g := fun c : LogCtrl v => c.2.2.2.2.2.2.2.2.2.1.1) hCtrl
  have hSet := ComputableInSpace.budget_set hBindPos hArgIdxNat hBest
  have hIs1 : ComputableInSpace
      (fun p : LogState v × Option Bool =>
        decide ((dispatchAction v p.1.1 (evalFlags v B p)).2.2 = 1))
      encIn encBool S :=
    ComputableInSpace.budget_finite (g := fun a : LogAction v => decide (a.2.2 = 1)) hAct
  have hIs2 : ComputableInSpace
      (fun p : LogState v × Option Bool =>
        decide ((dispatchAction v p.1.1 (evalFlags v B p)).2.2 = 2))
      encIn encBool S :=
    ComputableInSpace.budget_finite (g := fun a : LogAction v => decide (a.2.2 = 2)) hAct
  have hNewBindPos := ComputableInSpace.budget_ite hIs1
    (ComputableInSpace.budget_const (List.replicate (logMaxArity v) 0))
    (ComputableInSpace.budget_ite hIs2 hSet hBindPos)
  have hNewRegs :=
    ((hNewCur.budget_prod hNewP).budget_prod (hNewQ.budget_prod hNewNeed)).budget_prod
      (((hNewBest.budget_prod hNewArgPos).budget_prod (hNewCmpA.budget_prod hNewCmpB)).budget_prod
        hNewBindPos)
  exact (hCtrl'.budget_prod hNewRegs).of_enc_eq fun p => by
    congr 1; simp [logMachine, applyAction, mkRegs, rBindPos, rBest]

/-- Emission component of `logMachine` is trivially constant empty. -/
theorem logMachine_emit_inSpace {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] :
    ComputableInSpace (logMachine v B).emit (QueryMachine.encStateRead (encLogState v)) encBits
      fun p => (QueryMachine.encStateRead (encLogState v) p).length :=
  ComputableInSpace.budget_const []

/-- Halting check of `logMachine` runs in space linear in encoded state length. -/
theorem logMachine_halted_inSpace {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] :
    ComputableInSpace (logMachine v B).halted (encLogState v) encBool
      fun s => (encLogState v s).length :=
  ComputableInSpace.budget_finite (g := fun c : LogCtrl v => decide (c.1 = .done))
    (ComputableInSpace.budget_id (enc := encLogState v) (BigOLe.refl _)).fst'

/-- Output finalizer of `logMachine` runs in space linear in encoded state length. -/
theorem logMachine_finish_inSpace {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] :
    ComputableInSpace (logMachine v B).finish (encLogState v) encBits
      fun s => (encLogState v s).length :=
  ComputableInSpace.budget_finite (g := fun c : LogCtrl v => encBool c.2.2.1)
    (ComputableInSpace.budget_id (enc := encLogState v) (BigOLe.refl _)).fst'

/-- State register bound guaranteeing `O(log |w|)` encoded state length. -/
@[expose] def RegsBounded (K N : ℕ) (r : LogRegs) : Prop :=
  rCur r ≤ N + 20 ∧ rP r ≤ N + 20 ∧ rQ r ≤ N + 20 ∧ rNeed r ≤ N + 20 ∧
  rBest r ≤ N + 20 ∧ rArgPos r ≤ N + 20 ∧ rCmpA r ≤ N + 20 ∧ rCmpB r ≤ N + 20 ∧
  (rBindPos r).length = K ∧ ∀ x ∈ rBindPos r, x ≤ N + 20

/-- Uniform `O(log N)` upper bound on `(encLogState v s).length` when `RegsBounded`. -/
theorem length_encLogState_le {L : Language.{0, 0}} (v : Vocabulary L) :
    ∃ c : ℕ, ∀ (N : ℕ) (s : LogState v),
      RegsBounded (logMaxArity v) N s.2 →
      (encLogState v s).length ≤ c * (Nat.log2 N + 1) := by
  let Cctrl := Nat.card (LogCtrl v)
  let K := logMaxArity v
  refine ⟨2 * Cctrl + 600 + 20 * K, fun N s hb => ?_⟩
  have hnat8 : ∀ x : ℕ, x ≤ N + 20 → (encNat x).length ≤ 8 * (Nat.log2 N + 1) := fun x hx => by
    have h1 : x ≤ 20 * (N + 1) ^ 1 := by simp; omega
    have h2 := length_encNat_le_of_le_mul_pow h1
    have hsz : Nat.size 20 = 5 := by decide
    rw [hsz] at h2; simpa using h2
  have hctrl : (encFinite (LogCtrl v) s.1).length ≤ Cctrl :=
    Nat.le_of_lt (length_encFinite_lt s.1)
  have hbind : (encList encNat (rBindPos s.2)).length ≤ (17 * K) * (Nat.log2 N + 1) := by
    rw [length_encList]
    have hsum : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ N + 20) →
        (l.map fun a => 2 * (encNat a).length + 1).sum ≤ l.length * (17 * (Nat.log2 N + 1)) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a l ih =>
        intro hall
        have ha := hnat8 a (hall a List.mem_cons_self)
        have hl := ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        nlinarith [Nat.zero_le (Nat.log2 N)]
    have hle := hsum (rBindPos s.2) hb.2.2.2.2.2.2.2.2.2
    rw [hb.2.2.2.2.2.2.2.2.1] at hle
    linarith
  have hpairLen : ∀ {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) (p : α × β),
      (encPair e₁ e₂ p).length = 2 * (e₁ p.1).length + 1 + (e₂ p.2).length := fun e₁ e₂ p => by
    change (frame (e₁ p.1) ++ e₂ p.2).length = _
    simp [length_frame]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩ := hb
  have e1 := hnat8 _ h1; have e2 := hnat8 _ h2; have e3 := hnat8 _ h3; have e4 := hnat8 _ h4
  have e5 := hnat8 _ h5; have e6 := hnat8 _ h6; have e7 := hnat8 _ h7; have e8 := hnat8 _ h8
  simp only [encLogState, encLogRegs, hpairLen]
  change 2 * (encFinite (LogCtrl v) s.1).length + 1 +
    (2 * (2 * (2 * (encNat (rCur s.2)).length + 1 + (encNat (rP s.2)).length) + 1 +
      (2 * (encNat (rQ s.2)).length + 1 + (encNat (rNeed s.2)).length)) + 1 +
      (2 * (2 * (2 * (encNat (rBest s.2)).length + 1 + (encNat (rArgPos s.2)).length) + 1 +
        (2 * (encNat (rCmpA s.2)).length + 1 + (encNat (rCmpB s.2)).length)) + 1 +
        (encList encNat (rBindPos s.2)).length)) ≤ _
  nlinarith [Nat.zero_le (Nat.log2 N)]

/-! ### Register projections, bounds, and single-step transition lemmas -/

/-- Projection of `cur` from `mkRegs`. -/
@[simp] theorem rCur_mkRegs (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    rCur (mkRegs cur p q need best argPos cmpA cmpB bindPos) = cur := rfl

/-- Projection of `p` from `mkRegs`. -/
@[simp] theorem rP_mkRegs (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    rP (mkRegs cur p q need best argPos cmpA cmpB bindPos) = p := rfl

/-- Projection of `q` from `mkRegs`. -/
@[simp] theorem rQ_mkRegs (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    rQ (mkRegs cur p q need best argPos cmpA cmpB bindPos) = q := rfl

/-- Projection of `need` from `mkRegs`. -/
@[simp] theorem rNeed_mkRegs (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    rNeed (mkRegs cur p q need best argPos cmpA cmpB bindPos) = need := rfl

/-- Projection of `best` from `mkRegs`. -/
@[simp] theorem rBest_mkRegs (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    rBest (mkRegs cur p q need best argPos cmpA cmpB bindPos) = best := rfl

/-- Projection of `argPos` from `mkRegs`. -/
@[simp] theorem rArgPos_mkRegs (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    rArgPos (mkRegs cur p q need best argPos cmpA cmpB bindPos) = argPos := rfl

/-- Projection of `cmpA` from `mkRegs`. -/
@[simp] theorem rCmpA_mkRegs (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    rCmpA (mkRegs cur p q need best argPos cmpA cmpB bindPos) = cmpA := rfl

/-- Projection of `cmpB` from `mkRegs`. -/
@[simp] theorem rCmpB_mkRegs (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    rCmpB (mkRegs cur p q need best argPos cmpA cmpB bindPos) = cmpB := rfl

/-- Projection of `bindPos` from `mkRegs`. -/
@[simp] theorem rBindPos_mkRegs (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    rBindPos (mkRegs cur p q need best argPos cmpA cmpB bindPos) = bindPos := rfl

/-- Initial register bank `initLogRegs v` satisfies `RegsBounded` for every length bound `N`. -/
theorem regsBounded_initLogRegs {L : Language.{0, 0}} (v : Vocabulary L) (N : ℕ) :
    RegsBounded (logMaxArity v) N (initLogRegs v) := by
  refine ⟨by dsimp [initLogRegs, mkRegs, rCur]; omega,
    by dsimp [initLogRegs, mkRegs, rP]; omega,
    by dsimp [initLogRegs, mkRegs, rQ]; omega,
    by dsimp [initLogRegs, mkRegs, rNeed]; omega,
    by dsimp [initLogRegs, mkRegs, rBest]; omega,
    by dsimp [initLogRegs, mkRegs, rArgPos]; omega,
    by dsimp [initLogRegs, mkRegs, rCmpA]; omega,
    by dsimp [initLogRegs, mkRegs, rCmpB]; omega,
    by simp [initLogRegs, mkRegs, rBindPos],
    fun x hx => by
      have hx0 : x = 0 := (by simpa [initLogRegs, mkRegs, rBindPos] using hx : _ ∧ x = 0).2
      omega⟩

/-- `logMachine` is halted in mode `.done`. -/
@[simp] theorem logMachine_halted_done {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B]
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool) (r : LogRegs) :
    (logMachine v B).halted ((.done, ret, val, b0, b1, bk, ck, ri, pw, ai, bks), r) = true := rfl

/-- Evaluation of `extractAtomSig` when `relIdx` is in bounds (`< v.count`). -/
theorem extractAtomSig_of_lt {L : Language.{0, 0}} (v : Vocabulary L)
    {relIdx : Fin (v.count + 1)} (h : relIdx.1 < v.count)
    (bindKind : Fin (logMaxArity v) → Bool) (bindPos : List ℕ) :
    extractAtomSig v relIdx bindKind bindPos =
      some (⟨relIdx.1, h⟩,
        fun i => if i.1 < (v.symbol ⟨relIdx.1, h⟩).1 then bindKind i else false,
        fun i j =>
          if i.1 < (v.symbol ⟨relIdx.1, h⟩).1 then
            if j.1 < (v.symbol ⟨relIdx.1, h⟩).1 then
              cmp3 (bindPos.getD i.1 0) (bindPos.getD j.1 0)
            else 1
          else 1) := by
  simp [extractAtomSig, h]

private theorem logMachine_step_of_ne_done' {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool) (s : LogState v) (hne : s.1.1 ≠ .done) :
    (logMachine v B).step w s =
      let act := dispatchAction v s.1 (evalFlags v B (s, w[evalNatOp s.2 (queryOp s.1.1)]?))
      applyAction v s.1.2.2.2.2.2.2.2.2.2.1.1 s.2 act := by
  simp [QueryMachine.step, QueryMachine.read, logMachine, hne]

/-- Single-step transition of `logMachine` in mode `.dfsDown0`. -/
theorem logMachine_step_dfsDown0 {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.dfsDown0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      ((.dfsDown1, ret, val, w[cur + 3]? == some true, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction]

/-- Single-step transition of `logMachine` in mode `.dfsDown1`. -/
theorem logMachine_step_dfsDown1 {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.dfsDown1, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      ((.dfsDown2, ret, val, b0, w[cur + 7]? == some true, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction]

/-- Single-step transition of `logMachine` in mode `.dfsDown2`. -/
theorem logMachine_step_dfsDown2 {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.dfsDown2, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      if !b0 then
        ((.relIdxMark, ret, val, b0, b1, bk, ck, ⟨0, Nat.zero_lt_succ _⟩,
            ⟨min 1 (v.count + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, ai, bks),
          mkRegs cur p (cur + 15) need best argPos cmpA cmpB bindPos)
      else
        ((.skipTok, .toDfsDown, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p cur need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  cases b0 <;> simp [evalNatOp, dispatchAction, applyAction]

/-- Single-step transition of `logMachine` in mode `.dfsUp`. -/
theorem logMachine_step_dfsUp {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.dfsUp, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      if cur = 0 then
        ((.done, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p q need best argPos cmpA cmpB bindPos)
      else
        ((.parLoop, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur 0 q need 0 argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  by_cases h : cur = 0 <;> simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction, h]

/-- Single-step transition of `logMachine` in mode `.parLoop`. -/
theorem logMachine_step_parLoop {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.parLoop, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      if p < cur then
        ((.subCheck, .toParAfterSub, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p p 1 best argPos cmpA cmpB bindPos)
      else
        ((.dfsUpKind0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p q need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  by_cases h : p < cur <;> simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction, h]

/-- Single-step transition of `logMachine` in mode `.parAfterSub`. -/
theorem logMachine_step_parAfterSub {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.parAfterSub, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      ((.skipTok, .toParNext, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p p need (if cur < q then p else best) argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  by_cases h : cur < q <;> simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction, h]

/-- Single-step transition of `logMachine` in mode `.dfsUpKind0`. -/
theorem logMachine_step_dfsUpKind0 {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.dfsUpKind0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      ((.dfsUpKind1, ret, val, w[best + 3]? == some true, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction]

/-- Single-step transition of `logMachine` in mode `.dfsUpKind1`. -/
theorem logMachine_step_dfsUpKind1 {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.dfsUpKind1, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      ((.dfsUpKind2, ret, val, b0, w[best + 7]? == some true, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction]

/-- Single-step transition of `logMachine` in mode `.dfsUpKind2`. -/
theorem logMachine_step_dfsUpKind2 {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.dfsUpKind2, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      ((.skipTok, .toDfsUpFirst, val, b0, b1, w[best + 11]? == some true, ck, ri, pw, ai, bks),
        mkRegs cur p best need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction]

/-- Single-step transition of `logMachine` in mode `.dfsUpFirst`. -/
theorem logMachine_step_dfsUpFirst {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.dfsUpFirst, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      if b1 then
        ((.dfsUp, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs best p q need best argPos cmpA cmpB bindPos)
      else if !bk then
        if q = cur then
          if val then
            ((.subCheck, .toDfsUpRight, val, b0, b1, bk, ck, ri, pw, ai, bks),
              mkRegs cur p cur 1 best argPos cmpA cmpB bindPos)
          else
            ((.dfsUp, ret, false, b0, b1, bk, ck, ri, pw, ai, bks),
              mkRegs best p q need best argPos cmpA cmpB bindPos)
        else
          ((.dfsUp, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
            mkRegs best p q need best argPos cmpA cmpB bindPos)
      else
        if q = cur then
          if !val then
            ((.subCheck, .toDfsUpRight, val, b0, b1, bk, ck, ri, pw, ai, bks),
              mkRegs cur p cur 1 best argPos cmpA cmpB bindPos)
          else
            ((.dfsUp, ret, true, b0, b1, bk, ck, ri, pw, ai, bks),
              mkRegs best p q need best argPos cmpA cmpB bindPos)
        else
          ((.dfsUp, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
            mkRegs best p q need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  cases b1 <;> cases bk <;> by_cases hq : q = cur <;> cases val <;>
    simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction, hq]

/-- Single-step transition of `logMachine` in mode `.skipTok`. -/
theorem logMachine_step_skipTok {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.skipTok, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      if (w[q]? == some true) then
        ((.skipTok, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p (q + 2) need best argPos cmpA cmpB bindPos)
      else
        match ret with
        | .toDfsDown =>
          ((.dfsDown0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
            mkRegs (q + 1) p (q + 1) need best argPos cmpA cmpB bindPos)
        | .toParNext =>
          ((.parLoop, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur (q + 1) (q + 1) need best argPos cmpA cmpB bindPos)
        | .toDfsUpFirst =>
          ((.dfsUpFirst, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur p (q + 1) need best argPos cmpA cmpB bindPos)
        | .toAncNext =>
          ((.ancLoop, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur (q + 1) (q + 1) need best argPos cmpA cmpB bindPos)
        | _ =>
          ((.done, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur p q need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  cases h : (w[q]? == some true) <;> cases ret <;>
    simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction, h]

/-- Single-step transition of `logMachine` in mode `.subCheck`. -/
theorem logMachine_step_subCheck {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.subCheck, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      if need = 0 then
        match ret with
        | .toDfsUpRight =>
          ((.dfsDown0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
            mkRegs q p q need best argPos cmpA cmpB bindPos)
        | .toParAfterSub =>
          ((.parAfterSub, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur p q need best argPos cmpA cmpB bindPos)
        | .toAncAfterSub =>
          ((.ancAfterSub, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur p q need best argPos cmpA cmpB bindPos)
        | _ =>
          ((.done, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur p q need best argPos cmpA cmpB bindPos)
      else
        ((.subKind0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p q need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  by_cases hn : need = 0 <;> cases ret <;>
    simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction, hn]

/-- Single-step transition of `logMachine` in mode `.subKind0`. -/
theorem logMachine_step_subKind0 {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.subKind0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      ((.subKind1, ret, val, w[q + 3]? == some true, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction]

/-- Single-step transition of `logMachine` in mode `.subKind1`. -/
theorem logMachine_step_subKind1 {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.subKind1, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      ((.subKind2, ret, val, b0, w[q + 7]? == some true, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction]

/-- Single-step transition of `logMachine` in mode `.subKind2`. -/
theorem logMachine_step_subKind2 {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.subKind2, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      ((.subSkip, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q (if !b0 then need - 1 else if b1 then need else need + 1)
          best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  cases b0 <;> cases b1 <;> simp [evalNatOp, dispatchAction, applyAction]

/-- Single-step transition of `logMachine` in mode `.subSkip`. -/
theorem logMachine_step_subSkip {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.subSkip, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      if (w[q]? == some true) then
        ((.subSkip, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p (q + 2) need best argPos cmpA cmpB bindPos)
      else
        ((.subCheck, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p (q + 1) need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  cases h : (w[q]? == some true) <;>
    simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction, h]

/-- Single-step transition of `logMachine` in mode `.relIdxMark`. -/
theorem logMachine_step_relIdxMark {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.relIdxMark, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      if (w[q]? == some true) then
        ((.relIdxBit, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p q need best argPos cmpA cmpB bindPos)
      else
        ((.argInit, ret, val, b0, b1, bk, ck, ri, pw, ⟨0, Nat.zero_lt_succ _⟩, fun _ => false),
          mkRegs cur p (q + 2) need best (q + 2) cmpA cmpB (List.replicate (logMaxArity v) 0)) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  cases h : (w[q]? == some true) <;>
    simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction, h]

/-- Single-step transition of `logMachine` in mode `.relIdxBit`. -/
theorem logMachine_step_relIdxBit {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.relIdxBit, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      ((.relIdxMark, ret, val, b0, b1, bk, ck,
          ⟨min (ri.1 + if (w[q + 2]? == some true) then pw.1 else 0) v.count,
            Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
          ⟨min (2 * pw.1) (v.count + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, ai, bks),
        mkRegs cur p (q + 4) need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction]

/-- Single-step transition of `logMachine` in mode `.argInit`. -/
theorem logMachine_step_argInit {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.argInit, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      if ai.1 < (if h : ri.1 < v.count then (v.symbol ⟨ri.1, h⟩).1 else 0) then
        ((.ancLoop, ret, val, b0, b1, false, ck, ri, pw, ai, bks),
          mkRegs cur 0 q need 0 argPos cmpA cmpB bindPos)
      else
        ((.dfsUp, ret,
            match extractAtomSig v ri bks bindPos with
            | some sig => atomTruthTable v B sig
            | none => false,
            b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p q need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  by_cases h : ai.1 < (if h : ri.1 < v.count then (v.symbol ⟨ri.1, h⟩).1 else 0) <;>
    simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction, h]

/-- Single-step transition of `logMachine` in mode `.ancLoop`. -/
theorem logMachine_step_ancLoop {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.ancLoop, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      if p < cur then
        ((.ancKind0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p q need best argPos cmpA cmpB bindPos)
      else
        ((.argSkip, ret, val, b0, b1, bk, ck, ri, pw, ai,
            fun j => if j.1 = ai.1 then bk else bks j),
          mkRegs cur p argPos need best argPos cmpA cmpB (bindPos.set ai.1 best)) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  by_cases h : p < cur <;> simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction, h]

/-- Single-step transition of `logMachine` in mode `.ancKind0`. -/
theorem logMachine_step_ancKind0 {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.ancKind0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      ((.ancKind1, ret, val, w[p + 3]? == some true, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction]

/-- Single-step transition of `logMachine` in mode `.ancKind1`. -/
theorem logMachine_step_ancKind1 {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.ancKind1, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      ((.ancKind2, ret, val, b0, w[p + 7]? == some true, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction]

/-- Single-step transition of `logMachine` in mode `.ancKind2`. -/
theorem logMachine_step_ancKind2 {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.ancKind2, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      if b0 && b1 then
        ((.subCheck, .toAncAfterSub, val, b0, b1, bk, w[p + 11]? == some true, ri, pw, ai, bks),
          mkRegs cur p p 1 best argPos cmpA cmpB bindPos)
      else
        ((.skipTok, .toAncNext, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p p need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  cases b0 <;> cases b1 <;> simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction]

/-- Single-step transition of `logMachine` in mode `.ancAfterSub`. -/
theorem logMachine_step_ancAfterSub {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.ancAfterSub, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      if cur < q then
        ((.cmpMarkA, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p q need best argPos (p + 15) argPos bindPos)
      else
        ((.skipTok, .toAncNext, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p p need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  by_cases h : cur < q <;> simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction, h]

/-- Single-step transition of `logMachine` in mode `.cmpMarkA`. -/
theorem logMachine_step_cmpMarkA {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.cmpMarkA, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      ((.cmpMarkB, ret, val, w[cmpA]? == some true, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction]

/-- Single-step transition of `logMachine` in mode `.cmpMarkB`. -/
theorem logMachine_step_cmpMarkB {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.cmpMarkB, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      if !b0 && !(w[cmpB]? == some true) then
        ((.skipTok, .toAncNext, val, b0, b1, ck, ck, ri, pw, ai, bks),
          mkRegs cur p p need p argPos cmpA cmpB bindPos)
      else if b0 && (w[cmpB]? == some true) then
        ((.cmpBitA, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p q need best argPos cmpA cmpB bindPos)
      else
        ((.skipTok, .toAncNext, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p p need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  cases b0 <;> cases h : (w[cmpB]? == some true) <;>
    simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction, h]

/-- Single-step transition of `logMachine` in mode `.cmpBitA`. -/
theorem logMachine_step_cmpBitA {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.cmpBitA, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      ((.cmpBitB, ret, val, w[cmpA + 2]? == some true, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction]

/-- Single-step transition of `logMachine` in mode `.cmpBitB`. -/
theorem logMachine_step_cmpBitB {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.cmpBitB, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      if b0 == (w[cmpB + 2]? == some true) then
        ((.cmpMarkA, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p q need best argPos (cmpA + 4) (cmpB + 4) bindPos)
      else
        ((.skipTok, .toAncNext, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p p need best argPos cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  cases b0 <;> cases h : (w[cmpB + 2]? == some true) <;>
    simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction, h]

/-- Single-step transition of `logMachine` in mode `.argSkip`. -/
theorem logMachine_step_argSkip {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (w : List Bool)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ) :
    (logMachine v B).step w
      ((.argSkip, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need best argPos cmpA cmpB bindPos) =
      if (w[q]? == some true) then
        ((.argSkip, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p (q + 4) need best argPos cmpA cmpB bindPos)
      else
        ((.argInit, ret, val, b0, b1, bk, ck, ri, pw,
            ⟨min (ai.1 + 1) (logMaxArity v), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, bks),
          mkRegs cur p (q + 2) need best (q + 2) cmpA cmpB bindPos) := by
  rw [logMachine_step_of_ne_done' _ _ _ _ LogMode.noConfusion]
  cases h : (w[q]? == some true) <;>
    simp [queryOp, evalNatOp, evalFlags, dispatchAction, applyAction, h]

end LogMachineDef

end Papers.arxiv_2408_13840
