module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Yirka, "Even quantum advice is
   unlikely to solve PP", arXiv:2403.09994 (v2), https://arxiv.org/abs/2403.09994, DOI:
   https://doi.org/10.4086/toc.2025.v021a007. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09994.PPInYQPStarBridge
public import Papers.arxiv_2403_09994.TestOneCircuit

import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Proof of `PP ⊆ BQP/qpoly → PP ⊆ YQP*`

Constructs an explicit polynomial-time uniform input-oblivious two-stage quantum verification
protocol (`YQP*`) for any language `L ∈ PP` under the assumption `PP ⊆ BQP/qpoly`, proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
megatheorems:

1. **Stage 1 (Input-oblivious LFKN advice testing with Fredkin random stopping)**: runs `T = 2^L_T`
   Fredkin-guarded rounds of `TestOne` (`TestOneCircuit`) over random `(p, M)` pairs using a
   uniform `EvalPerm` binary-search subroutine (`EvalPerm`) built from a `BQP/qpoly` verifier for
   `fixedPermGELang`. Honest amplified product advice passes with probability `≥ 9 / 10`
   (`Stage1Layout.eval_codes_honest`), while any post-Stage-1 accepted vector `V_acc` obeys the
   telescoping disturbance bound `≤ 2 / T` (`Stage1Layout.eval_codes_telescope`).
2. **Stage 2 (Lipton random self-reduction + CRT permanent recovery)**: draws one random matrix
   `R` via Hadamards, makes `M_q = r_p * (N + 1)` uncomputed `EvalPerm` calls on `A_x + t • R`
   modulo every prime `p ∈ ps`, reconstructs `ZeroOnePermanent (mat x)` via `liptonDecodeNat` and
   `crtReconstruct`, and evaluates `decidePost`. By `stage2_avg_le_eight_mul_stage1_avg` and
   `condOutProbAt_ge_nine_tenths_of_pure_bounds`, any density matrix passing Stage 1 with
   probability `≥ 1 / 10` produces the correct answer `decide (x ∈ L)` with conditional
   probability `≥ 9 / 10`.
-/

public section

namespace Papers.arxiv_2403_09994

open Cslib Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode Finset
open PaperLib PaperLib.Computability PaperLib.Computability.Complexity
  PaperLib.Computability.Quantum
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime encBits encBool encList encNat encPair encUnary ofBits ofBits_lowBits)

private lemma wellFormed_mono {W₁ W₂ : ℕ} (hW : W₁ ≤ W₂) {g : GateCode}
    (hg : WellFormed W₁ g) : WellFormed W₂ g := by
  rcases g with ⟨_ | _, t, cs⟩
  · exact ⟨hg.1, hg.2.1, fun i hi ↦ (hg.2.2 i hi).trans_le hW⟩
  · exact ⟨hg.1.trans_le hW, hg.2⟩

private lemma computableInPolyTime_size {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (fun n ↦ (f n).size) encUnary encUnary :=
  ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hf)

private lemma computableInPolyTime_max {f g : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary)
    (hg : ComputableInPolyTime g encUnary encUnary) :
    ComputableInPolyTime (fun n ↦ max (f n) (g n)) encUnary encUnary := by
  have hcond := ComputableInPolyTime.unary_le.comp (hf.prod hg)
  convert hcond.ite' hg hf using 1
  funext n; simp only [Function.comp_apply, decide_eq_true_eq]
  by_cases h : f n ≤ g n
  · rw [ite_eq_left h, max_eq_right h]
  · rw [ite_eq_right h, max_eq_left (Nat.le_of_not_ge h)]

private lemma computableInPolyTime_hadamardCodes {base len : ℕ → ℕ}
    (hb : ComputableInPolyTime base encUnary encUnary)
    (hl : ComputableInPolyTime len encUnary encUnary) :
    ComputableInPolyTime (fun n ↦ hadamardCodes (base n) (len n))
      encUnary (encList encGateCode) := by
  unfold hadamardCodes; fun_prop

private lemma computableInPolyTime_stage1_shifted
    {W_H tBase L_T inactBase auxBase W_aux okOff passBase andBase advW₀ T : ℕ → ℕ}
    {revGsI testLocalGs : ℕ → List GateCode}
    (hWH : ComputableInPolyTime W_H encUnary encUnary)
    (htB : ComputableInPolyTime tBase encUnary encUnary)
    (hLT : ComputableInPolyTime L_T encUnary encUnary)
    (hinB : ComputableInPolyTime inactBase encUnary encUnary)
    (hauxB : ComputableInPolyTime auxBase encUnary encUnary)
    (hWaux : ComputableInPolyTime W_aux encUnary encUnary)
    (hok : ComputableInPolyTime okOff encUnary encUnary)
    (hpassB : ComputableInPolyTime passBase encUnary encUnary)
    (handB : ComputableInPolyTime andBase encUnary encUnary)
    (hadvW : ComputableInPolyTime advW₀ encUnary encUnary)
    (hT : ComputableInPolyTime T encUnary encUnary)
    (hrevI : ComputableInPolyTime revGsI encUnary (encList encGateCode))
    (htest : ComputableInPolyTime testLocalGs encUnary (encList encGateCode)) :
    ComputableInPolyTime
      (fun n ↦
        (hadamardCodes (tBase n) (L_T n) ++
          (revGsI n).map (GateCode.shift (tBase n)) ++
          ((List.range (T n)).flatMap fun t ↦
            fredkinBlockCodes (inactBase n + t) 0 (W_H n) (W_H n) ++
            (testLocalGs n).map (relabelGate (roundMap 0 (auxBase n) (W_H n) (W_aux n) t)) ++
            fredkinBlockCodes (inactBase n + t) 0 (W_H n) (W_H n) ++
            passOrCodes (inactBase n + t) (auxBase n + t * W_aux n + okOff n) (passBase n + t)) ++
          andChainCodes (passBase n) (andBase n) (advW₀ n) (T n)).map (GateCode.shift n))
      encUnary (encList encGateCode) := by
  have hinactRev_poly :
      ComputableInPolyTime (fun n ↦ (revGsI n).map (GateCode.shift (tBase n)))
        encUnary (encList encGateCode) := by
    have hsh : ComputableInPolyTime (fun q : ℕ × GateCode ↦ GateCode.shift (tBase q.1) q.2)
        (encPair encUnary encGateCode) encGateCode := by
      have h1 := computableInPolyTime_relabelGate (f := fun n w ↦ tBase n + w)
        (ComputableInPolyTime.unary_add' (htB.comp (.fst encUnary encUnary))
          (.snd encUnary encUnary))
      convert h1 using 1; funext ⟨n, g⟩; exact shift_eq_relabelGate (tBase n) g
    exact ComputableInPolyTime.mapWithInput hrevI hsh
  have hhadT := computableInPolyTime_hadamardCodes htB hLT
  have hround : ComputableInPolyTime
      (fun q : ℕ × ℕ ↦
        fredkinBlockCodes (inactBase q.1 + q.2) 0 (W_H q.1) (W_H q.1) ++
        (testLocalGs q.1).map
            (relabelGate (roundMap 0 (auxBase q.1) (W_H q.1) (W_aux q.1) q.2)) ++
        fredkinBlockCodes (inactBase q.1 + q.2) 0 (W_H q.1) (W_H q.1) ++
        passOrCodes (inactBase q.1 + q.2) (auxBase q.1 + q.2 * W_aux q.1 + okOff q.1)
          (passBase q.1 + q.2))
      (encPair encUnary encUnary) (encList encGateCode) := by
    let encQ := encPair encUnary encUnary
    have hn : ComputableInPolyTime (fun q : ℕ × ℕ ↦ q.1) encQ encUnary :=
      .fst encUnary encUnary
    have ht : ComputableInPolyTime (fun q : ℕ × ℕ ↦ q.2) encQ encUnary :=
      .snd encUnary encUnary
    have hfr := computableInPolyTime_fredkinBlockCodes
      (ComputableInPolyTime.unary_add' (hinB.comp hn) ht) (.const 0)
      (hWH.comp hn) (hWH.comp hn)
    have hrel : ComputableInPolyTime
        (fun q : ℕ × ℕ ↦ (testLocalGs q.1).map
          (relabelGate (roundMap 0 (auxBase q.1) (W_H q.1) (W_aux q.1) q.2)))
        encQ (encList encGateCode) := by
      have hstep : ComputableInPolyTime
          (fun r : (ℕ × ℕ) × GateCode ↦
            relabelGate (roundMap 0 (auxBase r.1.1) (W_H r.1.1) (W_aux r.1.1) r.1.2) r.2)
          (encPair encQ encGateCode) encGateCode :=
        computableInPolyTime_relabelGate
          (f := fun (q : ℕ × ℕ) w ↦ roundMap 0 (auxBase q.1) (W_H q.1) (W_aux q.1) q.2 w)
          (computableInPolyTime_roundMap (.const 0)
            (hauxB.comp (hn.comp (.fst encQ encUnary)))
            (hWH.comp (hn.comp (.fst encQ encUnary)))
            (hWaux.comp (hn.comp (.fst encQ encUnary)))
            (ht.comp (.fst encQ encUnary)) (.snd encQ encUnary))
      exact ComputableInPolyTime.mapWithInput (htest.comp hn) hstep
    have hpo := computableInPolyTime_passOrCodes
      (ComputableInPolyTime.unary_add' (hinB.comp hn) ht)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (hauxB.comp hn)
          (ComputableInPolyTime.unary_mul' ht (hWaux.comp hn)))
        (hok.comp hn))
      (ComputableInPolyTime.unary_add' (hpassB.comp hn) ht)
    have happ := ComputableInPolyTime.listAppend encGateCode
    exact happ.comp ((happ.comp ((happ.comp (hfr.prod hrel)).prod hfr)).prod hpo)
  have hloop : ComputableInPolyTime
      (fun n ↦ (List.range (T n)).flatMap fun t ↦
        fredkinBlockCodes (inactBase n + t) 0 (W_H n) (W_H n) ++
        (testLocalGs n).map (relabelGate (roundMap 0 (auxBase n) (W_H n) (W_aux n) t)) ++
        fredkinBlockCodes (inactBase n + t) 0 (W_H n) (W_H n) ++
        passOrCodes (inactBase n + t) (auxBase n + t * W_aux n + okOff n) (passBase n + t))
      encUnary (encList encGateCode) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hT) hround
  have hand := computableInPolyTime_andChainCodes hpassB handB hadvW hT
  have happ := ComputableInPolyTime.listAppend encGateCode
  have hcodes := happ.comp ((happ.comp ((happ.comp (hhadT.prod hinactRev_poly)).prod hloop)).prod
    hand)
  have hsh : ComputableInPolyTime (fun q : ℕ × GateCode ↦ GateCode.shift q.1 q.2)
      (encPair encUnary encGateCode) encGateCode := by
    have h1 := computableInPolyTime_relabelGate (f := fun n w ↦ n + w)
      ComputableInPolyTime.unary_add
    convert h1 using 1; funext ⟨n, g⟩; exact shift_eq_relabelGate n g
  exact ComputableInPolyTime.mapWithInput hcodes hsh

private lemma computableInPolyTime_stage2_full
    {inBase outBase bP nRC M_q rCoinBase s2RecBase s2ScrBase outWireY outStartS2O : ℕ → ℕ}
    {outStartS2Q : ℕ × ℕ → ℕ}
    {gs_H revGsS2O : ℕ → List GateCode} {revGsS2Q : ℕ × ℕ → List GateCode}
    (hinB : ComputableInPolyTime inBase encUnary encUnary)
    (houtB : ComputableInPolyTime outBase encUnary encUnary)
    (hbP : ComputableInPolyTime bP encUnary encUnary)
    (hnRC : ComputableInPolyTime nRC encUnary encUnary)
    (hMq : ComputableInPolyTime M_q encUnary encUnary)
    (hrcB : ComputableInPolyTime rCoinBase encUnary encUnary)
    (hrecB : ComputableInPolyTime s2RecBase encUnary encUnary)
    (hscrB : ComputableInPolyTime s2ScrBase encUnary encUnary)
    (houtW : ComputableInPolyTime outWireY encUnary encUnary)
    (hosQ : ComputableInPolyTime outStartS2Q (encPair encUnary encUnary) encUnary)
    (hosO : ComputableInPolyTime outStartS2O encUnary encUnary)
    (hgsH : ComputableInPolyTime gs_H encUnary (encList encGateCode))
    (hrevQ : ComputableInPolyTime revGsS2Q (encPair encUnary encUnary) (encList encGateCode))
    (hrevO : ComputableInPolyTime revGsS2O encUnary (encList encGateCode)) :
    ComputableInPolyTime
      (fun n ↦
        hadamardCodes (rCoinBase n) (nRC n) ++
        ((List.range (M_q n)).flatMap fun q ↦
          let qGs := (revGsS2Q (n, q)).map
            (relabelGate (mapS2QWire n (nRC n) (rCoinBase n) (s2ScrBase n)
              (outStartS2Q (n, q)) (inBase n)))
          qGs ++
          recordBitsAndUncomputeCodes (n + outBase n) (s2RecBase n + q * bP n) (bP n)
            ((gs_H n).map (GateCode.shift n)) ++
          qGs.reverse) ++
        (revGsS2O n).map
          (relabelGate (mapS2OWire n (M_q n * bP n) (s2RecBase n) (s2ScrBase n)
            (outStartS2O n) (outWireY n))))
      encUnary (encList encGateCode) := by
  have hhad := computableInPolyTime_hadamardCodes hrcB hnRC
  have hqstep : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦
        let qGs := (revGsS2Q p).map
          (relabelGate (mapS2QWire p.1 (nRC p.1) (rCoinBase p.1) (s2ScrBase p.1)
            (outStartS2Q p) (inBase p.1)))
        qGs ++
        recordBitsAndUncomputeCodes (p.1 + outBase p.1) (s2RecBase p.1 + p.2 * bP p.1) (bP p.1)
          ((gs_H p.1).map (GateCode.shift p.1)) ++
        qGs.reverse)
      (encPair encUnary encUnary) (encList encGateCode) := by
    let encQ := encPair encUnary encUnary
    have hn : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) encQ encUnary :=
      .fst encUnary encUnary
    have hq : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) encQ encUnary :=
      .snd encUnary encUnary
    have hmapQ : ComputableInPolyTime
        (fun r : (ℕ × ℕ) × GateCode ↦
          relabelGate (mapS2QWire r.1.1 (nRC r.1.1) (rCoinBase r.1.1) (s2ScrBase r.1.1)
            (outStartS2Q r.1) (inBase r.1.1)) r.2)
        (encPair encQ encGateCode) encGateCode :=
      computableInPolyTime_relabelGate
        (f := fun (p : ℕ × ℕ) w ↦
          mapS2QWire p.1 (nRC p.1) (rCoinBase p.1) (s2ScrBase p.1) (outStartS2Q p) (inBase p.1) w)
        (by
          let encR := encPair encQ encUnary
          have hc : ComputableInPolyTime (fun z : (ℕ × ℕ) × ℕ ↦ z.1) encR encQ := .fst _ _
          have hw : ComputableInPolyTime (fun z : (ℕ × ℕ) × ℕ ↦ z.2) encR encUnary :=
            .snd _ _
          have hn' := hn.comp hc
          exact computableInPolyTime_mapS2QWire hn' (hnRC.comp hn') (hrcB.comp hn')
            (hscrB.comp hn') (hosQ.comp hc) (hinB.comp hn') hw)
    have hqGs : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ (revGsS2Q p).map
          (relabelGate (mapS2QWire p.1 (nRC p.1) (rCoinBase p.1) (s2ScrBase p.1)
            (outStartS2Q p) (inBase p.1))))
        encQ (encList encGateCode) :=
      ComputableInPolyTime.mapWithInput hrevQ hmapQ
    have hshH : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (gs_H p.1).map (GateCode.shift p.1))
        encQ (encList encGateCode) := by
      have hstep : ComputableInPolyTime
          (fun r : (ℕ × ℕ) × GateCode ↦ GateCode.shift r.1.1 r.2)
          (encPair encQ encGateCode) encGateCode := by
        have h1 := computableInPolyTime_relabelGate (f := fun (p : ℕ × ℕ) w ↦ p.1 + w)
          (ComputableInPolyTime.unary_add' (hn.comp (.fst encQ encUnary)) (.snd encQ encUnary))
        convert h1 using 1; funext ⟨p, g⟩; exact shift_eq_relabelGate p.1 g
      exact ComputableInPolyTime.mapWithInput (hgsH.comp hn) hstep
    have hrec := computableInPolyTime_recordBitsAndUncomputeCodes
      (ComputableInPolyTime.unary_add' hn (houtB.comp hn))
      (ComputableInPolyTime.unary_add' (hrecB.comp hn)
        (ComputableInPolyTime.unary_mul' hq (hbP.comp hn)))
      (hbP.comp hn) hshH
    have hrev := (ComputableInPolyTime.listReverse encGateCode).comp hqGs
    have happ := ComputableInPolyTime.listAppend encGateCode
    exact happ.comp ((happ.comp (hqGs.prod hrec)).prod hrev)
  have hloop : ComputableInPolyTime
      (fun n ↦ (List.range (M_q n)).flatMap fun q ↦
        let qGs := (revGsS2Q (n, q)).map
          (relabelGate (mapS2QWire n (nRC n) (rCoinBase n) (s2ScrBase n)
            (outStartS2Q (n, q)) (inBase n)))
        qGs ++
        recordBitsAndUncomputeCodes (n + outBase n) (s2RecBase n + q * bP n) (bP n)
          ((gs_H n).map (GateCode.shift n)) ++
        qGs.reverse)
      encUnary (encList encGateCode) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hMq) hqstep
  have hout_poly : ComputableInPolyTime
      (fun n ↦ (revGsS2O n).map
        (relabelGate (mapS2OWire n (M_q n * bP n) (s2RecBase n) (s2ScrBase n)
          (outStartS2O n) (outWireY n))))
      encUnary (encList encGateCode) := by
    have hmapO : ComputableInPolyTime
        (fun r : ℕ × GateCode ↦
          relabelGate (mapS2OWire r.1 (M_q r.1 * bP r.1) (s2RecBase r.1) (s2ScrBase r.1)
            (outStartS2O r.1) (outWireY r.1)) r.2)
        (encPair encUnary encGateCode) encGateCode :=
      computableInPolyTime_relabelGate
        (f := fun n w ↦
          mapS2OWire n (M_q n * bP n) (s2RecBase n) (s2ScrBase n) (outStartS2O n) (outWireY n) w)
        (by
          let encR := encPair encUnary encUnary
          have hc : ComputableInPolyTime (fun z : ℕ × ℕ ↦ z.1) encR encUnary := .fst _ _
          have hw : ComputableInPolyTime (fun z : ℕ × ℕ ↦ z.2) encR encUnary := .snd _ _
          exact computableInPolyTime_mapS2OWire hc
            (ComputableInPolyTime.unary_mul' (hMq.comp hc) (hbP.comp hc))
            (hrecB.comp hc) (hscrB.comp hc) (hosO.comp hc) (houtW.comp hc) hw)
    exact ComputableInPolyTime.mapWithInput hrevO hmapO
  have happ := ComputableInPolyTime.listAppend encGateCode
  exact happ.comp ((happ.comp (hhad.prod hloop)).prod hout_poly)

/-! ### Per-length completeness and pure-state soundness helpers -/

private lemma pp_yqpStar_completeness_at
    {n W_H advBase advLen inBase outBase N bP bT eAmp : ℕ}
    {ps : List ℕ} {gs_eval gs_H inactRevGs testLocalGs : List GateCode}
    (L₀ : Stage1Layout) (hhBase : L₀.hBase = 0) (hWH_eq : L₀.W_H = W_H)
    (Y : TwoStageQuantumFamily)
    (hY_W : n + L₀.W_tot ≤ Y.width n) (hY_adv : Y.adviceLength n = advLen)
    (hY_advW : Y.advWire n = n + L₀.advW)
    (hY_s1 : Y.stage1Gates n = (L₀.codes inactRevGs testLocalGs).map (GateCode.shift n))
    (hb1 : advBase + advLen ≤ inBase) (hb2 : inBase + (bP + N * N * bP) ≤ outBase)
    (hb3 : outBase + bP ≤ W_H)
    (hgs_H_eq : gs_H = gs_eval.map (relabelGate (advSwap advBase advLen)))
    (hgs_eval_wf : ∀ g ∈ gs_eval, WellFormed W_H g)
    (hinactRev_cl : IsClassical L₀.W_tot inactRevGs)
    (htestLocal_wf : ∀ g ∈ testLocalGs, WellFormed (L₀.W_H + L₀.W_aux) g)
    (hinactRev_sem : ∀ (tBits : Fin L₀.L_T → Bool) (zH : Fin L₀.W_H → Bool),
      classicalRun inactRevGs (glue L₀.eH zH (glue L₀.eT tBits (fun _ ↦ false))) =
        glue L₀.eH zH (glue L₀.eInact
          (fun t : Fin L₀.T ↦ decide (ofBits (List.ofFn tBits) ≤ t.val))
          (glue L₀.eT tBits (fun _ ↦ false))))
    (hN1 : 1 ≤ N)
    (hps_props : ∀ p ∈ ps, p.Prime ∧ 4 * N ^ 3 + 4 < p ∧ p < 2 ^ bP)
    (hbT_eq : bT = N * N + N * bP + 1)
    (heAmp_ge : 8 * L₀.L_T + 12 * (N + 1).size + 2 * (bT + 1).size + 48 ≤ eAmp)
    {Ψ_honest : Qubits advLen} (hΨ_unit : ‖Ψ_honest‖ = 1)
    (hgs_eval_acc : ∀ (p : ℕ) (A : List (List ℕ)),
      0 < p → p < 2 ^ bP → A.length = N → (∀ i < N, (A.getD i []).length = N) →
      (∀ i < N, ∀ j < N, (A.getD i []).getD j 0 < 2 ^ bP) → NatPermanent A < 2 ^ bT →
      let inBits := encModMat N bP p A
      let eAdv : Fin advLen ↪ Fin W_H := blockEmb advBase (by omega)
      let bg : Fin W_H → Bool := fun w ↦
        if inBase ≤ w.val ∧ w.val < inBase + (bP + N * N * bP) then
          inBits.getD (w.val - inBase) false
        else false
      measureProb (Circuit.eval (Circuit.ofCodes W_H gs_eval) (embedState eAdv bg Ψ_honest))
        (univ.filter fun y : Fin W_H → Bool ↦
          ¬ ∀ j : Fin bP, y ⟨outBase + j.val, by omega⟩ =
            (BitString.lowBits bP (NatPermanent A % p)).getD j.val false) ≤
        2 * (bT : ℝ) * Real.sqrt (((2 : ℝ) ^ eAmp)⁻¹))
    (htest_honest : ∀ (Φ₀ : Qubits L₀.W_H) (δ : ℝ),
      ‖Φ₀‖ = 1 → 0 ≤ δ → (testOneNumQueries N : ℝ) * δ ≤ 1 →
      (∀ (p : ℕ) (A : List (List ℕ)),
        p ∈ ps → A.length = N → (∀ i < N, (A.getD i []).length = N) →
        (∀ i < N, ∀ j < N, (A.getD i []).getD j 0 < p) →
        ‖queryOp L₀.W_H inBase outBase bP gs_H (by omega) (encModMat N bP p A)
          (fun j ↦ (BitString.lowBits bP (NatPermanent A % p)).getD j.val false) Φ₀ - Φ₀‖
          ≤ δ) →
      ∃ α : Qubits L₀.W_aux, ‖α‖ = 1 ∧
        ‖projOutcomes (fun y : Fin (L₀.W_H + L₀.W_aux) → Bool ↦
              y ⟨L₀.W_H + L₀.okOff, by have := L₀.hok; omega⟩ = true)
            (Circuit.eval (Circuit.ofCodes (L₀.W_H + L₀.W_aux) testLocalGs)
              (tensor2 Φ₀ (ket fun _ : Fin L₀.W_aux ↦ false))) -
          tensor2 Φ₀ α‖ ≤ Real.sqrt (3 * (testOneNumQueries N : ℝ) * δ))
    (x : List Bool) (hx : x.length = n) :
    9 / 10 ≤ Y.advProbAt n x (pureState (hY_adv.symm ▸ Ψ_honest)) := by
  subst hWH_eq hgs_H_eq hbT_eq
  cases hY_adv
  rw [Y.advProbAt_eq_norm_stage1AcceptMapAt_sq]
  have hfac := stage1_shift_factorization L₀ hhBase n (Y.width n) (Y.adviceLength n) hY_W
    (by omega) inactRevGs testLocalGs (fun g hg ↦ (hinactRev_cl g hg).2) htestLocal_wf Y rfl rfl
    hY_advW hY_s1 x hx.le Ψ_honest
  rw [hfac, LinearIsometry.norm_map]
  let Φ₀ : Qubits L₀.W_H := embedState (blockEmb 0 (by omega)) (fun _ ↦ false) Ψ_honest
  have hΦ₀_unit : ‖Φ₀‖ = 1 := by dsimp [Φ₀]; rw [LinearIsometry.norm_map, hΨ_unit]
  let δ : ℝ :=
    Real.sqrt (2 * ((N * N + N * bP + 1 : ℕ) : ℝ) * Real.sqrt (((2 : ℝ) ^ eAmp)⁻¹))
  obtain ⟨hMδ_le, heta_le⟩ :=
    stage1_honest_eta_bound (testOneNumQueries_le_cube hN1) heAmp_ge
  have hΦ₀_acc : ∀ (p : ℕ) (A : List (List ℕ)),
      p ∈ ps → A.length = N → (∀ i < N, (A.getD i []).length = N) →
      (∀ i < N, ∀ j < N, (A.getD i []).getD j 0 < p) →
      ‖queryOp L₀.W_H inBase outBase bP
          (gs_eval.map (relabelGate (advSwap advBase (Y.adviceLength n))))
          hb3 (encModMat N bP p A)
          (fun j ↦ (BitString.lowBits bP (NatPermanent A % p)).getD j.val false) Φ₀ - Φ₀‖
        ≤ δ := by
    intro p A hp_mem hA_len hA_rows hA_lt
    obtain ⟨hp_pr, -, hpbP⟩ := hps_props p hp_mem
    have hA_bP : ∀ i < N, ∀ j < N, (A.getD i []).getD j 0 < 2 ^ bP :=
      fun i hi j hj ↦ lt_trans (hA_lt i hi j hj) hpbP
    have hperm_lt : NatPermanent A < 2 ^ (N * N + N * bP + 1) :=
      natPermanent_lt_two_pow hA_len hA_bP
    exact advSwap_evalPerm_acc hb1 hb2 hb3 hgs_eval_wf hΨ_unit (length_encModMat N bP p A) _
      (hgs_eval_acc p A hp_pr.pos hpbP hA_len hA_rows hA_bP hperm_lt)
  obtain ⟨α, hα_unit, hloc⟩ :=
    htest_honest Φ₀ δ hΦ₀_unit (Real.sqrt_nonneg _) hMδ_le hΦ₀_acc
  have hhon := L₀.eval_codes_honest hinactRev_cl htestLocal_wf (fun _ ↦ false) (fun _ _ ↦ rfl)
    hinactRev_sem hΦ₀_unit α hα_unit (Real.sqrt_nonneg _) hloc
  have hT_eq : (L₀.T : ℝ) = ((2 ^ L₀.L_T : ℕ) : ℝ) := rfl
  rw [hT_eq] at hhon
  linarith only [hhon, heta_le]

private lemma pp_yqpStar_soundness_pure
    {n W_H advLen inBase outBase N bP s_p s_mat rCoinBase s2RecBase s2ScrBase outWireY
      outStartS2O revWS2O : ℕ}
    {ps : List ℕ} {outStartS2Q revWS2Q : ℕ → ℕ}
    {gs_H inactRevGs testLocalGs revGsS2O : List GateCode} {revGsS2Q : ℕ → List GateCode}
    {mat : List Bool → List (List Bool)} {decidePost : List Bool × ℕ → Bool}
    (L₀ : Stage1Layout) (hhBase : L₀.hBase = 0) (hWH_eq : L₀.W_H = W_H)
    (Y : TwoStageQuantumFamily)
    (hW1_le : n + L₀.W_tot ≤ Y.width n) (hWH_le_W1 : W_H ≤ L₀.W_tot)
    (hadv_le : advLen ≤ W_H) (hin_le : inBase + (bP + N * N * bP) ≤ W_H)
    (hout_le : outBase + bP ≤ W_H)
    (hrc_eq : rCoinBase = n + L₀.W_tot)
    (hrec_eq : s2RecBase = rCoinBase + N * N * s_mat)
    (hscr_eq : s2ScrBase = s2RecBase + ps.length * (N + 1) * bP)
    (hscr_out : s2ScrBase + outStartS2O ≤ outWireY)
    (hout_lt : outWireY < Y.width n)
    (hY_adv : Y.adviceLength n = advLen) (hY_advW : Y.advWire n = n + L₀.advW)
    (hY_outW : Y.outWire n = outWireY)
    (hY_s1 : Y.stage1Gates n = (L₀.codes inactRevGs testLocalGs).map (GateCode.shift n))
    (hY_s2 : Y.stage2Gates n =
      hadamardCodes rCoinBase (N * N * s_mat) ++
      ((List.range (ps.length * (N + 1))).flatMap fun q ↦
        let qGs := (revGsS2Q q).map
          (relabelGate (mapS2QWire n (N * N * s_mat) rCoinBase s2ScrBase (outStartS2Q q) inBase))
        qGs ++
        recordBitsAndUncomputeCodes (n + outBase) (s2RecBase + q * bP) bP
          (gs_H.map (GateCode.shift n)) ++
        qGs.reverse) ++
      revGsS2O.map
        (relabelGate (mapS2OWire n (ps.length * (N + 1) * bP) s2RecBase s2ScrBase
          outStartS2O outWireY)))
    (hgs_H_wf : ∀ g ∈ gs_H, WellFormed W_H g)
    (hinactRev_cl : IsClassical L₀.W_tot inactRevGs)
    (htestLocal_wf : ∀ g ∈ testLocalGs, WellFormed (L₀.W_H + L₀.W_aux) g)
    (hinactRev_sem : ∀ (tBits : Fin L₀.L_T → Bool) (zH : Fin L₀.W_H → Bool),
      classicalRun inactRevGs (glue L₀.eH zH (glue L₀.eT tBits (fun _ ↦ false))) =
        glue L₀.eH zH (glue L₀.eInact
          (fun t : Fin L₀.T ↦ decide (ofBits (List.ofFn tBits) ≤ t.val))
          (glue L₀.eT tBits (fun _ ↦ false))))
    (hN1 : 1 ≤ N) (hps_nodup : ps.Nodup) (hps_prod : 2 ^ (N * N + 1) < ps.prod)
    (hsp_ge : 2 * ps.length ≤ 2 ^ s_p)
    (hps_props : ∀ p ∈ ps,
      p.Prime ∧ 4 * N ^ 3 + 4 < p ∧ p < 2 ^ bP ∧ 4 * N ^ 2 * p ≤ 2 ^ s_mat)
    (hS2Q_bounds : ∀ q < ps.length * (N + 1),
      n + N * N * s_mat < outStartS2Q q ∧ revWS2Q q = outStartS2Q q + (bP + N * N * bP) ∧
      s2ScrBase + outStartS2Q q ≤ Y.width n)
    (hS2Q_cl : ∀ q, IsClassical (revWS2Q q) (revGsS2Q q))
    (hS2Q_sem : ∀ q (X : Fin (revWS2Q q) → Bool),
      (∀ w, n + N * N * s_mat ≤ w → w < outStartS2Q q → readBit X w = false) →
      ∀ c, readBit (classicalRun (revGsS2Q q) X) c =
        if outStartS2Q q ≤ c ∧ c < outStartS2Q q + (bP + N * N * bP) then
          let xs := List.ofFn fun i : Fin (n + N * N * s_mat) ↦ readBit X i.val
          let p := ps.getD (q / (N + 1)) 2
          readBit X c ^^
            (encModMat N bP p (stage2Mat N p (mat (xs.take n)) (q % (N + 1) + 1)
              (decMatOnly N p s_mat (xs.drop n)))).getD (c - outStartS2Q q) false
        else readBit X c)
    (hS2O_b1 : n + ps.length * (N + 1) * bP < outStartS2O)
    (hS2O_b2 : revWS2O = outStartS2O + 1)
    (hS2O_cl : IsClassical revWS2O revGsS2O)
    (hS2O_sem : ∀ (X : Fin revWS2O → Bool),
      (∀ w, n + ps.length * (N + 1) * bP ≤ w → w < outStartS2O → readBit X w = false) →
      ∀ c, readBit (classicalRun revGsS2O X) c =
        if outStartS2O ≤ c ∧ c < outStartS2O + 1 then
          let xs := List.ofFn fun i : Fin (n + ps.length * (N + 1) * bP) ↦ readBit X i.val
          readBit X c ^^
            ([decidePost (xs.take n, stage2DecodePerm N bP ps (xs.drop n))]).getD
              (c - outStartS2O) false
        else readBit X c)
    (htest_sound : ∀ (Φ : Qubits L₀.W_H),
      let nPM := s_p + N * N * s_mat
      let Q (p : ℕ) (A : List (List ℕ)) (y : Fin bP → Bool) :=
        queryOp L₀.W_H inBase outBase bP gs_H (by omega) (encModMat N bP p A) y
      let yTrue (p : ℕ) (A : List (List ℕ)) : Fin bP → Bool :=
        fun j ↦ (BitString.lowBits bP (NatPermanent A % p)).getD j.val false
      let stepLoc :=
        projOutcomes (fun y : Fin (L₀.W_H + L₀.W_aux) → Bool ↦
            y ⟨L₀.W_H + L₀.okOff, by have := L₀.hok; omega⟩ = true) ∘ₗ
          (Circuit.eval (Circuit.ofCodes (L₀.W_H + L₀.W_aux) testLocalGs)).toLinearMap
      (∑ c_pm : Fin nPM → Bool,
          let p := decCoinPrime ps s_p (List.ofFn c_pm)
          let A := decCoinMat N p s_p s_mat (List.ofFn c_pm)
          ‖Q p A (yTrue p A) Φ - Φ‖ ^ 2) ≤
        (2 * (2 : ℝ) ^ nPM) *
          (‖Φ‖ ^ 2 - ‖stepLoc (tensor2 Φ (ket fun _ : Fin L₀.W_aux ↦ false))‖ ^ 2))
    (x : List Bool) (hx : x.length = n) (hmat_len : (mat x).length = N)
    (target : Bool) (htarget : decidePost (x, ZeroOnePermanent (mat x)) = target)
    (ψ : Qubits (Y.adviceLength n)) (hψ_norm : ‖ψ‖ = 1) :
    let M_q := ps.length * (N + 1)
    let ε : ℝ := 8 * (M_q : ℝ) * Real.sqrt ((ps.length : ℝ) / (L₀.T : ℝ))
    ‖Y.stage1AcceptMapAt n x ψ‖ ^ 2 - ε * ‖Y.stage1AcceptMapAt n x ψ‖ ≤
      Y.jointProbAt n x target (pureState ψ) := by
  subst hWH_eq hrc_eq hrec_eq hscr_eq hY_adv
  intro M_q ε
  let nPM := s_p + N * N * s_mat
  let nRC := N * N * s_mat
  let W1 := L₀.W_tot
  let W_Y := Y.width n
  have hgs_H_wf1 : ∀ g ∈ gs_H, WellFormed W1 g :=
    fun g hg ↦ wellFormed_mono hWH_le_W1 (hgs_H_wf g hg)
  have hout_W1 : outBase + bP ≤ W1 := hout_le.trans hWH_le_W1
  have hinW1 : inBase + (bP + N * N * bP) ≤ W1 := hin_le.trans hWH_le_W1
  let Φ_ψ : Qubits L₀.W_H := embedState (blockEmb 0 (by omega)) (fun _ ↦ false) ψ
  have hΦ_ψ_unit : ‖Φ_ψ‖ = 1 := by dsimp [Φ_ψ]; rw [LinearIsometry.norm_map, hψ_norm]
  let V_loc : Qubits W1 :=
    projOutcomes (fun y : Fin W1 → Bool ↦ y ⟨L₀.advW, L₀.h8⟩ = true)
      (Circuit.eval (Circuit.ofCodes W1 (L₀.codes inactRevGs testLocalGs))
        (embedState L₀.eH (fun _ ↦ false) Φ_ψ))
  have hV_eq : Y.stage1AcceptMapAt n x ψ =
      embedState (blockEmb n hW1_le) (inputState W_Y x) V_loc :=
    stage1_shift_factorization L₀ hhBase n W_Y (Y.adviceLength n) hW1_le hadv_le inactRevGs
      testLocalGs (fun g hg ↦ (hinactRev_cl g hg).2) htestLocal_wf Y rfl rfl hY_advW hY_s1
      x hx.le ψ
  have hV_norm : ‖Y.stage1AcceptMapAt n x ψ‖ = ‖V_loc‖ := by
    rw [hV_eq, LinearIsometry.norm_map]
  let Q1 (p : ℕ) (A : List (List ℕ)) (y : Fin bP → Bool) : Qubits W1 →ₗ[ℂ] Qubits W1 :=
    queryOp W1 inBase outBase bP gs_H hout_W1 (encModMat N bP p A) y
  let yTrue (p : ℕ) (A : List (List ℕ)) : Fin bP → Bool :=
    fun j ↦ (BitString.lowBits bP (NatPermanent A % p)).getD j.val false
  let M_H (c_pm : Fin nPM → Bool) : Qubits L₀.W_H →ₗ[ℂ] Qubits L₀.W_H :=
    let p := decCoinPrime ps s_p (List.ofFn c_pm)
    let A := decCoinMat N p s_p s_mat (List.ofFn c_pm)
    queryOp L₀.W_H inBase outBase bP gs_H hout_le (encModMat N bP p A) (yTrue p A)
  let M_1 (c_pm : Fin nPM → Bool) : Qubits W1 →ₗ[ℂ] Qubits W1 :=
    let p := decCoinPrime ps s_p (List.ofFn c_pm)
    let A := decCoinMat N p s_p s_mat (List.ofFn c_pm)
    Q1 p A (yTrue p A)
  have hM_emb (c_pm : Fin nPM → Bool) (bg : Fin W1 → Bool) (Φ : Qubits L₀.W_H) :
      M_1 c_pm (embedState L₀.eH bg Φ) = embedState L₀.eH bg (M_H c_pm Φ) := by
    set p := decCoinPrime ps s_p (List.ofFn c_pm)
    set A := decCoinMat N p s_p s_mat (List.ofFn c_pm)
    have hq := queryOp_embedState (hBase := 0) (W_H := L₀.W_H) (W_tot := W1)
      (by omega) hgs_H_wf (by rw [length_encModMat N bP p A]; exact hin_le) hout_le
      (yTrue p A) bg Φ
    have heH_eq : L₀.eH = blockEmb 0 (by omega) := by
      ext i; simp [hhBase]
    rw [heH_eq]
    simpa only [Nat.zero_add, List.map_id'' GateCode.shift_zero gs_H] using hq
  have htel := L₀.eval_codes_telescope hinactRev_cl htestLocal_wf (fun _ ↦ false)
    (fun _ _ ↦ rfl) hinactRev_sem Φ_ψ M_H M_1 hM_emb (2 * (2 : ℝ) ^ nPM) (by positivity)
    (L₀.lift_local_step_bound htestLocal_wf M_H M_1 hM_emb (2 * (2 : ℝ) ^ nPM) htest_sound)
  have hs1_avg :
      ((2 : ℝ) ^ nPM)⁻¹ * ∑ c_pm : Fin nPM → Bool, ‖M_1 c_pm V_loc - V_loc‖ ^ 2 ≤
        2 / (L₀.T : ℝ) := by
    rw [hΦ_ψ_unit, one_pow, mul_one] at htel
    have h2pm_ne : (2 : ℝ) ^ nPM ≠ 0 := by positivity
    calc
      ((2 : ℝ) ^ nPM)⁻¹ * ∑ c_pm, ‖M_1 c_pm V_loc - V_loc‖ ^ 2
        ≤ ((2 : ℝ) ^ nPM)⁻¹ * (2 * (2 : ℝ) ^ nPM / (L₀.T : ℝ)) :=
          mul_le_mul_of_nonneg_left htel (by positivity)
      _ = 2 / (L₀.T : ℝ) := by field_simp [h2pm_ne]
  let xInS2 (c_R : Fin nRC → Bool) (q : Fin M_q) : List Bool :=
    let pIdx := q.val / (N + 1); let t := q.val % (N + 1)
    let p := ps.getD pIdx 2
    encModMat N bP p (stage2Mat N p (mat x) (t + 1) (decMatOnly N p s_mat (List.ofFn c_R)))
  let yHonS2 (c_R : Fin nRC → Bool) (q : Fin M_q) : Fin bP → Bool :=
    let pIdx := q.val / (N + 1); let t := q.val % (N + 1)
    let p := ps.getD pIdx 2
    yTrue p (stage2Mat N p (mat x) (t + 1) (decMatOnly N p s_mat (List.ofFn c_R)))
  have hqRev_sem (c_R : Fin nRC → Bool) (ys : Fin M_q → (Fin bP → Bool))
      (m : ℕ) (hm : m < M_q) (y : Fin bP → Bool) (Φ : Qubits W1) :
      let bgM : Fin W_Y → Bool :=
        stage2Bg (W_Y := W_Y) (n := n) (rCoinBase := n + W1) (s2RecBase := n + W1 + nRC)
          x c_R ys m hm.le
      let hrec_lt : n + W1 + nRC + m * bP + bP ≤ W_Y := by
        have h1 : (m + 1) * bP ≤ M_q * bP := Nat.mul_le_mul_right bP hm
        rw [Nat.add_mul, Nat.one_mul] at h1; dsimp [M_q, nRC, W1, W_Y] at *; omega
      Circuit.eval
          (Circuit.ofCodes W_Y
            ((revGsS2Q m).map
              (relabelGate (mapS2QWire n nRC (n + W1) (n + W1 + nRC + M_q * bP)
                (outStartS2Q m) inBase))))
          (embedState (blockEmb n hW1_le)
            (glue (blockEmb (n + W1 + nRC + m * bP) hrec_lt) y bgM) Φ) =
        embedState (blockEmb n hW1_le)
          (glue (blockEmb (n + W1 + nRC + m * bP) hrec_lt) y bgM)
          (Circuit.eval (Circuit.ofCodes W1 (xorInCodes inBase (xInS2 c_R ⟨m, hm⟩))) Φ) := by
    obtain ⟨hb1, hb2, hscr_lt⟩ := hS2Q_bounds m hm
    have hF_eq : encModMat N bP (ps.getD (m / (N + 1)) 2)
        (stage2Mat N (ps.getD (m / (N + 1)) 2) (mat ((x ++ List.ofFn c_R).take n))
          (m % (N + 1) + 1) (decMatOnly N (ps.getD (m / (N + 1)) 2) s_mat
            ((x ++ List.ofFn c_R).drop n))) = xInS2 c_R ⟨m, hm⟩ := by
      dsimp only [xInS2]; rw [List.take_left' hx, List.drop_left' hx]
    have hbr := stage2_qRev_sem_bridge hW1_le hinW1 le_rfl le_rfl le_rfl hscr_lt hb1.le hb2
      (hS2Q_cl m)
      (F := fun xs ↦ let p := ps.getD (m / (N + 1)) 2
        encModMat N bP p (stage2Mat N p (mat (xs.take n)) (m % (N + 1) + 1)
          (decMatOnly N p s_mat (xs.drop n))))
      (hS2Q_sem m) x hx c_R ys m hm y Φ (by rw [hF_eq]; exact length_encModMat _ _ _ _)
    dsimp only at hbr
    simpa only [hF_eq] using hbr
  have houtRev_sem (c_R : Fin nRC → Bool) (ys : Fin M_q → (Fin bP → Bool)) := by
    have hdec_eq : stage2DecodePerm N bP ps (flattenRec (yHonS2 c_R)) =
        ZeroOnePermanent (mat x) := by
      refine stage2DecodePerm_eq hps_nodup
        (fun p hp ↦ let h := hps_props p hp; ⟨h.1, by
          have hN3 : N ≤ N ^ 3 := by nlinarith [sq_nonneg N]
          omega⟩)
        hmat_len
        (lt_trans (by simpa [hmat_len] using zeroOnePermanent_lt_two_pow_sq_add_one (mat x))
          hps_prod)
        (fun pIdx ↦ decMatOnly N (ps[pIdx.val]'pIdx.2) s_mat (List.ofFn c_R))
        (flattenRec (yHonS2 c_R)) fun pIdx t ↦ ?_
      have hq_lt : pIdx.val * (N + 1) + t.val < M_q := by
        have h1 : (pIdx.val + 1) * (N + 1) ≤ ps.length * (N + 1) :=
          Nat.mul_le_mul_right _ pIdx.2
        rw [Nat.add_mul, Nat.one_mul] at h1; dsimp [M_q]; omega
      have hdiv : (pIdx.val * (N + 1) + t.val) / (N + 1) = pIdx.val := by
        rw [mul_comm, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt t.2, add_zero]
      have hmod : (pIdx.val * (N + 1) + t.val) % (N + 1) = t.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
      set p := ps[pIdx.val]'pIdx.2
      have hp_getD : ps.getD pIdx.val 2 = p := by simp [p, List.getD_eq_getElem?_getD, pIdx.2]
      obtain ⟨hp_pr, -, hpbP, -⟩ := hps_props p (List.getElem_mem pIdx.2)
      have htake : ((flattenRec (yHonS2 c_R)).drop
            ((pIdx.val * (N + 1) + t.val) * bP)).take bP =
          BitString.lowBits bP (NatPermanent (stage2Mat N p (mat x) (t.val + 1)
            (decMatOnly N p s_mat (List.ofFn c_R))) % p) := by
        apply List.ext_getElem (by
          rw [List.length_take, List.length_drop, length_flattenRec, BitString.length_lowBits]
          have h1 : (pIdx.val * (N + 1) + t.val + 1) * bP ≤ M_q * bP :=
            Nat.mul_le_mul_right _ hq_lt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega)
        intro j hj1 hj2
        have hj : j < bP := by simpa [BitString.length_lowBits] using hj2
        rw [List.getElem_take, List.getElem_drop]
        have hg := getD_flattenRec (yHonS2 c_R) hq_lt hj
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by
            rw [length_flattenRec]
            have h1 : (pIdx.val * (N + 1) + t.val + 1) * bP ≤ M_q * bP :=
              Nat.mul_le_mul_right _ hq_lt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega),
          Option.getD_some] at hg
        rw [hg]; dsimp only [yHonS2, yTrue]
        rw [hdiv, hmod, hp_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2,
          Option.getD_some]
      rw [decRecVal_eq_ofBits_take htake, ofBits_lowBits (lt_trans (Nat.mod_lt _ hp_pr.pos) hpbP)]
    exact stage2_outRev_sem_bridge hW1_le le_rfl le_rfl le_rfl hscr_out hout_lt hS2O_b1.le hS2O_b2
      hS2O_cl
      (outFn := fun xs ↦ decidePost (xs.take n, stage2DecodePerm N bP ps (xs.drop n)))
      hS2O_sem x hx c_R ys (yHonS2 c_R) target
      (by rw [List.take_left' hx, List.drop_left' hx, hdec_eq]; exact htarget)
  have hs2_lb :
      ((2 : ℝ) ^ nRC)⁻¹ *
        ∑ c_R : Fin nRC → Bool,
          ‖applySeq (List.ofFn fun q : Fin M_q ↦
            queryOp W1 inBase outBase bP gs_H hout_W1 (xInS2 c_R q) (yHonS2 c_R q)) V_loc‖ ^ 2 ≤
        Y.jointProbAt n x target (pureState ψ) := by
    rw [Y.jointProbAt_pureState, hV_eq]
    have h := eval_stage2_lower_bound hW1_le hout_W1 le_rfl le_rfl (by omega) hout_lt hgs_H_wf1
      (fun q ↦ (revGsS2Q q).map
        (relabelGate (mapS2QWire n nRC (n + W1) (n + W1 + nRC + M_q * bP)
          (outStartS2Q q) inBase)))
      (fun q hq g hg ↦
        let hb := hS2Q_bounds q hq
        (isClassical_map_relabelGate
          (fun w hw ↦ mapS2QWire_lt hW1_le hinW1 le_rfl le_rfl le_rfl
            hb.2.2 hb.2.1.ge hb.2.1.le hw)
          (fun w₁ hw₁ w₂ hw₂ heq ↦ mapS2QWire_inj hinW1 le_rfl le_rfl le_rfl
            (by omega) (by omega) heq)
          (hS2Q_cl q) g hg).2)
      (revGsS2O.map
        (relabelGate (mapS2OWire n (M_q * bP) (n + W1 + nRC) (n + W1 + nRC + M_q * bP)
          outStartS2O outWireY)))
      x hx xInS2 yHonS2 target hqRev_sem houtRev_sem V_loc
    cases hY_outW.symm
    rw [hY_s2]
    exact h
  have hper_q (q : Fin M_q) :
      ((2 : ℝ) ^ nRC)⁻¹ *
        ∑ c_R : Fin nRC → Bool,
          ‖queryOp W1 inBase outBase bP gs_H hout_W1
              (xInS2 c_R q) (yHonS2 c_R q) V_loc - V_loc‖ ≤
        4 * Real.sqrt ((ps.length : ℝ) / (L₀.T : ℝ)) := by
    have hpIdx_lt : q.val / (N + 1) < ps.length :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr q.2
    let p_idx : Fin ps.length := ⟨q.val / (N + 1), hpIdx_lt⟩
    set p := ps[p_idx.val]'p_idx.2
    have hp_getD : ps.getD p_idx.val 2 = p := by simp [p, List.getD_eq_getElem?_getD, p_idx.2]
    obtain ⟨hp_pr, h4N, -, hsmat_p⟩ := hps_props p (List.getElem_mem p_idx.2)
    set t := q.val % (N + 1)
    have ht_lt : t + 1 < p := by
      have h1 : t < N + 1 := Nat.mod_lt _ (Nat.succ_pos _)
      have hN3 : N ≤ N ^ 3 := by nlinarith [sq_nonneg N]
      omega
    let F (q_p : ℕ) (M : List (List ℕ)) : ℝ := ‖Q1 q_p M (yTrue q_p M) V_loc - V_loc‖ ^ 2
    have hratio := stage2_avg_le_eight_mul_stage1_avg hN1 p_idx hp_pr (Nat.succ_pos t) ht_lt
      hsp_ge hsmat_p (mat x) F (fun _ _ ↦ sq_nonneg _)
    have hsq_avg :
        ((2 : ℝ) ^ nRC)⁻¹ *
          ∑ c_R : Fin nRC → Bool,
            ‖queryOp W1 inBase outBase bP gs_H hout_W1
                (xInS2 c_R q) (yHonS2 c_R q) V_loc - V_loc‖ ^ 2 ≤
          16 * ((ps.length : ℝ) / (L₀.T : ℝ)) := by
      have hlhs_eq :
          ∑ c_R : Fin nRC → Bool,
              ‖queryOp W1 inBase outBase bP gs_H hout_W1
                  (xInS2 c_R q) (yHonS2 c_R q) V_loc - V_loc‖ ^ 2 =
            ∑ c_R : Fin nRC → Bool,
              F p (stage2Mat N p (mat x) (t + 1) (decMatOnly N p s_mat (List.ofFn c_R))) := by
        refine Finset.sum_congr rfl fun c_R _ ↦ ?_
        dsimp only [F, Q1, xInS2, yHonS2]
        rw [show q.val / (N + 1) = p_idx.val from rfl, hp_getD]
      rw [hlhs_eq]
      calc
        ((2 : ℝ) ^ nRC)⁻¹ * _
          ≤ (8 * (ps.length : ℝ)) *
              (((2 : ℝ) ^ nPM)⁻¹ *
                ∑ c_pm : Fin nPM → Bool, ‖M_1 c_pm V_loc - V_loc‖ ^ 2) :=
            hratio
        _ ≤ (8 * (ps.length : ℝ)) * (2 / (L₀.T : ℝ)) :=
            mul_le_mul_of_nonneg_left hs1_avg (by positivity)
        _ = 16 * ((ps.length : ℝ) / (L₀.T : ℝ)) := by ring
    have hcs := sum_sqrt_sq_le (univ : Finset (Fin nRC → Bool))
      (fun c_R ↦ ‖queryOp W1 inBase outBase bP gs_H hout_W1
        (xInS2 c_R q) (yHonS2 c_R q) V_loc - V_loc‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    simp_rw [Real.sqrt_sq (norm_nonneg _)] at hcs
    have hcard_rc : ((univ : Finset (Fin nRC → Bool)).card : ℝ) = (2 : ℝ) ^ nRC := by simp
    rw [hcard_rc] at hcs
    have havg_sq :
        (((2 : ℝ) ^ nRC)⁻¹ * ∑ c_R : Fin nRC → Bool,
          ‖queryOp W1 inBase outBase bP gs_H hout_W1
              (xInS2 c_R q) (yHonS2 c_R q) V_loc - V_loc‖) ^ 2 ≤
          (4 * Real.sqrt ((ps.length : ℝ) / (L₀.T : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have h2rc_ne : (2 : ℝ) ^ nRC ≠ 0 := by positivity
      calc
        (((2 : ℝ) ^ nRC)⁻¹) ^ 2 * (∑ c_R : Fin nRC → Bool,
            ‖queryOp W1 inBase outBase bP gs_H hout_W1
                (xInS2 c_R q) (yHonS2 c_R q) V_loc - V_loc‖) ^ 2
          ≤ (((2 : ℝ) ^ nRC)⁻¹) ^ 2 * ((2 : ℝ) ^ nRC * ∑ c_R : Fin nRC → Bool,
              ‖queryOp W1 inBase outBase bP gs_H hout_W1
                  (xInS2 c_R q) (yHonS2 c_R q) V_loc - V_loc‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ((2 : ℝ) ^ nRC)⁻¹ * ∑ c_R : Fin nRC → Bool,
              ‖queryOp W1 inBase outBase bP gs_H hout_W1
                  (xInS2 c_R q) (yHonS2 c_R q) V_loc - V_loc‖ ^ 2 := by field_simp [h2rc_ne]
        _ ≤ 16 * ((ps.length : ℝ) / (L₀.T : ℝ)) := hsq_avg
        _ = 4 ^ 2 * ((ps.length : ℝ) / (L₀.T : ℝ)) := by norm_num
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp havg_sq
  have havg_lb :
      ‖V_loc‖ ^ 2 - ε * ‖V_loc‖ ≤
        ((2 : ℝ) ^ nRC)⁻¹ *
          ∑ c_R : Fin nRC → Bool,
            ‖applySeq (List.ofFn fun q : Fin M_q ↦
              queryOp W1 inBase outBase bP gs_H hout_W1
                (xInS2 c_R q) (yHonS2 c_R q)) V_loc‖ ^ 2 := by
    have hterm (c_R : Fin nRC → Bool) :
        ‖V_loc‖ ^ 2 -
          2 * ‖V_loc‖ * ∑ q : Fin M_q,
            ‖queryOp W1 inBase outBase bP gs_H hout_W1
                (xInS2 c_R q) (yHonS2 c_R q) V_loc - V_loc‖ ≤
          ‖applySeq (List.ofFn fun q : Fin M_q ↦
            queryOp W1 inBase outBase bP gs_H hout_W1
              (xInS2 c_R q) (yHonS2 c_R q)) V_loc‖ ^ 2 := by
      have h1 := nonUnit_applySeq_sub_sq
        (List.ofFn fun q : Fin M_q ↦
          queryOp W1 inBase outBase bP gs_H hout_W1 (xInS2 c_R q) (yHonS2 c_R q))
        (fun M hM w ↦ by
          obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hM
          exact norm_queryOp_le hout_W1 _ _ w)
        V_loc
      rwa [List.map_ofFn, List.sum_ofFn] at h1
    have hsum_ge := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := (univ : Finset (Fin nRC → Bool))) fun c_R _ ↦ hterm c_R)
      (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ nRC)⁻¹)
    have hlhs_simp :
        ((2 : ℝ) ^ nRC)⁻¹ *
            ∑ c_R : Fin nRC → Bool,
              (‖V_loc‖ ^ 2 -
                2 * ‖V_loc‖ * ∑ q : Fin M_q,
                  ‖queryOp W1 inBase outBase bP gs_H hout_W1
                      (xInS2 c_R q) (yHonS2 c_R q) V_loc - V_loc‖) =
          ‖V_loc‖ ^ 2 - 2 * ‖V_loc‖ *
            ∑ q : Fin M_q,
              ((2 : ℝ) ^ nRC)⁻¹ * ∑ c_R : Fin nRC → Bool,
                ‖queryOp W1 inBase outBase bP gs_H hout_W1
                    (xInS2 c_R q) (yHonS2 c_R q) V_loc - V_loc‖ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm,
        mul_sub, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat,
        inv_mul_cancel₀ (by positivity), one_mul]
      congr 1
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ nRC)⁻¹, mul_assoc]
      congr 1
      exact Finset.mul_sum ..
    have hsum_q :
        ∑ q : Fin M_q,
            ((2 : ℝ) ^ nRC)⁻¹ * ∑ c_R : Fin nRC → Bool,
              ‖queryOp W1 inBase outBase bP gs_H hout_W1
                  (xInS2 c_R q) (yHonS2 c_R q) V_loc - V_loc‖ ≤
          (M_q : ℝ) * (4 * Real.sqrt ((ps.length : ℝ) / (L₀.T : ℝ))) := by
      calc
        _ ≤ ∑ _q : Fin M_q, (4 * Real.sqrt ((ps.length : ℝ) / (L₀.T : ℝ))) :=
            Finset.sum_le_sum fun q _ ↦ hper_q q
        _ = (M_q : ℝ) * (4 * Real.sqrt ((ps.length : ℝ) / (L₀.T : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hlhs_simp] at hsum_ge
    have hmul_v : 0 ≤ 2 * ‖V_loc‖ := by positivity
    have hε_eq :
        2 * ‖V_loc‖ * ((M_q : ℝ) * (4 * Real.sqrt ((ps.length : ℝ) / (L₀.T : ℝ)))) =
        ε * ‖V_loc‖ := by dsimp only [ε]; ring
    nlinarith only [hsum_ge, hsum_q, hmul_v, hε_eq]
  rw [hV_norm]
  exact havg_lb.trans hs2_lb

/-! ### Polynomial-time parameter schedule bundle -/

private lemma exists_pp_param_bundle {N : ℕ → ℕ}
    (hN_poly : ComputableInPolyTime N encUnary encUnary) :
    ∃ (ps : ℕ → List ℕ) (bP s_p s_mat s_r L_T eAmp : ℕ → ℕ),
      ComputableInPolyTime ps encUnary (encList encUnary) ∧
      ComputableInPolyTime bP encUnary encUnary ∧
      ComputableInPolyTime (fun n ↦ N n * N n + N n * bP n + 1) encUnary encUnary ∧
      ComputableInPolyTime s_p encUnary encUnary ∧
      ComputableInPolyTime s_mat encUnary encUnary ∧
      ComputableInPolyTime s_r encUnary encUnary ∧
      ComputableInPolyTime (fun n ↦ (ps n).length * (N n + 1)) encUnary encUnary ∧
      ComputableInPolyTime L_T encUnary encUnary ∧
      ComputableInPolyTime (fun n ↦ 2 ^ L_T n) encUnary encUnary ∧
      ComputableInPolyTime eAmp encUnary encUnary ∧
      ComputableInPolyTime (fun n ↦ bP n + N n * N n * bP n) encUnary encUnary ∧
      ComputableInPolyTime (fun n ↦ N n * N n * s_mat n) encUnary encUnary ∧
      (∀ n, (ps n).Nodup) ∧
      (∀ n, 2 ^ (N n * N n + 1) < (ps n).prod) ∧
      (∀ n, 1 ≤ (ps n).length) ∧
      (∀ n {p : ℕ}, p ∈ ps n →
        p.Prime ∧ 4 * (N n) ^ 3 + 4 < p ∧ p < 2 ^ bP n ∧ 2 * p ≤ 2 ^ s_r n ∧
          4 * (N n) ^ 2 * p ≤ 2 ^ s_mat n) ∧
      (∀ n, 2 * (ps n).length ≤ 2 ^ s_p n) ∧
      (∀ n,
        8 * L_T n + 12 * (N n + 1).size + 2 * (N n * N n + N n * bP n + 1 + 1).size + 48 ≤
          eAmp n) ∧
      (∀ n,
        4 * (8 * (((ps n).length * (N n + 1) : ℕ) : ℝ) *
          Real.sqrt (((ps n).length : ℝ) / ((2 ^ L_T n : ℕ) : ℝ))) ≤ 1 / 10) := by
  let B_crt (n : ℕ) : ℕ := N n * N n + 1
  let L_p (n : ℕ) : ℕ := max 1024 (max (B_crt n) (4 * (N n) ^ 3 + 4))
  let ps (n : ℕ) : List ℕ := crtPrimesPrefix (L_p n) (B_crt n)
  let r_p (n : ℕ) : ℕ := (ps n).length
  let M_crt (n : ℕ) : ℕ := 2 * crtM (L_p n) (B_crt n) + 1
  let bP (n : ℕ) : ℕ := (M_crt n).size
  let bT (n : ℕ) : ℕ := N n * N n + N n * bP n + 1
  let s_p (n : ℕ) : ℕ := (4 * B_crt n + 1).size
  let s_mat (n : ℕ) : ℕ := (4 * (N n) ^ 2 * M_crt n + 1).size
  let s_r (n : ℕ) : ℕ := bP n + 1
  let M_q (n : ℕ) : ℕ := r_p n * (N n + 1)
  let T_base (n : ℕ) : ℕ := 2 * 10 ^ 5 * (B_crt n + 1) ^ 3 * (N n + 1) ^ 2
  let L_T (n : ℕ) : ℕ := (T_base n).size
  let T (n : ℕ) : ℕ := 2 ^ L_T n
  let eAmp (n : ℕ) : ℕ := 8 * L_T n + 12 * (N n + 1).size + 2 * (bT n + 1).size + 48
  have hN2_poly := ComputableInPolyTime.unary_mul' hN_poly hN_poly
  have hBcrt_poly : ComputableInPolyTime B_crt encUnary encUnary :=
    ComputableInPolyTime.unary_add' hN2_poly (.const 1)
  have hLp_poly : ComputableInPolyTime L_p encUnary encUnary := by
    have hN3 : ComputableInPolyTime (fun n ↦ 4 * (N n) ^ 3 + 4) encUnary encUnary := by
      have h : (fun n ↦ 4 * (N n) ^ 3 + 4) = fun n ↦ 4 * (N n * N n * N n) + 4 := by
        funext n; ring
      rw [h]
      exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (.const 4)
          (ComputableInPolyTime.unary_mul' hN2_poly hN_poly)) (.const 4)
    exact computableInPolyTime_max (.const 1024) (computableInPolyTime_max hBcrt_poly hN3)
  have hps_poly : ComputableInPolyTime ps encUnary (encList encUnary) :=
    computableInPolyTime_crtPrimesPrefix hLp_poly hBcrt_poly
  have hrp_poly : ComputableInPolyTime r_p encUnary encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hps_poly
  have hMcrt_poly : ComputableInPolyTime M_crt encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const 2) (computableInPolyTime_crtM hLp_poly hBcrt_poly))
      (.const 1)
  have hbP_poly : ComputableInPolyTime bP encUnary encUnary := computableInPolyTime_size hMcrt_poly
  have hbT_poly : ComputableInPolyTime bT encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hN2_poly
        (ComputableInPolyTime.unary_mul' hN_poly hbP_poly)) (.const 1)
  have hsp_poly : ComputableInPolyTime s_p encUnary encUnary :=
    computableInPolyTime_size (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const 4) hBcrt_poly) (.const 1))
  have hsmat_poly : ComputableInPolyTime s_mat encUnary encUnary := by
    have h : (fun n ↦ 4 * (N n) ^ 2 * M_crt n + 1) =
        fun n ↦ 4 * (N n * N n) * M_crt n + 1 := by funext n; ring
    have h1 : ComputableInPolyTime (fun n ↦ 4 * (N n) ^ 2 * M_crt n + 1) encUnary encUnary := by
      rw [h]
      exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_mul' (.const 4) hN2_poly) hMcrt_poly) (.const 1)
    exact computableInPolyTime_size h1
  have hsr_poly : ComputableInPolyTime s_r encUnary encUnary :=
    ComputableInPolyTime.unary_add' hbP_poly (.const 1)
  have hN1_poly := ComputableInPolyTime.unary_add' hN_poly (.const 1)
  have hMq_poly : ComputableInPolyTime M_q encUnary encUnary :=
    ComputableInPolyTime.unary_mul' hrp_poly hN1_poly
  have hTbase_poly : ComputableInPolyTime T_base encUnary encUnary := by
    have hB1 := ComputableInPolyTime.unary_add' hBcrt_poly (.const 1)
    have hB3 := ComputableInPolyTime.unary_mul' hB1 (ComputableInPolyTime.unary_mul' hB1 hB1)
    have hN1_2 := ComputableInPolyTime.unary_mul' hN1_poly hN1_poly
    have h : T_base = fun n ↦ 2 * 10 ^ 5 * ((B_crt n + 1) * ((B_crt n + 1) * (B_crt n + 1))) *
        ((N n + 1) * (N n + 1)) := by funext n; dsimp [T_base]; ring
    rw [h]
    exact ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (.const (2 * 10 ^ 5)) hB3) hN1_2
  have hLT_poly : ComputableInPolyTime L_T encUnary encUnary :=
    computableInPolyTime_size hTbase_poly
  have hT_poly : ComputableInPolyTime T encUnary encUnary :=
    computableInPolyTime_two_pow_size hTbase_poly
  have heAmp_poly : ComputableInPolyTime eAmp encUnary encUnary := by
    have h1 := computableInPolyTime_size hN1_poly
    have h2 := computableInPolyTime_size (ComputableInPolyTime.unary_add' hbT_poly (.const 1))
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (.const 8) hLT_poly)
          (ComputableInPolyTime.unary_mul' (.const 12) h1))
        (ComputableInPolyTime.unary_mul' (.const 2) h2)) (.const 48)
  have hinLen_poly := ComputableInPolyTime.unary_add' hbP_poly
    (ComputableInPolyTime.unary_mul' hN2_poly hbP_poly)
  have hnRC_poly := ComputableInPolyTime.unary_mul' hN2_poly hsmat_poly
  have hps_prod (n : ℕ) : 2 ^ B_crt n < (ps n).prod :=
    crtPrimesPrefix_prod_gt (le_max_left _ _) (by dsimp [B_crt]; omega)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  have hps_len_pos (n : ℕ) : 1 ≤ r_p n := by
    by_contra h0; have he : ps n = [] := List.eq_nil_of_length_eq_zero (by dsimp [r_p] at h0; omega)
    have hgt := hps_prod n; rw [he, List.prod_nil] at hgt
    have hB1 : 1 ≤ B_crt n := by dsimp [B_crt]; omega
    have : 2 ≤ 2 ^ B_crt n := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hB1
    omega
  have hps_len_le (n : ℕ) : r_p n ≤ B_crt n := length_crtPrimesPrefix_le _ _
  have h4ε (n : ℕ) :
      4 * (8 * ((M_q n : ℕ) : ℝ) * Real.sqrt ((r_p n : ℝ) / ((T n : ℕ) : ℝ))) ≤
        1 / 10 := by
    have hnat : (320 * M_q n) ^ 2 * r_p n ≤ T n := by
      have hrl := hps_len_le n
      have h1 : 320 ^ 2 * (r_p n) ^ 3 ≤ 2 * 10 ^ 5 * (B_crt n + 1) ^ 3 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 3)
      have h2 : (320 * M_q n) ^ 2 * r_p n = 320 ^ 2 * (r_p n) ^ 3 * (N n + 1) ^ 2 := by
        dsimp [M_q]; ring
      have h3 : T_base n < T n := Nat.lt_size_self (T_base n)
      have h4 : 320 ^ 2 * (r_p n) ^ 3 * (N n + 1) ^ 2 ≤ T_base n := by
        dsimp [T_base]; exact Nat.mul_le_mul_right _ h1
      omega
    have hsq :
        (4 * (8 * ((M_q n : ℕ) : ℝ) * Real.sqrt ((r_p n : ℝ) / ((T n : ℕ) : ℝ)))) ^ 2 ≤
          (1 / 10 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hT_pos : (0 : ℝ) < (T n : ℕ) := by exact_mod_cast Nat.two_pow_pos (L_T n)
      have hreal : (320 * (M_q n : ℝ)) ^ 2 * (r_p n : ℝ) ≤ (T n : ℝ) := by
        exact_mod_cast hnat
      rw [div_eq_mul_inv]
      have heq1 : (4 ^ 2 * (8 ^ 2 * (M_q n : ℝ) ^ 2) * ((r_p n : ℝ) * (T n : ℝ)⁻¹)) * 100 =
          ((320 * (M_q n : ℝ)) ^ 2 * (r_p n : ℝ)) * (T n : ℝ)⁻¹ := by ring
      have hle1 : ((320 * (M_q n : ℝ)) ^ 2 * (r_p n : ℝ)) * (T n : ℝ)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ hT_pos, one_mul]; exact hreal
      linarith only [heq1, hle1]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  refine ⟨ps, bP, s_p, s_mat, s_r, L_T, eAmp,
    hps_poly, hbP_poly, hbT_poly, hsp_poly, hsmat_poly, hsr_poly, hMq_poly, hLT_poly, hT_poly,
    heAmp_poly, hinLen_poly, hnRC_poly, fun n ↦ nodup_crtPrimesPrefix _ _, hps_prod, hps_len_pos,
    fun n {p} hp ↦ ?_, fun n ↦ ?_, fun _ ↦ le_rfl, h4ε⟩
  · obtain ⟨hLp_lt, hp_le, hp_pr⟩ :=
      mem_crtPrimes_iff.mp (mem_crtPrimes_of_mem_crtPrimesPrefix hp)
    have h4N : 4 * (N n) ^ 3 + 4 < p :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hLp_lt
    have hp_lt_M : p < M_crt n := by dsimp [M_crt]; omega
    have hpbP : p < 2 ^ bP n := lt_trans hp_lt_M (Nat.lt_size_self (M_crt n))
    have h2p : 2 * p ≤ 2 ^ s_r n := by dsimp [s_r]; rw [pow_succ']; omega
    have hsmat_le : 4 * (N n) ^ 2 * p ≤ 2 ^ s_mat n := by
      have h1 : 4 * (N n) ^ 2 * p ≤ 4 * (N n) ^ 2 * M_crt n := Nat.mul_le_mul_left _ hp_lt_M.le
      exact le_of_lt (lt_of_le_of_lt (by omega) (Nat.lt_size_self _))
    exact ⟨hp_pr, h4N, hpbP, h2p, hsmat_le⟩
  · have h1 := hps_len_le n; dsimp only [r_p] at h1
    have h2 := Nat.lt_size_self (4 * B_crt n + 1); dsimp only [s_p]; omega

/-! ### Main theorem: `PP ⊆ BQP/qpoly → PP ⊆ YQP*` under standard Lean axioms -/

/-- **Unconditional core reduction of Theorem 3.3 (`main.tex:785–800`)**: if
`PP encBits ⊆ BQPQPoly`, then `PP encBits ⊆ YQPStar`, proved strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) via uniform `EvalPerm`, quantum LFKN advice testing
with Fredkin random stopping, and Lipton–CRT Stage-2 evaluation. -/
theorem pp_subset_yqpStar_of_pp_subset_bqpQPoly (hPP : PP encBits ⊆ BQPQPoly) :
    PP encBits ⊆ YQPStar := by
  classical
  intro L hL
  -- 1. Valiant reduction for `L` and `BQP/qpoly` verifier for `fixedPermGELang`.
  obtain ⟨N, mat, decidePost, hN_poly, hmat_poly, hdec_poly, hN1, hmat_len, hL_iff⟩ :=
    exists_pp_zeroOnePermanent_reduction hL
  obtain ⟨U, ψ_U, hψ_unit, hU_dec⟩ := hPP fixedPermGELang_mem_PP
  -- 2. Opaque polynomial-time unary parameter schedules.
  obtain ⟨ps, bP, s_p, s_mat, s_r, L_T, eAmp,
      hps_poly, hbP_poly, hbT_poly, hsp_poly, hsmat_poly, hsr_poly, hMq_poly, hLT_poly, hT_poly,
      heAmp_poly, hinLen_poly, hnRC_poly, hps_nodup, hps_prod, hps_len_pos, hps_mem_props,
      hsp_ge, heAmp_ge, h4ε⟩ := exists_pp_param_bundle hN_poly
  let r_p (n : ℕ) : ℕ := (ps n).length
  let bT (n : ℕ) : ℕ := N n * N n + N n * bP n + 1
  let M_q (n : ℕ) : ℕ := r_p n * (N n + 1)
  let T (n : ℕ) : ℕ := 2 ^ L_T n
  let inLen (n : ℕ) : ℕ := bP n + N n * N n * bP n
  let nRC (n : ℕ) : ℕ := N n * N n * s_mat n
  -- 3. Uniform `EvalPerm` subroutine + advice-block relabeling `advSwap`.
  obtain ⟨W_H, advBase, advLen, inBase, outBase, gs_eval, Ψ_honest, hbounds, hWH_poly,
      hadvBase_poly, hadvLen_poly, hinBase_poly, houtBase_poly, hgs_eval_poly, hgs_eval_wf,
      hΨ_unit, -, hgs_eval_acc⟩ :=
    exists_evalPermSubroutine U ψ_U hψ_unit hU_dec hN_poly hbP_poly hbT_poly heAmp_poly
  let gs_H (n : ℕ) : List GateCode :=
    (gs_eval n).map (relabelGate (advSwap (advBase n) (advLen n)))
  have hgs_H_poly : ComputableInPolyTime gs_H encUnary (encList encGateCode) := by
    have hstep : ComputableInPolyTime
        (fun q : ℕ × GateCode ↦ relabelGate (advSwap (advBase q.1) (advLen q.1)) q.2)
        (encPair encUnary encGateCode) encGateCode :=
      computableInPolyTime_relabelGate (f := fun n w ↦ advSwap (advBase n) (advLen n) w)
        (computableInPolyTime_advSwap (hadvBase_poly.comp (.fst encUnary encUnary))
          (hadvLen_poly.comp (.fst encUnary encUnary)) (.snd encUnary encUnary))
    exact ComputableInPolyTime.mapWithInput hgs_eval_poly hstep
  have hgs_H_wf (n : ℕ) : ∀ g ∈ gs_H n, WellFormed (W_H n) g := by
    intro g hg; obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact wellFormed_relabelGate (fun w hw ↦ advSwap_lt (by have := hbounds n; omega) hw)
      (fun _ _ _ _ h ↦ advSwap_inj h) (hgs_eval_wf n g₀ hg₀)
  -- 4. Instantiate `exists_testOneCircuit` on `gs_H`.
  obtain ⟨W_aux, okOff, testLocalGs, hok_lt, hWaux_poly, hokOff_poly, htestLocal_poly,
      htestLocal_wf, htest_sound, htest_honest⟩ :=
    exists_testOneCircuit hWH_poly hinBase_poly houtBase_poly hN_poly hbP_poly hsp_poly
      hsmat_poly hsr_poly hps_poly hgs_H_poly
      (fun n ↦ by have := hbounds n; omega) (fun n ↦ (hbounds n).2.2) hgs_H_wf
  -- 5. Compile `inactFun` and build `Stage1Layout` `L₀ n` (with `hBase := 0`).
  let inactFun (q : ℕ × List Bool) : List Bool :=
    (List.range (T q.1)).flatMap fun t ↦ [decide (ofBits q.2 ≤ t)]
  have hinactFun_poly : ComputableInPolyTime inactFun (encPair encUnary encBits) encBits := by
    let encIn := encPair encUnary encBits
    have hn : ComputableInPolyTime (fun q : ℕ × List Bool ↦ q.1) encIn encUnary := .fst _ _
    have hstep : ComputableInPolyTime
        (fun r : (ℕ × List Bool) × ℕ ↦ [decide (ofBits r.1.2 ≤ r.2)])
        (encPair encIn encUnary) encBits := by
      have htb := ComputableInPolyTime.bitsToNat.comp
        ((ComputableInPolyTime.fst encIn encUnary).snd')
      have ht := ComputableInPolyTime.unary_to_binary.comp (.snd encIn encUnary)
      exact ComputableInPolyTime.bitsCons (ComputableInPolyTime.binary_le.comp (htb.prod ht))
        (.const [])
    exact ComputableInPolyTime.flatMapToBitsWithInput
      (ComputableInPolyTime.range.comp (hT_poly.comp hn)) hstep
  obtain ⟨outStartI, revWI, revGsI, houtStartI_poly, -, hrevGsI_poly, hI_bounds, hI_cl, -,
      hI_sem⟩ :=
    exists_cleanReversibleFamily (α := ℕ) (enc := encUnary) (nIn := L_T) (nOut := T)
      (F := inactFun) hLT_poly hT_poly hinactFun_poly
  let dummyBase (n : ℕ) : ℕ := W_H n
  let tBase (n : ℕ) : ℕ := 2 * W_H n
  let inactBase (n : ℕ) : ℕ := tBase n + outStartI n
  let auxBase (n : ℕ) : ℕ := inactBase n + T n
  let passBase (n : ℕ) : ℕ := auxBase n + T n * W_aux n
  let andBase (n : ℕ) : ℕ := passBase n + T n
  let advW₀ (n : ℕ) : ℕ := andBase n + T n
  let W1 (n : ℕ) : ℕ := advW₀ n + 1
  let L₀ (n : ℕ) : Stage1Layout :=
    { W_tot := W1 n, hBase := 0, dummyBase := dummyBase n, W_H := W_H n, tBase := tBase n,
      L_T := L_T n, inactBase := inactBase n, auxBase := auxBase n, W_aux := W_aux n,
      okOff := okOff n, passBase := passBase n, andBase := andBase n, advW := advW₀ n,
      h1 := by dsimp [dummyBase]; omega,
      h2 := by dsimp [dummyBase, tBase]; omega,
      h3 := by dsimp [inactBase]; have := (hI_bounds n).1; omega,
      h4 := by dsimp [auxBase, T]; omega,
      h5 := by dsimp [passBase, T]; omega,
      h6 := by dsimp [andBase, T]; omega,
      h7 := by dsimp [advW₀, T]; omega,
      h8 := by dsimp [W1]; omega,
      hok := hok_lt n }
  let inactRevGs (n : ℕ) : List GateCode := (revGsI n).map (GateCode.shift (tBase n))
  have hinactRev_cl (n : ℕ) : IsClassical (W1 n) (inactRevGs n) := by
    have hle : tBase n + revWI n ≤ W1 n := by
      have := (hI_bounds n).2; dsimp [W1, advW₀, andBase, passBase, auxBase, inactBase]; omega
    intro g hg; obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    have hcl := hI_cl n g₀ hg₀
    exact ⟨by cases g₀; exact hcl.1, hcl.2.shift hle⟩
  have hinactRev_sem (n : ℕ) (tBits : Fin (L_T n) → Bool) (zH : Fin (W_H n) → Bool) :
      classicalRun (inactRevGs n) (glue (L₀ n).eH zH (glue (L₀ n).eT tBits (fun _ ↦ false))) =
        glue (L₀ n).eH zH (glue (L₀ n).eInact
          (fun t : Fin (L₀ n).T ↦ decide (ofBits (List.ofFn tBits) ≤ t.val))
          (glue (L₀ n).eT tBits (fun _ ↦ false))) :=
    inactRev_sem_bridge (L₀ n) rfl rfl (hI_bounds n).1.le (hI_bounds n).2.ge
      (by have := (hI_bounds n).2; dsimp [L₀, W1, advW₀, andBase, passBase, auxBase, inactBase]
          omega)
      (hI_cl n) (hI_sem n) tBits zH
  -- 6. Compile Stage-2 reversible subroutines `s2QFun` and `s2OutFun`.
  let s2QFun (r : (ℕ × ℕ) × List Bool) : List Bool :=
    let n := r.1.1; let q := r.1.2
    let xBits := r.2.take n; let rBits := r.2.drop n
    let pIdx := q / (N n + 1); let t := q % (N n + 1)
    let p := (ps n).getD pIdx 2
    encModMat (N n) (bP n) p
      (stage2Mat (N n) p (mat xBits) (t + 1) (decMatOnly (N n) p (s_mat n) rBits))
  have hs2QFun_poly :
      ComputableInPolyTime s2QFun (encPair (encPair encUnary encUnary) encBits) encBits := by
    let encIn := encPair (encPair encUnary encUnary) encBits
    have hn : ComputableInPolyTime (fun r : (ℕ × ℕ) × List Bool ↦ r.1.1) encIn encUnary :=
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits).fst'
    have hq : ComputableInPolyTime (fun r : (ℕ × ℕ) × List Bool ↦ r.1.2) encIn encUnary :=
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits).snd'
    have hbs : ComputableInPolyTime (fun r : (ℕ × ℕ) × List Bool ↦ r.2) encIn encBits :=
      .snd _ _
    have hxBits := ComputableInPolyTime.bitsTakeWithInput hbs hn
    have hrBits := ComputableInPolyTime.bitsDropWithInput hbs hn
    have hN1_c := ComputableInPolyTime.unary_add' (hN_poly.comp hn) (.const 1)
    have hpIdx := ComputableInPolyTime.unary_div.comp (hq.prod hN1_c)
    have ht := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mod.comp (hq.prod hN1_c))
      (.const 1)
    have hp := ComputableInPolyTime.listGetDWithInput (hps_poly.comp hn) hpIdx 2
    have hR := computableInPolyTime_decMatOnly (hN_poly.comp hn) hp (hsmat_poly.comp hn) hrBits
    have hM := computableInPolyTime_stage2Mat (hN_poly.comp hn) hp (hmat_poly.comp hxBits) ht hR
    exact computableInPolyTime_encModMat (hN_poly.comp hn) (hbP_poly.comp hn)
      (ComputableInPolyTime.unary_to_binary.comp hp) hM
  obtain ⟨outStartS2Q, revWS2Q, revGsS2Q, houtStartS2Q_poly, -, hrevGsS2Q_poly, hS2Q_bounds,
      hS2Q_cl, -, hS2Q_sem⟩ :=
    exists_cleanReversibleFamily (α := ℕ × ℕ) (enc := encPair encUnary encUnary)
      (nIn := fun p ↦ p.1 + nRC p.1) (nOut := fun p ↦ inLen p.1) (F := s2QFun)
      (ComputableInPolyTime.unary_add' (.fst encUnary encUnary)
        (hnRC_poly.comp (.fst encUnary encUnary)))
      (hinLen_poly.comp (.fst encUnary encUnary)) hs2QFun_poly
  let s2OutFun (r : ℕ × List Bool) : List Bool :=
    let n := r.1
    let xBits := r.2.take n; let recBits := r.2.drop n
    [decidePost (xBits, stage2DecodePerm (N n) (bP n) (ps n) recBits)]
  have hs2OutFun_poly : ComputableInPolyTime s2OutFun (encPair encUnary encBits) encBits := by
    let encIn := encPair encUnary encBits
    have hn : ComputableInPolyTime (fun r : ℕ × List Bool ↦ r.1) encIn encUnary := .fst _ _
    have hbs : ComputableInPolyTime (fun r : ℕ × List Bool ↦ r.2) encIn encBits := .snd _ _
    have hxBits := ComputableInPolyTime.bitsTakeWithInput hbs hn
    have hrecBits := ComputableInPolyTime.bitsDropWithInput hbs hn
    have hperm := computableInPolyTime_stage2DecodePerm (hN_poly.comp hn) (hbP_poly.comp hn)
      (hps_poly.comp hn) hrecBits
    exact ComputableInPolyTime.bitsCons (hdec_poly.comp (hxBits.prod hperm)) (.const [])
  obtain ⟨outStartS2O, revWS2O, revGsS2O, houtStartS2O_poly, -, hrevGsS2O_poly, hS2O_bounds,
      hS2O_cl, -, hS2O_sem⟩ :=
    exists_cleanReversibleFamily (α := ℕ) (enc := encUnary)
      (nIn := fun n ↦ n + M_q n * bP n) (nOut := fun _ ↦ 1) (F := s2OutFun)
      (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
        (ComputableInPolyTime.unary_mul' hMq_poly hbP_poly))
      (.const 1) hs2OutFun_poly
  -- 7. Full `YQP*` wire layout and `TwoStageQuantumFamily` `Y`.
  let rCoinBase (n : ℕ) : ℕ := n + W1 n
  let s2RecBase (n : ℕ) : ℕ := rCoinBase n + nRC n
  let maxScrS2Q (n : ℕ) : ℕ := ((List.range (M_q n)).map fun q ↦ outStartS2Q (n, q)).sum
  let s2ScrBase (n : ℕ) : ℕ := s2RecBase n + M_q n * bP n
  let outWireY (n : ℕ) : ℕ := s2ScrBase n + maxScrS2Q n + outStartS2O n + 1
  let W_Y (n : ℕ) : ℕ := outWireY n + 1
  let s2StepGs (n q : ℕ) : List GateCode :=
    let qGs := (revGsS2Q (n, q)).map
      (relabelGate (mapS2QWire n (nRC n) (rCoinBase n) (s2ScrBase n)
        (outStartS2Q (n, q)) (inBase n)))
    qGs ++
    recordBitsAndUncomputeCodes (n + outBase n) (s2RecBase n + q * bP n) (bP n)
      ((gs_H n).map (GateCode.shift n)) ++
    qGs.reverse
  let stage1GsY (n : ℕ) : List GateCode :=
    ((L₀ n).codes (inactRevGs n) (testLocalGs n)).map (GateCode.shift n)
  let stage2GsY (n : ℕ) : List GateCode :=
    hadamardCodes (rCoinBase n) (nRC n) ++
    (List.range (M_q n)).flatMap (s2StepGs n) ++
    (revGsS2O n).map
      (relabelGate (mapS2OWire n (M_q n * bP n) (s2RecBase n) (s2ScrBase n)
        (outStartS2O n) (outWireY n)))
  have hmaxScrS2Q_le (n q : ℕ) (hq : q < M_q n) : outStartS2Q (n, q) ≤ maxScrS2Q n :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)
  have hmaxScrS2Q_poly : ComputableInPolyTime maxScrS2Q encUnary encUnary := by
    have hflat : ComputableInPolyTime
        (fun n ↦ (List.range (M_q n)).flatMap fun q ↦ encUnary (outStartS2Q (n, q)))
        encUnary encBits :=
      ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.range.comp hMq_poly)
        ((ComputableInPolyTime.of_eq (f := encUnary) (encOut := encBits) fun _ ↦ rfl).comp
          houtStartS2Q_poly)
    convert ComputableInPolyTime.length_bits.comp hflat using 1
    funext n; simp [maxScrS2Q, List.length_flatMap, Turing.MultiTapeTM.encUnary_apply]
  have htBase_poly : ComputableInPolyTime tBase encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (.const 2) hWH_poly
  have hinactBase_poly : ComputableInPolyTime inactBase encUnary encUnary :=
    ComputableInPolyTime.unary_add' htBase_poly houtStartI_poly
  have hauxBase_poly : ComputableInPolyTime auxBase encUnary encUnary :=
    ComputableInPolyTime.unary_add' hinactBase_poly hT_poly
  have hpassBase_poly : ComputableInPolyTime passBase encUnary encUnary :=
    ComputableInPolyTime.unary_add' hauxBase_poly
      (ComputableInPolyTime.unary_mul' hT_poly hWaux_poly)
  have handBase_poly : ComputableInPolyTime andBase encUnary encUnary :=
    ComputableInPolyTime.unary_add' hpassBase_poly hT_poly
  have hadvW₀_poly : ComputableInPolyTime advW₀ encUnary encUnary :=
    ComputableInPolyTime.unary_add' handBase_poly hT_poly
  have hW1_poly : ComputableInPolyTime W1 encUnary encUnary :=
    ComputableInPolyTime.unary_add' hadvW₀_poly (.const 1)
  have hrCoinBase_poly : ComputableInPolyTime rCoinBase encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' hW1_poly
  have hs2RecBase_poly : ComputableInPolyTime s2RecBase encUnary encUnary :=
    ComputableInPolyTime.unary_add' hrCoinBase_poly hnRC_poly
  have hs2ScrBase_poly : ComputableInPolyTime s2ScrBase encUnary encUnary :=
    ComputableInPolyTime.unary_add' hs2RecBase_poly
      (ComputableInPolyTime.unary_mul' hMq_poly hbP_poly)
  have houtWireY_poly : ComputableInPolyTime outWireY encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hs2ScrBase_poly hmaxScrS2Q_poly) houtStartS2O_poly)
      (.const 1)
  have hWY_poly : ComputableInPolyTime W_Y encUnary encUnary :=
    ComputableInPolyTime.unary_add' houtWireY_poly (.const 1)
  have hstage1_poly : ComputableInPolyTime stage1GsY encUnary (encList encGateCode) :=
    computableInPolyTime_stage1_shifted hWH_poly htBase_poly hLT_poly hinactBase_poly hauxBase_poly
      hWaux_poly hokOff_poly hpassBase_poly handBase_poly hadvW₀_poly hT_poly hrevGsI_poly
      htestLocal_poly
  have hstage2_poly : ComputableInPolyTime stage2GsY encUnary (encList encGateCode) :=
    computableInPolyTime_stage2_full hinBase_poly houtBase_poly hbP_poly hnRC_poly hMq_poly
      hrCoinBase_poly hs2RecBase_poly hs2ScrBase_poly houtWireY_poly houtStartS2Q_poly
      houtStartS2O_poly hgs_H_poly hrevGsS2Q_poly hrevGsS2O_poly
  -- Well-formedness of `stage1GsY` and `stage2GsY`.
  have hW1_le_all (n : ℕ) : n + W1 n ≤ W_Y n := by
    dsimp [W_Y, outWireY, s2ScrBase, s2RecBase, rCoinBase]; omega
  have hWH_le_W1_all (n : ℕ) : W_H n ≤ W1 n := by
    dsimp [W1, advW₀, andBase, passBase, auxBase, inactBase, tBase]; omega
  have hwf_s1 (n : ℕ) : ∀ g ∈ stage1GsY n, WellFormed (W_Y n) g := by
    intro g hg; obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact ((L₀ n).wellFormed_codes (fun g' hg' ↦ (hinactRev_cl n g' hg').2)
      (htestLocal_wf n) g₀ hg₀).shift (hW1_le_all n)
  have hwf_s2 (n : ℕ) : ∀ g ∈ stage2GsY n, WellFormed (W_Y n) g := by
    intro g hg
    simp only [stage2GsY, List.mem_append, List.mem_flatMap, List.mem_range] at hg
    have hH := hbounds n; have hW1l := hW1_le_all n; have hWHl := hWH_le_W1_all n
    have hinW1 : inBase n + inLen n ≤ W1 n := by dsimp [inLen]; omega
    rcases hg with ((hg | ⟨q, hq, hg⟩) | hg)
    · exact wellFormed_hadamardCodes (by dsimp [W_Y, outWireY, s2ScrBase, s2RecBase]; omega) g hg
    · dsimp only [s2StepGs] at hg
      simp only [List.mem_append, List.mem_reverse] at hg
      have hb := hS2Q_bounds (n, q); dsimp only at hb
      have hm := hmaxScrS2Q_le n q hq
      have hqcl : IsClassical (W_Y n)
          ((revGsS2Q (n, q)).map (relabelGate (mapS2QWire n (nRC n) (rCoinBase n) (s2ScrBase n)
            (outStartS2Q (n, q)) (inBase n)))) :=
        isClassical_map_relabelGate
          (fun w hw ↦ mapS2QWire_lt hW1l hinW1 le_rfl le_rfl le_rfl
            (by dsimp [W_Y, outWireY, s2ScrBase, s2RecBase, rCoinBase]; omega) hb.2.ge hb.2.le hw)
          (fun w₁ hw₁ w₂ hw₂ heq ↦ mapS2QWire_inj hinW1 le_rfl le_rfl le_rfl
            (by omega) (by omega) heq)
          (hS2Q_cl (n, q))
      rcases hg with (hg | hg) | hg
      · exact (hqcl g hg).2
      · have hqmul : (q + 1) * bP n ≤ M_q n * bP n := Nat.mul_le_mul_right (bP n) hq
        rw [Nat.add_mul, Nat.one_mul] at hqmul
        have hgs_sh : ∀ g' ∈ (gs_H n).map (GateCode.shift n), WellFormed (n + W1 n) g' := by
          intro g' hg'; obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'
          exact (hgs_H_wf n g₀ hg₀).shift (by omega)
        exact wellFormed_recordBitsAndUncomputeCodes hW1l (by omega)
          (by dsimp [s2RecBase, rCoinBase]; omega) (by dsimp [W_Y, outWireY, s2ScrBase]; omega)
          hgs_sh g hg
      · exact (hqcl g hg).2
    · have hb := hS2O_bounds n
      exact (isClassical_map_relabelGate
        (fun _ _ ↦ mapS2OWire_lt hW1l le_rfl
          (by dsimp [outWireY, s2ScrBase, s2RecBase, rCoinBase]; omega) (by dsimp [W_Y]; omega))
        (fun w₁ hw₁ w₂ hw₂ heq ↦ mapS2OWire_inj le_rfl le_rfl le_rfl
          (by dsimp [outWireY, s2ScrBase, s2RecBase, rCoinBase]; omega)
          (by omega) (by omega) heq)
        (hS2O_cl n) g hg).2
  obtain ⟨Y, hY_ob, hY_W, hY_adv, hY_advW, hY_outW, hY_s1, hY_s2⟩ :
      ∃ Y : TwoStageQuantumFamily,
        Y.IsInputObliviousStage1 ∧
        (∀ n, Y.width n = W_Y n) ∧
        (∀ n, Y.adviceLength n = advLen n) ∧
        (∀ n, Y.advWire n = n + advW₀ n) ∧
        (∀ n, Y.outWire n = outWireY n) ∧
        (∀ n, Y.stage1Gates n = stage1GsY n) ∧
        (∀ n, Y.stage2Gates n = stage2GsY n) := by
    let Y₀ : TwoStageQuantumFamily :=
      { width := W_Y, adviceLength := advLen, advWire := fun n ↦ n + advW₀ n,
        outWire := outWireY,
        stage1Gates := stage1GsY, stage2Gates := stage2GsY,
        computableInPolyTime_width := hWY_poly, computableInPolyTime_adviceLength := hadvLen_poly,
        computableInPolyTime_advWire := ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
          hadvW₀_poly,
        computableInPolyTime_outWire := houtWireY_poly,
        computableInPolyTime_stage1Gates := hstage1_poly,
        computableInPolyTime_stage2Gates := hstage2_poly,
        add_adviceLength_le := fun n ↦ by
          have := hbounds n; have := hW1_le_all n; have := hWH_le_W1_all n; omega,
        advWire_lt := fun n ↦ by have h1 := hW1_le_all n; dsimp [W1] at h1; omega,
        outWire_lt := fun n ↦ by dsimp [W_Y]; omega,
        wellFormed_stage1 := hwf_s1, wellFormed_stage2 := hwf_s2 }
    refine ⟨Y₀, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
      fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine ⟨fun n ↦ by dsimp [Y₀]; omega, fun n g hg w hw ↦ ?_⟩
    dsimp only [Y₀, stage1GsY] at hg
    obtain ⟨g₀, -, rfl⟩ := List.mem_map.mp hg
    rcases g₀ with ⟨b, t, cs⟩
    simp only [GateCode.shift, List.mem_cons, List.mem_map] at hw
    rcases hw with rfl | ⟨c, -, rfl⟩ <;> omega
  -- 8. Prove `Y.IsYQPVerifier L` (Completeness & Soundness).
  refine ⟨Y, hY_ob, ⟨fun n ↦ ?_, fun x ρ hρ hadv_ge ↦ ?_⟩⟩
  · -- **Completeness**: honest product advice `pureState (Ψ_honest n)` passes with `≥ 9 / 10`.
    have hunit_cast : ∀ {k : ℕ} (hk : k = advLen n), ‖hk.symm ▸ Ψ_honest n‖ = 1 := by
      rintro _ rfl; exact hΨ_unit n
    refine ⟨pureState ((hY_adv n).symm ▸ Ψ_honest n),
      isDensityMatrix_pureState (hunit_cast (hY_adv n)), fun x hx ↦ ?_⟩
    exact pp_yqpStar_completeness_at (gs_eval := gs_eval n) (gs_H := gs_H n)
      (inactRevGs := inactRevGs n) (testLocalGs := testLocalGs n)
      (L₀ n) rfl rfl Y (by rw [hY_W n]; exact hW1_le_all n) (hY_adv n) (hY_advW n) (hY_s1 n)
      (hbounds n).1 (hbounds n).2.1 (hbounds n).2.2 rfl (hgs_eval_wf n) (hinactRev_cl n)
      (htestLocal_wf n) (hinactRev_sem n) (hN1 n)
      (fun p hp ↦ let h := hps_mem_props n hp; ⟨h.1, h.2.1, h.2.2.1⟩) rfl (heAmp_ge n)
      (hΨ_unit n)
      (hgs_eval_acc n) (htest_honest n (hN1 n) (hps_len_pos n)
        (fun p hp ↦ let h := hps_mem_props n hp; ⟨h.1, by omega, h.2.2.1⟩)) x hx
  · -- **Soundness**: lift per-pure-state additive lower bound via `condOutProbAt_ge_nine_tenths`.
    set n := x.length
    refine condOutProbAt_ge_nine_tenths_of_pure_bounds Y n x (decide (x ∈ L)) (by positivity)
      (h4ε n) (fun ψ hψ_norm ↦ ?_) hρ hadv_ge
    exact pp_yqpStar_soundness_pure (gs_H := gs_H n) (inactRevGs := inactRevGs n)
      (testLocalGs := testLocalGs n) (revGsS2Q := fun q ↦ revGsS2Q (n, q))
      (revGsS2O := revGsS2O n) (outStartS2Q := fun q ↦ outStartS2Q (n, q))
      (revWS2Q := fun q ↦ revWS2Q (n, q))
      (L₀ n) rfl rfl Y (by rw [hY_W n]; exact hW1_le_all n) (hWH_le_W1_all n)
      (by have := hbounds n; dsimp [L₀]; omega) (by have := hbounds n; dsimp [L₀]; omega)
      (hbounds n).2.2 rfl rfl rfl
      (by dsimp [outWireY, s2ScrBase, s2RecBase, rCoinBase, W1, L₀, nRC, M_q, r_p]; omega)
      (by rw [hY_W n]; dsimp [W_Y]; omega)
      (hY_adv n) (hY_advW n) (hY_outW n) (hY_s1 n) (hY_s2 n) (hgs_H_wf n) (hinactRev_cl n)
      (htestLocal_wf n) (hinactRev_sem n)
      (hN1 n) (hps_nodup n) (hps_prod n) (hsp_ge n)
      (fun p hp ↦ let h := hps_mem_props n hp; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩)
      (fun q hq ↦ let hb := hS2Q_bounds (n, q); let hm := hmaxScrS2Q_le n q hq
        ⟨hb.1, hb.2, by
          rw [hY_W n]
          dsimp [W_Y, outWireY, s2ScrBase, s2RecBase, rCoinBase, W1, L₀, nRC, M_q, r_p, inLen]
            at hb hm ⊢
          omega⟩)
      (fun q ↦ hS2Q_cl (n, q)) (fun q ↦ hS2Q_sem (n, q))
      (hS2O_bounds n).1 (hS2O_bounds n).2 (hS2O_cl n) (hS2O_sem n)
      (htest_sound n (hN1 n) (hps_len_pos n)
        (fun p hp ↦ let h := hps_mem_props n hp; ⟨h.1, by omega, h.2.2.1, h.2.2.2.1⟩))
      x rfl (hmat_len x) (decide (x ∈ L))
      (by rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact (hL_iff x).symm) ψ hψ_norm

end Papers.arxiv_2403_09994
