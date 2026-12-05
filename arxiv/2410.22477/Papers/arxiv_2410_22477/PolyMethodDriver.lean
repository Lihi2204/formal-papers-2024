module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.PolyMethodPhaseB
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Word-RAM Polynomial-Method Driver (`PolyMethodDriver`)

This module composes Phase A (`initPolyProg`), Phase B (`s`-block `Code.loop` of
`blockFillYProg → DenseMatMul.code → blockScanProg` analyzed via `ExecWithin.loop_potential`),
and Phase C (`finishPolyProg`) into a single uniform, width-blind, deterministic standard-basis
Word-RAM subroutine shared by Theorem 1.3 (average-case OV) and Theorem 1.5 (average-case CP).

## Main results

* `polyMethodCode_spec`: uniform width-blind `Code .standard R` taking `(n, d, sX)` in registers
  with exact worst-case runtime bound and exact OV/CP correctness under the good event.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage
open scoped BigOperators

/-! ### 1. Main Shared Engine Theorem (`polyMethodCode_spec`) -/

/-- **Shared Polynomial-Method Word-RAM Kernel**: for any `isCP : Bool` and fixed positive
divisors `(K_q, K_s, K_b, tNum, tDen)`, constructs a single uniform, width-blind `Code .standard R`
taking `(n, d, sX)` in `(nReg, dReg, sXReg)` with input `vecPairInput X Y` at `[0, 3 + 2 * n * d)`
that unconditionally terminates in `O(polyMethodTime ...)` steps and places the exact OV/CP halt
word in `retReg`. -/
theorem polyMethodCode_spec (isCP : Bool) (K_q K_s K_b tNum tDen : ℕ) :
    ∃ R C : ℕ, ∃ (nReg dReg sXReg retReg : Fin R) (code : Code .standard R),
      nReg ≠ dReg ∧ nReg ≠ sXReg ∧ dReg ≠ sXReg ∧ ¬code.ReadsWidth ∧
      ∀ (W n d sX : ℕ) (X Y : Fin n → Fin d → Bool) (x : Data R),
        0 < K_q → 0 < K_s → 0 < K_b → 0 < tDen →
        x.Bounded W →
        x.regs nReg = n → x.regs dReg = d → x.regs sXReg = sX →
        (∀ a < 3 + 2 * (n * d), x.mem a = (Memory.State.init (vecPairInput X Y)).mem a) →
        let ep := expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX
        let st := expectedLoopState K_q K_s K_b tNum tDen isCP n d sX (3 + 2 * (n * d))
        let B := 2 * ep.aNat * ep.q + ep.bNat + 1
        st.M_tot ^ 10 ≤ st.N → 10 ^ 50 ≤ st.N →
        Fits W (2 * (st.b + 4 * MemoryWindow.dynamicWindowSize 128 st.S_param) +
          16 * (st.s + 1) * B ^ (st.q + 1) + 10 * Nat.clog 4 st.M_tot + 4 * st.d4 +
          2 * sX * sX + 2 * sX + 2 * (n * n * d) + 4 * (n * n) + 2 * (tNum * d) + tNum + tDen +
          4 * n + 4 * d + 4 * st.N + 4 * st.q + K_q + K_s + K_b + 64) →
        ∃ y, ExecWithin W code x y
          (C * polyMethodTime n d st.D st.q st.M_tot st.N st.s ep.budget st.S_param) ∧
          y.Bounded W ∧
          (isCP = false →
            ovTotalHits st.s (ovEstShift n d sX) st.q X Y ≤ ep.budget →
            ovAccepts (X, Y) (decodeOVOutput n (y.regs retReg))) ∧
          (isCP = true → ∀ (hn : 0 < n),
            let tMax := (tNum * d) / tDen
            2 * tMax ≤ d →
            cpTotalHits st.s st.q tMax X Y ≤ ep.budget →
            (∃ i j : Fin n, hammingDist (X i) (Y j) ≤ tMax) →
            cpAccepts (X, Y) (decodeCPOutput hn (y.regs retReg))) := by
  obtain ⟨nInit, CInit, emitInit, hInit⟩ := initPolyProg_realizes K_q K_s K_b tNum tDen isCP
  obtain ⟨nFill, CFill, emitFill, hFill⟩ := blockFillYProg_realizes isCP
  obtain ⟨nScan, CScan, emitScan, hScan⟩ := blockScanProg_realizes isCP
  obtain ⟨nFin, CFin, emitFin, hFin⟩ := finishPolyProg_realizes isCP
  -- Disjoint register banks
  let rCtrl : ℕ := 8
  let rState : ℕ := 15
  let rInit : ℕ := 1 + 3 + (15 + nInit + 1)
  let rFill : ℕ := 1 + 16 + (1 + nFill + 1)
  let rDM : ℕ := 170
  let rScan : ℕ := 1 + 17 + (1 + nScan + 1)
  let rFin : ℕ := 1 + 15 + (1 + nFin + 1)
  let R : ℕ := rCtrl + rState + rInit + rFill + rDM + rScan + rFin
  let nReg : Fin R := ⟨0, by omega⟩
  let dReg : Fin R := ⟨1, by omega⟩
  let sXReg : Fin R := ⟨2, by omega⟩
  let frSaveReg : Fin R := ⟨3, by omega⟩
  let nSqReg : Fin R := ⟨4, by omega⟩
  let blkReg : Fin R := ⟨5, by omega⟩
  let oneReg : Fin R := ⟨6, by omega⟩
  let retReg : Fin R := ⟨7, by omega⟩
  let stateReg : Fin 15 → Fin R := fun i => ⟨rCtrl + i.val, by omega⟩
  let offInit : ℕ := rCtrl + rState
  let offFill : ℕ := offInit + rInit
  let offDM : ℕ := offFill + rFill
  let offScan : ℕ := offDM + rDM
  let offFin : ℕ := offScan + rScan
  let initBank : Fin rInit → Fin R := fun i => ⟨offInit + i.val, by omega⟩
  let fillBank : Fin rFill → Fin R := fun i => ⟨offFill + i.val, by omega⟩
  let dmBank : Fin rDM → Fin R := fun i => ⟨offDM + i.val, by omega⟩
  let scanBank : Fin rScan → Fin R := fun i => ⟨offScan + i.val, by omega⟩
  let finBank : Fin rFin → Fin R := fun i => ⟨offFin + i.val, by omega⟩
  let initFr : Fin rInit := ⟨0, by omega⟩
  let initSrc : Fin 3 → Fin rInit := fun i => ⟨1 + i.val, by omega⟩
  let initTmp : Fin (15 + nInit + 1) → Fin rInit := fun j => ⟨4 + j.val, by omega⟩
  let initOut : Fin 15 → Fin rInit := fun i => initTmp (Fin.castAdd (nInit + 1) i)
  let initCode : Code .standard rInit :=
    (emitInit initFr initSrc initTmp).mapSimulates .exactStandard
  let fillFr : Fin rFill := ⟨0, by omega⟩
  let fillSrc : Fin 16 → Fin rFill := fun i => ⟨1 + i.val, by omega⟩
  let fillTmp : Fin (1 + nFill + 1) → Fin rFill := fun j => ⟨1 + (15 + 1) + j.val, by omega⟩
  let fillCode : Code .standard rFill :=
    (emitFill fillFr fillSrc fillTmp).mapSimulates .exactStandard
  let scanFr : Fin rScan := ⟨0, by omega⟩
  let scanSrc : Fin 17 → Fin rScan := fun i => ⟨1 + i.val, by omega⟩
  let scanTmp : Fin (1 + nScan + 1) → Fin rScan :=
    fun j => ⟨1 + (15 + (1 + 1)) + j.val, by omega⟩
  let scanCode : Code .standard rScan :=
    (emitScan scanFr scanSrc scanTmp).mapSimulates .exactStandard
  let finFr : Fin rFin := ⟨0, by omega⟩
  let finSrc : Fin 15 → Fin rFin := fun i => ⟨1 + i.val, by omega⟩
  let finTmp : Fin (1 + nFin + 1) → Fin rFin := fun j => ⟨16 + j.val, by omega⟩
  let finOut : Fin rFin := finTmp (Fin.castAdd (nFin + 1) (0 : Fin 1))
  let finCode : Code .standard rFin :=
    (emitFin finFr finSrc finTmp).mapSimulates .exactStandard
  -- Phase A, Phase B, Phase C assembly
  let phaseAPrep : Code .standard R :=
    .seq (.op (.const blkReg 0)) <|
    .seq (.op (.const oneReg 1)) <|
    .seq (.op (.load (initBank initFr) blkReg)) <|
    .seq (.op (.bin .add (initBank initFr) (initBank initFr) oneReg)) <|
    .seq (.op (.copy (initBank (initSrc 0)) nReg)) <|
    .seq (.op (.copy (initBank (initSrc 1)) dReg))
         (.op (.copy (initBank (initSrc 2)) sXReg))
  let phaseACode : Code .standard R :=
    .seq phaseAPrep <|
    .seq (initCode.rename initBank) <|
    .seq (copyVec stateReg (fun i => initBank (initOut i))) <|
    .seq (.op (.copy frSaveReg (initBank initFr))) <|
    .seq (.op (.bin .mul nSqReg (stateReg 6) (stateReg 6)))
         (.op (.const blkReg 0))
  let loopBody : Code .standard R :=
    .seq (.op (.copy (fillBank fillFr) frSaveReg)) <|
    .seq (copyVec (fun i : Fin 15 => fillBank (fillSrc ⟨i.val, by omega⟩)) stateReg) <|
    .seq (.op (.copy (fillBank (fillSrc ⟨15, by omega⟩)) blkReg)) <|
    .seq (fillCode.rename fillBank) <|
    .seq (.op (.copy (dmBank DenseMatMul.baseReg) (stateReg 11))) <|
    .seq (.op (.copy (dmBank DenseMatMul.sizeParam) (stateReg 12))) <|
    .seq (DenseMatMul.code.rename dmBank) <|
    .seq (.op (.bin .add (scanBank scanFr) (dmBank DenseMatMul.outReg) nSqReg)) <|
    .seq (copyVec (fun i : Fin 15 => scanBank (scanSrc ⟨i.val, by omega⟩)) stateReg) <|
    .seq (.op (.copy (scanBank (scanSrc ⟨15, by omega⟩)) blkReg)) <|
    .seq (.op (.copy (scanBank (scanSrc ⟨16, by omega⟩)) (dmBank DenseMatMul.outReg))) <|
    .seq (scanCode.rename scanBank)
         (.op (.bin .add blkReg blkReg oneReg))
  let phaseBCode : Code .standard R := .loop (.lt blkReg (stateReg 7)) loopBody
  let phaseCCode : Code .standard R :=
    .seq (.op (.copy (finBank finFr) frSaveReg)) <|
    .seq (copyVec (fun i : Fin 15 => finBank (finSrc i)) stateReg) <|
    .seq (finCode.rename finBank)
         (.op (.copy retReg (finBank finOut)))
  let fullCode : Code .standard R := .seq phaseACode (.seq phaseBCode phaseCCode)
  -- Injectivity & width-blindness
  have hstate_inj : stateReg.Injective := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; simp [stateReg] at this; omega)
  have hinit_inj : initBank.Injective := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; simp [initBank] at this; omega)
  have hfill_inj : fillBank.Injective := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; simp [fillBank] at this; omega)
  have hdm_inj : dmBank.Injective := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; simp [dmBank] at this; omega)
  have hscan_inj : scanBank.Injective := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; simp [scanBank] at this; omega)
  have hfin_inj : finBank.Injective := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; simp [finBank] at this; omega)
  have hnw_init : ¬initCode.ReadsWidth := fun hr =>
    (hInit initFr initSrc initTmp
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [initTmp] at this; omega))
      (fun i j h => by have := congrArg Fin.val h; simp [initSrc, initTmp] at this; omega)
      (fun j h => by have := congrArg Fin.val h; simp [initTmp, initFr] at this)
      (fun i h => by have := congrArg Fin.val h; simp [initSrc, initFr] at this)).1
      (Code.readsWidth_of_mapSimulates .exactStandard hr)
  have hnw_fill : ¬fillCode.ReadsWidth := fun hr =>
    (hFill fillFr fillSrc fillTmp
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [fillTmp] at this; omega))
      (fun i j h => by have := congrArg Fin.val h; simp [fillSrc, fillTmp] at this; omega)
      (fun j h => by have := congrArg Fin.val h; simp [fillTmp, fillFr] at this)
      (fun i h => by have := congrArg Fin.val h; simp [fillSrc, fillFr] at this)).1
      (Code.readsWidth_of_mapSimulates .exactStandard hr)
  have hnw_scan : ¬scanCode.ReadsWidth := fun hr =>
    (hScan scanFr scanSrc scanTmp
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [scanTmp] at this; omega))
      (fun i j h => by have := congrArg Fin.val h; simp [scanSrc, scanTmp] at this; omega)
      (fun j h => by have := congrArg Fin.val h; simp [scanTmp, scanFr] at this)
      (fun i h => by have := congrArg Fin.val h; simp [scanSrc, scanFr] at this)).1
      (Code.readsWidth_of_mapSimulates .exactStandard hr)
  have hnw_fin : ¬finCode.ReadsWidth := fun hr =>
    (hFin finFr finSrc finTmp
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [finTmp] at this; omega))
      (fun i j h => by have := congrArg Fin.val h; simp [finSrc, finTmp] at this; omega)
      (fun j h => by have := congrArg Fin.val h; simp [finTmp, finFr] at this)
      (fun i h => by have := congrArg Fin.val h; simp [finSrc, finFr] at this)).1
      (Code.readsWidth_of_mapSimulates .exactStandard hr)
  have hnw_full : ¬fullCode.ReadsWidth := by
    simp [fullCode, phaseACode, phaseAPrep, phaseBCode, loopBody, phaseCCode,
      Code.ReadsWidth, Op.ReadsWidth,
      Op.bin, Code.readsWidth_rename, copyVec_not_readsWidth, hnw_init, hnw_fill, hnw_scan,
      hnw_fin, DenseMatMul.not_readsWidth]
  let C_tot : ℕ := 1400000000 + 200 * (CInit + CFill + CScan + CFin + 1)
  refine ⟨R, C_tot, nReg, dReg, sXReg, retReg, fullCode,
    by intro h; have := congrArg Fin.val h; simp [nReg, dReg] at this,
    by intro h; have := congrArg Fin.val h; simp [nReg, sXReg] at this,
    by intro h; have := congrArg Fin.val h; simp [dReg, sXReg] at this,
    hnw_full, ?_⟩
  intro W n d sX X Y x hKq hKs hKb htDen hx_bd hxn hxd hxsX hx_mem ep st B hM10 hN50 hfit
  -- Bank range separation helpers
  have hlow_ne_init : ∀ (r : Fin R), r.val < offInit → ∀ j, r ≠ initBank j := fun r hr j h => by
    have := congrArg Fin.val h; simp [initBank] at this; omega
  have hlow_ne_fill : ∀ (r : Fin R), r.val < offInit → ∀ j, r ≠ fillBank j := fun r hr j h => by
    have := congrArg Fin.val h; simp [fillBank, offFill] at this; omega
  have hlow_ne_dm : ∀ (r : Fin R), r.val < offInit → ∀ j, r ≠ dmBank j := fun r hr j h => by
    have := congrArg Fin.val h; simp [dmBank, offDM, offFill] at this; omega
  have hlow_ne_scan : ∀ (r : Fin R), r.val < offInit → ∀ j, r ≠ scanBank j := fun r hr j h => by
    have := congrArg Fin.val h; simp [scanBank, offScan, offDM, offFill] at this; omega
  have hlow_ne_fin : ∀ (r : Fin R), r.val < offInit → ∀ j, r ≠ finBank j := fun r hr j h => by
    have := congrArg Fin.val h; simp [finBank, offFin, offScan, offDM, offFill] at this; omega
  have hdm_ne_scan : ∀ i j, dmBank i ≠ scanBank j := fun i j h => by
    have := congrArg Fin.val h; simp [dmBank, scanBank, offScan, offDM] at this
    have hi := i.isLt; omega
  -- Structural facts about `ep` and `st`
  obtain ⟨hst_n, hst_d, hst_D, hst_q, hst_M, hst_d4, hst_N, hst_s, hst_meta, hst_len, hst_off,
    hst_buf, hst_b, hst_S, hst_th⟩ :=
    expectedLoopState_fields K_q K_s K_b tNum tDen isCP n d sX (3 + 2 * (n * d))
  set m := Nat.clog 4 st.M_tot
  have hDm_eq : D m = st.d4 := hst_d4.symm
  have hNs : st.N * st.s ≤ n :=
    expectedLoopState_N_mul_s_le K_q K_s K_b tNum tDen isCP n d sX (3 + 2 * (n * d))
  have hN_le : st.N ≤ n := by rw [expectedLoopState_N_eq]; exact Nat.div_le_self _ _
  have hN_pos : 0 < st.N := by omega
  have hs_pos : 0 < st.s := by rw [hst_s, expectedPolyParams_s]; exact Nat.two_pow_pos _
  have hq_even : Even st.q := by rw [hst_q, expectedPolyParams_q]; exact even_two_mul _
  have hNsq : st.N * st.N = st.N ^ 2 := (sq st.N).symm
  have hM_le_d4 : st.M_tot ≤ st.d4 := by rw [hst_d4]; exact Nat.le_pow_clog (by decide) st.M_tot
  have hd4_le : st.d4 ≤ 4 * st.M_tot + 1 := by rw [hst_d4]; exact four_pow_clog_four_le' st.M_tot
  have hB1 : 1 ≤ B := by omega
  have hS_eq : st.S_param = st.N + st.N ^ 2 + st.s * B ^ st.q + 3 := by
    rw [hst_S, expectedPolyParams_S_param, ← hst_N, ← hst_s, hNsq]
    dsimp only [B]; rw [← hst_q]
  have hnd_le_nnd : n * d ≤ n * n * d := by
    have hn1 : 1 ≤ n := by omega
    calc n * d = 1 * (n * d) := (Nat.one_mul _).symm
      _ ≤ n * (n * d) := Nat.mul_le_mul_right _ hn1
      _ = n * n * d := (Nat.mul_assoc _ _ _).symm
  have hne_fin : ∀ a b : Fin R, a.val ≠ b.val → a ≠ b := fun _ _ h heq => h (congrArg Fin.val heq)
  have hA_bound_le : st.N + st.N ^ 2 + st.s * B ^ st.q + 2 ≤ st.S_param := by omega
  have hout_win := output_spans_lt_window (A := st.s * B ^ st.q) hM10 hN50 hA_bound_le
  have hwin_ge_inp : QueriedProduct.inputEnd m st.N (st.N ^ 2) <
      MemoryWindow.dynamicWindowSize 128 st.S_param :=
    lt_of_le_of_lt (hout_win.1.trans (Nat.le_add_right _ _)) hout_win.2
  have hwin_fit : Fits W (st.b + 4 * MemoryWindow.dynamicWindowSize 128 st.S_param) :=
    hfit.of_le (by omega)
  -- Readback of `vecPairInput X Y`
  have hvpm := vecPairInput_mem X Y
  have hx_mem0 : x.mem 0 = 2 + 2 * (n * d) := by
    rw [hx_mem 0 (by omega)]
    change (Data.init (r := 0) (vecPairInput X Y)).mem 0 = _
    rw [Data.init_mem_zero, vecPairInput_length]
  have hx_X : ∀ (i : Fin n) (k : Fin d), x.mem (3 + i.val * d + k.val) =
    if X i k then 1 else 0 := by
    intro i k
    have hi_mul : (i.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d i.isLt
    rw [Nat.add_one_mul] at hi_mul
    rw [hx_mem _ (by omega)]; exact hvpm.2.2.2.1 i k
  have hx_Y : ∀ (j : Fin n) (k : Fin d),
      x.mem (3 + n * d + j.val * d + k.val) = if Y j k then 1 else 0 := by
    intro j k
    have hj_mul : (j.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d j.isLt
    rw [Nat.add_one_mul] at hj_mul
    rw [hx_mem _ (by omega)]; exact hvpm.2.2.2.2 j k
  -- **Phase A execution**
  let s₀ : Memory.State := ⟨x.mem, 3 + 2 * (n * d)⟩
  have hinit_spec := initPolyProg_spec (w := W) (K_q := K_q) (K_s := K_s) (K_b := K_b)
    (tNum := tNum) (tDen := tDen) (n := n) (d := d) (sX := sX) isCP X Y s₀
    hKq hKs hKb htDen rfl hx_X (hfit.of_le (by
      have hinp : 5 + 2 * (st.N * st.d4) + 2 * (st.N * st.N) =
          QueriedProduct.inputEnd m st.N (st.N ^ 2) := by
        simp only [QueriedProduct.inputEnd, hDm_eq, hNsq]
      change 2 * st.b + (5 + 2 * (st.N * st.d4) + 2 * (st.N * st.N)) +
        16 * (st.s + 1) * B ^ (st.q + 1) + 10 * Nat.clog 4 st.M_tot + 4 * st.d4 +
        2 * sX * sX + 2 * sX + 2 * (n * n * d) + n * n + 2 * (tNum * d) + tNum + tDen +
        4 * n + 4 * d + 4 * st.N + 4 * st.q + K_q + K_s + K_b + 64 ≤ _
      omega))
  dsimp only at hinit_spec
  have ha1 : ExecWithin (B := .standard) W (.op (.const blkReg 0)) x (x.set blkReg 0) 1 :=
    ExecWithin.const (fits_zero W)
  let x1 := x.set blkReg 0
  have ha2 : ExecWithin (B := .standard) W (.op (.const oneReg 1)) x1 (x1.set oneReg 1) 1 :=
    ExecWithin.const (hfit.of_le (by omega))
  let x2 := x1.set oneReg 1
  have ha3 : ExecWithin (B := .standard) W (.op (.load (initBank initFr) blkReg))
      x2 (x2.set (initBank initFr) (2 + 2 * (n * d))) 1 := by
    have hr : x2.regs blkReg = 0 := by
      simp [x2, x1, Data.set, hne_fin blkReg oneReg (by simp [blkReg, oneReg])]
    have hm : x2.mem 0 = 2 + 2 * (n * d) := hx_mem0
    rw [← hm, ← hr]; exact ExecWithin.load
  let x3 := x2.set (initBank initFr) (2 + 2 * (n * d))
  have ha4 : ExecWithin (B := .standard) W
      (.op (.bin .add (initBank initFr) (initBank initFr) oneReg))
      x3 (x3.set (initBank initFr) (3 + 2 * (n * d))) 1 := by
    have h1 : x3.regs (initBank initFr) = 2 + 2 * (n * d) := by simp [x3, Data.set]
    have h2 : x3.regs oneReg = 1 := by
      simp [x3, x2, Data.set, hlow_ne_init oneReg (by simp [oneReg, offInit, rCtrl, rState])]
    have hbin := ExecWithin.bin (w := W) (f := .add)
      (d := initBank initFr) (i := initBank initFr) (j := oneReg) (x := x3)
      (by simp only [BinOp.eval, h1, h2]; exact hfit.of_le (by omega))
    simpa only [BinOp.eval, h1, h2, show 2 + 2 * (n * d) + 1 = 3 + 2 * (n * d) by omega] using hbin
  let x4 := x3.set (initBank initFr) (3 + 2 * (n * d))
  have ha5 : ExecWithin (B := .standard) W (.op (.copy (initBank (initSrc 0)) nReg))
      x4 (x4.set (initBank (initSrc 0)) n) 1 := by
    have hr : x4.regs nReg = n := by
      simp [x4, x3, x2, x1, Data.set,
        hlow_ne_init nReg (by simp [nReg, offInit, rCtrl, rState]),
        hne_fin nReg oneReg (by simp [nReg, oneReg]),
        hne_fin nReg blkReg (by simp [nReg, blkReg]), hxn]
    rw [← hr]; exact ExecWithin.copy
  let x5 := x4.set (initBank (initSrc 0)) n
  have ha6 : ExecWithin (B := .standard) W (.op (.copy (initBank (initSrc 1)) dReg))
      x5 (x5.set (initBank (initSrc 1)) d) 1 := by
    have hr : x5.regs dReg = d := by
      simp [x5, x4, x3, x2, x1, Data.set,
        hlow_ne_init dReg (by simp [dReg, offInit, rCtrl, rState]),
        hne_fin dReg oneReg (by simp [dReg, oneReg]),
        hne_fin dReg blkReg (by simp [dReg, blkReg]), hxd]
    rw [← hr]; exact ExecWithin.copy
  let x6 := x5.set (initBank (initSrc 1)) d
  have ha7 : ExecWithin (B := .standard) W (.op (.copy (initBank (initSrc 2)) sXReg))
      x6 (x6.set (initBank (initSrc 2)) sX) 1 := by
    have hr : x6.regs sXReg = sX := by
      simp [x6, x5, x4, x3, x2, x1, Data.set,
        hlow_ne_init sXReg (by simp [sXReg, offInit, rCtrl, rState]),
        hne_fin sXReg oneReg (by simp [sXReg, oneReg]),
        hne_fin sXReg blkReg (by simp [sXReg, blkReg]), hxsX]
    rw [← hr]; exact ExecWithin.copy
  let x7 := x6.set (initBank (initSrc 2)) sX
  have hx7_exec := ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq ha7)))))
  have hx7_bd : x7.Bounded W := hx7_exec.bounded hx_bd
  have hx7_mem : x7.mem = x.mem := rfl
  have hx7_fr : x7.regs (initBank initFr) = 3 + 2 * (n * d) := by
    have h1 : initBank initFr ≠ initBank (initSrc 2) := fun h => by
      have := congrArg Fin.val (hinit_inj h); simp [initFr, initSrc] at this
    have h2 : initBank initFr ≠ initBank (initSrc 1) := fun h => by
      have := congrArg Fin.val (hinit_inj h); simp [initFr, initSrc] at this
    have h3 : initBank initFr ≠ initBank (initSrc 0) := fun h => by
      have := congrArg Fin.val (hinit_inj h); simp [initFr, initSrc] at this
    simp [x7, x6, x5, x4, Data.set, h1, h2, h3]
  have hx7_src : ∀ i : Fin 3, x7.regs (initBank (initSrc i)) =
      appendWords wordWords (appendWords wordWords wordWords) (n, (d, sX)) i := by
    intro i; fin_cases i
    · have h1 : initBank (initSrc 0) ≠ initBank (initSrc 2) := fun h => by
        have := congrArg Fin.val (hinit_inj h); simp [initSrc] at this
      have h2 : initBank (initSrc 0) ≠ initBank (initSrc 1) := fun h => by
        have := congrArg Fin.val (hinit_inj h); simp [initSrc] at this
      have hreg : x7.regs (initBank (initSrc 0)) = n := by simp [x7, x6, x5, Data.set, h1, h2]
      refine hreg.trans ?_
      change n = appendWords wordWords (appendWords wordWords wordWords) (n, (d, sX))
        (Fin.castAdd 2 (0 : Fin 1))
      rw [appendWords_castAdd]; rfl
    · have h1 : initBank (initSrc 1) ≠ initBank (initSrc 2) := fun h => by
        have := congrArg Fin.val (hinit_inj h); simp [initSrc] at this
      have hreg : x7.regs (initBank (initSrc 1)) = d := by simp [x7, x6, Data.set, h1]
      refine hreg.trans ?_
      change d = appendWords wordWords (appendWords wordWords wordWords) (n, (d, sX))
        (Fin.natAdd 1 (Fin.castAdd 1 (0 : Fin 1)))
      rw [appendWords_natAdd, appendWords_castAdd]; rfl
    · have hreg : x7.regs (initBank (initSrc 2)) = sX := by simp [x7, Data.set]
      refine hreg.trans ?_
      change sX = appendWords wordWords (appendWords wordWords wordWords) (n, (d, sX))
        (Fin.natAdd 1 (Fin.natAdd 1 (0 : Fin 1)))
      rw [appendWords_natAdd, appendWords_natAdd]; rfl
  obtain ⟨x8, hx8_exec, hx8_bd, hx8_st, hx8_out, hx8_other⟩ :=
    exec_realized_bank (W := W) emitInit hInit initBank hinit_inj (n, (d, sX)) x7 hx7_bd
      (3 + 2 * (n * d)) hx7_fr hx7_src (hx7_mem.symm ▸ hinit_spec.1) (hx7_mem.symm ▸ hinit_spec.2.1)
  rw [hx7_mem] at hx8_exec hx8_st hx8_out
  rw [hinit_spec.2.2.2.2.1] at hx8_out
  obtain ⟨x9, hx9_exec, hx9_mem, hx9_state, hx9_other⟩ :=
    exec_copyVec (W := W) stateReg (fun i => initBank (initOut i)) x8 hstate_inj
      (fun i j => hlow_ne_init (stateReg i) (by simp [stateReg, offInit, rCtrl, rState]; omega) _)
  have hx9_state_eq : ∀ i : Fin 15, x9.regs (stateReg i) = encLoopState st i := fun i =>
    (hx9_state i).trans (hx8_out i)
  have hx9_fr_val : x9.regs (initBank initFr) =
    st.b + QueriedProduct.inputEnd m st.N (st.N ^ 2) := by
    rw [hx9_other _ (fun i => hlow_ne_init (stateReg i)
      (by simp [stateReg, offInit, rCtrl, rState]; omega) _)]
    exact (congrArg Memory.State.frontier hx8_st).trans hinit_spec.2.2.2.2.2.1
  have ha_fr : ExecWithin (B := .standard) W (.op (.copy frSaveReg (initBank initFr)))
      x9 (x9.set frSaveReg (st.b + QueriedProduct.inputEnd m st.N (st.N ^ 2))) 1 := by
    rw [← hx9_fr_val]; exact ExecWithin.copy
  let x10 := x9.set frSaveReg (st.b + QueriedProduct.inputEnd m st.N (st.N ^ 2))
  have hx10_state6 : x10.regs (stateReg 6) = st.N := by
    have hne : stateReg 6 ≠ frSaveReg := fun h => by
      have := congrArg Fin.val h; simp [stateReg, frSaveReg, rCtrl] at this
    rw [show x10.regs (stateReg 6) = x9.regs (stateReg 6) by simp [x10, Data.set, hne],
      hx9_state_eq 6]; rfl
  have ha_nsq : ExecWithin (B := .standard) W (.op (.bin .mul nSqReg (stateReg 6) (stateReg 6)))
      x10 (x10.set nSqReg (st.N * st.N)) 1 := by
    have hbin := ExecWithin.bin (w := W) (f := .mul)
      (d := nSqReg) (i := stateReg 6) (j := stateReg 6) (x := x10)
      (by simp only [BinOp.eval, hx10_state6]; exact hfit.of_le (by
        have : st.N * st.N ≤ n * n := Nat.mul_le_mul hN_le hN_le; omega))
    simpa only [BinOp.eval, hx10_state6] using hbin
  let x11 := x10.set nSqReg (st.N * st.N)
  have ha_blk0 : ExecWithin (B := .standard) W (.op (.const blkReg 0)) x11 (x11.set blkReg 0) 1 :=
    ExecWithin.const (fits_zero W)
  let xA := x11.set blkReg 0
  have hxA_exec : ExecWithin W phaseACode x xA
      (7 + CInit * (memoryCost (initPolyProg K_q K_s K_b tNum tDen isCP (n, (d, sX))) s₀ +
        initPolyWork K_q K_s K_b tNum tDen isCP (n, (d, sX)) s₀ + 1) + 18) :=
    (hx7_exec.seq (hx8_exec.seq (hx9_exec.seq (ha_fr.seq (ha_nsq.seq ha_blk0))))).mono (by
      change (1 + (1 + (1 + (1 + (1 + (1 + 1)))))) +
        (CInit * (memoryCost (initPolyProg K_q K_s K_b tNum tDen isCP (n, (d, sX))) s₀ +
          initPolyWork K_q K_s K_b tNum tDen isCP (n, (d, sX)) s₀ + 1) +
        (15 + (1 + (1 + 1)))) ≤ _
      omega)
  have hxA_bd : xA.Bounded W := hxA_exec.bounded hx_bd
  have hxA_mem_eq : xA.mem = ((Memory.spec 0).clientState s₀
      (initPolyProg K_q K_s K_b tNum tDen isCP (n, (d, sX)))).mem := by
    change x9.mem = _
    rw [hx9_mem]; exact congrArg Memory.State.mem hx8_st
  -- Matrices `LMat`, `RMat blk` and product identity `hmul_val`
  set modeX := if isCP then 1 else 0
  set modeY := if isCP then 2 else 0
  have hD_if : st.D = if isCP then d + d else d := by rw [hst_D, expectedPolyParams_D]
  have hD_modeX : (if modeX = 0 then d else d + d) = st.D := by
    rw [hD_if]; cases isCP <;> simp [modeX]
  have hD_modeY : (if modeY = 0 then d else d + d) = st.D := by
    rw [hD_if]; cases isCP <;> simp [modeY]
  have hM_st : st.M_tot = pascalTotalLen st.D st.q := by rw [hst_M, ← hst_D, ← hst_q]
  have hM_modeX : st.M_tot = pascalTotalLen (if modeX = 0 then d else d + d) st.q := by
    rw [hM_st, hD_modeX]
  have hM_modeY : st.M_tot = pascalTotalLen (if modeY = 0 then d else d + d) st.q := by
    rw [hM_st, hD_modeY]
  let grpX : Fin st.N → Fin st.s → Fin (if modeX = 0 then d else d + d) → Bool := fun i l =>
    modeVec modeX (X ⟨i.val * st.s + l.val, by
      have h1 : (i.val + 1) * st.s ≤ st.N * st.s := Nat.mul_le_mul_right st.s i.isLt
      rw [Nat.add_one_mul] at h1; omega⟩)
  let LMat : Matrix (Fin st.N) (Fin st.M_tot) ℤ := fun i c =>
    pascalLeftMat (ep.aNat : ℤ) (ep.bNat : ℤ) st.q grpX i
      ⟨c.val, by rw [← hM_modeX]; exact c.isLt⟩
  let RMat : (blk : ℕ) → (blk < st.s) → Matrix (Fin st.M_tot) (Fin st.N) ℤ := fun blk hblk c j =>
    let Y_blk : Fin st.N → Fin (if modeY = 0 then d else d + d) → Bool := fun j' =>
      modeVec modeY (Y ⟨blk * st.N + j'.val, by
        have h1 : (blk + 1) * st.N ≤ st.s * st.N := Nat.mul_le_mul_right st.N hblk
        rw [Nat.mul_comm st.s st.N, Nat.add_one_mul] at h1; omega⟩)
    pascalRightMat st.q Y_blk ⟨c.val, by rw [← hM_modeY]; exact c.isLt⟩ j
  have hLMat_abs : ∀ i c, |LMat i c| ≤ ((st.s * B ^ st.q : ℕ) : ℤ) := by
    intro i c
    have h1 := abs_pascalLeftMat_le (ep.aNat : ℤ) (ep.bNat : ℤ) st.q grpX i
      ⟨c.val, by rw [← hM_modeX]; exact c.isLt⟩
    have h2 : (2 * |(ep.aNat : ℤ)| * (st.q : ℤ) + |(ep.bNat : ℤ)|) ^ st.q ≤ (B : ℤ) ^ st.q := by
      gcongr
      rw [abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast (by dsimp only [B]; rw [hst_q]; exact Nat.le_succ _ :
        2 * ep.aNat * st.q + ep.bNat ≤ B)
    have h3 : (st.s : ℤ) * (2 * |(ep.aNat : ℤ)| * (st.q : ℤ) + |(ep.bNat : ℤ)|) ^ st.q ≤
        (st.s : ℤ) * (B : ℤ) ^ st.q :=
      mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg _)
    simpa only [Nat.cast_mul, Nat.cast_pow] using h1.trans h3
  have hRMat_abs : ∀ blk (hblk : blk < st.s) c j,
      |RMat blk hblk c j| ≤ ((st.s * B ^ st.q : ℕ) : ℤ) := by
    intro blk hblk c j
    let Y_blk : Fin st.N → Fin (if modeY = 0 then d else d + d) → Bool := fun j' =>
      modeVec modeY (Y ⟨blk * st.N + j'.val, by
        have h1 : (blk + 1) * st.N ≤ st.s * st.N := Nat.mul_le_mul_right st.N hblk
        rw [Nat.mul_comm st.s st.N, Nat.add_one_mul] at h1; omega⟩)
    have h1 := abs_pascalRightMat_le st.q Y_blk ⟨c.val, by rw [← hM_modeY]; exact c.isLt⟩ j
    have h2 : (1 : ℕ) ≤ st.s * B ^ st.q := Nat.mul_pos hs_pos (Nat.one_le_pow _ _ hB1)
    exact h1.trans (by exact_mod_cast h2)
  have hmul_val : ∀ (blk : ℕ) (hblk : blk < st.s) (i j : Fin st.N),
      (LMat * RMat blk hblk) i j =
        if isCP then
          cpGroupSumInt st.q
            (groupSlice st.s X ⟨i.val, by rw [← expectedLoopState_N_eq]; exact i.isLt⟩)
            (Y ⟨blk * st.N + j.val, by
              have h1 : (blk + 1) * st.N ≤ st.s * st.N := Nat.mul_le_mul_right st.N hblk
              rw [Nat.mul_comm st.s st.N, Nat.add_one_mul] at h1; omega⟩)
        else
          ovGroupSumInt (ovEstShift n d sX) st.q
            (groupSlice st.s X ⟨i.val, by rw [← expectedLoopState_N_eq]; exact i.isLt⟩)
            (Y ⟨blk * st.N + j.val, by
              have h1 : (blk + 1) * st.N ≤ st.s * st.N := Nat.mul_le_mul_right st.N hblk
              rw [Nat.mul_comm st.s st.N, Nat.add_one_mul] at h1; omega⟩) := by
    intro blk hblk i j
    cases isCP
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ha1 : ep.aNat = 1 := expectedPolyParams_aNat K_q K_s K_b tNum tDen false n d sX
      have hb1 : ep.bNat = ovEstShift n d sX :=
        expectedPolyParams_bNat K_q K_s K_b tNum tDen false n d sX
      have hM0 : st.M_tot = pascalTotalLen d st.q := by rw [hM_st, hD_if]; rfl
      have hprod : (LMat * RMat blk hblk) i j =
          (pascalLeftMat 1 (ovEstShift n d sX : ℤ) st.q
            (fun i' => groupSlice st.s X ⟨i'.val,
              by rw [← expectedLoopState_N_eq]; exact i'.isLt⟩) *
            pascalRightMat st.q (fun j' => Y ⟨blk * st.N + j'.val, by
              have h1 : (blk + 1) * st.N ≤ st.s * st.N := Nat.mul_le_mul_right st.N hblk
              rw [Nat.mul_comm st.s st.N, Nat.add_one_mul] at h1; omega⟩)) i j := by
        simp only [Matrix.mul_apply, LMat, RMat]
        refine Finset.sum_bij
          (fun (c : Fin st.M_tot) _ =>
            (⟨c.val, Nat.lt_of_lt_of_eq c.isLt hM0⟩ : Fin (pascalTotalLen d st.q)))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (congrArg (fun p : Fin (pascalTotalLen d st.q) => p.val) h))
          (fun (c : Fin (pascalTotalLen d st.q)) _ =>
            ⟨⟨c.val, Nat.lt_of_lt_of_eq c.isLt hM0.symm⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun (c : Fin st.M_tot) _ => ?_)
        congr 1
        · dsimp only [grpX, modeX]
          simp only [ha1, hb1, Nat.cast_one]
          have hg : (fun (i' : Fin st.N) (l' : Fin st.s) =>
              modeVec 0 (X ⟨i'.val * st.s + l'.val, by
                have h1 : (i'.val + 1) * st.s ≤ st.N * st.s := Nat.mul_le_mul_right st.s i'.isLt
                rw [Nat.add_one_mul] at h1; omega⟩)) =
            (fun i' => groupSlice st.s X ⟨i'.val,
              by rw [← expectedLoopState_N_eq]; exact i'.isLt⟩) := by
            funext i' l' k; rw [groupSlice_apply]; exact modeVec_zero _ k
          exact congrFun (congrFun (congrArg (pascalLeftMat 1 (ovEstShift n d sX : ℤ) st.q) hg) i)
            ⟨c.val, Nat.lt_of_lt_of_eq c.isLt hM0⟩
        · dsimp only [modeY]
          have hy : (fun j' : Fin st.N => modeVec 0 (Y ⟨blk * st.N + j'.val, by
              have h1 : (blk + 1) * st.N ≤ st.s * st.N := Nat.mul_le_mul_right st.N hblk
              rw [Nat.mul_comm st.s st.N, Nat.add_one_mul] at h1; omega⟩)) =
            (fun j' : Fin st.N => Y ⟨blk * st.N + j'.val, by
              have h1 : (blk + 1) * st.N ≤ st.s * st.N := Nat.mul_le_mul_right st.N hblk
              rw [Nat.mul_comm st.s st.N, Nat.add_one_mul] at h1; omega⟩) := by
            funext j' k; exact modeVec_zero _ k
          exact congrFun (congrFun (congrArg (pascalRightMat st.q) hy)
            ⟨c.val, Nat.lt_of_lt_of_eq c.isLt hM0⟩) j
      rw [hprod, pascalLeftMat_mul_ov]
    · simp only [↓reduceIte]
      have ha2 : ep.aNat = 2 := expectedPolyParams_aNat K_q K_s K_b tNum tDen true n d sX
      have hb2 : ep.bNat = d := expectedPolyParams_bNat K_q K_s K_b tNum tDen true n d sX
      have hM1 : st.M_tot = pascalTotalLen (d + d) st.q := by rw [hM_st, hD_if]; rfl
      have hprod : (LMat * RMat blk hblk) i j =
          (pascalLeftMat 2 (d : ℤ) st.q
            (fun i' l' => cpPadX (groupSlice st.s X
              ⟨i'.val, by rw [← expectedLoopState_N_eq]; exact i'.isLt⟩ l')) *
            pascalRightMat st.q (fun j' => cpPadY (Y ⟨blk * st.N + j'.val, by
              have h1 : (blk + 1) * st.N ≤ st.s * st.N := Nat.mul_le_mul_right st.N hblk
              rw [Nat.mul_comm st.s st.N, Nat.add_one_mul] at h1; omega⟩))) i j := by
        simp only [Matrix.mul_apply, LMat, RMat]
        refine Finset.sum_bij
          (fun (c : Fin st.M_tot) _ =>
            (⟨c.val, Nat.lt_of_lt_of_eq c.isLt hM1⟩ : Fin (pascalTotalLen (d + d) st.q)))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext
            (congrArg (fun p : Fin (pascalTotalLen (d + d) st.q) => p.val) h))
          (fun (c : Fin (pascalTotalLen (d + d) st.q)) _ =>
            ⟨⟨c.val, Nat.lt_of_lt_of_eq c.isLt hM1.symm⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun (c : Fin st.M_tot) _ => ?_)
        congr 1
        · dsimp only [grpX, modeX]
          simp only [ha2, hb2, Nat.cast_ofNat]
          have hg : (fun (i' : Fin st.N) (l' : Fin st.s) =>
              modeVec 1 (X ⟨i'.val * st.s + l'.val, by
                have h1 : (i'.val + 1) * st.s ≤ st.N * st.s := Nat.mul_le_mul_right st.s i'.isLt
                rw [Nat.add_one_mul] at h1; omega⟩)) =
            (fun i' l' => cpPadX (groupSlice st.s X
              ⟨i'.val, by rw [← expectedLoopState_N_eq]; exact i'.isLt⟩ l')) := by
            funext i' l' k; rw [groupSlice_apply]; exact modeVec_one _ k
          exact congrFun (congrFun (congrArg (pascalLeftMat 2 (d : ℤ) st.q) hg) i)
            ⟨c.val, Nat.lt_of_lt_of_eq c.isLt hM1⟩
        · dsimp only [modeY]
          have hy : (fun j' : Fin st.N => modeVec 2 (Y ⟨blk * st.N + j'.val, by
              have h1 : (blk + 1) * st.N ≤ st.s * st.N := Nat.mul_le_mul_right st.N hblk
              rw [Nat.mul_comm st.s st.N, Nat.add_one_mul] at h1; omega⟩)) =
            (fun j' : Fin st.N => cpPadY (Y ⟨blk * st.N + j'.val, by
              have h1 : (blk + 1) * st.N ≤ st.s * st.N := Nat.mul_le_mul_right st.N hblk
              rw [Nat.mul_comm st.s st.N, Nat.add_one_mul] at h1; omega⟩)) := by
            funext j' k; exact modeVec_two _ k
          exact congrFun (congrFun (congrArg (pascalRightMat st.q) hy)
            ⟨c.val, Nat.lt_of_lt_of_eq c.isLt hM1⟩) j
      rw [hprod, pascalLeftMat_mul_cp]
  obtain ⟨_, _, hinit_mc, hinit_wk, _, _, hinit_in, hinit_best, hinit_rem, hinit_off,
    hinit_h0, hinit_h1, hinit_h2, hinit_h3, hinit_h4, hinit_X, hinit_Q⟩ := hinit_spec
  have hbud_le : ep.budget ≤ n * n + 1 := by
    rw [expectedPolyParams_budget]
    have hN' : n / 2 ^ (Nat.log 2 n / K_s) ≤ n := Nat.div_le_self _ _
    have hmul : (n / 2 ^ (Nat.log 2 n / K_s)) * n ≤ n * n := Nat.mul_le_mul_right n hN'
    have hdiv := Nat.div_le_self ((n / 2 ^ (Nat.log 2 n / K_s)) * n) (2 ^ (Nat.log 2 n / K_b))
    omega
  -- **Phase B execution** (via factored `polyMethod_phaseB_exec`)
  have hctrl_lt : frSaveReg.val < offInit ∧ nSqReg.val < offInit ∧ blkReg.val < offInit ∧
      oneReg.val < offInit ∧ ∀ i : Fin 15, (stateReg i).val < offInit :=
    ⟨by simp [frSaveReg, offInit, rCtrl, rState], by simp [nSqReg, offInit, rCtrl, rState],
      by simp [blkReg, offInit, rCtrl, rState], by simp [oneReg, offInit, rCtrl, rState],
      fun i => by simp [stateReg, offInit, rCtrl, rState]; omega⟩
  have hctrl_ne : frSaveReg ≠ blkReg ∧ nSqReg ≠ blkReg ∧ oneReg ≠ blkReg ∧
      ∀ i : Fin 15, stateReg i ≠ blkReg :=
    ⟨hne_fin frSaveReg blkReg (by simp [frSaveReg, blkReg]),
      hne_fin nSqReg blkReg (by simp [nSqReg, blkReg]),
      hne_fin oneReg blkReg (by simp [oneReg, blkReg]),
      fun i h => by have := congrArg Fin.val h; simp [stateReg, blkReg, rCtrl] at this; omega⟩
  have hxA_fr : xA.regs frSaveReg = st.b + QueriedProduct.inputEnd m st.N (st.N ^ 2) := by
    simp [xA, x11, x10, Data.set, hctrl_ne.1,
      hne_fin frSaveReg nSqReg (by simp [frSaveReg, nSqReg])]
  have hxA_nsq : xA.regs nSqReg = st.N * st.N := by
    simp [xA, x11, Data.set, hctrl_ne.2.1]
  have hxA_one : xA.regs oneReg = 1 := by
    have h2 : oneReg ≠ nSqReg := hne_fin oneReg nSqReg (by simp [oneReg, nSqReg])
    have h3 : oneReg ≠ frSaveReg := hne_fin oneReg frSaveReg (by simp [oneReg, frSaveReg])
    have hxA_one' : xA.regs oneReg = x9.regs oneReg := by
      simp [xA, x11, x10, Data.set, hctrl_ne.2.2.1, h2, h3]
    rw [hxA_one', hx9_other oneReg (fun i h => by
      have := congrArg Fin.val h; simp [stateReg, oneReg, rCtrl] at this; omega)]
    rw [hx8_other oneReg (fun j => (hlow_ne_init oneReg hctrl_lt.2.2.2.1 j).symm)]
    simp [x7, x6, x5, x4, x3, x2, Data.set, hlow_ne_init oneReg hctrl_lt.2.2.2.1]
  have hxA_state : ∀ i : Fin 15, xA.regs (stateReg i) = encLoopState st i := fun i => by
    have h2 : stateReg i ≠ nSqReg := fun h => by
      have := congrArg Fin.val h; simp [stateReg, nSqReg, rCtrl] at this; omega
    have h3 : stateReg i ≠ frSaveReg := fun h => by
      have := congrArg Fin.val h; simp [stateReg, frSaveReg, rCtrl] at this; omega
    simp [xA, x11, x10, Data.set, hctrl_ne.2.2.2 i, h2, h3, hx9_state_eq i]
  have hxA_X' : ∀ (i : Fin st.N) (c : Fin (D m)),
      xA.mem (st.b + 5 + i.val * D m + c.val) =
        Signed.encode (padInnerLeft (D' := D m) LMat i c) := by
    intro i c
    rw [hxA_mem_eq, hinit_X i c]
    congr 1
    by_cases hc : c.val < st.M_tot
    · rw [padInnerLeft_apply_lt _ _ _ hc,
        padInnerLeft_apply_lt _ _ _ (Nat.lt_of_lt_of_eq hc hM_modeX)]
    · rw [padInnerLeft_apply_ge _ _ _ hc,
        padInnerLeft_apply_ge _ _ _ (by rw [← hM_modeX]; exact hc)]
  obtain ⟨xB, hxB_exec, hxB_bd, hxB_fr, hxB_state, hxB_in, hxB_best⟩ :=
    polyMethod_phaseB_exec isCP (W := W) emitFill hFill emitScan hScan offInit
      frSaveReg nSqReg blkReg oneReg stateReg fillBank dmBank scanBank
      hfill_inj hdm_inj hscan_inj hctrl_lt hctrl_ne
      hlow_ne_fill hlow_ne_dm hlow_ne_scan hdm_ne_scan
      st hst_n hst_d ep.budget B X Y LMat RMat xA s₀
      hD_if hM_st hst_d4 hst_meta (by rw [hst_len, hst_meta, hst_q]) (by rw [hst_off, hst_q])
      (by rw [hst_buf, hst_q]) (by rw [hst_b, hst_q])
      hNs hM10 hN50 hs_pos hB1 hS_eq hbud_le hx_X hx_Y hLMat_abs hRMat_abs
      (fun _ _ _ _ => rfl) (hfit.of_le (by omega))
      (by simp [xA, Data.set]) hxA_bd hxA_fr hxA_nsq hxA_one hxA_state
      (fun a ha => hxA_mem_eq ▸ hinit_in a ha)
      (fun t ht => hxA_mem_eq ▸ hinit_off t ht)
      (hxA_mem_eq ▸ hinit_h0) (hxA_mem_eq ▸ hinit_h1) (hxA_mem_eq ▸ hinit_h2)
      (hxA_mem_eq ▸ hinit_h3) (hxA_mem_eq ▸ hinit_h4)
      hxA_X' (fun i j => hxA_mem_eq ▸ hinit_Q i j)
      (hxA_mem_eq ▸ hinit_rem) (hxA_mem_eq ▸ hinit_best)
  -- **Phase C execution**
  have hc1 : ExecWithin (B := .standard) W (.op (.copy (finBank finFr) frSaveReg))
      xB (xB.set (finBank finFr) (st.b + QueriedProduct.inputEnd m st.N (st.N ^ 2))) 1 := by
    rw [← hxB_fr]; exact ExecWithin.copy
  let xC1 := xB.set (finBank finFr) (st.b + QueriedProduct.inputEnd m st.N (st.N ^ 2))
  obtain ⟨xC2, hxC2_exec, hxC2_mem, hxC2_st, hxC2_other⟩ :=
    exec_copyVec (W := W) (fun i : Fin 15 => finBank (finSrc i)) stateReg xC1
      (fun a b h => Fin.ext (by
        have := congrArg Fin.val (hfin_inj h); dsimp only [finSrc] at this; omega))
      (fun i j => (hlow_ne_fin (stateReg j) (hctrl_lt.2.2.2.2 j) _).symm)
  have hxC2_bd : xC2.Bounded W := (hc1.seq hxC2_exec).bounded hxB_bd
  have hxC2_fr : xC2.regs (finBank finFr) = st.b + QueriedProduct.inputEnd m st.N (st.N ^ 2) := by
    rw [hxC2_other _ (fun i h => by
      have := congrArg Fin.val (hfin_inj h); simp [finFr, finSrc] at this)]
    simp [xC1, Data.set]
  have hxC2_src : ∀ i : Fin 15, xC2.regs (finBank (finSrc i)) = encLoopState st i := fun i => by
    rw [hxC2_st i]
    simp [xC1, Data.set, hlow_ne_fin (stateReg i) (hctrl_lt.2.2.2.2 i), hxB_state i]
  let sFin : Memory.State := ⟨xB.mem, st.b + QueriedProduct.inputEnd m st.N (st.N ^ 2)⟩
  have hfin_spec := finishPolyProg_spec_eq isCP (w := W) st hst_n hst_d X Y _ sFin
    hNs hst_meta.ge (by dsimp only [sFin]; rw [hst_meta, hst_b, hst_buf, hst_off, hst_len]; omega)
    (fun a k => by
      have ha_mul : (a.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d a.isLt
      rw [Nat.add_one_mul] at ha_mul
      change xB.mem (3 + a.val * d + k.val) = _
      rw [hxB_in _ (by omega)]; exact hx_X a k)
    (fun b k => by
      have hb_mul : (b.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d b.isLt
      rw [Nat.add_one_mul] at hb_mul
      change xB.mem (3 + n * d + b.val * d + k.val) = _
      rw [hxB_in _ (by omega)]; exact hx_Y b k)
    hxB_best (hfit.of_le (by rw [hst_meta, hst_b, hst_buf, hst_off, hst_len]; omega))
  obtain ⟨xC3, hxC3_exec, hxC3_bd, hxC3_st, hxC3_out, _⟩ :=
    exec_realized_bank (W := W) emitFin hFin finBank hfin_inj st xC2 hxC2_bd
      (st.b + QueriedProduct.inputEnd m st.N (st.N ^ 2)) hxC2_fr hxC2_src
      (hxC2_mem.symm ▸ hfin_spec.1) (hxC2_mem.symm ▸ hfin_spec.2.1)
  rw [hxC2_mem] at hxC3_exec hxC3_st hxC3_out
  set retVal := (Memory.spec 0).clientResult sFin (finishPolyProg isCP st)
  have hxC3_ret : xC3.regs (finBank finOut) = retVal := hxC3_out 0
  have hc_ret : ExecWithin (B := .standard) W (.op (.copy retReg (finBank finOut)))
      xC3 (xC3.set retReg retVal) 1 := by
    rw [← hxC3_ret]; exact ExecWithin.copy
  let yFin := xC3.set retReg retVal
  have hyFin_exec_raw :=
    hxA_exec.seq (hxB_exec.seq (hc1.seq (hxC2_exec.seq (hxC3_exec.seq hc_ret))))
  have hyFin_bd : yFin.Bounded W := hyFin_exec_raw.bounded hx_bd
  have hrem_lt : n - st.N * st.s < st.s := by
    have hdiv : st.N * st.s + n % st.s = n := by
      rw [expectedLoopState_N_eq, Nat.mul_comm]; exact Nat.div_add_mod n st.s
    have hmod : n % st.s < st.s := Nat.mod_lt n hs_pos
    omega
  have htime_tot :
      (7 + CInit * (memoryCost (initPolyProg K_q K_s K_b tNum tDen isCP (n, (d, sX))) s₀ +
        initPolyWork K_q K_s K_b tNum tDen isCP (n, (d, sX)) s₀ + 1) + 18) +
      ((st.s * (CFill * ((st.d4 * st.N + st.N * ((st.q + 1) + 2 +
        st.D * (1 + st.q * (2 * st.M_tot + 3)) + (st.q + 1) * (2 + 2 * st.M_tot))) +
        (st.d4 * st.N + st.N * ((st.q + 1) + st.D * (st.q * (st.M_tot + 1) + 1) +
        (st.q + 1) * (st.M_tot + 1) + 1)) + 1) +
        DenseMatMul.timeBound st.N st.S_param +
        CScan * (2 * (st.N * st.N) + st.N * (st.N + 1) + 1) + 42) +
        ep.budget * (CScan * (1 + st.s * (2 * d + 4) + st.s * (d + 1))) + 2) +
        (1 + (15 + (CFin * (memoryCost (finishPolyProg isCP st) sFin +
          finishPolyWork st sFin + 1) + 1)))) ≤
      C_tot * polyMethodTime n d st.D st.q st.M_tot st.N st.s ep.budget st.S_param := by
    have hshift :
        CFin * (memoryCost (finishPolyProg isCP st) sFin + finishPolyWork st sFin + 1) ≤
        CFin * ((memoryCost (finishPolyProg isCP st) sFin + n) +
          (finishPolyWork st sFin - n) + 1) :=
      Nat.mul_le_mul_left CFin (by omega)
    refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add_right hshift 1) 15) 1) _) _).trans ?_
    exact polyMethodTime_envelope (CInit := CInit) (CFill := CFill) (CScan := CScan) (CFin := CFin)
      (n := n) (d := d) (D := st.D) (q := st.q) (M_tot := st.M_tot) (d4 := st.d4) (N := st.N)
      (s := st.s) (budget := ep.budget) (S_param := st.S_param)
      (mcInit := memoryCost (initPolyProg K_q K_s K_b tNum tDen isCP (n, (d, sX))) s₀)
      (wkInit := initPolyWork K_q K_s K_b tNum tDen isCP (n, (d, sX)) s₀)
      (mcFin := memoryCost (finishPolyProg isCP st) sFin + n)
      (wkFin := finishPolyWork st sFin - n)
      hNs hN_pos hs_pos hrem_lt hd4_le hinit_mc hinit_wk
      (by have := hfin_spec.2.2.1; rw [← Nat.mul_assoc] at this; omega)
      (by have := hfin_spec.2.2.2.1; rw [← Nat.mul_assoc] at this; omega)
  let isBlkHit : ℕ → Fin st.N → Fin st.N → Prop := fun blk i j =>
    if hblk : blk < st.s then st.thresh2 ≤ Signed.encode ((LMat * RMat blk hblk) i j) else False
  refine ⟨yFin, hyFin_exec_raw.mono htime_tot, hyFin_bd, ?_, ?_⟩
  · intro hisCP htot_ov
    have hret_eq : yFin.regs retReg = retVal := by simp [yFin, Data.set]
    rw [hret_eq]
    obtain ⟨_, hbest_fin, hret_form⟩ := hfin_spec.2.2.2.2
    have hiff_ov : ∀ blk (hblk : blk < st.s) (i j : Fin st.N),
        isBlkHit blk i j ↔
          (ovEstShift n d sX : ℤ) ^ st.q ≤
            ovGroupSumInt (ovEstShift n d sX) st.q
              (groupSlice st.s X ⟨i.val, by rw [← expectedLoopState_N_eq]; exact i.isLt⟩)
              (Y ⟨blk * st.N + j.val, by
                have h1 : (blk + 1) * st.N ≤ st.s * st.N := Nat.mul_le_mul_right st.N hblk
                rw [Nat.mul_comm st.s st.N, Nat.add_one_mul] at h1; omega⟩) := by
      intro blk hblk i j
      dsimp only [isBlkHit]
      rw [dite_eq_left hblk, hmul_val blk hblk i j, ite_eq_right (by simp [hisCP])]
      have hth : st.thresh2 = 2 * (ovEstShift n d sX) ^ st.q := by
        rw [hst_th, expectedPolyParams_thresh2, hst_q, expectedPolyParams_q,
          ite_eq_right (by simp [hisCP])]
      rw [hth, two_mul_le_signed_encode_iff (ovGroupSumInt_nonneg _ _ hq_even _ _), Nat.cast_pow]
    rw [show BestInv isCP X Y st.metaBase = BestInv false X Y st.metaBase from
      congrArg (fun b => BestInv b X Y st.metaBase) hisCP] at hbest_fin
    rw [ite_eq_right (by simp [hisCP])] at hret_form
    exact ov_accepts_of_finishPoly
      (expectedLoopState_N_eq K_q K_s K_b tNum tDen isCP n d sX (3 + 2 * (n * d)))
      hNs hN_pos hs_pos hq_even isBlkHit hiff_ov hbest_fin hret_form htot_ov
  · intro hisCP hn tMax htMax_le htot_cp hex_close
    have hret_eq : yFin.regs retReg = retVal := by simp [yFin, Data.set]
    rw [hret_eq]
    obtain ⟨_, hbest_fin, hret_form⟩ := hfin_spec.2.2.2.2
    have hiff_cp : ∀ blk (hblk : blk < st.s) (i j : Fin st.N),
        isBlkHit blk i j ↔
          ((d - 2 * tMax : ℕ) : ℤ) ^ st.q ≤
            cpGroupSumInt st.q
              (groupSlice st.s X ⟨i.val, by rw [← expectedLoopState_N_eq]; exact i.isLt⟩)
              (Y ⟨blk * st.N + j.val, by
                have h1 : (blk + 1) * st.N ≤ st.s * st.N := Nat.mul_le_mul_right st.N hblk
                rw [Nat.mul_comm st.s st.N, Nat.add_one_mul] at h1; omega⟩) := by
      intro blk hblk i j
      dsimp only [isBlkHit]
      rw [dite_eq_left hblk, hmul_val blk hblk i j, ite_eq_left hisCP]
      have hth : st.thresh2 = 2 * (d - 2 * tMax) ^ st.q := by
        rw [hst_th, expectedPolyParams_thresh2, hst_q, expectedPolyParams_q, ite_eq_left hisCP]
        dsimp only [tMax] at htMax_le ⊢
        rw [ite_eq_left htMax_le]
      rw [hth, two_mul_le_signed_encode_iff (cpGroupSumInt_nonneg _ hq_even _ _), Nat.cast_pow]
    rw [show BestInv isCP X Y st.metaBase = BestInv true X Y st.metaBase from
      congrArg (fun b => BestInv b X Y st.metaBase) hisCP] at hbest_fin
    rw [ite_eq_left hisCP] at hret_form
    exact cp_accepts_of_finishPoly hn
      (expectedLoopState_N_eq K_q K_s K_b tNum tDen isCP n d sX (3 + 2 * (n * d)))
      hNs hN_pos hs_pos hq_even htMax_le isBlkHit hiff_cp hbest_fin
      hret_form htot_cp hex_close

end Papers.arxiv_2410_22477
