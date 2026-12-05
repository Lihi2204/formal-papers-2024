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

public import Papers.arxiv_2410_22477.PolyMethodKernel
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factored Phase B Loop Execution for the Polynomial-Method Driver

This module isolates the Phase B `Code.loop` execution theorem (`polyMethod_phaseB_exec`) and
equality-rewriting wrappers (`blockFillYProg_spec_eq`, `blockScanProg_spec_eq`,
`finishPolyProg_spec_eq`) on an opaque `st : LoopState`, keeping `PolyMethodDriver` modular and
fast under Lean's `whnf` budget.

## Main results

* `blockFillYProg_spec_eq`, `blockScanProg_spec_eq`, `finishPolyProg_spec_eq`: equality-indexed
  wrappers avoiding dependent `st.n = n`, `st.d = d` casts.
* `polyMethod_phaseB_exec`: exact `ExecWithin.loop_potential` proof for the `s`-block loop
  composing `blockFillYProg`, `DenseMatMul.code`, and `blockScanProg`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage
open scoped BigOperators

/-! ### 1. Equality-Indexed Wrappers for Phase B and Phase C Subroutines -/

/-- Wrapper around `blockFillYProg_spec` removing dependent `st.n = n`, `st.d = d` casts. -/
theorem blockFillYProg_spec_eq (isCP : Bool) {w n d : ℕ} (st : LoopState) (blk : ℕ)
    (hn : st.n = n) (hd : st.d = d) (Y : Fin n → Fin d → Bool) (s₀ : Memory.State)
    (hD : st.D = if isCP then d + d else d)
    (hM : st.M_tot = pascalTotalLen st.D st.q)
    (hd4 : st.M_tot ≤ st.d4)
    (hblk : (blk + 1) * st.N ≤ n)
    (hXY_len : 3 + 2 * (n * d) ≤ st.lenBase)
    (hlen_off : st.lenBase + st.q + 1 ≤ st.offBase)
    (hoff_buf : st.offBase + st.q + 1 ≤ st.bufBase)
    (hbuf_b : st.bufBase + (st.q + 1) * st.M_tot ≤ st.b)
    (hfr : st.b + 5 + 2 * (st.N * st.d4) ≤ s₀.frontier)
    (hY_mem : ∀ (j : Fin n) (k : Fin d),
      s₀.mem (3 + n * d + j.val * d + k.val) = if Y j k then 1 else 0)
    (hoff_mem : ∀ t ≤ st.q, s₀.mem (st.offBase + t) = pascalPrefixLen st.D t)
    (hfit : Fits w (st.b + 5 + 2 * (st.N * st.d4) + (st.q + 1) * st.M_tot +
      st.N * d + n + st.N + 2 * d + st.q + 16)) :
    let modeY := if isCP then 2 else 0
    let Y_blk : Fin st.N → Fin (if modeY = 0 then d else d + d) → Bool := fun j =>
      modeVec modeY (Y ⟨blk * st.N + j.val, by rw [Nat.add_one_mul] at hblk; omega⟩)
    BlockFillYSafe isCP w (st, blk) s₀ ∧
    (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (blockFillYProg isCP (st, blk))) ∧
    memoryCost (blockFillYProg isCP (st, blk)) s₀ ≤
      st.d4 * st.N + st.N * ((st.q + 1) + 2 + st.D * (1 + st.q * (2 * st.M_tot + 3)) +
        (st.q + 1) * (2 + 2 * st.M_tot)) ∧
    blockFillYWork isCP (st, blk) s₀ ≤
      st.d4 * st.N + st.N * ((st.q + 1) + st.D * (st.q * (st.M_tot + 1) + 1) +
        (st.q + 1) * (st.M_tot + 1) + 1) ∧
    let s' := (Memory.spec 0).clientState s₀ (blockFillYProg isCP (st, blk))
    s'.frontier = s₀.frontier ∧
    (∀ addr, addr < st.lenBase ∨ (st.lenBase + st.q + 1 ≤ addr ∧ addr < st.bufBase) ∨
        (st.bufBase + (st.q + 1) * st.M_tot ≤ addr ∧ addr < st.b + 5 + st.N * st.d4) ∨
        st.b + 5 + 2 * (st.N * st.d4) ≤ addr → s'.mem addr = s₀.mem addr) ∧
    (∀ (c : Fin st.d4) (j : Fin st.N),
      s'.mem (st.b + 5 + st.N * st.d4 + c.val * st.N + j.val) =
        Signed.encode (padInnerRight (D' := st.d4) (pascalRightMat st.q Y_blk) c j)) := by
  rcases st with ⟨n', d', D_st, q, M_tot, d4, N, s, lenBase, offBase, bufBase, b,
    S_param, thresh2, metaBase⟩
  dsimp only at hn hd; subst n'; subst d'
  exact blockFillYProg_spec isCP _ blk Y s₀ hD hM hd4 hblk hXY_len hlen_off hoff_buf hbuf_b hfr
    hY_mem hoff_mem hfit

/-- Wrapper around `blockScanProg_spec` removing dependent `st.n = n`, `st.d = d` casts. -/
theorem blockScanProg_spec_eq (isCP : Bool) {w n d : ℕ} (st : LoopState) (blk outPtr : ℕ)
    (hn : st.n = n) (hd : st.d = d) (X Y : Fin n → Fin d → Bool)
    (Checked : Fin n → Fin n → Prop) (s₀ : Memory.State)
    (hNs : st.N * st.s ≤ n) (hblk : (blk + 1) * st.N ≤ n)
    (hXY_meta : 3 + 2 * (n * d) ≤ st.metaBase)
    (hmeta_out : st.metaBase + 5 ≤ outPtr)
    (hfr : outPtr + st.N * st.N ≤ s₀.frontier)
    (hX_mem : ∀ (a : Fin n) (k : Fin d), s₀.mem (3 + a.val * d + k.val) = if X a k then 1 else 0)
    (hY_mem : ∀ (b : Fin n) (k : Fin d),
      s₀.mem (3 + n * d + b.val * d + k.val) = if Y b k then 1 else 0)
    (hbest : BestInv isCP X Y st.metaBase Checked s₀.mem)
    (hfit : Fits w (2 * outPtr + 2 * (st.N * st.N) + st.N + n + d +
      s₀.mem (st.metaBase + 4) + 16)) :
    let hits : ℕ := ((Finset.univ : Finset (Fin st.N × Fin st.N)).filter fun ij =>
      st.thresh2 ≤ s₀.mem (outPtr + ij.1.val * st.N + ij.2.val)).card
    let rem₀ := s₀.mem (st.metaBase + 4)
    BlockScanSafe isCP w (st, (blk, outPtr)) s₀ ∧
    (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (blockScanProg isCP (st, (blk, outPtr)))) ∧
    let s' := (Memory.spec 0).clientState s₀ (blockScanProg isCP (st, (blk, outPtr)))
    s'.frontier = s₀.frontier ∧
    s'.mem (st.metaBase + 4) = rem₀ - hits ∧
    memoryCost (blockScanProg isCP (st, (blk, outPtr))) s₀ ≤
      2 * (st.N * st.N) + (rem₀ - s'.mem (st.metaBase + 4)) * (1 + st.s * (2 * d + 4)) ∧
    blockScanWork isCP (st, (blk, outPtr)) s₀ ≤
      st.N * (st.N + 1) + (rem₀ - s'.mem (st.metaBase + 4)) * (st.s * (d + 1)) ∧
    (∀ a, a < st.metaBase ∨ st.metaBase + 5 ≤ a → s'.mem a = s₀.mem a) ∧
    BestInv isCP X Y st.metaBase
      (fun a b => Checked a b ∨
        (hits ≤ rem₀ ∧ ∃ (i j : Fin st.N),
          st.thresh2 ≤ s₀.mem (outPtr + i.val * st.N + j.val) ∧
          b.val = blk * st.N + j.val ∧ i.val * st.s ≤ a.val ∧ a.val < (i.val + 1) * st.s))
      s'.mem := by
  rcases st with ⟨n', d', D_st, q, M_tot, d4, N, s, lenBase, offBase, bufBase, b,
    S_param, thresh2, metaBase⟩
  dsimp only at hn hd; subst n'; subst d'
  exact blockScanProg_spec isCP _ blk outPtr X Y Checked s₀ hNs hblk hXY_meta hmeta_out hfr
    hX_mem hY_mem hbest hfit

/-- Wrapper around `finishPolyProg_spec` removing dependent `st.n = n`, `st.d = d` casts. -/
theorem finishPolyProg_spec_eq (isCP : Bool) {w n d : ℕ} (st : LoopState)
    (hn : st.n = n) (hd : st.d = d) (X Y : Fin n → Fin d → Bool)
    (Checked : Fin n → Fin n → Prop) (s₀ : Memory.State)
    (hNs : st.N * st.s ≤ n) (hXY_meta : 3 + 2 * (n * d) ≤ st.metaBase)
    (hfr : st.metaBase + 4 ≤ s₀.frontier)
    (hX_mem : ∀ (a : Fin n) (k : Fin d), s₀.mem (3 + a.val * d + k.val) = if X a k then 1 else 0)
    (hY_mem : ∀ (b : Fin n) (k : Fin d),
      s₀.mem (3 + n * d + b.val * d + k.val) = if Y b k then 1 else 0)
    (hbest : BestInv isCP X Y st.metaBase Checked s₀.mem)
    (hfit : Fits w (2 * st.metaBase + n * n + 2 * n + d + 16)) :
    let ns := st.N * st.s
    let rem := n - ns
    FinishPolySafe isCP w st s₀ ∧
    (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (finishPolyProg isCP st)) ∧
    memoryCost (finishPolyProg isCP st) s₀ ≤ 2 * (rem * (n * (2 * d + 4))) + 3 ∧
    finishPolyWork st s₀ ≤ 2 * (rem * (n * (d + 1) + 1)) + n ∧
    let s' := (Memory.spec 0).clientState s₀ (finishPolyProg isCP st)
    let ret := (Memory.spec 0).clientResult s₀ (finishPolyProg isCP st)
    s'.frontier = s₀.frontier ∧
    BestInv isCP X Y st.metaBase
      (fun a b => Checked a b ∨ ns ≤ a.val ∨ ns ≤ b.val) s'.mem ∧
    (if isCP then
        ret = if s'.mem (st.metaBase + 1) ≤ d then
                s'.mem (st.metaBase + 2) * n + s'.mem (st.metaBase + 3)
              else 0
     else
        ret = if s'.mem st.metaBase = 0 then 0
              else 1 + s'.mem (st.metaBase + 2) * n + s'.mem (st.metaBase + 3)) := by
  rcases st with ⟨n', d', D_st, q, M_tot, d4, N, s, lenBase, offBase, bufBase, b,
    S_param, thresh2, metaBase⟩
  dsimp only at hn hd; subst n'; subst d'
  exact finishPolyProg_spec isCP _ X Y Checked s₀ hNs hXY_meta hfr hX_mem hY_mem hbest hfit

/-! ### 2. Factored Phase B Loop Execution (`polyMethod_phaseB_exec`) -/

private theorem phaseB_b12_le (a b t : ℕ) :
    1 + (14 + 1 + (1 + (a + (1 + (1 + (b + t)))))) ≤ a + b + 19 + t := by omega

private theorem phaseB_b3_le (a b c d : ℕ) :
    a + b + 19 + (1 + (14 + 1 + (1 + (1 + (c + d + 1))))) ≤ a + b + c + d + 38 := by omega

private theorem phaseB_pot_le (k a b c d r h : ℕ) :
    (a + b + c + d * h + 38) + 2 + (k * (a + b + c + 42) + r * h) ≤
      k * (a + b + c + 42) + (a + b + c + 42) + (d * h + r * h) := by omega

/-- Steps B1 + B2 (`blockFillYProg` + `DenseMatMul.code`) for one block `blk < st.s`, factored out
in CPS form so `polyMethod_phaseB_exec` never handles `z1..z6` or `hfy`. -/
private theorem phaseB_fill_dm_step (isCP : Bool) {nFill CFill R W n d : ℕ}
    (emitFill :
      ∀ {r : ℕ}, Fin r → (Fin (15 + 1) → Fin r) → (Fin (1 + nFill + 1) → Fin r) → Code .exact r)
    (hFill : Realizes.SpecWith .exact (fun {r} => Realizes.execWithin .exact)
      (blockFillYProg isCP) (appendWords encLoopState wordWords) wordWords
      (BlockFillYSafe isCP) (blockFillYWork isCP) nFill CFill (fun {r} => emitFill))
    (offInit : ℕ) (frSaveReg blkReg : Fin R) (stateReg : Fin 15 → Fin R)
    (fillBank : Fin (1 + 16 + (1 + nFill + 1)) → Fin R)
    (dmBank : Fin 170 → Fin R)
    (hfill_inj : fillBank.Injective) (hdm_inj : dmBank.Injective)
    (hctrl_lt : frSaveReg.val < offInit ∧ blkReg.val < offInit ∧
      ∀ i : Fin 15, (stateReg i).val < offInit)
    (hlow_ne_fill : ∀ r : Fin R, r.val < offInit → ∀ j, r ≠ fillBank j)
    (hlow_ne_dm : ∀ r : Fin R, r.val < offInit → ∀ j, r ≠ dmBank j)
    (st : LoopState) (hn : st.n = n) (hd : st.d = d) (B : ℕ)
    (Y : Fin n → Fin d → Bool)
    (LMat : Matrix (Fin st.N) (Fin st.M_tot) ℤ)
    (RMat : (blk : ℕ) → (blk < st.s) → Matrix (Fin st.M_tot) (Fin st.N) ℤ)
    (z : Data R) (s₀ : Memory.State)
    (hst_D : st.D = if isCP then d + d else d)
    (hst_M : st.M_tot = pascalTotalLen st.D st.q)
    (hst_d4 : st.d4 = 4 ^ Nat.clog 4 st.M_tot)
    (hst_meta : st.metaBase = 3 + 2 * (n * d))
    (hst_len : st.lenBase = st.metaBase + 8 + (st.q + 1))
    (hst_off : st.offBase = st.lenBase + (st.q + 1))
    (hst_buf : st.bufBase = st.offBase + (st.q + 1))
    (hst_b : st.b = st.bufBase + (st.q + 1) * st.M_tot + st.M_tot)
    (hNs : st.N * st.s ≤ n) (hM10 : st.M_tot ^ 10 ≤ st.N) (hN50 : 10 ^ 50 ≤ st.N)
    (hs_pos : 0 < st.s)
    (hS_eq : st.S_param = st.N + st.N ^ 2 + st.s * B ^ st.q + 3)
    (hx_Y : ∀ (j : Fin n) (k : Fin d),
      s₀.mem (3 + n * d + j.val * d + k.val) = if Y j k then 1 else 0)
    (hLMat_abs : ∀ i c, |LMat i c| ≤ ((st.s * B ^ st.q : ℕ) : ℤ))
    (hRMat_abs : ∀ blk (hblk : blk < st.s) c j, |RMat blk hblk c j| ≤ ((st.s * B ^ st.q : ℕ) : ℤ))
    (hRMat_eq : ∀ blk (hblk : blk < st.s) (c : Fin st.M_tot) (j : Fin st.N),
      RMat blk hblk c j =
        pascalRightMat st.q (fun j' : Fin st.N =>
          modeVec (if isCP then 2 else 0) (Y ⟨blk * st.N + j'.val, by
            have h1 : (blk + 1) * st.N ≤ st.s * st.N := Nat.mul_le_mul_right st.N hblk
            rw [Nat.mul_comm st.s st.N, Nat.add_one_mul] at h1; omega⟩))
          ⟨c.val, by
            have hD' : (if (if isCP then 2 else 0) = 0 then d else d + d) = st.D := by
              rw [hst_D]; cases isCP <;> rfl
            rw [hD', ← hst_M]; exact c.isLt⟩ j)
    (hfit : Fits W (2 * (st.b + 4 * MemoryWindow.dynamicWindowSize 128 st.S_param) +
      16 * (st.s + 1) * B ^ (st.q + 1) + 4 * (n * n) + 4 * n + 4 * d + 4 * st.N + 4 * st.q + 64))
    (hblk_lt : z.regs blkReg < st.s)
    (hz_bd : z.Bounded W)
    (hz_fr : z.regs frSaveReg =
      st.b + QueriedProduct.inputEnd (Nat.clog 4 st.M_tot) st.N (st.N ^ 2))
    (hz_state : ∀ i : Fin 15, z.regs (stateReg i) = encLoopState st i)
    (hz_in : ∀ a < 3 + 2 * (n * d), z.mem a = s₀.mem a)
    (hz_off : ∀ t ≤ st.q, z.mem (st.offBase + t) = pascalPrefixLen st.D t)
    (hz_h0 : z.mem st.b = 4 + 2 * (st.N * D (Nat.clog 4 st.M_tot)) + 2 * st.N ^ 2)
    (hz_h1 : z.mem (st.b + 1) = 10 * Nat.clog 4 st.M_tot)
    (hz_h2 : z.mem (st.b + 2) = Nat.clog 4 st.M_tot)
    (hz_h3 : z.mem (st.b + 3) = st.N)
    (hz_h4 : z.mem (st.b + 4) = st.N ^ 2)
    (hz_X' : ∀ (i : Fin st.N) (c : Fin (D (Nat.clog 4 st.M_tot))),
      z.mem (st.b + 5 + i.val * D (Nat.clog 4 st.M_tot) + c.val) =
        Signed.encode (padInnerLeft (D' := D (Nat.clog 4 st.M_tot)) LMat i c))
    (hz_Q : ∀ (i j : Fin st.N),
      z.mem (st.b + 5 + 2 * (st.N * D (Nat.clog 4 st.M_tot)) + 2 * (i.val * st.N + j.val)) =
        i.val ∧
      z.mem (st.b + 5 + 2 * (st.N * D (Nat.clog 4 st.M_tot)) + 2 * (i.val * st.N + j.val) + 1) =
        j.val) :
    let m := Nat.clog 4 st.M_tot
    let blk := z.regs blkReg
    let outPtr := st.b + QueriedProduct.outputBase (10 * m) m st.N (st.N ^ 2)
    let fillFr : Fin (1 + 16 + (1 + nFill + 1)) := ⟨0, by omega⟩
    let fillSrc : Fin 16 → Fin (1 + 16 + (1 + nFill + 1)) := fun i => ⟨1 + i.val, by omega⟩
    let fillTmp : Fin (1 + nFill + 1) → Fin (1 + 16 + (1 + nFill + 1)) :=
      fun j => ⟨1 + (15 + 1) + j.val, by omega⟩
    let fillCode : Code .standard (1 + 16 + (1 + nFill + 1)) :=
      (emitFill fillFr fillSrc fillTmp).mapSimulates .exactStandard
    let T_fill := CFill * ((st.d4 * st.N + st.N * ((st.q + 1) + 2 +
      st.D * (1 + st.q * (2 * st.M_tot + 3)) + (st.q + 1) * (2 + 2 * st.M_tot))) +
      (st.d4 * st.N + st.N * ((st.q + 1) + st.D * (st.q * (st.M_tot + 1) + 1) +
      (st.q + 1) * (st.M_tot + 1) + 1)) + 1)
    let T_dm := DenseMatMul.timeBound st.N st.S_param
    ∃ z7 : Data R,
      (∀ (tail : Code .standard R) (zNext : Data R) (T_tail : ℕ),
        ExecWithin W tail z7 zNext T_tail →
        ExecWithin W
          (.seq (.op (.copy (fillBank fillFr) frSaveReg)) <|
           .seq (copyVec (fun i : Fin 15 => fillBank (fillSrc ⟨i.val, by omega⟩)) stateReg) <|
           .seq (.op (.copy (fillBank (fillSrc ⟨15, by omega⟩)) blkReg)) <|
           .seq (fillCode.rename fillBank) <|
           .seq (.op (.copy (dmBank DenseMatMul.baseReg) (stateReg 11))) <|
           .seq (.op (.copy (dmBank DenseMatMul.sizeParam) (stateReg 12))) <|
           .seq (DenseMatMul.code.rename dmBank) tail)
          z zNext (T_fill + T_dm + 19 + T_tail)) ∧
      z7.Bounded W ∧
      z7.regs (dmBank DenseMatMul.outReg) = outPtr ∧
      (∀ r : Fin R, r.val < offInit → z7.regs r = z.regs r) ∧
      (∀ (i j : Fin st.N),
        z7.mem (outPtr + (i.val * st.N + j.val)) = Signed.encode ((LMat * RMat blk hblk_lt) i j)) ∧
      (∀ a < st.lenBase, z7.mem a = z.mem a) ∧
      (∀ t ≤ st.q, z7.mem (st.offBase + t) = pascalPrefixLen st.D t) ∧
      z7.mem st.b = 4 + 2 * (st.N * D m) + 2 * st.N ^ 2 ∧
      z7.mem (st.b + 1) = 10 * m ∧ z7.mem (st.b + 2) = m ∧ z7.mem (st.b + 3) = st.N ∧
      z7.mem (st.b + 4) = st.N ^ 2 ∧
      (∀ (i : Fin st.N) (c : Fin (D m)),
        z7.mem (st.b + 5 + i.val * D m + c.val) =
          Signed.encode (padInnerLeft (D' := D m) LMat i c)) ∧
      (∀ (i j : Fin st.N),
        z7.mem (st.b + 5 + 2 * (st.N * D m) + 2 * (i.val * st.N + j.val)) = i.val ∧
        z7.mem (st.b + 5 + 2 * (st.N * D m) + 2 * (i.val * st.N + j.val) + 1) = j.val) := by
  intro m blk outPtr fillFr fillSrc fillTmp fillCode T_fill T_dm
  have hDm_eq : D m = st.d4 := hst_d4.symm
  have hNd_eq : st.N * D m = st.N * st.d4 := congrArg (st.N * ·) hDm_eq
  have hN_le : st.N ≤ n := by
    have : st.N * 1 ≤ st.N * st.s := Nat.mul_le_mul_left st.N hs_pos; omega
  have hNsq : st.N * st.N = st.N ^ 2 := (sq st.N).symm
  have hM_le_d4 : st.M_tot ≤ st.d4 := by rw [hst_d4]; exact Nat.le_pow_clog (by decide) st.M_tot
  have hA_bound_le : st.N + st.N ^ 2 + st.s * B ^ st.q + 2 ≤ st.S_param := by omega
  have hout_win :
      QueriedProduct.inputEnd m st.N (st.N ^ 2) ≤
        QueriedProduct.outputBase (10 * m) m st.N (st.N ^ 2) ∧
      QueriedProduct.outputBase (10 * m) m st.N (st.N ^ 2) + st.N ^ 2 <
        MemoryWindow.dynamicWindowSize 128 st.S_param :=
    output_spans_lt_window (A := st.s * B ^ st.q) hM10 hN50 hA_bound_le
  have hwin_fit : Fits W (st.b + 4 * MemoryWindow.dynamicWindowSize 128 st.S_param) :=
    hfit.of_le (by omega)
  have hblk_end : (blk + 1) * st.N ≤ n := by
    have h1 : (blk + 1) * st.N ≤ st.s * st.N := Nat.mul_le_mul_right st.N hblk_lt
    rw [Nat.mul_comm st.s st.N] at h1; exact h1.trans hNs
  have hb1 : ExecWithin (B := .standard) W (.op (.copy (fillBank fillFr) frSaveReg))
      z (z.set (fillBank fillFr) (st.b + QueriedProduct.inputEnd m st.N (st.N ^ 2))) 1 := by
    rw [← hz_fr]; exact ExecWithin.copy
  let z1 := z.set (fillBank fillFr) (st.b + QueriedProduct.inputEnd m st.N (st.N ^ 2))
  obtain ⟨z2, hz2_exec, hz2_mem, hz2_st, hz2_other⟩ :=
    exec_copyVec (W := W) (fun i : Fin 15 => fillBank (fillSrc ⟨i.val, by omega⟩)) stateReg
      z1 (fun a b h => Fin.ext (by
        have := congrArg Fin.val (hfill_inj h); dsimp only [fillSrc] at this; omega))
      (fun i j => (hlow_ne_fill (stateReg j) (hctrl_lt.2.2 j) _).symm)
  have hz2_low : ∀ r : Fin R, r.val < offInit → z2.regs r = z.regs r := fun r hr => by
    rw [hz2_other r (fun j => (hlow_ne_fill r hr _).symm)]
    simp [z1, Data.set, hlow_ne_fill r hr]
  have hb3 : ExecWithin (B := .standard) W
      (.op (.copy (fillBank (fillSrc ⟨15, by omega⟩)) blkReg))
      z2 (z2.set (fillBank (fillSrc ⟨15, by omega⟩)) blk) 1 := by
    have h : z2.regs blkReg = blk := hz2_low blkReg hctrl_lt.2.1
    rw [← h]; exact ExecWithin.copy
  let z3 := z2.set (fillBank (fillSrc ⟨15, by omega⟩)) blk
  have hz3_exec := hb1.seq (hz2_exec.seq hb3)
  have hz3_bd : z3.Bounded W := hz3_exec.bounded hz_bd
  have hz3_mem : z3.mem = z.mem := hz2_mem
  have hz3_fr : z3.regs (fillBank fillFr) = st.b + QueriedProduct.inputEnd m st.N (st.N ^ 2) := by
    have h1 : fillBank fillFr ≠ fillBank (fillSrc ⟨15, by omega⟩) := fun h => by
      have := congrArg Fin.val (hfill_inj h); simp [fillFr, fillSrc] at this
    simp only [z3, Data.set, Function.update_of_ne h1]
    rw [hz2_other _ (fun i h => by
      have := congrArg Fin.val (hfill_inj h); simp [fillFr, fillSrc] at this)]
    simp [z1, Data.set]
  have hz3_src : ∀ i : Fin 16, z3.regs (fillBank (fillSrc i)) =
      appendWords encLoopState wordWords (st, blk) i := by
    intro i
    by_cases hi15 : i.val < 15
    · have h1 : fillBank (fillSrc i) ≠ fillBank (fillSrc ⟨15, by omega⟩) := fun h => by
        have := congrArg Fin.val (hfill_inj h); simp [fillSrc] at this; omega
      simp only [z3, Data.set, Function.update_of_ne h1]
      have h2 := hz2_st ⟨i.val, hi15⟩
      have hst_ne := hlow_ne_fill (stateReg ⟨i.val, hi15⟩) (hctrl_lt.2.2 _) fillFr
      rw [show z1.regs (stateReg ⟨i.val, hi15⟩) = z.regs (stateReg ⟨i.val, hi15⟩) by
        simp [z1, Data.set, hst_ne], hz_state] at h2
      rw [show fillSrc i = fillSrc ⟨(⟨i.val, hi15⟩ : Fin 15).val, by omega⟩ from rfl, h2]
      have hcast : i = Fin.castAdd 1 ⟨i.val, hi15⟩ := Fin.ext rfl
      conv_rhs => rw [hcast, appendWords_castAdd]
    · have hi_eq : i = ⟨15, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq]; simp only [z3, Data.set, Function.update_self]
      have hnat : (⟨15, by omega⟩ : Fin 16) = Fin.natAdd 15 (0 : Fin 1) := Fin.ext rfl
      rw [hnat, appendWords_natAdd]; rfl
  let sFill : Memory.State := ⟨z.mem, st.b + QueriedProduct.inputEnd m st.N (st.N ^ 2)⟩
  have hfy := blockFillYProg_spec_eq isCP (w := W) st blk hn hd Y sFill
    hst_D hst_M hM_le_d4 hblk_end (by omega) (by omega) (by omega) (by omega)
    (by simp only [sFill, QueriedProduct.inputEnd, hDm_eq]; omega)
    (fun j k => by
      have hj_mul : (j.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d j.isLt
      rw [Nat.add_one_mul] at hj_mul
      change z.mem (3 + n * d + j.val * d + k.val) = _
      rw [hz_in _ (by omega)]; exact hx_Y j k)
    hz_off
    (hfit.of_le (by
      have hinp : 5 + 2 * (st.N * st.d4) ≤ QueriedProduct.inputEnd m st.N (st.N ^ 2) := by
        simp only [QueriedProduct.inputEnd, hDm_eq]; omega
      have hNd : st.N * d ≤ n * d := Nat.mul_le_mul_right d hN_le
      have hsum_b : (st.q + 1) * st.M_tot + st.N * d ≤ st.b := by omega
      have hwin_inp : QueriedProduct.inputEnd m st.N (st.N ^ 2) ≤
          MemoryWindow.dynamicWindowSize 128 st.S_param :=
        (hout_win.1.trans (Nat.le_add_right _ _)).trans hout_win.2.le
      omega))
  obtain ⟨z4, hz4_exec, _, hz4_st, _, hz4_other⟩ :=
    exec_realized_bank (W := W) emitFill hFill fillBank hfill_inj (st, blk) z3 hz3_bd
      (st.b + QueriedProduct.inputEnd m st.N (st.N ^ 2)) hz3_fr hz3_src
      (hz3_mem.symm ▸ hfy.1) (hz3_mem.symm ▸ hfy.2.1)
  rw [hz3_mem] at hz4_exec hz4_st
  have hz4_time : CFill * (memoryCost (blockFillYProg isCP (st, blk)) sFill +
      blockFillYWork isCP (st, blk) sFill + 1) ≤ T_fill :=
    Nat.mul_le_mul_left CFill (by have := hfy.2.2.1; have := hfy.2.2.2.1; omega)
  have hstep4 : ExecWithin W (fillCode.rename fillBank) z3 z4 T_fill := hz4_exec.mono hz4_time
  have hz4_mem_eq : z4.mem =
      ((Memory.spec 0).clientState sFill (blockFillYProg isCP (st, blk))).mem :=
    congrArg Memory.State.mem hz4_st
  have hz4_low : ∀ r : Fin R, r.val < offInit → z4.regs r = z.regs r := fun r hr => by
    rw [hz4_other r (fun j => (hlow_ne_fill r hr j).symm)]
    simp only [z3, Data.set, Function.update_of_ne (hlow_ne_fill r hr _)]
    exact hz2_low r hr
  have hb_dm1 : ExecWithin (B := .standard) W
      (.op (.copy (dmBank DenseMatMul.baseReg) (stateReg 11)))
      z4 (z4.set (dmBank DenseMatMul.baseReg) st.b) 1 := by
    have h : z4.regs (stateReg 11) = st.b := by
      rw [hz4_low (stateReg 11) (hctrl_lt.2.2 11), hz_state 11]; rfl
    rw [← h]; exact ExecWithin.copy
  let z5 := z4.set (dmBank DenseMatMul.baseReg) st.b
  have hb_dm2 : ExecWithin (B := .standard) W
      (.op (.copy (dmBank DenseMatMul.sizeParam) (stateReg 12)))
      z5 (z5.set (dmBank DenseMatMul.sizeParam) st.S_param) 1 := by
    have h : z5.regs (stateReg 12) = st.S_param := by
      simp only [z5, Data.set,
        Function.update_of_ne (hlow_ne_dm (stateReg 12) (hctrl_lt.2.2 12) _)]
      rw [hz4_low (stateReg 12) (hctrl_lt.2.2 12), hz_state 12]; rfl
    rw [← h]; exact ExecWithin.copy
  let z6 := z5.set (dmBank DenseMatMul.sizeParam) st.S_param
  have hz6_base : (z6.comap dmBank).regs DenseMatMul.baseReg = st.b := by
    have hne : dmBank DenseMatMul.baseReg ≠ dmBank DenseMatMul.sizeParam := fun h => by
      have := hdm_inj h; revert this; decide
    simp [Data.comap, z6, z5, Data.set, hne]
  have hz6_S : (z6.comap dmBank).regs DenseMatMul.sizeParam = st.S_param := by
    simp [Data.comap, z6, Data.set]
  have hz6_in : ∀ a < QueriedProduct.inputEnd m st.N (st.N ^ 2),
      (z6.comap dmBank).mem (st.b + a) =
        (State.init (QueriedProduct.input false (10 * m)
          (padInnerLeft (D' := D m) LMat)
          (padInnerRight (D' := D m) (RMat blk hblk_lt))
          (allPairs st.N)) : State 160).data.mem a := by
    refine queriedProduct_input_mem_eq LMat (RMat blk hblk_lt) z4.mem st.b
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hz4_mem_eq, hfy.2.2.2.2.2.1 _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
      exact hz_h0
    · rw [hz4_mem_eq, hfy.2.2.2.2.2.1 _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
      exact hz_h1
    · rw [hz4_mem_eq, hfy.2.2.2.2.2.1 _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
      exact hz_h2
    · rw [hz4_mem_eq, hfy.2.2.2.2.2.1 _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
      exact hz_h3
    · rw [hz4_mem_eq, hfy.2.2.2.2.2.1 _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
      exact hz_h4
    · intro i c
      have hc_lt : i.val * D m + c.val < st.N * st.d4 := by
        have h1 : (i.val + 1) * st.d4 ≤ st.N * st.d4 := Nat.mul_le_mul_right st.d4 i.isLt
        rw [Nat.add_one_mul] at h1
        have h2 : c.val < st.d4 := Nat.lt_of_lt_of_eq c.isLt hDm_eq
        have h3 : i.val * D m = i.val * st.d4 := congrArg (i.val * ·) hDm_eq
        omega
      rw [hz4_mem_eq, hfy.2.2.2.2.2.1 _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
      exact hz_X' i c
    · intro c j
      have haddr : st.b + 5 + st.N * D m + c.val * st.N + j.val =
          st.b + 5 + st.N * st.d4 + c.val * st.N + j.val := by omega
      rw [hz4_mem_eq, haddr, hfy.2.2.2.2.2.2 ⟨c.val, Nat.lt_of_lt_of_eq c.isLt hDm_eq⟩ j]
      congr 1
      have hD' : (if (if isCP then 2 else 0) = 0 then d else d + d) = st.D := by
        rw [hst_D]; cases isCP <;> rfl
      by_cases hc : c.val < st.M_tot
      · rw [padInnerRight_apply_lt _ _ _ hc,
          padInnerRight_apply_lt _ _ _ (by rw [hD', ← hst_M]; exact hc)]
        exact (hRMat_eq blk hblk_lt ⟨c.val, hc⟩ j).symm
      · rw [padInnerRight_apply_ge _ _ _ hc,
          padInnerRight_apply_ge _ _ _ (by rw [hD', ← hst_M]; exact hc)]
    · intro i j
      rw [hz4_mem_eq, hDm_eq]
      have h1 := hfy.2.2.2.2.2.1
        (st.b + 5 + 2 * (st.N * st.d4) + 2 * (i.val * st.N + j.val))
        (Or.inr (Or.inr (Or.inr (by omega))))
      have h2 := hfy.2.2.2.2.2.1
        (st.b + 5 + 2 * (st.N * st.d4) + 2 * (i.val * st.N + j.val) + 1)
        (Or.inr (Or.inr (Or.inr (by omega))))
      rw [h1, h2, ← hDm_eq]; exact hz_Q i j
  obtain ⟨z7, hz7_exec, ⟨_, hz7_out, _, hz7_vals, hz7_inp_pres, hz7_out_pres⟩, hz7_frame⟩ :=
    ExecWithin.rename_post hdm_inj
      (DenseMatMul.exec LMat (RMat blk hblk_lt) hM10 hN50 hLMat_abs (hRMat_abs blk hblk_lt)
        hA_bound_le (z6.comap dmBank) hz6_base hz6_S hwin_fit hz6_in)
  have hz7_vals' : ∀ (i j : Fin st.N),
      z7.mem (outPtr + (i.val * st.N + j.val)) = Signed.encode ((LMat * RMat blk hblk_lt) i j) :=
    hz7_vals
  have hz7_inp_pres' : ∀ a < QueriedProduct.inputEnd m st.N (st.N ^ 2),
      z7.mem (st.b + a) = z4.mem (st.b + a) := hz7_inp_pres
  have hz7_out_pres' : ∀ a,
      a < st.b ∨ st.b + MemoryWindow.dynamicWindowSize 128 st.S_param ≤ a →
        z7.mem a = z4.mem a := hz7_out_pres
  have hz7_bd : z7.Bounded W :=
    (hz3_exec.seq (hstep4.seq (hb_dm1.seq (hb_dm2.seq hz7_exec)))).bounded hz_bd
  have hz7_low : ∀ r : Fin R, r.val < offInit → z7.regs r = z.regs r := fun r hr => by
    rw [hz7_frame r (fun j => (hlow_ne_dm r hr j).symm)]
    simp only [z6, z5, Data.set, Function.update_of_ne (hlow_ne_dm r hr _)]
    exact hz4_low r hr
  have hz7_hdr : ∀ k < 5, z7.mem (st.b + k) = z.mem (st.b + k) := fun k hk => by
    rw [hz7_inp_pres' k (by dsimp only [QueriedProduct.inputEnd]; omega), hz4_mem_eq,
      hfy.2.2.2.2.2.1 _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
  refine ⟨z7, fun tail zNext T_tail htail =>
      (hb1.seq (hz2_exec.seq (hb3.seq (hstep4.seq (hb_dm1.seq (hb_dm2.seq (hz7_exec.seq htail)))))))
        |>.mono (phaseB_b12_le T_fill T_dm T_tail),
    hz7_bd, hz7_out, hz7_low, hz7_vals',
    fun a ha => by rw [hz7_out_pres' a (Or.inl (by omega)),
      hz4_mem_eq]; exact hfy.2.2.2.2.2.1 a (Or.inl ha),
    fun t ht => by
      rw [hz7_out_pres' _ (Or.inl (by omega)), hz4_mem_eq,
        hfy.2.2.2.2.2.1 _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]
      exact hz_off t ht,
    by simpa only [Nat.add_zero] using (hz7_hdr 0 (by decide)).trans (by simpa using hz_h0),
    (hz7_hdr 1 (by decide)).trans hz_h1, (hz7_hdr 2 (by decide)).trans hz_h2,
    (hz7_hdr 3 (by decide)).trans hz_h3, (hz7_hdr 4 (by decide)).trans hz_h4,
    fun i c => by
      have hc_lt : i.val * D m + c.val < st.N * D m := by
        have h1 : (i.val + 1) * D m ≤ st.N * D m := Nat.mul_le_mul_right (D m) i.isLt
        rw [Nat.add_one_mul] at h1; have h2 := c.isLt; omega
      have haddr : st.b + 5 + i.val * D m + c.val = st.b + (5 + i.val * D m + c.val) := by omega
      rw [haddr, hz7_inp_pres' _ (by dsimp only [QueriedProduct.inputEnd]; omega), ← haddr,
        hz4_mem_eq, hfy.2.2.2.2.2.1 _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
      exact hz_X' i c,
    fun i j => by
      have hij_lt : i.val * st.N + j.val < st.N ^ 2 := by
        have h1 : (i.val + 1) * st.N ≤ st.N * st.N := Nat.mul_le_mul_right st.N i.isLt
        rw [Nat.add_one_mul, hNsq] at h1; have h2 := j.isLt; omega
      have ha1 : st.b + 5 + 2 * (st.N * D m) + 2 * (i.val * st.N + j.val) =
          st.b + (5 + 2 * (st.N * D m) + 2 * (i.val * st.N + j.val)) := by omega
      have ha2 : st.b + 5 + 2 * (st.N * D m) + 2 * (i.val * st.N + j.val) + 1 =
          st.b + (5 + 2 * (st.N * D m) + 2 * (i.val * st.N + j.val) + 1) := by omega
      constructor
      · rw [ha1, hz7_inp_pres' _ (by dsimp only [QueriedProduct.inputEnd]; omega), ← ha1,
          hz4_mem_eq, hfy.2.2.2.2.2.1 _ (Or.inr (Or.inr (Or.inr (by omega))))]
        exact (hz_Q i j).1
      · rw [ha2, hz7_inp_pres' _ (by dsimp only [QueriedProduct.inputEnd]; omega), ← ha2,
          hz4_mem_eq, hfy.2.2.2.2.2.1 _ (Or.inr (Or.inr (Or.inr (by omega))))]
        exact (hz_Q i j).2⟩

/-- Exact `ExecWithin.loop_potential` execution of Phase B (`s` blocks of
`blockFillYProg → DenseMatMul.code → blockScanProg`) on an opaque `st : LoopState`. -/
theorem polyMethod_phaseB_exec (isCP : Bool) {nFill CFill nScan CScan R W n d : ℕ}
    (emitFill :
      ∀ {r : ℕ}, Fin r → (Fin (15 + 1) → Fin r) → (Fin (1 + nFill + 1) → Fin r) → Code .exact r)
    (hFill : Realizes.SpecWith .exact (fun {r} => Realizes.execWithin .exact)
      (blockFillYProg isCP) (appendWords encLoopState wordWords) wordWords
      (BlockFillYSafe isCP) (blockFillYWork isCP) nFill CFill (fun {r} => emitFill))
    (emitScan :
      ∀ {r : ℕ}, Fin r → (Fin (15 + (1 + 1)) → Fin r) → (Fin (1 + nScan + 1) → Fin r) →
        Code .exact r)
    (hScan : Realizes.SpecWith .exact (fun {r} => Realizes.execWithin .exact)
      (blockScanProg isCP) (appendWords encLoopState (appendWords wordWords wordWords)) wordWords
      (BlockScanSafe isCP) (blockScanWork isCP) nScan CScan (fun {r} => emitScan))
    (offInit : ℕ) (frSaveReg nSqReg blkReg oneReg : Fin R) (stateReg : Fin 15 → Fin R)
    (fillBank : Fin (1 + 16 + (1 + nFill + 1)) → Fin R)
    (dmBank : Fin 170 → Fin R)
    (scanBank : Fin (1 + 17 + (1 + nScan + 1)) → Fin R)
    (hfill_inj : fillBank.Injective) (hdm_inj : dmBank.Injective) (hscan_inj : scanBank.Injective)
    (hctrl_lt : frSaveReg.val < offInit ∧ nSqReg.val < offInit ∧ blkReg.val < offInit ∧
      oneReg.val < offInit ∧ ∀ i : Fin 15, (stateReg i).val < offInit)
    (hctrl_ne : frSaveReg ≠ blkReg ∧ nSqReg ≠ blkReg ∧ oneReg ≠ blkReg ∧
      ∀ i : Fin 15, stateReg i ≠ blkReg)
    (hlow_ne_fill : ∀ r : Fin R, r.val < offInit → ∀ j, r ≠ fillBank j)
    (hlow_ne_dm : ∀ r : Fin R, r.val < offInit → ∀ j, r ≠ dmBank j)
    (hlow_ne_scan : ∀ r : Fin R, r.val < offInit → ∀ j, r ≠ scanBank j)
    (hdm_ne_scan : ∀ i j, dmBank i ≠ scanBank j)
    (st : LoopState) (hn : st.n = n) (hd : st.d = d) (budget B : ℕ)
    (X Y : Fin n → Fin d → Bool)
    (LMat : Matrix (Fin st.N) (Fin st.M_tot) ℤ)
    (RMat : (blk : ℕ) → (blk < st.s) → Matrix (Fin st.M_tot) (Fin st.N) ℤ)
    (xA : Data R) (s₀ : Memory.State)
    (hst_D : st.D = if isCP then d + d else d)
    (hst_M : st.M_tot = pascalTotalLen st.D st.q)
    (hst_d4 : st.d4 = 4 ^ Nat.clog 4 st.M_tot)
    (hst_meta : st.metaBase = 3 + 2 * (n * d))
    (hst_len : st.lenBase = st.metaBase + 8 + (st.q + 1))
    (hst_off : st.offBase = st.lenBase + (st.q + 1))
    (hst_buf : st.bufBase = st.offBase + (st.q + 1))
    (hst_b : st.b = st.bufBase + (st.q + 1) * st.M_tot + st.M_tot)
    (hNs : st.N * st.s ≤ n) (hM10 : st.M_tot ^ 10 ≤ st.N) (hN50 : 10 ^ 50 ≤ st.N)
    (hs_pos : 0 < st.s) (hB1 : 1 ≤ B)
    (hS_eq : st.S_param = st.N + st.N ^ 2 + st.s * B ^ st.q + 3)
    (hbud_le : budget ≤ n * n + 1)
    (hx_X : ∀ (i : Fin n) (k : Fin d), s₀.mem (3 + i.val * d + k.val) = if X i k then 1 else 0)
    (hx_Y : ∀ (j : Fin n) (k : Fin d),
      s₀.mem (3 + n * d + j.val * d + k.val) = if Y j k then 1 else 0)
    (hLMat_abs : ∀ i c, |LMat i c| ≤ ((st.s * B ^ st.q : ℕ) : ℤ))
    (hRMat_abs : ∀ blk (hblk : blk < st.s) c j, |RMat blk hblk c j| ≤ ((st.s * B ^ st.q : ℕ) : ℤ))
    (hRMat_eq : ∀ blk (hblk : blk < st.s) (c : Fin st.M_tot) (j : Fin st.N),
      RMat blk hblk c j =
        pascalRightMat st.q (fun j' : Fin st.N =>
          modeVec (if isCP then 2 else 0) (Y ⟨blk * st.N + j'.val, by
            have h1 : (blk + 1) * st.N ≤ st.s * st.N := Nat.mul_le_mul_right st.N hblk
            rw [Nat.mul_comm st.s st.N, Nat.add_one_mul] at h1; omega⟩))
          ⟨c.val, by
            have hD' : (if (if isCP then 2 else 0) = 0 then d else d + d) = st.D := by
              rw [hst_D]; cases isCP <;> rfl
            rw [hD', ← hst_M]; exact c.isLt⟩ j)
    (hfit : Fits W (2 * (st.b + 4 * MemoryWindow.dynamicWindowSize 128 st.S_param) +
      16 * (st.s + 1) * B ^ (st.q + 1) + 4 * (n * n) + 4 * n + 4 * d + 4 * st.N + 4 * st.q + 64))
    (hxA_blk : xA.regs blkReg = 0)
    (hxA_bd : xA.Bounded W)
    (hxA_fr : xA.regs frSaveReg =
      st.b + QueriedProduct.inputEnd (Nat.clog 4 st.M_tot) st.N (st.N ^ 2))
    (hxA_nsq : xA.regs nSqReg = st.N * st.N)
    (hxA_one : xA.regs oneReg = 1)
    (hxA_state : ∀ i : Fin 15, xA.regs (stateReg i) = encLoopState st i)
    (hxA_in : ∀ a < 3 + 2 * (n * d), xA.mem a = s₀.mem a)
    (hxA_off : ∀ t ≤ st.q, xA.mem (st.offBase + t) = pascalPrefixLen st.D t)
    (hxA_h0 : xA.mem st.b = 4 + 2 * (st.N * D (Nat.clog 4 st.M_tot)) + 2 * st.N ^ 2)
    (hxA_h1 : xA.mem (st.b + 1) = 10 * Nat.clog 4 st.M_tot)
    (hxA_h2 : xA.mem (st.b + 2) = Nat.clog 4 st.M_tot)
    (hxA_h3 : xA.mem (st.b + 3) = st.N)
    (hxA_h4 : xA.mem (st.b + 4) = st.N ^ 2)
    (hxA_X' : ∀ (i : Fin st.N) (c : Fin (D (Nat.clog 4 st.M_tot))),
      xA.mem (st.b + 5 + i.val * D (Nat.clog 4 st.M_tot) + c.val) =
        Signed.encode (padInnerLeft (D' := D (Nat.clog 4 st.M_tot)) LMat i c))
    (hxA_Q : ∀ (i j : Fin st.N),
      xA.mem (st.b + 5 + 2 * (st.N * D (Nat.clog 4 st.M_tot)) + 2 * (i.val * st.N + j.val)) =
        i.val ∧
      xA.mem (st.b + 5 + 2 * (st.N * D (Nat.clog 4 st.M_tot)) + 2 * (i.val * st.N + j.val) + 1) =
        j.val)
    (hxA_rem : xA.mem (st.metaBase + 4) = budget)
    (hxA_best : BestInv isCP X Y st.metaBase (fun _ _ => False) xA.mem) :
    let fillFr : Fin (1 + 16 + (1 + nFill + 1)) := ⟨0, by omega⟩
    let fillSrc : Fin 16 → Fin (1 + 16 + (1 + nFill + 1)) := fun i => ⟨1 + i.val, by omega⟩
    let fillTmp : Fin (1 + nFill + 1) → Fin (1 + 16 + (1 + nFill + 1)) :=
      fun j => ⟨1 + (15 + 1) + j.val, by omega⟩
    let fillCode : Code .standard (1 + 16 + (1 + nFill + 1)) :=
      (emitFill fillFr fillSrc fillTmp).mapSimulates .exactStandard
    let scanFr : Fin (1 + 17 + (1 + nScan + 1)) := ⟨0, by omega⟩
    let scanSrc : Fin 17 → Fin (1 + 17 + (1 + nScan + 1)) := fun i => ⟨1 + i.val, by omega⟩
    let scanTmp : Fin (1 + nScan + 1) → Fin (1 + 17 + (1 + nScan + 1)) :=
      fun j => ⟨1 + (15 + (1 + 1)) + j.val, by omega⟩
    let scanCode : Code .standard (1 + 17 + (1 + nScan + 1)) :=
      (emitScan scanFr scanSrc scanTmp).mapSimulates .exactStandard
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
    let T_fill := CFill * ((st.d4 * st.N + st.N * ((st.q + 1) + 2 +
      st.D * (1 + st.q * (2 * st.M_tot + 3)) + (st.q + 1) * (2 + 2 * st.M_tot))) +
      (st.d4 * st.N + st.N * ((st.q + 1) + st.D * (st.q * (st.M_tot + 1) + 1) +
      (st.q + 1) * (st.M_tot + 1) + 1)) + 1)
    let T_dm := DenseMatMul.timeBound st.N st.S_param
    let T_scan_base := CScan * (2 * (st.N * st.N) + st.N * (st.N + 1) + 1)
    let T_hit := CScan * (1 + st.s * (2 * d + 4) + st.s * (d + 1))
    let isBlkHit : ℕ → Fin st.N → Fin st.N → Prop := fun blk i j =>
      if hblk : blk < st.s then st.thresh2 ≤ Signed.encode ((LMat * RMat blk hblk) i j) else False
    let blkHits : ℕ → ℕ := fun blk =>
      ((Finset.univ : Finset (Fin st.N × Fin st.N)).filter fun ij => isBlkHit blk ij.1 ij.2).card
    ∃ xB,
      ExecWithin W (.loop (.lt blkReg (stateReg 7)) loopBody) xA xB
        (st.s * (T_fill + T_dm + T_scan_base + 42) + budget * T_hit + 2) ∧
      xB.Bounded W ∧
      xB.regs frSaveReg =
        st.b + QueriedProduct.inputEnd (Nat.clog 4 st.M_tot) st.N (st.N ^ 2) ∧
      (∀ i : Fin 15, xB.regs (stateReg i) = encLoopState st i) ∧
      (∀ a < 3 + 2 * (n * d), xB.mem a = s₀.mem a) ∧
      BestInv isCP X Y st.metaBase
        (fun a b => (∑ blk ∈ Finset.range st.s, blkHits blk) ≤ budget ∧
          ∃ blk' < st.s, ∃ (i j : Fin st.N), isBlkHit blk' i j ∧ b.val = blk' * st.N + j.val ∧
          i.val * st.s ≤ a.val ∧ a.val < (i.val + 1) * st.s) xB.mem := by
  intro fillFr fillSrc fillTmp fillCode scanFr scanSrc scanTmp scanCode loopBody
    T_fill T_dm T_scan_base T_hit isBlkHit blkHits
  set m := Nat.clog 4 st.M_tot
  have hNsq : st.N * st.N = st.N ^ 2 := (sq st.N).symm
  have hA_bound_le : st.N + st.N ^ 2 + st.s * B ^ st.q + 2 ≤ st.S_param := by omega
  have hout_win :
      QueriedProduct.inputEnd m st.N (st.N ^ 2) ≤
        QueriedProduct.outputBase (10 * m) m st.N (st.N ^ 2) ∧
      QueriedProduct.outputBase (10 * m) m st.N (st.N ^ 2) + st.N ^ 2 <
        MemoryWindow.dynamicWindowSize 128 st.S_param :=
    output_spans_lt_window (A := st.s * B ^ st.q) hM10 hN50 hA_bound_le
  have hwin_fit : Fits W (st.b + 4 * MemoryWindow.dynamicWindowSize 128 st.S_param) :=
    hfit.of_le (by omega)
  let prefHits : ℕ → ℕ := fun k => ∑ blk ∈ Finset.range k, blkHits blk
  let Φ : Data R → ℕ := fun z =>
    (st.s - z.regs blkReg) * (T_fill + T_dm + T_scan_base + 42) +
      z.mem (st.metaBase + 4) * T_hit
  let Inv : Data R → Prop := fun z =>
    let blk := z.regs blkReg
    blk ≤ st.s ∧ z.Bounded W ∧
    z.regs frSaveReg = st.b + QueriedProduct.inputEnd m st.N (st.N ^ 2) ∧
    z.regs nSqReg = st.N * st.N ∧
    z.regs oneReg = 1 ∧
    (∀ i : Fin 15, z.regs (stateReg i) = encLoopState st i) ∧
    (∀ a < 3 + 2 * (n * d), z.mem a = s₀.mem a) ∧
    (∀ t ≤ st.q, z.mem (st.offBase + t) = pascalPrefixLen st.D t) ∧
    z.mem st.b = 4 + 2 * (st.N * D m) + 2 * st.N ^ 2 ∧
    z.mem (st.b + 1) = 10 * m ∧ z.mem (st.b + 2) = m ∧ z.mem (st.b + 3) = st.N ∧
    z.mem (st.b + 4) = st.N ^ 2 ∧
    (∀ (i : Fin st.N) (c : Fin (D m)),
      z.mem (st.b + 5 + i.val * D m + c.val) = Signed.encode (padInnerLeft (D' := D m) LMat i c)) ∧
    (∀ (i j : Fin st.N),
      z.mem (st.b + 5 + 2 * (st.N * D m) + 2 * (i.val * st.N + j.val)) = i.val ∧
      z.mem (st.b + 5 + 2 * (st.N * D m) + 2 * (i.val * st.N + j.val) + 1) = j.val) ∧
    z.mem (st.metaBase + 4) = budget - prefHits blk ∧
    BestInv isCP X Y st.metaBase
      (fun a b => prefHits blk ≤ budget ∧ ∃ blk' < blk, ∃ (i j : Fin st.N),
        isBlkHit blk' i j ∧ b.val = blk' * st.N + j.val ∧
        i.val * st.s ≤ a.val ∧ a.val < (i.val + 1) * st.s) z.mem
  have hxA_inv : Inv xA := by
    refine ⟨by omega, hxA_bd, hxA_fr, hxA_nsq, hxA_one, hxA_state, hxA_in, hxA_off,
      hxA_h0, hxA_h1, hxA_h2, hxA_h3, hxA_h4, hxA_X', hxA_Q, ?_, ?_⟩
    · rw [hxA_blk, hxA_rem]; simp [prefHits]
    · rw [hxA_blk]
      exact BestInv_mono (fun _ _ h => by rcases h with ⟨_, b', hb', _⟩; omega) hxA_best
  obtain ⟨xB, hxB_exec, hxB_inv, hxB_cond⟩ :=
    ExecWithin.loop_potential (w := W) (cond := .lt blkReg (stateReg 7)) (body := loopBody)
      Inv Φ (fun z hz hcond => by
        obtain ⟨hblk_le, hz_bd, hz_fr, hz_nsq, hz_one, hz_state, hz_in, hz_off, hz_h0, hz_h1,
          hz_h2, hz_h3, hz_h4, hz_X', hz_Q, hz_rem, hz_best⟩ := hz
        set blk := z.regs blkReg
        have hstate7 : z.regs (stateReg 7) = st.s := (hz_state 7).trans rfl
        have hblk_lt : blk < st.s := by simpa [Cond.Holds, hstate7] using hcond
        have hblk_end : (blk + 1) * st.N ≤ n := by
          have h1 : (blk + 1) * st.N ≤ st.s * st.N := Nat.mul_le_mul_right st.N hblk_lt
          rw [Nat.mul_comm st.s st.N] at h1; exact h1.trans hNs
        -- Steps B1 + B2 via `phaseB_fill_dm_step`
        obtain ⟨z7, hz7_cps, hz7_bd, hz7_out_eq, hz7_low, hz7_vals', hz7_lt_len, hz7_off,
          hz7_h0, hz7_h1, hz7_h2, hz7_h3, hz7_h4, hz7_X', hz7_Q⟩ :=
          phaseB_fill_dm_step isCP emitFill hFill offInit frSaveReg blkReg stateReg fillBank dmBank
            hfill_inj hdm_inj ⟨hctrl_lt.1, hctrl_lt.2.2.1, hctrl_lt.2.2.2.2⟩ hlow_ne_fill hlow_ne_dm
            st hn hd B Y LMat RMat z s₀ hst_D hst_M hst_d4 hst_meta hst_len hst_off hst_buf hst_b
            hNs hM10 hN50 hs_pos hS_eq hx_Y hLMat_abs hRMat_abs hRMat_eq hfit hblk_lt hz_bd hz_fr
            hz_state hz_in hz_off hz_h0 hz_h1 hz_h2 hz_h3 hz_h4 hz_X' hz_Q
        set outPtr := st.b + QueriedProduct.outputBase (10 * m) m st.N (st.N ^ 2)
        have hout_eq : outPtr = st.b + QueriedProduct.outputBase (10 * m) m st.N (st.N ^ 2) := rfl
        -- Step B3: `blockScanProg` + `blk++`
        have hb_sfr : ExecWithin (B := .standard) W
            (.op (.bin .add (scanBank scanFr) (dmBank DenseMatMul.outReg) nSqReg))
            z7 (z7.set (scanBank scanFr) (outPtr + st.N * st.N)) 1 := by
          have hz7_nsq : z7.regs nSqReg = st.N * st.N :=
            (hz7_low nSqReg hctrl_lt.2.1).trans hz_nsq
          have hfit_sfr : Fits W (outPtr + st.N * st.N) :=
            hwin_fit.of_le (by rw [hout_eq, hNsq]; have := hout_win.2; omega)
          have hbin := ExecWithin.bin (w := W) (f := .add)
            (d := scanBank scanFr) (i := dmBank DenseMatMul.outReg) (j := nSqReg) (x := z7)
            (by simp only [BinOp.eval, hz7_out_eq, hz7_nsq]; exact hfit_sfr)
          simpa only [BinOp.eval, hz7_out_eq, hz7_nsq] using hbin
        let z8 := z7.set (scanBank scanFr) (outPtr + st.N * st.N)
        obtain ⟨z9, hz9_exec, hz9_mem, hz9_st, hz9_other⟩ :=
          exec_copyVec (W := W) (fun i : Fin 15 => scanBank (scanSrc ⟨i.val, by omega⟩)) stateReg
            z8 (fun a b h => Fin.ext (by
              have := congrArg Fin.val (hscan_inj h); dsimp only [scanSrc] at this; omega))
            (fun i j => (hlow_ne_scan (stateReg j) (hctrl_lt.2.2.2.2 j) _).symm)
        have hz9_low : ∀ r : Fin R, r.val < offInit → z9.regs r = z.regs r := fun r hr => by
          rw [hz9_other r (fun j => (hlow_ne_scan r hr _).symm)]
          simp only [z8, Data.set, Function.update_of_ne (hlow_ne_scan r hr _)]
          exact hz7_low r hr
        have hb_sblk : ExecWithin (B := .standard) W
            (.op (.copy (scanBank (scanSrc ⟨15, by omega⟩)) blkReg))
            z9 (z9.set (scanBank (scanSrc ⟨15, by omega⟩)) blk) 1 := by
          have h : z9.regs blkReg = blk := hz9_low blkReg hctrl_lt.2.2.1
          rw [← h]; exact ExecWithin.copy
        let z10 := z9.set (scanBank (scanSrc ⟨15, by omega⟩)) blk
        have hb_sout : ExecWithin (B := .standard) W
            (.op (.copy (scanBank (scanSrc ⟨16, by omega⟩)) (dmBank DenseMatMul.outReg)))
            z10 (z10.set (scanBank (scanSrc ⟨16, by omega⟩)) outPtr) 1 := by
          have hr : z10.regs (dmBank DenseMatMul.outReg) = outPtr := by
            simp only [z10, Data.set, Function.update_of_ne (hdm_ne_scan _ _)]
            rw [hz9_other _ (fun i => (hdm_ne_scan _ _).symm)]
            simp [z8, Data.set, hdm_ne_scan, hz7_out_eq]
          rw [← hr]; exact ExecWithin.copy
        let z11 := z10.set (scanBank (scanSrc ⟨16, by omega⟩)) outPtr
        have hz11_bd : z11.Bounded W :=
          (hb_sfr.seq (hz9_exec.seq (hb_sblk.seq hb_sout))).bounded hz7_bd
        have hz11_mem : z11.mem = z7.mem := hz9_mem
        have hz11_fr : z11.regs (scanBank scanFr) = outPtr + st.N * st.N := by
          have h1 : scanBank scanFr ≠ scanBank (scanSrc ⟨16, by omega⟩) := fun h => by
            have := congrArg Fin.val (hscan_inj h); simp [scanFr, scanSrc] at this
          have h2 : scanBank scanFr ≠ scanBank (scanSrc ⟨15, by omega⟩) := fun h => by
            have := congrArg Fin.val (hscan_inj h); simp [scanFr, scanSrc] at this
          simp only [z11, z10, Data.set, Function.update_of_ne h1, Function.update_of_ne h2]
          rw [hz9_other _ (fun i h => by
            have := congrArg Fin.val (hscan_inj h); simp [scanFr, scanSrc] at this)]
          simp [z8, Data.set]
        have hz11_src : ∀ i : Fin 17, z11.regs (scanBank (scanSrc i)) =
            appendWords encLoopState (appendWords wordWords wordWords) (st, (blk, outPtr)) i := by
          intro i
          by_cases hi15 : i.val < 15
          · have h1 : scanBank (scanSrc i) ≠ scanBank (scanSrc ⟨16, by omega⟩) := fun h => by
              have := congrArg Fin.val (hscan_inj h); simp [scanSrc] at this; omega
            have h2 : scanBank (scanSrc i) ≠ scanBank (scanSrc ⟨15, by omega⟩) := fun h => by
              have := congrArg Fin.val (hscan_inj h); simp [scanSrc] at this; omega
            simp only [z11, z10, Data.set, Function.update_of_ne h1, Function.update_of_ne h2]
            have h3 := hz9_st ⟨i.val, hi15⟩
            have hne := hlow_ne_scan (stateReg ⟨i.val, hi15⟩) (hctrl_lt.2.2.2.2 _) scanFr
            rw [show z8.regs (stateReg ⟨i.val, hi15⟩) = z7.regs (stateReg ⟨i.val, hi15⟩) by
              simp [z8, Data.set, hne],
              hz7_low (stateReg ⟨i.val, hi15⟩) (hctrl_lt.2.2.2.2 _), hz_state] at h3
            rw [show scanSrc i = scanSrc ⟨(⟨i.val, hi15⟩ : Fin 15).val, by omega⟩ from rfl, h3]
            have hcast : i = Fin.castAdd 2 ⟨i.val, hi15⟩ := Fin.ext rfl
            conv_rhs => rw [hcast, appendWords_castAdd]
          · by_cases hi16 : i.val = 15
            · have heq : i = ⟨15, by omega⟩ := Fin.ext hi16
              rw [heq]
              have h1 : scanBank (scanSrc ⟨15, by omega⟩) ≠ scanBank (scanSrc ⟨16, by omega⟩) :=
                fun h => by have := congrArg Fin.val (hscan_inj h); simp [scanSrc] at this
              simp only [z11, z10, Data.set, Function.update_of_ne h1, Function.update_self]
              have hnat : (⟨15, by omega⟩ : Fin 17) =
                  Fin.natAdd 15 (Fin.castAdd 1 (0 : Fin 1)) := Fin.ext rfl
              rw [hnat, appendWords_natAdd, appendWords_castAdd]; rfl
            · have heq : i = ⟨16, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [heq]; simp only [z11, Data.set, Function.update_self]
              have hnat : (⟨16, by omega⟩ : Fin 17) = Fin.natAdd 15 (Fin.natAdd 1 (0 : Fin 1)) :=
                Fin.ext rfl
              rw [hnat, appendWords_natAdd, appendWords_natAdd]; rfl
        have hz7_rem_eq : z7.mem (st.metaBase + 4) = budget - prefHits blk := by
          rw [hz7_lt_len _ (by omega)]; exact hz_rem
        have hz7_bud_le : z7.mem (st.metaBase + 4) ≤ n * n + 1 := by omega
        let sScan : Memory.State := ⟨z7.mem, outPtr + st.N * st.N⟩
        have hsc := blockScanProg_spec_eq isCP (w := W) st blk outPtr hn hd X Y _ sScan
          hNs hblk_end (by omega) (by have := hout_win.1; omega) le_rfl
          (fun a k => by
            have ha_mul : (a.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d a.isLt
            rw [Nat.add_one_mul] at ha_mul
            change z7.mem (3 + a.val * d + k.val) = _
            rw [hz7_lt_len _ (by omega), hz_in _ (by omega)]; exact hx_X a k)
          (fun b k => by
            have hb_mul : (b.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d b.isLt
            rw [Nat.add_one_mul] at hb_mul
            change z7.mem (3 + n * d + b.val * d + k.val) = _
            rw [hz7_lt_len _ (by omega), hz_in _ (by omega)]; exact hx_Y b k)
          (BestInv_congr (fun k hk => (hz7_lt_len _ (by omega)).symm) hz_best)
          (hfit.of_le (by
            have h1 := hout_win.2; rw [hNsq] at *
            change 2 * outPtr + 2 * (st.N ^ 2) + st.N + n + d +
              z7.mem (st.metaBase + 4) + 16 ≤ _
            omega))
        obtain ⟨z12, hz12_exec, _, hz12_st, _, hz12_other⟩ :=
          exec_realized_bank (W := W) emitScan hScan scanBank hscan_inj (st, (blk, outPtr))
            z11 hz11_bd (outPtr + st.N * st.N) hz11_fr hz11_src
            (hz11_mem.symm ▸ hsc.1) (hz11_mem.symm ▸ hsc.2.1)
        rw [hz11_mem] at hz12_exec hz12_st
        have hz12_mem_eq : z12.mem =
            ((Memory.spec 0).clientState sScan (blockScanProg isCP (st, (blk, outPtr)))).mem :=
          congrArg Memory.State.mem hz12_st
        have hz12_low : ∀ r : Fin R, r.val < offInit → z12.regs r = z.regs r := fun r hr => by
          rw [hz12_other r (fun j => (hlow_ne_scan r hr j).symm)]
          simp only [z11, z10, Data.set, Function.update_of_ne (hlow_ne_scan r hr _)]
          exact hz9_low r hr
        have hb_inc : ExecWithin (B := .standard) W (.op (.bin .add blkReg blkReg oneReg))
            z12 (z12.set blkReg (blk + 1)) 1 := by
          have hz12_blk : z12.regs blkReg = blk := hz12_low blkReg hctrl_lt.2.2.1
          have hz12_one : z12.regs oneReg = 1 :=
            (hz12_low oneReg hctrl_lt.2.2.2.1).trans hz_one
          have hfit_blk : Fits W (blk + 1) := hfit.of_le (by
            have h1 : st.s ≤ st.S_param := by
              rw [hS_eq]; have := Nat.one_le_pow st.q B hB1; nlinarith only [this]
            have h2 : st.S_param ≤ MemoryWindow.dynamicWindowSize 128 st.S_param := by
              have ha := Nat.le_pow_clog (by decide : 1 < 2) st.S_param
              have hb : 2 ^ Nat.clog 2 st.S_param ≤ 2 ^ (128 * Nat.clog 2 st.S_param) :=
                Nat.pow_le_pow_right (by decide) (by omega)
              exact ha.trans hb
            omega)
          have hbin := ExecWithin.bin (w := W) (f := .add)
            (d := blkReg) (i := blkReg) (j := oneReg) (x := z12)
            (by simp only [BinOp.eval, hz12_blk, hz12_one]; exact hfit_blk)
          simpa only [BinOp.eval, hz12_blk, hz12_one] using hbin
        let zNext := z12.set blkReg (blk + 1)
        have hhits_eq :
            ((Finset.univ : Finset (Fin st.N × Fin st.N)).filter fun ij =>
              st.thresh2 ≤ sScan.mem (outPtr + ij.1.val * st.N + ij.2.val)).card = blkHits blk := by
          congr 1; ext ij
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBlkHit, hblk_lt, ↓reduceDIte]
          have haddr : outPtr + ij.1.val * st.N + ij.2.val =
              outPtr + (ij.1.val * st.N + ij.2.val) := by omega
          change st.thresh2 ≤ z7.mem (outPtr + ij.1.val * st.N + ij.2.val) ↔ _
          rw [haddr, hz7_vals' ij.1 ij.2]
        have hzNext_rem : zNext.mem (st.metaBase + 4) = budget - prefHits (blk + 1) := by
          change z12.mem (st.metaBase + 4) = _
          rw [hz12_mem_eq, hsc.2.2.2.1, hhits_eq]
          change z7.mem (st.metaBase + 4) - blkHits blk = _
          rw [hz7_rem_eq, Nat.sub_sub]; congr 1
          exact (Finset.sum_range_succ blkHits blk).symm
        have hdrop_eq : z.mem (st.metaBase + 4) - zNext.mem (st.metaBase + 4) =
            sScan.mem (st.metaBase + 4) -
              ((Memory.spec 0).clientState sScan (blockScanProg isCP (st, (blk, outPtr)))).mem
                (st.metaBase + 4) := by
          change z.mem (st.metaBase + 4) - z12.mem (st.metaBase + 4) = _
          rw [hz12_mem_eq, hz_rem]
          change budget - prefHits blk - _ = z7.mem (st.metaBase + 4) - _
          rw [hz7_rem_eq]
        set dRem := z.mem (st.metaBase + 4) - zNext.mem (st.metaBase + 4)
        have hscan_time : CScan * (memoryCost (blockScanProg isCP (st, (blk, outPtr))) sScan +
            blockScanWork isCP (st, (blk, outPtr)) sScan + 1) ≤
            T_scan_base + dRem * T_hit := by
          have h1 := hsc.2.2.2.2.1; have h2 := hsc.2.2.2.2.2.1
          rw [← hdrop_eq] at h1 h2
          dsimp only [T_scan_base, T_hit]
          have h3 : memoryCost (blockScanProg isCP (st, (blk, outPtr))) sScan +
              blockScanWork isCP (st, (blk, outPtr)) sScan + 1 ≤
              (2 * (st.N * st.N) + st.N * (st.N + 1) + 1) +
                dRem * (1 + st.s * (2 * d + 4) + st.s * (d + 1)) := by
            have hadd : dRem * (1 + st.s * (2 * d + 4)) + dRem * (st.s * (d + 1)) =
                dRem * (1 + st.s * (2 * d + 4) + st.s * (d + 1)) := by ring
            omega
          calc CScan * (memoryCost (blockScanProg isCP (st, (blk, outPtr))) sScan +
                blockScanWork isCP (st, (blk, outPtr)) sScan + 1)
              ≤ CScan * ((2 * (st.N * st.N) + st.N * (st.N + 1) + 1) +
                  dRem * (1 + st.s * (2 * d + 4) + st.s * (d + 1))) :=
                Nat.mul_le_mul_left CScan h3
            _ = _ := by ring
        set T_iter := T_fill + T_dm + T_scan_base + dRem * T_hit + 38
        have hstep12 : ExecWithin W (scanCode.rename scanBank) z11 z12
            (T_scan_base + dRem * T_hit) := hz12_exec.mono hscan_time
        have htail_exec :=
          hb_sfr.seq (hz9_exec.seq (hb_sblk.seq (hb_sout.seq (hstep12.seq hb_inc))))
        have hbody_exec : ExecWithin W loopBody z zNext T_iter :=
          (hz7_cps _ _ _ htail_exec).mono (phaseB_b3_le T_fill T_dm T_scan_base (dRem * T_hit))
        have hzNext_pres_lt : ∀ a < st.metaBase, zNext.mem a = z.mem a := fun a ha => by
          change z12.mem a = z.mem a
          rw [hz12_mem_eq, hsc.2.2.2.2.2.2.1 a (Or.inl ha)]
          exact hz7_lt_len a (by omega)
        have hzNext_pres_ge : ∀ a, st.metaBase + 5 ≤ a → zNext.mem a = z7.mem a := fun a ha => by
          change z12.mem a = z7.mem a
          rw [hz12_mem_eq, hsc.2.2.2.2.2.2.1 a (Or.inr ha)]
        refine ⟨zNext, T_iter, hbody_exec, ?_, ?_⟩
        · refine ⟨by simp [zNext, Data.set]; omega, hbody_exec.bounded hz_bd, ?_, ?_, ?_, ?_,
            fun a ha => (hzNext_pres_lt a (by omega)).trans (hz_in a ha),
            fun t ht => (hzNext_pres_ge _ (by omega)).trans (hz7_off t ht),
            (hzNext_pres_ge _ (by omega)).trans hz7_h0,
            (hzNext_pres_ge _ (by omega)).trans hz7_h1,
            (hzNext_pres_ge _ (by omega)).trans hz7_h2,
            (hzNext_pres_ge _ (by omega)).trans hz7_h3,
            (hzNext_pres_ge _ (by omega)).trans hz7_h4,
            fun i c => (hzNext_pres_ge _ (by omega)).trans (hz7_X' i c),
            fun i j => ⟨(hzNext_pres_ge _ (by omega)).trans (hz7_Q i j).1,
              (hzNext_pres_ge _ (by omega)).trans (hz7_Q i j).2⟩, ?_, ?_⟩
          · simp only [zNext, Data.set, Function.update_of_ne hctrl_ne.1]
            exact (hz12_low frSaveReg hctrl_lt.1).trans hz_fr
          · simp only [zNext, Data.set, Function.update_of_ne hctrl_ne.2.1]
            exact (hz12_low nSqReg hctrl_lt.2.1).trans hz_nsq
          · simp only [zNext, Data.set, Function.update_of_ne hctrl_ne.2.2.1]
            exact (hz12_low oneReg hctrl_lt.2.2.2.1).trans hz_one
          · intro i
            simp only [zNext, Data.set, Function.update_of_ne (hctrl_ne.2.2.2 i)]
            exact (hz12_low (stateReg i) (hctrl_lt.2.2.2.2 i)).trans (hz_state i)
          · have hb_next : zNext.regs blkReg = blk + 1 := by simp [zNext, Data.set]
            rw [hb_next]; exact hzNext_rem
          · have hb_next : zNext.regs blkReg = blk + 1 := by simp [zNext, Data.set]
            rw [hb_next]
            change BestInv isCP X Y st.metaBase _ z12.mem
            rw [hz12_mem_eq]
            refine BestInv_mono ?_ hsc.2.2.2.2.2.2.2
            intro a b hab
            obtain ⟨hpref_le, blk', hblk'_lt, i, j, hhit, hb_eq, ha1, ha2⟩ := hab
            have hpref_succ : prefHits (blk + 1) = prefHits blk + blkHits blk :=
              Finset.sum_range_succ blkHits blk
            by_cases heq : blk' = blk
            · subst heq
              refine Or.inr ⟨?_, i, j, ?_, hb_eq, ha1, ha2⟩
              · rw [hhits_eq]; change blkHits blk ≤ z7.mem (st.metaBase + 4)
                rw [hz7_rem_eq]; omega
              · have haddr : outPtr + i.val * st.N + j.val = outPtr + (i.val * st.N + j.val) := by
                  omega
                change st.thresh2 ≤ z7.mem (outPtr + i.val * st.N + j.val)
                rw [haddr, hz7_vals' i j]
                simpa [isBlkHit, hblk_lt] using hhit
            · exact Or.inl ⟨by omega, blk', by omega, i, j, hhit, hb_eq, ha1, ha2⟩
        · have hb_next : zNext.regs blkReg = blk + 1 := by simp [zNext, Data.set]
          have hrem_le : zNext.mem (st.metaBase + 4) ≤ z.mem (st.metaBase + 4) := by
            rw [hzNext_rem, hz_rem]
            exact Nat.sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.le_succ blk)) (fun _ _ _ => Nat.zero_le _)) _
          have hsub_s : st.s - blk = (st.s - (blk + 1)) + 1 := by omega
          have hsub_r : z.mem (st.metaBase + 4) = dRem + zNext.mem (st.metaBase + 4) := by omega
          dsimp only [Φ]
          rw [hb_next, hsub_s, Nat.add_one_mul, hsub_r, Nat.add_mul]
          exact phaseB_pot_le (st.s - (blk + 1)) T_fill T_dm T_scan_base dRem
            (zNext.mem (st.metaBase + 4)) T_hit) hxA_inv
  obtain ⟨hxB_ble, hxB_bd, hxB_fr, _, _, hxB_state, hxB_in, _, _, _, _, _, _, _, _, _, hxB_best⟩ :=
    hxB_inv
  have hxB_blk : xB.regs blkReg = st.s := by
    have hst7 : xB.regs (stateReg 7) = st.s := (hxB_state 7).trans rfl
    have hnot : ¬(xB.regs blkReg < st.s) := by simpa [Cond.Holds, hst7] using hxB_cond
    omega
  have hPhi_xA : Φ xA = st.s * (T_fill + T_dm + T_scan_base + 42) + budget * T_hit := by
    simp [Φ, hxA_blk, hxA_rem]
  rw [hPhi_xA] at hxB_exec
  rw [hxB_blk] at hxB_best
  exact ⟨xB, hxB_exec, hxB_bd, hxB_fr, hxB_state, hxB_in, hxB_best⟩

end Papers.arxiv_2410_22477
