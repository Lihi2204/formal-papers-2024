module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and
   Juha Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary
   Differential Equations", lipics-mfcs-2024-10, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Logic.Function.Basic

import «Papers».lipics_mfcs_2024_10.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Random-Access Turing Machines and Structured Combinators

This module formalizes deterministic Turing machines with a random-access input tape
(`RandomAccessTM`, Definition 6 / Section 2.2) together with structured, step-bounded subroutine
combinators (`TMBlock`: `noop`, `act`, `seq`, `ifElse`, `whileLoop`, `toRandomAccessTM`) and
primitive index-tape operations.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Random-Access Turing Machine Model -/

/-- Alphabet symbols for random-access Turing machine tapes (`blank`, `0`, `1`, `#`). -/
inductive RATMSym : Type
  | blank
  | zero
  | one
  | sep
  deriving DecidableEq, Repr

/-- Head movement direction on a bidirectional tape. -/
inductive TapeMove : Type
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Integer offset `-1, 0, +1` corresponding to a `TapeMove`. -/
@[expose] def TapeMove.delta : TapeMove → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- Length of the LSB-first binary word at cells `0, 1, ...` of `idxTape`, bounded by `fuel`. -/
@[expose] def idxLenAux (idxTape : ℤ → RATMSym) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, j =>
    match idxTape j with
    | .zero | .one => 1 + idxLenAux idxTape fuel (j + 1)
    | _ => 0

/-- Unsigned binary integer stored on the index tape (LSB at cell `0`). -/
@[expose] def readIdxAddr (bound : ℕ) (idxTape : ℤ → RATMSym) : ℕ :=
  ∑ j ∈ Finset.range (idxLenAux idxTape bound 0),
    (if idxTape j = .one then 1 else 0) * 2 ^ j

theorem idxLenAux_congr {t₁ t₂ : ℤ → RATMSym} :
    ∀ (fuel j : ℕ), (∀ i : ℕ, j ≤ i → i < j + fuel → t₁ i = t₂ i) →
      idxLenAux t₁ fuel j = idxLenAux t₂ fuel j
  | 0, _, _ => rfl
  | fuel + 1, j, h => by
    dsimp only [idxLenAux]
    have hj : t₁ j = t₂ j := h j le_rfl (by omega)
    rw [hj]
    cases t₂ j <;> simp only []
    · congr 1; exact idxLenAux_congr fuel (j + 1) (fun i hi1 hi2 ↦ h i (by omega) (by omega))
    · congr 1; exact idxLenAux_congr fuel (j + 1) (fun i hi1 hi2 ↦ h i (by omega) (by omega))

theorem idxLenAux_ge_eq {t : ℤ → RATMSym} :
    ∀ (b₁ b₂ j : ℕ), b₁ ≤ b₂ → t (j + b₁) = .blank →
      idxLenAux t b₂ j = idxLenAux t b₁ j
  | 0, 0, _, _, _ => rfl
  | 0, b₂ + 1, j, _, hb => by
    have hb' : t j = .blank := by simpa using hb
    simp [idxLenAux, hb']
  | b₁ + 1, b₂ + 1, j, hle, hb => by
    dsimp only [idxLenAux]
    cases t j <;> simp only []
    · congr 1
      apply idxLenAux_ge_eq b₁ b₂ (j + 1) (by omega)
      convert hb using 2; omega
    · congr 1
      apply idxLenAux_ge_eq b₁ b₂ (j + 1) (by omega)
      convert hb using 2; omega

theorem readIdxAddr_eq_of_blank {t : ℤ → RATMSym} {b₁ b₂ : ℕ}
    (hle : b₁ ≤ b₂) (hb : t b₁ = .blank) :
    readIdxAddr b₂ t = readIdxAddr b₁ t := by
  dsimp only [readIdxAddr]
  have hlen := idxLenAux_ge_eq b₁ b₂ 0 hle (by simpa using hb)
  rw [hlen]

theorem readIdxAddr_congr {t₁ t₂ : ℤ → RATMSym} {b : ℕ}
    (h : ∀ i : ℕ, i < b → t₁ i = t₂ i) :
    readIdxAddr b t₁ = readIdxAddr b t₂ := by
  dsimp only [readIdxAddr]
  have hlen : idxLenAux t₁ b 0 = idxLenAux t₂ b 0 :=
    idxLenAux_congr b 0 (fun i _ hi ↦ h i (by omega))
  rw [hlen]
  have hle : idxLenAux t₂ b 0 ≤ b := by
    have : ∀ fuel j, idxLenAux t₂ fuel j ≤ fuel := by
      intro fuel; induction fuel with
      | zero => intro j; simp [idxLenAux]
      | succ fuel ih =>
        intro j; dsimp only [idxLenAux]
        cases t₂ j <;> simp only [] <;> try omega
        · have := ih (j + 1); omega
        · have := ih (j + 1); omega
    exact this b 0
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [h j (lt_of_lt_of_le hj hle)]

/-- Tape-only configuration (without state) for a `k`-work-tape random-access TM. -/
@[ext] structure RATMTapes (k : ℕ) where
  /-- Contents of the `k` bidirectional work tapes. -/
  workTapes : Fin k → (ℤ → RATMSym)
  /-- Head positions on each of the `k` work tapes. -/
  workHeads : Fin k → ℤ
  /-- Contents of the random-access input-address index tape. -/
  idxTape : ℤ → RATMSym
  /-- Head position on the random-access index tape. -/
  idxHead : ℤ

/-- Initial blank tape configuration with all heads at `0`. -/
@[expose] def RATMTapes.init (k : ℕ) : RATMTapes k where
  workTapes _ _ := .blank
  workHeads _ := 0
  idxTape _ := .blank
  idxHead := 0

/-- Full configuration of a `RandomAccessTM` with `Q` states and `k` work tapes. -/
@[ext] structure RATMConfig (Q k : ℕ) where
  /-- Current control state (`0` = start, `1` = accept, `2` = reject). -/
  state : Fin Q
  /-- Current work tapes, index tape, and head positions. -/
  tapes : RATMTapes k

/-- Deterministic Turing machine with `k` bidirectional work tapes and a random-access input
address tape. State `0` is start, `1` is accept, `2` is reject. -/
structure RandomAccessTM (k : ℕ) where
  /-- Number of control states (`≥ 3`). -/
  numStates : ℕ
  hstates : 3 ≤ numStates
  /-- Transition function `(state, inp[addr], workSyms, idxSym) ↦ (nextState, workActs, idxAct)`. -/
  delta : Fin numStates → RATMSym → (Fin k → RATMSym) → RATMSym →
    (Fin numStates × (Fin k → RATMSym × TapeMove) × (RATMSym × TapeMove))

namespace RandomAccessTM

/-- Initial configuration of `M` at state `0` with blank tapes and heads at `0`. -/
@[expose] def initCfg {k : ℕ} (M : RandomAccessTM k) : RATMConfig M.numStates k where
  state := ⟨0, by have := M.hstates; omega⟩
  tapes := RATMTapes.init k

/-- Single transition step at time index `t` on input oracle `inp`. -/
@[expose] def stepCfg {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym)
    (t : ℕ) (cfg : RATMConfig M.numStates k) : RATMConfig M.numStates k :=
  let addr := readIdxAddr (t + 1) cfg.tapes.idxTape
  let ws := fun i ↦ cfg.tapes.workTapes i (cfg.tapes.workHeads i)
  let ix := cfg.tapes.idxTape cfg.tapes.idxHead
  let (s', wa, ia) := M.delta cfg.state (inp addr) ws ix
  { state := s'
    tapes :=
      { workTapes := fun i ↦
          Function.update (cfg.tapes.workTapes i) (cfg.tapes.workHeads i) (wa i).1
        workHeads := fun i ↦ cfg.tapes.workHeads i + (wa i).2.delta
        idxTape := Function.update cfg.tapes.idxTape cfg.tapes.idxHead ia.1
        idxHead := cfg.tapes.idxHead + ia.2.delta } }

/-- Run `M` on `inp` for `steps` steps starting from step index `t₀`. -/
@[expose] def runFrom {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym) :
    ℕ → ℕ → RATMConfig M.numStates k → RATMConfig M.numStates k
  | _, 0, cfg => cfg
  | t₀, n + 1, cfg => M.runFrom inp (t₀ + 1) n (M.stepCfg inp t₀ cfg)

theorem runFrom_add {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym) (t₀ m n : ℕ)
    (cfg : RATMConfig M.numStates k) :
    M.runFrom inp t₀ (m + n) cfg = M.runFrom inp (t₀ + m) n (M.runFrom inp t₀ m cfg) := by
  induction m generalizing t₀ cfg with
  | zero => simp [runFrom]
  | succ m ih =>
    dsimp only [runFrom]
    rw [Nat.succ_add]
    dsimp only [runFrom]
    rw [ih (t₀ + 1) (M.stepCfg inp t₀ cfg), Nat.add_assoc, Nat.add_comm 1 m]

/-- Configuration of `M` on `inp` after `T` steps from `initCfg`. -/
@[expose] def run {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym) (T : ℕ) :
    RATMConfig M.numStates k :=
  M.runFrom inp 0 T M.initCfg

/-- `M` decides Boolean value `b` on `inp` within time `T` if its state after `T` steps is
`1` (accept) when `b = true` and `2` (reject) when `b = false`. -/
@[expose] def DecidesIn {k : ℕ} (M : RandomAccessTM k) (inp : ℕ → RATMSym)
    (T : ℕ) (b : Bool) : Prop :=
  (M.run inp T).state.1 = if b then 1 else 2

end RandomAccessTM

/-! ### Structured Subroutine Combinators (`TMBlock`) -/

/-- A composable single-entry (`0`), single-exit (`numStates`) subroutine block over `k` work
tapes and an index tape. -/
structure TMBlock (k : ℕ) where
  /-- Number of internal (non-halting) states of the subroutine block. -/
  numStates : ℕ
  /-- Transition function from an internal state to a next state in `Fin (numStates + 1)`. -/
  step : Fin numStates → RATMSym → (Fin k → RATMSym) → RATMSym →
    (Fin (numStates + 1) × (Fin k → RATMSym × TapeMove) × (RATMSym × TapeMove))

namespace TMBlock

/-- One step of `A` if `cfg.state < A.numStates`, otherwise leaves `cfg` unchanged. -/
@[expose] def stepCfg {k : ℕ} (A : TMBlock k) (inp : ℕ → RATMSym) (t : ℕ)
    (cfg : RATMConfig (A.numStates + 1) k) : RATMConfig (A.numStates + 1) k :=
  if h : cfg.state.1 < A.numStates then
    let s : Fin A.numStates := ⟨cfg.state.1, h⟩
    let addr := readIdxAddr (t + 1) cfg.tapes.idxTape
    let ws := fun i ↦ cfg.tapes.workTapes i (cfg.tapes.workHeads i)
    let ix := cfg.tapes.idxTape cfg.tapes.idxHead
    let (s', wa, ia) := A.step s (inp addr) ws ix
    { state := s'
      tapes :=
        { workTapes := fun i ↦
            Function.update (cfg.tapes.workTapes i) (cfg.tapes.workHeads i) (wa i).1
          workHeads := fun i ↦ cfg.tapes.workHeads i + (wa i).2.delta
          idxTape := Function.update cfg.tapes.idxTape cfg.tapes.idxHead ia.1
          idxHead := cfg.tapes.idxHead + ia.2.delta } }
  else cfg

/-- Execute `A` for `n` steps starting at time `t₀`. -/
@[expose] def runCfg {k : ℕ} (A : TMBlock k) (inp : ℕ → RATMSym) :
    ℕ → ℕ → RATMConfig (A.numStates + 1) k → RATMConfig (A.numStates + 1) k
  | _, 0, cfg => cfg
  | t₀, n + 1, cfg => A.runCfg inp (t₀ + 1) n (A.stepCfg inp t₀ cfg)

/-- Exact-exit execution: `A` reaches exit state `Fin.last A.numStates` with output tapes `ts'` at
exact step `steps`, staying strictly inside internal states `< A.numStates` at all steps
`< steps`. -/
@[expose] def HaltsAt {k : ℕ} (A : TMBlock k) (inp : ℕ → RATMSym)
    (t₀ : ℕ) (ts : RATMTapes k) (steps : ℕ) (ts' : RATMTapes k) : Prop :=
  A.runCfg inp t₀ steps ⟨0, ts⟩ = ⟨Fin.last A.numStates, ts'⟩ ∧
  ∀ s < steps, (A.runCfg inp t₀ s ⟨0, ts⟩).state.1 < A.numStates

/-- Bounded-time execution: `A` halts with `ts'` in `≤ bound` steps. -/
@[expose] def HaltsWith {k : ℕ} (A : TMBlock k) (inp : ℕ → RATMSym)
    (t₀ : ℕ) (ts : RATMTapes k) (bound : ℕ) (ts' : RATMTapes k) : Prop :=
  ∃ steps ≤ bound, A.HaltsAt inp t₀ ts steps ts'

theorem runCfg_add {k : ℕ} (A : TMBlock k) (inp : ℕ → RATMSym) (t₀ m n : ℕ)
    (cfg : RATMConfig (A.numStates + 1) k) :
    A.runCfg inp t₀ (m + n) cfg = A.runCfg inp (t₀ + m) n (A.runCfg inp t₀ m cfg) := by
  induction m generalizing t₀ cfg with
  | zero => simp [runCfg]
  | succ m ih =>
    dsimp only [runCfg]
    rw [Nat.succ_add]
    dsimp only [runCfg]
    rw [ih (t₀ + 1) (A.stepCfg inp t₀ cfg), Nat.add_assoc, Nat.add_comm 1 m]

theorem haltsWith_mono {k : ℕ} {A : TMBlock k} {inp : ℕ → RATMSym} {t₀ : ℕ}
    {ts ts' : RATMTapes k} {b₁ b₂ : ℕ} (h : A.HaltsWith inp t₀ ts b₁ ts') (hle : b₁ ≤ b₂) :
    A.HaltsWith inp t₀ ts b₂ ts' :=
  let ⟨s, hs, ha⟩ := h; ⟨s, hs.trans hle, ha⟩

/-- Empty 0-step block (`numStates = 0`). -/
@[expose] def noop (k : ℕ) : TMBlock k where
  numStates := 0
  step s := s.elim0

theorem haltsAt_noop {k : ℕ} (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes k) :
    (noop k).HaltsAt inp t₀ ts 0 ts :=
  ⟨rfl, fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩

theorem haltsWith_noop {k : ℕ} (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes k) :
    (noop k).HaltsWith inp t₀ ts 0 ts :=
  ⟨0, le_rfl, haltsAt_noop inp t₀ ts⟩

/-- Single-step primitive action updating work tapes and index tape based on current symbols. -/
@[expose] def act {k : ℕ}
    (fn : RATMSym → (Fin k → RATMSym) → RATMSym →
      (Fin k → RATMSym × TapeMove) × (RATMSym × TapeMove)) : TMBlock k where
  numStates := 1
  step _ inpSym ws ix :=
    let res := fn inpSym ws ix
    (1, res.1, res.2)

theorem haltsAt_act {k : ℕ}
    (fn : RATMSym → (Fin k → RATMSym) → RATMSym →
      (Fin k → RATMSym × TapeMove) × (RATMSym × TapeMove))
    (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes k) :
    let addr := readIdxAddr (t₀ + 1) ts.idxTape
    let res := fn (inp addr) (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead)
    (act fn).HaltsAt inp t₀ ts 1
      { workTapes := fun i ↦ Function.update (ts.workTapes i) (ts.workHeads i) (res.1 i).1
        workHeads := fun i ↦ ts.workHeads i + (res.1 i).2.delta
        idxTape := Function.update ts.idxTape ts.idxHead res.2.1
        idxHead := ts.idxHead + res.2.2.delta } := by
  refine ⟨?_, ?_⟩
  · simp [runCfg, stepCfg, act, Fin.last]
  · intro s hs
    have hs0 : s = 0 := Nat.lt_one_iff.mp hs
    subst hs0
    simp [runCfg, act]

theorem haltsWith_act {k : ℕ}
    (fn : RATMSym → (Fin k → RATMSym) → RATMSym →
      (Fin k → RATMSym × TapeMove) × (RATMSym × TapeMove))
    (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes k) :
    let addr := readIdxAddr (t₀ + 1) ts.idxTape
    let res := fn (inp addr) (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead)
    (act fn).HaltsWith inp t₀ ts 1
      { workTapes := fun i ↦ Function.update (ts.workTapes i) (ts.workHeads i) (res.1 i).1
        workHeads := fun i ↦ ts.workHeads i + (res.1 i).2.delta
        idxTape := Function.update ts.idxTape ts.idxHead res.2.1
        idxHead := ts.idxHead + res.2.2.delta } :=
  ⟨1, le_rfl, haltsAt_act fn inp t₀ ts⟩

/-- Single-step no-op tape update helper (leaves all symbols and heads unchanged). -/
@[expose] def stayAct (k : ℕ) (_inpSym : RATMSym) (ws : Fin k → RATMSym) (ix : RATMSym) :
    (Fin k → RATMSym × TapeMove) × (RATMSym × TapeMove) :=
  (fun i ↦ (ws i, .stay), (ix, .stay))

theorem update_tapes_stay {k : ℕ} (ts : RATMTapes k) :
    { workTapes := fun i ↦
        Function.update (ts.workTapes i) (ts.workHeads i) (ts.workTapes i (ts.workHeads i))
      workHeads := fun i ↦ ts.workHeads i + TapeMove.stay.delta
      idxTape := Function.update ts.idxTape ts.idxHead (ts.idxTape ts.idxHead)
      idxHead := ts.idxHead + TapeMove.stay.delta } = ts := by
  cases ts
  simp [TapeMove.delta, Function.update_eq_self]

/-- Sequential composition `A ; B`. -/
@[expose] def seq {k : ℕ} (A B : TMBlock k) : TMBlock k where
  numStates := A.numStates + B.numStates
  step s inpSym ws ix :=
    if h : s.1 < A.numStates then
      let (s', wa, ia) := A.step ⟨s.1, h⟩ inpSym ws ix
      (⟨s'.1, by omega⟩, wa, ia)
    else
      let (s', wa, ia) := B.step ⟨s.1 - A.numStates, by omega⟩ inpSym ws ix
      (⟨A.numStates + s'.1, by omega⟩, wa, ia)

private def liftLeft {k m n : ℕ} (cfg : RATMConfig (m + 1) k) : RATMConfig (m + n + 1) k :=
  ⟨⟨cfg.state.1, by omega⟩, cfg.tapes⟩

private def liftRight {k m n : ℕ} (cfg : RATMConfig (n + 1) k) : RATMConfig (m + n + 1) k :=
  ⟨⟨m + cfg.state.1, by omega⟩, cfg.tapes⟩

private theorem stepCfg_seq_left {k : ℕ} (A B : TMBlock k) (inp : ℕ → RATMSym) (t : ℕ)
    (cfg : RATMConfig (A.numStates + 1) k) (h : cfg.state.1 < A.numStates) :
    (seq A B).stepCfg inp t (liftLeft cfg) = liftLeft (A.stepCfg inp t cfg) := by
  dsimp only [stepCfg, liftLeft, seq]
  have h1 : cfg.state.1 < A.numStates + B.numStates := by omega
  simp only [h1, ↓reduceDIte, h]

private theorem stepCfg_seq_right {k : ℕ} (A B : TMBlock k) (inp : ℕ → RATMSym) (t : ℕ)
    (cfg : RATMConfig (B.numStates + 1) k) (h : cfg.state.1 < B.numStates) :
    (seq A B).stepCfg inp t (liftRight cfg) = liftRight (B.stepCfg inp t cfg) := by
  dsimp only [stepCfg, liftRight, seq]
  have h1 : A.numStates + cfg.state.1 < A.numStates + B.numStates := by omega
  have h2 : ¬(A.numStates + cfg.state.1 < A.numStates) := by omega
  simp only [h1, ↓reduceDIte, h2, h, Nat.add_sub_cancel_left]

private theorem runCfg_seq_left_le {k : ℕ} (A B : TMBlock k) (inp : ℕ → RATMSym)
    (t₀ s₁ : ℕ) (ts : RATMTapes k)
    (h : ∀ r < s₁, (A.runCfg inp t₀ r ⟨0, ts⟩).state.1 < A.numStates) :
    ∀ r ≤ s₁, (seq A B).runCfg inp t₀ r ⟨0, ts⟩ =
      liftLeft (n := B.numStates) (A.runCfg inp t₀ r ⟨0, ts⟩) := by
  intro r hr
  have hgen : ∀ q t (cfg : RATMConfig (A.numStates + 1) k),
      (∀ u < q, (A.runCfg inp t u cfg).state.1 < A.numStates) →
      (seq A B).runCfg inp t q (liftLeft cfg) = liftLeft (A.runCfg inp t q cfg) := by
    intro q
    induction q with
    | zero => intro _ _ _; rfl
    | succ q ih =>
      intro t cfg hq
      have h0 : cfg.state.1 < A.numStates := hq 0 (Nat.zero_lt_succ q)
      dsimp only [runCfg]
      rw [stepCfg_seq_left A B inp t cfg h0]
      exact ih (t + 1) (A.stepCfg inp t cfg) (fun u hu ↦ hq (u + 1) (Nat.succ_lt_succ hu))
  have hl0 : (⟨0, ts⟩ : RATMConfig ((seq A B).numStates + 1) k) =
      liftLeft (n := B.numStates) ⟨0, ts⟩ := rfl
  rw [hl0]
  exact hgen r t₀ ⟨0, ts⟩ (fun u hu ↦ h u (lt_of_lt_of_le hu hr))

private theorem runCfg_seq_right_le {k : ℕ} (A B : TMBlock k) (inp : ℕ → RATMSym)
    (t₁ s₂ : ℕ) (ts₁ : RATMTapes k)
    (h : ∀ r < s₂, (B.runCfg inp t₁ r ⟨0, ts₁⟩).state.1 < B.numStates) :
    ∀ r ≤ s₂, (seq A B).runCfg inp t₁ r (liftRight (m := A.numStates) ⟨0, ts₁⟩) =
      liftRight (m := A.numStates) (B.runCfg inp t₁ r ⟨0, ts₁⟩) := by
  intro r hr
  have hgen : ∀ q t (cfg : RATMConfig (B.numStates + 1) k),
      (∀ u < q, (B.runCfg inp t u cfg).state.1 < B.numStates) →
      (seq A B).runCfg inp t q (liftRight cfg) = liftRight (B.runCfg inp t q cfg) := by
    intro q
    induction q with
    | zero => intro _ _ _; rfl
    | succ q ih =>
      intro t cfg hq
      have h0 : cfg.state.1 < B.numStates := hq 0 (Nat.zero_lt_succ q)
      dsimp only [runCfg]
      rw [stepCfg_seq_right A B inp t cfg h0]
      exact ih (t + 1) (B.stepCfg inp t cfg) (fun u hu ↦ hq (u + 1) (Nat.succ_lt_succ hu))
  exact hgen r t₁ ⟨0, ts₁⟩ (fun u hu ↦ h u (lt_of_lt_of_le hu hr))

theorem haltsAt_seq {k : ℕ} {A B : TMBlock k} {inp : ℕ → RATMSym} {t₀ s₁ s₂ : ℕ}
    {ts ts₁ ts₂ : RATMTapes k}
    (hA : A.HaltsAt inp t₀ ts s₁ ts₁)
    (hB : B.HaltsAt inp (t₀ + s₁) ts₁ s₂ ts₂) :
    (seq A B).HaltsAt inp t₀ ts (s₁ + s₂) ts₂ := by
  have hleft := runCfg_seq_left_le A B inp t₀ s₁ ts hA.2 s₁ le_rfl
  rw [hA.1] at hleft
  have hbridge : liftLeft (n := B.numStates) (⟨Fin.last A.numStates, ts₁⟩ :
      RATMConfig (A.numStates + 1) k) =
      liftRight (m := A.numStates) (⟨0, ts₁⟩ : RATMConfig (B.numStates + 1) k) := by
    ext <;> simp [liftLeft, liftRight]
  have hright := runCfg_seq_right_le A B inp (t₀ + s₁) s₂ ts₁ hB.2
  constructor
  · rw [runCfg_add, hleft, hbridge, hright s₂ le_rfl, hB.1]
    ext <;> simp [liftRight, seq]
  · intro s hs
    by_cases hs1 : s < s₁
    · rw [runCfg_seq_left_le A B inp t₀ s₁ ts hA.2 s (le_of_lt hs1)]
      have ha := hA.2 s hs1
      dsimp only [liftLeft, seq]
      omega
    · have hsge : s₁ ≤ s := Nat.le_of_not_lt hs1
      have hsd : s = s₁ + (s - s₁) := (Nat.add_sub_of_le hsge).symm
      have hlt2 : s - s₁ < s₂ := by omega
      rw [hsd, runCfg_add, hleft, hbridge, hright (s - s₁) (le_of_lt hlt2)]
      have hb := hB.2 (s - s₁) hlt2
      dsimp only [liftRight, seq]
      omega

theorem haltsWith_seq_of {k : ℕ} {A B : TMBlock k} {inp : ℕ → RATMSym} {t₀ b₁ b₂ : ℕ}
    {ts ts₁ ts₂ : RATMTapes k}
    (hA : A.HaltsWith inp t₀ ts b₁ ts₁)
    (hB : ∀ s₁ ≤ b₁, A.HaltsAt inp t₀ ts s₁ ts₁ → B.HaltsWith inp (t₀ + s₁) ts₁ b₂ ts₂) :
    (seq A B).HaltsWith inp t₀ ts (b₁ + b₂) ts₂ := by
  obtain ⟨s₁, hs₁, ha₁⟩ := hA
  obtain ⟨s₂, hs₂, ha₂⟩ := hB s₁ hs₁ ha₁
  exact ⟨s₁ + s₂, Nat.add_le_add hs₁ hs₂, haltsAt_seq ha₁ ha₂⟩

/-- Branching combinator `if cond then A else B` spending 1 step to test `(inpSym, ws, ix)`. -/
@[expose] def ifElse {k : ℕ}
    (cond : RATMSym → (Fin k → RATMSym) → RATMSym → Bool)
    (A B : TMBlock k) : TMBlock k where
  numStates := 1 + A.numStates + B.numStates
  step s inpSym ws ix :=
    if h0 : s.1 = 0 then
      let st : Fin (1 + A.numStates + B.numStates + 1) :=
        if cond inpSym ws ix then
          if A.numStates = 0 then ⟨1 + A.numStates + B.numStates, by omega⟩ else ⟨1, by omega⟩
        else
          if B.numStates = 0 then ⟨1 + A.numStates + B.numStates, by omega⟩
          else ⟨1 + A.numStates, by omega⟩
      (st, stayAct k inpSym ws ix)
    else if hA : s.1 < 1 + A.numStates then
      let (s', wa, ia) := A.step ⟨s.1 - 1, by omega⟩ inpSym ws ix
      let st : Fin (1 + A.numStates + B.numStates + 1) :=
        if s'.1 = A.numStates then ⟨1 + A.numStates + B.numStates, by omega⟩
        else ⟨1 + s'.1, by omega⟩
      (st, wa, ia)
    else
      let (s', wa, ia) := B.step ⟨s.1 - (1 + A.numStates), by omega⟩ inpSym ws ix
      let st : Fin (1 + A.numStates + B.numStates + 1) :=
        if s'.1 = B.numStates then ⟨1 + A.numStates + B.numStates, by omega⟩
        else ⟨1 + A.numStates + s'.1, by omega⟩
      (st, wa, ia)

private def liftIfA {k m n : ℕ} (cfg : RATMConfig (m + 1) k) :
    RATMConfig (1 + m + n + 1) k :=
  let st : Fin (1 + m + n + 1) :=
    if cfg.state.1 = m then ⟨1 + m + n, by omega⟩ else ⟨1 + cfg.state.1, by omega⟩
  ⟨st, cfg.tapes⟩

private def liftIfB {k m n : ℕ} (cfg : RATMConfig (n + 1) k) :
    RATMConfig (1 + m + n + 1) k :=
  let st : Fin (1 + m + n + 1) :=
    if cfg.state.1 = n then ⟨1 + m + n, by omega⟩ else ⟨1 + m + cfg.state.1, by omega⟩
  ⟨st, cfg.tapes⟩

private theorem stepCfg_ifElse_A {k : ℕ} (cond : RATMSym → (Fin k → RATMSym) → RATMSym → Bool)
    (A B : TMBlock k) (inp : ℕ → RATMSym) (t : ℕ)
    (cfg : RATMConfig (A.numStates + 1) k) (h : cfg.state.1 < A.numStates) :
    (ifElse cond A B).stepCfg inp t (liftIfA cfg) = liftIfA (A.stepCfg inp t cfg) := by
  have hne : cfg.state.1 ≠ A.numStates := Nat.ne_of_lt h
  dsimp only [stepCfg, liftIfA, ifElse]
  simp only [hne, ↓reduceIte]
  have hlt1 : 1 + cfg.state.1 < 1 + A.numStates + B.numStates := by omega
  have hne0 : ¬(1 + cfg.state.1 = 0) := by omega
  have hltA : 1 + cfg.state.1 < 1 + A.numStates := by omega
  simp only [hlt1, ↓reduceDIte, hne0, hltA, h, Nat.add_sub_cancel_left]

private theorem stepCfg_ifElse_B {k : ℕ} (cond : RATMSym → (Fin k → RATMSym) → RATMSym → Bool)
    (A B : TMBlock k) (inp : ℕ → RATMSym) (t : ℕ)
    (cfg : RATMConfig (B.numStates + 1) k) (h : cfg.state.1 < B.numStates) :
    (ifElse cond A B).stepCfg inp t (liftIfB cfg) = liftIfB (B.stepCfg inp t cfg) := by
  have hne : cfg.state.1 ≠ B.numStates := Nat.ne_of_lt h
  dsimp only [stepCfg, liftIfB, ifElse]
  simp only [hne, ↓reduceIte]
  have hlt1 : 1 + A.numStates + cfg.state.1 < 1 + A.numStates + B.numStates := by omega
  have hne0 : ¬(1 + A.numStates + cfg.state.1 = 0) := by omega
  have hnA : ¬(1 + A.numStates + cfg.state.1 < 1 + A.numStates) := by omega
  simp only [hlt1, ↓reduceDIte, hne0, hnA, h, Nat.add_sub_cancel_left]

theorem haltsAt_ifElse_true {k : ℕ}
    {cond : RATMSym → (Fin k → RATMSym) → RATMSym → Bool}
    {A B : TMBlock k} {inp : ℕ → RATMSym} {t₀ s : ℕ} {ts ts' : RATMTapes k}
    (hc : cond (inp (readIdxAddr (t₀ + 1) ts.idxTape))
      (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead) = true)
    (hA : A.HaltsAt inp (t₀ + 1) ts s ts') :
    (ifElse cond A B).HaltsAt inp t₀ ts (1 + s) ts' := by
  have hpos : 0 < 1 + A.numStates + B.numStates := by omega
  have hstep0 : (ifElse cond A B).stepCfg inp t₀ ⟨0, ts⟩ = liftIfA (n := B.numStates) ⟨0, ts⟩ := by
    ext
    · simp only [stepCfg, ifElse, liftIfA, Fin.val_zero, hpos, ↓reduceDIte, hc, ↓reduceIte]
      by_cases h0 : A.numStates = 0 <;> simp [h0, Ne.symm]
    all_goals
      simp [stepCfg, ifElse, liftIfA, stayAct, TapeMove.delta]
  have hrun : ∀ r ≤ s,
      (ifElse cond A B).runCfg inp (t₀ + 1) r (liftIfA (n := B.numStates) ⟨0, ts⟩) =
        liftIfA (A.runCfg inp (t₀ + 1) r ⟨0, ts⟩) := by
    intro r hr
    have hgen : ∀ q t (cfg : RATMConfig (A.numStates + 1) k),
        (∀ u < q, (A.runCfg inp t u cfg).state.1 < A.numStates) →
        (ifElse cond A B).runCfg inp t q (liftIfA cfg) = liftIfA (A.runCfg inp t q cfg) := by
      intro q; induction q with
      | zero => intro _ _ _; rfl
      | succ q ih =>
        intro t cfg hq
        have hu : cfg.state.1 < A.numStates := hq 0 (Nat.zero_lt_succ q)
        dsimp only [runCfg]
        rw [stepCfg_ifElse_A cond A B inp t cfg hu]
        exact ih (t + 1) (A.stepCfg inp t cfg) (fun u hu' ↦ hq (u + 1) (Nat.succ_lt_succ hu'))
    exact hgen r (t₀ + 1) ⟨0, ts⟩ (fun u hu ↦ hA.2 u (lt_of_lt_of_le hu hr))
  constructor
  · rw [Nat.add_comm 1 s]
    dsimp only [runCfg]
    rw [hstep0, hrun s le_rfl, hA.1]
    ext <;> simp [liftIfA, ifElse]
  · intro r hr
    cases r with
    | zero => simp [runCfg, ifElse]
    | succ r =>
      have hr' : r < s := by omega
      dsimp only [runCfg]
      rw [hstep0, hrun r (le_of_lt hr')]
      have ha := hA.2 r hr'
      have hne : (A.runCfg inp (t₀ + 1) r ⟨0, ts⟩).state.1 ≠ A.numStates := Nat.ne_of_lt ha
      dsimp only [liftIfA, ifElse]
      simp [hne]
      omega

theorem haltsAt_ifElse_false {k : ℕ}
    {cond : RATMSym → (Fin k → RATMSym) → RATMSym → Bool}
    {A B : TMBlock k} {inp : ℕ → RATMSym} {t₀ s : ℕ} {ts ts' : RATMTapes k}
    (hc : cond (inp (readIdxAddr (t₀ + 1) ts.idxTape))
      (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead) = false)
    (hB : B.HaltsAt inp (t₀ + 1) ts s ts') :
    (ifElse cond A B).HaltsAt inp t₀ ts (1 + s) ts' := by
  have hpos : 0 < 1 + A.numStates + B.numStates := by omega
  have hstep0 : (ifElse cond A B).stepCfg inp t₀ ⟨0, ts⟩ = liftIfB (m := A.numStates) ⟨0, ts⟩ := by
    ext
    · simp only [stepCfg, ifElse, liftIfB, Fin.val_zero, hpos, ↓reduceDIte, hc,
        Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : B.numStates = 0 <;> simp [h0, Ne.symm]
    all_goals
      simp [stepCfg, ifElse, liftIfB, stayAct, TapeMove.delta]
  have hrun : ∀ r ≤ s,
      (ifElse cond A B).runCfg inp (t₀ + 1) r (liftIfB (m := A.numStates) ⟨0, ts⟩) =
        liftIfB (B.runCfg inp (t₀ + 1) r ⟨0, ts⟩) := by
    intro r hr
    have hgen : ∀ q t (cfg : RATMConfig (B.numStates + 1) k),
        (∀ u < q, (B.runCfg inp t u cfg).state.1 < B.numStates) →
        (ifElse cond A B).runCfg inp t q (liftIfB cfg) = liftIfB (B.runCfg inp t q cfg) := by
      intro q; induction q with
      | zero => intro _ _ _; rfl
      | succ q ih =>
        intro t cfg hq
        have hu : cfg.state.1 < B.numStates := hq 0 (Nat.zero_lt_succ q)
        dsimp only [runCfg]
        rw [stepCfg_ifElse_B cond A B inp t cfg hu]
        exact ih (t + 1) (B.stepCfg inp t cfg) (fun u hu' ↦ hq (u + 1) (Nat.succ_lt_succ hu'))
    exact hgen r (t₀ + 1) ⟨0, ts⟩ (fun u hu ↦ hB.2 u (lt_of_lt_of_le hu hr))
  constructor
  · rw [Nat.add_comm 1 s]
    dsimp only [runCfg]
    rw [hstep0, hrun s le_rfl, hB.1]
    ext <;> simp [liftIfB, ifElse]
  · intro r hr
    cases r with
    | zero => simp [runCfg, ifElse]
    | succ r =>
      have hr' : r < s := by omega
      dsimp only [runCfg]
      rw [hstep0, hrun r (le_of_lt hr')]
      have hb := hB.2 r hr'
      have hne : (B.runCfg inp (t₀ + 1) r ⟨0, ts⟩).state.1 ≠ B.numStates := Nat.ne_of_lt hb
      dsimp only [liftIfB, ifElse]
      simp [hne]
      omega

/-- While-loop combinator `while cond do A` spending 1 step per condition check. -/
@[expose] def whileLoop {k : ℕ}
    (cond : RATMSym → (Fin k → RATMSym) → RATMSym → Bool)
    (A : TMBlock k) : TMBlock k where
  numStates := 1 + A.numStates
  step s inpSym ws ix :=
    if h0 : s.1 = 0 then
      let st : Fin (1 + A.numStates + 1) :=
        if cond inpSym ws ix then
          if A.numStates = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
        else ⟨1 + A.numStates, by omega⟩
      (st, stayAct k inpSym ws ix)
    else
      let (s', wa, ia) := A.step ⟨s.1 - 1, by omega⟩ inpSym ws ix
      let st : Fin (1 + A.numStates + 1) :=
        if s'.1 = A.numStates then ⟨0, by omega⟩ else ⟨1 + s'.1, by omega⟩
      (st, wa, ia)

private def liftWhile {k m : ℕ} (cfg : RATMConfig (m + 1) k) : RATMConfig (1 + m + 1) k :=
  let st : Fin (1 + m + 1) :=
    if cfg.state.1 = m then ⟨0, by omega⟩ else ⟨1 + cfg.state.1, by omega⟩
  ⟨st, cfg.tapes⟩

private theorem stepCfg_whileLoop_body {k : ℕ}
    (cond : RATMSym → (Fin k → RATMSym) → RATMSym → Bool) (A : TMBlock k)
    (inp : ℕ → RATMSym) (t : ℕ) (cfg : RATMConfig (A.numStates + 1) k)
    (h : cfg.state.1 < A.numStates) :
    (whileLoop cond A).stepCfg inp t (liftWhile cfg) = liftWhile (A.stepCfg inp t cfg) := by
  have hne : cfg.state.1 ≠ A.numStates := Nat.ne_of_lt h
  dsimp only [stepCfg, liftWhile, whileLoop]
  simp only [hne, ↓reduceIte]
  have hlt1 : 1 + cfg.state.1 < 1 + A.numStates := by omega
  have hne0 : ¬(1 + cfg.state.1 = 0) := by omega
  simp only [hlt1, ↓reduceDIte, hne0, h, Nat.add_sub_cancel_left]

theorem haltsAt_whileLoop_false {k : ℕ}
    {cond : RATMSym → (Fin k → RATMSym) → RATMSym → Bool}
    {A : TMBlock k} {inp : ℕ → RATMSym} {t₀ : ℕ} {ts : RATMTapes k}
    (hc : cond (inp (readIdxAddr (t₀ + 1) ts.idxTape))
      (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead) = false) :
    (whileLoop cond A).HaltsAt inp t₀ ts 1 ts := by
  have hpos : 0 < (whileLoop cond A).numStates := by dsimp [whileLoop]; omega
  constructor
  · ext
    · simp [runCfg, stepCfg, whileLoop, Fin.last, hc]
    all_goals simp [runCfg, stepCfg, whileLoop, stayAct, TapeMove.delta]
  · intro s hs
    have hs0 : s = 0 := Nat.lt_one_iff.mp hs
    subst hs0
    simpa [runCfg] using hpos

theorem haltsAt_whileLoop_step {k : ℕ}
    {cond : RATMSym → (Fin k → RATMSym) → RATMSym → Bool}
    {A : TMBlock k} {inp : ℕ → RATMSym} {t₀ s₁ s₂ : ℕ} {ts ts₁ ts₂ : RATMTapes k}
    (hc : cond (inp (readIdxAddr (t₀ + 1) ts.idxTape))
      (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead) = true)
    (hA : A.HaltsAt inp (t₀ + 1) ts s₁ ts₁)
    (hW : (whileLoop cond A).HaltsAt inp (t₀ + 1 + s₁) ts₁ s₂ ts₂) :
    (whileLoop cond A).HaltsAt inp t₀ ts (1 + s₁ + s₂) ts₂ := by
  have hpos : 0 < 1 + A.numStates := by omega
  have hstep0 : (whileLoop cond A).stepCfg inp t₀ ⟨0, ts⟩ = liftWhile ⟨0, ts⟩ := by
    ext
    · simp only [stepCfg, whileLoop, liftWhile, Fin.val_zero, hpos, ↓reduceDIte, hc, ↓reduceIte]
      by_cases h0 : A.numStates = 0 <;> simp [h0, Ne.symm]
    all_goals
      simp [stepCfg, whileLoop, liftWhile, stayAct, TapeMove.delta]
  have hrun : ∀ r ≤ s₁,
      (whileLoop cond A).runCfg inp (t₀ + 1) r (liftWhile ⟨0, ts⟩) =
        liftWhile (A.runCfg inp (t₀ + 1) r ⟨0, ts⟩) := by
    intro r hr
    have hgen : ∀ q t (cfg : RATMConfig (A.numStates + 1) k),
        (∀ u < q, (A.runCfg inp t u cfg).state.1 < A.numStates) →
        (whileLoop cond A).runCfg inp t q (liftWhile cfg) = liftWhile (A.runCfg inp t q cfg) := by
      intro q; induction q with
      | zero => intro _ _ _; rfl
      | succ q ih =>
        intro t cfg hq
        have hu : cfg.state.1 < A.numStates := hq 0 (Nat.zero_lt_succ q)
        dsimp only [runCfg]
        rw [stepCfg_whileLoop_body cond A inp t cfg hu]
        exact ih (t + 1) (A.stepCfg inp t cfg) (fun u hu' ↦ hq (u + 1) (Nat.succ_lt_succ hu'))
    exact hgen r (t₀ + 1) ⟨0, ts⟩ (fun u hu ↦ hA.2 u (lt_of_lt_of_le hu hr))
  have hback : (whileLoop cond A).runCfg inp t₀ (1 + s₁) ⟨0, ts⟩ = ⟨0, ts₁⟩ := by
    rw [Nat.add_comm 1 s₁]
    dsimp only [runCfg]
    rw [hstep0, hrun s₁ le_rfl, hA.1]
    ext <;> simp [liftWhile]
  constructor
  · rw [runCfg_add, hback, ← Nat.add_assoc]
    exact hW.1
  · intro s hs
    by_cases hle : s < 1 + s₁
    · cases s with
      | zero => simp [runCfg, whileLoop]
      | succ r =>
        have hr' : r < s₁ := by omega
        dsimp only [runCfg]
        rw [hstep0, hrun r (le_of_lt hr')]
        have ha := hA.2 r hr'
        have hne : (A.runCfg inp (t₀ + 1) r ⟨0, ts⟩).state.1 ≠ A.numStates := Nat.ne_of_lt ha
        dsimp only [liftWhile, whileLoop]
        simp [hne]
        omega
    · have hge : 1 + s₁ ≤ s := Nat.le_of_not_lt hle
      have hsd : s = (1 + s₁) + (s - (1 + s₁)) := (Nat.add_sub_of_le hge).symm
      rw [hsd, runCfg_add, hback, ← Nat.add_assoc]
      exact hW.2 _ (by omega)

/-- Compile a `TMBlock k` together with an acceptance predicate (reading current work-tape and
index-tape symbols) into a `RandomAccessTM k` with state `0` (start), `1` (accept loop), `2`
(reject loop). -/
@[expose] def toRandomAccessTM {k : ℕ} (A : TMBlock k)
    (isAccept : (Fin k → RATMSym) → RATMSym → Bool) : RandomAccessTM k where
  numStates := 4 + A.numStates
  hstates := by omega
  delta s inpSym ws ix :=
    if h0 : s.1 = 0 then
      let st : Fin (4 + A.numStates) :=
        if A.numStates = 0 then ⟨3 + A.numStates, by omega⟩ else ⟨3, by omega⟩
      (st, stayAct k inpSym ws ix)
    else if h1 : s.1 = 1 then
      (⟨1, by omega⟩, stayAct k inpSym ws ix)
    else if h2 : s.1 = 2 then
      (⟨2, by omega⟩, stayAct k inpSym ws ix)
    else if hA : s.1 < 3 + A.numStates then
      let (s', wa, ia) := A.step ⟨s.1 - 3, by omega⟩ inpSym ws ix
      let st : Fin (4 + A.numStates) :=
        if s'.1 = A.numStates then ⟨3 + A.numStates, by omega⟩ else ⟨3 + s'.1, by omega⟩
      (st, wa, ia)
    else
      let st : Fin (4 + A.numStates) :=
        if isAccept ws ix then ⟨1, by omega⟩ else ⟨2, by omega⟩
      (st, stayAct k inpSym ws ix)

private def liftTM {k m : ℕ} (cfg : RATMConfig (m + 1) k) : RATMConfig (4 + m) k :=
  ⟨⟨3 + cfg.state.1, by omega⟩, cfg.tapes⟩

private theorem stepCfg_toRandomAccessTM_block {k : ℕ} (A : TMBlock k)
    (isAccept : (Fin k → RATMSym) → RATMSym → Bool)
    (inp : ℕ → RATMSym) (t : ℕ) (cfg : RATMConfig (A.numStates + 1) k)
    (h : cfg.state.1 < A.numStates) :
    (toRandomAccessTM A isAccept).stepCfg inp t (liftTM cfg) =
      liftTM (A.stepCfg inp t cfg) := by
  dsimp only [RandomAccessTM.stepCfg, stepCfg, toRandomAccessTM, liftTM]
  have hne0 : ¬(3 + cfg.state.1 = 0) := by omega
  have hne1 : ¬(3 + cfg.state.1 = 1) := by omega
  have hne2 : ¬(3 + cfg.state.1 = 2) := by omega
  have hltA : 3 + cfg.state.1 < 3 + A.numStates := by omega
  simp only [hne0, ↓reduceDIte, hne1, hne2, hltA, h, Nat.add_sub_cancel_left]
  rcases hstep : A.step ⟨cfg.state.1, h⟩ (inp (readIdxAddr (t + 1) cfg.tapes.idxTape))
      (fun i ↦ cfg.tapes.workTapes i (cfg.tapes.workHeads i)) (cfg.tapes.idxTape cfg.tapes.idxHead)
    with ⟨s', wa, ia⟩
  ext <;> simp [hstep]
  split_ifs with hs <;> simp [hs]

private theorem runFrom_toRandomAccessTM_sink {k : ℕ} (A : TMBlock k)
    (isAccept : (Fin k → RATMSym) → RATMSym → Bool)
    (inp : ℕ → RATMSym) (b : Bool) :
    ∀ extra t₀ (ts : RATMTapes k),
      let st : Fin (toRandomAccessTM A isAccept).numStates :=
        if b then ⟨1, by dsimp [toRandomAccessTM]; omega⟩
        else ⟨2, by dsimp [toRandomAccessTM]; omega⟩
      ((toRandomAccessTM A isAccept).runFrom inp t₀ extra ⟨st, ts⟩).state.1 =
        if b then 1 else 2 := by
  intro extra
  induction extra with
  | zero => intro t₀ ts; cases b <;> rfl
  | succ extra ih =>
    intro t₀ ts
    dsimp only [RandomAccessTM.runFrom]
    have hstep : (toRandomAccessTM A isAccept).stepCfg inp t₀
        ⟨if b then ⟨1, by dsimp [toRandomAccessTM]; omega⟩
         else ⟨2, by dsimp [toRandomAccessTM]; omega⟩, ts⟩ =
        ⟨if b then ⟨1, by dsimp [toRandomAccessTM]; omega⟩
         else ⟨2, by dsimp [toRandomAccessTM]; omega⟩, ts⟩ := by
      cases b <;>
        · dsimp only [RandomAccessTM.stepCfg, toRandomAccessTM]
          ext <;> simp [stayAct, TapeMove.delta]
    rw [hstep]
    exact ih (t₀ + 1) ts

theorem decidesIn_toRandomAccessTM {k : ℕ} (A : TMBlock k)
    (isAccept : (Fin k → RATMSym) → RATMSym → Bool)
    {inp : ℕ → RATMSym} {bound : ℕ} {ts' : RATMTapes k}
    (hA : A.HaltsWith inp 1 (RATMTapes.init k) bound ts') :
    (toRandomAccessTM A isAccept).DecidesIn inp (bound + 2)
      (isAccept (fun i ↦ ts'.workTapes i (ts'.workHeads i)) (ts'.idxTape ts'.idxHead)) := by
  obtain ⟨steps, hs, ha⟩ := hA
  set M := toRandomAccessTM A isAccept
  set b := isAccept (fun i ↦ ts'.workTapes i (ts'.workHeads i)) (ts'.idxTape ts'.idxHead)
  have h0 : M.stepCfg inp 0 M.initCfg = liftTM ⟨0, RATMTapes.init k⟩ := by
    ext
    · simp only [M, RandomAccessTM.stepCfg, RandomAccessTM.initCfg, toRandomAccessTM, liftTM,
        Fin.val_zero, ↓reduceDIte]
      by_cases hA0 : A.numStates = 0 <;> simp [hA0]
    all_goals simp [M, RandomAccessTM.stepCfg, RandomAccessTM.initCfg, toRandomAccessTM, liftTM,
      stayAct, TapeMove.delta]
  have hrun : ∀ r ≤ steps,
      M.runFrom inp 1 r (liftTM ⟨0, RATMTapes.init k⟩) =
        liftTM (A.runCfg inp 1 r ⟨0, RATMTapes.init k⟩) := by
    intro r hr
    have hgen : ∀ q t (cfg : RATMConfig (A.numStates + 1) k),
        (∀ u < q, (A.runCfg inp t u cfg).state.1 < A.numStates) →
        M.runFrom inp t q (liftTM cfg) = liftTM (A.runCfg inp t q cfg) := by
      intro q; induction q with
      | zero => intro _ _ _; rfl
      | succ q ih =>
        intro t cfg hq
        have hu : cfg.state.1 < A.numStates := hq 0 (Nat.zero_lt_succ q)
        dsimp only [RandomAccessTM.runFrom, runCfg]
        rw [stepCfg_toRandomAccessTM_block A isAccept inp t cfg hu]
        exact ih (t + 1) (A.stepCfg inp t cfg) (fun u hu' ↦ hq (u + 1) (Nat.succ_lt_succ hu'))
    exact hgen r 1 ⟨0, RATMTapes.init k⟩ (fun u hu ↦ ha.2 u (lt_of_lt_of_le hu hr))
  have h1 : M.run inp (1 + steps) =
      ⟨⟨3 + A.numStates, by dsimp [M, toRandomAccessTM]; omega⟩, ts'⟩ := by
    dsimp only [RandomAccessTM.run]
    rw [Nat.add_comm 1 steps]
    dsimp only [RandomAccessTM.runFrom]
    rw [h0, hrun steps le_rfl, ha.1]
    ext <;> simp [liftTM]
  have hdec : M.stepCfg inp (1 + steps)
      ⟨⟨3 + A.numStates, by dsimp [M, toRandomAccessTM]; omega⟩, ts'⟩ =
      ⟨if b then ⟨1, by dsimp [M, toRandomAccessTM]; omega⟩
       else ⟨2, by dsimp [M, toRandomAccessTM]; omega⟩, ts'⟩ := by
    have hne0 : ¬(3 + A.numStates = 0) := by omega
    have hne1 : ¬(3 + A.numStates = 1) := by omega
    have hne2 : ¬(3 + A.numStates = 2) := by omega
    have hnlt : ¬(3 + A.numStates < 3 + A.numStates) := by omega
    dsimp only [M, RandomAccessTM.stepCfg, toRandomAccessTM]
    simp only [hne0, ↓reduceDIte, hne1, hne2, hnlt]
    ext
    · cases hb : b <;> simp [b, hb]
    all_goals
      simp [stayAct, TapeMove.delta]
  dsimp only [RandomAccessTM.DecidesIn, RandomAccessTM.run]
  have hsplit : bound + 2 = (1 + steps + 1) + (bound - steps) := by omega
  rw [hsplit, M.runFrom_add, M.runFrom_add]
  change (M.runFrom inp (0 + (1 + steps) + 1) (bound - steps)
    (M.stepCfg inp (0 + (1 + steps)) (M.run inp (1 + steps)))).state.1 = if b then 1 else 2
  rw [h1, Nat.zero_add, hdec]
  exact runFrom_toRandomAccessTM_sink A isAccept inp b (bound - steps) (1 + steps + 1) ts'

/-! ### Primitive Index-Tape Actions -/

/-- Write `sym` at `idxHead` and move `idxHead` by `mv`, leaving work tapes unchanged. -/
@[expose] def idxAct {k : ℕ} (sym : RATMSym) (mv : TapeMove) : TMBlock k :=
  act (fun _ ws _ ↦ (fun i ↦ (ws i, .stay), (sym, mv)))

/-- Move `idxHead` right by 1 without modifying any tape symbol or work head. -/
@[expose] def idxMoveRight (k : ℕ) : TMBlock k :=
  act (fun _ ws ix ↦ (fun i ↦ (ws i, .stay), (ix, .right)))

/-- Move `idxHead` left by 1 without modifying any tape symbol or work head. -/
@[expose] def idxMoveLeft (k : ℕ) : TMBlock k :=
  act (fun _ ws ix ↦ (fun i ↦ (ws i, .stay), (ix, .left)))

theorem haltsAt_idxAct {k : ℕ} (sym : RATMSym) (mv : TapeMove)
    (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes k) :
    (idxAct sym mv).HaltsAt inp t₀ ts 1
      { workTapes := ts.workTapes
        workHeads := ts.workHeads
        idxTape := Function.update ts.idxTape ts.idxHead sym
        idxHead := ts.idxHead + mv.delta } := by
  have h := haltsAt_act (fun (_ : RATMSym) (ws : Fin k → RATMSym) (_ : RATMSym) ↦
    (fun i ↦ (ws i, .stay), (sym, mv))) inp t₀ ts
  refine ⟨h.1.trans ?_, h.2⟩
  congr 1; ext <;> simp [TapeMove.delta]

theorem haltsAt_idxMoveRight {k : ℕ} (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes k) :
    (idxMoveRight k).HaltsAt inp t₀ ts 1
      { workTapes := ts.workTapes
        workHeads := ts.workHeads
        idxTape := ts.idxTape
        idxHead := ts.idxHead + 1 } := by
  have h := haltsAt_act (fun (_ : RATMSym) (ws : Fin k → RATMSym) (ix : RATMSym) ↦
    (fun i ↦ (ws i, .stay), (ix, .right))) inp t₀ ts
  refine ⟨h.1.trans ?_, h.2⟩
  congr 1; ext <;> simp [TapeMove.delta]

theorem haltsAt_idxMoveLeft {k : ℕ} (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes k) :
    (idxMoveLeft k).HaltsAt inp t₀ ts 1
      { workTapes := ts.workTapes
        workHeads := ts.workHeads
        idxTape := ts.idxTape
        idxHead := ts.idxHead + (-1) } := by
  have h := haltsAt_act (fun (_ : RATMSym) (ws : Fin k → RATMSym) (ix : RATMSym) ↦
    (fun i ↦ (ws i, .stay), (ix, .left))) inp t₀ ts
  refine ⟨h.1.trans ?_, h.2⟩
  congr 1; ext <;> simp [TapeMove.delta]

end TMBlock
end Papers.lipics_mfcs_2024_10
