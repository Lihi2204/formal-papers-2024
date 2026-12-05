module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "Repetitive
   Finite Automata With Translucent Letters", arXiv:2409.06975,
   https://arxiv.org/abs/2409.06975, DOI: https://doi.org/10.4204/EPTCS.407.11. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.RAM.Input
public import Papers.arxiv_2409_06975.MembershipQueue

import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Compiled `k`-Queue RAM Simulator for Deterministic `RDFAwtl`

This module constructs and verifies the compiled Cook–Reckhow logarithmic-cost RAM program
(`DetAuto.compile`) implementing the Nagy–Kovács `k`-queue algorithm for a finite deterministic
`RDFAwtl` over `Fin k` with state set `Fin m` (used for Corollary `CorMembership` in
`Membership.lean`).

## Main definitions

* `DetAuto`: concrete finite deterministic automaton table over `Fin k` and `Fin m`.
* `RunBound`: reachability paired with the uniform logarithmic-cost bound `t * (2 * bitLength M)`.
* `DetAuto.compile`: complete RAM program (`Input.prepare` + queue initialization + input scan +
  unrolled state transition blocks + accept/reject epilogue).
* `DetAuto.SimInv`: register and queue invariant at state-block boundaries.

## Main results

* `DetAuto.run_fill_to_sim`: Phase 0 + Phase 1 scan and queue population in `initLen k + 12n + 2`
  steps.
* `DetAuto.run_stateBlock`: one automaton transition simulated in `≤ 9k + 5` RAM steps.
* `DetAuto.run_accept_epilogue`, `DetAuto.run_reject_epilogue`: halting epilogues.
-/

public section

namespace Papers.arxiv_2409_06975

open Cslib.RAM

/-! ### Generic RAM indexing, register bounds, and `RunBound` -/

private theorem getElem?_append_right_of_eq {α : Type*} {l₁ l₂ : List α} {i j : ℕ}
    (hij : i = l₁.length + j) : (l₁ ++ l₂)[i]? = l₂[j]? := by
  subst hij
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem length_flatten_ofFn_uniform {α : Type*} {n d : ℕ} (f : Fin n → List α)
    (hlen : ∀ i, (f i).length = d) : ((List.ofFn f).flatten).length = n * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hlen 0,
      ih (fun i => f i.succ) (fun i => hlen i.succ)]
    ring

private theorem getElem?_flatten_ofFn_uniform {α : Type*} {n d : ℕ} (f : Fin n → List α)
    (hlen : ∀ i, (f i).length = d) (i : Fin n) {j : ℕ} (hj : j < d) :
    ((List.ofFn f).flatten)[i.1 * d + j]? = (f i)[j]? := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, zero_mul, zero_add]
      rw [List.getElem?_append_left (by rw [hlen 0]; exact hj)]
    · intro i'
      have hidx : i'.succ.1 * d + j = (f 0).length + (i'.1 * d + j) := by
        rw [hlen 0, Fin.val_succ]; ring
      rw [getElem?_append_right_of_eq hidx]
      exact ih (fun x => f x.succ) (fun x => hlen x.succ) i'

/-- All registers hold values `≤ M`. -/
def RegsBounded (regs : Cslib.URM.Regs) (M : ℕ) : Prop :=
  ∀ r, regs.read r ≤ M

private theorem RegsBounded.write {regs : Cslib.URM.Regs} {M : ℕ} (h : RegsBounded regs M)
    (d v : ℕ) (hv : v ≤ M) : RegsBounded (regs.write d v) M := by
  intro r
  by_cases hrd : r = d
  · subst hrd; rw [Cslib.URM.Regs.write_read_self]; exact hv
  · rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ hrd]; exact h r

/-- Every `.const` instruction in `p` loads a constant `≤ M`. -/
private def ConstBounded (p : Program) (M : ℕ) : Prop :=
  ∀ (pc d v : ℕ), p[pc]? = some (Instr.const d v) → v ≤ M

private theorem stepCost_logCost_le_of_bounded {p : Program} {s : State} {M : ℕ}
    (hreg : RegsBounded s.regs M) (hconst : ConstBounded p M) :
    stepCost logCost p s ≤ 2 * bitLength M := by
  cases hi : p[s.pc]? with
  | none => rw [stepCost, hi]; exact Nat.zero_le _
  | some instr =>
    rw [stepCost_of_getElem? hi]
    cases instr with
    | const d v =>
      have h1 : bitLength v ≤ bitLength M := bitLength_mono (hconst s.pc d v hi)
      change bitLength v ≤ 2 * bitLength M
      omega
    | add _ i j =>
      have h1 : bitLength (s.regs.read i) ≤ bitLength M := bitLength_mono (hreg i)
      have h2 : bitLength (s.regs.read j) ≤ bitLength M := bitLength_mono (hreg j)
      change bitLength (s.regs.read i) + bitLength (s.regs.read j) ≤ 2 * bitLength M
      omega
    | sub _ i j =>
      have h1 : bitLength (s.regs.read i) ≤ bitLength M := bitLength_mono (hreg i)
      have h2 : bitLength (s.regs.read j) ≤ bitLength M := bitLength_mono (hreg j)
      change bitLength (s.regs.read i) + bitLength (s.regs.read j) ≤ 2 * bitLength M
      omega
    | mul _ i j =>
      have h1 : bitLength (s.regs.read i) ≤ bitLength M := bitLength_mono (hreg i)
      have h2 : bitLength (s.regs.read j) ≤ bitLength M := bitLength_mono (hreg j)
      change bitLength (s.regs.read i) + bitLength (s.regs.read j) ≤ 2 * bitLength M
      omega
    | load _ a =>
      have h1 : bitLength (s.regs.read a) ≤ bitLength M := bitLength_mono (hreg a)
      have h2 : bitLength (s.regs.read (s.regs.read a)) ≤ bitLength M := bitLength_mono (hreg _)
      change bitLength (s.regs.read a) + bitLength (s.regs.read (s.regs.read a)) ≤ 2 * bitLength M
      omega
    | store a i =>
      have h1 : bitLength (s.regs.read a) ≤ bitLength M := bitLength_mono (hreg a)
      have h2 : bitLength (s.regs.read i) ≤ bitLength M := bitLength_mono (hreg i)
      change bitLength (s.regs.read a) + bitLength (s.regs.read i) ≤ 2 * bitLength M
      omega
    | jpos i _ =>
      have h1 : bitLength (s.regs.read i) ≤ bitLength M := bitLength_mono (hreg i)
      change bitLength (s.regs.read i) ≤ 2 * bitLength M
      omega

/-- Exact state reachability paired with the uniform logarithmic-cost bound
`t * (2 * bitLength M)`. -/
structure RunBound (p : Program) (M : ℕ) (s₁ s₂ : State) (t : ℕ) : Prop where
  /-- Exact state after `t` steps. -/
  run_eq : run p t s₁ = s₂
  /-- Logarithmic-cost upper bound for those `t` steps. -/
  time_le : time logCost p t s₁ ≤ t * (2 * bitLength M)

/-- Zero-step reflexivity for `RunBound`. -/
theorem RunBound.refl (p : Program) (M : ℕ) (s : State) : RunBound p M s s 0 :=
  ⟨rfl, by simp⟩

/-- Composition of consecutive `RunBound` segments. -/
theorem RunBound.trans {p : Program} {M : ℕ} {s₁ s₂ s₃ : State} {t₁ t₂ : ℕ}
    (h1 : RunBound p M s₁ s₂ t₁) (h2 : RunBound p M s₂ s₃ t₂) :
    RunBound p M s₁ s₃ (t₁ + t₂) := by
  refine ⟨by rw [run_add, h1.run_eq, h2.run_eq], ?_⟩
  rw [time_add, h1.run_eq, Nat.add_mul]
  exact Nat.add_le_add h1.time_le h2.time_le

private theorem RunBound.step {p : Program} {M : ℕ} {s₁ s₂ : State} {instr : Instr}
    (hi : p[s₁.pc]? = some instr) (hreg : RegsBounded s₁.regs M) (hconst : ConstBounded p M)
    (hexec : instr.exec s₁ = s₂) : RunBound p M s₁ s₂ 1 := by
  refine ⟨by rw [run_succ, run_zero, step_of_getElem? hi, hexec], ?_⟩
  rw [time_succ, time_zero, Nat.add_zero, Nat.one_mul]
  exact stepCost_logCost_le_of_bounded hreg hconst

/-! ### Compiled `k`-queue RAM program for `DetAuto k m` -/

/-- Concrete finite deterministic `RNFAwtl` table over `Fin k` with state set `Fin m`. -/
structure DetAuto (k m : ℕ) where
  /-- Translucency table (`true` means translucent). -/
  tau : Fin m → Fin k → Bool
  /-- Unique start state. -/
  start : Fin m
  /-- Letter transition function (`none` = reject). -/
  step : Fin m → Fin k → Option (Fin m)
  /-- Sentinel transition: `none` = accept, `some none` = reject, `some (some q')` = repeatEnd. -/
  endStep : Fin m → Option (Option (Fin m))

namespace DetAuto

variable {k m : ℕ}

/-- Base register `R = 16 + 2k` where `Input.prepare` places the input length header. -/
def regBase (k : ℕ) : ℕ := 16 + 2 * k

/-- Length of `Input.prepare (regBase k)`. -/
def prepLen (k : ℕ) : ℕ := 12 + regBase k

/-- Length of the queue-pointer initialization block. -/
def initLen (k : ℕ) : ℕ := 7 + 3 * k

/-- Entry PC of the input-scanning loop (Phase 1). -/
private def fillPC (k : ℕ) : ℕ := prepLen k + initLen k

private def fillLen : ℕ := 13

/-- Entry PC of the automaton simulation table (Phase 2). -/
private def simPC (k : ℕ) : ℕ := fillPC k + fillLen

private def blockLen (k : ℕ) : ℕ := 13 * k + 3

/-- Entry PC of the compiled transition block for state `q : Fin m`. -/
def statePC (k : ℕ) (q : Fin m) : ℕ := simPC k + q.1 * blockLen k

/-- Entry PC of the accepting epilogue (`r0 := 1`, halt). -/
def accPC (k m : ℕ) : ℕ := simPC k + m * blockLen k

/-- Entry PC of the rejecting epilogue (`r0 := 0`, halt). -/
def rejPC (k m : ℕ) : ℕ := accPC k m + 2

private def haltPC (k m : ℕ) : ℕ := accPC k m + 3

/-- Starting register of queue `a` in RAM. -/
def qbase (k n : ℕ) (a : Fin k) : ℕ := regBase k + 1 + n + a.1 * n

/-- Uniform upper bound on all register values during execution on an input of length `n`. -/
def valBound (k n : ℕ) : ℕ := regBase k + 1 + (k + 1) * n + k + 1

/-- Lower bound `5 ≤ regBase k` needed by `Cslib.RAM.Input.prepare`. -/
theorem five_le_regBase (k : ℕ) : 5 ≤ regBase k := by
  simp only [regBase]; omega

/-- Explicit formula for `prepLen k`. -/
theorem prepLen_eq (k : ℕ) : prepLen k = (Input.prepare (regBase k)).length := by
  rw [Input.length_prepare]; rfl

/-- `bitLength (valBound k n)` grows linearly in `bitLength n` with a constant depending only on
`k`. -/
theorem bitLength_valBound_le (k n : ℕ) :
    bitLength (valBound k n) ≤
      (bitLength (regBase k + k + 2) + bitLength (k + 1) + 1) * bitLength n := by
  have h1 : 1 ≤ bitLength n := one_le_bitLength n
  have hval : valBound k n = (regBase k + k + 2) + (k + 1) * n := by
    simp only [valBound]; omega
  rw [hval]
  have hadd := bitLength_add_le (regBase k + k + 2) ((k + 1) * n)
  have hmul := bitLength_mul_le (k + 1) n
  have hle1 : bitLength (regBase k + k + 2) ≤ bitLength (regBase k + k + 2) * bitLength n :=
    Nat.le_mul_of_pos_right _ h1
  have hle2 : bitLength (k + 1) ≤ bitLength (k + 1) * bitLength n :=
    Nat.le_mul_of_pos_right _ h1
  calc bitLength (regBase k + k + 2 + (k + 1) * n)
      ≤ bitLength (regBase k + k + 2) + (bitLength (k + 1) + bitLength n) := by omega
    _ ≤ bitLength (regBase k + k + 2) * bitLength n +
        (bitLength (k + 1) * bitLength n + 1 * bitLength n) := by omega
    _ = (bitLength (regBase k + k + 2) + bitLength (k + 1) + 1) * bitLength n := by ring

private theorem base_add_n_le_valBound (k n : ℕ) : regBase k + 1 + n ≤ valBound k n := by
  simp only [valBound]; rw [Nat.add_mul, Nat.one_mul]; omega

private theorem le_valBound_of_le_succ (k n v : ℕ) (h : v ≤ n + 1) : v ≤ valBound k n := by
  have := base_add_n_le_valBound k n; simp only [regBase] at this; omega

private theorem k_le_valBound (k n : ℕ) : k ≤ valBound k n := by
  simp only [valBound]; omega

private def initQueuePtrs (k : ℕ) : Program :=
  (List.ofFn fun a : Fin k =>
    [.add (16 + a.1) 7 0, .add (16 + k + a.1) 7 0, .add 7 7 2]).flatten

private theorem length_initQueuePtrs (k : ℕ) : (initQueuePtrs k).length = 3 * k := by
  simpa [initQueuePtrs, Nat.mul_comm] using
    length_flatten_ofFn_uniform (d := 3)
      (fun a : Fin k => [Instr.add (16 + a.1) 7 0, .add (16 + k + a.1) 7 0, .add 7 7 2])
      (fun _ => rfl)

private def initBlock (k : ℕ) : Program :=
  [.const 1 1, .add 2 (regBase k) 0, .add 3 2 1, .add 9 2 0,
   .const 10 (regBase k + 1), .add 7 10 2, .const 4 0] ++ initQueuePtrs k

private theorem length_initBlock (k : ℕ) : (initBlock k).length = initLen k := by
  simp only [initBlock, initLen, List.length_append, List.length_cons, List.length_nil,
    length_initQueuePtrs]

private def fillBlock (B : DetAuto k m) : Program :=
  [.jpos 9 (fillPC k + 2),
   .jpos 1 (statePC k B.start),
   .load 5 10,
   .const 7 (16 + k),
   .add 7 7 5,
   .load 8 7,
   .store 8 4,
   .add 8 8 1,
   .store 7 8,
   .add 4 4 1,
   .add 10 10 1,
   .sub 9 9 1,
   .jpos 1 (fillPC k)]

private theorem length_fillBlock (B : DetAuto k m) : (fillBlock B).length = fillLen := rfl

private def checkBlock (B : DetAuto k m) (q : Fin m) (a : Fin k) : Program :=
  let cbase := statePC k q + 2 + 9 * a.1
  let cnext := cbase + 9
  if B.tau q a then
    [.jpos 1 cnext] ++ List.replicate 8 (.const 15 0)
  else
    [.sub 9 (16 + k + a.1) (16 + a.1),
     .jpos 9 (cbase + 3),
     .jpos 1 cnext,
     .load 7 (16 + a.1),
     .sub 8 5 7,
     .jpos 8 (cbase + 7),
     .jpos 1 cnext,
     .add 5 7 0,
     .const 6 a.1]

private theorem length_checkBlock (B : DetAuto k m) (q : Fin m) (a : Fin k) :
    (checkBlock B q a).length = 9 := by
  simp only [checkBlock]
  split_ifs <;> rfl

/-- Jump target for reading letter `a` in state `q`. -/
def letterTarget (B : DetAuto k m) (q : Fin m) (a : Fin k) : ℕ :=
  match B.step q a with
  | some q' => statePC k q'
  | none => rejPC k m

/-- Formula for `letterTarget` when `B.step q a = some q'`. -/
theorem letterTarget_some (B : DetAuto k m) {q q' : Fin m} {a : Fin k}
    (h : B.step q a = some q') : letterTarget B q a = statePC k q' := by
  simp [letterTarget, h]

/-- Formula for `letterTarget` when `B.step q a = none`. -/
theorem letterTarget_none (B : DetAuto k m) {q : Fin m} {a : Fin k}
    (h : B.step q a = none) : letterTarget B q a = rejPC k m := by
  simp [letterTarget, h]

private def dispBlock (B : DetAuto k m) (q : Fin m) (a : Fin k) : Program :=
  let dbase := statePC k q + 2 + 9 * k + 4 * a.1
  [.jpos 6 (dbase + 3),
   .add (16 + a.1) (16 + a.1) 1,
   .jpos 1 (letterTarget B q a),
   .sub 6 6 1]

private theorem length_dispBlock (B : DetAuto k m) (q : Fin m) (a : Fin k) :
    (dispBlock B q a).length = 4 := rfl

/-- Jump target for the sentinel transition in state `q`. -/
def endTarget (B : DetAuto k m) (q : Fin m) : ℕ :=
  match B.endStep q with
  | none => accPC k m
  | some none => rejPC k m
  | some (some q') => statePC k q'

/-- Formula for `endTarget` on acceptance. -/
theorem endTarget_none (B : DetAuto k m) {q : Fin m} (h : B.endStep q = none) :
    endTarget B q = accPC k m := by simp [endTarget, h]

/-- Formula for `endTarget` on rejection. -/
theorem endTarget_some_none (B : DetAuto k m) {q : Fin m} (h : B.endStep q = some none) :
    endTarget B q = rejPC k m := by simp [endTarget, h]

/-- Formula for `endTarget` on sentinel state change. -/
theorem endTarget_some_some (B : DetAuto k m) {q q' : Fin m} (h : B.endStep q = some (some q')) :
    endTarget B q = statePC k q' := by simp [endTarget, h]

private def stateBlock (B : DetAuto k m) (q : Fin m) : Program :=
  [.add 5 3 0, .const 6 k] ++
    (List.ofFn (checkBlock B q)).flatten ++
    (List.ofFn (dispBlock B q)).flatten ++
    [.jpos 1 (endTarget B q)]

private theorem length_stateBlock (B : DetAuto k m) (q : Fin m) :
    (stateBlock B q).length = blockLen k := by
  simp only [stateBlock, List.length_append, List.length_cons, List.length_nil]
  rw [length_flatten_ofFn_uniform (d := 9) (checkBlock B q) (length_checkBlock B q),
    length_flatten_ofFn_uniform (d := 4) (dispBlock B q) (length_dispBlock B q)]
  simp only [blockLen]
  omega

private def simBlock (B : DetAuto k m) : Program :=
  (List.ofFn (stateBlock B)).flatten

private theorem length_simBlock (B : DetAuto k m) :
    (simBlock B).length = m * blockLen k :=
  length_flatten_ofFn_uniform (d := blockLen k) (stateBlock B) (length_stateBlock B)

private def epilogueBlock (k m : ℕ) : Program :=
  [.const 0 1, .jpos 1 (haltPC k m), .const 0 0]

/-- Tail program appended after `Cslib.RAM.Input.prepare (regBase k)`. -/
def tailProg (B : DetAuto k m) : Program :=
  initBlock k ++ fillBlock B ++ simBlock B ++ epilogueBlock k m

/-- Complete compiled RAM program for `B : DetAuto k m`. -/
def compile (B : DetAuto k m) : Program :=
  Input.prepare (regBase k) ++ tailProg B

/-- Decomposition of `compile B` into `Input.prepare` followed by `tailProg B`. -/
theorem compile_eq (B : DetAuto k m) :
    compile B = Input.prepare (regBase k) ++ tailProg B := by rfl

private theorem length_compile (B : DetAuto k m) : (compile B).length = haltPC k m := by
  simp only [compile, tailProg, epilogueBlock, List.length_append, Input.length_prepare,
    length_initBlock, length_fillBlock, length_simBlock, List.length_cons, List.length_nil,
    haltPC, accPC, simPC, fillPC, prepLen]
  omega

private theorem constBounded_compile (B : DetAuto k m) (n : ℕ) :
    ConstBounded (compile B) (valBound k n) := by
  intro pc d v hpc
  have hmem : Instr.const d v ∈ compile B := List.mem_of_getElem? hpc
  have hv_le : v ≤ regBase k + 1 := by
    rw [compile, tailProg] at hmem
    simp only [List.mem_append] at hmem
    rcases hmem with hprep | (((hinit | hfill) | hsim) | hepi)
    · simp only [Input.prepare, List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_map,
        List.mem_range, or_false] at hprep
      rcases hprep with h | ⟨i, _, hi⟩
      · rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;>
          cases h <;> simp only [regBase] <;> omega
      · cases hi; exact Nat.zero_le _
    · simp only [initBlock, initQueuePtrs, List.mem_append, List.mem_cons, List.not_mem_nil,
        List.mem_flatten, List.mem_ofFn, or_false] at hinit
      rcases hinit with h | ⟨l, ⟨a, rfl⟩, hl⟩
      · rcases h with h | h | h | h | h | h | h <;> cases h <;> simp only [regBase] <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with h | h | h <;> cases h
    · simp only [fillBlock, List.mem_cons, List.not_mem_nil, or_false] at hfill
      rcases hfill with h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h
      simp only [regBase]; omega
    · simp only [simBlock, List.mem_flatten, List.mem_ofFn] at hsim
      obtain ⟨l, ⟨q, rfl⟩, hl⟩ := hsim
      simp only [stateBlock, List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_flatten,
        List.mem_ofFn, or_false] at hl
      rcases hl with ((h1 | ⟨l', ⟨a, rfl⟩, hl'⟩) | ⟨l', ⟨a, rfl⟩, hl'⟩) | h4
      · rcases h1 with h | h <;> cases h
        simp only [regBase]; omega
      · simp only [checkBlock] at hl'
        split_ifs at hl'
        · rcases List.mem_append.mp hl' with h | h
          · rcases List.mem_singleton.mp h with h; cases h
          · cases List.eq_of_mem_replicate h; exact Nat.zero_le _
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
          rcases hl' with h | h | h | h | h | h | h | h | h <;> cases h
          have := a.2; simp only [regBase]; omega
      · simp only [dispBlock, List.mem_cons, List.not_mem_nil, or_false] at hl'
        rcases hl' with h | h | h | h <;> cases h
      · cases h4
    · simp only [epilogueBlock, List.mem_cons, List.not_mem_nil, or_false] at hepi
      rcases hepi with h | h | h <;> cases h <;> simp only [regBase] <;> omega
  simp only [valBound]; omega

/-! #### Instruction-fetch lemmas -/

private theorem compile_get_init (B : DetAuto k m) {j : ℕ} (hj : j < initLen k) :
    (compile B)[prepLen k + j]? = (initBlock k)[j]? := by
  simp only [compile, tailProg, List.append_assoc]
  rw [getElem?_append_right_of_eq (j := j) (by rw [Input.length_prepare]; rfl)]
  rw [List.getElem?_append_left (by rw [length_initBlock]; exact hj)]

private theorem compile_get_initPtr (B : DetAuto k m) (a : Fin k) {j : ℕ} (hj : j < 3) :
    (compile B)[prepLen k + 7 + 3 * a.1 + j]? =
      ([Instr.add (16 + a.1) 7 0, .add (16 + k + a.1) 7 0, .add 7 7 2] : Program)[j]? := by
  have hlt : 7 + 3 * a.1 + j < initLen k := by have := a.2; simp only [initLen]; omega
  rw [show prepLen k + 7 + 3 * a.1 + j = prepLen k + (7 + 3 * a.1 + j) by omega]
  rw [compile_get_init B hlt]
  simp only [initBlock]
  rw [getElem?_append_right_of_eq (j := 3 * a.1 + j) (by simp; omega)]
  rw [show 3 * a.1 + j = a.1 * 3 + j by ring]
  exact getElem?_flatten_ofFn_uniform (d := 3)
    (fun a : Fin k => [Instr.add (16 + a.1) 7 0, .add (16 + k + a.1) 7 0, .add 7 7 2])
    (fun _ => rfl) a hj

private theorem compile_get_fill (B : DetAuto k m) {j : ℕ} (hj : j < fillLen) :
    (compile B)[fillPC k + j]? = (fillBlock B)[j]? := by
  simp only [compile, tailProg, List.append_assoc]
  rw [getElem?_append_right_of_eq (j := initLen k + j)
    (by rw [Input.length_prepare]; simp only [fillPC, prepLen]; omega)]
  rw [getElem?_append_right_of_eq (j := j) (by rw [length_initBlock])]
  rw [List.getElem?_append_left (by rw [length_fillBlock]; exact hj)]

private theorem compile_get_state (B : DetAuto k m) (q : Fin m) {j : ℕ} (hj : j < blockLen k) :
    (compile B)[statePC k q + j]? = (stateBlock B q)[j]? := by
  simp only [compile, tailProg, List.append_assoc]
  rw [getElem?_append_right_of_eq (j := initLen k + (fillLen + (q.1 * blockLen k + j)))
    (by rw [Input.length_prepare]; simp only [statePC, simPC, fillPC, prepLen]; omega)]
  rw [getElem?_append_right_of_eq (j := fillLen + (q.1 * blockLen k + j))
    (by rw [length_initBlock])]
  rw [getElem?_append_right_of_eq (j := q.1 * blockLen k + j) (by rw [length_fillBlock])]
  rw [List.getElem?_append_left (by
    rw [length_simBlock]
    have hq := q.2
    have hmul : (q.1 + 1) * blockLen k ≤ m * blockLen k := Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega)]
  exact getElem?_flatten_ofFn_uniform (d := blockLen k) (stateBlock B) (length_stateBlock B) q hj

private theorem compile_get_check (B : DetAuto k m) (q : Fin m) (a : Fin k) {j : ℕ} (hj : j < 9) :
    (compile B)[statePC k q + 2 + 9 * a.1 + j]? = (checkBlock B q a)[j]? := by
  have ha := a.2
  rw [show statePC k q + 2 + 9 * a.1 + j = statePC k q + (2 + 9 * a.1 + j) by omega]
  rw [compile_get_state B q (by simp only [blockLen]; omega)]
  simp only [stateBlock, List.append_assoc]
  rw [getElem?_append_right_of_eq (j := 9 * a.1 + j) (by simp; omega)]
  rw [List.getElem?_append_left (by
    rw [length_flatten_ofFn_uniform (d := 9) (checkBlock B q) (length_checkBlock B q)]; omega)]
  rw [show 9 * a.1 + j = a.1 * 9 + j by ring]
  exact getElem?_flatten_ofFn_uniform (d := 9) (checkBlock B q) (length_checkBlock B q) a hj

private theorem compile_get_disp (B : DetAuto k m) (q : Fin m) (a : Fin k) {j : ℕ} (hj : j < 4) :
    (compile B)[statePC k q + 2 + 9 * k + 4 * a.1 + j]? = (dispBlock B q a)[j]? := by
  have ha := a.2
  rw [show statePC k q + 2 + 9 * k + 4 * a.1 + j =
    statePC k q + (2 + 9 * k + 4 * a.1 + j) by omega]
  rw [compile_get_state B q (by simp only [blockLen]; omega)]
  simp only [stateBlock, List.append_assoc]
  rw [getElem?_append_right_of_eq (j := 9 * k + 4 * a.1 + j) (by simp; omega)]
  rw [getElem?_append_right_of_eq (j := 4 * a.1 + j) (by
    rw [length_flatten_ofFn_uniform (d := 9) (checkBlock B q) (length_checkBlock B q)]; omega)]
  rw [List.getElem?_append_left (by
    rw [length_flatten_ofFn_uniform (d := 4) (dispBlock B q) (length_dispBlock B q)]; omega)]
  rw [show 4 * a.1 + j = a.1 * 4 + j by ring]
  exact getElem?_flatten_ofFn_uniform (d := 4) (dispBlock B q) (length_dispBlock B q) a hj

private theorem compile_get_endJump (B : DetAuto k m) (q : Fin m) :
    (compile B)[statePC k q + 2 + 9 * k + 4 * k]? = some (.jpos 1 (endTarget B q)) := by
  rw [show statePC k q + 2 + 9 * k + 4 * k = statePC k q + (2 + 9 * k + 4 * k) by omega]
  rw [compile_get_state B q (by simp only [blockLen]; omega)]
  simp only [stateBlock, List.append_assoc]
  rw [getElem?_append_right_of_eq (j := 9 * k + 4 * k) (by simp; omega)]
  rw [getElem?_append_right_of_eq (j := 4 * k) (by
    rw [length_flatten_ofFn_uniform (d := 9) (checkBlock B q) (length_checkBlock B q)]; omega)]
  rw [getElem?_append_right_of_eq (j := 0) (by
    rw [length_flatten_ofFn_uniform (d := 4) (dispBlock B q) (length_dispBlock B q)]; omega)]
  rfl

private theorem compile_get_epilogue (B : DetAuto k m) {j : ℕ} :
    (compile B)[accPC k m + j]? = (epilogueBlock k m)[j]? := by
  simp only [compile, tailProg, List.append_assoc]
  rw [getElem?_append_right_of_eq (j := initLen k + (fillLen + (m * blockLen k + j)))
    (by rw [Input.length_prepare]; simp only [accPC, simPC, fillPC, prepLen]; omega)]
  rw [getElem?_append_right_of_eq (j := fillLen + (m * blockLen k + j))
    (by rw [length_initBlock])]
  rw [getElem?_append_right_of_eq (j := m * blockLen k + j) (by rw [length_fillBlock])]
  rw [getElem?_append_right_of_eq (j := j) (by rw [length_simBlock])]

/-! #### Phase 0 & Phase 1: initialization and queue population -/

private structure FillInv (k : ℕ) (w : List (Fin k)) (regs : Cslib.URM.Regs) (i : ℕ) : Prop where
  r0 : regs.read 0 = 0
  r1 : regs.read 1 = 1
  r2 : regs.read 2 = w.length
  r3 : regs.read 3 = w.length + 1
  r4 : regs.read 4 = i
  r9 : regs.read 9 = w.length - i
  r10 : regs.read 10 = regBase k + 1 + i
  head : ∀ a : Fin k, regs.read (16 + a.1) = qbase k w.length a
  tail : ∀ a : Fin k, regs.read (16 + k + a.1) = qbase k w.length a + (posListPrefix w i a).length
  input : ∀ j (hj : j < w.length), regs.read (regBase k + 1 + j) = (w[j]'hj).1
  queue : ∀ (a : Fin k) (t : ℕ) (ht : t < (posListPrefix w i a).length),
    regs.read (qbase k w.length a + t) = (posListPrefix w i a)[t]'ht
  bounded : RegsBounded regs (valBound k w.length)

private theorem run_initBlock (B : DetAuto k m) (w : List (Fin k)) :
    ∃ regs, RunBound (compile B) (valBound k w.length)
      ⟨prepLen k, Cslib.URM.Regs.ofInputs (Input.encode (regBase k) (w.map Fin.val))⟩
      ⟨fillPC k, regs⟩ (initLen k) ∧ FillInv k w regs 0 := by
  set n := w.length
  set R := regBase k
  set M := valBound k n
  have hconst := constBounded_compile B n
  have hR : 16 ≤ R := by simp [R, regBase]
  have hR_le : R + 1 + n ≤ M := base_add_n_le_valBound k n
  have hread_enc : ∀ r,
      (Cslib.URM.Regs.ofInputs (Input.encode R (w.map Fin.val))).read r =
        if r < R then 0
        else if r = R then n
        else if h : r - (R + 1) < n then (w[r - (R + 1)]'h).1
        else 0 := by
    intro r
    change (List.replicate R 0 ++ (w.map Fin.val).length :: w.map Fin.val).getD r 0 = _
    by_cases hr : r < R
    · rw [ite_eq_left hr, List.getD_append _ _ _ _ (by simpa using hr), List.getD_replicate 0 hr]
    · rw [ite_eq_right hr, List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate]
      by_cases hreq : r = R
      · subst hreq; simp [n]
      · rw [ite_eq_right hreq]
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r - R by omega)
        have hd' : d = r - (R + 1) := by omega
        rw [hd, List.getD_cons_succ, hd']
        by_cases hdn : r - (R + 1) < n
        · rw [dite_eq_left hdn, List.getD_eq_getElem _ 0 (by simp [n, hdn]), List.getElem_map]
        · rw [dite_eq_right hdn, List.getD_eq_default _ 0 (by simp only [List.length_map]; omega)]
  set regs₀ := Cslib.URM.Regs.ofInputs (Input.encode R (w.map Fin.val))
  have hbd₀ : RegsBounded regs₀ M := by
    intro r; rw [hread_enc r]
    split_ifs with h1 h2 h3
    · exact Nat.zero_le _
    · exact le_valBound_of_le_succ k n n (by omega)
    · have := (w[r - (R + 1)]'h3).2; have := k_le_valBound k n; omega
    · exact Nat.zero_le _
  let regs₁ := regs₀.write 1 1
  let regs₂ := regs₁.write 2 n
  let regs₃ := regs₂.write 3 (n + 1)
  let regs₄ := regs₃.write 9 n
  let regs₅ := regs₄.write 10 (R + 1)
  let regs₆ := regs₅.write 7 (R + 1 + n)
  let regs₇ := regs₆.write 4 0
  have hbd₁ : RegsBounded regs₁ M := hbd₀.write 1 1 (le_valBound_of_le_succ k n 1 (by omega))
  have hbd₂ : RegsBounded regs₂ M := hbd₁.write 2 n (le_valBound_of_le_succ k n n (by omega))
  have hbd₃ : RegsBounded regs₃ M :=
    hbd₂.write 3 (n + 1) (le_valBound_of_le_succ k n (n + 1) le_rfl)
  have hbd₄ : RegsBounded regs₄ M := hbd₃.write 9 n (le_valBound_of_le_succ k n n (by omega))
  have hbd₅ : RegsBounded regs₅ M := hbd₄.write 10 (R + 1) (by omega)
  have hbd₆ : RegsBounded regs₆ M := hbd₅.write 7 (R + 1 + n) hR_le
  have hbd₇ : RegsBounded regs₇ M := hbd₆.write 4 0 (Nat.zero_le _)
  have hR0 : 0 < R := by omega
  have hs0 : RunBound (compile B) M ⟨prepLen k, regs₀⟩ ⟨prepLen k + 1, regs₁⟩ 1 :=
    RunBound.step ((compile_get_init B (j := 0) (by simp [initLen])).trans rfl) hbd₀ hconst rfl
  have hs1 : RunBound (compile B) M ⟨prepLen k + 1, regs₁⟩ ⟨prepLen k + 2, regs₂⟩ 1 := by
    refine RunBound.step ((compile_get_init B (j := 1) (by simp [initLen]; omega)).trans rfl)
      hbd₁ hconst ?_
    simp only [Instr.exec, regs₂, regs₁]
    congr 1; congr 1
    rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega), hread_enc R, hread_enc 0]
    simp [hR0]
  have hs2 : RunBound (compile B) M ⟨prepLen k + 2, regs₂⟩ ⟨prepLen k + 3, regs₃⟩ 1 := by
    refine RunBound.step ((compile_get_init B (j := 2) (by simp [initLen]; omega)).trans rfl)
      hbd₂ hconst ?_
    simp only [Instr.exec, regs₃, regs₂, regs₁, Cslib.URM.Regs.write_read_self,
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 2)]
  have hs3 : RunBound (compile B) M ⟨prepLen k + 3, regs₃⟩ ⟨prepLen k + 4, regs₄⟩ 1 := by
    refine RunBound.step ((compile_get_init B (j := 3) (by simp [initLen]; omega)).trans rfl)
      hbd₃ hconst ?_
    simp only [Instr.exec, regs₄, regs₃, regs₂, regs₁]
    congr 1; congr 1
    rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega), Cslib.URM.Regs.write_read_self,
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega), hread_enc 0]
    simp [hR0]
  have hs4 : RunBound (compile B) M ⟨prepLen k + 4, regs₄⟩ ⟨prepLen k + 5, regs₅⟩ 1 :=
    RunBound.step ((compile_get_init B (j := 4) (by simp [initLen]; omega)).trans rfl)
      hbd₄ hconst rfl
  have hs5 : RunBound (compile B) M ⟨prepLen k + 5, regs₅⟩ ⟨prepLen k + 6, regs₆⟩ 1 := by
    refine RunBound.step ((compile_get_init B (j := 5) (by simp [initLen]; omega)).trans rfl)
      hbd₅ hconst ?_
    simp only [Instr.exec, regs₆, regs₅, regs₄, regs₃, regs₂,
      Cslib.URM.Regs.write_read_self,
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (2 : ℕ) ≠ 10),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (2 : ℕ) ≠ 9),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (2 : ℕ) ≠ 3)]
  have hs6 : RunBound (compile B) M ⟨prepLen k + 6, regs₆⟩ ⟨prepLen k + 7, regs₇⟩ 1 :=
    RunBound.step ((compile_get_init B (j := 6) (by simp [initLen]; omega)).trans rfl)
      hbd₆ hconst rfl
  have hsetup : RunBound (compile B) M ⟨prepLen k, regs₀⟩ ⟨prepLen k + 7, regs₇⟩ 7 :=
    (((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5).trans hs6
  have hloop : ∀ j ≤ k, ∃ regs,
      RunBound (compile B) M ⟨prepLen k + 7, regs₇⟩ ⟨prepLen k + 7 + 3 * j, regs⟩ (3 * j) ∧
      regs.read 0 = 0 ∧ regs.read 1 = 1 ∧ regs.read 2 = n ∧ regs.read 3 = n + 1 ∧
      regs.read 4 = 0 ∧ regs.read 9 = n ∧ regs.read 10 = R + 1 ∧
      regs.read 7 = R + 1 + n + j * n ∧
      (∀ a : Fin k, a.1 < j → regs.read (16 + a.1) = qbase k n a ∧
        regs.read (16 + k + a.1) = qbase k n a) ∧
      (∀ l (hl : l < n), regs.read (R + 1 + l) = (w[l]'hl).1) ∧
      RegsBounded regs M := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨regs₇, RunBound.refl _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        fun a ha => by omega, ?_, hbd₇⟩
      · simp [regs₇, regs₆, regs₅, regs₄, regs₃, regs₂, regs₁, hread_enc 0, hR0]
      · simp [regs₇, regs₆, regs₅, regs₄, regs₃, regs₂, regs₁]
      · simp [regs₇, regs₆, regs₅, regs₄, regs₃, regs₂]
      · simp [regs₇, regs₆, regs₅, regs₄, regs₃]
      · simp [regs₇]
      · simp [regs₇, regs₆, regs₅, regs₄]
      · simp [regs₇, regs₆, regs₅]
      · simp [regs₇, regs₆]
      · intro l hl
        simp only [regs₇, regs₆, regs₅, regs₄, regs₃, regs₂, regs₁]
        rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega), hread_enc (R + 1 + l)]
        have h1 : ¬ (R + 1 + l < R) := by omega
        have h2 : R + 1 + l ≠ R := by omega
        rw [ite_eq_right h1, ite_eq_right h2]
        have hsub : R + 1 + l - (R + 1) = l := by omega
        simp [hsub, hl]
    | succ j ih =>
      obtain ⟨rg, hrun, hr0, hr1, hr2, hr3, hr4, hr9, hr10, hr7, hptrs, hinp, hbd⟩ := ih (by omega)
      set a : Fin k := ⟨j, by omega⟩
      have hqb_le : R + 1 + n + j * n ≤ M := by
        have h1 : j * n ≤ k * n := Nat.mul_le_mul_right n (by omega)
        have h2 : (k + 1) * n = k * n + n := by ring
        simp only [M, valBound, R]; omega
      have hqb'_le : R + 1 + n + (j + 1) * n ≤ M := by
        have h1 : (j + 1) * n ≤ k * n := Nat.mul_le_mul_right n hj
        have h2 : (k + 1) * n = k * n + n := by ring
        simp only [M, valBound, R]; omega
      let rg1 := rg.write (16 + j) (R + 1 + n + j * n)
      let rg2 := rg1.write (16 + k + j) (R + 1 + n + j * n)
      let rg3 := rg2.write 7 (R + 1 + n + (j + 1) * n)
      have hbd1 : RegsBounded rg1 M := hbd.write _ _ hqb_le
      have hbd2 : RegsBounded rg2 M := hbd1.write _ _ hqb_le
      have hbd3 : RegsBounded rg3 M := hbd2.write _ _ hqb'_le
      have hst0 : RunBound (compile B) M ⟨prepLen k + 7 + 3 * j, rg⟩
          ⟨prepLen k + 7 + 3 * j + 1, rg1⟩ 1 := by
        refine RunBound.step ((compile_get_initPtr B a (j := 0) (by omega)).trans rfl)
          hbd hconst ?_
        simp [Instr.exec, a, rg1, hr7, hr0]
      have hst1 : RunBound (compile B) M ⟨prepLen k + 7 + 3 * j + 1, rg1⟩
          ⟨prepLen k + 7 + 3 * j + 2, rg2⟩ 1 := by
        refine RunBound.step ((compile_get_initPtr B a (j := 1) (by omega)).trans rfl)
          hbd1 hconst ?_
        simp only [Instr.exec, a, rg2, rg1,
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (7 : ℕ) ≠ 16 + j),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (0 : ℕ) ≠ 16 + j), hr7, hr0,
          Nat.add_zero]
      have hst2 : RunBound (compile B) M ⟨prepLen k + 7 + 3 * j + 2, rg2⟩
          ⟨prepLen k + 7 + 3 * (j + 1), rg3⟩ 1 := by
        refine RunBound.step ((compile_get_initPtr B a (j := 2) (by omega)).trans rfl)
          hbd2 hconst ?_
        simp only [Instr.exec, rg3, rg2, rg1,
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (7 : ℕ) ≠ 16 + k + j),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (7 : ℕ) ≠ 16 + j),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (2 : ℕ) ≠ 16 + k + j),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (2 : ℕ) ≠ 16 + j), hr7, hr2]
        congr 1; congr 1; ring
      refine ⟨rg3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbd3⟩
      · have htot := (hrun.trans hst0).trans (hst1.trans hst2)
        rwa [show 3 * j + 1 + (1 + 1) = 3 * (j + 1) by omega] at htot
      · simp only [rg3, rg2, rg1]; repeat rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
        exact hr0
      · simp only [rg3, rg2, rg1]; repeat rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
        exact hr1
      · simp only [rg3, rg2, rg1]; repeat rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
        exact hr2
      · simp only [rg3, rg2, rg1]; repeat rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
        exact hr3
      · simp only [rg3, rg2, rg1]; repeat rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
        exact hr4
      · simp only [rg3, rg2, rg1]; repeat rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
        exact hr9
      · simp only [rg3, rg2, rg1]; repeat rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
        exact hr10
      · simp [rg3]
      · intro b hb
        by_cases hbj : b.1 = j
        · have hba : b = a := Fin.ext hbj
          subst hba
          constructor
          · simp only [rg3, rg2, rg1, a]
            rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
              Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
              Cslib.URM.Regs.write_read_self]; rfl
          · simp only [rg3, rg2, rg1, a]
            rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
              Cslib.URM.Regs.write_read_self]; rfl
        · have hblt : b.1 < j := by omega
          obtain ⟨h1, h2⟩ := hptrs b hblt
          constructor
          · simp only [rg3, rg2, rg1]
            rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
              Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
              Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega), h1]
          · simp only [rg3, rg2, rg1]
            rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
              Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
              Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega), h2]
      · intro l hl
        have hRdef : R = 16 + 2 * k := rfl
        simp only [rg3, rg2, rg1]
        rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega), hinp l hl]
  obtain ⟨regs, hloop_run, hr0, hr1, hr2, hr3, hr4, hr9, hr10, _, hptrs, hinp, hbd⟩ :=
    hloop k le_rfl
  refine ⟨regs, ?_, ⟨hr0, hr1, hr2, hr3, hr4, hr9, hr10,
    fun a => (hptrs a a.2).1,
    fun a => by rw [posListPrefix_zero, List.length_nil, Nat.add_zero]; exact (hptrs a a.2).2,
    hinp, fun _ _ ht => by rw [posListPrefix_zero] at ht; simp at ht, hbd⟩⟩
  have hfull := hsetup.trans hloop_run
  have hpc : prepLen k + 7 + 3 * k = fillPC k := by simp [fillPC, initLen]; omega
  rwa [hpc] at hfull

private theorem qbase_slot_inj {k n : ℕ} {a₁ a₂ : Fin k} {t₁ t₂ : ℕ}
    (h1 : t₁ < n) (h2 : t₂ < n) (heq : qbase k n a₁ + t₁ = qbase k n a₂ + t₂) :
    a₁ = a₂ ∧ t₁ = t₂ := by
  simp only [qbase] at heq
  have hmul : a₁.1 * n + t₁ = a₂.1 * n + t₂ := by omega
  have ha : a₁.1 = a₂.1 := by
    by_contra hne
    rcases Nat.lt_or_gt.mp hne with hlt | hgt
    · have : (a₁.1 + 1) * n ≤ a₂.1 * n := Nat.mul_le_mul_right n hlt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have : (a₂.1 + 1) * n ≤ a₁.1 * n := Nat.mul_le_mul_right n hgt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  exact ⟨Fin.ext ha, by rw [ha] at hmul; omega⟩

private theorem run_fill_round (B : DetAuto k m) (w : List (Fin k)) {regs : Cslib.URM.Regs}
    {i : ℕ} (hi : i < w.length) (hinv : FillInv k w regs i) :
    ∃ regs', RunBound (compile B) (valBound k w.length) ⟨fillPC k, regs⟩ ⟨fillPC k, regs'⟩ 12 ∧
      FillInv k w regs' (i + 1) := by
  let R := regBase k
  let M := valBound k w.length
  have hconst := constBounded_compile B w.length
  have hR_le : R + 1 + w.length ≤ M := base_add_n_le_valBound k w.length
  have hk_le : k ≤ M := k_le_valBound k w.length
  set a₀ : Fin k := w[i]'hi
  set len₀ := (posListPrefix w i a₀).length
  have hlen₀_lt : len₀ < w.length := (posListPrefix_length_le w i a₀).trans_lt hi
  let dst := qbase k w.length a₀ + len₀
  have hdst_ge : R + 1 + w.length ≤ dst := by simp only [dst, qbase, R]; omega
  have hdst_le : dst + 1 ≤ M := by
    have ha₀ := a₀.2
    have hmul : (a₀.1 + 1) * w.length ≤ k * w.length := Nat.mul_le_mul_right w.length ha₀
    rw [Nat.add_mul, Nat.one_mul] at hmul
    simp only [dst, qbase, M, valBound]
    rw [Nat.add_mul, Nat.one_mul]; omega
  let r1 := regs.write 5 a₀.1
  let r2 := r1.write 7 (16 + k)
  let r3 := r2.write 7 (16 + k + a₀.1)
  let r4 := r3.write 8 dst
  let r5 := r4.write dst i
  let r6 := r5.write 8 (dst + 1)
  let r7 := r6.write (16 + k + a₀.1) (dst + 1)
  let r8 := r7.write 4 (i + 1)
  let r9 := r8.write 10 (R + 1 + (i + 1))
  let r10 := r9.write 9 (w.length - (i + 1))
  have hb1 : RegsBounded r1 M := hinv.bounded.write 5 a₀.1 (by have := a₀.2; omega)
  have hb2 : RegsBounded r2 M := hb1.write 7 (16 + k) (by simp only [R, regBase] at hR_le; omega)
  have hb3 : RegsBounded r3 M :=
    hb2.write 7 (16 + k + a₀.1) (by have := a₀.2; simp only [R, regBase] at hR_le; omega)
  have hb4 : RegsBounded r4 M := hb3.write 8 dst (by omega)
  have hb5 : RegsBounded r5 M := hb4.write dst i (le_valBound_of_le_succ k w.length i (by omega))
  have hb6 : RegsBounded r6 M := hb5.write 8 (dst + 1) hdst_le
  have hb7 : RegsBounded r7 M := hb6.write (16 + k + a₀.1) (dst + 1) hdst_le
  have hb8 : RegsBounded r8 M :=
    hb7.write 4 (i + 1) (le_valBound_of_le_succ k w.length (i + 1) (by omega))
  have hb9 : RegsBounded r9 M := hb8.write 10 (R + 1 + (i + 1)) (by omega)
  have hb10 : RegsBounded r10 M :=
    hb9.write 9 (w.length - (i + 1))
      (le_valBound_of_le_succ k w.length (w.length - (i + 1)) (by omega))
  have s0 : RunBound (compile B) M ⟨fillPC k, regs⟩ ⟨fillPC k + 2, regs⟩ 1 := by
    refine RunBound.step ((compile_get_fill B (j := 0) (by decide)).trans rfl)
      hinv.bounded hconst ?_
    simp [Instr.exec, hinv.r9, hi]
  have s1 : RunBound (compile B) M ⟨fillPC k + 2, regs⟩ ⟨fillPC k + 3, r1⟩ 1 := by
    refine RunBound.step ((compile_get_fill B (j := 2) (by decide)).trans rfl)
      hinv.bounded hconst ?_
    simp only [Instr.exec, r1, hinv.r10, hinv.input i hi, a₀]
  have s2 : RunBound (compile B) M ⟨fillPC k + 3, r1⟩ ⟨fillPC k + 4, r2⟩ 1 :=
    RunBound.step ((compile_get_fill B (j := 3) (by decide)).trans rfl) hb1 hconst rfl
  have s3 : RunBound (compile B) M ⟨fillPC k + 4, r2⟩ ⟨fillPC k + 5, r3⟩ 1 := by
    refine RunBound.step ((compile_get_fill B (j := 4) (by decide)).trans rfl) hb2 hconst ?_
    simp only [Instr.exec, r3, r2, r1, Cslib.URM.Regs.write_read_self,
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (5 : ℕ) ≠ 7)]
  have s4 : RunBound (compile B) M ⟨fillPC k + 5, r3⟩ ⟨fillPC k + 6, r4⟩ 1 := by
    refine RunBound.step ((compile_get_fill B (j := 5) (by decide)).trans rfl) hb3 hconst ?_
    simp only [Instr.exec, r4, r3, r2, r1, Cslib.URM.Regs.write_read_self,
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : 16 + k + a₀.1 ≠ 7),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : 16 + k + a₀.1 ≠ 5), hinv.tail a₀, dst,
      len₀]
  have s5 : RunBound (compile B) M ⟨fillPC k + 6, r4⟩ ⟨fillPC k + 7, r5⟩ 1 := by
    refine RunBound.step ((compile_get_fill B (j := 6) (by decide)).trans rfl) hb4 hconst ?_
    simp only [Instr.exec, r5, r4, r3, r2, r1, Cslib.URM.Regs.write_read_self,
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (4 : ℕ) ≠ 8),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (4 : ℕ) ≠ 7),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (4 : ℕ) ≠ 5), hinv.r4]
  have s6 : RunBound (compile B) M ⟨fillPC k + 7, r5⟩ ⟨fillPC k + 8, r6⟩ 1 := by
    refine RunBound.step ((compile_get_fill B (j := 7) (by decide)).trans rfl) hb5 hconst ?_
    have hd1 : 16 ≤ dst := by simp only [R, regBase] at hdst_ge; omega
    simp only [Instr.exec, r6, r5, r4, r3, r2, r1,
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (8 : ℕ) ≠ dst),
      Cslib.URM.Regs.write_read_self,
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ dst),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 8),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 7),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 5), hinv.r1]
  have s7 : RunBound (compile B) M ⟨fillPC k + 8, r6⟩ ⟨fillPC k + 9, r7⟩ 1 := by
    refine RunBound.step ((compile_get_fill B (j := 8) (by decide)).trans rfl) hb6 hconst ?_
    have hd1 : 16 ≤ dst := by simp only [R, regBase] at hdst_ge; omega
    simp only [Instr.exec, r7, r6, r5, r4, r3,
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (7 : ℕ) ≠ 8),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (7 : ℕ) ≠ dst),
      Cslib.URM.Regs.write_read_self]
  have s8 : RunBound (compile B) M ⟨fillPC k + 9, r7⟩ ⟨fillPC k + 10, r8⟩ 1 := by
    refine RunBound.step ((compile_get_fill B (j := 9) (by decide)).trans rfl) hb7 hconst ?_
    have hd1 : 16 ≤ dst := by simp only [R, regBase] at hdst_ge; omega
    simp only [Instr.exec, r8, r7, r6, r5, r4, r3, r2, r1,
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (4 : ℕ) ≠ 16 + k + a₀.1),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (4 : ℕ) ≠ 8),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (4 : ℕ) ≠ dst),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (4 : ℕ) ≠ 7),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (4 : ℕ) ≠ 5),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 16 + k + a₀.1),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 8),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ dst),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 7),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 5), hinv.r4, hinv.r1]
  have s9 : RunBound (compile B) M ⟨fillPC k + 10, r8⟩ ⟨fillPC k + 11, r9⟩ 1 := by
    refine RunBound.step ((compile_get_fill B (j := 10) (by decide)).trans rfl) hb8 hconst ?_
    have hd1 : 16 ≤ dst := by simp only [R, regBase] at hdst_ge; omega
    simp only [Instr.exec, r9, r8, r7, r6, r5, r4, r3, r2, r1,
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (10 : ℕ) ≠ 4),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (10 : ℕ) ≠ 16 + k + a₀.1),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (10 : ℕ) ≠ 8),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (10 : ℕ) ≠ dst),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (10 : ℕ) ≠ 7),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (10 : ℕ) ≠ 5),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 4),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 16 + k + a₀.1),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 8),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ dst),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 7),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 5), hinv.r10, hinv.r1]
    rfl
  have s10 : RunBound (compile B) M ⟨fillPC k + 11, r9⟩ ⟨fillPC k + 12, r10⟩ 1 := by
    refine RunBound.step ((compile_get_fill B (j := 11) (by decide)).trans rfl) hb9 hconst ?_
    have hd1 : 16 ≤ dst := by simp only [R, regBase] at hdst_ge; omega
    simp only [Instr.exec, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1,
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (9 : ℕ) ≠ 10),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (9 : ℕ) ≠ 4),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (9 : ℕ) ≠ 16 + k + a₀.1),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (9 : ℕ) ≠ 8),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (9 : ℕ) ≠ dst),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (9 : ℕ) ≠ 7),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (9 : ℕ) ≠ 5),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 10),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 4),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 16 + k + a₀.1),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 8),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ dst),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 7),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 5), hinv.r9, hinv.r1]
    rfl
  have s11 : RunBound (compile B) M ⟨fillPC k + 12, r10⟩ ⟨fillPC k, r10⟩ 1 := by
    refine RunBound.step ((compile_get_fill B (j := 12) (by decide)).trans rfl) hb10 hconst ?_
    have hd1 : 16 ≤ dst := by simp only [R, regBase] at hdst_ge; omega
    have hr1_10 : r10.read 1 = 1 := by
      simp only [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
      repeat rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
      exact hinv.r1
    simp [Instr.exec, hr1_10]
  have hrun : RunBound (compile B) M ⟨fillPC k, regs⟩ ⟨fillPC k, r10⟩ 12 :=
    ((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans
      s8).trans s9).trans s10).trans s11
  have hwi : w[i]? = some a₀ := List.getElem?_eq_getElem hi
  have hd1 : 16 + 2 * k + 1 + w.length ≤ dst := hdst_ge
  refine ⟨r10, hrun, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hb10⟩⟩
  · simp only [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
    repeat rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
    exact hinv.r0
  · simp only [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
    repeat rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
    exact hinv.r1
  · simp only [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
    repeat rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
    exact hinv.r2
  · simp only [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
    repeat rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
    exact hinv.r3
  · simp only [r10, r9, r8]
    rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
      Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega), Cslib.URM.Regs.write_read_self]
  · simp only [r10, Cslib.URM.Regs.write_read_self]
  · simp only [r10, r9]
    rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega), Cslib.URM.Regs.write_read_self]
  · intro a
    have ha := a.2
    simp only [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
    repeat rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
    exact hinv.head a
  · intro a
    rw [posListPrefix_succ, hwi]
    by_cases ha : a = a₀
    · subst ha
      simp only [↓reduceIte, List.length_append, List.length_singleton]
      simp only [r10, r9, r8, r7]
      rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
        Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
        Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
        Cslib.URM.Regs.write_read_self]
      simp only [dst, len₀]; omega
    · have hne : some a₀ ≠ some a := fun h => ha (Option.some.inj h).symm
      rw [ite_eq_right hne]
      have hne_val : a.1 ≠ a₀.1 := fun h => ha (Fin.ext h)
      have ha_lt := a.2
      simp only [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
      repeat rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
      exact hinv.tail a
  · intro j hj
    have hj_ne : R + 1 + j ≠ dst := by omega
    have hRdef : R = 16 + 2 * k := rfl
    have ha₀_lt := a₀.2
    simp only [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
    repeat rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
    exact hinv.input j hj
  · intro a t ht
    have hq_ge : 16 + 2 * k + 1 + w.length ≤ qbase k w.length a + t := by
      simp only [qbase, regBase]; omega
    have ha_lt := a.2
    have ha₀_lt := a₀.2
    by_cases ha : a = a₀
    · subst ha
      simp only [posListPrefix_succ, hwi, ↓reduceIte] at ht ⊢
      by_cases ht_eq : t = len₀
      · subst ht_eq
        simp only [r10, r9, r8, r7, r6, r5]
        rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
        change (r4.write dst i).read dst = _
        rw [Cslib.URM.Regs.write_read_self, List.getElem_append_right le_rfl]
        simp
      · have ht_lt : t < len₀ := by
          simp only [List.length_append, List.length_singleton] at ht; omega
        have hne_dst : qbase k w.length a₀ + t ≠ dst := by simp only [dst]; omega
        simp only [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
        repeat rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
        rw [List.getElem_append_left ht_lt]
        exact hinv.queue a₀ t ht_lt
    · have hne : some a₀ ≠ some a := fun h => ha (Option.some.inj h).symm
      simp only [posListPrefix_succ, hwi, hne, ↓reduceIte] at ht ⊢
      have ht_n : t < w.length := ht.trans_le ((posListPrefix_length_le w i a).trans hi.le)
      have hne_dst : qbase k w.length a + t ≠ dst := fun heq =>
        ha (qbase_slot_inj ht_n hlen₀_lt heq).1
      simp only [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
      rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
        Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
        Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
        Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
        Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
        Cslib.URM.Regs.write_read_of_ne _ _ _ _ hne_dst,
        Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
        Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
        Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
        Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
      exact hinv.queue a t ht

/-! #### Phase 2: state-block simulation and epilogues -/

/-- Register and queue invariant at state-block boundaries during Phase 2. -/
structure SimInv (k : ℕ) (w : List (Fin k)) (regs : Cslib.URM.Regs) (hd : Fin k → ℕ) : Prop where
  /-- Register 0 holds `0` until epilogue. -/
  r0 : regs.read 0 = 0
  /-- Register 1 holds constant `1`. -/
  r1 : regs.read 1 = 1
  /-- Register 2 holds `w.length`. -/
  r2 : regs.read 2 = w.length
  /-- Register 3 holds `w.length + 1`. -/
  r3 : regs.read 3 = w.length + 1
  /-- Each popped count is at most the corresponding queue length. -/
  hd_le : ∀ a : Fin k, hd a ≤ (posList w a).length
  /-- `HEAD(a)` points to slot `hd a` of queue `a`. -/
  head : ∀ a : Fin k, regs.read (16 + a.1) = qbase k w.length a + hd a
  /-- `TAIL(a)` points to the end of queue `a`. -/
  tail : ∀ a : Fin k, regs.read (16 + k + a.1) = qbase k w.length a + (posList w a).length
  /-- Queue `a` stores `posList w a`. -/
  queue : ∀ (a : Fin k) (t : ℕ) (ht : t < (posList w a).length),
    regs.read (qbase k w.length a + t) = (posList w a)[t]'ht
  /-- Every register value is bounded by `valBound k w.length`. -/
  bounded : RegsBounded regs (valBound k w.length)

/-- Phase 0 + Phase 1 execution: initializes queues, scans `w`, and enters `statePC k B.start`. -/
theorem run_fill_to_sim (B : DetAuto k m) (w : List (Fin k)) :
    ∃ regs, RunBound (compile B) (valBound k w.length)
      ⟨prepLen k, Cslib.URM.Regs.ofInputs (Input.encode (regBase k) (w.map Fin.val))⟩
      ⟨statePC k B.start, regs⟩ (initLen k + 12 * w.length + 2) ∧
      SimInv k w regs (fun _ => 0) := by
  obtain ⟨regs₀, hinit, hinv₀⟩ := run_initBlock B w
  have hloop : ∀ i ≤ w.length, ∃ regs,
      RunBound (compile B) (valBound k w.length) ⟨fillPC k, regs₀⟩ ⟨fillPC k, regs⟩ (12 * i) ∧
      FillInv k w regs i := by
    intro i hi
    induction i with
    | zero => exact ⟨regs₀, RunBound.refl _ _ _, hinv₀⟩
    | succ i ih =>
      obtain ⟨rg, hrun, hinv⟩ := ih (by omega)
      obtain ⟨rg', hround, hinv'⟩ := run_fill_round B w (by omega) hinv
      refine ⟨rg', ?_, hinv'⟩
      have := hrun.trans hround
      rwa [show 12 * i + 12 = 12 * (i + 1) by omega] at this
  obtain ⟨regs, hfill, hinv⟩ := hloop w.length le_rfl
  have hconst := constBounded_compile B w.length
  have hexit0 : RunBound (compile B) (valBound k w.length)
      ⟨fillPC k, regs⟩ ⟨fillPC k + 1, regs⟩ 1 := by
    refine RunBound.step ((compile_get_fill B (j := 0) (by decide)).trans rfl)
      hinv.bounded hconst ?_
    simp [Instr.exec, hinv.r9]
  have hexit1 : RunBound (compile B) (valBound k w.length) ⟨fillPC k + 1, regs⟩
      ⟨statePC k B.start, regs⟩ 1 := by
    refine RunBound.step ((compile_get_fill B (j := 1) (by decide)).trans rfl)
      hinv.bounded hconst ?_
    simp [Instr.exec, hinv.r1]
  refine ⟨regs, ?_, ⟨hinv.r0, hinv.r1, hinv.r2, hinv.r3, fun _ => Nat.zero_le _,
    fun a => by simpa using hinv.head a,
    fun a => by rw [posList_eq_posListPrefix]; exact hinv.tail a,
    fun a t ht => by
      have ht' : t < (posListPrefix w w.length a).length := by rwa [← posList_eq_posListPrefix]
      simpa [posList_eq_posListPrefix] using hinv.queue a t ht',
    hinv.bounded⟩⟩
  have htot := (hinit.trans hfill).trans (hexit0.trans hexit1)
  rwa [show initLen k + 12 * w.length + (1 + 1) = initLen k + 12 * w.length + 2 by omega] at htot

private def CheckInv (B : DetAuto k m) (q : Fin m) (w : List (Fin k)) (hd : Fin k → ℕ)
    (j bestPos bestA : ℕ) : Prop :=
  (bestA = k ∧ bestPos = w.length + 1 ∧
    ∀ a : Fin k, a.1 < j → B.tau q a = false → (posList w a).length ≤ hd a) ∨
  (∃ (a₀ : Fin k) (hlt : hd a₀ < (posList w a₀).length),
    a₀.1 < j ∧ bestA = a₀.1 ∧ B.tau q a₀ = false ∧
    bestPos = (posList w a₀)[hd a₀]'hlt ∧
    ∀ a : Fin k, a.1 < j → B.tau q a = false → (ha : hd a < (posList w a).length) →
      bestPos ≤ (posList w a)[hd a]'ha)

private theorem SimInv.write_scratch {k : ℕ} {w : List (Fin k)} {regs : Cslib.URM.Regs}
    {hd : Fin k → ℕ} (h : SimInv k w regs hd) {d v : ℕ} (hd1 : 5 ≤ d) (hd2 : d ≤ 9)
    (hv : v ≤ valBound k w.length) : SimInv k w (regs.write d v) hd := by
  refine ⟨?_, ?_, ?_, ?_, h.hd_le, ?_, ?_, ?_, h.bounded.write d v hv⟩
  · rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]; exact h.r0
  · rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]; exact h.r1
  · rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]; exact h.r2
  · rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]; exact h.r3
  · intro a; rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]; exact h.head a
  · intro a; rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]; exact h.tail a
  · intro a t ht
    have hge : 16 ≤ qbase k w.length a + t := by simp [qbase, regBase]; omega
    rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
    exact h.queue a t ht

private theorem run_checkBlock (B : DetAuto k m) (q : Fin m) (w : List (Fin k))
    {regs : Cslib.URM.Regs} {hd : Fin k → ℕ} (a : Fin k)
    (hsim : SimInv k w regs hd)
    (hchk : CheckInv B q w hd a.1 (regs.read 5) (regs.read 6)) :
    ∃ regs' t, t ≤ 7 ∧
      RunBound (compile B) (valBound k w.length)
        ⟨statePC k q + 2 + 9 * a.1, regs⟩ ⟨statePC k q + 2 + 9 * (a.1 + 1), regs'⟩ t ∧
      SimInv k w regs' hd ∧
      CheckInv B q w hd (a.1 + 1) (regs'.read 5) (regs'.read 6) := by
  let M := valBound k w.length
  have hconst := constBounded_compile B w.length
  have hnext : statePC k q + 2 + 9 * a.1 + 9 = statePC k q + 2 + 9 * (a.1 + 1) := by omega
  cases htau : B.tau q a with
  | true =>
    have hs : RunBound (compile B) M ⟨statePC k q + 2 + 9 * a.1, regs⟩
        ⟨statePC k q + 2 + 9 * (a.1 + 1), regs⟩ 1 := by
      refine RunBound.step ((compile_get_check B q a (j := 0) (by omega)).trans
        (by simp [checkBlock, htau]; rfl)) hsim.bounded hconst ?_
      simp [Instr.exec, hsim.r1, hnext]
    refine ⟨regs, 1, by omega, hs, hsim, ?_⟩
    rcases hchk with ⟨ha6, hp5, hall⟩ | ⟨a₀, hlt₀, ha₀_lt, ha6, htau₀, hp5, hmin⟩
    · refine Or.inl ⟨ha6, hp5, fun b hb htb => ?_⟩
      by_cases hba : b.1 = a.1
      · have : b = a := Fin.ext hba; subst this; rw [htau] at htb; cases htb
      · exact hall b (by omega) htb
    · refine Or.inr ⟨a₀, hlt₀, by omega, ha6, htau₀, hp5, fun b hb htb hblt => ?_⟩
      by_cases hba : b.1 = a.1
      · have : b = a := Fin.ext hba; subst this; rw [htau] at htb; cases htb
      · exact hmin b (by omega) htb hblt
  | false =>
    set diff := (posList w a).length - hd a
    have hdiff_le : diff ≤ M :=
      le_valBound_of_le_succ k w.length diff (by have := posList_length_le w a; omega)
    let r1 := regs.write 9 diff
    have hsim1 : SimInv k w r1 hd := hsim.write_scratch (by omega) (by omega) hdiff_le
    have hs0 : RunBound (compile B) M ⟨statePC k q + 2 + 9 * a.1, regs⟩
        ⟨statePC k q + 2 + 9 * a.1 + 1, r1⟩ 1 := by
      refine RunBound.step ((compile_get_check B q a (j := 0) (by omega)).trans
        (by simp [checkBlock, htau]; rfl)) hsim.bounded hconst ?_
      simp only [Instr.exec, r1, hsim.tail a, hsim.head a, diff]
      congr 1; congr 1; omega
    by_cases hne : hd a < (posList w a).length
    · have hpos : 0 < diff := by omega
      have hs1 : RunBound (compile B) M ⟨statePC k q + 2 + 9 * a.1 + 1, r1⟩
          ⟨statePC k q + 2 + 9 * a.1 + 3, r1⟩ 1 := by
        refine RunBound.step ((compile_get_check B q a (j := 1) (by omega)).trans
          (by simp [checkBlock, htau]; rfl)) hsim1.bounded hconst ?_
        simp [Instr.exec, r1, hpos]
      set cand := (posList w a)[hd a]'hne
      have hcand_lt : cand < w.length := posList_lt_length w a hne
      have hcand_le : cand ≤ M := le_valBound_of_le_succ k w.length cand (by omega)
      let r2 := r1.write 7 cand
      have hsim2 : SimInv k w r2 hd := hsim1.write_scratch (by omega) (by omega) hcand_le
      have hs3 : RunBound (compile B) M ⟨statePC k q + 2 + 9 * a.1 + 3, r1⟩
          ⟨statePC k q + 2 + 9 * a.1 + 4, r2⟩ 1 := by
        refine RunBound.step ((compile_get_check B q a (j := 3) (by omega)).trans
          (by simp [checkBlock, htau]; rfl)) hsim1.bounded hconst ?_
        simp only [Instr.exec, r2, hsim1.head a, hsim1.queue a (hd a) hne, cand]
      set bp := regs.read 5
      have hr2_5 : r2.read 5 = bp := by
        simp only [r2, r1, bp]
        rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
      have hr2_6 : r2.read 6 = regs.read 6 := by
        simp only [r2, r1]
        rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega),
          Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
      have hbp_le : bp ≤ M := hsim.bounded 5
      let r3 := r2.write 8 (bp - cand)
      have hsim3 : SimInv k w r3 hd := hsim2.write_scratch (by omega) (by omega) (by omega)
      have hs4 : RunBound (compile B) M ⟨statePC k q + 2 + 9 * a.1 + 4, r2⟩
          ⟨statePC k q + 2 + 9 * a.1 + 5, r3⟩ 1 := by
        refine RunBound.step ((compile_get_check B q a (j := 4) (by omega)).trans
          (by simp [checkBlock, htau]; rfl)) hsim2.bounded hconst ?_
        simp only [Instr.exec, r3, hr2_5, r2, Cslib.URM.Regs.write_read_self]
      by_cases hlt_bp : cand < bp
      · have hs5 : RunBound (compile B) M ⟨statePC k q + 2 + 9 * a.1 + 5, r3⟩
            ⟨statePC k q + 2 + 9 * a.1 + 7, r3⟩ 1 := by
          refine RunBound.step ((compile_get_check B q a (j := 5) (by omega)).trans
            (by simp [checkBlock, htau]; rfl)) hsim3.bounded hconst ?_
          have hsub : 0 < bp - cand := by omega
          simp [Instr.exec, r3, hsub]
        let r4 := r3.write 5 cand
        have hsim4 : SimInv k w r4 hd := hsim3.write_scratch (by omega) (by omega) hcand_le
        have hs7 : RunBound (compile B) M ⟨statePC k q + 2 + 9 * a.1 + 7, r3⟩
            ⟨statePC k q + 2 + 9 * a.1 + 8, r4⟩ 1 := by
          refine RunBound.step ((compile_get_check B q a (j := 7) (by omega)).trans
            (by simp [checkBlock, htau]; rfl)) hsim3.bounded hconst ?_
          simp only [Instr.exec, r4, r3, hsim3.r0, Nat.add_zero,
            Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (7 : ℕ) ≠ 8), r2,
            Cslib.URM.Regs.write_read_self]
        let r5 := r4.write 6 a.1
        have ha_le_M : a.1 ≤ M := by
          have ha2 := a.2; have hk2 := k_le_valBound k w.length; omega
        have hsim5 : SimInv k w r5 hd := hsim4.write_scratch (by omega) (by omega) ha_le_M
        have hs8 : RunBound (compile B) M ⟨statePC k q + 2 + 9 * a.1 + 8, r4⟩
            ⟨statePC k q + 2 + 9 * (a.1 + 1), r5⟩ 1 := by
          refine RunBound.step ((compile_get_check B q a (j := 8) (by omega)).trans
            (by simp [checkBlock, htau]; rfl)) hsim4.bounded hconst ?_
          simp only [Instr.exec, r5]
          exact congrArg (State.mk · _) (by omega)
        refine ⟨r5, 7, le_rfl,
          (((((hs0.trans hs1).trans hs3).trans hs4).trans hs5).trans hs7).trans hs8, hsim5, ?_⟩
        have hr5_5 : r5.read 5 = cand := by
          simp only [r5, r4]
          rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega), Cslib.URM.Regs.write_read_self]
        have hr5_6 : r5.read 6 = a.1 := by simp [r5]
        refine Or.inr ⟨a, hne, Nat.lt_succ_self a.1, hr5_6, htau, hr5_5, fun b hb htb hblt => ?_⟩
        rw [hr5_5]
        by_cases hba : b.1 = a.1
        · have : b = a := Fin.ext hba; subst this; exact le_rfl
        · rcases hchk with ⟨_, _, hall⟩ | ⟨_, _, _, _, _, _, hmin⟩
          · exact absurd (hall b (by omega) htb) (by omega)
          · exact le_trans hlt_bp.le (hmin b (by omega) htb hblt)
      · have hs5 : RunBound (compile B) M ⟨statePC k q + 2 + 9 * a.1 + 5, r3⟩
            ⟨statePC k q + 2 + 9 * a.1 + 6, r3⟩ 1 := by
          refine RunBound.step ((compile_get_check B q a (j := 5) (by omega)).trans
            (by simp [checkBlock, htau]; rfl)) hsim3.bounded hconst ?_
          have hsub : bp - cand = 0 := by omega
          simp [Instr.exec, r3, hsub]
        have hs6 : RunBound (compile B) M ⟨statePC k q + 2 + 9 * a.1 + 6, r3⟩
            ⟨statePC k q + 2 + 9 * (a.1 + 1), r3⟩ 1 := by
          refine RunBound.step ((compile_get_check B q a (j := 6) (by omega)).trans
            (by simp [checkBlock, htau]; rfl)) hsim3.bounded hconst ?_
          simp [Instr.exec, hsim3.r1, hnext]
        refine ⟨r3, 6, by omega,
          ((((hs0.trans hs1).trans hs3).trans hs4).trans hs5).trans hs6, hsim3, ?_⟩
        have hr3_5 : r3.read 5 = bp := by
          rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega), hr2_5]
        have hr3_6 : r3.read 6 = regs.read 6 := by
          rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega), hr2_6]
        rcases hchk with ⟨_, hp5, _⟩ | ⟨a₀, hlt₀, ha₀_lt, ha6, htau₀, hp5, hmin⟩
        · exfalso; omega
        · refine Or.inr ⟨a₀, hlt₀, by omega, hr3_6.trans ha6, htau₀, hr3_5.trans hp5,
            fun b hb htb hblt => ?_⟩
          rw [hr3_5]
          by_cases hba : b.1 = a.1
          · have : b = a := Fin.ext hba; subst this; omega
          · exact hmin b (by omega) htb hblt
    · have hdiff0 : diff = 0 := by omega
      have hs1 : RunBound (compile B) M ⟨statePC k q + 2 + 9 * a.1 + 1, r1⟩
          ⟨statePC k q + 2 + 9 * a.1 + 2, r1⟩ 1 := by
        refine RunBound.step ((compile_get_check B q a (j := 1) (by omega)).trans
          (by simp [checkBlock, htau]; rfl)) hsim1.bounded hconst ?_
        simp [Instr.exec, r1, hdiff0]
      have hs2 : RunBound (compile B) M ⟨statePC k q + 2 + 9 * a.1 + 2, r1⟩
          ⟨statePC k q + 2 + 9 * (a.1 + 1), r1⟩ 1 := by
        refine RunBound.step ((compile_get_check B q a (j := 2) (by omega)).trans
          (by simp [checkBlock, htau]; rfl)) hsim1.bounded hconst ?_
        simp [Instr.exec, hsim1.r1, hnext]
      refine ⟨r1, 3, by omega, (hs0.trans hs1).trans hs2, hsim1, ?_⟩
      have hr1_5 : r1.read 5 = regs.read 5 :=
        Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)
      have hr1_6 : r1.read 6 = regs.read 6 :=
        Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)
      rw [hr1_5, hr1_6]
      rcases hchk with ⟨ha6, hp5, hall⟩ | ⟨a₀, hlt₀, ha₀_lt, ha6, htau₀, hp5, hmin⟩
      · refine Or.inl ⟨ha6, hp5, fun b hb htb => ?_⟩
        by_cases hba : b.1 = a.1
        · have : b = a := Fin.ext hba; subst this; omega
        · exact hall b (by omega) htb
      · refine Or.inr ⟨a₀, hlt₀, by omega, ha6, htau₀, hp5, fun b hb htb hblt => ?_⟩
        by_cases hba : b.1 = a.1
        · have : b = a := Fin.ext hba; subst this; omega
        · exact hmin b (by omega) htb hblt

private theorem run_disp_skip (B : DetAuto k m) (q : Fin m) (w : List (Fin k))
    {regs : Cslib.URM.Regs} {hd : Fin k → ℕ} {j r : ℕ} (hjr : j + r ≤ k)
    (hsim : SimInv k w regs hd) (hr6 : regs.read 6 = r) :
    ∃ regs', RunBound (compile B) (valBound k w.length)
      ⟨statePC k q + 2 + 9 * k + 4 * j, regs⟩
      ⟨statePC k q + 2 + 9 * k + 4 * (j + r), regs'⟩ (2 * r) ∧
      SimInv k w regs' hd ∧ regs'.read 6 = 0 := by
  have hconst := constBounded_compile B w.length
  induction r generalizing j regs with
  | zero => exact ⟨regs, RunBound.refl _ _ _, hsim, hr6⟩
  | succ r ih =>
    set a : Fin k := ⟨j, by omega⟩
    have hs0 : RunBound (compile B) (valBound k w.length)
        ⟨statePC k q + 2 + 9 * k + 4 * j, regs⟩
        ⟨statePC k q + 2 + 9 * k + 4 * j + 3, regs⟩ 1 := by
      refine RunBound.step ((compile_get_disp B q a (j := 0) (by omega)).trans rfl)
        hsim.bounded hconst ?_
      simp [Instr.exec, hr6, a]
    let rg1 := regs.write 6 r
    have hsim1 : SimInv k w rg1 hd :=
      hsim.write_scratch (by omega) (by omega) (by have := k_le_valBound k w.length; omega)
    have hs3 : RunBound (compile B) (valBound k w.length)
        ⟨statePC k q + 2 + 9 * k + 4 * j + 3, regs⟩
        ⟨statePC k q + 2 + 9 * k + 4 * (j + 1), rg1⟩ 1 := by
      refine RunBound.step ((compile_get_disp B q a (j := 3) (by omega)).trans rfl)
        hsim.bounded hconst ?_
      simp only [Instr.exec, rg1, hr6, hsim.r1, Nat.add_sub_cancel]
      congr 1
    obtain ⟨regs', hrest, hsim', hr6'⟩ := ih (j := j + 1) (by omega) hsim1 (by simp [rg1])
    refine ⟨regs', ?_, hsim', hr6'⟩
    have htot := (hs0.trans hs3).trans hrest
    have hpc : statePC k q + 2 + 9 * k + 4 * (j + 1 + r) =
        statePC k q + 2 + 9 * k + 4 * (j + (r + 1)) := by omega
    rw [hpc, show 1 + 1 + 2 * r = 2 * (r + 1) by omega] at htot
    exact htot

/-- Execution of one complete `stateBlock q` in at most `9 * k + 5` RAM steps. -/
theorem run_stateBlock (B : DetAuto k m) (q : Fin m) (w : List (Fin k))
    {regs : Cslib.URM.Regs} {hd : Fin k → ℕ} (hsim : SimInv k w regs hd) :
    ((∀ a : Fin k, B.tau q a = false → (posList w a).length ≤ hd a) ∧
      ∃ regs' t, t ≤ 9 * k + 5 ∧
        RunBound (compile B) (valBound k w.length)
          ⟨statePC k q, regs⟩ ⟨endTarget B q, regs'⟩ t ∧
        SimInv k w regs' hd) ∨
    (∃ (a₀ : Fin k) (hlt : hd a₀ < (posList w a₀).length),
      B.tau q a₀ = false ∧
      (∀ a : Fin k, B.tau q a = false → (ha : hd a < (posList w a).length) →
        (posList w a₀)[hd a₀]'hlt ≤ (posList w a)[hd a]'ha) ∧
      ∃ regs' t, t ≤ 9 * k + 5 ∧
        RunBound (compile B) (valBound k w.length)
          ⟨statePC k q, regs⟩ ⟨letterTarget B q a₀, regs'⟩ t ∧
        SimInv k w regs' (Function.update hd a₀ (hd a₀ + 1))) := by
  let M := valBound k w.length
  have hconst := constBounded_compile B w.length
  let r1 := regs.write 5 (w.length + 1)
  have hsim1 : SimInv k w r1 hd :=
    hsim.write_scratch (by omega) (by omega)
      (le_valBound_of_le_succ k w.length (w.length + 1) le_rfl)
  have hs0 : RunBound (compile B) M ⟨statePC k q, regs⟩ ⟨statePC k q + 1, r1⟩ 1 := by
    refine RunBound.step ((compile_get_state B q (j := 0) (by simp [blockLen])).trans rfl)
      hsim.bounded hconst ?_
    simp [Instr.exec, r1, hsim.r3, hsim.r0]
  let r2 := r1.write 6 k
  have hsim2 : SimInv k w r2 hd :=
    hsim1.write_scratch (by omega) (by omega) (k_le_valBound k w.length)
  have hs1 : RunBound (compile B) M ⟨statePC k q + 1, r1⟩ ⟨statePC k q + 2, r2⟩ 1 := by
    refine RunBound.step ((compile_get_state B q (j := 1) (by simp [blockLen])).trans rfl)
      hsim1.bounded hconst ?_
    simp [Instr.exec, r2]
  have hchkLoop : ∀ j ≤ k, ∃ regs' t, t ≤ 7 * j ∧
      RunBound (compile B) M ⟨statePC k q + 2, r2⟩ ⟨statePC k q + 2 + 9 * j, regs'⟩ t ∧
      SimInv k w regs' hd ∧ CheckInv B q w hd j (regs'.read 5) (regs'.read 6) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨r2, 0, le_rfl, RunBound.refl _ _ _, hsim2,
        Or.inl ⟨Cslib.URM.Regs.write_read_self _ _ _, ?_,
          fun b hb => absurd hb (Nat.not_lt_zero _)⟩⟩
      simp only [r2, r1]
      rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega), Cslib.URM.Regs.write_read_self]
    | succ j ih =>
      obtain ⟨rg, t1, ht1, hrun1, hsim_j, hchk_j⟩ := ih (by omega)
      obtain ⟨rg', t2, ht2, hrun2, hsim', hchk'⟩ :=
        run_checkBlock B q w ⟨j, by omega⟩ hsim_j hchk_j
      exact ⟨rg', t1 + t2, by omega, hrun1.trans hrun2, hsim', hchk'⟩
  obtain ⟨r3, tc, htc, hrun_c, hsim3, hchk⟩ := hchkLoop k le_rfl
  rcases hchk with ⟨hr6, _, hall⟩ | ⟨a₀, hlt₀, _, hr6, htau₀, hp5, hmin⟩
  · obtain ⟨r4, hdisp, hsim4, _⟩ := run_disp_skip B q w (j := 0) (r := k) (by omega) hsim3 hr6
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hdisp
    have hjp : RunBound (compile B) M ⟨statePC k q + 2 + 9 * k + 4 * k, r4⟩
        ⟨endTarget B q, r4⟩ 1 := by
      refine RunBound.step (compile_get_endJump B q) hsim4.bounded hconst ?_
      simp [Instr.exec, hsim4.r1]
    refine Or.inl ⟨fun a hta => hall a a.2 hta, r4, 1 + 1 + tc + 2 * k + 1, by omega,
      (((hs0.trans hs1).trans hrun_c).trans hdisp).trans hjp, hsim4⟩
  · obtain ⟨r4, hdisp, hsim4, hr4_6⟩ :=
      run_disp_skip B q w (j := 0) (r := a₀.1) (by have := a₀.2; omega) hsim3 hr6
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hdisp
    have hj0 : RunBound (compile B) M ⟨statePC k q + 2 + 9 * k + 4 * a₀.1, r4⟩
        ⟨statePC k q + 2 + 9 * k + 4 * a₀.1 + 1, r4⟩ 1 := by
      refine RunBound.step ((compile_get_disp B q a₀ (j := 0) (by omega)).trans rfl)
        hsim4.bounded hconst ?_
      simp [Instr.exec, hr4_6]
    have hnew_le : qbase k w.length a₀ + (hd a₀ + 1) ≤ M := by
      have hlen := posList_length_le w a₀
      have ha₀ := a₀.2
      have hmul : (a₀.1 + 1) * w.length ≤ k * w.length := Nat.mul_le_mul_right _ ha₀
      rw [Nat.add_mul, Nat.one_mul] at hmul
      simp only [qbase, M, valBound]
      rw [Nat.add_mul, Nat.one_mul]; omega
    let r5 := r4.write (16 + a₀.1) (qbase k w.length a₀ + (hd a₀ + 1))
    have hsim5 : SimInv k w r5 (Function.update hd a₀ (hd a₀ + 1)) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsim4.bounded.write _ _ hnew_le⟩
      · rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]; exact hsim4.r0
      · rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]; exact hsim4.r1
      · rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]; exact hsim4.r2
      · rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]; exact hsim4.r3
      · intro a
        by_cases ha : a = a₀
        · subst ha; simp only [Function.update_self]; omega
        · rw [Function.update_of_ne ha]; exact hsim4.hd_le a
      · intro a
        by_cases ha : a = a₀
        · subst ha; simp [r5]
        · have hne : 16 + a.1 ≠ 16 + a₀.1 := fun h => ha (Fin.ext (by omega))
          rw [Function.update_of_ne ha, Cslib.URM.Regs.write_read_of_ne _ _ _ _ hne]
          exact hsim4.head a
      · intro a
        have ha₀ := a₀.2
        rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
        exact hsim4.tail a
      · intro a t ht
        have ha₀ := a₀.2
        have hge : regBase k + 1 ≤ qbase k w.length a + t := by simp [qbase]; omega
        have hlt_r : 16 + a₀.1 < regBase k := by simp [regBase]; omega
        rw [Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega)]
        exact hsim4.queue a t ht
    have hj1 : RunBound (compile B) M ⟨statePC k q + 2 + 9 * k + 4 * a₀.1 + 1, r4⟩
        ⟨statePC k q + 2 + 9 * k + 4 * a₀.1 + 2, r5⟩ 1 := by
      refine RunBound.step ((compile_get_disp B q a₀ (j := 1) (by omega)).trans rfl)
        hsim4.bounded hconst ?_
      simp only [Instr.exec, r5, hsim4.head a₀, hsim4.r1]
      rfl
    have hj2 : RunBound (compile B) M ⟨statePC k q + 2 + 9 * k + 4 * a₀.1 + 2, r5⟩
        ⟨letterTarget B q a₀, r5⟩ 1 := by
      refine RunBound.step ((compile_get_disp B q a₀ (j := 2) (by omega)).trans rfl)
        hsim5.bounded hconst ?_
      simp [Instr.exec, hsim5.r1]
    have ha₀_le : a₀.1 ≤ k := a₀.2.le
    refine Or.inr ⟨a₀, hlt₀, htau₀, fun a hta ha => hp5 ▸ hmin a a.2 hta ha,
      r5, 1 + 1 + tc + 2 * a₀.1 + 1 + 1 + 1, by omega,
      (((((hs0.trans hs1).trans hrun_c).trans hdisp).trans hj0).trans hj1).trans hj2, hsim5⟩

/-- Accepting epilogue halts in 2 steps with output `1`. -/
theorem run_accept_epilogue (B : DetAuto k m) (w : List (Fin k))
    {regs : Cslib.URM.Regs} {hd : Fin k → ℕ} (hsim : SimInv k w regs hd) :
    ∃ s_end, RunBound (compile B) (valBound k w.length) ⟨accPC k m, regs⟩ s_end 2 ∧
      s_end.isHalted (compile B) ∧ s_end.regs.output = 1 := by
  have hconst := constBounded_compile B w.length
  let r1 := regs.write 0 1
  have hbd1 : RegsBounded r1 (valBound k w.length) :=
    hsim.bounded.write 0 1 (le_valBound_of_le_succ k w.length 1 (by omega))
  have hs0 : RunBound (compile B) (valBound k w.length) ⟨accPC k m, regs⟩ ⟨accPC k m + 1, r1⟩ 1 :=
    RunBound.step ((compile_get_epilogue B (j := 0)).trans rfl) hsim.bounded hconst rfl
  have hs1 : RunBound (compile B) (valBound k w.length) ⟨accPC k m + 1, r1⟩
      ⟨haltPC k m, r1⟩ 1 := by
    refine RunBound.step ((compile_get_epilogue B (j := 1)).trans rfl) hbd1 hconst ?_
    simp [Instr.exec, r1, Cslib.URM.Regs.write_read_of_ne _ _ _ _ (by omega : (1 : ℕ) ≠ 0), hsim.r1]
  refine ⟨⟨haltPC k m, r1⟩, hs0.trans hs1, by rw [State.isHalted_iff, length_compile], ?_⟩
  change r1.read 0 = 1
  simp [r1]

/-- Rejecting epilogue halts in 1 step with output `0`. -/
theorem run_reject_epilogue (B : DetAuto k m) (w : List (Fin k))
    {regs : Cslib.URM.Regs} {hd : Fin k → ℕ} (hsim : SimInv k w regs hd) :
    ∃ s_end, RunBound (compile B) (valBound k w.length) ⟨rejPC k m, regs⟩ s_end 1 ∧
      s_end.isHalted (compile B) ∧ s_end.regs.output = 0 := by
  have hconst := constBounded_compile B w.length
  let r1 := regs.write 0 0
  have hs0 : RunBound (compile B) (valBound k w.length) ⟨rejPC k m, regs⟩ ⟨haltPC k m, r1⟩ 1 := by
    refine RunBound.step ((compile_get_epilogue B (j := 2)).trans rfl)
      hsim.bounded hconst ?_
    simp [Instr.exec, r1, rejPC, haltPC]
  refine ⟨⟨haltPC k m, r1⟩, hs0, by rw [State.isHalted_iff, length_compile], ?_⟩
  change r1.read 0 = 0
  simp [r1]

end DetAuto

end Papers.arxiv_2409_06975

end
