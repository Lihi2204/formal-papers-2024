module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MIT Hardness Group, Erik D. Demaine, Lilly
   Hall, Hayashi Layers, Ricardo Ruiz, Naveen Venkat, "You Can't Solve These Super Mario Bros.
   Levels: Undecidable Mario Games", arXiv:2405.10546, https://arxiv.org/abs/2405.10546, DOI:
   https://doi.org/10.1016/j.tcs.2025.115549. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10546.GadgetReductions

/-!
# `Inc-JZDec` Compilation & Completeness (Theorem 2.2, Part 1)

Defines the computable compilation `compileCounterToIncJZDec` from `CounterProblem` to
`ReachProblem ℕ IncJZDecLoc`, basic structural lemmas on the gadget array and state vector, and
the completeness theorem `compileCounterToIncJZDec_complete`.
-/

public section

namespace Papers.arxiv_2405_10546

section IncJZDecCompleteness

/-- Goal vertex in the `Inc-JZDec` compilation. -/
abbrev jzdGoal : ℕ := 0
/-- Dead-end sink vertex in the `Inc-JZDec` compilation. -/
abbrev jzdTrap : ℕ := 1
/-- Bus vertex 0 in the `Inc-JZDec` compilation. -/
abbrev jzdDec0 : ℕ := 2
/-- Bus vertex 1 in the `Inc-JZDec` compilation. -/
abbrev jzdDec1 : ℕ := 3
/-- Shared non-zero decrement bus vertex in the `Inc-JZDec` compilation. -/
abbrev jzdNZ : ℕ := 4
/-- Unused sink vertex for disabled gadget ports in `Inc-JZDec`. -/
abbrev jzdUnused : ℕ := 5

/-- Definitional equation for `jzdGoal`. -/
theorem jzdGoal_eq : jzdGoal = 0 := rfl
/-- Definitional equation for `jzdTrap`. -/
theorem jzdTrap_eq : jzdTrap = 1 := rfl
/-- Definitional equation for `jzdDec0`. -/
theorem jzdDec0_eq : jzdDec0 = 2 := rfl
/-- Definitional equation for `jzdDec1`. -/
theorem jzdDec1_eq : jzdDec1 = 3 := rfl
/-- Definitional equation for `jzdNZ`. -/
theorem jzdNZ_eq : jzdNZ = 4 := rfl
/-- Definitional equation for `jzdUnused`. -/
theorem jzdUnused_eq : jzdUnused = 5 := rfl

/-- Entry vertex assigned to instruction `pc` in the `Inc-JZDec` compilation (`jzdGoal` at `halt`,
`jzdTrap` out of bounds, else `10 + 10 * pc`). -/
@[expose] def jzdEntry (instrs : List CounterInstr) (pc : ℕ) : ℕ :=
  match instrs[pc]? with
  | some .halt => jzdGoal
  | some _ => 10 + 10 * pc
  | none => jzdTrap

/-- Definitional equation for `jzdEntry`. -/
theorem jzdEntry_eq (instrs : List CounterInstr) (pc : ℕ) :
    jzdEntry instrs pc =
      match instrs[pc]? with
      | some .halt => jzdGoal
      | some _ => 10 + 10 * pc
      | none => jzdTrap := rfl

/-- Counter gadget for register `c < N` in `Inc-JZDec`. -/
@[expose] def mkCounterJZD (M initVal c : ℕ) : GadgetInst ℕ IncJZDecLoc where
  init := initVal
  port
    | .incIn => 10 + 10 * M + 2 * c
    | .incOut => jzdDec0
    | .jzDecIn => 10 + 10 * M + 2 * c + 1
    | .jzDecOutZero => jzdDec1
    | .jzDecOutNZ => jzdNZ

/-- Definitional equation for `mkCounterJZD`. -/
theorem mkCounterJZD_eq (M initVal c : ℕ) :
    mkCounterJZD M initVal c =
      ⟨initVal, fun
        | .incIn => 10 + 10 * M + 2 * c
        | .incOut => jzdDec0
        | .jzDecIn => 10 + 10 * M + 2 * c + 1
        | .jzDecOutZero => jzdDec1
        | .jzDecOutNZ => jzdNZ⟩ := rfl

/-- Entry vertex of instruction gadget `F_i` in `Inc-JZDec`. -/
@[expose] def jzdFIn : CounterInstr → ℕ → ℕ
  | .halt, _ => jzdTrap
  | _, base => base

/-- Definitional equation for `jzdFIn`. -/
theorem jzdFIn_eq (ins : CounterInstr) (base : ℕ) :
    jzdFIn ins base = match ins with
      | .halt => jzdTrap
      | _ => base := by
  cases ins <;> rfl

/-- Exit vertex of `F_i.incOut` in `Inc-JZDec`, routing to counter `c`. -/
@[expose] def jzdFOut (N M : ℕ) : CounterInstr → ℕ
  | .inc c => if c < N then 10 + 10 * M + 2 * c else jzdDec0
  | .dec c => if c < N then 10 + 10 * M + 2 * c + 1 else jzdDec1
  | .jz c _ => if c < N then 10 + 10 * M + 2 * c + 1 else jzdDec1
  | .halt => jzdTrap

/-- Definitional equation for `jzdFOut`. -/
theorem jzdFOut_eq (N M : ℕ) (ins : CounterInstr) :
    jzdFOut N M ins = match ins with
      | .inc c => if c < N then 10 + 10 * M + 2 * c else jzdDec0
      | .dec c => if c < N then 10 + 10 * M + 2 * c + 1 else jzdDec1
      | .jz c _ => if c < N then 10 + 10 * M + 2 * c + 1 else jzdDec1
      | .halt => jzdTrap := by
  cases ins <;> rfl

/-- Non-zero decrement exit vertex of `F_i` in `Inc-JZDec`. -/
@[expose] def jzdFJZNZ (i : ℕ) : CounterInstr → ℕ
  | .inc _ => 10 + 10 * i + 2
  | .dec _ => 10 + 10 * i + 3
  | .jz _ _ => 10 + 10 * i + 3
  | .halt => jzdTrap

/-- Definitional equation for `jzdFJZNZ`. -/
theorem jzdFJZNZ_eq (i : ℕ) (ins : CounterInstr) :
    jzdFJZNZ i ins = match ins with
      | .inc _ => 10 + 10 * i + 2
      | .dec _ => 10 + 10 * i + 3
      | .jz _ _ => 10 + 10 * i + 3
      | .halt => jzdTrap := by
  cases ins <;> rfl

/-- Instruction gadget `F_i` for instruction `i` in `Inc-JZDec`. -/
@[expose] def mkJZD_F (N M i : ℕ) (ins : CounterInstr) : GadgetInst ℕ IncJZDecLoc where
  init := 0
  port
    | .incIn => jzdFIn ins (10 + 10 * i)
    | .incOut => jzdFOut N M ins
    | .jzDecIn => 10 + 10 * i + 1
    | .jzDecOutZero => jzdTrap
    | .jzDecOutNZ => jzdFJZNZ i ins

/-- Definitional equation for `mkJZD_F`. -/
theorem mkJZD_F_eq (N M i : ℕ) (ins : CounterInstr) :
    mkJZD_F N M i ins =
      ⟨0, fun
        | .incIn => jzdFIn ins (10 + 10 * i)
        | .incOut => jzdFOut N M ins
        | .jzDecIn => 10 + 10 * i + 1
        | .jzDecOutZero => jzdTrap
        | .jzDecOutNZ => jzdFJZNZ i ins⟩ := rfl

/-- Entry vertex of helper gadget `G_i` in `Inc-JZDec`. -/
@[expose] def jzdGIn : CounterInstr → ℕ
  | .inc _ => jzdDec0
  | .jz _ _ => jzdDec0
  | _ => jzdUnused

/-- Definitional equation for `jzdGIn`. -/
theorem jzdGIn_eq (ins : CounterInstr) :
    jzdGIn ins = match ins with
      | .inc _ => jzdDec0
      | .jz _ _ => jzdDec0
      | _ => jzdUnused := by
  cases ins <;> rfl

/-- Exit vertex of `G_i.incOut` in `Inc-JZDec`. -/
@[expose] def jzdGOut (i : ℕ) : CounterInstr → ℕ
  | .inc _ => 10 + 10 * i + 1
  | .jz _ _ => 10 + 10 * i + 4
  | _ => jzdTrap

/-- Definitional equation for `jzdGOut`. -/
theorem jzdGOut_eq (i : ℕ) (ins : CounterInstr) :
    jzdGOut i ins = match ins with
      | .inc _ => 10 + 10 * i + 1
      | .jz _ _ => 10 + 10 * i + 4
      | _ => jzdTrap := by
  cases ins <;> rfl

/-- Helper gadget `G_i` handling `.inc` and `.jz` counter re-entry in `Inc-JZDec`. -/
@[expose] def mkJZD_G (instrs : List CounterInstr) (i : ℕ)
    (ins : CounterInstr) : GadgetInst ℕ IncJZDecLoc where
  init := 0
  port
    | .incIn => jzdGIn ins
    | .incOut => jzdGOut i ins
    | .jzDecIn => 10 + 10 * i + 2
    | .jzDecOutZero => jzdTrap
    | .jzDecOutNZ => jzdEntry instrs (i + 1)

/-- Definitional equation for `mkJZD_G`. -/
theorem mkJZD_G_eq (instrs : List CounterInstr) (i : ℕ) (ins : CounterInstr) :
    mkJZD_G instrs i ins =
      ⟨0, fun
        | .incIn => jzdGIn ins
        | .incOut => jzdGOut i ins
        | .jzDecIn => 10 + 10 * i + 2
        | .jzDecOutZero => jzdTrap
        | .jzDecOutNZ => jzdEntry instrs (i + 1)⟩ := rfl

/-- Entry vertex of helper gadgets `H_i` / `K_i` from `bus` on `.dec`/`.jz` instructions. -/
@[expose] def jzdHKIn (bus : ℕ) : CounterInstr → ℕ
  | .dec _ => bus
  | .jz _ _ => bus
  | _ => jzdUnused

/-- Definitional equation for `jzdHKIn`. -/
theorem jzdHKIn_eq (bus : ℕ) (ins : CounterInstr) :
    jzdHKIn bus ins = match ins with
      | .dec _ => bus
      | .jz _ _ => bus
      | _ => jzdUnused := by
  cases ins <;> rfl

/-- Zero-branch output of `H_i` (`jzDecOutZero`) in `Inc-JZDec`. -/
@[expose] def jzdHJZZero (N M i : ℕ) : CounterInstr → ℕ
  | .dec _ => 10 + 10 * i + 4
  | .jz c _ => if c < N then 10 + 10 * M + 2 * c else jzdTrap
  | _ => jzdTrap

/-- Definitional equation for `jzdHJZZero`. -/
theorem jzdHJZZero_eq (N M i : ℕ) (ins : CounterInstr) :
    jzdHJZZero N M i ins = match ins with
      | .dec _ => 10 + 10 * i + 4
      | .jz c _ => if c < N then 10 + 10 * M + 2 * c else jzdTrap
      | _ => jzdTrap := by
  cases ins <;> rfl

/-- Non-zero decrement output of `H_i` (`jzDecOutNZ`) in `Inc-JZDec`. -/
@[expose] def jzdHJZNZ (instrs : List CounterInstr) (i : ℕ) : CounterInstr → ℕ
  | .dec _ => jzdEntry instrs (i + 1)
  | .jz _ tgt => jzdEntry instrs tgt
  | _ => jzdTrap

/-- Definitional equation for `jzdHJZNZ`. -/
theorem jzdHJZNZ_eq (instrs : List CounterInstr) (i : ℕ) (ins : CounterInstr) :
    jzdHJZNZ instrs i ins = match ins with
      | .dec _ => jzdEntry instrs (i + 1)
      | .jz _ tgt => jzdEntry instrs tgt
      | _ => jzdTrap := by
  cases ins <;> rfl

/-- Helper gadget `H_i` dispatching zero-branch outputs in `Inc-JZDec`. -/
@[expose] def mkJZD_H (instrs : List CounterInstr) (N i : ℕ)
    (ins : CounterInstr) : GadgetInst ℕ IncJZDecLoc where
  init := 0
  port
    | .incIn => jzdHKIn jzdDec1 ins
    | .incOut => 10 + 10 * i + 1
    | .jzDecIn => 10 + 10 * i + 3
    | .jzDecOutZero => jzdHJZZero N instrs.length i ins
    | .jzDecOutNZ => jzdHJZNZ instrs i ins

/-- Definitional equation for `mkJZD_H`. -/
theorem mkJZD_H_eq (instrs : List CounterInstr) (N i : ℕ) (ins : CounterInstr) :
    mkJZD_H instrs N i ins =
      ⟨0, fun
        | .incIn => jzdHKIn jzdDec1 ins
        | .incOut => 10 + 10 * i + 1
        | .jzDecIn => 10 + 10 * i + 3
        | .jzDecOutZero => jzdHJZZero N instrs.length i ins
        | .jzDecOutNZ => jzdHJZNZ instrs i ins⟩ := rfl

/-- Non-zero decrement output of `K_i` (`jzDecOutNZ`) in `Inc-JZDec`. -/
@[expose] def jzdKJZNZ (instrs : List CounterInstr) (i : ℕ) : CounterInstr → ℕ
  | .dec _ => jzdEntry instrs (i + 1)
  | .jz _ _ => 10 + 10 * i + 2
  | _ => jzdTrap

/-- Definitional equation for `jzdKJZNZ`. -/
theorem jzdKJZNZ_eq (instrs : List CounterInstr) (i : ℕ) (ins : CounterInstr) :
    jzdKJZNZ instrs i ins = match ins with
      | .dec _ => jzdEntry instrs (i + 1)
      | .jz _ _ => 10 + 10 * i + 2
      | _ => jzdTrap := by
  cases ins <;> rfl

/-- Helper gadget `K_i` dispatching non-zero counter outputs in `Inc-JZDec`. -/
@[expose] def mkJZD_K (instrs : List CounterInstr) (i : ℕ)
    (ins : CounterInstr) : GadgetInst ℕ IncJZDecLoc where
  init := 0
  port
    | .incIn => jzdHKIn jzdNZ ins
    | .incOut => 10 + 10 * i + 1
    | .jzDecIn => 10 + 10 * i + 4
    | .jzDecOutZero => jzdTrap
    | .jzDecOutNZ => jzdKJZNZ instrs i ins

/-- Definitional equation for `mkJZD_K`. -/
theorem mkJZD_K_eq (instrs : List CounterInstr) (i : ℕ) (ins : CounterInstr) :
    mkJZD_K instrs i ins =
      ⟨0, fun
        | .incIn => jzdHKIn jzdNZ ins
        | .incOut => 10 + 10 * i + 1
        | .jzDecIn => 10 + 10 * i + 4
        | .jzDecOutZero => jzdTrap
        | .jzDecOutNZ => jzdKJZNZ instrs i ins⟩ := rfl

/-- Four-gadget instruction block `(F_i, G_i, H_i, K_i)` in `Inc-JZDec`. -/
@[expose] def mkInstrBlockJZD (instrs : List CounterInstr) (N i : ℕ)
    (ins : CounterInstr) : List (GadgetInst ℕ IncJZDecLoc) :=
  [mkJZD_F N instrs.length i ins, mkJZD_G instrs i ins,
   mkJZD_H instrs N i ins, mkJZD_K instrs i ins]

/-- Compile a `CounterProblem` directly into an equivalent `Inc-JZDec` `ReachProblem`. -/
@[expose] def compileCounterToIncJZDec (P : CounterProblem) : ReachProblem ℕ IncJZDecLoc :=
  let instrs := P.machine.instrs
  let N := P.machine.numCounters
  let M := instrs.length
  let cGads := (List.range N).map fun c => mkCounterJZD M (P.init.getD c 0) c
  let iGads := ((List.range M).map fun i =>
    mkInstrBlockJZD instrs N i (instrs[i]?.getD .halt)).flatten
  { system := { gadgets := cGads ++ iGads, edges := [] }
    start := jzdEntry instrs 0
    goal := jzdGoal }

/-- Definitional equation for `compileCounterToIncJZDec`. -/
theorem compileCounterToIncJZDec_eq (P : CounterProblem) :
    compileCounterToIncJZDec P =
      { system :=
          { gadgets :=
              (List.range P.machine.numCounters).map
                  (fun c => mkCounterJZD P.machine.instrs.length (P.init.getD c 0) c) ++
                ((List.range P.machine.instrs.length).map fun i =>
                  mkInstrBlockJZD P.machine.instrs P.machine.numCounters i
                    (P.machine.instrs[i]?.getD .halt)).flatten
            edges := [] }
        start := jzdEntry P.machine.instrs 0
        goal := jzdGoal } := rfl

theorem mkInstrBlockJZD_length (instrs : List CounterInstr) (N i : ℕ)
    (ins : CounterInstr) : (mkInstrBlockJZD instrs N i ins).length = 4 := rfl

theorem jzdInstrGads_getElem? (instrs : List CounterInstr) (N i : ℕ)
    (hi : i < instrs.length) :
    let flat := ((List.range instrs.length).map fun j =>
      mkInstrBlockJZD instrs N j (instrs[j]?.getD .halt)).flatten
    flat[4 * i]? = some (mkJZD_F N instrs.length i (instrs[i]?.getD .halt)) ∧
    flat[4 * i + 1]? = some (mkJZD_G instrs i (instrs[i]?.getD .halt)) ∧
    flat[4 * i + 2]? = some (mkJZD_H instrs N i (instrs[i]?.getD .halt)) ∧
    flat[4 * i + 3]? = some (mkJZD_K instrs i (instrs[i]?.getD .halt)) := by
  have hprefix : ∀ (m : ℕ),
      ((List.range m).map fun j =>
        mkInstrBlockJZD instrs N j (instrs[j]?.getD .halt)).flatten.length = 4 * m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
        List.map_singleton, List.flatten_singleton, mkInstrBlockJZD_length]
      omega
  have hsplit : ((List.range instrs.length).map fun j =>
      mkInstrBlockJZD instrs N j (instrs[j]?.getD .halt)).flatten =
      ((List.range i).map fun j =>
        mkInstrBlockJZD instrs N j (instrs[j]?.getD .halt)).flatten ++
      mkInstrBlockJZD instrs N i (instrs[i]?.getD .halt) ++
      (((List.range instrs.length).drop (i + 1)).map fun j =>
        mkInstrBlockJZD instrs N j (instrs[j]?.getD .halt)).flatten := by
    have hr : List.range instrs.length =
        List.range i ++ [i] ++ (List.range instrs.length).drop (i + 1) := by
      have h1 := List.take_append_drop (i + 1) (List.range instrs.length)
      rw [List.take_range] at h1
      have hmin : min (i + 1) instrs.length = i + 1 := by omega
      rw [hmin, List.range_succ] at h1
      exact h1.symm
    conv_lhs => rw [hr]
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have hlen : ((List.range i).map fun j =>
      mkInstrBlockJZD instrs N j (instrs[j]?.getD .halt)).flatten.length = 4 * i :=
    hprefix i
  rw [hsplit]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hlen, Nat.sub_self,
      List.getElem?_append_left (by simp [mkInstrBlockJZD_length])]
    rfl
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hlen,
      show 4 * i + 1 - 4 * i = 1 by omega,
      List.getElem?_append_left (by simp [mkInstrBlockJZD_length])]
    rfl
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hlen,
      show 4 * i + 2 - 4 * i = 2 by omega,
      List.getElem?_append_left (by simp [mkInstrBlockJZD_length])]
    rfl
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hlen,
      show 4 * i + 3 - 4 * i = 3 by omega,
      List.getElem?_append_left (by simp [mkInstrBlockJZD_length])]
    rfl

/-- Canonical state vector for `compileCounterToIncJZDec` (`N` counter states then `4 * M`
zeros). -/
@[expose] def jzdStateVec (N M : ℕ) (regs : List ℕ) : List ℕ :=
  List.ofFn (fun c : Fin N => regs.getD c.1 0) ++ List.replicate (4 * M) 0

theorem jzdStateVec_init (P : CounterProblem) :
    (compileCounterToIncJZDec P).system.gadgets.map GadgetInst.init =
      jzdStateVec P.machine.numCounters P.machine.instrs.length P.initConfig.regs := by
  simp only [compileCounterToIncJZDec, List.map_append, List.map_map, Function.comp_def,
    jzdStateVec, CounterProblem.initConfig_eq]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro c h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp [mkCounterJZD, List.getD_eq_getElem?_getD]
  · simp only [List.map_flatten, List.map_map]
    apply List.ext_getElem
    · rw [List.length_replicate, List.length_flatten, List.map_map]
      have aux : ∀ n : ℕ, ((List.range n).map fun i =>
          ((mkInstrBlockJZD P.machine.instrs P.machine.numCounters i
            (P.machine.instrs[i]?.getD .halt)).map GadgetInst.init).length).sum = 4 * n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
            List.sum_singleton, List.length_map, mkInstrBlockJZD_length]
          omega
      exact aux P.machine.instrs.length
    · intro k h1 h2
      rw [List.length_replicate] at h2
      have hk := List.getElem_mem h1
      simp only [List.mem_flatten, List.mem_map, List.mem_range, Function.comp_def] at hk
      obtain ⟨l, ⟨i, _, rfl⟩, hl⟩ := hk
      simp only [mkInstrBlockJZD, mkJZD_F, mkJZD_G, mkJZD_H, mkJZD_K, List.map_cons,
        List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
      simp only [List.getElem_replicate]
      rcases hl with h | h | h | h <;> exact h

theorem jzdStateVec_length (N M : ℕ) (regs : List ℕ) :
    (jzdStateVec N M regs).length = N + 4 * M := by
  simp [jzdStateVec]

theorem jzdStateVec_getElem?_counter {N M c : ℕ} (regs : List ℕ) (hc : c < N) :
    (jzdStateVec N M regs)[c]? = some (regs.getD c 0) := by
  simp only [jzdStateVec]
  rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact hc), List.getElem?_ofFn]
  simp [hc]

theorem jzdStateVec_getElem?_instr {N M k : ℕ} (regs : List ℕ) (hk : k < 4 * M) :
    (jzdStateVec N M regs)[N + k]? = some 0 := by
  simp only [jzdStateVec]
  rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
  simp [hk]

theorem jzdStateVec_set_counter {N M c v : ℕ} (regs : List ℕ)
    (hlen : regs.length = N) (hc : c < N) :
    (jzdStateVec N M regs).set c v = jzdStateVec N M (regs.set c v) := by
  apply List.ext_getElem
  · simp [jzdStateVec]
  · intro j hj1 hj2
    by_cases hjc : j = c
    · subst hjc
      simp only [jzdStateVec]
      rw [List.getElem_set_self (by simpa [jzdStateVec] using hj1),
        List.getElem_append_left (by rw [List.length_ofFn]; exact hc), List.getElem_ofFn,
        list_getD_set_eq (by rw [hlen]; exact hc)]
    · simp only [jzdStateVec, List.getElem_set_ne (Ne.symm hjc)]
      by_cases hjN : j < N
      · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hjN),
          List.getElem_append_left (by rw [List.length_ofFn]; exact hjN),
          List.getElem_ofFn, List.getElem_ofFn,
          list_getD_set_ne (Ne.symm hjc)]
      · rw [List.getElem_append_right (by rw [List.length_ofFn]; omega),
          List.getElem_append_right (by rw [List.length_ofFn]; omega)]
        simp only [List.length_ofFn]

theorem jzdEntry_cases {instrs : List CounterInstr} {pc v : ℕ}
    (h : jzdEntry instrs pc = v) :
    (instrs[pc]? = some .halt ∧ v = 0) ∨
    (instrs[pc]? = none ∧ v = 1) ∨
    (pc < instrs.length ∧ v = 10 + 10 * pc) := by
  unfold jzdEntry at h
  cases hc : instrs[pc]? with
  | none =>
    rw [hc] at h
    exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
  | some ins =>
    have hlt : pc < instrs.length := (List.getElem?_eq_some_iff.1 hc).1
    rw [hc] at h
    cases ins with
    | halt => exact Or.inl ⟨rfl, h.symm⟩
    | _ => exact Or.inr (Or.inr ⟨hlt, h.symm⟩)

theorem list_set_restore1 {α : Type*} (l : List α) {i : ℕ} (a a₀ : α)
    (ha : l[i]? = some a₀) : (l.set i a).set i a₀ = l := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    by_cases hji : j = i
    · subst hji
      rw [List.getElem_set_self (by simpa using hj1)]
      rw [List.getElem?_eq_some_iff] at ha
      obtain ⟨_, rfl⟩ := ha
      rfl
    · rw [List.getElem_set_ne (Ne.symm hji), List.getElem_set_ne (Ne.symm hji)]

theorem compileCounterToIncJZDec_complete (P : CounterProblem) :
    CounterHalts P → GadgetReach incJZDec (compileCounterToIncJZDec P) := by
  rintro ⟨haltCfg, hreach, hhalt⟩
  let prob := compileCounterToIncJZDec P
  let sys := prob.system
  let N := P.machine.numCounters
  let M := P.machine.instrs.length
  have hStepGad : ∀ {s : List ℕ} {k : ℕ} {g : GadgetInst ℕ IncJZDecLoc} {a b : IncJZDecLoc}
      {q r : ℕ}, sys.gadgets[k]? = some g → s[k]? = some q → incJZDec q a b r →
      SysReaches incJZDec sys ⟨s, g.port a⟩ ⟨s.set k r, g.port b⟩ :=
    fun hg hs htr => Relation.ReflTransGen.single (SystemStep.gadget hg hs htr)
  have stepSim : ∀ cfg cfg' : CounterConfig,
      cfg.regs.length = N →
      stepCounter P.machine.instrs cfg = some cfg' →
      SysReaches incJZDec sys
        ⟨jzdStateVec N M cfg.regs, jzdEntry P.machine.instrs cfg.pc⟩
        ⟨jzdStateVec N M cfg'.regs, jzdEntry P.machine.instrs cfg'.pc⟩ := by
    intro cfg cfg' hlen hst
    cases hpc : P.machine.instrs[cfg.pc]? with
    | none => simp [stepCounter_eq, hpc] at hst
    | some ins =>
      have hpc_lt : cfg.pc < M := (List.getElem?_eq_some_iff.1 hpc).1
      have hflat := jzdInstrGads_getElem? P.machine.instrs N cfg.pc hpc_lt
      have hgOff : ∀ j : ℕ, j < 4 * M →
          sys.gadgets[N + j]? =
            (((List.range M).map fun x =>
              mkInstrBlockJZD P.machine.instrs N x
                (P.machine.instrs[x]?.getD .halt)).flatten)[j]? := by
        intro j _
        dsimp [sys, prob, compileCounterToIncJZDec]
        rw [List.getElem?_append_right
            (by rw [List.length_map, List.length_range]; exact Nat.le_add_right N j),
          List.length_map, List.length_range, Nat.add_sub_cancel_left]
      have hF : sys.gadgets[N + 4 * cfg.pc]? = some (mkJZD_F N M cfg.pc ins) := by
        rw [hgOff (4 * cfg.pc) (by omega), hflat.1, hpc]; rfl
      have hG : sys.gadgets[N + (4 * cfg.pc + 1)]? =
          some (mkJZD_G P.machine.instrs cfg.pc ins) := by
        rw [hgOff (4 * cfg.pc + 1) (by omega), hflat.2.1, hpc]; rfl
      have hH : sys.gadgets[N + (4 * cfg.pc + 2)]? =
          some (mkJZD_H P.machine.instrs N cfg.pc ins) := by
        rw [hgOff (4 * cfg.pc + 2) (by omega), hflat.2.2.1, hpc]; rfl
      have hK : sys.gadgets[N + (4 * cfg.pc + 3)]? =
          some (mkJZD_K P.machine.instrs cfg.pc ins) := by
        rw [hgOff (4 * cfg.pc + 3) (by omega), hflat.2.2.2, hpc]; rfl
      have hlen_sv : (jzdStateVec N M cfg.regs).length = N + 4 * M := jzdStateVec_length N M _
      have hsF : (jzdStateVec N M cfg.regs)[N + 4 * cfg.pc]? = some 0 :=
        jzdStateVec_getElem?_instr _ (by omega)
      have hC_gad : ∀ c, c < N →
          sys.gadgets[c]? = some (mkCounterJZD M (P.init.getD c 0) c) := by
        intro c hc
        dsimp [sys, prob, compileCounterToIncJZDec]
        rw [List.getElem?_append_left (by simp [N, hc]), List.getElem?_map,
          List.getElem?_range hc]
        rfl
      cases ins with
      | halt => simp [stepCounter_eq, hpc] at hst
      | inc c =>
        simp only [stepCounter_inc hpc, Option.some.injEq] at hst
        subst hst
        have hs1 : SysReaches incJZDec sys
            ⟨jzdStateVec N M cfg.regs, jzdEntry P.machine.instrs cfg.pc⟩
            ⟨(jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1,
              if c < N then 10 + 10 * M + 2 * c else jzdDec0⟩ := by
          have := hStepGad hF hsF (incJZDec.inc 0)
          simpa [jzdEntry, hpc, mkJZD_F, jzdFIn, jzdFOut, M, N] using this
        let regs' := cfg.regs.set c (cfg.regs.getD c 0 + 1)
        have hs2 : SysReaches incJZDec sys
            ⟨(jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1,
              if c < N then 10 + 10 * M + 2 * c else jzdDec0⟩
            ⟨(jzdStateVec N M regs').set (N + 4 * cfg.pc) 1, jzdDec0⟩ := by
          by_cases hcN : c < N
          · simp only [hcN, ↓reduceIte]
            have hsc : ((jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1)[c]? =
                some (cfg.regs.getD c 0) := by
              rw [List.getElem?_set_ne (by omega), jzdStateVec_getElem?_counter _ hcN]
            have hgstep := hStepGad (hC_gad c hcN) hsc (incJZDec.inc (cfg.regs.getD c 0))
            dsimp [mkCounterJZD] at hgstep
            rw [List.set_comm _ _ (by omega : N + 4 * cfg.pc ≠ c),
              jzdStateVec_set_counter _ hlen hcN] at hgstep
            exact hgstep
          · simp only [hcN, ↓reduceIte]
            have hnoop : regs' = cfg.regs := by
              apply List.ext_getElem
              · simp [regs']
              · intro j hj1 hj2
                rw [List.getElem_set_ne (by rw [hlen] at hj2; omega)]
            rw [hnoop]
            exact Relation.ReflTransGen.refl
        have hs3 : SysReaches incJZDec sys
            ⟨(jzdStateVec N M regs').set (N + 4 * cfg.pc) 1, jzdDec0⟩
            ⟨jzdStateVec N M regs', jzdEntry P.machine.instrs (cfg.pc + 1)⟩ := by
          have hsG : ((jzdStateVec N M regs').set (N + 4 * cfg.pc) 1)[N + (4 * cfg.pc + 1)]? =
              some 0 := by
            rw [List.getElem?_set_ne (by omega), jzdStateVec_getElem?_instr _ (by omega)]
          have stG1 := hStepGad hG hsG (incJZDec.inc 0)
          dsimp [mkJZD_G, jzdGIn, jzdGOut] at stG1
          have hsF1 : (((jzdStateVec N M regs').set (N + 4 * cfg.pc) 1).set
              (N + (4 * cfg.pc + 1)) 1)[N + 4 * cfg.pc]? = some 1 := by
            rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_self (by rw [jzdStateVec_length]; omega)]
          have stF := hStepGad hF hsF1 (incJZDec.decNZ 0)
          dsimp [mkJZD_F, jzdFJZNZ] at stF
          have hset1 : ((((jzdStateVec N M regs').set (N + 4 * cfg.pc) 1).set
              (N + (4 * cfg.pc + 1)) 1).set (N + 4 * cfg.pc) 0) =
              (jzdStateVec N M regs').set (N + (4 * cfg.pc + 1)) 1 := by
            rw [List.set_comm _ _ (by omega : N + (4 * cfg.pc + 1) ≠ N + 4 * cfg.pc),
              list_set_restore1 _ 1 0 (jzdStateVec_getElem?_instr _ (by omega))]
          rw [hset1] at stF
          have hsG1 : ((jzdStateVec N M regs').set
              (N + (4 * cfg.pc + 1)) 1)[N + (4 * cfg.pc + 1)]? = some 1 :=
            List.getElem?_set_self (by rw [jzdStateVec_length]; omega)
          have stG2 := hStepGad hG hsG1 (incJZDec.decNZ 0)
          dsimp [mkJZD_G] at stG2
          rw [list_set_restore1 _ 1 0 (jzdStateVec_getElem?_instr _ (by omega))] at stG2
          exact stG1.trans (stF.trans stG2)
        exact hs1.trans (hs2.trans hs3)
      | dec c =>
        simp only [stepCounter_dec hpc, Option.some.injEq] at hst
        subst hst
        let regs' := cfg.regs.set c (cfg.regs.getD c 0 - 1)
        have hs1 : SysReaches incJZDec sys
            ⟨jzdStateVec N M cfg.regs, jzdEntry P.machine.instrs cfg.pc⟩
            ⟨(jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1,
              if c < N then 10 + 10 * M + 2 * c + 1 else jzdDec1⟩ := by
          have := hStepGad hF hsF (incJZDec.inc 0)
          simpa [jzdEntry, hpc, mkJZD_F, jzdFIn, jzdFOut, M, N] using this
        have hsH : SysReaches incJZDec sys
            ⟨(jzdStateVec N M regs').set (N + 4 * cfg.pc) 1, jzdDec1⟩
            ⟨jzdStateVec N M regs', jzdEntry P.machine.instrs (cfg.pc + 1)⟩ := by
          have hsH0 : ((jzdStateVec N M regs').set (N + 4 * cfg.pc) 1)[N + (4 * cfg.pc + 2)]? =
              some 0 := by
            rw [List.getElem?_set_ne (by omega), jzdStateVec_getElem?_instr _ (by omega)]
          have stH1 := hStepGad hH hsH0 (incJZDec.inc 0)
          dsimp [mkJZD_H, jzdHKIn] at stH1
          have hsF1 : (((jzdStateVec N M regs').set (N + 4 * cfg.pc) 1).set
              (N + (4 * cfg.pc + 2)) 1)[N + 4 * cfg.pc]? = some 1 := by
            rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_self (by rw [jzdStateVec_length]; omega)]
          have stF := hStepGad hF hsF1 (incJZDec.decNZ 0)
          dsimp [mkJZD_F, jzdFJZNZ] at stF
          have hset1 : ((((jzdStateVec N M regs').set (N + 4 * cfg.pc) 1).set
              (N + (4 * cfg.pc + 2)) 1).set (N + 4 * cfg.pc) 0) =
              (jzdStateVec N M regs').set (N + (4 * cfg.pc + 2)) 1 := by
            rw [List.set_comm _ _ (by omega : N + (4 * cfg.pc + 2) ≠ N + 4 * cfg.pc),
              list_set_restore1 _ 1 0 (jzdStateVec_getElem?_instr _ (by omega))]
          rw [hset1] at stF
          have hsH1 : ((jzdStateVec N M regs').set
              (N + (4 * cfg.pc + 2)) 1)[N + (4 * cfg.pc + 2)]? = some 1 :=
            List.getElem?_set_self (by rw [jzdStateVec_length]; omega)
          have stH2 := hStepGad hH hsH1 (incJZDec.decNZ 0)
          dsimp [mkJZD_H, jzdHJZNZ] at stH2
          rw [list_set_restore1 _ 1 0 (jzdStateVec_getElem?_instr _ (by omega))] at stH2
          exact stH1.trans (stF.trans stH2)
        have hsK : SysReaches incJZDec sys
            ⟨(jzdStateVec N M regs').set (N + 4 * cfg.pc) 1, jzdNZ⟩
            ⟨jzdStateVec N M regs', jzdEntry P.machine.instrs (cfg.pc + 1)⟩ := by
          have hsK0 : ((jzdStateVec N M regs').set (N + 4 * cfg.pc) 1)[N + (4 * cfg.pc + 3)]? =
              some 0 := by
            rw [List.getElem?_set_ne (by omega), jzdStateVec_getElem?_instr _ (by omega)]
          have stK1 := hStepGad hK hsK0 (incJZDec.inc 0)
          dsimp [mkJZD_K, jzdHKIn] at stK1
          have hsF1 : (((jzdStateVec N M regs').set (N + 4 * cfg.pc) 1).set
              (N + (4 * cfg.pc + 3)) 1)[N + 4 * cfg.pc]? = some 1 := by
            rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_self (by rw [jzdStateVec_length]; omega)]
          have stF := hStepGad hF hsF1 (incJZDec.decNZ 0)
          dsimp [mkJZD_F, jzdFJZNZ] at stF
          have hset1 : ((((jzdStateVec N M regs').set (N + 4 * cfg.pc) 1).set
              (N + (4 * cfg.pc + 3)) 1).set (N + 4 * cfg.pc) 0) =
              (jzdStateVec N M regs').set (N + (4 * cfg.pc + 3)) 1 := by
            rw [List.set_comm _ _ (by omega : N + (4 * cfg.pc + 3) ≠ N + 4 * cfg.pc),
              list_set_restore1 _ 1 0 (jzdStateVec_getElem?_instr _ (by omega))]
          rw [hset1] at stF
          have hsH0 : ((jzdStateVec N M regs').set
              (N + (4 * cfg.pc + 3)) 1)[N + (4 * cfg.pc + 2)]? = some 0 := by
            rw [List.getElem?_set_ne (by omega), jzdStateVec_getElem?_instr _ (by omega)]
          have stH := hStepGad hH hsH0 incJZDec.jzZero
          dsimp [mkJZD_H, jzdHJZZero] at stH
          have hsetH : (((jzdStateVec N M regs').set (N + (4 * cfg.pc + 3)) 1).set
              (N + (4 * cfg.pc + 2)) 0) =
              (jzdStateVec N M regs').set (N + (4 * cfg.pc + 3)) 1 :=
            list_set_getD_eq (by rw [List.length_set, jzdStateVec_length]; omega)
              (by rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                jzdStateVec_getElem?_instr _ (by omega)]; rfl)
          rw [hsetH] at stH
          have hsK1 : ((jzdStateVec N M regs').set
              (N + (4 * cfg.pc + 3)) 1)[N + (4 * cfg.pc + 3)]? = some 1 :=
            List.getElem?_set_self (by rw [jzdStateVec_length]; omega)
          have stK2 := hStepGad hK hsK1 (incJZDec.decNZ 0)
          dsimp [mkJZD_K, jzdKJZNZ] at stK2
          rw [list_set_restore1 _ 1 0 (jzdStateVec_getElem?_instr _ (by omega))] at stK2
          exact stK1.trans (stF.trans (stH.trans stK2))
        by_cases hcN : c < N
        · simp only [hcN, ↓reduceIte] at hs1
          have hsc : ((jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1)[c]? =
              some (cfg.regs.getD c 0) := by
            rw [List.getElem?_set_ne (by omega), jzdStateVec_getElem?_counter _ hcN]
          cases hcv : cfg.regs.getD c 0 with
          | zero =>
            rw [hcv] at hsc
            have hnoop : regs' = cfg.regs := by
              dsimp [regs']; rw [hcv, Nat.zero_sub]
              exact list_set_getD_eq (by rw [hlen]; exact hcN) hcv
            have hgstep := hStepGad (hC_gad c hcN) hsc incJZDec.jzZero
            dsimp [mkCounterJZD] at hgstep
            have hsetC : (((jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1).set c 0) =
                (jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1 :=
              list_set_getD_eq (by rw [List.length_set, jzdStateVec_length]; omega)
                (by rw [List.getD_eq_getElem?_getD, hsc]; rfl)
            rw [hsetC] at hgstep
            rw [hnoop] at hsH
            dsimp [regs'] at hnoop
            dsimp
            rw [hcv, Nat.zero_sub] at hnoop
            rw [hnoop]
            exact hs1.trans (hgstep.trans hsH)
          | succ m =>
            rw [hcv] at hsc
            have hgstep := hStepGad (hC_gad c hcN) hsc (incJZDec.decNZ m)
            dsimp [mkCounterJZD] at hgstep
            rw [List.set_comm _ _ (by omega : N + 4 * cfg.pc ≠ c),
              jzdStateVec_set_counter _ hlen hcN] at hgstep
            have hm_eq : cfg.regs.getD c 0 - 1 = m := by rw [hcv]; simp
            have hregs'_eq : regs' = cfg.regs.set c m := by dsimp [regs']; rw [hm_eq]
            rw [hregs'_eq] at hsK
            dsimp
            exact hs1.trans (hgstep.trans hsK)
        · simp only [hcN, ↓reduceIte] at hs1
          have hnoop : regs' = cfg.regs := by
            apply List.ext_getElem
            · simp [regs']
            · intro j hj1 hj2
              rw [List.getElem_set_ne (by rw [hlen] at hj2; omega)]
          rw [hnoop] at hsH
          dsimp [regs'] at hnoop
          dsimp
          rw [hnoop]
          exact hs1.trans hsH
      | jz c tgt =>
        have hs1 : SysReaches incJZDec sys
            ⟨jzdStateVec N M cfg.regs, jzdEntry P.machine.instrs cfg.pc⟩
            ⟨(jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1,
              if c < N then 10 + 10 * M + 2 * c + 1 else jzdDec1⟩ := by
          have := hStepGad hF hsF (incJZDec.inc 0)
          simpa [jzdEntry, hpc, mkJZD_F, jzdFIn, jzdFOut, M, N] using this
        have hsH : SysReaches incJZDec sys
            ⟨(jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1, jzdDec1⟩
            ⟨jzdStateVec N M cfg.regs, jzdEntry P.machine.instrs tgt⟩ := by
          have hsH0 : ((jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1)[N + (4 * cfg.pc + 2)]? =
              some 0 := by
            rw [List.getElem?_set_ne (by omega), jzdStateVec_getElem?_instr _ (by omega)]
          have stH1 := hStepGad hH hsH0 (incJZDec.inc 0)
          dsimp [mkJZD_H, jzdHKIn] at stH1
          have hsF1 : (((jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1).set
              (N + (4 * cfg.pc + 2)) 1)[N + 4 * cfg.pc]? = some 1 := by
            rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_self (by rw [hlen_sv]; omega)]
          have stF := hStepGad hF hsF1 (incJZDec.decNZ 0)
          dsimp [mkJZD_F, jzdFJZNZ] at stF
          have hset1 : ((((jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1).set
              (N + (4 * cfg.pc + 2)) 1).set (N + 4 * cfg.pc) 0) =
              (jzdStateVec N M cfg.regs).set (N + (4 * cfg.pc + 2)) 1 := by
            rw [List.set_comm _ _ (by omega : N + (4 * cfg.pc + 2) ≠ N + 4 * cfg.pc),
              list_set_restore1 _ 1 0 (jzdStateVec_getElem?_instr _ (by omega))]
          rw [hset1] at stF
          have hsH1 : ((jzdStateVec N M cfg.regs).set
              (N + (4 * cfg.pc + 2)) 1)[N + (4 * cfg.pc + 2)]? = some 1 :=
            List.getElem?_set_self (by rw [jzdStateVec_length]; omega)
          have stH2 := hStepGad hH hsH1 (incJZDec.decNZ 0)
          dsimp [mkJZD_H, jzdHJZNZ] at stH2
          rw [list_set_restore1 _ 1 0 (jzdStateVec_getElem?_instr _ (by omega))] at stH2
          exact stH1.trans (stF.trans stH2)
        by_cases hcN : c < N
        · simp only [hcN, ↓reduceIte] at hs1
          have hsc : ((jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1)[c]? =
              some (cfg.regs.getD c 0) := by
            rw [List.getElem?_set_ne (by omega), jzdStateVec_getElem?_counter _ hcN]
          cases hcv : cfg.regs.getD c 0 with
          | zero =>
            rw [hcv] at hsc
            simp only [stepCounter_jz hpc, hcv, ↓reduceIte, Option.some.injEq] at hst
            subst hst
            have hgstep := hStepGad (hC_gad c hcN) hsc incJZDec.jzZero
            dsimp [mkCounterJZD] at hgstep
            have hsetC : (((jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1).set c 0) =
                (jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1 :=
              list_set_getD_eq (by rw [List.length_set, jzdStateVec_length]; omega)
                (by rw [List.getD_eq_getElem?_getD, hsc]; rfl)
            rw [hsetC] at hgstep
            exact hs1.trans (hgstep.trans hsH)
          | succ m =>
            rw [hcv] at hsc
            simp only [stepCounter_jz hpc, hcv, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceIte, Option.some.injEq] at hst
            subst hst
            have hgstep := hStepGad (hC_gad c hcN) hsc (incJZDec.decNZ m)
            dsimp [mkCounterJZD] at hgstep
            let sv_m := ((jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1).set c m
            have hsK0 : sv_m[N + (4 * cfg.pc + 3)]? = some 0 := by
              dsimp [sv_m]
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                jzdStateVec_getElem?_instr _ (by omega)]
            have stK1 := hStepGad hK hsK0 (incJZDec.inc 0)
            dsimp [mkJZD_K, jzdHKIn] at stK1
            have hsF1 : (sv_m.set (N + (4 * cfg.pc + 3)) 1)[N + 4 * cfg.pc]? = some 1 := by
              dsimp [sv_m]
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                List.getElem?_set_self (by rw [jzdStateVec_length]; omega)]
            have stF := hStepGad hF hsF1 (incJZDec.decNZ 0)
            dsimp [mkJZD_F, jzdFJZNZ] at stF
            have hsetF : (sv_m.set (N + (4 * cfg.pc + 3)) 1).set (N + 4 * cfg.pc) 0 =
                ((jzdStateVec N M cfg.regs).set c m).set (N + (4 * cfg.pc + 3)) 1 := by
              dsimp [sv_m]
              rw [List.set_comm _ _ (by omega : N + (4 * cfg.pc + 3) ≠ N + 4 * cfg.pc),
                List.set_comm _ _ (by omega : c ≠ N + 4 * cfg.pc),
                list_set_restore1 _ 1 0 (jzdStateVec_getElem?_instr _ (by omega))]
            rw [hsetF] at stF
            have hsH0 : (((jzdStateVec N M cfg.regs).set c m).set
                (N + (4 * cfg.pc + 3)) 1)[N + (4 * cfg.pc + 2)]? = some 0 := by
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                jzdStateVec_getElem?_instr _ (by omega)]
            have stH := hStepGad hH hsH0 incJZDec.jzZero
            dsimp [mkJZD_H, jzdHJZZero] at stH
            simp only [hcN, ↓reduceIte] at stH
            have hsetH : ((((jzdStateVec N M cfg.regs).set c m).set (N + (4 * cfg.pc + 3)) 1).set
                (N + (4 * cfg.pc + 2)) 0) =
                ((jzdStateVec N M cfg.regs).set c m).set (N + (4 * cfg.pc + 3)) 1 :=
              list_set_getD_eq
                (by rw [List.length_set, List.length_set, jzdStateVec_length]; omega)
                (by rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                  List.getElem?_set_ne (by omega), jzdStateVec_getElem?_instr _ (by omega)]; rfl)
            rw [hsetH] at stH
            have hsc_m : (((jzdStateVec N M cfg.regs).set c m).set
                (N + (4 * cfg.pc + 3)) 1)[c]? = some m := by
              rw [List.getElem?_set_ne (by omega),
                List.getElem?_set_self (by rw [jzdStateVec_length]; omega)]
            have stC2 := hStepGad (hC_gad c hcN) hsc_m (incJZDec.inc m)
            dsimp [mkCounterJZD] at stC2
            have hsetC2 : ((((jzdStateVec N M cfg.regs).set c m).set
                (N + (4 * cfg.pc + 3)) 1).set c (m + 1)) =
                (jzdStateVec N M cfg.regs).set (N + (4 * cfg.pc + 3)) 1 := by
              rw [List.set_comm _ _ (by omega : N + (4 * cfg.pc + 3) ≠ c),
                list_set_restore1 _ m (m + 1)
                  (by rw [jzdStateVec_getElem?_counter _ hcN, hcv])]
            rw [hsetC2] at stC2
            have hsG0 : ((jzdStateVec N M cfg.regs).set
                (N + (4 * cfg.pc + 3)) 1)[N + (4 * cfg.pc + 1)]? = some 0 := by
              rw [List.getElem?_set_ne (by omega), jzdStateVec_getElem?_instr _ (by omega)]
            have stG1 := hStepGad hG hsG0 (incJZDec.inc 0)
            dsimp [mkJZD_G, jzdGIn, jzdGOut] at stG1
            have hsK1 : (((jzdStateVec N M cfg.regs).set (N + (4 * cfg.pc + 3)) 1).set
                (N + (4 * cfg.pc + 1)) 1)[N + (4 * cfg.pc + 3)]? = some 1 := by
              rw [List.getElem?_set_ne (by omega),
                List.getElem?_set_self (by rw [jzdStateVec_length]; omega)]
            have stK2 := hStepGad hK hsK1 (incJZDec.decNZ 0)
            dsimp [mkJZD_K, jzdKJZNZ] at stK2
            have hsetK2 : ((((jzdStateVec N M cfg.regs).set (N + (4 * cfg.pc + 3)) 1).set
                (N + (4 * cfg.pc + 1)) 1).set (N + (4 * cfg.pc + 3)) 0) =
                (jzdStateVec N M cfg.regs).set (N + (4 * cfg.pc + 1)) 1 := by
              rw [List.set_comm _ _ (by omega : N + (4 * cfg.pc + 1) ≠ N + (4 * cfg.pc + 3)),
                list_set_restore1 _ 1 0 (jzdStateVec_getElem?_instr _ (by omega))]
            rw [hsetK2] at stK2
            have hsG1 : ((jzdStateVec N M cfg.regs).set
                (N + (4 * cfg.pc + 1)) 1)[N + (4 * cfg.pc + 1)]? = some 1 :=
              List.getElem?_set_self (by rw [jzdStateVec_length]; omega)
            have stG2 := hStepGad hG hsG1 (incJZDec.decNZ 0)
            dsimp [mkJZD_G] at stG2
            rw [list_set_restore1 _ 1 0 (jzdStateVec_getElem?_instr _ (by omega))] at stG2
            exact hs1.trans (hgstep.trans (stK1.trans (stF.trans
              (stH.trans (stC2.trans (stG1.trans (stK2.trans stG2)))))))
        · simp only [hcN, ↓reduceIte] at hs1
          have hcz : cfg.regs.getD c 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; omega)]; rfl
          simp only [stepCounter_jz hpc, hcz, ↓reduceIte, Option.some.injEq] at hst
          subst hst
          exact hs1.trans hsH
  have hregsLen : ∀ cfg : CounterConfig,
      CounterReaches P.machine.instrs P.initConfig cfg → cfg.regs.length = N := by
    intro cfg hr
    induction hr with
    | refl => simp [CounterProblem.initConfig_eq, N]
    | @tail a b _ hab ih =>
      cases hi : P.machine.instrs[a.pc]? with
      | none => simp [stepCounter_eq, hi] at hab
      | some ins =>
        cases ins with
        | inc c => rw [stepCounter_inc hi, Option.some.injEq] at hab; subst hab; simp [ih]
        | dec c => rw [stepCounter_dec hi, Option.some.injEq] at hab; subst hab; simp [ih]
        | jz c tgt => rw [stepCounter_jz hi] at hab; split_ifs at hab <;> cases hab <;> exact ih
        | halt => simp [stepCounter_eq, hi] at hab
  have hmain : ∀ cfg : CounterConfig,
      CounterReaches P.machine.instrs P.initConfig cfg →
      SysReaches incJZDec sys
        ⟨jzdStateVec N M P.initConfig.regs, jzdEntry P.machine.instrs P.initConfig.pc⟩
        ⟨jzdStateVec N M cfg.regs, jzdEntry P.machine.instrs cfg.pc⟩ := by
    intro cfg hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b h1 h2 ih => exact ih.trans (stepSim a b (hregsLen a h1) h2)
  have hfin := hmain haltCfg hreach
  have hgoal_eq : jzdEntry P.machine.instrs haltCfg.pc = jzdGoal := by
    simp [jzdEntry, hhalt]
  rw [hgoal_eq] at hfin
  refine ⟨jzdStateVec N M haltCfg.regs, ?_⟩
  rw [System.initConfig_eq]
  rw [jzdStateVec_init P]
  exact hfin

end IncJZDecCompleteness

end Papers.arxiv_2405_10546
