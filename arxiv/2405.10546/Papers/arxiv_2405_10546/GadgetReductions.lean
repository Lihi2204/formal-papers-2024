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

public import Papers.arxiv_2405_10546.CounterCompilation
import Mathlib.Tactic.FinCases

/-! # Counter Gadget Reductions (Theorem 2.1)
Proves Theorem 2.1 (`incDecJZReach_reComplete`): `Inc-Dec-JZ` reachability is RE-complete. -/

public section

namespace Papers.arxiv_2405_10546

section IncDecJZReduction

/-- Goal vertex in the `Inc-Dec-JZ` compilation. -/
abbrev vGoal : ℕ := 0
/-- Dead-end sink vertex in the `Inc-Dec-JZ` compilation. -/
abbrev vTrap : ℕ := 1
/-- Shared non-zero / regular decrement return bus in the `Inc-Dec-JZ` compilation. -/
abbrev vDec0 : ℕ := 2
/-- Shared zero-branch return bus in the `Inc-Dec-JZ` compilation. -/
abbrev vDec1 : ℕ := 3

/-- Vertex assigned to instruction `pc` (`vGoal` if `instrs[pc]? = some .halt`, `vTrap` if OOB,
otherwise `10 + 7 * pc`). -/
@[expose] def instrEntryVertex (instrs : List CounterInstr) (pc : ℕ) : ℕ :=
  match instrs[pc]? with
  | some .halt => vGoal
  | some _ => 10 + 7 * pc
  | none => vTrap

/-- Counter gadget for counter `c < N`. -/
@[expose] def mkCounterJZ (M : ℕ) (initVal : ℕ) (c : ℕ) : GadgetInst ℕ IncDecJZLoc where
  init := initVal
  port
    | .incIn => 10 + 7 * M + 3 * c
    | .decIn => 10 + 7 * M + 3 * c + 1
    | .jzIn => 10 + 7 * M + 3 * c + 2
    | .incOut => vDec0
    | .decOut => vDec0
    | .jzOutNZ => vDec0
    | .jzOutZero => vDec1

/-- Entry vertex of flow-control gadget `F_i` (`vTrap` on `.halt`, `base` otherwise). -/
@[expose] def instrFIn : CounterInstr → ℕ → ℕ
  | .halt, _ => vTrap
  | _, base => base

/-- Exit vertex of `F_i.incOut`, routing to counter `c`'s `Inc`, `Dec`, or `JZ` tunnel. -/
@[expose] def instrFOut (N M : ℕ) : CounterInstr → ℕ
  | .inc c => if c < N then 10 + 7 * M + 3 * c else vDec0
  | .dec c => if c < N then 10 + 7 * M + 3 * c + 1 else vDec0
  | .jz c _ => if c < N then 10 + 7 * M + 3 * c + 2 else vDec1
  | .halt => vTrap

/-- Target entry vertex after zero-branching in instruction `i`. -/
@[expose] def instrHOut (instrs : List CounterInstr) : CounterInstr → ℕ
  | .jz _ tgt => instrEntryVertex instrs tgt
  | _ => vTrap

/-- Instruction-selector gadget `F_i` gating entry and dispatch for instruction `i`. -/
@[expose] def mkInstrF (instrs : List CounterInstr) (N i : ℕ)
    (ins : CounterInstr) : GadgetInst ℕ IncDecJZLoc where
  init := 0
  port
    | .incIn => instrFIn ins (10 + 7 * i)
    | .incOut => instrFOut N instrs.length ins
    | .jzIn => 10 + 7 * i + 1
    | .jzOutZero => vTrap
    | .jzOutNZ => 10 + 7 * i + 2
    | .decIn => 10 + 7 * i + 2
    | .decOut => 10 + 7 * i + 3

/-- Helper gadget `G_i` enforcing sequential exit (`i + 1`) from `vDec0`. -/
@[expose] def mkInstrG (instrs : List CounterInstr) (i : ℕ) : GadgetInst ℕ IncDecJZLoc where
  init := 0
  port
    | .incIn => vDec0
    | .incOut => 10 + 7 * i + 1
    | .jzIn => 10 + 7 * i + 3
    | .jzOutZero => vTrap
    | .jzOutNZ => 10 + 7 * i + 4
    | .decIn => 10 + 7 * i + 4
    | .decOut => instrEntryVertex instrs (i + 1)

/-- Helper gadget `H_i` enforcing zero-branch jump exit (`tgt`) from `vDec1`. -/
@[expose] def mkInstrH (instrs : List CounterInstr) (i : ℕ)
    (ins : CounterInstr) : GadgetInst ℕ IncDecJZLoc where
  init := 0
  port
    | .incIn => vDec1
    | .incOut => 10 + 7 * i + 1
    | .jzIn => 10 + 7 * i + 3
    | .jzOutZero => vTrap
    | .jzOutNZ => 10 + 7 * i + 5
    | .decIn => 10 + 7 * i + 5
    | .decOut => instrHOut instrs ins

/-- Three-gadget `Inc-DecNZ-DecNZ` instruction block `(F_i, G_i, H_i)` for instruction `i`. -/
@[expose] def mkInstrBlockJZ (instrs : List CounterInstr) (N i : ℕ)
    (ins : CounterInstr) : List (GadgetInst ℕ IncDecJZLoc) :=
  [mkInstrF instrs N i ins, mkInstrG instrs i, mkInstrH instrs i ins]

/-- Compile a `CounterProblem` into an equivalent `Inc-Dec-JZ` `ReachProblem`. -/
@[expose] def compileCounterToIncDecJZ (P : CounterProblem) : ReachProblem ℕ IncDecJZLoc :=
  let instrs := P.machine.instrs
  let N := P.machine.numCounters
  let M := instrs.length
  let cGads := (List.range N).map fun c => mkCounterJZ M (P.init.getD c 0) c
  let iGads := ((List.range M).map fun i =>
    mkInstrBlockJZ instrs N i (instrs[i]?.getD .halt)).flatten
  { system := { gadgets := cGads ++ iGads, edges := [] }
    start := instrEntryVertex instrs 0
    goal := vGoal }

private theorem mkInstrBlockJZ_length (instrs : List CounterInstr) (N i : ℕ)
    (ins : CounterInstr) : (mkInstrBlockJZ instrs N i ins).length = 3 := rfl

private theorem instrGads_length (instrs : List CounterInstr) (N : ℕ) :
    ((List.range instrs.length).map fun i =>
      mkInstrBlockJZ instrs N i (instrs[i]?.getD .halt)).flatten.length = 3 * instrs.length := by
  have aux : ∀ n : ℕ, ((List.range n).map fun i =>
      mkInstrBlockJZ instrs N i (instrs[i]?.getD .halt)).flatten.length = 3 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]
      simp [mkInstrBlockJZ_length, Nat.mul_add]
  exact aux instrs.length

private theorem instrGads_getElem? (instrs : List CounterInstr) (N i : ℕ)
    (hi : i < instrs.length) :
    let flat := ((List.range instrs.length).map fun j =>
      mkInstrBlockJZ instrs N j (instrs[j]?.getD .halt)).flatten
    flat[3 * i]? = some (mkInstrF instrs N i (instrs[i]?.getD .halt)) ∧
    flat[3 * i + 1]? = some (mkInstrG instrs i) ∧
    flat[3 * i + 2]? = some (mkInstrH instrs i (instrs[i]?.getD .halt)) := by
  have hprefix : ∀ (m : ℕ),
      ((List.range m).map fun j =>
        mkInstrBlockJZ instrs N j (instrs[j]?.getD .halt)).flatten.length = 3 * m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
        List.map_singleton, List.flatten_singleton, mkInstrBlockJZ_length]
      omega
  have hsplit : ((List.range instrs.length).map fun j =>
      mkInstrBlockJZ instrs N j (instrs[j]?.getD .halt)).flatten =
      ((List.range i).map fun j =>
        mkInstrBlockJZ instrs N j (instrs[j]?.getD .halt)).flatten ++
      mkInstrBlockJZ instrs N i (instrs[i]?.getD .halt) ++
      (((List.range instrs.length).drop (i + 1)).map fun j =>
        mkInstrBlockJZ instrs N j (instrs[j]?.getD .halt)).flatten := by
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
      mkInstrBlockJZ instrs N j (instrs[j]?.getD .halt)).flatten.length = 3 * i :=
    hprefix i
  rw [hsplit]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hlen, Nat.sub_self,
      List.getElem?_append_left (by simp [mkInstrBlockJZ_length])]
    rfl
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hlen,
      show 3 * i + 1 - 3 * i = 1 by omega,
      List.getElem?_append_left (by simp [mkInstrBlockJZ_length])]
    rfl
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hlen,
      show 3 * i + 2 - 3 * i = 2 by omega,
      List.getElem?_append_left (by simp [mkInstrBlockJZ_length])]
    rfl

/-- Canonical gadget state vector corresponding to a register list `regs : List ℕ` (all
instruction gadgets at `0`). -/
@[expose] def counterStateVec (N M : ℕ) (regs : List ℕ) : List ℕ :=
  List.ofFn (fun c : Fin N => regs.getD c.1 0) ++ List.replicate (3 * M) 0

private theorem counterStateVec_init (P : CounterProblem) :
    (compileCounterToIncDecJZ P).system.gadgets.map GadgetInst.init =
      counterStateVec P.machine.numCounters P.machine.instrs.length P.initConfig.regs := by
  simp only [compileCounterToIncDecJZ, List.map_append, List.map_map, Function.comp_def,
    counterStateVec, CounterProblem.initConfig_eq]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro c h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp [mkCounterJZ, List.getD_eq_getElem?_getD]
  · simp only [List.map_flatten, List.map_map]
    apply List.ext_getElem
    · rw [List.length_replicate, List.length_flatten, List.map_map]
      have aux : ∀ n : ℕ, ((List.range n).map fun i =>
          ((mkInstrBlockJZ P.machine.instrs P.machine.numCounters i
            (P.machine.instrs[i]?.getD .halt)).map GadgetInst.init).length).sum = 3 * n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
            List.sum_singleton, List.length_map, mkInstrBlockJZ_length]
          omega
      exact aux P.machine.instrs.length
    · intro k h1 h2
      rw [List.length_replicate] at h2
      have hk := List.getElem_mem h1
      simp only [List.mem_flatten, List.mem_map, List.mem_range, Function.comp_def] at hk
      obtain ⟨l, ⟨i, _, rfl⟩, hl⟩ := hk
      simp only [mkInstrBlockJZ, mkInstrF, mkInstrG, mkInstrH, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hl
      simp only [List.getElem_replicate]
      rcases hl with h | h | h <;> exact h

private theorem counterStateVec_length (N M : ℕ) (regs : List ℕ) :
    (counterStateVec N M regs).length = N + 3 * M := by
  simp [counterStateVec]

private theorem counterStateVec_getElem?_counter {N M c : ℕ} (regs : List ℕ) (hc : c < N) :
    (counterStateVec N M regs)[c]? = some (regs.getD c 0) := by
  simp only [counterStateVec]
  rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact hc), List.getElem?_ofFn]
  simp [hc]

private theorem counterStateVec_getElem?_instr {N M k : ℕ} (regs : List ℕ) (hk : k < 3 * M) :
    (counterStateVec N M regs)[N + k]? = some 0 := by
  simp only [counterStateVec]
  rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
  simp [hk]

private theorem counterStateVec_set_counter {N M c v : ℕ} (regs : List ℕ)
    (hlen : regs.length = N) (hc : c < N) :
    (counterStateVec N M regs).set c v = counterStateVec N M (regs.set c v) := by
  apply List.ext_getElem
  · simp [counterStateVec]
  · intro j hj1 hj2
    by_cases hjc : j = c
    · subst hjc
      simp only [counterStateVec]
      rw [List.getElem_set_self (by simpa [counterStateVec] using hj1),
        List.getElem_append_left (by rw [List.length_ofFn]; exact hc), List.getElem_ofFn,
        list_getD_set_eq (by rw [hlen]; exact hc)]
    · simp only [counterStateVec, List.getElem_set_ne (Ne.symm hjc)]
      by_cases hjN : j < N
      · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hjN),
          List.getElem_append_left (by rw [List.length_ofFn]; exact hjN),
          List.getElem_ofFn, List.getElem_ofFn,
          list_getD_set_ne (Ne.symm hjc)]
      · rw [List.getElem_append_right (by rw [List.length_ofFn]; omega),
          List.getElem_append_right (by rw [List.length_ofFn]; omega)]
        simp only [List.length_ofFn]

private theorem instrEntryVertex_cases {instrs : List CounterInstr} {pc v : ℕ}
    (h : instrEntryVertex instrs pc = v) :
    (instrs[pc]? = some .halt ∧ v = 0) ∨
    (instrs[pc]? = none ∧ v = 1) ∨
    (pc < instrs.length ∧ v = 10 + 7 * pc) := by
  unfold instrEntryVertex at h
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

/-- Soundness invariant linking reachable `Inc-Dec-JZ` configurations to reachable counter-machine
configurations. -/
private inductive JZSimInv (P : CounterProblem) : SysConfig ℕ → Prop
  | atInstr (cfg : CounterConfig)
      (hr : CounterReaches P.machine.instrs P.initConfig cfg)
      (hlen : cfg.regs.length = P.machine.numCounters) :
      JZSimInv P ⟨counterStateVec P.machine.numCounters P.machine.instrs.length cfg.regs,
        instrEntryVertex P.machine.instrs cfg.pc⟩
  | afterF (cfg : CounterConfig) (c off : ℕ) (hcN : c < P.machine.numCounters)
      (hoff : off < 3)
      (hr : CounterReaches P.machine.instrs P.initConfig cfg)
      (hlen : cfg.regs.length = P.machine.numCounters)
      (hpc : (off = 0 ∧ P.machine.instrs[cfg.pc]? = some (.inc c)) ∨
             (off = 1 ∧ P.machine.instrs[cfg.pc]? = some (.dec c)) ∨
             (off = 2 ∧ ∃ tgt, P.machine.instrs[cfg.pc]? = some (.jz c tgt))) :
      JZSimInv P ⟨(counterStateVec P.machine.numCounters P.machine.instrs.length cfg.regs).set
        (P.machine.numCounters + 3 * cfg.pc) 1,
        10 + 7 * P.machine.instrs.length + 3 * c + off⟩
  | afterCounter (cfg cfg' : CounterConfig) (branch : Bool)
      (hr : CounterReaches P.machine.instrs P.initConfig cfg)
      (hlen : cfg.regs.length = P.machine.numCounters)
      (hstep : stepCounter P.machine.instrs cfg = some cfg')
      (hok : branch = false → cfg'.pc = cfg.pc + 1)
      (hjz : branch = true → ∃ c tgt, P.machine.instrs[cfg.pc]? = some (.jz c tgt) ∧
        cfg'.pc = tgt) :
      JZSimInv P ⟨(counterStateVec P.machine.numCounters P.machine.instrs.length cfg'.regs).set
        (P.machine.numCounters + 3 * cfg.pc) 1,
        if branch then vDec1 else vDec0⟩
  | inDec (cfg cfg' : CounterConfig) (branch : Bool) (phase : Fin 4)
      (hr : CounterReaches P.machine.instrs P.initConfig cfg)
      (hlen : cfg.regs.length = P.machine.numCounters)
      (hstep : stepCounter P.machine.instrs cfg = some cfg')
      (hok : branch = false → cfg'.pc = cfg.pc + 1)
      (hjz : branch = true → ∃ c tgt, P.machine.instrs[cfg.pc]? = some (.jz c tgt) ∧
        cfg'.pc = tgt) :
      JZSimInv P ⟨((counterStateVec P.machine.numCounters P.machine.instrs.length cfg'.regs).set
        (P.machine.numCounters + 3 * cfg.pc) (if phase.1 ≤ 1 then 1 else 0)).set
        (P.machine.numCounters + 3 * cfg.pc + (if branch then 2 else 1)) 1,
        10 + 7 * cfg.pc + (if phase.1 = 3 ∧ branch then 5 else phase.1 + 1)⟩
  | aboutToTrap (s : List ℕ) (i : ℕ) (hi : i < P.machine.instrs.length)
      (hzero : s[P.machine.numCounters + 3 * i]? = some 0) :
      JZSimInv P ⟨s, 10 + 7 * i + 1⟩
  | trap (s : List ℕ) : JZSimInv P ⟨s, vTrap⟩

private theorem list_set_restore2 {α : Type*} (l : List α) {i j : ℕ} (hij : i ≠ j)
    (a b a₀ b₀ : α) (ha : l[i]? = some a₀) (hb : l[j]? = some b₀) :
    (((l.set i a).set j b).set i a₀).set j b₀ = l := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    by_cases hkj : k = j
    · subst hkj
      rw [List.getElem_set_self (by simpa using hk1)]
      exact (List.getElem?_eq_some_iff.1 hb).2.symm
    · rw [List.getElem_set_ne (Ne.symm hkj)]
      by_cases hki : k = i
      · subst hki
        rw [List.getElem_set_self (by simpa using hk1)]
        exact (List.getElem?_eq_some_iff.1 ha).2.symm
      · rw [List.getElem_set_ne (Ne.symm hki), List.getElem_set_ne (Ne.symm hkj),
          List.getElem_set_ne (Ne.symm hki)]

private theorem compileCounterToIncDecJZ_complete (P : CounterProblem) :
    CounterHalts P → GadgetReach incDecJZ (compileCounterToIncDecJZ P) := by
  rintro ⟨haltCfg, hreach, hhalt⟩
  let prob := compileCounterToIncDecJZ P
  let sys := prob.system
  let N := P.machine.numCounters
  let M := P.machine.instrs.length
  have stepSim : ∀ cfg cfg' : CounterConfig,
      cfg.regs.length = N →
      stepCounter P.machine.instrs cfg = some cfg' →
      SysReaches incDecJZ sys
        ⟨counterStateVec N M cfg.regs, instrEntryVertex P.machine.instrs cfg.pc⟩
        ⟨counterStateVec N M cfg'.regs, instrEntryVertex P.machine.instrs cfg'.pc⟩ := by
    intro cfg cfg' hlen hst
    have hpc_lt : cfg.pc < M := by
      by_contra hge
      have hnone : P.machine.instrs[cfg.pc]? = none := List.getElem?_eq_none (by omega)
      simp [stepCounter_eq, hnone] at hst
    obtain ⟨hF, hG, hH⟩ := instrGads_getElem? P.machine.instrs N cfg.pc hpc_lt
    have hgF : sys.gadgets[N + 3 * cfg.pc]? =
        some (mkInstrF P.machine.instrs N cfg.pc (P.machine.instrs[cfg.pc]?.getD .halt)) := by
      dsimp only [sys, prob, compileCounterToIncDecJZ, N]
      rw [List.getElem?_append_right (by rw [List.length_map, List.length_range]; omega),
        List.length_map, List.length_range, Nat.add_sub_cancel_left]
      exact hF
    have hgG : sys.gadgets[N + 3 * cfg.pc + 1]? =
        some (mkInstrG P.machine.instrs cfg.pc) := by
      dsimp only [sys, prob, compileCounterToIncDecJZ, N]
      rw [Nat.add_assoc, List.getElem?_append_right
        (by rw [List.length_map, List.length_range]; omega),
        List.length_map, List.length_range, Nat.add_sub_cancel_left]
      exact hG
    have hgH : sys.gadgets[N + 3 * cfg.pc + 2]? =
        some (mkInstrH P.machine.instrs cfg.pc (P.machine.instrs[cfg.pc]?.getD .halt)) := by
      dsimp only [sys, prob, compileCounterToIncDecJZ, N]
      rw [Nat.add_assoc, List.getElem?_append_right
        (by rw [List.length_map, List.length_range]; omega),
        List.length_map, List.length_range, Nat.add_sub_cancel_left]
      exact hH
    have hsF : (counterStateVec N M cfg.regs)[N + 3 * cfg.pc]? = some 0 :=
      counterStateVec_getElem?_instr _ (by omega)
    have finishDec0 : ∀ regs' : List ℕ,
        SysReaches incDecJZ sys ⟨(counterStateVec N M regs').set (N + 3 * cfg.pc) 1, vDec0⟩
          ⟨counterStateVec N M regs', instrEntryVertex P.machine.instrs (cfg.pc + 1)⟩ := by
      intro regs'
      have hsG : ((counterStateVec N M regs').set (N + 3 * cfg.pc) 1)[N + 3 * cfg.pc + 1]? =
          some 0 := by
        rw [List.getElem?_set_ne (by omega), Nat.add_assoc]
        exact counterStateVec_getElem?_instr _ (by omega)
      have hsF1 : (((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set
          (N + 3 * cfg.pc + 1) 1)[N + 3 * cfg.pc]? = some 1 := by
        rw [List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by rw [counterStateVec_length]; omega)]
      have s1 := SystemStep.gadget hgG hsG (incDecJZ.inc 0)
      have s2 := SystemStep.gadget hgF hsF1 (incDecJZ.jzNZ 0)
      have hF1_id : ((((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set
          (N + 3 * cfg.pc + 1) 1).set (N + 3 * cfg.pc) 1) =
          ((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set (N + 3 * cfg.pc + 1) 1 :=
        list_set_getD_eq (by rw [List.length_set, List.length_set, counterStateVec_length]; omega)
          (by rw [List.getD_eq_getElem?_getD, hsF1]; rfl)
      have s3 := SystemStep.gadget hgF hsF1 (incDecJZ.dec 1)
      have hsG1 : (((((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set
          (N + 3 * cfg.pc + 1) 1).set (N + 3 * cfg.pc) 0))[N + 3 * cfg.pc + 1]? = some 1 := by
        rw [List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by rw [List.length_set, counterStateVec_length]; omega)]
      have s4 := SystemStep.gadget hgG hsG1 (incDecJZ.jzNZ 0)
      have hG1_id : ((((((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set
          (N + 3 * cfg.pc + 1) 1).set (N + 3 * cfg.pc) 0)).set (N + 3 * cfg.pc + 1) 1) =
          ((((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set
            (N + 3 * cfg.pc + 1) 1).set (N + 3 * cfg.pc) 0) :=
        list_set_getD_eq
          (by rw [List.length_set, List.length_set, List.length_set, counterStateVec_length]; omega)
          (by rw [List.getD_eq_getElem?_getD, hsG1]; rfl)
      have s5 := SystemStep.gadget hgG hsG1 (incDecJZ.dec 1)
      have hclean : ((((((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set
          (N + 3 * cfg.pc + 1) 1).set (N + 3 * cfg.pc) 0)).set
          (N + 3 * cfg.pc + 1) 0) = counterStateVec N M regs' := by
        apply list_set_restore2 (counterStateVec N M regs') (by omega) 1 1 0 0
          (counterStateVec_getElem?_instr _ (by omega))
        rw [Nat.add_assoc]
        exact counterStateVec_getElem?_instr _ (by omega)
      dsimp only [mkInstrF, mkInstrG] at s1 s2 s3 s4 s5
      change SystemStep incDecJZ sys _ ⟨((((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set
        (N + 3 * cfg.pc + 1) 1).set (N + 3 * cfg.pc) 1), _⟩ at s2
      rw [hF1_id] at s2
      change SystemStep incDecJZ sys _ ⟨(((((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set
        (N + 3 * cfg.pc + 1) 1).set (N + 3 * cfg.pc) 0).set (N + 3 * cfg.pc + 1) 1), _⟩ at s4
      rw [hG1_id] at s4
      rw [hclean] at s5
      exact Relation.ReflTransGen.head s1 (Relation.ReflTransGen.head s2
        (Relation.ReflTransGen.head s3 (Relation.ReflTransGen.head s4
          (Relation.ReflTransGen.single s5))))
    have finishDec1 : ∀ c tgt (regs' : List ℕ)
        (hins : P.machine.instrs[cfg.pc]? = some (.jz c tgt)),
        SysReaches incDecJZ sys ⟨(counterStateVec N M regs').set (N + 3 * cfg.pc) 1, vDec1⟩
          ⟨counterStateVec N M regs', instrEntryVertex P.machine.instrs tgt⟩ := by
      intro c tgt regs' hins
      have hsH : ((counterStateVec N M regs').set (N + 3 * cfg.pc) 1)[N + 3 * cfg.pc + 2]? =
          some 0 := by
        rw [List.getElem?_set_ne (by omega), Nat.add_assoc]
        exact counterStateVec_getElem?_instr _ (by omega)
      have hsF1 : (((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set
          (N + 3 * cfg.pc + 2) 1)[N + 3 * cfg.pc]? = some 1 := by
        rw [List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by rw [counterStateVec_length]; omega)]
      have s1 := SystemStep.gadget hgH hsH (incDecJZ.inc 0)
      have s2 := SystemStep.gadget hgF hsF1 (incDecJZ.jzNZ 0)
      have hF1_id : ((((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set
          (N + 3 * cfg.pc + 2) 1).set (N + 3 * cfg.pc) 1) =
          ((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set (N + 3 * cfg.pc + 2) 1 :=
        list_set_getD_eq (by rw [List.length_set, List.length_set, counterStateVec_length]; omega)
          (by rw [List.getD_eq_getElem?_getD, hsF1]; rfl)
      have s3 := SystemStep.gadget hgF hsF1 (incDecJZ.dec 1)
      have hsH1 : (((((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set
          (N + 3 * cfg.pc + 2) 1).set (N + 3 * cfg.pc) 0))[N + 3 * cfg.pc + 2]? = some 1 := by
        rw [List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by rw [List.length_set, counterStateVec_length]; omega)]
      have s4 := SystemStep.gadget hgH hsH1 (incDecJZ.jzNZ 0)
      have hH1_id : ((((((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set
          (N + 3 * cfg.pc + 2) 1).set (N + 3 * cfg.pc) 0)).set (N + 3 * cfg.pc + 2) 1) =
          ((((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set
            (N + 3 * cfg.pc + 2) 1).set (N + 3 * cfg.pc) 0) :=
        list_set_getD_eq
          (by rw [List.length_set, List.length_set, List.length_set, counterStateVec_length]; omega)
          (by rw [List.getD_eq_getElem?_getD, hsH1]; rfl)
      have s5 := SystemStep.gadget hgH hsH1 (incDecJZ.dec 1)
      have hclean : ((((((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set
          (N + 3 * cfg.pc + 2) 1).set (N + 3 * cfg.pc) 0)).set
          (N + 3 * cfg.pc + 2) 0) = counterStateVec N M regs' := by
        apply list_set_restore2 (counterStateVec N M regs') (by omega) 1 1 0 0
          (counterStateVec_getElem?_instr _ (by omega))
        rw [Nat.add_assoc]
        exact counterStateVec_getElem?_instr _ (by omega)
      dsimp only [mkInstrF, mkInstrH] at s1 s2 s3 s4 s5
      simp only [hins, Option.getD_some, instrHOut] at s1 s2 s3 s4 s5
      change SystemStep incDecJZ sys _ ⟨((((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set
        (N + 3 * cfg.pc + 2) 1).set (N + 3 * cfg.pc) 1), _⟩ at s2
      rw [hF1_id] at s2
      change SystemStep incDecJZ sys _ ⟨(((((counterStateVec N M regs').set (N + 3 * cfg.pc) 1).set
        (N + 3 * cfg.pc + 2) 1).set (N + 3 * cfg.pc) 0).set (N + 3 * cfg.pc + 2) 1), _⟩ at s4
      rw [hH1_id] at s4
      rw [hclean] at s5
      exact Relation.ReflTransGen.head s1 (Relation.ReflTransGen.head s2
        (Relation.ReflTransGen.head s3 (Relation.ReflTransGen.head s4
          (Relation.ReflTransGen.single s5))))
    cases hins : P.machine.instrs[cfg.pc]? with
    | none => simp [stepCounter_eq, hins] at hst
    | some ins =>
      cases ins with
      | halt => simp [stepCounter_eq, hins] at hst
      | inc c =>
        simp only [stepCounter_inc hins, Option.some.injEq] at hst
        subst hst
        have sf := SystemStep.gadget hgF hsF (incDecJZ.inc 0)
        simp only [mkInstrF, instrFIn, instrFOut, hins, Option.getD_some,
          instrEntryVertex] at sf ⊢
        by_cases hcN : c < N
        · simp only [hcN, ↓reduceIte] at sf
          have hgc : sys.gadgets[c]? = some (mkCounterJZ M (P.init.getD c 0) c) := by
            dsimp only [sys, prob, compileCounterToIncDecJZ]
            rw [List.getElem?_append_left (by rw [List.length_map, List.length_range]; exact hcN),
              List.getElem?_map, List.getElem?_range hcN]
            rfl
          have hsc : ((counterStateVec N M cfg.regs).set (N + 3 * cfg.pc) 1)[c]? =
              some (cfg.regs.getD c 0) := by
            rw [List.getElem?_set_ne (by omega)]
            exact counterStateVec_getElem?_counter _ hcN
          have sc := SystemStep.gadget hgc hsc (incDecJZ.inc (cfg.regs.getD c 0))
          dsimp [mkCounterJZ] at sc
          rw [List.set_comm _ _ (by omega : N + 3 * cfg.pc ≠ c),
            counterStateVec_set_counter _ hlen hcN] at sc
          exact Relation.ReflTransGen.head sf (Relation.ReflTransGen.head sc (finishDec0 _))
        · have hnoop : cfg.regs.set c (cfg.regs.getD c 0 + 1) = cfg.regs := by
            apply List.ext_getElem
            · simp
            · intro j hj1 hj2
              rw [List.getElem_set_ne (by rw [hlen] at hj2; omega)]
          rw [hnoop]
          simp only [hcN, ↓reduceIte] at sf
          exact Relation.ReflTransGen.head sf (finishDec0 _)
      | dec c =>
        simp only [stepCounter_dec hins, Option.some.injEq] at hst
        subst hst
        have sf := SystemStep.gadget hgF hsF (incDecJZ.inc 0)
        simp only [mkInstrF, instrFIn, instrFOut, hins, Option.getD_some,
          instrEntryVertex] at sf ⊢
        by_cases hcN : c < N
        · simp only [hcN, ↓reduceIte] at sf
          have hgc : sys.gadgets[c]? = some (mkCounterJZ M (P.init.getD c 0) c) := by
            dsimp only [sys, prob, compileCounterToIncDecJZ]
            rw [List.getElem?_append_left (by rw [List.length_map, List.length_range]; exact hcN),
              List.getElem?_map, List.getElem?_range hcN]
            rfl
          have hsc : ((counterStateVec N M cfg.regs).set (N + 3 * cfg.pc) 1)[c]? =
              some (cfg.regs.getD c 0) := by
            rw [List.getElem?_set_ne (by omega)]
            exact counterStateVec_getElem?_counter _ hcN
          have sc := SystemStep.gadget hgc hsc (incDecJZ.dec (cfg.regs.getD c 0))
          dsimp [mkCounterJZ] at sc
          rw [List.set_comm _ _ (by omega : N + 3 * cfg.pc ≠ c),
            counterStateVec_set_counter _ hlen hcN] at sc
          exact Relation.ReflTransGen.head sf (Relation.ReflTransGen.head sc (finishDec0 _))
        · have hnoop : cfg.regs.set c (cfg.regs.getD c 0 - 1) = cfg.regs := by
            apply List.ext_getElem
            · simp
            · intro j hj1 hj2
              rw [List.getElem_set_ne (by rw [hlen] at hj2; omega)]
          rw [hnoop]
          simp only [hcN, ↓reduceIte] at sf
          exact Relation.ReflTransGen.head sf (finishDec0 _)
      | jz c tgt =>
        simp only [stepCounter_jz hins] at hst
        have sf := SystemStep.gadget hgF hsF (incDecJZ.inc 0)
        simp only [mkInstrF, instrFIn, instrFOut, hins, Option.getD_some,
          instrEntryVertex] at sf ⊢
        by_cases hcN : c < N
        · simp only [hcN, ↓reduceIte] at sf
          have hgc : sys.gadgets[c]? = some (mkCounterJZ M (P.init.getD c 0) c) := by
            dsimp only [sys, prob, compileCounterToIncDecJZ]
            rw [List.getElem?_append_left (by rw [List.length_map, List.length_range]; exact hcN),
              List.getElem?_map, List.getElem?_range hcN]
            rfl
          have hsc : ((counterStateVec N M cfg.regs).set (N + 3 * cfg.pc) 1)[c]? =
              some (cfg.regs.getD c 0) := by
            rw [List.getElem?_set_ne (by omega)]
            exact counterStateVec_getElem?_counter _ hcN
          by_cases hcz : cfg.regs.getD c 0 = 0
          · simp only [hcz, ↓reduceIte, Option.some.injEq] at hst
            subst hst
            have sc := SystemStep.gadget hgc (by rw [hsc, hcz]) incDecJZ.jzZero
            dsimp [mkCounterJZ] at sc
            rw [list_set_getD_eq (i := c) (by rw [List.length_set, counterStateVec_length]; omega)
              (by rw [List.getD_eq_getElem?_getD, hsc, hcz]; rfl)] at sc
            exact Relation.ReflTransGen.head sf
              (Relation.ReflTransGen.head sc (finishDec1 c tgt cfg.regs hins))
          · simp only [hcz, ↓reduceIte, Option.some.injEq] at hst
            subst hst
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcz
            have sc := SystemStep.gadget hgc (by rw [hsc, hm]) (incDecJZ.jzNZ m)
            dsimp [mkCounterJZ] at sc
            rw [list_set_getD_eq (i := c) (by rw [List.length_set, counterStateVec_length]; omega)
              (by rw [List.getD_eq_getElem?_getD, hsc, hm]; rfl)] at sc
            exact Relation.ReflTransGen.head sf (Relation.ReflTransGen.head sc (finishDec0 _))
        · have hcz : cfg.regs.getD c 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; omega)]
            rfl
          simp only [hcz, ↓reduceIte, Option.some.injEq] at hst
          subst hst
          simp only [hcN, ↓reduceIte] at sf
          exact Relation.ReflTransGen.head sf (finishDec1 c tgt cfg.regs hins)
  have aux : ∀ cfg, CounterReaches P.machine.instrs P.initConfig cfg →
      cfg.regs.length = N ∧
      SysReaches incDecJZ sys (prob.system.initConfig prob.start)
        ⟨counterStateVec N M cfg.regs, instrEntryVertex P.machine.instrs cfg.pc⟩ := by
    intro cfg hr
    induction hr with
    | refl =>
      refine ⟨by simp [N, CounterProblem.initConfig_eq], ?_⟩
      change SysReaches incDecJZ sys
        ⟨(compileCounterToIncDecJZ P).system.gadgets.map GadgetInst.init,
          instrEntryVertex P.machine.instrs 0⟩ _
      rw [counterStateVec_init P]
      exact Relation.ReflTransGen.refl
    | @tail b d _ hbd ih =>
      obtain ⟨hlenb, hrb⟩ := ih
      have hlend : d.regs.length = N := by
        rw [← hlenb]
        cases hbi : P.machine.instrs[b.pc]? with
        | none => simp [stepCounter_eq, hbi] at hbd
        | some ins =>
          cases ins with
          | inc c => rw [stepCounter_inc hbi, Option.some.injEq] at hbd; subst hbd; simp
          | dec c => rw [stepCounter_dec hbi, Option.some.injEq] at hbd; subst hbd; simp
          | jz c tgt => rw [stepCounter_jz hbi] at hbd; split_ifs at hbd <;> cases hbd <;> rfl
          | halt => simp [stepCounter_eq, hbi] at hbd
      exact ⟨hlend, Relation.ReflTransGen.trans hrb (stepSim b d hlenb hbd)⟩
  obtain ⟨_, hrFinal⟩ := aux haltCfg hreach
  refine ⟨counterStateVec N M haltCfg.regs, ?_⟩
  dsimp only [prob, sys, compileCounterToIncDecJZ] at hrFinal ⊢
  simpa [instrEntryVertex, hhalt] using hrFinal

private theorem compileCounterToIncDecJZ_gadget_at (P : CounterProblem) {k : ℕ}
    {g : GadgetInst ℕ IncDecJZLoc}
    (hgk : (compileCounterToIncDecJZ P).system.gadgets[k]? = some g) :
    (k < P.machine.numCounters ∧
      g = mkCounterJZ P.machine.instrs.length (P.init.getD k 0) k) ∨
    (∃ i < P.machine.instrs.length,
      (k = P.machine.numCounters + 3 * i ∧
        g = mkInstrF P.machine.instrs P.machine.numCounters i
          (P.machine.instrs[i]?.getD .halt)) ∨
      (k = P.machine.numCounters + 3 * i + 1 ∧ g = mkInstrG P.machine.instrs i) ∨
      (k = P.machine.numCounters + 3 * i + 2 ∧
        g = mkInstrH P.machine.instrs i (P.machine.instrs[i]?.getD .halt))) := by
  let N := P.machine.numCounters
  let M := P.machine.instrs.length
  have hklt : k < (compileCounterToIncDecJZ P).system.gadgets.length :=
    (List.getElem?_eq_some_iff.1 hgk).1
  have hlen : (compileCounterToIncDecJZ P).system.gadgets.length = N + 3 * M := by
    dsimp only [compileCounterToIncDecJZ]
    rw [List.length_append, List.length_map, List.length_range, instrGads_length]
  rw [hlen] at hklt
  by_cases hkN : k < N
  · refine Or.inl ⟨hkN, ?_⟩
    dsimp only [compileCounterToIncDecJZ] at hgk
    rw [List.getElem?_append_left (by rw [List.length_map, List.length_range]; exact hkN),
      List.getElem?_map, List.getElem?_range hkN] at hgk
    cases hgk; rfl
  · refine Or.inr ⟨(k - N) / 3, by omega, ?_⟩
    obtain ⟨hF, hG0, hH⟩ := instrGads_getElem? P.machine.instrs N ((k - N) / 3) (by omega)
    dsimp only [compileCounterToIncDecJZ] at hgk
    rw [List.getElem?_append_right (by rw [List.length_map, List.length_range]; omega),
      List.length_map, List.length_range] at hgk
    have hm : (k - N) % 3 = 0 ∨ (k - N) % 3 = 1 ∨ (k - N) % 3 = 2 := by omega
    have hdiv : k - N = 3 * ((k - N) / 3) + (k - N) % 3 := by omega
    rcases hm with h0 | h1 | h2
    · left
      refine ⟨by omega, ?_⟩
      rw [h0] at hdiv
      rw [hdiv, Nat.add_zero, hF] at hgk
      exact Option.some.inj hgk.symm
    · right; left
      refine ⟨by omega, ?_⟩
      rw [h1] at hdiv
      rw [hdiv, hG0] at hgk
      exact Option.some.inj hgk.symm
    · right; right
      refine ⟨by omega, ?_⟩
      rw [h2] at hdiv
      rw [hdiv, hH] at hgk
      exact Option.some.inj hgk.symm

private theorem stepCounter_preserves_len {instrs : List CounterInstr} {a b : CounterConfig}
    (h : stepCounter instrs a = some b) : b.regs.length = a.regs.length := by
  cases hi : instrs[a.pc]? with
  | none => simp [stepCounter_eq, hi] at h
  | some ins =>
    cases ins with
    | inc c => rw [stepCounter_inc hi, Option.some.injEq] at h; subst h; simp
    | dec c => rw [stepCounter_dec hi, Option.some.injEq] at h; subst h; simp
    | jz c tgt => rw [stepCounter_jz hi] at h; split_ifs at h <;> cases h <;> rfl
    | halt => simp [stepCounter_eq, hi] at h

private def HiddenEq (a b : ℕ) : Prop := a = b

private theorem compileCounterToIncDecJZ_sound (P : CounterProblem) :
    GadgetReach incDecJZ (compileCounterToIncDecJZ P) → CounterHalts P := by
  rintro ⟨sfin, hreach⟩
  let prob := compileCounterToIncDecJZ P
  let sys := prob.system
  let N := P.machine.numCounters
  let M := P.machine.instrs.length
  have hinitInv : JZSimInv P (prob.system.initConfig prob.start) := by
    dsimp only [prob]; simp only [System.initConfig_eq]
    rw [counterStateVec_init P]
    exact JZSimInv.atInstr P.initConfig Relation.ReflTransGen.refl
      (by simp [CounterProblem.initConfig_eq])
  have hstep_pres : ∀ a b : SysConfig ℕ,
      JZSimInv P a → SystemStep incDecJZ sys a b → JZSimInv P b := by
    intro a b ha hstep
    cases hstep with
    | wireFwd hmem => cases hmem
    | wireBwd hmem => cases hmem
    | @gadget s k g x y q r hgk hsk hG =>
      obtain ⟨v, hv, ha'⟩ : ∃ v, HiddenEq v (g.port x) ∧ JZSimInv P ⟨s, v⟩ := ⟨_, rfl, ha⟩
      rcases compileCounterToIncDecJZ_gadget_at P hgk with
        ⟨hkN, rfl⟩ | ⟨i, hiM, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · -- Counter gadget `k < N`: only active in `afterF`
        cases ha' with
        | trap =>
          cases hG <;> dsimp [HiddenEq, mkCounterJZ, vTrap] at hv <;> omega
        | aboutToTrap _ i hi _ =>
          cases hG <;> dsimp [HiddenEq, mkCounterJZ] at hv <;> omega
        | inDec cfg _ _ phase _ _ hstep _ _ =>
          have hpc_lt : cfg.pc < M := by
            by_contra hge
            rw [stepCounter_eq, List.getElem?_eq_none (Nat.not_lt.1 hge)] at hstep
            cases hstep
          have := phase.isLt
          cases hG <;> dsimp [HiddenEq, mkCounterJZ] at hv <;> split_ifs at hv <;> omega
        | afterCounter =>
          rename_i branch _ _ _ _ _
          cases hG <;> dsimp [HiddenEq, mkCounterJZ, vDec0, vDec1] at hv <;>
            cases branch <;> simp at hv <;> omega
        | atInstr cfg _ _ =>
          cases hG <;> dsimp [HiddenEq, mkCounterJZ] at hv <;>
            · rcases instrEntryVertex_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
        | afterF cfg c off hcN hoff hr hlen hpc =>
          have hq_val : q = cfg.regs.getD k 0 := by
            rw [List.getElem?_set_ne (by omega), counterStateVec_getElem?_counter _ hkN] at hsk
            cases hsk; rfl
          cases hG with
          | inc =>
            subst hq_val
            dsimp [HiddenEq, mkCounterJZ] at hv hsk ⊢
            have hkc : k = c := by omega
            have hoff0 : off = 0 := by omega
            subst hkc hoff0
            rcases hpc with ⟨_, hpc⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
            · rw [List.set_comm _ _ (by omega : N + 3 * cfg.pc ≠ k),
                counterStateVec_set_counter _ hlen hkN]
              exact JZSimInv.afterCounter cfg ⟨cfg.pc + 1, cfg.regs.set k (cfg.regs.getD k 0 + 1)⟩
                false hr hlen (by simp [stepCounter_eq, hpc]) (fun _ => rfl) (fun h => by cases h)
            all_goals cases hbad
          | dec =>
            subst hq_val
            dsimp [HiddenEq, mkCounterJZ] at hv hsk ⊢
            have hkc : k = c := by omega
            have hoff1 : off = 1 := by omega
            subst hkc hoff1
            rcases hpc with ⟨hbad, _⟩ | ⟨_, hpc⟩ | ⟨hbad, _⟩
            · cases hbad
            · rw [List.set_comm _ _ (by omega : N + 3 * cfg.pc ≠ k),
                counterStateVec_set_counter _ hlen hkN]
              exact JZSimInv.afterCounter cfg ⟨cfg.pc + 1, cfg.regs.set k (cfg.regs.getD k 0 - 1)⟩
                false hr hlen (by simp [stepCounter_eq, hpc]) (fun _ => rfl) (fun h => by cases h)
            · cases hbad
          | jzZero =>
            dsimp [HiddenEq, mkCounterJZ, vDec1] at hv hsk ⊢
            have hkc : k = c := by omega
            have hoff2 : off = 2 := by omega
            subst hkc hoff2
            rcases hpc with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, tgt, hpc⟩
            · cases hbad
            · cases hbad
            · have hcz : cfg.regs[k]?.getD 0 = 0 := by
                simpa [List.getD_eq_getElem?_getD] using hq_val.symm
              rw [list_set_getD_eq (i := k) (by rw [List.length_set, counterStateVec_length]; omega)
                (by rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                  counterStateVec_getElem?_counter _ hkN]; simp [List.getD_eq_getElem?_getD, hcz])]
              exact JZSimInv.afterCounter cfg ⟨tgt, cfg.regs⟩ true hr hlen
                (by simp [stepCounter_eq, hpc, hcz]) (fun h => by cases h)
                (fun _ => ⟨k, tgt, hpc, rfl⟩)
          | jzNZ m =>
            dsimp [HiddenEq, mkCounterJZ, vDec0] at hv hsk ⊢
            have hkc : k = c := by omega
            have hoff2 : off = 2 := by omega
            subst hkc hoff2
            rcases hpc with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, tgt, hpc⟩
            · cases hbad
            · cases hbad
            · have hqnz : cfg.regs.getD k 0 = m + 1 := hq_val.symm
              have hcnz : cfg.regs[k]?.getD 0 ≠ 0 := by
                rw [← List.getD_eq_getElem?_getD]; omega
              rw [list_set_getD_eq (i := k) (by rw [List.length_set, counterStateVec_length]; omega)
                (by rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                  counterStateVec_getElem?_counter _ hkN]; dsimp; exact hqnz)]
              exact JZSimInv.afterCounter cfg ⟨cfg.pc + 1, cfg.regs⟩ false hr hlen
                (by simp [stepCounter_eq, hpc, hcnz]) (fun _ => rfl) (fun h => by cases h)
      · -- `F_i`
        cases ha' with
        | trap =>
          cases hG <;> dsimp [HiddenEq, mkInstrF, instrFIn, instrFOut, vTrap] at hv hsk ⊢
          · cases hdi : P.machine.instrs[i]?.getD .halt <;>
              simp only [hdi] at hv ⊢ <;> try omega
            exact JZSimInv.trap _
          · omega
          · omega
          · omega
        | afterF cfg c off hcN hoff hr hlen hpc =>
          cases hG <;> dsimp [HiddenEq, mkInstrF, instrFIn, instrFOut, vTrap] at hv hsk ⊢
          · cases hdi : P.machine.instrs[i]?.getD .halt <;>
              simp only [hdi] at hv <;> omega
          · omega
          · omega
          · omega
        | afterCounter cfg cfg' branch _ _ _ _ _ =>
          cases hG <;>
            dsimp [HiddenEq, mkInstrF, instrFIn, instrFOut, vDec0, vDec1, vTrap] at hv hsk ⊢
          · cases hdi : P.machine.instrs[i]?.getD .halt <;> cases branch <;>
              simp only [hdi] at hv <;> simp at hv <;> omega
          all_goals cases branch <;> simp at hv <;> omega
        | aboutToTrap s j hj hzero =>
          cases hG with
          | inc =>
            dsimp [HiddenEq, mkInstrF, instrFIn, instrFOut, vTrap] at hv hsk ⊢
            cases hdi : P.machine.instrs[i]?.getD .halt <;>
              simp only [hdi] at hv <;> omega
          | dec => dsimp [HiddenEq, mkInstrF] at hv hsk ⊢; omega
          | jzZero => exact JZSimInv.trap _
          | jzNZ m =>
            dsimp [HiddenEq, mkInstrF] at hv hsk ⊢
            have hij : i = j := by omega
            subst hij
            rw [hzero] at hsk
            cases hsk
        | atInstr cfg hr hlen =>
          have hq0 : q = 0 := by
            rw [counterStateVec_getElem?_instr _ (by omega : 3 * i < 3 * M)] at hsk
            cases hsk; rfl
          subst hq0
          cases hG with
          | inc =>
            dsimp [HiddenEq, mkInstrF, instrFIn, instrFOut] at hv hsk ⊢
            rcases hins : P.machine.instrs[i]? with _ | ins
            · exact False.elim (Nat.not_le.2 hiM (List.getElem?_eq_none_iff.1 hins))
            · rw [hins] at hv
              cases ins with
              | halt => exact JZSimInv.trap _
              | inc c =>
                dsimp at hv ⊢
                have hic : i = cfg.pc := by
                  rcases instrEntryVertex_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
                subst hic
                by_cases hcN : c < P.machine.numCounters
                · simpa [hcN] using JZSimInv.afterF cfg c 0 hcN (by decide) hr hlen
                    (Or.inl ⟨rfl, hins⟩)
                · have hnoop : cfg.regs.set c (cfg.regs[c]?.getD 0 + 1) = cfg.regs := by
                    apply List.ext_getElem
                    · simp
                    · intro j hj1 hj2
                      rw [List.getElem_set_ne (by rw [hlen] at hj2; omega)]
                  have hst : stepCounter P.machine.instrs cfg = some ⟨cfg.pc + 1, cfg.regs⟩ := by
                    simp [stepCounter_eq, hins, hnoop]
                  simpa [hcN] using JZSimInv.afterCounter cfg ⟨cfg.pc + 1, cfg.regs⟩ false hr hlen
                    hst (fun _ => rfl) (fun h => by cases h)
              | dec c =>
                dsimp at hv ⊢
                have hic : i = cfg.pc := by
                  rcases instrEntryVertex_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
                subst hic
                by_cases hcN : c < P.machine.numCounters
                · simpa [hcN] using JZSimInv.afterF cfg c 1 hcN (by decide) hr hlen
                    (Or.inr (Or.inl ⟨rfl, hins⟩))
                · have hnoop : cfg.regs.set c (cfg.regs[c]?.getD 0 - 1) = cfg.regs := by
                    apply List.ext_getElem
                    · simp
                    · intro j hj1 hj2
                      rw [List.getElem_set_ne (by rw [hlen] at hj2; omega)]
                  have hst : stepCounter P.machine.instrs cfg = some ⟨cfg.pc + 1, cfg.regs⟩ := by
                    simp [stepCounter_eq, hins, hnoop]
                  simpa [hcN] using JZSimInv.afterCounter cfg ⟨cfg.pc + 1, cfg.regs⟩ false hr hlen
                    hst (fun _ => rfl) (fun h => by cases h)
              | jz c tgt =>
                dsimp at hv ⊢
                have hic : i = cfg.pc := by
                  rcases instrEntryVertex_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
                subst hic
                by_cases hcN : c < P.machine.numCounters
                · simpa [hcN] using JZSimInv.afterF cfg c 2 hcN (by decide) hr hlen
                    (Or.inr (Or.inr ⟨rfl, tgt, hins⟩))
                · have hcz : cfg.regs[c]?.getD 0 = 0 := by
                    rw [List.getElem?_eq_none (by rw [hlen]; omega)]; rfl
                  have hst : stepCounter P.machine.instrs cfg = some ⟨tgt, cfg.regs⟩ := by
                    simp [stepCounter_eq, hins, hcz]
                  simpa [hcN] using JZSimInv.afterCounter cfg ⟨tgt, cfg.regs⟩ true hr hlen hst
                    (fun h => by cases h) (fun _ => ⟨c, tgt, hins, rfl⟩)
          | dec =>
            dsimp [HiddenEq, mkInstrF] at hv
            rcases instrEntryVertex_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
          | jzZero =>
            dsimp [HiddenEq, mkInstrF] at hv
            rcases instrEntryVertex_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
        | inDec cfg cfg' branch phase hr hlen hstep hok hjz =>
          have hpc_lt : cfg.pc < M := by
            by_contra hge
            rw [stepCounter_eq, List.getElem?_eq_none (Nat.not_lt.1 hge)] at hstep
            cases hstep
          cases branch with
          | false =>
            fin_cases phase <;> cases hG <;>
              dsimp [HiddenEq, mkInstrF, instrFIn, instrFOut, vTrap] at hv hsk ⊢ <;>
              (try (cases hdi : P.machine.instrs[i]?.getD .halt <;>
                simp only [hdi] at hv <;> omega)) <;>
              try omega
            · have hic : i = cfg.pc := by omega
              subst hic
              rw [List.getElem?_set_ne (by omega),
                List.getElem?_set_self (by rw [counterStateVec_length]; omega)] at hsk
              cases hsk
            · have hic : i = cfg.pc := by omega
              subst hic
              rw [List.getElem?_set_ne (by omega),
                List.getElem?_set_self (by rw [counterStateVec_length]; omega)] at hsk
              cases hsk
              rw [List.set_comm _ _ (by omega : N + 3 * cfg.pc + 1 ≠ N + 3 * cfg.pc),
                list_set_getD_eq (i := N + 3 * cfg.pc)
                  (by rw [List.length_set, counterStateVec_length]; omega)
                  (by rw [List.getD_eq_getElem?_getD,
                    List.getElem?_set_self (by rw [counterStateVec_length]; omega)]; rfl)]
              simpa using JZSimInv.inDec cfg cfg' false 1 hr hlen hstep hok hjz
            · have hic : i = cfg.pc := by omega
              subst hic
              rw [List.getElem?_set_ne (by omega),
                List.getElem?_set_self (by rw [counterStateVec_length]; omega)] at hsk
              cases hsk
              rw [List.set_comm _ _ (by omega : N + 3 * cfg.pc + 1 ≠ N + 3 * cfg.pc), List.set_set]
              simpa using JZSimInv.inDec cfg cfg' false 2 hr hlen hstep hok hjz
          | true =>
            fin_cases phase <;> cases hG <;>
              dsimp [HiddenEq, mkInstrF, instrFIn, instrFOut, vTrap] at hv hsk ⊢ <;>
              (try (cases hdi : P.machine.instrs[i]?.getD .halt <;>
                simp only [hdi] at hv <;> omega)) <;>
              try omega
            · have hic : i = cfg.pc := by omega
              subst hic
              rw [List.getElem?_set_ne (by omega),
                List.getElem?_set_self (by rw [counterStateVec_length]; omega)] at hsk
              cases hsk
            · have hic : i = cfg.pc := by omega
              subst hic
              rw [List.getElem?_set_ne (by omega),
                List.getElem?_set_self (by rw [counterStateVec_length]; omega)] at hsk
              cases hsk
              rw [List.set_comm _ _ (by omega : N + 3 * cfg.pc + 2 ≠ N + 3 * cfg.pc),
                list_set_getD_eq (i := N + 3 * cfg.pc)
                  (by rw [List.length_set, counterStateVec_length]; omega)
                  (by rw [List.getD_eq_getElem?_getD,
                    List.getElem?_set_self (by rw [counterStateVec_length]; omega)]; rfl)]
              simpa using JZSimInv.inDec cfg cfg' true 1 hr hlen hstep hok hjz
            · have hic : i = cfg.pc := by omega
              subst hic
              rw [List.getElem?_set_ne (by omega),
                List.getElem?_set_self (by rw [counterStateVec_length]; omega)] at hsk
              cases hsk
              rw [List.set_comm _ _ (by omega : N + 3 * cfg.pc + 2 ≠ N + 3 * cfg.pc), List.set_set]
              simpa using JZSimInv.inDec cfg cfg' true 2 hr hlen hstep hok hjz
      · -- `G_i`
        cases ha' with
        | trap => cases hG <;> dsimp [HiddenEq, mkInstrG, vTrap, vDec0] at hv <;> omega
        | aboutToTrap => cases hG <;> dsimp [HiddenEq, mkInstrG, vDec0] at hv <;> omega
        | afterF => cases hG <;> dsimp [HiddenEq, mkInstrG, vDec0] at hv <;> omega
        | atInstr cfg _ _ =>
          cases hG <;> dsimp [HiddenEq, mkInstrG, vDec0] at hv <;>
            · rcases instrEntryVertex_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
        | afterCounter cfg cfg' branch hr hlen hstep hok hjz =>
          cases branch with
          | true => cases hG <;> dsimp [HiddenEq, mkInstrG, vDec0, vDec1] at hv <;> omega
          | false =>
            cases hG with
            | dec => dsimp [HiddenEq, mkInstrG, vDec0] at hv; omega
            | jzZero => dsimp [HiddenEq, mkInstrG, vDec0] at hv; omega
            | jzNZ => dsimp [HiddenEq, mkInstrG, vDec0] at hv; omega
            | inc =>
              dsimp [HiddenEq, mkInstrG, vDec0] at hv hsk ⊢
              by_cases hic : i = cfg.pc
              · subst hic
                rw [List.getElem?_set_ne (by omega), Nat.add_assoc,
                  counterStateVec_getElem?_instr _ (by omega)] at hsk
                cases hsk
                simpa using JZSimInv.inDec cfg cfg' false 0 hr hlen hstep hok hjz
              · refine JZSimInv.aboutToTrap _ i hiM ?_
                rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                exact counterStateVec_getElem?_instr _ (by omega)
        | inDec cfg cfg' branch phase hr hlen hstep hok hjz =>
          have hpc_lt : cfg.pc < M := by
            by_contra hge
            rw [stepCounter_eq, List.getElem?_eq_none (Nat.not_lt.1 hge)] at hstep
            cases hstep
          cases branch with
          | true =>
            fin_cases phase <;> cases hG <;>
              dsimp [HiddenEq, mkInstrG, vDec0] at hv hsk ⊢ <;> try omega
            · exact JZSimInv.trap _
            · have hic : i = cfg.pc := by omega
              subst hic
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                Nat.add_assoc, counterStateVec_getElem?_instr _ (by omega)] at hsk
              cases hsk
          | false =>
            fin_cases phase <;> cases hG <;>
              dsimp [HiddenEq, mkInstrG, vDec0] at hv hsk ⊢ <;> try omega
            · exact JZSimInv.trap _
            · have hic : i = cfg.pc := by omega
              subst hic
              rw [List.getElem?_set_self
                  (by rw [List.length_set, counterStateVec_length]; omega)] at hsk
              cases hsk
              rw [list_set_getD_eq (i := N + 3 * cfg.pc + 1)
                  (by rw [List.length_set, List.length_set, counterStateVec_length]; omega)
                  (by rw [List.getD_eq_getElem?_getD, List.getElem?_set_self
                      (by rw [List.length_set, counterStateVec_length]; omega)]; rfl)]
              simpa using JZSimInv.inDec cfg cfg' false 3 hr hlen hstep hok hjz
            · have hic : i = cfg.pc := by omega
              subst hic
              rw [List.getElem?_set_self
                  (by rw [List.length_set, counterStateVec_length]; omega)] at hsk
              cases hsk
              have hclean :
                  (((counterStateVec N M cfg'.regs).set (N + 3 * cfg.pc) 0).set
                    (N + 3 * cfg.pc + 1) 1).set (N + 3 * cfg.pc + 1) 0 =
                    counterStateVec N M cfg'.regs := by
                rw [List.set_set]
                rw [list_set_getD_eq (i := N + 3 * cfg.pc + 1)
                  (by rw [List.length_set, counterStateVec_length]; omega)
                  (by rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                    Nat.add_assoc, counterStateVec_getElem?_instr _ (by omega)]; rfl)]
                exact list_set_getD_eq (by rw [counterStateVec_length]; omega)
                  (by rw [List.getD_eq_getElem?_getD,
                    counterStateVec_getElem?_instr _ (by omega)]; rfl)
              dsimp at hclean ⊢
              rw [hclean, ← hok rfl]
              exact JZSimInv.atInstr cfg' (Relation.ReflTransGen.tail hr hstep)
                (hlen ▸ stepCounter_preserves_len hstep)
      · -- `H_i`
        cases ha' with
        | trap => cases hG <;> dsimp [HiddenEq, mkInstrH, vTrap, vDec1] at hv <;> omega
        | aboutToTrap => cases hG <;> dsimp [HiddenEq, mkInstrH, vDec1] at hv <;> omega
        | afterF => cases hG <;> dsimp [HiddenEq, mkInstrH, vDec1] at hv <;> omega
        | atInstr cfg _ _ =>
          cases hG <;> dsimp [HiddenEq, mkInstrH, vDec1] at hv <;>
            · rcases instrEntryVertex_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
        | afterCounter cfg cfg' branch hr hlen hstep hok hjz =>
          cases branch with
          | false => cases hG <;> dsimp [HiddenEq, mkInstrH, vDec0, vDec1] at hv <;> omega
          | true =>
            cases hG with
            | dec => dsimp [HiddenEq, mkInstrH, vDec1] at hv; omega
            | jzZero => dsimp [HiddenEq, mkInstrH, vDec1] at hv; omega
            | jzNZ => dsimp [HiddenEq, mkInstrH, vDec1] at hv; omega
            | inc =>
              dsimp [HiddenEq, mkInstrH, vDec1] at hv hsk ⊢
              by_cases hic : i = cfg.pc
              · subst hic
                rw [List.getElem?_set_ne (by omega), Nat.add_assoc,
                  counterStateVec_getElem?_instr _ (by omega)] at hsk
                cases hsk
                simpa using JZSimInv.inDec cfg cfg' true 0 hr hlen hstep hok hjz
              · refine JZSimInv.aboutToTrap _ i hiM ?_
                rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                exact counterStateVec_getElem?_instr _ (by omega)
        | inDec cfg cfg' branch phase hr hlen hstep hok hjz =>
          have hpc_lt : cfg.pc < M := by
            by_contra hge
            rw [stepCounter_eq, List.getElem?_eq_none (Nat.not_lt.1 hge)] at hstep
            cases hstep
          cases branch with
          | false =>
            fin_cases phase <;> cases hG <;>
              dsimp [HiddenEq, mkInstrH, instrHOut, vDec1] at hv hsk ⊢ <;> try omega
            · exact JZSimInv.trap _
            · have hic : i = cfg.pc := by omega
              subst hic
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                Nat.add_assoc, counterStateVec_getElem?_instr _ (by omega)] at hsk
              cases hsk
          | true =>
            fin_cases phase <;> cases hG <;>
              dsimp [HiddenEq, mkInstrH, instrHOut, vDec1] at hv hsk ⊢ <;> try omega
            · exact JZSimInv.trap _
            · have hic : i = cfg.pc := by omega
              subst hic
              rw [List.getElem?_set_self
                  (by rw [List.length_set, counterStateVec_length]; omega)] at hsk
              cases hsk
              rw [list_set_getD_eq (i := N + 3 * cfg.pc + 2)
                  (by rw [List.length_set, List.length_set, counterStateVec_length]; omega)
                  (by rw [List.getD_eq_getElem?_getD, List.getElem?_set_self
                      (by rw [List.length_set, counterStateVec_length]; omega)]; rfl)]
              simpa using JZSimInv.inDec cfg cfg' true 3 hr hlen hstep hok hjz
            · have hic : i = cfg.pc := by omega
              subst hic
              rw [List.getElem?_set_self
                  (by rw [List.length_set, counterStateVec_length]; omega)] at hsk
              cases hsk
              have hclean :
                  (((counterStateVec N M cfg'.regs).set (N + 3 * cfg.pc) 0).set
                    (N + 3 * cfg.pc + 2) 1).set (N + 3 * cfg.pc + 2) 0 =
                    counterStateVec N M cfg'.regs := by
                rw [List.set_set]
                rw [list_set_getD_eq (i := N + 3 * cfg.pc + 2)
                  (by rw [List.length_set, counterStateVec_length]; omega)
                  (by rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                    Nat.add_assoc, counterStateVec_getElem?_instr _ (by omega)]; rfl)]
                exact list_set_getD_eq (by rw [counterStateVec_length]; omega)
                  (by rw [List.getD_eq_getElem?_getD,
                    counterStateVec_getElem?_instr _ (by omega)]; rfl)
              obtain ⟨c, tgt, hpc, hctgt⟩ := hjz rfl
              dsimp at hclean ⊢
              rw [hclean, hpc]
              dsimp
              rw [← hctgt]
              exact JZSimInv.atInstr cfg' (Relation.ReflTransGen.tail hr hstep)
                (hlen ▸ stepCounter_preserves_len hstep)
  have hfinInv : JZSimInv P ⟨sfin, vGoal⟩ := by
    have hreach' : SysReaches incDecJZ prob.system
        (prob.system.initConfig prob.start) ⟨sfin, vGoal⟩ := hreach
    suffices h : ∀ cfg : SysConfig ℕ,
        SysReaches incDecJZ prob.system (prob.system.initConfig prob.start) cfg →
          JZSimInv P cfg from
      h ⟨sfin, vGoal⟩ hreach'
    intro cfg hrc
    induction hrc with
    | refl => exact hinitInv
    | @tail a b _ hab ih => exact hstep_pres a b ih hab
  obtain ⟨v, hv, hinv⟩ : ∃ v, HiddenEq v vGoal ∧ JZSimInv P ⟨sfin, v⟩ := ⟨_, rfl, hfinInv⟩
  dsimp [HiddenEq, vGoal] at hv
  cases hinv with
  | atInstr cfg hr _ =>
    unfold instrEntryVertex at hv
    cases hc : P.machine.instrs[cfg.pc]? with
    | none => simp [hc] at hv
    | some ins =>
      cases ins with
      | halt => exact ⟨cfg, hr, hc⟩
      | inc _ => simp [hc] at hv
      | dec _ => simp [hc] at hv
      | jz _ _ => simp [hc] at hv
  | trap => contradiction
  | aboutToTrap _ i _ => omega
  | afterF => omega
  | afterCounter _ _ branch => cases branch <;> contradiction
  | inDec _ _ _ phase => fin_cases phase <;> omega

theorem primrec_counterInstrCases {α β : Type*} [Primcodable α] [Primcodable β]
    (f : α → CounterInstr) (fInc fDec : α → ℕ → β) (fJZ : α → ℕ × ℕ → β) (fHalt : α → β)
    (hf : Primrec f) (hInc : Primrec₂ fInc) (hDec : Primrec₂ fDec)
    (hJZ : Primrec₂ fJZ) (hHalt : Primrec fHalt) :
    Primrec fun a => match f a with
      | .inc c => fInc a c
      | .dec c => fDec a c
      | .jz c t => fJZ a (c, t)
      | .halt => fHalt a := by
  have hr2 : Primrec fun x : α × ((ℕ × ℕ) ⊕ Unit) =>
      Sum.casesOn (motive := fun _ => β) x.2 (fJZ x.1) (fun _ => fHalt x.1) :=
    Primrec.sumCasesOn Primrec.snd
      (hJZ.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (hHalt.comp (Primrec.fst.comp Primrec.fst)).to₂
  have hr1 : Primrec₂ fun (a : α) (s : ℕ ⊕ (ℕ × ℕ) ⊕ Unit) =>
      Sum.casesOn (motive := fun _ => β) s (fDec a)
        (fun s2 => Sum.casesOn (motive := fun _ => β) s2 (fJZ a) (fun _ => fHalt a)) :=
    (Primrec.sumCasesOn Primrec.snd
      (hDec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (hr2.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂).to₂
  refine (Primrec.sumCasesOn ((Primrec.of_equiv (e := counterInstrEquiv)).comp hf)
    hInc hr1).of_eq fun a => ?_
  cases f a <;> rfl

theorem primrec_fin_fun {α β : Type*} [Primcodable α] [Primcodable β] {k : ℕ}
    (f : α → Fin k → β) (hf : ∀ i : Fin k, Primrec fun a => f a i) :
    Primrec f := by
  have h1 : Primrec₂ fun (i : Fin k) (a : α) => f a i := Primrec.fin_curry₁.2 hf
  have h2 : Primrec₂ fun (a : α) (i : Fin k) => f a i := (h1.comp Primrec.snd Primrec.fst).to₂
  exact Primrec.fin_curry.2 h2

private theorem primrec_instrEntryVertex : Primrec₂ instrEntryVertex := by
  have hget : Primrec fun p : List CounterInstr × ℕ => p.1[p.2]? :=
    Primrec.list_getElem?.comp Primrec.fst Primrec.snd
  have hf : Primrec₂ fun (p : List CounterInstr × ℕ) (ins : CounterInstr) =>
      match ins with
      | .halt => vGoal
      | _ => 10 + 7 * p.2 := by
    have hbase : Primrec fun x : (List CounterInstr × ℕ) × CounterInstr => 10 + 7 * x.1.2 :=
      Primrec.nat_add.comp (Primrec.const 10)
        (Primrec.nat_mul.comp (Primrec.const 7)
          (Primrec.snd.comp Primrec.fst))
    have hbase1 : Primrec₂ fun (x : (List CounterInstr × ℕ) × CounterInstr) (_ : ℕ) =>
        10 + 7 * x.1.2 :=
      (hbase.comp Primrec.fst).to₂
    have hbase2 : Primrec₂ fun (x : (List CounterInstr × ℕ) × CounterInstr) (_ : ℕ × ℕ) =>
        10 + 7 * x.1.2 :=
      (hbase.comp Primrec.fst).to₂
    have hmatch : Primrec fun x : (List CounterInstr × ℕ) × CounterInstr =>
        match x.2 with
        | .inc _ => 10 + 7 * x.1.2
        | .dec _ => 10 + 7 * x.1.2
        | .jz _ _ => 10 + 7 * x.1.2
        | .halt => vGoal :=
      primrec_counterInstrCases Prod.snd
        (fun (x : (List CounterInstr × ℕ) × CounterInstr) (_ : ℕ) => 10 + 7 * x.1.2)
        (fun (x : (List CounterInstr × ℕ) × CounterInstr) (_ : ℕ) => 10 + 7 * x.1.2)
        (fun (x : (List CounterInstr × ℕ) × CounterInstr) (_ : ℕ × ℕ) => 10 + 7 * x.1.2)
        (fun _ => vGoal)
        Primrec.snd hbase1 hbase1 hbase2 (Primrec.const vGoal)
    exact hmatch.to₂.of_eq fun p ins => by cases ins <;> rfl
  refine (Primrec.option_casesOn hget (Primrec.const vTrap) hf).to₂.of_eq fun instrs pc => ?_
  dsimp [instrEntryVertex]
  cases instrs[pc]? with
  | none => rfl
  | some ins => cases ins <;> rfl

private theorem primrec_instrFIn : Primrec₂ instrFIn := by
  have h1 : Primrec₂ fun (x : CounterInstr × ℕ) (_ : ℕ) => x.2 :=
    (Primrec.snd.comp Primrec.fst).to₂
  have h2 : Primrec₂ fun (x : CounterInstr × ℕ) (_ : ℕ × ℕ) => x.2 :=
    (Primrec.snd.comp Primrec.fst).to₂
  have hmatch : Primrec fun x : CounterInstr × ℕ =>
      match x.1 with
      | .inc _ => x.2
      | .dec _ => x.2
      | .jz _ _ => x.2
      | .halt => vTrap :=
    primrec_counterInstrCases Prod.fst (fun x _ => x.2) (fun x _ => x.2)
      (fun x _ => x.2) (fun _ => vTrap) Primrec.fst h1 h1 h2 (Primrec.const vTrap)
  exact hmatch.to₂.of_eq fun ins b => by cases ins <;> rfl

private theorem primrec_instrFOut : Primrec fun x : ℕ × ℕ × CounterInstr =>
    instrFOut x.1 x.2.1 x.2.2 := by
  have hpInc : Primrec₂ fun (x : ℕ × ℕ × CounterInstr) (c : ℕ) =>
      if c < x.1 then 10 + 7 * x.2.1 + 3 * c else vDec0 := by
    have hlt : PrimrecPred fun p : (ℕ × ℕ × CounterInstr) × ℕ => p.2 < p.1.1 :=
      Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst)
    have ht : Primrec fun p : (ℕ × ℕ × CounterInstr) × ℕ =>
        10 + 7 * p.1.2.1 + 3 * p.2 :=
      Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 10)
          (Primrec.nat_mul.comp (Primrec.const 7)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd)
    exact (Primrec.ite hlt ht (Primrec.const vDec0)).to₂
  have hpDec : Primrec₂ fun (x : ℕ × ℕ × CounterInstr) (c : ℕ) =>
      if c < x.1 then 10 + 7 * x.2.1 + 3 * c + 1 else vDec0 := by
    have hlt : PrimrecPred fun p : (ℕ × ℕ × CounterInstr) × ℕ => p.2 < p.1.1 :=
      Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst)
    have ht : Primrec fun p : (ℕ × ℕ × CounterInstr) × ℕ =>
        10 + 7 * p.1.2.1 + 3 * p.2 + 1 :=
      Primrec.succ.comp (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 10)
          (Primrec.nat_mul.comp (Primrec.const 7)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd))
    exact (Primrec.ite hlt ht (Primrec.const vDec0)).to₂
  have hpJZ : Primrec₂ fun (x : ℕ × ℕ × CounterInstr) (ct : ℕ × ℕ) =>
      if ct.1 < x.1 then 10 + 7 * x.2.1 + 3 * ct.1 + 2 else vDec1 := by
    have hlt : PrimrecPred fun p : (ℕ × ℕ × CounterInstr) × (ℕ × ℕ) => p.2.1 < p.1.1 :=
      Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
    have ht : Primrec fun p : (ℕ × ℕ × CounterInstr) × (ℕ × ℕ) =>
        10 + 7 * p.1.2.1 + 3 * p.2.1 + 2 :=
      Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.const 10)
            (Primrec.nat_mul.comp (Primrec.const 7)
              (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
          (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.fst.comp Primrec.snd)))
        (Primrec.const 2)
    exact (Primrec.ite hlt ht (Primrec.const vDec1)).to₂
  have hmatch : Primrec fun x : ℕ × ℕ × CounterInstr =>
      match x.2.2 with
      | .inc c => if c < x.1 then 10 + 7 * x.2.1 + 3 * c else vDec0
      | .dec c => if c < x.1 then 10 + 7 * x.2.1 + 3 * c + 1 else vDec0
      | .jz c _ => if c < x.1 then 10 + 7 * x.2.1 + 3 * c + 2 else vDec1
      | .halt => vTrap :=
    primrec_counterInstrCases (fun x : ℕ × ℕ × CounterInstr => x.2.2)
      (fun (x : ℕ × ℕ × CounterInstr) c =>
        if c < x.1 then 10 + 7 * x.2.1 + 3 * c else vDec0)
      (fun (x : ℕ × ℕ × CounterInstr) c =>
        if c < x.1 then 10 + 7 * x.2.1 + 3 * c + 1 else vDec0)
      (fun (x : ℕ × ℕ × CounterInstr) ct =>
        if ct.1 < x.1 then 10 + 7 * x.2.1 + 3 * ct.1 + 2 else vDec1)
      (fun _ => vTrap)
      (Primrec.snd.comp Primrec.snd) hpInc hpDec hpJZ (Primrec.const vTrap)
  exact hmatch.of_eq fun x => by cases x.2.2 <;> rfl

private theorem primrec_instrHOut : Primrec₂ instrHOut := by
  have hpJZ : Primrec₂ fun (x : List CounterInstr × CounterInstr) (ct : ℕ × ℕ) =>
      instrEntryVertex x.1 ct.2 :=
    (primrec_instrEntryVertex.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd)).to₂
  have h1 : Primrec₂ fun (_ : List CounterInstr × CounterInstr) (_ : ℕ) => vTrap :=
    (Primrec.const vTrap).to₂
  have hmatch : Primrec fun x : List CounterInstr × CounterInstr =>
      match x.2 with
      | .inc _ => vTrap
      | .dec _ => vTrap
      | .jz _ t => instrEntryVertex x.1 t
      | .halt => vTrap :=
    primrec_counterInstrCases Prod.snd (fun _ _ => vTrap) (fun _ _ => vTrap)
      (fun x ct => instrEntryVertex x.1 ct.2) (fun _ => vTrap)
      Primrec.snd h1 h1 hpJZ (Primrec.const vTrap)
  exact hmatch.to₂.of_eq fun instrs ins => by cases ins <;> rfl

private theorem primrec_mkInstrBlockJZ :
    Primrec fun x : List CounterInstr × ℕ × ℕ × CounterInstr =>
      mkInstrBlockJZ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have h1 : Primrec fun x : List CounterInstr × ℕ × ℕ × CounterInstr =>
      mkInstrF x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    have hfin : Primrec fun x : List CounterInstr × ℕ × ℕ × CounterInstr =>
        instrFIn x.2.2.2 (10 + 7 * x.2.2.1) :=
      primrec_instrFIn.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.nat_add.comp (Primrec.const 10)
          (Primrec.nat_mul.comp (Primrec.const 7)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
    have hfout : Primrec fun x : List CounterInstr × ℕ × ℕ × CounterInstr =>
        instrFOut x.2.1 x.1.length x.2.2.2 :=
      primrec_instrFOut.comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.pair (Primrec.list_length.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    have hbase : Primrec fun x : List CounterInstr × ℕ × ℕ × CounterInstr =>
        10 + 7 * x.2.2.1 :=
      Primrec.nat_add.comp (Primrec.const 10)
        (Primrec.nat_mul.comp (Primrec.const 7) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    have hfn : Primrec fun x : List CounterInstr × ℕ × ℕ × CounterInstr =>
        (fun i : Fin 7 => (mkInstrF x.1 x.2.1 x.2.2.1 x.2.2.2).port (incDecJZLocEquiv.symm i)) := by
      refine primrec_fin_fun _ fun j => ?_
      fin_cases j <;> (rw [incDecJZLocEquiv_symm_apply]; dsimp [mkInstrF])
      · exact hfin
      · exact hfout
      · exact Primrec.nat_add.comp hbase (Primrec.const 2)
      · exact Primrec.nat_add.comp hbase (Primrec.const 3)
      · exact Primrec.nat_add.comp hbase (Primrec.const 1)
      · exact Primrec.const vTrap
      · exact Primrec.nat_add.comp hbase (Primrec.const 2)
    exact ((Primrec.of_equiv_symm (e := gadgetInstEquiv incDecJZLocEquiv)).comp
      (Primrec.pair (Primrec.const 0) hfn)).of_eq fun x => by
        rw [gadgetInstEquiv_symm_apply]
        ext1
        · rfl
        · funext loc; simp [mkInstrF]
  have h2 : Primrec fun x : List CounterInstr × ℕ × ℕ × CounterInstr =>
      mkInstrG x.1 x.2.2.1 := by
    have hbase : Primrec fun x : List CounterInstr × ℕ × ℕ × CounterInstr =>
        10 + 7 * x.2.2.1 :=
      Primrec.nat_add.comp (Primrec.const 10)
        (Primrec.nat_mul.comp (Primrec.const 7) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    have hout : Primrec fun x : List CounterInstr × ℕ × ℕ × CounterInstr =>
        instrEntryVertex x.1 (x.2.2.1 + 1) :=
      primrec_instrEntryVertex.comp Primrec.fst
        (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    have hfn : Primrec fun x : List CounterInstr × ℕ × ℕ × CounterInstr =>
        (fun i : Fin 7 => (mkInstrG x.1 x.2.2.1).port (incDecJZLocEquiv.symm i)) := by
      refine primrec_fin_fun _ fun j => ?_
      fin_cases j <;> (rw [incDecJZLocEquiv_symm_apply]; dsimp [mkInstrG])
      · exact Primrec.const vDec0
      · exact Primrec.nat_add.comp hbase (Primrec.const 1)
      · exact Primrec.nat_add.comp hbase (Primrec.const 4)
      · exact hout
      · exact Primrec.nat_add.comp hbase (Primrec.const 3)
      · exact Primrec.const vTrap
      · exact Primrec.nat_add.comp hbase (Primrec.const 4)
    exact ((Primrec.of_equiv_symm (e := gadgetInstEquiv incDecJZLocEquiv)).comp
      (Primrec.pair (Primrec.const 0) hfn)).of_eq fun x => by
        rw [gadgetInstEquiv_symm_apply]
        ext1
        · rfl
        · funext loc; simp [mkInstrG]
  have h3 : Primrec fun x : List CounterInstr × ℕ × ℕ × CounterInstr =>
      mkInstrH x.1 x.2.2.1 x.2.2.2 := by
    have hbase : Primrec fun x : List CounterInstr × ℕ × ℕ × CounterInstr =>
        10 + 7 * x.2.2.1 :=
      Primrec.nat_add.comp (Primrec.const 10)
        (Primrec.nat_mul.comp (Primrec.const 7) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    have hout : Primrec fun x : List CounterInstr × ℕ × ℕ × CounterInstr =>
        instrHOut x.1 x.2.2.2 :=
      primrec_instrHOut.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hfn : Primrec fun x : List CounterInstr × ℕ × ℕ × CounterInstr =>
        (fun i : Fin 7 => (mkInstrH x.1 x.2.2.1 x.2.2.2).port (incDecJZLocEquiv.symm i)) := by
      refine primrec_fin_fun _ fun j => ?_
      fin_cases j <;> (rw [incDecJZLocEquiv_symm_apply]; dsimp [mkInstrH])
      · exact Primrec.const vDec1
      · exact Primrec.nat_add.comp hbase (Primrec.const 1)
      · exact Primrec.nat_add.comp hbase (Primrec.const 5)
      · exact hout
      · exact Primrec.nat_add.comp hbase (Primrec.const 3)
      · exact Primrec.const vTrap
      · exact Primrec.nat_add.comp hbase (Primrec.const 5)
    exact ((Primrec.of_equiv_symm (e := gadgetInstEquiv incDecJZLocEquiv)).comp
      (Primrec.pair (Primrec.const 0) hfn)).of_eq fun x => by
        rw [gadgetInstEquiv_symm_apply]
        ext1
        · rfl
        · funext loc; simp [mkInstrH]
  exact (Primrec.list_cons.comp h1 (Primrec.list_cons.comp h2
    (Primrec.list_cons.comp h3 (Primrec.const [])))).of_eq fun _ => rfl

private theorem primrec_compileCounterToIncDecJZ : Primrec compileCounterToIncDecJZ := by
  have hm : Primrec CounterProblem.machine :=
    Primrec.fst.comp (Primrec.of_equiv (e := counterProblemEquiv))
  have hinit : Primrec CounterProblem.init :=
    Primrec.snd.comp (Primrec.of_equiv (e := counterProblemEquiv))
  have hinstrs : Primrec fun P : CounterProblem => P.machine.instrs :=
    Primrec.fst.comp ((Primrec.of_equiv (e := counterMachineEquiv)).comp hm)
  have hN : Primrec fun P : CounterProblem => P.machine.numCounters :=
    Primrec.snd.comp ((Primrec.of_equiv (e := counterMachineEquiv)).comp hm)
  have hM : Primrec fun P : CounterProblem => P.machine.instrs.length :=
    Primrec.list_length.comp hinstrs
  have hmkC : Primrec fun x : ℕ × ℕ × ℕ => mkCounterJZ x.1 x.2.1 x.2.2 := by
    have hfn : Primrec fun x : ℕ × ℕ × ℕ =>
        (fun i : Fin 7 => (mkCounterJZ x.1 x.2.1 x.2.2).port (incDecJZLocEquiv.symm i)) := by
      refine primrec_fin_fun _ fun j => ?_
      have hbase : Primrec fun x : ℕ × ℕ × ℕ => 10 + 7 * x.1 + 3 * x.2.2 :=
        Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.const 10)
            (Primrec.nat_mul.comp (Primrec.const 7) Primrec.fst))
          (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.snd.comp Primrec.snd))
      fin_cases j <;> (rw [incDecJZLocEquiv_symm_apply]; dsimp [mkCounterJZ])
      · exact hbase
      · exact Primrec.const vDec0
      · exact Primrec.succ.comp hbase
      · exact Primrec.const vDec0
      · exact Primrec.nat_add.comp hbase (Primrec.const 2)
      · exact Primrec.const vDec1
      · exact Primrec.const vDec0
    exact ((Primrec.of_equiv_symm (e := gadgetInstEquiv incDecJZLocEquiv)).comp
      (Primrec.pair (Primrec.fst.comp Primrec.snd) hfn)).of_eq fun x => by
        rw [gadgetInstEquiv_symm_apply]
        ext1
        · rfl
        · funext loc; simp [mkCounterJZ]
  have hcGads : Primrec fun P : CounterProblem =>
      (List.range P.machine.numCounters).map fun c =>
        mkCounterJZ P.machine.instrs.length (P.init.getD c 0) c := by
    refine Primrec.list_map (Primrec.list_range.comp hN) ?_
    have hval : Primrec fun p : CounterProblem × ℕ => p.1.init.getD p.2 0 :=
      (Primrec.list_getD 0).comp (hinit.comp Primrec.fst) Primrec.snd
    exact (hmkC.comp (Primrec.pair (hM.comp Primrec.fst) (Primrec.pair hval Primrec.snd))).to₂
  have hiGads : Primrec fun P : CounterProblem =>
      ((List.range P.machine.instrs.length).map fun i =>
        mkInstrBlockJZ P.machine.instrs P.machine.numCounters i
          (P.machine.instrs[i]?.getD .halt)).flatten := by
    have hflatMap : Primrec fun P : CounterProblem =>
        (List.range P.machine.instrs.length).flatMap fun i =>
          mkInstrBlockJZ P.machine.instrs P.machine.numCounters i
            (P.machine.instrs[i]?.getD .halt) := by
      refine Primrec.list_flatMap (Primrec.list_range.comp hM) ?_
      have hget : Primrec fun p : CounterProblem × ℕ =>
          (p.1.machine.instrs[p.2]?).getD CounterInstr.halt :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (hinstrs.comp Primrec.fst) Primrec.snd)
          (Primrec.const CounterInstr.halt)
      exact (primrec_mkInstrBlockJZ.comp (Primrec.pair (hinstrs.comp Primrec.fst)
        (Primrec.pair (hN.comp Primrec.fst) (Primrec.pair Primrec.snd hget)))).to₂
    exact hflatMap.of_eq fun P => by rw [List.flatten_eq_flatMap, List.flatMap_map]; rfl
  have hsys : Primrec fun P : CounterProblem => (compileCounterToIncDecJZ P).system :=
    ((Primrec.of_equiv_symm (e := (systemEquiv :
        System ℕ IncDecJZLoc ≃ List (GadgetInst ℕ IncDecJZLoc) × List (ℕ × ℕ)))).comp
      (Primrec.pair (Primrec.list_append.comp hcGads hiGads) (Primrec.const []))).of_eq
        fun _ => rfl
  have hstart : Primrec fun P : CounterProblem => instrEntryVertex P.machine.instrs 0 :=
    primrec_instrEntryVertex.comp hinstrs (Primrec.const 0)
  exact ((Primrec.of_equiv_symm (e := (reachProblemEquiv :
      ReachProblem ℕ IncDecJZLoc ≃ System ℕ IncDecJZLoc × ℕ × ℕ))).comp
    (Primrec.pair hsys (Primrec.pair hstart (Primrec.const vGoal)))).of_eq fun _ => rfl

/-- Counter-machine halting many-one reduces to `Inc-Dec-JZ` reachability (`REHard`). -/
theorem incDecJZReach_reHard : REHard (GadgetReach incDecJZ) := by
  have hred : CounterHalts ≤₀ GadgetReach incDecJZ :=
    ⟨compileCounterToIncDecJZ, primrec_compileCounterToIncDecJZ.to_comp, fun P =>
      ⟨compileCounterToIncDecJZ_complete P, compileCounterToIncDecJZ_sound P⟩⟩
  intro β _ q hq
  exact (counterHalts_reHard q hq).trans hred

/-- **Theorem 2.1 (`arXiv:2405.10546`)**: Reachability with `Inc-Dec-JZ` counter gadgets is
RE-complete. -/
theorem incDecJZReach_reComplete : REComplete (GadgetReach incDecJZ) :=
  ⟨incDecJZReach_rePred, incDecJZReach_reHard⟩

end IncDecJZReduction

end Papers.arxiv_2405_10546
