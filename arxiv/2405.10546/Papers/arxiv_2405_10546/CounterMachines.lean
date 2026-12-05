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

public import Papers.arxiv_2405_10546.Gadgets
public import Mathlib.Computability.Primrec.Basic
import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Tactic.FinCases

/-!
# Counter Machines and RE-Completeness of Counter-Machine Halting

This module formalizes counter machines with `Inc(c)`, `Dec(c)`, `JZ(c, i)`, and `Halt`
instructions (`Section 2.1` of `arXiv:2405.10546`) and proves that counter-machine halting
is recursively enumerable (`counterHalts_rePred`), together with verified base-5 push/pop
macro blocks (`pushBlock`, `popBlock`) and register helpers (`list_getD_set_eq`,
`list_getD_set_ne`) used by `CounterCompilation` and `IntervalInvariant`.
-/

public section

namespace Papers.arxiv_2405_10546

/-- Instructions of a counter machine (`Section 2.1`). -/
inductive CounterInstr : Type
  | inc (c : ℕ)
  | dec (c : ℕ)
  | jz (c : ℕ) (target : ℕ)
  | halt
  deriving DecidableEq, Repr

/-- A counter machine consists of a sequence of instructions and a declared number of counters. -/
@[ext]
structure CounterMachine where
  /-- Instruction sequence, indexed from `0`. -/
  instrs : List CounterInstr
  /-- Number of counters used by the machine. -/
  numCounters : ℕ
  deriving DecidableEq

/-- Instantaneous configuration of a counter machine: program counter and counter values. -/
@[ext]
structure CounterConfig where
  /-- Current instruction index (`0`-indexed). -/
  pc : ℕ
  /-- Current values of all counters. -/
  regs : List ℕ
  deriving DecidableEq

/-- An instance of the counter-machine halting problem specifies a machine and initial counter
values. -/
@[ext]
structure CounterProblem where
  /-- The counter machine program. -/
  machine : CounterMachine
  /-- Initial values of the counters. -/
  init : List ℕ
  deriving DecidableEq

/-- Encoding equivalence for `CounterInstr`. -/
@[expose] def counterInstrEquiv :
    CounterInstr ≃ ℕ ⊕ ℕ ⊕ (ℕ × ℕ) ⊕ Unit where
  toFun
    | .inc c => .inl c
    | .dec c => .inr (.inl c)
    | .jz c t => .inr (.inr (.inl (c, t)))
    | .halt => .inr (.inr (.inr ()))
  invFun
    | .inl c => .inc c
    | .inr (.inl c) => .dec c
    | .inr (.inr (.inl (c, t))) => .jz c t
    | .inr (.inr (.inr ())) => .halt
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with c | c | ⟨c, t⟩ | ⟨⟩ <;> rfl

/-- Encoding equivalence for `CounterMachine`. -/
@[expose] def counterMachineEquiv : CounterMachine ≃ List CounterInstr × ℕ where
  toFun m := (m.instrs, m.numCounters)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Encoding equivalence for `CounterProblem`. -/
@[expose] def counterProblemEquiv : CounterProblem ≃ CounterMachine × List ℕ where
  toFun p := (p.machine, p.init)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableCounterInstr : Primcodable CounterInstr :=
  Primcodable.ofEquiv _ counterInstrEquiv

instance instPrimcodableCounterMachine : Primcodable CounterMachine :=
  Primcodable.ofEquiv _ counterMachineEquiv

instance instPrimcodableCounterProblem : Primcodable CounterProblem :=
  Primcodable.ofEquiv _ counterProblemEquiv

/-- Encoding equivalence for `CounterConfig`. -/
@[expose] def counterConfigEquiv : CounterConfig ≃ ℕ × List ℕ where
  toFun c := (c.pc, c.regs)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableCounterConfig : Primcodable CounterConfig :=
  Primcodable.ofEquiv _ counterConfigEquiv

/-- Initial configuration of a counter problem, normalizing the register vector to length
`P.machine.numCounters`. -/
@[expose] def CounterProblem.initConfig (P : CounterProblem) : CounterConfig :=
  ⟨0, List.ofFn fun i : Fin P.machine.numCounters => P.init.getD i.1 0⟩

/-- Definitional equation for `CounterProblem.initConfig`. -/
theorem CounterProblem.initConfig_eq (P : CounterProblem) :
    P.initConfig = ⟨0, List.ofFn fun i : Fin P.machine.numCounters => P.init.getD i.1 0⟩ := rfl

/-- Deterministic single step of a counter machine. Returns `none` at `halt` or out-of-bounds
program counter. -/
@[expose] def stepCounter (instrs : List CounterInstr) (cfg : CounterConfig) :
    Option CounterConfig :=
  match instrs[cfg.pc]? with
  | some (.inc c) => some ⟨cfg.pc + 1, cfg.regs.set c (cfg.regs.getD c 0 + 1)⟩
  | some (.dec c) => some ⟨cfg.pc + 1, cfg.regs.set c (cfg.regs.getD c 0 - 1)⟩
  | some (.jz c tgt) =>
      if cfg.regs.getD c 0 = 0 then some ⟨tgt, cfg.regs⟩ else some ⟨cfg.pc + 1, cfg.regs⟩
  | some .halt => none
  | none => none

/-- Definitional equation for `stepCounter`. -/
theorem stepCounter_eq (instrs : List CounterInstr) (cfg : CounterConfig) :
    stepCounter instrs cfg =
      match instrs[cfg.pc]? with
      | some (.inc c) => some ⟨cfg.pc + 1, cfg.regs.set c (cfg.regs.getD c 0 + 1)⟩
      | some (.dec c) => some ⟨cfg.pc + 1, cfg.regs.set c (cfg.regs.getD c 0 - 1)⟩
      | some (.jz c tgt) =>
          if cfg.regs.getD c 0 = 0 then some ⟨tgt, cfg.regs⟩ else some ⟨cfg.pc + 1, cfg.regs⟩
      | some .halt => none
      | none => none := rfl

/-- Single-step equation of `stepCounter` on `.inc`. -/
theorem stepCounter_inc {instrs : List CounterInstr} {cfg : CounterConfig} {c : ℕ}
    (h : instrs[cfg.pc]? = some (.inc c)) :
    stepCounter instrs cfg = some ⟨cfg.pc + 1, cfg.regs.set c (cfg.regs.getD c 0 + 1)⟩ := by
  simp [stepCounter, h]

/-- Single-step equation of `stepCounter` on `.dec`. -/
theorem stepCounter_dec {instrs : List CounterInstr} {cfg : CounterConfig} {c : ℕ}
    (h : instrs[cfg.pc]? = some (.dec c)) :
    stepCounter instrs cfg = some ⟨cfg.pc + 1, cfg.regs.set c (cfg.regs.getD c 0 - 1)⟩ := by
  simp [stepCounter, h]

/-- Single-step equation of `stepCounter` on `.jz`. -/
theorem stepCounter_jz {instrs : List CounterInstr} {cfg : CounterConfig} {c tgt : ℕ}
    (h : instrs[cfg.pc]? = some (.jz c tgt)) :
    stepCounter instrs cfg =
      (if cfg.regs.getD c 0 = 0 then some ⟨tgt, cfg.regs⟩ else some ⟨cfg.pc + 1, cfg.regs⟩) := by
  simp [stepCounter, h]

/-- Execute `n` deterministic steps of `instrs` from `c0`. -/
@[expose] def execCounterN (instrs : List CounterInstr) (c0 : CounterConfig) :
    ℕ → Option CounterConfig
  | 0 => some c0
  | n + 1 => (execCounterN instrs c0 n).bind (stepCounter instrs)

/-- Zero-step equation for `execCounterN`. -/
theorem execCounterN_zero (instrs : List CounterInstr) (c0 : CounterConfig) :
    execCounterN instrs c0 0 = some c0 := rfl

/-- Successor-step equation for `execCounterN`. -/
theorem execCounterN_succ (instrs : List CounterInstr) (c0 : CounterConfig) (n : ℕ) :
    execCounterN instrs c0 (n + 1) = (execCounterN instrs c0 n).bind (stepCounter instrs) := rfl

theorem execCounterN_add (instrs : List CounterInstr) (c0 : CounterConfig) (m n : ℕ) :
    execCounterN instrs c0 (m + n) =
      (execCounterN instrs c0 m).bind (fun c => execCounterN instrs c n) := by
  induction n with
  | zero => simp [execCounterN]
  | succ n ih =>
    rw [← Nat.add_assoc, execCounterN, ih]
    cases execCounterN instrs c0 m with
    | none => rfl
    | some c => rfl

/-- Multi-step reachability between configurations of a counter machine. -/
@[expose] def CounterReaches (instrs : List CounterInstr) : CounterConfig → CounterConfig → Prop :=
  Relation.ReflTransGen fun a b => stepCounter instrs a = some b

theorem execCounterN_iff_reaches (instrs : List CounterInstr) (c0 c1 : CounterConfig) :
    (∃ n, execCounterN instrs c0 n = some c1) ↔ CounterReaches instrs c0 c1 := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing c1 with
    | zero =>
      simp only [execCounterN, Option.some.injEq] at hn
      rw [hn]
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      simp only [execCounterN, Option.bind_eq_some_iff] at hn
      obtain ⟨cmid, h1, h2⟩ := hn
      exact Relation.ReflTransGen.tail (ih cmid h1) h2
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by simp [execCounterN, hn, hbc]⟩

/-- A counter machine problem halts if it reaches a `Halt` instruction from `P.initConfig`. -/
@[expose] def CounterHalts (P : CounterProblem) : Prop :=
  ∃ cfg : CounterConfig, CounterReaches P.machine.instrs P.initConfig cfg ∧
    P.machine.instrs[cfg.pc]? = some .halt

/-- Run a counter machine for `n` steps and check whether the resulting configuration is at a
`Halt` instruction. -/
@[expose] def haltsInSteps (P : CounterProblem) (n : ℕ) : Bool :=
  match execCounterN P.machine.instrs P.initConfig n with
  | some cfg => decide (P.machine.instrs[cfg.pc]? = some .halt)
  | none => false

private theorem haltsInSteps_iff (P : CounterProblem) :
    (∃ n : ℕ, haltsInSteps P n = true) ↔ CounterHalts P := by
  constructor
  · rintro ⟨n, hn⟩
    simp only [haltsInSteps] at hn
    cases h : execCounterN P.machine.instrs P.initConfig n with
    | none => simp [h] at hn
    | some cfg =>
      rw [h] at hn
      simp only [decide_eq_true_eq] at hn
      exact ⟨cfg, (execCounterN_iff_reaches _ _ _).1 ⟨n, h⟩, hn⟩
  · rintro ⟨cfg, hreach, hhalt⟩
    obtain ⟨n, hn⟩ := (execCounterN_iff_reaches _ _ _).2 hreach
    refine ⟨n, ?_⟩
    simp [haltsInSteps, hn, hhalt]

private theorem primrec_counterConfig_mk :
    Primrec₂ CounterConfig.mk :=
  (Primrec.of_equiv_symm (e := counterConfigEquiv)).comp Primrec.id

private theorem primrec_counterConfig_pc : Primrec CounterConfig.pc :=
  Primrec.fst.comp (Primrec.of_equiv (e := counterConfigEquiv))

private theorem primrec_counterConfig_regs : Primrec CounterConfig.regs :=
  Primrec.snd.comp (Primrec.of_equiv (e := counterConfigEquiv))

private theorem primrec_stepCounter : Primrec₂ stepCounter := by
  have hget : Primrec₂ fun (instrs : List CounterInstr) (cfg : CounterConfig) =>
      instrs[cfg.pc]? :=
    Primrec.list_getElem?.comp Primrec.fst (primrec_counterConfig_pc.comp Primrec.snd)
  have hpc : Primrec fun p : List CounterInstr × CounterConfig => p.2.pc :=
    primrec_counterConfig_pc.comp Primrec.snd
  have hregs : Primrec fun p : List CounterInstr × CounterConfig => p.2.regs :=
    primrec_counterConfig_regs.comp Primrec.snd
  let fn1 : (List CounterInstr × CounterConfig) → ℕ → Option CounterConfig := fun p c =>
    some ⟨p.2.pc + 1, p.2.regs.set c (p.2.regs.getD c 0 + 1)⟩
  let fn2 : (List CounterInstr × CounterConfig) → ℕ → Option CounterConfig := fun p c =>
    some ⟨p.2.pc + 1, p.2.regs.set c (p.2.regs.getD c 0 - 1)⟩
  let fn3 : (List CounterInstr × CounterConfig) → ℕ × ℕ → Option CounterConfig := fun p ct =>
    if p.2.regs.getD ct.1 0 = 0 then some ⟨ct.2, p.2.regs⟩ else some ⟨p.2.pc + 1, p.2.regs⟩
  have hfn1 : Primrec₂ fn1 := by
    have hval : Primrec fun x : (List CounterInstr × CounterConfig) × ℕ =>
        x.1.2.regs.getD x.2 0 + 1 :=
      Primrec.succ.comp ((Primrec.list_getD 0).comp (hregs.comp Primrec.fst) Primrec.snd)
    have hnewRegs := Primrec.list_set.comp (hregs.comp Primrec.fst) (Primrec.pair Primrec.snd hval)
    exact (Primrec.option_some.comp
      (primrec_counterConfig_mk.comp (Primrec.succ.comp (hpc.comp Primrec.fst)) hnewRegs)).to₂
  have hfn2 : Primrec₂ fn2 := by
    have hval : Primrec fun x : (List CounterInstr × CounterConfig) × ℕ =>
        x.1.2.regs.getD x.2 0 - 1 :=
      Primrec.pred.comp ((Primrec.list_getD 0).comp (hregs.comp Primrec.fst) Primrec.snd)
    have hnewRegs := Primrec.list_set.comp (hregs.comp Primrec.fst) (Primrec.pair Primrec.snd hval)
    exact (Primrec.option_some.comp
      (primrec_counterConfig_mk.comp (Primrec.succ.comp (hpc.comp Primrec.fst)) hnewRegs)).to₂
  have hfn3 : Primrec₂ fn3 := by
    have hc1 : Primrec fun x : (List CounterInstr × CounterConfig) × (ℕ × ℕ) => x.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hc2 : Primrec fun x : (List CounterInstr × CounterConfig) × (ℕ × ℕ) => x.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hval : Primrec fun x : (List CounterInstr × CounterConfig) × (ℕ × ℕ) =>
        x.1.2.regs.getD x.2.1 0 :=
      (Primrec.list_getD 0).comp (hregs.comp Primrec.fst) hc1
    have hcond : PrimrecPred fun x : (List CounterInstr × CounterConfig) × (ℕ × ℕ) =>
        x.1.2.regs.getD x.2.1 0 = 0 :=
      Primrec.eq.comp hval (Primrec.const 0)
    have ht : Primrec fun x : (List CounterInstr × CounterConfig) × (ℕ × ℕ) =>
        some (CounterConfig.mk x.2.2 x.1.2.regs) :=
      Primrec.option_some.comp (primrec_counterConfig_mk.comp hc2 (hregs.comp Primrec.fst))
    have hf : Primrec fun x : (List CounterInstr × CounterConfig) × (ℕ × ℕ) =>
        some (CounterConfig.mk (x.1.2.pc + 1) x.1.2.regs) :=
      Primrec.option_some.comp
        (primrec_counterConfig_mk.comp (Primrec.succ.comp (hpc.comp Primrec.fst))
          (hregs.comp Primrec.fst))
    exact (Primrec.ite hcond ht hf).to₂
  have hs3p : Primrec fun x : (List CounterInstr × CounterConfig) × ((ℕ × ℕ) ⊕ Unit) =>
      Sum.casesOn (motive := fun _ => Option CounterConfig) x.2
        (fn3 x.1) (fun _ => none) :=
    Primrec.sumCasesOn Primrec.snd
      (hfn3.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (Primrec.const (none : Option CounterConfig)).to₂
  have hs2p : Primrec fun x : (List CounterInstr × CounterConfig) × (ℕ ⊕ (ℕ × ℕ) ⊕ Unit) =>
      Sum.casesOn (motive := fun _ => Option CounterConfig) x.2
        (fn2 x.1) (fun s' => Sum.casesOn (motive := fun _ => Option CounterConfig) s'
          (fn3 x.1) (fun _ => none)) :=
    Primrec.sumCasesOn Primrec.snd
      (hfn2.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (hs3p.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂
  have hs1p : Primrec fun x : (List CounterInstr × CounterConfig) ×
      (ℕ ⊕ ℕ ⊕ (ℕ × ℕ) ⊕ Unit) =>
      Sum.casesOn (motive := fun _ => Option CounterConfig) x.2
        (fn1 x.1) (fun s' => Sum.casesOn (motive := fun _ => Option CounterConfig) s'
          (fn2 x.1) (fun s'' => Sum.casesOn (motive := fun _ => Option CounterConfig) s''
            (fn3 x.1) (fun _ => none))) :=
    Primrec.sumCasesOn Primrec.snd
      (hfn1.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (hs2p.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂
  have hs1 : Primrec₂ fun (p : List CounterInstr × CounterConfig)
      (s : ℕ ⊕ ℕ ⊕ (ℕ × ℕ) ⊕ Unit) =>
      Sum.casesOn (motive := fun _ => Option CounterConfig) s
        (fn1 p) (fun s' => Sum.casesOn (motive := fun _ => Option CounterConfig) s'
          (fn2 p) (fun s'' => Sum.casesOn (motive := fun _ => Option CounterConfig) s''
            (fn3 p) (fun _ => none))) :=
    hs1p.to₂
  have hinstr : Primrec₂ fun (p : List CounterInstr × CounterConfig) (ins : CounterInstr) =>
      match ins with
      | .inc c => some (CounterConfig.mk (p.2.pc + 1) (p.2.regs.set c (p.2.regs.getD c 0 + 1)))
      | .dec c => some (CounterConfig.mk (p.2.pc + 1) (p.2.regs.set c (p.2.regs.getD c 0 - 1)))
      | .jz c tgt =>
          if p.2.regs.getD c 0 = 0 then some (CounterConfig.mk tgt p.2.regs)
          else some (CounterConfig.mk (p.2.pc + 1) p.2.regs)
      | .halt => none := by
    refine (hs1.comp Primrec.fst
      ((Primrec.of_equiv (e := counterInstrEquiv)).comp Primrec.snd)).to₂.of_eq fun p ins => ?_
    cases ins <;> rfl
  refine (Primrec.option_bind hget hinstr).of_eq fun p => ?_
  rw [stepCounter]
  cases h : p.1[p.2.pc]? with
  | none => simp [h]
  | some ins => dsimp only; rw [h]; cases ins <;> rfl

private theorem primrec_initConfig : Primrec CounterProblem.initConfig := by
  have hm : Primrec fun P : CounterProblem => P.machine :=
    Primrec.fst.comp (Primrec.of_equiv (e := counterProblemEquiv))
  have hi : Primrec fun P : CounterProblem => P.init :=
    Primrec.snd.comp (Primrec.of_equiv (e := counterProblemEquiv))
  have hnc : Primrec fun P : CounterProblem => P.machine.numCounters :=
    (Primrec.snd.comp (Primrec.of_equiv (e := counterMachineEquiv))).comp hm
  have hlist : Primrec fun P : CounterProblem =>
      (List.range P.machine.numCounters).map (fun i => P.init.getD i 0) :=
    Primrec.list_map (Primrec.list_range.comp hnc)
      ((Primrec.list_getD 0).comp (hi.comp Primrec.fst) Primrec.snd)
  refine (primrec_counterConfig_mk.comp (Primrec.const 0) hlist).of_eq fun P => ?_
  ext1
  · rfl
  · simp [CounterProblem.initConfig, List.ofFn_eq_map, List.finRange_eq_pmap_range,
      List.map_pmap]

private theorem primrec_stepOpt :
    Primrec₂ fun (instrs : List CounterInstr) (o : Option CounterConfig) =>
      o.bind (stepCounter instrs) :=
  (Primrec.option_bind Primrec.snd
    (primrec_stepCounter.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂

private theorem primrec_execCounterN : Primrec fun q : CounterProblem × ℕ =>
    execCounterN q.1.machine.instrs q.1.initConfig q.2 := by
  have hm : Primrec fun P : CounterProblem => P.machine :=
    Primrec.fst.comp (Primrec.of_equiv (e := counterProblemEquiv))
  have hinstrs : Primrec fun P : CounterProblem => P.machine.instrs :=
    (Primrec.fst.comp (Primrec.of_equiv (e := counterMachineEquiv))).comp hm
  have hstep : Primrec₂ fun (q : CounterProblem × ℕ) (p : ℕ × Option CounterConfig) =>
      p.2.bind (stepCounter q.1.machine.instrs) :=
    (primrec_stepOpt.comp (hinstrs.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.nat_rec' Primrec.snd
    (Primrec.option_some.comp (primrec_initConfig.comp Primrec.fst)) hstep).of_eq fun q => ?_
  induction q.2 with
  | zero => rfl
  | succ n ih => simp [execCounterN, ih]

private theorem primrec_haltsInSteps : Primrec₂ haltsInSteps := by
  have hm : Primrec fun P : CounterProblem => P.machine :=
    Primrec.fst.comp (Primrec.of_equiv (e := counterProblemEquiv))
  have hinstrs : Primrec fun P : CounterProblem => P.machine.instrs :=
    (Primrec.fst.comp (Primrec.of_equiv (e := counterMachineEquiv))).comp hm
  have heq : PrimrecRel fun (q : CounterProblem × ℕ) (cfg : CounterConfig) =>
      q.1.machine.instrs[cfg.pc]? = some .halt :=
    Primrec.eq.comp
      (Primrec.list_getElem?.comp (hinstrs.comp (Primrec.fst.comp Primrec.fst))
        (primrec_counterConfig_pc.comp Primrec.snd))
      (Primrec.const (some CounterInstr.halt))
  have hbranch : Primrec₂ fun (q : CounterProblem × ℕ) (cfg : CounterConfig) =>
      decide (q.1.machine.instrs[cfg.pc]? = some CounterInstr.halt) :=
    heq.decide.to₂
  refine (Primrec.option_casesOn primrec_execCounterN (Primrec.const false) hbranch).of_eq
    fun q => ?_
  simp only [haltsInSteps]
  cases execCounterN q.1.machine.instrs q.1.initConfig q.2 <;> rfl

/-- Counter-machine halting is recursively enumerable (`REPred`). -/
theorem counterHalts_rePred : REPred CounterHalts := by
  refine (ComputablePred.rePred_exists
    (p := fun P n => haltsInSteps P n = true) ?_).of_eq fun P => haltsInSteps_iff P
  exact ComputablePred.computable_iff.2
    ⟨fun q : CounterProblem × ℕ => haltsInSteps q.1 q.2, primrec_haltsInSteps.to_comp, rfl⟩

/-! ### Reusable Base-5 Stack Push/Pop Macro Blocks -/

section MacroBlocks

/-- Instruction slice predicate: `block` appears contiguously inside `instrs` starting at
`base`. -/
@[expose] def CodeAt (instrs : List CounterInstr) (base : ℕ) (block : List CounterInstr) : Prop :=
  ∀ i (hi : i < block.length), instrs[base + i]? = some block[i]

theorem codeAt_append_left {instrs : List CounterInstr} {base : ℕ}
    {b₁ b₂ : List CounterInstr} (h : CodeAt instrs base (b₁ ++ b₂)) :
    CodeAt instrs base b₁ := by
  intro i hi
  have hi' : i < (b₁ ++ b₂).length := by simp [hi, Nat.lt_add_right]
  simpa [List.getElem_append_left hi] using h i hi'

theorem codeAt_append_right {instrs : List CounterInstr} {base : ℕ}
    {b₁ b₂ : List CounterInstr} (h : CodeAt instrs base (b₁ ++ b₂)) :
    CodeAt instrs (base + b₁.length) b₂ := by
  intro i hi
  have hi' : b₁.length + i < (b₁ ++ b₂).length := by simp [hi]
  have h1 := h (b₁.length + i) hi'
  rw [← Nat.add_assoc] at h1
  simpa [List.getElem_append_right (Nat.le_add_right _ _)] using h1

theorem codeAt_append_right_of_eq {instrs : List CounterInstr} {base base' : ℕ}
    {b₁ b₂ : List CounterInstr} (h : CodeAt instrs base (b₁ ++ b₂))
    (hbase : base' = base + b₁.length) : CodeAt instrs base' b₂ :=
  hbase ▸ codeAt_append_right h

theorem codeAt_self (pre mid post : List CounterInstr) :
    CodeAt (pre ++ mid ++ post) pre.length mid := by
  intro i hi
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

theorem stepCounter_at {instrs : List CounterInstr} {base i : ℕ}
    {block : List CounterInstr} (h : CodeAt instrs base block) (hi : i < block.length)
    (regs : List ℕ) :
    stepCounter instrs ⟨base + i, regs⟩ =
      match block[i] with
      | .inc c => some ⟨base + i + 1, regs.set c (regs.getD c 0 + 1)⟩
      | .dec c => some ⟨base + i + 1, regs.set c (regs.getD c 0 - 1)⟩
      | .jz c tgt => if regs.getD c 0 = 0 then some ⟨tgt, regs⟩ else some ⟨base + i + 1, regs⟩
      | .halt => none := by
  simp only [stepCounter, h i hi]
  cases block[i] <;> rfl

private theorem stepCounter_at_inc {instrs : List CounterInstr} {base i c : ℕ}
    {block : List CounterInstr} (h : CodeAt instrs base block) (hi : i < block.length)
    (hins : block[i] = .inc c) (regs : List ℕ) :
    stepCounter instrs ⟨base + i, regs⟩ =
      some ⟨base + i + 1, regs.set c (regs.getD c 0 + 1)⟩ := by
  simp only [stepCounter, h i hi, hins]

private theorem stepCounter_at_dec {instrs : List CounterInstr} {base i c : ℕ}
    {block : List CounterInstr} (h : CodeAt instrs base block) (hi : i < block.length)
    (hins : block[i] = .dec c) (regs : List ℕ) :
    stepCounter instrs ⟨base + i, regs⟩ =
      some ⟨base + i + 1, regs.set c (regs.getD c 0 - 1)⟩ := by
  simp only [stepCounter, h i hi, hins]

private theorem stepCounter_at_jz {instrs : List CounterInstr} {base i c tgt : ℕ}
    {block : List CounterInstr} (h : CodeAt instrs base block) (hi : i < block.length)
    (hins : block[i] = .jz c tgt) (regs : List ℕ) :
    stepCounter instrs ⟨base + i, regs⟩ =
      if regs.getD c 0 = 0 then some ⟨tgt, regs⟩ else some ⟨base + i + 1, regs⟩ := by
  simp only [stepCounter, h i hi, hins]

/-- Macro moving `5 * regs[k]` into counter `4` (`k < 4`, `regs[5] = 0`). Length `8`. -/
@[expose] def mul5MoveBlock (base k : ℕ) : List CounterInstr :=
  [.jz k (base + 8), .dec k, .inc 4, .inc 4, .inc 4, .inc 4, .inc 4, .jz 5 base]

/-- Macro moving counter `4` into counter `k` (`k < 4`, `regs[5] = 0`). Length `4`. -/
@[expose] def move4ToBlock (base k : ℕ) : List CounterInstr :=
  [.jz 4 (base + 4), .dec 4, .inc k, .jz 5 base]

/-- Macro repeating `inc k` `d` times. Length `d`. -/
@[expose] def incNBlock (k d : ℕ) : List CounterInstr :=
  List.replicate d (.inc k)

/-- Push macro replacing `regs[k]` with `d + 5 * regs[k]` (`regs[4] = 0`, `regs[5] = 0`). -/
@[expose] def pushBlock (base k d : ℕ) : List CounterInstr :=
  mul5MoveBlock base k ++ move4ToBlock (base + 8) k ++ incNBlock k d

/-- Length of `pushBlock base k d` is `12 + d`. -/
theorem pushBlock_length (base k d : ℕ) : (pushBlock base k d).length = 12 + d := by
  simp [pushBlock, mul5MoveBlock, move4ToBlock, incNBlock]
  omega

/-- Pop macro inspecting `regs[k]` in base 5 and jumping to `t0` if `0`, else restoring quotient
into `regs[k]` and jumping to `t1..t4`. Length `32`. -/
@[expose] def popBlock (base k t0 t1 t2 t3 t4 : ℕ) : List CounterInstr :=
  [ .jz k t0,
    .dec k, .jz k (base + 12),
    .dec k, .jz k (base + 17),
    .dec k, .jz k (base + 22),
    .dec k, .jz k (base + 27),
    .dec k, .inc 4, .jz 5 (base + 1) ] ++
  move4ToBlock (base + 12) k ++ [.jz 5 t1] ++
  move4ToBlock (base + 17) k ++ [.jz 5 t2] ++
  move4ToBlock (base + 22) k ++ [.jz 5 t3] ++
  move4ToBlock (base + 27) k ++ [.jz 5 t4]

theorem list_getD_set_eq {l : List ℕ} {i v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i 0 = v := by
  simp [List.getD, hi]

theorem list_getD_set_ne {l : List ℕ} {i j v : ℕ} (hij : i ≠ j) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  simp [List.getD, List.getElem?_set_ne hij]

theorem list_set_getD_eq {l : List ℕ} {i v : ℕ} (hi : i < l.length)
    (hv : l.getD i 0 = v) : l.set i v = l := by
  apply List.ext_getElem?
  intro j
  by_cases hij : i = j
  · subst hij
    rw [List.getElem?_set_self hi, List.getElem?_eq_getElem hi]
    congr 1
    simpa [List.getD, hi] using hv.symm
  · rw [List.getElem?_set_ne hij]

private theorem list_set_comm {l : List ℕ} {i j a b : ℕ} (hij : i ≠ j) :
    (l.set i a).set j b = (l.set j b).set i a := by
  apply List.ext_getElem?
  intro m
  by_cases hm : m < l.length
  · by_cases hjm : j = m
    · subst hjm
      rw [List.getElem?_set_self (by simpa using hm),
        List.getElem?_set_ne hij, List.getElem?_set_self hm]
    · rw [List.getElem?_set_ne hjm]
      by_cases him : i = m
      · subst him
        rw [List.getElem?_set_self hm, List.getElem?_set_self (by simpa using hm)]
      · rw [List.getElem?_set_ne him, List.getElem?_set_ne him, List.getElem?_set_ne hjm]
  · have hm1 : ((l.set i a).set j b).length ≤ m := by simp; omega
    have hm2 : ((l.set j b).set i a).length ≤ m := by simp; omega
    rw [List.getElem?_eq_none hm1, List.getElem?_eq_none hm2]

private theorem reaches_mul5Move {instrs : List CounterInstr} {base k : ℕ}
    (hk : k < 4) (hcode : CodeAt instrs base (mul5MoveBlock base k))
    (regs : List ℕ) (hlen : regs.length = 6) (hz : regs.getD 5 0 = 0) :
    CounterReaches instrs ⟨base, regs⟩
      ⟨base + 8, (regs.set k 0).set 4 (regs.getD 4 0 + 5 * regs.getD k 0)⟩ := by
  suffices key : ∀ r (rg : List ℕ), rg.length = 6 → rg.getD 5 0 = 0 → rg.getD k 0 = r →
      CounterReaches instrs ⟨base, rg⟩
        ⟨base + 8, (rg.set k 0).set 4 (rg.getD 4 0 + 5 * r)⟩ from
    key (regs.getD k 0) regs hlen hz rfl
  intro r
  induction r with
  | zero =>
    intro rg hrg hrz hrk
    have h0 := stepCounter_at_jz hcode (i := 0) (by simp [mul5MoveBlock]) rfl rg
    simp only [Nat.add_zero, hrk, ↓reduceIte] at h0
    have hset : (rg.set k 0).set 4 (rg.getD 4 0 + 5 * 0) = rg := by
      have h1 : rg.set k 0 = rg := list_set_getD_eq (by omega) hrk
      rw [h1, Nat.mul_zero, Nat.add_zero]
      exact list_set_getD_eq (by omega) rfl
    rw [hset]
    exact Relation.ReflTransGen.single h0
  | succ r ih =>
    intro rg hrg hrz hrk
    have hlt_k : k < rg.length := by omega
    have hlt_4 : 4 < rg.length := by omega
    have hne : k ≠ 4 := by omega
    have hk5 : k ≠ 5 := by omega
    have h0 := stepCounter_at_jz hcode (i := 0) (by simp [mul5MoveBlock]) rfl rg
    simp only [Nat.add_zero, hrk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h0
    have h1 := stepCounter_at_dec hcode (i := 1) (by simp [mul5MoveBlock]) rfl rg
    simp only [hrk, Nat.add_sub_cancel] at h1
    have h2 := stepCounter_at_inc hcode (i := 2) (by simp [mul5MoveBlock]) rfl (rg.set k r)
    rw [list_getD_set_ne hne] at h2
    have h3 := stepCounter_at_inc hcode (i := 3) (by simp [mul5MoveBlock]) rfl
      ((rg.set k r).set 4 (rg.getD 4 0 + 1))
    rw [list_getD_set_eq (by simp [hrg]), List.set_set] at h3
    have h4 := stepCounter_at_inc hcode (i := 4) (by simp [mul5MoveBlock]) rfl
      ((rg.set k r).set 4 (rg.getD 4 0 + 2))
    rw [list_getD_set_eq (by simp [hrg]), List.set_set] at h4
    have h5 := stepCounter_at_inc hcode (i := 5) (by simp [mul5MoveBlock]) rfl
      ((rg.set k r).set 4 (rg.getD 4 0 + 3))
    rw [list_getD_set_eq (by simp [hrg]), List.set_set] at h5
    have h6 := stepCounter_at_inc hcode (i := 6) (by simp [mul5MoveBlock]) rfl
      ((rg.set k r).set 4 (rg.getD 4 0 + 4))
    rw [list_getD_set_eq (by simp [hrg]), List.set_set] at h6
    let rg' := (rg.set k r).set 4 (rg.getD 4 0 + 5)
    have h7 := stepCounter_at_jz hcode (i := 7) (by simp [mul5MoveBlock]) rfl rg'
    simp only [rg', list_getD_set_ne (by omega : 4 ≠ 5), list_getD_set_ne hk5,
      hrz, ↓reduceIte] at h7
    have hrg' : rg'.length = 6 := by simp [rg', hrg]
    have hrz' : rg'.getD 5 0 = 0 := by
      simp only [rg', list_getD_set_ne (by omega : 4 ≠ 5), list_getD_set_ne hk5, hrz]
    have hrk' : rg'.getD k 0 = r := by
      simp only [rg', list_getD_set_ne hne.symm, list_getD_set_eq hlt_k]
    have hloop : CounterReaches instrs ⟨base, rg⟩ ⟨base, rg'⟩ :=
      .trans (.single h0) (.trans (.single h1) (.trans (.single h2) (.trans (.single h3)
        (.trans (.single h4) (.trans (.single h5) (.trans (.single h6) (.single h7)))))))
    have hrec := ih rg' hrg' hrz' hrk'
    have h4g : rg'.getD 4 0 = rg.getD 4 0 + 5 :=
      list_getD_set_eq (by simp [hrg])
    have hk4 : (rg'.set k 0).set 4 (rg'.getD 4 0 + 5 * r) =
        (rg.set k 0).set 4 (rg.getD 4 0 + 5 * (r + 1)) := by
      rw [h4g]
      dsimp only [rg']
      rw [list_set_comm (i := 4) (j := k) hne.symm, List.set_set, List.set_set]
      congr 1; omega
    rw [hk4] at hrec
    exact Relation.ReflTransGen.trans hloop hrec

private theorem reaches_move4To {instrs : List CounterInstr} {base k : ℕ}
    (hk : k < 4) (hcode : CodeAt instrs base (move4ToBlock base k))
    (regs : List ℕ) (hlen : regs.length = 6) (hz : regs.getD 5 0 = 0) :
    CounterReaches instrs ⟨base, regs⟩
      ⟨base + 4, (regs.set 4 0).set k (regs.getD k 0 + regs.getD 4 0)⟩ := by
  suffices key : ∀ s (rg : List ℕ), rg.length = 6 → rg.getD 5 0 = 0 → rg.getD 4 0 = s →
      CounterReaches instrs ⟨base, rg⟩
        ⟨base + 4, (rg.set 4 0).set k (rg.getD k 0 + s)⟩ from
    key (regs.getD 4 0) regs hlen hz rfl
  intro s
  induction s with
  | zero =>
    intro rg hrg hrz hr4
    have h0 := stepCounter_at_jz hcode (i := 0) (by simp [move4ToBlock]) rfl rg
    simp only [Nat.add_zero, hr4, ↓reduceIte] at h0
    have hset : (rg.set 4 0).set k (rg.getD k 0 + 0) = rg := by
      have h1 : rg.set 4 0 = rg := list_set_getD_eq (by omega) hr4
      rw [h1, Nat.add_zero]
      exact list_set_getD_eq (by omega) rfl
    rw [hset]
    exact Relation.ReflTransGen.single h0
  | succ s ih =>
    intro rg hrg hrz hr4
    have hlt_k : k < rg.length := by omega
    have hlt_4 : 4 < rg.length := by omega
    have hne : k ≠ 4 := by omega
    have h0 := stepCounter_at_jz hcode (i := 0) (by simp [move4ToBlock]) rfl rg
    simp only [Nat.add_zero, hr4, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h0
    have h1 := stepCounter_at_dec hcode (i := 1) (by simp [move4ToBlock]) rfl rg
    simp only [hr4, Nat.add_sub_cancel] at h1
    have h2 := stepCounter_at_inc hcode (i := 2) (by simp [move4ToBlock]) rfl (rg.set 4 s)
    rw [list_getD_set_ne hne.symm] at h2
    let rg' := (rg.set 4 s).set k (rg.getD k 0 + 1)
    have h3 := stepCounter_at_jz hcode (i := 3) (by simp [move4ToBlock]) rfl rg'
    simp only [rg', list_getD_set_ne (by omega : k ≠ 5),
      list_getD_set_ne (by omega : 4 ≠ 5), hrz, ↓reduceIte] at h3
    have hloop : CounterReaches instrs ⟨base, rg⟩ ⟨base, rg'⟩ :=
      .trans (.single h0) (.trans (.single h1) (.trans (.single h2) (.single h3)))
    have hrec := ih rg' (by simp [rg', hrg])
      (by simp only [rg', list_getD_set_ne (by omega : k ≠ 5),
        list_getD_set_ne (by omega : 4 ≠ 5), hrz])
      (by simp only [rg', list_getD_set_ne hne, list_getD_set_eq hlt_4])
    have hkg : rg'.getD k 0 = rg.getD k 0 + 1 :=
      list_getD_set_eq (by simp [hrg]; omega)
    have hk4 : (rg'.set 4 0).set k (rg'.getD k 0 + s) =
        (rg.set 4 0).set k (rg.getD k 0 + (s + 1)) := by
      rw [hkg]
      dsimp only [rg']
      rw [list_set_comm (i := k) (j := 4) hne, List.set_set, List.set_set]
      congr 1; omega
    rw [hk4] at hrec
    exact Relation.ReflTransGen.trans hloop hrec

private theorem reaches_incN {instrs : List CounterInstr} {base k d : ℕ}
    (hk : k < 4) (hcode : CodeAt instrs base (incNBlock k d))
    (regs : List ℕ) (hlen : regs.length = 6) :
    CounterReaches instrs ⟨base, regs⟩
      ⟨base + d, regs.set k (regs.getD k 0 + d)⟩ := by
  induction d generalizing base regs with
  | zero =>
    have hlk : k < regs.length := by omega
    simp only [Nat.add_zero, list_set_getD_eq hlk rfl]
    exact .refl
  | succ d ih =>
    have h0 := stepCounter_at_inc hcode (i := 0) (by simp [incNBlock]) rfl regs
    simp only [Nat.add_zero] at h0
    have hcode' : CodeAt instrs (base + 1) (incNBlock k d) := by
      intro i hi
      have h1 := hcode (i + 1) (by simp [incNBlock] at hi ⊢; omega)
      rw [show base + (i + 1) = (base + 1) + i by omega] at h1
      simpa [incNBlock] using h1
    have hlt_k : k < regs.length := by omega
    have hrec := ih hcode' (regs.set k (regs.getD k 0 + 1)) (by simp [hlen])
    rw [show base + 1 + d = base + (d + 1) by omega,
      List.set_set, list_getD_set_eq hlt_k,
      show regs.getD k 0 + 1 + d = regs.getD k 0 + (d + 1) by omega] at hrec
    exact Relation.ReflTransGen.head h0 hrec

theorem reaches_pushBlock {instrs : List CounterInstr} {base k d : ℕ}
    (hk : k < 4) (hcode : CodeAt instrs base (pushBlock base k d))
    (regs : List ℕ) (hlen : regs.length = 6) (h4 : regs.getD 4 0 = 0) (h5 : regs.getD 5 0 = 0) :
    CounterReaches instrs ⟨base, regs⟩
      ⟨base + 12 + d, regs.set k (d + 5 * regs.getD k 0)⟩ := by
  have hc1 : CodeAt instrs base (mul5MoveBlock base k) :=
    codeAt_append_left (codeAt_append_left hcode)
  have hc2 : CodeAt instrs (base + 8) (move4ToBlock (base + 8) k) := by
    have := codeAt_append_right (codeAt_append_left hcode)
    simpa [mul5MoveBlock] using this
  have hc3 : CodeAt instrs (base + 12) (incNBlock k d) := by
    have := codeAt_append_right hcode
    simpa [mul5MoveBlock, move4ToBlock, Nat.add_assoc] using this
  have h1 := reaches_mul5Move hk hc1 regs hlen h5
  rw [h4, Nat.zero_add] at h1
  let rg1 := (regs.set k 0).set 4 (5 * regs.getD k 0)
  have hrg1_len : rg1.length = 6 := by simp [rg1, hlen]
  have hrg1_5 : rg1.getD 5 0 = 0 := by
    simp only [rg1, list_getD_set_ne (by omega : 4 ≠ 5), list_getD_set_ne (by omega : k ≠ 5), h5]
  have h2 := reaches_move4To hk hc2 rg1 hrg1_len hrg1_5
  have hlt_k : k < regs.length := by omega
  have hlt_4 : 4 < regs.length := by omega
  have hne : k ≠ 4 := by omega
  let rg2 := (rg1.set 4 0).set k (rg1.getD k 0 + rg1.getD 4 0)
  have hrg2_eq : rg2 = regs.set k (5 * regs.getD k 0) := by
    dsimp only [rg2, rg1]
    rw [list_getD_set_ne hne.symm, list_getD_set_eq hlt_k,
      list_getD_set_eq (by simp [hlen]), Nat.zero_add, List.set_set]
    have h4zero : (regs.set k 0).set 4 0 = regs.set k 0 := by
      apply list_set_getD_eq (by simp [hlen])
      simp only [list_getD_set_ne hne, h4]
    rw [h4zero, List.set_set]
  have h2' : CounterReaches instrs ⟨base + 8, rg1⟩
      ⟨base + 12, regs.set k (5 * regs.getD k 0)⟩ := by
    simpa only [rg2, hrg2_eq, Nat.add_assoc] using h2
  have h12 : CounterReaches instrs ⟨base, regs⟩
      ⟨base + 12, regs.set k (5 * regs.getD k 0)⟩ :=
    Relation.ReflTransGen.trans h1 h2'
  have h3 := reaches_incN hk hc3 (regs.set k (5 * regs.getD k 0)) (by simp [hlen])
  rw [List.set_set, list_getD_set_eq hlt_k, Nat.add_comm (5 * regs.getD k 0) d] at h3
  exact Relation.ReflTransGen.trans h12 h3

private def popHead (base k t0 : ℕ) : List CounterInstr :=
  [ .jz k t0,
    .dec k, .jz k (base + 12),
    .dec k, .jz k (base + 17),
    .dec k, .jz k (base + 22),
    .dec k, .jz k (base + 27),
    .dec k, .inc 4, .jz 5 (base + 1) ]

private theorem codeAt_popHead {instrs : List CounterInstr} {base k t0 t1 t2 t3 t4 : ℕ}
    (hcode : CodeAt instrs base (popBlock base k t0 t1 t2 t3 t4)) :
    CodeAt instrs base (popHead base k t0) :=
  codeAt_append_left (codeAt_append_left (codeAt_append_left (codeAt_append_left
    (codeAt_append_left (codeAt_append_left (codeAt_append_left (codeAt_append_left hcode)))))))

theorem reaches_popBlock_empty {instrs : List CounterInstr}
    {base k t0 t1 t2 t3 t4 : ℕ}
    (hcode : CodeAt instrs base (popBlock base k t0 t1 t2 t3 t4))
    (regs : List ℕ) (hk0 : regs.getD k 0 = 0) :
    CounterReaches instrs ⟨base, regs⟩ ⟨t0, regs⟩ := by
  have hc := codeAt_popHead hcode
  have h0 := stepCounter_at_jz hc (i := 0) (by simp [popHead]) rfl regs
  simp only [Nat.add_zero, hk0, ↓reduceIte] at h0
  exact Relation.ReflTransGen.single h0

private theorem reaches_popLoop {instrs : List CounterInstr}
    {base k t0 t1 t2 t3 t4 d : ℕ} (hk : k < 4)
    (hcode : CodeAt instrs base (popBlock base k t0 t1 t2 t3 t4))
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (q s : ℕ) (rg : List ℕ) (hlen : rg.length = 6)
    (h5 : rg.getD 5 0 = 0) (h4 : rg.getD 4 0 = s) (hrk : rg.getD k 0 = d + 5 * q) :
    CounterReaches instrs ⟨base + 1, rg⟩
      ⟨base + 7 + 5 * d, (rg.set k 0).set 4 (s + q)⟩ := by
  have hc := codeAt_popHead hcode
  induction q generalizing s rg with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero] at hrk
    have hlt_k : k < rg.length := by omega
    have hlt_4 : 4 < rg.length := by omega
    have hne : k ≠ 4 := by omega
    have hs_eq : (rg.set k 0).set 4 (s + 0) = rg.set k 0 := by
      rw [Nat.add_zero]
      apply list_set_getD_eq (by simp [hlen])
      rw [list_getD_set_ne hne]
      exact h4
    rw [hs_eq]
    have hstep1 := stepCounter_at_dec hc (i := 1) (by simp [popHead]) rfl rg
    have hstep2 := stepCounter_at_jz hc (i := 2) (by simp [popHead]) rfl (rg.set k (d - 1))
    rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl | rfl | rfl | rfl
    · simp only [hrk, Nat.sub_self, list_getD_set_eq hlt_k, ↓reduceIte] at hstep1 hstep2
      rw [show base + 7 + 5 * 1 = base + 12 by omega]
      exact .trans (.single hstep1) (.single hstep2)
    · simp only [hrk] at hstep1 hstep2
      have hne0 : (rg.set k 1).getD k 0 = 1 := list_getD_set_eq hlt_k
      simp only [hne0, one_ne_zero, ↓reduceIte] at hstep2
      have hstep3 := stepCounter_at_dec hc (i := 3) (by simp [popHead]) rfl (rg.set k 1)
      have hstep4 := stepCounter_at_jz hc (i := 4) (by simp [popHead]) rfl (rg.set k 0)
      rw [list_getD_set_eq hlt_k, Nat.sub_self, List.set_set] at hstep3
      simp only [list_getD_set_eq hlt_k, ↓reduceIte] at hstep4
      rw [show base + 7 + 5 * 2 = base + 17 by omega]
      exact .trans (.single hstep1) (.trans (.single hstep2)
        (.trans (.single hstep3) (.single hstep4)))
    · simp only [hrk] at hstep1 hstep2
      have h1ne : (rg.set k 2).getD k 0 = 2 := list_getD_set_eq hlt_k
      simp only [h1ne, OfNat.ofNat_ne_zero, ↓reduceIte] at hstep2
      have hstep3 := stepCounter_at_dec hc (i := 3) (by simp [popHead]) rfl (rg.set k 2)
      have hstep4 := stepCounter_at_jz hc (i := 4) (by simp [popHead]) rfl (rg.set k 1)
      rw [list_getD_set_eq hlt_k, List.set_set] at hstep3
      have h2ne : (rg.set k 1).getD k 0 = 1 := list_getD_set_eq hlt_k
      simp only [h2ne, one_ne_zero, ↓reduceIte] at hstep4
      have hstep5 := stepCounter_at_dec hc (i := 5) (by simp [popHead]) rfl (rg.set k 1)
      have hstep6 := stepCounter_at_jz hc (i := 6) (by simp [popHead]) rfl (rg.set k 0)
      rw [list_getD_set_eq hlt_k, Nat.sub_self, List.set_set] at hstep5
      simp only [list_getD_set_eq hlt_k, ↓reduceIte] at hstep6
      rw [show base + 7 + 5 * 3 = base + 22 by omega]
      exact .trans (.single hstep1) (.trans (.single hstep2)
        (.trans (.single hstep3) (.trans (.single hstep4)
        (.trans (.single hstep5) (.single hstep6)))))
    · simp only [hrk] at hstep1 hstep2
      have h1ne : (rg.set k 3).getD k 0 = 3 := list_getD_set_eq hlt_k
      simp only [h1ne, OfNat.ofNat_ne_zero, ↓reduceIte] at hstep2
      have hstep3 := stepCounter_at_dec hc (i := 3) (by simp [popHead]) rfl (rg.set k 3)
      have hstep4 := stepCounter_at_jz hc (i := 4) (by simp [popHead]) rfl (rg.set k 2)
      rw [list_getD_set_eq hlt_k, List.set_set] at hstep3
      have h2ne : (rg.set k 2).getD k 0 = 2 := list_getD_set_eq hlt_k
      simp only [h2ne, OfNat.ofNat_ne_zero, ↓reduceIte] at hstep4
      have hstep5 := stepCounter_at_dec hc (i := 5) (by simp [popHead]) rfl (rg.set k 2)
      have hstep6 := stepCounter_at_jz hc (i := 6) (by simp [popHead]) rfl (rg.set k 1)
      rw [list_getD_set_eq hlt_k, List.set_set] at hstep5
      have h3ne : (rg.set k 1).getD k 0 = 1 := list_getD_set_eq hlt_k
      simp only [h3ne, one_ne_zero, ↓reduceIte] at hstep6
      have hstep7 := stepCounter_at_dec hc (i := 7) (by simp [popHead]) rfl (rg.set k 1)
      have hstep8 := stepCounter_at_jz hc (i := 8) (by simp [popHead]) rfl (rg.set k 0)
      rw [list_getD_set_eq hlt_k, Nat.sub_self, List.set_set] at hstep7
      simp only [list_getD_set_eq hlt_k, ↓reduceIte] at hstep8
      rw [show base + 7 + 5 * 4 = base + 27 by omega]
      exact .trans (.single hstep1) (.trans (.single hstep2)
        (.trans (.single hstep3) (.trans (.single hstep4)
        (.trans (.single hstep5) (.trans (.single hstep6)
        (.trans (.single hstep7) (.single hstep8)))))))
  | succ q ih =>
    have hlt_k : k < rg.length := by omega
    have hlt_4 : 4 < rg.length := by omega
    have hne : k ≠ 4 := by omega
    have hk5 : k ≠ 5 := by omega
    have h1 := stepCounter_at_dec hc (i := 1) (by simp [popHead]) rfl rg
    have h2 := stepCounter_at_jz hc (i := 2) (by simp [popHead]) rfl (rg.set k (d + 5 * q + 4))
    have h3 := stepCounter_at_dec hc (i := 3) (by simp [popHead]) rfl (rg.set k (d + 5 * q + 4))
    have h4' := stepCounter_at_jz hc (i := 4) (by simp [popHead]) rfl (rg.set k (d + 5 * q + 3))
    have h5' := stepCounter_at_dec hc (i := 5) (by simp [popHead]) rfl (rg.set k (d + 5 * q + 3))
    have h6 := stepCounter_at_jz hc (i := 6) (by simp [popHead]) rfl (rg.set k (d + 5 * q + 2))
    have h7 := stepCounter_at_dec hc (i := 7) (by simp [popHead]) rfl (rg.set k (d + 5 * q + 2))
    have h8 := stepCounter_at_jz hc (i := 8) (by simp [popHead]) rfl (rg.set k (d + 5 * q + 1))
    have h9 := stepCounter_at_dec hc (i := 9) (by simp [popHead]) rfl (rg.set k (d + 5 * q + 1))
    have h10 := stepCounter_at_inc hc (i := 10) (by simp [popHead]) rfl (rg.set k (d + 5 * q))
    have h11 := stepCounter_at_jz hc (i := 11) (by simp [popHead]) rfl
      ((rg.set k (d + 5 * q)).set 4 (s + 1))
    simp only [hrk, list_getD_set_eq hlt_k, list_getD_set_ne hne,
      List.set_set, h4] at h1 h3 h5' h7 h9 h10
    simp only [list_getD_set_eq hlt_k, list_getD_set_ne hk5,
      list_getD_set_ne (by omega : 4 ≠ 5), h5] at h2 h4' h6 h8 h11
    have hc1 : d + 5 * (q + 1) - 1 = d + 5 * q + 4 := by omega
    rw [hc1] at h1
    simp only [show d + 5 * q + 4 ≠ 0 by omega, show d + 5 * q + 3 ≠ 0 by omega,
      show d + 5 * q + 2 ≠ 0 by omega, show d + 5 * q + 1 ≠ 0 by omega,
      ↓reduceIte] at h2 h4' h6 h8 h11
    have hc2 : (d + 5 * q + 4) - 1 = d + 5 * q + 3 := by omega
    have hc3 : (d + 5 * q + 3) - 1 = d + 5 * q + 2 := by omega
    have hc4 : (d + 5 * q + 2) - 1 = d + 5 * q + 1 := by omega
    have hc5 : (d + 5 * q + 1) - 1 = d + 5 * q := by omega
    rw [hc2] at h3; rw [hc3] at h5'; rw [hc4] at h7; rw [hc5] at h9
    let rg' := (rg.set k (d + 5 * q)).set 4 (s + 1)
    have hloop : CounterReaches instrs ⟨base + 1, rg⟩ ⟨base + 1, rg'⟩ :=
      .trans (.single h1) (.trans (.single h2) (.trans (.single h3) (.trans (.single h4')
        (.trans (.single h5') (.trans (.single h6) (.trans (.single h7) (.trans (.single h8)
        (.trans (.single h9) (.trans (.single h10) (.single h11))))))))))
    have hrec := ih (s + 1) rg' (by simp [rg', hlen])
      (by simp only [rg', list_getD_set_ne (by omega : 4 ≠ 5), list_getD_set_ne hk5, h5])
      (by dsimp only [rg']; exact list_getD_set_eq (by simp [hlen]))
      (by simp only [rg', list_getD_set_ne hne.symm, list_getD_set_eq hlt_k])
    have hk4 : (rg'.set k 0).set 4 (s + 1 + q) = (rg.set k 0).set 4 (s + (q + 1)) := by
      dsimp only [rg']
      rw [list_set_comm (i := 4) (j := k) hne.symm, List.set_set, List.set_set]
      congr 1; omega
    rw [hk4] at hrec
    exact Relation.ReflTransGen.trans hloop hrec

theorem reaches_popBlock_cons {instrs : List CounterInstr}
    {base k t0 t1 t2 t3 t4 d q : ℕ} (hk : k < 4)
    (hcode : CodeAt instrs base (popBlock base k t0 t1 t2 t3 t4))
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (regs : List ℕ) (hlen : regs.length = 6)
    (h4 : regs.getD 4 0 = 0) (h5 : regs.getD 5 0 = 0) (hrk : regs.getD k 0 = d + 5 * q) :
    CounterReaches instrs ⟨base, regs⟩
      ⟨match d with | 1 => t1 | 2 => t2 | 3 => t3 | _ => t4, regs.set k q⟩ := by
  have hlt_k : k < regs.length := by omega
  have hlt_4 : 4 < regs.length := by omega
  have hne : k ≠ 4 := by omega
  have hk5 : k ≠ 5 := by omega
  have hc := codeAt_popHead hcode
  have h0 := stepCounter_at_jz hc (i := 0) (by simp [popHead]) rfl regs
  simp only [Nat.add_zero, hrk, show d + 5 * q ≠ 0 by omega, ↓reduceIte] at h0
  have hloop := reaches_popLoop hk hcode hd1 hd4 q 0 regs hlen h5 h4 hrk
  rw [Nat.zero_add] at hloop
  let rg1 := (regs.set k 0).set 4 q
  have hrg1_len : rg1.length = 6 := by simp [rg1, hlen]
  have hrg1_5 : rg1.getD 5 0 = 0 := by
    simp only [rg1, list_getD_set_ne (by omega : 4 ≠ 5), list_getD_set_ne hk5, h5]
  have hmv_eq : (rg1.set 4 0).set k (rg1.getD k 0 + rg1.getD 4 0) = regs.set k q := by
    dsimp only [rg1]
    rw [list_getD_set_ne hne.symm, list_getD_set_eq hlt_k,
      list_getD_set_eq (by simp [hlen]), Nat.zero_add, List.set_set]
    have h4z : (regs.set k 0).set 4 0 = regs.set k 0 := by
      apply list_set_getD_eq (by simp [hlen])
      simp only [list_getD_set_ne hne, h4]
    rw [h4z, List.set_set]
  have extract_mv : ∀ off ∈ ([12, 17, 22, 27] : List ℕ),
      CodeAt instrs (base + off) (move4ToBlock (base + off) k) := by
    intro off hoff i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    have hi4 : i < 4 := by simpa [move4ToBlock] using hi
    have htot : off + i < (popBlock base k t0 t1 t2 t3 t4).length := by
      rcases hoff with rfl | rfl | rfl | rfl <;>
        · simp [popBlock, move4ToBlock]; omega
    have hs := hcode (off + i) htot
    rw [Nat.add_assoc, hs]
    rcases hoff with rfl | rfl | rfl | rfl <;>
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [popBlock, move4ToBlock]
  have extract_jmp : ∀ off tgt,
      (off = 16 ∧ tgt = t1) ∨ (off = 21 ∧ tgt = t2) ∨
      (off = 26 ∧ tgt = t3) ∨ (off = 31 ∧ tgt = t4) →
      instrs[base + off]? = some (.jz 5 tgt) := by
    intro off tgt hoff
    have htot : off < (popBlock base k t0 t1 t2 t3 t4).length := by
      rcases hoff with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        · simp [popBlock, move4ToBlock]
    have hs := hcode off htot
    rw [hs]
    rcases hoff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl | rfl | rfl | rfl
  · have hmv := reaches_move4To hk (extract_mv 12 (by simp)) rg1 hrg1_len hrg1_5
    have hmv' : CounterReaches instrs ⟨base + 7 + 5 * 1, rg1⟩ ⟨base + 16, regs.set k q⟩ := by
      simpa only [rg1, hmv_eq, show base + 7 + 5 * 1 = base + 12 by omega,
        show base + 12 + 4 = base + 16 by omega] using hmv
    have hj := extract_jmp 16 t1 (Or.inl ⟨rfl, rfl⟩)
    have hstepj : stepCounter instrs ⟨base + 16, regs.set k q⟩ = some ⟨t1, regs.set k q⟩ := by
      simp only [stepCounter, hj, list_getD_set_ne hk5, h5, ↓reduceIte]
    exact .trans (.single h0) (.trans hloop (.trans hmv' (.single hstepj)))
  · have hmv := reaches_move4To hk (extract_mv 17 (by simp)) rg1 hrg1_len hrg1_5
    have hmv' : CounterReaches instrs ⟨base + 7 + 5 * 2, rg1⟩ ⟨base + 21, regs.set k q⟩ := by
      simpa only [rg1, hmv_eq, show base + 7 + 5 * 2 = base + 17 by omega,
        show base + 17 + 4 = base + 21 by omega] using hmv
    have hj := extract_jmp 21 t2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hstepj : stepCounter instrs ⟨base + 21, regs.set k q⟩ = some ⟨t2, regs.set k q⟩ := by
      simp only [stepCounter, hj, list_getD_set_ne hk5, h5, ↓reduceIte]
    exact .trans (.single h0) (.trans hloop (.trans hmv' (.single hstepj)))
  · have hmv := reaches_move4To hk (extract_mv 22 (by simp)) rg1 hrg1_len hrg1_5
    have hmv' : CounterReaches instrs ⟨base + 7 + 5 * 3, rg1⟩ ⟨base + 26, regs.set k q⟩ := by
      simpa only [rg1, hmv_eq, show base + 7 + 5 * 3 = base + 22 by omega,
        show base + 22 + 4 = base + 26 by omega] using hmv
    have hj := extract_jmp 26 t3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hstepj : stepCounter instrs ⟨base + 26, regs.set k q⟩ = some ⟨t3, regs.set k q⟩ := by
      simp only [stepCounter, hj, list_getD_set_ne hk5, h5, ↓reduceIte]
    exact .trans (.single h0) (.trans hloop (.trans hmv' (.single hstepj)))
  · have hmv := reaches_move4To hk (extract_mv 27 (by simp)) rg1 hrg1_len hrg1_5
    have hmv' : CounterReaches instrs ⟨base + 7 + 5 * 4, rg1⟩ ⟨base + 31, regs.set k q⟩ := by
      simpa only [rg1, hmv_eq, show base + 7 + 5 * 4 = base + 27 by omega,
        show base + 27 + 4 = base + 31 by omega] using hmv
    have hj := extract_jmp 31 t4 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    have hstepj : stepCounter instrs ⟨base + 31, regs.set k q⟩ = some ⟨t4, regs.set k q⟩ := by
      simp only [stepCounter, hj, list_getD_set_ne hk5, h5, ↓reduceIte]
    exact .trans (.single h0) (.trans hloop (.trans hmv' (.single hstepj)))

end MacroBlocks

end Papers.arxiv_2405_10546
