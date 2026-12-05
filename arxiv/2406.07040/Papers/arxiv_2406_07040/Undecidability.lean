module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Germán Vega, Roland Groz, Catherine Oriat,
   Michael Foster, Neil Walkinshaw, Adenilso Simão, "Learning EFSM Models with Registers in
   Guards", arXiv:2406.07040, https://arxiv.org/abs/2406.07040. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.URM.Execution
public import Mathlib.Computability.Halting
public import Papers.arxiv_2406_07040.Defs

import Cslib.Computability.URM.Basic
import Mathlib.Computability.Primrec.List

/-! # Expressiveness (Turing Completeness) and Undecidability of EFSM Equivalence

Formalizes two foundational computability remarks from *Learning EFSM Models with Registers in
Guards* (`arXiv:2406.07040`):

1. **Turing Completeness of Register-Guarded EFSMs (`main.tex:186`)**:
   Every Unlimited Register Machine program `p : Cslib.URM.Program` compiles canonically into a
   deterministic, complete EFSM `urmToEFSM p` over finite states `Fin (p.length + 1)` and registers
   `Cslib.URM.Regs`, using only equality guards (`r m = r n` / `r m ≠ r n`) and basic register
   updates (`Z`, `S`, `T`), simulating `Cslib.URM.Step p` step-for-step (`urmToEFSM_step_running`,
   `urmToEFSM_step_of_running`, `urmToEFSM_halts_iff`).
2. **Undecidability of EFSM Equivalence (`main.tex:969`)**:
   For a finitary, `Primcodable` syntactic class of counter EFSMs (`FinitaryEFSM`) with computable
   register guards and updates, both concrete trace equivalence (`Cslib.LTS.TraceEq`) and
   bisimilarity (`Cslib.LTS.Bisimilarity`) are undecidable
   (`not_computablePred_finitaryEFSM_traceEq`, `not_computablePred_finitaryEFSM_bisimilar`),
   proved by a primitive-recursive reduction from Mathlib's halting problem
   (`ComputablePred.halting_problem`).
-/

public section

namespace Papers.arxiv_2406_07040

/-! ## Part 1: Exact Simulation of `Cslib.URM.Program` by Register-Guarded EFSMs (`main.tex:186`) -/

section URMSimulation

/-- Map a URM program counter `pc : ℕ` into the finite control state space `Fin (p.length + 1)`,
collapsing all halted indices `pc ≥ p.length` to the halted state `⟨p.length, _⟩`. -/
def pcToState (p : Cslib.URM.Program) (pc : ℕ) : Fin (p.length + 1) :=
  ⟨min pc p.length, Nat.lt_succ_of_le (Nat.min_le_right pc p.length)⟩

/-- Halted control state of `urmToEFSM p`. -/
def urmHaltState (p : Cslib.URM.Program) : Fin (p.length + 1) :=
  ⟨p.length, Nat.lt_succ_self p.length⟩

/-- EFSM transitions generated for instruction `instr` at program counter `i : Fin p.length`. -/
def instrTransitions (p : Cslib.URM.Program) (i : Fin p.length) (instr : Cslib.URM.Instr) :
    List (Transition (Fin (p.length + 1)) Cslib.URM.Regs
      Unit (fun _ ↦ Unit) Bool (fun _ ↦ Unit)) :=
  let srcState : Fin (p.length + 1) := ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  let nextState : Fin (p.length + 1) := ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
  match instr with
  | .Z n =>
    [ { src := srcState, inSym := (), outSym := false
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ r.write n 0
        tgt := nextState } ]
  | .S n =>
    [ { src := srcState, inSym := (), outSym := false
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ r.write n (r.read n + 1)
        tgt := nextState } ]
  | .T m n =>
    [ { src := srcState, inSym := (), outSym := false
        guard := fun _ _ ↦ true
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ r.write n (r.read m)
        tgt := nextState } ]
  | .J m n q =>
    [ { src := srcState, inSym := (), outSym := false
        guard := fun _ r ↦ decide (r.read m = r.read n)
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ r
        tgt := pcToState p q },
      { src := srcState, inSym := (), outSym := false
        guard := fun _ r ↦ decide (r.read m ≠ r.read n)
        outFun := fun _ _ ↦ ()
        updFun := fun _ r ↦ r
        tgt := nextState } ]

/-- Canonical register-guarded EFSM simulating a `Cslib.URM.Program` `p` step-for-step, emitting
`false` on each running step and `true` once halted (`main.tex:186`). -/
def urmToEFSM (p : Cslib.URM.Program) :
    EFSM (Fin (p.length + 1)) Cslib.URM.Regs Unit (fun _ ↦ Unit) Bool (fun _ ↦ Unit) where
  transitions :=
    { src := urmHaltState p, inSym := (), outSym := true
      guard := fun _ _ ↦ true
      outFun := fun _ _ ↦ ()
      updFun := fun _ r ↦ r
      tgt := urmHaltState p } ::
    (List.finRange p.length).flatMap (fun i ↦ instrTransitions p i (p[i.1]'i.2))

private theorem mem_urmToEFSM_iff (p : Cslib.URM.Program)
    (t : Transition (Fin (p.length + 1)) Cslib.URM.Regs
      Unit (fun _ ↦ Unit) Bool (fun _ ↦ Unit)) :
    t ∈ (urmToEFSM p).transitions ↔
      t = { src := urmHaltState p, inSym := (), outSym := true
            guard := fun _ _ ↦ true, outFun := fun _ _ ↦ (),
            updFun := fun _ r ↦ r, tgt := urmHaltState p } ∨
      ∃ i : Fin p.length, t ∈ instrTransitions p i (p[i.1]'i.2) := by
  simp [urmToEFSM, List.mem_flatMap]

private theorem instrTransitions_src (p : Cslib.URM.Program) (i : Fin p.length)
    (instr : Cslib.URM.Instr)
    {t : Transition (Fin (p.length + 1)) Cslib.URM.Regs
      Unit (fun _ ↦ Unit) Bool (fun _ ↦ Unit)}
    (ht : t ∈ instrTransitions p i instr) :
    t.src = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
  cases instr <;> simp only [instrTransitions, List.mem_cons, List.not_mem_nil, or_false] at ht
  · subst ht; rfl
  · subst ht; rfl
  · subst ht; rfl
  · rcases ht with rfl | rfl <;> rfl

/-- Single-step forward simulation: every URM execution step `Cslib.URM.Step p s s'` induces a
`false`-labelled concrete step in `urmToEFSM p`. -/
theorem urmToEFSM_step_running (p : Cslib.URM.Program) {s s' : Cslib.URM.State}
    (hstep : Cslib.URM.Step p s s') :
    (urmToEFSM p).Step (pcToState p s.pc, s.regs) (⟨(), ()⟩, ⟨false, ()⟩)
      (pcToState p s'.pc, s'.regs) := by
  cases hstep with
  | @zero n h =>
    have hlt : s.pc < p.length := (List.getElem?_eq_some_iff.mp h).1
    have hget : p[s.pc]'hlt = .Z n := (List.getElem?_eq_some_iff.mp h).2
    let i : Fin p.length := ⟨s.pc, hlt⟩
    have hpc : pcToState p s.pc = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
      simp [pcToState, i, Nat.min_eq_left (Nat.le_of_lt hlt)]
    have hpc' : pcToState p (s.pc + 1) = ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
      simp [pcToState, i, Nat.min_eq_left (Nat.succ_le_of_lt hlt)]
    have ht : (⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, (), false, fun _ _ ↦ true, fun _ _ ↦ (),
        fun _ r ↦ r.write n 0, ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩⟩ :
        Transition (Fin (p.length + 1)) Cslib.URM.Regs Unit (fun _ ↦ Unit) Bool (fun _ ↦ Unit)) ∈
        (urmToEFSM p).transitions := by
      rw [mem_urmToEFSM_iff]
      exact Or.inr ⟨i, by simp [instrTransitions, i, hget]⟩
    rw [hpc, hpc']
    exact EFSM.step_of_mem ht s.regs () rfl
  | @succ n h =>
    have hlt : s.pc < p.length := (List.getElem?_eq_some_iff.mp h).1
    have hget : p[s.pc]'hlt = .S n := (List.getElem?_eq_some_iff.mp h).2
    let i : Fin p.length := ⟨s.pc, hlt⟩
    have hpc : pcToState p s.pc = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
      simp [pcToState, i, Nat.min_eq_left (Nat.le_of_lt hlt)]
    have hpc' : pcToState p (s.pc + 1) = ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
      simp [pcToState, i, Nat.min_eq_left (Nat.succ_le_of_lt hlt)]
    have ht : (⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, (), false, fun _ _ ↦ true, fun _ _ ↦ (),
        fun _ r ↦ r.write n (r.read n + 1), ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩⟩ :
        Transition (Fin (p.length + 1)) Cslib.URM.Regs Unit (fun _ ↦ Unit) Bool (fun _ ↦ Unit)) ∈
        (urmToEFSM p).transitions := by
      rw [mem_urmToEFSM_iff]
      exact Or.inr ⟨i, by simp [instrTransitions, i, hget]⟩
    rw [hpc, hpc']
    exact EFSM.step_of_mem ht s.regs () rfl
  | @transfer m n h =>
    have hlt : s.pc < p.length := (List.getElem?_eq_some_iff.mp h).1
    have hget : p[s.pc]'hlt = .T m n := (List.getElem?_eq_some_iff.mp h).2
    let i : Fin p.length := ⟨s.pc, hlt⟩
    have hpc : pcToState p s.pc = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
      simp [pcToState, i, Nat.min_eq_left (Nat.le_of_lt hlt)]
    have hpc' : pcToState p (s.pc + 1) = ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
      simp [pcToState, i, Nat.min_eq_left (Nat.succ_le_of_lt hlt)]
    have ht : (⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, (), false, fun _ _ ↦ true, fun _ _ ↦ (),
        fun _ r ↦ r.write n (r.read m), ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩⟩ :
        Transition (Fin (p.length + 1)) Cslib.URM.Regs Unit (fun _ ↦ Unit) Bool (fun _ ↦ Unit)) ∈
        (urmToEFSM p).transitions := by
      rw [mem_urmToEFSM_iff]
      exact Or.inr ⟨i, by simp [instrTransitions, i, hget]⟩
    rw [hpc, hpc']
    exact EFSM.step_of_mem ht s.regs () rfl
  | @jump_eq m n q h heq =>
    have hlt : s.pc < p.length := (List.getElem?_eq_some_iff.mp h).1
    have hget : p[s.pc]'hlt = .J m n q := (List.getElem?_eq_some_iff.mp h).2
    let i : Fin p.length := ⟨s.pc, hlt⟩
    have hpc : pcToState p s.pc = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
      simp [pcToState, i, Nat.min_eq_left (Nat.le_of_lt hlt)]
    have ht : (⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, (), false,
        fun _ r ↦ decide (r.read m = r.read n), fun _ _ ↦ (),
        fun _ r ↦ r, pcToState p q⟩ :
        Transition (Fin (p.length + 1)) Cslib.URM.Regs Unit (fun _ ↦ Unit) Bool (fun _ ↦ Unit)) ∈
        (urmToEFSM p).transitions := by
      rw [mem_urmToEFSM_iff]
      exact Or.inr ⟨i, by simp [instrTransitions, i, hget]⟩
    rw [hpc]
    exact EFSM.step_of_mem ht s.regs () (by simp [heq])
  | @jump_ne m n q h hne =>
    have hlt : s.pc < p.length := (List.getElem?_eq_some_iff.mp h).1
    have hget : p[s.pc]'hlt = .J m n q := (List.getElem?_eq_some_iff.mp h).2
    let i : Fin p.length := ⟨s.pc, hlt⟩
    have hpc : pcToState p s.pc = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
      simp [pcToState, i, Nat.min_eq_left (Nat.le_of_lt hlt)]
    have hpc' : pcToState p (s.pc + 1) = ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
      simp [pcToState, i, Nat.min_eq_left (Nat.succ_le_of_lt hlt)]
    have ht : (⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, (), false,
        fun _ r ↦ decide (r.read m ≠ r.read n), fun _ _ ↦ (),
        fun _ r ↦ r, ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩⟩ :
        Transition (Fin (p.length + 1)) Cslib.URM.Regs Unit (fun _ ↦ Unit) Bool (fun _ ↦ Unit)) ∈
        (urmToEFSM p).transitions := by
      rw [mem_urmToEFSM_iff]
      exact Or.inr ⟨i, by simp [instrTransitions, i, hget]⟩
    rw [hpc, hpc']
    exact EFSM.step_of_mem ht s.regs () (by simp [hne])

/-- Any halted URM state loops on `urmHaltState p` emitting `true`. -/
theorem urmToEFSM_step_halted (p : Cslib.URM.Program) {s : Cslib.URM.State}
    (hhalted : s.isHalted p) :
    (urmToEFSM p).Step (pcToState p s.pc, s.regs) (⟨(), ()⟩, ⟨true, ()⟩)
      (pcToState p s.pc, s.regs) := by
  have hle : p.length ≤ s.pc := (Cslib.URM.State.isHalted_iff s p).mp hhalted
  have hpc : pcToState p s.pc = urmHaltState p := by
    simp [pcToState, urmHaltState, Nat.min_eq_right hle]
  have ht : (⟨urmHaltState p, (), true, fun _ _ ↦ true, fun _ _ ↦ (),
      fun _ r ↦ r, urmHaltState p⟩ :
      Transition (Fin (p.length + 1)) Cslib.URM.Regs Unit (fun _ ↦ Unit) Bool (fun _ ↦ Unit)) ∈
      (urmToEFSM p).transitions := by
    rw [mem_urmToEFSM_iff]
    exact Or.inl rfl
  rw [hpc]
  exact EFSM.step_of_mem ht s.regs () rfl

/-- `urmToEFSM p` is concretely deterministic. -/
theorem urmToEFSM_deterministic (p : Cslib.URM.Program) : (urmToEFSM p).Deterministic := by
  rw [EFSM.deterministic_iff]
  intro ⟨q, r⟩ ⟨u, v⟩ out₁ cfg₁' out₂ cfg₂' h₁ h₂
  rcases EFSM.step_iff.mp h₁ with ⟨t₁, ht₁, hf₁⟩
  rcases EFSM.step_iff.mp h₂ with ⟨t₂, ht₂, hf₂⟩
  rw [mem_urmToEFSM_iff] at ht₁ ht₂
  rcases ht₁ with rfl | ⟨i₁, hi₁⟩
  · rcases ht₂ with rfl | ⟨i₂, hi₂⟩
    · exact hf₁.unique hf₂
    · have hsrc₁ : q = urmHaltState p := hf₁.src_eq
      have hsrc₂ : q = ⟨i₂.1, Nat.lt_succ_of_lt i₂.2⟩ :=
        hf₂.src_eq.trans (instrTransitions_src p i₂ _ hi₂)
      have hlt : i₂.1 < p.length := i₂.2
      have heq : p.length = i₂.1 := congrArg Fin.val (hsrc₁.symm.trans hsrc₂)
      omega
  · rcases ht₂ with rfl | ⟨i₂, hi₂⟩
    · have hsrc₁ : q = ⟨i₁.1, Nat.lt_succ_of_lt i₁.2⟩ :=
        hf₁.src_eq.trans (instrTransitions_src p i₁ _ hi₁)
      have hsrc₂ : q = urmHaltState p := hf₂.src_eq
      have hlt : i₁.1 < p.length := i₁.2
      have heq : i₁.1 = p.length := congrArg Fin.val (hsrc₁.symm.trans hsrc₂)
      omega
    · have hsrc₁ : q = ⟨i₁.1, Nat.lt_succ_of_lt i₁.2⟩ :=
        hf₁.src_eq.trans (instrTransitions_src p i₁ _ hi₁)
      have hsrc₂ : q = ⟨i₂.1, Nat.lt_succ_of_lt i₂.2⟩ :=
        hf₂.src_eq.trans (instrTransitions_src p i₂ _ hi₂)
      have hval : i₁.1 = i₂.1 :=
        congrArg (Fin.val : Fin (p.length + 1) → ℕ) (hsrc₁.symm.trans hsrc₂)
      have hiEq : i₁ = i₂ := Fin.ext hval
      subst hiEq
      cases hinst : p[i₁.1]'i₁.2 with
      | Z n =>
        simp only [hinst, instrTransitions, List.mem_cons, List.not_mem_nil, or_false] at hi₁ hi₂
        subst hi₁ hi₂
        exact hf₁.unique hf₂
      | S n =>
        simp only [hinst, instrTransitions, List.mem_cons, List.not_mem_nil, or_false] at hi₁ hi₂
        subst hi₁ hi₂
        exact hf₁.unique hf₂
      | T m n =>
        simp only [hinst, instrTransitions, List.mem_cons, List.not_mem_nil, or_false] at hi₁ hi₂
        subst hi₁ hi₂
        exact hf₁.unique hf₂
      | J m n tgt =>
        simp only [hinst, instrTransitions, List.mem_cons, List.not_mem_nil, or_false] at hi₁ hi₂
        rcases hi₁ with rfl | rfl <;> rcases hi₂ with rfl | rfl
        · exact hf₁.unique hf₂
        · cases hf₁ with
          | mk _ _ hg₁ =>
            cases hf₂ with
            | mk _ _ hg₂ =>
              exact absurd (of_decide_eq_true hg₁) (of_decide_eq_true hg₂)
        · cases hf₁ with
          | mk _ _ hg₁ =>
            cases hf₂ with
            | mk _ _ hg₂ =>
              exact absurd (of_decide_eq_true hg₂) (of_decide_eq_true hg₁)
        · exact hf₁.unique hf₂

/-- `urmToEFSM p` is concretely complete. -/
theorem urmToEFSM_complete (p : Cslib.URM.Program) : (urmToEFSM p).Complete := by
  rw [EFSM.complete_iff]
  intro ⟨q, r⟩ ⟨u, v⟩
  by_cases hlt : q.1 < p.length
  · have hget : p[q.1]? = some (p[q.1]'hlt) := List.getElem?_eq_getElem hlt
    have hpc : pcToState p q.1 = q := Fin.ext (Nat.min_eq_left (Nat.le_of_lt hlt))
    cases hinst : p[q.1]'hlt with
    | Z n =>
      have hs : Cslib.URM.Step p ⟨q.1, r⟩ ⟨q.1 + 1, r.write n 0⟩ :=
        .zero (by simpa [hinst] using hget)
      exact ⟨⟨false, ()⟩, _, by simpa [hpc] using urmToEFSM_step_running p hs⟩
    | S n =>
      have hs : Cslib.URM.Step p ⟨q.1, r⟩ ⟨q.1 + 1, r.write n (r.read n + 1)⟩ :=
        .succ (by simpa [hinst] using hget)
      exact ⟨⟨false, ()⟩, _, by simpa [hpc] using urmToEFSM_step_running p hs⟩
    | T m n =>
      have hs : Cslib.URM.Step p ⟨q.1, r⟩ ⟨q.1 + 1, r.write n (r.read m)⟩ :=
        .transfer (by simpa [hinst] using hget)
      exact ⟨⟨false, ()⟩, _, by simpa [hpc] using urmToEFSM_step_running p hs⟩
    | J m n tgt =>
      by_cases heq : r.read m = r.read n
      · have hs : Cslib.URM.Step p ⟨q.1, r⟩ ⟨tgt, r⟩ :=
          .jump_eq (by simpa [hinst] using hget) heq
        exact ⟨⟨false, ()⟩, _, by simpa [hpc] using urmToEFSM_step_running p hs⟩
      · have hs : Cslib.URM.Step p ⟨q.1, r⟩ ⟨q.1 + 1, r⟩ :=
          .jump_ne (by simpa [hinst] using hget) heq
        exact ⟨⟨false, ()⟩, _, by simpa [hpc] using urmToEFSM_step_running p hs⟩
  · have hle : p.length ≤ q.1 := Nat.le_of_not_lt hlt
    have hqval : q.1 = p.length := by omega
    have hq : q = urmHaltState p := Fin.ext (by simp [urmHaltState, hqval])
    have hhalted : (⟨q.1, r⟩ : Cslib.URM.State).isHalted p :=
      (Cslib.URM.State.isHalted_iff ⟨q.1, r⟩ p).mpr hle
    have hpc : pcToState p q.1 = q := Fin.ext (by simp [pcToState, hqval])
    exact ⟨⟨true, ()⟩, (q, r), by simpa [hpc] using urmToEFSM_step_halted p hhalted⟩

/-- Backward single-step simulation: from any non-halted URM state, every step of `urmToEFSM p`
emits `false` and corresponds to a genuine `Cslib.URM.Step p`. -/
theorem urmToEFSM_step_of_running (p : Cslib.URM.Program) {s : Cslib.URM.State}
    (hrun : ¬ s.isHalted p) {out : ConcreteOut Bool (fun _ ↦ Unit)}
    {q' : Fin (p.length + 1)} {r' : Cslib.URM.Regs}
    (hstep : (urmToEFSM p).Step (pcToState p s.pc, s.regs) (⟨(), ()⟩, out) (q', r')) :
    out = ⟨false, ()⟩ ∧ ∃ s', Cslib.URM.Step p s s' ∧ q' = pcToState p s'.pc ∧ r' = s'.regs := by
  have hlt : s.pc < p.length := Nat.lt_of_not_ge ((Cslib.URM.State.isHalted_iff s p).not.mp hrun)
  have hget : p[s.pc]? = some (p[s.pc]'hlt) := List.getElem?_eq_getElem hlt
  have hex : ∃ s', Cslib.URM.Step p s s' := by
    cases hinst : p[s.pc]'hlt with
    | Z n => exact ⟨⟨s.pc + 1, s.regs.write n 0⟩, .zero (by simpa [hinst] using hget)⟩
    | S n => exact ⟨⟨s.pc + 1, s.regs.write n (s.regs.read n + 1)⟩,
        .succ (by simpa [hinst] using hget)⟩
    | T m n => exact ⟨⟨s.pc + 1, s.regs.write n (s.regs.read m)⟩,
        .transfer (by simpa [hinst] using hget)⟩
    | J m n tgt =>
      by_cases heq : s.regs.read m = s.regs.read n
      · exact ⟨⟨tgt, s.regs⟩, .jump_eq (by simpa [hinst] using hget) heq⟩
      · exact ⟨⟨s.pc + 1, s.regs⟩, .jump_ne (by simpa [hinst] using hget) heq⟩
  rcases hex with ⟨s', hs'⟩
  have hf := urmToEFSM_step_running p hs'
  rcases EFSM.deterministic_iff.mp (urmToEFSM_deterministic p) _ _ out (q', r') ⟨false, ()⟩
      (pcToState p s'.pc, s'.regs) hstep hf with ⟨hout, hcfg⟩
  rcases Prod.mk.inj hcfg with ⟨hq', hr'⟩
  exact ⟨hout, s', hs', hq', hr'⟩

private theorem urmToEFSM_exec_of_steps (p : Cslib.URM.Program) {s s' : Cslib.URM.State}
    (hsteps : Cslib.URM.Steps p s s') :
    ∃ k, (urmToEFSM p).Exec (pcToState p s.pc, s.regs)
      (List.replicate k ⟨(), ()⟩) (List.replicate k ⟨false, ()⟩) (pcToState p s'.pc, s'.regs) := by
  induction hsteps with
  | refl => exact ⟨0, EFSM.Exec.nil _ _⟩
  | tail hprev hlast ih =>
    rcases ih with ⟨k, hk⟩
    have h1 := EFSM.Exec.single (urmToEFSM_step_running p hlast)
    refine ⟨k + 1, ?_⟩
    simpa [List.replicate_succ'] using hk.append h1

private theorem urm_steps_of_exec_false (p : Cslib.URM.Program) (k : ℕ)
    {s : Cslib.URM.State} {q' : Fin (p.length + 1)} {r' : Cslib.URM.Regs}
    (hexec : (urmToEFSM p).Exec (pcToState p s.pc, s.regs)
      (List.replicate k ⟨(), ()⟩) (List.replicate k ⟨false, ()⟩) (q', r')) :
    ∃ s', Cslib.URM.Steps p s s' ∧ q' = pcToState p s'.pc ∧ r' = s'.regs := by
  induction k generalizing s with
  | zero =>
    rw [List.replicate_zero, List.replicate_zero, EFSM.exec_nil_iff] at hexec
    rcases Prod.mk.inj hexec with ⟨hq, hr⟩
    exact ⟨s, .refl, hq.symm, hr.symm⟩
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, EFSM.exec_cons_iff] at hexec
    rcases hexec with ⟨⟨q₁, r₁⟩, hstep, hrem⟩
    by_cases hh : s.isHalted p
    · have hhalt := urmToEFSM_step_halted p hh
      have hout := (EFSM.deterministic_iff.mp (urmToEFSM_deterministic p) _ _ ⟨false, ()⟩
        (q₁, r₁) ⟨true, ()⟩ (pcToState p s.pc, s.regs) hstep hhalt).1
      exact absurd (congrArg Sigma.fst hout) (by decide)
    · rcases urmToEFSM_step_of_running p hh hstep with ⟨_, s₁, hs₁, hq₁, hr₁⟩
      subst hq₁ hr₁
      rcases ih hrem with ⟨s', hsteps, hq', hr'⟩
      exact ⟨s', .head hs₁ hsteps, hq', hr'⟩

/-- **Exact Halting Correspondence (`urmToEFSM`)**:
A URM program `p` halts on `inputs` iff its compiled register-guarded EFSM `urmToEFSM p` emits
`true` after some finite number `k` of `false` running steps (`main.tex:186`). -/
theorem urmToEFSM_halts_iff (p : Cslib.URM.Program) (inputs : List ℕ) :
    Cslib.URM.Halts p inputs ↔
      ∃ k, (urmToEFSM p).runAbsOut (urmToEFSM_complete p)
        (pcToState p 0, Cslib.URM.Regs.ofInputs inputs)
        (List.replicate (k + 1) ⟨(), ()⟩) = List.replicate k false ++ [true] := by
  constructor
  · rintro ⟨s', hsteps, hhalted⟩
    rcases urmToEFSM_exec_of_steps p hsteps with ⟨k, hk⟩
    have hlast := EFSM.Exec.single (urmToEFSM_step_halted p hhalted)
    have hfull : (urmToEFSM p).Exec (pcToState p 0, Cslib.URM.Regs.ofInputs inputs)
        (List.replicate (k + 1) ⟨(), ()⟩)
        (List.replicate k ⟨false, ()⟩ ++ [⟨true, ()⟩]) (pcToState p s'.pc, s'.regs) := by
      have happ := hk.append hlast
      rw [← List.replicate_succ'] at happ
      exact happ
    refine ⟨k, ?_⟩
    rw [(urmToEFSM p).runAbsOut_eq_of_exec (urmToEFSM_deterministic p) (urmToEFSM_complete p) hfull]
    simp
  · rintro ⟨k, hrun⟩
    have hexec := (urmToEFSM p).exec_runOut_runCfg (urmToEFSM_complete p)
      (pcToState p 0, Cslib.URM.Regs.ofInputs inputs) (List.replicate (k + 1) ⟨(), ()⟩)
    rw [List.replicate_succ'] at hexec
    rcases hexec.split with ⟨ys₁, ys₂, ⟨q₁, r₁⟩, hysEq, hex₁, hex₂⟩
    have hrun' : abstractOutWord (ys₁ ++ ys₂) = List.replicate k false ++ [true] := by
      rw [← hysEq, ← (urmToEFSM p).runAbsOut_eq_abstractOutWord, ← List.replicate_succ']
      exact hrun
    have hlen₁ : (abstractOutWord ys₁).length = k := by
      rw [abstractOutWord_length, ← hex₁.length_eq, List.length_replicate]
    rw [abstractOutWord_append] at hrun'
    have hsplit := List.append_inj hrun' (by simp [hlen₁])
    have hys₁Eq : ys₁ = List.replicate k ⟨false, ()⟩ := by
      apply List.ext_getElem
      · rw [← hex₁.length_eq, List.length_replicate, List.length_replicate]
      · intro i hi₁ hi₂
        have hget := congrArg (fun l ↦ l[i]?) hsplit.1
        have hi' : i < ys₁.length := hi₁
        have hi₂' : i < k := by simpa [List.length_replicate] using hi₂
        simp only [abstractOutWord_getElem?, List.getElem?_eq_getElem hi', Option.map_some,
          List.getElem?_replicate, hi₂', ↓reduceIte] at hget
        have hget' : abstractOut ys₁[i] = false := Option.some.inj hget
        cases hy : ys₁[i] with
        | mk b u =>
          cases u
          have hb : b = false := by simpa [hy] using hget'
          subst hb
          simp
    rw [hys₁Eq] at hex₁
    have hex₁' : (urmToEFSM p).Exec
        (pcToState p (Cslib.URM.State.init inputs).pc, (Cslib.URM.State.init inputs).regs)
        (List.replicate k ⟨(), ()⟩) (List.replicate k ⟨false, ()⟩) (q₁, r₁) := hex₁
    rcases urm_steps_of_exec_false p k hex₁' with ⟨s₁, hsteps, hq₁, hr₁⟩
    subst hq₁ hr₁
    cases ys₂ with
    | nil => exact absurd hex₂.length_eq (by simp)
    | cons y₂ tl₂ =>
      cases tl₂ with
      | cons _ _ => exact absurd hex₂.length_eq (by simp)
      | nil =>
        have hy₂ : abstractOut y₂ = true := by
          have := hsplit.2
          simp only [abstractOutWord_cons, abstractOutWord_nil, List.cons.injEq, and_true] at this
          exact this
        rw [EFSM.exec_cons_iff] at hex₂
        rcases hex₂ with ⟨⟨q₂, r₂⟩, hstep₂, _⟩
        by_cases hh : s₁.isHalted p
        · exact ⟨s₁, hsteps, hh⟩
        · rcases urmToEFSM_step_of_running p hh hstep₂ with ⟨hyf, _⟩
          rw [hyf, abstractOut_mk] at hy₂
          exact absurd hy₂ (by decide)

end URMSimulation

/-! ## Part 2: Undecidability of EFSM Equivalence (`main.tex:969`) -/

section EFSMUndecidability

/-- Syntactic guard expressions over a natural-number register `r : ℕ`, including comparison guards
and primitive-recursive bounded step checks (`Nat.Partrec.Code.evaln`). -/
inductive GuardExpr : Type where
  | constTrue
  | regLt (bound : ℕ)
  | regGe (bound : ℕ)
  | evalnNone (c : Nat.Partrec.Code)
  | evalnSome (c : Nat.Partrec.Code)

/-- Syntactic register update expressions over a natural-number register `r : ℕ`. -/
inductive UpdExpr : Type where
  | id
  | setZero
  | addConst (k : ℕ)

/-- Syntactic transition of a finitary counter EFSM. -/
structure FinitaryTransition : Type where
  /-- Source control state. -/
  src : ℕ
  /-- Abstract output symbol. -/
  outSym : Bool
  /-- Syntactic guard expression. -/
  guard : GuardExpr
  /-- Syntactic register update expression. -/
  upd : UpdExpr
  /-- Target control state. -/
  tgt : ℕ

/-- Finitary syntactic EFSM description `(initState, initReg, transitions)`. -/
structure FinitaryEFSM : Type where
  /-- Initial control state. -/
  initState : ℕ
  /-- Initial register value. -/
  initReg : ℕ
  /-- Finite list of syntactic transitions. -/
  transitions : List FinitaryTransition

/-- Semantic evaluation of a syntactic guard expression. -/
def GuardExpr.eval : GuardExpr → ℕ → Bool
  | .constTrue, _ => true
  | .regLt b, r => decide (r < b)
  | .regGe b, r => decide (b ≤ r)
  | .evalnNone c, r => (c.evaln r 0).isNone
  | .evalnSome c, r => (c.evaln r 0).isSome

/-- Semantic evaluation of a syntactic update expression. -/
def UpdExpr.eval : UpdExpr → ℕ → ℕ
  | .id, r => r
  | .setZero, _ => 0
  | .addConst k, r => r + k

/-- Interpret a `FinitaryTransition` as a genuine `Transition`. -/
def FinitaryTransition.toTransition (t : FinitaryTransition) :
    Transition ℕ ℕ Unit (fun _ ↦ Unit) Bool (fun _ ↦ Unit) where
  src := t.src
  inSym := ()
  outSym := t.outSym
  guard _ r := t.guard.eval r
  outFun _ _ := ()
  updFun _ r := t.upd.eval r
  tgt := t.tgt

/-- Interpret a `FinitaryEFSM` as a genuine `EFSM`. -/
def FinitaryEFSM.toEFSM (M : FinitaryEFSM) :
    EFSM ℕ ℕ Unit (fun _ ↦ Unit) Bool (fun _ ↦ Unit) where
  transitions := M.transitions.map FinitaryTransition.toTransition

/-- Trace equivalence (`Cslib.LTS.TraceEq`) of two finitary EFSMs from their initial
configurations. -/
def FinitaryEFSM.TraceEquiv (M₁ M₂ : FinitaryEFSM) : Prop :=
  Cslib.LTS.TraceEq M₁.toEFSM.toLTS M₂.toEFSM.toLTS
    (M₁.initState, M₁.initReg) (M₂.initState, M₂.initReg)

/-- Bisimilarity (`Cslib.LTS.Bisimilarity`) of two finitary EFSMs from their initial
configurations. -/
def FinitaryEFSM.Bisimilar (M₁ M₂ : FinitaryEFSM) : Prop :=
  Cslib.LTS.Bisimilarity M₁.toEFSM.toLTS M₂.toEFSM.toLTS
    (M₁.initState, M₁.initReg) (M₂.initState, M₂.initReg)

/-- Encoding equivalence for `GuardExpr` supporting `Primcodable`. -/
def guardExprEquiv :
    GuardExpr ≃ Unit ⊕ (ℕ ⊕ ℕ) ⊕ (Nat.Partrec.Code ⊕ Nat.Partrec.Code) where
  toFun
    | .constTrue => Sum.inl ()
    | .regLt b => Sum.inr (Sum.inl (Sum.inl b))
    | .regGe b => Sum.inr (Sum.inl (Sum.inr b))
    | .evalnNone c => Sum.inr (Sum.inr (Sum.inl c))
    | .evalnSome c => Sum.inr (Sum.inr (Sum.inr c))
  invFun
    | Sum.inl () => .constTrue
    | Sum.inr (Sum.inl (Sum.inl b)) => .regLt b
    | Sum.inr (Sum.inl (Sum.inr b)) => .regGe b
    | Sum.inr (Sum.inr (Sum.inl c)) => .evalnNone c
    | Sum.inr (Sum.inr (Sum.inr c)) => .evalnSome c
  left_inv g := by cases g <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | (b | b) | (c | c) <;> rfl

/-- Encoding equivalence for `UpdExpr` supporting `Primcodable`. -/
def updExprEquiv : UpdExpr ≃ Unit ⊕ (Unit ⊕ ℕ) where
  toFun
    | .id => Sum.inl ()
    | .setZero => Sum.inr (Sum.inl ())
    | .addConst k => Sum.inr (Sum.inr k)
  invFun
    | Sum.inl () => .id
    | Sum.inr (Sum.inl ()) => .setZero
    | Sum.inr (Sum.inr k) => .addConst k
  left_inv u := by cases u <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (⟨⟩ | k) <;> rfl

/-- Encoding equivalence for `FinitaryTransition` supporting `Primcodable`. -/
def finitaryTransitionEquiv :
    FinitaryTransition ≃ ℕ × Bool × GuardExpr × UpdExpr × ℕ where
  toFun t := (t.src, t.outSym, t.guard, t.upd, t.tgt)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv t := by cases t; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _⟩; rfl

/-- Encoding equivalence for `FinitaryEFSM` supporting `Primcodable`. -/
def finitaryEFSMEquiv :
    FinitaryEFSM ≃ ℕ × ℕ × List FinitaryTransition where
  toFun M := (M.initState, M.initReg, M.transitions)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv M := by cases M; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

instance instPrimcodableGuardExpr : Primcodable GuardExpr :=
  Primcodable.ofEquiv _ guardExprEquiv

instance instPrimcodableUpdExpr : Primcodable UpdExpr :=
  Primcodable.ofEquiv _ updExprEquiv

instance instPrimcodableFinitaryTransition : Primcodable FinitaryTransition :=
  Primcodable.ofEquiv _ finitaryTransitionEquiv

instance instPrimcodableFinitaryEFSM : Primcodable FinitaryEFSM :=
  Primcodable.ofEquiv _ finitaryEFSMEquiv

/-- Halting-monitor EFSM `M_c` for a partial recursive code `c : Nat.Partrec.Code`: on step `r`,
emits `false` if `c.evaln r 0 = none` and `true` if `c.evaln r 0` is `some`, incrementing `r`. -/
def haltingMonitorEFSM (c : Nat.Partrec.Code) : FinitaryEFSM where
  initState := 0
  initReg := 0
  transitions :=
    [ ⟨0, false, .evalnNone c, .addConst 1, 0⟩,
      ⟨0, true, .evalnSome c, .addConst 1, 0⟩ ]

/-- Constant-`false` reference counter EFSM. -/
def alwaysFalseEFSM : FinitaryEFSM where
  initState := 0
  initReg := 0
  transitions := [⟨0, false, .constTrue, .addConst 1, 0⟩]

private theorem primrec_haltingMonitorEFSM : Primrec haltingMonitorEFSM := by
  have h1 : Primrec (fun c : Nat.Partrec.Code ↦ GuardExpr.evalnNone c) := by
    have heq : (fun c : Nat.Partrec.Code ↦ GuardExpr.evalnNone c) =
        fun c ↦ guardExprEquiv.symm (Sum.inr (Sum.inr (Sum.inl c))) := rfl
    rw [heq]
    exact (Primrec.of_equiv_symm (e := guardExprEquiv)).comp
      (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id)))
  have h2 : Primrec (fun c : Nat.Partrec.Code ↦ GuardExpr.evalnSome c) := by
    have heq : (fun c : Nat.Partrec.Code ↦ GuardExpr.evalnSome c) =
        fun c ↦ guardExprEquiv.symm (Sum.inr (Sum.inr (Sum.inr c))) := rfl
    rw [heq]
    exact (Primrec.of_equiv_symm (e := guardExprEquiv)).comp
      (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.id)))
  have ht1 : Primrec (fun c : Nat.Partrec.Code ↦
      (⟨0, false, .evalnNone c, .addConst 1, 0⟩ : FinitaryTransition)) := by
    have heq : (fun c : Nat.Partrec.Code ↦
        (⟨0, false, .evalnNone c, .addConst 1, 0⟩ : FinitaryTransition)) =
        fun c ↦ finitaryTransitionEquiv.symm
          (0, false, GuardExpr.evalnNone c, UpdExpr.addConst 1, 0) := rfl
    rw [heq]
    exact (Primrec.of_equiv_symm (e := finitaryTransitionEquiv)).comp
      (Primrec.pair (Primrec.const 0)
        (Primrec.pair (Primrec.const false)
          (Primrec.pair h1 (Primrec.pair (Primrec.const (UpdExpr.addConst 1)) (Primrec.const 0)))))
  have ht2 : Primrec (fun c : Nat.Partrec.Code ↦
      (⟨0, true, .evalnSome c, .addConst 1, 0⟩ : FinitaryTransition)) := by
    have heq : (fun c : Nat.Partrec.Code ↦
        (⟨0, true, .evalnSome c, .addConst 1, 0⟩ : FinitaryTransition)) =
        fun c ↦ finitaryTransitionEquiv.symm
          (0, true, GuardExpr.evalnSome c, UpdExpr.addConst 1, 0) := rfl
    rw [heq]
    exact (Primrec.of_equiv_symm (e := finitaryTransitionEquiv)).comp
      (Primrec.pair (Primrec.const 0)
        (Primrec.pair (Primrec.const true)
          (Primrec.pair h2 (Primrec.pair (Primrec.const (UpdExpr.addConst 1)) (Primrec.const 0)))))
  have hlist : Primrec (fun c : Nat.Partrec.Code ↦
      ([⟨0, false, .evalnNone c, .addConst 1, 0⟩,
        ⟨0, true, .evalnSome c, .addConst 1, 0⟩] : List FinitaryTransition)) :=
    Primrec.list_cons.comp ht1 (Primrec.list_cons.comp ht2 (Primrec.const []))
  have heq : haltingMonitorEFSM =
      fun c ↦ finitaryEFSMEquiv.symm (0, 0,
        [⟨0, false, .evalnNone c, .addConst 1, 0⟩,
         ⟨0, true, .evalnSome c, .addConst 1, 0⟩]) := rfl
  rw [heq]
  exact (Primrec.of_equiv_symm (e := finitaryEFSMEquiv)).comp
    (Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.const 0) hlist))

private theorem haltingMonitorEFSM_deterministic (c : Nat.Partrec.Code) :
    (haltingMonitorEFSM c).toEFSM.Deterministic := by
  rw [EFSM.deterministic_iff]
  intro ⟨s, r⟩ ⟨u, v⟩ out₁ cfg₁' out₂ cfg₂' h₁ h₂
  rcases EFSM.step_iff.mp h₁ with ⟨t₁, ht₁, hf₁⟩
  rcases EFSM.step_iff.mp h₂ with ⟨t₂, ht₂, hf₂⟩
  simp only [haltingMonitorEFSM, FinitaryEFSM.toEFSM, FinitaryTransition.toTransition,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht₁ ht₂
  rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
  · exact hf₁.unique hf₂
  · cases hf₁ with
    | mk _ _ hg₁ =>
      cases hf₂ with
      | mk _ _ hg₂ =>
        cases hopt : c.evaln r 0 <;> simp [GuardExpr.eval, hopt] at hg₁ hg₂
  · cases hf₁ with
    | mk _ _ hg₁ =>
      cases hf₂ with
      | mk _ _ hg₂ =>
        cases hopt : c.evaln r 0 <;> simp [GuardExpr.eval, hopt] at hg₁ hg₂
  · exact hf₁.unique hf₂

private theorem alwaysFalseEFSM_deterministic : alwaysFalseEFSM.toEFSM.Deterministic := by
  rw [EFSM.deterministic_iff]
  intro ⟨s, r⟩ ⟨u, v⟩ out₁ cfg₁' out₂ cfg₂' h₁ h₂
  rcases EFSM.step_iff.mp h₁ with ⟨t₁, ht₁, hf₁⟩
  rcases EFSM.step_iff.mp h₂ with ⟨t₂, ht₂, hf₂⟩
  simp only [alwaysFalseEFSM, FinitaryEFSM.toEFSM, FinitaryTransition.toTransition,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht₁ ht₂
  subst ht₁ ht₂
  exact hf₁.unique hf₂

private theorem alwaysFalseEFSM_step_iff (r : ℕ)
    (ev : ConcreteIn Unit (fun _ ↦ Unit) × ConcreteOut Bool (fun _ ↦ Unit)) (cfg' : ℕ × ℕ) :
    alwaysFalseEFSM.toEFSM.Step (0, r) ev cfg' ↔
      ev = (⟨(), ()⟩, ⟨false, ()⟩) ∧ cfg' = (0, r + 1) := by
  rcases ev with ⟨inp, out⟩
  constructor
  · intro h
    rcases EFSM.step_iff.mp h with ⟨t, ht, hf⟩
    simp only [alwaysFalseEFSM, FinitaryEFSM.toEFSM, FinitaryTransition.toTransition,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    cases hf
    exact ⟨rfl, rfl⟩
  · rintro ⟨hev, rfl⟩
    rcases Prod.mk.inj hev with ⟨rfl, rfl⟩
    have ht : FinitaryTransition.toTransition ⟨0, false, .constTrue, .addConst 1, 0⟩ ∈
        alwaysFalseEFSM.toEFSM.transitions := by
      simp [alwaysFalseEFSM, FinitaryEFSM.toEFSM]
    exact EFSM.step_of_mem ht r () rfl

private theorem haltingMonitorEFSM_step_iff (c : Nat.Partrec.Code) (r : ℕ)
    (ev : ConcreteIn Unit (fun _ ↦ Unit) × ConcreteOut Bool (fun _ ↦ Unit)) (cfg' : ℕ × ℕ) :
    (haltingMonitorEFSM c).toEFSM.Step (0, r) ev cfg' ↔
      ev = (⟨(), ()⟩, ⟨(c.evaln r 0).isSome, ()⟩) ∧ cfg' = (0, r + 1) := by
  rcases ev with ⟨inp, out⟩
  constructor
  · intro h
    rcases EFSM.step_iff.mp h with ⟨t, ht, hf⟩
    simp only [haltingMonitorEFSM, FinitaryEFSM.toEFSM, FinitaryTransition.toTransition,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> cases hf with
    | mk _ _ hg =>
      cases hopt : c.evaln r 0 <;> simp [GuardExpr.eval, hopt] at hg ⊢; rfl
  · rintro ⟨hev, rfl⟩
    rcases Prod.mk.inj hev with ⟨rfl, rfl⟩
    cases hopt : c.evaln r 0 with
    | none =>
      have ht : FinitaryTransition.toTransition ⟨0, false, .evalnNone c, .addConst 1, 0⟩ ∈
          (haltingMonitorEFSM c).toEFSM.transitions := by
        simp [haltingMonitorEFSM, FinitaryEFSM.toEFSM]
      simpa [hopt, FinitaryTransition.toTransition, UpdExpr.eval] using
        EFSM.step_of_mem ht r () (by simp [FinitaryTransition.toTransition, GuardExpr.eval, hopt])
    | some v =>
      have ht : FinitaryTransition.toTransition ⟨0, true, .evalnSome c, .addConst 1, 0⟩ ∈
          (haltingMonitorEFSM c).toEFSM.transitions := by
        simp [haltingMonitorEFSM, FinitaryEFSM.toEFSM]
      simpa [hopt, FinitaryTransition.toTransition, UpdExpr.eval] using
        EFSM.step_of_mem ht r () (by simp [FinitaryTransition.toTransition, GuardExpr.eval, hopt])

private theorem haltingMonitorEFSM_exec_length (c : Nat.Partrec.Code) (n r : ℕ) :
    (haltingMonitorEFSM c).toEFSM.toLTS.MTr (0, r)
      (List.ofFn fun i : Fin n ↦
        ((⟨(), ()⟩ : ConcreteIn Unit (fun _ ↦ Unit)),
         (⟨(c.evaln (r + i.1) 0).isSome, ()⟩ : ConcreteOut Bool (fun _ ↦ Unit))))
      (0, r + n) := by
  induction n generalizing r with
  | zero =>
    simp
  | succ n ih =>
    rw [List.ofFn_succ]
    refine Cslib.LTS.MTr.stepL (s2 := (0, r + 1)) ?_ ?_
    · rw [EFSM.toLTS_tr_iff, haltingMonitorEFSM_step_iff]
      exact ⟨rfl, rfl⟩
    · simpa [Nat.add_assoc, Nat.add_comm 1] using ih (r + 1)

private theorem alwaysFalseEFSM_mtr_all_false {r : ℕ}
    {tr : List (ConcreteIn Unit (fun _ ↦ Unit) × ConcreteOut Bool (fun _ ↦ Unit))}
    {cfg' : ℕ × ℕ}
    (hm : alwaysFalseEFSM.toEFSM.toLTS.MTr (0, r) tr cfg') :
    ∀ ev ∈ tr, ev.2 = ⟨false, ()⟩ := by
  induction tr generalizing r with
  | nil => intro ev h; exact absurd h (by simp)
  | cons ev rest ih =>
    rw [Cslib.LTS.MTr.cons_iff] at hm
    rcases hm with ⟨c₁, hs, hrem⟩
    rw [EFSM.toLTS_tr_iff, alwaysFalseEFSM_step_iff] at hs
    rcases hs with ⟨hev, hc₁⟩
    subst hc₁
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · rw [hev]
    · exact ih hrem e hmem

/-- Exact halting reduction: `haltingMonitorEFSM c` is trace-equivalent to `alwaysFalseEFSM` iff
`c` diverges on input `0`. -/
theorem haltingMonitorEFSM_traceEquiv_iff (c : Nat.Partrec.Code) :
    (haltingMonitorEFSM c).TraceEquiv alwaysFalseEFSM ↔ ¬ (c.eval 0).Dom := by
  constructor
  · intro htr hdom
    have hmem : (c.eval 0).get hdom ∈ c.eval 0 := Part.get_mem hdom
    rcases Nat.Partrec.Code.evaln_complete.mp hmem with ⟨k, hk⟩
    have hm := haltingMonitorEFSM_exec_length c (k + 1) 0
    have htrMem : (List.ofFn fun i : Fin (k + 1) ↦
        ((⟨(), ()⟩ : ConcreteIn Unit (fun _ ↦ Unit)),
         (⟨(c.evaln (0 + i.1) 0).isSome, ()⟩ : ConcreteOut Bool (fun _ ↦ Unit)))) ∈
        (haltingMonitorEFSM c).toEFSM.toLTS.traces (0, 0) := ⟨(0, 0 + (k + 1)), hm⟩
    have htr' : (haltingMonitorEFSM c).toEFSM.toLTS.traces (0, 0) =
        alwaysFalseEFSM.toEFSM.toLTS.traces (0, 0) := htr
    rw [htr'] at htrMem
    rcases htrMem with ⟨cfg', hmFalse⟩
    have hall := alwaysFalseEFSM_mtr_all_false hmFalse
    have hin : ((⟨(), ()⟩ : ConcreteIn Unit (fun _ ↦ Unit)),
        (⟨(c.evaln (0 + k) 0).isSome, ()⟩ : ConcreteOut Bool (fun _ ↦ Unit))) ∈
        (List.ofFn fun i : Fin (k + 1) ↦
          ((⟨(), ()⟩ : ConcreteIn Unit (fun _ ↦ Unit)),
           (⟨(c.evaln (0 + i.1) 0).isSome, ()⟩ : ConcreteOut Bool (fun _ ↦ Unit)))) :=
      List.mem_ofFn.mpr ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
    have hfalse := hall _ hin
    have htrue : (c.evaln k 0).isSome = true := by
      cases hopt : c.evaln k 0 with
      | none => rw [hopt] at hk; exact absurd hk (by simp)
      | some _ => rfl
    have hcontra : (c.evaln k 0).isSome = false := by
      simpa using congrArg Sigma.fst hfalse
    rw [htrue] at hcontra
    exact Bool.noConfusion hcontra
  · intro hndom
    have hnone : ∀ r, (c.evaln r 0).isSome = false := by
      intro r
      cases hopt : c.evaln r 0 with
      | none => rfl
      | some v =>
        have hv : v ∈ c.eval 0 := Nat.Partrec.Code.evaln_sound hopt
        exact absurd (Part.dom_iff_mem.mpr ⟨v, hv⟩) hndom
    have hbisim : Cslib.LTS.IsBisimulation (haltingMonitorEFSM c).toEFSM.toLTS
        alwaysFalseEFSM.toEFSM.toLTS (fun p q ↦ p = q ∧ p.1 = 0) := by
      rintro ⟨s₁, r₁⟩ ⟨s₂, r₂⟩ ⟨heq, hs⟩ ev
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      dsimp only at hs
      subst hs
      constructor
      · intro cfg' hstep
        rw [EFSM.toLTS_tr_iff, haltingMonitorEFSM_step_iff, hnone r₁] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine ⟨(0, r₁ + 1), ?_, rfl, rfl⟩
        rw [EFSM.toLTS_tr_iff, alwaysFalseEFSM_step_iff]
        exact ⟨rfl, rfl⟩
      · intro cfg' hstep
        rw [EFSM.toLTS_tr_iff, alwaysFalseEFSM_step_iff] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine ⟨(0, r₁ + 1), ?_, rfl, rfl⟩
        rw [EFSM.toLTS_tr_iff, haltingMonitorEFSM_step_iff, hnone r₁]
        exact ⟨rfl, rfl⟩
    exact hbisim.traceEq ⟨rfl, rfl⟩

/-- **Undecidability of EFSM Trace Equivalence (`main.tex:969`)**:
There is no computable decision procedure deciding concrete trace equivalence (`Cslib.LTS.TraceEq`)
of two finitary register-guarded EFSMs. -/
theorem not_computablePred_finitaryEFSM_traceEq :
    ¬ ComputablePred (fun p : FinitaryEFSM × FinitaryEFSM ↦ p.1.TraceEquiv p.2) := by
  intro hcomp
  rcases ComputablePred.computable_iff.mp hcomp with ⟨f, hf, hfeq⟩
  have hred : Computable (fun c : Nat.Partrec.Code ↦ (haltingMonitorEFSM c, alwaysFalseEFSM)) :=
    (Primrec.pair primrec_haltingMonitorEFSM (Primrec.const alwaysFalseEFSM)).to_comp
  have hnotHalt : ComputablePred (fun c : Nat.Partrec.Code ↦ ¬ (c.eval 0).Dom) := by
    refine ComputablePred.computable_iff.mpr ⟨fun c ↦ f (haltingMonitorEFSM c, alwaysFalseEFSM),
      hf.comp hred, ?_⟩
    funext c
    have hfc : (haltingMonitorEFSM c).TraceEquiv alwaysFalseEFSM =
        (f (haltingMonitorEFSM c, alwaysFalseEFSM) : Prop) :=
      congrFun hfeq (haltingMonitorEFSM c, alwaysFalseEFSM)
    rw [← hfc]
    exact propext (haltingMonitorEFSM_traceEquiv_iff c).symm
  have hHalt : ComputablePred (fun c : Nat.Partrec.Code ↦ (c.eval 0).Dom) :=
    hnotHalt.not.of_eq fun _ ↦ not_not
  exact ComputablePred.halting_problem 0 hHalt

/-- **Undecidability of EFSM Bisimilarity (`main.tex:969`)**:
There is no computable decision procedure deciding bisimilarity (`Cslib.LTS.Bisimilarity`) of two
finitary register-guarded EFSMs. -/
theorem not_computablePred_finitaryEFSM_bisimilar :
    ¬ ComputablePred (fun p : FinitaryEFSM × FinitaryEFSM ↦ p.1.Bisimilar p.2) := by
  intro hcomp
  rcases ComputablePred.computable_iff.mp hcomp with ⟨f, hf, hfeq⟩
  have hred : Computable (fun c : Nat.Partrec.Code ↦ (haltingMonitorEFSM c, alwaysFalseEFSM)) :=
    (Primrec.pair primrec_haltingMonitorEFSM (Primrec.const alwaysFalseEFSM)).to_comp
  have hnotHalt : ComputablePred (fun c : Nat.Partrec.Code ↦ ¬ (c.eval 0).Dom) := by
    refine ComputablePred.computable_iff.mpr ⟨fun c ↦ f (haltingMonitorEFSM c, alwaysFalseEFSM),
      hf.comp hred, ?_⟩
    funext c
    have hfc : (haltingMonitorEFSM c).Bisimilar alwaysFalseEFSM =
        (f (haltingMonitorEFSM c, alwaysFalseEFSM) : Prop) :=
      congrFun hfeq (haltingMonitorEFSM c, alwaysFalseEFSM)
    rw [← hfc]
    refine propext ?_
    rw [← haltingMonitorEFSM_traceEquiv_iff c, FinitaryEFSM.Bisimilar, FinitaryEFSM.TraceEquiv]
    exact (bisimilarity_iff_traceEq_of_deterministic
      (haltingMonitorEFSM_deterministic c) alwaysFalseEFSM_deterministic _ _).symm
  have hHalt : ComputablePred (fun c : Nat.Partrec.Code ↦ (c.eval 0).Dom) :=
    hnotHalt.not.of_eq fun _ ↦ not_not
  exact ComputablePred.halting_problem 0 hHalt

end EFSMUndecidability

end Papers.arxiv_2406_07040

end
