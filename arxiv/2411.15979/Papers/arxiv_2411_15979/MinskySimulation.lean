module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, Cheng Zhang,
   Marco Gaboardi, "Kleene algebra with commutativity conditions is undecidable",
   arXiv:2411.15979 (v1), https://arxiv.org/abs/2411.15979v1. Original paper copyright (c) 2024
   Arthur Azevedo de Amorim, Cheng Zhang, and Marco Gaboardi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Halting.EffectiveInseparability
public import Papers.arxiv_2411_15979.TwoCounterMachine

import PaperLib.Computability.TuringDegree.Enumeration.Basic
import Mathlib.Computability.Primrec.List
import Papers.arxiv_2411_15979.RegisterToTwoCounter
import all Papers.arxiv_2411_15979.TwoCounterMachine

/-!
# Effective Inseparability of Two-Counter Machine Halting Languages

This module proves Theorem `thm:basic-inseparability` (`arXiv:2411.15979v1`, Section 3,
`main.tex:838–870`) under standard Lean axioms by compiling a universal diagonal register
program `diagSimProg` into a two-counter machine `diagSimMachine` (`compileRegProg diagSimProg`),
prepending `2^n` via `prependPow2`, and pushing forward effective inseparability of the diagonal
fibers `TauCeti.diagonalFiber 1` and `TauCeti.diagonalFiber 0`.

## Main declarations

* `Papers.arxiv_2411_15979.acceptsOneSet`, `Papers.arxiv_2411_15979.acceptsZeroSet`,
  `Papers.arxiv_2411_15979.encodedAcceptsOneSet`,
  `Papers.arxiv_2411_15979.encodedAcceptsZeroSet`:
  the sets `A = {⟨M, x⟩ | M halts on x with 1}` and `B = {⟨M, x⟩ | M halts on x with 0}` both as
  subsets of `FinTwoCounterMachine × ℕ` and encoded into `ℕ`.
* `Papers.arxiv_2411_15979.rePred_acceptsOneSet`,
  `Papers.arxiv_2411_15979.rePred_acceptsZeroSet`: computably enumerable membership of `A` and
  `B` via primitive-recursive bounded step simulation.
* `Papers.arxiv_2411_15979.diagSimMachine`, `Papers.arxiv_2411_15979.prependDiagSim`:
  explicit diagonal two-counter machine and computable reduction from `TauCeti.diagonalFiber`.
* `Papers.arxiv_2411_15979.acceptsOneSet_effectivelyInseparable_acceptsZeroSet`,
  `Papers.arxiv_2411_15979.encodedAcceptsOneSet_effectivelyInseparable_encodedAcceptsZeroSet`,
  `Papers.arxiv_2411_15979.exists_computable_inseparable_finTwoCounterMachine`:
  effective inseparability of `(A, B)` (`thm:basic-inseparability`).

## Source correspondence

* `arXiv:2411.15979v1`, Section 3 (`\label{thm:basic-inseparability}`, `main.tex:838–870`):
  `acceptsOneSet`, `acceptsZeroSet`, `encodedAcceptsOneSet`, `encodedAcceptsZeroSet`,
  `acceptsOneSet_effectivelyInseparable_acceptsZeroSet`,
  `exists_computable_inseparable_finTwoCounterMachine`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15979

open Encodable Denumerable
open scoped Computability

/-! ### Accepting and Rejecting Halting Sets `(A, B)` and Computable Enumerability -/

/-- Set `A` of finite two-counter machine/input pairs `(M, x)` halting with output `1` (`true`). -/
def acceptsOneSet : Set (FinTwoCounterMachine × ℕ) :=
  {p | p.1.machine.HaltsWith p.2 true}

/-- Set `B` of finite two-counter machine/input pairs `(M, x)` halting with output `0` (`false`). -/
def acceptsZeroSet : Set (FinTwoCounterMachine × ℕ) :=
  {p | p.1.machine.HaltsWith p.2 false}

theorem acceptsOneSet_def :
    acceptsOneSet = {p : FinTwoCounterMachine × ℕ | p.1.machine.HaltsWith p.2 true} := by rfl

theorem acceptsZeroSet_def :
    acceptsZeroSet = {p : FinTwoCounterMachine × ℕ | p.1.machine.HaltsWith p.2 false} := by rfl

@[simp, grind =] theorem mem_acceptsOneSet {p : FinTwoCounterMachine × ℕ} :
    p ∈ acceptsOneSet ↔ p.1.machine.HaltsWith p.2 true := Iff.rfl

@[simp, grind =] theorem mem_acceptsZeroSet {p : FinTwoCounterMachine × ℕ} :
    p ∈ acceptsZeroSet ↔ p.1.machine.HaltsWith p.2 false := Iff.rfl

/-- `acceptsOneSet` and `acceptsZeroSet` are disjoint by determinism of two-counter machines. -/
theorem disjoint_acceptsOneSet_acceptsZeroSet : Disjoint acceptsOneSet acceptsZeroSet := by
  refine Set.disjoint_left.2 fun p hp1 hp0 ↦ ?_
  exact Bool.noConfusion (hp1.unique hp0)

/-- Natural-number encoding `⟨M, x⟩` of `acceptsOneSet`. -/
def encodedAcceptsOneSet : Set ℕ :=
  {k | ∃ p : FinTwoCounterMachine × ℕ, encode p = k ∧ p ∈ acceptsOneSet}

/-- Natural-number encoding `⟨M, x⟩` of `acceptsZeroSet`. -/
def encodedAcceptsZeroSet : Set ℕ :=
  {k | ∃ p : FinTwoCounterMachine × ℕ, encode p = k ∧ p ∈ acceptsZeroSet}

@[grind =] theorem mem_encodedAcceptsOneSet {k : ℕ} :
    k ∈ encodedAcceptsOneSet ↔ ∃ p ∈ acceptsOneSet, encode p = k := by
  simp [encodedAcceptsOneSet, and_comm]

@[grind =] theorem mem_encodedAcceptsZeroSet {k : ℕ} :
    k ∈ encodedAcceptsZeroSet ↔ ∃ p ∈ acceptsZeroSet, encode p = k := by
  simp [encodedAcceptsZeroSet, and_comm]

/-- `encodedAcceptsOneSet` and `encodedAcceptsZeroSet` are disjoint. -/
theorem disjoint_encodedAcceptsOneSet_encodedAcceptsZeroSet :
    Disjoint encodedAcceptsOneSet encodedAcceptsZeroSet := by
  refine Set.disjoint_left.2 fun k hk1 hk0 ↦ ?_
  obtain ⟨p₁, hp₁, h1⟩ := mem_encodedAcceptsOneSet.1 hk1
  obtain ⟨p₀, hp₀, h0⟩ := mem_encodedAcceptsZeroSet.1 hk0
  have hp : p₁ = p₀ := encode_injective (h1.trans h0.symm)
  subst hp
  exact Set.disjoint_left.1 disjoint_acceptsOneSet_acceptsZeroSet hp₁ hp₀

section Enumerability

private def machineStateNatEquiv : TwoCounterMachine.MachineState ℕ ≃ (ℕ × ℕ × ℕ) ⊕ Bool where
  toFun
    | .running q n m => .inl (q, n, m)
    | .halted x => .inr x
  invFun
    | .inl (q, n, m) => .running q n m
    | .inr x => .halted x
  left_inv s := by cases s <;> rfl
  right_inv v := by rcases v with ⟨q, n, m⟩ | x <;> rfl

private instance instPrimcodableMachineStateNat :
    Primcodable (TwoCounterMachine.MachineState ℕ) :=
  Primcodable.ofEquiv _ machineStateNatEquiv

private def rawStepInstr (q n m : ℕ) : TwoCounterInstr ℕ → TwoCounterMachine.MachineState ℕ
  | .inc .one q' => .running q' (n + 1) m
  | .inc .two q' => .running q' n (m + 1)
  | .jzdec .one q₁ q₂ => match n with | 0 => .running q₁ 0 m | p + 1 => .running q₂ p m
  | .jzdec .two q₁ q₂ => match m with | 0 => .running q₁ n 0 | p + 1 => .running q₂ n p
  | .halt x => if n = 0 ∧ m = 0 then .halted x else .running q n m

private def rawStepState (instrs : List (TwoCounterInstr ℕ)) :
    TwoCounterMachine.MachineState ℕ → TwoCounterMachine.MachineState ℕ
  | .halted x => .halted x
  | .running q n m =>
      match instrs[q]? with
      | none => .running q n m
      | some i => rawStepInstr q n m i

private theorem stepStateOrStay_map_val (M : FinTwoCounterMachine)
    (s : TwoCounterMachine.MachineState (Fin (M.numStates + 1))) :
    (M.machine.stepStateOrStay s).map Fin.val = rawStepState M.rawTuple.2.2 (s.map Fin.val) := by
  cases s with
  | halted x =>
      rw [TwoCounterMachine.stepStateOrStay_def, TwoCounterMachine.stepState_halted,
        Option.getD_none, TwoCounterMachine.MachineState.map_halted]
      rfl
  | running q n m =>
      have hlist : M.rawTuple.2.2 =
          List.ofFn fun i : Fin (M.numStates + 1) ↦ (M.machine.instr i).map Fin.val :=
        congrArg (fun p ↦ p.2.2) (FinTwoCounterMachine.rawTuple_def M)
      have hget : M.rawTuple.2.2[q.1]? = some ((M.machine.instr q).map Fin.val) := by
        rw [hlist, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact q.2),
          List.getElem_ofFn]
      rw [TwoCounterMachine.MachineState.map_running]
      dsimp only [rawStepState]
      rw [hget]
      cases hq : M.machine.instr q with
      | inc r q' =>
          rw [TwoCounterInstr.map_inc]
          cases r
          · rw [TwoCounterMachine.stepStateOrStay_of_step
              (TwoCounterMachine.stepState_running_inc_one M.machine hq n m),
              TwoCounterMachine.MachineState.map_running]
            rfl
          · rw [TwoCounterMachine.stepStateOrStay_of_step
              (TwoCounterMachine.stepState_running_inc_two M.machine hq n m),
              TwoCounterMachine.MachineState.map_running]
            rfl
      | jzdec r q₁ q₂ =>
          rw [TwoCounterInstr.map_jzdec]
          cases r
          · cases n with
            | zero =>
                rw [TwoCounterMachine.stepStateOrStay_of_step
                  (TwoCounterMachine.stepState_running_jzdec_one_zero M.machine hq m),
                  TwoCounterMachine.MachineState.map_running]
                rfl
            | succ p =>
                rw [TwoCounterMachine.stepStateOrStay_of_step
                  (TwoCounterMachine.stepState_running_jzdec_one_succ M.machine hq p m),
                  TwoCounterMachine.MachineState.map_running]
                rfl
          · cases m with
            | zero =>
                rw [TwoCounterMachine.stepStateOrStay_of_step
                  (TwoCounterMachine.stepState_running_jzdec_two_zero M.machine hq n),
                  TwoCounterMachine.MachineState.map_running]
                rfl
            | succ p =>
                rw [TwoCounterMachine.stepStateOrStay_of_step
                  (TwoCounterMachine.stepState_running_jzdec_two_succ M.machine hq n p),
                  TwoCounterMachine.MachineState.map_running]
                rfl
      | halt x =>
          rw [TwoCounterInstr.map_halt]
          by_cases hnm : n = 0 ∧ m = 0
          · rcases hnm with ⟨rfl, rfl⟩
            rw [TwoCounterMachine.stepStateOrStay_of_step
              (TwoCounterMachine.stepState_running_halt_zero M.machine hq),
              TwoCounterMachine.MachineState.map_halted]
            rfl
          · have hnone : M.machine.stepState (.running q n m) = none := by
              rw [TwoCounterMachine.stepState_running_halt M.machine hq n m]
              simp [hnm]
            have hstay : M.machine.stepStateOrStay (.running q n m) = .running q n m := by
              simp [TwoCounterMachine.stepStateOrStay_def, hnone]
            rw [hstay, TwoCounterMachine.MachineState.map_running]
            dsimp only [rawStepInstr]
            simp [hnm]

private theorem runSteps_map_val (M : FinTwoCounterMachine) (k : ℕ)
    (s : TwoCounterMachine.MachineState (Fin (M.numStates + 1))) :
    (M.machine.runSteps k s).map Fin.val =
      (rawStepState M.rawTuple.2.2)^[k] (s.map Fin.val) := by
  induction k generalizing s with
  | zero =>
      rw [TwoCounterMachine.runSteps_zero, Function.iterate_zero_apply]
  | succ k ih =>
      rw [TwoCounterMachine.runSteps_succ, Function.iterate_succ_apply,
        ih (M.machine.stepStateOrStay s), stepStateOrStay_map_val]

private theorem haltsWith_iff_exists_rawStepState (M : FinTwoCounterMachine) (x : ℕ) (b : Bool) :
    M.machine.HaltsWith x b ↔
      ∃ k : ℕ, (rawStepState M.rawTuple.2.2)^[k] (.running M.rawTuple.2.1 x 0) = .halted b := by
  rw [TwoCounterMachine.haltsWith_iff_exists_runSteps_halted]
  have hinit : M.rawTuple.2.1 = M.machine.init.1 :=
    congrArg (fun p ↦ p.2.1) (FinTwoCounterMachine.rawTuple_def M)
  refine exists_congr fun k ↦ ?_
  rw [← TwoCounterMachine.MachineState.map_eq_halted_iff Fin.val, runSteps_map_val,
    TwoCounterMachine.MachineState.map_running, hinit]

private theorem primrec_machineState_running :
    Primrec fun t : ℕ × ℕ × ℕ ↦ (TwoCounterMachine.MachineState.running t.1 t.2.1 t.2.2) :=
  (Primrec.of_equiv_symm.comp Primrec.sumInl).of_eq fun _ ↦ rfl

private def rawStepInc (s : ℕ × ℕ × ℕ) (p : CounterId × ℕ) : TwoCounterMachine.MachineState ℕ :=
  cond (decide (p.1 = .one))
    (.running p.2 (s.2.1 + 1) s.2.2)
    (.running p.2 s.2.1 (s.2.2 + 1))

private def rawStepJzdec (s : ℕ × ℕ × ℕ) (p : CounterId × ℕ × ℕ) :
    TwoCounterMachine.MachineState ℕ :=
  cond (decide (p.1 = .one))
    (Nat.casesOn (motive := fun _ ↦ TwoCounterMachine.MachineState ℕ) s.2.1
      (.running p.2.1 0 s.2.2) (fun q ↦ .running p.2.2 q s.2.2))
    (Nat.casesOn (motive := fun _ ↦ TwoCounterMachine.MachineState ℕ) s.2.2
      (.running p.2.1 s.2.1 0) (fun q ↦ .running p.2.2 s.2.1 q))

private def rawStepHalt (s : ℕ × ℕ × ℕ) (x : Bool) : TwoCounterMachine.MachineState ℕ :=
  if s.2.1 = 0 ∧ s.2.2 = 0 then .halted x else .running s.1 s.2.1 s.2.2

private theorem primrec₂_rawStepInc : Primrec₂ rawStepInc :=
  Primrec₂.mk <| Primrec.cond
    (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const CounterId.one))
    (primrec_machineState_running.comp
      ((Primrec.snd.comp Primrec.snd).pair
        ((Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
    (primrec_machineState_running.comp
      ((Primrec.snd.comp Primrec.snd).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
          (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))

private theorem primrec_rawStepJzOne :
    Primrec fun a : (ℕ × ℕ × ℕ) × (CounterId × ℕ × ℕ) ↦
      Nat.casesOn (motive := fun _ ↦ TwoCounterMachine.MachineState ℕ) a.1.2.1
        (TwoCounterMachine.MachineState.running a.2.2.1 0 a.1.2.2)
        (fun p ↦ TwoCounterMachine.MachineState.running a.2.2.2 p a.1.2.2) :=
  Primrec.nat_casesOn (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (primrec_machineState_running.comp
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
        ((Primrec.const 0).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
    (Primrec₂.mk <| primrec_machineState_running.comp
      ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
        (Primrec.snd.pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))))

private theorem primrec_rawStepJzTwo :
    Primrec fun a : (ℕ × ℕ × ℕ) × (CounterId × ℕ × ℕ) ↦
      Nat.casesOn (motive := fun _ ↦ TwoCounterMachine.MachineState ℕ) a.1.2.2
        (TwoCounterMachine.MachineState.running a.2.2.1 a.1.2.1 0)
        (fun p ↦ TwoCounterMachine.MachineState.running a.2.2.2 a.1.2.1 p) :=
  Primrec.nat_casesOn (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    (primrec_machineState_running.comp
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.const 0))))
    (Primrec₂.mk <| primrec_machineState_running.comp
      ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd)))

private theorem primrec₂_rawStepJzdec : Primrec₂ rawStepJzdec :=
  Primrec₂.mk <| Primrec.cond
    (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const CounterId.one))
    primrec_rawStepJzOne primrec_rawStepJzTwo

private theorem primrec₂_rawStepHalt : Primrec₂ rawStepHalt :=
  have hc : PrimrecPred fun a : (ℕ × ℕ × ℕ) × Bool ↦ a.1.2.1 = 0 ∧ a.1.2.2 = 0 :=
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0)).and
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0))
  Primrec₂.mk <| Primrec.ite hc (Primrec.of_equiv_symm.comp (Primrec.sumInr.comp Primrec.snd))
    (primrec_machineState_running.comp Primrec.fst)

private theorem primrec_rawStepInstr :
    Primrec fun a : (ℕ × ℕ × ℕ) × TwoCounterInstr ℕ ↦
      rawStepInstr a.1.1 a.1.2.1 a.1.2.2 a.2 := by
  have hjz :
      Primrec₂ fun (a : (ℕ × ℕ × ℕ) × ((CounterId × ℕ × ℕ) ⊕ Bool)) (p : CounterId × ℕ × ℕ) ↦
        rawStepJzdec a.1 p :=
    Primrec₂.mk <| primrec₂_rawStepJzdec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hhlt :
      Primrec₂ fun (a : (ℕ × ℕ × ℕ) × ((CounterId × ℕ × ℕ) ⊕ Bool)) (x : Bool) ↦
        rawStepHalt a.1 x :=
    Primrec₂.mk <| primrec₂_rawStepHalt.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hrhs := Primrec.sumCasesOn (Primrec.snd :
      Primrec fun a : (ℕ × ℕ × ℕ) × ((CounterId × ℕ × ℕ) ⊕ Bool) ↦ a.2) hjz hhlt
  have hinc :
      Primrec₂ fun (a : (ℕ × ℕ × ℕ) × TwoCounterInstr ℕ) (p : CounterId × ℕ) ↦
        rawStepInc a.1 p :=
    Primrec₂.mk <| primrec₂_rawStepInc.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hrhs2 :
      Primrec₂ fun (a : (ℕ × ℕ × ℕ) × TwoCounterInstr ℕ) (v : (CounterId × ℕ × ℕ) ⊕ Bool) ↦
        Sum.casesOn (motive := fun _ ↦ TwoCounterMachine.MachineState ℕ) v
          (rawStepJzdec a.1) (rawStepHalt a.1) :=
    Primrec₂.mk <| hrhs.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hsum := Primrec.sumCasesOn
    ((Primrec.of_equiv (β := TwoCounterInstr ℕ)).comp (Primrec.snd :
      Primrec fun a : (ℕ × ℕ × ℕ) × TwoCounterInstr ℕ ↦ a.2)) hinc hrhs2
  refine hsum.of_eq fun ⟨⟨q, n, m⟩, i⟩ ↦ ?_
  cases i with
  | inc r q' => cases r <;> rfl
  | jzdec r q₁ q₂ =>
      cases r
      · cases n <;> rfl
      · cases m <;> rfl
  | halt x => rfl

private theorem primrec₂_rawStepState : Primrec₂ rawStepState := by
  refine Primrec₂.mk ?_
  have hstepBody :
      Primrec₂ fun (p : List (TwoCounterInstr ℕ) × (ℕ × ℕ × ℕ)) (i : TwoCounterInstr ℕ) ↦
        rawStepInstr p.2.1 p.2.2.1 p.2.2.2 i :=
    Primrec₂.mk <| primrec_rawStepInstr.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  have hrun := Primrec.option_casesOn
    (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd) :
      Primrec fun p : List (TwoCounterInstr ℕ) × (ℕ × ℕ × ℕ) ↦ p.1[p.2.1]?)
    (primrec_machineState_running.comp Primrec.snd) hstepBody
  have hall := Primrec.sumCasesOn
    ((Primrec.of_equiv (β := TwoCounterMachine.MachineState ℕ)).comp (Primrec.snd :
      Primrec fun q : List (TwoCounterInstr ℕ) × TwoCounterMachine.MachineState ℕ ↦ q.2))
    (hrun.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
    (Primrec.of_equiv_symm.comp (Primrec.sumInr.comp Primrec.snd)).to₂
  refine hall.of_eq fun ⟨instrs, s⟩ ↦ ?_
  cases s with
  | halted x => rfl
  | running q n m =>
      change Option.casesOn instrs[q]? _ _ = rawStepState instrs (.running q n m)
      dsimp only [rawStepState]
      cases instrs[q]? <;> rfl

private theorem rePred_haltsWith_const (b : Bool) :
    REPred fun p : FinTwoCounterMachine × ℕ ↦ p.1.machine.HaltsWith p.2 b := by
  have hraw : Primrec fun q : (FinTwoCounterMachine × ℕ) × ℕ ↦
      (rawStepState q.1.1.rawTuple.2.2)^[q.2]
        (.running q.1.1.rawTuple.2.1 q.1.2 0) :=
    Primrec.nat_iterate Primrec.snd
      (primrec_machineState_running.comp
        ((Primrec.fst.comp (Primrec.snd.comp (primrec_finTwoCounterMachine_rawTuple.comp
          (Primrec.fst.comp Primrec.fst)))).pair
          ((Primrec.snd.comp Primrec.fst).pair (Primrec.const 0))))
      (primrec₂_rawStepState.comp (Primrec.snd.comp (Primrec.snd.comp
        (primrec_finTwoCounterMachine_rawTuple.comp (Primrec.fst.comp (Primrec.fst.comp
          Primrec.fst))))) Primrec.snd).to₂
  have hpred : REPred fun q : (FinTwoCounterMachine × ℕ) × ℕ ↦
      (rawStepState q.1.1.rawTuple.2.2)^[q.2]
        (.running q.1.1.rawTuple.2.1 q.1.2 0) = .halted b :=
    (PrimrecRel.comp Primrec.eq hraw
      (Primrec.const (TwoCounterMachine.MachineState.halted b))).computablePred.to_re
  exact (PaperLib.REPred.exists_primcodable hpred).of_eq fun p ↦
    (haltsWith_iff_exists_rawStepState p.1 p.2 b).symm

/-- `acceptsOneSet` is computably enumerable. -/
theorem rePred_acceptsOneSet : REPred (· ∈ acceptsOneSet) :=
  rePred_haltsWith_const true

/-- `acceptsZeroSet` is computably enumerable. -/
theorem rePred_acceptsZeroSet : REPred (· ∈ acceptsZeroSet) :=
  rePred_haltsWith_const false

/-- `encodedAcceptsOneSet` is computably enumerable. -/
theorem rePred_encodedAcceptsOneSet : REPred (· ∈ encodedAcceptsOneSet) := by
  have hR : REPred fun q : ℕ × (FinTwoCounterMachine × ℕ) ↦
      q.2 ∈ acceptsOneSet ∧ encode q.2 = q.1 :=
    (PaperLib.REPred.preimage
        (Computable.snd (α := ℕ) (β := FinTwoCounterMachine × ℕ))
        rePred_acceptsOneSet).and
      (PrimrecRel.comp (Primrec.eq (α := ℕ))
        ((@Primrec.encode (FinTwoCounterMachine × ℕ) _).comp
          (Primrec.snd (α := ℕ) (β := FinTwoCounterMachine × ℕ)))
        Primrec.fst).computablePred.to_re
  exact (PaperLib.REPred.exists_primcodable hR).of_eq fun k ↦ mem_encodedAcceptsOneSet.symm

/-- `encodedAcceptsZeroSet` is computably enumerable. -/
theorem rePred_encodedAcceptsZeroSet : REPred (· ∈ encodedAcceptsZeroSet) := by
  have hR : REPred fun q : ℕ × (FinTwoCounterMachine × ℕ) ↦
      q.2 ∈ acceptsZeroSet ∧ encode q.2 = q.1 :=
    (PaperLib.REPred.preimage
        (Computable.snd (α := ℕ) (β := FinTwoCounterMachine × ℕ))
        rePred_acceptsZeroSet).and
      (PrimrecRel.comp (Primrec.eq (α := ℕ))
        ((@Primrec.encode (FinTwoCounterMachine × ℕ) _).comp
          (Primrec.snd (α := ℕ) (β := FinTwoCounterMachine × ℕ)))
        Primrec.fst).computablePred.to_re
  exact (PaperLib.REPred.exists_primcodable hR).of_eq fun k ↦ mem_encodedAcceptsZeroSet.symm

end Enumerability

/-! ### Universal Diagonal Register Program and Effective Inseparability -/

section DiagMachine

open RegisterMachine RegisterMachine.Program

private def diagStep (n k : ℕ) : ℕ :=
  match Nat.Partrec.Code.evaln k (ofNat Nat.Partrec.Code n) n with
  | none => 0
  | some 1 => 2
  | some _ => 1

private theorem primrec₂_diagStep : Primrec₂ diagStep := by
  refine Primrec₂.mk ?_
  have heval :
      Primrec fun q : ℕ × ℕ ↦
        Nat.Partrec.Code.evaln q.2 (ofNat Nat.Partrec.Code q.1) q.1 :=
    Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst)).pair Primrec.fst)
  have hsome : Primrec fun p : (ℕ × ℕ) × ℕ ↦ if p.2 = 1 then 2 else 1 :=
    Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const 1))
      (Primrec.const 2) (Primrec.const 1)
  have hopt :
      Primrec fun q : ℕ × ℕ ↦
        Option.casesOn (motive := fun _ ↦ ℕ)
          (Nat.Partrec.Code.evaln q.2 (ofNat Nat.Partrec.Code q.1) q.1) 0
          (fun y ↦ if y = 1 then 2 else 1) :=
    Primrec.option_casesOn heval (Primrec.const 0) (Primrec₂.mk hsome)
  refine hopt.of_eq fun ⟨n, k⟩ ↦ ?_
  dsimp only [diagStep]
  cases Nat.Partrec.Code.evaln k (ofNat Nat.Partrec.Code n) n with
  | none => rfl
  | some y =>
      cases y with
      | zero => rfl
      | succ y' => cases y' <;> rfl

private theorem diagStep_prim' :
    Nat.Primrec' fun v : List.Vector ℕ 2 ↦ diagStep v.head v.tail.head :=
  Nat.Primrec'.prim_iff₂.2 primrec₂_diagStep

private noncomputable def diagStepMf :
    Σ mf sf : ℕ, {Mf : Program mf (2 + sf + 1) //
      Mf.Computes fun v : List.Vector ℕ 2 ↦ diagStep v.head v.tail.head} :=
  ⟨_, _, _, (exists_computes_of_primrec' diagStep_prim').choose_spec.choose_spec.choose_spec⟩

private noncomputable def diagLoop {mf sf : ℕ} (Mf : Program mf (2 + sf + 1)) :
    Program (mf + 2) (2 + sf + 1) :=
  Fin.addCases (fun i ↦ (Mf i).mapStates (castLeft 2)) fun j : Fin 2 ↦
    match j with
    | ⟨0, _⟩ => .jzdec ⟨2, by omega⟩ ⟨mf + 1, by omega⟩ (Fin.last (mf + 2))
    | ⟨1, _⟩ => .inc ⟨1, by omega⟩ 0

private theorem diagLoop_q0 {mf sf : ℕ} (Mf : Program mf (2 + sf + 1)) :
    diagLoop Mf (Fin.natAdd mf ⟨0, by omega⟩) =
      .jzdec ⟨2, by omega⟩ ⟨mf + 1, by omega⟩ (Fin.last (mf + 2)) := by
  rw [diagLoop, Fin.addCases_right]

private theorem diagLoop_q1 {mf sf : ℕ} (Mf : Program mf (2 + sf + 1)) :
    diagLoop Mf (Fin.natAdd mf ⟨1, by omega⟩) = .inc ⟨1, by omega⟩ 0 := by
  rw [diagLoop, Fin.addCases_right]

private theorem step_diagLoop_left {mf sf : ℕ} (Mf : Program mf (2 + sf + 1))
    {c c' : Config mf (2 + sf + 1)} (hc : Mf.step c = some c') :
    (diagLoop Mf).step (castLeft 2 c.1, c.2) = some (castLeft 2 c'.1, c'.2) := by
  rcases c with ⟨q, reg⟩
  cases q using Fin.lastCases with
  | last =>
      rw [Program.step_last] at hc
      cases hc
  | cast i =>
      have hi : diagLoop Mf (Fin.castAdd 2 i) = (Mf i).mapStates (castLeft 2) := by
        simp [diagLoop]
      rw [castLeft_castSucc]
      cases hMi : Mf i with
      | inc j q' =>
          rw [Program.step_castSucc_inc Mf hMi reg, Option.some.injEq] at hc
          subst hc
          have hstep : diagLoop Mf (Fin.castAdd 2 i) = .inc j (castLeft 2 q') := by
            rw [hi, hMi, Instr.mapStates_inc]
          exact Program.step_castSucc_inc (diagLoop Mf) hstep reg
      | jzdec j q₀ q₁ =>
          have hstep : diagLoop Mf (Fin.castAdd 2 i) =
              .jzdec j (castLeft 2 q₀) (castLeft 2 q₁) := by
            rw [hi, hMi, Instr.mapStates_jzdec]
          cases hreg : reg j with
          | zero =>
              rw [Program.step_castSucc_jzdec_zero Mf hMi hreg, Option.some.injEq] at hc
              subst hc
              exact Program.step_castSucc_jzdec_zero (diagLoop Mf) hstep hreg
          | succ d =>
              rw [Program.step_castSucc_jzdec_pos Mf hMi hreg, Option.some.injEq] at hc
              subst hc
              exact Program.step_castSucc_jzdec_pos (diagLoop Mf) hstep hreg

private theorem run_diagLoop_left {mf sf : ℕ} (Mf : Program mf (2 + sf + 1))
    {k : ℕ} {q : Fin (mf + 1)} {reg : Fin (2 + sf + 1) → ℕ}
    (hne : ∀ t < k, (Mf.run t (q, reg)).1 ≠ Fin.last mf) :
    (diagLoop Mf).run k (castLeft 2 q, reg) =
      (castLeft 2 (Mf.run k (q, reg)).1, (Mf.run k (q, reg)).2) := by
  induction k generalizing q reg with
  | zero => rw [Program.run_zero, Program.run_zero]
  | succ k ih =>
      have hne0 : q ≠ Fin.last mf := by
        simpa [Program.run_zero] using hne 0 (Nat.zero_lt_succ k)
      cases hs : Mf.step (q, reg) with
      | none => exact False.elim (hne0 ((Program.step_eq_none_iff Mf (q, reg)).1 hs))
      | some c' =>
          have hstep := step_diagLoop_left Mf hs
          have hne' : ∀ t < k, (Mf.run t c').1 ≠ Fin.last mf := by
            intro t ht
            have hrun := hne (t + 1) (Nat.succ_lt_succ ht)
            rwa [Program.run_succ, Program.stepOrStay_of_step hs] at hrun
          rw [Program.run_succ (M := diagLoop Mf), Program.stepOrStay_of_step hstep]
          conv_rhs => rw [Program.run_succ (M := Mf), Program.stepOrStay_of_step hs]
          exact ih hne'

private theorem run_diagLoop_Mf {mf sf : ℕ} {Mf : Program mf (2 + sf + 1)}
    {reg reg' : Fin (2 + sf + 1) → ℕ} (h : Mf.Terminates reg reg') :
    ∃ k : ℕ, (diagLoop Mf).run k (0, reg) = ((Fin.natAdd mf ⟨0, by omega⟩).castSucc, reg') := by
  obtain ⟨k, hk, hne⟩ := h.exists_minimal
  refine ⟨k, ?_⟩
  rw [← castLeft_zero mf 2, run_diagLoop_left Mf hne, hk, castLeft_last]
  rfl

private theorem diagLoop_none_advances {mf sf : ℕ} {Mf : Program mf (2 + sf + 1)}
    (hMf : Mf.Computes fun v : List.Vector ℕ 2 ↦ diagStep v.head v.tail.head)
    {n k : ℕ} (hnone : Nat.Partrec.Code.evaln k (ofNat Nat.Partrec.Code n) n = none) :
    ∃ t : ℕ, (diagLoop Mf).run t (0, inputConfig sf (n ::ᵥ k ::ᵥ List.Vector.nil)) =
      (0, inputConfig sf (n ::ᵥ (k + 1) ::ᵥ List.Vector.nil)) := by
  let v : List.Vector ℕ 2 := n ::ᵥ k ::ᵥ List.Vector.nil
  have hMfv := (Program.computes_iff _ _).mp hMf v
  have hdiag0 : diagStep v.head v.tail.head = 0 := by
    change diagStep n k = 0
    simp [diagStep, hnone]
  rw [hdiag0, show outputConfig sf v 0 = inputConfig sf v by
    ext j
    by_cases hj : j.1 < 2
    · rw [outputConfig_lt v 0 j hj, inputConfig_lt v j hj]
    · by_cases hj2 : j.1 = 2
      · have hjEq : j = ⟨2, by omega⟩ := Fin.ext hj2
        rw [hjEq, outputConfig_out v 0, inputConfig_ge v ⟨2, by omega⟩ le_rfl]
      · have hgt : 2 < j.1 := by omega
        rw [outputConfig_gt v 0 j hgt, inputConfig_ge v j (Nat.le_of_lt hgt)]] at hMfv
  obtain ⟨k₁, hL⟩ := run_diagLoop_Mf hMfv
  have hs0 : (diagLoop Mf).step
      ((Fin.natAdd mf ⟨0, by omega⟩).castSucc, inputConfig sf v) =
      some ((Fin.natAdd mf ⟨1, by omega⟩).castSucc, inputConfig sf v) := by
    have h := Program.step_castSucc_jzdec_zero (diagLoop Mf) (diagLoop_q0 Mf)
      (inputConfig_ge v ⟨2, by omega⟩ le_rfl)
    have hq1 : (⟨mf + 1, by omega⟩ : Fin (mf + 2 + 1)) =
        (Fin.natAdd mf ⟨1, by omega⟩).castSucc := Fin.ext rfl
    rwa [hq1] at h
  have hs1 : (diagLoop Mf).step
      ((Fin.natAdd mf ⟨1, by omega⟩).castSucc, inputConfig sf v) =
      some (0, inputConfig sf (n ::ᵥ (k + 1) ::ᵥ List.Vector.nil)) := by
    have h := Program.step_castSucc_inc (diagLoop Mf) (diagLoop_q1 Mf) (inputConfig sf v)
    rw [show Function.update (inputConfig sf v) ⟨1, by omega⟩
        (inputConfig sf v ⟨1, by omega⟩ + 1) =
        inputConfig sf (n ::ᵥ (k + 1) ::ᵥ List.Vector.nil) by
      ext j
      by_cases hj1 : j = ⟨1, by omega⟩
      · rw [hj1, Function.update_self, inputConfig_lt v ⟨1, by omega⟩ (by simp),
          inputConfig_lt _ ⟨1, by omega⟩ (by simp)]
        rfl
      · rw [Function.update_of_ne hj1]
        by_cases hj0 : j = ⟨0, by omega⟩
        · rw [hj0, inputConfig_lt v ⟨0, by omega⟩ (by simp),
            inputConfig_lt _ ⟨0, by omega⟩ (by simp)]
          rfl
        · have h0 : j.1 ≠ 0 := fun h0 ↦ hj0 (Fin.ext h0)
          have h1 : j.1 ≠ 1 := fun h1 ↦ hj1 (Fin.ext h1)
          rw [inputConfig_ge _ j (by omega), inputConfig_ge _ j (by omega)]] at h
    exact h
  have hstep0 : (diagLoop Mf).run 1 ((Fin.natAdd mf ⟨0, by omega⟩).castSucc, inputConfig sf v) =
      ((Fin.natAdd mf ⟨1, by omega⟩).castSucc, inputConfig sf v) := by
    rw [Program.run_succ, Program.stepOrStay_of_step hs0, Program.run_zero]
  have hstep1 : (diagLoop Mf).run 1 ((Fin.natAdd mf ⟨1, by omega⟩).castSucc, inputConfig sf v) =
      (0, inputConfig sf (n ::ᵥ (k + 1) ::ᵥ List.Vector.nil)) := by
    rw [Program.run_succ, Program.stepOrStay_of_step hs1, Program.run_zero]
  refine ⟨k₁ + 1 + 1, ?_⟩
  rw [Program.run_add, Program.run_add, hL, hstep0, hstep1]

private theorem diagLoop_some_terminates {mf sf : ℕ} {Mf : Program mf (2 + sf + 1)}
    (hMf : Mf.Computes fun v : List.Vector ℕ 2 ↦ diagStep v.head v.tail.head)
    {n k y : ℕ} (hy : Nat.Partrec.Code.evaln k (ofNat Nat.Partrec.Code n) n = some y) :
    (diagLoop Mf).Terminates (inputConfig sf (n ::ᵥ k ::ᵥ List.Vector.nil))
      (outputConfig sf (n ::ᵥ k ::ᵥ List.Vector.nil) (if y = 1 then 1 else 0)) := by
  let v : List.Vector ℕ 2 := n ::ᵥ k ::ᵥ List.Vector.nil
  let d := if y = 1 then 1 else 0
  have hdiag : diagStep v.head v.tail.head = d + 1 := by
    change diagStep n k = d + 1
    simp only [diagStep, hy, d]
    by_cases h1 : y = 1
    · subst h1; rfl
    · cases y with
      | zero => simp [h1]
      | succ y' =>
          cases y' with
          | zero => exact False.elim (h1 rfl)
          | succ _ => simp
  have hMfv := (Program.computes_iff _ _).mp hMf v
  rw [hdiag] at hMfv
  obtain ⟨k₁, hL⟩ := run_diagLoop_Mf hMfv
  have hs0 : (diagLoop Mf).step
      ((Fin.natAdd mf ⟨0, by omega⟩).castSucc, outputConfig sf v (d + 1)) =
      some (Fin.last (mf + 2), outputConfig sf v d) := by
    have h := Program.step_castSucc_jzdec_pos (diagLoop Mf) (diagLoop_q0 Mf)
      (outputConfig_out v (d + 1))
    rwa [show Function.update (outputConfig sf v (d + 1)) ⟨2, by omega⟩ d = outputConfig sf v d by
      ext j
      by_cases hj : j.1 < 2
      · have hne : j ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
        rw [Function.update_of_ne hne, outputConfig_lt v _ j hj, outputConfig_lt v _ j hj]
      · by_cases hj2 : j.1 = 2
        · have hjEq : j = ⟨2, by omega⟩ := Fin.ext hj2
          rw [hjEq, Function.update_self, outputConfig_out v d]
        · have hgt : 2 < j.1 := by omega
          have hne : j ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
          rw [Function.update_of_ne hne, outputConfig_gt v _ j hgt, outputConfig_gt v _ j hgt]] at h
  have hstep0 : (diagLoop Mf).run 1
      ((Fin.natAdd mf ⟨0, by omega⟩).castSucc, outputConfig sf v (d + 1)) =
      (Fin.last (mf + 2), outputConfig sf v d) := by
    rw [Program.run_succ, Program.stepOrStay_of_step hs0, Program.run_zero]
  refine (Program.terminates_iff _ _ _).mpr ⟨k₁ + 1, ?_⟩
  rw [Program.run_add, hL, hstep0]

private noncomputable def diagSimProg :
    Program (diagStepMf.1 + 2 + 5) (2 + diagStepMf.2.1 + 1) :=
  (diagLoop diagStepMf.2.2.1).seq
    (((clearReg (r := 2 + diagStepMf.2.1 + 1) ⟨0, by omega⟩).seq
      (clearReg (r := 2 + diagStepMf.2.1 + 1) ⟨1, by omega⟩)).seq
      (moveReg (r := 2 + diagStepMf.2.1 + 1) ⟨2, by omega⟩ ⟨0, by omega⟩))

private theorem diagSimProg_terminates_of_eval {n b : ℕ}
    (hb : b ∈ (ofNat Nat.Partrec.Code n).eval n) :
    diagSimProg.Terminates (Fin.cons n 0) (Fin.cons (if b = 1 then 1 else 0) 0) := by
  let sf := diagStepMf.2.1
  let R := 2 + sf + 1
  let Mf := diagStepMf.2.2.1
  let hMf := diagStepMf.2.2.2
  obtain ⟨k₀, hk₀⟩ := Nat.Partrec.Code.evaln_complete.1 hb
  have hex : ∃ k : ℕ, (Nat.Partrec.Code.evaln k (ofNat Nat.Partrec.Code n) n).isSome :=
    ⟨k₀, by simp [Option.mem_def.1 hk₀]⟩
  let k := Nat.find hex
  have hk_some : (Nat.Partrec.Code.evaln k (ofNat Nat.Partrec.Code n) n).isSome :=
    Nat.find_spec hex
  rcases hky : Nat.Partrec.Code.evaln k (ofNat Nat.Partrec.Code n) n with _ | y
  · simp [hky] at hk_some
  · have hy_mem : y ∈ (ofNat Nat.Partrec.Code n).eval n :=
      Nat.Partrec.Code.evaln_sound (Option.mem_def.2 hky)
    have hyb : y = b := Part.mem_unique hy_mem hb
    subst hyb
    have hnone : ∀ j < k, Nat.Partrec.Code.evaln j (ofNat Nat.Partrec.Code n) n = none := by
      intro j hj
      have hj_not := Nat.find_min hex hj
      simpa using hj_not
    have hreach : ∀ j ≤ k, ∃ t : ℕ,
        (diagLoop Mf).run t (0, inputConfig sf (n ::ᵥ 0 ::ᵥ List.Vector.nil)) =
          (0, inputConfig sf (n ::ᵥ j ::ᵥ List.Vector.nil)) := by
      intro j
      induction j with
      | zero => intro _; exact ⟨0, Program.run_zero _ _⟩
      | succ j ih =>
          intro hj
          obtain ⟨t₁, ht₁⟩ := ih (Nat.le_of_succ_le hj)
          obtain ⟨t₂, ht₂⟩ := diagLoop_none_advances hMf (hnone j hj)
          exact ⟨t₁ + t₂, by rw [Program.run_add, ht₁, ht₂]⟩
    obtain ⟨t₁, ht₁⟩ := hreach k le_rfl
    obtain ⟨t₂, ht₂⟩ := (Program.terminates_iff _ _ _).mp (diagLoop_some_terminates hMf hky)
    have hdiag_term :
        (diagLoop Mf).Terminates (inputConfig sf (n ::ᵥ 0 ::ᵥ List.Vector.nil))
          (outputConfig sf (n ::ᵥ k ::ᵥ List.Vector.nil) (if y = 1 then 1 else 0)) :=
      (Program.terminates_iff _ _ _).mpr ⟨t₁ + t₂, by rw [Program.run_add, ht₁, ht₂]⟩
    have hinit : inputConfig sf (n ::ᵥ 0 ::ᵥ List.Vector.nil) =
        (Fin.cons n 0 : Fin R → ℕ) := by
      ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · rw [inputConfig_lt _ _ (by simp), Fin.cons_zero]
        rfl
      · simp only [Fin.cons_succ, Pi.zero_apply]
        by_cases hlt : i.succ.1 < 2
        · have hi0 : i.1 = 0 := by rw [Fin.val_succ] at hlt; omega
          rw [inputConfig_lt _ _ hlt,
            show (⟨i.succ.1, hlt⟩ : Fin 2) = 1 from Fin.ext (by simp [Fin.val_succ, hi0])]
          rfl
        · exact inputConfig_ge _ _ (Nat.not_lt.1 hlt)
    rw [hinit] at hdiag_term
    let stOut := outputConfig sf (n ::ᵥ k ::ᵥ List.Vector.nil) (if y = 1 then 1 else 0)
    have hclr0 := terminates_clearReg (r := R) ⟨0, by omega⟩ stOut
    have hclr1 := terminates_clearReg (r := R) ⟨1, by omega⟩
      (Function.update stOut ⟨0, by omega⟩ 0)
    have hmov := terminates_moveReg (r := R) (src := ⟨2, by omega⟩) (dst := ⟨0, by omega⟩)
      (Fin.ne_of_val_ne (by decide))
      (Function.update (Function.update stOut ⟨0, by omega⟩ 0) ⟨1, by omega⟩ 0)
    let u₀ : Fin R → ℕ :=
      Function.update (Function.update stOut ⟨0, by omega⟩ 0) ⟨1, by omega⟩ 0
    have hfinal :
        Function.update (Function.update u₀ ⟨0, by omega⟩ (u₀ ⟨2, by omega⟩)) ⟨2, by omega⟩ 0 =
          (Fin.cons (if y = 1 then 1 else 0) 0 : Fin R → ℕ) := by
      ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · have hne20 : (⟨0, by omega⟩ : Fin R) ≠ (⟨2, by omega⟩ : Fin R) :=
          Fin.ne_of_val_ne (by simp)
        have hne21 : (⟨2, by omega⟩ : Fin R) ≠ (⟨1, by omega⟩ : Fin R) :=
          Fin.ne_of_val_ne (by simp)
        have hne20' : (⟨2, by omega⟩ : Fin R) ≠ (⟨0, by omega⟩ : Fin R) :=
          Fin.ne_of_val_ne (by simp)
        change Function.update (Function.update u₀ ⟨0, by omega⟩ (u₀ ⟨2, by omega⟩))
          (⟨2, by omega⟩ : Fin R) 0 (⟨0, by omega⟩ : Fin R) = _
        dsimp only [u₀, stOut]
        rw [Function.update_of_ne hne20, Function.update_self,
          Function.update_of_ne hne21, Function.update_of_ne hne20']
        rw [outputConfig_out (n ::ᵥ k ::ᵥ List.Vector.nil) _,
          Fin.cons_zero (α := fun _ ↦ ℕ)]
      · simp only [Fin.cons_succ, Pi.zero_apply]
        by_cases h1 : i.succ = ⟨1, by omega⟩
        · dsimp only [u₀]
          rw [h1, Function.update_of_ne (Fin.ne_of_val_ne (by simp)),
            Function.update_of_ne (Fin.ne_of_val_ne (by simp)), Function.update_self]
        · by_cases h2 : i.succ = ⟨2, by omega⟩
          · rw [h2, Function.update_self]
          · have hgt : 2 < i.succ.1 := by
              have hne1 : i.succ.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
              have hne2 : i.succ.1 ≠ 2 := fun h ↦ h2 (Fin.ext h)
              have hge : 1 ≤ i.succ.1 := by rw [Fin.val_succ]; omega
              omega
            dsimp only [u₀]
            rw [Function.update_of_ne h2,
              Function.update_of_ne (Fin.ne_of_val_ne (by simp [Fin.val_succ])),
              Function.update_of_ne h1,
              Function.update_of_ne (Fin.ne_of_val_ne (by simp [Fin.val_succ]))]
            exact outputConfig_gt _ _ _ hgt
    rw [hfinal] at hmov
    exact terminates_seq hdiag_term (terminates_seq (terminates_seq hclr0 hclr1) hmov)

/-- Canonical finite two-counter machine compiled from `diagSimProg`. -/
noncomputable def diagSimMachine : FinTwoCounterMachine :=
  compileRegProg diagSimProg

/-- Computable map `n ↦ (prependPow2 n diagSimMachine, 0)`. -/
noncomputable def prependDiagSim (n : ℕ) : FinTwoCounterMachine × ℕ :=
  (prependPow2 n diagSimMachine, 0)

/-- `prependDiagSim` is computable. -/
theorem computable_prependDiagSim : Computable prependDiagSim :=
  ((primrec₂_prependPow2.comp Primrec.id (Primrec.const diagSimMachine)).pair
    (Primrec.const 0)).to_comp

/-- If `n ∈ TauCeti.diagonalFiber 1`, then `prependDiagSim n ∈ acceptsOneSet`. -/
theorem prependDiagSim_mem_acceptsOneSet {n : ℕ} (hn : n ∈ TauCeti.diagonalFiber 1) :
    prependDiagSim n ∈ acceptsOneSet := by
  rw [TauCeti.mem_diagonalFiber] at hn
  obtain ⟨t, ht⟩ := (Program.terminates_iff _ _ _).mp (diagSimProg_terminates_of_eval hn)
  simp only [↓reduceIte] at ht
  rw [mem_acceptsOneSet, prependDiagSim, prependPow2_haltsWith_iff]
  exact (compileRegProg_haltsWith_true_iff diagSimProg n).mpr ⟨t, ht⟩

/-- If `n ∈ TauCeti.diagonalFiber 0`, then `prependDiagSim n ∈ acceptsZeroSet`. -/
theorem prependDiagSim_mem_acceptsZeroSet {n : ℕ} (hn : n ∈ TauCeti.diagonalFiber 0) :
    prependDiagSim n ∈ acceptsZeroSet := by
  rw [TauCeti.mem_diagonalFiber] at hn
  obtain ⟨t, ht⟩ := (Program.terminates_iff _ _ _).mp (diagSimProg_terminates_of_eval hn)
  simp only [Nat.zero_ne_one, ↓reduceIte] at ht
  have hzero : (Fin.cons 0 (0 : Fin (2 + diagStepMf.2.1) → ℕ) :
      Fin (2 + diagStepMf.2.1 + 1) → ℕ) = 0 := by
    ext j
    refine Fin.cases rfl (fun _ ↦ rfl) j
  rw [hzero] at ht
  rw [mem_acceptsZeroSet, prependDiagSim, prependPow2_haltsWith_iff]
  exact (compileRegProg_haltsWith_false_iff diagSimProg n).mpr ⟨t, ht⟩

end DiagMachine

/-! ### Effective Inseparability (`thm:basic-inseparability`) -/

/-- **Effective inseparability (`thm:basic-inseparability`, `main.tex:838–870`)**:
`acceptsOneSet` and `acceptsZeroSet` are effectively inseparable subsets of
`FinTwoCounterMachine × ℕ`. -/
theorem acceptsOneSet_effectivelyInseparable_acceptsZeroSet :
    acceptsOneSet.EffectivelyInseparable acceptsZeroSet :=
  (Set.effectivelyInseparable_diagonalFiber one_ne_zero).of_computable_mapsTo
    computable_prependDiagSim disjoint_acceptsOneSet_acceptsZeroSet
    (fun _ hn ↦ prependDiagSim_mem_acceptsOneSet hn)
    (fun _ hn ↦ prependDiagSim_mem_acceptsZeroSet hn)

/-- Total computable effective inseparability function for `(acceptsOneSet, acceptsZeroSet)`. -/
theorem exists_isEffectiveInseparabilityFun_accepts :
    ∃ g : Nat.Partrec.Code → Nat.Partrec.Code → FinTwoCounterMachine × ℕ,
      acceptsOneSet.IsEffectiveInseparabilityFun acceptsZeroSet g :=
  acceptsOneSet_effectivelyInseparable_acceptsZeroSet.exists_isEffectiveInseparabilityFun
    rePred_acceptsOneSet rePred_acceptsZeroSet

/-- **Effective inseparability on `ℕ` (`thm:basic-inseparability`)**: the encoded halting sets
`encodedAcceptsOneSet` and `encodedAcceptsZeroSet` are effectively inseparable subsets of `ℕ`. -/
theorem encodedAcceptsOneSet_effectivelyInseparable_encodedAcceptsZeroSet :
    encodedAcceptsOneSet.EffectivelyInseparable encodedAcceptsZeroSet :=
  acceptsOneSet_effectivelyInseparable_acceptsZeroSet.of_computable_mapsTo
    Computable.encode disjoint_encodedAcceptsOneSet_encodedAcceptsZeroSet
    (fun p hp ↦ mem_encodedAcceptsOneSet.mpr ⟨p, hp, rfl⟩)
    (fun p hp ↦ mem_encodedAcceptsZeroSet.mpr ⟨p, hp, rfl⟩)

/-- Set `W_M` of inputs `x : ℕ` accepted by `M : FinTwoCounterMachine` (`HaltsWith x true`). -/
def machineAcceptedNat (M : FinTwoCounterMachine) : Set ℕ :=
  {x | M.machine.HaltsWith x true}

@[simp, grind =] theorem mem_machineAcceptedNat {M : FinTwoCounterMachine} {x : ℕ} :
    x ∈ machineAcceptedNat M ↔ M.machine.HaltsWith x true := Iff.rfl

/-- `machineAcceptedNat` has uniformly c.e. graph on `FinTwoCounterMachine × ℕ`. -/
theorem rePred_mem_machineAcceptedNat :
    REPred fun p : FinTwoCounterMachine × ℕ ↦ p.2 ∈ machineAcceptedNat p.1 :=
  rePred_acceptsOneSet

/-- **Machine-indexed formulation of `thm:basic-inseparability` (`main.tex:845–850`)**: there is a
computable function `f : FinTwoCounterMachine → FinTwoCounterMachine → ℕ` such that whenever `M₁`
and `M₀` accept disjoint sets containing `encodedAcceptsOneSet` and `encodedAcceptsZeroSet`
respectively, `f M₁ M₀ ∉ machineAcceptedNat M₁ ∪ machineAcceptedNat M₀`. -/
theorem exists_computable_inseparable_finTwoCounterMachine :
    ∃ f : FinTwoCounterMachine → FinTwoCounterMachine → ℕ,
      Computable₂ f ∧
        ∀ M₁ M₀ : FinTwoCounterMachine,
          Disjoint (machineAcceptedNat M₁) (machineAcceptedNat M₀) →
          encodedAcceptsOneSet ⊆ machineAcceptedNat M₁ →
          encodedAcceptsZeroSet ⊆ machineAcceptedNat M₀ →
            f M₁ M₀ ∉ machineAcceptedNat M₁ ∪ machineAcceptedNat M₀ := by
  have heff := encodedAcceptsOneSet_effectivelyInseparable_encodedAcceptsZeroSet
  obtain ⟨g, hg⟩ := heff.exists_isEffectiveInseparabilityFun
    rePred_encodedAcceptsOneSet rePred_encodedAcceptsZeroSet
  let W : Set (FinTwoCounterMachine × ℕ) := {p | p.2 ∈ machineAcceptedNat p.1}
  have hW : REPred (· ∈ W) := rePred_mem_machineAcceptedNat
  obtain ⟨cU, hcU⟩ := Nat.Partrec.Code.rePred_iff_exists_domSet.1 hW
  let codeOfMachine (M : FinTwoCounterMachine) : Nat.Partrec.Code :=
    Nat.Partrec.Code.curry cU (encode M)
  have hcodePrim : Primrec codeOfMachine :=
    Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const cU) Primrec.encode
  have hdom (M : FinTwoCounterMachine) :
      (codeOfMachine M).domSet (α := ℕ) = machineAcceptedNat M := by
    ext x
    dsimp only [codeOfMachine]
    rw [Nat.Partrec.Code.mem_domSet, encode_nat, Nat.Partrec.Code.eval_curry]
    have hx := (Set.ext_iff.1 hcU (M, x)).symm
    change ((cU.eval (encode (M, x))).Dom) ↔ (M, x) ∈ W
    rw [← Nat.Partrec.Code.mem_domSet (α := FinTwoCounterMachine × ℕ), hx]
  refine ⟨fun M₁ M₀ ↦ g (codeOfMachine M₁) (codeOfMachine M₀),
    (hg.computable₂.comp (hcodePrim.to_comp.comp Computable.fst)
      (hcodePrim.to_comp.comp Computable.snd)).to₂,
    fun M₁ M₀ hd h₁ h₀ ↦ ?_⟩
  have hd' : Disjoint ((codeOfMachine M₁).domSet (α := ℕ))
      ((codeOfMachine M₀).domSet (α := ℕ)) := by
    rw [hdom M₁, hdom M₀]; exact hd
  have h₁' : encodedAcceptsOneSet ⊆ (codeOfMachine M₁).domSet (α := ℕ) := by
    rw [hdom M₁]; exact h₁
  have h₀' : encodedAcceptsZeroSet ⊆ (codeOfMachine M₀).domSet (α := ℕ) := by
    rw [hdom M₀]; exact h₀
  have hnot := hg.notMem_union hd' h₁' h₀'
  rw [hdom M₁, hdom M₀] at hnot
  exact hnot

/-- Non-vacuity witness for `diagSimMachine` / `prependDiagSim`: there exists an index `n : ℕ`
whose diagonal code outputs `1`, and `prependDiagSim n ∈ acceptsOneSet`. -/
theorem exists_prependDiagSim_mem_acceptsOneSet :
    ∃ n : ℕ, prependDiagSim n ∈ acceptsOneSet :=
  ⟨encode (Nat.Partrec.Code.const 1),
    prependDiagSim_mem_acceptsOneSet
      (by simp [TauCeti.mem_diagonalFiber, Nat.Partrec.Code.eval_const])⟩

/-- Non-vacuity witness for `diagSimMachine` / `prependDiagSim`: there exists an index `n : ℕ`
whose diagonal code outputs `0`, and `prependDiagSim n ∈ acceptsZeroSet`. -/
theorem exists_prependDiagSim_mem_acceptsZeroSet :
    ∃ n : ℕ, prependDiagSim n ∈ acceptsZeroSet :=
  ⟨encode (Nat.Partrec.Code.const 0),
    prependDiagSim_mem_acceptsZeroSet
      (by simp [TauCeti.mem_diagonalFiber, Nat.Partrec.Code.eval_const])⟩

end Papers.arxiv_2411_15979
