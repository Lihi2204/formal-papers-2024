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

public import PaperLib.GroupTheory.Presentation.HigmanEmbedding.RegisterMachine
public import Papers.arxiv_2411_15979.GodelTwoCounter

/-!
# Simulation of Multi-Register Machines by Two-Counter Machines

This module compiles any deterministic `(m, r + 1)`-register machine
`P : RegisterMachine.Program m (r + 1)` into an equivalent two-counter machine over the finite
algebraic state type `SimState m r P` (`compileRegMachine P`) and packages it as a canonical
`FinTwoCounterMachine` (`compileRegProg P`) via `Fintype.equivFinOfCardEq`.

Using Gödel prime-power coding `godelEncode` from `GodelTwoCounter.lean`, every step of `P` is
simulated faithfully in both directions (`compileRegProg_haltsWith_true_iff` and
`compileRegProg_haltsWith_false_iff`).

## Main declarations

* `Papers.arxiv_2411_15979.SimState`: finite algebraic control state space for simulating `P`.
* `Papers.arxiv_2411_15979.compileRegMachine`,
  `Papers.arxiv_2411_15979.compileRegProg`: explicit register-to-two-counter compiler.
* `Papers.arxiv_2411_15979.compileRegMachine_halts_iff`,
  `Papers.arxiv_2411_15979.compileRegProg_haltsWith_iff`,
  `Papers.arxiv_2411_15979.compileRegProg_haltsWith_true_iff`,
  `Papers.arxiv_2411_15979.compileRegProg_haltsWith_false_iff`: exact bidirectional halting
  equivalences on Gödel-encoded input `2^n`.

## Source correspondence

* `arXiv:2411.15979v1`, Section 3 (`main.tex` lines 767–769 and `\label{thm:basic-inseparability}`,
  lines 838–870): Minsky two-counter simulation of multi-register computation used in
  `MinskySimulation.lean`.
-/

public section

namespace Papers.arxiv_2411_15979

/-! ### Prime Bounds and Auxiliary State Type -/

/-- Prime number `p_j = Nat.nth Nat.Prime j` associated with register `j : Fin (r + 1)`. -/
noncomputable def regPrime {r : ℕ} (j : Fin (r + 1)) : ℕ :=
  Nat.nth Nat.Prime j.1

theorem regPrime_two_le {r : ℕ} (j : Fin (r + 1)) : 2 ≤ regPrime j :=
  le_trans (by omega) (Nat.add_two_le_nth_prime j.1)

/-- Prime modulus associated with the register accessed at control state `q : Fin m` of `P`. -/
noncomputable def statePrime {m r : ℕ} (P : RegisterMachine.Program m (r + 1)) (q : Fin m) : ℕ :=
  match P q with
  | .inc j _ => regPrime j
  | .jzdec j _ _ => regPrime j

theorem statePrime_two_le {m r : ℕ} (P : RegisterMachine.Program m (r + 1)) (q : Fin m) :
    2 ≤ statePrime P q := by
  dsimp only [statePrime]
  cases P q <;> exact regPrime_two_le _

theorem statePrime_pos {m r : ℕ} (P : RegisterMachine.Program m (r + 1)) (q : Fin m) :
    0 < statePrime P q :=
  lt_of_lt_of_le (by decide) (statePrime_two_le P q)

private def branchZero {m r : ℕ} (P : RegisterMachine.Program m (r + 1)) (q : Fin m) :
    Fin (m + 1) :=
  match P q with
  | .inc _ q' => q'
  | .jzdec _ q₀ _ => q₀

private def branchPos {m r : ℕ} (P : RegisterMachine.Program m (r + 1)) (q : Fin m) :
    Fin (m + 1) :=
  match P q with
  | .inc _ q' => q'
  | .jzdec _ _ q₁ => q₁

/-- Control states for simulating a `(m, r + 1)`-register machine `P` by a two-counter machine. -/
inductive SimState (m r : ℕ) (P : RegisterMachine.Program m (r + 1)) : Type
  /-- Main simulation dispatch at register-machine control state `q : Fin (m + 1)`. -/
  | dispatch (q : Fin (m + 1))
  /-- Increment loop body pushing `p_j` copies into counter 2 while draining counter 1. -/
  | incAddC2 (q : Fin m) (step : Fin (statePrime P q))
  /-- Transfer counter 2 back to counter 1 and jump to `dispatch target`. -/
  | moveC2ToC1 (target : Fin (m + 1)) (step : Fin 2)
  /-- Division-by-`p_j` residue scan modulo `p_j`. -/
  | divScan (q : Fin m) (rem : Fin (statePrime P q))
  /-- Full multiple of `p_j` consumed from counter 1: increment quotient in counter 2. -/
  | divPushC2 (q : Fin m)
  /-- Non-zero remainder `r₀` found: add `r₀` back to counter 1 before restoring `p_j * c2`. -/
  | divAddRem (q : Fin m) (cnt : Fin (statePrime P q))
  /-- Restore `p_j * c2` back to counter 1, then branch to `q₀`. -/
  | divRestore (q : Fin m)
  /-- Inner `p_j`-increment loop of `divRestore`. -/
  | divRestoreStep (q : Fin m) (step : Fin (statePrime P q))
  /-- Check whether final Gödel code was `1` (`false`) or `2` (`true`). -/
  | haltCheck1
  /-- Halting state emitting `b : Bool` when both counters are zero. -/
  | haltDone (b : Bool)

/-- Encoding type used to equip `SimState m r P` with `Fintype` and `DecidableEq`. -/
abbrev SimStateCode (m r : ℕ) (P : RegisterMachine.Program m (r + 1)) : Type :=
  Fin (m + 1) ⊕
  (Σ q : Fin m, Fin (statePrime P q)) ⊕
  (Fin (m + 1) × Fin 2) ⊕
  (Σ q : Fin m, Fin (statePrime P q)) ⊕
  Fin m ⊕
  (Σ q : Fin m, Fin (statePrime P q)) ⊕
  Fin m ⊕
  (Σ q : Fin m, Fin (statePrime P q)) ⊕
  PUnit ⊕
  Bool

/-- Explicit bijection between `SimState m r P` and `SimStateCode m r P`. -/
noncomputable def simStateEquivCode {m r : ℕ} (P : RegisterMachine.Program m (r + 1)) :
    SimState m r P ≃ SimStateCode m r P where
  toFun
    | .dispatch q => .inl q
    | .incAddC2 q s => .inr (.inl ⟨q, s⟩)
    | .moveC2ToC1 t s => .inr (.inr (.inl (t, s)))
    | .divScan q rem => .inr (.inr (.inr (.inl ⟨q, rem⟩)))
    | .divPushC2 q => .inr (.inr (.inr (.inr (.inl q))))
    | .divAddRem q cnt => .inr (.inr (.inr (.inr (.inr (.inl ⟨q, cnt⟩)))))
    | .divRestore q => .inr (.inr (.inr (.inr (.inr (.inr (.inl q))))))
    | .divRestoreStep q s => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨q, s⟩)))))))
    | .haltCheck1 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl PUnit.unit))))))))
    | .haltDone b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr b))))))))
  invFun
    | .inl q => .dispatch q
    | .inr (.inl ⟨q, s⟩) => .incAddC2 q s
    | .inr (.inr (.inl (t, s))) => .moveC2ToC1 t s
    | .inr (.inr (.inr (.inl ⟨q, rem⟩))) => .divScan q rem
    | .inr (.inr (.inr (.inr (.inl q)))) => .divPushC2 q
    | .inr (.inr (.inr (.inr (.inr (.inl ⟨q, cnt⟩))))) => .divAddRem q cnt
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl q)))))) => .divRestore q
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨q, s⟩))))))) => .divRestoreStep q s
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl PUnit.unit)))))))) => .haltCheck1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr b)))))))) => .haltDone b
  left_inv s := by cases s <;> rfl
  right_inv c := by
    rcases c with q | ⟨q, s⟩ | ⟨t, s⟩ | ⟨q, rem⟩ | q | ⟨q, cnt⟩ | q | ⟨q, s⟩ | ⟨⟩ | b <;> rfl

noncomputable instance instDecidableEqSimState (m r : ℕ) (P : RegisterMachine.Program m (r + 1)) :
    DecidableEq (SimState m r P) :=
  Classical.typeDecidableEq _

noncomputable instance instFintypeSimState (m r : ℕ) (P : RegisterMachine.Program m (r + 1)) :
    Fintype (SimState m r P) :=
  Fintype.ofEquiv (SimStateCode m r P) (simStateEquivCode P).symm

instance instInhabitedSimState (m r : ℕ) (P : RegisterMachine.Program m (r + 1)) :
    Inhabited (SimState m r P) :=
  ⟨.dispatch 0⟩

/-- Two-counter machine simulating `P : RegisterMachine.Program m (r + 1)` over `SimState m r P`.
At `dispatch (Fin.last m)`, input `(1, 0)` halts with `false`, `(2, 0)` halts with `true`, and
every other `(c1, c2)` fails to halt. -/
noncomputable def compileRegMachine {m r : ℕ} (P : RegisterMachine.Program m (r + 1)) :
    TwoCounterMachine (SimState m r P) where
  init := .dispatch 0
  instr
    | .dispatch q =>
        Fin.lastCases
          (.jzdec .one (.dispatch (Fin.last m)) .haltCheck1)
          (fun i ↦
            match P i with
            | .inc _ q' =>
                .jzdec .one (.moveC2ToC1 q' 0) (.incAddC2 i ⟨0, statePrime_pos P i⟩)
            | .jzdec _ _ q₁ =>
                .jzdec .one (.moveC2ToC1 q₁ 0) (.divScan i ⟨1, statePrime_two_le P i⟩))
          q
    | .incAddC2 q step =>
        if hlt : step.1 + 1 < statePrime P q then
          .inc .two (.incAddC2 q ⟨step.1 + 1, hlt⟩)
        else
          .inc .two (.dispatch q.castSucc)
    | .moveC2ToC1 target step =>
        match step with
        | 0 => .jzdec .two (.dispatch target) (.moveC2ToC1 target 1)
        | 1 => .inc .one (.moveC2ToC1 target 0)
    | .divScan q rem =>
        if _ : rem.1 = 0 then
          .jzdec .one (.moveC2ToC1 (branchPos P q) 0)
            (.divScan q ⟨1, statePrime_two_le P q⟩)
        else if hlt : rem.1 + 1 < statePrime P q then
          .jzdec .one (.divAddRem q ⟨rem.1 - 1, by omega⟩)
            (.divScan q ⟨rem.1 + 1, hlt⟩)
        else
          .jzdec .one (.divAddRem q ⟨rem.1 - 1, by omega⟩) (.divPushC2 q)
    | .divPushC2 q =>
        .inc .two (.dispatch q.castSucc)
    | .divAddRem q cnt =>
        if _ : cnt.1 = 0 then
          .inc .one (.divRestore q)
        else
          .inc .one (.divAddRem q ⟨cnt.1 - 1, by omega⟩)
    | .divRestore q =>
        .jzdec .two (.dispatch (branchZero P q))
          (.divRestoreStep q ⟨0, statePrime_pos P q⟩)
    | .divRestoreStep q step =>
        if hlt : step.1 + 1 < statePrime P q then
          .inc .one (.divRestoreStep q ⟨step.1 + 1, hlt⟩)
        else
          .inc .one (.divRestore q)
    | .haltCheck1 =>
        .jzdec .one (.haltDone false) (.haltDone true)
    | .haltDone b =>
        .halt b

private theorem simState_card_eq {m r : ℕ} (P : RegisterMachine.Program m (r + 1)) :
    Fintype.card (SimState m r P) = (Fintype.card (SimState m r P) - 1) + 1 := by
  have hpos : 0 < Fintype.card (SimState m r P) := Fintype.card_pos
  omega

/-- Canonical finite-state two-counter machine `FinTwoCounterMachine` compiled from `P`. -/
noncomputable def compileRegProg {m r : ℕ} (P : RegisterMachine.Program m (r + 1)) :
    FinTwoCounterMachine where
  numStates := Fintype.card (SimState m r P) - 1
  machine :=
    (compileRegMachine P).mapEquiv (Fintype.equivFinOfCardEq (simState_card_eq P))

/-! ### Simulation Invariants and Bidirectional Halting Correspondence -/

section CompileSim

open TwoCounterMachine

private theorem compileRegMachine_instr_moveC2ToC1_zero {m r : ℕ}
    (P : RegisterMachine.Program m (r + 1)) (target : Fin (m + 1)) :
    (compileRegMachine P).instr (.moveC2ToC1 target 0) =
      .jzdec .two (.dispatch target) (.moveC2ToC1 target 1) := rfl

private theorem compileRegMachine_instr_moveC2ToC1_one {m r : ℕ}
    (P : RegisterMachine.Program m (r + 1)) (target : Fin (m + 1)) :
    (compileRegMachine P).instr (.moveC2ToC1 target 1) =
      .inc .one (.moveC2ToC1 target 0) := rfl

private theorem runSteps_moveC2ToC1 {m r : ℕ} (P : RegisterMachine.Program m (r + 1))
    (target : Fin (m + 1)) (a b : ℕ) :
    (compileRegMachine P).runSteps (2 * b + 1) (.running (.moveC2ToC1 target 0) a b) =
      .running (.dispatch target) (a + b) 0 := by
  induction b generalizing a with
  | zero =>
      rw [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      exact runSteps_one_of_step
        (stepState_running_jzdec_two_zero _ (compileRegMachine_instr_moveC2ToC1_zero P target) a)
  | succ b ih =>
      have h1 : (compileRegMachine P).stepState (.running (.moveC2ToC1 target 0) a (b + 1)) =
          some (.running (.moveC2ToC1 target 1) a b) :=
        stepState_running_jzdec_two_succ _ (compileRegMachine_instr_moveC2ToC1_zero P target) a b
      have h2 : (compileRegMachine P).stepState (.running (.moveC2ToC1 target 1) a b) =
          some (.running (.moveC2ToC1 target 0) (a + 1) b) :=
        stepState_running_inc_one _ (compileRegMachine_instr_moveC2ToC1_one P target) a b
      rw [show 2 * (b + 1) + 1 = 1 + (1 + (2 * b + 1)) by omega,
        runSteps_add, runSteps_one_of_step h1,
        runSteps_add, runSteps_one_of_step h2, ih (a + 1)]
      congr 1; omega

private theorem runSteps_incAddC2_rem {m r : ℕ} (P : RegisterMachine.Program m (r + 1))
    (q : Fin m) (d k : ℕ) (hd : 1 ≤ d) (hsum : k + d = statePrime P q)
    (hk : k < statePrime P q) (a b : ℕ) :
    (compileRegMachine P).runSteps d (.running (.incAddC2 q ⟨k, hk⟩) a b) =
      .running (.dispatch q.castSucc) a (b + d) := by
  induction d generalizing k b with
  | zero => omega
  | succ d ih =>
      cases d with
      | zero =>
          have hnot : ¬ (k + 1 < statePrime P q) := by omega
          have hi : (compileRegMachine P).instr (.incAddC2 q ⟨k, hk⟩) =
              .inc .two (.dispatch q.castSucc) := by
            simp [compileRegMachine, hnot]
          exact runSteps_one_of_step (stepState_running_inc_two _ hi a b)
      | succ d =>
          have hlt : k + 1 < statePrime P q := by omega
          have hi : (compileRegMachine P).instr (.incAddC2 q ⟨k, hk⟩) =
              .inc .two (.incAddC2 q ⟨k + 1, hlt⟩) := by
            simp [compileRegMachine, hlt]
          have hs := stepState_running_inc_two (compileRegMachine P) hi a b
          rw [show d + 1 + 1 = 1 + (d + 1) by omega, runSteps_add, runSteps_one_of_step hs,
            ih (k + 1) (by omega) (by omega) hlt (b + 1), Nat.add_assoc]

private theorem runSteps_inc_loop {m r : ℕ} (P : RegisterMachine.Program m (r + 1))
    {q : Fin m} {j : Fin (r + 1)} {q' : Fin (m + 1)} (hP : P q = .inc j q')
    (a b : ℕ) :
    (compileRegMachine P).runSteps ((statePrime P q + 1) * a + 1)
        (.running (.dispatch q.castSucc) a b) =
      .running (.moveC2ToC1 q' 0) 0 (b + statePrime P q * a) := by
  have hdisp : (compileRegMachine P).instr (.dispatch q.castSucc) =
      .jzdec .one (.moveC2ToC1 q' 0) (.incAddC2 q ⟨0, statePrime_pos P q⟩) := by
    simp [compileRegMachine, Fin.lastCases_castSucc, hP]
  induction a generalizing b with
  | zero =>
      rw [Nat.mul_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
      exact runSteps_one_of_step (stepState_running_jzdec_one_zero _ hdisp b)
  | succ a ih =>
      have hs1 : (compileRegMachine P).stepState (.running (.dispatch q.castSucc) (a + 1) b) =
          some (.running (.incAddC2 q ⟨0, statePrime_pos P q⟩) a b) :=
        stepState_running_jzdec_one_succ _ hdisp a b
      have hs2 := runSteps_incAddC2_rem P q (statePrime P q) 0 (le_trans (by decide)
        (statePrime_two_le P q)) (Nat.zero_add _) (statePrime_pos P q) a b
      rw [show (statePrime P q + 1) * (a + 1) + 1 =
          1 + (statePrime P q + ((statePrime P q + 1) * a + 1)) by ring,
        runSteps_add, runSteps_one_of_step hs1, runSteps_add, hs2, ih (b + statePrime P q),
        Nat.add_assoc, Nat.mul_succ, Nat.add_comm (statePrime P q * a) (statePrime P q)]

private theorem runSteps_divRestoreStep_rem {m r : ℕ} (P : RegisterMachine.Program m (r + 1))
    (q : Fin m) (d k : ℕ) (hd : 1 ≤ d) (hsum : k + d = statePrime P q)
    (hk : k < statePrime P q) (a b : ℕ) :
    (compileRegMachine P).runSteps d (.running (.divRestoreStep q ⟨k, hk⟩) a b) =
      .running (.divRestore q) (a + d) b := by
  induction d generalizing k a with
  | zero => omega
  | succ d ih =>
      cases d with
      | zero =>
          have hnot : ¬ (k + 1 < statePrime P q) := by omega
          have hi : (compileRegMachine P).instr (.divRestoreStep q ⟨k, hk⟩) =
              .inc .one (.divRestore q) := by
            simp [compileRegMachine, hnot]
          exact runSteps_one_of_step (stepState_running_inc_one _ hi a b)
      | succ d =>
          have hlt : k + 1 < statePrime P q := by omega
          have hi : (compileRegMachine P).instr (.divRestoreStep q ⟨k, hk⟩) =
              .inc .one (.divRestoreStep q ⟨k + 1, hlt⟩) := by
            simp [compileRegMachine, hlt]
          have hs := stepState_running_inc_one (compileRegMachine P) hi a b
          rw [show d + 1 + 1 = 1 + (d + 1) by omega, runSteps_add, runSteps_one_of_step hs,
            ih (k + 1) (by omega) (by omega) hlt (a + 1), Nat.add_assoc]

private theorem runSteps_divRestore {m r : ℕ} (P : RegisterMachine.Program m (r + 1))
    (q : Fin m) (a b : ℕ) :
    (compileRegMachine P).runSteps ((statePrime P q + 1) * b + 1) (.running (.divRestore q) a b) =
      .running (.dispatch (branchZero P q)) (a + statePrime P q * b) 0 := by
  have hi : (compileRegMachine P).instr (.divRestore q) =
      .jzdec .two (.dispatch (branchZero P q)) (.divRestoreStep q ⟨0, statePrime_pos P q⟩) := rfl
  induction b generalizing a with
  | zero =>
      rw [Nat.mul_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
      exact runSteps_one_of_step (stepState_running_jzdec_two_zero _ hi a)
  | succ b ih =>
      have hs1 : (compileRegMachine P).stepState (.running (.divRestore q) a (b + 1)) =
          some (.running (.divRestoreStep q ⟨0, statePrime_pos P q⟩) a b) :=
        stepState_running_jzdec_two_succ _ hi a b
      have hs2 := runSteps_divRestoreStep_rem P q (statePrime P q) 0 (le_trans (by decide)
        (statePrime_two_le P q)) (Nat.zero_add _) (statePrime_pos P q) a b
      rw [show (statePrime P q + 1) * (b + 1) + 1 =
          1 + (statePrime P q + ((statePrime P q + 1) * b + 1)) by ring,
        runSteps_add, runSteps_one_of_step hs1, runSteps_add, hs2, ih (a + statePrime P q),
        Nat.add_assoc, Nat.mul_succ, Nat.add_comm (statePrime P q * b) (statePrime P q)]

private theorem runSteps_divAddRem {m r : ℕ} (P : RegisterMachine.Program m (r + 1))
    (q : Fin m) (k : ℕ) (hk : k < statePrime P q) (a b : ℕ) :
    (compileRegMachine P).runSteps (k + 1) (.running (.divAddRem q ⟨k, hk⟩) a b) =
      .running (.divRestore q) (a + k + 1) b := by
  induction k generalizing a with
  | zero =>
      have hi : (compileRegMachine P).instr (.divAddRem q ⟨0, hk⟩) =
          .inc .one (.divRestore q) := by
        simp [compileRegMachine]
      exact runSteps_one_of_step (stepState_running_inc_one _ hi a b)
  | succ k ih =>
      have hi : (compileRegMachine P).instr (.divAddRem q ⟨k + 1, hk⟩) =
          .inc .one (.divAddRem q ⟨k, by omega⟩) := by
        simp [compileRegMachine]
      have hs := stepState_running_inc_one (compileRegMachine P) hi a b
      rw [show k + 1 + 1 = 1 + (k + 1) by omega, runSteps_add, runSteps_one_of_step hs,
        ih (by omega) (a + 1)]
      congr 1; omega

private theorem runSteps_divScan_ge {m r : ℕ} (P : RegisterMachine.Program m (r + 1))
    (q : Fin m) (d k : ℕ) (hk1 : 1 ≤ k) (hd1 : 1 ≤ d) (hsum : k + d = statePrime P q)
    (hk : k < statePrime P q) (c1 b : ℕ) (hc1 : d ≤ c1) :
    (compileRegMachine P).runSteps (d + 1) (.running (.divScan q ⟨k, hk⟩) c1 b) =
      .running (.dispatch q.castSucc) (c1 - d) (b + 1) := by
  induction d generalizing k c1 with
  | zero => omega
  | succ d ih =>
      have hk0 : k ≠ 0 := by omega
      cases d with
      | zero =>
          have hnot : ¬ (k + 1 < statePrime P q) := by omega
          have hi : (compileRegMachine P).instr (.divScan q ⟨k, hk⟩) =
              .jzdec .one (.divAddRem q ⟨k - 1, by omega⟩) (.divPushC2 q) := by
            simp [compileRegMachine, hk0, hnot]
          obtain ⟨c1', rfl⟩ : ∃ c1', c1 = c1' + 1 := ⟨c1 - 1, by omega⟩
          have hs1 := stepState_running_jzdec_one_succ (compileRegMachine P) hi c1' b
          have hs2 := stepState_running_inc_two (compileRegMachine P)
            (q := .divPushC2 q) rfl c1' b
          rw [show 0 + 1 + 1 = 1 + 1 by rfl, runSteps_add, runSteps_one_of_step hs1,
            runSteps_one_of_step hs2]
          rfl
      | succ d =>
          have hlt : k + 1 < statePrime P q := by omega
          have hi : (compileRegMachine P).instr (.divScan q ⟨k, hk⟩) =
              .jzdec .one (.divAddRem q ⟨k - 1, by omega⟩) (.divScan q ⟨k + 1, hlt⟩) := by
            simp [compileRegMachine, hk0, hlt]
          obtain ⟨c1', rfl⟩ : ∃ c1', c1 = c1' + 1 := ⟨c1 - 1, by omega⟩
          have hs1 := stepState_running_jzdec_one_succ (compileRegMachine P) hi c1' b
          rw [show d + 1 + 1 + 1 = 1 + (d + 1 + 1) by omega, runSteps_add,
            runSteps_one_of_step hs1,
            ih (k + 1) (by omega) (by omega) (by omega) hlt c1' (by omega)]
          congr 1; omega

private theorem runSteps_divScan_lt {m r : ℕ} (P : RegisterMachine.Program m (r + 1))
    (q : Fin m) (k c1 : ℕ) (hk1 : 1 ≤ k) (hk : k < statePrime P q)
    (hlt : k + c1 < statePrime P q) (b : ℕ) :
    (compileRegMachine P).runSteps (c1 + 1) (.running (.divScan q ⟨k, hk⟩) c1 b) =
      .running (.divAddRem q ⟨k + c1 - 1, by omega⟩) 0 b := by
  induction c1 generalizing k with
  | zero =>
      have hk0 : k ≠ 0 := by omega
      have hsub :
          (compileRegMachine P).stepState (.running (.divScan q ⟨k, hk⟩) 0 b) =
            some (.running (.divAddRem q ⟨k - 1, by omega⟩) 0 b) := by
        by_cases hstep : k + 1 < statePrime P q
        · have hi : (compileRegMachine P).instr (.divScan q ⟨k, hk⟩) =
              .jzdec .one (.divAddRem q ⟨k - 1, by omega⟩) (.divScan q ⟨k + 1, hstep⟩) := by
            simp [compileRegMachine, hk0, hstep]
          exact stepState_running_jzdec_one_zero _ hi b
        · have hi : (compileRegMachine P).instr (.divScan q ⟨k, hk⟩) =
              .jzdec .one (.divAddRem q ⟨k - 1, by omega⟩) (.divPushC2 q) := by
            simp [compileRegMachine, hk0, hstep]
          exact stepState_running_jzdec_one_zero _ hi b
      simpa using runSteps_one_of_step hsub
  | succ c1 ih =>
      have hk0 : k ≠ 0 := by omega
      have hnext : k + 1 < statePrime P q := by omega
      have hi : (compileRegMachine P).instr (.divScan q ⟨k, hk⟩) =
          .jzdec .one (.divAddRem q ⟨k - 1, by omega⟩) (.divScan q ⟨k + 1, hnext⟩) := by
        simp [compileRegMachine, hk0, hnext]
      have hs1 := stepState_running_jzdec_one_succ (compileRegMachine P) hi c1 b
      rw [show c1 + 1 + 1 = 1 + (c1 + 1) by omega, runSteps_add, runSteps_one_of_step hs1,
        ih (k + 1) (by omega) hnext (by omega)]
      congr 3; omega

private theorem runSteps_div_round {m r : ℕ} (P : RegisterMachine.Program m (r + 1))
    {q : Fin m} {j : Fin (r + 1)} {q₀ q₁ : Fin (m + 1)} (hP : P q = .jzdec j q₀ q₁)
    (a b : ℕ) :
    (compileRegMachine P).runSteps (statePrime P q + 1)
        (.running (.dispatch q.castSucc) (a + statePrime P q) b) =
      .running (.dispatch q.castSucc) a (b + 1) := by
  have hp2 : 2 ≤ statePrime P q := statePrime_two_le P q
  have hdisp : (compileRegMachine P).instr (.dispatch q.castSucc) =
      .jzdec .one (.moveC2ToC1 q₁ 0) (.divScan q ⟨1, hp2⟩) := by
    simp [compileRegMachine, Fin.lastCases_castSucc, hP]
  have hs1 : (compileRegMachine P).stepState
      (.running (.dispatch q.castSucc) (a + statePrime P q) b) =
      some (.running (.divScan q ⟨1, hp2⟩) (a + statePrime P q - 1) b) := by
    rw [show a + statePrime P q = (a + statePrime P q - 1) + 1 by omega]
    exact stepState_running_jzdec_one_succ _ hdisp _ b
  have hs2 := runSteps_divScan_ge P q (statePrime P q - 1) 1 (le_refl 1) (by omega)
    (by omega) hp2 (a + statePrime P q - 1) b (by omega)
  rw [show statePrime P q + 1 = 1 + ((statePrime P q - 1) + 1) by omega,
    runSteps_add, runSteps_one_of_step hs1, hs2]
  congr 2; omega

private theorem runSteps_div_rounds {m r : ℕ} (P : RegisterMachine.Program m (r + 1))
    {q : Fin m} {j : Fin (r + 1)} {q₀ q₁ : Fin (m + 1)} (hP : P q = .jzdec j q₀ q₁)
    (qdiv rem b : ℕ) :
    (compileRegMachine P).runSteps ((statePrime P q + 1) * qdiv)
        (.running (.dispatch q.castSucc) (rem + statePrime P q * qdiv) b) =
      .running (.dispatch q.castSucc) rem (b + qdiv) := by
  induction qdiv generalizing b with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero, runSteps_zero]
  | succ qdiv ih =>
      rw [show rem + statePrime P q * (qdiv + 1) =
          (rem + statePrime P q * qdiv) + statePrime P q by ring,
        show (statePrime P q + 1) * (qdiv + 1) =
          (statePrime P q + 1) + (statePrime P q + 1) * qdiv by ring,
        runSteps_add, runSteps_div_round P hP _ b, ih (b + 1), Nat.add_assoc, Nat.add_comm 1 qdiv]

private theorem compileRegMachine_step_sim {m r : ℕ} (P : RegisterMachine.Program m (r + 1))
    {q q' : Fin (m + 1)} {reg reg' : Fin (r + 1) → ℕ}
    (hstep : P.step (q, reg) = some (q', reg')) :
    ∃ k ≥ 1, (compileRegMachine P).runSteps k (.running (.dispatch q) (godelEncode reg) 0) =
      .running (.dispatch q') (godelEncode reg') 0 := by
  refine Fin.lastCases (fun h ↦ by simp at h) (fun i h ↦ ?_) q hstep
  cases hPi : P i with
  | inc j q₁ =>
      simp only [RegisterMachine.Program.step_castSucc_inc P hPi, Option.some.injEq,
        Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hp : statePrime P i = Nat.nth Nat.Prime j.1 := by simp [statePrime, regPrime, hPi]
      refine ⟨(statePrime P i + 1) * godelEncode reg + 1 +
          (2 * (statePrime P i * godelEncode reg) + 1), by omega, ?_⟩
      rw [runSteps_add, runSteps_inc_loop P hPi (godelEncode reg) 0, Nat.zero_add,
        runSteps_moveC2ToC1, Nat.zero_add, hp, godelEncode_update_inc]
  | jzdec j q₀ q₁ =>
      have hp : statePrime P i = Nat.nth Nat.Prime j.1 := by simp [statePrime, regPrime, hPi]
      have hbz : branchZero P i = q₀ := by simp [branchZero, hPi]
      cases hj : reg j with
      | zero =>
          simp only [RegisterMachine.Program.step_castSucc_jzdec_zero P hPi hj,
            Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hp2 : 2 ≤ statePrime P i := statePrime_two_le P i
          have hndvd : ¬ statePrime P i ∣ godelEncode reg := by
            rw [hp, godelEncode_dvd_prime_iff]
            exact not_not.mpr hj
          set p := statePrime P i
          set qdiv := godelEncode reg / p
          set rem := godelEncode reg % p
          have hdivmod : rem + p * qdiv = godelEncode reg := by
            simpa [Nat.add_comm] using Nat.div_add_mod (godelEncode reg) p
          have hrem_pos : 1 ≤ rem := by
            by_contra h0
            have hz : rem = 0 := by omega
            exact hndvd (Nat.dvd_of_mod_eq_zero hz)
          have hrem_lt : rem < p := Nat.mod_lt _ (statePrime_pos P i)
          have hdisp : (compileRegMachine P).instr (.dispatch i.castSucc) =
              .jzdec .one (.moveC2ToC1 q₁ 0) (.divScan i ⟨1, hp2⟩) := by
            simp [compileRegMachine, Fin.lastCases_castSucc, hPi]
          have hs1 : (compileRegMachine P).stepState (.running (.dispatch i.castSucc) rem qdiv) =
              some (.running (.divScan i ⟨1, hp2⟩) (rem - 1) qdiv) := by
            rw [show rem = (rem - 1) + 1 by omega]
            exact stepState_running_jzdec_one_succ _ hdisp (rem - 1) qdiv
          have hs2 := runSteps_divScan_lt P i 1 (rem - 1) (le_refl 1) hp2 (by omega) qdiv
          have hs3 := runSteps_divAddRem P i (rem - 1) (by omega) 0 qdiv
          have hs4 := runSteps_divRestore P i rem qdiv
          have hidx : (⟨1 + (rem - 1) - 1, by omega⟩ : Fin (statePrime P i)) =
              ⟨rem - 1, by omega⟩ := by
            ext; dsimp only; omega
          refine ⟨(p + 1) * qdiv + (1 + ((rem - 1 + 1) +
              ((rem - 1 + 1) + ((p + 1) * qdiv + 1)))), by omega, ?_⟩
          rw [← hdivmod, runSteps_add, runSteps_div_rounds P hPi qdiv rem 0, Nat.zero_add,
            runSteps_add, runSteps_one_of_step hs1, runSteps_add, hs2, hidx,
            runSteps_add, hs3, show 0 + (rem - 1) + 1 = rem by omega, hs4, hbz, hdivmod]
      | succ k =>
          simp only [RegisterMachine.Program.step_castSucc_jzdec_pos P hPi hj,
            Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          set p := statePrime P i
          set qdiv := godelEncode reg / p
          have hdvd : p ∣ godelEncode reg := by
            rw [hp, godelEncode_dvd_prime_iff]
            omega
          have hmul : 0 + p * qdiv = godelEncode reg := by
            rw [Nat.zero_add, Nat.mul_div_cancel' hdvd]
          have hdisp : (compileRegMachine P).instr (.dispatch i.castSucc) =
              .jzdec .one (.moveC2ToC1 q₁ 0) (.divScan i ⟨1, statePrime_two_le P i⟩) := by
            simp [compileRegMachine, Fin.lastCases_castSucc, hPi]
          have hs1 : (compileRegMachine P).stepState (.running (.dispatch i.castSucc) 0 qdiv) =
              some (.running (.moveC2ToC1 q₁ 0) 0 qdiv) :=
            stepState_running_jzdec_one_zero _ hdisp qdiv
          refine ⟨(p + 1) * qdiv + (1 + (2 * qdiv + 1)), by omega, ?_⟩
          rw [← hmul, runSteps_add, runSteps_div_rounds P hPi qdiv 0 0, Nat.zero_add,
            runSteps_add, runSteps_one_of_step hs1, runSteps_moveC2ToC1, Nat.zero_add,
            show qdiv = godelEncode (Function.update reg j k) by
              simpa [qdiv, hp] using godelEncode_div_prime_of_pos reg j hj]

private theorem compileRegMachine_run_sim {m r : ℕ} (P : RegisterMachine.Program m (r + 1))
    (T : ℕ) (q : Fin (m + 1)) (reg : Fin (r + 1) → ℕ)
    (hne : ∀ t < T, (P.run t (q, reg)).1 ≠ Fin.last m) :
    ∃ k ≥ T, (compileRegMachine P).runSteps k (.running (.dispatch q) (godelEncode reg) 0) =
      .running (.dispatch (P.run T (q, reg)).1) (godelEncode (P.run T (q, reg)).2) 0 := by
  induction T with
  | zero => exact ⟨0, le_refl 0, by rw [runSteps_zero, RegisterMachine.Program.run_zero]⟩
  | succ T ih =>
      obtain ⟨k₁, hk₁, hrun₁⟩ := ih fun t ht ↦ hne t (Nat.lt_succ_of_lt ht)
      have hnotlast : (P.run T (q, reg)).1 ≠ Fin.last m := hne T (Nat.lt_succ_self T)
      have hnone : P.step (P.run T (q, reg)) ≠ none := by
        rwa [ne_eq, RegisterMachine.Program.step_eq_none_iff]
      obtain ⟨next, hnext⟩ := Option.ne_none_iff_exists'.mp hnone
      have hrun_next : P.run (T + 1) (q, reg) = next := by
        rw [RegisterMachine.Program.run_succ', RegisterMachine.Program.stepOrStay_of_step hnext]
      obtain ⟨k₂, hk₂, hrun₂⟩ := compileRegMachine_step_sim P hnext
      refine ⟨k₁ + k₂, by omega, ?_⟩
      rw [runSteps_add, hrun₁, ← hrun_next] at *
      exact hrun₂

private theorem compileRegMachine_last_halted_iff {m r : ℕ}
    (P : RegisterMachine.Program m (r + 1)) (reg : Fin (r + 1) → ℕ) (b : Bool) :
    (∃ d : ℕ, (compileRegMachine P).runSteps d
        (.running (.dispatch (Fin.last m)) (godelEncode reg) 0) = .halted b) ↔
      reg = Fin.cons (if b then 1 else 0) 0 := by
  have hdisp : (compileRegMachine P).instr (.dispatch (Fin.last m)) =
      .jzdec .one (.dispatch (Fin.last m)) .haltCheck1 := by
    simp [compileRegMachine, Fin.lastCases_last]
  have hchk : (compileRegMachine P).instr .haltCheck1 =
      .jzdec .one (.haltDone false) (.haltDone true) := rfl
  have hdone : ∀ x : Bool, (compileRegMachine P).instr (.haltDone x) = .halt x := fun _ ↦ rfl
  have hpos := godelEncode_pos reg
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨c, hc⟩ : ∃ c, godelEncode reg = c + 1 := ⟨godelEncode reg - 1, by omega⟩
    have hs1 : (compileRegMachine P).stepState
        (.running (.dispatch (Fin.last m)) (c + 1) 0) = some (.running .haltCheck1 c 0) :=
      stepState_running_jzdec_one_succ _ hdisp c 0
    rcases c with _ | c'
    · have hs2 : (compileRegMachine P).stepState (.running .haltCheck1 0 0) =
          some (.running (.haltDone false) 0 0) :=
        stepState_running_jzdec_one_zero _ hchk 0
      have hs3 : (compileRegMachine P).stepState (.running (.haltDone false) 0 0) =
          some (.halted false) :=
        stepState_running_halt_zero _ (hdone false)
      have h3 : (compileRegMachine P).runSteps 3
          (.running (.dispatch (Fin.last m)) (godelEncode reg) 0) = .halted false := by
        rw [hc, show (3 : ℕ) = 1 + 1 + 1 by rfl, runSteps_add, runSteps_add,
          runSteps_one_of_step hs1, runSteps_one_of_step hs2, runSteps_one_of_step hs3]
      have hmax : (MachineState.halted b : MachineState (SimState m r P)) = .halted false :=
        (runSteps_eq_halted_of_le _ hd (le_max_left d 3)).symm.trans
          (runSteps_eq_halted_of_le _ h3 (le_max_right d 3))
      cases hmax
      have hzero : (0 : Fin (r + 1) → ℕ) = Fin.cons 0 0 := by
        ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      simpa [hzero] using (godelEncode_eq_one_iff reg).mp hc
    · rcases c' with _ | c''
      · have hs2 : (compileRegMachine P).stepState (.running .haltCheck1 1 0) =
            some (.running (.haltDone true) 0 0) :=
          stepState_running_jzdec_one_succ _ hchk 0 0
        have hs3 : (compileRegMachine P).stepState (.running (.haltDone true) 0 0) =
            some (.halted true) :=
          stepState_running_halt_zero _ (hdone true)
        have h3 : (compileRegMachine P).runSteps 3
            (.running (.dispatch (Fin.last m)) (godelEncode reg) 0) = .halted true := by
          rw [hc, show (3 : ℕ) = 1 + 1 + 1 by rfl, runSteps_add, runSteps_add,
            runSteps_one_of_step hs1, runSteps_one_of_step hs2, runSteps_one_of_step hs3]
        have hmax : (MachineState.halted b : MachineState (SimState m r P)) = .halted true :=
          (runSteps_eq_halted_of_le _ hd (le_max_left d 3)).symm.trans
            (runSteps_eq_halted_of_le _ h3 (le_max_right d 3))
        cases hmax
        simpa using (godelEncode_eq_two_iff reg).mp hc
      · have hs2 : (compileRegMachine P).stepState (.running .haltCheck1 (c'' + 2) 0) =
            some (.running (.haltDone true) (c'' + 1) 0) :=
          stepState_running_jzdec_one_succ _ hchk (c'' + 1) 0
        have hstuck : ∀ k : ℕ, (compileRegMachine P).runSteps k
            (.running (.haltDone true) (c'' + 1) 0) = .running (.haltDone true) (c'' + 1) 0 := by
          intro k
          induction k with
          | zero => rw [runSteps_zero]
          | succ k ih =>
              have hnone : (compileRegMachine P).stepState
                  (.running (.haltDone true) (c'' + 1) 0) = none := by
                rw [stepState_running_halt _ (hdone true)]
                simp
              rw [runSteps_succ, stepStateOrStay_def, hnone, Option.getD_none, ih]
        have h2 : (compileRegMachine P).runSteps 2
            (.running (.dispatch (Fin.last m)) (godelEncode reg) 0) =
            .running (.haltDone true) (c'' + 1) 0 := by
          rw [hc, show (2 : ℕ) = 1 + 1 by rfl, runSteps_add,
            runSteps_one_of_step hs1, runSteps_one_of_step hs2]
        have hrun_max : (compileRegMachine P).runSteps (d + 2)
            (.running (.dispatch (Fin.last m)) (godelEncode reg) 0) =
            .running (.haltDone true) (c'' + 1) 0 := by
          rw [Nat.add_comm d 2, runSteps_add, h2, hstuck d]
        have hbad := (runSteps_eq_halted_of_le _ hd (Nat.le_add_right d 2)).symm.trans hrun_max
        cases hbad
  · rintro rfl
    cases b
    · have h1 : godelEncode (Fin.cons (if false then 1 else 0) (0 : Fin r → ℕ)) = 1 := by
        change godelEncode (Fin.cons 0 (fun _ : Fin r ↦ 0)) = 1
        exact godelEncode_cons_single 0
      have hs1 : (compileRegMachine P).stepState (.running (.dispatch (Fin.last m)) 1 0) =
          some (.running .haltCheck1 0 0) :=
        stepState_running_jzdec_one_succ _ hdisp 0 0
      have hs2 : (compileRegMachine P).stepState (.running .haltCheck1 0 0) =
          some (.running (.haltDone false) 0 0) :=
        stepState_running_jzdec_one_zero _ hchk 0
      have hs3 : (compileRegMachine P).stepState (.running (.haltDone false) 0 0) =
          some (.halted false) :=
        stepState_running_halt_zero _ (hdone false)
      refine ⟨3, ?_⟩
      rw [h1, show (3 : ℕ) = 1 + 1 + 1 by rfl, runSteps_add, runSteps_add,
        runSteps_one_of_step hs1, runSteps_one_of_step hs2, runSteps_one_of_step hs3]
    · have h2 : godelEncode (Fin.cons (if true then 1 else 0) (0 : Fin r → ℕ)) = 2 := by
        change godelEncode (Fin.cons 1 (fun _ : Fin r ↦ 0)) = 2
        exact godelEncode_cons_single 1
      have hs1 : (compileRegMachine P).stepState (.running (.dispatch (Fin.last m)) 2 0) =
          some (.running .haltCheck1 1 0) :=
        stepState_running_jzdec_one_succ _ hdisp 1 0
      have hs2 : (compileRegMachine P).stepState (.running .haltCheck1 1 0) =
          some (.running (.haltDone true) 0 0) :=
        stepState_running_jzdec_one_succ _ hchk 0 0
      have hs3 : (compileRegMachine P).stepState (.running (.haltDone true) 0 0) =
          some (.halted true) :=
        stepState_running_halt_zero _ (hdone true)
      refine ⟨3, ?_⟩
      rw [h2, show (3 : ℕ) = 1 + 1 + 1 by rfl, runSteps_add, runSteps_add,
        runSteps_one_of_step hs1, runSteps_one_of_step hs2, runSteps_one_of_step hs3]

/-- Exact halting characterization of `compileRegMachine P` from any `(q, reg)` configuration. -/
theorem compileRegMachine_halts_iff {m r : ℕ} (P : RegisterMachine.Program m (r + 1))
    (q : Fin (m + 1)) (reg : Fin (r + 1) → ℕ) (b : Bool) :
    (∃ k : ℕ, (compileRegMachine P).runSteps k
        (.running (.dispatch q) (godelEncode reg) 0) = .halted b) ↔
      ∃ t : ℕ, P.run t (q, reg) = (Fin.last m, Fin.cons (if b then 1 else 0) 0) := by
  classical
  constructor
  · rintro ⟨K, hK⟩
    by_cases hreach : ∃ t : ℕ, (P.run t (q, reg)).1 = Fin.last m
    · let t := Nat.find hreach
      have ht_last : (P.run t (q, reg)).1 = Fin.last m := Nat.find_spec hreach
      have hne : ∀ s < t, (P.run s (q, reg)).1 ≠ Fin.last m := fun s hs ↦ Nat.find_min hreach hs
      obtain ⟨K₁, _, hrun₁⟩ := compileRegMachine_run_sim P t q reg hne
      have hK_max : (compileRegMachine P).runSteps (max K K₁)
          (.running (.dispatch q) (godelEncode reg) 0) = .halted b :=
        runSteps_eq_halted_of_le _ hK (le_max_left K K₁)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right K K₁)
      rw [hd, runSteps_add, hrun₁, ht_last] at hK_max
      have hreg := (compileRegMachine_last_halted_iff P (P.run t (q, reg)).2 b).mp ⟨d, hK_max⟩
      exact ⟨t, Prod.ext ht_last hreg⟩
    · have hne : ∀ s < K, (P.run s (q, reg)).1 ≠ Fin.last m :=
        fun s _ hs ↦ hreach ⟨s, hs⟩
      obtain ⟨k, hk, hrun⟩ := compileRegMachine_run_sim P K q reg hne
      have hbad := (runSteps_eq_halted_of_le _ hK hk).symm.trans hrun
      cases hbad
  · rintro ⟨t, ht⟩
    have hex : ∃ s : ℕ, (P.run s (q, reg)).1 = Fin.last m := ⟨t, congrArg Prod.fst ht⟩
    let t₀ := Nat.find hex
    have ht₀_last : (P.run t₀ (q, reg)).1 = Fin.last m := Nat.find_spec hex
    have ht₀_le : t₀ ≤ t := Nat.find_min' hex (congrArg Prod.fst ht)
    have hreg : (P.run t₀ (q, reg)).2 = Fin.cons (if b then 1 else 0) 0 := by
      have hstay := RegisterMachine.Program.run_eq_of_le (Prod.ext ht₀_last rfl) ht₀_le
      rw [ht] at hstay
      exact (congrArg Prod.snd hstay).symm
    have hne : ∀ s < t₀, (P.run s (q, reg)).1 ≠ Fin.last m := fun s hs ↦ Nat.find_min hex hs
    obtain ⟨K₁, _, hrun₁⟩ := compileRegMachine_run_sim P t₀ q reg hne
    obtain ⟨d, hd⟩ := (compileRegMachine_last_halted_iff P (P.run t₀ (q, reg)).2 b).mpr hreg
    refine ⟨K₁ + d, ?_⟩
    rw [runSteps_add, hrun₁, ht₀_last, hd]

end CompileSim

/-- Bidirectional halting correspondence for `compileRegMachine P` on Gödel-encoded input `2^n`. -/
theorem compileRegMachine_haltsWith_iff {m r : ℕ} (P : RegisterMachine.Program m (r + 1))
    (n : ℕ) (b : Bool) :
    (compileRegMachine P).HaltsWith (2 ^ n) b ↔
      ∃ t : ℕ, P.run t (0, Fin.cons n 0) = (Fin.last m, Fin.cons (if b then 1 else 0) 0) := by
  rw [TwoCounterMachine.haltsWith_iff_exists_runSteps_halted]
  have h2 : godelEncode (Fin.cons n (0 : Fin r → ℕ)) = 2 ^ n := godelEncode_cons_single n
  change (∃ k, (compileRegMachine P).runSteps k (.running (.dispatch 0) (2 ^ n) 0) =
      .halted b) ↔ _
  rw [← h2]
  exact compileRegMachine_halts_iff P 0 (Fin.cons n 0) b

/-- Exact boolean halting equivalence for `compileRegProg P` on input `2^n`. -/
theorem compileRegProg_haltsWith_iff {m r : ℕ} (P : RegisterMachine.Program m (r + 1))
    (n : ℕ) (b : Bool) :
    (compileRegProg P).machine.HaltsWith (2 ^ n) b ↔
      ∃ t : ℕ, P.run t (0, Fin.cons n 0) = (Fin.last m, Fin.cons (if b then 1 else 0) 0) := by
  change ((compileRegMachine P).mapEquiv
    (Fintype.equivFinOfCardEq (simState_card_eq P))).HaltsWith (2 ^ n) b ↔ _
  rw [TwoCounterMachine.mapEquiv_haltsWith, compileRegMachine_haltsWith_iff]

/-- `compileRegProg P` accepts `2^n` with output `true` iff `P` halts at
`(Fin.last m, Fin.cons 1 0)`. -/
theorem compileRegProg_haltsWith_true_iff {m r : ℕ} (P : RegisterMachine.Program m (r + 1))
    (n : ℕ) :
    (compileRegProg P).machine.HaltsWith (2 ^ n) true ↔
      ∃ t : ℕ, P.run t (0, Fin.cons n 0) = (Fin.last m, Fin.cons 1 0) := by
  simpa using compileRegProg_haltsWith_iff P n true

/-- `compileRegProg P` accepts `2^n` with output `false` iff `P` halts at `(Fin.last m, 0)`. -/
theorem compileRegProg_haltsWith_false_iff {m r : ℕ} (P : RegisterMachine.Program m (r + 1))
    (n : ℕ) :
    (compileRegProg P).machine.HaltsWith (2 ^ n) false ↔
      ∃ t : ℕ, P.run t (0, Fin.cons n 0) = (Fin.last m, 0) := by
  have hzero : Fin.cons 0 (0 : Fin r → ℕ) = (0 : Fin (r + 1) → ℕ) := by
    ext i
    refine Fin.cases rfl (fun _ ↦ rfl) i
  simpa [hzero] using compileRegProg_haltsWith_iff P n false

end Papers.arxiv_2411_15979
