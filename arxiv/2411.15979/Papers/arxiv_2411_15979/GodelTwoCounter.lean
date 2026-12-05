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

public import PaperLib.Computability.Primrec.Arithmetic
public import Papers.arxiv_2411_15979.TwoCounterMachine

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import all Papers.arxiv_2411_15979.TwoCounterMachine

/-!
# State Transport, Gödel Register Coding, and Exponential Input Prefix for Two-Counter Machines

This module supplies the reusable two-counter machine infrastructure underlying register-machine
simulation in `Papers/arxiv_2411_15979/RegisterToTwoCounter.lean`:

* `TwoCounterMachine.MachineState.map`, `TwoCounterMachine.runSteps_mapEquiv`, and
  `TwoCounterMachine.mapEquiv_haltsWith`: simulation transport along state relabelings and
  equivalences.
* `godelEncode`: prime-power encoding `∏ i, p_i ^ (reg i)` of register vectors together with
  positivity, update, divisibility, division, and `1` / `2` characterization lemmas.
* `prependPow2`, `primrec₂_prependPow2`, and `prependPow2_haltsWith_iff`: primitive-recursive
  `O(e)`-state header initializing `(0, 0) →* (2^e, 0)` before running a `FinTwoCounterMachine`.

## Source correspondence

* `arXiv:2411.15979v1`, Section 3 (`main.tex` lines 767–769 and `\label{thm:basic-inseparability}`,
  lines 838–870): foundational encoding and primitive-recursive machine construction for the
  Minsky simulation bridge.
-/

public section

namespace Papers.arxiv_2411_15979

open scoped Computability

/-! ### State Relabelings and Simulation Transport -/

theorem TwoCounterInstr.map_injective {Q Q' : Type*} {f : Q → Q'}
    (hf : Function.Injective f) :
    Function.Injective (TwoCounterInstr.map f) := by
  intro i₁ i₂ h
  cases i₁ with
  | inc r₁ q₁ =>
      cases i₂ with
      | inc r₂ q₂ =>
          simp only [TwoCounterInstr.map_inc, TwoCounterInstr.inc.injEq] at h
          rcases h with ⟨rfl, hq⟩
          rw [hf hq]
      | jzdec => simp at h
      | halt => simp at h
  | jzdec r₁ q₁ q₂ =>
      cases i₂ with
      | inc => simp at h
      | jzdec r₂ q₁' q₂' =>
          simp only [TwoCounterInstr.map_jzdec, TwoCounterInstr.jzdec.injEq] at h
          rcases h with ⟨rfl, h1, h2⟩
          rw [hf h1, hf h2]
      | halt => simp at h
  | halt x₁ =>
      cases i₂ with
      | inc => simp at h
      | jzdec => simp at h
      | halt x₂ =>
          simp only [TwoCounterInstr.map_halt, TwoCounterInstr.halt.injEq] at h
          rw [h]

namespace TwoCounterMachine

/-- Map the control state inside a syntactic `MachineState Q` along `f : Q → Q'`. -/
def MachineState.map {Q Q' : Type*} (f : Q → Q') : MachineState Q → MachineState Q'
  | .running q n m => .running (f q) n m
  | .halted x => .halted x

@[simp] theorem MachineState.map_running {Q Q' : Type*} (f : Q → Q') (q : Q) (n m : ℕ) :
    (MachineState.running q n m).map f = .running (f q) n m := by rfl

@[simp] theorem MachineState.map_halted {Q Q' : Type*} (f : Q → Q') (x : Bool) :
    (MachineState.halted (Q := Q) x).map f = .halted x := by rfl

@[simp] theorem MachineState.map_eq_halted_iff {Q Q' : Type*} (f : Q → Q')
    (s : MachineState Q) (x : Bool) :
    s.map f = .halted x ↔ s = .halted x := by
  cases s <;> simp

/-- Any state map `f : Q → Q'` preserving instructions preserves `stepState`. -/
theorem stepState_of_instr_map {Q Q' : Type*} {M : TwoCounterMachine Q}
    {M' : TwoCounterMachine Q'} {f : Q → Q'}
    (hf : ∀ q : Q, M'.instr (f q) = (M.instr q).map f) (s : MachineState Q) :
    M'.stepState (s.map f) = (M.stepState s).map (MachineState.map f) := by
  cases s with
  | halted x =>
      rw [MachineState.map_halted, stepState_halted, stepState_halted, Option.map_none]
  | running q n m =>
      rw [MachineState.map_running]
      cases hq : M.instr q with
      | inc r q' =>
          have hq' : M'.instr (f q) = .inc r (f q') := by
            rw [hf q, hq, TwoCounterInstr.map_inc]
          cases r
          · rw [stepState_running_inc_one M hq, stepState_running_inc_one M' hq']
            rfl
          · rw [stepState_running_inc_two M hq, stepState_running_inc_two M' hq']
            rfl
      | jzdec r q₁ q₂ =>
          have hq' : M'.instr (f q) = .jzdec r (f q₁) (f q₂) := by
            rw [hf q, hq, TwoCounterInstr.map_jzdec]
          cases r
          · cases n with
            | zero =>
                rw [stepState_running_jzdec_one_zero M hq, stepState_running_jzdec_one_zero M' hq']
                rfl
            | succ p =>
                rw [stepState_running_jzdec_one_succ M hq, stepState_running_jzdec_one_succ M' hq']
                rfl
          · cases m with
            | zero =>
                rw [stepState_running_jzdec_two_zero M hq, stepState_running_jzdec_two_zero M' hq']
                rfl
            | succ p =>
                rw [stepState_running_jzdec_two_succ M hq, stepState_running_jzdec_two_succ M' hq']
                rfl
      | halt x =>
          have hq' : M'.instr (f q) = .halt x := by
            rw [hf q, hq, TwoCounterInstr.map_halt]
          rw [stepState_running_halt M hq, stepState_running_halt M' hq']
          split_ifs <;> rfl

/-- Any state map `f : Q → Q'` preserving instructions commutes with `stepStateOrStay`. -/
theorem stepStateOrStay_of_instr_map {Q Q' : Type*} {M : TwoCounterMachine Q}
    {M' : TwoCounterMachine Q'} {f : Q → Q'}
    (hf : ∀ q : Q, M'.instr (f q) = (M.instr q).map f) (s : MachineState Q) :
    M'.stepStateOrStay (s.map f) = (M.stepStateOrStay s).map f := by
  rw [stepStateOrStay_def, stepState_of_instr_map hf, stepStateOrStay_def]
  cases M.stepState s <;> rfl

/-- Any state map `f : Q → Q'` preserving instructions commutes with `runSteps`. -/
theorem runSteps_of_instr_map {Q Q' : Type*} {M : TwoCounterMachine Q}
    {M' : TwoCounterMachine Q'} {f : Q → Q'}
    (hf : ∀ q : Q, M'.instr (f q) = (M.instr q).map f) (k : ℕ) (s : MachineState Q) :
    M'.runSteps k (s.map f) = (M.runSteps k s).map f := by
  induction k generalizing s with
  | zero => rw [runSteps_zero, runSteps_zero]
  | succ k ih =>
      rw [runSteps_succ, runSteps_succ, stepStateOrStay_of_instr_map hf, ih]

theorem stepState_mapEquiv {Q Q' : Type*} (M : TwoCounterMachine Q) (e : Q ≃ Q')
    (s : MachineState Q) :
    (M.mapEquiv e).stepState (s.map e) = (M.stepState s).map (MachineState.map e) :=
  stepState_of_instr_map (fun q ↦ by simp) s

theorem stepStateOrStay_mapEquiv {Q Q' : Type*} (M : TwoCounterMachine Q) (e : Q ≃ Q')
    (s : MachineState Q) :
    (M.mapEquiv e).stepStateOrStay (s.map e) = (M.stepStateOrStay s).map e :=
  stepStateOrStay_of_instr_map (fun q ↦ by simp) s

/-- Relabeling states along an equivalence `e : Q ≃ Q'` commutes with `runSteps`. -/
theorem runSteps_mapEquiv {Q Q' : Type*} (M : TwoCounterMachine Q) (e : Q ≃ Q')
    (k : ℕ) (s : MachineState Q) :
    (M.mapEquiv e).runSteps k (s.map e) = (M.runSteps k s).map e :=
  runSteps_of_instr_map (fun q ↦ by simp) k s

/-- `M.mapEquiv e` has the exact same halting behavior as `M`. -/
theorem mapEquiv_haltsWith {Q Q' : Type*} [Fintype Q] [Fintype Q']
    (M : TwoCounterMachine Q) (e : Q ≃ Q') (n : ℕ) (x : Bool) :
    (M.mapEquiv e).HaltsWith n x ↔ M.HaltsWith n x := by
  rw [haltsWith_iff_exists_runSteps_halted, haltsWith_iff_exists_runSteps_halted]
  refine exists_congr fun k ↦ ?_
  have hinit : MachineState.running (M.mapEquiv e).init n 0 =
      (MachineState.running M.init n 0).map e := by
    rw [TwoCounterMachine.mapEquiv_init, MachineState.map_running]
  rw [hinit, runSteps_mapEquiv, MachineState.map_eq_halted_iff]

end TwoCounterMachine

/-! ### Gödel Prime-Power Encoding of Register States -/

/-- Gödel prime-power encoding `∏ i, p_i ^ (reg i)` of a register assignment `reg : Fin r → ℕ`. -/
noncomputable def godelEncode {r : ℕ} (reg : Fin r → ℕ) : ℕ :=
  ∏ i : Fin r, (Nat.nth Nat.Prime i.1) ^ (reg i)

theorem godelEncode_pos {r : ℕ} (reg : Fin r → ℕ) : 0 < godelEncode reg :=
  Finset.prod_pos fun i _ ↦ pow_pos (Nat.prime_nth_prime i.1).pos _

theorem godelEncode_ne_zero {r : ℕ} (reg : Fin r → ℕ) : godelEncode reg ≠ 0 :=
  (godelEncode_pos reg).ne'

@[simp] theorem godelEncode_zero_all {r : ℕ} : godelEncode (fun _ : Fin r ↦ 0) = 1 := by
  simp [godelEncode]

theorem godelEncode_zero_reg {r : ℕ} : godelEncode (0 : Fin r → ℕ) = 1 :=
  godelEncode_zero_all

theorem godelEncode_cons_single (n : ℕ) {r : ℕ} :
    godelEncode (Fin.cons n (fun _ : Fin r ↦ 0)) = 2 ^ n := by
  simp [godelEncode, Fin.prod_univ_succ, Nat.nth_prime_zero_eq_two]

theorem godelEncode_eq_pow_mul_erase {r : ℕ} (reg : Fin r → ℕ) (j : Fin r) :
    godelEncode reg =
      (Nat.nth Nat.Prime j.1) ^ (reg j) *
        ∏ i ∈ Finset.univ.erase j, (Nat.nth Nat.Prime i.1) ^ (reg i) :=
  (Finset.mul_prod_erase Finset.univ (fun i : Fin r ↦ (Nat.nth Nat.Prime i.1) ^ (reg i))
    (Finset.mem_univ j)).symm

theorem godelEncode_update_eq {r : ℕ} (reg : Fin r → ℕ) (j : Fin r) (v : ℕ) :
    godelEncode (Function.update reg j v) =
      (Nat.nth Nat.Prime j.1) ^ v *
        ∏ i ∈ Finset.univ.erase j, (Nat.nth Nat.Prime i.1) ^ (reg i) := by
  rw [godelEncode_eq_pow_mul_erase (Function.update reg j v) j, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem godelEncode_update_inc {r : ℕ} (reg : Fin r → ℕ) (j : Fin r) :
    godelEncode (Function.update reg j (reg j + 1)) =
      Nat.nth Nat.Prime j.1 * godelEncode reg := by
  rw [godelEncode_update_eq, pow_succ', mul_assoc, ← godelEncode_eq_pow_mul_erase]

theorem godelEncode_update_succ_mul {r : ℕ} (reg : Fin r → ℕ) (j : Fin r) {k : ℕ}
    (hj : reg j = k + 1) :
    Nat.nth Nat.Prime j.1 * godelEncode (Function.update reg j k) = godelEncode reg := by
  rw [godelEncode_update_eq, ← mul_assoc, ← pow_succ', ← hj, ← godelEncode_eq_pow_mul_erase]

theorem godelEncode_dvd_prime_iff {r : ℕ} (reg : Fin r → ℕ) (j : Fin r) :
    Nat.nth Nat.Prime j.1 ∣ godelEncode reg ↔ reg j ≠ 0 := by
  constructor
  · intro hdvd h0
    rw [godelEncode_eq_pow_mul_erase reg j, h0, pow_zero, one_mul] at hdvd
    obtain ⟨i, hi, hidvd⟩ :=
      (Prime.dvd_finsetProd_iff (Nat.prime_nth_prime j.1).prime _).mp hdvd
    have hpi : Nat.nth Nat.Prime j.1 ∣ Nat.nth Nat.Prime i.1 :=
      (Nat.prime_nth_prime j.1).dvd_of_dvd_pow hidvd
    have heq : Nat.nth Nat.Prime j.1 = Nat.nth Nat.Prime i.1 :=
      (((Nat.prime_nth_prime i.1).dvd_iff_eq (Nat.prime_nth_prime j.1).ne_one).mp hpi).symm
    have hidx : j.1 = i.1 :=
      Nat.nth_injective Nat.infinite_setOfPred_prime heq
    exact (Finset.ne_of_mem_erase hi) (Fin.ext hidx).symm
  · intro hj
    rw [godelEncode_eq_pow_mul_erase reg j]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ hj) _

theorem godelEncode_mod_prime_eq_zero_iff {r : ℕ} (reg : Fin r → ℕ) (j : Fin r) :
    godelEncode reg % Nat.nth Nat.Prime j.1 = 0 ↔ reg j ≠ 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero, godelEncode_dvd_prime_iff]

theorem godelEncode_div_prime_of_pos {r : ℕ} (reg : Fin r → ℕ) (j : Fin r) {k : ℕ}
    (hj : reg j = k + 1) :
    godelEncode reg / Nat.nth Nat.Prime j.1 = godelEncode (Function.update reg j k) := by
  rw [← godelEncode_update_succ_mul reg j hj,
    Nat.mul_div_cancel_left _ (Nat.prime_nth_prime j.1).pos]

theorem godelEncode_eq_one_iff {r : ℕ} (reg : Fin r → ℕ) :
    godelEncode reg = 1 ↔ reg = 0 := by
  constructor
  · intro h
    ext i
    by_contra hi
    have hdvd := (godelEncode_dvd_prime_iff reg i).mpr hi
    rw [h] at hdvd
    exact (Nat.prime_nth_prime i.1).not_dvd_one hdvd
  · rintro rfl
    exact godelEncode_zero_reg

theorem godelEncode_eq_two_iff {r : ℕ} (reg : Fin (r + 1) → ℕ) :
    godelEncode reg = 2 ↔ reg = Fin.cons 1 0 := by
  constructor
  · intro h
    have htail : ∀ j : Fin r, reg j.succ = 0 := by
      intro j
      by_contra hj
      have hdvd := (godelEncode_dvd_prime_iff reg j.succ).mpr hj
      rw [h] at hdvd
      have heq : 2 = Nat.nth Nat.Prime j.succ.1 :=
        (Nat.prime_two.dvd_iff_eq (Nat.prime_nth_prime j.succ.1).ne_one).mp hdvd
      rw [← Nat.nth_prime_zero_eq_two] at heq
      have hidx := Nat.nth_injective Nat.infinite_setOfPred_prime heq
      simp at hidx
    have h0 : 2 ^ (reg 0) = 2 := by
      calc
        2 ^ (reg 0) = (Nat.nth Nat.Prime 0) ^ (reg 0) *
            ∏ j : Fin r, (Nat.nth Nat.Prime j.succ.1) ^ (reg j.succ) := by
          simp [Nat.nth_prime_zero_eq_two, htail]
        _ = godelEncode reg := by simp [godelEncode, Fin.prod_univ_succ]
        _ = 2 := h
    have hpow : reg 0 = 1 :=
      Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using h0)
    ext i
    refine Fin.cases (by simpa using hpow) (fun j ↦ by simp [htail j]) i
  · rintro rfl
    exact godelEncode_cons_single 1

/-! ### Primitive-Recursive `O(e)`-State `2^e` Initialization Prefix -/

/-- Five-state `c1 := 2 * c1` block at offset `1 + 5 * k`, transferring control from `1 + 5 * k`
to `1 + 5 * (k + 1)`. -/
def mul2Block (k : ℕ) : List (TwoCounterInstr ℕ) :=
  let base := 1 + 5 * k
  [ .jzdec .one (base + 1) (base + 2),
    .jzdec .two (base + 5) (base + 4),
    .inc .two (base + 3),
    .inc .two base,
    .inc .one (base + 1) ]

private theorem mul2Block_length (k : ℕ) : (mul2Block k).length = 5 := rfl

private def pow2Prefix (e : ℕ) : List (TwoCounterInstr ℕ) :=
  [.inc .one 1] ++ (List.range e).flatMap mul2Block

private theorem pow2Prefix_length (e : ℕ) : (pow2Prefix e).length = 1 + 5 * e := by
  dsimp only [pow2Prefix]
  rw [List.length_append, List.length_singleton]
  induction e with
  | zero => simp
  | succ e ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
        mul2Block_length]
      omega

private theorem pow2Prefix_getElem?_block {e k t : ℕ} (hk : k < e) (ht : t < 5) :
    (pow2Prefix e)[1 + 5 * k + t]? = (mul2Block k)[t]? := by
  induction e with
  | zero => omega
  | succ e ih =>
      have hexp : pow2Prefix (e + 1) = pow2Prefix e ++ mul2Block e := by
        simp [pow2Prefix, List.range_succ, List.flatMap_append]
      rw [hexp]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · rw [List.getElem?_append_left (by rw [pow2Prefix_length]; omega)]
        exact ih hlt
      · rw [List.getElem?_append_right (by rw [pow2Prefix_length]; omega), pow2Prefix_length,
          show 1 + 5 * k + t - (1 + 5 * k) = t by omega]

/-- Raw encoding tuple `(numStates, init, instrs)` prepending `2 + 5 * e` states initializing
`(0, 0) →* (2^e, 0)` before jumping into `M.machine.init`. -/
def prependPow2Raw (e : ℕ) (M : FinTwoCounterMachine) :
    ℕ × ℕ × List (TwoCounterInstr ℕ) :=
  let offset := 2 + 5 * e
  ( offset + M.numStates,
    0,
    pow2Prefix e ++
      [.jzdec .two (offset + M.machine.init.1) (offset + M.machine.init.1)] ++
      M.rawTuple.2.2.map (TwoCounterInstr.map (· + offset)) )

private theorem prependPow2Raw_valid (e : ℕ) (M : FinTwoCounterMachine) :
    finMachinePred (prependPow2Raw e M) := by
  have hm := (finMachineEquivSubtype M).2
  rw [finMachinePred_iff, finMachineEquivSubtype_apply_val] at hm
  rcases hm with ⟨_, hmlen, hmbound⟩
  have hmlen' : M.rawTuple.2.2.length = M.numStates + 1 := hmlen
  rw [finMachinePred_iff]
  refine ⟨by dsimp only [prependPow2Raw]; omega, ?_, ?_⟩
  · dsimp only [prependPow2Raw]
    rw [List.length_append, List.length_append, pow2Prefix_length, List.length_singleton,
      List.length_map, hmlen']
    omega
  · intro instr hi
    dsimp only [prependPow2Raw] at hi ⊢
    rw [List.mem_append, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · dsimp only [pow2Prefix] at hi
      rw [List.singleton_append, List.mem_cons, List.mem_flatMap] at hi
      rcases hi with rfl | ⟨k, hk, hmem⟩
      · simp only [instrWithinBound_inc]; omega
      · rw [List.mem_range] at hk
        dsimp only [mul2Block] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
          simp only [instrWithinBound_inc, instrWithinBound_jzdec] <;> omega
    · simp only [List.mem_singleton] at hi
      subst hi
      simp only [instrWithinBound_jzdec]
      have : M.machine.init.1 < M.numStates + 1 := M.machine.init.2
      omega
    · rw [List.mem_map] at hi
      obtain ⟨orig, horig, rfl⟩ := hi
      have hb := hmbound orig horig
      change instrWithinBound (M.numStates + 1) orig at hb
      cases orig with
      | inc r q =>
          simp only [TwoCounterInstr.map_inc, instrWithinBound_inc] at hb ⊢
          omega
      | jzdec r q₁ q₂ =>
          simp only [TwoCounterInstr.map_jzdec, instrWithinBound_jzdec] at hb ⊢
          omega
      | halt x => simp only [TwoCounterInstr.map_halt, instrWithinBound_halt]

/-- Prepend a `2 + 5 * e`-state header initializing counter 1 to `2^e` from `(0, 0)` before
running `M : FinTwoCounterMachine`. -/
def prependPow2 (e : ℕ) (M : FinTwoCounterMachine) : FinTwoCounterMachine :=
  finMachineEquivSubtype.symm ⟨prependPow2Raw e M, prependPow2Raw_valid e M⟩

/-! ### Primitive Recursiveness of `prependPow2` -/

private theorem primrec_twoCounterInstr_inc (r : CounterId) :
    Primrec (fun q : ℕ ↦ TwoCounterInstr.inc r q) :=
  ((Primrec.of_equiv_symm (e := @twoCounterInstrEquiv ℕ)).comp
    (Primrec.sumInl.comp (Primrec.pair (Primrec.const r) Primrec.id))).of_eq fun _ ↦ rfl

private theorem primrec₂_twoCounterInstr_jzdec (r : CounterId) :
    Primrec₂ (fun q₁ q₂ : ℕ ↦ TwoCounterInstr.jzdec r q₁ q₂) :=
  Primrec₂.mk <| ((Primrec.of_equiv_symm (e := @twoCounterInstrEquiv ℕ)).comp <|
    Primrec.sumInr.comp <| Primrec.sumInl.comp <|
      Primrec.pair (Primrec.const r) Primrec.id).of_eq fun _ ↦ rfl

private theorem primrec_twoCounterInstr_shift :
    Primrec₂ (fun (s : ℕ) (i : TwoCounterInstr ℕ) ↦ i.map (· + s)) := by
  have h1 : Primrec₂ (fun (p : ℕ × TwoCounterInstr ℕ) (x : CounterId × ℕ) ↦
      TwoCounterInstr.inc x.1 (x.2 + p.1)) := by
    refine Primrec₂.mk ?_
    have h := Primrec.of_equiv_symm (e := @twoCounterInstrEquiv ℕ)
    refine (h.comp (Primrec.sumInl.comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp Primrec.fst))))).of_eq fun _ ↦ rfl
  have h2 : Primrec₂ (fun (p : ℕ × TwoCounterInstr ℕ) (x : CounterId × ℕ × ℕ) ↦
      TwoCounterInstr.jzdec x.1 (x.2.1 + p.1) (x.2.2 + p.1)) := by
    refine Primrec₂.mk ?_
    have h := Primrec.of_equiv_symm (e := @twoCounterInstrEquiv ℕ)
    refine (h.comp (Primrec.sumInr.comp (Primrec.sumInl.comp
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.pair
          (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.fst.comp Primrec.fst))
          (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.fst.comp Primrec.fst))))))).of_eq fun _ ↦ rfl
  have h3 : Primrec₂ (fun (_ : ℕ × TwoCounterInstr ℕ) (x : Bool) ↦
      (TwoCounterInstr.halt x : TwoCounterInstr ℕ)) := by
    refine Primrec₂.mk ?_
    have h := Primrec.of_equiv_symm (e := @twoCounterInstrEquiv ℕ)
    exact (h.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.snd))).of_eq fun _ ↦ rfl
  have hall := Primrec.sumCasesOn ((Primrec.of_equiv (e := @twoCounterInstrEquiv ℕ)).comp
      (Primrec.snd : Primrec fun p : ℕ × TwoCounterInstr ℕ ↦ p.2)) h1
    (Primrec.sumCasesOn (Primrec.snd : Primrec fun q :
        (ℕ × TwoCounterInstr ℕ) × ((CounterId × ℕ × ℕ) ⊕ Bool) ↦ q.2)
      (h2.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (h3.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂
  refine Primrec₂.mk (hall.of_eq fun ⟨s, i⟩ ↦ ?_)
  cases i <;> rfl

private theorem primrec_mul2Block : Primrec mul2Block := by
  have hbase : Primrec (fun k : ℕ ↦ 1 + 5 * k) :=
    Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.const 5) Primrec.id)
  have hi0 : Primrec (fun k : ℕ ↦ TwoCounterInstr.jzdec .one (1 + 5 * k + 1) (1 + 5 * k + 2)) :=
    (primrec₂_twoCounterInstr_jzdec .one).comp
      (Primrec.nat_add.comp hbase (Primrec.const 1))
      (Primrec.nat_add.comp hbase (Primrec.const 2))
  have hi1 : Primrec (fun k : ℕ ↦ TwoCounterInstr.jzdec .two (1 + 5 * k + 5) (1 + 5 * k + 4)) :=
    (primrec₂_twoCounterInstr_jzdec .two).comp
      (Primrec.nat_add.comp hbase (Primrec.const 5))
      (Primrec.nat_add.comp hbase (Primrec.const 4))
  have hi2 : Primrec (fun k : ℕ ↦ TwoCounterInstr.inc .two (1 + 5 * k + 3)) :=
    (primrec_twoCounterInstr_inc .two).comp (Primrec.nat_add.comp hbase (Primrec.const 3))
  have hi3 : Primrec (fun k : ℕ ↦ TwoCounterInstr.inc .two (1 + 5 * k)) :=
    (primrec_twoCounterInstr_inc .two).comp hbase
  have hi4 : Primrec (fun k : ℕ ↦ TwoCounterInstr.inc .one (1 + 5 * k + 1)) :=
    (primrec_twoCounterInstr_inc .one).comp (Primrec.nat_add.comp hbase (Primrec.const 1))
  exact Primrec.list_cons.comp hi0 <| Primrec.list_cons.comp hi1 <| Primrec.list_cons.comp hi2 <|
    Primrec.list_cons.comp hi3 <| Primrec.list_cons.comp hi4 (Primrec.const [])

/-- `prependPow2` is binary primitive recursive on `ℕ × FinTwoCounterMachine`. -/
theorem primrec₂_prependPow2 : Primrec₂ prependPow2 := by
  refine Primrec₂.mk ?_
  refine primrec_mkFinTwoCounterMachine ?_
    (fun p : ℕ × FinTwoCounterMachine ↦ prependPow2Raw_valid p.1 p.2)
  have hraw : Primrec (fun p : ℕ × FinTwoCounterMachine ↦ p.2.rawTuple) :=
    primrec_finTwoCounterMachine_rawTuple.comp Primrec.snd
  have hoff : Primrec (fun p : ℕ × FinTwoCounterMachine ↦ 2 + 5 * p.1) :=
    Primrec.nat_add.comp (Primrec.const 2)
      (Primrec.nat_mul.comp (Primrec.const 5) Primrec.fst)
  have hnum : Primrec (fun p : ℕ × FinTwoCounterMachine ↦ 2 + 5 * p.1 + p.2.numStates) :=
    (Primrec.nat_add.comp hoff (Primrec.fst.comp hraw)).of_eq fun _ ↦ rfl
  have hpref : Primrec (fun p : ℕ × FinTwoCounterMachine ↦ pow2Prefix p.1) :=
    Primrec.list_append.comp (Primrec.const [TwoCounterInstr.inc .one 1])
      (Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst)
        (primrec_mul2Block.comp Primrec.snd).to₂)
  have hjmp_tgt : Primrec (fun p : ℕ × FinTwoCounterMachine ↦
      2 + 5 * p.1 + p.2.machine.init.1) :=
    (Primrec.nat_add.comp hoff (Primrec.fst.comp (Primrec.snd.comp hraw))).of_eq fun _ ↦ rfl
  have hjmp : Primrec (fun p : ℕ × FinTwoCounterMachine ↦
      [TwoCounterInstr.jzdec .two (2 + 5 * p.1 + p.2.machine.init.1)
        (2 + 5 * p.1 + p.2.machine.init.1)]) :=
    Primrec.list_cons.comp ((primrec₂_twoCounterInstr_jzdec .two).comp hjmp_tgt hjmp_tgt)
      (Primrec.const [])
  have htail : Primrec (fun p : ℕ × FinTwoCounterMachine ↦
      p.2.rawTuple.2.2.map (TwoCounterInstr.map (· + (2 + 5 * p.1)))) :=
    Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp hraw))
      (primrec_twoCounterInstr_shift.comp (hoff.comp Primrec.fst) Primrec.snd).to₂
  have hinstrs : Primrec (fun p : ℕ × FinTwoCounterMachine ↦ (prependPow2Raw p.1 p.2).2.2) :=
    Primrec.list_append.comp (Primrec.list_append.comp hpref hjmp) htail
  exact (Primrec.pair hnum (Primrec.pair (Primrec.const 0) hinstrs)).of_eq fun _ ↦ rfl

/-! ### Correctness of `prependPow2` -/

section PrependSim

open TwoCounterMachine

private theorem prependPow2_instr_map {e : ℕ} {M : FinTwoCounterMachine}
    {idx : Fin ((prependPow2 e M).numStates + 1)} {expected : TwoCounterInstr ℕ}
    (h : (prependPow2Raw e M).2.2[idx.1]? = some expected) :
    ((prependPow2 e M).machine.instr idx).map Fin.val = expected := by
  have hm :=
    finMachineEquivSubtype_symm_instr_map ⟨prependPow2Raw e M, prependPow2Raw_valid e M⟩ idx
  change (prependPow2Raw e M).2.2[idx.1]? =
      some (((prependPow2 e M).machine.instr idx).map Fin.val) at hm
  rw [h, Option.some.injEq] at hm
  exact hm.symm

private theorem map_fin_val_eq_inc {n : ℕ} {i : TwoCounterInstr (Fin n)} {r : CounterId} {q : ℕ}
    (h : i.map Fin.val = .inc r q) (hq : q < n) : i = .inc r ⟨q, hq⟩ := by
  cases i <;> simp only [TwoCounterInstr.map_inc, TwoCounterInstr.map_jzdec,
    TwoCounterInstr.map_halt, reduceCtorEq, TwoCounterInstr.inc.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

private theorem map_fin_val_eq_jzdec {n : ℕ} {i : TwoCounterInstr (Fin n)} {r : CounterId}
    {q₁ q₂ : ℕ} (h : i.map Fin.val = .jzdec r q₁ q₂) (hq₁ : q₁ < n) (hq₂ : q₂ < n) :
    i = .jzdec r ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ := by
  cases i <;> simp only [TwoCounterInstr.map_inc, TwoCounterInstr.map_jzdec,
    TwoCounterInstr.map_halt, reduceCtorEq, TwoCounterInstr.jzdec.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

private theorem prependPow2_numStates (e : ℕ) (M : FinTwoCounterMachine) :
    (prependPow2 e M).numStates = 2 + 5 * e + M.numStates :=
  finMachineEquivSubtype_symm_numStates ⟨prependPow2Raw e M, prependPow2Raw_valid e M⟩

private theorem prependPow2_init_val (e : ℕ) (M : FinTwoCounterMachine) :
    (prependPow2 e M).machine.init.1 = 0 :=
  finMachineEquivSubtype_symm_init_val ⟨prependPow2Raw e M, prependPow2Raw_valid e M⟩

private theorem prependPow2_block_get {e k t : ℕ} (M : FinTwoCounterMachine)
    (hk : k < e) (ht : t < 5) :
    (prependPow2Raw e M).2.2[1 + 5 * k + t]? = (mul2Block k)[t]? := by
  dsimp only [prependPow2Raw]
  rw [List.append_assoc, List.getElem?_append_left (by rw [pow2Prefix_length]; omega)]
  exact pow2Prefix_getElem?_block hk ht

private theorem runSteps_prependPow2_block_phaseA {e k : ℕ} (M : FinTwoCounterMachine)
    (hk : k < e) (a b : ℕ) :
    let P := prependPow2 e M
    have h0 : 1 + 5 * k < P.numStates + 1 := by rw [prependPow2_numStates]; omega
    have h1 : 1 + 5 * k + 1 < P.numStates + 1 := by rw [prependPow2_numStates]; omega
    P.machine.runSteps (3 * a + 1) (.running ⟨1 + 5 * k, h0⟩ a b) =
      .running ⟨1 + 5 * k + 1, h1⟩ 0 (b + 2 * a) := by
  intro P h0 h1
  have h2 : 1 + 5 * k + 2 < P.numStates + 1 := by rw [prependPow2_numStates]; omega
  have h3 : 1 + 5 * k + 3 < P.numStates + 1 := by rw [prependPow2_numStates]; omega
  have hi0 : P.machine.instr ⟨1 + 5 * k, h0⟩ =
      .jzdec .one ⟨1 + 5 * k + 1, h1⟩ ⟨1 + 5 * k + 2, h2⟩ :=
    map_fin_val_eq_jzdec (prependPow2_instr_map (prependPow2_block_get M hk (t := 0) (by decide)))
      h1 h2
  have hi2 : P.machine.instr ⟨1 + 5 * k + 2, h2⟩ = .inc .two ⟨1 + 5 * k + 3, h3⟩ :=
    map_fin_val_eq_inc (prependPow2_instr_map (prependPow2_block_get M hk (t := 2) (by decide))) h3
  have hi3 : P.machine.instr ⟨1 + 5 * k + 3, h3⟩ = .inc .two ⟨1 + 5 * k, h0⟩ :=
    map_fin_val_eq_inc (prependPow2_instr_map (prependPow2_block_get M hk (t := 3) (by decide))) h0
  induction a generalizing b with
  | zero =>
      simpa [Nat.mul_zero, Nat.zero_add, Nat.add_zero] using
        runSteps_one_of_step (stepState_running_jzdec_one_zero P.machine hi0 b)
  | succ a ih =>
      have hs1 := stepState_running_jzdec_one_succ P.machine hi0 a b
      have hs2 := stepState_running_inc_two P.machine hi2 a b
      have hs3 := stepState_running_inc_two P.machine hi3 a (b + 1)
      rw [show 3 * (a + 1) + 1 = 1 + (1 + (1 + (3 * a + 1))) by omega,
        runSteps_add, runSteps_one_of_step hs1,
        runSteps_add, runSteps_one_of_step hs2,
        runSteps_add, runSteps_one_of_step hs3, ih (b + 2)]
      congr 1; omega

private theorem runSteps_prependPow2_block_phaseB {e k : ℕ} (M : FinTwoCounterMachine)
    (hk : k < e) (a b : ℕ) :
    let P := prependPow2 e M
    have h1 : 1 + 5 * k + 1 < P.numStates + 1 := by rw [prependPow2_numStates]; omega
    have h5 : 1 + 5 * (k + 1) < P.numStates + 1 := by rw [prependPow2_numStates]; omega
    P.machine.runSteps (2 * b + 1) (.running ⟨1 + 5 * k + 1, h1⟩ a b) =
      .running ⟨1 + 5 * (k + 1), h5⟩ (a + b) 0 := by
  intro P h1 h5
  have h4 : 1 + 5 * k + 4 < P.numStates + 1 := by rw [prependPow2_numStates]; omega
  have hi1 : P.machine.instr ⟨1 + 5 * k + 1, h1⟩ =
      .jzdec .two ⟨1 + 5 * (k + 1), h5⟩ ⟨1 + 5 * k + 4, h4⟩ :=
    map_fin_val_eq_jzdec (prependPow2_instr_map (prependPow2_block_get M hk (t := 1) (by decide)))
      h5 h4
  have hi4 : P.machine.instr ⟨1 + 5 * k + 4, h4⟩ = .inc .one ⟨1 + 5 * k + 1, h1⟩ :=
    map_fin_val_eq_inc (prependPow2_instr_map (prependPow2_block_get M hk (t := 4) (by decide))) h1
  induction b generalizing a with
  | zero =>
      simpa [Nat.mul_zero, Nat.zero_add, Nat.add_zero] using
        runSteps_one_of_step (stepState_running_jzdec_two_zero P.machine hi1 a)
  | succ b ih =>
      have hs1 := stepState_running_jzdec_two_succ P.machine hi1 a b
      have hs2 := stepState_running_inc_one P.machine hi4 a b
      rw [show 2 * (b + 1) + 1 = 1 + (1 + (2 * b + 1)) by omega,
        runSteps_add, runSteps_one_of_step hs1,
        runSteps_add, runSteps_one_of_step hs2, ih (a + 1)]
      congr 1; omega

private theorem runSteps_prependPow2_prefix (e : ℕ) (M : FinTwoCounterMachine) :
    let P := prependPow2 e M
    have hentry : 2 + 5 * e + M.machine.init.1 < P.numStates + 1 := by
      rw [prependPow2_numStates]; have := M.machine.init.2; omega
    ∃ T : ℕ, P.machine.runSteps T (.running P.machine.init 0 0) =
      .running ⟨2 + 5 * e + M.machine.init.1, hentry⟩ (2 ^ e) 0 := by
  intro P hentry
  have h0 : (0 : ℕ) < P.numStates + 1 := by rw [prependPow2_numStates]; omega
  have h1 : (1 : ℕ) < P.numStates + 1 := by rw [prependPow2_numStates]; omega
  have hinit_eq : P.machine.init = ⟨0, h0⟩ := Fin.ext (prependPow2_init_val e M)
  have hget0 : (prependPow2Raw e M).2.2[0]? = some (.inc .one 1) := by
    dsimp only [prependPow2Raw, pow2Prefix]
    rfl
  have hi0 : P.machine.instr ⟨0, h0⟩ = .inc .one ⟨1, h1⟩ :=
    map_fin_val_eq_inc (prependPow2_instr_map hget0) h1
  have hstages : ∀ k : ℕ, (hk : k ≤ e) →
      ∃ Tk : ℕ, P.machine.runSteps Tk (.running ⟨1, h1⟩ 1 0) =
        .running ⟨1 + 5 * k, by rw [prependPow2_numStates]; omega⟩ (2 ^ k) 0 := by
    intro k
    induction k with
    | zero => intro _; exact ⟨0, by rw [runSteps_zero]; rfl⟩
    | succ k ih =>
        intro hk
        obtain ⟨Tk, hTk⟩ := ih (Nat.le_of_succ_le hk)
        have hstepA := runSteps_prependPow2_block_phaseA M hk (2 ^ k) 0
        have hstepB := runSteps_prependPow2_block_phaseB M hk 0 (2 * 2 ^ k)
        refine ⟨Tk + ((3 * 2 ^ k + 1) + (2 * (2 * 2 ^ k) + 1)), ?_⟩
        rw [runSteps_add, hTk, runSteps_add, hstepA, Nat.zero_add, hstepB, Nat.zero_add,
          Nat.pow_succ']
  obtain ⟨Te, hTe⟩ := hstages e (le_refl e)
  have htramp_lt : 1 + 5 * e < P.numStates + 1 := by rw [prependPow2_numStates]; omega
  have hget_tramp : (prependPow2Raw e M).2.2[1 + 5 * e]? =
      some (.jzdec .two (2 + 5 * e + M.machine.init.1) (2 + 5 * e + M.machine.init.1)) := by
    dsimp only [prependPow2Raw]
    rw [List.append_assoc, List.getElem?_append_right (by rw [pow2Prefix_length]),
      pow2Prefix_length, Nat.sub_self]
    rfl
  have hi_tramp : P.machine.instr ⟨1 + 5 * e, htramp_lt⟩ =
      .jzdec .two ⟨2 + 5 * e + M.machine.init.1, hentry⟩
        ⟨2 + 5 * e + M.machine.init.1, hentry⟩ :=
    map_fin_val_eq_jzdec (prependPow2_instr_map hget_tramp) hentry hentry
  refine ⟨1 + (Te + 1), ?_⟩
  rw [hinit_eq, runSteps_add, runSteps_one_of_step (stepState_running_inc_one _ hi0 0 0),
    runSteps_add, hTe,
    runSteps_one_of_step (stepState_running_jzdec_two_zero _ hi_tramp (2 ^ e))]

private theorem runSteps_prependPow2_tail (e : ℕ) (M : FinTwoCounterMachine) (k : ℕ)
    (s : MachineState (Fin (M.numStates + 1))) :
    let P := prependPow2 e M
    let shift : Fin (M.numStates + 1) → Fin (P.numStates + 1) :=
      fun j ↦ ⟨2 + 5 * e + j.1, by rw [prependPow2_numStates]; omega⟩
    P.machine.runSteps k (s.map shift) = (M.machine.runSteps k s).map shift := by
  intro P shift
  refine runSteps_of_instr_map (fun j ↦ ?_) k s
  have hget : (prependPow2Raw e M).2.2[2 + 5 * e + j.1]? =
      some ((M.machine.instr j).map fun x : Fin (M.numStates + 1) ↦ x.1 + (2 + 5 * e)) := by
    dsimp only [prependPow2Raw]
    have hlen : (pow2Prefix e ++
        [TwoCounterInstr.jzdec .two (2 + 5 * e + M.machine.init.1)
          (2 + 5 * e + M.machine.init.1)]).length = 2 + 5 * e := by
      rw [List.length_append, pow2Prefix_length, List.length_singleton]
      omega
    have hlist : M.rawTuple.2.2 =
        List.ofFn fun i : Fin (M.numStates + 1) ↦ (M.machine.instr i).map Fin.val :=
      congrArg (fun p ↦ p.2.2) (FinTwoCounterMachine.rawTuple_def M)
    rw [List.getElem?_append_right (by omega), hlen, show 2 + 5 * e + j.1 - (2 + 5 * e) = j.1 by
      omega, List.getElem?_map, hlist,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt),
      List.getElem_ofFn, Option.map_some, TwoCounterInstr.map_comp]
    rfl
  have hval : ((P.machine.instr (shift j)).map Fin.val) =
      (((M.machine.instr j).map shift).map Fin.val) := by
    rw [prependPow2_instr_map hget, TwoCounterInstr.map_comp]
    congr 1
    funext x
    simp [shift, Nat.add_comm]
  exact TwoCounterInstr.map_injective Fin.val_injective hval

end PrependSim

/-- `prependPow2 e M` halts on `0` with output `b` if and only if `M` halts on `2^e` with `b`. -/
theorem prependPow2_haltsWith_iff (e : ℕ) (M : FinTwoCounterMachine) (b : Bool) :
    (prependPow2 e M).machine.HaltsWith 0 b ↔ M.machine.HaltsWith (2 ^ e) b := by
  rw [TwoCounterMachine.haltsWith_iff_exists_runSteps_halted,
    TwoCounterMachine.haltsWith_iff_exists_runSteps_halted]
  obtain ⟨T, hT⟩ := runSteps_prependPow2_prefix e M
  let P := prependPow2 e M
  let shift : Fin (M.numStates + 1) → Fin (P.numStates + 1) :=
    fun j ↦ ⟨2 + 5 * e + j.1, by rw [prependPow2_numStates]; omega⟩
  have hT' : P.machine.runSteps T (.running P.machine.init 0 0) =
      (TwoCounterMachine.MachineState.running M.machine.init (2 ^ e) 0).map shift := by
    simpa [P, shift, TwoCounterMachine.MachineState.map] using hT
  constructor
  · rintro ⟨K, hK⟩
    have hle : T ≤ K := by
      by_contra hlt
      have hbad := (TwoCounterMachine.runSteps_eq_halted_of_le P.machine hK
        (Nat.le_of_lt (Nat.lt_of_not_ge hlt))).symm.trans hT'
      cases hbad
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [TwoCounterMachine.runSteps_add, hT', runSteps_prependPow2_tail,
      TwoCounterMachine.MachineState.map_eq_halted_iff] at hK
    exact ⟨k, hK⟩
  · rintro ⟨k, hk⟩
    refine ⟨T + k, ?_⟩
    rw [TwoCounterMachine.runSteps_add, hT', runSteps_prependPow2_tail, hk,
      TwoCounterMachine.MachineState.map_halted]

end Papers.arxiv_2411_15979
