module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Lewis, Paolo Zuliani, Sadegh
   Soudjani, "Automated Verification of Silq Quantum Programs using SMT Solvers",
   arXiv:2406.03119, https://arxiv.org/abs/2406.03119, DOI:
   https://doi.org/10.1109/QSW62656.2024.00027. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import Papers.arxiv_2406_03119.SMTEncoding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case Study 1: GHZ State Generation (`main.tex:664-712`)

This module formalizes Section 6.1 and Figure 6 of Marco Lewis, Paolo Zuliani, and Sadegh
Soudjani, *Automated Verification of Silq Quantum Programs using SMT Solvers*
(`arXiv:2406.03119`):
- The `n`-qubit GHZ state `(1 / √2)(|0⟩^{⊗n} + |1⟩^{⊗n})` (`main.tex:665-669`), its unit
  norm, Born measurement probabilities (`1/2`, `1/2`, `0`), and identification with
  `Cslib.Quantum.bell` when `n = 2` (`main.tex:670`).
- Formalization-note counterexample proving that under the literal strict `>` wording of
  `whp(0.5)` (`main.tex:528`), NO outcome of `ghzState n` satisfies `whp(0.5)`.
- The `(n + 1)`-qubit GHZ QRAM program model matching Figure 6(a) (`main.tex:678-691`)
  using `Cslib.Quantum.place` + `Cslib.Quantum.Gate.hadamard` on ancilla `x` and
  quantum-controlled multi-target `X^{⊗n}` on `y`.
- Full end-to-end verification of `ghzQRAMProgram n` against `ghzSpec n` (`whp(0.5)`,
  `ret = 0 ∨ ret = 2ⁿ - 1`), specialized to `n = 2` (`ret = 0 ∨ ret = 3`, Figure 6(b)).
- Concrete `Cslib.Logic.RealArithmetic.Formula` (`QF_NRA`) SMT encoding of the 2-qubit GHZ
  verification obligation, proving `prog ∧ pre ∧ ¬post` is UNSAT and `prog ∧ pre` is SAT.

## Main definitions

* `Papers.arxiv_2406_03119.ghzState`: the `n`-qubit GHZ state vector in `Qubits n`.
* `Papers.arxiv_2406_03119.ghzQRAMProgram`: executable `(n + 1)`-qubit GHZ QRAM program
  model corresponding to Figure 6(a).
* `Papers.arxiv_2406_03119.ghzSpec`: `SilSpeq` specification `ghz[whp(0.5)]` (Figure 6(b)).
* `Papers.arxiv_2406_03119.ghz2ProgFormula`, `Papers.arxiv_2406_03119.ghz2PostFormula`:
  concrete `Cslib.Logic.RealArithmetic.Formula` (`QF_NRA`) obligations for 2-qubit GHZ.

## Main results

* `Papers.arxiv_2406_03119.norm_ghzState`, `Papers.arxiv_2406_03119.ghzState_two_eq_bell`:
  normalization and Bell-state identification of `ghzState`.
* `Papers.arxiv_2406_03119.not_satisfiesStrict_whp_half_ghz`: formalization-note
  counterexample showing strict `>` refutes `ghz[whp(0.5)]`.
* `Papers.arxiv_2406_03119.ghzQRAMProgram_verified`,
  `Papers.arxiv_2406_03119.ghz2QRAMProgram_verified`: full QRAM/SilSpeq verification for
  all `n` and `n = 2`.
* `Papers.arxiv_2406_03119.ghz2_qfnra_verified`: `QF_NRA` UNSAT/SAT verification of 2-qubit
  GHZ.
-/

public section

namespace Papers.arxiv_2406_03119

open Cslib.Quantum Cslib.BitString Cslib.Logic.RealArithmetic Matrix Finset

/-! ### The `n`-Qubit GHZ State (`main.tex:665-670`) -/

private theorem zero_ne_one_bitString {n : ℕ} (hn : 1 ≤ n) :
    (0 : Fin n → Bool) ≠ (1 : Fin n → Bool) := by
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  change false = true at h0
  exact Bool.false_ne_true h0

/-- The unsigned value of `1ⁿ` (`(1 : Fin n → Bool)`) under `Cslib.BitString.equivFin n` is
`2ⁿ - 1`. -/
theorem val_equivFin_one (n : ℕ) :
    (Cslib.BitString.equivFin n (1 : Fin n → Bool) : ℕ) = 2 ^ n - 1 := by
  induction n with
  | zero =>
    have h := (Cslib.BitString.equivFin 0 (1 : Fin 0 → Bool)).isLt
    omega
  | succ k ih =>
    rw [Cslib.BitString.val_equivFin_succ]
    have hinit : Fin.init (1 : Fin (k + 1) → Bool) = (1 : Fin k → Bool) := rfl
    have hlast : (1 : Fin (k + 1) → Bool) (Fin.last k) = true := rfl
    rw [hinit, hlast, ih]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp only [Bool.toNat_true, one_mul, pow_succ]
    omega

/-- **Section 6.1 (`main.tex:667`):**
The `n`-qubit GHZ state `(1 / √2) (|0⟩^{⊗n} + |1⟩^{⊗n})` in `Cslib.Quantum.Qubits n`. -/
noncomputable def ghzState (n : ℕ) : Qubits n :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (0 : Fin n → Bool) + ket (1 : Fin n → Bool))

theorem ghzState_apply (n : ℕ) (b : Fin n → Bool) :
    (ghzState n).ofLp b =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((if b = 0 then 1 else 0) + (if b = 1 then 1 else 0)) := by
  simp only [ghzState, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, ket_apply]

/-- Squared modulus of an amplitude of `ghzState n` (`n ≥ 1`): `1/2` on `0ⁿ` and `1ⁿ`,
and `0` elsewhere. -/
theorem norm_sq_ghzState_apply {n : ℕ} (hn : 1 ≤ n) (b : Fin n → Bool) :
    ‖(ghzState n).ofLp b‖ ^ 2 =
      if b = 0 ∨ b = 1 then (1 / 2 : ℝ) else 0 := by
  have hne : (0 : Fin n → Bool) ≠ (1 : Fin n → Bool) := zero_ne_one_bitString hn
  rw [ghzState_apply]
  by_cases h0 : b = 0
  · subst h0
    simp [hne]
  · by_cases h1 : b = 1
    · subst h1
      simp [hne.symm]
    · simp [h0, h1]

/-- The `n`-qubit GHZ state is a unit vector for all `n ≥ 1`. -/
theorem norm_ghzState {n : ℕ} (hn : 1 ≤ n) : ‖ghzState n‖ = 1 := by
  have hne : (0 : Fin n → Bool) ≠ (1 : Fin n → Bool) := zero_ne_one_bitString hn
  have hsq : ‖ghzState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ b : Fin n → Bool,
        ‖(ghzState n).ofLp b‖ ^ 2 =
          (if b = 0 then (1 / 2 : ℝ) else 0) + (if b = 1 then (1 / 2 : ℝ) else 0) := by
      intro b
      rw [norm_sq_ghzState_apply hn b]
      by_cases h0 : b = 0
      · subst h0; simp [hne]
      · by_cases h1 : b = 1
        · subst h1; simp [hne.symm]
        · simp [h0, h1]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  nlinarith [norm_nonneg (ghzState n)]

/-- Born measurement probability of `0ⁿ` in `ghzState n` (`n ≥ 1`) is `1 / 2`. -/
theorem measureProb_ghzState_zero {n : ℕ} (hn : 1 ≤ n) :
    measureProb (ghzState n) {(0 : Fin n → Bool)} = 1 / 2 := by
  simp [measureProb, norm_sq_ghzState_apply hn]

/-- Born measurement probability of `1ⁿ` in `ghzState n` (`n ≥ 1`) is `1 / 2`. -/
theorem measureProb_ghzState_one {n : ℕ} (hn : 1 ≤ n) :
    measureProb (ghzState n) {(1 : Fin n → Bool)} = 1 / 2 := by
  simp [measureProb, norm_sq_ghzState_apply hn]

/-- Born measurement probability of any basis string other than `0ⁿ` and `1ⁿ` is `0`. -/
theorem measureProb_ghzState_other {n : ℕ} (hn : 1 ≤ n) {b : Fin n → Bool}
    (h0 : b ≠ 0) (h1 : b ≠ 1) :
    measureProb (ghzState n) {b} = 0 := by
  simp [measureProb, norm_sq_ghzState_apply hn, h0, h1]

/-- **Section 6.1 (`main.tex:670`):**
The 2-qubit GHZ state coincides amplitude-by-amplitude with `Cslib.Quantum.bell`. -/
theorem ghzState_two_eq_bell (b : Fin 2 → Bool) :
    (ghzState 2).ofLp b = bell.ofLp (b 0, b 1) := by
  rw [ghzState_apply, bell_apply]
  have h0 : (b = 0) ↔ (b 0 = false ∧ b 1 = false) := by
    simp [funext_iff, Fin.forall_fin_two, Bool.zero_eq_false]
  have h1 : (b = 1) ↔ (b 0 = true ∧ b 1 = true) := by
    simp [funext_iff, Fin.forall_fin_two, Bool.one_eq_true]
  rw [if_congr h0 rfl rfl, if_congr h1 rfl rfl]
  cases b 0 <;> cases b 1 <;> simp

/-- **Formalization note counterexample (`main.tex:528, 671, 699`):**
Under the literal strict inequality `>` for `whp(0.5)`, NO measurement outcome of `ghzState n`
(`n ≥ 1`) is admissible, because every basis state has probability `1/2` or `0`. -/
theorem not_satisfiesStrict_whp_half_ghz {n : ℕ} (hn : 1 ≤ n) (b : Fin n → Bool) :
    ¬ (MeasFlag.whp (1 / 2)).SatisfiesStrict (ghzState n) b := by
  rw [MeasFlag.satisfiesStrict_whp_iff, norm_sq_ghzState_apply hn]
  split_ifs <;> norm_num

/-! ### The `(n + 1)`-Qubit GHZ QRAM Program Model (Figure 6, `main.tex:673-712`) -/

/-- Wire embedding selecting qubit `0` (ancilla `x`) out of `n + 1` qubits. -/
def wireZeroEmb (n : ℕ) : Fin 1 ↪ Fin (n + 1) :=
  ⟨fun _ => 0, fun i j _ => Subsingleton.elim i j⟩

/-- Hadamard gate applied to qubit `0` (`x := H(x)`) via `Cslib.Quantum.place`. -/
noncomputable def hadamardOnZero (n : ℕ) : unitaryGroup (Fin (n + 1) → Bool) ℂ :=
  place (wireZeroEmb n) Gate.hadamard

/-- Involution flipping qubits `1, …, n` (`y[0], …, y[n-1]`) while fixing qubit `0` (`x`). -/
def flipTailFun (n : ℕ) (b : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  fun i => if i = 0 then b 0 else !b i

theorem flipTailFun_involutive (n : ℕ) : Function.Involutive (flipTailFun n) := by
  intro b
  ext i
  by_cases hi : i = 0 <;> simp [flipTailFun, hi]

/-- Unitary gate `I₁ ⊗ X^{⊗n}` flipping the `y` register while leaving ancilla `x` fixed. -/
noncomputable def flipTailGate (n : ℕ) : unitaryGroup (Fin (n + 1) → Bool) ℂ :=
  Gate.ofInvolutive (flipTailFun n) (flipTailFun_involutive n)

/-- `flipTailGate n` preserves the quantum control predicate `b ↦ b 0` (`if x { ... }`). -/
theorem preservesPred_flipTailGate (n : ℕ) :
    PreservesPred (fun b : Fin (n + 1) → Bool => b 0)
      (flipTailGate n : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) := by
  rw [preservesPred_iff]
  intro y x hne
  unfold flipTailGate Gate.ofInvolutive
  rw [Gate.ofPerm_apply]
  have hyx : y ≠ flipTailFun n x := by
    intro heq
    apply hne
    have h0 := congrFun heq 0
    simpa [flipTailFun] using h0
  simp [hyx]

/-- Applying `hadamardOnZero n` to `|0^{n+1}⟩` prepares
`(1 / √2) (|0, 0ⁿ⟩ + |1, 0ⁿ⟩)`. -/
theorem eval_hadamardOnZero_zero (n : ℕ) (y : Fin (n + 1) → Bool) :
    (unitaryEquiv (hadamardOnZero n) (ket (0 : Fin (n + 1) → Bool))).ofLp y =
      if ∀ i : Fin n, y i.succ = false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  have hket : (unitaryEquiv (hadamardOnZero n) (ket (0 : Fin (n + 1) → Bool))).ofLp y =
      (place (wireZeroEmb n) Gate.hadamard : Matrix _ _ ℂ) y (0 : Fin (n + 1) → Bool) := by
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    have hsum : (∑ x : Fin (n + 1) → Bool,
        (hadamardOnZero n : Matrix _ _ ℂ) y x * (ket (0 : Fin (n + 1) → Bool)).ofLp x) =
        ∑ x : Fin (n + 1) → Bool,
          if x = 0 then (hadamardOnZero n : Matrix _ _ ℂ) y x else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ket_apply]
      split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq']
    simp [hadamardOnZero]
  rw [hket, place_apply]
  have hcond : (∀ j : Fin (n + 1), (¬ ∃ i : Fin 1, wireZeroEmb n i = j) →
      y j = (0 : Fin (n + 1) → Bool) j) ↔ ∀ i : Fin n, y i.succ = false := by
    constructor
    · intro h i
      exact h i.succ (by rintro ⟨k, hk⟩; exact Fin.succ_ne_zero i hk.symm)
    · intro h j
      refine Fin.cases ?_ (fun i _ => h i) j
      intro hj
      exfalso
      exact hj ⟨0, rfl⟩
  rw [if_congr hcond rfl rfl]
  split_ifs
  · rw [Gate.hadamard_apply]
    simp [wireZeroEmb, Bool.zero_eq_false]
  · rfl

/-- Applying `x`-controlled `flipTailGate n` after `hadamardOnZero n` produces the exact
`(n + 1)`-qubit GHZ state `ghzState (n + 1)` (`main.tex:678-687`). -/
theorem ghz_circuit_eq_ghzState (n : ℕ) :
    unitaryEquiv
      (controlledUnitary (fun b : Fin (n + 1) → Bool => b 0) (flipTailGate n)
        (preservesPred_flipTailGate n))
      (unitaryEquiv (hadamardOnZero n) (ket (0 : Fin (n + 1) → Bool))) =
      ghzState (n + 1) := by
  ext y
  rw [controlledUnitary_eval_apply, ghzState_apply]
  by_cases hy0 : y 0 = true
  · simp only [hy0, ↓reduceIte]
    have hmul : ((flipTailGate n : Matrix _ _ ℂ) *ᵥ
        (unitaryEquiv (hadamardOnZero n) (ket (0 : Fin (n + 1) → Bool))).ofLp) y =
        (unitaryEquiv (hadamardOnZero n)
          (ket (0 : Fin (n + 1) → Bool))).ofLp (flipTailFun n y) := by
      rw [Matrix.mulVec, dotProduct]
      have hsum : (∑ x : Fin (n + 1) → Bool,
          (flipTailGate n : Matrix _ _ ℂ) y x *
            (unitaryEquiv (hadamardOnZero n) (ket (0 : Fin (n + 1) → Bool))).ofLp x) =
          ∑ x : Fin (n + 1) → Bool,
            if x = flipTailFun n y then
              (unitaryEquiv (hadamardOnZero n) (ket (0 : Fin (n + 1) → Bool))).ofLp x
            else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hperm : (flipTailGate n : Matrix _ _ ℂ) y x =
            if y = flipTailFun n x then 1 else 0 :=
          Gate.ofPerm_apply _ y x
        have heq : (y = flipTailFun n x) ↔ (x = flipTailFun n y) := by
          constructor
          · intro h; rw [h, flipTailFun_involutive n]
          · intro h; rw [h, flipTailFun_involutive n]
        rw [hperm, if_congr heq rfl rfl]
        split_ifs <;> simp
      rw [hsum, Finset.sum_ite_eq']
      simp
    rw [hmul, eval_hadamardOnZero_zero]
    have hnotF : y ≠ 0 := by
      intro h; rw [h] at hy0; exact Bool.false_ne_true hy0
    have hcond : (∀ i : Fin n, flipTailFun n y i.succ = false) ↔ y = 1 := by
      constructor
      · intro h
        ext j
        refine Fin.cases ?_ (fun i => ?_) j
        · exact hy0
        · have hi := h i
          simp only [flipTailFun, Fin.succ_ne_zero, ↓reduceIte, Bool.not_eq_false'] at hi
          exact hi
      · intro h i
        rw [h]
        simp [flipTailFun, Fin.succ_ne_zero, Bool.one_eq_true]
    rw [if_congr hcond rfl rfl]
    simp only [hnotF, ↓reduceIte, zero_add]
    split_ifs <;> simp
  · have hy0f : y 0 = false := Bool.eq_false_iff.mpr hy0
    simp only [hy0f, Bool.false_eq_true, ↓reduceIte, eval_hadamardOnZero_zero]
    have hnotT : y ≠ 1 := by
      intro h; rw [h] at hy0f; exact Bool.false_ne_true hy0f.symm
    have hcond : (∀ i : Fin n, y i.succ = false) ↔ y = 0 := by
      constructor
      · intro h
        ext j
        refine Fin.cases hy0f h j
      · intro h i
        rw [h]; rfl
    rw [if_congr hcond rfl rfl]
    simp only [hnotT, ↓reduceIte, add_zero]
    split_ifs <;> simp

/-- **Figure 6(a) (`main.tex:678-691`):**
Executable `(n + 1)`-qubit QRAM program model for GHZ state generation. -/
noncomputable def ghzQRAMProgram (n : ℕ) : ExecQRAMProgram (n + 1) String :=
  let m0 : Memory String := Memory.empty.initReg "x" 1 |>.initReg "y" n
  let m1 : Memory String := m0.bump "x"
  let m2 : Memory String := m1.bump "y"
  let mc1 : Memory String := Memory.empty.initReg "xy_c" (n + 1)
  let mc2 : Memory String := mc1.initReg "y_c" n
  [ ⟨.qinit "xy" (n + 1) (0 : Fin (n + 1) → Bool), m0, .skip, Memory.empty, []⟩,
    ⟨.qop (hadamardOnZero n) "x", m1, .skip, Memory.empty, []⟩,
    ⟨.qop (flipTailGate n) "y", m2, .skip, Memory.empty, [.quantum (fun b => b 0)]⟩,
    ⟨.qmeas "xy", Memory.empty, .cmeas "xy_c", mc1, []⟩,
    ⟨.skip, Memory.empty, .csetOp "y_c" n (fun σ => σ "xy_c" / 2), mc2, []⟩,
    ⟨.skip, Memory.empty, .ret "y_c", mc2, []⟩ ]

/-- The `(n + 1)`-qubit GHZ QRAM program model is well-formed. -/
theorem ghzQRAMProgram_wellFormed (n : ℕ) :
    QRAMProgram.IsWellFormed (ghzQRAMProgram n) := by
  rw [QRAMProgram.isWellFormed_iff]
  intro t ht
  have hm0 : ((Memory.empty.initReg "x" 1).initReg "y" n).IsConsistent :=
    Memory.isConsistent_initReg (Memory.isConsistent_initReg Memory.isConsistent_empty _ _) _ _
  have hm1 : (((Memory.empty.initReg "x" 1).initReg "y" n).bump "x").IsConsistent :=
    Memory.isConsistent_bump hm0 _
  have hm2 : ((((Memory.empty.initReg "x" 1).initReg "y" n).bump "x").bump "y").IsConsistent :=
    Memory.isConsistent_bump hm1 _
  have hmc1 : (Memory.empty.initReg "xy_c" (n + 1)).IsConsistent :=
    Memory.isConsistent_initReg Memory.isConsistent_empty _ _
  have hmc2 : ((Memory.empty.initReg "xy_c" (n + 1)).initReg "y_c" n).IsConsistent :=
    Memory.isConsistent_initReg hmc1 _ _
  simp only [ghzQRAMProgram, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact QRAMTuple.isWellFormed_of_cskip rfl hm0 Memory.isConsistent_empty
  · exact QRAMTuple.isWellFormed_of_cskip rfl hm1 Memory.isConsistent_empty
  · exact QRAMTuple.isWellFormed_of_cskip rfl hm2 Memory.isConsistent_empty
  · exact QRAMTuple.isWellFormed_of_meas rfl rfl Memory.isConsistent_empty hmc1
  · exact QRAMTuple.isWellFormed_of_qskip rfl Memory.isConsistent_empty hmc2
  · exact QRAMTuple.isWellFormed_of_qskip rfl Memory.isConsistent_empty hmc2

/-- **Figure 6(b) (`main.tex:699-706`):**
`SilSpeq` specification `ghz[whp(0.5)]` generalized to `n` qubits: `ret = 0 ∨ ret = 2ⁿ - 1`. -/
noncomputable def ghzSpec (n : ℕ) : SilSpeqSpec Unit ℤ where
  flag := .whp (1 / 2)
  pre := fun _ => True
  post := fun _ r => r = 0 ∨ r = ((2 ^ n - 1 : ℕ) : ℤ)

/-- Initial state for the `(n + 1)`-qubit GHZ QRAM program. -/
noncomputable def ghzInitState (n : ℕ) : QRAMState (n + 1) String where
  qstate := ket (0 : Fin (n + 1) → Bool)
  cstore := fun _ => 0
  retVal := none

private theorem allQuantum_nil_fun (n : ℕ) :
    ExecControl.allQuantum ([] : List (ExecControl (n + 1) String)) = fun _ => true :=
  funext ExecControl.allQuantum_nil

private theorem allQuantum_single_zero (n : ℕ) :
    ExecControl.allQuantum ([ExecControl.quantum (fun b : Fin (n + 1) → Bool => b 0)] :
      List (ExecControl (n + 1) String)) = fun b => b 0 := by
  funext b
  simp [ExecControl.allQuantum_cons_quantum, ExecControl.allQuantum_nil]

/-- **Section 6.1 verification theorem (`main.tex:664-712`):**
For every `n : ℕ`, the `(n + 1)`-qubit GHZ QRAM program model is non-vacuously verified
against `ghzSpec n` (`whp(0.5)`, `ret = 0 ∨ ret = 2ⁿ - 1`), and therefore its Equation (2)
SMT check `prog ∧ pre ∧ ¬post` is UNSAT while `prog ∧ pre` is SAT. -/
theorem ghzQRAMProgram_verified (n : ℕ) :
    QRAMVerified (fun _ => ghzQRAMProgram n) (fun _ => ghzInitState n) (ghzSpec n) := by
  rw [qramVerified_iff]
  have hP0 : PreservesPred (ExecControl.allQuantum ([] : List (ExecControl (n + 1) String)))
      (hadamardOnZero n : Matrix _ _ ℂ) := by
    rw [allQuantum_nil_fun]
    exact preservesPred_const_true _
  have hP1 : PreservesPred
      (ExecControl.allQuantum ([ExecControl.quantum (fun b : Fin (n + 1) → Bool => b 0)] :
        List (ExecControl (n + 1) String)))
      (flipTailGate n : Matrix _ _ ℂ) := by
    rw [allQuantum_single_zero]
    exact preservesPred_flipTailGate n
  have hstate :
      unitaryEquiv (controlledUnitary _ (flipTailGate n) hP1)
        (unitaryEquiv (controlledUnitary _ (hadamardOnZero n) hP0)
          (ket (0 : Fin (n + 1) → Bool))) = ghzState (n + 1) := by
    have h0 : controlledUnitary _ (hadamardOnZero n) hP0 = hadamardOnZero n :=
      (controlledUnitary_congr (allQuantum_nil_fun n) _ hP0 (preservesPred_const_true _)).trans
        (controlledUnitary_true _ _)
    have h1 : controlledUnitary _ (flipTailGate n) hP1 =
        controlledUnitary (fun b : Fin (n + 1) → Bool => b 0) (flipTailGate n)
          (preservesPred_flipTailGate n) :=
      controlledUnitary_congr (allQuantum_single_zero n) _ hP1 (preservesPred_flipTailGate n)
    rw [h0, h1, ghz_circuit_eq_ghzState]
  have hmeas0 : (ghzSpec n).flag.Satisfies (ghzState (n + 1)) (0 : Fin (n + 1) → Bool) := by
    change (MeasFlag.whp (1 / 2)).Satisfies (ghzState (n + 1)) 0
    rw [MeasFlag.satisfies_whp_iff, norm_sq_ghzState_apply (Nat.succ_pos n)]
    norm_num
  have hctrl1 : ∀ σ : String → ℤ,
      ExecControl.allClassical [ExecControl.quantum (fun b : Fin (n + 1) → Bool => b 0)] σ :=
    fun σ => (ExecControl.allClassical_cons_quantum _ _ σ).mpr (ExecControl.allClassical_nil σ)
  constructor
  · let sEnd : QRAMState (n + 1) String :=
      { qstate := ket (0 : Fin (n + 1) → Bool)
        cstore := Function.update
          (Function.update (fun _ => 0) "xy_c"
            (Cslib.BitString.equivFin (n + 1) (0 : Fin (n + 1) → Bool) : ℕ))
          "y_c"
          ((Function.update (fun _ => 0) "xy_c"
            (Cslib.BitString.equivFin (n + 1) (0 : Fin (n + 1) → Bool) : ℕ)) "xy_c" / 2)
        retVal := some
          ((Function.update (fun _ => 0) "xy_c"
            (Cslib.BitString.equivFin (n + 1) (0 : Fin (n + 1) → Bool) : ℕ)) "xy_c" / 2) }
    refine ⟨(), sEnd, trivial, ?_⟩
    refine .cons (.qinit (ExecControl.allClassical_nil _) rfl rfl) ?_
    refine .cons (.qop (ExecControl.allClassical_nil _) rfl rfl hP0) ?_
    refine .cons (.qop (hctrl1 _) rfl rfl hP1) ?_
    refine .cons
      (.meas (ExecControl.allClassical_nil _) rfl rfl (b := (0 : Fin (n + 1) → Bool)) ?_) ?_
    · simpa only [hstate] using hmeas0
    · refine .cons (.csetOp (ExecControl.allClassical_nil _) rfl rfl) ?_
      have hret := QRAMStep.ret (allowMeas := (ghzSpec n).flag.Satisfies)
        (t := ⟨.skip, Memory.empty, .ret "y_c",
          (Memory.empty.initReg "xy_c" (n + 1)).initReg "y_c" n, []⟩)
        (s := { qstate := ket (0 : Fin (n + 1) → Bool)
                cstore := Function.update
                  (Function.update (fun _ => 0) "xy_c"
                    (Cslib.BitString.equivFin (n + 1) (0 : Fin (n + 1) → Bool) : ℕ))
                  "y_c"
                  ((Function.update (fun _ => 0) "xy_c"
                    (Cslib.BitString.equivFin (n + 1) (0 : Fin (n + 1) → Bool) : ℕ)) "xy_c" / 2)
                retVal := none })
        (ExecControl.allClassical_nil _) rfl rfl
      simp only [Function.update_self] at hret
      exact .cons hret (.nil _)
  · intro _ s _ hexec
    obtain ⟨s1, h1, hexec⟩ := QRAMExec.inv_cons hexec
    have hs1 := QRAMStep.inv_qinit h1 (ExecControl.allClassical_nil _) rfl
    subst hs1
    obtain ⟨s2, h2, hexec⟩ := QRAMExec.inv_cons hexec
    have hs2 := QRAMStep.inv_qop h2 (ExecControl.allClassical_nil _) rfl hP0
    subst hs2
    obtain ⟨s3, h3, hexec⟩ := QRAMExec.inv_cons hexec
    have hs3 := QRAMStep.inv_qop h3 (hctrl1 _) rfl hP1
    subst hs3
    obtain ⟨s4, h4, hexec⟩ := QRAMExec.inv_cons hexec
    obtain ⟨b, hallow, hs4⟩ := QRAMStep.inv_meas h4 (ExecControl.allClassical_nil _) rfl rfl
    subst hs4
    obtain ⟨s5, h5, hexec⟩ := QRAMExec.inv_cons hexec
    have hs5 := QRAMStep.inv_csetOp h5 (ExecControl.allClassical_nil _) rfl
    subst hs5
    obtain ⟨s6, h6, hexec⟩ := QRAMExec.inv_cons hexec
    have hs6 := QRAMStep.inv_ret h6 (ExecControl.allClassical_nil _) rfl
    subst hs6
    have hsEnd := QRAMExec.inv_nil hexec
    subst hsEnd
    refine ⟨_, rfl, ?_⟩
    simp only [ghzSpec, Function.update_self]
    change (MeasFlag.whp (1 / 2)).Satisfies _ b at hallow
    rw [hstate, MeasFlag.satisfies_whp_iff, norm_sq_ghzState_apply (Nat.succ_pos n)] at hallow
    split_ifs at hallow with hb
    · rcases hb with rfl | rfl
      · left
        have hv : (Cslib.BitString.equivFin (n + 1) (0 : Fin (n + 1) → Bool) : ℕ) = 0 :=
          Cslib.BitString.val_equivFin_false (n + 1)
        rw [hv]
        norm_num
      · right
        have hv : (Cslib.BitString.equivFin (n + 1) (1 : Fin (n + 1) → Bool) : ℕ) =
            2 ^ (n + 1) - 1 :=
          val_equivFin_one (n + 1)
        rw [hv]
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have hnat : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by
          rw [pow_succ]
          omega
        exact_mod_cast hnat
    · linarith [hallow.1]

/-- **Figure 6(b) 2-qubit corollary (`main.tex:699-706`):**
The 2-qubit GHZ QRAM program satisfies `ghz[whp(0.5)]` with postcondition
`ghz_ret = 0 ∨ ghz_ret = 3`, and its Equation (2) SMT refutation obligation is UNSAT while
`prog ∧ pre` is SAT. -/
theorem ghz2QRAMProgram_verified :
    IsUnsat (fun p : Unit × QRAMState 3 String =>
        QRAMExec (MeasFlag.whp (1 / 2)).Satisfies (ghzQRAMProgram 2) (ghzInitState 2) p.2 ∧
          ¬ (∃ r, p.2.retVal = some r ∧ (r = 0 ∨ r = 3))) ∧
      IsSat (fun p : Unit × QRAMState 3 String =>
        QRAMExec (MeasFlag.whp (1 / 2)).Satisfies (ghzQRAMProgram 2) (ghzInitState 2) p.2) := by
  have h := (qramVerified_iff_smt (fun _ => ghzQRAMProgram 2) (fun _ => ghzInitState 2)
    (ghzSpec 2)).mp (ghzQRAMProgram_verified 2)
  simpa [ghzSpec] using h

/-! ### Concrete `QF_NRA` (`Cslib.Logic.RealArithmetic.Formula`) Encoding of 2-Qubit GHZ -/

/-- Variable layout for the 2-qubit GHZ `QF_NRA` obligation (`10` real variables):
`0`: `s = 1/√2`; `1..4`: real amplitudes `r₀..r₃`; `5..8`: imag amplitudes `i₀..i₃`;
`9`: measured return value `ret ∈ {0, 1, 2, 3}` satisfying `whp(1/2)`. -/
def ghz2ProgFormula : Formula 10 :=
  formulaAndList
    [ invSqrtTwoFormula 0,
      formulaEq (.var 1) (.var 0),
      formulaEq (.var 2) (.const 0),
      formulaEq (.var 3) (.const 0),
      formulaEq (.var 4) (.var 0),
      formulaEq (.var 5) (.const 0),
      formulaEq (.var 6) (.const 0),
      formulaEq (.var 7) (.const 0),
      formulaEq (.var 8) (.const 0),
      formulaOrList
        [ .and (formulaEq (.var 9) (.const 0)) (whpRatFormula 1 5 1 2),
          .and (formulaEq (.var 9) (.const 1)) (whpRatFormula 2 6 1 2),
          .and (formulaEq (.var 9) (.const 2)) (whpRatFormula 3 7 1 2),
          .and (formulaEq (.var 9) (.const 3)) (whpRatFormula 4 8 1 2) ] ]

/-- Trivial precondition `⊤` for `ghz[whp(0.5)]` (Figure 6(b), `main.tex:701-702`). -/
def ghz2PreFormula : Formula 10 := .not .false

/-- Postcondition `ghz_ret = 0 ∨ ghz_ret = 3` in `QF_NRA` (Figure 6(b), `main.tex:703-706`). -/
def ghz2PostFormula : Formula 10 :=
  .or (formulaEq (.var 9) (.const 0)) (formulaEq (.var 9) (.const 3))

/-- **End-to-end `QF_NRA` SMT verification of 2-qubit GHZ (`main.tex:644, 699-706`):**
In `Cslib.Logic.RealArithmetic.Formula`, `ghz2Prog ∧ ghz2Pre ∧ ¬ghz2Post` has empty real
solution set (UNSAT), while `ghz2Prog ∧ ghz2Pre` has a concrete real model (SAT). -/
theorem ghz2_qfnra_verified :
    (ghz2ProgFormula.and (ghz2PreFormula.and ghz2PostFormula.not)).solutionSet = ∅ ∧
      (ghz2ProgFormula.and ghz2PreFormula).solutionSet.Nonempty := by
  rw [formula_verified_nonvacuous_iff]
  constructor
  · intro x hx
    have hprog : x ∈ ghz2ProgFormula.solutionSet := hx.1
    simp only [ghz2ProgFormula, mem_solutionSet_formulaAndList, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hprog
    obtain ⟨_, _, hr1, hr2, _, _, hi1, hi2, _, hmeas⟩ := hprog
    rw [mem_solutionSet_formulaEq] at hr1 hr2 hi1 hi2
    simp only [Term.eval, Int.cast_zero] at hr1 hr2 hi1 hi2
    simp only [mem_solutionSet_formulaOrList, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, Formula.solutionSet, Set.mem_inter_iff,
      mem_solutionSet_formulaEq, Term.eval, Int.cast_zero, Int.cast_one, Int.cast_ofNat] at hmeas
    simp only [ghz2PostFormula, Formula.solutionSet, Set.mem_union,
      mem_solutionSet_formulaEq, Term.eval, Int.cast_zero, Int.cast_ofNat]
    rcases hmeas with ⟨hret, _⟩ | ⟨_, hwhp⟩ | ⟨_, hwhp⟩ | ⟨hret, _⟩
    · exact Or.inl hret
    · rw [mem_solutionSet_whpRatFormula x 2 6 (by norm_num), hr1, hi1] at hwhp
      norm_num at hwhp
    · rw [mem_solutionSet_whpRatFormula x 3 7 (by norm_num), hr2, hi2] at hwhp
      norm_num at hwhp
    · exact Or.inr hret
  · let w : Fin 10 → ℝ := fun i =>
      if i = 0 ∨ i = 1 ∨ i = 4 then (Real.sqrt 2)⁻¹ else 0
    refine ⟨w, ?_, by simp [ghz2PreFormula, Formula.solutionSet]⟩
    have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
    simp only [ghz2ProgFormula, mem_solutionSet_formulaAndList, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_solutionSet_invSqrtTwoFormula]; simp [w]
    · rw [mem_solutionSet_formulaEq]; simp [Term.eval, w]
    · rw [mem_solutionSet_formulaEq]; simp [Term.eval, w]
    · rw [mem_solutionSet_formulaEq]; simp [Term.eval, w]
    · rw [mem_solutionSet_formulaEq]; simp [Term.eval, w]
    · rw [mem_solutionSet_formulaEq]; simp [Term.eval, w]
    · rw [mem_solutionSet_formulaEq]; simp [Term.eval, w]
    · rw [mem_solutionSet_formulaEq]; simp [Term.eval, w]
    · rw [mem_solutionSet_formulaEq]; simp [Term.eval, w]
    · simp only [mem_solutionSet_formulaOrList, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp]
      left
      refine ⟨?_, ?_⟩
      · rw [mem_solutionSet_formulaEq]; simp [Term.eval, w]
      · rw [mem_solutionSet_whpRatFormula w 1 5 (by norm_num)]
        simp only [w, Fin.isValue, Fin.reduceEq, or_true, or_false, ↓reduceIte,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, hsq,
          Int.cast_one, Int.cast_ofNat]
        norm_num

end Papers.arxiv_2406_03119
