module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2403_02543.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Zero-Phase Compilation of Reversible Circuits into `{CNOT, R(π/8)}`

This module compiles any classical reversible gate sequence (`NOT`, `CNOT`, `Toffoli` as
`Cslib.Quantum.GateCode`) into a measurement-free sequence of `PDQPGate`s (`CNOT` and `R_y(π/8)`)
with **exact** zero-phase semantics on computational basis states, using two dedicated ancilla
wires: `oneWire` (held in `|1⟩`, prepared from `|0⟩` via `R_y(π/2)`) and `scratchWire` (held in
`|0⟩` and cleanly uncomputed after each Toffoli gate).

It also provides exact fair coin flips (`R_y(π/4)` followed by `Measure`) and multi-qubit
measurement-branch expansion lemmas for `evalBranches`.

## Main definitions

* `Papers.arxiv_2403_02543.evalUnitary`: measurement-free unitary execution of `List PDQPGate`.
* `Papers.arxiv_2403_02543.compileCodes`: polynomial-time exact compilation of classical
  `List GateCode` into measurement-free `List PDQPGate`.
* `Papers.arxiv_2403_02543.coinFlipGates`: exact fair coin flips on a contiguous qubit block.

## Main results

* `Papers.arxiv_2403_02543.evalUnitary_compileCodes_ket`: exact zero-phase basis-state
  action matching `Cslib.Quantum.GateCode.classicalRun`.
* `Papers.arxiv_2403_02543.computableInPolyTime_compileCodes`: polynomial-time compilation.
* `Papers.arxiv_2403_02543.evalBranches_coinFlipGates`: exact `2^R` equal-weight branches.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Turing.MultiTapeTM ComputableInPolyTime Real
open scoped BigOperators

/-! ### Part 1: Measurement-Free Execution and Exact Gate Identities -/

/-- Measurement-free evaluation of a `List PDQPGate` (ignoring any `measure` gates). -/
noncomputable def evalUnitary (m : ℕ) : List PDQPGate → Qubits m → Qubits m
  | [], ψ => ψ
  | .cnot c t :: gs, ψ => evalUnitary m gs (applyCNOT m c t ψ)
  | .rotPi8 t :: gs, ψ => evalUnitary m gs (applySingleGate m rotPi8Gate t ψ)
  | .measure _ :: gs, ψ => evalUnitary m gs ψ

/-- A gate list is unitary (measurement-free) if it contains no `.measure` gates. -/
def IsUnitaryList (gs : List PDQPGate) : Prop :=
  ∀ g ∈ gs, ∀ t, g ≠ .measure t

theorem evalUnitary_append (m : ℕ) (gs hs : List PDQPGate) (ψ : Qubits m) :
    evalUnitary m (gs ++ hs) ψ = evalUnitary m hs (evalUnitary m gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [evalUnitary, ih]

theorem evalBranches_append (m : ℕ) (gs hs : List PDQPGate) (ψ : Qubits m) :
    evalBranches m (gs ++ hs) ψ = (evalBranches m gs ψ).flatMap (evalBranches m hs) := by
  induction gs generalizing ψ with
  | nil => simp
  | cons g gs ih =>
    cases g with
    | cnot c t => simp [ih]
    | rotPi8 t => simp [ih]
    | measure t => simp [List.flatMap_append, ih]

theorem evalBranches_of_isUnitaryList (m : ℕ) {gs : List PDQPGate} (hgs : IsUnitaryList gs)
    (ψ : Qubits m) :
    evalBranches m gs ψ = [evalUnitary m gs ψ] := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    have htail : IsUnitaryList gs := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    cases g with
    | cnot c t => exact ih htail _
    | rotPi8 t => exact ih htail _
    | measure t => exact absurd rfl (hgs _ List.mem_cons_self t)

theorem applySingleGate_add (m : ℕ) (G : Gate 1) (t : ℕ) (ψ φ : Qubits m) :
    applySingleGate m G t (ψ + φ) = applySingleGate m G t ψ + applySingleGate m G t φ := by
  rw [applySingleGate_eq, applySingleGate_eq, applySingleGate_eq]; split_ifs with ht
  · exact map_add _ ψ φ
  · rfl

theorem applySingleGate_smul (m : ℕ) (G : Gate 1) (t : ℕ) (c : ℂ) (ψ : Qubits m) :
    applySingleGate m G t (c • ψ) = c • applySingleGate m G t ψ := by
  rw [applySingleGate_eq, applySingleGate_eq]; split_ifs with ht
  · exact map_smul _ c ψ
  · rfl

theorem applyCNOT_add (m c t : ℕ) (ψ φ : Qubits m) :
    applyCNOT m c t (ψ + φ) = applyCNOT m c t ψ + applyCNOT m c t φ := by
  rw [applyCNOT_eq, applyCNOT_eq, applyCNOT_eq]; split_ifs with h
  · exact map_add _ ψ φ
  · rfl

theorem applyCNOT_smul (m c t : ℕ) (a : ℂ) (ψ : Qubits m) :
    applyCNOT m c t (a • ψ) = a • applyCNOT m c t ψ := by
  rw [applyCNOT_eq, applyCNOT_eq]; split_ifs with h
  · exact map_smul _ a ψ
  · rfl

theorem evalUnitary_add (m : ℕ) (gs : List PDQPGate) (ψ φ : Qubits m) :
    evalUnitary m gs (ψ + φ) = evalUnitary m gs ψ + evalUnitary m gs φ := by
  induction gs generalizing ψ φ with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | cnot c t => simp [evalUnitary, applyCNOT_add, ih]
    | rotPi8 t => simp [evalUnitary, applySingleGate_add, ih]
    | measure t => simp [evalUnitary, ih]

theorem evalUnitary_smul (m : ℕ) (gs : List PDQPGate) (a : ℂ) (ψ : Qubits m) :
    evalUnitary m gs (a • ψ) = a • evalUnitary m gs ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | cnot c t => simp [evalUnitary, applyCNOT_smul, ih]
    | rotPi8 t => simp [evalUnitary, applySingleGate_smul, ih]
    | measure t => simp [evalUnitary, ih]

theorem evalUnitary_sum {ι : Type*} (m : ℕ) (gs : List PDQPGate) (s : Finset ι)
    (f : ι → Qubits m) :
    evalUnitary m gs (∑ i ∈ s, f i) = ∑ i ∈ s, evalUnitary m gs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : evalUnitary m gs 0 = 0 := by
      simpa using evalUnitary_smul m gs 0 0
    simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, evalUnitary_add, ih, Finset.sum_insert ha]

theorem applySingleGate_mul (m : ℕ) (G₁ G₂ : Gate 1) (t : ℕ) (ψ : Qubits m) :
    applySingleGate m G₁ t (applySingleGate m G₂ t ψ) = applySingleGate m (G₁ * G₂) t ψ := by
  rw [applySingleGate_eq, applySingleGate_eq, applySingleGate_eq]
  split_ifs with ht
  · simp only [PlacedGate.eval, PlacedGate.matrix, ← unitaryEquiv_mul, ← MonoidHom.map_mul]
  · rfl

theorem applySingleGate_one (m : ℕ) (t : ℕ) (ψ : Qubits m) :
    applySingleGate m 1 t ψ = ψ := by
  rw [applySingleGate_eq]
  split_ifs with ht
  · simp only [PlacedGate.eval, PlacedGate.matrix, MonoidHom.map_one, unitaryEquiv_one]
  · rfl

theorem rotGate_zero : rotGate 0 = 1 := by
  apply Subtype.ext
  ext y x
  change (rotGate 0 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
    (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x
  rw [rotGate_apply, Matrix.one_apply]
  have hyx : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
  rw [if_congr hyx rfl rfl]
  cases y 0 <;> cases x 0 <;> simp

theorem rotGate_two_pi : rotGate (2 * π) = 1 := by
  apply Subtype.ext
  ext y x
  change (rotGate (2 * π) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
    (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x
  rw [rotGate_apply, Matrix.one_apply]
  have hyx : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
  rw [if_congr hyx rfl rfl]
  cases y 0 <;> cases x 0 <;> simp

theorem evalUnitary_replicate_rotPi8 (m t k : ℕ) (ψ : Qubits m) :
    evalUnitary m (List.replicate k (.rotPi8 t)) ψ =
      applySingleGate m (rotGate ((k : ℝ) * (π / 8))) t ψ := by
  induction k generalizing ψ with
  | zero => simp [evalUnitary, rotGate_zero, applySingleGate_one]
  | succ k ih =>
    rw [List.replicate_succ, evalUnitary, ih, applySingleGate_mul, rotPi8Gate_eq, rotGate_add]
    congr 2
    push_cast
    ring

/-- Exact action of any single-qubit gate `G` on wire `t < m` on a computational basis state
`ket x`. -/
theorem applySingleGate_ket {m t : ℕ} (ht : t < m) (G : Gate 1) (x : Fin m → Bool) :
    applySingleGate m G t (ket x) =
      (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => x ⟨t, ht⟩) (fun _ => x ⟨t, ht⟩) •
        ket x +
      (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => !x ⟨t, ht⟩) (fun _ => x ⟨t, ht⟩) •
        ket (Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩)) := by
  let A : Fin 1 ↪ Fin m := ⟨fun _ => ⟨t, ht⟩, fun a b _ => Subsingleton.elim a b⟩
  have hA : ∀ i : Fin 1, A i = ⟨t, ht⟩ := fun _ => rfl
  have hdef : applySingleGate m G t (ket x) = (PlacedGate.mk 1 G A).eval (ket x) := by
    rw [applySingleGate_eq]
    exact dite_eq_left_of_eq_true (eq_true ht)
  rw [hdef]
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
  by_cases hoff : ∀ j : Fin m, (¬ ∃ i : Fin 1, A i = j) → y j = x j
  · have hoff' : ∀ j : Fin m, j ≠ ⟨t, ht⟩ → y j = x j := fun j hj =>
      hoff j (by rintro ⟨i, h⟩; rw [hA] at h; exact hj h.symm)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hoff)]
    by_cases hyt : y ⟨t, ht⟩ = x ⟨t, ht⟩
    · have hyx : y = x := funext fun j => by
        by_cases hj : j = ⟨t, ht⟩
        · subst hj; exact hyt
        · exact hoff' j hj
      have hne : y ≠ Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩) := fun heq => by
        have h1 := congrFun heq ⟨t, ht⟩
        rw [Function.update_self, hyt] at h1
        cases x ⟨t, ht⟩ <;> simp at h1
      rw [ite_eq_left_of_eq_true _ _ (eq_true hyx), ite_eq_right_of_eq_false _ _ (eq_false hne),
        add_zero]
      exact congrArg₂ (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (funext fun i => by simp [hA, hyt]) (funext fun i => by simp [hA])
    · have hyt' : y ⟨t, ht⟩ = !x ⟨t, ht⟩ := by
        cases hy : y ⟨t, ht⟩ <;> cases hx : x ⟨t, ht⟩ <;> simp_all
      have hyx : y ≠ x := fun heq => hyt (congrFun heq ⟨t, ht⟩)
      have hupd : y = Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩) := funext fun j => by
        by_cases hj : j = ⟨t, ht⟩
        · subst hj; simp [hyt']
        · rw [Function.update_of_ne hj]; exact hoff' j hj
      rw [ite_eq_right_of_eq_false _ _ (eq_false hyx), ite_eq_left_of_eq_true _ _ (eq_true hupd),
        zero_add]
      exact congrArg₂ (G : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (funext fun i => by simp [hA, hyt']) (funext fun i => by simp [hA])
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hoff)]
    have hne1 : y ≠ x := fun heq => hoff (heq ▸ fun _ _ => rfl)
    have hne2 : y ≠ Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩) := fun heq => hoff fun j hj => by
      rw [heq, Function.update_of_ne (fun h => hj ⟨0, (hA 0).trans h.symm⟩)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne1),
      ite_eq_right_of_eq_false _ _ (eq_false hne2), add_zero]

/-- Exact action of `applySingleGate m (rotGate θ) t` on a computational basis vector `ket x`. -/
theorem applySingleGate_rotGate_ket {m t : ℕ} (ht : t < m) (θ : ℝ) (x : Fin m → Bool) :
    applySingleGate m (rotGate θ) t (ket x) =
      (cos θ : ℂ) • ket x +
        (if x ⟨t, ht⟩ then -(sin θ : ℂ) else (sin θ : ℂ)) •
          ket (Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩)) := by
  rw [applySingleGate_ket ht (rotGate θ) x]
  cases x ⟨t, ht⟩ <;> simp [rotGate_apply]

/-- Exact action of `applyCNOT m c t` on a computational basis vector `ket x`. -/
theorem applyCNOT_ket {m c t : ℕ} (hc : c < m) (ht : t < m) (hct : c ≠ t) (x : Fin m → Bool) :
    applyCNOT m c t (ket x) = ket (Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ x ⟨c, hc⟩)) := by
  let A : Fin 2 ↪ Fin m :=
    ⟨fun i => if i = 0 then ⟨c, hc⟩ else ⟨t, ht⟩, by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff, Ne.symm]⟩
  have hA0 : A 0 = ⟨c, hc⟩ := rfl
  have hA1 : A 1 = ⟨t, ht⟩ := rfl
  have hdef : applyCNOT m c t (ket x) = (PlacedGate.mk 2 Gate.cnot A).eval (ket x) := by
    rw [applyCNOT_eq]
    exact dite_eq_left_of_eq_true (eq_true ⟨hc, ht, hct⟩)
  have hinv : Function.Involutive (fun z : Fin 2 → Bool => Function.update z 1 (z 1 ^^ z 0)) :=
    fun z => by funext i; fin_cases i <;> simp [Function.update]
  have hcnot : Gate.cnot = Gate.ofPerm (hinv.toPerm _) := rfl
  rw [hdef, hcnot,
    PlacedGate.eval_ofPerm_ket_of_update _ A 1 (fun z => z 1 ^^ z 0) (fun _ => rfl) x]
  simp only [Function.comp_apply, hA0, hA1]

/-! ### Part 2: Exact Controlled Rotations, Doubly-Controlled `R_y(±π/2)`, and Zero-Phase Toffoli -/

/-- Exact controlled `R_y(2k · π / 8)` on `(c, t)`: `R_y(kπ/8)[t], CNOT(c,t), R_y((16-k)π/8)[t],
CNOT(c,t)`. -/
def ctrlRotGates (c t k : ℕ) : List PDQPGate :=
  List.replicate k (.rotPi8 t) ++ [.cnot c t] ++ List.replicate (16 - k) (.rotPi8 t) ++ [.cnot c t]

theorem isUnitaryList_ctrlRotGates (c t k : ℕ) : IsUnitaryList (ctrlRotGates c t k) := by
  intro g hg u
  simp only [ctrlRotGates, List.mem_append, List.mem_replicate, List.mem_singleton] at hg
  rcases hg with (((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl) <;> simp

theorem wellFormed_ctrlRotGates {m c t k : ℕ} (hc : c < m) (ht : t < m) (hct : c ≠ t) :
    ∀ g ∈ ctrlRotGates c t k, g.WellFormed m := by
  intro g hg
  simp only [ctrlRotGates, List.mem_append, List.mem_replicate, List.mem_singleton] at hg
  rcases hg with (((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl)
  · exact ht
  · exact ⟨hc, ht, hct⟩
  · exact ht
  · exact ⟨hc, ht, hct⟩

/-- Exact basis-state action of `ctrlRotGates c t k` (`k ≤ 16`): identity when `x c = false`,
and `R_y(2k · π / 8)` on qubit `t` when `x c = true`. -/
theorem evalUnitary_ctrlRotGates_ket {m c t k : ℕ} (hc : c < m) (ht : t < m) (hct : c ≠ t)
    (hk : k ≤ 16) (x : Fin m → Bool) :
    evalUnitary m (ctrlRotGates c t k) (ket x) =
      if x ⟨c, hc⟩ then applySingleGate m (rotGate (2 * (k : ℝ) * (π / 8))) t (ket x)
      else ket x := by
  unfold ctrlRotGates
  simp only [evalUnitary_append, evalUnitary_replicate_rotPi8, evalUnitary]
  let x' := Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩)
  have hx'c : x' ⟨c, hc⟩ = x ⟨c, hc⟩ := Function.update_of_ne (Fin.ne_of_val_ne hct) _ _
  have hx't : x' ⟨t, ht⟩ = !x ⟨t, ht⟩ := Function.update_self _ _ _
  have hupd_x' : Function.update x' ⟨t, ht⟩ (!x' ⟨t, ht⟩) = x := by
    funext j
    by_cases hj : j = ⟨t, ht⟩
    · subst hj; simp [hx't]
    · simp [x', Function.update_of_ne hj]
  have hθ2 : ((16 - k : ℕ) : ℝ) * (π / 8) = 2 * π - (k : ℝ) * (π / 8) := by
    rw [Nat.cast_sub hk]; push_cast; ring
  rw [hθ2]
  set θ : ℝ := (k : ℝ) * (π / 8)
  have hcos_sub : cos (2 * π - θ) = cos θ := by rw [Real.cos_two_pi_sub]
  have hsin_sub : sin (2 * π - θ) = -sin θ := by rw [Real.sin_two_pi_sub]
  by_cases hxc : x ⟨c, hc⟩ = true
  · simp only [hxc, ↓reduceIte]
    have hcnot_x : applyCNOT m c t (ket x) = ket x' := by
      rw [applyCNOT_ket hc ht hct x]; simp [x', hxc]
    have hcnot_x' : applyCNOT m c t (ket x') = ket x := by
      rw [applyCNOT_ket hc ht hct x']; simp [hx'c, hxc, hupd_x']
    rw [show (2 : ℝ) * (k : ℝ) * (π / 8) = 2 * θ by ring]
    rw [applySingleGate_rotGate_ket ht θ x, applyCNOT_add, applyCNOT_smul, applyCNOT_smul,
      hcnot_x, hcnot_x', applySingleGate_add, applySingleGate_smul, applySingleGate_smul,
      applySingleGate_rotGate_ket ht (2 * π - θ) x', applySingleGate_rotGate_ket ht (2 * π - θ) x,
      hupd_x', applyCNOT_add, applyCNOT_smul, applyCNOT_smul, applyCNOT_add, applyCNOT_smul,
      applyCNOT_smul, applyCNOT_add, applyCNOT_smul, applyCNOT_smul, hcnot_x, hcnot_x',
      applySingleGate_rotGate_ket ht (2 * θ) x]
    ext y
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcos_sub, hsin_sub, hx't,
      Real.cos_two_mul, Real.sin_two_mul]
    have hcs : (cos θ : ℂ) ^ 2 + (sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    cases hx : x ⟨t, ht⟩ <;> simp only [x', hx, Bool.false_eq_true, Bool.not_false, Bool.not_true,
      ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Complex.ofReal_one] <;>
      linear_combination -((ket x).ofLp y) * hcs
  · have hxc' : x ⟨c, hc⟩ = false := Bool.eq_false_iff.mpr hxc
    simp only [hxc', Bool.false_eq_true, ↓reduceIte]
    have hcnot_x : applyCNOT m c t (ket x) = ket x := by
      rw [applyCNOT_ket hc ht hct x]; simp [hxc']
    have hcnot_x' : applyCNOT m c t (ket x') = ket x' := by
      rw [applyCNOT_ket hc ht hct x']; simp [hx'c, hxc']
    rw [applySingleGate_rotGate_ket ht θ x, applyCNOT_add, applyCNOT_smul, applyCNOT_smul,
      hcnot_x, hcnot_x', ← applySingleGate_rotGate_ket ht θ x, applySingleGate_mul, rotGate_add]
    have h2pi : 2 * π - θ + θ = 2 * π := by ring
    rw [h2pi, rotGate_two_pi, applySingleGate_one, hcnot_x]

/-- Doubly-controlled `R_y(π/2)` (`pos = true`) or `R_y(-π/2)` (`pos = false`) on `(c₁, c₂, a)`
via Barenco's 5-step decomposition using `V = R_y(±π/4)`. -/
def ccRotPi2Gates (c₁ c₂ a : ℕ) (pos : Bool) : List PDQPGate :=
  let kV := if pos then 1 else 15
  let kVinv := if pos then 15 else 1
  ctrlRotGates c₂ a kV ++ [.cnot c₁ c₂] ++ ctrlRotGates c₂ a kVinv ++
    [.cnot c₁ c₂] ++ ctrlRotGates c₁ a kV

theorem isUnitaryList_ccRotPi2Gates (c₁ c₂ a : ℕ) (pos : Bool) :
    IsUnitaryList (ccRotPi2Gates c₁ c₂ a pos) := by
  intro g hg u
  simp only [ccRotPi2Gates, List.mem_append, List.mem_singleton] at hg
  rcases hg with ((((h | rfl) | h) | rfl) | h)
  · exact isUnitaryList_ctrlRotGates _ _ _ g h u
  · simp
  · exact isUnitaryList_ctrlRotGates _ _ _ g h u
  · simp
  · exact isUnitaryList_ctrlRotGates _ _ _ g h u

theorem wellFormed_ccRotPi2Gates {m c₁ c₂ a : ℕ} (h1 : c₁ < m) (h2 : c₂ < m) (ha : a < m)
    (h12 : c₁ ≠ c₂) (h1a : c₁ ≠ a) (h2a : c₂ ≠ a) (pos : Bool) :
    ∀ g ∈ ccRotPi2Gates c₁ c₂ a pos, g.WellFormed m := by
  intro g hg
  simp only [ccRotPi2Gates, List.mem_append, List.mem_singleton] at hg
  rcases hg with ((((h | rfl) | h) | rfl) | h)
  · exact wellFormed_ctrlRotGates h2 ha h2a g h
  · exact ⟨h1, h2, h12⟩
  · exact wellFormed_ctrlRotGates h2 ha h2a g h
  · exact ⟨h1, h2, h12⟩
  · exact wellFormed_ctrlRotGates h1 ha h1a g h

/-- Exact basis-state action of `ccRotPi2Gates c₁ c₂ a pos`. -/
theorem evalUnitary_ccRotPi2Gates_ket {m c₁ c₂ a : ℕ} (h1 : c₁ < m) (h2 : c₂ < m) (ha : a < m)
    (h12 : c₁ ≠ c₂) (h1a : c₁ ≠ a) (h2a : c₂ ≠ a) (pos : Bool) (x : Fin m → Bool) :
    evalUnitary m (ccRotPi2Gates c₁ c₂ a pos) (ket x) =
      if x ⟨c₁, h1⟩ && x ⟨c₂, h2⟩ then
        applySingleGate m (rotGate (if pos then π / 2 else -(π / 2))) a (ket x)
      else ket x := by
  unfold ccRotPi2Gates
  simp only [evalUnitary_append, evalUnitary]
  let kV := if pos then 1 else 15
  let kVinv := if pos then 15 else 1
  have hkV : kV ≤ 16 := by cases pos <;> decide
  have hkVinv : kVinv ≤ 16 := by cases pos <;> decide
  have hsum_zero : 2 * (kVinv : ℝ) * (π / 8) + 2 * (kV : ℝ) * (π / 8) = 4 * π := by
    cases pos <;> norm_num [kV, kVinv] <;> ring
  have hrot4pi : rotGate (4 * π) = 1 := by
    rw [show (4 * π : ℝ) = 2 * π + 2 * π by ring, ← rotGate_add, rotGate_two_pi, mul_one]
  have hrot8pi : rotGate (8 * π) = 1 := by
    rw [show (8 * π : ℝ) = 4 * π + 4 * π by ring, ← rotGate_add, hrot4pi, mul_one]
  have hdouble : rotGate (2 * (kV : ℝ) * (π / 8) + 2 * (kV : ℝ) * (π / 8)) =
      rotGate (if pos then π / 2 else -(π / 2)) := by
    cases pos
    · simp only [kV, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]
      have h15 : 2 * (15 : ℝ) * (π / 8) + 2 * (15 : ℝ) * (π / 8) = 8 * π + -(π / 2) := by ring
      rw [h15, ← rotGate_add, hrot8pi, one_mul]
    · simp only [kV, ↓reduceIte, Nat.cast_one]
      congr 1; ring
  -- Helper: `applyCNOT m c₁ c₂` commutes with `applySingleGate m G a` because `c₁, c₂ ≠ a`.
  have hcomm_cnot (G : Gate 1) (z : Fin m → Bool) :
      applyCNOT m c₁ c₂ (applySingleGate m G a (ket z)) =
        applySingleGate m G a (applyCNOT m c₁ c₂ (ket z)) := by
    rw [applySingleGate_ket ha G z, applyCNOT_add, applyCNOT_smul, applyCNOT_smul,
      applyCNOT_ket h1 h2 h12 z, applyCNOT_ket h1 h2 h12, applySingleGate_ket ha G]
    have hwa : (Function.update z ⟨c₂, h2⟩ (z ⟨c₂, h2⟩ ^^ z ⟨c₁, h1⟩)) ⟨a, ha⟩ = z ⟨a, ha⟩ :=
      Function.update_of_ne (show (⟨a, ha⟩ : Fin m) ≠ ⟨c₂, h2⟩ from Fin.ne_of_val_ne h2a.symm) _ _
    have hcomm_upd :
        Function.update (Function.update z ⟨a, ha⟩ (!z ⟨a, ha⟩)) ⟨c₂, h2⟩
          ((Function.update z ⟨a, ha⟩ (!z ⟨a, ha⟩)) ⟨c₂, h2⟩ ^^
            (Function.update z ⟨a, ha⟩ (!z ⟨a, ha⟩)) ⟨c₁, h1⟩) =
        Function.update (Function.update z ⟨c₂, h2⟩ (z ⟨c₂, h2⟩ ^^ z ⟨c₁, h1⟩)) ⟨a, ha⟩
          (!z ⟨a, ha⟩) := by
      rw [Function.update_of_ne (show (⟨c₂, h2⟩ : Fin m) ≠ ⟨a, ha⟩ from Fin.ne_of_val_ne h2a),
        Function.update_of_ne (show (⟨c₁, h1⟩ : Fin m) ≠ ⟨a, ha⟩ from Fin.ne_of_val_ne h1a),
        Function.update_comm (show (⟨c₂, h2⟩ : Fin m) ≠ ⟨a, ha⟩ from Fin.ne_of_val_ne h2a)]
    rw [hwa, hcomm_upd]
  -- Helper: `ctrlRotGates c a k` commutes with `applySingleGate m (rotGate θ) a` when `c ≠ a`.
  have hctrl_on_rot {c : ℕ} (hc : c < m) (hca : c ≠ a) (k : ℕ) (hk : k ≤ 16) (θ : ℝ)
      (z : Fin m → Bool) :
      evalUnitary m (ctrlRotGates c a k) (applySingleGate m (rotGate θ) a (ket z)) =
        if z ⟨c, hc⟩ then
          applySingleGate m (rotGate (2 * (k : ℝ) * (π / 8) + θ)) a (ket z)
        else applySingleGate m (rotGate θ) a (ket z) := by
    rw [applySingleGate_rotGate_ket ha θ z, evalUnitary_add, evalUnitary_smul, evalUnitary_smul,
      evalUnitary_ctrlRotGates_ket hc ha hca hk z, evalUnitary_ctrlRotGates_ket hc ha hca hk]
    rw [Function.update_of_ne (show (⟨c, hc⟩ : Fin m) ≠ ⟨a, ha⟩ from Fin.ne_of_val_ne hca)]
    by_cases hzc : z ⟨c, hc⟩ = true
    · simp only [hzc, ↓reduceIte]
      rw [← applySingleGate_smul, ← applySingleGate_smul, ← applySingleGate_add,
        ← applySingleGate_rotGate_ket ha θ z, applySingleGate_mul, rotGate_add]
    · have hzc' : z ⟨c, hc⟩ = false := Bool.eq_false_iff.mpr hzc
      simp only [hzc', Bool.false_eq_true, ↓reduceIte]
  -- Now dispatch the 4 basis cases for `(x c₁, x c₂)` cleanly!
  let xFlip := Function.update x ⟨c₂, h2⟩ (!x ⟨c₂, h2⟩)
  have hxFlip1 : xFlip ⟨c₁, h1⟩ = x ⟨c₁, h1⟩ :=
    Function.update_of_ne (show (⟨c₁, h1⟩ : Fin m) ≠ ⟨c₂, h2⟩ from Fin.ne_of_val_ne h12) _ _
  have hxFlip2 : xFlip ⟨c₂, h2⟩ = !x ⟨c₂, h2⟩ := Function.update_self _ _ _
  have hflip_twice : Function.update xFlip ⟨c₂, h2⟩ (!xFlip ⟨c₂, h2⟩) = x := by
    funext j; by_cases hj : j = ⟨c₂, h2⟩
    · subst hj; simp [hxFlip2]
    · simp [xFlip, Function.update_of_ne hj]
  cases hx1 : x ⟨c₁, h1⟩ <;> cases hx2 : x ⟨c₂, h2⟩
  · -- (false, false)
    rw [evalUnitary_ctrlRotGates_ket h2 ha h2a hkV x, hx2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyCNOT_ket h1 h2 h12 x, hx1, Bool.xor_false, Function.update_eq_self,
      evalUnitary_ctrlRotGates_ket h2 ha h2a hkVinv x, hx2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyCNOT_ket h1 h2 h12 x, hx1, Bool.xor_false, Function.update_eq_self,
      evalUnitary_ctrlRotGates_ket h1 ha h1a hkV x, hx1]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  · -- (false, true)
    rw [evalUnitary_ctrlRotGates_ket h2 ha h2a hkV x, hx2]
    simp only [↓reduceIte]
    rw [hcomm_cnot, applyCNOT_ket h1 h2 h12 x, hx1, Bool.xor_false, Function.update_eq_self,
      hctrl_on_rot h2 h2a kVinv hkVinv _ x, hx2]
    simp only [↓reduceIte]
    rw [hsum_zero, hrot4pi, applySingleGate_one, applyCNOT_ket h1 h2 h12 x, hx1, Bool.xor_false,
      Function.update_eq_self, evalUnitary_ctrlRotGates_ket h1 ha h1a hkV x, hx1]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  · -- (true, false)
    have hxF : Function.update x ⟨c₂, h2⟩ (x ⟨c₂, h2⟩ ^^ true) = xFlip := by
      simp [xFlip, hx2]
    have hxF' : Function.update xFlip ⟨c₂, h2⟩ (xFlip ⟨c₂, h2⟩ ^^ true) = x := by
      simpa [hxFlip2, hx2] using hflip_twice
    rw [evalUnitary_ctrlRotGates_ket h2 ha h2a hkV x, hx2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyCNOT_ket h1 h2 h12 x, hx1, hxF,
      evalUnitary_ctrlRotGates_ket h2 ha h2a hkVinv xFlip, hxFlip2, hx2, Bool.not_false]
    simp only [↓reduceIte]
    rw [hcomm_cnot, applyCNOT_ket h1 h2 h12 xFlip, hxFlip1, hx1, hxF',
      hctrl_on_rot h1 h1a kV hkV _ x, hx1]
    simp only [↓reduceIte, Bool.and_false, Bool.false_eq_true]
    rw [add_comm, hsum_zero, hrot4pi, applySingleGate_one]
  · -- (true, true)
    have hxF : Function.update x ⟨c₂, h2⟩ (x ⟨c₂, h2⟩ ^^ true) = xFlip := by
      simp [xFlip, hx2]
    have hxF' : Function.update xFlip ⟨c₂, h2⟩ (xFlip ⟨c₂, h2⟩ ^^ true) = x := by
      simpa [hxFlip2, hx2] using hflip_twice
    rw [evalUnitary_ctrlRotGates_ket h2 ha h2a hkV x, hx2]
    simp only [↓reduceIte]
    rw [hcomm_cnot, applyCNOT_ket h1 h2 h12 x, hx1, hxF,
      hctrl_on_rot h2 h2a kVinv hkVinv _ xFlip, hxFlip2, hx2, Bool.not_true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hcomm_cnot, applyCNOT_ket h1 h2 h12 xFlip, hxFlip1, hx1, hxF',
      hctrl_on_rot h1 h1a kV hkV _ x, hx1]
    simp only [↓reduceIte, Bool.and_true]
    rw [hdouble]

/-- Exact zero-phase Toffoli gate on `(c₁, c₂, t)` using a clean `|0⟩` scratch wire `a`. -/
def toffoliGates (c₁ c₂ t a : ℕ) : List PDQPGate :=
  ccRotPi2Gates c₁ c₂ a true ++ [.cnot a t] ++ ccRotPi2Gates c₁ c₂ a false

theorem isUnitaryList_toffoliGates (c₁ c₂ t a : ℕ) : IsUnitaryList (toffoliGates c₁ c₂ t a) := by
  intro g hg u
  simp only [toffoliGates, List.mem_append, List.mem_singleton] at hg
  rcases hg with ((h | rfl) | h)
  · exact isUnitaryList_ccRotPi2Gates _ _ _ _ g h u
  · simp
  · exact isUnitaryList_ccRotPi2Gates _ _ _ _ g h u

theorem wellFormed_toffoliGates {m c₁ c₂ t a : ℕ} (h1 : c₁ < m) (h2 : c₂ < m) (ht : t < m)
    (ha : a < m) (h12 : c₁ ≠ c₂) (h1a : c₁ ≠ a) (h2a : c₂ ≠ a) (hta : t ≠ a) :
    ∀ g ∈ toffoliGates c₁ c₂ t a, g.WellFormed m := by
  intro g hg
  simp only [toffoliGates, List.mem_append, List.mem_singleton] at hg
  rcases hg with ((h | rfl) | h)
  · exact wellFormed_ccRotPi2Gates h1 h2 ha h12 h1a h2a true g h
  · exact ⟨ha, ht, hta.symm⟩
  · exact wellFormed_ccRotPi2Gates h1 h2 ha h12 h1a h2a false g h

/-- Exact zero-phase basis-state semantics of `toffoliGates c₁ c₂ t a` when scratch qubit `a`
starts in `|0⟩`. -/
theorem evalUnitary_toffoliGates_ket {m c₁ c₂ t a : ℕ} (h1 : c₁ < m) (h2 : c₂ < m) (ht : t < m)
    (ha : a < m) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t)
    (h1a : c₁ ≠ a) (h2a : c₂ ≠ a) (hta : t ≠ a)
    {x : Fin m → Bool} (hxa : x ⟨a, ha⟩ = false) :
    evalUnitary m (toffoliGates c₁ c₂ t a) (ket x) =
      ket (Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ (x ⟨c₁, h1⟩ && x ⟨c₂, h2⟩))) := by
  unfold toffoliGates
  simp only [evalUnitary_append, evalUnitary]
  rw [evalUnitary_ccRotPi2Gates_ket h1 h2 ha h12 h1a h2a true x]
  by_cases hcc : (x ⟨c₁, h1⟩ && x ⟨c₂, h2⟩) = true
  · simp only [hcc, ↓reduceIte]
    rw [applySingleGate_rotGate_ket ha (π / 2) x, hxa]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
      zero_smul, zero_add, Bool.false_eq_true, ↓reduceIte, Bool.not_false, one_smul]
    set x1 := Function.update x ⟨a, ha⟩ true
    rw [applyCNOT_ket ha ht hta.symm x1]
    have hx1a : x1 ⟨a, ha⟩ = true := Function.update_self _ _ _
    have hx1t : x1 ⟨t, ht⟩ = x ⟨t, ht⟩ :=
      Function.update_of_ne (show (⟨t, ht⟩ : Fin m) ≠ ⟨a, ha⟩ from Fin.ne_of_val_ne hta) _ _
    set x2 := Function.update x1 ⟨t, ht⟩ (x1 ⟨t, ht⟩ ^^ x1 ⟨a, ha⟩)
    have hx2_1 : x2 ⟨c₁, h1⟩ = x ⟨c₁, h1⟩ := by
      have hc1t : (⟨c₁, h1⟩ : Fin m) ≠ ⟨t, ht⟩ := Fin.ne_of_val_ne h1t
      have hc1a : (⟨c₁, h1⟩ : Fin m) ≠ ⟨a, ha⟩ := Fin.ne_of_val_ne h1a
      simp [x2, x1, Function.update_of_ne hc1t, Function.update_of_ne hc1a]
    have hx2_2 : x2 ⟨c₂, h2⟩ = x ⟨c₂, h2⟩ := by
      have hc2t : (⟨c₂, h2⟩ : Fin m) ≠ ⟨t, ht⟩ := Fin.ne_of_val_ne h2t
      have hc2a : (⟨c₂, h2⟩ : Fin m) ≠ ⟨a, ha⟩ := Fin.ne_of_val_ne h2a
      simp [x2, x1, Function.update_of_ne hc2t, Function.update_of_ne hc2a]
    have hx2_a : x2 ⟨a, ha⟩ = true := by
      have hat : (⟨a, ha⟩ : Fin m) ≠ ⟨t, ht⟩ := Fin.ne_of_val_ne hta.symm
      simp [x2, hx1a, Function.update_of_ne hat]
    rw [evalUnitary_ccRotPi2Gates_ket h1 h2 ha h12 h1a h2a false x2, hx2_1, hx2_2, hcc]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [applySingleGate_rotGate_ket ha (-(π / 2)) x2, hx2_a]
    simp only [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one, zero_smul, zero_add,
      ↓reduceIte, neg_neg, one_smul, Bool.not_true]
    congr 1
    funext j
    by_cases hja : j = ⟨a, ha⟩
    · subst hja
      have hat : (⟨a, ha⟩ : Fin m) ≠ ⟨t, ht⟩ := Fin.ne_of_val_ne hta.symm
      simp [Function.update_of_ne hat, hxa]
    · by_cases hjt : j = ⟨t, ht⟩
      · subst hjt
        have hta' : (⟨t, ht⟩ : Fin m) ≠ ⟨a, ha⟩ := Fin.ne_of_val_ne hta
        simp [x2, hx1a, hx1t, Function.update_of_ne hta']
      · simp [x2, x1, Function.update_of_ne hja, Function.update_of_ne hjt]
  · have hcc' : (x ⟨c₁, h1⟩ && x ⟨c₂, h2⟩) = false := Bool.eq_false_iff.mpr hcc
    simp only [hcc', Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Function.update_eq_self]
    rw [applyCNOT_ket ha ht hta.symm x, hxa, Bool.xor_false, Function.update_eq_self,
      evalUnitary_ccRotPi2Gates_ket h1 h2 ha h12 h1a h2a false x, hcc']
    simp only [Bool.false_eq_true, ↓reduceIte]

/-! ### Part 3: Compilation of `Cslib.Quantum.GateCode` Lists into `{CNOT, R(π/8)}` -/

/-- Compile a single classical `GateCode` (`NOT`, `CNOT`, or `Toffoli`) into zero-phase `PDQPGate`s
using fixed `|1⟩` wire `oneWire` and clean `|0⟩` wire `scratchWire`. -/
def compileGateCode (oneWire scratchWire : ℕ) (g : GateCode) : List PDQPGate :=
  let t := g.2.1
  match g.2.2 with
  | [] => [.cnot oneWire t]
  | [c] => [.cnot c t]
  | [c₁, c₂] => toffoliGates c₁ c₂ t scratchWire
  | _ => []

/-- Compile a list of classical `GateCode`s into a measurement-free `List PDQPGate`. -/
def compileCodes (oneWire scratchWire : ℕ) (gs : List GateCode) : List PDQPGate :=
  gs.flatMap (compileGateCode oneWire scratchWire)

theorem isUnitaryList_compileGateCode (oneWire scratchWire : ℕ) (g : GateCode) :
    IsUnitaryList (compileGateCode oneWire scratchWire g) := by
  unfold compileGateCode
  dsimp only
  cases h : g.2.2 with
  | nil => intro x hx t; simp_all
  | cons c₁ cs =>
    cases cs with
    | nil => intro x hx t; simp_all
    | cons c₂ cs' =>
      cases cs' with
      | nil => exact isUnitaryList_toffoliGates _ _ _ scratchWire
      | cons _ _ => intro x hx; simp at hx

theorem isUnitaryList_compileCodes (oneWire scratchWire : ℕ) (gs : List GateCode) :
    IsUnitaryList (compileCodes oneWire scratchWire gs) := by
  intro x hx t
  obtain ⟨g, _, hxg⟩ := List.mem_flatMap.mp hx
  exact isUnitaryList_compileGateCode oneWire scratchWire g x hxg t

theorem wellFormed_compileCodes {m oneWire scratchWire : ℕ}
    (h1s : oneWire < scratchWire) (hs : scratchWire < m)
    {gs : List GateCode} (hgs : GateCode.IsClassical oneWire gs) :
    ∀ p ∈ compileCodes oneWire scratchWire gs, p.WellFormed m := by
  have h1 : oneWire < m := h1s.trans hs
  intro p hp
  obtain ⟨g, hg_mem, hpg⟩ := List.mem_flatMap.mp hp
  obtain ⟨hflag, hwf⟩ := hgs g hg_mem
  have hlt : ∀ w ∈ g.2.1 :: g.2.2, w < oneWire := by
    rcases g with ⟨b, t, cs⟩; subst hflag; exact hwf.2.2
  have hnodup : (g.2.1 :: g.2.2).Nodup := by
    rcases g with ⟨b, t, cs⟩; subst hflag; exact hwf.2.1
  have ht_lt : g.2.1 < oneWire := hlt _ List.mem_cons_self
  have ht_m : g.2.1 < m := ht_lt.trans h1
  unfold compileGateCode at hpg
  dsimp only at hpg
  cases hcs : g.2.2 with
  | nil =>
    simp only [hcs, List.mem_singleton] at hpg; subst hpg
    exact ⟨h1, ht_m, by omega⟩
  | cons c₁ cs =>
    cases cs with
    | nil =>
      simp only [hcs, List.mem_singleton] at hpg; subst hpg
      have hc1 : c₁ < oneWire := hlt c₁ (by simp [hcs])
      have hne : g.2.1 ≠ c₁ := fun heq => (List.nodup_cons.mp (hcs ▸ hnodup)).1 (by simp [heq])
      exact ⟨hc1.trans h1, ht_m, hne.symm⟩
    | cons c₂ cs' =>
      cases cs' with
      | nil =>
        simp only [hcs] at hpg
        have hc1 : c₁ < oneWire := hlt c₁ (by simp [hcs])
        have hc2 : c₂ < oneWire := hlt c₂ (by simp [hcs])
        have hnd := hcs ▸ hnodup
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true] at hnd
        exact wellFormed_toffoliGates (hc1.trans h1) (hc2.trans h1) ht_m hs
          hnd.2.1 (by omega) (by omega) (by omega) p hpg
      | cons _ _ => simp [hcs] at hpg

/-- Exact zero-phase basis-state semantics of `compileGateCode` on any well-formed classical
`GateCode` on wires `< oneWire`. -/
theorem evalUnitary_compileGateCode_ket {m oneWire scratchWire : ℕ}
    (h1s : oneWire < scratchWire) (hs : scratchWire < m)
    {g : GateCode} (hflag : g.1 = false) (hwf : GateCode.WellFormed oneWire g)
    {x : Fin m → Bool} (hx1 : x ⟨oneWire, h1s.trans hs⟩ = true)
    (hxs : x ⟨scratchWire, hs⟩ = false) :
    evalUnitary m (compileGateCode oneWire scratchWire g) (ket x) =
      ket (GateCode.classicalStep g x) := by
  have h1 : oneWire < m := h1s.trans hs
  rcases g with ⟨b, t, cs⟩
  subst hflag
  obtain ⟨hlen, hnodup, hlt⟩ := hwf
  have ht_lt : t < oneWire := hlt t List.mem_cons_self
  have ht_m : t < m := ht_lt.trans h1
  unfold compileGateCode GateCode.classicalStep
  simp only [GateCode.target_mk, GateCode.controls_mk, ht_m, ↓reduceDIte]
  cases cs with
  | nil =>
    simp only [evalUnitary, List.all_nil]
    rw [applyCNOT_ket h1 ht_m (by omega) x, hx1]
  | cons c₁ cs' =>
    cases cs' with
    | nil =>
      have hc1 : c₁ < oneWire := hlt c₁ (by simp)
      have hne : t ≠ c₁ := fun heq => (List.nodup_cons.mp hnodup).1 (by simp [heq])
      simp only [evalUnitary, List.all_cons, List.all_nil, Bool.and_true]
      rw [applyCNOT_ket (hc1.trans h1) ht_m hne.symm x, readBit_of_lt x (hc1.trans h1)]
    | cons c₂ cs'' =>
      cases cs'' with
      | nil =>
        have hc1 : c₁ < oneWire := hlt c₁ (by simp)
        have hc2 : c₂ < oneWire := hlt c₂ (by simp)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true] at hnodup
        simp only [List.all_cons, List.all_nil, Bool.and_true]
        rw [evalUnitary_toffoliGates_ket (hc1.trans h1) (hc2.trans h1) ht_m hs
          hnodup.2.1 (Ne.symm hnodup.1.1) (Ne.symm hnodup.1.2)
          (by omega) (by omega) (by omega) hxs,
          readBit_of_lt x (hc1.trans h1), readBit_of_lt x (hc2.trans h1)]
      | cons c₃ cs''' =>
        simp at hlen

/-- Exact zero-phase basis-state semantics of `compileCodes` on any classical gate list on wires
`< oneWire`. -/
theorem evalUnitary_compileCodes_ket {m oneWire scratchWire : ℕ}
    (h1s : oneWire < scratchWire) (hs : scratchWire < m)
    {gs : List GateCode} (hgs : GateCode.IsClassical oneWire gs)
    {x : Fin m → Bool} (hx1 : x ⟨oneWire, h1s.trans hs⟩ = true)
    (hxs : x ⟨scratchWire, hs⟩ = false) :
    evalUnitary m (compileCodes oneWire scratchWire gs) (ket x) =
      ket (GateCode.classicalRun gs x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨⟨hflag, hwf⟩, htail⟩ := GateCode.IsClassical.cons.mp hgs
    rw [compileCodes, List.flatMap_cons, evalUnitary_append,
      evalUnitary_compileGateCode_ket h1s hs hflag hwf hx1 hxs, GateCode.classicalRun_cons]
    have ht_lt : g.2.1 < oneWire := by
      rcases g with ⟨b, t, cs⟩; subst hflag; exact hwf.2.2 t List.mem_cons_self
    have ht_eq : GateCode.target g = g.2.1 := rfl
    have hstep1 : GateCode.classicalStep g x ⟨oneWire, h1s.trans hs⟩ = true := by
      have hrb := GateCode.readBit_classicalStep g x oneWire
      rw [readBit_of_lt _ (h1s.trans hs), readBit_of_lt _ (h1s.trans hs)] at hrb
      have hne : oneWire ≠ GateCode.target g := by omega
      simpa [hne, hx1] using hrb
    have hsteps : GateCode.classicalStep g x ⟨scratchWire, hs⟩ = false := by
      have hrb := GateCode.readBit_classicalStep g x scratchWire
      rw [readBit_of_lt _ hs, readBit_of_lt _ hs] at hrb
      have hne : scratchWire ≠ GateCode.target g := by omega
      simpa [hne, hxs] using hrb
    exact ih htail hstep1 hsteps

/-! ### Part 4: Polynomial-Time Compilation and Exact Fair Coin Flips -/

theorem computableInPolyTime_pdqpCnot {γ : Type} {encγ : γ ↪ List Bool} {fc ft : γ → ℕ}
    (hc : ComputableInPolyTime fc encγ encUnary) (ht : ComputableInPolyTime ft encγ encUnary) :
    ComputableInPolyTime (fun x => PDQPGate.cnot (fc x) (ft x)) encγ encPDQPGate := by
  have haux : ComputableInPolyTime (fun x => (0, fc x, ft x)) encγ
      (encPair encUnary (encPair encUnary encUnary)) :=
    (const 0).prod (hc.prod ht)
  exact haux.of_enc_eq fun _ => rfl

theorem computableInPolyTime_pdqpRotPi8 {γ : Type} {encγ : γ ↪ List Bool} {ft : γ → ℕ}
    (ht : ComputableInPolyTime ft encγ encUnary) :
    ComputableInPolyTime (fun x => PDQPGate.rotPi8 (ft x)) encγ encPDQPGate := by
  have haux : ComputableInPolyTime (fun x => (1, ft x, 0)) encγ
      (encPair encUnary (encPair encUnary encUnary)) :=
    (const 1).prod (ht.prod (const 0))
  exact haux.of_enc_eq fun _ => rfl

theorem computableInPolyTime_pdqpMeasure {γ : Type} {encγ : γ ↪ List Bool} {ft : γ → ℕ}
    (ht : ComputableInPolyTime ft encγ encUnary) :
    ComputableInPolyTime (fun x => PDQPGate.measure (ft x)) encγ encPDQPGate := by
  have haux : ComputableInPolyTime (fun x => (2, ft x, 0)) encγ
      (encPair encUnary (encPair encUnary encUnary)) :=
    (const 2).prod (ht.prod (const 0))
  exact haux.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_replicateRotPi8 {γ : Type} {encγ : γ ↪ List Bool}
    (k : ℕ) {fw : γ → ℕ} (hw : ComputableInPolyTime fw encγ encUnary) :
    ComputableInPolyTime (fun p => List.replicate k (PDQPGate.rotPi8 (fw p)))
      encγ (encList encPDQPGate) := by
  induction k with
  | zero => exact const []
  | succ k ih =>
    exact (ComputableInPolyTime.cons encPDQPGate).comp
      ((computableInPolyTime_pdqpRotPi8 hw).prod ih)

private theorem computableInPolyTime_ctrlRotGates {γ : Type} {encγ : γ ↪ List Bool}
    (k : ℕ) {fc fw : γ → ℕ}
    (hc : ComputableInPolyTime fc encγ encUnary) (hw : ComputableInPolyTime fw encγ encUnary) :
    ComputableInPolyTime (fun p => ctrlRotGates (fc p) (fw p) k) encγ (encList encPDQPGate) := by
  have hsing := (ComputableInPolyTime.cons encPDQPGate).comp
    ((computableInPolyTime_pdqpCnot hc hw).prod (const []))
  have happ {f₁ f₂ : γ → List PDQPGate}
      (h₁ : ComputableInPolyTime f₁ encγ (encList encPDQPGate))
      (h₂ : ComputableInPolyTime f₂ encγ (encList encPDQPGate)) :
      ComputableInPolyTime (fun p => f₁ p ++ f₂ p) encγ (encList encPDQPGate) :=
    (listAppend encPDQPGate).comp (h₁.prod h₂)
  exact happ (happ (happ (computableInPolyTime_replicateRotPi8 k hw) hsing)
    (computableInPolyTime_replicateRotPi8 (16 - k) hw)) hsing

private theorem computableInPolyTime_ccRotPi2Gates {γ : Type} {encγ : γ ↪ List Bool}
    (pos : Bool) {fc1 fc2 fa : γ → ℕ}
    (h1 : ComputableInPolyTime fc1 encγ encUnary)
    (h2 : ComputableInPolyTime fc2 encγ encUnary)
    (ha : ComputableInPolyTime fa encγ encUnary) :
    ComputableInPolyTime (fun p => ccRotPi2Gates (fc1 p) (fc2 p) (fa p) pos)
      encγ (encList encPDQPGate) := by
  have hsing := (ComputableInPolyTime.cons encPDQPGate).comp
    ((computableInPolyTime_pdqpCnot h1 h2).prod (const []))
  have happ {f₁ f₂ : γ → List PDQPGate}
      (ha₁ : ComputableInPolyTime f₁ encγ (encList encPDQPGate))
      (ha₂ : ComputableInPolyTime f₂ encγ (encList encPDQPGate)) :
      ComputableInPolyTime (fun p => f₁ p ++ f₂ p) encγ (encList encPDQPGate) :=
    (listAppend encPDQPGate).comp (ha₁.prod ha₂)
  cases pos <;>
    exact happ (happ (happ (happ (computableInPolyTime_ctrlRotGates _ h2 ha) hsing)
      (computableInPolyTime_ctrlRotGates _ h2 ha)) hsing)
      (computableInPolyTime_ctrlRotGates _ h1 ha)

private theorem computableInPolyTime_toffoliGates {γ : Type} {encγ : γ ↪ List Bool}
    {fc1 fc2 ft fa : γ → ℕ}
    (h1 : ComputableInPolyTime fc1 encγ encUnary)
    (h2 : ComputableInPolyTime fc2 encγ encUnary)
    (ht : ComputableInPolyTime ft encγ encUnary)
    (ha : ComputableInPolyTime fa encγ encUnary) :
    ComputableInPolyTime (fun p => toffoliGates (fc1 p) (fc2 p) (ft p) (fa p))
      encγ (encList encPDQPGate) := by
  have hsing := (ComputableInPolyTime.cons encPDQPGate).comp
    ((computableInPolyTime_pdqpCnot ha ht).prod (const []))
  have happ {f₁ f₂ : γ → List PDQPGate}
      (ha₁ : ComputableInPolyTime f₁ encγ (encList encPDQPGate))
      (ha₂ : ComputableInPolyTime f₂ encγ (encList encPDQPGate)) :
      ComputableInPolyTime (fun p => f₁ p ++ f₂ p) encγ (encList encPDQPGate) :=
    (listAppend encPDQPGate).comp (ha₁.prod ha₂)
  exact happ (happ (computableInPolyTime_ccRotPi2Gates true h1 h2 ha) hsing)
    (computableInPolyTime_ccRotPi2Gates false h1 h2 ha)

/-- Polynomial-time certificate for `compileCodes`. -/
theorem computableInPolyTime_compileCodes {γ : Type} {encγ : γ ↪ List Bool}
    {fOne fScratch : γ → ℕ} {fgs : γ → List GateCode}
    (hOne : ComputableInPolyTime fOne encγ encUnary)
    (hScratch : ComputableInPolyTime fScratch encγ encUnary)
    (hgs : ComputableInPolyTime fgs encγ (encList encGateCode)) :
    ComputableInPolyTime (fun x => compileCodes (fOne x) (fScratch x) (fgs x))
      encγ (encList encPDQPGate) := by
  unfold compileCodes
  refine flatMapWithInput hgs ?_
  let encP := encPair encγ encGateCode
  have hx := fst encγ encGateCode
  have hg := snd encγ encGateCode
  have h1 := hOne.comp hx
  have hs := hScratch.comp hx
  have ht : ComputableInPolyTime (fun p : γ × GateCode => p.2.2.1) encP encUnary :=
    (fst encUnary (encList encUnary)).comp
      ((snd encBool (encPair encUnary (encList encUnary))).comp hg)
  have hcs : ComputableInPolyTime (fun p : γ × GateCode => p.2.2.2) encP (encList encUnary) :=
    (snd encUnary (encList encUnary)).comp
      ((snd encBool (encPair encUnary (encList encUnary))).comp hg)
  have hc0 := listGetDWithInput hcs (const 0) 0
  have hc1 := listGetDWithInput hcs (const 1) 0
  have hlen : ComputableInPolyTime (fun p : γ × GateCode => p.2.2.2.length) encP encUnary :=
    (by fun_prop : ComputableInPolyTime (fun l : List ℕ => l.length)
      (encList encUnary) encUnary).comp hcs
  have hbr0 : ComputableInPolyTime (fun p : γ × GateCode => [PDQPGate.cnot (fOne p.1) p.2.2.1])
      encP (encList encPDQPGate) :=
    (ComputableInPolyTime.cons encPDQPGate).comp
      ((computableInPolyTime_pdqpCnot h1 ht).prod (const []))
  have hbr1 : ComputableInPolyTime
      (fun p : γ × GateCode => [PDQPGate.cnot (p.2.2.2.getD 0 0) p.2.2.1])
      encP (encList encPDQPGate) :=
    (ComputableInPolyTime.cons encPDQPGate).comp
      ((computableInPolyTime_pdqpCnot hc0 ht).prod (const []))
  have htof := computableInPolyTime_toffoliGates hc0 hc1 ht hs
  have hres :=
    (ComputableInPolyTime.unary_beq hlen (const 0)).ite' hbr0
    ((ComputableInPolyTime.unary_beq hlen (const 1)).ite' hbr1
    ((ComputableInPolyTime.unary_beq hlen (const 2)).ite' htof (const [])))
  exact hres.of_enc_eq fun p => congrArg (encList encPDQPGate) <| by
    unfold compileGateCode
    dsimp only
    rcases p with ⟨x, b, t, cs⟩
    cases cs with
    | nil => rfl
    | cons c₁ cs' =>
      cases cs' with
      | nil => rfl
      | cons c₂ cs'' =>
        cases cs'' with
        | nil => rfl
        | cons c₃ cs''' =>
          simp [List.length_cons]

/-- Fair coin-flip gate sequence on wires `start, ..., start + R - 1`: two `R_y(π/8)` rotations
(total `R_y(π/4)`) followed by a computational-basis measurement on each wire. -/
def coinFlipGates (start R : ℕ) : List PDQPGate :=
  (List.range R).flatMap fun i => [.rotPi8 (start + i), .rotPi8 (start + i), .measure (start + i)]

theorem wellFormed_coinFlipGates {m start R : ℕ} (h : start + R ≤ m) :
    ∀ g ∈ coinFlipGates start R, g.WellFormed m := by
  intro g hg
  obtain ⟨i, hi, hgm⟩ := List.mem_flatMap.mp hg
  have hi' := List.mem_range.mp hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hgm
  rcases hgm with rfl | rfl | rfl
  · rw [PDQPGate.wellFormed_rotPi8]; omega
  · rw [PDQPGate.wellFormed_rotPi8]; omega
  · rw [PDQPGate.wellFormed_measure]; omega

/-- Measure a contiguous block of wires `start, ..., start + L - 1`. -/
def measureBlockGates (start L : ℕ) : List PDQPGate :=
  (List.range L).map fun i => .measure (start + i)

theorem wellFormed_measureBlockGates {m start L : ℕ} (h : start + L ≤ m) :
    ∀ g ∈ measureBlockGates start L, g.WellFormed m := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi' := List.mem_range.mp hi
  rw [PDQPGate.wellFormed_measure]; omega

theorem computableInPolyTime_coinFlipGates {γ : Type} {encγ : γ ↪ List Bool}
    {fStart fR : γ → ℕ}
    (hS : ComputableInPolyTime fStart encγ encUnary)
    (hR : ComputableInPolyTime fR encγ encUnary) :
    ComputableInPolyTime (fun x => coinFlipGates (fStart x) (fR x))
      encγ (encList encPDQPGate) := by
  unfold coinFlipGates
  refine flatMapWithInput (range.comp hR) ?_
  have hx := fst encγ encUnary
  have hi := snd encγ encUnary
  have hw := unary_add' (hS.comp hx) hi
  have hrot := computableInPolyTime_pdqpRotPi8 hw
  have hmeas := computableInPolyTime_pdqpMeasure hw
  exact (ComputableInPolyTime.cons encPDQPGate).comp
    (hrot.prod ((ComputableInPolyTime.cons encPDQPGate).comp
      (hrot.prod ((ComputableInPolyTime.cons encPDQPGate).comp (hmeas.prod (const []))))))

theorem computableInPolyTime_measureBlockGates {γ : Type} {encγ : γ ↪ List Bool}
    {fStart fL : γ → ℕ}
    (hS : ComputableInPolyTime fStart encγ encUnary)
    (hL : ComputableInPolyTime fL encγ encUnary) :
    ComputableInPolyTime (fun x => measureBlockGates (fStart x) (fL x))
      encγ (encList encPDQPGate) := by
  unfold measureBlockGates
  refine mapWithInput (range.comp hL) ?_
  have hx := fst encγ encUnary
  have hi := snd encγ encUnary
  exact computableInPolyTime_pdqpMeasure (unary_add' (hS.comp hx) hi)

/-- Exact action of a single fair coin flip `[.rotPi8 t, .rotPi8 t, .measure t]` on a state `ψ`
whose `t`-th qubit is `|0⟩`: produces two branches `(1/√2) • ψ` (with bit `t = false`) and
`(1/√2) • X_t ψ` (with bit `t = true`). -/
theorem evalBranches_singleCoinFlip {m t : ℕ} (ht : t < m) {ψ : Qubits m}
    (hψ0 : ∀ x : Fin m → Bool, x ⟨t, ht⟩ = true → ψ.ofLp x = 0) :
    let invSqrt2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    let ψFlip : Qubits m := WithLp.toLp 2 fun x => ψ.ofLp (Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩))
    evalBranches m [.rotPi8 t, .rotPi8 t, .measure t] ψ =
      [invSqrt2 • ψ, invSqrt2 • ψFlip] := by
  intro invSqrt2 ψFlip
  have hrot : applySingleGate m rotPi8Gate t (applySingleGate m rotPi8Gate t ψ) =
      applySingleGate m (rotGate (π / 4)) t ψ := by
    rw [applySingleGate_mul, rotPi8Gate_eq, rotGate_add]
    congr 2; ring
  have hsum_ket : ψ = ∑ x : Fin m → Bool, ψ.ofLp x • ket x := by
    ext y
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hrot_apply (y : Fin m → Bool) :
      (applySingleGate m (rotGate (π / 4)) t ψ).ofLp y =
        if y ⟨t, ht⟩ = false then invSqrt2 * ψ.ofLp y
        else invSqrt2 * ψ.ofLp (Function.update y ⟨t, ht⟩ false) := by
    have hlin : applySingleGate m (rotGate (π / 4)) t ψ =
        ∑ x : Fin m → Bool, ψ.ofLp x • applySingleGate m (rotGate (π / 4)) t (ket x) := by
      conv_lhs => rw [hsum_ket]
      simp only [applySingleGate_eq, ht, ↓reduceDIte, map_sum, map_smul]
    rw [hlin]
    simp only [applySingleGate_rotGate_ket ht (π / 4), Real.cos_pi_div_four,
      Real.sin_pi_div_four, smul_add, smul_smul]
    have hsqrt : (Real.sqrt 2 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
      field_simp; rw [Real.sq_sqrt (by norm_num)]
    have hinv : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = invSqrt2 := by
      dsimp only [invSqrt2]; rw [hsqrt]
    simp only [hinv]
    rw [Finset.sum_add_distrib, WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_sum]
    simp only [Pi.add_apply, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      ket_apply]
    have h1 : (∑ x : Fin m → Bool, ψ.ofLp x * invSqrt2 * if y = x then 1 else 0) =
        invSqrt2 * ψ.ofLp y := by
      simp [mul_comm]
    have h2 : (∑ x : Fin m → Bool,
          ψ.ofLp x * (if x ⟨t, ht⟩ = true then -invSqrt2 else invSqrt2) *
            if y = Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩) then 1 else 0) =
        (if y ⟨t, ht⟩ = false then -invSqrt2 * ψ.ofLp (Function.update y ⟨t, ht⟩ true)
        else invSqrt2 * ψ.ofLp (Function.update y ⟨t, ht⟩ false)) := by
      let y' := Function.update y ⟨t, ht⟩ (!y ⟨t, ht⟩)
      have hiff (x : Fin m → Bool) :
          (y = Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩)) ↔ x = y' := by
        constructor
        · intro h; funext j
          by_cases hj : j = ⟨t, ht⟩
          · subst hj; have := congrFun h ⟨t, ht⟩; simp only [Function.update_self] at this
            simp only [y', Function.update_self, this, Bool.not_not]
          · have := congrFun h j; rw [Function.update_of_ne hj] at this
            simp only [y', Function.update_of_ne hj, this]
        · intro h; subst h; funext j
          by_cases hj : j = ⟨t, ht⟩
          · subst hj; simp [y']
          · simp [y', Function.update_of_ne hj]
      simp_rw [hiff, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, y', Function.update_self]
      cases hy : y ⟨t, ht⟩ <;> simp [mul_comm]
    rw [h1, h2]
    cases hy : y ⟨t, ht⟩
    · have hzero := hψ0 (Function.update y ⟨t, ht⟩ true) (Function.update_self _ _ _)
      simp [hzero]
    · have hzero := hψ0 y hy
      simp [hzero]
  simp only [evalBranches_rotPi8, evalBranches_measure, evalBranches_nil, hrot]
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)
  · ext y
    simp only [projBit_apply, ht, ↓reduceDIte, hrot_apply, PiLp.smul_apply, smul_eq_mul]
    cases hy : y ⟨t, ht⟩
    · simp
    · simp [hψ0 y hy]
  · ext y
    simp only [projBit_apply, ht, ↓reduceDIte, hrot_apply, PiLp.smul_apply, smul_eq_mul, ψFlip]
    cases hy : y ⟨t, ht⟩
    · simp [hψ0 (Function.update y ⟨t, ht⟩ true) (Function.update_self _ _ _)]
    · simp

private theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Exact sum over all `2^R` branches of `coinFlipGates start R`: each coin outcome
`r : Fin R → Bool` scales `ψ` by `(1/√2)^R` and sets wires `start .. start + R - 1` to `r`. -/
theorem sum_map_evalBranches_coinFlipGates {m start R : ℕ} (h : start + R ≤ m) {ψ : Qubits m}
    (hψ0 : ∀ i : Fin R, ∀ x : Fin m → Bool, x ⟨start + i.val, by omega⟩ = true → ψ.ofLp x = 0)
    (F : Qubits m → ℝ) :
    ((evalBranches m (coinFlipGates start R) ψ).map F).sum =
      ∑ r : Fin R → Bool, F ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ R •
        WithLp.toLp 2 fun x : Fin m → Bool =>
          if ∀ i : Fin R, x ⟨start + i.val, by omega⟩ = r i then
            ψ.ofLp (fun j => if start ≤ j.val ∧ j.val < start + R then false else x j)
          else 0) := by
  induction R generalizing F with
  | zero =>
    have h0 : (∑ r : Fin 0 → Bool, F ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 0 •
        WithLp.toLp 2 fun x : Fin m → Bool =>
          if ∀ i : Fin 0, x ⟨start + i.val, by omega⟩ = r i then
            ψ.ofLp (fun j => if start ≤ j.val ∧ j.val < start + 0 then false else x j)
          else 0)) = F ψ := by
      rw [Fintype.sum_unique]
      congr 1; rw [pow_zero, one_smul]; ext x
      simp only [IsEmpty.forall_iff, ↓reduceIte]
      exact congrArg ψ.ofLp (funext fun j => by
        split_ifs with hj
        · omega
        · rfl)
    simpa [coinFlipGates] using h0.symm
  | succ R ih =>
    have hR : start + R ≤ m := by omega
    have ht : start + R < m := by omega
    have hsplit : coinFlipGates start (R + 1) =
        coinFlipGates start R ++
          [.rotPi8 (start + R), .rotPi8 (start + R), .measure (start + R)] := by
      simp [coinFlipGates, List.range_succ, List.flatMap_append]
    rw [hsplit, evalBranches_append, List.map_flatMap, list_sum_flatMap]
    rw [ih hR (fun i => hψ0 i.castSucc)]
    have hstep (r : Fin R → Bool) :
        ((evalBranches m [.rotPi8 (start + R), .rotPi8 (start + R), .measure (start + R)]
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ R •
            WithLp.toLp 2 fun x : Fin m → Bool =>
              if ∀ i : Fin R, x ⟨start + i.val, by omega⟩ = r i then
                ψ.ofLp (fun j => if start ≤ j.val ∧ j.val < start + R then false else x j)
              else 0)).map F).sum =
        ∑ b : Bool, F ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (R + 1) •
          WithLp.toLp 2 fun x : Fin m → Bool =>
            if ∀ i : Fin (R + 1), x ⟨start + i.val, by omega⟩ =
                Fin.snoc (α := fun _ => Bool) r b i then
              ψ.ofLp (fun j => if start ≤ j.val ∧ j.val < start + (R + 1) then false else x j)
            else 0) := by
      have hzero : ∀ x : Fin m → Bool, x ⟨start + R, ht⟩ = true →
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ R •
            WithLp.toLp 2 fun x : Fin m → Bool =>
              if ∀ i : Fin R, x ⟨start + i.val, by omega⟩ = r i then
                ψ.ofLp (fun j => if start ≤ j.val ∧ j.val < start + R then false else x j)
              else 0).ofLp x = 0 := by
        intro x hx
        simp only [PiLp.smul_apply, smul_eq_mul]
        split_ifs
        · have := hψ0 ⟨R, Nat.lt_succ_self R⟩
            (fun j => if start ≤ j.val ∧ j.val < start + R then false else x j) (by simp [hx])
          rw [this, mul_zero]
        · simp
      rw [evalBranches_singleCoinFlip ht hzero]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Fintype.sum_bool]
      have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ R =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (R + 1) := by rw [pow_succ']
      refine (congrArg₂ (· + ·) ?_ ?_).trans (add_comm _ _)
      · congr 1
        rw [smul_smul, hpow]
        ext x
        simp only [PiLp.smul_apply, smul_eq_mul]
        congr 1
        by_cases hall : ∀ i : Fin (R + 1),
            x ⟨start + i.val, by omega⟩ = Fin.snoc (α := fun _ => Bool) r false i
        · have hallR : ∀ i : Fin R, x ⟨start + i.val, by omega⟩ = r i := fun i => by
            simpa [Fin.snoc_castSucc] using hall i.castSucc
          have hxR : x ⟨start + R, ht⟩ = false := by
            simpa [Fin.snoc_last] using hall (Fin.last R)
          rw [ite_eq_left_of_eq_true _ _ (eq_true hallR), ite_eq_left_of_eq_true _ _ (eq_true hall)]
          exact congrArg ψ.ofLp (funext fun j => by
            split_ifs with h1 h2
            · rfl
            · omega
            · have hj : j = ⟨start + R, ht⟩ := Fin.ext (show j.val = start + R by omega)
              rw [hj, hxR]
            · rfl)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
          split_ifs with hallR
          · have hxR : x ⟨start + R, ht⟩ = true := by
              by_contra hne
              have hf : x ⟨start + R, ht⟩ = false := Bool.eq_false_iff.mpr hne
              apply hall; intro i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simpa [Fin.snoc_last] using hf
              · simpa [Fin.snoc_castSucc] using hallR j
            exact hψ0 ⟨R, Nat.lt_succ_self R⟩ _ (by simp [hxR])
          · rfl
      · congr 1
        ext x
        simp only [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, hpow]
        congr 1
        by_cases hall : ∀ i : Fin (R + 1),
            x ⟨start + i.val, by omega⟩ = Fin.snoc (α := fun _ => Bool) r true i
        · have hallR : ∀ i : Fin R, x ⟨start + i.val, by omega⟩ = r i := fun i => by
            simpa [Fin.snoc_castSucc] using hall i.castSucc
          have hxR : x ⟨start + R, ht⟩ = true := by
            simpa [Fin.snoc_last] using hall (Fin.last R)
          have hall_upd : ∀ i : Fin R,
              Function.update x ⟨start + R, ht⟩ (!x ⟨start + R, ht⟩) ⟨start + i.val, by omega⟩ =
                r i := fun i => by
            rw [Function.update_of_ne (show (⟨start + i.val, _⟩ : Fin m) ≠ ⟨start + R, ht⟩ from
              Fin.ne_of_val_ne (show start + i.val ≠ start + R by omega))]
            exact hallR i
          rw [ite_eq_left_of_eq_true _ _ (eq_true hall_upd),
            ite_eq_left_of_eq_true _ _ (eq_true hall)]
          exact congrArg ψ.ofLp (funext fun j => by
            split_ifs with h1 h2
            · rfl
            · omega
            · have hj : j = ⟨start + R, ht⟩ := Fin.ext (show j.val = start + R by omega)
              subst hj; simp [hxR]
            · rw [Function.update_of_ne (show j ≠ ⟨start + R, ht⟩ from
                Fin.ne_of_val_ne (show j.val ≠ start + R by omega))])
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
          split_ifs with hall_upd
          · have hallR : ∀ i : Fin R, x ⟨start + i.val, by omega⟩ = r i := fun i => by
              have hi := hall_upd i
              rwa [Function.update_of_ne (show (⟨start + i.val, _⟩ : Fin m) ≠ ⟨start + R, ht⟩ from
                Fin.ne_of_val_ne (show start + i.val ≠ start + R by omega))] at hi
            have hxR : x ⟨start + R, ht⟩ = false := by
              by_contra hne
              have ht' : x ⟨start + R, ht⟩ = true := by cases hx : x ⟨start + R, ht⟩ <;> simp_all
              apply hall; intro i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simpa [Fin.snoc_last] using ht'
              · simpa [Fin.snoc_castSucc] using hallR j
            exact hψ0 ⟨R, Nat.lt_succ_self R⟩ _ (by simp [hxR])
          · rfl
    simp_rw [hstep]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (R + 1) => Bool)) _ _ fun _ => rfl

/-- Exact sum over all `2^L` measurement branches of `measureBlockGates start L`. -/
theorem sum_map_evalBranches_measureBlockGates {m start L : ℕ} (h : start + L ≤ m)
    (ψ : Qubits m) (F : Qubits m → ℝ) :
    ((evalBranches m (measureBlockGates start L) ψ).map F).sum =
      ∑ y : Fin L → Bool, F (WithLp.toLp 2 fun x : Fin m → Bool =>
        if ∀ i : Fin L, x ⟨start + i.val, by omega⟩ = y i then ψ.ofLp x else 0) := by
  induction L generalizing F with
  | zero =>
    simp [measureBlockGates]
  | succ L ih =>
    have hL : start + L ≤ m := by omega
    have ht : start + L < m := by omega
    have hsplit : measureBlockGates start (L + 1) =
        measureBlockGates start L ++ [.measure (start + L)] := by
      simp [measureBlockGates, List.range_succ]
    rw [hsplit, evalBranches_append, List.map_flatMap, list_sum_flatMap, ih hL]
    have hstep (y : Fin L → Bool) :
        ((evalBranches m [.measure (start + L)]
          (WithLp.toLp 2 fun x : Fin m → Bool =>
            if ∀ i : Fin L, x ⟨start + i.val, by omega⟩ = y i then ψ.ofLp x else 0)).map F).sum =
        ∑ b : Bool, F (WithLp.toLp 2 fun x : Fin m → Bool =>
          if ∀ i : Fin (L + 1), x ⟨start + i.val, by omega⟩ =
              Fin.snoc (α := fun _ => Bool) y b i then
            ψ.ofLp x else 0) := by
      have hbranch (b : Bool) :
          projBit m (start + L) b
            (WithLp.toLp 2 fun x : Fin m → Bool =>
              if ∀ i : Fin L, x ⟨start + i.val, by omega⟩ = y i then ψ.ofLp x else 0) =
          WithLp.toLp 2 fun x : Fin m → Bool =>
            if ∀ i : Fin (L + 1), x ⟨start + i.val, by omega⟩ =
                Fin.snoc (α := fun _ => Bool) y b i then
              ψ.ofLp x else 0 := by
        ext x
        simp only [projBit_apply, ht, ↓reduceDIte]
        by_cases hall : ∀ i : Fin (L + 1),
            x ⟨start + i.val, by omega⟩ = Fin.snoc (α := fun _ => Bool) y b i
        · have hallL : ∀ i : Fin L, x ⟨start + i.val, by omega⟩ = y i := fun i => by
            simpa [Fin.snoc_castSucc] using hall i.castSucc
          have hxL : x ⟨start + L, ht⟩ = b := by
            simpa [Fin.snoc_last] using hall (Fin.last L)
          simp [hall, hallL, hxL]
        · simp only [hall, ↓reduceIte]
          split_ifs with h1 h2
          · exfalso; apply hall; intro i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simpa [Fin.snoc_last] using h1
            · simpa [Fin.snoc_castSucc] using h2 j
          · rfl
          · rfl
      simp only [evalBranches_measure, evalBranches_nil, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Fintype.sum_bool,
        hbranch]
      exact add_comm _ _
    simp_rw [hstep]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (L + 1) => Bool)) _ _ fun _ => rfl

end Papers.arxiv_2403_02543
