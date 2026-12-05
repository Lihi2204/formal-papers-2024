module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, "Quantum
   Threshold is Powerful", arXiv:2411.04953, https://arxiv.org/abs/2411.04953. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Multi-Qubit Quantum Gates and Gate Sets

This module defines the multi-qubit quantum gates and gate sets studied in Daniel Grier and
Jackson Morris, *"Quantum Threshold is Powerful"* (`arXiv:2411.04953`, Section 2.1,
`main.tex:157-227`), built directly on `Cslib.Quantum` from `CslibFrontier`.

## Main definitions

* Bitstring utilities: `hammingWeight`, `initBits`, `tailBits`, `snocBit`, `consBit`.
* Multi-qubit gates: `boolFuncGateRight`, `boolFuncGateLeft`, `phaseGate`, `genToffoli`,
  `thresholdGate`, `fanoutGate`, `parityGate`, `modGate`, `modResidueGate`,
  `IsParityRestricted`, `parityRestrictedGate`.
* Gate sets & adjoint closure: `singleQubitGates`, `qncGates`, `qacGates`, `qtcGates`,
  `qncWfGates`, `qacWfGates`, `qtcWfGates`, `qncModGates`, `qacModGates`,
  `qncParityRestrictedGates`, `qacParityRestrictedGates`, `qncParityFamilyGates`,
  `qacParityFamilyGates`, `StarClosed`.

## Main results

* `phaseKickback_boolFuncGateLeft`: phase-kickback realization of `phaseGate f` from
  `boolFuncGateLeft f` on a `|-⟩` ancilla (`main.tex:190-194`).
* `threshold_top_eq_and`: `thresholdGate n n` computes the `n`-ary `AND` (`main.tex:188`).
* `starClosed_*`: all standard gate sets are closed under adjoints.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix Finset

/-! ### Bitstring Utilities -/

/-- The Hamming weight `|x|` of a bitstring `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

theorem hammingWeight_eq {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (Finset.univ.filter fun i : Fin n => x i = true).card := by
  simp [hammingWeight]

theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  simpa [hammingWeight] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i = true)

@[simp]
theorem hammingWeight_false (n : ℕ) : hammingWeight (fun _ : Fin n => false) = 0 := by
  simp [hammingWeight]

@[simp]
theorem hammingWeight_true (n : ℕ) : hammingWeight (fun _ : Fin n => true) = n := by
  simp [hammingWeight]

theorem hammingWeight_eq_zero_iff {n : ℕ} {x : Fin n → Bool} :
    hammingWeight x = 0 ↔ x = fun _ => false := by
  simp only [hammingWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, Bool.not_eq_true, funext_iff]

theorem hammingWeight_eq_n_iff {n : ℕ} {x : Fin n → Bool} :
    hammingWeight x = n ↔ x = fun _ => true := by
  rw [hammingWeight]
  constructor
  · intro h
    have hcard : (Finset.univ : Finset (Fin n)).card ≤
        (Finset.univ.filter fun j : Fin n => x j = true).card := by
      simp [h]
    have hEq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Finset.univ) hcard
    funext i
    have hi : i ∈ Finset.univ.filter (fun j : Fin n => x j = true) := by
      rw [hEq]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  · rintro rfl; simp

/-- Restrict `Fin (n + 1) → Bool` to the first `n` bits (`Fin.castSucc`). -/
def initBits {n : ℕ} (x : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => x i.castSucc

/-- Restrict `Fin (n + 1) → Bool` to the last `n` bits (`Fin.succ`). -/
def tailBits {n : ℕ} (x : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => x i.succ

/-- Concatenate `x : Fin n → Bool` with a trailing bit `b` at `Fin.last n`. -/
def snocBit {n : ℕ} (x : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  Fin.snoc x b

/-- Concatenate a leading bit `b` at `0` with `x : Fin n → Bool`. -/
def consBit {n : ℕ} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons b x

@[simp]
theorem initBits_apply {n : ℕ} (x : Fin (n + 1) → Bool) (i : Fin n) :
    initBits x i = x i.castSucc := by
  simp [initBits]

@[simp]
theorem tailBits_apply {n : ℕ} (x : Fin (n + 1) → Bool) (i : Fin n) :
    tailBits x i = x i.succ := by
  simp [tailBits]

theorem snocBit_apply {n : ℕ} (x : Fin n → Bool) (b : Bool) (i : Fin (n + 1)) :
    snocBit x b i = Fin.snoc (α := fun _ => Bool) x b i := by
  simp [snocBit]

theorem consBit_apply {n : ℕ} (b : Bool) (x : Fin n → Bool) (i : Fin (n + 1)) :
    consBit b x i = Fin.cons (α := fun _ => Bool) b x i := by
  simp [consBit]

@[simp]
theorem initBits_snocBit {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    initBits (snocBit x b) = x := by
  funext i
  simp [initBits, snocBit, Fin.snoc_castSucc]

@[simp]
theorem snocBit_last {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    snocBit x b (Fin.last n) = b := by
  simp [snocBit]

@[simp]
theorem tailBits_consBit {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    tailBits (consBit b x) = x := by
  funext i
  simp [tailBits, consBit]

@[simp]
theorem consBit_zero {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    consBit b x 0 = b := by
  simp [consBit]

theorem snocBit_initBits_last {n : ℕ} (x : Fin (n + 1) → Bool) :
    snocBit (initBits x) (x (Fin.last n)) = x := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [snocBit]
  · intro j; simp [snocBit, initBits]

theorem consBit_zero_tailBits {n : ℕ} (x : Fin (n + 1) → Bool) :
    consBit (x 0) (tailBits x) = x := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [consBit]
  · intro j; simp [consBit, tailBits]

/-! ### Multi-Qubit Gates (`main.tex:157-225`) -/

private theorem star_ofInvolutive {k : ℕ} (g : (Fin k → Bool) → Fin k → Bool)
    (hg : Function.Involutive g) :
    star (Gate.ofInvolutive g hg) = Gate.ofInvolutive g hg := by
  apply Subtype.ext
  ext y x
  change (star (Gate.ofInvolutive g hg : Matrix _ _ ℂ)) y x = _
  rw [Matrix.star_apply, Gate.ofInvolutive, Gate.ofPerm_apply, Gate.ofPerm_apply]
  have hiff : x = (hg.toPerm g) y ↔ y = (hg.toPerm g) x := by
    simp only [Function.Involutive.coe_toPerm]
    exact ⟨fun h => by rw [h, hg y], fun h => by rw [h, hg x]⟩
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

/-- Boolean oracle gate `|x, b⟩ ↦ |x, b ⊕ f(x)⟩` with target at `Fin.last n`. -/
noncomputable def boolFuncGateRight {n : ℕ} (f : (Fin n → Bool) → Bool) : Gate (n + 1) :=
  Gate.ofInvolutive (fun x => Function.update x (Fin.last n) (x (Fin.last n) ^^ f (initBits x)))
    fun x => by
      have hinit : initBits (Function.update x (Fin.last n)
          (x (Fin.last n) ^^ f (initBits x))) = initBits x := by
        funext i
        simp [initBits, Fin.castSucc_ne_last]
      funext i
      by_cases hi : i = Fin.last n
      · subst hi
        simp [hinit]
      · simp [hi]

theorem boolFuncGateRight_apply {n : ℕ} (f : (Fin n → Bool) → Bool)
    (y x : Fin (n + 1) → Bool) :
    (boolFuncGateRight f : Matrix _ _ ℂ) y x =
      if y = Function.update x (Fin.last n) (x (Fin.last n) ^^ f (initBits x)) then 1 else 0 :=
  Gate.ofPerm_apply _ y x

theorem eval_boolFuncGateRight_ket {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) (b : Bool) :
    unitaryEquiv (boolFuncGateRight f) (ket (snocBit x b)) =
      ket (snocBit x (b ^^ f x)) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  have hrow : ∀ z : Fin (n + 1) → Bool,
      (boolFuncGateRight f : Matrix _ _ ℂ) y z * (ket (snocBit x b)).ofLp z =
        if z = snocBit x b then (boolFuncGateRight f : Matrix _ _ ℂ) y (snocBit x b) else 0 := by
    intro z
    by_cases hz : z = snocBit x b
    · subst hz; simp
    · simp [hz]
  rw [Finset.sum_congr rfl fun z _ => hrow z, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), boolFuncGateRight_apply, ket_apply]
  have hupd : Function.update (snocBit x b) (Fin.last n)
      (snocBit x b (Fin.last n) ^^ f (initBits (snocBit x b))) = snocBit x (b ^^ f x) := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp [Fin.castSucc_ne_last, snocBit]
  rw [hupd]

theorem star_boolFuncGateRight {n : ℕ} (f : (Fin n → Bool) → Bool) :
    star (boolFuncGateRight f) = boolFuncGateRight f :=
  star_ofInvolutive _ _

/-- Boolean oracle gate `|b, x⟩ ↦ |b ⊕ f(x), x⟩` with target at wire `0`. -/
noncomputable def boolFuncGateLeft {n : ℕ} (f : (Fin n → Bool) → Bool) : Gate (n + 1) :=
  Gate.ofInvolutive (fun x => Function.update x 0 (x 0 ^^ f (tailBits x)))
    fun x => by
      have htail : tailBits (Function.update x 0 (x 0 ^^ f (tailBits x))) = tailBits x := by
        funext i
        simp [tailBits, Fin.succ_ne_zero]
      funext i
      by_cases hi : i = 0
      · subst hi
        simp [htail]
      · simp [hi]

theorem boolFuncGateLeft_apply {n : ℕ} (f : (Fin n → Bool) → Bool)
    (y x : Fin (n + 1) → Bool) :
    (boolFuncGateLeft f : Matrix _ _ ℂ) y x =
      if y = Function.update x 0 (x 0 ^^ f (tailBits x)) then 1 else 0 :=
  Gate.ofPerm_apply _ y x

theorem eval_boolFuncGateLeft_ket {n : ℕ} (f : (Fin n → Bool) → Bool)
    (b : Bool) (x : Fin n → Bool) :
    unitaryEquiv (boolFuncGateLeft f) (ket (consBit b x)) =
      ket (consBit (b ^^ f x) x) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  have hrow : ∀ z : Fin (n + 1) → Bool,
      (boolFuncGateLeft f : Matrix _ _ ℂ) y z * (ket (consBit b x)).ofLp z =
        if z = consBit b x then (boolFuncGateLeft f : Matrix _ _ ℂ) y (consBit b x) else 0 := by
    intro z
    by_cases hz : z = consBit b x
    · subst hz; simp
    · simp [hz]
  rw [Finset.sum_congr rfl fun z _ => hrow z, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), boolFuncGateLeft_apply, ket_apply]
  have hupd : Function.update (consBit b x) 0
      (consBit b x 0 ^^ f (tailBits (consBit b x))) = consBit (b ^^ f x) x := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [Fin.succ_ne_zero, consBit]
  rw [hupd]

theorem star_boolFuncGateLeft {n : ℕ} (f : (Fin n → Bool) → Bool) :
    star (boolFuncGateLeft f) = boolFuncGateLeft f :=
  star_ofInvolutive _ _

/-- Diagonal phase gate `V_f |x⟩ = (-1)^{f(x)} |x⟩` (`main.tex:190-194`). -/
noncomputable def phaseGate {n : ℕ} (f : (Fin n → Bool) → Bool) : Gate n :=
  ⟨Matrix.diagonal (fun x => if f x then (-1 : ℂ) else 1), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    ext y x
    simp only [diagonal_apply, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, Pi.star_apply]
      cases f y <;> simp
    · simp [hyx]⟩

theorem phaseGate_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (y x : Fin n → Bool) :
    (phaseGate f : Matrix _ _ ℂ) y x = if y = x then (if f x then -1 else 1) else 0 := by
  change Matrix.diagonal (fun z => if f z then (-1 : ℂ) else 1) y x = _
  by_cases h : y = x
  · subst h; simp
  · simp [h]

theorem eval_phaseGate_ket {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    unitaryEquiv (phaseGate f) (ket x) = (if f x then (-1 : ℂ) else 1) • ket x := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hrow : ∀ z : Fin n → Bool,
      (phaseGate f : Matrix _ _ ℂ) y z * (ket x).ofLp z =
        if z = x then (phaseGate f : Matrix _ _ ℂ) y x else 0 := by
    intro z
    by_cases hz : z = x
    · subst hz; simp
    · simp [hz]
  rw [Finset.sum_congr rfl fun z _ => hrow z, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), phaseGate_apply, ket_apply]
  split_ifs <;> simp

theorem star_phaseGate {n : ℕ} (f : (Fin n → Bool) → Bool) :
    star (phaseGate f) = phaseGate f := by
  apply Subtype.ext
  ext y x
  change (star (phaseGate f : Matrix _ _ ℂ)) y x = (phaseGate f : Matrix _ _ ℂ) y x
  rw [Matrix.star_apply, phaseGate_apply, phaseGate_apply]
  by_cases h : x = y
  · subst h
    simp only [↓reduceIte]
    cases f x <;> simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

/-- Phase kickback (`main.tex:190-194`): applying `boolFuncGateLeft f` to `|-⟩ ⊗ |x⟩`
produces `(-1)^{f(x)} |-⟩ ⊗ |x⟩`. -/
theorem phaseKickback_boolFuncGateLeft {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) :
    unitaryEquiv (boolFuncGateLeft f)
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (consBit false x) - ket (consBit true x))) =
      (if f x then (-1 : ℂ) else 1) •
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (consBit false x) - ket (consBit true x))) := by
  rw [map_smul, map_sub, eval_boolFuncGateLeft_ket, eval_boolFuncGateLeft_ket]
  cases hfx : f x
  · simp
  · simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, ↓reduceIte, neg_one_smul]
    rw [← smul_neg, neg_sub]

/-- The generalized Toffoli gate `∧_n` on `n + 1` qubits (`definition:gen-toffoli`,
`main.tex:169-174`): `∧_n |x_1, ..., x_n, b⟩ = |x_1, ..., x_n, (x_1 ∧ ... ∧ x_n) ⊕ b⟩`. -/
noncomputable def genToffoli (n : ℕ) : Gate (n + 1) :=
  boolFuncGateRight (fun x => decide (∀ i : Fin n, x i = true))

theorem eval_genToffoli_ket (n : ℕ) (x : Fin n → Bool) (b : Bool) :
    unitaryEquiv (genToffoli n) (ket (snocBit x b)) =
      ket (snocBit x (b ^^ decide (∀ i : Fin n, x i = true))) :=
  eval_boolFuncGateRight_ket _ x b

theorem genToffoli_apply (n : ℕ) (y x : Fin (n + 1) → Bool) :
    (genToffoli n : Matrix _ _ ℂ) y x =
      if y = Function.update x (Fin.last n)
          (x (Fin.last n) ^^ decide (∀ i : Fin n, initBits x i = true))
      then 1 else 0 :=
  boolFuncGateRight_apply _ y x

/-- The quantum Threshold gate `Th_{n, k}` on `n + 1` qubits (`definition:threshold-gate`,
`main.tex:176-181`): `Th_{n, k} |b⟩|x⟩ = |b ⊕ I_{|x| ≥ k}⟩|x⟩`. -/
noncomputable def thresholdGate (n k : ℕ) : Gate (n + 1) :=
  boolFuncGateLeft (fun x => decide (k ≤ hammingWeight x))

theorem eval_thresholdGate_ket (n k : ℕ) (b : Bool) (x : Fin n → Bool) :
    unitaryEquiv (thresholdGate n k) (ket (consBit b x)) =
      ket (consBit (b ^^ decide (k ≤ hammingWeight x)) x) :=
  eval_boolFuncGateLeft_ket _ b x

theorem thresholdGate_apply (n k : ℕ) (y x : Fin (n + 1) → Bool) :
    (thresholdGate n k : Matrix _ _ ℂ) y x =
      if y = Function.update x 0 (x 0 ^^ decide (k ≤ hammingWeight (tailBits x)))
      then 1 else 0 :=
  boolFuncGateLeft_apply _ y x

/-- When `k = n`, the threshold predicate `n ≤ |x|` coincides with the `n`-ary `AND` predicate
(`main.tex:188`). -/
theorem threshold_top_eq_and {n : ℕ} (x : Fin n → Bool) :
    decide (n ≤ hammingWeight x) = decide (∀ i : Fin n, x i = true) := by
  have hiff : n ≤ hammingWeight x ↔ ∀ i : Fin n, x i = true := by
    constructor
    · intro h
      have heq : hammingWeight x = n := le_antisymm (hammingWeight_le x) h
      rw [hammingWeight_eq_n_iff] at heq
      intro i; rw [heq]
    · intro h
      have heq : x = fun _ => true := funext h
      rw [heq, hammingWeight_true]
  exact Bool.eq_iff_iff.mpr (by simpa using hiff)

/-- The quantum Fanout gate `F_n` on `n + 1` qubits (`definition:fanout`, `main.tex:74, 197-202`):
`F_n |b, x_1, ..., x_n⟩ = |b, x_1 ⊕ b, ..., x_n ⊕ b⟩`. -/
noncomputable def fanoutGate (n : ℕ) : Gate (n + 1) :=
  Gate.ofInvolutive (fun x i => if i = 0 then x 0 else x i ^^ x 0) fun x => by
    funext i
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]

theorem fanoutGate_apply (n : ℕ) (y x : Fin (n + 1) → Bool) :
    (fanoutGate n : Matrix _ _ ℂ) y x =
      if y = (fun i => if i = 0 then x 0 else x i ^^ x 0) then 1 else 0 :=
  Gate.ofPerm_apply _ y x

theorem eval_fanoutGate_ket (n : ℕ) (b : Bool) (x : Fin n → Bool) :
    unitaryEquiv (fanoutGate n) (ket (consBit b x)) =
      ket (consBit b (fun i => x i ^^ b)) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  have hrow : ∀ z : Fin (n + 1) → Bool,
      (fanoutGate n : Matrix _ _ ℂ) y z * (ket (consBit b x)).ofLp z =
        if z = consBit b x then (fanoutGate n : Matrix _ _ ℂ) y (consBit b x) else 0 := by
    intro z
    by_cases hz : z = consBit b x
    · subst hz; simp
    · simp [hz]
  rw [Finset.sum_congr rfl fun z _ => hrow z, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), fanoutGate_apply, ket_apply]
  have heq : (fun i : Fin (n + 1) =>
      if i = 0 then consBit b x 0 else consBit b x i ^^ consBit b x 0) =
      consBit b (fun i => x i ^^ b) := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp [Fin.succ_ne_zero, consBit]
  rw [heq]

theorem star_fanoutGate (n : ℕ) : star (fanoutGate n) = fanoutGate n :=
  star_ofInvolutive _ _

/-- The quantum Parity gate `P_n` on `n + 1` qubits (`main.tex:80`):
`P_n |b, x_1, ..., x_n⟩ = |b ⊕ (x_1 ⊕ ... ⊕ x_n), x_1, ..., x_n⟩`. -/
noncomputable def parityGate (n : ℕ) : Gate (n + 1) :=
  boolFuncGateLeft (fun x => decide (hammingWeight x % 2 = 1))

theorem eval_parityGate_ket (n : ℕ) (b : Bool) (x : Fin n → Bool) :
    unitaryEquiv (parityGate n) (ket (consBit b x)) =
      ket (consBit (b ^^ decide (hammingWeight x % 2 = 1)) x) :=
  eval_boolFuncGateLeft_ket _ b x

/-- The quantum `MOD_{n, m}` gate (`main.tex:206-210`):
`MOD_{n, m} |x_1, ..., x_n, b⟩ = |x_1, ..., x_n, Mod_{n, m}(x) ⊕ b⟩` where
`Mod_{n, m}(x) = 1` iff `m ∣ |x|`. -/
noncomputable def modGate (n m : ℕ) : Gate (n + 1) :=
  boolFuncGateRight (fun x => decide (m ∣ hammingWeight x))

theorem eval_modGate_ket (n m : ℕ) (x : Fin n → Bool) (b : Bool) :
    unitaryEquiv (modGate n m) (ket (snocBit x b)) =
      ket (snocBit x (b ^^ decide (m ∣ hammingWeight x))) :=
  eval_boolFuncGateRight_ket _ x b

/-- The shifted quantum `MOD_{n, m, ℓ}` gate (`main.tex:211-215`):
`MOD_{n, m, ℓ} |b, x⟩ = |b ⊕ Mod_{n, m, ℓ}(x), x⟩` where `Mod_{n, m, ℓ}(x) = 1` iff
`|x| ≡ ℓ (mod m)`. -/
noncomputable def modResidueGate (n m ℓ : ℕ) : Gate (n + 1) :=
  boolFuncGateLeft (fun x => decide (hammingWeight x % m = ℓ % m))

theorem eval_modResidueGate_ket (n m ℓ : ℕ) (b : Bool) (x : Fin n → Bool) :
    unitaryEquiv (modResidueGate n m ℓ) (ket (consBit b x)) =
      ket (consBit (b ^^ decide (hammingWeight x % m = ℓ % m)) x) :=
  eval_boolFuncGateLeft_ket _ b x

/-- A set `S ⊆ {0, 1}^n` is *parity-restricted* if all elements of `S` have the same Hamming
weight modulo `2` (`main.tex:218`). -/
def IsParityRestricted {n : ℕ} (S : Finset (Fin n → Bool)) : Prop :=
  ∀ s₁ ∈ S, ∀ s₂ ∈ S, hammingWeight s₁ % 2 = hammingWeight s₂ % 2

/-- The parity-restricted phase gate `U_S |x⟩ = (-1)^{I_S(x)} |x⟩`
(`definition:parity_restricted_gates`, `main.tex:219-225`). -/
noncomputable def parityRestrictedGate {n : ℕ} (S : Finset (Fin n → Bool)) : Gate n :=
  phaseGate (fun x => decide (x ∈ S))

theorem isParityRestricted_iff {n : ℕ} {S : Finset (Fin n → Bool)} :
    IsParityRestricted S ↔
      ∀ s₁ ∈ S, ∀ s₂ ∈ S, hammingWeight s₁ % 2 = hammingWeight s₂ % 2 :=
  Iff.rfl

theorem parityRestrictedGate_apply {n : ℕ} (S : Finset (Fin n → Bool)) (y x : Fin n → Bool) :
    (parityRestrictedGate S : Matrix _ _ ℂ) y x =
      if y = x then (if x ∈ S then -1 else 1) else 0 := by
  simpa [parityRestrictedGate] using phaseGate_apply (fun z => decide (z ∈ S)) y x

theorem parityGate_apply (n : ℕ) (y x : Fin (n + 1) → Bool) :
    (parityGate n : Matrix _ _ ℂ) y x =
      if y = Function.update x 0 (x 0 ^^ decide (hammingWeight (tailBits x) % 2 = 1))
      then 1 else 0 :=
  boolFuncGateLeft_apply _ y x

theorem modGate_apply (n m : ℕ) (y x : Fin (n + 1) → Bool) :
    (modGate n m : Matrix _ _ ℂ) y x =
      if y = Function.update x (Fin.last n)
          (x (Fin.last n) ^^ decide (m ∣ hammingWeight (initBits x)))
      then 1 else 0 :=
  boolFuncGateRight_apply _ y x

theorem modResidueGate_apply (n m ℓ : ℕ) (y x : Fin (n + 1) → Bool) :
    (modResidueGate n m ℓ : Matrix _ _ ℂ) y x =
      if y = Function.update x 0 (x 0 ^^ decide (hammingWeight (tailBits x) % m = ℓ % m))
      then 1 else 0 :=
  boolFuncGateLeft_apply _ y x

theorem eval_parityRestrictedGate_ket {n : ℕ} (S : Finset (Fin n → Bool))
    (x : Fin n → Bool) :
    unitaryEquiv (parityRestrictedGate S) (ket x) =
      (if x ∈ S then (-1 : ℂ) else 1) • ket x := by
  simpa [parityRestrictedGate] using eval_phaseGate_ket (fun y => decide (y ∈ S)) x

/-! ### Standard Gate Sets -/

/-- All single-qubit unitary gates. -/
def singleQubitGates : Set (Σ k, Gate k) :=
  {g | g.1 = 1}

/-- All one- and two-qubit unitary gates (the `QNC` basis, `main.tex:162`). -/
def qncGates : Set (Σ k, Gate k) :=
  {g | g.1 = 1 ∨ g.1 = 2}

/-- Single-qubit gates and generalized Toffoli gates (`QAC` basis, `main.tex:175`). -/
abbrev qacGates : Set (Σ k, Gate k) :=
  singleQubitGates ∪ {g | ∃ n, g = ⟨n + 1, genToffoli n⟩}

/-- Single-qubit gates and threshold gates (`QTC` basis, `main.tex:182`). -/
abbrev qtcGates : Set (Σ k, Gate k) :=
  singleQubitGates ∪ {g | ∃ n k, k ≤ n ∧ g = ⟨n + 1, thresholdGate n k⟩}

/-- One- and two-qubit gates and Fanout gates (`QNC_{wf}` basis, `main.tex:203`). -/
abbrev qncWfGates : Set (Σ k, Gate k) :=
  qncGates ∪ {g | ∃ n, g = ⟨n + 1, fanoutGate n⟩}

/-- One- and two-qubit gates, generalized Toffoli, and Fanout (`QAC_{wf}` basis). -/
abbrev qacWfGates : Set (Σ k, Gate k) :=
  qncWfGates ∪ qacGates

/-- One- and two-qubit gates, threshold, and Fanout (`QTC_{wf}` basis, `main.tex:455`). -/
abbrev qtcWfGates : Set (Σ k, Gate k) :=
  qncWfGates ∪ qtcGates

/-- One- and two-qubit gates and `MOD_{n, m}` gates (`QNC[m]` basis, `main.tex:216`). -/
abbrev qncModGates (m : ℕ) : Set (Σ k, Gate k) :=
  qncGates ∪ {g | ∃ n, g = ⟨n + 1, modGate n m⟩}

/-- One- and two-qubit gates, generalized Toffoli, and `MOD_{n, m}` gates
(`QAC[m]` basis, `main.tex:216`). -/
abbrev qacModGates (m : ℕ) : Set (Σ k, Gate k) :=
  qncModGates m ∪ qacGates

/-- One- and two-qubit gates plus the phase gate `U_S` for a fixed parity-restricted set `S`
(`QNC_S` basis, `main.tex:226`). -/
noncomputable abbrev qncParityRestrictedGates {n : ℕ} (S : Finset (Fin n → Bool)) :
    Set (Σ k, Gate k) :=
  qncGates ∪ {⟨n, parityRestrictedGate S⟩}

/-- One- and two-qubit gates, generalized Toffoli, and `U_S` (`QAC_S` basis, `main.tex:226`). -/
noncomputable abbrev qacParityRestrictedGates {n : ℕ} (S : Finset (Fin n → Bool)) :
    Set (Σ k, Gate k) :=
  qacGates ∪ qncParityRestrictedGates S

/-- One- and two-qubit gates plus a family of phase gates `{U_{S_m}}_m`. -/
abbrev qncParityFamilyGates (S : ∀ m, Finset (Fin m → Bool)) : Set (Σ k, Gate k) :=
  qncGates ∪ {g | ∃ m, g = ⟨m, parityRestrictedGate (S m)⟩}

/-- One- and two-qubit gates, generalized Toffoli, plus `{U_{S_m}}_m`. -/
abbrev qacParityFamilyGates (S : ∀ m, Finset (Fin m → Bool)) : Set (Σ k, Gate k) :=
  qacGates ∪ qncParityFamilyGates S

/-- A gate set is closed under taking adjoints (conjugate transposes). -/
def StarClosed (B : Set (Σ k, Gate k)) : Prop :=
  ∀ {k : ℕ} {U : Gate k}, (⟨k, U⟩ : Σ k, Gate k) ∈ B → (⟨k, star U⟩ : Σ k, Gate k) ∈ B

theorem StarClosed.apply {B : Set (Σ k, Gate k)} (hB : StarClosed B) {k : ℕ} {U : Gate k}
    (h : (⟨k, U⟩ : Σ k, Gate k) ∈ B) : (⟨k, star U⟩ : Σ k, Gate k) ∈ B :=
  hB h

theorem mem_singleQubitGates_iff {g : Σ k, Gate k} : g ∈ singleQubitGates ↔ g.1 = 1 :=
  Iff.rfl

theorem mem_qncGates_iff {g : Σ k, Gate k} : g ∈ qncGates ↔ g.1 = 1 ∨ g.1 = 2 :=
  Iff.rfl

theorem singleQubitGates_subset_qncGates : singleQubitGates ⊆ qncGates :=
  fun _ h => Or.inl h

theorem singleQubitGates_subset_qacGates : singleQubitGates ⊆ qacGates :=
  Set.subset_union_left

theorem singleQubitGates_subset_qtcGates : singleQubitGates ⊆ qtcGates :=
  Set.subset_union_left

theorem qncGates_subset_qncWfGates : qncGates ⊆ qncWfGates :=
  Set.subset_union_left

theorem qncGates_subset_qncModGates (m : ℕ) : qncGates ⊆ qncModGates m :=
  Set.subset_union_left

theorem genToffoli_mem_qacGates (n : ℕ) : (⟨n + 1, genToffoli n⟩ : Σ k, Gate k) ∈ qacGates :=
  Or.inr ⟨n, rfl⟩

theorem thresholdGate_mem_qtcGates {n k : ℕ} (hk : k ≤ n) :
    (⟨n + 1, thresholdGate n k⟩ : Σ k, Gate k) ∈ qtcGates :=
  Or.inr ⟨n, k, hk, rfl⟩

theorem fanoutGate_mem_qncWfGates (n : ℕ) :
    (⟨n + 1, fanoutGate n⟩ : Σ k, Gate k) ∈ qncWfGates :=
  Or.inr ⟨n, rfl⟩

theorem modGate_mem_qncModGates (n m : ℕ) :
    (⟨n + 1, modGate n m⟩ : Σ k, Gate k) ∈ qncModGates m :=
  Or.inr ⟨n, rfl⟩

theorem parityRestrictedGate_mem_qnc {n : ℕ} (S : Finset (Fin n → Bool)) :
    (⟨n, parityRestrictedGate S⟩ : Σ k, Gate k) ∈ qncParityRestrictedGates S :=
  Or.inr rfl

theorem parityRestrictedGate_mem_qac {n : ℕ} (S : Finset (Fin n → Bool)) :
    (⟨n, parityRestrictedGate S⟩ : Σ k, Gate k) ∈ qacParityRestrictedGates S :=
  Or.inr (Or.inr rfl)

theorem parityRestrictedGate_mem_qncFamily (S : ∀ m, Finset (Fin m → Bool)) (m : ℕ) :
    (⟨m, parityRestrictedGate (S m)⟩ : Σ k, Gate k) ∈ qncParityFamilyGates S :=
  Or.inr ⟨m, rfl⟩

theorem parityRestrictedGate_mem_qacFamily (S : ∀ m, Finset (Fin m → Bool)) (m : ℕ) :
    (⟨m, parityRestrictedGate (S m)⟩ : Σ k, Gate k) ∈ qacParityFamilyGates S :=
  Or.inr (Or.inr ⟨m, rfl⟩)

theorem qacGates_subset_qacWfGates : qacGates ⊆ qacWfGates :=
  Set.subset_union_right

theorem qncWfGates_subset_qacWfGates : qncWfGates ⊆ qacWfGates :=
  Set.subset_union_left

theorem qncWfGates_subset_qtcWfGates : qncWfGates ⊆ qtcWfGates :=
  Set.subset_union_left

theorem qtcGates_subset_qtcWfGates : qtcGates ⊆ qtcWfGates :=
  Set.subset_union_right

theorem qncModGates_subset_qacModGates (m : ℕ) : qncModGates m ⊆ qacModGates m :=
  Set.subset_union_left

theorem qacGates_subset_qacModGates (m : ℕ) : qacGates ⊆ qacModGates m :=
  Set.subset_union_right

theorem qacGates_subset_qacParityRestrictedGates {n : ℕ} (S : Finset (Fin n → Bool)) :
    qacGates ⊆ qacParityRestrictedGates S :=
  Set.subset_union_left

theorem qncParityRestrictedGates_subset_qac {n : ℕ} (S : Finset (Fin n → Bool)) :
    qncParityRestrictedGates S ⊆ qacParityRestrictedGates S :=
  Set.subset_union_right

theorem qacGates_subset_qacParityFamilyGates (S : ∀ m, Finset (Fin m → Bool)) :
    qacGates ⊆ qacParityFamilyGates S :=
  Set.subset_union_left

theorem qncParityFamilyGates_subset_qac (S : ∀ m, Finset (Fin m → Bool)) :
    qncParityFamilyGates S ⊆ qacParityFamilyGates S :=
  Set.subset_union_right

theorem starClosed_qncGates : StarClosed qncGates := fun {_ _} h => h

theorem starClosed_qacGates : StarClosed qacGates := by
  intro k U h
  rcases h with h1 | ⟨n, hEq⟩
  · exact Or.inl h1
  · cases hEq
    exact Or.inr ⟨n, by simp [genToffoli, star_boolFuncGateRight]⟩

theorem starClosed_qtcGates : StarClosed qtcGates := by
  intro k U h
  rcases h with h1 | ⟨n, m, hmn, hEq⟩
  · exact Or.inl h1
  · cases hEq
    exact Or.inr ⟨n, m, hmn, by simp [thresholdGate, star_boolFuncGateLeft]⟩

theorem starClosed_qncWfGates : StarClosed qncWfGates := by
  intro k U h
  rcases h with h1 | ⟨n, hEq⟩
  · exact Or.inl h1
  · cases hEq
    exact Or.inr ⟨n, by simp [star_fanoutGate]⟩

theorem starClosed_qncModGates (m : ℕ) : StarClosed (qncModGates m) := by
  intro k U h
  rcases h with h1 | ⟨n, hEq⟩
  · exact Or.inl h1
  · cases hEq
    exact Or.inr ⟨n, by simp [modGate, star_boolFuncGateRight]⟩

theorem starClosed_qacModGates (m : ℕ) : StarClosed (qacModGates m) := by
  intro k U h
  rcases h with h1 | h2
  · exact Or.inl (starClosed_qncModGates m h1)
  · exact Or.inr (starClosed_qacGates h2)

theorem starClosed_qacWfGates : StarClosed qacWfGates := by
  intro k U h
  rcases h with h1 | h2
  · exact Or.inl (starClosed_qncWfGates h1)
  · exact Or.inr (starClosed_qacGates h2)

theorem starClosed_qtcWfGates : StarClosed qtcWfGates := by
  intro k U h
  rcases h with h1 | h2
  · exact Or.inl (starClosed_qncWfGates h1)
  · exact Or.inr (starClosed_qtcGates h2)

theorem starClosed_qncParityRestrictedGates {n : ℕ} (S : Finset (Fin n → Bool)) :
    StarClosed (qncParityRestrictedGates S) := by
  intro k U h
  rcases h with h1 | h2
  · exact Or.inl h1
  · rw [Set.mem_singleton_iff] at h2
    cases h2
    exact Or.inr (by simp [parityRestrictedGate, star_phaseGate])

theorem starClosed_qacParityRestrictedGates {n : ℕ} (S : Finset (Fin n → Bool)) :
    StarClosed (qacParityRestrictedGates S) := by
  intro k U h
  rcases h with h1 | h2
  · exact Or.inl (starClosed_qacGates h1)
  · exact Or.inr (starClosed_qncParityRestrictedGates S h2)

theorem starClosed_qncParityFamilyGates (S : ∀ m, Finset (Fin m → Bool)) :
    StarClosed (qncParityFamilyGates S) := by
  intro k U h
  rcases h with h1 | ⟨m, hEq⟩
  · exact Or.inl h1
  · cases hEq
    exact Or.inr ⟨k, by simp [parityRestrictedGate, star_phaseGate]⟩

theorem starClosed_qacParityFamilyGates (S : ∀ m, Finset (Fin m → Bool)) :
    StarClosed (qacParityFamilyGates S) := by
  intro k U h
  rcases h with h1 | h2
  · exact Or.inl (starClosed_qacGates h1)
  · exact Or.inr (starClosed_qncParityFamilyGates S h2)

end Papers.arxiv_2411_04953
