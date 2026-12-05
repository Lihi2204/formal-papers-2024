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


public import Papers.arxiv_2403_02543.Defs
public import Papers.arxiv_2403_02543.DQMASimCore

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.PDQMASimCore

/-!
# Multi-Step Hidden-Variable Transitions and Checkpoint Marginalization

Provides multi-step hidden-variable transition matrices `hvStep` / `hvTrans`, block-preservation
and block-uniqueness lemmas (`hvTrans_unique_output_eq`, `hvTrans_unique_input_eq`), exact
checkpoint marginalization (`sum_hiddenVariableHistoryProb_checkpoint_event`), and the universal
geometric avoidance bound `sum_checkpointProb_avoid_le`.

## Main definitions

* `Papers.arxiv_2403_02543.hvStep`, `Papers.arxiv_2403_02543.hvTrans`: single- and
  multi-step hidden-variable transition matrices.
* `Papers.arxiv_2403_02543.checkpointProb`: marginal distribution of hidden-variable histories
  at a monotone sequence of checkpoint times.

## Main results

* `Papers.arxiv_2403_02543.hvTrans_unique_output_eq`,
  `Papers.arxiv_2403_02543.hvTrans_unique_input_eq`: block-uniqueness transition identities.
* `Papers.arxiv_2403_02543.sum_hiddenVariableHistoryProb_checkpoint_event`,
  `Papers.arxiv_2403_02543.sum_checkpointProb_avoid_le`: checkpoint marginalization and
  `(1 - δ)^R` hitting bound.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.BitString Matrix Finset Real
open scoped BigOperators

/-! ### Part 1: Multi-Step Transition Matrices and Block-Uniqueness Identities -/

/-- Single-step hidden-variable transition matrix at step `t` (identity if `t ≥ gs.length`). -/
@[expose] noncomputable def hvStep (T : HiddenVariableTheory) (m : ℕ) (gs : List DQPGate)
    (ψ₀ : Qubits m) (t : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  if ht : t < gs.length then
    T.S (2 ^ m) (pureDensity (stateAt m gs ψ₀ t)) ((gs[t]'ht).unitary m)
  else 1

theorem hvStep_eq (T : HiddenVariableTheory) (m : ℕ) (gs : List DQPGate)
    (ψ₀ : Qubits m) (t : ℕ) :
    hvStep T m gs ψ₀ t =
      if ht : t < gs.length then
        T.S (2 ^ m) (pureDensity (stateAt m gs ψ₀ t)) ((gs[t]'ht).unitary m)
      else 1 := rfl

/-- Multi-step hidden-variable transition matrix across steps `[a, a + k)`. -/
@[expose] noncomputable def hvTrans (T : HiddenVariableTheory) (m : ℕ) (gs : List DQPGate)
    (ψ₀ : Qubits m) (a : ℕ) : ℕ → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ
  | 0 => 1
  | k + 1 => hvTrans T m gs ψ₀ a k * hvStep T m gs ψ₀ (a + k)

@[simp] theorem hvTrans_zero (T : HiddenVariableTheory) (m : ℕ) (gs : List DQPGate)
    (ψ₀ : Qubits m) (a : ℕ) :
    hvTrans T m gs ψ₀ a 0 = 1 := rfl

theorem hvTrans_succ (T : HiddenVariableTheory) (m : ℕ) (gs : List DQPGate)
    (ψ₀ : Qubits m) (a k : ℕ) :
    hvTrans T m gs ψ₀ a (k + 1) = hvTrans T m gs ψ₀ a k * hvStep T m gs ψ₀ (a + k) := rfl

/-- Target wire of a `DQPGate` (the sole wire that can flip in the computational basis). -/
@[expose] def DQPGate.targetWire : DQPGate → ℕ
  | .not t => t
  | .cnot _ t => t
  | .toffoli _ _ t => t
  | .hadamard t => t
  | .phaseT t => t

@[simp] theorem DQPGate.targetWire_not (t : ℕ) : (DQPGate.not t).targetWire = t := rfl
@[simp] theorem DQPGate.targetWire_cnot (c t : ℕ) : (DQPGate.cnot c t).targetWire = t := rfl
@[simp] theorem DQPGate.targetWire_toffoli (c₁ c₂ t : ℕ) :
    (DQPGate.toffoli c₁ c₂ t).targetWire = t := rfl
@[simp] theorem DQPGate.targetWire_hadamard (t : ℕ) : (DQPGate.hadamard t).targetWire = t := rfl
@[simp] theorem DQPGate.targetWire_phaseT (t : ℕ) : (DQPGate.phaseT t).targetWire = t := rfl

theorem isRowStochastic_one {d : ℕ} : IsRowStochastic (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · simp [Matrix.one_apply]

theorem isRowStochastic_mul {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsRowStochastic A) (hB : IsRowStochastic B) : IsRowStochastic (A * B) := by
  refine ⟨fun i j => by
    rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hA.1 i k) (hB.1 k j),
    fun i => ?_⟩
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hB.2, mul_one]
  exact hA.2 i

theorem isRowStochastic_hvStep (T : HiddenVariableTheory) (m : ℕ) (gs : List DQPGate)
    {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1) (t : ℕ) :
    IsRowStochastic (hvStep T m gs ψ₀ t) := by
  unfold hvStep
  split_ifs with ht
  · exact T.rowStochastic (2 ^ m) _ _ (isDensityMatrix_pureDensity (by rw [norm_stateAt, hψ₀]))
  · exact isRowStochastic_one

theorem isRowStochastic_hvTrans (T : HiddenVariableTheory) (m : ℕ) (gs : List DQPGate)
    {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1) (a k : ℕ) :
    IsRowStochastic (hvTrans T m gs ψ₀ a k) := by
  induction k with
  | zero => exact isRowStochastic_one
  | succ k ih => exact isRowStochastic_mul ih (isRowStochastic_hvStep T m gs hψ₀ (a + k))

theorem hvTrans_one (T : HiddenVariableTheory) (m : ℕ) (gs : List DQPGate)
    (ψ₀ : Qubits m) (a : ℕ) :
    hvTrans T m gs ψ₀ a 1 = hvStep T m gs ψ₀ a := by
  simp [hvTrans]

theorem hvTrans_add (T : HiddenVariableTheory) (m : ℕ) (gs : List DQPGate)
    (ψ₀ : Qubits m) (a k₁ k₂ : ℕ) :
    hvTrans T m gs ψ₀ a (k₁ + k₂) =
      hvTrans T m gs ψ₀ a k₁ * hvTrans T m gs ψ₀ (a + k₁) k₂ := by
  induction k₂ with
  | zero => simp [hvTrans]
  | succ k₂ ih =>
    rw [show k₁ + (k₂ + 1) = (k₁ + k₂) + 1 by omega, hvTrans, ih, hvTrans, Matrix.mul_assoc,
      show a + (k₁ + k₂) = a + k₁ + k₂ by omega]

theorem hvStep_marginal {T : HiddenVariableTheory} (hM : MarginalizationAxiom T)
    (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    {t : ℕ} (ht : t < gs.length) (j : Fin (2 ^ m)) :
    ∑ i : Fin (2 ^ m),
        hvStep T m gs ψ₀ t i j * ‖(stateAt m gs ψ₀ t).ofLp ((BitString.equivFin m).symm i)‖ ^ 2 =
      ‖(stateAt m gs ψ₀ (t + 1)).ofLp ((BitString.equivFin m).symm j)‖ ^ 2 := by
  have hρ : IsDensityMatrix (pureDensity (stateAt m gs ψ₀ t)) :=
    isDensityMatrix_pureDensity (by rw [norm_stateAt, hψ₀])
  have hm := hM (2 ^ m) (pureDensity (stateAt m gs ψ₀ t)) ((gs[t]'ht).unitary m) hρ j
  rw [pureDensity_conj_eq, pureDensity_diag_re] at hm
  simp_rw [pureDensity_diag_re] at hm
  have hst : stateAt m gs ψ₀ (t + 1) = (gs[t]'ht).eval m (stateAt m gs ψ₀ t) := by
    rw [stateAt_succ, List.getElem?_eq_getElem ht]
  rw [hst]
  simpa [hvStep, ht] using hm

theorem hvTrans_marginal {T : HiddenVariableTheory} (hM : MarginalizationAxiom T)
    (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    {a k : ℕ} (hak : a + k ≤ gs.length) (j : Fin (2 ^ m)) :
    ∑ i : Fin (2 ^ m),
        hvTrans T m gs ψ₀ a k i j *
          ‖(stateAt m gs ψ₀ a).ofLp ((BitString.equivFin m).symm i)‖ ^ 2 =
      ‖(stateAt m gs ψ₀ (a + k)).ofLp ((BitString.equivFin m).symm j)‖ ^ 2 := by
  induction k generalizing j with
  | zero =>
    simp only [hvTrans, Nat.add_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | succ k ih =>
    simp only [hvTrans, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hstep : ∀ l : Fin (2 ^ m),
        (∑ i : Fin (2 ^ m), hvTrans T m gs ψ₀ a k i l * hvStep T m gs ψ₀ (a + k) l j *
          ‖(stateAt m gs ψ₀ a).ofLp ((BitString.equivFin m).symm i)‖ ^ 2) =
        hvStep T m gs ψ₀ (a + k) l j *
          ‖(stateAt m gs ψ₀ (a + k)).ofLp ((BitString.equivFin m).symm l)‖ ^ 2 := by
      intro l
      have hre : ∀ i : Fin (2 ^ m),
          hvTrans T m gs ψ₀ a k i l * hvStep T m gs ψ₀ (a + k) l j *
            ‖(stateAt m gs ψ₀ a).ofLp ((BitString.equivFin m).symm i)‖ ^ 2 =
          hvStep T m gs ψ₀ (a + k) l j *
            (hvTrans T m gs ψ₀ a k i l *
              ‖(stateAt m gs ψ₀ a).ofLp ((BitString.equivFin m).symm i)‖ ^ 2) := fun _ => by ring
      simp_rw [hre, ← Finset.mul_sum, ih (by omega) l]
    simp_rw [hstep]
    rw [show a + (k + 1) = (a + k) + 1 by omega]
    exact hvStep_marginal hM m gs hψ₀ (by omega) j

theorem isMatrixBlock_inter {R : Type*} [Zero R] {d : ℕ} {M : Matrix (Fin d) (Fin d) R}
    {B₁ B₂ : Set (Fin d)} (h1 : IsMatrixBlock M B₁) (h2 : IsMatrixBlock M B₂) :
    IsMatrixBlock M (B₁ ∩ B₂) := by
  intro i j hij
  rcases hij with ⟨⟨hi1, hi2⟩, hj⟩ | ⟨hi, ⟨hj1, hj2⟩⟩
  · by_cases hj1 : j ∈ B₁
    · exact h2 i j (Or.inl ⟨hi2, fun hj2 => hj ⟨hj1, hj2⟩⟩)
    · exact h1 i j (Or.inl ⟨hi1, hj1⟩)
  · by_cases hi1 : i ∈ B₁
    · exact h2 i j (Or.inr ⟨fun hi2 => hi ⟨hi1, hi2⟩, hj2⟩)
    · exact h1 i j (Or.inr ⟨hi1, hj1⟩)

theorem isMatrixBlock_one {R : Type*} [Semiring R] {d : ℕ} (B : Set (Fin d)) :
    IsMatrixBlock (1 : Matrix (Fin d) (Fin d) R) B := by
  intro i j hij
  have hne : i ≠ j := by
    rintro rfl; rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 h1
    · exact h1 h2
  simp [hne]

theorem isMatrixBlock_mul {R : Type*} [Semiring R] {d : ℕ} {A C : Matrix (Fin d) (Fin d) R}
    {B : Set (Fin d)} (hA : IsMatrixBlock A B) (hC : IsMatrixBlock C B) :
    IsMatrixBlock (A * C) B := by
  classical
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k ∈ B
  · rcases hij with ⟨_, hj⟩ | ⟨hi, _⟩
    · rw [hC k j (Or.inl ⟨hk, hj⟩), mul_zero]
    · rw [hA i k (Or.inr ⟨hi, hk⟩), zero_mul]
  · rcases hij with ⟨hi, _⟩ | ⟨_, hj⟩
    · rw [hA i k (Or.inl ⟨hi, hk⟩), zero_mul]
    · rw [hC k j (Or.inr ⟨hk, hj⟩), mul_zero]

theorem isMatrixBlock_hvStep {T : HiddenVariableTheory} (hI : IndifferenceAxiom T)
    (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    {t : ℕ} (ht : t < gs.length) {B : Set (Fin (2 ^ m))}
    (hB : IsMatrixBlock ((gs[t]'ht).unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) B) :
    IsMatrixBlock (hvStep T m gs ψ₀ t) B := by
  unfold hvStep
  rw [dite_eq_left ht]
  exact hI (2 ^ m) _ _ (isDensityMatrix_pureDensity (by rw [norm_stateAt, hψ₀])) B hB

theorem isMatrixBlock_hvTrans {T : HiddenVariableTheory} (hI : IndifferenceAxiom T)
    (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    {a k : ℕ} (hak : a + k ≤ gs.length) {B : Set (Fin (2 ^ m))}
    (hB : ∀ s : ℕ, (hs : s < k) →
      IsMatrixBlock ((gs[a + s]'(by omega)).unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) B) :
    IsMatrixBlock (hvTrans T m gs ψ₀ a k) B := by
  induction k with
  | zero => exact isMatrixBlock_one B
  | succ k ih =>
    exact isMatrixBlock_mul (ih (by omega) fun s hs => hB s (by omega))
      (isMatrixBlock_hvStep hI m gs hψ₀ (by omega) (hB k (Nat.lt_succ_self k)))

theorem isMatrixBlock_dqpGate_of_supp {m : ℕ} {g : DQPGate} (hg : g.WellFormed m)
    {B : Set (Fin (2 ^ m))}
    (hsupp : ∀ i j : Fin (2 ^ m), dqpGateSupp g i.val j.val = true → (i ∈ B ↔ j ∈ B)) :
    IsMatrixBlock (g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) B := by
  intro i j hij
  by_cases hs : dqpGateSupp g j.val i.val = true
  · exfalso
    have hiff := hsupp j i hs
    rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact hj (hiff.mpr hi)
    · exact hi (hiff.mp hj)
  · exact dqpGate_unitary_off_supp hg j i (Bool.eq_false_iff.mpr hs)

theorem dqpGate_targetWire_lt {m : ℕ} {g : DQPGate} (hg : g.WellFormed m) :
    g.targetWire < m := by
  cases g with
  | not t => exact hg
  | cnot c t => exact hg.2.1
  | toffoli c₁ c₂ t => exact hg.2.2.1
  | hadamard t => exact hg
  | phaseT t => exact hg

theorem dqpGateSupp_imp_eq_or_flip {m : ℕ} {g : DQPGate} (hg : g.WellFormed m)
    (i j : Fin (2 ^ m)) (hs : dqpGateSupp g i.val j.val = true) :
    (BitString.equivFin m).symm j = (BitString.equivFin m).symm i ∨
      (BitString.equivFin m).symm j =
        Function.update ((BitString.equivFin m).symm i) ⟨g.targetWire, dqpGate_targetWire_lt hg⟩
          (!((BitString.equivFin m).symm i) ⟨g.targetWire, dqpGate_targetWire_lt hg⟩) := by
  set x := (BitString.equivFin m).symm i
  set y := (BitString.equivFin m).symm j
  have hi_eq : (BitString.equivFin m x).val = i.val := congrArg Fin.val (Equiv.apply_symm_apply _ i)
  have hj_eq : (BitString.equivFin m y).val = j.val := congrArg Fin.val (Equiv.apply_symm_apply _ j)
  have heq_of_val {z : Fin m → Bool} (hv : j.val = (BitString.equivFin m z).val) : y = z :=
    (BitString.equivFin m).injective (Fin.ext (hj_eq.trans hv))
  cases g with
  | not t =>
    have hjv : j.val = i.val ^^^ 2 ^ t := by simpa using hs
    exact Or.inr (heq_of_val (by
      dsimp only [DQPGate.targetWire]; rw [equivFin_update_not m x hg, hi_eq, hjv]))
  | cnot c t =>
    have hjv : j.val = if 0 < (i.val &&& 2 ^ c) then i.val ^^^ 2 ^ t else i.val := by
      simpa using hs
    split_ifs at hjv
    · exact Or.inr (heq_of_val (by
        dsimp only [DQPGate.targetWire]; rw [equivFin_update_not m x hg.2.1, hi_eq, hjv]))
    · exact Or.inl (heq_of_val (by rw [hi_eq, hjv]))
  | toffoli c₁ c₂ t =>
    have hjv : j.val = if decide (0 < (i.val &&& 2 ^ c₁)) && decide (0 < (i.val &&& 2 ^ c₂)) then
        i.val ^^^ 2 ^ t else i.val := by simpa using hs
    split_ifs at hjv
    · exact Or.inr (heq_of_val (by
        dsimp only [DQPGate.targetWire]; rw [equivFin_update_not m x hg.2.2.1, hi_eq, hjv]))
    · exact Or.inl (heq_of_val (by rw [hi_eq, hjv]))
  | hadamard t =>
    have hor : j.val = i.val ∨ j.val = i.val ^^^ 2 ^ t := by simpa using hs
    rcases hor with h1 | h2
    · exact Or.inl (heq_of_val (by rw [hi_eq, h1]))
    · exact Or.inr (heq_of_val (by
        dsimp only [DQPGate.targetWire]; rw [equivFin_update_not m x hg, hi_eq, h2]))
  | phaseT t =>
    have hjv : j.val = i.val := by simpa using hs
    exact Or.inl (heq_of_val (by rw [hi_eq, hjv]))

theorem isMatrixBlock_dqpGate_of_invariant {m : ℕ} {g : DQPGate} (hg : g.WellFormed m)
    {B : Set (Fin (2 ^ m))}
    (hinv : ∀ x : Fin m → Bool,
      BitString.equivFin m x ∈ B ↔
        BitString.equivFin m
          (Function.update x ⟨g.targetWire, dqpGate_targetWire_lt hg⟩
            (!x ⟨g.targetWire, dqpGate_targetWire_lt hg⟩)) ∈ B) :
    IsMatrixBlock (g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) B := by
  refine isMatrixBlock_dqpGate_of_supp hg fun i j hs => ?_
  have hi : i = BitString.equivFin m ((BitString.equivFin m).symm i) :=
    (Equiv.apply_symm_apply _ i).symm
  have hj : j = BitString.equivFin m ((BitString.equivFin m).symm j) :=
    (Equiv.apply_symm_apply _ j).symm
  rcases dqpGateSupp_imp_eq_or_flip hg i j hs with h1 | h2
  · rw [hi, hj, h1]
  · rw [hi, hj, h2]; exact hinv ((BitString.equivFin m).symm i)

theorem isMatrixBlock_phaseT {m t : ℕ} (ht : t < m) (B : Set (Fin (2 ^ m))) :
    IsMatrixBlock ((DQPGate.phaseT t).unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) B := by
  refine isMatrixBlock_dqpGate_of_supp (g := .phaseT t) ht fun i j hs => ?_
  have hjv : j.val = i.val := by simpa using hs
  have hij : i = j := Fin.ext hjv.symm
  subst hij; exact Iff.rfl

theorem isMatrixBlock_hadamard_pair {m t : ℕ} (ht : t < m) (x : Fin m → Bool) :
    IsMatrixBlock ((DQPGate.hadamard t).unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
      ({BitString.equivFin m x,
        BitString.equivFin m (Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩))} : Set (Fin (2 ^ m))) := by
  refine isMatrixBlock_dqpGate_of_invariant (g := .hadamard t) ht fun y => ?_
  set x' := Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩)
  set y' := Function.update y ⟨t, ht⟩ (!y ⟨t, ht⟩)
  have hflip : ∀ a b : Fin m → Bool,
      Function.update a ⟨t, ht⟩ (!a ⟨t, ht⟩) = b ↔
        a = Function.update b ⟨t, ht⟩ (!b ⟨t, ht⟩) := by
    intro a b; constructor
    · intro h; subst h; simp [Function.update_idem]
    · intro h; subst h; simp [Function.update_idem]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Equiv.apply_eq_iff_eq]
  constructor
  · rintro (rfl | rfl)
    · right; rfl
    · left; exact (hflip x' x).mpr rfl
  · rintro (h | h)
    · right; exact (hflip y x).mp h
    · left; exact (hflip y x').mp h |>.trans (by simp [x', Function.update_idem])

/-- **Golden Block Lemma 1 (unique nonzero output)**: if `B` is preserved across `[a, a + k)` and
`j* ∈ B` is the sole state in `B` with positive Born probability at time `a + k`, then every
`i ∈ B` with positive Born probability at time `a` transitions to `j*` with probability `1`. -/
theorem hvTrans_unique_output_eq {T : HiddenVariableTheory} (hM : MarginalizationAxiom T)
    (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    {a k : ℕ} (hak : a + k ≤ gs.length) {B : Set (Fin (2 ^ m))}
    (hB : IsMatrixBlock (hvTrans T m gs ψ₀ a k) B)
    {jStar : Fin (2 ^ m)} (_hjStar : jStar ∈ B)
    (huniq : ∀ j ∈ B, j ≠ jStar →
      (stateAt m gs ψ₀ (a + k)).ofLp ((BitString.equivFin m).symm j) = 0)
    {i : Fin (2 ^ m)} (hi : i ∈ B)
    (hipos : 0 < ‖(stateAt m gs ψ₀ a).ofLp ((BitString.equivFin m).symm i)‖ ^ 2) :
    hvTrans T m gs ψ₀ a k i jStar = 1 := by
  have hst := isRowStochastic_hvTrans T m gs hψ₀ a k
  have hzero : ∀ j : Fin (2 ^ m), j ≠ jStar → hvTrans T m gs ψ₀ a k i j = 0 := by
    intro j hjne
    by_cases hjB : j ∈ B
    · have hm := hvTrans_marginal hM m gs hψ₀ hak j
      rw [huniq j hjB hjne, norm_zero, zero_pow two_ne_zero] at hm
      have hterm_le : hvTrans T m gs ψ₀ a k i j *
          ‖(stateAt m gs ψ₀ a).ofLp ((BitString.equivFin m).symm i)‖ ^ 2 ≤ 0 := by
        rw [← hm]
        exact Finset.single_le_sum
          (f := fun i' => hvTrans T m gs ψ₀ a k i' j *
            ‖(stateAt m gs ψ₀ a).ofLp ((BitString.equivFin m).symm i')‖ ^ 2)
          (fun i' _ => mul_nonneg (hst.1 i' j) (sq_nonneg _))
          (Finset.mem_univ i)
      have hterm_nn : 0 ≤ hvTrans T m gs ψ₀ a k i j *
          ‖(stateAt m gs ψ₀ a).ofLp ((BitString.equivFin m).symm i)‖ ^ 2 :=
        mul_nonneg (hst.1 i j) (sq_nonneg _)
      have hmul0 : hvTrans T m gs ψ₀ a k i j *
          ‖(stateAt m gs ψ₀ a).ofLp ((BitString.equivFin m).symm i)‖ ^ 2 = 0 :=
        le_antisymm hterm_le hterm_nn
      exact (mul_eq_zero.mp hmul0).resolve_right hipos.ne'
    · exact hB i j (Or.inl ⟨hi, hjB⟩)
  have hsum := hst.2 i
  rw [Finset.sum_eq_single jStar (fun j _ hjne => hzero j hjne)
    (fun h => absurd (Finset.mem_univ _) h)] at hsum
  exact hsum

/-- **Golden Block Lemma 2 (unique nonzero input)**: if `B` is preserved across `[a, a + k)` and
`i* ∈ B` is the sole state in `B` with positive Born probability at time `a`, then `i*`
transitions to any `j ∈ B` with exact probability `p_{a+k}(j) / p_a(i*)`. -/
theorem hvTrans_unique_input_eq {T : HiddenVariableTheory} (hM : MarginalizationAxiom T)
    (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    {a k : ℕ} (hak : a + k ≤ gs.length) {B : Set (Fin (2 ^ m))}
    (hB : IsMatrixBlock (hvTrans T m gs ψ₀ a k) B)
    {iStar : Fin (2 ^ m)} (_hiStar : iStar ∈ B)
    (hipos : 0 < ‖(stateAt m gs ψ₀ a).ofLp ((BitString.equivFin m).symm iStar)‖ ^ 2)
    (huniq : ∀ i ∈ B, i ≠ iStar →
      (stateAt m gs ψ₀ a).ofLp ((BitString.equivFin m).symm i) = 0)
    {j : Fin (2 ^ m)} (hj : j ∈ B) :
    hvTrans T m gs ψ₀ a k iStar j =
      ‖(stateAt m gs ψ₀ (a + k)).ofLp ((BitString.equivFin m).symm j)‖ ^ 2 /
        ‖(stateAt m gs ψ₀ a).ofLp ((BitString.equivFin m).symm iStar)‖ ^ 2 := by
  have hm := hvTrans_marginal hM m gs hψ₀ hak j
  rw [Finset.sum_eq_single iStar] at hm
  · exact eq_div_of_mul_eq hipos.ne' hm
  · intro i _ hine
    by_cases hiB : i ∈ B
    · rw [huniq i hiB hine, norm_zero, zero_pow two_ne_zero, mul_zero]
    · rw [hB i j (Or.inr ⟨hiB, hj⟩), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Block marginal identity: for any block `B` and `j ∈ B`, the marginal sum restricts to `B`. -/
theorem hvTrans_block_marginal {T : HiddenVariableTheory} (hM : MarginalizationAxiom T)
    (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    {a k : ℕ} (hak : a + k ≤ gs.length) {B : Finset (Fin (2 ^ m))}
    (hB : IsMatrixBlock (hvTrans T m gs ψ₀ a k) (B : Set (Fin (2 ^ m))))
    {j : Fin (2 ^ m)} (hj : j ∈ B) :
    ∑ i ∈ B, hvTrans T m gs ψ₀ a k i j *
        ‖(stateAt m gs ψ₀ a).ofLp ((BitString.equivFin m).symm i)‖ ^ 2 =
      ‖(stateAt m gs ψ₀ (a + k)).ofLp ((BitString.equivFin m).symm j)‖ ^ 2 := by
  rw [← hvTrans_marginal hM m gs hψ₀ hak j]
  refine Finset.sum_subset (Finset.subset_univ B) fun i _ hi => ?_
  rw [hB i j (Or.inr ⟨hi, hj⟩), zero_mul]

/-! ### Part 2: Checkpoint Marginalization and Geometric Hitting Bound -/

/-- Marginal joint probability of observing states `v : Fin (R + 1) → Fin (2 ^ m)` at monotone
checkpoint times `ts : Fin (R + 1) → ℕ`. -/
@[expose] noncomputable def checkpointProb (T : HiddenVariableTheory) (m : ℕ)
    (gs : List DQPGate) (ψ₀ : Qubits m) {R : ℕ} (ts : Fin (R + 1) → ℕ)
    (v : Fin (R + 1) → Fin (2 ^ m)) : ℝ :=
  ‖(stateAt m gs ψ₀ (ts 0)).ofLp ((BitString.equivFin m).symm (v 0))‖ ^ 2 *
    ∏ r : Fin R,
      hvTrans T m gs ψ₀ (ts r.castSucc) (ts r.succ - ts r.castSucc) (v r.castSucc) (v r.succ)

theorem checkpointProb_eq (T : HiddenVariableTheory) (m : ℕ)
    (gs : List DQPGate) (ψ₀ : Qubits m) {R : ℕ} (ts : Fin (R + 1) → ℕ)
    (v : Fin (R + 1) → Fin (2 ^ m)) :
    checkpointProb T m gs ψ₀ ts v =
      ‖(stateAt m gs ψ₀ (ts 0)).ofLp ((BitString.equivFin m).symm (v 0))‖ ^ 2 *
        ∏ r : Fin R,
          hvTrans T m gs ψ₀ (ts r.castSucc) (ts r.succ - ts r.castSucc) (v r.castSucc) (v r.succ) :=
  rfl

theorem checkpointProb_nonneg (T : HiddenVariableTheory) (m : ℕ) (gs : List DQPGate)
    {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1) {R : ℕ} (ts : Fin (R + 1) → ℕ)
    (v : Fin (R + 1) → Fin (2 ^ m)) :
    0 ≤ checkpointProb T m gs ψ₀ ts v :=
  mul_nonneg (sq_nonneg _)
    (Finset.prod_nonneg fun _r _ => (isRowStochastic_hvTrans T m gs hψ₀ _ _).1 _ _)

private theorem sum_subtype_filter {α : Type*} [Fintype α] {p : α → Prop} [DecidablePred p]
    (f : α → ℝ) :
    (∑ x : {a : α // p a}, f x.1) = ∑ a ∈ Finset.univ.filter p, f a :=
  (Finset.sum_subtype (Finset.univ.filter p) (p := p) (fun _ => by simp) f).symm

private noncomputable def segWeight (T : HiddenVariableTheory) (m : ℕ) (gs : List DQPGate)
    (ψ₀ : Qubits m) (a k : ℕ) (h : Fin (k + 1) → Fin (2 ^ m)) : ℝ :=
  ∏ t : Fin k, hvStep T m gs ψ₀ (a + t.val) (h t.castSucc) (h t.succ)

private def splitPathEquiv {α : Type*} (a b : ℕ) (hab : a ≤ b) (u : α) :
    {h : Fin (b + 1) → α // h ⟨a, by omega⟩ = u} ≃
      {h₁ : Fin (a + 1) → α // h₁ (Fin.last a) = u} ×
      {h₂ : Fin (b - a + 1) → α // h₂ 0 = u} where
  toFun h :=
    (⟨fun i => h.1 ⟨i.val, by omega⟩, h.2⟩,
     ⟨fun j => h.1 ⟨a + j.val, by omega⟩, by simpa using h.2⟩)
  invFun p :=
    ⟨fun i => if hi : i.val ≤ a then p.1.1 ⟨i.val, by omega⟩
              else p.2.1 ⟨i.val - a, by omega⟩,
      by simp only [le_refl, ↓reduceDIte]; exact p.1.2⟩
  left_inv h := by
    apply Subtype.ext; funext i; dsimp only
    by_cases hi : i.val ≤ a
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]
      exact congrArg h.1 (Fin.ext (by dsimp only; omega))
  right_inv p := by
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun j => ?_))
    · dsimp only
      have hi : i.val ≤ a := Nat.le_of_lt_succ i.isLt
      simp only [hi, ↓reduceDIte]
    · dsimp only
      by_cases hj : j.val = 0
      · have hle : a + j.val ≤ a := by omega
        simp only [hle, ↓reduceDIte]
        have heq1 : (⟨a + j.val, by omega⟩ : Fin (a + 1)) = Fin.last a := Fin.ext (by simp [hj])
        have heq2 : j = 0 := Fin.ext hj
        rw [heq1, p.1.2, heq2, p.2.2]
      · have hle : ¬ a + j.val ≤ a := by omega
        simp only [hle, ↓reduceDIte]
        exact congrArg p.2.1 (Fin.ext (by dsimp only; omega))

private theorem segWeight_split (T : HiddenVariableTheory) (m : ℕ) (gs : List DQPGate)
    (ψ₀ : Qubits m) (s a b : ℕ) (hab : a ≤ b) (h : Fin (b + 1) → Fin (2 ^ m)) :
    segWeight T m gs ψ₀ s b h =
      segWeight T m gs ψ₀ s a (fun i => h ⟨i.val, by omega⟩) *
      segWeight T m gs ψ₀ (s + a) (b - a) (fun j => h ⟨a + j.val, by omega⟩) := by
  unfold segWeight
  have hb : b = a + (b - a) := by omega
  let eqv : Fin b ≃ Fin (a + (b - a)) := finCongr hb
  rw [← Fintype.prod_equiv eqv.symm _ _ fun _ => rfl, Fin.prod_univ_add]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hv : (eqv.symm (Fin.natAdd a j)).val = a + j.val := rfl
  congr 1; omega

private theorem sum_segWeight_suffix (T : HiddenVariableTheory) (m : ℕ) (gs : List DQPGate)
    {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1) (a k : ℕ) (u : Fin (2 ^ m)) :
    ∑ h ∈ (Finset.univ.filter fun h : Fin (k + 1) → Fin (2 ^ m) => h 0 = u),
        segWeight T m gs ψ₀ a k h = 1 := by
  induction k generalizing a u with
  | zero =>
    have huniq : (Finset.univ.filter fun h : Fin 1 → Fin (2 ^ m) => h 0 = u) = {fun _ => u} := by
      ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h0 => funext fun i => by rw [Fin.eq_zero i, h0], fun h0 => by rw [h0]⟩
    rw [huniq, Finset.sum_singleton]; simp [segWeight]
  | succ k ih =>
    have hsplit :
        (∑ h ∈ (Finset.univ.filter fun h : Fin (k + 2) → Fin (2 ^ m) => h 0 = u),
          segWeight T m gs ψ₀ a (k + 1) h) =
        ∑ w : Fin (2 ^ m), hvStep T m gs ψ₀ a u w *
          ∑ h' ∈ (Finset.univ.filter fun h' : Fin (k + 1) → Fin (2 ^ m) => h' 0 = w),
            segWeight T m gs ψ₀ (a + 1) k h' := by
      rw [← sum_subtype_filter (p := fun h : Fin (k + 2) → Fin (2 ^ m) => h 0 = u)]
      let e2 : {h : Fin (k + 2) → Fin (2 ^ m) // h 0 = u} ≃
          Σ w : Fin (2 ^ m), {h' : Fin (k + 1) → Fin (2 ^ m) // h' 0 = w} :=
        { toFun := fun h => ⟨h.1 1, ⟨fun i => h.1 i.succ, rfl⟩⟩
          invFun := fun p => ⟨Fin.cons u p.2.1, by simp⟩
          left_inv := fun h => Subtype.ext (funext fun i => by
            cases i using Fin.cases with
            | zero => simp [h.2]
            | succ j => simp)
          right_inv := fun ⟨w, ⟨h', hh'⟩⟩ => by
            subst hh'
            refine Sigma.ext (by simp) ?_
            exact heq_of_eq (Subtype.ext (funext fun j => by simp)) }
      rw [Fintype.sum_equiv e2 _ (fun p => hvStep T m gs ψ₀ a u p.1 *
          segWeight T m gs ψ₀ (a + 1) k p.2.1)]
      · rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun w _ => ?_
        dsimp only
        rw [← Finset.mul_sum]
        congr 1
        exact sum_subtype_filter (p := fun h' : Fin (k + 1) → Fin (2 ^ m) => h' 0 = w) _
      · intro h
        dsimp only [e2, segWeight]
        rw [Fin.prod_univ_succ]
        simp only [Fin.val_zero, Nat.add_zero, Fin.castSucc_zero, h.2, Fin.succ_zero_eq_one,
          Fin.val_succ, show ∀ i : Fin k, a + (i.val + 1) = a + 1 + i.val by omega]
        rfl
    rw [hsplit]
    simp_rw [ih (a + 1), mul_one]
    exact (isRowStochastic_hvStep T m gs hψ₀ a).2 u

private theorem sum_segWeight_endpoints (T : HiddenVariableTheory) (m : ℕ) (gs : List DQPGate)
    (ψ₀ : Qubits m) (a k : ℕ) (u w : Fin (2 ^ m)) :
    ∑ h ∈ (Finset.univ.filter fun h : Fin (k + 1) → Fin (2 ^ m) =>
        h 0 = u ∧ h (Fin.last k) = w), segWeight T m gs ψ₀ a k h =
      hvTrans T m gs ψ₀ a k u w := by
  induction k generalizing w with
  | zero =>
    by_cases huw : u = w
    · subst huw
      have huniq : (Finset.univ.filter fun h : Fin 1 → Fin (2 ^ m) =>
          h 0 = u ∧ h (Fin.last 0) = u) = {fun _ => u} := by
        ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h0 => funext fun i => by rw [Fin.eq_zero i, h0.1], fun h0 => by simp [h0]⟩
      rw [huniq, Finset.sum_singleton]; simp [segWeight, hvTrans]
    · have hemp : (Finset.univ.filter fun h : Fin 1 → Fin (2 ^ m) =>
          h 0 = u ∧ h (Fin.last 0) = w) = ∅ := by
        ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨h1, h2⟩; exact huw (h1.symm.trans h2)
      rw [hemp, Finset.sum_empty]; simp [hvTrans, huw]
  | succ k ih =>
    let e2 : {h : Fin (k + 2) → Fin (2 ^ m) // h 0 = u ∧ h (Fin.last (k + 1)) = w} ≃
        Σ mid : Fin (2 ^ m),
          {h' : Fin (k + 1) → Fin (2 ^ m) // h' 0 = u ∧ h' (Fin.last k) = mid} :=
      { toFun := fun h => ⟨h.1 (Fin.last k).castSucc, ⟨fun i => h.1 i.castSucc, h.2.1, rfl⟩⟩
        invFun := fun p => ⟨Fin.snoc p.2.1 w, by
          refine ⟨?_, by simp⟩
          simpa [Fin.snoc_castSucc] using p.2.2.1⟩
        left_inv := fun h => Subtype.ext (funext fun i => by
          cases i using Fin.lastCases with
          | last => simpa using h.2.2.symm
          | cast j => simp)
        right_inv := fun ⟨mid, ⟨h', h0, hl⟩⟩ => by
          subst hl
          have hsub : ∀ (a b : Fin (2 ^ m)) (_ : a = b)
              (x : {f : Fin (k + 1) → Fin (2 ^ m) // f 0 = u ∧ f (Fin.last k) = a})
              (y : {f : Fin (k + 1) → Fin (2 ^ m) // f 0 = u ∧ f (Fin.last k) = b}),
              x.1 = y.1 → HEq x y := by
            rintro a _ rfl ⟨x, _⟩ ⟨y, _⟩ h; subst h; rfl
          have h1 : Fin.snoc (α := fun _ => Fin (2 ^ m)) h' w (Fin.last k).castSucc =
              h' (Fin.last k) := by
            simp [Fin.snoc_castSucc]
          refine Sigma.ext h1 ?_
          exact hsub _ _ h1 _ _ (funext fun i => by simp [Fin.snoc_castSucc]) }
    have hcoe :
        (∑ h ∈ (Finset.univ.filter fun h : Fin (k + 2) → Fin (2 ^ m) =>
            h 0 = u ∧ h (Fin.last (k + 1)) = w), segWeight T m gs ψ₀ a (k + 1) h) =
        ∑ h : {h : Fin (k + 2) → Fin (2 ^ m) // h 0 = u ∧ h (Fin.last (k + 1)) = w},
          segWeight T m gs ψ₀ a (k + 1) h.1 :=
      (sum_subtype_filter _).symm
    rw [hcoe, Fintype.sum_equiv e2 _
      (fun p => segWeight T m gs ψ₀ a k p.2.1 * hvStep T m gs ψ₀ (a + k) p.1 w)]
    · rw [Fintype.sum_sigma, hvTrans, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun mid _ => ?_
      dsimp only
      rw [← Finset.sum_mul, ← ih mid]
      congr 1
      exact sum_subtype_filter _
    · intro h
      dsimp only [e2, segWeight]
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_last, Fin.succ_last, h.2.2]
      rfl

private theorem sum_prefix_eq {T : HiddenVariableTheory} (hM : MarginalizationAxiom T)
    (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    {a : ℕ} (ha : a ≤ gs.length) (u : Fin (2 ^ m)) :
    ∑ h ∈ (Finset.univ.filter fun h : Fin (a + 1) → Fin (2 ^ m) => h (Fin.last a) = u),
        ‖ψ₀.ofLp ((BitString.equivFin m).symm (h 0))‖ ^ 2 * segWeight T m gs ψ₀ 0 a h =
      ‖(stateAt m gs ψ₀ a).ofLp ((BitString.equivFin m).symm u)‖ ^ 2 := by
  have hpart :
      (∑ h ∈ (Finset.univ.filter fun h : Fin (a + 1) → Fin (2 ^ m) => h (Fin.last a) = u),
          ‖ψ₀.ofLp ((BitString.equivFin m).symm (h 0))‖ ^ 2 * segWeight T m gs ψ₀ 0 a h) =
      ∑ i : Fin (2 ^ m), ‖ψ₀.ofLp ((BitString.equivFin m).symm i)‖ ^ 2 *
        ∑ h ∈ (Finset.univ.filter fun h : Fin (a + 1) → Fin (2 ^ m) =>
            h 0 = i ∧ h (Fin.last a) = u), segWeight T m gs ψ₀ 0 a h := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun h => h 0) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ fun h hh => by
      have h0 : h 0 = i := (Finset.mem_filter.mp hh).2.1
      rw [h0]
    ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  rw [hpart]
  simp_rw [sum_segWeight_endpoints, mul_comm (‖ψ₀.ofLp _‖ ^ 2)]
  have hha : 0 + a ≤ gs.length := by omega
  simpa only [stateAt_zero, Nat.zero_add] using hvTrans_marginal hM m gs hψ₀ (a := 0) (k := a) hha u

private theorem sum_subtype_filter' {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (f : {a : α // p a} → ℝ) (g : α → ℝ)
    (hfg : ∀ x : {a : α // p a}, f x = g x.1) :
    (∑ x : {a : α // p a}, f x) = ∑ a ∈ Finset.univ.filter p, g a := by
  rw [← sum_subtype_filter (p := p) g]
  exact Finset.sum_congr rfl fun x _ => hfg x

private theorem sum_prefix_checkpoints {T : HiddenVariableTheory} (hM : MarginalizationAxiom T)
    (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1) :
    ∀ (R : ℕ) (M : ℕ) (hM_le : M ≤ gs.length)
      (ts : Fin (R + 1) → ℕ) (hts_mono : Monotone ts) (hts_le : ts (Fin.last R) ≤ M)
      (v : Fin (R + 1) → Fin (2 ^ m)),
      ∑ h ∈ (Finset.univ.filter fun h : Fin (M + 1) → Fin (2 ^ m) =>
          ∀ r : Fin (R + 1), h ⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩ = v r),
          ‖ψ₀.ofLp ((BitString.equivFin m).symm (h 0))‖ ^ 2 * segWeight T m gs ψ₀ 0 M h =
        checkpointProb T m gs ψ₀ ts v := by
  intro R
  induction R with
  | zero =>
    intro M hM_le ts _ hts_le v
    set a := ts 0
    have haM : a ≤ M := hts_le
    have hfilt :
        (Finset.univ.filter fun h : Fin (M + 1) → Fin (2 ^ m) =>
          ∀ r : Fin 1, h ⟨ts r, by rw [Fin.eq_zero r]; omega⟩ = v r) =
        Finset.univ.filter fun h : Fin (M + 1) → Fin (2 ^ m) => h ⟨a, by omega⟩ = v 0 := by
      ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hall => hall 0, fun h0 r => by rw [Fin.eq_zero r]; exact h0⟩
    rw [hfilt]
    have hcoe :
        (∑ h ∈ (Finset.univ.filter fun h : Fin (M + 1) → Fin (2 ^ m) => h ⟨a, by omega⟩ = v 0),
          ‖ψ₀.ofLp ((BitString.equivFin m).symm (h 0))‖ ^ 2 * segWeight T m gs ψ₀ 0 M h) =
        ∑ h : {h : Fin (M + 1) → Fin (2 ^ m) // h ⟨a, by omega⟩ = v 0},
          ‖ψ₀.ofLp ((BitString.equivFin m).symm (h.1 0))‖ ^ 2 * segWeight T m gs ψ₀ 0 M h.1 :=
      (sum_subtype_filter _).symm
    rw [hcoe, Fintype.sum_equiv (splitPathEquiv a M haM (v 0)) _
      (fun p => (‖ψ₀.ofLp ((BitString.equivFin m).symm (p.1.1 0))‖ ^ 2 *
          segWeight T m gs ψ₀ 0 a p.1.1) *
        segWeight T m gs ψ₀ a (M - a) p.2.1)]
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have hsuf : (∑ p2 : {h₂ : Fin (M - a + 1) → Fin (2 ^ m) // h₂ 0 = v 0},
          segWeight T m gs ψ₀ a (M - a) p2.1) = 1 := by
        rw [sum_subtype_filter]
        exact sum_segWeight_suffix T m gs hψ₀ a (M - a) (v 0)
      simp_rw [hsuf, mul_one]
      rw [sum_subtype_filter (f := fun h =>
        ‖ψ₀.ofLp ((BitString.equivFin m).symm (h 0))‖ ^ 2 * segWeight T m gs ψ₀ 0 a h),
        sum_prefix_eq hM m gs hψ₀ (by omega) (v 0)]
      simp [checkpointProb, a]
    · intro h
      simp only [splitPathEquiv, Equiv.coe_fn_mk]
      rw [segWeight_split T m gs ψ₀ 0 a M haM h.1, mul_assoc]
      simp only [Nat.zero_add]
      rfl
  | succ R ih =>
    intro M hM_le ts hts_mono hts_le v
    set a := ts (Fin.last R).castSucc
    set b := ts (Fin.last (R + 1))
    have hab : a ≤ b := hts_mono (Fin.le_last _)
    have hbM : b ≤ M := hts_le
    have haM : a ≤ M := hab.trans hbM
    let ts' : Fin (R + 1) → ℕ := fun r => ts r.castSucc
    let v' : Fin (R + 1) → Fin (2 ^ m) := fun r => v r.castSucc
    have hts'_mono : Monotone ts' := fun i j hij => hts_mono hij
    have hts'_last : ts' (Fin.last R) = a := rfl
    have hcoe1 :
        (∑ h ∈ (Finset.univ.filter fun h : Fin (M + 1) → Fin (2 ^ m) =>
            ∀ r : Fin (R + 2), h ⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩ = v r),
          ‖ψ₀.ofLp ((BitString.equivFin m).symm (h 0))‖ ^ 2 * segWeight T m gs ψ₀ 0 M h) =
        ∑ h : {h : Fin (M + 1) → Fin (2 ^ m) // h ⟨a, by omega⟩ = v (Fin.last R).castSucc},
          (if (∀ r : Fin (R + 1),
                h.1 ⟨ts' r, by have := hts'_mono (Fin.le_last r); omega⟩ = v' r) ∧
              h.1 ⟨b, by omega⟩ = v (Fin.last (R + 1)) then
            ‖ψ₀.ofLp ((BitString.equivFin m).symm (h.1 0))‖ ^ 2 * segWeight T m gs ψ₀ 0 M h.1
           else 0) := by
      symm
      refine (sum_subtype_filter'
        (fun h : Fin (M + 1) → Fin (2 ^ m) => h ⟨a, by omega⟩ = v (Fin.last R).castSucc) _
        (fun h => if (∀ r : Fin (R + 1),
              h ⟨ts' r, by have := hts'_mono (Fin.le_last r); omega⟩ = v' r) ∧
            h ⟨b, by omega⟩ = v (Fin.last (R + 1)) then
          ‖ψ₀.ofLp ((BitString.equivFin m).symm (h 0))‖ ^ 2 * segWeight T m gs ψ₀ 0 M h
         else 0) (fun _ => rfl)).trans ?_
      rw [← Finset.sum_filter]
      congr 1; ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h1, h2⟩ r
        cases r using Fin.lastCases with
        | last => exact h2
        | cast j => exact h1 j
      · intro hall
        exact ⟨hall (Fin.last R).castSucc, fun j => hall j.castSucc, hall (Fin.last (R + 1))⟩
    rw [hcoe1, Fintype.sum_equiv (splitPathEquiv a M haM (v (Fin.last R).castSucc)) _
      (fun p =>
        (if ∀ r : Fin (R + 1),
            p.1.1 ⟨ts' r, by have := hts'_mono (Fin.le_last r); omega⟩ = v' r
         then ‖ψ₀.ofLp ((BitString.equivFin m).symm (p.1.1 0))‖ ^ 2 *
            segWeight T m gs ψ₀ 0 a p.1.1
         else 0) *
        (if p.2.1 ⟨b - a, by omega⟩ = v (Fin.last (R + 1)) then
            segWeight T m gs ψ₀ a (M - a) p.2.1
         else 0))]
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have hleft :
          (∑ p1 : {h₁ : Fin (a + 1) → Fin (2 ^ m) // h₁ (Fin.last a) = v (Fin.last R).castSucc},
            if ∀ r : Fin (R + 1),
                p1.1 ⟨ts' r, by have := hts'_mono (Fin.le_last r); omega⟩ = v' r
            then ‖ψ₀.ofLp ((BitString.equivFin m).symm (p1.1 0))‖ ^ 2 *
              segWeight T m gs ψ₀ 0 a p1.1
            else 0) =
          checkpointProb T m gs ψ₀ ts' v' := by
        refine (sum_subtype_filter'
          (fun h₁ : Fin (a + 1) → Fin (2 ^ m) => h₁ (Fin.last a) = v (Fin.last R).castSucc) _
          (fun h₁ => if ∀ r : Fin (R + 1),
              h₁ ⟨ts' r, by have := hts'_mono (Fin.le_last r); omega⟩ = v' r
            then ‖ψ₀.ofLp ((BitString.equivFin m).symm (h₁ 0))‖ ^ 2 *
              segWeight T m gs ψ₀ 0 a h₁
            else 0) (fun _ => rfl)).trans ?_
        rw [← Finset.sum_filter]
        have hfeq :
            (Finset.univ.filter fun h₁ : Fin (a + 1) → Fin (2 ^ m) =>
              h₁ (Fin.last a) = v (Fin.last R).castSucc).filter
              (fun h₁ => ∀ r : Fin (R + 1),
                h₁ ⟨ts' r, by have := hts'_mono (Fin.le_last r); omega⟩ = v' r) =
            Finset.univ.filter fun h₁ : Fin (a + 1) → Fin (2 ^ m) =>
              ∀ r : Fin (R + 1),
                h₁ ⟨ts' r, by have := hts'_mono (Fin.le_last r); omega⟩ = v' r := by
          ext h₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro hall; exact hall (Fin.last R)
        rw [hfeq]
        exact ih a (by omega) ts' hts'_mono le_rfl v'
      have hright :
          (∑ p2 : {h₂ : Fin (M - a + 1) → Fin (2 ^ m) // h₂ 0 = v (Fin.last R).castSucc},
            if p2.1 ⟨b - a, by omega⟩ = v (Fin.last (R + 1)) then
              segWeight T m gs ψ₀ a (M - a) p2.1
            else 0) =
          hvTrans T m gs ψ₀ a (b - a) (v (Fin.last R).castSucc) (v (Fin.last (R + 1))) := by
        refine (sum_subtype_filter'
          (fun h₂ : Fin (M - a + 1) → Fin (2 ^ m) => h₂ 0 = v (Fin.last R).castSucc) _
          (fun h₂ => if h₂ ⟨b - a, by omega⟩ = v (Fin.last (R + 1)) then
              segWeight T m gs ψ₀ a (M - a) h₂
            else 0) (fun _ => rfl)).trans ?_
        rw [← Finset.sum_filter]
        have hfeq :
            ((Finset.univ.filter fun h₂ : Fin (M - a + 1) → Fin (2 ^ m) =>
                h₂ 0 = v (Fin.last R).castSucc).filter
              (fun h₂ => h₂ ⟨b - a, by omega⟩ = v (Fin.last (R + 1)))) =
            Finset.univ.filter fun h₂ : Fin (M - a + 1) → Fin (2 ^ m) =>
              h₂ ⟨b - a, by omega⟩ = v (Fin.last (R + 1)) ∧ h₂ 0 = v (Fin.last R).castSucc := by
          ext h₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
        rw [hfeq]
        have hcoe2 :
            (∑ h₂ ∈ (Finset.univ.filter fun h₂ : Fin (M - a + 1) → Fin (2 ^ m) =>
                h₂ ⟨b - a, by omega⟩ = v (Fin.last (R + 1)) ∧ h₂ 0 = v (Fin.last R).castSucc),
              segWeight T m gs ψ₀ a (M - a) h₂) =
            ∑ h₂ : {h₂ : Fin (M - a + 1) → Fin (2 ^ m) // h₂ ⟨b - a, by omega⟩ =
                v (Fin.last (R + 1))},
              if h₂.1 0 = v (Fin.last R).castSucc then segWeight T m gs ψ₀ a (M - a) h₂.1
              else 0 := by
          symm
          refine (sum_subtype_filter'
            (fun h₂ : Fin (M - a + 1) → Fin (2 ^ m) =>
              h₂ ⟨b - a, by omega⟩ = v (Fin.last (R + 1))) _
            (fun h₂ => if h₂ 0 = v (Fin.last R).castSucc then
                segWeight T m gs ψ₀ a (M - a) h₂
              else 0) (fun _ => rfl)).trans ?_
          rw [← Finset.sum_filter]
          congr 1; ext h₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hcoe2, Fintype.sum_equiv (splitPathEquiv (b - a) (M - a) (by omega)
            (v (Fin.last (R + 1)))) _
          (fun q => (if q.1.1 0 = v (Fin.last R).castSucc then
              segWeight T m gs ψ₀ a (b - a) q.1.1 else 0) *
            segWeight T m gs ψ₀ (a + (b - a)) ((M - a) - (b - a)) q.2.1)]
        · rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum]
          have hsuf2 : (∑ q2 : {h₃ : Fin ((M - a) - (b - a) + 1) → Fin (2 ^ m) //
              h₃ 0 = v (Fin.last (R + 1))},
              segWeight T m gs ψ₀ (a + (b - a)) ((M - a) - (b - a)) q2.1) = 1 := by
            rw [sum_subtype_filter]
            exact sum_segWeight_suffix T m gs hψ₀ _ _ _
          simp_rw [hsuf2, mul_one]
          refine (sum_subtype_filter'
            (fun h₁ : Fin (b - a + 1) → Fin (2 ^ m) =>
              h₁ (Fin.last (b - a)) = v (Fin.last (R + 1))) _
            (fun h₁ => if h₁ 0 = v (Fin.last R).castSucc then
                segWeight T m gs ψ₀ a (b - a) h₁
              else 0) (fun _ => rfl)).trans ?_
          rw [← Finset.sum_filter]
          have hfeq3 :
              ((Finset.univ.filter fun h₁ : Fin (b - a + 1) → Fin (2 ^ m) =>
                  h₁ (Fin.last (b - a)) = v (Fin.last (R + 1))).filter
                (fun h₁ => h₁ 0 = v (Fin.last R).castSucc)) =
              Finset.univ.filter fun h₁ : Fin (b - a + 1) → Fin (2 ^ m) =>
                h₁ 0 = v (Fin.last R).castSucc ∧
                  h₁ (Fin.last (b - a)) = v (Fin.last (R + 1)) := by
            ext h₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
          rw [hfeq3]
          exact sum_segWeight_endpoints T m gs ψ₀ a (b - a) _ _
        · intro h₂
          dsimp only [splitPathEquiv, Equiv.coe_fn_mk]
          rw [segWeight_split T m gs ψ₀ a (b - a) (M - a) (by omega) h₂.1]
          by_cases h0 : h₂.1 0 = v (Fin.last R).castSucc <;> simp [h0]
      simp_rw [hright, ← Finset.sum_mul, hleft]
      unfold checkpointProb
      rw [Fin.prod_univ_castSucc, mul_assoc]
      rfl
    · intro h
      simp only [splitPathEquiv, Equiv.coe_fn_mk]
      rw [segWeight_split T m gs ψ₀ 0 a M haM h.1]
      simp only [Nat.zero_add]
      have hba : a + (b - a) = b := by omega
      have hidx : (⟨a + (b - a), by omega⟩ : Fin (M + 1)) = ⟨b, by omega⟩ := Fin.ext hba
      simp only [hidx]
      by_cases h1 : ∀ r : Fin (R + 1),
          h.1 ⟨ts' r, by have := hts'_mono (Fin.le_last r); omega⟩ = v' r
      · by_cases h2 : h.1 ⟨b, by omega⟩ = v (Fin.last (R + 1))
        · simp [h1, h2, mul_assoc]
        · simp [h1, h2]
      · simp [h1]

/-- Exact checkpoint marginalization for `hiddenVariableHistoryProb` on any event depending only
on checkpoint states `r ↦ h (ts r)`. -/
theorem sum_hiddenVariableHistoryProb_checkpoint_event {T : HiddenVariableTheory}
    (hM : MarginalizationAxiom T) (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    {R : ℕ} (ts : Fin (R + 1) → ℕ) (hts_mono : Monotone ts) (hts_le : ts (Fin.last R) ≤ gs.length)
    (P : (Fin (R + 1) → Fin (2 ^ m)) → Prop) [DecidablePred P] :
    (∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
        P fun r => h ⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩),
        hiddenVariableHistoryProb T m gs ψ₀ h) =
      ∑ v ∈ Finset.univ.filter P, checkpointProb T m gs ψ₀ ts v := by
  have hprob_eq (h : Fin (gs.length + 1) → Fin (2 ^ m)) :
      hiddenVariableHistoryProb T m gs ψ₀ h =
        ‖ψ₀.ofLp ((BitString.equivFin m).symm (h 0))‖ ^ 2 *
          segWeight T m gs ψ₀ 0 gs.length h := by
    rw [hiddenVariableHistoryProb_eq]; unfold segWeight
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    simp only [hvStep, Nat.zero_add, t.isLt, ↓reduceDIte]
    exact congrArg (fun x => T.S (2 ^ m) (pureDensity (stateAt m gs ψ₀ t.val))
      ((gs[t.val]'t.isLt).unitary m) (h ⟨t.val, by omega⟩) x) (congrArg h (Fin.ext rfl))
  simp_rw [hprob_eq]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
      fun r : Fin (R + 1) => h ⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩)
    (t := Finset.univ.filter P)
    (fun h hh => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩)]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hfeq :
      ((Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
          P fun r => h ⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩).filter
        (fun h => (fun r => h ⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩) = v)) =
      Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
        ∀ r : Fin (R + 1), h ⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩ = v r := by
    ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
    exact ⟨fun hh => hh.2, fun hall => ⟨by
      have hvP := (Finset.mem_filter.mp hv).2
      convert hvP using 1; exact funext hall, hall⟩⟩
  rw [hfeq]
  exact sum_prefix_checkpoints hM m gs hψ₀ R gs.length le_rfl ts hts_mono hts_le v

/-- Total probability of all hidden-variable histories equals `1`. -/
theorem sum_hiddenVariableHistoryProb_eq_one {T : HiddenVariableTheory}
    (hM : MarginalizationAxiom T) (m : ℕ) (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1) :
    ∑ h : Fin (gs.length + 1) → Fin (2 ^ m), hiddenVariableHistoryProb T m gs ψ₀ h = 1 := by
  have h1 := sum_hiddenVariableHistoryProb_checkpoint_event hM m gs hψ₀
    (R := 0) (fun _ => 0) (fun _ _ _ => le_rfl) (Nat.zero_le _) (fun _ => True)
  simp only [Finset.filter_true] at h1
  rw [h1]
  have hcp : ∀ v : Fin 1 → Fin (2 ^ m),
      checkpointProb T m gs ψ₀ (fun _ => 0) v =
        ‖ψ₀.ofLp ((BitString.equivFin m).symm (v 0))‖ ^ 2 := fun v => by
    simp [checkpointProb, stateAt_zero]
  simp_rw [hcp]
  let e : (Fin 1 → Fin (2 ^ m)) ≃ (Fin m → Bool) :=
    (Equiv.funUnique (Fin 1) (Fin (2 ^ m))).trans (BitString.equivFin m).symm
  rw [Fintype.sum_equiv e (fun v => ‖ψ₀.ofLp ((BitString.equivFin m).symm (v 0))‖ ^ 2)
      (fun x => ‖ψ₀.ofLp x‖ ^ 2) fun _ => rfl,
    ← EuclideanSpace.norm_sq_eq, hψ₀, one_pow]

/-- **Universal Geometric Avoidance Bound**: if an invariant set `Inv` is preserved across every
checkpoint interval `[ts r, ts (r + 1))` and every state in `Inv \ Target` hits `Target` in round
`r` with probability `≥ δ`, then the probability of starting in `Inv` and avoiding `Target` at
every checkpoint `0, …, R` is at most `(∑ u ∈ Inv, p_{ts 0}(u)) * (1 - δ) ^ R`. -/
theorem sum_checkpointProb_avoid_le (T : HiddenVariableTheory) (m : ℕ) (gs : List DQPGate)
    {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1) :
    ∀ (R : ℕ) (ts : Fin (R + 1) → ℕ)
      (Inv Target : Finset (Fin (2 ^ m))) (δ : ℝ),
      0 ≤ δ → δ ≤ 1 →
      (∀ r : Fin R, IsMatrixBlock
        (hvTrans T m gs ψ₀ (ts r.castSucc) (ts r.succ - ts r.castSucc))
        (Inv : Set (Fin (2 ^ m)))) →
      (∀ (r : Fin R) (u : Fin (2 ^ m)), u ∈ Inv → u ∉ Target →
        δ ≤ ∑ w ∈ Target,
          hvTrans T m gs ψ₀ (ts r.castSucc) (ts r.succ - ts r.castSucc) u w) →
      (∑ v ∈ (Finset.univ.filter fun v : Fin (R + 1) → Fin (2 ^ m) =>
          v 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v r ∉ Target),
          checkpointProb T m gs ψ₀ ts v) ≤
        (∑ u ∈ Inv, ‖(stateAt m gs ψ₀ (ts 0)).ofLp ((BitString.equivFin m).symm u)‖ ^ 2) *
          (1 - δ) ^ R := by
  intro R
  induction R with
  | zero =>
    intro ts Inv Target δ _ _ _ _
    rw [pow_zero, mul_one]
    let e : (Fin 1 → Fin (2 ^ m)) ≃ Fin (2 ^ m) := Equiv.funUnique (Fin 1) (Fin (2 ^ m))
    have hsum :
        (∑ v ∈ (Finset.univ.filter fun v : Fin 1 → Fin (2 ^ m) =>
            v 0 ∈ Inv ∧ ∀ r : Fin 1, v r ∉ Target), checkpointProb T m gs ψ₀ ts v) =
        ∑ u ∈ (Inv.filter fun u => u ∉ Target),
          ‖(stateAt m gs ψ₀ (ts 0)).ofLp ((BitString.equivFin m).symm u)‖ ^ 2 := by
      refine Finset.sum_nbij' (fun v => v 0) (fun u _ => u) ?_ ?_ ?_ ?_ ?_
      · intro v hv
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨h1, h2 0⟩
      · intro u hu
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, fun _ => h2⟩
      · intro v _; funext r; rw [Fin.eq_zero r]
      · intro _ _; rfl
      · intro v _; simp [checkpointProb]
    rw [hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  | succ R ih =>
    intro ts Inv Target δ hδ0 hδ1 hInv hHit
    let ts' : Fin (R + 1) → ℕ := fun r => ts r.castSucc
    let Mlast := hvTrans T m gs ψ₀ (ts (Fin.last R).castSucc)
      (ts (Fin.last (R + 1)) - ts (Fin.last R).castSucc)
    have hMlast_st := isRowStochastic_hvTrans T m gs hψ₀ (ts (Fin.last R).castSucc)
      (ts (Fin.last (R + 1)) - ts (Fin.last R).castSucc)
    have hMlast_blk : IsMatrixBlock Mlast (Inv : Set (Fin (2 ^ m))) := hInv (Fin.last R)
    let e : (Fin (R + 2) → Fin (2 ^ m)) ≃ (Fin (R + 1) → Fin (2 ^ m)) × Fin (2 ^ m) :=
      { toFun := fun v => (fun r => v r.castSucc, v (Fin.last (R + 1)))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun v => funext fun r => by
          cases r using Fin.lastCases with
          | last => simp
          | cast j => simp
        right_inv := fun ⟨v', w⟩ => Prod.ext (funext fun j => by simp) (by simp) }
    have hsplit :
        (∑ v ∈ (Finset.univ.filter fun v : Fin (R + 2) → Fin (2 ^ m) =>
            v 0 ∈ Inv ∧ ∀ r : Fin (R + 2), v r ∉ Target), checkpointProb T m gs ψ₀ ts v) =
        ∑ v' ∈ (Finset.univ.filter fun v' : Fin (R + 1) → Fin (2 ^ m) =>
            v' 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v' r ∉ Target),
          checkpointProb T m gs ψ₀ ts' v' *
            ∑ w ∈ (Finset.univ.filter fun w : Fin (2 ^ m) => w ∉ Target),
              Mlast (v' (Fin.last R)) w := by
      rw [Finset.sum_filter, Fintype.sum_equiv e _ (fun p =>
          if (p.1 0 ∈ Inv ∧ ∀ r : Fin (R + 1), p.1 r ∉ Target) ∧ p.2 ∉ Target then
            checkpointProb T m gs ψ₀ ts' p.1 * Mlast (p.1 (Fin.last R)) p.2
          else 0)]
      · rw [Fintype.sum_prod_type]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v' _ => ?_
        by_cases hv' : v' 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v' r ∉ Target
        · have htr : (v' 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v' r ∉ Target) = True :=
            propext ⟨fun _ => trivial, fun _ => hv'⟩
          simp only [htr, true_and, ↓reduceIte, Finset.mul_sum]
          rw [Finset.sum_filter]
        · simp [hv']
      · intro v
        dsimp only [e]
        have hiff : (v 0 ∈ Inv ∧ ∀ r : Fin (R + 2), v r ∉ Target) ↔
            ((v 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v r.castSucc ∉ Target) ∧
              v (Fin.last (R + 1)) ∉ Target) := by
          constructor
          · rintro ⟨h0, hall⟩
            exact ⟨⟨h0, fun j => hall j.castSucc⟩, hall (Fin.last (R + 1))⟩
          · rintro ⟨⟨h0, hall⟩, hlast⟩
            refine ⟨h0, fun r => ?_⟩
            cases r using Fin.lastCases with
            | last => exact hlast
            | cast j => exact hall j
        have hcp : checkpointProb T m gs ψ₀ ts v =
            checkpointProb T m gs ψ₀ ts' (fun r => v r.castSucc) *
              Mlast (v (Fin.last R).castSucc) (v (Fin.last (R + 1))) := by
          unfold checkpointProb
          rw [Fin.prod_univ_castSucc, mul_assoc]
          rfl
        simp only [hiff, hcp]; rfl
    have hstay_inv : ∀ v' : Fin (R + 1) → Fin (2 ^ m),
        v' 0 ∈ Inv → v' (Fin.last R) ∉ Inv → checkpointProb T m gs ψ₀ ts' v' = 0 := by
      intro v' hv0 hvlast
      have hex : ∃ r : Fin R, v' r.castSucc ∈ Inv ∧ v' r.succ ∉ Inv := by
        by_contra hno
        have hall : ∀ k : ℕ, (hk : k ≤ R) → v' ⟨k, by omega⟩ ∈ Inv := by
          intro k
          induction k with
          | zero => intro _; exact hv0
          | succ k ihk =>
            intro hk
            by_contra hnot
            exact hno ⟨⟨k, by omega⟩, ihk (by omega), hnot⟩
        exact hvlast (hall R le_rfl)
      obtain ⟨r, hr1, hr2⟩ := hex
      unfold checkpointProb
      have h0 : hvTrans T m gs ψ₀ (ts' r.castSucc) (ts' r.succ - ts' r.castSucc)
          (v' r.castSucc) (v' r.succ) = 0 :=
        hInv r.castSucc _ _ (Or.inl ⟨hr1, hr2⟩)
      rw [Finset.prod_eq_zero (Finset.mem_univ r) h0, mul_zero]
    rw [hsplit]
    calc (∑ v' ∈ (Finset.univ.filter fun v' : Fin (R + 1) → Fin (2 ^ m) =>
            v' 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v' r ∉ Target),
          checkpointProb T m gs ψ₀ ts' v' *
            ∑ w ∈ (Finset.univ.filter fun w : Fin (2 ^ m) => w ∉ Target),
              Mlast (v' (Fin.last R)) w)
        ≤ ∑ v' ∈ (Finset.univ.filter fun v' : Fin (R + 1) → Fin (2 ^ m) =>
            v' 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v' r ∉ Target),
          checkpointProb T m gs ψ₀ ts' v' * (1 - δ) := by
          refine Finset.sum_le_sum fun v' hv' => ?_
          obtain ⟨hv0, hv_avoid⟩ := (Finset.mem_filter.mp hv').2
          by_cases hlast : v' (Fin.last R) ∈ Inv
          · refine mul_le_mul_of_nonneg_left ?_ (checkpointProb_nonneg T m gs hψ₀ ts' v')
            have htot := hMlast_st.2 (v' (Fin.last R))
            have hcomp :
                (∑ w ∈ (Finset.univ.filter fun w : Fin (2 ^ m) => w ∉ Target),
                  Mlast (v' (Fin.last R)) w) +
                (∑ w ∈ Target, Mlast (v' (Fin.last R)) w) = 1 := by
              rw [← htot]
              have hdisj : Disjoint
                  (Finset.univ.filter fun w : Fin (2 ^ m) => w ∉ Target) Target :=
                Finset.disjoint_left.mpr fun w hw => (Finset.mem_filter.mp hw).2
              rw [← Finset.sum_union hdisj]
              congr 1; ext w
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact (em (w ∈ Target)).symm
            have hhit := hHit (Fin.last R) (v' (Fin.last R)) hlast (hv_avoid (Fin.last R))
            rw [Fin.succ_last] at hhit
            change δ ≤ ∑ w ∈ Target, Mlast (v' (Fin.last R)) w at hhit
            linarith
          · rw [hstay_inv v' hv0 hlast, zero_mul, zero_mul]
      _ = (∑ v' ∈ (Finset.univ.filter fun v' : Fin (R + 1) → Fin (2 ^ m) =>
            v' 0 ∈ Inv ∧ ∀ r : Fin (R + 1), v' r ∉ Target),
          checkpointProb T m gs ψ₀ ts' v') * (1 - δ) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((∑ u ∈ Inv, ‖(stateAt m gs ψ₀ (ts 0)).ofLp ((BitString.equivFin m).symm u)‖ ^ 2) *
            (1 - δ) ^ R) * (1 - δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact ih ts' Inv Target δ hδ0 hδ1 (fun r => hInv r.castSucc) (fun r => hHit r.castSucc)
      _ = (∑ u ∈ Inv, ‖(stateAt m gs ψ₀ (ts 0)).ofLp ((BitString.equivFin m).symm u)‖ ^ 2) *
            (1 - δ) ^ (R + 1) := by rw [pow_succ, mul_assoc]


end Papers.arxiv_2403_02543
