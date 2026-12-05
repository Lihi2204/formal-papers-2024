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
public import Papers.arxiv_2403_02543.PDQMASimPoly

import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.PDQMASimCore

/-!
# Analytical Core for Fixed-Point `DQMA` Simulation over `T_flow`

This module establishes the analytical and integer-simulation primitives for `DQMA ⊆ NEXP`:
1. Exact support predicate `dqpGateSupp`, matrix-entry modulus lower bound `≥ 1 / √2` on support,
   coordinatewise action `DQPGate.eval_apply`, and pure-state conjugation `pureDensity_conj_eq`.
2. Pure-integer certificate `checkInvSqrt2Cert` for `1 / √2` and contractive fixed-point integer
   trajectory simulation (`simDQPGateStep`, `simDQPTrajectory`) with uniform denominator `D^{t+1}`.
3. Support-simplified KKT primal-dual completeness (`exists_bounded_dqp_kkt_dual`) and soundness
   (`flowJoint_norm_sq_sub_le_of_dqp_kkt`) for `DQPGate` unitaries without storing `γ`.
4. Zero-threshold Markov-chain `L¹` history telescoping bound (`markov_history_l1_sub_le`).

## Main definitions

* `Papers.arxiv_2403_02543.dqpGateSupp`: exact support predicate of `g.unitary m`.
* `Papers.arxiv_2403_02543.checkInvSqrt2Cert`: pure-integer certificate for `1 / √2`.
* `Papers.arxiv_2403_02543.simDQPGateStep`, `simDQPTrajectory`: uniform-denominator integer
  state-vector simulator for `DQPGate` circuits.

## Main results

* `Papers.arxiv_2403_02543.exists_bounded_dqp_kkt_dual`,
  `Papers.arxiv_2403_02543.flowJoint_norm_sq_sub_le_of_dqp_kkt`: `γ`-free KKT completeness and
  soundness for `DQPGate` unitaries.
* `Papers.arxiv_2403_02543.norm_stateAtApprox_sub_le`: contractive linear error bound for
  approximate `DQPGate` state trajectories.
* `Papers.arxiv_2403_02543.markov_history_l1_sub_le`: `L¹` total-variation bound between exact
  and approximate hidden-variable history distributions.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.BitString Matrix Finset Real
open scoped BigOperators

/-! ### Part 1: `DQPGate` Support, Coordinatewise Action, and `pureDensity` Conjugation -/

/-- Exact support predicate for `(g.unitary m) j i ≠ 0` on `0 ≤ i, j < 2 ^ m`. -/
@[expose] def dqpGateSupp (g : DQPGate) (i j : ℕ) : Bool :=
  match g with
  | .not t => j == (i ^^^ 2 ^ t)
  | .cnot c t => j == (if 0 < (i &&& 2 ^ c) then i ^^^ 2 ^ t else i)
  | .toffoli c₁ c₂ t =>
      j == (if 0 < (i &&& 2 ^ c₁) && 0 < (i &&& 2 ^ c₂) then i ^^^ 2 ^ t else i)
  | .hadamard t => (j == i) || (j == (i ^^^ 2 ^ t))
  | .phaseT _ => j == i

@[simp] theorem dqpGateSupp_not (t i j : ℕ) :
    dqpGateSupp (.not t) i j = (j == (i ^^^ 2 ^ t)) := rfl
@[simp] theorem dqpGateSupp_cnot (c t i j : ℕ) :
    dqpGateSupp (.cnot c t) i j = (j == (if 0 < (i &&& 2 ^ c) then i ^^^ 2 ^ t else i)) := rfl
@[simp] theorem dqpGateSupp_toffoli (c₁ c₂ t i j : ℕ) :
    dqpGateSupp (.toffoli c₁ c₂ t) i j =
      (j == (if 0 < (i &&& 2 ^ c₁) && 0 < (i &&& 2 ^ c₂) then i ^^^ 2 ^ t else i)) := rfl
@[simp] theorem dqpGateSupp_hadamard (t i j : ℕ) :
    dqpGateSupp (.hadamard t) i j = ((j == i) || (j == (i ^^^ 2 ^ t))) := rfl
@[simp] theorem dqpGateSupp_phaseT (t i j : ℕ) :
    dqpGateSupp (.phaseT t) i j = (j == i) := rfl

theorem exp_I_pi_div_four :
    Complex.exp (Complex.I * (π / 4)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I := by
  have h1 : Complex.I * ((π : ℂ) / 4) = ((π / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
    exact Real.sq_sqrt (by norm_num)
  rw [hsq]

private theorem agree_off_single_iff {m : ℕ} (t : Fin m) (y x : Fin m → Bool) :
    (∀ j : Fin m, (¬ ∃ _ : Fin 1, t = j) → y j = x j) ↔
      y = x ∨ y = Function.update x t (!x t) := by
  constructor
  · intro hall
    by_cases hyt : y t = x t
    · left; funext j
      by_cases hj : t = j
      · subst hj; exact hyt
      · exact hall j fun ⟨_, h⟩ => hj h
    · right; funext j
      by_cases hj : j = t
      · subst hj; rw [Function.update_self]
        cases hy : y j <;> cases hx : x j <;> simp_all
      · rw [Function.update_of_ne hj]
        exact hall j fun ⟨_, h⟩ => hj h.symm
  · rintro (rfl | rfl) j hj
    · rfl
    · exact Function.update_of_ne (fun h => hj ⟨0, h.symm⟩) _ _

private theorem agree_off_two_iff {m : ℕ} {c t : Fin m} (hct : c ≠ t) (y x : Fin m → Bool) :
    (∀ j : Fin m, (¬ ∃ i : Fin 2, (if i = 0 then c else t) = j) → y j = x j) ∧
      (y c = x c ∧ y t = (x t ^^ x c)) ↔
      y = if x c then Function.update x t (!x t) else x := by
  constructor
  · rintro ⟨hall, hxc, hxt⟩
    funext j
    by_cases h1 : j = c
    · subst h1
      cases hx : x j
      · simp [hxc, hx]
      · simp [hxc, hx, Function.update_of_ne hct]
    · by_cases h2 : j = t
      · subst h2
        cases hx : x c <;> simp [hxt, hx]
      · have hj := hall j (by
          rintro ⟨i, hi⟩; fin_cases i
          · exact h1 hi.symm
          · exact h2 hi.symm)
        cases hx : x c <;> simp [hj, Function.update_of_ne h2]
  · intro hy; subst hy
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · have hjt : j ≠ t := fun h => hj ⟨1, by simp [h]⟩
      cases x c <;> simp [Function.update_of_ne hjt]
    · cases hx : x c <;> simp [hx, Function.update_of_ne hct]
    · cases x c <;> simp

private theorem agree_off_three_iff {m : ℕ} {c₁ c₂ t : Fin m}
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (y x : Fin m → Bool) :
    (∀ j : Fin m,
        (¬ ∃ i : Fin 3, (match i with | ⟨0, _⟩ => c₁ | ⟨1, _⟩ => c₂ | ⟨2, _⟩ => t) = j) →
        y j = x j) ∧
      (y c₁ = x c₁ ∧ y c₂ = x c₂ ∧ y t = (x t ^^ (x c₁ && x c₂))) ↔
      y = if x c₁ && x c₂ then Function.update x t (!x t) else x := by
  constructor
  · rintro ⟨hall, h1, h2, ht⟩
    funext j
    by_cases hj1 : j = c₁
    · subst hj1
      cases hx : x j && x c₂ <;> simp [h1, Function.update_of_ne h1t]
    · by_cases hj2 : j = c₂
      · subst hj2
        cases hx : x c₁ && x j <;> simp [h2, Function.update_of_ne h2t]
      · by_cases hjt : j = t
        · subst hjt
          cases hx : x c₁ && x c₂ <;> simp [ht, hx]
        · have hj := hall j (by
            rintro ⟨i, hi⟩; fin_cases i
            · exact hj1 hi.symm
            · exact hj2 hi.symm
            · exact hjt hi.symm)
          cases hx : x c₁ && x c₂ <;> simp [hj, Function.update_of_ne hjt]
  · intro hy; subst hy
    refine ⟨fun j hj => ?_, ?_, ?_, ?_⟩
    · have hjt : j ≠ t := fun h => hj ⟨2, by simp [h]⟩
      cases x c₁ && x c₂ <;> simp [Function.update_of_ne hjt]
    · cases x c₁ && x c₂ <;> simp [Function.update_of_ne h1t]
    · cases x c₁ && x c₂ <;> simp [Function.update_of_ne h2t]
    · cases x c₁ && x c₂ <;> simp

theorem dqpGate_unitary_off_supp {m : ℕ} {g : DQPGate} (hg : g.WellFormed m)
    (i j : Fin (2 ^ m)) (hoff : dqpGateSupp g i.val j.val = false) :
    (g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) j i = 0 := by
  set x := (BitString.equivFin m).symm i
  set y := (BitString.equivFin m).symm j
  have hi_eq : (BitString.equivFin m x).val = i.val := congrArg Fin.val (Equiv.apply_symm_apply _ i)
  have hj_eq : (BitString.equivFin m y).val = j.val := congrArg Fin.val (Equiv.apply_symm_apply _ j)
  cases g with
  | not t =>
    rw [DQPGate.wellFormed_not] at hg
    simp only [DQPGate.unitary_eq, DQPGate.toPlacedGate_not, hg, ↓reduceDIte, reindexUnitary_apply,
      PlacedGate.matrix_apply, Gate.not, Gate.ofInvolutive,
      Gate.ofPerm_apply]
    split_ifs with hall hperm
    · exfalso
      have hy_eq : y = Function.update x ⟨t, hg⟩ (!x ⟨t, hg⟩) := by
        funext k
        by_cases hk : k = ⟨t, hg⟩
        · subst hk; rw [Function.update_self]
          exact congrFun hperm 0
        · rw [Function.update_of_ne hk]
          exact hall k fun ⟨_, h⟩ => hk h.symm
      have hjv : j.val = i.val ^^^ 2 ^ t := by
        rw [← hj_eq, hy_eq, equivFin_update_not m x hg, hi_eq]
      simp [dqpGateSupp, hjv] at hoff
    · rfl
    · rfl
  | cnot c t =>
    rw [DQPGate.wellFormed_cnot] at hg
    rw [DQPGate.unitary_eq, DQPGate.toPlacedGate_cnot]
    rw [dite_eq_left hg]
    simp only [reindexUnitary_apply, PlacedGate.matrix_apply, Gate.cnot,
      Gate.ofInvolutive, Gate.ofPerm_apply]
    split_ifs with hall hperm
    · exfalso
      have hct : (⟨c, hg.1⟩ : Fin m) ≠ ⟨t, hg.2.1⟩ := Fin.ne_of_val_ne hg.2.2
      have h0 : y ⟨c, hg.1⟩ = x ⟨c, hg.1⟩ := by
        have h := congrFun hperm 0
        dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, Function.comp_apply] at h
        simpa using h
      have h1 : y ⟨t, hg.2.1⟩ = (x ⟨t, hg.2.1⟩ ^^ x ⟨c, hg.1⟩) := by
        have h := congrFun hperm 1
        dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, Function.comp_apply] at h
        simpa using h
      have hy_eq := (agree_off_two_iff hct y x).mp ⟨hall, h0, h1⟩
      have hbitc : (0 < (i.val &&& 2 ^ c)) ↔ x ⟨c, hg.1⟩ = true := by
        rw [← hi_eq, nat_and_two_pow_pos_iff, testBit_equivFin m x hg.1]
      have hjv : j.val = if 0 < (i.val &&& 2 ^ c) then i.val ^^^ 2 ^ t else i.val := by
        by_cases hxc : x ⟨c, hg.1⟩ = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (hbitc.mpr hxc))]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hxc)] at hy_eq
          rw [← hj_eq, hy_eq, equivFin_update_not m x hg.2.1, hi_eq]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hxc (hbitc.mp h)))]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hxc)] at hy_eq
          rw [← hj_eq, hy_eq, hi_eq]
      simp [dqpGateSupp, hjv] at hoff
    · rfl
    · rfl
  | toffoli c₁ c₂ t =>
    rw [DQPGate.wellFormed_toffoli] at hg
    rw [DQPGate.unitary_eq, DQPGate.toPlacedGate_toffoli]
    rw [dite_eq_left hg]
    simp only [reindexUnitary_apply, PlacedGate.matrix_apply, Gate.toffoli,
      Gate.ofInvolutive, Gate.ofPerm_apply]
    split_ifs with hall hperm
    · exfalso
      have h12 : (⟨c₁, hg.1⟩ : Fin m) ≠ ⟨c₂, hg.2.1⟩ := Fin.ne_of_val_ne hg.2.2.2.1
      have h1t : (⟨c₁, hg.1⟩ : Fin m) ≠ ⟨t, hg.2.2.1⟩ := Fin.ne_of_val_ne hg.2.2.2.2.1
      have h2t : (⟨c₂, hg.2.1⟩ : Fin m) ≠ ⟨t, hg.2.2.1⟩ := Fin.ne_of_val_ne hg.2.2.2.2.2
      have h0 : y ⟨c₁, hg.1⟩ = x ⟨c₁, hg.1⟩ := by
        have h := congrFun hperm 0
        dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, Function.comp_apply] at h
        simpa using h
      have h1 : y ⟨c₂, hg.2.1⟩ = x ⟨c₂, hg.2.1⟩ := by
        have h := congrFun hperm 1
        dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, Function.comp_apply] at h
        simpa using h
      have h2 : y ⟨t, hg.2.2.1⟩ = (x ⟨t, hg.2.2.1⟩ ^^ (x ⟨c₁, hg.1⟩ && x ⟨c₂, hg.2.1⟩)) := by
        have h := congrFun hperm 2
        dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, Function.comp_apply] at h
        simpa using h
      have hy_eq := (agree_off_three_iff h12 h1t h2t y x).mp ⟨hall, h0, h1, h2⟩
      have hbit1 : decide (0 < (i.val &&& 2 ^ c₁)) = x ⟨c₁, hg.1⟩ := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, ← hi_eq, nat_and_two_pow_pos_iff,
          testBit_equivFin m x hg.1]
      have hbit2 : decide (0 < (i.val &&& 2 ^ c₂)) = x ⟨c₂, hg.2.1⟩ := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, ← hi_eq, nat_and_two_pow_pos_iff,
          testBit_equivFin m x hg.2.1]
      have hjv : j.val =
          if decide (0 < (i.val &&& 2 ^ c₁)) && decide (0 < (i.val &&& 2 ^ c₂)) then
            i.val ^^^ 2 ^ t
          else i.val := by
        rw [hbit1, hbit2]
        cases hxc : x ⟨c₁, hg.1⟩ && x ⟨c₂, hg.2.1⟩
        · simp only [hxc, Bool.false_eq_true, ↓reduceIte] at hy_eq ⊢
          rw [← hj_eq, hy_eq, hi_eq]
        · simp only [hxc, ↓reduceIte] at hy_eq ⊢
          rw [← hj_eq, hy_eq, equivFin_update_not m x hg.2.2.1, hi_eq]
      simp [dqpGateSupp, hjv] at hoff
    · rfl
    · rfl
  | hadamard t =>
    rw [DQPGate.wellFormed_hadamard] at hg
    simp only [DQPGate.unitary_eq, DQPGate.toPlacedGate_hadamard, hg, ↓reduceDIte,
      reindexUnitary_apply,
      PlacedGate.matrix_apply]
    split_ifs with hall
    · exfalso
      rcases (agree_off_single_iff ⟨t, hg⟩ y x).mp hall with hEq | hFlip
      · have hjv : j.val = i.val := by rw [← hj_eq, hEq, hi_eq]
        simp [dqpGateSupp, hjv] at hoff
      · have hjv : j.val = i.val ^^^ 2 ^ t := by
          rw [← hj_eq, hFlip, equivFin_update_not m x hg, hi_eq]
        simp [dqpGateSupp, hjv] at hoff
    · rfl
  | phaseT t =>
    rw [DQPGate.wellFormed_phaseT] at hg
    simp only [DQPGate.unitary_eq, DQPGate.toPlacedGate_phaseT, hg, ↓reduceDIte,
      reindexUnitary_apply,
      PlacedGate.matrix_apply, Gate.phaseT_apply]
    change (if ∀ k, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = x k then
      if y ⟨t, hg⟩ = x ⟨t, hg⟩ then
        if x ⟨t, hg⟩ then Complex.exp (Complex.I * (π / 4)) else 1
      else 0
     else 0) = 0
    by_cases hall : ∀ k, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = x k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      by_cases hyt : y ⟨t, hg⟩ = x ⟨t, hg⟩
      · exfalso
        have hy_eq : y = x := by
          funext k
          by_cases hk : k = ⟨t, hg⟩
          · subst hk; exact hyt
          · exact hall k fun ⟨_, h⟩ => hk h.symm
        have hjv : j.val = i.val := by rw [← hj_eq, hy_eq, hi_eq]
        simp [dqpGateSupp, hjv] at hoff
      · exact ite_eq_right_of_eq_false _ _ (eq_false hyt)
    · exact ite_eq_right_of_eq_false _ _ (eq_false hall)

theorem dqpGate_unitary_norm_ge_on_supp {m : ℕ} {g : DQPGate} (hg : g.WellFormed m)
    (i j : Fin (2 ^ m)) (hon : dqpGateSupp g i.val j.val = true) :
    (Real.sqrt 2)⁻¹ ≤ ‖(g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) j i‖ := by
  set x := (BitString.equivFin m).symm i
  set y := (BitString.equivFin m).symm j
  have hi_eq : (BitString.equivFin m x).val = i.val := congrArg Fin.val (Equiv.apply_symm_apply _ i)
  have hj_eq : (BitString.equivFin m y).val = j.val := congrArg Fin.val (Equiv.apply_symm_apply _ j)
  have hinv_le1 : (Real.sqrt 2)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by norm_num)
  have heq_of_val {z : Fin m → Bool} (hv : j.val = (BitString.equivFin m z).val) : y = z := by
    have : BitString.equivFin m y = BitString.equivFin m z := Fin.ext (hj_eq.trans hv)
    exact (BitString.equivFin m).injective this
  cases g with
  | not t =>
    rw [DQPGate.wellFormed_not] at hg
    have hjv : j.val = i.val ^^^ 2 ^ t := by simpa [dqpGateSupp] using hon
    have hy_eq : y = Function.update x ⟨t, hg⟩ (!x ⟨t, hg⟩) :=
      heq_of_val (by rw [equivFin_update_not m x hg, hi_eq, hjv])
    have hall : ∀ k : Fin m, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = x k :=
      (agree_off_single_iff ⟨t, hg⟩ y x).mpr (Or.inr hy_eq)
    have hperm : y ∘ (fun _ : Fin 1 => (⟨t, hg⟩ : Fin m)) = fun _ => !x ⟨t, hg⟩ := by
      funext _; simp [hy_eq]
    simp only [DQPGate.unitary_eq, DQPGate.toPlacedGate_not, hg, ↓reduceDIte, reindexUnitary_apply,
      PlacedGate.matrix_apply, Gate.not, Gate.ofInvolutive,
      Gate.ofPerm_apply]
    change (Real.sqrt 2)⁻¹ ≤
      ‖if ∀ k, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = x k then
        if y ∘ (fun _ : Fin 1 => (⟨t, hg⟩ : Fin m)) = fun _ => !x ⟨t, hg⟩ then (1 : ℂ) else 0
       else 0‖
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ite_eq_left_of_eq_true _ _ (eq_true hperm),
      norm_one]
    exact hinv_le1
  | cnot c t =>
    rw [DQPGate.wellFormed_cnot] at hg
    have hjv : j.val = if 0 < (i.val &&& 2 ^ c) then i.val ^^^ 2 ^ t else i.val := by
      simpa [dqpGateSupp] using hon
    have hbitc : (0 < (i.val &&& 2 ^ c)) ↔ x ⟨c, hg.1⟩ = true := by
      rw [← hi_eq, nat_and_two_pow_pos_iff, testBit_equivFin m x hg.1]
    have hy_eq : y = if x ⟨c, hg.1⟩ then Function.update x ⟨t, hg.2.1⟩ (!x ⟨t, hg.2.1⟩) else x := by
      by_cases hxc : x ⟨c, hg.1⟩ = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hxc)]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (hbitc.mpr hxc))] at hjv
        exact heq_of_val (by rw [equivFin_update_not m x hg.2.1, hi_eq, hjv])
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxc)]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hxc (hbitc.mp h)))] at hjv
        exact heq_of_val (by rw [hi_eq, hjv])
    have hct : (⟨c, hg.1⟩ : Fin m) ≠ ⟨t, hg.2.1⟩ := Fin.ne_of_val_ne hg.2.2
    obtain ⟨hall, h0, h1⟩ := (agree_off_two_iff hct y x).mpr hy_eq
    have hperm : y ∘ (fun a : Fin 2 => if a = 0 then (⟨c, hg.1⟩ : Fin m) else ⟨t, hg.2.1⟩) =
        Function.update (x ∘ fun a : Fin 2 => if a = 0 then ⟨c, hg.1⟩ else ⟨t, hg.2.1⟩) 1
          (x ⟨t, hg.2.1⟩ ^^ x ⟨c, hg.1⟩) := by
      funext a; fin_cases a <;> simp [h0, h1]
    rw [DQPGate.unitary_eq, DQPGate.toPlacedGate_cnot]
    rw [dite_eq_left hg]
    simp only [reindexUnitary_apply, PlacedGate.matrix_apply, Gate.cnot,
      Gate.ofInvolutive, Gate.ofPerm_apply]
    change (Real.sqrt 2)⁻¹ ≤
      ‖if ∀ k, (¬ ∃ a : Fin 2, (if a = 0 then (⟨c, hg.1⟩ : Fin m) else ⟨t, hg.2.1⟩) = k) →
            y k = x k then
        if y ∘ (fun a : Fin 2 => if a = 0 then (⟨c, hg.1⟩ : Fin m) else ⟨t, hg.2.1⟩) =
            Function.update (x ∘ fun a : Fin 2 => if a = 0 then ⟨c, hg.1⟩ else ⟨t, hg.2.1⟩) 1
              (x ⟨t, hg.2.1⟩ ^^ x ⟨c, hg.1⟩) then (1 : ℂ) else 0
       else 0‖
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ite_eq_left_of_eq_true _ _ (eq_true hperm),
      norm_one]
    exact hinv_le1
  | toffoli c₁ c₂ t =>
    rw [DQPGate.wellFormed_toffoli] at hg
    have hjv : j.val =
        if decide (0 < (i.val &&& 2 ^ c₁)) && decide (0 < (i.val &&& 2 ^ c₂)) then
          i.val ^^^ 2 ^ t
        else i.val := by simpa [dqpGateSupp] using hon
    have hbit1 : decide (0 < (i.val &&& 2 ^ c₁)) = x ⟨c₁, hg.1⟩ := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ← hi_eq, nat_and_two_pow_pos_iff,
        testBit_equivFin m x hg.1]
    have hbit2 : decide (0 < (i.val &&& 2 ^ c₂)) = x ⟨c₂, hg.2.1⟩ := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ← hi_eq, nat_and_two_pow_pos_iff,
        testBit_equivFin m x hg.2.1]
    rw [hbit1, hbit2] at hjv
    have hy_eq : y = if x ⟨c₁, hg.1⟩ && x ⟨c₂, hg.2.1⟩ then
        Function.update x ⟨t, hg.2.2.1⟩ (!x ⟨t, hg.2.2.1⟩) else x := by
      cases hxc : x ⟨c₁, hg.1⟩ && x ⟨c₂, hg.2.1⟩
      · simp only [hxc, Bool.false_eq_true, ↓reduceIte] at hjv ⊢
        exact heq_of_val (by rw [hi_eq, hjv])
      · simp only [hxc, ↓reduceIte] at hjv ⊢
        exact heq_of_val (by rw [equivFin_update_not m x hg.2.2.1, hi_eq, hjv])
    have h12 : (⟨c₁, hg.1⟩ : Fin m) ≠ ⟨c₂, hg.2.1⟩ := Fin.ne_of_val_ne hg.2.2.2.1
    have h1t : (⟨c₁, hg.1⟩ : Fin m) ≠ ⟨t, hg.2.2.1⟩ := Fin.ne_of_val_ne hg.2.2.2.2.1
    have h2t : (⟨c₂, hg.2.1⟩ : Fin m) ≠ ⟨t, hg.2.2.1⟩ := Fin.ne_of_val_ne hg.2.2.2.2.2
    obtain ⟨hall, h0, h1, h2⟩ := (agree_off_three_iff h12 h1t h2t y x).mpr hy_eq
    let w3 : Fin 3 → Fin m := fun a =>
      match a with | ⟨0, _⟩ => ⟨c₁, hg.1⟩ | ⟨1, _⟩ => ⟨c₂, hg.2.1⟩ | ⟨2, _⟩ => ⟨t, hg.2.2.1⟩
    have hperm : y ∘ w3 =
        Function.update (x ∘ w3) 2 (x ⟨t, hg.2.2.1⟩ ^^ (x ⟨c₁, hg.1⟩ && x ⟨c₂, hg.2.1⟩)) := by
      funext a; fin_cases a <;> simp [w3, h0, h1, h2]
    rw [DQPGate.unitary_eq, DQPGate.toPlacedGate_toffoli]
    rw [dite_eq_left hg]
    simp only [reindexUnitary_apply, PlacedGate.matrix_apply, Gate.toffoli,
      Gate.ofInvolutive, Gate.ofPerm_apply]
    change (Real.sqrt 2)⁻¹ ≤
      ‖if ∀ k, (¬ ∃ a : Fin 3, w3 a = k) → y k = x k then
        if y ∘ w3 = Function.update (x ∘ w3) 2
            (x ⟨t, hg.2.2.1⟩ ^^ (x ⟨c₁, hg.1⟩ && x ⟨c₂, hg.2.1⟩)) then (1 : ℂ) else 0
       else 0‖
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ite_eq_left_of_eq_true _ _ (eq_true hperm),
      norm_one]
    exact hinv_le1
  | hadamard t =>
    rw [DQPGate.wellFormed_hadamard] at hg
    have hor : j.val = i.val ∨ j.val = i.val ^^^ 2 ^ t := by simpa [dqpGateSupp] using hon
    have hall : ∀ k : Fin m, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = x k := by
      apply (agree_off_single_iff ⟨t, hg⟩ y x).mpr
      rcases hor with hEq | hFlip
      · exact Or.inl (heq_of_val (by rw [hi_eq, hEq]))
      · exact Or.inr (heq_of_val (by rw [equivFin_update_not m x hg, hi_eq, hFlip]))
    simp only [DQPGate.unitary_eq, DQPGate.toPlacedGate_hadamard, hg, ↓reduceDIte,
      reindexUnitary_apply,
      PlacedGate.matrix_apply, Gate.hadamard_apply]
    change (Real.sqrt 2)⁻¹ ≤
      ‖if ∀ k, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = x k then
        (if y ⟨t, hg⟩ && x ⟨t, hg⟩ then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
       else 0‖
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hsign : ‖if y ⟨t, hg⟩ && x ⟨t, hg⟩ then (-1 : ℂ) else 1‖ = 1 := by
      cases y ⟨t, hg⟩ && x ⟨t, hg⟩ <;> simp
    rw [hsign, one_mul]
  | phaseT t =>
    rw [DQPGate.wellFormed_phaseT] at hg
    have hjv : j.val = i.val := by simpa [dqpGateSupp] using hon
    have hy_eq : y = x := heq_of_val (by rw [hi_eq, hjv])
    simp only [DQPGate.unitary_eq, DQPGate.toPlacedGate_phaseT, hg, ↓reduceDIte,
      reindexUnitary_apply,
      PlacedGate.matrix_apply, Gate.phaseT_apply]
    change (Real.sqrt 2)⁻¹ ≤
      ‖if ∀ k, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = x k then
        if y ⟨t, hg⟩ = x ⟨t, hg⟩ then
          if x ⟨t, hg⟩ then Complex.exp (Complex.I * (π / 4)) else 1
        else 0
       else 0‖
    rw [hy_eq]
    simp only [implies_true, ↓reduceIte]
    cases x ⟨t, hg⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, norm_one]; exact hinv_le1
    · simp only [↓reduceIte]
      have hnorm : ‖Complex.exp (Complex.I * (π / 4))‖ = 1 := by
        have h1 : Complex.I * ((π : ℂ) / 4) = ((π / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I]
      rw [hnorm]; exact hinv_le1

theorem one_lt_three_inv_sqrt2 : (1 : ℝ) < 3 * (Real.sqrt 2)⁻¹ := by
  have hs_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [← div_eq_mul_inv, one_lt_div hs_pos]
  exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem DQPGate.eval_apply {m : ℕ} {g : DQPGate} (hg : g.WellFormed m) (ψ : Qubits m)
    (y : Fin m → Bool) :
    (g.eval m ψ).ofLp y =
      match g with
      | .not t => if ht : t < m then ψ.ofLp (Function.update y ⟨t, ht⟩ (!y ⟨t, ht⟩)) else ψ.ofLp y
      | .cnot c t =>
          if h : c < m ∧ t < m then
            if y ⟨c, h.1⟩ then ψ.ofLp (Function.update y ⟨t, h.2⟩ (!y ⟨t, h.2⟩)) else ψ.ofLp y
          else ψ.ofLp y
      | .toffoli c₁ c₂ t =>
          if h : c₁ < m ∧ c₂ < m ∧ t < m then
            if y ⟨c₁, h.1⟩ && y ⟨c₂, h.2.1⟩ then
              ψ.ofLp (Function.update y ⟨t, h.2.2⟩ (!y ⟨t, h.2.2⟩))
            else ψ.ofLp y
          else ψ.ofLp y
      | .hadamard t =>
          if ht : t < m then
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (if y ⟨t, ht⟩ then
                ψ.ofLp (Function.update y ⟨t, ht⟩ (!y ⟨t, ht⟩)) - ψ.ofLp y
               else
                ψ.ofLp y + ψ.ofLp (Function.update y ⟨t, ht⟩ (!y ⟨t, ht⟩)))
          else ψ.ofLp y
      | .phaseT t =>
          if ht : t < m then
            if y ⟨t, ht⟩ then Complex.exp (Complex.I * (π / 4)) * ψ.ofLp y else ψ.ofLp y
          else ψ.ofLp y := by
  cases g with
  | not t =>
    rw [DQPGate.wellFormed_not] at hg
    simp only [DQPGate.eval_eq, DQPGate.toPlacedGate_not, hg, ↓reduceDIte, PlacedGate.eval,
      unitaryEquiv_apply, mulVec, dotProduct, PlacedGate.matrix_apply, Gate.not, Gate.ofInvolutive,
      Gate.ofPerm_apply]
    let y' := Function.update y ⟨t, hg⟩ (!y ⟨t, hg⟩)
    rw [Finset.sum_eq_single y']
    · have hall : ∀ k : Fin m, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = y' k := fun k hk =>
        (Function.update_of_ne (fun h => hk ⟨0, h.symm⟩) _ _).symm
      have hperm : y ∘ (fun _ : Fin 1 => (⟨t, hg⟩ : Fin m)) = fun _ => !y' ⟨t, hg⟩ := by
        funext _; simp [y']
      change (if ∀ k, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = y' k then
          if y ∘ (fun _ : Fin 1 => (⟨t, hg⟩ : Fin m)) = fun _ => !y' ⟨t, hg⟩ then (1 : ℂ) else 0
        else 0) * ψ.ofLp y' = ψ.ofLp y'
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ite_eq_left_of_eq_true _ _ (eq_true hperm),
        one_mul]
    · intro x _ hne
      have h0 : (if ∀ k, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = x k then
          if y ∘ (fun _ : Fin 1 => (⟨t, hg⟩ : Fin m)) = fun _ => !x ⟨t, hg⟩ then (1 : ℂ) else 0
        else 0) = 0 := by
        split_ifs with hall hperm
        · exfalso; apply hne; funext k; dsimp only [y']
          by_cases hk : k = ⟨t, hg⟩
          · subst hk; rw [Function.update_self]
            have h1 : y ⟨t, hg⟩ = !x ⟨t, hg⟩ := congrFun hperm 0
            rw [h1, Bool.not_not]
          · rw [Function.update_of_ne hk]; exact (hall k fun ⟨_, h⟩ => hk h.symm).symm
        · rfl
        · rfl
      exact mul_eq_zero_of_left h0 _
    · intro h; exact absurd (Finset.mem_univ _) h
  | cnot c t =>
    rw [DQPGate.wellFormed_cnot] at hg
    have hct_lt : c < m ∧ t < m := ⟨hg.1, hg.2.1⟩
    rw [DQPGate.eval_eq, DQPGate.toPlacedGate_cnot]
    dsimp only
    rw [dite_eq_left hg, dite_eq_left hct_lt]
    simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, PlacedGate.matrix_apply,
      Gate.cnot, Gate.ofInvolutive, Gate.ofPerm_apply]
    have hct : (⟨c, hg.1⟩ : Fin m) ≠ ⟨t, hg.2.1⟩ := Fin.ne_of_val_ne hg.2.2
    let y' := if y ⟨c, hg.1⟩ then Function.update y ⟨t, hg.2.1⟩ (!y ⟨t, hg.2.1⟩) else y
    have hy'_val :
        (if y ⟨c, hg.1⟩ = true then ψ.ofLp (Function.update y ⟨t, hg.2.1⟩ (!y ⟨t, hg.2.1⟩))
         else ψ.ofLp y) = ψ.ofLp y' := by
      dsimp only [y']; split_ifs <;> rfl
    rw [hy'_val]
    have hy'c : y' ⟨c, hg.1⟩ = y ⟨c, hg.1⟩ := by
      dsimp only [y']; cases h : y ⟨c, hg.1⟩ <;> simp [h, Function.update_of_ne hct]
    have hinv : (if y' ⟨c, hg.1⟩ then Function.update y' ⟨t, hg.2.1⟩ (!y' ⟨t, hg.2.1⟩) else y') =
      y := by
      rw [hy'c]; dsimp only [y']
      cases h : y ⟨c, hg.1⟩
      · simp
      · simp [Function.update_idem]
    rw [Finset.sum_eq_single y']
    · obtain ⟨hall, h0, h1⟩ := (agree_off_two_iff hct y y').mpr hinv.symm
      have hperm : y ∘ (fun a : Fin 2 => if a = 0 then (⟨c, hg.1⟩ : Fin m) else ⟨t, hg.2.1⟩) =
          Function.update (y' ∘ fun a : Fin 2 => if a = 0 then ⟨c, hg.1⟩ else ⟨t, hg.2.1⟩) 1
            (y' ⟨t, hg.2.1⟩ ^^ y' ⟨c, hg.1⟩) := by
        funext a; fin_cases a <;> simp [h0, h1]
      change (if ∀ k, (¬ ∃ a : Fin 2, (if a = 0 then (⟨c, hg.1⟩ : Fin m) else ⟨t, hg.2.1⟩) = k) →
            y k = y' k then
          if y ∘ (fun a : Fin 2 => if a = 0 then (⟨c, hg.1⟩ : Fin m) else ⟨t, hg.2.1⟩) =
              Function.update (y' ∘ fun a : Fin 2 => if a = 0 then ⟨c, hg.1⟩ else ⟨t, hg.2.1⟩) 1
                (y' ⟨t, hg.2.1⟩ ^^ y' ⟨c, hg.1⟩) then (1 : ℂ) else 0
        else 0) * ψ.ofLp y' = ψ.ofLp y'
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ite_eq_left_of_eq_true _ _ (eq_true hperm),
        one_mul]
    · intro x _ hne
      have h0 : (if ∀ k, (¬ ∃ a : Fin 2, (if a = 0 then (⟨c, hg.1⟩ : Fin m) else ⟨t, hg.2.1⟩) = k) →
            y k = x k then
          if y ∘ (fun a : Fin 2 => if a = 0 then (⟨c, hg.1⟩ : Fin m) else ⟨t, hg.2.1⟩) =
              Function.update (x ∘ fun a : Fin 2 => if a = 0 then ⟨c, hg.1⟩ else ⟨t, hg.2.1⟩) 1
                (x ⟨t, hg.2.1⟩ ^^ x ⟨c, hg.1⟩) then (1 : ℂ) else 0
        else 0) = 0 := by
        split_ifs with hall hperm
        · exfalso; apply hne
          have h0' : y ⟨c, hg.1⟩ = x ⟨c, hg.1⟩ := by have := congrFun hperm 0; simpa using this
          have h1' : y ⟨t, hg.2.1⟩ = (x ⟨t, hg.2.1⟩ ^^ x ⟨c, hg.1⟩) := by
            have := congrFun hperm 1; simpa using this
          have hy_eq := (agree_off_two_iff hct y x).mp ⟨hall, h0', h1'⟩
          dsimp only [y']; rw [h0']
          cases hx : x ⟨c, hg.1⟩
          · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hy_eq ⊢; exact hy_eq.symm
          · simp only [hx, ↓reduceIte] at hy_eq ⊢
            rw [hy_eq, Function.update_idem, Function.update_self, Bool.not_not,
              Function.update_eq_self]
        · rfl
        · rfl
      exact mul_eq_zero_of_left h0 _
    · intro h; exact absurd (Finset.mem_univ _) h
  | toffoli c₁ c₂ t =>
    rw [DQPGate.wellFormed_toffoli] at hg
    have h3_lt : c₁ < m ∧ c₂ < m ∧ t < m := ⟨hg.1, hg.2.1, hg.2.2.1⟩
    rw [DQPGate.eval_eq, DQPGate.toPlacedGate_toffoli]
    dsimp only
    rw [dite_eq_left hg, dite_eq_left h3_lt]
    simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, PlacedGate.matrix_apply,
      Gate.toffoli, Gate.ofInvolutive, Gate.ofPerm_apply]
    have h12 : (⟨c₁, hg.1⟩ : Fin m) ≠ ⟨c₂, hg.2.1⟩ := Fin.ne_of_val_ne hg.2.2.2.1
    have h1t : (⟨c₁, hg.1⟩ : Fin m) ≠ ⟨t, hg.2.2.1⟩ := Fin.ne_of_val_ne hg.2.2.2.2.1
    have h2t : (⟨c₂, hg.2.1⟩ : Fin m) ≠ ⟨t, hg.2.2.1⟩ := Fin.ne_of_val_ne hg.2.2.2.2.2
    let w3 : Fin 3 → Fin m := fun a =>
      match a with | ⟨0, _⟩ => ⟨c₁, hg.1⟩ | ⟨1, _⟩ => ⟨c₂, hg.2.1⟩ | ⟨2, _⟩ => ⟨t, hg.2.2.1⟩
    let y' := if y ⟨c₁, hg.1⟩ && y ⟨c₂, hg.2.1⟩ then
      Function.update y ⟨t, hg.2.2.1⟩ (!y ⟨t, hg.2.2.1⟩) else y
    have hy'_val :
        (if (y ⟨c₁, hg.1⟩ && y ⟨c₂, hg.2.1⟩) = true then
          ψ.ofLp (Function.update y ⟨t, hg.2.2.1⟩ (!y ⟨t, hg.2.2.1⟩))
         else ψ.ofLp y) = ψ.ofLp y' := by
      dsimp only [y']; split_ifs <;> rfl
    rw [hy'_val]
    have hy'1 : y' ⟨c₁, hg.1⟩ = y ⟨c₁, hg.1⟩ := by
      dsimp only [y']; cases y ⟨c₁, hg.1⟩ && y ⟨c₂, hg.2.1⟩ <;> simp [Function.update_of_ne h1t]
    have hy'2 : y' ⟨c₂, hg.2.1⟩ = y ⟨c₂, hg.2.1⟩ := by
      dsimp only [y']; cases y ⟨c₁, hg.1⟩ && y ⟨c₂, hg.2.1⟩ <;> simp [Function.update_of_ne h2t]
    have hinv : (if y' ⟨c₁, hg.1⟩ && y' ⟨c₂, hg.2.1⟩ then
        Function.update y' ⟨t, hg.2.2.1⟩ (!y' ⟨t, hg.2.2.1⟩) else y') = y := by
      rw [hy'1, hy'2]; dsimp only [y']
      cases y ⟨c₁, hg.1⟩ && y ⟨c₂, hg.2.1⟩
      · simp
      · simp [Function.update_idem]
    rw [Finset.sum_eq_single y']
    · obtain ⟨hall, h0, h1, h2⟩ := (agree_off_three_iff h12 h1t h2t y y').mpr hinv.symm
      have hperm : y ∘ w3 = Function.update (y' ∘ w3) 2
          (y' ⟨t, hg.2.2.1⟩ ^^ (y' ⟨c₁, hg.1⟩ && y' ⟨c₂, hg.2.1⟩)) := by
        funext a; fin_cases a <;> simp [w3, h0, h1, h2]
      change (if ∀ k, (¬ ∃ a : Fin 3, w3 a = k) → y k = y' k then
          if y ∘ w3 = Function.update (y' ∘ w3) 2
              (y' ⟨t, hg.2.2.1⟩ ^^ (y' ⟨c₁, hg.1⟩ && y' ⟨c₂, hg.2.1⟩)) then (1 : ℂ) else 0
        else 0) * ψ.ofLp y' = ψ.ofLp y'
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ite_eq_left_of_eq_true _ _ (eq_true hperm),
        one_mul]
    · intro x _ hne
      have h0 : (if ∀ k, (¬ ∃ a : Fin 3, w3 a = k) → y k = x k then
          if y ∘ w3 = Function.update (x ∘ w3) 2
              (x ⟨t, hg.2.2.1⟩ ^^ (x ⟨c₁, hg.1⟩ && x ⟨c₂, hg.2.1⟩)) then (1 : ℂ) else 0
        else 0) = 0 := by
        split_ifs with hall hperm
        · exfalso; apply hne
          have h0' : y ⟨c₁, hg.1⟩ = x ⟨c₁, hg.1⟩ := by
            have := congrFun hperm 0; simpa [w3] using this
          have h1' : y ⟨c₂, hg.2.1⟩ = x ⟨c₂, hg.2.1⟩ := by
            have := congrFun hperm 1; simpa [w3] using this
          have h2' : y ⟨t, hg.2.2.1⟩ = (x ⟨t, hg.2.2.1⟩ ^^ (x ⟨c₁, hg.1⟩ && x ⟨c₂, hg.2.1⟩)) := by
            have := congrFun hperm 2; simpa [w3] using this
          have hy_eq := (agree_off_three_iff h12 h1t h2t y x).mp ⟨hall, h0', h1', h2'⟩
          dsimp only [y']; rw [h0', h1']
          cases hx : x ⟨c₁, hg.1⟩ && x ⟨c₂, hg.2.1⟩
          · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hy_eq ⊢; exact hy_eq.symm
          · simp only [hx, ↓reduceIte] at hy_eq ⊢
            rw [hy_eq, Function.update_idem, Function.update_self, Bool.not_not,
              Function.update_eq_self]
        · rfl
        · rfl
      exact mul_eq_zero_of_left h0 _
    · intro h; exact absurd (Finset.mem_univ _) h
  | hadamard t =>
    rw [DQPGate.wellFormed_hadamard] at hg
    simp only [DQPGate.eval_eq, DQPGate.toPlacedGate_hadamard, hg, ↓reduceDIte, PlacedGate.eval,
      unitaryEquiv_apply, mulVec, dotProduct, PlacedGate.matrix_apply, Gate.hadamard_apply]
    let y' := Function.update y ⟨t, hg⟩ (!y ⟨t, hg⟩)
    have hne_yy' : y ≠ y' := fun h => by
      have := congrFun h ⟨t, hg⟩; simp [y'] at this
    have hsum : (∑ x : Fin m → Bool,
          (if ∀ k, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = x k then
            (if y ⟨t, hg⟩ && x ⟨t, hg⟩ then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
           else 0) * ψ.ofLp x) =
        ∑ x ∈ ({y, y'} : Finset (Fin m → Bool)),
          (if ∀ k, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = x k then
            (if y ⟨t, hg⟩ && x ⟨t, hg⟩ then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
           else 0) * ψ.ofLp x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnot => ?_
      have hna : ¬ ∀ k, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = x k := by
        intro hall
        rcases (agree_off_single_iff ⟨t, hg⟩ y x).mp hall with h1 | h2
        · exact hnot (by simp [h1])
        · have hx : x = y' := by
            funext k; dsimp only [y']
            rw [h2]
            by_cases hk : k = ⟨t, hg⟩
            · subst hk; simp
            · simp [Function.update_of_ne hk]
          exact hnot (by simp [hx])
      rw [ite_eq_right_of_eq_false _ _ (eq_false hna), zero_mul]
    change (∑ x : Fin m → Bool,
        (if ∀ k, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = x k then
          (if y ⟨t, hg⟩ && x ⟨t, hg⟩ then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
         else 0) * ψ.ofLp x) = _
    rw [hsum, Finset.sum_pair hne_yy']
    have hall1 : ∀ k, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = y k := fun _ _ => rfl
    have hall2 : ∀ k, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = y' k := fun k hk =>
      (Function.update_of_ne (fun h => hk ⟨0, h.symm⟩) _ _).symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall1), ite_eq_left_of_eq_true _ _ (eq_true hall2)]
    cases hy : y ⟨t, hg⟩
    · simp only [hy, y', Function.update_self, Bool.not_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, one_mul]; ring
    · simp only [hy, y', Function.update_self, Bool.not_true, Bool.true_and, Bool.and_false,
        ↓reduceIte, one_mul, Bool.false_eq_true]; ring
  | phaseT t =>
    rw [DQPGate.wellFormed_phaseT] at hg
    simp only [DQPGate.eval_eq, DQPGate.toPlacedGate_phaseT, hg, ↓reduceDIte, PlacedGate.eval,
      unitaryEquiv_apply, mulVec, dotProduct, PlacedGate.matrix_apply, Gate.phaseT_apply]
    change (∑ x : Fin m → Bool,
        (if ∀ k, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = x k then
          if y ⟨t, hg⟩ = x ⟨t, hg⟩ then
            if x ⟨t, hg⟩ then Complex.exp (Complex.I * (π / 4)) else 1
          else 0
         else 0) * ψ.ofLp x) = _
    rw [Finset.sum_eq_single y]
    · simp only [implies_true, ↓reduceIte]; cases y ⟨t, hg⟩ <;> simp
    · intro x _ hne
      have h0 : (if ∀ k, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = x k then
          if y ⟨t, hg⟩ = x ⟨t, hg⟩ then
            if x ⟨t, hg⟩ then Complex.exp (Complex.I * (π / 4)) else 1
          else 0
         else 0) = 0 := by
        by_cases hall : ∀ k, (¬ ∃ _ : Fin 1, (⟨t, hg⟩ : Fin m) = k) → y k = x k
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
          by_cases hyt : y ⟨t, hg⟩ = x ⟨t, hg⟩
          · exfalso; apply hne; funext k
            by_cases hk : k = ⟨t, hg⟩
            · subst hk; exact hyt.symm
            · exact (hall k fun ⟨_, h⟩ => hk h.symm).symm
          · exact ite_eq_right_of_eq_false _ _ (eq_false hyt)
        · exact ite_eq_right_of_eq_false _ _ (eq_false hall)
      exact mul_eq_zero_of_left h0 _
    · intro h; exact absurd (Finset.mem_univ _) h

theorem pureDensity_diag_re {m : ℕ} (ψ : Qubits m) (i : Fin (2 ^ m)) :
    (pureDensity ψ i i).re = ‖ψ.ofLp ((BitString.equivFin m).symm i)‖ ^ 2 := by
  simp only [pureDensity_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem pureDensity_conj_eq (m : ℕ) (g : DQPGate) (ψ : Qubits m) :
    (g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) * pureDensity ψ *
        (g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)ᴴ =
      pureDensity (g.eval m ψ) := by
  rw [DQPGate.unitary_eq, DQPGate.eval_eq]
  cases hp : g.toPlacedGate m with
  | none => simp [Matrix.conjTranspose_one]
  | some p =>
    ext j k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, reindexUnitary_apply,
      pureDensity_apply, PlacedGate.eval, unitaryEquiv_apply,
      mulVec, dotProduct]
    have hmulVec (idx : Fin (2 ^ m)) :
        (∑ x : Fin m → Bool, (p.matrix : Matrix _ _ ℂ) ((BitString.equivFin m).symm idx) x *
            ψ.ofLp x) =
          ∑ a : Fin (2 ^ m), (p.matrix : Matrix _ _ ℂ) ((BitString.equivFin m).symm idx)
            ((BitString.equivFin m).symm a) * ψ.ofLp ((BitString.equivFin m).symm a) :=
      (Fintype.sum_equiv (BitString.equivFin m).symm _ _ fun _ => rfl).symm
    rw [hmulVec j, hmulVec k, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [star_mul', mul_assoc, mul_left_comm, mul_comm]

/-! ### Part 2: Pure-Integer `1 / √2` Certificate and Contractive Trajectory Simulator -/

/-- Pure-integer certificate that `rNat / D` approximates `1 / √2` within `1 / D` from below. -/
@[expose] def checkInvSqrt2Cert (D rNat : ℕ) : Bool :=
  decide (0 < D) &&
  decide (2 * rNat * rNat ≤ D * D) &&
  decide (D * D ≤ 2 * (rNat + 1) * (rNat + 1)) &&
  decide (rNat ≤ D)

theorem checkInvSqrt2Cert_eq (D rNat : ℕ) :
    checkInvSqrt2Cert D rNat =
      (decide (0 < D) && decide (2 * rNat * rNat ≤ D * D) &&
        decide (D * D ≤ 2 * (rNat + 1) * (rNat + 1)) && decide (rNat ≤ D)) := rfl

theorem checkInvSqrt2Cert_complete {D : ℕ} (hD : 0 < D) :
    checkInvSqrt2Cert D (Nat.sqrt (D * D / 2)) = true := by
  set r := Nat.sqrt (D * D / 2)
  have h1 : r * r ≤ D * D / 2 := Nat.sqrt_le (D * D / 2)
  have h2 : D * D / 2 < (r + 1) * (r + 1) := Nat.lt_succ_sqrt (D * D / 2)
  have ha1 : 2 * r * r = 2 * (r * r) := by ring
  have ha2 : 2 * (r + 1) * (r + 1) = 2 * ((r + 1) * (r + 1)) := by ring
  have hlo : 2 * r * r ≤ D * D := by omega
  have hhi : D * D ≤ 2 * (r + 1) * (r + 1) := by omega
  have hrle : r ≤ D := by
    by_contra hlt
    have hgt : D + 1 ≤ r := by omega
    have hsq : (D + 1) * (D + 1) ≤ r * r := Nat.mul_le_mul hgt hgt
    nlinarith
  simp [checkInvSqrt2Cert, hD, hlo, hhi, hrle]

theorem checkInvSqrt2Cert_sound {D rNat : ℕ} (h : checkInvSqrt2Cert D rNat = true) :
    0 < D ∧ 0 ≤ (rNat : ℝ) / D ∧ (rNat : ℝ) / D ≤ (Real.sqrt 2)⁻¹ ∧
      (Real.sqrt 2)⁻¹ - (rNat : ℝ) / D ≤ 1 / (D : ℝ) := by
  simp only [checkInvSqrt2Cert, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hD, hlo⟩, hhi⟩, _⟩
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hloR : 2 * (rNat : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
    have : ((2 * rNat * rNat : ℕ) : ℝ) ≤ ((D * D : ℕ) : ℝ) := by exact_mod_cast hlo
    push_cast at this; linarith
  have hhiR : (D : ℝ) ^ 2 ≤ 2 * ((rNat : ℝ) + 1) ^ 2 := by
    have : ((D * D : ℕ) : ℝ) ≤ ((2 * (rNat + 1) * (rNat + 1) : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast at this; linarith
  have hle_inv : (rNat : ℝ) / D ≤ (Real.sqrt 2)⁻¹ := by
    have hsq : ((rNat : ℝ) / D) ^ 2 ≤ ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [div_pow, inv_pow, Real.sq_sqrt (by norm_num), div_le_iff₀ (sq_pos_of_pos hDr)]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hinv_le : (Real.sqrt 2)⁻¹ ≤ ((rNat : ℝ) + 1) / D := by
    have hsq : ((Real.sqrt 2)⁻¹) ^ 2 ≤ (((rNat : ℝ) + 1) / D) ^ 2 := by
      rw [div_pow, inv_pow, Real.sq_sqrt (by norm_num), le_div_iff₀ (sq_pos_of_pos hDr)]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  refine ⟨hD, by positivity, hle_inv, ?_⟩
  rw [add_div] at hinv_le
  linarith

/-- Approximate single-gate operator replacing `1 / √2` by `r` in Hadamard and `T` gates. -/
@[expose] noncomputable def evalDQPApprox (m : ℕ) (r : ℝ) (g : DQPGate) (ψ : Qubits m) :
    Qubits m :=
  match g with
  | .not _ => g.eval m ψ
  | .cnot _ _ => g.eval m ψ
  | .toffoli _ _ _ => g.eval m ψ
  | .hadamard t =>
      if ht : t < m then
        WithLp.toLp 2 fun y =>
          (r : ℂ) * (if y ⟨t, ht⟩ then
            ψ.ofLp (Function.update y ⟨t, ht⟩ (!y ⟨t, ht⟩)) - ψ.ofLp y
           else ψ.ofLp y + ψ.ofLp (Function.update y ⟨t, ht⟩ (!y ⟨t, ht⟩)))
      else ψ
  | .phaseT t =>
      if ht : t < m then
        WithLp.toLp 2 fun y =>
          if y ⟨t, ht⟩ then ((r : ℂ) + (r : ℂ) * Complex.I) * ψ.ofLp y else ψ.ofLp y
      else ψ

theorem evalDQPApprox_sub_norm_le {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ (Real.sqrt 2)⁻¹)
    {g : DQPGate} (hg : g.WellFormed m) (ψ₁ ψ₂ : Qubits m) :
    ‖evalDQPApprox m r g ψ₁ - g.eval m ψ₂‖ ≤
      ‖ψ₁ - ψ₂‖ + 2 * ((Real.sqrt 2)⁻¹ - r) * ‖ψ₂‖ := by
  have hs_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcoeff_le1 : r * Real.sqrt 2 ≤ 1 := by
    calc r * Real.sqrt 2 ≤ (Real.sqrt 2)⁻¹ * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_right hr1 hs_pos.le
      _ = 1 := inv_mul_cancel₀ hs_pos.ne'
  have h1_sub_le : 1 - r * Real.sqrt 2 ≤ 2 * ((Real.sqrt 2)⁻¹ - r) := by
    have heq : 1 - r * Real.sqrt 2 = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ - r) := by
      rw [mul_sub, mul_inv_cancel₀ hs_pos.ne', mul_comm]
    have hs2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    rw [heq]; exact mul_le_mul_of_nonneg_right hs2 (by linarith)
  have hsub_eval (g : DQPGate) (u v : Qubits m) : g.eval m u - g.eval m v = g.eval m (u - v) := by
    rw [DQPGate.eval_eq, DQPGate.eval_eq, DQPGate.eval_eq]; cases g.toPlacedGate m with
    | none => rfl
    | some p => exact (map_sub p.eval u v).symm
  cases g with
  | not t =>
    simp only [evalDQPApprox]
    rw [hsub_eval, norm_DQPGate_eval]
    have : 0 ≤ 2 * ((Real.sqrt 2)⁻¹ - r) * ‖ψ₂‖ := by
      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (norm_nonneg _)
    linarith
  | cnot c t =>
    simp only [evalDQPApprox]
    rw [hsub_eval, norm_DQPGate_eval]
    have : 0 ≤ 2 * ((Real.sqrt 2)⁻¹ - r) * ‖ψ₂‖ :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (norm_nonneg _)
    linarith
  | toffoli c₁ c₂ t =>
    simp only [evalDQPApprox]
    rw [hsub_eval, norm_DQPGate_eval]
    have : 0 ≤ 2 * ((Real.sqrt 2)⁻¹ - r) * ‖ψ₂‖ :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (norm_nonneg _)
    linarith
  | hadamard t =>
    have ht : t < m := hg
    have hsmul (u : Qubits m) :
        evalDQPApprox m r (.hadamard t) u =
          ((r * Real.sqrt 2 : ℝ) : ℂ) • (DQPGate.hadamard t).eval m u := by
      ext y
      simp only [evalDQPApprox, ht, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul,
        DQPGate.eval_apply hg]
      have hrc : ((r * Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (r : ℂ) := by
        rw [← Complex.ofReal_mul, mul_assoc, mul_inv_cancel₀ hs_pos.ne', mul_one]
      rw [← mul_assoc, hrc]
    rw [hsmul ψ₁]
    have hsplit : ((r * Real.sqrt 2 : ℝ) : ℂ) • (DQPGate.hadamard t).eval m ψ₁ -
          (DQPGate.hadamard t).eval m ψ₂ =
        ((r * Real.sqrt 2 : ℝ) : ℂ) • ((DQPGate.hadamard t).eval m ψ₁ -
            (DQPGate.hadamard t).eval m ψ₂) +
          (((r * Real.sqrt 2 - 1 : ℝ) : ℂ) • (DQPGate.hadamard t).eval m ψ₂) := by
      rw [smul_sub, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
    rw [hsplit]
    calc ‖((r * Real.sqrt 2 : ℝ) : ℂ) • ((DQPGate.hadamard t).eval m ψ₁ -
              (DQPGate.hadamard t).eval m ψ₂) +
            ((r * Real.sqrt 2 - 1 : ℝ) : ℂ) • (DQPGate.hadamard t).eval m ψ₂‖
        ≤ ‖((r * Real.sqrt 2 : ℝ) : ℂ) • ((DQPGate.hadamard t).eval m ψ₁ -
              (DQPGate.hadamard t).eval m ψ₂)‖ +
          ‖((r * Real.sqrt 2 - 1 : ℝ) : ℂ) • (DQPGate.hadamard t).eval m ψ₂‖ := norm_add_le _ _
      _ = (r * Real.sqrt 2) * ‖ψ₁ - ψ₂‖ + (1 - r * Real.sqrt 2) * ‖ψ₂‖ := by
          rw [norm_smul, norm_smul, hsub_eval, norm_DQPGate_eval, norm_DQPGate_eval,
            Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonpos (by linarith), neg_sub]
      _ ≤ 1 * ‖ψ₁ - ψ₂‖ + (2 * ((Real.sqrt 2)⁻¹ - r)) * ‖ψ₂‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hcoeff_le1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right h1_sub_le (norm_nonneg _))
      _ = ‖ψ₁ - ψ₂‖ + 2 * ((Real.sqrt 2)⁻¹ - r) * ‖ψ₂‖ := by ring
  | phaseT t =>
    have ht : t < m := hg
    let z : ℂ := (r : ℂ) + (r : ℂ) * Complex.I
    let w : ℂ := Complex.exp (Complex.I * (π / 4))
    have hz_norm : ‖z‖ ≤ 1 := by
      have hsq : ‖z‖ ^ 2 ≤ 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [z, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, add_zero, zero_add]
        have hr2 : r ^ 2 ≤ 1 / 2 := by
          calc r ^ 2 ≤ ((Real.sqrt 2)⁻¹) ^ 2 := pow_le_pow_left₀ hr0 hr1 2
            _ = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
        nlinarith
      exact le_of_sq_le_sq hsq (by norm_num)
    have hzw_norm : ‖z - w‖ ≤ 2 * ((Real.sqrt 2)⁻¹ - r) := by
      have hsq : ‖z - w‖ ^ 2 ≤ (2 * ((Real.sqrt 2)⁻¹ - r)) ^ 2 := by
        dsimp only [z, w]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, exp_I_pi_div_four]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
        nlinarith
      exact le_of_sq_le_sq hsq (by linarith)
    have hlin : evalDQPApprox m r (.phaseT t) ψ₁ - (DQPGate.phaseT t).eval m ψ₂ =
        evalDQPApprox m r (.phaseT t) (ψ₁ - ψ₂) +
          (evalDQPApprox m r (.phaseT t) ψ₂ - (DQPGate.phaseT t).eval m ψ₂) := by
      ext y; simp only [evalDQPApprox, ht, ↓reduceDIte, PiLp.sub_apply, PiLp.add_apply,
        DQPGate.eval_apply hg]
      split_ifs <;> ring
    have hnorm1 : ‖evalDQPApprox m r (.phaseT t) (ψ₁ - ψ₂)‖ ≤ ‖ψ₁ - ψ₂‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun y _ => ?_
      simp only [evalDQPApprox, ht, ↓reduceDIte]
      split_ifs
      · rw [norm_mul, mul_pow]
        calc ‖z‖ ^ 2 * ‖(ψ₁ - ψ₂).ofLp y‖ ^ 2 ≤ 1 ^ 2 * ‖(ψ₁ - ψ₂).ofLp y‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz_norm 2) (sq_nonneg _)
          _ = ‖(ψ₁ - ψ₂).ofLp y‖ ^ 2 := by ring
      · exact le_rfl
    have hnorm2 : ‖evalDQPApprox m r (.phaseT t) ψ₂ - (DQPGate.phaseT t).eval m ψ₂‖ ≤
        2 * ((Real.sqrt 2)⁻¹ - r) * ‖ψ₂‖ := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (norm_nonneg _))
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      simp only [PiLp.sub_apply, evalDQPApprox, ht, ↓reduceDIte, DQPGate.eval_apply hg]
      split_ifs
      · rw [← sub_mul, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzw_norm 2) (sq_nonneg _)
      · rw [sub_self, norm_zero, zero_pow two_ne_zero]; positivity
    rw [hlin]
    exact (norm_add_le _ _).trans (add_le_add hnorm1 hnorm2)

/-- Approximate state trajectory under `evalDQPApprox`. -/
@[expose] noncomputable def stateAtApprox (m : ℕ) (r : ℝ) (gs : List DQPGate) (ψ₀ : Qubits m) :
    ℕ → Qubits m
  | 0 => ψ₀
  | t + 1 =>
      match gs[t]? with
      | some g => evalDQPApprox m r g (stateAtApprox m r gs ψ₀ t)
      | none => stateAtApprox m r gs ψ₀ t

theorem norm_stateAtApprox_sub_le {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ (Real.sqrt 2)⁻¹)
    (gs : List DQPGate) (hgs : ∀ g ∈ gs, g.WellFormed m) (ψ₀ ψ₀' : Qubits m) (t : ℕ) :
    ‖stateAtApprox m r gs ψ₀' t - stateAt m gs ψ₀ t‖ ≤
      ‖ψ₀' - ψ₀‖ + 2 * (t : ℝ) * ((Real.sqrt 2)⁻¹ - r) * ‖ψ₀‖ := by
  induction t with
  | zero => simp [stateAtApprox, stateAt_zero]
  | succ t ih =>
    simp only [stateAtApprox, stateAt_succ]
    cases hget : gs[t]? with
    | none =>
      have hnn : 0 ≤ 2 * ((Real.sqrt 2)⁻¹ - r) * ‖ψ₀‖ :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (norm_nonneg _)
      push_cast; linarith
    | some g =>
      have hg : g.WellFormed m := hgs g (List.mem_of_getElem? hget)
      have hstep := evalDQPApprox_sub_norm_le hr0 hr1 hg (stateAtApprox m r gs ψ₀' t)
        (stateAt m gs ψ₀ t)
      rw [norm_stateAt] at hstep
      push_cast; linarith

/-- Uniform-denominator (`× D` per gate) integer state-vector step for a `DQPGate`. -/
@[expose] def simDQPGateStep (N : ℕ) (D rInt : ℤ) (v : List (ℤ × ℤ)) (g : DQPGate) :
    List (ℤ × ℤ) :=
  match g with
  | .not t =>
      (List.range N).map fun y =>
        let p := v.getD (min N (y ^^^ 2 ^ t)) (0, 0)
        (D * p.1, D * p.2)
  | .cnot c t =>
      (List.range N).map fun y =>
        let p := if 0 < (y &&& 2 ^ c) then v.getD (min N (y ^^^ 2 ^ t)) (0, 0) else v.getD y (0, 0)
        (D * p.1, D * p.2)
  | .toffoli c₁ c₂ t =>
      (List.range N).map fun y =>
        let p := if 0 < (y &&& 2 ^ c₁) && 0 < (y &&& 2 ^ c₂) then
          v.getD (min N (y ^^^ 2 ^ t)) (0, 0) else v.getD y (0, 0)
        (D * p.1, D * p.2)
  | .hadamard t =>
      (List.range N).map fun y =>
        let p := v.getD y (0, 0)
        let p' := v.getD (min N (y ^^^ 2 ^ t)) (0, 0)
        if 0 < (y &&& 2 ^ t) then (rInt * (p'.1 - p.1), rInt * (p'.2 - p.2))
        else (rInt * (p.1 + p'.1), rInt * (p.2 + p'.2))
  | .phaseT t =>
      (List.range N).map fun y =>
        let p := v.getD y (0, 0)
        if 0 < (y &&& 2 ^ t) then (rInt * (p.1 - p.2), rInt * (p.1 + p.2))
        else (D * p.1, D * p.2)

theorem simDQPGateStep_not (N : ℕ) (D rInt : ℤ) (v : List (ℤ × ℤ)) (t : ℕ) :
    simDQPGateStep N D rInt v (.not t) =
      (List.range N).map fun y =>
        let p := v.getD (min N (y ^^^ 2 ^ t)) (0, 0)
        (D * p.1, D * p.2) := rfl

theorem simDQPGateStep_cnot (N : ℕ) (D rInt : ℤ) (v : List (ℤ × ℤ)) (c t : ℕ) :
    simDQPGateStep N D rInt v (.cnot c t) =
      (List.range N).map fun y =>
        let p := if 0 < (y &&& 2 ^ c) then v.getD (min N (y ^^^ 2 ^ t)) (0, 0) else v.getD y (0, 0)
        (D * p.1, D * p.2) := rfl

theorem simDQPGateStep_toffoli (N : ℕ) (D rInt : ℤ) (v : List (ℤ × ℤ)) (c₁ c₂ t : ℕ) :
    simDQPGateStep N D rInt v (.toffoli c₁ c₂ t) =
      (List.range N).map fun y =>
        let p := if 0 < (y &&& 2 ^ c₁) && 0 < (y &&& 2 ^ c₂) then
          v.getD (min N (y ^^^ 2 ^ t)) (0, 0) else v.getD y (0, 0)
        (D * p.1, D * p.2) := rfl

theorem simDQPGateStep_hadamard (N : ℕ) (D rInt : ℤ) (v : List (ℤ × ℤ)) (t : ℕ) :
    simDQPGateStep N D rInt v (.hadamard t) =
      (List.range N).map fun y =>
        let p := v.getD y (0, 0)
        let p' := v.getD (min N (y ^^^ 2 ^ t)) (0, 0)
        if 0 < (y &&& 2 ^ t) then (rInt * (p'.1 - p.1), rInt * (p'.2 - p.2))
        else (rInt * (p.1 + p'.1), rInt * (p.2 + p'.2)) := rfl

theorem simDQPGateStep_phaseT (N : ℕ) (D rInt : ℤ) (v : List (ℤ × ℤ)) (t : ℕ) :
    simDQPGateStep N D rInt v (.phaseT t) =
      (List.range N).map fun y =>
        let p := v.getD y (0, 0)
        if 0 < (y &&& 2 ^ t) then (rInt * (p.1 - p.2), rInt * (p.1 + p.2))
        else (D * p.1, D * p.2) := rfl

theorem simDQPGateStep_length (N : ℕ) (D rInt : ℤ) (v : List (ℤ × ℤ)) (g : DQPGate) :
    (simDQPGateStep N D rInt v g).length = N := by
  cases g <;> simp [simDQPGateStep]

theorem intVecToQubits_simDQPGateStep {m : ℕ} {S : ℝ} (hS : 0 < S) {D : ℕ} (hD : 0 < D)
    (rInt : ℤ) (v : List (ℤ × ℤ)) (g : DQPGate) (hg : g.WellFormed m) :
    intVecToQubits m (S * (D : ℝ)) (simDQPGateStep (2 ^ m) (D : ℤ) rInt v g) =
      evalDQPApprox m ((rInt : ℝ) / D) g (intVecToQubits m S v) := by
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hSc : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.ne'
  have hDc : ((D : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDr.ne'
  have hDc' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  ext y
  have hylt : (BitString.equivFin m y).val < 2 ^ m := (BitString.equivFin m y).isLt
  cases g with
  | not t =>
    have hwf : t < m := hg
    simp only [evalDQPApprox, DQPGate.eval_apply hg, hwf, ↓reduceDIte, intVecToQubits_apply,
      simDQPGateStep]
    rw [List.getD_eq_getElem _ _ (by simp [hylt]), List.getElem_map, List.getElem_range]
    have hflip : (BitString.equivFin m (Function.update y ⟨t, hwf⟩ (!y ⟨t, hwf⟩))).val =
        (BitString.equivFin m y).val ^^^ 2 ^ t := equivFin_update_not m y hwf
    have hflt : (BitString.equivFin m y).val ^^^ 2 ^ t < 2 ^ m := xor_two_pow_lt hylt hwf
    rw [Nat.min_eq_right hflt.le, ← hflip]
    push_cast; field_simp
  | cnot c t =>
    have hwf : c < m ∧ t < m ∧ c ≠ t := hg
    simp only [evalDQPApprox, DQPGate.eval_apply hg, hwf.1, hwf.2.1, and_self, ↓reduceDIte,
      intVecToQubits_apply, simDQPGateStep]
    rw [List.getD_eq_getElem _ _ (by simp [hylt]), List.getElem_map, List.getElem_range]
    have hbitc : (0 < ((BitString.equivFin m y).val &&& 2 ^ c)) ↔ y ⟨c, hwf.1⟩ = true := by
      rw [nat_and_two_pow_pos_iff, testBit_equivFin m y hwf.1]
    have hflip : (BitString.equivFin m (Function.update y ⟨t, hwf.2.1⟩ (!y ⟨t, hwf.2.1⟩))).val =
        (BitString.equivFin m y).val ^^^ 2 ^ t := equivFin_update_not m y hwf.2.1
    have hflt : (BitString.equivFin m y).val ^^^ 2 ^ t < 2 ^ m := xor_two_pow_lt hylt hwf.2.1
    by_cases hyc : y ⟨c, hwf.1⟩ = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hbitc.mpr hyc)),
        ite_eq_left_of_eq_true _ _ (eq_true hyc), Nat.min_eq_right hflt.le, ← hflip]
      push_cast; field_simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hyc (hbitc.mp h))),
        ite_eq_right_of_eq_false _ _ (eq_false hyc)]
      push_cast; field_simp
  | toffoli c₁ c₂ t =>
    have hwf : c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t := hg
    simp only [evalDQPApprox, DQPGate.eval_apply hg, hwf.1, hwf.2.1, hwf.2.2.1, and_self,
      ↓reduceDIte, intVecToQubits_apply, simDQPGateStep]
    rw [List.getD_eq_getElem _ _ (by simp [hylt]), List.getElem_map, List.getElem_range]
    have hb1 : decide (0 < ((BitString.equivFin m y).val &&& 2 ^ c₁)) = y ⟨c₁, hwf.1⟩ := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, nat_and_two_pow_pos_iff, testBit_equivFin m y hwf.1]
    have hb2 : decide (0 < ((BitString.equivFin m y).val &&& 2 ^ c₂)) = y ⟨c₂, hwf.2.1⟩ := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, nat_and_two_pow_pos_iff, testBit_equivFin m y hwf.2.1]
    have hflip : (BitString.equivFin m (Function.update y ⟨t, hwf.2.2.1⟩ (!y ⟨t, hwf.2.2.1⟩))).val =
        (BitString.equivFin m y).val ^^^ 2 ^ t := equivFin_update_not m y hwf.2.2.1
    have hflt : (BitString.equivFin m y).val ^^^ 2 ^ t < 2 ^ m := xor_two_pow_lt hylt hwf.2.2.1
    rw [hb1, hb2]
    cases y ⟨c₁, hwf.1⟩ && y ⟨c₂, hwf.2.1⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; field_simp
    · simp only [↓reduceIte]; rw [Nat.min_eq_right hflt.le, ← hflip]; push_cast; field_simp
  | hadamard t =>
    have hwf : t < m := hg
    simp only [evalDQPApprox, hwf, ↓reduceDIte, intVecToQubits_apply, simDQPGateStep]
    rw [List.getD_eq_getElem _ _ (by simp [hylt]), List.getElem_map, List.getElem_range]
    have hflip : (BitString.equivFin m (Function.update y ⟨t, hwf⟩ (!y ⟨t, hwf⟩))).val =
        (BitString.equivFin m y).val ^^^ 2 ^ t := equivFin_update_not m y hwf
    have hflt : (BitString.equivFin m y).val ^^^ 2 ^ t < 2 ^ m := xor_two_pow_lt hylt hwf
    rw [Nat.min_eq_right hflt.le, ← hflip]
    have hbt : (0 < ((BitString.equivFin m y).val &&& 2 ^ t)) ↔ y ⟨t, hwf⟩ = true := by
      rw [nat_and_two_pow_pos_iff, testBit_equivFin m y hwf]
    by_cases hyt : y ⟨t, hwf⟩ = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hbt.mpr hyt)),
        ite_eq_left_of_eq_true _ _ (eq_true hyt)]
      push_cast; field_simp; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hyt (hbt.mp h))),
        ite_eq_right_of_eq_false _ _ (eq_false hyt)]
      push_cast; field_simp; ring
  | phaseT t =>
    have hwf : t < m := hg
    simp only [evalDQPApprox, hwf, ↓reduceDIte, intVecToQubits_apply, simDQPGateStep]
    rw [List.getD_eq_getElem _ _ (by simp [hylt]), List.getElem_map, List.getElem_range]
    have hbt : (0 < ((BitString.equivFin m y).val &&& 2 ^ t)) ↔ y ⟨t, hwf⟩ = true := by
      rw [nat_and_two_pow_pos_iff, testBit_equivFin m y hwf]
    by_cases hyt : y ⟨t, hwf⟩ = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hbt.mpr hyt)),
        ite_eq_left_of_eq_true _ _ (eq_true hyt)]
      push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hyt (hbt.mp h))),
        ite_eq_right_of_eq_false _ _ (eq_false hyt)]
      push_cast; field_simp

/-- Simulate all `T + 1` state vectors `[v₀, v₁, ..., v_T]` with uniform scaling `D^{t+1}`. -/
@[expose] def simDQPTrajectory (N : ℕ) (D rInt : ℤ) (gs : List DQPGate) (v₀ : List (ℤ × ℤ)) :
    List (List (ℤ × ℤ)) :=
  gs.foldl
    (fun acc g =>
      let prev := acc.getD (acc.length - 1) v₀
      acc ++ [simDQPGateStep N D rInt prev g])
    [v₀]

theorem simDQPTrajectory_eq (N : ℕ) (D rInt : ℤ) (gs : List DQPGate) (v₀ : List (ℤ × ℤ)) :
    simDQPTrajectory N D rInt gs v₀ =
      gs.foldl
        (fun acc g =>
          let prev := acc.getD (acc.length - 1) v₀
          acc ++ [simDQPGateStep N D rInt prev g])
        [v₀] := rfl

private theorem stateAtApprox_cons_succ (m : ℕ) (r : ℝ) (g : DQPGate) (gs : List DQPGate)
    (ψ : Qubits m) (t : ℕ) :
    stateAtApprox m r (g :: gs) ψ (t + 1) = stateAtApprox m r gs (evalDQPApprox m r g ψ) t := by
  induction t with
  | zero => simp [stateAtApprox]
  | succ k ih => rw [stateAtApprox, List.getElem?_cons_succ, ih]; rfl

private theorem simDQPTrajectory_foldl_spec {m : ℕ} {D : ℕ} (hD : 0 < D) (rInt : ℤ)
    (gs : List DQPGate) (hgs : ∀ g ∈ gs, g.WellFormed m) (acc : List (List (ℤ × ℤ)))
    (hacc_ne : 0 < acc.length) (v₀ : List (ℤ × ℤ)) :
    let res := gs.foldl (fun a g => a ++ [simDQPGateStep (2 ^ m) (D : ℤ) rInt
      (a.getD (a.length - 1) v₀) g]) acc
    res.length = acc.length + gs.length ∧
    (∀ k < acc.length, res.getD k [] = acc.getD k []) ∧
    (∀ t ≤ gs.length,
      intVecToQubits m ((D : ℝ) ^ (acc.length + t)) (res.getD (acc.length - 1 + t) []) =
        stateAtApprox m ((rInt : ℝ) / D) gs
          (intVecToQubits m ((D : ℝ) ^ acc.length) (acc.getD (acc.length - 1) v₀)) t) := by
  induction gs generalizing acc with
  | nil =>
    refine ⟨by simp, fun _ _ => rfl, fun t ht => ?_⟩
    have ht0 : t = 0 := by simp only [List.length_nil] at ht; omega
    subst ht0
    simp only [List.foldl_nil, Nat.add_zero, stateAtApprox]
    rw [List.getD_eq_getElem acc [] (by omega), List.getD_eq_getElem acc v₀ (by omega)]
  | cons g gs ih =>
    have hg : g.WellFormed m := hgs g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, g'.WellFormed m := fun g' h' => hgs g' (List.mem_cons_of_mem _ h')
    let nxt := simDQPGateStep (2 ^ m) (D : ℤ) rInt (acc.getD (acc.length - 1) v₀) g
    have hacc'_len : (acc ++ [nxt]).length = acc.length + 1 := by simp
    have ⟨hlen, hpref, htraj⟩ := ih hrest (acc ++ [nxt]) (by simp)
    refine ⟨?_, fun k hk => ?_, fun t ht => ?_⟩
    · simp only [List.foldl_cons, List.length_cons]
      rw [hlen, hacc'_len]; omega
    · simp only [List.foldl_cons]
      rw [hpref k (by rw [hacc'_len]; omega),
        List.getD_eq_getElem (acc ++ [nxt]) [] (by rw [hacc'_len]; omega),
        List.getElem_append_left hk, List.getD_eq_getElem acc [] hk]
    · simp only [List.foldl_cons]
      cases t with
      | zero =>
        simp only [Nat.add_zero, stateAtApprox]
        rw [hpref (acc.length - 1) (by rw [hacc'_len]; omega),
          List.getD_eq_getElem (acc ++ [nxt]) [] (by rw [hacc'_len]; omega),
          List.getElem_append_left (by omega),
          List.getD_eq_getElem acc v₀ (by omega)]
      | succ t =>
        have ht' : t ≤ gs.length := by simp at ht; omega
        have hstep := htraj t ht'
        have hidx1 : (acc ++ [nxt]).length + t = acc.length + (t + 1) := by rw [hacc'_len]; omega
        have hidx2 : (acc ++ [nxt]).length - 1 + t = acc.length - 1 + (t + 1) := by
          rw [hacc'_len]; omega
        have hlast : (acc ++ [nxt]).getD ((acc ++ [nxt]).length - 1) v₀ = nxt := by
          rw [List.getD_eq_getElem (acc ++ [nxt]) v₀ (by rw [hacc'_len]; omega),
            List.getElem_append_right (by rw [hacc'_len]; omega)]
          simp [hacc'_len]
        rw [hidx1, hidx2, hlast] at hstep
        have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
        have hstep1 : intVecToQubits m ((D : ℝ) ^ (acc ++ [nxt]).length) nxt =
            evalDQPApprox m ((rInt : ℝ) / D) g
              (intVecToQubits m ((D : ℝ) ^ acc.length) (acc.getD (acc.length - 1) v₀)) := by
          rw [hacc'_len, pow_succ]
          exact intVecToQubits_simDQPGateStep (pow_pos hDr _) hD rInt _ g hg
        rw [hstep, hstep1, stateAtApprox_cons_succ]

theorem simDQPTrajectory_spec {m : ℕ} {D : ℕ} (hD : 0 < D) (rInt : ℤ)
    (gs : List DQPGate) (hgs : ∀ g ∈ gs, g.WellFormed m) (v₀ : List (ℤ × ℤ)) :
    let traj := simDQPTrajectory (2 ^ m) (D : ℤ) rInt gs v₀
    traj.length = gs.length + 1 ∧
    (∀ t ≤ gs.length,
      intVecToQubits m ((D : ℝ) ^ (t + 1)) (traj.getD t []) =
        stateAtApprox m ((rInt : ℝ) / D) gs (intVecToQubits m (D : ℝ) v₀) t) := by
  have ⟨hlen, _, htraj⟩ := simDQPTrajectory_foldl_spec hD rInt gs hgs [v₀] (by simp) v₀
  refine ⟨by simpa [simDQPTrajectory, add_comm] using hlen, fun t ht => ?_⟩
  have h1 := htraj t ht
  simp only [List.length_singleton, Nat.sub_self, zero_add, pow_one, List.getD_cons_zero] at h1
  simpa only [simDQPTrajectory, add_comm 1 t] using h1

end Papers.arxiv_2403_02543
