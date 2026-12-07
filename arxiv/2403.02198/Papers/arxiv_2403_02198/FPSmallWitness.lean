module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Friedetzky, David C. Kutner, George B.
   Mertzios, Iain A. Stewart, Amitabh Trehan, "Payment Scheduling in the Interval Debt Model",
   arXiv:2403.02198, https://arxiv.org/abs/2403.02198, DOI:
   https://doi.org/10.1016/j.tcs.2024.115028. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
public import Papers.arxiv_2403_02198.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Bit-Size Rational Witnesses for Fractional Payment (FP) Schedules

Proves that any valid Fractional Payment (`PaymentVariant.FP`) schedule `σ` (with optional
non-negative rational bailout `B` of total budget `≤ b`) on a well-formed IDM instance `J` can be
replaced by a valid FP schedule `σ'` and bailout `B'` with a **single common positive integer
denominator** `d` and integer numerators `W e t`, `Bnum v` preserving:

- full schedule validity and non-withholding,
- the exact overdue predicate `J.IsOverdue σ' e t ↔ J.IsOverdue σ e t` (and hence the exact
  bankrupt bank set and `bankruptcyCount`),
- the bailout budget `∑ B' ≤ b`,

whose common denominator `d` and all numerators are bounded by an explicit singly-exponential
function of `(n, m, T, maxEntry)` (hence polynomial bit-length when `T ≤ 2m`).

The proof fixes the discrete overdue indicator table `ov(e, t) := decide (J.IsOverdue σ e t)`,
homogenizes the strict overdue inequalities `paidBy(σ, e, t) < a_e` by introducing a scaling
variable `y ≥ 1` (`paidBy(y·σ, e, t) - a_e·y ≤ -1`), and applies `Matrix.exists_int_mulVec_le`.
-/

public section

namespace Papers.arxiv_2403_02198

open Finset Matrix
open IDMInstance (paidBy)
open scoped Nat

/-- Payment value read from a 0-indexed table `W` at debt `e` and 1-based time `t`. -/
@[expose] def tableEntry (W : List (List ℕ)) (e t : ℕ) : ℕ :=
  if t = 0 then 0 else (W.getD e []).getD (t - 1) 0

/-- Rational schedule `σ e t = (tableEntry W e t : ℚ) / (d : ℚ)` with common denominator `d`. -/
@[expose] def tableSchedule (d : ℕ) (W : List (List ℕ)) : Schedule :=
  fun e t => (tableEntry W e t : ℚ) / (d : ℚ)

/-- Rational bailout `B v = (Bnum.getD v 0 : ℚ) / (d : ℚ)` with common denominator `d`. -/
@[expose] def tableBailout (d : ℕ) (Bnum : List ℕ) : ℕ → ℚ :=
  fun v => (Bnum.getD v 0 : ℚ) / (d : ℚ)

/-- Maximum numeric parameter among `1`, `b`, all debt amounts, and all initial assets of `J`. -/
@[expose] def maxNumericParam (J : IDMInstance) (b : ℕ) : ℕ :=
  max (max 1 b)
    (max (J.debts.foldl (fun acc d => max acc d.amount) 0)
      (J.initAssets.foldl max 0))

lemma one_le_maxNumericParam (J : IDMInstance) (b : ℕ) : 1 ≤ maxNumericParam J b := by
  change 1 ≤ max (max 1 b)
    (max (J.debts.foldl (fun acc d => max acc d.amount) 0) (J.initAssets.foldl max 0))
  omega

lemma b_le_maxNumericParam (J : IDMInstance) (b : ℕ) : b ≤ maxNumericParam J b := by
  change b ≤ max (max 1 b)
    (max (J.debts.foldl (fun acc d => max acc d.amount) 0) (J.initAssets.foldl max 0))
  omega

lemma amount_le_maxNumericParam {J : IDMInstance} {d : Debt} (hd : d ∈ J.debts) (b : ℕ) :
    d.amount ≤ maxNumericParam J b := by
  have h1 : ∀ (l : List Debt) (init : ℕ), init ≤ l.foldl (fun acc x => max acc x.amount) init := by
    intro l
    induction l with
    | nil => intro init; exact le_rfl
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons]
      exact (le_max_left init x.amount).trans (ih _)
  have h2 : ∀ (l : List Debt) (init : ℕ), d ∈ l →
      d.amount ≤ l.foldl (fun acc x => max acc x.amount) init := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons x xs ih =>
      intro init h
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hxs
      · exact (le_max_right init d.amount).trans (h1 xs _)
      · exact ih _ hxs
  have := h2 J.debts 0 hd
  unfold maxNumericParam; omega

lemma initAsset_le_maxNumericParam (J : IDMInstance) (v b : ℕ) :
    J.initAsset v ≤ maxNumericParam J b := by
  have h1 : ∀ (l : List ℕ) (init : ℕ), init ≤ l.foldl max init := by
    intro l
    induction l with
    | nil => intro init; exact le_rfl
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons]
      exact (le_max_left init x).trans (ih _)
  have h2 : ∀ (l : List ℕ) (init : ℕ) (x : ℕ), x ∈ l → x ≤ l.foldl max init := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons a as ih =>
      intro init x h
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | has
      · exact (le_max_right init x).trans (h1 as _)
      · exact ih _ x has
  dsimp only [IDMInstance.initAsset_eq]
  by_cases hv : v < J.initAssets.length
  · rw [List.getD_eq_getElem _ _ hv]
    have := h2 J.initAssets 0 J.initAssets[v] (List.getElem_mem hv)
    unfold maxNumericParam; omega
  · rw [List.getD_eq_default _ _ (not_lt.mp hv)]
    exact Nat.zero_le _

/-! ### Homogenized Linear System for an FP Schedule -/

section HomogenizedLP

variable (J : IDMInstance) (b : ℕ)

/-- Variable index type for the homogenized FP system:
- `Sum.inl (e, t)` = `y * σ e (t + 1)`
- `Sum.inr (Sum.inl v)` = `y * B v`
- `Sum.inr (Sum.inr ())` = homogenization scale `y ≥ 1`. -/
private abbrev VarIdx (J : IDMInstance) :=
  (Fin J.debts.length × Fin J.lifetime) ⊕ (Fin J.numNodes ⊕ Unit)

/-- Row index type for the homogenized FP system:
1. `y ≥ 1` (`Unit`)
2. `σ ≥ 0` (`Fin m × Fin T`)
3. `σ = 0` before `start` (`Fin m × Fin T`)
4. `B ≥ 0` (`Fin n`)
5. `∑ B ≤ b` (`Unit`)
6. `totalPaid ≤ amount` (`Fin m`)
7. `cash ≥ 0` (`Fin n × Fin T`)
8. Overdue / on-time status at each `(e, t)` (`Fin m × Fin T`)
9. Zero-cash non-withholding at each `(v, t)` (`Fin n × Fin T`). -/
private abbrev RowIdx (J : IDMInstance) :=
  Unit ⊕
  (Fin J.debts.length × Fin J.lifetime) ⊕
  (Fin J.debts.length × Fin J.lifetime) ⊕
  Fin J.numNodes ⊕
  Unit ⊕
  Fin J.debts.length ⊕
  (Fin J.numNodes × Fin J.lifetime) ⊕
  (Fin J.debts.length × Fin J.lifetime) ⊕
  (Fin J.numNodes × Fin J.lifetime)

private def cashCoeff (J : IDMInstance) (v : Fin J.numNodes) (t : Fin J.lifetime)
    (e : Fin J.debts.length) (τ : Fin J.lifetime) : ℤ :=
  if τ.1 ≤ t.1 then
    (if J.debts[e].creditor = v.1 then (1 : ℤ) else 0) -
    (if J.debts[e].debtor = v.1 then (1 : ℤ) else 0)
  else 0

private def fpMatrix (J : IDMInstance) (b : ℕ)
    (ov : Fin J.debts.length → Fin J.lifetime → Bool)
    (hasOv : Fin J.numNodes → Fin J.lifetime → Bool) :
    Matrix (RowIdx J) (VarIdx J) ℤ :=
  Matrix.of fun r c =>
    match r with
    | .inl () =>
      -- -y ≤ -1
      match c with
      | .inr (.inr ()) => -1
      | _ => 0
    | .inr (.inl (e, t)) =>
      -- -p_{e, t} ≤ 0
      match c with
      | .inl (e', t') => if e' = e ∧ t' = t then -1 else 0
      | _ => 0
    | .inr (.inr (.inl (e, t))) =>
      -- if t + 1 < start_e then p_{e, t} ≤ 0 else 0 ≤ 0
      if t.1 + 1 < J.debts[e].start then
        match c with
        | .inl (e', t') => if e' = e ∧ t' = t then 1 else 0
        | _ => 0
      else 0
    | .inr (.inr (.inr (.inl v))) =>
      -- -B_v ≤ 0
      match c with
      | .inr (.inl v') => if v' = v then -1 else 0
      | _ => 0
    | .inr (.inr (.inr (.inr (.inl ())))) =>
      -- ∑ B_v - b * y ≤ 0
      match c with
      | .inr (.inl _) => 1
      | .inr (.inr ()) => -(b : ℤ)
      | _ => 0
    | .inr (.inr (.inr (.inr (.inr (.inl e))))) =>
      -- ∑_t p_{e, t} - a_e * y ≤ 0
      match c with
      | .inl (e', _) => if e' = e then 1 else 0
      | .inr (.inr ()) => -(J.debts[e].amount : ℤ)
      | _ => 0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (v, t))))))) =>
      -- -cash(v, t + 1) ≤ 0
      match c with
      | .inl (e', τ') => -cashCoeff J v t e' τ'
      | .inr (.inl v') => if v' = v then -1 else 0
      | .inr (.inr ()) => -(J.initAsset v.1 : ℤ)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (e, t)))))))) =>
      -- overdue / on-time status for deadline ≤ t + 1
      if J.debts[e].deadline ≤ t.1 + 1 then
        if ov e t then
          -- paidBy(e, t + 1) - a_e * y ≤ -1
          match c with
          | .inl (e', τ') => if e' = e ∧ τ'.1 ≤ t.1 then 1 else 0
          | .inr (.inr ()) => -(J.debts[e].amount : ℤ)
          | _ => 0
        else
          -- a_e * y - paidBy(e, t + 1) ≤ 0
          match c with
          | .inl (e', τ') => if e' = e ∧ τ'.1 ≤ t.1 then -1 else 0
          | .inr (.inr ()) => (J.debts[e].amount : ℤ)
          | _ => 0
      else 0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (v, t)))))))) =>
      -- if hasOv v t then cash(v, t + 1) ≤ 0 else 0 ≤ 0
      if hasOv v t then
        match c with
        | .inl (e', τ') => cashCoeff J v t e' τ'
        | .inr (.inl v') => if v' = v then 1 else 0
        | .inr (.inr ()) => (J.initAsset v.1 : ℤ)
      else 0

private def fpRhs (J : IDMInstance)
    (ov : Fin J.debts.length → Fin J.lifetime → Bool) : RowIdx J → ℤ
  | .inl () => -1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (e, t)))))))) =>
    if J.debts[e].deadline ≤ t.1 + 1 ∧ ov e t = true then -1 else 0
  | _ => 0

private lemma abs_cashCoeff_le_one (J : IDMInstance) (v : Fin J.numNodes) (t : Fin J.lifetime)
    (e : Fin J.debts.length) (τ : Fin J.lifetime) :
    |cashCoeff J v t e τ| ≤ 1 := by
  unfold cashCoeff
  split_ifs <;> norm_num

private lemma abs_fpMatrix_le (J : IDMInstance) (b : ℕ)
    (ov : Fin J.debts.length → Fin J.lifetime → Bool)
    (hasOv : Fin J.numNodes → Fin J.lifetime → Bool) (r : RowIdx J) (c : VarIdx J) :
    |fpMatrix J b ov hasOv r c| ≤ (maxNumericParam J b : ℤ) := by
  have h1 : (1 : ℤ) ≤ maxNumericParam J b := by exact_mod_cast one_le_maxNumericParam J b
  have h0 : (0 : ℤ) ≤ maxNumericParam J b := by omega
  rcases r with ⟨⟩ | ⟨e, t⟩ | ⟨e, t⟩ | v | ⟨⟩ | e | ⟨v, t⟩ | ⟨e, t⟩ | ⟨v, t⟩
  · rcases c with ⟨_, _⟩ | _ | ⟨⟩ <;>
      simp only [fpMatrix, Matrix.of_apply, abs_zero, abs_neg, abs_one, h0, h1]
  · rcases c with ⟨e', t'⟩ | _ | ⟨⟩ <;>
      dsimp only [fpMatrix, Matrix.of_apply] <;> (try split_ifs) <;> simp [h0, h1]
  · rcases c with ⟨e', t'⟩ | _ | ⟨⟩ <;>
      dsimp only [fpMatrix, Matrix.of_apply] <;> split_ifs <;> simp [h0, h1]
  · rcases c with ⟨_, _⟩ | v' | ⟨⟩ <;>
      dsimp only [fpMatrix, Matrix.of_apply] <;> (try split_ifs) <;> simp [h0, h1]
  · rcases c with ⟨_, _⟩ | _ | ⟨⟩
    · simp [fpMatrix, h0]
    · simp [fpMatrix, h1]
    · simp only [fpMatrix, Matrix.of_apply, abs_neg, Nat.abs_cast]
      exact_mod_cast b_le_maxNumericParam J b
  · rcases c with ⟨e', _⟩ | _ | ⟨⟩
    · dsimp only [fpMatrix, Matrix.of_apply]; split_ifs <;> simp [h0, h1]
    · simp [fpMatrix, h0]
    · simp only [fpMatrix, Matrix.of_apply, abs_neg, Nat.abs_cast]
      exact_mod_cast amount_le_maxNumericParam (List.getElem_mem e.2) b
  · rcases c with ⟨e', τ'⟩ | v' | ⟨⟩
    · simp only [fpMatrix, Matrix.of_apply, abs_neg]
      exact (abs_cashCoeff_le_one J v t e' τ').trans h1
    · dsimp only [fpMatrix, Matrix.of_apply]; split_ifs <;> simp [h0, h1]
    · simp only [fpMatrix, Matrix.of_apply, abs_neg, Nat.abs_cast]
      exact_mod_cast initAsset_le_maxNumericParam J v.1 b
  · rcases c with ⟨e', τ'⟩ | _ | ⟨⟩
    · dsimp only [fpMatrix, Matrix.of_apply]; split_ifs <;> simp [h0, h1]
    · simp [fpMatrix, h0]
    · dsimp only [fpMatrix, Matrix.of_apply]
      split_ifs
      · simp only [abs_neg, Nat.abs_cast]
        exact_mod_cast amount_le_maxNumericParam (List.getElem_mem e.2) b
      · simp only [Nat.abs_cast]
        exact_mod_cast amount_le_maxNumericParam (List.getElem_mem e.2) b
      · simp [h0]
  · rcases c with ⟨e', τ'⟩ | v' | ⟨⟩
    · dsimp only [fpMatrix, Matrix.of_apply]
      split_ifs
      · exact (abs_cashCoeff_le_one J v t e' τ').trans h1
      · simp [h0]
    · dsimp only [fpMatrix, Matrix.of_apply]; split_ifs <;> simp [h0, h1]
    · dsimp only [fpMatrix, Matrix.of_apply]
      split_ifs
      · simp only [Nat.abs_cast]
        exact_mod_cast initAsset_le_maxNumericParam J v.1 b
      · simp [h0]

private lemma abs_fpRhs_le (J : IDMInstance) (b : ℕ)
    (ov : Fin J.debts.length → Fin J.lifetime → Bool) (r : RowIdx J) :
    |fpRhs J ov r| ≤ (maxNumericParam J b : ℤ) := by
  have h1 : (1 : ℤ) ≤ maxNumericParam J b := by exact_mod_cast one_le_maxNumericParam J b
  have h0 : (0 : ℤ) ≤ maxNumericParam J b := by omega
  rcases r with ⟨⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ | ⟨⟩ | _ | ⟨_, _⟩ | ⟨e, t⟩ | ⟨_, _⟩
  · simp [fpRhs, h1]
  · simp [fpRhs, h0]
  · simp [fpRhs, h0]
  · simp [fpRhs, h0]
  · simp [fpRhs, h0]
  · simp [fpRhs, h0]
  · simp [fpRhs, h0]
  · simp only [fpRhs]; split_ifs <;> simp [h0, h1]
  · simp [fpRhs, h0]

private lemma sum_Icc_eq_fin_sum {α : Type*} [AddCommMonoid α] (T : ℕ) (f : ℕ → α) :
    ∑ τ ∈ Finset.Icc 1 T, f τ = ∑ τ : Fin T, f (τ.1 + 1) := by
  refine Finset.sum_bij (fun τ hτ => ⟨τ - 1, by
      have := Finset.mem_Icc.mp hτ; omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb hab
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    have hval : a - 1 = b - 1 := congrArg Fin.val hab
    omega
  · intro τ _
    refine ⟨τ.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    ext; simp
  · intro a ha
    have ha' := Finset.mem_Icc.mp ha
    dsimp only
    congr 1; omega

private lemma sum_Icc_le_eq_fin_sum {α : Type*} [AddCommMonoid α] (T : ℕ) (t : Fin T)
    (f : ℕ → α) :
    ∑ τ ∈ Finset.Icc 1 (t.1 + 1), f τ =
      ∑ τ : Fin T, if τ.1 ≤ t.1 then f (τ.1 + 1) else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun τ hτ => ⟨τ - 1, by
      have := Finset.mem_Icc.mp hτ; omega⟩) ?_ ?_ ?_ ?_
  · intro τ hτ
    have := Finset.mem_Icc.mp hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro a ha b hb hab
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    have hval : a - 1 = b - 1 := congrArg Fin.val hab
    omega
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨τ.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    ext; simp
  · intro a ha
    have ha' := Finset.mem_Icc.mp ha
    dsimp only
    congr 1; omega

private lemma cash_eq_fin_sum (J : IDMInstance) (B : ℕ → ℚ) (σ : Schedule)
    (v : Fin J.numNodes) (t : Fin J.lifetime) :
    J.cashWithBailout B σ v.1 (t.1 + 1) =
      (J.initAsset v.1 : ℚ) + B v.1 +
        ∑ p : Fin J.debts.length × Fin J.lifetime,
          (cashCoeff J v t p.1 p.2 : ℚ) * σ p.1.1 (p.2.1 + 1) := by
  dsimp only [IDMInstance.cashWithBailout_eq, IDMInstance.incoming_eq, IDMInstance.outgoing_eq]
  rw [sum_Icc_le_eq_fin_sum J.lifetime t, Fintype.sum_prod_type_right]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  by_cases hτ : τ.1 ≤ t.1
  · simp only [hτ, ↓reduceIte, cashCoeff, Int.cast_sub, sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1 <;>
    · apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp
  · simp only [hτ, ↓reduceIte, cashCoeff, Int.cast_zero, zero_mul, Finset.sum_const_zero]

private lemma card_varIdx_eq (J : IDMInstance) :
    Fintype.card (VarIdx J) = J.debts.length * J.lifetime + J.numNodes + 1 := by
  simp only [VarIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  omega

private lemma card_rowIdx_eq (J : IDMInstance) :
    Fintype.card (RowIdx J) =
      3 * (J.debts.length * J.lifetime) + 2 * (J.numNodes * J.lifetime) +
        J.numNodes + J.debts.length + 2 := by
  simp only [RowIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  omega

/-- Explicit upper bound `D(n, m, T, B)` on the common denominator and numerators of a small FP
witness. -/
@[expose] def fpWitnessBound (n m T B : ℕ) : ℕ :=
  let nv := m * T + n + 1
  let nr := 3 * (m * T) + 2 * (n * T) + n + m + 2
  (2 * nv + nr)! * (nr * (B + 1) ^ 2 + 1) ^ (2 * nv + nr)

theorem tableEntry_eq (W : List (List ℕ)) (e t : ℕ) :
    tableEntry W e t = if t = 0 then 0 else (W.getD e []).getD (t - 1) 0 := rfl

theorem tableSchedule_eq (d : ℕ) (W : List (List ℕ)) (e t : ℕ) :
    tableSchedule d W e t = (tableEntry W e t : ℚ) / (d : ℚ) := rfl

theorem tableBailout_eq (d : ℕ) (Bnum : List ℕ) (v : ℕ) :
    tableBailout d Bnum v = (Bnum.getD v 0 : ℚ) / (d : ℚ) := rfl

theorem maxNumericParam_eq (J : IDMInstance) (b : ℕ) :
    maxNumericParam J b = max (max 1 b)
      (max (J.debts.foldl (fun acc d => max acc d.amount) 0) (J.initAssets.foldl max 0)) := rfl

theorem fpWitnessBound_eq (n m T B : ℕ) :
    fpWitnessBound n m T B =
      let nv := m * T + n + 1; let nr := 3 * (m * T) + 2 * (n * T) + n + m + 2
      (2 * nv + nr)! * (nr * (B + 1) ^ 2 + 1) ^ (2 * nv + nr) := rfl

/-- **Small Rational Witness Theorem for Fractional Payments (FP)**:
Any valid FP schedule `σ` with valid bailout `B` (of budget `≤ b`) on a well-formed IDM instance `J`
can be realized by an integer table `W` (shape `m × T`), an integer bailout list `Bnum` (length
`n`), and a positive integer common denominator `d`, all bounded by
`fpWitnessBound J.numNodes J.debts.length J.lifetime (maxNumericParam J b)`, preserving validity,
bailout budget, and the exact overdue/bankruptcy status of every debt and bank. -/
theorem exists_small_fp_witness {J : IDMInstance} (hJ : J.IsWellFormed) {b : ℕ}
    {B : ℕ → ℚ} {σ : Schedule}
    (hB : J.IsValidBailout .FP b B)
    (hvalid : J.IsValidScheduleWithBailout .FP B σ) :
    ∃ (d : ℕ) (Bnum : List ℕ) (W : List (List ℕ)),
      1 ≤ d ∧ d ≤ fpWitnessBound J.numNodes J.debts.length J.lifetime (maxNumericParam J b) ∧
      Bnum.length = J.numNodes ∧
      (∀ x ∈ Bnum, x ≤ fpWitnessBound J.numNodes J.debts.length J.lifetime (maxNumericParam J b)) ∧
      W.length = J.debts.length ∧
      (∀ row ∈ W, row.length = J.lifetime ∧
        ∀ x ∈ row, x ≤ fpWitnessBound J.numNodes J.debts.length J.lifetime (maxNumericParam J b)) ∧
      J.IsValidBailout .FP b (tableBailout d Bnum) ∧
      J.IsValidScheduleWithBailout .FP (tableBailout d Bnum) (tableSchedule d W) ∧
      (∀ (e : Fin J.debts.length) (t : ℕ),
        J.IsOverdue (tableSchedule d W) e t ↔ J.IsOverdue σ e t) ∧
      (∀ v, J.IsBankrupt (tableSchedule d W) v ↔ J.IsBankrupt σ v) ∧
      J.bankruptcyCount (tableSchedule d W) = J.bankruptcyCount σ := by
  classical
  let ov : Fin J.debts.length → Fin J.lifetime → Bool :=
    fun e t => decide (J.IsOverdue σ e (t.1 + 1))
  let hasOv : Fin J.numNodes → Fin J.lifetime → Bool :=
    fun v t => decide (∃ e : Fin J.debts.length, J.debts[e].debtor = v.1 ∧ ov e t = true)
  -- Choose homogenization scale `y ≥ 1` so every strict overdue gap is `≥ 1`.
  let S_ov : Finset (Fin J.debts.length × Fin J.lifetime) :=
    Finset.univ.filter fun p => ov p.1 p.2 = true
  let δ : ℚ :=
    if h : S_ov.Nonempty then
      S_ov.inf' h fun p => (J.debts[p.1].amount : ℚ) - paidBy σ p.1.1 (p.2.1 + 1)
    else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro p hp
      have hov : J.IsOverdue σ p.1 (p.2.1 + 1) :=
        of_decide_eq_true (Finset.mem_filter.mp hp).2
      linarith [hov.2.2]
    · norm_num
  have hδ_le : ∀ (e : Fin J.debts.length) (t : Fin J.lifetime),
      ov e t = true → δ ≤ (J.debts[e].amount : ℚ) - paidBy σ e.1 (t.1 + 1) := by
    intro e t hov
    have hmem : (e, t) ∈ S_ov := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hov⟩
    have hne : S_ov.Nonempty := ⟨(e, t), hmem⟩
    dsimp only [δ]
    simp only [hne, ↓reduceDIte]
    exact Finset.inf'_le _ hmem
  let y : ℚ := max 1 (1 / δ)
  have hy1 : 1 ≤ y := le_max_left _ _
  have hy0 : 0 < y := by linarith
  have hyδ : 1 ≤ y * δ := by
    have h1 : 1 / δ ≤ y := le_max_right _ _
    have := mul_le_mul_of_nonneg_right h1 hδ_pos.le
    rwa [div_mul_cancel₀ _ hδ_pos.ne'] at this
  let z : VarIdx J → ℚ
    | .inl (e, t) => y * σ e.1 (t.1 + 1)
    | .inr (.inl v) => y * B v.1
    | .inr (.inr ()) => y
  -- Verify `z` satisfies the homogenized integer system `fpMatrix *ᵥ z ≤ fpRhs`.
  have hz : (fpMatrix J b ov hasOv).map (Int.cast : ℤ → ℚ) *ᵥ z ≤
      fun r => (fpRhs J ov r : ℚ) := by
    intro r
    simp only [mulVec, dotProduct, Matrix.map_apply, fpMatrix, fpRhs, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique]
    rcases r with ⟨⟩ | ⟨e, t⟩ | ⟨e, t⟩ | v | ⟨⟩ | e | ⟨v, t⟩ | ⟨e, t⟩ | ⟨v, t⟩
    · -- Row 1: -y ≤ -1
      simp only [z, Int.cast_zero, zero_mul, Finset.sum_const_zero, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul, zero_add]
      linarith
    · -- Row 2: -p_{e,t} ≤ 0
      simp only [z, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have hsum : (∑ x : Fin J.debts.length × Fin J.lifetime,
          (Int.cast (if x.1 = e ∧ x.2 = t then (-1 : ℤ) else 0) : ℚ) *
            (y * σ x.1.1 (x.2.1 + 1))) =
          -(y * σ e.1 (t.1 + 1)) := by
        rw [Finset.sum_eq_single (e, t)]
        · simp
        · intro x _ hne
          have : ¬ (x.1 = e ∧ x.2 = t) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      have hnn := hvalid.1.nonneg e (by omega : 1 ≤ t.1 + 1) (by omega : t.1 + 1 ≤ J.lifetime)
      nlinarith
    · -- Row 3: zero before start
      simp only [z]
      by_cases hlt : t.1 + 1 < J.debts[e].start
      · simp only [hlt, ↓reduceIte, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
        have hsum : (∑ x : Fin J.debts.length × Fin J.lifetime,
            (Int.cast (if x.1 = e ∧ x.2 = t then (1 : ℤ) else 0) : ℚ) *
              (y * σ x.1.1 (x.2.1 + 1))) =
            y * σ e.1 (t.1 + 1) := by
          rw [Finset.sum_eq_single (e, t)]
          · simp
          · intro x _ hne
            have : ¬ (x.1 = e ∧ x.2 = t) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, hvalid.2.2.2.1 e (t.1 + 1) (by omega) hlt, mul_zero]
      · simp only [hlt, ↓reduceIte, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero,
          le_refl]
    · -- Row 4: -B_v ≤ 0
      simp only [z, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
      have hsum : (∑ v' : Fin J.numNodes,
          (Int.cast (if v' = v then (-1 : ℤ) else 0) : ℚ) * (y * B v'.1)) = -(y * B v.1) := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro v' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      have hnn := hB.nonneg v.2
      nlinarith
    · -- Row 5: ∑ B_v - b * y ≤ 0
      simp only [z, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, Int.cast_one,
        one_mul, Int.cast_neg, Int.cast_natCast]
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun v => B v) J.numNodes]
      have hsumB := hB.2
      nlinarith
    · -- Row 6: totalPaid ≤ amount
      simp only [z, Int.cast_zero, zero_mul, Finset.sum_const_zero, Int.cast_neg,
        Int.cast_natCast]
      have hsum : (∑ x : Fin J.debts.length × Fin J.lifetime,
          (Int.cast (if x.1 = e then (1 : ℤ) else 0) : ℚ) * (y * σ x.1.1 (x.2.1 + 1))) =
          y * J.totalPaid σ e.1 := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single e]
        · simp only [↓reduceIte, Int.cast_one, one_mul, ← Finset.mul_sum]
          dsimp only [IDMInstance.totalPaid_eq, paidBy]
          rw [sum_Icc_eq_fin_sum]
        · intro e' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      have htot := hvalid.2.2.1 e
      nlinarith
    · -- Row 7: -cash(v, t + 1) ≤ 0
      simp only [z, Int.cast_zero, Int.cast_neg, Int.cast_natCast]
      have hBterm : (∑ v' : Fin J.numNodes,
          (Int.cast (if v' = v then (-1 : ℤ) else 0) : ℚ) * (y * B v'.1)) = -(y * B v.1) := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro v' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hBterm]
      have hcash_eq := cash_eq_fin_sum J B σ v t
      have hmul : (∑ x : Fin J.debts.length × Fin J.lifetime,
          -(cashCoeff J v t x.1 x.2 : ℚ) * (y * σ x.1.1 (x.2.1 + 1))) =
          -y * (∑ x : Fin J.debts.length × Fin J.lifetime,
            (cashCoeff J v t x.1 x.2 : ℚ) * σ x.1.1 (x.2.1 + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _; ring
      rw [hmul]
      have hcash_nn := hvalid.2.1 v.1 v.2 (t.1 + 1) (by omega)
      nlinarith
    · -- Row 8: overdue / on-time status
      simp only [z]
      by_cases hdle : J.debts[e].deadline ≤ t.1 + 1
      · simp only [hdle, true_and]
        cases hov : ov e t with
        | true =>
          simp only [↓reduceIte, Int.cast_zero, zero_mul, Finset.sum_const_zero,
            Int.cast_neg, Int.cast_natCast, Int.cast_one]
          have hsum : (∑ x : Fin J.debts.length × Fin J.lifetime,
              (Int.cast (if x.1 = e ∧ x.2.1 ≤ t.1 then (1 : ℤ) else 0) : ℚ) *
                (y * σ x.1.1 (x.2.1 + 1))) =
              y * paidBy σ e.1 (t.1 + 1) := by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
            · unfold paidBy
              rw [sum_Icc_le_eq_fin_sum J.lifetime t, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro τ _; simp only [true_and]; split_ifs <;> simp
            · intro e' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum]
          have hgap := hδ_le e t hov
          nlinarith
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_mul,
            Finset.sum_const_zero, Int.cast_natCast]
          have hsum : (∑ x : Fin J.debts.length × Fin J.lifetime,
              (Int.cast (if x.1 = e ∧ x.2.1 ≤ t.1 then (-1 : ℤ) else 0) : ℚ) *
                (y * σ x.1.1 (x.2.1 + 1))) =
              -(y * paidBy σ e.1 (t.1 + 1)) := by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
            · unfold paidBy
              rw [sum_Icc_le_eq_fin_sum J.lifetime t, Finset.mul_sum, ← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro τ _; simp only [true_and]; split_ifs <;> simp
            · intro e' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum]
          have hnotov : ¬ J.IsOverdue σ e (t.1 + 1) := by
            intro h; have : ov e t = true := decide_eq_true h; simp [hov] at this
          have hge : (J.debts[e].amount : ℚ) ≤ paidBy σ e.1 (t.1 + 1) := by
            by_contra hlt
            push Not at hlt
            exact hnotov ⟨hdle, by omega, hlt⟩
          nlinarith
      · simp only [hdle, ↓reduceIte, false_and, Int.cast_zero, zero_mul, Finset.sum_const_zero,
          add_zero, le_refl]
    · -- Row 9: non-withholding zero cash
      simp only [z, Int.cast_zero]
      by_cases hho : hasOv v t = true
      · simp only [hho, ↓reduceIte, Int.cast_natCast]
        have hBterm : (∑ v' : Fin J.numNodes,
            (Int.cast (if v' = v then (1 : ℤ) else 0) : ℚ) * (y * B v'.1)) = y * B v.1 := by
          rw [Finset.sum_eq_single v]
          · simp
          · intro v' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hBterm]
        have hmul : (∑ x : Fin J.debts.length × Fin J.lifetime,
            (cashCoeff J v t x.1 x.2 : ℚ) * (y * σ x.1.1 (x.2.1 + 1))) =
            y * (∑ x : Fin J.debts.length × Fin J.lifetime,
              (cashCoeff J v t x.1 x.2 : ℚ) * σ x.1.1 (x.2.1 + 1)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _; ring
        rw [hmul]
        obtain ⟨e, hedeb, heov⟩ := of_decide_eq_true hho
        have heov' : J.IsOverdue σ e (t.1 + 1) := of_decide_eq_true heov
        have hcash_le : J.cashWithBailout B σ v.1 (t.1 + 1) ≤ 0 := by
          by_contra hpos
          push Not at hpos
          exact hvalid.2.2.2.2 v.1 v.2 (t.1 + 1)
            ⟨by omega, by omega, e, hedeb, heov', hpos⟩
        have hcash_eq := cash_eq_fin_sum J B σ v t
        nlinarith
      · simp [hho]
  -- Apply `Matrix.exists_int_mulVec_le` to extract a small integer solution `(d0, p)`.
  obtain ⟨d0, p, hd0, hAp, hd0_le, hp_le⟩ :=
    Matrix.exists_int_mulVec_le (abs_fpMatrix_le J b ov hasOv) (abs_fpRhs_le J b ov) hz
  have hbound_eq :
      (2 * Fintype.card (VarIdx J) + Fintype.card (RowIdx J))! *
        (Fintype.card (RowIdx J) * (maxNumericParam J b + 1) ^ 2 + 1) ^
          (2 * Fintype.card (VarIdx J) + Fintype.card (RowIdx J)) =
      fpWitnessBound J.numNodes J.debts.length J.lifetime (maxNumericParam J b) := by
    simp only [fpWitnessBound, card_varIdx_eq, card_rowIdx_eq]
  rw [hbound_eq] at hd0_le hp_le
  set K := fpWitnessBound J.numNodes J.debts.length J.lifetime (maxNumericParam J b)
  -- Extract sign & positivity of `p` entries from rows 1, 2, 4.
  have hpY_ge : d0 ≤ p (.inr (.inr ())) := by
    have h := hAp (.inl ())
    simp only [mulVec, dotProduct, fpMatrix, fpRhs, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_sum_type, Fintype.sum_unique, zero_mul, Finset.sum_const_zero, zero_add,
      neg_mul, one_mul, mul_neg, mul_one] at h
    linarith
  have hpY_pos : 0 < p (.inr (.inr ())) := lt_of_lt_of_le hd0 hpY_ge
  have hpP_nonneg : ∀ (e : Fin J.debts.length) (t : Fin J.lifetime), 0 ≤ p (.inl (e, t)) := by
    intro e t
    have h := hAp (.inr (.inl (e, t)))
    simp only [mulVec, dotProduct, fpMatrix, fpRhs, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero, mul_zero] at h
    have hsum : (∑ x : Fin J.debts.length × Fin J.lifetime,
        (if x.1 = e ∧ x.2 = t then (-1 : ℤ) else 0) * p (.inl x)) = -p (.inl (e, t)) := by
      rw [Finset.sum_eq_single (e, t)]
      · simp
      · intro x _ hne
        have : ¬ (x.1 = e ∧ x.2 = t) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
        simp [this]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hsum] at h
    omega
  have hpB_nonneg : ∀ (v : Fin J.numNodes), 0 ≤ p (.inr (.inl v)) := by
    intro v
    have h := hAp (.inr (.inr (.inr (.inl v))))
    simp only [mulVec, dotProduct, fpMatrix, fpRhs, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, add_zero, mul_zero] at h
    have hsum : (∑ v' : Fin J.numNodes,
        (if v' = v then (-1 : ℤ) else 0) * p (.inr (.inl v'))) = -p (.inr (.inl v)) := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro v' _ hne; simp [hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hsum] at h
    omega
  -- Build the integer denominator `d`, bailout list `Bnum`, and payment table `W`.
  let d : ℕ := (p (.inr (.inr ()))).natAbs
  have hd_cast : (d : ℤ) = p (.inr (.inr ())) := Int.natAbs_of_nonneg hpY_pos.le
  have hd_pos : 1 ≤ d := by omega
  have hd_le_K : d ≤ K := by
    have := hp_le (.inr (.inr ()))
    rw [abs_of_pos hpY_pos] at this
    omega
  have hdQ_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd_pos
  let Bnum : List ℕ :=
    (List.finRange J.numNodes).map fun v => (p (.inr (.inl v))).natAbs
  let W : List (List ℕ) :=
    (List.finRange J.debts.length).map fun e =>
      (List.finRange J.lifetime).map fun t => (p (.inl (e, t))).natAbs
  have hBnum_get : ∀ v : Fin J.numNodes,
      ((Bnum.getD v.1 0 : ℕ) : ℤ) = p (.inr (.inl v)) := by
    intro v
    have hlen : Bnum.length = J.numNodes := by simp [Bnum]
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [Bnum, List.getElem_map, List.getElem_finRange]
    exact Int.natAbs_of_nonneg (hpB_nonneg v)
  have hW_get : ∀ (e : Fin J.debts.length) (t : Fin J.lifetime),
      ((tableEntry W e.1 (t.1 + 1) : ℕ) : ℤ) = p (.inl (e, t)) := by
    intro e t
    unfold tableEntry
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hWlen : W.length = J.debts.length := by simp [W]
    have hW_e : W.getD e.1 [] =
        (List.finRange J.lifetime).map fun τ => (p (.inl (e, τ))).natAbs := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp only [W, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
    rw [hW_e, List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_map, List.getElem_finRange]
    exact Int.natAbs_of_nonneg (hpP_nonneg e t)
  have hBfn : ∀ v : Fin J.numNodes,
      tableBailout d Bnum v.1 = (p (.inr (.inl v)) : ℚ) / (d : ℚ) := by
    intro v
    unfold tableBailout
    have := congrArg (Int.cast : ℤ → ℚ) (hBnum_get v)
    simpa using congrArg (· / (d : ℚ)) this
  have hSfn : ∀ (e : Fin J.debts.length) (t : Fin J.lifetime),
      tableSchedule d W e.1 (t.1 + 1) = (p (.inl (e, t)) : ℚ) / (d : ℚ) := by
    intro e t
    unfold tableSchedule
    have := congrArg (Int.cast : ℤ → ℚ) (hW_get e t)
    simpa using congrArg (· / (d : ℚ)) this
  -- Prove validity of `tableBailout d Bnum`.
  have hB'_valid : J.IsValidBailout .FP b (tableBailout d Bnum) := by
    refine ⟨fun v hv => ?_, ?_⟩
    · rw [hBfn ⟨v, hv⟩]
      exact div_nonneg (by exact_mod_cast hpB_nonneg ⟨v, hv⟩) hdQ_pos.le
    · rw [← Fin.sum_univ_eq_sum_range]
      have hrow5 := hAp (.inr (.inr (.inr (.inr (.inl ())))))
      simp only [mulVec, dotProduct, fpMatrix, fpRhs, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        Fintype.sum_sum_type, Fintype.sum_unique, zero_mul, Finset.sum_const_zero, zero_add,
        one_mul, neg_mul, mul_zero] at hrow5
      have hleZ : (∑ v : Fin J.numNodes, p (.inr (.inl v))) ≤ (b : ℤ) * (d : ℤ) := by
        rw [hd_cast]; linarith
      have hleQ : (∑ v : Fin J.numNodes, (p (.inr (.inl v)) : ℚ)) ≤ (b : ℚ) * (d : ℚ) := by
        exact_mod_cast hleZ
      calc ∑ v : Fin J.numNodes, tableBailout d Bnum v.1
          = ∑ v : Fin J.numNodes, (p (.inr (.inl v)) : ℚ) / (d : ℚ) :=
            Finset.sum_congr rfl fun v _ => hBfn v
        _ = (∑ v : Fin J.numNodes, (p (.inr (.inl v)) : ℚ)) / (d : ℚ) :=
            (Finset.sum_div _ _ _).symm
        _ ≤ ((b : ℚ) * (d : ℚ)) / (d : ℚ) := div_le_div_of_nonneg_right hleQ hdQ_pos.le
        _ = (b : ℚ) := mul_div_cancel_right₀ _ hdQ_pos.ne'
  -- Helper: paidBy for `tableSchedule d W` at `t + 1`.
  have hpaid' : ∀ (e : Fin J.debts.length) (t : Fin J.lifetime),
      paidBy (tableSchedule d W) e.1 (t.1 + 1) =
        (∑ τ : Fin J.lifetime, if τ.1 ≤ t.1 then (p (.inl (e, τ)) : ℚ) else 0) / (d : ℚ) := by
    intro e t
    unfold paidBy
    rw [sum_Icc_le_eq_fin_sum J.lifetime t, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro τ _
    split_ifs <;> simp [hSfn e τ]
  -- Helper: cash for `tableSchedule d W` at `t + 1`.
  have hcash' : ∀ (v : Fin J.numNodes) (t : Fin J.lifetime),
      J.cashWithBailout (tableBailout d Bnum) (tableSchedule d W) v.1 (t.1 + 1) =
        (((J.initAsset v.1 : ℤ) * (d : ℤ) + p (.inr (.inl v)) +
          ∑ x : Fin J.debts.length × Fin J.lifetime,
            cashCoeff J v t x.1 x.2 * p (.inl x) : ℤ) : ℚ) / (d : ℚ) := by
    intro v t
    rw [cash_eq_fin_sum, hBfn v]
    have hsum : (∑ x : Fin J.debts.length × Fin J.lifetime,
        (cashCoeff J v t x.1 x.2 : ℚ) * tableSchedule d W x.1.1 (x.2.1 + 1)) =
        (∑ x : Fin J.debts.length × Fin J.lifetime,
          (cashCoeff J v t x.1 x.2 : ℚ) * (p (.inl x) : ℚ)) / (d : ℚ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      rw [hSfn x.1 x.2, mul_div_assoc]
    rw [hsum]
    push_cast
    field_simp [hdQ_pos.ne']
  -- Exact overdue preservation!
  have hov_iff : ∀ (e : Fin J.debts.length) (t : ℕ),
      J.IsOverdue (tableSchedule d W) e t ↔ J.IsOverdue σ e t := by
    intro e t
    constructor
    · rintro ⟨hdle, htT, hlt⟩
      have htpos : 1 ≤ t := by
        have := (hJ.2 J.debts[e] (List.getElem_mem e.2)).2.2.2.1
        have := (hJ.2 J.debts[e] (List.getElem_mem e.2)).2.2.2.2
        omega
      let t' : Fin J.lifetime := ⟨t - 1, by omega⟩
      have ht'eq : t'.1 + 1 = t := by simp [t']; omega
      rw [← ht'eq] at hdle hlt ⊢
      by_contra hnotov
      have hov_false : ov e t' = false := decide_eq_false hnotov
      have hrow8 := hAp (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (e, t')))))))))
      simp only [mulVec, dotProduct, fpMatrix, fpRhs, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        hdle, hov_false, ↓reduceIte, Bool.false_eq_true, and_false, Fintype.sum_sum_type,
        Fintype.sum_unique, zero_mul, Finset.sum_const_zero, zero_add, mul_zero] at hrow8
      have hsum : (∑ x : Fin J.debts.length × Fin J.lifetime,
          (if x.1 = e ∧ x.2.1 ≤ t'.1 then (-1 : ℤ) else 0) * p (.inl x)) =
          -(∑ τ : Fin J.lifetime, if τ.1 ≤ t'.1 then p (.inl (e, τ)) else 0) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
        · rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro τ _; simp only [true_and]; split_ifs <;> simp
        · intro e' _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hsum, ← hd_cast] at hrow8
      have hgeZ : (J.debts[e].amount : ℤ) * (d : ℤ) ≤
          ∑ τ : Fin J.lifetime, if τ.1 ≤ t'.1 then p (.inl (e, τ)) else 0 := by linarith
      have hgeQ : (J.debts[e].amount : ℚ) * (d : ℚ) ≤
          ∑ τ : Fin J.lifetime, if τ.1 ≤ t'.1 then (p (.inl (e, τ)) : ℚ) else 0 := by
        have hcast : ((∑ τ : Fin J.lifetime, if τ.1 ≤ t'.1 then p (.inl (e, τ)) else 0 : ℤ) : ℚ) =
            ∑ τ : Fin J.lifetime, if τ.1 ≤ t'.1 then (p (.inl (e, τ)) : ℚ) else 0 := by
          push_cast; apply Finset.sum_congr rfl; intro τ _; split_ifs <;> simp
        rw [← hcast]
        exact_mod_cast hgeZ
      rw [hpaid' e t'] at hlt
      have := (div_lt_iff₀ hdQ_pos).mp hlt
      linarith
    · intro hov_true
      have hdle : J.debts[e].deadline ≤ t := hov_true.1
      have htT : t ≤ J.lifetime := hov_true.2.1
      have htpos : 1 ≤ t := by
        have := (hJ.2 J.debts[e] (List.getElem_mem e.2)).2.2.2.1
        have := (hJ.2 J.debts[e] (List.getElem_mem e.2)).2.2.2.2
        omega
      let t' : Fin J.lifetime := ⟨t - 1, by omega⟩
      have ht'eq : t'.1 + 1 = t := by simp [t']; omega
      rw [← ht'eq] at hdle htT hov_true ⊢
      have hov_eq : ov e t' = true := decide_eq_true hov_true
      have hrow8 := hAp (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (e, t')))))))))
      simp only [mulVec, dotProduct, fpMatrix, fpRhs, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        hdle, hov_eq, ↓reduceIte, and_self, Fintype.sum_sum_type, Fintype.sum_unique, zero_mul,
        Finset.sum_const_zero, zero_add, neg_mul, mul_neg, mul_one] at hrow8
      have hsum : (∑ x : Fin J.debts.length × Fin J.lifetime,
          (if x.1 = e ∧ x.2.1 ≤ t'.1 then (1 : ℤ) else 0) * p (.inl x)) =
          ∑ τ : Fin J.lifetime, if τ.1 ≤ t'.1 then p (.inl (e, τ)) else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
        · apply Finset.sum_congr rfl
          intro τ _; simp only [true_and]; split_ifs <;> simp
        · intro e' _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hsum, ← hd_cast] at hrow8
      have hltZ : (∑ τ : Fin J.lifetime, if τ.1 ≤ t'.1 then p (.inl (e, τ)) else 0) <
          (J.debts[e].amount : ℤ) * (d : ℤ) := by linarith
      have hltQ : (∑ τ : Fin J.lifetime, if τ.1 ≤ t'.1 then (p (.inl (e, τ)) : ℚ) else 0) <
          (J.debts[e].amount : ℚ) * (d : ℚ) := by
        have hcast : ((∑ τ : Fin J.lifetime, if τ.1 ≤ t'.1 then p (.inl (e, τ)) else 0 : ℤ) : ℚ) =
            ∑ τ : Fin J.lifetime, if τ.1 ≤ t'.1 then (p (.inl (e, τ)) : ℚ) else 0 := by
          push_cast; apply Finset.sum_congr rfl; intro τ _; split_ifs <;> simp
        rw [← hcast]
        exact_mod_cast hltZ
      refine ⟨hdle, htT, ?_⟩
      rw [hpaid' e t', div_lt_iff₀ hdQ_pos]
      exact hltQ
  -- Prove full schedule validity of `tableSchedule d W`.
  have hS'_valid : J.IsValidScheduleWithBailout .FP (tableBailout d Bnum) (tableSchedule d W) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- MeetsVariant (.FP): nonneg
      intro e t ht1 ht2
      let t' : Fin J.lifetime := ⟨t - 1, by omega⟩
      have ht'eq : t'.1 + 1 = t := by simp [t']; omega
      rw [← ht'eq, hSfn e t']
      exact div_nonneg (by exact_mod_cast hpP_nonneg e t') hdQ_pos.le
    · -- Nonneg cash
      intro v hv t ht
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · rw [IDMInstance.cashWithBailout_zero]
        exact add_nonneg (Nat.cast_nonneg _) (hB'_valid.nonneg hv)
      · let v' : Fin J.numNodes := ⟨v, hv⟩
        let t' : Fin J.lifetime := ⟨t - 1, by omega⟩
        have ht'eq : t'.1 + 1 = t := by simp [t']; omega
        rw [← ht'eq, hcash' v' t']
        have hrow7 := hAp (.inr (.inr (.inr (.inr (.inr (.inr (.inl (v', t'))))))))
        simp only [mulVec, dotProduct, fpMatrix, fpRhs, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          Fintype.sum_sum_type, Fintype.sum_unique, neg_mul, mul_zero] at hrow7
        have hBterm : (∑ u : Fin J.numNodes,
            (if u = v' then (-1 : ℤ) else 0) * p (.inr (.inl u))) = -p (.inr (.inl v')) := by
          rw [Finset.sum_eq_single v']
          · simp
          · intro u _ hne; simp [hne]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        rw [hBterm, ← hd_cast, Finset.sum_neg_distrib] at hrow7
        have hgeZ : (0 : ℤ) ≤ (J.initAsset v'.1 : ℤ) * (d : ℤ) + p (.inr (.inl v')) +
            ∑ x : Fin J.debts.length × Fin J.lifetime, cashCoeff J v' t' x.1 x.2 * p (.inl x) := by
          linarith
        exact div_nonneg (by exact_mod_cast hgeZ) hdQ_pos.le
    · -- Total paid ≤ amount
      intro e
      dsimp only [IDMInstance.totalPaid_eq, paidBy]
      rw [sum_Icc_eq_fin_sum J.lifetime]
      have hrow6 := hAp (.inr (.inr (.inr (.inr (.inr (.inl e))))))
      simp only [mulVec, dotProduct, fpMatrix, fpRhs, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        Fintype.sum_sum_type, Fintype.sum_unique, zero_mul, Finset.sum_const_zero, zero_add,
        neg_mul, mul_zero] at hrow6
      have hsum : (∑ x : Fin J.debts.length × Fin J.lifetime,
          (if x.1 = e then (1 : ℤ) else 0) * p (.inl x)) =
          ∑ τ : Fin J.lifetime, p (.inl (e, τ)) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
        · simp
        · intro e' _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hsum, ← hd_cast] at hrow6
      have hleZ : (∑ τ : Fin J.lifetime, p (.inl (e, τ))) ≤ (J.debts[e].amount : ℤ) * (d : ℤ) := by
        linarith
      have hleQ : (∑ τ : Fin J.lifetime, (p (.inl (e, τ)) : ℚ)) ≤
          (J.debts[e].amount : ℚ) * (d : ℚ) := by exact_mod_cast hleZ
      calc ∑ τ : Fin J.lifetime, tableSchedule d W e.1 (τ.1 + 1)
          = ∑ τ : Fin J.lifetime, (p (.inl (e, τ)) : ℚ) / (d : ℚ) :=
            Finset.sum_congr rfl fun τ _ => hSfn e τ
        _ = (∑ τ : Fin J.lifetime, (p (.inl (e, τ)) : ℚ)) / (d : ℚ) :=
            (Finset.sum_div _ _ _).symm
        _ ≤ ((J.debts[e].amount : ℚ) * (d : ℚ)) / (d : ℚ) :=
            div_le_div_of_nonneg_right hleQ hdQ_pos.le
        _ = (J.debts[e].amount : ℚ) := mul_div_cancel_right₀ _ hdQ_pos.ne'
    · -- Zero before start
      intro e t ht1 hlt
      have htT : t ≤ J.lifetime := by
        have h1 : J.debts[e].start ≤ J.debts[e].deadline :=
          (hJ.2 J.debts[e] (List.getElem_mem e.2)).2.2.2.2
        have h2 : J.debts[e].deadline ≤ J.lifetime :=
          J.le_lifetime_of_mem (List.getElem_mem e.2)
        omega
      let t' : Fin J.lifetime := ⟨t - 1, by omega⟩
      have ht'eq : t'.1 + 1 = t := by simp [t']; omega
      rw [← ht'eq] at hlt ⊢
      rw [hSfn e t']
      have hrow3 := hAp (.inr (.inr (.inl (e, t'))))
      simp only [mulVec, dotProduct, fpMatrix, fpRhs, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        hlt, ↓reduceIte, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero,
        mul_zero] at hrow3
      have hsum : (∑ x : Fin J.debts.length × Fin J.lifetime,
          (if x.1 = e ∧ x.2 = t' then (1 : ℤ) else 0) * p (.inl x)) = p (.inl (e, t')) := by
        rw [Finset.sum_eq_single (e, t')]
        · simp
        · intro x _ hne
          have : ¬ (x.1 = e ∧ x.2 = t') := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
          simp [this]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hsum] at hrow3
      have hp0 : p (.inl (e, t')) = 0 := le_antisymm hrow3 (hpP_nonneg e t')
      simp [hp0]
    · -- Non-withholding
      intro v hv t ⟨ht1, ht2, e, hdeb, hov', hcash_pos⟩
      let v' : Fin J.numNodes := ⟨v, hv⟩
      let t' : Fin J.lifetime := ⟨t - 1, by omega⟩
      have ht'eq : t'.1 + 1 = t := by simp [t']; omega
      rw [← ht'eq] at hov' hcash_pos
      have hov_orig : J.IsOverdue σ e (t'.1 + 1) := (hov_iff e (t'.1 + 1)).mp hov'
      have hho : hasOv v' t' = true :=
        decide_eq_true ⟨e, hdeb, decide_eq_true hov_orig⟩
      have hrow9 := hAp (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (v', t')))))))))
      simp only [mulVec, dotProduct, fpMatrix, fpRhs, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        hho, ↓reduceIte, Fintype.sum_sum_type, Fintype.sum_unique, mul_zero] at hrow9
      have hBterm : (∑ u : Fin J.numNodes,
          (if u = v' then (1 : ℤ) else 0) * p (.inr (.inl u))) = p (.inr (.inl v')) := by
        rw [Finset.sum_eq_single v']
        · simp
        · intro u _ hne; simp [hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hBterm, ← hd_cast] at hrow9
      have hleZ : (J.initAsset v'.1 : ℤ) * (d : ℤ) + p (.inr (.inl v')) +
          ∑ x : Fin J.debts.length × Fin J.lifetime,
            cashCoeff J v' t' x.1 x.2 * p (.inl x) ≤ 0 := by
        linarith
      rw [hcash' v' t'] at hcash_pos
      have hposQ : (0 : ℚ) < (((J.initAsset v'.1 : ℤ) * (d : ℤ) + p (.inr (.inl v')) +
          ∑ x : Fin J.debts.length × Fin J.lifetime,
            cashCoeff J v' t' x.1 x.2 * p (.inl x) : ℤ) : ℚ) :=
        (div_pos_iff_of_pos_right hdQ_pos).mp hcash_pos
      have hleQ : (((J.initAsset v'.1 : ℤ) * (d : ℤ) + p (.inr (.inl v')) +
          ∑ x : Fin J.debts.length × Fin J.lifetime,
            cashCoeff J v' t' x.1 x.2 * p (.inl x) : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hleZ
      linarith
  have hbank_iff : ∀ v, J.IsBankrupt (tableSchedule d W) v ↔ J.IsBankrupt σ v := by
    intro v
    dsimp only [IDMInstance.IsBankrupt_eq, IDMInstance.IsBankruptAt_eq]
    constructor
    · rintro ⟨t, e, hdeb, hov⟩
      exact ⟨t, e, hdeb, (hov_iff e t).mp hov⟩
    · rintro ⟨t, e, hdeb, hov⟩
      exact ⟨t, e, hdeb, (hov_iff e t).mpr hov⟩
  have hbank_cnt : J.bankruptcyCount (tableSchedule d W) = J.bankruptcyCount σ :=
    IDMInstance.bankruptcyCount_congr rfl fun v _ => hbank_iff v
  refine ⟨d, Bnum, W, hd_pos, hd_le_K, by simp [Bnum], ?_, by simp [W], ?_,
    hB'_valid, hS'_valid, hov_iff, hbank_iff, hbank_cnt⟩
  · intro x hx
    simp only [Bnum, List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨v, rfl⟩
    have hle := hp_le (.inr (.inl v))
    rw [abs_of_nonneg (hpB_nonneg v)] at hle
    have hcast : ((p (.inr (.inl v))).natAbs : ℤ) = p (.inr (.inl v)) :=
      Int.natAbs_of_nonneg (hpB_nonneg v)
    omega
  · intro row hrow
    simp only [W, List.mem_map, List.mem_finRange, true_and] at hrow
    rcases hrow with ⟨e, rfl⟩
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨t, rfl⟩
    have hle := hp_le (.inl (e, t))
    rw [abs_of_nonneg (hpP_nonneg e t)] at hle
    have hcast : ((p (.inl (e, t))).natAbs : ℤ) = p (.inl (e, t)) :=
      Int.natAbs_of_nonneg (hpP_nonneg e t)
    omega

end HomogenizedLP

end Papers.arxiv_2403_02198
