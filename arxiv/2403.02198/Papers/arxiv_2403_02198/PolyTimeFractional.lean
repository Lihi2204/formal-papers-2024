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

public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_2403_02198.Defs

import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02198.KhachiyanLP
import Papers.arxiv_2403_02198.OutTreeIntegralityHelpers
import Papers.arxiv_2403_02198.TimestampCompression
import Papers.arxiv_2403_02198.Verifier

/-!
# Polynomial-Time Fractional Payment Scheduling (Theorem 9)

Formalizes **Theorem 9** (`thm:ptime fractional`) of *Payment Scheduling in the Interval Debt
Model*: `BailoutMinimization .FP` and `PerfectScheduling .FP` belong to `P`, via timestamp
compression (`compressIDM`) followed by reduction to rational linear-programming feasibility
(`LPFeasibility ∈ P` from `KhachiyanLP`).
-/

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime

/-! ## Theorem 9: Polynomial-Time Solvability of Fractional Bailout & Perfect Scheduling -/

/-- Variable index for payment `σ(e, τ0 + 1)` in the LP for a compressed IDM instance with `n`
banks and horizon `T`. Bailouts `B(0), …, B(n-1)` occupy indices `0, …, n-1`. -/
private def lpPayIdx (n T e τ0 : ℕ) : ℕ :=
  n + e * T + τ0

/-- Nonnegativity constraints `-x_j ≤ 0` for all `n + m * T` variables. -/
private def lpNonnegRows (n m T : ℕ) : List LinearInequality :=
  (List.range (n + m * T)).map fun j =>
    { coeffs := List.replicate j 0 ++ [-1], bound := 0 }

/-- Total bailout budget constraint `∑_{v < n} B_v ≤ b`. -/
private def lpBudgetRow (n b : ℕ) : LinearInequality :=
  { coeffs := List.replicate n 1, bound := (b : ℤ) }

/-- Out-of-window constraints `σ(e, τ0 + 1) ≤ 0` when `τ0 + 1 ∉ [d.start, d.deadline]`. -/
private def lpOutOfWindowRows (I' : IDMInstance) (T : ℕ) : List LinearInequality :=
  let n := I'.initAssets.length
  let m := I'.debts.length
  (List.range m).flatMap fun e =>
    let d := I'.debts.getD e defaultDebt
    (List.range T).flatMap fun τ0 =>
      if d.start ≤ τ0 + 1 ∧ τ0 + 1 ≤ d.deadline then []
      else [{ coeffs := List.replicate (lpPayIdx n T e τ0) 0 ++ [1], bound := 0 }]

/-- Total payment equality `∑_{τ0 < T} σ(e, τ0 + 1) = d.amount` encoded as two inequalities
(`≤ d.amount` and `≤ -d.amount`). -/
private def lpDebtEqRows (I' : IDMInstance) (T : ℕ) : List LinearInequality :=
  let n := I'.initAssets.length
  let m := I'.debts.length
  (List.range m).flatMap fun e =>
    let d := I'.debts.getD e defaultDebt
    let cPos : List ℤ := List.replicate n 0 ++
      (List.range m).flatMap fun e' =>
        List.replicate T (if e' = e then (1 : ℤ) else 0)
    let cNeg : List ℤ := List.replicate n 0 ++
      (List.range m).flatMap fun e' =>
        List.replicate T (if e' = e then (-1 : ℤ) else 0)
    [{ coeffs := cPos, bound := (d.amount : ℤ) },
     { coeffs := cNeg, bound := -((d.amount : ℤ)) }]

/-- Cash non-negativity constraints for every bank `v < n` and every time `t0 + 1 ≤ T`:
`-B_v + ∑_{e, τ0 ≤ t0} (1_{debtor=v} - 1_{creditor=v}) σ(e, τ0 + 1) ≤ initAsset(v)`. -/
private def lpCashRows (I' : IDMInstance) (T : ℕ) : List LinearInequality :=
  let n := I'.initAssets.length
  let m := I'.debts.length
  (List.range n).flatMap fun v =>
    (List.range T).map fun t0 =>
      let bPart : List ℤ := (List.range n).map fun w => if w = v then (-1 : ℤ) else 0
      let xPart : List ℤ := (List.range m).flatMap fun e =>
        let d := I'.debts.getD e defaultDebt
        let coef : ℤ := (if d.debtor = v then (1 : ℤ) else 0) -
          (if d.creditor = v then (1 : ℤ) else 0)
        (List.range T).map fun τ0 => if τ0 ≤ t0 then coef else 0
      { coeffs := bPart ++ xPart, bound := (I'.initAssets.getD v 0 : ℤ) }

/-- Full LP system for fractional bailout minimization on a compressed instance `I'` with
horizon `T = 2 * I'.debts.length` and budget `b`. -/
private def lpOfIDMCore (I' : IDMInstance) (b : ℕ) : List LinearInequality :=
  let n := I'.initAssets.length
  let m := I'.debts.length
  let T := 2 * m
  lpNonnegRows n m T ++ [lpBudgetRow n b] ++ lpOutOfWindowRows I' T ++
    lpDebtEqRows I' T ++ lpCashRows I' T

/-- Helper for evaluating a linear form `∑ j < a.length, a[j] * x j`. -/
private def lpEval (a : List ℤ) (x : ℕ → ℚ) : ℚ :=
  ∑ j ∈ Finset.range a.length, (a.getD j 0 : ℚ) * x j

private lemma lpEval_append (a b : List ℤ) (x : ℕ → ℚ) :
    lpEval (a ++ b) x = lpEval a x + lpEval b (fun j => x (a.length + j)) := by
  unfold lpEval
  rw [List.length_append, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < a.length := Finset.mem_range.mp hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj']
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hle : a.length ≤ a.length + j := Nat.le_add_right _ _
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, Nat.add_sub_cancel_left]

private lemma lpEval_replicate (k : ℕ) (c : ℤ) (x : ℕ → ℚ) :
    lpEval (List.replicate k c) x = ∑ j ∈ Finset.range k, (c : ℚ) * x j := by
  unfold lpEval
  rw [List.length_replicate]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < k := Finset.mem_range.mp hj
  simp [hj']

private lemma lpEval_replicate_zero (k : ℕ) (x : ℕ → ℚ) :
    lpEval (List.replicate k 0) x = 0 := by
  rw [lpEval_replicate]
  simp

private lemma lpEval_singleton (c : ℤ) (x : ℕ → ℚ) :
    lpEval [c] x = (c : ℚ) * x 0 := by
  unfold lpEval
  simp

private lemma lpEval_replicate_zero_append_singleton (k : ℕ) (c : ℤ) (x : ℕ → ℚ) :
    lpEval (List.replicate k 0 ++ [c]) x = (c : ℚ) * x k := by
  rw [lpEval_append, lpEval_replicate_zero, List.length_replicate, lpEval_singleton]
  simp

private lemma lpEval_range_map (k : ℕ) (f : ℕ → ℤ) (x : ℕ → ℚ) :
    lpEval ((List.range k).map f) x = ∑ j ∈ Finset.range k, (f j : ℚ) * x j := by
  unfold lpEval
  rw [List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < k := Finset.mem_range.mp hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj']

private lemma length_flatMap_fixed {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf a List.mem_cons_self, ih (fun b hb => hf b (List.mem_cons_of_mem _ hb))]
    ring

private lemma lpEval_range_flatMap_fixed (m T : ℕ) (f : ℕ → List ℤ)
    (hf : ∀ e < m, (f e).length = T) (x : ℕ → ℚ) :
    lpEval ((List.range m).flatMap f) x =
      ∑ e ∈ Finset.range m, lpEval (f e) (fun τ0 => x (e * T + τ0)) := by
  induction m generalizing x with
  | zero => simp [lpEval]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, lpEval_append,
      Finset.sum_range_succ]
    have hlen : ((List.range m).flatMap f).length = m * T := by
      rw [length_flatMap_fixed _ _ T (fun e he => hf e (Nat.lt_succ_of_lt (List.mem_range.mp he))),
        List.length_range]
    rw [hlen, ih (fun e he => hf e (Nat.lt_succ_of_lt he))]

private lemma lpOfIDMCore_mem_LPFeasibility_iff {I' : IDMInstance}
    (hI' : I'.IsWellFormed) (hlife : I'.lifetime ≤ 2 * I'.debts.length) (b : ℕ) :
    lpOfIDMCore I' b ∈ LPFeasibility ↔ HasCleanPerfect I' .FP b := by
  set n := I'.initAssets.length
  set m := I'.debts.length
  set T := 2 * m
  have hn_eq : n = I'.numNodes := hI'.1
  have hdl_le : ∀ e : Fin m, I'.debts[e].deadline ≤ T := fun e =>
    (I'.le_lifetime_of_mem (List.getElem_mem e.2)).trans hlife
  have hst_ge : ∀ e : Fin m, 1 ≤ I'.debts[e].start := fun e =>
    (hI'.2 I'.debts[e] (List.getElem_mem e.2)).2.2.2.1
  have hst_le : ∀ e : Fin m, I'.debts[e].start ≤ I'.debts[e].deadline := fun e =>
    (hI'.2 I'.debts[e] (List.getElem_mem e.2)).2.2.2.2
  constructor
  · rintro ⟨x, hx⟩
    have hrow : ∀ c ∈ lpOfIDMCore I' b, lpEval c.coeffs x ≤ (c.bound : ℚ) := fun c hc => hx c hc
    have hnn : ∀ j < n + m * T, 0 ≤ x j := by
      intro j hj
      have hc : { coeffs := List.replicate j 0 ++ [-1], bound := 0 } ∈ lpOfIDMCore I' b := by
        unfold lpOfIDMCore lpNonnegRows
        simp only [List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inl (Or.inl (Or.inl ⟨j, hj, rfl⟩)))
      have h := hrow _ hc
      rw [lpEval_replicate_zero_append_singleton] at h
      norm_num at h
      linarith
    have hbud : ∑ v ∈ Finset.range n, x v ≤ (b : ℚ) := by
      have hc : lpBudgetRow n b ∈ lpOfIDMCore I' b := by
        unfold lpOfIDMCore
        simp only [List.mem_append, List.mem_singleton]
        exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
      have h := hrow _ hc
      dsimp only [lpBudgetRow] at h
      rw [lpEval_replicate] at h
      simpa using h
    have hout : ∀ (e : Fin m) (τ0 : ℕ), τ0 < T →
        ¬(I'.debts[e].start ≤ τ0 + 1 ∧ τ0 + 1 ≤ I'.debts[e].deadline) →
        x (lpPayIdx n T e.1 τ0) = 0 := by
      intro e τ0 hτ0 hnot
      have hc : { coeffs := List.replicate (lpPayIdx n T e.1 τ0) 0 ++ [1], bound := 0 } ∈
          lpOfIDMCore I' b := by
        unfold lpOfIDMCore lpOutOfWindowRows
        simp only [List.mem_append, List.mem_flatMap, List.mem_range]
        refine Or.inl (Or.inl (Or.inr ⟨e.1, e.2, τ0, hτ0, ?_⟩))
        have hd : I'.debts.getD e.1 defaultDebt = I'.debts[e] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e.2]
        simp only [hd, hnot, ↓reduceIte]
        exact List.mem_singleton_self _
      have h := hrow _ hc
      rw [lpEval_replicate_zero_append_singleton] at h
      have hidx : lpPayIdx n T e.1 τ0 < n + m * T := by
        unfold lpPayIdx
        have : e.1 * T + T ≤ m * T := by
          have : (e.1 + 1) * T ≤ m * T := Nat.mul_le_mul_right T e.2
          linarith
        omega
      have h0 := hnn _ hidx
      norm_num at h
      linarith
    have htot_T : ∀ e : Fin m,
        ∑ τ0 ∈ Finset.range T, x (lpPayIdx n T e.1 τ0) = (I'.debts[e].amount : ℚ) := by
      intro e
      have hd : I'.debts.getD e.1 defaultDebt = I'.debts[e] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e.2]
      let cPos : List ℤ := List.replicate n 0 ++
        (List.range m).flatMap fun e' => List.replicate T (if e' = e.1 then (1 : ℤ) else 0)
      let cNeg : List ℤ := List.replicate n 0 ++
        (List.range m).flatMap fun e' => List.replicate T (if e' = e.1 then (-1 : ℤ) else 0)
      have hcP : { coeffs := cPos, bound := (I'.debts[e].amount : ℤ) } ∈ lpOfIDMCore I' b := by
        unfold lpOfIDMCore lpDebtEqRows
        simp only [List.mem_append, List.mem_flatMap, List.mem_range]
        refine Or.inl (Or.inr ⟨e.1, e.2, ?_⟩)
        rw [hd]; exact List.mem_cons.mpr (Or.inl rfl)
      have hcN : { coeffs := cNeg, bound := -((I'.debts[e].amount : ℤ)) } ∈ lpOfIDMCore I' b := by
        unfold lpOfIDMCore lpDebtEqRows
        simp only [List.mem_append, List.mem_flatMap, List.mem_range]
        refine Or.inl (Or.inr ⟨e.1, e.2, ?_⟩)
        rw [hd]; exact List.mem_cons.mpr (Or.inr (List.mem_singleton_self _))
      have hP := hrow _ hcP
      have hN := hrow _ hcN
      have hevalP : lpEval cPos x = ∑ τ0 ∈ Finset.range T, x (lpPayIdx n T e.1 τ0) := by
        dsimp only [cPos]
        rw [lpEval_append, lpEval_replicate_zero, zero_add, List.length_replicate,
          lpEval_range_flatMap_fixed m T _ (fun _ _ => List.length_replicate)]
        rw [Finset.sum_eq_single e.1]
        · rw [lpEval_replicate]; simp [lpPayIdx, Nat.add_assoc]
        · intro e' _ hne; rw [lpEval_replicate]; simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr e.2) hnot
      have hevalN : lpEval cNeg x = -(∑ τ0 ∈ Finset.range T, x (lpPayIdx n T e.1 τ0)) := by
        dsimp only [cNeg]
        rw [lpEval_append, lpEval_replicate_zero, zero_add, List.length_replicate,
          lpEval_range_flatMap_fixed m T _ (fun _ _ => List.length_replicate)]
        rw [Finset.sum_eq_single e.1]
        · rw [lpEval_replicate]
          simp [lpPayIdx, Nat.add_assoc, Finset.sum_neg_distrib]
        · intro e' _ hne; rw [lpEval_replicate]; simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr e.2) hnot
      rw [hevalP] at hP
      rw [hevalN] at hN
      push_cast at hP hN
      linarith
    let B : ℕ → ℚ := fun v => if v < n then x v else 0
    let σ : Schedule := fun e t =>
      if e < m ∧ 1 ≤ t ∧ t ≤ T then x (lpPayIdx n T e (t - 1)) else 0
    have hσ_nn : ∀ (e : Fin m) (t : ℕ), 0 ≤ σ e.1 t := by
      intro e t
      dsimp only [σ]
      split_ifs with h
      · apply hnn
        unfold lpPayIdx
        have h1 : (e.1 + 1) * T ≤ m * T := Nat.mul_le_mul_right T e.2
        have h2 : t - 1 < T := by omega
        linarith
      · exact le_rfl
    have hσ_supp : ∀ (e : Fin m) (t : ℕ),
        (t < I'.debts[e].start ∨ I'.debts[e].deadline < t) → σ e.1 t = 0 := by
      intro e t hbad
      dsimp only [σ]
      split_ifs with h
      · have hτ0 : t - 1 < T := by omega
        have hnot : ¬(I'.debts[e].start ≤ (t - 1) + 1 ∧ (t - 1) + 1 ≤ I'.debts[e].deadline) := by
          omega
        exact hout e (t - 1) hτ0 hnot
      · rfl
    have hσ_tot : ∀ e : Fin m,
        ∑ τ ∈ Finset.Icc I'.debts[e].start I'.debts[e].deadline, σ e.1 τ =
          (I'.debts[e].amount : ℚ) := by
      intro e
      rw [← htot_T e]
      have hT_eq : ∑ τ0 ∈ Finset.range T, x (lpPayIdx n T e.1 τ0) =
          ∑ τ ∈ Finset.Icc 1 T, σ e.1 τ := by
        refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
        · intro τ0 hτ0; simp only [Finset.mem_range] at hτ0; simp only [Finset.mem_Icc]; omega
        · intro a _ b' _ hab; dsimp at hab; omega
        · intro τ hτ
          simp only [Finset.mem_coe, Finset.mem_Icc] at hτ
          exact ⟨τ - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
        · intro τ0 hτ0
          simp only [Finset.mem_range] at hτ0
          dsimp only [σ]
          have h1 : 1 ≤ τ0 + 1 := by omega
          have h2 : τ0 + 1 ≤ T := by omega
          simp only [e.2, h1, h2, and_self, ↓reduceIte, Nat.add_sub_cancel]
      rw [hT_eq]
      refine Finset.sum_subset ?_ ?_
      · intro τ hτ
        simp only [Finset.mem_Icc] at hτ ⊢
        exact ⟨(hst_ge e).trans hτ.1, hτ.2.trans (hdl_le e)⟩
      · intro τ _ hnot
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        exact hσ_supp e τ hnot
    have hpaid_eq : ∀ (e : Fin m) (t0 : ℕ), t0 < T →
        IDMInstance.paidBy σ e.1 (t0 + 1) =
          ∑ τ0 ∈ Finset.range T, if τ0 ≤ t0 then x (lpPayIdx n T e.1 τ0) else 0 := by
      intro e t0 ht0
      symm
      dsimp only [IDMInstance.paidBy_eq]
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro τ0 hτ0
        simp only [Finset.mem_filter, Finset.mem_range] at hτ0
        simp only [Finset.mem_Icc]; omega
      · intro a _ b' _ hab; dsimp at hab; omega
      · intro τ hτ
        simp only [Finset.mem_coe, Finset.mem_Icc] at hτ
        exact ⟨τ - 1, Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩), by dsimp; omega⟩
      · intro τ0 hτ0
        simp only [Finset.mem_filter, Finset.mem_range] at hτ0
        dsimp only [σ]
        have h1 : 1 ≤ τ0 + 1 := by omega
        have h2 : τ0 + 1 ≤ T := by omega
        simp only [e.2, h1, h2, and_self, ↓reduceIte, Nat.add_sub_cancel]
    have hcash : ∀ v < I'.numNodes, ∀ t : ℕ, 0 ≤ I'.cashWithBailout B σ v t := by
      intro v hv t
      have hv_n : v < n := hn_eq.symm ▸ hv
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · rw [cashWithBailout_eq_cum]
        have h0 : ∀ e : Fin m, IDMInstance.paidBy σ e.1 0 = 0 := by
          intro e; dsimp only [IDMInstance.paidBy_eq]; simp
        simp only [h0, ite_self, Finset.sum_const_zero, sub_zero, add_zero]
        have hBv : 0 ≤ B v := by
          dsimp only [B]; simp only [hv_n, ↓reduceIte]; exact hnn v (by omega)
        have hinit : (0 : ℚ) ≤ (I'.initAsset v : ℚ) := Nat.cast_nonneg _
        linarith
      · by_cases htT : t ≤ T
        · set t0 := t - 1
          have ht0_lt : t0 < T := by omega
          have ht_eq : t = t0 + 1 := by omega
          let bPart : List ℤ := (List.range n).map fun w => if w = v then (-1 : ℤ) else 0
          let xPart : List ℤ := (List.range m).flatMap fun e =>
            let d := I'.debts.getD e defaultDebt
            let coef : ℤ := (if d.debtor = v then (1 : ℤ) else 0) -
              (if d.creditor = v then (1 : ℤ) else 0)
            (List.range T).map fun τ0 => if τ0 ≤ t0 then coef else 0
          have hc : { coeffs := bPart ++ xPart, bound := (I'.initAssets.getD v 0 : ℤ) } ∈
              lpOfIDMCore I' b := by
            unfold lpOfIDMCore lpCashRows
            simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
            exact Or.inr ⟨v, hv_n, t0, ht0_lt, rfl⟩
          have h := hrow _ hc
          have hbLen : bPart.length = n := by simp [bPart]
          have hbEval : lpEval bPart x = -B v := by
            dsimp only [bPart, B]
            rw [lpEval_range_map, Finset.sum_eq_single v]
            · simp [hv_n]
            · intro w _ hne; simp [hne]
            · intro hnot; exact absurd (Finset.mem_range.mpr hv_n) hnot
          have hxEval : lpEval xPart (fun j => x (n + j)) =
              (∑ e : Fin m,
                if I'.debts[e].debtor = v then IDMInstance.paidBy σ e.1 t else 0) -
              (∑ e : Fin m,
                if I'.debts[e].creditor = v then IDMInstance.paidBy σ e.1 t else 0) := by
            dsimp only [xPart]
            rw [lpEval_range_flatMap_fixed m T _ (fun _ _ => by simp)]
            rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun e _ => ?_
            have hd : I'.debts.getD e.1 defaultDebt = I'.debts[e] := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e.2]
            rw [lpEval_range_map, ht_eq, hpaid_eq e t0 ht0_lt, hd]
            simp only [lpPayIdx, Nat.add_assoc]
            by_cases hdeb : I'.debts[e].debtor = v <;> by_cases hcred : I'.debts[e].creditor = v
            · simp only [hdeb, hcred, ↓reduceIte, sub_self, ite_self, Int.cast_zero, zero_mul,
                Finset.sum_const_zero]
            · simp only [hdeb, hcred, ↓reduceIte, sub_zero]
              refine Finset.sum_congr rfl fun τ0 _ => by split_ifs <;> simp
            · simp only [hdeb, hcred, ↓reduceIte, zero_sub, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun τ0 _ => by split_ifs <;> simp
            · simp only [hdeb, hcred, ↓reduceIte, sub_self, ite_self, Int.cast_zero, zero_mul,
                Finset.sum_const_zero]
          rw [lpEval_append, hbLen, hbEval, hxEval] at h
          rw [cashWithBailout_eq_cum]
          have hinit_eq : (I'.initAssets.getD v 0 : ℚ) = (I'.initAsset v : ℚ) := by
            simp [IDMInstance.initAsset_eq]
          have hbound_eq : ((I'.initAssets.getD v 0 : ℤ) : ℚ) = (I'.initAsset v : ℚ) := by
            simp [IDMInstance.initAsset_eq]
          rw [hbound_eq] at h
          linarith
        · have hpaid_ge : ∀ e : Fin m, IDMInstance.paidBy σ e.1 t = IDMInstance.paidBy σ e.1 T := by
            intro e
            dsimp only [IDMInstance.paidBy_eq]
            symm
            refine Finset.sum_subset (fun τ hτ => by
                simp only [Finset.mem_Icc] at hτ ⊢; exact ⟨hτ.1, by omega⟩)
              (fun τ hτ hnot => by
                simp only [Finset.mem_Icc] at hτ hnot
                exact hσ_supp e τ (Or.inr (lt_of_le_of_lt (hdl_le e) (by omega))))
          have hT0 : 0 ≤ I'.cashWithBailout B σ v T := by
            by_cases hm0 : T = 0
            · rw [hm0, cashWithBailout_eq_cum]
              have h0 : ∀ e : Fin m, IDMInstance.paidBy σ e.1 0 = 0 := by
                intro e; dsimp only [IDMInstance.paidBy_eq]; simp
              simp only [h0, ite_self, Finset.sum_const_zero, sub_zero, add_zero]
              have hBv : 0 ≤ B v := by
                dsimp only [B]; simp only [hv_n, ↓reduceIte]; exact hnn v (by omega)
              have hinit : (0 : ℚ) ≤ (I'.initAsset v : ℚ) := Nat.cast_nonneg _
              linarith
            · set t0 := T - 1
              have ht0_lt : t0 < T := by omega
              have hT_eq : T = t0 + 1 := by omega
              let bPart : List ℤ := (List.range n).map fun w => if w = v then (-1 : ℤ) else 0
              let xPart : List ℤ := (List.range m).flatMap fun e =>
                let d := I'.debts.getD e defaultDebt
                let coef : ℤ := (if d.debtor = v then (1 : ℤ) else 0) -
                  (if d.creditor = v then (1 : ℤ) else 0)
                (List.range T).map fun τ0 => if τ0 ≤ t0 then coef else 0
              have hc : { coeffs := bPart ++ xPart, bound := (I'.initAssets.getD v 0 : ℤ) } ∈
                  lpOfIDMCore I' b := by
                unfold lpOfIDMCore lpCashRows
                simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
                exact Or.inr ⟨v, hv_n, t0, ht0_lt, rfl⟩
              have h := hrow _ hc
              have hbLen : bPart.length = n := by simp [bPart]
              have hbEval : lpEval bPart x = -B v := by
                dsimp only [bPart, B]
                rw [lpEval_range_map, Finset.sum_eq_single v]
                · simp [hv_n]
                · intro w _ hne; simp [hne]
                · intro hnot; exact absurd (Finset.mem_range.mpr hv_n) hnot
              have hxEval : lpEval xPart (fun j => x (n + j)) =
                  (∑ e : Fin m,
                    if I'.debts[e].debtor = v then IDMInstance.paidBy σ e.1 T else 0) -
                  (∑ e : Fin m,
                    if I'.debts[e].creditor = v then IDMInstance.paidBy σ e.1 T else 0) := by
                dsimp only [xPart]
                rw [lpEval_range_flatMap_fixed m T _ (fun _ _ => by simp)]
                rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
                refine Finset.sum_congr rfl fun e _ => ?_
                have hd : I'.debts.getD e.1 defaultDebt = I'.debts[e] := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e.2]
                have hp := hpaid_eq e t0 ht0_lt
                rw [← hT_eq] at hp
                rw [lpEval_range_map, hp, hd]
                simp only [lpPayIdx, Nat.add_assoc]
                by_cases hdeb : I'.debts[e].debtor = v <;>
                  by_cases hcred : I'.debts[e].creditor = v
                · simp only [hdeb, hcred, ↓reduceIte, sub_self, ite_self, Int.cast_zero, zero_mul,
                    Finset.sum_const_zero]
                · simp only [hdeb, hcred, ↓reduceIte, sub_zero]
                  refine Finset.sum_congr rfl fun τ0 _ => by split_ifs <;> simp
                · simp only [hdeb, hcred, ↓reduceIte, zero_sub, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun τ0 _ => by split_ifs <;> simp
                · simp only [hdeb, hcred, ↓reduceIte, sub_self, ite_self, Int.cast_zero, zero_mul,
                    Finset.sum_const_zero]
              rw [lpEval_append, hbLen, hbEval, hxEval] at h
              rw [cashWithBailout_eq_cum]
              have hbound_eq : ((I'.initAssets.getD v 0 : ℤ) : ℚ) = (I'.initAsset v : ℚ) := by
                simp [IDMInstance.initAsset_eq]
              rw [hbound_eq] at h
              linarith
          rw [cashWithBailout_eq_cum] at hT0 ⊢
          simp only [hpaid_ge]
          exact hT0
    refine ⟨B, σ, ⟨fun v hv => ?_, ?_⟩, hσ_nn, hσ_supp, hσ_tot, hcash⟩
    · dsimp only [B]
      have hvn : v < n := hn_eq.symm ▸ hv
      simp only [hvn, ↓reduceIte]
      exact hnn v (by omega)
    · rw [← hn_eq]
      calc ∑ v ∈ Finset.range n, B v
          = ∑ v ∈ Finset.range n, x v := by
            refine Finset.sum_congr rfl fun v hv => ?_
            dsimp only [B]; have hvn : v < n := Finset.mem_range.mp hv; simp only [hvn, ↓reduceIte]
        _ ≤ (b : ℚ) := hbud
  · rintro ⟨B, σ, hB, hcl⟩
    let x : ℕ → ℚ := fun j =>
      if j < n then B j
      else if T = 0 then 0
      else σ ((j - n) / T) ((j - n) % T + 1)
    have hx_B : ∀ v < n, x v = B v := fun v hv => by dsimp only [x]; simp only [hv, ↓reduceIte]
    have hx_σ : ∀ (e : ℕ) (τ0 : ℕ), τ0 < T →
        x (lpPayIdx n T e τ0) = σ e (τ0 + 1) := by
      intro e τ0 hτ0
      have hTpos : 0 < T := Nat.pos_of_ne_zero (by omega)
      have hge : ¬(lpPayIdx n T e τ0 < n) := by unfold lpPayIdx; omega
      have hTne : T ≠ 0 := by omega
      have hsub : lpPayIdx n T e τ0 - n = τ0 + T * e := by unfold lpPayIdx; ring_nf; omega
      dsimp only [x]
      simp only [hge, hTne, ↓reduceIte]
      rw [hsub, Nat.add_mul_div_left _ _ hTpos,
        Nat.div_eq_of_lt hτ0, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hτ0]
    refine ⟨x, fun c hc => ?_⟩
    change lpEval c.coeffs x ≤ (c.bound : ℚ)
    unfold lpOfIDMCore at hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with (((hnn | hbud) | hout) | heq) | hcash
    · unfold lpNonnegRows at hnn
      simp only [List.mem_map, List.mem_range] at hnn
      rcases hnn with ⟨j, hj, rfl⟩
      rw [lpEval_replicate_zero_append_singleton]
      have hxnn : 0 ≤ x j := by
        dsimp only [x]
        split_ifs with h1 h2
        · exact hB.nonneg (hn_eq ▸ h1)
        · exact le_rfl
        · have he_lt : (j - n) / T < m := by
            have hTpos : 0 < T := Nat.pos_of_ne_zero h2
            have hj' : j < n + m * T := hj
            exact (Nat.div_lt_iff_lt_mul hTpos).mpr (by omega)
          exact isCleanPerfect_nonneg hcl ⟨(j - n) / T, he_lt⟩ ((j - n) % T + 1)
      norm_num; linarith
    · subst hbud
      dsimp only [lpBudgetRow]
      rw [lpEval_replicate]
      have hsum : ∑ v ∈ Finset.range n, (1 : ℚ) * x v = ∑ v ∈ Finset.range I'.numNodes, B v := by
        rw [← hn_eq]
        refine Finset.sum_congr rfl fun v hv => by rw [one_mul, hx_B v (Finset.mem_range.mp hv)]
      simp only [Int.cast_one, Int.cast_natCast]
      rw [hsum]
      exact hB.2
    · unfold lpOutOfWindowRows at hout
      simp only [List.mem_flatMap, List.mem_range] at hout
      rcases hout with ⟨e, he, τ0, hτ0, hmem⟩
      have hd : I'.debts.getD e defaultDebt = I'.debts[e] := by
        simp [List.getD_eq_getElem?_getD, he]
      rw [hd] at hmem
      split_ifs at hmem with hin
      · cases hmem
      · simp only [List.mem_singleton] at hmem
        subst hmem
        rw [lpEval_replicate_zero_append_singleton, hx_σ e τ0 hτ0]
        have h0 : σ e (τ0 + 1) = 0 :=
          hcl.2.1 ⟨e, he⟩ (τ0 + 1) (by simp only [Fin.getElem_fin]; omega)
        simp [h0]
    · unfold lpDebtEqRows at heq
      simp only [List.mem_flatMap, List.mem_range] at heq
      rcases heq with ⟨e, he, hmem⟩
      have hd : I'.debts.getD e defaultDebt = I'.debts[e] := by
        simp [List.getD_eq_getElem?_getD, he]
      rw [hd] at hmem
      have hsum_T : ∑ τ0 ∈ Finset.range T, σ e (τ0 + 1) = (I'.debts[e].amount : ℚ) := by
        have htot_e := hcl.2.2.1 ⟨e, he⟩
        simp only [Fin.getElem_fin] at htot_e
        rw [← htot_e]
        have hIcc : ∑ τ0 ∈ Finset.range T, σ e (τ0 + 1) = ∑ τ ∈ Finset.Icc 1 T, σ e τ := by
          refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
          · intro τ0 hτ0; simp only [Finset.mem_range] at hτ0; simp only [Finset.mem_Icc]; omega
          · intro a _ b' _ hab; dsimp at hab; omega
          · intro τ hτ; simp only [Finset.mem_coe, Finset.mem_Icc] at hτ
            exact ⟨τ - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
          · intro _ _; rfl
        rw [hIcc]
        symm
        refine Finset.sum_subset ?_ ?_
        · intro τ hτ
          simp only [Finset.mem_Icc] at hτ ⊢
          have h1 := hst_ge ⟨e, he⟩; have h2 := hdl_le ⟨e, he⟩
          simp only [Fin.getElem_fin] at h1 h2
          exact ⟨h1.trans hτ.1, hτ.2.trans h2⟩
        · intro τ _ hnot
          simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
          exact hcl.2.1 ⟨e, he⟩ τ (by simp only [Fin.getElem_fin]; exact hnot)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · dsimp only
        rw [lpEval_append, lpEval_replicate_zero, zero_add, List.length_replicate,
          lpEval_range_flatMap_fixed m T _ (fun _ _ => List.length_replicate)]
        rw [Finset.sum_eq_single e]
        · rw [lpEval_replicate]
          have h1 : ∑ τ0 ∈ Finset.range T, (1 : ℚ) * x (n + (e * T + τ0)) =
              ∑ τ0 ∈ Finset.range T, σ e (τ0 + 1) := by
            refine Finset.sum_congr rfl fun τ0 hτ0 => by
              rw [one_mul, ← Nat.add_assoc]
              exact hx_σ e τ0 (Finset.mem_range.mp hτ0)
          simp only [↓reduceIte, Int.cast_one]
          rw [h1, hsum_T]
          norm_cast
        · intro e' _ hne; rw [lpEval_replicate]; simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr he) hnot
      · dsimp only
        rw [lpEval_append, lpEval_replicate_zero, zero_add, List.length_replicate,
          lpEval_range_flatMap_fixed m T _ (fun _ _ => List.length_replicate)]
        rw [Finset.sum_eq_single e]
        · rw [lpEval_replicate]
          have h1 : ∑ τ0 ∈ Finset.range T, (-1 : ℚ) * x (n + (e * T + τ0)) =
              -(∑ τ0 ∈ Finset.range T, σ e (τ0 + 1)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun τ0 hτ0 => by
              rw [neg_one_mul, ← Nat.add_assoc]
              exact congrArg Neg.neg (hx_σ e τ0 (Finset.mem_range.mp hτ0))
          simp only [↓reduceIte, Int.cast_neg, Int.cast_one]
          rw [h1, hsum_T]
          push_cast; exact le_rfl
        · intro e' _ hne; rw [lpEval_replicate]; simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr he) hnot
    · unfold lpCashRows at hcash
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hcash
      rcases hcash with ⟨v, hv, t0, ht0, rfl⟩
      dsimp only
      rw [lpEval_append]
      have hbLen : ((List.range n).map fun w => if w = v then (-1 : ℤ) else 0).length = n := by
        simp
      rw [hbLen]
      have hbEval : lpEval ((List.range n).map fun w => if w = v then (-1 : ℤ) else 0) x =
        -B v := by
        rw [lpEval_range_map, Finset.sum_eq_single v]
        · simp [hx_B v hv]
        · intro w _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr hv) hnot
      have hpaid_eq : ∀ e : Fin m,
          ∑ τ0 ∈ Finset.range T, (if τ0 ≤ t0 then σ e.1 (τ0 + 1) else 0) =
            IDMInstance.paidBy σ e.1 (t0 + 1) := by
        intro e
        dsimp only [IDMInstance.paidBy_eq]
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
        · intro τ0 hτ0
          simp only [Finset.mem_filter, Finset.mem_range] at hτ0
          simp only [Finset.mem_Icc]; omega
        · intro a _ b' _ hab; dsimp at hab; omega
        · intro τ hτ
          simp only [Finset.mem_coe, Finset.mem_Icc] at hτ
          exact ⟨τ - 1, Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩), by dsimp; omega⟩
        · intro _ _; rfl
      have hxEval : lpEval ((List.range m).flatMap fun e =>
            let d := I'.debts.getD e defaultDebt
            let coef : ℤ := (if d.debtor = v then (1 : ℤ) else 0) -
              (if d.creditor = v then (1 : ℤ) else 0)
            (List.range T).map fun τ0 => if τ0 ≤ t0 then coef else 0)
          (fun j => x (n + j)) =
          (∑ e : Fin m,
            if I'.debts[e].debtor = v then IDMInstance.paidBy σ e.1 (t0 + 1) else 0) -
          (∑ e : Fin m,
            if I'.debts[e].creditor = v then IDMInstance.paidBy σ e.1 (t0 + 1) else 0) := by
        rw [lpEval_range_flatMap_fixed m T _ (fun _ _ => by simp)]
        rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hd : I'.debts.getD e.1 defaultDebt = I'.debts[e] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e.2]
        rw [lpEval_range_map, hd, ← hpaid_eq e]
        have hxstep : ∀ τ0 ∈ Finset.range T, x (n + (e.1 * T + τ0)) = σ e.1 (τ0 + 1) :=
          fun τ0 hτ0 => by
            rw [← Nat.add_assoc]; exact hx_σ e.1 τ0 (Finset.mem_range.mp hτ0)
        split_ifs with hdeb hcred
        · simp
        · simp only [sub_zero]
          refine Finset.sum_congr rfl fun τ0 hτ0 => ?_
          split_ifs
          · simp [hxstep τ0 hτ0]
          · simp
        · rw [show (0 : ℚ) - (∑ τ0 ∈ Finset.range T, if τ0 ≤ t0 then σ e.1 (τ0 + 1) else 0) =
              -(∑ τ0 ∈ Finset.range T, if τ0 ≤ t0 then σ e.1 (τ0 + 1) else 0) by ring,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun τ0 hτ0 => ?_
          split_ifs
          · simp [hxstep τ0 hτ0]
          · simp
        · simp
      rw [hbEval, hxEval]
      have hnonneg := hcl.2.2.2 v (hn_eq ▸ hv) (t0 + 1)
      rw [cashWithBailout_eq_cum] at hnonneg
      have hbound_eq : ((I'.initAssets.getD v 0 : ℤ) : ℚ) = (I'.initAsset v : ℚ) := by
        simp [IDMInstance.initAsset_eq]
      rw [hbound_eq]
      linarith

private lemma computableInPolyTime_lpNonnegRows :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => lpNonnegRows p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) LPFeasibility.encSystem := by
  unfold lpNonnegRows
  let encIn := encPair (encPair encUnary encUnary) encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encUnary :=
    (fst encUnary encUnary).comp (fst _ _)
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (snd encUnary encUnary).comp (fst _ _)
  have hT : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encUnary := snd _ _
  have htot : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1 + p.1.2 * p.2) encIn encUnary :=
    unary_add' hn (unary_mul' hm hT)
  refine mapWithInput (range.comp htot) ?_
  have hj : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2)
      (encPair encIn encUnary) encUnary := snd _ _
  have hzeros : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => List.replicate q.2 (0 : ℤ))
      (encPair encIn encUnary) (encList encIntBin) :=
    ComputableInPolyTime.replicate hj (.const 0)
  have hcoeffs : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => List.replicate q.2 (0 : ℤ) ++ [-1])
      (encPair encIn encUnary) (encList encIntBin) :=
    listAppend' hzeros (.const [-1])
  exact encLinearInequality_mk_polyTime hcoeffs (.const 0)

private lemma computableInPolyTime_lpOutOfWindowRows :
    ComputableInPolyTime (fun p : IDMInstance × ℕ => lpOutOfWindowRows p.1 p.2)
      (encPair encIDM encUnary) LPFeasibility.encSystem := by
  unfold lpOutOfWindowRows lpPayIdx
  let encIn := encPair encIDM encUnary
  have hI : ComputableInPolyTime (fun p : IDMInstance × ℕ => p.1) encIn encIDM := fst _ _
  have hT : ComputableInPolyTime (fun p : IDMInstance × ℕ => p.2) encIn encUnary := snd _ _
  have hm : ComputableInPolyTime (fun p : IDMInstance × ℕ => p.1.debts.length) encIn encUnary :=
    (length_list encDebt).comp (encIDM_debts_polyTime hI)
  refine flatMapWithInput (range.comp hm) ?_
  let enc1 := encPair encIn encUnary
  have hI1 : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × ℕ => q.1.1) enc1 encIDM :=
    hI.comp (fst _ _)
  have hT1 : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × ℕ => q.1.2) enc1 encUnary :=
    hT.comp (fst _ _)
  have he1 : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × ℕ => q.2) enc1 encUnary := snd _ _
  refine flatMapWithInput (range.comp hT1) ?_
  let enc2 := encPair enc1 encUnary
  have hI2 : ComputableInPolyTime (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ => r.1.1.1) enc2 encIDM :=
    hI1.comp (fst _ _)
  have hT2 : ComputableInPolyTime (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ => r.1.1.2) enc2 encUnary :=
    hT1.comp (fst _ _)
  have he2 : ComputableInPolyTime (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ => r.1.2) enc2 encUnary :=
    he1.comp (fst _ _)
  have hτ2 : ComputableInPolyTime (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ => r.2) enc2 encUnary :=
    snd _ _
  have hn2 : ComputableInPolyTime
      (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ => r.1.1.1.initAssets.length) enc2 encUnary :=
    (length_list encNat).comp (encIDM_initAssets_polyTime hI2)
  have hd2 : ComputableInPolyTime
      (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ => r.1.1.1.debts.getD r.1.2 defaultDebt)
      enc2 encDebt :=
    listGetDWithInput (encIDM_debts_polyTime hI2) he2 defaultDebt
  have hτB : ComputableInPolyTime (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ => r.2 + 1) enc2 encNat :=
    binary_add' (unary_to_binary.comp hτ2) (.const 1)
  have hst : ComputableInPolyTime
      (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ => (r.1.1.1.debts.getD r.1.2 defaultDebt).start)
      enc2 encNat := encDebt_start_polyTime hd2
  have hdl : ComputableInPolyTime
      (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ => (r.1.1.1.debts.getD r.1.2 defaultDebt).deadline)
      enc2 encNat := encDebt_deadline_polyTime hd2
  have hcond : ComputableInPolyTime
      (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ =>
        decide ((r.1.1.1.debts.getD r.1.2 defaultDebt).start ≤ r.2 + 1 ∧
          r.2 + 1 ≤ (r.1.1.1.debts.getD r.1.2 defaultDebt).deadline))
      enc2 encBool := by
    have h1 := binary_le' hst hτB
    have h2 := binary_le' hτB hdl
    exact (bool_and' h1 h2).of_enc_eq fun r => congrArg encBool (by simp)
  have hidx : ComputableInPolyTime
      (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ =>
        r.1.1.1.initAssets.length + r.1.2 * r.1.1.2 + r.2) enc2 encUnary :=
    unary_add' (unary_add' hn2 (unary_mul' he2 hT2)) hτ2
  have hrow : ComputableInPolyTime
      (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ =>
        [{ coeffs := List.replicate (r.1.1.1.initAssets.length + r.1.2 * r.1.1.2 + r.2) 0 ++ [1],
           bound := 0 }])
      enc2 LPFeasibility.encSystem := by
    have hc : ComputableInPolyTime
        (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ =>
          List.replicate (r.1.1.1.initAssets.length + r.1.2 * r.1.1.2 + r.2) (0 : ℤ) ++ [1])
        enc2 (encList encIntBin) :=
      listAppend' (ComputableInPolyTime.replicate hidx (.const 0)) (.const [1])
    exact cons' (encLinearInequality_mk_polyTime hc (.const 0)) (.const [])
  exact hcond.ite_decide (.const []) hrow

private lemma computableInPolyTime_lpDebtEqRows :
    ComputableInPolyTime (fun p : IDMInstance × ℕ => lpDebtEqRows p.1 p.2)
      (encPair encIDM encUnary) LPFeasibility.encSystem := by
  unfold lpDebtEqRows
  let encIn := encPair encIDM encUnary
  have hI : ComputableInPolyTime (fun p : IDMInstance × ℕ => p.1) encIn encIDM := fst _ _
  have hT : ComputableInPolyTime (fun p : IDMInstance × ℕ => p.2) encIn encUnary := snd _ _
  have hm : ComputableInPolyTime (fun p : IDMInstance × ℕ => p.1.debts.length) encIn encUnary :=
    (length_list encDebt).comp (encIDM_debts_polyTime hI)
  refine flatMapWithInput (range.comp hm) ?_
  let enc1 := encPair encIn encUnary
  have hI1 : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × ℕ => q.1.1) enc1 encIDM :=
    hI.comp (fst _ _)
  have hT1 : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × ℕ => q.1.2) enc1 encUnary :=
    hT.comp (fst _ _)
  have he1 : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × ℕ => q.2) enc1 encUnary := snd _ _
  have hn1 : ComputableInPolyTime
      (fun q : (IDMInstance × ℕ) × ℕ => q.1.1.initAssets.length) enc1 encUnary :=
    (length_list encNat).comp (encIDM_initAssets_polyTime hI1)
  have hm1 : ComputableInPolyTime
      (fun q : (IDMInstance × ℕ) × ℕ => q.1.1.debts.length) enc1 encUnary :=
    (length_list encDebt).comp (encIDM_debts_polyTime hI1)
  have hd1 : ComputableInPolyTime
      (fun q : (IDMInstance × ℕ) × ℕ => q.1.1.debts.getD q.2 defaultDebt) enc1 encDebt :=
    listGetDWithInput (encIDM_debts_polyTime hI1) he1 defaultDebt
  have hamt : ComputableInPolyTime
      (fun q : (IDMInstance × ℕ) × ℕ => ((q.1.1.debts.getD q.2 defaultDebt).amount : ℤ))
      enc1 encIntBin :=
    intBin_natCast.comp (encDebt_amount_polyTime hd1)
  have hnegAmt : ComputableInPolyTime
      (fun q : (IDMInstance × ℕ) × ℕ => -(((q.1.1.debts.getD q.2 defaultDebt).amount : ℤ)))
      enc1 encIntBin :=
    intBin_neg.comp hamt
  have hzeros : ComputableInPolyTime
      (fun q : (IDMInstance × ℕ) × ℕ => List.replicate q.1.1.initAssets.length (0 : ℤ))
      enc1 (encList encIntBin) :=
    ComputableInPolyTime.replicate hn1 (.const 0)
  have hPosPart : ComputableInPolyTime
      (fun q : (IDMInstance × ℕ) × ℕ =>
        (List.range q.1.1.debts.length).flatMap fun e' =>
          List.replicate q.1.2 (if e' = q.2 then (1 : ℤ) else 0))
      enc1 (encList encIntBin) := by
    refine flatMapWithInput (range.comp hm1) ?_
    have hT2 := hT1.comp (fst enc1 encUnary)
    have he2 := he1.comp (fst enc1 encUnary)
    have he' := snd enc1 encUnary
    have hval : ComputableInPolyTime
        (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ => if r.2 = r.1.2 then (1 : ℤ) else 0)
        (encPair enc1 encUnary) encIntBin :=
      (ite_decide (decide_eq' he' he2) (.const (1 : ℤ)) (.const (0 : ℤ)))
    exact ComputableInPolyTime.replicate hT2 hval
  have hNegPart : ComputableInPolyTime
      (fun q : (IDMInstance × ℕ) × ℕ =>
        (List.range q.1.1.debts.length).flatMap fun e' =>
          List.replicate q.1.2 (if e' = q.2 then (-1 : ℤ) else 0))
      enc1 (encList encIntBin) := by
    refine flatMapWithInput (range.comp hm1) ?_
    have hT2 := hT1.comp (fst enc1 encUnary)
    have he2 := he1.comp (fst enc1 encUnary)
    have he' := snd enc1 encUnary
    have hval : ComputableInPolyTime
        (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ => if r.2 = r.1.2 then (-1 : ℤ) else 0)
        (encPair enc1 encUnary) encIntBin :=
      (ite_decide (decide_eq' he' he2) (.const (-1 : ℤ)) (.const (0 : ℤ)))
    exact ComputableInPolyTime.replicate hT2 hval
  have hr1 := encLinearInequality_mk_polyTime (listAppend' hzeros hPosPart) hamt
  have hr2 := encLinearInequality_mk_polyTime (listAppend' hzeros hNegPart) hnegAmt
  exact cons' hr1 (cons' hr2 (.const []))

private lemma computableInPolyTime_lpCashRows :
    ComputableInPolyTime (fun p : IDMInstance × ℕ => lpCashRows p.1 p.2)
      (encPair encIDM encUnary) LPFeasibility.encSystem := by
  unfold lpCashRows
  let encIn := encPair encIDM encUnary
  have hI : ComputableInPolyTime (fun p : IDMInstance × ℕ => p.1) encIn encIDM := fst _ _
  have hT : ComputableInPolyTime (fun p : IDMInstance × ℕ => p.2) encIn encUnary := snd _ _
  have hn : ComputableInPolyTime (fun p : IDMInstance × ℕ => p.1.initAssets.length)
      encIn encUnary :=
    (length_list encNat).comp (encIDM_initAssets_polyTime hI)
  refine flatMapWithInput (range.comp hn) ?_
  let enc1 := encPair encIn encUnary
  have hI1 := hI.comp (fst encIn encUnary)
  have hT1 := hT.comp (fst encIn encUnary)
  have hv1 := snd encIn encUnary
  refine mapWithInput (range.comp hT1) ?_
  let enc2 := encPair enc1 encUnary
  have hI2 := hI1.comp (fst enc1 encUnary)
  have hT2 := hT1.comp (fst enc1 encUnary)
  have hv2 := hv1.comp (fst enc1 encUnary)
  have ht0 := snd enc1 encUnary
  have hn2 : ComputableInPolyTime
      (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ => r.1.1.1.initAssets.length) enc2 encUnary :=
    (length_list encNat).comp (encIDM_initAssets_polyTime hI2)
  have hm2 : ComputableInPolyTime
      (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ => r.1.1.1.debts.length) enc2 encUnary :=
    (length_list encDebt).comp (encIDM_debts_polyTime hI2)
  have hbPart : ComputableInPolyTime
      (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ =>
        (List.range r.1.1.1.initAssets.length).map fun w => if w = r.1.2 then (-1 : ℤ) else 0)
      enc2 (encList encIntBin) := by
    refine mapWithInput (range.comp hn2) ?_
    exact ite_decide (decide_eq' (snd enc2 encUnary) (hv2.comp (fst enc2 encUnary)))
      (.const (-1 : ℤ)) (.const (0 : ℤ))
  have hxPart : ComputableInPolyTime
      (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ =>
        (List.range r.1.1.1.debts.length).flatMap fun e =>
          let d := r.1.1.1.debts.getD e defaultDebt
          let coef : ℤ := (if d.debtor = r.1.2 then (1 : ℤ) else 0) -
            (if d.creditor = r.1.2 then (1 : ℤ) else 0)
          (List.range r.1.1.2).map fun τ0 => if τ0 ≤ r.2 then coef else 0)
      enc2 (encList encIntBin) := by
    refine flatMapWithInput (range.comp hm2) ?_
    let enc3 := encPair enc2 encUnary
    have hI3 := hI2.comp (fst enc2 encUnary)
    have hT3 := hT2.comp (fst enc2 encUnary)
    have hv3 := unary_to_binary.comp (hv2.comp (fst enc2 encUnary))
    have ht03 := ht0.comp (fst enc2 encUnary)
    have he3 := snd enc2 encUnary
    have hd3 : ComputableInPolyTime
        (fun s : (((IDMInstance × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.1.debts.getD s.2 defaultDebt)
        enc3 encDebt :=
      listGetDWithInput (encIDM_debts_polyTime hI3) he3 defaultDebt
    have hdeb : ComputableInPolyTime
        (fun s : (((IDMInstance × ℕ) × ℕ) × ℕ) × ℕ =>
          if (s.1.1.1.1.debts.getD s.2 defaultDebt).debtor = s.1.1.2 then (1 : ℤ) else 0)
        enc3 encIntBin :=
      ite_decide (decide_eq' (encDebt_debtor_polyTime hd3) hv3) (.const (1 : ℤ)) (.const (0 : ℤ))
    have hcred : ComputableInPolyTime
        (fun s : (((IDMInstance × ℕ) × ℕ) × ℕ) × ℕ =>
          if (s.1.1.1.1.debts.getD s.2 defaultDebt).creditor = s.1.1.2 then (1 : ℤ) else 0)
        enc3 encIntBin :=
      ite_decide (decide_eq' (encDebt_creditor_polyTime hd3) hv3) (.const (1 : ℤ)) (.const (0 : ℤ))
    have hcoef : ComputableInPolyTime
        (fun s : (((IDMInstance × ℕ) × ℕ) × ℕ) × ℕ =>
          (if (s.1.1.1.1.debts.getD s.2 defaultDebt).debtor = s.1.1.2 then (1 : ℤ) else 0) -
          (if (s.1.1.1.1.debts.getD s.2 defaultDebt).creditor = s.1.1.2 then (1 : ℤ) else 0))
        enc3 encIntBin :=
      intBin_sub' hdeb hcred
    refine mapWithInput (range.comp hT3) ?_
    exact ite_decide (unary_le' (snd enc3 encUnary) (ht03.comp (fst enc3 encUnary)))
      (hcoef.comp (fst enc3 encUnary)) (.const (0 : ℤ))
  have hbound : ComputableInPolyTime
      (fun r : ((IDMInstance × ℕ) × ℕ) × ℕ => (r.1.1.1.initAssets.getD r.1.2 0 : ℤ))
      enc2 encIntBin :=
    intBin_natCast.comp (listGetDWithInput (encIDM_initAssets_polyTime hI2) hv2 0)
  exact encLinearInequality_mk_polyTime (listAppend' hbPart hxPart) hbound

private lemma computableInPolyTime_lpOfIDMCore :
    ComputableInPolyTime (fun p : IDMInstance × ℕ => lpOfIDMCore p.1 p.2)
      encIDMBound LPFeasibility.encSystem := by
  unfold lpOfIDMCore
  have hI : ComputableInPolyTime (fun p : IDMInstance × ℕ => p.1) encIDMBound encIDM := fst _ _
  have hb : ComputableInPolyTime (fun p : IDMInstance × ℕ => p.2) encIDMBound encNat := snd _ _
  have hn : ComputableInPolyTime (fun p : IDMInstance × ℕ => p.1.initAssets.length)
      encIDMBound encUnary :=
    (length_list encNat).comp (encIDM_initAssets_polyTime hI)
  have hm : ComputableInPolyTime (fun p : IDMInstance × ℕ => p.1.debts.length)
      encIDMBound encUnary :=
    (length_list encDebt).comp (encIDM_debts_polyTime hI)
  have hT : ComputableInPolyTime (fun p : IDMInstance × ℕ => 2 * p.1.debts.length)
      encIDMBound encUnary :=
    unary_mul' (.const 2) hm
  have h1 := computableInPolyTime_lpNonnegRows.comp ((hn.prod hm).prod hT)
  have h2 : ComputableInPolyTime
      (fun p : IDMInstance × ℕ => [lpBudgetRow p.1.initAssets.length p.2])
      encIDMBound LPFeasibility.encSystem :=
    cons' (encLinearInequality_mk_polyTime
      (ComputableInPolyTime.replicate hn (.const (1 : ℤ))) (intBin_natCast.comp hb)) (.const [])
  have h3 := computableInPolyTime_lpOutOfWindowRows.comp (hI.prod hT)
  have h4 := computableInPolyTime_lpDebtEqRows.comp (hI.prod hT)
  have h5 := computableInPolyTime_lpCashRows.comp (hI.prod hT)
  exact listAppend' (listAppend' (listAppend' (listAppend' h1 h2) h3) h4) h5

/-- **Theorem 9 (`thm:ptime fractional`, Bailout Minimization)**: Fractional Bailout Minimization
is decidable in polynomial time (`BailoutMinimization .FP ∈ P encIDMBound`). -/
public theorem bailoutMinimization_fp_mem_P :
    BailoutMinimization .FP ∈ P encIDMBound := by
  obtain ⟨decLP, hdecLP_poly, hdecLP_iff⟩ := lpFeasibility_mem_P
  let g : IDMInstance × ℕ → Bool :=
    decLP ∘ (fun p : IDMInstance × ℕ => lpOfIDMCore p.1 p.2) ∘
      (fun p : IDMInstance × ℕ => (compressIDM p.1, p.2))
  refine ⟨fun p => isWellFormedBool p.1 && g p, ?_, fun ⟨I, b⟩ => ?_⟩
  · have hwf : ComputableInPolyTime (fun p : IDMInstance × ℕ => isWellFormedBool p.1)
        encIDMBound encBool :=
      computableInPolyTime_isWellFormedBool.comp (fst encIDM encNat)
    have hcomp : ComputableInPolyTime (fun p : IDMInstance × ℕ => (compressIDM p.1, p.2))
        encIDMBound encIDMBound :=
      (computableInPolyTime_compressIDM.comp (fst encIDM encNat)).prod (snd encIDM encNat)
    exact bool_and' hwf (hdecLP_poly.comp (computableInPolyTime_lpOfIDMCore.comp hcomp))
  · dsimp only [g, Function.comp_apply]
    rw [Bool.and_eq_true, isWellFormedBool_eq_true_iff, ← hdecLP_iff]
    constructor
    · intro hmem
      have hI : I.IsWellFormed := hmem.1
      have hI' : (compressIDM I).IsWellFormed := compressIDM_isWellFormed I hI
      have hlife : (compressIDM I).lifetime ≤ 2 * (compressIDM I).debts.length := by
        simpa [compressIDM_eq] using compressIDM_lifetime_le I hI
      refine ⟨hI, ?_⟩
      rw [lpOfIDMCore_mem_LPFeasibility_iff hI' hlife b,
        hasCleanPerfect_iff_mem_bailoutMinimization hI' .FP b,
        compressIDM_mem_bailoutMinimization_iff .FP hI b]
      exact hmem
    · rintro ⟨hI, hlp⟩
      have hI' : (compressIDM I).IsWellFormed := compressIDM_isWellFormed I hI
      have hlife : (compressIDM I).lifetime ≤ 2 * (compressIDM I).debts.length := by
        simpa [compressIDM_eq] using compressIDM_lifetime_le I hI
      rw [lpOfIDMCore_mem_LPFeasibility_iff hI' hlife b,
        hasCleanPerfect_iff_mem_bailoutMinimization hI' .FP b,
        compressIDM_mem_bailoutMinimization_iff .FP hI b] at hlp
      exact hlp

/-- **Theorem 9 (`thm:ptime fractional`, Perfect Scheduling)**: Fractional Perfect Scheduling
is decidable in polynomial time (`PerfectScheduling .FP ∈ P encIDM`). -/
public theorem perfectScheduling_fp_mem_P :
    PerfectScheduling .FP ∈ P encIDM := by
  obtain ⟨dec, hdec_poly, hdec_iff⟩ := bailoutMinimization_fp_mem_P
  refine ⟨fun I => dec (I, 0),
    hdec_poly.comp (id'.prod (.const 0)), fun I => ?_⟩
  rw [perfectScheduling_iff_bailoutMinimization_zero, hdec_iff]


end Papers.arxiv_2403_02198
