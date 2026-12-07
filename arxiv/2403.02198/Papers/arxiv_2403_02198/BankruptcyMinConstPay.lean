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

public import Papers.arxiv_2403_02198.BankruptcyMinConstSound

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 2 (`thm:bankminconstant`): Completeness Schedule Payment & Net-Flow Lemmas

Defines the explicit integral completeness schedule `thm2Pay` (Claim 4 of Theorem 2) and proves
its exact per-vertex net-flow identity `thm2Pay_net` across all 32 vertices of `thm2Digraph`,
together with the list/finset summation helpers used in `BankruptcyMinConst.lean`.
-/

public section

namespace Papers.arxiv_2403_02198

/-- Exact integer payment of debt `d` at time `t` in the Claim 4 schedule for `thm2PPFPRedCore ds`
given equal-cardinality partition mask `m : List Bool`. Every payment is an integer, so the
resulting schedule is simultaneously valid in `.PP` and `.FP`. -/
@[expose] def thm2Pay (ds : List ℕ) (m : List Bool) (d : Debt) (t : ℕ) : ℕ :=
  let n := ds.length
  let inW := decide (10 ≤ t ∧ t ≤ 10 * n + 7)
  let i := t / 10 - 1
  let bA := m.getD i false
  let bB := !bA
  let Ai := 2 * ds.getD i 0
  match (d.debtor, d.creditor) with
  | (0, 2) =>
    if m.getD (d.start / 10 - 1) false then (if t = d.start then d.amount else 0)
    else (if t = d.deadline then d.amount else 0)
  | (4, 2) =>
    if inW && ((t % 10 == 0 && !bA) || (t % 10 == 5 && !bB)) then Ai else 0
  | (4, 5) => if inW && t % 10 == 0 && bA then Ai else 0
  | (4, 18) => if inW && t % 10 == 5 && bB then Ai else 0
  | (7, 8) => if inW && t % 10 == 0 && bA then Ai else 0
  | (7, 5) => if inW && t % 10 == 0 && !bA then Ai else 0
  | (8, 9) =>
    if m.getD (d.start / 10 - 1) false then (if t = d.start then 1 else 0)
    else (if t = d.start + 1 then 1 else 0)
  | (9, 1) => if inW && t % 10 == 0 && bA then 1 else 0
  | (12, 9) => if inW && t % 10 == 1 && bA then 1 else 0
  | (12, 13) => if inW && t % 10 == 1 && !bA then 1 else 0
  | (8, 14) => if inW && t % 10 == 2 && bA then Ai else 0
  | (16, 17) => if inW && t % 10 == 2 && bA then Ai else 0
  | (16, 14) => if inW && t % 10 == 2 && !bA then Ai else 0
  | (20, 21) => if inW && t % 10 == 5 && bB then Ai else 0
  | (20, 18) => if inW && t % 10 == 5 && !bB then Ai else 0
  | (21, 22) =>
    if !m.getD (d.start / 10 - 1) false then (if t = d.start then 1 else 0)
    else (if t = d.start + 1 then 1 else 0)
  | (22, 1) => if inW && t % 10 == 5 && bB then 1 else 0
  | (25, 22) => if inW && t % 10 == 6 && bB then 1 else 0
  | (25, 26) => if inW && t % 10 == 6 && !bB then 1 else 0
  | (21, 27) => if inW && t % 10 == 7 && bB then Ai else 0
  | (29, 30) => if inW && t % 10 == 7 && bB then Ai else 0
  | (29, 27) => if inW && t % 10 == 7 && !bB then Ai else 0
  | (2, 1) | (5, 1) | (14, 1) | (18, 1) | (27, 1) => 0
  | _ => if t = d.start then d.amount else 0

theorem thm2Pay_eq (ds : List ℕ) (m : List Bool) (d : Debt) (t : ℕ) :
    thm2Pay ds m d t =
      let n := ds.length; let inW := decide (10 ≤ t ∧ t ≤ 10 * n + 7)
      let i := t / 10 - 1; let bA := m.getD i false; let bB := !bA; let Ai := 2 * ds.getD i 0
      match (d.debtor, d.creditor) with
      | (0, 2) =>
        if m.getD (d.start / 10 - 1) false then (if t = d.start then d.amount else 0)
        else (if t = d.deadline then d.amount else 0)
      | (4, 2) => if inW && ((t % 10 == 0 && !bA) || (t % 10 == 5 && !bB)) then Ai else 0
      | (4, 5) => if inW && t % 10 == 0 && bA then Ai else 0
      | (4, 18) => if inW && t % 10 == 5 && bB then Ai else 0
      | (7, 8) => if inW && t % 10 == 0 && bA then Ai else 0
      | (7, 5) => if inW && t % 10 == 0 && !bA then Ai else 0
      | (8, 9) =>
        if m.getD (d.start / 10 - 1) false then (if t = d.start then 1 else 0)
        else (if t = d.start + 1 then 1 else 0)
      | (9, 1) => if inW && t % 10 == 0 && bA then 1 else 0
      | (12, 9) => if inW && t % 10 == 1 && bA then 1 else 0
      | (12, 13) => if inW && t % 10 == 1 && !bA then 1 else 0
      | (8, 14) => if inW && t % 10 == 2 && bA then Ai else 0
      | (16, 17) => if inW && t % 10 == 2 && bA then Ai else 0
      | (16, 14) => if inW && t % 10 == 2 && !bA then Ai else 0
      | (20, 21) => if inW && t % 10 == 5 && bB then Ai else 0
      | (20, 18) => if inW && t % 10 == 5 && !bB then Ai else 0
      | (21, 22) =>
        if !m.getD (d.start / 10 - 1) false then (if t = d.start then 1 else 0)
        else (if t = d.start + 1 then 1 else 0)
      | (22, 1) => if inW && t % 10 == 5 && bB then 1 else 0
      | (25, 22) => if inW && t % 10 == 6 && bB then 1 else 0
      | (25, 26) => if inW && t % 10 == 6 && !bB then 1 else 0
      | (21, 27) => if inW && t % 10 == 7 && bB then Ai else 0
      | (29, 30) => if inW && t % 10 == 7 && bB then Ai else 0
      | (29, 27) => if inW && t % 10 == 7 && !bB then Ai else 0
      | (2, 1) | (5, 1) | (14, 1) | (18, 1) | (27, 1) => 0
      | _ => if t = d.start then d.amount else 0 := rfl

lemma list_sum_range_eq_slot (n r t : ℕ) (hr : r ≤ 7) (f : ℕ → ℚ) :
    ((List.range n).map fun i => if t = 10 * (i + 1) + r then f i else 0).sum =
      if 10 ≤ t ∧ t ≤ 10 * n + 7 ∧ t % 10 = r then f (t / 10 - 1) else 0 := by
  have hconv : ∀ m, ((List.range m).map fun i => if t = 10 * (i + 1) + r then f i else 0).sum =
      ∑ i ∈ Finset.range m, if t = 10 * (i + 1) + r then f i else 0 := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Finset.sum_range_succ]
  rw [hconv]
  split_ifs with h
  · have hi_lt : t / 10 - 1 < n := by omega
    have ht_eq : t = 10 * (t / 10 - 1 + 1) + r := by omega
    rw [Finset.sum_eq_single (t / 10 - 1)]
    · rw [← ht_eq]; simp
    · intro i _ hne; simp only [ite_eq_right_iff]; intro heq; exfalso; apply hne; omega
    · intro hmem; exact absurd (Finset.mem_range.mpr hi_lt) hmem
  · apply Finset.sum_eq_zero; intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [ite_eq_right_iff]; intro heq; exfalso; apply h; omega

lemma finset_sum_Icc_slot (n r t : ℕ) (hr : r ≤ 7) (ht : t ≤ 10 * n + 7) (f : ℕ → ℚ) :
    (∑ τ ∈ Finset.Icc 1 t,
      if 10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = r then f (τ / 10 - 1) else 0) =
    ∑ i ∈ Finset.range n, if 10 * (i + 1) + r ≤ t then f i else 0 := by
  let emb : ℕ ↪ ℕ := ⟨fun i => 10 * (i + 1) + r, fun i j hij => by dsimp only at hij; omega⟩
  have hemb : ∀ i, emb i = 10 * (i + 1) + r := fun _ => rfl
  have hsub : (Finset.range n).map emb ⊆ Finset.Icc 1 (10 * n + 7) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    have hi' := Finset.mem_range.mp hi
    simp only [Finset.mem_Icc, hemb]; omega
  calc (∑ τ ∈ Finset.Icc 1 t,
        if 10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = r then f (τ / 10 - 1) else 0)
      = ∑ τ ∈ Finset.Icc 1 (10 * n + 7),
        if τ ≤ t ∧ 10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = r then f (τ / 10 - 1) else 0 := by
          rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right ht)]
          · apply Finset.sum_congr rfl; intro τ hτ
            have hτ' := (Finset.mem_Icc.mp hτ).2
            simp [hτ']
          · intro τ _ hnt
            simp only [Finset.mem_Icc] at hnt
            have : ¬ (τ ≤ t ∧ 10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = r) := by
              intro h; exact hnt ⟨by omega, h.1⟩
            simp [this]
    _ = ∑ τ ∈ (Finset.range n).map emb,
        if τ ≤ t ∧ 10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = r then f (τ / 10 - 1) else 0 := by
          symm
          apply Finset.sum_subset hsub
          intro τ _ hnm
          simp only [ite_eq_right_iff]; intro h
          exfalso; apply hnm
          exact Finset.mem_map.mpr ⟨τ / 10 - 1, Finset.mem_range.mpr (by omega),
            by rw [hemb]; omega⟩
    _ = ∑ i ∈ Finset.range n, if 10 * (i + 1) + r ≤ t then f i else 0 := by
          rw [Finset.sum_map]
          apply Finset.sum_congr rfl; intro i hi
          have hi' := Finset.mem_range.mp hi
          have h1 : 10 ≤ 10 * (i + 1) + r := by omega
          have h2 : 10 * (i + 1) + r ≤ 10 * n + 7 := by omega
          have h3 : (10 * (i + 1) + r) % 10 = r := by omega
          have h4 : (10 * (i + 1) + r) / 10 - 1 = i := by omega
          rw [hemb, h4]; simp [h1, h2, h3]

lemma sum_Icc_ite_eq (T s : ℕ) (hs1 : 1 ≤ s) (hsT : s ≤ T) (a : ℚ) :
    (∑ τ ∈ Finset.Icc 1 T, if τ = s then a else 0) = a := by
  rw [Finset.sum_eq_single s (fun τ _ hne => by simp [hne])
    (fun h => absurd (Finset.mem_Icc.mpr ⟨hs1, hsT⟩) h)]
  simp

lemma maskedSum_eq_finset_sum (ds : List ℕ) (m : List Bool) (hml : m.length = ds.length)
    (b : Bool) :
    (maskedSum ds m b : ℚ) = ∑ i ∈ Finset.range ds.length,
      if m.getD i false = b then (ds.getD i 0 : ℚ) else 0 := by
  induction ds generalizing m with
  | nil =>
    cases m <;> simp [maskedSum] at hml ⊢
  | cons a as ih =>
    cases m with
    | nil => simp at hml
    | cons c cs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hml
      have hih := ih cs hml
      rw [List.length_cons, Finset.sum_range_succ']
      have hshift : ∀ k, (c :: cs).getD (k + 1) false = cs.getD k false := fun _ => rfl
      have hshift2 : ∀ k, (a :: as).getD (k + 1) 0 = as.getD k 0 := fun _ => rfl
      simp only [hshift, hshift2]
      rw [← hih]
      simp only [maskedSum, List.getD_cons_zero]
      by_cases hcb : c = b
      · subst hcb; simp; ring
      · simp [hcb]

lemma count_true_eq_finset_sum (m : List Bool) (b : Bool) :
    (m.count b : ℚ) = ∑ i ∈ Finset.range m.length, if m.getD i false = b then (1 : ℚ) else 0 := by
  induction m with
  | nil => simp
  | cons c cs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    have hshift : ∀ k, (c :: cs).getD (k + 1) false = cs.getD k false := fun _ => rfl
    simp only [hshift, ← ih, List.getD_cons_zero, List.count_cons]
    by_cases hcb : c = b
    · subst hcb; simp
    · simp [hcb, beq_false_of_ne hcb]

/-- Target net-flow formula at vertex `v` and time `t` under `thm2Pay`. -/
@[expose] def thm2NetFormula (ds' : List ℕ) (m : List Bool) (v t : ℕ) : ℚ :=
  let T := 10 * ds'.length + 7
  let K := ds'.sum
  if v = 0 then
    -(if 10 ≤ t ∧ t ≤ T ∧
        ((t % 10 = 0 ∧ m.getD (t / 10 - 1) false = true) ∨
         (t % 10 = 5 ∧ m.getD (t / 10 - 1) false = false))
      then (2 * ds'.getD (t / 10 - 1) 0 : ℚ) else 0)
  else if v = 1 then
    if 10 ≤ t ∧ t ≤ T ∧
        ((t % 10 = 0 ∧ m.getD (t / 10 - 1) false = true) ∨
         (t % 10 = 5 ∧ m.getD (t / 10 - 1) false = false))
      then (1 : ℚ) else 0
  else if v = 8 then
    if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 0 ∧ m.getD (t / 10 - 1) false = true then
      (2 * ds'.getD (t / 10 - 1) 0 : ℚ) - 1
    else if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 1 ∧ m.getD (t / 10 - 1) false = true then 1
    else if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 2 ∧ m.getD (t / 10 - 1) false = true then
      -(2 * ds'.getD (t / 10 - 1) 0 : ℚ)
    else 0
  else if v = 13 then
    if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 1 ∧ m.getD (t / 10 - 1) false = true then (-1 : ℚ) else 0
  else if v = 17 then
    (if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 2 ∧ m.getD (t / 10 - 1) false = true then
      (2 * ds'.getD (t / 10 - 1) 0 : ℚ) else 0) - (if t = T then (K : ℚ) else 0)
  else if v = 21 then
    if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 5 ∧ m.getD (t / 10 - 1) false = false then
      (2 * ds'.getD (t / 10 - 1) 0 : ℚ) - 1
    else if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 6 ∧ m.getD (t / 10 - 1) false = false then 1
    else if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 7 ∧ m.getD (t / 10 - 1) false = false then
      -(2 * ds'.getD (t / 10 - 1) 0 : ℚ)
    else 0
  else if v = 26 then
    if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 6 ∧ m.getD (t / 10 - 1) false = false then (-1 : ℚ) else 0
  else if v = 30 then
    (if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 7 ∧ m.getD (t / 10 - 1) false = false then
      (2 * ds'.getD (t / 10 - 1) 0 : ℚ) else 0) - (if t = T then (K : ℚ) else 0)
  else if v = 31 then
    if t = T then (2 * K : ℚ) else 0
  else 0

private lemma thm2PPFPRedCore_debts_eq (ds' : List ℕ) :
    let n := ds'.length
    let K := ds'.sum
    let M := 6 * K + 2 * n + 1
    let T := 10 * n + 7
    (thm2PPFPRedCore ds').1.debts =
      ([⟨2, 1, M, 1, 1⟩, ⟨4, 2, M, 1, 1⟩, ⟨4, 5, M, 1, 1⟩, ⟨4, 18, M, 1, 1⟩] : List Debt) ++
      ((List.range n).flatMap fun i =>
        let A := 2 * ds'.getD i 0
        let tA := 10 * (i + 1)
        let tB := 10 * (i + 1) + 5
        [⟨0, 2, A, tA, tB⟩, ⟨2, 3, A, tA, tA⟩, ⟨2, 3, A, tB, tB⟩,
         ⟨3, 4, A, tA, tA⟩, ⟨3, 4, A, tB, tB⟩]) ++
      thm2BranchDebts ds' 5 0 K M T ++ thm2BranchDebts ds' 18 5 K M T := rfl

private lemma neg_ite_Q (P : Prop) [Decidable P] (a b : ℚ) :
    -(if P then a else b) = if P then -a else -b := by split_ifs <;> rfl

private lemma thm2Pay_net_block (ds' : List ℕ) (m : List Bool) (v : ℕ)
    (t : ℕ) (htT : t ≤ 10 * ds'.length + 7)
    (hv_cases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7) :
    (((thm2PPFPRedCore ds').1.debts).map fun d =>
      ((if d.creditor = v then (thm2Pay ds' m d t : ℚ) else 0) -
       (if d.debtor = v then (thm2Pay ds' m d t : ℚ) else 0))).sum =
      thm2NetFormula ds' m v t := by
  rw [thm2PPFPRedCore_debts_eq ds']
  simp only [thm2BranchDebts_eq, List.map_append, List.sum_append, list_sum_flatMap_Q,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, thm2NetFormula]
  have hdiv0 : ∀ i, (10 * (i + 1)) / 10 - 1 = i := fun _ => by omega
  have hslot0' : ∀ f : ℕ → ℚ,
      ((List.range ds'.length).map fun i => if t = 10 * (i + 1) then f i else 0).sum =
        if 10 ≤ t ∧ t ≤ 10 * ds'.length + 7 ∧ t % 10 = 0 then f (t / 10 - 1) else 0 := fun f => by
    simpa [Nat.add_zero] using list_sum_range_eq_slot ds'.length 0 t (by omega) f
  have hslot0 := list_sum_range_eq_slot ds'.length 0 t (by omega)
  have hslot5 := list_sum_range_eq_slot ds'.length 5 t (by omega)
  have hsplit05 : ∀ (i : ℕ) (x : ℚ),
      (if m.getD i false = true then (if t = 10 * (i + 1) then x else 0)
        else (if t = 10 * (i + 1) + 5 then x else 0)) =
      (if t = 10 * (i + 1) then (if m.getD i false = true then x else 0) else 0) +
      (if t = 10 * (i + 1) + 5 then (if m.getD i false = false then x else 0) else 0) :=
    fun i x => by
      cases m.getD i false <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
        split_ifs <;> simp
  rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [↓reduceIte, Nat.reduceEqDiff, sub_zero, zero_sub, zero_add, add_zero,
       List.map_const', List.sum_replicate, smul_zero, thm2Pay])
  all_goals
    try simp only [hdiv0]
    simp only [Nat.cast_ite, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat]
    try simp only [neg_ite_Q, neg_zero]
    try simp only [hsplit05]
    repeat rw [list_sum_map_add_Q]
    repeat rw [hslot0']
    repeat rw [hslot5]
    by_cases h10 : 10 ≤ t ∧ t ≤ 10 * ds'.length + 7
    · have hmod : t % 10 = 0 ∨ t % 10 = 5 ∨ (t % 10 ≠ 0 ∧ t % 10 ≠ 5) := by omega
      rcases hmod with hm | hm | ⟨h0, h5⟩
      · cases m.getD (t / 10 - 1) false <;> simp [h10.1, h10.2, hm]
      · cases m.getD (t / 10 - 1) false <;> simp [h10.1, h10.2, hm]
      · cases m.getD (t / 10 - 1) false <;> simp [h10.1, h10.2, h0, h5]
    · have htlt : ¬ (10 ≤ t) := fun h => h10 ⟨h, htT⟩
      simp [htlt]

private lemma thm2Pay_net_block2 (ds' : List ℕ) (m : List Bool) (v : ℕ)
    (t : ℕ) (htT : t ≤ 10 * ds'.length + 7)
    (hv_cases : v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15) :
    (((thm2PPFPRedCore ds').1.debts).map fun d =>
      ((if d.creditor = v then (thm2Pay ds' m d t : ℚ) else 0) -
       (if d.debtor = v then (thm2Pay ds' m d t : ℚ) else 0))).sum =
      thm2NetFormula ds' m v t := by
  rw [thm2PPFPRedCore_debts_eq ds']
  simp only [thm2BranchDebts_eq, List.map_append, List.sum_append, list_sum_flatMap_Q,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, thm2NetFormula]
  have hdiv_slot0 : ∀ i, 10 * (i + 1) / 10 - 1 = i := fun _ => by omega
  have hslot0' : ∀ f : ℕ → ℚ,
      ((List.range ds'.length).map fun i => if t = 10 * (i + 1) then f i else 0).sum =
        if 10 ≤ t ∧ t ≤ 10 * ds'.length + 7 ∧ t % 10 = 0 then f (t / 10 - 1) else 0 := fun f => by
    simpa [Nat.add_zero] using list_sum_range_eq_slot ds'.length 0 t (by omega) f
  have hslot1 := list_sum_range_eq_slot ds'.length 1 t (by omega)
  have hslot2 := list_sum_range_eq_slot ds'.length 2 t (by omega)
  have hsplit01 : ∀ (i : ℕ) (x : ℚ),
      (if m.getD i false = true then (if t = 10 * (i + 1) then x else 0)
        else (if t = 10 * (i + 1) + 1 then x else 0)) =
      (if t = 10 * (i + 1) then (if m.getD i false = true then x else 0) else 0) +
      (if t = 10 * (i + 1) + 1 then (if m.getD i false = false then x else 0) else 0) :=
    fun i x => by
      cases m.getD i false <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
        split_ifs <;> simp
  rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [↓reduceIte, Nat.reduceEqDiff, sub_zero, zero_sub, zero_add, add_zero,
       List.map_const', List.sum_replicate, smul_zero, thm2Pay])
  all_goals
    try simp only [hdiv_slot0]
    simp only [Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    simp only [sub_eq_add_neg, neg_ite_Q, neg_zero]
    try simp only [hsplit01]
    repeat rw [list_sum_map_add_Q]
    repeat rw [hslot0']
    repeat rw [hslot1]
    repeat rw [hslot2]
    by_cases h10 : 10 ≤ t ∧ t ≤ 10 * ds'.length + 7
    · have hmod : t % 10 = 0 ∨ t % 10 = 1 ∨ t % 10 = 2 ∨
          (t % 10 ≠ 0 ∧ t % 10 ≠ 1 ∧ t % 10 ≠ 2) := by omega
      rcases hmod with hm | hm | hm | ⟨h0, h1, h2'⟩
      · cases m.getD (t / 10 - 1) false <;> simp [h10.1, h10.2, hm]
      · cases m.getD (t / 10 - 1) false <;> simp [h10.1, h10.2, hm]
      · cases m.getD (t / 10 - 1) false <;> simp [h10.1, h10.2, hm]
      · cases m.getD (t / 10 - 1) false <;> simp [h10.1, h10.2, h0, h1, h2']
    · have htlt : ¬ (10 ≤ t) := fun h => h10 ⟨h, htT⟩
      simp [htlt]

private lemma thm2Pay_net_block3 (ds' : List ℕ) (m : List Bool) (v : ℕ)
    (t : ℕ) (htT : t ≤ 10 * ds'.length + 7)
    (hv_cases : v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 ∨ v = 22 ∨ v = 23) :
    (((thm2PPFPRedCore ds').1.debts).map fun d =>
      ((if d.creditor = v then (thm2Pay ds' m d t : ℚ) else 0) -
       (if d.debtor = v then (thm2Pay ds' m d t : ℚ) else 0))).sum =
      thm2NetFormula ds' m v t := by
  rw [thm2PPFPRedCore_debts_eq ds']
  simp only [thm2BranchDebts_eq, List.map_append, List.sum_append, list_sum_flatMap_Q,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, thm2NetFormula]
  have hdiv_slot5 : ∀ i, (10 * (i + 1) + 5) / 10 - 1 = i := fun _ => by omega
  have hslot2 := list_sum_range_eq_slot ds'.length 2 t (by omega)
  have hslot5 := list_sum_range_eq_slot ds'.length 5 t (by omega)
  have hslot6 := list_sum_range_eq_slot ds'.length 6 t (by omega)
  have hsplit56 : ∀ (i : ℕ) (x : ℚ),
      (if (!m.getD i false) = true then (if t = 10 * (i + 1) + 5 then x else 0)
        else (if t = 10 * (i + 1) + 5 + 1 then x else 0)) =
      (if t = 10 * (i + 1) + 5 then (if m.getD i false = false then x else 0) else 0) +
      (if t = 10 * (i + 1) + 6 then (if m.getD i false = true then x else 0) else 0) :=
    fun i x => by
      have ha : 10 * (i + 1) + 5 + 1 = 10 * (i + 1) + 6 := by omega
      rw [ha]
      cases m.getD i false <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte] <;> split_ifs <;> simp
  have ha6 : ∀ i, 10 * (i + 1) + 5 + 1 = 10 * (i + 1) + 6 := fun _ => by omega
  rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [↓reduceIte, Nat.reduceEqDiff, sub_zero, zero_sub, zero_add, add_zero,
       List.map_const', List.sum_replicate, smul_zero, thm2Pay])
  all_goals
    try simp only [hdiv_slot5]
    simp only [Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    simp only [sub_eq_add_neg, neg_ite_Q, neg_zero]
    try simp only [hsplit56]
    try simp only [ha6]
    repeat rw [list_sum_map_add_Q]
    repeat rw [hslot2]
    repeat rw [hslot5]
    repeat rw [hslot6]
    by_cases h10 : 10 ≤ t ∧ t ≤ 10 * ds'.length + 7
    · have hmod : t % 10 = 2 ∨ t % 10 = 5 ∨ t % 10 = 6 ∨ t % 10 = 7 ∨
          (t % 10 ≠ 2 ∧ t % 10 ≠ 5 ∧ t % 10 ≠ 6 ∧ t % 10 ≠ 7) := by omega
      rcases hmod with hm | hm | hm | hm | ⟨h2', h5, h6, h7⟩
      · cases m.getD (t / 10 - 1) false <;> simp [h10.1, h10.2, hm]
      · cases m.getD (t / 10 - 1) false <;> simp [h10.1, h10.2, hm]
      · cases m.getD (t / 10 - 1) false <;> simp [h10.1, h10.2, hm]
      · cases m.getD (t / 10 - 1) false <;> simp [h10.1, h10.2, hm]
      · cases m.getD (t / 10 - 1) false <;> simp [h10.1, h10.2, h2', h5, h6, h7]
    · have htlt : ¬ (10 ≤ t) := fun h => h10 ⟨h, htT⟩
      simp [htlt]

private lemma thm2Pay_net_block4 (ds' : List ℕ) (m : List Bool) (v : ℕ)
    (t : ℕ) (htT : t ≤ 10 * ds'.length + 7)
    (hv_cases : v = 24 ∨ v = 25 ∨ v = 26 ∨ v = 27 ∨ v = 28 ∨ v = 29 ∨ v = 30 ∨ v = 31) :
    (((thm2PPFPRedCore ds').1.debts).map fun d =>
      ((if d.creditor = v then (thm2Pay ds' m d t : ℚ) else 0) -
       (if d.debtor = v then (thm2Pay ds' m d t : ℚ) else 0))).sum =
      thm2NetFormula ds' m v t := by
  rw [thm2PPFPRedCore_debts_eq ds']
  simp only [thm2BranchDebts_eq, List.map_append, List.sum_append, list_sum_flatMap_Q,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, thm2NetFormula]
  have hslot6 := list_sum_range_eq_slot ds'.length 6 t (by omega)
  have hslot7 := list_sum_range_eq_slot ds'.length 7 t (by omega)
  have ha6 : ∀ i, 10 * (i + 1) + 5 + 1 = 10 * (i + 1) + 6 := fun _ => by omega
  have ha7 : ∀ i, 10 * (i + 1) + 5 + 2 = 10 * (i + 1) + 7 := fun _ => by omega
  have hdup : ∀ (P : Prop) [Decidable P] (x : ℚ),
      (if P then x else (0 : ℚ)) + (if P then x else 0) = if P then 2 * x else 0 :=
    fun P _ x => by split_ifs <;> ring
  rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [↓reduceIte, Nat.reduceEqDiff, sub_zero, zero_sub, zero_add, add_zero,
       List.map_const', List.sum_replicate, smul_zero, thm2Pay])
  all_goals
    simp only [Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    try simp only [sub_eq_add_neg, neg_ite_Q, neg_zero]
    try simp only [ha6, ha7]
    repeat rw [list_sum_map_add_Q]
    repeat rw [hslot6]
    repeat rw [hslot7]
    by_cases h10 : 10 ≤ t ∧ t ≤ 10 * ds'.length + 7
    · have hmod : t % 10 = 6 ∨ t % 10 = 7 ∨ (t % 10 ≠ 6 ∧ t % 10 ≠ 7) := by omega
      rcases hmod with hm | hm | ⟨h6, h7⟩
      · cases m.getD (t / 10 - 1) false <;> simp [h10.1, h10.2, hm, hdup]
      · cases m.getD (t / 10 - 1) false <;> simp [h10.1, h10.2, hm, hdup]
      · cases m.getD (t / 10 - 1) false <;> simp [h6, h7, hdup]
    · have htlt : ¬ (10 ≤ t) := fun h => h10 ⟨h, htT⟩
      simp [htlt, hdup]

/-- Exact net-flow identity across all 32 vertices of `thm2Digraph` for the Claim 4 schedule. -/
lemma thm2Pay_net (ds' : List ℕ) (m : List Bool) (v : ℕ) (hv : v < 32)
    (t : ℕ) (htT : t ≤ 10 * ds'.length + 7) :
    (((thm2PPFPRedCore ds').1.debts).map fun d =>
      ((if d.creditor = v then (thm2Pay ds' m d t : ℚ) else 0) -
       (if d.debtor = v then (thm2Pay ds' m d t : ℚ) else 0))).sum =
      thm2NetFormula ds' m v t := by
  by_cases h1 : v < 8
  · exact thm2Pay_net_block ds' m v t htT (by omega)
  · by_cases h2 : v < 16
    · exact thm2Pay_net_block2 ds' m v t htT (by omega)
    · by_cases h3 : v < 24
      · exact thm2Pay_net_block3 ds' m v t htT (by omega)
      · exact thm2Pay_net_block4 ds' m v t htT (by omega)

theorem thm2PPFPRed_isWellFormed (ds : List ℕ) : (thm2PPFPRed ds).1.IsWellFormed := by
  obtain ⟨h2, hev, _, hpos⟩ := normalizeECP_valid ds
  set ds' := normalizeECP ds
  have hKpos : 1 ≤ ds'.sum := by
    have hmem0 : ds'.getD 0 0 ∈ ds' := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have ha := hpos _ hmem0
    have hle := List.le_sum_of_mem hmem0
    omega
  have hbranch_wf : ∀ (base off : ℕ), (base = 5 ∧ off = 0) ∨ (base = 18 ∧ off = 5) →
      ∀ d ∈ thm2BranchDebts ds' base off ds'.sum (6 * ds'.sum + 2 * ds'.length + 1)
          (10 * ds'.length + 7),
        d.debtor < 32 ∧ d.creditor < 32 ∧ 1 ≤ d.amount ∧ 1 ≤ d.start ∧ d.start ≤ d.deadline := by
    intro base off hbo d hd
    simp only [thm2BranchDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at hd
    rcases hd with (hr | ⟨i, hi, hi_mem⟩) | (rfl | rfl)
    · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only <;>
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · have ha1 : 1 ≤ ds'.getD i 0 := by
        rw [List.getD_eq_getElem _ _ hi]; exact hpos _ (List.getElem_mem hi)
      rcases hi_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only <;>
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only <;>
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only <;>
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨by simp [thm2PPFPRed_eq, thm2PPFPRedCore_eq], ?_⟩
  intro d hd
  simp only [thm2PPFPRed_eq, thm2PPFPRedCore_eq, List.mem_append] at hd
  change d.debtor < 32 ∧ d.creditor < 32 ∧ 1 ≤ d.amount ∧ 1 ≤ d.start ∧ d.start ≤ d.deadline
  rcases hd with ((htr | hti) | hbA) | hbB
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
    rcases htr with rfl | rfl | rfl | rfl <;> dsimp only <;>
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · simp only [List.mem_flatMap, List.mem_range] at hti
    rcases hti with ⟨i, hi, hi_mem⟩
    have hlen_eq : (normalizeECP ds).length = ds'.length := rfl
    have ha1 : 1 ≤ (normalizeECP ds).getD i 0 := by
      change 1 ≤ ds'.getD i 0
      rw [List.getD_eq_getElem _ _ hi]; exact hpos _ (List.getElem_mem hi)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_mem
    rcases hi_mem with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · exact hbranch_wf 5 0 (Or.inl ⟨rfl, rfl⟩) d hbA
  · exact hbranch_wf 18 5 (Or.inr ⟨rfl, rfl⟩) d hbB

theorem thm2PPFPRed_restriction (ds : List ℕ) : Thm2Restriction (thm2PPFPRed ds) := by
  refine ⟨rfl, fun d hd => ?_, fun e he => ?_, rfl⟩
  · have hbranch_arc : ∀ (base off K M T : ℕ), base = 5 ∨ base = 18 →
        ∀ d ∈ thm2BranchDebts (normalizeECP ds) base off K M T,
          (d.debtor, d.creditor) ∈ thm2Digraph := by
      intro base off K M T hbase d hd
      simp only [thm2BranchDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_range] at hd
      rcases hd with (hr | ⟨_, _, hi_mem⟩) | (rfl | rfl)
      · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hbase with rfl | rfl <;> dsimp only <;> decide
      · rcases hi_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hbase with rfl | rfl <;> dsimp only <;> decide
      · rcases hbase with rfl | rfl <;> dsimp only <;> decide
      · rcases hbase with rfl | rfl <;> dsimp only <;> decide
    simp only [thm2PPFPRed_eq, thm2PPFPRedCore_eq, List.mem_append] at hd
    rcases hd with ((htr | hti) | hbA) | hbB
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
      rcases htr with rfl | rfl | rfl | rfl <;> dsimp only <;> decide
    · simp only [List.mem_flatMap, List.mem_range] at hti
      rcases hti with ⟨_, _, hi_mem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_mem
      rcases hi_mem with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide
    · exact hbranch_arc 5 0 _ _ _ (Or.inl rfl) d hbA
    · exact hbranch_arc 18 5 _ _ _ (Or.inr rfl) d hbB
  · have h0_mem : 0 ∈ List.range (normalizeECP ds).length :=
      List.mem_range.mpr (by have := (normalizeECP_valid ds).1; omega)
    let A0 := 2 * (normalizeECP ds).getD 0 0
    have hbranch_cov : ∀ (base off K M T : ℕ),
        ∀ e ∈ thm2BranchArcs base,
          ∃ d ∈ thm2BranchDebts (normalizeECP ds) base off K M T,
            (d.debtor, d.creditor) = e := by
      intro base off K M T e he
      let t0 := 10 + off
      have hitem : ∀ d ∈
          ([⟨base, base + 1, A0, t0, t0⟩, ⟨base + 1, base + 2, A0, t0, t0⟩,
            ⟨base + 3, base + 4, 1, t0, t0⟩, ⟨base + 4, base + 5, 1, t0 + 1, t0 + 1⟩,
            ⟨base + 5, base + 6, 1, t0 + 1, t0 + 1⟩, ⟨base + 6, base + 7, 1, t0 + 1, t0 + 1⟩,
            ⟨base + 8, base + 3, 1, t0 + 1, t0 + 1⟩, ⟨base + 9, base + 10, A0, t0 + 2, t0 + 2⟩,
            ⟨base + 10, base + 11, A0, t0 + 2, t0 + 2⟩] : List Debt),
          d ∈ thm2BranchDebts (normalizeECP ds) base off K M T := by
        intro d hd
        rw [thm2BranchDebts_eq]
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
          (List.mem_flatMap.mpr ⟨0, h0_mem, hd⟩))))
      rw [thm2BranchArcs_eq] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨base, 1, M, 1, 1⟩, by rw [thm2BranchDebts_eq]; simp, rfl⟩
      · exact ⟨⟨base, base + 1, A0, t0, t0⟩, hitem _ (by simp), rfl⟩
      · exact ⟨⟨base + 1, base + 2, A0, t0, t0⟩, hitem _ (by simp), rfl⟩
      · exact ⟨⟨base + 2, base, M, 1, 1⟩, by rw [thm2BranchDebts_eq]; simp, rfl⟩
      · exact ⟨⟨base + 2, base + 3, M, 1, 1⟩, by rw [thm2BranchDebts_eq]; simp, rfl⟩
      · exact ⟨⟨base + 3, base + 4, 1, t0, t0⟩, hitem _ (by simp), rfl⟩
      · exact ⟨⟨base + 4, 1, M, 1, 1⟩, by rw [thm2BranchDebts_eq]; simp, rfl⟩
      · exact ⟨⟨base + 4, base + 5, 1, t0 + 1, t0 + 1⟩, hitem _ (by simp), rfl⟩
      · exact ⟨⟨base + 5, base + 6, 1, t0 + 1, t0 + 1⟩, hitem _ (by simp), rfl⟩
      · exact ⟨⟨base + 6, base + 7, 1, t0 + 1, t0 + 1⟩, hitem _ (by simp), rfl⟩
      · exact ⟨⟨base + 7, base + 4, M, 1, 1⟩, by rw [thm2BranchDebts_eq]; simp, rfl⟩
      · exact ⟨⟨base + 7, base + 8, M, 1, 1⟩, by rw [thm2BranchDebts_eq]; simp, rfl⟩
      · exact ⟨⟨base + 8, base + 3, 1, t0 + 1, t0 + 1⟩, hitem _ (by simp), rfl⟩
      · exact ⟨⟨base + 3, base + 9, K, 1, T⟩, by rw [thm2BranchDebts_eq]; simp, rfl⟩
      · exact ⟨⟨base + 9, 1, M, 1, 1⟩, by rw [thm2BranchDebts_eq]; simp, rfl⟩
      · exact ⟨⟨base + 9, base + 10, A0, t0 + 2, t0 + 2⟩, hitem _ (by simp), rfl⟩
      · exact ⟨⟨base + 10, base + 11, A0, t0 + 2, t0 + 2⟩, hitem _ (by simp), rfl⟩
      · exact ⟨⟨base + 11, base + 9, M, 1, 1⟩, by rw [thm2BranchDebts_eq]; simp, rfl⟩
      · exact ⟨⟨base + 11, base + 12, M, 1, 1⟩, by rw [thm2BranchDebts_eq]; simp, rfl⟩
      · exact ⟨⟨base + 12, 31, K, T, T⟩, by rw [thm2BranchDebts_eq]; simp, rfl⟩
    let ds' := normalizeECP ds
    let K := ds'.sum
    let M := 6 * K + 2 * ds'.length + 1
    let T := 10 * ds'.length + 7
    have htopItem : ∀ d ∈
        ([⟨0, 2, A0, 10, 15⟩, ⟨2, 3, A0, 10, 10⟩, ⟨2, 3, A0, 15, 15⟩,
          ⟨3, 4, A0, 10, 10⟩, ⟨3, 4, A0, 15, 15⟩] : List Debt),
        d ∈ (thm2PPFPRed ds).1.debts := by
      intro d hd
      rw [thm2PPFPRed_eq, thm2PPFPRedCore_eq]
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr (List.mem_flatMap.mpr ⟨0, h0_mem, hd⟩))))))
    rw [thm2Digraph_eq] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | he5) | he18
    · exact ⟨⟨0, 2, A0, 10, 15⟩, htopItem _ (by simp), rfl⟩
    · exact ⟨⟨2, 1, M, 1, 1⟩,
        by dsimp only [M, K, ds']; rw [thm2PPFPRed_eq, thm2PPFPRedCore_eq]; simp, rfl⟩
    · exact ⟨⟨2, 3, A0, 10, 10⟩, htopItem _ (by simp), rfl⟩
    · exact ⟨⟨3, 4, A0, 10, 10⟩, htopItem _ (by simp), rfl⟩
    · exact ⟨⟨4, 2, M, 1, 1⟩,
        by dsimp only [M, K, ds']; rw [thm2PPFPRed_eq, thm2PPFPRedCore_eq]; simp, rfl⟩
    · exact ⟨⟨4, 5, M, 1, 1⟩,
        by dsimp only [M, K, ds']; rw [thm2PPFPRed_eq, thm2PPFPRedCore_eq]; simp, rfl⟩
    · exact ⟨⟨4, 18, M, 1, 1⟩,
        by dsimp only [M, K, ds']; rw [thm2PPFPRed_eq, thm2PPFPRedCore_eq]; simp, rfl⟩
    · obtain ⟨d, hd, hde⟩ := hbranch_cov 5 0 K M T _ he5
      have hd' : d ∈ (thm2PPFPRed ds).1.debts := by
        rw [thm2PPFPRed_eq, thm2PPFPRedCore_eq]
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hd)))
      exact ⟨d, hd', hde⟩
    · obtain ⟨d, hd, hde⟩ := hbranch_cov 18 5 K M T _ he18
      have hd' : d ∈ (thm2PPFPRed ds).1.debts := by
        rw [thm2PPFPRed_eq, thm2PPFPRedCore_eq]
        exact List.mem_append.mpr (Or.inr hd)
      exact ⟨d, hd', hde⟩

end Papers.arxiv_2403_02198
