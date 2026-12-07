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


public import Papers.arxiv_2403_02198.RestrictionRecognizers

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Theorem 1 Reduction Definition and Structural Properties

Defines the polynomial-time reduction `thm1Reduction` for Theorem 1 (`thm:bankmin`) and proves
well-formedness, Theorem 1 structural restrictions, and the literal outgoing-sum identity.
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime


/-- Literal node index in Theorem 1's `3n + 3m`-node DAG. -/
@[expose] def thm1LitNode (n v : ℕ) (b : Bool) : ℕ :=
  n + 2 * v + if b then 0 else 1

/-- Core reduction from a valid `CNF3Reg` formula `Φ` to an IDM instance + target `2n`. -/
@[expose] def thm1RedCore (Φ : CNF3Reg) : IDMInstance × ℕ :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  let srcDebts : List Debt :=
    (List.range n).flatMap fun i =>
      [⟨i, thm1LitNode n i true, 3, 1, 1⟩, ⟨i, thm1LitNode n i false, 3, 1, 1⟩]
  let litDebts : List Debt :=
    (List.range m).flatMap fun j =>
      (Φ.clauses.getD j []).map fun l =>
        let cnt := (Φ.clauses.flatten.filter fun x => x == l).length
        let prev := ((Φ.clauses.take j).flatten.filter fun x => x == l).length
        let amt := if cnt = 1 then 3 else if prev = 0 then 2 else 1
        ⟨thm1LitNode n l.1 l.2, 3 * n + j, amt, 1, 1⟩
  let clauseDebts : List Debt :=
    (List.range m).flatMap fun j =>
      [⟨3 * n + j, 3 * n + m + j, 1, 1, 1⟩, ⟨3 * n + m + j, 3 * n + 2 * m + j, 1, 1, 1⟩]
  (⟨3 * n + 3 * m, srcDebts ++ litDebts ++ clauseDebts,
    List.replicate n 3 ++ List.replicate (2 * n + 3 * m) 0⟩, 2 * n)

/-- Total reduction `CNF3Reg → IDMInstance × ℕ` (normalizing invalid formulas first). -/
@[expose] def thm1Reduction (Φ : CNF3Reg) : IDMInstance × ℕ :=
  thm1RedCore (normalizeCNF3Reg Φ)

theorem thm1LitNode_eq (n v : ℕ) (b : Bool) :
    thm1LitNode n v b = n + 2 * v + if b then 0 else 1 := rfl

theorem thm1RedCore_eq (Φ : CNF3Reg) :
    thm1RedCore Φ =
      let n := Φ.numVars; let m := Φ.clauses.length
      (⟨3 * n + 3 * m,
        ((List.range n).flatMap fun i =>
          [⟨i, thm1LitNode n i true, 3, 1, 1⟩, ⟨i, thm1LitNode n i false, 3, 1, 1⟩]) ++
        ((List.range m).flatMap fun j =>
          (Φ.clauses.getD j []).map fun l =>
            let cnt := (Φ.clauses.flatten.filter fun x => x == l).length
            let prev := ((Φ.clauses.take j).flatten.filter fun x => x == l).length
            let amt := if cnt = 1 then 3 else if prev = 0 then 2 else 1
            ⟨thm1LitNode n l.1 l.2, 3 * n + j, amt, 1, 1⟩) ++
        ((List.range m).flatMap fun j =>
          [⟨3 * n + j, 3 * n + m + j, 1, 1, 1⟩, ⟨3 * n + m + j, 3 * n + 2 * m + j, 1, 1, 1⟩]),
        List.replicate n 3 ++ List.replicate (2 * n + 3 * m) 0⟩, 2 * n) := rfl

theorem thm1Reduction_eq (Φ : CNF3Reg) :
    thm1Reduction Φ = thm1RedCore (normalizeCNF3Reg Φ) := rfl

private lemma litCount_in_valid {Φ : CNF3Reg} (hΦ : Φ.IsValid) {v : ℕ} (hv : v < Φ.numVars)
    (b : Bool) :
    (Φ.clauses.flatten.filter fun x => x == (v, b)).length = 1 ∨
      (Φ.clauses.flatten.filter fun x => x == (v, b)).length = 2 := by
  have h := hΦ.2.2.2 v hv
  dsimp only [CNF3Reg.posCount_eq, CNF3Reg.negCount_eq] at h
  cases b <;> omega

private lemma clause_filter_lit_le_one {Φ : CNF3Reg} (hΦ : Φ.IsValid) {c : Clause ℕ}
    (hc : c ∈ Φ.clauses) (l : Literal ℕ) :
    (c.filter fun x => x == l).length ≤ 1 := by
  have hnd : (c.map Prod.fst).Nodup := (hΦ.2.2.1 c hc).2.1
  have hsub : (c.filter fun x => x == l).length ≤ (c.filter fun x => decide (x.1 =
    l.1)).length := by
    clear hnd hc
    induction c with
    | nil => simp
    | cons a as ih =>
      simp only [List.filter_cons]
      by_cases h1 : (a == l) = true
      · have h2 : a.1 = l.1 := by
          have : a = l := beq_iff_eq.mp h1
          rw [this]
        simp only [h1, h2, decide_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : a.1 = l.1 <;> simp only [h2, decide_true, decide_false, ↓reduceIte,
          Bool.false_eq_true, List.length_cons] <;> omega
  have hvar : (c.filter fun x => decide (x.1 = l.1)).length = (c.map Prod.fst).count l.1 := by
    clear hnd hsub hc
    induction c with
    | nil => simp
    | cons a as ih =>
      simp only [List.filter_cons, List.map_cons, List.count_cons]
      by_cases h : a.1 = l.1
      · simp [h, ih]
      · simp [h, ih]
  have hcnt : (c.map Prod.fst).count l.1 ≤ 1 := List.nodup_iff_count_le_one.mp hnd l.1
  omega

private lemma clause_filter_lit_eq_one_of_mem {Φ : CNF3Reg} (hΦ : Φ.IsValid) {c : Clause ℕ}
    (hc : c ∈ Φ.clauses) {l : Literal ℕ} (hl : l ∈ c) :
    (c.filter fun x => x == l).length = 1 := by
  have hle := clause_filter_lit_le_one hΦ hc l
  have hge : 1 ≤ (c.filter fun x => x == l).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hl, by simp⟩)
  omega

theorem thm1RedCore_isWellFormed {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    (thm1RedCore Φ).1.IsWellFormed := by
  refine ⟨by simp [thm1RedCore]; omega, ?_⟩
  intro d hd
  simp only [thm1RedCore, List.mem_append] at hd
  rcases hd with (hs | hl) | hc
  · simp only [List.mem_flatMap, List.mem_range] at hs
    rcases hs with ⟨i, hi, hdi⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdi
    rcases hdi with rfl | rfl <;>
      refine ⟨by dsimp [thm1RedCore]; omega, by simp [thm1RedCore, thm1LitNode]; omega,
        by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
    rcases hl with ⟨j, hj, l, hlj, rfl⟩
    rw [List.getD_eq_getElem _ _ hj] at hlj
    have hv : l.1 < Φ.numVars := (hΦ.2.2.1 _ (List.getElem_mem hj)).2.2 l hlj
    refine ⟨?_, by dsimp [thm1RedCore]; omega, ?_, by dsimp; omega, by dsimp; omega⟩
    · dsimp [thm1RedCore, thm1LitNode]; cases l.2 <;> simp <;> omega
    · dsimp; split_ifs <;> omega
  · simp only [List.mem_flatMap, List.mem_range] at hc
    rcases hc with ⟨j, hj, hdj⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdj
    rcases hdj with rfl | rfl <;>
      refine ⟨by dsimp [thm1RedCore]; omega, by dsimp [thm1RedCore]; omega,
        by dsimp; omega, by dsimp; omega, by dsimp; omega⟩

theorem thm1RedCore_restriction {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    BankruptcyMinDAGRestriction (thm1RedCore Φ).1 := by
  have hwf := thm1RedCore_isWellFormed hΦ
  set I := (thm1RedCore Φ).1
  set n := Φ.numVars
  set m := Φ.clauses.length
  have hn1 : 1 ≤ n := hΦ.2.1
  have hm1 : 1 ≤ m := List.length_pos_of_ne_nil hΦ.1
  -- 1. Lifetime = 1
  have hlife : I.lifetime = 1 := by
    rw [lifetime_eq_one_iff hwf]
    refine ⟨?_, ?_⟩
    · intro hempty
      have hmem : (⟨0, thm1LitNode n 0 true, 3, 1, 1⟩ : Debt) ∈ I.debts := by
        simp only [I, thm1RedCore, List.mem_append]
        left; left
        exact List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega), List.mem_cons_self⟩
      rw [hempty] at hmem; cases hmem
    · intro d hd
      simp only [I, thm1RedCore, List.mem_append] at hd
      rcases hd with (hs | hl) | hc
      · simp only [List.mem_flatMap, List.mem_range] at hs
        rcases hs with ⟨_, _, hdi⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hdi
        rcases hdi with rfl | rfl <;> rfl
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
        rcases hl with ⟨_, _, _, _, rfl⟩; rfl
      · simp only [List.mem_flatMap, List.mem_range] at hc
        rcases hc with ⟨_, _, hdj⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hdj
        rcases hdj with rfl | rfl <;> rfl
  -- 2. DAG with max path length ≤ 4
  have hdag : I.IsDAGWithMaxPathLen 4 := by
    let rank (v : ℕ) : ℕ :=
      if v < n then 0
      else if v < 3 * n then 1
      else if v < 3 * n + m then 2
      else if v < 3 * n + 2 * m then 3
      else 4
    refine ⟨rank, fun v _ => by dsimp only [rank]; split_ifs <;> omega, ?_⟩
    intro d hd
    simp only [I, thm1RedCore, List.mem_append] at hd
    rcases hd with (hs | hl) | hc
    · simp only [List.mem_flatMap, List.mem_range] at hs
      rcases hs with ⟨i, hi, hdi⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdi
      rcases hdi with rfl | rfl <;>
        simp only [rank, thm1LitNode] <;> split_ifs <;> omega
    · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
      rcases hl with ⟨j, hj, l, hlj, rfl⟩
      rw [List.getD_eq_getElem _ _ hj] at hlj
      have hv : l.1 < n := (hΦ.2.2.1 _ (List.getElem_mem hj)).2.2 l hlj
      simp only [rank, thm1LitNode]
      cases l.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> split_ifs <;> omega
    · simp only [List.mem_flatMap, List.mem_range] at hc
      rcases hc with ⟨j, hj, hdj⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdj
      rcases hdj with rfl | rfl <;> simp only [rank] <;> split_ifs <;> omega
  have hdag3 : ¬ I.IsDAGWithMaxPathLen 3 := by
    rintro ⟨rank, hrle, hrlt⟩
    have hc0ne : Φ.clauses.getD 0 [] ≠ [] := by
      rw [List.getD_eq_getElem _ _ hm1]
      rcases (hΦ.2.2.1 _ (List.getElem_mem hm1)).1 with hlen | hlen <;> intro he <;>
        simp [he] at hlen
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hc0ne
    have hl' : l ∈ Φ.clauses[0] := by
      rwa [List.getD_eq_getElem _ _ hm1] at hl
    have hl_lt : l.1 < n := (hΦ.2.2.1 _ (List.getElem_mem hm1)).2.2 l hl'
    have hd1 : (⟨l.1, thm1LitNode n l.1 l.2, 3, 1, 1⟩ : Debt) ∈ I.debts := by
      simp only [I, thm1RedCore, List.mem_append]; left; left
      refine List.mem_flatMap.mpr ⟨l.1, List.mem_range.mpr hl_lt, ?_⟩
      cases hl2 : l.2 <;> simp [n]
    have hd2 : (⟨thm1LitNode n l.1 l.2, 3 * n + 0,
        if (Φ.clauses.flatten.filter fun x => x == l).length = 1 then 3
        else if ((Φ.clauses.take 0).flatten.filter fun x => x == l).length = 0 then 2 else 1,
        1, 1⟩ : Debt) ∈ I.debts := by
      simp only [I, thm1RedCore, List.mem_append]; left; right
      exact List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hm1, List.mem_map.mpr ⟨l, hl, rfl⟩⟩
    have hd3 : (⟨3 * n + 0, 3 * n + m + 0, 1, 1, 1⟩ : Debt) ∈ I.debts := by
      simp only [I, thm1RedCore, List.mem_append]; right
      exact List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hm1, List.mem_cons_self⟩
    have hd4 : (⟨3 * n + m + 0, 3 * n + 2 * m + 0, 1, 1, 1⟩ : Debt) ∈ I.debts := by
      simp only [I, thm1RedCore, List.mem_append]; right
      exact List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hm1,
        List.mem_cons_of_mem _ List.mem_cons_self⟩
    have hr1 := hrlt _ hd1
    have hr2 := hrlt _ hd2
    have hr3 := hrlt _ hd3
    have hr4 := hrlt _ hd4
    have hsink_lt : 3 * n + 2 * m + 0 < I.numNodes := by dsimp only [I, thm1RedCore]; omega
    have hrle' := hrle _ hsink_lt
    dsimp only at hr1 hr2 hr3 hr4
    omega
  -- Helper: flatMap filter length
  have hflat_filter : ∀ {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool),
      ((xs.flatMap f).filter p).length = (xs.map fun a => ((f a).filter p).length).sum := by
    intro α β xs f p
    induction xs with
    | nil => simp
    | cons a as ih => simp [List.flatMap_cons, List.filter_append, ih]
  -- 3. Out-degree ≤ 2
  have hout : ∀ v < I.numNodes, I.outDegree v ≤ 2 := by
    intro v hv
    dsimp only [IDMInstance.outDegree_eq]
    simp only [I, thm1RedCore, List.filter_append, List.length_append]
    have hsrc_len :
        (((List.range n).flatMap fun i =>
            ([⟨i, thm1LitNode n i true, 3, 1, 1⟩,
              ⟨i, thm1LitNode n i false, 3, 1, 1⟩] : List Debt)).filter fun d => decide (d.debtor =
                v)).length =
          if v < n then 2 else 0 := by
      rw [hflat_filter]
      have : ∀ (k : ℕ),
          ((List.range k).map fun i =>
            (([⟨i, thm1LitNode n i true, 3, 1, 1⟩,
               ⟨i, thm1LitNode n i false, 3, 1, 1⟩] : List Debt).filter
              fun d => decide (d.debtor = v)).length).sum = if v < k then 2 else 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih]
          simp only [List.map_singleton, List.sum_singleton, List.filter_cons, List.filter_nil]
          by_cases hvk : k = v
          · subst hvk; simp
          · have : v < k + 1 ↔ v < k := by omega
            simp [hvk, this]
      exact this n
    have hlit_len :
        (((List.range m).flatMap fun j =>
            (Φ.clauses.getD j []).map fun l =>
              let cnt := (Φ.clauses.flatten.filter fun x => x == l).length
              let prev := ((Φ.clauses.take j).flatten.filter fun x => x == l).length
              let amt := if cnt = 1 then 3 else if prev = 0 then 2 else 1
              (⟨thm1LitNode n l.1 l.2, 3 * n + j, amt, 1, 1⟩ : Debt)).filter
          fun d => decide (d.debtor = v)).length ≤ if n ≤ v ∧ v < 3 * n then 2 else 0 := by
      rw [hflat_filter]
      by_cases hvn : n ≤ v ∧ v < 3 * n
      · simp only [hvn, and_self, ↓reduceIte]
        set i := (v - n) / 2
        set b : Bool := decide ((v - n) % 2 = 0)
        have hi : i < n := by omega
        have hv_eq : thm1LitNode n i b = v := by
          simp only [thm1LitNode, i, b]
          split_ifs with hmod
          · simp only [decide_eq_true_eq] at hmod; omega
          · simp only [decide_eq_true_eq] at hmod; omega
        have hstep : ∀ j ∈ List.range m,
            ((((Φ.clauses.getD j []).map fun l =>
              let cnt := (Φ.clauses.flatten.filter fun x => x == l).length
              let prev := ((Φ.clauses.take j).flatten.filter fun x => x == l).length
              let amt := if cnt = 1 then 3 else if prev = 0 then 2 else 1
              (⟨thm1LitNode n l.1 l.2, 3 * n + j, amt, 1, 1⟩ : Debt)).filter
              fun d => decide (d.debtor = v)).length) =
              ((Φ.clauses.getD j []).filter fun l => l == (i, b)).length := by
          intro j hj
          have hj' := List.mem_range.mp hj
          rw [List.filter_map, List.length_map]
          congr 1
          apply List.filter_congr
          intro l _
          simp only [Function.comp_apply]
          rw [Bool.eq_iff_iff]
          simp only [beq_iff_eq, decide_eq_true_eq]
          constructor
          · intro hdeq
            rw [← hv_eq] at hdeq
            rcases l with ⟨vl, bl⟩
            simp only [thm1LitNode] at hdeq
            cases bl <;> cases hb : b <;> simp [hb] at hdeq ⊢ <;> omega
          · rintro rfl; exact hv_eq
        have hsum_eq :
            ((List.range m).map fun j =>
              ((Φ.clauses.getD j []).filter fun l => l == (i, b)).length).sum =
              (Φ.clauses.flatten.filter fun l => l == (i, b)).length := by
          have : ∀ k ≤ m,
              ((List.range k).map fun j =>
                ((Φ.clauses.getD j []).filter fun l => l == (i, b)).length).sum =
                ((Φ.clauses.take k).flatten.filter fun l => l == (i, b)).length := by
            intro k hk
            induction k with
            | zero => simp
            | succ k ih =>
              rw [List.range_succ, List.map_append, List.sum_append, ih (by omega),
                List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
                List.flatten_append, List.flatten_singleton, List.filter_append,
                List.length_append, List.map_singleton, List.sum_singleton,
                List.getD_eq_getElem _ _ (by omega)]
          simpa [m, List.take_length] using this m le_rfl
        rw [List.map_congr_left hstep, hsum_eq]
        rcases litCount_in_valid hΦ hi b with h1 | h2 <;> omega
      · simp only [hvn, ↓reduceIte, Nat.le_zero]
        have hzero : ∀ j ∈ List.range m,
            ((((Φ.clauses.getD j []).map fun l =>
              let cnt := (Φ.clauses.flatten.filter fun x => x == l).length
              let prev := ((Φ.clauses.take j).flatten.filter fun x => x == l).length
              let amt := if cnt = 1 then 3 else if prev = 0 then 2 else 1
              (⟨thm1LitNode n l.1 l.2, 3 * n + j, amt, 1, 1⟩ : Debt)).filter
              fun d => decide (d.debtor = v)).length) = 0 := by
          intro j hj
          have hj' := List.mem_range.mp hj
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro d hd
          simp only [List.mem_map] at hd
          rcases hd with ⟨l, hl, rfl⟩
          rw [List.getD_eq_getElem _ _ hj'] at hl
          have hlv := (hΦ.2.2.1 _ (List.getElem_mem hj')).2.2 l hl
          simp only [decide_eq_true_eq]
          intro heq
          apply hvn
          simp only [thm1LitNode] at heq
          cases hlb : l.2 <;> simp [hlb] at heq <;> omega
        rw [List.map_congr_left hzero]
        simp
    have hcl_len :
        (((List.range m).flatMap fun j =>
            ([⟨3 * n + j, 3 * n + m + j, 1, 1, 1⟩,
              ⟨3 * n + m + j, 3 * n + 2 * m + j, 1, 1, 1⟩] : List Debt)).filter
          fun d => decide (d.debtor = v)).length =
          if 3 * n ≤ v ∧ v < 3 * n + 2 * m then 1 else 0 := by
      rw [hflat_filter]
      have : ∀ k,
          ((List.range k).map fun j =>
            (([⟨3 * n + j, 3 * n + m + j, 1, 1, 1⟩,
               ⟨3 * n + m + j, 3 * n + 2 * m + j, 1, 1, 1⟩] : List Debt).filter
              fun d => decide (d.debtor = v)).length).sum =
            (if 3 * n ≤ v ∧ v < 3 * n + k then 1 else 0) +
              (if 3 * n + m ≤ v ∧ v < 3 * n + m + k then 1 else 0) := by
        intro k
        induction k with
        | zero => simp; split_ifs <;> omega
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih]
          simp only [List.map_singleton, List.sum_singleton, List.filter_cons, List.filter_nil]
          by_cases h1 : 3 * n + k = v
          · by_cases h2 : 3 * n + m + k = v
            · omega
            · simp [h1, h2]; split_ifs <;> omega
          · by_cases h2 : 3 * n + m + k = v
            · simp [h1, h2]; split_ifs <;> omega
            · simp [h1, h2]; split_ifs <;> omega
      rw [this m]
      split_ifs <;> omega
    dsimp only [n, m] at hsrc_len hlit_len hcl_len
    rw [hsrc_len, hcl_len]
    split_ifs at hlit_len ⊢ <;> omega
  -- 4. In-degree ≤ 3
  have hin : ∀ v < I.numNodes, I.inDegree v ≤ 3 := by
    intro v hv
    dsimp only [IDMInstance.inDegree_eq]
    simp only [I, thm1RedCore, List.filter_append, List.length_append]
    have hsrc_len :
        (((List.range n).flatMap fun i =>
            ([⟨i, thm1LitNode n i true, 3, 1, 1⟩,
              ⟨i, thm1LitNode n i false, 3, 1,
                1⟩] : List Debt)).filter fun d => decide (d.creditor = v)).length ≤
          if n ≤ v ∧ v < 3 * n then 1 else 0 := by
      rw [hflat_filter]
      have : ∀ k,
          ((List.range k).map fun i =>
            (([⟨i, thm1LitNode n i true, 3, 1, 1⟩,
               ⟨i, thm1LitNode n i false, 3, 1, 1⟩] : List Debt).filter
              fun d => decide (d.creditor = v)).length).sum =
            if n ≤ v ∧ v < n + 2 * k then 1 else 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih]
          simp only [List.map_singleton, List.sum_singleton, List.filter_cons, List.filter_nil,
            thm1LitNode, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq]
          rw [Nat.add_zero]
          split_ifs <;> (try simp) <;> omega
      rw [this n]
      split_ifs <;> omega
    have hlit_len :
        (((List.range m).flatMap fun j =>
            (Φ.clauses.getD j []).map fun l =>
              let cnt := (Φ.clauses.flatten.filter fun x => x == l).length
              let prev := ((Φ.clauses.take j).flatten.filter fun x => x == l).length
              let amt := if cnt = 1 then 3 else if prev = 0 then 2 else 1
              (⟨thm1LitNode n l.1 l.2, 3 * n + j, amt, 1, 1⟩ : Debt)).filter
          fun d => decide (d.creditor = v)).length ≤ if 3 * n ≤ v ∧
            v < 3 * n + m then 3 else 0 := by
      rw [hflat_filter]
      have : ∀ k ≤ m,
          ((List.range k).map fun j =>
            ((((Φ.clauses.getD j []).map fun l =>
              let cnt := (Φ.clauses.flatten.filter fun x => x == l).length
              let prev := ((Φ.clauses.take j).flatten.filter fun x => x == l).length
              let amt := if cnt = 1 then 3 else if prev = 0 then 2 else 1
              (⟨thm1LitNode n l.1 l.2, 3 * n + j, amt, 1, 1⟩ : Debt)).filter
              fun d => decide (d.creditor = v)).length)).sum ≤
            if 3 * n ≤ v ∧ v < 3 * n + k then 3 else 0 := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append]
          have hih := ih (by omega)
          simp only [List.map_singleton, List.sum_singleton]
          have hstep_k :
              ((((Φ.clauses.getD k []).map fun l =>
                let cnt := (Φ.clauses.flatten.filter fun x => x == l).length
                let prev := ((Φ.clauses.take k).flatten.filter fun x => x == l).length
                let amt := if cnt = 1 then 3 else if prev = 0 then 2 else 1
                (⟨thm1LitNode n l.1 l.2, 3 * n + k, amt, 1, 1⟩ : Debt)).filter
                fun d => decide (d.creditor = v)).length) =
                ((Φ.clauses.getD k []).filter fun _ => decide (3 * n + k = v)).length := by
            rw [List.filter_map, List.length_map]
            rfl
          rw [hstep_k]
          by_cases hvk : 3 * n + k = v
          · have hkm : k < Φ.clauses.length := by dsimp only [m] at hk; omega
            have hlen3 : (Φ.clauses.getD k []).length ≤ 3 := by
              rw [List.getD_eq_getElem Φ.clauses [] hkm]
              rcases (hΦ.2.2.1 _ (List.getElem_mem hkm)).1 with h | h <;> omega
            have hfl : ((Φ.clauses.getD k []).filter fun _ => decide (3 * n + k = v)).length ≤ 3 :=
              (List.length_filter_le _ _).trans hlen3
            have hlt1 : ¬ (3 * n ≤ v ∧ v < 3 * n + k) := by omega
            have hlt2 : 3 * n ≤ v ∧ v < 3 * n + (k + 1) := by omega
            simp only [hlt1, ↓reduceIte] at hih
            simp only [hlt2, and_self, ↓reduceIte]
            omega
          · have hfl : ((Φ.clauses.getD k []).filter fun _ => decide (3 * n + k = v)).length =
              0 := by
              simp [hvk]
            rw [hfl, add_zero]
            have hiff : (3 * n ≤ v ∧ v < 3 * n + (k + 1)) ↔ (3 * n ≤ v ∧ v < 3 * n + k) := by omega
            simp only [hiff]
            exact hih
      exact this m le_rfl
    have hcl_len :
        (((List.range m).flatMap fun j =>
            ([⟨3 * n + j, 3 * n + m + j, 1, 1, 1⟩,
              ⟨3 * n + m + j, 3 * n + 2 * m + j, 1, 1, 1⟩] : List Debt)).filter
          fun d => decide (d.creditor = v)).length ≤
          if 3 * n + m ≤ v ∧ v < 3 * n + 3 * m then 1 else 0 := by
      rw [hflat_filter]
      have : ∀ k,
          ((List.range k).map fun j =>
            (([⟨3 * n + j, 3 * n + m + j, 1, 1, 1⟩,
               ⟨3 * n + m + j, 3 * n + 2 * m + j, 1, 1, 1⟩] : List Debt).filter
              fun d => decide (d.creditor = v)).length).sum =
            (if 3 * n + m ≤ v ∧ v < 3 * n + m + k then 1 else 0) +
              (if 3 * n + 2 * m ≤ v ∧ v < 3 * n + 2 * m + k then 1 else 0) := by
        intro k
        induction k with
        | zero => simp; split_ifs <;> omega
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih]
          simp only [List.map_singleton, List.sum_singleton, List.filter_cons, List.filter_nil]
          by_cases h1 : 3 * n + m + k = v
          · by_cases h2 : 3 * n + 2 * m + k = v
            · omega
            · simp [h1, h2]; split_ifs <;> omega
          · by_cases h2 : 3 * n + 2 * m + k = v
            · simp [h1, h2]; split_ifs <;> omega
            · simp [h1, h2]; split_ifs <;> omega
      rw [this m]
      split_ifs <;> omega
    dsimp only [n, m] at hsrc_len hlit_len hcl_len
    split_ifs at hsrc_len hlit_len hcl_len <;> omega
  -- 5. Debt amounts ≤ 3
  have hamt : ∀ d ∈ I.debts, d.amount ≤ 3 := by
    intro d hd
    simp only [I, thm1RedCore, List.mem_append] at hd
    rcases hd with (hs | hl) | hc
    · simp only [List.mem_flatMap, List.mem_range] at hs
      rcases hs with ⟨_, _, hdi⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdi
      rcases hdi with rfl | rfl <;> dsimp <;> omega
    · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
      rcases hl with ⟨_, _, _, _, rfl⟩
      dsimp only; split_ifs <;> omega
    · simp only [List.mem_flatMap, List.mem_range] at hc
      rcases hc with ⟨_, _, hdj⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdj
      rcases hdj with rfl | rfl <;> dsimp <;> omega
  -- 6. Initial assets ≤ 3
  have ha : ∀ a ∈ I.initAssets, a ≤ 3 := by
    intro a ha
    simp only [I, thm1RedCore, List.mem_append, List.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  exact ⟨hlife, hdag, hdag3, hout, hin, hamt, ha⟩

/-! ### Outgoing Sum Identity for Literal Nodes -/

theorem litNode_outgoing_sum {Φ : CNF3Reg} (hΦ : Φ.IsValid) {v : ℕ} (hv : v < Φ.numVars)
    (b : Bool) :
    (∑ e : Fin (thm1RedCore Φ).1.debts.length,
      if (thm1RedCore Φ).1.debts[e].debtor = thm1LitNode Φ.numVars v b
      then (thm1RedCore Φ).1.debts[e].amount else 0) = 3 := by
  set n := Φ.numVars
  set m := Φ.clauses.length
  set u := thm1LitNode n v b
  have hu_bounds : n ≤ u ∧ u < 3 * n := by
    simp only [u, thm1LitNode]; cases b <;> simp <;> omega
  have hsum_list :
      (∑ e : Fin (thm1RedCore Φ).1.debts.length,
        if (thm1RedCore Φ).1.debts[e].debtor = u
        then (thm1RedCore Φ).1.debts[e].amount else 0) =
      ((thm1RedCore Φ).1.debts.map fun d => if d.debtor = u then d.amount else 0).sum := by
    rw [Fin.sum_univ_def]
    conv_rhs => rw [← List.map_getElem_finRange (l := (thm1RedCore Φ).1.debts), List.map_map]
    rfl
  rw [hsum_list]
  simp only [thm1RedCore, List.map_append, List.sum_append]
  have hsrc0 :
      (((List.range n).flatMap fun i =>
          ([⟨i, thm1LitNode n i true, 3, 1, 1⟩,
            ⟨i, thm1LitNode n i false, 3, 1, 1⟩] : List Debt)).map
        fun d => if d.debtor = u then d.amount else 0).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map, List.mem_flatMap, List.mem_range] at hx
    rcases hx with ⟨d, ⟨i, hi, hdi⟩, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdi
    rcases hdi with rfl | rfl <;> simp [show i ≠ u by omega]
  have hcl0 :
      (((List.range m).flatMap fun j =>
          ([⟨3 * n + j, 3 * n + m + j, 1, 1, 1⟩,
            ⟨3 * n + m + j, 3 * n + 2 * m + j, 1, 1, 1⟩] : List Debt)).map
        fun d => if d.debtor = u then d.amount else 0).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map, List.mem_flatMap, List.mem_range] at hx
    rcases hx with ⟨d, ⟨j, hj, hdj⟩, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdj
    rcases hdj with rfl | rfl <;> simp [show 3 * n + j ≠ u by omega,
      show 3 * n + m + j ≠ u by omega]
  dsimp only [n, m] at hsrc0 hcl0
  rw [hsrc0, hcl0, zero_add, add_zero]
  set cnt := (Φ.clauses.flatten.filter fun x => x == (v, b)).length
  have hflat_map_sum : ∀ {α β : Type} (xs : List α) (f : α → List β) (g : β → ℕ),
      ((xs.flatMap f).map g).sum = (xs.map fun a => ((f a).map g).sum).sum := by
    intro α β xs f g
    induction xs with
    | nil => simp
    | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  rw [hflat_map_sum]
  have hper_clause : ∀ j ∈ List.range m,
      (((Φ.clauses.getD j []).map fun l =>
          let cnt' := (Φ.clauses.flatten.filter fun x => x == l).length
          let prev := ((Φ.clauses.take j).flatten.filter fun x => x == l).length
          let amt := if cnt' = 1 then 3 else if prev = 0 then 2 else 1
          (⟨thm1LitNode n l.1 l.2, 3 * n + j, amt, 1, 1⟩ : Debt)).map
        fun d => if d.debtor = u then d.amount else 0).sum =
      if (v, b) ∈ Φ.clauses.getD j [] then
        let prev := ((Φ.clauses.take j).flatten.filter fun x => x == (v, b)).length
        if cnt = 1 then 3 else if prev = 0 then 2 else 1
      else 0 := by
    intro j hj
    have hj' := List.mem_range.mp hj
    rw [List.map_map]
    have hfun : ∀ l ∈ Φ.clauses.getD j [],
        ((fun d : Debt => if d.debtor = u then d.amount else 0) ∘ fun l =>
          let cnt' := (Φ.clauses.flatten.filter fun x => x == l).length
          let prev := ((Φ.clauses.take j).flatten.filter fun x => x == l).length
          let amt := if cnt' = 1 then 3 else if prev = 0 then 2 else 1
          (⟨thm1LitNode n l.1 l.2, 3 * n + j, amt, 1, 1⟩ : Debt)) l =
        if l = (v, b) then
          let prev := ((Φ.clauses.take j).flatten.filter fun x => x == (v, b)).length
          if cnt = 1 then 3 else if prev = 0 then 2 else 1
        else 0 := by
      intro l _
      simp only [Function.comp_apply]
      by_cases hl : l = (v, b)
      · subst hl; simp [u, cnt]
      · have hne : thm1LitNode n l.1 l.2 ≠ u := by
          intro heq
          apply hl
          rcases l with ⟨vl, bl⟩
          simp only [u, thm1LitNode] at heq
          cases bl <;> cases b <;> simp at heq ⊢ <;> omega
        simp [hl, hne]
    rw [List.map_congr_left hfun]
    set val :=
      let prev := ((Φ.clauses.take j).flatten.filter fun x => x == (v, b)).length
      if cnt = 1 then 3 else if prev = 0 then 2 else 1
    have hsum_ite : ∀ (L : List (Literal ℕ)),
        (L.map fun l => if l = (v, b) then val else 0).sum =
          (L.filter fun l => l == (v, b)).length * val := by
      intro L
      induction L with
      | nil => simp
      | cons a as ih =>
        by_cases h : a = (v, b)
        · subst h; simp [ih, Nat.add_mul, Nat.add_comm]
        · simp [h, ih]
    rw [hsum_ite]
    by_cases hmem : (v, b) ∈ Φ.clauses.getD j []
    · simp only [hmem, ↓reduceIte]
      rw [List.getD_eq_getElem Φ.clauses [] hj'] at hmem ⊢
      rw [clause_filter_lit_eq_one_of_mem hΦ (List.getElem_mem hj') hmem, one_mul]
    · simp only [hmem, ↓reduceIte]
      have h0 : ((Φ.clauses.getD j []).filter fun l => l == (v, b)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx hxe
        exact hmem ((beq_iff_eq.mp hxe) ▸ hx)
      rw [h0, zero_mul]
  rw [List.map_congr_left hper_clause]
  -- Evaluate the sum over `j ∈ List.range m` by induction on prefix `k ≤ m`!
  have hprefix : ∀ k ≤ m,
      ((List.range k).map fun j =>
        if (v, b) ∈ Φ.clauses.getD j [] then
          let prev := ((Φ.clauses.take j).flatten.filter fun x => x == (v, b)).length
          if cnt = 1 then 3 else if prev = 0 then 2 else 1
        else 0).sum =
      let seen := ((Φ.clauses.take k).flatten.filter fun x => x == (v, b)).length
      if cnt = 1 then 3 * seen else if seen = 0 then 0 else if seen = 1 then 2 else 3 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega),
        List.map_singleton, List.sum_singleton]
      have htake : ((Φ.clauses.take (k + 1)).flatten.filter fun x => x == (v, b)).length =
          ((Φ.clauses.take k).flatten.filter fun x => x == (v, b)).length +
          ((Φ.clauses.getD k []).filter fun x => x == (v, b)).length := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
          List.flatten_append, List.flatten_singleton, List.filter_append, List.length_append,
          List.getD_eq_getElem _ _ (by omega)]
      set prev := ((Φ.clauses.take k).flatten.filter fun x => x == (v, b)).length
      have hprev_le : prev ≤ cnt := by
        have hsplit : Φ.clauses = Φ.clauses.take k ++ Φ.clauses.drop k :=
          (List.take_append_drop k Φ.clauses).symm
        calc prev ≤ ((Φ.clauses.take k).flatten.filter fun x => x == (v, b)).length +
              ((Φ.clauses.drop k).flatten.filter fun x => x == (v, b)).length :=
                Nat.le_add_right _ _
          _ = ((Φ.clauses.take k ++ Φ.clauses.drop k).flatten.filter fun x => x == (v,
            b)).length := by
            rw [List.flatten_append, List.filter_append, List.length_append]
          _ = cnt := by rw [← hsplit]
      by_cases hmem : (v, b) ∈ Φ.clauses.getD k []
      · have h1 : ((Φ.clauses.getD k []).filter fun x => x == (v, b)).length = 1 := by
          rw [List.getD_eq_getElem _ _ (by omega)] at hmem ⊢
          exact clause_filter_lit_eq_one_of_mem hΦ (List.getElem_mem (by omega)) hmem
        have hseen_le : prev + 1 ≤ cnt := by
          have hsplit : Φ.clauses = Φ.clauses.take (k + 1) ++ Φ.clauses.drop (k + 1) :=
            (List.take_append_drop (k + 1) Φ.clauses).symm
          calc prev + 1 =
            ((Φ.clauses.take (k + 1)).flatten.filter fun x => x == (v, b)).length := by
                rw [htake, h1]
            _ ≤ cnt := by
                conv_rhs => rw [show cnt =
                  ((Φ.clauses.take (k + 1) ++ Φ.clauses.drop (k + 1)).flatten.filter
                    fun x => x == (v, b)).length by rw [← hsplit]]
                rw [List.flatten_append, List.filter_append, List.length_append]
                exact Nat.le_add_right _ _
        simp only [hmem, ↓reduceIte]
        rw [htake, h1]
        rcases litCount_in_valid hΦ hv b with hcnt1 | hcnt2
        · have hcnt1' : cnt = 1 := hcnt1
          simp only [hcnt1', ↓reduceIte]
          omega
        · have hcnt2' : cnt = 2 := hcnt2
          simp only [hcnt2', OfNat.ofNat_ne_one, ↓reduceIte]
          split_ifs <;> omega
      · have h0 : ((Φ.clauses.getD k []).filter fun x => x == (v, b)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx hxe
          exact hmem ((beq_iff_eq.mp hxe) ▸ hx)
        simp only [hmem, ↓reduceIte, add_zero]
        rw [htake, h0, add_zero]
  have htot := hprefix m le_rfl
  simp only [m, List.take_length] at htot
  rw [htot]
  rcases litCount_in_valid hΦ hv b with h1 | h2
  · simp only [cnt, h1, ↓reduceIte]
  · simp only [cnt, h2, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero, ↓reduceIte]

/-! ### Correctness of Theorem 1 Reduction (All Three Variants: AoN, PP, FP) -/

end Papers.arxiv_2403_02198
