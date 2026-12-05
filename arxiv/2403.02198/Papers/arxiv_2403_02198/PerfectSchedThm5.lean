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

public import Papers.arxiv_2403_02198.PerfectSchedThm5Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime

private theorem thm5RedCore_complete {G : SourcedDigraph} (hG : G ∈ SourcedDirHamPath) :
    thm5RedCore G ∈ PerfectScheduling .AoN := by
  rcases hG with ⟨hvalid, P, hnod, hmem, hhead, hchain⟩
  set I := thm5RedCore G
  set n := G.numNodes
  have hn : 1 ≤ n := hvalid.1
  have hwf : I.IsWellFormed := thm5RedCore_wf hvalid
  have hlife : I.lifetime = 2 * n + 1 := thm5RedCore_lifetime hvalid
  have hPlen : P.length = n := by
    have h1 : P.toFinset = Finset.range n := by ext v; simp [hmem]
    have h2 := List.toFinset_card_of_nodup hnod
    rw [h1, Finset.card_range] at h2; exact h2.symm
  have hP_lt : ∀ r (hr : r < n), P[r]'(by omega) < n := fun r hr => (hmem _).mp (List.getElem_mem _)
  -- Position function `pos i`: index of `i` in `P`:
  have hex_pos : ∀ i < n, ∃ r : Fin n, P[r.1]'(by omega) = i := fun i hi => by
    obtain ⟨r, hr, hri⟩ := List.getElem_of_mem ((hmem i).mpr hi)
    exact ⟨⟨r, by omega⟩, hri⟩
  let pos : ℕ → ℕ := fun i =>
    if hi : i < n then (Classical.choose (hex_pos i hi)).1 else 0
  have hpos_lt : ∀ i < n, pos i < n := fun i hi => by
    simp only [pos, hi, ↓reduceDIte]; exact (Classical.choose (hex_pos i hi)).2
  have hpos_get : ∀ i (hi : i < n), P[pos i]'(by have := hpos_lt i hi; omega) = i := fun i hi => by
    simp only [pos, hi, ↓reduceDIte]; exact Classical.choose_spec (hex_pos i hi)
  have hpos_P : ∀ r (hr : r < n), pos (P[r]'(by omega)) = r := fun r hr => by
    have hlt := hP_lt r hr
    have hget := hpos_get (P[r]'(by omega)) hlt
    have hlt2 := hpos_lt (P[r]'(by omega)) hlt
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnod)
      (show P[(⟨pos (P[r]'(by omega)), by omega⟩ : Fin P.length)] =
        P[(⟨r, by omega⟩ : Fin P.length)] from hget))
  have hpos_inj : ∀ i < n, ∀ j < n, pos i = pos j → i = j := fun i hi j hj h => by
    have h1 := hpos_get i hi; have h2 := hpos_get j hj
    rw [← h1, ← h2]; simp [h]
  have hpos_zero : pos 0 = 0 := by
    have h0 : P[0]'(by omega) = 0 := by
      cases P with
      | nil => simp at hPlen; omega
      | cons a as => simp at hhead; simpa using hhead
    have h1 := hpos_P 0 (by omega)
    simpa [h0] using h1
  -- Build exact payment-time list `times : List ℕ` aligned 1:1 with `I.debts`:
  let gadgetTimes : ℕ → List ℕ := fun i =>
    let r := pos i
    ((List.range n).map fun k => 2 * k + 1) ++
      (((List.range n).filter fun k => decide (k ≠ r)).map fun k => 2 * k + 1) ++
      ((List.range n).map fun k => 2 * k + 2) ++
      (((List.range n).filter fun k => decide (k ≠ r)).map fun k => 2 * k + 2) ++
      [2 * n + 1]
  let edgeTimes : List ℕ := (thm5CleanEdges G).flatMap fun e =>
    [if pos e.1 + 1 = pos e.2 then 2 * pos e.1 + 2 else 2 * n + 1, 2 * n + 1]
  let allTimes : List ℕ := ((List.range n).flatMap gadgetTimes) ++ edgeTimes
  have hflt_len : ∀ r < n, ((List.range n).filter fun k => decide (k ≠ r)).length = n - 1 := by
    intro r hr
    have hsum : ((List.range n).filter fun k => decide (k ≠ r)).length +
        ((List.range n).filter fun k => decide (k = r)).length = n := by
      have haux : ∀ L : List ℕ, (L.filter fun k => decide (k ≠ r)).length +
          (L.filter fun k => decide (k = r)).length = L.length := by
        intro L; induction L with
        | nil => simp
        | cons a as ih =>
          by_cases h : a = r
          · subst h; rw [List.filter_cons, List.filter_cons]
            simp only [decide_true, show decide (a ≠ a) = false by simp,
              Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
          · rw [List.filter_cons, List.filter_cons]
            simp only [show decide (a = r) = false by simp [h],
              show decide (a ≠ r) = true by simp [h],
              Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
      rw [haux, List.length_range]
    have h1 : ((List.range n).filter fun k => decide (k = r)).length = 1 := by
      have hcnt : ((List.range n).filter fun k => decide (k = r)).length =
        (List.range n).count r := by
        have haux : ∀ L : List ℕ, (L.filter fun k => decide (k = r)).length = L.count r := by
          intro L; induction L with
          | nil => simp
          | cons a as ih => by_cases h : a = r <;> simp [h, ih]
        exact haux _
      rw [hcnt, List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hr)]
    omega
  have hgt_len : ∀ i < n, (gadgetTimes i).length = (thm5GadgetDebts n i).length := by
    intro i hi
    simp only [gadgetTimes, thm5GadgetDebts_eq, List.length_append, List.length_map,
      List.length_range,
      List.length_replicate, List.length_cons, List.length_nil, hflt_len (pos i) (hpos_lt i hi)]
  have hlen_eq : allTimes.length = I.debts.length := by
    dsimp only [allTimes, I, thm5RedCore_eq, edgeTimes]
    rw [List.length_append, List.length_append]
    congr 1
    · rw [List.length_flatMap, List.length_flatMap]
      congr 1; apply List.map_congr_left
      intro i hi; exact hgt_len i (List.mem_range.mp hi)
    · simp [List.length_flatMap]
  -- Define the schedule `σ`: debt `e` is paid `1` at `allTimes.getD e 0`!
  let σ : Schedule := fun e t => if t = allTimes.getD e 0 then 1 else 0
  -- Pair `I.debts` with `allTimes` via `List.zip`:
  let paired : List (Debt × ℕ) :=
    ((List.range n).flatMap fun i => (thm5GadgetDebts n i).zip (gadgetTimes i)) ++
      ((thm5CleanEdges G).flatMap fun e =>
        [(⟨3 * e.1 + 2, 3 * e.2, 1, 1, 2 * n + 1⟩,
            if pos e.1 + 1 = pos e.2 then 2 * pos e.1 + 2 else 2 * n + 1),
         (⟨3 * e.2, 3 * e.1 + 2, 1, 2 * n + 1, 2 * n + 1⟩, 2 * n + 1)])
  have hzip_eq : I.debts.zip allTimes = paired := by
    have hzip_fm : ∀ {α β γ : Type} (l : List α) (f : α → List β) (g : α → List γ),
        (∀ a ∈ l, (f a).length = (g a).length) →
        (l.flatMap f).zip (l.flatMap g) = l.flatMap fun a => (f a).zip (g a) := by
      intro α β γ l f g hlen
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons]
        rw [List.zip_append (hlen a List.mem_cons_self),
          ih fun x hx => hlen x (List.mem_cons_of_mem _ hx)]
    have hg_len : ((List.range n).flatMap (thm5GadgetDebts n)).length =
        ((List.range n).flatMap gadgetTimes).length := by
      rw [List.length_flatMap, List.length_flatMap]; congr 1
      apply List.map_congr_left; intro i hi; exact (hgt_len i (List.mem_range.mp hi)).symm
    dsimp only [I, thm5RedCore_eq, allTimes, edgeTimes, paired]
    rw [List.zip_append hg_len]
    congr 1
    · exact hzip_fm (List.range n) (thm5GadgetDebts n) gadgetTimes
        (fun i hi => (hgt_len i (List.mem_range.mp hi)).symm)
    · exact hzip_fm (thm5CleanEdges G) _ _ (fun _ _ => rfl)
  -- Check each pair `(d, τ) ∈ paired` satisfies `d.start ≤ τ ∧ τ ≤ d.deadline`:
  have hmem_zip_self : ∀ {α : Type} (L : List α) (q : α × α), q ∈ L.zip L →
    q.1 ∈ L ∧ q.1 = q.2 := by
    intro α L; induction L with
    | nil => intro q hq; simp at hq
    | cons a as ih =>
      intro q hq; simp only [List.zip_cons_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨List.mem_cons_self, rfl⟩
      · exact ⟨List.mem_cons_of_mem _ (ih q hq).1, (ih q hq).2⟩
  have hpair_bounds : ∀ p ∈ paired, p.1.start ≤ p.2 ∧ p.2 ≤ p.1.deadline := by
    intro p hp
    simp only [paired, List.mem_append, List.mem_flatMap, List.mem_range] at hp
    rcases hp with ⟨i, hi, hp⟩ | ⟨e, he, hp⟩
    · have hfl := hflt_len (pos i) (hpos_lt i hi)
      have hz5 : ∀ {A1 A2 A3 A4 A5 : List Debt} {B1 B2 B3 B4 B5 : List ℕ},
          A1.length = B1.length → A2.length = B2.length → A3.length = B3.length →
          A4.length = B4.length →
          (A1 ++ A2 ++ A3 ++ A4 ++ A5).zip (B1 ++ B2 ++ B3 ++ B4 ++ B5) =
          A1.zip B1 ++ A2.zip B2 ++ A3.zip B3 ++ A4.zip B4 ++ A5.zip B5 := by
        intro A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 h1 h2 h3 h4
        rw [List.zip_append (by simp [h1, h2, h3, h4]),
          List.zip_append (by simp [h1, h2, h3]),
          List.zip_append (by simp [h1, h2]),
          List.zip_append h1]
      dsimp only [thm5GadgetDebts_eq, gadgetTimes] at hp
      rw [hz5
        (by simp only [List.length_map])
        (by simp only [List.length_replicate, List.length_map, hfl])
        (by simp only [List.length_map])
        (by simp only [List.length_replicate, List.length_map, hfl])] at hp
      simp only [List.mem_append] at hp
      rcases hp with (((h1 | h2) | h3) | h4) | h5
      · rw [List.zip_map] at h1
        rcases List.mem_map.mp h1 with ⟨⟨k, k'⟩, hkk, rfl⟩
        obtain ⟨_, hkk'⟩ := hmem_zip_self (List.range n) (k, k') hkk
        dsimp only [Prod.map] at hkk' ⊢; omega
      · have h1 := List.of_mem_zip h2
        simp only [List.mem_replicate, List.mem_map, List.mem_filter, List.mem_range] at h1
        rcases h1 with ⟨⟨_, h1⟩, ⟨k, ⟨hk, _⟩, h2⟩⟩
        rw [h1, ← h2]; dsimp only; omega
      · rw [List.zip_map] at h3
        rcases List.mem_map.mp h3 with ⟨⟨k, k'⟩, hkk, rfl⟩
        obtain ⟨_, hkk'⟩ := hmem_zip_self (List.range n) (k, k') hkk
        dsimp only [Prod.map] at hkk' ⊢; omega
      · have h1 := List.of_mem_zip h4
        simp only [List.mem_replicate, List.mem_map, List.mem_filter, List.mem_range] at h1
        rcases h1 with ⟨⟨_, h1⟩, ⟨k, ⟨hk, _⟩, h2⟩⟩
        rw [h1, ← h2]; dsimp only; omega
      · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at h5
        rw [h5]; dsimp only; omega
    · have heG := (mem_thm5CleanEdges_iff hvalid).mp he
      have hb := hvalid.2 e heG
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · dsimp only; split_ifs
        · have := hpos_lt e.1 hb.1; omega
        · omega
      · dsimp only; omega
  -- From `hpair_bounds`, every debt `e` has `d.start ≤ allTimes.getD e 0 ≤ d.deadline`:
  have ht_bounds : ∀ e : Fin I.debts.length,
      I.debts[e].start ≤ allTimes.getD e.1 0 ∧ allTimes.getD e.1 0 ≤ I.debts[e].deadline := by
    intro e
    have hmem_z : (I.debts[e], allTimes.getD e.1 0) ∈ paired := by
      rw [← hzip_eq, List.getD_eq_getElem allTimes 0 (by omega)]
      have hidx : (I.debts.zip allTimes)[e.1]'(by rw [List.length_zip]; omega) =
          (I.debts[e.1], allTimes[e.1]'(by omega)) := List.getElem_zip
      have hgm := List.getElem_mem (l := I.debts.zip allTimes) (n := e.1)
        (by rw [List.length_zip]; omega)
      rwa [hidx] at hgm
    exact hpair_bounds _ hmem_z
  -- Express `incoming σ v t - outgoing σ v t` as a sum over `paired`:
  have hnet_eq : ∀ v t,
      I.incoming σ v t - I.outgoing σ v t =
        (paired.map fun p =>
          if p.2 = t then (if p.1.creditor = v then (1 : ℚ) else 0) -
            (if p.1.debtor = v then (1 : ℚ) else 0) else 0).sum := by
    intro v t
    dsimp only [IDMInstance.incoming_eq, IDMInstance.outgoing_eq]
    rw [← Finset.sum_sub_distrib, ← hzip_eq]
    have haux : (∑ e : Fin I.debts.length,
        ((if I.debts[e].creditor = v then σ e.1 t else 0) -
         (if I.debts[e].debtor = v then σ e.1 t else 0))) =
        ((I.debts.zip allTimes).map fun p =>
          if p.2 = t then (if p.1.creditor = v then (1 : ℚ) else 0) -
            (if p.1.debtor = v then (1 : ℚ) else 0) else 0).sum := by
      rw [Fin.sum_univ_def]
      have hzip_len : (I.debts.zip allTimes).length = I.debts.length := by
        rw [List.length_zip]; omega
      have hmap : ((List.finRange I.debts.length).map fun e : Fin I.debts.length =>
            (if I.debts[e].creditor = v then σ e.1 t else 0) -
              (if I.debts[e].debtor = v then σ e.1 t else 0)) =
          ((I.debts.zip allTimes).map fun p =>
            if p.2 = t then (if p.1.creditor = v then (1 : ℚ) else 0) -
              (if p.1.debtor = v then (1 : ℚ) else 0) else 0) := by
        apply List.ext_getElem (by simp [hzip_len])
        intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_zip, σ]
        rw [List.getD_eq_getElem allTimes 0 (by simp at hk1; omega)]
        by_cases ht : allTimes[k]'(by simp at hk1; omega) = t
        · simp [ht]
        · have hne : t ≠ allTimes[k]'(by simp at hk1; omega) := fun h => ht h.symm
          simp [ht, hne]
      rw [hmap]
    exact haux
  -- Compute exact `net(v, t)` for every `t ∈ [1, 2n+1]`!
  -- Define the token location `loc t` after step `t` (`0 ≤ t ≤ 2*n + 1`):
  let loc : ℕ → ℕ := fun t =>
    if t = 0 then 0
    else if t = 2 * n + 1 then 0
    else if t % 2 = 1 then 3 * (P.getD (t / 2) 0) + 1
    else if t / 2 < n then 3 * (P.getD (t / 2) 0)
    else 3 * (P.getD (n - 1) 0) + 2
  -- Show `I.incoming σ v t - I.outgoing σ v t = [v = loc t] - [v = loc (t - 1)]` for `1 ≤ t ≤
  -- 2n+1`!
  have hnet_loc : ∀ v < 3 * n, ∀ t, 1 ≤ t → t ≤ 2 * n + 1 →
      I.incoming σ v t - I.outgoing σ v t =
        (if v = loc t then (1 : ℚ) else 0) - (if v = loc (t - 1) then (1 : ℚ) else 0) := by
    intro v hv t ht1 htT
    rw [hnet_eq]
    let f : Debt × ℕ → ℚ := fun p =>
      if p.2 = t then (if p.1.creditor = v then (1 : ℚ) else 0) -
        (if p.1.debtor = v then (1 : ℚ) else 0) else 0
    change (paired.map f).sum = _
    have hsfm : ∀ {α : Type} (l : List α) (g : α → List (Debt × ℕ)),
        ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
      intro α l g; induction l with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    -- Evaluate each gadget's contribution at time `t`:
    have hgad : ∀ i < n, (((thm5GadgetDebts n i).zip (gadgetTimes i)).map f).sum =
        if t = 2 * n + 1 then
          (if 3 * i = v then (1 : ℚ) else 0) - (if 3 * i + 2 = v then (1 : ℚ) else 0)
        else if t = 2 * pos i + 1 then
          (if 3 * i + 1 = v then (1 : ℚ) else 0) - (if 3 * i = v then (1 : ℚ) else 0)
        else if t = 2 * pos i + 2 then
          (if 3 * i + 2 = v then (1 : ℚ) else 0) - (if 3 * i + 1 = v then (1 : ℚ) else 0)
        else 0 := by
      intro i hi
      have hfl := hflt_len (pos i) (hpos_lt i hi)
      have hzip5 :
          ((thm5GadgetDebts n i).zip (gadgetTimes i)) =
          (((List.range n).map fun k => (⟨3 * i, 3 * i + 1, 1, 2 * k + 1, 2 * k + 1⟩, 2 * k + 1)) ++
           (((List.range n).filter fun k => decide (k ≠ pos i)).map fun k =>
              (⟨3 * i + 1, 3 * i, 1, 1, 2 * n⟩, 2 * k + 1)) ++
           ((List.range n).map fun k => (⟨3 * i + 1, 3 * i + 2, 1, 2 * k + 2, 2 * k + 2⟩, 2 * k +
             2)) ++
           (((List.range n).filter fun k => decide (k ≠ pos i)).map fun k =>
              (⟨3 * i + 2, 3 * i + 1, 1, 1, 2 * n⟩, 2 * k + 2)) ++
           [(⟨3 * i + 2, 3 * i, 1, 2 * n + 1, 2 * n + 1⟩, 2 * n + 1)]) := by
        have hzr : ∀ (d : Debt) (L : List ℕ), (List.replicate L.length d).zip L =
          L.map fun x => (d, x) := by
          intro d L; induction L with
          | nil => simp
          | cons a as ih => simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons,
              List.map_cons, ih]
        dsimp only [thm5GadgetDebts_eq, gadgetTimes]
        rw [List.zip_append (by simp only [List.length_append, List.length_map,
          List.length_replicate, hfl]),
          List.zip_append (by simp only [List.length_append, List.length_map, List.length_replicate,
            hfl]),
          List.zip_append (by simp only [List.length_append, List.length_map, List.length_replicate,
            hfl]),
          List.zip_append (by simp only [List.length_map])]
        rw [List.zip_map, List.zip_map]
        have hz_self : ∀ {α : Type} (L : List α) (g1 : α → Debt) (g2 : α → ℕ),
            ((L.zip L).map (Prod.map g1 g2)) = L.map fun k => (g1 k, g2 k) := by
          intro α L g1 g2; induction L with | nil => simp | cons a as ih => simp [ih]
        rw [hz_self, hz_self]
        have hlen1 : n - 1 = (((List.range n).filter fun k => decide (k ≠ pos i)).map
            fun k => 2 * k + 1).length := by simp only [List.length_map, hfl]
        have hlen2 : n - 1 = (((List.range n).filter fun k => decide (k ≠ pos i)).map
            fun k => 2 * k + 2).length := by simp only [List.length_map, hfl]
        rw [hlen1, hzr, List.map_map, ← hlen1, hlen2, hzr, List.map_map]
        rfl
      rw [hzip5]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      -- Simplify each of the 4 range/filter sums:
      have hodd_all : (((List.range n).map fun k => f (⟨3 * i, 3 * i + 1, 1, 2 * k + 1, 2 * k + 1⟩,
          2 * k + 1)).sum) =
          if t % 2 = 1 ∧ t < 2 * n + 1 then
            (if 3 * i + 1 = v then (1 : ℚ) else 0) - (if 3 * i = v then (1 : ℚ) else 0) else 0 := by
        rw [list_sum_range_eq_finset]
        by_cases ht : t % 2 = 1 ∧ t < 2 * n + 1
        · rw [ite_eq_left_iff.mpr fun h => absurd ht h]
          rw [Finset.sum_eq_single (t / 2)]
          · simp only [f, show 2 * (t / 2) + 1 = t by omega, ↓reduceIte]
          · intro k _ hne; simp only [f, show 2 * k + 1 ≠ t by omega, ↓reduceIte]
          · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
        · rw [ite_eq_right_iff.mpr fun h => absurd h ht]
          apply Finset.sum_eq_zero; intro k hk
          have := Finset.mem_range.mp hk; simp only [f, show 2 * k + 1 ≠ t by omega, ↓reduceIte]
      have hodd_flt : ((((List.range n).filter fun k => decide (k ≠ pos i)).map fun k =>
          f (⟨3 * i + 1, 3 * i, 1, 1, 2 * n⟩, 2 * k + 1)).sum) =
          if t % 2 = 1 ∧ t < 2 * n + 1 ∧ t ≠ 2 * pos i + 1 then
            (if 3 * i = v then (1 : ℚ) else 0) - (if 3 * i + 1 = v then (1 : ℚ) else 0) else 0 := by
        have hto : ((((List.range n).filter fun k => decide (k ≠ pos i)).map fun k =>
            f (⟨3 * i + 1, 3 * i, 1, 1, 2 * n⟩, 2 * k + 1)).sum) =
            ∑ k ∈ (Finset.range n).filter (fun k => k ≠ pos i),
              f (⟨3 * i + 1, 3 * i, 1, 1, 2 * n⟩, 2 * k + 1) := by
          have haux : ∀ (L : List ℕ) (p : ℕ → Bool) (g : ℕ → ℚ),
              ((L.filter p).map g).sum = (L.map fun k => if p k then g k else 0).sum := by
            intro L p g; induction L with
            | nil => simp
            | cons a as ih => cases h : p a <;> simp [h, ih]
          rw [haux, list_sum_range_eq_finset, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro k _; by_cases h : k ≠ pos i <;> simp [h]
        rw [hto]
        by_cases ht : t % 2 = 1 ∧ t < 2 * n + 1 ∧ t ≠ 2 * pos i + 1
        · rw [ite_eq_left_iff.mpr fun h => absurd ht h]
          rw [Finset.sum_eq_single (t / 2)]
          · simp only [f, show 2 * (t / 2) + 1 = t by omega, ↓reduceIte]
          · intro k _ hne; simp only [f, show 2 * k + 1 ≠ t by omega, ↓reduceIte]
          · intro hnm
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩) hnm
        · rw [ite_eq_right_iff.mpr fun h => absurd h ht]
          apply Finset.sum_eq_zero; intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          simp only [f, show 2 * k + 1 ≠ t by omega, ↓reduceIte]
      have hev_all : (((List.range n).map fun k =>
          f (⟨3 * i + 1, 3 * i + 2, 1, 2 * k + 2, 2 * k + 2⟩, 2 * k + 2)).sum) =
          if t % 2 = 0 ∧ t ≤ 2 * n then
            (if 3 * i + 2 = v then (1 : ℚ) else 0) - (if 3 * i + 1 =
              v then (1 : ℚ) else 0) else 0 := by
        rw [list_sum_range_eq_finset]
        by_cases ht : t % 2 = 0 ∧ t ≤ 2 * n
        · rw [ite_eq_left_iff.mpr fun h => absurd ht h]
          rw [Finset.sum_eq_single (t / 2 - 1)]
          · simp only [f, show 2 * (t / 2 - 1) + 2 = t by omega, ↓reduceIte]
          · intro k _ hne; simp only [f, show 2 * k + 2 ≠ t by omega, ↓reduceIte]
          · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
        · rw [ite_eq_right_iff.mpr fun h => absurd h ht]
          apply Finset.sum_eq_zero; intro k hk
          have := Finset.mem_range.mp hk; simp only [f, show 2 * k + 2 ≠ t by omega, ↓reduceIte]
      have hev_flt : ((((List.range n).filter fun k => decide (k ≠ pos i)).map fun k =>
          f (⟨3 * i + 2, 3 * i + 1, 1, 1, 2 * n⟩, 2 * k + 2)).sum) =
          if t % 2 = 0 ∧ t ≤ 2 * n ∧ t ≠ 2 * pos i + 2 then
            (if 3 * i + 1 = v then (1 : ℚ) else 0) - (if 3 * i + 2 =
              v then (1 : ℚ) else 0) else 0 := by
        have hto : ((((List.range n).filter fun k => decide (k ≠ pos i)).map fun k =>
            f (⟨3 * i + 2, 3 * i + 1, 1, 1, 2 * n⟩, 2 * k + 2)).sum) =
            ∑ k ∈ (Finset.range n).filter (fun k => k ≠ pos i),
              f (⟨3 * i + 2, 3 * i + 1, 1, 1, 2 * n⟩, 2 * k + 2) := by
          have haux : ∀ (L : List ℕ) (p : ℕ → Bool) (g : ℕ → ℚ),
              ((L.filter p).map g).sum = (L.map fun k => if p k then g k else 0).sum := by
            intro L p g; induction L with
            | nil => simp
            | cons a as ih => cases h : p a <;> simp [h, ih]
          rw [haux, list_sum_range_eq_finset, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro k _; by_cases h : k ≠ pos i <;> simp [h]
        rw [hto]
        by_cases ht : t % 2 = 0 ∧ t ≤ 2 * n ∧ t ≠ 2 * pos i + 2
        · rw [ite_eq_left_iff.mpr fun h => absurd ht h]
          rw [Finset.sum_eq_single (t / 2 - 1)]
          · simp only [f, show 2 * (t / 2 - 1) + 2 = t by omega, ↓reduceIte]
          · intro k _ hne; simp only [f, show 2 * k + 2 ≠ t by omega, ↓reduceIte]
          · intro hnm
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩) hnm
        · rw [ite_eq_right_iff.mpr fun h => absurd h ht]
          apply Finset.sum_eq_zero; intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          simp only [f, show 2 * k + 2 ≠ t by omega, ↓reduceIte]
      rw [hodd_all, hodd_flt, hev_all, hev_flt]
      dsimp only [f]
      have hp_lt' := hpos_lt i hi
      by_cases hte : t = 2 * n + 1
      · subst hte
        simp only [show ¬ (2 * n + 1 < 2 * n + 1) by omega,
          show ¬ (2 * n + 1 ≤ 2 * n) by omega, and_false, false_and, ↓reduceIte, zero_add]
      · by_cases hodd : t % 2 = 1
        · by_cases h1 : t = 2 * pos i + 1
          · simp [hodd, hte, show t < 2 * n + 1 by omega, show 2 * n + 1 ≠ t by omega,
              iff_true_intro h1]
          · simp [hodd, hte, h1, show t < 2 * n + 1 by omega, show 2 * n + 1 ≠ t by omega,
              show t ≠ 2 * pos i + 2 by omega]
        · have hev : t % 2 = 0 := by omega
          by_cases h2 : t = 2 * pos i + 2
          · simp [hev, hte, show t ≤ 2 * n by omega, show 2 * n + 1 ≠ t by omega,
              show t ≠ 2 * pos i + 1 by omega, iff_true_intro h2]
          · simp [hev, hte, h2, show t ≤ 2 * n by omega, show 2 * n + 1 ≠ t by omega,
              show t ≠ 2 * pos i + 1 by omega]
    -- Evaluate the edges' contribution at time `t`:
    have hedge : ∀ e ∈ thm5CleanEdges G,
        (([(⟨3 * e.1 + 2, 3 * e.2, 1, 1, 2 * n + 1⟩,
            if pos e.1 + 1 = pos e.2 then 2 * pos e.1 + 2 else 2 * n + 1),
           (⟨3 * e.2, 3 * e.1 + 2, 1, 2 * n + 1, 2 * n + 1⟩, 2 * n +
             1)] : List (Debt × ℕ)).map f).sum =
        if pos e.1 + 1 = pos e.2 then
          if t = 2 * pos e.1 + 2 then
            (if 3 * e.2 = v then (1 : ℚ) else 0) - (if 3 * e.1 + 2 = v then (1 : ℚ) else 0)
          else if t = 2 * n + 1 then
            (if 3 * e.1 + 2 = v then (1 : ℚ) else 0) - (if 3 * e.2 = v then (1 : ℚ) else 0)
          else 0
        else 0 := by
      intro e he
      have hb := hvalid.2 e ((mem_thm5CleanEdges_iff hvalid).mp he)
      have hp1 := hpos_lt e.1 hb.1; have hp2 := hpos_lt e.2 hb.2.1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, f]
      split_ifs <;> first | omega | ring
    -- Combine gadget sum and edge sum for the 3 cases of `t`:
    simp only [paired, List.map_append, List.sum_append, hsfm]
    rw [list_sum_range_eq_finset,
      Finset.sum_congr rfl fun i hi => hgad i (Finset.mem_range.mp hi),
      List.map_congr_left hedge]
    -- Convert `thm5CleanEdges G` sum to a sum over path steps `r ∈ range (n - 1)`:
    have hedge_path : ∀ g : ℕ × ℕ → ℚ,
        (∀ e ∈ thm5CleanEdges G, pos e.1 + 1 ≠ pos e.2 → g e = 0) →
        ((thm5CleanEdges G).map g).sum =
          ∑ r ∈ Finset.range (n - 1), g (P.getD r 0, P.getD (r + 1) 0) := by
      intro g hg0
      have hnodE := thm5CleanEdges_nodup G
      rw [← List.sum_toFinset _ hnodE]
      let pathSet : Finset (ℕ × ℕ) :=
        (Finset.range (n - 1)).image fun r => (P.getD r 0, P.getD (r + 1) 0)
      have hsub : pathSet ⊆ (thm5CleanEdges G).toFinset := by
        intro e he
        simp only [pathSet, Finset.mem_image, Finset.mem_range] at he
        rcases he with ⟨r, hr, rfl⟩
        rw [List.mem_toFinset, mem_thm5CleanEdges_iff hvalid,
          List.getD_eq_getElem P 0 (by omega), List.getD_eq_getElem P 0 (by omega)]
        exact (List.isChain_iff_getElem.mp hchain) r (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        intro r1 hr1 r2 hr2 heq
        have h1 := Finset.mem_range.mp hr1; have h2 := Finset.mem_range.mp hr2
        have hfst := (Prod.mk.inj heq).1
        rw [List.getD_eq_getElem P 0 (by omega), List.getD_eq_getElem P 0 (by omega)] at hfst
        exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnod)
          (show P[(⟨r1, by omega⟩ : Fin P.length)] = P[(⟨r2, by omega⟩ : Fin P.length)] from hfst))
      · intro e he hnp
        apply hg0 e (List.mem_toFinset.mp he)
        intro hstep; apply hnp
        have hb := hvalid.2 e ((mem_thm5CleanEdges_iff hvalid).mp (List.mem_toFinset.mp he))
        have hr1 := hpos_lt e.1 hb.1; have hr2 := hpos_lt e.2 hb.2.1
        simp only [pathSet, Finset.mem_image, Finset.mem_range]
        refine ⟨pos e.1, by omega, Prod.ext ?_ ?_⟩
        · dsimp only; rw [List.getD_eq_getElem P 0 (by omega), hpos_get e.1 hb.1]
        · dsimp only
          rw [List.getD_eq_getElem P 0 (by omega),
            show P[pos e.1 + 1]'(by omega) = P[pos e.2]'(by omega) from by congr 1,
            hpos_get e.2 hb.2.1]
    rw [hedge_path _ (fun e _ hne => by simp [hne])]
    have hpos_getD : ∀ r < n, pos (P.getD r 0) = r := fun r hr => by
      rw [List.getD_eq_getElem P 0 (by omega)]; exact hpos_P r hr
    -- Case split on `t = 2*n+1`, `t % 2 = 1`, `t % 2 = 0`:
    by_cases ht_end : t = 2 * n + 1
    · -- `t = 2 * n + 1`: telescoping chain from `R_{P[n-1]}` back to `L_0`!
      subst ht_end
      have hgad_sum : (∑ i ∈ Finset.range n,
          if 2 * n + 1 = 2 * n + 1 then
            (if 3 * i = v then (1 : ℚ) else 0) - (if 3 * i + 2 = v then (1 : ℚ) else 0)
          else if 2 * n + 1 = 2 * pos i + 1 then
            (if 3 * i + 1 = v then (1 : ℚ) else 0) - (if 3 * i = v then (1 : ℚ) else 0)
          else if 2 * n + 1 = 2 * pos i + 2 then
            (if 3 * i + 2 = v then (1 : ℚ) else 0) - (if 3 * i + 1 = v then (1 : ℚ) else 0)
          else 0) =
          ∑ r ∈ Finset.range n,
            ((if 3 * P.getD r 0 = v then (1 : ℚ) else 0) -
              (if 3 * P.getD r 0 + 2 = v then (1 : ℚ) else 0)) := by
        simp only [↓reduceIte]
        refine Finset.sum_bij (fun i _ => pos i)
          (fun i hi => Finset.mem_range.mpr (hpos_lt i (Finset.mem_range.mp hi)))
          (fun i1 hi1 i2 hi2 h =>
            hpos_inj i1 (Finset.mem_range.mp hi1) i2 (Finset.mem_range.mp hi2) h)
          (fun r hr => ⟨P[r]'(by have := Finset.mem_range.mp hr; omega),
            Finset.mem_range.mpr (hP_lt r (Finset.mem_range.mp hr)),
            hpos_P r (Finset.mem_range.mp hr)⟩)
          (fun i hi => by
            have hi' := Finset.mem_range.mp hi
            have hlt := hpos_lt i hi'
            rw [List.getD_eq_getElem P 0 (by omega), hpos_get i hi'])
      have hedge_sum : (∑ r ∈ Finset.range (n - 1),
          if pos (P.getD r 0) + 1 = pos (P.getD (r + 1) 0) then
            if 2 * n + 1 = 2 * pos (P.getD r 0) + 2 then
              (if 3 * P.getD (r + 1) 0 = v then (1 : ℚ) else 0) -
                (if 3 * P.getD r 0 + 2 = v then (1 : ℚ) else 0)
            else if 2 * n + 1 = 2 * n + 1 then
              (if 3 * P.getD r 0 + 2 = v then (1 : ℚ) else 0) -
                (if 3 * P.getD (r + 1) 0 = v then (1 : ℚ) else 0)
            else 0
          else 0) =
          ∑ r ∈ Finset.range (n - 1),
            ((if 3 * P.getD r 0 + 2 = v then (1 : ℚ) else 0) -
              (if 3 * P.getD (r + 1) 0 = v then (1 : ℚ) else 0)) := by
        apply Finset.sum_congr rfl; intro r hr
        have hr' := Finset.mem_range.mp hr
        rw [hpos_getD r (by omega), hpos_getD (r + 1) (by omega)]
        simp only [show 2 * n + 1 ≠ 2 * r + 2 by omega, ↓reduceIte]
      rw [hgad_sum, hedge_sum]
      -- Telescope!
      have htel : ∀ m, 1 ≤ m →
          (∑ r ∈ Finset.range m,
            ((if 3 * P.getD r 0 = v then (1 : ℚ) else 0) -
              (if 3 * P.getD r 0 + 2 = v then (1 : ℚ) else 0))) +
          (∑ r ∈ Finset.range (m - 1),
            ((if 3 * P.getD r 0 + 2 = v then (1 : ℚ) else 0) -
              (if 3 * P.getD (r + 1) 0 = v then (1 : ℚ) else 0))) =
          (if 3 * P.getD 0 0 = v then (1 : ℚ) else 0) -
            (if 3 * P.getD (m - 1) 0 + 2 = v then (1 : ℚ) else 0) := by
        intro m hm1
        induction m with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero =>
            simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero]
            rw [Finset.range_one, Finset.sum_singleton]
          | succ k' =>
            have h1 := ih (by omega)
            simp only [Nat.add_sub_cancel] at h1 ⊢
            rw [Finset.sum_range_succ (f := fun r =>
                (if 3 * P.getD r 0 = v then (1 : ℚ) else 0) -
                (if 3 * P.getD r 0 + 2 = v then (1 : ℚ) else 0)),
              Finset.sum_range_succ (f := fun r =>
                (if 3 * P.getD r 0 + 2 = v then (1 : ℚ) else 0) -
                (if 3 * P.getD (r + 1) 0 = v then (1 : ℚ) else 0))]
            linarith
      rw [htel n hn]
      have hP0 : P.getD 0 0 = 0 := by
        rw [List.getD_eq_getElem P 0 (by omega)]
        have := hpos_get 0 (by omega); simpa [hpos_zero] using this
      simp only [hP0, mul_zero, loc, show 2 * n + 1 ≠ 0 by omega, ↓reduceIte,
        show 2 * n + 1 - 1 = 2 * n by omega, show 2 * n ≠ 0 by omega,
        show 2 * n ≠ 2 * n + 1 by omega, show (2 * n) % 2 ≠ 1 by omega,
        show ¬ (2 * n / 2 < n) by omega]
      by_cases h1 : v = 0 <;> by_cases h2 : v = 3 * P.getD (n - 1) 0 + 2 <;>
        simp [h1, h2, eq_comm]
    · by_cases hodd : t % 2 = 1
      · -- Odd `t = 2*r + 1` (`r < n`):
        set r := t / 2
        have hr : r < n := by omega
        have ht_eq : t = 2 * r + 1 := by omega
        have hgad_s : (∑ i ∈ Finset.range n,
            if t = 2 * n + 1 then
              (if 3 * i = v then (1 : ℚ) else 0) - (if 3 * i + 2 = v then (1 : ℚ) else 0)
            else if t = 2 * pos i + 1 then
              (if 3 * i + 1 = v then (1 : ℚ) else 0) - (if 3 * i = v then (1 : ℚ) else 0)
            else if t = 2 * pos i + 2 then
              (if 3 * i + 2 = v then (1 : ℚ) else 0) - (if 3 * i + 1 = v then (1 : ℚ) else 0)
            else 0) =
            (if 3 * P[r]'(by omega) + 1 = v then (1 : ℚ) else 0) -
              (if 3 * P[r]'(by omega) = v then (1 : ℚ) else 0) := by
          rw [Finset.sum_eq_single (P[r]'(by omega))]
          · rw [hpos_P r hr]; simp [ht_end, iff_true_intro ht_eq]
          · intro i hi hne
            have hlt := Finset.mem_range.mp hi
            have hne_p : pos i ≠ r := fun hp => hne (by rw [← hpos_get i hlt]; congr 1)
            simp [ht_end, show t ≠ 2 * pos i + 1 by omega, show t ≠ 2 * pos i + 2 by omega]
          · intro hnm; exact absurd (Finset.mem_range.mpr (hP_lt r hr)) hnm
        have hedge_0 : (∑ j ∈ Finset.range (n - 1),
            if pos (P.getD j 0) + 1 = pos (P.getD (j + 1) 0) then
              if t = 2 * pos (P.getD j 0) + 2 then
                (if 3 * P.getD (j + 1) 0 = v then (1 : ℚ) else 0) -
                  (if 3 * P.getD j 0 + 2 = v then (1 : ℚ) else 0)
              else if t = 2 * n + 1 then
                (if 3 * P.getD j 0 + 2 = v then (1 : ℚ) else 0) -
                  (if 3 * P.getD (j + 1) 0 = v then (1 : ℚ) else 0)
              else 0
            else 0) = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have hj' := Finset.mem_range.mp hj
          rw [hpos_getD j (by omega), hpos_getD (j + 1) (by omega)]
          simp [ht_end, show t ≠ 2 * j + 2 by omega]
        rw [hgad_s, hedge_0, add_zero]
        have hloc_t : loc t = 3 * P[r]'(by omega) + 1 := by
          simp only [loc, show t ≠ 0 by omega, ht_end, hodd, ↓reduceIte]
          rw [List.getD_eq_getElem P 0 (by omega)]
        have hloc_prev : loc (t - 1) = 3 * P[r]'(by omega) := by
          by_cases hr0 : r = 0
          · have hP0 : P[r]'(by omega) = 0 := by
              have := hpos_get 0 (by omega); simp only [hpos_zero] at this
              rw [← this]; congr 1
            simp [loc, show t - 1 = 0 by omega, hP0]
          · simp only [loc, show t - 1 ≠ 0 by omega, show t - 1 ≠ 2 * n + 1 by omega,
              show (t - 1) % 2 ≠ 1 by omega, show (t - 1) / 2 < n by omega, ↓reduceIte]
            rw [List.getD_eq_getElem P 0 (by omega)]
            have hdiv : (t - 1) / 2 = r := by omega
            simp only [hdiv]
        rw [hloc_t, hloc_prev]
        by_cases h1 : v = 3 * P[r]'(by omega) + 1 <;> by_cases h2 : v = 3 * P[r]'(by omega) <;>
          simp [h1, h2, eq_comm]
      · -- Even `t = 2*r + 2` (`r < n`):
        set r := t / 2 - 1
        have hr : r < n := by omega
        have ht_eq : t = 2 * r + 2 := by omega
        have hgad_s : (∑ i ∈ Finset.range n,
            if t = 2 * n + 1 then
              (if 3 * i = v then (1 : ℚ) else 0) - (if 3 * i + 2 = v then (1 : ℚ) else 0)
            else if t = 2 * pos i + 1 then
              (if 3 * i + 1 = v then (1 : ℚ) else 0) - (if 3 * i = v then (1 : ℚ) else 0)
            else if t = 2 * pos i + 2 then
              (if 3 * i + 2 = v then (1 : ℚ) else 0) - (if 3 * i + 1 = v then (1 : ℚ) else 0)
            else 0) =
            (if 3 * P[r]'(by omega) + 2 = v then (1 : ℚ) else 0) -
              (if 3 * P[r]'(by omega) + 1 = v then (1 : ℚ) else 0) := by
          rw [Finset.sum_eq_single (P[r]'(by omega))]
          · rw [hpos_P r hr]; simp [ht_end, show t ≠ 2 * r + 1 by omega, iff_true_intro ht_eq]
          · intro i hi hne
            have hlt := Finset.mem_range.mp hi
            have hne_p : pos i ≠ r := fun hp => hne (by rw [← hpos_get i hlt]; congr 1)
            simp [ht_end, show t ≠ 2 * pos i + 1 by omega, show t ≠ 2 * pos i + 2 by omega]
          · intro hnm; exact absurd (Finset.mem_range.mpr (hP_lt r hr)) hnm
        have hloc_prev : loc (t - 1) = 3 * P[r]'(by omega) + 1 := by
          simp only [loc, show t - 1 ≠ 0 by omega, show t - 1 ≠ 2 * n + 1 by omega,
            show (t - 1) % 2 = 1 by omega, ↓reduceIte]
          rw [List.getD_eq_getElem P 0 (by omega)]
          have hdiv : (t - 1) / 2 = r := by omega
          simp only [hdiv]
        by_cases hr1 : r + 1 < n
        · have hedge_s : (∑ j ∈ Finset.range (n - 1),
              if pos (P.getD j 0) + 1 = pos (P.getD (j + 1) 0) then
                if t = 2 * pos (P.getD j 0) + 2 then
                  (if 3 * P.getD (j + 1) 0 = v then (1 : ℚ) else 0) -
                    (if 3 * P.getD j 0 + 2 = v then (1 : ℚ) else 0)
                else if t = 2 * n + 1 then
                  (if 3 * P.getD j 0 + 2 = v then (1 : ℚ) else 0) -
                    (if 3 * P.getD (j + 1) 0 = v then (1 : ℚ) else 0)
                else 0
              else 0) =
              (if 3 * P[r + 1]'(by omega) = v then (1 : ℚ) else 0) -
                (if 3 * P[r]'(by omega) + 2 = v then (1 : ℚ) else 0) := by
            rw [Finset.sum_eq_single r]
            · rw [hpos_getD r hr, hpos_getD (r + 1) hr1, List.getD_eq_getElem P 0 (by omega),
                List.getD_eq_getElem P 0 (by omega)]
              simp [ht_eq]
            · intro j hj hne
              have hj' := Finset.mem_range.mp hj
              rw [hpos_getD j (by omega), hpos_getD (j + 1) (by omega)]
              simp [ht_end, show t ≠ 2 * j + 2 by omega]
            · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
          have hloc_t : loc t = 3 * P[r + 1]'(by omega) := by
            simp only [loc, show t ≠ 0 by omega, ht_end, hodd, show t / 2 < n by omega, ↓reduceIte]
            rw [List.getD_eq_getElem P 0 (by omega)]
            have hdiv : t / 2 = r + 1 := by omega
            simp only [hdiv]
          rw [hgad_s, hedge_s, hloc_t, hloc_prev]
          have h1' : (3 * P[r + 1]'(by omega) = v) ↔ (v = 3 * P[r + 1]'(by omega)) := eq_comm
          have h2' : (3 * P[r]'(by omega) + 1 = v) ↔ (v = 3 * P[r]'(by omega) + 1) := eq_comm
          have h3' : (3 * P[r]'(by omega) + 2 = v) ↔ (v = 3 * P[r]'(by omega) + 2) := eq_comm
          simp only [h1', h2', h3']; ring
        · have hr_last : r = n - 1 := by omega
          have hedge_0 : (∑ j ∈ Finset.range (n - 1),
              if pos (P.getD j 0) + 1 = pos (P.getD (j + 1) 0) then
                if t = 2 * pos (P.getD j 0) + 2 then
                  (if 3 * P.getD (j + 1) 0 = v then (1 : ℚ) else 0) -
                    (if 3 * P.getD j 0 + 2 = v then (1 : ℚ) else 0)
                else if t = 2 * n + 1 then
                  (if 3 * P.getD j 0 + 2 = v then (1 : ℚ) else 0) -
                    (if 3 * P.getD (j + 1) 0 = v then (1 : ℚ) else 0)
                else 0
              else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j hj
            have hj' := Finset.mem_range.mp hj
            rw [hpos_getD j (by omega), hpos_getD (j + 1) (by omega)]
            simp [ht_end, show t ≠ 2 * j + 2 by omega]
          have hloc_t : loc t = 3 * P[r]'(by omega) + 2 := by
            simp only [loc, show t ≠ 0 by omega, ht_end, hodd, show ¬ (t / 2 < n) by omega,
              ↓reduceIte]
            rw [List.getD_eq_getElem P 0 (by omega)]
            simp [hr_last]
          rw [hgad_s, hedge_0, add_zero, hloc_t, hloc_prev]
          by_cases h1 : v = 3 * P[r]'(by omega) + 2 <;>
            by_cases h2 : v = 3 * P[r]'(by omega) + 1 <;>
            simp [h1, h2, eq_comm]
  -- By induction on `t`, `I.cash σ v t = if v = loc t then 1 else 0`!
  have hcash_loc : ∀ v < 3 * n, ∀ t ≤ 2 * n + 1,
      I.cash σ v t = if v = loc t then 1 else 0 := by
    intro v hv t ht
    induction t with
    | zero =>
      rw [IDMInstance.cash_zero]
      cases v with
      | zero => simp [I, thm5RedCore_eq, IDMInstance.initAsset_eq, loc]
      | succ k => simp [I, thm5RedCore_eq, IDMInstance.initAsset_eq, loc]
    | succ t ih =>
      rw [IDMInstance.cash_succ, ih (by omega), sub_eq_add_neg, add_assoc, ← sub_eq_add_neg,
        hnet_loc v hv (t + 1) (by omega) ht]
      simp
  -- Verify `IsPerfectSchedule .AoN σ`:
  refine ⟨hwf, σ, ?_⟩
  rw [IDMInstance.IsPerfectSchedule_eq, IDMInstance.isPerfectScheduleWithBailout_iff]
  have hpaid : ∀ e : Fin I.debts.length, ∀ t ≤ 2 * n + 1,
      IDMInstance.paidBy σ e.1 t = if allTimes.getD e.1 0 ≤ t then 1 else 0 := by
    intro e t ht
    have htb := ht_bounds e
    have hst : 1 ≤ I.debts[e].start := (hwf.2 _ (List.getElem_mem e.2)).2.2.2.1
    dsimp only [IDMInstance.paidBy_eq]
    by_cases hle : allTimes.getD e.1 0 ≤ t
    · rw [ite_eq_left_iff.mpr fun h => absurd hle h]
      rw [Finset.sum_eq_single (allTimes.getD e.1 0)]
      · simp only [σ, ↓reduceIte]
      · intro τ _ hne; simp only [σ, hne, ↓reduceIte]
      · intro hnm; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hle⟩) hnm
    · rw [ite_eq_right_iff.mpr fun h => absurd h hle]
      apply Finset.sum_eq_zero; intro τ hτ
      have hτ2 := (Finset.mem_Icc.mp hτ).2
      simp only [σ, show τ ≠ allTimes.getD e.1 0 by omega, ↓reduceIte]
  have hunitE : ∀ e : Fin I.debts.length, (I.debts[e].amount : ℚ) = 1 := fun e => by
    exact_mod_cast thm5RedCore_unit _ (List.getElem_mem e.2)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro e t _ _; rw [hunitE e]; dsimp only [σ]; split_ifs <;> simp
  · intro v hv t ht
    change 0 ≤ I.cash σ v t
    rw [hcash_loc v hv t (by omega)]; split_ifs <;> norm_num
  · intro e
    rw [IDMInstance.totalPaid_eq, hlife, hpaid e _ le_rfl, hunitE e]
    split_ifs <;> norm_num
  · intro e t _ hlt
    have htb := ht_bounds e
    simp only [σ, show t ≠ allTimes.getD e.1 0 by omega, ↓reduceIte]
  · intro v _ t ⟨_, htT, e, _, ⟨hdt, _, hov⟩, _⟩
    rw [hlife] at htT
    rw [hpaid e t htT, hunitE e] at hov
    have htb := ht_bounds e
    simp only [show allTimes.getD e.1 0 ≤ t by omega, ↓reduceIte] at hov
    norm_num at hov
  · intro e
    have hdl : I.debts[e].deadline ≤ 2 * n + 1 :=
      hlife ▸ I.le_lifetime_of_mem (List.getElem_mem e.2)
    rw [hpaid e _ hdl, hunitE e]
    simp only [(ht_bounds e).2, ↓reduceIte]

private lemma thm5Red_mem_iff {variant : PaymentVariant} (hvar : variant = .AoN ∨ variant = .PP)
    (G : SourcedDigraph) :
    thm5Red G ∈ (PerfectScheduling variant ∩ {I | I.totalInitAssets = 1}) ↔
      G ∈ SourcedDirHamPath := by
  dsimp only [thm5Red_eq]
  by_cases hval : G.IsValid
  · have hbt : sourcedDigraphValidBool G = true :=
      (sourcedDigraphValidBool_eq_true_iff G).mpr hval
    simp only [hbt, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq,
      thm5RedCore_totalInitAssets, and_true]
    have haon_pp :
        thm5RedCore G ∈ PerfectScheduling .AoN ↔ thm5RedCore G ∈ PerfectScheduling .PP := by
      constructor
      · rintro ⟨hwf, σ, hval', hno⟩
        exact ⟨hwf, σ,
          (IDMInstance.isValidSchedule_aon_iff_pp_of_unit thm5RedCore_unit).mp hval', hno⟩
      · rintro ⟨hwf, σ, hval', hno⟩
        exact ⟨hwf, σ,
          (IDMInstance.isValidSchedule_aon_iff_pp_of_unit thm5RedCore_unit).mpr hval', hno⟩
    rcases hvar with rfl | rfl
    · exact ⟨fun h => thm5RedCore_sound hval (haon_pp.mp h), fun h => thm5RedCore_complete h⟩
    · exact ⟨fun h => thm5RedCore_sound hval h, fun h => haon_pp.mp (thm5RedCore_complete h)⟩
  · have hbf : sourcedDigraphValidBool G = false :=
      Bool.eq_false_iff.mpr fun h => hval ((sourcedDigraphValidBool_eq_true_iff G).mp h)
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq,
      thm5NoInstance_totalInitAssets, and_true]
    exact ⟨fun h => absurd h (thm5NoInstance_not_perfect variant), fun h => absurd h.1 hval⟩

private lemma computableInPolyTime_sourcedDigraphValidBool :
    ComputableInPolyTime sourcedDigraphValidBool encSourcedDigraph encBool := by
  change ComputableInPolyTime (fun G => sourcedDigraphValidBool G) encSourcedDigraph encBool
  dsimp only [sourcedDigraphValidBool_eq]
  have hall : ComputableInPolyTime
      (fun G : SourcedDigraph => G.edges.all fun e =>
        decide (e.1 < G.numNodes ∧ e.2 < G.numNodes ∧ e.1 ≠ e.2))
      encSourcedDigraph encBool := by
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    have hnv : ComputableInPolyTime (fun p : SourcedDigraph × (ℕ × ℕ) => p.1.numNodes)
        (encPair encSourcedDigraph (encPair encNat encNat)) encNat :=
      unary_to_binary.comp (by fun_prop)
    fun_prop
  fun_prop

private lemma computableInPolyTime_thm5CleanEdges :
    ComputableInPolyTime thm5CleanEdges encSourcedDigraph
      (encList (encPair encUnary encUnary)) := by
  change ComputableInPolyTime (fun G => thm5CleanEdges G) encSourcedDigraph
    (encList (encPair encUnary encUnary))
  dsimp only [thm5CleanEdges_eq]
  refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
  have hflt : ComputableInPolyTime
      (fun p : SourcedDigraph × ℕ => (List.range p.1.numNodes).filter fun v =>
        decide (p.2 ≠ v) && p.1.edges.any fun e => decide (e.1 = p.2 ∧ e.2 = v))
      (encPair encSourcedDigraph encUnary) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    have hany : ComputableInPolyTime
        (fun q : (SourcedDigraph × ℕ) × ℕ =>
          q.1.1.edges.any fun e => decide (e.1 = q.1.2 ∧ e.2 = q.2))
        (encPair (encPair encSourcedDigraph encUnary) encUnary) encBool := by
      refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
      have hu : ComputableInPolyTime
          (fun r : ((SourcedDigraph × ℕ) × ℕ) × (ℕ × ℕ) => r.1.1.2)
          (encPair (encPair (encPair encSourcedDigraph encUnary) encUnary)
            (encPair encNat encNat))
          encNat := unary_to_binary.comp (by fun_prop)
      have hv : ComputableInPolyTime
          (fun r : ((SourcedDigraph × ℕ) × ℕ) × (ℕ × ℕ) => r.1.2)
          (encPair (encPair (encPair encSourcedDigraph encUnary) encUnary)
            (encPair encNat encNat))
          encNat := unary_to_binary.comp (by fun_prop)
      fun_prop
    fun_prop
  refine ComputableInPolyTime.mapWithInput hflt ?_
  fun_prop

private lemma computableInPolyTime_thm5GadgetDebts :
    ComputableInPolyTime
      (fun p : SourcedDigraph × ℕ => thm5GadgetDebts p.1.numNodes p.2)
      (encPair encSourcedDigraph encUnary) (encList encDebt) := by
  dsimp only [thm5GadgetDebts_eq]
  have hnG : ComputableInPolyTime SourcedDigraph.numNodes encSourcedDigraph encUnary := by fun_prop
  have hnU : ComputableInPolyTime (fun p : SourcedDigraph × ℕ => p.1.numNodes)
      (encPair encSourcedDigraph encUnary) encUnary := hnG.comp (fst encSourcedDigraph encUnary)
  have hiU : ComputableInPolyTime (fun p : SourcedDigraph × ℕ => p.2)
      (encPair encSourcedDigraph encUnary) encUnary := snd encSourcedDigraph encUnary
  have hc30 : ComputableInPolyTime (fun p : SourcedDigraph × ℕ => 3 * p.2)
      (encPair encSourcedDigraph encUnary) encNat :=
    unary_to_binary.comp
      ((show ComputableInPolyTime (fun x : ℕ => 3 * x) encUnary encUnary by fun_prop).comp hiU)
  have hc31 : ComputableInPolyTime (fun p : SourcedDigraph × ℕ => 3 * p.2 + 1)
      (encPair encSourcedDigraph encUnary) encNat :=
    unary_to_binary.comp
      ((show ComputableInPolyTime (fun x : ℕ => 3 * x + 1) encUnary encUnary by fun_prop).comp hiU)
  have hc32 : ComputableInPolyTime (fun p : SourcedDigraph × ℕ => 3 * p.2 + 2)
      (encPair encSourcedDigraph encUnary) encNat :=
    unary_to_binary.comp
      ((show ComputableInPolyTime (fun x : ℕ => 3 * x + 2) encUnary encUnary by fun_prop).comp hiU)
  have hc2n : ComputableInPolyTime (fun p : SourcedDigraph × ℕ => 2 * p.1.numNodes)
      (encPair encSourcedDigraph encUnary) encNat :=
    unary_to_binary.comp
      ((show ComputableInPolyTime (fun x : ℕ => 2 * x) encUnary encUnary by fun_prop).comp hnU)
  have hc2n1 : ComputableInPolyTime (fun p : SourcedDigraph × ℕ => 2 * p.1.numNodes + 1)
      (encPair encSourcedDigraph encUnary) encNat :=
    unary_to_binary.comp
      ((show ComputableInPolyTime (fun x : ℕ => 2 * x + 1) encUnary encUnary by fun_prop).comp hnU)
  have hcnt : ComputableInPolyTime (fun p : SourcedDigraph × ℕ => p.1.numNodes - 1)
      (encPair encSourcedDigraph encUnary) encUnary :=
    (show ComputableInPolyTime (fun x : ℕ => x - 1) encUnary encUnary by fun_prop).comp hnU
  have hrng : ComputableInPolyTime (fun p : SourcedDigraph × ℕ => List.range p.1.numNodes)
      (encPair encSourcedDigraph encUnary) (encList encUnary) :=
    (show ComputableInPolyTime List.range encUnary (encList encUnary) by fun_prop).comp hnU
  have h1 : ComputableInPolyTime
      (fun p : SourcedDigraph × ℕ =>
        (List.range p.1.numNodes).map fun k =>
          (⟨3 * p.2, 3 * p.2 + 1, 1, 2 * k + 1, 2 * k + 1⟩ : Debt))
      (encPair encSourcedDigraph encUnary) (encList encDebt) := by
    refine ComputableInPolyTime.mapWithInput hrng ?_
    have ha := hc30.comp (fst (encPair encSourcedDigraph encUnary) encUnary)
    have hb := hc31.comp (fst (encPair encSourcedDigraph encUnary) encUnary)
    dsimp only [Function.comp_def] at ha hb
    have hk : ComputableInPolyTime (fun q : (SourcedDigraph × ℕ) × ℕ => q.2)
        (encPair (encPair encSourcedDigraph encUnary) encUnary) encUnary := snd _ _
    have ht : ComputableInPolyTime (fun q : (SourcedDigraph × ℕ) × ℕ => 2 * q.2 + 1)
        (encPair (encPair encSourcedDigraph encUnary) encUnary) encNat :=
      unary_to_binary.comp
        ((show ComputableInPolyTime (fun x : ℕ => 2 * x + 1) encUnary encUnary by fun_prop).comp hk)
    exact encDebt_mk_polyTime ha hb (const 1) ht ht
  have h2 : ComputableInPolyTime
      (fun p : SourcedDigraph × ℕ =>
        List.replicate (p.1.numNodes - 1) (⟨3 * p.2 + 1, 3 * p.2, 1, 1, 2 * p.1.numNodes⟩ : Debt))
      (encPair encSourcedDigraph encUnary) (encList encDebt) :=
    ComputableInPolyTime.replicate hcnt (encDebt_mk_polyTime hc31 hc30 (const 1) (const 1) hc2n)
  have h3 : ComputableInPolyTime
      (fun p : SourcedDigraph × ℕ =>
        (List.range p.1.numNodes).map fun k =>
          (⟨3 * p.2 + 1, 3 * p.2 + 2, 1, 2 * k + 2, 2 * k + 2⟩ : Debt))
      (encPair encSourcedDigraph encUnary) (encList encDebt) := by
    refine ComputableInPolyTime.mapWithInput hrng ?_
    have ha := hc31.comp (fst (encPair encSourcedDigraph encUnary) encUnary)
    have hb := hc32.comp (fst (encPair encSourcedDigraph encUnary) encUnary)
    dsimp only [Function.comp_def] at ha hb
    have hk : ComputableInPolyTime (fun q : (SourcedDigraph × ℕ) × ℕ => q.2)
        (encPair (encPair encSourcedDigraph encUnary) encUnary) encUnary := snd _ _
    have ht : ComputableInPolyTime (fun q : (SourcedDigraph × ℕ) × ℕ => 2 * q.2 + 2)
        (encPair (encPair encSourcedDigraph encUnary) encUnary) encNat :=
      unary_to_binary.comp
        ((show ComputableInPolyTime (fun x : ℕ => 2 * x + 2) encUnary encUnary by fun_prop).comp hk)
    exact encDebt_mk_polyTime ha hb (const 1) ht ht
  have h4 : ComputableInPolyTime
      (fun p : SourcedDigraph × ℕ =>
        List.replicate (p.1.numNodes - 1)
          (⟨3 * p.2 + 2, 3 * p.2 + 1, 1, 1, 2 * p.1.numNodes⟩ : Debt))
      (encPair encSourcedDigraph encUnary) (encList encDebt) :=
    ComputableInPolyTime.replicate hcnt (encDebt_mk_polyTime hc32 hc31 (const 1) (const 1) hc2n)
  have h5l : ComputableInPolyTime
      (fun p : SourcedDigraph × ℕ =>
        [(⟨3 * p.2 + 2, 3 * p.2, 1, 2 * p.1.numNodes + 1, 2 * p.1.numNodes + 1⟩ : Debt)])
      (encPair encSourcedDigraph encUnary) (encList encDebt) := by
    have h := (ComputableInPolyTime.cons encDebt).comp
      ((encDebt_mk_polyTime hc32 hc30 (const 1) hc2n1 hc2n1).prod (const ([] : List Debt)))
    dsimp only [Function.comp_def] at h; exact h
  exact (((h1.listAppend' h2).listAppend' h3).listAppend' h4).listAppend' h5l

private lemma computableInPolyTime_thm5EdgeDebts :
    ComputableInPolyTime
      (fun G : SourcedDigraph =>
        (thm5CleanEdges G).flatMap fun e =>
          [(⟨3 * e.1 + 2, 3 * e.2, 1, 1, 2 * G.numNodes + 1⟩ : Debt),
           ⟨3 * e.2, 3 * e.1 + 2, 1, 2 * G.numNodes + 1, 2 * G.numNodes + 1⟩])
      encSourcedDigraph (encList encDebt) := by
  refine ComputableInPolyTime.flatMapWithInput computableInPolyTime_thm5CleanEdges ?_
  have hnG : ComputableInPolyTime SourcedDigraph.numNodes encSourcedDigraph encUnary := by fun_prop
  have hnU : ComputableInPolyTime (fun p : SourcedDigraph × (ℕ × ℕ) => p.1.numNodes)
      (encPair encSourcedDigraph (encPair encUnary encUnary)) encUnary := hnG.comp (fst _ _)
  have he1 : ComputableInPolyTime (fun p : SourcedDigraph × (ℕ × ℕ) => p.2.1)
      (encPair encSourcedDigraph (encPair encUnary encUnary)) encUnary := (fst _ _).comp (snd _ _)
  have he2 : ComputableInPolyTime (fun p : SourcedDigraph × (ℕ × ℕ) => p.2.2)
      (encPair encSourcedDigraph (encPair encUnary encUnary)) encUnary := (snd _ _).comp (snd _ _)
  have ha : ComputableInPolyTime (fun p : SourcedDigraph × (ℕ × ℕ) => 3 * p.2.1 + 2)
      (encPair encSourcedDigraph (encPair encUnary encUnary)) encNat :=
    unary_to_binary.comp
      ((show ComputableInPolyTime (fun x : ℕ => 3 * x + 2) encUnary encUnary by fun_prop).comp he1)
  have hb : ComputableInPolyTime (fun p : SourcedDigraph × (ℕ × ℕ) => 3 * p.2.2)
      (encPair encSourcedDigraph (encPair encUnary encUnary)) encNat :=
    unary_to_binary.comp
      ((show ComputableInPolyTime (fun x : ℕ => 3 * x) encUnary encUnary by fun_prop).comp he2)
  have ht : ComputableInPolyTime (fun p : SourcedDigraph × (ℕ × ℕ) => 2 * p.1.numNodes + 1)
      (encPair encSourcedDigraph (encPair encUnary encUnary)) encNat :=
    unary_to_binary.comp
      ((show ComputableInPolyTime (fun x : ℕ => 2 * x + 1) encUnary encUnary by fun_prop).comp hnU)
  have hd1 := encDebt_mk_polyTime ha hb (const 1) (const 1) ht
  have hd2 := encDebt_mk_polyTime hb ha (const 1) ht ht
  have hl2 : ComputableInPolyTime
      (fun p : SourcedDigraph × (ℕ × ℕ) =>
        [(⟨3 * p.2.2, 3 * p.2.1 + 2, 1, 2 * p.1.numNodes + 1, 2 * p.1.numNodes + 1⟩ : Debt)])
      (encPair encSourcedDigraph (encPair encUnary encUnary)) (encList encDebt) := by
    have h := (ComputableInPolyTime.cons encDebt).comp (hd2.prod (const ([] : List Debt)))
    dsimp only [Function.comp_def] at h; exact h
  have h := (ComputableInPolyTime.cons encDebt).comp (hd1.prod hl2)
  dsimp only [Function.comp_def] at h; exact h

private theorem computableInPolyTime_thm5Red :
    ComputableInPolyTime thm5Red encSourcedDigraph encIDM := by
  have hgad : ComputableInPolyTime
      (fun G : SourcedDigraph => (List.range G.numNodes).flatMap (thm5GadgetDebts G.numNodes))
      encSourcedDigraph (encList encDebt) :=
    ComputableInPolyTime.flatMapWithInput (by fun_prop) computableInPolyTime_thm5GadgetDebts
  have hnum : ComputableInPolyTime (fun G : SourcedDigraph => 3 * G.numNodes)
      encSourcedDigraph encNat := unary_to_binary.comp (by fun_prop)
  have hass : ComputableInPolyTime
      (fun G : SourcedDigraph => (1 : ℕ) :: List.replicate (3 * G.numNodes - 1) 0)
      encSourcedDigraph (encList encNat) := by
    have hcnt : ComputableInPolyTime (fun G : SourcedDigraph => 3 * G.numNodes - 1)
        encSourcedDigraph encUnary := by fun_prop
    have hrep : ComputableInPolyTime
        (fun G : SourcedDigraph => List.replicate (3 * G.numNodes - 1) 0)
        encSourcedDigraph (encList encNat) :=
      ComputableInPolyTime.replicate hcnt (const 0)
    exact (ComputableInPolyTime.cons encNat).comp ((const 1).prod hrep)
  have hcore : ComputableInPolyTime thm5RedCore encSourcedDigraph encIDM := by
    change ComputableInPolyTime (fun G => thm5RedCore G) encSourcedDigraph encIDM
    dsimp only [thm5RedCore_eq]
    exact encIDM_mk_polyTime hnum (hgad.listAppend' computableInPolyTime_thm5EdgeDebts) hass
  have hval := computableInPolyTime_sourcedDigraphValidBool
  change ComputableInPolyTime (fun G => thm5Red G) encSourcedDigraph encIDM
  dsimp only [thm5Red_eq]; fun_prop

/-- **Theorem 5** (`thm:perfschedhampath`, `tcs_idm.tex:1347-1448`):
`PerfectScheduling` is NP-complete in both `AoN` and `PP` even when the total initial external
assets across all banks equal `1`. -/
theorem theorem5_perfectScheduling_unitTotalAssets_npComplete
    {variant : PaymentVariant} (hvar : variant = .AoN ∨ variant = .PP) :
    NPComplete encIDM (PerfectScheduling variant ∩ {I | I.totalInitAssets = 1}) := by
  constructor
  · obtain ⟨p, V, hV, hmem⟩ := perfectScheduling_mem_NP variant
    have hsum : ComputableInPolyTime (fun I : IDMInstance => I.initAssets.sum) encIDM encNat :=
      ComputableInPolyTime.binary_sum.comp (encIDM_initAssets_polyTime (by fun_prop))
    have hc : ComputableInPolyTime (fun I : IDMInstance => decide (I.totalInitAssets = 1))
        encIDM encBool := by
      dsimp only [IDMInstance.totalInitAssets_eq]
      exact (show ComputableInPolyTime (fun n : ℕ => decide (n = 1))
        encNat encBool by fun_prop).comp hsum
    have hV' : ComputableInPolyTime
        (fun x : IDMInstance × List Bool => decide (x.1.totalInitAssets = 1) && V x)
        (encPair encIDM encBits) encBool :=
      ((hc.comp (fst encIDM encBits)).prod hV).trans
        (show ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
          (encPair encBool encBool) encBool by fun_prop)
    refine ⟨p, _, hV', ?_⟩
    intro I
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq, hmem I]
    exact ⟨fun ⟨⟨w, hwl, hVw⟩, h1⟩ => ⟨w, hwl, h1, hVw⟩,
      fun ⟨w, hwl, h1, hVw⟩ => ⟨⟨w, hwl, hVw⟩, h1⟩⟩
  · exact sourcedDirHamPath_npHard.trans
      ⟨thm5Red, computableInPolyTime_thm5Red, fun G => (thm5Red_mem_iff hvar G).symm⟩

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness for Theorem 5: `fig2Instance` is a YES-instance with
`totalInitAssets = 1`. -/
theorem theorem5_nonvacuous (variant : PaymentVariant) :
    fig2Instance ∈ (PerfectScheduling variant ∩ {I | I.totalInitAssets = 1}) :=
  ⟨fig2Instance_perfect_all variant, by decide⟩

end Papers.arxiv_2403_02198
