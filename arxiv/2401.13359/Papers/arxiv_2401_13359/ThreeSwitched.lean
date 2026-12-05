module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Kutner, Iain A. Stewart,
   "Reconfigurable routing in data center networks", arXiv:2401.13359,
   https://arxiv.org/abs/2401.13359, DOI: https://doi.org/10.1016/j.tcs.2025.115154. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13359.ThreeSwitchedBackward
import Papers.arxiv_2401_13359.TwoSwitchedDefs
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Reduction
import Mathlib.Data.List.GetD

/-!
# NP-Completeness of 3-Switched RRP on Any Polynomial Family (Theorem 10)

This module completes the proof of **Theorem 10** (`thm:3switchedRRP`) of Kutner and Stewart,
*Reconfigurable routing in data center networks* (`arXiv:2401.13359`, `IAIN-SAND-Jan-18.tex`).

## Main results

* `Papers.arxiv_2401_13359.theorem_3switchedRRP`: `NP`-completeness of `RRP(Δ_S = 3, σ)`
  restricted to any polynomial family `ℋ` with `μ ∈ Θ(1 / log n)` (`thm:3switchedRRP`).
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

private lemma ts_clause_elem_lt {x : RXC3Instance} (hWF : x.IsWellFormed) :
    ∀ j < 3 * x.n, ∀ r < 3, (x.clauses.getD j []).getD r 0 < 3 * x.n := by
  intro j hj r hr
  have hc := hWF.2.2.2.1 (x.clauses.getD j [])
    (ths_getD_mem_of_lt (d := []) (by rw [hWF.2.1]; exact hj))
  exact hc.2.2 _ (ths_getD_mem_of_lt (d := 0) (by rw [hc.1]; exact hr))

/-- `tsEdgesDoublePrime x d` has no duplicate directed edges when `x` is well-formed. -/
private theorem ts_forward_nd_E'' {x : RXC3Instance} (hWF : x.IsWellFormed) (hn1024 : 1024 ≤ x.n) :
    (tsEdgesDoublePrime x (x.n - 1).bits.length).Nodup := by
  set n := x.n
  set d := (n - 1).bits.length
  have hpow_bds : n ≤ 2 ^ d ∧ 2 ^ d < 2 * n := two_pow_clog2_bounds (by omega : 2 ≤ n)
  have hcl_lt := ts_clause_elem_lt hWF
  simp only [tsEdgesDoublePrime_eq]
  have hdisj_of_ne : ∀ (A B : List (ℕ × ℕ)), A.Nodup → B.Nodup →
    (∀ a ∈ A, ∀ b ∈ B, a ≠ b) → (A ++ B).Nodup :=
    fun A B hA hB h => List.nodup_append.mpr ⟨hA, hB, h⟩
  have h1 : ((List.range (2 ^ d - 1)).flatMap fun k => [(tsTreeNode (k +
    1), tsTreeNode (2 * (k + 1))), (tsTreeNode (k + 1), tsTreeNode (2 * (k + 1) +
      1))]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun k _ => (by simp [tsTreeNode_eq]; omega),
      List.nodup_range.pairwise_of_forall_ne fun k1 _ k2 _ hne p hp1 hp2 => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;> have :=
      (Prod.mk.inj h).1 <;> simp only [tsTreeNode_eq] at this <;> omega
  have h2 : ((List.range (3 * n)).flatMap fun j => [(tsClauseNode d n j 0,
    tsClauseNode d n j 1), (tsClauseNode d n j 1, tsClauseNode d n j 2)]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => by simp [tsClauseNode_eq],
      List.nodup_range.pairwise_of_forall_ne fun j1 _ j2 _ hne p hp1 hp2 => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;> have :=
      (Prod.mk.inj h).1 <;> simp only [tsClauseNode_eq] at this <;> omega
  have h3 : ((List.range (3 * n)).flatMap fun j =>
      let c := x.clauses.getD j []
      [(tsClauseNode d n j 0, tsElemNode d (c.getD 0 0)),
       (tsClauseNode d n j 2, tsElemNode d (c.getD 1 0)),
       (tsClauseNode d n j 2, tsElemNode d (c.getD 2 0))]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j hj => ?_,
      List.nodup_range.pairwise_of_forall_ne fun j1 _ j2 _ hne p hp1 hp2 => ?_⟩
    · rw [List.mem_range] at hj
      have hc := hWF.2.2.2.1 (x.clauses.getD j [])
        (ths_getD_mem_of_lt (d := []) (by rw [hWF.2.1]; exact hj))
      have h12 : (x.clauses.getD j []).getD 1 0 ≠ (x.clauses.getD j []).getD 2 0 := by
        have hlen_c := hc.1
        have h1' : 1 < (x.clauses.getD j []).length := by omega
        have h2' : 2 < (x.clauses.getD j []).length := by omega
        intro heq
        rw [List.getD_eq_getElem _ _ h1', List.getD_eq_getElem _ _ h2'] at heq
        have h12' : (1 : ℕ) = 2 := congrArg Fin.val
          ((List.nodup_iff_injective_getElem.mp hc.2.1)
            (a₁ := ⟨1, h1'⟩) (a₂ := ⟨2, h2'⟩) heq)
        omega
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_false_eq_true, Prod.mk.injEq, List.nodup_nil, and_true]
      refine ⟨by rintro (h | h) <;> (have := h.1; simp only [tsClauseNode_eq] at this; omega),
        fun h => h12 (by have := h.2; simp only [tsElemNode_eq] at this; omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
      rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with h | h | h <;> have :=
        (Prod.mk.inj h).1 <;> simp only [tsClauseNode_eq] at this <;> omega
  have h4 : ((List.range (4 * n +
    1)).flatMap fun g => [(tsGreyTarget d n g, tsGreyGad d n g 0), (tsGreyGad d n g 0,
      tsGreyGad d n g 1), (tsGreyGad d n g 0, tsGreyGad d n g 4), (tsGreyGad d n g 1,
        tsGreyGad d n g 2), (tsGreyGad d n g 1, tsGreyGad d n g 3), (tsGreyGad d n g 4,
          tsGreyGad d n g 2), (tsGreyGad d n g 4, tsGreyGad d n g 3),
            (tsGreyGad d n g 2, tsGreyGad d n g 3)]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun g _ => by
        simp [tsGreyGad_eq, tsGreyTarget_eq, tsLeafNode_eq, tsTreeNode_eq, tsClauseNode_eq],
      List.nodup_range.pairwise_of_forall_ne fun g1 _ g2 _ hne p hp1 hp2 => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    rcases hp1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hp2 with h | h | h | h | h | h | h | h <;>
      first
      | (have := (Prod.mk.inj h).1; simp only [tsGreyGad_eq] at this; omega)
      | (have := (Prod.mk.inj h).2; simp only [tsGreyGad_eq] at this; omega)
  have h5 : ((List.range (2 ^ d - n)).flatMap fun w => [(tsLeafNode d (n +
    w), tsWhiteGad d n w 0), (tsLeafNode d (n +
      w), tsWhiteGad d n w 3), (tsWhiteGad d n w 0, tsWhiteGad d n w 1),
        (tsWhiteGad d n w 0, tsWhiteGad d n w 2), (tsWhiteGad d n w 3,
          tsWhiteGad d n w 1), (tsWhiteGad d n w 3, tsWhiteGad d n w 2),
            (tsWhiteGad d n w 1, tsWhiteGad d n w 2)]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun w _ => by simp [tsWhiteGad_eq, tsLeafNode_eq, tsTreeNode_eq],
      List.nodup_range.pairwise_of_forall_ne fun w1 _ w2 _ hne p hp1 hp2 => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    rcases hp1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hp2 with h | h | h | h | h | h | h <;>
      first
      | (have := (Prod.mk.inj h).1; simp only [tsWhiteGad_eq] at this; omega)
      | (have := (Prod.mk.inj h).2; simp only [tsWhiteGad_eq] at this; omega)
  refine hdisj_of_ne _ _ (hdisj_of_ne _ _ (hdisj_of_ne _ _ (hdisj_of_ne _ _ h1 h2 ?_)
    h3 ?_) h4 ?_) h5 ?_
  · intro a ha b hb; simp only [List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at ha hb
    obtain ⟨k, hk, rfl | rfl⟩ := ha <;> obtain ⟨j, hj, rfl | rfl⟩ := hb <;>
      (intro h; have := (Prod.mk.inj h).1;
       simp only [tsTreeNode_eq, tsClauseNode_eq] at this; omega)
  · intro a ha b hb; simp only [List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at ha hb
    obtain ⟨j2, hj2, rfl | rfl | rfl⟩ := hb
    all_goals
      have h0 := hcl_lt j2 hj2 0 (by omega)
      have h1' := hcl_lt j2 hj2 1 (by omega)
      have h2' := hcl_lt j2 hj2 2 (by omega)
      rcases ha with ⟨k, hk, rfl | rfl⟩ | ⟨j1, hj1, rfl | rfl⟩ <;>
        (intro h; have := (Prod.mk.inj h).2;
         simp only [tsTreeNode_eq, tsClauseNode_eq, tsElemNode_eq] at this; omega)
  · intro a ha b hb; simp only [List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at ha hb
    obtain ⟨g, hg, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ := hb
    all_goals
      rcases ha with (⟨k, hk, rfl | rfl⟩ | ⟨j, hj, rfl | rfl⟩) | ⟨j, hj, rfl | rfl | rfl⟩ <;>
        (try (have := hcl_lt j hj 0 (by omega); have := hcl_lt j hj 1 (by omega);
              have := hcl_lt j hj 2 (by omega));
         intro h; have := (Prod.mk.inj h).2;
         simp only [tsTreeNode_eq, tsClauseNode_eq, tsElemNode_eq, tsGreyGad_eq] at this; omega)
  · intro a ha b hb; simp only [List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at ha hb
    obtain ⟨w, hw, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ := hb
    all_goals
      rcases ha with ((⟨k, hk, rfl | rfl⟩ | ⟨j, hj, rfl | rfl⟩) | ⟨j, hj, rfl | rfl | rfl⟩) |
        ⟨g, hg, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
        (try (have := hcl_lt j hj 0 (by omega); have := hcl_lt j hj 1 (by omega);
              have := hcl_lt j hj 2 (by omega));
         intro h; have := (Prod.mk.inj h).2;
         simp only [tsTreeNode_eq, tsClauseNode_eq, tsElemNode_eq, tsGreyGad_eq,
           tsWhiteGad_eq] at this; omega)

/-- Degree bound on every vertex in `tsEdgesDoublePrime x d` (`≤ 2` on `l_0..l_{n-1}` and
`v_0..v_{3n-1}`, `≤ 3` everywhere). -/
private theorem ts_forward_E''_deg {x : RXC3Instance} (hWF : x.IsWellFormed)
    (hn1024 : 1024 ≤ x.n) (v : ℕ) :
    let n := x.n
    let d := (n - 1).bits.length
    ((tsEdgesDoublePrime x d).filter fun e => decide (e.1 = v ∨ e.2 = v)).length ≤
      if (∃ k < n, v = tsLeafNode d k) ∨ (∃ j < 3 * n, v = tsClauseNode d n j 1) then 2
      else 3 := by
  intro n d
  classical
  have hpow_bds : n ≤ 2 ^ d ∧ 2 ^ d < 2 * n := two_pow_clog2_bounds (by omega : 2 ≤ n)
  have hd10 : 10 ≤ d := by
    by_contra hlt; push Not at hlt
    have : 2 ^ d ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  set E'' := tsEdgesDoublePrime x d
  -- Split `E''` into its 5 sublists and bound each!
  simp only [E'', tsEdgesDoublePrime_eq, List.filter_append, List.length_append]
  -- Tree edges incident to `v`: `≤ 3` for `2 ≤ t < 2^d`, `≤ 2` for `t = 1`, `≤ 1` for
  -- leaves, `0` outside tree!
  -- Clause-path edges incident to `v`: `≤ 2` for `v_j`, `≤ 1` for `u_j, w_j`, `0`
  -- elsewhere!
  -- Elem-clause edges incident to `v`: `≤ 3` for `x_i`, `≤ 2` for `w_j`, `≤ 1` for
  -- `u_j`, `0` elsewhere!
  -- Grey gadget edges incident to `v`: `≤ 1` for grey nodes, `≤ 3` for grey gadget
  -- nodes, `0` elsewhere!
  -- White gadget edges incident to `v`: `≤ 2` for white leaves, `≤ 3` for white gadget
  -- nodes, `0` elsewhere!
  -- Helper to bound `((List.range m).flatMap f).filter p` by `∑ i < m, ((f i).filter
  -- p).length`!
  have hflat : ∀ (m : ℕ) (f : ℕ → List (ℕ × ℕ)),
      (((List.range m).flatMap f).filter fun e => decide (e.1 = v ∨ e.2 = v)).length =
      ((List.range m).map fun i => ((f i).filter fun e => decide (e.1 = v ∨
        e.2 = v)).length).sum := by
    intro m f; rw [List.filter_flatMap, List.length_flatMap]
  rw [hflat, hflat, hflat, hflat, hflat]
  -- Bound each of the 5 sums cleanly:
  have hs1 : ((List.range (2 ^ d - 1)).map fun k =>
      ([((tsTreeNode (k + 1), tsTreeNode (2 * (k + 1)))), (tsTreeNode (k +
        1), tsTreeNode (2 * (k + 1) + 1))].filter
        fun e => decide (e.1 = v ∨ e.2 = v)).length).sum ≤
      if v = 0 then 2 else if v < 2 ^ d - 1 then 3 else if v < 2 * 2 ^ d -
        1 then 1 else 0 := by
    rw [← sum_range_eq_list_sum]
    -- At most 2 terms in the sum are nonzero: `k = v` (contributes 2 if `v < 2^d - 1`)
    -- and `k = (v + 1)/2 - 1` (contributes 1 if `1 ≤ v < 2*2^d - 1`)!
    have hterm : ∀ k ∈ Finset.range (2 ^ d - 1),
        ([((tsTreeNode (k + 1), tsTreeNode (2 * (k + 1)))), (tsTreeNode (k +
          1), tsTreeNode (2 * (k + 1) + 1))].filter
          fun e => decide (e.1 = v ∨ e.2 = v)).length ≤
        (if k = v then 2 else 0) + (if v ≥ 1 ∧ k = (v + 1) / 2 - 1 then 1 else 0) := by
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [List.filter_cons, List.filter_nil, tsTreeNode_eq, decide_eq_true_eq]
      split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib]
    have ha : ∑ k ∈ Finset.range (2 ^ d - 1), (if k = v then 2 else 0) =
      if v < 2 ^ d - 1 then 2 else 0 := by
      simp [Finset.sum_ite_eq']
    have hb : ∑ k ∈ Finset.range (2 ^ d - 1), (if v ≥ 1 ∧
      k = (v + 1) / 2 - 1 then 1 else 0) ≤
        if 1 ≤ v ∧ v < 2 * 2 ^ d - 1 then 1 else 0 := by
      by_cases h1 : 1 ≤ v ∧ v < 2 * 2 ^ d - 1
      · simp only [h1, and_true, true_and, ↓reduceIte]
        rw [show (∑ k ∈ Finset.range (2 ^ d - 1), if k =
          (v + 1) / 2 - 1 then 1 else 0) =
            if (v + 1) / 2 - 1 < 2 ^ d - 1 then 1 else 0 by simp [Finset.sum_ite_eq']]
        split_ifs <;> omega
      · simp only [h1, ↓reduceIte]
        refine Nat.le_zero.mpr (Finset.sum_eq_zero fun k hk => ?_)
        rw [Finset.mem_range] at hk
        split_ifs with hc
        · omega
        · rfl
    rw [ha]; split_ifs at * <;> omega
  have hs2 : ((List.range (3 * n)).map fun j =>
      ([(tsClauseNode d n j 0, tsClauseNode d n j 1), (tsClauseNode d n j 1,
        tsClauseNode d n j 2)].filter
        fun e => decide (e.1 = v ∨ e.2 = v)).length).sum ≤
      if (∃ j < 3 * n, v = tsClauseNode d n j 1) then 2
      else if (∃ j < 3 * n, v = tsClauseNode d n j 0 ∨
        v = tsClauseNode d n j 2) then 1 else 0 := by
    rw [← sum_range_eq_list_sum]
    by_cases h1 : ∃ j < 3 * n, v = tsClauseNode d n j 1
    · obtain ⟨j0, hj0, rfl⟩ := h1
      simp only [show ∃ j < 3 * n, tsClauseNode d n j0 1 = tsClauseNode d n j 1 from
        ⟨j0, hj0, rfl⟩, ↓reduceIte]
      rw [Finset.sum_eq_single j0]
      · simp [tsClauseNode_eq]
      · intro j _ hne; simp [tsClauseNode_eq]; omega
      · intro hc; exact absurd (Finset.mem_range.mpr hj0) hc
    · by_cases h2 : ∃ j < 3 * n, v = tsClauseNode d n j 0 ∨ v = tsClauseNode d n j 2
      · obtain ⟨j0, hj0, hv0⟩ := h2
        simp only [h1, show ∃ j < 3 * n, v = tsClauseNode d n j 0 ∨
          v = tsClauseNode d n j 2 from ⟨j0, hj0, hv0⟩, ↓reduceIte]
        rw [Finset.sum_eq_single j0]
        · rcases hv0 with rfl | rfl <;> simp [tsClauseNode_eq]
        · intro j _ hne; rcases hv0 with rfl | rfl <;> (simp [tsClauseNode_eq]; omega)
        · intro hc; exact absurd (Finset.mem_range.mpr hj0) hc
      · simp only [h1, h2, ↓reduceIte]
        rw [Finset.sum_eq_zero]
        intro j hj; rw [Finset.mem_range] at hj
        simp only [List.filter_cons, List.filter_nil]
        have hn0 : tsClauseNode d n j 0 ≠ v := fun h => h2 ⟨j, hj, Or.inl h.symm⟩
        have hn1 : tsClauseNode d n j 1 ≠ v := fun h => h1 ⟨j, hj, h.symm⟩
        have hn2 : tsClauseNode d n j 2 ≠ v := fun h => h2 ⟨j, hj, Or.inr h.symm⟩
        simp [hn0, hn1, hn2]
  have hs3 : ((List.range (3 * n)).map fun j =>
      ([(tsClauseNode d n j 0, tsElemNode d ((x.clauses.getD j []).getD 0 0)),
        (tsClauseNode d n j 2, tsElemNode d ((x.clauses.getD j []).getD 1 0)),
        (tsClauseNode d n j 2, tsElemNode d ((x.clauses.getD j []).getD 2 0))].filter
        fun e => decide (e.1 = v ∨ e.2 = v)).length).sum ≤
      if (∃ i < 3 * n, v = tsElemNode d i) then 3
      else if (∃ j < 3 * n, v = tsClauseNode d n j 2) then 2
      else if (∃ j < 3 * n, v = tsClauseNode d n j 0) then 1 else 0 := by
    rw [← sum_range_eq_list_sum]
    by_cases he : ∃ i < 3 * n, v = tsElemNode d i
    · obtain ⟨i, hi, rfl⟩ := he
      simp only [show ∃ i' < 3 * n, tsElemNode d i = tsElemNode d i' from ⟨i, hi, rfl⟩,
        ↓reduceIte]
      have hcnt := hWF.2.2.2.2 i hi
      have hterm : ∀ j ∈ Finset.range (3 * n),
          ([(tsClauseNode d n j 0, tsElemNode d ((x.clauses.getD j []).getD 0 0)),
            (tsClauseNode d n j 2, tsElemNode d ((x.clauses.getD j []).getD 1 0)),
            (tsClauseNode d n j 2,
              tsElemNode d ((x.clauses.getD j []).getD 2 0))].filter
            fun e => decide (e.1 = tsElemNode d i ∨ e.2 = tsElemNode d i)).length ≤
          if i ∈ x.clauses.getD j [] then 1 else 0 := by
        intro j hj; rw [Finset.mem_range] at hj
        have hcl := hWF.2.2.2.1 (x.clauses.getD j [])
          (ths_getD_mem_of_lt (d := []) (by rw [hWF.2.1]; exact hj))
        rcases hc_eq : x.clauses.getD j [] with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3,
          t⟩⟩⟩⟩ <;>
          simp only [hc_eq, List.length_nil, List.length_cons] at hcl <;> try omega
        have hnd := hcl.2.1; simp only [List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hnd
        simp only [List.filter_cons, List.filter_nil, List.mem_cons, List.not_mem_nil,
          or_false]
        have hne_ce : ∀ k, tsClauseNode d n j k ≠ tsElemNode d i := by
          simp only [tsClauseNode_eq, tsElemNode_eq]; omega
        simp only [hne_ce, false_or]
        simp only [tsElemNode_eq, Nat.add_left_cancel_iff]
        by_cases h0 : c0 = i <;> by_cases h1 : c1 = i <;> by_cases h2 : c2 = i <;> simp_all
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.card_filter]
      have hcard : ((Finset.range (3 * n)).filter fun j =>
        i ∈ x.clauses.getD j []).card =
          (x.clauses.filter fun c => decide (i ∈ c)).length := by
        have h1 : (x.clauses.filter fun c => decide (i ∈ c)).length =
            ((List.range (3 * n)).filter fun j =>
              decide (i ∈ x.clauses.getD j [])).length := by
          conv_lhs => rw [← ths_map_getD_range x.clauses [], hWF.2.1, List.filter_map,
            List.length_map]
          rfl
        rw [h1, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        congr 1; ext j; simp
      omega
    · by_cases hw : ∃ j < 3 * n, v = tsClauseNode d n j 2
      · obtain ⟨j0, hj0, rfl⟩ := hw
        simp only [he, show ∃ j < 3 * n, tsClauseNode d n j0 2 = tsClauseNode d n j 2
          from ⟨j0, hj0, rfl⟩, ↓reduceIte]
        have hcl_lt := ts_clause_elem_lt hWF
        rw [Finset.sum_eq_single j0]
        · have hne_ce : ∀ k < 3 * n, tsClauseNode d n j0 2 ≠ tsElemNode d k := fun k hk => by
            simp only [tsClauseNode_eq, tsElemNode_eq]; omega
          have hne_02 : tsClauseNode d n j0 0 ≠ tsClauseNode d n j0 2 := by
            simp only [tsClauseNode_eq]; omega
          have h0 := (hne_ce _ (hcl_lt j0 hj0 0 (by omega))).symm
          have h1' := (hne_ce _ (hcl_lt j0 hj0 1 (by omega))).symm
          have h2' := (hne_ce _ (hcl_lt j0 hj0 2 (by omega))).symm
          simp only [List.filter_cons, List.filter_nil, List.length_cons,
            List.length_nil, decide_eq_true_eq, hne_02, h0, h1', h2',
            or_self, true_or, ↓reduceIte]
          omega
        · intro j hj hne
          rw [Finset.mem_range] at hj
          have hne_ce : ∀ k < 3 * n, tsElemNode d k ≠ tsClauseNode d n j0 2 := fun k hk => by
            simp only [tsClauseNode_eq, tsElemNode_eq]; omega
          have hne_c : ∀ k < 3, tsClauseNode d n j k ≠ tsClauseNode d n j0 2 := fun k hk => by
            simp only [tsClauseNode_eq]; omega
          simp only [List.filter_cons, List.filter_nil, List.length_nil,
            decide_eq_true_eq,
            hne_ce _ (hcl_lt j hj 0 (by omega)), hne_ce _ (hcl_lt j hj 1 (by omega)),
            hne_ce _ (hcl_lt j hj 2 (by omega)), hne_c 0 (by omega), hne_c 2 (by omega),
            or_self, ↓reduceIte]
        · intro hc; exact absurd (Finset.mem_range.mpr hj0) hc
      · by_cases hu : ∃ j < 3 * n, v = tsClauseNode d n j 0
        · obtain ⟨j0, hj0, rfl⟩ := hu
          simp only [he, hw, show ∃ j < 3 * n, tsClauseNode d n j0 0 =
            tsClauseNode d n j 0 from ⟨j0, hj0, rfl⟩, ↓reduceIte]
          have hcl_lt := ts_clause_elem_lt hWF
          rw [Finset.sum_eq_single j0]
          · have hne_ce : ∀ k < 3 * n, tsElemNode d k ≠ tsClauseNode d n j0 0 := fun k hk => by
              simp only [tsClauseNode_eq, tsElemNode_eq]; omega
            have hne_20 : tsClauseNode d n j0 2 ≠ tsClauseNode d n j0 0 := by
              simp only [tsClauseNode_eq]; omega
            simp only [List.filter_cons, List.filter_nil, List.length_cons,
              List.length_nil, decide_eq_true_eq, hne_20,
              hne_ce _ (hcl_lt j0 hj0 0 (by omega)),
              hne_ce _ (hcl_lt j0 hj0 1 (by omega)),
              hne_ce _ (hcl_lt j0 hj0 2 (by omega)),
              or_self, true_or, ↓reduceIte]
            omega
          · intro j hj hne
            rw [Finset.mem_range] at hj
            have hne_ce : ∀ k < 3 * n, tsElemNode d k ≠ tsClauseNode d n j0 0 := fun k hk => by
              simp only [tsClauseNode_eq, tsElemNode_eq]; omega
            have hne_c : ∀ k < 3, tsClauseNode d n j k ≠ tsClauseNode d n j0 0 := fun k hk => by
              simp only [tsClauseNode_eq]; omega
            simp only [List.filter_cons, List.filter_nil, List.length_nil,
              decide_eq_true_eq,
              hne_ce _ (hcl_lt j hj 0 (by omega)), hne_ce _ (hcl_lt j hj 1 (by omega)),
              hne_ce _ (hcl_lt j hj 2 (by omega)), hne_c 0 (by omega), hne_c 2 (by omega),
              or_self, ↓reduceIte]
          · intro hc; exact absurd (Finset.mem_range.mpr hj0) hc
        · simp only [he, hw, hu, ↓reduceIte]
          rw [Finset.sum_eq_zero]
          intro j hj; rw [Finset.mem_range] at hj
          have hcl := hWF.2.2.2.1 (x.clauses.getD j [])
            (ths_getD_mem_of_lt (d := []) (by rw [hWF.2.1]; exact hj))
          have hn0 : tsClauseNode d n j 0 ≠ v := fun h => hu ⟨j, hj, h.symm⟩
          have hn2 : tsClauseNode d n j 2 ≠ v := fun h => hw ⟨j, hj, h.symm⟩
          have hne0 : tsElemNode d ((x.clauses.getD j []).getD 0 0) ≠ v :=
            fun h => he ⟨_, hcl.2.2 _ (ths_getD_mem_of_lt (d := 0)
              (by rw [hcl.1]; omega)), h.symm⟩
          have hne1 : tsElemNode d ((x.clauses.getD j []).getD 1 0) ≠ v :=
            fun h => he ⟨_, hcl.2.2 _ (ths_getD_mem_of_lt (d := 0)
              (by rw [hcl.1]; omega)), h.symm⟩
          have hne2 : tsElemNode d ((x.clauses.getD j []).getD 2 0) ≠ v :=
            fun h => he ⟨_, hcl.2.2 _ (ths_getD_mem_of_lt (d := 0)
              (by rw [hcl.1]; omega)), h.symm⟩
          simp only [List.filter_cons, List.filter_nil, List.length_nil,
            decide_eq_true_eq, hn0, hn2, hne0, hne1, hne2, or_self, ↓reduceIte]
  have hs4 : ((List.range (4 * n + 1)).map fun g =>
      ([(tsGreyTarget d n g, tsGreyGad d n g 0), (tsGreyGad d n g 0, tsGreyGad d n g 1),
        (tsGreyGad d n g 0, tsGreyGad d n g 4), (tsGreyGad d n g 1, tsGreyGad d n g 2),
        (tsGreyGad d n g 1, tsGreyGad d n g 3), (tsGreyGad d n g 4, tsGreyGad d n g 2),
        (tsGreyGad d n g 4, tsGreyGad d n g 3), (tsGreyGad d n g 2,
          tsGreyGad d n g 3)].filter
        fun e => decide (e.1 = v ∨ e.2 = v)).length).sum ≤
      if (∃ g < 4 * n + 1, v = tsGreyTarget d n g) then 1
      else if (∃ g < 4 * n + 1, ∃ t < 5, v = tsGreyGad d n g t) then 3 else 0 := by
    rw [← sum_range_eq_list_sum]
    have hgt_inj : ∀ g1 < 4 * n + 1, ∀ g2 < 4 * n + 1, tsGreyTarget d n g1 =
      tsGreyTarget d n g2 → g1 = g2 := by
      intro g1 h1 g2 h2 h; simp only [tsGreyTarget_eq, tsLeafNode_eq, tsTreeNode_eq,
        tsClauseNode_eq] at h; simp only [beq_iff_eq] at h
      split_ifs at h <;> omega
    by_cases ht : ∃ g < 4 * n + 1, v = tsGreyTarget d n g
    · obtain ⟨g0, hg0, rfl⟩ := ht
      simp only [show ∃ g < 4 * n + 1, tsGreyTarget d n g0 = tsGreyTarget d n g from
        ⟨g0, hg0, rfl⟩, ↓reduceIte]
      rw [Finset.sum_eq_single g0]
      · have hne : ∀ t < 5, tsGreyGad d n g0 t ≠ tsGreyTarget d n g0 := fun t ht => by
          simp only [tsGreyGad_eq, tsGreyTarget_eq, tsLeafNode_eq, tsTreeNode_eq, tsClauseNode_eq];
          split_ifs <;> omega
        simp [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
          hne 4 (by omega)]
      · intro g hg hne
        rw [Finset.mem_range] at hg
        have hne1 : tsGreyTarget d n g ≠ tsGreyTarget d n g0 :=
          fun h => hne (hgt_inj g hg g0 hg0 h)
        have hne2 : ∀ t < 5, tsGreyGad d n g t ≠ tsGreyTarget d n g0 := fun t ht => by
          simp only [tsGreyGad_eq, tsGreyTarget_eq, tsLeafNode_eq, tsTreeNode_eq, tsClauseNode_eq];
          split_ifs <;> omega
        simp [hne1, hne2 0 (by omega), hne2 1 (by omega), hne2 2 (by omega),
          hne2 3 (by omega), hne2 4 (by omega)]
      · intro hc; exact absurd (Finset.mem_range.mpr hg0) hc
    · by_cases hgg : ∃ g < 4 * n + 1, ∃ t < 5, v = tsGreyGad d n g t
      · obtain ⟨g0, hg0, t0, ht0, rfl⟩ := hgg
        simp only [ht, show ∃ g < 4 * n + 1, ∃ t < 5, tsGreyGad d n g0 t0 =
          tsGreyGad d n g t from ⟨g0, hg0, t0, ht0, rfl⟩, ↓reduceIte]
        rw [Finset.sum_eq_single g0]
        · have hnt : tsGreyTarget d n g0 ≠ tsGreyGad d n g0 t0 :=
            fun h => ht ⟨g0, hg0, h.symm⟩
          rcases (show t0 = 0 ∨ t0 = 1 ∨ t0 = 2 ∨ t0 = 3 ∨
            t0 = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
            (simp only [List.filter_cons, List.filter_nil, hnt, false_or, decide_eq_true_eq];
             simp [tsGreyGad_eq])
        · intro g hg hne
          have hnt : tsGreyTarget d n g ≠ tsGreyGad d n g0 t0 :=
            fun h => ht ⟨g, Finset.mem_range.mp hg, h.symm⟩
          have hng : ∀ t < 5, tsGreyGad d n g t ≠ tsGreyGad d n g0 t0 :=
            fun t ht => by simp only [tsGreyGad_eq]; omega
          simp [hnt, hng 0 (by omega), hng 1 (by omega), hng 2 (by omega),
            hng 3 (by omega), hng 4 (by omega)]
        · intro hc; exact absurd (Finset.mem_range.mpr hg0) hc
      · simp only [ht, hgg, ↓reduceIte]
        rw [Finset.sum_eq_zero]
        intro g hg; rw [Finset.mem_range] at hg
        have hnt : tsGreyTarget d n g ≠ v := fun h => ht ⟨g, hg, h.symm⟩
        have hng : ∀ t < 5, tsGreyGad d n g t ≠ v :=
          fun t ht' => fun h => hgg ⟨g, hg, t, ht', h.symm⟩
        simp [hnt, hng 0 (by omega), hng 1 (by omega), hng 2 (by omega),
          hng 3 (by omega), hng 4 (by omega)]
  have hs5 : ((List.range (2 ^ d - n)).map fun w =>
      ([(tsLeafNode d (n + w), tsWhiteGad d n w 0), (tsLeafNode d (n +
        w), tsWhiteGad d n w 3),
        (tsWhiteGad d n w 0, tsWhiteGad d n w 1), (tsWhiteGad d n w 0,
          tsWhiteGad d n w 2),
        (tsWhiteGad d n w 3, tsWhiteGad d n w 1), (tsWhiteGad d n w 3,
          tsWhiteGad d n w 2),
        (tsWhiteGad d n w 1, tsWhiteGad d n w 2)].filter
        fun e => decide (e.1 = v ∨ e.2 = v)).length).sum ≤
      if (∃ w < 2 ^ d - n, v = tsLeafNode d (n + w)) then 2
      else if (∃ w < 2 ^ d - n, ∃ t < 4, v = tsWhiteGad d n w t) then 3 else 0 := by
    rw [← sum_range_eq_list_sum]
    by_cases hl : ∃ w < 2 ^ d - n, v = tsLeafNode d (n + w)
    · obtain ⟨w0, hw0, rfl⟩ := hl
      simp only [show ∃ w < 2 ^ d - n, tsLeafNode d (n + w0) = tsLeafNode d (n + w)
        from ⟨w0, hw0, rfl⟩, ↓reduceIte]
      rw [Finset.sum_eq_single w0]
      · have hne : ∀ t < 4, tsWhiteGad d n w0 t ≠ tsLeafNode d (n + w0) :=
          fun t ht => by simp only [tsWhiteGad_eq, tsLeafNode_eq, tsTreeNode_eq]; omega
        simp [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega)]
      · intro w hw hne
        have hnl : tsLeafNode d (n + w) ≠ tsLeafNode d (n + w0) := by
          simp only [tsLeafNode_eq, tsTreeNode_eq]; omega
        have hnw : ∀ t < 4, tsWhiteGad d n w t ≠ tsLeafNode d (n + w0) := fun t ht => by
          simp only [tsWhiteGad_eq, tsLeafNode_eq, tsTreeNode_eq]; omega
        simp [hnl, hnw 0 (by omega), hnw 1 (by omega), hnw 2 (by omega),
          hnw 3 (by omega)]
      · intro hc; exact absurd (Finset.mem_range.mpr hw0) hc
    · by_cases hwg : ∃ w < 2 ^ d - n, ∃ t < 4, v = tsWhiteGad d n w t
      · obtain ⟨w0, hw0, t0, ht0, rfl⟩ := hwg
        simp only [hl, show ∃ w < 2 ^ d - n, ∃ t < 4, tsWhiteGad d n w0 t0 =
          tsWhiteGad d n w t from ⟨w0, hw0, t0, ht0, rfl⟩, ↓reduceIte]
        rw [Finset.sum_eq_single w0]
        · have hnl : tsLeafNode d (n + w0) ≠ tsWhiteGad d n w0 t0 :=
            fun h => hl ⟨w0, hw0, h.symm⟩
          rcases (show t0 = 0 ∨ t0 = 1 ∨ t0 = 2 ∨
            t0 = 3 by omega) with rfl | rfl | rfl | rfl <;>
            (simp only [List.filter_cons, List.filter_nil, hnl, false_or, decide_eq_true_eq];
             simp [tsWhiteGad_eq])
        · intro w hw hne
          have hnl : tsLeafNode d (n + w) ≠ tsWhiteGad d n w0 t0 :=
            fun h => hl ⟨w, Finset.mem_range.mp hw, h.symm⟩
          have hnw : ∀ t < 4, tsWhiteGad d n w t ≠ tsWhiteGad d n w0 t0 :=
            fun t ht => by simp only [tsWhiteGad_eq]; omega
          simp [hnl, hnw 0 (by omega), hnw 1 (by omega), hnw 2 (by omega),
            hnw 3 (by omega)]
        · intro hc; exact absurd (Finset.mem_range.mpr hw0) hc
      · simp only [hl, hwg, ↓reduceIte]
        rw [Finset.sum_eq_zero]
        intro w hw; rw [Finset.mem_range] at hw
        have hnl : tsLeafNode d (n + w) ≠ v := fun h => hl ⟨w, hw, h.symm⟩
        have hnw : ∀ t < 4, tsWhiteGad d n w t ≠ v :=
          fun t ht => fun h => hwg ⟨w, hw, t, ht, h.symm⟩
        simp [hnl, hnw 0 (by omega), hnw 1 (by omega), hnw 2 (by omega),
          hnw 3 (by omega)]
  -- Combine `hs1 + hs2 + hs3 + hs4 + hs5`! The 5 conditions are mutually exclusive on
  -- `v` except:
  -- `v = 0` (`s1=2, s4=1`, total 3); `l_0..l_{n-1}` (`s1=1, s4=1`, total 2);
  -- `l_n..l_{2^d-1}` (`s1=1, s5=2`, total 3);
  -- `u_j` (`s2=1, s3=1, s4=1`, total 3); `v_j` (`s2=2`, total 2); `w_j` (`s2=1, s3=2`,
  -- total 3);
  -- `x_i` (`s3=3`, total 3); `greyGad` (`s4=3`, total 3); `whiteGad` (`s5=3`, total 3)!
  -- Check all branches cleanly by `split_ifs` on the 5 bounds!
  have hcomb : (if v =
    0 then 2 else if v < 2 ^ d - 1 then 3 else if v < 2 * 2 ^ d - 1 then 1 else 0) +
      (if (∃ j < 3 * n, v = tsClauseNode d n j 1) then 2 else if (∃ j < 3 * n, v =
        tsClauseNode d n j 0 ∨ v = tsClauseNode d n j 2) then 1 else 0) +
      (if (∃ i < 3 * n, v = tsElemNode d i) then 3 else if (∃ j < 3 * n, v =
        tsClauseNode d n j 2) then 2 else if (∃ j < 3 * n, v =
          tsClauseNode d n j 0) then 1 else 0) +
      (if (∃ g < 4 * n + 1, v =
        tsGreyTarget d n g) then 1 else if (∃ g < 4 * n + 1, ∃ t < 5, v =
          tsGreyGad d n g t) then 3 else 0) +
      (if (∃ w < 2 ^ d - n, v =
        tsLeafNode d (n + w)) then 2 else if (∃ w < 2 ^ d - n, ∃ t < 4, v =
          tsWhiteGad d n w t) then 3 else 0) ≤
      if (∃ k < n, v = tsLeafNode d k) ∨
        (∃ j < 3 * n, v = tsClauseNode d n j 1) then 2 else 3 := by
    -- Split on which block `v` falls into (disjoint index intervals!)
    have hgt_ne : ∀ g < 4 * n + 1, v = tsGreyTarget d n g →
        v = 0 ∨ (∃ k < n, v = tsLeafNode d k) ∨
          (∃ j < 3 * n, v = tsClauseNode d n j 0) := by
      intro g hg h; simp only [tsGreyTarget_eq] at h; simp only [beq_iff_eq] at h
      split_ifs at h with hg0 hgn
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨g - 1, by omega, h⟩)
      · exact Or.inr (Or.inr ⟨g - n - 1, by omega, h⟩)
    by_cases hb0 : v = 0
    · subst hb0
      have h2 : ¬ ∃ j < 3 * n, (0 : ℕ) = tsClauseNode d n j 1 := by
        rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
      have h2b : ¬ ∃ j < 3 * n, (0 : ℕ) = tsClauseNode d n j 0 ∨
          (0 : ℕ) = tsClauseNode d n j 2 := by
        rintro ⟨j, _, h | h⟩ <;> (simp only [tsClauseNode_eq] at h; omega)
      have h3a : ¬ ∃ i < 3 * n, (0 : ℕ) = tsElemNode d i := by
        rintro ⟨i, _, h⟩; simp only [tsElemNode_eq] at h; omega
      have h3b : ¬ ∃ j < 3 * n, (0 : ℕ) = tsClauseNode d n j 2 := by
        rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
      have h3c : ¬ ∃ j < 3 * n, (0 : ℕ) = tsClauseNode d n j 0 := by
        rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
      have h4b : ¬ ∃ g < 4 * n + 1, ∃ t < 5, (0 : ℕ) = tsGreyGad d n g t := by
        rintro ⟨g, _, t, _, h⟩; simp only [tsGreyGad_eq] at h; omega
      have h5a : ¬ ∃ w < 2 ^ d - n, (0 : ℕ) = tsLeafNode d (n + w) := by
        rintro ⟨w, _, h⟩; simp only [tsLeafNode_eq, tsTreeNode_eq] at h; omega
      have h5b : ¬ ∃ w < 2 ^ d - n, ∃ t < 4, (0 : ℕ) = tsWhiteGad d n w t := by
        rintro ⟨w, _, t, _, h⟩; simp only [tsWhiteGad_eq] at h; omega
      have hlk : ¬ ∃ k < n, (0 : ℕ) = tsLeafNode d k := by
        rintro ⟨k, _, h⟩; simp only [tsLeafNode_eq, tsTreeNode_eq] at h; omega
      simp only [h2, h2b, h3a, h3b, h3c, h4b, h5a, h5b, hlk, or_self, ↓reduceIte]
      split_ifs <;> omega
    · by_cases hb1 : v < 2 ^ d - 1
      · have h2 : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 1 := by
          rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
        have h2b : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 0 ∨ v = tsClauseNode d n j 2 := by
          rintro ⟨j, _, h | h⟩ <;> (simp only [tsClauseNode_eq] at h; omega)
        have h3a : ¬ ∃ i < 3 * n, v = tsElemNode d i := by
          rintro ⟨i, _, h⟩; simp only [tsElemNode_eq] at h; omega
        have h3b : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 2 := by
          rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
        have h3c : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 0 := by
          rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
        have h4a : ¬ ∃ g < 4 * n + 1, v = tsGreyTarget d n g := by
          rintro ⟨g, hg, h⟩
          rcases hgt_ne g hg h with h | ⟨k, _, h⟩ | ⟨j, _, h⟩
          · exact hb0 h
          · simp only [tsLeafNode_eq, tsTreeNode_eq] at h; omega
          · simp only [tsClauseNode_eq] at h; omega
        have h4b : ¬ ∃ g < 4 * n + 1, ∃ t < 5, v = tsGreyGad d n g t := by
          rintro ⟨g, _, t, _, h⟩; simp only [tsGreyGad_eq] at h; omega
        have h5a : ¬ ∃ w < 2 ^ d - n, v = tsLeafNode d (n + w) := by
          rintro ⟨w, _, h⟩; simp only [tsLeafNode_eq, tsTreeNode_eq] at h; omega
        have h5b : ¬ ∃ w < 2 ^ d - n, ∃ t < 4, v = tsWhiteGad d n w t := by
          rintro ⟨w, _, t, _, h⟩; simp only [tsWhiteGad_eq] at h; omega
        have hlk : ¬ ∃ k < n, v = tsLeafNode d k := by
          rintro ⟨k, _, h⟩; simp only [tsLeafNode_eq, tsTreeNode_eq] at h; omega
        simp only [hb1, h2, h2b, h3a, h3b, h3c, h4a, h4b, h5a, h5b, hlk, or_self,
          ↓reduceIte]; split_ifs; omega
      · by_cases hb2 : v < 2 * 2 ^ d - 1
        · have h2 : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 1 := by
            rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
          have h2b : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 0 ∨
              v = tsClauseNode d n j 2 := by
            rintro ⟨j, _, h | h⟩ <;> (simp only [tsClauseNode_eq] at h; omega)
          have h3a : ¬ ∃ i < 3 * n, v = tsElemNode d i := by
            rintro ⟨i, _, h⟩; simp only [tsElemNode_eq] at h; omega
          have h3b : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 2 := by
            rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
          have h3c : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 0 := by
            rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
          have h4b : ¬ ∃ g < 4 * n + 1, ∃ t < 5, v = tsGreyGad d n g t := by
            rintro ⟨g, _, t, _, h⟩; simp only [tsGreyGad_eq] at h; omega
          have h5b : ¬ ∃ w < 2 ^ d - n, ∃ t < 4, v = tsWhiteGad d n w t := by
            rintro ⟨w, _, t, _, h⟩; simp only [tsWhiteGad_eq] at h; omega
          by_cases hlk : ∃ k < n, v = tsLeafNode d k
          · have h5a : ¬ ∃ w < 2 ^ d - n, v = tsLeafNode d (n + w) := by
              obtain ⟨k, hk, rfl⟩ := hlk
              rintro ⟨w, _, h⟩; simp only [tsLeafNode_eq, tsTreeNode_eq] at h; omega
            simp only [hb1, h2, h2b, h3a, h3b, h3c, h4b, h5a, h5b, hlk, true_or,
              ↓reduceIte]; split_ifs <;> omega
          · have h4a : ¬ ∃ g < 4 * n + 1, v = tsGreyTarget d n g := by
              rintro ⟨g, hg, h⟩
              rcases hgt_ne g hg h with h | h | ⟨j, _, h⟩
              · exact hb0 h
              · exact hlk h
              · simp only [tsClauseNode_eq] at h; omega
            simp only [hb1, h2, h2b, h3a, h3b, h3c, h4a, h4b, h5b, hlk, false_or,
              ↓reduceIte]; split_ifs <;> omega
        · by_cases hb3 : v < 2 * 2 ^ d - 1 + 3 * n
          · have h2 : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 1 := by
              rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
            have h2b : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 0 ∨
                v = tsClauseNode d n j 2 := by
              rintro ⟨j, _, h | h⟩ <;> (simp only [tsClauseNode_eq] at h; omega)
            have h4a : ¬ ∃ g < 4 * n + 1, v = tsGreyTarget d n g := by
              rintro ⟨g, hg, h⟩
              rcases hgt_ne g hg h with h | ⟨k, _, h⟩ | ⟨j, _, h⟩
              · exact hb0 h
              · simp only [tsLeafNode_eq, tsTreeNode_eq] at h; omega
              · simp only [tsClauseNode_eq] at h; omega
            have h4b : ¬ ∃ g < 4 * n + 1, ∃ t < 5, v = tsGreyGad d n g t := by
              rintro ⟨g, _, t, _, h⟩; simp only [tsGreyGad_eq] at h; omega
            have h5a : ¬ ∃ w < 2 ^ d - n, v = tsLeafNode d (n + w) := by
              rintro ⟨w, _, h⟩; simp only [tsLeafNode_eq, tsTreeNode_eq] at h; omega
            have h5b : ¬ ∃ w < 2 ^ d - n, ∃ t < 4, v = tsWhiteGad d n w t := by
              rintro ⟨w, _, t, _, h⟩; simp only [tsWhiteGad_eq] at h; omega
            have hlk : ¬ ∃ k < n, v = tsLeafNode d k := by
              rintro ⟨k, _, h⟩; simp only [tsLeafNode_eq, tsTreeNode_eq] at h; omega
            simp only [hb1, h2, h2b, h4a, h4b, h5a, h5b, hlk, or_self, ↓reduceIte]
            split_ifs <;> omega
          · by_cases hb4 : v < 2 * 2 ^ d - 1 + 12 * n
            · have h3a : ¬ ∃ i < 3 * n, v = tsElemNode d i := by
                rintro ⟨i, _, h⟩; simp only [tsElemNode_eq] at h; omega
              have h4b : ¬ ∃ g < 4 * n + 1, ∃ t < 5, v = tsGreyGad d n g t := by
                rintro ⟨g, _, t, _, h⟩; simp only [tsGreyGad_eq] at h; omega
              have h5a : ¬ ∃ w < 2 ^ d - n, v = tsLeafNode d (n + w) := by
                rintro ⟨w, _, h⟩; simp only [tsLeafNode_eq, tsTreeNode_eq] at h; omega
              have h5b : ¬ ∃ w < 2 ^ d - n, ∃ t < 4, v = tsWhiteGad d n w t := by
                rintro ⟨w, _, t, _, h⟩; simp only [tsWhiteGad_eq] at h; omega
              have hlk : ¬ ∃ k < n, v = tsLeafNode d k := by
                rintro ⟨k, _, h⟩; simp only [tsLeafNode_eq, tsTreeNode_eq] at h; omega
              set off := v - (2 * 2 ^ d - 1 + 3 * n)
              by_cases hm0 : off % 3 = 0
              · have hv1 : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 1 := by
                  rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
                have hw2 : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 2 := by
                  rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
                simp only [hb1, hv1, h3a, hw2, h4b, h5a, h5b, hlk, or_self, ↓reduceIte]
                split_ifs <;> omega
              · by_cases hm1 : off % 3 = 1
                · have hv1 : ∃ j < 3 * n, v = tsClauseNode d n j 1 :=
                    ⟨off / 3, by omega, by simp only [tsClauseNode_eq]; omega⟩
                  have hu : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 0 := by
                    rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
                  have hw2 : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 2 := by
                    rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
                  have h4a : ¬ ∃ g < 4 * n + 1, v = tsGreyTarget d n g := by
                    rintro ⟨g, hg, h⟩
                    rcases hgt_ne g hg h with h | ⟨k, _, h⟩ | h
                    · exact hb0 h
                    · simp only [tsLeafNode_eq, tsTreeNode_eq] at h; omega
                    · exact hu h
                  simp only [hb1, hv1, hu, hw2, h3a, h4a, h4b, h5a, h5b, hlk, or_true,
                    ↓reduceIte]; split_ifs; omega
                · have hu : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 0 := by
                    rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
                  have hv1 : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 1 := by
                    rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
                  have h4a : ¬ ∃ g < 4 * n + 1, v = tsGreyTarget d n g := by
                    rintro ⟨g, hg, h⟩
                    rcases hgt_ne g hg h with h | ⟨k, _, h⟩ | h
                    · exact hb0 h
                    · simp only [tsLeafNode_eq, tsTreeNode_eq] at h; omega
                    · exact hu h
                  simp only [hb1, hv1, hu, h3a, h4a, h4b, h5a, h5b, hlk, or_self,
                    ↓reduceIte]; split_ifs <;> omega
            · have h2 : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 1 := by
                rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
              have h2b : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 0 ∨
                  v = tsClauseNode d n j 2 := by
                rintro ⟨j, _, h | h⟩ <;> (simp only [tsClauseNode_eq] at h; omega)
              have h3a : ¬ ∃ i < 3 * n, v = tsElemNode d i := by
                rintro ⟨i, _, h⟩; simp only [tsElemNode_eq] at h; omega
              have h3b : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 2 := by
                rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
              have h3c : ¬ ∃ j < 3 * n, v = tsClauseNode d n j 0 := by
                rintro ⟨j, _, h⟩; simp only [tsClauseNode_eq] at h; omega
              have h4a : ¬ ∃ g < 4 * n + 1, v = tsGreyTarget d n g := by
                rintro ⟨g, hg, h⟩
                rcases hgt_ne g hg h with h | ⟨k, _, h⟩ | ⟨j, _, h⟩
                · exact hb0 h
                · simp only [tsLeafNode_eq, tsTreeNode_eq] at h; omega
                · simp only [tsClauseNode_eq] at h; omega
              have h5a : ¬ ∃ w < 2 ^ d - n, v = tsLeafNode d (n + w) := by
                rintro ⟨w, _, h⟩; simp only [tsLeafNode_eq, tsTreeNode_eq] at h; omega
              have hlk : ¬ ∃ k < n, v = tsLeafNode d k := by
                rintro ⟨k, _, h⟩; simp only [tsLeafNode_eq, tsTreeNode_eq] at h; omega
              by_cases hb5 : v < 2 * 2 ^ d - 1 + 32 * n + 5
              · have h5b : ¬ ∃ w < 2 ^ d - n, ∃ t < 4, v = tsWhiteGad d n w t := by
                  rintro ⟨w, _, t, _, h⟩; simp only [tsWhiteGad_eq] at h; omega
                simp only [hb1, h2, h2b, h3a, h3b, h3c, h4a, h5a, h5b, hlk, or_self,
                  ↓reduceIte]; split_ifs <;> omega
              · have h4b : ¬ ∃ g < 4 * n + 1, ∃ t < 5, v = tsGreyGad d n g t := by
                  rintro ⟨g, _, t, _, h⟩; simp only [tsGreyGad_eq] at h; omega
                simp only [hb1, h2, h2b, h3a, h3b, h3c, h4a, h4b, h5a, hlk, or_self,
                  ↓reduceIte]; split_ifs <;> omega
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add hs1 hs2) hs3) hs4) hs5).trans hcomb

/-- **Theorem 10** (`thm:3switchedRRP`): For every polynomial family of networks `ℋ` and every
segregation parameter `σ : WithTop ℕ`, there exists an explicit constant `Cμ` (depending only on
`ℋ`) such that the restricted 3-switched problem `RRP3Switched H σ Cμ` with `μ ∈ Θ(1 / log n)` is
`NP`-complete. -/
theorem theorem_3switchedRRP (H : PolyGraphFamily) (σ : WithTop ℕ) :
    ∃ Cμ : ℕ, NPComplete encRRPInstance (RRP3Switched H σ Cμ) := by
  classical
  -- Choose `Cμ` from the polynomial growth bound of `H`
  obtain ⟨pH, hpH⟩ := H.polyBound
  let Cp := (Finset.range (pH.natDegree + 1)).sum (fun j => pH.coeff j) + 1
  let dp := max 1 pH.natDegree
  have hpeval : ∀ m, pH.eval m ≤ Cp * (m + 1) ^ dp := fun m => by
    rw [Polynomial.eval_eq_sum_range]
    calc
      ∑ j ∈ Finset.range (pH.natDegree + 1), pH.coeff j * m ^ j
          ≤ ∑ j ∈ Finset.range (pH.natDegree + 1), pH.coeff j * (m + 1) ^ dp := by
        refine Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ ?_
        have hj' : j ≤ dp :=
          le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (le_max_right _ _)
        exact le_trans (Nat.pow_le_pow_left (Nat.le_succ m) j) (Nat.pow_le_pow_right (by omega) hj')
      _ = (∑ j ∈ Finset.range (pH.natDegree + 1), pH.coeff j) * (m + 1) ^ dp := by
        rw [Finset.sum_mul]
      _ ≤ Cp * (m + 1) ^ dp := Nat.mul_le_mul_right _ (Nat.le_succ _)
  let M0 := max (H.size 0) (Cp * 45 ^ dp)
  let Cμ := Nat.clog 2 M0 + 2 * dp + 2
  refine ⟨Cμ, RRP3Switched_mem_NP H σ Cμ, ?_⟩
  -- Reduce `RXC3Scaled 1 1024` (which is `NPComplete encRXC3`) via `threeSwitchedReduction H`!
  have hred_pt := computableInPolyTime_threeSwitchedReduction H
  -- Now prove correctness: `threeSwitchedReduction H x ∈ RRP3Switched H σ Cμ ↔ x ∈ RXC3Scaled 1
  -- 1024`!
  have hred_iff : ∀ x : RXC3Instance,
      threeSwitchedReduction H x ∈ RRP3Switched H σ Cμ ↔ x ∈ RXC3Scaled 1 1024 := by
    intro x
    by_cases hok : x.IsWellFormed ∧ 1024 ≤ x.n
    · obtain ⟨hWF, hn1024⟩ := hok
      have hbool : (RXC3.wellFormedBool x && decide (1024 ≤ x.n)) = true := by
        simp [(RXC3.wellFormedBool_eq_true_iff x).mpr hWF, hn1024]
      set n := x.n
      set d := (n - 1).bits.length
      set reqN := tsNodeCount d n
      set GH := H.firstGraphGe reqN
      set nH := GH.vertices.length
      set E'' := tsEdgesDoublePrime x d
      set α : ℚ := (4 * n * d : ℚ)
      set μ : ℚ := 1 / (2 * (d : ℚ))
      set G := singleSwitchHybrid GH 3
      set κ : ℚ := μ * α * (E''.length : ℚ) + 3 * μ * (n : ℚ) * ((d : ℚ) + 3)
      have hred_eq : threeSwitchedReduction H x =
          ⟨G, μ, E''.map (fun e => ⟨e.1, e.2, α⟩) ++ (List.range (3 * n)).map (fun i => ⟨0,
            tsElemNode d i, 1⟩), κ⟩ := by
        simp only [threeSwitchedReduction_eq]
        rw [hbool]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, n, d, reqN, GH, E'', α, μ, G, κ]
      have hpow_bds : n ≤ 2 ^ d ∧ 2 ^ d < 2 * n := two_pow_clog2_bounds (by omega : 2 ≤ n)
      have hd10 : 10 ≤ d := by
        by_contra hlt; push Not at hlt
        have : 2 ^ d ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hnH_ge : tsNodeCount d n ≤ nH := by
        simp only [nH, GH, PolyGraphFamily.firstGraphGe_eq, H.vertices_eq, List.length_range]
        exact (H.firstIndexGe_spec reqN).1
      have hreq_lt : reqN ≤ 40 * n + 4 := by
        dsimp only [reqN]; simp only [tsNodeCount_eq]; omega
      obtain ⟨hE''_len, hE''_lt, hE''_pot⟩ := tsEdgesDoublePrime_props hWF hn1024
      constructor
      · exact threeSwitched_backward hWF hn1024
      · -- Forward: `x ∈ RXC3Scaled 1 1024 → threeSwitchedReduction H x ∈ RRP3Switched H σ Cμ`
        intro hx
        obtain ⟨⟨_, D, hD_sub, hD_cov⟩, _, _⟩ := hx
        rw [hred_eq]
        -- Step A: verify the 6 quantitative bullets of `RRP3Switched H σ Cμ`
        have hnet_eq : G = singleSwitchHybrid (H.firstGraphGe G.numNodes) 3 := by
          have hlen_eq : G.numNodes = nH := rfl
          have hfirst_eq : H.firstGraphGe nH = GH := by
            dsimp only [GH]
            simp only [PolyGraphFamily.firstGraphGe_eq]
            have h1 : H.firstIndexGe nH = H.firstIndexGe reqN := by
              have hge := (H.firstIndexGe_spec nH).1
              have hge_req : nH = H.size (H.firstIndexGe reqN) := by
                simp [nH, GH, PolyGraphFamily.firstGraphGe_eq, H.vertices_eq]
              have hle1 : H.firstIndexGe nH ≤ H.firstIndexGe reqN := by
                by_contra hlt; push Not at hlt
                have := (H.firstIndexGe_spec nH).2 _ hlt; omega
              have hle2 : H.firstIndexGe reqN ≤ H.firstIndexGe nH := by
                by_contra hlt; push Not at hlt
                have := (H.firstIndexGe_spec reqN).2 _ hlt
                dsimp only [reqN] at this; omega
              omega
            rw [h1]
          rw [hlen_eq, hfirst_eq]
        have hD_len_le : (E''.map (fun e => (⟨e.1, e.2, α⟩ : Demand)) ++
            (List.range (3 * n)).map fun i => (⟨0, tsElemNode d i, 1⟩ : Demand)).length ≤
              2 * nH := by
          simp only [List.length_append, List.length_map, List.length_range]
          dsimp only [E'', n, d] at hnH_ge hpow_bds ⊢
          rw [hE''_len]; simp only [tsNodeCount_eq] at hnH_ge; omega
        have hD_amt_le : ∀ dm ∈ E''.map (fun e => (⟨e.1, e.2, α⟩ : Demand)) ++
            (List.range (3 * n)).map fun i => (⟨0, tsElemNode d i, 1⟩ : Demand),
            dm.amount ≤ 4 * (nH : ℚ) ^ 2 := by
          intro dm hdm
          have hd_le : d ≤ nH := by
            have := Nat.lt_two_pow_self (n := d)
            simp only [tsNodeCount_eq] at hnH_ge; omega
          have hn_le : n ≤ nH := by simp only [tsNodeCount_eq] at hnH_ge; omega
          rcases List.mem_append.mp hdm with h | h
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
            dsimp [α]
            have h1 : (n : ℚ) ≤ (nH : ℚ) := by exact_mod_cast hn_le
            have h2 : (d : ℚ) ≤ (nH : ℚ) := by exact_mod_cast hd_le
            have h0' : (0 : ℚ) ≤ (nH : ℚ) := Nat.cast_nonneg _
            calc 4 * (n : ℚ) * (d : ℚ) ≤ 4 * (n : ℚ) * (nH : ℚ) :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
              _ ≤ 4 * (nH : ℚ) * (nH : ℚ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) h0'
              _ = 4 * (nH : ℚ) ^ 2 := by ring
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
            have h1 : (1 : ℚ) ≤ (nH : ℚ) := by
              exact_mod_cast (show 1 ≤ nH by simp only [tsNodeCount_eq] at hnH_ge; omega)
            have hsq : (1 : ℚ) ≤ (nH : ℚ) ^ 2 := by
              rw [sq]; simpa using mul_le_mul h1 h1 zero_le_one (zero_le_one.trans h1)
            linarith only [hsq]
        have hμ_lo : 1 / (2 * (Nat.clog 2 nH : ℚ)) ≤ μ := by
          dsimp [μ]
          have hclog_ge : d ≤ Nat.clog 2 nH := by
            dsimp only [d]; rw [clog2_eq_bits_len]
            exact Nat.clog_mono_right 2 (by simp only [tsNodeCount_eq] at hnH_ge; omega)
          have hpos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
          have hclog_pos : (0 : ℚ) < (Nat.clog 2 nH : ℚ) := by
            exact_mod_cast (show 0 < Nat.clog 2 nH by omega)
          have hle_q : (d : ℚ) ≤ (Nat.clog 2 nH : ℚ) := by exact_mod_cast hclog_ge
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hle_q]
        have hμ_hi : μ * (Nat.clog 2 nH : ℚ) ≤ (Cμ : ℚ) := by
          have hnH_ub : nH ≤ M0 * (n + 1) ^ dp := by
            have hidx := H.firstIndexGe reqN
            cases h0 : H.firstIndexGe reqN with
            | zero =>
              have hsz : nH = H.size 0 := by
                simp [nH, GH, PolyGraphFamily.firstGraphGe_eq, h0, H.vertices_eq]
              rw [hsz]
              have hpow1 : 1 ≤ (n + 1) ^ dp := Nat.one_le_pow _ _ (by omega)
              calc H.size 0 ≤ M0 := le_max_left _ _
                _ = M0 * 1 := (mul_one _).symm
                _ ≤ M0 * (n + 1) ^ dp := Nat.mul_le_mul_left _ hpow1
            | succ k' =>
              have hsz : nH = H.size (k' + 1) := by
                simp [nH, GH, PolyGraphFamily.firstGraphGe_eq, h0, H.vertices_eq]
              have hk'lt : H.size k' < reqN := (H.firstIndexGe_spec reqN).2 k' (by omega)
              rw [hsz]
              calc H.size (k' + 1) ≤ pH.eval (H.size k') := hpH k'
                _ ≤ Cp * (H.size k' + 1) ^ dp := hpeval _
                _ ≤ Cp * (45 * (n + 1)) ^ dp :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) dp)
                _ = (Cp * 45 ^ dp) * (n + 1) ^ dp := by rw [Nat.mul_pow]; ring
                _ ≤ M0 * (n + 1) ^ dp := Nat.mul_le_mul_right _ (le_max_right _ _)
          have hclog_ub : Nat.clog 2 nH ≤ Cμ * d := by
            have h1 : nH ≤ 2 ^ (Nat.clog 2 M0 + dp * (d + 1)) := by
              have hM : M0 ≤ 2 ^ Nat.clog 2 M0 := Nat.le_pow_clog (by omega) M0
              have hn1 : n + 1 ≤ 2 ^ (d + 1) := by
                have := hpow_bds.1; rw [Nat.pow_succ]; omega
              calc nH ≤ M0 * (n + 1) ^ dp := hnH_ub
                _ ≤ 2 ^ Nat.clog 2 M0 * (2 ^ (d + 1)) ^ dp :=
                  Nat.mul_le_mul hM (Nat.pow_le_pow_left hn1 dp)
                _ = 2 ^ (Nat.clog 2 M0 + dp * (d + 1)) := by
                  rw [← Nat.pow_mul, ← Nat.pow_add, mul_comm dp]
            have h2 : Nat.clog 2 nH ≤ Nat.clog 2 M0 + dp * (d + 1) :=
              (Nat.clog_le_iff_le_pow (by omega)).mpr h1
            have h3 : Nat.clog 2 M0 + dp * (d + 1) ≤ Cμ * d := by
              have hdp : dp ≤ dp * d := Nat.le_mul_of_pos_right dp (by omega)
              have hM0 : Nat.clog 2 M0 ≤ Nat.clog 2 M0 * d := Nat.le_mul_of_pos_right _ (by omega)
              dsimp only [Cμ]
              calc Nat.clog 2 M0 + dp * (d + 1)
                  = Nat.clog 2 M0 + dp * d + dp := by ring
                _ ≤ Nat.clog 2 M0 * d + dp * d + dp * d := by omega
                _ ≤ (Nat.clog 2 M0 + 2 * dp + 2) * d := by
                    have : (Nat.clog 2 M0 + 2 * dp + 2) * d =
                        Nat.clog 2 M0 * d + dp * d + dp * d + 2 * d := by ring
                    omega
            exact h2.trans h3
          dsimp [μ]
          have hq : (Nat.clog 2 nH : ℚ) ≤ (Cμ : ℚ) * (d : ℚ) := by exact_mod_cast hclog_ub
          have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
          rw [show 1 / (2 * (d : ℚ)) * (Nat.clog 2 nH : ℚ) =
            (Nat.clog 2 nH : ℚ) / (2 * (d : ℚ)) by ring,
            div_le_iff₀ (by positivity)]
          have hCμ_nn : (0 : ℚ) ≤ (Cμ : ℚ) * (d : ℚ) := by positivity
          linarith only [hq, hCμ_nn]
        have hκ_le : κ ≤ 7 * (nH : ℚ) ^ 2 := by
          dsimp [κ, μ, α]
          have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
          have h1 : 1 / (2 * (d : ℚ)) * (4 * (n : ℚ) * (d : ℚ)) = 2 * (n : ℚ) := by field_simp; ring
          have h2 : 3 * (1 / (2 * (d : ℚ))) * (n : ℚ) * ((d : ℚ) + 3) ≤ 3 * (n : ℚ) := by
            rw [show 3 * (1 / (2 * (d : ℚ))) * (n : ℚ) * ((d : ℚ) + 3) =
              3 * (n : ℚ) * ((d : ℚ) + 3) / (2 * (d : ℚ)) by ring,
              div_le_iff₀ (by positivity)]
            have hd10q : (10 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd10
            have hn_nn : (0 : ℚ) ≤ (n : ℚ) := by positivity
            have hmul : 3 * (n : ℚ) * (3 : ℚ) ≤ 3 * (n : ℚ) * (d : ℚ) :=
              mul_le_mul_of_nonneg_left (by linarith only [hd10q]) (by positivity)
            linarith only [hmul]
          have hE_le : (E''.length : ℚ) ≤ 2 * (nH : ℚ) := by
            have : E''.length ≤ 2 * nH := by
              rw [hE''_len]; simp only [tsNodeCount_eq] at hnH_ge; dsimp only [n,
                d] at hnH_ge hpow_bds ⊢; omega
            exact_mod_cast this
          have hn_le : (n : ℚ) ≤ (nH : ℚ) := by
            have : n ≤ nH := by simp only [tsNodeCount_eq] at hnH_ge; omega
            exact_mod_cast this
          have hnH1 : (1 : ℚ) ≤ (nH : ℚ) := by
            have : 1 ≤ nH := by simp only [tsNodeCount_eq] at hnH_ge; omega
            exact_mod_cast this
          have hprod : 2 * (n : ℚ) * (E''.length : ℚ) ≤ 4 * (nH : ℚ) ^ 2 := by
            have hstep1 : 2 * (n : ℚ) * (E''.length : ℚ) ≤ 2 * (n : ℚ) * (2 * (nH : ℚ)) :=
              mul_le_mul_of_nonneg_left hE_le (by positivity)
            have hstep2 : 2 * (n : ℚ) * (2 * (nH : ℚ)) ≤ 2 * (nH : ℚ) * (2 * (nH : ℚ)) :=
              mul_le_mul_of_nonneg_right (by linarith only [hn_le]) (by positivity)
            linarith only [hstep1, hstep2]
          have h3n : 3 * (n : ℚ) ≤ 3 * (nH : ℚ) ^ 2 := by
            have hsq : (nH : ℚ) ≤ (nH : ℚ) ^ 2 := by
              rw [sq]
              simpa using mul_le_mul_of_nonneg_left hnH1 (show (0 : ℚ) ≤ (nH : ℚ) by positivity)
            linarith only [hn_le, hsq]
          rw [h1]; linarith only [h2, hprod, h3n]
        -- Step B: construct witnessing configuration `N` and flow-paths `φ`!
        let covIdx : List ℕ := (List.range (3 * n)).filter fun j => decide (x.clauses.getD j [] ∈ D)
        have hcov_card : covIdx.length = n := by
          have hbij : covIdx.toFinset.image (fun j => x.clauses.getD j []) = D := by
            ext c
            simp only [covIdx, Finset.mem_image, List.mem_toFinset, List.mem_filter,
              List.mem_range, decide_eq_true_eq]
            constructor
            · rintro ⟨j, ⟨_, h⟩, rfl⟩; exact h
            · intro hc
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hD_sub c hc)
              have hj' : j < x.clauses.length := hj
              rw [hWF.2.1] at hj
              exact ⟨j, ⟨hj, by rwa [List.getD_eq_getElem x.clauses [] hj']⟩,
                List.getD_eq_getElem x.clauses [] hj'⟩
          have hinj : Set.InjOn (fun j => x.clauses.getD j []) ↑covIdx.toFinset := by
            intro j1 hj1 j2 hj2 heq
            dsimp only at heq
            have h1 := (List.mem_filter.mp (List.mem_toFinset.mp hj1)).1 |> List.mem_range.mp
            have h2 := (List.mem_filter.mp (List.mem_toFinset.mp hj2)).1 |> List.mem_range.mp
            have h1' : j1 < x.clauses.length := by rw [hWF.2.1]; exact h1
            have h2' : j2 < x.clauses.length := by rw [hWF.2.1]; exact h2
            rw [List.getD_eq_getElem x.clauses [] h1', List.getD_eq_getElem x.clauses [] h2'] at heq
            exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hWF.2.2.1)
              (a₁ := ⟨j1, h1'⟩) (a₂ := ⟨j2, h2'⟩) heq)
          have hD_card : D.card = n := by
            have hsum_eq : ∑ i ∈ Finset.range (3 * n), (D.filter (i ∈ ·)).card = 3 * D.card := by
              simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
              have h1 : ∀ c ∈ D, ∑ i ∈ Finset.range (3 * n), (if i ∈ c then 1 else 0) = 3 := by
                intro c hc
                have hcl := hWF.2.2.2.1 c (hD_sub c hc)
                rw [← Finset.card_filter]
                have hset : (Finset.range (3 * n)).filter (· ∈ c) = c.toFinset := by
                  ext u; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
                  exact ⟨fun h => h.2, fun h => ⟨hcl.2.2 u h, h⟩⟩
                rw [hset, List.toFinset_card_of_nodup hcl.2.1, hcl.1]
              rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
            have hsum_3n : ∑ i ∈ Finset.range (3 * n), (D.filter (i ∈ ·)).card = 3 * n := by
              rw [Finset.sum_congr rfl (fun i hi => hD_cov i (Finset.mem_range.mp hi))]
              simp [n]
            omega
          rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
            ← Finset.card_image_of_injOn hinj, hbij, hD_card]
        let matchE : List (ℕ × ℕ) :=
          (List.range n).map fun k => (tsLeafNode d k, tsClauseNode d n (covIdx.getD k 0) 1)
        let Eall := E'' ++ matchE
        have hnd_E'' : E''.Nodup := ts_forward_nd_E'' hWF hn1024
        -- Verify `Eall` has all vertices `< nH`, no duplicates, and every vertex degree `≤ 3`!
        have hEall_cfg : ∃ N : Finset (ℕ × ℕ), G.IsConfiguration N ∧
          ∀ e ∈ Eall, G.HasDynamicLink N e.1 e.2 := by
          refine singleSwitchHybrid_config_of_deg_le_three (G := GH) (n := nH) rfl Eall ?_ ?_ ?_
          · intro e he
            rcases List.mem_append.mp he with h | h
            · have := hE''_lt e h
              simp only [tsNodeCount_eq] at hnH_ge this
              dsimp only [n, d] at hnH_ge hpow_bds ⊢
              exact ⟨by omega, by omega, this.2.2⟩
            · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
              rw [List.mem_range] at hk
              have hcl : covIdx.getD k 0 < 3 * n := List.mem_range.mp
                (List.mem_filter.mp (ths_getD_mem_of_lt (d := 0)
                  (by rw [hcov_card]; exact hk : k < covIdx.length))).1
              simp only [tsLeafNode_eq, tsTreeNode_eq, tsClauseNode_eq]
              simp only [tsNodeCount_eq] at hnH_ge
              dsimp only [n, d] at hnH_ge hpow_bds ⊢
              exact ⟨by omega, by omega, by omega⟩
          · -- `Eall.Nodup`: `E''` is Nodup, `matchE` is Nodup,
            -- and they are disjoint (leaf has no `E''` edge to `v_j`)!
            have hnd_match : matchE.Nodup :=
              List.nodup_range.map fun a b h => by
                have := (Prod.mk.inj h).1; simp only [tsLeafNode_eq, tsTreeNode_eq] at this; omega
            have hcl_lt := ts_clause_elem_lt hWF
            refine List.nodup_append.mpr ⟨hnd_E'', hnd_match, fun a ha b hb heq => ?_⟩
            subst heq
            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
            rw [List.mem_range] at hk
            have hcov_lt : covIdx.getD k 0 < 3 * n := List.mem_range.mp
              (List.mem_filter.mp (ths_getD_mem_of_lt (d := 0)
                (by rw [hcov_card]; exact hk : k < covIdx.length))).1
            simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
              List.mem_range,
              List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with (((⟨k', hk', h | h⟩ | ⟨j, hj, h | h⟩) | ⟨j, hj, h | h | h⟩) |
                ⟨g, hg, h | h | h | h | h | h | h | h⟩) | ⟨w, hw, h | h | h | h | h | h | h⟩ <;>
              first
              | (have := (Prod.mk.inj h).2;
                 try (have := hcl_lt j hj 0 (by omega); have := hcl_lt j hj 1 (by omega);
                      have := hcl_lt j hj 2 (by omega));
                 simp only [tsTreeNode_eq, tsClauseNode_eq, tsGreyGad_eq,
                   tsWhiteGad_eq] at this;
                 omega)
              | (have := (Prod.mk.inj h).1;
                 simp only [tsLeafNode_eq, tsTreeNode_eq, tsClauseNode_eq] at this; omega)
          · -- Degree of every vertex `v < nH` in `Eall` is `≤ 3`!
            intro v hv
            rw [List.filter_append, List.length_append]
            -- Count incident edges in `matchE`: `≤ 1` on `tsLeafNode d k` (`k < n`) and `v_j`, `0`
            -- elsewhere!
            have hmatch_deg : (matchE.filter fun e => decide (e.1 = v ∨ e.2 = v)).length ≤
                if (∃ k < n, v = tsLeafNode d k) ∨
                  (∃ j < 3 * n, v = tsClauseNode d n j 1) then 1 else 0 := by
              have hsub : ∀ a b, a ∈ matchE.filter (fun e => decide (e.1 = v ∨ e.2 = v)) →
                  b ∈ matchE.filter (fun e => decide (e.1 = v ∨ e.2 = v)) → a = b := by
                intro a b ha hb
                obtain ⟨k1, hk1, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ha).1
                obtain ⟨k2, hk2, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hb).1
                rw [List.mem_range] at hk1 hk2
                have h1 := of_decide_eq_true (List.mem_filter.mp ha).2
                have h2 := of_decide_eq_true (List.mem_filter.mp hb).2
                rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                · have : k1 = k2 := by
                    have := h1.trans h2.symm; simp only [tsLeafNode_eq,
                      tsTreeNode_eq] at this; omega
                  subst this; rfl
                · exfalso; have :=
                  h1.trans h2.symm; simp only [tsLeafNode_eq, tsTreeNode_eq,
                    tsClauseNode_eq] at this; omega
                · exfalso; have :=
                  h1.trans h2.symm; simp only [tsLeafNode_eq, tsTreeNode_eq,
                    tsClauseNode_eq] at this; omega
                · have hc_eq : covIdx.getD k1 0 = covIdx.getD k2 0 := by
                    have := h1.trans h2.symm; simp only [tsClauseNode_eq] at this; omega
                  have hnd_c : covIdx.Nodup := List.nodup_range.filter _
                  have hk1' : k1 < covIdx.length := by rw [hcov_card]; exact hk1
                  have hk2' : k2 < covIdx.length := by rw [hcov_card]; exact hk2
                  rw [List.getD_eq_getElem covIdx 0 hk1',
                    List.getD_eq_getElem covIdx 0 hk2'] at hc_eq
                  have hk_eq : k1 = k2 :=
                    congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd_c)
                      (a₁ := ⟨k1, hk1'⟩) (a₂ := ⟨k2, hk2'⟩) hc_eq)
                  subst hk_eq; rfl
              split_ifs with hcand
              · cases hfilt : matchE.filter (fun e => decide (e.1 = v ∨ e.2 = v)) with
                | nil => simp
                | cons a as =>
                  have has : as = [] := List.eq_nil_iff_forall_not_mem.mpr fun b hb => by
                    have hndf : (a :: as).Nodup := hfilt ▸ (List.nodup_range.map fun k1 k2 h => by
                      have := (Prod.mk.inj h).1; simp only [tsLeafNode_eq, tsTreeNode_eq] at this;
                        omega).filter _
                    have hab : a = b :=
                      hsub a b (hfilt ▸ List.mem_cons_self) (hfilt ▸ List.mem_cons_of_mem _ hb)
                    exact (List.nodup_cons.mp hndf).1 (hab ▸ hb)
                  simp [has]
              · rw [List.filter_eq_nil_iff.mpr (fun e he => by
                  simp only [decide_eq_true_eq, not_or]
                  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
                  rw [List.mem_range] at hk
                  have hcl : covIdx.getD k 0 < 3 * n := List.mem_range.mp
                    (List.mem_filter.mp (ths_getD_mem_of_lt (d := 0)
                      (by rw [hcov_card]; exact hk : k < covIdx.length))).1
                  exact ⟨fun hc => hcand (Or.inl ⟨k, hk, hc.symm⟩),
                    fun hc => hcand (Or.inr ⟨_, hcl, hc.symm⟩)⟩)]
                simp
            -- Count incident edges in `E''`: `≤ 2` on `l_0..l_{n-1}` and `v_0..v_{3n-1}`, `≤ 3`
            -- everywhere!
            -- (Compute directly by splitting `E''` into its 5 disjoint sublists!)
            have hE''_deg : (E''.filter fun e => decide (e.1 = v ∨ e.2 = v)).length ≤
                if (∃ k < n, v = tsLeafNode d k) ∨
                  (∃ j < 3 * n, v = tsClauseNode d n j 1) then 2 else 3 :=
              ts_forward_E''_deg hWF hn1024 v
            split_ifs at hmatch_deg hE''_deg <;> omega
        obtain ⟨N, hN_cfg, hN_dyn⟩ := hEall_cfg
        -- Route every `E''`-demand in 1 dynamic step, and every root-demand `(0, tsElemNode d i)`
        -- in `d + 3` dynamic steps!
        have hroot_path : ∀ i < 3 * n, ∃ p : List AugmentedStep,
            FlowPath.IsValid G N 0 (tsElemNode d i) p ∧
            (∀ s ∈ p, s.isDynamic = true) ∧ FlowPath.alternations p = 0 ∧ p.length = d + 3 := by
          intro i hi
          have hc_ex := Finset.card_eq_one.mp (hD_cov i hi)
          obtain ⟨c, hc_eq⟩ := hc_ex
          have hcf : c ∈ D.filter (fun c => i ∈ c) := hc_eq ▸ Finset.mem_singleton_self c
          have hc_mem : c ∈ D := (Finset.mem_filter.mp hcf).1
          have hi_in : i ∈ c := (Finset.mem_filter.mp hcf).2
          obtain ⟨j, hj_len, rfl⟩ := List.mem_iff_getElem.mp (hD_sub c hc_mem)
          rw [hWF.2.1] at hj_len
          have hj_cov : j ∈ covIdx := List.mem_filter.mpr ⟨List.mem_range.mpr hj_len,
            decide_eq_true (by
              rw [List.getD_eq_getElem x.clauses [] (by rw [hWF.2.1]; exact hj_len)]
              exact hc_mem)⟩
          obtain ⟨k, hk_len, hget_k⟩ := List.mem_iff_getElem.mp hj_cov
          rw [hcov_card] at hk_len
          have hlk_vj : G.HasDynamicLink N (tsLeafNode d k) (tsClauseNode d n j 1) := by
            have hmem_m : (tsLeafNode d k, tsClauseNode d n j 1) ∈ matchE := by
              refine List.mem_map.mpr ⟨k, List.mem_range.mpr hk_len, ?_⟩
              rw [List.getD_eq_getElem covIdx 0 (by rw [hcov_card]; exact hk_len), hget_k]
            exact hN_dyn _ (List.mem_append_right _ hmem_m)
          -- Get `d`-step tree walk from `0` to `tsLeafNode d k`
          obtain ⟨pt, hpt_val, hpt_dyn, hpt_alt, hpt_len⟩ :=
            tsTree_walk (fun e he => hN_dyn e (List.mem_append_left _ he)) (2 ^ d + k)
              (by have := Nat.one_le_two_pow (n := d); omega) (by omega)
          have hpt_len_d : pt.length = d := by
            rw [hpt_len, Nat.size_eq_bits_len, ths_size_eq_log2 (by omega),
              Nat.log2_eq_log_two]
            have hlt2 : 2 ^ d + k < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
            have hlog : Nat.log 2 (2 ^ d + k) = d :=
              le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) hlt2))
                (Nat.le_log_of_pow_le (by omega) (by omega))
            omega
          -- Last 2 steps from `v_j` to `x_i` (via `u_j` or `w_j`)
          have hcl := hWF.2.2.2.1 _ (List.getElem_mem (by rw [hWF.2.1]; exact hj_len))
          rcases hc_list : x.clauses[j]'(by rw [hWF.2.1]; exact hj_len) with _ | ⟨c0, _ | ⟨c1,
            _ | ⟨c2, _ | ⟨c3, t⟩⟩⟩⟩ <;>
            simp only [hc_list, List.length_nil, List.length_cons] at hcl <;> try omega
          rw [hc_list] at hi_in
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_in
          have hsymm : ∀ a b, G.HasDynamicLink N a b → G.HasDynamicLink N b a := fun a b h => by
            obtain ⟨q, hq, h1 | h2⟩ := h
            · exact ⟨q, hq, Or.inr h1⟩
            · exact ⟨q, hq, Or.inl h2⟩
          have htail : ∃ m : ℕ, G.HasDynamicLink N (tsClauseNode d n j 1) m ∧
            G.HasDynamicLink N m (tsElemNode d i) := by
            have hget_j : x.clauses.getD j [] = [c0, c1, c2] := by
              rw [List.getD_eq_getElem _ _ (by rw [hWF.2.1]; exact hj_len), hc_list]
            rcases hi_in with rfl | rfl | rfl
            · refine ⟨tsClauseNode d n j 0,
                hsymm _ _ (hN_dyn (tsClauseNode d n j 0, tsClauseNode d n j 1)
                  (List.mem_append_left _ ?_)),
                hN_dyn (tsClauseNode d n j 0, tsElemNode d i) (List.mem_append_left _ ?_)⟩
              · simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
                left; left; left; right; exact ⟨j, hj_len, Or.inl rfl⟩
              · simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
                left; left; right; exact ⟨j, hj_len, Or.inl (by rw [hget_j]; rfl)⟩
            · refine ⟨tsClauseNode d n j 2,
                hN_dyn (tsClauseNode d n j 1, tsClauseNode d n j 2) (List.mem_append_left _ ?_),
                hN_dyn (tsClauseNode d n j 2, tsElemNode d i) (List.mem_append_left _ ?_)⟩
              · simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
                left; left; left; right; exact ⟨j, hj_len, Or.inr rfl⟩
              · simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
                left; left; right; exact ⟨j, hj_len, Or.inr (Or.inl (by rw [hget_j]; rfl))⟩
            · refine ⟨tsClauseNode d n j 2,
                hN_dyn (tsClauseNode d n j 1, tsClauseNode d n j 2) (List.mem_append_left _ ?_),
                hN_dyn (tsClauseNode d n j 2, tsElemNode d i) (List.mem_append_left _ ?_)⟩
              · simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
                left; left; left; right; exact ⟨j, hj_len, Or.inr rfl⟩
              · simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
                left; left; right; exact ⟨j, hj_len, Or.inr (Or.inr (by rw [hget_j]; rfl))⟩
          obtain ⟨mid, hvm, hmx⟩ := htail
          let suf : List AugmentedStep :=
            [⟨tsClauseNode d n j 1, true⟩, ⟨mid, true⟩, ⟨tsElemNode d i, true⟩]
          have hval_app : ∀ a b c w1 w2, FlowPath.IsValid G N a b w1 → FlowPath.IsValid G N b c w2 →
              FlowPath.IsValid G N a c (w1 ++ w2) := by
            intro a b c w1 w2 h1 h2; induction w1 generalizing a with
            | nil => simp only [FlowPath.isValid_nil] at h1; subst h1; exact h2
            | cons s rs ihr => exact ⟨h1.1, ihr s.next h1.2⟩
          refine ⟨pt ++ suf, hval_app _ _ _ pt suf hpt_val ⟨hlk_vj, hvm, hmx, rfl⟩,
            (fun s hs => by
              rcases List.mem_append.mp hs with h | h
              · exact hpt_dyn s h
              · simp only [suf, List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h with rfl | rfl | rfl <;> rfl),
            ?_, by simp [suf, hpt_len_d]⟩
          clear hpt_val hlk_vj hvm hmx hpt_len hpt_len_d
          induction pt with
          | nil => simp [suf]
          | cons s1 rs ih =>
            cases rs with
            | nil => simp [suf, hpt_dyn s1 List.mem_cons_self]
            | cons s2 rs' =>
              simp only [List.cons_append, FlowPath.alternations_cons_cons,
                  hpt_dyn s1 List.mem_cons_self,
                hpt_dyn s2 (List.mem_cons_of_mem _ List.mem_cons_self), bne_self_eq_false,
                Bool.false_eq_true, ↓reduceIte, zero_add] at hpt_alt ⊢
              exact ih (fun z hz => hpt_dyn z (List.mem_cons_of_mem _ hz)) hpt_alt
        choose ψ hψ using hroot_path
        -- Assemble `RRP3Switched H σ Cμ` membership!
        refine ⟨⟨⟨singleSwitchHybrid_wellFormed GH
            (by simp only [tsNodeCount_eq] at hnH_ge; dsimp only [n, d] at hnH_ge hpow_bds; omega)
            3 (by omega), by positivity, by positivity,
          fun v hv => by rw [singleSwitchHybrid_extPortDegree _ 3 v hv]; exact le_rfl, ?_, ?_⟩,
          N, hN_cfg, fun u v =>
            if u = 0 ∧ ∃ i < 3 * n, v = tsElemNode d i then
              if h : ∃ i < 3 * n, v = tsElemNode d i then ψ h.choose h.choose_spec.1 else []
            else [⟨v, true⟩], ?_, ?_⟩,
          hnet_eq, hD_len_le, hD_amt_le, hμ_lo, hμ_hi, hκ_le⟩
        · -- Demands valid
          intro dm hdm
          have hGnum : G.numNodes = nH := rfl
          rcases List.mem_append.mp hdm with h | h
          · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
            have := hE''_lt e he
            simp only [tsNodeCount_eq] at hnH_ge this
            dsimp only [n, d] at hnH_ge hpow_bds ⊢
            exact ⟨by omega, by omega, this.2.2, by positivity⟩
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
            rw [List.mem_range] at hi
            have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
            simp only [tsNodeCount_eq] at hnH_ge
            exact ⟨by dsimp only; omega,
              by simp only [tsElemNode_eq]; omega,
              by simp only [tsElemNode_eq]; omega, zero_lt_one⟩
        · -- Demand `(u, v)` pairs Nodup
          rw [List.map_append, List.nodup_append]
          have hmap1 : ((E''.map fun e => (⟨e.1, e.2, α⟩ : Demand)).map fun dm => (dm.u, dm.v)) =
            E'' := by
            simp [List.map_map, Function.comp_def]
          have hmap2 : (((List.range (3 * n)).map fun i => (⟨0, tsElemNode d i,
            1⟩ : Demand)).map fun dm => (dm.u, dm.v)) =
              (List.range (3 * n)).map fun i => (0, tsElemNode d i) := by
            simp [List.map_map, Function.comp_def]
          rw [hmap1, hmap2]
          refine ⟨hnd_E'', List.nodup_range.map fun _ _ h => (by
              have := (Prod.mk.inj h).2; simp only [tsElemNode_eq] at this; omega), ?_⟩
          · -- Disjointness between `E''` and `{(0, tsElemNode d i)}`: `0` has `E''`-neighbors `1,
            -- 2, tsGreyGad 0 0`, NONE of which is `tsElemNode d i`!
            intro a ha b hb heq; subst heq
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
            rw [List.mem_range] at hi
            simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
              List.mem_range,
              List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with (((⟨k, hk, h | h⟩ | ⟨j, hj, h | h⟩) | ⟨j, hj, h | h | h⟩) | ⟨g, hg,
              h | h | h | h | h | h | h | h⟩) | ⟨w, hw, h | h | h | h | h | h | h⟩
            all_goals
              first
              | (have := (Prod.mk.inj h).2;
                 simp only [tsTreeNode_eq, tsElemNode_eq, tsClauseNode_eq, tsGreyGad_eq,
                   tsWhiteGad_eq] at this;
                 omega)
              | (have := (Prod.mk.inj h).1;
                 simp only [tsClauseNode_eq] at this; omega)
        · -- Every demand valid and satisfies bounds `(σ, ⊤, ⊤)`!
          intro dm hdm
          rcases List.mem_append.mp hdm with h | h
          · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
            have hnotr : ¬ (e.1 = 0 ∧ ∃ i < 3 * n, e.2 = tsElemNode d i) := by
              rintro ⟨h0, i, _, h2⟩
              simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                List.mem_range,
                List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with (((⟨k, hk, heq | heq⟩ | ⟨j, hj, heq | heq⟩) | ⟨j, hj,
                heq | heq | heq⟩) | ⟨g, hg, heq | heq | heq | heq | heq | heq | heq | heq⟩) | ⟨w,
                  hw, heq | heq | heq | heq | heq | heq | heq⟩ <;>
                (obtain ⟨he1, he2⟩ := Prod.mk.inj heq; rw [he1] at h0; rw [he2] at h2;
                 simp only [tsTreeNode_eq, tsElemNode_eq, tsClauseNode_eq, tsGreyGad_eq,
                   tsWhiteGad_eq,
                   tsLeafNode_eq] at h0 h2; omega)
            simp only [hnotr, ↓reduceIte]
            exact ⟨⟨hN_dyn e (List.mem_append_left _ he), rfl⟩, ⟨by simp,
              le_top, le_top⟩⟩
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
            rw [List.mem_range] at hi
            have hex : ∃ i' < 3 * n, tsElemNode d i = tsElemNode d i' := ⟨i, hi, rfl⟩
            simp only [true_and, hex, ↓reduceDIte, ↓reduceIte]
            have hψ_ch := hψ hex.choose hex.choose_spec.1
            have hval_i : FlowPath.IsValid G N 0 (tsElemNode d i)
                (ψ hex.choose hex.choose_spec.1) := by
              have hEq := hex.choose_spec.2
              have h1 := hψ_ch.1
              generalize ψ hex.choose hex.choose_spec.1 = p at h1 ⊢
              rw [hEq]; exact h1
            exact ⟨hval_i, ⟨by simp [hψ_ch.2.2.1], le_top, le_top⟩⟩
        · -- Total workload cost `= κ`!
          simp only [totalWorkloadCost_eq]
          rw [List.map_append, List.sum_append]
          have hs1 : ((E''.map fun e => (⟨e.1, e.2, α⟩ : Demand)).map fun dm =>
              dm.amount * FlowPath.weight G μ dm.u
                (if dm.u = 0 ∧ ∃ i < 3 * n, dm.v = tsElemNode d i then
                  if h : ∃ i < 3 * n, dm.v = tsElemNode d i then ψ h.choose h.choose_spec.1 else []
                 else [⟨dm.v, true⟩])).sum = μ * α * (E''.length : ℚ) := by
            rw [List.map_map]
            have hcongr : (E''.map fun e => α * FlowPath.weight G μ e.1
                (if e.1 = 0 ∧ ∃ i < 3 * n, e.2 = tsElemNode d i then
                  if h : ∃ i < 3 * n, e.2 = tsElemNode d i then ψ h.choose h.choose_spec.1 else []
                 else [⟨e.2, true⟩])) = E''.map (fun _ => μ * α) := by
              refine List.map_congr_left fun e he => ?_
              have hnotr : ¬ (e.1 = 0 ∧ ∃ i < 3 * n, e.2 = tsElemNode d i) := by
                rintro ⟨h0, i, _, h2⟩
                simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                  List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with (((⟨k, hk, heq | heq⟩ | ⟨j, hj, heq | heq⟩) | ⟨j, hj,
                  heq | heq | heq⟩) | ⟨g, hg, heq | heq | heq | heq | heq | heq | heq | heq⟩) | ⟨w,
                    hw, heq | heq | heq | heq | heq | heq | heq⟩ <;>
                  (obtain ⟨he1, he2⟩ := Prod.mk.inj heq; rw [he1] at h0; rw [he2] at h2;
                   simp only [tsTreeNode_eq, tsElemNode_eq, tsClauseNode_eq, tsGreyGad_eq,
                     tsWhiteGad_eq,
                     tsLeafNode_eq] at h0 h2; omega)
              simp [hnotr]; ring
            dsimp only [Function.comp_def]; rw [hcongr]
            simp [List.sum_replicate, mul_comm]
          have hs2 : (((List.range (3 * n)).map fun i => (⟨0, tsElemNode d i,
            1⟩ : Demand)).map fun dm =>
              dm.amount * FlowPath.weight G μ dm.u
                (if dm.u = 0 ∧ ∃ i < 3 * n, dm.v = tsElemNode d i then
                  if h : ∃ i < 3 * n, dm.v = tsElemNode d i then ψ h.choose h.choose_spec.1 else []
                 else [⟨dm.v, true⟩])).sum = 3 * μ * (n : ℚ) * ((d : ℚ) + 3) := by
            rw [List.map_map]
            have hcongr : ((List.range (3 * n)).map fun i => (1 : ℚ) * FlowPath.weight G μ 0
                (if (0 : ℕ) = 0 ∧ ∃ i' < 3 * n, tsElemNode d i = tsElemNode d i' then
                  if h : ∃ i' < 3 * n, tsElemNode d i =
                    tsElemNode d i' then ψ h.choose h.choose_spec.1 else []
                 else [⟨tsElemNode d i, true⟩])) =
                   (List.range (3 * n)).map (fun _ => μ * ((d : ℚ) + 3)) := by
              refine List.map_congr_left fun i hi => ?_
              rw [List.mem_range] at hi
              have hex : ∃ i' < 3 * n, tsElemNode d i = tsElemNode d i' := ⟨i, hi, rfl⟩
              simp only [true_and, hex, ↓reduceDIte, ↓reduceIte, one_mul]
              have hψ_ch := hψ hex.choose hex.choose_spec.1
              have hwt : FlowPath.weight G μ 0 (ψ hex.choose hex.choose_spec.1) =
                  ((ψ hex.choose hex.choose_spec.1).length : ℚ) * μ := by
                have hall := hψ_ch.2.1
                generalize ψ hex.choose hex.choose_spec.1 = p at hall ⊢; generalize (0 : ℕ) = cur
                induction p generalizing cur with
                | nil => simp
                | cons y ys ih =>
                  have hy := hall y List.mem_cons_self
                  simp only [FlowPath.weight_cons, hy, ↓reduceIte,
                    List.length_cons, Nat.cast_add,
                    Nat.cast_one]
                  rw [ih (fun z hz => hall z (List.mem_cons_of_mem _ hz)) y.next]; ring
              rw [hwt, hψ_ch.2.2.2]; push_cast; ring
            dsimp only [Function.comp_def]; rw [hcongr]
            simp only [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
            push_cast; ring
          rw [hs1, hs2]
    · -- Invalid `RXC3Scaled 1 1024` instance: mapped to `threeSwitchedNo H ∉ RRP3Switched`
      have hbool : (RXC3.wellFormedBool x && decide (1024 ≤ x.n)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : x.IsWellFormed
        · right; intro h2; exact hok ⟨h1, h2⟩
        · left; by_contra hc; simp only [Bool.not_eq_false] at hc
          exact h1 ((RXC3.wellFormedBool_eq_true_iff x).mp hc)
      have hred_no : threeSwitchedReduction H x = threeSwitchedNo H := by
        simp only [threeSwitchedReduction_eq]; rw [hbool]; simp
      rw [hred_no]
      refine ⟨fun hmem => ?_, fun hx => absurd ⟨hx.1.1, hx.2.2⟩ hok⟩
      obtain ⟨⟨_, N, _, φ, hφ, hcost⟩, _⟩ := hmem
      have hval := (hφ ⟨0, 1, 1⟩ (by simp [threeSwitchedNo_eq])).1
      -- Any valid path from 0 to 1 has weight ≥ min 1 μ = μ > 0 = κ!
      set G0 := H.firstGraphGe 4
      set nH0 := G0.vertices.length
      have hnH0 : 4 ≤ nH0 := by
        simp only [nH0, G0, PolyGraphFamily.firstGraphGe_eq, H.vertices_eq, List.length_range]
        exact (H.firstIndexGe_spec 4).1
      have hc_pos : 0 < (nH0 - 1).bits.length := by
        rw [clog2_eq_bits_len]; exact Nat.clog_pos (by omega) (by omega)
      have hμ0_pos : (0 : ℚ) < 1 / (2 * ((nH0 - 1).bits.length : ℚ)) := by positivity
      have hge0 : 1 / (2 * ((nH0 - 1).bits.length : ℚ)) ≤
          FlowPath.weight (singleSwitchHybrid G0 3) (1 / (2 * ((nH0 -
            1).bits.length : ℚ))) 0 (φ 0 1) := by
        cases hp : φ 0 1 with
        | nil => rw [hp] at hval; simp at hval
        | cons s0 rs =>
          rw [hp] at hval
          have hnn : ∀ cur q, FlowPath.IsValid (singleSwitchHybrid G0 3) N cur 1 q →
              0 ≤ FlowPath.weight (singleSwitchHybrid G0 3) (1 / (2 * ((nH0 -
                1).bits.length : ℚ))) cur q := by
            intro cur q hq; induction q generalizing cur with
            | nil => simp
            | cons y ys ih =>
              cases hy : y.isDynamic <;> simp only [FlowPath.isValid_cons,
                FlowPath.weight_cons, hy,
                Bool.false_eq_true, ↓reduceIte] at hq ⊢
              · obtain ⟨⟨_, e, he, hab, rfl⟩, hr⟩ := hq
                have h1 : ((singleSwitchHybrid G0 3).staticLinkWeight? cur y.next).getD 0 = 1 := by
                  simp only [HybridNetwork.staticLinkWeight?_eq]
                  have hsome : ((singleSwitchHybrid G0 3).staticLinks.find? fun e =>
                      (e.u == cur && e.v == y.next) || (e.u == y.next && e.v == cur)).isSome =
                      true := List.find?_isSome.mpr ⟨e, he, by
                        rcases hab with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]⟩
                  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
                  have hst : e'.weight = 1 := by
                    obtain ⟨_, _, rfl⟩ :=
                      List.mem_map.mp (ths_mem_of_mem_eraseDupsBy (List.mem_of_find?_eq_some
                        he')); rfl
                  rw [he', Option.map_some, hst]; rfl
                rw [h1]; exact add_nonneg zero_le_one (ih y.next hr)
              · exact add_nonneg (le_of_lt hμ0_pos) (ih y.next hq.2)
          cases hs0 : s0.isDynamic <;> simp only [FlowPath.isValid_cons,
            FlowPath.weight_cons, hs0,
            Bool.false_eq_true, ↓reduceIte] at hval ⊢
          · obtain ⟨⟨_, e, he, hab, rfl⟩, hr⟩ := hval
            have h1 : ((singleSwitchHybrid G0 3).staticLinkWeight? 0 s0.next).getD 0 = 1 := by
              simp only [HybridNetwork.staticLinkWeight?_eq]
              have hsome : ((singleSwitchHybrid G0 3).staticLinks.find? fun e =>
                  (e.u == 0 && e.v == s0.next) || (e.u == s0.next && e.v == 0)).isSome =
                  true := List.find?_isSome.mpr ⟨e, he, by
                    rcases hab with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]⟩
              obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
              have hst : e'.weight = 1 := by
                obtain ⟨_, _, rfl⟩ :=
                  List.mem_map.mp (ths_mem_of_mem_eraseDupsBy (List.mem_of_find?_eq_some he')); rfl
              rw [he', Option.map_some, hst]; rfl
            rw [h1]; have := hnn s0.next rs hr
            have hμ1 : 1 / (2 * ((nH0 - 1).bits.length : ℚ)) ≤ 1 := by
              rw [div_le_one (by positivity)]; have : (1 : ℚ) ≤ ((nH0 - 1).bits.length : ℚ) := by
                exact_mod_cast hc_pos
              linarith
            linarith
          · have := hnn s0.next rs hval.2; linarith
      simp only [totalWorkloadCost_eq, threeSwitchedNo_eq, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, one_mul, add_zero] at hcost
      linarith
  exact fun {_} enc A hA =>
    ((RXC3Scaled_npComplete (k := 1) (by omega) 1024).2 enc A hA).trans
      ⟨threeSwitchedReduction H, hred_pt, fun x => (hred_iff x).symm⟩

end Papers.arxiv_2401_13359

