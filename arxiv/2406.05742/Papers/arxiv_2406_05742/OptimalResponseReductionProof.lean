module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyothi Krishnan, Neeldhara Misra, Saraswati
   Girish Nanoti, "A Little Aggression Goes a Long Way", arXiv:2406.05742,
   https://arxiv.org/abs/2406.05742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05742.OptimalResponseReductionDefs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Structural and Attack-Phase Analysis of `mainORInstance`

This module proves the structural properties (bipartiteness, connectivity, valid troop placement,
exact adjacency) and exact attack-phase forward and reverse invariants for the reduced instance
`mainORInstance x` used in Theorem `thm:or` and the Section 3 Remark of
*A Little Aggression Goes a Long Way* (`arXiv:2406.05742`).

## Main results

* `Papers.arxiv_2406_05742.mainORInstance_isBipartite`: `mainORInstance x` is bipartite.
* `Papers.arxiv_2406_05742.mainORInstance_connected`: `mainORInstance x` is connected when
  `k ≥ 3` and every color `c ≥ 1` has an edge to color `0`.
* `Papers.arxiv_2406_05742.mainORInstance_eval_forward`,
  `Papers.arxiv_2406_05742.mainORInstance_eval_reverse`,
  `Papers.arxiv_2406_05742.mainORInstance_final_counts`: exact attack-phase outcomes and
  territory/troop counts.

## References

* J. Krishnan, N. Misra, S. G. Nanoti, *A Little Aggression Goes a Long Way*, `arXiv:2406.05742`,
  2024.
-/

public section

namespace Papers.arxiv_2406_05742

open Cslib.Complexity

/-- Lata's troop map on `mainORInstance x` after guards `0, ..., t - 1` have been cleared. -/
@[expose]
def stateL (x : MultiColoredCliqueInstance) (t : ℕ) :
    {v // v ∈ (mainORInstance x).graph.vertices} → ℕ :=
  fun v =>
    if x.numColors * padSize x.numColors x.classSize ≤ v.1 ∧
        v.1 < x.numColors * padSize x.numColors x.classSize + t then 0
    else (mainORInstance x).fLata v

/-- Raj's troop map on `mainORInstance x` after vertices in `A` have been cleared. -/
@[expose]
def stateR (x : MultiColoredCliqueInstance) (A : Finset ℕ) :
    {v // v ∈ (mainORInstance x).graph.vertices} → ℕ :=
  fun v => if v.1 ∈ A then 0 else (mainORInstance x).fRaj v

/-- Lata's final troop map on `mainORInstance x` after all guards and unprotected edge vertices
have been cleared against cleared Raj set `A`. -/
@[expose]
def finalL (x : MultiColoredCliqueInstance) (A : Finset ℕ) :
    {v // v ∈ (mainORInstance x).graph.vertices} → ℕ :=
  fun v =>
    let k := x.numColors
    let N := padSize k x.classSize
    let es := cleanEdges x
    let m := es.length
    if k * N ≤ v.1 ∧ v.1 < k * N + k then 0
    else if k * N + k ≤ v.1 ∧ v.1 < k * N + k + m then
      let idx := v.1 - (k * N + k)
      if (es.getD idx (0, 0)).1 ∈ A ∧ (es.getD idx (0, 0)).2 ∈ A then 1 else 0
    else (mainORInstance x).fLata v

theorem mainORInstance_isBipartite (x : MultiColoredCliqueInstance) (hk : 1 ≤ x.numColors) :
    (mainORInstance x).graph.induced.IsBipartite := by
  set k := x.numColors with ← hk_def
  set N := padSize k x.classSize with ← hN_def
  set es := cleanEdges x with ← hes_def
  set m := es.length with ← hm_def
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if k * N ≤ v.1 ∧ v.1 < k * N + k + m then (1 : Fin 2) else 0) ?_⟩
  intro u v hadj
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj
  have hedges : ∀ {a b : ℕ}, (a, b) ∈ (mainORInstance x).graph.edges →
      (k * N ≤ a ∧ a < k * N + k + m) ≠ (k * N ≤ b ∧ b < k * N + k + m) := by
    intro a b hab
    simp only [mainORInstance_graph_edges, hk_def, hN_def, hes_def, hm_def, List.mem_append,
      List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hab
    rcases hab with (⟨⟨c, hc, j, hj, rfl, rfl⟩ | ⟨idx, hidx, hmem⟩⟩ | ⟨t, ht, rfl, rfl⟩)
    · have hu : c * N + j < k * N := by
        have hmul : (c + 1) * N ≤ k * N := Nat.mul_le_mul_right N hc
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      simp only [ne_eq, eq_iff_iff]
      omega
    · set p := es[idx] with ← hp_def
      have hp_mem : p ∈ es := List.getElem_mem hidx
      have hge : es.getD idx (0, 0) = p := List.getD_eq_getElem _ _ hidx
      rw [hge] at hmem
      have hb := cleanEdges_bounds hp_mem
      simp only [List.get_eq_getElem, hp_def, hk_def, hN_def] at hb
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [ne_eq, eq_iff_iff]; omega
      · simp only [ne_eq, eq_iff_iff]; omega
    · simp only [ne_eq, eq_iff_iff]; omega
  rcases hadj.2 with h | h
  · have hne := hedges h
    by_cases h1 : k * N ≤ u.1 ∧ u.1 < k * N + k + m <;>
      by_cases h2 : k * N ≤ v.1 ∧ v.1 < k * N + k + m <;>
      simp_all
  · have hne := hedges h
    by_cases h1 : k * N ≤ u.1 ∧ u.1 < k * N + k + m <;>
      by_cases h2 : k * N ≤ v.1 ∧ v.1 < k * N + k + m <;>
      simp_all

theorem mainORInstance_connected (x : MultiColoredCliqueInstance)
    (hk : 3 ≤ x.numColors) (hconn0 : allColorsHitZero x = true) :
    (mainORInstance x).graph.induced.Connected := by
  set k := x.numColors with ← hk_def
  set n := x.classSize with ← hn_def
  set N := padSize k n with ← hN_def
  set es := cleanEdges x with ← hes_def
  set m := es.length with ← hm_def
  set ck2 := (colorPairsLt k).length with ← hck2_def
  set zCount := (N - 1) * k - ck2 + 1 with ← hzCount_def
  set totalV := k * N + k + m + zCount with ← htotalV_def
  set H := (mainORInstance x).graph
  have hN_pos : 0 < N := by have := padSize_ge_right k n; omega
  have hmem_iff : ∀ v : ℕ, v ∈ H.vertices ↔ v < totalV := by
    intro v; simp [H, mainORInstance_graph_vertices, totalV, zCount, ck2, m, es, N, n, k]
  have hadj_of_mem : ∀ {a b : ℕ} (ha : a ∈ H.vertices) (hb : b ∈ H.vertices),
      a ≠ b → (a, b) ∈ H.edges → H.induced.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb hne hm
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
    exact ⟨hne, Or.inl hm⟩
  have hg_mem : ∀ c < k, k * N + c ∈ H.vertices := fun c hc => (hmem_iff _).mpr (by omega)
  have hu_mem : ∀ c < k, ∀ j < N, c * N + j ∈ H.vertices := by
    intro c hc j hj
    have hmul : (c + 1) * N ≤ k * N := Nat.mul_le_mul_right N hc
    rw [Nat.add_mul, Nat.one_mul] at hmul
    exact (hmem_iff _).mpr (by omega)
  have hgu_adj : ∀ (c : ℕ) (hc : c < k) (j : ℕ) (hj : j < N),
      H.induced.Adj ⟨k * N + c, hg_mem c hc⟩ ⟨c * N + j, hu_mem c hc j hj⟩ := by
    intro c hc j hj
    have hmul : (c + 1) * N ≤ k * N := Nat.mul_le_mul_right N hc
    rw [Nat.add_mul, Nat.one_mul] at hmul
    refine hadj_of_mem _ _ (by omega) ?_
    simp only [H, mainORInstance_graph_edges, hk_def, hn_def, hN_def, List.mem_append,
      List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    exact Or.inl (Or.inl ⟨c, hc, j, hj, rfl, rfl⟩)
  have hg0_reach_gc : ∀ (c : ℕ) (hc : c < k),
      H.induced.Reachable ⟨k * N, hg_mem 0 (by omega)⟩ ⟨k * N + c, hg_mem c hc⟩ := by
    intro c hc
    by_cases hc0 : c = 0
    · subst hc0; exact .refl _
    · simp only [allColorsHitZero_eq, hk_def, hn_def, hN_def, hes_def, List.all_eq_true,
        List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hconn0
      have hc_drop : c ∈ (List.range k).drop 1 := by
        rw [List.mem_iff_getElem]
        refine ⟨c - 1, by simp; omega, by simp; omega⟩
      obtain ⟨⟨a, b⟩, he_mem, ⟨haN, hcb1⟩, hcb2⟩ := hconn0 c hc_drop
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he_mem
      have hidx_m : idx < m := hidx
      have he_get : es.getD idx (0, 0) = (a, b) := by
        rw [List.getD_eq_getElem _ _ hidx]; exact hget
      have hwb : k * N + k + idx ∈ H.vertices := (hmem_iff _).mpr (by omega)
      have ha_mem : a ∈ H.vertices := (hmem_iff _).mpr (by
        have hmul : 1 * N ≤ k * N := Nat.mul_le_mul_right N (by omega)
        omega)
      have hb_mem : b ∈ H.vertices := (hmem_iff _).mpr (by
        have hmul : (c + 1) * N ≤ k * N := Nat.mul_le_mul_right N hc
        omega)
      have hwa : H.induced.Adj ⟨k * N + k + idx, hwb⟩ ⟨a, ha_mem⟩ := by
        refine hadj_of_mem _ _ (by
          have hmul : 1 * N ≤ k * N := Nat.mul_le_mul_right N (by omega); omega) ?_
        simp only [H, mainORInstance_graph_edges, hk_def, hn_def, hN_def, hes_def, List.mem_append,
          List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inl (Or.inr ⟨idx, hidx, Or.inl (by simp [List.getElem?_eq_getElem hidx, hget])⟩)
      have hwb_adj : H.induced.Adj ⟨k * N + k + idx, hwb⟩ ⟨b, hb_mem⟩ := by
        refine hadj_of_mem _ _ (by
          have hmul : (c + 1) * N ≤ k * N := Nat.mul_le_mul_right N hc; omega) ?_
        simp only [H, mainORInstance_graph_edges, hk_def, hn_def, hN_def, hes_def, List.mem_append,
          List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inl (Or.inr ⟨idx, hidx, Or.inr (by simp [List.getElem?_eq_getElem hidx, hget])⟩)
      have hg0a : H.induced.Adj ⟨k * N, hg_mem 0 (by omega)⟩ ⟨a, ha_mem⟩ := by
        simpa using hgu_adj 0 (by omega) a haN
      have hgcb : H.induced.Adj ⟨k * N + c, hg_mem c hc⟩ ⟨b, hb_mem⟩ := by
        have hbeq : c * N + (b - c * N) = b := by omega
        have hblt : b - c * N < N := by rw [Nat.add_mul, Nat.one_mul] at hcb2; omega
        have h1 := hgu_adj c hc (b - c * N) hblt
        have hsub : (⟨c * N + (b - c * N), hu_mem c hc (b - c * N) hblt⟩ :
            {v // v ∈ H.vertices}) = ⟨b, hb_mem⟩ := Subtype.ext hbeq
        rwa [hsub] at h1
      exact hg0a.reachable.trans (hwa.symm.reachable.trans
        (hwb_adj.reachable.trans hgcb.symm.reachable))
  have hreach_all : ∀ v : {v // v ∈ H.vertices},
      H.induced.Reachable ⟨k * N, hg_mem 0 (by omega)⟩ v := by
    rintro ⟨v, hv⟩
    have hvlt : v < totalV := (hmem_iff v).mp hv
    by_cases h1 : v < k * N
    · have hc : v / N < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hj : v % N < N := Nat.mod_lt v hN_pos
      have heq : (v / N) * N + v % N = v := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod v N
      have hgu := hgu_adj (v / N) hc (v % N) hj
      have hsub : (⟨(v / N) * N + v % N, hu_mem (v / N) hc (v % N) hj⟩ :
          {v // v ∈ H.vertices}) = ⟨v, hv⟩ := Subtype.ext heq
      rw [hsub] at hgu
      exact (hg0_reach_gc (v / N) hc).trans hgu.reachable
    · by_cases h2 : v < k * N + k
      · have hc : v - k * N < k := by omega
        have h := hg0_reach_gc (v - k * N) hc
        have hsub : (⟨k * N + (v - k * N), hg_mem (v - k * N) hc⟩ :
            {v // v ∈ H.vertices}) = ⟨v, hv⟩ := Subtype.ext (by dsimp only; omega)
        rwa [hsub] at h
      · by_cases h3 : v < k * N + k + m
        · set idx := v - (k * N + k)
          have hidx : idx < m := by omega
          have he_mem : es.getD idx (0, 0) ∈ es := by
            rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
          have hb := cleanEdges_bounds he_mem
          simp only [hk_def, hn_def, hN_def] at hb
          set a := (es.getD idx (0, 0)).1
          have ha_lt : a < k * N := lt_trans hb.1 hb.2.1
          have ha_mem : a ∈ H.vertices := (hmem_iff a).mpr (by omega)
          have hc : a / N < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hj : a % N < N := Nat.mod_lt a hN_pos
          have heq : (a / N) * N + a % N = a := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod a N
          have hgu := hgu_adj (a / N) hc (a % N) hj
          have hsub : (⟨(a / N) * N + a % N, hu_mem (a / N) hc (a % N) hj⟩ :
              {v // v ∈ H.vertices}) = ⟨a, ha_mem⟩ := Subtype.ext heq
          rw [hsub] at hgu
          have hwa : H.induced.Adj ⟨v, hv⟩ ⟨a, ha_mem⟩ := by
            refine hadj_of_mem hv ha_mem (by omega) ?_
            simp only [H, mainORInstance_graph_edges, hk_def, hn_def, hN_def, hes_def,
              List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
              or_false]
            refine Or.inl (Or.inr ⟨idx, hidx, Or.inl ?_⟩)
            exact Prod.ext (by omega) rfl
          exact ((hg0_reach_gc (a / N) hc).trans hgu.reachable).trans hwa.symm.reachable
        · set t := v - (k * N + k + m)
          have ht : t < zCount := by omega
          have hzg : H.induced.Adj ⟨v, hv⟩ ⟨k * N, hg_mem 0 (by omega)⟩ := by
            refine hadj_of_mem hv (hg_mem 0 (by omega)) (by omega) ?_
            simp only [H, mainORInstance_graph_edges, hk_def, hn_def, hN_def, hes_def, hm_def,
              hck2_def, hzCount_def, List.mem_append, List.mem_map, List.mem_range]
            refine Or.inr ⟨t, ht, Prod.ext (by omega) rfl⟩
          exact hzg.symm.reachable
  exact { preconnected := fun u v => (hreach_all u).symm.trans (hreach_all v),
          nonempty := ⟨⟨k * N, hg_mem 0 (by omega)⟩⟩ }

theorem mainORInstance_fRaj (x : MultiColoredCliqueInstance)
    (v : {v // v ∈ (mainORInstance x).graph.vertices}) :
    (mainORInstance x).fRaj v =
      if v.1 < x.numColors * padSize x.numColors x.classSize then
        2 * (cleanEdges x).length
      else 0 := by
  rw [OptimalResponseInstance.fRaj_eq, mainORInstance_rajTroops]
  have h0 : (fun u => (u, 2 * (cleanEdges x).length)) =
      (fun u => (0 + u, 2 * (cleanEdges x).length)) := by
    funext u; simp
  rw [h0, lookupTroops_map_range]
  simp

theorem mainORInstance_fLata (x : MultiColoredCliqueInstance)
    (v : {v // v ∈ (mainORInstance x).graph.vertices}) :
    (mainORInstance x).fLata v =
      if v.1 < x.numColors * padSize x.numColors x.classSize then 0
      else if v.1 < x.numColors * padSize x.numColors x.classSize + x.numColors then
        2 * (cleanEdges x).length + 1
      else if v.1 < x.numColors * padSize x.numColors x.classSize + x.numColors +
          (cleanEdges x).length then 1
      else if v.1 = x.numColors * padSize x.numColors x.classSize + x.numColors +
          (cleanEdges x).length then
        1 + (2 * (cleanEdges x).length * x.numColors * padSize x.numColors x.classSize -
          (x.numColors * (2 * (cleanEdges x).length + 1) + (cleanEdges x).length +
            ((padSize x.numColors x.classSize - 1) * x.numColors -
              (colorPairsLt x.numColors).length + 1)))
      else 1 := by
  set k := x.numColors with ← hk_def
  set N := padSize k x.classSize with ← hN_def
  set m := (cleanEdges x).length with ← hm_def
  set ck2 := (colorPairsLt k).length with ← hck2_def
  set zCount := (N - 1) * k - ck2 + 1 with ← hzCount_def
  set extra := 2 * m * k * N - (k * (2 * m + 1) + m + zCount) with ← hextra_def
  have hv : v.1 < k * N + k + m + zCount := by
    simpa [mainORInstance_graph_vertices, zCount, ck2, m, N, k] using v.2
  rw [OptimalResponseInstance.fLata_eq, mainORInstance_lataTroops]
  dsimp only
  simp only [hk_def, hN_def, hm_def, hck2_def, hzCount_def, hextra_def]
  rw [lookupTroops_append, lookupTroops_append,
    lookupTroops_map_range (k * N) k (fun _ => 2 * m + 1),
    lookupTroops_map_range (k * N + k) m (fun _ => 1),
    lookupTroops_map_range (k * N + k + m) zCount
      (fun t => if decide (t = 0) then 1 + extra else 1)]
  split_ifs <;> (try simp only [decide_eq_true_eq] at *) <;> omega

theorem mainORInstance_isTroopPlacement (x : MultiColoredCliqueInstance)
    (hk : 3 ≤ x.numColors) (hm : 3 ≤ (cleanEdges x).length) :
    IsTroopPlacement (mainORInstance x).budgetLata (mainORInstance x).budgetRaj
      (mainORInstance x).fLata (mainORInstance x).fRaj := by
  set k := x.numColors with ← hk_def
  set N := padSize k x.classSize with ← hN_def
  set m := (cleanEdges x).length with ← hm_def
  set ck2 := (colorPairsLt k).length with ← hck2_def
  set zCount := (N - 1) * k - ck2 + 1 with ← hzCount_def
  set totalV := k * N + k + m + zCount with ← htotalV_def
  set extra := 2 * m * k * N - (k * (2 * m + 1) + m + zCount) with ← hextra_def
  have hlt_v : ∀ v : {v // v ∈ (mainORInstance x).graph.vertices}, v.1 < totalV := by
    rintro ⟨v, hv⟩; simpa [mainORInstance_graph_vertices, totalV, zCount, ck2, m, N, k] using hv
  let e : Fin totalV ≃ {v // v ∈ (mainORInstance x).graph.vertices} :=
    { toFun := fun i =>
        ⟨i.1, by simp [mainORInstance_graph_vertices, totalV, zCount, ck2, m, N, k, i.2]⟩
      invFun := fun v => ⟨v.1, hlt_v v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he_val : ∀ i : Fin totalV, (e i).1 = i.1 := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · have hbg : k * (2 * m + 1) + m + zCount < 2 * m * k * N :=
      budget_gt_baseLata hk (padSize_ge_right _ _) hm
    have hsum : totalTroops (mainORInstance x).fLata = 2 * m * k * N := by
      rw [totalTroops_eq_sum]
      rw [← Fintype.sum_equiv e (fun i => (mainORInstance x).fLata (e i)) _ (fun _ => rfl)]
      have hfg : ∀ i : Fin totalV, (mainORInstance x).fLata (e i) =
          (if k * N ≤ i.1 ∧ i.1 < k * N + k then 2 * m + 1 else 0) +
          (if k * N + k ≤ i.1 ∧ i.1 < k * N + k + m then 1 else 0) +
          (if k * N + k + m ≤ i.1 then 1 else 0) +
          (if i.1 = k * N + k + m then extra else 0) := by
        intro i
        rw [mainORInstance_fLata x (e i)]
        simp only [hk_def, hN_def, hm_def, hck2_def, hzCount_def, hextra_def, he_val]
        have hi := i.2
        split_ifs <;> omega
      simp_rw [hfg, Finset.sum_add_distrib]
      have s1 : (∑ i : Fin totalV, if k * N ≤ i.1 ∧ i.1 < k * N + k then 2 * m + 1 else 0) =
          k * (2 * m + 1) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
        congr 1
        refine (Finset.card_bij (fun (c : Fin k) _ => (⟨k * N + c.1, by omega⟩ : Fin totalV))
          (fun c _ => by simp)
          (fun c1 _ c2 _ h => Fin.ext (by simp only [Fin.mk.injEq] at h; omega))
          (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.1 - k * N, by omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp only; omega)⟩)).symm.trans (by simp)
      have s2 : (∑ i : Fin totalV, if k * N + k ≤ i.1 ∧ i.1 < k * N + k + m then 1 else 0) = m := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          mul_one]
        refine (Finset.card_bij
          (fun (idx : Fin m) _ => (⟨k * N + k + idx.1, by omega⟩ : Fin totalV))
          (fun idx _ => by simp)
          (fun a _ b _ h => Fin.ext (by simp only [Fin.mk.injEq] at h; omega))
          (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.1 - (k * N + k), by omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp only; omega)⟩)).symm.trans (by simp)
      have s3 : (∑ i : Fin totalV, if k * N + k + m ≤ i.1 then 1 else 0) = zCount := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          mul_one]
        refine (Finset.card_bij
          (fun (t : Fin zCount) _ => (⟨k * N + k + m + t.1, by omega⟩ : Fin totalV))
          (fun t _ => by simp)
          (fun a _ b _ h => Fin.ext (by simp only [Fin.mk.injEq] at h; omega))
          (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.1 - (k * N + k + m), by omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp only; omega)⟩)).symm.trans (by simp)
      have s4 : (∑ i : Fin totalV, if i.1 = k * N + k + m then extra else 0) = extra := by
        have hz : 0 < zCount := by omega
        rw [Finset.sum_eq_single (⟨k * N + k + m, by omega⟩ : Fin totalV)]
        · simp
        · intro i _ hne
          have : i.1 ≠ k * N + k + m := fun h => hne (Fin.ext h)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [s1, s2, s3, s4]
      omega
    rw [hsum]; exact le_rfl
  · have hsum : totalTroops (mainORInstance x).fRaj = 2 * m * k * N := by
      rw [totalTroops_eq_sum]
      rw [← Fintype.sum_equiv e (fun i => (mainORInstance x).fRaj (e i)) _ (fun _ => rfl)]
      have hfg : ∀ i : Fin totalV, (mainORInstance x).fRaj (e i) =
          if i.1 < k * N then 2 * m else 0 := fun i => mainORInstance_fRaj x (e i)
      simp_rw [hfg]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      have hcard : (Finset.univ.filter fun i : Fin totalV => i.1 < k * N).card = k * N := by
        refine (Finset.card_bij (fun (u : Fin (k * N)) _ => (⟨u.1, by omega⟩ : Fin totalV))
          (fun u _ => by simp [u.2])
          (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
          (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm.trans (by simp)
      rw [hcard]; ring
    rw [hsum]; exact le_rfl
  · intro v
    rw [mainORInstance_fLata x v, mainORInstance_fRaj x v]
    simp only [hk_def, hN_def, hm_def]
    by_cases h : v.1 < k * N <;> simp [h]

theorem mainORInstance_adj_iff (x : MultiColoredCliqueInstance) (hk : 1 ≤ x.numColors)
    {u v : {w // w ∈ (mainORInstance x).graph.vertices}} :
    (mainORInstance x).graph.induced.Adj u v ↔
      (∃ c < x.numColors, ∃ j < padSize x.numColors x.classSize,
        (u.1 = x.numColors * padSize x.numColors x.classSize + c ∧
          v.1 = c * padSize x.numColors x.classSize + j) ∨
        (v.1 = x.numColors * padSize x.numColors x.classSize + c ∧
          u.1 = c * padSize x.numColors x.classSize + j)) ∨
      (∃ idx < (cleanEdges x).length,
        ((u.1 = x.numColors * padSize x.numColors x.classSize + x.numColors + idx ∧
          (v.1 = ((cleanEdges x).getD idx (0, 0)).1 ∨
            v.1 = ((cleanEdges x).getD idx (0, 0)).2)) ∨
        (v.1 = x.numColors * padSize x.numColors x.classSize + x.numColors + idx ∧
          (u.1 = ((cleanEdges x).getD idx (0, 0)).1 ∨
            u.1 = ((cleanEdges x).getD idx (0, 0)).2)))) ∨
      (∃ t < (padSize x.numColors x.classSize - 1) * x.numColors -
          (colorPairsLt x.numColors).length + 1,
        (u.1 = x.numColors * padSize x.numColors x.classSize + x.numColors +
          (cleanEdges x).length + t ∧ v.1 = x.numColors * padSize x.numColors x.classSize) ∨
        (v.1 = x.numColors * padSize x.numColors x.classSize + x.numColors +
          (cleanEdges x).length + t ∧ u.1 = x.numColors * padSize x.numColors x.classSize)) := by
  set k := x.numColors with ← hk_def
  set N := padSize k x.classSize with ← hN_def
  set es := cleanEdges x with ← hes_def
  set m := es.length with ← hm_def
  set ck2 := (colorPairsLt k).length with ← hck2_def
  set zCount := (N - 1) * k - ck2 + 1 with ← hzCount_def
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
  have hmem : ∀ a b : ℕ, (a, b) ∈ (mainORInstance x).graph.edges ↔
      (∃ c < k, ∃ j < N, a = k * N + c ∧ b = c * N + j) ∨
      (∃ idx < m, a = k * N + k + idx ∧
        (b = (es.getD idx (0, 0)).1 ∨ b = (es.getD idx (0, 0)).2)) ∨
      (∃ t < zCount, a = k * N + k + m + t ∧ b = k * N) := by
    intro a b
    simp only [mainORInstance_graph_edges, hk_def, hN_def, hes_def, hm_def, hck2_def, hzCount_def,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro ((⟨c, hc, j, hj, rfl, rfl⟩ | ⟨idx, hidx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
        ⟨t, ht, rfl, rfl⟩)
      · exact Or.inl ⟨c, hc, j, hj, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨idx, hidx, rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨idx, hidx, rfl, Or.inr rfl⟩)
      · exact Or.inr (Or.inr ⟨t, ht, rfl, rfl⟩)
    · rintro (⟨c, hc, j, hj, rfl, rfl⟩ | ⟨idx, hidx, rfl, rfl | rfl⟩ | ⟨t, ht, rfl, rfl⟩)
      · exact Or.inl (Or.inl ⟨c, hc, j, hj, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨idx, hidx, Or.inl ⟨rfl, rfl⟩⟩)
      · exact Or.inl (Or.inr ⟨idx, hidx, Or.inr ⟨rfl, rfl⟩⟩)
      · exact Or.inr ⟨t, ht, rfl, rfl⟩
  have hne_of : ∀ a b : ℕ, (a, b) ∈ (mainORInstance x).graph.edges → a ≠ b := by
    intro a b hab
    rw [hmem] at hab
    rcases hab with ⟨c, hc, j, hj, rfl, rfl⟩ | ⟨idx, hidx, rfl, h1 | h1⟩ | ⟨t, ht, rfl, rfl⟩
    · have hmul : (c + 1) * N ≤ k * N := Nat.mul_le_mul_right N hc
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    · set p := es[idx]
      have hp_mem : p ∈ es := List.getElem_mem hidx
      rw [List.getD_eq_getElem _ _ hidx] at h1
      have hb := cleanEdges_bounds hp_mem
      simp only [List.get_eq_getElem, hk_def, hN_def] at hb
      omega
    · set p := es[idx]
      have hp_mem : p ∈ es := List.getElem_mem hidx
      rw [List.getD_eq_getElem _ _ hidx] at h1
      have hb := cleanEdges_bounds hp_mem
      simp only [List.get_eq_getElem, hk_def, hN_def] at hb
      omega
    · omega
  constructor
  · rintro ⟨_, h1 | h2⟩
    · rw [hmem] at h1
      rcases h1 with ⟨c, hc, j, hj, h⟩ | ⟨idx, hidx, h⟩ | ⟨t, ht, h⟩
      · exact Or.inl ⟨c, hc, j, hj, Or.inl h⟩
      · exact Or.inr (Or.inl ⟨idx, hidx, Or.inl h⟩)
      · exact Or.inr (Or.inr ⟨t, ht, Or.inl h⟩)
    · rw [hmem] at h2
      rcases h2 with ⟨c, hc, j, hj, h⟩ | ⟨idx, hidx, h⟩ | ⟨t, ht, h⟩
      · exact Or.inl ⟨c, hc, j, hj, Or.inr h⟩
      · exact Or.inr (Or.inl ⟨idx, hidx, Or.inr h⟩)
      · exact Or.inr (Or.inr ⟨t, ht, Or.inr h⟩)
  · rintro (⟨c, hc, j, hj, h | h⟩ | ⟨idx, hidx, h | h⟩ | ⟨t, ht, h | h⟩)
    · have hm := (hmem u.1 v.1).mpr (Or.inl ⟨c, hc, j, hj, h⟩)
      exact ⟨hne_of _ _ hm, Or.inl hm⟩
    · have hm := (hmem v.1 u.1).mpr (Or.inl ⟨c, hc, j, hj, h⟩)
      exact ⟨(hne_of _ _ hm).symm, Or.inr hm⟩
    · have hm := (hmem u.1 v.1).mpr (Or.inr (Or.inl ⟨idx, hidx, h⟩))
      exact ⟨hne_of _ _ hm, Or.inl hm⟩
    · have hm := (hmem v.1 u.1).mpr (Or.inr (Or.inl ⟨idx, hidx, h⟩))
      exact ⟨(hne_of _ _ hm).symm, Or.inr hm⟩
    · have hm := (hmem u.1 v.1).mpr (Or.inr (Or.inr ⟨t, ht, h⟩))
      exact ⟨hne_of _ _ hm, Or.inl hm⟩
    · have hm := (hmem v.1 u.1).mpr (Or.inr (Or.inr ⟨t, ht, h⟩))
      exact ⟨(hne_of _ _ hm).symm, Or.inr hm⟩

private theorem mainORInstance_guard_vuln (x : MultiColoredCliqueInstance)
    (hk : 3 ≤ x.numColors) (hm : 3 ≤ (cleanEdges x).length)
    {t c : ℕ} (htc : t ≤ c) (hc : c < x.numColors)
    {A : Finset ℕ} (hA : A.card ≤ x.numColors)
    (hg : x.numColors * padSize x.numColors x.classSize + c ∈
      (mainORInstance x).graph.vertices) :
    IsVulnerableTo (mainORInstance x).graph.induced .raj
      (stateL x t) (stateR x A)
      ⟨x.numColors * padSize x.numColors x.classSize + c, hg⟩ := by
  classical
  set k := x.numColors with ← hk_def
  set N := padSize k x.classSize with ← hN_def
  set m := (cleanEdges x).length with ← hm_def
  have hN : k + 3 ≤ N := padSize_ge_right k x.classSize
  have hLval : stateL x t ⟨k * N + c, hg⟩ = 2 * m + 1 := by
    simp only [stateL, mainORInstance_fLata, hk_def, hN_def, hm_def]
    split_ifs <;> omega
  refine ⟨by rw [hLval]; omega, ?_⟩
  rw [hLval]
  let aliveJ : Finset (Fin N) := Finset.univ.filter fun j : Fin N => c * N + j.1 ∉ A
  have halive_card : 3 ≤ aliveJ.card := by
    have hcomp : (Finset.univ.filter fun j : Fin N => c * N + j.1 ∈ A).card ≤ A.card := by
      refine Finset.card_le_card_of_injOn (fun j : Fin N => c * N + j.1)
        (fun j hj => (Finset.mem_filter.mp hj).2)
        (fun j1 _ j2 _ h => Fin.ext (by dsimp only at h; omega))
    have hpart : aliveJ.card + (Finset.univ.filter fun j : Fin N => c * N + j.1 ∈ A).card = N := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        (p := fun j : Fin N => c * N + j.1 ∈ A)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      dsimp only [aliveJ]
      omega
    omega
  have hsum_ge : aliveJ.card * (2 * m) ≤
      neighborSum (mainORInstance x).graph.induced (stateR x A) ⟨k * N + c, hg⟩ := by
    rw [neighborSum_eq_sum_ite]
    let emb : Fin N ↪ {v // v ∈ (mainORInstance x).graph.vertices} :=
      { toFun := fun j =>
          ⟨c * N + j.1, by
            have hmul : (c + 1) * N ≤ k * N := Nat.mul_le_mul_right N hc
            rw [Nat.add_mul, Nat.one_mul] at hmul
            simp only [mainORInstance_graph_vertices, hk_def, hN_def, List.mem_range]
            omega⟩
        inj' := fun j1 j2 h => Fin.ext (by
          have h' := congrArg Subtype.val h; dsimp only at h'; omega) }
    have hemb_val : ∀ j : Fin N, (emb j).1 = c * N + j.1 := fun _ => rfl
    calc aliveJ.card * (2 * m)
        = ∑ _j ∈ aliveJ, (2 * m) := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ j ∈ aliveJ, (if (mainORInstance x).graph.induced.Adj ⟨k * N + c, hg⟩ (emb j)
            then stateR x A (emb j) else 0) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hnotA : c * N + j.1 ∉ A := (Finset.mem_filter.mp hj).2
          have hadj : (mainORInstance x).graph.induced.Adj ⟨k * N + c, hg⟩ (emb j) :=
            (mainORInstance_adj_iff x (by omega)).mpr (Or.inl ⟨c, hc, j.1, j.2, Or.inl ⟨rfl, rfl⟩⟩)
          have hmul : (c + 1) * N ≤ k * N := Nat.mul_le_mul_right N hc
          rw [Nat.add_mul, Nat.one_mul] at hmul
          have hlt : c * N + j.1 < k * N := by omega
          simp only [hadj, ↓reduceIte, stateR, hemb_val, hnotA, mainORInstance_fRaj, hk_def, hN_def,
            hm_def, hlt]
      _ = ∑ v ∈ aliveJ.map emb,
            (if (mainORInstance x).graph.induced.Adj ⟨k * N + c, hg⟩ v
              then stateR x A v else 0) := by
          rw [Finset.sum_map]
      _ ≤ ∑ v : {v // v ∈ (mainORInstance x).graph.vertices},
            (if (mainORInstance x).graph.induced.Adj ⟨k * N + c, hg⟩ v
              then stateR x A v else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  nlinarith

private theorem mainORInstance_no_lata_vuln_after_k (x : MultiColoredCliqueInstance)
    (hk : 3 ≤ x.numColors) (A : Finset ℕ) :
    ∀ v : {v // v ∈ (mainORInstance x).graph.vertices},
      ¬ IsVulnerableTo (mainORInstance x).graph.induced .lata
        (stateL x x.numColors) (stateR x A) v := by
  classical
  set k := x.numColors with ← hk_def
  set N := padSize k x.classSize with ← hN_def
  set es := cleanEdges x with ← hes_def
  set m := es.length with ← hm_def
  intro v ⟨hpos, hlt⟩
  have hvU : v.1 < k * N ∧ v.1 ∉ A := by
    simp only [stateR, mainORInstance_fRaj, hk_def, hN_def, hes_def, hm_def] at hpos
    split_ifs at hpos <;> simp_all
  have hRval : stateR x A v = 2 * m := by
    simp only [stateR, hvU.2, ↓reduceIte, mainORInstance_fRaj, hk_def, hN_def, hes_def, hm_def,
      hvU.1]
  rw [hRval] at hlt
  have hsum_le : neighborSum (mainORInstance x).graph.induced (stateL x k) v ≤ m := by
    rw [neighborSum_eq_sum_ite]
    let Wset : Finset {w // w ∈ (mainORInstance x).graph.vertices} :=
      Finset.univ.filter fun w => k * N + k ≤ w.1 ∧ w.1 < k * N + k + m
    have hzero : ∀ w : {w // w ∈ (mainORInstance x).graph.vertices}, w ∉ Wset →
        (if (mainORInstance x).graph.induced.Adj v w then stateL x k w else 0) = 0 := by
      intro w hw
      simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hw
      split_ifs with hadj
      · rw [mainORInstance_adj_iff x (by omega)] at hadj
        simp only [hk_def, hN_def, hes_def, hm_def] at hadj
        rcases hadj with ⟨c, hc, j, hj, h | h⟩ | ⟨idx, hidx, h | h⟩ | ⟨t, ht, h | h⟩
        · omega
        · simp only [stateL, hk_def, hN_def]; split_ifs <;> omega
        · omega
        · omega
        · omega
        · omega
      · rfl
    have hsub : (∑ w : {w // w ∈ (mainORInstance x).graph.vertices},
          if (mainORInstance x).graph.induced.Adj v w then stateL x k w else 0) =
        ∑ w ∈ Wset, if (mainORInstance x).graph.induced.Adj v w then stateL x k w else 0 :=
      (Finset.sum_subset (Finset.subset_univ Wset) fun w _ hw => hzero w hw).symm
    have hle1 : ∀ w ∈ Wset,
        (if (mainORInstance x).graph.induced.Adj v w then stateL x k w else 0) ≤ 1 := by
      intro w hw
      simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      split_ifs
      · simp only [stateL, mainORInstance_fLata, hk_def, hN_def, hes_def, hm_def]
        split_ifs <;> omega
      · exact Nat.zero_le 1
    have hcardW : Wset.card = m := by
      refine (Finset.card_bij
        (fun (idx : Fin m) _ =>
          (⟨k * N + k + idx.1, by
            simp only [mainORInstance_graph_vertices, hk_def, hN_def, hes_def, hm_def,
              List.mem_range]
            omega⟩ : {w // w ∈ (mainORInstance x).graph.vertices}))
        (fun idx _ => by simp [Wset])
        (fun a _ b _ h => Fin.ext (by
          have h' := congrArg Subtype.val h; dsimp only at h'; omega))
        (fun w hw => by
          simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact ⟨⟨w.1 - (k * N + k), by omega⟩, Finset.mem_univ _,
            Subtype.ext (by dsimp only; omega)⟩)).symm.trans (by simp)
    calc (∑ u : {w // w ∈ (mainORInstance x).graph.vertices},
            if (mainORInstance x).graph.induced.Adj v u then stateL x k u else 0)
        = ∑ w ∈ Wset, if (mainORInstance x).graph.induced.Adj v w then stateL x k w else 0 := hsub
      _ ≤ ∑ _w ∈ Wset, 1 := Finset.sum_le_sum hle1
      _ = Wset.card := by simp
      _ = m := hcardW
  omega

private theorem mainORInstance_edge_vuln_iff (x : MultiColoredCliqueInstance)
    (hk : 3 ≤ x.numColors) (hm : 3 ≤ (cleanEdges x).length)
    (A : Finset ℕ) (fL : {v // v ∈ (mainORInstance x).graph.vertices} → ℕ)
    {idx : ℕ} (hidx : idx < (cleanEdges x).length)
    (hw : x.numColors * padSize x.numColors x.classSize + x.numColors + idx ∈
      (mainORInstance x).graph.vertices)
    (hfLw : fL ⟨x.numColors * padSize x.numColors x.classSize + x.numColors + idx, hw⟩ = 1) :
    IsVulnerableTo (mainORInstance x).graph.induced .raj fL (stateR x A)
      ⟨x.numColors * padSize x.numColors x.classSize + x.numColors + idx, hw⟩ ↔
      ¬ ((cleanEdges x).getD idx (0, 0)).1 ∈ A ∨
        ¬ ((cleanEdges x).getD idx (0, 0)).2 ∈ A := by
  classical
  set k := x.numColors with ← hk_def
  set N := padSize k x.classSize with ← hN_def
  set es := cleanEdges x with ← hes_def
  set m := es.length with ← hm_def
  set p := es[idx] with ← hp_def
  have hge : es.getD idx (0, 0) = p := List.getD_eq_getElem _ _ hidx
  have hp_mem : p ∈ es := List.getElem_mem hidx
  have hb := cleanEdges_bounds hp_mem
  simp only [List.get_eq_getElem, hp_def, hk_def, hN_def] at hb
  have he1_mem : p.1 ∈ (mainORInstance x).graph.vertices := by
    simp only [mainORInstance_graph_vertices, hk_def, hN_def, hes_def, hm_def, List.mem_range]
    omega
  have he2_mem : p.2 ∈ (mainORInstance x).graph.vertices := by
    simp only [mainORInstance_graph_vertices, hk_def, hN_def, hes_def, hm_def, List.mem_range]
    omega
  have hne12 : (⟨p.1, he1_mem⟩ : {v // v ∈ (mainORInstance x).graph.vertices}) ≠ ⟨p.2, he2_mem⟩ :=
    fun h => Nat.ne_of_lt hb.1 (congrArg Subtype.val h)
  have hns : neighborSum (mainORInstance x).graph.induced (stateR x A) ⟨k * N + k + idx, hw⟩ =
      stateR x A ⟨p.1, he1_mem⟩ + stateR x A ⟨p.2, he2_mem⟩ := by
    rw [neighborSum_eq_sum_ite]
    have hadj_only : ∀ v : {v // v ∈ (mainORInstance x).graph.vertices},
        (mainORInstance x).graph.induced.Adj ⟨k * N + k + idx, hw⟩ v ↔
          v = ⟨p.1, he1_mem⟩ ∨ v = ⟨p.2, he2_mem⟩ := by
      intro v
      rw [mainORInstance_adj_iff x (by omega)]
      simp only [hk_def, hN_def, hes_def, hm_def]
      constructor
      · rintro (⟨c, hc, j, hj, h | h⟩ | ⟨idx', hidx', h | h⟩ | ⟨t, ht, h | h⟩)
        · omega
        · have hmul : (c + 1) * N ≤ k * N := Nat.mul_le_mul_right N hc
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        · have hidx_eq : idx' = idx := by omega
          subst hidx_eq
          rw [hge] at h
          rcases h.2 with hv1 | hv2
          · exact Or.inl (Subtype.ext hv1)
          · exact Or.inr (Subtype.ext hv2)
        · set p' := es[idx'] with ← hp'_def
          have hp'_mem : p' ∈ es := List.getElem_mem hidx'
          have hge' : es.getD idx' (0, 0) = p' := List.getD_eq_getElem _ _ hidx'
          rw [hge'] at h
          have hb' := cleanEdges_bounds hp'_mem
          simp only [List.get_eq_getElem, hp'_def, hk_def, hN_def] at hb'
          rcases h.2 with h1 | h1 <;> omega
        · omega
        · omega
      · rintro (rfl | rfl)
        · exact Or.inr (Or.inl ⟨idx, hidx, Or.inl ⟨rfl, Or.inl (congrArg Prod.fst hge.symm)⟩⟩)
        · exact Or.inr (Or.inl ⟨idx, hidx, Or.inl ⟨rfl, Or.inr (congrArg Prod.snd hge.symm)⟩⟩)
    rw [← Finset.sum_subset (s₁ := {⟨p.1, he1_mem⟩, ⟨p.2, he2_mem⟩}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne12]
      have ha1 : (mainORInstance x).graph.induced.Adj ⟨k * N + k + idx, hw⟩ ⟨p.1, he1_mem⟩ :=
        (hadj_only _).mpr (Or.inl rfl)
      have ha2 : (mainORInstance x).graph.induced.Adj ⟨k * N + k + idx, hw⟩ ⟨p.2, he2_mem⟩ :=
        (hadj_only _).mpr (Or.inr rfl)
      simp only [ha1, ha2, ↓reduceIte]
    · intro v _ hv
      have hna : ¬ (mainORInstance x).graph.induced.Adj ⟨k * N + k + idx, hw⟩ v := by
        rw [hadj_only]; simp only [Finset.mem_insert, Finset.mem_singleton] at hv; exact hv
      simp only [hna, ↓reduceIte]
  rw [hge]
  simp only [isVulnerableTo_raj_iff, hfLw, Nat.zero_lt_one, true_and]
  change 1 < neighborSum (mainORInstance x).graph.induced (stateR x A) ⟨k * N + k + idx, hw⟩ ↔ _
  rw [hns]
  have hr1 : stateR x A ⟨p.1, he1_mem⟩ = if p.1 ∈ A then 0 else 2 * m := by
    have hlt1 : p.1 < k * N := lt_trans hb.1 hb.2.1
    simp [stateR, mainORInstance_fRaj, hk_def, hN_def, hes_def, hm_def, hlt1]
  have hr2 : stateR x A ⟨p.2, he2_mem⟩ = if p.2 ∈ A then 0 else 2 * m := by
    have hlt2 : p.2 < k * N := hb.2.1
    simp [stateR, mainORInstance_fRaj, hk_def, hN_def, hes_def, hm_def, hlt2]
  rw [hr1, hr2]
  by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> simp [h1, h2] <;> omega

private theorem evalRajSuffix_guards (x : MultiColoredCliqueInstance)
    (hk : 3 ≤ x.numColors) (hm : 3 ≤ (cleanEdges x).length)
    {A : Finset ℕ} (hA : A.card ≤ x.numColors) :
    ∀ (r t : ℕ), t + r = x.numColors →
      evalRajSuffix (stateL x t) (stateR x A)
        ((List.range r).map fun i => x.numColors * padSize x.numColors x.classSize + (t + i)) =
        stateL x x.numColors := by
  set k := x.numColors with ← hk_def
  set N := padSize k x.classSize with ← hN_def
  intro r
  induction r with
  | zero =>
      intro t ht
      have : t = k := by omega
      subst this; rfl
  | succ r ih =>
      intro t ht
      have ht_lt : t < k := by omega
      have hmap : ((List.range (r + 1)).map fun i => k * N + (t + i)) =
          (k * N + t) :: (List.range r).map fun i => k * N + ((t + 1) + i) := by
        apply List.ext_getElem (by simp)
        intro i hi _
        cases i with
        | zero => simp
        | succ i => simp [Nat.add_assoc, Nat.add_comm 1 i]
      rw [hmap]
      simp only [evalRajSuffix_cons]
      have hgt : k * N + t ∈ (mainORInstance x).graph.vertices := by
        simp only [mainORInstance_graph_vertices, hk_def, hN_def, List.mem_range]; omega
      have hvul := mainORInstance_guard_vuln x hk hm (le_refl t) ht_lt hA hgt
      simp only [hk_def, hN_def] at hvul
      have hclear : clearAt (stateL x t) ⟨k * N + t, hgt⟩ = stateL x (t + 1) := by
        funext v
        by_cases hv : v = ⟨k * N + t, hgt⟩
        · subst hv; simp [stateL, hk_def, hN_def]
        · have hne : v.1 ≠ k * N + t := fun h => hv (Subtype.ext h)
          rw [clearAt_of_ne _ hv]
          simp only [stateL, hk_def, hN_def]
          split_ifs <;> omega
      simp only [hgt, ↓reduceDIte, hvul, ↓reduceIte, hclear]
      exact ih (t + 1) (by omega)

private theorem evalRajSuffix_edges (x : MultiColoredCliqueInstance)
    (hk : 3 ≤ x.numColors) (hm : 3 ≤ (cleanEdges x).length) (A : Finset ℕ) :
    ∀ (r s : ℕ), s + r = (cleanEdges x).length →
      evalRajSuffix
        (fun v =>
          if x.numColors * padSize x.numColors x.classSize + x.numColors ≤ v.1 ∧
              v.1 < x.numColors * padSize x.numColors x.classSize + x.numColors + s then
            let idx := v.1 - (x.numColors * padSize x.numColors x.classSize + x.numColors)
            if ((cleanEdges x).getD idx (0, 0)).1 ∈ A ∧
                ((cleanEdges x).getD idx (0, 0)).2 ∈ A then 1 else 0
          else stateL x x.numColors v)
        (stateR x A)
        ((List.range r).map fun i =>
          x.numColors * padSize x.numColors x.classSize + x.numColors + (s + i)) =
      finalL x A := by
  classical
  set k := x.numColors with ← hk_def
  set N := padSize k x.classSize with ← hN_def
  set es := cleanEdges x with ← hes_def
  set m := es.length with ← hm_def
  intro r
  induction r with
  | zero =>
      intro s hs
      have hsm : s = m := by omega
      subst hsm
      funext v
      simp only [List.range_zero, List.map_nil, evalRajSuffix_nil, finalL, stateL, hk_def, hN_def,
        hes_def, hm_def]
      split_ifs <;> omega
  | succ r ih =>
      intro s hs
      have hs_lt : s < m := by omega
      have hmap : ((List.range (r + 1)).map fun i => k * N + k + (s + i)) =
          (k * N + k + s) :: (List.range r).map fun i => k * N + k + ((s + 1) + i) := by
        apply List.ext_getElem (by simp)
        intro i hi _
        cases i with
        | zero => simp
        | succ i => simp [Nat.add_assoc, Nat.add_comm 1 i]
      rw [hmap]
      simp only [evalRajSuffix_cons]
      have hws : k * N + k + s ∈ (mainORInstance x).graph.vertices := by
        simp only [mainORInstance_graph_vertices, hk_def, hN_def, hes_def, hm_def, List.mem_range]
        omega
      set fCur : {v // v ∈ (mainORInstance x).graph.vertices} → ℕ :=
        fun v =>
          if k * N + k ≤ v.1 ∧ v.1 < k * N + k + s then
            let idx := v.1 - (k * N + k)
            if (es.getD idx (0, 0)).1 ∈ A ∧ (es.getD idx (0, 0)).2 ∈ A then 1 else 0
          else stateL x k v
      have hfCur_s : fCur ⟨k * N + k + s, hws⟩ = 1 := by
        simp only [fCur, stateL, mainORInstance_fLata, hk_def, hN_def, hes_def, hm_def]
        split_ifs <;> omega
      have hvul_iff := mainORInstance_edge_vuln_iff x hk hm A fCur hs_lt hws hfCur_s
      simp only [hk_def, hN_def, hes_def] at hvul_iff
      have hnext : (if IsVulnerableTo (mainORInstance x).graph.induced .raj fCur (stateR x A)
            ⟨k * N + k + s, hws⟩ then clearAt fCur ⟨k * N + k + s, hws⟩ else fCur) =
          (fun v =>
            if k * N + k ≤ v.1 ∧ v.1 < k * N + k + (s + 1) then
              let idx := v.1 - (k * N + k)
              if (es.getD idx (0, 0)).1 ∈ A ∧ (es.getD idx (0, 0)).2 ∈ A then 1 else 0
            else stateL x k v) := by
        funext v
        by_cases hv : v = ⟨k * N + k + s, hws⟩
        · subst hv
          by_cases hprot : (es.getD s (0, 0)).1 ∈ A ∧ (es.getD s (0, 0)).2 ∈ A
          · have hnv : ¬ IsVulnerableTo (mainORInstance x).graph.induced .raj fCur (stateR x A)
                ⟨k * N + k + s, hws⟩ := by
              rw [hvul_iff]; tauto
            simp only [hnv, ↓reduceIte, hfCur_s]
            have hsub : k * N + k + s - (k * N + k) = s := by omega
            split_ifs with h1 h2
            · rfl
            · rw [hsub] at h2; exact (h2 hprot).elim
            · omega
          · have hvul : IsVulnerableTo (mainORInstance x).graph.induced .raj fCur (stateR x A)
                ⟨k * N + k + s, hws⟩ := by
              rw [hvul_iff]
              by_cases h1 : (es.getD s (0, 0)).1 ∈ A
              · exact Or.inr fun h2 => hprot ⟨h1, h2⟩
              · exact Or.inl h1
            simp only [hvul, ↓reduceIte, clearAt_self]
            have hsub : k * N + k + s - (k * N + k) = s := by omega
            split_ifs with h1 h2
            · rw [hsub] at h2; exact (hprot h2).elim
            · rfl
            · omega
        · have hne : v.1 ≠ k * N + k + s := fun h => hv (Subtype.ext h)
          by_cases hvul : IsVulnerableTo (mainORInstance x).graph.induced .raj fCur (stateR x A)
              ⟨k * N + k + s, hws⟩
          · simp only [hvul, ↓reduceIte, clearAt_of_ne _ hv, fCur]
            split_ifs <;> omega
          · simp only [hvul, ↓reduceIte, fCur]
            split_ifs <;> omega
      simp only [hws, ↓reduceDIte]
      rw [hnext]
      exact ih (s + 1) (by omega)

private theorem evalRajSuffix_append {G : Cslib.Complexity.Graph}
    (f₁ f₂ : {v // v ∈ G.vertices} → ℕ) (σ₁ σ₂ : List ℕ) :
    evalRajSuffix f₁ f₂ (σ₁ ++ σ₂) = evalRajSuffix (evalRajSuffix f₁ f₂ σ₁) f₂ σ₂ := by
  induction σ₁ generalizing f₁ with
  | nil => rfl
  | cons i σ₁' ih => simp only [List.cons_append, evalRajSuffix_cons]; exact ih _

private theorem mainORInstance_evalRajSuffix_from (x : MultiColoredCliqueInstance)
    (hk : 3 ≤ x.numColors) (hm : 3 ≤ (cleanEdges x).length)
    {t : ℕ} (ht : t ≤ x.numColors) {A : Finset ℕ} (hA : A.card ≤ x.numColors) :
    evalRajSuffix (stateL x t) (stateR x A) ((mainORInstance x).rajPlan.drop t) =
      finalL x A := by
  set k := x.numColors with ← hk_def
  set N := padSize k x.classSize with ← hN_def
  set es := cleanEdges x with ← hes_def
  set m := es.length with ← hm_def
  have hdrop : (mainORInstance x).rajPlan.drop t =
      ((List.range (k - t)).map fun i => k * N + (t + i)) ++
        ((List.range m).map fun i => k * N + k + (0 + i)) := by
    apply List.ext_getElem (by
      simp only [mainORInstance_rajPlan, hk_def, hes_def, hm_def, List.length_drop, List.length_map,
        List.length_range, List.length_append]
      omega)
    intro i hi _
    simp only [mainORInstance_rajPlan, hk_def, hes_def, hm_def, List.length_drop, List.length_map,
      List.length_range] at hi
    rw [List.getElem_drop]
    simp only [mainORInstance_rajPlan, hk_def, hN_def, hes_def, hm_def, List.getElem_map,
      List.getElem_range]
    by_cases h1 : i < k - t
    · rw [List.getElem_append_left (by simpa using h1), List.getElem_map, List.getElem_range]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt h1)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      omega
  rw [hdrop, evalRajSuffix_append, evalRajSuffix_guards x hk hm hA (k - t) t (by omega)]
  have h0 := evalRajSuffix_edges x hk hm A m 0 (Nat.zero_add m)
  convert h0 using 2
  funext v
  split_ifs <;> omega

theorem mainORInstance_final_counts (x : MultiColoredCliqueInstance)
    (hk : 3 ≤ x.numColors) (hm : 3 ≤ (cleanEdges x).length)
    {A : Finset ℕ} (hA_sub : ∀ u ∈ A, u < x.numColors * padSize x.numColors x.classSize) :
    territories (stateR x A) = x.numColors * padSize x.numColors x.classSize - A.card ∧
    totalTroops (stateR x A) =
      (x.numColors * padSize x.numColors x.classSize - A.card) * (2 * (cleanEdges x).length) ∧
    territories (finalL x A) =
      ((Finset.range (cleanEdges x).length).filter fun idx =>
        ((cleanEdges x).getD idx (0, 0)).1 ∈ A ∧
        ((cleanEdges x).getD idx (0, 0)).2 ∈ A).card +
        ((padSize x.numColors x.classSize - 1) * x.numColors -
          (colorPairsLt x.numColors).length + 1) ∧
    totalTroops (finalL x A) =
      2 * (cleanEdges x).length * x.numColors * padSize x.numColors x.classSize -
        x.numColors * (2 * (cleanEdges x).length + 1) -
        ((cleanEdges x).length - ((Finset.range (cleanEdges x).length).filter fun idx =>
          ((cleanEdges x).getD idx (0, 0)).1 ∈ A ∧
          ((cleanEdges x).getD idx (0, 0)).2 ∈ A).card) := by
  set k := x.numColors with ← hk_def
  set N := padSize k x.classSize with ← hN_def
  set es := cleanEdges x with ← hes_def
  set m := es.length with ← hm_def
  set ck2 := (colorPairsLt k).length with ← hck2_def
  set zCount := (N - 1) * k - ck2 + 1 with ← hzCount_def
  set totalV := k * N + k + m + zCount with ← htotalV_def
  set extra := 2 * m * k * N - (k * (2 * m + 1) + m + zCount) with ← hextra_def
  set prot := (Finset.range m).filter fun idx =>
    (es.getD idx (0, 0)).1 ∈ A ∧ (es.getD idx (0, 0)).2 ∈ A
  have hlt_v : ∀ v : {v // v ∈ (mainORInstance x).graph.vertices}, v.1 < totalV := by
    rintro ⟨v, hv⟩; simpa [mainORInstance_graph_vertices, totalV, zCount, ck2, m, es, N, k] using hv
  let e : Fin totalV ≃ {v // v ∈ (mainORInstance x).graph.vertices} :=
    { toFun := fun i =>
        ⟨i.1, by simp [mainORInstance_graph_vertices, totalV, zCount, ck2, m, es, N, k, i.2]⟩
      invFun := fun v => ⟨v.1, hlt_v v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he_val : ∀ i : Fin totalV, (e i).1 = i.1 := fun _ => rfl
  have htR : territories (stateR x A) = k * N - A.card := by
    rw [← territories_comp_equiv_fwd e (stateR x A), territories_eq_card_filter]
    simp only [Function.comp_apply]
    have hcard : (Finset.univ.filter fun i : Fin totalV => 0 < stateR x A (e i)).card =
        ((Finset.range (k * N)) \ A).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, stateR, mainORInstance_fRaj,
          hk_def, hN_def, hes_def, hm_def, he_val] at hi
        simp only [Finset.mem_sdiff, Finset.mem_range]
        by_cases h1 : i.1 ∈ A
        · simp only [h1, ↓reduceIte] at hi; omega
        · simp only [h1, ↓reduceIte] at hi
          by_cases h2 : i.1 < k * N
          · exact ⟨h2, h1⟩
          · simp only [h2, ↓reduceIte] at hi; omega
      · intro a _ b _ h; exact Fin.ext h
      · intro u hu
        simp only [Finset.mem_sdiff, Finset.mem_range] at hu
        refine ⟨⟨u, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, stateR, mainORInstance_fRaj,
          hk_def, hN_def, hes_def, hm_def, he_val, hu.2, ↓reduceIte, hu.1]
        omega
    rw [hcard, Finset.card_sdiff_of_subset (fun u hu => Finset.mem_range.mpr (hA_sub u hu)),
      Finset.card_range]
  have htrR : totalTroops (stateR x A) = (k * N - A.card) * (2 * m) := by
    rw [← totalTroops_comp_equiv_fwd e (stateR x A), totalTroops_eq_sum]
    simp only [Function.comp_apply]
    have hval : ∀ i : Fin totalV, stateR x A (e i) =
        if 0 < stateR x A (e i) then 2 * m else 0 := by
      intro i
      simp only [stateR, mainORInstance_fRaj, hk_def, hN_def, hes_def, hm_def, he_val]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl fun i _ => hval i]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have h1 : (Finset.univ.filter fun i : Fin totalV => 0 < stateR x A (e i)).card =
        territories (stateR x A) := by
      rw [← territories_comp_equiv_fwd e]; rfl
    rw [h1, htR]
  have hbg : k * (2 * m + 1) + m + zCount < 2 * m * k * N :=
    budget_gt_baseLata hk (padSize_ge_right _ _) hm
  have hprot_le : prot.card ≤ m :=
    (Finset.card_filter_le _ _).trans (by simp)
  have htL : territories (finalL x A) = prot.card + zCount := by
    rw [← territories_comp_equiv_fwd e (finalL x A), territories_eq_card_filter]
    simp only [Function.comp_apply]
    set S := Finset.univ.filter fun i : Fin totalV => 0 < finalL x A (e i)
    set S1 := Finset.univ.filter fun i : Fin totalV =>
      k * N + k ≤ i.1 ∧ i.1 < k * N + k + m ∧
        (es.getD (i.1 - (k * N + k)) (0, 0)).1 ∈ A ∧
        (es.getD (i.1 - (k * N + k)) (0, 0)).2 ∈ A
    set S2 := Finset.univ.filter fun i : Fin totalV => k * N + k + m ≤ i.1
    have hS : S = S1 ∪ S2 := by
      ext i
      have hi := i.2
      simp only [S, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        finalL, mainORInstance_fLata, hk_def, hN_def, hes_def, hm_def, hck2_def, hzCount_def,
        hextra_def, he_val]
      split_ifs <;> simp_all <;> omega
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; omega
    have hS1 : S1.card = prot.card := by
      refine Finset.card_bij (fun i _ => i.1 - (k * N + k)) ?_ ?_ ?_
      · intro i hi
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [prot, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hi.2.2.1, hi.2.2.2⟩
      · intro a ha b hb h
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by omega)
      · intro idx hidx
        simp only [prot, Finset.mem_filter, Finset.mem_range] at hidx
        refine ⟨⟨k * N + k + idx, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub : k * N + k + idx - (k * N + k) = idx := by omega
        rw [hsub]
        exact ⟨by omega, by omega, hidx.2.1, hidx.2.2⟩
    have hS2 : S2.card = zCount := by
      rw [← Finset.card_range zCount]
      refine Finset.card_bij (fun i _ => i.1 - (k * N + k + m)) ?_ ?_ ?_
      · intro i hi
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr (by have := i.2; omega)
      · intro a ha b hb h
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by omega)
      · intro t ht
        have htl := Finset.mem_range.mp ht
        refine ⟨⟨k * N + k + m + t, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hS, Finset.card_union_of_disjoint hdisj, hS1, hS2]
  have htrL : totalTroops (finalL x A) =
      2 * m * k * N - k * (2 * m + 1) - (m - prot.card) := by
    rw [← totalTroops_comp_equiv_fwd e (finalL x A), totalTroops_eq_sum]
    simp only [Function.comp_apply]
    have hval : ∀ i : Fin totalV, finalL x A (e i) =
        (if 0 < finalL x A (e i) then 1 else 0) +
        (if i.1 = k * N + k + m then extra else 0) := by
      intro i
      simp only [finalL, mainORInstance_fLata, hk_def, hN_def, hes_def, hm_def, hck2_def,
        hzCount_def, hextra_def, he_val]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl fun i _ => hval i, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin totalV, if 0 < finalL x A (e i) then 1 else 0) =
        prot.card + zCount := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
      have : (Finset.univ.filter fun i : Fin totalV => 0 < finalL x A (e i)).card =
          territories (finalL x A) := by
        rw [← territories_comp_equiv_fwd e]; rfl
      rw [this, htL]
    have h2 : (∑ i : Fin totalV, if i.1 = k * N + k + m then extra else 0) = extra := by
      have hz : 0 < zCount := by omega
      rw [Finset.sum_eq_single (⟨k * N + k + m, by omega⟩ : Fin totalV)]
      · simp
      · intro i _ hne
        have : i.1 ≠ k * N + k + m := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1, h2]
    omega
  exact ⟨htR, htrR, htL, htrL⟩

theorem mainORInstance_eval_forward (x : MultiColoredCliqueInstance)
    (hk : 3 ≤ x.numColors) (hm : 3 ≤ (cleanEdges x).length)
    (f : Fin x.numColors → Fin x.classSize) :
    evalResponse (mainORInstance x).fLata (mainORInstance x).fRaj
      ((List.range x.numColors).map fun c =>
        if hc : c < x.numColors then c * padSize x.numColors x.classSize + (f ⟨c, hc⟩).1 else 0)
      (mainORInstance x).rajPlan =
      some (finalL x (Finset.univ.image fun c : Fin x.numColors =>
          c.1 * padSize x.numColors x.classSize + (f c).1),
        stateR x (Finset.univ.image fun c : Fin x.numColors =>
          c.1 * padSize x.numColors x.classSize + (f c).1)) := by
  classical
  revert f
  set k := x.numColors with ← hk_def
  set n := x.classSize with ← hn_def
  set N := padSize k n with ← hN_def
  intro f
  have hnN : n ≤ N := padSize_ge_left k n
  let uOf : ℕ → ℕ := fun c => if hc : c < k then c * N + (f ⟨c, hc⟩).1 else 0
  let prefixA : ℕ → Finset ℕ := fun t => (Finset.range t).image uOf
  have hstep : ∀ (r t : ℕ), t + r = k →
      evalResponse (stateL x t) (stateR x (prefixA t))
        ((List.range r).map fun i => uOf (t + i))
        ((mainORInstance x).rajPlan.drop t) =
      some (finalL x (prefixA k), stateR x (prefixA k)) := by
    intro r
    induction r with
    | zero =>
        intro t ht
        have htk : t = k := by omega
        subst htk
        simp only [List.range_zero, List.map_nil, evalResponse_nil]
        have hno := mainORInstance_no_lata_vuln_after_k x hk (prefixA k)
        simp only [hk_def] at hno
        have hcard : (prefixA k).card ≤ k :=
          (Finset.card_image_le).trans (by simp)
        split_ifs
        have hfin := mainORInstance_evalRajSuffix_from x hk hm le_rfl hcard
        simp only [hk_def] at hfin
        exact congrArg Option.some (Prod.ext hfin rfl)
    | succ r ih =>
        intro t ht
        have ht_lt : t < k := by omega
        have hmap : ((List.range (r + 1)).map fun i => uOf (t + i)) =
            uOf t :: (List.range r).map fun i => uOf ((t + 1) + i) := by
          apply List.ext_getElem (by simp)
          intro i hi _
          cases i with
          | zero => simp
          | succ i => simp [Nat.add_assoc, Nat.add_comm 1 i]
        have hdrop : (mainORInstance x).rajPlan.drop t =
            (k * N + t) :: (mainORInstance x).rajPlan.drop (t + 1) := by
          have ht_len : t < (mainORInstance x).rajPlan.length := by
            simp only [mainORInstance_rajPlan, hk_def, List.length_map, List.length_range]; omega
          rw [List.drop_eq_getElem_cons ht_len]
          simp [mainORInstance_rajPlan, hk_def, hn_def, hN_def]
        have hu_eq : uOf t = t * N + (f ⟨t, ht_lt⟩).1 := by simp [uOf, ht_lt]
        have hj_lt : (f ⟨t, ht_lt⟩).1 < N := lt_of_lt_of_le (f ⟨t, ht_lt⟩).2 hnN
        have hu_lt : uOf t < k * N := by
          rw [hu_eq]
          have hmul : (t + 1) * N ≤ k * N := Nat.mul_le_mul_right N ht_lt
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        have hu_mem : uOf t ∈ (mainORInstance x).graph.vertices := by
          simp only [mainORInstance_graph_vertices, hk_def, hn_def, hN_def, List.mem_range]; omega
        have hu_notA : uOf t ∉ prefixA t := by
          intro hmem
          obtain ⟨s, hs, hEq⟩ := Finset.mem_image.mp hmem
          have hs_lt : s < t := Finset.mem_range.mp hs
          have hs_eq : uOf s = s * N + (f ⟨s, lt_trans hs_lt ht_lt⟩).1 := by
            simp [uOf, lt_trans hs_lt ht_lt]
          rw [hs_eq, hu_eq] at hEq
          have hd := congrArg (· / N) hEq
          rw [(div_mod_unique (lt_of_lt_of_le (f ⟨s, lt_trans hs_lt ht_lt⟩).2 hnN)).1,
            (div_mod_unique hj_lt).1] at hd
          omega
        have hg_mem : k * N + t ∈ (mainORInstance x).graph.vertices := by
          simp only [mainORInstance_graph_vertices, hk_def, hn_def, hN_def, List.mem_range]; omega
        have hvulL : IsVulnerableTo (mainORInstance x).graph.induced .lata
            (stateL x t) (stateR x (prefixA t)) ⟨uOf t, hu_mem⟩ := by
          have hRval : stateR x (prefixA t) ⟨uOf t, hu_mem⟩ = 2 * (cleanEdges x).length := by
            simp only [stateR, hu_notA, ↓reduceIte, mainORInstance_fRaj, hk_def, hn_def, hN_def,
              hu_lt]
          refine ⟨by omega, ?_⟩
          rw [hRval]
          have hadj : (mainORInstance x).graph.induced.Adj ⟨uOf t, hu_mem⟩ ⟨k * N + t, hg_mem⟩ :=
            (mainORInstance_adj_iff x (by omega)).mpr
              (Or.inl ⟨t, ht_lt, (f ⟨t, ht_lt⟩).1, hj_lt, Or.inr ⟨rfl, hu_eq⟩⟩)
          have hge : stateL x t ⟨k * N + t, hg_mem⟩ ≤
              neighborSum (mainORInstance x).graph.induced (stateL x t) ⟨uOf t, hu_mem⟩ := by
            rw [neighborSum_eq_sum_ite]
            have hle := Finset.single_le_sum (f := fun w =>
                if (mainORInstance x).graph.induced.Adj ⟨uOf t, hu_mem⟩ w then
                  stateL x t w else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨k * N + t, hg_mem⟩)
            simp only [hadj, ↓reduceIte] at hle
            exact hle
          have hLval : stateL x t ⟨k * N + t, hg_mem⟩ = 2 * (cleanEdges x).length + 1 := by
            simp only [stateL, mainORInstance_fLata, hk_def, hn_def, hN_def]; split_ifs <;> omega
          omega
        have hA1 : insert (uOf t) (prefixA t) = prefixA (t + 1) := by
          simp [prefixA, Finset.range_add_one, Finset.image_insert]
        have hclearR : clearAt (stateR x (prefixA t)) ⟨uOf t, hu_mem⟩ =
            stateR x (prefixA (t + 1)) := by
          funext v
          rw [← hA1]
          by_cases hv : v = ⟨uOf t, hu_mem⟩
          · subst hv; simp [stateR]
          · have hne : v.1 ≠ uOf t := fun h => hv (Subtype.ext h)
            rw [clearAt_of_ne _ hv]
            simp [stateR, hne]
        have hcard1 : (prefixA (t + 1)).card ≤ k :=
          (Finset.card_image_le).trans (by simp; omega)
        have hvulR := mainORInstance_guard_vuln x hk hm (le_refl t) ht_lt hcard1 hg_mem
        simp only [hk_def, hn_def, hN_def] at hvulR
        have hclearL : clearAt (stateL x t) ⟨k * N + t, hg_mem⟩ = stateL x (t + 1) := by
          funext v
          by_cases hv : v = ⟨k * N + t, hg_mem⟩
          · subst hv; simp [stateL, hk_def, hn_def, hN_def]
          · have hne : v.1 ≠ k * N + t := fun h => hv (Subtype.ext h)
            rw [clearAt_of_ne _ hv]
            simp only [stateL, hk_def, hn_def, hN_def]; split_ifs <;> omega
        rw [hmap, hdrop]
        simp only [evalResponse_cons_cons, hu_mem, ↓reduceDIte, hvulL, ↓reduceIte, hclearR, hg_mem,
          hvulR, hclearL]
        exact ih (t + 1) (by omega)
  have hinitL : stateL x 0 = (mainORInstance x).fLata := by
    funext v; simp only [stateL]; split_ifs <;> omega
  have hinitR : stateR x (prefixA 0) = (mainORInstance x).fRaj := by
    funext v; simp [stateR, prefixA]
  have hAk : prefixA k = Finset.univ.image fun c : Fin k => c.1 * N + (f c).1 := by
    ext u
    simp only [prefixA, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and, uOf]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, hc⟩, by simp [hc]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c.1, c.2, by simp [c.2]⟩
  have hmain := hstep k 0 (Nat.zero_add k)
  rw [hinitL, hinitR, List.drop_zero, hAk] at hmain
  simpa [uOf] using hmain

theorem mainORInstance_eval_reverse (x : MultiColoredCliqueInstance)
    (hk : 3 ≤ x.numColors) (hm : 3 ≤ (cleanEdges x).length)
    {τ : List ℕ} {f₁' f₂' : {v // v ∈ (mainORInstance x).graph.vertices} → ℕ}
    (heval : evalResponse (mainORInstance x).fLata (mainORInstance x).fRaj τ
      (mainORInstance x).rajPlan = some (f₁', f₂')) :
    ∃ A : Finset ℕ, A.card = τ.length ∧ τ.length ≤ x.numColors ∧
      (∀ u ∈ A, u < x.numColors * padSize x.numColors x.classSize) ∧
      f₁' = finalL x A ∧ f₂' = stateR x A := by
  classical
  set k := x.numColors with ← hk_def
  set N := padSize k x.classSize with ← hN_def
  have hrec : ∀ (τ' : List ℕ) (t : ℕ) (A : Finset ℕ),
      t ≤ k → A.card = t → (∀ u ∈ A, u < k * N) →
      evalResponse (stateL x t) (stateR x A) τ' ((mainORInstance x).rajPlan.drop t) =
        some (f₁', f₂') →
      ∃ A' : Finset ℕ, A'.card = t + τ'.length ∧ t + τ'.length ≤ k ∧
        (∀ u ∈ A', u < k * N) ∧ f₁' = finalL x A' ∧ f₂' = stateR x A' := by
    intro τ'
    induction τ' with
    | nil =>
        intro t A ht hcard hsub hev
        simp only [evalResponse_nil] at hev
        split_ifs at hev with hno
        simp only [Option.some.injEq, Prod.mk.injEq] at hev
        have hfin := mainORInstance_evalRajSuffix_from x hk hm ht (by omega : A.card ≤ k)
        refine ⟨A, by simpa using hcard, by simpa using ht, hsub,
          by rw [← hev.1, hfin], hev.2.symm⟩
    | cons j τ'' ih =>
        intro t A ht hcard hsub hev
        by_cases htk : t = k
        · subst htk
          simp only [evalResponse_cons] at hev
          split_ifs at hev with hj hvul
          exact (mainORInstance_no_lata_vuln_after_k x hk A ⟨j, hj⟩ hvul).elim
        · have ht_lt : t < k := by omega
          have hdrop : (mainORInstance x).rajPlan.drop t =
              (k * N + t) :: (mainORInstance x).rajPlan.drop (t + 1) := by
            have ht_len : t < (mainORInstance x).rajPlan.length := by
              simp only [mainORInstance_rajPlan, hk_def, List.length_map, List.length_range]; omega
            rw [List.drop_eq_getElem_cons ht_len]
            simp [mainORInstance_rajPlan, hk_def, hN_def]
          rw [hdrop] at hev
          simp only [evalResponse_cons_cons] at hev
          by_cases hj : j ∈ (mainORInstance x).graph.vertices
          · simp only [hj, ↓reduceDIte] at hev
            by_cases hvulL : IsVulnerableTo (mainORInstance x).graph.induced .lata
                (stateL x t) (stateR x A) ⟨j, hj⟩
            · simp only [hvulL, ↓reduceIte] at hev
              have hj_info : j < k * N ∧ j ∉ A := by
                have hpos := hvulL.1
                simp only [stateR, mainORInstance_fRaj, hk_def, hN_def] at hpos
                split_ifs at hpos <;> simp_all
              have hclearR : clearAt (stateR x A) ⟨j, hj⟩ = stateR x (insert j A) := by
                funext v
                by_cases hv : v = ⟨j, hj⟩
                · subst hv; simp [stateR]
                · have hne : v.1 ≠ j := fun h => hv (Subtype.ext h)
                  rw [clearAt_of_ne _ hv]
                  simp [stateR, hne]
              have hcard1 : (insert j A).card = t + 1 := by
                rw [Finset.card_insert_of_notMem hj_info.2, hcard]
              have hcard1_le : (insert j A).card ≤ k := by omega
              have hsub1 : ∀ u ∈ insert j A, u < k * N := by
                intro u hu
                rcases Finset.mem_insert.mp hu with rfl | hu'
                · exact hj_info.1
                · exact hsub u hu'
              have hg_mem : k * N + t ∈ (mainORInstance x).graph.vertices := by
                simp only [mainORInstance_graph_vertices, hk_def, hN_def, List.mem_range]; omega
              have hvulR := mainORInstance_guard_vuln x hk hm (le_refl t) ht_lt hcard1_le hg_mem
              simp only [hk_def, hN_def] at hvulR
              have hclearL : clearAt (stateL x t) ⟨k * N + t, hg_mem⟩ = stateL x (t + 1) := by
                funext v
                by_cases hv : v = ⟨k * N + t, hg_mem⟩
                · subst hv; simp [stateL, hk_def, hN_def]
                · have hne : v.1 ≠ k * N + t := fun h => hv (Subtype.ext h)
                  rw [clearAt_of_ne _ hv]
                  simp only [stateL, hk_def, hN_def]; split_ifs <;> omega
              rw [hclearR] at hev
              simp only [hg_mem, ↓reduceDIte, hvulR, ↓reduceIte, hclearL] at hev
              obtain ⟨A', hc', hle', hs', h1', h2'⟩ :=
                ih (t + 1) (insert j A) (by omega) hcard1 hsub1 hev
              exact ⟨A', by simp; omega, by simp; omega, hs', h1', h2'⟩
            · simp only [hvulL, ↓reduceIte, reduceCtorEq] at hev
          · simp only [hj, ↓reduceDIte, reduceCtorEq] at hev
  have hinitL : stateL x 0 = (mainORInstance x).fLata := by
    funext v; simp only [stateL]; split_ifs <;> omega
  have hinitR : stateR x ∅ = (mainORInstance x).fRaj := by
    funext v; simp [stateR]
  rw [← hinitL, ← hinitR, ← List.drop_zero (l := (mainORInstance x).rajPlan)] at heval
  obtain ⟨A, hc, hle, hsub, h1, h2⟩ := hrec τ 0 ∅ (Nat.zero_le k) rfl (by simp) heval
  exact ⟨A, by simpa using hc, by simpa using hle, hsub, h1, h2⟩

end Papers.arxiv_2406_05742
