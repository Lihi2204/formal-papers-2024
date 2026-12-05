module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.HolyerSound
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card

/-!
# Completeness Helpers and Edge-Ownership Partition (`arXiv:2404.10023`, §3)

Supporting adjacency embeddings and the unique edge-ownership relation `HolyerOwns` used to prove
`holyer_complete` in `HolyerComplete.lean`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Logic.PL Cslib.Complexity Finset

theorem graphK2_notMem_triangleEdgePartition : graphK2 ∉ TriangleEdgePartition := by
  rintro ⟨P, hP⟩
  have h01 : graphK2.induced.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    simp [Graph.induced_adj, Graph.toSimpleGraph_adj, graphK2_def]
  obtain ⟨Q, hQP, _, _⟩ := hP.covers_edges _ _ h01
  have hcard3 : Q.card = 3 := (hP.isNClique Q hQP).2
  have hle : Q.card ≤ Fintype.card {v // v ∈ graphK2.vertices} := Finset.card_le_univ Q
  have hcard2 : Fintype.card {v // v ∈ graphK2.vertices} = 2 := by
    rw [Fintype.card_of_subtype graphK2.vertices.toFinset (by simp)]
    decide
  omega

/-- Helper predicate: whether variable `v`'s port `(pol, s)` is referenced by some clause. -/
@[expose] def portUsed (clauses : List (List (ℕ × Bool × ℕ))) (v : ℕ) (pol : Bool)
    (s : Fin 3) : Bool :=
  clauses.any fun c => c.any fun l => l.1 == v && l.2.1 == pol && l.2.2 == s.1

/-- Helper: every edge of a non-unit clause's literal port is present in `buildHolyerGraph`. -/
theorem clause_port_adj_in_holyer {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses) {j : ℕ} (hj : j < clauses.length)
    (hlen : (clauses.getD j []).length ≥ 2) {l : ℕ × Bool × ℕ} (hl : l ∈ clauses.getD j [])
    {u w : TorusV}
    (hu : u ∈ torusPortTri l.2.1 ⟨l.2.2, (hval.2.1 _ (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact List.getElem_mem hj) l hl).2⟩)
    (hw : w ∈ torusPortTri l.2.1 ⟨l.2.2, (hval.2.1 _ (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact List.getElem_mem hj) l hl).2⟩)
    (hne : u ≠ w) :
    (buildHolyerGraph N clauses).induced.Adj
      ⟨54 * l.1 + torusToNat u, by
        simp only [buildHolyerGraph, List.mem_range]
        have hc_mem : clauses.getD j [] ∈ clauses := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
        have := (hval.2.1 _ hc_mem l hl).1; have := torusToNat_lt u; omega⟩
      ⟨54 * l.1 + torusToNat w, by
        simp only [buildHolyerGraph_def, List.mem_range]
        have hc_mem : clauses.getD j [] ∈ clauses := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
        have := (hval.2.1 _ hc_mem l hl).1; have := torusToNat_lt w; omega⟩ := by
  have hc_mem : clauses.getD j [] ∈ clauses := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
  have hl_lt := hval.2.1 _ hc_mem l hl
  have hadj_t : torusGraph.Adj u w := by
    have hcl : torusGraph.IsNClique 3 (torusPortTri l.2.1 ⟨l.2.2, hl_lt.2⟩) := by
      cases hpol : l.2.1 <;> [exact triD_isNClique _ _; exact triU_isNClique _ _]
    exact hcl.1 hu hw hne
  have hnd : ∀ a b : TorusV, a ∈ torusPortTri l.2.1 ⟨l.2.2, hl_lt.2⟩ →
      isDeletedUnitEdge clauses l.1 (torusToNat a) (torusToNat b) = false := by
    intro a b ha
    by_contra hne_d
    have ht : isDeletedUnitEdge clauses l.1 (torusToNat a) (torusToNat b) = true :=
      Bool.eq_true_of_not_eq_false hne_d
    simp only [isDeletedUnitEdge_def, List.any_eq_true] at ht
    obtain ⟨c', hc', hm⟩ := ht
    rcases c' with _ | ⟨l', _ | _⟩
    · cases hm
    · simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨j', hj', hcj'⟩ := List.mem_iff_getElem.mp hc'
      have hget' : clauses.getD j' [] = [l'] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', hcj']
      have hne_jj' : j' ≠ j := by
        intro h; rw [← h, hget'] at hlen; simp at hlen
      have hs' := (hval.2.1 _ hc' l' (by simp)).2
      have ha' := (inLocalPort_iff l'.2.1 ⟨l'.2.2, hs'⟩ a).mp hm.1.2
      have hs_eq : l'.2.2 = l.2.2 := by
        by_contra hne_s
        exact (torus_ports_dist_ge_two _ _ _ _ (fun h => hne_s
          (congrArg (fun z : Bool × Fin 3 => z.2.1) h)) _ ha' _ ha).1 rfl
      exact hval.2.2.2 j' hj' j hj hne_jj' l' (by rw [hget']; simp) l hl (Prod.ext hm.1.1 hs_eq)
    · cases hm
  exact varTorus_adj_in_holyer hl_lt.1 hadj_t ⟨hnd u w hu, hnd w u hw⟩

/-- Helper: every edge of `T_aux` in a `3`-clause `[l₀, l₁, l₂]` is an edge of
`buildHolyerGraph N clauses`. -/
theorem aux_torus_adj_in_holyer {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses) {j : ℕ} (hj : j < clauses.length)
    {l₀ l₁ l₂ : ℕ × Bool × ℕ} (hc : clauses.getD j [] = [l₀, l₁, l₂])
    {u w : TorusV} (huw : torusGraph.Adj u w) :
    let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
    let r := portVertsNat l₂.1 l₂.2.1 l₂.2.2
    let base := 54 * N + 57 * j
    have hc_mem : clauses.getD j [] ∈ clauses := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
    have h0 := portVertsNat_lt (s := l₀.2.2) (hval.2.1 _ hc_mem l₀ (by rw [hc]; simp)).1 l₀.2.1
    have h2 := portVertsNat_lt (s := l₂.2.2) (hval.2.1 _ hc_mem l₂ (by rw [hc]; simp)).1 l₂.2.1
    (buildHolyerGraph N clauses).induced.Adj
      ⟨auxVertMap p.1 r.1 r.2.1 r.2.2 base (torusToNat u), by
        simp only [buildHolyerGraph_def, List.mem_range]
        exact auxVertMap_lt hj h0.1 h2.1 h2.2.1 h2.2.2 (torusToNat_lt u)⟩
      ⟨auxVertMap p.1 r.1 r.2.1 r.2.2 base (torusToNat w), by
        simp only [buildHolyerGraph_def, List.mem_range]
        exact auxVertMap_lt hj h0.1 h2.1 h2.2.1 h2.2.2 (torusToNat_lt w)⟩ := by
  intro p r base hc_mem h0 h2
  have hv02 : l₀.1 ≠ l₂.1 := by
    have hnd := hval.2.2.1 _ hc_mem; rw [hc] at hnd
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
    exact hnd.1.2
  have hp_div := portVertsNat_div (v := l₀.1) (s := l₀.2.2) l₀.2.1
  have hr_div := portVertsNat_div (v := l₂.1) (s := l₂.2.2) l₂.2.1
  have hr_nd := localPortVerts_nodup l₂.2.1 l₂.2.2
  have hinj : Function.Injective (fun t : TorusV =>
      auxVertMap p.1 r.1 r.2.1 r.2.2 base (torusToNat t)) := fun a b h =>
    torusToNat_injective (auxVertMap_inj h0.1 h2.1 h2.2.1 h2.2.2
      (by intro he; exact hv02 (by omega)) (by intro he; exact hv02 (by omega))
      (by intro he; exact hv02 (by omega))
      (by dsimp [r, portVertsNat_def]; omega) (by dsimp [r, portVertsNat_def]; omega)
      (by dsimp [r, portVertsNat_def]; omega) (torusToNat_lt a) (torusToNat_lt b) h)
  have hne : auxVertMap p.1 r.1 r.2.1 r.2.2 base (torusToNat u) ≠
      auxVertMap p.1 r.1 r.2.1 r.2.2 base (torusToNat w) := fun h => huw.ne (hinj h)
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  refine ⟨hne, ?_⟩
  simp only [buildHolyerGraph_def, List.mem_append, List.mem_flatMap, List.mem_range]
  rcases Nat.lt_or_gt_of_ne (fun h => huw.ne (torusToNat_injective h)) with hlt | hgt
  · left; right; refine ⟨j, hj, ?_⟩
    rw [hc]; simp only [clauseGadgetEdges_def, List.mem_append, List.mem_map]
    left
    exact ⟨(torusToNat u, torusToNat w),
      (mem_torusEdgePairs_iff _ _).mpr ⟨torusToNat_lt u, torusToNat_lt w, hlt, by
        simpa [natToTorus_torusToNat] using huw⟩, rfl⟩
  · right; right; refine ⟨j, hj, ?_⟩
    rw [hc]; simp only [clauseGadgetEdges_def, List.mem_append, List.mem_map]
    left
    exact ⟨(torusToNat w, torusToNat u),
      (mem_torusEdgePairs_iff _ _).mpr ⟨torusToNat_lt w, torusToNat_lt u, hgt, by
        simpa [natToTorus_torusToNat] using huw.symm⟩, rfl⟩

/-- Helper: every edge of `K_9` (non-port or port) in a `3`-clause `[l₀, l₁, l₂]` is an edge of
`buildHolyerGraph N clauses`. -/
theorem k9_all_adj_in_holyer {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses) {j : ℕ} (hj : j < clauses.length)
    {l₀ l₁ l₂ : ℕ × Bool × ℕ} (hc : clauses.getD j [] = [l₀, l₁, l₂])
    {a b : Fin 9} (hab : a ≠ b) :
    let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
    let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
    let base := 54 * N + 57 * j
    have hc_mem : clauses.getD j [] ∈ clauses := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
    have h0 := portVertsNat_lt (s := l₀.2.2) (hval.2.1 _ hc_mem l₀ (by rw [hc]; simp)).1 l₀.2.1
    have h1 := portVertsNat_lt (s := l₁.2.2) (hval.2.1 _ hc_mem l₁ (by rw [hc]; simp)).1 l₁.2.1
    (buildHolyerGraph N clauses).induced.Adj
      ⟨k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base a.1, by
        simp only [buildHolyerGraph_def, List.mem_range]
        exact k9VertMap_lt hj h0.1 h0.2.1 h0.2.2 h1.1 h1.2.1 h1.2.2⟩
      ⟨k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base b.1, by
        simp only [buildHolyerGraph_def, List.mem_range]
        exact k9VertMap_lt hj h0.1 h0.2.1 h0.2.2 h1.1 h1.2.1 h1.2.2⟩ := by
  intro p q base hc_mem h0 h1
  have hl0 := hval.2.1 _ hc_mem l₀ (by rw [hc]; simp)
  have hl1 := hval.2.1 _ hc_mem l₁ (by rw [hc]; simp)
  have hv01 : l₀.1 ≠ l₁.1 := by
    have hnd := hval.2.2.1 _ hc_mem; rw [hc] at hnd
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
    exact hnd.1.1
  have hp_div := portVertsNat_div (v := l₀.1) (s := l₀.2.2) l₀.2.1
  have hq_div := portVertsNat_div (v := l₁.1) (s := l₁.2.2) l₁.2.1
  have hp_nd := localPortVerts_nodup l₀.2.1 l₀.2.2
  have hq_nd := localPortVerts_nodup l₁.2.1 l₁.2.2
  have hk9_inj : Function.Injective (fun i : Fin 9 =>
      k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base i.1) := fun x y h =>
    k9VertMap_inj h0.1 h0.2.1 h0.2.2 h1.1 h1.2.1 h1.2.2
      (by dsimp [p, portVertsNat_def]; omega) (by dsimp [p, portVertsNat_def]; omega)
      (by dsimp [p, portVertsNat_def]; omega) (by dsimp [q, portVertsNat_def]; omega)
      (by dsimp [q, portVertsNat_def]; omega) (by dsimp [q, portVertsNat_def]; omega)
      (fun u hu v hv he => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          exact hv01 (by omega)) h
  by_cases hnp : (k9MinusPorts true true true).Adj a b
  · have hne : k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base a.1 ≠
        k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base b.1 := fun h => hab (hk9_inj h)
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    refine ⟨hne, ?_⟩
    simp only [buildHolyerGraph_def, List.mem_append, List.mem_flatMap, List.mem_range]
    rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
    · left; right; refine ⟨j, hj, ?_⟩
      rw [hc]; simp only [clauseGadgetEdges_def, List.mem_append, List.mem_map]
      right
      exact ⟨(a.1, b.1), (mem_k9NonPortEdgePairs_iff a.1 b.1).mpr ⟨a.2, b.2, hlt, hnp⟩, rfl⟩
    · right; right; refine ⟨j, hj, ?_⟩
      rw [hc]; simp only [clauseGadgetEdges_def, List.mem_append, List.mem_map]
      right
      exact ⟨(b.1, a.1), (mem_k9NonPortEdgePairs_iff b.1 a.1).mpr ⟨b.2, a.2, hgt, hnp.symm⟩, rfl⟩
  · have hport_case : (a ∈ k9Port 0 ∧ b ∈ k9Port 0) ∨ (a ∈ k9Port 1 ∧ b ∈ k9Port 1) ∨
        (a ∈ k9Port 2 ∧ b ∈ k9Port 2) := by
      revert a b hab hnp; decide
    have hlen3 : (clauses.getD j []).length ≥ 2 := by rw [hc]; simp
    rcases hport_case with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hloc := localPortVerts_eq_torusPortVerts l₀.2.1 ⟨l₀.2.2, hl0.2⟩
      let pv := torusPortVerts l₀.2.1 ⟨l₀.2.2, hl0.2⟩
      have hmap : ∀ i : Fin 9, i ∈ k9Port 0 → ∃ u ∈ torusPortTri l₀.2.1 ⟨l₀.2.2, hl0.2⟩,
          k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base i.1 = 54 * l₀.1 + torusToNat u := by
        intro i hi
        fin_cases i
        · exact ⟨pv.1, by rw [torusPortTri_eq_verts]; simp [pv], by
            simp [k9VertMap_def, p, portVertsNat_def, hloc, pv]⟩
        · exact ⟨pv.2.1, by rw [torusPortTri_eq_verts]; simp [pv], by
            simp [k9VertMap_def, p, portVertsNat_def, hloc, pv]⟩
        · exact ⟨pv.2.2, by rw [torusPortTri_eq_verts]; simp [pv], by
            simp [k9VertMap_def, p, portVertsNat_def, hloc, pv]⟩
        all_goals exact absurd hi (by decide)
      obtain ⟨ua, hua, hea⟩ := hmap a ha
      obtain ⟨ub, hub, heb⟩ := hmap b hb
      have hne_u : ua ≠ ub := fun h => hab (hk9_inj (by dsimp only; rw [hea, heb, h]))
      have hadj := clause_port_adj_in_holyer hval hj hlen3 (by rw [hc]; simp) hua hub hne_u
      convert hadj using 1 <;> exact Subtype.ext (by assumption)
    · have hloc := localPortVerts_eq_torusPortVerts l₁.2.1 ⟨l₁.2.2, hl1.2⟩
      let pv := torusPortVerts l₁.2.1 ⟨l₁.2.2, hl1.2⟩
      have hmap : ∀ i : Fin 9, i ∈ k9Port 1 → ∃ u ∈ torusPortTri l₁.2.1 ⟨l₁.2.2, hl1.2⟩,
          k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base i.1 = 54 * l₁.1 + torusToNat u := by
        intro i hi
        fin_cases i
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        · exact ⟨pv.1, by rw [torusPortTri_eq_verts]; simp [pv], by
            simp [k9VertMap_def, q, portVertsNat_def, hloc, pv]⟩
        · exact ⟨pv.2.1, by rw [torusPortTri_eq_verts]; simp [pv], by
            simp [k9VertMap_def, q, portVertsNat_def, hloc, pv]⟩
        · exact ⟨pv.2.2, by rw [torusPortTri_eq_verts]; simp [pv], by
            simp [k9VertMap_def, q, portVertsNat_def, hloc, pv]⟩
        all_goals exact absurd hi (by decide)
      obtain ⟨ua, hua, hea⟩ := hmap a ha
      obtain ⟨ub, hub, heb⟩ := hmap b hb
      have hne_u : ua ≠ ub := fun h => hab (hk9_inj (by dsimp only; rw [hea, heb, h]))
      have hadj := clause_port_adj_in_holyer hval hj hlen3 (by rw [hc]; simp) hua hub hne_u
      convert hadj using 1 <;> exact Subtype.ext (by assumption)
    · have hmap : ∀ i : Fin 9, i ∈ k9Port 2 → ∃ u ∈ torusPortTri true 0,
          k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base i.1 =
            auxVertMap p.1 (portVertsNat l₂.1 l₂.2.1 l₂.2.2).1
              (portVertsNat l₂.1 l₂.2.1 l₂.2.2).2.1 (portVertsNat l₂.1 l₂.2.1 l₂.2.2).2.2
              base (torusToNat u) := by
        intro i hi
        fin_cases i
        · exact ⟨(0, 0), by decide, by simp [k9VertMap_def, auxVertMap_def, torusToNat_def]⟩
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        · exact ⟨(1, 0), by decide, by simp [k9VertMap_def, auxVertMap_def, torusToNat_def]⟩
        · exact ⟨(1, 1), by decide, by simp [k9VertMap_def, auxVertMap_def, torusToNat_def]⟩
        · exact absurd hi (by decide)
      obtain ⟨ua, hua, hea⟩ := hmap a ha
      obtain ⟨ub, hub, heb⟩ := hmap b hb
      have hne_u : ua ≠ ub := fun h => hab (hk9_inj (by dsimp only; rw [hea, heb, h]))
      have hadj_t : torusGraph.Adj ua ub := (triU_isNClique _ _).1 hua hub hne_u
      have hadj := aux_torus_adj_in_holyer hval hj hc hadj_t
      convert hadj using 1 <;> exact Subtype.ext (by assumption)

/-- Helper: every edge of `K_{2,2,2}` in a `2`-clause `[l₀, l₁]` is an edge of
`buildHolyerGraph N clauses`. -/
theorem k222_all_adj_in_holyer {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses) {j : ℕ} (hj : j < clauses.length)
    {l₀ l₁ : ℕ × Bool × ℕ} (hc : clauses.getD j [] = [l₀, l₁])
    {a b : Fin 6} (hab : (k222MinusPorts false false).Adj a b) :
    let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
    let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
    have hc_mem : clauses.getD j [] ∈ clauses := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
    have h0 := portVertsNat_lt (s := l₀.2.2) (hval.2.1 _ hc_mem l₀ (by rw [hc]; simp)).1 l₀.2.1
    have h1 := portVertsNat_lt (s := l₁.2.2) (hval.2.1 _ hc_mem l₁ (by rw [hc]; simp)).1 l₁.2.1
    (buildHolyerGraph N clauses).induced.Adj
      ⟨k222VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 a, by
        simp only [buildHolyerGraph_def, List.mem_range]
        fin_cases a <;> simp only [k222VertMap_def, p, q] <;> omega⟩
      ⟨k222VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 b, by
        simp only [buildHolyerGraph_def, List.mem_range]
        fin_cases b <;> simp only [k222VertMap_def, p, q] <;> omega⟩ := by
  intro p q hc_mem h0 h1
  have hl0 := hval.2.1 _ hc_mem l₀ (by rw [hc]; simp)
  have hl1 := hval.2.1 _ hc_mem l₁ (by rw [hc]; simp)
  have hv01 : l₀.1 ≠ l₁.1 := by
    have hnd := hval.2.2.1 _ hc_mem; rw [hc] at hnd
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, and_true] at hnd
    exact hnd.1
  have hp_div := portVertsNat_div (v := l₀.1) (s := l₀.2.2) l₀.2.1
  have hq_div := portVertsNat_div (v := l₁.1) (s := l₁.2.2) l₁.2.1
  have hp_nd := localPortVerts_nodup l₀.2.1 l₀.2.2
  have hq_nd := localPortVerts_nodup l₁.2.1 l₁.2.2
  have hinj : Function.Injective (k222VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2) :=
    k222VertMap_inj (by dsimp [p, portVertsNat_def]; omega) (by dsimp [p, portVertsNat_def]; omega)
      (by dsimp [p, portVertsNat_def]; omega) (by dsimp [q, portVertsNat_def]; omega)
      (by dsimp [q, portVertsNat_def]; omega) (by dsimp [q, portVertsNat_def]; omega)
      (fun u hu v hv he => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          exact hv01 (by dsimp [p, q] at he; omega))
  have hlen2 : (clauses.getD j []).length ≥ 2 := by rw [hc]; simp
  by_cases hcyc : (k222MinusPorts true true).Adj a b
  · have hne : k222VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 a ≠
        k222VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 b := fun h => hab.ne (hinj h)
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    refine ⟨hne, ?_⟩
    simp only [buildHolyerGraph_def, List.mem_append, List.mem_flatMap, List.mem_range]
    have hcyc_cases : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
        (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 0) ∨
        (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 2) ∨
        (a = 4 ∧ b = 3) ∨ (a = 5 ∧ b = 4) ∨ (a = 0 ∧ b = 5) :=
      (by decide : ∀ u v : Fin 6, (k222MinusPorts true true).Adj u v →
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
        (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨
        (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨
        (u = 4 ∧ v = 3) ∨ (u = 5 ∧ v = 4) ∨ (u = 0 ∧ v = 5)) a b hcyc
    rcases hcyc_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; right; exact ⟨j, hj, by rw [hc]; simp [clauseGadgetEdges_def, k222VertMap_def, p, q]⟩
    · left; right; exact ⟨j, hj, by rw [hc]; simp [clauseGadgetEdges_def, k222VertMap_def, p, q]⟩
    · left; right; exact ⟨j, hj, by rw [hc]; simp [clauseGadgetEdges_def, k222VertMap_def, p, q]⟩
    · left; right; exact ⟨j, hj, by rw [hc]; simp [clauseGadgetEdges_def, k222VertMap_def, p, q]⟩
    · left; right; exact ⟨j, hj, by rw [hc]; simp [clauseGadgetEdges_def, k222VertMap_def, p, q]⟩
    · left; right; exact ⟨j, hj, by rw [hc]; simp [clauseGadgetEdges_def, k222VertMap_def, p, q]⟩
    · right; right; exact ⟨j, hj, by rw [hc]; simp [clauseGadgetEdges_def, k222VertMap_def, p, q]⟩
    · right; right; exact ⟨j, hj, by rw [hc]; simp [clauseGadgetEdges_def, k222VertMap_def, p, q]⟩
    · right; right; exact ⟨j, hj, by rw [hc]; simp [clauseGadgetEdges_def, k222VertMap_def, p, q]⟩
    · right; right; exact ⟨j, hj, by rw [hc]; simp [clauseGadgetEdges_def, k222VertMap_def, p, q]⟩
    · right; right; exact ⟨j, hj, by rw [hc]; simp [clauseGadgetEdges_def, k222VertMap_def, p, q]⟩
    · right; right; exact ⟨j, hj, by rw [hc]; simp [clauseGadgetEdges_def, k222VertMap_def, p, q]⟩
  · have hpc : (a ∈ k222Port 0 ∧ b ∈ k222Port 0) ∨ (a ∈ k222Port 1 ∧ b ∈ k222Port 1) := by
      revert a b hab hcyc; decide
    rcases hpc with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hloc := localPortVerts_eq_torusPortVerts l₀.2.1 ⟨l₀.2.2, hl0.2⟩
      let pv := torusPortVerts l₀.2.1 ⟨l₀.2.2, hl0.2⟩
      have hmap : ∀ i : Fin 6, i ∈ k222Port 0 → ∃ u ∈ torusPortTri l₀.2.1 ⟨l₀.2.2, hl0.2⟩,
          k222VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 i = 54 * l₀.1 + torusToNat u := by
        intro i hi; fin_cases i
        · exact ⟨pv.1, by rw [torusPortTri_eq_verts]; simp [pv], by
            simp [k222VertMap_def, p, portVertsNat_def, hloc, pv]⟩
        · exact absurd hi (by decide)
        · exact ⟨pv.2.1, by rw [torusPortTri_eq_verts]; simp [pv], by
            simp [k222VertMap_def, p, portVertsNat_def, hloc, pv]⟩
        · exact absurd hi (by decide)
        · exact ⟨pv.2.2, by rw [torusPortTri_eq_verts]; simp [pv], by
            simp [k222VertMap_def, p, portVertsNat_def, hloc, pv]⟩
        · exact absurd hi (by decide)
      obtain ⟨ua, hua, hea⟩ := hmap a ha
      obtain ⟨ub, hub, heb⟩ := hmap b hb
      have hne_u : ua ≠ ub := fun h => hab.ne (hinj (by rw [hea, heb, h]))
      have hadj := clause_port_adj_in_holyer hval hj hlen2 (by rw [hc]; simp) hua hub hne_u
      convert hadj using 1 <;> exact Subtype.ext (by assumption)
    · have hloc := localPortVerts_eq_torusPortVerts l₁.2.1 ⟨l₁.2.2, hl1.2⟩
      let pv := torusPortVerts l₁.2.1 ⟨l₁.2.2, hl1.2⟩
      have hmap : ∀ i : Fin 6, i ∈ k222Port 1 → ∃ u ∈ torusPortTri l₁.2.1 ⟨l₁.2.2, hl1.2⟩,
          k222VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 i = 54 * l₁.1 + torusToNat u := by
        intro i hi; fin_cases i
        · exact absurd hi (by decide)
        · exact ⟨pv.1, by rw [torusPortTri_eq_verts]; simp [pv], by
            simp [k222VertMap_def, q, portVertsNat_def, hloc, pv]⟩
        · exact absurd hi (by decide)
        · exact ⟨pv.2.1, by rw [torusPortTri_eq_verts]; simp [pv], by
            simp [k222VertMap_def, q, portVertsNat_def, hloc, pv]⟩
        · exact absurd hi (by decide)
        · exact ⟨pv.2.2, by rw [torusPortTri_eq_verts]; simp [pv], by
            simp [k222VertMap_def, q, portVertsNat_def, hloc, pv]⟩
      obtain ⟨ua, hua, hea⟩ := hmap a ha
      obtain ⟨ub, hub, heb⟩ := hmap b hb
      have hne_u : ua ≠ ub := fun h => hab.ne (hinj (by rw [hea, heb, h]))
      have hadj := clause_port_adj_in_holyer hval hj hlen2 (by rw [hc]; simp) hua hub hne_u
      convert hadj using 1 <;> exact Subtype.ext (by assumption)


/-- Vertex `x` belongs to the port of literal `l` in `buildHolyerGraph N clauses`. -/
@[expose] def inLitPort (N : ℕ) (l : ℕ × Bool × ℕ) (x : ℕ) : Prop :=
  x < 54 * N ∧ x / 54 = l.1 ∧ inLocalPort l.2.1 l.2.2 (x % 54) = true

/-- Edge `(x, y)` lies inside the port triangle of literal `l`. -/
@[expose] def isLitPortEdge (N : ℕ) (l : ℕ × Bool × ℕ) (x y : ℕ) : Prop :=
  x < 54 * N ∧ y < 54 * N ∧ x / 54 = l.1 ∧ y / 54 = l.1 ∧
  inLocalPort l.2.1 l.2.2 (x % 54) = true ∧ inLocalPort l.2.1 l.2.2 (y % 54) = true

/-- Unique edge-ownership relation assigning each edge `(x, y)` (`x ≠ y`) of
`buildHolyerGraph N clauses` to at most one piece (`T_v`, `T_aux`, or clause core). -/
@[expose] def HolyerOwns (N : ℕ) (clauses : List (List (ℕ × Bool × ℕ))) (σ : ℕ → Bool)
    (α : Fin N ⊕ (Fin clauses.length × Bool)) (x y : ℕ) : Prop :=
  match α with
  | Sum.inl v =>
    x < 54 * N ∧ y < 54 * N ∧ x / 54 = v.1 ∧ y / 54 = v.1 ∧
    ∀ s : Fin 3, portUsed clauses v.1 (σ v.1) s = true →
      ¬ (inLocalPort (σ v.1) s.1 (x % 54) = true ∧ inLocalPort (σ v.1) s.1 (y % 54) = true)
  | Sum.inr (j, false) =>
    ∃ l₀ l₁ l₂, clauses.getD j.1 [] = [l₀, l₁, l₂] ∧
      let base := 54 * N + 57 * j.1
      let p0 := (portVertsNat l₀.1 l₀.2.1 l₀.2.2).1
      (x < 54 * N ∨ (base ≤ x ∧ x < base + 56)) ∧
      (y < 54 * N ∨ (base ≤ y ∧ y < base + 56)) ∧
      ((isLitPortEdge N l₂ x y ∧ σ l₂.1 = l₂.2.1) ∨
       (x ∈ ({p0, base + 54, base + 55} : Finset ℕ) ∧
        y ∈ ({p0, base + 54, base + 55} : Finset ℕ) ∧ σ l₂.1 ≠ l₂.2.1) ∨
       ((base ≤ x ∧ x < base + 54) ∨ (base ≤ y ∧ y < base + 54)))
  | Sum.inr (j, true) =>
    (∃ l₀ l₁, clauses.getD j.1 [] = [l₀, l₁] ∧
      ((isLitPortEdge N l₀ x y ∧ σ l₀.1 = l₀.2.1) ∨
       (isLitPortEdge N l₁ x y ∧ σ l₁.1 = l₁.2.1) ∨
       (inLitPort N l₀ x ∧ inLitPort N l₁ y) ∨
       (inLitPort N l₁ x ∧ inLitPort N l₀ y))) ∨
    (∃ l₀ l₁ l₂, clauses.getD j.1 [] = [l₀, l₁, l₂] ∧
      let base := 54 * N + 57 * j.1
      let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
      let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
      (x < 54 * N ∨ (base + 54 ≤ x ∧ x < base + 57)) ∧
      (y < 54 * N ∨ (base + 54 ≤ y ∧ y < base + 57)) ∧
      ((isLitPortEdge N l₀ x y ∧ σ l₀.1 = l₀.2.1) ∨
       (isLitPortEdge N l₁ x y ∧ σ l₁.1 = l₁.2.1) ∨
       (x ∈ ({p.1, base + 54, base + 55} : Finset ℕ) ∧
        y ∈ ({p.1, base + 54, base + 55} : Finset ℕ) ∧ σ l₂.1 = l₂.2.1) ∨
       (inLitPort N l₀ x ∧ inLitPort N l₁ y) ∨
       (inLitPort N l₁ x ∧ inLitPort N l₀ y) ∨
       (x = base + 56 ∨ y = base + 56) ∨
       ((x = base + 54 ∨ x = base + 55) ∧
        y ∈ ({p.2.1, p.2.2, q.1, q.2.1, q.2.2} : Finset ℕ)) ∨
       ((y = base + 54 ∨ y = base + 55) ∧
        x ∈ ({p.2.1, p.2.2, q.1, q.2.1, q.2.2} : Finset ℕ))))

theorem holyer_port_unique {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < clauses.length) (hj₂ : j₂ < clauses.length)
    {l₁ l₂ : ℕ × Bool × ℕ} (hl₁ : l₁ ∈ clauses.getD j₁ []) (hl₂ : l₂ ∈ clauses.getD j₂ [])
    {x : ℕ} (hx1 : inLitPort N l₁ x) (hx2 : inLitPort N l₂ x) :
    j₁ = j₂ ∧ l₁ = l₂ := by
  have hc₁ : clauses.getD j₁ [] ∈ clauses := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₁]; exact List.getElem_mem hj₁
  have hc₂ : clauses.getD j₂ [] ∈ clauses := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₂]; exact List.getElem_mem hj₂
  have hs₁ := (hval.2.1 _ hc₁ l₁ hl₁).2
  have hs₂ := (hval.2.1 _ hc₂ l₂ hl₂).2
  rcases hx1 with ⟨_, hx1_div, hx1_lp⟩
  rcases hx2 with ⟨_, hx2_div, hx2_lp⟩
  have hv_eq : l₁.1 = l₂.1 := by omega
  have hmod_lt : x % 54 < 54 := Nat.mod_lt _ (by omega)
  have hm1 := (inLocalPort_iff l₁.2.1 ⟨l₁.2.2, hs₁⟩ (natToTorus (x % 54) hmod_lt)).mp
    (by rwa [torusToNat_natToTorus])
  have hm2 := (inLocalPort_iff l₂.2.1 ⟨l₂.2.2, hs₂⟩ (natToTorus (x % 54) hmod_lt)).mp
    (by rwa [torusToNat_natToTorus])
  have hps_eq : (l₁.2.1, (⟨l₁.2.2, hs₁⟩ : Fin 3)) = (l₂.2.1, ⟨l₂.2.2, hs₂⟩) := by
    by_contra hne
    exact (torus_ports_dist_ge_two _ _ _ _ hne _ hm1 _ hm2).1 rfl
  have hpol_eq : l₁.2.1 = l₂.2.1 := congrArg (fun p : Bool × Fin 3 => p.1) hps_eq
  have hs_eq : l₁.2.2 = l₂.2.2 := congrArg (fun p : Bool × Fin 3 => p.2.1) hps_eq
  have hj_eq : j₁ = j₂ := by
    by_contra hne_j
    exact hval.2.2.2 j₁ hj₁ j₂ hj₂ hne_j l₁ hl₁ l₂ hl₂ (Prod.ext hv_eq hs_eq)
  exact ⟨hj_eq, Prod.ext hv_eq (Prod.ext hpol_eq hs_eq)⟩

theorem holyer_owns_unique {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses) (σ : ℕ → Bool)
    {α₁ α₂ : Fin N ⊕ (Fin clauses.length × Bool)} {x y : ℕ}
    (hxy : x ≠ y) (h1 : HolyerOwns N clauses σ α₁ x y) (h2 : HolyerOwns N clauses σ α₂ x y) :
    α₁ = α₂ := by
  have hinr_sameVar : ∀ j b, HolyerOwns N clauses σ (Sum.inr (j, b)) x y →
      x < 54 * N → y < 54 * N → x / 54 = y / 54 →
      ∃ l ∈ clauses.getD j.1 [], isLitPortEdge N l x y ∧ σ l.1 = l.2.1 := by
    intro j b hjb hx_lt hy_lt hdiv
    have hc_mem : clauses.getD j.1 [] ∈ clauses := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]; exact List.getElem_mem j.2
    cases b
    · obtain ⟨l₀, l₁, l₂, hc, _, _, hcase⟩ := hjb
      rcases hcase with ⟨hl2, hσ2⟩ | ⟨hx_t2, hy_t2, _⟩ | hfresh
      · exact ⟨l₂, by rw [hc]; simp, hl2, hσ2⟩
      · exfalso
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_t2 hy_t2
        rcases hx_t2 with rfl | rfl | rfl <;> rcases hy_t2 with h | h | h <;> omega
      · omega
    · rcases hjb with ⟨l₀, l₁, hc, hcase⟩ | ⟨l₀, l₁, l₂, hc, _, _, hcase⟩
      · have hv01 : l₀.1 ≠ l₁.1 := by
          have hnd := hval.2.2.1 _ hc_mem; rw [hc] at hnd
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, and_true] at hnd
          exact hnd.1
        rcases hcase with ⟨h0, hσ0⟩ | ⟨h1, hσ1⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩
        · exact ⟨l₀, by rw [hc]; simp, h0, hσ0⟩
        · exact ⟨l₁, by rw [hc]; simp, h1, hσ1⟩
        · exfalso; dsimp only [inLitPort] at h0 h1; exact hv01 (by omega)
        · exfalso; dsimp only [inLitPort] at h0 h1; exact hv01 (by omega)
      · have hv01 : l₀.1 ≠ l₁.1 := by
          have hnd := hval.2.2.1 _ hc_mem; rw [hc] at hnd
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
          exact hnd.1.1
        rcases hcase with ⟨h0, hσ0⟩ | ⟨h1, hσ1⟩ | ⟨hx_t2, hy_t2, _⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩ |
          h56 | ⟨h5455, _⟩ | ⟨h5455, _⟩
        · exact ⟨l₀, by rw [hc]; simp, h0, hσ0⟩
        · exact ⟨l₁, by rw [hc]; simp, h1, hσ1⟩
        · exfalso
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_t2 hy_t2
          rcases hx_t2 with rfl | rfl | rfl <;> rcases hy_t2 with h | h | h <;> omega
        · exfalso; dsimp only [inLitPort] at h0 h1; exact hv01 (by omega)
        · exfalso; dsimp only [inLitPort] at h0 h1; exact hv01 (by omega)
        · omega
        · omega
        · omega
  have hinr_fresh_j : ∀ j b, HolyerOwns N clauses σ (Sum.inr (j, b)) x y →
      (54 * N ≤ x → 54 * N + 57 * j.1 ≤ x ∧ x < 54 * N + 57 * (j.1 + 1)) ∧
      (54 * N ≤ y → 54 * N + 57 * j.1 ≤ y ∧ y < 54 * N + 57 * (j.1 + 1)) := by
    intro j b hjb
    cases b
    · obtain ⟨_, _, _, _, hxb, hyb, _⟩ := hjb
      exact ⟨fun h => by rcases hxb with hlt | hfr <;> omega,
             fun h => by rcases hyb with hlt | hfr <;> omega⟩
    · rcases hjb with ⟨_, _, _, hcase⟩ | ⟨_, _, _, _, hxb, hyb, _⟩
      · rcases hcase with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩ <;>
          (dsimp only [isLitPortEdge, inLitPort] at *; exact ⟨fun h => by omega, fun h => by omega⟩)
      · exact ⟨fun h => by rcases hxb with hlt | hfr <;> omega,
               fun h => by rcases hyb with hlt | hfr <;> omega⟩
  rcases α₁ with v₁ | ⟨j₁, b₁⟩ <;> rcases α₂ with v₂ | ⟨j₂, b₂⟩
  · dsimp only [HolyerOwns] at h1 h2
    exact congrArg Sum.inl (Fin.ext (by omega))
  · exfalso
    dsimp only [HolyerOwns] at h1
    obtain ⟨l, hl, hlp, hσl⟩ := hinr_sameVar j₂ b₂ h2 h1.1 h1.2.1 (by omega)
    have hc₂ : clauses.getD j₂.1 [] ∈ clauses := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j₂.2]; exact List.getElem_mem j₂.2
    have hs := (hval.2.1 _ hc₂ l hl).2
    have hv_eq : l.1 = v₁.1 := by dsimp only [isLitPortEdge] at hlp; omega
    have hpol_eq : l.2.1 = σ v₁.1 := by rw [← hv_eq, hσl]
    have hused : portUsed clauses v₁.1 (σ v₁.1) ⟨l.2.2, hs⟩ = true := by
      simp only [portUsed, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨clauses.getD j₂.1 [], hc₂, l, hl, ⟨hv_eq, hpol_eq⟩, rfl⟩
    exact h1.2.2.2.2 ⟨l.2.2, hs⟩ hused ⟨hpol_eq ▸ hlp.2.2.2.2.1, hpol_eq ▸ hlp.2.2.2.2.2⟩
  · exfalso
    dsimp only [HolyerOwns] at h2
    obtain ⟨l, hl, hlp, hσl⟩ := hinr_sameVar j₁ b₁ h1 h2.1 h2.2.1 (by omega)
    have hc₁ : clauses.getD j₁.1 [] ∈ clauses := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j₁.2]; exact List.getElem_mem j₁.2
    have hs := (hval.2.1 _ hc₁ l hl).2
    have hv_eq : l.1 = v₂.1 := by dsimp only [isLitPortEdge] at hlp; omega
    have hpol_eq : l.2.1 = σ v₂.1 := by rw [← hv_eq, hσl]
    have hused : portUsed clauses v₂.1 (σ v₂.1) ⟨l.2.2, hs⟩ = true := by
      simp only [portUsed, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨clauses.getD j₁.1 [], hc₁, l, hl, ⟨hv_eq, hpol_eq⟩, rfl⟩
    exact h2.2.2.2.2 ⟨l.2.2, hs⟩ hused ⟨hpol_eq ▸ hlp.2.2.2.2.1, hpol_eq ▸ hlp.2.2.2.2.2⟩
  · by_cases hboth_lt : x < 54 * N ∧ y < 54 * N
    · have hex_lit : ∀ j b, HolyerOwns N clauses σ (Sum.inr (j, b)) x y →
          ∃ l ∈ clauses.getD j.1 [], inLitPort N l x := by
        intro j b hjb
        cases b
        · obtain ⟨l₀, l₁, l₂, hc, _, _, hcase⟩ := hjb
          rcases hcase with ⟨hl2, _⟩ | ⟨hx_t2, hy_t2, _⟩ | hfr
          · exact ⟨l₂, by rw [hc]; simp, hl2.1, hl2.2.2.1, hl2.2.2.2.2.1⟩
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_t2 hy_t2
            rcases hx_t2 with rfl | rfl | rfl <;> rcases hy_t2 with h | h | h <;> omega
          · omega
        · rcases hjb with ⟨l₀, l₁, hc, hcase⟩ | ⟨l₀, l₁, l₂, hc, _, _, hcase⟩
          · rcases hcase with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨h1, _⟩
            · exact ⟨l₀, by rw [hc]; simp, h0.1, h0.2.2.1, h0.2.2.2.2.1⟩
            · exact ⟨l₁, by rw [hc]; simp, h1.1, h1.2.2.1, h1.2.2.2.2.1⟩
            · exact ⟨l₀, by rw [hc]; simp, h0⟩
            · exact ⟨l₁, by rw [hc]; simp, h1⟩
          · rcases hcase with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨hx_t2, hy_t2, _⟩ | ⟨h0, _⟩ | ⟨h1, _⟩ |
              h56 | ⟨h5455, _⟩ | ⟨h5455, _⟩
            · exact ⟨l₀, by rw [hc]; simp, h0.1, h0.2.2.1, h0.2.2.2.2.1⟩
            · exact ⟨l₁, by rw [hc]; simp, h1.1, h1.2.2.1, h1.2.2.2.2.1⟩
            · exfalso
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx_t2 hy_t2
              rcases hx_t2 with rfl | rfl | rfl <;> rcases hy_t2 with h | h | h <;> omega
            · exact ⟨l₀, by rw [hc]; simp, h0⟩
            · exact ⟨l₁, by rw [hc]; simp, h1⟩
            · omega
            · omega
            · omega
      obtain ⟨la, hla, hxa⟩ := hex_lit j₁ b₁ h1
      obtain ⟨lb, hlb, hxb⟩ := hex_lit j₂ b₂ h2
      have hjeq : j₁ = j₂ := Fin.ext (holyer_port_unique hval j₁.2 j₂.2 hla hlb hxa hxb).1
      subst hjeq
      have hbeq : b₁ = b₂ := by
        by_contra hne_b
        have hpair : HolyerOwns N clauses σ (Sum.inr (j₁, false)) x y ∧
          HolyerOwns N clauses σ (Sum.inr (j₁, true)) x y := by
          cases b₁ <;> cases b₂ <;> simp_all
        obtain ⟨l₀, l₁, l₂, hc, _, _, hcf⟩ := hpair.1
        have hc_mem : clauses.getD j₁.1 [] ∈ clauses := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem j₁.2]; exact List.getElem_mem j₁.2
        have hnd_v : l₀.1 ≠ l₁.1 ∧ l₀.1 ≠ l₂.1 ∧ l₁.1 ≠ l₂.1 := by
          have hnd := hval.2.2.1 _ hc_mem; rw [hc] at hnd
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
          exact ⟨hnd.1.1, hnd.1.2, hnd.2.1⟩
        have hx_l2 : x / 54 = l₂.1 := by
          rcases hcf with ⟨hl2, _⟩ | ⟨hx_t2, hy_t2, _⟩ | hfr
          · exact hl2.2.2.1
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_t2 hy_t2
            rcases hx_t2 with rfl | rfl | rfl <;> rcases hy_t2 with h | h | h <;> omega
          · omega
        rcases hpair.2 with ⟨a, b, hc2, _⟩ | ⟨a, b, c, hc3, _, _, hct⟩
        · rw [hc] at hc2; simp at hc2
        · rw [hc] at hc3; simp only [List.cons.injEq, and_true] at hc3
          obtain ⟨rfl, rfl, rfl⟩ := hc3
          rcases hct with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨hx_t2, hy_t2, _⟩ | ⟨h0, _⟩ | ⟨h1, _⟩ |
            h56 | ⟨h5455, _⟩ | ⟨h5455, _⟩
          · dsimp only [isLitPortEdge] at h0; exact hnd_v.2.1 (by omega)
          · dsimp only [isLitPortEdge] at h1; exact hnd_v.2.2 (by omega)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx_t2 hy_t2
            rcases hx_t2 with rfl | rfl | rfl <;> rcases hy_t2 with h | h | h <;> omega
          · dsimp only [inLitPort] at h0; exact hnd_v.2.1 (by omega)
          · dsimp only [inLitPort] at h1; exact hnd_v.2.2 (by omega)
          · omega
          · omega
          · omega
      subst hbeq; rfl
    · have hjeq : j₁ = j₂ := by
        rcases (not_and_or.mp hboth_lt) with hx_ge | hy_ge
        · have hx1 := (hinr_fresh_j j₁ b₁ h1).1 (by omega)
          have hx2 := (hinr_fresh_j j₂ b₂ h2).1 (by omega)
          exact Fin.ext (by omega)
        · have hy1 := (hinr_fresh_j j₁ b₁ h1).2 (by omega)
          have hy2 := (hinr_fresh_j j₂ b₂ h2).2 (by omega)
          exact Fin.ext (by omega)
      subst hjeq
      have hbeq : b₁ = b₂ := by
        by_contra hne_b
        have hpair : HolyerOwns N clauses σ (Sum.inr (j₁, false)) x y ∧
          HolyerOwns N clauses σ (Sum.inr (j₁, true)) x y := by
          cases b₁ <;> cases b₂ <;> simp_all
        obtain ⟨l₀, l₁, l₂, hc, _, _, hcf⟩ := hpair.1
        have hc_mem : clauses.getD j₁.1 [] ∈ clauses := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem j₁.2]; exact List.getElem_mem j₁.2
        have hp_lt := portVertsNat_lt (s :=
          l₀.2.2) (hval.2.1 _ hc_mem l₀ (by rw [hc]; simp)).1 l₀.2.1
        have hq_lt := portVertsNat_lt (s :=
          l₁.2.2) (hval.2.1 _ hc_mem l₁ (by rw [hc]; simp)).1 l₁.2.1
        rcases hpair.2 with ⟨a, b, hc2, _⟩ | ⟨a, b, c, hc3, hxb, hyb, hct⟩
        · rw [hc] at hc2; simp at hc2
        · rw [hc] at hc3; simp only [List.cons.injEq, and_true] at hc3
          obtain ⟨rfl, rfl, rfl⟩ := hc3
          rcases hcf with ⟨hl2, _⟩ | ⟨hx_t2, hy_t2, hσ2⟩ | hfr
          · exact hboth_lt ⟨hl2.1, hl2.2.1⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx_t2 hy_t2
            have hp_nd := localPortVerts_nodup l₀.2.1 l₀.2.2
            have hv01 : l₀.1 ≠ l₁.1 := by
              have hnd := hval.2.2.1 _ hc_mem; rw [hc] at hnd
              simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
                List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
              exact hnd.1.1
            have hp_div := portVertsNat_div (v := l₀.1) (s := l₀.2.2) l₀.2.1
            have hq_div := portVertsNat_div (v := l₁.1) (s := l₁.2.2) l₁.2.1
            rcases hct with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, hσ2'⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩ |
              h56 | ⟨h5455, hy_pq⟩ | ⟨h5455, hx_pq⟩
            · dsimp only [isLitPortEdge] at h0
              rcases hx_t2 with rfl | rfl | rfl <;> rcases hy_t2 with rfl | rfl | rfl <;> omega
            · dsimp only [isLitPortEdge] at h1
              rcases hx_t2 with rfl | rfl | rfl <;> rcases hy_t2 with rfl | rfl | rfl <;> omega
            · exact hσ2 hσ2'
            · dsimp only [inLitPort] at h0 h1
              rcases hx_t2 with rfl | rfl | rfl <;> rcases hy_t2 with rfl | rfl | rfl <;> omega
            · dsimp only [inLitPort] at h0 h1
              rcases hx_t2 with rfl | rfl | rfl <;> rcases hy_t2 with rfl | rfl | rfl <;> omega
            · rcases hx_t2 with rfl | rfl | rfl <;> rcases hy_t2 with rfl | rfl | rfl <;> omega
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hy_pq
              rcases hy_t2 with rfl | rfl | rfl <;>
                rcases hy_pq with h | h | h | h | h <;>
                first | omega | (dsimp [portVertsNat_def] at h; omega)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hx_pq
              rcases hx_t2 with rfl | rfl | rfl <;>
                rcases hx_pq with h | h | h | h | h <;>
                first | omega | (dsimp [portVertsNat_def] at h; omega)
          · rcases hfr with hx54 | hy54
            · rcases hxb with hlt | hge <;> omega
            · rcases hyb with hlt | hge <;> omega
      subst hbeq; rfl

/-! ### Public Definitional API Lemmas -/

theorem portUsed_def (clauses : List (List (ℕ × Bool × ℕ))) (v : ℕ) (pol : Bool) (s : Fin 3) :
    portUsed clauses v pol s =
      clauses.any (fun c => c.any fun l => l.1 == v && l.2.1 == pol && l.2.2 == s.1) := rfl

end Papers.arxiv_2404_10023
