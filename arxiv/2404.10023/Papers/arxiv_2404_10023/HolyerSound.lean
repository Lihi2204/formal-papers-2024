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


public import Papers.arxiv_2404_10023.HolyerStates
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card

/-!
# Soundness of the Holyer Reduction (`arXiv:2404.10023`, §3)

Proves `holyer_sound`: if `buildHolyerGraph N clauses ∈ TriangleEdgePartition`, then the annotated
formula is satisfiable.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Logic.PL Cslib.Complexity Finset

private def holyerVarEmb (N : ℕ) (clauses : List (List (ℕ × Bool × ℕ)))
    (v : ℕ) (hv : v < N) (u : TorusV) :
    {x // x ∈ (buildHolyerGraph N clauses).vertices} :=
  ⟨54 * v + torusToNat u, by
    simp [buildHolyerGraph_def]; have := torusToNat_lt u; omega⟩

/-- Helper: if a literal `l` in clause `j` is falsified by `σ`, every edge of `l`'s port on
`T_{l.1}` is covered by a triangle `Q ∈ P` containing a non-port vertex of `T_{l.1}`. -/
private theorem holyer_falsified_consumed {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    {P : Finset (Finset {u // u ∈ (buildHolyerGraph N clauses).vertices})}
    {σ : ℕ → Bool}
    (hσ_state : ∀ v (hv : v < N),
      if σ v then (∀ r c, isUPortCell r c = false →
          (triU r c).image (holyerVarEmb N clauses v hv) ∈ P)
      else (∀ r c, isDPortCell r c = false →
          (triD r c).image (holyerVarEmb N clauses v hv) ∈ P))
    {l : ℕ × Bool × ℕ} (hv : l.1 < N) (hs : l.2.2 < 3) (hfalse : σ l.1 ≠ l.2.1)
    {u w : TorusV} (hu : u ∈ torusPortTri l.2.1 ⟨l.2.2, hs⟩)
    (hw : w ∈ torusPortTri l.2.1 ⟨l.2.2, hs⟩) (hne : u ≠ w) :
    ∃ Q ∈ P, holyerVarEmb N clauses l.1 hv u ∈ Q ∧ holyerVarEmb N clauses l.1 hv w ∈ Q ∧
      ∃ t ∈ Q, t.1 < 54 * N ∧ t.1 / 54 = l.1 ∧
        inLocalPort l.2.1 l.2.2 (t.1 % 54) = false := by
  have hnot : l.2.1 = !(σ l.1) := by
    cases h1 : σ l.1 <;> cases h2 : l.2.1 <;> simp_all
  rw [hnot] at hu hw ⊢
  exact varTorus_state_consumes_opp_port hv (σ l.1) ⟨l.2.2, hs⟩ (hσ_state l.1 hv) u hu w hw hne

/-- Helper: any clause edge touching a port vertex of literal `l` in clause `j` must belong
to clause `j`. -/
private theorem clause_edge_at_port_eq {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses) {j j' : ℕ} (hj : j < clauses.length)
    (hj' : j' < clauses.length) {l : ℕ × Bool × ℕ} (hl : l ∈ clauses.getD j [])
    (hs : l.2.2 < 3) {x y : ℕ}
    (hx_lt : x < 54 * N) (hx_div : x / 54 = l.1)
    (hx_lp : inLocalPort l.2.1 l.2.2 (x % 54) = true)
    (he : (x, y) ∈ clauseGadgetEdges (54 * N + 57 * j') (clauses.getD j' []) ∨
          (y, x) ∈ clauseGadgetEdges (54 * N + 57 * j') (clauses.getD j' [])) :
    j' = j := by
  by_contra hne_j
  have hce : ∃ l' ∈ clauses.getD j' [], ∃ hs' : l'.2.2 < 3,
      x / 54 = l'.1 ∧ inLocalPort l'.2.1 l'.2.2 (x % 54) = true := by
    rcases he with h | h
    · exact (clauseEdge_endpoints_in_clause hval hj' h x (by simp)).resolve_left (by omega)
    · exact (clauseEdge_endpoints_in_clause hval hj' h x (by simp)).resolve_left (by omega)
  obtain ⟨l', hl', hs', hdiv, hlp⟩ := hce
  have hdiv' : l'.1 = l.1 := by omega
  have hxmod_lt : x % 54 < 54 := Nat.mod_lt x (by omega)
  have h1_in := (inLocalPort_iff l'.2.1 ⟨l'.2.2, hs'⟩ (natToTorus (x % 54) hxmod_lt)).mp
    (by rwa [torusToNat_natToTorus])
  have h2_in := (inLocalPort_iff l.2.1 ⟨l.2.2, hs⟩ (natToTorus (x % 54) hxmod_lt)).mp
    (by rwa [torusToNat_natToTorus])
  have hs_eq : l'.2.2 = l.2.2 := by
    by_contra hne_s
    have hne_p : (l'.2.1, (⟨l'.2.2, hs'⟩ : Fin 3)) ≠ (l.2.1, ⟨l.2.2, hs⟩) := fun h =>
      hne_s (congrArg (fun p : Bool × Fin 3 => p.2.1) h)
    exact (torus_ports_dist_ge_two _ _ _ _ hne_p _ h1_in _ h2_in).1 rfl
  exact hval.2.2.2 j' hj' j hj hne_j l' hl' l hl (Prod.ext hdiv' hs_eq)

/-- Helper: 1-clause soundness case. -/
private theorem holyer_sound_clause1 {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    {P : Finset (Finset {u // u ∈ (buildHolyerGraph N clauses).vertices})}
    {σ : ℕ → Bool}
    (hval : IsValidAnnotated N clauses)
    (hP : IsKdEdgePartition (buildHolyerGraph N clauses).induced 3 P)
    (hσ_state : ∀ v (hv : v < N),
      if σ v then (∀ r c, isUPortCell r c = false →
          (triU r c).image (holyerVarEmb N clauses v hv) ∈ P)
      else (∀ r c, isDPortCell r c = false →
          (triD r c).image (holyerVarEmb N clauses v hv) ∈ P))
    {j : ℕ} (hj : j < clauses.length) {l₀ : ℕ × Bool × ℕ}
    (hget : clauses.getD j [] = [l₀]) (hc : [l₀] ∈ clauses) :
    ∃ l ∈ ([l₀] : List _), σ l.1 = l.2.1 := by
  refine ⟨l₀, by simp, ?_⟩
  by_contra hfalse
  have hl0_in : l₀ ∈ ([l₀] : List _) := by simp
  have hv0 := (hval.2.1 [l₀] hc l₀ hl0_in).1
  have hs0 := (hval.2.1 [l₀] hc l₀ hl0_in).2
  let pv := torusPortVerts l₀.2.1 ⟨l₀.2.2, hs0⟩
  have hu_m : pv.1 ∈ torusPortTri l₀.2.1 ⟨l₀.2.2, hs0⟩ := by
    rw [torusPortTri_eq_verts]; simp [pv]
  have hw_m : pv.2.1 ∈ torusPortTri l₀.2.1 ⟨l₀.2.2, hs0⟩ := by
    rw [torusPortTri_eq_verts]; simp [pv]
  have hne_uw : pv.1 ≠ pv.2.1 := by
    have hloc := localPortVerts_nodup l₀.2.1 l₀.2.2
    have heq := localPortVerts_eq_torusPortVerts l₀.2.1 ⟨l₀.2.2, hs0⟩
    intro h; exact hloc.1 (by rw [heq]; dsimp [pv]; rw [h])
  obtain ⟨Q, hQP, huQ, hwQ, _⟩ :=
    holyer_falsified_consumed hσ_state hv0 hs0 hfalse hu_m hw_m hne_uw
  have hadj : (buildHolyerGraph N clauses).induced.Adj (holyerVarEmb N clauses l₀.1 hv0 pv.1)
      (holyerVarEmb N clauses l₀.1 hv0 pv.2.1) :=
    (hP.isNClique Q hQP).1 huQ hwQ (fun h => hne_uw (torusToNat_injective (by
      have := congrArg Subtype.val h; dsimp [holyerVarEmb] at this; omega)))
  rcases holyer_adj_cases hadj with ⟨v', hv', i, k, hik, hnd, hor⟩ | ⟨j', hj', he⟩
  · obtain ⟨hi_lt, hk_lt, _, _⟩ := (mem_torusEdgePairs_iff i k).mp hik
    have hvv : v' = l₀.1 := by rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      (dsimp [holyerVarEmb] at h1; have := torusToNat_lt pv.1; omega)
    subst hvv
    have hin_i : inLocalPort l₀.2.1 l₀.2.2 i = true := by
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : i = torusToNat pv.1 := by dsimp [holyerVarEmb] at h1; omega
        rw [this]; exact (inLocalPort_iff l₀.2.1 ⟨l₀.2.2, hs0⟩ pv.1).mpr hu_m
      · have : i = torusToNat pv.2.1 := by dsimp [holyerVarEmb] at h2; omega
        rw [this]; exact (inLocalPort_iff l₀.2.1 ⟨l₀.2.2, hs0⟩ pv.2.1).mpr hw_m
    have hin_k : inLocalPort l₀.2.1 l₀.2.2 k = true := by
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : k = torusToNat pv.2.1 := by dsimp [holyerVarEmb] at h2; omega
        rw [this]; exact (inLocalPort_iff l₀.2.1 ⟨l₀.2.2, hs0⟩ pv.2.1).mpr hw_m
      · have : k = torusToNat pv.1 := by dsimp [holyerVarEmb] at h1; omega
        rw [this]; exact (inLocalPort_iff l₀.2.1 ⟨l₀.2.2, hs0⟩ pv.1).mpr hu_m
    have hdel : isDeletedUnitEdge clauses l₀.1 i k = true := by
      simp only [isDeletedUnitEdge_def, List.any_eq_true]
      exact ⟨[l₀], hc, by simp [hin_i, hin_k]⟩
    rw [hnd] at hdel; cases hdel
  · have hmod : (holyerVarEmb N clauses l₀.1 hv0 pv.1).1 % 54 = torusToNat pv.1 := by
      dsimp [holyerVarEmb]; have := torusToNat_lt pv.1; omega
    have hjj : j' = j := clause_edge_at_port_eq hval hj hj' (by rw [hget]; simp) hs0
      (by dsimp [holyerVarEmb]; have := torusToNat_lt pv.1; omega)
      (by dsimp [holyerVarEmb]; have := torusToNat_lt pv.1; omega)
      (by rw [hmod]; exact (inLocalPort_iff l₀.2.1 ⟨l₀.2.2, hs0⟩ pv.1).mpr hu_m) he
    subst hjj
    rw [hget] at he
    simp [clauseGadgetEdges_def] at he

/-- Helper: 2-clause soundness case. -/
private theorem holyer_sound_clause2 {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    {P : Finset (Finset {u // u ∈ (buildHolyerGraph N clauses).vertices})}
    {σ : ℕ → Bool}
    (hval : IsValidAnnotated N clauses)
    (hP : IsKdEdgePartition (buildHolyerGraph N clauses).induced 3 P)
    (hσ_state : ∀ v (hv : v < N),
      if σ v then (∀ r c, isUPortCell r c = false →
          (triU r c).image (holyerVarEmb N clauses v hv) ∈ P)
      else (∀ r c, isDPortCell r c = false →
          (triD r c).image (holyerVarEmb N clauses v hv) ∈ P))
    {j : ℕ} (hj : j < clauses.length) {l₀ l₁ : ℕ × Bool × ℕ}
    (hget : clauses.getD j [] = [l₀, l₁]) (hc : [l₀, l₁] ∈ clauses) :
    ∃ l ∈ ([l₀, l₁] : List _), σ l.1 = l.2.1 := by
  classical
  by_contra hall_false
  push Not at hall_false
  have hf0 : σ l₀.1 ≠ l₀.2.1 := hall_false l₀ (by simp)
  have hf1 : σ l₁.1 ≠ l₁.2.1 := hall_false l₁ (by simp)
  have hv0 := (hval.2.1 [l₀, l₁] hc l₀ (by simp)).1
  have hs0 := (hval.2.1 [l₀, l₁] hc l₀ (by simp)).2
  have hv1 := (hval.2.1 [l₀, l₁] hc l₁ (by simp)).1
  have hs1 := (hval.2.1 [l₀, l₁] hc l₁ (by simp)).2
  have hv01 : l₀.1 ≠ l₁.1 := by
    have hnd := hval.2.2.1 [l₀, l₁] hc
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, and_true] at hnd
    exact hnd.1
  let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
  let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
  have hp_lt := portVertsNat_lt (s := l₀.2.2) hv0 l₀.2.1
  have hq_lt := portVertsNat_lt (s := l₁.2.2) hv1 l₁.2.1
  have hp_div := portVertsNat_div (v := l₀.1) (s := l₀.2.2) l₀.2.1
  have hq_div := portVertsNat_div (v := l₁.1) (s := l₁.2.2) l₁.2.1
  let emb6 : Fin 6 → {u // u ∈ (buildHolyerGraph N clauses).vertices} := fun i =>
    ⟨k222VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 i, by
      simp only [buildHolyerGraph_def, List.mem_range]
      fin_cases i <;> simp only [k222VertMap_def, p, q] <;> omega⟩
  have h01_adj : (buildHolyerGraph N clauses).induced.Adj (emb6 0) (emb6 1) := by
    simp only [Graph.induced_adj, Graph.toSimpleGraph_adj, buildHolyerGraph_def, List.mem_append,
      List.mem_flatMap, List.mem_range, emb6, k222VertMap_def]
    refine ⟨fun h => hv01 (by dsimp [p, q] at h; omega), Or.inl (Or.inr ⟨j, hj, ?_⟩)⟩
    rw [hget]; simp [clauseGadgetEdges_def, p, q]
  obtain ⟨Q, hQP, h0Q, h1Q⟩ := hP.covers_edges _ _ h01_adj
  have hex_z : ∃ z ∈ Q, z ≠ emb6 0 ∧ z ≠ emb6 1 := by
    have hsub : ({emb6 0, emb6 1} : Finset _) ⊆ Q := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hlt_c : ({emb6 0, emb6 1} : Finset _).card < Q.card := by
      rw [Finset.card_pair h01_adj.ne, (hP.isNClique Q hQP).2]; omega
    obtain ⟨z, hzQ, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_c
    exact ⟨z, hzQ, fun h => hz_not (by simp [h]), fun h => hz_not (by simp [h])⟩
  obtain ⟨z, hzQ, hz0, hz1⟩ := hex_z
  have h0z : (buildHolyerGraph N clauses).induced.Adj (emb6 0) z :=
    (hP.isNClique Q hQP).1 h0Q hzQ hz0.symm
  have h1z : (buildHolyerGraph N clauses).induced.Adj (emb6 1) z :=
    (hP.isNClique Q hQP).1 h1Q hzQ hz1.symm
  have hz_case : z = emb6 5 ∨ z = emb6 2 := by
    by_cases hz_v0 : z.1 / 54 = l₀.1 ∧ z.1 < 54 * N
    · rcases holyer_adj_cases h1z with ⟨v', hv', i, k, hik, _, hor⟩ | ⟨j', hj', he⟩
      · exfalso
        obtain ⟨hi_lt, hk_lt, _, _⟩ := (mem_torusEdgePairs_iff i k).mp hik
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (dsimp [emb6, k222VertMap_def, q] at h1 h2; exact hv01 (by omega))
      · have hloc_lt := localPortVerts_lt l₁.2.1 l₁.2.2
        have hmod : (emb6 1).1 % 54 = (localPortVerts l₁.2.1 l₁.2.2).1 := by
          dsimp [emb6, k222VertMap_def, q, portVertsNat_def]; omega
        have hjj : j' = j := clause_edge_at_port_eq hval hj hj' (by rw [hget]; simp) hs1
          (by dsimp [emb6, k222VertMap_def, q]; omega)
          (by dsimp [emb6, k222VertMap_def, q]; omega)
          (by rw [hmod]; simp [inLocalPort_def]) he
        subst hjj
        rw [hget] at he
        simp only [clauseGadgetEdges_def, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, emb6, k222VertMap_def] at he
        have hp_nd := localPortVerts_nodup l₀.2.1 l₀.2.2
        have hq_nd := localPortVerts_nodup l₁.2.1 l₁.2.2
        have hq1_ne_p0 : q.1 ≠ p.1 := fun h => hv01 (by dsimp [p, q] at h; omega)
        have hq1_ne_p1 : q.1 ≠ p.2.1 := fun h => hv01 (by dsimp [p, q] at h; omega)
        have hq1_ne_p2 : q.1 ≠ p.2.2 := fun h => hv01 (by dsimp [p, q] at h; omega)
        have hq1_ne_q1 : q.1 ≠ q.2.1 :=
          fun h => hq_nd.1 (by dsimp [q, portVertsNat_def] at h; omega)
        have hq1_ne_q2 : q.1 ≠ q.2.2 :=
          fun h => hq_nd.2.1 (by dsimp [q, portVertsNat_def] at h; omega)
        rcases he with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) |
                       (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact absurd h1 hq1_ne_p0
        · exact Or.inr (Subtype.ext h2)
        · exact absurd h1 hq1_ne_p1
        · exact absurd h1 hq1_ne_q1
        · exact absurd h1 hq1_ne_p2
        · exact absurd h1 hq1_ne_q2
        · exact absurd (Subtype.ext h1) hz0
        · exact absurd h2 hq1_ne_p1
        · exact absurd h2 hq1_ne_q1
        · exact absurd h2 hq1_ne_p2
        · exact absurd h2 hq1_ne_q2
        · exact absurd h2 hq1_ne_p0
    · rcases holyer_adj_cases h0z with ⟨v', hv', i, k, hik, _, hor⟩ | ⟨j', hj', he⟩
      · exfalso
        obtain ⟨hi_lt, hk_lt, _, _⟩ := (mem_torusEdgePairs_iff i k).mp hik
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (dsimp [emb6, k222VertMap_def, p] at h1 h2; exact hz_v0 ⟨by omega, by omega⟩)
      · have hloc_lt := localPortVerts_lt l₀.2.1 l₀.2.2
        have hmod : (emb6 0).1 % 54 = (localPortVerts l₀.2.1 l₀.2.2).1 := by
          dsimp [emb6, k222VertMap_def, p, portVertsNat_def]; omega
        have hjj : j' = j := clause_edge_at_port_eq hval hj hj' (by rw [hget]; simp) hs0
          (by dsimp [emb6, k222VertMap_def, p]; omega)
          (by dsimp [emb6, k222VertMap_def, p]; omega)
          (by rw [hmod]; simp [inLocalPort_def]) he
        subst hjj
        rw [hget] at he
        simp only [clauseGadgetEdges_def, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, emb6, k222VertMap_def] at he
        have hp_nd := localPortVerts_nodup l₀.2.1 l₀.2.2
        have hp0_ne_q0 : p.1 ≠ q.1 := fun h => hv01 (by dsimp [p, q] at h; omega)
        have hp0_ne_q1 : p.1 ≠ q.2.1 := fun h => hv01 (by dsimp [p, q] at h; omega)
        have hp0_ne_q2 : p.1 ≠ q.2.2 := fun h => hv01 (by dsimp [p, q] at h; omega)
        have hp0_ne_p1 : p.1 ≠ p.2.1 :=
          fun h => hp_nd.1 (by dsimp [p, portVertsNat_def] at h; omega)
        have hp0_ne_p2 : p.1 ≠ p.2.2 :=
          fun h => hp_nd.2.1 (by dsimp [p, portVertsNat_def] at h; omega)
        rcases he with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) |
                       (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact absurd (Subtype.ext h2) hz1
        · exact absurd h1 hp0_ne_q0
        · exact absurd h1 hp0_ne_p1
        · exact absurd h1 hp0_ne_q1
        · exact absurd h1 hp0_ne_p2
        · exact absurd h1 hp0_ne_q2
        · exact absurd h2 hp0_ne_q0
        · exact absurd h2 hp0_ne_p1
        · exact absurd h2 hp0_ne_q1
        · exact absurd h2 hp0_ne_p2
        · exact absurd h2 hp0_ne_q2
        · exact Or.inl (Subtype.ext h1)
  rcases hz_case with rfl | rfl
  · let pv := torusPortVerts l₁.2.1 ⟨l₁.2.2, hs1⟩
    have hloc := localPortVerts_eq_torusPortVerts l₁.2.1 ⟨l₁.2.2, hs1⟩
    have h1eq : holyerVarEmb N clauses l₁.1 hv1 pv.1 = emb6 1 := Subtype.ext (by
      dsimp [holyerVarEmb, emb6, k222VertMap_def, q, portVertsNat_def]; rw [hloc])
    have h5eq : holyerVarEmb N clauses l₁.1 hv1 pv.2.2 = emb6 5 := Subtype.ext (by
      dsimp [holyerVarEmb, emb6, k222VertMap_def, q, portVertsNat_def]; rw [hloc])
    have hne_p : pv.1 ≠ pv.2.2 := fun h => (localPortVerts_nodup l₁.2.1 l₁.2.2).2.1
      (by rw [hloc]; dsimp [pv]; rw [h])
    obtain ⟨Q₂, hQ₂P, huQ₂, hwQ₂, t, htQ₂, _, ht_div, ht_np⟩ :=
      holyer_falsified_consumed hσ_state hv1 hs1 hf1
        (by rw [torusPortTri_eq_verts]; simp [pv])
        (by rw [torusPortTri_eq_verts]; simp [pv]) hne_p
    rw [h1eq] at huQ₂; rw [h5eq] at hwQ₂
    have hQne : Q ≠ Q₂ := by
      intro h; subst h
      have ht_in : t = emb6 0 ∨ t = emb6 1 ∨ t = emb6 5 := by
        have hsub : ({emb6 0, emb6 1, emb6 5} : Finset _) ⊆ Q := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hcard3 : ({emb6 0, emb6 1, emb6 5} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hz1.symm]
          simp [h01_adj.ne, hz0.symm]
        have hQ_eq := Finset.eq_of_subset_of_card_le hsub
          (by rw [hcard3, (hP.isNClique Q hQP).2])
        rw [← hQ_eq] at htQ₂; simp only [Finset.mem_insert, Finset.mem_singleton] at htQ₂
        exact htQ₂
      rcases ht_in with rfl | rfl | rfl
      · dsimp [emb6, k222VertMap_def, p] at ht_div; exact hv01 (by omega)
      · have hloc_lt := localPortVerts_lt l₁.2.1 l₁.2.2
        have hmod : (emb6 1).1 % 54 = (localPortVerts l₁.2.1 l₁.2.2).1 := by
          dsimp [emb6, k222VertMap_def, q, portVertsNat_def]; omega
        rw [hmod] at ht_np; simp [inLocalPort_def] at ht_np
      · have hloc_lt := localPortVerts_lt l₁.2.1 l₁.2.2
        have hmod : (emb6 5).1 % 54 = (localPortVerts l₁.2.1 l₁.2.2).2.2 := by
          dsimp [emb6, k222VertMap_def, q, portVertsNat_def]; omega
        rw [hmod] at ht_np; simp [inLocalPort_def] at ht_np
    have hle := hP.edge_disjoint Q hQP Q₂ hQ₂P hQne
    have hsub : ({emb6 1, emb6 5} : Finset _) ⊆ Q ∩ Q₂ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
    have h2 : 2 ≤ (Q ∩ Q₂).card := by
      calc 2 = ({emb6 1, emb6 5} : Finset _).card := (Finset.card_pair hz1.symm).symm
        _ ≤ (Q ∩ Q₂).card := Finset.card_le_card hsub
    omega
  · let pv := torusPortVerts l₀.2.1 ⟨l₀.2.2, hs0⟩
    have hloc := localPortVerts_eq_torusPortVerts l₀.2.1 ⟨l₀.2.2, hs0⟩
    have h0eq : holyerVarEmb N clauses l₀.1 hv0 pv.1 = emb6 0 := Subtype.ext (by
      dsimp [holyerVarEmb, emb6, k222VertMap_def, p, portVertsNat_def]; rw [hloc])
    have h2eq : holyerVarEmb N clauses l₀.1 hv0 pv.2.1 = emb6 2 := Subtype.ext (by
      dsimp [holyerVarEmb, emb6, k222VertMap_def, p, portVertsNat_def]; rw [hloc])
    have hne_p : pv.1 ≠ pv.2.1 := fun h => (localPortVerts_nodup l₀.2.1 l₀.2.2).1
      (by rw [hloc]; dsimp [pv]; rw [h])
    obtain ⟨Q₂, hQ₂P, huQ₂, hwQ₂, t, htQ₂, _, ht_div, ht_np⟩ :=
      holyer_falsified_consumed hσ_state hv0 hs0 hf0
        (by rw [torusPortTri_eq_verts]; simp [pv])
        (by rw [torusPortTri_eq_verts]; simp [pv]) hne_p
    rw [h0eq] at huQ₂; rw [h2eq] at hwQ₂
    have hQne : Q ≠ Q₂ := by
      intro h; subst h
      have ht_in : t = emb6 0 ∨ t = emb6 1 ∨ t = emb6 2 := by
        have hsub : ({emb6 0, emb6 1, emb6 2} : Finset _) ⊆ Q := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hcard3 : ({emb6 0, emb6 1, emb6 2} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hz1.symm]
          simp [h01_adj.ne, hz0.symm]
        have hQ_eq := Finset.eq_of_subset_of_card_le hsub
          (by rw [hcard3, (hP.isNClique Q hQP).2])
        rw [← hQ_eq] at htQ₂; simp only [Finset.mem_insert, Finset.mem_singleton] at htQ₂
        exact htQ₂
      rcases ht_in with rfl | rfl | rfl
      · have hloc_lt := localPortVerts_lt l₀.2.1 l₀.2.2
        have hmod : (emb6 0).1 % 54 = (localPortVerts l₀.2.1 l₀.2.2).1 := by
          dsimp [emb6, k222VertMap_def, p, portVertsNat_def]; omega
        rw [hmod] at ht_np; simp [inLocalPort_def] at ht_np
      · dsimp [emb6, k222VertMap_def, q] at ht_div; exact hv01 (by omega)
      · have hloc_lt := localPortVerts_lt l₀.2.1 l₀.2.2
        have hmod : (emb6 2).1 % 54 = (localPortVerts l₀.2.1 l₀.2.2).2.1 := by
          dsimp [emb6, k222VertMap_def, p, portVertsNat_def]; omega
        rw [hmod] at ht_np; simp [inLocalPort_def] at ht_np
    have hle := hP.edge_disjoint Q hQP Q₂ hQ₂P hQne
    have hsub : ({emb6 0, emb6 2} : Finset _) ⊆ Q ∩ Q₂ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
    have h2 : 2 ≤ (Q ∩ Q₂).card := by
      calc 2 = ({emb6 0, emb6 2} : Finset _).card := (Finset.card_pair hz0.symm).symm
        _ ≤ (Q ∩ Q₂).card := Finset.card_le_card hsub
    omega

/-- Helper: in a 3-clause `[l₀, l₁, l₂]`, any common neighbor `z` of `k9Emb 0` and
`k9Emb x` (`x ∈ {3, 4}`) must lie inside `K_9`. -/
private theorem holyer_k9_common_nbr {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses) {j : ℕ} (hj : j < clauses.length)
    {l₀ l₁ l₂ : ℕ × Bool × ℕ} (hget : clauses.getD j [] = [l₀, l₁, l₂])
    (hv0 : l₀.1 < N) (hs0 : l₀.2.2 < 3) (hv1 : l₁.1 < N) (hs1 : l₁.2.2 < 3)
    (hv2 : l₂.1 < N) (hnd_v : l₀.1 ≠ l₁.1 ∧ l₀.1 ≠ l₂.1 ∧ l₁.1 ≠ l₂.1)
    (k9Emb : Fin 9 → {u // u ∈ (buildHolyerGraph N clauses).vertices})
    (hk9_def : ∀ i : Fin 9, (k9Emb i).1 =
      let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
      let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
      k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 (54 * N + 57 * j) i.1)
    {x : Fin 9} (hx : x = 3 ∨ x = 4)
    {z : {u // u ∈ (buildHolyerGraph N clauses).vertices}}
    (hxz : (buildHolyerGraph N clauses).induced.Adj (k9Emb x) z)
    (h0z : (buildHolyerGraph N clauses).induced.Adj (k9Emb 0) z) :
    ∃ y : Fin 9, z = k9Emb y := by
  have hp_lt := portVertsNat_lt (s := l₀.2.2) hv0 l₀.2.1
  have hq_lt := portVertsNat_lt (s := l₁.2.2) hv1 l₁.2.1
  have hr_lt := portVertsNat_lt (s := l₂.2.2) hv2 l₂.2.1
  have hp_div := portVertsNat_div (v := l₀.1) (s := l₀.2.2) l₀.2.1
  have hq_div := portVertsNat_div (v := l₁.1) (s := l₁.2.2) l₁.2.1
  have hr_div := portVertsNat_div (v := l₂.1) (s := l₂.2.2) l₂.2.1
  have hk9_0 : (k9Emb 0).1 = (portVertsNat l₀.1 l₀.2.1 l₀.2.2).1 := by
    simpa [k9VertMap_def] using hk9_def 0
  have hk9_3 : (k9Emb 3).1 = (portVertsNat l₁.1 l₁.2.1 l₁.2.2).1 := by
    simpa [k9VertMap_def] using hk9_def 3
  have hk9_4 : (k9Emb 4).1 = (portVertsNat l₁.1 l₁.2.1 l₁.2.2).2.1 := by
    simpa [k9VertMap_def] using hk9_def 4
  by_cases hz_v1 : z.1 / 54 = l₁.1 ∧ z.1 < 54 * N
  · rcases holyer_adj_cases h0z with ⟨v', hv', i, k, hik, _, hor⟩ | ⟨j', hj', he⟩
    · exfalso
      obtain ⟨hi_lt, hk_lt, _, _⟩ := (mem_torusEdgePairs_iff i k).mp hik
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (rw [hk9_0] at h1; exact hnd_v.1 (by omega))
    · have hloc_lt := localPortVerts_lt l₀.2.1 l₀.2.2
      have hmod : (k9Emb 0).1 % 54 = (localPortVerts l₀.2.1 l₀.2.2).1 := by
        rw [hk9_0]; dsimp [portVertsNat_def]; omega
      have hjj : j' = j := clause_edge_at_port_eq hval hj hj' (by rw [hget]; simp) hs0
        (by rw [hk9_0]; omega) (by rw [hk9_0]; omega) (by rw [hmod]; simp [inLocalPort_def]) he
      subst hjj
      rw [hget] at he
      simp only [clauseGadgetEdges_def, List.mem_append, List.mem_map, Prod.mk.injEq] at he
      rcases he with (⟨⟨i, k⟩, hik, h1, h2⟩ | ⟨⟨i, k⟩, hik, h1, h2⟩) |
                     (⟨⟨i, k⟩, hik, h1, h2⟩ | ⟨⟨i, k⟩, hik, h1, h2⟩)
      · exfalso
        dsimp [auxVertMap_def] at h2
        split_ifs at h2 <;> [exact hnd_v.1 (by omega); omega; omega;
          exact hnd_v.2.2 (by omega); exact hnd_v.2.2 (by omega);
          exact hnd_v.2.2 (by omega); omega]
      · have hlt := (mem_k9NonPortEdgePairs_iff i k).mp hik
        exact ⟨⟨k, hlt.2.1⟩, Subtype.ext (by rw [hk9_def]; exact h2.symm)⟩
      · exfalso
        dsimp [auxVertMap_def] at h1
        split_ifs at h1 <;> [exact hnd_v.1 (by omega); omega; omega;
          exact hnd_v.2.2 (by omega); exact hnd_v.2.2 (by omega);
          exact hnd_v.2.2 (by omega); omega]
      · have hlt := (mem_k9NonPortEdgePairs_iff i k).mp hik
        exact ⟨⟨i, hlt.1⟩, Subtype.ext (by rw [hk9_def]; exact h1.symm)⟩
  · rcases holyer_adj_cases hxz with ⟨v', hv', i, k, hik, _, hor⟩ | ⟨j', hj', he⟩
    · exfalso
      obtain ⟨hi_lt, hk_lt, _, _⟩ := (mem_torusEdgePairs_iff i k).mp hik
      rcases hx with rfl | rfl
      · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (rw [hk9_3] at h1; exact hz_v1 ⟨by omega, by omega⟩)
      · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (rw [hk9_4] at h1; exact hz_v1 ⟨by omega, by omega⟩)
    · have hloc_lt := localPortVerts_lt l₁.2.1 l₁.2.2
      have hjj : j' = j := by
        rcases hx with rfl | rfl
        · have hmod : (k9Emb 3).1 % 54 = (localPortVerts l₁.2.1 l₁.2.2).1 := by
            rw [hk9_3]; dsimp [portVertsNat_def]; omega
          exact clause_edge_at_port_eq hval hj hj' (by rw [hget]; simp) hs1
            (by rw [hk9_3]; omega) (by rw [hk9_3]; omega) (by rw [hmod]; simp [inLocalPort_def]) he
        · have hmod : (k9Emb 4).1 % 54 = (localPortVerts l₁.2.1 l₁.2.2).2.1 := by
            rw [hk9_4]; dsimp [portVertsNat_def]; omega
          exact clause_edge_at_port_eq hval hj hj' (by rw [hget]; simp) hs1
            (by rw [hk9_4]; omega) (by rw [hk9_4]; omega) (by rw [hmod]; simp [inLocalPort_def]) he
      subst hjj
      rw [hget] at he
      simp only [clauseGadgetEdges_def, List.mem_append, List.mem_map, Prod.mk.injEq] at he
      rcases he with (⟨⟨i, k⟩, hik, h1, h2⟩ | ⟨⟨i, k⟩, hik, h1, h2⟩) |
                     (⟨⟨i, k⟩, hik, h1, h2⟩ | ⟨⟨i, k⟩, hik, h1, h2⟩)
      · exfalso
        rcases hx with rfl | rfl
        · rw [hk9_3] at h1; dsimp [auxVertMap_def] at h1
          split_ifs at h1 <;> [exact hnd_v.1 (by omega); omega; omega;
            exact hnd_v.2.2 (by omega); exact hnd_v.2.2 (by omega);
            exact hnd_v.2.2 (by omega); omega]
        · rw [hk9_4] at h1; dsimp [auxVertMap_def] at h1
          split_ifs at h1 <;> [exact hnd_v.1 (by omega); omega; omega;
            exact hnd_v.2.2 (by omega); exact hnd_v.2.2 (by omega);
            exact hnd_v.2.2 (by omega); omega]
      · have hlt := (mem_k9NonPortEdgePairs_iff i k).mp hik
        exact ⟨⟨k, hlt.2.1⟩, Subtype.ext (by rw [hk9_def]; exact h2.symm)⟩
      · exfalso
        rcases hx with rfl | rfl
        · rw [hk9_3] at h2; dsimp [auxVertMap_def] at h2
          split_ifs at h2 <;> [exact hnd_v.1 (by omega); omega; omega;
            exact hnd_v.2.2 (by omega); exact hnd_v.2.2 (by omega);
            exact hnd_v.2.2 (by omega); omega]
        · rw [hk9_4] at h2; dsimp [auxVertMap_def] at h2
          split_ifs at h2 <;> [exact hnd_v.1 (by omega); omega; omega;
            exact hnd_v.2.2 (by omega); exact hnd_v.2.2 (by omega);
            exact hnd_v.2.2 (by omega); omega]
      · have hlt := (mem_k9NonPortEdgePairs_iff i k).mp hik
        exact ⟨⟨i, hlt.1⟩, Subtype.ext (by rw [hk9_def]; exact h1.symm)⟩

/-- Helper: if `Q = {a, b, c} ∈ P` shares two distinct vertices `{a, b}` with a consuming
triangle `Q₂ ∈ P` that contains a vertex `t ∉ {a, b, c}`, contradiction. -/
private theorem triangle_disjoint_contradiction {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : Finset (Finset V)} (hP : IsKdEdgePartition G 3 P)
    {Q Q₂ : Finset V} (hQP : Q ∈ P) (hQ₂P : Q₂ ∈ P)
    {a b : V} (hab : a ≠ b) (haQ : a ∈ Q) (hbQ : b ∈ Q) (haQ₂ : a ∈ Q₂) (hbQ₂ : b ∈ Q₂)
    (hne : Q ≠ Q₂) : False := by
  have hle := hP.edge_disjoint Q hQP Q₂ hQ₂P hne
  have hsub : ({a, b} : Finset V) ⊆ Q ∩ Q₂ := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
  have h2 : 2 ≤ (Q ∩ Q₂).card := by
    calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
      _ ≤ (Q ∩ Q₂).card := Finset.card_le_card hsub
  omega

/-- Helper: 3-clause soundness case. -/
private theorem holyer_sound_clause3 {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    {P : Finset (Finset {u // u ∈ (buildHolyerGraph N clauses).vertices})}
    {σ : ℕ → Bool}
    (hval : IsValidAnnotated N clauses)
    (hP : IsKdEdgePartition (buildHolyerGraph N clauses).induced 3 P)
    (hσ_state : ∀ v (hv : v < N),
      if σ v then (∀ r c, isUPortCell r c = false →
          (triU r c).image (holyerVarEmb N clauses v hv) ∈ P)
      else (∀ r c, isDPortCell r c = false →
          (triD r c).image (holyerVarEmb N clauses v hv) ∈ P))
    {j : ℕ} (hj : j < clauses.length) {l₀ l₁ l₂ : ℕ × Bool × ℕ}
    (hget : clauses.getD j [] = [l₀, l₁, l₂]) (hc : [l₀, l₁, l₂] ∈ clauses) :
    ∃ l ∈ ([l₀, l₁, l₂] : List _), σ l.1 = l.2.1 := by
  classical
  by_contra hall_false
  push Not at hall_false
  have hf0 : σ l₀.1 ≠ l₀.2.1 := hall_false l₀ (by simp)
  have hf1 : σ l₁.1 ≠ l₁.2.1 := hall_false l₁ (by simp)
  have hf2 : σ l₂.1 ≠ l₂.2.1 := hall_false l₂ (by simp)
  have hv0 := (hval.2.1 [l₀, l₁, l₂] hc l₀ (by simp)).1
  have hs0 := (hval.2.1 [l₀, l₁, l₂] hc l₀ (by simp)).2
  have hv1 := (hval.2.1 [l₀, l₁, l₂] hc l₁ (by simp)).1
  have hs1 := (hval.2.1 [l₀, l₁, l₂] hc l₁ (by simp)).2
  have hv2 := (hval.2.1 [l₀, l₁, l₂] hc l₂ (by simp)).1
  have hs2 := (hval.2.1 [l₀, l₁, l₂] hc l₂ (by simp)).2
  have hnd_v : l₀.1 ≠ l₁.1 ∧ l₀.1 ≠ l₂.1 ∧ l₁.1 ≠ l₂.1 := by
    have hnd := hval.2.2.1 [l₀, l₁, l₂] hc
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
    exact ⟨hnd.1.1, hnd.1.2, hnd.2.1⟩
  let p := portVertsNat l₀.1 l₀.2.1 l₀.2.2
  let q := portVertsNat l₁.1 l₁.2.1 l₁.2.2
  let r := portVertsNat l₂.1 l₂.2.1 l₂.2.2
  let base := 54 * N + 57 * j
  have hp_lt := portVertsNat_lt (s := l₀.2.2) hv0 l₀.2.1
  have hq_lt := portVertsNat_lt (s := l₁.2.2) hv1 l₁.2.1
  have hr_lt := portVertsNat_lt (s := l₂.2.2) hv2 l₂.2.1
  have hp_div := portVertsNat_div (v := l₀.1) (s := l₀.2.2) l₀.2.1
  have hq_div := portVertsNat_div (v := l₁.1) (s := l₁.2.2) l₁.2.1
  have hr_div := portVertsNat_div (v := l₂.1) (s := l₂.2.2) l₂.2.1
  have hp_nd := localPortVerts_nodup l₀.2.1 l₀.2.2
  have hq_nd := localPortVerts_nodup l₁.2.1 l₁.2.2
  have hr_nd := localPortVerts_nodup l₂.2.1 l₂.2.2
  let auxEmb : TorusV → {u // u ∈ (buildHolyerGraph N clauses).vertices} := fun u =>
    ⟨auxVertMap p.1 r.1 r.2.1 r.2.2 base (torusToNat u), by
      simp only [buildHolyerGraph_def, List.mem_range]
      exact auxVertMap_lt hj hp_lt.1 hr_lt.1 hr_lt.2.1 hr_lt.2.2 (torusToNat_lt u)⟩
  let k9Emb : Fin 9 → {u // u ∈ (buildHolyerGraph N clauses).vertices} := fun i =>
    ⟨k9VertMap p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 base i.1, by
      simp only [buildHolyerGraph_def, List.mem_range]
      exact k9VertMap_lt hj hp_lt.1 hp_lt.2.1 hp_lt.2.2 hq_lt.1 hq_lt.2.1 hq_lt.2.2⟩
  have hk9_inj : Function.Injective k9Emb := fun a b h =>
    k9VertMap_inj hp_lt.1 hp_lt.2.1 hp_lt.2.2 hq_lt.1 hq_lt.2.1 hq_lt.2.2
      (by dsimp [p, portVertsNat_def]; omega) (by dsimp [p, portVertsNat_def]; omega)
      (by dsimp [p, portVertsNat_def]; omega) (by dsimp [q, portVertsNat_def]; omega)
      (by dsimp [q, portVertsNat_def]; omega) (by dsimp [q, portVertsNat_def]; omega)
      (fun x hx y hy he => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          exact hnd_v.1 (by omega))
      (congrArg Subtype.val h)
  -- Step 1: `T_aux` MUST be in `D`-state (since `T_{v₂}` consumes `D(0,3)` of `T_aux`).
  have haux_D : ∀ r' c', isDPortCell r' c' = false → (triD r' c').image auxEmb ∈ P := by
    rcases holyer_aux_state hval hP hj hget with hU | hD
    · exfalso
      have hQ_aux : (triU 0 3).image auxEmb ∈ P := hU 0 3 (by decide)
      let pv2 := torusPortVerts l₂.2.1 ⟨l₂.2.2, hs2⟩
      have hloc2 := localPortVerts_eq_torusPortVerts l₂.2.1 ⟨l₂.2.2, hs2⟩
      have hne2 : pv2.1 ≠ pv2.2.2 := fun h => hr_nd.2.1 (by rw [hloc2]; dsimp [pv2]; rw [h])
      obtain ⟨Q₂, hQ₂P, huQ₂, hwQ₂, t, htQ₂, ht_lt, _, ht_np⟩ :=
        holyer_falsified_consumed hσ_state hv2 hs2 hf2
          (by rw [torusPortTri_eq_verts]; simp [pv2])
          (by rw [torusPortTri_eq_verts]; simp [pv2]) hne2
      have hr0_eq : holyerVarEmb N clauses l₂.1 hv2 pv2.1 = auxEmb (0, 3) := Subtype.ext (by
        simp [holyerVarEmb, auxEmb, auxVertMap_def, r, portVertsNat_def,
          torusToNat_def, hloc2, pv2])
      have hr2_eq : holyerVarEmb N clauses l₂.1 hv2 pv2.2.2 = auxEmb (1, 4) := Subtype.ext (by
        simp [holyerVarEmb, auxEmb, auxVertMap_def, r, portVertsNat_def,
          torusToNat_def, hloc2, pv2])
      have hQne : (triU 0 3).image auxEmb ≠ Q₂ := by
        intro heq
        rw [← heq, Finset.mem_image] at htQ₂
        obtain ⟨u, hu_tri, rfl⟩ := htQ₂
        have hu_cases : u = (0, 3) ∨ u = (1, 3) ∨ u = (1, 4) :=
          (by decide : ∀ x : TorusV, x ∈ triU 0 3 → x = (0, 3) ∨ x = (1, 3) ∨ x = (1, 4)) u hu_tri
        have hloc_lt := localPortVerts_lt l₂.2.1 l₂.2.2
        rcases hu_cases with rfl | rfl | rfl
        · have hmod : (auxEmb (0, 3)).1 % 54 = (localPortVerts l₂.2.1 l₂.2.2).1 := by
            dsimp [auxEmb, auxVertMap_def, r, portVertsNat_def, torusToNat_def]; omega
          rw [hmod] at ht_np; simp [inLocalPort_def] at ht_np
        · dsimp [auxEmb, auxVertMap_def, torusToNat_def, base] at ht_lt; omega
        · have hmod : (auxEmb (1, 4)).1 % 54 = (localPortVerts l₂.2.1 l₂.2.2).2.2 := by
            dsimp [auxEmb, auxVertMap_def, r, portVertsNat_def, torusToNat_def]; omega
          rw [hmod] at ht_np; simp [inLocalPort_def] at ht_np
      have hne_02 : holyerVarEmb N clauses l₂.1 hv2 pv2.1 ≠
          holyerVarEmb N clauses l₂.1 hv2 pv2.2.2 := fun h =>
        hne2 (torusToNat_injective (by
          have := congrArg Subtype.val h; dsimp [holyerVarEmb] at this; omega))
      exact triangle_disjoint_contradiction hP hQ_aux hQ₂P hne_02
        (hr0_eq ▸ Finset.mem_image_of_mem _ (by decide : ((0, 3) : TorusV) ∈ triU 0 3))
        (hr2_eq ▸ Finset.mem_image_of_mem _ (by decide : ((1, 4) : TorusV) ∈ triU 0 3))
        huQ₂ hwQ₂ hQne
    · exact hD
  have hk9_adj_of_np : ∀ a b : Fin 9, (k9MinusPorts true true true).Adj a b →
      (buildHolyerGraph N clauses).induced.Adj (k9Emb a) (k9Emb b) := by
    intro a b hab
    have hne_ab : (k9Emb a).1 ≠ (k9Emb b).1 := fun h => hab.ne (hk9_inj (Subtype.ext h))
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    refine ⟨hne_ab, ?_⟩
    simp only [buildHolyerGraph_def, List.mem_append, List.mem_flatMap, List.mem_range]
    rcases Nat.lt_or_gt_of_ne (fun h => hab.ne (Fin.ext h)) with hlt | hgt
    · left; right; refine ⟨j, hj, ?_⟩
      rw [hget]; simp only [clauseGadgetEdges_def, List.mem_append, List.mem_map]
      right
      exact ⟨(a.1, b.1), (mem_k9NonPortEdgePairs_iff a.1 b.1).mpr ⟨a.2, b.2, hlt, hab⟩, rfl⟩
    · right; right; refine ⟨j, hj, ?_⟩
      rw [hget]; simp only [clauseGadgetEdges_def, List.mem_append, List.mem_map]
      right
      exact ⟨(b.1, a.1), (mem_k9NonPortEdgePairs_iff b.1 a.1).mpr ⟨b.2, a.2, hgt, hab.symm⟩, rfl⟩
  obtain ⟨Q₃, hQ₃P, h0Q₃, h3Q₃⟩ := hP.covers_edges _ _ (hk9_adj_of_np 0 3 (by decide))
  obtain ⟨Q₄, hQ₄P, h0Q₄, h4Q₄⟩ := hP.covers_edges _ _ (hk9_adj_of_np 0 4 (by decide))
  -- Helper: any `Q ∈ P` containing `k9Emb 0` and `k9Emb x` (`x ∈ {3, 4}`) cannot contain a 3rd
  -- vertex `k9Emb y` with `y ≠ 8`, because all ports `t₀, t₁, t₂` are consumed!
  have h8_in : ∀ (x : Fin 9) (Q : Finset _), (x = 3 ∨ x = 4) → Q ∈ P →
      k9Emb 0 ∈ Q → k9Emb x ∈ Q → k9Emb 8 ∈ Q := by
    intro x Q hx hQP h0Q hxQ
    have hne0x : k9Emb 0 ≠ k9Emb x := fun h => by
      have := hk9_inj h; rcases hx with rfl | rfl <;> exact absurd this (by decide)
    have hlt_c : ({k9Emb 0, k9Emb x} : Finset _).card < Q.card := by
      rw [Finset.card_pair hne0x, (hP.isNClique Q hQP).2]; omega
    obtain ⟨z, hzQ, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_c
    have hz0 : z ≠ k9Emb 0 := fun h => hz_not (by simp [h])
    have hzx : z ≠ k9Emb x := fun h => hz_not (by simp [h])
    obtain ⟨y, rfl⟩ := holyer_k9_common_nbr hval hj hget hv0 hs0 hv1 hs1 hv2 hnd_v k9Emb
      (fun _ => rfl) hx ((hP.isNClique Q hQP).1 hxQ hzQ hzx.symm)
      ((hP.isNClique Q hQP).1 h0Q hzQ hz0.symm)
    have hQeq3 : Q = {k9Emb 0, k9Emb x, k9Emb y} := by
      have hsub : ({k9Emb 0, k9Emb x, k9Emb y} : Finset _) ⊆ Q := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hc3 : ({k9Emb 0, k9Emb x, k9Emb y} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hzx.symm]
        simp [hne0x, hz0.symm]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc3, (hP.isNClique Q hQP).2])).symm
    -- Helper for ruling out `y` when `{a, b}` is a consumed port edge of `l₀` or `l₁`
    have hport_kill : ∀ {l : ℕ × Bool × ℕ} (hvl : l.1 < N) (hsl : l.2.2 < 3)
        (hfl : σ l.1 ≠ l.2.1) {a b : Fin 9} (hab : a ≠ b)
        (haQ : k9Emb a ∈ Q) (hbQ : k9Emb b ∈ Q)
        (u w : TorusV) (hu : u ∈ torusPortTri l.2.1 ⟨l.2.2, hsl⟩)
        (hw : w ∈ torusPortTri l.2.1 ⟨l.2.2, hsl⟩) (huw : u ≠ w)
        (hae : holyerVarEmb N clauses l.1 hvl u = k9Emb a)
        (hbe : holyerVarEmb N clauses l.1 hvl w = k9Emb b)
        (hall_bad : ∀ v ∈ ({k9Emb 0, k9Emb x, k9Emb y} : Finset _),
          v.1 / 54 = l.1 → inLocalPort l.2.1 l.2.2 (v.1 % 54) = true),
        False := by
      intro l hvl hsl hfl a b hab haQ hbQ u w hu hw huw hae hbe hall_bad
      obtain ⟨Q₂, hQ₂P, hu2, hw2, t, htQ₂, _, ht_div, ht_np⟩ :=
        holyer_falsified_consumed hσ_state hvl hsl hfl hu hw huw
      rw [hae] at hu2; rw [hbe] at hw2
      have hQne : Q ≠ Q₂ := by
        intro h; rw [← h, hQeq3] at htQ₂
        have := hall_bad t htQ₂ ht_div
        rw [ht_np] at this; cases this
      exact triangle_disjoint_contradiction hP hQP hQ₂P (fun h => hab (hk9_inj h))
        haQ hbQ hu2 hw2 hQne
    have hloc0_lt := localPortVerts_lt l₀.2.1 l₀.2.2
    have hloc1_lt := localPortVerts_lt l₁.2.1 l₁.2.2
    have hloc0 := localPortVerts_eq_torusPortVerts l₀.2.1 ⟨l₀.2.2, hs0⟩
    have hloc1 := localPortVerts_eq_torusPortVerts l₁.2.1 ⟨l₁.2.2, hs1⟩
    let pv0 := torusPortVerts l₀.2.1 ⟨l₀.2.2, hs0⟩
    let pv1 := torusPortVerts l₁.2.1 ⟨l₁.2.2, hs1⟩
    have hk9_0 : (k9Emb 0).1 = p.1 := rfl
    have hk9_1 : (k9Emb 1).1 = p.2.1 := rfl
    have hk9_2 : (k9Emb 2).1 = p.2.2 := rfl
    have hk9_3 : (k9Emb 3).1 = q.1 := rfl
    have hk9_4 : (k9Emb 4).1 = q.2.1 := rfl
    have hk9_5 : (k9Emb 5).1 = q.2.2 := rfl
    have hk9_6 : (k9Emb 6).1 = base + 54 := rfl
    have hk9_7 : (k9Emb 7).1 = base + 55 := rfl
    have hy8 : y = 8 := by
      fin_cases y
      · exact absurd rfl hz0
      · exfalso
        exact hport_kill hv0 hs0 hf0 (by decide : (0 : Fin 9) ≠ 1) h0Q hzQ pv0.1 pv0.2.1
          (by rw [torusPortTri_eq_verts]; simp [pv0])
          (by rw [torusPortTri_eq_verts]; simp [pv0])
          (fun h => hp_nd.1 (by rw [hloc0]; dsimp [pv0]; rw [h]))
          (Subtype.ext (by simp [holyerVarEmb, hk9_0, p, portVertsNat_def, hloc0, pv0]))
          (Subtype.ext (by simp [holyerVarEmb, hk9_1, p, portVertsNat_def, hloc0, pv0]))
          (fun v hv hdiv => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            · have : (k9Emb 0).1 % 54 = (localPortVerts l₀.2.1 l₀.2.2).1 := by
                rw [hk9_0]; dsimp [p, portVertsNat_def]; omega
              rw [this]; simp [inLocalPort_def]
            · exfalso; rcases hx with rfl | rfl
              · rw [hk9_3] at hdiv; dsimp [q] at hdiv; exact hnd_v.1 (by omega)
              · rw [hk9_4] at hdiv; dsimp [q] at hdiv; exact hnd_v.1 (by omega)
            · have : (k9Emb 1).1 % 54 = (localPortVerts l₀.2.1 l₀.2.2).2.1 := by
                rw [hk9_1]; dsimp [p, portVertsNat_def]; omega
              change inLocalPort l₀.2.1 l₀.2.2 ((k9Emb 1).1 % 54) = true
              rw [this]; simp [inLocalPort_def])
      · exfalso
        exact hport_kill hv0 hs0 hf0 (by decide : (0 : Fin 9) ≠ 2) h0Q hzQ pv0.1 pv0.2.2
          (by rw [torusPortTri_eq_verts]; simp [pv0])
          (by rw [torusPortTri_eq_verts]; simp [pv0])
          (fun h => hp_nd.2.1 (by rw [hloc0]; dsimp [pv0]; rw [h]))
          (Subtype.ext (by simp [holyerVarEmb, hk9_0, p, portVertsNat_def, hloc0, pv0]))
          (Subtype.ext (by simp [holyerVarEmb, hk9_2, p, portVertsNat_def, hloc0, pv0]))
          (fun v hv hdiv => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            · have : (k9Emb 0).1 % 54 = (localPortVerts l₀.2.1 l₀.2.2).1 := by
                rw [hk9_0]; dsimp [p, portVertsNat_def]; omega
              rw [this]; simp [inLocalPort_def]
            · exfalso; rcases hx with rfl | rfl
              · rw [hk9_3] at hdiv; dsimp [q] at hdiv; exact hnd_v.1 (by omega)
              · rw [hk9_4] at hdiv; dsimp [q] at hdiv; exact hnd_v.1 (by omega)
            · have : (k9Emb 2).1 % 54 = (localPortVerts l₀.2.1 l₀.2.2).2.2 := by
                rw [hk9_2]; dsimp [p, portVertsNat_def]; omega
              change inLocalPort l₀.2.1 l₀.2.2 ((k9Emb 2).1 % 54) = true
              rw [this]; simp [inLocalPort_def])
      · exfalso
        rcases hx with rfl | rfl
        · exact absurd rfl hzx
        · exact hport_kill hv1 hs1 hf1 (by decide : (3 : Fin 9) ≠ 4) hzQ hxQ pv1.1 pv1.2.1
            (by rw [torusPortTri_eq_verts]; simp [pv1])
            (by rw [torusPortTri_eq_verts]; simp [pv1])
            (fun h => hq_nd.1 (by rw [hloc1]; dsimp [pv1]; rw [h]))
            (Subtype.ext (by simp [holyerVarEmb, hk9_3, q, portVertsNat_def, hloc1, pv1]))
            (Subtype.ext (by simp [holyerVarEmb, hk9_4, q, portVertsNat_def, hloc1, pv1]))
            (fun v hv hdiv => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl
              · exfalso; rw [hk9_0] at hdiv; dsimp [p] at hdiv; exact hnd_v.1 (by omega)
              · have : (k9Emb 4).1 % 54 = (localPortVerts l₁.2.1 l₁.2.2).2.1 := by
                  rw [hk9_4]; dsimp [q, portVertsNat_def]; omega
                rw [this]; simp [inLocalPort_def]
              · have : (k9Emb 3).1 % 54 = (localPortVerts l₁.2.1 l₁.2.2).1 := by
                  rw [hk9_3]; dsimp [q, portVertsNat_def]; omega
                change inLocalPort l₁.2.1 l₁.2.2 ((k9Emb 3).1 % 54) = true
                rw [this]; simp [inLocalPort_def])
      · exfalso
        rcases hx with rfl | rfl
        · exact hport_kill hv1 hs1 hf1 (by decide : (3 : Fin 9) ≠ 4) hxQ hzQ pv1.1 pv1.2.1
            (by rw [torusPortTri_eq_verts]; simp [pv1])
            (by rw [torusPortTri_eq_verts]; simp [pv1])
            (fun h => hq_nd.1 (by rw [hloc1]; dsimp [pv1]; rw [h]))
            (Subtype.ext (by simp [holyerVarEmb, hk9_3, q, portVertsNat_def, hloc1, pv1]))
            (Subtype.ext (by simp [holyerVarEmb, hk9_4, q, portVertsNat_def, hloc1, pv1]))
            (fun v hv hdiv => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl
              · exfalso; rw [hk9_0] at hdiv; dsimp [p] at hdiv; exact hnd_v.1 (by omega)
              · have : (k9Emb 3).1 % 54 = (localPortVerts l₁.2.1 l₁.2.2).1 := by
                  rw [hk9_3]; dsimp [q, portVertsNat_def]; omega
                rw [this]; simp [inLocalPort_def]
              · have : (k9Emb 4).1 % 54 = (localPortVerts l₁.2.1 l₁.2.2).2.1 := by
                  rw [hk9_4]; dsimp [q, portVertsNat_def]; omega
                change inLocalPort l₁.2.1 l₁.2.2 ((k9Emb 4).1 % 54) = true
                rw [this]; simp [inLocalPort_def])
        · exact absurd rfl hzx
      · exfalso
        rcases hx with rfl | rfl
        · exact hport_kill hv1 hs1 hf1 (by decide : (3 : Fin 9) ≠ 5) hxQ hzQ pv1.1 pv1.2.2
            (by rw [torusPortTri_eq_verts]; simp [pv1])
            (by rw [torusPortTri_eq_verts]; simp [pv1])
            (fun h => hq_nd.2.1 (by rw [hloc1]; dsimp [pv1]; rw [h]))
            (Subtype.ext (by simp [holyerVarEmb, hk9_3, q, portVertsNat_def, hloc1, pv1]))
            (Subtype.ext (by simp [holyerVarEmb, hk9_5, q, portVertsNat_def, hloc1, pv1]))
            (fun v hv hdiv => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl
              · exfalso; rw [hk9_0] at hdiv; dsimp [p] at hdiv; exact hnd_v.1 (by omega)
              · have : (k9Emb 3).1 % 54 = (localPortVerts l₁.2.1 l₁.2.2).1 := by
                  rw [hk9_3]; dsimp [q, portVertsNat_def]; omega
                rw [this]; simp [inLocalPort_def]
              · have : (k9Emb 5).1 % 54 = (localPortVerts l₁.2.1 l₁.2.2).2.2 := by
                  rw [hk9_5]; dsimp [q, portVertsNat_def]; omega
                change inLocalPort l₁.2.1 l₁.2.2 ((k9Emb 5).1 % 54) = true
                rw [this]; simp [inLocalPort_def])
        · exact hport_kill hv1 hs1 hf1 (by decide : (4 : Fin 9) ≠ 5) hxQ hzQ pv1.2.1 pv1.2.2
            (by rw [torusPortTri_eq_verts]; simp [pv1])
            (by rw [torusPortTri_eq_verts]; simp [pv1])
            (fun h => hq_nd.2.2 (by rw [hloc1]; dsimp [pv1]; rw [h]))
            (Subtype.ext (by simp [holyerVarEmb, hk9_4, q, portVertsNat_def, hloc1, pv1]))
            (Subtype.ext (by simp [holyerVarEmb, hk9_5, q, portVertsNat_def, hloc1, pv1]))
            (fun v hv hdiv => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl
              · exfalso; rw [hk9_0] at hdiv; dsimp [p] at hdiv; exact hnd_v.1 (by omega)
              · have : (k9Emb 4).1 % 54 = (localPortVerts l₁.2.1 l₁.2.2).2.1 := by
                  rw [hk9_4]; dsimp [q, portVertsNat_def]; omega
                rw [this]; simp [inLocalPort_def]
              · have : (k9Emb 5).1 % 54 = (localPortVerts l₁.2.1 l₁.2.2).2.2 := by
                  rw [hk9_5]; dsimp [q, portVertsNat_def]; omega
                change inLocalPort l₁.2.1 l₁.2.2 ((k9Emb 5).1 % 54) = true
                rw [this]; simp [inLocalPort_def])
      · exfalso
        have hQ₂P : (triD 0 5).image auxEmb ∈ P := haux_D 0 5 (by decide)
        have h0e : auxEmb (0, 0) = k9Emb 0 :=
          Subtype.ext (by simp [auxEmb, auxVertMap_def, k9Emb, k9VertMap_def, torusToNat_def])
        have h6e : auxEmb (1, 0) = k9Emb 6 :=
          Subtype.ext (by simp [auxEmb, auxVertMap_def, k9Emb, k9VertMap_def, torusToNat_def])
        have hQne : Q ≠ (triD 0 5).image auxEmb := by
          intro heq
          have h5_in : auxEmb (0, 5) ∈ Q := by
            rw [heq]; exact Finset.mem_image_of_mem _ (by decide : ((0, 5) : TorusV) ∈ triD 0 5)
          rw [hQeq3] at h5_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at h5_in
          have hval5 : (auxEmb (0, 5)).1 = base + 5 := by
            simp [auxEmb, auxVertMap_def, torusToNat_def]
          rcases h5_in with h | h | h
          · have h' := congrArg Subtype.val h; rw [hval5, hk9_0] at h'
            dsimp [p, base] at h'; omega
          · have h' := congrArg Subtype.val h; rw [hval5] at h'
            rcases hx with rfl | rfl
            · rw [hk9_3] at h'; dsimp [q, base] at h'; omega
            · rw [hk9_4] at h'; dsimp [q, base] at h'; omega
          · have h' := congrArg Subtype.val h; rw [hval5] at h'
            change base + 5 = (k9Emb 6).1 at h'; rw [hk9_6] at h'; omega
        exact triangle_disjoint_contradiction hP hQP hQ₂P hz0.symm h0Q hzQ
          (h0e ▸ Finset.mem_image_of_mem _ (by decide : ((0, 0) : TorusV) ∈ triD 0 5))
          (h6e ▸ Finset.mem_image_of_mem _ (by decide : ((1, 0) : TorusV) ∈ triD 0 5)) hQne
      · exfalso
        have hQ₂P : (triD 0 0).image auxEmb ∈ P := haux_D 0 0 (by decide)
        have h0e : auxEmb (0, 0) = k9Emb 0 :=
          Subtype.ext (by simp [auxEmb, auxVertMap_def, k9Emb, k9VertMap_def, torusToNat_def])
        have h7e : auxEmb (1, 1) = k9Emb 7 :=
          Subtype.ext (by simp [auxEmb, auxVertMap_def, k9Emb, k9VertMap_def, torusToNat_def])
        have hQne : Q ≠ (triD 0 0).image auxEmb := by
          intro heq
          have h1_in : auxEmb (0, 1) ∈ Q := by
            rw [heq]; exact Finset.mem_image_of_mem _ (by decide : ((0, 1) : TorusV) ∈ triD 0 0)
          rw [hQeq3] at h1_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1_in
          have hval1 : (auxEmb (0, 1)).1 = base + 1 := by
            simp [auxEmb, auxVertMap_def, torusToNat_def]
          rcases h1_in with h | h | h
          · have h' := congrArg Subtype.val h; rw [hval1, hk9_0] at h'
            dsimp [p, base] at h'; omega
          · have h' := congrArg Subtype.val h; rw [hval1] at h'
            rcases hx with rfl | rfl
            · rw [hk9_3] at h'; dsimp [q, base] at h'; omega
            · rw [hk9_4] at h'; dsimp [q, base] at h'; omega
          · have h' := congrArg Subtype.val h; rw [hval1] at h'
            change base + 1 = (k9Emb 7).1 at h'; rw [hk9_7] at h'; omega
        exact triangle_disjoint_contradiction hP hQP hQ₂P hz0.symm h0Q hzQ
          (h0e ▸ Finset.mem_image_of_mem _ (by decide : ((0, 0) : TorusV) ∈ triD 0 0))
          (h7e ▸ Finset.mem_image_of_mem _ (by decide : ((1, 1) : TorusV) ∈ triD 0 0)) hQne
      · rfl
    rw [← hy8]; exact hzQ
  have h8Q₃ : k9Emb 8 ∈ Q₃ := h8_in 3 Q₃ (Or.inl rfl) hQ₃P h0Q₃ h3Q₃
  have h8Q₄ : k9Emb 8 ∈ Q₄ := h8_in 4 Q₄ (Or.inr rfl) hQ₄P h0Q₄ h4Q₄
  have hne08 : k9Emb 0 ≠ k9Emb 8 := fun h => absurd (hk9_inj h) (by decide)
  have hQ34 : Q₃ = Q₄ := by
    by_contra hne
    exact triangle_disjoint_contradiction hP hQ₃P hQ₄P hne08 h0Q₃ h8Q₃ h0Q₄ h8Q₄ hne
  subst hQ34
  have h4sub : ({k9Emb 0, k9Emb 3, k9Emb 4, k9Emb 8} : Finset _) ⊆ Q₃ := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have h4c : ({k9Emb 0, k9Emb 3, k9Emb 4, k9Emb 8} : Finset _).card = 4 := by
    have hinj : ∀ a b : Fin 9, a ≠ b → k9Emb a ≠ k9Emb b := fun a b h he => h (hk9_inj he)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair (hinj 4 8 (by decide))]
    · simp [hinj 3 4 (by decide), hinj 3 8 (by decide)]
    · simp [hinj 0 3 (by decide), hinj 0 4 (by decide), hinj 0 8 (by decide)]
  have hle4 := Finset.card_le_card h4sub
  rw [h4c, (hP.isNClique Q₃ hQ₃P).2] at hle4
  omega

/-- **Soundness (`→`)**: If `buildHolyerGraph N clauses` admits a `K_3`-edge partition, then
the annotated formula is satisfiable. -/
theorem holyer_sound {N : ℕ} {clauses : List (List (ℕ × Bool × ℕ))}
    (hval : IsValidAnnotated N clauses)
    (hpart : buildHolyerGraph N clauses ∈ TriangleEdgePartition) :
    ∃ σ : ℕ → Bool, ∀ c ∈ clauses, ∃ l ∈ c, σ l.1 = l.2.1 := by
  classical
  obtain ⟨P, hP⟩ := hpart
  let σ : ℕ → Bool := fun v =>
    if hv : v < N then
      decide (∀ r c, isUPortCell r c = false →
        (triU r c).image (holyerVarEmb N clauses v hv) ∈ P)
    else false
  have hσ_state : ∀ v (hv : v < N),
      if σ v then (∀ r c, isUPortCell r c = false →
          (triU r c).image (holyerVarEmb N clauses v hv) ∈ P)
      else (∀ r c, isDPortCell r c = false →
          (triD r c).image (holyerVarEmb N clauses v hv) ∈ P) := by
    intro v hv
    dsimp [σ]
    simp only [hv, ↓reduceDIte]
    split_ifs with hcond
    · exact of_decide_eq_true hcond
    · exact (holyer_varTorus_state hval hP v hv).resolve_left
        (of_decide_eq_false (Bool.eq_false_iff.mpr hcond))
  refine ⟨σ, ?_⟩
  intro c hc
  obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
  have hget : clauses.getD j [] = c := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hcj]
  cases hc_eq : c with
  | nil => have := (hval.1 c hc).1; rw [hc_eq] at this; simp at this
  | cons l₀ t₁ =>
    cases t₁ with
    | nil =>
      exact holyer_sound_clause1 hval hP hσ_state hj (hget.trans hc_eq) (hc_eq ▸ hc)
    | cons l₁ t₂ =>
      cases t₂ with
      | nil =>
        exact holyer_sound_clause2 hval hP hσ_state hj (hget.trans hc_eq) (hc_eq ▸ hc)
      | cons l₂ t₃ =>
        cases t₃ with
        | nil =>
          exact holyer_sound_clause3 hval hP hσ_state hj (hget.trans hc_eq) (hc_eq ▸ hc)
        | cons _ _ =>
          have := (hval.1 c hc).2; rw [hc_eq] at this; simp at this; omega

end Papers.arxiv_2404_10023
