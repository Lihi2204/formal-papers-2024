/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camino Balbuena, Peter Dankelmann, "On the
   Edge-Connectivity of the Square of a Graph", arXiv:2408.09020,
   https://arxiv.org/abs/2408.09020. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09020.CliqueSeq
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

/-!
# Section 4: Lower Bounds on `λ(G²)` in Terms of `κ(G)` (`arXiv:2408.09020`)

Formalization of the lower-bound results in Section 4 of Camino Balbuena and Peter Dankelmann,
*"On the Edge-Connectivity of the Square of a Graph"* (`arXiv:2408.09020`,
`main.tex` L337–434, L629–640):

1. **Vertex-connectivity and minimum-degree bound (`theo_kappa_delta`)**: for every finite
   connected graph `G`, either `(G.graphPower 2).IsMaximallyEdgeConnected` or
   `G.vertexConnectivity * (G.minDegree + 1 : ℕ∞) ≤ (G.graphPower 2).edgeConnectivity`
   (generalizing `\label{theo:kappa-delta}` at `main.tex` L350–354 by removing the unneeded
   hypothesis `2 ≤ G.minDegree`, consistent with `main.tex` L639–640).
2. **Pure vertex-connectivity bound (`coro_bound_in_terms_of_kappa`)**: if `G` is finite and
   `κ`-vertex-connected with `2 ≤ κ`, then either `(G.graphPower 2).IsMaximallyEdgeConnected` or
   `(κ * (κ + 1) : ℕ∞) ≤ (G.graphPower 2).edgeConnectivity`.
3. **Non-complete square lower bound (`coro_not_complete_square_edgeConnectivity_ge`)**: if `G` is
   finite, connected, and not complete (`G ≠ ⊤`), then
   `((G.minDegree + 1 : ℕ) : ℕ∞) ≤ (G.graphPower 2).edgeConnectivity`.

## Source correspondence

`main.tex` (`arXiv:2408.09020`):
* `\label{theo:kappa-delta}` (`main.tex` L350–412): `theo_kappa_delta`.
* `\label{coro:bound-in-terms-of-kappa}` (`main.tex` L422–433): `coro_bound_in_terms_of_kappa`.
* Non-complete square bound (`main.tex` L629–640):
  `coro_not_complete_square_edgeConnectivity_ge`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2408_09020

/-! ### 1. Induced Paths and Vertex-Connectivity Bound (`theo:kappa-delta`) -/

section TheoKappaDelta

private lemma isChordless_of_length_eq_dist {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v) : p.IsChordless := by
  rw [SimpleGraph.Walk.isChordless_iff_forall_mem_edges]
  intro x y hx hy hadj
  obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨j, rfl, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hy
  have hstep : ∀ a b : ℕ, a ≤ b → a ≤ p.length → b ≤ p.length →
      G.Adj (p.getVert a) (p.getVert b) → a + 1 = b := by
    intro a b hab ha hb hadj_ab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact (hadj_ab.ne rfl).elim
    · by_contra hne
      let q : G.Walk u v := (p.take a).append (SimpleGraph.Walk.cons hadj_ab (p.drop b))
      have hqlen : q.length < p.length := by
        simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
        omega
      have hdist : G.dist u v ≤ q.length := SimpleGraph.dist_le q
      omega
  rcases le_total i j with hij | hji
  · obtain rfl := hstep i j hij hi hj hadj
    exact p.mk_mem_edges_iff_exists.mpr ⟨i, by omega, rfl⟩
  · obtain rfl := hstep j i hji hj hi hadj.symm
    rw [Sym2.eq_swap]
    exact p.mk_mem_edges_iff_exists.mpr ⟨j, by omega, rfl⟩

private lemma exists_chordless_path_sub_support {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.IsChordless ∧ ∀ x ∈ q.support, x ∈ p.support := by
  let S : Set V := {x | x ∈ p.support}
  have hpS : ∀ x ∈ p.support, x ∈ S := fun _ hx ↦ hx
  let p' : (G.induce S).Walk ⟨u, hpS u p.start_mem_support⟩ ⟨v, hpS v p.end_mem_support⟩ :=
    p.induce S hpS
  obtain ⟨q', hq'dist⟩ := p'.reachable.exists_walk_length_eq_dist
  have hq'path : q'.IsPath := q'.isPath_of_length_eq_dist hq'dist
  have hq'chord : q'.IsChordless := isChordless_of_length_eq_dist q' hq'dist
  let f : G.induce S ↪g G := SimpleGraph.Embedding.induce S
  let q : G.Walk u v := q'.map f.toHom
  refine ⟨q, (SimpleGraph.Walk.isPath_map_iff_of_injective f.injective).mpr hq'path,
    ?_, fun x hx ↦ ?_⟩
  · change (q'.map f.toHom).IsChordless
    rw [SimpleGraph.Walk.isChordless_iff_forall_mem_edges]
    intro x y hx hy hadj
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    rw [SimpleGraph.Walk.edges_map, List.mem_map]
    exact ⟨s(a, b), hq'chord.mem_edges ha hb (f.map_adj_iff.mp hadj), rfl⟩
  · change x ∈ (q'.map f.toHom).support at hx
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2

private lemma exists_last_boundary_index {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (V₁ : Finset V) (hu : u ∈ V₁) (hv : v ∉ V₁) :
    ∃ i : ℕ, i < p.length ∧ p.getVert i ∈ V₁ ∧ p.getVert (i + 1) ∉ V₁ ∧
      ∀ k : ℕ, i + 1 ≤ k → k ≤ p.length → p.getVert k ∉ V₁ := by
  classical
  let s : Finset ℕ := (Finset.range (p.length + 1)).filter fun j ↦ p.getVert j ∈ V₁
  have h0 : 0 ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simpa using hu⟩
  have hne : s.Nonempty := ⟨0, h0⟩
  let i := s.max' hne
  have hi_mem : i ∈ s := Finset.max'_mem s hne
  rw [Finset.mem_filter, Finset.mem_range] at hi_mem
  have hi_le : i ≤ p.length := Nat.lt_succ_iff.mp hi_mem.1
  have hi_ne : i ≠ p.length := fun heq ↦ by
    have hV : p.getVert p.length ∈ V₁ := heq ▸ hi_mem.2
    rw [p.getVert_length] at hV
    exact hv hV
  have hi_lt : i < p.length := lt_of_le_of_ne hi_le hi_ne
  have hge : ∀ k : ℕ, i + 1 ≤ k → k ≤ p.length → p.getVert k ∉ V₁ := by
    intro k hk1 hk2 hmem
    have hks : k ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk2), hmem⟩
    have hle : k ≤ i := Finset.le_max' s k hks
    omega
  exact ⟨i, hi_lt, hi_mem.2, hge (i + 1) le_rfl hi_lt, hge⟩

private lemma exists_first_not_adj_after {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (k : ℕ) (hk : k < p.length) (x : V) (hxv : ¬ G.Adj x v) :
    ∃ m : ℕ, k < m ∧ m ≤ p.length ∧ ¬ G.Adj x (p.getVert m) ∧
      ∀ r : ℕ, k < r → r < m → G.Adj x (p.getVert r) := by
  classical
  let s : Finset ℕ := (Finset.range (p.length + 1)).filter
    fun m ↦ k < m ∧ ¬ G.Adj x (p.getVert m)
  have hlen_mem : p.length ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le le_rfl),
      hk, by simpa [p.getVert_length] using hxv⟩
  have hne : s.Nonempty := ⟨p.length, hlen_mem⟩
  let m := s.min' hne
  have hm_mem : m ∈ s := Finset.min'_mem s hne
  rw [Finset.mem_filter, Finset.mem_range] at hm_mem
  refine ⟨m, hm_mem.2.1, Nat.lt_succ_iff.mp hm_mem.1, hm_mem.2.2, fun r hr1 hr2 ↦ ?_⟩
  by_contra hnot
  have hrs : r ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hr2.le.trans (Nat.lt_succ_iff.mp hm_mem.1))),
      hr1, hnot⟩
  exact Nat.not_le_of_lt hr2 (Finset.min'_le s r hrs)

private lemma chordless_not_adj_succ_succ {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hchord : p.IsChordless) {i : ℕ} (hi : i + 2 ≤ p.length) :
    ¬ G.Adj (p.getVert i) (p.getVert (i + 2)) := by
  intro hadj
  have hmem := hchord.mem_edges (p.getVert_mem_support i) (p.getVert_mem_support (i + 2)) hadj
  obtain ⟨k, hk, heq⟩ := p.mk_mem_edges_iff_exists.mp hmem
  have hinj := hp.getVert_injOn
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hki : k = i := hinj (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) h1
    have hki2 : k + 1 = i + 2 := hinj (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) h2
    omega
  · have hki : k = i + 2 := hinj (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) h1
    have hki2 : k + 1 = i := hinj (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) h2
    omega

/-- **Vertex-connectivity and minimum-degree bound**
(`main.tex` L350–412): for every finite connected graph `G`, either `G²` is maximally edge-connected
or `λ(G²) ≥ κ(G) * (δ(G) + 1)`. This generalizes `main.tex` L350–354 by holding without
requiring `2 ≤ G.minDegree` (consistent with `main.tex` L639–640, which applies this bound under
`κ(G) ≥ 1`). -/
theorem theo_kappa_delta {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel (G.graphPower 2).Adj]
    (hconn : G.Connected) :
    (G.graphPower 2).IsMaximallyEdgeConnected ∨
      G.vertexConnectivity * (G.minDegree + 1 : ℕ∞) ≤ (G.graphPower 2).edgeConnectivity := by
  classical
  by_cases hmax : (G.graphPower 2).IsMaximallyEdgeConnected
  · exact Or.inl hmax
  refine Or.inr ?_
  let H := G.graphPower 2
  obtain ⟨V₁, S, _, _, _, hSeq, _, _, hScard, _, _,
    ⟨v₁, hv₁, hint₁⟩, ⟨v₂, hv₂, hint₂⟩⟩ := exists_square_minCut_decomp hconn hmax
  have hv₁₂ : v₁ ≠ v₂ := fun heq ↦ Finset.mem_compl.mp hv₂ (heq ▸ hv₁)
  have hnot_Hadj_v₁ : ∀ w ∉ V₁, ¬ H.Adj v₁ w := by
    intro w hw hadj
    have he : s(v₁, w) ∈ S := by
      rw [hSeq, SimpleGraph.sym2_mem_edgeBoundaryFinset_iff]
      exact ⟨hadj, Or.inl ⟨hv₁, hw⟩⟩
    exact hint₁ s(v₁, w) he (Sym2.mem_mk_left v₁ w)
  have hnot_Hadj_v₂ : ∀ w ∈ V₁, ¬ H.Adj w v₂ := by
    intro w hw hadj
    have he : s(w, v₂) ∈ S := by
      rw [hSeq, SimpleGraph.sym2_mem_edgeBoundaryFinset_iff]
      exact ⟨hadj, Or.inl ⟨hw, Finset.mem_compl.mp hv₂⟩⟩
    exact hint₂ s(w, v₂) he (Sym2.mem_mk_right w v₂)
  obtain ⟨κ, hκ⟩ := ENat.ne_top_iff_exists.mp (SimpleGraph.vertexConnectivity_ne_top (G := G))
  have hκ_conn : G.IsVertexConnected κ :=
    (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity κ).mpr hκ.le
  have hκ_lt : κ < Nat.card V := by
    have h1 : (κ : ℕ∞) + 1 ≤ ENat.card V := hκ_conn.add_one_le_card
    rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card] at h1
    exact_mod_cast Nat.lt_of_succ_le (by exact_mod_cast h1)
  obtain ⟨P₀, _, _, hP₀_disj⟩ :=
    (SimpleGraph.isVertexConnected_iff_forall_exists_paths hκ_lt).mp hκ_conn v₁ v₂ hv₁₂
  let P : Fin κ → G.Walk v₁ v₂ := fun i ↦ (exists_chordless_path_sub_support (P₀ i)).choose
  have hP_path : ∀ i, (P i).IsPath :=
    fun i ↦ (exists_chordless_path_sub_support (P₀ i)).choose_spec.1
  have hP_chord : ∀ i, (P i).IsChordless :=
    fun i ↦ (exists_chordless_path_sub_support (P₀ i)).choose_spec.2.1
  have hP_sub : ∀ i x, x ∈ (P i).support → x ∈ (P₀ i).support :=
    fun i ↦ (exists_chordless_path_sub_support (P₀ i)).choose_spec.2.2
  have hP_disj : ∀ ⦃i j : Fin κ⦄, i ≠ j →
      ∀ x ∈ (P i).support, x ∈ (P j).support → x = v₁ ∨ x = v₂ :=
    fun _ _ hij x hxi hxj ↦
      (SimpleGraph.Walk.internallyDisjoint_def.mp (hP₀_disj hij)) x
        (hP_sub _ x hxi) (hP_sub _ x hxj)
  have hcross : ∀ i, ∃ k : ℕ, k < (P i).length ∧ (P i).getVert k ∈ V₁ ∧
      (P i).getVert (k + 1) ∉ V₁ ∧
      ∀ m : ℕ, k + 1 ≤ m → m ≤ (P i).length → (P i).getVert m ∉ V₁ :=
    fun i ↦ exists_last_boundary_index (P i) V₁ hv₁ (Finset.mem_compl.mp hv₂)
  let kIdx : Fin κ → ℕ := fun i ↦ (hcross i).choose
  let a : Fin κ → V := fun i ↦ (P i).getVert (kIdx i)
  let b : Fin κ → V := fun i ↦ (P i).getVert (kIdx i + 1)
  let w : Fin κ → V := fun i ↦ (P i).getVert (kIdx i + 2)
  have hk_lt : ∀ i, kIdx i < (P i).length := fun i ↦ (hcross i).choose_spec.1
  have ha_mem : ∀ i, a i ∈ V₁ := fun i ↦ (hcross i).choose_spec.2.1
  have hb_notMem : ∀ i, b i ∉ V₁ := fun i ↦ (hcross i).choose_spec.2.2.1
  have hsuff_notMem : ∀ i m, kIdx i + 1 ≤ m → m ≤ (P i).length → (P i).getVert m ∉ V₁ :=
    fun i ↦ (hcross i).choose_spec.2.2.2
  have hab_adj : ∀ i, G.Adj (a i) (b i) := fun i ↦ (P i).adj_getVert_succ (hk_lt i)
  have ha_ne_v₁ : ∀ i, a i ≠ v₁ := fun i heq ↦
    hnot_Hadj_v₁ (b i) (hb_notMem i) (le_graphPower_two G (heq ▸ hab_adj i))
  have ha_ne_v₂ : ∀ i, a i ≠ v₂ := fun i heq ↦
    Finset.mem_compl.mp hv₂ (heq ▸ ha_mem i)
  have hb_ne_v₁ : ∀ i, b i ≠ v₁ := fun i heq ↦
    hb_notMem i (heq ▸ hv₁)
  have hb_ne_v₂ : ∀ i, b i ≠ v₂ := fun i heq ↦
    hnot_Hadj_v₂ (a i) (ha_mem i) (le_graphPower_two G (heq ▸ hab_adj i))
  have hk1_lt : ∀ i, kIdx i + 1 < (P i).length := by
    intro i
    refine lt_of_le_of_ne (hk_lt i) fun heq ↦ hb_ne_v₂ i ?_
    dsimp [b]
    rw [heq, (P i).getVert_length]
  have hbw_adj : ∀ i, G.Adj (b i) (w i) := fun i ↦ (P i).adj_getVert_succ (hk1_lt i)
  have hw_notMem : ∀ i, w i ∉ V₁ := fun i ↦
    hsuff_notMem i (kIdx i + 2) (by omega) (hk1_lt i)
  have ha_sup : ∀ i, a i ∈ (P i).support := fun i ↦ (P i).getVert_mem_support _
  have hb_sup : ∀ i, b i ∈ (P i).support := fun i ↦ (P i).getVert_mem_support _
  have hw_sup : ∀ i, w i ∈ (P i).support := fun i ↦ (P i).getVert_mem_support _
  have haw_ne : ∀ i, a i ≠ w i := fun i heq ↦
    hw_notMem i (heq ▸ ha_mem i)
  have haw_not_adj : ∀ i, ¬ G.Adj (a i) (w i) := fun i ↦
    chordless_not_adj_succ_succ (hP_path i) (hP_chord i) (hk1_lt i)
  have hw_ne_v₁ : ∀ i, w i ≠ v₁ := fun i heq ↦ hw_notMem i (heq ▸ hv₁)
  have hw_ne_v₂ : ∀ i, w i ≠ v₂ := fun i heq ↦
    hnot_Hadj_v₂ (a i) (ha_mem i)
      (graphPower_two_adj_iff.mpr ⟨ha_ne_v₂ i, Or.inr ⟨b i, hab_adj i, heq ▸ hbw_adj i⟩⟩)
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    by_contra hne
    rcases hP_disj hne (a i) (ha_sup i) (hij ▸ ha_sup j) with h1 | h2
    · exact ha_ne_v₁ i h1
    · exact ha_ne_v₂ i h2
  have hb_inj : Function.Injective b := fun i j hij ↦ by
    by_contra hne
    rcases hP_disj hne (b i) (hb_sup i) (hij ▸ hb_sup j) with h1 | h2
    · exact hb_ne_v₁ i h1
    · exact hb_ne_v₂ i h2
  let M₁ : Finset V := Finset.univ.image a
  have hM₁_sub : M₁ ⊆ V₁ := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ha_mem i
  have ha_mem_M₁ : ∀ i, a i ∈ M₁ := fun i ↦ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let yIdx : Fin κ → Fin κ → ℕ := fun i j ↦
    if h : G.Adj (a i) (a j) then
      (exists_first_not_adj_after (P j) (kIdx j) (hk_lt j) (a i)
        (fun hadj ↦ hnot_Hadj_v₂ (a i) (ha_mem i) (le_graphPower_two G hadj))).choose
    else 0
  have hy_spec : ∀ i j, G.Adj (a i) (a j) →
      kIdx j < yIdx i j ∧ yIdx i j ≤ (P j).length ∧
      ¬ G.Adj (a i) ((P j).getVert (yIdx i j)) ∧
      ∀ r, kIdx j < r → r < yIdx i j → G.Adj (a i) ((P j).getVert r) := by
    intro i j hij
    simp only [yIdx, hij, ↓reduceDIte]
    exact (exists_first_not_adj_after (P j) (kIdx j) (hk_lt j) (a i)
      (fun hadj ↦ hnot_Hadj_v₂ (a i) (ha_mem i) (le_graphPower_two G hadj))).choose_spec
  let y : Fin κ → Fin κ → V := fun i j ↦ (P j).getVert (yIdx i j)
  have hy_notMem : ∀ i j, G.Adj (a i) (a j) → y i j ∉ V₁ := fun i j hij ↦
    hsuff_notMem j (yIdx i j) (hy_spec i j hij).1 (hy_spec i j hij).2.1
  have hy_not_adj : ∀ i j, G.Adj (a i) (a j) → ¬ G.Adj (a i) (y i j) :=
    fun i j hij ↦ (hy_spec i j hij).2.2.1
  have hy_sup : ∀ i j, G.Adj (a i) (a j) → y i j ∈ (P j).support :=
    fun i j _ ↦ (P j).getVert_mem_support _
  have hy_Hadj : ∀ i j, G.Adj (a i) (a j) → H.Adj (a i) (y i j) := by
    intro i j hij
    have hne : a i ≠ y i j := fun heq ↦ hy_notMem i j hij (heq ▸ ha_mem i)
    refine graphPower_two_adj_iff.mpr ⟨hne, Or.inr ?_⟩
    let m := yIdx i j
    have hm1 : kIdx j < m := (hy_spec i j hij).1
    have hm_le : m ≤ (P j).length := (hy_spec i j hij).2.1
    by_cases hm_eq : m = kIdx j + 1
    · refine ⟨a j, hij, ?_⟩
      change G.Adj (a j) ((P j).getVert m)
      rw [hm_eq]
      exact hab_adj j
    · have hpred_lt : kIdx j < m - 1 := by omega
      have hpred_adj : G.Adj (a i) ((P j).getVert (m - 1)) :=
        (hy_spec i j hij).2.2.2 (m - 1) hpred_lt (by omega)
      have hsucc_adj : G.Adj ((P j).getVert (m - 1)) (y i j) := by
        have h := (P j).adj_getVert_succ (i := m - 1) (by omega)
        rwa [show m - 1 + 1 = m by omega] at h
      exact ⟨(P j).getVert (m - 1), hpred_adj, hsucc_adj⟩
  have hy_ne_v₁ : ∀ i j, G.Adj (a i) (a j) → y i j ≠ v₁ :=
    fun i j hij heq ↦ hy_notMem i j hij (heq ▸ hv₁)
  have hy_ne_v₂ : ∀ i j, G.Adj (a i) (a j) → y i j ≠ v₂ :=
    fun i j hij heq ↦ hnot_Hadj_v₂ (a i) (ha_mem i) (heq ▸ hy_Hadj i j hij)
  let D : Finset (Σ i : Fin κ, V) :=
    (Finset.univ : Finset (Fin κ)).sigma fun i ↦ G.neighborFinset (a i)
  let y' : Fin κ → V → V := fun i x ↦
    if h : ∃ j : Fin κ, a j = x then y i h.choose else v₂
  have hy'_eq : ∀ i {x : V} (h : ∃ j : Fin κ, a j = x), y' i x = y i h.choose := by
    intro i x h
    simp only [y', h, ↓reduceDIte]
  let phi : (Σ i : Fin κ, V) → Sym2 V := fun ⟨i, x⟩ ↦
    if x ∈ V₁ \ M₁ then s(x, b i)
    else if x ∉ V₁ then s(a i, x)
    else s(a i, y' i x)
  have hmem_M₁_ex : ∀ {x : V}, x ∉ V₁ \ M₁ → ¬ (x ∉ V₁) → ∃ j : Fin κ, a j = x := by
    intro x h1 h2
    have hxV₁ : x ∈ V₁ := by by_contra hn; exact h2 hn
    have hxM₁ : x ∈ M₁ := by
      by_contra hn
      exact h1 (Finset.mem_sdiff.mpr ⟨hxV₁, hn⟩)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxM₁
    exact ⟨j, rfl⟩
  have hphi_mem_S : ∀ p ∈ D, phi p ∈ S := by
    rintro ⟨i, x⟩ hp
    rw [Finset.mem_sigma, SimpleGraph.mem_neighborFinset] at hp
    have hadj_ax : G.Adj (a i) x := hp.2
    dsimp [phi]
    by_cases h1 : x ∈ V₁ \ M₁
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      have hxV₁ : x ∈ V₁ := (Finset.mem_sdiff.mp h1).1
      have hne : x ≠ b i := fun heq ↦ hb_notMem i (heq ▸ hxV₁)
      have hH : H.Adj x (b i) := graphPower_two_adj_iff.mpr
        ⟨hne, Or.inr ⟨a i, hadj_ax.symm, hab_adj i⟩⟩
      rw [hSeq, SimpleGraph.sym2_mem_edgeBoundaryFinset_iff]
      exact ⟨hH, Or.inl ⟨hxV₁, hb_notMem i⟩⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      by_cases h2 : x ∉ V₁
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        rw [hSeq, SimpleGraph.sym2_mem_edgeBoundaryFinset_iff]
        exact ⟨le_graphPower_two G hadj_ax, Or.inl ⟨ha_mem i, h2⟩⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        have h3 : ∃ j : Fin κ, a j = x := hmem_M₁_ex h1 h2
        rw [hy'_eq i h3]
        let j := h3.choose
        have hadj_aa : G.Adj (a i) (a j) := h3.choose_spec ▸ hadj_ax
        rw [hSeq, SimpleGraph.sym2_mem_edgeBoundaryFinset_iff]
        exact ⟨hy_Hadj i j hadj_aa, Or.inl ⟨ha_mem i, hy_notMem i j hadj_aa⟩⟩
  have hphi_inj : Set.InjOn phi (D : Set (Σ i : Fin κ, V)) := by
    rintro ⟨i₁, x₁⟩ hp₁ ⟨i₂, x₂⟩ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_sigma, SimpleGraph.mem_neighborFinset] at hp₁ hp₂
    have hadj₁ : G.Adj (a i₁) x₁ := hp₁.2
    have hadj₂ : G.Adj (a i₂) x₂ := hp₂.2
    dsimp [phi] at heq
    by_cases h1₁ : x₁ ∈ V₁ \ M₁ <;> by_cases h1₂ : x₂ ∈ V₁ \ M₁
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1₁ h,
        ite_eq_left_iff.mpr fun h ↦ absurd h1₂ h] at heq
      have hx₁V : x₁ ∈ V₁ := (Finset.mem_sdiff.mp h1₁).1
      rcases Sym2.eq_iff.mp heq with ⟨rfl, hb⟩ | ⟨hxb, _⟩
      · obtain rfl := hb_inj hb
        rfl
      · exact absurd hx₁V (hxb ▸ hb_notMem i₂)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1₁ h,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1₂] at heq
      have hx₁V : x₁ ∈ V₁ := (Finset.mem_sdiff.mp h1₁).1
      have hx₁M : x₁ ∉ M₁ := (Finset.mem_sdiff.mp h1₁).2
      by_cases h2₂ : x₂ ∉ V₁
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2₂ h] at heq
        rcases Sym2.eq_iff.mp heq with ⟨hxa, _⟩ | ⟨hxb, _⟩
        · exact absurd (hxa ▸ ha_mem_M₁ i₂) hx₁M
        · exact absurd hx₁V (hxb ▸ h2₂)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2₂] at heq
        have h3₂ : ∃ j : Fin κ, a j = x₂ := hmem_M₁_ex h1₂ h2₂
        rw [hy'_eq i₂ h3₂] at heq
        rcases Sym2.eq_iff.mp heq with ⟨hxa, _⟩ | ⟨hxb, _⟩
        · exact absurd (hxa ▸ ha_mem_M₁ i₂) hx₁M
        · have haa := h3₂.choose_spec ▸ hadj₂
          exact absurd hx₁V (hxb ▸ hy_notMem i₂ h3₂.choose haa)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1₁,
        ite_eq_left_iff.mpr fun h ↦ absurd h1₂ h] at heq
      have hx₂V : x₂ ∈ V₁ := (Finset.mem_sdiff.mp h1₂).1
      have hx₂M : x₂ ∉ M₁ := (Finset.mem_sdiff.mp h1₂).2
      by_cases h2₁ : x₁ ∉ V₁
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2₁ h] at heq
        rcases Sym2.eq_iff.mp heq with ⟨hax, _⟩ | ⟨_, hxb⟩
        · exact absurd (hax.symm ▸ ha_mem_M₁ i₁) hx₂M
        · exact absurd hx₂V (hxb.symm ▸ h2₁)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2₁] at heq
        have h3₁ : ∃ j : Fin κ, a j = x₁ := hmem_M₁_ex h1₁ h2₁
        rw [hy'_eq i₁ h3₁] at heq
        rcases Sym2.eq_iff.mp heq with ⟨hax, _⟩ | ⟨_, hxb⟩
        · exact absurd (hax.symm ▸ ha_mem_M₁ i₁) hx₂M
        · have haa := h3₁.choose_spec ▸ hadj₁
          exact absurd hx₂V (hxb.symm ▸ hy_notMem i₁ h3₁.choose haa)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1₁,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1₂] at heq
      by_cases h2₁ : x₁ ∉ V₁ <;> by_cases h2₂ : x₂ ∉ V₁
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2₁ h,
          ite_eq_left_iff.mpr fun h ↦ absurd h2₂ h] at heq
        rcases Sym2.eq_iff.mp heq with ⟨ha, rfl⟩ | ⟨hax, _⟩
        · obtain rfl := ha_inj ha
          rfl
        · exact absurd (ha_mem i₁) (hax ▸ h2₂)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2₁ h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2₂] at heq
        have h3₂ : ∃ j : Fin κ, a j = x₂ := hmem_M₁_ex h1₂ h2₂
        rw [hy'_eq i₂ h3₂] at heq
        have haa₂ : G.Adj (a i₂) (a h3₂.choose) := h3₂.choose_spec.symm ▸ hadj₂
        rcases Sym2.eq_iff.mp heq with ⟨ha, hx⟩ | ⟨_, hxa⟩
        · obtain rfl := ha_inj ha
          exact absurd (hx ▸ hadj₁) (hy_not_adj i₁ h3₂.choose haa₂)
        · exact absurd (ha_mem i₂) (hxa ▸ h2₁)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2₁,
          ite_eq_left_iff.mpr fun h ↦ absurd h2₂ h] at heq
        have h3₁ : ∃ j : Fin κ, a j = x₁ := hmem_M₁_ex h1₁ h2₁
        rw [hy'_eq i₁ h3₁] at heq
        have haa₁ : G.Adj (a i₁) (a h3₁.choose) := h3₁.choose_spec.symm ▸ hadj₁
        rcases Sym2.eq_iff.mp heq with ⟨ha, hx⟩ | ⟨hyx, _⟩
        · obtain rfl := ha_inj ha
          exact absurd (hx.symm ▸ hadj₂) (hy_not_adj i₁ h3₁.choose haa₁)
        · exact absurd (ha_mem i₁) (hyx ▸ h2₂)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2₁,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2₂] at heq
        have he₁ : ∃ j : Fin κ, a j = x₁ := hmem_M₁_ex h1₁ h2₁
        have he₂ : ∃ j : Fin κ, a j = x₂ := hmem_M₁_ex h1₂ h2₂
        rw [hy'_eq i₁ he₁, hy'_eq i₂ he₂] at heq
        let m₁ := he₁.choose
        let m₂ := he₂.choose
        have haa₁ : G.Adj (a i₁) (a m₁) := he₁.choose_spec.symm ▸ hadj₁
        have haa₂ : G.Adj (a i₂) (a m₂) := he₂.choose_spec.symm ▸ hadj₂
        rcases Sym2.eq_iff.mp heq with ⟨ha, hy⟩ | ⟨hay, _⟩
        · obtain rfl := ha_inj ha
          have hm12 : m₁ = m₂ := by
            by_contra hne
            rcases hP_disj hne (y i₁ m₁) (hy_sup i₁ m₁ haa₁)
                (hy ▸ hy_sup i₁ m₂ haa₂) with h_v1 | h_v2
            · exact hy_ne_v₁ i₁ m₁ haa₁ h_v1
            · exact hy_ne_v₂ i₁ m₁ haa₁ h_v2
          have hx12 : x₁ = x₂ :=
            he₁.choose_spec.symm.trans ((congrArg a hm12).trans he₂.choose_spec)
          subst hx12
          rfl
        · exact absurd (ha_mem i₁) (hay ▸ hy_notMem i₂ m₂ haa₂)
  let E₁ : Finset (Sym2 V) := D.image phi
  let E₂ : Finset (Sym2 V) := (Finset.univ : Finset (Fin κ)).image fun i ↦ s(a i, w i)
  have hE₁_sub : E₁ ⊆ S := Finset.image_subset_iff.mpr hphi_mem_S
  have hE₂_sub : E₂ ⊆ S := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    have hH : H.Adj (a i) (w i) := graphPower_two_adj_iff.mpr
      ⟨haw_ne i, Or.inr ⟨b i, hab_adj i, hbw_adj i⟩⟩
    rw [hSeq, SimpleGraph.sym2_mem_edgeBoundaryFinset_iff]
    exact ⟨hH, Or.inl ⟨ha_mem i, hw_notMem i⟩⟩
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨⟨i₁, x₁⟩, hp₁, hphi_eq⟩ := Finset.mem_image.mp he₁
    obtain ⟨i₂, _, he₂_eq⟩ := Finset.mem_image.mp he₂
    rw [Finset.mem_sigma, SimpleGraph.mem_neighborFinset] at hp₁
    have hadj₁ : G.Adj (a i₁) x₁ := hp₁.2
    have heq : phi ⟨i₁, x₁⟩ = s(a i₂, w i₂) := hphi_eq.trans he₂_eq.symm
    dsimp [phi] at heq
    by_cases h1 : x₁ ∈ V₁ \ M₁
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h] at heq
      have hx₁V : x₁ ∈ V₁ := (Finset.mem_sdiff.mp h1).1
      have hx₁M : x₁ ∉ M₁ := (Finset.mem_sdiff.mp h1).2
      rcases Sym2.eq_iff.mp heq with ⟨hxa, _⟩ | ⟨hxw, _⟩
      · exact hx₁M (hxa ▸ ha_mem_M₁ i₂)
      · exact hw_notMem i₂ (hxw ▸ hx₁V)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1] at heq
      by_cases h2 : x₁ ∉ V₁
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at heq
        rcases Sym2.eq_iff.mp heq with ⟨ha, hxw⟩ | ⟨haw, _⟩
        · obtain rfl := ha_inj ha
          exact haw_not_adj i₁ (hxw ▸ hadj₁)
        · exact hw_notMem i₂ (haw.symm ▸ ha_mem i₁)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2] at heq
        have h3 : ∃ j : Fin κ, a j = x₁ := hmem_M₁_ex h1 h2
        rw [hy'_eq i₁ h3] at heq
        let m₁ := h3.choose
        have hm₁ : a m₁ = x₁ := h3.choose_spec
        have haa₁ : G.Adj (a i₁) (a m₁) := hm₁.symm ▸ hadj₁
        have hm₁_ne_i₂ : m₁ ≠ i₂ := by
          intro heq_mi
          subst heq_mi
          rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨hay, _⟩
          · obtain rfl := ha_inj ha
            exact hadj₁.ne hm₁
          · exact hw_notMem m₁ (hay ▸ ha_mem i₁)
        rcases Sym2.eq_iff.mp heq with ⟨ha, hyw⟩ | ⟨hay, _⟩
        · obtain rfl := ha_inj ha
          have hdis := hP_disj hm₁_ne_i₂ (y i₁ m₁) (hy_sup i₁ m₁ haa₁) (hyw ▸ hw_sup i₁)
          rcases hdis with hv1 | hv2
          · exact hy_ne_v₁ i₁ m₁ haa₁ hv1
          · exact hy_ne_v₂ i₁ m₁ haa₁ hv2
        · exact hw_notMem i₂ (hay ▸ ha_mem i₁)
  have hE₁_card : κ * G.minDegree ≤ E₁.card := by
    rw [Finset.card_image_of_injOn hphi_inj, Finset.card_sigma]
    calc
      κ * G.minDegree = ∑ _i : Fin κ, G.minDegree := by simp
      _ ≤ ∑ i : Fin κ, (G.neighborFinset (a i)).card := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact G.minDegree_le_degree (a i)
  have hE₂_card : E₂.card = κ := by
    rw [Finset.card_image_of_injective _ fun i₁ i₂ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨haw, _⟩
      · exact ha_inj ha
      · exact absurd (haw ▸ ha_mem i₁) (hw_notMem i₂), Finset.card_fin]
  have hS_ge : κ * (G.minDegree + 1) ≤ S.card := by
    have hu : E₁.card + E₂.card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hE₁_sub hE₂_sub)
    calc
      κ * (G.minDegree + 1) = κ * G.minDegree + κ := by ring
      _ ≤ E₁.card + E₂.card := add_le_add hE₁_card hE₂_card.ge
      _ ≤ S.card := hu
  rw [← hκ, ← hScard]
  exact_mod_cast hS_ge

/-- **Pure vertex-connectivity bound**
(`main.tex` L422–427): if `G` is finite and `κ`-vertex-connected with `2 ≤ κ`, then either `G²` is
maximally edge-connected or `λ(G²) ≥ κ(κ + 1)`. -/
theorem coro_bound_in_terms_of_kappa {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel (G.graphPower 2).Adj]
    {κ : ℕ} (hκ : 2 ≤ κ) (hconn : G.IsVertexConnected κ) :
    (G.graphPower 2).IsMaximallyEdgeConnected ∨
      ((κ * (κ + 1) : ℕ) : ℕ∞) ≤ (G.graphPower 2).edgeConnectivity := by
  classical
  have : Nontrivial V := by
    have hcard := hconn.add_one_le_natCard
    rw [Nat.card_eq_fintype_card] at hcard
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hGconn : G.Connected := hconn.connected (Nat.cast_ne_zero.mpr (by omega))
  have hκ_le : (κ : ℕ∞) ≤ G.vertexConnectivity :=
    (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity κ).mp hconn
  have hdeg_le : (κ : ℕ∞) ≤ G.minDegree :=
    hκ_le.trans (SimpleGraph.vertexConnectivity_le_edgeConnectivity.trans
      SimpleGraph.edgeConnectivity_le_minDegree)
  have hκ_deg : κ ≤ G.minDegree := by exact_mod_cast hdeg_le
  rcases theo_kappa_delta hGconn with hmax | hbound
  · exact Or.inl hmax
  · refine Or.inr ?_
    refine le_trans ?_ hbound
    have hdeg_enat : ((κ + 1 : ℕ) : ℕ∞) ≤ (G.minDegree + 1 : ℕ∞) := by
      exact_mod_cast Nat.add_le_add_right hκ_deg 1
    have hmul : (κ : ℕ∞) * ((κ + 1 : ℕ) : ℕ∞) ≤ G.vertexConnectivity * (G.minDegree + 1 : ℕ∞) :=
      mul_le_mul' hκ_le hdeg_enat
    simpa [Nat.cast_mul] using hmul

/-- **Non-complete square lower bound** (`main.tex` L629–640): if `G` is finite, connected, and
not complete, then `λ(G²) ≥ δ(G) + 1`. -/
theorem coro_not_complete_square_edgeConnectivity_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hconn : G.Connected) (hne : G ≠ ⊤) :
    ((G.minDegree + 1 : ℕ) : ℕ∞) ≤ (G.graphPower 2).edgeConnectivity := by
  classical
  have hex_non : ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hall
    push Not at hall
    exact hne (by ext x y; exact ⟨fun h ↦ h.ne, fun hxy ↦ hall x y hxy⟩)
  obtain ⟨x₀, y₀, hx₀y₀, hnx₀y₀⟩ := hex_non
  have : Nontrivial V := ⟨⟨x₀, y₀, hx₀y₀⟩⟩
  have hmin_sq : G.minDegree + 1 ≤ (G.graphPower 2).minDegree := by
    refine SimpleGraph.le_minDegree_of_forall_le_degree (G.graphPower 2) (G.minDegree + 1)
      fun u ↦ ?_
    by_cases hu_univ : G.IsUniversal u
    · have hx₀_not : ¬ G.IsUniversal x₀ := fun h ↦ hnx₀y₀ (h hx₀y₀)
      have hx₀_lt : G.degree x₀ < Fintype.card V - 1 :=
        (G.degree_lt_card_sub_one x₀).mpr hx₀_not
      have hu_eq : G.degree u = Fintype.card V - 1 :=
        (G.degree_eq_card_sub_one u).mpr hu_univ
      have hmin_le : G.minDegree ≤ G.degree x₀ := G.minDegree_le_degree x₀
      have hlt_deg : G.minDegree + 1 ≤ G.degree u := by omega
      exact hlt_deg.trans (by convert SimpleGraph.degree_le_of_le (le_graphPower_two G) (v := u))
    · have hex_w : ∃ w : V, u ≠ w ∧ ¬ G.Adj u w := by
        rw [SimpleGraph.IsUniversal] at hu_univ
        push Not at hu_univ
        exact hu_univ
      obtain ⟨w, huw, hnuw⟩ := hex_w
      obtain ⟨p, hp⟩ := (hconn u w).exists_walk_length_eq_dist
      have h1 : 1 < G.dist u w := hconn.one_lt_dist_of_ne_of_not_adj huw hnuw
      have hchord := isChordless_of_length_eq_dist p hp
      have hpath := p.isPath_of_length_eq_dist hp
      have hlen2 : 2 ≤ p.length := by omega
      let z := p.getVert 2
      have hzu : u ≠ z := fun h ↦ by
        have hinj := hpath.getVert_injOn
        have h02 := hinj (by rw [Set.mem_ofPred_eq]; omega)
          (by rw [Set.mem_ofPred_eq]; exact hlen2) (p.getVert_zero.trans h)
        omega
      have hz_nadj : ¬ G.Adj u z := by
        have := chordless_not_adj_succ_succ hpath hchord (i := 0) hlen2
        simpa [p.getVert_zero] using this
      have hz_Hadj : (G.graphPower 2).Adj u z := by
        refine graphPower_two_adj_iff.mpr ⟨hzu, Or.inr ⟨p.getVert 1, ?_, ?_⟩⟩
        · simpa [p.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
        · exact p.adj_getVert_succ (i := 1) (by omega)
      have hss : insert z (G.neighborFinset u) ⊆ (G.graphPower 2).neighborFinset u := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hz_Hadj
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
            (le_graphPower_two G ((SimpleGraph.mem_neighborFinset _ _ _).mp hx'))
      have hz_not : z ∉ G.neighborFinset u := by
        rw [SimpleGraph.mem_neighborFinset]
        exact hz_nadj
      have hcard_lt : G.degree u + 1 ≤ (G.graphPower 2).degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_insert_of_notMem hz_not]
        exact Finset.card_le_card hss
      exact (Nat.succ_le_succ (G.minDegree_le_degree u)).trans (by convert hcard_lt)
  by_cases hmax : (G.graphPower 2).IsMaximallyEdgeConnected
  · have hle : (((G.graphPower 2).minDegree : ℕ) : ℕ∞) ≤ (G.graphPower 2).edgeConnectivity :=
      (SimpleGraph.isMaximallyEdgeConnected_iff_le_edgeConnectivity _).mp hmax
    exact le_trans (by exact_mod_cast hmin_sq) hle
  · rcases theo_kappa_delta hconn with hmax' | hbound
    · exact absurd hmax' hmax
    · have hκ1 : ((1 : ℕ) : ℕ∞) ≤ G.vertexConnectivity := by
        rw [← SimpleGraph.isVertexConnected_iff_le_vertexConnectivity]
        exact SimpleGraph.isVertexConnected_one.mpr ⟨hconn, inferInstance⟩
      have h1 : ((G.minDegree + 1 : ℕ) : ℕ∞) = ((1 : ℕ) : ℕ∞) * (G.minDegree + 1 : ℕ∞) := by
        simp
      rw [h1]
      exact le_trans (mul_le_mul' hκ1 le_rfl) hbound

end TheoKappaDelta

end Papers.arxiv_2408_09020

