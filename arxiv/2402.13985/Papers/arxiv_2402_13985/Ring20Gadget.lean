module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Majd Khoury, "On
   Distributed Computation of the Minimum Triangle Edge Transversal", arXiv:2402.13985,
   https://arxiv.org/abs/2402.13985. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13985.Preliminaries

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# The 20-Ring of Triangles Gadget (`Section 5`)

This module formalizes the concrete 20-vertex, 40-edge, 20-triangle ring gadget used in Section 5
of *On Distributed Computation of the Minimum Triangle Edge Transversal* (`arXiv:2402.13985`) to
couple the bit-gadget edges `{a, f_A}`, `{a, t_A}`, `{b, f_B}`, `{b, t_B}` across the Alice–Bob
cut while contributing only `6` cut edges.

Vertex indexing on `Fin 20`:
* `0..13`: ring-auxiliary vertices `m^0, ..., m^13`
* `14`: Alice center `a`
* `15`: Bob center `b`
* `16`: `f_A`, `17`: `t_A`, `18`: `f_B`, `19`: `t_B`.

We also formalize `literalRing20Graph` (the exact 38-edge list printed in `main.tex:448`, which
omits `{a, m^2}` and `{b, m^4}`) and prove `(literalRing20Graph.cliqueFinset 3).card = 18`, while
`ring20Graph` adds `{a, m^2}` (inside `V_A`) and `{b, m^4}` (inside `V_B`), restoring the exact
20-ring of triangles described in Figure 4 and Claim 8.

## Main definitions

* `Papers.arxiv_2402_13985.ring20Graph`: the repaired 20-ring of triangles on `Fin 20`.
* `Papers.arxiv_2402_13985.literalRing20Graph`: the literal 38-edge graph from `main.tex:448`.
* `Papers.arxiv_2402_13985.ring20EvenMTET`, `Papers.arxiv_2402_13985.ring20OddMTET`:
  the exact two 10-edge MTETs of `ring20Graph`.
* `Papers.arxiv_2402_13985.ring20InA`: the Alice/Bob vertex partition of `Fin 20`.

## Main results

* `Papers.arxiv_2402_13985.ring20_isTriangleRing`: `IsTriangleRing ring20Graph 20`.
* `Papers.arxiv_2402_13985.ring20_mtetNum`: `mtetNum ring20Graph = 10`.
* `Papers.arxiv_2402_13985.ring20_isMTET_iff`: characterization of the exact two MTETs.
* `Papers.arxiv_2402_13985.ring20_mtet_parity`: parity coupling of `{a, f_A}`, `{a, t_A}`,
  `{b, f_B}`, `{b, t_B}` in every MTET of `ring20Graph`.
* `Papers.arxiv_2402_13985.ring20_cut_card`: the Alice–Bob cut of `ring20Graph` has size `6`.
* `Papers.arxiv_2402_13985.literalRing20Graph_triangle_card`: `literalRing20Graph` has only `18`
  triangles.

## References

* Keren Censor-Hillel and Majd Khoury, *On Distributed Computation of the Minimum Triangle Edge
  Transversal*, `arXiv:2402.13985`, 2024, Section 5 (Figure 4, Claim 8).
-/

public section

namespace Papers.arxiv_2402_13985

/-! ### Edge lists and graph definitions on `Fin 20` -/

/-- Canonical ordered pairs `(u, v)` (`u < v`) forming the 38 literal edges printed in
`main.tex:448` plus the 4 bit-gadget central edges `{a, f_A}`, `{a, t_A}`, `{b, f_B}`, `{b, t_B}`.
Vertex codes: `0..13 = m^0..m^13`, `14 = a`, `15 = b`, `16 = f_A`, `17 = t_A`, `18 = f_B`,
`19 = t_B`. -/
@[expose] def literalRing20Edges : List (Fin 20 × Fin 20) :=
  [ -- Central edges in the ring: {a, fA}, {a, tA}, {b, fB}, {b, tB}
    (14, 16), (14, 17), (15, 18), (15, 19),
    -- {a, m^j} for j ∈ {0, 1, 12}
    (0, 14), (1, 14), (12, 14),
    -- {b, m^j} for j ∈ {5, 6, 7}
    (5, 15), (6, 15), (7, 15),
    -- {tA, m^j} for j ∈ {1, 2, 3}
    (1, 17), (2, 17), (3, 17),
    -- {fB, m^j} for j ∈ {3, 4, 5}
    (3, 18), (4, 18), (5, 18),
    -- {tB, m^j} for j ∈ {6, 7, 8}
    (6, 19), (7, 19), (8, 19),
    -- {fA, m^j} for j ∈ {0, 12, 13}
    (0, 16), (12, 16), (13, 16),
    -- {m^j, m^p}
    (0, 1), (2, 3), (2, 4), (3, 4), (5, 6), (7, 8), (7, 9), (8, 9),
    (8, 10), (9, 10), (9, 11), (10, 11), (10, 13), (11, 12), (11, 13), (12, 13) ]

/-- The 40 ordered pairs `(u, v)` (`u < v`) of the repaired 20-ring of triangles:
`literalRing20Edges` together with `{m^2, a}` (inside `V_A`) and `{m^4, b}` (inside `V_B`). -/
@[expose] def ring20Edges : List (Fin 20 × Fin 20) :=
  (2, 14) :: (4, 15) :: literalRing20Edges

/-- Boolean adjacency predicate induced by a list of ordered pairs `u < v`. -/
@[expose] def listAdj (edges : List (Fin 20 × Fin 20)) (u v : Fin 20) : Bool :=
  edges.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

private lemma listAdj_symm (edges : List (Fin 20 × Fin 20)) (u v : Fin 20) :
    listAdj edges u v = listAdj edges v u := by
  simp only [listAdj]
  congr 1
  funext p
  exact Bool.or_comm _ _

private lemma listAdj_irrefl_of_lt (edges : List (Fin 20 × Fin 20))
    (hlt : edges.all (fun p => decide (p.1 < p.2)) = true) (v : Fin 20) :
    listAdj edges v v = false := by
  rw [listAdj, List.any_eq_false]
  intro p hp
  have hltp : p.1 < p.2 := by
    have h := (List.all_eq_true.mp hlt) p hp
    exact decide_eq_true_eq.mp h
  intro h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> exact (ne_of_lt hltp) h2.symm

/-- The literal 38-edge ring gadget printed in `main.tex:448` (missing `{a, m^2}` and `{b, m^4}`).
-/
@[expose] def literalRing20Graph : SimpleGraph (Fin 20) where
  Adj u v := listAdj literalRing20Edges u v = true
  symm := ⟨fun u v h => by rwa [listAdj_symm]⟩
  loopless := ⟨fun v h => by
    have hf := listAdj_irrefl_of_lt literalRing20Edges (by decide) v
    rw [hf] at h
    exact Bool.noConfusion h⟩

instance instDecidableAdjLiteralRing20 : DecidableRel literalRing20Graph.Adj := fun u v => by
  dsimp [literalRing20Graph]; infer_instance

/-- The repaired 40-edge 20-ring of triangles gadget on `Fin 20` used in Section 5. -/
@[expose] def ring20Graph : SimpleGraph (Fin 20) where
  Adj u v := listAdj ring20Edges u v = true
  symm := ⟨fun u v h => by rwa [listAdj_symm]⟩
  loopless := ⟨fun v h => by
    have hf := listAdj_irrefl_of_lt ring20Edges (by decide) v
    rw [hf] at h
    exact Bool.noConfusion h⟩

instance instDecidableAdjRing20 : DecidableRel ring20Graph.Adj := fun u v => by
  dsimp [ring20Graph]; infer_instance

/-! ### Fast triangle enumeration helper for `listAdj` graphs -/

/-- Canonical sorted triple representation `(u, v, w)` (`u < v < w`) of a 3-vertex set. -/
private def tripleSet (t : Fin 20 × Fin 20 × Fin 20) : Finset (Fin 20) :=
  {t.1, t.2.1, t.2.2}

private lemma mem_listAdj_iff_mem_edges (edges : List (Fin 20 × Fin 20))
    (hlt : edges.all (fun p => decide (p.1 < p.2)) = true) {u v : Fin 20} (huv : u < v) :
    listAdj edges u v = true ↔ (u, v) ∈ edges := by
  simp only [listAdj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hmem
    · have hab : a < b := decide_eq_true_eq.mp (List.all_eq_true.mp hlt (a, b) hmem)
      exact (lt_asymm huv hab).elim
  · intro hmem
    exact ⟨(u, v), hmem, Or.inl ⟨rfl, rfl⟩⟩

private lemma finset_card_three_sorted {c : Finset (Fin 20)} (hc : c.card = 3) :
    ∃ u v w : Fin 20, u < v ∧ v < w ∧ c = {u, v, w} := by
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hc
  rcases lt_or_gt_of_ne hab with h1 | h1
  · rcases lt_or_gt_of_ne hbd with h2 | h2
    · exact ⟨a, b, d, h1, h2, rfl⟩
    · rcases lt_or_gt_of_ne had with h3 | h3
      · refine ⟨a, d, b, h3, h2, ?_⟩
        ext x; simp [or_comm]
      · refine ⟨d, a, b, h3, h1, ?_⟩
        ext x; simp [or_comm, or_left_comm]
  · rcases lt_or_gt_of_ne had with h2 | h2
    · refine ⟨b, a, d, h1, h2, ?_⟩
      ext x; simp [or_left_comm]
    · rcases lt_or_gt_of_ne hbd with h3 | h3
      · refine ⟨b, d, a, h3, h2, ?_⟩
        ext x; simp [or_comm, or_left_comm]
      · refine ⟨d, b, a, h3, h1, ?_⟩
        ext x; simp [or_comm, or_left_comm]

/-- Verify that every triangle of a `listAdj`-defined graph appears in `triples`, using only
`|edges| * 20` checks. -/
private lemma cliqueFinset_eq_of_triples
    (edges : List (Fin 20 × Fin 20))
    (G : SimpleGraph (Fin 20)) [DecidableRel G.Adj]
    (hadj : ∀ u v, G.Adj u v ↔ listAdj edges u v = true)
    (hlt : edges.all (fun p => decide (p.1 < p.2)) = true)
    (triples : List (Fin 20 × Fin 20 × Fin 20))
    (hvalid : triples.all (fun t =>
      decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2) &&
      listAdj edges t.1 t.2.1 && listAdj edges t.1 t.2.2 && listAdj edges t.2.1 t.2.2) = true)
    (hcomplete : edges.all (fun e =>
      (List.finRange 20).all (fun w =>
        !(decide (e.2 < w) && listAdj edges e.1 w && listAdj edges e.2 w) ||
          triples.any (fun t => t.1 == e.1 && t.2.1 == e.2 && t.2.2 == w))) = true) :
    G.cliqueFinset 3 = (triples.map tripleSet).toFinset := by
  ext c
  simp only [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, List.mem_toFinset,
    List.mem_map]
  constructor
  · rintro ⟨hcliq, hcard⟩
    obtain ⟨u, v, w, huv, hvw, rfl⟩ := finset_card_three_sorted hcard
    have huv_a : listAdj edges u v = true :=
      (hadj u v).mp (hcliq (by simp) (by simp) (ne_of_lt huv))
    have huw_a : listAdj edges u w = true :=
      (hadj u w).mp (hcliq (by simp) (by simp) (ne_of_lt (lt_trans huv hvw)))
    have hvw_a : listAdj edges v w = true :=
      (hadj v w).mp (hcliq (by simp) (by simp) (ne_of_lt hvw))
    have huv_mem : (u, v) ∈ edges := (mem_listAdj_iff_mem_edges edges hlt huv).mp huv_a
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp hcomplete (u, v) huv_mem) w
      (List.mem_finRange w)
    have hcond : (decide (v < w) && listAdj edges u w && listAdj edges v w) = true := by
      simp [hvw, huw_a, hvw_a]
    rw [hcond] at hchk
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hchk
    obtain ⟨t, ht_mem, ⟨h1, h2⟩, h3⟩ := hchk
    refine ⟨t, ht_mem, ?_⟩
    simp [tripleSet, h1, h2, h3]
  · rintro ⟨t, ht_mem, rfl⟩
    have hv := List.all_eq_true.mp hvalid t ht_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨h12, h23⟩, ha12⟩, ha13⟩, ha23⟩ := hv
    have h13 : t.1 < t.2.2 := lt_trans h12 h23
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [tripleSet, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact (hadj _ _).mpr ha12
      · exact (hadj _ _).mpr ha13
      · exact (hadj _ _).mpr (by rwa [listAdj_symm])
      · exact (hxy rfl).elim
      · exact (hadj _ _).mpr ha23
      · exact (hadj _ _).mpr (by rwa [listAdj_symm])
      · exact (hadj _ _).mpr (by rwa [listAdj_symm])
      · exact (hxy rfl).elim
    · simp only [tripleSet]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [ne_of_lt h23]
      · simp [ne_of_lt h12, ne_of_lt h13]

/-! ### Exact 20-ring structure of `ring20Graph` -/

/-- The 20 triangles of `ring20Graph` in cyclic order `T_0, ..., T_19`, each stored as an
increasing triple `(u, v, w)` (`u < v < w`). -/
@[expose] def ring20Triples : List (Fin 20 × Fin 20 × Fin 20) :=
  [ (0, 14, 16),   -- T_0:  {m0, a, fA}
    (0, 1, 14),    -- T_1:  {m0, m1, a}
    (1, 14, 17),   -- T_2:  {m1, a, tA}
    (2, 14, 17),   -- T_3:  {m2, a, tA}
    (2, 3, 17),    -- T_4:  {m2, m3, tA}
    (2, 3, 4),     -- T_5:  {m2, m3, m4}
    (3, 4, 18),    -- T_6:  {m3, m4, fB}
    (4, 15, 18),   -- T_7:  {m4, b, fB}
    (5, 15, 18),   -- T_8:  {m5, b, fB}
    (5, 6, 15),    -- T_9:  {m5, m6, b}
    (6, 15, 19),   -- T_10: {m6, b, tB}
    (7, 15, 19),   -- T_11: {m7, b, tB}
    (7, 8, 19),    -- T_12: {m7, m8, tB}
    (7, 8, 9),     -- T_13: {m7, m8, m9}
    (8, 9, 10),    -- T_14: {m8, m9, m10}
    (9, 10, 11),   -- T_15: {m9, m10, m11}
    (10, 11, 13),  -- T_16: {m10, m11, m13}
    (11, 12, 13),  -- T_17: {m11, m12, m13}
    (12, 13, 16),  -- T_18: {m12, m13, fA}
    (12, 14, 16) ] -- T_19: {m12, a, fA}

/-- The 20 consecutive shared edges `e_i = T_i ∩ T_{(i+1) mod 20}` in cyclic order.
Even indices contain `e_2 = {a, t_A}` and `e_10 = {b, t_B}`;
odd indices contain `e_7 = {b, f_B}` and `e_19 = {a, f_A}`. -/
@[expose] def ring20SharedPairs : List (Fin 20 × Fin 20) :=
  [ (0, 14),  -- e_0  (even)
    (1, 14),  -- e_1  (odd)
    (14, 17), -- e_2  (even): {a, tA}
    (2, 17),  -- e_3  (odd)
    (2, 3),   -- e_4  (even)
    (3, 4),   -- e_5  (odd)
    (4, 18),  -- e_6  (even)
    (15, 18), -- e_7  (odd):  {b, fB}
    (5, 15),  -- e_8  (even)
    (6, 15),  -- e_9  (odd)
    (15, 19), -- e_10 (even): {b, tB}
    (7, 19),  -- e_11 (odd)
    (7, 8),   -- e_12 (even)
    (8, 9),   -- e_13 (odd)
    (9, 10),  -- e_14 (even)
    (10, 11), -- e_15 (odd)
    (11, 13), -- e_16 (even)
    (12, 13), -- e_17 (odd)
    (12, 16), -- e_18 (even)
    (14, 16) ] -- e_19 (odd): {a, fA}

/-- The `i`-th triangle of `ring20Graph`. -/
@[expose] def ring20Tri (i : Fin 20) : Finset (Fin 20) :=
  let t := ring20Triples[i.val]'(by simp [ring20Triples])
  {t.1, t.2.1, t.2.2}

/-- The `i`-th shared edge of `ring20Graph`. -/
@[expose] def ring20SharedEdge (i : Fin 20) : Sym2 (Fin 20) :=
  let p := ring20SharedPairs[i.val]'(by simp [ring20SharedPairs])
  s(p.1, p.2)

/-- The even-indexed 10-edge MTET of `ring20Graph` (contains `{a, t_A}` and `{b, t_B}`). -/
@[expose] def ring20EvenMTET : Finset (Sym2 (Fin 20)) :=
  Finset.univ.image fun k : Fin 10 => ring20SharedEdge ⟨2 * k.val, by omega⟩

/-- The odd-indexed 10-edge MTET of `ring20Graph` (contains `{a, f_A}` and `{b, f_B}`). -/
@[expose] def ring20OddMTET : Finset (Sym2 (Fin 20)) :=
  Finset.univ.image fun k : Fin 10 => ring20SharedEdge ⟨2 * k.val + 1, by omega⟩

private lemma ring20_cliqueFinset_eq :
    ring20Graph.cliqueFinset 3 = (ring20Triples.map tripleSet).toFinset :=
  cliqueFinset_eq_of_triples ring20Edges ring20Graph (fun _ _ => Iff.rfl)
    (by decide) ring20Triples (by decide) (by decide)

private lemma ring20Tri_injective : Function.Injective ring20Tri := by
  intro i j hij
  have h1 : ∀ a b : Fin 20, a ≠ b →
      tripleSet (ring20Triples[a.val]'(by simp [ring20Triples])) ≠
        tripleSet (ring20Triples[b.val]'(by simp [ring20Triples])) := by decide
  by_contra hne
  exact h1 i j hne hij

private lemma ring20Tri_mem_cliqueFinset (i : Fin 20) :
    ring20Tri i ∈ ring20Graph.cliqueFinset 3 := by
  rw [ring20_cliqueFinset_eq, List.mem_toFinset, List.mem_map]
  exact ⟨ring20Triples[i.val]'(by simp [ring20Triples]), List.getElem_mem _, rfl⟩

private noncomputable def ring20TriEquiv :
    Fin 20 ≃ {c : Finset (Fin 20) // c ∈ ring20Graph.cliqueFinset 3} :=
  Equiv.ofBijective (fun i => ⟨ring20Tri i, ring20Tri_mem_cliqueFinset i⟩)
    ⟨fun i j h => ring20Tri_injective (congrArg Subtype.val h),
     fun ⟨c, hc⟩ => by
       rw [ring20_cliqueFinset_eq, List.mem_toFinset, List.mem_map] at hc
       obtain ⟨t, ht, rfl⟩ := hc
       obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ht
       have hk20 : k < 20 := by simpa [ring20Triples] using hk
       refine ⟨⟨k, hk20⟩, Subtype.ext ?_⟩
       simp [ring20Tri, tripleSet, hget]⟩

private lemma ring20SharedEdge_mem_edgeSet (i : Fin 20) :
    ring20SharedEdge i ∈ ring20Graph.edgeSet := by
  have h : ∀ k : Fin 20,
      let p := ring20SharedPairs[k.val]'(by simp [ring20SharedPairs])
      listAdj ring20Edges p.1 p.2 = true := by decide
  exact h i

private lemma ring20SharedEdge_covers_cur (i : Fin 20) :
    EdgeCoversTriangle (ring20SharedEdge i) (ring20Tri i) := by
  have h : ∀ k : Fin 20,
      let p := ring20SharedPairs[k.val]'(by simp [ring20SharedPairs])
      let t := ring20Triples[k.val]'(by simp [ring20Triples])
      (p.1 = t.1 ∨ p.1 = t.2.1 ∨ p.1 = t.2.2) ∧
        (p.2 = t.1 ∨ p.2 = t.2.1 ∨ p.2 = t.2.2) := by decide
  rw [ring20SharedEdge, edgeCoversTriangle_mk_iff]
  simpa [ring20Tri, tripleSet] using h i

private lemma ring20SharedEdge_covers_next (i : Fin 20) :
    EdgeCoversTriangle (ring20SharedEdge i)
      (ring20Tri ⟨(i.val + 1) % 20, Nat.mod_lt _ (by decide)⟩) := by
  have h : ∀ k : Fin 20,
      let p := ring20SharedPairs[k.val]'(by simp [ring20SharedPairs])
      let t := ring20Triples[(k.val + 1) % 20]'(by
        have := Nat.mod_lt (k.val + 1) (show 0 < 20 by decide); simpa [ring20Triples])
      (p.1 = t.1 ∨ p.1 = t.2.1 ∨ p.1 = t.2.2) ∧
        (p.2 = t.1 ∨ p.2 = t.2.1 ∨ p.2 = t.2.2) := by decide
  rw [ring20SharedEdge, edgeCoversTriangle_mk_iff]
  simpa [ring20Tri, tripleSet] using h i

private lemma ring20Tri_nonconsec_disjoint (i j : Fin 20) (hij : i ≠ j)
    (h1 : (i.val + 1) % 20 ≠ j.val) (h2 : (j.val + 1) % 20 ≠ i.val)
    (e : Sym2 (Fin 20)) (he : e ∈ ring20Graph.edgeSet) :
    ¬ (EdgeCoversTriangle e (ring20Tri i) ∧ EdgeCoversTriangle e (ring20Tri j)) := by
  have hcard : ∀ a b : Fin 20, a ≠ b → (a.val + 1) % 20 ≠ b.val → (b.val + 1) % 20 ≠ a.val →
      ((tripleSet (ring20Triples[a.val]'(by simp [ring20Triples]))) ∩
       (tripleSet (ring20Triples[b.val]'(by simp [ring20Triples])))).card ≤ 1 := by decide
  intro ⟨hc1, hc2⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := ring20Graph.ne_of_adj he
    have ⟨hu1, hv1⟩ := edgeCoversTriangle_mk_iff.mp hc1
    have ⟨hu2, hv2⟩ := edgeCoversTriangle_mk_iff.mp hc2
    have hsub : ({u, v} : Finset (Fin 20)) ⊆ ring20Tri i ∩ ring20Tri j := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hu1, hu2⟩
      · exact Finset.mem_inter.mpr ⟨hv1, hv2⟩
    have h2le : 2 ≤ (ring20Tri i ∩ ring20Tri j).card := by
      calc 2 = ({u, v} : Finset (Fin 20)).card := (Finset.card_pair huv).symm
        _ ≤ (ring20Tri i ∩ ring20Tri j).card := Finset.card_le_card hsub
    have hle1 := hcard i j hij h1 h2
    exact absurd h2le
      (by simpa [ring20Tri, tripleSet] using (Nat.not_le.mpr (Nat.lt_succ_of_le hle1)))

/-- `ring20Graph` is a genuine 20-ring of triangles (`IsTriangleRing ring20Graph 20`). -/
theorem ring20_isTriangleRing : IsTriangleRing ring20Graph 20 := by
  rw [isTriangleRing_iff, isTriangleRingRaw_iff]
  refine ⟨by decide, ⟨10, rfl⟩, ?_, ring20TriEquiv, ?_, ?_⟩
  · have hcard : Fintype.card {c : Finset (Fin 20) // c ∈ ring20Graph.cliqueFinset 3} = 20 := by
      rw [← Fintype.card_congr ring20TriEquiv, Fintype.card_fin]
    rw [Fintype.card_coe] at hcard
    exact hcard
  · intro i
    exact ⟨ring20SharedEdge i, ring20SharedEdge_mem_edgeSet i,
      ring20SharedEdge_covers_cur i, ring20SharedEdge_covers_next i⟩
  · intro i j hij h1 h2 e he
    exact ring20Tri_nonconsec_disjoint i j hij h1 h2 e he

/-- Exact MTET characterization of `ring20Graph`: `mtetNum ring20Graph = 10` and its only two
MTETs are `ring20EvenMTET` and `ring20OddMTET`. -/
theorem ring20_mtet_explicit :
    ring20EvenMTET ≠ ring20OddMTET ∧
    ring20EvenMTET.card = 10 ∧
    ring20OddMTET.card = 10 ∧
    mtetNum ring20Graph = 10 ∧
    ∀ S : Finset (Sym2 (Fin 20)),
      IsMinTriangleEdgeTransversal ring20Graph S ↔
        S = ring20EvenMTET ∨ S = ring20OddMTET := by
  have h := triangleRing_mtets_explicit (G := ring20Graph) (t := 20) (by decide) ⟨10, rfl⟩
    ring20TriEquiv ring20SharedEdge ring20SharedEdge_mem_edgeSet
    ring20SharedEdge_covers_cur ring20SharedEdge_covers_next ring20Tri_nonconsec_disjoint
  simpa [ring20EvenMTET, ring20OddMTET] using h

/-- The MTET number of `ring20Graph` is `10`. -/
theorem ring20_mtetNum : mtetNum ring20Graph = 10 :=
  ring20_mtet_explicit.2.2.2.1

/-- `IsMinTriangleEdgeTransversal ring20Graph S` holds iff `S` is `ring20EvenMTET` or
`ring20OddMTET`. -/
theorem ring20_isMTET_iff {S : Finset (Sym2 (Fin 20))} :
    IsMinTriangleEdgeTransversal ring20Graph S ↔
      S = ring20EvenMTET ∨ S = ring20OddMTET :=
  ring20_mtet_explicit.2.2.2.2 S

/-- Membership of the 4 bit-gadget central edges in `ring20EvenMTET` and `ring20OddMTET`. -/
theorem ring20EvenMTET_mem_terminals :
    s((14 : Fin 20), 17) ∈ ring20EvenMTET ∧
    s((15 : Fin 20), 19) ∈ ring20EvenMTET ∧
    s((14 : Fin 20), 16) ∉ ring20EvenMTET ∧
    s((15 : Fin 20), 18) ∉ ring20EvenMTET := by
  decide

theorem ring20OddMTET_mem_terminals :
    s((14 : Fin 20), 16) ∈ ring20OddMTET ∧
    s((15 : Fin 20), 18) ∈ ring20OddMTET ∧
    s((14 : Fin 20), 17) ∉ ring20OddMTET ∧
    s((15 : Fin 20), 19) ∉ ring20OddMTET := by
  decide

/-- Parity coupling of the 4 bit-gadget edges `{a, f_A}`, `{a, t_A}`, `{b, f_B}`, `{b, t_B}` in
every MTET of `ring20Graph`: `{a, t_A}` and `{b, t_B}` appear together iff `{a, f_A}` and
`{b, f_B}` are both absent. -/
theorem ring20_mtet_parity {S : Finset (Sym2 (Fin 20))}
    (hS : IsMinTriangleEdgeTransversal ring20Graph S) :
    (s((14 : Fin 20), 17) ∈ S ↔ s((15 : Fin 20), 19) ∈ S) ∧
    (s((14 : Fin 20), 16) ∈ S ↔ s((15 : Fin 20), 18) ∈ S) ∧
    (s((14 : Fin 20), 17) ∈ S ↔ s((14 : Fin 20), 16) ∉ S) := by
  rcases ring20_isMTET_iff.mp hS with rfl | rfl
  · have h := ring20EvenMTET_mem_terminals
    exact ⟨⟨fun _ => h.2.1, fun _ => h.1⟩,
      ⟨fun hf => (h.2.2.1 hf).elim, fun hf => (h.2.2.2 hf).elim⟩,
      ⟨fun _ => h.2.2.1, fun _ => h.1⟩⟩
  · have h := ring20OddMTET_mem_terminals
    exact ⟨⟨fun ht => (h.2.2.1 ht).elim, fun ht => (h.2.2.2 ht).elim⟩,
      ⟨fun _ => h.2.1, fun _ => h.1⟩,
      ⟨fun ht => (h.2.2.1 ht).elim, fun hnf => (hnf h.1).elim⟩⟩

/-! ### Alice–Bob partition and cut size of `ring20Graph` -/

/-- Alice–Bob partition of `ring20Graph`: Alice holds `MA = {m^0, m^1, m^2, m^10, m^11, m^12, m^13}`
together with `a, f_A, t_A`; Bob holds `MB = {m^3, ..., m^9}` together with `b, f_B, t_B`. -/
@[expose] def ring20InA (v : Fin 20) : Bool :=
  v.val ∈ ([0, 1, 2, 10, 11, 12, 13, 14, 16, 17] : List ℕ)

/-- Terminal values of `ring20InA` on the six non-auxiliary vertices `14..19`. -/
@[simp] theorem ring20InA_14 : ring20InA 14 = true := rfl
/-- `ring20InA` at vertex `15` (`b`). -/
@[simp] theorem ring20InA_15 : ring20InA 15 = false := rfl
/-- `ring20InA` at vertex `16` (`f_A`). -/
@[simp] theorem ring20InA_16 : ring20InA 16 = true := rfl
/-- `ring20InA` at vertex `17` (`t_A`). -/
@[simp] theorem ring20InA_17 : ring20InA 17 = true := rfl
/-- `ring20InA` at vertex `18` (`f_B`). -/
@[simp] theorem ring20InA_18 : ring20InA 18 = false := rfl
/-- `ring20InA` at vertex `19` (`t_B`). -/
@[simp] theorem ring20InA_19 : ring20InA 19 = false := rfl

/-- Exactly 6 edges of `ring20Graph` cross the Alice–Bob partition `ring20InA`:
`{m^2, m^3}`, `{m^2, m^4}`, `{m^3, t_A}`, `{m^8, m^10}`, `{m^9, m^10}`, `{m^9, m^11}`. -/
theorem ring20_cut_card :
    (ring20Graph.edgeFinset.filter fun e =>
      Sym2.lift ⟨fun u v => decide (ring20InA u ≠ ring20InA v),
        fun _ _ => by simp [ne_comm]⟩ e).card = 6 := by
  have h : (ring20Edges.filter fun p => decide (ring20InA p.1 ≠ ring20InA p.2)).length = 6 := by
    decide
  have hnodup : ring20Edges.Nodup := by decide
  have hlt : ring20Edges.all (fun p => decide (p.1 < p.2)) = true := by decide
  have heq : ring20Graph.edgeFinset.filter (fun e =>
      Sym2.lift ⟨fun u v => decide (ring20InA u ≠ ring20InA v),
        fun _ _ => by simp [ne_comm]⟩ e) =
      ((ring20Edges.filter fun p => decide (ring20InA p.1 ≠ ring20InA p.2)).map
        fun p => s(p.1, p.2)).toFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
        decide_eq_true_eq, List.mem_toFinset, List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨hadj, hne⟩
        rcases lt_or_gt_of_ne (ring20Graph.ne_of_adj hadj) with huv | hvu
        · exact ⟨(u, v), ⟨(mem_listAdj_iff_mem_edges ring20Edges hlt huv).mp hadj, hne⟩, rfl⟩
        · have hadj' : ring20Graph.Adj v u := hadj.symm
          exact ⟨(v, u), ⟨(mem_listAdj_iff_mem_edges ring20Edges hlt hvu).mp hadj', hne.symm⟩,
            Sym2.eq_swap⟩
      · rintro ⟨⟨a, b⟩, ⟨hmem, hne⟩, he⟩
        have hab : a < b := decide_eq_true_eq.mp (List.all_eq_true.mp hlt (a, b) hmem)
        have hadj : ring20Graph.Adj a b := (mem_listAdj_iff_mem_edges ring20Edges hlt hab).mpr hmem
        simp only [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hadj, hne⟩
        · exact ⟨hadj.symm, hne.symm⟩
  rw [heq, List.toFinset_card_of_nodup, List.length_map, h]
  refine (hnodup.filter _).map_on ?_
  intro p hp q hq heq'
  have hp_lt : p.1 < p.2 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp hlt p (List.mem_filter.mp hp).1)
  have hq_lt : q.1 < q.2 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp hlt q (List.mem_filter.mp hq).1)
  simp only [Sym2.eq_iff] at heq'
  rcases heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso; rw [h1, h2] at hp_lt; exact lt_asymm hp_lt hq_lt

/-! ### Formalization note witness: the literal edge list in `main.tex:448` has only 18 triangles -/

private def literalRing20Triples : List (Fin 20 × Fin 20 × Fin 20) :=
  [ (0, 1, 14), (0, 14, 16), (1, 14, 17), (2, 3, 4), (2, 3, 17), (3, 4, 18),
    (5, 6, 15), (5, 15, 18), (6, 15, 19), (7, 8, 9), (7, 8, 19), (7, 15, 19),
    (8, 9, 10), (9, 10, 11), (10, 11, 13), (11, 12, 13), (12, 13, 16), (12, 14, 16) ]

/-- Witness for `## Formalization Notes`: the literal 38-edge list printed in `main.tex:448`
(omitting `{a, m^2}` and `{b, m^4}`) produces only `18` triangles rather than a `20`-ring. -/
theorem literalRing20Graph_triangle_card :
    (literalRing20Graph.cliqueFinset 3).card = 18 := by
  rw [cliqueFinset_eq_of_triples literalRing20Edges literalRing20Graph (fun _ _ => Iff.rfl)
    (by decide) literalRing20Triples (by decide) (by decide)]
  rw [List.toFinset_card_of_nodup]
  · decide
  · decide

end Papers.arxiv_2402_13985
