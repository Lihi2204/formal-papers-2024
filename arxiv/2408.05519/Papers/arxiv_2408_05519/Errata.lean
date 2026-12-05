module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Guragain, Ravi Srivastava, "$k$-edge
   geodetic graphs", arXiv:2408.05519, https://arxiv.org/abs/2408.05519. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05519.CartesianProduct
public import Papers.arxiv_2408_05519.CoronaProduct
public import Papers.arxiv_2408_05519.TreesAndBounds
import Papers.arxiv_2408_05519.CompleteBipartite

/-!
# Counterexamples for `arXiv:2408.05519`

Formalized counterexamples on canonical `SimpleGraph` carriers showing that four claims in
Guragain and Srivastava (`arXiv:2408.05519`) fail as stated under their stated hypotheses:

1. **Tree corollary** (`clawGraph 3` and `asymSpiderTree`): both directions of the equivalence
   between $|\mathrm{gen}(T)| = |S_T| - 1$ and the condition "$|V(T)| \le 3$ or a unique leaf
   achieves minimum eccentricity" fail.
2. **Vertex-vs-generator forward direction** (`completeBipartiteGraph (Fin 4) (Fin 4)`): $K_{4,4}$
   is connected with $|E| \ge 2$ and $[2]$-edge geodetic, yet $|\mathrm{gen}(K_{4,4})| = 8 = |V|$.
3. **Cartesian product exactness** (`twoPlusIsolated □ pathGraph 2` and `pawGraph □ pawGraph`):
   the $[p+q]$-edge geodeticity conclusion fails both when an isolated vertex is present and on
   connected isolated-vertex-free factors (`pawGraph □ pawGraph` is $3$-edge geodetic whereas
   `pawGraph` is $[1]$-edge geodetic).
4. **Corona product generator upper bounds** (`(pathGraph 2).corona (clawGraph 3)` and
   `cliquePlusLeaf8.corona (pathGraph 3)`): both casewise upper bounds of the corona generator
   corollary are exceeded by concrete graphs satisfying all theorem hypotheses.

## Main declarations

* `tree_corollary_forward_counterexample`, `asymSpiderTree`,
  `tree_corollary_backward_counterexample`: counterexamples to both directions of the tree
  corollary.
* `vertex_vs_generator_forward_counterexample`: $K_{4,4}$ counterexample to the forward direction
  of the vertex-vs-generator characterization.
* `twoPlusIsolated`, `cartesian_product_isolated_counterexample`, `pawGraph`,
  `cartesian_product_connected_counterexample`: counterexamples to the Cartesian product exactness
  claim.
* `corona_sparse_upper_counterexample`, `cliquePlusLeaf8`, `corona_dense_upper_counterexample`:
  counterexamples to both upper bounds in the corona generator corollary.

## Source correspondence

* `main.tex` (`arXiv:2408.05519`):
  * Tree corollary: `tree_corollary_forward_counterexample`,
    `tree_corollary_backward_counterexample`.
  * Vertex-vs-generator theorem (forward direction): `vertex_vs_generator_forward_counterexample`.
  * Cartesian product theorem: `cartesian_product_isolated_counterexample`,
    `cartesian_product_connected_counterexample`.
  * Corona generator corollary (parts `(i)` and `(ii)` upper bounds):
    `corona_sparse_upper_counterexample`, `corona_dense_upper_counterexample`.

## Formalization Notes

All counterexamples in this module are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_05519

open SimpleGraph

private lemma isKGeodesic_two_of_adj {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hne : a ≠ c) (hnot : ¬ G.Adj a c) :
    IsKGeodesic (Walk.cons hab (Walk.cons hbc Walk.nil)) 2 := by
  rw [isKGeodesic_iff]
  refine ⟨?_, rfl⟩
  rw [Walk.isGeodesic_iff]
  have hle : G.dist a c ≤ 2 := dist_le (Walk.cons hab (Walk.cons hbc Walk.nil))
  have hpos : 0 < G.dist a c :=
    Reachable.pos_dist_of_ne ⟨Walk.cons hab (Walk.cons hbc Walk.nil)⟩ hne
  have hne1 : G.dist a c ≠ 1 := fun h1 ↦ hnot (dist_eq_one_iff_adj.mp h1)
  have hlen : (Walk.cons hab (Walk.cons hbc Walk.nil)).length = 2 := rfl
  omega

private lemma eccent_toNat_le_of_forall_dist_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {u : V} {k : ℕ} (hk : ∀ v : V, G.dist u v ≤ k) :
    (G.eccent u).toNat ≤ k := by
  have := Fintype.ofFinite V
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
  rw [← hv, ← (hG u v).coe_dist_eq_edist]
  simpa using hk v

private lemma le_eccent_toNat_of_dist {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} {k : ℕ} (hk : k ≤ G.dist u v) :
    k ≤ (G.eccent u).toNat := by
  have hntop : G.eccent u ≠ ⊤ := by
    have := Fintype.ofFinite V
    obtain ⟨w, hw⟩ := G.exists_edist_eq_eccent_of_finite u
    rw [← hw, ← (hG u w).coe_dist_eq_edist]
    exact ENat.natCast_ne_top _
  have hed : G.edist u v ≤ G.eccent u := edist_le_eccent
  rw [← (hG u v).coe_dist_eq_edist, ← ENat.natCast_toNat hntop, Nat.cast_le] at hed
  exact hk.trans hed

private lemma isKGeodesic_two_walk_cases {V : Type*} {G : SimpleGraph V} {x y : V}
    {P : G.Walk x y} (hP : IsKGeodesic P 2) :
    ∃ (z : V) (hxz : G.Adj x z) (hzy : G.Adj z y),
      x ≠ y ∧ ¬ G.Adj x y ∧ P = Walk.cons hxz (Walk.cons hzy Walk.nil) := by
  have hdist : G.dist x y = 2 := hP.dist_eq
  have hlen : P.length = 2 := hP.length_eq
  cases P with
  | nil => simp at hlen
  | @cons _ z _ hxz Q =>
    cases Q with
    | nil => simp at hlen
    | @cons _ _ _ hzy R =>
      have hnil : R.Nil := by simpa using hlen
      cases hnil
      have hne : x ≠ y := fun h ↦ by subst h; simp at hdist
      have hnot : ¬ G.Adj x y := fun hadj ↦ by
        have h1 := dist_eq_one_iff_adj.mpr hadj
        omega
      exact ⟨z, hxz, hzy, hne, hnot, rfl⟩

private lemma card_edges_le_two_mul_of_cover {V : Type*} [Finite V] {G : SimpleGraph V}
    {edges : Finset (Sym2 V)} {T : Finset G.Subgraph}
    (hT : ∀ K ∈ T, IsKGeodesicSubgraph G 2 K)
    (hcov : ∀ e ∈ edges, ∃ K ∈ T, e ∈ K.edgeSet) :
    edges.card ≤ 2 * T.card := by
  have := Fintype.ofFinite V
  classical
  have hsub : edges ⊆ T.biUnion (fun K ↦ K.edgeSet.toFinset) := fun e he ↦ by
    obtain ⟨K, hKT, heK⟩ := hcov e he
    exact Finset.mem_biUnion.mpr ⟨K, hKT, Set.mem_toFinset.mpr heK⟩
  calc edges.card ≤ (T.biUnion (fun K ↦ K.edgeSet.toFinset)).card := Finset.card_le_card hsub
    _ ≤ ∑ K ∈ T, K.edgeSet.toFinset.card := Finset.card_biUnion_le
    _ = ∑ _K ∈ T, 2 := by
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      rw [← Set.ncard_eq_toFinset_card']
      exact (hT K hK).ncard_edgeSet
    _ = 2 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 1. Counterexamples to the Tree Corollary -/

section TreeCorollary

/-- The center `none` of the 3-leaf claw `clawGraph 3` has eccentricity `1`. -/
theorem clawGraph_three_eccent_none : (clawGraph 3).eccent none = 1 := by
  have hle : (clawGraph 3).eccent none ≤ 1 := by
    rw [(clawGraph 3).eccent_le_one_iff]
    intro v hv
    rcases v with _ | i
    · exact absurd rfl hv
    · simp
  have hpos : 0 < (clawGraph 3).eccent none :=
    ((clawGraph 3).eccent_pos_iff none).mpr ⟨⟨none, some 0, by decide⟩⟩
  exact le_antisymm hle (Order.one_le_iff_pos.mpr hpos)

/-- Every leaf `some i` of `clawGraph 3` has eccentricity `2`. -/
theorem clawGraph_three_eccent_some (i : Fin 3) : (clawGraph 3).eccent (some i) = 2 := by
  have hconn : (clawGraph 3).Connected := (isTree_clawGraph 3).connected
  have hntop : (clawGraph 3).eccent (some i) ≠ ⊤ := by
    obtain ⟨w, hw⟩ := (clawGraph 3).exists_edist_eq_eccent_of_finite (some i)
    rw [← hw, ← (hconn (some i) w).coe_dist_eq_edist]
    exact ENat.natCast_ne_top _
  have htoNat_le : ((clawGraph 3).eccent (some i)).toNat ≤ 2 := by
    refine eccent_toNat_le_of_forall_dist_le hconn fun v ↦ ?_
    rcases v with _ | j
    · exact (dist_le (Walk.cons (by simp : (clawGraph 3).Adj (some i) none) Walk.nil)).trans
        (by simp)
    · by_cases hij : i = j
      · subst hij; simp
      · let p : (clawGraph 3).Walk (some i) (some j) :=
          Walk.cons (by simp : (clawGraph 3).Adj (some i) none)
            (Walk.cons (by simp : (clawGraph 3).Adj none (some j)) Walk.nil)
        exact (dist_le p).trans (by simp [p])
  have hle_two : (clawGraph 3).eccent (some i) ≤ 2 := by
    rw [← ENat.natCast_toNat hntop]
    exact Nat.cast_le.mpr htoNat_le
  let j : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  have hij : i ≠ j := by fin_cases i <;> decide
  have hne : (some i : Option (Fin 3)) ≠ some j := fun h ↦ hij (Option.some.inj h)
  have hpos : 0 < (clawGraph 3).dist (some i) (some j) :=
    (hconn (some i) (some j)).pos_dist_of_ne hne
  have hne1 : (clawGraph 3).dist (some i) (some j) ≠ 1 :=
    fun h1 ↦ (by simp : ¬ (clawGraph 3).Adj (some i) (some j)) (dist_eq_one_iff_adj.mp h1)
  have h2_toNat : 2 ≤ ((clawGraph 3).eccent (some i)).toNat :=
    le_eccent_toNat_of_dist hconn (by omega : 2 ≤ (clawGraph 3).dist (some i) (some j))
  have htwo_le : (2 : ℕ∞) ≤ (clawGraph 3).eccent (some i) := by
    rw [← ENat.natCast_toNat hntop]
    exact Nat.cast_le.mpr h2_toNat
  exact le_antisymm hle_two htwo_le

/-- The minimum leaf eccentricity of `clawGraph 3` is `2`. -/
theorem clawGraph_three_minLeafEccent : minLeafEccent (clawGraph 3) = 2 := by
  have hcard : (clawGraph 3).leaves.card = 3 := by simp [card_leaves_clawGraph]
  have hne : (clawGraph 3).leaves.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu, hu_eq⟩ := exists_mem_leaves_eccent_toNat_eq_minLeafEccent hne
  rw [← hu_eq]
  rcases u with _ | i
  · have hdeg := mem_leaves_iff.mp hu
    simp at hdeg
  · simp [clawGraph_three_eccent_some i]

/-- `clawGraph 3` is `[2]`-edge geodetic. -/
theorem clawGraph_three_isExactEdgeGeodetic : IsExactEdgeGeodetic (clawGraph 3) 2 := by
  rw [← clawGraph_three_minLeafEccent]
  exact isExactEdgeGeodetic_minLeafEccent_of_isTree (isTree_clawGraph 3) (by decide)

/-- The maximum geodesic generator number of `clawGraph 3` is `2`. -/
theorem clawGraph_three_maxGeodesicGenNum : maxGeodesicGenNum (clawGraph 3) = 2 := by
  have hbounds := maxGeodesicGenNum_bounds_of_isTree (isTree_clawGraph 3) (by decide)
  have hleaves : (clawGraph 3).leaves.card = 3 := by simp [card_leaves_clawGraph]
  omega

/-- The $2$-geodesic generator number of `clawGraph 3` is `2`. -/
theorem clawGraph_three_geodesicGenNum_two : geodesicGenNum (clawGraph 3) 2 = 2 := by
  rw [← clawGraph_three_isExactEdgeGeodetic.maxGeodesicGenNum_eq]
  exact clawGraph_three_maxGeodesicGenNum

/-- Counterexample to the forward direction of the tree corollary of Guragain and Srivastava
(`arXiv:2408.05519`): `clawGraph 3` is a `4`-vertex tree with
`maxGeodesicGenNum (clawGraph 3) = (clawGraph 3).leaves.card - 1`, yet no leaf attains the global
minimum eccentricity `eccent none = 1` and three distinct leaves attain `minLeafEccent`. -/
theorem tree_corollary_forward_counterexample :
    (clawGraph 3).IsTree ∧
      3 < Fintype.card (Option (Fin 3)) ∧
      maxGeodesicGenNum (clawGraph 3) = (clawGraph 3).leaves.card - 1 ∧
      ¬ (∃! u : Option (Fin 3), u ∈ (clawGraph 3).leaves ∧
          ∀ v : Option (Fin 3), (clawGraph 3).eccent u ≤ (clawGraph 3).eccent v) ∧
      ¬ (∃! u : Option (Fin 3), u ∈ (clawGraph 3).leaves ∧
          ((clawGraph 3).eccent u).toNat = minLeafEccent (clawGraph 3)) := by
  have hleaves : (clawGraph 3).leaves.card = 3 := by simp [card_leaves_clawGraph]
  refine ⟨isTree_clawGraph 3, by decide, ?_, ?_, ?_⟩
  · rw [clawGraph_three_maxGeodesicGenNum, hleaves]
  · rintro ⟨u, ⟨hu_leaf, hu_min⟩, -⟩
    rcases u with _ | i
    · have hdeg := mem_leaves_iff.mp hu_leaf
      simp at hdeg
    · have hle := hu_min none
      rw [clawGraph_three_eccent_some i, clawGraph_three_eccent_none] at hle
      exact absurd hle (by decide)
  · rintro ⟨u, ⟨_, _⟩, hu_uniq⟩
    have h0 : (some 0 : Option (Fin 3)) ∈ (clawGraph 3).leaves ∧
        ((clawGraph 3).eccent (some 0)).toNat = minLeafEccent (clawGraph 3) :=
      ⟨mem_leaves_iff.mpr (degree_clawGraph_some 3 0),
        by simp [clawGraph_three_eccent_some 0, clawGraph_three_minLeafEccent]⟩
    have h1 : (some 1 : Option (Fin 3)) ∈ (clawGraph 3).leaves ∧
        ((clawGraph 3).eccent (some 1)).toNat = minLeafEccent (clawGraph 3) :=
      ⟨mem_leaves_iff.mpr (degree_clawGraph_some 3 1),
        by simp [clawGraph_three_eccent_some 1, clawGraph_three_minLeafEccent]⟩
    exact absurd ((hu_uniq (some 0) h0).trans (hu_uniq (some 1) h1).symm) (by decide)

private def asymSpiderRel (a b : Fin 9) : Bool :=
  (a == 0 && b == 1) || (a == 0 && b == 2) || (a == 2 && b == 3) ||
  (a == 0 && b == 4) || (a == 4 && b == 5) || (a == 0 && b == 6) ||
  (a == 6 && b == 7) || (a == 7 && b == 8)

/-- Asymmetric spider tree on `9` vertices (`0` adjacent to arms `1`, `2-3`, `4-5`, and `6-7-8`). -/
def asymSpiderTree : SimpleGraph (Fin 9) where
  Adj a b := asymSpiderRel a b || asymSpiderRel b a
  symm := ⟨fun _ _ h ↦ by rw [Bool.or_comm]; exact h⟩
  loopless := ⟨fun a h ↦ by revert a h; decide⟩

/-- Adjacency characterization for `asymSpiderTree`. -/
@[simp, grind =]
theorem asymSpiderTree_adj (a b : Fin 9) :
    asymSpiderTree.Adj a b ↔
      ((a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 0 ∧ b = 4) ∨
        (a = 4 ∧ b = 5) ∨ (a = 0 ∧ b = 6) ∨ (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 8)) ∨
      ((b = 0 ∧ a = 1) ∨ (b = 0 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨ (b = 0 ∧ a = 4) ∨
        (b = 4 ∧ a = 5) ∨ (b = 0 ∧ a = 6) ∨ (b = 6 ∧ a = 7) ∨ (b = 7 ∧ a = 8)) := by
  change (asymSpiderRel a b || asymSpiderRel b a) = true ↔ _
  fin_cases a <;> fin_cases b <;> decide

/-- Decidability of adjacency in `asymSpiderTree`. -/
instance instDecidableRelAsymSpiderTreeAdj : DecidableRel asymSpiderTree.Adj :=
  fun a b ↦ decidable_of_iff _ (asymSpiderTree_adj a b).symm

private def asymWalkFromZero : (v : Fin 9) → asymSpiderTree.Walk 0 v
  | 0 => Walk.nil
  | 1 => Walk.cons (by simp) Walk.nil
  | 2 => Walk.cons (by simp) Walk.nil
  | 3 => Walk.cons (by simp : asymSpiderTree.Adj 0 2) (Walk.cons (by simp) Walk.nil)
  | 4 => Walk.cons (by simp) Walk.nil
  | 5 => Walk.cons (by simp : asymSpiderTree.Adj 0 4) (Walk.cons (by simp) Walk.nil)
  | 6 => Walk.cons (by simp) Walk.nil
  | 7 => Walk.cons (by simp : asymSpiderTree.Adj 0 6) (Walk.cons (by simp) Walk.nil)
  | 8 => Walk.cons (by simp : asymSpiderTree.Adj 0 6)
      (Walk.cons (by simp : asymSpiderTree.Adj 6 7) (Walk.cons (by simp) Walk.nil))

/-- `asymSpiderTree` is connected. -/
theorem asymSpiderTree_connected : asymSpiderTree.Connected :=
  ⟨fun u v ↦ ⟨(asymWalkFromZero u).reverse.append (asymWalkFromZero v)⟩⟩

/-- `asymSpiderTree` has `8` edges. -/
theorem asymSpiderTree_edgeFinset_card : asymSpiderTree.edgeFinset.card = 8 := by
  classical
  have hsub : asymSpiderTree.edgeFinset =
      {s(0, 1), s(0, 2), s(2, 3), s(0, 4), s(4, 5), s(0, 6), s(6, 7), s(7, 8)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, asymSpiderTree_adj, Finset.mem_insert,
      Finset.mem_singleton, Sym2.eq_iff]
    fin_cases a <;> fin_cases b <;> decide
  rw [hsub]
  decide

/-- `asymSpiderTree` is a tree. -/
theorem asymSpiderTree_isTree : asymSpiderTree.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨asymSpiderTree_connected, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    asymSpiderTree_edgeFinset_card]
  decide

/-- The leaf set of `asymSpiderTree` is `{1, 3, 5, 8}`. -/
theorem asymSpiderTree_leaves : asymSpiderTree.leaves = {1, 3, 5, 8} := by
  ext v
  rw [mem_leaves_iff, ← card_neighborFinset_eq_degree]
  have hnb : asymSpiderTree.neighborFinset v =
      Finset.univ.filter (fun w : Fin 9 ↦ asymSpiderTree.Adj v w) := by
    ext w; simp [mem_neighborFinset]
  rw [hnb]
  simp only [asymSpiderTree_adj]
  fin_cases v <;> decide

private def asymArm (u : Fin 9) : ℕ :=
  match u.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 3 | 5 => 3 | _ => 4

private def asymDepth (u : Fin 9) : ℕ :=
  match u.val with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 1 | 7 => 2 | _ => 3

private def asymDist (u v : Fin 9) : ℕ :=
  if u = v then 0
  else if asymArm u = asymArm v then Int.natAbs ((asymDepth u : ℤ) - asymDepth v)
  else asymDepth u + asymDepth v

private lemma asymDist_step_le :
    ∀ a b c : Fin 9, asymSpiderTree.Adj a b → asymDist a c ≤ asymDist b c + 1 := by
  intro a b c hab
  rw [asymSpiderTree_adj] at hab
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all [asymDist, asymArm, asymDepth]

private lemma asymDist_le_walk_length {u v : Fin 9} (w : asymSpiderTree.Walk u v) :
    asymDist u v ≤ w.length := by
  induction w with
  | nil => simp [asymDist]
  | @cons a b c hab q ih =>
    have hstep := asymDist_step_le a b c hab
    rw [Walk.length_cons]
    omega

private lemma asymDist_le_dist (u v : Fin 9) : asymDist u v ≤ asymSpiderTree.dist u v := by
  obtain ⟨w, hw⟩ := (asymSpiderTree_connected u v).exists_walk_length_eq_dist
  exact hw ▸ asymDist_le_walk_length w

private lemma asymSpiderTree_dist_zero_le (v : Fin 9) : asymSpiderTree.dist 0 v ≤ 3 := by
  have hlen : (asymWalkFromZero v).length ≤ 3 := by
    fin_cases v <;> simp [asymWalkFromZero]
  exact (dist_le (asymWalkFromZero v)).trans hlen

/-- Leaf `1` of `asymSpiderTree` has eccentricity `4`. -/
theorem asymSpiderTree_eccent_one : (asymSpiderTree.eccent 1).toNat = 4 := by
  refine le_antisymm ?_ ?_
  · refine eccent_toNat_le_of_forall_dist_le asymSpiderTree_connected fun v ↦ ?_
    have htri := asymSpiderTree_connected.dist_triangle (u := 1) (v := 0) (w := v)
    have hd10 : asymSpiderTree.dist 1 0 = 1 := dist_eq_one_iff_adj.mpr (by simp)
    have hd0v := asymSpiderTree_dist_zero_le v
    omega
  · refine le_eccent_toNat_of_dist asymSpiderTree_connected (v := 8) ?_
    have hlow := asymDist_le_dist 1 8
    have hd : asymDist 1 8 = 4 := by decide
    omega

/-- Leaves `3`, `5`, and `8` of `asymSpiderTree` each have eccentricity `5`. -/
theorem asymSpiderTree_eccent_other_leaves (v : Fin 9)
    (hv : v ∈ ({3, 5, 8} : Finset (Fin 9))) : (asymSpiderTree.eccent v).toNat = 5 := by
  refine le_antisymm ?_ ?_
  · refine eccent_toNat_le_of_forall_dist_le asymSpiderTree_connected fun y ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · have htri := asymSpiderTree_connected.dist_triangle (u := 3) (v := 0) (w := y)
      have hd30 : asymSpiderTree.dist 3 0 ≤ 2 := by
        rw [SimpleGraph.dist_comm]
        exact (dist_le (asymWalkFromZero 3)).trans (by simp [asymWalkFromZero])
      have hd0y := asymSpiderTree_dist_zero_le y
      omega
    · have htri := asymSpiderTree_connected.dist_triangle (u := 5) (v := 0) (w := y)
      have hd50 : asymSpiderTree.dist 5 0 ≤ 2 := by
        rw [SimpleGraph.dist_comm]
        exact (dist_le (asymWalkFromZero 5)).trans (by simp [asymWalkFromZero])
      have hd0y := asymSpiderTree_dist_zero_le y
      omega
    · by_cases hy : y ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 9))
      · have htri := asymSpiderTree_connected.dist_triangle (u := 8) (v := 0) (w := y)
        have hd80 : asymSpiderTree.dist 8 0 ≤ 3 := by
          rw [SimpleGraph.dist_comm]; exact asymSpiderTree_dist_zero_le 8
        have hd0y : asymSpiderTree.dist 0 y ≤ 2 := by
          have hlen : (asymWalkFromZero y).length ≤ 2 := by
            fin_cases y <;> simp_all [asymWalkFromZero]
          exact (dist_le (asymWalkFromZero y)).trans hlen
        omega
      · fin_cases y
        · exact absurd (by decide) hy
        · exact absurd (by decide) hy
        · exact absurd (by decide) hy
        · exact absurd (by decide) hy
        · exact absurd (by decide) hy
        · exact absurd (by decide) hy
        · change asymSpiderTree.dist 8 6 ≤ 5
          exact (dist_le (Walk.cons (by simp : asymSpiderTree.Adj 8 7)
            (Walk.cons (by simp : asymSpiderTree.Adj 7 6) Walk.nil))).trans (by simp)
        · change asymSpiderTree.dist 8 7 ≤ 5
          exact (dist_le (Walk.cons (by simp : asymSpiderTree.Adj 8 7) Walk.nil)).trans (by simp)
        · simp
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · refine le_eccent_toNat_of_dist asymSpiderTree_connected (v := 8) ?_
      have hlow := asymDist_le_dist 3 8
      have hd : asymDist 3 8 = 5 := by decide
      omega
    · refine le_eccent_toNat_of_dist asymSpiderTree_connected (v := 8) ?_
      have hlow := asymDist_le_dist 5 8
      have hd : asymDist 5 8 = 5 := by decide
      omega
    · refine le_eccent_toNat_of_dist asymSpiderTree_connected (v := 3) ?_
      have hlow := asymDist_le_dist 8 3
      have hd : asymDist 8 3 = 5 := by decide
      omega

/-- The minimum leaf eccentricity of `asymSpiderTree` is `4`. -/
theorem asymSpiderTree_minLeafEccent : minLeafEccent asymSpiderTree = 4 := by
  have hne : asymSpiderTree.leaves.Nonempty := by rw [asymSpiderTree_leaves]; simp
  obtain ⟨u, hu, hu_eq⟩ := exists_mem_leaves_eccent_toNat_eq_minLeafEccent hne
  have hle4 : minLeafEccent asymSpiderTree ≤ 4 :=
    (minLeafEccent_le_of_mem_leaves (by rw [asymSpiderTree_leaves]; simp)).trans_eq
      asymSpiderTree_eccent_one
  rw [asymSpiderTree_leaves] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · rw [← hu_eq, asymSpiderTree_eccent_one]
  · have h5 := asymSpiderTree_eccent_other_leaves 3 (by simp); omega
  · have h5 := asymSpiderTree_eccent_other_leaves 5 (by simp); omega
  · have h5 := asymSpiderTree_eccent_other_leaves 8 (by simp); omega

/-- Leaf `1` is the unique leaf of `asymSpiderTree` achieving `minLeafEccent asymSpiderTree`. -/
theorem asymSpiderTree_unique_min_leaf :
    ∃! u : Fin 9, u ∈ asymSpiderTree.leaves ∧
      (asymSpiderTree.eccent u).toNat = minLeafEccent asymSpiderTree := by
  refine ⟨1, ⟨by rw [asymSpiderTree_leaves]; simp,
    by rw [asymSpiderTree_eccent_one, asymSpiderTree_minLeafEccent]⟩, ?_⟩
  rintro u ⟨hu_leaf, hu_eq⟩
  rw [asymSpiderTree_minLeafEccent] at hu_eq
  rw [asymSpiderTree_leaves] at hu_leaf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_leaf
  rcases hu_leaf with rfl | rfl | rfl | rfl
  · rfl
  · have h5 := asymSpiderTree_eccent_other_leaves 3 (by simp); omega
  · have h5 := asymSpiderTree_eccent_other_leaves 5 (by simp); omega
  · have h5 := asymSpiderTree_eccent_other_leaves 8 (by simp); omega

private def asymWalk18 : asymSpiderTree.Walk 1 8 :=
  Walk.cons (by simp : asymSpiderTree.Adj 1 0) (Walk.cons (by simp : asymSpiderTree.Adj 0 6)
    (Walk.cons (by simp : asymSpiderTree.Adj 6 7) (Walk.cons (by simp) Walk.nil)))

private def asymWalk35 : asymSpiderTree.Walk 3 5 :=
  Walk.cons (by simp : asymSpiderTree.Adj 3 2) (Walk.cons (by simp : asymSpiderTree.Adj 2 0)
    (Walk.cons (by simp : asymSpiderTree.Adj 0 4) (Walk.cons (by simp) Walk.nil)))

private lemma asymWalk18_isKGeodesic : IsKGeodesic asymWalk18 4 := by
  rw [isKGeodesic_iff]
  refine ⟨?_, rfl⟩
  rw [Walk.isGeodesic_iff]
  have hle : asymSpiderTree.dist 1 8 ≤ 4 := dist_le asymWalk18
  have hge : 4 ≤ asymSpiderTree.dist 1 8 := by
    have hlow := asymDist_le_dist 1 8
    have hd : asymDist 1 8 = 4 := by decide
    omega
  have hlen : asymWalk18.length = 4 := rfl
  omega

private lemma asymWalk35_isKGeodesic : IsKGeodesic asymWalk35 4 := by
  rw [isKGeodesic_iff]
  refine ⟨?_, rfl⟩
  rw [Walk.isGeodesic_iff]
  have hle : asymSpiderTree.dist 3 5 ≤ 4 := dist_le asymWalk35
  have hge : 4 ≤ asymSpiderTree.dist 3 5 := by
    have hlow := asymDist_le_dist 3 5
    have hd : asymDist 3 5 = 4 := by decide
    omega
  have hlen : asymWalk35.length = 4 := rfl
  omega

/-- The maximum geodesic generator number of `asymSpiderTree` is `2`. -/
theorem asymSpiderTree_maxGeodesicGenNum : maxGeodesicGenNum asymSpiderTree = 2 := by
  have hex := isExactEdgeGeodetic_minLeafEccent_of_isTree asymSpiderTree_isTree (by decide)
  rw [asymSpiderTree_minLeafEccent] at hex
  rw [hex.maxGeodesicGenNum_eq]
  have hbounds := maxGeodesicGenNum_bounds_of_isTree asymSpiderTree_isTree (by decide)
  rw [hex.maxGeodesicGenNum_eq, asymSpiderTree_leaves] at hbounds
  have hcard4 : ({1, 3, 5, 8} : Finset (Fin 9)).card = 4 := by decide
  rw [hcard4] at hbounds
  have hle2 : geodesicGenNum asymSpiderTree 4 ≤ 2 := by
    classical
    let S : Finset asymSpiderTree.Subgraph := {asymWalk18.toSubgraph, asymWalk35.toSubgraph}
    have hcov : IsKGeodesicEdgeCover asymSpiderTree 4 (S : Set asymSpiderTree.Subgraph) := by
      rw [isKGeodesicEdgeCover_iff]
      refine ⟨fun H hH ↦ ?_, fun e he ↦ ?_⟩
      · simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hH
        rw [isKGeodesicSubgraph_iff]
        rcases hH with rfl | rfl
        · exact ⟨1, 8, asymWalk18, asymWalk18_isKGeodesic, rfl⟩
        · exact ⟨3, 5, asymWalk35, asymWalk35_isKGeodesic, rfl⟩
      · induction e using Sym2.ind with | _ a b =>
        rw [mem_edgeSet, asymSpiderTree_adj] at he
        have hmem : s(a, b) ∈ asymWalk18.edges ∨ s(a, b) ∈ asymWalk35.edges := by
          rcases he with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          all_goals simp [asymWalk18, asymWalk35]
        rcases hmem with h18 | h35
        · exact ⟨asymWalk18.toSubgraph, by simp [S], asymWalk18.mem_edges_toSubgraph.mpr h18⟩
        · exact ⟨asymWalk35.toSubgraph, by simp [S], asymWalk35.mem_edges_toSubgraph.mpr h35⟩
    exact (geodesicGenNum_le_of_isKGeodesicEdgeCover hcov).trans Finset.card_le_two
  omega

/-- Counterexample to the backward direction of the tree corollary of Guragain and Srivastava
(`arXiv:2408.05519`): `asymSpiderTree` is a `9`-vertex tree with a unique leaf (`1`) achieving
`minLeafEccent`, yet `maxGeodesicGenNum asymSpiderTree = 2 ≠ 3 = asymSpiderTree.leaves.card - 1`. -/
theorem tree_corollary_backward_counterexample :
    asymSpiderTree.IsTree ∧
      3 < Fintype.card (Fin 9) ∧
      (∃! u : Fin 9, u ∈ asymSpiderTree.leaves ∧
        (asymSpiderTree.eccent u).toNat = minLeafEccent asymSpiderTree) ∧
      maxGeodesicGenNum asymSpiderTree ≠ asymSpiderTree.leaves.card - 1 := by
  refine ⟨asymSpiderTree_isTree, by decide, asymSpiderTree_unique_min_leaf, ?_⟩
  rw [asymSpiderTree_maxGeodesicGenNum, asymSpiderTree_leaves]
  decide

end TreeCorollary

/-! ### 2. Counterexample to the Vertex-vs-Generator Forward Direction -/

section VertexVsGenerator

/-- Local decidability of adjacency in `completeBipartiteGraph (Fin 4) (Fin 4)`. -/
local instance instDecidableRelCompleteBipartiteFin4Adj :
    DecidableRel (completeBipartiteGraph (Fin 4) (Fin 4)).Adj := fun x y ↦
  match x, y with
  | Sum.inl _, Sum.inr _ => isTrue (by simp)
  | Sum.inr _, Sum.inl _ => isTrue (by simp)
  | Sum.inl _, Sum.inl _ => isFalse (by simp)
  | Sum.inr _, Sum.inr _ => isFalse (by simp)

/-- Counterexample to the forward direction of the vertex-vs-generator characterization of
Guragain and Srivastava (`arXiv:2408.05519`): $K_{4,4}$ (`completeBipartiteGraph (Fin 4) (Fin 4)`)
is connected with `16 ≥ 2` edges and `[2]`-edge geodetic, yet
`maxGeodesicGenNum (completeBipartiteGraph (Fin 4) (Fin 4)) = 8 = Fintype.card (Fin 4 ⊕ Fin 4)`. -/
theorem vertex_vs_generator_forward_counterexample :
    (completeBipartiteGraph (Fin 4) (Fin 4)).Connected ∧
      2 ≤ (completeBipartiteGraph (Fin 4) (Fin 4)).edgeFinset.card ∧
      IsExactEdgeGeodetic (completeBipartiteGraph (Fin 4) (Fin 4)) 2 ∧
      ¬ (maxGeodesicGenNum (completeBipartiteGraph (Fin 4) (Fin 4)) <
          Fintype.card (Fin 4 ⊕ Fin 4)) := by
  have hconn : (completeBipartiteGraph (Fin 4) (Fin 4)).Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have hreach0 : ∀ z : Fin 4 ⊕ Fin 4,
        (completeBipartiteGraph (Fin 4) (Fin 4)).Reachable (Sum.inl 0) z := by
      rintro (i | j)
      · exact (Adj.reachable (by simp : (completeBipartiteGraph (Fin 4) (Fin 4)).Adj
            (Sum.inl 0) (Sum.inr 0))).trans
          (Adj.reachable (by simp : (completeBipartiteGraph (Fin 4) (Fin 4)).Adj
            (Sum.inr 0) (Sum.inl i)))
      · exact Adj.reachable (by simp : (completeBipartiteGraph (Fin 4) (Fin 4)).Adj
          (Sum.inl 0) (Sum.inr j))
    exact (hreach0 x).symm.trans (hreach0 y)
  have hE : 2 ≤ (completeBipartiteGraph (Fin 4) (Fin 4)).edgeFinset.card := by
    have hsub : ({s(Sum.inl 0, Sum.inr 0), s(Sum.inl 0, Sum.inr 1)} :
        Finset (Sym2 (Fin 4 ⊕ Fin 4))) ⊆ (completeBipartiteGraph (Fin 4) (Fin 4)).edgeFinset := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> rw [mem_edgeFinset, mem_edgeSet] <;> simp
    have hpair : ({s(Sum.inl 0, Sum.inr 0), s(Sum.inl 0, Sum.inr 1)} :
        Finset (Sym2 (Fin 4 ⊕ Fin 4))).card = 2 := by
      refine Finset.card_pair fun h ↦ ?_
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (Sum.inr.inj h2) (by decide)
      · exact Sum.inl_ne_inr h1
    exact hpair ▸ Finset.card_le_card hsub
  have hex : IsExactEdgeGeodetic (completeBipartiteGraph (Fin 4) (Fin 4)) 2 :=
    isExactEdgeGeodetic_completeBipartiteGraph_fin (by decide) (by decide) (by decide)
  have hgen : maxGeodesicGenNum (completeBipartiteGraph (Fin 4) (Fin 4)) = 8 := by
    have h := maxGeodesicGenNum_completeBipartiteGraph_fin (n := 4) (m := 4)
      (by decide) (by decide) (by decide)
    omega
  have hcard : Fintype.card (Fin 4 ⊕ Fin 4) = 8 := by decide
  refine ⟨hconn, hE, hex, ?_⟩
  omega

end VertexVsGenerator

/-! ### 3. Counterexamples to Cartesian Product Exactness -/

section CartesianProductErrata

/-- Graph on `3` vertices with a single edge `s(0, 1)` and isolated vertex `2`. -/
def twoPlusIsolated : SimpleGraph (Fin 3) where
  Adj a b := (a == 0 && b == 1) || (a == 1 && b == 0)
  symm := ⟨fun a b h ↦ by revert a b h; decide⟩
  loopless := ⟨fun a h ↦ by revert a h; decide⟩

/-- Adjacency characterization for `twoPlusIsolated`. -/
@[simp, grind =]
theorem twoPlusIsolated_adj (a b : Fin 3) :
    twoPlusIsolated.Adj a b ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  change ((a == 0 && b == 1) || (a == 1 && b == 0)) = true ↔ _
  fin_cases a <;> fin_cases b <;> decide

/-- Decidability of adjacency in `twoPlusIsolated`. -/
instance instDecidableRelTwoPlusIsolatedAdj : DecidableRel twoPlusIsolated.Adj :=
  fun a b ↦ decidable_of_iff _ (twoPlusIsolated_adj a b).symm

/-- `twoPlusIsolated` is `[1]`-edge geodetic. -/
theorem isExactEdgeGeodetic_twoPlusIsolated : IsExactEdgeGeodetic twoPlusIsolated 1 := by
  rw [isExactEdgeGeodetic_iff]
  refine ⟨isEdgeGeodetic_one twoPlusIsolated, fun h2 ↦ ?_⟩
  rw [isEdgeGeodetic_iff] at h2
  obtain ⟨u, v, p, hp, _⟩ := h2 s(0, 1) (by decide)
  obtain ⟨w, huw, hwy, hne, _, _⟩ := isKGeodesic_two_walk_cases hp
  rw [twoPlusIsolated_adj] at huw hwy
  fin_cases u <;> fin_cases w <;> fin_cases v <;> simp_all

/-- `pathGraph 2` ($K_2$) is `[1]`-edge geodetic. -/
theorem isExactEdgeGeodetic_pathGraph_two : IsExactEdgeGeodetic (pathGraph 2) 1 := by
  rw [isExactEdgeGeodetic_iff]
  exact ⟨isEdgeGeodetic_one (pathGraph 2),
    not_isEdgeGeodetic_of_card_le ⟨s(0, 1), by decide⟩ (by decide)⟩

/-- Counterexample showing that Cartesian products of `[1]`-edge geodetic graphs need not be
`2`-edge geodetic when one factor has an isolated vertex (`twoPlusIsolated □ pathGraph 2`). -/
theorem cartesian_product_isolated_counterexample :
    IsExactEdgeGeodetic twoPlusIsolated 1 ∧
      IsExactEdgeGeodetic (pathGraph 2) 1 ∧
      ¬ IsEdgeGeodetic (twoPlusIsolated □ pathGraph 2) 2 ∧
      ¬ IsExactEdgeGeodetic (twoPlusIsolated □ pathGraph 2) (1 + 1) := by
  have hnot2 : ¬ IsEdgeGeodetic (twoPlusIsolated □ pathGraph 2) 2 := by
    intro h2
    rw [isEdgeGeodetic_iff] at h2
    have he : s((2, 0), (2, 1)) ∈ (twoPlusIsolated □ pathGraph 2).edgeSet := by
      rw [mem_edgeSet, boxProd_adj]; exact Or.inr ⟨by decide, rfl⟩
    obtain ⟨x, y, P, hP, hedP⟩ := h2 _ he
    obtain ⟨z, hxz, hzy, _, _, rfl⟩ := isKGeodesic_two_walk_cases hP
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hedP
    have hz1 : z.1 = 2 := by
      rcases hedP with h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hno_iso : ∀ u : Fin 3, ¬ twoPlusIsolated.Adj u 2 := by decide
    have hx1 : x.1 = 2 := by
      rcases boxProd_adj.mp hxz with ⟨hadj, _⟩ | ⟨_, hfst⟩
      · exact absurd (hz1 ▸ hadj) (hno_iso x.1)
      · exact hfst.trans hz1
    have hy1 : y.1 = 2 := by
      rcases boxProd_adj.mp hzy with ⟨hadj, _⟩ | ⟨_, hfst⟩
      · exact absurd (hz1 ▸ hadj.symm) (hno_iso y.1)
      · exact hfst.symm.trans hz1
    have hsupp := hP.isPath.support_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hsupp
    have hxz2 : x.2 ≠ z.2 := fun h ↦ hsupp.1.1 (Prod.ext (hx1.trans hz1.symm) h)
    have hxy2 : x.2 ≠ y.2 := fun h ↦ hsupp.1.2 (Prod.ext (hx1.trans hy1.symm) h)
    have hzy2 : z.2 ≠ y.2 := fun h ↦ hsupp.2 (Prod.ext (hz1.trans hy1.symm) h)
    omega
  exact ⟨isExactEdgeGeodetic_twoPlusIsolated, isExactEdgeGeodetic_pathGraph_two, hnot2,
    fun hex ↦ hnot2 hex.isEdgeGeodetic⟩

private def pawRel (a b : Fin 4) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 0 && b == 2) || (a == 2 && b == 3)

/-- The `4`-vertex paw graph (triangle `0-1-2` with pendant edge `2-3`). -/
def pawGraph : SimpleGraph (Fin 4) where
  Adj a b := pawRel a b || pawRel b a
  symm := ⟨fun _ _ h ↦ by rw [Bool.or_comm]; exact h⟩
  loopless := ⟨fun a h ↦ by revert a h; decide⟩

/-- Adjacency characterization for `pawGraph`. -/
@[simp, grind =]
theorem pawGraph_adj (a b : Fin 4) :
    pawGraph.Adj a b ↔
      ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3)) ∨
      ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 0 ∧ a = 2) ∨ (b = 2 ∧ a = 3)) := by
  change (pawRel a b || pawRel b a) = true ↔ _
  fin_cases a <;> fin_cases b <;> decide

/-- Decidability of adjacency in `pawGraph`. -/
instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj :=
  fun a b ↦ decidable_of_iff _ (pawGraph_adj a b).symm

/-- `pawGraph` is connected. -/
theorem pawGraph_connected : pawGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ x : Fin 4, pawGraph.Reachable 0 x := by
    intro x
    fin_cases x
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide : pawGraph.Adj 0 1)
    · exact Adj.reachable (by decide : pawGraph.Adj 0 2)
    · exact (Adj.reachable (by decide : pawGraph.Adj 0 2)).trans
        (Adj.reachable (by decide : pawGraph.Adj 2 3))
  exact (h0 u).symm.trans (h0 v)

/-- `pawGraph` has no isolated vertices. -/
theorem pawGraph_not_isIsolated (v : Fin 4) : ¬ pawGraph.IsIsolated v := by
  intro hv
  fin_cases v
  · exact hv 1 (by decide)
  · exact hv 0 (by decide)
  · exact hv 0 (by decide)
  · exact hv 2 (by decide)

/-- `pawGraph` is `[1]`-edge geodetic. -/
theorem isExactEdgeGeodetic_pawGraph : IsExactEdgeGeodetic pawGraph 1 := by
  rw [isExactEdgeGeodetic_iff]
  refine ⟨isEdgeGeodetic_one pawGraph, fun h2 ↦ ?_⟩
  rw [isEdgeGeodetic_iff] at h2
  obtain ⟨a, c, p, hp, hep⟩ := h2 s(0, 1) (by decide)
  obtain ⟨b, hab, hbc, hne, hnot, rfl⟩ := isKGeodesic_two_walk_cases hp
  have hno : ∀ a b c : Fin 4, pawGraph.Adj a b → pawGraph.Adj b c → a ≠ c → ¬ pawGraph.Adj a c →
      s(a, b) ≠ s(0, 1) ∧ s(b, c) ≠ s(0, 1) := by decide
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hep
  rcases hep with heq | heq
  · exact (hno a b c hab hbc hne hnot).1 heq.symm
  · exact (hno a b c hab hbc hne hnot).2 heq.symm

private lemma pawGraph_exists_two_geodesic_support (v : Fin 4) :
    ∃ (c d : Fin 4) (q : pawGraph.Walk c d), IsKGeodesic q 2 ∧ v ∈ q.support := by
  let w023 : pawGraph.Walk 0 3 :=
    Walk.cons (by decide : pawGraph.Adj 0 2) (Walk.cons (by decide : pawGraph.Adj 2 3) Walk.nil)
  let w123 : pawGraph.Walk 1 3 :=
    Walk.cons (by decide : pawGraph.Adj 1 2) (Walk.cons (by decide : pawGraph.Adj 2 3) Walk.nil)
  have hw023 : IsKGeodesic w023 2 :=
    isKGeodesic_two_of_adj (by decide) (by decide) (by decide) (by decide)
  have hw123 : IsKGeodesic w123 2 :=
    isKGeodesic_two_of_adj (by decide) (by decide) (by decide) (by decide)
  fin_cases v
  · exact ⟨0, 3, w023, hw023, by simp [w023]⟩
  · exact ⟨1, 3, w123, hw123, by simp [w123]⟩
  · exact ⟨0, 3, w023, hw023, by simp [w023]⟩
  · exact ⟨0, 3, w023, hw023, by simp [w023]⟩

private lemma length_boxProdRight {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {c d : W} (q : H.Walk c d) (u : V) : (q.boxProdRight G u).length = q.length :=
  Walk.length_map _ _

private lemma boxProd_insert_one_two_left {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {a b : V} (hab : G.Adj a b) {c d w : W} {q : H.Walk c d} (hq : IsKGeodesic q 2)
    (hw : w ∈ q.support) :
    ∃ (x y : V × W) (r : (G □ H).Walk x y),
      IsKGeodesic r 3 ∧ s((a, w), (b, w)) ∈ r.edges := by
  classical
  let q₁ := q.takeUntil w hw
  let q₂ := q.dropUntil w hw
  have hq_app : q₁.length + q₂.length = 2 := by
    have h := congrArg Walk.length (q.take_spec hw)
    rw [Walk.length_append, hq.length_eq] at h
    exact h
  let hstep : (G □ H).Adj (a, w) (b, w) := Or.inl ⟨hab, rfl⟩
  let r : (G □ H).Walk (a, c) (b, d) :=
    (q₁.boxProdRight G a).append (Walk.cons hstep (q₂.boxProdRight G b))
  have hr_len : r.length = 3 := by
    dsimp only [r]
    rw [Walk.length_append, Walk.length_cons, length_boxProdRight, length_boxProdRight]
    omega
  refine ⟨(a, c), (b, d), r, isKGeodesic_iff.mpr ⟨?_, hr_len⟩, ?_⟩
  · rw [Walk.isGeodesic_iff]
    have hed : (G □ H).edist (a, c) (b, d) = 3 := by
      rw [edist_boxProd]
      have hG_ed : G.edist a b = 1 := by
        rw [← hab.reachable.coe_dist_eq_edist, dist_eq_one_iff_adj.mpr hab]; rfl
      have hH_ed : H.edist c d = 2 := by
        have hreachH : H.Reachable c d := ⟨q⟩
        rw [← hreachH.coe_dist_eq_edist, hq.dist_eq]; rfl
      rw [hG_ed, hH_ed]; rfl
    have hreach : (G □ H).Reachable (a, c) (b, d) := ⟨r⟩
    rw [← hreach.coe_dist_eq_edist] at hed
    exact hr_len.trans (ENat.natCast_inj.mp hed).symm
  · dsimp only [r]
    rw [Walk.edges_append, Walk.edges_cons]
    simp

/-- `pawGraph □ pawGraph` is $3$-edge geodetic. -/
theorem isEdgeGeodetic_pawGraph_boxProd_three : IsEdgeGeodetic (pawGraph □ pawGraph) 3 := by
  rw [isEdgeGeodetic_iff]
  intro e he
  induction e using Sym2.ind with | _ x y =>
  have hxy : (pawGraph □ pawGraph).Adj x y := (pawGraph □ pawGraph).mem_edgeSet.mp he
  rcases hxy with ⟨hG, h2⟩ | ⟨hH, h1⟩
  · obtain ⟨c, d, q, hq, hxw⟩ := pawGraph_exists_two_geodesic_support x.2
    obtain ⟨z₁, z₂, r, hr, hed⟩ := boxProd_insert_one_two_left hG hq hxw
    refine ⟨z₁, z₂, r, hr, ?_⟩
    have hy : (y.1, x.2) = y := Prod.ext rfl h2
    rwa [← hy]
  · obtain ⟨c, d, q, hq, hxu⟩ := pawGraph_exists_two_geodesic_support x.1
    obtain ⟨z₁, z₂, r, hr, hed⟩ := boxProd_insert_one_two_left hH hq hxu
    refine ⟨(pawGraph.boxProdComm pawGraph) z₁, (pawGraph.boxProdComm pawGraph) z₂,
      r.map (pawGraph.boxProdComm pawGraph).toHom, hr.map_iso (pawGraph.boxProdComm pawGraph), ?_⟩
    rw [Walk.edges_map, List.mem_map]
    refine ⟨s((x.2, x.1), (y.2, x.1)), hed, ?_⟩
    have hy : (x.1, y.2) = y := Prod.ext h1 rfl
    simp [hy]

/-- Connected isolated-vertex-free counterexample to the Cartesian product exactness claim of
Guragain and Srivastava (`\label{thmcar}`, `arXiv:2408.05519`): `pawGraph` is connected, has no
isolated vertices, and is `[1]`-edge geodetic, yet `pawGraph □ pawGraph` is `3`-edge geodetic and
hence not `[1 + 1]`-edge geodetic. -/
theorem cartesian_product_connected_counterexample :
    pawGraph.Connected ∧
      (∀ v : Fin 4, ¬ pawGraph.IsIsolated v) ∧
      IsExactEdgeGeodetic pawGraph 1 ∧
      IsEdgeGeodetic (pawGraph □ pawGraph) 3 ∧
      ¬ IsExactEdgeGeodetic (pawGraph □ pawGraph) (1 + 1) :=
  ⟨pawGraph_connected, pawGraph_not_isIsolated, isExactEdgeGeodetic_pawGraph,
    isEdgeGeodetic_pawGraph_boxProd_three,
    fun hex ↦ hex.not_isEdgeGeodetic_succ isEdgeGeodetic_pawGraph_boxProd_three⟩

end CartesianProductErrata

/-! ### 4. Counterexamples to the Corona Generator Upper Bounds -/

section CoronaUpperErrata

private lemma corona_fiber_edge_two_geodesic_all_in_fiber {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {w₁ w₂ : W}
    {x y : V ⊕ (V × W)} {P : (G.corona H).Walk x y} (hP : IsKGeodesic P 2)
    (he : s(Sum.inr (u, w₁), Sum.inr (u, w₂)) ∈ P.edges) :
    ∀ e' ∈ P.edges, ∃ a b : W, e' = s(Sum.inr (u, a), Sum.inr (u, b)) := by
  obtain ⟨z, hxz, hzy, _, hnot, rfl⟩ := isKGeodesic_two_walk_cases hP
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  have hverts : ∃ a b c : W,
      x = Sum.inr (u, a) ∧ z = Sum.inr (u, b) ∧ y = Sum.inr (u, c) := by
    rcases he with heq | heq
    · have hx1 : ∃ a b : W, x = Sum.inr (u, a) ∧ z = Sum.inr (u, b) := by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨w₁, w₂, rfl, rfl⟩
        · exact ⟨w₂, w₁, rfl, rfl⟩
      obtain ⟨a, b, rfl, rfl⟩ := hx1
      rcases y with v | ⟨v, c⟩
      · rw [corona_adj_inr_inl] at hzy; subst hzy
        exact (hnot (corona_adj_inr_inl.mpr rfl)).elim
      · simp only [corona_adj_inr_inr] at hzy
        exact ⟨a, b, c, rfl, rfl, by rw [hzy.1]⟩
    · have hz1 : ∃ b c : W, z = Sum.inr (u, b) ∧ y = Sum.inr (u, c) := by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨w₁, w₂, rfl, rfl⟩
        · exact ⟨w₂, w₁, rfl, rfl⟩
      obtain ⟨b, c, rfl, rfl⟩ := hz1
      rcases x with v | ⟨v, a⟩
      · rw [corona_adj_inl_inr] at hxz; subst hxz
        exact (hnot (corona_adj_inl_inr.mpr rfl)).elim
      · simp only [corona_adj_inr_inr] at hxz
        exact ⟨a, b, c, by rw [hxz.1], rfl, rfl⟩
  obtain ⟨a, b, c, rfl, rfl, rfl⟩ := hverts
  intro e' he'
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he'
  rcases he' with rfl | rfl
  · exact ⟨a, b, rfl⟩
  · exact ⟨b, c, rfl⟩

private lemma clawGraph_three_center_spoke_unique {u : Fin 2}
    {K : ((pathGraph 2).corona (clawGraph 3)).Subgraph}
    (hK : IsKGeodesicSubgraph ((pathGraph 2).corona (clawGraph 3)) 2 K)
    (hcenter : s(Sum.inl u, Sum.inr (u, none)) ∈ K.edgeSet) :
    ∀ i : Fin 3, s(Sum.inl u, Sum.inr (u, some i)) ∉ K.edgeSet := by
  let Γ := (pathGraph 2).corona (clawGraph 3)
  rw [isKGeodesicSubgraph_iff] at hK
  obtain ⟨x, y, P, hP, rfl⟩ := hK
  obtain ⟨z, hxz, hzy, hne, hnot, rfl⟩ := isKGeodesic_two_walk_cases hP
  rw [Walk.mem_edges_toSubgraph] at hcenter
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hcenter
  have hstep : ∀ {a b c : Fin 2 ⊕ (Fin 2 × Option (Fin 3))},
      Γ.Adj a b → Γ.Adj b c → a ≠ c → ¬ Γ.Adj a c →
      s(a, b) = s(Sum.inl u, Sum.inr (u, none)) →
      ∀ i : Fin 3, s(b, c) ≠ s(Sum.inl u, Sum.inr (u, some i)) := by
    intro a b c _ hbc hne' hnot' hab i heq
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases c with v | ⟨v, w⟩
      · rw [corona_adj_inr_inl] at hbc; subst hbc; exact hne' rfl
      · simp only [Γ, corona_adj_inr_inr] at hbc; rw [hbc.1] at hnot'
        exact hnot' (corona_adj_inl_inr.mpr rfl)
    · rcases c with v | ⟨v, w⟩
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Sum.inl_ne_inr h2
        · exact Sum.inl_ne_inr h1
      · rw [corona_adj_inl_inr] at hbc; subst hbc
        rcases w with _ | j
        · exact hne' rfl
        · exact hnot' (corona_adj_inr_inr.mpr ⟨rfl, by simp⟩)
  intro i hi
  rw [Walk.mem_edges_toSubgraph] at hi
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hcenter with h | h <;> rcases hi with h' | h'
  · rcases Sym2.eq_iff.mp (h.trans h'.symm) with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact absurd (Prod.mk.inj (Sum.inr.inj h2)).2 (by simp)
    · exact Sum.inl_ne_inr h1
  · exact hstep hxz hzy hne hnot h.symm i h'.symm
  · exact hstep hzy.symm hxz.symm hne.symm (fun ha ↦ hnot ha.symm)
      (Sym2.eq_swap.trans h.symm) i (Sym2.eq_swap.trans h'.symm)
  · rcases Sym2.eq_iff.mp (h.trans h'.symm) with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact absurd (Prod.mk.inj (Sum.inr.inj h2)).2 (by simp)
    · exact Sum.inl_ne_inr h1

/-- Counterexample to part `(i)` (`|E(G)| < nm`) of the corona generator upper bound of
Guragain and Srivastava (`arXiv:2408.05519`): with `G = pathGraph 2` ($n = 2$, $|E| = 1$) and
`H = clawGraph 3` ($m = 4$, $|E| = 3$), the claimed upper bound is `9`, whereas
`10 ≤ maxGeodesicGenNum ((pathGraph 2).corona (clawGraph 3))`. -/
theorem corona_sparse_upper_counterexample :
    (∀ u : Fin 2, ¬ (pathGraph 2).IsIsolated u) ∧
      2 ≤ (clawGraph 3).edgeFinset.card ∧
      IsExactEdgeGeodetic (clawGraph 3) 2 ∧
      geodesicGenNum (clawGraph 3) 2 = 2 ∧
      (pathGraph 2).edgeFinset.card < Fintype.card (Fin 2) * Fintype.card (Option (Fin 3)) ∧
      IsExactEdgeGeodetic ((pathGraph 2).corona (clawGraph 3)) 2 ∧
      10 ≤ maxGeodesicGenNum ((pathGraph 2).corona (clawGraph 3)) ∧
      ¬ (maxGeodesicGenNum ((pathGraph 2).corona (clawGraph 3)) ≤
          geodesicGenNum (clawGraph 3) 2 * Fintype.card (Fin 2) +
            (pathGraph 2).edgeFinset.card +
            (Fintype.card (Fin 2) * Fintype.card (Option (Fin 3)) + 1) / 2) := by
  classical
  have hGiso : ∀ u : Fin 2, ¬ (pathGraph 2).IsIsolated u := fun u hu ↦ by
    fin_cases u
    · exact hu 1 (by decide)
    · exact hu 0 (by decide)
  have hHE : 2 ≤ (clawGraph 3).edgeFinset.card := by rw [card_edgeFinset_clawGraph]; decide
  have hH_exact : IsExactEdgeGeodetic (clawGraph 3) 2 := clawGraph_three_isExactEdgeGeodetic
  have hH_gen : geodesicGenNum (clawGraph 3) 2 = 2 := clawGraph_three_geodesicGenNum_two
  have hGE : (pathGraph 2).edgeFinset.card = 1 := by
    have hsub : (pathGraph 2).edgeFinset = {s(0, 1)} := by
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeFinset, Finset.mem_singleton, Sym2.eq_iff]
      fin_cases a <;> fin_cases b <;> decide
    rw [hsub, Finset.card_singleton]
  have hcor_exact : IsExactEdgeGeodetic ((pathGraph 2).corona (clawGraph 3)) 2 :=
    (isExactEdgeGeodetic_two_corona_iff_card hGiso hHE).mpr hH_exact.isEdgeGeodetic
  have h10 : 10 ≤ maxGeodesicGenNum ((pathGraph 2).corona (clawGraph 3)) := by
    rw [hcor_exact.maxGeodesicGenNum_eq]
    refine le_geodesicGenNum_of_forall_cover hcor_exact.isEdgeGeodetic fun S hS ↦ ?_
    have hS' := hS
    rw [isKGeodesicEdgeCover_iff] at hS'
    let S_H : Fin 2 → Finset ((pathGraph 2).corona (clawGraph 3)).Subgraph := fun u ↦
      S.filter fun K ↦ ∃ w₁ w₂ : Option (Fin 3), (clawGraph 3).Adj w₁ w₂ ∧
        s(Sum.inr (u, w₁), Sum.inr (u, w₂)) ∈ K.edgeSet
    let S_sp : Fin 2 → Finset ((pathGraph 2).corona (clawGraph 3)).Subgraph := fun u ↦
      S.filter fun K ↦ ∃ w : Option (Fin 3), s(Sum.inl u, Sum.inr (u, w)) ∈ K.edgeSet
    have hH_only : ∀ {u : Fin 2} {K : ((pathGraph 2).corona (clawGraph 3)).Subgraph},
        K ∈ S_H u → ∀ e ∈ K.edgeSet,
          ∃ a b : Option (Fin 3), e = s(Sum.inr (u, a), Sum.inr (u, b)) := by
      intro u K hK e heK
      obtain ⟨hKS, w₁, w₂, _, hmem⟩ := Finset.mem_filter.mp hK
      have hsub := hS'.1 K hKS
      rw [isKGeodesicSubgraph_iff] at hsub
      obtain ⟨x, y, P, hP, rfl⟩ := hsub
      rw [Walk.mem_edges_toSubgraph] at hmem heK
      exact corona_fiber_edge_two_geodesic_all_in_fiber hP hmem e heK
    have hH_card : ∀ u : Fin 2, 2 ≤ (S_H u).card := by
      intro u
      let edges_u : Finset (Sym2 (Fin 2 ⊕ (Fin 2 × Option (Fin 3)))) :=
        (Finset.univ : Finset (Fin 3)).image fun i ↦ s(Sum.inr (u, none), Sum.inr (u, some i))
      have hedges_card : edges_u.card = 3 := by
        rw [Finset.card_image_of_injective _ (fun i j h ↦ ?_), Finset.card_fin]
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Option.some.inj (Prod.mk.inj (Sum.inr.inj h2)).2
        · exact absurd (Prod.mk.inj (Sum.inr.inj h1)).2 (by simp)
      have hcov : ∀ e ∈ edges_u, ∃ K ∈ S_H u, e ∈ K.edgeSet := by
        intro e he
        rw [Finset.mem_image] at he
        obtain ⟨i, _, rfl⟩ := he
        have he_cor : s(Sum.inr (u, none), Sum.inr (u, some i)) ∈
            ((pathGraph 2).corona (clawGraph 3)).edgeSet :=
          ((pathGraph 2).corona (clawGraph 3)).mem_edgeSet.mpr
            (corona_adj_inr_inr.mpr ⟨rfl, by simp⟩)
        obtain ⟨K, hKS, heK⟩ := hS'.2 _ he_cor
        exact ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hKS, none, some i, by simp, heK⟩, heK⟩
      have hmul : edges_u.card ≤ 2 * (S_H u).card :=
        card_edges_le_two_mul_of_cover (T := S_H u)
          (fun K hK ↦ hS'.1 K (Finset.mem_filter.mp hK).1) hcov
      rw [hedges_card] at hmul
      omega
    have hsp_card : ∀ u : Fin 2, 3 ≤ (S_sp u).card := by
      intro u
      have he_c : s(Sum.inl u, Sum.inr (u, none)) ∈
          ((pathGraph 2).corona (clawGraph 3)).edgeSet :=
        ((pathGraph 2).corona (clawGraph 3)).mem_edgeSet.mpr (corona_adj_inl_inr.mpr rfl)
      obtain ⟨K₀, hK₀S, heK₀⟩ := hS'.2 _ he_c
      have hK₀_mem : K₀ ∈ S_sp u := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hK₀S, none, heK₀⟩
      have hK₀_no_leaf := clawGraph_three_center_spoke_unique (hS'.1 K₀ hK₀S) heK₀
      let S_sp' := (S_sp u).erase K₀
      let leafSpokes : Finset (Sym2 (Fin 2 ⊕ (Fin 2 × Option (Fin 3)))) :=
        (Finset.univ : Finset (Fin 3)).image fun i ↦ s(Sum.inl u, Sum.inr (u, some i))
      have hleaf_card : leafSpokes.card = 3 := by
        rw [Finset.card_image_of_injective _ (fun i j h ↦ ?_), Finset.card_fin]
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Option.some.inj (Prod.mk.inj (Sum.inr.inj h2)).2
        · exact absurd h1 Sum.inl_ne_inr
      have hcov : ∀ e ∈ leafSpokes, ∃ K ∈ S_sp', e ∈ K.edgeSet := by
        intro e he
        rw [Finset.mem_image] at he
        obtain ⟨i, _, rfl⟩ := he
        have he_cor : s(Sum.inl u, Sum.inr (u, some i)) ∈
            ((pathGraph 2).corona (clawGraph 3)).edgeSet :=
          ((pathGraph 2).corona (clawGraph 3)).mem_edgeSet.mpr (corona_adj_inl_inr.mpr rfl)
        obtain ⟨K, hKS, heK⟩ := hS'.2 _ he_cor
        have hKne : K ≠ K₀ := fun h ↦ hK₀_no_leaf i (h ▸ heK)
        exact ⟨K, Finset.mem_erase.mpr
          ⟨hKne, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hKS, some i, heK⟩⟩, heK⟩
      have hmul : leafSpokes.card ≤ 2 * S_sp'.card :=
        card_edges_le_two_mul_of_cover (T := S_sp')
          (fun K hK ↦ hS'.1 K (Finset.mem_filter.mp (Finset.mem_erase.mp hK).2).1) hcov
      have hcard_er : S_sp'.card + 1 = (S_sp u).card := Finset.card_erase_add_one hK₀_mem
      rw [hleaf_card] at hmul
      omega
    have hdisj_HH : Disjoint (S_H 0) (S_H 1) := by
      rw [Finset.disjoint_left]
      intro K hK0 hK1
      obtain ⟨_, w₁, w₂, _, hmem⟩ := Finset.mem_filter.mp hK1
      obtain ⟨a, b, heq⟩ := hH_only hK0 _ hmem
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact absurd (Prod.mk.inj (Sum.inr.inj h1)).1 (by decide)
    have hdisj_Hsp : ∀ u v : Fin 2, Disjoint (S_H u) (S_sp v) := by
      intro u v
      rw [Finset.disjoint_left]
      intro K hKH hKsp
      obtain ⟨_, w, hmem⟩ := Finset.mem_filter.mp hKsp
      obtain ⟨a, b, heq⟩ := hH_only hKH _ hmem
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inl_ne_inr h1
    have hdisj_spsp : Disjoint (S_sp 0) (S_sp 1) := by
      rw [Finset.disjoint_left]
      intro K hK0 hK1
      obtain ⟨hKS, w₀, hmem0⟩ := Finset.mem_filter.mp hK0
      obtain ⟨_, w₁, hmem1⟩ := Finset.mem_filter.mp hK1
      have hsub := hS'.1 K hKS
      rw [isKGeodesicSubgraph_iff] at hsub
      obtain ⟨x, y, P, hP, rfl⟩ := hsub
      obtain ⟨z, _, _, _, _, rfl⟩ := isKGeodesic_two_walk_cases hP
      rw [Walk.mem_edges_toSubgraph] at hmem0 hmem1
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem0 hmem1
      have hz0 : z = Sum.inl 0 ∨ z = Sum.inr (0, w₀) := by
        rcases hmem0 with h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hz1 : z = Sum.inl 1 ∨ z = Sum.inr (1, w₁) := by
        rcases hmem1 with h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      rcases hz0 with h | h <;> rcases hz1 with h' | h'
      · exact absurd (Sum.inl.inj (h.symm.trans h')) (by decide)
      · exact Sum.inl_ne_inr (h.symm.trans h')
      · exact Sum.inr_ne_inl (h.symm.trans h')
      · exact absurd (Prod.mk.inj (Sum.inr.inj (h.symm.trans h'))).1 (by decide)
    have hU : S_H 0 ∪ S_H 1 ∪ S_sp 0 ∪ S_sp 1 ⊆ S := by
      refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_
      all_goals exact Finset.filter_subset _ _
    have hcard_union : (S_H 0).card + (S_H 1).card + (S_sp 0).card + (S_sp 1).card ≤ S.card := by
      have d12_3 : Disjoint (S_H 0 ∪ S_H 1) (S_sp 0) :=
        Finset.disjoint_union_left.mpr ⟨hdisj_Hsp 0 0, hdisj_Hsp 1 0⟩
      have d123_4 : Disjoint (S_H 0 ∪ S_H 1 ∪ S_sp 0) (S_sp 1) :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hdisj_Hsp 0 1, hdisj_Hsp 1 1⟩, hdisj_spsp⟩
      calc (S_H 0).card + (S_H 1).card + (S_sp 0).card + (S_sp 1).card
          = (S_H 0 ∪ S_H 1 ∪ S_sp 0 ∪ S_sp 1).card := by
            rw [Finset.card_union_of_disjoint d123_4, Finset.card_union_of_disjoint d12_3,
              Finset.card_union_of_disjoint hdisj_HH]
        _ ≤ S.card := Finset.card_le_card hU
    have := hH_card 0; have := hH_card 1; have := hsp_card 0; have := hsp_card 1
    omega
  refine ⟨hGiso, hHE, hH_exact, hH_gen, ?_, hcor_exact, h10, ?_⟩
  · rw [hGE]; decide
  · have h9 : geodesicGenNum (clawGraph 3) 2 * Fintype.card (Fin 2) +
        (pathGraph 2).edgeFinset.card +
        (Fintype.card (Fin 2) * Fintype.card (Option (Fin 3)) + 1) / 2 = 9 := by
      rw [hH_gen, hGE]; decide
    omega

private def cliquePlusLeaf8Rel (a b : Fin 9) : Bool :=
  (a != b && 1 ≤ a.val && 1 ≤ b.val) || (a == 0 && b == 1)

/-- Graph on `9` vertices consisting of a `K_8` clique on `{1, ..., 8}` together with pendant
edge `s(0, 1)`. -/
def cliquePlusLeaf8 : SimpleGraph (Fin 9) where
  Adj a b := cliquePlusLeaf8Rel a b || cliquePlusLeaf8Rel b a
  symm := ⟨fun _ _ h ↦ by rw [Bool.or_comm]; exact h⟩
  loopless := ⟨fun a h ↦ by revert a h; decide⟩

/-- Adjacency characterization for `cliquePlusLeaf8`. -/
@[simp, grind =]
theorem cliquePlusLeaf8_adj (a b : Fin 9) :
    cliquePlusLeaf8.Adj a b ↔
      (a ≠ b ∧ 1 ≤ a.val ∧ 1 ≤ b.val) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  change (cliquePlusLeaf8Rel a b || cliquePlusLeaf8Rel b a) = true ↔ _
  fin_cases a <;> fin_cases b <;> decide

/-- Decidability of adjacency in `cliquePlusLeaf8`. -/
instance instDecidableRelCliquePlusLeaf8Adj : DecidableRel cliquePlusLeaf8.Adj :=
  fun a b ↦ decidable_of_iff _ (cliquePlusLeaf8_adj a b).symm

/-- `cliquePlusLeaf8` has no isolated vertices. -/
theorem cliquePlusLeaf8_not_isIsolated (u : Fin 9) : ¬ cliquePlusLeaf8.IsIsolated u := by
  intro hu
  fin_cases u
  · exact hu 1 (by decide)
  · exact hu 0 (by decide)
  all_goals exact hu 1 (by decide)

/-- `cliquePlusLeaf8` has `29` edges (`28` edges in `K_8` plus `s(0, 1)`). -/
theorem cliquePlusLeaf8_card_edgeFinset : cliquePlusLeaf8.edgeFinset.card = 29 := by
  classical
  let f : Fin 9 × Fin 9 → Sym2 (Fin 9) := fun p ↦ s(p.1, p.2)
  let pairs : Finset (Fin 9 × Fin 9) :=
    Finset.univ.filter fun p : Fin 9 × Fin 9 ↦ p.1.val < p.2.val ∧ cliquePlusLeaf8.Adj p.1 p.2
  have himg : pairs.image f = cliquePlusLeaf8.edgeFinset := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeFinset,
      mem_edgeSet, Prod.exists, f, pairs, Sym2.eq_iff]
    constructor
    · rintro ⟨x, y, ⟨_, hxy⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hxy
      · exact hxy.symm
    · intro hab
      have hne : a.val ≠ b.val := fun h ↦ hab.ne (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨a, b, ⟨hlt, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨b, a, ⟨hlt, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hinj : Set.InjOn f (pairs : Set (Fin 9 × Fin 9)) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, pairs] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · dsimp only at h₁ h₂; omega
  rw [← himg, Finset.card_image_of_injOn hinj]
  decide

private lemma cliquePlusLeaf8_K8_edge_unique {a b : Fin 9}
    (ha : 1 ≤ a.val) (hb : 1 ≤ b.val)
    {K : (cliquePlusLeaf8.corona (pathGraph 3)).Subgraph}
    (hK : IsKGeodesicSubgraph (cliquePlusLeaf8.corona (pathGraph 3)) 2 K)
    (heK : s(Sum.inl a, Sum.inl b) ∈ K.edgeSet) :
    (∀ c d : Fin 9, 1 ≤ c.val → 1 ≤ d.val →
      (s(Sum.inl c, Sum.inl d) : Sym2 (Fin 9 ⊕ (Fin 9 × Fin 3))) ∈ K.edgeSet →
      (s(Sum.inl c, Sum.inl d) : Sym2 (Fin 9 ⊕ (Fin 9 × Fin 3))) = s(Sum.inl a, Sum.inl b)) ∧
    (∀ w : Fin 3, s(Sum.inl 0, Sum.inr (0, w)) ∉ K.edgeSet) := by
  let Γ := cliquePlusLeaf8.corona (pathGraph 3)
  rw [isKGeodesicSubgraph_iff] at hK
  obtain ⟨x, y, P, hP, rfl⟩ := hK
  obtain ⟨z, hxz, hzy, hne, hnot, rfl⟩ := isKGeodesic_two_walk_cases hP
  rw [Walk.mem_edges_toSubgraph] at heK
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at heK
  have hstep : ∀ {p q r : Fin 9 ⊕ (Fin 9 × Fin 3)},
      Γ.Adj p q → Γ.Adj q r → p ≠ r → ¬ Γ.Adj p r →
      s(p, q) = s(Sum.inl a, Sum.inl b) →
      (∀ c d : Fin 9, 1 ≤ c.val → 1 ≤ d.val →
        s(q, r) ≠ (s(Sum.inl c, Sum.inl d) : Sym2 (Fin 9 ⊕ (Fin 9 × Fin 3)))) ∧
      (∀ w : Fin 3, s(q, r) ≠ s(Sum.inl 0, Sum.inr (0, w))) := by
    intro p q r _ _ hne' hnot' hpq
    have hq_pos : ∃ q₀ : Fin 9, q = Sum.inl q₀ ∧ 1 ≤ q₀.val := by
      rcases Sym2.eq_iff.mp hpq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨b, rfl, hb⟩
      · exact ⟨a, rfl, ha⟩
    have hp_pos : ∃ p₀ : Fin 9, p = Sum.inl p₀ ∧ 1 ≤ p₀.val := by
      rcases Sym2.eq_iff.mp hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨a, rfl, ha⟩
      · exact ⟨b, rfl, hb⟩
    obtain ⟨q₀, rfl, hq₀⟩ := hq_pos
    obtain ⟨p₀, rfl, hp₀⟩ := hp_pos
    refine ⟨fun c d hc hd heq ↦ ?_, fun w heq ↦ ?_⟩
    · have hr_pos : ∃ r₀ : Fin 9, r = Sum.inl r₀ ∧ 1 ≤ r₀.val := by
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          [exact ⟨d, rfl, hd⟩; exact ⟨c, rfl, hc⟩]
      obtain ⟨r₀, rfl, hr₀⟩ := hr_pos
      exact hnot' (corona_adj_inl_inl.mpr
        ((cliquePlusLeaf8_adj p₀ r₀).mpr (Or.inl ⟨fun h ↦ hne' (congrArg Sum.inl h), hp₀, hr₀⟩)))
    · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := Sum.inl.inj h1; omega
      · exact Sum.inl_ne_inr h1
  constructor
  · intro c d hc hd he_cd
    rw [Walk.mem_edges_toSubgraph] at he_cd
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he_cd
    rcases heK with h | h <;> rcases he_cd with h' | h'
    · exact h'.trans h.symm
    · exact ((hstep hxz hzy hne hnot h.symm).1 c d hc hd h'.symm).elim
    · exact ((hstep hzy.symm hxz.symm hne.symm (fun ha' ↦ hnot ha'.symm)
        (Sym2.eq_swap.trans h.symm)).1 c d hc hd (Sym2.eq_swap.trans h'.symm)).elim
    · exact h'.trans h.symm
  · intro w hw
    rw [Walk.mem_edges_toSubgraph] at hw
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases heK with h | h <;> rcases hw with h' | h'
    · rcases Sym2.eq_iff.mp (h.trans h'.symm) with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Sum.inl_ne_inr h2
      · exact Sum.inl_ne_inr h1
    · exact (hstep hxz hzy hne hnot h.symm).2 w h'.symm
    · exact (hstep hzy.symm hxz.symm hne.symm (fun ha' ↦ hnot ha'.symm)
        (Sym2.eq_swap.trans h.symm)).2 w (Sym2.eq_swap.trans h'.symm)
    · rcases Sym2.eq_iff.mp (h.trans h'.symm) with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Sum.inl_ne_inr h2
      · exact Sum.inl_ne_inr h1

/-- Counterexample to part `(ii)` (`|E(G)| ≥ nm`) of the corona generator upper bound of
Guragain and Srivastava (`arXiv:2408.05519`): with `G = cliquePlusLeaf8` ($n = 9$, $|E| = 29$) and
`H = pathGraph 3` ($m = 3$, $|E| = 2$), the claimed upper bound is `38`, whereas
`39 ≤ maxGeodesicGenNum (cliquePlusLeaf8.corona (pathGraph 3))`. -/
theorem corona_dense_upper_counterexample :
    (∀ u : Fin 9, ¬ cliquePlusLeaf8.IsIsolated u) ∧
      2 ≤ (pathGraph 3).edgeFinset.card ∧
      IsExactEdgeGeodetic (pathGraph 3) 2 ∧
      geodesicGenNum (pathGraph 3) 2 = 1 ∧
      Fintype.card (Fin 9) * Fintype.card (Fin 3) ≤ cliquePlusLeaf8.edgeFinset.card ∧
      IsExactEdgeGeodetic (cliquePlusLeaf8.corona (pathGraph 3)) 2 ∧
      39 ≤ maxGeodesicGenNum (cliquePlusLeaf8.corona (pathGraph 3)) ∧
      ¬ (maxGeodesicGenNum (cliquePlusLeaf8.corona (pathGraph 3)) ≤
          geodesicGenNum (pathGraph 3) 2 * Fintype.card (Fin 9) +
            cliquePlusLeaf8.edgeFinset.card) := by
  classical
  have hGiso : ∀ u : Fin 9, ¬ cliquePlusLeaf8.IsIsolated u := cliquePlusLeaf8_not_isIsolated
  have hHE : 2 ≤ (pathGraph 3).edgeFinset.card := by
    have hsub : ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))) ⊆ (pathGraph 3).edgeFinset := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> rw [mem_edgeFinset, mem_edgeSet] <;> decide
    have hpair : ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))).card = 2 := by
      refine Finset.card_pair fun h ↦ ?_
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
    exact hpair ▸ Finset.card_le_card hsub
  have hH_exact : IsExactEdgeGeodetic (pathGraph 3) 2 := isExactEdgeGeodetic_pathGraph_three
  have hH_gen : geodesicGenNum (pathGraph 3) 2 = 1 := geodesicGenNum_pathGraph_three
  have hGE : cliquePlusLeaf8.edgeFinset.card = 29 := cliquePlusLeaf8_card_edgeFinset
  have hcor_exact : IsExactEdgeGeodetic (cliquePlusLeaf8.corona (pathGraph 3)) 2 :=
    (isExactEdgeGeodetic_two_corona_iff_card hGiso hHE).mpr hH_exact.isEdgeGeodetic
  have h39 : 39 ≤ maxGeodesicGenNum (cliquePlusLeaf8.corona (pathGraph 3)) := by
    rw [hcor_exact.maxGeodesicGenNum_eq]
    refine le_geodesicGenNum_of_forall_cover hcor_exact.isEdgeGeodetic fun S hS ↦ ?_
    have hS' := hS; rw [isKGeodesicEdgeCover_iff] at hS'
    let S_H : Fin 9 → Finset (cliquePlusLeaf8.corona (pathGraph 3)).Subgraph := fun u ↦
      S.filter fun K ↦ ∃ w₁ w₂ : Fin 3, (pathGraph 3).Adj w₁ w₂ ∧
        s(Sum.inr (u, w₁), Sum.inr (u, w₂)) ∈ K.edgeSet
    let S_K8 : Finset (cliquePlusLeaf8.corona (pathGraph 3)).Subgraph :=
      S.filter fun K ↦ ∃ a b : Fin 9, 1 ≤ a.val ∧ 1 ≤ b.val ∧ a ≠ b ∧
        s(Sum.inl a, Sum.inl b) ∈ K.edgeSet
    let S_sp0 : Finset (cliquePlusLeaf8.corona (pathGraph 3)).Subgraph :=
      S.filter fun K ↦ ∃ w : Fin 3, s(Sum.inl 0, Sum.inr (0, w)) ∈ K.edgeSet
    have hH_only : ∀ {u : Fin 9} {K : (cliquePlusLeaf8.corona (pathGraph 3)).Subgraph},
        K ∈ S_H u → ∀ e ∈ K.edgeSet, ∃ a b : Fin 3, e = s(Sum.inr (u, a), Sum.inr (u, b)) := by
      intro u K hK e heK
      obtain ⟨hKS, w₁, w₂, _, hmem⟩ := Finset.mem_filter.mp hK
      have hsub := hS'.1 K hKS; rw [isKGeodesicSubgraph_iff] at hsub
      obtain ⟨x, y, P, hP, rfl⟩ := hsub
      rw [Walk.mem_edges_toSubgraph] at hmem heK
      exact corona_fiber_edge_two_geodesic_all_in_fiber hP hmem e heK
    have hSH_ne : ∀ u : Fin 9, 1 ≤ (S_H u).card := fun u ↦ by
      have h01 : (pathGraph 3).Adj 0 1 := by decide
      have he_cor : s(Sum.inr (u, 0), Sum.inr (u, 1)) ∈
          (cliquePlusLeaf8.corona (pathGraph 3)).edgeSet :=
        (cliquePlusLeaf8.corona (pathGraph 3)).mem_edgeSet.mpr
          (corona_adj_inr_inr.mpr ⟨rfl, h01⟩)
      obtain ⟨K, hKS, heK⟩ := hS'.2 _ he_cor
      exact Finset.card_pos.mpr
        ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hKS, 0, 1, h01, heK⟩⟩
    have hSH_disj : ∀ u v : Fin 9, u ≠ v → Disjoint (S_H u) (S_H v) := by
      intro u v huv; rw [Finset.disjoint_left]
      intro K hKu hKv
      obtain ⟨_, w₁, w₂, _, hmem⟩ := Finset.mem_filter.mp hKv
      obtain ⟨a, b, heq⟩ := hH_only hKu _ hmem
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact huv (Prod.mk.inj (Sum.inr.inj h1)).1.symm
    have hK8_card : 28 ≤ S_K8.card := by
      let k8Pairs : Finset (Fin 9 × Fin 9) :=
        Finset.univ.filter fun p : Fin 9 × Fin 9 ↦ 1 ≤ p.1.val ∧ 1 ≤ p.2.val ∧ p.1.val < p.2.val
      have hk8_pairs_card : k8Pairs.card = 28 := by decide
      let k8Edges : Finset (Sym2 (Fin 9 ⊕ (Fin 9 × Fin 3))) :=
        k8Pairs.image fun p ↦ s(Sum.inl p.1, Sum.inl p.2)
      have hk8_inj : Set.InjOn (fun p : Fin 9 × Fin 9 ↦
          (s(Sum.inl p.1, Sum.inl p.2) : Sym2 (Fin 9 ⊕ (Fin 9 × Fin 3))))
          (k8Pairs : Set (Fin 9 × Fin 9)) := by
        rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, k8Pairs] at h₁ h₂
        have hlt₁ : a₁.val < b₁.val := h₁.2.2
        have hlt₂ : a₂.val < b₂.val := h₂.2.2
        rcases Sym2.eq_iff.mp heq with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · exact Prod.ext (Sum.inl.inj hA) (Sum.inl.inj hB)
        · have hA' : a₁ = b₂ := Sum.inl.inj hA
          have hB' : b₁ = a₂ := Sum.inl.inj hB
          subst hA' hB'
          omega
      have hk8_sub : k8Edges ⊆ S_K8.biUnion (fun K ↦ K.edgeSet.toFinset ∩ k8Edges) := by
        intro e he; rw [Finset.mem_image] at he
        obtain ⟨⟨a, b⟩, hab_mem, rfl⟩ := he
        have hab_filt := (Finset.mem_filter.mp hab_mem).2
        have hlt : a.val < b.val := hab_filt.2.2
        have hab_ne : a ≠ b := fun h ↦ by subst h; omega
        have he_cor : s(Sum.inl a, Sum.inl b) ∈
            (cliquePlusLeaf8.corona (pathGraph 3)).edgeSet := by
          rw [mem_edgeSet, corona_adj_inl_inl, cliquePlusLeaf8_adj]
          exact Or.inl ⟨hab_ne, hab_filt.1, hab_filt.2.1⟩
        obtain ⟨K, hKS, heK⟩ := hS'.2 _ he_cor
        exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr
          ⟨Finset.mem_coe.mp hKS, a, b, hab_filt.1, hab_filt.2.1, hab_ne, heK⟩,
          Finset.mem_inter.mpr ⟨Set.mem_toFinset.mpr heK, Finset.mem_image_of_mem _ hab_mem⟩⟩
      have h_le_one : ∀ K ∈ S_K8, (K.edgeSet.toFinset ∩ k8Edges).card ≤ 1 := by
        intro K hK
        obtain ⟨hKS, a, b, ha, hb, _, heK⟩ := Finset.mem_filter.mp hK
        have huniq := cliquePlusLeaf8_K8_edge_unique ha hb (hS'.1 K hKS) heK
        refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
        obtain ⟨he₁K, he₁_k8⟩ := Finset.mem_inter.mp he₁
        obtain ⟨he₂K, he₂_k8⟩ := Finset.mem_inter.mp he₂
        rw [Finset.mem_image] at he₁_k8 he₂_k8
        obtain ⟨⟨c₁, d₁⟩, hc₁, rfl⟩ := he₁_k8
        obtain ⟨⟨c₂, d₂⟩, hc₂, rfl⟩ := he₂_k8
        have hc₁' := (Finset.mem_filter.mp hc₁).2
        have hc₂' := (Finset.mem_filter.mp hc₂).2
        exact (huniq.1 c₁ d₁ hc₁'.1 hc₁'.2.1 (Set.mem_toFinset.mp he₁K)).trans
          (huniq.1 c₂ d₂ hc₂'.1 hc₂'.2.1 (Set.mem_toFinset.mp he₂K)).symm
      calc 28 = k8Edges.card := ((Finset.card_image_of_injOn hk8_inj).trans hk8_pairs_card).symm
        _ ≤ (S_K8.biUnion (fun K ↦ K.edgeSet.toFinset ∩ k8Edges)).card :=
            Finset.card_le_card hk8_sub
        _ ≤ ∑ K ∈ S_K8, (K.edgeSet.toFinset ∩ k8Edges).card := Finset.card_biUnion_le
        _ ≤ ∑ _K ∈ S_K8, 1 := Finset.sum_le_sum h_le_one
        _ = S_K8.card := by simp
    have hsp0_card : 2 ≤ S_sp0.card := by
      let spokes0 : Finset (Sym2 (Fin 9 ⊕ (Fin 9 × Fin 3))) :=
        (Finset.univ : Finset (Fin 3)).image fun w ↦ s(Sum.inl 0, Sum.inr (0, w))
      have hsp0_edges : spokes0.card = 3 := by
        rw [Finset.card_image_of_injective _ (fun w₁ w₂ h ↦ ?_), Finset.card_fin]
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (Prod.mk.inj (Sum.inr.inj h2)).2
        · exact absurd h1 Sum.inl_ne_inr
      have hcov : ∀ e ∈ spokes0, ∃ K ∈ S_sp0, e ∈ K.edgeSet := by
        intro e he; rw [Finset.mem_image] at he; obtain ⟨w, _, rfl⟩ := he
        have he_cor : s(Sum.inl 0, Sum.inr (0, w)) ∈
            (cliquePlusLeaf8.corona (pathGraph 3)).edgeSet :=
          (cliquePlusLeaf8.corona (pathGraph 3)).mem_edgeSet.mpr (corona_adj_inl_inr.mpr rfl)
        obtain ⟨K, hKS, heK⟩ := hS'.2 _ he_cor
        exact ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hKS, w, heK⟩, heK⟩
      have hmul : spokes0.card ≤ 2 * S_sp0.card :=
        card_edges_le_two_mul_of_cover (T := S_sp0)
          (fun K hK ↦ hS'.1 K (Finset.mem_filter.mp hK).1) hcov
      rw [hsp0_edges] at hmul
      omega
    have hdisj_H_K8 : Disjoint (Finset.univ.biUnion S_H) S_K8 := by
      rw [Finset.disjoint_biUnion_left]; intro u _; rw [Finset.disjoint_left]
      intro K hKH hKK8
      obtain ⟨_, a, b, _, _, _, hmem⟩ := Finset.mem_filter.mp hKK8
      obtain ⟨w₁, w₂, heq⟩ := hH_only hKH _ hmem
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inl_ne_inr h1
    have hdisj_H_sp0 : Disjoint (Finset.univ.biUnion S_H) S_sp0 := by
      rw [Finset.disjoint_biUnion_left]; intro u _; rw [Finset.disjoint_left]
      intro K hKH hKsp
      obtain ⟨_, w, hmem⟩ := Finset.mem_filter.mp hKsp
      obtain ⟨w₁, w₂, heq⟩ := hH_only hKH _ hmem
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inl_ne_inr h1
    have hdisj_K8_sp0 : Disjoint S_K8 S_sp0 := by
      rw [Finset.disjoint_left]; intro K hKK8 hKsp
      obtain ⟨hKS, a, b, ha, hb, _, heK⟩ := Finset.mem_filter.mp hKK8
      obtain ⟨_, w, hw⟩ := Finset.mem_filter.mp hKsp
      exact (cliquePlusLeaf8_K8_edge_unique ha hb (hS'.1 K hKS) heK).2 w hw
    have hU : Finset.univ.biUnion S_H ∪ S_K8 ∪ S_sp0 ⊆ S := Finset.union_subset
      (Finset.union_subset (Finset.biUnion_subset.mpr fun u _ ↦ Finset.filter_subset _ _)
        (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have hsum_H : 9 ≤ (Finset.univ.biUnion S_H).card := by
      rw [Finset.card_biUnion (fun u _ v _ huv ↦ hSH_disj u v huv)]
      calc 9 = ∑ _u : Fin 9, 1 := by simp
        _ ≤ ∑ u : Fin 9, (S_H u).card := Finset.sum_le_sum fun u _ ↦ hSH_ne u
    have htotal : (Finset.univ.biUnion S_H).card + S_K8.card + S_sp0.card ≤ S.card := by
      have d123 : Disjoint (Finset.univ.biUnion S_H ∪ S_K8) S_sp0 :=
        Finset.disjoint_union_left.mpr ⟨hdisj_H_sp0, hdisj_K8_sp0⟩
      calc (Finset.univ.biUnion S_H).card + S_K8.card + S_sp0.card
          = (Finset.univ.biUnion S_H ∪ S_K8 ∪ S_sp0).card := by
            rw [Finset.card_union_of_disjoint d123, Finset.card_union_of_disjoint hdisj_H_K8]
        _ ≤ S.card := Finset.card_le_card hU
    omega
  refine ⟨hGiso, hHE, hH_exact, hH_gen, ?_, hcor_exact, h39, ?_⟩
  · rw [hGE]; decide
  · have h38 : geodesicGenNum (pathGraph 3) 2 * Fintype.card (Fin 9) +
        cliquePlusLeaf8.edgeFinset.card = 38 := by rw [hH_gen, hGE]; decide
    omega

end CoronaUpperErrata

end Papers.arxiv_2408_05519
