module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sawyer Jack Robertson, "A Comparative Study of Curvature on Trees", arXiv:2412.20661
(source file version_2_rev2.tex, 2025-10-31), https://arxiv.org/abs/2412.20661. Original paper
copyright (c) 2025 Sawyer Jack Robertson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2412_20661.Defs

/-!
# Distance Sums, Tree Distance Matrix Inverses, and Steinerberger Curvature

This module establishes the walk-counting distance identity on finite trees (both combinatorial and
weighted), proves the Graham–Lovász / Bapat–Kirkland–Neumann explicit inverse formula and
nonsingularity for weighted and unweighted tree distance matrices, and derives closed-form formulas
for the Steinerberger curvature and weighted Steinerberger curvature on finite trees.

## Main declarations

- **Walk traversal counts and step counts**: `Papers.arxiv_2412_20661.walkEdgeCount`,
  `Papers.arxiv_2412_20661.walkEdgeCount_def`, `Papers.arxiv_2412_20661.walkEdgeCount_nil`,
  `Papers.arxiv_2412_20661.walkEdgeCount_cons`, `Papers.arxiv_2412_20661.walkEdgeCount_append`,
  `Papers.arxiv_2412_20661.walkEdgeCount_concat`, `Papers.arxiv_2412_20661.walkEdgeCount_reverse`,
  `Papers.arxiv_2412_20661.walkEdgeCount_eq_zero_of_notMem`,
  `Papers.arxiv_2412_20661.walkEdgeCount_eq_one_of_isPath`,
  `Papers.arxiv_2412_20661.sum_walkEdgeCount_eq_length`,
  `Papers.arxiv_2412_20661.sum_walkEdgeCount_mul_weight_eq_weight`,
  `Papers.arxiv_2412_20661.familyEdgeCount`, `Papers.arxiv_2412_20661.familyEdgeCount_def`,
  `Papers.arxiv_2412_20661.familyStepCount`, `Papers.arxiv_2412_20661.familyStepCount_def`,
  `Papers.arxiv_2412_20661.familyStepCount_eq_sum_length`,
  `Papers.arxiv_2412_20661.weightedFamilyStepCount`,
  `Papers.arxiv_2412_20661.weightedFamilyStepCount_def`,
  `Papers.arxiv_2412_20661.weightedFamilyStepCount_eq_sum_weight`.
- **Weighted geodesics on trees**: `Papers.arxiv_2412_20661.Walk.weight_one_eq_length`,
  `Papers.arxiv_2412_20661.IsTree.weightedDist_eq_uniquePath_weight`,
  `Papers.arxiv_2412_20661.IsTree.weightedDist_one_eq_dist`,
  `Papers.arxiv_2412_20661.IsTree.weightedDistanceMatrix_one_eq_distanceMatrix`,
  `Papers.arxiv_2412_20661.IsTree.weightedDist_adj`,
  `Papers.arxiv_2412_20661.IsTree.weightedDist_add_weightedDist_of_isAncestor`,
  `Papers.arxiv_2412_20661.IsTree.weightedDist_of_isChild`.
- **Rooted-tree walk families and distance identities**: `IsTree.roundTripWalk`,
  `IsTree.roundTripWalk_def`, `IsTree.roundTripFamily`,
  `Papers.arxiv_2412_20661.IsTree.returnFamily`,
  `Papers.arxiv_2412_20661.IsTree.familyStepCount_roundTripFamily`,
  `Papers.arxiv_2412_20661.IsTree.weightedFamilyStepCount_roundTripFamily`,
  `Papers.arxiv_2412_20661.IsTree.familyStepCount_returnFamily`,
  `Papers.arxiv_2412_20661.IsTree.weightedFamilyStepCount_returnFamily`,
  `Papers.arxiv_2412_20661.IsTree.familyEdgeCount_roundTripFamily_rec`,
  `Papers.arxiv_2412_20661.IsTree.familyEdgeCount_returnFamily_rec`,
  `Papers.arxiv_2412_20661.IsTree.familyEdgeCount_returnFamily_add_one_eq`,
  `Papers.arxiv_2412_20661.IsTree.two_mul_sum_dist_eq_nat`,
  `Papers.arxiv_2412_20661.IsTree.two_mul_sum_dist_eq`,
  `Papers.arxiv_2412_20661.IsTree.two_mul_sum_weightedDist_eq`,
  `Papers.arxiv_2412_20661.IsTree.sum_dist_mul_two_sub_degree`,
  `Papers.arxiv_2412_20661.IsTree.sum_weightedDist_mul_two_sub_degree`.
- **Inverse-conductance Laplacian, explicit inverse, and nonsingularity**:
  `Papers.arxiv_2412_20661.invWeightLapMatrix`, `Papers.arxiv_2412_20661.invWeightLapMatrix_def`,
  `Papers.arxiv_2412_20661.invWeightLapMatrix_apply_self`,
  `Papers.arxiv_2412_20661.invWeightLapMatrix_apply_of_adj`,
  `Papers.arxiv_2412_20661.invWeightLapMatrix_apply_of_not_adj_of_ne`,
  `Papers.arxiv_2412_20661.isSymm_invWeightLapMatrix`,
  `Papers.arxiv_2412_20661.IsTree.weightedDistanceMatrix_mul_invMatrix_eq_one`,
  `Papers.arxiv_2412_20661.IsTree.isUnit_weightedDistanceMatrix`,
  `Papers.arxiv_2412_20661.IsTree.isUnit_distanceMatrix`,
  `Papers.arxiv_2412_20661.IsTree.weightedDistanceMatrix_pinv_eq_inv`,
  `Papers.arxiv_2412_20661.IsTree.distanceMatrix_pinv_eq_inv`.
- **Steinerberger curvature on trees**:
  `Papers.arxiv_2412_20661.IsTree.distanceMatrix_mulVec_steinerberger_eq`,
  `Papers.arxiv_2412_20661.IsTree.weightedDistanceMatrix_mulVec_weightedSteinerberger_eq`,
  `Papers.arxiv_2412_20661.IsTree.steinerbergerCurvature_eq_div_graphVolume`,
  `Papers.arxiv_2412_20661.IsTree.steinerbergerCurvature_eq`,
  `Papers.arxiv_2412_20661.IsTree.weightedSteinerbergerCurvature_eq`.

## Source correspondence

Corresponds to Section 4 (`\label{sec:distance}`) of
`version_2_rev2.tex` (arXiv:2412.20661):
- Edge traversal counts and step counts (`\label{eq:step-count-defn}`): `walkEdgeCount`,
  `familyEdgeCount`, `familyStepCount`, and `weightedFamilyStepCount`.
- Walk families `P` and `Q` and their counting identities (`\label{eq:weight-p}`,
  `\label{eq:recursion-p}`, `\label{eq:weight-q}`, `\label{eq:recursion-q}`,
  `\label{eq:nep-neq}`): `IsTree.roundTripFamily`, `IsTree.returnFamily`,
  `IsTree.familyStepCount_roundTripFamily`, `IsTree.familyEdgeCount_roundTripFamily_rec`,
  `IsTree.familyStepCount_returnFamily`, `IsTree.familyEdgeCount_returnFamily_rec`, and
  `IsTree.familyEdgeCount_returnFamily_add_one_eq`.
- Lemma 4.1 (`\label{lem:dist-identity}`): `IsTree.two_mul_sum_dist_eq_nat` and
  `IsTree.two_mul_sum_dist_eq`.
- Nonsingularity and explicit inverse of tree distance matrices (Graham–Lovász 1978, cited in
  Section 4): `invWeightLapMatrix`, `IsTree.weightedDistanceMatrix_mul_invMatrix_eq_one`,
  `IsTree.isUnit_weightedDistanceMatrix`, `IsTree.isUnit_distanceMatrix`, and
  `IsTree.distanceMatrix_pinv_eq_inv`.
- Corollary 4.2 (`\label{cor:kapd}`, `\label{eq:kap-dist-tree}`):
  `IsTree.distanceMatrix_mulVec_steinerberger_eq`,
  `IsTree.steinerbergerCurvature_eq_div_graphVolume`, and `IsTree.steinerbergerCurvature_eq`.
- Remark 4.3 (`\label{rmk:steinerberger-weights}`): `IsTree.two_mul_sum_weightedDist_eq`,
  `IsTree.weightedDistanceMatrix_mulVec_weightedSteinerberger_eq`, and
  `IsTree.weightedSteinerbergerCurvature_eq`.

-/

@[expose] public section

open scoped Matrix
open SimpleGraph

namespace Papers.arxiv_2412_20661

/-! ### 1. Walk Traversal Counts and Step Counts -/

section WalkEdgeCounts

variable {V : Type*}

/-- The number of times an undirected edge `e : Sym2 V` is traversed by a walk `p : G.Walk u v`. -/
noncomputable def walkEdgeCount {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (e : Sym2 V) : ℕ :=
  by classical exact p.edges.count e

/-- Definitional formula for `SimpleGraph.walkEdgeCount` with decidable vertex equality. -/
theorem walkEdgeCount_def [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (e : Sym2 V) : walkEdgeCount p e = p.edges.count e := by
  classical simp only [walkEdgeCount]; convert rfl

/-- The empty walk traverses every edge `0` times. -/
@[simp, grind =]
theorem walkEdgeCount_nil {G : SimpleGraph V} (u : V) (e : Sym2 V) :
    walkEdgeCount (Walk.nil : G.Walk u u) e = 0 := by
  classical
  simp [walkEdgeCount_def]

/-- Traversal count along a `Walk.cons` step adds `1` on the first edge `s(u, v)`. -/
theorem walkEdgeCount_cons [DecidableEq V] {G : SimpleGraph V} {u v z : V}
    (h : G.Adj u v) (p : G.Walk v z) (e : Sym2 V) :
    walkEdgeCount (Walk.cons h p) e = (if e = s(u, v) then 1 else 0) + walkEdgeCount p e := by
  rw [walkEdgeCount_def, walkEdgeCount_def, Walk.edges_cons, List.count_cons, add_comm]
  congr 1
  by_cases he : e = s(u, v)
  · subst he; simp
  · simp [he, Ne.symm he]

/-- Edge traversal counts add under walk concatenation. -/
@[simp, grind =]
theorem walkEdgeCount_append {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (q : G.Walk v z) (e : Sym2 V) :
    walkEdgeCount (p.append q) e = walkEdgeCount p e + walkEdgeCount q e := by
  classical
  simp [walkEdgeCount_def, Walk.edges_append, List.count_append]

/-- Traversal count along a `Walk.concat` step adds `1` on the appended edge `s(v, z)`. -/
theorem walkEdgeCount_concat [DecidableEq V] {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (h : G.Adj v z) (e : Sym2 V) :
    walkEdgeCount (p.concat h) e = walkEdgeCount p e + if e = s(v, z) then 1 else 0 := by
  rw [Walk.concat_eq_append, walkEdgeCount_append, walkEdgeCount_cons, walkEdgeCount_nil, add_zero]

/-- Reversing a walk preserves the traversal count of every undirected edge. -/
@[simp, grind =]
theorem walkEdgeCount_reverse {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (e : Sym2 V) :
    walkEdgeCount p.reverse e = walkEdgeCount p e := by
  classical
  simp [walkEdgeCount_def, Walk.edges_reverse, List.count_reverse]

/-- Any edge absent from `p.edges` has traversal count `0`. -/
theorem walkEdgeCount_eq_zero_of_notMem {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} {e : Sym2 V} (he : e ∉ p.edges) : walkEdgeCount p e = 0 := by
  classical
  exact (walkEdgeCount_def p e).trans (List.count_eq_zero_of_not_mem he)

/-- Every edge appearing in a simple path has traversal count `1`. -/
theorem walkEdgeCount_eq_one_of_isPath {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {e : Sym2 V} (he : e ∈ p.edges) : walkEdgeCount p e = 1 := by
  classical
  rw [walkEdgeCount_def, hp.edges_nodup.count, ite_eq_left he]

/-- Summing `walkEdgeCount p e` over all edges `e ∈ G.edgeFinset` recovers `p.length`. -/
theorem sum_walkEdgeCount_eq_length {G : SimpleGraph V} [Fintype G.edgeSet] {u v : V}
    (p : G.Walk u v) : ∑ e ∈ G.edgeFinset, walkEdgeCount p e = p.length := by
  classical
  induction p with
  | nil => simp
  | @cons u' v' _ h q ih =>
    simp_rw [walkEdgeCount_cons]
    rw [Finset.sum_add_distrib, ih, Walk.length_cons, add_comm]
    congr 1
    rw [Finset.sum_ite_eq', ite_eq_left (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr h))]

/-- Weighting `walkEdgeCount p e` by a symmetric edge weight `w` and summing over `G.edgeFinset`
recovers the total walk weight `p.weight w`. -/
theorem sum_walkEdgeCount_mul_weight_eq_weight {G : SimpleGraph V} [Fintype G.edgeSet]
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) {u v : V} (p : G.Walk u v) :
    ∑ e ∈ G.edgeFinset, (walkEdgeCount p e : ℝ) * Sym2.lift ⟨w, hw⟩ e = p.weight w := by
  classical
  induction p with
  | nil => simp
  | @cons u' v' _ h q ih =>
    have hsplit : ∀ e : Sym2 V,
        (walkEdgeCount (Walk.cons h q) e : ℝ) * Sym2.lift ⟨w, hw⟩ e =
          (if e = s(u', v') then Sym2.lift ⟨w, hw⟩ e else 0) +
            (walkEdgeCount q e : ℝ) * Sym2.lift ⟨w, hw⟩ e := fun e ↦ by
      rw [walkEdgeCount_cons, Nat.cast_add]
      by_cases he : e = s(u', v') <;> simp [he, add_mul]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih, Walk.weight_cons]
    congr 1
    rw [Finset.sum_ite_eq', ite_eq_left (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr h)), Sym2.lift_mk]

/-- Total number of traversals `N_e(P)` of an edge `e : Sym2 V` across a finite family `P` of walks
in `G`. -/
noncomputable def familyEdgeCount (G : SimpleGraph V) {ι : Type*} [Fintype ι]
    {s t : ι → V} (P : ∀ α : ι, G.Walk (s α) (t α)) (e : Sym2 V) : ℕ :=
  ∑ α : ι, walkEdgeCount (P α) e

/-- Definitional equation for `familyEdgeCount`. -/
theorem familyEdgeCount_def (G : SimpleGraph V) {ι : Type*} [Fintype ι]
    {s t : ι → V} (P : ∀ α : ι, G.Walk (s α) (t α)) (e : Sym2 V) :
    familyEdgeCount G P e = ∑ α : ι, walkEdgeCount (P α) e := rfl

/-- Total step count `W(P) = ∑_{e ∈ E(G)} N_e(P)` of a finite family `P` of walks in `G`. -/
noncomputable def familyStepCount (G : SimpleGraph V) [Fintype G.edgeSet]
    {ι : Type*} [Fintype ι] {s t : ι → V} (P : ∀ α : ι, G.Walk (s α) (t α)) : ℕ :=
  ∑ e ∈ G.edgeFinset, familyEdgeCount G P e

/-- Definitional equation for `familyStepCount`. -/
theorem familyStepCount_def (G : SimpleGraph V) [Fintype G.edgeSet]
    {ι : Type*} [Fintype ι] {s t : ι → V} (P : ∀ α : ι, G.Walk (s α) (t α)) :
    familyStepCount G P = ∑ e ∈ G.edgeFinset, familyEdgeCount G P e := rfl

/-- The step count of a finite family of walks equals the sum of the lengths of its walks. -/
theorem familyStepCount_eq_sum_length (G : SimpleGraph V) [Fintype G.edgeSet]
    {ι : Type*} [Fintype ι] {s t : ι → V} (P : ∀ α : ι, G.Walk (s α) (t α)) :
    familyStepCount G P = ∑ α : ι, (P α).length := by
  simp_rw [familyStepCount_def, familyEdgeCount_def]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun α _ ↦ sum_walkEdgeCount_eq_length (P α))

/-- Weighted step count `W_w(P) = ∑_{e ∈ E(G)} N_e(P) * w_e` of a finite family `P` of walks in a
graph `G` with symmetric edge weights `w`. -/
noncomputable def weightedFamilyStepCount (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x)
    {ι : Type*} [Fintype ι] {s t : ι → V} (P : ∀ α : ι, G.Walk (s α) (t α)) : ℝ :=
  ∑ e ∈ G.edgeFinset, (familyEdgeCount G P e : ℝ) * Sym2.lift ⟨w, hw⟩ e

/-- Definitional equation for `weightedFamilyStepCount`. -/
theorem weightedFamilyStepCount_def (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x)
    {ι : Type*} [Fintype ι] {s t : ι → V} (P : ∀ α : ι, G.Walk (s α) (t α)) :
    weightedFamilyStepCount G w hw P =
      ∑ e ∈ G.edgeFinset, (familyEdgeCount G P e : ℝ) * Sym2.lift ⟨w, hw⟩ e := rfl

/-- The weighted step count of a finite family of walks equals the sum of the weights of its
walks. -/
theorem weightedFamilyStepCount_eq_sum_weight (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x)
    {ι : Type*} [Fintype ι] {s t : ι → V} (P : ∀ α : ι, G.Walk (s α) (t α)) :
    weightedFamilyStepCount G w hw P = ∑ α : ι, (P α).weight w := by
  simp_rw [weightedFamilyStepCount_def, familyEdgeCount_def, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun α _ ↦ sum_walkEdgeCount_mul_weight_eq_weight hw (P α))

end WalkEdgeCounts

/-! ### 2. Weighted Geodesics on Trees -/

section TreeWeightedGeodesics

variable {V : Type*} {T : SimpleGraph V}

/-- For unit edge weights, the weight of any walk equals its length. -/
@[simp, grind =]
theorem Walk.weight_one_eq_length {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.weight (fun _ _ ↦ 1) = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons _ q ih => simp [ih, add_comm]

/-- On a tree with positive symmetric edge weights, the weighted shortest-path distance between
`u` and `v` is realized by the unique simple path `hT.uniquePath u v`. -/
theorem IsTree.weightedDist_eq_uniquePath_weight (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (u v : V) :
    T.weightedDist w u v = (hT.uniquePath u v).weight w := by
  classical
  refine le_antisymm
    (weightedDist_le_weight (fun _ _ h ↦ hw.nonneg h) (hT.uniquePath u v)) ?_
  rw [weightedDist_def]
  refine le_csInf ⟨(hT.uniquePath u v).weight w, hT.uniquePath u v, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  have hp : p.bypass = hT.uniquePath u v := hT.uniquePath_eq_of_isPath p.bypass_isPath
  rw [← hp]
  exact p.weight_bypass_le fun _ _ h ↦ hw.nonneg h

/-- On a tree, unit-weight shortest-path distance coincides with the combinatorial graph
distance. -/
@[simp, grind =]
theorem IsTree.weightedDist_one_eq_dist (hT : T.IsTree) (u v : V) :
    T.weightedDist (fun _ _ ↦ 1) u v = (T.dist u v : ℝ) := by
  rw [IsTree.weightedDist_eq_uniquePath_weight hT (isPosEdgeWeight_const T one_pos),
    Walk.weight_one_eq_length, hT.uniquePath_length_eq_dist]

/-- On a tree, the unit-weight distance matrix coincides with `T.distanceMatrix ℝ`. -/
@[simp, grind =]
theorem IsTree.weightedDistanceMatrix_one_eq_distanceMatrix (hT : T.IsTree) :
    weightedDistanceMatrix T (fun _ _ ↦ 1) = T.distanceMatrix ℝ := by
  ext i j
  simp [weightedDistanceMatrix_apply, distanceMatrix_apply, IsTree.weightedDist_one_eq_dist hT]

/-- On a tree with positive symmetric edge weights, adjacent vertices are at weighted distance
equal to the weight of the edge joining them. -/
theorem IsTree.weightedDist_adj (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {u v : V} (huv : T.Adj u v) :
    T.weightedDist w u v = w u v := by
  have hp : (Walk.cons huv Walk.nil).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne])
  rw [IsTree.weightedDist_eq_uniquePath_weight hT hw, ← hT.uniquePath_eq_of_isPath hp,
    Walk.weight_cons, Walk.weight_nil, add_zero]

/-- In a rooted tree `(T, o)` with positive symmetric edge weights, weighted distances add along
any ancestor `u` of `v`. -/
theorem IsTree.weightedDist_add_weightedDist_of_isAncestor (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {o u v : V} (h : hT.IsAncestor o u v) :
    T.weightedDist w o u + T.weightedDist w u v = T.weightedDist w o v := by
  rw [IsTree.weightedDist_eq_uniquePath_weight hT hw,
    IsTree.weightedDist_eq_uniquePath_weight hT hw,
    IsTree.weightedDist_eq_uniquePath_weight hT hw, ← Walk.weight_append,
    hT.uniquePath_append_of_mem_support h]

/-- In a rooted tree `(T, o)` with positive symmetric edge weights, stepping from a parent `u` to
a child `v` increases root weighted distance by `w u v`. -/
theorem IsTree.weightedDist_of_isChild (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {o u v : V} (h : hT.IsChild o u v) :
    T.weightedDist w o v = T.weightedDist w o u + w u v := by
  rw [← IsTree.weightedDist_add_weightedDist_of_isAncestor hT hw h.isAncestor,
    IsTree.weightedDist_adj hT hw h.adj]

end TreeWeightedGeodesics

/-! ### 3. Rooted-Tree Walk Families and Distance Identities -/

section TreeDistanceIdentity

variable {V : Type*} {T : SimpleGraph V}

private lemma sum_subtype_ne_eq_sum [Fintype V] [DecidableEq V] {M : Type*} [AddCommMonoid M]
    (i : V) (f : V → M) (hi : f i = 0) :
    ∑ j : {v : V // v ≠ i}, f j.1 = ∑ j : V, f j := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun v : V ↦ v ≠ i)) (fun _ ↦ by simp) f,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · rw [hji, hi]; simp
  · simp [hji]

private lemma IsTree.uniquePath_concat_of_isChild (hT : T.IsTree) {i j k : V}
    (hjk : hT.IsChild i j k) :
    hT.uniquePath i k = (hT.uniquePath i j).concat hjk.adj :=
  hT.isAcyclic.path_concat (hT.uniquePath_isPath i j) (hT.uniquePath_isPath i k)
    hjk.adj hjk.isAncestor

private lemma IsTree.mem_edges_uniquePath_iff_isAncestor (hT : T.IsTree) {i j k v : V}
    (hjk : hT.IsChild i j k) :
    s(j, k) ∈ (hT.uniquePath i v).edges ↔ hT.IsAncestor i k v := by
  constructor
  · exact fun hmem ↦ Walk.snd_mem_support_of_mem_edges (hT.uniquePath i v) hmem
  · intro hanc
    rw [← hT.uniquePath_append_of_mem_support hanc, Walk.edges_append, List.mem_append]
    left
    rw [IsTree.uniquePath_concat_of_isChild hT hjk, Walk.edges_concat, List.concat_eq_append,
      List.mem_append]
    exact Or.inr (List.mem_singleton_self _)

private lemma IsTree.walkEdgeCount_uniquePath_of_isChild (hT : T.IsTree) {i j k v : V}
    (hjk : hT.IsChild i j k) [Decidable (hT.IsAncestor i k v)] :
    walkEdgeCount (hT.uniquePath i v) s(j, k) = if hT.IsAncestor i k v then 1 else 0 := by
  by_cases hanc : hT.IsAncestor i k v
  · rw [ite_eq_left hanc]
    exact walkEdgeCount_eq_one_of_isPath (hT.uniquePath_isPath i v)
      ((IsTree.mem_edges_uniquePath_iff_isAncestor hT hjk).mpr hanc)
  · rw [ite_eq_right hanc]
    exact walkEdgeCount_eq_zero_of_notMem
      (mt (IsTree.mem_edges_uniquePath_iff_isAncestor hT hjk).mp hanc)

private lemma IsTree.neighborFinset_eq_insert_childrenFinset (hT : T.IsTree) [DecidableEq V]
    [T.LocallyFinite] {i j k : V} (hjk : hT.IsChild i j k) :
    T.neighborFinset k = insert j (hT.childrenFinset i k) := by
  ext x
  simp only [mem_neighborFinset, Finset.mem_insert, IsTree.mem_childrenFinset_iff]
  refine ⟨fun hkx ↦ ?_, ?_⟩
  · rcases (hT.adj_iff_isChild_or_isChild (o := i)).mp hkx with hchild | hpar
    · exact Or.inr hchild
    · exact Or.inl (hpar.unique_parent hjk)
  · rintro (rfl | hchild)
    · exact hjk.adj.symm
    · exact hchild.adj

private lemma IsTree.notMem_childrenFinset_of_isChild (hT : T.IsTree) [T.LocallyFinite]
    {i j k : V} (hjk : hT.IsChild i j k) :
    j ∉ hT.childrenFinset i k := by
  rw [IsTree.mem_childrenFinset_iff]
  exact fun hkj ↦ hjk.ne (hT.isAncestor_antisymm hjk.isAncestor hkj.isAncestor)

private lemma IsTree.degree_eq_card_childrenFinset_add_one (hT : T.IsTree) [T.LocallyFinite]
    {i j k : V} (hjk : hT.IsChild i j k) :
    T.degree k = (hT.childrenFinset i k).card + 1 := by
  classical
  rw [← T.card_neighborFinset_eq_degree, IsTree.neighborFinset_eq_insert_childrenFinset hT hjk,
    Finset.card_insert_of_notMem (IsTree.notMem_childrenFinset_of_isChild hT hjk)]

private lemma IsTree.sum_sector_eq_add_sum_children (hT : T.IsTree) [Fintype V] [T.LocallyFinite]
    (i k : V) (f : V → ℕ) [∀ ℓ, DecidablePred (hT.IsAncestor i ℓ)] :
    ∑ v ∈ Finset.univ.filter (hT.IsAncestor i k), f v =
      f k + ∑ ℓ ∈ hT.childrenFinset i k, ∑ v ∈ Finset.univ.filter (hT.IsAncestor i ℓ), f v := by
  classical
  have hdisj : Set.PairwiseDisjoint (hT.childrenFinset i k : Set V)
      (fun ℓ ↦ Finset.univ.filter (hT.IsAncestor i ℓ)) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Finset.mem_filter] at hv₁ hv₂
    rw [Finset.mem_coe, IsTree.mem_childrenFinset_iff] at hℓ₁ hℓ₂
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hℓ₁ hℓ₂ hne) hv₁.2 hv₂.2
  have hunion : Finset.univ.filter (hT.IsAncestor i k) =
      insert k ((hT.childrenFinset i k).biUnion
        (fun ℓ ↦ Finset.univ.filter (hT.IsAncestor i ℓ))) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion, IsTree.mem_childrenFinset_iff]
    have hsec := Set.ext_iff.mp (hT.sector_eq_insert_biUnion_children i k) v
    simpa [Set.mem_insert_iff, Set.mem_iUnion, IsTree.mem_children_iff, IsTree.mem_sector_iff]
      using hsec
  have hk_not : k ∉ (hT.childrenFinset i k).biUnion
      (fun ℓ ↦ Finset.univ.filter (hT.IsAncestor i ℓ)) := by
    simp only [Finset.mem_biUnion, IsTree.mem_childrenFinset_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists, not_and]
    exact fun ℓ hkℓ ↦ hT.notMem_sector_of_isChild hkℓ
  rw [hunion, Finset.sum_insert hk_not, Finset.sum_biUnion hdisj]

/-- The round-trip geodesic walk `P^j = uniquePath i j ++ uniquePath j i` from root `i` to `j`
and back to `i` in a tree `T`. -/
noncomputable def IsTree.roundTripWalk (hT : T.IsTree) (i j : V) : T.Walk i i :=
  (hT.uniquePath i j).append (hT.uniquePath j i)

/-- Definitional equation for `IsTree.roundTripWalk`. -/
theorem IsTree.roundTripWalk_def (hT : T.IsTree) (i j : V) :
    IsTree.roundTripWalk hT i j = (hT.uniquePath i j).append (hT.uniquePath j i) := rfl

/-- The round-trip walk family `P = {P^j}_{j ≠ i}` on a rooted tree `(T, i)`. -/
noncomputable def IsTree.roundTripFamily (hT : T.IsTree) (i : V) (j : {v : V // v ≠ i}) :
    T.Walk i i := IsTree.roundTripWalk hT i j.1

/-- The degree-weighted return walk family `Q = {Q^{j, s}}_{j ≠ i, 1 ≤ s ≤ d(j)}` consisting of
`T.degree j` copies of the geodesic `uniquePath j i` for each `j ≠ i`. -/
noncomputable def IsTree.returnFamily (hT : T.IsTree) [T.LocallyFinite] (i : V)
    (p : Σ j : {v : V // v ≠ i}, Fin (T.degree j.1)) : T.Walk p.1.1 i := hT.uniquePath p.1.1 i

/-- Total step count of the round-trip walk family `P` equals `2 * ∑ j, T.dist i j`. -/
theorem IsTree.familyStepCount_roundTripFamily (hT : T.IsTree) [Fintype V] [DecidableEq V]
    [Fintype T.edgeSet] (i : V) :
    familyStepCount T (IsTree.roundTripFamily hT i) = 2 * ∑ j : V, T.dist i j := by
  rw [familyStepCount_eq_sum_length T]
  have hterm : ∀ j : {v : V // v ≠ i},
      (IsTree.roundTripFamily hT i j).length = 2 * T.dist i j.1 := by
    intro j
    rw [IsTree.roundTripFamily, IsTree.roundTripWalk_def, Walk.length_append,
      hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist, dist_comm, two_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_subtype_ne_eq_sum i (fun j ↦ T.dist i j) T.dist_self]

/-- Weighted step count of the round-trip walk family `P` equals
`2 * ∑ j, T.weightedDist w i j`. -/
theorem IsTree.weightedFamilyStepCount_roundTripFamily (hT : T.IsTree) [Fintype V] [DecidableEq V]
    [Fintype T.edgeSet] {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) (i : V) :
    weightedFamilyStepCount T w hw.symm (IsTree.roundTripFamily hT i) =
      2 * ∑ j : V, T.weightedDist w i j := by
  rw [weightedFamilyStepCount_eq_sum_weight T]
  have hterm : ∀ j : {v : V // v ≠ i},
      (IsTree.roundTripFamily hT i j).weight w = 2 * T.weightedDist w i j.1 := fun j ↦ by
    rw [IsTree.roundTripFamily, IsTree.roundTripWalk_def, Walk.weight_append,
      ← IsTree.weightedDist_eq_uniquePath_weight hT hw i j.1,
      ← IsTree.weightedDist_eq_uniquePath_weight hT hw j.1 i,
      weightedDist_symm hw.symm j.1 i, two_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_subtype_ne_eq_sum i (fun j ↦ T.weightedDist w i j)
    (weightedDist_self (fun _ _ h ↦ hw.nonneg h) i)]

/-- Total step count of the return walk family `Q` equals `∑ j, T.dist i j * T.degree j`. -/
theorem IsTree.familyStepCount_returnFamily (hT : T.IsTree) [Fintype V] [DecidableEq V]
    [Fintype T.edgeSet] [T.LocallyFinite] (i : V) :
    familyStepCount T (IsTree.returnFamily hT i) = ∑ j : V, T.dist i j * T.degree j := by
  rw [familyStepCount_eq_sum_length T, Fintype.sum_sigma]
  have hinner : ∀ j : {v : V // v ≠ i},
      ∑ _s : Fin (T.degree j.1), (hT.uniquePath j.1 i).length = T.dist i j.1 * T.degree j.1 :=
    fun j ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        hT.uniquePath_length_eq_dist, dist_comm, mul_comm]
  simp_rw [IsTree.returnFamily, hinner]
  exact sum_subtype_ne_eq_sum i (fun j ↦ T.dist i j * T.degree j) (by simp)

/-- Weighted step count of the return walk family `Q` equals
`∑ j, T.weightedDist w i j * (T.degree j : ℝ)`. -/
theorem IsTree.weightedFamilyStepCount_returnFamily (hT : T.IsTree) [Fintype V] [DecidableEq V]
    [Fintype T.edgeSet] [T.LocallyFinite] {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) (i : V) :
    weightedFamilyStepCount T w hw.symm (IsTree.returnFamily hT i) =
      ∑ j : V, T.weightedDist w i j * (T.degree j : ℝ) := by
  rw [weightedFamilyStepCount_eq_sum_weight T, Fintype.sum_sigma]
  have hinner : ∀ j : {v : V // v ≠ i},
      ∑ _s : Fin (T.degree j.1), (hT.uniquePath j.1 i).weight w =
        T.weightedDist w i j.1 * (T.degree j.1 : ℝ) := fun j ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← IsTree.weightedDist_eq_uniquePath_weight hT hw j.1 i, weightedDist_symm hw.symm j.1 i,
      mul_comm]
  simp_rw [IsTree.returnFamily, hinner]
  exact sum_subtype_ne_eq_sum i (fun j ↦ T.weightedDist w i j * (T.degree j : ℝ))
    (by simp [weightedDist_self fun _ _ h ↦ hw.nonneg h])

private lemma IsTree.familyEdgeCount_roundTripFamily_eq_sum_sector (hT : T.IsTree) [Fintype V]
    [DecidableEq V] {i j k : V} (hjk : hT.IsChild i j k)
    [DecidablePred (hT.IsAncestor i k)] :
    familyEdgeCount T (IsTree.roundTripFamily hT i) s(j, k) =
      ∑ _v ∈ Finset.univ.filter (hT.IsAncestor i k), 2 := by
  rw [familyEdgeCount_def]
  have hterm : ∀ v : {v : V // v ≠ i},
      walkEdgeCount (IsTree.roundTripFamily hT i v) s(j, k) =
        if hT.IsAncestor i k v.1 then 2 else 0 := fun v ↦ by
    rw [IsTree.roundTripFamily, IsTree.roundTripWalk_def, walkEdgeCount_append,
      ← hT.uniquePath_reverse i v.1, walkEdgeCount_reverse,
      IsTree.walkEdgeCount_uniquePath_of_isChild hT hjk]
    split_ifs <;> rfl
  simp_rw [hterm]
  have hnot : ¬ hT.IsAncestor i k i := fun h ↦ hjk.ne_root (hT.isAncestor_root_iff.mp h)
  rw [sum_subtype_ne_eq_sum i (fun v ↦ if hT.IsAncestor i k v then 2 else 0)
    (ite_eq_right hnot), Finset.sum_filter]

private lemma IsTree.familyEdgeCount_returnFamily_eq_sum_sector (hT : T.IsTree) [Fintype V]
    [DecidableEq V] [T.LocallyFinite] {i j k : V} (hjk : hT.IsChild i j k)
    [DecidablePred (hT.IsAncestor i k)] :
    familyEdgeCount T (IsTree.returnFamily hT i) s(j, k) =
      ∑ v ∈ Finset.univ.filter (hT.IsAncestor i k), T.degree v := by
  rw [familyEdgeCount_def, Fintype.sum_sigma]
  have hinner : ∀ v : {v : V // v ≠ i},
      ∑ _s : Fin (T.degree v.1), walkEdgeCount (hT.uniquePath v.1 i) s(j, k) =
        if hT.IsAncestor i k v.1 then T.degree v.1 else 0 := fun v ↦ by
    rw [← hT.uniquePath_reverse i v.1, walkEdgeCount_reverse,
      IsTree.walkEdgeCount_uniquePath_of_isChild hT hjk, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    split_ifs <;> simp
  simp_rw [IsTree.returnFamily, hinner]
  have hnot : ¬ hT.IsAncestor i k i := fun h ↦ hjk.ne_root (hT.isAncestor_root_iff.mp h)
  rw [sum_subtype_ne_eq_sum i (fun v ↦ if hT.IsAncestor i k v then T.degree v else 0)
    (ite_eq_right hnot), Finset.sum_filter]

/-- Recursive edge-count identity for the round-trip walk family `P`: for every child edge `(j, k)`
in `(T, i)`, `N_{s(j, k)}(P) = 2 + ∑_{ℓ ∈ children(k)} N_{s(k, ℓ)}(P)`. -/
theorem IsTree.familyEdgeCount_roundTripFamily_rec (hT : T.IsTree) [Fintype V] [DecidableEq V]
    [T.LocallyFinite] {i j k : V} (hjk : hT.IsChild i j k) :
    familyEdgeCount T (IsTree.roundTripFamily hT i) s(j, k) =
      2 + ∑ ℓ ∈ hT.childrenFinset i k,
        familyEdgeCount T (IsTree.roundTripFamily hT i) s(k, ℓ) := by
  classical
  rw [IsTree.familyEdgeCount_roundTripFamily_eq_sum_sector hT hjk,
    IsTree.sum_sector_eq_add_sum_children hT i k (fun _ ↦ 2)]
  congr 1
  exact Finset.sum_congr rfl fun ℓ hℓ ↦
    (IsTree.familyEdgeCount_roundTripFamily_eq_sum_sector hT
      ((hT.mem_childrenFinset_iff).mp hℓ)).symm

/-- Recursive edge-count identity for the return walk family `Q`: for every child edge `(j, k)`
in `(T, i)`, `N_{s(j, k)}(Q) = T.degree k + ∑_{ℓ ∈ children(k)} N_{s(k, ℓ)}(Q)`. -/
theorem IsTree.familyEdgeCount_returnFamily_rec (hT : T.IsTree) [Fintype V] [DecidableEq V]
    [T.LocallyFinite] {i j k : V} (hjk : hT.IsChild i j k) :
    familyEdgeCount T (IsTree.returnFamily hT i) s(j, k) =
      T.degree k + ∑ ℓ ∈ hT.childrenFinset i k,
        familyEdgeCount T (IsTree.returnFamily hT i) s(k, ℓ) := by
  classical
  rw [IsTree.familyEdgeCount_returnFamily_eq_sum_sector hT hjk,
    IsTree.sum_sector_eq_add_sum_children hT i k (fun v ↦ T.degree v)]
  congr 1
  exact Finset.sum_congr rfl fun ℓ hℓ ↦
    (IsTree.familyEdgeCount_returnFamily_eq_sum_sector hT
      ((hT.mem_childrenFinset_iff).mp hℓ)).symm

/-- For every child edge `(j, k)` of a finite rooted tree `(T, i)`, the edge traversal counts of
`Q` and `P` satisfy `N_{s(j, k)}(Q) + 1 = N_{s(j, k)}(P)`. -/
theorem IsTree.familyEdgeCount_returnFamily_add_one_eq (hT : T.IsTree) [Fintype V] [DecidableEq V]
    [T.LocallyFinite] {i j k : V} (hjk : hT.IsChild i j k) :
    familyEdgeCount T (IsTree.returnFamily hT i) s(j, k) + 1 =
      familyEdgeCount T (IsTree.roundTripFamily hT i) s(j, k) := by
  classical
  suffices h : ∀ n : ℕ, ∀ j k : V, hT.IsChild i j k →
      (Finset.univ.filter (hT.IsAncestor i k)).card = n →
      familyEdgeCount T (IsTree.returnFamily hT i) s(j, k) + 1 =
        familyEdgeCount T (IsTree.roundTripFamily hT i) s(j, k) from
    h _ j k hjk rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j k hjk hcard
    rw [IsTree.familyEdgeCount_returnFamily_rec hT hjk,
      IsTree.familyEdgeCount_roundTripFamily_rec hT hjk,
      IsTree.degree_eq_card_childrenFinset_add_one hT hjk]
    have hsum : (hT.childrenFinset i k).card +
        ∑ ℓ ∈ hT.childrenFinset i k, familyEdgeCount T (IsTree.returnFamily hT i) s(k, ℓ) =
        ∑ ℓ ∈ hT.childrenFinset i k, familyEdgeCount T (IsTree.roundTripFamily hT i) s(k, ℓ) := by
      have hcard_eq : (hT.childrenFinset i k).card = ∑ _ℓ ∈ hT.childrenFinset i k, 1 := by simp
      rw [hcard_eq, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hkℓ : hT.IsChild i k ℓ := (hT.mem_childrenFinset_iff).mp hℓ
      have hssub : Finset.univ.filter (hT.IsAncestor i ℓ) ⊂
          Finset.univ.filter (hT.IsAncestor i k) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
        · rw [Finset.mem_filter] at hv ⊢
          exact ⟨Finset.mem_univ v, hT.isAncestor_trans hkℓ.isAncestor hv.2⟩
        · have hk_mem : k ∈ Finset.univ.filter (hT.IsAncestor i k) := by simp
          rw [← heq, Finset.mem_filter] at hk_mem
          exact hT.notMem_sector_of_isChild hkℓ hk_mem.2
      exact ih _ (hcard ▸ Finset.card_lt_card hssub) k ℓ hkℓ rfl
    omega

private lemma IsTree.familyEdgeCount_returnFamily_add_one_eq_of_mem_edgeFinset (hT : T.IsTree)
    [Fintype V] [DecidableEq V] [Fintype T.edgeSet] [T.LocallyFinite] (i : V)
    {e : Sym2 V} (he : e ∈ T.edgeFinset) :
    familyEdgeCount T (IsTree.returnFamily hT i) e + 1 =
      familyEdgeCount T (IsTree.roundTripFamily hT i) e := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : T.Adj a b := (T.mem_edgeFinset).mp he
    rcases (hT.adj_iff_isChild_or_isChild (o := i)).mp hab with hchild | hchild
    · exact IsTree.familyEdgeCount_returnFamily_add_one_eq hT hchild
    · rw [Sym2.eq_swap]
      exact IsTree.familyEdgeCount_returnFamily_add_one_eq hT hchild

/-- Natural-number tree distance identity: for every vertex `i` of a finite tree `T`,
`2 * ∑ j, T.dist i j = T.edgeFinset.card + ∑ j, T.dist i j * T.degree j`. -/
theorem IsTree.two_mul_sum_dist_eq_nat (hT : T.IsTree) [Fintype V] [Fintype T.edgeSet]
    [T.LocallyFinite] (i : V) :
    2 * ∑ j : V, T.dist i j = T.edgeFinset.card + ∑ j : V, T.dist i j * T.degree j := by
  classical
  rw [← IsTree.familyStepCount_roundTripFamily hT i, ← IsTree.familyStepCount_returnFamily hT i,
    familyStepCount_def, familyStepCount_def]
  have hsum : ∑ e ∈ T.edgeFinset, familyEdgeCount T (IsTree.roundTripFamily hT i) e =
      ∑ e ∈ T.edgeFinset, (familyEdgeCount T (IsTree.returnFamily hT i) e + 1) :=
    Finset.sum_congr rfl fun e he ↦
      (IsTree.familyEdgeCount_returnFamily_add_one_eq_of_mem_edgeFinset hT i he).symm
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, add_comm]

/-- Combinatorial tree distance identity: for every vertex `i` of a finite tree `T`,
`2 * ∑ j, T.dist i j = (1 / 2) * graphVolume T (fun _ _ ↦ 1) + ∑ j, T.dist i j * T.degree j`. -/
theorem IsTree.two_mul_sum_dist_eq (hT : T.IsTree) [Fintype V] [T.LocallyFinite] (i : V) :
    2 * ∑ j : V, (T.dist i j : ℝ) =
      (1 / 2 : ℝ) * graphVolume T (fun _ _ ↦ 1) +
        ∑ j : V, (T.dist i j : ℝ) * (T.degree j : ℝ) := by
  classical
  have hnat : (2 * ∑ j : V, T.dist i j : ℝ) =
      ((T.edgeFinset.card + ∑ j : V, T.dist i j * T.degree j : ℕ) : ℝ) := by
    exact_mod_cast IsTree.two_mul_sum_dist_eq_nat hT i
  rw [graphVolume_one_eq_two_mul_card_edgeFinset T]
  push_cast at hnat
  linarith

/-- Weighted tree distance identity: for every vertex `i` of a finite tree `T` with positive
symmetric edge weights `w`,
`2 * ∑ j, T.weightedDist w i j = (1 / 2) * graphVolume T w + ∑ j, T.weightedDist w i j * d(j)`. -/
theorem IsTree.two_mul_sum_weightedDist_eq (hT : T.IsTree) [Fintype V] [T.LocallyFinite]
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) (i : V) :
    2 * ∑ j : V, T.weightedDist w i j =
      (1 / 2 : ℝ) * graphVolume T w + ∑ j : V, T.weightedDist w i j * (T.degree j : ℝ) := by
  classical
  rw [← IsTree.weightedFamilyStepCount_roundTripFamily hT hw i,
    ← IsTree.weightedFamilyStepCount_returnFamily hT hw i,
    weightedFamilyStepCount_def, weightedFamilyStepCount_def,
    IsPosEdgeWeight.graphVolume_eq_two_mul_sum_edgeFinset hw]
  have hsum : ∑ e ∈ T.edgeFinset,
      (familyEdgeCount T (IsTree.roundTripFamily hT i) e : ℝ) * Sym2.lift ⟨w, hw.symm⟩ e =
      ∑ e ∈ T.edgeFinset,
        ((familyEdgeCount T (IsTree.returnFamily hT i) e : ℝ) * Sym2.lift ⟨w, hw.symm⟩ e +
          Sym2.lift ⟨w, hw.symm⟩ e) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have heq : (familyEdgeCount T (IsTree.returnFamily hT i) e : ℝ) + 1 =
        (familyEdgeCount T (IsTree.roundTripFamily hT i) e : ℝ) := by
      exact_mod_cast IsTree.familyEdgeCount_returnFamily_add_one_eq_of_mem_edgeFinset hT i he
    rw [← heq]
    ring
  rw [hsum, Finset.sum_add_distrib]
  ring

/-- Rearranged weighted tree distance identity:
`∑ j, T.weightedDist w i j * (2 - T.degree j) = (1 / 2) * graphVolume T w`. -/
theorem IsTree.sum_weightedDist_mul_two_sub_degree (hT : T.IsTree) [Fintype V] [T.LocallyFinite]
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) (i : V) :
    ∑ j : V, T.weightedDist w i j * (2 - (T.degree j : ℝ)) = (1 / 2 : ℝ) * graphVolume T w := by
  have h := IsTree.two_mul_sum_weightedDist_eq hT hw i
  have hrearr : ∑ j : V, T.weightedDist w i j * (2 - (T.degree j : ℝ)) =
      2 * ∑ j : V, T.weightedDist w i j - ∑ j : V, T.weightedDist w i j * (T.degree j : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  linarith

/-- Rearranged combinatorial tree distance identity:
`∑ j, T.dist i j * (2 - T.degree j) = (1 / 2) * graphVolume T (fun _ _ ↦ 1)`. -/
theorem IsTree.sum_dist_mul_two_sub_degree (hT : T.IsTree) [Fintype V] [T.LocallyFinite] (i : V) :
    ∑ j : V, (T.dist i j : ℝ) * (2 - (T.degree j : ℝ)) =
      (1 / 2 : ℝ) * graphVolume T (fun _ _ ↦ 1) := by
  simpa [IsTree.weightedDist_one_eq_dist hT] using
    IsTree.sum_weightedDist_mul_two_sub_degree hT (isPosEdgeWeight_const T one_pos) i

end TreeDistanceIdentity

/-! ### 4. Inverse-Conductance Laplacian and Explicit Inverse of Tree Distance Matrices -/

section TreeDistanceInverse

variable {V : Type*}

/-- The **inverse-conductance Laplacian matrix** of a finite weighted graph `G`, with diagonal
entries `∑ k with G.Adj i k, (w i k)⁻¹` and off-diagonal entries `-(w i j)⁻¹` for `G.Adj i j`
and `0` otherwise. -/
noncomputable def invWeightLapMatrix (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) :
    Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if i = j then ∑ k : V, if G.Adj i k then (w i k)⁻¹ else 0
    else if G.Adj i j then -(w i j)⁻¹ else 0

/-- Definitional formula for `invWeightLapMatrix` with decidable equality and
adjacency. -/
theorem invWeightLapMatrix_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (w : V → V → ℝ) :
    invWeightLapMatrix G w = Matrix.of fun i j ↦
      if i = j then ∑ k : V, if G.Adj i k then (w i k)⁻¹ else 0
      else if G.Adj i j then -(w i j)⁻¹ else 0 := by
  classical
  ext i j
  simp only [invWeightLapMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : G.Adj i k <;> simp [hk]
  · simp only [hij, ↓reduceIte]
    by_cases hadj : G.Adj i j <;> simp [hadj]

/-- Diagonal entries of `invWeightLapMatrix`. -/
@[simp, grind =]
theorem invWeightLapMatrix_apply_self (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : V → V → ℝ) (i : V) :
    invWeightLapMatrix G w i i = ∑ k : V, if G.Adj i k then (w i k)⁻¹ else 0 := by
  classical
  simp [invWeightLapMatrix_def G]

/-- Off-diagonal entry of `invWeightLapMatrix` on an edge `G.Adj i j`. -/
theorem invWeightLapMatrix_apply_of_adj {G : SimpleGraph V} [Fintype V] (w : V → V → ℝ)
    {i j : V} (hij : G.Adj i j) : invWeightLapMatrix G w i j = -(w i j)⁻¹ := by
  classical
  simp [invWeightLapMatrix_def G, hij.ne, hij]

/-- Off-diagonal entry of `invWeightLapMatrix` on a non-adjacent pair of distinct
vertices. -/
theorem invWeightLapMatrix_apply_of_not_adj_of_ne {G : SimpleGraph V} [Fintype V] (w : V → V → ℝ)
    {i j : V} (hne : i ≠ j) (hnadj : ¬ G.Adj i j) : invWeightLapMatrix G w i j = 0 := by
  classical
  simp [invWeightLapMatrix_def G, hne, hnadj]

/-- For symmetric edge weights, `invWeightLapMatrix G w` is a symmetric matrix. -/
theorem isSymm_invWeightLapMatrix {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hw : ∀ x y, w x y = w y x) :
    (invWeightLapMatrix G w).IsSymm := by
  classical
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hadj : G.Adj i j
    · rw [invWeightLapMatrix_apply_of_adj w hadj.symm, invWeightLapMatrix_apply_of_adj w hadj,
        hw j i]
    · have hnadj : ¬ G.Adj j i := fun h ↦ hadj h.symm
      rw [invWeightLapMatrix_apply_of_not_adj_of_ne w (Ne.symm hij) hnadj,
        invWeightLapMatrix_apply_of_not_adj_of_ne w hij hadj]

private lemma mul_invWeightLapMatrix_apply {G : SimpleGraph V} [Fintype V] [G.LocallyFinite]
    (A : Matrix V V ℝ) {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) (i k : V) :
    (A * invWeightLapMatrix G w) i k =
      ∑ j ∈ G.neighborFinset k, (w j k)⁻¹ * (A i k - A i j) := by
  classical
  rw [Matrix.mul_apply]
  have hdiag : invWeightLapMatrix G w k k = ∑ j ∈ G.neighborFinset k, (w j k)⁻¹ := by
    rw [invWeightLapMatrix_apply_self G, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext j; simp) fun j _ ↦ by rw [hw k j]
  have hsplit : ∀ j : V, A i j * invWeightLapMatrix G w j k =
      (if j = k then A i k * invWeightLapMatrix G w k k else 0) +
        if G.Adj k j then -(w j k)⁻¹ * A i j else 0 := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simp
    · by_cases hadj : G.Adj k j
      · rw [ite_eq_right hjk, ite_eq_left hadj, zero_add,
          invWeightLapMatrix_apply_of_adj w hadj.symm]
        ring
      · have hnadj : ¬ G.Adj j k := fun h ↦ hadj h.symm
        rw [ite_eq_right hjk, ite_eq_right hadj, zero_add,
          invWeightLapMatrix_apply_of_not_adj_of_ne w hjk hnadj, mul_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ k), hdiag, Finset.mul_sum, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun j : V ↦ G.Adj k j) = G.neighborFinset k := by ext j; simp
  rw [hfilt, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma IsTree.weightedDistanceMatrix_mul_invWeightLapMatrix_apply {T : SimpleGraph V}
    [Fintype V] [DecidableEq V] [T.LocallyFinite] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (i k : V) :
    (weightedDistanceMatrix T w * invWeightLapMatrix T w) i k =
      if i = k then -(T.degree k : ℝ) else 2 - (T.degree k : ℝ) := by
  rw [mul_invWeightLapMatrix_apply (weightedDistanceMatrix T w) hw.symm]
  simp_rw [weightedDistanceMatrix_apply]
  by_cases hik : i = k
  · subst hik
    rw [ite_eq_left rfl]
    have hterm : ∀ j ∈ T.neighborFinset i,
        (w j i)⁻¹ * (T.weightedDist w i i - T.weightedDist w i j) = -1 := fun j hj ↦ by
      have hij : T.Adj i j := (mem_neighborFinset T i j).mp hj
      rw [weightedDist_self (fun _ _ h ↦ hw.nonneg h), IsTree.weightedDist_adj hT hw hij,
        hw.symm i j]
      have hpos : w j i ≠ 0 := (hw.pos hij.symm).ne'
      field_simp [hpos]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      T.card_neighborFinset_eq_degree]
    ring
  · rw [ite_eq_right hik]
    have hpar : hT.IsChild i (hT.treeParent i k) k := hT.isChild_treeParent (Ne.symm hik)
    rw [IsTree.neighborFinset_eq_insert_childrenFinset hT hpar,
      Finset.sum_insert (IsTree.notMem_childrenFinset_of_isChild hT hpar)]
    have hpar_term : (w (hT.treeParent i k) k)⁻¹ *
        (T.weightedDist w i k - T.weightedDist w i (hT.treeParent i k)) = 1 := by
      rw [IsTree.weightedDist_of_isChild hT hw hpar]
      have hpos : w (hT.treeParent i k) k ≠ 0 := (hw.pos hpar.adj).ne'
      field_simp [hpos]
      ring
    have hchild_term : ∀ c ∈ hT.childrenFinset i k,
        (w c k)⁻¹ * (T.weightedDist w i k - T.weightedDist w i c) = -1 := fun c hc ↦ by
      have hkc : hT.IsChild i k c := (hT.mem_childrenFinset_iff).mp hc
      rw [IsTree.weightedDist_of_isChild hT hw hkc, hw.symm k c]
      have hpos : w c k ≠ 0 := (hw.pos hkc.adj.symm).ne'
      field_simp [hpos]
      ring
    rw [hpar_term, Finset.sum_congr rfl hchild_term, Finset.sum_const, nsmul_eq_mul]
    have hdeg : (T.degree k : ℝ) = ((hT.childrenFinset i k).card : ℝ) + 1 := by
      exact_mod_cast IsTree.degree_eq_card_childrenFinset_add_one hT hpar
    linarith

/-- **Graham–Lovász / Bapat–Kirkland–Neumann explicit inverse identity**: on a finite tree `T`
with at least `2` vertices and positive symmetric edge weights `w`, the weighted distance matrix
`weightedDistanceMatrix T w` has explicit right inverse
`-(1 / 2) • invWeightLapMatrix T w + (1 / graphVolume T w) • ((2 - d(u)) * (2 - d(v)))`. -/
theorem IsTree.weightedDistanceMatrix_mul_invMatrix_eq_one {T : SimpleGraph V} [Fintype V]
    [DecidableEq V] [T.LocallyFinite] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V)
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    weightedDistanceMatrix T w *
      (-(1 / 2 : ℝ) • invWeightLapMatrix T w +
        (1 / graphVolume T w) •
          Matrix.of fun u v ↦ (2 - (T.degree u : ℝ)) * (2 - (T.degree v : ℝ))) = 1 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hvol : graphVolume T w ≠ 0 :=
    (IsPosEdgeWeight.graphVolume_pos_of_connected hw hT.connected).ne'
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  ext i k
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    IsTree.weightedDistanceMatrix_mul_invWeightLapMatrix_apply hT hw i k]
  have hrank1 : (weightedDistanceMatrix T w *
      Matrix.of fun u v ↦ (2 - (T.degree u : ℝ)) * (2 - (T.degree v : ℝ))) i k =
      (1 / 2 : ℝ) * graphVolume T w * (2 - (T.degree k : ℝ)) := by
    rw [Matrix.mul_apply]
    simp_rw [weightedDistanceMatrix_apply, Matrix.of_apply, ← mul_assoc, ← Finset.sum_mul,
      IsTree.sum_weightedDist_mul_two_sub_degree hT hw i]
  rw [hrank1]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, Matrix.one_apply_eq]
    field_simp [hvol]
    ring
  · simp only [hik, ↓reduceIte, Matrix.one_apply_ne hik]
    field_simp [hvol]
    ring

/-- On a finite tree with at least `2` vertices and positive symmetric edge weights, the weighted
shortest-path distance matrix `weightedDistanceMatrix T w` is invertible. -/
theorem IsTree.isUnit_weightedDistanceMatrix {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    IsUnit (weightedDistanceMatrix T w) := by
  classical
  have hmul := IsTree.weightedDistanceMatrix_mul_invMatrix_eq_one hT hcard hw
  have hdet : (weightedDistanceMatrix T w).det *
      (-(1 / 2 : ℝ) • invWeightLapMatrix T w +
        (1 / graphVolume T w) •
          Matrix.of fun u v ↦ (2 - (T.degree u : ℝ)) * (2 - (T.degree v : ℝ))).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  refine (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ ?_)
  rw [h0, zero_mul] at hdet
  exact zero_ne_one hdet

/-- On a finite tree with at least `2` vertices, the combinatorial distance matrix
`T.distanceMatrix ℝ` is invertible. -/
theorem IsTree.isUnit_distanceMatrix {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    IsUnit (T.distanceMatrix ℝ) := by
  rw [← IsTree.weightedDistanceMatrix_one_eq_distanceMatrix hT]
  exact IsTree.isUnit_weightedDistanceMatrix hT hcard (isPosEdgeWeight_const T one_pos)

/-- On a finite tree with at least `2` vertices and positive symmetric edge weights, the
Moore–Penrose pseudoinverse of `weightedDistanceMatrix T w` equals its ordinary matrix inverse. -/
theorem IsTree.weightedDistanceMatrix_pinv_eq_inv {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    (weightedDistanceMatrix T w).pinv = (weightedDistanceMatrix T w)⁻¹ :=
  Matrix.IsUnit.pinv_eq_inv (IsTree.isUnit_weightedDistanceMatrix hT hcard hw)

/-- On a finite tree with at least `2` vertices, the Moore–Penrose pseudoinverse of
`T.distanceMatrix ℝ` equals its ordinary matrix inverse. -/
theorem IsTree.distanceMatrix_pinv_eq_inv {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    (T.distanceMatrix ℝ).pinv = (T.distanceMatrix ℝ)⁻¹ :=
  Matrix.IsUnit.pinv_eq_inv (IsTree.isUnit_distanceMatrix hT hcard)

end TreeDistanceInverse

/-! ### 5. Steinerberger Curvature on Trees -/

section TreeSteinerberger

variable {V : Type*} {T : SimpleGraph V}

/-- On a finite tree with at least `2` vertices and positive symmetric edge weights `w`, the
weighted Steinerberger curvature satisfies the linear system
`weightedDistanceMatrix T w *ᵥ weightedSteinerbergerCurvature T w = fun _ ↦ Fintype.card V`. -/
theorem IsTree.weightedDistanceMatrix_mulVec_weightedSteinerberger_eq (hT : T.IsTree) [Fintype V]
    (hcard : 2 ≤ Fintype.card V) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    weightedDistanceMatrix T w *ᵥ weightedSteinerbergerCurvature T w =
      fun _ ↦ (Fintype.card V : ℝ) := by
  classical
  have hunit := IsTree.isUnit_weightedDistanceMatrix hT hcard hw
  rw [weightedSteinerbergerCurvature_def, IsTree.weightedDistanceMatrix_pinv_eq_inv hT hcard hw,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
    Matrix.one_mulVec]

/-- On a finite tree with at least `2` vertices, the Steinerberger curvature satisfies the linear
system `T.distanceMatrix ℝ *ᵥ steinerbergerCurvature T = fun _ ↦ Fintype.card V`. -/
theorem IsTree.distanceMatrix_mulVec_steinerberger_eq (hT : T.IsTree) [Fintype V]
    (hcard : 2 ≤ Fintype.card V) :
    T.distanceMatrix ℝ *ᵥ steinerbergerCurvature T = fun _ ↦ (Fintype.card V : ℝ) := by
  classical
  have hunit := IsTree.isUnit_distanceMatrix hT hcard
  rw [steinerbergerCurvature_def, IsTree.distanceMatrix_pinv_eq_inv hT hcard, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- Closed-form formula for the weighted Steinerberger curvature at any vertex `i` of a finite tree
`T` with at least `2` vertices and positive symmetric edge weights `w`:
`weightedSteinerbergerCurvature T w i = 2 * n * (2 - T.degree i) / graphVolume T w`. -/
theorem IsTree.weightedSteinerbergerCurvature_eq (hT : T.IsTree) [Fintype V]
    (hcard : 2 ≤ Fintype.card V) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w)
    (i : V) [Fintype (T.neighborSet i)] :
    weightedSteinerbergerCurvature T w i =
      2 * (Fintype.card V : ℝ) * (2 - (T.degree i : ℝ)) / graphVolume T w := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hvol : graphVolume T w ≠ 0 :=
    (IsPosEdgeWeight.graphVolume_pos_of_connected hw hT.connected).ne'
  let κ : V → ℝ := fun j ↦
    2 * (Fintype.card V : ℝ) * (2 - (T.degree j : ℝ)) / graphVolume T w
  have hκ : weightedDistanceMatrix T w *ᵥ κ = fun _ ↦ (Fintype.card V : ℝ) := by
    ext u
    rw [Matrix.mulVec, dotProduct]
    simp_rw [weightedDistanceMatrix_apply, κ]
    have hfact : ∑ j : V,
        T.weightedDist w u j *
          (2 * (Fintype.card V : ℝ) * (2 - (T.degree j : ℝ)) / graphVolume T w) =
        (2 * (Fintype.card V : ℝ) / graphVolume T w) *
          ∑ j : V, T.weightedDist w u j * (2 - (T.degree j : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfact, IsTree.sum_weightedDist_mul_two_sub_degree hT hw u]
    field_simp [hvol]
  have heq := IsUnit.weightedSteinerbergerCurvature_eq_of_mulVec_eq
    (IsTree.isUnit_weightedDistanceMatrix hT hcard hw) hκ
  have hdeg : ∀ (inst₁ inst₂ : Fintype (T.neighborSet i)),
      @SimpleGraph.degree V T i inst₁ = @SimpleGraph.degree V T i inst₂ :=
    fun inst₁ inst₂ ↦ congrArg (@SimpleGraph.degree V T i) (Subsingleton.elim inst₁ inst₂)
  rw [congrFun heq i]; dsimp only [κ]; rw [hdeg _ _]

/-- Closed-form volume formula for the combinatorial Steinerberger curvature at any vertex `i` of a
finite tree `T` with at least `2` vertices:
`steinerbergerCurvature T i = 2 * n * (2 - T.degree i) / graphVolume T (fun _ _ ↦ 1)`. -/
theorem IsTree.steinerbergerCurvature_eq_div_graphVolume (hT : T.IsTree) [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (i : V) [Fintype (T.neighborSet i)] :
    steinerbergerCurvature T i =
      2 * (Fintype.card V : ℝ) * (2 - (T.degree i : ℝ)) / graphVolume T (fun _ _ ↦ 1) := by
  have hcurv : steinerbergerCurvature T = weightedSteinerbergerCurvature T (fun _ _ ↦ 1) := by
    rw [steinerbergerCurvature_def, weightedSteinerbergerCurvature_def,
      IsTree.weightedDistanceMatrix_one_eq_distanceMatrix hT]
  exact congrFun hcurv i ▸
    IsTree.weightedSteinerbergerCurvature_eq hT hcard (isPosEdgeWeight_const T one_pos) i

/-- Closed-form degree formula for the combinatorial Steinerberger curvature at any vertex `i` of a
finite tree `T` with at least `2` vertices:
`steinerbergerCurvature T i = n / (n - 1) * (2 - T.degree i)`. -/
theorem IsTree.steinerbergerCurvature_eq (hT : T.IsTree) [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (i : V) [Fintype (T.neighborSet i)] :
    steinerbergerCurvature T i =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) * (2 - (T.degree i : ℝ)) := by
  rw [IsTree.steinerbergerCurvature_eq_div_graphVolume hT hcard i, IsTree.graphVolume_one_eq hT]
  have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hne : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hne]

end TreeSteinerberger

end Papers.arxiv_2412_20661
