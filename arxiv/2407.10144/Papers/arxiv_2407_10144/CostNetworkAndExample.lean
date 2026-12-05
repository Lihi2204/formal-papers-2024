module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Genis Mendoza, Pablo R.
   Baldivieso-Monasterios, Dario Bauso, George Konstantopoulos, "A Coalitional Game for
   Demand-Side Management in a Low-Voltage Resistive Micro-Grid with Multiple Electricity
   Retailers", arXiv:2407.10144v1, https://arxiv.org/abs/2407.10144. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10144.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Retailer Cost-Network Derivation and Example 1 (`arXiv:2407.10144` Section III-A–B)

This module formalizes the conductance-derived retailer cost network and the analytical four-node
minimum spanning tree example of Genis Mendoza, Baldivieso-Monasterios, Bauso, and Konstantopoulos
(`arXiv:2407.10144`):

* **Conductance-derived weights and retailer cost network (Section III-B)**: binary adjacency
  indicator `indicatorMatrix`, shortest positive walk order `firstPathOrder` and its equality with
  graph distance `firstPathOrder_eq_dist`, direct retailer-to-consumer edge weight
  `retailerEdgeWeight` and positivity `retailerEdgeWeight_pos`, aggregate consumer-to-consumer
  edge weight `consumerEdgeWeight`, symmetric pair weight `microgridPairWeight`, and the derived
  retailer cost-network graph `retailerDerivedGraph` with strict edge-weight positivity
  `microgridPairWeight_pos_on_retailerDerivedGraph`.
* **Analytical 4-node network (Section III-A, Example 1, `p4fig:examplegraph`)**: `example1Graph`,
  `example1Weight`, minimum spanning tree cost `example1_mcstCost_eq_150` (`c(S_{r₁}) = 150`), and
  complete enumeration `example1_spanningTrees_card_eq_eight` of all `8` spanning trees.

## Source correspondence

* `root.tex`: Section III-A (`root.tex:215-270`, Example 1,
  `p4fig:examplegraph`), Section III-B (`root.tex:291-306`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2407_10144

section CostNetworkWeights

variable {N : Type*}

/-- Binary adjacency indicator matrix `B_{ij} = 1` if `A_{ij} > 0` and `0` otherwise
(Section I / III-B). -/
noncomputable def indicatorMatrix (A : Matrix N N ℝ) : Matrix N N ℝ :=
  Matrix.of fun i j ↦ if 0 < A i j then 1 else 0

lemma indicatorMatrix_def (A : Matrix N N ℝ) :
    indicatorMatrix A = Matrix.of fun i j ↦ if 0 < A i j then 1 else 0 := by
  rfl

@[simp]
lemma indicatorMatrix_apply (A : Matrix N N ℝ) (i j : N) :
    indicatorMatrix A i j = if 0 < A i j then 1 else 0 := by
  rfl

/-- Smallest positive walk length `n ≥ 1` with `(A^n)_{rb} ≠ 0`, or `0` if none exists
(Section III-B step 2). -/
noncomputable def firstPathOrder [Fintype N] [DecidableEq N] (A : Matrix N N ℝ) (r b : N) : ℕ :=
  let _ := Classical.propDecidable (∃ n : ℕ, 1 ≤ n ∧ (A ^ n) r b ≠ 0)
  if h : ∃ n : ℕ, 1 ≤ n ∧ (A ^ n) r b ≠ 0 then Nat.find h else 0

lemma firstPathOrder_def [Fintype N] [DecidableEq N] (A : Matrix N N ℝ) (r b : N) :
    firstPathOrder A r b =
      let _ := Classical.propDecidable (∃ n : ℕ, 1 ≤ n ∧ (A ^ n) r b ≠ 0)
      if h : ∃ n : ℕ, 1 ≤ n ∧ (A ^ n) r b ≠ 0 then Nat.find h else 0 := by
  rfl

private lemma matrix_pow_apply_nonneg [Fintype N] [DecidableEq N] {A : Matrix N N ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : ∀ k : ℕ, ∀ i j : N, 0 ≤ (A ^ k) i j
  | 0, i, j => by
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | k + 1, i, j => by
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦
      mul_nonneg (hA i m) (matrix_pow_apply_nonneg hA k m j)

private lemma matrix_pow_apply_pos_iff_walk [Fintype N] [DecidableEq N] {G : SimpleGraph N}
    {A : Matrix N N ℝ} (hAnonneg : ∀ i j, 0 ≤ A i j)
    (hApos : ∀ i j, 0 < A i j ↔ G.Adj i j) :
    ∀ k : ℕ, ∀ i j : N, 0 < (A ^ k) i j ↔ ∃ w : G.Walk i j, w.length = k
  | 0, i, j => by
    rw [pow_zero, Matrix.one_apply]
    constructor
    · intro h
      split_ifs at h with hij
      · subst hij
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · linarith
    · rintro ⟨w, hw⟩
      have hij : i = j := by
        cases w with
        | nil => rfl
        | cons _ _ => simp at hw
      simp [hij]
  | k + 1, i, j => by
    rw [pow_succ', Matrix.mul_apply]
    have hterm : ∀ m : N, 0 ≤ A i m * (A ^ k) m j := fun m ↦
      mul_nonneg (hAnonneg i m) (matrix_pow_apply_nonneg hAnonneg k m j)
    constructor
    · intro hpos
      have hex : ∃ m ∈ (Finset.univ : Finset N), 0 < A i m * (A ^ k) m j := by
        by_contra hnone
        push Not at hnone
        have hsum_le : ∑ m : N, A i m * (A ^ k) m j ≤ 0 :=
          Finset.sum_nonpos fun m hm ↦ hnone m hm
        linarith
      rcases hex with ⟨m, _, hm⟩
      have hm1 : 0 < A i m := by
        by_contra hle
        have heq : A i m = 0 := le_antisymm (not_lt.mp hle) (hAnonneg i m)
        simp [heq] at hm
      have hm2 : 0 < (A ^ k) m j := by
        by_contra hle
        have heq : (A ^ k) m j = 0 :=
          le_antisymm (not_lt.mp hle) (matrix_pow_apply_nonneg hAnonneg k m j)
        simp [heq] at hm
      obtain ⟨w, hw⟩ := (matrix_pow_apply_pos_iff_walk hAnonneg hApos k m j).mp hm2
      exact ⟨SimpleGraph.Walk.cons ((hApos i m).mp hm1) w, by simp [hw]⟩
    · rintro ⟨w, hw⟩
      cases w with
      | nil => simp at hw
      | @cons _ m _ hadj w' =>
        have hlen : w'.length = k := by simpa using hw
        have hm1 : 0 < A i m := (hApos i m).mpr hadj
        have hm2 : 0 < (A ^ k) m j :=
          (matrix_pow_apply_pos_iff_walk hAnonneg hApos k m j).mpr ⟨w', hlen⟩
        have hm_pos : 0 < A i m * (A ^ k) m j := mul_pos hm1 hm2
        have hle : A i m * (A ^ k) m j ≤ ∑ x : N, A i x * (A ^ k) x j :=
          Finset.single_le_sum (fun x _ ↦ hterm x) (Finset.mem_univ m)
        linarith

/-- On a connected conductance graph `G` matching the nonzero pattern of `A`, `firstPathOrder A r b`
for `r ≠ b` equals the graph distance `G.dist r b ≥ 1`, and both `(A ^ n)_{rb}` and `(B ^ n)_{rb}`
are strictly positive. -/
theorem firstPathOrder_eq_dist [Fintype N] [DecidableEq N] {G : SimpleGraph N} {A : Matrix N N ℝ}
    (hAnonneg : ∀ i j, 0 ≤ A i j) (hApos : ∀ i j, 0 < A i j ↔ G.Adj i j)
    (hconn : G.Connected) {r b : N} (hrb : r ≠ b) :
    firstPathOrder A r b = G.dist r b ∧ 1 ≤ firstPathOrder A r b ∧
      0 < (A ^ firstPathOrder A r b) r b ∧
      0 < (indicatorMatrix A ^ firstPathOrder A r b) r b := by
  classical
  have hdist_ne : G.dist r b ≠ 0 := by
    intro h0
    rcases (G.dist_eq_zero_iff_eq_or_not_reachable).mp h0 with rfl | hnr
    · exact hrb rfl
    · exact hnr (hconn r b)
  obtain ⟨w, hw⟩ := G.exists_walk_of_dist_ne_zero hdist_ne
  have hposA_dist : 0 < (A ^ G.dist r b) r b :=
    (matrix_pow_apply_pos_iff_walk hAnonneg hApos (G.dist r b) r b).mpr ⟨w, hw⟩
  have hBnonneg : ∀ i j, 0 ≤ indicatorMatrix A i j := fun i j ↦ by
    rw [indicatorMatrix_apply]
    split_ifs <;> norm_num
  have hBpos : ∀ i j, 0 < indicatorMatrix A i j ↔ G.Adj i j := fun i j ↦ by
    rw [indicatorMatrix_apply, ← hApos i j]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ one_pos⟩
    · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun h0 ↦ absurd h0 h⟩
  have hposB_dist : 0 < (indicatorMatrix A ^ G.dist r b) r b :=
    (matrix_pow_apply_pos_iff_walk hBnonneg hBpos (G.dist r b) r b).mpr ⟨w, hw⟩
  have hex : ∃ n : ℕ, 1 ≤ n ∧ (A ^ n) r b ≠ 0 :=
    ⟨G.dist r b, Nat.pos_of_ne_zero hdist_ne, hposA_dist.ne'⟩
  have hfind_eq : firstPathOrder A r b = G.dist r b := by
    rw [firstPathOrder_def, dite_eq_left_of_eq_true (eq_true hex)]
    refine le_antisymm (Nat.find_min' _ ⟨Nat.pos_of_ne_zero hdist_ne, hposA_dist.ne'⟩) ?_
    have hspec := Nat.find_spec hex
    have hpos_f : 0 < (A ^ Nat.find hex) r b :=
      lt_of_le_of_ne (matrix_pow_apply_nonneg hAnonneg _ r b) hspec.2.symm
    obtain ⟨w', hw'⟩ := (matrix_pow_apply_pos_iff_walk hAnonneg hApos _ r b).mp hpos_f
    rw [← hw']
    exact G.dist_le w'
  refine ⟨hfind_eq, hfind_eq.symm ▸ Nat.pos_of_ne_zero hdist_ne, hfind_eq.symm ▸ hposA_dist,
    hfind_eq.symm ▸ hposB_dist⟩

/-- Direct retailer-to-consumer connection weight `ω(r, b)` (Section III-B step 2):
`γ * ((A^n)_{rb} / (B^n)_{rb})^{1/n} + n * ξ` where `n = firstPathOrder A r b`. -/
noncomputable def retailerEdgeWeight [Fintype N] [DecidableEq N] (A : Matrix N N ℝ) (γ ξ : ℝ)
    (r b : N) : ℝ :=
  let n := firstPathOrder A r b
  if n = 0 then 0
  else γ * ((A ^ n) r b / (indicatorMatrix A ^ n) r b) ^ (1 / (n : ℝ)) + (n : ℝ) * ξ

lemma retailerEdgeWeight_def [Fintype N] [DecidableEq N] (A : Matrix N N ℝ) (γ ξ : ℝ)
    (r b : N) :
    retailerEdgeWeight A γ ξ r b =
      let n := firstPathOrder A r b
      if n = 0 then 0
      else γ * ((A ^ n) r b / (indicatorMatrix A ^ n) r b) ^ (1 / (n : ℝ)) + (n : ℝ) * ξ := by
  rfl

/-- Positivity of `retailerEdgeWeight` whenever `γ > 0`, `ξ > 0`, `r ≠ b`, and `G` is connected. -/
theorem retailerEdgeWeight_pos [Fintype N] [DecidableEq N] {G : SimpleGraph N} {A : Matrix N N ℝ}
    (hAnonneg : ∀ i j, 0 ≤ A i j) (hApos : ∀ i j, 0 < A i j ↔ G.Adj i j)
    (hconn : G.Connected) {γ ξ : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ) {r b : N} (hrb : r ≠ b) :
    0 < retailerEdgeWeight A γ ξ r b := by
  obtain ⟨_, hn1, hA_n, hB_n⟩ := firstPathOrder_eq_dist hAnonneg hApos hconn hrb
  have hn0 : firstPathOrder A r b ≠ 0 := by omega
  rw [retailerEdgeWeight_def]
  dsimp only
  split_ifs with h0
  · exact absurd h0 hn0
  · have hdiv :
        0 < (A ^ firstPathOrder A r b) r b / (indicatorMatrix A ^ firstPathOrder A r b) r b :=
      div_pos hA_n hB_n
    have hrpow : 0 < ((A ^ firstPathOrder A r b) r b /
        (indicatorMatrix A ^ firstPathOrder A r b) r b) ^ (1 / (firstPathOrder A r b : ℝ)) :=
      Real.rpow_pos_of_pos hdiv _
    have hnR : (0 : ℝ) < (firstPathOrder A r b : ℝ) := Nat.cast_pos.mpr hn1
    nlinarith [mul_pos hγ hrpow, mul_pos hnR hξ]

/-- Aggregate consumer-to-consumer weight `ω(b_i, b_j) = γ A_{b_i b_j} + β ξ` if `A_{b_i b_j} > 0`
and `0` otherwise (Section III-B step 3). -/
noncomputable def consumerEdgeWeight (A : Matrix N N ℝ) (γ β ξ : ℝ) (b₁ b₂ : N) : ℝ :=
  if 0 < A b₁ b₂ then γ * A b₁ b₂ + β * ξ else 0

lemma consumerEdgeWeight_def (A : Matrix N N ℝ) (γ β ξ : ℝ) (b₁ b₂ : N) :
    consumerEdgeWeight A γ β ξ b₁ b₂ = if 0 < A b₁ b₂ then γ * A b₁ b₂ + β * ξ else 0 := by
  rfl

@[simp]
lemma consumerEdgeWeight_apply (A : Matrix N N ℝ) (γ β ξ : ℝ) (b₁ b₂ : N) :
    consumerEdgeWeight A γ β ξ b₁ b₂ = if 0 < A b₁ b₂ then γ * A b₁ b₂ + β * ξ else 0 := by
  rfl

/-- Symmetric edge weight `Sym2 N → ℝ` combining `retailerEdgeWeight` on retailer-consumer pairs
and `consumerEdgeWeight` on consumer-consumer pairs (Section III-B, symmetric adjacency `A`). -/
noncomputable def microgridPairWeight [Fintype N] [DecidableEq N] (A : Matrix N N ℝ)
    (hA : A.IsSymm) (R : Finset N) (γ β ξ : ℝ) : Sym2 N → ℝ :=
  Sym2.lift ⟨fun i j ↦
    if i ∈ R then if j ∈ R then 0 else retailerEdgeWeight A γ ξ i j
    else if j ∈ R then retailerEdgeWeight A γ ξ j i else consumerEdgeWeight A γ β ξ i j, by
    intro i j
    have hij : A i j = A j i := congrFun (congrFun hA j) i
    by_cases hi : i ∈ R <;> by_cases hj : j ∈ R
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj, consumerEdgeWeight_apply, hij]⟩

lemma microgridPairWeight_mk_retailer [Fintype N] [DecidableEq N] (A : Matrix N N ℝ)
    (hA : A.IsSymm) {R : Finset N} (γ β ξ : ℝ) {r b : N} (hr : r ∈ R) (hb : b ∉ R) :
    microgridPairWeight A hA R γ β ξ s(r, b) = retailerEdgeWeight A γ ξ r b := by
  simp [microgridPairWeight, hr, hb]

lemma microgridPairWeight_mk_consumer [Fintype N] [DecidableEq N] (A : Matrix N N ℝ)
    (hA : A.IsSymm) {R : Finset N} (γ β ξ : ℝ) {b₁ b₂ : N} (hb₁ : b₁ ∉ R) (hb₂ : b₂ ∉ R) :
    microgridPairWeight A hA R γ β ξ s(b₁, b₂) = consumerEdgeWeight A γ β ξ b₁ b₂ := by
  simp [microgridPairWeight, hb₁, hb₂]

/-- Retailer's derived cost-network graph `𝒢_r` (Section III-B, `root.tex:217, 291-306`):
connects retailer `r` directly to every non-retailer `b ∉ R` and connects non-retailer pairs
`b₁, b₂ ∉ R` with strictly positive conductance (`0 < A b₁ b₂ ∨ 0 < A b₂ b₁`, agreeing with
`0 < A b₁ b₂` when `A` is symmetric). -/
def retailerDerivedGraph (A : Matrix N N ℝ) (R : Finset N) (r : N) : SimpleGraph N where
  Adj u v :=
    u ≠ v ∧ ((u = r ∧ v ∉ R) ∨ (v = r ∧ u ∉ R) ∨
      (u ∉ R ∧ v ∉ R ∧ (0 < A u v ∨ 0 < A v u)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦
    ⟨hne.symm, by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h2, h1, h3.symm⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma retailerDerivedGraph_def (A : Matrix N N ℝ) (R : Finset N) (r : N) :
    retailerDerivedGraph A R r =
      { Adj := fun u v ↦
          u ≠ v ∧ ((u = r ∧ v ∉ R) ∨ (v = r ∧ u ∉ R) ∨
            (u ∉ R ∧ v ∉ R ∧ (0 < A u v ∨ 0 < A v u)))
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦
          ⟨hne.symm, by
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
            · exact Or.inr (Or.inl ⟨h1, h2⟩)
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr (Or.inr ⟨h2, h1, h3.symm⟩)⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by
  rfl

@[simp]
lemma retailerDerivedGraph_adj (A : Matrix N N ℝ) (R : Finset N) (r u v : N) :
    (retailerDerivedGraph A R r).Adj u v ↔
      u ≠ v ∧ ((u = r ∧ v ∉ R) ∨ (v = r ∧ u ∉ R) ∨
        (u ∉ R ∧ v ∉ R ∧ (0 < A u v ∨ 0 < A v u))) := by
  rfl

/-- Every non-retailer `b ∉ R` is directly adjacent to retailer `r ∈ R` in
`retailerDerivedGraph A R r` (Section III-B). -/
lemma retailerDerivedGraph_adj_of_notMem {A : Matrix N N ℝ} {R : Finset N} {r b : N}
    (hr : r ∈ R) (hb : b ∉ R) :
    (retailerDerivedGraph A R r).Adj r b :=
  ⟨fun hrb ↦ hb (hrb ▸ hr), Or.inl ⟨rfl, hb⟩⟩

/-- Every edge of `retailerDerivedGraph A R r` carries strictly positive `microgridPairWeight`
whenever the physical micro-grid `G` is connected and `γ, β, ξ > 0` (Section III-B). -/
theorem microgridPairWeight_pos_on_retailerDerivedGraph [Fintype N] [DecidableEq N]
    {G : SimpleGraph N} {A : Matrix N N ℝ} (hA : A.IsSymm)
    (hAnonneg : ∀ i j, 0 ≤ A i j) (hApos : ∀ i j, 0 < A i j ↔ G.Adj i j)
    (hconn : G.Connected) {R : Finset N} {r : N} (hr : r ∈ R)
    {γ β ξ : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hξ : 0 < ξ) :
    ∀ e ∈ (retailerDerivedGraph A R r).edgeSet, 0 < microgridPairWeight A hA R γ β ξ e := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, retailerDerivedGraph_adj] at he
    rcases he with ⟨huv, ⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨hu, hv, hAuv⟩⟩
    · rw [microgridPairWeight_mk_retailer A hA γ β ξ hr hv]
      exact retailerEdgeWeight_pos hAnonneg hApos hconn hγ hξ huv
    · rw [Sym2.eq_swap, microgridPairWeight_mk_retailer A hA γ β ξ hr hu]
      exact retailerEdgeWeight_pos hAnonneg hApos hconn hγ hξ huv.symm
    · rw [microgridPairWeight_mk_consumer A hA γ β ξ hu hv, consumerEdgeWeight_apply]
      have hpos : 0 < A u v := by
        rcases hAuv with h | h
        · exact h
        · have hij : A u v = A v u := congrFun (congrFun hA v) u
          rwa [hij]
      split_ifs
      nlinarith [mul_pos hγ hpos, mul_pos hβ hξ]

end CostNetworkWeights

section Example1

private lemma example1_isSpanningTree_of_connected_of_card {W : Type*} [Fintype W]
    {H : SimpleGraph W} (T : Finset (Sym2 W)) (hTH : (T : Set (Sym2 W)) ⊆ H.edgeSet)
    (hconn : (SimpleGraph.fromEdgeSet (T : Set (Sym2 W))).Connected)
    (hcard : T.card + 1 = Fintype.card W) :
    H.IsSpanningTree (T : Set (Sym2 W)) := by
  classical
  let G_T := SimpleGraph.fromEdgeSet (T : Set (Sym2 W))
  let _ : Fintype G_T.edgeSet := inferInstance
  let e0 : Fin G_T.edgeFinset.card ≃ ↥G_T.edgeFinset := G_T.edgeFinset.equivFin.symm
  have hB : G_T.IsSpanningTree (G_T.kruskalFinset e0 : Set (Sym2 W)) :=
    hconn.isSpanningTree_kruskalFinset e0
  have hBsub : G_T.kruskalFinset e0 ⊆ T := by
    intro e he
    have heG : e ∈ G_T.edgeSet := hB.1 he
    have hdj : Disjoint (T : Set (Sym2 W)) Sym2.diagSet :=
      Set.disjoint_left.mpr fun _ hx ↦ H.not_isDiag_of_mem_edgeSet (hTH hx)
    have hedge : G_T.edgeSet = (T : Set (Sym2 W)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr hdj]
    rw [hedge] at heG
    exact Finset.mem_coe.mp heG
  have hBcard : (G_T.kruskalFinset e0).card = T.card := by
    have h1 := hB.card_add_one
    omega
  have hBeq : G_T.kruskalFinset e0 = T := Finset.eq_of_subset_of_card_le hBsub hBcard.ge
  refine ⟨hTH, ?_⟩
  rw [← hBeq]
  exact hB.2

/-- Example 1 cost-network graph on `Fin 4` (`0 = r₁, 1 = b₁, 2 = b₂, 3 = b₃`) with the five
edges from `p4fig:examplegraph`: `(r₁, b₁)`, `(r₁, b₂)`, `(r₁, b₃)`, `(b₁, b₂)`, and
`(b₁, b₃)`. -/
def example1Graph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ¬((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
  symm := ⟨fun _ _ ⟨hne, hno⟩ ↦
    ⟨hne.symm, fun h ↦ hno (h.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩) (fun p ↦ Or.inl ⟨p.2, p.1⟩))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Edge weight function `ω` of Example 1 (`p4fig:examplegraph`): `ω(r₁, b₁) = 100`,
`ω(r₁, b₂) = 80`, `ω(r₁, b₃) = 90`, `ω(b₁, b₂) = 30`, and `ω(b₁, b₃) = 40`. -/
def example1Weight : Sym2 (Fin 4) → ℝ :=
  Sym2.lift ⟨fun x y ↦
    let a := min x.1 y.1
    let b := max x.1 y.1
    if a = 0 ∧ b = 1 then 100
    else if a = 0 ∧ b = 2 then 80
    else if a = 0 ∧ b = 3 then 90
    else if a = 1 ∧ b = 2 then 30
    else if a = 1 ∧ b = 3 then 40
    else 0, by
    intro x y
    simp only [min_comm, max_comm]⟩

lemma example1Graph_def :
    example1Graph =
      { Adj := fun i j ↦ i ≠ j ∧ ¬((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
        symm := ⟨fun _ _ ⟨hne, hno⟩ ↦
          ⟨hne.symm, fun h ↦ hno (h.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩)
            (fun p ↦ Or.inl ⟨p.2, p.1⟩))⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by
  rfl

@[simp]
lemma example1Graph_adj (i j : Fin 4) :
    example1Graph.Adj i j ↔ i ≠ j ∧ ¬((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) := by
  rfl

lemma example1Weight_def :
    example1Weight =
      Sym2.lift ⟨fun x y : Fin 4 ↦
        let a := min x.1 y.1
        let b := max x.1 y.1
        if a = 0 ∧ b = 1 then 100
        else if a = 0 ∧ b = 2 then 80
        else if a = 0 ∧ b = 3 then 90
        else if a = 1 ∧ b = 2 then 30
        else if a = 1 ∧ b = 3 then 40
        else 0, by
        intro x y
        simp only [min_comm, max_comm]⟩ := by
  rfl

@[simp]
lemma example1Weight_apply (x y : Fin 4) :
    example1Weight s(x, y) =
      let a := min x.1 y.1
      let b := max x.1 y.1
      if a = 0 ∧ b = 1 then 100
      else if a = 0 ∧ b = 2 then 80
      else if a = 0 ∧ b = 3 then 90
      else if a = 1 ∧ b = 2 then 30
      else if a = 1 ∧ b = 3 then 40
      else 0 := by
  rfl

private lemma example1_induce_univ_connected :
    (example1Graph.induce ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))).Connected := by
  let v0 : ↥((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) := ⟨0, by simp⟩
  have hv : ∀ x : ↥((Finset.univ : Finset (Fin 4)) : Set (Fin 4)),
      (example1Graph.induce ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))).Reachable v0 x := by
    rintro ⟨x, hx⟩
    fin_cases x
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by simp [example1Graph, v0])
    · exact SimpleGraph.Adj.reachable (by simp [example1Graph, v0])
    · exact SimpleGraph.Adj.reachable (by simp [example1Graph, v0])
  exact { preconnected := fun x y ↦ (hv x).symm.trans (hv y), nonempty := ⟨v0⟩ }

/-- Example 1 MST cost calculation: `c(S_{r₁}) = 80 + 30 + 40 = 150`. -/
theorem example1_mcstCost_eq_150 :
    example1Graph.mcstCost example1Weight Finset.univ = 150 := by
  classical
  let U : Finset (Fin 4) := Finset.univ
  let v0 : ↥(U : Set (Fin 4)) := ⟨0, by simp [U]⟩
  let v1 : ↥(U : Set (Fin 4)) := ⟨1, by simp [U]⟩
  let v2 : ↥(U : Set (Fin 4)) := ⟨2, by simp [U]⟩
  let v3 : ↥(U : Set (Fin 4)) := ⟨3, by simp [U]⟩
  have hv_ne : ∀ {a b : Fin 4} {ha hb},
      a ≠ b → (⟨a, ha⟩ : ↥(U : Set (Fin 4))) ≠ ⟨b, hb⟩ :=
    fun h heq ↦ h (congrArg Subtype.val heq)
  have hupper : example1Graph.mcstCost example1Weight U ≤ 150 := by
    let T_ex : Finset (Sym2 ↥(U : Set (Fin 4))) := {s(v0, v2), s(v2, v1), s(v1, v3)}
    have hTH : (T_ex : Set _) ⊆ (example1Graph.induce (U : Set (Fin 4))).edgeSet := by
      intro e he
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | hmem
      · simp [example1Graph, v0, v2]
      · rcases Finset.mem_insert.mp hmem with rfl | hmem2
        · simp [example1Graph, v2, v1]
        · rw [Finset.mem_singleton.mp hmem2]
          simp [example1Graph, v1, v3]
    have hTconn :
        (SimpleGraph.fromEdgeSet (T_ex : Set (Sym2 ↥(U : Set (Fin 4))))).Connected := by
      have h02 : (SimpleGraph.fromEdgeSet (T_ex : Set _)).Adj v0 v2 :=
        (SimpleGraph.fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
          hv_ne (by decide)⟩
      have h21 : (SimpleGraph.fromEdgeSet (T_ex : Set _)).Adj v2 v1 :=
        (SimpleGraph.fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hv_ne (by decide)⟩
      have h13 : (SimpleGraph.fromEdgeSet (T_ex : Set _)).Adj v1 v3 :=
        (SimpleGraph.fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
          hv_ne (by decide)⟩
      have hv : ∀ x : ↥(U : Set (Fin 4)),
          (SimpleGraph.fromEdgeSet (T_ex : Set (Sym2 ↥(U : Set (Fin 4))))).Reachable v0 x := by
        rintro ⟨x, hx⟩
        fin_cases x
        · exact SimpleGraph.Reachable.refl _
        · exact (SimpleGraph.Adj.reachable h02).trans (SimpleGraph.Adj.reachable h21)
        · exact SimpleGraph.Adj.reachable h02
        · exact ((SimpleGraph.Adj.reachable h02).trans (SimpleGraph.Adj.reachable h21)).trans
            (SimpleGraph.Adj.reachable h13)
      exact { preconnected := fun x y ↦ (hv x).symm.trans (hv y), nonempty := ⟨v0⟩ }
    have hne1 : s(v0, v2) ∉ ({s(v2, v1), s(v1, v3)} : Finset _) := by
      have hs_ne : ∀ {a b c d : Fin 4} {ha hb hc hd},
          s((⟨a, ha⟩ : ↥(U : Set (Fin 4))), ⟨b, hb⟩) = s(⟨c, hc⟩, ⟨d, hd⟩) →
            s(a, b) = s(c, d) := fun h ↦ by
        simpa [Sym2.map_mk] using congrArg (Sym2.map Subtype.val) h
      intro h
      rcases Finset.mem_insert.mp h with h1 | h1
      · exact absurd (hs_ne h1) (by decide)
      · exact absurd (hs_ne (Finset.mem_singleton.mp h1)) (by decide)
    have hne2 : s(v2, v1) ≠ s(v1, v3) := by
      intro h
      have h1 : s((2 : Fin 4), 1) = s(1, 3) := by
        simpa [Sym2.map_mk, v1, v2, v3] using congrArg (Sym2.map Subtype.val) h
      exact absurd h1 (by decide)
    have hTcard : T_ex.card + 1 = Fintype.card ↥(U : Set (Fin 4)) := by
      have hcU : Fintype.card ↥(U : Set (Fin 4)) = 4 := by simp [U]
      rw [Finset.card_insert_of_notMem hne1, Finset.card_pair hne2, hcU]
    have hT : (example1Graph.induce (U : Set (Fin 4))).IsSpanningTree (T_ex : Set _) :=
      example1_isSpanningTree_of_connected_of_card T_ex hTH hTconn hTcard
    refine le_trans (example1Graph.mcstCost_le_sum_of_isSpanningTree example1Weight hT) ?_
    rw [Finset.sum_insert hne1, Finset.sum_pair hne2]
    simp only [Sym2.map_mk, example1Weight, Sym2.lift_mk, v0, v1, v2, v3]
    norm_num
  have hlower : 150 ≤ example1Graph.mcstCost example1Weight U := by
    obtain ⟨T, hT, hsum⟩ := example1Graph.exists_isSpanningTree_mcstCost example1Weight
      example1_induce_univ_connected
    rw [← hsum]
    have hedge_ge30 : ∀ e ∈ T, 30 ≤ example1Weight (e.map Subtype.val) := by
      intro e he
      have heG := hT.1 (Finset.mem_coe.mpr he)
      induction e using Sym2.ind with
      | _ x y =>
        rcases x with ⟨x, hx⟩
        rcases y with ⟨y, hy⟩
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj, example1Graph] at heG
        fin_cases x <;> fin_cases y <;> dsimp only at heG ⊢ <;>
          simp only [Sym2.map_mk, example1Weight, Sym2.lift_mk] <;>
          first | (norm_num; done) | (simp [Fin.ext_iff] at heG)
    have hroot_ge80 : ∀ u : ↥(U : Set (Fin 4)), s(v0, u) ∈ T →
        80 ≤ example1Weight (s(v0, u).map Subtype.val) := by
      intro ⟨u, hu⟩ he
      have heG := hT.1 (Finset.mem_coe.mpr he)
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj, example1Graph, v0] at heG
      fin_cases u <;> dsimp only at heG ⊢
      · exact absurd heG (by simp)
      · simp [example1Weight, v0]; norm_num
      · simp [example1Weight, v0]
      · simp [example1Weight, v0]; norm_num
    have hv3_cases : ∀ u : ↥(U : Set (Fin 4)), s(v3, u) ∈ T →
        (u = v0 ∧ example1Weight (s(v3, u).map Subtype.val) = 90) ∨
        (u = v1 ∧ example1Weight (s(v3, u).map Subtype.val) = 40) := by
      intro ⟨u, hu⟩ he
      have heG := hT.1 (Finset.mem_coe.mpr he)
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj, example1Graph, v3] at heG
      fin_cases u <;> dsimp only at heG ⊢
      · left; refine ⟨rfl, ?_⟩; dsimp only [v3]; simp [example1Weight]
      · right; refine ⟨rfl, ?_⟩; dsimp only [v3]; simp [example1Weight]
      · simp at heG
      · simp at heG
    have hex_inc : ∀ a b : ↥(U : Set (Fin 4)), a ≠ b → ∃ u, s(a, u) ∈ T := by
      intro a b hab
      obtain ⟨wk⟩ := hT.2.connected a b
      cases wk with
      | nil => exact absurd rfl hab
      | @cons _ u _ hadj _ =>
        exact ⟨u, Finset.mem_coe.mp ((SimpleGraph.fromEdgeSet_adj _).mp hadj).1⟩
    obtain ⟨u0, he0_mem⟩ := hex_inc v0 v1 (hv_ne (by decide))
    obtain ⟨u3, he3_mem⟩ := hex_inc v3 v1 (hv_ne (by decide))
    have hcardT : T.card = 3 := by
      have h := hT.card_add_one
      have hcU : Fintype.card ↥(U : Set (Fin 4)) = 4 := by simp [U]
      rw [hcU] at h
      omega
    by_cases heq : s(v0, u0) = s(v3, u3)
    · have hu3_v0 : u3 = v0 := by
        rcases Sym2.eq_iff.mp heq with ⟨h03, _⟩ | ⟨h0u3, _⟩
        · have hv := congrArg Subtype.val h03
          simp [v0, v3] at hv
        · exact h0u3.symm
      have hw90 : example1Weight (s(v3, u3).map Subtype.val) = 90 := by
        rcases hv3_cases u3 he3_mem with ⟨_, h90⟩ | ⟨hu3_v1, _⟩
        · exact h90
        · have hv := congrArg Subtype.val (hu3_v0.symm.trans hu3_v1)
          simp [v0, v1] at hv
      have hrest : 60 ≤ ∑ e ∈ T.erase s(v3, u3), example1Weight (e.map Subtype.val) := by
        have h1 : ∑ _e ∈ T.erase s(v3, u3), (30 : ℝ) ≤
            ∑ e ∈ T.erase s(v3, u3), example1Weight (e.map Subtype.val) :=
          Finset.sum_le_sum fun e he ↦ hedge_ge30 e (Finset.mem_of_mem_erase he)
        have hc : (T.erase s(v3, u3)).card = 2 := by
          rw [Finset.card_erase_of_mem he3_mem, hcardT]
        rw [Finset.sum_const, nsmul_eq_mul, hc] at h1
        norm_num at h1
        exact h1
      rw [← Finset.add_sum_erase T (fun e ↦ example1Weight (e.map Subtype.val)) he3_mem]
      linarith
    · have he3_erase : s(v3, u3) ∈ T.erase s(v0, u0) :=
        Finset.mem_erase.mpr ⟨Ne.symm heq, he3_mem⟩
      have hw0 : 80 ≤ example1Weight (s(v0, u0).map Subtype.val) := hroot_ge80 u0 he0_mem
      have hw3 : 40 ≤ example1Weight (s(v3, u3).map Subtype.val) := by
        rcases hv3_cases u3 he3_mem with ⟨_, h90⟩ | ⟨_, h40⟩ <;> linarith
      have hrest : 30 ≤ ∑ e ∈ (T.erase s(v0, u0)).erase s(v3, u3),
          example1Weight (e.map Subtype.val) := by
        have h1 : ∑ _e ∈ (T.erase s(v0, u0)).erase s(v3, u3), (30 : ℝ) ≤
            ∑ e ∈ (T.erase s(v0, u0)).erase s(v3, u3), example1Weight (e.map Subtype.val) :=
          Finset.sum_le_sum fun e he ↦
            hedge_ge30 e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))
        have hc : ((T.erase s(v0, u0)).erase s(v3, u3)).card = 1 := by
          rw [Finset.card_erase_of_mem he3_erase, Finset.card_erase_of_mem he0_mem, hcardT]
        rw [Finset.sum_const, nsmul_eq_mul, hc] at h1
        norm_num at h1
        exact h1
      rw [← Finset.add_sum_erase T (fun e ↦ example1Weight (e.map Subtype.val)) he0_mem,
        ← Finset.add_sum_erase (T.erase s(v0, u0)) (fun e ↦ example1Weight (e.map Subtype.val))
          he3_erase]
      linarith
  exact le_antisymm hupper hlower

/-- Explicit list of all 8 spanning trees of `example1Graph`. -/
def example1SpanningTrees : Finset (Finset (Sym2 (Fin 4))) :=
  { {s(0, 1), s(0, 2), s(0, 3)},
    {s(0, 1), s(0, 2), s(1, 3)},
    {s(0, 1), s(0, 3), s(1, 2)},
    {s(0, 1), s(1, 2), s(1, 3)},
    {s(0, 2), s(0, 3), s(1, 2)},
    {s(0, 2), s(0, 3), s(1, 3)},
    {s(0, 2), s(1, 2), s(1, 3)},
    {s(0, 3), s(1, 2), s(1, 3)} }

private def example1EdgeVec : Fin 5 → Sym2 (Fin 4) :=
  ![s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3)]

private def example1IndexTrees : Finset (Finset (Fin 5)) :=
  { {0, 1, 2}, {0, 1, 4}, {0, 2, 3}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4} }

private lemma example1EdgeVec_inj : Function.Injective example1EdgeVec := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [example1EdgeVec] at h <;> rfl

private lemma example1_tree_connected_of_mem {T : Finset (Sym2 (Fin 4))}
    (hT : T ∈ example1SpanningTrees) :
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).Connected := by
  have h1 : ∀ {a b : Fin 4}, s(a, b) ∈ T → a ≠ b →
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).Reachable a b := fun hab hne ↦
    SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr hab, hne⟩)
  have h2 : ∀ {a b : Fin 4}, s(b, a) ∈ T → a ≠ b →
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).Reachable a b := fun hab hne ↦
    (h1 hab hne.symm).symm
  have hv : ∀ r0 : Fin 4,
      (∀ x : Fin 4, (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).Reachable r0 x) →
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).Connected := fun r0 h ↦
    { preconnected := fun u v ↦ (h u).symm.trans (h v), nonempty := ⟨r0⟩ }
  simp only [example1SpanningTrees, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine hv 0 fun x ↦ ?_; fin_cases x
    exacts [.refl _, h1 (by simp) (by decide), h1 (by simp) (by decide), h1 (by simp) (by decide)]
  · refine hv 0 fun x ↦ ?_; fin_cases x
    exacts [.refl _, h1 (by simp) (by decide), h1 (by simp) (by decide),
      (h1 (b := 1) (by simp) (by decide)).trans (h1 (by simp) (by decide))]
  · refine hv 0 fun x ↦ ?_; fin_cases x
    exacts [.refl _, h1 (by simp) (by decide),
      (h1 (b := 1) (by simp) (by decide)).trans (h1 (by simp) (by decide)),
        h1 (by simp) (by decide)]
  · refine hv 1 fun x ↦ ?_; fin_cases x
    exacts [h2 (by simp) (by decide), .refl _, h1 (by simp) (by decide), h1 (by simp) (by decide)]
  · refine hv 0 fun x ↦ ?_; fin_cases x
    exacts [.refl _, (h1 (b := 2) (by simp) (by decide)).trans (h2 (by simp) (by decide)),
      h1 (by simp) (by decide), h1 (by simp) (by decide)]
  · refine hv 0 fun x ↦ ?_; fin_cases x
    exacts [.refl _, (h1 (b := 3) (by simp) (by decide)).trans (h2 (by simp) (by decide)),
      h1 (by simp) (by decide), h1 (by simp) (by decide)]
  · refine hv 2 fun x ↦ ?_; fin_cases x
    exacts [h2 (by simp) (by decide), h2 (by simp) (by decide), .refl _,
      (h2 (b := 1) (by simp) (by decide)).trans (h1 (by simp) (by decide))]
  · refine hv 3 fun x ↦ ?_; fin_cases x
    exacts [h2 (by simp) (by decide), h2 (by simp) (by decide),
      (h2 (b := 1) (by simp) (by decide)).trans (h1 (by simp) (by decide)), .refl _]

/-- Exact characterization of spanning trees of `example1Graph`. -/
theorem example1_isSpanningTree_iff (T : Finset (Sym2 (Fin 4))) :
    example1Graph.IsSpanningTree (T : Set (Sym2 (Fin 4))) ↔ T ∈ example1SpanningTrees := by
  constructor
  · intro hT
    have hsub : T ⊆ Finset.univ.image example1EdgeVec := by
      intro e he
      have heG := hT.1 (Finset.mem_coe.mpr he)
      induction e using Sym2.ind with
      | _ x y =>
        simp only [SimpleGraph.mem_edgeSet, example1Graph] at heG
        fin_cases x <;> fin_cases y <;> dsimp only at heG ⊢
        all_goals
          first
          | exact absurd heG (by decide)
          | exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by decide⟩
          | exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by decide⟩
          | exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, by decide⟩
          | exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, by decide⟩
          | exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, by decide⟩
    have hcard : T.card = 3 := by
      have h := hT.card_add_one
      simp only [Fintype.card_fin] at h
      omega
    have hinc : ∀ v : Fin 4, v ≠ 0 → ∃ u : Fin 4, s(v, u) ∈ T ∧ example1Graph.Adj v u := by
      intro v hv0
      obtain ⟨wk⟩ := hT.2.connected v 0
      cases wk with
      | nil => exact absurd rfl hv0
      | @cons _ u _ hadj _ =>
        have huT : s(v, u) ∈ T := Finset.mem_coe.mp ((SimpleGraph.fromEdgeSet_adj _).mp hadj).1
        exact ⟨u, huT, hT.1 (Finset.mem_coe.mpr huT)⟩
    have h2 : s((0 : Fin 4), 2) ∈ T ∨ s((1 : Fin 4), 2) ∈ T := by
      obtain ⟨u, huT, huG⟩ := hinc 2 (by decide)
      fin_cases u <;> simp [example1Graph] at huG
      · left; simpa [Sym2.eq_swap] using huT
      · right; simpa [Sym2.eq_swap] using huT
    have h3 : s((0 : Fin 4), 3) ∈ T ∨ s((1 : Fin 4), 3) ∈ T := by
      obtain ⟨u, huT, huG⟩ := hinc 3 (by decide)
      fin_cases u <;> simp [example1Graph] at huG
      · left; simpa [Sym2.eq_swap] using huT
      · right; simpa [Sym2.eq_swap] using huT
    let S : Finset (Fin 5) := Finset.univ.filter fun k ↦ example1EdgeVec k ∈ T
    have hST : S.image example1EdgeVec = T := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact ⟨fun ⟨k, hk, h⟩ ↦ h ▸ hk, fun he ↦ by
        rcases Finset.mem_image.mp (hsub he) with ⟨k, _, rfl⟩; exact ⟨k, he, rfl⟩⟩
    have hScard : S.card = 3 := by
      rw [← hST, Finset.card_image_of_injective S example1EdgeVec_inj] at hcard
      exact hcard
    have hS2 : (1 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S := by
      simpa [S, show example1EdgeVec 1 = s(0, 2) from rfl,
        show example1EdgeVec 3 = s(1, 2) from rfl] using h2
    have hS3 : (2 : Fin 5) ∈ S ∨ (4 : Fin 5) ∈ S := by
      simpa [S, show example1EdgeVec 2 = s(0, 3) from rfl,
        show example1EdgeVec 4 = s(1, 3) from rfl] using h3
    have hSfin : ∀ X ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3,
        ((1 : Fin 5) ∈ X ∨ (3 : Fin 5) ∈ X) → ((2 : Fin 5) ∈ X ∨ (4 : Fin 5) ∈ X) →
        X ∈ example1IndexTrees := by decide
    have hSmem : S ∈ example1IndexTrees :=
      hSfin S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩) hS2 hS3
    rw [← hST]
    simp only [example1IndexTrees, Finset.mem_insert, Finset.mem_singleton] at hSmem
    rcases hSmem with hS | hS | hS | hS | hS | hS | hS | hS <;>
      rw [hS] <;> decide
  · intro hT
    have hsub : (T : Set (Sym2 (Fin 4))) ⊆ example1Graph.edgeSet := by
      simp only [example1SpanningTrees, Finset.mem_insert, Finset.mem_singleton] at hT
      intro e he
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he <;>
        rcases he with rfl | rfl | rfl <;> simp [example1Graph]
    have hcard : T.card + 1 = Fintype.card (Fin 4) := by
      simp only [example1SpanningTrees, Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact example1_isSpanningTree_of_connected_of_card T hsub (example1_tree_connected_of_mem hT)
      hcard

/-- Spanning-tree count verification for Example 1 (`root.tex:268`): `example1Graph` has
exactly `8` spanning trees (whereas the prose states "seven possible trees"). -/
theorem example1_spanningTrees_card_eq_eight :
    example1SpanningTrees.card = 8 ∧
      ∀ T : Finset (Sym2 (Fin 4)),
        example1Graph.IsSpanningTree (T : Set (Sym2 (Fin 4))) ↔ T ∈ example1SpanningTrees :=
  ⟨by decide, example1_isSpanningTree_iff⟩

end Example1

end Papers.arxiv_2407_10144
