module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oisín M. Morrison, Federico Pichi, Jan S.
   Hesthaven, "GFN: A graph feedforward network for resolution-invariant reduced operator
   learning in multifidelity applications", arXiv:2406.03569, https://arxiv.org/abs/2406.03569.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03569.Mesh

/-!
# Simplified GFN Transforms, Hierarchical Meshes, Self-Consistency, and Algorithms

This module formalizes the simplified expansive and agglomerative Graph Feedforward Network (GFN)
weight transforms, hierarchical and bijective mesh properties, self-consistency of an expansive
transform followed by its reverse, and the explicit loop algorithms of Morrison, Pichi, and
Hesthaven (`arXiv:2406.03569`, Sections 4.2, 5.1.1, and Appendices A.2–A.4).

## Main declarations

- Expansive simplifications: `eitherLeftFinset_eq_leftInFinset_of_expansive`,
  `eitherLeftFinset_eq_singleton_of_expansive`, `card_rightInFinset_le_one_of_expansive`,
  `eitherRightFinset_eq_leftOutFinset_of_expansive`, `gfnEncWeight_eq_expansive`,
  `gfnEncLayer_eq_expansive`, `gfnDecWeight_eq_expansive`, `gfnDecBias_eq_expansive`,
  `gfnDecLayer_eq_expansive`.
- Agglomerative simplifications: `eitherLeftFinset_eq_rightInFinset_of_agglomerative`,
  `card_leftOutFinset_le_one_of_agglomerative`,
  `eitherRightFinset_eq_rightOutFinset_of_agglomerative`,
  `eitherRightFinset_eq_singleton_of_agglomerative`,
  `card_eitherRightFinset_eq_one_of_agglomerative`, `gfnEncWeight_eq_agglomerative`,
  `gfnEncLayer_eq_agglomerative`, `gfnDecWeight_eq_agglomerative`,
  `gfnDecBias_eq_agglomerative`, `gfnDecLayer_eq_agglomerative`.
- Hierarchical & bijective meshes: `isExpansive_of_nodes_subset`,
  `isAgglomerative_of_nodes_subset`, `nnEquivOfExpansiveAgglomerative`,
  `node_count_eq_of_expansive_agglomerative`, and weight-permutation formulas.
- Self-consistency: `gfnEncWeight_self_consistent`, `gfnEncLayer_self_consistent`,
  `gfnDecWeight_self_consistent`, `gfnDecBias_self_consistent`, `gfnDecLayer_self_consistent`.
- Loop algorithms: `expandCounts`, `expandAlgo`, `expandAlgo_eq_expansive`, `agglomerateAlgo`,
  `agglomerateAlgo_eq_agglomerative`, `agglomerateAlgoLiteralEnc`.

## Source correspondence

From `main.tex` (`arXiv:2406.03569`):

- Section 4.2.1 & Appendix A.2: expansive
  simplification theorems.
- Section 4.2.2 & Appendix A.3: agglomerative
  simplification theorems.
- Section 4.2.3: hierarchical meshes and bijective case.
- Section 5.1.1 & Appendix A.4: self-consistency.
- Algorithms 1 & 2: `expandCounts`,
  `expandAlgo`, `agglomerateAlgo`, and `agglomerateAlgoLiteralEnc`.

## Formalization Notes

In `agglomerateAlgo`, the encoder-weight loop update accumulates a running sum to match the
agglomerative encoder formula; the literal overwrite from the printed pseudocode is also defined
as `agglomerateAlgoLiteralEnc` for refutation in `Papers/arxiv_2406_03569/Errata.lean`.
-/

public section

namespace Papers.arxiv_2406_03569

open NeuralNetwork

/-! ### Simplified Expansive Equations -/

section Expansive

variable {X : Type*} [MetricSpace X] {N_o N_n L : ℕ}

/-- Under an expansive transform, the either-arrow neighbourhood of `j` in `M_o` coincides with
its left-arrow neighbourhood. -/
theorem eitherLeftFinset_eq_leftInFinset_of_expansive {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (j : Fin N_n) :
    eitherLeftFinset M_o M_n j = leftInFinset M_o M_n j := by
  ext k
  rw [mem_eitherLeftFinset, eitherArrow_iff, mem_leftInFinset]
  exact ⟨fun hk ↦ hk.elim id (fun hr ↦ (isExpansive_iff M_o M_n).mp hexp k j hr), Or.inl⟩

/-- Under an expansive transform with unique left nearest neighbours, at most one node of `M_o`
has `j` as a nearest neighbour in `M_n`. -/
theorem card_rightInFinset_le_one_of_expansive {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (h : HasUniqueLeftNN M_o M_n) (j : Fin N_n) :
    (rightInFinset M_o M_n j).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
  have hl₁ : LeftArrow M_o M_n k₁ j :=
    (isExpansive_iff M_o M_n).mp hexp k₁ j ((mem_rightInFinset M_o M_n k₁ j).mp hk₁)
  have hl₂ : LeftArrow M_o M_n k₂ j :=
    (isExpansive_iff M_o M_n).mp hexp k₂ j ((mem_rightInFinset M_o M_n k₂ j).mp hk₂)
  rw [(leftArrow_iff_eq_nnLeft M_o M_n h k₁ j).mp hl₁,
    (leftArrow_iff_eq_nnLeft M_o M_n h k₂ j).mp hl₂]

/-- Under an expansive transform with unique left nearest neighbours, the either-arrow
neighbourhood of `j` in `M_o` is the singleton `{nnLeft M_o M_n h j}`. -/
theorem eitherLeftFinset_eq_singleton_of_expansive {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (h : HasUniqueLeftNN M_o M_n) (j : Fin N_n) :
    eitherLeftFinset M_o M_n j = {nnLeft M_o M_n h j} := by
  rw [eitherLeftFinset_eq_leftInFinset_of_expansive hexp j, leftInFinset_eq_singleton M_o M_n h j]

/-- Under an expansive transform, the either-arrow neighbourhood of `k` in `M_n` coincides with
its left-arrow outgoing neighbourhood. -/
theorem eitherRightFinset_eq_leftOutFinset_of_expansive {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (k : Fin N_o) :
    eitherRightFinset M_o M_n k = leftOutFinset M_o M_n k := by
  ext h
  rw [mem_eitherRightFinset, eitherArrow_iff, mem_leftOutFinset]
  exact ⟨fun hh ↦ hh.elim id (fun hr ↦ (isExpansive_iff M_o M_n).mp hexp k h hr), Or.inl⟩

/-- Under an expansive transform with unique left nearest neighbours, the general GFN encoder
weight transform reduces to the simplified expansive encoder weight formula. -/
theorem gfnEncWeight_eq_expansive {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (h : HasUniqueLeftNN M_o M_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) :
    gfnEncWeight M_o M_n W_e = expansiveEncWeight M_o M_n h W_e := by
  ext i j
  rw [gfnEncWeight_apply, expansiveEncWeight_apply,
    eitherLeftFinset_eq_singleton_of_expansive hexp h j, Finset.sum_singleton,
    eitherRightFinset_eq_leftOutFinset_of_expansive hexp]

/-- Under an expansive transform with unique left nearest neighbours, the general GFN encoder
layer transform reduces to the simplified expansive encoder layer transform. -/
theorem gfnEncLayer_eq_expansive {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (h : HasUniqueLeftNN M_o M_n)
    (enc : AffineLayer N_o L) :
    gfnEncLayer M_o M_n enc = expansiveEncLayer M_o M_n h enc := by
  ext i j
  · simp [gfnEncWeight_eq_expansive hexp h]
  · simp

/-- Under an expansive transform with unique left nearest neighbours, the general GFN decoder
weight transform reduces to the simplified expansive decoder weight formula. -/
theorem gfnDecWeight_eq_expansive {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (h : HasUniqueLeftNN M_o M_n)
    (W_d : Matrix (Fin N_o) (Fin L) ℝ) :
    gfnDecWeight M_o M_n W_d = expansiveDecWeight M_o M_n h W_d := by
  ext i j
  rw [gfnDecWeight_apply, expansiveDecWeight_apply,
    eitherLeftFinset_eq_singleton_of_expansive hexp h i, Finset.sum_singleton,
    Finset.card_singleton, Nat.cast_one, div_one]

/-- Under an expansive transform with unique left nearest neighbours, the general GFN decoder
bias transform reduces to the simplified expansive decoder bias formula. -/
theorem gfnDecBias_eq_expansive {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (h : HasUniqueLeftNN M_o M_n)
    (b_d : Fin N_o → ℝ) :
    gfnDecBias M_o M_n b_d = expansiveDecBias M_o M_n h b_d := by
  ext i
  rw [gfnDecBias_apply, expansiveDecBias_apply,
    eitherLeftFinset_eq_singleton_of_expansive hexp h i, Finset.sum_singleton,
    Finset.card_singleton, Nat.cast_one, div_one]

/-- Under an expansive transform with unique left nearest neighbours, the general GFN decoder
layer transform reduces to the simplified expansive decoder layer transform. -/
theorem gfnDecLayer_eq_expansive {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (h : HasUniqueLeftNN M_o M_n)
    (dec : AffineLayer L N_o) :
    gfnDecLayer M_o M_n dec = expansiveDecLayer M_o M_n h dec := by
  ext i j
  · simp [gfnDecWeight_eq_expansive hexp h]
  · simp [gfnDecBias_eq_expansive hexp h]

end Expansive

/-! ### Simplified Agglomerative Equations -/

section Agglomerative

variable {X : Type*} [MetricSpace X] {N_o N_n L : ℕ}

/-- Under an agglomerative transform, the either-arrow neighbourhood of `j` in `M_o` coincides
with its right-arrow incoming neighbourhood. -/
theorem eitherLeftFinset_eq_rightInFinset_of_agglomerative {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hagg : IsAgglomerative M_o M_n) (j : Fin N_n) :
    eitherLeftFinset M_o M_n j = rightInFinset M_o M_n j := by
  ext k
  rw [mem_eitherLeftFinset, eitherArrow_iff, mem_rightInFinset]
  exact ⟨fun hk ↦ hk.elim (fun hl ↦ (isAgglomerative_iff M_o M_n).mp hagg k j hl) id, Or.inr⟩

/-- Under an agglomerative transform with unique right nearest neighbours, at most one node of
`M_n` has `k` as a nearest neighbour in `M_o`. -/
theorem card_leftOutFinset_le_one_of_agglomerative {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hagg : IsAgglomerative M_o M_n) (h : HasUniqueRightNN M_o M_n) (k : Fin N_o) :
    (leftOutFinset M_o M_n k).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun h₁ hh₁ h₂ hh₂ ↦ ?_
  have hr₁ : RightArrow M_o M_n k h₁ :=
    (isAgglomerative_iff M_o M_n).mp hagg k h₁ ((mem_leftOutFinset M_o M_n k h₁).mp hh₁)
  have hr₂ : RightArrow M_o M_n k h₂ :=
    (isAgglomerative_iff M_o M_n).mp hagg k h₂ ((mem_leftOutFinset M_o M_n k h₂).mp hh₂)
  rw [(rightArrow_iff_eq_nnRight M_o M_n h k h₁).mp hr₁,
    (rightArrow_iff_eq_nnRight M_o M_n h k h₂).mp hr₂]

/-- Under an agglomerative transform, the either-arrow neighbourhood of `k` in `M_n` coincides
with its right-arrow outgoing neighbourhood. -/
theorem eitherRightFinset_eq_rightOutFinset_of_agglomerative {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hagg : IsAgglomerative M_o M_n) (k : Fin N_o) :
    eitherRightFinset M_o M_n k = rightOutFinset M_o M_n k := by
  ext j
  rw [mem_eitherRightFinset, eitherArrow_iff, mem_rightOutFinset]
  exact ⟨fun hj ↦ hj.elim (fun hl ↦ (isAgglomerative_iff M_o M_n).mp hagg k j hl) id, Or.inr⟩

/-- Under an agglomerative transform with unique right nearest neighbours, the either-arrow
neighbourhood of `k` in `M_n` is the singleton `{nnRight M_o M_n h k}`. -/
theorem eitherRightFinset_eq_singleton_of_agglomerative {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hagg : IsAgglomerative M_o M_n) (h : HasUniqueRightNN M_o M_n) (k : Fin N_o) :
    eitherRightFinset M_o M_n k = {nnRight M_o M_n h k} := by
  rw [eitherRightFinset_eq_rightOutFinset_of_agglomerative hagg k,
    rightOutFinset_eq_singleton M_o M_n h k]

/-- Under an agglomerative transform with unique right nearest neighbours, every node `k` of `M_o`
has either-arrow degree `1` in `M_n`. -/
theorem card_eitherRightFinset_eq_one_of_agglomerative {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hagg : IsAgglomerative M_o M_n) (h : HasUniqueRightNN M_o M_n) (k : Fin N_o) :
    (eitherRightFinset M_o M_n k).card = 1 := by
  rw [eitherRightFinset_eq_singleton_of_agglomerative hagg h k, Finset.card_singleton]

/-- Under an agglomerative transform with unique right nearest neighbours, the general GFN encoder
weight transform reduces to the simplified agglomerative encoder weight formula. -/
theorem gfnEncWeight_eq_agglomerative {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hagg : IsAgglomerative M_o M_n) (h : HasUniqueRightNN M_o M_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) :
    gfnEncWeight M_o M_n W_e = agglomerativeEncWeight M_o M_n W_e := by
  ext i j
  rw [gfnEncWeight_apply, agglomerativeEncWeight_apply,
    eitherLeftFinset_eq_rightInFinset_of_agglomerative hagg j]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [card_eitherRightFinset_eq_one_of_agglomerative hagg h k, Nat.cast_one, div_one]

/-- Under an agglomerative transform with unique right nearest neighbours, the general GFN encoder
layer transform reduces to the simplified agglomerative encoder layer transform. -/
theorem gfnEncLayer_eq_agglomerative {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hagg : IsAgglomerative M_o M_n) (h : HasUniqueRightNN M_o M_n)
    (enc : AffineLayer N_o L) :
    gfnEncLayer M_o M_n enc = agglomerativeEncLayer M_o M_n enc := by
  ext i j
  · simp [gfnEncWeight_eq_agglomerative hagg h]
  · simp

/-- Under an agglomerative transform, the general GFN decoder weight transform reduces to the
simplified agglomerative decoder weight formula. -/
theorem gfnDecWeight_eq_agglomerative {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hagg : IsAgglomerative M_o M_n) (W_d : Matrix (Fin N_o) (Fin L) ℝ) :
    gfnDecWeight M_o M_n W_d = agglomerativeDecWeight M_o M_n W_d := by
  ext i j
  rw [gfnDecWeight_apply, agglomerativeDecWeight_apply,
    eitherLeftFinset_eq_rightInFinset_of_agglomerative hagg i]

/-- Under an agglomerative transform, the general GFN decoder bias transform reduces to the
simplified agglomerative decoder bias formula. -/
theorem gfnDecBias_eq_agglomerative {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hagg : IsAgglomerative M_o M_n) (b_d : Fin N_o → ℝ) :
    gfnDecBias M_o M_n b_d = agglomerativeDecBias M_o M_n b_d := by
  ext i
  rw [gfnDecBias_apply, agglomerativeDecBias_apply,
    eitherLeftFinset_eq_rightInFinset_of_agglomerative hagg i]

/-- Under an agglomerative transform, the general GFN decoder layer transform reduces to the
simplified agglomerative decoder layer transform. -/
theorem gfnDecLayer_eq_agglomerative {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hagg : IsAgglomerative M_o M_n) (dec : AffineLayer L N_o) :
    gfnDecLayer M_o M_n dec = agglomerativeDecLayer M_o M_n dec := by
  ext i j
  · simp [gfnDecWeight_eq_agglomerative hagg]
  · simp [gfnDecBias_eq_agglomerative hagg]

end Agglomerative

/-! ### Hierarchical Meshes and the Bijective Case -/

section HierarchicalAndBijective

variable {X : Type*} [MetricSpace X] {N_o N_n L : ℕ}

/-- When `M_o.nodes ⊆ M_n.nodes`, `i → j` holds if and only if `M_n.pos j = M_o.pos i`. -/
theorem rightArrow_iff_pos_eq_of_nodes_subset {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hsub : M_o.nodes ⊆ M_n.nodes) (i : Fin N_o) (j : Fin N_n) :
    RightArrow M_o M_n i j ↔ M_n.pos j = M_o.pos i := by
  obtain ⟨j₀, hj₀⟩ := (Mesh.mem_nodes M_n).mp (hsub (Mesh.pos_mem_nodes M_o i))
  constructor
  · intro hr
    have hle : dist (M_o.pos i) (M_n.pos j) ≤ 0 := by
      simpa [hj₀, dist_self] using (isNearestIn_iff M_n (M_o.pos i) j).mp
        ((rightArrow_iff M_o M_n i j).mp hr) j₀
    have hzero : dist (M_o.pos i) (M_n.pos j) = 0 := le_antisymm hle dist_nonneg
    exact (dist_eq_zero.mp hzero).symm
  · intro heq
    rw [rightArrow_iff, isNearestIn_iff]
    intro j'
    rw [heq, dist_self]
    exact dist_nonneg

/-- When `M_o.nodes ⊆ M_n.nodes`, every node of `M_o` has a unique nearest neighbour in `M_n`. -/
theorem hasUniqueRightNN_of_nodes_subset {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hsub : M_o.nodes ⊆ M_n.nodes) : HasUniqueRightNN M_o M_n := by
  rw [hasUniqueRightNN_iff]
  intro i
  obtain ⟨j, hj⟩ := (Mesh.mem_nodes M_n).mp (hsub (Mesh.pos_mem_nodes M_o i))
  refine ⟨j, (rightArrow_iff_pos_eq_of_nodes_subset hsub i j).mpr hj, fun j' hj' ↦ ?_⟩
  exact M_n.injective (((rightArrow_iff_pos_eq_of_nodes_subset hsub i j').mp hj').trans hj.symm)

/-- For hierarchical meshes with `M_o.nodes ⊆ M_n.nodes`, the transform `M_o → M_n` is
expansive. -/
theorem isExpansive_of_nodes_subset {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hsub : M_o.nodes ⊆ M_n.nodes) : IsExpansive M_o M_n := by
  rw [isExpansive_iff]
  intro i j hr
  have heq : M_n.pos j = M_o.pos i := (rightArrow_iff_pos_eq_of_nodes_subset hsub i j).mp hr
  rw [leftArrow_iff, heq, isNearestIn_pos_iff]

/-- When `M_n.nodes ⊆ M_o.nodes`, `i ← j` holds if and only if `M_o.pos i = M_n.pos j`. -/
theorem leftArrow_iff_pos_eq_of_nodes_subset {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hsub : M_n.nodes ⊆ M_o.nodes) (i : Fin N_o) (j : Fin N_n) :
    LeftArrow M_o M_n i j ↔ M_o.pos i = M_n.pos j := by
  rw [← rightArrow_swap]
  exact rightArrow_iff_pos_eq_of_nodes_subset hsub j i

/-- When `M_n.nodes ⊆ M_o.nodes`, every node of `M_n` has a unique nearest neighbour in `M_o`. -/
theorem hasUniqueLeftNN_of_nodes_subset {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hsub : M_n.nodes ⊆ M_o.nodes) : HasUniqueLeftNN M_o M_n := by
  rw [← hasUniqueRightNN_swap]
  exact hasUniqueRightNN_of_nodes_subset hsub

/-- For hierarchical meshes with `M_n.nodes ⊆ M_o.nodes`, the transform `M_o → M_n` is
agglomerative. -/
theorem isAgglomerative_of_nodes_subset {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hsub : M_n.nodes ⊆ M_o.nodes) : IsAgglomerative M_o M_n :=
  (isExpansive_iff_isAgglomerative_swap M_n M_o).mp (isExpansive_of_nodes_subset hsub)

/-- Under an expansive transform with unique right nearest neighbours, every node `i` of `M_o`
forms a mutual nearest-neighbour pair with `nnRight M_o M_n hR i`. -/
theorem bothArrow_nnRight_of_expansive {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (hR : HasUniqueRightNN M_o M_n) (i : Fin N_o) :
    BothArrow M_o M_n i (nnRight M_o M_n hR i) := by
  have hr : RightArrow M_o M_n i (nnRight M_o M_n hR i) := nnRight_spec M_o M_n hR i
  exact (bothArrow_iff M_o M_n i _).mpr ⟨(isExpansive_iff M_o M_n).mp hexp i _ hr, hr⟩

/-- Under an agglomerative transform with unique left nearest neighbours, every node `j` of `M_n`
forms a mutual nearest-neighbour pair with `nnLeft M_o M_n hL j`. -/
theorem bothArrow_nnLeft_of_agglomerative {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hagg : IsAgglomerative M_o M_n) (hL : HasUniqueLeftNN M_o M_n) (j : Fin N_n) :
    BothArrow M_o M_n (nnLeft M_o M_n hL j) j := by
  have hl : LeftArrow M_o M_n (nnLeft M_o M_n hL j) j := nnLeft_spec M_o M_n hL j
  exact (bothArrow_iff M_o M_n _ j).mpr ⟨hl, (isAgglomerative_iff M_o M_n).mp hagg _ j hl⟩

/-- Under an expansive transform with unique nearest neighbours, `nnLeft` is a left inverse to
`nnRight`. -/
theorem nnLeft_nnRight_of_expansive {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (hL : HasUniqueLeftNN M_o M_n) (hR : HasUniqueRightNN M_o M_n)
    (i : Fin N_o) :
    nnLeft M_o M_n hL (nnRight M_o M_n hR i) = i := by
  have hl : LeftArrow M_o M_n i (nnRight M_o M_n hR i) :=
    ((bothArrow_iff M_o M_n i _).mp (bothArrow_nnRight_of_expansive hexp hR i)).1
  exact ((leftArrow_iff_eq_nnLeft M_o M_n hL i _).mp hl).symm

/-- Under an agglomerative transform with unique nearest neighbours, `nnRight` is a left inverse
to `nnLeft`. -/
theorem nnRight_nnLeft_of_agglomerative {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hagg : IsAgglomerative M_o M_n) (hL : HasUniqueLeftNN M_o M_n)
    (hR : HasUniqueRightNN M_o M_n) (j : Fin N_n) :
    nnRight M_o M_n hR (nnLeft M_o M_n hL j) = j := by
  have hr : RightArrow M_o M_n (nnLeft M_o M_n hL j) j :=
    ((bothArrow_iff M_o M_n _ j).mp (bothArrow_nnLeft_of_agglomerative hagg hL j)).2
  exact ((rightArrow_iff_eq_nnRight M_o M_n hR _ j).mp hr).symm

/-- When a transform is both expansive and agglomerative with unique nearest neighbours, `nnRight`
and `nnLeft` establish a bijection between the node indices of `M_o` and `M_n`. -/
noncomputable def nnEquivOfExpansiveAgglomerative {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (hagg : IsAgglomerative M_o M_n)
    (huniq : HasUniqueNN M_o M_n) : Fin N_o ≃ Fin N_n where
  toFun := nnRight M_o M_n ((hasUniqueNN_iff M_o M_n).mp huniq).2
  invFun := nnLeft M_o M_n ((hasUniqueNN_iff M_o M_n).mp huniq).1
  left_inv := nnLeft_nnRight_of_expansive hexp
    ((hasUniqueNN_iff M_o M_n).mp huniq).1 ((hasUniqueNN_iff M_o M_n).mp huniq).2
  right_inv := nnRight_nnLeft_of_agglomerative hagg
    ((hasUniqueNN_iff M_o M_n).mp huniq).1 ((hasUniqueNN_iff M_o M_n).mp huniq).2

@[simp]
lemma nnEquivOfExpansiveAgglomerative_apply {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (hagg : IsAgglomerative M_o M_n)
    (huniq : HasUniqueNN M_o M_n) (i : Fin N_o) :
    nnEquivOfExpansiveAgglomerative hexp hagg huniq i =
      nnRight M_o M_n ((hasUniqueNN_iff M_o M_n).mp huniq).2 i := by rfl

@[simp]
lemma nnEquivOfExpansiveAgglomerative_symm_apply {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (hagg : IsAgglomerative M_o M_n)
    (huniq : HasUniqueNN M_o M_n) (j : Fin N_n) :
    (nnEquivOfExpansiveAgglomerative hexp hagg huniq).symm j =
      nnLeft M_o M_n ((hasUniqueNN_iff M_o M_n).mp huniq).1 j := by rfl

/-- Every node `i` of `M_o` is in a mutual nearest-neighbour relation with its image under
`nnEquivOfExpansiveAgglomerative`. -/
theorem bothArrow_nnEquiv_apply {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (hagg : IsAgglomerative M_o M_n)
    (huniq : HasUniqueNN M_o M_n) (i : Fin N_o) :
    BothArrow M_o M_n i (nnEquivOfExpansiveAgglomerative hexp hagg huniq i) :=
  bothArrow_nnRight_of_expansive hexp ((hasUniqueNN_iff M_o M_n).mp huniq).2 i

/-- Every node `j` of `M_n` is in a mutual nearest-neighbour relation with its preimage under
`nnEquivOfExpansiveAgglomerative`. -/
theorem bothArrow_nnEquiv_symm_apply {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (hagg : IsAgglomerative M_o M_n)
    (huniq : HasUniqueNN M_o M_n) (j : Fin N_n) :
    BothArrow M_o M_n ((nnEquivOfExpansiveAgglomerative hexp hagg huniq).symm j) j :=
  bothArrow_nnLeft_of_agglomerative hagg ((hasUniqueNN_iff M_o M_n).mp huniq).1 j

/-- If a transform is both expansive and agglomerative with unique nearest neighbours, the two
meshes have the same number of nodes. -/
theorem node_count_eq_of_expansive_agglomerative {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (hagg : IsAgglomerative M_o M_n)
    (huniq : HasUniqueNN M_o M_n) : N_o = N_n := by
  simpa using Fintype.card_congr (nnEquivOfExpansiveAgglomerative hexp hagg huniq)

/-- When a transform is both expansive and agglomerative with unique nearest neighbours, the GFN
encoder weight transform permutes columns via `nnLeft`. -/
theorem gfnEncWeight_apply_of_expansive_agglomerative {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (hagg : IsAgglomerative M_o M_n)
    (huniq : HasUniqueNN M_o M_n) (W_e : Matrix (Fin L) (Fin N_o) ℝ)
    (i : Fin L) (j : Fin N_n) :
    gfnEncWeight M_o M_n W_e i j =
      W_e i (nnLeft M_o M_n ((hasUniqueNN_iff M_o M_n).mp huniq).1 j) := by
  have hL := ((hasUniqueNN_iff M_o M_n).mp huniq).1
  have hR := ((hasUniqueNN_iff M_o M_n).mp huniq).2
  rw [gfnEncWeight_apply, eitherLeftFinset_eq_singleton_of_expansive hexp hL j,
    Finset.sum_singleton, card_eitherRightFinset_eq_one_of_agglomerative hagg hR,
    Nat.cast_one, div_one]

/-- When a transform is both expansive and agglomerative with unique nearest neighbours, the GFN
decoder weight transform permutes rows via `nnLeft`. -/
theorem gfnDecWeight_apply_of_expansive_agglomerative {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (huniq : HasUniqueNN M_o M_n)
    (W_d : Matrix (Fin N_o) (Fin L) ℝ) (i : Fin N_n) (j : Fin L) :
    gfnDecWeight M_o M_n W_d i j =
      W_d (nnLeft M_o M_n ((hasUniqueNN_iff M_o M_n).mp huniq).1 i) j := by
  have hL := ((hasUniqueNN_iff M_o M_n).mp huniq).1
  rw [gfnDecWeight_eq_expansive hexp hL, expansiveDecWeight_apply]

/-- When a transform is both expansive and agglomerative with unique nearest neighbours, the GFN
decoder bias transform permutes entries via `nnLeft`. -/
theorem gfnDecBias_apply_of_expansive_agglomerative {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (huniq : HasUniqueNN M_o M_n)
    (b_d : Fin N_o → ℝ) (i : Fin N_n) :
    gfnDecBias M_o M_n b_d i =
      b_d (nnLeft M_o M_n ((hasUniqueNN_iff M_o M_n).mp huniq).1 i) := by
  have hL := ((hasUniqueNN_iff M_o M_n).mp huniq).1
  rw [gfnDecBias_eq_expansive hexp hL, expansiveDecBias_apply]

end HierarchicalAndBijective

/-! ### Self-Consistency -/

section SelfConsistency

variable {X : Type*} [MetricSpace X] {N_o N_n L : ℕ}

/-- Swapping meshes turns the right-arrow incoming finset into the left-arrow outgoing finset. -/
lemma rightInFinset_swap (M_o : Mesh X N_o) (M_n : Mesh X N_n) (j : Fin N_o) :
    rightInFinset M_n M_o j = leftOutFinset M_o M_n j := by
  ext k
  rw [mem_rightInFinset, rightArrow_swap, mem_leftOutFinset]

private lemma nnLeft_eq_of_mem_leftOutFinset {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (huniq : HasUniqueLeftNN M_o M_n) {j : Fin N_o} {k : Fin N_n}
    (hk : k ∈ leftOutFinset M_o M_n j) : nnLeft M_o M_n huniq k = j :=
  ((leftArrow_iff_eq_nnLeft M_o M_n huniq j k).mp ((mem_leftOutFinset M_o M_n j k).mp hk)).symm

private lemma card_leftOutFinset_cast_ne_zero [NeZero N_n] {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (j : Fin N_o) : ((leftOutFinset M_o M_n j).card : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (leftOutFinset_nonempty_of_expansive hexp j)).ne'

/-- Self-consistency of the GFN encoder weight transform: an expansive transform `M_o → M_n`
followed by the reverse transform `M_n → M_o` recovers `W_e`. -/
theorem gfnEncWeight_self_consistent [NeZero N_n] {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (huniq : HasUniqueLeftNN M_o M_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) :
    gfnEncWeight M_n M_o (gfnEncWeight M_o M_n W_e) = W_e := by
  have hagg : IsAgglomerative M_n M_o := (isExpansive_iff_isAgglomerative_swap M_o M_n).mp hexp
  have huniqR : HasUniqueRightNN M_n M_o := (hasUniqueRightNN_swap M_o M_n).mpr huniq
  rw [gfnEncWeight_eq_expansive hexp huniq, gfnEncWeight_eq_agglomerative hagg huniqR]
  ext i j
  rw [agglomerativeEncWeight_apply, rightInFinset_swap]
  have hconst : ∀ k ∈ leftOutFinset M_o M_n j,
      expansiveEncWeight M_o M_n huniq W_e i k =
        W_e i j / ((leftOutFinset M_o M_n j).card : ℝ) := fun k hk ↦ by
    rw [expansiveEncWeight_apply, nnLeft_eq_of_mem_leftOutFinset huniq hk]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  exact mul_div_cancel₀ (W_e i j) (card_leftOutFinset_cast_ne_zero hexp j)

/-- Self-consistency of the GFN encoder layer transform under an expansive transform. -/
theorem gfnEncLayer_self_consistent [NeZero N_n] {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (huniq : HasUniqueLeftNN M_o M_n)
    (enc : AffineLayer N_o L) :
    gfnEncLayer M_n M_o (gfnEncLayer M_o M_n enc) = enc := by
  ext i j
  · simp [gfnEncWeight_self_consistent hexp huniq]
  · simp

/-- Self-consistency of the GFN decoder weight transform: an expansive transform `M_o → M_n`
followed by the reverse transform `M_n → M_o` recovers `W_d`. -/
theorem gfnDecWeight_self_consistent [NeZero N_n] {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (huniq : HasUniqueLeftNN M_o M_n)
    (W_d : Matrix (Fin N_o) (Fin L) ℝ) :
    gfnDecWeight M_n M_o (gfnDecWeight M_o M_n W_d) = W_d := by
  have hagg : IsAgglomerative M_n M_o := (isExpansive_iff_isAgglomerative_swap M_o M_n).mp hexp
  rw [gfnDecWeight_eq_expansive hexp huniq, gfnDecWeight_eq_agglomerative hagg]
  ext i j
  rw [agglomerativeDecWeight_apply, rightInFinset_swap]
  have hconst : ∀ k ∈ leftOutFinset M_o M_n i,
      expansiveDecWeight M_o M_n huniq W_d k j = W_d i j := fun k hk ↦ by
    rw [expansiveDecWeight_apply, nnLeft_eq_of_mem_leftOutFinset huniq hk]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  exact mul_div_cancel_left₀ (W_d i j) (card_leftOutFinset_cast_ne_zero hexp i)

/-- Self-consistency of the GFN decoder bias transform: an expansive transform `M_o → M_n`
followed by the reverse transform `M_n → M_o` recovers `b_d`. -/
theorem gfnDecBias_self_consistent [NeZero N_n] {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (huniq : HasUniqueLeftNN M_o M_n)
    (b_d : Fin N_o → ℝ) :
    gfnDecBias M_n M_o (gfnDecBias M_o M_n b_d) = b_d := by
  have hagg : IsAgglomerative M_n M_o := (isExpansive_iff_isAgglomerative_swap M_o M_n).mp hexp
  rw [gfnDecBias_eq_expansive hexp huniq, gfnDecBias_eq_agglomerative hagg]
  ext i
  rw [agglomerativeDecBias_apply, rightInFinset_swap]
  have hconst : ∀ k ∈ leftOutFinset M_o M_n i,
      expansiveDecBias M_o M_n huniq b_d k = b_d i := fun k hk ↦ by
    rw [expansiveDecBias_apply, nnLeft_eq_of_mem_leftOutFinset huniq hk]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  exact mul_div_cancel_left₀ (b_d i) (card_leftOutFinset_cast_ne_zero hexp i)

/-- Self-consistency of the GFN decoder layer transform under an expansive transform. -/
theorem gfnDecLayer_self_consistent [NeZero N_n] {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (huniq : HasUniqueLeftNN M_o M_n)
    (dec : AffineLayer L N_o) :
    gfnDecLayer M_n M_o (gfnDecLayer M_o M_n dec) = dec := by
  ext i j
  · simp [gfnDecWeight_self_consistent hexp huniq]
  · simp [gfnDecBias_self_consistent hexp huniq]

end SelfConsistency

/-! ### Expansive and Agglomerative Loop Algorithms -/

section Algorithms

variable {X : Type*} [MetricSpace X] {N_o N_n L : ℕ}

/-- First pass of the expansive transform algorithm: counts, via a fold over `List.finRange N_n`,
how many nodes in `M_n` select each node of `M_o` as their unique nearest neighbour. -/
noncomputable def expandCounts (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) : Fin N_o → ℕ :=
  (List.finRange N_n).foldl
    (fun counts i ↦
      Function.update counts (nnLeft M_o M_n h i) (counts (nnLeft M_o M_n h i) + 1))
    (fun _ ↦ 0)

lemma expandCounts_def (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) :
    expandCounts M_o M_n h =
      (List.finRange N_n).foldl
        (fun counts i ↦
          Function.update counts (nnLeft M_o M_n h i) (counts (nnLeft M_o M_n h i) + 1))
        (fun _ ↦ 0) := by rfl

private lemma foldl_count_apply {α β : Type*} [DecidableEq β] (f : α → β)
    (l : List α) (init : β → ℕ) (k : β) :
    l.foldl (fun counts i ↦ Function.update counts (f i) (counts (f i) + 1)) init k =
      init k + (l.filter (fun i ↦ decide (f i = k))).length := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, List.filter_cons]
    by_cases ha : f a = k
    · subst ha
      simp [Function.update_self]
      omega
    · simp [Function.update_of_ne (Ne.symm ha), ha]

/-- The first-pass count `expandCounts M_o M_n h k` equals `(leftOutFinset M_o M_n k).card`. -/
theorem expandCounts_eq_card_leftOutFinset (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (k : Fin N_o) :
    expandCounts M_o M_n h k = (leftOutFinset M_o M_n k).card := by
  rw [expandCounts_def, foldl_count_apply, zero_add]
  have hnodup :
      ((List.finRange N_n).filter (fun i ↦ decide (nnLeft M_o M_n h i = k))).Nodup :=
    (List.nodup_finRange N_n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp [leftArrow_iff_eq_nnLeft M_o M_n h, eq_comm]

private noncomputable def expandStep (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (counts : Fin N_o → ℕ)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (W_d : Matrix (Fin N_o) (Fin L) ℝ)
    (b_d : Fin N_o → ℝ)
    (state : Matrix (Fin L) (Fin N_n) ℝ × Matrix (Fin N_n) (Fin L) ℝ × (Fin N_n → ℝ))
    (i : Fin N_n) :
    Matrix (Fin L) (Fin N_n) ℝ × Matrix (Fin N_n) (Fin L) ℝ × (Fin N_n → ℝ) :=
  let j := nnLeft M_o M_n h i
  (Matrix.of fun r col ↦ if col = i then W_e r j / (counts j : ℝ) else state.1 r col,
   Matrix.of fun row col ↦ if row = i then W_d j col else state.2.1 row col,
   Function.update state.2.2 i (b_d j))

/-- Two-pass loop model of the expansive transform algorithm: computes `expandCounts` in the first
pass and updates columns of `W^e`, rows of `W^d`, and entries of `b^d` in a fold over
`List.finRange N_n`. -/
noncomputable def expandAlgo (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (W_d : Matrix (Fin N_o) (Fin L) ℝ)
    (b_d : Fin N_o → ℝ) :
    Matrix (Fin L) (Fin N_n) ℝ × Matrix (Fin N_n) (Fin L) ℝ × (Fin N_n → ℝ) :=
  (List.finRange N_n).foldl
    (expandStep M_o M_n h (expandCounts M_o M_n h) W_e W_d b_d) (0, 0, 0)

private lemma expandAlgo_foldl_inv (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n) (counts : Fin N_o → ℕ)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (W_d : Matrix (Fin N_o) (Fin L) ℝ)
    (b_d : Fin N_o → ℝ) (l : List (Fin N_n))
    (acc : Matrix (Fin L) (Fin N_n) ℝ × Matrix (Fin N_n) (Fin L) ℝ × (Fin N_n → ℝ)) :
    let res := l.foldl (expandStep M_o M_n h counts W_e W_d b_d) acc
    (∀ r c, res.1 r c =
        if c ∈ l then W_e r (nnLeft M_o M_n h c) / (counts (nnLeft M_o M_n h c) : ℝ)
        else acc.1 r c) ∧
    (∀ r c, res.2.1 r c =
        if r ∈ l then W_d (nnLeft M_o M_n h r) c else acc.2.1 r c) ∧
    (∀ r, res.2.2 r =
        if r ∈ l then b_d (nnLeft M_o M_n h r) else acc.2.2 r) := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih _
    refine ⟨fun r c ↦ ?_, fun r c ↦ ?_, fun r ↦ ?_⟩
    · rw [h1 r c]; by_cases hct : c ∈ t <;> by_cases hca : c = a <;>
        simp [hct, hca, expandStep]
    · rw [h2 r c]; by_cases hrt : r ∈ t <;> by_cases hra : r = a <;>
        simp [hrt, hra, expandStep]
    · rw [h3 r]; by_cases hrt : r ∈ t <;> by_cases hra : r = a <;>
        simp [hrt, hra, expandStep]

/-- Correctness of the two-pass expansive transform algorithm: its output agrees with the
simplified expansive formulas. -/
theorem expandAlgo_eq_expansive (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueLeftNN M_o M_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (W_d : Matrix (Fin N_o) (Fin L) ℝ)
    (b_d : Fin N_o → ℝ) :
    expandAlgo M_o M_n h W_e W_d b_d =
      (expansiveEncWeight M_o M_n h W_e,
       expansiveDecWeight M_o M_n h W_d,
       expansiveDecBias M_o M_n h b_d) := by
  obtain ⟨h1, h2, h3⟩ := expandAlgo_foldl_inv M_o M_n h (expandCounts M_o M_n h)
    W_e W_d b_d (List.finRange N_n) (0, 0, 0)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext r c; dsimp only; rw [expandAlgo]
    simpa [List.mem_finRange, expansiveEncWeight_apply, expandCounts_eq_card_leftOutFinset]
      using h1 r c
  · ext r c; dsimp only; rw [expandAlgo]
    simpa [List.mem_finRange, expansiveDecWeight_apply] using h2 r c
  · ext r; dsimp only; rw [expandAlgo]
    simpa [List.mem_finRange, expansiveDecBias_apply] using h3 r

/-- Under an expansive transform with unique left nearest neighbours, `expandAlgo` computes the
general GFN weight and bias transforms. -/
theorem expandAlgo_eq_gfn {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (h : HasUniqueLeftNN M_o M_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (W_d : Matrix (Fin N_o) (Fin L) ℝ)
    (b_d : Fin N_o → ℝ) :
    expandAlgo M_o M_n h W_e W_d b_d =
      (gfnEncWeight M_o M_n W_e, gfnDecWeight M_o M_n W_d, gfnDecBias M_o M_n b_d) := by
  rw [expandAlgo_eq_expansive, gfnEncWeight_eq_expansive hexp h,
    gfnDecWeight_eq_expansive hexp h, gfnDecBias_eq_expansive hexp h]

private noncomputable def agglomerateStep (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueRightNN M_o M_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (W_d : Matrix (Fin N_o) (Fin L) ℝ)
    (b_d : Fin N_o → ℝ)
    (state : (Fin N_n → ℕ) × Matrix (Fin L) (Fin N_n) ℝ ×
      Matrix (Fin N_n) (Fin L) ℝ × (Fin N_n → ℝ))
    (i : Fin N_o) :
    (Fin N_n → ℕ) × Matrix (Fin L) (Fin N_n) ℝ ×
      Matrix (Fin N_n) (Fin L) ℝ × (Fin N_n → ℝ) :=
  let j := nnRight M_o M_n h i
  let c := state.1 j + 1
  (Function.update state.1 j c,
   Matrix.of fun r col ↦ if col = j then state.2.1 r col + W_e r i else state.2.1 r col,
   Matrix.of fun row col ↦
     if row = j then (((c : ℝ) - 1) * state.2.2.1 row col + W_d i col) / (c : ℝ)
     else state.2.2.1 row col,
   Function.update state.2.2.2 j ((((c : ℝ) - 1) * state.2.2.2 j + b_d i) / (c : ℝ)))

/-- Single-pass incremental loop model of the repaired agglomerative transform algorithm:
accumulates a running sum for `W^e` and updates `W^d` and `b^d` via incremental running means
in a fold over `List.finRange N_o`. -/
noncomputable def agglomerateAlgo (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueRightNN M_o M_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (W_d : Matrix (Fin N_o) (Fin L) ℝ)
    (b_d : Fin N_o → ℝ) :
    Matrix (Fin L) (Fin N_n) ℝ × Matrix (Fin N_n) (Fin L) ℝ × (Fin N_n → ℝ) :=
  ((List.finRange N_o).foldl
    (agglomerateStep M_o M_n h W_e W_d b_d) (fun _ ↦ 0, 0, 0, 0)).2

private lemma running_mean_list_step {α : Type*} (l : List α) (g : α → ℝ) (a : α) :
    ((((l.length + 1 : ℕ) : ℝ) - 1) * ((l.map g).sum / (l.length : ℝ)) + g a) /
        ((l.length + 1 : ℕ) : ℝ) =
      ((l ++ [a]).map g).sum / ((l ++ [a]).length : ℝ) := by
  have hsub : (((l.length + 1 : ℕ) : ℝ) - 1) = (l.length : ℝ) := by push_cast; ring
  rw [hsub, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    List.length_append, List.length_singleton]
  rcases l with _ | ⟨x, xs⟩
  · simp
  · have hne : (((x :: xs).length : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp)
    rw [mul_div_cancel₀ _ hne]

private lemma agglomerateAlgo_foldl_inv (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueRightNN M_o M_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (W_d : Matrix (Fin N_o) (Fin L) ℝ)
    (b_d : Fin N_o → ℝ) (l : List (Fin N_o)) :
    let res := l.foldl (agglomerateStep M_o M_n h W_e W_d b_d) (fun _ ↦ 0, 0, 0, 0)
    (∀ j, res.1 j = (l.filter (fun k ↦ decide (nnRight M_o M_n h k = j))).length) ∧
    (∀ r j, res.2.1 r j =
        ((l.filter (fun k ↦ decide (nnRight M_o M_n h k = j))).map (fun k ↦ W_e r k)).sum) ∧
    (∀ j c, res.2.2.1 j c =
        ((l.filter (fun k ↦ decide (nnRight M_o M_n h k = j))).map (fun k ↦ W_d k c)).sum /
          ((l.filter (fun k ↦ decide (nnRight M_o M_n h k = j))).length : ℝ)) ∧
    (∀ j, res.2.2.2 j =
        ((l.filter (fun k ↦ decide (nnRight M_o M_n h k = j))).map (fun k ↦ b_d k)).sum /
          ((l.filter (fun k ↦ decide (nnRight M_o M_n h k = j))).length : ℝ)) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton t a ih =>
    obtain ⟨hc, he, hd, hb⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hfilt :
        (t ++ [a]).filter (fun k ↦ decide (nnRight M_o M_n h k = nnRight M_o M_n h a)) =
          t.filter (fun k ↦ decide (nnRight M_o M_n h k = nnRight M_o M_n h a)) ++ [a] := by
      simp [List.filter_append]
    refine ⟨fun j ↦ ?_, fun r j ↦ ?_, fun j c ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [agglomerateStep]
      by_cases hj : j = nnRight M_o M_n h a
      · subst hj; simp [Function.update_self, hc, List.filter_append]
      · simp [Function.update_of_ne hj, hc, List.filter_append, Ne.symm hj]
    · dsimp only [agglomerateStep]
      by_cases hj : j = nnRight M_o M_n h a
      · subst hj; simp [he, List.filter_append]
      · simp [hj, he, List.filter_append, Ne.symm hj]
    · dsimp only [agglomerateStep]
      by_cases hj : j = nnRight M_o M_n h a
      · subst hj
        simp only [Matrix.of_apply, ↓reduceIte]
        rw [hc, hd, hfilt]
        exact running_mean_list_step _ (fun k ↦ W_d k c) a
      · simp [hj, hd, List.filter_append, Ne.symm hj]
    · dsimp only [agglomerateStep]
      by_cases hj : j = nnRight M_o M_n h a
      · subst hj
        rw [Function.update_self, hc, hb, hfilt]
        exact running_mean_list_step _ b_d a
      · simp [Function.update_of_ne hj, hb, List.filter_append, Ne.symm hj]

private lemma filter_finRange_nnRight_toFinset (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueRightNN M_o M_n) (j : Fin N_n) :
    ((List.finRange N_o).filter (fun k ↦ decide (nnRight M_o M_n h k = j))).toFinset =
      rightInFinset M_o M_n j := by
  ext k
  simp [rightArrow_iff_eq_nnRight M_o M_n h, eq_comm]

/-- Correctness of the repaired single-pass agglomerative transform algorithm: its output agrees
with the simplified agglomerative formulas. -/
theorem agglomerateAlgo_eq_agglomerative (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueRightNN M_o M_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (W_d : Matrix (Fin N_o) (Fin L) ℝ)
    (b_d : Fin N_o → ℝ) :
    agglomerateAlgo M_o M_n h W_e W_d b_d =
      (agglomerativeEncWeight M_o M_n W_e,
       agglomerativeDecWeight M_o M_n W_d,
       agglomerativeDecBias M_o M_n b_d) := by
  obtain ⟨_, he, hd, hb⟩ := agglomerateAlgo_foldl_inv M_o M_n h W_e W_d b_d (List.finRange N_o)
  have hnodup : ∀ j,
      ((List.finRange N_o).filter (fun k ↦ decide (nnRight M_o M_n h k = j))).Nodup :=
    fun j ↦ (List.nodup_finRange N_o).filter _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext r j; dsimp only
    rw [agglomerateAlgo, he r j, agglomerativeEncWeight_apply,
      ← filter_finRange_nnRight_toFinset M_o M_n h j, List.sum_toFinset _ (hnodup j)]
  · ext j c; dsimp only
    rw [agglomerateAlgo, hd j c, agglomerativeDecWeight_apply,
      ← filter_finRange_nnRight_toFinset M_o M_n h j,
      List.sum_toFinset _ (hnodup j), List.toFinset_card_of_nodup (hnodup j)]
  · ext j; dsimp only
    rw [agglomerateAlgo, hb j, agglomerativeDecBias_apply,
      ← filter_finRange_nnRight_toFinset M_o M_n h j,
      List.sum_toFinset _ (hnodup j), List.toFinset_card_of_nodup (hnodup j)]

/-- Under an agglomerative transform with unique right nearest neighbours, `agglomerateAlgo`
computes the general GFN weight and bias transforms. -/
theorem agglomerateAlgo_eq_gfn {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hagg : IsAgglomerative M_o M_n) (h : HasUniqueRightNN M_o M_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (W_d : Matrix (Fin N_o) (Fin L) ℝ)
    (b_d : Fin N_o → ℝ) :
    agglomerateAlgo M_o M_n h W_e W_d b_d =
      (gfnEncWeight M_o M_n W_e, gfnDecWeight M_o M_n W_d, gfnDecBias M_o M_n b_d) := by
  rw [agglomerateAlgo_eq_agglomerative, gfnEncWeight_eq_agglomerative hagg h,
    gfnDecWeight_eq_agglomerative hagg, gfnDecBias_eq_agglomerative hagg]

/-- Literal encoder-weight loop of the agglomerative algorithm as printed in the source paper,
overwriting column `j` with `W_e[:, i]` at each step instead of summing. -/
noncomputable def agglomerateAlgoLiteralEnc (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueRightNN M_o M_n) (W_e : Matrix (Fin L) (Fin N_o) ℝ) :
    Matrix (Fin L) (Fin N_n) ℝ :=
  (List.finRange N_o).foldl
    (fun W_e' i ↦
      let j := nnRight M_o M_n h i
      Matrix.of fun r col ↦ if col = j then W_e r i else W_e' r col)
    0

lemma agglomerateAlgoLiteralEnc_def (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueRightNN M_o M_n) (W_e : Matrix (Fin L) (Fin N_o) ℝ) :
    agglomerateAlgoLiteralEnc M_o M_n h W_e =
      (List.finRange N_o).foldl
        (fun W_e' i ↦
          let j := nnRight M_o M_n h i
          Matrix.of fun r col ↦ if col = j then W_e r i else W_e' r col)
        0 := by rfl

private lemma agglomerateAlgoLiteralEnc_foldl_inv (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueRightNN M_o M_n) (W_e : Matrix (Fin L) (Fin N_o) ℝ)
    (l : List (Fin N_o)) (r : Fin L) (j : Fin N_n) :
    (l.foldl
      (fun W_e' i ↦
        let j₀ := nnRight M_o M_n h i
        Matrix.of fun r' col ↦ if col = j₀ then W_e r' i else W_e' r' col)
      0) r j =
      match (l.filter (fun k ↦ decide (nnRight M_o M_n h k = j))).getLast? with
      | some k => W_e r k
      | none => 0 := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton t a ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Matrix.of_apply]
    by_cases hj : j = nnRight M_o M_n h a
    · subst hj
      simp [List.filter_append]
    · simp [hj, ih, List.filter_append, Ne.symm hj]

/-- If `k` is the largest index in `Fin N_o` mapped to `j` by `nnRight`, then the literal
overwrite loop outputs `W_e r k` at entry `(r, j)`. -/
theorem agglomerateAlgoLiteralEnc_apply_eq_of_last (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueRightNN M_o M_n) (W_e : Matrix (Fin L) (Fin N_o) ℝ)
    (r : Fin L) (j : Fin N_n) (k : Fin N_o)
    (hk : nnRight M_o M_n h k = j)
    (hmax : ∀ i : Fin N_o, nnRight M_o M_n h i = j → i ≤ k) :
    agglomerateAlgoLiteralEnc M_o M_n h W_e r j = W_e r k := by
  rw [agglomerateAlgoLiteralEnc_def, agglomerateAlgoLiteralEnc_foldl_inv]
  set s := (List.finRange N_o).filter (fun i ↦ decide (nnRight M_o M_n h i = j))
  have hmem : k ∈ s := by simp [s, hk]
  have hne : s ≠ [] := List.ne_nil_of_mem hmem
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
  rw [hm]
  have hm_mem : m ∈ s := List.mem_of_getLast? hm
  have hm_eq : nnRight M_o M_n h m = j := by simpa [s] using hm_mem
  have hmk : m ≤ k := hmax m hm_eq
  have hpair : s.Pairwise (· < ·) := (List.pairwise_lt_finRange N_o).filter _
  have hkm : k ≤ m := by
    obtain ⟨p, hp⟩ := List.getLast?_eq_some_iff.mp hm
    have hmem' : k ∈ p ++ [m] := hp ▸ hmem
    rcases List.mem_append.mp hmem' with hkp | hkm_eq
    · have hpair' : (p ++ [m]).Pairwise (· < ·) := hp ▸ hpair
      exact le_of_lt ((List.pairwise_append.mp hpair').2.2 k hkp m (by simp))
    · exact le_of_eq (List.mem_singleton.mp hkm_eq)
  have heq : m = k := le_antisymm hmk hkm
  rw [heq]

/-- If no node in `M_o` maps to `j` under `nnRight`, then the literal overwrite loop outputs `0`
at entry `(r, j)`. -/
theorem agglomerateAlgoLiteralEnc_apply_eq_zero (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueRightNN M_o M_n) (W_e : Matrix (Fin L) (Fin N_o) ℝ)
    (r : Fin L) (j : Fin N_n) (hnone : ∀ i : Fin N_o, nnRight M_o M_n h i ≠ j) :
    agglomerateAlgoLiteralEnc M_o M_n h W_e r j = 0 := by
  rw [agglomerateAlgoLiteralEnc_def, agglomerateAlgoLiteralEnc_foldl_inv]
  have hnil : (List.finRange N_o).filter (fun i ↦ decide (nnRight M_o M_n h i = j)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i _
    simp [hnone i]
  simp [hnil]

end Algorithms

end Papers.arxiv_2406_03569
