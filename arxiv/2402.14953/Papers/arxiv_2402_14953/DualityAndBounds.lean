module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Bailey, David Brown, Michael Snyder,
   Nicole Turner, "Dot Product Representations of Graphs Using Tropical Arithmetic",
   arXiv:2402.14953v1, https://arxiv.org/abs/2402.14953. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14953.Representations

import Mathlib.Tactic.Linarith

/-!
# Threshold Duality, Join Invariance, and Complete Multipartite Bounds

Formalizes Section 6 (`L221-265`) and the first half of Section 7 (`L266-308`) of Sean Bailey,
David Brown, Michael Snyder, and Nicole Turner, *Dot Product Representations of Graphs Using
Tropical Arithmetic* (`arXiv:2402.14953v1`, `Tropical_ArXiv.tex`),
under standard Lean axioms on canonical `SimpleGraph` and tropical semiring carriers:
dimension-`1` threshold characterizations, constructive dualities `ρ_T̂(G) = Θ(G)` and
`ρ_T(G) = Θ̂(G)`, Chvátal–Hammer and De Morgan dualities, small graph evaluations (`C₄`, `2K₂`,
`P₄`), the induced-threshold bound `n - k + 1`, join invariance with `⊤` via nonnegative `1_k`
extensions, and complete `k`-partite bounds via the `0`/`1` representation.

## Main declarations

- `Papers.arxiv_2402_14953.min_tropical_dim_le_one_iff_threshold`,
  `Papers.arxiv_2402_14953.min_tropical_dim_eq_one_iff`,
  `Papers.arxiv_2402_14953.max_tropical_dim_le_one_iff_threshold`,
  `Papers.arxiv_2402_14953.max_tropical_dim_eq_one_iff`
- `Papers.arxiv_2402_14953.max_tropical_eq_threshold_dim`,
  `Papers.arxiv_2402_14953.max_tropical_le_card_sub_indepNum`,
  `Papers.arxiv_2402_14953.max_tropical_eq_card_sub_indepNum_of_triangleFree`,
  `Papers.arxiv_2402_14953.min_tropical_eq_threshold_intersection`,
  `Papers.arxiv_2402_14953.fourfold_duality`,
  `Papers.arxiv_2402_14953.self_compl_min_eq_max`
- `Papers.arxiv_2402_14953.min_tropical_cycle_four`,
  `Papers.arxiv_2402_14953.min_tropical_twoK2`,
  `Papers.arxiv_2402_14953.min_tropical_path_four`,
  `Papers.arxiv_2402_14953.min_tropical_le_card_sub_add_one_of_isThreshold`,
  `Papers.arxiv_2402_14953.min_tropical_le_card_sub_maxThreshold_add_one`
- `Papers.arxiv_2402_14953.join_top_min_tropical_dim`,
  `Papers.arxiv_2402_14953.join_top_max_tropical_dim_of_ne_bot`,
  `Papers.arxiv_2402_14953.join_top_max_tropical_dim_le`,
  `Papers.arxiv_2402_14953.bot_join_top_max_tropical_dim_ne`
- `Papers.arxiv_2402_14953.completeMultipartiteVec`,
  `Papers.arxiv_2402_14953.complete_k_partite_min_tropical_le`,
  `Papers.arxiv_2402_14953.complete_k_partite_min_tropical_eq_of_nontrivial`,
  `Papers.arxiv_2402_14953.complete_k_partite_min_tropical_eq_sub`

## Source correspondence

- `Tropical_ArXiv.tex` (`arXiv:2402.14953v1`):
- `L222-224`: `hasMinTropicalDotProductRep_one_iff_hasMaxTropicalDotProductRep_one`,
  `min_tropical_dim_le_one_iff_threshold`, `min_tropical_dim_eq_one_iff`,
  `max_tropical_dim_le_one_iff_threshold`, `max_tropical_dim_eq_one_iff`.
- `L229-239`: `max_tropical_eq_threshold_dim`; `L242`: Chvátal–Hammer
  corollaries; `L247-253`: `min_tropical_eq_threshold_intersection`.
- `L257-263`: `threshold_intersection_eq_threshold_dim_compl`,
  `fourfold_duality`, `self_compl_min_eq_max`.
- `L269, L272, L275`: `min_tropical_cycle_four`, `min_tropical_twoK2`,
  `min_tropical_path_four`; `L281-282`: induced-threshold bounds.
- `L286-295`: nonnegative shift/rescaling, `1_k` extension lemmas,
  `join_top_min_tropical_dim`, `join_top_max_tropical_dim_of_ne_bot`,
  `join_top_max_tropical_dim_le`.
- `L298-307`: `completeMultipartiteVec`,
  `isMinTropicalDotProductRep_completeMultipartiteVec`, `complete_k_partite_min_tropical_le`,
  `complete_k_partite_min_tropical_eq_of_nontrivial`, `complete_k_partite_min_tropical_eq_sub`.

## Formalization Notes

1. **`= 1` vs. `≤ 1` (`L223`, `L258`)**: Empty `0`-dimensional dot products yield `+∞ ≥ t` (`⊤`)
   in min-plus and `-∞ < t` (`⊥`) in max-plus, so `ρ_T(⊤) = 0` and `ρ_T̂(⊥) = 0`. Thus `≤ 1`
   characterizes threshold graphs unconditionally; `= 1` requires `G ≠ ⊤` (min) or `G ≠ ⊥` (max).
2. **Deletion count (`L282`)**: Adding `n - k` vertices outside the `k`-vertex threshold induced
   subgraph applies Lemma `\ref{g-v}` `n - k` times (not `n - (k - 1)`), giving `n - k + 1`.
3. **Join with `K_n` (`L287-295`)**: Appending `1_k` requires `f(v) ≥ 0` (ensured here by shifting
   and rescaling `(w + C)/(1 + 2C)`); Remark `L295` (`ρ_T̂(G ∨ K_n) = ρ_T̂(G)`) fails when `G = ⊥`
   and `G ∨ K_n` has edges (`bot_join_top_max_tropical_dim_ne`), holding when `G ≠ ⊥`.
4. **Complete `k`-partite `L306`**: `ρ_T(G) = k - m` requires all `k` parts nonempty (and holds
   without `m < k`, generalizing to `m = k` where `G ≃g ⊤` and `ρ_T(G) = 0`).
-/

public section

namespace Papers.arxiv_2402_14953

open SimpleGraph

/-! ### Section 6: Dimension-1 threshold graphs and threshold-dimension dualities -/

section SectionSix

private lemma minTropical_dotProduct_fin_one (a b : ℝ) :
    (fun _ : Fin 1 ↦ MinTropical.trop (a : WithTop ℝ)) ⬝ᵥ
      (fun _ : Fin 1 ↦ MinTropical.trop (b : WithTop ℝ)) =
        MinTropical.trop ((a + b : ℝ) : WithTop ℝ) := by
  simp [dotProduct, ← MinTropical.trop_add, ← WithTop.coe_add]

private lemma maxTropical_dotProduct_fin_one (a b : ℝ) :
    (fun _ : Fin 1 ↦ MaxTropical.trop (a : WithBot ℝ)) ⬝ᵥ
      (fun _ : Fin 1 ↦ MaxTropical.trop (b : WithBot ℝ)) =
        MaxTropical.trop ((a + b : ℝ) : WithBot ℝ) := by
  simp [dotProduct, ← MaxTropical.trop_add, ← WithBot.coe_add]

/-- On a finite vertex type, a graph admits a `1`-dimensional min-plus tropical dot product
representation if and only if it admits a `1`-dimensional max-plus tropical dot product
representation. -/
theorem hasMinTropicalDotProductRep_one_iff_hasMaxTropicalDotProductRep_one {V : Type*}
    [Finite V] {G : SimpleGraph V} :
    G.HasMinTropicalDotProductRep 1 ↔ G.HasMaxTropicalDotProductRep 1 := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := exists_real_isMinTropicalDotProductRep h.exists_one.choose_spec
    refine ⟨fun v _ ↦ MaxTropical.trop (w v 0 : WithBot ℝ), 1, zero_lt_one, fun u v huv ↦ ?_⟩
    rw [maxTropical_dotProduct_fin_one, ← MaxTropical.untrop_le_iff, MaxTropical.untrop_trop,
      MaxTropical.untrop_trop, WithBot.coe_le_coe]
    simpa [Fin.forall_fin_one] using (isMinTropicalDotProductRep_of_real_iff.mp hw).2 huv
  · intro h
    obtain ⟨w, hw⟩ := exists_real_isMaxTropicalDotProductRep h.exists_one.choose_spec
    refine ⟨fun v _ ↦ MinTropical.trop (w v 0 : WithTop ℝ), 1, zero_lt_one, fun u v huv ↦ ?_⟩
    rw [minTropical_dotProduct_fin_one, ← MinTropical.untrop_le_iff, MinTropical.untrop_trop,
      MinTropical.untrop_trop, WithTop.coe_le_coe]
    simpa [Fin.exists_fin_one] using (isMaxTropicalDotProductRep_of_real_iff.mp hw).2 huv

/-- **Section 6, Theorem 1 (min-plus, corrected `≤ 1` boundary)**:
`G.minTropicalDotProductDim ≤ 1` if and only if `G` is a threshold graph. -/
theorem min_tropical_dim_le_one_iff_threshold {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.minTropicalDotProductDim ≤ 1 ↔ G.IsThresholdGraph := by
  rw [minTropicalDotProductDim_le_iff]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := exists_real_isMinTropicalDotProductRep h.exists_one.choose_spec
    refine isThresholdGraph_iff_exists_weightedThresholdGraphLe_one.mpr ⟨fun v ↦ w v 0, ?_⟩
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · simp only [weightedThresholdGraphLe_adj, huv, ne_eq, not_false_eq_true, true_and]
      simpa [Fin.forall_fin_one] using (isMinTropicalDotProductRep_of_real_iff.mp hw).2 huv
  · intro hG
    obtain ⟨w, rfl⟩ := isThresholdGraph_iff_exists_weightedThresholdGraphLe_one.mp hG
    refine ⟨fun v _ ↦ MinTropical.trop (w v : WithTop ℝ), 1, zero_lt_one, fun u v huv ↦ ?_⟩
    rw [minTropical_dotProduct_fin_one, ← MinTropical.untrop_le_iff, MinTropical.untrop_trop,
      MinTropical.untrop_trop, WithTop.coe_le_coe, weightedThresholdGraphLe_adj]
    simp [huv]

/-- Sharp dimension-`1` characterization for min-plus representations:
`G.minTropicalDotProductDim = 1` if and only if `G` is a non-complete threshold graph. -/
theorem min_tropical_dim_eq_one_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.minTropicalDotProductDim = 1 ↔ G.IsThresholdGraph ∧ G ≠ ⊤ := by
  rw [← min_tropical_dim_le_one_iff_threshold, ne_eq, ← minTropicalDotProductDim_eq_zero_iff]
  omega

/-- **Section 6, Theorem 1 (max-plus, corrected `≤ 1` boundary)**:
`G.maxTropicalDotProductDim ≤ 1` if and only if `G` is a threshold graph. -/
theorem max_tropical_dim_le_one_iff_threshold {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.maxTropicalDotProductDim ≤ 1 ↔ G.IsThresholdGraph := by
  rw [maxTropicalDotProductDim_le_iff,
    ← hasMinTropicalDotProductRep_one_iff_hasMaxTropicalDotProductRep_one,
    ← minTropicalDotProductDim_le_iff]
  exact min_tropical_dim_le_one_iff_threshold

/-- Sharp dimension-`1` characterization for max-plus representations:
`G.maxTropicalDotProductDim = 1` if and only if `G` is a non-edgeless threshold graph. -/
theorem max_tropical_dim_eq_one_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.maxTropicalDotProductDim = 1 ↔ G.IsThresholdGraph ∧ G ≠ ⊥ := by
  rw [← max_tropical_dim_le_one_iff_threshold, ne_eq, ← maxTropicalDotProductDim_eq_zero_iff]
  omega

/-- Erratum boundary witness: any complete graph `⊤` has `minTropicalDotProductDim = 0`. -/
theorem min_tropical_dim_top_eq_zero {V : Type*} [Finite V] :
    (⊤ : SimpleGraph V).minTropicalDotProductDim = 0 :=
  minTropicalDotProductDim_top

/-- Erratum boundary witness: any edgeless graph `⊥` has `maxTropicalDotProductDim = 0`. -/
theorem max_tropical_dim_bot_eq_zero {V : Type*} [Finite V] :
    (⊥ : SimpleGraph V).maxTropicalDotProductDim = 0 :=
  maxTropicalDotProductDim_bot

/-- **Section 6, Theorem (`\ref{threshdim}`)**: for every finite graph `G`,
`G.maxTropicalDotProductDim = G.thresholdDimension`. Proved by constructing the coordinate vector
`f v j = g_j v` from threshold realizations (`≤`) and extracting coordinate threshold subgraphs
(`≥`). -/
theorem max_tropical_eq_threshold_dim {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.maxTropicalDotProductDim = G.thresholdDimension := by
  apply le_antisymm
  · obtain ⟨T, hT, hsup⟩ := G.hasThresholdDimensionLe_thresholdDimension
    choose g hg using fun j : Fin G.thresholdDimension ↦
      isThresholdGraph_iff_exists_weightedThresholdGraphLe_one.mp (hT j)
    refine maxTropicalDotProductDim_le_iff.mpr
      ⟨fun v j ↦ MaxTropical.trop (g j v : WithBot ℝ), 1,
        isMaxTropicalDotProductRep_of_real zero_lt_one fun u v huv ↦ ?_⟩
    have hadj : G.Adj u v ↔ (⨆ j, T j).Adj u v := by rw [hsup]
    rw [hadj, iSup_adj]
    refine exists_congr fun j ↦ ?_
    rw [hg j, weightedThresholdGraphLe_adj, and_iff_right huv]
  · obtain ⟨w, hw⟩ := exists_real_isMaxTropicalDotProductRep
      G.hasMaxTropicalDotProductRep_maxTropicalDotProductDim.exists_one.choose_spec
    let T : Fin G.maxTropicalDotProductDim → SimpleGraph V := fun j ↦
      weightedThresholdGraphLe (fun v ↦ w v j) 1
    refine thresholdDimension_le_iff.mpr ⟨T, fun j ↦
      isThresholdGraph_iff_exists_weightedThresholdGraphLe_one.mpr ⟨fun v ↦ w v j, rfl⟩, ?_⟩
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · simp only [iSup_adj, T, weightedThresholdGraphLe_adj, huv, ne_eq, not_false_eq_true,
        true_and]
      exact ((isMaxTropicalDotProductRep_of_real_iff.mp hw).2 huv).symm

/-- **Section 6, Chvátal–Hammer Corollary (upper bound)**:
`G.maxTropicalDotProductDim ≤ Nat.card V - G.indepNum`. -/
theorem max_tropical_le_card_sub_indepNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.maxTropicalDotProductDim ≤ Nat.card V - G.indepNum := by
  rw [max_tropical_eq_threshold_dim]
  exact G.thresholdDimension_le_natCard_sub_indepNum

/-- **Section 6, Chvátal–Hammer Corollary (triangle-free equality)**: if `G` is triangle-free,
then `G.maxTropicalDotProductDim = Nat.card V - G.indepNum`. -/
theorem max_tropical_eq_card_sub_indepNum_of_triangleFree {V : Type*} [Finite V]
    {G : SimpleGraph V} (hcf : G.CliqueFree 3) :
    G.maxTropicalDotProductDim = Nat.card V - G.indepNum := by
  rw [max_tropical_eq_threshold_dim]
  exact hcf.thresholdDimension_eq_natCard_sub_indepNum

/-- **Section 6, Theorem (`L247`)**: for every finite graph `G`,
`G.minTropicalDotProductDim = G.thresholdIntersectionNumber`. Proved by extracting coordinate
threshold supergraphs from a real min-plus representation (`≥`) and assembling coordinate weights
from a threshold intersection (`≤`). -/
theorem min_tropical_eq_threshold_intersection {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.minTropicalDotProductDim = G.thresholdIntersectionNumber := by
  apply le_antisymm
  · obtain ⟨T, hT, hinf⟩ := G.hasThresholdIntersectionLe_thresholdIntersectionNumber
    choose f hf using fun i : Fin G.thresholdIntersectionNumber ↦
      isThresholdGraph_iff_exists_weightedThresholdGraphLe_one.mp (hT i)
    refine minTropicalDotProductDim_le_iff.mpr
      ⟨fun v i ↦ MinTropical.trop (f i v : WithTop ℝ), 1,
        isMinTropicalDotProductRep_of_real zero_lt_one fun u v huv ↦ ?_⟩
    have hadj : G.Adj u v ↔ (⨅ i, T i).Adj u v := by rw [hinf]
    rw [hadj, iInf_adj, and_iff_left huv]
    refine forall_congr' fun i ↦ ?_
    rw [hf i, weightedThresholdGraphLe_adj, and_iff_right huv]
  · obtain ⟨w, hw⟩ := exists_real_isMinTropicalDotProductRep
      G.hasMinTropicalDotProductRep_minTropicalDotProductDim.exists_one.choose_spec
    let T : Fin G.minTropicalDotProductDim → SimpleGraph V := fun i ↦
      weightedThresholdGraphLe (fun v ↦ w v i) 1
    refine thresholdIntersectionNumber_le_iff.mpr ⟨T, fun i ↦
      isThresholdGraph_iff_exists_weightedThresholdGraphLe_one.mpr ⟨fun v ↦ w v i, rfl⟩, ?_⟩
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · simp only [iInf_adj, T, weightedThresholdGraphLe_adj, huv, ne_eq, not_false_eq_true,
        true_and, and_true]
      exact ((isMinTropicalDotProductRep_of_real_iff.mp hw).2 huv).symm

/-- De Morgan duality between threshold intersection number and complement threshold dimension:
`G = ⋂ᵢ Tᵢ ↔ Gᶜ = ⋃ᵢ Tᵢᶜ` via complement closure of threshold graphs. -/
theorem threshold_intersection_eq_threshold_dim_compl {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.thresholdIntersectionNumber = Gᶜ.thresholdDimension := by
  apply le_antisymm
  · obtain ⟨T, hT, hsup⟩ := Gᶜ.hasThresholdDimensionLe_thresholdDimension
    refine thresholdIntersectionNumber_le_iff.mpr ⟨fun i ↦ (T i)ᶜ, fun i ↦ (hT i).compl, ?_⟩
    ext u v
    have hadj : Gᶜ.Adj u v ↔ (⨆ i, T i).Adj u v := by rw [hsup]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [iInf_adj, compl_adj, huv, ne_eq, not_false_eq_true, true_and, and_true]
      simpa [huv] using (not_congr hadj).symm
  · obtain ⟨T, hT, hinf⟩ := G.hasThresholdIntersectionLe_thresholdIntersectionNumber
    refine thresholdDimension_le_iff.mpr ⟨fun i ↦ (T i)ᶜ, fun i ↦ (hT i).compl, ?_⟩
    ext u v
    have hadj : G.Adj u v ↔ (⨅ i, T i).Adj u v := by rw [hinf]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [iSup_adj, compl_adj, huv, ne_eq, not_false_eq_true, true_and]
      simpa [huv] using (not_congr hadj).symm

/-- **Section 6, Theorem (`L257`)**: Fourfold duality
`Θ̂(G) = ρ_T(G) = ρ_T̂(Gᶜ) = Θ(Gᶜ)`. -/
theorem fourfold_duality {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.thresholdIntersectionNumber = G.minTropicalDotProductDim ∧
      G.minTropicalDotProductDim = Gᶜ.maxTropicalDotProductDim ∧
      Gᶜ.maxTropicalDotProductDim = Gᶜ.thresholdDimension := by
  have h1 : G.thresholdIntersectionNumber = G.minTropicalDotProductDim :=
    (min_tropical_eq_threshold_intersection G).symm
  have h3 : Gᶜ.maxTropicalDotProductDim = Gᶜ.thresholdDimension :=
    max_tropical_eq_threshold_dim Gᶜ
  have h2 : G.minTropicalDotProductDim = Gᶜ.maxTropicalDotProductDim := by
    rw [← h1, h3, threshold_intersection_eq_threshold_dim_compl]
  exact ⟨h1, h2, h3⟩

/-- **Section 6, Corollary (`L263`)**: if `G` is self-complementary (`G ≃g Gᶜ`), then
`G.minTropicalDotProductDim = G.maxTropicalDotProductDim`. -/
theorem self_compl_min_eq_max {V : Type*} [Finite V] {G : SimpleGraph V} (e : G ≃g Gᶜ) :
    G.minTropicalDotProductDim = G.maxTropicalDotProductDim := by
  rw [(fourfold_duality G).2.1, ← e.maxTropicalDotProductDim_eq]

end SectionSix

/-! ### Section 7 (first half): Small witnesses, induced-threshold bound, join, multipartite -/

section SectionSevenFirstHalf

/-- **Section 7, Corollary (`L269`)**: `(cycleGraph 4).minTropicalDotProductDim = 2`. -/
theorem min_tropical_cycle_four : (cycleGraph 4).minTropicalDotProductDim = 2 := by
  rw [(fourfold_duality (cycleGraph 4)).2.1, (fourfold_duality (cycleGraph 4)).2.2,
    twoK2GraphIsoComplCycleFour.symm.thresholdDimension_eq, thresholdDimension_twoK2Graph]

/-- **Section 7, Corollary (`L272`)**: `twoK2Graph.minTropicalDotProductDim = 2`. -/
theorem min_tropical_twoK2 : twoK2Graph.minTropicalDotProductDim = 2 := by
  rw [(fourfold_duality twoK2Graph).2.1, (fourfold_duality twoK2Graph).2.2,
    twoK2GraphIsoComplCycleFour.compl.thresholdDimension_eq, compl_compl,
    thresholdDimension_cycleGraph_four]

/-- **Section 7, Corollary (`L275`)**: `(pathGraph 4).minTropicalDotProductDim = 2`. -/
theorem min_tropical_path_four : (pathGraph 4).minTropicalDotProductDim = 2 := by
  rw [self_compl_min_eq_max pathGraphFourComplIso, max_tropical_eq_threshold_dim,
    thresholdDimension_pathGraph_four]

private lemma min_tropical_le_card_sub_add_one_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Finite W] (H : SimpleGraph W) (S : Set W),
      (H.induce S).IsThresholdGraph → Nat.card ↥Sᶜ = n → H.minTropicalDotProductDim ≤ n + 1
  | 0, W, _, H, S, hS, hn => by
    have hemp : IsEmpty ↥Sᶜ := (Finite.card_eq_zero_iff (α := ↥Sᶜ)).mp hn
    let e : H ≃g H.induce S :=
      ⟨⟨fun w ↦ ⟨w, by by_contra hw; exact hemp.false ⟨w, hw⟩⟩, Subtype.val,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    exact min_tropical_dim_le_one_iff_threshold.mpr (e.isThresholdGraph_iff.mpr hS)
  | m + 1, W, _, H, S, hS, hn => by
    classical
    obtain ⟨⟨v, hvS⟩⟩ := Finite.card_pos_iff.mp (by omega : 0 < Nat.card ↥Sᶜ)
    let W' := ({v}ᶜ : Set W)
    let H' := H.induce W'
    let S' : Set W' := Subtype.val ⁻¹' S
    let eS : H'.induce S' ≃g H.induce S :=
      ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, fun y ↦ ⟨⟨y.1, fun h ↦ hvS (h ▸ y.2)⟩, y.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    let eC : ↥S'ᶜ ⊕ Fin 1 ≃ ↥Sᶜ :=
      { toFun | .inl x => ⟨x.1.1, x.2⟩ | .inr _ => ⟨v, hvS⟩
        invFun y := if hy : y.1 = v then .inr 0 else .inl ⟨⟨y.1, hy⟩, y.2⟩
        left_inv := fun z ↦ by
          rcases z with ⟨⟨x, hx⟩, _⟩ | i
          · have hx' : x ≠ v := hx; simp [hx']
          · simp [Subsingleton.elim i 0]
        right_inv := by rintro ⟨y, hy⟩; by_cases h : y = v <;> simp [h] }
    have hcard_eq : Nat.card (↥S'ᶜ ⊕ Fin 1) = Nat.card ↥Sᶜ := Nat.card_congr eC
    rw [Nat.card_sum, Nat.card_fin, hn] at hcard_eq
    have ih := min_tropical_le_card_sub_add_one_aux m H' S' (eS.isThresholdGraph_iff.mpr hS)
      (by omega)
    exact (min_tropical_dim_le_induce_compl_add_one H v).trans (Nat.add_le_add_right ih 1)

/-- If `S` induces a threshold subgraph of a finite graph `G`, then
`G.minTropicalDotProductDim ≤ Nat.card V - Nat.card S + 1`. -/
theorem min_tropical_le_card_sub_add_one_of_isThreshold {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : (G.induce S).IsThresholdGraph) :
    G.minTropicalDotProductDim ≤ Nat.card V - Nat.card S + 1 := by
  classical
  let e : ↥S ⊕ ↥Sᶜ ≃ V :=
    { toFun | .inl x => x.1 | .inr x => x.1
      invFun v := if hv : v ∈ S then .inl ⟨v, hv⟩ else .inr ⟨v, hv⟩
      left_inv := fun z ↦ by
        rcases z with ⟨x, hx⟩ | ⟨x, hx⟩
        · simp [hx]
        · have hx' : x ∉ S := hx; simp [hx']
      right_inv := fun v ↦ by by_cases hv : v ∈ S <;> simp [hv] }
  have hsum : Nat.card S + Nat.card ↥Sᶜ = Nat.card V := by
    rw [← Nat.card_sum, Nat.card_congr e]
  exact min_tropical_le_card_sub_add_one_aux (Nat.card V - Nat.card S) G S hS (by omega)

/-- **Section 7, Corollary (`L281-282`)**: for any finite graph `G` on `n ≥ 3` vertices, the
largest induced threshold subgraph order `k` satisfies `3 ≤ k` and
`G.minTropicalDotProductDim ≤ Nat.card V - k + 1`. -/
theorem min_tropical_le_card_sub_maxThreshold_add_one {V : Type*} [Finite V]
    (G : SimpleGraph V) (hV : 3 ≤ Nat.card V) :
    3 ≤ sSup {m : ℕ | ∃ S : Set V, (G.induce S).IsThresholdGraph ∧ Nat.card S = m} ∧
      G.minTropicalDotProductDim ≤ Nat.card V -
        sSup {m : ℕ | ∃ S : Set V, (G.induce S).IsThresholdGraph ∧ Nat.card S = m} + 1 := by
  let _ := Fintype.ofFinite V
  classical
  let A : Set ℕ := {m : ℕ | ∃ S : Set V, (G.induce S).IsThresholdGraph ∧ Nat.card S = m}
  have hbdd : BddAbove A := ⟨Nat.card V, fun m ⟨S, _, hSm⟩ ↦ by
    simpa only [← hSm, Nat.card_eq_fintype_card] using
      Fintype.card_le_of_injective _ Subtype.coe_injective⟩
  obtain ⟨S₃, _, hS₃card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa only [Finset.card_univ, ← Nat.card_eq_fintype_card] using hV)
  have hS₃_nat : Nat.card (S₃ : Set V) = 3 := by simpa [Nat.card_eq_fintype_card] using hS₃card
  have h3_mem : 3 ∈ A := ⟨S₃, isThresholdGraph_of_card_le_three (by omega) _, hS₃_nat⟩
  have h3_le : 3 ≤ sSup A := le_csSup hbdd h3_mem
  obtain ⟨S, hS, hScard⟩ := Nat.sSup_mem ⟨3, h3_mem⟩ hbdd
  refine ⟨h3_le, ?_⟩
  simpa only [hScard] using min_tropical_le_card_sub_add_one_of_isThreshold hS

private lemma shift_nonneg_real {V : Type*} [Finite V] {k : ℕ} (w : V → Fin k → ℝ) :
    ∃ w' : V → Fin k → ℝ, (∀ v i, 0 ≤ w' v i) ∧
      ∀ u v i, 1 ≤ w' u i + w' v i ↔ 1 ≤ w u i + w v i := by
  let _ := Fintype.ofFinite V
  classical
  let S : Finset ℝ := insert 0 (Finset.univ.image fun p : V × Fin k ↦ -w p.1 p.2)
  let C : ℝ := S.max' ⟨0, Finset.mem_insert_self _ _⟩
  have hC0 : 0 ≤ C := Finset.le_max' S 0 (Finset.mem_insert_self _ _)
  have hCw : ∀ v i, -w v i ≤ C := fun v i ↦ Finset.le_max' S (-w v i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (v, i))))
  have hden : 0 < 1 + 2 * C := by linarith
  refine ⟨fun v i ↦ (w v i + C) / (1 + 2 * C), fun v i ↦ ?_, fun u v i ↦ ?_⟩
  · exact div_nonneg (by linarith [hCw v i]) hden.le
  · rw [← add_div, one_le_div hden]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Any finite `k`-dimensional min-plus tropical DPR admits a nonnegative real representation at
threshold `1`. -/
theorem exists_nonneg_real_isMinTropicalDotProductRep {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (h : G.HasMinTropicalDotProductRep k) :
    ∃ w : V → Fin k → ℝ, (∀ v i, 0 ≤ w v i) ∧
      G.IsMinTropicalDotProductRep (fun v i ↦ MinTropical.trop (w v i : WithTop ℝ)) 1 := by
  obtain ⟨w, hw⟩ := exists_real_isMinTropicalDotProductRep h.exists_one.choose_spec
  obtain ⟨w', hw'_nonneg, hw'_iff⟩ := shift_nonneg_real w
  refine ⟨w', hw'_nonneg, isMinTropicalDotProductRep_of_real zero_lt_one fun u v huv ↦ ?_⟩
  rw [(isMinTropicalDotProductRep_of_real_iff.mp hw).2 huv]
  exact forall_congr' fun i ↦ (hw'_iff u v i).symm

/-- Paper's `1_k` construction (`L287-293`) for min-plus join with `⊤`: when `w ≥ 0` represents
`G` at threshold `1`, extending by `1` on `W` represents `G.join ⊤` at `t = 1`. -/
theorem isMinTropicalDotProductRep_join_top_ones {V W : Type*} {G : SimpleGraph V} {k : ℕ}
    {w : V → Fin k → ℝ} (hw : ∀ v i, 0 ≤ w v i)
    (hrep : G.IsMinTropicalDotProductRep (fun v i ↦ MinTropical.trop (w v i : WithTop ℝ)) 1) :
    (G.join (⊤ : SimpleGraph W)).IsMinTropicalDotProductRep
      (fun x i ↦ MinTropical.trop ((Sum.elim w (fun _ _ ↦ (1 : ℝ)) x i : ℝ) : WithTop ℝ))
      1 := by
  refine isMinTropicalDotProductRep_of_real zero_lt_one fun x y hxy ↦ ?_
  rcases x with u | u <;> rcases y with v | v
  · have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inl h)
    simpa using (isMinTropicalDotProductRep_of_real_iff.mp hrep).2 huv
  · exact iff_of_true (join_adj_inl_inr u v) fun i ↦ by simp; linarith [hw u i]
  · exact iff_of_true (join_adj_inl_inr v u).symm fun i ↦ by simp; linarith [hw v i]
  · have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inr h)
    simp [huv]

/-- **Section 7, Lemma (`\ref{vee}`)**: `(G.join (⊤ : SimpleGraph W)).minTropicalDotProductDim =
G.minTropicalDotProductDim`. -/
theorem join_top_min_tropical_dim {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) :
    (G.join (⊤ : SimpleGraph W)).minTropicalDotProductDim = G.minTropicalDotProductDim := by
  apply le_antisymm
  · obtain ⟨w, hw_nonneg, hw_rep⟩ := exists_nonneg_real_isMinTropicalDotProductRep
      G.hasMinTropicalDotProductRep_minTropicalDotProductDim
    exact minTropicalDotProductDim_le_iff.mpr
      ⟨_, 1, isMinTropicalDotProductRep_join_top_ones hw_nonneg hw_rep⟩
  · exact Embedding.joinInl.minTropicalDotProductDim_le

/-- Any finite `k`-dimensional max-plus tropical DPR admits a nonnegative real representation at
threshold `1`. -/
theorem exists_nonneg_real_isMaxTropicalDotProductRep {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (h : G.HasMaxTropicalDotProductRep k) :
    ∃ w : V → Fin k → ℝ, (∀ v i, 0 ≤ w v i) ∧
      G.IsMaxTropicalDotProductRep (fun v i ↦ MaxTropical.trop (w v i : WithBot ℝ)) 1 := by
  obtain ⟨w, hw⟩ := exists_real_isMaxTropicalDotProductRep h.exists_one.choose_spec
  obtain ⟨w', hw'_nonneg, hw'_iff⟩ := shift_nonneg_real w
  refine ⟨w', hw'_nonneg, isMaxTropicalDotProductRep_of_real zero_lt_one fun u v huv ↦ ?_⟩
  rw [(isMaxTropicalDotProductRep_of_real_iff.mp hw).2 huv]
  exact exists_congr fun i ↦ (hw'_iff u v i).symm

/-- Paper's `1_k` construction (`L295`) for max-plus join with `⊤`: when `0 < k` and `w ≥ 0`
represents `G` at threshold `1`, extending by `1` on `W` represents `G.join ⊤` at `t = 1`. -/
theorem isMaxTropicalDotProductRep_join_top_ones {V W : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k) {w : V → Fin k → ℝ} (hw : ∀ v i, 0 ≤ w v i)
    (hrep : G.IsMaxTropicalDotProductRep (fun v i ↦ MaxTropical.trop (w v i : WithBot ℝ)) 1) :
    (G.join (⊤ : SimpleGraph W)).IsMaxTropicalDotProductRep
      (fun x i ↦ MaxTropical.trop ((Sum.elim w (fun _ _ ↦ (1 : ℝ)) x i : ℝ) : WithBot ℝ))
      1 := by
  refine isMaxTropicalDotProductRep_of_real zero_lt_one fun x y hxy ↦ ?_
  rcases x with u | u <;> rcases y with v | v
  · have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inl h)
    simpa using (isMaxTropicalDotProductRep_of_real_iff.mp hrep).2 huv
  · exact iff_of_true (join_adj_inl_inr u v) ⟨⟨0, hk⟩, by simp; linarith [hw u ⟨0, hk⟩]⟩
  · exact iff_of_true (join_adj_inl_inr v u).symm ⟨⟨0, hk⟩, by simp; linarith [hw v ⟨0, hk⟩]⟩
  · have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inr h)
    exact iff_of_true (by simp [huv]) ⟨⟨0, hk⟩, by simp⟩

/-- Corrected max-plus remark (`L295`): joining `⊤ : SimpleGraph W` preserves
`maxTropicalDotProductDim` whenever `G ≠ ⊥`. -/
theorem join_top_max_tropical_dim_of_ne_bot {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} (hG : G ≠ ⊥) :
    (G.join (⊤ : SimpleGraph W)).maxTropicalDotProductDim = G.maxTropicalDotProductDim := by
  apply le_antisymm
  · have hk : 0 < G.maxTropicalDotProductDim :=
      Nat.pos_of_ne_zero fun h0 ↦ hG (maxTropicalDotProductDim_eq_zero_iff.mp h0)
    obtain ⟨w, hw_nonneg, hw_rep⟩ := exists_nonneg_real_isMaxTropicalDotProductRep
      G.hasMaxTropicalDotProductRep_maxTropicalDotProductDim
    exact maxTropicalDotProductDim_le_iff.mpr
      ⟨_, 1, isMaxTropicalDotProductRep_join_top_ones hk hw_nonneg hw_rep⟩
  · exact Embedding.joinInl.maxTropicalDotProductDim_le

/-- General max-plus join bound: joining `⊤ : SimpleGraph W` increases `maxTropicalDotProductDim`
by at most `1`. -/
theorem join_top_max_tropical_dim_le {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) :
    (G.join (⊤ : SimpleGraph W)).maxTropicalDotProductDim ≤ G.maxTropicalDotProductDim + 1 := by
  by_cases hG : G = ⊥
  · subst hG
    exact (max_tropical_dim_le_one_iff_threshold.mpr (isThresholdGraph_bot.join_top W)).trans
      (Nat.le_add_left 1 _)
  · rw [join_top_max_tropical_dim_of_ne_bot hG]
    exact Nat.le_succ _

/-- Erratum counterexample for `L295`: when `G = (⊥ : SimpleGraph (Fin 1))` and `W = Fin 1`,
`(G.join ⊤).maxTropicalDotProductDim = 1 ≠ 0 = G.maxTropicalDotProductDim`. -/
theorem bot_join_top_max_tropical_dim_ne :
    ((⊥ : SimpleGraph (Fin 1)).join (⊤ : SimpleGraph (Fin 1))).maxTropicalDotProductDim ≠
      (⊥ : SimpleGraph (Fin 1)).maxTropicalDotProductDim := by
  have hne : (⊥ : SimpleGraph (Fin 1)).join (⊤ : SimpleGraph (Fin 1)) ≠ ⊥ := by
    intro hbot
    have hadj : ((⊥ : SimpleGraph (Fin 1)).join (⊤ : SimpleGraph (Fin 1))).Adj
        (.inl 0) (.inr 0) := join_adj_inl_inr 0 0
    rw [hbot] at hadj
    exact (bot_adj _ _).mp hadj
  have h1 : ((⊥ : SimpleGraph (Fin 1)).join (⊤ : SimpleGraph (Fin 1))).maxTropicalDotProductDim =
      1 :=
    max_tropical_dim_eq_one_iff.mpr ⟨isThresholdGraph_bot.join_top (Fin 1), hne⟩
  rw [h1, max_tropical_dim_bot_eq_zero]
  omega

/-- The paper's `0`/`1` vector encoding (`L299`) for a complete `k`-partite graph `V`: vertex
`p` gets `0` in coordinate `p.1` and `1` in all other coordinates. -/
def completeMultipartiteVec {k : ℕ} (V : Fin k → Type*) (p : Σ j : Fin k, V j) (i : Fin k) :
    ℝ :=
  if p.1 = i then 0 else 1

/-- Definitional expansion of `completeMultipartiteVec`. -/
lemma completeMultipartiteVec_def {k : ℕ} (V : Fin k → Type*) (p : Σ j : Fin k, V j)
    (i : Fin k) :
    completeMultipartiteVec V p i = (if p.1 = i then 0 else 1) := by rfl

/-- Evaluation of `completeMultipartiteVec`. -/
@[simp, grind =]
theorem completeMultipartiteVec_apply {k : ℕ} (V : Fin k → Type*) (p : Σ j : Fin k, V j)
    (i : Fin k) :
    completeMultipartiteVec V p i = if p.1 = i then 0 else 1 := by rfl

/-- Verification of the paper's `0`/`1` min-plus `k`-tropical DPR for
`completeMultipartiteGraph V` at threshold `1`. -/
theorem isMinTropicalDotProductRep_completeMultipartiteVec {k : ℕ} (V : Fin k → Type*) :
    (completeMultipartiteGraph V).IsMinTropicalDotProductRep
      (fun p i ↦ MinTropical.trop (completeMultipartiteVec V p i : WithTop ℝ)) 1 := by
  refine isMinTropicalDotProductRep_of_real zero_lt_one fun p q _ ↦ ?_
  simp only [comap_adj, top_adj, ne_eq, completeMultipartiteVec_apply]
  constructor
  · intro hpq i
    by_cases hpi : p.1 = i <;> by_cases hqi : q.1 = i
    · exact absurd (hpi.trans hqi.symm) hpq
    · simp [hpi, hqi]
    · simp [hpi, hqi]
    · simp [hpi, hqi]
  · intro hall hpq
    have h0 := hall p.1
    simp [hpq] at h0
    linarith

/-- **Section 7, Theorem (`L298`)**: every finite complete `k`-partite graph satisfies
`minTropicalDotProductDim ≤ k`. -/
theorem complete_k_partite_min_tropical_le {k : ℕ} (V : Fin k → Type*) [∀ i, Finite (V i)] :
    (completeMultipartiteGraph V).minTropicalDotProductDim ≤ k :=
  minTropicalDotProductDim_le_iff.mpr
    ⟨_, 1, isMinTropicalDotProductRep_completeMultipartiteVec V⟩

/-- **Section 7, Corollary (`L303`)**: if every part of a finite complete `k`-partite graph
has cardinality greater than `1`, then `minTropicalDotProductDim = k`. -/
theorem complete_k_partite_min_tropical_eq_of_nontrivial {k : ℕ} (V : Fin k → Type*)
    [∀ i, Finite (V i)] [∀ i, Nontrivial (V i)] :
    (completeMultipartiteGraph V).minTropicalDotProductDim = k := by
  refine le_antisymm (complete_k_partite_min_tropical_le V) ?_
  rw [(fourfold_duality (completeMultipartiteGraph V)).2.1,
    (fourfold_duality (completeMultipartiteGraph V)).2.2]
  have hpair : ∀ i : Fin k, ∃ x y : V i, x ≠ y := fun i ↦ exists_pair_ne (V i)
  choose x y hxy using hpair
  refine le_thresholdDimension_of_pairwise_twoK2 (fun i ↦ ⟨i, x i⟩) (fun i ↦ ⟨i, y i⟩)
    (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · simp [compl_adj, hxy i]
  · simp [compl_adj, hij]

/-- **Section 7, Corollary (`L306`)**: if a finite complete `k`-partite graph with nonempty parts
has `m` parts of cardinality `1`, then `minTropicalDotProductDim = k - m` (generalizing `L306`'s
`m < k` hypothesis to include `m = k`, where `G ≃g ⊤` and `minTropicalDotProductDim = 0`). -/
theorem complete_k_partite_min_tropical_eq_sub {k m : ℕ} (V : Fin k → Type*)
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
    (hcard : {i : Fin k | Nat.card (V i) = 1}.ncard = m) :
    (completeMultipartiteGraph V).minTropicalDotProductDim = k - m := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter fun i ↦ Nat.card (V i) = 1
  let B : Finset (Fin k) := Finset.univ \ S
  have hS_coe : (S : Set (Fin k)) = {i : Fin k | Nat.card (V i) = 1} := by ext i; simp [S]
  have hS_card : S.card = m := by rw [← Set.ncard_coe_finset, hS_coe, hcard]
  have hB_card : Fintype.card B = k - m := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin, hS_card]
  have hB_nontriv : ∀ i ∈ B, Nontrivial (V i) := fun i hi ↦ by
    have hne1 : Nat.card (V i) ≠ 1 := by simpa [S, B] using hi
    have hpos : 0 < Nat.card (V i) := Nat.card_pos
    exact Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hS_sub : ∀ i ∈ S, Subsingleton (V i) := fun i hi ↦
    Finite.card_le_one_iff_subsingleton.mp (by simpa [S] using hi : Nat.card (V i) = 1).le
  let eB : Fin (k - m) ≃ B := (Fintype.equivFinOfCardEq hB_card).symm
  let V' : Fin (k - m) → Type _ := fun r ↦ V (eB r).1
  have : ∀ r, Nontrivial (V' r) := fun r ↦ hB_nontriv (eB r).1 (eB r).2
  let partIdx : (Σ r : Fin (k - m), V' r) ⊕ S → Fin k
    | .inl ⟨r, _⟩ => (eB r).1
    | .inr ⟨i, _⟩ => i
  let toFun : (Σ i : Fin k, V i) → (Σ r : Fin (k - m), V' r) ⊕ S := fun ⟨i, x⟩ ↦
    if hi : i ∈ B then
      .inl ⟨eB.symm ⟨i, hi⟩,
        cast (congrArg V (congrArg Subtype.val (eB.apply_symm_apply ⟨i, hi⟩)).symm) x⟩
    else .inr ⟨i, by simpa [B] using hi⟩
  let invFun : (Σ r : Fin (k - m), V' r) ⊕ S → (Σ i : Fin k, V i)
    | .inl ⟨r, x⟩ => ⟨(eB r).1, x⟩
    | .inr ⟨i, _⟩ => ⟨i, Classical.arbitrary (V i)⟩
  have hpart : ∀ p : Σ i : Fin k, V i, partIdx (toFun p) = p.1 := fun ⟨i, x⟩ ↦ by
    dsimp only [toFun]
    split_ifs with hi
    · exact congrArg Subtype.val (eB.apply_symm_apply ⟨i, hi⟩)
    · rfl
  let iso : completeMultipartiteGraph V ≃g
      (completeMultipartiteGraph V').join (⊤ : SimpleGraph S) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨i, x⟩ ↦ by
        dsimp only [toFun]
        split_ifs with hi
        · dsimp only [invFun]
          refine Sigma.ext (congrArg Subtype.val (eB.apply_symm_apply ⟨i, hi⟩)) ?_
          exact cast_heq _ x
        · have hiS : i ∈ S := by simpa [B] using hi
          have := hS_sub i hiS
          exact congrArg (Sigma.mk i) (Subsingleton.elim _ x)
      right_inv := fun z ↦ by
        rcases z with ⟨r, x⟩ | ⟨i, hi⟩
        · dsimp only [invFun, toFun]
          split_ifs with hr
          · congr 1
            refine Sigma.ext (eB.symm_apply_apply r) ?_
            exact cast_heq _ x
          · exact (hr (eB r).2).elim
        · dsimp only [invFun, toFun]
          have hiB : i ∉ B := by simpa [B] using hi
          split_ifs
          rfl
      map_rel_iff' := fun {p q} ↦ by
        have hjoin : ∀ a b : (Σ r : Fin (k - m), V' r) ⊕ S,
            ((completeMultipartiteGraph V').join (⊤ : SimpleGraph S)).Adj a b ↔
              partIdx a ≠ partIdx b := by
          intro a b
          rcases a with ⟨r₁, _⟩ | ⟨i, hi⟩ <;> rcases b with ⟨r₂, _⟩ | ⟨j, hj⟩
          · simp [join_adj_inl, partIdx]
          · have hne : (eB r₁).1 ≠ j := fun h ↦
              (Finset.mem_sdiff.mp (eB r₁).2).2 (h ▸ hj)
            simp [join_adj_inl_inr, partIdx, hne]
          · have hne : i ≠ (eB r₂).1 := fun h ↦
              (Finset.mem_sdiff.mp (eB r₂).2).2 (h ▸ hi)
            simp [join_adj_inl_inr, partIdx, hne, adj_comm]
          · simp [join_adj_inr, partIdx, Subtype.ext_iff]
        change ((completeMultipartiteGraph V').join (⊤ : SimpleGraph S)).Adj
            (toFun p) (toFun q) ↔ (completeMultipartiteGraph V).Adj p q
        rw [hjoin, hpart p, hpart q]
        rfl }
  rw [iso.minTropicalDotProductDim_eq, join_top_min_tropical_dim]
  exact complete_k_partite_min_tropical_eq_of_nontrivial V'

end SectionSevenFirstHalf

end Papers.arxiv_2402_14953
