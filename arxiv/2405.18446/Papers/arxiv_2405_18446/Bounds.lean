module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Fedor Kuyanov, "Two lower bounds for maximum matching", arXiv:2405.18446,
   https://arxiv.org/abs/2405.18446. Original paper copyright (c) 2024 the author, licensed under
   Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Papers.arxiv_2405_18446.Basic

import PaperLib.Combinatorics.EdgeColoring.Vizing

/-!
# Maximum Matching Lower Bounds, Sharpness, and Vizing Comparison

Formalization of the main lower bounds Theorem 1 and Theorem 2, the trivial lower-bound
comparison, the sharpness family of `r` disjoint
triangles, and the deduction via Vizing's theorem from Fedor Kuyanov, *Two lower bounds for
maximum matching*, `arXiv:2405.18446` (`main.tex`).

## Main declarations

* `Papers.arxiv_2405_18446.estimate1_mul`,
  `Papers.arxiv_2405_18446.estimate1`,
  `Papers.arxiv_2405_18446.estimate1_ge_trivial`: the bound `ν(G) ≥ |E(G)| / |V|`
  (`Theorem 1`), together with its cleared-denominator integer form and
  strengthening over `|E(G)| / (2 * |V|)`.
* `Papers.arxiv_2405_18446.estimate2_mul`,
  `Papers.arxiv_2405_18446.estimate2`,
  `Papers.arxiv_2405_18446.estimate2_of_edgeFinset_nonempty`,
  `Papers.arxiv_2405_18446.estimate2_ge_trivial`: the bound `ν(G) ≥ (2 / 3) * |E(G)| / Δ(G)`
  (`Theorem 2`), together with its cleared-denominator integer form and
  strengthening over `|E(G)| / (2 * Δ(G))`.
* `Papers.arxiv_2405_18446.disjointTriangles`,
  `Papers.arxiv_2405_18446.disjointTriangles_maxDegree`,
  `Papers.arxiv_2405_18446.card_edgeFinset_disjointTriangles`,
  `Papers.arxiv_2405_18446.maxMatchingSize_disjointTriangles`,
  `Papers.arxiv_2405_18446.estimate2_eq_disjointTriangles`,
  `Papers.arxiv_2405_18446.estimate2_constant_sharp`: the family of `r` disjoint triangles
  attaining equality in `Theorem 2` and witnessing sharpness of `2 / 3`.
* `Papers.arxiv_2405_18446.disjointTriangles_two_witness`: joint non-vacuity witness on `r = 2`
  disjoint triangles satisfying the degree lemma, edge-counting identity, and both lower bounds.
* `Papers.arxiv_2405_18446.card_edgeFinset_le_maxDegree_add_one_mul_maxMatchingSize`,
  `Papers.arxiv_2405_18446.estimate1_mul_of_vizing`,
  `Papers.arxiv_2405_18446.estimate2_mul_of_vizing`: deduction of both bounds from Vizing's
  edge-coloring theorem (`SimpleGraph.colorable_lineGraph_maxDegree_add_one`).

## Source correspondence

* `main.tex`:
  - Trivial bounds comparison and disjoint-triangles sharpness family (`line 48`):
    `estimate1_ge_trivial`, `estimate2_ge_trivial`, `disjointTriangles`,
    `estimate2_eq_disjointTriangles`, `estimate2_constant_sharp`.
  - Vizing's theorem remark (`line 39`):
    `card_edgeFinset_le_maxDegree_add_one_mul_maxMatchingSize`, `estimate1_mul_of_vizing`,
    `estimate2_mul_of_vizing`.
  - Theorem 1 (`\label{estimate1}`, `lines 84-99`): `estimate1_mul`, `estimate1`.
  - Theorem 2 (`\label{estimate2}`, `lines 101-122`): `estimate2_mul`, `estimate2`,
    `estimate2_of_edgeFinset_nonempty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_18446

open SimpleGraph Finset

/-! ### First Lower Bound: `ν(G) ≥ |E(G)| / |V|` -/

section TheoremOne

variable {V : Type*} [Fintype V]

/-- Cleared-denominator natural-number lower bound on maximum matching size in terms of edge and
vertex counts: `|E(G)| ≤ ν(G) * |V|`. Holds for every finite simple graph, including empty and
edgeless graphs. -/
theorem estimate1_mul (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ G.maxMatchingSize * Fintype.card V := by
  classical
  by_cases hcase : Fintype.card V ≤ 2 * G.maxMatchingSize + 1
  · have hchoose : G.edgeFinset.card ≤ (Fintype.card V).choose 2 :=
      G.card_edgeFinset_le_card_choose_two
    rw [Nat.choose_two_right] at hchoose
    have hdiv : Fintype.card V * (Fintype.card V - 1) / 2 * 2 ≤
        Fintype.card V * (Fintype.card V - 1) :=
      Nat.div_mul_le_self _ 2
    have hmul : 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by omega
    have hprod : Fintype.card V * (Fintype.card V - 1) ≤
        Fintype.card V * (2 * G.maxMatchingSize) :=
      Nat.mul_le_mul_left (Fintype.card V) (by omega)
    have hfin : 2 * G.edgeFinset.card ≤ 2 * (G.maxMatchingSize * Fintype.card V) := by
      calc 2 * G.edgeFinset.card
          ≤ Fintype.card V * (Fintype.card V - 1) := hmul
        _ ≤ Fintype.card V * (2 * G.maxMatchingSize) := hprod
        _ = 2 * (G.maxMatchingSize * Fintype.card V) := by ring
    omega
  · have hge2 : 2 * G.maxMatchingSize + 2 ≤ Fintype.card V := by omega
    obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    have hedge := edge_lemma_nat G hM hcard
    have hterm : ∀ e ∈ M,
        sym2PairSum (matchingInDegree G M) e + 2 * sym2PairSum (matchingOutDegree G M) e ≤
          2 * Fintype.card V := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      have h2u := degree_lemma_two G hM hcard u
      have h2v := degree_lemma_two G hM hcard v
      have h3u := degree_lemma_three G hM hcard u
      have h3v := degree_lemma_three G hM hcard v
      have h4 := degree_lemma_four G hM hcard he
      simp only [sym2PairSum_mk]
      rcases h4 with ⟨hu1, hv1⟩ | hu0 | hv0 <;> omega
    have hsum : 2 * G.edgeFinset.card ≤ ∑ _e ∈ M, (2 * Fintype.card V) :=
      hedge ▸ Finset.sum_le_sum hterm
    rw [Finset.sum_const, smul_eq_mul, hcard] at hsum
    have h2 : 2 * G.edgeFinset.card ≤ 2 * (G.maxMatchingSize * Fintype.card V) := by
      calc 2 * G.edgeFinset.card ≤ G.maxMatchingSize * (2 * Fintype.card V) := hsum
        _ = 2 * (G.maxMatchingSize * Fintype.card V) := by ring
    omega

/-- For any nonempty finite simple graph `G`, the maximum matching size is at least `|E(G)| / |V|`.
The `[Nonempty V]` hypothesis avoids totalized division by zero when `|V| = 0`. -/
theorem estimate1 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤ (G.maxMatchingSize : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hpos]
  exact_mod_cast estimate1_mul G

/-- Strengthening of the trivial bound `|E(G)| / (2 * |V|)`: for every nonempty finite simple graph
`G`, `|E(G)| / (2 * |V|) ≤ |E(G)| / |V| ≤ ν(G)`. -/
theorem estimate1_ge_trivial [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.edgeFinset.card : ℝ) / (2 * (Fintype.card V : ℝ)) ≤
        (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ∧
      (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤ (G.maxMatchingSize : ℝ) := by
  refine ⟨?_, estimate1 G⟩
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnum : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_left hnum hpos (by linarith)

end TheoremOne

/-! ### Second Lower Bound: `ν(G) ≥ (2 / 3) * |E(G)| / Δ(G)` -/

section TheoremTwo

variable {V : Type*} [Fintype V]

private lemma card_edgeFinset_le_maxMatchingSize_of_maxDegree_le_one
    (G : SimpleGraph V) [DecidableRel G.Adj] (hd : G.maxDegree ≤ 1) :
    G.edgeFinset.card ≤ G.maxMatchingSize := by
  classical
  have hM : G.IsMatchingSet (G.edgeFinset : Set (Sym2 V)) := by
    refine ⟨fun e he ↦ G.mem_edgeFinset.mp he, ?_⟩
    intro e₁ he₁ e₂ he₂ hne
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    rcases Sym2.mem_iff_exists.mp hw₁ with ⟨v₁, rfl⟩
    rcases Sym2.mem_iff_exists.mp hw₂ with ⟨v₂, rfl⟩
    have hadj₁ : G.Adj w v₁ := G.mem_edgeFinset.mp (Finset.mem_coe.mp he₁)
    have hadj₂ : G.Adj w v₂ := G.mem_edgeFinset.mp (Finset.mem_coe.mp he₂)
    have hv_ne : v₁ ≠ v₂ := fun h ↦ by
      apply hne
      rw [h]
    have hsub : ({v₁, v₂} : Finset V) ⊆ G.neighborFinset w := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (G.mem_neighborFinset w z).mpr hadj₁
      · exact (G.mem_neighborFinset w z).mpr hadj₂
    have hcard2 : 2 ≤ (G.neighborFinset w).card := by
      calc 2 = ({v₁, v₂} : Finset V).card := (Finset.card_pair hv_ne).symm
        _ ≤ (G.neighborFinset w).card := Finset.card_le_card hsub
    have hdeg : G.degree w ≤ 1 := (G.degree_le_maxDegree w).trans hd
    rw [G.card_neighborFinset_eq_degree] at hcard2
    omega
  exact hM.card_le_maxMatchingSize

/-- Cleared-denominator natural-number lower bound on maximum matching size in terms of edge count
and maximum degree: `2 * |E(G)| ≤ 3 * ν(G) * Δ(G)`. Holds for every finite simple graph, including
graphs with `Δ(G) = 0` or `Δ(G) = 1`. -/
theorem estimate2_mul (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card ≤ 3 * G.maxMatchingSize * G.maxDegree := by
  classical
  rcases Nat.lt_trichotomy G.maxDegree 1 with h0 | h1 | hge2
  · have hdeg0 : G.maxDegree = 0 := by omega
    have hempty : G.edgeFinset = ∅ :=
      G.edgeFinset_eq_empty.mpr (G.maxDegree_eq_zero_iff.mp hdeg0)
    rw [hempty, Finset.card_empty]
    simp
  · have hm : G.edgeFinset.card ≤ G.maxMatchingSize :=
      card_edgeFinset_le_maxMatchingSize_of_maxDegree_le_one G (by omega)
    rw [h1]
    omega
  · obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    have hedge := edge_lemma_nat G hM hcard
    have hterm : ∀ e ∈ M,
        sym2PairSum (matchingInDegree G M) e + 2 * sym2PairSum (matchingOutDegree G M) e ≤
          3 * G.maxDegree := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      have h1u := degree_lemma_one G M u
      have h1v := degree_lemma_one G M v
      have h4 := degree_lemma_four G hM hcard he
      simp only [sym2PairSum_mk]
      rcases h4 with ⟨hu1, hv1⟩ | hu0 | hv0 <;> omega
    have hsum : 2 * G.edgeFinset.card ≤ ∑ _e ∈ M, (3 * G.maxDegree) :=
      hedge ▸ Finset.sum_le_sum hterm
    rw [Finset.sum_const, smul_eq_mul, hcard] at hsum
    calc 2 * G.edgeFinset.card
        ≤ G.maxMatchingSize * (3 * G.maxDegree) := hsum
      _ = 3 * G.maxMatchingSize * G.maxDegree := by ring

/-- For any finite simple graph `G` with positive maximum degree `0 < Δ(G)`, the maximum matching
size satisfies `ν(G) ≥ (2 / 3) * |E(G)| / Δ(G)`. The positivity hypothesis `0 < G.maxDegree` guards
against totalized division by zero on edgeless graphs. -/
theorem estimate2 (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 0 < G.maxDegree) :
    (2 / 3 : ℝ) * (G.edgeFinset.card : ℝ) / (G.maxDegree : ℝ) ≤ (G.maxMatchingSize : ℝ) := by
  have hpos : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr hd
  have hmul : (2 * G.edgeFinset.card : ℝ) ≤ (3 * G.maxMatchingSize * G.maxDegree : ℝ) := by
    exact_mod_cast estimate2_mul G
  rw [div_le_iff₀ hpos]
  linarith

/-- Corollary of `estimate2` for any finite simple graph `G` having at least one edge. -/
theorem estimate2_of_edgeFinset_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : G.edgeFinset.Nonempty) :
    (2 / 3 : ℝ) * (G.edgeFinset.card : ℝ) / (G.maxDegree : ℝ) ≤ (G.maxMatchingSize : ℝ) := by
  have hne : G ≠ ⊥ := G.edgeFinset_nonempty.mp he
  have hdeg_ne : G.maxDegree ≠ 0 := fun h0 ↦ hne (G.maxDegree_eq_zero_iff.mp h0)
  exact estimate2 G (Nat.pos_of_ne_zero hdeg_ne)

/-- Strengthening of the trivial bound `|E(G)| / (2 * Δ(G))`: for every finite simple graph `G`
with `0 < Δ(G)`, `|E(G)| / (2 * Δ(G)) ≤ (2 / 3) * |E(G)| / Δ(G) ≤ ν(G)`. -/
theorem estimate2_ge_trivial (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 0 < G.maxDegree) :
    (G.edgeFinset.card : ℝ) / (2 * (G.maxDegree : ℝ)) ≤
        (2 / 3 : ℝ) * (G.edgeFinset.card : ℝ) / (G.maxDegree : ℝ) ∧
      (2 / 3 : ℝ) * (G.edgeFinset.card : ℝ) / (G.maxDegree : ℝ) ≤ (G.maxMatchingSize : ℝ) := by
  refine ⟨?_, estimate2 G hd⟩
  have hpos : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr hd
  have hnum : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
  rw [div_le_div_iff₀ (by positivity) hpos]
  nlinarith

end TheoremTwo

/-! ### Sharpness Family of Disjoint Triangles and Joint Non-Vacuity -/

section SharpnessAndWitnesses

/-- The graph consisting of `r` vertex-disjoint triangles on `Fin r × Fin 3`. -/
def disjointTriangles (r : ℕ) : SimpleGraph (Fin r × Fin 3) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Decidable adjacency instance for `disjointTriangles`. -/
instance instDecidableRelAdjDisjointTriangles (r : ℕ) :
    DecidableRel (disjointTriangles r).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x.1 = y.1 ∧ x.2 ≠ y.2))

/-- Adjacency characterization for `disjointTriangles`. -/
@[simp, grind =]
lemma disjointTriangles_adj (r : ℕ) (x y : Fin r × Fin 3) :
    (disjointTriangles r).Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 :=
  Iff.rfl

/-- Every vertex in `disjointTriangles r` has degree `2`. -/
theorem disjointTriangles_degree (r : ℕ) (x : Fin r × Fin 3) :
    (disjointTriangles r).degree x = 2 := by
  rw [← (disjointTriangles r).card_neighborFinset_eq_degree x]
  have hset : (disjointTriangles r).neighborFinset x =
      (Finset.univ.erase x.2).image (fun j : Fin 3 ↦ (x.1, j)) := by
    ext y
    simp only [mem_neighborFinset, disjointTriangles_adj, mem_image, mem_erase, mem_univ,
      and_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨y.2, h2.symm, Prod.ext h1 rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨rfl, hj.symm⟩
  rw [hset, Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.snd h),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- `disjointTriangles r` is `2`-regular. -/
theorem disjointTriangles_isRegularOfDegree (r : ℕ) :
    (disjointTriangles r).IsRegularOfDegree 2 :=
  fun x ↦ disjointTriangles_degree r x

/-- For `0 < r`, `disjointTriangles r` has maximum degree `2`. -/
theorem disjointTriangles_maxDegree (r : ℕ) (hr : 0 < r) :
    (disjointTriangles r).maxDegree = 2 := by
  have : Nonempty (Fin r × Fin 3) := ⟨(⟨0, hr⟩, 0)⟩
  exact (disjointTriangles_isRegularOfDegree r).maxDegree_eq

/-- `disjointTriangles r` has exactly `3 * r` edges. -/
theorem card_edgeFinset_disjointTriangles (r : ℕ) :
    (disjointTriangles r).edgeFinset.card = 3 * r := by
  have hsum := (disjointTriangles r).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin r × Fin 3, (disjointTriangles r).degree v = 2 * (3 * r) := by
    simp only [disjointTriangles_degree, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, smul_eq_mul]
    ring
  omega

/-- The maximum matching size of `disjointTriangles r` is `r`. -/
theorem maxMatchingSize_disjointTriangles (r : ℕ) :
    (disjointTriangles r).maxMatchingSize = r := by
  apply le_antisymm
  · rw [maxMatchingSize_le_iff]
    intro M hM
    let f : Sym2 (Fin r × Fin 3) → Fin r :=
      Sym2.lift ⟨fun x y ↦ min x.1 y.1, fun x y ↦ min_comm x.1 y.1⟩
    have hf_inj : Set.InjOn f (M : Set (Sym2 (Fin r × Fin 3))) := by
      intro e₁ he₁ e₂ he₂ hfeq
      by_contra hne
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      have hadj₁ : (disjointTriangles r).Adj a₁ b₁ :=
        (disjointTriangles r).mem_edgeSet.mp (hM.1 he₁)
      have hadj₂ : (disjointTriangles r).Adj a₂ b₂ :=
        (disjointTriangles r).mem_edgeSet.mp (hM.1 he₂)
      have hf1 : f s(a₁, b₁) = a₁.1 := by
        change min a₁.1 b₁.1 = a₁.1
        rw [hadj₁.1, min_self]
      have hf2 : f s(a₂, b₂) = a₂.1 := by
        change min a₂.1 b₂.1 = a₂.1
        rw [hadj₂.1, min_self]
      have hi : a₁.1 = a₂.1 := hf1.symm.trans (hfeq.trans hf2)
      have hdisj : Disjoint (s(a₁, b₁) : Set (Fin r × Fin 3)) (s(a₂, b₂) : Set (Fin r × Fin 3)) :=
        hM.2 he₁ he₂ hne
      have hsub1 : ({a₁.2, b₁.2} : Finset (Fin 3)) ∩ {a₂.2, b₂.2} = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_insert, Finset.mem_singleton] at hj
        have h1 : (a₁.1, j) ∈ (s(a₁, b₁) : Set (Fin r × Fin 3)) := by
          rcases hj.1 with rfl | rfl
          · exact Sym2.mem_mk_left a₁ b₁
          · rw [hadj₁.1]; exact Sym2.mem_mk_right a₁ b₁
        have h2 : (a₁.1, j) ∈ (s(a₂, b₂) : Set (Fin r × Fin 3)) := by
          rcases hj.2 with rfl | rfl
          · rw [hi]; exact Sym2.mem_mk_left a₂ b₂
          · rw [hi, hadj₂.1]; exact Sym2.mem_mk_right a₂ b₂
        exact Set.disjoint_left.mp hdisj h1 h2
      have hcard_union :
          (({a₁.2, b₁.2} : Finset (Fin 3)) ∪ {a₂.2, b₂.2}).card = 4 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hsub1),
          Finset.card_pair hadj₁.2, Finset.card_pair hadj₂.2]
      have hle3 : (({a₁.2, b₁.2} : Finset (Fin 3)) ∪ {a₂.2, b₂.2}).card ≤ 3 := by
        calc (({a₁.2, b₁.2} : Finset (Fin 3)) ∪ {a₂.2, b₂.2}).card
            ≤ Fintype.card (Fin 3) := Finset.card_le_univ _
          _ = 3 := Fintype.card_fin 3
      omega
    calc M.card = (M.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ Fintype.card (Fin r) := Finset.card_le_univ _
      _ = r := Fintype.card_fin r
  · let M : Finset (Sym2 (Fin r × Fin 3)) :=
      Finset.univ.image fun i : Fin r ↦ s((i, 0), (i, 1))
    have hinj : Function.Injective (fun i : Fin r ↦ s((i, (0 : Fin 3)), (i, (1 : Fin 3)))) := by
      intro i₁ i₂ h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg Prod.fst h1
      · exact absurd (congrArg Prod.snd h1) (by decide : (0 : Fin 3) ≠ 1)
    have hM : (disjointTriangles r).IsMatchingSet (M : Set (Sym2 (Fin r × Fin 3))) := by
      refine ⟨?_, ?_⟩
      · intro e he
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨i, -, rfl⟩
        exact ⟨rfl, (by decide : (0 : Fin 3) ≠ 1)⟩
      · intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨i₁, -, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨i₂, -, rfl⟩
        have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg (fun i ↦ s((i, 0), (i, 1))) h)
        rw [Set.disjoint_left]
        intro w hw₁ hw₂
        rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h | h
        · exact hi (congrArg Prod.fst h)
        · exact hi (congrArg Prod.fst h)
        · exact hi (congrArg Prod.fst h)
        · exact hi (congrArg Prod.fst h)
    have hcardM : M.card = r := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    calc r = M.card := hcardM.symm
      _ ≤ (disjointTriangles r).maxMatchingSize := hM.card_le_maxMatchingSize

/-- For every `r ≥ 1`, the graph of `r` disjoint triangles attains equality in the second bound:
`ν(G) = (2 / 3) * |E(G)| / Δ(G)`. -/
theorem estimate2_eq_disjointTriangles (r : ℕ) (hr : 0 < r) :
    ((disjointTriangles r).maxMatchingSize : ℝ) =
      (2 / 3 : ℝ) * ((disjointTriangles r).edgeFinset.card : ℝ) /
        ((disjointTriangles r).maxDegree : ℝ) := by
  rw [maxMatchingSize_disjointTriangles r, card_edgeFinset_disjointTriangles r,
    disjointTriangles_maxDegree r hr]
  push_cast
  ring

/-- Sharpness of the constant `2 / 3`: no strictly larger constant `c` satisfies
`c * |E(G)| / Δ(G) ≤ ν(G)` across the family of disjoint triangles. -/
theorem estimate2_constant_sharp (c : ℝ)
    (hc : ∀ r : ℕ, 0 < r →
      c * ((disjointTriangles r).edgeFinset.card : ℝ) / ((disjointTriangles r).maxDegree : ℝ) ≤
        ((disjointTriangles r).maxMatchingSize : ℝ)) :
    c ≤ 2 / 3 := by
  have h1 := hc 1 Nat.one_pos
  rw [card_edgeFinset_disjointTriangles 1, disjointTriangles_maxDegree 1 Nat.one_pos,
    maxMatchingSize_disjointTriangles 1] at h1
  norm_num at h1
  linarith

/-- Joint non-vacuity witness on `disjointTriangles 2` (`|V| = 6`, `|E| = 6`, `Δ = 2`, `ν = 2`):
demonstrates simultaneous satisfiability of a maximum matching `M` with `s((0, 0), (0, 1)) ∈ M`,
the degree dichotomy `d_out = 1` on both endpoints, the edge-counting identity, and exact equality
in the second lower bound together with strict improvement over the trivial bounds. -/
theorem disjointTriangles_two_witness :
    ∃ M : Finset (Sym2 (Fin 2 × Fin 3)),
      (disjointTriangles 2).IsMatchingSet (M : Set (Sym2 (Fin 2 × Fin 3))) ∧
        M.card = (disjointTriangles 2).maxMatchingSize ∧
        s(((0 : Fin 2), (0 : Fin 3)), ((0 : Fin 2), (1 : Fin 3))) ∈ M ∧
        matchingInDegree (disjointTriangles 2) M (0, 0) = 1 ∧
        matchingOutDegree (disjointTriangles 2) M (0, 0) = 1 ∧
        matchingOutDegree (disjointTriangles 2) M (0, 1) = 1 ∧
        ((disjointTriangles 2).edgeFinset.card : ℝ) =
          ∑ e ∈ M, matchingEdgeContribution (disjointTriangles 2) M e ∧
        (Fintype.card (Fin 2 × Fin 3) = 6 ∧
          (disjointTriangles 2).edgeFinset.card = 6 ∧
          (disjointTriangles 2).maxDegree = 2 ∧
          (disjointTriangles 2).maxMatchingSize = 2) := by
  let M : Finset (Sym2 (Fin 2 × Fin 3)) :=
    {s(((0 : Fin 2), (0 : Fin 3)), (0, 1)), s(((1 : Fin 2), (0 : Fin 3)), (1, 1))}
  have hM : (disjointTriangles 2).IsMatchingSet (M : Set (Sym2 (Fin 2 × Fin 3))) := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl <;> exact ⟨rfl, by decide⟩
    · intro e₁ he₁ e₂ he₂ hne
      simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact (hne rfl).elim
      · rw [Set.disjoint_left]
        intro w hw₁ hw₂
        rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h | h <;>
          exact absurd (congrArg Prod.fst h) (by decide)
      · rw [Set.disjoint_left]
        intro w hw₁ hw₂
        rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h | h <;>
          exact absurd (congrArg Prod.fst h) (by decide)
      · exact (hne rfl).elim
  have hne_pair : s(((0 : Fin 2), (0 : Fin 3)), (0, 1)) ≠
      s(((1 : Fin 2), (0 : Fin 3)), (1, 1)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      exact absurd (congrArg Prod.fst h1) (by decide)
  have hcard : M.card = (disjointTriangles 2).maxMatchingSize := by
    rw [maxMatchingSize_disjointTriangles 2]
    exact Finset.card_pair hne_pair
  have hcov_eq : edgeMatchingVerts M =
      {((0 : Fin 2), (0 : Fin 3)), (0, 1), (1, 0), (1, 1)} := by
    ext w
    simp [M, mem_edgeMatchingVerts_iff, Sym2.mem_iff, or_assoc]
  have hin00 : matchingInDegree (disjointTriangles 2) M (0, 0) = 1 := by
    rw [matchingInDegree_def, hcov_eq]
    have hfilt : (disjointTriangles 2).neighborFinset (0, 0) ∩
        {((0 : Fin 2), (0 : Fin 3)), (0, 1), (1, 0), (1, 1)} = {(0, 1)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
        disjointTriangles_adj]
      fin_cases i <;> fin_cases j <;> decide
    rw [hfilt, Finset.card_singleton]
  have hout00 : matchingOutDegree (disjointTriangles 2) M (0, 0) = 1 := by
    rw [matchingOutDegree_def, hcov_eq]
    have hfilt : (disjointTriangles 2).neighborFinset (0, 0) \
        {((0 : Fin 2), (0 : Fin 3)), (0, 1), (1, 0), (1, 1)} = {(0, 2)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
        disjointTriangles_adj]
      fin_cases i <;> fin_cases j <;> decide
    rw [hfilt, Finset.card_singleton]
  have hout01 : matchingOutDegree (disjointTriangles 2) M (0, 1) = 1 := by
    rw [matchingOutDegree_def, hcov_eq]
    have hfilt : (disjointTriangles 2).neighborFinset (0, 1) \
        {((0 : Fin 2), (0 : Fin 3)), (0, 1), (1, 0), (1, 1)} = {(0, 2)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
        disjointTriangles_adj]
      fin_cases i <;> fin_cases j <;> decide
    rw [hfilt, Finset.card_singleton]
  refine ⟨M, hM, hcard, Finset.mem_insert_self _ _, hin00, hout00, hout01,
    edge_lemma (disjointTriangles 2) hM hcard, ?_⟩
  refine ⟨by decide, card_edgeFinset_disjointTriangles 2,
    disjointTriangles_maxDegree 2 (by decide), maxMatchingSize_disjointTriangles 2⟩

end SharpnessAndWitnesses

/-! ### Comparison with Vizing's Edge-Coloring Theorem -/

section VizingComparison

variable {V : Type*} [Fintype V]

/-- By Vizing's theorem, partitioning `G.edgeFinset` into `Δ(G) + 1` color-class matchings yields
`|E(G)| ≤ (Δ(G) + 1) * ν(G)`. -/
theorem card_edgeFinset_le_maxDegree_add_one_mul_maxMatchingSize
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ (G.maxDegree + 1) * G.maxMatchingSize := by
  classical
  obtain ⟨c, hc⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp
    G.colorable_lineGraph_maxDegree_add_one
  have hfib : (Finset.univ : Finset G.edgeSet).card =
      ∑ k : Fin (G.maxDegree + 1),
        ((Finset.univ : Finset G.edgeSet).filter fun e ↦ c e = k).card := by
    convert Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G.edgeSet))
      (t := Finset.univ) (f := c) (fun _ _ ↦ Finset.mem_univ _)
  have hmatch : ∀ k : Fin (G.maxDegree + 1),
      ((Finset.univ : Finset G.edgeSet).filter fun e ↦ c e = k).card ≤ G.maxMatchingSize := by
    intro k
    let Mk : Finset (Sym2 V) :=
      ((Finset.univ : Finset G.edgeSet).filter fun e ↦ c e = k).image Subtype.val
    have hMk : G.IsMatchingSet (Mk : Set (Sym2 V)) := by
      refine ⟨?_, ?_⟩
      · intro e he
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨e', -, rfl⟩
        exact e'.2
      · intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨a₂, ha₂, rfl⟩
        have hc1 : c a₁ = k := (Finset.mem_filter.mp ha₁).2
        have hc2 : c a₂ = k := (Finset.mem_filter.mp ha₂).2
        have hane : a₁ ≠ a₂ := fun h ↦ hne (congrArg Subtype.val h)
        rw [Set.disjoint_left]
        intro w hw₁ hw₂
        have hadj : G.lineGraph.Adj a₁ a₂ :=
          lineGraph_adj_iff_exists.2 ⟨hane, w, hw₁, hw₂⟩
        exact hc hadj (hc1.trans hc2.symm)
    have hcard_eq : Mk.card =
        ((Finset.univ : Finset G.edgeSet).filter fun e ↦ c e = k).card :=
      Finset.card_image_of_injective _ Subtype.coe_injective
    exact hcard_eq ▸ hMk.card_le_maxMatchingSize
  calc G.edgeFinset.card
      = (Finset.univ : Finset G.edgeSet).card := G.edgeSet_univ_card.symm
    _ = ∑ k : Fin (G.maxDegree + 1),
          ((Finset.univ : Finset G.edgeSet).filter fun e ↦ c e = k).card := hfib
    _ ≤ ∑ _k : Fin (G.maxDegree + 1), G.maxMatchingSize := Finset.sum_le_sum fun k _ ↦ hmatch k
    _ = (G.maxDegree + 1) * G.maxMatchingSize := by simp

/-- Deduction of the cleared-denominator form of the first bound (`|E(G)| ≤ ν(G) * |V|`) from
Vizing's theorem for nonempty finite graphs. -/
theorem estimate1_mul_of_vizing [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card ≤ G.maxMatchingSize * Fintype.card V := by
  have hv := G.exists_maximal_degree_vertex
  obtain ⟨v, hv⟩ := hv
  have hlt : G.maxDegree < Fintype.card V := hv ▸ G.degree_lt_card_verts v
  have hviz := card_edgeFinset_le_maxDegree_add_one_mul_maxMatchingSize G
  have hmul : (G.maxDegree + 1) * G.maxMatchingSize ≤ Fintype.card V * G.maxMatchingSize :=
    Nat.mul_le_mul_right G.maxMatchingSize hlt
  linarith [hviz, hmul]

/-- Deduction of the cleared-denominator form of the second bound (`2 * |E(G)| ≤ 3 * ν(G) * Δ(G)`)
from Vizing's theorem for finite graphs with `2 ≤ Δ(G)`. -/
theorem estimate2_mul_of_vizing (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : 2 ≤ G.maxDegree) :
    2 * G.edgeFinset.card ≤ 3 * G.maxMatchingSize * G.maxDegree := by
  have hviz := card_edgeFinset_le_maxDegree_add_one_mul_maxMatchingSize G
  nlinarith

end VizingComparison

end Papers.arxiv_2405_18446
