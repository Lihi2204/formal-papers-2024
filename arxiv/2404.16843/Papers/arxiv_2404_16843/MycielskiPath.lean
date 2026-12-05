module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul M. Falcon, K. Abirami, N. Mohanapriya,
   Dafik, "Enhancing Data Security through Rainbow Antimagic Graph Coloring for Secret-Share
   Distribution and Reconstruction", arXiv:2404.16843, https://arxiv.org/abs/2404.16843.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Mycielskian
public import Papers.arxiv_2404_16843.Defs

/-!
# Rainbow Antimagic Connection Number of the Mycielski Graph of a Path Graph

Formalizes the analysis of Theorem 3.3 (`main.tex:328–367`) for the Mycielskian $\mu(P_p)$
(`(pathGraph p).mycielskian` from `PaperLib.Combinatorics.SimpleGraph.Mycielskian`):

1. **Constructive upper bound (proved in full, `main.tex:341–362`)**:
   `mycielskiLabeling` ($\varsigma_4$) is a rainbow antimagic labeling using exactly `2 * p`
   colors for all `p ≥ 2`, establishing `rac(μ(P_p)) ≤ 2 * p`.
2. **Exact counterexamples and refutation of Theorem 3.3 (`main.tex:328–340`)**:
   - At `p = 2` (`μ(P_2) ≃ C_5`), an explicit 3-color labeling and odd-cycle proper-edge-coloring
     lower bound establish `rac(μ(P_2)) = 3 < 4`, refuting `μ_{rac}(P_2) = 4` and the claimed
     lower bound `|E(P_2)| + Δ(μ(P_2)) + 1 = 4` (using `degree_mycielskian_pathGraph_two_inl_zero`,
     alongside the apex degree lemma `degree_mycielskian_pathGraph_apex`).
   - At `p = 3`, an explicit 4-color labeling matching `Δ(μ(P_3)) = 4` establishes
     `rac(μ(P_3)) = 4 < 6`, refuting `μ_{rac}(P_3) = 6` and the claimed lower bound
     `|E(P_3)| + Δ(μ(P_3)) + 1 = 7`.
-/

public section

namespace Papers.arxiv_2404_16843

open SimpleGraph

/-! ### 1. Embedding, Vertex Count, and Degrees -/

section StructureHelpers

/-- Canonical embedding of `pathGraph p` into original vertices `Sum.inl` of
`(pathGraph p).mycielskian`. -/
def mycielskiInlHom (p : ℕ) : pathGraph p →g (pathGraph p).mycielskian where
  toFun := Sum.inl
  map_rel' h := mycielskian_adj_inl_inl.mpr h

/-- Evaluation of `mycielskiInlHom`. -/
@[simp]
theorem mycielskiInlHom_apply (p : ℕ) (v : Fin p) : mycielskiInlHom p v = .inl v := by
  rfl

/-- The vertex set of `μ(P_p)` has cardinality `2 * p + 1` (`main.tex:336`). -/
theorem card_mycielskian_pathGraph (p : ℕ) :
    Fintype.card (Fin p ⊕ Fin p ⊕ Unit) = 2 * p + 1 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- Degree of the apex vertex in `(pathGraph p).mycielskian` equals `p`. -/
theorem degree_mycielskian_pathGraph_apex (p : ℕ) :
    (pathGraph p).mycielskian.degree (.inr (.inr ())) = p := by
  rw [degree_mycielskian_inr_inr, Fintype.card_fin]

/-- Degree of vertex `.inl 0` in `(pathGraph 2).mycielskian` equals `2`. -/
theorem degree_mycielskian_pathGraph_two_inl_zero :
    (pathGraph 2).mycielskian.degree (.inl 0) = 2 := by
  decide

/-- Degree of interior vertex `.inl 1` in `(pathGraph p).mycielskian` equals `4` for `p ≥ 3`. -/
theorem degree_mycielskian_pathGraph_inl_one {p : ℕ} (hp : 3 ≤ p) :
    (pathGraph p).mycielskian.degree (.inl ⟨1, by omega⟩) = 4 := by
  rw [degree_mycielskian_inl]
  have hnb : (pathGraph p).neighborFinset ⟨1, by omega⟩ =
      {⟨0, by omega⟩, ⟨2, by omega⟩} := by
    ext v
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_pair (by simp [Fin.ext_iff])]

end StructureHelpers

/-! ### 2. Paper's Explicit Labeling `ς₄` and Upper Bound (`main.tex:341–362`) -/

section UpperBound

/-- Paper's explicit antimagic labeling `ς₄ : V(μ(P_p)) → {1, ..., 2p + 1}` (`main.tex:343–345`),
assigning `2p - t + 1` to original vertex `.inl t` (`x_{t+1}`), `t + 1` to shadow vertex
`.inr (.inl t)` (`y_{t+1}`), and `p + 1` to apex vertex `.inr (.inr ())` (`a`). -/
def mycielskiLabeling (p : ℕ) : Fin p ⊕ Fin p ⊕ Unit → ℕ
  | .inl t => 2 * p - t.val + 1
  | .inr (.inl t) => t.val + 1
  | .inr (.inr ()) => p + 1

/-- Value of `mycielskiLabeling` on an original vertex `x_{t+1}`. -/
@[simp]
theorem mycielskiLabeling_inl (p : ℕ) (t : Fin p) :
    mycielskiLabeling p (.inl t) = 2 * p - t.val + 1 := by
  rfl

/-- Value of `mycielskiLabeling` on a shadow vertex `y_{t+1}`. -/
@[simp]
theorem mycielskiLabeling_inr_inl (p : ℕ) (t : Fin p) :
    mycielskiLabeling p (.inr (.inl t)) = t.val + 1 := by
  rfl

/-- Value of `mycielskiLabeling` on the apex vertex `a`. -/
@[simp]
theorem mycielskiLabeling_inr_inr (p : ℕ) :
    mycielskiLabeling p (.inr (.inr ())) = p + 1 := by
  rfl

/-- `mycielskiLabeling p` is a bijective vertex labeling onto `{1, ..., 2p + 1}`. -/
theorem isBijectiveVertexLabeling_mycielskiLabeling (p : ℕ) :
    IsBijectiveVertexLabeling (mycielskiLabeling p) := by
  refine isBijectiveVertexLabeling_of_mapsTo_of_injective ?_ ?_
  · rintro (t | t | ⟨⟩) <;>
      simp only [mycielskiLabeling, Nat.card_eq_fintype_card, card_mycielskian_pathGraph] <;>
      omega
  · rintro (t₁ | t₁ | ⟨⟩) (t₂ | t₂ | ⟨⟩) h <;> simp only [mycielskiLabeling] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · omega
    · exact congrArg (fun x ↦ Sum.inr (Sum.inl x)) (Fin.ext (by omega))
    · omega
    · omega
    · omega
    · rfl

/-- Edge weight `W¹_{ς₄}(x_t x_{t+1}) = 4p - 2t + 1` (1-indexed `4p - 2t' + 3`, `main.tex:349`). -/
theorem mycielskiLabeling_weight_inl_inl {p : ℕ} (t : ℕ) (ht : t + 1 < p) :
    mycielskiLabeling p (.inl ⟨t, by omega⟩) + mycielskiLabeling p (.inl ⟨t + 1, ht⟩) =
      4 * p - 2 * t + 1 := by
  simp only [mycielskiLabeling]
  omega

/-- Edge weight `W²_{ς₄}(x_t y_{t+1}) = 2p + 3` (`main.tex:350`). -/
theorem mycielskiLabeling_weight_inl_inr_inl {p : ℕ} (t : ℕ) (ht : t + 1 < p) :
    mycielskiLabeling p (.inl ⟨t, by omega⟩) + mycielskiLabeling p (.inr (.inl ⟨t + 1, ht⟩)) =
      2 * p + 3 := by
  simp only [mycielskiLabeling]
  omega

/-- Edge weight `W³_{ς₄}(y_t x_{t+1}) = 2p + 1` (`main.tex:351`). -/
theorem mycielskiLabeling_weight_inr_inl_inl {p : ℕ} (t : ℕ) (ht : t + 1 < p) :
    mycielskiLabeling p (.inr (.inl ⟨t, by omega⟩)) + mycielskiLabeling p (.inl ⟨t + 1, ht⟩) =
      2 * p + 1 := by
  simp only [mycielskiLabeling]
  omega

/-- Edge weight `W⁴_{ς₄}(a y_t) = p + t + 2` (1-indexed `p + t' + 1`, `main.tex:352`). -/
theorem mycielskiLabeling_weight_apex_shadow {p : ℕ} (t : Fin p) :
    mycielskiLabeling p (.inr (.inr ())) + mycielskiLabeling p (.inr (.inl t)) =
      p + t.val + 2 := by
  simp only [mycielskiLabeling]
  omega

private theorem mycielskiLabeling_isRainbow_inl {p : ℕ} {i j : Fin p} (hij : i.val ≤ j.val) :
    IsRainbowWalk (mycielskiLabeling p) ((pathGraphWalk hij).map (mycielskiInlHom p)) := by
  refine isRainbowWalk_map_pathGraphWalk (mycielskiInlHom p) (mycielskiLabeling p) hij ?_
  intro k₁ k₂ hk₁ hk₂ _ _ _ _ heq
  simp only [mycielskiInlHom_apply] at heq
  rw [mycielskiLabeling_weight_inl_inl k₁ hk₁, mycielskiLabeling_weight_inl_inl k₂ hk₂] at heq
  omega

private theorem mycielskiLabeling_exists_inl_shadow {p : ℕ} (hp : 2 ≤ p) (i j : Fin p) :
    ∃ w : (pathGraph p).mycielskian.Walk (.inl i) (.inr (.inl j)),
      IsRainbowWalk (mycielskiLabeling p) w := by
  have hbij := isBijectiveVertexLabeling_mycielskiLabeling p
  by_cases hi : i.val + 1 < p
  · let i1 : Fin p := ⟨i.val + 1, hi⟩
    by_cases hji1 : j = i1
    · subst hji1
      have h1 : (pathGraph p).mycielskian.Adj (.inl i) (.inr (.inl i1)) :=
        mycielskian_adj_inl_inr_inl.mpr (pathGraph_adj.mpr (Or.inl rfl))
      exact ⟨Walk.cons h1 Walk.nil, isRainbowWalk_cons_nil h1 _⟩
    · have h1 : (pathGraph p).mycielskian.Adj (.inl i) (.inr (.inl i1)) :=
        mycielskian_adj_inl_inr_inl.mpr (pathGraph_adj.mpr (Or.inl rfl))
      have h2 : (pathGraph p).mycielskian.Adj (.inr (.inl i1)) (.inr (.inr ())) :=
        mycielskian_adj_inr_inl_inr_inr.mpr trivial
      have h3 : (pathGraph p).mycielskian.Adj (.inr (.inr ())) (.inr (.inl j)) :=
        mycielskian_adj_inr_inr_inr_inl.mpr trivial
      refine ⟨Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)), ?_⟩
      rw [isRainbowWalk_iff]
      simp only [Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil, edgeWeight_mk,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
        mycielskiLabeling, i1]
      have hne : j.val ≠ i.val + 1 := fun h ↦ hji1 (Fin.ext h)
      refine ⟨?_, ?_, not_false⟩ <;> omega
  · have hi_last : i.val = p - 1 := by omega
    let i0 : Fin p := ⟨p - 2, by omega⟩
    by_cases hji0 : j = i0
    · subst hji0
      have h1 : (pathGraph p).mycielskian.Adj (.inl i) (.inr (.inl i0)) :=
        mycielskian_adj_inl_inr_inl.mpr (pathGraph_adj.mpr (Or.inr (by simp [i0]; omega)))
      exact ⟨Walk.cons h1 Walk.nil, isRainbowWalk_cons_nil h1 _⟩
    · by_cases hji : j = i
      · subst hji
        have h1 : (pathGraph p).mycielskian.Adj (.inl j) (.inl i0) :=
          mycielskian_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inr (by simp [i0]; omega)))
        have h2 : (pathGraph p).mycielskian.Adj (.inl i0) (.inr (.inl j)) :=
          mycielskian_adj_inl_inr_inl.mpr (pathGraph_adj.mpr (Or.inl (by simp [i0]; omega)))
        exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
          isRainbowWalk_cons_cons_nil h1 h2 hbij.injective (by simp)⟩
      · have h1 : (pathGraph p).mycielskian.Adj (.inl i) (.inr (.inl i0)) :=
          mycielskian_adj_inl_inr_inl.mpr (pathGraph_adj.mpr (Or.inr (by simp [i0]; omega)))
        have h2 : (pathGraph p).mycielskian.Adj (.inr (.inl i0)) (.inr (.inr ())) :=
          mycielskian_adj_inr_inl_inr_inr.mpr trivial
        have h3 : (pathGraph p).mycielskian.Adj (.inr (.inr ())) (.inr (.inl j)) :=
          mycielskian_adj_inr_inr_inr_inl.mpr trivial
        refine ⟨Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)), ?_⟩
        rw [isRainbowWalk_iff]
        simp only [Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil, edgeWeight_mk,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
          mycielskiLabeling, i0]
        have hne1 : j.val ≠ p - 2 := fun h ↦ hji0 (Fin.ext h)
        have hne2 : j.val ≠ p - 1 := fun h ↦ hji (Fin.ext (by omega))
        refine ⟨?_, ?_, not_false⟩ <;> omega

private theorem mycielskiLabeling_exists_inl_apex {p : ℕ} (hp : 2 ≤ p) (i : Fin p) :
    ∃ w : (pathGraph p).mycielskian.Walk (.inl i) (.inr (.inr ())),
      IsRainbowWalk (mycielskiLabeling p) w := by
  have hbij := isBijectiveVertexLabeling_mycielskiLabeling p
  by_cases hi : i.val + 1 < p
  · let i1 : Fin p := ⟨i.val + 1, hi⟩
    have h1 : (pathGraph p).mycielskian.Adj (.inl i) (.inr (.inl i1)) :=
      mycielskian_adj_inl_inr_inl.mpr (pathGraph_adj.mpr (Or.inl rfl))
    have h2 : (pathGraph p).mycielskian.Adj (.inr (.inl i1)) (.inr (.inr ())) :=
      mycielskian_adj_inr_inl_inr_inr.mpr trivial
    exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
      isRainbowWalk_cons_cons_nil h1 h2 hbij.injective (by simp)⟩
  · let i0 : Fin p := ⟨i.val - 1, by omega⟩
    have h1 : (pathGraph p).mycielskian.Adj (.inl i) (.inr (.inl i0)) :=
      mycielskian_adj_inl_inr_inl.mpr (pathGraph_adj.mpr (Or.inr (by simp [i0]; omega)))
    have h2 : (pathGraph p).mycielskian.Adj (.inr (.inl i0)) (.inr (.inr ())) :=
      mycielskian_adj_inr_inl_inr_inr.mpr trivial
    exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
      isRainbowWalk_cons_cons_nil h1 h2 hbij.injective (by simp)⟩

/-- `mycielskiLabeling p` is a rainbow antimagic labeling of `(pathGraph p).mycielskian` for all
`p ≥ 2` (`main.tex:341–362`). -/
theorem isRainbowAntimagicLabeling_mycielskiLabeling {p : ℕ} (hp : 2 ≤ p) :
    IsRainbowAntimagicLabeling (pathGraph p).mycielskian (mycielskiLabeling p) := by
  rw [isRainbowAntimagicLabeling_iff_exists_walk]
  have hbij := isBijectiveVertexLabeling_mycielskiLabeling p
  refine ⟨hbij, fun u v ↦ ?_⟩
  rcases u with i | i | ⟨⟩ <;> rcases v with j | j | ⟨⟩
  · by_cases hij : i.val ≤ j.val
    · exact ⟨(pathGraphWalk hij).map (mycielskiInlHom p), mycielskiLabeling_isRainbow_inl hij⟩
    · exact ⟨((pathGraphWalk (by omega : j.val ≤ i.val)).map (mycielskiInlHom p)).reverse,
        (mycielskiLabeling_isRainbow_inl (by omega : j.val ≤ i.val)).reverse⟩
  · exact mycielskiLabeling_exists_inl_shadow hp i j
  · exact mycielskiLabeling_exists_inl_apex hp i
  · obtain ⟨w, hw⟩ := mycielskiLabeling_exists_inl_shadow hp j i
    exact ⟨w.reverse, hw.reverse⟩
  · by_cases hij : i = j
    · subst hij; exact ⟨Walk.nil, isRainbowWalk_nil _ _⟩
    · have h1 : (pathGraph p).mycielskian.Adj (.inr (.inl i)) (.inr (.inr ())) :=
        mycielskian_adj_inr_inl_inr_inr.mpr trivial
      have h2 : (pathGraph p).mycielskian.Adj (.inr (.inr ())) (.inr (.inl j)) :=
        mycielskian_adj_inr_inr_inr_inl.mpr trivial
      exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
        isRainbowWalk_cons_cons_nil h1 h2 hbij.injective (by simp [hij])⟩
  · have h1 : (pathGraph p).mycielskian.Adj (.inr (.inl i)) (.inr (.inr ())) :=
      mycielskian_adj_inr_inl_inr_inr.mpr trivial
    exact ⟨Walk.cons h1 Walk.nil, isRainbowWalk_cons_nil h1 _⟩
  · obtain ⟨w, hw⟩ := mycielskiLabeling_exists_inl_apex hp j
    exact ⟨w.reverse, hw.reverse⟩
  · have h1 : (pathGraph p).mycielskian.Adj (.inr (.inr ())) (.inr (.inl j)) :=
      mycielskian_adj_inr_inr_inr_inl.mpr trivial
    exact ⟨Walk.cons h1 Walk.nil, isRainbowWalk_cons_nil h1 _⟩
  · exact ⟨Walk.nil, isRainbowWalk_nil _ _⟩

/-- Exact color count of `mycielskiLabeling p`: `2 * p` distinct edge colors (`main.tex:355–362`).
-/
theorem ncard_edgeColorSet_mycielskiLabeling {p : ℕ} (hp : 2 ≤ p) :
    (edgeColorSet (pathGraph p).mycielskian (mycielskiLabeling p)).ncard = 2 * p := by
  let S₁ : Finset ℕ := (Finset.range (p - 1)).image (fun t ↦ 4 * p - 2 * t + 1)
  let S₂ : Finset ℕ := {2 * p + 3}
  let S₄ : Finset ℕ := (Finset.range p).image (fun t ↦ p + t + 2)
  have hset : edgeColorSet (pathGraph p).mycielskian (mycielskiLabeling p) =
      ((S₁ ∪ S₂ ∪ S₄ : Finset ℕ) : Set ℕ) := by
    ext c
    simp only [mem_edgeColorSet_iff, Finset.mem_coe, Finset.mem_union, S₁, S₂, S₄,
      Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨u, v, huv, rfl⟩
      rcases u with i | i | ⟨⟩ <;> rcases v with j | j | ⟨⟩
      · rw [mycielskian_adj_inl_inl, pathGraph_adj] at huv
        rcases huv with h | h
        · left; left
          refine ⟨i.val, by omega, ?_⟩
          have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hj, mycielskiLabeling_weight_inl_inl i.val (by omega)]
        · left; left
          refine ⟨j.val, by omega, ?_⟩
          have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hi, add_comm (mycielskiLabeling p _),
            mycielskiLabeling_weight_inl_inl j.val (by omega)]
      · rw [mycielskian_adj_inl_inr_inl, pathGraph_adj] at huv
        rcases huv with h | h
        · left; right
          have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hj, mycielskiLabeling_weight_inl_inr_inl i.val (by omega)]
        · right
          refine ⟨p - 1, by omega, ?_⟩
          have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hi, add_comm (mycielskiLabeling p _),
            mycielskiLabeling_weight_inr_inl_inl j.val (by omega)]
          omega
      · exact False.elim (mycielskian_adj_inl_inr_inr.mp huv)
      · rw [mycielskian_adj_inr_inl_inl, pathGraph_adj] at huv
        rcases huv with h | h
        · right
          refine ⟨p - 1, by omega, ?_⟩
          have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hj, mycielskiLabeling_weight_inr_inl_inl i.val (by omega)]
          omega
        · left; right
          have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
          rw [hi, add_comm (mycielskiLabeling p _),
            mycielskiLabeling_weight_inl_inr_inl j.val (by omega)]
      · exact False.elim (mycielskian_adj_inr_inl_inr_inl.mp huv)
      · right
        refine ⟨i.val, i.isLt, ?_⟩
        rw [add_comm (mycielskiLabeling p _), mycielskiLabeling_weight_apex_shadow i]
      · exact False.elim (mycielskian_adj_inr_inr_inl.mp huv)
      · right
        refine ⟨j.val, j.isLt, ?_⟩
        rw [mycielskiLabeling_weight_apex_shadow j]
      · exact False.elim (mycielskian_adj_inr_inr_inr_inr.mp huv)
    · rintro ((⟨t, ht, rfl⟩ | rfl) | ⟨t, ht, rfl⟩)
      · exact ⟨.inl ⟨t, by omega⟩, .inl ⟨t + 1, by omega⟩,
          mycielskian_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inl rfl)),
          mycielskiLabeling_weight_inl_inl t (by omega)⟩
      · exact ⟨.inl ⟨0, by omega⟩, .inr (.inl ⟨1, by omega⟩),
          mycielskian_adj_inl_inr_inl.mpr (pathGraph_adj.mpr (Or.inl rfl)),
          mycielskiLabeling_weight_inl_inr_inl 0 (by omega)⟩
      · exact ⟨.inr (.inr ()), .inr (.inl ⟨t, ht⟩),
          mycielskian_adj_inr_inr_inr_inl.mpr trivial,
          mycielskiLabeling_weight_apex_shadow ⟨t, ht⟩⟩
  rw [hset, Set.ncard_coe_finset]
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S₁, Finset.mem_image, Finset.mem_range] at hx1
    simp only [S₂, Finset.mem_singleton] at hx2
    obtain ⟨t, ht, rfl⟩ := hx1
    omega
  have hdisj12_4 : Disjoint (S₁ ∪ S₂) S₄ := by
    rw [Finset.disjoint_left]
    intro x hx12 hx4
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton] at hx12
    simp only [S₄, Finset.mem_image, Finset.mem_range] at hx4
    obtain ⟨t₄, ht₄, rfl⟩ := hx4
    rcases hx12 with ⟨t₁, ht₁, h⟩ | h <;> omega
  rw [Finset.card_union_of_disjoint hdisj12_4, Finset.card_union_of_disjoint hdisj12]
  have hcard1 : S₁.card = p - 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb h
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    dsimp only at h
    omega
  have hcard2 : S₂.card = 1 := Finset.card_singleton _
  have hcard4 : S₄.card = p := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  omega

/-- Proved upper bound of Theorem 3.3 (`main.tex:362`): for all `p ≥ 2`,
`rac(μ(P_p)) ≤ 2 * p`. -/
theorem rainbowAntimagicConnectionNumber_mycielskian_pathGraph_le {p : ℕ} (hp : 2 ≤ p) :
    rainbowAntimagicConnectionNumber (pathGraph p).mycielskian ≤ ((2 * p : ℕ) : ℕ∞) := by
  have hle := rainbowAntimagicConnectionNumber_le (isRainbowAntimagicLabeling_mycielskiLabeling hp)
  rwa [ncard_edgeColorSet_mycielskiLabeling hp] at hle

end UpperBound

/-! ### 3. Refutations of Theorem 3.3 at `p = 2` and `p = 3` (`main.tex:328–340`) -/

section Refutations

/-- Explicit 3-color counterexample labeling for Theorem 3.3 at `p = 2` (`μ(P_2) ≃ C_5`):
`x = [1, 3]`, `y = [4, 5]`, `a = 2` induces only the 3 colors `{4, 6, 7}`. -/
def mycielskiTwoCounterexample : Fin 2 ⊕ Fin 2 ⊕ Unit → ℕ
  | .inl 0 => 1
  | .inl 1 => 3
  | .inr (.inl 0) => 4
  | .inr (.inl 1) => 5
  | .inr (.inr ()) => 2

/-- `mycielskiTwoCounterexample` is a rainbow antimagic labeling of `(pathGraph 2).mycielskian`
(automatic from diameter `≤ 2`). -/
theorem isRainbowAntimagicLabeling_mycielskiTwoCounterexample :
    IsRainbowAntimagicLabeling (pathGraph 2).mycielskian mycielskiTwoCounterexample := by
  refine isRainbowAntimagicLabeling_of_diam_le_two ?_ ?_
  · refine isBijectiveVertexLabeling_of_mapsTo_of_injective ?_ ?_
    · have hcard : Nat.card (Fin 2 ⊕ Fin 2 ⊕ Unit) = 5 := by simp
      rw [hcard]
      decide
    · decide
  · decide

/-- Exact value at `p = 2`: `rac(μ(P_2)) = 3` (since `μ(P_2)` is a 5-cycle, requiring at least 3
edge colors under any proper edge coloring, and `mycielskiTwoCounterexample` achieves 3). -/
theorem rainbowAntimagicConnectionNumber_mycielskian_pathGraph_two :
    rainbowAntimagicConnectionNumber (pathGraph 2).mycielskian = 3 := by
  apply le_antisymm
  · have hle := rainbowAntimagicConnectionNumber_le
      isRainbowAntimagicLabeling_mycielskiTwoCounterexample
    have hcard :
        (edgeColorSet (pathGraph 2).mycielskian mycielskiTwoCounterexample).ncard ≤ 3 :=
      ncard_edgeColorSet_le_of_subset (S := {4, 6, 7}) (by decide)
    exact hle.trans (Nat.cast_le.mpr hcard)
  · rw [le_rainbowAntimagicConnectionNumber_iff]
    intro f hf
    change ((3 : ℕ) : ℕ∞) ≤ _
    rw [Nat.cast_le, ncard_edgeColorSet_eq_card_image]
    by_contra hlt
    push Not at hlt
    let v0 : Fin 2 ⊕ Fin 2 ⊕ Unit := .inr (.inr ())
    let v1 : Fin 2 ⊕ Fin 2 ⊕ Unit := .inr (.inl 0)
    let v2 : Fin 2 ⊕ Fin 2 ⊕ Unit := .inl 1
    let v3 : Fin 2 ⊕ Fin 2 ⊕ Unit := .inl 0
    let v4 : Fin 2 ⊕ Fin 2 ⊕ Unit := .inr (.inl 1)
    let C : Finset ℕ := (pathGraph 2).mycielskian.edgeFinset.image (edgeWeight f)
    have hm01 : f v0 + f v1 ∈ C :=
      Finset.mem_image.mpr ⟨s(v0, v1), mem_edgeFinset.mpr (by decide), edgeWeight_mk f v0 v1⟩
    have hm12 : f v1 + f v2 ∈ C :=
      Finset.mem_image.mpr ⟨s(v1, v2), mem_edgeFinset.mpr (by decide), edgeWeight_mk f v1 v2⟩
    have hm23 : f v2 + f v3 ∈ C :=
      Finset.mem_image.mpr ⟨s(v2, v3), mem_edgeFinset.mpr (by decide), edgeWeight_mk f v2 v3⟩
    have hm34 : f v3 + f v4 ∈ C :=
      Finset.mem_image.mpr ⟨s(v3, v4), mem_edgeFinset.mpr (by decide), edgeWeight_mk f v3 v4⟩
    have hm40 : f v4 + f v0 ∈ C :=
      Finset.mem_image.mpr ⟨s(v4, v0), mem_edgeFinset.mpr (by decide), edgeWeight_mk f v4 v0⟩
    have hinj := (isRainbowAntimagicLabeling_iff_exists_walk.mp hf).1.injective
    have hne01_12 : f v0 + f v1 ≠ f v1 + f v2 := fun h ↦ by
      have : v0 = v2 := hinj (by omega)
      simp [v0, v2] at this
    have hne12_23 : f v1 + f v2 ≠ f v2 + f v3 := fun h ↦ by
      have : v1 = v3 := hinj (by omega)
      simp [v1, v3] at this
    have hne23_34 : f v2 + f v3 ≠ f v3 + f v4 := fun h ↦ by
      have : v2 = v4 := hinj (by omega)
      simp [v2, v4] at this
    have hne34_40 : f v3 + f v4 ≠ f v4 + f v0 := fun h ↦ by
      have : v3 = v0 := hinj (by omega)
      simp [v3, v0] at this
    have hne40_01 : f v4 + f v0 ≠ f v0 + f v1 := fun h ↦ by
      have : v4 = v1 := hinj (by omega)
      simp [v4, v1] at this
    have hsub : ({f v0 + f v1, f v1 + f v2} : Finset ℕ) ⊆ C := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard_pair : ({f v0 + f v1, f v1 + f v2} : Finset ℕ).card = 2 :=
      Finset.card_pair hne01_12
    have hClt : C.card < 3 := hlt
    have hCeq : C = {f v0 + f v1, f v1 + f v2} :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have h23 : f v2 + f v3 = f v0 + f v1 := by
      have h' : f v2 + f v3 ∈ ({f v0 + f v1, f v1 + f v2} : Finset ℕ) := hCeq ▸ hm23
      simp only [Finset.mem_insert, Finset.mem_singleton] at h'
      exact h'.resolve_right hne12_23.symm
    have h34 : f v3 + f v4 = f v1 + f v2 := by
      have h' : f v3 + f v4 ∈ ({f v0 + f v1, f v1 + f v2} : Finset ℕ) := hCeq ▸ hm34
      simp only [Finset.mem_insert, Finset.mem_singleton] at h'
      exact h'.resolve_left (by rw [← h23]; exact hne23_34.symm)
    have h40 : f v4 + f v0 ∈ ({f v0 + f v1, f v1 + f v2} : Finset ℕ) := hCeq ▸ hm40
    simp only [Finset.mem_insert, Finset.mem_singleton] at h40
    rcases h40 with h | h
    · exact hne40_01 h
    · exact hne34_40 (h34.trans h.symm)

/-- Explicit 4-color counterexample labeling for Theorem 3.3 at `p = 3`:
`x = [1, 6, 2]`, `y = [3, 7, 5]`, `a = 4` induces only the 4 colors `{7, 8, 9, 11}`. -/
def mycielskiThreeCounterexample : Fin 3 ⊕ Fin 3 ⊕ Unit → ℕ
  | .inl 0 => 1
  | .inl 1 => 6
  | .inl 2 => 2
  | .inr (.inl 0) => 3
  | .inr (.inl 1) => 7
  | .inr (.inl 2) => 5
  | .inr (.inr ()) => 4

/-- `mycielskiThreeCounterexample` is a rainbow antimagic labeling of `(pathGraph 3).mycielskian`
(automatic from diameter `≤ 2`). -/
theorem isRainbowAntimagicLabeling_mycielskiThreeCounterexample :
    IsRainbowAntimagicLabeling (pathGraph 3).mycielskian mycielskiThreeCounterexample := by
  refine isRainbowAntimagicLabeling_of_diam_le_two ?_ ?_
  · refine isBijectiveVertexLabeling_of_mapsTo_of_injective ?_ ?_
    · have hcard : Nat.card (Fin 3 ⊕ Fin 3 ⊕ Unit) = 7 := by simp
      rw [hcard]
      decide
    · decide
  · decide

/-- Exact value at `p = 3`: `rac(μ(P_3)) = 4` (matching `Δ(μ(P_3)) = 4`, refuting `2 * 3 = 6`). -/
theorem rainbowAntimagicConnectionNumber_mycielskian_pathGraph_three :
    rainbowAntimagicConnectionNumber (pathGraph 3).mycielskian = 4 := by
  apply le_antisymm
  · have hle := rainbowAntimagicConnectionNumber_le
      isRainbowAntimagicLabeling_mycielskiThreeCounterexample
    have hcard :
        (edgeColorSet (pathGraph 3).mycielskian mycielskiThreeCounterexample).ncard ≤ 4 :=
      ncard_edgeColorSet_le_of_subset (S := {7, 8, 9, 11}) (by decide)
    exact hle.trans (Nat.cast_le.mpr hcard)
  · have hdeg := degree_le_rainbowAntimagicConnectionNumber
      (G := (pathGraph 3).mycielskian) (.inl ⟨1, by omega⟩)
    rwa [degree_mycielskian_pathGraph_inl_one (by omega)] at hdeg

/-- **Refutation of Theorem 3.3 (`main.tex:328–333`)**:
the claimed equality `μ_{rac}(P_p) = 2p` for all `p ≥ 2` fails already at `p = 2`
(`rac(μ(P_2)) = 3 ≠ 4`) and at `p = 3` (`rac(μ(P_3)) = 4 ≠ 6`). -/
theorem not_theorem_mycielski_path :
    ¬ ∀ p : ℕ, 2 ≤ p →
      rainbowAntimagicConnectionNumber (pathGraph p).mycielskian = ((2 * p : ℕ) : ℕ∞) := by
  intro h
  have h2 := h 2 (by decide)
  rw [rainbowAntimagicConnectionNumber_mycielskian_pathGraph_two] at h2
  exact absurd (Nat.cast_injective h2) (by decide)

/-- **Refutation of the claimed lower bound (`main.tex:339`)**:
`μ_{rac}(P_p) ≥ |E(P_p)| + Δ(μ(P_p)) + 1` fails at `p = 2` (`1 + 2 + 1 = 4 > 3`) and at `p = 3`
(`2 + 4 + 1 = 7 > 4`). -/
theorem not_lower_bound_mycielski_path :
    ¬ (((pathGraph 2).edgeFinset.card +
        (pathGraph 2).mycielskian.degree (.inl 0) + 1 : ℕ) : ℕ∞) ≤
      rainbowAntimagicConnectionNumber (pathGraph 2).mycielskian := by
  rw [card_edgeFinset_pathGraph, degree_mycielskian_pathGraph_two_inl_zero,
    rainbowAntimagicConnectionNumber_mycielskian_pathGraph_two]
  intro hle
  exact absurd (Nat.cast_le.mp hle) (by decide)

/-- Unconditional standing-hypothesis non-vacuity for Theorem 3.3: the standing hypothesis `2 ≤ p`
is inhabited by non-degenerate Mycielski graphs (`p = 3`) admitting genuine rainbow antimagic
labelings. -/
theorem standing_hypotheses_nonvacuity_mycielski_path :
    ∃ p : ℕ, 2 ≤ p ∧
      ∃ f : Fin p ⊕ Fin p ⊕ Unit → ℕ,
        IsRainbowAntimagicLabeling (pathGraph p).mycielskian f :=
  ⟨3, by decide, mycielskiLabeling 3, isRainbowAntimagicLabeling_mycielskiLabeling (by decide)⟩

end Refutations

end Papers.arxiv_2404_16843
