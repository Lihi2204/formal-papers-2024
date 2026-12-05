module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Behtoei, Rozhin Zarifian, "Exact double
   domination in subdivision, Mycielskian and middle graphs", arXiv:2408.05783,
   https://arxiv.org/abs/2408.05783v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Behtoei and Rozhin Zarifian,
"Exact double domination in subdivision, Mycielskian and middle graphs",
arXiv:2408.05783 (v1), https://arxiv.org/abs/2408.05783v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2408_05783/README.md.
-/

public import Papers.arxiv_2408_05783.Subdivision

/-!
# Exact Double Domination in the Complement of the Subdivision Graph

Characterization of exact doubly dominating sets in the complement $\overline{S(G)}$ of the
1-subdivision graph of a finite nonempty simple graph $G$, together with concrete positive and
negative witnesses, corresponding to `main.tex`, lines 260–281, of Ali Behtoei
and Rozhin Zarifian, *Exact double domination in subdivision, Mycielskian and middle graphs*
(arXiv:2408.05783v1).

## Main declarations

- **Characterization of exact double domination in $\overline{S(G)}$**
  (`Papers.arxiv_2408_05783`):
  - `isExactDoubleDominatingSet_compl_subdivision_iff`,
    `exists_isExactDoubleDominatingSet_compl_subdivision_iff`.
- **Concrete witnesses**:
  - `isExactDoubleDominatingSet_compl_subdivision_edge`,
    `not_exists_isExactDoubleDominatingSet_compl_subdivision_pathGraph_two`.

## Source correspondence

- `\label{BarS(G)}` (`main.tex`, lines 260–281):
  `isExactDoubleDominatingSet_compl_subdivision_iff`,
  `exists_isExactDoubleDominatingSet_compl_subdivision_iff`.

## Formalization Notes

None. Following the paper's standing assumption (`main.tex`, line 76) that graphs are finite
nonempty simple graphs, `[Nonempty V]` excludes the degenerate empty vertex type on which `∅`
vacuously satisfies `∀ v, (closedNeighborSet v ∩ ∅).encard = 2`.
-/

@[expose] public section

namespace Papers.arxiv_2408_05783

open SimpleGraph

section ComplementSubdivision

variable {V : Type*}

/-- A subset `D` is an exact doubly dominating set of the complement $\overline{S(G)}$
(`(subdivision G)ᶜ`) if and only if `D` consists of two distinct original vertices that are
isolated in `G`. -/
theorem isExactDoubleDominatingSet_compl_subdivision_iff [Finite V] [Nonempty V]
    {G : SimpleGraph V} {D : Set (V ⊕ G.edgeSet)} :
    IsExactDoubleDominatingSet (subdivision G)ᶜ D ↔
      ∃ u v : V, u ≠ v ∧ G.IsIsolated u ∧ G.IsIsolated v ∧ D = {Sum.inl u, Sum.inl v} := by
  refine ⟨fun hD ↦ ?_, ?_⟩
  · have hle_inl : (D ∩ Set.range Sum.inl).ncard ≤ 2 :=
      hD.ncard_inter_le_two_of_isClique (isClique_range_inl_compl_subdivision G)
    have hD_ne : D.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      exact not_isExactDoubleDominatingSet_empty (subdivision G)ᶜ hD
    have hcases : (D ∩ Set.range Sum.inl).ncard = 0 ∨
        (D ∩ Set.range Sum.inl).ncard = 1 ∨ (D ∩ Set.range Sum.inl).ncard = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exfalso
      have hdisj : Disjoint D (Set.range Sum.inl) :=
        Set.disjoint_iff_inter_eq_empty.mpr
          ((Set.ncard_eq_zero (s := D ∩ Set.range Sum.inl)).mp h0)
      have hsub_inr : D ⊆ Set.range Sum.inr := by
        intro x hx; cases x with
        | inl v => exact absurd ⟨v, rfl⟩ (Set.disjoint_left.mp hdisj hx)
        | inr e => exact ⟨e, rfl⟩
      obtain ⟨x₁, hx₁D⟩ := hD_ne
      obtain ⟨x₂, ⟨hx₂D, hadj₁₂⟩, huniq₁⟩ := hD.existsUnique_adj_mem hx₁D
      have hD_eq : D = {x₁, x₂} := by
        refine Set.Subset.antisymm (fun z hzD ↦ ?_) (fun z hz ↦ hz.elim (· ▸ hx₁D) (· ▸ hx₂D))
        by_cases hzx₁ : z = x₁
        · exact Or.inl hzx₁
        · exact Or.inr (huniq₁ z ⟨hzD, isClique_range_inr_compl_subdivision G
            (hsub_inr hx₁D) (hsub_inr hzD) (Ne.symm hzx₁)⟩)
      obtain ⟨e₁, rfl⟩ := hsub_inr hx₁D
      rcases e₁ with ⟨⟨u, w⟩, huw⟩
      have hsub_u : (subdivision G)ᶜ.closedNeighborSet (Sum.inl u) ∩ D ⊆ {x₂} := by
        rw [hD_eq]
        rintro z ⟨hzN, rfl | rfl⟩
        · exfalso
          rw [mem_closedNeighborSet, compl_adj] at hzN
          rcases hzN with h | ⟨_, hnot⟩
          · cases h
          · exact hnot (Sym2.mem_mk_left u w)
        · exact Set.mem_singleton _
      have hle := (Set.ncard_le_ncard hsub_u).trans_eq (Set.ncard_singleton _)
      have hc := hD.ncard_closedNeighborSet_inter (Sum.inl u)
      omega
    · exfalso
      obtain ⟨x, hx_eq⟩ := Set.ncard_eq_one.mp h1
      obtain ⟨hxD, vi, rfl⟩ : x ∈ D ∩ Set.range Sum.inl := by
        rw [hx_eq]; exact Set.mem_singleton x
      obtain ⟨y, ⟨hyD, hadj_xy⟩, huniq_x⟩ := hD.existsUnique_adj_mem hxD
      cases y with
      | inl vj =>
        have hvj : Sum.inl vj ∈ D ∩ Set.range Sum.inl := ⟨hyD, vj, rfl⟩
        rw [hx_eq, Set.mem_singleton_iff] at hvj
        exact (subdivision G)ᶜ.ne_of_adj hadj_xy hvj.symm
      | inr e =>
        obtain ⟨_, _, huniq_e⟩ := hD.existsUnique_adj_mem hyD
        have hD_eq : D = {Sum.inl vi, Sum.inr e} := by
          refine Set.Subset.antisymm (fun z hzD ↦ ?_) (fun z hz ↦ hz.elim (· ▸ hxD) (· ▸ hyD))
          cases z with
          | inl v =>
            have hv : Sum.inl v ∈ D ∩ Set.range Sum.inl := ⟨hzD, v, rfl⟩
            rw [hx_eq, Set.mem_singleton_iff] at hv
            exact Or.inl hv
          | inr e' =>
            by_cases hee' : e' = e
            · exact Or.inr (congrArg Sum.inr hee')
            · have hadj_ee' : (subdivision G)ᶜ.Adj (Sum.inr e) (Sum.inr e') :=
                isClique_range_inr_compl_subdivision G ⟨e, rfl⟩ ⟨e', rfl⟩
                  (Sum.inr_injective.ne (Ne.symm hee'))
              have heq_inl : Sum.inr e' = Sum.inl vi :=
                (huniq_e (Sum.inr e') ⟨hzD, hadj_ee'⟩).trans
                  (huniq_e (Sum.inl vi) ⟨hxD, hadj_xy.symm⟩).symm
              cases heq_inl
        rcases e with ⟨⟨vr, vs⟩, hrs⟩
        have hvi_not_e : vi ∉ s(vr, vs) := hadj_xy.2
        have hvir : vr ≠ vi := fun h ↦ hvi_not_e (h ▸ Sym2.mem_mk_left vr vs)
        have hsub_r : (subdivision G)ᶜ.closedNeighborSet (Sum.inl vr) ∩ D ⊆ {Sum.inl vi} := by
          rw [hD_eq]
          rintro z ⟨hzN, rfl | rfl⟩
          · exact Set.mem_singleton _
          · exfalso
            rw [mem_closedNeighborSet, compl_adj] at hzN
            rcases hzN with h | ⟨_, hnot⟩
            · cases h
            · exact hnot (Sym2.mem_mk_left vr vs)
        have hle := (Set.ncard_le_ncard hsub_r).trans_eq (Set.ncard_singleton _)
        have hc := hD.ncard_closedNeighborSet_inter (Sum.inl vr)
        omega
    · obtain ⟨x₁, x₂, hx_ne, hx_set⟩ := Set.ncard_eq_two.mp h2
      obtain ⟨hx₁D, vi, rfl⟩ : x₁ ∈ D ∩ Set.range Sum.inl := by
        rw [hx_set]; exact Set.mem_insert x₁ {x₂}
      obtain ⟨hx₂D, vj, rfl⟩ : x₂ ∈ D ∩ Set.range Sum.inl := by
        rw [hx_set]; exact Set.mem_insert_of_mem (Sum.inl vi) rfl
      have hvij : vi ≠ vj := fun h ↦ hx_ne (congrArg Sum.inl h)
      have hadj_ij : (subdivision G)ᶜ.Adj (Sum.inl vi) (Sum.inl vj) := by simp [hvij]
      obtain ⟨_, _, huniq_i⟩ := hD.existsUnique_adj_mem hx₁D
      obtain ⟨_, _, huniq_j⟩ := hD.existsUnique_adj_mem hx₂D
      have hD_eq : D = {Sum.inl vi, Sum.inl vj} := by
        have hpair_sub : ({Sum.inl vi, Sum.inl vj} : Set (V ⊕ G.edgeSet)) ⊆ D := by
          rintro z (rfl | rfl) <;> assumption
        by_cases hsub_inr : (D ∩ Set.range Sum.inr).Nonempty
        · exfalso
          obtain ⟨_, heD, e, rfl⟩ := hsub_inr
          have hnot_adj_i : ¬ (subdivision G)ᶜ.Adj (Sum.inl vi) (Sum.inr e) := fun hadj ↦
            absurd ((huniq_i _ ⟨heD, hadj⟩).trans (huniq_i _ ⟨hx₂D, hadj_ij⟩).symm) (by simp)
          have hnot_adj_j : ¬ (subdivision G)ᶜ.Adj (Sum.inl vj) (Sum.inr e) := fun hadj ↦
            absurd ((huniq_j _ ⟨heD, hadj⟩).trans
              (huniq_j _ ⟨hx₁D, hadj_ij.symm⟩).symm) (by simp)
          have hvi_e : vi ∈ (e : Sym2 V) := by
            by_contra hnot; exact hnot_adj_i ⟨by simp, hnot⟩
          have hvj_e : vj ∈ (e : Sym2 V) := by
            by_contra hnot; exact hnot_adj_j ⟨by simp, hnot⟩
          have he_eq : (e : Sym2 V) = s(vi, vj) := by
            rcases e with ⟨e_val, _⟩
            induction e_val using Sym2.ind with
            | _ a b =>
              rcases Sym2.mem_iff.mp hvi_e with rfl | rfl <;>
                rcases Sym2.mem_iff.mp hvj_e with rfl | rfl
              · exact absurd rfl hvij
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl hvij
          have hD_sub3 : D ⊆ {Sum.inl vi, Sum.inl vj, Sum.inr e} := by
            intro z hzD; cases z with
            | inl v =>
              have hv : Sum.inl v ∈ D ∩ Set.range Sum.inl := ⟨hzD, v, rfl⟩
              rw [hx_set] at hv; exact hv.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
            | inr e' =>
              have hnot_i : vi ∈ (e' : Sym2 V) := by
                by_contra hnot
                exact absurd ((huniq_i (Sum.inr e') ⟨hzD, ⟨by simp, hnot⟩⟩).trans
                  (huniq_i _ ⟨hx₂D, hadj_ij⟩).symm) (by simp)
              have hnot_j : vj ∈ (e' : Sym2 V) := by
                by_contra hnot
                exact absurd ((huniq_j (Sum.inr e') ⟨hzD, ⟨by simp, hnot⟩⟩).trans
                  (huniq_j _ ⟨hx₁D, hadj_ij.symm⟩).symm) (by simp)
              have he'_eq : e' = e := by
                ext1; rw [he_eq]
                rcases e' with ⟨e'_val, _⟩
                induction e'_val using Sym2.ind with
                | _ a b =>
                  rcases Sym2.mem_iff.mp hnot_i with rfl | rfl <;>
                    rcases Sym2.mem_iff.mp hnot_j with rfl | rfl
                  · exact absurd rfl hvij
                  · rfl
                  · exact Sym2.eq_swap
                  · exact absurd rfl hvij
              exact Or.inr (Or.inr (congrArg Sum.inr he'_eq))
          have hD_eq3 : D = {Sum.inl vi, Sum.inl vj, Sum.inr e} := by
            refine Set.Subset.antisymm hD_sub3 ?_
            rintro z (rfl | rfl | rfl)
            · exact hx₁D
            · exact hx₂D
            · exact heD
          have hcard3 : D.ncard = 3 := by
            rw [hD_eq3, Set.ncard_insert_of_notMem (by simp [hvij]), Set.ncard_pair (by simp)]
          exact hD.ncard_ne_three hcard3
        · rw [Set.not_nonempty_iff_eq_empty] at hsub_inr
          refine Set.Subset.antisymm (fun z hzD ↦ ?_) hpair_sub
          cases z with
          | inl v =>
            have hv : Sum.inl v ∈ D ∩ Set.range Sum.inl := ⟨hzD, v, rfl⟩
            rwa [hx_set] at hv
          | inr e =>
            have he : Sum.inr e ∈ D ∩ Set.range Sum.inr := ⟨hzD, e, rfl⟩
            rw [hsub_inr] at he; cases he
      have hiso : ∀ t ∈ ({vi, vj} : Set V), G.IsIsolated t := fun t ht ↦ by
        rw [G.isIsolated_iff_forall_edgeSet_notMem]
        intro e_val he_mem
        let e : G.edgeSet := ⟨e_val, he_mem⟩
        have hN_eq : (subdivision G)ᶜ.closedNeighborSet (Sum.inr e) ∩ {Sum.inl vi, Sum.inl vj} =
            {Sum.inl vi, Sum.inl vj} :=
          Set.eq_of_subset_of_ncard_le Set.inter_subset_right
            (by rw [← hD_eq, hD.ncard_closedNeighborSet_inter (Sum.inr e), hD_eq,
              Set.ncard_pair hx_ne])
        have hmem_pair : Sum.inl t ∈ ({Sum.inl vi, Sum.inl vj} : Set (V ⊕ G.edgeSet)) :=
          ht.elim (fun h ↦ Or.inl (congrArg Sum.inl h)) (fun h ↦ Or.inr (congrArg Sum.inl h))
        have ht_N : Sum.inl t ∈ (subdivision G)ᶜ.closedNeighborSet (Sum.inr e) :=
          (hN_eq.symm ▸ hmem_pair).1
        rw [mem_closedNeighborSet, compl_adj] at ht_N
        rcases ht_N with h | ⟨_, hnot⟩
        · cases h
        · exact hnot
      exact ⟨vi, vj, hvij, hiso vi (Set.mem_insert vi {vj}),
        hiso vj (Set.mem_insert_of_mem vi rfl), hD_eq⟩
  · rintro ⟨u, v, huv, hu, hv, rfl⟩
    exact isExactDoubleDominatingSet_compl_pair_of_isIsolated
      (Sum.inl_injective.ne huv)
      ((isIsolated_subdivision_inl_iff G u).mpr hu)
      ((isIsolated_subdivision_inl_iff G v).mpr hv)

/-- The complement $\overline{S(G)}$ (`(subdivision G)ᶜ`) admits an exact doubly dominating set if
and only if `G` contains at least two distinct isolated vertices. -/
theorem exists_isExactDoubleDominatingSet_compl_subdivision_iff [Finite V] [Nonempty V]
    {G : SimpleGraph V} :
    (∃ D, IsExactDoubleDominatingSet (subdivision G)ᶜ D) ↔
      ∃ u v : V, u ≠ v ∧ G.IsIsolated u ∧ G.IsIsolated v := by
  refine ⟨fun ⟨D, hD⟩ ↦ ?_, fun ⟨u, v, huv, hu, hv⟩ ↦ ⟨{Sum.inl u, Sum.inl v}, ?_⟩⟩
  · obtain ⟨u, v, huv, hu, hv, -⟩ := isExactDoubleDominatingSet_compl_subdivision_iff.mp hD
    exact ⟨u, v, huv, hu, hv⟩
  · exact isExactDoubleDominatingSet_compl_subdivision_iff.mpr ⟨u, v, huv, hu, hv, rfl⟩

private lemma isIsolated_edge_fin_four_iff' (v : Fin 4) :
    (edge (0 : Fin 4) 1).IsIsolated v ↔ v = 2 ∨ v = 3 := by
  refine ⟨fun h ↦ ?_, fun h w ↦ ?_⟩
  · fin_cases v
    · exact absurd ((edge_adj (0 : Fin 4) 1 0 1).mpr ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩) (h 1)
    · exact absurd ((edge_adj (0 : Fin 4) 1 1 0).mpr ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩) (h 0)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases h with rfl | rfl <;> fin_cases w <;> simp [edge_adj]

/-- Positive witness for $\overline{S(G)}$: on `edge (0 : Fin 4) 1`, `{Sum.inl 2, Sum.inl 3}` is
an exact doubly dominating set of `(subdivision (edge (0 : Fin 4) 1))ᶜ`. -/
theorem isExactDoubleDominatingSet_compl_subdivision_edge :
    IsExactDoubleDominatingSet (subdivision (edge (0 : Fin 4) 1))ᶜ {Sum.inl 2, Sum.inl 3} :=
  isExactDoubleDominatingSet_compl_subdivision_iff.mpr
    ⟨2, 3, by decide, (isIsolated_edge_fin_four_iff' 2).mpr (Or.inl rfl),
      (isIsolated_edge_fin_four_iff' 3).mpr (Or.inr rfl), rfl⟩

/-- Negative witness for $\overline{S(G)}$: since `pathGraph 2` has no isolated vertices,
`(subdivision (pathGraph 2))ᶜ` admits no exact doubly dominating set. -/
theorem not_exists_isExactDoubleDominatingSet_compl_subdivision_pathGraph_two :
    ¬ ∃ D, IsExactDoubleDominatingSet (subdivision (pathGraph 2))ᶜ D := by
  rw [exists_isExactDoubleDominatingSet_compl_subdivision_iff]
  rintro ⟨u, -, -, hu, -⟩
  fin_cases u
  · exact hu 1 (by decide)
  · exact hu 0 (by decide)

end ComplementSubdivision

end Papers.arxiv_2408_05783
