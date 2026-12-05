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

public import Papers.arxiv_2408_05783.MiddleGraph

/-!
# Complement of the Middle Graph and Exact Double Domination

Complete characterization of exact doubly dominating sets in the complement $\overline{M(G)}$ of
the middle graph of a finite nonempty simple graph $G$, following Section 2 (`main.tex`,
lines 395–431, and Figure 2 `\label{middle}`, lines 340–375) of Ali Behtoei and Rozhin Zarifian,
*Exact double domination in subdivision, Mycielskian and middle graphs* (arXiv:2408.05783v1).

## Main declarations

- **Exact double domination of $\overline{M(C_4)}$**:
  - `Papers.arxiv_2408_05783.isExactDoubleDominatingSet_compl_middleGraph_cycleGraph_four`.
- **Characterization of exact doubly dominating sets in $\overline{M(G)}$**:
  - `Papers.arxiv_2408_05783.isExactDoubleDominatingSet_compl_middleGraph_iff`,
    `Papers.arxiv_2408_05783.exists_isExactDoubleDominatingSet_compl_middleGraph_iff`.
- **Concrete positive and negative witnesses** (in `Papers.arxiv_2408_05783`):
  - `isExactDoubleDominatingSet_compl_middleGraph_edge`,
  - `not_exists_isExactDoubleDominatingSet_compl_middleGraph_pathGraph_three`.

## Source correspondence

- Figure 2 (`\label{middle}`, `main.tex`, lines 340–375):
  `isExactDoubleDominatingSet_compl_middleGraph_cycleGraph_four`.
- Complement middle graph characterization (`main.tex`, lines 395–431):
  `isExactDoubleDominatingSet_compl_middleGraph_iff`,
  `exists_isExactDoubleDominatingSet_compl_middleGraph_iff`.

## Formalization Notes

None. Following the paper's standing convention (`main.tex`, line 76) that graphs are finite
nonempty simple graphs, `[Nonempty V]` excludes the degenerate empty vertex type on which `∅`
vacuously dominates every vertex twice.
-/

@[expose] public section

namespace Papers.arxiv_2408_05783

open SimpleGraph

/-! ### 1. Adjacency and Closed-Neighborhood Helpers in $\overline{M(G)}$ -/

section ComplementMiddleGraphHelpers

variable {V : Type*}

private lemma compl_middleGraph_adj_inl_inr_iff (G : SimpleGraph V) (v : V) (e : G.edgeSet) :
    (middleGraph G)ᶜ.Adj (Sum.inl v) (Sum.inr e) ↔ v ∉ (e : Sym2 V) := by
  simp [compl_adj]

private lemma compl_middleGraph_adj_inr_inl_iff (G : SimpleGraph V) (e : G.edgeSet) (v : V) :
    (middleGraph G)ᶜ.Adj (Sum.inr e) (Sum.inl v) ↔ v ∉ (e : Sym2 V) := by
  simp [compl_adj]

private lemma inl_mem_closedNeighborSet_compl_middleGraph_inl (G : SimpleGraph V) (u v : V) :
    Sum.inl u ∈ (middleGraph G)ᶜ.closedNeighborSet (Sum.inl v) := by
  rw [mem_closedNeighborSet]
  by_cases huv : u = v
  · exact Or.inl (congrArg Sum.inl huv)
  · exact Or.inr (by simp [compl_adj, Ne.symm huv])

private lemma inr_mem_closedNeighborSet_compl_middleGraph_inl_iff (G : SimpleGraph V) (v : V)
    (e : G.edgeSet) :
    Sum.inr e ∈ (middleGraph G)ᶜ.closedNeighborSet (Sum.inl v) ↔ v ∉ (e : Sym2 V) := by
  rw [mem_closedNeighborSet, compl_middleGraph_adj_inl_inr_iff]
  simp

private lemma inl_mem_closedNeighborSet_compl_middleGraph_inr_iff (G : SimpleGraph V)
    (e : G.edgeSet) (v : V) :
    Sum.inl v ∈ (middleGraph G)ᶜ.closedNeighborSet (Sum.inr e) ↔ v ∉ (e : Sym2 V) := by
  rw [mem_closedNeighborSet, compl_middleGraph_adj_inr_inl_iff]
  simp

private lemma edgeSet_val_eq_of_mem_of_mem' {G : SimpleGraph V} {e : G.edgeSet} {u v : V}
    (huv : u ≠ v) (hu : u ∈ (e : Sym2 V)) (hv : v ∈ (e : Sym2 V)) :
    (e : Sym2 V) = s(u, v) := by
  rcases e with ⟨e_val, _⟩
  induction e_val with | h a b =>
  rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact absurd rfl huv
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl huv

private lemma exists_endpoints {G : SimpleGraph V} (e : G.edgeSet) :
    ∃ u v : V, u ≠ v ∧ G.Adj u v ∧ (e : Sym2 V) = s(u, v) := by
  rcases e with ⟨e_val, he⟩
  induction e_val with | h a b =>
  rw [mem_edgeSet] at he
  exact ⟨a, b, G.ne_of_adj he, he, rfl⟩

end ComplementMiddleGraphHelpers

/-! ### 2. Exact Double Domination of $\overline{M(C_4)}$ -/

section CycleGraphFour

private lemma cycleGraph_four_edge_cases (e : (cycleGraph 4).edgeSet) :
    (e : Sym2 (Fin 4)) = s(0, 1) ∨ (e : Sym2 (Fin 4)) = s(1, 2) ∨
      (e : Sym2 (Fin 4)) = s(2, 3) ∨ (e : Sym2 (Fin 4)) = s(3, 0) := by
  rcases e with ⟨e_val, he⟩
  induction e_val with | h p q =>
  rw [mem_edgeSet] at he
  fin_cases p <;> fin_cases q <;>
    simp_all only [Sym2.eq_iff, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      true_or, or_true] <;>
    revert he <;> decide

private lemma disjoint_sym2_coe_iff {α : Type*} (a b c d : α) :
    Disjoint ((s(a, b) : Sym2 α) : Set α) ((s(c, d) : Sym2 α) : Set α) ↔
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  simp only [Set.disjoint_left, SetLike.mem_coe, Sym2.mem_iff]
  constructor
  · intro h
    refine ⟨fun hac ↦ h (Or.inl rfl) (Or.inl hac), fun had ↦ h (Or.inl rfl) (Or.inr had),
      fun hbc ↦ h (Or.inr rfl) (Or.inl hbc), fun hbd ↦ h (Or.inr rfl) (Or.inr hbd)⟩
  · rintro ⟨hac, had, hbc, hbd⟩ x (rfl | rfl) (rfl | rfl) <;> contradiction

private lemma cycleGraph_four_compl_inter_inl (v : Fin 4) (e₁ e₂ : (cycleGraph 4).edgeSet)
    (hne : e₁ ≠ e₂)
    (h : ∀ e : (cycleGraph 4).edgeSet,
      v ∉ (e : Sym2 (Fin 4)) ↔
        (e : Sym2 (Fin 4)) = (e₁ : Sym2 (Fin 4)) ∨
        (e : Sym2 (Fin 4)) = (e₂ : Sym2 (Fin 4))) :
    ∃ x y, x ≠ y ∧
      (middleGraph (cycleGraph 4))ᶜ.closedNeighborSet (Sum.inl v) ∩ Set.range Sum.inr =
        {x, y} := by
  refine ⟨Sum.inr e₁, Sum.inr e₂, Sum.inr_injective.ne hne, ?_⟩
  ext y
  cases y with
  | inl _ => simp
  | inr e =>
    simp only [Set.mem_inter_iff, Set.mem_range, exists_apply_eq_apply, and_true,
      inr_mem_closedNeighborSet_compl_middleGraph_inl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sum.inr.injEq, Subtype.ext_iff, h e]

private lemma cycleGraph_four_compl_inter_inr (e₀ e₁ : (cycleGraph 4).edgeSet)
    (hne : e₀ ≠ e₁)
    (h : ∀ e : (cycleGraph 4).edgeSet,
      (e = e₀ ∨
        Disjoint ((e₀ : Sym2 (Fin 4)) : Set (Fin 4)) ((e : Sym2 (Fin 4)) : Set (Fin 4))) ↔
        e = e₀ ∨ e = e₁) :
    ∃ x y, x ≠ y ∧
      (middleGraph (cycleGraph 4))ᶜ.closedNeighborSet (Sum.inr e₀) ∩ Set.range Sum.inr =
        {x, y} := by
  refine ⟨Sum.inr e₀, Sum.inr e₁, Sum.inr_injective.ne hne, ?_⟩
  ext y
  cases y with
  | inl _ => simp
  | inr e =>
    simp only [Set.mem_inter_iff, mem_closedNeighborSet, compl_middleGraph_adj_inr_inr_iff,
      Set.mem_range, exists_apply_eq_apply, and_true, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sum.inr.injEq, h e]

/-- The edge-vertex set `Set.range Sum.inr` (corresponding to $E(C_4)$) is an exact doubly
dominating set of the complement middle graph $\overline{M(C_4)}$. -/
theorem isExactDoubleDominatingSet_compl_middleGraph_cycleGraph_four :
    IsExactDoubleDominatingSet (middleGraph (cycleGraph 4))ᶜ (Set.range Sum.inr) := by
  rw [isExactDoubleDominatingSet_iff_exists_pair]
  let e01 : (cycleGraph 4).edgeSet := ⟨s(0, 1), by decide⟩
  let e12 : (cycleGraph 4).edgeSet := ⟨s(1, 2), by decide⟩
  let e23 : (cycleGraph 4).edgeSet := ⟨s(2, 3), by decide⟩
  let e30 : (cycleGraph 4).edgeSet := ⟨s(3, 0), by decide⟩
  intro x
  cases x with
  | inl i =>
    fin_cases i
    · refine cycleGraph_four_compl_inter_inl 0 e12 e23 (by decide) fun e ↦ ?_
      rcases cycleGraph_four_edge_cases e with h | h | h | h <;>
        simp only [h, e12, e23] <;> decide
    · refine cycleGraph_four_compl_inter_inl 1 e23 e30 (by decide) fun e ↦ ?_
      rcases cycleGraph_four_edge_cases e with h | h | h | h <;>
        simp only [h, e23, e30] <;> decide
    · refine cycleGraph_four_compl_inter_inl 2 e30 e01 (by decide) fun e ↦ ?_
      rcases cycleGraph_four_edge_cases e with h | h | h | h <;>
        simp only [h, e30, e01] <;> decide
    · refine cycleGraph_four_compl_inter_inl 3 e01 e12 (by decide) fun e ↦ ?_
      rcases cycleGraph_four_edge_cases e with h | h | h | h <;>
        simp only [h, e01, e12] <;> decide
  | inr e₀ =>
    rcases cycleGraph_four_edge_cases e₀ with he₀ | he₀ | he₀ | he₀
    · obtain rfl : e₀ = e01 := Subtype.ext he₀
      refine cycleGraph_four_compl_inter_inr e01 e23 (by decide) fun e ↦ ?_
      rcases cycleGraph_four_edge_cases e with h | h | h | h <;>
        simp only [Subtype.ext_iff, h, e01, e23, disjoint_sym2_coe_iff] <;> decide
    · obtain rfl : e₀ = e12 := Subtype.ext he₀
      refine cycleGraph_four_compl_inter_inr e12 e30 (by decide) fun e ↦ ?_
      rcases cycleGraph_four_edge_cases e with h | h | h | h <;>
        simp only [Subtype.ext_iff, h, e12, e30, disjoint_sym2_coe_iff] <;> decide
    · obtain rfl : e₀ = e23 := Subtype.ext he₀
      refine cycleGraph_four_compl_inter_inr e23 e01 (by decide) fun e ↦ ?_
      rcases cycleGraph_four_edge_cases e with h | h | h | h <;>
        simp only [Subtype.ext_iff, h, e23, e01, disjoint_sym2_coe_iff] <;> decide
    · obtain rfl : e₀ = e30 := Subtype.ext he₀
      refine cycleGraph_four_compl_inter_inr e30 e12 (by decide) fun e ↦ ?_
      rcases cycleGraph_four_edge_cases e with h | h | h | h <;>
        simp only [Subtype.ext_iff, h, e30, e12, disjoint_sym2_coe_iff] <;> decide

private lemma isExactDoubleDominatingSet_compl_middleGraph_of_iso_cycleGraph_four
    {V : Type*} {G : SimpleGraph V} (f : G ≃g cycleGraph 4) :
    IsExactDoubleDominatingSet (middleGraph G)ᶜ (Set.range Sum.inr) := by
  have hpre : (middleGraphIso f).compl ⁻¹' (Set.range Sum.inr) = Set.range Sum.inr := by
    ext x
    cases x <;> simp
  rw [← hpre]
  exact (isExactDoubleDominatingSet_iso_preimage_iff (middleGraphIso f).compl
    (Set.range Sum.inr)).mpr isExactDoubleDominatingSet_compl_middleGraph_cycleGraph_four

end CycleGraphFour

/-! ### 3. Three-Case Analysis on $|D \cap V(G)|$ -/

section ThreeCaseAnalysis

variable {V : Type*}

private lemma case_ncard_inter_inl_eq_two [Finite V] {G : SimpleGraph V}
    {D : Set (V ⊕ G.edgeSet)} (hD : IsExactDoubleDominatingSet (middleGraph G)ᶜ D)
    (hcard : (D ∩ Set.range Sum.inl).ncard = 2) :
    ∃ u v : V, u ≠ v ∧ G.IsIsolated u ∧ G.IsIsolated v ∧ D = {Sum.inl u, Sum.inl v} := by
  obtain ⟨x, y, hxy, hpair⟩ := Set.ncard_eq_two.mp hcard
  have hx_inl : x ∈ Set.range Sum.inl := (hpair.symm ▸ Set.mem_insert x {y}).2
  have hy_inl : y ∈ Set.range Sum.inl := (hpair.symm ▸ Set.mem_insert_of_mem x rfl).2
  obtain ⟨u, rfl⟩ := hx_inl
  obtain ⟨v, rfl⟩ := hy_inl
  have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inl h)
  have huD : Sum.inl u ∈ D := (hpair.symm ▸ Set.mem_insert (Sum.inl u) {Sum.inl v}).1
  have hvD : Sum.inl v ∈ D := (hpair.symm ▸ Set.mem_insert_of_mem (Sum.inl u) rfl).1
  have hN_eq : ∀ t ∈ ({u, v} : Set V),
      (middleGraph G)ᶜ.closedNeighborSet (Sum.inl t) ∩ D = {Sum.inl u, Sum.inl v} :=
    fun t _ ↦ by
      refine (Set.eq_of_subset_of_ncard_le ?_
        (by rw [hD.ncard_closedNeighborSet_inter (Sum.inl t), Set.ncard_pair hxy])).symm
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hzv
      · exact ⟨inl_mem_closedNeighborSet_compl_middleGraph_inl G u t, huD⟩
      · rw [Set.mem_singleton_iff.mp hzv]
        exact ⟨inl_mem_closedNeighborSet_compl_middleGraph_inl G v t, hvD⟩
  have he_val_of_mem : ∀ e : G.edgeSet, Sum.inr e ∈ D → (e : Sym2 V) = s(u, v) := fun e heD ↦ by
    have hmem_end : ∀ t ∈ ({u, v} : Set V), t ∈ (e : Sym2 V) := fun t ht ↦ by
      by_contra hnot
      have hmem : Sum.inr e ∈ (middleGraph G)ᶜ.closedNeighborSet (Sum.inl t) ∩ D :=
        ⟨(inr_mem_closedNeighborSet_compl_middleGraph_inl_iff G t e).mpr hnot, heD⟩
      rw [hN_eq t ht] at hmem
      simp at hmem
    exact edgeSet_val_eq_of_mem_of_mem' huv
      (hmem_end u (Set.mem_insert u {v})) (hmem_end v (Set.mem_insert_of_mem u rfl))
  have hinl_iff : ∀ w : V, Sum.inl w ∈ D ↔ w = u ∨ w = v := fun w ↦ by
    have hmem : Sum.inl w ∈ D ∩ Set.range Sum.inl ↔
        Sum.inl w ∈ ({Sum.inl u, Sum.inl v} : Set (V ⊕ G.edgeSet)) := by rw [hpair]
    simpa using hmem
  have hinr_notMem : ∀ e : G.edgeSet, Sum.inr e ∉ D := fun e heD ↦ by
    have he_val := he_val_of_mem e heD
    have hD_eq : D = insert (Sum.inr e) {Sum.inl u, Sum.inl v} := by
      ext z
      cases z with
      | inl w => simp [hinl_iff w]
      | inr e' =>
        simp only [Set.mem_insert_iff, Sum.inr.injEq, Set.mem_singleton_iff, reduceCtorEq,
          or_false]
        exact ⟨fun he'D ↦ Subtype.ext ((he_val_of_mem e' he'D).trans he_val.symm),
          fun h ↦ h ▸ heD⟩
    have hcard3 : D.ncard = 3 := by
      rw [hD_eq, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair hxy]
    exact hD.ncard_ne_three hcard3
  have hD_eq : D = {Sum.inl u, Sum.inl v} := by
    ext z
    cases z with
    | inl w => simp [hinl_iff w]
    | inr e => simp [hinr_notMem e]
  have hiso : ∀ t ∈ ({u, v} : Set V), G.IsIsolated t := fun t ht r hadj ↦ by
    let e : G.edgeSet := ⟨s(t, r), G.mem_edgeSet.mpr hadj⟩
    have hsub : (middleGraph G)ᶜ.closedNeighborSet (Sum.inr e) ∩ D ⊆
        {Sum.inl u, Sum.inl v} \ {Sum.inl t} := by
      rintro z ⟨hzN, hzD⟩
      rw [hD_eq] at hzD
      refine ⟨hzD, fun heq ↦ ?_⟩
      rw [heq, inl_mem_closedNeighborSet_compl_middleGraph_inr_iff] at hzN
      exact hzN (Sym2.mem_mk_left t r)
    have hle : ((middleGraph G)ᶜ.closedNeighborSet (Sum.inr e) ∩ D).ncard ≤ 1 := by
      rcases Set.mem_insert_iff.mp ht with rfl | htv
      · refine (Set.ncard_le_ncard ?_).trans_eq (Set.ncard_singleton (Sum.inl v))
        intro z hz; have := hsub hz
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢; tauto
      · rw [Set.mem_singleton_iff.mp htv] at hsub
        refine (Set.ncard_le_ncard ?_).trans_eq (Set.ncard_singleton (Sum.inl u))
        intro z hz; have := hsub hz
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢; tauto
    have hc := hD.ncard_closedNeighborSet_inter (Sum.inr e)
    omega
  exact ⟨u, v, huv, hiso u (Set.mem_insert u {v}), hiso v (Set.mem_insert_of_mem u rfl), hD_eq⟩

private lemma case_ncard_inter_inl_eq_one {G : SimpleGraph V}
    {D : Set (V ⊕ G.edgeSet)} (hD : IsExactDoubleDominatingSet (middleGraph G)ᶜ D)
    (hcard : (D ∩ Set.range Sum.inl).ncard = 1) : False := by
  obtain ⟨x, hsingle⟩ := Set.ncard_eq_one.mp hcard
  have hx_inl : x ∈ Set.range Sum.inl := (hsingle.symm ▸ Set.mem_singleton x).2
  obtain ⟨u, rfl⟩ := hx_inl
  have huD : Sum.inl u ∈ D := (hsingle.symm ▸ Set.mem_singleton (Sum.inl u)).1
  have hinl_mem : ∀ w : V, Sum.inl w ∈ D → w = u := fun w hwD ↦ by
    have hmem : Sum.inl w ∈ D ∩ Set.range Sum.inl := ⟨hwD, w, rfl⟩
    rw [hsingle, Set.mem_singleton_iff] at hmem
    exact Sum.inl.inj hmem
  obtain ⟨z₁, ⟨hz₁D, hadj₁⟩, huniq₁⟩ := hD.existsUnique_adj_mem huD
  have hz₁_inr : ∃ e₁ : G.edgeSet, z₁ = Sum.inr e₁ := match z₁ with
    | Sum.inl w => absurd (hinl_mem w hz₁D ▸ hadj₁) (middleGraph G)ᶜ.irrefl
    | Sum.inr e₁ => ⟨e₁, rfl⟩
  obtain ⟨e₁, rfl⟩ := hz₁_inr
  have hu_not_e₁ : u ∉ (e₁ : Sym2 V) :=
    (compl_middleGraph_adj_inl_inr_iff G u e₁).mp hadj₁
  have hu_mem_of_ne : ∀ e : G.edgeSet, Sum.inr e ∈ D → e ≠ e₁ → u ∈ (e : Sym2 V) :=
    fun e heD hne ↦ by
      by_contra hnot
      exact hne (Sum.inr.inj (huniq₁ (Sum.inr e)
        ⟨heD, (compl_middleGraph_adj_inl_inr_iff G u e).mpr hnot⟩))
  obtain ⟨r, s, _, _, he₁_val⟩ := exists_endpoints e₁
  have hur : u ≠ r := fun h ↦ hu_not_e₁ (he₁_val ▸ h ▸ Sym2.mem_mk_left r s)
  have hr_notMem : Sum.inl r ∉ D := fun hrD ↦ hur (hinl_mem r hrD).symm
  obtain ⟨w₁, w₂, _, hNr_set⟩ := hD.exists_adj_of_notMem hr_notMem
  have hex_e₂ : ∃ e₂ : G.edgeSet, Sum.inr e₂ ∈ D ∧ e₂ ≠ e₁ ∧ r ∉ (e₂ : Sym2 V) := by
    have hpick : ∃ z ∈ (middleGraph G)ᶜ.neighborSet (Sum.inl r) ∩ D, z ≠ Sum.inl u := by
      by_cases h1 : w₁ = Sum.inl u
      · refine ⟨w₂, hNr_set ▸ Set.mem_insert_of_mem w₁ rfl, ?_⟩
        rwa [← h1, ne_comm]
      · exact ⟨w₁, hNr_set ▸ Set.mem_insert w₁ _, h1⟩
    obtain ⟨z, ⟨hzN, hzD⟩, hzu⟩ := hpick
    cases z with
    | inl w => exact absurd (congrArg Sum.inl (hinl_mem w hzD)) hzu
    | inr e₂ =>
      refine ⟨e₂, hzD, ?_, (compl_middleGraph_adj_inl_inr_iff G r e₂).mp hzN⟩
      intro heq; rw [heq] at hzN
      exact (compl_middleGraph_adj_inl_inr_iff G r e₁).mp hzN
        (he₁_val ▸ Sym2.mem_mk_left r s)
  obtain ⟨e₂, he₂D, he₂_ne_e₁, hr_not_e₂⟩ := hex_e₂
  have hu_e₂ : u ∈ (e₂ : Sym2 V) := hu_mem_of_ne e₂ he₂D he₂_ne_e₁
  obtain ⟨y₁, ⟨_, _⟩, huniq_e₁⟩ := hD.existsUnique_adj_mem hz₁D
  have hy₁_eq : Sum.inl u = y₁ := huniq_e₁ (Sum.inl u) ⟨huD, hadj₁.symm⟩
  have hnot_adj_e₁_e₂ : ¬ (middleGraph G)ᶜ.Adj (Sum.inr e₁) (Sum.inr e₂) := fun hadj ↦ by
    cases (huniq_e₁ (Sum.inr e₂) ⟨he₂D, hadj⟩).trans hy₁_eq.symm
  have hs_e₂ : s ∈ (e₂ : Sym2 V) := by
    rw [compl_middleGraph_adj_inr_inr_iff, Set.not_disjoint_iff] at hnot_adj_e₁_e₂
    obtain ⟨t, ht₁, ht₂⟩ := hnot_adj_e₁_e₂
    rw [he₁_val] at ht₁
    rcases Sym2.mem_iff.mp ht₁ with rfl | rfl
    · exact absurd ht₂ hr_not_e₂
    · exact ht₂
  obtain ⟨z₃, ⟨hz₃D, hadj_e₂⟩, -⟩ := hD.existsUnique_adj_mem he₂D
  cases z₃ with
  | inl w =>
    rw [hinl_mem w hz₃D] at hadj_e₂
    exact (compl_middleGraph_adj_inr_inl_iff G e₂ u).mp hadj_e₂ hu_e₂
  | inr e₃ =>
    have hdisj_23 : Disjoint ((e₂ : Sym2 V) : Set V) ((e₃ : Sym2 V) : Set V) :=
      (compl_middleGraph_adj_inr_inr_iff G e₂ e₃).mp hadj_e₂
    have hu_not_e₃ : u ∉ (e₃ : Sym2 V) := fun hu3 ↦ Set.disjoint_left.mp hdisj_23 hu_e₂ hu3
    have he₃_eq_e₁ : e₃ = e₁ := by
      by_contra hne; exact hu_not_e₃ (hu_mem_of_ne e₃ hz₃D hne)
    subst he₃_eq_e₁
    exact Set.disjoint_left.mp hdisj_23 hs_e₂ (he₁_val ▸ Sym2.mem_mk_right r s)

private def fourCycleIsoOfData {G : SimpleGraph V} [DecidableEq V] {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (huniv : ∀ v : V, v = a ∨ v = b ∨ v = c ∨ v = d)
    (eadj_ab : G.Adj a b) (eadj_bc : G.Adj b c) (eadj_cd : G.Adj c d) (eadj_da : G.Adj d a)
    (nadj_ac : ¬ G.Adj a c) (nadj_bd : ¬ G.Adj b d) :
    G ≃g cycleGraph 4 where
  toFun v := if v = a then 0 else if v = b then 1 else if v = c then 2 else 3
  invFun i := if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  left_inv v := by
    rcases huniv v with rfl | rfl | rfl | rfl <;>
      simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  right_inv i := by
    fin_cases i <;> simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  map_rel_iff' {u v} := by
    have hca : ¬ G.Adj c a := fun h ↦ nadj_ac h.symm
    have hdb : ¬ G.Adj d b := fun h ↦ nadj_bd h.symm
    let f : V → Fin 4 :=
      fun x ↦ if x = a then 0 else if x = b then 1 else if x = c then 2 else 3
    have ha : f a = 0 := by simp [f]
    have hb : f b = 1 := by simp [f, hab.symm]
    have hc : f c = 2 := by simp [f, hac.symm, hbc.symm]
    have hd : f d = 3 := by simp [f, had.symm, hbd.symm, hcd.symm]
    change (cycleGraph 4).Adj (f u) (f v) ↔ G.Adj u v
    rcases huniv u with rfl | rfl | rfl | rfl <;>
      rcases huniv v with rfl | rfl | rfl | rfl <;>
      simp only [ha, hb, hc, hd, G.irrefl, eadj_ab, eadj_ab.symm, eadj_bc, eadj_bc.symm,
        eadj_cd, eadj_cd.symm, eadj_da, eadj_da.symm, nadj_ac, hca, nadj_bd, hdb] <;>
      decide

private lemma notMem_sym2_of_ne {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) : x ∉ s(y, z) :=
  fun h ↦ by rcases Sym2.mem_iff.mp h with rfl | rfl <;> contradiction

private lemma sum_inr_ne_of_mem_notMem {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} {v : V}
    (hv₁ : v ∈ (e₁ : Sym2 V)) (hv₂ : v ∉ (e₂ : Sym2 V)) :
    (Sum.inr e₁ : V ⊕ G.edgeSet) ≠ Sum.inr e₂ :=
  fun h ↦ hv₂ (congrArg (fun f : G.edgeSet ↦ (f : Sym2 V)) (Sum.inr.inj h) ▸ hv₁)

private lemma sum_inr_ne_of_sym2_eq {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} {x y u v : V}
    (h₁ : (e₁ : Sym2 V) = s(x, y)) (h₂ : (e₂ : Sym2 V) = s(u, v))
    (hxu : x ≠ u) (hxv : x ≠ v) :
    (Sum.inr e₁ : V ⊕ G.edgeSet) ≠ Sum.inr e₂ :=
  sum_inr_ne_of_mem_notMem (h₁ ▸ Sym2.mem_mk_left x y) (h₂ ▸ notMem_sym2_of_ne hxu hxv)

private lemma false_of_three_inr_mem_closedNeighborSet_inl [Finite V] {G : SimpleGraph V}
    {D : Set (V ⊕ G.edgeSet)} (hD : IsExactDoubleDominatingSet (middleGraph G)ᶜ D)
    {v : V} {e₁ e₂ e₃ : G.edgeSet}
    (he₁D : Sum.inr e₁ ∈ D) (he₂D : Sum.inr e₂ ∈ D) (he₃D : Sum.inr e₃ ∈ D)
    (hv₁ : v ∉ (e₁ : Sym2 V)) (hv₂ : v ∉ (e₂ : Sym2 V)) (hv₃ : v ∉ (e₃ : Sym2 V))
    (h₁₂ : (Sum.inr e₁ : V ⊕ G.edgeSet) ≠ Sum.inr e₂)
    (h₁₃ : (Sum.inr e₁ : V ⊕ G.edgeSet) ≠ Sum.inr e₃)
    (h₂₃ : (Sum.inr e₂ : V ⊕ G.edgeSet) ≠ Sum.inr e₃) : False := by
  have hsub : ({Sum.inr e₁, Sum.inr e₂, Sum.inr e₃} : Set (V ⊕ G.edgeSet)) ⊆
      (middleGraph G)ᶜ.closedNeighborSet (Sum.inl v) ∩ D := by
    rintro w (rfl | rfl | rfl)
    · exact ⟨(inr_mem_closedNeighborSet_compl_middleGraph_inl_iff G v e₁).mpr hv₁, he₁D⟩
    · exact ⟨(inr_mem_closedNeighborSet_compl_middleGraph_inl_iff G v e₂).mpr hv₂, he₂D⟩
    · exact ⟨(inr_mem_closedNeighborSet_compl_middleGraph_inl_iff G v e₃).mpr hv₃, he₃D⟩
  have hcard3 : ({Sum.inr e₁, Sum.inr e₂, Sum.inr e₃} : Set (V ⊕ G.edgeSet)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h₁₂, h₁₃]), Set.ncard_pair h₂₃]
  have hle := (Set.ncard_le_ncard hsub).trans_eq (hD.ncard_closedNeighborSet_inter (Sum.inl v))
  omega

private lemma notMem_closedNeighborSet_compl_inr_of_common_diff {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} {x y : V}
    (hx₁ : x ∈ (e₁ : Sym2 V)) (hx₂ : x ∈ (e₂ : Sym2 V))
    (hy₁ : y ∈ (e₁ : Sym2 V)) (hy₂ : y ∉ (e₂ : Sym2 V)) :
    Sum.inr e₁ ∉ (middleGraph G)ᶜ.closedNeighborSet (Sum.inr e₂) := by
  rw [mem_closedNeighborSet]
  rintro (h | hadj)
  · exact sum_inr_ne_of_mem_notMem hy₁ hy₂ h
  · rw [compl_middleGraph_adj_inr_inr_iff] at hadj
    exact Set.disjoint_left.mp hadj hx₂ hx₁

private lemma not_adj_of_cycle_edges [Finite V] {G : SimpleGraph V}
    {D : Set (V ⊕ G.edgeSet)} (hD : IsExactDoubleDominatingSet (middleGraph G)ᶜ D)
    {e₁ e₂ e₃ e₄ : G.edgeSet}
    (hD_sub : D ⊆ {Sum.inr e₁, Sum.inr e₂, Sum.inr e₃, Sum.inr e₄})
    {u w p q : V} (hpu : p ≠ u) (hpw : p ≠ w) (hqu : q ≠ u) (hqw : q ≠ w)
    (he₁ : (e₁ : Sym2 V) = s(u, p)) (he₂ : (e₂ : Sym2 V) = s(w, p))
    (he₃ : (e₃ : Sym2 V) = s(w, q)) (he₄ : (e₄ : Sym2 V) = s(u, q)) :
    ¬ G.Adj u w := fun hadj ↦ by
  let e_uw : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr hadj⟩
  have hempty : (middleGraph G)ᶜ.closedNeighborSet (Sum.inr e_uw) ∩ D = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun z ⟨hzN, hzD⟩ ↦ ?_
    rcases hD_sub hzD with rfl | rfl | rfl | rfl
    · exact notMem_closedNeighborSet_compl_inr_of_common_diff
        (he₁ ▸ Sym2.mem_mk_left u p) (Sym2.mem_mk_left u w)
        (he₁ ▸ Sym2.mem_mk_right u p) (notMem_sym2_of_ne hpu hpw) hzN
    · exact notMem_closedNeighborSet_compl_inr_of_common_diff
        (he₂ ▸ Sym2.mem_mk_left w p) (Sym2.mem_mk_right u w)
        (he₂ ▸ Sym2.mem_mk_right w p) (notMem_sym2_of_ne hpu hpw) hzN
    · exact notMem_closedNeighborSet_compl_inr_of_common_diff
        (he₃ ▸ Sym2.mem_mk_left w q) (Sym2.mem_mk_right u w)
        (he₃ ▸ Sym2.mem_mk_right w q) (notMem_sym2_of_ne hqu hqw) hzN
    · exact notMem_closedNeighborSet_compl_inr_of_common_diff
        (he₄ ▸ Sym2.mem_mk_left u q) (Sym2.mem_mk_left u w)
        (he₄ ▸ Sym2.mem_mk_right u q) (notMem_sym2_of_ne hqu hqw) hzN
  have hc := hD.ncard_closedNeighborSet_inter (Sum.inr e_uw)
  rw [hempty, Set.ncard_empty] at hc
  omega

private lemma edge_sym2_cases_of_disjoint {G : SimpleGraph V} {D : Set (V ⊕ G.edgeSet)}
    {e₁ e₂ : G.edgeSet}
    (h₁_uniq : ∀ y, y ∈ D ∧ (middleGraph G)ᶜ.Adj (Sum.inr e₁) y → y = Sum.inr e₂)
    (h₂_uniq : ∀ y, y ∈ D ∧ (middleGraph G)ᶜ.Adj (Sum.inr e₂) y → y = Sum.inr e₁)
    {a b c d : V} (he₁ : (e₁ : Sym2 V) = s(a, b)) (he₂ : (e₂ : Sym2 V) = s(c, d))
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    {e : G.edgeSet} (heD : Sum.inr e ∈ D) :
    (e : Sym2 V) = s(a, b) ∨ (e : Sym2 V) = s(c, d) ∨
      (e : Sym2 V) = s(a, c) ∨ (e : Sym2 V) = s(a, d) ∨
      (e : Sym2 V) = s(b, c) ∨ (e : Sym2 V) = s(b, d) := by
  by_cases he1 : e = e₁
  · exact Or.inl (he1 ▸ he₁)
  · by_cases he2 : e = e₂
    · exact Or.inr (Or.inl (he2 ▸ he₂))
    · have hnot_1 : ¬ Disjoint ((e₁ : Sym2 V) : Set V) ((e : Sym2 V) : Set V) := fun hd ↦
        he2 (Sum.inr.inj (h₁_uniq (Sum.inr e)
          ⟨heD, (compl_middleGraph_adj_inr_inr_iff G e₁ e).mpr hd⟩))
      have hnot_2 : ¬ Disjoint ((e₂ : Sym2 V) : Set V) ((e : Sym2 V) : Set V) := fun hd ↦
        he1 (Sum.inr.inj (h₂_uniq (Sum.inr e)
          ⟨heD, (compl_middleGraph_adj_inr_inr_iff G e₂ e).mpr hd⟩))
      obtain ⟨x, hx₁, hxe⟩ := Set.not_disjoint_iff.mp hnot_1
      obtain ⟨y, hy₂, hye⟩ := Set.not_disjoint_iff.mp hnot_2
      rw [he₁] at hx₁; rw [he₂] at hy₂
      rcases Sym2.mem_iff.mp hx₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hy₂ with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (edgeSet_val_eq_of_mem_of_mem' hac hxe hye)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (edgeSet_val_eq_of_mem_of_mem' had hxe hye))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (edgeSet_val_eq_of_mem_of_mem' hbc hxe hye)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (edgeSet_val_eq_of_mem_of_mem' hbd hxe hye)))))

private lemma case_ncard_inter_inl_eq_zero [Finite V] [Nonempty V] {G : SimpleGraph V}
    {D : Set (V ⊕ G.edgeSet)} (hD : IsExactDoubleDominatingSet (middleGraph G)ᶜ D)
    (hcard : (D ∩ Set.range Sum.inl).ncard = 0) :
    Nonempty (G ≃g cycleGraph 4) ∧ D = Set.range Sum.inr := by
  classical
  have hinl_notMem : ∀ v : V, Sum.inl v ∉ D := fun v hvD ↦ by
    have hpos : 0 < (D ∩ Set.range Sum.inl).ncard :=
      (Set.ncard_pos).mpr ⟨Sum.inl v, hvD, v, rfl⟩
    omega
  have hD_sub_inr : D ⊆ Set.range Sum.inr := fun x hxD ↦ by
    cases x with
    | inl v => exact absurd hxD (hinl_notMem v)
    | inr e => exact ⟨e, rfl⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨x₁, -, hx₁D⟩ := Set.nonempty_of_ncard_ne_zero
    (by rw [hD.ncard_closedNeighborSet_inter (Sum.inl v₀)]; decide :
      ((middleGraph G)ᶜ.closedNeighborSet (Sum.inl v₀) ∩ D).ncard ≠ 0)
  obtain ⟨e₁, rfl⟩ := hD_sub_inr hx₁D
  obtain ⟨y₂, ⟨hy₂D, hadj_12⟩, huniq₁⟩ := hD.existsUnique_adj_mem hx₁D
  obtain ⟨e₂, rfl⟩ := hD_sub_inr hy₂D
  have hdisj_12 : Disjoint ((e₁ : Sym2 V) : Set V) ((e₂ : Sym2 V) : Set V) :=
    (compl_middleGraph_adj_inr_inr_iff G e₁ e₂).mp hadj_12
  obtain ⟨y₁, ⟨_, _⟩, huniq₂⟩ := hD.existsUnique_adj_mem hy₂D
  have hy₁_eq : Sum.inr e₁ = y₁ := huniq₂ (Sum.inr e₁) ⟨hx₁D, hadj_12.symm⟩
  have huniq₂' : ∀ y, y ∈ D ∧ (middleGraph G)ᶜ.Adj (Sum.inr e₂) y → y = Sum.inr e₁ :=
    fun y hy ↦ (huniq₂ y hy).trans hy₁_eq.symm
  obtain ⟨a, b, hab, eadj_ab, he₁_val⟩ := exists_endpoints e₁
  obtain ⟨c₀, d₀, hcd₀, eadj_cd₀, he₂_val₀⟩ := exists_endpoints e₂
  have hne_end : ∀ {x y : V}, x ∈ (e₁ : Sym2 V) → y ∈ (e₂ : Sym2 V) → x ≠ y :=
    fun hx hy h ↦ Set.disjoint_left.mp hdisj_12 hx (h ▸ hy)
  have hac₀ := hne_end (he₁_val ▸ Sym2.mem_mk_left a b) (he₂_val₀ ▸ Sym2.mem_mk_left c₀ d₀)
  have had₀ := hne_end (he₁_val ▸ Sym2.mem_mk_left a b) (he₂_val₀ ▸ Sym2.mem_mk_right c₀ d₀)
  have hbc₀ := hne_end (he₁_val ▸ Sym2.mem_mk_right a b) (he₂_val₀ ▸ Sym2.mem_mk_left c₀ d₀)
  have hbd₀ := hne_end (he₁_val ▸ Sym2.mem_mk_right a b) (he₂_val₀ ▸ Sym2.mem_mk_right c₀ d₀)
  have hmem_pairs := fun e (heD : Sum.inr e ∈ D) ↦
    edge_sym2_cases_of_disjoint huniq₁ huniq₂' he₁_val he₂_val₀ hac₀ had₀ hbc₀ hbd₀ heD
  have hex_bc_or_bd : ∃ e' : G.edgeSet, Sum.inr e' ∈ D ∧
      ((e' : Sym2 V) = s(b, c₀) ∨ (e' : Sym2 V) = s(b, d₀)) := by
    have hnot_sub : ¬ ((middleGraph G)ᶜ.closedNeighborSet (Sum.inl a) ∩ D ⊆ {Sum.inr e₂}) :=
      fun hsub ↦ by
        have hle := (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_singleton _)
        have hc := hD.ncard_closedNeighborSet_inter (Sum.inl a)
        omega
    obtain ⟨z, ⟨hzN, hzD⟩, hzne⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨e', rfl⟩ := hD_sub_inr hzD
    have ha_not : a ∉ (e' : Sym2 V) :=
      (inr_mem_closedNeighborSet_compl_middleGraph_inl_iff G a e').mp hzN
    refine ⟨e', hzD, ?_⟩
    rcases hmem_pairs e' hzD with h | h | h | h | h | h
    · exact absurd (h ▸ Sym2.mem_mk_left a b) ha_not
    · exact absurd (congrArg Sum.inr (Subtype.ext (h.trans he₂_val₀.symm))) hzne
    · exact absurd (h ▸ Sym2.mem_mk_left a c₀) ha_not
    · exact absurd (h ▸ Sym2.mem_mk_left a d₀) ha_not
    · exact Or.inl h
    · exact Or.inr h
  have hex_orient : ∃ c d : V, c ≠ d ∧ G.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
      (e₂ : Sym2 V) = s(c, d) ∧ ∃ e_bc : G.edgeSet, Sum.inr e_bc ∈ D ∧
        (e_bc : Sym2 V) = s(b, c) := by
    obtain ⟨e', he'D, hor⟩ := hex_bc_or_bd
    rcases hor with hbc | hbd
    · exact ⟨c₀, d₀, hcd₀, eadj_cd₀, hac₀, had₀, hbc₀, hbd₀, he₂_val₀, e', he'D, hbc⟩
    · exact ⟨d₀, c₀, hcd₀.symm, eadj_cd₀.symm, had₀, hac₀, hbd₀, hbc₀,
        he₂_val₀.trans Sym2.eq_swap, e', he'D, hbd⟩
  obtain ⟨c, d, hcd, eadj_cd, hac, had, hbc, hbd, he₂_val, e_bc, he_bcD, he_bc_val⟩ := hex_orient
  have hmem_pairs_cd := fun e (heD : Sum.inr e ∈ D) ↦
    edge_sym2_cases_of_disjoint huniq₁ huniq₂' he₁_val he₂_val hac had hbc hbd heD
  have eadj_bc : G.Adj b c := by
    have h := e_bc.2; rw [he_bc_val, mem_edgeSet] at h; exact h
  obtain ⟨y_ad, ⟨hy_adD, hadj_bc_ad⟩, -⟩ := hD.existsUnique_adj_mem he_bcD
  obtain ⟨e_ad, rfl⟩ := hD_sub_inr hy_adD
  have hdisj_bc_ad : Disjoint ((e_bc : Sym2 V) : Set V) ((e_ad : Sym2 V) : Set V) :=
    (compl_middleGraph_adj_inr_inr_iff G e_bc e_ad).mp hadj_bc_ad
  have hb_not_ad : b ∉ (e_ad : Sym2 V) :=
    Set.disjoint_left.mp hdisj_bc_ad (he_bc_val ▸ Sym2.mem_mk_left b c)
  have hc_not_ad : c ∉ (e_ad : Sym2 V) :=
    Set.disjoint_left.mp hdisj_bc_ad (he_bc_val ▸ Sym2.mem_mk_right b c)
  have he_ad_val : (e_ad : Sym2 V) = s(a, d) := by
    rcases hmem_pairs_cd e_ad hy_adD with h | h | h | h | h | h
    · exact absurd (h ▸ Sym2.mem_mk_right a b) hb_not_ad
    · exact absurd (h ▸ Sym2.mem_mk_left c d) hc_not_ad
    · exact absurd (h ▸ Sym2.mem_mk_right a c) hc_not_ad
    · exact h
    · exact absurd (h ▸ Sym2.mem_mk_left b c) hb_not_ad
    · exact absurd (h ▸ Sym2.mem_mk_left b d) hb_not_ad
  have eadj_da : G.Adj d a := by
    have h := e_ad.2; rw [he_ad_val, Sym2.eq_swap, mem_edgeSet] at h; exact h
  have hfour_sub : ({Sum.inr e₁, Sum.inr e_bc, Sum.inr e₂, Sum.inr e_ad} :
      Set (V ⊕ G.edgeSet)) ⊆ D := by
    rintro z (rfl | rfl | rfl | rfl) <;> assumption
  have hne_1_bc := sum_inr_ne_of_sym2_eq he₁_val he_bc_val hab hac
  have hne_1_2 := sum_inr_ne_of_sym2_eq he₁_val he₂_val hac had
  have hne_1_ad := sum_inr_ne_of_sym2_eq (he₁_val.trans Sym2.eq_swap) he_ad_val hab.symm hbd
  have hne_bc_2 := sum_inr_ne_of_sym2_eq he_bc_val he₂_val hbc hbd
  have hne_bc_ad := sum_inr_ne_of_sym2_eq he_bc_val he_ad_val hab.symm hbd
  have hne_2_ad := sum_inr_ne_of_sym2_eq he₂_val he_ad_val hac.symm hcd
  have hD_eq_four : D = {Sum.inr e₁, Sum.inr e_bc, Sum.inr e₂, Sum.inr e_ad} := by
    ext z
    refine ⟨fun hzD ↦ ?_, fun hz ↦ hfour_sub hz⟩
    obtain ⟨e, rfl⟩ := hD_sub_inr hzD
    rcases hmem_pairs_cd e hzD with h | h | h | h | h | h
    · exact Or.inl (congrArg Sum.inr (Subtype.ext (h.trans he₁_val.symm)))
    · exact Or.inr (Or.inr (Or.inl (congrArg Sum.inr (Subtype.ext (h.trans he₂_val.symm)))))
    · exact False.elim (false_of_three_inr_mem_closedNeighborSet_inl hD hy₂D hy_adD hzD
        (he₂_val ▸ notMem_sym2_of_ne hbc hbd)
        (he_ad_val ▸ notMem_sym2_of_ne hab.symm hbd)
        (h ▸ notMem_sym2_of_ne hab.symm hbc) hne_2_ad
        (sum_inr_ne_of_sym2_eq (he₂_val.trans Sym2.eq_swap) h had.symm hcd.symm)
        (sum_inr_ne_of_sym2_eq (he_ad_val.trans Sym2.eq_swap) h had.symm hcd.symm))
    · exact Or.inr (Or.inr (Or.inr (congrArg Sum.inr (Subtype.ext (h.trans he_ad_val.symm)))))
    · exact Or.inr (Or.inl (congrArg Sum.inr (Subtype.ext (h.trans he_bc_val.symm))))
    · exact False.elim (false_of_three_inr_mem_closedNeighborSet_inl hD hy₂D he_bcD hzD
        (he₂_val ▸ notMem_sym2_of_ne hac had)
        (he_bc_val ▸ notMem_sym2_of_ne hab hac)
        (h ▸ notMem_sym2_of_ne hab had) hne_bc_2.symm
        (sum_inr_ne_of_sym2_eq he₂_val h hbc.symm hcd)
        (sum_inr_ne_of_sym2_eq (he_bc_val.trans Sym2.eq_swap) h hbc.symm hcd))
  have huniv : ∀ v : V, v = a ∨ v = b ∨ v = c ∨ v = d := fun v ↦ by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hva, hvb, hvc, hvd⟩
    have hsub4 : ({Sum.inr e₁, Sum.inr e_bc, Sum.inr e₂, Sum.inr e_ad} : Set (V ⊕ G.edgeSet)) ⊆
        (middleGraph G)ᶜ.closedNeighborSet (Sum.inl v) ∩ D := by
      rintro z (rfl | rfl | rfl | rfl)
      · exact ⟨(inr_mem_closedNeighborSet_compl_middleGraph_inl_iff G v e₁).mpr
          (he₁_val ▸ notMem_sym2_of_ne hva hvb), hx₁D⟩
      · exact ⟨(inr_mem_closedNeighborSet_compl_middleGraph_inl_iff G v e_bc).mpr
          (he_bc_val ▸ notMem_sym2_of_ne hvb hvc), he_bcD⟩
      · exact ⟨(inr_mem_closedNeighborSet_compl_middleGraph_inl_iff G v e₂).mpr
          (he₂_val ▸ notMem_sym2_of_ne hvc hvd), hy₂D⟩
      · exact ⟨(inr_mem_closedNeighborSet_compl_middleGraph_inl_iff G v e_ad).mpr
          (he_ad_val ▸ notMem_sym2_of_ne hva hvd), hy_adD⟩
    have hcard4 :
        ({Sum.inr e₁, Sum.inr e_bc, Sum.inr e₂, Sum.inr e_ad} : Set (V ⊕ G.edgeSet)).ncard =
          4 := by
      rw [Set.ncard_insert_of_notMem (by simp [hne_1_bc, hne_1_2, hne_1_ad]),
        Set.ncard_insert_of_notMem (by simp [hne_bc_2, hne_bc_ad]), Set.ncard_pair hne_2_ad]
    have hle := (Set.ncard_le_ncard hsub4).trans_eq
      (hD.ncard_closedNeighborSet_inter (Sum.inl v))
    omega
  have nadj_ac : ¬ G.Adj a c :=
    not_adj_of_cycle_edges hD hD_eq_four.subset hab.symm hbc had.symm hcd.symm
      he₁_val (he_bc_val.trans Sym2.eq_swap) he₂_val he_ad_val
  have nadj_bd : ¬ G.Adj b d :=
    not_adj_of_cycle_edges hD
      (fun z hz ↦ by rw [hD_eq_four] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp)
      hab had hbc.symm hcd (he₁_val.trans Sym2.eq_swap) (he_ad_val.trans Sym2.eq_swap)
      (he₂_val.trans Sym2.eq_swap) he_bc_val
  have hD_eq_range : D = Set.range Sum.inr := by
    refine Set.Subset.antisymm hD_sub_inr ?_
    rintro _ ⟨e, rfl⟩
    rw [hD_eq_four]
    obtain ⟨x, y, _, hadj_xy, he_xy⟩ := exists_endpoints e
    have hor : (e : Sym2 V) = s(a, b) ∨ (e : Sym2 V) = s(b, c) ∨
        (e : Sym2 V) = s(c, d) ∨ (e : Sym2 V) = s(a, d) := by
      rcases huniv x with rfl | rfl | rfl | rfl <;>
        rcases huniv y with rfl | rfl | rfl | rfl
      all_goals
        first
        | exact absurd hadj_xy G.irrefl
        | exact absurd hadj_xy nadj_ac
        | exact absurd hadj_xy.symm nadj_ac
        | exact absurd hadj_xy nadj_bd
        | exact absurd hadj_xy.symm nadj_bd
        | (rw [he_xy]; simp [Sym2.eq_swap])
    rcases hor with h | h | h | h
    · exact Or.inl (congrArg Sum.inr (Subtype.ext (h.trans he₁_val.symm)))
    · exact Or.inr (Or.inl (congrArg Sum.inr (Subtype.ext (h.trans he_bc_val.symm))))
    · exact Or.inr (Or.inr (Or.inl (congrArg Sum.inr (Subtype.ext (h.trans he₂_val.symm)))))
    · exact Or.inr (Or.inr (Or.inr (congrArg Sum.inr (Subtype.ext (h.trans he_ad_val.symm)))))
  exact ⟨⟨fourCycleIsoOfData hab hac had hbc hbd hcd huniv eadj_ab eadj_bc eadj_cd eadj_da
    nadj_ac nadj_bd⟩, hD_eq_range⟩

end ThreeCaseAnalysis

/-! ### 4. Main Characterization Theorems for $\overline{M(G)}$ -/

section MainTheorems

variable {V : Type*}

/-- A vertex subset `D` is an exact doubly dominating set of the complement middle graph
$\overline{M(G)}$ (`(middleGraph G)ᶜ`) of a finite nonempty graph `G` if and only if either `D`
consists of two distinct isolated vertices of `G` (`{Sum.inl u, Sum.inl v}`), or `G` is isomorphic
to the $4$-cycle $C_4$ (`cycleGraph 4`) and `D = Set.range Sum.inr`
(corresponding to $E(C_4)$). -/
theorem isExactDoubleDominatingSet_compl_middleGraph_iff [Finite V] [Nonempty V]
    {G : SimpleGraph V} {D : Set (V ⊕ G.edgeSet)} :
    IsExactDoubleDominatingSet (middleGraph G)ᶜ D ↔
      (∃ u v : V, u ≠ v ∧ G.IsIsolated u ∧ G.IsIsolated v ∧ D = {Sum.inl u, Sum.inl v}) ∨
        (Nonempty (G ≃g cycleGraph 4) ∧ D = Set.range Sum.inr) := by
  refine ⟨fun hD ↦ ?_, ?_⟩
  · have hle : (D ∩ Set.range Sum.inl).ncard ≤ 2 :=
      hD.ncard_inter_le_two_of_isClique (isClique_range_inl_compl_middleGraph G)
    have hcases : (D ∩ Set.range Sum.inl).ncard = 2 ∨
        (D ∩ Set.range Sum.inl).ncard = 1 ∨ (D ∩ Set.range Sum.inl).ncard = 0 := by omega
    rcases hcases with h2 | h1 | h0
    · exact Or.inl (case_ncard_inter_inl_eq_two hD h2)
    · exact absurd (case_ncard_inter_inl_eq_one hD h1) False.elim
    · exact Or.inr (case_ncard_inter_inl_eq_zero hD h0)
  · rintro (⟨u, v, huv, hu, hv, rfl⟩ | ⟨⟨f⟩, rfl⟩)
    · exact isExactDoubleDominatingSet_compl_pair_of_isIsolated
        (Sum.inl_injective.ne huv)
        ((isIsolated_middleGraph_inl_iff G u).mpr hu)
        ((isIsolated_middleGraph_inl_iff G v).mpr hv)
    · exact isExactDoubleDominatingSet_compl_middleGraph_of_iso_cycleGraph_four f

/-- The complement middle graph $\overline{M(G)}$ (`(middleGraph G)ᶜ`) of a finite nonempty graph
`G` admits an exact doubly dominating set if and only if `G` contains at least two distinct
isolated vertices or `G` is isomorphic to $C_4$ (`cycleGraph 4`). -/
theorem exists_isExactDoubleDominatingSet_compl_middleGraph_iff [Finite V] [Nonempty V]
    {G : SimpleGraph V} :
    (∃ D, IsExactDoubleDominatingSet (middleGraph G)ᶜ D) ↔
      (∃ u v : V, u ≠ v ∧ G.IsIsolated u ∧ G.IsIsolated v) ∨ Nonempty (G ≃g cycleGraph 4) := by
  refine ⟨fun ⟨D, hD⟩ ↦ ?_, ?_⟩
  · rcases isExactDoubleDominatingSet_compl_middleGraph_iff.mp hD with
      ⟨u, v, huv, hu, hv, -⟩ | ⟨hiso, -⟩
    · exact Or.inl ⟨u, v, huv, hu, hv⟩
    · exact Or.inr hiso
  · rintro (⟨u, v, huv, hu, hv⟩ | hiso)
    · exact ⟨{Sum.inl u, Sum.inl v},
        isExactDoubleDominatingSet_compl_middleGraph_iff.mpr (Or.inl ⟨u, v, huv, hu, hv, rfl⟩)⟩
    · exact ⟨Set.range Sum.inr,
        isExactDoubleDominatingSet_compl_middleGraph_iff.mpr (Or.inr ⟨hiso, rfl⟩)⟩

end MainTheorems

/-! ### 5. Concrete Witnesses -/

section Witnesses

private lemma isIsolated_edge_fin_four_iff' (v : Fin 4) :
    (edge (0 : Fin 4) 1).IsIsolated v ↔ v = 2 ∨ v = 3 := by
  refine ⟨fun h ↦ ?_, fun h w ↦ ?_⟩
  · fin_cases v
    · exact absurd ((edge_adj (0 : Fin 4) 1 0 1).mpr ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩) (h 1)
    · exact absurd ((edge_adj (0 : Fin 4) 1 1 0).mpr ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩) (h 0)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases h with rfl | rfl <;> fin_cases w <;> simp [edge_adj]

/-- Positive witness: for `edge (0 : Fin 4) 1` (one edge `{0, 1}` and two isolated vertices
`2, 3`), `{Sum.inl 2, Sum.inl 3}` is an exact doubly dominating set of
`(middleGraph (edge (0 : Fin 4) 1))ᶜ`. -/
theorem isExactDoubleDominatingSet_compl_middleGraph_edge :
    IsExactDoubleDominatingSet (middleGraph (edge (0 : Fin 4) 1))ᶜ {Sum.inl 2, Sum.inl 3} :=
  isExactDoubleDominatingSet_compl_middleGraph_iff.mpr
    (Or.inl ⟨2, 3, by decide, (isIsolated_edge_fin_four_iff' 2).mpr (Or.inl rfl),
      (isIsolated_edge_fin_four_iff' 3).mpr (Or.inr rfl), rfl⟩)

/-- Negative witness: since `pathGraph 3` has neither two isolated vertices nor $4$ vertices,
`(middleGraph (pathGraph 3))ᶜ` admits no exact doubly dominating set. -/
theorem not_exists_isExactDoubleDominatingSet_compl_middleGraph_pathGraph_three :
    ¬ ∃ D, IsExactDoubleDominatingSet (middleGraph (pathGraph 3))ᶜ D := by
  rw [exists_isExactDoubleDominatingSet_compl_middleGraph_iff]
  rintro (⟨u, -, -, hu, -⟩ | ⟨⟨f⟩⟩)
  · fin_cases u
    · exact hu 1 (by decide)
    · exact hu 0 (by decide)
    · exact hu 1 (by decide)
  · have hcard := Fintype.card_congr f.toEquiv
    simp at hcard

end Witnesses

end Papers.arxiv_2408_05783
