module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dania Mezher, Moussa Daamouch, "A note on
   the second neighborhood problem for $k$-anti-transitive and $m$-free digraphs",
   arXiv:2405.17797, https://arxiv.org/abs/2405.17797. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17797.RequisiteResults

import Papers.arxiv_2405_17797.SmallAntiTransitiveBase

/-!
# Five-Vertex Induced Out-Neighborhood Path Case for `6`-Anti-Transitive Digraphs

This auxiliary module proves `SmallAntiTransitive.hasSeymour_k6_len5`, establishing the existence
of a Seymour vertex in a `6`-anti-transitive oriented graph with minimum out-degree at least `7`
whenever a longest directed path in `D[N^+(v)]` at a minimum out-degree vertex `v` has five
vertices (arc length `4`).

## Main declarations

- `SmallAntiTransitive.hasSeymour_k6_len5`

## Source correspondence

- `main.tex` (Section 1 and Section 3 opening, citing Hassan et al.
  2021 for `k = 6` in the `δ^+ ≥ 7` regime).
-/

public section

namespace Papers.arxiv_2405_17797

namespace SmallAntiTransitive

variable {V : Type*}

private lemma k6_len5_cycle [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hδ : 7 ≤ D.minOutDegree) (hant : IsKAntiTransitive D 6) {v r₀ r₁ r₂ r₃ r₄ : V}
    (hv : D.outDegree v = D.minOutDegree) (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hr₀ : r₀ ∈ D.outNeighborSet v) (hr₁ : r₁ ∈ D.outNeighborSet v) (hr₂ : r₂ ∈ D.outNeighborSet v)
    (hr₃ : r₃ ∈ D.outNeighborSet v) (hr₄ : r₄ ∈ D.outNeighborSet v)
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h03 : r₀ ≠ r₃) (h04 : r₀ ≠ r₄) (h12 : r₁ ≠ r₂)
    (h13 : r₁ ≠ r₃) (h14 : r₁ ≠ r₄) (h23 : r₂ ≠ r₃) (h24 : r₂ ≠ r₄) (h34 : r₃ ≠ r₄)
    (ha01 : D.Adj r₀ r₁) (ha12 : D.Adj r₁ r₂) (ha23 : D.Adj r₂ r₃) (ha34 : D.Adj r₃ r₄)
    (ha40 : D.Adj r₄ r₀) (hmax5 : ∀ Q : List (D.outNeighborSet v),
      (D.induce (D.outNeighborSet v)).IsDirectedPath Q → Q.length ≤ 5) : HasSeymourVertex D := by
  let R := D.outNeighborSet v
  let C : List R := [⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, ⟨r₃, hr₃⟩, ⟨r₄, hr₄⟩]
  have hC : (D.induce R).IsDirectedCycle C :=
    ⟨by simp [C], by simp [C, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34],
      by simp [C, List.isChain_cons_cons, Digraph.induce_adj, ha01, ha12, ha23, ha34],
      Digraph.induce_adj.mpr (by simpa [C] using ha40)⟩
  have hmem : ∀ x ∈ C, ∀ w ∈ outNeighborIn D R x.1,
      w = r₀ ∨ w = r₁ ∨ w = r₂ ∨ w = r₃ ∨ w = r₄ := fun x hx w ⟨hxw, hwR⟩ ↦ by
    simpa [C, Subtype.ext_iff] using mem_cycle_of_longest_isDirectedPath_adj (P := C) hmax5 hC rfl
      hx (w := ⟨w, hwR⟩) (Digraph.induce_adj.mpr hxw)
  have hsub0 : outNeighborIn D R r₀ ⊆ {r₁, r₂, r₃} := fun w hw ↦ by
    rcases hmem ⟨r₀, hr₀⟩ (by simp [C]) w hw with h | h | h | h | h
    · exact absurd (h ▸ hw.1) (hD.isLoopless.not_adj_self _)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd (h ▸ hw.1) (hD ha40)
  have hsub1 : outNeighborIn D R r₁ ⊆ {r₂, r₃, r₄} := fun w hw ↦ by
    rcases hmem ⟨r₁, hr₁⟩ (by simp [C]) w hw with h | h | h | h | h
    · exact absurd (h ▸ hw.1) (hD ha01)
    · exact absurd (h ▸ hw.1) (hD.isLoopless.not_adj_self _)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hsub2 : outNeighborIn D R r₂ ⊆ {r₃, r₄, r₀} := fun w hw ↦ by
    rcases hmem ⟨r₂, hr₂⟩ (by simp [C]) w hw with h | h | h | h | h
    · exact Or.inr (Or.inr h)
    · exact absurd (h ▸ hw.1) (hD ha12)
    · exact absurd (h ▸ hw.1) (hD.isLoopless.not_adj_self _)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hsub4 : outNeighborIn D R r₄ ⊆ {r₀, r₁, r₂} := fun w hw ↦ by
    rcases hmem ⟨r₄, hr₄⟩ (by simp [C]) w hw with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd (h ▸ hw.1) (hD ha34)
    · exact absurd (h ▸ hw.1) (hD.isLoopless.not_adj_self _)
  have hrot : ∃ a₀ a₁ a₂ a₃ a₄ : V, a₀ ∈ R ∧ a₁ ∈ R ∧ a₂ ∈ R ∧ a₃ ∈ R ∧ a₄ ∈ R ∧
      a₀ ≠ a₁ ∧ a₀ ≠ a₂ ∧ a₀ ≠ a₃ ∧ a₀ ≠ a₄ ∧ a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧
      a₂ ≠ a₃ ∧ a₂ ≠ a₄ ∧ a₃ ≠ a₄ ∧ D.Adj a₀ a₁ ∧ D.Adj a₁ a₂ ∧ D.Adj a₂ a₃ ∧ D.Adj a₃ a₄ ∧
      D.Adj a₄ a₀ ∧ outDegreeIn D R a₁ ≤ 3 ∧ outDegreeIn D R a₃ ≤ 3 ∧ outDegreeIn D R a₄ ≤ 2 ∧
      outNeighborIn D R a₄ ⊆ {a₀, a₁, a₂} ∧ (¬ D.Adj a₄ a₁ ∨ ¬ D.Adj a₄ a₂) := by
    by_cases h02c : D.Adj r₀ r₂
    · exact ⟨r₃, r₄, r₀, r₁, r₂, hr₃, hr₄, hr₀, hr₁, hr₂,
        h34, h03.symm, h13.symm, h23.symm, h04.symm, h14.symm, h24.symm, h01, h02, h12,
        ha34, ha40, ha01, ha12, ha23, outDegreeIn_le_three_of_subset_triple h01 h02 h12 hsub4,
        outDegreeIn_le_three_of_subset_triple h23 h24 h34 hsub1,
        outDegreeIn_le_two_of_subset_pair h34 fun w hw ↦ (hsub2 hw).elim Or.inl fun h ↦
          h.elim Or.inr fun h0 ↦ absurd (h0 ▸ hw.1) (hD h02c), hsub2, Or.inr (hD h02c)⟩
    · exact ⟨r₁, r₂, r₃, r₄, r₀, hr₁, hr₂, hr₃, hr₄, hr₀,
        h12, h13, h14, h01.symm, h23, h24, h02.symm, h34, h03.symm, h04.symm,
        ha12, ha23, ha34, ha40, ha01,
        outDegreeIn_le_three_of_subset_triple h34 h03.symm h04.symm hsub2,
        outDegreeIn_le_three_of_subset_triple h01 h02 h12 hsub4,
        outDegreeIn_le_two_of_subset_pair h13 fun w hw ↦ (hsub0 hw).elim Or.inl fun h ↦
          h.elim (fun h2 ↦ absurd (h2 ▸ hw.1) h02c) Or.inr, hsub0, Or.inl h02c⟩
  obtain ⟨a₀, a₁, a₂, a₃, a₄, ha₀, ha₁, ha₂, ha₃, ha₄,
    ha01', ha02', ha03', ha04', ha12', ha13', ha14', ha23', ha24', ha34',
    haa01, haa12, haa23, _, haa40, hd1, hd3, hd4, hsub_a₄, hmiss⟩ := hrot
  have ha₄_deg := outDegree_le_minOutDegree_sub_one_add_outDegreeIn hD hvv ha₄
  have hcommon := le_ncard_commonOutCompl_three hD hv hvv ha₁ ha₃ ha₄
  obtain ⟨z₁, ⟨hz₁₁, hz₁₃⟩, hz₁₄⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 <
    (outNeighborCompl D R a₁ ∩ outNeighborCompl D R a₃ ∩ outNeighborCompl D R a₄).ncard by
    dsimp only [R] at hd1 hd3 hd4 ⊢; omega)
  have hz₁X : z₁ ∈ D.secondOutNeighborSet v :=
    outNeighborCompl_subset_secondOutNeighborSet hD ha₄ hz₁₄
  have hva₄ : D.Adj v a₄ := ha₄; have ha1z : D.Adj a₁ z₁ := hz₁₁.1
  have ha3z : D.Adj a₃ z₁ := hz₁₃.1; have ha4z : D.Adj a₄ z₁ := hz₁₄.1
  have hnot_z₁a₂ : ¬ D.Adj z₁ a₂ := fun hz₁a₂ ↦
    not_adj_v_split7 hD hant (A := [a₄, a₀, a₁]) (Z := [z₁]) (B := [a₂, a₃])
      ⟨ha₄, ha₀, ha₁⟩ ⟨ha₂, ha₃⟩ hz₁X
      (by simp [ha04'.symm, ha14'.symm, ha24'.symm, ha34'.symm,
        ha01', ha02', ha03', ha12', ha13', ha23']) (by simp) (by simp [List.isChain_cons_cons, *])
      ha₃
  have hz₁_zero : outDegreeIn D (D.outNeighborSet a₄) z₁ = 0 := by
    refine outDegreeIn_eq_zero_of_forall_not_adj fun w hw ↦ ?_
    by_cases hwR : w ∈ R
    · rcases hsub_a₄ ⟨hw, hwR⟩ with hwa₀ | rfl | rfl
      · rw [hwa₀]; intro hz₁a₀
        exact not_adj_v_split7 hD hant (A := [a₄]) (Z := [z₁]) (B := [a₀, a₁, a₂, a₃])
          ha₄ ⟨ha₀, ha₁, ha₂, ha₃⟩ hz₁X
          (by simp [ha04'.symm, ha14'.symm, ha24'.symm, ha34'.symm,
            ha01', ha02', ha03', ha12', ha13', ha23']) (by simp)
          (by simp [List.isChain_cons_cons, *]) ha₃
      · exact hD hz₁₁.1
      · exact hnot_z₁a₂
    · intro hz₁w
      have hwX : w ∈ D.secondOutNeighborSet v :=
        outNeighborCompl_subset_secondOutNeighborSet hD ha₄ ⟨hw, hwR⟩
      exact not_adj_RX7 hD hant (A := [a₄, a₀, a₁, a₂, a₃]) (Z := [z₁, w])
        ⟨ha₄, ha₀, ha₁, ha₂, ha₃⟩ ⟨hz₁X, hwX⟩
        (by simp [ha04'.symm, ha14'.symm, ha24'.symm, ha34'.symm,
          ha01', ha02', ha03', ha12', ha13', ha23'])
        (by simp [hD.isLoopless.ne_of_adj hz₁w]) (by simp [List.isChain_cons_cons, *]) hw
  dsimp only [R] at hd4
  rcases hmiss with hna41 | hna42
  · exact ⟨a₄, seymour_of_one hD (by omega) hz₁₄.1
      ((mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨a₀, haa40, haa01⟩, hna41⟩)
      (hD hz₁₁.1)⟩
  · by_cases ha41 : D.Adj a₄ a₁
    · exact ⟨a₄, seymour_of_one hD (by omega) hz₁₄.1
        ((mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨a₁, ha41, haa12⟩, hna42⟩)
        hnot_z₁a₂⟩
    · exact ⟨a₄, seymour_of_one hD (by omega) hz₁₄.1
        ((mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨a₀, haa40, haa01⟩, ha41⟩)
        (hD hz₁₁.1)⟩

private lemma k6_len5_claim2_adj1 [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hδ : 7 ≤ D.minOutDegree) (hant : IsKAntiTransitive D 6) {v r₁ r₂ r₃ x₄ x₅ : V}
    (hv : D.outDegree v = D.minOutDegree) (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hr₁ : r₁ ∈ D.outNeighborSet v) (hr₂ : r₂ ∈ D.outNeighborSet v) (hr₃ : r₃ ∈ D.outNeighborSet v)
    (hx₄ : x₄ ∈ D.outNeighborSet v) (hx₅ : x₅ ∈ D.outNeighborSet v)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) (h41 : x₄ ≠ r₁) (h42 : x₄ ≠ r₂)
    (h43 : x₄ ≠ r₃) (h51 : x₅ ≠ r₁) (h52 : x₅ ≠ r₂) (h53 : x₅ ≠ r₃) (h45 : x₄ ≠ x₅)
    (ha12 : D.Adj r₁ r₂) (ha23 : D.Adj r₂ r₃) (ha34 : D.Adj r₃ x₄) (ha35 : D.Adj r₃ x₅)
    (ha41 : D.Adj x₄ r₁) (hsub4 : outNeighborIn D (D.outNeighborSet v) x₄ ⊆ {r₁, r₂})
    (hsub5 : outNeighborIn D (D.outNeighborSet v) x₅ ⊆ {r₁, r₂}) : HasSeymourVertex D := by
  let R := D.outNeighborSet v
  have hd4 : outDegreeIn D R x₄ ≤ 2 := outDegreeIn_le_two_of_subset_pair h12 hsub4
  have hd5 : outDegreeIn D R x₅ ≤ 2 := outDegreeIn_le_two_of_subset_pair h12 hsub5
  have hx₄_deg := outDegree_le_minOutDegree_sub_one_add_outDegreeIn hD hvv hx₄
  have hcommon := le_ncard_commonOutCompl_two hD hv hvv hx₄ hx₅
  obtain ⟨z₁, hz₁₄, hz₁₅⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 <
    (outNeighborCompl D R x₄ ∩ outNeighborCompl D R x₅).ncard by dsimp only [R] at hd4 hd5 ⊢; omega)
  have hz₁X : z₁ ∈ D.secondOutNeighborSet v :=
    outNeighborCompl_subset_secondOutNeighborSet hD hx₄ hz₁₄
  have hvx₅ : D.Adj v x₅ := hx₅; have ha5z : D.Adj x₅ z₁ := hz₁₅.1
  have hnz1 : ¬ D.Adj z₁ r₁ := fun h ↦
    not_adj_v_split7 hD hant (A := [x₅]) (Z := [z₁]) (B := [r₁, r₂, r₃, x₄])
      hx₅ ⟨hr₁, hr₂, hr₃, hx₄⟩ hz₁X
      (by simp [h51, h52, h53, h45.symm, h12, h13, h41.symm, h23, h42.symm, h43.symm])
      (by simp) (by simp [List.isChain_cons_cons, *]) hx₄
  have hnz2 : ¬ D.Adj z₁ r₂ := fun h ↦
    not_adj_v_split7 hD hant (A := [x₅]) (Z := [z₁]) (B := [r₂, r₃, x₄, r₁])
      hx₅ ⟨hr₂, hr₃, hx₄, hr₁⟩ hz₁X
      (by simp [h52, h53, h45.symm, h51, h23, h42.symm, h12.symm, h43.symm, h13.symm, h41])
      (by simp) (by simp [List.isChain_cons_cons, *]) hr₁
  have hnz3 : ¬ D.Adj z₁ r₃ := fun h ↦
    not_adj_v_split7 hD hant (A := [x₅]) (Z := [z₁]) (B := [r₃, x₄, r₁, r₂])
      hx₅ ⟨hr₃, hx₄, hr₁, hr₂⟩ hz₁X
      (by simp [h53, h45.symm, h51, h52, h43.symm, h13.symm, h23.symm, h41, h42, h12])
      (by simp) (by simp [List.isChain_cons_cons, *]) hr₂
  have hz₁_zero : outDegreeIn D (D.outNeighborSet x₄) z₁ = 0 := by
    refine outDegreeIn_eq_zero_of_forall_not_adj fun w hw ↦ ?_
    by_cases hwR : w ∈ R
    · rcases hsub4 ⟨hw, hwR⟩ with rfl | rfl
      · exact hnz1
      · exact hnz2
    · intro hz₁w
      have hwX : w ∈ D.secondOutNeighborSet v :=
        outNeighborCompl_subset_secondOutNeighborSet hD hx₄ ⟨hw, hwR⟩
      exact not_adj_RX7 hD hant (A := [x₄, r₁, r₂, r₃, x₅]) (Z := [z₁, w])
        ⟨hx₄, hr₁, hr₂, hr₃, hx₅⟩ ⟨hz₁X, hwX⟩
        (by simp [h41, h42, h43, h45, h12, h13, h51.symm, h23, h52.symm, h53.symm])
        (by simp [hD.isLoopless.ne_of_adj hz₁w]) (by simp [List.isChain_cons_cons, *]) hw
  dsimp only [R] at hd4
  by_cases ha42 : D.Adj x₄ r₂
  · exact ⟨x₄, seymour_of_one hD (by omega) hz₁₄.1
      ((mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨r₂, ha42, ha23⟩, hD ha34⟩)
      hnz3⟩
  · exact ⟨x₄, seymour_of_one hD (by omega) hz₁₄.1
      ((mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨r₁, ha41, ha12⟩, ha42⟩)
      hnz2⟩

private lemma k6_len5_claim2 [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hδ : 7 ≤ D.minOutDegree) (hant : IsKAntiTransitive D 6) {v : V}
    (hv : D.outDegree v = D.minOutDegree) (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hnosink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    {x₀ x₁ x₂ x₃ x₄ : D.outNeighborSet v}
    (h01 : x₀.1 ≠ x₁.1) (h02 : x₀.1 ≠ x₂.1) (h03 : x₀.1 ≠ x₃.1) (h04 : x₀.1 ≠ x₄.1)
    (h12 : x₁.1 ≠ x₂.1) (h13 : x₁.1 ≠ x₃.1) (h14 : x₁.1 ≠ x₄.1)
    (h23 : x₂.1 ≠ x₃.1) (h24 : x₂.1 ≠ x₄.1) (h34 : x₃.1 ≠ x₄.1)
    (ha01 : D.Adj x₀.1 x₁.1) (ha12 : D.Adj x₁.1 x₂.1)
    (ha23 : D.Adj x₂.1 x₃.1) (ha34 : D.Adj x₃.1 x₄.1)
    (hsub4 : outNeighborIn D (D.outNeighborSet v) x₄.1 ⊆ {x₁.1, x₂.1})
    (hmax5 : ∀ Q : List (D.outNeighborSet v),
      (D.induce (D.outNeighborSet v)).IsDirectedPath Q → Q.length ≤ 5)
    {r₅ : V} (hr₅ : r₅ ∈ D.outNeighborSet v)
    (h50 : r₅ ≠ x₀.1) (h51 : r₅ ≠ x₁.1) (h52 : r₅ ≠ x₂.1) (h53 : r₅ ≠ x₃.1) (h54 : r₅ ≠ x₄.1)
    (ha35 : D.Adj x₃.1 r₅) : HasSeymourVertex D := by
  let R := D.outNeighborSet v; let X := D.secondOutNeighborSet v
  have hsub5 : outNeighborIn D R r₅ ⊆ {x₁.1, x₂.1} := by
    intro w ⟨h5w, hwR⟩
    have h5w' : D.Adj r₅ w := h5w
    have hm : w = x₀.1 ∨ w = x₁.1 ∨ w = x₂.1 ∨ w = x₃.1 ∨ w = r₅ := by
      by_contra hnot; push Not at hnot
      have hQle := hmax5 [x₀, x₁, x₂, x₃, ⟨r₅, hr₅⟩, ⟨w, hwR⟩] ⟨by simp, by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, not_false_eq_true, and_true, or_false, Subtype.ext_iff]
        exact ⟨⟨h01, h02, h03, h50.symm, Ne.symm hnot.1⟩,
          ⟨h12, h13, h51.symm, Ne.symm hnot.2.1⟩, ⟨h23, h52.symm, Ne.symm hnot.2.2.1⟩,
          ⟨h53.symm, Ne.symm hnot.2.2.2.1⟩, Ne.symm hnot.2.2.2.2⟩,
        by simp [List.isChain_cons_cons, Digraph.induce_adj, ha01, ha12, ha23, ha35, h5w']⟩
      simp at hQle
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hQle := hmax5 [⟨r₅, hr₅⟩, x₀, x₁, x₂, x₃, x₄] ⟨by simp, by
        simp [Subtype.ext_iff, h50, h51, h52, h53, h54, h01, h02, h03, h04,
          h12, h13, h14, h23, h24, h34],
        by simp [List.isChain_cons_cons, Digraph.induce_adj, h5w', ha01, ha12, ha23, ha34]⟩
      simp at hQle
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd h5w (hD ha35)
    · exact absurd h5w (hD.isLoopless.not_adj_self _)
  by_cases ha41 : D.Adj x₄.1 x₁.1
  · exact k6_len5_claim2_adj1 hD hδ hant hv hvv x₁.2 x₂.2 x₃.2 x₄.2 hr₅ h12 h13 h23
      h14.symm h24.symm h34.symm h51 h52 h53 h54.symm ha12 ha23 ha34 ha35 ha41 hsub4 hsub5
  · by_cases ha51 : D.Adj r₅ x₁.1
    · exact k6_len5_claim2_adj1 hD hδ hant hv hvv x₁.2 x₂.2 x₃.2 hr₅ x₄.2 h12 h13 h23
        h51 h52 h53 h14.symm h24.symm h34.symm h54 ha12 ha23 ha35 ha34 ha51 hsub5 hsub4
    · have hsub4_2 : outNeighborIn D R x₄.1 ⊆ {x₂.1} := fun w hw ↦
        (hsub4 hw).elim (fun h ↦ absurd (h ▸ hw.1) ha41) id
      have hsub5_2 : outNeighborIn D R r₅ ⊆ {x₂.1} := fun w hw ↦
        (hsub5 hw).elim (fun h ↦ absurd (h ▸ hw.1) ha51) id
      obtain ⟨w4, hw4, ha42⟩ := exists_adj_of_one_le_outDegreeIn hsub4_2 (hnosink x₄.1 x₄.2)
      rw [Set.mem_singleton_iff.mp hw4] at ha42
      have hx₄_in : outNeighborIn D R x₄.1 = {x₂.1} :=
        Set.ext fun w ↦ ⟨fun hw ↦ hsub4_2 hw, fun hw ↦ hw ▸ ⟨ha42, x₂.2⟩⟩
      have hd4 : outDegreeIn D (D.outNeighborSet v) x₄.1 = 1 := by
        rw [outDegreeIn_def, hx₄_in, Set.ncard_singleton]
      have hd5 : outDegreeIn D (D.outNeighborSet v) r₅ ≤ 1 :=
        outDegreeIn_le_one_of_subset_singleton hsub5_2
      have hx₄_deg : D.outDegree x₄.1 = D.minOutDegree := by
        have := outDegree_le_minOutDegree_sub_one_add_outDegreeIn hD hvv x₄.2
        have := D.minOutDegree_le x₄.1; omega
      have hx₄_set : D.outNeighborSet x₄.1 = insert x₂.1 (outNeighborCompl D R x₄.1) :=
        outNeighborSet_eq_insert_compl x₂.2 ha42 hx₄_in
      have hd3 : outDegreeIn D (D.outNeighborSet v) x₃.1 ≤ D.minOutDegree - 2 := by
        have h2 := outDegreeIn_le_sub_two (D := D) (u := x₃.1) x₂.2 x₃.2 h23
          (hD ha23) (hD.isLoopless.not_adj_self _)
        rw [← D.outDegree_def, hv] at h2; exact h2
      have hcommon := le_ncard_commonOutCompl_three hD hv hvv x₃.2 x₄.2 hr₅
      obtain ⟨z₁, ⟨hz₁₃, hz₁₄⟩, hz₁₅⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 <
        (outNeighborCompl D R x₃.1 ∩ outNeighborCompl D R x₄.1 ∩ outNeighborCompl D R r₅).ncard by
        dsimp only [R]; omega)
      have hz₁X : z₁ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₄.2 hz₁₄
      have hx₃_sec : x₃.1 ∈ D.secondOutNeighborSet x₄.1 :=
        (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨x₂.1, ha42, ha23⟩, hD ha34⟩
      have hvr₅ : D.Adj v r₅ := hr₅; have ha5z : D.Adj r₅ z₁ := hz₁₅.1
      by_cases hz₁_le : outDegreeIn D (D.outNeighborSet x₄.1) z₁ ≤ 1
      · exact ⟨x₄.1, seymour_of_one hD (by omega) hz₁₄.1 hx₃_sec (hD hz₁₃.1)⟩
      · have hsub_z₁ : outNeighborIn D (D.outNeighborSet x₄.1) z₁ ⊆
            insert x₂.1 (outNeighborCompl D R x₄.1) := fun w ⟨_, hw⟩ ↦ hx₄_set ▸ hw
        obtain ⟨z₂, hz₂C, hz₁₂'⟩ := exists_adj_of_two_le_outDegreeIn hsub_z₁ (by omega)
        have hz₂X : z₂ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₄.2 hz₂C
        have hz₂_le1 : outDegreeIn D (D.outNeighborSet x₄.1) z₂ ≤ 1 :=
          outDegreeIn_le_one_of_subset_singleton (a := x₂.1) fun w ⟨hz₂w, hw4'⟩ ↦ by
            have hz₂w' : D.Adj z₂ w := hz₂w
            rcases hx₄_set ▸ hw4' with rfl | hwC
            · exact rfl
            · exfalso
              have hwX : w ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₄.2 hwC
              exact not_adj_RX7 hD hant (A := [x₄.1, x₂.1, x₃.1, r₅]) (Z := [z₁, z₂, w])
                ⟨x₄.2, x₂.2, x₃.2, hr₅⟩ ⟨hz₁X, hz₂X, hwX⟩
                (by simp [Ne.symm h24, Ne.symm h34, h54.symm, h23, h52.symm, h53.symm])
                (nodup_z3 hD hz₁₂' hz₂w') (by simp [List.isChain_cons_cons, *]) hwC.1
        have hnz23 : ¬ D.Adj z₂ x₃.1 := fun h ↦
          not_adj_v_split7 hD hant (A := [r₅]) (Z := [z₁, z₂]) (B := [x₃.1, x₄.1, x₂.1])
            hr₅ ⟨x₃.2, x₄.2, x₂.2⟩ ⟨hz₁X, hz₂X⟩
            (by simp [h53, h54, h52, h34, Ne.symm h23, Ne.symm h24])
            (by simp [hD.isLoopless.ne_of_adj hz₁₂']) (by simp [List.isChain_cons_cons, *]) x₂.2
        exact ⟨x₄.1, seymour_of_one hD (by omega) hz₂C.1 hx₃_sec hnz23⟩

private lemma k6_len5_x4_sub_x1 [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hδ : 7 ≤ D.minOutDegree) (hant : IsKAntiTransitive D 6) {v x₁ x₂ x₃ x₄ z₁ : V}
    (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hnosink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    (hx₁ : x₁ ∈ D.outNeighborSet v) (hx₂ : x₂ ∈ D.outNeighborSet v)
    (hx₃ : x₃ ∈ D.outNeighborSet v) (hx₄ : x₄ ∈ D.outNeighborSet v)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (ha12 : D.Adj x₁ x₂) (ha23 : D.Adj x₂ x₃)
    (hsub4 : outNeighborIn D (D.outNeighborSet v) x₄ ⊆ {x₁})
    (hz₁₃ : z₁ ∈ outNeighborCompl D (D.outNeighborSet v) x₃)
    (hz₁₄ : z₁ ∈ outNeighborCompl D (D.outNeighborSet v) x₄)
    (hnz : ¬ D.Adj z₁ x₁ ∨ ¬ D.Adj z₁ x₂) : HasSeymourVertex D := by
  let R := D.outNeighborSet v; let X := D.secondOutNeighborSet v
  obtain ⟨w4, hw4, ha41⟩ := exists_adj_of_one_le_outDegreeIn hsub4 (hnosink x₄ hx₄)
  rw [Set.mem_singleton_iff.mp hw4] at ha41
  have hx₄_in : outNeighborIn D R x₄ = {x₁} :=
    Set.ext fun w ↦ ⟨fun hw ↦ hsub4 hw, fun hw ↦ hw ▸ ⟨ha41, hx₁⟩⟩
  have hd4_1 : outDegreeIn D (D.outNeighborSet v) x₄ = 1 := by
    rw [outDegreeIn_def, hx₄_in, Set.ncard_singleton]
  have hx₄_deg : D.outDegree x₄ = D.minOutDegree := by
    have := outDegree_le_minOutDegree_sub_one_add_outDegreeIn hD hvv hx₄
    have := D.minOutDegree_le x₄; omega
  have hx₄_set : D.outNeighborSet x₄ = insert x₁ (outNeighborCompl D R x₄) :=
    outNeighborSet_eq_insert_compl hx₁ ha41 hx₄_in
  have hx₂_sec4 : x₂ ∈ D.secondOutNeighborSet x₄ :=
    (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr
      ⟨⟨x₁, ha41, ha12⟩, fun h42 ↦ h12.symm (hsub4 ⟨h42, hx₂⟩)⟩
  have hz₁X : z₁ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD hx₄ hz₁₄
  have hvx₄ : D.Adj v x₄ := hx₄; have ha3z : D.Adj x₃ z₁ := hz₁₃.1
  have ha4z : D.Adj x₄ z₁ := hz₁₄.1
  have hstep2 : ∀ z₂ ∈ outNeighborCompl D R x₄, D.Adj z₁ z₂ → HasSeymourVertex D :=
    fun z₂ hz₂C hz₁₂' ↦ by
      have hz₂X : z₂ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD hx₄ hz₂C
      refine ⟨x₄, seymour_of_zero hD hx₄_deg hz₂C.1
        (outDegreeIn_eq_zero_of_forall_not_adj fun w hw4' ↦ ?_)⟩
      rcases hx₄_set ▸ hw4' with hw1 | hwC
      · rw [hw1]; intro hz₂x₁
        exact not_adj_v_split7 hD hant (A := [x₄]) (Z := [z₁, z₂]) (B := [x₁, x₂, x₃])
          hx₄ ⟨hx₁, hx₂, hx₃⟩ ⟨hz₁X, hz₂X⟩ (by simp [h14.symm, h24.symm, h34.symm, h12, h13, h23])
          (by simp [hD.isLoopless.ne_of_adj hz₁₂']) (by simp [List.isChain_cons_cons, *]) hx₃
      · intro hz₂w
        have hwX : w ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD hx₄ hwC
        exact not_adj_RX7 hD hant (A := [x₄, x₁, x₂, x₃]) (Z := [z₁, z₂, w])
          ⟨hx₄, hx₁, hx₂, hx₃⟩ ⟨hz₁X, hz₂X, hwX⟩
          (by simp [h14.symm, h24.symm, h34.symm, h12, h13, h23])
          (nodup_z3 hD hz₁₂' hz₂w) (by simp [List.isChain_cons_cons, *]) hwC.1
  rcases hnz with hnz11 | hnz12
  · by_cases hz₁0 : outDegreeIn D (D.outNeighborSet x₄) z₁ = 0
    · exact ⟨x₄, seymour_of_zero hD hx₄_deg hz₁₄.1 hz₁0⟩
    · have hsub₁ : outNeighborIn D (D.outNeighborSet x₄) z₁ ⊆ outNeighborCompl D R x₄ :=
        fun w ⟨hzw, hw⟩ ↦ (hx₄_set ▸ hw).elim (fun h ↦ absurd (h ▸ hzw) hnz11) id
      obtain ⟨z₂, hz₂C, hz₁₂'⟩ := exists_adj_of_one_le_outDegreeIn hsub₁ (by omega)
      exact hstep2 z₂ hz₂C hz₁₂'
  · by_cases hz₁_le : outDegreeIn D (D.outNeighborSet x₄) z₁ ≤ 1
    · exact ⟨x₄, seymour_of_one hD (by omega) hz₁₄.1 hx₂_sec4 hnz12⟩
    · have hsub₁ : outNeighborIn D (D.outNeighborSet x₄) z₁ ⊆
          insert x₁ (outNeighborCompl D R x₄) := fun w ⟨_, hw⟩ ↦ hx₄_set ▸ hw
      obtain ⟨z₂, hz₂C, hz₁₂'⟩ := exists_adj_of_two_le_outDegreeIn hsub₁ (by omega)
      exact hstep2 z₂ hz₂C hz₁₂'

private lemma k6_len5_x4_sub_x2 [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hδ : 7 ≤ D.minOutDegree) (hant : IsKAntiTransitive D 6) {v x₁ x₂ x₃ x₄ z₁ : V}
    (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hnosink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    (hx₁ : x₁ ∈ D.outNeighborSet v) (hx₂ : x₂ ∈ D.outNeighborSet v)
    (hx₃ : x₃ ∈ D.outNeighborSet v) (hx₄ : x₄ ∈ D.outNeighborSet v)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (ha12 : D.Adj x₁ x₂) (ha23 : D.Adj x₂ x₃) (ha34 : D.Adj x₃ x₄)
    (hsub4 : outNeighborIn D (D.outNeighborSet v) x₄ ⊆ {x₂})
    (hz₁₂ : z₁ ∈ outNeighborCompl D (D.outNeighborSet v) x₂)
    (hz₁₃ : z₁ ∈ outNeighborCompl D (D.outNeighborSet v) x₃)
    (hz₁₄ : z₁ ∈ outNeighborCompl D (D.outNeighborSet v) x₄) : HasSeymourVertex D := by
  let R := D.outNeighborSet v; let X := D.secondOutNeighborSet v
  obtain ⟨w4, hw4, ha42⟩ := exists_adj_of_one_le_outDegreeIn hsub4 (hnosink x₄ hx₄)
  rw [Set.mem_singleton_iff.mp hw4] at ha42
  have hx₄_in : outNeighborIn D R x₄ = {x₂} :=
    Set.ext fun w ↦ ⟨fun hw ↦ hsub4 hw, fun hw ↦ hw ▸ ⟨ha42, hx₂⟩⟩
  have hd4_1 : outDegreeIn D (D.outNeighborSet v) x₄ = 1 := by
    rw [outDegreeIn_def, hx₄_in, Set.ncard_singleton]
  have hx₄_deg : D.outDegree x₄ = D.minOutDegree := by
    have := outDegree_le_minOutDegree_sub_one_add_outDegreeIn hD hvv hx₄
    have := D.minOutDegree_le x₄; omega
  have hx₃_sec4 : x₃ ∈ D.secondOutNeighborSet x₄ :=
    (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨x₂, ha42, ha23⟩, hD ha34⟩
  have hz₁X : z₁ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD hx₄ hz₁₄
  have hvx₁ : D.Adj v x₁ := hx₁; have hvx₃ : D.Adj v x₃ := hx₃
  have ha2z : D.Adj x₂ z₁ := hz₁₂.1; have ha3z : D.Adj x₃ z₁ := hz₁₃.1
  have ha4z : D.Adj x₄ z₁ := hz₁₄.1
  refine ⟨x₄, seymour_three_step_one hD hx₄_deg hx₃_sec4
    (outNeighborSet_eq_insert_compl hx₂ ha42 hx₄_in) hz₁₄ (hD hz₁₃.1) ?_ ?_⟩
  · intro z₂ hz₂C hz₁₂'
    have hz₂X : z₂ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD hx₄ hz₂C
    exact Or.inr fun h ↦ not_adj_v_split7 hD hant (A := [x₁, x₂]) (Z := [z₁, z₂]) (B := [x₃, x₄])
      ⟨hx₁, hx₂⟩ ⟨hx₃, hx₄⟩ ⟨hz₁X, hz₂X⟩ (by simp [h12, h13, h14, h23, h24, h34])
      (by simp [hD.isLoopless.ne_of_adj hz₁₂']) (by simp [List.isChain_cons_cons, *]) hx₄
  · intro z₂ z₃ hz₂C hz₃C hz₁₂' hz₂₃'
    have hz₂X : z₂ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD hx₄ hz₂C
    have hz₃X : z₃ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD hx₄ hz₃C
    refine ⟨fun h ↦ not_adj_v_split7 hD hant (A := [x₃, x₄]) (Z := [z₁, z₂, z₃]) (B := [x₂])
        ⟨hx₃, hx₄⟩ hx₂ ⟨hz₁X, hz₂X, hz₃X⟩ (by simp [h34, h23.symm, h24.symm])
        (nodup_z3 hD hz₁₂' hz₂₃') (by simp [List.isChain_cons_cons, *]) hx₂,
      fun h ↦ not_adj_v_split7 hD hant (A := [x₁, x₂]) (Z := [z₁, z₂, z₃]) (B := [x₃])
        ⟨hx₁, hx₂⟩ hx₃ ⟨hz₁X, hz₂X, hz₃X⟩ (by simp [h12, h13, h23])
        (nodup_z3 hD hz₁₂' hz₂₃') (by simp [List.isChain_cons_cons, *]) hx₃,
      fun y hyC hyz₁ hz₃y ↦ ?_⟩
    have hyX : y ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD hx₄ hyC
    exact not_adj_RX7 hD hant (A := [x₄, x₂, x₃]) (Z := [z₁, z₂, z₃, y])
      ⟨hx₄, hx₂, hx₃⟩ ⟨hz₁X, hz₂X, hz₃X, hyX⟩ (by simp [h24.symm, h34.symm, h23])
      (nodup_z4 hD hz₁₂' hz₂₃' hz₃y hyz₁) (by simp [List.isChain_cons_cons, *]) hyC.1

private lemma k6_len5_claim3 [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hδ : 7 ≤ D.minOutDegree) (hant : IsKAntiTransitive D 6) {v : V}
    (hv : D.outDegree v = D.minOutDegree) (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hnosink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    {x₀ x₁ x₂ x₃ x₄ : D.outNeighborSet v}
    (h01 : x₀.1 ≠ x₁.1) (h02 : x₀.1 ≠ x₂.1) (h03 : x₀.1 ≠ x₃.1) (h04 : x₀.1 ≠ x₄.1)
    (h12 : x₁.1 ≠ x₂.1) (h13 : x₁.1 ≠ x₃.1) (h14 : x₁.1 ≠ x₄.1)
    (h23 : x₂.1 ≠ x₃.1) (h24 : x₂.1 ≠ x₄.1) (h34 : x₃.1 ≠ x₄.1)
    (ha01 : D.Adj x₀.1 x₁.1) (ha12 : D.Adj x₁.1 x₂.1)
    (ha23 : D.Adj x₂.1 x₃.1) (ha34 : D.Adj x₃.1 x₄.1)
    (hsub4 : outNeighborIn D (D.outNeighborSet v) x₄.1 ⊆ {x₁.1, x₂.1})
    (hd3 : outDegreeIn D (D.outNeighborSet v) x₃.1 ≤ 3)
    (hmax5 : ∀ Q : List (D.outNeighborSet v),
      (D.induce (D.outNeighborSet v)).IsDirectedPath Q → Q.length ≤ 5)
    {r₅ : V} (hr₅ : r₅ ∈ D.outNeighborSet v)
    (h50 : r₅ ≠ x₀.1) (h51 : r₅ ≠ x₁.1) (h52 : r₅ ≠ x₂.1) (h53 : r₅ ≠ x₃.1) (h54 : r₅ ≠ x₄.1)
    (ha25 : D.Adj x₂.1 r₅) : HasSeymourVertex D := by
  let R := D.outNeighborSet v; let X := D.secondOutNeighborSet v
  have hn50 : ¬ D.Adj r₅ x₀.1 := fun h50a ↦ by
    have hQle := hmax5 [⟨r₅, hr₅⟩, x₀, x₁, x₂, x₃, x₄] ⟨by simp, by
      simp [Subtype.ext_iff, h50, h51, h52, h53, h54, h01, h02, h03, h04,
        h12, h13, h14, h23, h24, h34],
      by simp [List.isChain_cons_cons, Digraph.induce_adj, h50a, ha01, ha12, ha23, ha34]⟩
    simp at hQle
  have hn53 : ¬ D.Adj r₅ x₃.1 := fun h53a ↦
    not_adj_of_path7 hant (by simp [hD.isLoopless.ne_of_adj x₀.2, hD.isLoopless.ne_of_adj x₁.2,
      hD.isLoopless.ne_of_adj x₂.2, hD.isLoopless.ne_of_adj hr₅, hD.isLoopless.ne_of_adj x₃.2,
      hD.isLoopless.ne_of_adj x₄.2, h01, h02, h50.symm, h03, h04, h12, h51.symm, h13, h14,
      h52.symm, h23, h24, h53, h54, h34]) x₀.2 ha01 ha12 ha25 h53a ha34 x₄.2
  have hd5 : outDegreeIn D (D.outNeighborSet v) r₅ ≤ D.minOutDegree - 4 := by
    have h4 := outDegreeIn_le_sub_four (D := D) (u := r₅) x₀.2 x₂.2 x₃.2 hr₅
      h02 h03 h50.symm h23 h52.symm h53.symm hn50 (hD ha25) hn53 (hD.isLoopless.not_adj_self _)
    rw [← D.outDegree_def, hv] at h4; exact h4
  have hd4 : outDegreeIn D (D.outNeighborSet v) x₄.1 ≤ 2 :=
    outDegreeIn_le_two_of_subset_pair h12 hsub4
  have hx₄_deg := outDegree_le_minOutDegree_sub_one_add_outDegreeIn hD hvv x₄.2
  have hcommon := le_ncard_commonOutCompl_three hD hv hvv x₃.2 x₄.2 hr₅
  obtain ⟨z₁, ⟨hz₁₃, hz₁₄⟩, hz₁₅⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 <
    (outNeighborCompl D R x₃.1 ∩ outNeighborCompl D R x₄.1 ∩ outNeighborCompl D R r₅).ncard by
    dsimp only [R]; omega)
  have hz₁X : z₁ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₄.2 hz₁₄
  have hvx₁ : D.Adj v x₁.1 := x₁.2; have hvx₂ : D.Adj v x₂.1 := x₂.2
  have hvx₃ : D.Adj v x₃.1 := x₃.2; have hvx₄ : D.Adj v x₄.1 := x₄.2; have hvr₅ : D.Adj v r₅ := hr₅
  have ha3z : D.Adj x₃.1 z₁ := hz₁₃.1; have ha4z : D.Adj x₄.1 z₁ := hz₁₄.1
  have ha5z : D.Adj r₅ z₁ := hz₁₅.1
  have hnz11 : ¬ D.Adj z₁ x₁.1 := fun h ↦
    not_adj_v_split7 hD hant (A := [x₃.1, x₄.1]) (Z := [z₁]) (B := [x₁.1, x₂.1, r₅])
      ⟨x₃.2, x₄.2⟩ ⟨x₁.2, x₂.2, hr₅⟩ hz₁X
      (by simp [h34, h13.symm, h23.symm, h53.symm, h14.symm, h24.symm, h54.symm,
        h12, h51.symm, h52.symm]) (by simp) (by simp [List.isChain_cons_cons, *]) hr₅
  by_cases ha42 : D.Adj x₄.1 x₂.1
  · have hx₃_sec : x₃.1 ∈ D.secondOutNeighborSet x₄.1 :=
      (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨x₂.1, ha42, ha23⟩, hD ha34⟩
    have hr₅_sec : r₅ ∈ D.secondOutNeighborSet x₄.1 :=
      (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr
        ⟨⟨x₂.1, ha42, ha25⟩, fun h45a ↦ (hsub4 ⟨h45a, hr₅⟩).elim h51 h52⟩
    have hnz15 : ¬ D.Adj z₁ r₅ := fun h ↦
      not_adj_v_split7 hD hant (A := [x₁.1, x₂.1, x₃.1, x₄.1]) (Z := [z₁]) (B := [r₅])
        ⟨x₁.2, x₂.2, x₃.2, x₄.2⟩ hr₅ hz₁X
        (by simp [h12, h13, h14, h51.symm, h23, h24, h52.symm, h34, h53.symm, h54.symm])
        (by simp) (by simp [List.isChain_cons_cons, *]) hr₅
    have hset4 := outNeighborSet_subset_insert_insert_compl hsub4
    refine ⟨x₄.1, seymour_three_step_two hD (by omega) h53.symm hx₃_sec hr₅_sec hset4
      hz₁₄ (hD hz₁₃.1) hnz15 (fun w ⟨hzw, hw4⟩ ↦ (hset4 hw4).elim (fun h ↦ absurd (h ▸ hzw) hnz11)
        fun h ↦ h.elim Or.inl Or.inr) ?_ ?_⟩
    · intro z₂ hz₂C hz₁₂'
      have hz₂X : z₂ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₄.2 hz₂C
      refine ⟨fun h ↦ not_adj_v_split7 hD hant (A := [x₄.1]) (Z := [z₁, z₂])
          (B := [x₁.1, x₂.1, r₅]) x₄.2 ⟨x₁.2, x₂.2, hr₅⟩ ⟨hz₁X, hz₂X⟩
          (by simp [h14.symm, h24.symm, h54.symm, h12, h51.symm, h52.symm])
          (by simp [hD.isLoopless.ne_of_adj hz₁₂']) (by simp [List.isChain_cons_cons, *]) hr₅,
        fun h ↦ not_adj_v_split7 hD hant (A := [x₃.1, x₄.1]) (Z := [z₁, z₂]) (B := [x₂.1, r₅])
          ⟨x₃.2, x₄.2⟩ ⟨x₂.2, hr₅⟩ ⟨hz₁X, hz₂X⟩
          (by simp [h34, h23.symm, h53.symm, h24.symm, h54.symm, h52.symm])
          (by simp [hD.isLoopless.ne_of_adj hz₁₂']) (by simp [List.isChain_cons_cons, *]) hr₅,
        Or.inr fun h ↦ not_adj_v_split7 hD hant (A := [x₁.1, x₂.1, x₃.1]) (Z := [z₁, z₂])
          (B := [r₅]) ⟨x₁.2, x₂.2, x₃.2⟩ hr₅ ⟨hz₁X, hz₂X⟩
          (by simp [h12, h13, h51.symm, h23, h52.symm, h53.symm])
          (by simp [hD.isLoopless.ne_of_adj hz₁₂']) (by simp [List.isChain_cons_cons, *]) hr₅⟩
    · intro z₂ z₃ hz₂C hz₃C hz₁₂' hz₂₃'
      have hz₂X : z₂ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₄.2 hz₂C
      have hz₃X : z₃ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₄.2 hz₃C
      refine ⟨fun h ↦ not_adj_v_split7 hD hant (A := [x₃.1, x₄.1]) (Z := [z₁, z₂, z₃]) (B := [x₁.1])
          ⟨x₃.2, x₄.2⟩ x₁.2 ⟨hz₁X, hz₂X, hz₃X⟩ (by simp [h34, h13.symm, h14.symm])
          (nodup_z3 hD hz₁₂' hz₂₃') (by simp [List.isChain_cons_cons, *]) x₁.2,
        fun h ↦ not_adj_v_split7 hD hant (A := [x₃.1, x₄.1]) (Z := [z₁, z₂, z₃]) (B := [x₂.1])
          ⟨x₃.2, x₄.2⟩ x₂.2 ⟨hz₁X, hz₂X, hz₃X⟩ (by simp [h34, h23.symm, h24.symm])
          (nodup_z3 hD hz₁₂' hz₂₃') (by simp [List.isChain_cons_cons, *]) x₂.2,
        fun h ↦ not_adj_v_split7 hD hant (A := [r₅]) (Z := [z₁, z₂, z₃]) (B := [x₃.1, x₄.1])
          hr₅ ⟨x₃.2, x₄.2⟩ ⟨hz₁X, hz₂X, hz₃X⟩ (by simp [h53, h54, h34])
          (nodup_z3 hD hz₁₂' hz₂₃') (by simp [List.isChain_cons_cons, *]) x₄.2,
        fun h ↦ not_adj_v_split7 hD hant (A := [x₂.1, x₃.1]) (Z := [z₁, z₂, z₃]) (B := [r₅])
          ⟨x₂.2, x₃.2⟩ hr₅ ⟨hz₁X, hz₂X, hz₃X⟩ (by simp [h23, h52.symm, h53.symm])
          (nodup_z3 hD hz₁₂' hz₂₃') (by simp [List.isChain_cons_cons, *]) hr₅,
        fun y hyC hyz₁ hz₃y ↦ ?_⟩
      have hyX : y ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₄.2 hyC
      exact not_adj_RX7 hD hant (A := [x₄.1, x₂.1, x₃.1]) (Z := [z₁, z₂, z₃, y])
        ⟨x₄.2, x₂.2, x₃.2⟩ ⟨hz₁X, hz₂X, hz₃X, hyX⟩ (by simp [h24.symm, h34.symm, h23])
        (nodup_z4 hD hz₁₂' hz₂₃' hz₃y hyz₁) (by simp [List.isChain_cons_cons, *]) hyC.1
  · exact k6_len5_x4_sub_x1 hD hδ hant hvv hnosink x₁.2 x₂.2 x₃.2 x₄.2
      h12 h13 h14 h23 h24 h34 ha12 ha23
      (fun w hw ↦ (hsub4 hw).elim id fun h ↦ absurd hw.1 (h ▸ ha42)) hz₁₃ hz₁₄ (Or.inl hnz11)

/-- Existence of a Seymour vertex in a `6`-anti-transitive oriented graph with `7 ≤ D.minOutDegree`
when a longest directed path in `D[N^+(v)]` at a minimum out-degree vertex `v` has `5` vertices. -/
lemma hasSeymour_k6_len5 [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hδ : 7 ≤ D.minOutDegree) (hant : IsKAntiTransitive D 6) {v : V}
    (hv : D.outDegree v = D.minOutDegree) (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hnosink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    {P : List (D.outNeighborSet v)} (hP : (D.induce (D.outNeighborSet v)).IsDirectedPath P)
    (hmax : ∀ Q : List (D.outNeighborSet v),
      (D.induce (D.outNeighborSet v)).IsDirectedPath Q → Q.length ≤ P.length)
    (hlen5 : P.length = 5) : HasSeymourVertex D := by
  let R := D.outNeighborSet v; let X := D.secondOutNeighborSet v
  rcases P with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, t⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen5; done)
  have hndP := hP.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
    not_false_eq_true, and_true, or_false, Subtype.ext_iff] at hndP
  obtain ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hndP
  have hchP := hP.isChain
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
    Digraph.induce_adj] at hchP
  obtain ⟨ha01, ha12, ha23, ha34⟩ := hchP
  have hmax5 : ∀ Q : List R, (D.induce R).IsDirectedPath Q → Q.length ≤ 5 :=
    fun Q hQ ↦ (hmax Q hQ).trans (by simp [hlen5])
  have hmem4 : ∀ y : R, (D.induce R).Adj x₄ y →
      y.1 = x₀.1 ∨ y.1 = x₁.1 ∨ y.1 = x₂.1 ∨ y.1 = x₃.1 ∨ y.1 = x₄.1 := fun y hy ↦ by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff] using
      mem_of_longest_isDirectedPath_adj hP hmax (by simpa using hy)
  by_cases ha40 : D.Adj x₄.1 x₀.1
  · exact k6_len5_cycle hD hδ hant hv hvv x₀.2 x₁.2 x₂.2 x₃.2 x₄.2
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 ha01 ha12 ha23 ha34 ha40 hmax5
  · have hsub4 : outNeighborIn D R x₄.1 ⊆ {x₁.1, x₂.1} := fun w ⟨h4w, hwR⟩ ↦ by
      rcases hmem4 ⟨w, hwR⟩ (Digraph.induce_adj.mpr h4w) with h0 | h1 | h2 | h3 | h4
      · exact absurd (h0 ▸ h4w) ha40
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd (h3 ▸ h4w) (hD ha34)
      · exact absurd (h4 ▸ h4w) (hD.isLoopless.not_adj_self _)
    by_cases hcl2 : ∃ r₅ ∈ R, r₅ ≠ x₀.1 ∧ r₅ ≠ x₁.1 ∧ r₅ ≠ x₂.1 ∧ r₅ ≠ x₃.1 ∧
        r₅ ≠ x₄.1 ∧ D.Adj x₃.1 r₅
    · obtain ⟨r₅, hr₅, h50, h51, h52, h53, h54, ha35⟩ := hcl2
      exact k6_len5_claim2 hD hδ hant hv hvv hnosink
        h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 ha01 ha12 ha23 ha34 hsub4 hmax5
        hr₅ h50 h51 h52 h53 h54 ha35
    · push Not at hcl2
      have hd3 : outDegreeIn D (D.outNeighborSet v) x₃.1 ≤ 3 :=
        outDegreeIn_le_three_of_subset_triple h01 h04 h14 fun w ⟨h3w, hwR⟩ ↦ by
          by_contra hnot
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
          exact hcl2 w hwR hnot.1 hnot.2.1 (fun h ↦ hD ha23 (h ▸ h3w))
            (fun h ↦ hD.isLoopless.not_adj_self _ (h ▸ h3w)) hnot.2.2 h3w
      by_cases hcl3 : ∃ r₅ ∈ R, r₅ ≠ x₀.1 ∧ r₅ ≠ x₁.1 ∧ r₅ ≠ x₂.1 ∧ r₅ ≠ x₃.1 ∧
          r₅ ≠ x₄.1 ∧ D.Adj x₂.1 r₅
      · obtain ⟨r₅, hr₅, h50, h51, h52, h53, h54, ha25⟩ := hcl3
        exact k6_len5_claim3 hD hδ hant hv hvv hnosink
          h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 ha01 ha12 ha23 ha34 hsub4 hd3 hmax5
          hr₅ h50 h51 h52 h53 h54 ha25
      · push Not at hcl3
        have hsub2 : outNeighborIn D R x₂.1 ⊆ {x₀.1, x₃.1, x₄.1} := fun w ⟨h2w, hwR⟩ ↦ by
          by_contra hnot
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
          exact hcl3 w hwR hnot.1 (fun h ↦ hD ha12 (h ▸ h2w))
            (fun h ↦ hD.isLoopless.not_adj_self _ (h ▸ h2w)) hnot.2.1 hnot.2.2 h2w
        have hd2 : outDegreeIn D (D.outNeighborSet v) x₂.1 ≤ 3 :=
          outDegreeIn_le_three_of_subset_triple h03 h04 h34 hsub2
        have hd4 : outDegreeIn D (D.outNeighborSet v) x₄.1 ≤ 2 :=
          outDegreeIn_le_two_of_subset_pair h12 hsub4
        have hcommon := le_ncard_commonOutCompl_three hD hv hvv x₂.2 x₃.2 x₄.2
        obtain ⟨z₁, ⟨hz₁₂, hz₁₃⟩, hz₁₄⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 <
          (outNeighborCompl D R x₂.1 ∩ outNeighborCompl D R x₃.1 ∩ outNeighborCompl D R x₄.1).ncard
          by dsimp only [R]; omega)
        have hz₁X : z₁ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₄.2 hz₁₄
        have hvx₀ : D.Adj v x₀.1 := x₀.2; have hvx₁ : D.Adj v x₁.1 := x₁.2
        have hvx₃ : D.Adj v x₃.1 := x₃.2; have hvx₄ : D.Adj v x₄.1 := x₄.2
        have ha2z : D.Adj x₂.1 z₁ := hz₁₂.1; have ha4z : D.Adj x₄.1 z₁ := hz₁₄.1
        by_cases ha41 : D.Adj x₄.1 x₁.1
        · by_cases ha42 : D.Adj x₄.1 x₂.1
          · have hsub2' : outNeighborIn D R x₂.1 ⊆ {x₃.1, x₀.1} := fun w hw ↦
              (hsub2 hw).elim Or.inr fun h ↦ h.elim Or.inl fun h4 ↦ absurd (h4 ▸ hw.1) (hD ha42)
            have hx₄_sec2 : x₄.1 ∈ D.secondOutNeighborSet x₂.1 :=
              (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr
                ⟨⟨x₃.1, ha23, ha34⟩, hD ha42⟩
            by_cases ha20 : D.Adj x₂.1 x₀.1
            · have hd2_2 : outDegreeIn D (D.outNeighborSet v) x₂.1 ≤ 2 :=
                outDegreeIn_le_two_of_subset_pair (Ne.symm h03) hsub2'
              have hx₂_deg := outDegree_le_minOutDegree_sub_one_add_outDegreeIn hD hvv x₂.2
              have hx₁_sec2 : x₁.1 ∈ D.secondOutNeighborSet x₂.1 :=
                (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr
                  ⟨⟨x₀.1, ha20, ha01⟩, hD ha12⟩
              have hnz11 : ¬ D.Adj z₁ x₁.1 := fun h ↦
                not_adj_v_split7 hD hant (A := [x₃.1, x₄.1]) (Z := [z₁]) (B := [x₁.1, x₂.1, x₀.1])
                  ⟨x₃.2, x₄.2⟩ ⟨x₁.2, x₂.2, x₀.2⟩ hz₁X
                  (by simp [h34, Ne.symm h13, Ne.symm h23, Ne.symm h03, Ne.symm h14,
                    Ne.symm h24, Ne.symm h04, h12, Ne.symm h01, Ne.symm h02]) (by simp)
                  (by simp [List.isChain_cons_cons, *]) x₀.2
              have hset2 := outNeighborSet_subset_insert_insert_compl hsub2'
              refine ⟨x₂.1, seymour_three_step_two hD (by omega) h14 hx₁_sec2 hx₄_sec2 hset2
                hz₁₂ hnz11 (hD hz₁₄.1) (fun w ⟨hzw, hw2⟩ ↦ (hset2 hw2).elim
                  (fun h3 ↦ absurd (h3 ▸ hzw) (hD hz₁₃.1)) fun h ↦ h.elim Or.inl Or.inr) ?_ ?_⟩
              · intro z₂ hz₂C hz₁₂'
                have hz₂X : z₂ ∈ X :=
                  outNeighborCompl_subset_secondOutNeighborSet hD x₂.2 hz₂C
                refine ⟨fun h ↦ not_adj_v_split7 hD hant (A := [x₁.1, x₂.1]) (Z := [z₁, z₂])
                    (B := [x₃.1, x₄.1]) ⟨x₁.2, x₂.2⟩ ⟨x₃.2, x₄.2⟩ ⟨hz₁X, hz₂X⟩
                    (by simp [h12, h13, h14, h23, h24, h34])
                    (by simp [hD.isLoopless.ne_of_adj hz₁₂'])
                    (by simp [List.isChain_cons_cons, *]) x₄.2,
                  fun h ↦ not_adj_v_split7 hD hant (A := [x₃.1, x₄.1]) (Z := [z₁, z₂])
                    (B := [x₀.1, x₁.1]) ⟨x₃.2, x₄.2⟩ ⟨x₀.2, x₁.2⟩ ⟨hz₁X, hz₂X⟩
                    (by simp [h34, Ne.symm h03, Ne.symm h13, Ne.symm h04, Ne.symm h14, h01])
                    (by simp [hD.isLoopless.ne_of_adj hz₁₂'])
                    (by simp [List.isChain_cons_cons, *]) x₁.2,
                  Or.inl fun h ↦ not_adj_v_split7 hD hant (A := [x₄.1]) (Z := [z₁, z₂])
                    (B := [x₁.1, x₂.1, x₀.1]) x₄.2 ⟨x₁.2, x₂.2, x₀.2⟩ ⟨hz₁X, hz₂X⟩
                    (by simp [Ne.symm h14, Ne.symm h24, Ne.symm h04, h12, Ne.symm h01, Ne.symm h02])
                    (by simp [hD.isLoopless.ne_of_adj hz₁₂'])
                    (by simp [List.isChain_cons_cons, *]) x₀.2⟩
              · intro z₂ z₃ hz₂C hz₃C hz₁₂' hz₂₃'
                have hz₂X : z₂ ∈ X :=
                  outNeighborCompl_subset_secondOutNeighborSet hD x₂.2 hz₂C
                have hz₃X : z₃ ∈ X :=
                  outNeighborCompl_subset_secondOutNeighborSet hD x₂.2 hz₃C
                refine ⟨fun h ↦ not_adj_v_split7 hD hant (A := [x₄.1, x₂.1])
                    (Z := [z₁, z₂, z₃]) (B := [x₃.1]) ⟨x₄.2, x₂.2⟩ x₃.2 ⟨hz₁X, hz₂X, hz₃X⟩
                    (by simp [Ne.symm h24, Ne.symm h34, h23]) (nodup_z3 hD hz₁₂' hz₂₃')
                    (by simp [List.isChain_cons_cons, *]) x₃.2,
                  fun h ↦ not_adj_v_split7 hD hant (A := [x₄.1]) (Z := [z₁, z₂, z₃])
                    (B := [x₀.1, x₁.1]) x₄.2 ⟨x₀.2, x₁.2⟩ ⟨hz₁X, hz₂X, hz₃X⟩
                    (by simp [Ne.symm h04, Ne.symm h14, h01]) (nodup_z3 hD hz₁₂' hz₂₃')
                    (by simp [List.isChain_cons_cons, *]) x₁.2,
                  fun h ↦ not_adj_v_split7 hD hant (A := [x₃.1, x₄.1]) (Z := [z₁, z₂, z₃])
                    (B := [x₁.1]) ⟨x₃.2, x₄.2⟩ x₁.2 ⟨hz₁X, hz₂X, hz₃X⟩
                    (by simp [h34, Ne.symm h13, Ne.symm h14]) (nodup_z3 hD hz₁₂' hz₂₃')
                    (by simp [List.isChain_cons_cons, *]) x₁.2,
                  fun h ↦ not_adj_v_split7 hD hant (A := [x₁.1, x₂.1]) (Z := [z₁, z₂, z₃])
                    (B := [x₄.1]) ⟨x₁.2, x₂.2⟩ x₄.2 ⟨hz₁X, hz₂X, hz₃X⟩
                    (by simp [h12, h14, h24]) (nodup_z3 hD hz₁₂' hz₂₃')
                    (by simp [List.isChain_cons_cons, *]) x₄.2,
                  fun y hyC hyz₁ hz₃y ↦ ?_⟩
                have hyX : y ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₂.2 hyC
                exact not_adj_RX7 hD hant (A := [x₂.1, x₃.1, x₄.1]) (Z := [z₁, z₂, z₃, y])
                  ⟨x₂.2, x₃.2, x₄.2⟩ ⟨hz₁X, hz₂X, hz₃X, hyX⟩ (by simp [h23, h24, h34])
                  (nodup_z4 hD hz₁₂' hz₂₃' hz₃y hyz₁) (by simp [List.isChain_cons_cons, *]) hyC.1
            · have hsub2_3 : outNeighborIn D R x₂.1 = {x₃.1} := Set.ext fun w ↦
                ⟨fun hw ↦ (hsub2' hw).elim id fun h0 ↦ absurd (h0 ▸ hw.1) ha20,
                  fun hw ↦ hw ▸ ⟨ha23, x₃.2⟩⟩
              have hd2_1 : outDegreeIn D (D.outNeighborSet v) x₂.1 = 1 := by
                rw [outDegreeIn_def, hsub2_3, Set.ncard_singleton]
              have hx₂_deg : D.outDegree x₂.1 = D.minOutDegree := by
                have := outDegree_le_minOutDegree_sub_one_add_outDegreeIn hD hvv x₂.2
                have := D.minOutDegree_le x₂.1; omega
              refine ⟨x₂.1, seymour_three_step_one hD hx₂_deg hx₄_sec2
                (outNeighborSet_eq_insert_compl x₃.2 ha23 hsub2_3) hz₁₂ (hD hz₁₄.1) ?_ ?_⟩
              · intro z₂ hz₂C hz₁₂'
                have hz₂X : z₂ ∈ X :=
                  outNeighborCompl_subset_secondOutNeighborSet hD x₂.2 hz₂C
                exact Or.inr fun h ↦ not_adj_v_split7 hD hant (A := [x₀.1, x₁.1, x₂.1])
                  (Z := [z₁, z₂]) (B := [x₄.1]) ⟨x₀.2, x₁.2, x₂.2⟩ x₄.2 ⟨hz₁X, hz₂X⟩
                  (by simp [h01, h02, h04, h12, h14, h24])
                  (by simp [hD.isLoopless.ne_of_adj hz₁₂'])
                  (by simp [List.isChain_cons_cons, *]) x₄.2
              · intro z₂ z₃ hz₂C hz₃C hz₁₂' hz₂₃'
                have hz₂X : z₂ ∈ X :=
                  outNeighborCompl_subset_secondOutNeighborSet hD x₂.2 hz₂C
                have hz₃X : z₃ ∈ X :=
                  outNeighborCompl_subset_secondOutNeighborSet hD x₂.2 hz₃C
                refine ⟨fun h ↦ not_adj_v_split7 hD hant (A := [x₄.1, x₂.1])
                    (Z := [z₁, z₂, z₃]) (B := [x₃.1]) ⟨x₄.2, x₂.2⟩ x₃.2 ⟨hz₁X, hz₂X, hz₃X⟩
                    (by simp [Ne.symm h24, Ne.symm h34, h23]) (nodup_z3 hD hz₁₂' hz₂₃')
                    (by simp [List.isChain_cons_cons, *]) x₃.2,
                  fun h ↦ not_adj_v_split7 hD hant (A := [x₁.1, x₂.1]) (Z := [z₁, z₂, z₃])
                    (B := [x₄.1]) ⟨x₁.2, x₂.2⟩ x₄.2 ⟨hz₁X, hz₂X, hz₃X⟩
                    (by simp [h12, h14, h24]) (nodup_z3 hD hz₁₂' hz₂₃')
                    (by simp [List.isChain_cons_cons, *]) x₄.2,
                  fun y hyC hyz₁ hz₃y ↦ ?_⟩
                have hyX : y ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₂.2 hyC
                exact not_adj_RX7 hD hant (A := [x₂.1, x₃.1, x₄.1]) (Z := [z₁, z₂, z₃, y])
                  ⟨x₂.2, x₃.2, x₄.2⟩ ⟨hz₁X, hz₂X, hz₃X, hyX⟩ (by simp [h23, h24, h34])
                  (nodup_z4 hD hz₁₂' hz₂₃' hz₃y hyz₁) (by simp [List.isChain_cons_cons, *]) hyC.1
          · exact k6_len5_x4_sub_x1 hD hδ hant hvv hnosink x₁.2 x₂.2 x₃.2 x₄.2
              h12 h13 h14 h23 h24 h34 ha12 ha23
              (fun w hw ↦ (hsub4 hw).elim id fun h ↦ absurd hw.1 (h ▸ ha42)) hz₁₃ hz₁₄
              (Or.inr (hD hz₁₂.1))
        · exact k6_len5_x4_sub_x2 hD hδ hant hvv hnosink x₁.2 x₂.2 x₃.2 x₄.2
            h12 h13 h14 h23 h24 h34 ha12 ha23 ha34
            (fun w hw ↦ (hsub4 hw).elim (fun h ↦ absurd hw.1 (h ▸ ha41)) id) hz₁₂ hz₁₃ hz₁₄

end SmallAntiTransitive

end Papers.arxiv_2405_17797
