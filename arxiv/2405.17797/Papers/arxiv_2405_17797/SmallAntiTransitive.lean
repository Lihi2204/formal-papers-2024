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
import Papers.arxiv_2405_17797.SmallAntiTransitiveSix

/-!
# Seymour's Second Neighborhood Conjecture for Small Anti-Transitive Digraphs (`1 ≤ k ≤ 6`)

This module proves the small-parameter cases `1 ≤ k ≤ 6` of Seymour's Second Neighborhood
Conjecture for `k`-anti-transitive oriented graphs:

1. **Unconditional cases (`1 ≤ k ≤ 3`)**:
   `hasSeymourVertex_of_isKAntiTransitive_of_le_three` — every finite nonempty `k`-anti-transitive
   oriented graph with `1 ≤ k ≤ 3` has a Seymour vertex.
2. **Minimum out-degree `≥ 7` cases (`1 ≤ k ≤ 6`)**:
   `hasSeymourVertex_of_isKAntiTransitive_of_le_six_of_seven_le` — every finite nonempty
   `k`-anti-transitive oriented graph with `1 ≤ k ≤ 6` and `7 ≤ D.minOutDegree` has a Seymour
   vertex (covering Brantner et al. 2009 for `k = 2`, Daamouch 2020/2021 for `k = 3, 4, 5`, and
   Hassan–Khan–Poshni–Shabbir 2021 for `k = 6` in the `δ^+ ≥ 7` regime without invoking the
   Kaneko–Locke `δ^+ ≤ 6` theorem).

## Main declarations

- `hasSeymourVertex_of_isKAntiTransitive_of_le_three`
- `hasSeymourVertex_of_isKAntiTransitive_of_le_six_of_seven_le`

## Source correspondence

- `main.tex` (Section 1 and Section 3 opening):
  cites Brantner et al. (2009) for `k = 2`, Daamouch (2020, 2021) for `k ∈ {3, 4, 5}`, and
  Hassan et al. (2021) for `k = 6`, combined with the remark that `δ^+ ≥ 7` suffices once the
  low-degree theorem is applied separately.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_17797

open SmallAntiTransitive

section SmallAntiTransitiveCases

variable {V : Type*}

private lemma hasSeymour_k4 [Fintype V] [Nonempty V] {D : Digraph V} (hD : D.IsOriented)
    (hδ : 7 ≤ D.minOutDegree) (hant : IsKAntiTransitive D 4) : HasSeymourVertex D := by
  by_contra hno
  obtain ⟨v, P, hv, hvv, hnosink, _, hP, hmax, h3⟩ :=
    exists_longest_in_outNeighborSet_of_no_seymour hD hδ hno
  have hle3 : P.length ≤ 3 :=
    length_le_of_isDirectedPath_induce_outNeighborSet hD (by omega) hant v hP
  obtain ⟨r₀, r₁, r₂, hr₀, hr₁, hr₂, h01, h02, h12, ha01, ha12, _,
      hr₂_deg, hr₂_set, hcompl₀, _, hcompl₂, hX_nc⟩ :=
    three_cycle_setup_of_longest_length_three hD hv hvv hnosink hP hmax (by omega)
  obtain ⟨z₁, hz₁X⟩ : (D.secondOutNeighborSet v).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  have hr₀z₁ : D.Adj r₀ z₁ := ((Set.ext_iff.mp hcompl₀ z₁).mpr hz₁X).1
  have hr₂z₁ : D.Adj r₂ z₁ := ((Set.ext_iff.mp hcompl₂ z₁).mpr hz₁X).1
  have hz₁_zero : outDegreeIn D (D.outNeighborSet r₂) z₁ = 0 := by
    refine outDegreeIn_eq_zero_of_forall_not_adj fun w hw ↦ ?_
    rw [hr₂_set] at hw
    rcases hw with rfl | hwX
    · exact hD hr₀z₁
    · intro hz₁w
      have hnd : [r₀, r₁, r₂, z₁, w].Nodup :=
        nodup_RX hD (A := [r₀, r₁, r₂]) (Z := [z₁, w]) ⟨hr₀, hr₁, hr₂⟩ ⟨hz₁X, hwX⟩
          (by simp [h01, h02, h12]) (by simp [hD.isLoopless.ne_of_adj hz₁w])
      exact not_adj_of_path5 hant hnd ha01 ha12 hr₂z₁ hz₁w ((Set.ext_iff.mp hcompl₀ w).mpr hwX).1
  exact hno ⟨r₂, seymour_of_zero hD hr₂_deg hr₂z₁ hz₁_zero⟩

private lemma hasSeymour_k5 [Fintype V] [Nonempty V] {D : Digraph V} (hD : D.IsOriented)
    (hδ : 7 ≤ D.minOutDegree) (hant : IsKAntiTransitive D 5) : HasSeymourVertex D := by
  by_contra hno
  obtain ⟨v, P, hv, hvv, hnosink, _, hP, hmax, h3⟩ :=
    exists_longest_in_outNeighborSet_of_no_seymour hD hδ hno
  have hle4 : P.length ≤ 4 :=
    length_le_of_isDirectedPath_induce_outNeighborSet hD (by omega) hant v hP
  by_cases hlen3 : P.length = 3
  · obtain ⟨r₀, r₁, r₂, hr₀, hr₁, hr₂, h01, h02, h12, ha01, ha12, _,
        hr₂_deg, hr₂_set, hcompl₀, _, hcompl₂, hX_nc⟩ :=
      three_cycle_setup_of_longest_length_three hD hv hvv hnosink hP hmax hlen3
    obtain ⟨z₀, hz₀X⟩ : (D.secondOutNeighborSet v).Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    have hr₀z₀ : D.Adj r₀ z₀ := ((Set.ext_iff.mp hcompl₀ z₀).mpr hz₀X).1
    have hr₂z₀ : D.Adj r₂ z₀ := ((Set.ext_iff.mp hcompl₂ z₀).mpr hz₀X).1
    by_cases hz₀_sink : ∀ w ∈ D.secondOutNeighborSet v, ¬ D.Adj z₀ w
    · refine hno ⟨r₂, seymour_of_zero hD hr₂_deg hr₂z₀
        (outDegreeIn_eq_zero_of_forall_not_adj fun w hw ↦ ?_)⟩
      rcases hr₂_set ▸ hw with rfl | hwX
      · exact hD hr₀z₀
      · exact hz₀_sink w hwX
    · push Not at hz₀_sink
      obtain ⟨z₁, hz₁X, hz₀₁⟩ := hz₀_sink
      have hr₀z₁ : D.Adj r₀ z₁ := ((Set.ext_iff.mp hcompl₀ z₁).mpr hz₁X).1
      have hr₂z₁ : D.Adj r₂ z₁ := ((Set.ext_iff.mp hcompl₂ z₁).mpr hz₁X).1
      refine hno ⟨r₂, seymour_of_zero hD hr₂_deg hr₂z₁
        (outDegreeIn_eq_zero_of_forall_not_adj fun w hw ↦ ?_)⟩
      rcases hr₂_set ▸ hw with rfl | hwX
      · exact hD hr₀z₁
      · intro hz₁w
        exact not_adj_of_path6 hant (nodup_RX hD (A := [r₀, r₁, r₂]) (Z := [z₀, z₁, w])
          ⟨hr₀, hr₁, hr₂⟩ ⟨hz₀X, hz₁X, hwX⟩ (by simp [h01, h02, h12]) (nodup_z3 hD hz₀₁ hz₁w))
          ha01 ha12 hr₂z₀ hz₀₁ hz₁w ((Set.ext_iff.mp hcompl₀ w).mpr hwX).1
  · have hlen4 : P.length = 4 := by omega
    let R := D.outNeighborSet v; let X := D.secondOutNeighborSet v
    obtain ⟨x₀, x₁, x₂, x₃, h01, h02, h03, h12, h13, h23, ha01, ha12, ha23, hmax4, hmem3⟩ :=
      unpack_longest_path_four hP hmax hlen4
    by_cases ha30 : D.Adj x₃.1 x₀.1
    · obtain ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, _, ha₃, ha01', _, ha03', _, ha13', _,
          haa01, _, _, haa30, ha₃_in, ha₃_deg1, ha₃_deg, ha₁_deg, _⟩ :=
        four_cycle_setup hD (by omega) hvv x₀.2 x₁.2 x₂.2 x₃.2 h01 h02 h03 h12 h13 h23
          ha01 ha12 ha23 ha30 hmax4
      have hcommon := le_ncard_commonOutCompl_two hD hv hvv ha₁ ha₃
      obtain ⟨z₁, hz₁₁, hz₁₃⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 <
        (outNeighborCompl D R a₁ ∩ outNeighborCompl D R a₃).ncard by dsimp only [R]; omega)
      have hz₁X : z₁ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD ha₃ hz₁₃
      have ha₁_sec : a₁ ∈ D.secondOutNeighborSet a₃ :=
        (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨a₀, haa30, haa01⟩, fun h ↦
          ha01' ((Set.mem_singleton_iff.mp (ha₃_in ▸ ⟨h, ha₁⟩)).symm)⟩
      have ha₃_set : D.outNeighborSet a₃ = insert a₀ (outNeighborCompl D R a₃) :=
        outNeighborSet_eq_insert_compl ha₀ haa30 ha₃_in
      by_cases hz₁_le : outDegreeIn D (D.outNeighborSet a₃) z₁ ≤ 1
      · exact hno ⟨a₃, seymour_of_one hD (by omega) hz₁₃.1 ha₁_sec (hD hz₁₁.1)⟩
      · have hsub_z₁ : outNeighborIn D (D.outNeighborSet a₃) z₁ ⊆
            insert a₀ (outNeighborCompl D R a₃) := fun w ⟨_, hw⟩ ↦ ha₃_set ▸ hw
        obtain ⟨z₂, hz₂C, hz₁₂⟩ := exists_adj_of_two_le_outDegreeIn hsub_z₁ (by omega)
        have hz₂X : z₂ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD ha₃ hz₂C
        refine hno ⟨a₃, seymour_of_zero hD ha₃_deg hz₂C.1
          (outDegreeIn_eq_zero_of_forall_not_adj fun w hw ↦ ?_)⟩
        rcases ha₃_set ▸ hw with hwa₀ | hwC
        · rw [hwa₀]; intro hz₂a₀
          exact not_adj_of_path6 hant (nodup_v_split hD (A := [a₃]) (Z := [z₁, z₂]) (B := [a₀, a₁])
            ha₃ ⟨ha₀, ha₁⟩ ⟨hz₁X, hz₂X⟩ (by simp [ha03'.symm, ha13'.symm, ha01'])
            (by simp [hD.isLoopless.ne_of_adj hz₁₂])) ha₃ hz₁₃.1 hz₁₂ hz₂a₀ haa01 ha₁
        · intro hz₂w
          have hwX : w ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD ha₃ hwC
          exact not_adj_of_path6 hant (nodup_RX hD (A := [a₃, a₀, a₁]) (Z := [z₁, z₂, w])
            ⟨ha₃, ha₀, ha₁⟩ ⟨hz₁X, hz₂X, hwX⟩ (by simp [ha03'.symm, ha13'.symm, ha01'])
            (nodup_z3 hD hz₁₂ hz₂w)) haa30 haa01 hz₁₁.1 hz₁₂ hz₂w hwC.1
    · obtain ⟨hx₃₁, hx₃_deg1, hx₃_deg, hx₃_set, hx₂_sec3⟩ :=
        four_path_noncycle_setup hD (by omega) hvv hnosink ha12 ha23 ha30 hmem3
      by_cases hclaim : ∃ r₄ ∈ R, r₄ ≠ x₀.1 ∧ r₄ ≠ x₁.1 ∧ r₄ ≠ x₂.1 ∧ r₄ ≠ x₃.1 ∧ D.Adj x₂.1 r₄
      · obtain ⟨r₄, hr₄, h40, h41, h42, h43, ha24⟩ := hclaim
        obtain ⟨_, hr₄_deg1⟩ := outNeighborIn_ext_eq_x₁ hD hnosink h01 h02 h03 h12 h13 h23
          ha01 ha12 ha23 hmax4 hr₄ h40 h41 h42 h43 ha24
        have hx₂_deg_le : outDegreeIn D (D.outNeighborSet v) x₂.1 ≤ D.minOutDegree - 2 := by
          have h2 := outDegreeIn_le_sub_two (D := D) (u := x₂.1) x₁.2 x₂.2 h12
            (hD ha12) (hD.isLoopless.not_adj_self _)
          rw [← D.outDegree_def, hv] at h2; exact h2
        have hcommon := le_ncard_commonOutCompl_three hD hv hvv x₂.2 x₃.2 hr₄
        obtain ⟨z₁, ⟨hz₁₂, hz₁₃⟩, hz₁₄⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 <
          (outNeighborCompl D R x₂.1 ∩ outNeighborCompl D R x₃.1 ∩ outNeighborCompl D R r₄).ncard
          by dsimp only [R]; omega)
        have hz₁X : z₁ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₃.2 hz₁₃
        by_cases hz₁_le : outDegreeIn D (D.outNeighborSet x₃.1) z₁ ≤ 1
        · exact hno ⟨x₃.1, seymour_of_one hD (by omega) hz₁₃.1 hx₂_sec3 (hD hz₁₂.1)⟩
        · have hsub_z₁ : outNeighborIn D (D.outNeighborSet x₃.1) z₁ ⊆
              insert x₁.1 (outNeighborCompl D R x₃.1) := fun w ⟨_, hw⟩ ↦ hx₃_set ▸ hw
          obtain ⟨z₂, hz₂C, hz₁₂'⟩ := exists_adj_of_two_le_outDegreeIn hsub_z₁ (by omega)
          have hz₂X : z₂ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₃.2 hz₂C
          refine hno ⟨x₃.1, seymour_of_zero hD hx₃_deg hz₂C.1
            (outDegreeIn_eq_zero_of_forall_not_adj fun w hw ↦ ?_)⟩
          rcases hx₃_set ▸ hw with rfl | hwC
          · intro hz₂x₁
            exact not_adj_of_path6 hant (nodup_v_split hD (A := [r₄]) (Z := [z₁, z₂])
              (B := [x₁.1, x₂.1]) hr₄ ⟨x₁.2, x₂.2⟩ ⟨hz₁X, hz₂X⟩ (by simp [h41, h42, h12])
              (by simp [hD.isLoopless.ne_of_adj hz₁₂'])) hr₄ hz₁₄.1 hz₁₂' hz₂x₁ ha12 x₂.2
          · intro hz₂w
            have hwX : w ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₃.2 hwC
            exact not_adj_of_path6 hant (nodup_RX hD (A := [x₃.1, x₁.1, x₂.1]) (Z := [z₁, z₂, w])
              ⟨x₃.2, x₁.2, x₂.2⟩ ⟨hz₁X, hz₂X, hwX⟩ (by simp [Ne.symm h13, Ne.symm h23, h12])
              (nodup_z3 hD hz₁₂' hz₂w)) hx₃₁ ha12 hz₁₂.1 hz₁₂' hz₂w hwC.1
      · push Not at hclaim
        have hx₂_deg2 : outDegreeIn D (D.outNeighborSet v) x₂.1 ≤ 2 :=
          outDegreeIn_le_two_of_subset_pair h03 fun w ⟨hx₂w, hwR⟩ ↦ by
            by_contra hw_not
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw_not
            exact hclaim w hwR hw_not.1 (fun h ↦ hD ha12 (h ▸ hx₂w))
              (fun h ↦ hD.isLoopless.not_adj_self x₂.1 (h ▸ hx₂w)) hw_not.2 hx₂w
        have hx₁_deg_le : outDegreeIn D (D.outNeighborSet v) x₁.1 ≤ D.minOutDegree - 3 := by
          have h3 := outDegreeIn_le_sub_three (D := D) (u := x₁.1) x₀.2 x₁.2 x₃.2
            h01 h03 h13 (hD ha01) (hD.isLoopless.not_adj_self _) (hD hx₃₁)
          rw [← D.outDegree_def, hv] at h3; exact h3
        have hcommon := le_ncard_commonOutCompl_three hD hv hvv x₁.2 x₂.2 x₃.2
        obtain ⟨z₁, ⟨hz₁₁, hz₁₂⟩, hz₁₃⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 <
          (outNeighborCompl D R x₁.1 ∩ outNeighborCompl D R x₂.1 ∩ outNeighborCompl D R x₃.1).ncard
          by dsimp only [R]; omega)
        have hz₁X : z₁ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₃.2 hz₁₃
        by_cases hz₁_le : outDegreeIn D (D.outNeighborSet x₃.1) z₁ ≤ 1
        · exact hno ⟨x₃.1, seymour_of_one hD (by omega) hz₁₃.1 hx₂_sec3 (hD hz₁₂.1)⟩
        · have hsub_z₁ : outNeighborIn D (D.outNeighborSet x₃.1) z₁ ⊆
              insert x₁.1 (outNeighborCompl D R x₃.1) := fun w ⟨_, hw⟩ ↦ hx₃_set ▸ hw
          obtain ⟨z₂, hz₂C, hz₁₂'⟩ := exists_adj_of_two_le_outDegreeIn hsub_z₁ (by omega)
          have hz₂X : z₂ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₃.2 hz₂C
          have hz₂_le : outDegreeIn D (D.outNeighborSet x₃.1) z₂ ≤ 1 :=
            outDegreeIn_le_one_of_subset_singleton (a := x₁.1) fun w ⟨hz₂w, hwX3⟩ ↦ by
              rcases hx₃_set ▸ hwX3 with rfl | hwC
              · exact rfl
              · exfalso
                have hwX : w ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₃.2 hwC
                exact not_adj_of_path6 hant (nodup_RX hD (A := [x₃.1, x₁.1, x₂.1])
                  (Z := [z₁, z₂, w]) ⟨x₃.2, x₁.2, x₂.2⟩ ⟨hz₁X, hz₂X, hwX⟩
                  (by simp [Ne.symm h13, Ne.symm h23, h12]) (nodup_z3 hD hz₁₂' hz₂w))
                  hx₃₁ ha12 hz₁₂.1 hz₁₂' hz₂w hwC.1
          have hnot_z₂x₂ : ¬ D.Adj z₂ x₂.1 := fun hz₂x₂ ↦
            not_adj_of_path6 hant (nodup_v_split hD (A := [x₃.1, x₁.1]) (Z := [z₁, z₂])
              (B := [x₂.1]) ⟨x₃.2, x₁.2⟩ x₂.2 ⟨hz₁X, hz₂X⟩
              (by simp [Ne.symm h13, Ne.symm h23, h12]) (by simp [hD.isLoopless.ne_of_adj hz₁₂']))
              x₃.2 hx₃₁ hz₁₁.1 hz₁₂' hz₂x₂ x₂.2
          exact hno ⟨x₃.1, seymour_of_one hD (by omega) hz₂C.1 hx₂_sec3 hnot_z₂x₂⟩

private lemma hasSeymour_k6_len3 [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hδ : 7 ≤ D.minOutDegree) (hant : IsKAntiTransitive D 6) {v : V}
    (hv : D.outDegree v = D.minOutDegree) (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hnosink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    {P : List (D.outNeighborSet v)} (hP : (D.induce (D.outNeighborSet v)).IsDirectedPath P)
    (hmax : ∀ Q : List (D.outNeighborSet v),
      (D.induce (D.outNeighborSet v)).IsDirectedPath Q → Q.length ≤ P.length)
    (hlen3 : P.length = 3) : HasSeymourVertex D := by
  obtain ⟨r₀, r₁, r₂, hr₀, hr₁, hr₂, h01, h02, h12, ha01, ha12, ha20,
      hr₂_deg, hr₂_set, hcompl₀, hcompl₁, hcompl₂, hX_nc⟩ :=
    three_cycle_setup_of_longest_length_three hD hv hvv hnosink hP hmax hlen3
  have hX_ne : (D.secondOutNeighborSet v).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  have _ : Nonempty (D.secondOutNeighborSet v) := hX_ne.to_subtype
  obtain ⟨Q, hQ, hQmax⟩ := exists_longest_isDirectedPath (D.induce (D.secondOutNeighborSet v))
  have hQ_le : Q.length ≤ 3 := by
    by_contra hQ4
    have h4 : 4 ≤ Q.length := by omega
    have hQ4p : (D.induce (D.secondOutNeighborSet v)).IsDirectedPath (Q.take 4) :=
      hQ.take (by omega)
    have hQ4len : (Q.take 4).length = 4 := by simp [List.length_take, Nat.min_eq_left h4]
    rcases hQ4eq : Q.take 4 with _ | ⟨z₁, _ | ⟨z₂, _ | ⟨z₃, _ | ⟨z₄, _ | ⟨z₅, t⟩⟩⟩⟩⟩
    all_goals rw [hQ4eq] at hQ4p hQ4len
    all_goals try (simp at hQ4len; done)
    have hndQ := hQ4p.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true, or_false, Subtype.ext_iff] at hndQ
    obtain ⟨⟨hz12, hz13, hz14⟩, ⟨hz23, hz24⟩, hz34⟩ := hndQ
    have hch := hQ4p.isChain
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
      Digraph.induce_adj] at hch
    obtain ⟨ha12z, ha23z, ha34z⟩ := hch
    exact not_adj_of_path7 hant (nodup_RX hD (A := [r₀, r₁, r₂]) (Z := [z₁.1, z₂.1, z₃.1, z₄.1])
      ⟨hr₀, hr₁, hr₂⟩ ⟨z₁.2, z₂.2, z₃.2, z₄.2⟩ (by simp [h01, h02, h12])
      (by simp [hz12, hz13, hz14, hz23, hz24, hz34])) ha01 ha12
      ((Set.ext_iff.mp hcompl₂ z₁.1).mpr z₁.2).1 ha12z ha23z ha34z
      ((Set.ext_iff.mp hcompl₀ z₄.1).mpr z₄.2).1
  let z : D.secondOutNeighborSet v := Q.getLast hQ.ne_nil
  let z₀ : D.secondOutNeighborSet v := Q.head hQ.ne_nil
  have hr₀z : D.Adj r₀ z.1 := ((Set.ext_iff.mp hcompl₀ z.1).mpr z.2).1
  have hr₁z : D.Adj r₁ z.1 := ((Set.ext_iff.mp hcompl₁ z.1).mpr z.2).1
  have hr₂z : D.Adj r₂ z.1 := ((Set.ext_iff.mp hcompl₂ z.1).mpr z.2).1
  have hz_sub : outNeighborIn D (D.outNeighborSet r₂) z.1 ⊆ {z₀.1} := by
    intro w ⟨hzw, hw2⟩
    rcases hr₂_set ▸ hw2 with rfl | hwX
    · exact absurd hzw (hD hr₀z)
    · have hwQ : (⟨w, hwX⟩ : D.secondOutNeighborSet v) ∈ Q :=
        mem_of_longest_isDirectedPath_adj hQ hQmax (Digraph.induce_adj.mpr hzw)
      rcases Q with _ | ⟨q₀, _ | ⟨q₁, _ | ⟨q₂, _ | ⟨q₃, t⟩⟩⟩⟩
      · exact absurd rfl hQ.ne_nil
      · have hwq : w = q₀.1 := by simpa [Subtype.ext_iff] using hwQ
        exact absurd (hwq ▸ hzw) (hD.isLoopless.not_adj_self _)
      · have hq01 : D.Adj q₀.1 q₁.1 :=
          Digraph.induce_adj.mp (List.isChain_cons_cons.mp hQ.isChain).1
        rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff]
            using hwQ : w = q₀.1 ∨ w = q₁.1) with hq0 | hq1
        · exact absurd (hq0 ▸ hzw : D.Adj q₁.1 q₀.1) (hD hq01)
        · exact absurd (hq1 ▸ hzw : D.Adj q₁.1 q₁.1) (hD.isLoopless.not_adj_self _)
      · have hq12 : D.Adj q₁.1 q₂.1 := Digraph.induce_adj.mp
          (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hQ.isChain).2).1
        rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff]
            using hwQ : w = q₀.1 ∨ w = q₁.1 ∨ w = q₂.1) with hq0 | hq1 | hq2
        · exact Set.mem_singleton_iff.mpr hq0
        · exact absurd (hq1 ▸ hzw : D.Adj q₂.1 q₁.1) (hD hq12)
        · exact absurd (hq2 ▸ hzw : D.Adj q₂.1 q₂.1) (hD.isLoopless.not_adj_self _)
      · simp at hQ_le; omega
  have hz_le1 : outDegreeIn D (D.outNeighborSet r₂) z.1 ≤ 1 :=
    outDegreeIn_le_one_of_subset_singleton hz_sub
  have hr₁_sec : r₁ ∈ D.secondOutNeighborSet r₂ :=
    (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨r₀, ha20, ha01⟩, hD ha12⟩
  exact ⟨r₂, seymour_of_one hD (by omega) hr₂z hr₁_sec (hD hr₁z)⟩

private lemma hasSeymour_k6_len4 [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hδ : 7 ≤ D.minOutDegree) (hant : IsKAntiTransitive D 6) {v : V}
    (hv : D.outDegree v = D.minOutDegree) (hvv : D.secondOutDegree v ≤ D.minOutDegree - 1)
    (hnosink : ∀ r ∈ D.outNeighborSet v, 1 ≤ outDegreeIn D (D.outNeighborSet v) r)
    {P : List (D.outNeighborSet v)} (hP : (D.induce (D.outNeighborSet v)).IsDirectedPath P)
    (hmax : ∀ Q : List (D.outNeighborSet v),
      (D.induce (D.outNeighborSet v)).IsDirectedPath Q → Q.length ≤ P.length)
    (hlen4 : P.length = 4) : HasSeymourVertex D := by
  let R := D.outNeighborSet v; let X := D.secondOutNeighborSet v
  obtain ⟨x₀, x₁, x₂, x₃, h01, h02, h03, h12, h13, h23, ha01, ha12, ha23, hmax4, hmem3⟩ :=
    unpack_longest_path_four hP hmax hlen4
  by_cases ha30 : D.Adj x₃.1 x₀.1
  · obtain ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, ha01', ha02', ha03', ha12', ha13', ha23',
        haa01, haa12, haa23, haa30, ha₃_in, ha₃_deg1, ha₃_deg, ha₁_deg, _⟩ :=
      four_cycle_setup hD (by omega) hvv x₀.2 x₁.2 x₂.2 x₃.2 h01 h02 h03 h12 h13 h23
        ha01 ha12 ha23 ha30 hmax4
    have hcommon := le_ncard_commonOutCompl_two hD hv hvv ha₁ ha₃
    obtain ⟨z₁, hz₁₁, hz₁₃⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 <
      (outNeighborCompl D R a₁ ∩ outNeighborCompl D R a₃).ncard by dsimp only [R]; omega)
    have hz₁X : z₁ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD ha₃ hz₁₃
    have ha₁_sec : a₁ ∈ D.secondOutNeighborSet a₃ :=
      (mem_secondOutNeighborSet_iff_of_isOriented hD).mpr ⟨⟨a₀, haa30, haa01⟩, fun h ↦
        ha01' ((Set.mem_singleton_iff.mp (ha₃_in ▸ ⟨h, ha₁⟩)).symm)⟩
    have hva₂ : D.Adj v a₂ := ha₂; have hva₃ : D.Adj v a₃ := ha₃; have ha3z : D.Adj a₃ z₁ := hz₁₃.1
    refine ⟨a₃, seymour_three_step_one hD ha₃_deg ha₁_sec
      (outNeighborSet_eq_insert_compl ha₀ haa30 ha₃_in) hz₁₃ (hD hz₁₁.1) ?_ ?_⟩
    · intro z₂ hz₂C hz₁₂; refine Or.inl fun hz₂a₀ ↦ ?_
      have hz₂X : z₂ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD ha₃ hz₂C
      exact not_adj_v_split7 hD hant (A := [a₃]) (Z := [z₁, z₂]) (B := [a₀, a₁, a₂])
        ha₃ ⟨ha₀, ha₁, ha₂⟩ ⟨hz₁X, hz₂X⟩
        (by simp [ha03'.symm, ha13'.symm, ha23'.symm, ha01', ha02', ha12'])
        (by simp [hD.isLoopless.ne_of_adj hz₁₂]) (by simp [List.isChain_cons_cons, *]) ha₂
    · intro z₂ z₃ hz₂C hz₃C hz₁₂ hz₂₃
      have hz₂X : z₂ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD ha₃ hz₂C
      have hz₃X : z₃ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD ha₃ hz₃C
      refine ⟨fun hz₃a₀ ↦ not_adj_v_split7 hD hant (A := [a₂, a₃]) (Z := [z₁, z₂, z₃]) (B := [a₀])
          ⟨ha₂, ha₃⟩ ha₀ ⟨hz₁X, hz₂X, hz₃X⟩ (by simp [ha23', ha02'.symm, ha03'.symm])
          (nodup_z3 hD hz₁₂ hz₂₃) (by simp [List.isChain_cons_cons, *]) ha₀,
        fun hz₃a₁ ↦ not_adj_v_split7 hD hant (A := [a₃]) (Z := [z₁, z₂, z₃]) (B := [a₁, a₂])
          ha₃ ⟨ha₁, ha₂⟩ ⟨hz₁X, hz₂X, hz₃X⟩ (by simp [ha13'.symm, ha23'.symm, ha12'])
          (nodup_z3 hD hz₁₂ hz₂₃) (by simp [List.isChain_cons_cons, *]) ha₂,
        fun y hyC hyz₁ hz₃y ↦ ?_⟩
      have hyX : y ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD ha₃ hyC
      have ha1z : D.Adj a₁ z₁ := hz₁₁.1
      exact not_adj_RX7 hD hant (A := [a₃, a₀, a₁]) (Z := [z₁, z₂, z₃, y])
        ⟨ha₃, ha₀, ha₁⟩ ⟨hz₁X, hz₂X, hz₃X, hyX⟩ (by simp [ha03'.symm, ha13'.symm, ha01'])
        (nodup_z4 hD hz₁₂ hz₂₃ hz₃y hyz₁) (by simp [List.isChain_cons_cons, *]) hyC.1
  · obtain ⟨hx₃₁, hx₃_deg1, hx₃_deg, hx₃_set, hx₂_sec3⟩ :=
      four_path_noncycle_setup hD (by omega) hvv hnosink ha12 ha23 ha30 hmem3
    have hvx₀ : D.Adj v x₀.1 := x₀.2; have hvx₁ : D.Adj v x₁.1 := x₁.2
    have hvx₃ : D.Adj v x₃.1 := x₃.2
    by_cases hclaim : ∃ r₄ ∈ R, r₄ ≠ x₀.1 ∧ r₄ ≠ x₁.1 ∧ r₄ ≠ x₂.1 ∧ r₄ ≠ x₃.1 ∧ D.Adj x₂.1 r₄
    · obtain ⟨r₄, hr₄, h40, h41, h42, h43, ha24⟩ := hclaim
      obtain ⟨_, hr₄_deg1⟩ := outNeighborIn_ext_eq_x₁ hD hnosink h01 h02 h03 h12 h13 h23
        ha01 ha12 ha23 hmax4 hr₄ h40 h41 h42 h43 ha24
      have hx₂_deg_le : outDegreeIn D (D.outNeighborSet v) x₂.1 ≤ D.minOutDegree - 2 := by
        have h2 := outDegreeIn_le_sub_two (D := D) (u := x₂.1) x₁.2 x₂.2 h12
          (hD ha12) (hD.isLoopless.not_adj_self _)
        rw [← D.outDegree_def, hv] at h2; exact h2
      have hcommon := le_ncard_commonOutCompl_three hD hv hvv x₂.2 x₃.2 hr₄
      obtain ⟨z₁, ⟨hz₁₂, hz₁₃⟩, hz₁₄⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 <
        (outNeighborCompl D R x₂.1 ∩ outNeighborCompl D R x₃.1 ∩ outNeighborCompl D R r₄).ncard by
        dsimp only [R]; omega)
      have hz₁X : z₁ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₃.2 hz₁₃
      have hvr₄ : D.Adj v r₄ := hr₄; have ha2z : D.Adj x₂.1 z₁ := hz₁₂.1
      have ha4z : D.Adj r₄ z₁ := hz₁₄.1
      refine ⟨x₃.1, seymour_three_step_one hD hx₃_deg hx₂_sec3 hx₃_set hz₁₃ (hD hz₁₂.1) ?_ ?_⟩
      · intro z₂ hz₂C hz₁₂'; refine Or.inl fun hz₂x₁ ↦ ?_
        have hz₂X : z₂ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₃.2 hz₂C
        exact not_adj_v_split7 hD hant (A := [r₄]) (Z := [z₁, z₂]) (B := [x₁.1, x₂.1, x₃.1])
          hr₄ ⟨x₁.2, x₂.2, x₃.2⟩ ⟨hz₁X, hz₂X⟩ (by simp [h41, h42, h43, h12, h13, h23])
          (by simp [hD.isLoopless.ne_of_adj hz₁₂']) (by simp [List.isChain_cons_cons, *]) x₃.2
      · intro z₂ z₃ hz₂C hz₃C hz₁₂' hz₂₃
        have hz₂X : z₂ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₃.2 hz₂C
        have hz₃X : z₃ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₃.2 hz₃C
        refine ⟨fun hz₃x₁ ↦ not_adj_v_split7 hD hant (A := [r₄]) (Z := [z₁, z₂, z₃])
            (B := [x₁.1, x₂.1]) hr₄ ⟨x₁.2, x₂.2⟩ ⟨hz₁X, hz₂X, hz₃X⟩ (by simp [h41, h42, h12])
            (nodup_z3 hD hz₁₂' hz₂₃) (by simp [List.isChain_cons_cons, *]) x₂.2,
          fun hz₃x₂ ↦ not_adj_v_split7 hD hant (A := [r₄]) (Z := [z₁, z₂, z₃]) (B := [x₂.1, x₃.1])
            hr₄ ⟨x₂.2, x₃.2⟩ ⟨hz₁X, hz₂X, hz₃X⟩ (by simp [h42, h43, h23])
            (nodup_z3 hD hz₁₂' hz₂₃) (by simp [List.isChain_cons_cons, *]) x₃.2,
          fun y hyC hyz₁ hz₃y ↦ ?_⟩
        have hyX : y ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₃.2 hyC
        exact not_adj_RX7 hD hant (A := [x₃.1, x₁.1, x₂.1]) (Z := [z₁, z₂, z₃, y])
          ⟨x₃.2, x₁.2, x₂.2⟩ ⟨hz₁X, hz₂X, hz₃X, hyX⟩ (by simp [Ne.symm h13, Ne.symm h23, h12])
          (nodup_z4 hD hz₁₂' hz₂₃ hz₃y hyz₁) (by simp [List.isChain_cons_cons, *]) hyC.1
    · push Not at hclaim
      have hx₂_deg2 : outDegreeIn D (D.outNeighborSet v) x₂.1 ≤ 2 :=
        outDegreeIn_le_two_of_subset_pair h03 fun w ⟨hx₂w, hwR⟩ ↦ by
          by_contra hw_not
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw_not
          exact hclaim w hwR hw_not.1 (fun h ↦ hD ha12 (h ▸ hx₂w))
            (fun h ↦ hD.isLoopless.not_adj_self x₂.1 (h ▸ hx₂w)) hw_not.2 hx₂w
      have hx₁_deg_le : outDegreeIn D (D.outNeighborSet v) x₁.1 ≤ D.minOutDegree - 3 := by
        have h3 := outDegreeIn_le_sub_three (D := D) (u := x₁.1) x₀.2 x₁.2 x₃.2
          h01 h03 h13 (hD ha01) (hD.isLoopless.not_adj_self _) (hD hx₃₁)
        rw [← D.outDegree_def, hv] at h3; exact h3
      have hcommon := le_ncard_commonOutCompl_three hD hv hvv x₁.2 x₂.2 x₃.2
      obtain ⟨z₁, ⟨hz₁₁, hz₁₂⟩, hz₁₃⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 <
        (outNeighborCompl D R x₁.1 ∩ outNeighborCompl D R x₂.1 ∩ outNeighborCompl D R x₃.1).ncard by
        dsimp only [R]; omega)
      have hz₁X : z₁ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₃.2 hz₁₃
      have ha1z : D.Adj x₁.1 z₁ := hz₁₁.1; have ha2z : D.Adj x₂.1 z₁ := hz₁₂.1
      have ha3z : D.Adj x₃.1 z₁ := hz₁₃.1
      refine ⟨x₃.1, seymour_three_step_one hD hx₃_deg hx₂_sec3 hx₃_set hz₁₃ (hD hz₁₂.1) ?_ ?_⟩
      · intro z₂ hz₂C hz₁₂'; refine Or.inr fun hz₂x₂ ↦ ?_
        have hz₂X : z₂ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₃.2 hz₂C
        exact not_adj_v_split7 hD hant (A := [x₀.1, x₁.1]) (Z := [z₁, z₂]) (B := [x₂.1, x₃.1])
          ⟨x₀.2, x₁.2⟩ ⟨x₂.2, x₃.2⟩ ⟨hz₁X, hz₂X⟩ (by simp [h01, h02, h03, h12, h13, h23])
          (by simp [hD.isLoopless.ne_of_adj hz₁₂']) (by simp [List.isChain_cons_cons, *]) x₃.2
      · intro z₂ z₃ hz₂C hz₃C hz₁₂' hz₂₃
        have hz₂X : z₂ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₃.2 hz₂C
        have hz₃X : z₃ ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₃.2 hz₃C
        refine ⟨fun hz₃x₁ ↦ not_adj_v_split7 hD hant (A := [x₃.1]) (Z := [z₁, z₂, z₃])
            (B := [x₁.1, x₂.1]) x₃.2 ⟨x₁.2, x₂.2⟩ ⟨hz₁X, hz₂X, hz₃X⟩
            (by simp [Ne.symm h13, Ne.symm h23, h12]) (nodup_z3 hD hz₁₂' hz₂₃)
            (by simp [List.isChain_cons_cons, *]) x₂.2,
          fun hz₃x₂ ↦ not_adj_v_split7 hD hant (A := [x₁.1]) (Z := [z₁, z₂, z₃]) (B := [x₂.1, x₃.1])
            x₁.2 ⟨x₂.2, x₃.2⟩ ⟨hz₁X, hz₂X, hz₃X⟩ (by simp [h12, h13, h23])
            (nodup_z3 hD hz₁₂' hz₂₃) (by simp [List.isChain_cons_cons, *]) x₃.2,
          fun y hyC hyz₁ hz₃y ↦ ?_⟩
        have hyX : y ∈ X := outNeighborCompl_subset_secondOutNeighborSet hD x₃.2 hyC
        exact not_adj_RX7 hD hant (A := [x₃.1, x₁.1, x₂.1]) (Z := [z₁, z₂, z₃, y])
          ⟨x₃.2, x₁.2, x₂.2⟩ ⟨hz₁X, hz₂X, hz₃X, hyX⟩ (by simp [Ne.symm h13, Ne.symm h23, h12])
          (nodup_z4 hD hz₁₂' hz₂₃ hz₃y hyz₁) (by simp [List.isChain_cons_cons, *]) hyC.1

private lemma hasSeymour_k6 [Fintype V] [Nonempty V] {D : Digraph V} (hD : D.IsOriented)
    (hδ : 7 ≤ D.minOutDegree) (hant : IsKAntiTransitive D 6) : HasSeymourVertex D := by
  by_contra hno
  obtain ⟨v, P, hv, hvv, hnosink, _, hP, hmax, h3⟩ :=
    exists_longest_in_outNeighborSet_of_no_seymour hD hδ hno
  have hle5 : P.length ≤ 5 :=
    length_le_of_isDirectedPath_induce_outNeighborSet hD (by omega) hant v hP
  by_cases hlen3 : P.length = 3
  · exact hno (hasSeymour_k6_len3 hD hδ hant hv hvv hnosink hP hmax hlen3)
  · by_cases hlen4 : P.length = 4
    · exact hno (hasSeymour_k6_len4 hD hδ hant hv hvv hnosink hP hmax hlen4)
    · exact hno (hasSeymour_k6_len5 hD hδ hant hv hvv hnosink hP hmax (by omega))

end SmallAntiTransitiveCases

/-- Every finite nonempty `k`-anti-transitive oriented graph with `1 ≤ k ≤ 3` has a Seymour
vertex. -/
theorem hasSeymourVertex_of_isKAntiTransitive_of_le_three {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsOriented) {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (hant : IsKAntiTransitive D k) : HasSeymourVertex D := by
  classical
  by_cases hk : k = 1
  · subst hk
    let v : V := Classical.arbitrary V
    by_cases hv0 : D.outDegree v = 0
    · exact ⟨v, Digraph.isSeymourVertex_of_outDegree_eq_zero hv0⟩
    · obtain ⟨u, hvu⟩ := D.outDegree_pos_iff.mp (Nat.pos_of_ne_zero hv0)
      have hne : v ≠ u := hD.isLoopless.ne_of_adj hvu
      have hpath : D.IsDirectedPathFromTo [v, u] v u :=
        ⟨⟨by simp, by simp [hne], List.isChain_cons_cons.mpr ⟨hvu, List.isChain_singleton u⟩⟩,
          rfl, rfl⟩
      exact absurd hvu (hant.not_adj_of_path hpath rfl)
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨v, hv⟩ := Nat.sInf_mem (Set.range_nonempty D.outDegree)
    rw [← Digraph.minOutDegree_def] at hv
    by_cases hv0 : D.outDegree v = 0
    · exact ⟨v, Digraph.isSeymourVertex_of_outDegree_eq_zero hv0⟩
    · obtain ⟨x, hx⟩ := D.outDegree_pos_iff.mp (Nat.pos_of_ne_zero hv0)
      let R := D.outNeighborSet v
      by_cases hsink : ∃ r : R, (D.induce R).outDegree r = 0
      · obtain ⟨r, hr⟩ := hsink
        exact ⟨v, seymourVertex_of_outDegree_induce_eq_zero hD hv hr⟩
      · exfalso
        have hnosink : ∀ r : R, ∃ y : R, (D.induce R).Adj r y := by
          intro r
          have hpos : 0 < (D.induce R).outDegree r := Nat.pos_of_ne_zero fun h0 ↦ hsink ⟨r, h0⟩
          exact (D.induce R).outDegree_pos_iff.mp hpos
        let r₀ : R := ⟨x, hx⟩
        obtain ⟨r₁, h01⟩ := hnosink r₀
        obtain ⟨r₂, h12⟩ := hnosink r₁
        have ⟨hne01, hne02, hne12⟩ := ne_of_adj₂ (hD.induce R) h01 h12
        have hP : (D.induce R).IsDirectedPath [r₀, r₁, r₂] :=
          ⟨by simp, by simp [hne01, hne02, hne12],
            List.isChain_cons_cons.mpr ⟨h01, List.isChain_cons_cons.mpr
              ⟨h12, List.isChain_singleton r₂⟩⟩⟩
        have hle := length_le_of_isDirectedPath_induce_outNeighborSet hD hk2 hant v hP
        simp only [List.length_cons, List.length_nil] at hle
        omega

/-- Every finite nonempty `k`-anti-transitive oriented graph with `1 ≤ k ≤ 6` and minimum
out-degree `7 ≤ D.minOutDegree` has a Seymour vertex. -/
theorem hasSeymourVertex_of_isKAntiTransitive_of_le_six_of_seven_le {V : Type*}
    [Fintype V] [Nonempty V] {D : Digraph V} (hD : D.IsOriented) {k : ℕ}
    (hk1 : 1 ≤ k) (hk6 : k ≤ 6) (hδ : 7 ≤ D.minOutDegree)
    (hant : IsKAntiTransitive D k) : HasSeymourVertex D := by
  by_cases hk3 : k ≤ 3
  · exact hasSeymourVertex_of_isKAntiTransitive_of_le_three hD hk1 hk3 hant
  · by_cases hk4 : k = 4
    · subst hk4; exact hasSeymour_k4 hD hδ hant
    · by_cases hk5 : k = 5
      · subst hk5; exact hasSeymour_k5 hD hδ hant
      · have hk6' : k = 6 := by omega
        subst hk6'; exact hasSeymour_k6 hD hδ hant

end Papers.arxiv_2405_17797
