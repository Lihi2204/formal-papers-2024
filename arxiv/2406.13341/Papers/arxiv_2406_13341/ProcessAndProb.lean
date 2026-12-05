module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kang, Michael Missethan, Dominik
   Schmid, "Bootstrap Percolation on the High-Dimensional Hamming Graph", arXiv:2406.13341,
   https://arxiv.org/abs/2406.13341v1, DOI: https://doi.org/10.1137/24m1670937. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13341.Deterministic

/-!
# Bootstrap Process View, Witnessing Quadruples, VBK, and Second Moment

Formalizes Sections 2.1 and 2.3 of Kang, Missethan, and Schmid
(*Bootstrap percolation on the high-dimensional Hamming graph*, `arXiv:2406.13341v1`):

- `lem_bootstrapprozess` (`\label{lem:bootstrapprozess}`, Case-1 repaired) plus literal
  counterexamples `lem_bootstrapprozess_literal_false_of_non_projection` and
  `lem_bootstrapprozess_literal_order_false`
- `lem_wittnessingquad`
- `lem_vandenbergkesten`
- `secondMoment_zero_prob_le` and `lem_secondmoment` (`\label{lem:secondmoment}`, Alon–Spencer
  Corollary 4.3.4)
-/

public section

open Finset Filter Function MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators Topology

namespace Papers.arxiv_2406_13341

section BootstrapProcessAndWitness

/-- **Lemma (`\label{lem:bootstrapprozess}`, Case-1 repaired)**:
For every nonempty internally spanned **projection** `H ∈ ℋ_A` (`2 ≤ k`), with
`s = |A ∩ H| - 1`, there exist families `S₀, …, S_s` starting from `S₀ = {{v} | v ∈ A ∩ H}`,
merging two distinct projections `H', H'' ∈ S_i` at distance `≤ 2` via
`S_{i+1} = (S_i \ {H', H''}) ∪ {[H' ∪ H'']}`, consisting of disjointly internally spanned
projections contained in `H`, and ending at `S_s = {H}`. -/
theorem lem_bootstrapprozess {n k : ℕ} (hk : 2 ≤ k) {A H : Finset (Fin n → Fin k)}
    (hH_proj : IsProjection n k H) (hH_span : IsInternallySpanned (uniformHammingGraph n k) 2 A H) :
    let G := uniformHammingGraph n k
    let s := (A ∩ H).card - 1
    1 ≤ (A ∩ H).card ∧
    ∃ S : Fin (s + 1) → Finset (Finset (Fin n → Fin k)),
      S 0 = (A ∩ H).image (fun v ↦ ({v} : Finset (Fin n → Fin k))) ∧
      (∀ i : Fin s, ∃ H' ∈ S i.castSucc, ∃ H'' ∈ S i.castSucc, H' ≠ H'' ∧
        vertexSetDist G H' H'' ≤ 2 ∧
        S i.succ = (S i.castSucc \ {H', H''}) ∪ {bpClosure G 2 (H' ∪ H'')}) ∧
      (∀ i : Fin (s + 1), ∀ U ∈ S i, IsProjection n k U ∧ U ⊆ H) ∧
      (∀ i : Fin (s + 1), FamilyDisjointlyInternallySpanned G 2 (A ∩ H) (fun U : S i ↦ U.1)) ∧
      S (Fin.last s) = {H} := by
  classical
  let G := uniformHammingGraph n k
  rw [isInternallySpanned_iff] at hH_span
  have hAH_nonempty : (A ∩ H).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcl0 : bpClosure G 2 (∅ : Finset (Fin n → Fin k)) = ∅ := by
      rw [← isBpClosed_iff, isBpClosed_iff_forall_lt]
      intro v _; simp
    have hHempty : H = ∅ := hH_span.trans (hemp ▸ hcl0)
    exact hH_proj.nonempty.ne_empty hHempty
  have hcard_pos : 1 ≤ (A ∩ H).card := hAH_nonempty.card_pos
  set s := (A ∩ H).card - 1
  have hcard_eq : (A ∩ H).card = s + 1 := by omega
  refine ⟨hcard_pos, ?_⟩
  let Inv (r : ℕ) (F : Finset (Finset (Fin n → Fin k))) : Prop :=
    F.card = s + 1 - r ∧
    (∀ U ∈ F, IsProjection n k U ∧ U ⊆ H) ∧
    FamilyDisjointlyInternallySpanned G 2 (A ∩ H) (fun U : F ↦ U.1) ∧
    bpClosure G 2 (F.biUnion id) = H
  have hS0 : Inv 0 ((A ∩ H).image (fun v ↦ ({v} : Finset (Fin n → Fin k)))) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.singleton_injective h), hcard_eq]
      omega
    · intro U hU
      rw [Finset.mem_image] at hU
      obtain ⟨v, hv, rfl⟩ := hU
      exact ⟨isProjection_singleton v, Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hv).2⟩
    · rw [familyDisjointlyInternallySpanned_iff]
      let fam : ((A ∩ H).image (fun v ↦ ({v} : Finset (Fin n → Fin k)))) →
          Finset (Fin n → Fin k) := fun U ↦ U.1
      refine ⟨fam, ?_, ?_, ?_⟩
      · intro U
        have hU := U.2
        rw [Finset.mem_image] at hU
        obtain ⟨v, hv, hv_eq⟩ := hU
        change U.1 ⊆ A ∩ H
        rw [← hv_eq]
        exact Finset.singleton_subset_iff.mpr hv
      · intro U₁ U₂ hne
        have h1 := U₁.2
        have h2 := U₂.2
        rw [Finset.mem_image] at h1 h2
        obtain ⟨v₁, _, hv₁⟩ := h1
        obtain ⟨v₂, _, hv₂⟩ := h2
        change Disjoint U₁.1 U₂.1
        rw [← hv₁, ← hv₂, Finset.disjoint_singleton]
        intro heq
        apply hne
        exact Subtype.ext (hv₁.symm.trans (by rw [heq]; exact hv₂))
      · intro U
        have hU := U.2
        rw [Finset.mem_image] at hU
        obtain ⟨v, _, hv_eq⟩ := hU
        change IsInternallySpanned G 2 (U.1) (U.1)
        rw [isInternallySpanned_iff, Finset.inter_self, ← hv_eq]
        exact (isBpClosed_iff.mp (lem_projclosed (isProjection_singleton v))).symm
    · have hbi : ((A ∩ H).image (fun v ↦ ({v} : Finset (Fin n → Fin k)))).biUnion id = A ∩ H := by
        ext v; simp
      rw [hbi]
      exact hH_span.symm
  have hstep : ∀ (r : ℕ) (F : Finset (Finset (Fin n → Fin k))), r < s → Inv r F →
      ∃ H' ∈ F, ∃ H'' ∈ F, H' ≠ H'' ∧ vertexSetDist G H' H'' ≤ 2 ∧
        Inv (r + 1) ((F \ {H', H''}) ∪ {bpClosure G 2 (H' ∪ H'')}) := by
    intro r F hrs ⟨hcardF, hprojF, hfamF, hclF⟩
    have h2le : 2 ≤ F.card := by omega
    have hex_pair : ∃ H' ∈ F, ∃ H'' ∈ F, H' ≠ H'' ∧ vertexSetDist G H' H'' ≤ 2 ∧
        bpClosure G 2 (H' ∪ H'') ∉ (F \ {H', H''}) := by
      by_cases hchain : ∃ H' ∈ F, ∃ H'' ∈ F, H' ≠ H'' ∧ H' ⊆ H''
      · obtain ⟨H', hH', H'', hH'', hne, hsub⟩ := hchain
        have hcl_eq : bpClosure G 2 (H' ∪ H'') = H'' := by
          rw [Finset.union_eq_right.mpr hsub]
          exact isBpClosed_iff.mp (lem_projclosed (hprojF H'' hH'').1)
        have hdist0 : vertexSetDist G H' H'' = 0 := by
          obtain ⟨v, hv⟩ := (hprojF H' hH').1.nonempty
          exact vertexSetDist_eq_zero_of_inter G hv (hsub hv)
        refine ⟨H', hH', H'', hH'', hne, by omega, ?_⟩
        rw [hcl_eq]
        simp
      · push Not at hchain
        have hex_dist : ∃ H' ∈ F, ∃ H'' ∈ F, H' ≠ H'' ∧ vertexSetDist G H' H'' ≤ 2 := by
          by_contra hfar
          push Not at hfar
          have hclosed_union : IsBpClosed G 2 (F.biUnion id) := by
            rw [isBpClosed_iff_forall_lt]
            intro v hv
            by_cases hex_adj : ∃ U₀ ∈ F, ∃ w₀ ∈ U₀, G.Adj v w₀
            · obtain ⟨U₀, hU₀, w₀, hw₀, hadj₀⟩ := hex_adj
              have hfilt : {w ∈ F.biUnion id | G.Adj v w} = {w ∈ U₀ | G.Adj v w} := by
                ext w
                simp only [mem_filter, mem_biUnion, id_eq]
                constructor
                · rintro ⟨⟨U₁, hU₁, hw₁⟩, hadj₁⟩
                  have hU_eq : U₁ = U₀ := by
                    by_contra hne
                    have hle : vertexSetDist G U₀ U₁ ≤ G.dist w₀ w := vertexSetDist_le G hw₀ hw₁
                    rw [dist_uniformHammingGraph] at hle
                    have hd0 : hammingDist v w₀ = 1 :=
                      (uniformHammingGraph_adj_iff_hammingDist_eq_one).mp hadj₀
                    have hd1 : hammingDist v w = 1 :=
                      (uniformHammingGraph_adj_iff_hammingDist_eq_one).mp hadj₁
                    have htri : hammingDist w₀ w ≤ hammingDist w₀ v + hammingDist v w :=
                      hammingDist_triangle w₀ v w
                    rw [hammingDist_comm w₀ v, hd0, hd1] at htri
                    have hlt := hfar U₀ hU₀ U₁ hU₁ (fun h ↦ hne h.symm)
                    omega
                  exact ⟨hU_eq ▸ hw₁, hadj₁⟩
                · rintro ⟨hw, hadj⟩
                  exact ⟨⟨U₀, hU₀, hw⟩, hadj⟩
              rw [hfilt]
              have hv_not_U₀ : v ∉ U₀ := fun hmem ↦ hv (Finset.mem_biUnion.mpr ⟨U₀, hU₀, hmem⟩)
              exact (isBpClosed_iff_forall_lt.mp (lem_projclosed (hprojF U₀ hU₀).1)) v hv_not_U₀
            · push Not at hex_adj
              have hfilt : {w ∈ F.biUnion id | G.Adj v w} = ∅ := by
                ext w
                simp only [mem_filter, mem_biUnion, id_eq, notMem_empty, iff_false, not_and]
                rintro ⟨U₀, hU₀, hw⟩
                exact hex_adj U₀ hU₀ w hw
              rw [hfilt, Finset.card_empty]
              omega
          have hunion_eq : F.biUnion id = H := (isBpClosed_iff.mp hclosed_union).symm.trans hclF
          obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
          obtain ⟨u₁, hu₁⟩ := (hprojF U₁ hU₁).1.nonempty
          obtain ⟨u₂, hu₂⟩ := (hprojF U₂ hU₂).1.nonempty
          have hH_proj' := hH_proj
          rw [isProjection_iff] at hH_proj'
          obtain ⟨F_H, b_H, rfl⟩ := hH_proj'
          have hU₁_H : U₁ ⊆ projSubcube F_H b_H := (hprojF U₁ hU₁).2
          have hU₂_H : U₂ ⊆ projSubcube F_H b_H := (hprojF U₂ hU₂).2
          have hu₁_H := hU₁_H hu₁
          have hu₂_H := hU₂_H hu₂
          have hwalk_cross : ∀ S : Finset (Fin n),
              ∀ x ∈ projSubcube F_H b_H,
                (∀ i, i ∉ S → x i = u₁ i) → x ∈ U₁ ∨
                  ∃ a ∈ U₁, ∃ b ∈ projSubcube F_H b_H, b ∉ U₁ ∧ G.Adj a b := by
            intro S
            induction S using Finset.induction_on with
            | empty =>
              intro x _ hx
              have : x = u₁ := funext fun i ↦ hx i (Finset.notMem_empty i)
              exact Or.inl (this ▸ hu₁)
            | @insert i S hi_not_S ih =>
              intro x hx_H hx_S
              let x' := Function.update x i (u₁ i)
              have hx'_H : x' ∈ projSubcube F_H b_H := by
                refine mem_projSubcube.mpr fun j hj ↦ ?_
                by_cases hji : j = i
                · subst hji
                  simp only [x', Function.update_self]
                  exact mem_projSubcube.mp hu₁_H j hj
                · simp only [x', Function.update_of_ne hji]
                  exact mem_projSubcube.mp hx_H j hj
              have hx'_S : ∀ j, j ∉ S → x' j = u₁ j := by
                intro j hj
                by_cases hji : j = i
                · subst hji; simp [x']
                · simp only [x', Function.update_of_ne hji]
                  exact hx_S j fun hmem ↦ by
                    rcases Finset.mem_insert.mp hmem with rfl | hjS <;> contradiction
              rcases ih x' hx'_H hx'_S with hx'_U₁ | ⟨a, ha, b, hbH, hbnot, hadj⟩
              · by_cases hx_U₁ : x ∈ U₁
                · exact Or.inl hx_U₁
                · refine Or.inr ⟨x', hx'_U₁, x, hx_H, hx_U₁, ?_⟩
                  rw [uniformHammingGraph_adj]
                  have hne : x' i ≠ x i := fun h ↦ by
                    have hxeq : x = x' := funext fun j ↦ by
                      by_cases hji : j = i
                      · subst hji; exact h.symm
                      · simp [x', hji]
                    exact hx_U₁ (hxeq ▸ hx'_U₁)
                  exact ⟨i, hne, fun j hj ↦ (Function.update_of_ne hj (u₁ i) x)⟩
              · exact Or.inr ⟨a, ha, b, hbH, hbnot, hadj⟩
          have hu₂_agree : ∀ i, i ∉ Finset.univ → u₂ i = u₁ i :=
            fun i hi ↦ (hi (Finset.mem_univ i)).elim
          rcases hwalk_cross Finset.univ u₂ hu₂_H hu₂_agree with
            hu₂_U₁ | ⟨a, haU₁, b, hbH, hb_not_U₁, hadj⟩
          · have h0 : vertexSetDist G U₁ U₂ = 0 := vertexSetDist_eq_zero_of_inter G hu₂_U₁ hu₂
            have := hfar U₁ hU₁ U₂ hU₂ hU₁₂
            omega
          · have hb_in_union : b ∈ F.biUnion id := hunion_eq ▸ hbH
            rw [Finset.mem_biUnion] at hb_in_union
            obtain ⟨U₃, hU₃, hbU₃⟩ := hb_in_union
            have hU₁₃ : U₁ ≠ U₃ := fun h ↦ hb_not_U₁ (h ▸ hbU₃)
            have hle : vertexSetDist G U₁ U₃ ≤ G.dist a b := vertexSetDist_le G haU₁ hbU₃
            dsimp only [G] at hle
            rw [dist_uniformHammingGraph, (uniformHammingGraph_adj_iff_hammingDist_eq_one).mp hadj]
              at hle
            have := hfar U₁ hU₁ U₃ hU₃ hU₁₃
            dsimp only [G] at this
            omega
        obtain ⟨H', hH', H'', hH'', hne, hdist⟩ := hex_dist
        refine ⟨H', hH', H'', hH'', hne, hdist, fun hmem ↦ ?_⟩
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hmem
        have hsub_M : H' ⊆ bpClosure G 2 (H' ∪ H'') :=
          Finset.subset_union_left.trans (subset_bpClosure G 2 _)
        exact hchain H' hH' (bpClosure G 2 (H' ∪ H'')) hmem.1
          (fun h ↦ hmem.2 (Or.inl h.symm)) hsub_M
    obtain ⟨H', hH', H'', hH'', hne, hdist, hnot_in⟩ := hex_pair
    refine ⟨H', hH', H'', hH'', hne, hdist, ?_⟩
    let M := bpClosure G 2 (H' ∪ H'')
    let F' := (F \ {H', H''}) ∪ {M}
    have hM_span := lem_projections_span_projection hk (hprojF H' hH').1 (hprojF H'' hH'').1 hdist
    have hM_proj : IsProjection n k M := by
      obtain ⟨M', hM'_proj, _, hM'_eq⟩ := hM_span
      rwa [← hM'_eq] at hM'_proj
    have hM_sub_H : M ⊆ H :=
      bpClosure_subset_of_isBpClosed (Finset.union_subset (hprojF H' hH').2 (hprojF H'' hH'').2)
        (lem_projclosed hH_proj)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hpair_sub : ({H', H''} : Finset (Finset (Fin n → Fin k))) ⊆ F := fun X hX ↦ by
        simp only [mem_insert, mem_singleton] at hX
        rcases hX with rfl | rfl <;> assumption
      rw [Finset.union_singleton, Finset.card_insert_of_notMem hnot_in,
        Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hne]
      omega
    · intro U hU
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at hU
      rcases hU with ⟨hUF, _⟩ | rfl
      · exact hprojF U hUF
      · exact ⟨hM_proj, hM_sub_H⟩
    · rw [familyDisjointlyInternallySpanned_iff] at hfamF ⊢
      obtain ⟨fam, hfam_sub, hfam_disj, hfam_span⟩ := hfamF
      let f1 := fam ⟨H', hH'⟩
      let f2 := fam ⟨H'', hH''⟩
      let fam' : F' → Finset (Fin n → Fin k) := fun U ↦
        if h : U.1 ∈ F \ {H', H''} then fam ⟨U.1, (Finset.mem_sdiff.mp h).1⟩ else f1 ∪ f2
      refine ⟨fam', ?_, ?_, ?_⟩
      · intro U
        dsimp only [fam']
        split_ifs with h
        · exact hfam_sub _
        · exact Finset.union_subset (hfam_sub ⟨H', hH'⟩) (hfam_sub ⟨H'', hH''⟩)
      · intro U₁ U₂ hU₁₂
        dsimp only [Function.onFun]
        by_cases h1 : U₁.1 ∈ F \ {H', H''} <;> by_cases h2 : U₂.1 ∈ F \ {H', H''}
        · have hf1 : fam' U₁ = fam ⟨U₁.1, (Finset.mem_sdiff.mp h1).1⟩ := by
            dsimp only [fam']; exact dite_eq_left h1
          have hf2 : fam' U₂ = fam ⟨U₂.1, (Finset.mem_sdiff.mp h2).1⟩ := by
            dsimp only [fam']; exact dite_eq_left h2
          rw [hf1, hf2]
          refine hfam_disj ?_
          intro hsub
          apply hU₁₂
          exact Subtype.ext (congrArg (fun x : ↥F ↦ x.1) hsub)
        · have hf1 : fam' U₁ = fam ⟨U₁.1, (Finset.mem_sdiff.mp h1).1⟩ := by
            dsimp only [fam']; exact dite_eq_left h1
          have hf2 : fam' U₂ = f1 ∪ f2 := by
            dsimp only [fam']; exact dite_eq_right h2
          rw [hf1, hf2]
          have hU₁_ne : U₁.1 ≠ H' ∧ U₁.1 ≠ H'' := by
            have hn := (Finset.mem_sdiff.mp h1).2
            simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hn
          refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
          · exact hfam_disj (fun h ↦ hU₁_ne.1 (congrArg (fun x : ↥F ↦ x.1) h))
          · exact hfam_disj (fun h ↦ hU₁_ne.2 (congrArg (fun x : ↥F ↦ x.1) h))
        · have hf1 : fam' U₁ = f1 ∪ f2 := by
            dsimp only [fam']; exact dite_eq_right h1
          have hf2 : fam' U₂ = fam ⟨U₂.1, (Finset.mem_sdiff.mp h2).1⟩ := by
            dsimp only [fam']; exact dite_eq_left h2
          rw [hf1, hf2]
          have hU₂_ne : U₂.1 ≠ H' ∧ U₂.1 ≠ H'' := by
            have hn := (Finset.mem_sdiff.mp h2).2
            simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hn
          refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
          · exact hfam_disj (fun h ↦ hU₂_ne.1 (congrArg (fun x : ↥F ↦ x.1) h.symm))
          · exact hfam_disj (fun h ↦ hU₂_ne.2 (congrArg (fun x : ↥F ↦ x.1) h.symm))
        · exfalso
          apply hU₁₂
          have hU₁M : U₁.1 = M := by
            have hu := U₁.2
            rw [Finset.mem_union, Finset.mem_singleton] at hu
            exact hu.resolve_left h1
          have hU₂M : U₂.1 = M := by
            have hu := U₂.2
            rw [Finset.mem_union, Finset.mem_singleton] at hu
            exact hu.resolve_left h2
          exact Subtype.ext (hU₁M.trans hU₂M.symm)
      · intro U
        dsimp only [fam']
        split_ifs with h
        · exact hfam_span ⟨U.1, (Finset.mem_sdiff.mp h).1⟩
        · have hUM : U.1 = M := by
            have hu := U.2
            rw [Finset.mem_union, Finset.mem_singleton] at hu
            exact hu.resolve_left h
          rw [hUM, isInternallySpanned_iff]
          refine Finset.Subset.antisymm ?_
            (bpClosure_subset_of_isBpClosed Finset.inter_subset_right (lem_projclosed hM_proj))
          have hspan1 : H' ⊆ bpClosure G 2 ((f1 ∪ f2) ∩ M) := by
            have h1 := hfam_span ⟨H', hH'⟩
            rw [isInternallySpanned_iff] at h1
            dsimp only at h1
            conv_lhs => rw [h1]
            refine bpClosure_mono G 2 (Finset.inter_subset_inter Finset.subset_union_left ?_)
            exact Finset.subset_union_left.trans (subset_bpClosure G 2 _)
          have hspan2 : H'' ⊆ bpClosure G 2 ((f1 ∪ f2) ∩ M) := by
            have h2 := hfam_span ⟨H'', hH''⟩
            rw [isInternallySpanned_iff] at h2
            dsimp only at h2
            conv_lhs => rw [h2]
            refine bpClosure_mono G 2 (Finset.inter_subset_inter Finset.subset_union_right ?_)
            exact Finset.subset_union_right.trans (subset_bpClosure G 2 _)
          exact (bpClosure_mono G 2 (Finset.union_subset hspan1 hspan2)).trans_eq
            (bpClosure_idem G 2 _)
    · refine Finset.Subset.antisymm ?_ ?_
      · have hbi_sub : F'.biUnion id ⊆ H := by
          intro x hx
          rw [Finset.mem_biUnion] at hx
          obtain ⟨U, hU, hxU⟩ := hx
          rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at hU
          rcases hU with ⟨hUF, _⟩ | rfl
          · exact (hprojF U hUF).2 hxU
          · exact hM_sub_H hxU
        exact bpClosure_subset_of_isBpClosed hbi_sub (lem_projclosed hH_proj)
      · rw [← hclF]
        have hbi_cl : F.biUnion id ⊆ bpClosure G 2 (F'.biUnion id) := by
          intro x hx
          rw [Finset.mem_biUnion] at hx
          obtain ⟨U, hUF, hxU⟩ := hx
          by_cases hU_pair : U = H' ∨ U = H''
          · refine subset_bpClosure G 2 (F'.biUnion id) ?_
            refine Finset.mem_biUnion.mpr ⟨M, Finset.mem_union_right _ (mem_singleton_self M), ?_⟩
            refine subset_bpClosure G 2 (H' ∪ H'') ?_
            rcases hU_pair with rfl | rfl
            · exact Finset.mem_union_left H'' hxU
            · exact Finset.mem_union_right H' hxU
          · refine subset_bpClosure G 2 (F'.biUnion id) ?_
            refine Finset.mem_biUnion.mpr ⟨U, Finset.mem_union_left _ ?_, hxU⟩
            refine Finset.mem_sdiff.mpr ⟨hUF, fun hmem ↦ ?_⟩
            rw [Finset.mem_insert, Finset.mem_singleton] at hmem
            exact hU_pair hmem
        exact (bpClosure_mono G 2 hbi_cl).trans_eq (bpClosure_idem G 2 _)
  let buildFamily : ∀ r : ℕ, r ≤ s → {F : Finset (Finset (Fin n → Fin k)) // Inv r F} :=
    Nat.rec (fun _ ↦ ⟨_, hS0⟩) fun r ih hr ↦
      let prev := ih (Nat.le_of_succ_le hr)
      let ex := hstep r prev.1 (by omega) prev.2
      let H' := ex.choose
      let H'' := (ex.choose_spec.2).choose
      ⟨(prev.1 \ {H', H''}) ∪ {bpClosure G 2 (H' ∪ H'')},
        ((ex.choose_spec.2).choose_spec.2.2.2)⟩
  let S : Fin (s + 1) → Finset (Finset (Fin n → Fin k)) :=
    fun i ↦ (buildFamily i.1 (Nat.le_of_lt_succ i.isLt)).1
  have hS_inv : ∀ i : Fin (s + 1), Inv i.1 (S i) :=
    fun i ↦ (buildFamily i.1 (Nat.le_of_lt_succ i.isLt)).2
  refine ⟨S, rfl, fun i ↦ ?_, fun i ↦ (hS_inv i).2.1, fun i ↦ (hS_inv i).2.2.1, ?_⟩
  · have hsucc : S i.succ = (buildFamily (i.1 + 1) i.isLt).1 := rfl
    dsimp only [buildFamily] at hsucc
    set prev := buildFamily i.1 i.isLt.le
    set ex := hstep i.1 prev.1 i.isLt prev.2
    refine ⟨ex.choose, ex.choose_spec.1, ex.choose_spec.2.choose, ex.choose_spec.2.choose_spec.1,
      ex.choose_spec.2.choose_spec.2.1, ex.choose_spec.2.choose_spec.2.2.1, hsucc⟩
  · have hinv_last := hS_inv (Fin.last s)
    obtain ⟨hcard_last, hproj_last, _, hcl_last⟩ := hinv_last
    have hcard_one : (S (Fin.last s)).card = 1 := by
      simp only [Fin.val_last] at hcard_last
      omega
    obtain ⟨U, hU⟩ := Finset.card_eq_one.mp hcard_one
    have hUF : U ∈ S (Fin.last s) := hU ▸ Finset.mem_singleton_self U
    have hbi_eq : (S (Fin.last s)).biUnion id = U := by rw [hU]; simp
    rw [hbi_eq, isBpClosed_iff.mp (lem_projclosed (hproj_last U hUF).1)] at hcl_last
    rw [hU, hcl_last]

/-- **Case-1 Counterexample 1 to literal `lem:bootstrapprozess`**: without the projection
hypothesis `IsProjection n k H`, there exists `H ∈ ℋ_A` in `Q_3` (`n = 3, k = 2`) that is not a
projection, refuting literal `lem:bootstrapprozess` (3) and (4). -/
theorem lem_bootstrapprozess_literal_false_of_non_projection :
    let G := uniformHammingGraph 3 2
    let v₀ : Fin 3 → Fin 2 := fun _ ↦ 0
    let v₁ : Fin 3 → Fin 2 := fun _ ↦ 1
    let A : Finset (Fin 3 → Fin 2) := {v₀, v₁}
    let H : Finset (Fin 3 → Fin 2) := {v₀, v₁}
    IsInternallySpanned G 2 A H ∧ ¬ IsProjection 3 2 H := by
  intro G v₀ v₁ A H
  have hne : v₀ ≠ v₁ := fun h ↦ by have := congrFun h 0; simp [v₀, v₁] at this
  constructor
  · rw [isInternallySpanned_iff, Finset.inter_self]
    apply Eq.symm
    rw [← isBpClosed_iff, isBpClosed_iff_forall_lt]
    intro v _
    have hnot_both : ¬ (G.Adj v v₀ ∧ G.Adj v v₁) := by
      rintro ⟨h0, h1⟩
      have hdist0 : hammingDist v v₀ = 1 := (uniformHammingGraph_adj_iff_hammingDist_eq_one).mp h0
      have hdist1 : hammingDist v v₁ = 1 := (uniformHammingGraph_adj_iff_hammingDist_eq_one).mp h1
      have hsum : hammingDist v₀ v₁ ≤ hammingDist v₀ v + hammingDist v v₁ :=
        hammingDist_triangle v₀ v v₁
      have h01 : hammingDist v₀ v₁ = 3 := by decide
      rw [hammingDist_comm v₀ v, hdist0, hdist1] at hsum
      omega
    have hle1 : #{w ∈ H | G.Adj v w} ≤ 1 := by
      by_cases h0 : G.Adj v v₀
      · have h1 : ¬ G.Adj v v₁ := fun h1 ↦ hnot_both ⟨h0, h1⟩
        have hsub : {w ∈ H | G.Adj v w} ⊆ {v₀} := fun w hw ↦ by
          simp only [H, mem_filter, mem_insert, mem_singleton] at hw
          rcases hw.1 with rfl | rfl
          · exact Finset.mem_singleton_self v₀
          · exact (h1 hw.2).elim
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hsub : {w ∈ H | G.Adj v w} ⊆ {v₁} := fun w hw ↦ by
          simp only [H, mem_filter, mem_insert, mem_singleton] at hw
          rcases hw.1 with rfl | rfl
          · exact (h0 hw.2).elim
          · exact Finset.mem_singleton_self v₁
        exact (Finset.card_le_card hsub).trans (by simp)
    change #{w ∈ H | G.Adj v w} < 2
    omega
  · intro hproj
    have hcard := hproj.card_eq (by omega)
    have hH_card : H.card = 2 := Finset.card_pair hne
    rw [hH_card] at hcard
    have hdim : projDim H = 1 := by
      by_contra h1
      rcases Nat.lt_or_gt_of_ne h1 with h0 | h2
      · have : projDim H = 0 := by omega
        rw [this] at hcard; norm_num at hcard
      · have h4 : 2 ^ 2 ≤ 2 ^ projDim H := Nat.pow_le_pow_right (by omega) h2
        omega
    have hfree_eq : projFreeCoords H = Finset.univ := by
      ext i
      simp only [mem_projFreeCoords, mem_univ, iff_true]
      exact ⟨v₀, Finset.mem_insert_self _ _, v₁, Finset.mem_insert_of_mem (mem_singleton_self _),
        by simp [v₀, v₁]⟩
    have hdim_eq : projDim H = 3 := by
      rw [projDim_def, hfree_eq, Finset.card_univ, Fintype.card_fin]
    omega

/-- **Case-1 Counterexample 2 to literal `lem:bootstrapprozess` (2)**:
On `K_3` (`n = 1, k = 3`) with `A = H = univ`, `S₁ = {univ, {2}}` has a single pair
`{univ, {2}}`, and `bpClosure (univ ∪ {2}) = univ ∈ S₁`, so literal
`(S₁ ∪ {[H' ∪ H'']}) \ {H', H''}` becomes `∅ ≠ {univ}`. -/
theorem lem_bootstrapprozess_literal_order_false :
    let G := uniformHammingGraph 1 3
    let H : Finset (Fin 1 → Fin 3) := Finset.univ
    let v₂ : Fin 1 → Fin 3 := fun _ ↦ 2
    let S₁ : Finset (Finset (Fin 1 → Fin 3)) := {H, {v₂}}
    ∀ H' ∈ S₁, ∀ H'' ∈ S₁, H' ≠ H'' →
      (S₁ ∪ {bpClosure G 2 (H' ∪ H'')}) \ {H', H''} = ∅ := by
  intro G H v₂ S₁ H' hH' H'' hH'' hne
  have hcl_univ : ∀ U : Finset (Fin 1 → Fin 3), H ∪ U = H := fun U ↦ Finset.union_eq_left.mpr
    (Finset.subset_univ U)
  have hH_closed : bpClosure G 2 H = H :=
    isBpClosed_iff.mp (lem_projclosed (isProjection_univ 1 (by omega)))
  simp only [S₁, mem_insert, mem_singleton] at hH' hH''
  rcases hH' with rfl | rfl <;> rcases hH'' with rfl | rfl
  · exact (hne rfl).elim
  · rw [hcl_univ, hH_closed]
    ext U
    simp [S₁]
  · rw [Finset.union_comm {v₂} H, hcl_univ, hH_closed]
    ext U
    simp [S₁]; tauto
  · exact (hne rfl).elim

/-- **Lemma**: for every internally spanned projection `H ∈ ℋ_A`
and `1 ≤ t ≤ dim(H)`, there exists a witnessing quadruple `(H_ℓ, H_i, H_j, d)` with
`(H_ℓ, {H_i, H_j}, d) ∈ candQuads n k H t`, `dim H_i = i`, `dim H_j = j`, `dim H_ℓ = ℓ`, and
`AreDisjointlyInternallySpanned (uniformHammingGraph n k) 2 A H_i H_j`. -/
theorem lem_wittnessingquad {n k : ℕ} (hk : 2 ≤ k) {A H : Finset (Fin n → Fin k)}
    (hH_proj : IsProjection n k H) (hH_span : IsInternallySpanned (uniformHammingGraph n k) 2 A H)
    {t : ℕ} (ht1 : 1 ≤ t) (htH : t ≤ projDim H) :
    ∃ (l i j d : ℕ) (Hl Hi Hj : Finset (Fin n → Fin k)),
      t ≤ l ∧ j ≤ i ∧ i < t ∧ d ∈ ({0, 1, 2} : Finset ℕ) ∧
      IsProjection n k Hl ∧ IsProjection n k Hi ∧ IsProjection n k Hj ∧
      Hl ⊆ H ∧ Hi ⊆ H ∧ Hj ⊆ H ∧ Hi ≠ Hj ∧
      projDim Hl = l ∧ projDim Hi = i ∧ projDim Hj = j ∧
      vertexSetDist (uniformHammingGraph n k) Hi Hj = d ∧
      bpClosure (uniformHammingGraph n k) 2 (Hi ∪ Hj) = Hl ∧
      AreDisjointlyInternallySpanned (uniformHammingGraph n k) 2 A Hi Hj ∧
      (Hl, ({Hi, Hj} : Finset (Finset (Fin n → Fin k))), d) ∈ candQuads n k H t := by
  classical
  let G := uniformHammingGraph n k
  let s := (A ∩ H).card - 1
  obtain ⟨hcard, S, hS0, hSstep, hSproj, hSdisj, hSlast⟩ :=
    lem_bootstrapprozess hk hH_proj hH_span
  have hH_in_last : H ∈ S ⟨s, Nat.lt_succ_self s⟩ :=
    show H ∈ S (Fin.last s) from hSlast ▸ Finset.mem_singleton_self H
  have hex_large : ∃ r : ℕ, ∃ hr : r ≤ s, ∃ U ∈ S ⟨r, Nat.lt_succ_of_le hr⟩, t ≤ projDim U :=
    ⟨s, le_rfl, H, hH_in_last, htH⟩
  let r₀ := Nat.find hex_large
  rcases Nat.find_spec hex_large with ⟨hr₀_le, Hl, hHl_in, hHl_dim⟩
  have hr₀_pos : 0 < r₀ := by
    by_contra h0
    have hz : r₀ = 0 := by omega
    have hU0 : Hl ∈ S 0 := by
      have hidx : (⟨r₀, Nat.lt_succ_of_le hr₀_le⟩ : Fin (s + 1)) = 0 := Fin.ext hz
      exact hidx ▸ hHl_in
    rw [hS0, Finset.mem_image] at hU0
    obtain ⟨v, _, rfl⟩ := hU0
    rw [projDim_singleton] at hHl_dim
    omega
  cases hr₀_eq : r₀ with
  | zero => omega
  | succ m =>
    have hm_le : m + 1 ≤ s := hr₀_eq ▸ hr₀_le
    let mi : Fin s := ⟨m, by omega⟩
    have hHl_succ : Hl ∈ S mi.succ := by
      have hidx : (⟨r₀, Nat.lt_succ_of_le hr₀_le⟩ : Fin (s + 1)) = mi.succ := Fin.ext hr₀_eq
      exact hidx ▸ hHl_in
    have hm_lt : ∀ U ∈ S mi.castSucc, projDim U < t := by
      intro U hU
      by_contra hge
      have hlt := Nat.find_min hex_large (m := m) (by omega)
      exact hlt ⟨Nat.le_of_succ_le hm_le, U, hU, Nat.le_of_not_lt hge⟩
    obtain ⟨H', hH', H'', hH'', hne, hdist, hS_eq⟩ := hSstep mi
    have hHl_eq : Hl = bpClosure G 2 (H' ∪ H'') := by
      rw [hS_eq, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at hHl_succ
      rcases hHl_succ with ⟨hU_prev, _⟩ | rfl
      · exact ((lt_self_iff_false t).mp (lt_of_le_of_lt hHl_dim (hm_lt Hl hU_prev))).elim
      · rfl
    have hH'_dim := hm_lt H' hH'
    have hH''_dim := hm_lt H'' hH''
    have hdisj_pair : AreDisjointlyInternallySpanned G 2 A H' H'' := by
      have hdisj_mi := hSdisj mi.castSucc
      rw [familyDisjointlyInternallySpanned_iff] at hdisj_mi
      obtain ⟨fam, hfam_sub, hfam_disj, hfam_span⟩ := hdisj_mi
      rw [areDisjointlyInternallySpanned_iff]
      refine ⟨fam ⟨H', hH'⟩, fam ⟨H'', hH''⟩, (hfam_sub _).trans Finset.inter_subset_left,
        (hfam_sub _).trans Finset.inter_subset_left, ?_, hfam_span _, hfam_span _⟩
      exact hfam_disj (fun h ↦ hne (congrArg Subtype.val h))
    have hdisj_sym : ∀ {X Y : Finset (Fin n → Fin k)},
        AreDisjointlyInternallySpanned G 2 A X Y → AreDisjointlyInternallySpanned G 2 A Y X := by
      intro X Y hXY
      rw [areDisjointlyInternallySpanned_iff] at hXY ⊢
      obtain ⟨AX, AY, hAX, hAY, hd, hX, hY⟩ := hXY
      exact ⟨AY, AX, hAY, hAX, hd.symm, hY, hX⟩
    have hcand_mk : ∀ Hi Hj : Finset (Fin n → Fin k),
        Hi ∈ S mi.castSucc → Hj ∈ S mi.castSucc → Hi ≠ Hj →
        projDim Hj ≤ projDim Hi → projDim Hi < t →
        vertexSetDist G Hi Hj ≤ 2 → bpClosure G 2 (Hi ∪ Hj) = Hl →
        AreDisjointlyInternallySpanned G 2 A Hi Hj →
        ∃ (l i j d : ℕ) (Hl' Hi' Hj' : Finset (Fin n → Fin k)),
          t ≤ l ∧ j ≤ i ∧ i < t ∧ d ∈ ({0, 1, 2} : Finset ℕ) ∧
          IsProjection n k Hl' ∧ IsProjection n k Hi' ∧ IsProjection n k Hj' ∧
          Hl' ⊆ H ∧ Hi' ⊆ H ∧ Hj' ⊆ H ∧ Hi' ≠ Hj' ∧
          projDim Hl' = l ∧ projDim Hi' = i ∧ projDim Hj' = j ∧
          vertexSetDist G Hi' Hj' = d ∧
          bpClosure G 2 (Hi' ∪ Hj') = Hl' ∧
          AreDisjointlyInternallySpanned G 2 A Hi' Hj' ∧
          (Hl', ({Hi', Hj'} : Finset (Finset (Fin n → Fin k))), d) ∈ candQuads n k H t := by
      intro Hi Hj hHi_mem hHj_mem hne' hji hi_t hd_le hcl' hdisj'
      have hHl_props := hSproj mi.succ Hl hHl_succ
      have hHi_props := hSproj mi.castSucc Hi hHi_mem
      have hHj_props := hSproj mi.castSucc Hj hHj_mem
      have hd_mem : vertexSetDist G Hi Hj ∈ ({0, 1, 2} : Finset ℕ) := by
        simp only [mem_insert, mem_singleton]; omega
      refine ⟨projDim Hl, projDim Hi, projDim Hj, vertexSetDist G Hi Hj, Hl, Hi, Hj,
        hHl_dim, hji, hi_t, hd_mem, hHl_props.1, hHi_props.1, hHj_props.1,
        hHl_props.2, hHi_props.2, hHj_props.2, hne', rfl, rfl, rfl, rfl, hcl', hdisj', ?_⟩
      exact mem_candQuads.mpr ⟨hHl_props.1, hHl_props.2, ⟨Hi, Hj, hHi_props.1, hHi_props.2,
        hHj_props.1, hHj_props.2, rfl, hne', hHl_dim, hji, hi_t, rfl, hcl'⟩, hd_mem⟩
    rcases le_total (projDim H'') (projDim H') with hle | hle
    · exact hcand_mk H' H'' hH' hH'' hne hle hH'_dim hdist hHl_eq.symm hdisj_pair
    · exact hcand_mk H'' H' hH'' hH' hne.symm hle hH''_dim
        ((vertexSetDist_comm G H'' H').trans_le hdist) (Finset.union_comm H'' H' ▸ hHl_eq.symm)
        (hdisj_sym hdisj_pair)

end BootstrapProcessAndWitness

section ProbabilityTools

/-- **Lemma**: For any finite graph `G`, `p ∈ [0, 1]`, and
`U, W ⊆ V`, `ℙ_p[{U, W} ⊆_d ℋ_{A_p}] ≤ ℙ_p[U ∈ ℋ_{A_p}] ⋅ ℙ_p[W ∈ ℋ_{A_p}]`. -/
theorem lem_vandenbergkesten {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ)
    (p : unitInterval) (U W : Finset V) :
    (bernoulliHomMeasure V p).real (disjointlyInternallySpannedEvent G r U W) ≤
      (bernoulliHomMeasure V p).real (internallySpannedEvent G r U) *
        (bernoulliHomMeasure V p).real (internallySpannedEvent G r W) := by
  rw [disjointlyInternallySpannedEvent_eq_disjointOccur]
  exact bernoulliHomMeasure_real_disjointOccur_le p
    (isUpperSet_internallySpannedEvent G r U) (isUpperSet_internallySpannedEvent G r W)

/-- Non-asymptotic Chebyshev / Alon–Spencer second-moment inequality: for a finite family of
measurable events `E : ι → Set Ω` on a probability space `(Ω, μ)` with dependency relation `Dep`
satisfying `¬ Dep i j → μ.real (E i ∩ E j) ≤ μ.real (E i) * μ.real (E j)`, if
`m = ∑ i ∈ s, μ.real (E i) > 0`, then
`1 - Δ / m ^ 2 ≤ μ.real {ω | ∃ i ∈ s, ω ∈ E i}`. -/
theorem secondMoment_zero_prob_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset ι) (E : ι → Set Ω) (hE : ∀ i ∈ s, MeasurableSet (E i))
    (Dep : ι → ι → Prop) [DecidableRel Dep]
    (hDep : ∀ i ∈ s, ∀ j ∈ s, ¬ Dep i j → μ.real (E i ∩ E j) ≤ μ.real (E i) * μ.real (E j))
    (hm_pos : 0 < ∑ i ∈ s, μ.real (E i)) :
    let m := ∑ i ∈ s, μ.real (E i)
    let Δ := ∑ i ∈ s, ∑ j ∈ s with Dep i j, μ.real (E i ∩ E j)
    1 - Δ / m ^ 2 ≤ μ.real {ω | ∃ i ∈ s, ω ∈ E i} := by
  classical
  intro m Δ
  let X : Ω → ℝ := fun ω ↦ ∑ i ∈ s, (E i).indicator (fun _ ↦ (1 : ℝ)) ω
  let S₀ : Set Ω := {ω | ∀ i ∈ s, ω ∉ E i}
  have hS₀_meas : MeasurableSet S₀ := by
    have hEq : S₀ = ⋂ i ∈ s, (E i)ᶜ := by
      ext ω; simp [S₀]
    rw [hEq]
    exact Finset.measurableSet_biInter s fun i hi ↦ (hE i hi).compl
  have hS₀_compl : S₀ᶜ = {ω | ∃ i ∈ s, ω ∈ E i} := by
    ext ω; simp [S₀]
  have hX_zero : ∀ ω ∈ S₀, X ω = 0 := fun ω hω ↦ by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [Set.indicator_of_notMem (hω i hi)]
  have hint_ind : ∀ {A : Set Ω}, MeasurableSet A →
      Integrable (A.indicator fun _ ↦ (1 : ℝ)) μ := fun hA ↦
    (integrable_const (1 : ℝ)).indicator hA
  have hint_sum : ∀ (t : Finset ι) (f : ι → Ω → ℝ),
      (∀ a ∈ t, Integrable (f a) μ) →
      Integrable (fun ω ↦ ∑ a ∈ t, f a ω) μ ∧
        ∫ ω, (∑ a ∈ t, f a ω) ∂μ = ∑ a ∈ t, ∫ ω, f a ω ∂μ := by
    intro t f hf
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨integrable_zero _ _ _, MeasureTheory.integral_zero _ _⟩
    | @insert a t ha ih =>
      have ha_int := hf a (Finset.mem_insert_self a t)
      obtain ⟨ht_int, ht_eq⟩ := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
      have hfun : (fun ω ↦ ∑ b ∈ insert a t, f b ω) = fun ω ↦ f a ω + ∑ b ∈ t, f b ω := by
        ext ω; exact Finset.sum_insert ha
      rw [hfun]
      refine ⟨ha_int.add ht_int, ?_⟩
      rw [MeasureTheory.integral_add ha_int ht_int, ht_eq, Finset.sum_insert ha]
  have hX_sum : Integrable (fun ω ↦ ∑ i ∈ s, (E i).indicator (fun _ ↦ (1 : ℝ)) ω) μ ∧
      ∫ ω, (∑ i ∈ s, (E i).indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ =
        ∑ i ∈ s, ∫ ω, (E i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
    hint_sum s (fun i ↦ (E i).indicator fun _ ↦ (1 : ℝ))
      fun i hi ↦ by exact hint_ind (hE i hi)
  obtain ⟨hX_int, hX_int_eq⟩ := hX_sum
  change Integrable X μ at hX_int
  have hEX : ∫ ω, X ω ∂μ = m := by
    rw [hX_int_eq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact MeasureTheory.integral_indicator_one (hE i hi)
  have hX2_eq : (fun ω ↦ X ω ^ 2) = fun ω ↦ ∑ i ∈ s, ∑ j ∈ s,
      (E i ∩ E j).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    simp only [X, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : ω ∈ E i <;> by_cases hj : ω ∈ E j <;> simp [hi, hj]
  have hpair_int : ∀ i ∈ s, Integrable
      (fun ω ↦ ∑ j ∈ s, (E i ∩ E j).indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
    intro i hi
    exact (hint_sum s (fun j ↦ (E i ∩ E j).indicator fun _ ↦ (1 : ℝ))
      fun j hj ↦ hint_ind (A := E i ∩ E j) ((hE i hi).inter (hE j hj))).1
  obtain ⟨hX2_int, hX2_int_eq⟩ := hint_sum s
    (fun i ω ↦ ∑ j ∈ s, (E i ∩ E j).indicator (fun _ ↦ (1 : ℝ)) ω) hpair_int
  have hEX2 : ∫ ω, X ω ^ 2 ∂μ = ∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j) := by
    rw [hX2_eq, hX2_int_eq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(hint_sum s (fun j ↦ (E i ∩ E j).indicator fun _ ↦ (1 : ℝ))
      fun j hj ↦ hint_ind (A := E i ∩ E j) ((hE i hi).inter (hE j hj))).2]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact MeasureTheory.integral_indicator_one ((hE i hi).inter (hE j hj))
  have hpt : (fun ω ↦ m ^ 2 * S₀.indicator (fun _ ↦ (1 : ℝ)) ω) ≤
      fun ω ↦ X ω ^ 2 - (2 * m) * X ω + m ^ 2 := by
    intro ω
    dsimp only
    have hsq : (X ω - m) ^ 2 = X ω ^ 2 - (2 * m) * X ω + m ^ 2 := by ring
    rw [← hsq]
    by_cases hω : ω ∈ S₀
    · rw [Set.indicator_of_mem hω, hX_zero ω hω]; norm_num
    · rw [Set.indicator_of_notMem hω, mul_zero]; exact sq_nonneg _
  have hL_int : Integrable (fun ω ↦ m ^ 2 * S₀.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    (hint_ind hS₀_meas).const_mul (m ^ 2)
  rw [← hX2_eq] at hX2_int
  have hsub_int : Integrable (fun ω ↦ X ω ^ 2 - (2 * m) * X ω) μ :=
    hX2_int.sub (hX_int.const_mul (2 * m))
  have hR_int : Integrable (fun ω ↦ X ω ^ 2 - (2 * m) * X ω + m ^ 2) μ :=
    hsub_int.add (integrable_const (m ^ 2))
  have hint_le := MeasureTheory.integral_mono hL_int hR_int hpt
  have hL_eq : ∫ ω, m ^ 2 * S₀.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = m ^ 2 * μ.real S₀ := by
    rw [MeasureTheory.integral_const_mul]
    congr 1
    exact MeasureTheory.integral_indicator_one hS₀_meas
  have hR_eq : ∫ ω, (X ω ^ 2 - (2 * m) * X ω + m ^ 2) ∂μ =
      (∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j)) - m ^ 2 := by
    rw [MeasureTheory.integral_add hsub_int (integrable_const (m ^ 2)),
      MeasureTheory.integral_sub hX2_int (hX_int.const_mul (2 * m)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
      Measure.real, MeasureTheory.measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, hEX, hEX2]
    ring
  rw [hL_eq, hR_eq] at hint_le
  have hsum_split : ∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j) ≤ Δ + m ^ 2 := by
    have hsplit_inner : ∀ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j) ≤
        (∑ j ∈ s with Dep i j, μ.real (E i ∩ E j)) +
          (∑ j ∈ s, μ.real (E i) * μ.real (E j)) := by
      intro i hi
      rw [← Finset.sum_filter_add_sum_filter_not s (Dep i)]
      refine add_le_add (Finset.sum_congr rfl fun _ _ ↦ rfl).le ?_
      calc
        ∑ j ∈ s with ¬ Dep i j, μ.real (E i ∩ E j)
            ≤ ∑ j ∈ s with ¬ Dep i j, μ.real (E i) * μ.real (E j) :=
          Finset.sum_le_sum fun j hj ↦
            hDep i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j ∈ s, μ.real (E i) * μ.real (E j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg
    calc
      ∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j)
          ≤ ∑ i ∈ s, ((∑ j ∈ s with Dep i j, μ.real (E i ∩ E j)) +
              (∑ j ∈ s, μ.real (E i) * μ.real (E j))) :=
        Finset.sum_le_sum hsplit_inner
      _ = Δ + m ^ 2 := by
        rw [Finset.sum_add_distrib]
        congr 1
        simp only [m, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
  have hm2_S0 : m ^ 2 * μ.real S₀ ≤ Δ := by linarith
  have hS₀_le : μ.real S₀ ≤ Δ / m ^ 2 := by
    rwa [le_div_iff₀ (sq_pos_of_pos hm_pos), mul_comm]
  rw [← hS₀_compl, MeasureTheory.measureReal_compl hS₀_meas]
  have huniv : μ.real Set.univ = 1 := by simp [Measure.real]
  rw [huniv]
  linarith

/-- General asymptotic second-moment method: for any dependency graph `Dep` satisfying
`¬ Dep i j → IndepSet (E n i) (E n j) (μ n)`, if `𝔼[X_n] → ∞` and `Δ_n / 𝔼[X_n]^2 → 0`, then
`ℙ[X_n ≥ 1] → 1`. -/
theorem secondMoment_tendsto_of_dep {Ω : ℕ → Type*} {ι : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (s : ∀ n, Finset (ι n)) (E : ∀ n, ι n → Set (Ω n))
    (hE : ∀ n, ∀ i ∈ s n, MeasurableSet (E n i))
    (Dep : ∀ n, ι n → ι n → Prop) [∀ n, DecidableRel (Dep n)]
    (hDep : ∀ n, ∀ i ∈ s n, ∀ j ∈ s n, ¬ Dep n i j → IndepSet (E n i) (E n j) (μ n))
    (hexpec : Tendsto (fun n ↦ ∑ i ∈ s n, (μ n).real (E n i)) atTop atTop)
    (hvar : Tendsto (fun n ↦
      (∑ i ∈ s n, ∑ j ∈ s n with Dep n i j, (μ n).real (E n i ∩ E n j)) /
        (∑ i ∈ s n, (μ n).real (E n i)) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ n).real {ω | ∃ i ∈ s n, ω ∈ E n i}) atTop (𝓝 1) := by
  have hbound : ∀ᶠ n in atTop,
      1 - (∑ i ∈ s n, ∑ j ∈ s n with Dep n i j, (μ n).real (E n i ∩ E n j)) /
        (∑ i ∈ s n, (μ n).real (E n i)) ^ 2 ≤
        (μ n).real {ω | ∃ i ∈ s n, ω ∈ E n i} ∧
      (μ n).real {ω | ∃ i ∈ s n, ω ∈ E n i} ≤ 1 := by
    filter_upwards [hexpec.eventually_gt_atTop 0] with n hn_pos
    refine ⟨?_, measureReal_le_one⟩
    exact secondMoment_zero_prob_le (μ n) (s n) (E n) (hE n) (Dep n) (fun i hi j hj hnot ↦ by
      have hind := (hDep n i hi j hj hnot).measure_inter_eq_mul
      have hr : (μ n).real (E n i ∩ E n j) = (μ n).real (E n i) * (μ n).real (E n j) := by
        simp only [Measure.real, hind, ENNReal.toReal_mul]
      exact hr.le) hn_pos
  have hlim_low : Tendsto (fun n ↦ 1 -
      (∑ i ∈ s n, ∑ j ∈ s n with Dep n i j, (μ n).real (E n i ∩ E n j)) /
        (∑ i ∈ s n, (μ n).real (E n i)) ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hvar
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- **Lemma (`\label{lem:secondmoment}`, Alon–Spencer Corollary 4.3.4)**: if `𝔼[X_n] → ∞` and
`∑_{i ~ j} ℙ[ℰ_{n, i} ∩ ℰ_{n, j}] = o(𝔼[X_n]^2)`, then `ℙ[X_n ≥ 1] → 1`. -/
theorem lem_secondmoment {Ω : ℕ → Type*} {ι : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (s : ∀ n, Finset (ι n)) (E : ∀ n, ι n → Set (Ω n))
    (hE : ∀ n, ∀ i ∈ s n, MeasurableSet (E n i))
    [∀ n, ∀ i j, Decidable (IndepSet (E n i) (E n j) (μ n))]
    (hexpec : Tendsto (fun n ↦ ∑ i ∈ s n, (μ n).real (E n i)) atTop atTop)
    (hvar : Tendsto (fun n ↦
      (∑ i ∈ s n, ∑ j ∈ s n, if ¬ IndepSet (E n i) (E n j) (μ n) then
        (μ n).real (E n i ∩ E n j) else 0) /
        (∑ i ∈ s n, (μ n).real (E n i)) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ n).real {ω | ∃ i ∈ s n, ω ∈ E n i}) atTop (𝓝 1) := by
  have hsum_eq : ∀ n,
      (∑ i ∈ s n, ∑ j ∈ s n with ¬ IndepSet (E n i) (E n j) (μ n), (μ n).real (E n i ∩ E n j)) =
      ∑ i ∈ s n, ∑ j ∈ s n, if ¬ IndepSet (E n i) (E n j) (μ n) then
        (μ n).real (E n i ∩ E n j) else 0 := fun n ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
  have hvar' : Tendsto (fun n ↦
      (∑ i ∈ s n, ∑ j ∈ s n with ¬ IndepSet (E n i) (E n j) (μ n), (μ n).real (E n i ∩ E n j)) /
        (∑ i ∈ s n, (μ n).real (E n i)) ^ 2) atTop (𝓝 0) := by
    simpa only [hsum_eq] using hvar
  exact secondMoment_tendsto_of_dep μ s E hE (fun n i j ↦ ¬ IndepSet (E n i) (E n j) (μ n))
    (fun n i _ j _ hnot ↦ not_not.mp hnot) hexpec hvar'

end ProbabilityTools

end Papers.arxiv_2406_13341
