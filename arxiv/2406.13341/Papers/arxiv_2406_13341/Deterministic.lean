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

public import Papers.arxiv_2406_13341.Defs

/-!
# Deterministic Bootstrap Percolation on the Hamming Graph

Formalizes Section 2.2 and Appendix A of Kang, Missethan, and Schmid
(*Bootstrap percolation on the high-dimensional Hamming graph*, `arXiv:2406.13341v1`):

- `lem_general_bootstrap_facts_1`, `lem_general_bootstrap_facts_2`,
  `lem_general_bootstrap_facts_3`
- `lem_projclosed`
- `vertexSetDist_singleton_projSubcube`, `bpClosure_projSubcube_union_singleton_eq`,
  and `lem_proj_and_vert_span_proj`
- `vertexSetDist_projSubcube_projSubcube`, `bpClosure_projSubcube_union_eq`, and
  `lem_projections_span_projection`
- `rem_projections_at_dist_three`
- `IsSeqSpanningSeq.bpClosure_isProjection` and `lem_seqspanningspansprojection`
-/

public section

open Finset Function SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2406_13341

section GeneralFacts

/-- **Lemma (`\label{lem:general_bootstrap_facts}` (1))**: `[U] = [[U]]`. -/
theorem lem_general_bootstrap_facts_1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (U : Finset V) :
    bpClosure G r U = bpClosure G r (bpClosure G r U) :=
  (bpClosure_idem G r U).symm

/-- **Lemma (`\label{lem:general_bootstrap_facts}` (2))**: monotonicity `U ⊆ W → [U] ⊆ [W]`. -/
theorem lem_general_bootstrap_facts_2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) {U W : Finset V} (hUW : U ⊆ W) :
    bpClosure G r U ⊆ bpClosure G r W :=
  bpClosure_mono G r hUW

/-- **Lemma (`\label{lem:general_bootstrap_facts}` (3))**: incremental closure decomposition
`[U ∪ W] = [[U ∪ W₁] ∪ W₂] = [[U ∪ W₂] ∪ W₁]` when `W ⊆ W₁ ∪ W₂` and `W₁, W₂ ⊆ W`. -/
theorem lem_general_bootstrap_facts_3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) {U W W₁ W₂ : Finset V} (hW : W ⊆ W₁ ∪ W₂)
    (hW₁ : W₁ ⊆ W) (hW₂ : W₂ ⊆ W) :
    bpClosure G r (U ∪ W) = bpClosure G r (bpClosure G r (U ∪ W₁) ∪ W₂) ∧
      bpClosure G r (U ∪ W) = bpClosure G r (bpClosure G r (U ∪ W₂) ∪ W₁) := by
  have hsym : ∀ A B : Finset V, W ⊆ A ∪ B → A ⊆ W → B ⊆ W →
      bpClosure G r (U ∪ W) = bpClosure G r (bpClosure G r (U ∪ A) ∪ B) := by
    intro A B hAB hA hB
    refine Finset.Subset.antisymm ?_ ?_
    · refine bpClosure_mono G r (Finset.union_subset ?_ ?_)
      · intro x hx
        exact Finset.mem_union_left B
          (subset_bpClosure G r (U ∪ A) (Finset.mem_union_left A hx))
      · intro x hx
        rcases Finset.mem_union.mp (hAB hx) with hxA | hxB
        · exact Finset.mem_union_left B
            (subset_bpClosure G r (U ∪ A) (Finset.mem_union_right U hxA))
        · exact Finset.mem_union_right _ hxB
    · have h1 : bpClosure G r (U ∪ A) ⊆ bpClosure G r (U ∪ W) :=
        bpClosure_mono G r (Finset.union_subset_union_right hA)
      have h2 : B ⊆ bpClosure G r (U ∪ W) :=
        (hB.trans Finset.subset_union_right).trans (subset_bpClosure G r (U ∪ W))
      exact (bpClosure_mono G r (Finset.union_subset h1 h2)).trans_eq (bpClosure_idem G r (U ∪ W))
  exact ⟨hsym W₁ W₂ hW hW₁ hW₂, hsym W₂ W₁ (Finset.union_comm W₁ W₂ ▸ hW) hW₂ hW₁⟩

end GeneralFacts

section ProjectionsAndSpanning

/-- **Lemma**: Any projection of `uniformHammingGraph n k` is
2-bootstrap closed. -/
theorem lem_projclosed {n k : ℕ} {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H) :
    IsBpClosed (uniformHammingGraph n k) 2 H := by
  rw [isProjection_iff] at hH
  obtain ⟨free, base, rfl⟩ := hH
  rw [isBpClosed_iff_forall_lt]
  intro v hv
  have hex : ∃ i : Fin n, i ∉ free ∧ v i ≠ base i := by
    by_contra hall
    push Not at hall
    exact hv (mem_projSubcube.mpr hall)
  obtain ⟨i, hi_not_free, hvi⟩ := hex
  have hsub : {w ∈ projSubcube free base | (uniformHammingGraph n k).Adj v w} ⊆
      {Function.update v i (base i)} := by
    intro w hw
    simp only [mem_filter, mem_projSubcube, uniformHammingGraph_adj, mem_singleton] at hw ⊢
    obtain ⟨hw_mem, j, hj_ne, hj_rest⟩ := hw
    have hwi : w i = base i := hw_mem i hi_not_free
    have hji : j = i := by
      by_contra hne
      exact hvi ((hj_rest i (fun h ↦ hne h.symm)).trans hwi)
    subst hji
    ext m
    by_cases hm : m = j
    · subst hm; simp [hwi]
    · simp [hm, hj_rest m hm]
  exact (Finset.card_le_card hsub).trans_lt (by simp)

/-- Exact distance between a vertex `{v}` and a projection `projSubcube free base` equals the
number of fixed coordinates where `v` disagrees with `base`. -/
theorem vertexSetDist_singleton_projSubcube {n k : ℕ} (v : Fin n → Fin k)
    (free : Finset (Fin n)) (base : Fin n → Fin k) :
    vertexSetDist (uniformHammingGraph n k) {v} (projSubcube free base) =
      (Finset.univ.filter fun i ↦ i ∉ free ∧ v i ≠ base i).card := by
  let diff := Finset.univ.filter fun i ↦ i ∉ free ∧ v i ≠ base i
  let u₀ : Fin n → Fin k := fun i ↦ if i ∈ free then v i else base i
  have hu₀ : u₀ ∈ projSubcube free base :=
    mem_projSubcube.mpr fun i hi ↦ by simp [u₀, hi]
  have hdist_u₀ : (uniformHammingGraph n k).dist v u₀ = diff.card := by
    rw [dist_uniformHammingGraph]
    change (Finset.univ.filter fun i ↦ v i ≠ u₀ i).card = diff.card
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, diff, u₀]
    by_cases hi : i ∈ free
    · simp [hi]
    · simp [hi]
  refine le_antisymm ?_ ?_
  · exact (vertexSetDist_le (uniformHammingGraph n k) (Finset.mem_singleton_self v) hu₀).trans_eq
      hdist_u₀
  · refine le_vertexSetDist (uniformHammingGraph n k) ⟨v, Finset.mem_singleton_self v⟩
      (projSubcube_nonempty free base) fun x hx y hy ↦ ?_
    rcases Finset.mem_singleton.mp hx with rfl
    rw [dist_uniformHammingGraph]
    change diff.card ≤ (Finset.univ.filter fun i ↦ x i ≠ y i).card
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [mem_filter, mem_univ, true_and, diff] at hi ⊢
    exact (mem_projSubcube.mp hy i hi.1).symm ▸ hi.2

private theorem projSubcube_closure_dist_one {n k : ℕ} (v : Fin n → Fin k)
    (free : Finset (Fin n)) (base : Fin n → Fin k) {i₀ : Fin n}
    (hdiff : Finset.univ.filter (fun i ↦ i ∉ free ∧ v i ≠ base i) = {i₀}) :
    bpClosure (uniformHammingGraph n k) 2 (projSubcube free base ∪ {v}) =
      projSubcube (insert i₀ free) base := by
  let U := projSubcube free base
  let G := uniformHammingGraph n k
  have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i ↦ i ∉ free ∧ v i ≠ base i) := by
    rw [hdiff]; exact Finset.mem_singleton_self i₀
  simp only [mem_filter, mem_univ, true_and] at hi₀_mem
  obtain ⟨hi₀_not_free, hvi₀⟩ := hi₀_mem
  have hv_outside : ∀ j ∉ free, j ≠ i₀ → v j = base j := by
    intro j hj hjne
    by_contra hne
    have hj_mem : j ∈ Finset.univ.filter (fun i ↦ i ∉ free ∧ v i ≠ base i) := by
      simp [hj, hne]
    rw [hdiff, mem_singleton] at hj_mem
    exact hjne hj_mem
  have hsub : bpClosure G 2 (U ∪ {v}) ⊆ projSubcube (insert i₀ free) base := by
    refine bpClosure_subset_of_isBpClosed (Finset.union_subset ?_ ?_)
      (lem_projclosed (isProjection_projSubcube (insert i₀ free) base))
    · intro x hx
      refine mem_projSubcube.mpr fun j hj ↦ ?_
      exact mem_projSubcube.mp hx j fun hmem ↦ hj (Finset.mem_insert_of_mem hmem)
    · intro x hx
      rcases Finset.mem_singleton.mp hx with rfl
      refine mem_projSubcube.mpr fun j hj ↦ ?_
      exact hv_outside j (fun h ↦ hj (Finset.mem_insert_of_mem h))
        (fun h ↦ hj (h ▸ Finset.mem_insert_self i₀ free))
  have hsup : ∀ S : Finset (Fin n), S ⊆ free →
      projSubcube (insert i₀ S) v ⊆ bpClosure G 2 (U ∪ {v}) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ x hx
      have hx_mem : ∀ j, j ≠ i₀ → x j = v j := fun j hj ↦
        mem_projSubcube.mp hx j (by simpa using hj)
      let u₀ : Fin n → Fin k := Function.update v i₀ (base i₀)
      have hu₀_mem : u₀ ∈ U := by
        refine mem_projSubcube.mpr fun j hj ↦ ?_
        by_cases hji₀ : j = i₀
        · subst hji₀; simp [u₀]
        · simp [u₀, hji₀, hv_outside j hj hji₀]
      by_cases hxv : x i₀ = v i₀
      · have hxeq : x = v := funext fun j ↦ if h : j = i₀ then h ▸ hxv else hx_mem j h
        rw [hxeq]
        exact subset_bpClosure G 2 (U ∪ {v}) (Finset.mem_union_right U (mem_singleton_self v))
      · by_cases hxb : x i₀ = base i₀
        · have hxeq : x = u₀ := funext fun j ↦ by
            by_cases h : j = i₀
            · subst h; simp [u₀, hxb]
            · simp [u₀, h, hx_mem j h]
          rw [hxeq]
          exact subset_bpClosure G 2 (U ∪ {v}) (Finset.mem_union_left {v} hu₀_mem)
        · have hadj_v : G.Adj x v := by
            rw [uniformHammingGraph_adj]
            exact ⟨i₀, hxv, fun j hj ↦ hx_mem j hj⟩
          have hadj_u₀ : G.Adj x u₀ := by
            rw [uniformHammingGraph_adj]
            exact ⟨i₀, by simp [u₀, hxb], fun j hj ↦ by simp [u₀, hj, hx_mem j hj]⟩
          have hvu₀ : v ≠ u₀ := fun h ↦ hvi₀ (by simpa [u₀] using congrFun h i₀)
          have hpair : {v, u₀} ⊆ {w ∈ U ∪ {v} | G.Adj x w} := by
            intro w hw
            simp only [mem_insert, mem_singleton] at hw
            simp only [mem_filter, mem_union, mem_singleton]
            rcases hw with rfl | rfl
            · exact ⟨Or.inr rfl, hadj_v⟩
            · exact ⟨Or.inl hu₀_mem, hadj_u₀⟩
          have hstep : x ∈ G.neighborBootstrapStep 2 (U ∪ {v}) := by
            rw [mem_neighborBootstrapStep]
            right
            calc
              2 = ({v, u₀} : Finset (Fin n → Fin k)).card := (Finset.card_pair hvu₀).symm
              _ ≤ #{w ∈ U ∪ {v} | G.Adj x w} := Finset.card_le_card hpair
          have h1 : G.neighborBootstrapStep 2 (U ∪ {v}) ⊆ bpClosure G 2 (U ∪ {v}) := by
            rw [← neighborBootstrapSet_zero (G := G) 2 (U ∪ {v}),
              ← neighborBootstrapSet_succ (G := G) 2 (U ∪ {v}) 0]
            exact neighborBootstrapSet_subset_bpClosure G 2 (U ∪ {v}) 1
          exact h1 hstep
    | @insert i S hi_not_S ih =>
      intro hsub x hx
      have hi_free : i ∈ free := hsub (Finset.mem_insert_self i S)
      have hS_free : S ⊆ free := (Finset.subset_insert i S).trans hsub
      by_cases hxi : x i = v i
      · refine ih hS_free (mem_projSubcube.mpr fun j hj ↦ ?_)
        by_cases hji : j = i
        · subst hji; exact hxi
        · refine mem_projSubcube.mp hx j fun hmem ↦ ?_
          simp only [Finset.mem_insert] at hmem hj
          rcases hmem with rfl | rfl | hjS
          · exact hj (Or.inl rfl)
          · exact hji rfl
          · exact hj (Or.inr hjS)
      · let w' : Fin n → Fin k := Function.update x i (v i)
        have hw'_mem : w' ∈ projSubcube (insert i₀ S) v := by
          refine mem_projSubcube.mpr fun j hj ↦ ?_
          by_cases hji : j = i
          · subst hji; simp [w']
          · simp only [w', Function.update_of_ne hji]
            refine mem_projSubcube.mp hx j fun hmem ↦ ?_
            simp only [Finset.mem_insert] at hmem hj
            rcases hmem with rfl | rfl | hjS
            · exact hj (Or.inl rfl)
            · exact hji rfl
            · exact hj (Or.inr hjS)
        have hw'_cl : w' ∈ bpClosure G 2 (U ∪ {v}) := ih hS_free hw'_mem
        have hadj_w' : G.Adj x w' := by
          rw [uniformHammingGraph_adj]
          exact ⟨i, fun h ↦ hxi (by simpa [w'] using h), fun j hj ↦ by simp [w', hj]⟩
        by_cases hxi₀ : x i₀ = base i₀
        · have hxU : x ∈ U := by
            refine mem_projSubcube.mpr fun j hj ↦ ?_
            by_cases hji₀ : j = i₀
            · exact hji₀ ▸ hxi₀
            · have hj_not : j ∉ insert i₀ (insert i S) := fun hmem ↦ by
                simp only [Finset.mem_insert] at hmem
                rcases hmem with rfl | rfl | hjS
                · exact hji₀ rfl
                · exact hj hi_free
                · exact hj (hS_free hjS)
              exact (mem_projSubcube.mp hx j hj_not).trans (hv_outside j hj hji₀)
          exact subset_bpClosure G 2 (U ∪ {v}) (Finset.mem_union_left {v} hxU)
        · let w'' : Fin n → Fin k := Function.update x i₀ (base i₀)
          have hw''_U : w'' ∈ U := by
            refine mem_projSubcube.mpr fun j hj ↦ ?_
            by_cases hji₀ : j = i₀
            · subst hji₀; simp [w'']
            · simp only [w'', Function.update_of_ne hji₀]
              have hj_not : j ∉ insert i₀ (insert i S) := fun hmem ↦ by
                simp only [Finset.mem_insert] at hmem
                rcases hmem with rfl | rfl | hjS
                · exact hji₀ rfl
                · exact hj hi_free
                · exact hj (hS_free hjS)
              exact (mem_projSubcube.mp hx j hj_not).trans (hv_outside j hj hji₀)
          have hw''_cl : w'' ∈ bpClosure G 2 (U ∪ {v}) :=
            subset_bpClosure G 2 (U ∪ {v}) (Finset.mem_union_left {v} hw''_U)
          have hadj_w'' : G.Adj x w'' := by
            rw [uniformHammingGraph_adj]
            exact ⟨i₀, by simp [w'', hxi₀], fun j hj ↦ by simp [w'', hj]⟩
          have hii₀ : i ≠ i₀ := fun h ↦ hi₀_not_free (h ▸ hi_free)
          have hne_w : w' ≠ w'' := fun h ↦
            hxi (by simpa [w', w'', hii₀] using (congrFun h i).symm)
          have hstep : x ∈ G.neighborBootstrapStep 2 (bpClosure G 2 (U ∪ {v})) := by
            rw [mem_neighborBootstrapStep]
            right
            have hpair : {w', w''} ⊆ {w ∈ bpClosure G 2 (U ∪ {v}) | G.Adj x w} := by
              intro w hw
              simp only [mem_insert, mem_singleton] at hw
              simp only [mem_filter]
              rcases hw with rfl | rfl
              · exact ⟨hw'_cl, hadj_w'⟩
              · exact ⟨hw''_cl, hadj_w''⟩
            calc
              2 = ({w', w''} : Finset (Fin n → Fin k)).card := (Finset.card_pair hne_w).symm
              _ ≤ #{w ∈ bpClosure G 2 (U ∪ {v}) | G.Adj x w} := Finset.card_le_card hpair
          rwa [neighborBootstrapStep_bpClosure] at hstep
  refine Finset.Subset.antisymm hsub ?_
  have hfree := hsup free (Finset.Subset.refl free)
  have heq : projSubcube (insert i₀ free) base = projSubcube (insert i₀ free) v := by
    ext x
    simp only [mem_projSubcube]
    refine ⟨fun hx j hj ↦ (hx j hj).trans ?_, fun hx j hj ↦ (hx j hj).trans ?_⟩
    · exact (hv_outside j (fun h ↦ hj (Finset.mem_insert_of_mem h))
        (fun h ↦ hj (h ▸ Finset.mem_insert_self i₀ free))).symm
    · exact hv_outside j (fun h ↦ hj (Finset.mem_insert_of_mem h))
        (fun h ↦ hj (h ▸ Finset.mem_insert_self i₀ free))
  rwa [heq]

/-- Exact closure formula for joining a projection `projSubcube free base` with a vertex `v` at
distance `≤ 2`: `[projSubcube free base ∪ {v}] = projSubcube (free ∪ diff) base`. -/
theorem bpClosure_projSubcube_union_singleton_eq {n k : ℕ} (v : Fin n → Fin k)
    (free : Finset (Fin n)) (base : Fin n → Fin k)
    (hdist : vertexSetDist (uniformHammingGraph n k) {v} (projSubcube free base) ≤ 2) :
    bpClosure (uniformHammingGraph n k) 2 (projSubcube free base ∪ {v}) =
      projSubcube (free ∪ Finset.univ.filter fun i ↦ i ∉ free ∧ v i ≠ base i) base := by
  let diff := Finset.univ.filter fun i ↦ i ∉ free ∧ v i ≠ base i
  have hcard : diff.card ≤ 2 := by
    rw [← vertexSetDist_singleton_projSubcube v free base]
    exact hdist
  rcases Nat.le_iff_lt_or_eq.mp hcard with hlt | hcard2
  · rcases Nat.lt_succ_iff.mp hlt |> Nat.le_iff_lt_or_eq.mp with hlt1 | hcard1
    · have hcard0 : diff.card = 0 := by omega
      rw [Finset.card_eq_zero] at hcard0
      have hv_mem : v ∈ projSubcube free base := by
        refine mem_projSubcube.mpr fun i hi ↦ ?_
        by_contra hne
        have : i ∈ diff := by simp [diff, hi, hne]
        rw [hcard0] at this
        simp at this
      have hunion : projSubcube free base ∪ {v} = projSubcube free base :=
        Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hv_mem)
      rw [hunion, isBpClosed_iff.mp (lem_projclosed (isProjection_projSubcube free base))]
      change projSubcube free base = projSubcube (free ∪ diff) base
      rw [hcard0, Finset.union_empty]
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
      rw [projSubcube_closure_dist_one v free base hi₀]
      change projSubcube (insert i₀ free) base = projSubcube (free ∪ diff) base
      rw [hi₀, Finset.union_singleton]
  · obtain ⟨i₁, i₂, hi₁₂, hdiff⟩ := Finset.card_eq_two.mp hcard2
    have hi₁_mem : i₁ ∈ diff := hdiff ▸ Finset.mem_insert_self i₁ {i₂}
    have hi₂_mem : i₂ ∈ diff := hdiff ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
    simp only [diff, mem_filter, mem_univ, true_and] at hi₁_mem hi₂_mem
    obtain ⟨hi₁_not_free, hvi₁⟩ := hi₁_mem
    obtain ⟨hi₂_not_free, hvi₂⟩ := hi₂_mem
    let U := projSubcube free base
    let G := uniformHammingGraph n k
    let v' : Fin n → Fin k := Function.update v i₁ (base i₁)
    let u₀ : Fin n → Fin k := Function.update v' i₂ (base i₂)
    have hu₀_U : u₀ ∈ U := by
      refine mem_projSubcube.mpr fun j hj ↦ ?_
      by_cases hj₂ : j = i₂
      · subst hj₂; simp [u₀]
      · by_cases hj₁ : j = i₁
        · subst hj₁; simp [u₀, v', hi₁₂]
        · have hj_not : j ∉ diff := fun h ↦ by
            rw [hdiff, mem_insert, mem_singleton] at h
            rcases h with rfl | rfl <;> contradiction
          have hvj : v j = base j := by
            by_contra hne
            exact hj_not (by simp [diff, hj, hne])
          simp [u₀, v', hj₁, hj₂, hvj]
    have hv'_cl : v' ∈ bpClosure G 2 (U ∪ {v}) := by
      have hadj_v : G.Adj v' v := by
        rw [uniformHammingGraph_adj]
        exact ⟨i₁, by simp only [v', Function.update_self]; exact hvi₁.symm,
          fun j hj ↦ by simp [v', hj]⟩
      have hadj_u₀ : G.Adj v' u₀ := by
        rw [uniformHammingGraph_adj]
        exact ⟨i₂, by simp [u₀, v', hi₁₂.symm, hvi₂], fun j hj ↦ by simp [u₀, hj]⟩
      have hvu₀ : v ≠ u₀ := fun h ↦ hvi₁ (by simpa [u₀, v', hi₁₂] using congrFun h i₁)
      have hpair : {v, u₀} ⊆ {w ∈ U ∪ {v} | G.Adj v' w} := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        simp only [mem_filter, mem_union, mem_singleton]
        rcases hw with rfl | rfl
        · exact ⟨Or.inr rfl, hadj_v⟩
        · exact ⟨Or.inl hu₀_U, hadj_u₀⟩
      have hstep : v' ∈ G.neighborBootstrapStep 2 (U ∪ {v}) := by
        rw [mem_neighborBootstrapStep]
        right
        calc
          2 = ({v, u₀} : Finset (Fin n → Fin k)).card := (Finset.card_pair hvu₀).symm
          _ ≤ #{w ∈ U ∪ {v} | G.Adj v' w} := Finset.card_le_card hpair
      have h1 : G.neighborBootstrapStep 2 (U ∪ {v}) ⊆ bpClosure G 2 (U ∪ {v}) := by
        rw [← neighborBootstrapSet_zero (G := G) 2 (U ∪ {v}),
          ← neighborBootstrapSet_succ (G := G) 2 (U ∪ {v}) 0]
        exact neighborBootstrapSet_subset_bpClosure G 2 (U ∪ {v}) 1
      exact h1 hstep
    have hsplit : bpClosure G 2 (U ∪ {v}) = bpClosure G 2 (bpClosure G 2 (U ∪ {v'}) ∪ {v}) := by
      have hadd : bpClosure G 2 (U ∪ {v}) = bpClosure G 2 (U ∪ {v', v}) := by
        refine Finset.Subset.antisymm ?_ ?_
        · refine bpClosure_mono G 2 (Finset.union_subset_union_right ?_)
          exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (mem_singleton_self v))
        · have hsub : U ∪ {v', v} ⊆ bpClosure G 2 (U ∪ {v}) := by
            refine Finset.union_subset (Finset.subset_union_left.trans (subset_bpClosure G 2 _)) ?_
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hv'_cl
            · exact subset_bpClosure G 2 _ (Finset.mem_union_right U (mem_singleton_self _))
          exact (bpClosure_mono G 2 hsub).trans_eq (bpClosure_idem G 2 _)
      rw [hadd]
      have hfacts := (lem_general_bootstrap_facts_3 G 2 (U := U) (W := {v', v}) (W₁ := {v'})
        (W₂ := {v}) (Finset.Subset.refl _) (by simp) (by simp)).1
      simpa using hfacts
    have hdiff1 : Finset.univ.filter (fun i ↦ i ∉ free ∧ v' i ≠ base i) = {i₂} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hj, hne⟩
        by_cases hj₁ : j = i₁
        · subst hj₁; simp [v'] at hne
        · have hj_diff : j ∈ diff := by
            simp only [v', Function.update_of_ne hj₁] at hne
            simp only [diff, mem_filter, mem_univ, true_and]
            exact ⟨hj, hne⟩
          rw [hdiff, mem_insert, mem_singleton] at hj_diff
          rcases hj_diff with rfl | rfl
          · exact (hj₁ rfl).elim
          · rfl
      · rintro rfl
        exact ⟨hi₂_not_free, by simp [v', hi₁₂.symm, hvi₂]⟩
    have hU1 : bpClosure G 2 (U ∪ {v'}) = projSubcube (insert i₂ free) base :=
      projSubcube_closure_dist_one v' free base hdiff1
    have hdiff2 : Finset.univ.filter (fun i ↦ i ∉ insert i₂ free ∧ v i ≠ base i) = {i₁} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, not_or, mem_singleton]
      constructor
      · rintro ⟨⟨hj₂, hjfree⟩, hne⟩
        have hj_diff : j ∈ diff := by simp [diff, hjfree, hne]
        rw [hdiff, mem_insert, mem_singleton] at hj_diff
        rcases hj_diff with rfl | rfl
        · rfl
        · exact (hj₂ rfl).elim
      · rintro rfl
        exact ⟨⟨hi₁₂, hi₁_not_free⟩, hvi₁⟩
    have hU2 : bpClosure G 2 (projSubcube (insert i₂ free) base ∪ {v}) =
        projSubcube (insert i₁ (insert i₂ free)) base :=
      projSubcube_closure_dist_one v (insert i₂ free) base hdiff2
    rw [hsplit, hU1, hU2]
    change projSubcube (insert i₁ (insert i₂ free)) base = projSubcube (free ∪ diff) base
    congr 1
    rw [hdiff]
    ext j
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    tauto

/-- **Lemma**: if `H` is a projection and
`dist({v}, H) ≤ 2`, then `[H ∪ {v}]` is a projection. -/
theorem lem_proj_and_vert_span_proj {n k : ℕ} {H : Finset (Fin n → Fin k)}
    (hH : IsProjection n k H) (v : Fin n → Fin k)
    (hdist : vertexSetDist (uniformHammingGraph n k) {v} H ≤ 2) :
    IsProjection n k (bpClosure (uniformHammingGraph n k) 2 (H ∪ {v})) := by
  rw [isProjection_iff] at hH
  obtain ⟨free, base, rfl⟩ := hH
  rw [bpClosure_projSubcube_union_singleton_eq v free base hdist]
  exact isProjection_projSubcube _ base

/-- Exact distance between two projections `projSubcube F₁ b₁` and `projSubcube F₂ b₂` equals
the number of coordinates fixed in both projections where `b₁` and `b₂` disagree. -/
theorem vertexSetDist_projSubcube_projSubcube {n k : ℕ}
    (F₁ F₂ : Finset (Fin n)) (b₁ b₂ : Fin n → Fin k) :
    vertexSetDist (uniformHammingGraph n k) (projSubcube F₁ b₁) (projSubcube F₂ b₂) =
      (Finset.univ.filter fun i ↦ i ∉ F₁ ∧ i ∉ F₂ ∧ b₁ i ≠ b₂ i).card := by
  let diff := Finset.univ.filter fun i ↦ i ∉ F₁ ∧ i ∉ F₂ ∧ b₁ i ≠ b₂ i
  let u₀ : Fin n → Fin k := fun i ↦ if i ∈ F₁ then (if i ∈ F₂ then b₁ i else b₂ i) else b₁ i
  let v₀ : Fin n → Fin k := fun i ↦ if i ∈ F₂ then (if i ∈ F₁ then b₁ i else b₁ i) else b₂ i
  have hu₀ : u₀ ∈ projSubcube F₁ b₁ :=
    mem_projSubcube.mpr fun i hi ↦ by simp [u₀, hi]
  have hv₀ : v₀ ∈ projSubcube F₂ b₂ :=
    mem_projSubcube.mpr fun i hi ↦ by simp [v₀, hi]
  have hdist : (uniformHammingGraph n k).dist u₀ v₀ = diff.card := by
    rw [dist_uniformHammingGraph]
    change (Finset.univ.filter fun i ↦ u₀ i ≠ v₀ i).card = diff.card
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, diff, u₀, v₀]
    by_cases h1 : i ∈ F₁ <;> by_cases h2 : i ∈ F₂ <;> simp [h1, h2]
  refine le_antisymm ((vertexSetDist_le (uniformHammingGraph n k) hu₀ hv₀).trans_eq hdist) ?_
  refine le_vertexSetDist (uniformHammingGraph n k) (projSubcube_nonempty F₁ b₁)
    (projSubcube_nonempty F₂ b₂) fun x hx y hy ↦ ?_
  rw [dist_uniformHammingGraph]
  change diff.card ≤ (Finset.univ.filter fun i ↦ x i ≠ y i).card
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [mem_filter, mem_univ, true_and, diff] at hi ⊢
  rw [mem_projSubcube.mp hx i hi.1, mem_projSubcube.mp hy i hi.2.1]
  exact hi.2.2

/-- Exact closure formula for two projections `H₁ = projSubcube F₁ b₁` and `H₂ = projSubcube F₂ b₂`
at distance `≤ 2` when `2 ≤ k`: `[H₁ ∪ H₂] = projSubcube (F₁ ∪ F₂ ∪ diff) b₁`. -/
theorem bpClosure_projSubcube_union_eq {n k : ℕ} (hk : 2 ≤ k)
    (F₁ F₂ : Finset (Fin n)) (b₁ b₂ : Fin n → Fin k)
    (hdist : vertexSetDist (uniformHammingGraph n k)
      (projSubcube F₁ b₁) (projSubcube F₂ b₂) ≤ 2) :
    bpClosure (uniformHammingGraph n k) 2 (projSubcube F₁ b₁ ∪ projSubcube F₂ b₂) =
      projSubcube (F₁ ∪ F₂ ∪
        Finset.univ.filter fun i ↦ i ∉ F₁ ∧ i ∉ F₂ ∧ b₁ i ≠ b₂ i) b₁ := by
  let H₁ := projSubcube F₁ b₁
  let H₂ := projSubcube F₂ b₂
  let diff := Finset.univ.filter fun i ↦ i ∉ F₁ ∧ i ∉ F₂ ∧ b₁ i ≠ b₂ i
  let G := uniformHammingGraph n k
  have hsub_all : bpClosure G 2 (H₁ ∪ H₂) ⊆ projSubcube (F₁ ∪ F₂ ∪ diff) b₁ := by
    refine bpClosure_subset_of_isBpClosed (Finset.union_subset ?_ ?_)
      (lem_projclosed (isProjection_projSubcube _ _))
    · intro x hx
      refine mem_projSubcube.mpr fun i hi ↦ ?_
      exact mem_projSubcube.mp hx i fun h1 ↦
        hi (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
    · intro x hx
      refine mem_projSubcube.mpr fun i hi ↦ ?_
      have hi1 : i ∉ F₁ := fun h ↦ hi (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hi2 : i ∉ F₂ := fun h ↦ hi (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hi_diff : i ∉ diff := fun h ↦ hi (Finset.mem_union_right _ h)
      have hb : b₂ i = b₁ i := by
        by_contra hne
        exact hi_diff (by simp [diff, hi1, hi2, Ne.symm hne])
      exact (mem_projSubcube.mp hx i hi2).trans hb
  obtain ⟨u₀, hu₀, v₀, hv₀, hdist_uv⟩ :=
    exists_mem_dist_eq_vertexSetDist G (projSubcube_nonempty F₁ b₁) (projSubcube_nonempty F₂ b₂)
  have hv₀_H₁ : vertexSetDist G {v₀} H₁ ≤ 2 := by
    calc
      vertexSetDist G {v₀} H₁ ≤ G.dist v₀ u₀ :=
        vertexSetDist_le G (Finset.mem_singleton_self v₀) hu₀
      _ = G.dist u₀ v₀ := G.dist_comm
      _ = vertexSetDist G H₁ H₂ := hdist_uv
      _ ≤ 2 := hdist
  have hStep : ∀ S : Finset (Fin n), S ⊆ F₂ →
      ∃ F_S : Finset (Fin n), ∃ b_S : Fin n → Fin k,
        bpClosure G 2 (H₁ ∪ projSubcube S v₀) = projSubcube F_S b_S ∧
          F₁ ∪ S ⊆ F_S ∧ H₁ ⊆ projSubcube F_S b_S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have heq_v₀ : projSubcube ∅ v₀ = {v₀} := by
        ext x; simp [funext_iff]
      rw [heq_v₀, bpClosure_projSubcube_union_singleton_eq v₀ F₁ b₁ hv₀_H₁]
      refine ⟨F₁ ∪ _, b₁, rfl, Finset.union_subset Finset.subset_union_left
        (Finset.empty_subset _), ?_⟩
      intro x hx
      refine mem_projSubcube.mpr fun j hj ↦ mem_projSubcube.mp hx j fun hj1 ↦
        hj (Finset.mem_union_left _ hj1)
    | @insert i S hi_not_S ih =>
      intro hS_sub
      obtain ⟨F_S, b_S, hcl_S, hF_S, hH₁_S⟩ := ih ((Finset.subset_insert i S).trans hS_sub)
      let U_S := bpClosure G 2 (H₁ ∪ projSubcube S v₀)
      by_cases hi_FS : i ∈ F_S
      · have hP_sub : projSubcube (insert i S) v₀ ⊆ U_S := by
          intro x hx
          let y := Function.update x i (v₀ i)
          have hy_S : y ∈ projSubcube S v₀ := by
            refine mem_projSubcube.mpr fun j hj ↦ ?_
            by_cases hji : j = i
            · subst hji; simp [y]
            · simp only [y, Function.update_of_ne hji]
              exact mem_projSubcube.mp hx j fun hmem ↦ by
                rcases Finset.mem_insert.mp hmem with rfl | hjS <;> contradiction
          have hy_US : y ∈ projSubcube F_S b_S := by
            rw [← hcl_S]
            exact subset_bpClosure G 2 _ (Finset.mem_union_right H₁ hy_S)
          have hx_eq : x = Function.update y i (x i) := by
            ext j; by_cases hji : j = i <;> simp [y, hji]
          change x ∈ bpClosure G 2 (H₁ ∪ projSubcube S v₀)
          rw [hcl_S, hx_eq]
          exact update_mem_projSubcube hy_US hi_FS (x i)
        have hcl_eq : bpClosure G 2 (H₁ ∪ projSubcube (insert i S) v₀) = projSubcube F_S b_S := by
          refine Finset.Subset.antisymm ?_ ?_
          · refine bpClosure_subset_of_isBpClosed
              (Finset.union_subset hH₁_S (hcl_S ▸ hP_sub))
              (lem_projclosed (isProjection_projSubcube F_S b_S))
          · rw [← hcl_S]
            refine bpClosure_mono G 2 (Finset.union_subset_union_right ?_)
            intro x hx
            exact mem_projSubcube.mpr fun j hj ↦
              mem_projSubcube.mp hx j fun hmem ↦ hj (Finset.mem_insert_of_mem hmem)
        refine ⟨F_S, b_S, hcl_eq, ?_, hH₁_S⟩
        refine Finset.union_subset ((Finset.subset_union_left : F₁ ⊆ F₁ ∪ S).trans hF_S) ?_
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · exact hi_FS
        · exact hF_S (Finset.mem_union_right F₁ hjS)
      · have hex : ∃ a : Fin k, a ≠ v₀ i := by
          let a0 : Fin k := ⟨0, by omega⟩
          let a1 : Fin k := ⟨1, by omega⟩
          by_cases h0 : v₀ i = a0
          · exact ⟨a1, fun h ↦ by have := congrArg Fin.val (h.trans h0); simp [a0, a1] at this⟩
          · exact ⟨a0, Ne.symm h0⟩
        obtain ⟨a, ha⟩ := hex
        let w := Function.update v₀ i a
        have hv₀_US : v₀ ∈ U_S :=
          subset_bpClosure G 2 _ (Finset.mem_union_right H₁ (base_mem_projSubcube S v₀))
        have hw_P : w ∈ projSubcube (insert i S) v₀ := by
          refine mem_projSubcube.mpr fun j hj ↦ ?_
          have hji : j ≠ i := fun h ↦ hj (h ▸ Finset.mem_insert_self i S)
          simp [w, hji]
        have hw_dist : vertexSetDist G {w} U_S ≤ 2 := by
          have hadj : G.Adj w v₀ := by
            rw [uniformHammingGraph_adj]
            exact ⟨i, by simp [w, ha], fun j hj ↦ by simp [w, hj]⟩
          exact (vertexSetDist_le G (Finset.mem_singleton_self w) hv₀_US).trans (by
            dsimp only [G]
            rw [dist_uniformHammingGraph, (uniformHammingGraph_adj_iff_hammingDist_eq_one).mp hadj]
            omega)
        have hUS_eq : U_S = projSubcube F_S b_S := hcl_S
        let U' := bpClosure G 2 (U_S ∪ {w})
        have hU'_eq : U' = projSubcube (insert i F_S) b_S := by
          have hdiff_w : Finset.univ.filter (fun j ↦ j ∉ F_S ∧ w j ≠ b_S j) = {i} := by
            have hv₀_FS : v₀ ∈ projSubcube F_S b_S := hUS_eq ▸ hv₀_US
            ext j
            simp only [mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · rintro ⟨hj, hne⟩
              by_cases hji : j = i
              · exact hji
              · exfalso
                apply hne
                simp only [w, Function.update_of_ne hji]
                exact mem_projSubcube.mp hv₀_FS j hj
            · intro hji
              subst hji
              refine ⟨hi_FS, ?_⟩
              have hv₀i : v₀ j = b_S j := mem_projSubcube.mp hv₀_FS j hi_FS
              simpa [w, hv₀i] using ha
          change bpClosure G 2 (U_S ∪ {w}) = _
          rw [hUS_eq, projSubcube_closure_dist_one w F_S b_S hdiff_w]
        have hP_sub_U' : projSubcube (insert i S) v₀ ⊆ U' := by
          intro x hx
          let y := Function.update x i (v₀ i)
          have hy_S : y ∈ projSubcube S v₀ := by
            refine mem_projSubcube.mpr fun j hj ↦ ?_
            by_cases hji : j = i
            · subst hji; simp [y]
            · simp only [y, Function.update_of_ne hji]
              exact mem_projSubcube.mp hx j fun hmem ↦ by
                rcases Finset.mem_insert.mp hmem with rfl | hjS <;> contradiction
          have hy_U' : y ∈ projSubcube (insert i F_S) b_S := by
            have hy_FS : y ∈ projSubcube F_S b_S :=
              hUS_eq ▸ subset_bpClosure G 2 _ (Finset.mem_union_right H₁ hy_S)
            refine mem_projSubcube.mpr fun j hj ↦ ?_
            exact mem_projSubcube.mp hy_FS j fun hmem ↦ hj (Finset.mem_insert_of_mem hmem)
          have hx_eq : x = Function.update y i (x i) := by
            ext j; by_cases hji : j = i <;> simp [y, hji]
          rw [hU'_eq, hx_eq]
          exact update_mem_projSubcube hy_U' (Finset.mem_insert_self i F_S) (x i)
        have hcl_eq : bpClosure G 2 (H₁ ∪ projSubcube (insert i S) v₀) = U' := by
          refine Finset.Subset.antisymm ?_ ?_
          · have hsubU' : H₁ ∪ projSubcube (insert i S) v₀ ⊆ U' := by
              refine Finset.union_subset ?_ hP_sub_U'
              exact hH₁_S.trans fun x hx ↦ by
                rw [hU'_eq]
                exact mem_projSubcube.mpr fun j hj ↦
                  mem_projSubcube.mp hx j fun hmem ↦ hj (Finset.mem_insert_of_mem hmem)
            exact bpClosure_subset_of_isBpClosed hsubU'
              (hU'_eq ▸ lem_projclosed (isProjection_projSubcube _ _))
          · have hU'_decomp : U' = bpClosure G 2 (H₁ ∪ (projSubcube S v₀ ∪ {w})) := by
              have h3 := (lem_general_bootstrap_facts_3 G 2 (U := H₁)
                (W := projSubcube S v₀ ∪ {w}) (W₁ := projSubcube S v₀) (W₂ := {w})
                (Finset.Subset.refl _) Finset.subset_union_left Finset.subset_union_right).1
              exact h3.symm
            rw [hU'_decomp]
            refine bpClosure_mono G 2 (Finset.union_subset_union_right (Finset.union_subset ?_ ?_))
            · intro x hx
              exact mem_projSubcube.mpr fun j hj ↦
                mem_projSubcube.mp hx j fun hmem ↦ hj (Finset.mem_insert_of_mem hmem)
            · exact Finset.singleton_subset_iff.mpr hw_P
        refine ⟨insert i F_S, b_S, hcl_eq.trans hU'_eq, ?_, ?_⟩
        · refine Finset.union_subset
            (((Finset.subset_union_left : F₁ ⊆ F₁ ∪ S).trans hF_S).trans
              (Finset.subset_insert i F_S)) ?_
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hjS
          · exact Finset.mem_insert_self _ F_S
          · exact Finset.mem_insert_of_mem (hF_S (Finset.mem_union_right F₁ hjS))
        · exact hH₁_S.trans fun x hx ↦ mem_projSubcube.mpr fun j hj ↦
            mem_projSubcube.mp hx j fun hmem ↦ hj (Finset.mem_insert_of_mem hmem)
  obtain ⟨F_all, b_all, hcl_all, hF_all, hH₁_all⟩ := hStep F₂ (Finset.Subset.refl F₂)
  have hH₂_eq : H₂ = projSubcube F₂ v₀ := by
    have h0 := eq_projSubcube_of_mem hk (isProjection_projSubcube F₂ b₂) hv₀
    rwa [projFreeCoords_projSubcube hk] at h0
  rw [← hH₂_eq] at hcl_all
  refine Finset.Subset.antisymm hsub_all ?_
  have hF_diff : diff ⊆ F_all := by
    intro i hi
    simp only [diff, mem_filter, mem_univ, true_and] at hi
    by_contra hi_not
    have hu₀_in : u₀ ∈ bpClosure G 2 (H₁ ∪ H₂) :=
      subset_bpClosure G 2 _ (Finset.mem_union_left H₂ hu₀)
    have hv₀_in : v₀ ∈ bpClosure G 2 (H₁ ∪ H₂) :=
      subset_bpClosure G 2 _ (Finset.mem_union_right H₁ hv₀)
    rw [hcl_all] at hu₀_in hv₀_in
    have hu_eq : u₀ i = b_all i := mem_projSubcube.mp hu₀_in i hi_not
    have hv_eq : v₀ i = b_all i := mem_projSubcube.mp hv₀_in i hi_not
    have hu_b1 : u₀ i = b₁ i := mem_projSubcube.mp hu₀ i hi.1
    have hv_b2 : v₀ i = b₂ i := mem_projSubcube.mp hv₀ i hi.2.1
    exact hi.2.2 ((hu_b1.symm.trans hu_eq).trans (hv_eq.symm.trans hv_b2))
  have htotal : F₁ ∪ F₂ ∪ diff ⊆ F_all := Finset.union_subset hF_all hF_diff
  have hb_eq : bpClosure G 2 (H₁ ∪ H₂) = projSubcube F_all b₁ := by
    rw [hcl_all]
    have h0 := eq_projSubcube_of_mem hk (isProjection_projSubcube F_all b_all)
      (hH₁_all (base_mem_projSubcube F₁ b₁))
    rwa [projFreeCoords_projSubcube hk] at h0
  rw [hb_eq]
  intro x hx
  exact mem_projSubcube.mpr fun j hj ↦ mem_projSubcube.mp hx j fun hmem ↦ hj (htotal hmem)

/-- **Lemma**: two projections `H', H''` at distance
`d ≤ 2` span a projection `H` with `dim(H) ≤ dim(H') + dim(H'') + d`. -/
theorem lem_projections_span_projection {n k : ℕ} (hk : 2 ≤ k)
    {H' H'' : Finset (Fin n → Fin k)} (hH' : IsProjection n k H') (hH'' : IsProjection n k H'')
    (hdist : vertexSetDist (uniformHammingGraph n k) H' H'' ≤ 2) :
    ∃ H : Finset (Fin n → Fin k), IsProjection n k H ∧
      projDim H ≤ projDim H' + projDim H'' + vertexSetDist (uniformHammingGraph n k) H' H'' ∧
      bpClosure (uniformHammingGraph n k) 2 (H' ∪ H'') = H := by
  rw [isProjection_iff] at hH' hH''
  obtain ⟨F₁, b₁, rfl⟩ := hH'
  obtain ⟨F₂, b₂, rfl⟩ := hH''
  have hcl := bpClosure_projSubcube_union_eq hk F₁ F₂ b₁ b₂ hdist
  refine ⟨_, isProjection_projSubcube _ b₁, ?_, hcl⟩
  rw [projDim_projSubcube hk, projDim_projSubcube hk, projDim_projSubcube hk,
    vertexSetDist_projSubcube_projSubcube]
  calc
    (F₁ ∪ F₂ ∪ Finset.univ.filter fun i ↦ i ∉ F₁ ∧ i ∉ F₂ ∧ b₁ i ≠ b₂ i).card
        ≤ (F₁ ∪ F₂).card + (Finset.univ.filter fun i ↦ i ∉ F₁ ∧ i ∉ F₂ ∧ b₁ i ≠ b₂ i).card :=
      Finset.card_union_le _ _
    _ ≤ (F₁.card + F₂.card) + _ := Nat.add_le_add_right (Finset.card_union_le F₁ F₂) _

/-- **Remark**: two projections at distance `≥ 3` do not
interact under 2-neighbor bootstrap percolation (`[H' ∪ H''] = H' ∪ H''`). -/
theorem rem_projections_at_dist_three {n k : ℕ} {H' H'' : Finset (Fin n → Fin k)}
    (hH' : IsProjection n k H') (hH'' : IsProjection n k H'')
    (hdist : 3 ≤ vertexSetDist (uniformHammingGraph n k) H' H'') :
    bpClosure (uniformHammingGraph n k) 2 (H' ∪ H'') = H' ∪ H'' := by
  let G := uniformHammingGraph n k
  rw [← isBpClosed_iff, isBpClosed_iff_forall_lt]
  intro v hv
  simp only [mem_union, not_or] at hv
  obtain ⟨hv1, hv2⟩ := hv
  have hnotBoth : ¬ ((∃ w₁ ∈ H', G.Adj v w₁) ∧ (∃ w₂ ∈ H'', G.Adj v w₂)) := by
    rintro ⟨⟨w₁, hw₁, hadj₁⟩, ⟨w₂, hw₂, hadj₂⟩⟩
    have hle : vertexSetDist G H' H'' ≤ G.dist w₁ w₂ := vertexSetDist_le G hw₁ hw₂
    dsimp only [G] at hle
    rw [dist_uniformHammingGraph] at hle
    have hd1 : hammingDist v w₁ = 1 :=
      (uniformHammingGraph_adj_iff_hammingDist_eq_one).mp hadj₁
    have hd2 : hammingDist v w₂ = 1 :=
      (uniformHammingGraph_adj_iff_hammingDist_eq_one).mp hadj₂
    have htri : hammingDist w₁ w₂ ≤ hammingDist w₁ v + hammingDist v w₂ :=
      hammingDist_triangle w₁ v w₂
    rw [hammingDist_comm w₁ v, hd1, hd2] at htri
    omega
  by_cases h1 : ∃ w₁ ∈ H', G.Adj v w₁
  · have h2 : ∀ w₂ ∈ H'', ¬ G.Adj v w₂ := fun w₂ hw₂ hadj ↦ hnotBoth ⟨h1, ⟨w₂, hw₂, hadj⟩⟩
    have hfilt : {w ∈ H' ∪ H'' | G.Adj v w} = {w ∈ H' | G.Adj v w} := by
      ext w
      simp only [mem_filter, mem_union]
      exact ⟨fun ⟨hw, hadj⟩ ↦ ⟨hw.resolve_right fun hw2 ↦ h2 w hw2 hadj, hadj⟩,
        fun ⟨hw, hadj⟩ ↦ ⟨Or.inl hw, hadj⟩⟩
    rw [hfilt]
    exact (isBpClosed_iff_forall_lt.mp (lem_projclosed hH')) v hv1
  · push Not at h1
    have hfilt : {w ∈ H' ∪ H'' | G.Adj v w} = {w ∈ H'' | G.Adj v w} := by
      ext w
      simp only [mem_filter, mem_union]
      exact ⟨fun ⟨hw, hadj⟩ ↦ ⟨hw.resolve_left fun hw1 ↦ h1 w hw1 hadj, hadj⟩,
        fun ⟨hw, hadj⟩ ↦ ⟨Or.inr hw, hadj⟩⟩
    rw [hfilt]
    exact (isBpClosed_iff_forall_lt.mp (lem_projclosed hH'')) v hv2

/-- Every sequentially spanning sequence of length `ℓ` is injective and spans a projection of
dimension `2ℓ` (assuming `2 ≤ k`). -/
theorem IsSeqSpanningSeq.bpClosure_isProjection {n k ℓ : ℕ} (hk : 2 ≤ k)
    {v : Fin (ℓ + 1) → (Fin n → Fin k)} (hv : IsSeqSpanningSeq v) :
    ∃ H : Finset (Fin n → Fin k), IsProjection n k H ∧ projDim H = 2 * ℓ ∧
      bpClosure (uniformHammingGraph n k) 2 (seqVertices v) = H := by
  induction ℓ with
  | zero =>
    have hsv : seqVertices v = {v 0} := by
      ext x
      simp only [mem_seqVertices, mem_singleton]
      exact ⟨fun ⟨j, hj⟩ ↦ by rw [Fin.eq_zero j] at hj; exact hj.symm,
        fun h ↦ ⟨0, h.symm⟩⟩
    refine ⟨{v 0}, isProjection_singleton (v 0), by simp, ?_⟩
    rw [hsv]
    exact isBpClosed_iff.mp (lem_projclosed (isProjection_singleton (v 0)))
  | succ m ih =>
    let v' : Fin (m + 1) → (Fin n → Fin k) := fun i ↦ v i.castSucc
    have hpref : ∀ r ≤ m + 1, seqPrefix v' r = seqPrefix v r := by
      intro r hr
      ext x
      simp only [mem_seqPrefix]
      refine ⟨fun ⟨j, hjr, hjx⟩ ↦ ⟨j.castSucc, hjr, hjx⟩, ?_⟩
      rintro ⟨j, hjr, hjx⟩
      exact ⟨⟨j.1, lt_of_lt_of_le hjr hr⟩, hjr, hjx⟩
    have hv' : IsSeqSpanningSeq v' := by
      rw [isSeqSpanningSeq_iff]
      intro i hi
      rw [hpref i.1 i.isLt.le]
      exact (isSeqSpanningSeq_iff.mp hv) i.castSucc hi
    obtain ⟨H', hH'_proj, hH'_dim, hH'_cl⟩ := ih hv'
    have hsv' : seqVertices v' = seqPrefix v (m + 1) := by
      ext x
      simp only [mem_seqVertices, mem_seqPrefix]
      refine ⟨fun ⟨j, hj⟩ ↦ ⟨j.castSucc, j.isLt, hj⟩, ?_⟩
      rintro ⟨j, hjm, hj⟩
      exact ⟨⟨j.1, hjm⟩, hj⟩
    have hH'_pref : bpClosure (uniformHammingGraph n k) 2 (seqPrefix v (m + 1)) = H' :=
      hsv' ▸ hH'_cl
    have hlast : vertexSetDist (uniformHammingGraph n k) H' {v (Fin.last (m + 1))} = 2 := by
      rw [← hH'_pref]
      exact (isSeqSpanningSeq_iff.mp hv) (Fin.last (m + 1)) (Nat.succ_pos m)
    have hlast' : vertexSetDist (uniformHammingGraph n k) {v (Fin.last (m + 1))} H' = 2 := by
      rw [vertexSetDist_comm]; exact hlast
    have hspan : bpClosure (uniformHammingGraph n k) 2 (seqVertices v) =
        bpClosure (uniformHammingGraph n k) 2 (H' ∪ {v (Fin.last (m + 1))}) := by
      have hunion : seqVertices v = seqPrefix v (m + 1) ∪ {v (Fin.last (m + 1))} := by
        ext x
        simp only [mem_seqVertices, mem_union, mem_seqPrefix, mem_singleton]
        constructor
        · rintro ⟨j, hj⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hlt | heq
          · exact Or.inl ⟨j, hlt, hj⟩
          · exact Or.inr ((congrArg v (Fin.ext heq)).symm.trans hj).symm
        · rintro (⟨j, _, hj⟩ | rfl)
          · exact ⟨j, hj⟩
          · exact ⟨Fin.last (m + 1), rfl⟩
      rw [hunion, ← hH'_pref]
      have h3 := (lem_general_bootstrap_facts_3 (uniformHammingGraph n k) 2
        (U := ∅) (W := seqPrefix v (m + 1) ∪ {v (Fin.last (m + 1))})
        (W₁ := seqPrefix v (m + 1)) (W₂ := {v (Fin.last (m + 1))})
        (Finset.Subset.refl _) Finset.subset_union_left Finset.subset_union_right).1
      rwa [Finset.empty_union, Finset.empty_union] at h3
    obtain ⟨H, hH_proj, hH_dim_le, hH_cl⟩ :=
      lem_projections_span_projection hk hH'_proj (isProjection_singleton (v (Fin.last (m + 1))))
        (by rw [hlast])
    refine ⟨H, hH_proj, ?_, hspan.trans hH_cl⟩
    have hdim_upper : projDim H ≤ 2 * (m + 1) := by
      rw [projDim_singleton, hlast, hH'_dim] at hH_dim_le
      omega
    have hdim_lower : 2 * (m + 1) ≤ projDim H := by
      rw [isProjection_iff] at hH'_proj
      obtain ⟨F', base', rfl⟩ := hH'_proj
      have hH_eq := hH_cl.symm
      rw [bpClosure_projSubcube_union_singleton_eq (v (Fin.last (m + 1))) F' base'
        (by rw [hlast'])] at hH_eq
      subst hH_eq
      let diff := Finset.univ.filter fun i ↦ i ∉ F' ∧ v (Fin.last (m + 1)) i ≠ base' i
      have hdiff_card : diff.card = 2 := by
        rw [← vertexSetDist_singleton_projSubcube (v (Fin.last (m + 1))) F' base']
        exact hlast'
      have hdisj : Disjoint F' diff := Finset.disjoint_left.mpr fun i hi hdi ↦ by
        simp only [diff, mem_filter, mem_univ, true_and] at hdi
        exact hdi.1 hi
      rw [projDim_projSubcube hk, Finset.card_union_of_disjoint hdisj,
        ← projDim_projSubcube hk F' base', hH'_dim, hdiff_card]
      omega
    omega

/-- **Lemma**: a sequentially spanning set `U` spans a
projection `H` of dimension `2 * (U.card - 1)` (`2 ≤ k`). -/
theorem lem_seqspanningspansprojection {n k : ℕ} (hk : 2 ≤ k)
    {U : Finset (Fin n → Fin k)} (hU : IsSeqSpanningSet n k U) :
    ∃ H : Finset (Fin n → Fin k), IsProjection n k H ∧ projDim H = 2 * (U.card - 1) ∧
      bpClosure (uniformHammingGraph n k) 2 U = H := by
  rw [isSeqSpanningSet_iff] at hU
  obtain ⟨_, ℓ, v, hcard, rfl, hv⟩ := hU
  obtain ⟨H, hH_proj, hH_dim, hH_cl⟩ := hv.bpClosure_isProjection hk
  refine ⟨H, hH_proj, ?_, hH_cl⟩
  rw [hH_dim, hcard]
  omega

end ProjectionsAndSpanning

end Papers.arxiv_2406_13341
