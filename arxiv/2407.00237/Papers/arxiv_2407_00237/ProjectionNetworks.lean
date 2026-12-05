module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2407_00237.ProjectionDefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 4.2 (`lem:proj_prop` Part 1): Solution Parity Preservation for Projection Networks

This module proves Part 1 of `Lemma lem:proj_prop` (`main.tex:1161-1163`) of `arXiv:2407.00237`,
together with the `V₁`-trace-preserving forward and backward path replacement theorems
`replace_with_projNet_trace` and `lift_from_projNet_trace`.

## Main results

* `Papers.arxiv_2407_00237.replace_with_projNet_trace`
* `Papers.arxiv_2407_00237.lift_from_projNet_trace`
* `Papers.arxiv_2407_00237.lem_proj_prop_part1`
-/

public section

namespace Papers.arxiv_2407_00237

open SimpleGraph

section ProjectionPart1

variable {V₁ V₂ : Type*}

private theorem fin3_exhaustive {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (r : Fin 3) : r = a ∨ r = b ∨ r = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases r <;> simp_all

/-- Forward replacement preserving the exact `V₁`-trace: any `amalgInl s → amalgInr t` dipath `P`
in `dirAmalg G₁ G_m f₁ f₂` yields an `N ∈ S` and a dipath `P'` in `dirAmalg G₁ N.digraph` of the
exact same parity and the exact same `V₁`-trace! -/
theorem replace_with_projNet_trace {G₁ : Digraph V₁} {G_m : Digraph V₂}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) {s : V₁} {t : V₂} (ht : t ∉ Set.range f₂)
    {S : Set ProjectionNetwork} (hS : IsProjectionSet G_m f₂ t S)
    {P : List (Quotient (amalgSetoid f₁ f₂))}
    (hP : (dirAmalg G₁ G_m f₁ f₂).IsDipath (amalgInl f₁ f₂ s) (amalgInr f₁ f₂ t) P) :
    ∃ N ∈ S, ∃ P' : List (Quotient (amalgSetoid f₁ projTerm)),
      (dirAmalg G₁ N.digraph f₁ projTerm).IsDipath
        (amalgInl f₁ projTerm s) (amalgInr f₁ projTerm projTarget) P' ∧
      pathParity P' = pathParity P ∧
      leftTrace hf₁ projTerm_injective P' = leftTrace hf₁ hf₂ P := by
  have hinjL' := SimpleGraph.amalgInl_injective hf₁ projTerm_injective
  have hdec := amalg_path_to_target_decomp hf₁ hf₂ ht hP
  cases hdec with
  | type1 i Qa Qm hQa hQm hQm_av hPeq hPpar =>
    have hreal : RealizesSnapshot G_m f₂ t (.type1 i (pathParity Qm)) :=
      ⟨Qm, hQm, hQm_av, rfl⟩
    obtain ⟨N, hNS, hNspec⟩ := hS.2 _ hreal
    cases N with
    | type1 i' p₁ =>
      simp only [ProjectionNetwork.spec_type1, SnapshotSpec.type1.injEq] at hNspec
      rcases hNspec with ⟨hi', hp'⟩
      subst i'; subst p₁
      have hseg := isDipath_segPath (projTerm_ne_three i) (projTerm_ne_six i) (by decide)
        (G := (ProjectionNetwork.type1 i (pathParity Qm)).digraph) (fun _ _ h ↦ h)
      have hQa' := isDipath_amalgInl (G₂ := (ProjectionNetwork.type1 i (pathParity Qm)).digraph)
        hf₁ projTerm_injective hQa
      have hseg' := isDipath_amalgInr (G₁ := G₁) hf₁ projTerm_injective hseg.1
      rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ projTerm i] at hseg'
      have hdisj : ∀ z, z ∈ Qa.map (amalgInl f₁ projTerm) →
          z ∈ (segPath (projTerm i) projTarget 6 (pathParity Qm)).map (amalgInr f₁ projTerm) →
          z = amalgInl f₁ projTerm (f₁ i) := by
        intro z h1 h2
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp h1
        obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h2
        obtain ⟨r, hr1, hr2⟩ :=
          (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ projTerm_injective).mp hxy.symm
        rcases mem_segPath hy with rfl | rfl | rfl
        · rw [← hr1, projTerm_injective hr2]
        · exact absurd hr2 (projTerm_ne_six r)
        · exact absurd hr2 (projTerm_ne_three r)
      obtain ⟨hcat, hpar⟩ := isDipath_append_of_inter_eq hQa' hseg' hdisj
      refine ⟨_, hNS, _, hcat, ?_, ?_⟩
      · rw [hpar, pathParity_map, pathParity_map, hseg.2, hPpar]
      · have hno_Qm : ∀ y ∈ Qm.tail, y ∉ Set.range f₂ := by
          intro y hy ⟨r, hr⟩
          subst hr
          by_cases hri : r = i
          · subst hri
            rcases Qm with _ | ⟨a, as⟩
            · simp at hy
            have ha : a = f₂ r := Option.some.inj hQm.2.1; subst ha
            exact (List.nodup_cons.mp hQm.1).1 hy
          · exact hQm_av r hri (List.mem_of_mem_tail hy)
        have hno_seg : ∀ y ∈ (segPath (projTerm i) projTarget 6 (pathParity Qm)).tail,
            y ∉ Set.range projTerm := by
          intro y hy ⟨r, hr⟩
          subst hr
          rcases mem_segPath_tail hy with h | h
          · exact projTerm_ne_six r h
          · exact projTerm_ne_three r h
        rw [hPeq, leftTrace_append, leftTrace_append, leftTrace_map_amalgInl,
          leftTrace_map_amalgInl, ← List.map_tail, ← List.map_tail,
          leftTrace_map_amalgInr_of_no_term hf₁ projTerm_injective hno_seg,
          leftTrace_map_amalgInr_of_no_term hf₁ hf₂ hno_Qm]
    | type2 _ _ _ _ _ => simp at hNspec
    | type3 _ _ _ _ _ _ _ _ _ => simp at hNspec
    | type4 _ _ _ _ _ _ _ _ => simp at hNspec
  | type2 i j hij Qa Qm₁ Qm₂ hQa hj_nQa hQm₁ hQm₂ hdisj12 hav hPeq hPpar =>
    have hreal : RealizesSnapshot G_m f₂ t (.type2 i j hij (pathParity Qm₁ + pathParity Qm₂)) :=
      ⟨Qm₁, Qm₂, hQm₁, hQm₂, hdisj12, hav, rfl⟩
    obtain ⟨N, hNS, hNspec⟩ := hS.2 _ hreal
    cases N with
    | type2 i' j' hij' p₁ p₂ =>
      simp only [ProjectionNetwork.spec_type2, SnapshotSpec.type2.injEq] at hNspec
      rcases hNspec with ⟨hi', hj', hp_eq⟩
      subst i'; subst j'
      let N₀ := ProjectionNetwork.type2 i j hij p₁ p₂
      have hseg1 := isDipath_segPath (projTerm_injective.ne hij) (projTerm_ne_four i)
        (projTerm_ne_four j) (G := N₀.digraph) (fun _ _ h ↦ Or.inl h)
      have hseg2 := isDipath_segPath (projTerm_ne_three j) (projTerm_ne_six j) (by decide)
        (G := N₀.digraph) (fun _ _ h ↦ Or.inr h)
      have hQa' := isDipath_amalgInl (G₂ := N₀.digraph) hf₁ projTerm_injective hQa
      have hseg1' := isDipath_amalgInr (G₁ := G₁) hf₁ projTerm_injective hseg1.1
      have hseg2' := isDipath_amalgInr (G₁ := G₁) hf₁ projTerm_injective hseg2.1
      rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ projTerm i,
        ← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ projTerm j] at hseg1'
      rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ projTerm j] at hseg2'
      have hdisj_a1 : ∀ z, z ∈ Qa.map (amalgInl f₁ projTerm) →
          z ∈ (segPath (projTerm i) (projTerm j) 4 p₁).map (amalgInr f₁ projTerm) →
          z = amalgInl f₁ projTerm (f₁ i) := by
        intro z h1 h2
        obtain ⟨x, hxQa, rfl⟩ := List.mem_map.mp h1
        obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h2
        obtain ⟨r, hr1, hr2⟩ :=
          (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ projTerm_injective).mp hxy.symm
        rcases mem_segPath hy with rfl | rfl | rfl
        · rw [← hr1, projTerm_injective hr2]
        · exact absurd hr2 (projTerm_ne_four r)
        · rw [projTerm_injective hr2] at hr1; exact absurd (hr1 ▸ hxQa) hj_nQa
      obtain ⟨hc1, hp1⟩ := isDipath_append_of_inter_eq hQa' hseg1' hdisj_a1
      have hdisj_12 : ∀ z, z ∈ Qa.map (amalgInl f₁ projTerm) ++
            ((segPath (projTerm i) (projTerm j) 4 p₁).map (amalgInr f₁ projTerm)).tail →
          z ∈ (segPath (projTerm j) projTarget 6 p₂).map (amalgInr f₁ projTerm) →
          z = amalgInl f₁ projTerm (f₁ j) := by
        intro z h1 h2
        obtain ⟨y, hy, hzy⟩ := List.mem_map.mp h2
        rcases List.mem_append.mp h1 with ha | hb
        · obtain ⟨x, hxQa, hzx⟩ := List.mem_map.mp ha
          obtain ⟨r, hr1, hr2⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ projTerm_injective).mp
            (hzx.trans hzy.symm)
          rcases mem_segPath hy with rfl | rfl | rfl
          · rw [projTerm_injective hr2] at hr1; exact absurd (hr1 ▸ hxQa) hj_nQa
          · exact absurd hr2 (projTerm_ne_six r)
          · exact absurd hr2 (projTerm_ne_three r)
        · obtain ⟨y', hy', hzy'⟩ := List.mem_map.mp (List.mem_of_mem_tail hb)
          have hyy' : y' = y := SimpleGraph.amalgInr_injective hf₁ projTerm_injective
            (hzy'.trans hzy.symm)
          subst hyy'
          rcases mem_segPath hy with rfl | rfl | rfl
          · exact hzy.symm.trans (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ projTerm j).symm
          · rcases mem_segPath hy' with h | h | h
            · exact absurd h.symm (projTerm_ne_six i)
            · exact absurd h (by decide)
            · exact absurd h.symm (projTerm_ne_six j)
          · rcases mem_segPath hy' with h | h | h
            · exact absurd h.symm (projTerm_ne_three i)
            · exact absurd h (by decide)
            · exact absurd h.symm (projTerm_ne_three j)
      obtain ⟨hc2, hp2⟩ := isDipath_append_of_inter_eq hc1 hseg2' hdisj_12
      refine ⟨N₀, hNS, _, hc2, ?_, ?_⟩
      · rw [hp2, hp1, pathParity_map, pathParity_map, pathParity_map, hseg1.2, hseg2.2, ← hPpar,
          ← hp_eq]
        ring
      · have hno_Qm2 : ∀ y ∈ Qm₂.tail, y ∉ Set.range f₂ := by
          intro y hy ⟨r, hr⟩; subst hr
          by_cases hrj : r = j
          · subst hrj
            rcases Qm₂ with _ | ⟨a, as⟩
            · simp at hy
            have ha : a = f₂ r := Option.some.inj hQm₂.2.1; subst ha
            exact (List.nodup_cons.mp hQm₂.1).1 hy
          · by_cases hri : r = i
            · subst hri
              exact hij (hf₂ (hdisj12 (f₂ r) (isDipath_start_mem hQm₁) (List.mem_of_mem_tail hy)))
            · exact (hav r hri hrj).2 (List.mem_of_mem_tail hy)
        have hno_seg2 : ∀ y ∈ (segPath (projTerm j) projTarget 6 p₂).tail,
            y ∉ Set.range projTerm := by
          intro y hy ⟨r, hr⟩; subst hr
          rcases mem_segPath_tail hy with h | h
          · exact projTerm_ne_six r h
          · exact projTerm_ne_three r h
        rw [hPeq, leftTrace_append, leftTrace_append, leftTrace_append, leftTrace_append,
          leftTrace_map_amalgInl, leftTrace_map_amalgInl,
          leftTrace_map_amalgInr_tail_to_term hf₁ projTerm_injective hseg1.1.2.1 hseg1.1.2.2.1
            hseg1.1.1 (fun y hy ⟨r, hr⟩ ↦ by
              rcases mem_segPath hy with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hr (projTerm_ne_four r)
              · exact Or.inr rfl),
          leftTrace_map_amalgInr_tail_to_term hf₁ hf₂ hQm₁.2.1 hQm₁.2.2.1 hQm₁.1
            (fun y hy ⟨r, hr⟩ ↦ by
              subst hr
              by_cases h1 : r = i
              · exact Or.inl (by rw [h1])
              · by_cases h2 : r = j
                · exact Or.inr (by rw [h2])
                · exact absurd hy (hav r h1 h2).1),
          ← List.map_tail, ← List.map_tail,
          leftTrace_map_amalgInr_of_no_term hf₁ projTerm_injective hno_seg2,
          leftTrace_map_amalgInr_of_no_term hf₁ hf₂ hno_Qm2]
    | type1 _ _ => simp at hNspec
    | type3 _ _ _ _ _ _ _ _ _ => simp at hNspec
    | type4 _ _ _ _ _ _ _ _ => simp at hNspec
  | type3 i j k hij hjk hik Qa Qm₁ Qm₂ Qm₃ hQa hj_nQa hk_nQa h3dpp hPeq hPpar =>
    have hreal : RealizesSnapshot G_m f₂ t
        (.type3 i j k hij hjk hik (pathParity Qm₁ + pathParity Qm₂ + pathParity Qm₃)) :=
      ⟨Qm₁, Qm₂, Qm₃, h3dpp⟩
    obtain ⟨N, hNS, hNspec⟩ := hS.2 _ hreal
    cases N with
    | type3 i' j' k' hij' hjk' hik' p₁ p₂ p₃ =>
      simp only [ProjectionNetwork.spec_type3, SnapshotSpec.type3.injEq] at hNspec
      rcases hNspec with ⟨hi', hj', hk', hp_eq⟩
      subst i'; subst j'; subst k'
      let N₀ := ProjectionNetwork.type3 i j k hij hjk hik p₁ p₂ p₃
      have hseg1 := isDipath_segPath (projTerm_injective.ne hij) (projTerm_ne_four i)
        (projTerm_ne_four j) (G := N₀.digraph) (fun _ _ h ↦ Or.inl h)
      have hseg2 := isDipath_segPath (projTerm_injective.ne hjk) (projTerm_ne_five j)
        (projTerm_ne_five k) (G := N₀.digraph) (fun _ _ h ↦ Or.inr (Or.inl h))
      have hseg3 := isDipath_segPath (projTerm_ne_three k) (projTerm_ne_six k) (by decide)
        (G := N₀.digraph) (fun _ _ h ↦ Or.inr (Or.inr h))
      have hQa' := isDipath_amalgInl (G₂ := N₀.digraph) hf₁ projTerm_injective hQa
      have hseg1' := isDipath_amalgInr (G₁ := G₁) hf₁ projTerm_injective hseg1.1
      have hseg2' := isDipath_amalgInr (G₁ := G₁) hf₁ projTerm_injective hseg2.1
      have hseg3' := isDipath_amalgInr (G₁ := G₁) hf₁ projTerm_injective hseg3.1
      rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ projTerm i,
        ← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ projTerm j] at hseg1'
      rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ projTerm j,
        ← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ projTerm k] at hseg2'
      rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ projTerm k] at hseg3'
      have hdisj_a1 : ∀ z, z ∈ Qa.map (amalgInl f₁ projTerm) →
          z ∈ (segPath (projTerm i) (projTerm j) 4 p₁).map (amalgInr f₁ projTerm) →
          z = amalgInl f₁ projTerm (f₁ i) := by
        intro z h1 h2
        obtain ⟨x, hxQa, rfl⟩ := List.mem_map.mp h1
        obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h2
        obtain ⟨r, hr1, hr2⟩ :=
          (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ projTerm_injective).mp hxy.symm
        rcases mem_segPath hy with rfl | rfl | rfl
        · rw [← hr1, projTerm_injective hr2]
        · exact absurd hr2 (projTerm_ne_four r)
        · rw [projTerm_injective hr2] at hr1; exact absurd (hr1 ▸ hxQa) hj_nQa
      obtain ⟨hc1, hp1⟩ := isDipath_append_of_inter_eq hQa' hseg1' hdisj_a1
      have hdisj_12 : ∀ z, z ∈ Qa.map (amalgInl f₁ projTerm) ++
            ((segPath (projTerm i) (projTerm j) 4 p₁).map (amalgInr f₁ projTerm)).tail →
          z ∈ (segPath (projTerm j) (projTerm k) 5 p₂).map (amalgInr f₁ projTerm) →
          z = amalgInl f₁ projTerm (f₁ j) := by
        intro z h1 h2
        obtain ⟨y, hy, hzy⟩ := List.mem_map.mp h2
        rcases List.mem_append.mp h1 with ha | hb
        · obtain ⟨x, hxQa, hzx⟩ := List.mem_map.mp ha
          obtain ⟨r, hr1, hr2⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ projTerm_injective).mp
            (hzx.trans hzy.symm)
          rcases mem_segPath hy with rfl | rfl | rfl
          · rw [projTerm_injective hr2] at hr1; exact absurd (hr1 ▸ hxQa) hj_nQa
          · exact absurd hr2 (projTerm_ne_five r)
          · rw [projTerm_injective hr2] at hr1; exact absurd (hr1 ▸ hxQa) hk_nQa
        · obtain ⟨y', hy', hzy'⟩ := List.mem_map.mp (List.mem_of_mem_tail hb)
          have hyy' : y' = y := SimpleGraph.amalgInr_injective hf₁ projTerm_injective
            (hzy'.trans hzy.symm)
          subst hyy'
          rcases mem_segPath hy with rfl | rfl | rfl
          · exact hzy.symm.trans (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ projTerm j).symm
          · rcases mem_segPath hy' with h | h | h
            · exact absurd h.symm (projTerm_ne_five i)
            · exact absurd h (by decide)
            · exact absurd h.symm (projTerm_ne_five j)
          · rcases mem_segPath hy' with h | h | h
            · exact absurd (projTerm_injective h) hik.symm
            · exact absurd h (projTerm_ne_four k)
            · exact absurd (projTerm_injective h) hjk.symm
      obtain ⟨hc2, hp2⟩ := isDipath_append_of_inter_eq hc1 hseg2' hdisj_12
      have hdisj_23 : ∀ z, z ∈ (Qa.map (amalgInl f₁ projTerm) ++
            ((segPath (projTerm i) (projTerm j) 4 p₁).map (amalgInr f₁ projTerm)).tail) ++
            ((segPath (projTerm j) (projTerm k) 5 p₂).map (amalgInr f₁ projTerm)).tail →
          z ∈ (segPath (projTerm k) projTarget 6 p₃).map (amalgInr f₁ projTerm) →
          z = amalgInl f₁ projTerm (f₁ k) := by
        intro z h1 h2
        obtain ⟨y, hy, hzy⟩ := List.mem_map.mp h2
        rcases List.mem_append.mp h1 with h1a | h2b
        · rcases List.mem_append.mp h1a with ha | hb
          · obtain ⟨x, hxQa, hzx⟩ := List.mem_map.mp ha
            obtain ⟨r, hr1, hr2⟩ :=
              (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ projTerm_injective).mp (hzx.trans hzy.symm)
            rcases mem_segPath hy with rfl | rfl | rfl
            · rw [projTerm_injective hr2] at hr1; exact absurd (hr1 ▸ hxQa) hk_nQa
            · exact absurd hr2 (projTerm_ne_six r)
            · exact absurd hr2 (projTerm_ne_three r)
          · obtain ⟨y', hy', hzy'⟩ := List.mem_map.mp (List.mem_of_mem_tail hb)
            have hyy' : y' = y := SimpleGraph.amalgInr_injective hf₁ projTerm_injective
              (hzy'.trans hzy.symm)
            subst hyy'
            rcases mem_segPath hy with rfl | rfl | rfl
            · rcases mem_segPath hy' with h | h | h
              · exact absurd (projTerm_injective h) hik.symm
              · exact absurd h (projTerm_ne_four k)
              · exact absurd (projTerm_injective h) hjk.symm
            · rcases mem_segPath hy' with h | h | h
              · exact absurd h.symm (projTerm_ne_six i)
              · exact absurd h (by decide)
              · exact absurd h.symm (projTerm_ne_six j)
            · rcases mem_segPath hy' with h | h | h
              · exact absurd h.symm (projTerm_ne_three i)
              · exact absurd h (by decide)
              · exact absurd h.symm (projTerm_ne_three j)
        · obtain ⟨y', hy', hzy'⟩ := List.mem_map.mp (List.mem_of_mem_tail h2b)
          have hyy' : y' = y := SimpleGraph.amalgInr_injective hf₁ projTerm_injective
            (hzy'.trans hzy.symm)
          subst hyy'
          rcases mem_segPath hy with rfl | rfl | rfl
          · exact hzy.symm.trans (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ projTerm k).symm
          · rcases mem_segPath hy' with h | h | h
            · exact absurd h.symm (projTerm_ne_six j)
            · exact absurd h (by decide)
            · exact absurd h.symm (projTerm_ne_six k)
          · rcases mem_segPath hy' with h | h | h
            · exact absurd h.symm (projTerm_ne_three j)
            · exact absurd h (by decide)
            · exact absurd h.symm (projTerm_ne_three k)
      obtain ⟨hc3, hp3⟩ := isDipath_append_of_inter_eq hc2 hseg3' hdisj_23
      refine ⟨N₀, hNS, _, hc3, ?_, ?_⟩
      · rw [hp3, hp2, hp1, pathParity_map, pathParity_map, pathParity_map, pathParity_map,
          hseg1.2, hseg2.2, hseg3.2, ← hPpar, ← hp_eq]
        ring
      · obtain ⟨hQm₁, hQm₂, hQm₃, hd12, hd23, hd13, _⟩ := h3dpp
        have hno_Qm3 : ∀ y ∈ Qm₃.tail, y ∉ Set.range f₂ := by
          intro y hy ⟨r, hr⟩; subst hr
          rcases fin3_exhaustive hij hjk hik r with rfl | rfl | rfl
          · exact hd13 (f₂ r) (isDipath_start_mem hQm₁) (List.mem_of_mem_tail hy)
          · exact hjk (hf₂ (hd23 (f₂ r) (isDipath_start_mem hQm₂) (List.mem_of_mem_tail hy)))
          · rcases Qm₃ with _ | ⟨a, as⟩
            · simp at hy
            have ha : a = f₂ r := Option.some.inj hQm₃.2.1; subst ha
            exact (List.nodup_cons.mp hQm₃.1).1 hy
        have hno_seg3 : ∀ y ∈ (segPath (projTerm k) projTarget 6 p₃).tail,
            y ∉ Set.range projTerm := by
          intro y hy ⟨r, hr⟩; subst hr
          rcases mem_segPath_tail hy with h | h
          · exact projTerm_ne_six r h
          · exact projTerm_ne_three r h
        have hfin3 : ∀ r : Fin 3, r = i ∨ r = j ∨ r = k := fin3_exhaustive hij hjk hik
        rw [hPeq, leftTrace_append, leftTrace_append, leftTrace_append, leftTrace_append,
          leftTrace_append, leftTrace_append, leftTrace_map_amalgInl, leftTrace_map_amalgInl,
          leftTrace_map_amalgInr_tail_to_term hf₁ projTerm_injective hseg1.1.2.1 hseg1.1.2.2.1
            hseg1.1.1 (fun y hy ⟨r, hr⟩ ↦ by
              rcases mem_segPath hy with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hr (projTerm_ne_four r)
              · exact Or.inr rfl),
          leftTrace_map_amalgInr_tail_to_term hf₁ hf₂ hQm₁.2.1 hQm₁.2.2.1 hQm₁.1
            (fun y hy ⟨r, hr⟩ ↦ by
              subst hr
              rcases hfin3 r with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd (hd13 (f₂ r) hy (isDipath_start_mem hQm₃)) id),
          leftTrace_map_amalgInr_tail_to_term hf₁ projTerm_injective hseg2.1.2.1 hseg2.1.2.2.1
            hseg2.1.1 (fun y hy ⟨r, hr⟩ ↦ by
              rcases mem_segPath hy with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hr (projTerm_ne_five r)
              · exact Or.inr rfl),
          leftTrace_map_amalgInr_tail_to_term hf₁ hf₂ hQm₂.2.1 hQm₂.2.2.1 hQm₂.1
            (fun y hy ⟨r, hr⟩ ↦ by
              subst hr
              rcases hfin3 r with rfl | rfl | rfl
              · exact absurd (hf₂ (hd12 (f₂ r) (isDipath_start_mem hQm₁) hy)) hij
              · exact Or.inl rfl
              · exact Or.inr rfl),
          ← List.map_tail, ← List.map_tail,
          leftTrace_map_amalgInr_of_no_term hf₁ projTerm_injective hno_seg3,
          leftTrace_map_amalgInr_of_no_term hf₁ hf₂ hno_Qm3]
    | type1 _ _ => simp at hNspec
    | type2 _ _ _ _ _ => simp at hNspec
    | type4 _ _ _ _ _ _ _ _ => simp at hNspec
  | type4 i j k hij hjk hik Qa Qb Qm₁ Qm₂ hQa hQb hdisj_ab hQm₁ hQm₂ hdisj_m hPeq hPpar =>
    have hreal : RealizesSnapshot G_m f₂ t
        (.type4 i j k hij hjk hik (pathParity Qm₁ + pathParity Qm₂)) :=
      ⟨Qm₁, Qm₂, hQm₁, hQm₂, hdisj_m, rfl⟩
    obtain ⟨N, hNS, hNspec⟩ := hS.2 _ hreal
    cases N with
    | type4 i' j' k' hij' hjk' hik' p₁ p₂ =>
      simp only [ProjectionNetwork.spec_type4, SnapshotSpec.type4.injEq] at hNspec
      rcases hNspec with ⟨hi', hj', hk', hp_eq⟩
      subst i'; subst j'; subst k'
      let N₀ := ProjectionNetwork.type4 i j k hij hjk hik p₁ p₂
      have hseg1 := isDipath_segPath (projTerm_injective.ne hij) (projTerm_ne_four i)
        (projTerm_ne_four j) (G := N₀.digraph) (fun _ _ h ↦ Or.inl h)
      have hseg2 := isDipath_segPath (projTerm_ne_three k) (projTerm_ne_six k) (by decide)
        (G := N₀.digraph) (fun _ _ h ↦ Or.inr h)
      have hQa' := isDipath_amalgInl (G₂ := N₀.digraph) hf₁ projTerm_injective hQa
      have hQb' := isDipath_amalgInl (G₂ := N₀.digraph) hf₁ projTerm_injective hQb
      have hseg1' := isDipath_amalgInr (G₁ := G₁) hf₁ projTerm_injective hseg1.1
      have hseg2' := isDipath_amalgInr (G₁ := G₁) hf₁ projTerm_injective hseg2.1
      rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ projTerm i,
        ← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ projTerm j] at hseg1'
      rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ projTerm k] at hseg2'
      have hj_nQa : f₁ j ∉ Qa := fun hm ↦ hdisj_ab _ hm (isDipath_start_mem hQb)
      have hk_nQa : f₁ k ∉ Qa := fun hm ↦ hdisj_ab _ hm (isDipath_end_mem hQb)
      have hi_nQb : f₁ i ∉ Qb := fun hm ↦ hdisj_ab _ (isDipath_end_mem hQa) hm
      have hdisj_a1 : ∀ z, z ∈ Qa.map (amalgInl f₁ projTerm) →
          z ∈ (segPath (projTerm i) (projTerm j) 4 p₁).map (amalgInr f₁ projTerm) →
          z = amalgInl f₁ projTerm (f₁ i) := by
        intro z h1 h2
        obtain ⟨x, hxQa, rfl⟩ := List.mem_map.mp h1
        obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h2
        obtain ⟨r, hr1, hr2⟩ :=
          (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ projTerm_injective).mp hxy.symm
        rcases mem_segPath hy with rfl | rfl | rfl
        · rw [← hr1, projTerm_injective hr2]
        · exact absurd hr2 (projTerm_ne_four r)
        · rw [projTerm_injective hr2] at hr1; exact absurd (hr1 ▸ hxQa) hj_nQa
      obtain ⟨hc1, hp1⟩ := isDipath_append_of_inter_eq hQa' hseg1' hdisj_a1
      have hdisj_1b : ∀ z, z ∈ Qa.map (amalgInl f₁ projTerm) ++
            ((segPath (projTerm i) (projTerm j) 4 p₁).map (amalgInr f₁ projTerm)).tail →
          z ∈ Qb.map (amalgInl f₁ projTerm) →
          z = amalgInl f₁ projTerm (f₁ j) := by
        intro z h1 h2
        obtain ⟨x, hxQb, rfl⟩ := List.mem_map.mp h2
        rcases List.mem_append.mp h1 with ha | hb
        · obtain ⟨x', hx'Qa, hxx'⟩ := List.mem_map.mp ha
          exact absurd (hinjL' hxx' ▸ hxQb) (fun hm ↦ hdisj_ab _ hx'Qa hm)
        · obtain ⟨y, hy, hxy⟩ := List.mem_map.mp (List.mem_of_mem_tail hb)
          obtain ⟨r, hr1, hr2⟩ :=
            (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ projTerm_injective).mp hxy.symm
          rcases mem_segPath hy with rfl | rfl | rfl
          · rw [projTerm_injective hr2] at hr1; exact absurd (hr1 ▸ hxQb) hi_nQb
          · exact absurd hr2 (projTerm_ne_four r)
          · rw [← hr1, projTerm_injective hr2]
      obtain ⟨hc2, hp2⟩ := isDipath_append_of_inter_eq hc1 hQb' hdisj_1b
      have hdisj_b2 : ∀ z, z ∈ (Qa.map (amalgInl f₁ projTerm) ++
            ((segPath (projTerm i) (projTerm j) 4 p₁).map (amalgInr f₁ projTerm)).tail) ++
            (Qb.map (amalgInl f₁ projTerm)).tail →
          z ∈ (segPath (projTerm k) projTarget 6 p₂).map (amalgInr f₁ projTerm) →
          z = amalgInl f₁ projTerm (f₁ k) := by
        intro z h1 h2
        obtain ⟨y, hy, hzy⟩ := List.mem_map.mp h2
        rcases List.mem_append.mp h1 with h1a | h2b
        · rcases List.mem_append.mp h1a with ha | hb
          · obtain ⟨x, hxQa, hzx⟩ := List.mem_map.mp ha
            obtain ⟨r, hr1, hr2⟩ :=
              (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ projTerm_injective).mp (hzx.trans hzy.symm)
            rcases mem_segPath hy with rfl | rfl | rfl
            · rw [projTerm_injective hr2] at hr1; exact absurd (hr1 ▸ hxQa) hk_nQa
            · exact absurd hr2 (projTerm_ne_six r)
            · exact absurd hr2 (projTerm_ne_three r)
          · obtain ⟨y', hy', hzy'⟩ := List.mem_map.mp (List.mem_of_mem_tail hb)
            have hyy' : y' = y := SimpleGraph.amalgInr_injective hf₁ projTerm_injective
              (hzy'.trans hzy.symm)
            subst hyy'
            rcases mem_segPath hy with rfl | rfl | rfl
            · rcases mem_segPath hy' with h | h | h
              · exact absurd (projTerm_injective h) hik.symm
              · exact absurd h (projTerm_ne_four k)
              · exact absurd (projTerm_injective h) hjk.symm
            · rcases mem_segPath hy' with h | h | h
              · exact absurd h.symm (projTerm_ne_six i)
              · exact absurd h (by decide)
              · exact absurd h.symm (projTerm_ne_six j)
            · rcases mem_segPath hy' with h | h | h
              · exact absurd h.symm (projTerm_ne_three i)
              · exact absurd h (by decide)
              · exact absurd h.symm (projTerm_ne_three j)
        · obtain ⟨x, hxQb, hzx⟩ := List.mem_map.mp (List.mem_of_mem_tail h2b)
          obtain ⟨r, hr1, hr2⟩ :=
            (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ projTerm_injective).mp (hzx.trans hzy.symm)
          rcases mem_segPath hy with rfl | rfl | rfl
          · rw [← hzx, ← hr1, projTerm_injective hr2]
          · exact absurd hr2 (projTerm_ne_six r)
          · exact absurd hr2 (projTerm_ne_three r)
      obtain ⟨hc3, hp3⟩ := isDipath_append_of_inter_eq hc2 hseg2' hdisj_b2
      refine ⟨N₀, hNS, _, hc3, ?_, ?_⟩
      · rw [hp3, hp2, hp1, pathParity_map, pathParity_map, pathParity_map, pathParity_map,
          hseg1.2, hseg2.2, ← hPpar, ← hp_eq]
        ring
      · have hfin3 : ∀ r : Fin 3, r = i ∨ r = j ∨ r = k := fin3_exhaustive hij hjk hik
        have hno_Qm2 : ∀ y ∈ Qm₂.tail, y ∉ Set.range f₂ := by
          intro y hy ⟨r, hr⟩; subst hr
          rcases hfin3 r with rfl | rfl | rfl
          · exact hdisj_m (f₂ r) (isDipath_start_mem hQm₁) (List.mem_of_mem_tail hy)
          · exact hdisj_m (f₂ r) (isDipath_end_mem hQm₁) (List.mem_of_mem_tail hy)
          · rcases Qm₂ with _ | ⟨a, as⟩
            · simp at hy
            have ha : a = f₂ r := Option.some.inj hQm₂.2.1; subst ha
            exact (List.nodup_cons.mp hQm₂.1).1 hy
        have hno_seg2 : ∀ y ∈ (segPath (projTerm k) projTarget 6 p₂).tail,
            y ∉ Set.range projTerm := by
          intro y hy ⟨r, hr⟩; subst hr
          rcases mem_segPath_tail hy with h | h
          · exact projTerm_ne_six r h
          · exact projTerm_ne_three r h
        rw [hPeq, leftTrace_append, leftTrace_append, leftTrace_append, leftTrace_append,
          leftTrace_append, leftTrace_append, leftTrace_map_amalgInl, leftTrace_map_amalgInl,
          leftTrace_map_amalgInr_tail_to_term hf₁ projTerm_injective hseg1.1.2.1 hseg1.1.2.2.1
            hseg1.1.1 (fun y hy ⟨r, hr⟩ ↦ by
              rcases mem_segPath hy with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hr (projTerm_ne_four r)
              · exact Or.inr rfl),
          leftTrace_map_amalgInr_tail_to_term hf₁ hf₂ hQm₁.2.1 hQm₁.2.2.1 hQm₁.1
            (fun y hy ⟨r, hr⟩ ↦ by
              subst hr
              rcases hfin3 r with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd (hdisj_m (f₂ r) hy (isDipath_start_mem hQm₂)) id),
          ← List.map_tail, ← List.map_tail, ← List.map_tail, ← List.map_tail,
          leftTrace_map_amalgInl, leftTrace_map_amalgInl,
          leftTrace_map_amalgInr_of_no_term hf₁ projTerm_injective hno_seg2,
          leftTrace_map_amalgInr_of_no_term hf₁ hf₂ hno_Qm2]
    | type1 _ _ => simp at hNspec
    | type2 _ _ _ _ _ => simp at hNspec
    | type3 _ _ _ _ _ _ _ _ _ => simp at hNspec

private lemma mem_map_amalgInr_tail_iff_eq_end {W : Type*} {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → W}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) {B : List W} {a b : Fin 3}
    (hab : a ≠ b) (hhead : B.head? = some (f₂ a)) (hlast : B.getLast? = some (f₂ b))
    (hnd : B.Nodup) (hno : ∀ y ∈ B, y ∈ Set.range f₂ → y = f₂ a ∨ y = f₂ b) (x : V₁) :
    amalgInl f₁ f₂ x ∈ (B.map (amalgInr f₁ f₂)).tail ↔ x = f₁ b := by
  have hinjL := SimpleGraph.amalgInl_injective hf₁ hf₂
  rcases B with _ | ⟨u, us⟩
  · simp at hhead
  have hua : u = f₂ a := Option.some.inj hhead; subst hua
  simp only [List.map_cons, List.tail_cons]
  have hnd' := List.nodup_cons.mp hnd
  constructor
  · intro hm
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hm
    obtain ⟨r, hr1, hr2⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp hxy.symm
    rcases hno y (List.mem_cons_of_mem _ hy) ⟨r, hr2⟩ with rfl | rfl
    · exact absurd hy hnd'.1
    · rw [← hr1, hf₂ hr2]
  · rintro rfl
    have hus_ne : us ≠ [] := by
      intro h; subst h
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact hab (hf₂ hlast)
    have hmem : f₂ b ∈ us := List.mem_of_getLast? (by
      cases us with
      | nil => exact absurd rfl hus_ne
      | cons _ _ => simpa using hlast)
    rw [SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ b]
    exact List.mem_map_of_mem hmem

private lemma prefixTo_map_amalgInr_tail_end {W : Type*} {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → W}
    [DecidableEq (Quotient (amalgSetoid f₁ f₂))]
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) {B : List W} {a b : Fin 3}
    (hab : a ≠ b) (hhead : B.head? = some (f₂ a)) (hlast : B.getLast? = some (f₂ b))
    (hnd : B.Nodup) :
    prefixTo ((B.map (amalgInr f₁ f₂)).tail) (amalgInl f₁ f₂ (f₁ b)) =
      (B.map (amalgInr f₁ f₂)).tail := by
  rcases B with _ | ⟨u, us⟩
  · simp at hhead
  have hua : u = f₂ a := Option.some.inj hhead; subst hua
  simp only [List.map_cons, List.tail_cons]
  have hus_ne : us ≠ [] := by
    intro h; subst h
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact hab (hf₂ hlast)
  have hlast_us : us.getLast? = some (f₂ b) := by
    cases us with
    | nil => exact absurd rfl hus_ne
    | cons _ _ => simpa using hlast
  refine prefixTo_self_end ((List.nodup_cons.mp hnd).2.map (SimpleGraph.amalgInr_injective hf₁ hf₂))
    ?_
  rw [List.getLast?_map, hlast_us, SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ b]
  rfl

private lemma notMem_map_amalgInr_tail_of_no_term {W : Type*} {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → W}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) {B : List W}
    (hno : ∀ y ∈ B.tail, y ∉ Set.range f₂) (x : V₁) :
    amalgInl f₁ f₂ x ∉ (B.map (amalgInr f₁ f₂)).tail := by
  rw [← List.map_tail]
  intro hm
  obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hm
  obtain ⟨r, _, hr2⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp hxy.symm
  exact hno y hy ⟨r, hr2⟩

/-- Backward replacement preserving the exact `V₁`-trace and prefix parities: if `N` is realized in
`G_m`, then any `amalgInl s → amalgInr projTarget` dipath in `dirAmalg G₁ N.digraph` lifts to a
dipath in `dirAmalg G₁ G_m` with the exact same total parity, `V₁`-trace, and prefix parities to
every `V₁`-vertex on the path! -/
theorem lift_from_projNet_trace {G₁ : Digraph V₁} {G_m : Digraph V₂}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) {s : V₁} {t : V₂}
    {N : ProjectionNetwork} (hN : RealizesProjectionNetwork G_m f₂ t N)
    {P' : List (Quotient (amalgSetoid f₁ projTerm))}
    (hP' : (dirAmalg G₁ N.digraph f₁ projTerm).IsDipath
      (amalgInl f₁ projTerm s) (amalgInr f₁ projTerm projTarget) P') :
    ∃ P : List (Quotient (amalgSetoid f₁ f₂)),
      (dirAmalg G₁ G_m f₁ f₂).IsDipath (amalgInl f₁ f₂ s) (amalgInr f₁ f₂ t) P ∧
      pathParity P = pathParity P' ∧
      leftTrace hf₁ hf₂ P = leftTrace hf₁ projTerm_injective P' ∧
      ∀ [DecidableEq (Quotient (amalgSetoid f₁ f₂))]
        [DecidableEq (Quotient (amalgSetoid f₁ projTerm))] (x : V₁),
        amalgInl f₁ projTerm x ∈ P' →
        pathParity (prefixTo P (amalgInl f₁ f₂ x)) =
          pathParity (prefixTo P' (amalgInl f₁ projTerm x)) := by
  have hinjL := SimpleGraph.amalgInl_injective hf₁ hf₂
  have hinjR := SimpleGraph.amalgInr_injective hf₁ hf₂
  -- Helper: given any subset of segments realized by `N.digraph` inside `P'`, lift `P'` directly
  -- using `amalg_path_to_target_decomp` on `G₁ + N.digraph` and `projNet_segment_cases`!
  have hdec := amalg_path_to_target_decomp hf₁ projTerm_injective projTarget_notMem_range hP'
  -- Helper: extract a single segment `v_a → t` avoiding `v_r` (`r ≠ a`) of parity `q` from `hN`.
  have hlift_type1 : ∀ (a : Fin 3) (Qm : List (Fin 7)),
      N.digraph.IsDipath (projTerm a) projTarget Qm →
      (∀ r : Fin 3, r ≠ a → projTerm r ∉ Qm) →
      ∃ W : List V₂, G_m.IsDipath (f₂ a) t W ∧ (∀ r : Fin 3, r ≠ a → f₂ r ∉ W) ∧
        pathParity W = pathParity Qm := by
    intro a Qm hQm hQm_av
    have hcases := projNet_segment_cases N hQm (projTerm_ne_three a)
      (Nat.lt_succ_of_lt a.isLt) (by decide) (fun z hz hz3 ↦ by
        let r : Fin 3 := ⟨z.val, hz3⟩
        have hrz : projTerm r = z := Fin.ext rfl
        by_cases hra : r = a
        · exact Or.inl (by rw [← hrz, hra])
        · exact absurd (hrz ▸ hz) (hQm_av r hra))
    cases N with
    | type1 i p₁ =>
      obtain ⟨ha, _, hp⟩ := hcases
      have hai : a = i := projTerm_injective ha; subst hai
      obtain ⟨W, hW, hav, hWp⟩ := hN
      exact ⟨W, hW, hav, hWp.trans hp.symm⟩
    | type2 i j hij p₁ p₂ =>
      rcases hcases with ⟨_, hbad, _⟩ | ⟨ha, _, hp⟩
      · exact absurd hbad (projTerm_ne_three j).symm
      · have haj : a = j := projTerm_injective ha; subst haj
        obtain ⟨W₁, W₂, hW₁, hW₂, h12, hav, _, hp2⟩ := hN
        refine ⟨W₂, hW₂, fun r hr hm ↦ ?_, hp2.trans hp.symm⟩
        by_cases hri : r = i
        · subst hri; exact hij (hf₂ (h12 (f₂ r) (isDipath_start_mem hW₁) hm))
        · exact (hav r hri hr).2 hm
    | type3 i j k hij hjk hik p₁ p₂ p₃ =>
      rcases hcases with ⟨_, hbad, _⟩ | ⟨_, hbad, _⟩ | ⟨ha, _, hp⟩
      · exact absurd hbad (projTerm_ne_three j).symm
      · exact absurd hbad (projTerm_ne_three k).symm
      · have hak : a = k := projTerm_injective ha; subst a
        obtain ⟨W₁, W₂, W₃, hW₁, hW₂, hW₃, _, h23, h13, _, _, hp3⟩ := hN
        refine ⟨W₃, hW₃, fun r hr hm ↦ ?_, hp3.trans hp.symm⟩
        rcases fin3_exhaustive hij hjk hik r with rfl | rfl | rfl
        · exact h13 (f₂ r) (isDipath_start_mem hW₁) hm
        · exact hjk (hf₂ (h23 (f₂ r) (isDipath_start_mem hW₂) hm))
        · exact hr rfl
    | type4 i j k hij hjk hik p₁ p₂ =>
      rcases hcases with ⟨_, hbad, _⟩ | ⟨ha, _, hp⟩
      · exact absurd hbad (projTerm_ne_three j).symm
      · have hak : a = k := projTerm_injective ha; subst a
        obtain ⟨W₁, W₂, hW₁, hW₂, h12, _, hp2⟩ := hN
        refine ⟨W₂, hW₂, fun r hr hm ↦ ?_, hp2.trans hp.symm⟩
        rcases fin3_exhaustive hij hjk hik r with rfl | rfl | rfl
        · exact h12 (f₂ r) (isDipath_start_mem hW₁) hm
        · exact h12 (f₂ r) (isDipath_end_mem hW₁) hm
        · exact hr rfl
  -- Now handle all 4 decomposition cases of `P'`!
  cases hdec with
  | type1 i Qa Qm hQa hQm hQm_av hP'eq hP'par =>
    obtain ⟨W, hW, hW_av, hWp⟩ := hlift_type1 i Qm hQm hQm_av
    have hQa' := isDipath_amalgInl (G₂ := G_m) hf₁ hf₂ hQa
    have hW' := isDipath_amalgInr (G₁ := G₁) hf₁ hf₂ hW
    rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i] at hW'
    have hdisj : ∀ z, z ∈ Qa.map (amalgInl f₁ f₂) → z ∈ W.map (amalgInr f₁ f₂) →
        z = amalgInl f₁ f₂ (f₁ i) := by
      intro z h1 h2
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h2
      obtain ⟨r, hr1, hr2⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp hxy.symm
      by_cases hri : r = i
      · rw [← hr1, hri]
      · exact absurd (hr2 ▸ hy) (hW_av r hri)
    obtain ⟨hcat, hpar⟩ := isDipath_append_of_inter_eq hQa' hW' hdisj
    have hno_W : ∀ y ∈ W.tail, y ∉ Set.range f₂ := by
      intro y hy ⟨r, hr⟩; subst hr
      by_cases hri : r = i
      · subst hri
        rcases W with _ | ⟨a, as⟩
        · simp at hy
        have ha : a = f₂ r := Option.some.inj hW.2.1; subst ha
        exact (List.nodup_cons.mp hW.1).1 hy
      · exact hW_av r hri (List.mem_of_mem_tail hy)
    have hno_Qm : ∀ y ∈ Qm.tail, y ∉ Set.range projTerm := by
      intro y hy ⟨r, hr⟩; subst hr
      by_cases hri : r = i
      · subst hri
        rcases Qm with _ | ⟨a, as⟩
        · simp at hy
        have ha : a = projTerm r := Option.some.inj hQm.2.1; subst ha
        exact (List.nodup_cons.mp hQm.1).1 hy
      · exact hQm_av r hri (List.mem_of_mem_tail hy)
    refine ⟨_, hcat, ?_, ?_, ?_⟩
    · rw [hpar, pathParity_map, pathParity_map, hWp, hP'par]
    · rw [hP'eq, leftTrace_append, leftTrace_append, leftTrace_map_amalgInl,
        leftTrace_map_amalgInl, ← List.map_tail, ← List.map_tail,
        leftTrace_map_amalgInr_of_no_term hf₁ hf₂ hno_W,
        leftTrace_map_amalgInr_of_no_term hf₁ projTerm_injective hno_Qm]
    · intro _ _ x hxP'
      classical
      rw [hP'eq] at hxP' ⊢
      have hxQa : x ∈ Qa := by
        rcases List.mem_append.mp hxP' with h1 | h2
        · obtain ⟨y, hy, hyx⟩ := List.mem_map.mp h1
          exact SimpleGraph.amalgInl_injective hf₁ projTerm_injective hyx ▸ hy
        · exact absurd h2 (notMem_map_amalgInr_tail_of_no_term hf₁ projTerm_injective hno_Qm x)
      rw [prefixTo_append_of_mem (List.mem_map_of_mem hxQa),
        prefixTo_append_of_mem (List.mem_map_of_mem hxQa),
        prefixTo_map hinjL, prefixTo_map (SimpleGraph.amalgInl_injective hf₁ projTerm_injective),
        pathParity_map, pathParity_map]
  | type2 i j hij Qa Qm₁ Qm₂ hQa hj_nQa hQm₁ hQm₂ hdisj12 hav hP'eq hP'par =>
    -- Use `hdisj12` to note `projTerm i ∉ Qm₂` so `hlift_type2` can use a clean helper directly.
    have hi_nQm2 : projTerm i ∉ Qm₂ := fun hm ↦
      hij (projTerm_injective (hdisj12 (projTerm i) (isDipath_start_mem hQm₁) hm))
    have hc1 := projNet_segment_cases N hQm₁ (projTerm_injective.ne hij)
      (Nat.lt_succ_of_lt i.isLt) (Nat.lt_succ_of_lt j.isLt) (fun z hz hz3 ↦ by
        let r : Fin 3 := ⟨z.val, hz3⟩
        have hrz : projTerm r = z := Fin.ext rfl
        by_cases h1 : r = i
        · exact Or.inl (by rw [← hrz, h1])
        · by_cases h2 : r = j
          · exact Or.inr (by rw [← hrz, h2])
          · exact absurd (hrz ▸ hz) (hav r h1 h2).1)
    have hc2 := projNet_segment_cases N hQm₂ (projTerm_ne_three j)
      (Nat.lt_succ_of_lt j.isLt) (by decide) (fun z hz hz3 ↦ by
        let r : Fin 3 := ⟨z.val, hz3⟩
        have hrz : projTerm r = z := Fin.ext rfl
        by_cases h2 : r = j
        · exact Or.inl (by rw [← hrz, h2])
        · by_cases h1 : r = i
          · exact absurd (by rw [← h1, hrz]; exact hz) hi_nQm2
          · exact absurd (hrz ▸ hz) (hav r h1 h2).2)
    have hexW : ∃ W₁ W₂ : List V₂, G_m.IsDipath (f₂ i) (f₂ j) W₁ ∧ G_m.IsDipath (f₂ j) t W₂ ∧
        (∀ x, x ∈ W₁ → x ∈ W₂ → x = f₂ j) ∧
        (∀ r : Fin 3, r ≠ i → r ≠ j → f₂ r ∉ W₁ ∧ f₂ r ∉ W₂) ∧
        pathParity W₁ = pathParity Qm₁ ∧ pathParity W₂ = pathParity Qm₂ := by
      cases N with
      | type1 a _ => exact absurd hc1.2.1 (projTerm_ne_three j)
      | type2 a b hab p₁ p₂ =>
        rcases hc1 with ⟨hi, hj, hp1⟩ | ⟨_, hbad, _⟩
        · have hia : i = a := projTerm_injective hi; subst hia
          have hjb : j = b := projTerm_injective hj; subst hjb
          rcases hc2 with ⟨_, hbad, _⟩ | ⟨_, _, hp2⟩
          · exact absurd hbad (projTerm_ne_three j).symm
          · obtain ⟨W₁, W₂, h1, h2, h12, havW, hp1', hp2'⟩ := hN
            exact ⟨W₁, W₂, h1, h2, h12, havW, hp1'.trans hp1.symm, hp2'.trans hp2.symm⟩
        · exact absurd hbad (projTerm_ne_three j)
      | type3 a b c hab hbc hac p₁ p₂ p₃ =>
        rcases hc2 with ⟨_, hbad, _⟩ | ⟨_, hbad, _⟩ | ⟨hj, _, hp2⟩
        · exact absurd hbad (projTerm_ne_three b).symm
        · exact absurd hbad (projTerm_ne_three c).symm
        · have hjc : j = c := projTerm_injective hj; subst j
          rcases hc1 with ⟨_, hbad, _⟩ | ⟨hi, _, hp1⟩ | ⟨_, hbad, _⟩
          · exact absurd (projTerm_injective hbad) hbc.symm
          · have hib : i = b := projTerm_injective hi; subst i
            obtain ⟨W₁, W₂, W₃, h1, h2, h3, h12, h23, h13, _, hp2', hp3'⟩ := hN
            refine ⟨W₂, W₃, h2, h3, h23, fun r hr1 hr2 ↦ ?_, hp2'.trans hp1.symm,
              hp3'.trans hp2.symm⟩
            rcases fin3_exhaustive hab hbc hac r with rfl | rfl | rfl
            · exact ⟨fun hm ↦ hab (hf₂ (h12 (f₂ r) (isDipath_start_mem h1) hm)),
                fun hm ↦ h13 (f₂ r) (isDipath_start_mem h1) hm⟩
            · exact absurd rfl hr1
            · exact absurd rfl hr2
          · exact absurd hbad (projTerm_ne_three c)
      | type4 a b c hab hbc hac p₁ p₂ =>
        rcases hc2 with ⟨_, hbad, _⟩ | ⟨hj, _, _⟩
        · exact absurd hbad (projTerm_ne_three b).symm
        · have hjc : j = c := projTerm_injective hj; subst j
          rcases hc1 with ⟨_, hbad, _⟩ | ⟨_, hbad, _⟩
          · exact absurd (projTerm_injective hbad) hbc.symm
          · exact absurd hbad (projTerm_ne_three c)
    obtain ⟨W₁, W₂, hW₁, hW₂, hW12, hWav, hWp1, hWp2⟩ := hexW
    have hQa' := isDipath_amalgInl (G₂ := G_m) hf₁ hf₂ hQa
    have hW₁' := isDipath_amalgInr (G₁ := G₁) hf₁ hf₂ hW₁
    have hW₂' := isDipath_amalgInr (G₁ := G₁) hf₁ hf₂ hW₂
    rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i,
      ← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ j] at hW₁'
    rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ j] at hW₂'
    have hdisj_a1 : ∀ z, z ∈ Qa.map (amalgInl f₁ f₂) → z ∈ W₁.map (amalgInr f₁ f₂) →
        z = amalgInl f₁ f₂ (f₁ i) := by
      intro z h1 h2
      obtain ⟨x, hxQa, rfl⟩ := List.mem_map.mp h1
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h2
      obtain ⟨r, hr1, hr2⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp hxy.symm
      by_cases hri : r = i
      · rw [← hr1, hri]
      · by_cases hrj : r = j
        · rw [hrj] at hr1; exact absurd (hr1 ▸ hxQa) hj_nQa
        · exact absurd (hr2 ▸ hy) (hWav r hri hrj).1
    obtain ⟨hc1', hp1'⟩ := isDipath_append_of_inter_eq hQa' hW₁' hdisj_a1
    have hdisj_12 : ∀ z, z ∈ Qa.map (amalgInl f₁ f₂) ++ (W₁.map (amalgInr f₁ f₂)).tail →
        z ∈ W₂.map (amalgInr f₁ f₂) → z = amalgInl f₁ f₂ (f₁ j) := by
      intro z h1 h2
      obtain ⟨y, hy, hzy⟩ := List.mem_map.mp h2
      rcases List.mem_append.mp h1 with ha | hb
      · obtain ⟨x, hxQa, hzx⟩ := List.mem_map.mp ha
        obtain ⟨r, hr1, hr2⟩ :=
          (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp (hzx.trans hzy.symm)
        by_cases hrj : r = j
        · rw [hrj] at hr1; exact absurd (hr1 ▸ hxQa) hj_nQa
        · by_cases hri : r = i
          · subst hri; exact absurd (hf₂ (hW12 (f₂ r) (isDipath_start_mem hW₁) (hr2 ▸ hy))) hij
          · exact absurd (hr2 ▸ hy) (hWav r hri hrj).2
      · obtain ⟨y', hy', hzy'⟩ := List.mem_map.mp (List.mem_of_mem_tail hb)
        have hyy' : y' = y := hinjR (hzy'.trans hzy.symm); subst hyy'
        have hyj : y' = f₂ j := hW12 y' hy' hy
        rw [← hzy, hyj, SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ j]
    obtain ⟨hc2', hp2'⟩ := isDipath_append_of_inter_eq hc1' hW₂' hdisj_12
    have hno_W2 : ∀ y ∈ W₂.tail, y ∉ Set.range f₂ := by
      intro y hy ⟨r, hr⟩; subst hr
      by_cases hrj : r = j
      · subst hrj
        rcases W₂ with _ | ⟨a, as⟩
        · simp at hy
        have ha : a = f₂ r := Option.some.inj hW₂.2.1; subst ha
        exact (List.nodup_cons.mp hW₂.1).1 hy
      · by_cases hri : r = i
        · subst hri
          exact hij (hf₂ (hW12 (f₂ r) (isDipath_start_mem hW₁) (List.mem_of_mem_tail hy)))
        · exact (hWav r hri hrj).2 (List.mem_of_mem_tail hy)
    have hno_Qm2 : ∀ y ∈ Qm₂.tail, y ∉ Set.range projTerm := by
      intro y hy ⟨r, hr⟩; subst hr
      by_cases hrj : r = j
      · subst hrj
        rcases Qm₂ with _ | ⟨a, as⟩
        · simp at hy
        have ha : a = projTerm r := Option.some.inj hQm₂.2.1; subst ha
        exact (List.nodup_cons.mp hQm₂.1).1 hy
      · by_cases hri : r = i
        · subst hri; exact hi_nQm2 (List.mem_of_mem_tail hy)
        · exact (hav r hri hrj).2 (List.mem_of_mem_tail hy)
    have hnoW1 : ∀ y ∈ W₁, y ∈ Set.range f₂ → y = f₂ i ∨ y = f₂ j := by
      rintro y hy ⟨r, rfl⟩
      by_cases h1 : r = i
      · exact Or.inl (by rw [h1])
      · by_cases h2 : r = j
        · exact Or.inr (by rw [h2])
        · exact absurd hy (hWav r h1 h2).1
    have hnoQm1 : ∀ y ∈ Qm₁, y ∈ Set.range projTerm → y = projTerm i ∨ y = projTerm j := by
      rintro y hy ⟨r, rfl⟩
      by_cases h1 : r = i
      · exact Or.inl (by rw [h1])
      · by_cases h2 : r = j
        · exact Or.inr (by rw [h2])
        · exact absurd hy (hav r h1 h2).1
    refine ⟨_, hc2', ?_, ?_, ?_⟩
    · rw [hp2', hp1', pathParity_map, pathParity_map, pathParity_map, hWp1, hWp2, ← hP'par]
      ring
    · rw [hP'eq, leftTrace_append, leftTrace_append, leftTrace_append, leftTrace_append,
        leftTrace_map_amalgInl, leftTrace_map_amalgInl,
        leftTrace_map_amalgInr_tail_to_term hf₁ hf₂ hW₁.2.1 hW₁.2.2.1 hW₁.1 hnoW1,
        leftTrace_map_amalgInr_tail_to_term hf₁ projTerm_injective hQm₁.2.1 hQm₁.2.2.1 hQm₁.1
          hnoQm1,
        ← List.map_tail, ← List.map_tail,
        leftTrace_map_amalgInr_of_no_term hf₁ hf₂ hno_W2,
        leftTrace_map_amalgInr_of_no_term hf₁ projTerm_injective hno_Qm2]
    · intro _ _ x hxP'
      classical
      have hinjL' := SimpleGraph.amalgInl_injective hf₁ projTerm_injective
      rw [hP'eq] at hxP' ⊢
      by_cases hxQa : x ∈ Qa
      · have h1 : amalgInl f₁ f₂ x ∈ Qa.map (amalgInl f₁ f₂) := List.mem_map_of_mem hxQa
        have h2 : amalgInl f₁ projTerm x ∈ Qa.map (amalgInl f₁ projTerm) := List.mem_map_of_mem hxQa
        rw [prefixTo_append_of_mem (List.mem_append_left _ h1), prefixTo_append_of_mem h1,
          prefixTo_append_of_mem (List.mem_append_left _ h2), prefixTo_append_of_mem h2,
          prefixTo_map hinjL, prefixTo_map hinjL', pathParity_map, pathParity_map]
      · have hnot1 : amalgInl f₁ f₂ x ∉ Qa.map (amalgInl f₁ f₂) := fun hm ↦ by
          obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm; exact hxQa (hinjL hyx ▸ hy)
        have hnot2 : amalgInl f₁ projTerm x ∉ Qa.map (amalgInl f₁ projTerm) := fun hm ↦ by
          obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm; exact hxQa (hinjL' hyx ▸ hy)
        have hx_in1 : amalgInl f₁ projTerm x ∈ (Qm₁.map (amalgInr f₁ projTerm)).tail := by
          rcases List.mem_append.mp hxP' with h12 | h3
          · exact (List.mem_append.mp h12).resolve_left hnot2
          · exact absurd h3 (notMem_map_amalgInr_tail_of_no_term hf₁ projTerm_injective hno_Qm2 x)
        have hxj : x = f₁ j :=
          (mem_map_amalgInr_tail_iff_eq_end hf₁ projTerm_injective hij hQm₁.2.1 hQm₁.2.2.1 hQm₁.1
            hnoQm1 x).mp hx_in1
        subst hxj
        have hm1 : amalgInl f₁ f₂ (f₁ j) ∈ (W₁.map (amalgInr f₁ f₂)).tail :=
          (mem_map_amalgInr_tail_iff_eq_end hf₁ hf₂ hij hW₁.2.1 hW₁.2.2.1 hW₁.1 hnoW1 _).mpr rfl
        rw [prefixTo_append_of_mem (List.mem_append_right _ hm1),
          prefixTo_append_of_notMem hnot1,
          prefixTo_map_amalgInr_tail_end hf₁ hf₂ hij hW₁.2.1 hW₁.2.2.1 hW₁.1,
          prefixTo_append_of_mem (List.mem_append_right _ hx_in1),
          prefixTo_append_of_notMem hnot2,
          prefixTo_map_amalgInr_tail_end hf₁ projTerm_injective hij hQm₁.2.1 hQm₁.2.2.1 hQm₁.1,
          pathParity_append_of_ne_nil (by simp [isDipath_ne_nil hQa]),
          pathParity_append_of_ne_nil (by simp [isDipath_ne_nil hQa]),
          pathParity_map, pathParity_map, length_tail_cast_eq_pathParity,
          length_tail_cast_eq_pathParity, pathParity_map, pathParity_map, hWp1]
  | type3 i j k hij hjk hik Qa Qm₁ Qm₂ Qm₃ hQa hj_nQa hk_nQa h3dpp hP'eq hP'par =>
    obtain ⟨hQm₁, hQm₂, hQm₃, hd12, hd23, hd13, _⟩ := h3dpp
    have hfin3 : ∀ r : Fin 3, r = i ∨ r = j ∨ r = k := fin3_exhaustive hij hjk hik
    have hc1 := projNet_segment_cases N hQm₁ (projTerm_injective.ne hij)
      (Nat.lt_succ_of_lt i.isLt) (Nat.lt_succ_of_lt j.isLt) (fun z hz hz3 ↦ by
        let r : Fin 3 := ⟨z.val, hz3⟩
        have hrz : projTerm r = z := Fin.ext rfl
        rcases hfin3 r with rfl | rfl | rfl
        · exact Or.inl hrz.symm
        · exact Or.inr hrz.symm
        · exact absurd (hd13 (projTerm r) (hrz ▸ hz) (isDipath_start_mem hQm₃)) id)
    have hc2 := projNet_segment_cases N hQm₂ (projTerm_injective.ne hjk)
      (Nat.lt_succ_of_lt j.isLt) (Nat.lt_succ_of_lt k.isLt) (fun z hz hz3 ↦ by
        let r : Fin 3 := ⟨z.val, hz3⟩
        have hrz : projTerm r = z := Fin.ext rfl
        rcases hfin3 r with rfl | rfl | rfl
        · exact absurd (projTerm_injective (hd12 (projTerm r) (isDipath_start_mem hQm₁) (hrz ▸ hz)))
            hij
        · exact Or.inl hrz.symm
        · exact Or.inr hrz.symm)
    have hc3 := projNet_segment_cases N hQm₃ (projTerm_ne_three k)
      (Nat.lt_succ_of_lt k.isLt) (by decide) (fun z hz hz3 ↦ by
        let r : Fin 3 := ⟨z.val, hz3⟩
        have hrz : projTerm r = z := Fin.ext rfl
        rcases hfin3 r with rfl | rfl | rfl
        · exact absurd (hd13 (projTerm r) (isDipath_start_mem hQm₁) (hrz ▸ hz)) id
        · exact absurd (projTerm_injective (hd23 (projTerm r) (isDipath_start_mem hQm₂) (hrz ▸ hz)))
            hjk
        · exact Or.inl hrz.symm)
    cases N with
    | type1 _ _ => exact absurd hc1.2.1 (projTerm_ne_three j)
    | type2 a b _ _ _ =>
      rcases hc1 with ⟨hia, hjb, _⟩ | ⟨_, hbad, _⟩
      · have hia' : i = a := projTerm_injective hia; subst a
        have hjb' : j = b := projTerm_injective hjb; subst b
        rcases hc2 with ⟨hbad, _, _⟩ | ⟨_, hbad, _⟩
        · exact absurd (projTerm_injective hbad) hij.symm
        · exact absurd hbad (projTerm_ne_three k)
      · exact absurd hbad (projTerm_ne_three j)
    | type4 _ b c _ hbc _ _ _ =>
      rcases hc2 with ⟨_, hbad, _⟩ | ⟨_, hbad, _⟩
      · rcases hc3 with ⟨_, hbad', _⟩ | ⟨hkc, _, _⟩
        · exact absurd hbad' (projTerm_ne_three b).symm
        · exact absurd ((projTerm_injective hbad).symm.trans (projTerm_injective hkc)) hbc
      · exact absurd hbad (projTerm_ne_three k)
    | type3 a b c hab hbc hac p₁ p₂ p₃ =>
      rcases hc3 with ⟨_, hbad, _⟩ | ⟨_, hbad, _⟩ | ⟨hkc, _, hp3⟩
      · exact absurd hbad (projTerm_ne_three b).symm
      · exact absurd hbad (projTerm_ne_three c).symm
      · have hkc' : k = c := projTerm_injective hkc; subst c
        rcases hc2 with ⟨_, hbad, _⟩ | ⟨hjb, _, hp2⟩ | ⟨_, hbad, _⟩
        · exact absurd (projTerm_injective hbad) hbc.symm
        · have hjb' : j = b := projTerm_injective hjb; subst b
          rcases hc1 with ⟨hia, _, hp1⟩ | ⟨_, hbad, _⟩ | ⟨_, hbad, _⟩
          · have hia' : i = a := projTerm_injective hia; subst a
            obtain ⟨W₁, W₂, W₃, hW₁, hW₂, hW₃, hW12, hW23, hW13, hWp1, hWp2, hWp3⟩ := hN
            have hQa' := isDipath_amalgInl (G₂ := G_m) hf₁ hf₂ hQa
            have hW₁' := isDipath_amalgInr (G₁ := G₁) hf₁ hf₂ hW₁
            have hW₂' := isDipath_amalgInr (G₁ := G₁) hf₁ hf₂ hW₂
            have hW₃' := isDipath_amalgInr (G₁ := G₁) hf₁ hf₂ hW₃
            rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i,
              ← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ j] at hW₁'
            rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ j,
              ← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ k] at hW₂'
            rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ k] at hW₃'
            have hdisj_a1 : ∀ z, z ∈ Qa.map (amalgInl f₁ f₂) → z ∈ W₁.map (amalgInr f₁ f₂) →
                z = amalgInl f₁ f₂ (f₁ i) := by
              intro z h1 h2
              obtain ⟨x, hxQa, rfl⟩ := List.mem_map.mp h1
              obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h2
              obtain ⟨r, hr1, hr2⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp hxy.symm
              rcases hfin3 r with rfl | rfl | rfl
              · rw [← hr1]
              · exact absurd (hr1 ▸ hxQa) hj_nQa
              · exact absurd (hr1 ▸ hxQa) hk_nQa
            obtain ⟨hc1', hp1'⟩ := isDipath_append_of_inter_eq hQa' hW₁' hdisj_a1
            have hdisj_12 : ∀ z, z ∈ Qa.map (amalgInl f₁ f₂) ++ (W₁.map (amalgInr f₁ f₂)).tail →
                z ∈ W₂.map (amalgInr f₁ f₂) → z = amalgInl f₁ f₂ (f₁ j) := by
              intro z h1 h2
              obtain ⟨y, hy, hzy⟩ := List.mem_map.mp h2
              rcases List.mem_append.mp h1 with ha | hb
              · obtain ⟨x, hxQa, hzx⟩ := List.mem_map.mp ha
                obtain ⟨r, hr1, hr2⟩ :=
                  (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp (hzx.trans hzy.symm)
                rcases hfin3 r with rfl | rfl | rfl
                · exact absurd (hf₂ (hW12 (f₂ r) (isDipath_start_mem hW₁) (hr2 ▸ hy))) hij
                · exact absurd (hr1 ▸ hxQa) hj_nQa
                · exact absurd (hr1 ▸ hxQa) hk_nQa
              · obtain ⟨y', hy', hzy'⟩ := List.mem_map.mp (List.mem_of_mem_tail hb)
                have hyy' : y' = y := hinjR (hzy'.trans hzy.symm); subst hyy'
                rw [← hzy, hW12 y' hy' hy, SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ j]
            obtain ⟨hc2', hp2'⟩ := isDipath_append_of_inter_eq hc1' hW₂' hdisj_12
            have hdisj_23 : ∀ z, z ∈ (Qa.map (amalgInl f₁ f₂) ++ (W₁.map (amalgInr f₁ f₂)).tail) ++
                  (W₂.map (amalgInr f₁ f₂)).tail →
                z ∈ W₃.map (amalgInr f₁ f₂) → z = amalgInl f₁ f₂ (f₁ k) := by
              intro z h1 h2
              obtain ⟨y, hy, hzy⟩ := List.mem_map.mp h2
              rcases List.mem_append.mp h1 with h1a | h2b
              · rcases List.mem_append.mp h1a with ha | hb
                · obtain ⟨x, hxQa, hzx⟩ := List.mem_map.mp ha
                  obtain ⟨r, hr1, hr2⟩ :=
                    (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp (hzx.trans hzy.symm)
                  rcases hfin3 r with rfl | rfl | rfl
                  · exact absurd (hW13 (f₂ r) (isDipath_start_mem hW₁) (hr2 ▸ hy)) id
                  · exact absurd (hr1 ▸ hxQa) hj_nQa
                  · exact absurd (hr1 ▸ hxQa) hk_nQa
                · obtain ⟨y', hy', hzy'⟩ := List.mem_map.mp (List.mem_of_mem_tail hb)
                  have hyy' : y' = y := hinjR (hzy'.trans hzy.symm); subst hyy'
                  exact absurd (hW13 y' hy' hy) id
              · obtain ⟨y', hy', hzy'⟩ := List.mem_map.mp (List.mem_of_mem_tail h2b)
                have hyy' : y' = y := hinjR (hzy'.trans hzy.symm); subst hyy'
                rw [← hzy, hW23 y' hy' hy, SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ k]
            obtain ⟨hc3', hp3'⟩ := isDipath_append_of_inter_eq hc2' hW₃' hdisj_23
            have hno_W3 : ∀ y ∈ W₃.tail, y ∉ Set.range f₂ := by
              intro y hy ⟨r, hr⟩; subst hr
              rcases hfin3 r with rfl | rfl | rfl
              · exact hW13 (f₂ r) (isDipath_start_mem hW₁) (List.mem_of_mem_tail hy)
              · exact hjk (hf₂ (hW23 (f₂ r) (isDipath_start_mem hW₂) (List.mem_of_mem_tail hy)))
              · rcases W₃ with _ | ⟨a, as⟩
                · simp at hy
                have ha : a = f₂ r := Option.some.inj hW₃.2.1; subst ha
                exact (List.nodup_cons.mp hW₃.1).1 hy
            have hno_Qm3 : ∀ y ∈ Qm₃.tail, y ∉ Set.range projTerm := by
              intro y hy ⟨r, hr⟩; subst hr
              rcases hfin3 r with rfl | rfl | rfl
              · exact hd13 (projTerm r) (isDipath_start_mem hQm₁) (List.mem_of_mem_tail hy)
              · exact hjk (projTerm_injective (hd23 (projTerm r) (isDipath_start_mem hQm₂)
                  (List.mem_of_mem_tail hy)))
              · rcases Qm₃ with _ | ⟨a, as⟩
                · simp at hy
                have ha : a = projTerm r := Option.some.inj hQm₃.2.1; subst ha
                exact (List.nodup_cons.mp hQm₃.1).1 hy
            have hnoW1 : ∀ y ∈ W₁, y ∈ Set.range f₂ → y = f₂ i ∨ y = f₂ j := by
              rintro y hy ⟨r, rfl⟩
              rcases hfin3 r with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd (hW13 (f₂ r) hy (isDipath_start_mem hW₃)) id
            have hnoQm1 : ∀ y ∈ Qm₁, y ∈ Set.range projTerm → y = projTerm i ∨ y = projTerm j := by
              rintro y hy ⟨r, rfl⟩
              rcases hfin3 r with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd (hd13 (projTerm r) hy (isDipath_start_mem hQm₃)) id
            have hnoW2 : ∀ y ∈ W₂, y ∈ Set.range f₂ → y = f₂ j ∨ y = f₂ k := by
              rintro y hy ⟨r, rfl⟩
              rcases hfin3 r with rfl | rfl | rfl
              · exact absurd (hf₂ (hW12 (f₂ r) (isDipath_start_mem hW₁) hy)) hij
              · exact Or.inl rfl
              · exact Or.inr rfl
            have hnoQm2 : ∀ y ∈ Qm₂, y ∈ Set.range projTerm → y = projTerm j ∨ y = projTerm k := by
              rintro y hy ⟨r, rfl⟩
              rcases hfin3 r with rfl | rfl | rfl
              · exact absurd (projTerm_injective (hd12 (projTerm r)
                  (isDipath_start_mem hQm₁) hy)) hij
              · exact Or.inl rfl
              · exact Or.inr rfl
            refine ⟨_, hc3', ?_, ?_, ?_⟩
            · rw [hp3', hp2', hp1', pathParity_map, pathParity_map, pathParity_map, pathParity_map,
                hWp1, hWp2, hWp3, ← hp1, ← hp2, ← hp3, ← hP'par]
              ring
            · rw [hP'eq, leftTrace_append, leftTrace_append, leftTrace_append, leftTrace_append,
                leftTrace_append, leftTrace_append, leftTrace_map_amalgInl, leftTrace_map_amalgInl,
                leftTrace_map_amalgInr_tail_to_term hf₁ hf₂ hW₁.2.1 hW₁.2.2.1 hW₁.1 hnoW1,
                leftTrace_map_amalgInr_tail_to_term hf₁ projTerm_injective hQm₁.2.1 hQm₁.2.2.1
                  hQm₁.1 hnoQm1,
                leftTrace_map_amalgInr_tail_to_term hf₁ hf₂ hW₂.2.1 hW₂.2.2.1 hW₂.1 hnoW2,
                leftTrace_map_amalgInr_tail_to_term hf₁ projTerm_injective hQm₂.2.1 hQm₂.2.2.1
                  hQm₂.1 hnoQm2,
                ← List.map_tail, ← List.map_tail,
                leftTrace_map_amalgInr_of_no_term hf₁ hf₂ hno_W3,
                leftTrace_map_amalgInr_of_no_term hf₁ projTerm_injective hno_Qm3]
            · intro _ _ x hxP'
              classical
              have hinjL' := SimpleGraph.amalgInl_injective hf₁ projTerm_injective
              rw [hP'eq] at hxP' ⊢
              by_cases hxQa : x ∈ Qa
              · have h1 : amalgInl f₁ f₂ x ∈ Qa.map (amalgInl f₁ f₂) := List.mem_map_of_mem hxQa
                have h2 : amalgInl f₁ projTerm x ∈ Qa.map (amalgInl f₁ projTerm) :=
                  List.mem_map_of_mem hxQa
                rw [prefixTo_append_of_mem (List.mem_append_left _ (List.mem_append_left _ h1)),
                  prefixTo_append_of_mem (List.mem_append_left _ h1), prefixTo_append_of_mem h1,
                  prefixTo_append_of_mem (List.mem_append_left _ (List.mem_append_left _ h2)),
                  prefixTo_append_of_mem (List.mem_append_left _ h2), prefixTo_append_of_mem h2,
                  prefixTo_map hinjL, prefixTo_map hinjL', pathParity_map, pathParity_map]
              · have hnot1 : amalgInl f₁ f₂ x ∉ Qa.map (amalgInl f₁ f₂) := fun hm ↦ by
                  obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm; exact hxQa (hinjL hyx ▸ hy)
                have hnot2 : amalgInl f₁ projTerm x ∉ Qa.map (amalgInl f₁ projTerm) := fun hm ↦ by
                  obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm; exact hxQa (hinjL' hyx ▸ hy)
                by_cases hxj : x = f₁ j
                · subst hxj
                  have hm1 : amalgInl f₁ f₂ (f₁ j) ∈ (W₁.map (amalgInr f₁ f₂)).tail :=
                    (mem_map_amalgInr_tail_iff_eq_end hf₁ hf₂ hij hW₁.2.1 hW₁.2.2.1 hW₁.1
                      hnoW1 _).mpr rfl
                  have hm2 : amalgInl f₁ projTerm (f₁ j) ∈ (Qm₁.map (amalgInr f₁ projTerm)).tail :=
                    (mem_map_amalgInr_tail_iff_eq_end hf₁ projTerm_injective hij hQm₁.2.1
                      hQm₁.2.2.1 hQm₁.1 hnoQm1 _).mpr rfl
                  rw [prefixTo_append_of_mem (List.mem_append_left _ (List.mem_append_right _ hm1)),
                    prefixTo_append_of_mem (List.mem_append_right _ hm1),
                    prefixTo_append_of_notMem hnot1,
                    prefixTo_map_amalgInr_tail_end hf₁ hf₂ hij hW₁.2.1 hW₁.2.2.1 hW₁.1,
                    prefixTo_append_of_mem (List.mem_append_left _ (List.mem_append_right _ hm2)),
                    prefixTo_append_of_mem (List.mem_append_right _ hm2),
                    prefixTo_append_of_notMem hnot2,
                    prefixTo_map_amalgInr_tail_end hf₁ projTerm_injective hij hQm₁.2.1 hQm₁.2.2.1
                      hQm₁.1,
                    pathParity_append_of_ne_nil (by simp [isDipath_ne_nil hQa]),
                    pathParity_append_of_ne_nil (by simp [isDipath_ne_nil hQa]),
                    pathParity_map, pathParity_map, length_tail_cast_eq_pathParity,
                    length_tail_cast_eq_pathParity, pathParity_map, pathParity_map, hWp1, ← hp1]
                · have hnotW1 : amalgInl f₁ f₂ x ∉ (W₁.map (amalgInr f₁ f₂)).tail := fun hm ↦
                    hxj ((mem_map_amalgInr_tail_iff_eq_end hf₁ hf₂ hij hW₁.2.1 hW₁.2.2.1 hW₁.1
                      hnoW1 x).mp hm)
                  have hnotQm1 : amalgInl f₁ projTerm x ∉ (Qm₁.map (amalgInr f₁ projTerm)).tail :=
                    fun hm ↦ hxj ((mem_map_amalgInr_tail_iff_eq_end hf₁ projTerm_injective hij
                      hQm₁.2.1 hQm₁.2.2.1 hQm₁.1 hnoQm1 x).mp hm)
                  have hx_in2 : amalgInl f₁ projTerm x ∈ (Qm₂.map (amalgInr f₁ projTerm)).tail := by
                    rcases List.mem_append.mp hxP' with h123 | h4
                    · rcases List.mem_append.mp h123 with h12 | h3
                      · exfalso
                        rcases List.mem_append.mp h12 with h1 | h2
                        · exact hnot2 h1
                        · exact hnotQm1 h2
                      · exact h3
                    · exact absurd h4 (notMem_map_amalgInr_tail_of_no_term hf₁ projTerm_injective
                        hno_Qm3 x)
                  have hxk : x = f₁ k :=
                    (mem_map_amalgInr_tail_iff_eq_end hf₁ projTerm_injective hjk hQm₂.2.1
                      hQm₂.2.2.1 hQm₂.1 hnoQm2 x).mp hx_in2
                  subst hxk
                  have hm1 : amalgInl f₁ f₂ (f₁ k) ∈ (W₂.map (amalgInr f₁ f₂)).tail :=
                    (mem_map_amalgInr_tail_iff_eq_end hf₁ hf₂ hjk hW₂.2.1 hW₂.2.2.1 hW₂.1
                      hnoW2 _).mpr rfl
                  have hnot12 : amalgInl f₁ f₂ (f₁ k) ∉ Qa.map (amalgInl f₁ f₂) ++
                      (W₁.map (amalgInr f₁ f₂)).tail := by
                    simp [hnot1, hnotW1]
                  have hnot12' : amalgInl f₁ projTerm (f₁ k) ∉ Qa.map (amalgInl f₁ projTerm) ++
                      (Qm₁.map (amalgInr f₁ projTerm)).tail := by
                    simp [hnot2, hnotQm1]
                  rw [prefixTo_append_of_mem (List.mem_append_right _ hm1),
                    prefixTo_append_of_notMem hnot12,
                    prefixTo_map_amalgInr_tail_end hf₁ hf₂ hjk hW₂.2.1 hW₂.2.2.1 hW₂.1,
                    prefixTo_append_of_mem (List.mem_append_right _ hx_in2),
                    prefixTo_append_of_notMem hnot12',
                    prefixTo_map_amalgInr_tail_end hf₁ projTerm_injective hjk hQm₂.2.1 hQm₂.2.2.1
                      hQm₂.1,
                    pathParity_append_of_ne_nil (by simp [isDipath_ne_nil hQa]),
                    pathParity_append_of_ne_nil (by simp [isDipath_ne_nil hQa]),
                    pathParity_append_of_ne_nil (by simp [isDipath_ne_nil hQa]),
                    pathParity_append_of_ne_nil (by simp [isDipath_ne_nil hQa]),
                    pathParity_map, pathParity_map, length_tail_cast_eq_pathParity,
                    length_tail_cast_eq_pathParity, length_tail_cast_eq_pathParity,
                    length_tail_cast_eq_pathParity, pathParity_map, pathParity_map,
                    pathParity_map, pathParity_map, hWp1, hWp2, ← hp1, ← hp2]
          · exact absurd (projTerm_injective hbad) hbc
          · exact absurd hbad (projTerm_ne_three j)
        · exact absurd hbad (projTerm_ne_three k)
  | type4 i j k hij hjk hik Qa Qb Qm₁ Qm₂ hQa hQb hdisj_ab hQm₁ hQm₂ hdisj_m hP'eq hP'par =>
    have hfin3 : ∀ r : Fin 3, r = i ∨ r = j ∨ r = k := fin3_exhaustive hij hjk hik
    have hc1 := projNet_segment_cases N hQm₁ (projTerm_injective.ne hij)
      (Nat.lt_succ_of_lt i.isLt) (Nat.lt_succ_of_lt j.isLt) (fun z hz hz3 ↦ by
        let r : Fin 3 := ⟨z.val, hz3⟩
        have hrz : projTerm r = z := Fin.ext rfl
        rcases hfin3 r with rfl | rfl | rfl
        · exact Or.inl hrz.symm
        · exact Or.inr hrz.symm
        · exact absurd (hdisj_m (projTerm r) (hrz ▸ hz) (isDipath_start_mem hQm₂)) id)
    have hc2 := projNet_segment_cases N hQm₂ (projTerm_ne_three k)
      (Nat.lt_succ_of_lt k.isLt) (by decide) (fun z hz hz3 ↦ by
        let r : Fin 3 := ⟨z.val, hz3⟩
        have hrz : projTerm r = z := Fin.ext rfl
        rcases hfin3 r with rfl | rfl | rfl
        · exact absurd (hdisj_m (projTerm r) (isDipath_start_mem hQm₁) (hrz ▸ hz)) id
        · exact absurd (hdisj_m (projTerm r) (isDipath_end_mem hQm₁) (hrz ▸ hz)) id
        · exact Or.inl hrz.symm)
    have hexW : ∃ W₁ W₂ : List V₂, G_m.IsDipath (f₂ i) (f₂ j) W₁ ∧ G_m.IsDipath (f₂ k) t W₂ ∧
        (∀ x, x ∈ W₁ → x ∈ W₂ → False) ∧
        pathParity W₁ = pathParity Qm₁ ∧ pathParity W₂ = pathParity Qm₂ := by
      cases N with
      | type1 _ _ => exact absurd hc1.2.1 (projTerm_ne_three j)
      | type2 a b hab _ _ =>
        rcases hc2 with ⟨_, hbad, _⟩ | ⟨hkb, _, _⟩
        · exact absurd hbad (projTerm_ne_three b).symm
        · have hkb' : k = b := projTerm_injective hkb; subst b
          rcases hc1 with ⟨_, hbad, _⟩ | ⟨_, hbad, _⟩
          · exact absurd (projTerm_injective hbad) hjk
          · exact absurd hbad (projTerm_ne_three j)
      | type3 a b c hab hbc hac p₁ p₂ p₃ =>
        rcases hc2 with ⟨_, hbad, _⟩ | ⟨_, hbad, _⟩ | ⟨hkc, _, hp2⟩
        · exact absurd hbad (projTerm_ne_three b).symm
        · exact absurd hbad (projTerm_ne_three c).symm
        · have hkc' : k = c := projTerm_injective hkc; subst c
          rcases hc1 with ⟨hia, hjb, hp1⟩ | ⟨_, hbad, _⟩ | ⟨_, hbad, _⟩
          · have hia' : i = a := projTerm_injective hia; subst a
            have hjb' : j = b := projTerm_injective hjb; subst b
            obtain ⟨W₁, _, W₃, h1, _, h3, _, _, h13, hp1', _, hp3'⟩ := hN
            exact ⟨W₁, W₃, h1, h3, h13, hp1'.trans hp1.symm, hp3'.trans hp2.symm⟩
          · exact absurd (projTerm_injective hbad) hjk
          · exact absurd hbad (projTerm_ne_three j)
      | type4 a b c hab hbc hac p₁ p₂ =>
        rcases hc2 with ⟨_, hbad, _⟩ | ⟨hkc, _, hp2⟩
        · exact absurd hbad (projTerm_ne_three b).symm
        · have hkc' : k = c := projTerm_injective hkc; subst c
          rcases hc1 with ⟨hia, hjb, hp1⟩ | ⟨_, hbad, _⟩
          · have hia' : i = a := projTerm_injective hia; subst a
            have hjb' : j = b := projTerm_injective hjb; subst b
            obtain ⟨W₁, W₂, h1, h2, h12, hp1', hp2'⟩ := hN
            exact ⟨W₁, W₂, h1, h2, h12, hp1'.trans hp1.symm, hp2'.trans hp2.symm⟩
          · exact absurd hbad (projTerm_ne_three j)
    obtain ⟨W₁, W₂, hW₁, hW₂, hW12, hWp1, hWp2⟩ := hexW
    have hQa' := isDipath_amalgInl (G₂ := G_m) hf₁ hf₂ hQa
    have hQb' := isDipath_amalgInl (G₂ := G_m) hf₁ hf₂ hQb
    have hW₁' := isDipath_amalgInr (G₁ := G₁) hf₁ hf₂ hW₁
    have hW₂' := isDipath_amalgInr (G₁ := G₁) hf₁ hf₂ hW₂
    rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i,
      ← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ j] at hW₁'
    rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ k] at hW₂'
    have hj_nQa : f₁ j ∉ Qa := fun hm ↦ hdisj_ab _ hm (isDipath_start_mem hQb)
    have hk_nQa : f₁ k ∉ Qa := fun hm ↦ hdisj_ab _ hm (isDipath_end_mem hQb)
    have hi_nQb : f₁ i ∉ Qb := fun hm ↦ hdisj_ab _ (isDipath_end_mem hQa) hm
    have hdisj_a1 : ∀ z, z ∈ Qa.map (amalgInl f₁ f₂) → z ∈ W₁.map (amalgInr f₁ f₂) →
        z = amalgInl f₁ f₂ (f₁ i) := by
      intro z h1 h2
      obtain ⟨x, hxQa, rfl⟩ := List.mem_map.mp h1
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h2
      obtain ⟨r, hr1, hr2⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp hxy.symm
      rcases hfin3 r with rfl | rfl | rfl
      · rw [← hr1]
      · exact absurd (hr1 ▸ hxQa) hj_nQa
      · exact absurd (hr1 ▸ hxQa) hk_nQa
    obtain ⟨hc1', hp1'⟩ := isDipath_append_of_inter_eq hQa' hW₁' hdisj_a1
    have hdisj_1b : ∀ z, z ∈ Qa.map (amalgInl f₁ f₂) ++ (W₁.map (amalgInr f₁ f₂)).tail →
        z ∈ Qb.map (amalgInl f₁ f₂) → z = amalgInl f₁ f₂ (f₁ j) := by
      intro z h1 h2
      obtain ⟨x, hxQb, rfl⟩ := List.mem_map.mp h2
      rcases List.mem_append.mp h1 with ha | hb
      · obtain ⟨x', hx'Qa, hxx'⟩ := List.mem_map.mp ha
        exact absurd (hinjL hxx' ▸ hxQb) (fun hm ↦ hdisj_ab _ hx'Qa hm)
      · obtain ⟨y, hy, hxy⟩ := List.mem_map.mp (List.mem_of_mem_tail hb)
        obtain ⟨r, hr1, hr2⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp hxy.symm
        rcases hfin3 r with rfl | rfl | rfl
        · exact absurd (hr1 ▸ hxQb) hi_nQb
        · rw [← hr1]
        · exact absurd (hW12 (f₂ r) (hr2 ▸ hy) (isDipath_start_mem hW₂)) id
    obtain ⟨hc2', hp2'⟩ := isDipath_append_of_inter_eq hc1' hQb' hdisj_1b
    have hdisj_b2 : ∀ z, z ∈ (Qa.map (amalgInl f₁ f₂) ++ (W₁.map (amalgInr f₁ f₂)).tail) ++
          (Qb.map (amalgInl f₁ f₂)).tail →
        z ∈ W₂.map (amalgInr f₁ f₂) → z = amalgInl f₁ f₂ (f₁ k) := by
      intro z h1 h2
      obtain ⟨y, hy, hzy⟩ := List.mem_map.mp h2
      rcases List.mem_append.mp h1 with h1a | h2b
      · rcases List.mem_append.mp h1a with ha | hb
        · obtain ⟨x, hxQa, hzx⟩ := List.mem_map.mp ha
          obtain ⟨r, hr1, hr2⟩ :=
            (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp (hzx.trans hzy.symm)
          rcases hfin3 r with rfl | rfl | rfl
          · exact absurd (hW12 (f₂ r) (isDipath_start_mem hW₁) (hr2 ▸ hy)) id
          · exact absurd (hr1 ▸ hxQa) hj_nQa
          · exact absurd (hr1 ▸ hxQa) hk_nQa
        · obtain ⟨y', hy', hzy'⟩ := List.mem_map.mp (List.mem_of_mem_tail hb)
          have hyy' : y' = y := hinjR (hzy'.trans hzy.symm); subst hyy'
          exact absurd (hW12 y' hy' hy) id
      · obtain ⟨x, hxQb, hzx⟩ := List.mem_map.mp (List.mem_of_mem_tail h2b)
        obtain ⟨r, hr1, hr2⟩ :=
          (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp (hzx.trans hzy.symm)
        rcases hfin3 r with rfl | rfl | rfl
        · exact absurd (hr1 ▸ hxQb) hi_nQb
        · exact absurd (hW12 (f₂ r) (isDipath_end_mem hW₁) (hr2 ▸ hy)) id
        · rw [← hzx, ← hr1]
    obtain ⟨hc3', hp3'⟩ := isDipath_append_of_inter_eq hc2' hW₂' hdisj_b2
    have hno_W2 : ∀ y ∈ W₂.tail, y ∉ Set.range f₂ := by
      intro y hy ⟨r, hr⟩; subst hr
      rcases hfin3 r with rfl | rfl | rfl
      · exact hW12 (f₂ r) (isDipath_start_mem hW₁) (List.mem_of_mem_tail hy)
      · exact hW12 (f₂ r) (isDipath_end_mem hW₁) (List.mem_of_mem_tail hy)
      · rcases W₂ with _ | ⟨a, as⟩
        · simp at hy
        have ha : a = f₂ r := Option.some.inj hW₂.2.1; subst ha
        exact (List.nodup_cons.mp hW₂.1).1 hy
    have hno_Qm2 : ∀ y ∈ Qm₂.tail, y ∉ Set.range projTerm := by
      intro y hy ⟨r, hr⟩; subst hr
      rcases hfin3 r with rfl | rfl | rfl
      · exact hdisj_m (projTerm r) (isDipath_start_mem hQm₁) (List.mem_of_mem_tail hy)
      · exact hdisj_m (projTerm r) (isDipath_end_mem hQm₁) (List.mem_of_mem_tail hy)
      · rcases Qm₂ with _ | ⟨a, as⟩
        · simp at hy
        have ha : a = projTerm r := Option.some.inj hQm₂.2.1; subst ha
        exact (List.nodup_cons.mp hQm₂.1).1 hy
    have hnoW1 : ∀ y ∈ W₁, y ∈ Set.range f₂ → y = f₂ i ∨ y = f₂ j := by
      rintro y hy ⟨r, rfl⟩
      rcases hfin3 r with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (hW12 (f₂ r) hy (isDipath_start_mem hW₂)) id
    have hnoQm1 : ∀ y ∈ Qm₁, y ∈ Set.range projTerm → y = projTerm i ∨ y = projTerm j := by
      rintro y hy ⟨r, rfl⟩
      rcases hfin3 r with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (hdisj_m (projTerm r) hy (isDipath_start_mem hQm₂)) id
    refine ⟨_, hc3', ?_, ?_, ?_⟩
    · rw [hp3', hp2', hp1', pathParity_map, pathParity_map, pathParity_map, pathParity_map,
        hWp1, hWp2, ← hP'par]
      ring
    · rw [hP'eq, leftTrace_append, leftTrace_append, leftTrace_append, leftTrace_append,
        leftTrace_append, leftTrace_append, leftTrace_map_amalgInl, leftTrace_map_amalgInl,
        leftTrace_map_amalgInr_tail_to_term hf₁ hf₂ hW₁.2.1 hW₁.2.2.1 hW₁.1 hnoW1,
        leftTrace_map_amalgInr_tail_to_term hf₁ projTerm_injective hQm₁.2.1 hQm₁.2.2.1 hQm₁.1
          hnoQm1,
        ← List.map_tail, ← List.map_tail, ← List.map_tail, ← List.map_tail,
        leftTrace_map_amalgInl, leftTrace_map_amalgInl,
        leftTrace_map_amalgInr_of_no_term hf₁ hf₂ hno_W2,
        leftTrace_map_amalgInr_of_no_term hf₁ projTerm_injective hno_Qm2]
    · intro _ _ x hxP'
      classical
      have hinjL' := SimpleGraph.amalgInl_injective hf₁ projTerm_injective
      rw [hP'eq] at hxP' ⊢
      by_cases hxQa : x ∈ Qa
      · have h1 : amalgInl f₁ f₂ x ∈ Qa.map (amalgInl f₁ f₂) := List.mem_map_of_mem hxQa
        have h2 : amalgInl f₁ projTerm x ∈ Qa.map (amalgInl f₁ projTerm) := List.mem_map_of_mem hxQa
        rw [prefixTo_append_of_mem (List.mem_append_left _ (List.mem_append_left _ h1)),
          prefixTo_append_of_mem (List.mem_append_left _ h1), prefixTo_append_of_mem h1,
          prefixTo_append_of_mem (List.mem_append_left _ (List.mem_append_left _ h2)),
          prefixTo_append_of_mem (List.mem_append_left _ h2), prefixTo_append_of_mem h2,
          prefixTo_map hinjL, prefixTo_map hinjL', pathParity_map, pathParity_map]
      · have hnot1 : amalgInl f₁ f₂ x ∉ Qa.map (amalgInl f₁ f₂) := fun hm ↦ by
          obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm; exact hxQa (hinjL hyx ▸ hy)
        have hnot2 : amalgInl f₁ projTerm x ∉ Qa.map (amalgInl f₁ projTerm) := fun hm ↦ by
          obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm; exact hxQa (hinjL' hyx ▸ hy)
        by_cases hxj : x = f₁ j
        · subst hxj
          have hm1 : amalgInl f₁ f₂ (f₁ j) ∈ (W₁.map (amalgInr f₁ f₂)).tail :=
            (mem_map_amalgInr_tail_iff_eq_end hf₁ hf₂ hij hW₁.2.1 hW₁.2.2.1 hW₁.1 hnoW1 _).mpr rfl
          have hm2 : amalgInl f₁ projTerm (f₁ j) ∈ (Qm₁.map (amalgInr f₁ projTerm)).tail :=
            (mem_map_amalgInr_tail_iff_eq_end hf₁ projTerm_injective hij hQm₁.2.1 hQm₁.2.2.1
              hQm₁.1 hnoQm1 _).mpr rfl
          rw [prefixTo_append_of_mem (List.mem_append_left _ (List.mem_append_right _ hm1)),
            prefixTo_append_of_mem (List.mem_append_right _ hm1),
            prefixTo_append_of_notMem hnot1,
            prefixTo_map_amalgInr_tail_end hf₁ hf₂ hij hW₁.2.1 hW₁.2.2.1 hW₁.1,
            prefixTo_append_of_mem (List.mem_append_left _ (List.mem_append_right _ hm2)),
            prefixTo_append_of_mem (List.mem_append_right _ hm2),
            prefixTo_append_of_notMem hnot2,
            prefixTo_map_amalgInr_tail_end hf₁ projTerm_injective hij hQm₁.2.1 hQm₁.2.2.1 hQm₁.1,
            pathParity_append_of_ne_nil (by simp [isDipath_ne_nil hQa]),
            pathParity_append_of_ne_nil (by simp [isDipath_ne_nil hQa]),
            pathParity_map, pathParity_map, length_tail_cast_eq_pathParity,
            length_tail_cast_eq_pathParity, pathParity_map, pathParity_map, hWp1]
        · have hnotW1 : amalgInl f₁ f₂ x ∉ (W₁.map (amalgInr f₁ f₂)).tail := fun hm ↦
            hxj ((mem_map_amalgInr_tail_iff_eq_end hf₁ hf₂ hij hW₁.2.1 hW₁.2.2.1 hW₁.1
              hnoW1 x).mp hm)
          have hnotQm1 : amalgInl f₁ projTerm x ∉ (Qm₁.map (amalgInr f₁ projTerm)).tail :=
            fun hm ↦ hxj ((mem_map_amalgInr_tail_iff_eq_end hf₁ projTerm_injective hij hQm₁.2.1
              hQm₁.2.2.1 hQm₁.1 hnoQm1 x).mp hm)
          have hxQb : x ∈ Qb.tail := by
            rcases List.mem_append.mp hxP' with h123 | h4
            · rcases List.mem_append.mp h123 with h12 | h3
              · exfalso
                rcases List.mem_append.mp h12 with h1 | h2
                · exact hnot2 h1
                · exact hnotQm1 h2
              · rw [← List.map_tail] at h3
                obtain ⟨y, hy, hyx⟩ := List.mem_map.mp h3
                exact hinjL' hyx ▸ hy
            · exact absurd h4 (notMem_map_amalgInr_tail_of_no_term hf₁ projTerm_injective
                hno_Qm2 x)
          have hm1 : amalgInl f₁ f₂ x ∈ (Qb.map (amalgInl f₁ f₂)).tail := by
            rw [← List.map_tail]; exact List.mem_map_of_mem hxQb
          have hm2 : amalgInl f₁ projTerm x ∈ (Qb.map (amalgInl f₁ projTerm)).tail := by
            rw [← List.map_tail]; exact List.mem_map_of_mem hxQb
          have hnot12 : amalgInl f₁ f₂ x ∉ Qa.map (amalgInl f₁ f₂) ++
              (W₁.map (amalgInr f₁ f₂)).tail := by
            simp [hnot1, hnotW1]
          have hnot12' : amalgInl f₁ projTerm x ∉ Qa.map (amalgInl f₁ projTerm) ++
              (Qm₁.map (amalgInr f₁ projTerm)).tail := by
            simp [hnot2, hnotQm1]
          rw [prefixTo_append_of_mem (List.mem_append_right _ hm1),
            prefixTo_append_of_notMem hnot12,
            prefixTo_append_of_mem (List.mem_append_right _ hm2),
            prefixTo_append_of_notMem hnot12',
            ← List.map_tail (f := amalgInl f₁ f₂), ← List.map_tail (f := amalgInl f₁ projTerm),
            prefixTo_map hinjL, prefixTo_map hinjL',
            pathParity_append_of_ne_nil (by simp [isDipath_ne_nil hQa]),
            pathParity_append_of_ne_nil (by simp [isDipath_ne_nil hQa]),
            pathParity_append_of_ne_nil (by simp [isDipath_ne_nil hQa]),
            pathParity_append_of_ne_nil (by simp [isDipath_ne_nil hQa]),
            pathParity_map, pathParity_map, length_tail_cast_eq_pathParity,
            length_tail_cast_eq_pathParity, pathParity_map, pathParity_map,
            List.length_map, List.length_map, hWp1]

/-- **`Lemma lem:proj_prop` Part 1 (`main.tex:1161-1163`)**: given a valid projection set `S` of
`(G_m, f₂, t)` (`t ∉ range f₂`), the amalgamation `G₁ + G_m` has an `s`-`t` path of parity `p` if
and only if `G₁ + N` has an `s`-`t` path of parity `p` for some `N ∈ S`. -/
theorem lem_proj_prop_part1 {G₁ : Digraph V₁} {G_m : Digraph V₂}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) {s : V₁} {t : V₂} (ht : t ∉ Set.range f₂)
    {S : Set ProjectionNetwork} (hS : IsProjectionSet G_m f₂ t S) (p : ZMod 2) :
    HasParityPath (dirAmalg G₁ G_m f₁ f₂) (amalgInl f₁ f₂ s) (amalgInr f₁ f₂ t) p ↔
      ∃ N ∈ S, HasParityPath (dirAmalg G₁ N.digraph f₁ projTerm)
        (amalgInl f₁ projTerm s) (amalgInr f₁ projTerm projTarget) p := by
  constructor
  · rintro ⟨P, hP, hp⟩
    obtain ⟨N, hNS, P', hP', hp', _⟩ := replace_with_projNet_trace hf₁ hf₂ ht hS hP
    exact ⟨N, hNS, P', hP', hp'.trans hp⟩
  · rintro ⟨N, hNS, P', hP', hp'⟩
    obtain ⟨P, hP, hp, _, _⟩ := lift_from_projNet_trace hf₁ hf₂ (hS.1 N hNS) hP'
    exact ⟨P, hP, hp.trans hp'⟩


end ProjectionPart1

end Papers.arxiv_2407_00237
