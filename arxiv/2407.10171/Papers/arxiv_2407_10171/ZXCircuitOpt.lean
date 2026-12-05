module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Qubit-count optimization
   using ZX-calculus", arXiv:2407.10171, https://arxiv.org/abs/2407.10171. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10171.ZXDiagrams
public import Papers.arxiv_2407_10171.ZXFusion
public import Papers.arxiv_2407_10171.ZXCircuitModel

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Papers.arxiv_2407_10171.GraphWidths
import Papers.arxiv_2407_10171.ZXUnfuse
import Papers.arxiv_2407_10171.ZXPathwidth
import Papers.arxiv_2407_10171.ZXCircuitSynth

/-!
# Qubit-Count Optimization in Quantum Circuits via ZX-Calculus (Theorem 7)

This module proves Theorem 7 of Vivien Vandaele,
*"Qubit-count optimization using ZX-calculus"* (`arXiv:2407.10171`, `main.tex:774-787`),
combining the circuit lower bound (`ZXCircuitModel`) and interval-coloring synthesis
(`ZXCircuitSynth`):

* `circuit_qubit_count_bounds_general`: for any ZX-diagram `D` with no adjacent same-color
  spiders, there exist a fusion-equivalent diagram `D'` and a quantum circuit `C'` realizing `D'`
  with `max D.pathwidth D.numOut ≤ C'.numQubits ≤ max (D.pathwidth + 1) D.numOut`.
* `circuit_qubit_count_bounds_pathDecomp`: symmetric fixed-endbags path-decomposition bound
  `D.pathwidth ≤ C'.numQubits ≤ D.pathDecompWidth + 1` for arbitrary `|I|, |O|`.
* `circuit_qubit_count_bounds` (sharp repair under `|O| ≤ pw(D) + 1`) and
  `circuit_qubit_count_bounds_balanced` (`|O| ≤ |I|`).
* `circuit_qubit_count_counterexample`: the 1-to-3 Z-spider `oneToKSpider 3` satisfies
  `HasNoAdjacentSameColor` and `pathwidth = 1`, yet every circuit realizing any
  fusion-equivalent diagram requires `≥ 3 > 2 = pw(D) + 1` qubits.
* Concrete non-degenerate 2-qubit CNOT witness `cnotZXDiagram` (`pathwidth = 2`, balanced)
  instantiating Theorems 4, 5, and 7 without vacuity.

## Main definitions

* `Papers.arxiv_2407_10171.cnotZXDiagram`.

## Main results

* `Papers.arxiv_2407_10171.circuit_qubit_count_bounds_general`,
  `Papers.arxiv_2407_10171.circuit_qubit_count_bounds_pathDecomp`,
  `Papers.arxiv_2407_10171.circuit_qubit_count_bounds`,
  `Papers.arxiv_2407_10171.circuit_qubit_count_bounds_balanced`,
  `Papers.arxiv_2407_10171.circuit_qubit_count_counterexample`.
* `Papers.arxiv_2407_10171.cnotZXDiagram_hasNoAdjacentSameColor`,
  `Papers.arxiv_2407_10171.cnotZXDiagram_pathwidth`,
  `Papers.arxiv_2407_10171.cnotZXDiagram_theorem7_witness`.
-/

public section

namespace Papers.arxiv_2407_10171

/-! ### Cut-load bounds for orderings and fixed-endbags path-decompositions -/

section TrackLoadBounds

private lemma trackLoad_le_of_ordering (D : ZXDiagram) (f : VertexOrdering D.Node)
    (hfix : IsFixedEndbagsOrdering D.inputNodes D.outputNodes f)
    (ord : Fin D.numWires ≃ Fin D.numWires)
    (hord : ∀ e₁ e₂ : Fin D.numWires, ord e₁ < ord e₂ → wireKey D f e₁ ≤ wireKey D f e₂)
    (c : ℕ) :
    trackLoad D ord c ≤ max (pathwidthOfOrdering D.signatureGraph f + 1) D.numOut := by
  classical
  let k := pathwidthOfOrdering D.signatureGraph f
  obtain ⟨hfix1, hfix2, hfix3⟩ := isFixedEndbagsOrdering_iff.mp hfix
  have hI_lt_sp : ∀ (i : Fin D.numIn) (s : Fin D.numSpiders), f (.input i) < f (.spider s) :=
    fun i s ↦ hfix1 (.input i) ((D.mem_inputNodes_iff _).mpr ⟨i, rfl⟩) (.spider s)
      (fun h ↦ by obtain ⟨_, h'⟩ := (D.mem_inputNodes_iff _).mp h; cases h')
      (fun h ↦ by obtain ⟨_, h'⟩ := (D.mem_outputNodes_iff _).mp h; cases h')
  have hsp_lt_O : ∀ (s : Fin D.numSpiders) (o : Fin D.numOut), f (.spider s) < f (.output o) :=
    fun s o ↦ hfix2 (.spider s)
      (fun h ↦ by obtain ⟨_, h'⟩ := (D.mem_inputNodes_iff _).mp h; cases h')
      (fun h ↦ by obtain ⟨_, h'⟩ := (D.mem_outputNodes_iff _).mp h; cases h')
      (.output o) ((D.mem_outputNodes_iff _).mpr ⟨o, rfl⟩)
  have hI_lt_O : ∀ (i : Fin D.numIn) (o : Fin D.numOut), f (.input i) < f (.output o) :=
    fun i o ↦ hfix3 (.input i) ((D.mem_inputNodes_iff _).mpr ⟨i, rfl⟩)
      (.output o) ((D.mem_outputNodes_iff _).mpr ⟨o, rfl⟩)
  have hin_le_k : D.numIn ≤ k := by
    have h1 := numIn_le_pathwidth D
    rw [ZXDiagram.pathwidth_eq] at h1
    exact h1.trans ((fixedEndbagsPathwidth_le_iff D.disjoint_inputNodes_outputNodes).mpr
      ⟨f, hfix, le_rfl⟩)
  rw [trackLoad_eq]
  let S := Finset.univ.filter fun u : {x // IsTrack D x} ↦
    trackL D ord u ≤ c ∧ c ≤ trackR D ord u
  change S.card ≤ max (k + 1) D.numOut
  by_cases hctail : 2 * D.numWires < c
  · have hemp : S = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro ⟨e | s, hu⟩ _ ⟨_, hleR⟩
      · cases hw : wireClass D e
        · rw [trackR_inOut hw] at hleR; omega
        · rw [trackR_inSp hw] at hleR; have := (ord e).isLt; omega
        · rw [trackR_spOut hw] at hleR; omega
        · exact absurd hw (isTrack_inl_iff.mp hu)
      · by_cases hm : isMultiSpider D s
        · rw [trackR_multi hm] at hleR
          obtain ⟨e₁, _, _, h1, _⟩ := isMultiSpider_iff.mp hm
          obtain ⟨e₂, _, hmax⟩ := exists_inc_eq_maxSlot (ord := ord) ⟨e₁, h1⟩
          have := spiderCopySlot_le (ord := ord) s e₂; omega
        · obtain ⟨e₀, he₀, _, huniq₀⟩ :=
            isDeg1SpSpider_iff.mp ((isTrack_inr_iff.mp hu).resolve_left hm)
          rw [trackR_deg1Sp he₀ huniq₀] at hleR; have := (ord e₀).isLt; omega
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · by_cases hc0 : c = 0
    · subst hc0
      have hS_in : ∀ u ∈ S, ∃ (e : Fin D.numWires) (i : Fin D.numIn),
          u.1 = .inl e ∧ (D.src e = .input i ∨ D.tgt e = .input i) := by
        intro ⟨x, hu⟩ hx
        have hlr := (Finset.mem_filter.mp hx).2
        cases x with
        | inl e =>
          cases hw : wireClass D e
          · obtain ⟨⟨i, hi⟩, _⟩ := wireClass_eq_inOut_iff.mp hw; exact ⟨e, i, rfl, hi⟩
          · obtain ⟨⟨i, hi⟩, _⟩ := wireClass_eq_inSp_iff.mp hw; exact ⟨e, i, rfl, hi⟩
          · rw [trackL_spOut hw] at hlr; omega
          · exact absurd hw (isTrack_inl_iff.mp hu)
        | inr s =>
          exfalso
          by_cases hm : isMultiSpider D s
          · rw [trackL_multi hm] at hlr
            obtain ⟨e₁, _, _, h1, _⟩ := isMultiSpider_iff.mp hm
            obtain ⟨e₂, _, hmin⟩ := exists_inc_eq_minSlot (ord := ord) ⟨e₁, h1⟩
            have := (spiderCopySlot_bounds (ord := ord) s e₂).1; omega
          · obtain ⟨e₀, he₀, _, huniq₀⟩ :=
              isDeg1SpSpider_iff.mp ((isTrack_inr_iff.mp hu).resolve_left hm)
            rw [trackL_deg1Sp he₀ huniq₀] at hlr; omega
      have hle_in : S.card ≤ D.numIn := by
        by_cases hne : S.Nonempty
        · obtain ⟨u₀, hu₀⟩ := hne
          obtain ⟨_, i₀, _, _⟩ := hS_in u₀ hu₀
          let fMap : {x // IsTrack D x} → Fin D.numIn := fun u ↦
            if h : u ∈ S then Classical.choose (Classical.choose_spec (hS_in u h)) else i₀
          refine (Finset.card_le_card_of_injOn fMap
            (t := (Finset.univ : Finset (Fin D.numIn))) (fun _ _ ↦ Finset.mem_univ _) ?_).trans
            (by simp)
          intro u₁ hu₁ u₂ hu₂ heq
          have h1m : u₁ ∈ S := Finset.mem_coe.mp hu₁
          have h2m : u₂ ∈ S := Finset.mem_coe.mp hu₂
          simp only [fMap, h1m, h2m, ↓reduceDIte] at heq
          have h1 := Classical.choose_spec (Classical.choose_spec (hS_in u₁ h1m))
          have h2 := Classical.choose_spec (Classical.choose_spec (hS_in u₂ h2m))
          generalize Classical.choose (Classical.choose_spec (hS_in u₁ h1m)) = i₁ at h1 heq
          generalize Classical.choose (hS_in u₁ h1m) = e₁ at h1
          generalize Classical.choose (Classical.choose_spec (hS_in u₂ h2m)) = i₂ at h2 heq
          generalize Classical.choose (hS_in u₂ h2m) = e₂ at h2
          subst heq
          obtain ⟨_, _, huniq⟩ := D.input_deg_one i₁
          have he12 : e₁ = e₂ := (huniq e₁ h1.2).trans (huniq e₂ h2.2).symm
          exact Subtype.ext (h1.1.trans ((congrArg Sum.inl he12).trans h2.1.symm))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      omega
    · let q : ℕ := (c - 1) / 2
      have hq_lt : q < D.numWires := by omega
      let eStar : Fin D.numWires := ord.symm ⟨q, hq_lt⟩
      have hord_eStar : (ord eStar).1 = q := by simp [eStar]
      let tStar : ℕ := wireKey D f eStar
      by_cases hout : ∃ o : Fin D.numOut, D.src eStar = .output o ∨ D.tgt eStar = .output o
      · have htStar_ge : ∀ v : D.Node, (∀ o, v ≠ .output o) → (f v).1 < tStar := by
          intro v hv
          obtain ⟨o, ho⟩ := hout
          have hv_lt : f v < f (.output o) := by
            cases v with
            | input i => exact hI_lt_O i o
            | spider s => exact hsp_lt_O s o
            | output o' => exact absurd rfl (hv o')
          have hfo_le : (f (.output o)).1 ≤ tStar := by
            dsimp only [tStar]; rw [wireKey_eq]
            rcases ho with hs | ht
            · rw [hs]; exact le_max_left _ _
            · rw [ht]; exact le_max_right _ _
          exact lt_of_lt_of_le (Fin.lt_def.mp hv_lt) hfo_le
        have hnonout_rank_lt : ∀ e : Fin D.numWires,
            (∀ o, D.src e ≠ .output o ∧ D.tgt e ≠ .output o) → (ord e).1 < q := by
          intro e hno_o
          have hlt : wireKey D f e < tStar := by
            rw [wireKey_eq]
            exact max_lt (htStar_ge (D.src e) fun o ↦ (hno_o o).1)
              (htStar_ge (D.tgt e) fun o ↦ (hno_o o).2)
          by_contra hge
          rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
          · exact not_le_of_gt hlt (hord eStar e (Fin.lt_def.mpr (by omega)))
          · have heq' : e = eStar := ord.injective (Fin.ext (by omega))
            subst heq'; exact lt_irrefl _ hlt
        obtain ⟨o₀, _⟩ := hout
        have hS_out : ∀ u ∈ S, ∃ o : Fin D.numOut,
            (match u.1 with
             | .inl e => (D.src e = .output o ∨ D.tgt e = .output o) ∧
                 (wireClass D e = .inOut ∨ (wireClass D e = .spOut ∧ (ord e).1 ≤ q))
             | .inr s => ∃ e, q < (ord e).1 ∧
                 ((D.src e = .spider s ∧ D.tgt e = .output o) ∨
                  (D.src e = .output o ∧ D.tgt e = .spider s))) := by
          intro ⟨x, hu⟩ hx
          have hlr := (Finset.mem_filter.mp hx).2
          cases x with
          | inl e =>
            cases hw : wireClass D e
            · obtain ⟨_, ⟨o, ho⟩⟩ := wireClass_eq_inOut_iff.mp hw
              exact ⟨o, ho, Or.inl hw⟩
            · exfalso
              rw [trackR_inSp hw] at hlr
              obtain ⟨⟨_, hi⟩, ⟨_, hs⟩⟩ := wireClass_eq_inSp_iff.mp hw
              have hr := hnonout_rank_lt e fun o ↦ by
                rcases hi with h1 | h1 <;> rcases hs with h2 | h2
                · rw [h1] at h2; cases h2
                · exact ⟨(by rw [h1]; intro h; cases h), (by rw [h2]; intro h; cases h)⟩
                · exact ⟨(by rw [h2]; intro h; cases h), (by rw [h1]; intro h; cases h)⟩
                · rw [h1] at h2; cases h2
              omega
            · rw [trackL_spOut hw] at hlr
              obtain ⟨⟨o, ho⟩, _⟩ := wireClass_eq_spOut_iff.mp hw
              exact ⟨o, ho, Or.inr ⟨hw, by omega⟩⟩
            · exact absurd hw (isTrack_inl_iff.mp hu)
          | inr s =>
            by_cases hm : isMultiSpider D s
            · rw [trackL_multi hm, trackR_multi hm] at hlr
              obtain ⟨e₁, _, _, h1, _⟩ := isMultiSpider_iff.mp hm
              obtain ⟨e₂, hinc2, hmax2⟩ := exists_inc_eq_maxSlot (ord := ord) ⟨e₁, h1⟩
              have hlt_slot : c < spiderCopySlot D ord s e₂ := by omega
              have hex_o : ∃ o, D.src e₂ = .output o ∨ D.tgt e₂ = .output o := by
                by_contra hno; push Not at hno
                have hr := hnonout_rank_lt e₂ hno
                have := (spiderCopySlot_bounds (ord := ord) s e₂).2; omega
              obtain ⟨o, ho⟩ := hex_o
              have hr_gt : q < (ord e₂).1 := by
                have hslot_le : spiderCopySlot D ord s e₂ = 2 * (ord e₂).1 + 1 := by
                  rcases incSpider_iff.mp hinc2 with hs2 | ht2
                  · exact spiderCopySlot_eq_of_src hs2
                  · rw [spiderCopySlot_eq_of_tgt ht2]
                    rcases ho with h1' | h1'
                    · simp [h1']
                    · rw [ht2] at h1'; cases h1'
                omega
              refine ⟨o, e₂, hr_gt, ?_⟩
              rcases incSpider_iff.mp hinc2 with hs2 | ht2 <;> rcases ho with h1' | h1'
              · rw [hs2] at h1'; cases h1'
              · exact Or.inl ⟨hs2, h1'⟩
              · exact Or.inr ⟨h1', ht2⟩
              · rw [ht2] at h1'; cases h1'
            · exfalso
              obtain ⟨e₀, he₀, hsp₀, huniq₀⟩ :=
                isDeg1SpSpider_iff.mp ((isTrack_inr_iff.mp hu).resolve_left hm)
              rw [trackL_deg1Sp he₀ huniq₀, trackR_deg1Sp he₀ huniq₀] at hlr
              obtain ⟨⟨_, hs₁⟩, ⟨_, ht₁⟩⟩ := wireClass_eq_spSp_iff.mp hsp₀
              have hr := hnonout_rank_lt e₀ fun o ↦
                ⟨(by rw [hs₁]; intro h; cases h), (by rw [ht₁]; intro h; cases h)⟩
              omega
        let fMap : {x // IsTrack D x} → Fin D.numOut := fun u ↦
          if h : u ∈ S then Classical.choose (hS_out u h) else o₀
        have hle_out : S.card ≤ D.numOut := by
          refine (Finset.card_le_card_of_injOn fMap
            (t := (Finset.univ : Finset (Fin D.numOut))) (fun _ _ ↦ Finset.mem_univ _) ?_).trans
            (by simp)
          intro ⟨x₁, hu₁⟩ hx₁ ⟨x₂, hu₂⟩ hx₂ heq
          have h1m : ⟨x₁, hu₁⟩ ∈ S := Finset.mem_coe.mp hx₁
          have h2m : ⟨x₂, hu₂⟩ ∈ S := Finset.mem_coe.mp hx₂
          simp only [fMap, h1m, h2m, ↓reduceDIte] at heq
          have h1 := Classical.choose_spec (hS_out ⟨x₁, hu₁⟩ h1m)
          have h2 := Classical.choose_spec (hS_out ⟨x₂, hu₂⟩ h2m)
          generalize Classical.choose (hS_out ⟨x₁, hu₁⟩ h1m) = o₁ at h1 heq
          generalize Classical.choose (hS_out ⟨x₂, hu₂⟩ h2m) = o₂ at h2 heq
          subst heq
          obtain ⟨_, _, huniq⟩ := D.output_deg_one o₁
          rcases x₁ with e₁ | s₁ <;> rcases x₂ with e₂ | s₂
          · exact Subtype.ext (congrArg Sum.inl ((huniq e₁ h1.1).trans (huniq e₂ h2.1).symm))
          · exfalso
            obtain ⟨e₂, hr₂, he₂⟩ := h2
            have h2o : D.src e₂ = .output o₁ ∨ D.tgt e₂ = .output o₁ := by
              rcases he₂ with ⟨_, h⟩ | ⟨h, _⟩
              · exact Or.inr h
              · exact Or.inl h
            have he12 : e₁ = e₂ := (huniq e₁ h1.1).trans (huniq e₂ h2o).symm
            subst he12
            rcases h1.2 with hio | ⟨_, hle⟩
            · obtain ⟨⟨_, hi⟩, _⟩ := wireClass_eq_inOut_iff.mp hio
              rcases he₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hi with h5 | h5
              all_goals first | (rw [h3] at h5; cases h5) | (rw [h4] at h5; cases h5)
            · omega
          · exfalso
            obtain ⟨e₁, hr₁, he₁⟩ := h1
            have h1o : D.src e₁ = .output o₁ ∨ D.tgt e₁ = .output o₁ := by
              rcases he₁ with ⟨_, h⟩ | ⟨h, _⟩
              · exact Or.inr h
              · exact Or.inl h
            have he12 : e₁ = e₂ := (huniq e₁ h1o).trans (huniq e₂ h2.1).symm
            subst he12
            rcases h2.2 with hio | ⟨_, hle⟩
            · obtain ⟨⟨_, hi⟩, _⟩ := wireClass_eq_inOut_iff.mp hio
              rcases he₁ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hi with h5 | h5
              all_goals first | (rw [h3] at h5; cases h5) | (rw [h4] at h5; cases h5)
            · omega
          · obtain ⟨e₁, _, he₁⟩ := h1; obtain ⟨e₂, _, he₂⟩ := h2
            have h1o : D.src e₁ = .output o₁ ∨ D.tgt e₁ = .output o₁ := by
              rcases he₁ with ⟨_, h⟩ | ⟨h, _⟩
              · exact Or.inr h
              · exact Or.inl h
            have h2o : D.src e₂ = .output o₁ ∨ D.tgt e₂ = .output o₁ := by
              rcases he₂ with ⟨_, h⟩ | ⟨h, _⟩
              · exact Or.inr h
              · exact Or.inl h
            have he12 : e₁ = e₂ := (huniq e₁ h1o).trans (huniq e₂ h2o).symm
            subst he12
            rcases he₁ with ⟨h1a, _⟩ | ⟨h1a, h1b⟩ <;> rcases he₂ with ⟨h2a, _⟩ | ⟨h2a, h2b⟩
            · exact Subtype.ext (congrArg Sum.inr (ZXNode.spider.inj (h1a.symm.trans h2a)))
            · rw [h1a] at h2a; cases h2a
            · rw [h1a] at h2a; cases h2a
            · exact Subtype.ext (congrArg Sum.inr (ZXNode.spider.inj (h1b.symm.trans h2b)))
        omega
      · push Not at hout
        have htStar_lt_out : ∀ o : Fin D.numOut, tStar < (f (.output o)).1 := by
          intro o
          have hlt_node : ∀ v : D.Node, (∀ o', v ≠ .output o') → (f v).1 < (f (.output o)).1 :=
            fun v hv ↦ by
              cases v with
              | input i => exact Fin.lt_def.mp (hI_lt_O i o)
              | spider s => exact Fin.lt_def.mp (hsp_lt_O s o)
              | output o' => exact absurd rfl (hv o')
          dsimp only [tStar]; rw [wireKey_eq]
          exact max_lt (hlt_node (D.src eStar) fun o' ↦ (hout o').1)
            (hlt_node (D.tgt eStar) fun o' ↦ (hout o').2)
        have hsp_eStar : ∃ s', D.src eStar = .spider s' ∨ D.tgt eStar = .spider s' := by
          cases hs' : D.src eStar <;> cases ht' : D.tgt eStar
          · exact absurd ⟨hs', ht'⟩ (D.no_in_in eStar _ _)
          · exact ⟨_, Or.inr rfl⟩
          · exact absurd ht' (hout _).2
          · exact ⟨_, Or.inl rfl⟩
          · exact ⟨_, Or.inl rfl⟩
          · exact absurd ht' (hout _).2
          · exact absurd hs' (hout _).1
          · exact absurd hs' (hout _).1
          · exact absurd hs' (hout _).1
        let Active := Finset.univ.filter fun u : D.Node ↦
          (f u).1 ≤ tStar ∧ tStar ≤ intervalRight D.signatureGraph f u
        have hin_le_tStar : ∀ i : Fin D.numIn, (f (.input i)).1 ≤ tStar := fun i ↦ by
          obtain ⟨s', hs'⟩ := hsp_eStar
          have hin_lt : (f (.input i)).1 < (f (.spider s')).1 := Fin.lt_def.mp (hI_lt_sp i s')
          have hle_t : (f (.spider s')).1 ≤ tStar := by
            dsimp only [tStar]; rw [wireKey_eq]
            rcases hs' with h1 | h1
            · rw [h1]; exact le_max_left _ _
            · rw [h1]; exact le_max_right _ _
          omega
        have hS_act : ∀ u ∈ S, ∃ v : D.Node, v ∈ Active ∧
            (match u.1 with
             | .inl e => ∃ i, v = .input i ∧ (D.src e = .input i ∨ D.tgt e = .input i)
             | .inr s => v = .spider s) := by
          intro ⟨x, hu⟩ hx
          have hlr := (Finset.mem_filter.mp hx).2
          cases x with
          | inl e =>
            cases hw : wireClass D e
            · obtain ⟨⟨i, hi⟩, ⟨o, ho⟩⟩ := wireClass_eq_inOut_iff.mp hw
              refine ⟨.input i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin_le_tStar i, ?_⟩,
                i, rfl, hi⟩
              have hadj : D.signatureGraph.Adj (.input i) (.output o) :=
                (D.signatureGraph_adj_iff _ _).mpr ⟨e, by
                  rcases hi with h1 | h1 <;> rcases ho with h2 | h2
                  · rw [h1] at h2; cases h2
                  · exact Or.inl ⟨h1, h2⟩
                  · exact Or.inr ⟨h2, h1⟩
                  · rw [h1] at h2; cases h2⟩
              exact (htStar_lt_out o).le.trans (val_le_intervalRight_of_adj hadj)
            · rw [trackR_inSp hw] at hlr
              obtain ⟨⟨i, hi⟩, ⟨s, hs⟩⟩ := wireClass_eq_inSp_iff.mp hw
              refine ⟨.input i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin_le_tStar i, ?_⟩,
                i, rfl, hi⟩
              have hkey_le : tStar ≤ wireKey D f e := hord eStar e (Fin.lt_def.mpr (by omega))
              have hadj : D.signatureGraph.Adj (.input i) (.spider s) :=
                (D.signatureGraph_adj_iff _ _).mpr ⟨e, by
                  rcases hi with h1 | h1 <;> rcases hs with h2 | h2
                  · rw [h1] at h2; cases h2
                  · exact Or.inl ⟨h1, h2⟩
                  · exact Or.inr ⟨h2, h1⟩
                  · rw [h1] at h2; cases h2⟩
              have hkey_eq : wireKey D f e ≤ intervalRight D.signatureGraph f (.input i) := by
                rw [wireKey_eq]
                rcases hi with h1 | h1 <;> rcases hs with h2 | h2
                · rw [h1] at h2; cases h2
                · rw [h1, h2]
                  exact max_le (val_le_intervalRight _ _ _) (val_le_intervalRight_of_adj hadj)
                · rw [h1, h2]
                  exact max_le (val_le_intervalRight_of_adj hadj) (val_le_intervalRight _ _ _)
                · rw [h1] at h2; cases h2
              exact hkey_le.trans hkey_eq
            · exfalso
              rw [trackL_spOut hw] at hlr
              obtain ⟨⟨o, ho⟩, _⟩ := wireClass_eq_spOut_iff.mp hw
              have hgt : tStar < wireKey D f e := by
                have hfo : (f (.output o)).1 ≤ wireKey D f e := by
                  rw [wireKey_eq]; rcases ho with h1 | h1
                  · rw [h1]; exact le_max_left _ _
                  · rw [h1]; exact le_max_right _ _
                exact lt_of_lt_of_le (htStar_lt_out o) hfo
              have hord_gt : q < (ord e).1 := by
                by_contra hle_ord
                rcases lt_or_eq_of_le (not_lt.mp hle_ord) with hlt | heq
                · exact not_le_of_gt hgt (hord e eStar (Fin.lt_def.mpr (by omega)))
                · have : e = eStar := ord.injective (Fin.ext (by omega))
                  subst this; exact lt_irrefl _ hgt
              omega
            · exact absurd hw (isTrack_inl_iff.mp hu)
          | inr s =>
            refine ⟨.spider s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
            · by_cases hm : isMultiSpider D s
              · rw [trackL_multi hm] at hlr
                obtain ⟨e₀, _, _, h0, _⟩ := isMultiSpider_iff.mp hm
                obtain ⟨e₁, hinc1, hmin1⟩ := exists_inc_eq_minSlot (ord := ord) ⟨e₀, h0⟩
                have hr_le : (ord e₁).1 ≤ q := by
                  have := (spiderCopySlot_bounds (ord := ord) s e₁).1; omega
                have hkey_le : wireKey D f e₁ ≤ tStar := by
                  rcases lt_or_eq_of_le hr_le with hlt | heq
                  · exact hord e₁ eStar (Fin.lt_def.mpr (by omega))
                  · have : e₁ = eStar := ord.injective (Fin.ext (by omega)); rw [this]
                have hfs : (f (.spider s)).1 ≤ wireKey D f e₁ := by
                  rw [wireKey_eq]; rcases incSpider_iff.mp hinc1 with h1 | h1
                  · rw [h1]; exact le_max_left _ _
                  · rw [h1]; exact le_max_right _ _
                exact hfs.trans hkey_le
              · obtain ⟨e₀, he₀, _, huniq₀⟩ :=
                  isDeg1SpSpider_iff.mp ((isTrack_inr_iff.mp hu).resolve_left hm)
                rw [trackL_deg1Sp he₀ huniq₀, trackR_deg1Sp he₀ huniq₀] at hlr
                have he_eq : e₀ = eStar := ord.injective (Fin.ext (by omega))
                subst he_eq
                dsimp only [tStar]; rw [wireKey_eq]
                rcases incSpider_iff.mp he₀ with h1 | h1
                · rw [h1]; exact le_max_left _ _
                · rw [h1]; exact le_max_right _ _
            · by_cases hm : isMultiSpider D s
              · rw [trackR_multi hm] at hlr
                obtain ⟨e₀, _, _, h0, _⟩ := isMultiSpider_iff.mp hm
                obtain ⟨e₂, hinc2, hmax2⟩ := exists_inc_eq_maxSlot (ord := ord) ⟨e₀, h0⟩
                have hr_ge : q ≤ (ord e₂).1 := by
                  have := (spiderCopySlot_bounds (ord := ord) s e₂).2; omega
                have hkey_ge : tStar ≤ wireKey D f e₂ := by
                  rcases lt_or_eq_of_le hr_ge with hlt | heq
                  · exact hord eStar e₂ (Fin.lt_def.mpr (by omega))
                  · have : e₂ = eStar := ord.injective (Fin.ext (by omega)); rw [this]
                have hkey_le : wireKey D f e₂ ≤ intervalRight D.signatureGraph f (.spider s) := by
                  rw [wireKey_eq]; rcases incSpider_iff.mp hinc2 with h1 | h1
                  · have hadj : D.signatureGraph.Adj (.spider s) (D.tgt e₂) :=
                      (D.signatureGraph_adj_iff _ _).mpr ⟨e₂, Or.inl ⟨h1, rfl⟩⟩
                    rw [h1]
                    exact max_le (val_le_intervalRight _ _ _) (val_le_intervalRight_of_adj hadj)
                  · have hadj : D.signatureGraph.Adj (.spider s) (D.src e₂) :=
                      (D.signatureGraph_adj_iff _ _).mpr ⟨e₂, Or.inr ⟨rfl, h1⟩⟩
                    rw [h1]
                    exact max_le (val_le_intervalRight_of_adj hadj) (val_le_intervalRight _ _ _)
                exact hkey_ge.trans hkey_le
              · obtain ⟨e₀, he₀, _, huniq₀⟩ :=
                  isDeg1SpSpider_iff.mp ((isTrack_inr_iff.mp hu).resolve_left hm)
                rw [trackL_deg1Sp he₀ huniq₀, trackR_deg1Sp he₀ huniq₀] at hlr
                have he_eq : e₀ = eStar := ord.injective (Fin.ext (by omega))
                subst he_eq
                dsimp only [tStar]; rw [wireKey_eq]
                rcases incSpider_iff.mp he₀ with h1 | h1
                · have hadj : D.signatureGraph.Adj (.spider s) (D.tgt eStar) :=
                    (D.signatureGraph_adj_iff _ _).mpr ⟨eStar, Or.inl ⟨h1, rfl⟩⟩
                  rw [h1]
                  exact max_le (val_le_intervalRight _ _ _) (val_le_intervalRight_of_adj hadj)
                · have hadj : D.signatureGraph.Adj (.spider s) (D.src eStar) :=
                    (D.signatureGraph_adj_iff _ _).mpr ⟨eStar, Or.inr ⟨rfl, h1⟩⟩
                  rw [h1]
                  exact max_le (val_le_intervalRight_of_adj hadj) (val_le_intervalRight _ _ _)
        have hle_act : S.card ≤ k + 1 := by
          by_cases hne : S.Nonempty
          · obtain ⟨u₀, hu₀⟩ := hne
            obtain ⟨v₀, _, _⟩ := hS_act u₀ hu₀
            let fMap : {x // IsTrack D x} → D.Node := fun u ↦
              if h : u ∈ S then Classical.choose (hS_act u h) else v₀
            have hcard : S.card ≤ Active.card := by
              refine Finset.card_le_card_of_injOn fMap ?_ ?_
              · intro u hu; have hm : u ∈ S := Finset.mem_coe.mp hu
                simp only [fMap, hm, ↓reduceDIte, Finset.mem_coe]
                exact (Classical.choose_spec (hS_act u hm)).1
              · intro ⟨x₁, hu₁⟩ hx₁ ⟨x₂, hu₂⟩ hx₂ heq
                have h1m : ⟨x₁, hu₁⟩ ∈ S := Finset.mem_coe.mp hx₁
                have h2m : ⟨x₂, hu₂⟩ ∈ S := Finset.mem_coe.mp hx₂
                simp only [fMap, h1m, h2m, ↓reduceDIte] at heq
                have h1 := (Classical.choose_spec (hS_act ⟨x₁, hu₁⟩ h1m)).2
                have h2 := (Classical.choose_spec (hS_act ⟨x₂, hu₂⟩ h2m)).2
                generalize Classical.choose (hS_act ⟨x₁, hu₁⟩ h1m) = v₁ at h1 heq
                generalize Classical.choose (hS_act ⟨x₂, hu₂⟩ h2m) = v₂ at h2 heq
                subst heq
                rcases x₁ with e₁ | s₁ <;> rcases x₂ with e₂ | s₂
                · obtain ⟨i₁, hv1, hi1⟩ := h1; obtain ⟨i₂, hv2, hi2⟩ := h2
                  have hi_eq : i₁ = i₂ := ZXNode.input.inj (hv1.symm.trans hv2)
                  subst hi_eq
                  obtain ⟨_, _, huniq⟩ := D.input_deg_one i₁
                  exact Subtype.ext (congrArg Sum.inl ((huniq e₁ hi1).trans (huniq e₂ hi2).symm))
                · obtain ⟨_, hv1, _⟩ := h1; rw [hv1] at h2; cases h2
                · obtain ⟨_, hv2, _⟩ := h2; rw [hv2] at h1; cases h1
                · exact Subtype.ext (congrArg Sum.inr (ZXNode.spider.inj (h1.symm.trans h2)))
            exact hcard.trans (card_activeIntervals_le D.signatureGraph f tStar)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
        omega

private lemma trackLoad_le_of_pathDecomp (D : ZXDiagram) {m pd : ℕ} {X : Fin m → Set D.Node}
    (hm : 0 < m) (hPD : D.signatureGraph.IsPathDecompositionOfWidthLe X pd)
    (hI : D.inputNodes ⊆ X ⟨0, hm⟩) (hO : D.outputNodes ⊆ X ⟨m - 1, by omega⟩) :
    ∃ ord : Fin D.numWires ≃ Fin D.numWires, ∀ c : ℕ, trackLoad D ord c ≤ pd + 1 := by
  classical
  have hex_bag : ∀ e : Fin D.numWires, ∃ t : Fin m, D.src e ∈ X t ∧ D.tgt e ∈ X t := fun e ↦
    hPD.1.exists_bag_of_adj ((D.signatureGraph_adj_iff _ _).mpr ⟨e, Or.inl ⟨rfl, rfl⟩⟩)
  let bagOf : Fin D.numWires → Fin m := fun e ↦ Classical.choose (hex_bag e)
  have hbag_src : ∀ e, D.src e ∈ X (bagOf e) := fun e ↦ (Classical.choose_spec (hex_bag e)).1
  have hbag_tgt : ∀ e, D.tgt e ∈ X (bagOf e) := fun e ↦ (Classical.choose_spec (hex_bag e)).2
  obtain ⟨ord, hord⟩ := exists_monotone_wireOrder (fun e ↦ (bagOf e).1)
  refine ⟨ord, fun c ↦ ?_⟩
  rw [trackLoad_eq]
  let S := Finset.univ.filter fun u : {x // IsTrack D x} ↦
    trackL D ord u ≤ c ∧ c ≤ trackR D ord u
  change S.card ≤ pd + 1
  by_cases hctail : 2 * D.numWires < c
  · have hemp : S = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro ⟨e | s, hu⟩ _ ⟨_, hleR⟩
      · cases hw : wireClass D e
        · rw [trackR_inOut hw] at hleR; omega
        · rw [trackR_inSp hw] at hleR; have := (ord e).isLt; omega
        · rw [trackR_spOut hw] at hleR; omega
        · exact absurd hw (isTrack_inl_iff.mp hu)
      · by_cases hms : isMultiSpider D s
        · rw [trackR_multi hms] at hleR
          obtain ⟨e₁, _, _, h1, _⟩ := isMultiSpider_iff.mp hms
          obtain ⟨e₂, _, hmax⟩ := exists_inc_eq_maxSlot (ord := ord) ⟨e₁, h1⟩
          have := spiderCopySlot_le (ord := ord) s e₂; omega
        · obtain ⟨e₀, he₀, _, huniq₀⟩ :=
            isDeg1SpSpider_iff.mp ((isTrack_inr_iff.mp hu).resolve_left hms)
          rw [trackR_deg1Sp he₀ huniq₀] at hleR; have := (ord e₀).isLt; omega
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · let tStar : Fin m :=
      if hc0 : c = 0 then ⟨0, hm⟩ else bagOf (ord.symm ⟨(c - 1) / 2, by omega⟩)
    let BagSet : Finset D.Node := Finset.univ.filter fun v ↦ v ∈ X tStar
    have hBag_card : BagSet.card ≤ pd + 1 := by
      have hsub : (BagSet : Set D.Node) ⊆ X tStar := fun v hv ↦ (Finset.mem_filter.mp hv).2
      have hnc := Set.ncard_le_ncard hsub (hPD.2 tStar).1
      rw [Set.ncard_coe_finset] at hnc; exact hnc.trans (hPD.2 tStar).2
    have htStar_le_of_lt : ∀ e : Fin D.numWires, c ≤ 2 * (ord e).1 → tStar ≤ bagOf e := by
      intro e hle
      by_cases hc0 : c = 0
      · simp only [tStar, hc0, ↓reduceDIte]; exact Fin.le_def.mpr (Nat.zero_le _)
      · simp only [tStar, hc0, ↓reduceDIte]
        have hq_lt : (c - 1) / 2 < (ord e).1 := by omega
        exact Fin.le_def.mpr (hord (ord.symm ⟨(c - 1) / 2, by omega⟩) e
          (Fin.lt_def.mpr (by simpa using hq_lt)))
    have hle_tStar_of_le : ∀ e : Fin D.numWires, 2 * (ord e).1 + 1 ≤ c → bagOf e ≤ tStar := by
      intro e hle
      have hc0 : c ≠ 0 := by omega
      simp only [tStar, hc0, ↓reduceDIte]
      have hq_ge : (ord e).1 ≤ (c - 1) / 2 := by omega
      rcases lt_or_eq_of_le hq_ge with hlt | heq
      · exact Fin.le_def.mpr (hord e (ord.symm ⟨(c - 1) / 2, by omega⟩)
          (Fin.lt_def.mpr (by simpa using hlt)))
      · have : e = ord.symm ⟨(c - 1) / 2, by omega⟩ :=
          ord.injective (Fin.ext (by simpa using heq))
        rw [this]
    have hmem_bag : ∀ {e : Fin D.numWires} {v : D.Node},
        (D.src e = v ∨ D.tgt e = v) → v ∈ X (bagOf e) := by
      intro e v hv
      rcases hv with h | h
      · rw [← h]; exact hbag_src e
      · rw [← h]; exact hbag_tgt e
    have hS_bag : ∀ u ∈ S, ∃ v : D.Node, v ∈ BagSet ∧
        (match u.1 with
         | .inl e => ((∃ i, v = .input i) ∨ (∃ o, v = .output o)) ∧ (D.src e = v ∨ D.tgt e = v)
         | .inr s => v = .spider s) := by
      intro ⟨x, hu⟩ hx
      have hlr := (Finset.mem_filter.mp hx).2
      cases x with
      | inl e =>
        cases hw : wireClass D e
        · obtain ⟨⟨i, hi⟩, ⟨o, ho⟩⟩ := wireClass_eq_inOut_iff.mp hw
          rcases le_total tStar (bagOf e) with hle' | hge'
          · refine ⟨.input i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Or.inl ⟨i, rfl⟩, hi⟩
            exact hPD.1.inter_subset_of_le (Fin.le_def.mpr (Nat.zero_le _)) hle'
              ⟨hI ((D.mem_inputNodes_iff _).mpr ⟨i, rfl⟩), hmem_bag hi⟩
          · refine ⟨.output o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Or.inr ⟨o, rfl⟩, ho⟩
            exact hPD.1.inter_subset_of_le hge' (Fin.le_def.mpr (Nat.le_sub_one_of_lt tStar.isLt))
              ⟨hmem_bag ho, hO ((D.mem_outputNodes_iff _).mpr ⟨o, rfl⟩)⟩
        · rw [trackR_inSp hw] at hlr
          obtain ⟨⟨i, hi⟩, _⟩ := wireClass_eq_inSp_iff.mp hw
          refine ⟨.input i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Or.inl ⟨i, rfl⟩, hi⟩
          exact hPD.1.inter_subset_of_le (Fin.le_def.mpr (Nat.zero_le _)) (htStar_le_of_lt e hlr.2)
            ⟨hI ((D.mem_inputNodes_iff _).mpr ⟨i, rfl⟩), hmem_bag hi⟩
        · rw [trackL_spOut hw] at hlr
          obtain ⟨⟨o, ho⟩, _⟩ := wireClass_eq_spOut_iff.mp hw
          refine ⟨.output o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Or.inr ⟨o, rfl⟩, ho⟩
          exact hPD.1.inter_subset_of_le (hle_tStar_of_le e hlr.1)
            (Fin.le_def.mpr (Nat.le_sub_one_of_lt tStar.isLt))
            ⟨hmem_bag ho, hO ((D.mem_outputNodes_iff _).mpr ⟨o, rfl⟩)⟩
        · exact absurd hw (isTrack_inl_iff.mp hu)
      | inr s =>
        refine ⟨.spider s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        by_cases hms : isMultiSpider D s
        · rw [trackL_multi hms, trackR_multi hms] at hlr
          obtain ⟨e₀, _, _, h0, _⟩ := isMultiSpider_iff.mp hms
          obtain ⟨e₁, hinc1, hmin1⟩ := exists_inc_eq_minSlot (ord := ord) ⟨e₀, h0⟩
          obtain ⟨e₂, hinc2, hmax2⟩ := exists_inc_eq_maxSlot (ord := ord) ⟨e₀, h0⟩
          have hb1 : bagOf e₁ ≤ tStar :=
            hle_tStar_of_le e₁ (by have := (spiderCopySlot_bounds (ord := ord) s e₁).1; omega)
          have hc0 : c ≠ 0 := by have := (spiderCopySlot_bounds (ord := ord) s e₁).1; omega
          have hq_le : (c - 1) / 2 ≤ (ord e₂).1 := by
            have := (spiderCopySlot_bounds (ord := ord) s e₂).2; omega
          have hb2 : tStar ≤ bagOf e₂ := by
            simp only [tStar, hc0, ↓reduceDIte]
            rcases lt_or_eq_of_le hq_le with hlt | heq
            · exact Fin.le_def.mpr (hord (ord.symm ⟨(c - 1) / 2, by omega⟩) e₂
                (Fin.lt_def.mpr (by simpa using hlt)))
            · have : e₂ = ord.symm ⟨(c - 1) / 2, by omega⟩ :=
                ord.injective (Fin.ext (by simpa using heq.symm))
              rw [this]
          exact hPD.1.inter_subset_of_le hb1 hb2
            ⟨hmem_bag (incSpider_iff.mp hinc1), hmem_bag (incSpider_iff.mp hinc2)⟩
        · obtain ⟨e₀, he₀, _, huniq₀⟩ :=
            isDeg1SpSpider_iff.mp ((isTrack_inr_iff.mp hu).resolve_left hms)
          rw [trackL_deg1Sp he₀ huniq₀, trackR_deg1Sp he₀ huniq₀] at hlr
          have hc0 : c ≠ 0 := by omega
          have ht_eq : tStar = bagOf e₀ := by
            simp only [tStar, hc0, ↓reduceDIte]
            congr 1; exact ord.injective (Fin.ext (by simp; omega))
          rw [ht_eq]; exact hmem_bag (incSpider_iff.mp he₀)
    have hcard_S : S.card ≤ BagSet.card := by
      by_cases hne : S.Nonempty
      · obtain ⟨u₀, hu₀⟩ := hne
        obtain ⟨v₀, _, _⟩ := hS_bag u₀ hu₀
        let fMap : {x // IsTrack D x} → D.Node := fun u ↦
          if h : u ∈ S then Classical.choose (hS_bag u h) else v₀
        refine Finset.card_le_card_of_injOn fMap ?_ ?_
        · intro u hu; have hm' : u ∈ S := Finset.mem_coe.mp hu
          simp only [fMap, hm', ↓reduceDIte, Finset.mem_coe]
          exact (Classical.choose_spec (hS_bag u hm')).1
        · intro ⟨x₁, hu₁⟩ hx₁ ⟨x₂, hu₂⟩ hx₂ heq
          have h1m : ⟨x₁, hu₁⟩ ∈ S := Finset.mem_coe.mp hx₁
          have h2m : ⟨x₂, hu₂⟩ ∈ S := Finset.mem_coe.mp hx₂
          simp only [fMap, h1m, h2m, ↓reduceDIte] at heq
          have h1 := (Classical.choose_spec (hS_bag ⟨x₁, hu₁⟩ h1m)).2
          have h2 := (Classical.choose_spec (hS_bag ⟨x₂, hu₂⟩ h2m)).2
          generalize Classical.choose (hS_bag ⟨x₁, hu₁⟩ h1m) = v₁ at h1 heq
          generalize Classical.choose (hS_bag ⟨x₂, hu₂⟩ h2m) = v₂ at h2 heq
          subst heq
          rcases x₁ with e₁ | s₁ <;> rcases x₂ with e₂ | s₂
          · rcases h2.1 with ⟨i, hi⟩ | ⟨o, ho⟩
            · have ha := h1.2; rw [hi] at ha; have hb := h2.2; rw [hi] at hb
              obtain ⟨_, _, huniq⟩ := D.input_deg_one i
              exact Subtype.ext (congrArg Sum.inl ((huniq e₁ ha).trans (huniq e₂ hb).symm))
            · have ha := h1.2; rw [ho] at ha; have hb := h2.2; rw [ho] at hb
              obtain ⟨_, _, huniq⟩ := D.output_deg_one o
              exact Subtype.ext (congrArg Sum.inl ((huniq e₁ ha).trans (huniq e₂ hb).symm))
          · rcases h1.1 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h2] at h <;> cases h
          · rcases h2.1 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h1] at h <;> cases h
          · exact Subtype.ext (congrArg Sum.inr (ZXNode.spider.inj (h1.symm.trans h2)))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    exact hcard_S.trans hBag_card

end TrackLoadBounds

/-! ### Theorem 7 (`main.tex:774-787`), Counterexample, and Non-Degenerate CNOT Witness -/

section TheoremSeven

/-- **Theorem 7 (General bound for arbitrary `|O|`, `main.tex:774-787`)**:
For any ZX-diagram `D` with no adjacent same-color spiders, there exist a fusion-equivalent
ZX-diagram `D'` and a quantum circuit `C'` realizing `D'` such that
`max D.pathwidth D.numOut ≤ C'.numQubits ≤ max (D.pathwidth + 1) D.numOut`. -/
theorem circuit_qubit_count_bounds_general (D : ZXDiagram) (hno : D.HasNoAdjacentSameColor) :
    ∃ (D' : ZXDiagram) (C' : ZXQuantumCircuit),
      IsFusionEquiv D' D ∧ CircuitRealizesZX C' D' ∧
      max D.pathwidth D.numOut ≤ C'.numQubits ∧
      C'.numQubits ≤ max (D.pathwidth + 1) D.numOut := by
  obtain ⟨f, hfix, hpw_f⟩ := exists_fixedEndbagsPathwidth_eq (G := D.signatureGraph)
    D.disjoint_inputNodes_outputNodes
  obtain ⟨ord, hord⟩ := exists_monotone_wireOrder (wireKey D f)
  have hpw_eq : pathwidthOfOrdering D.signatureGraph f = D.pathwidth := by
    rw [ZXDiagram.pathwidth_eq, hpw_f]
  have hIn_lt : D.numIn < max (D.pathwidth + 1) D.numOut := by
    have := numIn_le_pathwidth D; omega
  have hcov : ∀ c, trackLoad D ord c ≤ max (D.pathwidth + 1) D.numOut := fun c ↦ by
    simpa [hpw_eq] using trackLoad_le_of_ordering D f hfix ord hord c
  obtain ⟨D', C', heq, hreal, hQ⟩ :=
    exists_circuit_of_track_bound D ord (max (D.pathwidth + 1) D.numOut) hIn_lt hcov
  have hlb := circuit_qubit_count_lower_bound_of_equiv hno heq hreal
  exact ⟨D', C', heq, hreal, max_le hlb.1 hlb.2, hQ.le⟩

/-- **Theorem 7 (Symmetric fixed-endbags path-decomposition bound, `main.tex:588-597, 774-787`)**:
For every ZX-diagram `D` with no adjacent same-color spiders (and arbitrary `|I|, |O|`), there
exist a fusion-equivalent diagram `D'` and a quantum circuit `C'` realizing `D'` with
`D.pathwidth ≤ C'.numQubits ≤ D.pathDecompWidth + 1`. -/
theorem circuit_qubit_count_bounds_pathDecomp (D : ZXDiagram) (hno : D.HasNoAdjacentSameColor) :
    ∃ (D' : ZXDiagram) (C' : ZXQuantumCircuit),
      IsFusionEquiv D' D ∧ CircuitRealizesZX C' D' ∧
      D.pathwidth ≤ C'.numQubits ∧ C'.numQubits ≤ D.pathDecompWidth + 1 := by
  have hpd := (fixedEndbagsPathDecompWidth_le_iff (G := D.signatureGraph) (U := D.inputNodes)
    (W := D.outputNodes)).mp (le_refl (fixedEndbagsPathDecompWidth D.signatureGraph D.inputNodes
    D.outputNodes))
  obtain ⟨m, X, hm, hPD, hI, hO⟩ := hasFixedEndbagsPathDecompLe_iff.mp hpd
  obtain ⟨ord, hcov⟩ := trackLoad_le_of_pathDecomp D hm hPD hI hO
  have hIn_lt : D.numIn < D.pathDecompWidth + 1 := by
    rw [ZXDiagram.pathDecompWidth_eq]
    have := numIn_le_pathDecompWidth D hm hPD hI; omega
  have hcov' : ∀ c, trackLoad D ord c ≤ D.pathDecompWidth + 1 := by
    rw [ZXDiagram.pathDecompWidth_eq]; exact hcov
  obtain ⟨D', C', heq, hreal, hQ⟩ :=
    exists_circuit_of_track_bound D ord (D.pathDecompWidth + 1) hIn_lt hcov'
  have hlb := circuit_qubit_count_lower_bound_of_equiv hno heq hreal
  exact ⟨D', C', heq, hreal, hlb.1, hQ.le⟩

/-- **Theorem 7 (Sharp repair under `|O| ≤ pw(D) + 1`, `main.tex:774-787`)**:
Let `D` be a ZX-diagram with no adjacent same-color spiders and `D.numOut ≤ D.pathwidth + 1`.
Then there exist a fusion-equivalent ZX-diagram `D'` and a quantum circuit `C'` realizing `D'`
whose qubit count satisfies `D.pathwidth ≤ C'.numQubits ≤ D.pathwidth + 1`. -/
theorem circuit_qubit_count_bounds (D : ZXDiagram) (hno : D.HasNoAdjacentSameColor)
    (hOut : D.numOut ≤ D.pathwidth + 1) :
    ∃ (D' : ZXDiagram) (C' : ZXQuantumCircuit),
      IsFusionEquiv D' D ∧ CircuitRealizesZX C' D' ∧
      D.pathwidth ≤ C'.numQubits ∧ C'.numQubits ≤ D.pathwidth + 1 := by
  obtain ⟨D', C', heq, hreal, hlb, hub⟩ := circuit_qubit_count_bounds_general D hno
  exact ⟨D', C', heq, hreal, (le_max_left _ _).trans hlb, hub.trans (max_le le_rfl hOut)⟩

/-- **Theorem 7 (Balanced-boundary corollary)**:
Whenever `D` has no adjacent same-color spiders and `D.numOut ≤ D.numIn` (covering all unitary
quantum circuits), `D.numOut ≤ D.pathwidth` holds automatically, yielding
`D.pathwidth ≤ C'.numQubits ≤ D.pathwidth + 1`. -/
theorem circuit_qubit_count_bounds_balanced (D : ZXDiagram) (hno : D.HasNoAdjacentSameColor)
    (hbal : D.numOut ≤ D.numIn) :
    ∃ (D' : ZXDiagram) (C' : ZXQuantumCircuit),
      IsFusionEquiv D' D ∧ CircuitRealizesZX C' D' ∧
      D.pathwidth ≤ C'.numQubits ∧ C'.numQubits ≤ D.pathwidth + 1 :=
  circuit_qubit_count_bounds D hno (hbal.trans ((numIn_le_pathwidth D).trans (by omega)))

/-- **Case-1 counterexample to unrestricted Theorem 7 (`main.tex:774-778`)**:
For the 1-to-3 Z-spider `D = oneToKSpider 3`, `D.HasNoAdjacentSameColor` holds and
`D.pathwidth = 1`, yet every quantum circuit `C'` realizing any fusion-equivalent diagram `D'`
requires at least `3` qubits (`> 2 = D.pathwidth + 1`). -/
theorem circuit_qubit_count_counterexample :
    ∃ D : ZXDiagram,
      D.HasNoAdjacentSameColor ∧
      D.pathwidth = 1 ∧
      ∀ (D' : ZXDiagram) (C' : ZXQuantumCircuit),
        IsFusionEquiv D' D → CircuitRealizesZX C' D' → D.pathwidth + 1 < C'.numQubits := by
  refine ⟨oneToKSpider 3, oneToKSpider_hasNoAdjacentSameColor 3, oneToKSpider_pathwidth 3,
    fun D' C' heq hR ↦ ?_⟩
  have hlb := (circuit_qubit_count_lower_bound_of_equiv (oneToKSpider_hasNoAdjacentSameColor 3)
    heq hR).2
  have hOut := oneToKSpider_numOut 3
  rw [oneToKSpider_pathwidth 3]
  omega

/-- Concrete non-degenerate 2-qubit CNOT ZX-diagram (`2` inputs, `1` Z-spider, `1` X-spider,
`2` outputs, `5` regular wires; `main.tex:193, 257-260`). -/
def cnotZXDiagram : ZXDiagram where
  numIn := 2
  numSpiders := 2
  numOut := 2
  numWires := 5
  color := fun s ↦ if s.1 = 0 then .Z else .X
  phase := fun _ ↦ 0
  wireKind := fun _ ↦ .regular
  src := fun e ↦
    match e.1 with
    | 0 => .input ⟨0, by omega⟩
    | 1 => .input ⟨1, by omega⟩
    | 2 => .spider ⟨0, by omega⟩
    | 3 => .spider ⟨0, by omega⟩
    | _ => .spider ⟨1, by omega⟩
  tgt := fun e ↦
    match e.1 with
    | 0 => .spider ⟨0, by omega⟩
    | 1 => .spider ⟨1, by omega⟩
    | 2 => .spider ⟨1, by omega⟩
    | 3 => .output ⟨0, by omega⟩
    | _ => .output ⟨1, by omega⟩
  loopless := fun e ↦ by fin_cases e <;> simp
  input_deg_one := fun i ↦ by
    fin_cases i
    · refine ⟨⟨0, by omega⟩, Or.inl rfl, fun e he ↦ ?_⟩
      fin_cases e <;> simp_all
    · refine ⟨⟨1, by omega⟩, Or.inl rfl, fun e he ↦ ?_⟩
      fin_cases e <;> simp_all
  output_deg_one := fun o ↦ by
    fin_cases o
    · refine ⟨⟨3, by omega⟩, Or.inr rfl, fun e he ↦ ?_⟩
      fin_cases e <;> simp_all
    · refine ⟨⟨4, by omega⟩, Or.inr rfl, fun e he ↦ ?_⟩
      fin_cases e <;> simp_all
  no_in_in := fun e _ _ ⟨h1, h2⟩ ↦ by fin_cases e <;> simp_all
  no_out_out := fun e _ _ ⟨h1, h2⟩ ↦ by fin_cases e <;> simp_all

/-- `cnotZXDiagram` has no adjacent same-color spiders (its only spider-to-spider wire connects
the Z-spider `0` to the X-spider `1`). -/
theorem cnotZXDiagram_hasNoAdjacentSameColor : cnotZXDiagram.HasNoAdjacentSameColor := by
  rw [ZXDiagram.hasNoAdjacentSameColor_iff]
  intro e s₁ s₂ he _
  fin_cases e <;> simp only [cnotZXDiagram] at he
  · rcases he with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  · rcases he with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hs1 := ZXNode.spider.inj h1; have hs2 := ZXNode.spider.inj h2
      rw [← hs1, ← hs2]; decide
    · have hs1 := ZXNode.spider.inj h2; have hs2 := ZXNode.spider.inj h1
      rw [← hs1, ← hs2]; decide
  · rcases he with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
  · rcases he with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2

/-- The fixed-endbags pathwidth of `cnotZXDiagram` equals `2`. -/
theorem cnotZXDiagram_pathwidth : cnotZXDiagram.pathwidth = 2 := by
  classical
  apply le_antisymm
  · rw [ZXDiagram.pathwidth_eq,
      fixedEndbagsPathwidth_le_iff cnotZXDiagram.disjoint_inputNodes_outputNodes]
    let D := cnotZXDiagram
    have hIn2 : D.numIn = 2 := rfl
    have hSp2 : D.numSpiders = 2 := rfl
    have hOut2 : D.numOut = 2 := rfl
    let key : D.Node → ℕ := fun
      | .input i => i.1
      | .spider s => 2 + s.1
      | .output o => 4 + o.1
    have hkey_inj : Function.Injective key := by
      intro a b heq
      cases a <;> cases b <;> dsimp [key] at heq
      · exact congrArg ZXNode.input (Fin.ext heq)
      · exfalso; have : (‹Fin D.numIn›).1 < 2 := (‹Fin D.numIn›).isLt; omega
      · exfalso; have : (‹Fin D.numIn›).1 < 2 := (‹Fin D.numIn›).isLt; omega
      · exfalso; have : (‹Fin D.numIn›).1 < 2 := (‹Fin D.numIn›).isLt; omega
      · exact congrArg ZXNode.spider (Fin.ext (by omega))
      · exfalso; have : (‹Fin D.numSpiders›).1 < 2 := (‹Fin D.numSpiders›).isLt; omega
      · exfalso; have : (‹Fin D.numIn›).1 < 2 := (‹Fin D.numIn›).isLt; omega
      · exfalso; have : (‹Fin D.numSpiders›).1 < 2 := (‹Fin D.numSpiders›).isLt; omega
      · exact congrArg ZXNode.output (Fin.ext (by omega))
    obtain ⟨f, hf_mono⟩ := exists_vertexOrdering_monotone key
    have hf_lt : ∀ a b : D.Node, f a < f b ↔ key a < key b := by
      intro a b; constructor
      · intro hlt; by_contra hge
        rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
        · exact not_lt_of_gt hlt (hf_mono b a hgt)
        · exact lt_irrefl _ (hkey_inj heq ▸ hlt)
      · exact fun hlt ↦ hf_mono a b hlt
    have hf_le : ∀ a b : D.Node, f a ≤ f b ↔ key a ≤ key b := fun a b ↦ by
      rw [← not_lt, ← not_lt, hf_lt]
    refine ⟨f, isFixedEndbagsOrdering_iff.mpr ⟨?_, ?_, ?_⟩,
      pathwidthOfOrdering_le_iff.mpr fun v ↦ ?_⟩
    · intro u hu v hvI hvO
      obtain ⟨i, rfl⟩ := (D.mem_inputNodes_iff u).mp hu
      have hi : i.1 < 2 := i.isLt
      rw [hf_lt]; cases v with
      | input j => exact absurd ((D.mem_inputNodes_iff _).mpr ⟨j, rfl⟩) hvI
      | spider _ => dsimp [key]; omega
      | output o => exact absurd ((D.mem_outputNodes_iff _).mpr ⟨o, rfl⟩) hvO
    · intro v hvI hvO w hw
      obtain ⟨o, rfl⟩ := (D.mem_outputNodes_iff w).mp hw
      rw [hf_lt]; cases v with
      | input j => exact absurd ((D.mem_inputNodes_iff _).mpr ⟨j, rfl⟩) hvI
      | spider s => have hs : s.1 < 2 := s.isLt; dsimp [key]; omega
      | output o' => exact absurd ((D.mem_outputNodes_iff _).mpr ⟨o', rfl⟩) hvO
    · intro u hu w hw
      obtain ⟨i, rfl⟩ := (D.mem_inputNodes_iff u).mp hu
      obtain ⟨o, rfl⟩ := (D.mem_outputNodes_iff w).mp hw
      have hi : i.1 < 2 := i.isLt
      rw [hf_lt]; dsimp [key]; omega
    · rw [pathwidthAt_eq_card]
      let S := Finset.univ.filter fun u : D.Node ↦
        f u ≤ f v ∧ ∃ w : D.Node, f v < f w ∧ D.signatureGraph.Adj u w
      change S.card ≤ 2
      have hcard_le : ∀ (a b : D.Node), S ⊆ {a, b} → S.card ≤ 2 := fun a b hsub ↦
        (Finset.card_le_card hsub).trans Finset.card_le_two
      have hmem : ∀ {u : D.Node}, u ∈ S →
          key u ≤ key v ∧ ∃ w : D.Node, key v < key w ∧
            ∃ e : Fin 5, (D.src e = u ∧ D.tgt e = w) ∨ (D.src e = w ∧ D.tgt e = u) := by
        intro u hu
        obtain ⟨huv, w, hvw, hadj⟩ := (Finset.mem_filter.mp hu).2
        obtain ⟨e, he⟩ := (D.signatureGraph_adj_iff u w).mp hadj
        exact ⟨(hf_le u v).mp huv, w, (hf_lt v w).mp hvw, e, he⟩
      cases v with
      | input i =>
        refine hcard_le (.input ⟨0, by omega⟩) (.input ⟨1, by omega⟩) fun u hu ↦ ?_
        obtain ⟨huv, _⟩ := hmem hu
        have hi : i.1 < 2 := i.isLt
        cases u with
        | input j =>
          have hj : j.1 < 2 := j.isLt
          simp only [Finset.mem_insert, Finset.mem_singleton, ZXNode.input.injEq]
          by_cases hj0 : j.1 = 0
          · left; exact Fin.ext hj0
          · right; exact Fin.ext (show j.1 = 1 by omega)
        | spider _ => dsimp [key] at huv; omega
        | output _ => dsimp [key] at huv; omega
      | spider s =>
        have hs : s.1 < 2 := s.isLt
        by_cases hs0 : s.1 = 0
        · refine hcard_le (.input ⟨1, by omega⟩) (.spider s) fun u hu ↦ ?_
          obtain ⟨huv, w, hvw, e, he⟩ := hmem hu
          cases u with
          | input j =>
            have hj : j.1 < 2 := j.isLt
            by_cases hj0 : j.1 = 0
            · exfalso
              have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
              rw [hj_eq] at he
              fin_cases e <;> simp only [D, cnotZXDiagram] at he
              · rcases he with ⟨_, h2⟩ | ⟨_, h2⟩
                · rw [← h2] at hvw; dsimp [key] at hvw; omega
                · cases h2
              · rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
                · cases h1
                · cases h2
              · rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
                · cases h1
                · cases h2
              · rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
                · cases h1
                · cases h2
              · rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
                · cases h1
                · cases h2
            · simp only [Finset.mem_insert, Finset.mem_singleton, ZXNode.input.injEq]
              left; exact Fin.ext (show j.1 = 1 by omega)
          | spider s' =>
            have hs' : s'.1 < 2 := s'.isLt
            dsimp [key] at huv
            simp only [Finset.mem_insert, Finset.mem_singleton, ZXNode.spider.injEq]
            right; exact Fin.ext (by omega)
          | output _ => dsimp [key] at huv; omega
        · refine hcard_le (.spider ⟨0, by omega⟩) (.spider ⟨1, by omega⟩) fun u' hu' ↦ ?_
          obtain ⟨huv', w', hvw', e', he'⟩ := hmem hu'
          cases u' with
          | input _ =>
            exfalso
            fin_cases e' <;> simp only [D, cnotZXDiagram] at he'
            · rcases he' with ⟨_, h2⟩ | ⟨_, h2⟩
              · rw [← h2] at hvw'; dsimp [key] at hvw'; omega
              · cases h2
            · rcases he' with ⟨_, h2⟩ | ⟨_, h2⟩
              · rw [← h2] at hvw'; dsimp [key] at hvw'; omega
              · cases h2
            · rcases he' with ⟨h1, _⟩ | ⟨_, h2⟩
              · cases h1
              · cases h2
            · rcases he' with ⟨h1, _⟩ | ⟨_, h2⟩
              · cases h1
              · cases h2
            · rcases he' with ⟨h1, _⟩ | ⟨_, h2⟩
              · cases h1
              · cases h2
          | spider s' =>
            have hs' : s'.1 < 2 := s'.isLt
            simp only [Finset.mem_insert, Finset.mem_singleton, ZXNode.spider.injEq]
            by_cases h0 : s'.1 = 0
            · left; exact Fin.ext h0
            · right; exact Fin.ext (show s'.1 = 1 by omega)
          | output _ => dsimp [key] at huv'; omega
      | output o =>
        refine hcard_le (.spider ⟨0, by omega⟩) (.spider ⟨1, by omega⟩) fun u hu ↦ ?_
        obtain ⟨_, w, hvw, e, he⟩ := hmem hu
        cases u with
        | input _ =>
          exfalso
          fin_cases e <;> simp only [D, cnotZXDiagram] at he
          · rcases he with ⟨_, h2⟩ | ⟨_, h2⟩
            · rw [← h2] at hvw; dsimp [key] at hvw; omega
            · cases h2
          · rcases he with ⟨_, h2⟩ | ⟨_, h2⟩
            · rw [← h2] at hvw; dsimp [key] at hvw; omega
            · cases h2
          · rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
            · cases h1
            · cases h2
          · rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
            · cases h1
            · cases h2
          · rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
            · cases h1
            · cases h2
        | spider s' =>
          have hs' : s'.1 < 2 := s'.isLt
          simp only [Finset.mem_insert, Finset.mem_singleton, ZXNode.spider.injEq]
          by_cases h0 : s'.1 = 0
          · left; exact Fin.ext h0
          · right; exact Fin.ext (show s'.1 = 1 by omega)
        | output _ =>
          exfalso
          fin_cases e <;> simp only [D, cnotZXDiagram] at he
          · rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
            · cases h1
            · cases h2
          · rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
            · cases h1
            · cases h2
          · rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
            · cases h1
            · cases h2
          · rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
            · cases h1
            · rw [← h1] at hvw; dsimp [key] at hvw; omega
          · rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
            · cases h1
            · rw [← h1] at hvw; dsimp [key] at hvw; omega
  · have h := numIn_le_pathwidth cnotZXDiagram
    simpa [cnotZXDiagram] using h

/-- Joint-hypothesis non-vacuity witness for Theorems 4, 5, and 7 on the non-degenerate 2-qubit
CNOT ZX-diagram (`pathwidth = 2`, balanced `|I| = |O| = 2`, `HasNoAdjacentSameColor`). -/
theorem cnotZXDiagram_theorem7_witness :
    cnotZXDiagram.HasNoAdjacentSameColor ∧
    cnotZXDiagram.pathwidth = 2 ∧
    cnotZXDiagram.numOut ≤ cnotZXDiagram.numIn ∧
    ∃ (D' : ZXDiagram) (C' : ZXQuantumCircuit),
      IsFusionEquiv D' cnotZXDiagram ∧ CircuitRealizesZX C' D' ∧
      2 ≤ C'.numQubits ∧ C'.numQubits ≤ 3 := by
  have hno := cnotZXDiagram_hasNoAdjacentSameColor
  have hpw := cnotZXDiagram_pathwidth
  have hbal : cnotZXDiagram.numOut ≤ cnotZXDiagram.numIn := le_rfl
  obtain ⟨D', C', heq, hreal, hlb, hub⟩ :=
    circuit_qubit_count_bounds_balanced cnotZXDiagram hno hbal
  rw [hpw] at hlb hub
  exact ⟨hno, hpw, hbal, D', C', heq, hreal, hlb, hub⟩

end TheoremSeven

end Papers.arxiv_2407_10171
