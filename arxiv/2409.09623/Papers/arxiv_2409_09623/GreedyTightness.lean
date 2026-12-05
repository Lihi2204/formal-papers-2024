module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Multi-Slot Tag Assignment Problem in Billboard Advertisement", arXiv:2409.09623,
   https://arxiv.org/abs/2409.09623. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09623.GreedyAlgorithm

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness, Pseudocode Counterexample, and Non-Vacuity for CEG (`Algo:1`, `TH2`)

This module supplies concrete witnesses and counterexamples complementing
`Papers.arxiv_2409_09623.GreedyAlgorithm` for `arXiv:2409.09623`:

- `literal_algo1_multizone_infeasible`: concrete 2-zone counterexample showing that the literal
  pseudocode of Algorithm 1 (`main.tex:254-266`) accepts an infeasible tag when one zone succeeds
  and another fails.
- `tightInstance` and `ceg_approx_tight`: exact tightness of the `(p + 1)` approximation ratio
  (`main.tex:200`) for every `p ≥ 1`.
- `nonvacuityInstance` and `ceg_nonvacuity`: unconditional non-degenerate multi-zone, multi-tag,
  fractional-probability joint non-vacuity witness for `IsCEGOutput` and `ceg_approx_guarantee`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2409_09623

/-! ### Counterexample to Literal Multi-Zone Feasibility Bug (`main.tex:254-266`) -/

/-- Counterexample to the literal multi-zone loop of Algorithm 1 (`main.tex:254-266`):
when zone `0` is feasible (yielding nonempty `R₀ = {0}`) and zone `1` is infeasible (yielding
`R₁ = ∅`), their union `R' = R₀ ∪ R₁ = {0}` is nonempty—so Line 11 assigns it finite cost instead
of `+∞`—even though zone `1`'s influence demand is violated. -/
theorem literal_algo1_multizone_infeasible :
    ∃ (inst : MSTAInstance ℕ ℕ ℕ ℕ) (R : ℕ → Finset ℕ),
      (0 : ℕ) ∈ inst.tags ∧
      (∀ z ∈ inst.zones,
        (inst.demand 0 z ≤ inst.zonalInfluence z (inst.zoneSlots z) →
          ZoneFeasible inst inst.slots 0 z (R z)) ∧
        (¬ inst.demand 0 z ≤ inst.zonalInfluence z (inst.zoneSlots z) → R z = ∅)) ∧
      (inst.zones.biUnion R).Nonempty ∧
      ¬ TagFeasible inst inst.slots 0 (inst.zones.biUnion R) := by
  let inst : MSTAInstance ℕ ℕ ℕ ℕ := {
    slots := {0, 1}
    tags := {0}
    zones := {0, 1}
    zoneOf := fun s ↦ s
    zoneTrajs := fun z ↦ {z}
    prob := fun s τ ↦ if s = 0 ∧ τ = 0 then 1 else if s = 1 ∧ τ = 1 then 1 / 2 else 0
    cost := fun _ _ ↦ 1
    demand := fun _ z ↦ if z = 0 then 1 / 2 else 1
    budget := 2
    slot_zone_mem := fun _ hs ↦ hs
    prob_nonneg := fun s τ ↦ by split_ifs <;> norm_num
    prob_le_one := fun s τ ↦ by split_ifs <;> norm_num
    cost_nonneg := fun _ _ ↦ by norm_num
    demand_nonneg := fun _ z ↦ by split_ifs <;> norm_num
    budget_nonneg := by norm_num
  }
  have hz0 : inst.zoneSlots 0 = {0} := by
    ext s; rw [MSTAInstance.mem_zoneSlots]
    simp only [inst, Finset.mem_insert, Finset.mem_singleton]; omega
  have hz1 : inst.zoneSlots 1 = {1} := by
    ext s; rw [MSTAInstance.mem_zoneSlots]
    simp only [inst, Finset.mem_insert, Finset.mem_singleton]; omega
  have hinf0 : inst.zonalInfluence 0 {0} = 1 := by
    have hm : (0 : ℕ) ∈ inst.zoneSlots 0 := by rw [hz0]; exact Finset.mem_singleton_self 0
    rw [inst.zonalInfluence_singleton_of_mem hm]
    simp [inst]
  have hinf1 : inst.zonalInfluence 1 {1} = 1 / 2 := by
    have hm : (1 : ℕ) ∈ inst.zoneSlots 1 := by rw [hz1]; exact Finset.mem_singleton_self 1
    rw [inst.zonalInfluence_singleton_of_mem hm]
    simp [inst]
  refine ⟨inst, fun z ↦ if z = 0 then {0} else ∅, by decide, ?_, ?_, ?_⟩
  · intro z hz
    simp only [inst, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · constructor
      · intro _
        rw [zoneFeasible_iff]
        refine ⟨?_, ?_⟩
        · rw [hz0]; decide
        · simp only [↓reduceIte, hinf0]
          simp only [inst]
          norm_num
      · intro hnot
        exfalso
        apply hnot
        rw [hz0, hinf0]
        simp only [inst]
        norm_num
    · constructor
      · intro hfeas
        exfalso
        rw [hz1, hinf1] at hfeas
        simp only [inst] at hfeas
        norm_num at hfeas
      · intro _
        simp
  · have hunion : inst.zones.biUnion (fun z ↦ if z = 0 then ({0} : Finset ℕ) else ∅) = {0} := by
      decide
    rw [hunion]
    exact Finset.singleton_nonempty 0
  · intro htag
    have hunion : inst.zones.biUnion (fun z ↦ if z = 0 then ({0} : Finset ℕ) else ∅) = {0} := by
      decide
    have hsat := htag.zonal_ge (z := 1) (by decide)
    rw [hunion] at hsat
    have hzero : inst.zonalInfluence 1 {0} = 0 := by
      apply inst.zonalInfluence_eq_zero_of_disjoint
      rw [hz1]; decide
    rw [hzero] at hsat
    simp only [inst] at hsat
    norm_num at hsat

/-! ### Tightness of the `(P* + 1)` Approximation Ratio (`main.tex:200`) -/

/-- Family of MSTA instances indexed by `p ≥ 1` witnessing exact tightness of the `(p + 1)`
approximation ratio of Cost-Effective Greedy (`main.tex:200`):
- Slots `{0, ..., p}` in a single zone `0`, with `p` trajectories `{0, ..., p - 1}`;
- Slot `s < p` covers only trajectory `s`, whereas slot `p` covers all `p` trajectories;
- Tag `0` demands influence `p` (cost `1` per slot `s < p`, cost `p + 1` for slot `p`);
- Tags `r ∈ {1, ..., p}` demand influence `1` (cost `p + 1` on slot `r - 1`, prohibitive cost
  `(p + 1)^2 + 1` on every other slot);
- Budget `B = (p + 1)^2`. -/
def tightInstance (p : ℕ) : MSTAInstance ℕ ℕ ℕ ℕ where
  slots := Finset.range (p + 1)
  tags := Finset.range (p + 1)
  zones := {0}
  zoneOf := fun _ ↦ 0
  zoneTrajs := fun _ ↦ Finset.range p
  prob := fun s τ ↦ if s = p ∨ s = τ then 1 else 0
  cost := fun s t ↦
    if t = 0 then (if s < p then 1 else ((p + 1 : ℕ) : ℝ))
    else (if s + 1 = t then ((p + 1 : ℕ) : ℝ) else (((p + 1) ^ 2 + 1 : ℕ) : ℝ))
  demand := fun t _ ↦ if t = 0 then (p : ℝ) else 1
  budget := (((p + 1) ^ 2 : ℕ) : ℝ)
  slot_zone_mem := fun _ _ ↦ Finset.mem_singleton_self 0
  prob_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
  prob_le_one := fun _ _ ↦ by split_ifs <;> norm_num
  cost_nonneg := fun _ _ ↦ by split_ifs <;> positivity
  demand_nonneg := fun _ _ ↦ by split_ifs <;> positivity
  budget_nonneg := by positivity

private lemma tightInstance_zoneSlots (p : ℕ) :
    (tightInstance p).zoneSlots 0 = Finset.range (p + 1) := by
  ext s
  rw [MSTAInstance.mem_zoneSlots]
  simp [tightInstance]

private lemma tightInstance_inf_eq (p : ℕ) {S : Finset ℕ} (hS : S ⊆ Finset.range (p + 1)) :
    (tightInstance p).zonalInfluence 0 S =
      ((Finset.range p).filter fun τ ↦ ∃ s ∈ S, s = p ∨ s = τ).card := by
  have hsub : S ⊆ (tightInstance p).zoneSlots 0 := by rwa [tightInstance_zoneSlots]
  rw [(tightInstance p).zonalInfluence_eq_influence_of_subset hsub]
  have hzo : ∀ s τ, (tightInstance p).prob s τ = 0 ∨ (tightInstance p).prob s τ = 1 := by
    intro s τ; simp only [tightInstance]; split_ifs <;> simp
  rw [influence_eq_card_covered_of_zero_one hzo]
  have hfilt :
      ((tightInstance p).zoneTrajs 0).filter (fun τ ↦ ∃ s ∈ S, (tightInstance p).prob s τ = 1) =
        (Finset.range p).filter (fun τ ↦ ∃ s ∈ S, s = p ∨ s = τ) := by
    ext τ
    simp only [Finset.mem_filter]
    constructor
    · intro ⟨hτ, s, hs, h1⟩
      refine ⟨hτ, s, hs, ?_⟩
      simp only [tightInstance] at h1
      by_contra hnot
      simp [hnot] at h1
    · intro ⟨hτ, s, hs, hcond⟩
      refine ⟨hτ, s, hs, ?_⟩
      simp [tightInstance, hcond]
  rw [hfilt]

/-- Exact tightness of Theorem 2 (`main.tex:200`): for every `p ≥ 1`, `tightInstance p` has a
valid CEG output `Y` with `maxAllocatedSlots Y = p`, `Y.length = 1`, and
`optHandledCount (tightInstance p) = p + 1 = (maxAllocatedSlots Y + 1) * Y.length`. -/
theorem ceg_approx_tight {p : ℕ} (hp : 1 ≤ p) :
    ∃ Y : List (ℕ × Finset ℕ),
      IsCEGOutput (tightInstance p) Y ∧
      maxAllocatedSlots Y = p ∧
      Y.length = 1 ∧
      optHandledCount (tightInstance p) = (maxAllocatedSlots Y + 1) * Y.length := by
  let Y : List (ℕ × Finset ℕ) := [(0, Finset.range p)]
  have hcost0_range : (tightInstance p).allocCost 0 (Finset.range p) = (p : ℝ) := by
    have hfilt : (tightInstance p).allocCost 0 (Finset.range p) =
        ∑ _s ∈ Finset.range p, (1 : ℝ) := by
      have h1 : (tightInstance p).allocCost 0 (Finset.range p) =
          (tightInstance p).allocCost 0 ((Finset.range p).filter fun _ ↦ True) := by
        simp
      rw [h1, (tightInstance p).allocCost_filter]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hlt : s < p := Finset.mem_range.mp hs
      simp [tightInstance, hlt]
    rw [hfilt]
    simp
  have hinf0_range : (tightInstance p).zonalInfluence 0 (Finset.range p) = (p : ℝ) := by
    rw [tightInstance_inf_eq p (Finset.range_mono (Nat.le_succ p))]
    have hfilt : ((Finset.range p).filter fun τ ↦ ∃ s ∈ Finset.range p, s = p ∨ s = τ) =
        Finset.range p := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      intro hτ
      exact ⟨τ, hτ, Or.inr rfl⟩
    rw [hfilt, Finset.card_range]
  have hY : IsCEGOutput (tightInstance p) Y := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by simp [Y] at hj; omega
      subst hj0
      rw [prefixUsedTags_zero, Finset.sdiff_empty]
      simp only [Y, List.getElem_cons_zero, tightInstance, Finset.mem_range]
      omega
    · intro j hj
      have hj0 : j = 0 := by simp [Y] at hj; omega
      subst hj0
      rw [prefixUsedSlots_zero, Finset.sdiff_empty, tagFeasible_iff]
      refine ⟨Finset.range_mono (Nat.le_succ p), fun z hz ↦ ?_⟩
      have hz0 : z = 0 := Finset.mem_singleton.mp hz
      subst hz0
      simp only [Y, List.getElem_cons_zero, hinf0_range]
      simp [tightInstance]
    · intro j hj t' ht' S' hS'
      have hj0 : j = 0 := by simp [Y] at hj; omega
      subst hj0
      rw [prefixUsedSlots_zero, Finset.sdiff_empty] at hS'
      simp only [Y, List.getElem_cons_zero, hcost0_range]
      by_cases ht0 : t' = 0
      · subst ht0
        have hinf := hS'.zonal_ge (Finset.mem_singleton_self 0)
        rw [tightInstance_inf_eq p hS'.subset] at hinf
        simp only [tightInstance, ↓reduceIte] at hinf
        by_cases hpS : p ∈ S'
        · have hle : (tightInstance p).allocCost 0 {p} ≤ (tightInstance p).allocCost 0 S' :=
            (tightInstance p).allocCost_mono 0 (Finset.singleton_subset_iff.mpr hpS)
          rw [(tightInstance p).allocCost_singleton] at hle
          have hcostp : (tightInstance p).cost p 0 = ((p + 1 : ℕ) : ℝ) := by
            simp [tightInstance]
          rw [hcostp] at hle
          have hp_lt : (p : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ p
          linarith
        · have hsub : Finset.range p ⊆ S' := by
            have hcard : p ≤ ((Finset.range p).filter fun τ ↦ ∃ s ∈ S', s = p ∨ s = τ).card := by
              exact_mod_cast hinf
            have hfilt_eq :
                ((Finset.range p).filter fun τ ↦ ∃ s ∈ S', s = p ∨ s = τ) = Finset.range p :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa using hcard)
            intro τ hτ
            rw [← hfilt_eq, Finset.mem_filter] at hτ
            obtain ⟨s, hsS, rfl | rfl⟩ := hτ.2
            · exact False.elim (hpS hsS)
            · exact hsS
          have hle := (tightInstance p).allocCost_mono 0 hsub
          linarith [hcost0_range]
      · have hne : S'.Nonempty := by
          by_contra hempS
          rw [Finset.not_nonempty_iff_eq_empty] at hempS
          have hinf := hS'.zonal_ge (Finset.mem_singleton_self 0)
          rw [hempS, (tightInstance p).zonalInfluence_empty] at hinf
          simp only [tightInstance, ht0, ↓reduceIte] at hinf
          linarith
        obtain ⟨s, hsS⟩ := hne
        have hle : (tightInstance p).cost s t' ≤ (tightInstance p).allocCost t' S' := by
          rw [← (tightInstance p).allocCost_singleton]
          exact (tightInstance p).allocCost_mono t' (Finset.singleton_subset_iff.mpr hsS)
        have hcost_ge : ((p + 1 : ℕ) : ℝ) ≤ (tightInstance p).cost s t' := by
          simp only [tightInstance, ht0, ↓reduceIte]
          split_ifs
          · exact le_rfl
          · have hnat : p + 1 ≤ (p + 1) ^ 2 + 1 := by nlinarith
            exact_mod_cast hnat
        have hcast : (p : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ p
        linarith
    · intro j hj
      have hj0 : j = 0 := by simp [Y] at hj; omega
      subst hj0
      rw [prefixSpent_zero, zero_add]
      simp only [Y, List.getElem_cons_zero, hcost0_range]
      have hbud : (tightInstance p).budget = (((p + 1) ^ 2 : ℕ) : ℝ) := rfl
      rw [hbud]
      have hnat : p ≤ (p + 1) ^ 2 := by nlinarith
      exact_mod_cast hnat
    · intro t' ht' S' hS'
      have husedTag : prefixUsedTags Y Y.length = {0} := by
        ext t
        rw [mem_prefixUsedTags, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨i, hi⟩, _, rfl⟩
          have hi0 : i = 0 := by simp [Y] at hi; omega
          subst hi0; rfl
        · rintro rfl
          exact ⟨⟨0, by simp [Y]⟩, by simp [Y], rfl⟩
      have husedSlot : prefixUsedSlots Y Y.length = Finset.range p := by
        ext s
        rw [mem_prefixUsedSlots]
        constructor
        · rintro ⟨⟨i, hi⟩, _, hs⟩
          have hi0 : i = 0 := by simp [Y] at hi; omega
          subst hi0; exact hs
        · intro hs
          exact ⟨⟨0, by simp [Y]⟩, by simp [Y], hs⟩
      rw [husedTag, Finset.mem_sdiff, Finset.mem_singleton] at ht'
      rw [husedSlot] at hS'
      have ht0 : t' ≠ 0 := ht'.2
      have hne : S'.Nonempty := by
        by_contra hempS
        rw [Finset.not_nonempty_iff_eq_empty] at hempS
        have hinf := hS'.zonal_ge (Finset.mem_singleton_self 0)
        rw [hempS, (tightInstance p).zonalInfluence_empty] at hinf
        simp only [tightInstance, ht0, ↓reduceIte] at hinf
        linarith
      obtain ⟨s, hsS⟩ := hne
      have hsDiff := hS'.subset hsS
      rw [Finset.mem_sdiff] at hsDiff
      have hsEqP : s = p := by
        have h1 : s < p + 1 := Finset.mem_range.mp hsDiff.1
        have h2 : ¬ s < p := by simpa [Finset.mem_range] using hsDiff.2
        omega
      have htLt : t' < p + 1 := Finset.mem_range.mp ht'.1
      have hneEq : s + 1 ≠ t' := by omega
      have hle : (tightInstance p).cost s t' ≤ (tightInstance p).allocCost t' S' := by
        rw [← (tightInstance p).allocCost_singleton]
        exact (tightInstance p).allocCost_mono t' (Finset.singleton_subset_iff.mpr hsS)
      have hcost_eq : (tightInstance p).cost s t' = (((p + 1) ^ 2 + 1 : ℕ) : ℝ) := by
        simp [tightInstance, ht0, hneEq]
      have hspent : prefixSpent (tightInstance p) Y Y.length = (p : ℝ) := by
        rw [prefixSpent_full_eq_sum]
        have huniv : (Finset.univ : Finset (Fin Y.length)) = {⟨0, by simp [Y]⟩} := by
          ext ⟨i, hi⟩
          simp only [Finset.mem_univ, Finset.mem_singleton, Fin.mk.injEq, true_iff]
          simp [Y] at hi; omega
        rw [huniv, Finset.sum_singleton]
        exact hcost0_range
      rw [hspent]
      have hbud : (tightInstance p).budget = (((p + 1) ^ 2 : ℕ) : ℝ) := rfl
      rw [hbud]
      have hlt : (((p + 1) ^ 2 : ℕ) : ℝ) < (p : ℝ) + (((p + 1) ^ 2 + 1 : ℕ) : ℝ) := by
        have hnat : (p + 1) ^ 2 < p + ((p + 1) ^ 2 + 1) := by omega
        exact_mod_cast hnat
      linarith
  have hmax : maxAllocatedSlots Y = p := by
    apply le_antisymm
    · rw [maxAllocatedSlots_le_iff]
      intro q hq
      simp only [Y, List.mem_singleton] at hq
      subst hq
      simp
    · have hmem : ((0, Finset.range p) : ℕ × Finset ℕ) ∈ Y := List.mem_singleton_self _
      simpa using card_le_maxAllocatedSlots hmem
  have hopt : optHandledCount (tightInstance p) = p + 1 := by
    apply le_antisymm
    · exact (optHandledCount_le_tags (tightInstance p)).trans (by simp [tightInstance])
    · rw [le_optHandledCount_iff]
      refine ⟨{
        handled := Finset.range (p + 1)
        assigned := fun t ↦
          if t = 0 then {p} else if t < p + 1 then {t - 1} else ∅
        handled_subset := Finset.Subset.refl _
        assigned_subset := by
          intro t ht
          have hlt : t < p + 1 := Finset.mem_range.mp ht
          split_ifs with h0
          · exact Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (Nat.lt_succ_self p))
          · exact Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))
        assigned_empty_of_not_mem := by
          intro t ht
          have hge : ¬ t < p + 1 := by simpa [Finset.mem_range] using ht
          have h0 : t ≠ 0 := by omega
          simp [h0, hge]
        pairwise_disjoint := by
          intro t₁ ht₁ t₂ ht₂ hne
          have h₁ : t₁ < p + 1 := Finset.mem_range.mp ht₁
          have h₂ : t₂ < p + 1 := Finset.mem_range.mp ht₂
          rw [Function.onFun]
          split_ifs with h01 h02
          · exact False.elim (hne (h01.trans h02.symm))
          · exact Finset.disjoint_singleton.mpr (by omega)
          · exact Finset.disjoint_singleton.mpr (by omega)
          · exact Finset.disjoint_singleton.mpr (by omega)
        zonal_satisfied := by
          intro t ht z hz
          have hz0 : z = 0 := Finset.mem_singleton.mp hz
          subst hz0
          have hlt : t < p + 1 := Finset.mem_range.mp ht
          split_ifs with h0
          · subst h0
            rw [tightInstance_inf_eq p
              (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (Nat.lt_succ_self p)))]
            have hfilt : ((Finset.range p).filter fun τ ↦
                ∃ s ∈ ({p} : Finset ℕ), s = p ∨ s = τ) = Finset.range p := by
              ext τ
              simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_range,
                and_iff_left_iff_imp]
              intro _; exact ⟨p, rfl, Or.inl rfl⟩
            rw [hfilt, Finset.card_range]
            simp [tightInstance]
          · rw [tightInstance_inf_eq p
              (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega)))]
            have hmem : t - 1 ∈ (Finset.range p).filter
                (fun τ ↦ ∃ s ∈ ({t - 1} : Finset ℕ), s = p ∨ s = τ) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                ⟨t - 1, Finset.mem_singleton_self _, Or.inr rfl⟩⟩
            have hge1 : 1 ≤ ((Finset.range p).filter
                (fun τ ↦ ∃ s ∈ ({t - 1} : Finset ℕ), s = p ∨ s = τ)).card :=
              Finset.card_pos.mpr ⟨t - 1, hmem⟩
            simp only [tightInstance, h0, ↓reduceIte]
            exact_mod_cast hge1
        budget_satisfied := by
          have hsum :
              ∑ t ∈ Finset.range (p + 1),
                  (tightInstance p).allocCost t
                    (if t = 0 then {p} else if t < p + 1 then {t - 1} else ∅) =
                ∑ _t ∈ Finset.range (p + 1), ((p + 1 : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have hlt : t < p + 1 := Finset.mem_range.mp ht
            split_ifs with h0
            · subst h0
              rw [(tightInstance p).allocCost_singleton]
              simp [tightInstance]
            · rw [(tightInstance p).allocCost_singleton]
              have hsub : t - 1 + 1 = t := by omega
              simp [tightInstance, h0, hsub]
          rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          simp only [tightInstance, Nat.cast_pow]
          ring_nf
          exact le_rfl
      }, by simp⟩
  exact ⟨Y, hY, hmax, rfl, by rw [hopt, hmax]; simp [Y]⟩

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witness -/

/-- A concrete non-degenerate multi-zone, multi-tag, fractional-probability MSTA instance
(`3` tags, `2` zones, `4` slots, fractional probabilities `1/2`, `3/4`) witnessing that
`IsCEGOutput` and `ceg_approx_guarantee` are jointly inhabited on genuine intended-domain data. -/
noncomputable def nonvacuityInstance : MSTAInstance ℕ ℕ ℕ ℕ where
  slots := {0, 1, 2, 3}
  tags := {0, 1, 2}
  zones := {0, 1}
  zoneOf := fun s ↦ if s < 2 then 0 else 1
  zoneTrajs := fun z ↦ if z = 0 then {0, 1} else {2, 3}
  prob := fun s τ ↦
    if s < 2 ∧ τ < 2 then 1 / 2
    else if 2 ≤ s ∧ 2 ≤ τ then 3 / 4
    else 0
  cost := fun _ t ↦ if t = 0 then 1 else if t = 1 then 2 else 10
  demand := fun _ z ↦ if z = 0 then 1 else 3 / 2
  budget := 7
  slot_zone_mem := fun s _ ↦ by split_ifs <;> decide
  prob_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
  prob_le_one := fun _ _ ↦ by split_ifs <;> norm_num
  cost_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
  demand_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
  budget_nonneg := by norm_num

/-- Unconditional non-vacuity witness for `IsCEGOutput` and `ceg_approx_guarantee`: on the
3-tag, 2-zone, 4-slot fractional-probability instance `nonvacuityInstance`, there exists a valid
CEG output handling at least `2` tags (and `optHandledCount ≥ 2`), with each tag using `2` slots. -/
theorem ceg_nonvacuity :
    ∃ Y : List (ℕ × Finset ℕ),
      IsCEGOutput nonvacuityInstance Y ∧
      2 ≤ Y.length ∧
      2 ≤ optHandledCount nonvacuityInstance := by
  have hz0 : nonvacuityInstance.zoneSlots 0 = {0, 1} := by
    ext s; rw [MSTAInstance.mem_zoneSlots]
    by_cases hs : s < 2 <;> simp [nonvacuityInstance, hs] <;> omega
  have hz1 : nonvacuityInstance.zoneSlots 1 = {2, 3} := by
    ext s; rw [MSTAInstance.mem_zoneSlots]
    by_cases hs : s < 2 <;> simp [nonvacuityInstance, hs] <;> omega
  have hinf0 : ∀ s ∈ ({0, 1} : Finset ℕ), nonvacuityInstance.zonalInfluence 0 {s} = 1 := by
    intro s hs
    have hm : s ∈ nonvacuityInstance.zoneSlots 0 := by rw [hz0]; exact hs
    rw [nonvacuityInstance.zonalInfluence_singleton_of_mem hm]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> (simp only [nonvacuityInstance]; norm_num)
  have hinf1 : ∀ s ∈ ({2, 3} : Finset ℕ), nonvacuityInstance.zonalInfluence 1 {s} = 3 / 2 := by
    intro s hs
    have hm : s ∈ nonvacuityInstance.zoneSlots 1 := by rw [hz1]; exact hs
    rw [nonvacuityInstance.zonalInfluence_singleton_of_mem hm]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> (simp only [nonvacuityInstance]; norm_num)
  -- Helper: any tag-feasible slot set needs at least 1 slot in `{0, 1}` and 1 slot in `{2, 3}`.
  have hcard_ge2 : ∀ t S, TagFeasible nonvacuityInstance nonvacuityInstance.slots t S →
      2 ≤ S.card := by
    intro t S hS
    have h0 : (S ∩ {0, 1}).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hdisj : Disjoint S (nonvacuityInstance.zoneSlots 0) := by
        rw [hz0, Finset.disjoint_iff_inter_eq_empty]; exact hemp
      have hinf := hS.zonal_ge (by decide : (0 : ℕ) ∈ nonvacuityInstance.zones)
      rw [nonvacuityInstance.zonalInfluence_eq_zero_of_disjoint hdisj] at hinf
      simp only [nonvacuityInstance] at hinf; norm_num at hinf
    have h1 : (S ∩ {2, 3}).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hdisj : Disjoint S (nonvacuityInstance.zoneSlots 1) := by
        rw [hz1, Finset.disjoint_iff_inter_eq_empty]; exact hemp
      have hinf := hS.zonal_ge (by decide : (1 : ℕ) ∈ nonvacuityInstance.zones)
      rw [nonvacuityInstance.zonalInfluence_eq_zero_of_disjoint hdisj] at hinf
      simp only [nonvacuityInstance] at hinf; norm_num at hinf
    obtain ⟨s0, hs0⟩ := h0; obtain ⟨s1, hs1⟩ := h1
    rw [Finset.mem_inter] at hs0 hs1
    have hne : s0 ≠ s1 := by
      have a := hs0.2; have b := hs1.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at a b; omega
    have hsub : ({s0, s1} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hs0.1; exact hs1.1]
    calc
      2 = ({s0, s1} : Finset ℕ).card := (Finset.card_pair hne).symm
      _ ≤ S.card := Finset.card_le_card hsub
  -- Helper: cost of `S` for tag `t` equals `card S * unitCost t`.
  have hcost_eq : ∀ t S, nonvacuityInstance.allocCost t S =
      (S.card : ℝ) * (if t = 0 then 1 else if t = 1 then 2 else 10) := by
    intro t S
    have h1 : nonvacuityInstance.allocCost t S =
        nonvacuityInstance.allocCost t (S.filter fun _ ↦ True) := by simp
    rw [h1, nonvacuityInstance.allocCost_filter]
    simp [nonvacuityInstance]
  -- Directly exhibit the concrete 2-round CEG trace `Y = [(0, {0, 2}), (1, {1, 3})]`.
  let Y : List (ℕ × Finset ℕ) := [(0, {0, 2}), (1, {1, 3})]
  have hfeas02 : ∀ t, TagFeasible nonvacuityInstance nonvacuityInstance.slots t {0, 2} := by
    intro t
    rw [tagFeasible_iff]
    refine ⟨by decide, fun z hz ↦ ?_⟩
    simp only [nonvacuityInstance, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · have hm := nonvacuityInstance.zonalInfluence_monotone 0
        (show ({0} : Finset ℕ) ⊆ {0, 2} by decide)
      rw [hinf0 0 (by decide)] at hm; simpa [nonvacuityInstance] using hm
    · have hm := nonvacuityInstance.zonalInfluence_monotone 1
        (show ({2} : Finset ℕ) ⊆ {0, 2} by decide)
      rw [hinf1 2 (by decide)] at hm; simpa [nonvacuityInstance] using hm
  have hfeas13 : ∀ t, TagFeasible nonvacuityInstance ({1, 3} : Finset ℕ) t {1, 3} := by
    intro t
    rw [tagFeasible_iff]
    refine ⟨Finset.Subset.refl _, fun z hz ↦ ?_⟩
    simp only [nonvacuityInstance, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · have hm := nonvacuityInstance.zonalInfluence_monotone 0
        (show ({1} : Finset ℕ) ⊆ {1, 3} by decide)
      rw [hinf0 1 (by decide)] at hm; simpa [nonvacuityInstance] using hm
    · have hm := nonvacuityInstance.zonalInfluence_monotone 1
        (show ({3} : Finset ℕ) ⊆ {1, 3} by decide)
      rw [hinf1 3 (by decide)] at hm; simpa [nonvacuityInstance] using hm
  have htags1 : prefixUsedTags Y 1 = {0} := by
    ext t; rw [mem_prefixUsedTags, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, hi⟩, hlt, rfl⟩
      dsimp at hlt
      have hi0 : i = 0 := by omega
      subst hi0; rfl
    · rintro rfl; exact ⟨⟨0, by simp [Y]⟩, by decide, rfl⟩
  have hslots1 : prefixUsedSlots Y 1 = {0, 2} := by
    ext s; rw [mem_prefixUsedSlots]
    constructor
    · rintro ⟨⟨i, hi⟩, hlt, hs⟩
      dsimp at hlt
      have hi0 : i = 0 := by omega
      subst hi0; exact hs
    · intro hs; exact ⟨⟨0, by simp [Y]⟩, by decide, hs⟩
  have htags2 : prefixUsedTags Y Y.length = {0, 1} := by
    ext t; rw [mem_prefixUsedTags, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, hi⟩, _, rfl⟩
      simp [Y] at hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [Y]
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by simp [Y]⟩, by simp [Y], rfl⟩
      · exact ⟨⟨1, by simp [Y]⟩, by simp [Y], rfl⟩
  have hslots2 : prefixUsedSlots Y Y.length = {0, 1, 2, 3} := by
    ext s; rw [mem_prefixUsedSlots]
    constructor
    · rintro ⟨⟨i, hi⟩, _, hs⟩
      simp [Y] at hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact (show ({0, 2} : Finset ℕ) ⊆ {0, 1, 2, 3} by decide) hs
      · exact (show ({1, 3} : Finset ℕ) ⊆ {0, 1, 2, 3} by decide) hs
    · intro hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by simp [Y]⟩, by simp [Y], by decide⟩
      · exact ⟨⟨1, by simp [Y]⟩, by simp [Y], by decide⟩
      · exact ⟨⟨0, by simp [Y]⟩, by simp [Y], by decide⟩
      · exact ⟨⟨1, by simp [Y]⟩, by simp [Y], by decide⟩
  have htags_eq : nonvacuityInstance.tags = {0, 1, 2} := rfl
  have hslots_eq : nonvacuityInstance.slots = {0, 1, 2, 3} := rfl
  have hbud_eq : nonvacuityInstance.budget = 7 := rfl
  have hY : IsCEGOutput nonvacuityInstance Y := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      simp [Y] at hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [prefixUsedTags_zero, Finset.sdiff_empty, htags_eq]
        simp only [Y, List.getElem_cons_zero]
        decide
      · rw [htags1, htags_eq]
        simp only [Y, List.getElem_cons_succ, List.getElem_cons_zero]
        decide
    · intro j hj
      simp [Y] at hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [prefixUsedSlots_zero, Finset.sdiff_empty]; exact hfeas02 0
      · rw [hslots1, hslots_eq]
        have hdiff : ({0, 1, 2, 3} : Finset ℕ) \ {0, 2} = {1, 3} := by decide
        rw [hdiff]; exact hfeas13 1
    · intro j hj t' ht' S' hS'
      simp [Y] at hj
      have hS'full : TagFeasible nonvacuityInstance nonvacuityInstance.slots t' S' :=
        tagFeasible_iff.mpr ⟨hS'.subset.trans Finset.sdiff_subset, fun z hz ↦ hS'.zonal_ge hz⟩
      have hcardR : (2 : ℝ) ≤ (S'.card : ℝ) := by exact_mod_cast hcard_ge2 t' S' hS'full
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simp only [Y, List.getElem_cons_zero, hcost_eq]
        have hc2 : ({0, 2} : Finset ℕ).card = 2 := by decide
        rw [hc2]
        have hunit : (1 : ℝ) ≤ (if t' = 0 then 1 else if t' = 1 then 2 else 10) := by
          split_ifs <;> norm_num
        simp only [↓reduceIte, Nat.cast_ofNat]
        nlinarith
      · rw [htags1, Finset.mem_sdiff, Finset.mem_singleton] at ht'
        have ht'ne0 : t' ≠ 0 := ht'.2
        simp only [Y, List.getElem_cons_succ, List.getElem_cons_zero, hcost_eq]
        have hc2 : ({1, 3} : Finset ℕ).card = 2 := by decide
        rw [hc2]
        have hunit : (2 : ℝ) ≤ (if t' = 0 then 1 else if t' = 1 then 2 else 10) := by
          simp only [ht'ne0, ↓reduceIte]
          split_ifs <;> norm_num
        simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.cast_ofNat]
        nlinarith
    · intro j hj
      simp [Y] at hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [prefixSpent_zero, zero_add, hbud_eq]
        simp only [Y, List.getElem_cons_zero]
        rw [hcost_eq]
        have hc2 : ({0, 2} : Finset ℕ).card = 2 := by decide
        rw [hc2]; norm_num
      · have hsp1 : prefixSpent nonvacuityInstance Y 1 = 2 := by
          rw [prefixSpent_succ nonvacuityInstance Y (by simp [Y]), prefixSpent_zero, zero_add]
          simp only [Y, List.getElem_cons_zero]
          rw [hcost_eq]
          have hc2 : ({0, 2} : Finset ℕ).card = 2 := by decide
          rw [hc2]; norm_num
        rw [hsp1, hbud_eq]
        simp only [Y, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hcost_eq]
        have hc2 : ({1, 3} : Finset ℕ).card = 2 := by decide
        rw [hc2]; norm_num
    · intro t' _ S' hS'
      exfalso
      have hdiff : nonvacuityInstance.slots \ prefixUsedSlots Y Y.length = ∅ := by
        rw [hslots2, hslots_eq]; decide
      rw [hdiff] at hS'
      have hS'emp : S' = ∅ := Finset.subset_empty.mp hS'.subset
      have h2 := hcard_ge2 t' S' (tagFeasible_iff.mpr
        ⟨hS'emp ▸ Finset.empty_subset _, fun z hz ↦ hS'.zonal_ge hz⟩)
      rw [hS'emp, Finset.card_empty] at h2
      omega
  have hopt_ge : 2 ≤ optHandledCount nonvacuityInstance := by
    have hcard := card_le_optHandledCount hY.toAllocation
    rw [hY.card_toAllocation_eq] at hcard
    exact hcard
  exact ⟨Y, hY, by simp [Y], hopt_ge⟩

end Papers.arxiv_2409_09623
