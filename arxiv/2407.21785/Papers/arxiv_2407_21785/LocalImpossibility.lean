module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Durvasula, Tim Roughgarden, "Robust
   Restaking Networks", arXiv:2407.21785, https://arxiv.org/abs/2407.21785. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21785.LocalDefs

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Local Security Impossibility and Non-Closure of Stable Attacks

This module formalizes Section 5 of Naveen Durvasula and Tim Roughgarden,
*Robust Restaking Networks* (`arXiv:2407.21785`).

## Main results

- `exists_localVariant_localWorstCaseLoss_eq_one` (Theorem `thm:localimpossible`,
  `main.tex:819-829`): impossibility of nontrivial local security conditions without restricting to
  stable attacks.
- `exists_stableCascade_union_not_stable` (Claim, `main.tex:843-849`): stable cascades are not
  closed under union.
-/

public section

namespace Papers.arxiv_2407_21785

open RestakingGraph

universe u v

section LocalImpossibility

variable {ιS : Type u} {ιV : Type v} [DecidableEq ιS] [DecidableEq ιV]

/-- **Theorem (`thm:localimpossible`, `main.tex:819-829`)**:
For any local security condition `f`, any secure restaking graph `G` (over infinite ambient service
and validator types so fresh gadgets can be adjoined), and any coalition `C ⊆ G.services` with
`f C G = true`, there exists a secure `C`-local variant `G'` of `G` with positive exclusive stake
`σ'_{Γ_{G'}(C)} > 0`, `f C G' = true`, and `R_0(C, G') = 1` (over valid cascades). -/
theorem exists_localVariant_localWorstCaseLoss_eq_one [Infinite ιS] [Infinite ιV]
    (f : Finset ιS → RestakingGraph ιS ιV → Bool)
    (hf : IsLocalSecurityCondition f)
    (G : RestakingGraph ιS ιV) (hsec : G.IsSecure)
    (C : Finset ιS) (hC : C ⊆ G.services) (hfG : f C G = true) :
    ∃ G' : RestakingGraph ιS ιV,
      G'.IsSecure ∧
      IsLocalVariant C G G' ∧
      f C G' = true ∧
      0 < G'.stake (G'.exclusiveValidators C) ∧
      G'.localWorstCaseLoss C 0 = 1 ∧
      G'.literalLocalWorstCaseLoss C 0 = 1 := by
  -- Step 1: Pick a fresh service `sStar` and three fresh distinct validators `a`, `b`, `w`.
  obtain ⟨sStar, hsStar⟩ := Infinite.exists_notMem_finset G.services
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset G.validators
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a G.validators)
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (insert b (insert a G.validators))
  have hb_ne_a : b ≠ a := fun h ↦ hb (h.symm ▸ Finset.mem_insert_self a G.validators)
  have hb_not_V : b ∉ G.validators := fun h ↦ hb (Finset.mem_insert_of_mem h)
  have hw_ne_b : w ≠ b :=
    fun h ↦ hw (h.symm ▸ Finset.mem_insert_self b (insert a G.validators))
  have hw_ne_a : w ≠ a :=
    fun h ↦ hw (Finset.mem_insert_of_mem (h.symm ▸ Finset.mem_insert_self a G.validators))
  have hw_not_V : w ∉ G.validators :=
    fun h ↦ hw (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  -- Add an isolated validator `w` of stake 1 only if `σ_{Γ_G(C)} = 0` so `σ'_{Γ_{G'}(C)} > 0`.
  let addW : Prop := ¬ (0 < G.stake (G.exclusiveValidators C))
  classical
  let extra : Finset ιV := if addW then {w} else ∅
  let W₀ : Finset ιV := G.serviceNeighbors C ∪ G.exclusiveValidators C
  let extraStake : ℝ := if addW then 1 else 0
  have hW₀_sub : W₀ ⊆ G.validators :=
    Finset.union_subset (G.serviceNeighbors_subset_validators C)
      (G.exclusiveValidators_subset_validators C)
  have hNC_coal : G.IsAttackingCoalition C (G.serviceNeighbors C) :=
    isAttackingCoalition_of_neighbors_subset hC (G.serviceNeighbors_subset_validators C)
      fun s hs ↦ G.serviceNeighbors_mono (Finset.singleton_subset_iff.2 hs)
  have hprofit_le_W₀ : G.profit C ≤ G.stake W₀ :=
    ((isSecure_iff G).1 hsec C _ hNC_coal).trans
      (G.stake_mono Finset.subset_union_left hW₀_sub)
  let Δ : ℝ := G.stake W₀ + extraStake - G.profit C
  have hΔ_nonneg : 0 ≤ Δ := by
    have he : 0 ≤ extraStake := by dsimp [extraStake]; split_ifs <;> norm_num
    dsimp [Δ]
    linarith
  -- Step 2: Construct the augmented graph `G'`.
  let G' : RestakingGraph ιS ιV :=
    { services := insert sStar G.services
      validators := G.validators ∪ {a, b} ∪ extra
      edges := G.edges ∪ {(sStar, a), (sStar, b)}
      mem_services_of_mem_edges := by
        intro s v he
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at he ⊢
        rcases he with he | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inr (G.mem_services_of_mem_edges he)
        · exact Or.inl rfl
        · exact Or.inl rfl
      mem_validators_of_mem_edges := by
        intro s v he
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at he ⊢
        rcases he with he | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inl (Or.inl (G.mem_validators_of_mem_edges he))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
      pi := fun s ↦ if s = sStar then Δ + 2 else G.pi s
      sigma := fun v ↦
        if v = a then Δ + 1
        else if v = b then 1
        else if v = w then 1
        else G.sigma v
      alpha := fun s ↦ if s = sStar then 1 else G.alpha s
      pi_nonneg := by
        intro s hs
        simp only [Finset.mem_insert] at hs
        split_ifs with h
        · linarith
        · rcases hs with rfl | hs
          · exact absurd rfl h
          · exact G.pi_nonneg hs
      sigma_nonneg := by
        intro v hv
        split_ifs with h1 h2 h3
        · linarith
        · norm_num
        · norm_num
        · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with (hv | rfl | rfl) | hvw
          · exact G.sigma_nonneg hv
          · exact absurd rfl h1
          · exact absurd rfl h2
          · exfalso
            dsimp [extra] at hvw
            split_ifs at hvw
            · exact h3 (Finset.mem_singleton.1 hvw)
            · exact Finset.notMem_empty _ hvw
      alpha_pos := by
        intro s hs
        simp only [Finset.mem_insert] at hs
        split_ifs with h
        · norm_num
        · rcases hs with rfl | hs
          · exact absurd rfl h
          · exact G.alpha_pos hs
      alpha_le_one := by
        intro s hs
        simp only [Finset.mem_insert] at hs
        split_ifs with h
        · norm_num
        · rcases hs with rfl | hs
          · exact absurd rfl h
          · exact G.alpha_le_one hs }
  -- Step 3: Neighborhood and weight identities relating `G` and `G'`.
  have hpi_of_mem : ∀ s ∈ G.services, G'.pi s = G.pi s := by
    intro s hs
    have hne : s ≠ sStar := fun h ↦ hsStar (h ▸ hs)
    simp [G', hne]
  have halpha_of_mem : ∀ s ∈ G.services, G'.alpha s = G.alpha s := by
    intro s hs
    have hne : s ≠ sStar := fun h ↦ hsStar (h ▸ hs)
    simp [G', hne]
  have hsigma_of_mem : ∀ v ∈ G.validators, G'.sigma v = G.sigma v := by
    intro v hv
    have hva : v ≠ a := fun h ↦ ha (h ▸ hv)
    have hvb : v ≠ b := fun h ↦ hb_not_V (h ▸ hv)
    have hvw : v ≠ w := fun h ↦ hw_not_V (h ▸ hv)
    simp [G', hva, hvb, hvw]
  have hN_old : ∀ s ∈ G.services, G'.serviceNeighbors {s} = G.serviceNeighbors {s} := by
    intro s hs
    have hne : s ≠ sStar := fun h ↦ hsStar (h ▸ hs)
    ext v
    simp [G', mem_serviceNeighbors_singleton, hne]
  have hN_star : G'.serviceNeighbors {sStar} = {a, b} := by
    ext v
    simp only [G', mem_serviceNeighbors_singleton, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (he | ⟨_, rfl⟩ | ⟨_, rfl⟩)
      · exact absurd (G.mem_services_of_mem_edges he) hsStar
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
      · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
  have hNv_old : ∀ v ∈ G.validators, G'.validatorNeighbors {v} = G.validatorNeighbors {v} := by
    intro v hv
    have hva : v ≠ a := fun h ↦ ha (h ▸ hv)
    have hvb : v ≠ b := fun h ↦ hb_not_V (h ▸ hv)
    ext s
    simp [G', mem_validatorNeighbors_singleton, hva, hvb]
  have hNv_a : G'.validatorNeighbors {a} = {sStar} := by
    ext s
    simp only [G', mem_validatorNeighbors_singleton, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (he | ⟨rfl, _⟩ | ⟨_, hba⟩)
      · exact absurd (G.mem_validators_of_mem_edges he) ha
      · rfl
      · exact absurd hba.symm hb_ne_a
    · rintro rfl
      exact Or.inr (Or.inl ⟨rfl, trivial⟩)
  have hNv_b : G'.validatorNeighbors {b} = {sStar} := by
    ext s
    simp only [G', mem_validatorNeighbors_singleton, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (he | ⟨_, hab⟩ | ⟨rfl, _⟩)
      · exact absurd (G.mem_validators_of_mem_edges he) hb_not_V
      · exact absurd hab hb_ne_a
      · rfl
    · rintro rfl
      exact Or.inr (Or.inr ⟨rfl, trivial⟩)
  have hNv_w : G'.validatorNeighbors {w} = ∅ := by
    ext s
    simp only [G', mem_validatorNeighbors_singleton, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Finset.notMem_empty, iff_false, not_or]
    refine ⟨fun he ↦ hw_not_V (G.mem_validators_of_mem_edges he),
      fun h ↦ hw_ne_a h.2, fun h ↦ hw_ne_b h.2⟩
  -- Step 4: Verify `G'` is a `C`-local variant of `G`.
  have hloc : IsLocalVariant C G G' := by
    refine ⟨hC.trans (Finset.subset_insert sStar G.services), ?_, ?_, ?_, ?_, ?_⟩
    · ext v
      simp only [mem_serviceNeighbors]
      constructor
      · rintro ⟨s, hs, he⟩
        exact ⟨s, hs, Finset.mem_union_left _ he⟩
      · rintro ⟨s, hs, he⟩
        have hsne : s ≠ sStar := fun h ↦ hsStar (h ▸ hC hs)
        simp only [G', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at he
        rcases he with he | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ⟨s, hs, he⟩
        · exact absurd h1 hsne
        · exact absurd h1 hsne
    · intro s hs; exact (hpi_of_mem s (hC hs)).symm
    · intro s hs; exact (halpha_of_mem s (hC hs)).symm
    · intro v hv
      exact (hsigma_of_mem v (G.serviceNeighbors_subset_validators C hv)).symm
    · intro v hv
      exact (hNv_old v (G.serviceNeighbors_subset_validators C hv)).symm
  -- Step 5: Verify `G'` is secure.
  have hsec' : G'.IsSecure := by
    rw [isSecure_iff]
    intro A B hAB
    have hAold_sub : A \ {sStar} ⊆ G.services := by
      intro s hs
      rcases Finset.mem_sdiff.1 hs with ⟨hsA, hne⟩
      have hs' := hAB.services_subset hsA
      simp only [G', Finset.mem_insert] at hs'
      exact hs'.resolve_left (Finset.notMem_singleton.1 hne)
    have hcoal_old : G.IsAttackingCoalition (A \ {sStar}) (B ∩ G.validators) := by
      rw [isAttackingCoalition_iff]
      refine ⟨hAold_sub, Finset.inter_subset_right, fun s hs ↦ ?_⟩
      have hsS : s ∈ G.services := hAold_sub hs
      have hth := hAB.threshold (Finset.mem_sdiff.1 hs).1
      rw [halpha_of_mem s hsS, serviceStake_eq, hN_old s hsS] at hth
      have hsubN : G.serviceNeighbors {s} ⊆ G.validators := G.serviceNeighbors_subset_validators {s}
      have hinter : (B ∩ G.validators) ∩ G.serviceNeighbors {s} = B ∩ G.serviceNeighbors {s} := by
        ext v
        simp only [Finset.mem_inter]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, hsubN h3⟩, h3⟩⟩
      have hst1 : G'.stake (B ∩ G.serviceNeighbors {s}) = G.stake (B ∩ G.serviceNeighbors {s}) := by
        rw [G'.stake_eq_sum, G.stake_eq_sum]
        exact Finset.sum_congr rfl fun v hv ↦ hsigma_of_mem v (hsubN (Finset.mem_inter.1 hv).2)
      have hst2 : G'.stake (G.serviceNeighbors {s}) = G.stake (G.serviceNeighbors {s}) := by
        rw [G'.stake_eq_sum, G.stake_eq_sum]
        exact Finset.sum_congr rfl fun v hv ↦ hsigma_of_mem v (hsubN hv)
      rw [hst1, hst2] at hth
      rw [hinter, serviceStake_eq]
      exact hth
    have hprofit_old : G.profit (A \ {sStar}) ≤ G.stake (B ∩ G.validators) :=
      (isSecure_iff G).1 hsec _ _ hcoal_old
    have hstake_BV : G'.stake (B ∩ G.validators) = G.stake (B ∩ G.validators) := by
      rw [G'.stake_eq_sum, G.stake_eq_sum]
      exact Finset.sum_congr rfl fun v hv ↦ hsigma_of_mem v (Finset.mem_inter.1 hv).2
    have hprofit_old' : G'.profit (A \ {sStar}) = G.profit (A \ {sStar}) := by
      rw [G'.profit_eq_sum, G.profit_eq_sum]
      exact Finset.sum_congr rfl fun s hs ↦ hpi_of_mem s (hAold_sub hs)
    by_cases hsA : sStar ∈ A
    · have hthStar := hAB.threshold hsA
      rw [serviceStake_eq, hN_star] at hthStar
      have hst_ab : G'.stake {a, b} = Δ + 2 := by
        rw [G'.stake_eq_sum, Finset.sum_pair hb_ne_a.symm]
        simp only [G', ↓reduceIte, hb_ne_a]
        ring
      have hal_star : G'.alpha sStar = 1 := by simp [G']
      rw [hal_star, one_mul, hst_ab] at hthStar
      have haB : a ∈ B := by
        by_contra haB
        have hsub : B ∩ {a, b} ⊆ {b} := by
          intro v hv
          rcases Finset.mem_inter.1 hv with ⟨hvB, hvab⟩
          rcases Finset.mem_insert.1 hvab with rfl | hvb
          · exact absurd hvB haB
          · exact hvb
        have hle : G'.stake (B ∩ {a, b}) ≤ G'.stake {b} :=
          G'.stake_mono hsub (by simp [G'])
        have hsb : G'.stake {b} = 1 := by simp [G', hb_ne_a]
        linarith
      have hbB : b ∈ B := by
        by_contra hbB
        have hsub : B ∩ {a, b} ⊆ {a} := by
          intro v hv
          rcases Finset.mem_inter.1 hv with ⟨hvB, hvab⟩
          rcases Finset.mem_insert.1 hvab with rfl | hvb
          · exact Finset.mem_singleton_self _
          · exact absurd (Finset.mem_singleton.1 hvb ▸ hvB) hbB
        have hle : G'.stake (B ∩ {a, b}) ≤ G'.stake {a} :=
          G'.stake_mono hsub (by simp [G'])
        have hsa : G'.stake {a} = Δ + 1 := by simp [G']
        linarith
      have hdisj_ab : Disjoint (B ∩ G.validators) {a, b} := by
        rw [Finset.disjoint_right]
        intro v hv hmem
        have hvV := (Finset.mem_inter.1 hmem).2
        rcases Finset.mem_insert.1 hv with rfl | hvb
        · exact ha hvV
        · exact hb_not_V (Finset.mem_singleton.1 hvb ▸ hvV)
      have hsub_B : (B ∩ G.validators) ∪ {a, b} ⊆ B := by
        refine Finset.union_subset Finset.inter_subset_left ?_
        intro v hv
        rcases Finset.mem_insert.1 hv with rfl | hvb
        · exact haB
        · exact Finset.mem_singleton.1 hvb ▸ hbB
      have hst_B : G.stake (B ∩ G.validators) + (Δ + 2) ≤ G'.stake B := by
        have hm := G'.stake_mono hsub_B hAB.validators_subset
        rw [G'.stake_union_of_disjoint hdisj_ab, hstake_BV, hst_ab] at hm
        exact hm
      have hprof_A : G'.profit A = G.profit (A \ {sStar}) + (Δ + 2) := by
        have hp := G'.profit_sdiff_add_profit (Finset.singleton_subset_iff.2 hsA)
        rw [hprofit_old', profit_singleton] at hp
        have hps : G'.pi sStar = Δ + 2 := by simp [G']
        linarith
      linarith
    · have hAsdiff : A \ {sStar} = A :=
        (Finset.sdiff_singleton_eq_erase sStar A).trans (Finset.erase_eq_of_notMem hsA)
      rw [hAsdiff] at hprofit_old hprofit_old'
      have hle := G'.stake_mono (B₁ := B ∩ G.validators) Finset.inter_subset_left
        hAB.validators_subset
      rw [hstake_BV] at hle
      linarith
  -- Step 6: Compute `Γ_{G'}(C) = Γ_G(C) ∪ extra` and verify positive exclusive stake.
  have hΓ' : G'.exclusiveValidators C = G.exclusiveValidators C ∪ extra := by
    ext v
    simp only [mem_exclusiveValidators, Finset.mem_union]
    constructor
    · rintro ⟨hvV', hsub⟩
      simp only [G', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvV'
      rcases hvV' with (hvV | rfl | rfl) | hvw
      · rw [hNv_old v hvV] at hsub
        exact Or.inl ⟨hvV, hsub⟩
      · exfalso
        rw [hNv_a] at hsub
        exact hsStar (hC (hsub (Finset.mem_singleton_self sStar)))
      · exfalso
        rw [hNv_b] at hsub
        exact hsStar (hC (hsub (Finset.mem_singleton_self sStar)))
      · exact Or.inr hvw
    · rintro (⟨hvV, hsub⟩ | hvw)
      · refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hvV), ?_⟩
        rwa [hNv_old v hvV]
      · refine ⟨Finset.mem_union_right _ hvw, ?_⟩
        have hveq : v = w := by
          dsimp [extra] at hvw
          split_ifs at hvw
          · exact Finset.mem_singleton.1 hvw
          · exact absurd hvw (Finset.notMem_empty _)
        subst hveq
        rw [hNv_w]
        exact Finset.empty_subset _
  have hdisj_W₀_extra : Disjoint W₀ extra := by
    rw [Finset.disjoint_right]
    intro v hv hmem
    dsimp [extra] at hv
    split_ifs at hv
    · exact hw_not_V (Finset.mem_singleton.1 hv ▸ hW₀_sub hmem)
    · exact Finset.notMem_empty _ hv
  have hdisj_Γ_extra : Disjoint (G.exclusiveValidators C) extra :=
    hdisj_W₀_extra.mono_left Finset.subset_union_right
  have hstake_extra : G'.stake extra = extraStake := by
    dsimp [extra, extraStake]
    split_ifs
    · rw [stake_singleton]; simp [G', hw_ne_a, hw_ne_b]
    · simp
  have hstake_Γ' : G'.stake (G'.exclusiveValidators C) =
      G.stake (G.exclusiveValidators C) + extraStake := by
    rw [hΓ', G'.stake_union_of_disjoint hdisj_Γ_extra, hstake_extra]
    congr 1
    rw [G'.stake_eq_sum, G.stake_eq_sum]
    exact Finset.sum_congr rfl fun v hv ↦
      hsigma_of_mem v (G.exclusiveValidators_subset_validators C hv)
  have hΓ'_pos : 0 < G'.stake (G'.exclusiveValidators C) := by
    rw [hstake_Γ']
    by_cases hpos : 0 < G.stake (G.exclusiveValidators C)
    · have he : extraStake = 0 := by simp [extraStake, addW, hpos]
      linarith
    · have he : extraStake = 1 := by simp [extraStake, addW, hpos]
      have hnn : 0 ≤ G.stake (G.exclusiveValidators C) :=
        G.stake_nonneg (G.exclusiveValidators_subset_validators C)
      linarith
  -- Step 7: Show `D = {a} ∈ 𝔻_0(C, G')` and `(C ∪ {sStar}, W ∪ {b})` is valid on `G' ↘ {a}`.
  have ha_not_Γ' : a ∉ G'.exclusiveValidators C := by
    intro h
    rw [hΓ', Finset.mem_union] at h
    rcases h with h1 | h2
    · exact ha (G.exclusiveValidators_subset_validators C h1)
    · dsimp [extra] at h2
      split_ifs at h2
      · exact hw_ne_a (Finset.mem_singleton.1 h2).symm
      · exact Finset.notMem_empty _ h2
  have hD : ({a} : Finset ιV) ∈ G'.localShockSet C 0 := by
    rw [mem_localShockSet]
    have hinter : {a} ∩ G'.exclusiveValidators C = ∅ := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact ha_not_Γ'
    refine ⟨?_, ?_⟩
    · intro v hv
      have rfl_v : v = a := Finset.mem_singleton.1 hv
      subst rfl_v
      simp [G']
    · rw [hinter, stake_empty, zero_div]
  let W : Finset ιV := W₀ ∪ extra
  have hb_not_W : b ∉ W := by
    intro h
    rcases Finset.mem_union.1 h with h1 | h2
    · exact hb_not_V (hW₀_sub h1)
    · dsimp [extra] at h2
      split_ifs at h2
      · exact hw_ne_b (Finset.mem_singleton.1 h2).symm
      · exact Finset.notMem_empty _ h2
  have ha_not_W : a ∉ W := by
    intro h
    rcases Finset.mem_union.1 h with h1 | h2
    · exact ha (hW₀_sub h1)
    · dsimp [extra] at h2
      split_ifs at h2
      · exact hw_ne_a (Finset.mem_singleton.1 h2).symm
      · exact Finset.notMem_empty _ h2
  have hcoal_att :
      (G'.deleteValidators {a}).IsAttackingCoalition (insert sStar C) (insert b W) := by
    refine isAttackingCoalition_of_neighbors_subset ?_ ?_ ?_
    · intro s hs
      rw [deleteValidators_services]
      rcases Finset.mem_insert.1 hs with rfl | hsC
      · simp [G']
      · exact Finset.mem_insert_of_mem (hC hsC)
    · intro v hv
      rw [deleteValidators_validators, Finset.mem_sdiff]
      rcases Finset.mem_insert.1 hv with rfl | hvW
      · exact ⟨by simp [G'], Finset.notMem_singleton.2 hb_ne_a⟩
      · refine ⟨?_, fun h ↦ ha_not_W (Finset.mem_singleton.1 h ▸ hvW)⟩
        rcases Finset.mem_union.1 hvW with hv1 | hv2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hW₀_sub hv1))
        · exact Finset.mem_union_right _ hv2
    · intro s hs
      rw [serviceNeighbors_deleteValidators]
      rcases Finset.mem_insert.1 hs with rfl | hsC
      · rw [hN_star]
        intro v hv
        rcases Finset.mem_sdiff.1 hv with ⟨hvab, hva'⟩
        rcases Finset.mem_insert.1 hvab with rfl | hvb
        · exact absurd (Finset.mem_singleton_self _) hva'
        · exact Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 hvb))
      · rw [hN_old s (hC hsC)]
        intro v hv
        have hvNC : v ∈ G.serviceNeighbors C :=
          G.serviceNeighbors_mono (Finset.singleton_subset_iff.2 hsC) (Finset.mem_sdiff.1 hv).1
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hvNC))
  have hval_att : (G'.deleteValidators {a}).IsValidAttack (insert sStar C) (insert b W) := by
    rw [isValidAttack_iff]
    refine ⟨hcoal_att, ?_⟩
    rw [deleteValidators_profit, deleteValidators_stake]
    have hsStar_not_C : sStar ∉ C := fun h ↦ hsStar (hC h)
    have hprof : G'.profit (insert sStar C) = Δ + 2 + G.profit C := by
      rw [G'.profit_eq_sum, Finset.sum_insert hsStar_not_C]
      have h1 : G'.pi sStar = Δ + 2 := by simp [G']
      have h2 : ∑ s ∈ C, G'.pi s = G.profit C := by
        rw [G.profit_eq_sum]
        exact Finset.sum_congr rfl fun s hs ↦ hpi_of_mem s (hC hs)
      linarith
    have hstW : G'.stake (insert b W) = 1 + (G.stake W₀ + extraStake) := by
      rw [G'.stake_eq_sum, Finset.sum_insert hb_not_W, ← G'.stake_eq_sum,
        G'.stake_union_of_disjoint hdisj_W₀_extra, hstake_extra]
      have hsb : G'.sigma b = 1 := by simp [G', hb_ne_a]
      have hstW₀ : G'.stake W₀ = G.stake W₀ := by
        rw [G'.stake_eq_sum, G.stake_eq_sum]
        exact Finset.sum_congr rfl fun v hv ↦ hsigma_of_mem v (hW₀_sub hv)
      linarith
    dsimp [Δ] at hprof
    linarith
  have hcasc : (G'.deleteValidators {a}).IsValidCascade [(insert sStar C, insert b W)] :=
    (isValidCascade_singleton_iff _ _ _).2 hval_att
  have hinter_eq : cascadeValidators [(insert sStar C, insert b W)] ∩ G'.exclusiveValidators C =
      G'.exclusiveValidators C := by
    rw [cascadeValidators_cons, cascadeValidators_nil, Finset.union_empty, Finset.inter_eq_right]
    rw [hΓ']
    intro v hv
    rcases Finset.mem_union.1 hv with hv1 | hv2
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hv1))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hv2)
  have hge_act : 1 ≤ G'.localWorstCaseLoss C 0 := by
    have h := G'.le_localWorstCaseLoss_of_cascade hD hcasc
    have hinter_a : {a} ∩ G'.exclusiveValidators C = ∅ := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact ha_not_Γ'
    rw [hinter_a, stake_empty, zero_add, hinter_eq, div_self hΓ'_pos.ne'] at h
    exact h
  have hle_act : G'.localWorstCaseLoss C 0 ≤ 1 := G'.localWorstCaseLoss_le_one le_rfl hΓ'_pos
  have hlit_eq : G'.literalLocalWorstCaseLoss C 0 = 1 := by
    have hge_lit : 1 ≤ G'.literalLocalWorstCaseLoss C 0 := by
      have h := G'.le_literalLocalWorstCaseLoss_of_cascade hD hcasc
      rw [zero_add, hinter_eq, div_self hΓ'_pos.ne'] at h
      exact h
    exact le_antisymm (G'.literalLocalWorstCaseLoss_zero_le_one hΓ'_pos) hge_lit
  exact ⟨G', hsec', hloc, by rw [← (isLocalSecurityCondition_iff f).1 hf C G G' hC hloc, hfG],
    hΓ'_pos, le_antisymm hle_act hge_act, hlit_eq⟩

/-- **Claim (`main.tex:843-849`)**:
There exists a restaking graph `G` and a two-step stable cascade `[(A₁, B₁), (A₂, B₂)] ∈ 𝒮(G)`
whose combined attack `(A₁ ∪ A₂, B₁ ∪ B₂)` is not stable. -/
theorem exists_stableCascade_union_not_stable :
    ∃ (G : RestakingGraph ℕ ℕ) (A₁ A₂ : Finset ℕ) (B₁ B₂ : Finset ℕ),
      G.IsStableCascade [(A₁, B₁), (A₂, B₂)] ∧
      ¬ G.IsStableAttack (A₁ ∪ A₂) (B₁ ∪ B₂) := by
  let G : RestakingGraph ℕ ℕ :=
    { services := {0, 1}
      validators := {0, 1}
      edges := {(0, 0), (0, 1), (1, 0), (1, 1)}
      mem_services_of_mem_edges := by
        intro s v h
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      mem_validators_of_mem_edges := by
        intro s v h
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
        rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      pi := fun _ ↦ 2
      sigma := fun _ ↦ 1
      alpha := fun _ ↦ 1 / 2
      pi_nonneg := by intro _ _; norm_num
      sigma_nonneg := by intro _ _; norm_num
      alpha_pos := by intro _ _; norm_num
      alpha_le_one := by intro _ _; norm_num }
  have hN0 : G.serviceNeighbors {0} = {0, 1} := by
    ext v; simp [G, mem_serviceNeighbors_singleton]
  have hN1 : G.serviceNeighbors {1} = {0, 1} := by
    ext v; simp [G, mem_serviceNeighbors_singleton]
  have hst01 : G.stake {0, 1} = 2 := by
    rw [G.stake_eq_sum, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    norm_num [G]
  have hstep1 : G.IsStableAttack {0} {0} := by
    have hcoal : G.IsAttackingCoalition {0} {0} := by
      rw [isAttackingCoalition_iff]
      refine ⟨by simp [G], by simp [G], fun s hs ↦ ?_⟩
      have hs0 : s = 0 := Finset.mem_singleton.1 hs
      subst hs0
      rw [serviceStake_eq, hN0, hst01]
      have hinter : ({0} : Finset ℕ) ∩ {0, 1} = {0} := by ext x; simp
      rw [hinter, stake_singleton]
      norm_num [G]
    have hval : G.IsValidAttack {0} {0} :=
      (isValidAttack_iff _ _ _).2 ⟨hcoal, by norm_num [G]⟩
    rw [isStableAttack_iff]
    refine ⟨hval, fun A' B' hA' hB' hne hval' ↦ ?_⟩
    have hA'eq : A' = {0} := by
      rcases Finset.subset_singleton_iff.1 hA' with h0 | h1
      · exact absurd h0 hval'.services_nonempty.ne_empty
      · exact h1
    subst hA'eq
    rcases Finset.subset_singleton_iff.1 hB' with rfl | rfl
    · exfalso
      have hth := hval'.coalition.threshold (Finset.mem_singleton_self 0)
      rw [Finset.empty_inter, stake_empty, serviceStake_eq, hN0, hst01] at hth
      norm_num [G] at hth
    · exact absurd rfl hne
  have hstep2 : (G.deleteValidators {0}).IsStableAttack {1} {1} := by
    have hN1d : (G.deleteValidators {0}).serviceNeighbors {1} = {1} := by
      rw [serviceNeighbors_deleteValidators, hN1]
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hcoal : (G.deleteValidators {0}).IsAttackingCoalition {1} {1} := by
      refine isAttackingCoalition_of_neighbors_subset (by simp [G]) (by simp [G]) fun s hs ↦ ?_
      have hs1 : s = 1 := Finset.mem_singleton.1 hs
      subst hs1
      rw [hN1d]
    have hval : (G.deleteValidators {0}).IsValidAttack {1} {1} := by
      rw [isValidAttack_iff]
      refine ⟨hcoal, ?_⟩
      rw [deleteValidators_profit, deleteValidators_stake, profit_singleton, stake_singleton]
      norm_num [G]
    rw [isStableAttack_iff]
    refine ⟨hval, fun A' B' hA' hB' hne hval' ↦ ?_⟩
    have hA'eq : A' = {1} := by
      rcases Finset.subset_singleton_iff.1 hA' with h0 | h1
      · exact absurd h0 hval'.services_nonempty.ne_empty
      · exact h1
    subst hA'eq
    rcases Finset.subset_singleton_iff.1 hB' with rfl | rfl
    · exfalso
      have hth := hval'.coalition.threshold (Finset.mem_singleton_self 1)
      rw [Finset.empty_inter, stake_empty, serviceStake_eq, hN1d, deleteValidators_stake,
        stake_singleton, deleteValidators_alpha] at hth
      norm_num [G] at hth
    · exact absurd rfl hne
  refine ⟨G, {0}, {1}, {0}, {1}, ?_, ?_⟩
  · refine ⟨by simp, by simp, fun i hi ↦ ?_⟩
    have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases hi2 with rfl | rfl
    · simpa using hstep1
    · simpa using hstep2
  · intro hst
    rw [isStableAttack_iff] at hst
    have hsub_coal : G.IsAttackingCoalition ({0} ∪ {1}) {0} := by
      rw [isAttackingCoalition_iff]
      refine ⟨by simp [G], by simp [G], fun s hs ↦ ?_⟩
      have hs' : s = 0 ∨ s = 1 := by simpa using hs
      have hinter : ({0} : Finset ℕ) ∩ {0, 1} = {0} := by ext x; simp
      rcases hs' with rfl | rfl
      · rw [serviceStake_eq, hN0, hst01, hinter, stake_singleton]; norm_num [G]
      · rw [serviceStake_eq, hN1, hst01, hinter, stake_singleton]; norm_num [G]
    have hsub_val : G.IsValidAttack ({0} ∪ {1}) {0} := by
      rw [isValidAttack_iff]
      refine ⟨hsub_coal, ?_⟩
      rw [G.profit_union_of_disjoint (by decide : Disjoint ({0} : Finset ℕ) {1}),
        profit_singleton, profit_singleton, stake_singleton]
      norm_num [G]
    have hne : (({0} ∪ {1}, {0}) : Finset ℕ × Finset ℕ) ≠ ({0} ∪ {1}, {0} ∪ {1}) := by
      intro heq
      have h2 : ({0} : Finset ℕ) = {0} ∪ {1} := congrArg Prod.snd heq
      have h1 : (1 : ℕ) ∈ ({0} : Finset ℕ) :=
        h2 ▸ Finset.mem_union_right _ (Finset.mem_singleton_self 1)
      simp at h1
    have hlt := hst.2 ({0} ∪ {1}) {0} (Finset.Subset.refl _) Finset.subset_union_left hne hsub_val
    rw [Finset.sdiff_self, profit_empty] at hlt
    have hnn : 0 ≤ G.stake (({0} ∪ {1}) \ {0}) :=
      G.stake_nonneg (Finset.sdiff_subset.trans (by simp [G]))
    linarith

end LocalImpossibility

end Papers.arxiv_2407_21785
