module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costantino Delizia, Mikel E. Garciarena,
   Marialaura Noce, "On verbal subgroups of the group of automorphisms of regular rooted trees",
   arXiv:2402.08501, https://arxiv.org/abs/2402.08501. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2402_08501.WreathCalculus

import Papers.arxiv_2402_08501.PermCycleModel

/-!
# Full-Cycle Factorizations in Alternating Groups

This module proves that for $2 \le d$, every even permutation in $\mathrm{Alt}(d)$ factors as a
product of two full $d$-cycles (`exists_two_fullCycles_mul_eq`), and consequently as
$\alpha \cdot \alpha^\beta$ for a full $d$-cycle $\alpha$ (`exists_fullCycle_mul_paperConj_eq`),
using the constructive cycle-merging and sum-model results in `PermCycleModel`. All results hold
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_08501.exists_two_fullCycles_mul_eq`
- `Papers.arxiv_2402_08501.exists_fullCycle_mul_paperConj_eq`

## Source correspondence

- `survey.tex`, Section 3 (Theorem 5): product of two $d$-cycles in $\mathrm{Alt}(d)$.
-/

public section

namespace Papers.arxiv_2402_08501

private lemma exists_two_fullCycles_mul_eq_aux :
    ∀ n : ℕ, 2 ≤ n →
      ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = n →
        ∀ σ ∈ alternatingGroup α,
          ∃ α₁ α₂ : Equiv.Perm α,
            (α₁.IsCycle ∧ α₁.support = Finset.univ) ∧
            (α₂.IsCycle ∧ α₂.support = Finset.univ) ∧
            α₁ * α₂ = σ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn α _ _ hcard σ hσ
    classical
    by_cases h2 : n = 2
    · subst h2
      have hal : σ = 1 := by
        have hbot : alternatingGroup α = ⊥ :=
          alternatingGroup.eq_bot_of_card_le_two (by rw [Nat.card_eq_fintype_card, hcard])
        exact Subgroup.mem_bot.mp (hbot ▸ hσ)
      obtain ⟨γ, hγc, hγs⟩ := fullCycle_exists (by omega : 2 ≤ Fintype.card α)
      refine ⟨γ, γ⁻¹, ⟨hγc, hγs⟩, ⟨hγc.inv, by simpa using hγs⟩, ?_⟩
      simp [hal]
    have hn3 : 3 ≤ n := by omega
    by_cases h1 : σ = 1
    · obtain ⟨γ, hγc, hγs⟩ := fullCycle_exists (by omega : 2 ≤ Fintype.card α)
      refine ⟨γ, γ⁻¹, ⟨hγc, hγs⟩, ⟨hγc.inv, by simpa using hγs⟩, ?_⟩
      simp [h1]
    by_cases hfull : σ.IsCycle ∧ σ.support = Finset.univ
    · have hodd : Odd n := by
        have hsign : σ.sign = 1 := Equiv.Perm.mem_alternatingGroup.mp hσ
        rw [hfull.1.sign, hfull.2, Finset.card_univ, hcard] at hsign
        by_contra heven
        rw [Nat.not_odd_iff_even] at heven
        rw [heven.neg_one_pow] at hsign
        exact absurd hsign (by decide)
      let k := (n + 1) / 2
      have hk_cop : Nat.Coprime k n := by
        obtain ⟨m, rfl⟩ := hodd
        have hk : k = m + 1 := by simp [k]; omega
        rw [hk, show 2 * m + 1 = (m + 1) + m by omega]
        exact Nat.coprime_self_add_right.mpr
          (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left m))
      have hord : orderOf σ = n := by rw [hfull.1.orderOf, hfull.2, Finset.card_univ, hcard]
      have hpow_cyc : (σ ^ k).IsCycle := by
        rwa [hfull.1.pow_iff, hord]
      have hpow_supp : (σ ^ k).support = Finset.univ := by
        rw [hfull.1.support_pow_eq_iff.mpr (by
          rw [hord]
          intro hdvd
          have hgcd : Nat.gcd k n = n := Nat.gcd_eq_right hdvd
          rw [hk_cop.gcd_eq_one] at hgcd
          omega)]
        exact hfull.2
      refine ⟨σ ^ k, σ ^ k, ⟨hpow_cyc, hpow_supp⟩, ⟨hpow_cyc, hpow_supp⟩, ?_⟩
      rw [← pow_add, show k + k = n + 1 by obtain ⟨m, rfl⟩ := hodd; simp [k]; omega,
        pow_succ, ← hord, pow_orderOf_eq_one, one_mul]
    by_cases hfix : ∃ x : α, σ x = x
    · obtain ⟨x, hx⟩ := hfix
      let β := {y : α // y ≠ x}
      have hβcard : Fintype.card β = n - 1 := by
        rw [← hcard, ← Fintype.card_subtype_eq x]
        convert Fintype.card_subtype_compl (fun y : α ↦ y = x)
      have hβ2 : 2 ≤ n - 1 := by omega
      let σ' : Equiv.Perm β := σ.subtypePerm (fun y ↦ by
        refine ⟨fun h heq ↦ h (by rw [heq, hx]),
          fun h heq ↦ h (σ.injective (heq.trans hx.symm))⟩)
      have hσ'alt : σ' ∈ alternatingGroup β := by
        rw [Equiv.Perm.mem_alternatingGroup]
        have heq : Equiv.Perm.ofSubtype σ' = σ := by
          ext y
          by_cases hy : y = x
          · subst hy; simp [Equiv.Perm.ofSubtype_apply_of_not_mem, hx]
          · simp [σ', Equiv.Perm.ofSubtype_apply_of_mem, hy]
        rw [← Equiv.Perm.sign_ofSubtype σ', heq]
        exact Equiv.Perm.mem_alternatingGroup.mp hσ
      obtain ⟨α', γ', ⟨hα'c, hα's⟩, ⟨hγ'c, hγ's⟩, hmul'⟩ :=
        ih (n - 1) (by omega) hβ2 β hβcard σ' hσ'alt
      have hβpos : 0 < Fintype.card β := by omega
      obtain ⟨⟨u, hu⟩⟩ := Fintype.card_pos_iff.mp hβpos
      let A := Equiv.Perm.ofSubtype α'
      let G := Equiv.Perm.ofSubtype γ'
      have hAc : A.IsCycle := isCycle_ofSubtype hα'c
      have hGc : G.IsCycle := isCycle_ofSubtype hγ'c
      have hAsupp : A.support = Finset.univ.erase x := by
        ext y
        simp only [A, Equiv.Perm.mem_support_ofSubtype, hα's, Finset.mem_univ, and_true,
          Finset.mem_erase, ne_eq, exists_prop]
      have hGsupp : G.support = Finset.univ.erase x := by
        ext y
        simp only [G, Equiv.Perm.mem_support_ofSubtype, hγ's, Finset.mem_univ, and_true,
          Finset.mem_erase, ne_eq, exists_prop]
      have h1' := isCycle_mul_swap_of_notMem hAc (x := x) (u := u)
        (by simp [hAsupp]) (by simp [hAsupp, hu])
      have h2' := isCycle_swap_mul_of_notMem hGc (x := x) (u := u)
        (by simp [hGsupp]) (by simp [hGsupp, hu])
      refine ⟨A * Equiv.swap x u, Equiv.swap x u * G,
        ⟨h1'.1, by rw [h1'.2, hAsupp, Finset.insert_erase (Finset.mem_univ x)]⟩,
        ⟨h2'.1, by rw [h2'.2, hGsupp, Finset.insert_erase (Finset.mem_univ x)]⟩, ?_⟩
      calc
        (A * Equiv.swap x u) * (Equiv.swap x u * G) =
            A * (Equiv.swap x u * Equiv.swap x u) * G := by simp [mul_assoc]
        _ = A * G := by simp
        _ = Equiv.Perm.ofSubtype (α' * γ') := by simp [A, G]
        _ = Equiv.Perm.ofSubtype σ' := by rw [hmul']
        _ = σ := by
          ext y
          by_cases hy : y = x
          · subst hy; simp [Equiv.Perm.ofSubtype_apply_of_not_mem, hx]
          · simp [σ', Equiv.Perm.ofSubtype_apply_of_mem, hy]
    · push Not at hfix
      have hσsupp : σ.support = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun x ↦ Equiv.Perm.mem_support.mpr (hfix x)
      have hnotcyc : ¬σ.IsCycle := fun hc ↦ hfull ⟨hc, hσsupp⟩
      have split_merge : ∀ (ρ τ : Equiv.Perm α),
          ρ.Disjoint τ → ρ ≠ 1 → τ ≠ 1 →
          ρ ∈ alternatingGroup α → τ ∈ alternatingGroup α →
          ρ * τ = σ →
          ∃ α₁ α₂ : Equiv.Perm α,
            (α₁.IsCycle ∧ α₁.support = Finset.univ) ∧
            (α₂.IsCycle ∧ α₂.support = Finset.univ) ∧
            α₁ * α₂ = σ := by
        intro ρ τ hdisj hρ1 hτ1 hρalt hτalt hmul
        have hS12 : ρ.support ∪ τ.support = Finset.univ := by
          rw [← hdisj.support_mul, hmul, hσsupp]
        have hS1_ge : 2 ≤ ρ.support.card := Equiv.Perm.two_le_card_support_of_ne_one hρ1
        have hS2_ge : 2 ≤ τ.support.card := Equiv.Perm.two_le_card_support_of_ne_one hτ1
        have hsum_card : ρ.support.card + τ.support.card = n := by
          rw [← Finset.card_union_of_disjoint hdisj.disjoint_support, hS12, Finset.card_univ,
            hcard]
        let S₁ := {y : α // y ∈ ρ.support}
        let S₂ := {y : α // y ∈ τ.support}
        have hρ_inv : ∀ y, ρ y ∈ ρ.support ↔ y ∈ ρ.support :=
          fun y ↦ Equiv.Perm.apply_mem_support
        have hτ_inv : ∀ y, τ y ∈ τ.support ↔ y ∈ τ.support :=
          fun y ↦ Equiv.Perm.apply_mem_support
        let ρ' : Equiv.Perm S₁ := ρ.subtypePerm hρ_inv
        let τ' : Equiv.Perm S₂ := τ.subtypePerm hτ_inv
        have hρ_of : Equiv.Perm.ofSubtype ρ' = ρ := by
          ext y
          by_cases hy : y ∈ ρ.support
          · simp [ρ', Equiv.Perm.ofSubtype_apply_of_mem, hy]
          · simp [Equiv.Perm.ofSubtype_apply_of_not_mem, hy, Equiv.Perm.notMem_support.mp hy]
        have hτ_of : Equiv.Perm.ofSubtype τ' = τ := by
          ext y
          by_cases hy : y ∈ τ.support
          · simp [τ', Equiv.Perm.ofSubtype_apply_of_mem, hy]
          · simp [Equiv.Perm.ofSubtype_apply_of_not_mem, hy, Equiv.Perm.notMem_support.mp hy]
        have hρ'alt : ρ' ∈ alternatingGroup S₁ := by
          rw [Equiv.Perm.mem_alternatingGroup, ← Equiv.Perm.sign_ofSubtype ρ', hρ_of]
          exact Equiv.Perm.mem_alternatingGroup.mp hρalt
        have hτ'alt : τ' ∈ alternatingGroup S₂ := by
          rw [Equiv.Perm.mem_alternatingGroup, ← Equiv.Perm.sign_ofSubtype τ', hτ_of]
          exact Equiv.Perm.mem_alternatingGroup.mp hτalt
        obtain ⟨A₁', B₁', ⟨hA₁'c, hA₁'s⟩, ⟨hB₁'c, hB₁'s⟩, hmul₁'⟩ :=
          ih ρ.support.card (by omega) hS1_ge S₁ (Fintype.card_coe ρ.support) ρ' hρ'alt
        obtain ⟨A₂', B₂', ⟨hA₂'c, hA₂'s⟩, ⟨hB₂'c, hB₂'s⟩, hmul₂'⟩ :=
          ih τ.support.card (by omega) hS2_ge S₂ (Fintype.card_coe τ.support) τ' hτ'alt
        let A₁ := Equiv.Perm.ofSubtype A₁'
        let B₁ := Equiv.Perm.ofSubtype B₁'
        let A₂ := Equiv.Perm.ofSubtype A₂'
        let B₂ := Equiv.Perm.ofSubtype B₂'
        have hsupp_sub : ∀ (P : Finset α) (Q : Equiv.Perm {y // y ∈ P}),
            Q.support = Finset.univ → (Equiv.Perm.ofSubtype Q).support = P := by
          intro P Q hQ
          ext y
          rw [Equiv.Perm.mem_support_ofSubtype]
          exact ⟨fun ⟨hy, _⟩ ↦ hy,
            fun hy ↦ ⟨hy, by convert (Finset.ext_iff.mp hQ ⟨y, hy⟩).mpr (Finset.mem_univ _)⟩⟩
        have hA₁s : A₁.support = ρ.support := hsupp_sub _ _ hA₁'s
        have hB₁s : B₁.support = ρ.support := hsupp_sub _ _ hB₁'s
        have hA₂s : A₂.support = τ.support := hsupp_sub _ _ hA₂'s
        have hB₂s : B₂.support = τ.support := hsupp_sub _ _ hB₂'s
        have hDisjA : A₁.Disjoint A₂ :=
          Equiv.Perm.disjoint_iff_disjoint_support.mpr
            (by rw [hA₁s, hA₂s]; exact hdisj.disjoint_support)
        have hDisjB : B₁.Disjoint B₂ :=
          Equiv.Perm.disjoint_iff_disjoint_support.mpr
            (by rw [hB₁s, hB₂s]; exact hdisj.disjoint_support)
        have hDisjA₂B₁ : A₂.Disjoint B₁ :=
          Equiv.Perm.disjoint_iff_disjoint_support.mpr
            (by rw [hA₂s, hB₁s]; exact hdisj.symm.disjoint_support)
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < ρ.support.card)
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < τ.support.card)
        have hmerge₁ := isCycle_mul_swap_disjoint (isCycle_ofSubtype hA₁'c)
          (isCycle_ofSubtype hA₂'c) hDisjA (hA₁s ▸ hu) (hA₂s ▸ hv)
        have hmerge₂ := isCycle_swap_mul_disjoint (isCycle_ofSubtype hB₁'c)
          (isCycle_ofSubtype hB₂'c) hDisjB (hB₁s ▸ hu) (hB₂s ▸ hv)
        refine ⟨(A₁ * A₂) * Equiv.swap u v, Equiv.swap u v * (B₁ * B₂),
          ⟨hmerge₁.1, by rw [hmerge₁.2, hA₁s, hA₂s, hS12]⟩,
          ⟨hmerge₂.1, by rw [hmerge₂.2, hB₁s, hB₂s, hS12]⟩, ?_⟩
        calc
          ((A₁ * A₂) * Equiv.swap u v) * (Equiv.swap u v * (B₁ * B₂)) =
              A₁ * A₂ * (Equiv.swap u v * Equiv.swap u v) * B₁ * B₂ := by simp [mul_assoc]
          _ = A₁ * (A₂ * B₁) * B₂ := by simp [mul_assoc]
          _ = (A₁ * B₁) * (A₂ * B₂) := by rw [hDisjA₂B₁.commute.eq]; simp [mul_assoc]
          _ = Equiv.Perm.ofSubtype (A₁' * B₁') * Equiv.Perm.ofSubtype (A₂' * B₂') := by
            simp [A₁, B₁, A₂, B₂]
          _ = ρ * τ := by rw [hmul₁', hmul₂', hρ_of, hτ_of]
          _ = σ := hmul
      by_cases hodd_cyc : ∃ c ∈ σ.cycleFactorsFinset, Odd c.support.card
      · obtain ⟨c, hc_mem, hc_odd⟩ := hodd_cyc
        have hc_cyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).1
        let τ := σ * c⁻¹
        have hdisj : c.Disjoint τ :=
          (Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hc_mem).symm
        have hmul : c * τ = σ := by
          rw [hdisj.commute.eq]
          simp [τ]
        have hc1 : c ≠ 1 := hc_cyc.ne_one
        have hτ1 : τ ≠ 1 := by
          intro h
          apply hnotcyc
          rw [← hmul, h, mul_one]
          exact hc_cyc
        have hcsign : c.sign = 1 := by
          rw [hc_cyc.sign, hc_odd.neg_one_pow, neg_neg]
        have hcalt : c ∈ alternatingGroup α := Equiv.Perm.mem_alternatingGroup.mpr hcsign
        have hτalt : τ ∈ alternatingGroup α := by
          rw [Equiv.Perm.mem_alternatingGroup]
          have hσs : σ.sign = 1 := Equiv.Perm.mem_alternatingGroup.mp hσ
          rw [← hmul, map_mul, hcsign, one_mul] at hσs
          exact hσs
        exact split_merge c τ hdisj hc1 hτ1 hcalt hτalt hmul
      · push Not at hodd_cyc
        have heven_cyc : ∀ c ∈ σ.cycleFactorsFinset, Even c.support.card :=
          hodd_cyc
        have hcard_even : Even σ.cycleFactorsFinset.card := by
          have hσ_sign : σ.sign = 1 := Equiv.Perm.mem_alternatingGroup.mp hσ
          have hfactors_prod : σ.cycleFactorsFinset.noncommProd id
              (Equiv.Perm.cycleFactorsFinset_mem_commute σ) = σ :=
            Equiv.Perm.cycleFactorsFinset_noncommProd σ
          have hsign_prod : σ.sign = (-1 : ℤˣ) ^ σ.cycleFactorsFinset.card := by
            conv_lhs => rw [← hfactors_prod]
            rw [Finset.map_noncommProd]
            have hconst : ∀ c ∈ σ.cycleFactorsFinset, Equiv.Perm.sign c = (-1 : ℤˣ) := by
              intro c hc
              have hc_cyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
              rw [hc_cyc.sign, (heven_cyc c hc).neg_one_pow]
            rw [Finset.noncommProd_eq_prod]
            simp only [id_eq]
            rw [Finset.prod_congr rfl fun c hc ↦ hconst c hc]
            simp
          rw [hsign_prod] at hσ_sign
          by_contra hodd_card
          rw [Nat.not_even_iff_odd] at hodd_card
          rw [hodd_card.neg_one_pow] at hσ_sign
          exact absurd hσ_sign (by decide)
        have hcard_ne0 : σ.cycleFactorsFinset.card ≠ 0 := by
          intro h0
          rw [Finset.card_eq_zero, Equiv.Perm.cycleFactorsFinset_eq_empty_iff] at h0
          exact h1 h0
        have hcard_ne1 : σ.cycleFactorsFinset.card ≠ 1 := by
          intro h1'
          obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1'
          exact hnotcyc (Equiv.Perm.cycleFactorsFinset_eq_singleton_iff.mp hc).1
        have hcard_ge2 : 2 ≤ σ.cycleFactorsFinset.card := by omega
        rcases eq_or_lt_of_le hcard_ge2 with hcard2 | hcard_gt2
        · obtain ⟨c₁, c₂, hne, hset⟩ := Finset.card_eq_two.mp hcard2.symm
          have hc₁_mem : c₁ ∈ σ.cycleFactorsFinset := by rw [hset]; simp
          have hc₂_mem : c₂ ∈ σ.cycleFactorsFinset := by rw [hset]; simp
          have hc₁_cyc : c₁.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁_mem).1
          have hc₂_cyc : c₂.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₂_mem).1
          have hdisj : c₁.Disjoint c₂ :=
            Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc₁_mem hc₂_mem hne
          have hprod : c₁ * c₂ = σ := by
            have hnp := Equiv.Perm.cycleFactorsFinset_noncommProd σ
            have hmul_er := Finset.mul_noncommProd_erase σ.cycleFactorsFinset hc₁_mem id
              (Equiv.Perm.cycleFactorsFinset_mem_commute σ)
            have her : σ.cycleFactorsFinset.erase c₁ = {c₂} := by
              ext x
              simp only [Finset.mem_erase, hset, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨hx1, hx2⟩ ↦ hx2.resolve_left hx1,
                fun h ↦ ⟨h ▸ hne.symm, Or.inr h⟩⟩
            have h2 : (σ.cycleFactorsFinset.erase c₁).noncommProd id
                ((Equiv.Perm.cycleFactorsFinset_mem_commute σ).mono
                  (Finset.coe_subset.mpr (Finset.erase_subset _ _))) = c₂ := by
              rw [Finset.noncommProd_congr her (fun _ _ ↦ rfl), Finset.noncommProd_singleton]
              rfl
            rw [← hnp, ← hmul_er, h2]
            rfl
          have hS12 : c₁.support ∪ c₂.support = Finset.univ := by
            rw [← hdisj.support_mul, hprod, hσsupp]
          have hsum_card : c₁.support.card + c₂.support.card = n := by
            rw [← Finset.card_union_of_disjoint hdisj.disjoint_support, hS12, Finset.card_univ,
              hcard]
          obtain ⟨a, ha_eq⟩ := heven_cyc c₁ hc₁_mem
          obtain ⟨b, hb_eq⟩ := heven_cyc c₂ hc₂_mem
          have ha1 : 1 ≤ a := by have := hc₁_cyc.two_le_card_support; omega
          have hb1 : 1 ≤ b := by have := hc₂_cyc.two_le_card_support; omega
          have hc₁_card : c₁.support.card = 2 * a := by omega
          have hc₂_card : c₂.support.card = 2 * b := by omega
          obtain ⟨u₀, hu₀⟩ := hc₁_cyc.nonempty_support
          obtain ⟨v₀, hv₀⟩ := hc₂_cyc.nonempty_support
          obtain ⟨e₁, he₁⟩ := cycleEquivOfSupport hc₁_cyc u₀ hu₀
          obtain ⟨e₂, he₂⟩ := cycleEquivOfSupport hc₂_cyc v₀ hv₀
          let e₁' : Fin (2 * a) ≃ c₁.support := (finCongr hc₁_card.symm).trans e₁
          let e₂' : Fin (2 * b) ≃ c₂.support := (finCongr hc₂_card.symm).trans e₂
          let fsum : Fin (2 * a) ⊕ Fin (2 * b) → α := fun x ↦
            match x with
            | Sum.inl i => (e₁' i).1
            | Sum.inr j => (e₂' j).1
          have hf_inj : Function.Injective fsum := by
            intro x y hxy
            rcases x with i | j <;> rcases y with i' | j'
            · exact congrArg Sum.inl (e₁'.injective (Subtype.ext hxy))
            · exfalso
              dsimp only [fsum] at hxy
              exact Finset.disjoint_left.mp hdisj.disjoint_support (e₁' i).2 (hxy ▸ (e₂' j').2)
            · exfalso
              dsimp only [fsum] at hxy
              exact Finset.disjoint_right.mp hdisj.disjoint_support (e₂' j).2 (hxy ▸ (e₁' i').2)
            · exact congrArg Sum.inr (e₂'.injective (Subtype.ext hxy))
          have hf_bij : Function.Bijective fsum :=
            (Fintype.bijective_iff_injective_and_card fsum).mpr ⟨hf_inj, by simp [hcard]; omega⟩
          let e : Fin (2 * a) ⊕ Fin (2 * b) ≃ α := Equiv.ofBijective fsum hf_bij
          have he_conj : e.permCongr
              (Equiv.Perm.sumCongrHom (Fin (2 * a)) (Fin (2 * b))
                (finRotate (2 * a), finRotate (2 * b))) = σ := by
            have hfin_rot : ∀ {p q : ℕ} (hpq : p = q) (r : Fin p),
                finCongr hpq (finRotate p r) = finRotate q (finCongr hpq r) := by
              rintro p _ rfl r; rfl
            ext z
            obtain ⟨x, rfl⟩ := e.surjective z
            simp only [Equiv.permCongr_apply, e.symm_apply_apply, Equiv.Perm.sumCongrHom_apply,
              Equiv.Perm.sumCongr_apply]
            have he_app : ∀ w, e w = fsum w := fun _ ↦ rfl
            rcases x with i | j
            · rw [Sum.map_inl, he_app, he_app]
              have hc₂_fix : c₂ (e₁' i).1 = (e₁' i).1 :=
                Equiv.Perm.notMem_support.mp
                  (Finset.disjoint_left.mp hdisj.disjoint_support (e₁' i).2)
              rw [← hprod, Equiv.Perm.mul_apply]
              dsimp only [fsum]
              rw [hc₂_fix]
              have hrot : c₁ (e₁' i).1 = (e₁' (finRotate (2 * a) i)).1 := by
                change c₁ (e₁ (finCongr hc₁_card.symm i)).1 =
                  (e₁ (finCongr hc₁_card.symm (finRotate (2 * a) i))).1
                rw [he₁ (finCongr hc₁_card.symm i), hfin_rot hc₁_card.symm i]
              exact hrot.symm
            · rw [Sum.map_inr, he_app, he_app]
              have hc₂j_mem : c₂ (e₂' j).1 ∈ c₂.support :=
                Equiv.Perm.apply_mem_support.mpr (e₂' j).2
              have hc₁_fix : c₁ (c₂ (e₂' j).1) = c₂ (e₂' j).1 :=
                Equiv.Perm.notMem_support.mp
                  (Finset.disjoint_right.mp hdisj.disjoint_support hc₂j_mem)
              rw [← hprod, Equiv.Perm.mul_apply]
              dsimp only [fsum]
              rw [hc₁_fix]
              have hrot : c₂ (e₂' j).1 = (e₂' (finRotate (2 * b) j)).1 := by
                change c₂ (e₂ (finCongr hc₂_card.symm j)).1 =
                  (e₂ (finCongr hc₂_card.symm (finRotate (2 * b) j))).1
                rw [he₂ (finCongr hc₂_card.symm j), hfin_rot hc₂_card.symm j]
              exact hrot.symm
          obtain ⟨β₁, β₂, hβ₁, hβ₂, hβmul⟩ := two_even_cycles_sum_model ha1 hb1
          refine ⟨e.permCongr β₁, e.permCongr β₂,
            ⟨isCycle_permCongr e hβ₁.1, ?_⟩, ⟨isCycle_permCongr e hβ₂.1, ?_⟩, ?_⟩
          · ext y
            simp only [Equiv.Perm.mem_support, Equiv.permCongr_apply, Finset.mem_univ, iff_true]
            intro hy
            have hm : e.symm y ∈ β₁.support := hβ₁.2 ▸ Finset.mem_univ _
            exact (Equiv.Perm.mem_support.mp hm)
              (e.injective (hy.trans (e.apply_symm_apply y).symm))
          · ext y
            simp only [Equiv.Perm.mem_support, Equiv.permCongr_apply, Finset.mem_univ, iff_true]
            intro hy
            have hm : e.symm y ∈ β₂.support := hβ₂.2 ▸ Finset.mem_univ _
            exact (Equiv.Perm.mem_support.mp hm)
              (e.injective (hy.trans (e.apply_symm_apply y).symm))
          · rw [← Equiv.permCongr_mul, hβmul, he_conj]
        · have hcard4 : 4 ≤ σ.cycleFactorsFinset.card := by
            obtain ⟨m, hm⟩ := hcard_even
            omega
          have hne0 : σ.cycleFactorsFinset.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨c₁, hc₁_mem⟩ := hne0
          have hne1 : (σ.cycleFactorsFinset.erase c₁).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hc₁_mem]
            omega
          obtain ⟨c₂, hc₂_er⟩ := hne1
          have hc₂_mem : c₂ ∈ σ.cycleFactorsFinset := Finset.mem_of_mem_erase hc₂_er
          have hc₁₂_ne : c₁ ≠ c₂ := (Finset.ne_of_mem_erase hc₂_er).symm
          have hc₁_cyc : c₁.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁_mem).1
          have hc₂_cyc : c₂.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₂_mem).1
          have hdisj₁₂ : c₁.Disjoint c₂ :=
            Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc₁_mem hc₂_mem hc₁₂_ne
          let s' := (σ.cycleFactorsFinset.erase c₁).erase c₂
          have hs'_sub : s' ⊆ σ.cycleFactorsFinset :=
            (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
          have hcomm_s' : (s' : Set (Equiv.Perm α)).Pairwise Commute :=
            (Equiv.Perm.cycleFactorsFinset_mem_commute σ).mono (Finset.coe_subset.mpr hs'_sub)
          let ρ := c₁ * c₂
          let τ := s'.noncommProd id hcomm_s'
          have hdisj_ρτ : ρ.Disjoint τ := by
            refine Equiv.Perm.Disjoint.mul_left ?_ ?_
            · exact Equiv.Perm.disjoint_noncommProd_right hcomm_s' fun c hc ↦
                Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc₁_mem
                  (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
                  (fun h ↦ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)) h.symm)
            · exact Equiv.Perm.disjoint_noncommProd_right hcomm_s' fun c hc ↦
                Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc₂_mem
                  (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
                  (fun h ↦ (Finset.ne_of_mem_erase hc) h.symm)
          have hmul_ρτ : ρ * τ = σ := by
            have h1 := Finset.mul_noncommProd_erase σ.cycleFactorsFinset hc₁_mem id
              (Equiv.Perm.cycleFactorsFinset_mem_commute σ)
            have h2 := Finset.mul_noncommProd_erase (σ.cycleFactorsFinset.erase c₁) hc₂_er id
              ((Equiv.Perm.cycleFactorsFinset_mem_commute σ).mono
                (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
            rw [← Equiv.Perm.cycleFactorsFinset_noncommProd σ, ← h1, ← h2]
            simp only [ρ, τ, id_eq, mul_assoc]
            rfl
          have hρ1 : ρ ≠ 1 := by
            intro h
            have hs : ρ.support = c₁.support ∪ c₂.support := hdisj₁₂.support_mul
            rw [h, Equiv.Perm.support_one] at hs
            obtain ⟨u, hu⟩ := hc₁_cyc.nonempty_support
            have : u ∈ (∅ : Finset α) := hs ▸ Finset.mem_union_left _ hu
            simp at this
          have hτ1 : τ ≠ 1 := by
            have hs'_pos : 0 < s'.card := by
              simp only [s', Finset.card_erase_of_mem hc₂_er, Finset.card_erase_of_mem hc₁_mem]
              omega
            obtain ⟨c₃, hc₃⟩ := Finset.card_pos.mp hs'_pos
            have hc₃_mem : c₃ ∈ σ.cycleFactorsFinset :=
              Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc₃)
            have hc₃_cyc : c₃.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₃_mem).1
            have hdisj_s' : (s' : Set (Equiv.Perm α)).Pairwise Equiv.Perm.Disjoint :=
              (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ).mono
                (Finset.coe_subset.mpr hs'_sub)
            have hτ_supp : τ.support = s'.biUnion Equiv.Perm.support :=
              Equiv.Perm.support_noncommProd hdisj_s'
            intro h
            rw [h, Equiv.Perm.support_one] at hτ_supp
            obtain ⟨u, hu⟩ := hc₃_cyc.nonempty_support
            have : u ∈ (∅ : Finset α) :=
              hτ_supp ▸ Finset.mem_biUnion.mpr ⟨c₃, hc₃, hu⟩
            simp at this
          have hc₁_sign : c₁.sign = -1 := by
            rw [hc₁_cyc.sign, (heven_cyc c₁ hc₁_mem).neg_one_pow]
          have hc₂_sign : c₂.sign = -1 := by
            rw [hc₂_cyc.sign, (heven_cyc c₂ hc₂_mem).neg_one_pow]
          have hρ_sign : ρ.sign = 1 := by simp [ρ, hc₁_sign, hc₂_sign]
          have hρalt : ρ ∈ alternatingGroup α := Equiv.Perm.mem_alternatingGroup.mpr hρ_sign
          have hτalt : τ ∈ alternatingGroup α := by
            rw [Equiv.Perm.mem_alternatingGroup]
            have hσs : σ.sign = 1 := Equiv.Perm.mem_alternatingGroup.mp hσ
            rw [← hmul_ρτ, map_mul, hρ_sign, one_mul] at hσs
            exact hσs
          exact split_merge ρ τ hdisj_ρτ hρ1 hτ1 hρalt hτalt hmul_ρτ

/-- For `2 ≤ d`, every even permutation on `Fin d` is a product of two full `d`-cycles. -/
theorem exists_two_fullCycles_mul_eq {d : ℕ} (hd : 2 ≤ d)
    {σ : Equiv.Perm (Fin d)} (hσ : σ ∈ alternatingGroup (Fin d)) :
    ∃ α₁ α₂ : Equiv.Perm (Fin d),
      (α₁.IsCycle ∧ α₁.support = Finset.univ) ∧
      (α₂.IsCycle ∧ α₂.support = Finset.univ) ∧
      α₁ * α₂ = σ :=
  exists_two_fullCycles_mul_eq_aux d hd (Fin d) (Fintype.card_fin d) σ hσ

/-- For `2 ≤ d`, every even permutation `σ` on `Fin d` factors as `α * paperConj α β` for a
full `d`-cycle `α` and some `β : Equiv.Perm (Fin d)`. -/
theorem exists_fullCycle_mul_paperConj_eq {d : ℕ} (hd : 2 ≤ d)
    {σ : Equiv.Perm (Fin d)} (hσ : σ ∈ alternatingGroup (Fin d)) :
    ∃ α β : Equiv.Perm (Fin d),
      α.IsCycle ∧ α.support = Finset.univ ∧ α * paperConj α β = σ := by
  obtain ⟨α₁, α₂, ⟨h₁c, h₁s⟩, ⟨h₂c, h₂s⟩, hmul⟩ := exists_two_fullCycles_mul_eq hd hσ
  have hconj : IsConj α₁ α₂ := h₁c.isConj h₂c (by rw [h₁s, h₂s])
  obtain ⟨β, hβ⟩ := isConj_iff_exists_paperConj.mp hconj
  exact ⟨α₁, β, h₁c, h₁s, by rw [hβ, hmul]⟩

end Papers.arxiv_2402_08501
