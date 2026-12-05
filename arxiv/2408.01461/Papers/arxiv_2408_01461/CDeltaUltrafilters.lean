module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AliReza Olfati and Eliza Wajch,
   "Characterizations of $\mathbb{N}$-compactness and realcompactness via ultrafilters in the
   absence of the axiom of choice", arXiv:2408.01461 (v1), https://arxiv.org/abs/2408.01461.
   Original paper copyright (c) 2024 AliReza Olfati and Eliza Wajch, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2408_01461.HerrlichChew

/-!
# A $c_\delta$-Modification of the Herrlich--Chew Theorem

This module formalizes Section 4 of Olfati and Wajch (`arXiv:2408.01461v1`), proving:

1. **Lemma 4.1** (`CountableMultipleChoice.deltaFamily_deltaFamily_eq`): under $\mathbf{CMC}$,
   for any family $\mathcal{A}$ of subsets closed under finite unions and finite intersections,
   $\mathcal{A}_{\delta\delta} = \mathcal{A}_\delta$.
2. **Theorem 4.2 / Theorem 1.7(iv)**
   (`IsNCompactSpace.hasNoFreeCIPSetUltrafilter_cDeltaSets` and
   `CountableMultipleChoice.isNCompactSpace_of_hasNoFreeCIPSetUltrafilter_cDeltaSets`): in
   $\mathbf{ZF}$, every $\mathbb{N}$-compact space has every $c_\delta$-ultrafilter with the
   countable intersection property fixed; under $\mathbf{CMC}$, the converse holds for every
   zero-dimensional $T_1$ space.

## Main declarations

- `CountableMultipleChoice.deltaFamily_deltaFamily_eq`
- `IsNCompactSpace.hasNoFreeCIPSetUltrafilter_cDeltaSets`
- `CountableMultipleChoice.isNCompactSpace_of_hasNoFreeCIPSetUltrafilter_cDeltaSets`
- `CountableMultipleChoice.isNCompactSpace_iff_hasNoFreeCIPSetUltrafilter_cDeltaSets`

## Source correspondence

- `main.tex` (`\label{s4:l1}`):
  `CountableMultipleChoice.deltaFamily_deltaFamily_eq`.
- `\label{s4:t2}` & `\label{s1:t7}` item (iv):
  `IsNCompactSpace.hasNoFreeCIPSetUltrafilter_cDeltaSets`,
  `CountableMultipleChoice.isNCompactSpace_of_hasNoFreeCIPSetUltrafilter_cDeltaSets`,
  `CountableMultipleChoice.isNCompactSpace_iff_hasNoFreeCIPSetUltrafilter_cDeltaSets`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01461

open Filter Function Set Topology TopologicalSpace

universe u

/-! ### 1. Idempotence of $\mathcal{A}_\delta$ under $\mathbf{CMC}$ (Lemma 4.1) -/

/-- **Lemma 4.1**: Under `CountableMultipleChoice.{u}`, if $\mathcal{A} \subseteq \mathcal{P}(X)$
is closed under binary unions and binary intersections, then $\mathcal{A}_{\delta\delta} =
\mathcal{A}_\delta$. -/
theorem CountableMultipleChoice.deltaFamily_deltaFamily_eq
    (hCMC : CountableMultipleChoice.{u}) {X : Type u} {𝒜 : Set (Set X)}
    (hunion : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∪ B ∈ 𝒜)
    (hinter : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∩ B ∈ 𝒜) :
    deltaFamily (deltaFamily 𝒜) = deltaFamily 𝒜 := by
  refine Subset.antisymm (fun A hA ↦ ?_) (subset_deltaFamily (deltaFamily 𝒜))
  obtain ⟨An, hAn, rfl⟩ := mem_deltaFamily_iff_exists_nat_iInter.mp hA
  let ℬ : ℕ → Set (Set (Set X)) := fun n ↦
    {𝒰 : Set (Set X) | 𝒰 ⊆ 𝒜 ∧ 𝒰.Countable ∧ 𝒰.Nonempty ∧ An n = ⋂₀ 𝒰}
  have hℬ_ne : ∀ n : ℕ, (ℬ n).Nonempty := fun n ↦ hAn n
  obtain ⟨ℱ, hℱ⟩ := countableMultipleChoice_iff_finset.mp hCMC ℬ hℬ_ne
  let 𝒰n : ℕ → Set (Set X) := fun n ↦ ⋃₀ ↑(ℱ n)
  have h𝒰n : ∀ n : ℕ, 𝒰n n ⊆ 𝒜 ∧ (𝒰n n).Countable ∧ (𝒰n n).Nonempty := fun n ↦ by
    refine ⟨fun B hB ↦ ?_, ?_, ?_⟩
    · obtain ⟨𝒰, h𝒰F, hB𝒰⟩ := mem_sUnion.mp hB
      exact ((hℱ n).2 h𝒰F).1 hB𝒰
    · exact (ℱ n).finite_toSet.countable.sUnion fun 𝒰 h𝒰F ↦ ((hℱ n).2 h𝒰F).2.1
    · obtain ⟨𝒰₀, h𝒰₀⟩ := (hℱ n).1
      obtain ⟨B₀, hB₀⟩ := ((hℱ n).2 h𝒰₀).2.2.1
      exact ⟨B₀, mem_sUnion.mpr ⟨𝒰₀, h𝒰₀, hB₀⟩⟩
  have hAn_eq : ∀ n : ℕ, An n = ⋂₀ (𝒰n n) := fun n ↦ by
    refine Subset.antisymm (subset_sInter fun B hB ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨𝒰, h𝒰F, hB𝒰⟩ := mem_sUnion.mp hB
      rw [((hℱ n).2 h𝒰F).2.2.2]; exact sInter_subset_of_mem hB𝒰
    · obtain ⟨𝒰₀, h𝒰₀⟩ := (hℱ n).1
      rw [((hℱ n).2 h𝒰₀).2.2.2]
      exact mem_sInter.mpr fun B hB ↦ mem_sInter.mp hx B (mem_sUnion.mpr ⟨𝒰₀, h𝒰₀, hB⟩)
  obtain ⟨V, hV_mem, hV_eq⟩ := hCMC.deltaDeltaPrinciple X 𝒜 hunion hinter 𝒰n h𝒰n
  have hInter_eq : (⋂ n : ℕ, An n) = ⋂ k : ℕ, V (Nat.unpair k).1 (Nat.unpair k).2 := by
    ext x; simp only [mem_iInter]
    refine ⟨fun hx k ↦ ?_, fun hx n ↦ ?_⟩
    · have hxn := hx (Nat.unpair k).2
      rw [hAn_eq, hV_eq] at hxn
      exact mem_iInter.mp hxn (Nat.unpair k).1
    · rw [hAn_eq, hV_eq]; refine mem_iInter.mpr fun m ↦ ?_
      simpa [Nat.unpair_pair] using hx (Nat.pair m n)
  rw [hInter_eq]
  exact iInter_mem_deltaFamily fun k ↦ hV_mem _ _

/-! ### 2. $c_\delta$-Ultrafilter Characterization of $\mathbb{N}$-Compactness (Theorem 4.2) -/

/-- **Theorem 4.2(i)** (in $\mathbf{ZF}$): if a zero-dimensional $T_1$ space $\mathbf{X}$ is
$\mathbb{N}$-compact, then every $c_\delta$-ultrafilter with the countable intersection property
in $\mathbf{X}$ is fixed. -/
theorem IsNCompactSpace.hasNoFreeCIPSetUltrafilter_cDeltaSets {X : Type u}
    [TopologicalSpace X] [ZeroDimensionalSpace X] [T1Space X] (hX : IsNCompactSpace X) :
    HasNoFreeCIPSetUltrafilter (cDeltaSets X) := by
  intro 𝒰 h𝒰 hcip hfree
  let 𝒰s : Set (Set X) := {V ∈ clopenSets X | ∃ U ∈ 𝒰, U ⊆ V}
  have h𝒰s_base : IsSetFilterBase (clopenSets X) 𝒰s := by
    refine ⟨?_, fun _ h ↦ h.1, ?_⟩
    · obtain ⟨U, hU⟩ := h𝒰.1.1.1; exact ⟨univ, univ_mem_clopenSets, U, hU, subset_univ U⟩
    · rintro V₁ ⟨hV₁, U₁, hU₁, hUV₁⟩ V₂ ⟨hV₂, U₂, hU₂, hUV₂⟩
      have hU₁₂ : U₁ ∩ U₂ ∈ 𝒰 :=
        h𝒰.1.inter_mem (fun _ hA _ hB ↦ inter_mem_cDeltaSets hA hB) hU₁ hU₂
      exact ⟨V₁ ∩ V₂, ⟨inter_mem_clopenSets hV₁ hV₂, U₁ ∩ U₂, hU₁₂,
        inter_subset_inter hUV₁ hUV₂⟩, (h𝒰.1.1.nonempty_of_mem hU₁₂).mono
          (inter_subset_inter hUV₁ hUV₂), Subset.rfl⟩
  have h𝒰s_ultra : IsSetUltrafilter (clopenSets X) 𝒰s := by
    refine (isSetUltrafilter_iff_forall_inter_nonempty
      (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) h𝒰s_base).mpr fun V hVc hmeet ↦ ?_
    refine ⟨hVc, V, ?_, Subset.rfl⟩
    by_contra hV_not
    have hnot_all : ¬ ∀ U ∈ 𝒰, (V ∩ U).Nonempty := fun hall ↦
      hV_not (((isSetUltrafilter_iff_forall_inter_nonempty
        (fun _ hA _ hB ↦ inter_mem_cDeltaSets hA hB) h𝒰.1.1).mp h𝒰)
        V (clopenSets_subset_cDeltaSets hVc) hall)
    push Not at hnot_all
    obtain ⟨U₀, hU₀, hdisj⟩ := hnot_all
    have hU₀_sub : U₀ ⊆ Vᶜ := fun x hxU hxV ↦
      not_nonempty_iff_eq_empty.mpr hdisj ⟨x, hxV, hxU⟩
    obtain ⟨x, hxV, hxVc⟩ := hmeet Vᶜ ⟨hVc.compl, U₀, hU₀, hU₀_sub⟩
    exact hxVc hxV
  have h𝒰s_cip : HasCountableIntersectionProperty 𝒰s := by
    rw [hasCountableIntersectionProperty_iff]; intro V hV
    choose U hU hUV using fun n ↦ (hV n).2
    exact (hcip U hU).mono (iInter_mono hUV)
  have h𝒰s_not_free : ¬ IsFreeSetFilter 𝒰s :=
    (isNCompactSpace_iff_hasNoFreeCIPSetUltrafilter_clopenSets X).mp hX 𝒰s h𝒰s_ultra h𝒰s_cip
  obtain ⟨p, hp⟩ := not_isFreeSetFilter_iff_isFixedSetFilter.mp h𝒰s_not_free
  have hp_inter : p ∈ ⋂₀ 𝒰 := by
    rw [mem_sInter]; intro U hU
    obtain ⟨Un, hUn_clopen, hUeq⟩ := mem_cDeltaSets_iff_exists_nat_isClopen.mp (h𝒰.1.1.2.1 hU)
    refine hUeq ▸ mem_iInter.mpr fun n ↦ mem_sInter.mp hp (Un n) ?_
    exact ⟨hUn_clopen n, U, hU, hUeq ▸ iInter_subset Un n⟩
  rw [hfree] at hp_inter
  exact hp_inter

/-- **Theorem 4.2(ii)** (in $\mathbf{ZF + CMC}$): under `CountableMultipleChoice.{u}`, if every
$c_\delta$-ultrafilter with the countable intersection property in a zero-dimensional $T_1$ space
$\mathbf{X}$ is fixed, then $\mathbf{X}$ is $\mathbb{N}$-compact. -/
theorem CountableMultipleChoice.isNCompactSpace_of_hasNoFreeCIPSetUltrafilter_cDeltaSets
    (hCMC : CountableMultipleChoice.{u}) {X : Type u}
    [TopologicalSpace X] [ZeroDimensionalSpace X] [T1Space X]
    (hnofree : HasNoFreeCIPSetUltrafilter (cDeltaSets X)) : IsNCompactSpace X := by
  rw [isNCompactSpace_iff_hasNoFreeCIPSetUltrafilter_clopenSets]
  intro 𝒰 h𝒰 hcip hfree
  let 𝒱 : Set (Set X) := {V ∈ cDeltaSets X | ∃ U ∈ deltaFamily 𝒰, U ⊆ V}
  have h𝒰_sub_𝒱 : 𝒰 ⊆ 𝒱 := fun U hU ↦
    ⟨clopenSets_subset_cDeltaSets (h𝒰.1.1.2.1 hU), U, subset_deltaFamily 𝒰 hU, Subset.rfl⟩
  have h𝒱_base : IsSetFilterBase (cDeltaSets X) 𝒱 := by
    refine ⟨?_, fun _ h ↦ h.1, ?_⟩
    · obtain ⟨U, hU⟩ := h𝒰.1.1.1; exact ⟨U, h𝒰_sub_𝒱 hU⟩
    · rintro V₁ ⟨hV₁, U₁, hU₁, hUV₁⟩ V₂ ⟨hV₂, U₂, hU₂, hUV₂⟩
      have hU₁₂ : U₁ ∩ U₂ ∈ deltaFamily 𝒰 := inter_mem_deltaFamily hU₁ hU₂
      have hU₁₂_ne : (U₁ ∩ U₂).Nonempty :=
        hasCountableIntersectionProperty_iff_forall_mem_deltaFamily_nonempty.mp hcip _ hU₁₂
      exact ⟨V₁ ∩ V₂, ⟨inter_mem_cDeltaSets hV₁ hV₂, U₁ ∩ U₂, hU₁₂,
        inter_subset_inter hUV₁ hUV₂⟩, hU₁₂_ne.mono (inter_subset_inter hUV₁ hUV₂), Subset.rfl⟩
  have h𝒱_ultra : IsSetUltrafilter (cDeltaSets X) 𝒱 := by
    refine (isSetUltrafilter_iff_forall_inter_nonempty
      (fun _ hA _ hB ↦ inter_mem_cDeltaSets hA hB) h𝒱_base).mpr fun A hAc hmeet ↦ ?_
    refine ⟨hAc, ?_⟩
    by_contra hA_not
    obtain ⟨An, hAn_clopen, rfl⟩ := mem_cDeltaSets_iff_exists_nat_isClopen.mp hAc
    have hex_not : ∃ n : ℕ, An n ∉ 𝒰 := by
      by_contra hall; push Not at hall
      exact hA_not ⟨⋂ n, An n, iInter_mem_deltaFamily hall, Subset.rfl⟩
    obtain ⟨n₀, hn₀⟩ := hex_not
    have hnot_all : ¬ ∀ U ∈ 𝒰, (An n₀ ∩ U).Nonempty := fun hall ↦
      hn₀ (((isSetUltrafilter_iff_forall_inter_nonempty
        (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) h𝒰.1.1).mp h𝒰) (An n₀) (hAn_clopen n₀) hall)
    push Not at hnot_all
    obtain ⟨U₀, hU₀, hdisj⟩ := hnot_all
    obtain ⟨x, hxA, hxU₀⟩ := hmeet U₀ (h𝒰_sub_𝒱 hU₀)
    exact not_nonempty_iff_eq_empty.mpr hdisj ⟨x, mem_iInter.mp hxA n₀, hxU₀⟩
  have h𝒱_free : IsFreeSetFilter 𝒱 := by
    rw [isFreeSetFilter_iff, eq_empty_iff_forall_notMem]; intro x hx
    have hx𝒰 : x ∈ ⋂₀ 𝒰 := mem_sInter.mpr fun U hU ↦ mem_sInter.mp hx U (h𝒰_sub_𝒱 hU)
    rw [hfree] at hx𝒰; exact hx𝒰
  have h𝒰_union : ∀ A ∈ 𝒰, ∀ B ∈ 𝒰, A ∪ B ∈ 𝒰 := fun A hA B hB ↦
    h𝒰.1.2 A hA (A ∪ B) (union_mem_clopenSets (h𝒰.1.1.2.1 hA) (h𝒰.1.1.2.1 hB)) subset_union_left
  have h𝒰_inter : ∀ A ∈ 𝒰, ∀ B ∈ 𝒰, A ∩ B ∈ 𝒰 := fun A hA B hB ↦
    h𝒰.1.inter_mem (fun _ hC _ hD ↦ inter_mem_clopenSets hC hD) hA hB
  have h𝒱_cip : HasCountableIntersectionProperty 𝒱 := by
    rw [hasCountableIntersectionProperty_iff]; intro V hV
    let 𝒜 : ℕ → Set (Set X) := fun n ↦ {U ∈ deltaFamily 𝒰 | U ⊆ V n}
    have h𝒜_ne : ∀ n : ℕ, (𝒜 n).Nonempty := fun n ↦ (hV n).2
    obtain ⟨ℱ, hℱ⟩ := countableMultipleChoice_iff_finset.mp hCMC 𝒜 h𝒜_ne
    let U : ℕ → Set X := fun n ↦ ⋂₀ ↑(ℱ n)
    have hU_mem : ∀ n : ℕ, U n ∈ deltaFamily 𝒰 := fun n ↦
      sInter_mem_of_finite (fun _ hA _ hB ↦ inter_mem_deltaFamily hA hB)
        (ℱ n).finite_toSet (Finset.coe_nonempty.mpr (hℱ n).1) fun A hA ↦ ((hℱ n).2 hA).1
    have hU_sub : ∀ n : ℕ, U n ⊆ V n := fun n ↦ by
      obtain ⟨A₀, hA₀⟩ := (hℱ n).1
      exact (sInter_subset_of_mem hA₀).trans ((hℱ n).2 hA₀).2
    let W : Set X := ⋂ n : ℕ, U n
    have hW_mem : W ∈ deltaFamily 𝒰 := by
      rw [← hCMC.deltaFamily_deltaFamily_eq h𝒰_union h𝒰_inter]
      exact iInter_mem_deltaFamily hU_mem
    have hW_ne : W.Nonempty :=
      hasCountableIntersectionProperty_iff_forall_mem_deltaFamily_nonempty.mp hcip W hW_mem
    exact hW_ne.mono (iInter_mono hU_sub)
  exact hnofree 𝒱 h𝒱_ultra h𝒱_cip h𝒱_free

/-- **Theorem 4.2 / Theorem 1.7(iv)** (full equivalence under $\mathbf{CMC}$). -/
theorem CountableMultipleChoice.isNCompactSpace_iff_hasNoFreeCIPSetUltrafilter_cDeltaSets
    (hCMC : CountableMultipleChoice.{u}) (X : Type u)
    [TopologicalSpace X] [ZeroDimensionalSpace X] [T1Space X] :
    IsNCompactSpace X ↔ HasNoFreeCIPSetUltrafilter (cDeltaSets X) :=
  ⟨IsNCompactSpace.hasNoFreeCIPSetUltrafilter_cDeltaSets,
   hCMC.isNCompactSpace_of_hasNoFreeCIPSetUltrafilter_cDeltaSets⟩

end Papers.arxiv_2408_01461
