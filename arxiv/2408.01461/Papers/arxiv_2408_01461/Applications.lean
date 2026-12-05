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

public import Papers.arxiv_2408_01461.HewittTheorem

/-!
# Applications to Lindelöf Spaces, Countable Unions, and Hereditary Compactness

This module formalizes Section 6 of Olfati and Wajch (`arXiv:2408.01461v1`), proving:

1. **Theorem 6.1** (`isNCompactSpace_of_zeroDimensionalSpace_lindelofSpace_t1` and
   `CountableMultipleChoice.isRealcompactSpace_of_t35Space_lindelofSpace`): every zero-dimensional
   Lindelöf $T_1$ space is $\mathbb{N}$-compact (and realcompact) in $\mathbf{ZF}$, and every
   Tychonoff Lindelöf space is realcompact in $\mathbf{ZF + CMC}$.
2. **Lemma 6.2 & Theorem 6.3**
   (`CountableMultipleChoice.exists_clopen_iInter_eq_of_isStronglyZeroDimensional` and
   `CountableMultipleChoice.isNCompactSpace_of_isStronglyZeroDimensionalSpace_isRealcompactSpace`):
   in $\mathbf{ZF + CMC}$, every strongly zero-dimensional realcompact space is
   $\mathbb{N}$-compact.
3. **Theorem 6.4** (`IsZEmbedded`,
   `CountableMultipleChoice.isRealcompactSpace_of_countable_union_isZEmbedded`): in
   $\mathbf{ZF + CMC}$, a Tychonoff space that is a countable union of $z$-embedded realcompact
   subspaces is realcompact.
4. **Definition 6.5, Propositions 6.6--6.7, Theorem 6.8, Corollary 6.9** (`IsTwoEmbedded`,
   `IsCDeltaEmbedded`,
   `CountableMultipleChoice.isNCompactSpace_of_countable_union_isCDeltaEmbedded`,
   `CountableMultipleChoice.isNCompactSpace_of_countable_union_isTwoEmbedded`): analogues for
   countable unions of $c_\delta$-embedded and $\mathbf{2}$-embedded $\mathbb{N}$-compact
   subspaces.
5. **Theorem 6.10** (`isRealcompactSpace_of_union_isCompact`,
   `isNCompactSpace_of_union_isCompact`): in $\mathbf{ZF}$, adding a compact subspace preserves
   realcompactness and $\mathbb{N}$-compactness.
6. **Definition 6.11, Theorem 6.12, Corollary 6.13** (`IsHereditarilyRealcompactSpace`,
   `IsHereditarilyNCompactSpace`, `isHereditarilyRealcompactSpace_tfae`,
   `isHereditarilyNCompactSpace_tfae`, `isHereditarilyRealcompactSpace_iff_forall_le`,
   `isHereditarilyNCompactSpace_iff_forall_le`): characterizations of hereditary realcompactness
   and hereditary $\mathbb{N}$-compactness in $\mathbf{ZF}$.

## Main declarations

- `isNCompactSpace_of_zeroDimensionalSpace_lindelofSpace_t1`,
  `CountableMultipleChoice.isRealcompactSpace_of_t35Space_lindelofSpace`
- `CountableMultipleChoice.exists_clopen_iInter_eq_of_isStronglyZeroDimensional`,
  `CountableMultipleChoice.isNCompactSpace_of_isStronglyZeroDimensionalSpace_isRealcompactSpace`
- `IsZEmbedded`, `CountableMultipleChoice.isRealcompactSpace_of_countable_union_isZEmbedded`
- `IsTwoEmbedded`, `IsCDeltaEmbedded`,
  `CountableMultipleChoice.isNCompactSpace_of_countable_union_isCDeltaEmbedded`,
  `CountableMultipleChoice.isNCompactSpace_of_countable_union_isTwoEmbedded`
- `isRealcompactSpace_of_union_isCompact`, `isNCompactSpace_of_union_isCompact`
- `IsHereditarilyRealcompactSpace`, `IsHereditarilyNCompactSpace`,
  `isHereditarilyRealcompactSpace_tfae`, `isHereditarilyNCompactSpace_tfae`,
  `isHereditarilyRealcompactSpace_iff_forall_le`, `isHereditarilyNCompactSpace_iff_forall_le`

## Source correspondence

- `main.tex` (`\label{s6:t2}`):
  `isNCompactSpace_of_zeroDimensionalSpace_lindelofSpace_t1`,
  `CountableMultipleChoice.isRealcompactSpace_of_t35Space_lindelofSpace`.
- `\label{s6:l4}`, `\label{s6:t5}`:
  `CountableMultipleChoice.exists_clopen_iInter_eq_of_isStronglyZeroDimensional`,
  `CountableMultipleChoice.isNCompactSpace_of_isStronglyZeroDimensionalSpace_isRealcompactSpace`.
- `\label{s6:t6}`: `IsZEmbedded`,
  `CountableMultipleChoice.isRealcompactSpace_of_countable_union_isZEmbedded`.
- `\label{s6:d7}`, `\label{s6:p8}`, `\label{s6:p9}`, `\label{s6:t10}`, `\label{s6:c11}`:
  `IsTwoEmbedded`, `isTwoEmbedded_iff_continuousMap_bool_extends`, `IsCDeltaEmbedded`,
  `CountableMultipleChoice.isSigmaCompleteSetFilter_iff_cip_of_cDeltaSets`,
  `CountableMultipleChoice.IsTwoEmbedded.isCDeltaEmbedded`,
  `isSetFilter_preimage_of_isCDeltaEmbedded`,
  `isSetFilter_preimage_of_isTwoEmbedded`, `isSetUltrafilter_image_inter_of_isCDeltaEmbedded`,
  `isSetUltrafilter_image_inter_of_isTwoEmbedded`,
  `CountableMultipleChoice.isNCompactSpace_of_countable_union_isCDeltaEmbedded`,
  `CountableMultipleChoice.isNCompactSpace_of_countable_union_isTwoEmbedded`.
- `\label{s6:t12}`: `isRealcompactSpace_of_union_isCompact`, `isNCompactSpace_of_union_isCompact`.
- `\label{s6:d13}`, `\label{s6:t14}`, `\label{s6:c15}`: `IsHereditarilyRealcompactSpace`,
  `IsHereditarilyNCompactSpace`, `isHereditarilyRealcompactSpace_tfae`,
  `isHereditarilyNCompactSpace_tfae`, `isHereditarilyRealcompactSpace_iff_forall_le`,
  `isHereditarilyNCompactSpace_iff_forall_le`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01461

open Filter Function Set Topology TopologicalSpace unitInterval
open scoped OnePoint Papers.arxiv_2408_01461

universe u

/-! ### 1. Lindelöf Spaces and Strongly Zero-Dimensional Realcompact Spaces (6.2--6.5) -/

private lemma exists_countable_subfamily_sInter_eq_empty_of_lindelofSpace
    {X : Type*} [TopologicalSpace X] [LindelofSpace X] {ℱ : Set (Set X)}
    (hclosed : ∀ F ∈ ℱ, IsClosed F) (hempty : ⋂₀ ℱ = ∅) :
    ∃ ℱ₀ ⊆ ℱ, ℱ₀.Countable ∧ ⋂₀ ℱ₀ = ∅ := by
  have hcov : univ ⊆ ⋃ F : ℱ, (F.1)ᶜ := by
    intro x _
    by_contra hnot
    have hx : x ∈ ⋂₀ ℱ := by
      rw [mem_sInter]; intro F hF
      by_contra hxF
      exact hnot (mem_iUnion.mpr ⟨⟨F, hF⟩, hxF⟩)
    rw [hempty] at hx; exact hx
  obtain ⟨t, ht_cnt, ht_cov⟩ :=
    isLindelof_univ.elim_countable_subcover (fun F : ℱ ↦ (F.1)ᶜ)
      (fun F ↦ (hclosed F.1 F.2).isOpen_compl) hcov
  refine ⟨Subtype.val '' t, ?_, ht_cnt.image _, ?_⟩
  · rintro _ ⟨F, _, rfl⟩; exact F.2
  · rw [eq_empty_iff_forall_notMem]; intro x hx
    obtain ⟨F, hFt, hxFc⟩ := mem_iUnion₂.mp (ht_cov (mem_univ x))
    exact hxFc (mem_sInter.mp hx F.1 ⟨F, hFt, rfl⟩)

/-- **Theorem 6.1(i)** (in $\mathbf{ZF}$): every zero-dimensional Lindelöf $T_1$ space is
$\mathbb{N}$-compact (and therefore realcompact). -/
theorem isNCompactSpace_of_zeroDimensionalSpace_lindelofSpace_t1 (X : Type u)
    [TopologicalSpace X] [ZeroDimensionalSpace X] [LindelofSpace X] [T1Space X] :
    IsNCompactSpace X := by
  rw [isNCompactSpace_iff_hasNoFreeCIPSetUltrafilter_clopenSets]
  intro 𝒰 h𝒰 hcip hfree
  obtain ⟨𝒰₀, h𝒰₀_sub, h𝒰₀_cnt, h𝒰₀_empty⟩ :=
    exists_countable_subfamily_sInter_eq_empty_of_lindelofSpace
      (fun U hU ↦ (h𝒰.1.1.2.1 hU).isClosed) hfree
  obtain ⟨U₀, hU₀⟩ := h𝒰.1.1.1
  have h𝒰₀_ne : 𝒰₀.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, sInter_empty] at h𝒰₀_empty
    obtain ⟨x, _⟩ := h𝒰.1.1.nonempty_of_mem hU₀
    have hmem : x ∈ (univ : Set X) := mem_univ x
    rw [h𝒰₀_empty] at hmem; exact hmem
  obtain ⟨x, hx⟩ := hasCountableIntersectionProperty_iff_forall_countable_nonempty.mp hcip
    𝒰₀ h𝒰₀_sub h𝒰₀_cnt h𝒰₀_ne
  rw [h𝒰₀_empty] at hx; exact hx

/-- **Theorem 6.1(ii)** (in $\mathbf{ZF + CMC}$): under `CountableMultipleChoice.{u}`, every
Tychonoff Lindelöf space is realcompact. -/
theorem CountableMultipleChoice.isRealcompactSpace_of_t35Space_lindelofSpace
    (hCMC : CountableMultipleChoice.{u}) (X : Type u)
    [TopologicalSpace X] [T35Space X] [LindelofSpace X] :
    IsRealcompactSpace X := by
  rw [hCMC.isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets]
  intro 𝒰 h𝒰 hcip hfree
  obtain ⟨𝒰₀, h𝒰₀_sub, h𝒰₀_cnt, h𝒰₀_empty⟩ :=
    exists_countable_subfamily_sInter_eq_empty_of_lindelofSpace
      (fun U hU ↦ isClosed_of_mem_zeroSets (h𝒰.1.1.2.1 hU)) hfree
  obtain ⟨U₀, hU₀⟩ := h𝒰.1.1.1
  have h𝒰₀_ne : 𝒰₀.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, sInter_empty] at h𝒰₀_empty
    obtain ⟨x, _⟩ := h𝒰.1.1.nonempty_of_mem hU₀
    have hmem : x ∈ (univ : Set X) := mem_univ x
    rw [h𝒰₀_empty] at hmem; exact hmem
  obtain ⟨x, hx⟩ := hasCountableIntersectionProperty_iff_forall_countable_nonempty.mp hcip
    𝒰₀ h𝒰₀_sub h𝒰₀_cnt h𝒰₀_ne
  rw [h𝒰₀_empty] at hx; exact hx

/-- **Lemma 6.2** (in $\mathbf{ZF + CMC}$): in a strongly zero-dimensional space
$X : \mathrm{Type}\ u$, under `CountableMultipleChoice.{u}`, every sequence of zero-sets
$(Z_n)_{n \in \mathbb{N}}$ admits a sequence of clopen sets $(C_n)_{n \in \mathbb{N}}$ with
$\bigcap_n Z_n = \bigcap_n C_n$ and $\bigcap_{i \le m} Z_i \subseteq C_m$ for all $m$. -/
theorem CountableMultipleChoice.exists_clopen_iInter_eq_of_isStronglyZeroDimensional
    (hCMC : CountableMultipleChoice.{u}) {X : Type u} [TopologicalSpace X]
    [IsStronglyZeroDimensionalSpace X] {Z : ℕ → Set X} (hZ : ∀ n, Z n ∈ zeroSets X) :
    ∃ C : ℕ → Set X, (∀ n, C n ∈ clopenSets X) ∧ (⋂ n, Z n) = (⋂ n, C n) ∧
      ∀ m : ℕ, (⋂ i ≤ m, Z i) ⊆ C m := by
  have hacc := hCMC.isFunctionallyAccessible_of_countable_subset_zeroSets
    (range_subset_iff.mpr hZ) (countable_range Z)
  obtain ⟨f₀, hf₀⟩ := hacc.2
  let f : ℕ → C(X, ℝ) := fun n ↦
    ⟨fun x ↦ min 1 |f₀ ⟨Z n, mem_range_self n⟩ x|,
      continuous_const.min (f₀ ⟨Z n, mem_range_self n⟩).continuous.abs⟩
  have hf_zero : ∀ n : ℕ, (f n).zeroSet = Z n := fun n ↦ by
    rw [ContinuousMap.zeroSet_def]; ext x
    simp only [mem_preimage, mem_singleton_iff, f, ContinuousMap.coe_mk]
    have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
    simp only [min_eq_iff, abs_eq_zero]
    have hmem : (f₀ ⟨Z n, mem_range_self n⟩) x = 0 ↔ x ∈ Z n := by
      rw [← ContinuousMap.mem_zeroSet_iff, hf₀]
    rw [hmem]
    exact ⟨fun h ↦ h.elim (fun h' ↦ absurd h'.1 h1) (fun h' ↦ h'.1),
      fun hx ↦ Or.inr ⟨hx, by rw [hmem.mpr hx, abs_zero]; exact zero_le_one⟩⟩
  have hf_nonneg : ∀ (n : ℕ) (x : X), 0 ≤ f n x := fun n x ↦
    le_min zero_le_one (abs_nonneg _)
  let g : ℕ → C(X, ℝ) := fun n ↦ ∑ i ∈ Finset.range (n + 1), f i
  have hg_zero : ∀ n : ℕ, (g n).zeroSet = ⋂ i ≤ n, Z i := fun n ↦ by
    rw [ContinuousMap.zeroSet_def]; ext x
    simp only [mem_preimage, mem_singleton_iff, g, ContinuousMap.coe_sum, Finset.sum_apply,
      mem_iInter]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hf_nonneg i x]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    exact forall₂_congr fun i _ ↦ by
      rw [← hf_zero i]; rfl
  let 𝒟 : ℕ → Set (Set X) := fun n ↦
    {D ∈ clopenSets X | (g n).zeroSet ⊆ D ∧ D ⊆ (g n ⁻¹' Set.Ici (1 / 2 ^ (n + 1)))ᶜ}
  have h𝒟_ne : ∀ n : ℕ, (𝒟 n).Nonempty := fun n ↦ by
    have hdisj : Disjoint (g n).zeroSet (g n ⁻¹' Set.Ici (1 / 2 ^ (n + 1))) := by
      rw [Set.disjoint_left]; intro x hx0 hxge
      have h0 : g n x = 0 := hx0
      have hge : 1 / (2 : ℝ) ^ (n + 1) ≤ g n x := hxge
      rw [h0] at hge; linarith [show (0 : ℝ) < 1 / 2 ^ (n + 1) by positivity]
    obtain ⟨D, hDc, h1, h2⟩ := IsStronglyZeroDimensionalSpace.exists_clopen_of_disjoint_zeroSets
      (mem_zeroSets_iff.mpr ⟨g n, rfl⟩)
      (preimage_Ici_mem_zeroSets (g n) (1 / 2 ^ (n + 1))) hdisj
    exact ⟨D, hDc, h1, h2⟩
  obtain ⟨𝒞, h𝒞⟩ := countableMultipleChoice_iff_finset.mp hCMC 𝒟 h𝒟_ne
  let C : ℕ → Set X := fun n ↦ ⋃₀ ↑(𝒞 n)
  have hC_clopen : ∀ n : ℕ, C n ∈ clopenSets X := fun n ↦
    sUnion_mem_of_finite (fun _ hA _ hB ↦ union_mem_clopenSets hA hB)
      (𝒞 n).finite_toSet (Finset.coe_nonempty.mpr (h𝒞 n).1) fun D hD ↦ ((h𝒞 n).2 hD).1
  have hC_sub : ∀ n : ℕ, (⋂ i ≤ n, Z i) ⊆ C n := fun n ↦ by
    obtain ⟨D₀, hD₀⟩ := (h𝒞 n).1
    rw [← hg_zero n]
    exact ((h𝒞 n).2 hD₀).2.1.trans (subset_sUnion_of_mem hD₀)
  refine ⟨C, hC_clopen, Subset.antisymm (subset_iInter fun n x hx ↦
    hC_sub n (mem_iInter₂.mpr fun i _ ↦ mem_iInter.mp hx i))
    fun x hx ↦ ?_, hC_sub⟩
  by_contra hxZ
  rw [mem_iInter] at hxZ; push Not at hxZ
  obtain ⟨m₀, hxm₀⟩ := hxZ
  have hgm₀_pos : 0 < g m₀ x := by
    by_contra hle; push Not at hle
    have h0 : g m₀ x = 0 := le_antisymm hle <| by
      dsimp [g]; rw [ContinuousMap.coe_sum, Finset.sum_apply]
      exact Finset.sum_nonneg fun i _ ↦ hf_nonneg i x
    have hx_in : x ∈ (g m₀).zeroSet := h0
    rw [hg_zero m₀] at hx_in
    exact hxm₀ (mem_iInter₂.mp hx_in m₀ (le_refl m₀))
  obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one hgm₀_pos (by norm_num : (1 / 2 : ℝ) < 1)
  let k : ℕ := max m₀ m₁
  have hk_le : g m₀ x ≤ g k x := by
    dsimp [g]; simp only [ContinuousMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right (le_max_left m₀ m₁) 1))
      (fun i _ _ ↦ hf_nonneg i x)
  have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ m₁ :=
    pow_le_pow_of_le_one (by positivity) (by norm_num)
      (Nat.le_succ_of_le (le_max_right m₀ m₁))
  have hxCk : x ∈ C k := mem_iInter.mp hx k
  obtain ⟨D, hDC, hxD⟩ := mem_sUnion.mp hxCk
  have hnot_ge : ¬ (1 / (2 : ℝ) ^ (k + 1) ≤ g k x) := ((h𝒞 k).2 hDC).2.2 hxD
  have h1 : 1 / (2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by simp [one_div]
  linarith

/-- **Theorem 6.3** (in $\mathbf{ZF + CMC}$): under `CountableMultipleChoice.{u}`, every strongly
zero-dimensional realcompact space is $\mathbb{N}$-compact. -/
theorem CountableMultipleChoice.isNCompactSpace_of_isStronglyZeroDimensionalSpace_isRealcompactSpace
    (hCMC : CountableMultipleChoice.{u}) (X : Type u)
    [TopologicalSpace X] [IsStronglyZeroDimensionalSpace X] (hReal : IsRealcompactSpace X) :
    IsNCompactSpace X := by
  have ⟨_, _, heReal⟩ := hReal
  have _ : T1Space X := heReal.isEmbedding.t1Space
  rw [isNCompactSpace_iff_hasNoFreeCIPSetUltrafilter_clopenSets]
  intro 𝒰 h𝒰 hcip hfree
  let ℱ : Set (Set X) := {Z ∈ zeroSets X | ∀ C ∈ 𝒰, (C ∩ Z).Nonempty}
  have h𝒰_sub_ℱ : 𝒰 ⊆ ℱ := fun C hC ↦
    ⟨clopenSets_subset_zeroSets (h𝒰.1.1.2.1 hC), fun D hD ↦ h𝒰.1.1.inter_nonempty hD hC⟩
  have hℱ_inter : ∀ Z₁ ∈ ℱ, ∀ Z₂ ∈ ℱ, Z₁ ∩ Z₂ ∈ ℱ := fun Z₁ ⟨hZ₁, hmeet₁⟩ Z₂ ⟨hZ₂, hmeet₂⟩ ↦ by
    refine ⟨inter_mem_zeroSets hZ₁ hZ₂, fun C hC ↦ ?_⟩
    by_contra hdisj; rw [not_nonempty_iff_eq_empty] at hdisj
    have hdisj' : Disjoint (C ∩ Z₁) Z₂ := Set.disjoint_iff_inter_eq_empty.mpr <| by
      rw [inter_assoc]; exact hdisj
    obtain ⟨D, hDc, hCD, hDZ₂⟩ :=
      IsStronglyZeroDimensionalSpace.exists_clopen_of_disjoint_zeroSets
        (inter_mem_zeroSets (clopenSets_subset_zeroSets (h𝒰.1.1.2.1 hC)) hZ₁) hZ₂ hdisj'
    have hD_mem : D ∈ 𝒰 := by
      refine ((isSetUltrafilter_iff_forall_inter_nonempty
        (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) h𝒰.1.1).mp h𝒰) D hDc fun A hA ↦ ?_
      have hAC : A ∩ C ∈ 𝒰 :=
        h𝒰.1.inter_mem (fun _ hU _ hV ↦ inter_mem_clopenSets hU hV) hA hC
      obtain ⟨x, hxAC, hxZ₁⟩ := hmeet₁ (A ∩ C) hAC
      exact ⟨x, hCD ⟨hxAC.2, hxZ₁⟩, hxAC.1⟩
    obtain ⟨x, hxD, hxZ₂⟩ := hmeet₂ D hD_mem
    exact hDZ₂ hxD hxZ₂
  have hℱ_base : IsSetFilterBase (zeroSets X) ℱ := by
    refine ⟨?_, fun _ h ↦ h.1, fun Z₁ hZ₁ Z₂ hZ₂ ↦ ?_⟩
    · obtain ⟨C, hC⟩ := h𝒰.1.1.1; exact ⟨C, h𝒰_sub_ℱ hC⟩
    · have hinter_mem := hℱ_inter Z₁ hZ₁ Z₂ hZ₂
      exact ⟨Z₁ ∩ Z₂, hinter_mem, (hinter_mem.2 univ (h𝒰.1.univ_mem univ_mem_clopenSets)).mono
        inter_subset_right, Subset.rfl⟩
  have hℱ_ultra : IsSetUltrafilter (zeroSets X) ℱ := by
    rw [isSetUltrafilter_iff_forall_inter_nonempty
      (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) hℱ_base]
    intro Z hZz hmeet
    refine ⟨hZz, fun C hC ↦ ?_⟩
    by_contra hdisj; rw [not_nonempty_iff_eq_empty] at hdisj
    obtain ⟨D, hDc, hCD, hDZ⟩ :=
      IsStronglyZeroDimensionalSpace.exists_clopen_of_disjoint_zeroSets
        (clopenSets_subset_zeroSets (h𝒰.1.1.2.1 hC)) hZz
        (Set.disjoint_iff_inter_eq_empty.mpr hdisj)
    have hD_mem : D ∈ 𝒰 := h𝒰.1.2 C hC D hDc hCD
    obtain ⟨x, hxZ, hxD⟩ := hmeet D (h𝒰_sub_ℱ hD_mem)
    exact hDZ hxD hxZ
  have hℱ_cip : HasCountableIntersectionProperty ℱ := by
    rw [hasCountableIntersectionProperty_iff]; intro Z hZ
    obtain ⟨C, hCc, hZC_eq, hsub⟩ :=
      hCMC.exists_clopen_iInter_eq_of_isStronglyZeroDimensional fun n ↦ (hZ n).1
    let Z' : ℕ → Set X := fun n ↦ ⋂ i ≤ n, Z i
    have hZ'_mem : ∀ n : ℕ, Z' n ∈ ℱ := fun n ↦ by
      induction n with
      | zero =>
        have heq : Z' 0 = Z 0 := by ext y; simp [Z']
        rw [heq]; exact hZ 0
      | succ n ih =>
        have heq : Z' (n + 1) = Z' n ∩ Z (n + 1) := by
          ext y; simp only [Z', mem_iInter, Nat.le_succ_iff, mem_inter_iff]
          exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), h (n + 1) (Or.inr rfl)⟩,
            fun h i hi ↦ hi.elim (h.1 i) (fun he ↦ he ▸ h.2)⟩
        rw [heq]; exact hℱ_inter _ ih _ (hZ (n + 1))
    have hC_mem : ∀ n : ℕ, C n ∈ 𝒰 := fun n ↦ by
      refine ((isSetUltrafilter_iff_forall_inter_nonempty
        (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) h𝒰.1.1).mp h𝒰)
        (C n) (hCc n) fun A hA ↦ ?_
      obtain ⟨x, hxA, hxZ'⟩ := (hZ'_mem n).2 A hA
      exact ⟨x, hsub n hxZ', hxA⟩
    rw [hZC_eq]
    exact hcip C hC_mem
  have hℱ_free : IsFreeSetFilter ℱ := by
    rw [isFreeSetFilter_iff, eq_empty_iff_forall_notMem]; intro x hx
    have hx𝒰 : x ∈ ⋂₀ 𝒰 := mem_sInter.mpr fun C hC ↦ mem_sInter.mp hx C (h𝒰_sub_ℱ hC)
    rw [hfree] at hx𝒰; exact hx𝒰
  exact (hCMC.isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets X).mp hReal
    ℱ hℱ_ultra hℱ_cip hℱ_free

/-! ### 2. Countable Unions of $z$-, $c_\delta$-, and $\mathbf{2}$-Embedded Subspaces
(6.6--6.11) -/

/-- A subset $S \subseteq X$ is *$z$-embedded* in $X$ if every zero-set of $S$ is the trace on $S$
of a zero-set of $X$. -/
def IsZEmbedded {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∀ Z ∈ zeroSets S, ∃ Ztilde ∈ zeroSets X, Z = Subtype.val ⁻¹' Ztilde

/-- **Theorem 6.4** (in $\mathbf{ZF + CMC}$): under `CountableMultipleChoice.{u}`, if a Tychonoff
space $X : \mathrm{Type}\ u$ is a countable union of $z$-embedded realcompact subspaces, then $X$
is realcompact. -/
theorem CountableMultipleChoice.isRealcompactSpace_of_countable_union_isZEmbedded
    (hCMC : CountableMultipleChoice.{u}) (X : Type u) [TopologicalSpace X] [T35Space X]
    {S : ℕ → Set X} (hcov : (⋃ n : ℕ, S n) = univ)
    (hS_real : ∀ n : ℕ, IsRealcompactSpace (S n))
    (hS_zemb : ∀ n : ℕ, IsZEmbedded (S n)) :
    IsRealcompactSpace X := by
  rw [hCMC.isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets]
  intro 𝒰 h𝒰 hcip hfree
  have hex_n₀ : ∃ n₀ : ℕ, ∀ U ∈ 𝒰, (U ∩ S n₀).Nonempty := by
    by_contra hno; push Not at hno
    let 𝒜 : ℕ → Set (Set X) := fun n ↦ {U ∈ 𝒰 | U ∩ S n = ∅}
    have h𝒜_ne : ∀ n : ℕ, (𝒜 n).Nonempty := fun n ↦ by
      obtain ⟨U, hU, hemp⟩ := hno n
      exact ⟨U, hU, hemp⟩
    obtain ⟨ψ, hψ⟩ := countableMultipleChoice_iff_finset.mp hCMC 𝒜 h𝒜_ne
    let U : ℕ → Set X := fun n ↦ ⋂₀ ↑(ψ n)
    have hU_mem : ∀ n : ℕ, U n ∈ 𝒰 := fun n ↦
      sInter_mem_of_finite (fun _ hA _ hB ↦ h𝒰.1.inter_mem
        (fun _ hC _ hD ↦ inter_mem_zeroSets hC hD) hA hB)
        (ψ n).finite_toSet (Finset.coe_nonempty.mpr (hψ n).1) fun A hA ↦ ((hψ n).2 hA).1
    obtain ⟨x, hx⟩ := hcip U hU_mem
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
    obtain ⟨U₀, hU₀⟩ := (hψ n).1
    have hxU₀ : x ∈ U₀ := sInter_subset_of_mem hU₀ (mem_iInter.mp hx n)
    have hemp : U₀ ∩ S n = ∅ := ((hψ n).2 hU₀).2
    exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hxU₀, hxn⟩
  obtain ⟨n₀, hn₀⟩ := hex_n₀
  let ℱ : Set (Set (S n₀)) := {F : Set (S n₀) | ∃ U ∈ 𝒰, F = Subtype.val ⁻¹' U}
  have hℱ_base : IsSetFilterBase (zeroSets (S n₀)) ℱ := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := h𝒰.1.1.1; exact ⟨Subtype.val ⁻¹' U, U, hU, rfl⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact preimage_mem_zeroSets_of_continuous continuous_subtype_val (h𝒰.1.1.2.1 hU)
    · rintro _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩
      have hU₁₂ : U₁ ∩ U₂ ∈ 𝒰 :=
        h𝒰.1.inter_mem (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) hU₁ hU₂
      refine ⟨Subtype.val ⁻¹' (U₁ ∩ U₂), ⟨U₁ ∩ U₂, hU₁₂, rfl⟩, ?_, Subset.rfl⟩
      obtain ⟨x, hxU, hxS⟩ := hn₀ (U₁ ∩ U₂) hU₁₂
      exact ⟨⟨x, hxS⟩, hxU⟩
  have hℱ_ultra : IsSetUltrafilter (zeroSets (S n₀)) ℱ := by
    rw [isSetUltrafilter_iff_forall_inter_nonempty
      (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) hℱ_base]
    intro W hWz hmeet
    obtain ⟨Wtilde, hWtz, rfl⟩ := hS_zemb n₀ W hWz
    refine ⟨Wtilde, ?_, rfl⟩
    refine ((isSetUltrafilter_iff_forall_inter_nonempty
      (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) h𝒰.1.1).mp h𝒰) Wtilde hWtz fun U hU ↦ ?_
    obtain ⟨x, hxW, hxU⟩ := hmeet (Subtype.val ⁻¹' U) ⟨U, hU, rfl⟩
    exact ⟨x.1, hxW, hxU⟩
  have hℱ_cip : HasCountableIntersectionProperty ℱ := by
    rw [hasCountableIntersectionProperty_iff]; intro F hF
    let 𝒲 : ℕ → Set (Set X) := fun n ↦ {U ∈ 𝒰 | F n = Subtype.val ⁻¹' U}
    have h𝒲_ne : ∀ n : ℕ, (𝒲 n).Nonempty := fun n ↦ hF n
    obtain ⟨ψ, hψ⟩ := countableMultipleChoice_iff_finset.mp hCMC 𝒲 h𝒲_ne
    let A : ℕ → Set X := fun n ↦ ⋂₀ ↑(ψ n)
    have hA_mem : ∀ n : ℕ, A n ∈ 𝒰 := fun n ↦
      sInter_mem_of_finite (fun _ hU _ hV ↦ h𝒰.1.inter_mem
        (fun _ hC _ hD ↦ inter_mem_zeroSets hC hD) hU hV)
        (ψ n).finite_toSet (Finset.coe_nonempty.mpr (hψ n).1) fun U hU ↦ ((hψ n).2 hU).1
    have hA_pre : ∀ n : ℕ, Subtype.val ⁻¹' A n = F n := fun n ↦ by
      obtain ⟨U₀, hU₀⟩ := (hψ n).1
      refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [((hψ n).2 hU₀).2]; exact sInter_subset_of_mem hU₀ hx
      · rw [mem_preimage, mem_sInter]; intro U hU
        rw [((hψ n).2 hU).2] at hx; exact hx
    let Ainter : Set X := ⋂ n : ℕ, A n
    have hAinter_zero : Ainter ∈ zeroSets X := by
      rw [← hCMC.deltaFamily_zeroSets_eq X]
      exact iInter_mem_deltaFamily fun n ↦ h𝒰.1.1.2.1 (hA_mem n)
    have hAinter_mem : Ainter ∈ 𝒰 := by
      refine ((isSetUltrafilter_iff_forall_inter_nonempty
        (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) h𝒰.1.1).mp h𝒰)
        Ainter hAinter_zero fun U hU ↦ ?_
      obtain ⟨x, hx⟩ := hcip (fun k ↦ match k with | 0 => U | n + 1 => A n)
        (fun k ↦ match k with | 0 => hU | n + 1 => hA_mem n)
      exact ⟨x, mem_iInter.mpr fun n ↦ mem_iInter.mp hx (n + 1), mem_iInter.mp hx 0⟩
    obtain ⟨x, hxA, hxS⟩ := hn₀ Ainter hAinter_mem
    refine ⟨⟨x, hxS⟩, mem_iInter.mpr fun n ↦ ?_⟩
    rw [← hA_pre n]
    exact mem_iInter.mp hxA n
  have hℱ_not_free : ¬ IsFreeSetFilter ℱ :=
    (hCMC.isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets (S n₀)).mp
      (hS_real n₀) ℱ hℱ_ultra hℱ_cip
  obtain ⟨y, hy⟩ := not_isFreeSetFilter_iff_isFixedSetFilter.mp hℱ_not_free
  have hy_inter : y.1 ∈ ⋂₀ 𝒰 :=
    mem_sInter.mpr fun U hU ↦ mem_sInter.mp hy (Subtype.val ⁻¹' U) ⟨U, hU, rfl⟩
  rw [hfree] at hy_inter; exact hy_inter

/-- Definition 6.5(i): a subspace $S \subseteq X$ is *$\mathbf{2}$-embedded* in $X$ if every
clopen subset of $S$ is the trace on $S$ of a clopen subset of $X$. -/
def IsTwoEmbedded {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∀ A ∈ clopenSets S, ∃ B ∈ clopenSets X, A = Subtype.val ⁻¹' B

/-- Definition 6.5(ii): a subspace $S \subseteq X$ is *$c_\delta$-embedded* in $X$ if every
$c_\delta$-subset of $S$ is the trace on $S$ of a $c_\delta$-subset of $X$. -/
def IsCDeltaEmbedded {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∀ A ∈ cDeltaSets S, ∃ B ∈ cDeltaSets X, A = Subtype.val ⁻¹' B

/-- Remark after Definition 6.5: $S$ is $\mathbf{2}$-embedded in $X$ iff every $f \in C(S,
\mathrm{Bool})$ extends continuously to $\tilde{f} \in C(X, \mathrm{Bool})$. -/
theorem isTwoEmbedded_iff_continuousMap_bool_extends {X : Type*} [TopologicalSpace X] (S : Set X) :
    IsTwoEmbedded S ↔ ∀ f : C(S, Bool), ∃ ftilde : C(X, Bool), ∀ x : S, ftilde x.1 = f x := by
  refine ⟨fun h2 f ↦ ?_, fun hext A hAc ↦ ?_⟩
  · obtain ⟨B, hBc, hBeq⟩ := h2 (f ⁻¹' {true}) ((isClopen_discrete {true}).preimage f.continuous)
    classical
    refine ⟨⟨fun x ↦ @decide (x ∈ B) (Classical.propDecidable (x ∈ B)), ?_⟩, fun x ↦ ?_⟩
    · rw [continuous_discrete_rng]; rintro (_ | _)
      · have hpre : (fun x : X ↦ @decide (x ∈ B) (Classical.propDecidable _)) ⁻¹' {false} = Bᶜ := by
          ext x; simp
        rw [hpre]; exact hBc.compl.isOpen
      · have hpre : (fun x : X ↦ @decide (x ∈ B) (Classical.propDecidable _)) ⁻¹' {true} = B := by
          ext x; simp
        rw [hpre]; exact hBc.isOpen
    · have hx : x ∈ f ⁻¹' {true} ↔ x.1 ∈ B := by rw [hBeq]; rfl
      cases hfx : f x
      · have hnot : x.1 ∉ B := hx.not.mp (by simp [hfx])
        simp [hnot]
      · have hmem : x.1 ∈ B := hx.mp hfx
        simp [hmem]
  · classical
    let f : C(S, Bool) :=
      ⟨fun x ↦ @decide (x ∈ A) (Classical.propDecidable (x ∈ A)), by
        rw [continuous_discrete_rng]; rintro (_ | _)
        · have hpre :
              (fun x : S ↦ @decide (x ∈ A) (Classical.propDecidable _)) ⁻¹' {false} = Aᶜ := by
            ext x; simp
          rw [hpre]; exact hAc.compl.isOpen
        · have hpre :
              (fun x : S ↦ @decide (x ∈ A) (Classical.propDecidable _)) ⁻¹' {true} = A := by
            ext x; simp
          rw [hpre]; exact hAc.isOpen⟩
    obtain ⟨ftilde, hft⟩ := hext f
    refine ⟨ftilde ⁻¹' {true}, (isClopen_discrete {true}).preimage ftilde.continuous, ?_⟩
    ext x; simp [hft x, f]

/-- **Proposition 6.6(i)** (in $\mathbf{ZF + CMC}$): under `CountableMultipleChoice.{u}`, a
$c_\delta$-ultrafilter in $X$ has the countable intersection property iff it is closed under
countable intersections. -/
theorem CountableMultipleChoice.isSigmaCompleteSetFilter_iff_cip_of_cDeltaSets
    (hCMC : CountableMultipleChoice.{u}) {X : Type u} [TopologicalSpace X]
    {𝒰 : Set (Set X)} (h𝒰 : IsSetUltrafilter (cDeltaSets X) 𝒰) :
    IsSigmaCompleteSetFilter 𝒰 ↔ HasCountableIntersectionProperty 𝒰 := by
  refine ⟨fun hsig F hF ↦ h𝒰.1.1.nonempty_of_mem (hsig F hF), fun hcip F hF ↦ ?_⟩
  have hF_mem : (⋂ n : ℕ, F n) ∈ cDeltaSets X := by
    rw [← hCMC.deltaFamily_cDeltaSets_eq X]
    exact iInter_mem_deltaFamily fun n ↦ h𝒰.1.1.2.1 (hF n)
  refine ((isSetUltrafilter_iff_forall_inter_nonempty
    (fun _ hA _ hB ↦ inter_mem_cDeltaSets hA hB) h𝒰.1.1).mp h𝒰)
    (⋂ n : ℕ, F n) hF_mem fun U hU ↦ ?_
  obtain ⟨x, hx⟩ := hcip (fun k ↦ match k with | 0 => U | n + 1 => F n)
    (fun k ↦ match k with | 0 => hU | n + 1 => hF n)
  exact ⟨x, mem_iInter.mpr fun n ↦ mem_iInter.mp hx (n + 1), mem_iInter.mp hx 0⟩

/-- **Proposition 6.6(ii)** (in $\mathbf{ZF + CMC}$): under `CountableMultipleChoice.{u}`, every
$\mathbf{2}$-embedded subspace of $X$ is $c_\delta$-embedded in $X$. -/
theorem CountableMultipleChoice.IsTwoEmbedded.isCDeltaEmbedded
    (hCMC : CountableMultipleChoice.{u}) {X : Type u} [TopologicalSpace X]
    {S : Set X} (h2 : IsTwoEmbedded S) : IsCDeltaEmbedded S := by
  intro C hCc
  obtain ⟨Cn, hCn_clopen, rfl⟩ := mem_cDeltaSets_iff_exists_nat_isClopen.mp hCc
  let 𝒟 : ℕ → Set (Set X) := fun n ↦ {D ∈ clopenSets X | Cn n = Subtype.val ⁻¹' D}
  have h𝒟_ne : ∀ n : ℕ, (𝒟 n).Nonempty := fun n ↦ h2 (Cn n) (hCn_clopen n)
  obtain ⟨ψ, hψ⟩ := countableMultipleChoice_iff_finset.mp hCMC 𝒟 h𝒟_ne
  let D : ℕ → Set X := fun n ↦ ⋂₀ ↑(ψ n)
  have hD_clopen : ∀ n : ℕ, D n ∈ clopenSets X := fun n ↦
    sInter_mem_of_finite (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB)
      (ψ n).finite_toSet (Finset.coe_nonempty.mpr (hψ n).1) fun A hA ↦ ((hψ n).2 hA).1
  refine ⟨⋂ n : ℕ, D n, mem_cDeltaSets_iff_exists_nat_isClopen.mpr ⟨D, hD_clopen, rfl⟩, ?_⟩
  ext x; simp only [mem_iInter, mem_preimage]
  refine forall_congr' fun n ↦ ?_
  obtain ⟨A₀, hA₀⟩ := (hψ n).1
  refine ⟨fun hx ↦ mem_sInter.mpr fun A hA ↦ ?_, fun hx ↦ ?_⟩
  · rw [((hψ n).2 hA).2] at hx; exact hx
  · rw [((hψ n).2 hA₀).2]; exact sInter_subset_of_mem hA₀ hx

/-- **Proposition 6.7(i)** (for $c_\delta$-embedded subspaces): if $S$ is $c_\delta$-embedded in
$X$ and $\mathcal{F}$ is a filter in $\mathcal{CO}_\delta(S)$, then
$\mathcal{F}_X := \{V \in \mathcal{CO}_\delta(X) \mid V \cap S \in \mathcal{F}\}$ is a filter in
$\mathcal{CO}_\delta(X)$. -/
theorem isSetFilter_preimage_of_isCDeltaEmbedded {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsCDeltaEmbedded S) {ℱ : Set (Set S)}
    (hℱ : IsSetFilter (cDeltaSets S) ℱ) :
    IsSetFilter (cDeltaSets X) {V ∈ cDeltaSets X | Subtype.val ⁻¹' V ∈ ℱ} := by
  refine ⟨⟨?_, fun _ h ↦ h.1, ?_⟩, fun V hV W hWc hVW ↦
    ⟨hWc, hℱ.2 _ hV.2 _ (preimage_mem_cDeltaSets_of_continuous continuous_subtype_val hWc)
      (preimage_mono hVW)⟩⟩
  · obtain ⟨F, hF⟩ := hℱ.1.1
    obtain ⟨B, hBc, rfl⟩ := hS F (hℱ.1.2.1 hF)
    exact ⟨B, hBc, hF⟩
  · intro V₁ hV₁ V₂ hV₂
    refine ⟨V₁ ∩ V₂, ⟨inter_mem_cDeltaSets hV₁.1 hV₂.1, ?_⟩, ?_, Subset.rfl⟩
    · rw [preimage_inter]
      exact hℱ.inter_mem (fun _ hA _ hB ↦ inter_mem_cDeltaSets hA hB) hV₁.2 hV₂.2
    · obtain ⟨x, hx⟩ := hℱ.1.inter_nonempty hV₁.2 hV₂.2
      exact ⟨x.1, hx⟩

/-- **Proposition 6.7(i)** (for $\mathbf{2}$-embedded subspaces). -/
theorem isSetFilter_preimage_of_isTwoEmbedded {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsTwoEmbedded S) {ℱ : Set (Set S)}
    (hℱ : IsSetFilter (clopenSets S) ℱ) :
    IsSetFilter (clopenSets X) {V ∈ clopenSets X | Subtype.val ⁻¹' V ∈ ℱ} := by
  refine ⟨⟨?_, fun _ h ↦ h.1, ?_⟩, fun V hV W hWc hVW ↦
    ⟨hWc, hℱ.2 _ hV.2 _ (hWc.preimage continuous_subtype_val) (preimage_mono hVW)⟩⟩
  · obtain ⟨F, hF⟩ := hℱ.1.1
    obtain ⟨B, hBc, rfl⟩ := hS F (hℱ.1.2.1 hF)
    exact ⟨B, hBc, hF⟩
  · intro V₁ hV₁ V₂ hV₂
    refine ⟨V₁ ∩ V₂, ⟨inter_mem_clopenSets hV₁.1 hV₂.1, ?_⟩, ?_, Subset.rfl⟩
    · rw [preimage_inter]
      exact hℱ.inter_mem (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) hV₁.2 hV₂.2
    · obtain ⟨x, hx⟩ := hℱ.1.inter_nonempty hV₁.2 hV₂.2
      exact ⟨x.1, hx⟩

/-- **Proposition 6.7(ii)** (for $c_\delta$-embedded subspaces): if $S$ is $c_\delta$-embedded in
$X$ and $\mathcal{U}$ is a $c_\delta$-ultrafilter in $X$ meeting $S$ in every member, then
$\mathcal{U}_S := \{U \cap S \mid U \in \mathcal{U}\}$ is a $c_\delta$-ultrafilter in $S$. -/
theorem isSetUltrafilter_image_inter_of_isCDeltaEmbedded {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsCDeltaEmbedded S) {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (cDeltaSets X) 𝒰) (hmeet : ∀ U ∈ 𝒰, (U ∩ S).Nonempty) :
    IsSetUltrafilter (cDeltaSets S) {F : Set S | ∃ U ∈ 𝒰, F = Subtype.val ⁻¹' U} := by
  have hbase : IsSetFilterBase (cDeltaSets S) {F : Set S | ∃ U ∈ 𝒰, F = Subtype.val ⁻¹' U} := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := h𝒰.1.1.1; exact ⟨Subtype.val ⁻¹' U, U, hU, rfl⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact preimage_mem_cDeltaSets_of_continuous continuous_subtype_val (h𝒰.1.1.2.1 hU)
    · rintro _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩
      have hU₁₂ : U₁ ∩ U₂ ∈ 𝒰 :=
        h𝒰.1.inter_mem (fun _ hA _ hB ↦ inter_mem_cDeltaSets hA hB) hU₁ hU₂
      refine ⟨Subtype.val ⁻¹' (U₁ ∩ U₂), ⟨U₁ ∩ U₂, hU₁₂, rfl⟩, ?_, Subset.rfl⟩
      obtain ⟨x, hxU, hxS⟩ := hmeet (U₁ ∩ U₂) hU₁₂
      exact ⟨⟨x, hxS⟩, hxU⟩
  rw [isSetUltrafilter_iff_forall_inter_nonempty
    (fun _ hA _ hB ↦ inter_mem_cDeltaSets hA hB) hbase]
  intro W hWc hWmeet
  obtain ⟨Wtilde, hWtc, rfl⟩ := hS W hWc
  refine ⟨Wtilde, ?_, rfl⟩
  refine ((isSetUltrafilter_iff_forall_inter_nonempty
    (fun _ hA _ hB ↦ inter_mem_cDeltaSets hA hB) h𝒰.1.1).mp h𝒰) Wtilde hWtc fun U hU ↦ ?_
  obtain ⟨x, hxW, hxU⟩ := hWmeet (Subtype.val ⁻¹' U) ⟨U, hU, rfl⟩
  exact ⟨x.1, hxW, hxU⟩

/-- **Proposition 6.7(ii)** (for $\mathbf{2}$-embedded subspaces). -/
theorem isSetUltrafilter_image_inter_of_isTwoEmbedded {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsTwoEmbedded S) {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (clopenSets X) 𝒰) (hmeet : ∀ U ∈ 𝒰, (U ∩ S).Nonempty) :
    IsSetUltrafilter (clopenSets S) {F : Set S | ∃ U ∈ 𝒰, F = Subtype.val ⁻¹' U} := by
  have hbase : IsSetFilterBase (clopenSets S) {F : Set S | ∃ U ∈ 𝒰, F = Subtype.val ⁻¹' U} := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := h𝒰.1.1.1; exact ⟨Subtype.val ⁻¹' U, U, hU, rfl⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact (h𝒰.1.1.2.1 hU).preimage continuous_subtype_val
    · rintro _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩
      have hU₁₂ : U₁ ∩ U₂ ∈ 𝒰 :=
        h𝒰.1.inter_mem (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) hU₁ hU₂
      refine ⟨Subtype.val ⁻¹' (U₁ ∩ U₂), ⟨U₁ ∩ U₂, hU₁₂, rfl⟩, ?_, Subset.rfl⟩
      obtain ⟨x, hxU, hxS⟩ := hmeet (U₁ ∩ U₂) hU₁₂
      exact ⟨⟨x, hxS⟩, hxU⟩
  rw [isSetUltrafilter_iff_forall_inter_nonempty
    (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) hbase]
  intro W hWc hWmeet
  obtain ⟨Wtilde, hWtc, rfl⟩ := hS W hWc
  refine ⟨Wtilde, ?_, rfl⟩
  refine ((isSetUltrafilter_iff_forall_inter_nonempty
    (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) h𝒰.1.1).mp h𝒰) Wtilde hWtc fun U hU ↦ ?_
  obtain ⟨x, hxW, hxU⟩ := hWmeet (Subtype.val ⁻¹' U) ⟨U, hU, rfl⟩
  exact ⟨x.1, hxW, hxU⟩

/-- **Theorem 6.8** (in $\mathbf{ZF + CMC}$): under `CountableMultipleChoice.{u}`, if a
zero-dimensional $T_1$ space $X : \mathrm{Type}\ u$ is a countable union of $c_\delta$-embedded
$\mathbb{N}$-compact subspaces, then $X$ is $\mathbb{N}$-compact. -/
theorem CountableMultipleChoice.isNCompactSpace_of_countable_union_isCDeltaEmbedded
    (hCMC : CountableMultipleChoice.{u}) (X : Type u)
    [TopologicalSpace X] [ZeroDimensionalSpace X] [T1Space X]
    {S : ℕ → Set X} (hcov : (⋃ n : ℕ, S n) = univ)
    (hS_N : ∀ n : ℕ, IsNCompactSpace (S n))
    (hS_cd : ∀ n : ℕ, IsCDeltaEmbedded (S n)) :
    IsNCompactSpace X := by
  rw [hCMC.isNCompactSpace_iff_hasNoFreeCIPSetUltrafilter_cDeltaSets]
  intro 𝒰 h𝒰 hcip hfree
  have hsig : IsSigmaCompleteSetFilter 𝒰 :=
    (hCMC.isSigmaCompleteSetFilter_iff_cip_of_cDeltaSets h𝒰).mpr hcip
  have hex_n₀ : ∃ n₀ : ℕ, ∀ U ∈ 𝒰, (U ∩ S n₀).Nonempty := by
    by_contra hno; push Not at hno
    let 𝒜 : ℕ → Set (Set X) := fun n ↦ {U ∈ 𝒰 | U ∩ S n = ∅}
    have h𝒜_ne : ∀ n : ℕ, (𝒜 n).Nonempty := fun n ↦ by
      obtain ⟨U, hU, hemp⟩ := hno n
      exact ⟨U, hU, hemp⟩
    obtain ⟨ψ, hψ⟩ := countableMultipleChoice_iff_finset.mp hCMC 𝒜 h𝒜_ne
    let U : ℕ → Set X := fun n ↦ ⋂₀ ↑(ψ n)
    have hU_mem : ∀ n : ℕ, U n ∈ 𝒰 := fun n ↦
      sInter_mem_of_finite (fun _ hA _ hB ↦ h𝒰.1.inter_mem
        (fun _ hC _ hD ↦ inter_mem_cDeltaSets hC hD) hA hB)
        (ψ n).finite_toSet (Finset.coe_nonempty.mpr (hψ n).1) fun A hA ↦ ((hψ n).2 hA).1
    obtain ⟨x, hx⟩ := hcip U hU_mem
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
    obtain ⟨U₀, hU₀⟩ := (hψ n).1
    have hxU₀ : x ∈ U₀ := sInter_subset_of_mem hU₀ (mem_iInter.mp hx n)
    have hemp : U₀ ∩ S n = ∅ := ((hψ n).2 hU₀).2
    exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hxU₀, hxn⟩
  obtain ⟨n₀, hn₀⟩ := hex_n₀
  let ℱ : Set (Set (S n₀)) := {F : Set (S n₀) | ∃ U ∈ 𝒰, F = Subtype.val ⁻¹' U}
  have hℱ_ultra : IsSetUltrafilter (cDeltaSets (S n₀)) ℱ :=
    isSetUltrafilter_image_inter_of_isCDeltaEmbedded (hS_cd n₀) h𝒰 hn₀
  have hℱ_cip : HasCountableIntersectionProperty ℱ := by
    rw [hasCountableIntersectionProperty_iff]; intro F hF
    let 𝒲 : ℕ → Set (Set X) := fun n ↦ {U ∈ 𝒰 | F n = Subtype.val ⁻¹' U}
    have h𝒲_ne : ∀ n : ℕ, (𝒲 n).Nonempty := fun n ↦ hF n
    obtain ⟨ψ, hψ⟩ := countableMultipleChoice_iff_finset.mp hCMC 𝒲 h𝒲_ne
    let A : ℕ → Set X := fun n ↦ ⋂₀ ↑(ψ n)
    have hA_mem : ∀ n : ℕ, A n ∈ 𝒰 := fun n ↦
      sInter_mem_of_finite (fun _ hU _ hV ↦ h𝒰.1.inter_mem
        (fun _ hC _ hD ↦ inter_mem_cDeltaSets hC hD) hU hV)
        (ψ n).finite_toSet (Finset.coe_nonempty.mpr (hψ n).1) fun U hU ↦ ((hψ n).2 hU).1
    have hA_pre : ∀ n : ℕ, Subtype.val ⁻¹' A n = F n := fun n ↦ by
      obtain ⟨U₀, hU₀⟩ := (hψ n).1
      refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [((hψ n).2 hU₀).2]; exact sInter_subset_of_mem hU₀ hx
      · rw [mem_preimage, mem_sInter]; intro U hU
        rw [((hψ n).2 hU).2] at hx; exact hx
    obtain ⟨x, hxA, hxS⟩ := hn₀ (⋂ n : ℕ, A n) (hsig A hA_mem)
    refine ⟨⟨x, hxS⟩, mem_iInter.mpr fun n ↦ ?_⟩
    rw [← hA_pre n]
    exact mem_iInter.mp hxA n
  have hℱ_not_free : ¬ IsFreeSetFilter ℱ :=
    (hS_N n₀).hasNoFreeCIPSetUltrafilter_cDeltaSets ℱ hℱ_ultra hℱ_cip
  obtain ⟨y, hy⟩ := not_isFreeSetFilter_iff_isFixedSetFilter.mp hℱ_not_free
  have hy_inter : y.1 ∈ ⋂₀ 𝒰 :=
    mem_sInter.mpr fun U hU ↦ mem_sInter.mp hy (Subtype.val ⁻¹' U) ⟨U, hU, rfl⟩
  rw [hfree] at hy_inter; exact hy_inter

/-- **Corollary 6.9** (in $\mathbf{ZF + CMC}$): under `CountableMultipleChoice.{u}`, if a
zero-dimensional $T_1$ space $X : \mathrm{Type}\ u$ is a countable union of $\mathbf{2}$-embedded
$\mathbb{N}$-compact subspaces, then $X$ is $\mathbb{N}$-compact. -/
theorem CountableMultipleChoice.isNCompactSpace_of_countable_union_isTwoEmbedded
    (hCMC : CountableMultipleChoice.{u}) (X : Type u)
    [TopologicalSpace X] [ZeroDimensionalSpace X] [T1Space X]
    {S : ℕ → Set X} (hcov : (⋃ n : ℕ, S n) = univ)
    (hS_N : ∀ n : ℕ, IsNCompactSpace (S n))
    (hS_two : ∀ n : ℕ, IsTwoEmbedded (S n)) :
    IsNCompactSpace X :=
  hCMC.isNCompactSpace_of_countable_union_isCDeltaEmbedded X hcov hS_N
    fun n ↦ CountableMultipleChoice.IsTwoEmbedded.isCDeltaEmbedded hCMC (hS_two n)

/-! ### 3. Union with a Compact Subspace (6.12) -/

private lemma exists_continuous_of_isClosed_agree {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hAc : IsClosed A) (hBc : IsClosed B) (hAB : A ∪ B = univ)
    {f₁ : A → ℝ} {f₂ : B → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hagree : ∀ (x : X) (hA : x ∈ A) (hB : x ∈ B), f₁ ⟨x, hA⟩ = f₂ ⟨x, hB⟩) :
    ∃ h : C(X, ℝ), (∀ x : A, h x.1 = f₁ x) ∧ (∀ x : B, h x.1 = f₂ x) := by
  classical
  let h : X → ℝ := fun x ↦ if hx : x ∈ A then f₁ ⟨x, hx⟩ else f₂ ⟨x,
    ((mem_union x A B).mp (hAB ▸ mem_univ x)).resolve_left hx⟩
  have hh_cont : Continuous h := by
    rw [continuous_iff_isClosed]; intro C hC
    have hpre : h ⁻¹' C = (Subtype.val '' (f₁ ⁻¹' C)) ∪ (Subtype.val '' (f₂ ⁻¹' C)) := by
      ext x; simp only [h, mem_preimage, mem_union, mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      by_cases hxA : x ∈ A
      · refine ⟨fun hxC ↦ Or.inl ⟨hxA, ?_⟩, fun hor ↦ ?_⟩
        · simpa only [hxA, ↓reduceDIte] using hxC
        · simp only [hxA, ↓reduceDIte]
          rcases hor with ⟨_, hxC⟩ | ⟨hxB, hxC⟩
          · exact hxC
          · rw [hagree x hxA hxB]; exact hxC
      · have hxB : x ∈ B := ((mem_union x A B).mp (hAB ▸ mem_univ x)).resolve_left hxA
        refine ⟨fun hxC ↦ Or.inr ⟨hxB, ?_⟩, fun hor ↦ ?_⟩
        · simpa only [hxA, ↓reduceDIte] using hxC
        · simp only [hxA, ↓reduceDIte]
          rcases hor with ⟨hxA', _⟩ | ⟨_, hxC⟩
          · exact False.elim (hxA hxA')
          · exact hxC
    rw [hpre]
    exact (hAc.isClosedMap_subtype_val _ (hC.preimage hf₁)).union
      (hBc.isClosedMap_subtype_val _ (hC.preimage hf₂))
  refine ⟨⟨h, hh_cont⟩, fun x ↦ by simp [h, x.2], fun x ↦ ?_⟩
  dsimp only [ContinuousMap.coe_mk, h]
  by_cases hxA : x.1 ∈ A
  · simp only [hxA, ↓reduceDIte]; exact hagree x.1 hxA x.2
  · simp only [hxA, ↓reduceDIte]

/-- **Theorem 6.10(i)** (in $\mathbf{ZF}$): if $\mathbf{X}$ is a Tychonoff space expressible as
$X = S \cup K$ where $K$ is compact in $\mathbf{X}$ and $\mathbf{S}$ is realcompact, then
$\mathbf{X}$ is realcompact. -/
theorem isRealcompactSpace_of_union_isCompact {X : Type u} [TopologicalSpace X] [T35Space X]
    {S K : Set X} (hSK : S ∪ K = univ) (hKc : IsCompact K) (hS : IsRealcompactSpace S) :
    IsRealcompactSpace X := by
  rw [isRealcompactSpace_iff_hasNoFreeWeakCIPZUltrafilter]
  intro ℱ hℱ hwcip hfree
  have hex_Z₀ : ∃ Z₀ ∈ ℱ, Disjoint K Z₀ := by
    by_contra hno; push Not at hno
    have hK_inter : (K ∩ ⋂₀ ℱ).Nonempty := by
      rw [sInter_eq_iInter]
      refine hKc.inter_iInter_nonempty (fun U : ↥ℱ ↦ U.1)
        (fun U ↦ isClosed_of_mem_zeroSets (hℱ.1.1.2.1 U.2)) fun T ↦ ?_
      classical
      induction T using Finset.induction_on with
      | empty =>
        obtain ⟨U₀, hU₀⟩ := hℱ.1.1.1
        have hKU₀ : ¬ Disjoint K U₀ := hno U₀ hU₀
        rw [Set.not_disjoint_iff] at hKU₀
        obtain ⟨x, hxK, _⟩ := hKU₀; exact ⟨x, hxK, by simp⟩
      | insert U T' _ _ =>
        have hUT' : ⋂ W ∈ insert U T', W.1 ∈ ℱ :=
          hℱ.1.biInter_mem (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB)
            univ_mem_zeroSets (fun W _ ↦ W.2)
        have hKUT' : ¬ Disjoint K (⋂ W ∈ insert U T', W.1) := hno _ hUT'
        rw [Set.not_disjoint_iff] at hKUT'
        obtain ⟨x, hxK, hxW⟩ := hKUT'
        exact ⟨x, hxK, hxW⟩
    obtain ⟨x, _, hxℱ⟩ := hK_inter
    rw [hfree] at hxℱ; exact hxℱ
  obtain ⟨Z₀, hZ₀ℱ, hKZ₀⟩ := hex_Z₀
  have hZ₀_sub_S : Z₀ ⊆ S := fun x hxZ ↦
    ((mem_union x S K).mp (hSK ▸ mem_univ x)).elim id
      fun hxK ↦ False.elim (Set.disjoint_left.mp hKZ₀ hxK hxZ)
  have hu_ex : ∃ u : C(X, unitInterval), EqOn u 0 Z₀ ∧ EqOn u 1 K ∧
      K ⊆ interior {x : X | u x = 1} := by
    have hsep : ∀ x : K, ∃ f : C(X, unitInterval), f x.1 = 0 ∧ EqOn f 1 Z₀ := fun x ↦ by
      obtain ⟨f, hfc, hfx, hfZ⟩ := CompletelyRegularSpace.completely_regular x.1 Z₀
        (isClosed_of_mem_zeroSets (hℱ.1.1.2.1 hZ₀ℱ))
        (fun hxZ ↦ Set.disjoint_left.mp hKZ₀ x.2 hxZ)
      exact ⟨⟨f, hfc⟩, hfx, hfZ⟩
    choose f hfx hfZ using hsep
    let O : K → Set X := fun x ↦ (fun y ↦ (f x y : ℝ)) ⁻¹' Set.Iio (1 / 2)
    obtain ⟨T, hT⟩ := hKc.elim_finite_subcover O
      (fun x ↦ isOpen_Iio.preimage (continuous_subtype_val.comp (f x).continuous))
      (fun y hyK ↦ mem_iUnion.mpr ⟨⟨y, hyK⟩, by
        change (f ⟨y, hyK⟩ y : ℝ) < 1 / 2; rw [hfx ⟨y, hyK⟩]; norm_num⟩)
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · refine ⟨ContinuousMap.const X 0, fun _ _ ↦ rfl,
        fun y hyK ↦ False.elim (by simpa using hT hyK),
        fun y hyK ↦ False.elim (by simpa using hT hyK)⟩
    · let g : X → ℝ := fun y ↦ T.inf' hTne (fun x ↦ max 0 ((f x y : ℝ) - 1 / 2))
      have hg_cont : Continuous g := by
        classical
        have hstep : ∀ (T' : Finset K) (hT' : T'.Nonempty),
            Continuous (fun y ↦ T'.inf' hT' (fun x ↦ max 0 ((f x y : ℝ) - 1 / 2))) := by
          intro T'
          induction T' using Finset.induction_on with
          | empty => intro h; exact False.elim (Finset.not_nonempty_empty h)
          | @insert a s _ ih =>
            intro _
            rcases s.eq_empty_or_nonempty with rfl | hsne
            · simpa using continuous_const.max
                ((continuous_subtype_val.comp (f a).continuous).sub continuous_const)
            · have hfun : (fun y ↦ (insert a s).inf' ⟨a, Finset.mem_insert_self a s⟩
                  (fun x ↦ max 0 ((f x y : ℝ) - 1 / 2))) =
                  fun y ↦ min (max 0 ((f a y : ℝ) - 1 / 2))
                    (s.inf' hsne (fun x ↦ max 0 ((f x y : ℝ) - 1 / 2))) := by
                ext y
                exact Finset.inf'_insert (f := fun x ↦ max 0 ((f x y : ℝ) - 1 / 2)) hsne
              rw [hfun]
              exact (continuous_const.max
                ((continuous_subtype_val.comp (f a).continuous).sub continuous_const)).min
                (ih hsne)
        exact hstep T hTne
      let u : C(X, unitInterval) :=
        ⟨fun y ↦ ⟨min 1 (max 0 (2 - 4 * g y)),
          le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,
          Continuous.subtype_mk (continuous_const.min (continuous_const.max
            (continuous_const.sub (continuous_const.mul hg_cont)))) _⟩
      refine ⟨u, fun y hyZ ↦ Subtype.ext ?_, fun y hyK ↦ Subtype.ext ?_, fun y hyK ↦ ?_⟩
      · have hge : (1 / 2 : ℝ) ≤ g y := by
          rw [Finset.le_inf'_iff]; intro x _
          have hf1 : (f x y : ℝ) = 1 := congrArg Subtype.val (hfZ x hyZ)
          rw [hf1]; norm_num
        change min 1 (max 0 (2 - 4 * g y)) = 0
        have hle : 2 - 4 * g y ≤ 0 := by linarith
        rw [max_eq_left hle, min_eq_right zero_le_one]
      · obtain ⟨x₀, hx₀T, hyO⟩ := mem_iUnion₂.mp (hT hyK)
        have hg0 : g y ≤ 0 := (Finset.inf'_le _ hx₀T).trans
          (max_le le_rfl (sub_nonpos.mpr (le_of_lt hyO)))
        have hg_nonneg : 0 ≤ g y := Finset.le_inf' hTne _ fun x _ ↦ le_max_left _ _
        change min 1 (max 0 (2 - 4 * g y)) = 1
        have hge : (1 : ℝ) ≤ 2 - 4 * g y := by linarith
        rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]
      · obtain ⟨x₀, hx₀T, hyO⟩ := mem_iUnion₂.mp (hT hyK)
        refine mem_interior.mpr ⟨O x₀, fun z hz ↦ Subtype.ext ?_,
          isOpen_Iio.preimage (continuous_subtype_val.comp (f x₀).continuous), hyO⟩
        have hg0 : g z ≤ 0 := (Finset.inf'_le _ hx₀T).trans
          (max_le le_rfl (sub_nonpos.mpr (le_of_lt hz)))
        have hg_nonneg : 0 ≤ g z := Finset.le_inf' hTne _ fun x _ ↦ le_max_left _ _
        change min 1 (max 0 (2 - 4 * g z)) = 1
        have hge : (1 : ℝ) ≤ 2 - 4 * g z := by linarith
        rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]
  obtain ⟨u, huZ₀, _, hK_int⟩ := hu_ex
  let Z₁ : Set X := {x : X | u x = 1}
  have hZ₁_closed : IsClosed Z₁ := isClosed_eq u.continuous continuous_const
  let Ic : Set X := (interior Z₁)ᶜ
  have hIc_closed : IsClosed Ic := isClosed_compl_iff.mpr isOpen_interior
  have hIc_sub_S : Ic ⊆ S := fun x hx ↦
    ((mem_union x S K).mp (hSK ▸ mem_univ x)).elim id
      fun hxK ↦ False.elim (hx (hK_int hxK))
  have hcov_closed : Ic ∪ Z₁ = univ := by
    ext x; simp only [Ic, mem_union, mem_compl_iff, mem_univ, iff_true]
    exact or_iff_not_imp_left.mpr fun hnot ↦ interior_subset (not_not.mp hnot)
  have htrace_zero : ∀ W ∈ zeroSets S, Subtype.val '' W ∩ Z₀ ∈ zeroSets X := by
    intro W hWz
    obtain ⟨φ, hφ⟩ := mem_zeroSets_iff_exists_unitInterval.mp hWz
    let φ' : S → ℝ := fun x ↦ max (φ x : ℝ) (u x.1 : ℝ)
    have hφ'_cont : Continuous φ' :=
      (continuous_subtype_val.comp φ.continuous).max
        (continuous_subtype_val.comp (u.continuous.comp continuous_subtype_val))
    have hdenom_pos : ∀ x : Ic,
        0 < φ' ⟨x.1, hIc_sub_S x.2⟩ + (1 - (u x.1 : ℝ)) := fun x ↦ by
      have h1 : 0 ≤ φ' ⟨x.1, hIc_sub_S x.2⟩ := le_max_of_le_left (φ _).2.1
      have h2 : 0 ≤ 1 - (u x.1 : ℝ) := sub_nonneg.mpr (u x.1).2.2
      refine lt_of_le_of_ne (add_nonneg h1 h2) fun hsum ↦ ?_
      obtain ⟨h10, h20⟩ := (add_eq_zero_iff_of_nonneg h1 h2).mp hsum.symm
      have hu1 : (u x.1 : ℝ) = 1 := by linarith
      have hle1 : (1 : ℝ) ≤ φ' ⟨x.1, hIc_sub_S x.2⟩ := hu1 ▸ le_max_right _ _
      linarith
    have hφ'_Ic : Continuous (fun x : Ic ↦ φ' ⟨x.1, hIc_sub_S x.2⟩) :=
      hφ'_cont.comp (continuous_subtype_val.subtype_mk _)
    have hu_Ic : Continuous (fun x : Ic ↦ (u x.1 : ℝ)) :=
      continuous_subtype_val.comp (u.continuous.comp continuous_subtype_val)
    let f₁ : Ic → ℝ := fun x ↦
      φ' ⟨x.1, hIc_sub_S x.2⟩ / (φ' ⟨x.1, hIc_sub_S x.2⟩ + (1 - (u x.1 : ℝ)))
    have hf₁_cont : Continuous f₁ :=
      hφ'_Ic.div (hφ'_Ic.add (continuous_const.sub hu_Ic)) fun x ↦ (hdenom_pos x).ne'
    obtain ⟨h, hh₁, hh₂⟩ := exists_continuous_of_isClosed_agree hIc_closed hZ₁_closed
      hcov_closed hf₁_cont continuous_const fun x h₁ h₂ ↦ by
        have hu1 : (u x : ℝ) = 1 := congrArg Subtype.val h₂
        have hφ'1 : φ' ⟨x, hIc_sub_S h₁⟩ = 1 :=
          le_antisymm (max_le (φ _).2.2 (u x).2.2) (hu1 ▸ le_max_right _ _)
        dsimp only [f₁]; rw [hφ'1, hu1]
    have heq_inter : Subtype.val '' W ∩ Z₀ = h.zeroSet ∩ Z₀ := by
      ext x; simp only [mem_inter_iff, mem_image, ContinuousMap.mem_zeroSet_iff]
      refine ⟨fun ⟨⟨y, hyW, hyx⟩, hyZ₀⟩ ↦ ⟨?_, hyZ₀⟩, fun ⟨hx0, hyZ₀⟩ ↦ ⟨?_, hyZ₀⟩⟩
      · subst hyx
        have hy_not_int : y.1 ∈ Ic := fun hy_int ↦ by
          have hu1 : (u y.1 : ℝ) = 1 := congrArg Subtype.val (interior_subset hy_int)
          have hu0 : (u y.1 : ℝ) = 0 := congrArg Subtype.val (huZ₀ hyZ₀)
          linarith
        rw [hh₁ ⟨y.1, hy_not_int⟩]
        have hu0 : (u y.1 : ℝ) = 0 := congrArg Subtype.val (huZ₀ hyZ₀)
        have hφy : φ y = 0 := by change y ∈ φ ⁻¹' {0}; rwa [← hφ]
        have hφ0 : (φ y : ℝ) = 0 := congrArg Subtype.val hφy
        have hφ'0 : φ' ⟨y.1, hIc_sub_S hy_not_int⟩ = 0 := by simp [φ', hφ0, hu0]
        dsimp only [f₁]; rw [hφ'0]; simp
      · have hx_not_Z₁ : x ∉ Z₁ := fun hxZ₁ ↦ by
          rw [hh₂ ⟨x, hxZ₁⟩] at hx0; norm_num at hx0
        have hx_not_int : x ∈ Ic := fun hx_int ↦ hx_not_Z₁ (interior_subset hx_int)
        rw [hh₁ ⟨x, hx_not_int⟩] at hx0
        have hφ'0 : φ' ⟨x, hIc_sub_S hx_not_int⟩ = 0 :=
          (div_eq_zero_iff.mp hx0).resolve_right (hdenom_pos ⟨x, hx_not_int⟩).ne'
        have hφ0 : (φ ⟨x, hIc_sub_S hx_not_int⟩ : ℝ) = 0 :=
          le_antisymm ((le_max_left _ _).trans hφ'0.le) (φ _).2.1
        exact ⟨⟨x, hIc_sub_S hx_not_int⟩, hφ ▸ Subtype.ext hφ0, rfl⟩
    rw [heq_inter]
    exact inter_mem_zeroSets (mem_zeroSets_iff.mpr ⟨h, rfl⟩) (hℱ.1.1.2.1 hZ₀ℱ)
  let ℱS : Set (Set S) := {A : Set S | A ∈ zeroSets S ∧ Subtype.val '' A ∩ Z₀ ∈ ℱ}
  have hpre_trace : ∀ F ∈ ℱ, Subtype.val ⁻¹' F ∈ ℱS := fun F hF ↦ by
    refine ⟨preimage_mem_zeroSets_of_continuous continuous_subtype_val (hℱ.1.1.2.1 hF), ?_⟩
    convert hℱ.1.inter_mem (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) hF hZ₀ℱ using 1
    ext x; simp only [mem_inter_iff, mem_image, mem_preimage, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨⟨_, hxF⟩, hxZ₀⟩ ↦ ⟨hxF, hxZ₀⟩,
      fun ⟨hxF, hxZ₀⟩ ↦ ⟨⟨hZ₀_sub_S hxZ₀, hxF⟩, hxZ₀⟩⟩
  have hℱS_base : IsSetFilterBase (zeroSets S) ℱS := by
    refine ⟨?_, fun _ hA ↦ hA.1, ?_⟩
    · exact ⟨Subtype.val ⁻¹' Z₀, hpre_trace Z₀ hZ₀ℱ⟩
    · intro A hA B hB
      have heq : Subtype.val '' (A ∩ B) ∩ Z₀ =
          (Subtype.val '' A ∩ Z₀) ∩ (Subtype.val '' B ∩ Z₀) := by
        ext x; simp only [mem_inter_iff, mem_image, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨⟨hxS, hxA, hxB⟩, hxZ₀⟩ ↦ ⟨⟨⟨hxS, hxA⟩, hxZ₀⟩, ⟨⟨hxS, hxB⟩, hxZ₀⟩⟩,
          fun ⟨⟨⟨hxS, hxA⟩, hxZ₀⟩, ⟨_, hxB⟩, _⟩ ↦ ⟨⟨hxS, hxA, hxB⟩, hxZ₀⟩⟩
      have hmem : Subtype.val '' (A ∩ B) ∩ Z₀ ∈ ℱ := by
        rw [heq]
        exact hℱ.1.inter_mem (fun _ hU _ hV ↦ inter_mem_zeroSets hU hV) hA.2 hB.2
      obtain ⟨_, ⟨y, hyAB, rfl⟩, _⟩ := hℱ.1.1.nonempty_of_mem hmem
      exact ⟨A ∩ B, ⟨inter_mem_zeroSets hA.1 hB.1, hmem⟩, ⟨y, hyAB⟩, Subset.rfl⟩
  have hℱS_ultra : IsSetUltrafilter (zeroSets S) ℱS := by
    refine (isSetUltrafilter_iff_forall_inter_nonempty
      (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) hℱS_base).mpr fun W hWz hmeet ↦ ?_
    refine ⟨hWz, ?_⟩
    refine ((isSetUltrafilter_iff_forall_inter_nonempty
      (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) hℱ.1.1).mp hℱ)
      (Subtype.val '' W ∩ Z₀) (htrace_zero W hWz) fun U hU ↦ ?_
    have hUZ₀ : U ∩ Z₀ ∈ ℱ :=
      hℱ.1.inter_mem (fun _ hA _ hB ↦ inter_mem_zeroSets hA hB) hU hZ₀ℱ
    obtain ⟨x, hxW, hxUZ₀⟩ := hmeet (Subtype.val ⁻¹' (U ∩ Z₀)) (hpre_trace (U ∩ Z₀) hUZ₀)
    exact ⟨x.1, ⟨⟨x, hxW, rfl⟩, hxUZ₀.2⟩, hxUZ₀.1⟩
  have hℱS_wcip : HasWeakCountableIntersectionProperty ℱS := by
    rw [hasWeakCountableIntersectionProperty_iff_forall_seq_unitInterval]
    intro f hf
    have hex_h : ∀ n : ℕ, ∃ h : C(X, ℝ),
        Subtype.val '' ((f n) ⁻¹' {0}) ∩ Z₀ = h.zeroSet ∩ Z₀ := fun n ↦ by
      let φ' : S → ℝ := fun x ↦ max (f n x : ℝ) (u x.1 : ℝ)
      have hφ'_cont : Continuous φ' :=
        (continuous_subtype_val.comp (f n).continuous).max
          (continuous_subtype_val.comp (u.continuous.comp continuous_subtype_val))
      have hdenom_pos : ∀ x : Ic,
          0 < φ' ⟨x.1, hIc_sub_S x.2⟩ + (1 - (u x.1 : ℝ)) := fun x ↦ by
        have h1 : 0 ≤ φ' ⟨x.1, hIc_sub_S x.2⟩ := le_max_of_le_left (f n _).2.1
        have h2 : 0 ≤ 1 - (u x.1 : ℝ) := sub_nonneg.mpr (u x.1).2.2
        refine lt_of_le_of_ne (add_nonneg h1 h2) fun hsum ↦ ?_
        obtain ⟨h10, h20⟩ := (add_eq_zero_iff_of_nonneg h1 h2).mp hsum.symm
        have hu1 : (u x.1 : ℝ) = 1 := by linarith
        have hle1 : (1 : ℝ) ≤ φ' ⟨x.1, hIc_sub_S x.2⟩ := hu1 ▸ le_max_right _ _
        linarith
      have hφ'_Ic : Continuous (fun x : Ic ↦ φ' ⟨x.1, hIc_sub_S x.2⟩) :=
        hφ'_cont.comp (continuous_subtype_val.subtype_mk _)
      have hu_Ic : Continuous (fun x : Ic ↦ (u x.1 : ℝ)) :=
        continuous_subtype_val.comp (u.continuous.comp continuous_subtype_val)
      let f₁ : Ic → ℝ := fun x ↦
        φ' ⟨x.1, hIc_sub_S x.2⟩ / (φ' ⟨x.1, hIc_sub_S x.2⟩ + (1 - (u x.1 : ℝ)))
      have hf₁_cont : Continuous f₁ :=
        hφ'_Ic.div (hφ'_Ic.add (continuous_const.sub hu_Ic)) fun x ↦ (hdenom_pos x).ne'
      obtain ⟨h, hh₁, hh₂⟩ := exists_continuous_of_isClosed_agree hIc_closed hZ₁_closed
        hcov_closed hf₁_cont continuous_const fun x h₁ h₂ ↦ by
          have hu1 : (u x : ℝ) = 1 := congrArg Subtype.val h₂
          have hφ'1 : φ' ⟨x, hIc_sub_S h₁⟩ = 1 :=
            le_antisymm (max_le (f n _).2.2 (u x).2.2) (hu1 ▸ le_max_right _ _)
          dsimp only [f₁]; rw [hφ'1, hu1]
      refine ⟨h, ?_⟩
      ext x; simp only [mem_inter_iff, mem_image, mem_preimage, mem_singleton_iff,
        ContinuousMap.mem_zeroSet_iff]
      refine ⟨fun ⟨⟨y, hyW, hyx⟩, hyZ₀⟩ ↦ ⟨?_, hyZ₀⟩, fun ⟨hx0, hyZ₀⟩ ↦ ⟨?_, hyZ₀⟩⟩
      · subst hyx
        have hy_not_int : y.1 ∈ Ic := fun hy_int ↦ by
          have hu1 : (u y.1 : ℝ) = 1 := congrArg Subtype.val (interior_subset hy_int)
          have hu0 : (u y.1 : ℝ) = 0 := congrArg Subtype.val (huZ₀ hyZ₀)
          linarith
        rw [hh₁ ⟨y.1, hy_not_int⟩]
        have hu0 : (u y.1 : ℝ) = 0 := congrArg Subtype.val (huZ₀ hyZ₀)
        have hφ0 : (f n y : ℝ) = 0 := congrArg Subtype.val hyW
        have hφ'0 : φ' ⟨y.1, hIc_sub_S hy_not_int⟩ = 0 := by simp [φ', hφ0, hu0]
        dsimp only [f₁]; rw [hφ'0]; simp
      · have hx_not_Z₁ : x ∉ Z₁ := fun hxZ₁ ↦ by
          rw [hh₂ ⟨x, hxZ₁⟩] at hx0; norm_num at hx0
        have hx_not_int : x ∈ Ic := fun hx_int ↦ hx_not_Z₁ (interior_subset hx_int)
        rw [hh₁ ⟨x, hx_not_int⟩] at hx0
        have hφ'0 : φ' ⟨x, hIc_sub_S hx_not_int⟩ = 0 :=
          (div_eq_zero_iff.mp hx0).resolve_right (hdenom_pos ⟨x, hx_not_int⟩).ne'
        have hφ0 : (f n ⟨x, hIc_sub_S hx_not_int⟩ : ℝ) = 0 :=
          le_antisymm ((le_max_left _ _).trans hφ'0.le) (f n _).2.1
        exact ⟨⟨x, hIc_sub_S hx_not_int⟩, Subtype.ext hφ0, rfl⟩
    choose h hh using hex_h
    obtain ⟨fZ₀, hfZ₀⟩ := mem_zeroSets_iff.mp (hℱ.1.1.2.1 hZ₀ℱ)
    let ψ : ℕ → C(X, ℝ) := Nat.rec fZ₀ (fun n _ ↦ h n)
    have hψ_mem : ∀ m : ℕ, (ψ m).zeroSet ∈ ℱ := fun m ↦ by
      cases m with
      | zero => simpa [ψ, hfZ₀] using hZ₀ℱ
      | succ n =>
        refine hℱ.1.2 _ (hf n).2 (h n).zeroSet (mem_zeroSets_iff.mpr ⟨h n, rfl⟩) ?_
        rw [hh n]; exact inter_subset_left
    obtain ⟨x₀, hx₀⟩ := (hasWeakCountableIntersectionProperty_iff_forall_seq.mp hwcip) ψ hψ_mem
    have hx₀_Z₀ : x₀ ∈ Z₀ := by
      have h0 : x₀ ∈ (ψ 0).zeroSet := mem_iInter.mp hx₀ 0
      simpa [ψ, hfZ₀] using h0
    refine ⟨⟨x₀, hZ₀_sub_S hx₀_Z₀⟩, mem_iInter.mpr fun n ↦ ?_⟩
    have hn : x₀ ∈ (h n).zeroSet ∩ Z₀ := ⟨mem_iInter.mp hx₀ (n + 1), hx₀_Z₀⟩
    rw [← hh n] at hn
    obtain ⟨⟨y, hyW, hyx⟩, _⟩ := hn
    have hy_eq : (⟨x₀, hZ₀_sub_S hx₀_Z₀⟩ : S) = y := Subtype.ext hyx.symm
    rwa [hy_eq]
  have hℱS_free : IsFreeSetFilter ℱS := by
    rw [isFreeSetFilter_iff, eq_empty_iff_forall_notMem]; intro y hy
    have hy_inter : y.1 ∈ ⋂₀ ℱ :=
      mem_sInter.mpr fun F hF ↦ mem_sInter.mp hy (Subtype.val ⁻¹' F) (hpre_trace F hF)
    rw [hfree] at hy_inter; exact hy_inter
  exact (isRealcompactSpace_iff_hasNoFreeWeakCIPZUltrafilter S).mp hS
    ℱS hℱS_ultra hℱS_wcip hℱS_free

/-- **Theorem 6.10(ii)** (in $\mathbf{ZF}$): if $\mathbf{X}$ is a zero-dimensional $T_1$ space
expressible as $X = S \cup K$ where $K$ is compact in $\mathbf{X}$ and $\mathbf{S}$ is
$\mathbb{N}$-compact, then $\mathbf{X}$ is $\mathbb{N}$-compact. -/
theorem isNCompactSpace_of_union_isCompact {X : Type u} [TopologicalSpace X]
    [ZeroDimensionalSpace X] [T1Space X] {S K : Set X} (hSK : S ∪ K = univ)
    (hKc : IsCompact K) (hS : IsNCompactSpace S) : IsNCompactSpace X := by
  rw [isNCompactSpace_iff_hasNoFreeCIPSetUltrafilter_clopenSets]
  intro ℱ hℱ hcip hfree
  have hex_Z₀ : ∃ Z₀ ∈ ℱ, Disjoint K Z₀ := by
    by_contra hno; push Not at hno
    have hK_inter : (K ∩ ⋂₀ ℱ).Nonempty := by
      rw [sInter_eq_iInter]
      refine hKc.inter_iInter_nonempty (fun U : ↥ℱ ↦ U.1)
        (fun U ↦ (hℱ.1.1.2.1 U.2).isClosed) fun T ↦ ?_
      classical
      induction T using Finset.induction_on with
      | empty =>
        obtain ⟨U₀, hU₀⟩ := hℱ.1.1.1
        have hKU₀ : ¬ Disjoint K U₀ := hno U₀ hU₀
        rw [Set.not_disjoint_iff] at hKU₀
        obtain ⟨x, hxK, _⟩ := hKU₀; exact ⟨x, hxK, by simp⟩
      | insert U T' _ _ =>
        have hUT' : ⋂ W ∈ insert U T', W.1 ∈ ℱ :=
          hℱ.1.biInter_mem (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB)
            univ_mem_clopenSets (fun W _ ↦ W.2)
        have hKUT' : ¬ Disjoint K (⋂ W ∈ insert U T', W.1) := hno _ hUT'
        rw [Set.not_disjoint_iff] at hKUT'
        obtain ⟨x, hxK, hxW⟩ := hKUT'
        exact ⟨x, hxK, hxW⟩
    obtain ⟨x, _, hxℱ⟩ := hK_inter
    rw [hfree] at hxℱ; exact hxℱ
  obtain ⟨Z₀, hZ₀ℱ, hKZ₀⟩ := hex_Z₀
  have hZ₀_sub_S : Z₀ ⊆ S := fun x hxZ ↦
    ((mem_union x S K).mp (hSK ▸ mem_univ x)).elim id
      fun hxK ↦ False.elim (Set.disjoint_left.mp hKZ₀ hxK hxZ)
  have htrace_clopen : ∀ W ∈ clopenSets S, Subtype.val '' W ∩ Z₀ ∈ clopenSets X := by
    intro W hWc
    obtain ⟨U, hUo, hUW⟩ := IsInducing.subtypeVal.isOpen_iff.mp hWc.isOpen
    obtain ⟨C, hCc, hCW⟩ := IsInducing.subtypeVal.isClosed_iff.mp hWc.isClosed
    have heq_open : Subtype.val '' W ∩ Z₀ = U ∩ Z₀ := by
      ext x; simp only [mem_inter_iff, mem_image, Subtype.exists, exists_and_right,
        exists_eq_right]
      refine ⟨fun ⟨⟨hxS, hxW⟩, hxZ₀⟩ ↦ ⟨?_, hxZ₀⟩, fun ⟨hxU, hxZ₀⟩ ↦ ⟨⟨hZ₀_sub_S hxZ₀, ?_⟩, hxZ₀⟩⟩
      · rw [← hUW] at hxW; exact hxW
      · rw [← hUW]; exact hxU
    have heq_closed : Subtype.val '' W ∩ Z₀ = C ∩ Z₀ := by
      ext x; simp only [mem_inter_iff, mem_image, Subtype.exists, exists_and_right,
        exists_eq_right]
      refine ⟨fun ⟨⟨hxS, hxW⟩, hxZ₀⟩ ↦ ⟨?_, hxZ₀⟩, fun ⟨hxC, hxZ₀⟩ ↦ ⟨⟨hZ₀_sub_S hxZ₀, ?_⟩, hxZ₀⟩⟩
      · rw [← hCW] at hxW; exact hxW
      · rw [← hCW]; exact hxC
    exact ⟨heq_closed ▸ hCc.inter (hℱ.1.1.2.1 hZ₀ℱ).isClosed,
      heq_open ▸ hUo.inter (hℱ.1.1.2.1 hZ₀ℱ).isOpen⟩
  let ℱS : Set (Set S) := {A : Set S | A ∈ clopenSets S ∧ Subtype.val '' A ∩ Z₀ ∈ ℱ}
  have hpre_trace : ∀ F ∈ ℱ, Subtype.val ⁻¹' F ∈ ℱS := fun F hF ↦ by
    refine ⟨(hℱ.1.1.2.1 hF).preimage continuous_subtype_val, ?_⟩
    convert hℱ.1.inter_mem (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) hF hZ₀ℱ using 1
    ext x; simp only [mem_inter_iff, mem_image, mem_preimage, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨⟨_, hxF⟩, hxZ₀⟩ ↦ ⟨hxF, hxZ₀⟩,
      fun ⟨hxF, hxZ₀⟩ ↦ ⟨⟨hZ₀_sub_S hxZ₀, hxF⟩, hxZ₀⟩⟩
  have hℱS_base : IsSetFilterBase (clopenSets S) ℱS := by
    refine ⟨?_, fun _ hA ↦ hA.1, ?_⟩
    · exact ⟨Subtype.val ⁻¹' Z₀, hpre_trace Z₀ hZ₀ℱ⟩
    · intro A hA B hB
      have heq : Subtype.val '' (A ∩ B) ∩ Z₀ =
          (Subtype.val '' A ∩ Z₀) ∩ (Subtype.val '' B ∩ Z₀) := by
        ext x; simp only [mem_inter_iff, mem_image, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨⟨hxS, hxA, hxB⟩, hxZ₀⟩ ↦ ⟨⟨⟨hxS, hxA⟩, hxZ₀⟩, ⟨⟨hxS, hxB⟩, hxZ₀⟩⟩,
          fun ⟨⟨⟨hxS, hxA⟩, hxZ₀⟩, ⟨_, hxB⟩, _⟩ ↦ ⟨⟨hxS, hxA, hxB⟩, hxZ₀⟩⟩
      have hmem : Subtype.val '' (A ∩ B) ∩ Z₀ ∈ ℱ := by
        rw [heq]
        exact hℱ.1.inter_mem (fun _ hU _ hV ↦ inter_mem_clopenSets hU hV) hA.2 hB.2
      obtain ⟨_, ⟨y, hyAB, rfl⟩, _⟩ := hℱ.1.1.nonempty_of_mem hmem
      exact ⟨A ∩ B, ⟨inter_mem_clopenSets hA.1 hB.1, hmem⟩, ⟨y, hyAB⟩, Subset.rfl⟩
  have hℱS_ultra : IsSetUltrafilter (clopenSets S) ℱS := by
    refine (isSetUltrafilter_iff_forall_inter_nonempty
      (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) hℱS_base).mpr fun W hWc hmeet ↦ ?_
    refine ⟨hWc, ?_⟩
    refine ((isSetUltrafilter_iff_forall_inter_nonempty
      (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) hℱ.1.1).mp hℱ)
      (Subtype.val '' W ∩ Z₀) (htrace_clopen W hWc) fun U hU ↦ ?_
    have hUZ₀ : U ∩ Z₀ ∈ ℱ :=
      hℱ.1.inter_mem (fun _ hA _ hB ↦ inter_mem_clopenSets hA hB) hU hZ₀ℱ
    obtain ⟨x, hxW, hxUZ₀⟩ := hmeet (Subtype.val ⁻¹' (U ∩ Z₀)) (hpre_trace (U ∩ Z₀) hUZ₀)
    exact ⟨x.1, ⟨⟨x, hxW, rfl⟩, hxUZ₀.2⟩, hxUZ₀.1⟩
  have hℱS_cip : HasCountableIntersectionProperty ℱS := by
    rw [hasCountableIntersectionProperty_iff]; intro W hW
    obtain ⟨x₀, hx₀⟩ := hcip (fun n ↦ Subtype.val '' W n ∩ Z₀) fun n ↦ (hW n).2
    have hx₀_0 := mem_iInter.mp hx₀ 0
    refine ⟨⟨x₀, hZ₀_sub_S hx₀_0.2⟩, mem_iInter.mpr fun n ↦ ?_⟩
    obtain ⟨⟨y, hyW, hyx⟩, _⟩ := mem_iInter.mp hx₀ n
    have hy_eq : (⟨x₀, hZ₀_sub_S hx₀_0.2⟩ : S) = y := Subtype.ext hyx.symm
    rwa [hy_eq]
  have hℱS_free : IsFreeSetFilter ℱS := by
    rw [isFreeSetFilter_iff, eq_empty_iff_forall_notMem]; intro y hy
    have hy_inter : y.1 ∈ ⋂₀ ℱ :=
      mem_sInter.mpr fun F hF ↦ mem_sInter.mp hy (Subtype.val ⁻¹' F) (hpre_trace F hF)
    rw [hfree] at hy_inter; exact hy_inter
  exact (isNCompactSpace_iff_hasNoFreeCIPSetUltrafilter_clopenSets S).mp hS
    ℱS hℱS_ultra hℱS_cip hℱS_free

end Papers.arxiv_2408_01461
