module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Sun, "Some properties of selectively
   star-ccc spaces", arXiv:2409.15726, https://arxiv.org/abs/2409.15726. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_15726.Defs
public import Mathlib.Topology.Separation.PerfectlyNormal
public import Mathlib.Topology.Separation.Regular

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Chain Conditions, Star-Lindelöf Equivalences, and Selectively Star-CCC Spaces

This module formalizes under standard Lean axioms the equivalences between chain conditions,
star-Lindelöf covering properties, and selectively $k$-star-ccc properties under separation
hypotheses from Sections 1 and 2 of Yuan Sun, *Some properties of selectively star-ccc spaces*
(`arXiv:2409.15726`).

## Main declarations

- `Papers.arxiv_2409_15726.HasDCCC.isWeaklyStarLindelof_one`: every DCCC space is weakly
  $1$-star-Lindelöf.
- `Papers.arxiv_2409_15726.IsOmegaStarLindelof.hasDCCC_of_regularSpace`,
  `Papers.arxiv_2409_15726.dccc_tfae_of_regularSpace`,
  `Papers.arxiv_2409_15726.hasDCCC_iff_isWeaklyStarLindelof_of_regularSpace`,
  `Papers.arxiv_2409_15726.hasDCCC_iff_isStarLindelof_of_regularSpace`,
  `Papers.arxiv_2409_15726.hasDCCC_iff_isWeaklyStronglyStarLindelof_of_regularSpace`,
  `Papers.arxiv_2409_15726.hasDCCC_iff_isStronglyStarLindelof_of_regularSpace`: in regular spaces,
  $\omega$-star-Lindelöf implies DCCC, collapsing DCCC, weakly $k$-SL ($k \ge 1$), $k$-SL
  ($k \ge 2$), weakly $k$-SSL ($k \ge 2$), $k$-SSL ($k \ge 3$), and $\omega$-SL.
- `Papers.arxiv_2409_15726.HasDCCC.isWeaklyStronglyStarLindelof_one_of_r0Space`,
  `Papers.arxiv_2409_15726.HasDCCC.isWeaklyStronglyStarLindelof_one_of_normalSpace`,
  `Papers.arxiv_2409_15726.dccc_tfae_of_normalSpace`,
  `Papers.arxiv_2409_15726.hasDCCC_iff_isWeaklyStronglyStarLindelof_of_normalSpace`,
  `Papers.arxiv_2409_15726.hasDCCC_iff_isStronglyStarLindelof_of_normalSpace`: in normal spaces
  ($R_0$ or $T_1$), DCCC implies weakly $1$-SSL and collapses DCCC, weakly $k$-SSL ($k \ge 1$),
  $k$-SSL ($k \ge 2$), weakly $1$-SL, $2$-SL, and $\omega$-SL.
- `Papers.arxiv_2409_15726.IsStarLindelof.hasCCC_of_perfectlyNormalSpace`,
  `Papers.arxiv_2409_15726.ccc_tfae_of_perfectlyNormalSpace`: in perfectly normal spaces,
  $1$-star-Lindelöf implies CCC, making CCC, weakly Lindelöf, and $1$-SL equivalent.
- `Papers.arxiv_2409_15726.IsSelectivelyStarCCC.hasDCCC_of_regularSpace`,
  `Papers.arxiv_2409_15726.dccc_selectivelyStarCCC_tfae_of_regularSpace`,
  `Papers.arxiv_2409_15726.hasDCCC_iff_isSelectivelyStarCCC_of_regularSpace`,
  `Papers.arxiv_2409_15726.dccc_selectivelyStarCCC_tfae_of_normalSpace`,
  `Papers.arxiv_2409_15726.hasDCCC_iff_isSelectivelyStarCCC_of_normalSpace`,
  `Papers.arxiv_2409_15726.exists_normal_isWeaklyStronglyStarLindelof_one_not_two_starCCC_iff`,
  `Papers.arxiv_2409_15726.exists_normal_two_ssl_not_one_sl_of_question`:
  characterizations of selectively $k$-star-ccc spaces ($k \ge 3$) in regular and normal spaces,
  including `isWeaklyStronglyStarLindelof_one_iff_isSelectivelyStarCCC_three_of_normalSpace`,
  equivalence of Questions 2.8 and 2.9, and reduction to normal $2$-SSL non-$1$-SL spaces.
- `Papers.arxiv_2409_15726.IsSelectivelyStarCCC.hasDCCC_of_r0Space`,
  `Papers.arxiv_2409_15726.IsSelectivelyStarCCC.hasDCCC_of_t1Space`,
  `Papers.arxiv_2409_15726.IsSelectivelyStarCCC.isWeaklyStronglyStarLindelof_one_of_r0Space`,
  `Papers.arxiv_2409_15726.IsSelectivelyStarCCC.isWeaklyStronglyStarLindelof_one_of_t1Space`,
  `Papers.arxiv_2409_15726.exists_isSelectivelyStarCCC_one_not_hasDCCC`: selectively $1$-star-ccc
  implies both DCCC and weakly $1$-SSL in $R_0$ (hence $T_1$) spaces, together with a concrete
  non-$R_0$ counterexample showing that the separation hypothesis is sharp.

## Source correspondence

- Section 1 (`main.tex`, lines 92–127):
  - Theorem 1.7(1b): `HasDCCC.isWeaklyStarLindelof_one`.
  - Theorem 1.7(2): `IsOmegaStarLindelof.hasDCCC_of_regularSpace`,
    `dccc_tfae_of_regularSpace`, `hasDCCC_iff_isWeaklyStarLindelof_of_regularSpace`,
    `hasDCCC_iff_isStarLindelof_of_regularSpace`.
  - Theorem 1.7(3): `HasDCCC.isWeaklyStronglyStarLindelof_one_of_r0Space`,
    `HasDCCC.isWeaklyStronglyStarLindelof_one_of_normalSpace`, `dccc_tfae_of_normalSpace_r0Space`,
    `dccc_tfae_of_normalSpace`, `hasDCCC_iff_isWeaklyStronglyStarLindelof_of_normalSpace`,
    `hasDCCC_iff_isStronglyStarLindelof_of_normalSpace`.
  - Theorem 1.7(4): `IsStarLindelof.hasCCC_of_perfectlyNormalSpace`,
    `ccc_tfae_of_perfectlyNormalSpace`.
  - Theorem 1.10(2a, 2b): `IsSelectivelyStarCCC.hasDCCC_of_r0Space`,
    `IsSelectivelyStarCCC.hasDCCC_of_t1Space`,
    `IsSelectivelyStarCCC.isWeaklyStronglyStarLindelof_one_of_r0Space`,
    `IsSelectivelyStarCCC.isWeaklyStronglyStarLindelof_one_of_t1Space`,
    `exists_isSelectivelyStarCCC_one_not_hasDCCC`.
- Section 2 (`main.tex`, lines 186–212):
  - Corollary 2.6(1, 2): `IsSelectivelyStarCCC.hasDCCC_of_regularSpace`,
    `dccc_selectivelyStarCCC_tfae_of_regularSpace`,
    `hasDCCC_iff_isSelectivelyStarCCC_of_regularSpace`,
    `dccc_selectivelyStarCCC_tfae_of_normalSpace`,
    `hasDCCC_iff_isSelectivelyStarCCC_of_normalSpace`,
    `isWeaklyStronglyStarLindelof_one_iff_isSelectivelyStarCCC_three_of_normalSpace`.
  - Remark after Question 2.9 (, , lines 209–212):
    `exists_normal_isWeaklyStronglyStarLindelof_one_not_two_starCCC_iff`.

## Formalization Notes

None. Standard general-topology conventions — `[Nonempty X]` when selecting from maximal pairwise
disjoint nonempty open families (`IsSelectivelyStarCCC`, `IsSelectivelyOmegaStarCCC`) and
`[R0Space X]` / `[T1Space X]` for theorems using point-closure separation in normal or general
spaces — are stated explicitly on the corresponding Lean declarations.
-/

@[expose] public section

open Set Filter Topology Cardinal Ordinal

namespace Papers.arxiv_2409_15726

universe u

/-! ### Transfinite helpers on $\omega_1$ and $R_0$ separation helpers -/

section Helpers

private abbrev AlephOneIdx : Type u :=
  ((Cardinal.aleph 1 : Cardinal.{u}).ord).ToType

private lemma not_countable_alephOneIdx : ¬ Countable AlephOneIdx.{u} := by
  intro hcnt
  have hle : #(AlephOneIdx.{u}) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hcnt
  rw [Cardinal.mk_toType, Cardinal.card_ord] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one

private lemma countable_Iio_alephOneIdx (α : AlephOneIdx.{u}) :
    Countable {β : AlephOneIdx.{u} // β < α} := by
  let b : Ordinal.{u} := (Ordinal.ToType.toOrd α).1
  have hb : b < (Cardinal.aleph 1 : Cardinal.{u}).ord := (Ordinal.ToType.toOrd α).2
  have hcard : b.card ≤ Cardinal.aleph0 := by
    have hlt : b.card < Cardinal.aleph 1 := Cardinal.lt_ord.mp hb
    rwa [← Cardinal.succ_aleph0, Order.lt_succ_iff] at hlt
  have hmk : #(b.ToType) ≤ Cardinal.aleph0 := by
    rwa [Cardinal.mk_toType]
  have : Countable b.ToType := Cardinal.mk_le_aleph0_iff.mp hmk
  let emb : {β : AlephOneIdx.{u} // β < α} → b.ToType := fun β ↦
    Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd β.1).1, Ordinal.ToType.mk.symm.lt_iff_lt.mpr β.2⟩
  have hemb_inj : Function.Injective emb := by
    intro β₁ β₂ h
    have h1 := Subtype.ext_iff.mp (Ordinal.ToType.mk.injective h)
    exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext h1))
  exact hemb_inj.countable

private lemma closure_singleton_subset_of_isOpen {X : Type*} [TopologicalSpace X] [R0Space X]
    {x : X} {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) : closure ({x} : Set X) ⊆ U := by
  intro y hy
  have hspec : y ⤳ x := (specializes_iff_mem_closure.mpr hy).symm
  exact hspec.mem_open hU hxU

private lemma closure_singleton_subset_starOf {X : Type*} [TopologicalSpace X]
    {x : X} {𝒰 : Set (Set X)} (h𝒰 : Topology.IsOpenCover 𝒰) :
    closure ({x} : Set X) ⊆ Topology.starOf {x} 𝒰 := by
  intro y hy
  obtain ⟨U, hU, hyU⟩ := h𝒰.exists_mem y
  have hxU : x ∈ U := (specializes_iff_mem_closure.mpr hy).mem_open (h𝒰.isOpen hU) hyU
  exact Topology.mem_starOf.mpr ⟨U, hU, ⟨x, hxU, rfl⟩, hyU⟩

private lemma regularSpace_of_normalSpace_r0Space (X : Type*) [TopologicalSpace X]
    [NormalSpace X] [R0Space X] : RegularSpace X := by
  refine ⟨fun {s a} hs ha ↦ ?_⟩
  have hsub : closure ({a} : Set X) ⊆ sᶜ :=
    closure_singleton_subset_of_isOpen hs.isOpen_compl ha
  have hdisj : Disjoint s (closure ({a} : Set X)) := disjoint_compl_right.mono_right hsub
  have hsep : Disjoint (𝓝ˢ s) (𝓝ˢ (closure ({a} : Set X))) :=
    (normal_separation hs isClosed_closure hdisj).disjoint_nhdsSet
  have hle : 𝓝 a ≤ 𝓝ˢ (closure ({a} : Set X)) := by
    rw [← nhdsSet_singleton]
    exact nhdsSet_mono subset_closure
  exact hsep.mono_right hle

/-- Every pairwise disjoint open family extends by Zorn's lemma to a maximal pairwise disjoint open
family. -/
theorem exists_isMaximalPairwiseDisjointOpenFamily_superset {X : Type*} [TopologicalSpace X]
    {𝒟 : Set (Set X)} (h𝒟 : IsPairwiseDisjointOpenFamily 𝒟) :
    ∃ (𝒜 : Set (Set X)), IsMaximalPairwiseDisjointOpenFamily 𝒜 ∧ 𝒟 ⊆ 𝒜 := by
  let S : Set (Set (Set X)) := {ℬ | IsPairwiseDisjointOpenFamily ℬ ∧ 𝒟 ⊆ ℬ}
  obtain ⟨𝒜, hmax⟩ := zorn_subset S fun c hcs hc ↦ by
    rcases c.eq_empty_or_nonempty with rfl | ⟨ℬ₀, hℬ₀⟩
    · exact ⟨𝒟, ⟨h𝒟, Subset.rfl⟩, fun _ h ↦ h.elim⟩
    · refine ⟨⋃₀ c, ⟨⟨?_, ?_⟩, (hcs hℬ₀).2.trans (subset_sUnion_of_mem hℬ₀)⟩,
        fun s hs ↦ subset_sUnion_of_mem hs⟩
      · rintro A ⟨ℬ, hℬc, hAℬ⟩
        exact (hcs hℬc).1.1 A hAℬ
      · rintro A₁ ⟨ℬ₁, h₁c, hA₁⟩ A₂ ⟨ℬ₂, h₂c, hA₂⟩ hne
        rcases eq_or_ne ℬ₁ ℬ₂ with rfl | hℬne
        · exact (hcs h₁c).1.2 hA₁ hA₂ hne
        · rcases hc h₁c h₂c hℬne with h₁₂ | h₂₁
          · exact (hcs h₂c).1.2 (h₁₂ hA₁) hA₂ hne
          · exact (hcs h₁c).1.2 hA₁ (h₂₁ hA₂) hne
  refine ⟨𝒜, isMaximalPairwiseDisjointOpenFamily_iff.mpr ⟨hmax.prop.1, fun ℬ hℬ hsub ↦ ?_⟩,
    hmax.prop.2⟩
  exact hmax.le_of_ge ⟨hℬ, hmax.prop.2.trans hsub⟩ hsub

private lemma transfinitePoint_not_mem_closure_starOf {X : Type u} [TopologicalSpace X]
    {𝒰 : Set (Set X)}
    (hnot : ∀ A : Set X, A.Countable → closure (Topology.starOf A 𝒰) ≠ Set.univ) :
    ∃ a : AlephOneIdx.{u} → X, ∀ α : AlephOneIdx.{u},
      a α ∉ closure
        (Topology.starOf (Set.range fun β : {β : AlephOneIdx.{u} // β < α} ↦ a β.1) 𝒰) := by
  have hstep : ∀ (α : AlephOneIdx.{u}) (prev : ∀ β, β < α → X),
      ∃ x : X, x ∉ closure (Topology.starOf (Set.range fun β : {β // β < α} ↦ prev β.1 β.2) 𝒰) :=
    fun α prev ↦ by
      have : Countable {β : AlephOneIdx.{u} // β < α} := countable_Iio_alephOneIdx α
      exact nonempty_compl.mpr
        (hnot _ (countable_range fun β : {β // β < α} ↦ prev β.1 β.2))
  let step : ∀ (α : AlephOneIdx.{u}) (prev : ∀ β, β < α → X), X :=
    fun α prev ↦ (hstep α prev).choose
  let a : AlephOneIdx.{u} → X := WellFoundedLT.fix step
  refine ⟨a, fun α ↦ ?_⟩
  have hfix : a α = step α (fun β _ ↦ a β) := WellFoundedLT.fix_eq step α
  rw [hfix]
  exact (hstep α fun β _ ↦ a β).choose_spec

private lemma exists_transfinite_star_separation {X : Type u} [TopologicalSpace X] [R0Space X]
    {𝒰 : Set (Set X)} (h𝒰 : Topology.IsOpenCover 𝒰)
    (hnot : ∀ A : Set X, A.Countable → closure (Topology.starOf A 𝒰) ≠ Set.univ) :
    ∃ (a : AlephOneIdx.{u} → X) (G : AlephOneIdx.{u} → Set X),
      (∀ α, IsOpen (G α)) ∧ (∀ α, closure ({a α} : Set X) ⊆ G α) ∧
      (∀ {α₁ α₂}, α₁ ≠ α₂ → Disjoint (G α₁) (G α₂)) ∧
      LocallyFinite (fun α ↦ closure ({a α} : Set X)) := by
  obtain ⟨a, ha⟩ := transfinitePoint_not_mem_closure_starOf hnot
  let C : AlephOneIdx.{u} → Set X := fun α ↦
    closure (Topology.starOf (Set.range fun β : {β : AlephOneIdx.{u} // β < α} ↦ a β.1) 𝒰)
  let G : AlephOneIdx.{u} → Set X := fun α ↦ Topology.starOf {a α} 𝒰 \ C α
  let K : AlephOneIdx.{u} → Set X := fun α ↦ closure ({a α} : Set X)
  have hG_open : ∀ α, IsOpen (G α) := fun α ↦
    (Topology.isOpen_starOf _ fun _ hU ↦ h𝒰.isOpen hU).sdiff isClosed_closure
  have hK_sub_G : ∀ α, K α ⊆ G α := fun α ↦
    subset_sdiff.mpr ⟨closure_singleton_subset_starOf h𝒰, disjoint_compl_left.mono_left
      (closure_singleton_subset_of_isOpen isClosed_closure.isOpen_compl (ha α))⟩
  have hG_disj_lt : ∀ {β α : AlephOneIdx.{u}}, β < α → Disjoint (G β) (G α) := fun {β α} hβα ↦ by
    rw [Set.disjoint_left]
    intro x hxβ hxα
    refine hxα.2 (subset_closure ?_)
    have hsub : ({a β} : Set X) ⊆ Set.range fun γ : {γ : AlephOneIdx.{u} // γ < α} ↦ a γ.1 :=
      singleton_subset_iff.mpr ⟨⟨β, hβα⟩, rfl⟩
    exact Topology.starOf_mono_left hsub 𝒰 hxβ.1
  have hG_disj : ∀ {α₁ α₂ : AlephOneIdx.{u}}, α₁ ≠ α₂ → Disjoint (G α₁) (G α₂) := by
    intro α₁ α₂ hne
    rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
    · exact hG_disj_lt hlt
    · exact (hne rfl).elim
    · exact (hG_disj_lt hgt).symm
  have hUz_at_most_one : ∀ {U : Set X} (hU : U ∈ 𝒰) {β α : AlephOneIdx.{u}} (hβα : β < α),
      (K β ∩ U).Nonempty → ¬ (K α ∩ U).Nonempty := by
    rintro U hU β α hβα ⟨y₁, hy₁K, hy₁U⟩ ⟨y₂, hy₂K, hy₂U⟩
    have haβU : a β ∈ U := (specializes_iff_mem_closure.mpr hy₁K).mem_open (h𝒰.isOpen hU) hy₁U
    have haαU : a α ∈ U := (specializes_iff_mem_closure.mpr hy₂K).mem_open (h𝒰.isOpen hU) hy₂U
    exact ha α (subset_closure
      (Topology.mem_starOf.mpr ⟨U, hU, ⟨a β, haβU, ⟨⟨β, hβα⟩, rfl⟩⟩, haαU⟩))
  have hK_lf : LocallyFinite K := by
    intro z
    obtain ⟨Uz, hUz, hzUz⟩ := h𝒰.exists_mem z
    refine ⟨Uz, (h𝒰.isOpen hUz).mem_nhds hzUz, Set.Subsingleton.finite fun α₁ h₁ α₂ h₂ ↦ ?_⟩
    rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
    · exact (hUz_at_most_one hUz hlt h₁ h₂).elim
    · rfl
    · exact (hUz_at_most_one hUz hgt h₂ h₁).elim
  exact ⟨a, G, hG_open, hK_sub_G, hG_disj, hK_lf⟩

end Helpers

/-! ### DCCC implies weakly $1$-star-Lindelöf -/

/-- Every topological space satisfying the discrete countable chain condition (DCCC) is weakly
$1$-star-Lindelöf. -/
theorem HasDCCC.isWeaklyStarLindelof_one {X : Type u} [TopologicalSpace X] (h : HasDCCC X) :
    IsWeaklyStarLindelof 1 X := by
  rw [isWeaklyStarLindelof_iff]
  intro 𝒰 h𝒰
  by_contra hnot
  push Not at hnot
  have hstep : ∀ (α : AlephOneIdx.{u}) (prev : ∀ β, β < α → X × 𝒰),
      ∃ p : X × 𝒰, p.1 ∈ (p.2 : Set X) ∧
        p.1 ∉ closure (Topology.starOf
          (⋃ β : {β : AlephOneIdx.{u} // β < α}, ((prev β.1 β.2).2 : Set X)) 𝒰) := by
    intro α prev
    have : Countable {β : AlephOneIdx.{u} // β < α} := countable_Iio_alephOneIdx α
    let f : {β : AlephOneIdx.{u} // β < α} → Set X := fun β ↦ ((prev β.1 β.2).2 : Set X)
    have hsub : Set.range f ⊆ 𝒰 := by
      rintro _ ⟨β, rfl⟩
      exact (prev β.1 β.2).2.2
    have hcnt : (Set.range f).Countable := countable_range f
    have hne : closure (iteratedStar 1 (⋃₀ Set.range f) 𝒰) ≠ Set.univ := hnot _ hsub hcnt
    rw [iteratedStar_one, sUnion_range] at hne
    obtain ⟨x, hx⟩ := nonempty_compl.mpr hne
    obtain ⟨U, hU, hxU⟩ := h𝒰.exists_mem x
    exact ⟨(x, ⟨U, hU⟩), hxU, hx⟩
  let step : ∀ (α : AlephOneIdx.{u}) (prev : ∀ β, β < α → X × 𝒰), X × 𝒰 :=
    fun α prev ↦ (hstep α prev).choose
  let seq : AlephOneIdx.{u} → X × 𝒰 := WellFoundedLT.fix step
  have hseq : ∀ α : AlephOneIdx.{u}, (seq α).1 ∈ ((seq α).2 : Set X) ∧
      (seq α).1 ∉ closure (Topology.starOf
        (⋃ β : {β : AlephOneIdx.{u} // β < α}, ((seq β.1).2 : Set X)) 𝒰) := fun α ↦ by
    have hfix : seq α = step α (fun β _ ↦ seq β) := WellFoundedLT.fix_eq step α
    rw [hfix]
    exact (hstep α fun β _ ↦ seq β).choose_spec
  let F : AlephOneIdx.{u} → Set X := fun α ↦
    closure (Topology.starOf (⋃ β : {β : AlephOneIdx.{u} // β < α}, ((seq β.1).2 : Set X)) 𝒰)
  let W : AlephOneIdx.{u} → Set X := fun α ↦ ((seq α).2 : Set X) \ F α
  have hW_open : ∀ α, IsOpen (W α) := fun α ↦
    (h𝒰.isOpen (seq α).2.2).sdiff isClosed_closure
  have hW_mem : ∀ α, (seq α).1 ∈ W α := fun α ↦ ⟨(hseq α).1, (hseq α).2⟩
  have hUz_disj : ∀ {V : Set X} (hV : V ∈ 𝒰) {β α : AlephOneIdx.{u}} (hβα : β < α),
      (W β ∩ V).Nonempty → ¬ (W α ∩ V).Nonempty := by
    rintro V hV β α hβα ⟨y, hyW, hyV⟩ ⟨z, hzW, hzV⟩
    have hV_sub : V ⊆ F α := by
      intro w hwV
      refine subset_closure (Topology.mem_starOf.mpr ⟨V, hV, ⟨y, hyV, ?_⟩, hwV⟩)
      exact mem_iUnion.mpr ⟨⟨β, hβα⟩, hyW.1⟩
    exact hzW.2 (hV_sub hzV)
  have hWinj : Function.Injective W := by
    intro α₁ α₂ heq
    rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
    · exfalso
      have hne : (W α₁ ∩ ((seq α₁).2 : Set X)).Nonempty :=
        ⟨(seq α₁).1, hW_mem α₁, (hseq α₁).1⟩
      exact hUz_disj (seq α₁).2.2 hlt hne (heq ▸ hne)
    · rfl
    · exfalso
      have hne : (W α₂ ∩ ((seq α₂).2 : Set X)).Nonempty :=
        ⟨(seq α₂).1, hW_mem α₂, (hseq α₂).1⟩
      exact hUz_disj (seq α₂).2.2 hgt hne (heq.symm ▸ hne)
  have hdisc : IsDiscreteOpenFamily (Set.range W) := by
    rw [isDiscreteOpenFamily_iff]
    refine ⟨?_, fun z ↦ ?_⟩
    · rintro _ ⟨α, rfl⟩
      exact ⟨hW_open α, ⟨(seq α).1, hW_mem α⟩⟩
    · obtain ⟨Uz, hUz, hzUz⟩ := h𝒰.exists_mem z
      refine ⟨Uz, (h𝒰.isOpen hUz).mem_nhds hzUz, ?_⟩
      rintro _ ⟨α₁, rfl⟩ _ ⟨α₂, rfl⟩ h₁ h₂
      rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
      · exact (hUz_disj hUz hlt h₁ h₂).elim
      · rfl
      · exact (hUz_disj hUz hgt h₂ h₁).elim
  have hcnt : (Set.range W).Countable := h.countable hdisc
  have : Countable (Set.range W) := hcnt.to_subtype
  exact not_countable_alephOneIdx (Set.rangeFactorization_injective.mpr hWinj).countable

/-! ### Regular spaces: $\omega$-star-Lindelöf implies DCCC -/

/-- In a regular space, the $\omega$-star-Lindelöf property implies the discrete countable chain
condition (DCCC). -/
theorem IsOmegaStarLindelof.hasDCCC_of_regularSpace {X : Type u} [TopologicalSpace X]
    [RegularSpace X] (h : IsOmegaStarLindelof X) : HasDCCC X := by
  rw [hasDCCC_iff]
  intro 𝒟 h𝒟
  by_contra hncnt
  have hnot_cnt : ¬ Countable 𝒟 := fun hcnt ↦
    hncnt (Subtype.range_coe (s := 𝒟) ▸ countable_range (Subtype.val : 𝒟 → Set X))
  have : Infinite 𝒟 := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hnot_cnt Finite.to_countable
  have hcard_mul : #𝒟 * Cardinal.aleph0 = #𝒟 := Cardinal.mk_mul_aleph0_eq
  have hcard_prod : #(𝒟 × ℕ) = #𝒟 := by
    rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_uzero, Cardinal.lift_aleph0, hcard_mul]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard_prod
  let I : ℕ → Set 𝒟 := fun k ↦ Set.range fun d : 𝒟 ↦ e (d, k)
  have hI_uncnt : ∀ k, ¬ (I k).Countable := fun k hIk ↦ by
    have : Countable (I k) := hIk.to_subtype
    have hinj : Function.Injective (fun d : 𝒟 ↦ (⟨e (d, k), ⟨d, rfl⟩⟩ : I k)) := fun d₁ d₂ hd ↦ by
      have heq : e (d₁, k) = e (d₂, k) := congrArg Subtype.val hd
      exact congrArg Prod.fst (e.injective heq)
    exact hnot_cnt hinj.countable
  have hI_disj : ∀ {k₁ k₂}, k₁ ≠ k₂ → Disjoint (I k₁) (I k₂) := fun {k₁ k₂} hne ↦ by
    rw [Set.disjoint_left]
    rintro _ ⟨d₁, rfl⟩ ⟨d₂, heq⟩
    exact hne (congrArg Prod.snd (e.injective heq.symm))
  -- For every d : 𝒟, pick p d ∈ d.1 and build nested neighborhoods V d n (n : ℕ)
  choose p hp using fun d : 𝒟 ↦ h𝒟.nonempty d.2
  have hreg_step : ∀ (d : 𝒟) {U : Set X}, IsOpen U → p d ∈ U →
      ∃ V : Set X, IsOpen V ∧ p d ∈ V ∧ closure V ⊆ U := by
    intro d U hUo hpU
    obtain ⟨t, ht_nhds, ht_cl, htU⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds hpU)
    obtain ⟨V, hVt, hVo, hpV⟩ := mem_nhds_iff.mp ht_nhds
    exact ⟨V, hVo, hpV, (closure_minimal hVt ht_cl).trans htU⟩
  let Vpair : ∀ d : 𝒟, ℕ → {W : Set X // IsOpen W ∧ p d ∈ W} := fun d ↦
    Nat.rec ⟨d.1, h𝒟.isOpen d.2, hp d⟩ fun _ prev ↦
      ⟨(hreg_step d prev.2.1 prev.2.2).choose,
        (hreg_step d prev.2.1 prev.2.2).choose_spec.1,
        (hreg_step d prev.2.1 prev.2.2).choose_spec.2.1⟩
  let V : 𝒟 → ℕ → Set X := fun d n ↦ (Vpair d n).1
  have hV_zero : ∀ d, V d 0 = d.1 := fun _ ↦ rfl
  have hV_open : ∀ d n, IsOpen (V d n) := fun d n ↦ (Vpair d n).2.1
  have hp_mem : ∀ d n, p d ∈ V d n := fun d n ↦ (Vpair d n).2.2
  have hcl_sub : ∀ d n, closure (V d (n + 1)) ⊆ V d n := fun d n ↦
    (hreg_step d (Vpair d n).2.1 (Vpair d n).2.2).choose_spec.2.2
  have hV_step : ∀ d n, V d (n + 1) ⊆ V d n := fun d n ↦
    subset_closure.trans (hcl_sub d n)
  have hV_add : ∀ d m c, V d (m + c) ⊆ V d m := fun d m c ↦ by
    induction c with
    | zero => exact Subset.rfl
    | succ c ih => exact (hV_step d (m + c)).trans ih
  have hV_anti : ∀ d {m n}, m ≤ n → V d n ⊆ V d m := fun d {m n} hmn ↦ by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact hV_add d m c
  have hV_sub_D : ∀ d n, V d n ⊆ d.1 := fun d n ↦ hV_zero d ▸ hV_anti d (Nat.zero_le n)
  have hcl_sub_D : ∀ d n, closure (V d (n + 1)) ⊆ d.1 := fun d n ↦
    (hcl_sub d n).trans (hV_sub_D d n)
  let active : 𝒟 → Prop := fun d ↦ ∃ k, d ∈ I k
  let Fset : 𝒟 → Set X := fun d ↦ by classical exact if active d then closure (V d 1) else ∅
  have hF_lf : LocallyFinite Fset := by
    refine h𝒟.locallyFinite.subset fun d ↦ ?_
    dsimp only [Fset]
    split_ifs with hact
    · exact hcl_sub_D d 0
    · exact empty_subset _
  have hF_closed : IsClosed (⋃ d : 𝒟, Fset d) := by
    refine hF_lf.isClosed_iUnion fun d ↦ ?_
    dsimp only [Fset]
    split_ifs
    · exact isClosed_closure
    · exact isClosed_empty
  let W₀ : Set X := (⋃ d : 𝒟, Fset d)ᶜ
  let shell : 𝒟 → ℕ → Set X := fun d m ↦ V d m \ closure (V d (m + 2))
  let 𝒰 : Set (Set X) :=
    {W₀} ∪ (⋃ k : ℕ, ⋃ d ∈ I k, (Set.image (shell d) (Set.Iio k) ∪ {V d k}))
  have h𝒰 : Topology.IsOpenCover 𝒰 := by
    rw [Topology.isOpenCover_iff]
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · intro U hU
      rcases hU with rfl | hU
      · exact hF_closed.isOpen_compl
      · simp only [mem_iUnion, mem_union, mem_image, mem_Iio, mem_singleton_iff] at hU
        rcases hU with ⟨k, d, -, ⟨m, -, rfl⟩ | rfl⟩
        · exact (hV_open d m).sdiff isClosed_closure
        · exact hV_open d k
    · by_cases hx : x ∈ W₀
      · exact mem_sUnion.mpr ⟨W₀, Or.inl rfl, hx⟩
      · have hxU : x ∈ ⋃ d : 𝒟, Fset d := notMem_compl_iff.mp hx
        obtain ⟨d, hxd⟩ := mem_iUnion.mp hxU
        dsimp only [Fset] at hxd
        split_ifs at hxd with hact
        · obtain ⟨k, hdk⟩ := hact
          have hxV0 : x ∈ V d 0 := hcl_sub d 0 hxd
          by_cases hxk : x ∈ V d k
          · refine mem_sUnion.mpr ⟨V d k, Or.inr ?_, hxk⟩
            exact mem_iUnion.mpr ⟨k, mem_iUnion₂.mpr ⟨d, hdk, Or.inr rfl⟩⟩
          · have hcov_d : ∀ n, V d 0 ⊆ V d n ∪ ⋃ m ∈ Set.Iio n, shell d m := by
              intro n
              induction n with
              | zero => simp [hV_zero]
              | succ n ih =>
                intro y hy0
                rcases ih hy0 with hyn | hy_sh
                · by_cases hyn1 : y ∈ V d (n + 1)
                  · exact Or.inl hyn1
                  · by_cases hycl : y ∈ closure (V d (n + 2))
                    · exact Or.inl (hcl_sub d (n + 1) hycl)
                    · refine Or.inr (mem_iUnion₂.mpr ⟨n, Nat.lt_succ_self n, ⟨hyn, hycl⟩⟩)
                · refine Or.inr ?_
                  obtain ⟨m, hm, hym⟩ := mem_iUnion₂.mp hy_sh
                  exact mem_iUnion₂.mpr ⟨m, hm.trans (Nat.lt_succ_self n), hym⟩
            rcases hcov_d k hxV0 with hxk' | hx_sh
            · exact (hxk hxk').elim
            · obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.mp hx_sh
              refine mem_sUnion.mpr ⟨shell d m, Or.inr ?_, hxm⟩
              exact mem_iUnion.mpr ⟨k, mem_iUnion₂.mpr ⟨d, hdk, Or.inl ⟨m, hm, rfl⟩⟩⟩
        · exact hxd.elim
  obtain ⟨k, hk, 𝒰', h𝒰'sub, h𝒰'cnt, hcov⟩ := h.exists_pos_countable_subfamily h𝒰
  have hW₀_disj : ∀ d ∈ I k, Disjoint W₀ (closure (V d 1)) := by
    intro d hdk
    rw [Set.disjoint_left]
    intro x hxW₀ hxcl
    apply hxW₀
    refine mem_iUnion.mpr ⟨d, ?_⟩
    dsimp only [Fset]
    split_ifs with hact
    · exact hxcl
    · exact (hact ⟨k, hdk⟩).elim
  have hmem_𝒰_cases : ∀ U ∈ 𝒰, U = W₀ ∨ ∃ k' : ℕ, ∃ d' ∈ I k',
      (∃ m < k', U = shell d' m) ∨ U = V d' k' := by
    intro U hU
    rcases hU with rfl | hU
    · exact Or.inl rfl
    · right
      simp only [mem_iUnion, mem_union, mem_image, mem_Iio, mem_singleton_iff] at hU
      obtain ⟨k', d', hd', ⟨m, hm, rfl⟩ | rfl⟩ := hU
      · exact ⟨k', d', hd', Or.inl ⟨m, hm, rfl⟩⟩
      · exact ⟨k', d', hd', Or.inr rfl⟩
  have h𝒟_disj : ∀ {d₁ d₂ : 𝒟}, d₁ ≠ d₂ → Disjoint d₁.1 d₂.1 := fun {d₁ d₂} hne ↦
    h𝒟.isPairwiseDisjointOpenFamily.pairwiseDisjoint d₁.2 d₂.2 (Subtype.coe_ne_coe.mpr hne)
  let H : Set 𝒟 := {d ∈ I k | ∃ U ∈ 𝒰', U ≠ W₀ ∧ (U ∩ d.1).Nonempty}
  have hH_cnt : H.Countable := by
    let 𝒱 : Set (Set X) := {U ∈ 𝒰' | U ≠ W₀ ∧ (∃ d ∈ I k, (U ∩ d.1).Nonempty)}
    have h𝒱_cnt : 𝒱.Countable := h𝒰'cnt.mono fun _ hU ↦ hU.1
    have : Countable 𝒱 := h𝒱_cnt.to_subtype
    have hmap : ∀ d : H, ∃ v : 𝒱, (v.1 ∩ d.1.1).Nonempty := fun d ↦ by
      obtain ⟨U, hU', hneW, hUd⟩ := d.2.2
      exact ⟨⟨U, hU', hneW, d.1, d.2.1, hUd⟩, hUd⟩
    choose f hf using hmap
    have hfinj : Function.Injective f := by
      intro d₁ d₂ hfd
      have hU_mem : (f d₁).1 ∈ 𝒰 := h𝒰'sub (f d₁).2.1
      rcases hmem_𝒰_cases (f d₁).1 hU_mem with hW | ⟨k', d', -, hUform⟩
      · exact ((f d₁).2.2.1 hW).elim
      · have hsub_d' : (f d₁).1 ⊆ d'.1 := by
          rcases hUform with ⟨m, -, hsh⟩ | hcore
          · rw [hsh]
            exact sdiff_subset.trans (hV_sub_D d' m)
          · rw [hcore]
            exact hV_sub_D d' k'
        have hd₁_eq : d₁.1 = d' := by
          by_contra hne
          obtain ⟨w₁, hw₁f, hw₁d⟩ := hf d₁
          exact (h𝒟_disj hne).le_bot ⟨hw₁d, hsub_d' hw₁f⟩
        have hd₂_eq : d₂.1 = d' := by
          by_contra hne
          obtain ⟨w₂, hw₂f, hw₂d⟩ := hfd ▸ hf d₂
          exact (h𝒟_disj hne).le_bot ⟨hw₂d, hsub_d' hw₂f⟩
        exact Subtype.ext (hd₁_eq.trans hd₂_eq.symm)
    have : Countable H := hfinj.countable
    exact to_countable H
  have hdiff_ne : (I k \ H).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact hI_uncnt k (hH_cnt.mono hemp)
  obtain ⟨d₀, hd₀k, hd₀H⟩ := hdiff_ne
  have hbase : Disjoint (⋃₀ 𝒰') (closure (V d₀ 1)) := by
    rw [Set.disjoint_left]
    intro x hx𝒰' hxcl
    obtain ⟨U, hU', hxU⟩ := mem_sUnion.mp hx𝒰'
    rcases eq_or_ne U W₀ with rfl | hneW
    · exact (hW₀_disj d₀ hd₀k).le_bot ⟨hxU, hxcl⟩
    · exact hd₀H ⟨hd₀k, U, hU', hneW, ⟨x, hxU, hcl_sub_D d₀ 0 hxcl⟩⟩
  have hstep_disj : ∀ {r : ℕ} (hr : r < k) {S : Set X},
      Disjoint S (closure (V d₀ (r + 1))) →
        Disjoint (Topology.starOf S 𝒰) (closure (V d₀ (r + 2))) := by
    intro r hr S hS
    rw [Set.disjoint_left]
    intro y hy_star hy_cl
    obtain ⟨U, hU, ⟨z, hzU, hzS⟩, hyU⟩ := Topology.mem_starOf.mp hy_star
    have hle1 : 1 ≤ r + 2 := by omega
    have hy_cl1 : y ∈ closure (V d₀ 1) := closure_mono (hV_anti d₀ hle1) hy_cl
    rcases hmem_𝒰_cases U hU with rfl | ⟨k', d', hd'k', hUform⟩
    · exact (hW₀_disj d₀ hd₀k).le_bot ⟨hyU, hy_cl1⟩
    · have hU_sub_d' : U ⊆ d'.1 := by
        rcases hUform with ⟨m, -, rfl⟩ | rfl
        · exact sdiff_subset.trans (hV_sub_D d' m)
        · exact hV_sub_D d' k'
      have hd'_eq : d' = d₀ := by
        by_contra hne
        exact (h𝒟_disj hne).le_bot ⟨hU_sub_d' hyU, hcl_sub_D d₀ 0 hy_cl1⟩
      have hk'_eq : k' = k := by
        by_contra hkne
        exact (hI_disj hkne).le_bot ⟨hd'k', hd'_eq ▸ hd₀k⟩
      subst hk'_eq
      rcases hUform with ⟨m, hmk, rfl⟩ | rfl
      · rw [hd'_eq] at hzU hyU
        rcases lt_or_ge m (r + 1) with hmr | hrm
        · have hmr' : m + 2 ≤ r + 2 := Nat.add_le_add_right (Nat.succ_le_of_lt hmr) 1
          have hy_in_clm2 : y ∈ closure (V d₀ (m + 2)) :=
            closure_mono (hV_anti d₀ hmr') hy_cl
          exact hyU.2 hy_in_clm2
        · have hz_in_cl : z ∈ closure (V d₀ (r + 1)) :=
            subset_closure (hV_anti d₀ hrm hzU.1)
          exact hS.le_bot ⟨hzS, hz_in_cl⟩
      · rw [hd'_eq] at hzU
        have hz_in_cl : z ∈ closure (V d₀ (r + 1)) :=
          subset_closure (hV_anti d₀ (Nat.succ_le_of_lt hr) hzU)
        exact hS.le_bot ⟨hzS, hz_in_cl⟩
  have hind : ∀ r ≤ k, Disjoint (iteratedStar r (⋃₀ 𝒰') 𝒰) (closure (V d₀ (r + 1))) := by
    intro r hr
    induction r with
    | zero =>
      rw [iteratedStar_zero]
      exact hbase
    | succ r ih =>
      rw [iteratedStar_succ]
      exact hstep_disj (Nat.lt_of_succ_le hr) (ih (Nat.le_of_succ_le hr))
  have hdisj_k : Disjoint (iteratedStar k (⋃₀ 𝒰') 𝒰) (closure (V d₀ (k + 1))) :=
    hind k le_rfl
  exact hdisj_k.le_bot ⟨hcov.symm ▸ mem_univ (p d₀), subset_closure (hp_mem d₀ (k + 1))⟩

/-- In any regular space $X$, the discrete countable chain condition (DCCC), the weakly
$1$-star-Lindelöf property, the $2$-star-Lindelöf property, and the $\omega$-star-Lindelöf property
are equivalent. -/
theorem dccc_tfae_of_regularSpace (X : Type u) [TopologicalSpace X] [RegularSpace X] :
    List.TFAE [HasDCCC X, IsWeaklyStarLindelof 1 X, IsStarLindelof 2 X, IsOmegaStarLindelof X] := by
  tfae_have 1 → 2 := HasDCCC.isWeaklyStarLindelof_one
  tfae_have 2 → 3 := IsWeaklyStarLindelof.isStarLindelof_succ
  tfae_have 3 → 4 := fun h ↦ h.isOmegaStarLindelof (by omega)
  tfae_have 4 → 1 := IsOmegaStarLindelof.hasDCCC_of_regularSpace
  tfae_finish

/-- In a regular space, `HasDCCC X` is equivalent to `IsWeaklyStarLindelof k X` for every
$k \ge 1$. -/
theorem hasDCCC_iff_isWeaklyStarLindelof_of_regularSpace {X : Type u} [TopologicalSpace X]
    [RegularSpace X] {k : ℕ} (hk : 1 ≤ k) :
    HasDCCC X ↔ IsWeaklyStarLindelof k X := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le hk with rfl | hlt
    · exact h.isWeaklyStarLindelof_one
    · exact (h.isWeaklyStarLindelof_one.isStarLindelof_succ.mono hlt).isWeaklyStarLindelof
  · exact (h.isStarLindelof_succ.isOmegaStarLindelof (Nat.succ_pos k)).hasDCCC_of_regularSpace

/-- In a regular space, `HasDCCC X` is equivalent to `IsStarLindelof k X` for every $k \ge 2$. -/
theorem hasDCCC_iff_isStarLindelof_of_regularSpace {X : Type u} [TopologicalSpace X]
    [RegularSpace X] {k : ℕ} (hk : 2 ≤ k) :
    HasDCCC X ↔ IsStarLindelof k X := by
  refine ⟨fun h ↦ h.isWeaklyStarLindelof_one.isStarLindelof_succ.mono hk,
    fun h ↦ (h.isOmegaStarLindelof (by omega)).hasDCCC_of_regularSpace⟩

/-- In a regular space, `HasDCCC X` is equivalent to `IsWeaklyStronglyStarLindelof k X` for every
$k \ge 2$. -/
theorem hasDCCC_iff_isWeaklyStronglyStarLindelof_of_regularSpace {X : Type u} [TopologicalSpace X]
    [RegularSpace X] {k : ℕ} (hk : 2 ≤ k) :
    HasDCCC X ↔ IsWeaklyStronglyStarLindelof k X :=
  ⟨fun h ↦ h.isWeaklyStarLindelof_one.isWeaklyStronglyStarLindelof_succ.mono hk,
   fun h ↦ (h.isWeaklyStarLindelof.isStarLindelof_succ.isOmegaStarLindelof
     (Nat.succ_pos k)).hasDCCC_of_regularSpace⟩

/-- In a regular space, `HasDCCC X` is equivalent to `IsStronglyStarLindelof k X` for every
$k \ge 3$. -/
theorem hasDCCC_iff_isStronglyStarLindelof_of_regularSpace {X : Type u} [TopologicalSpace X]
    [RegularSpace X] {k : ℕ} (hk : 3 ≤ k) :
    HasDCCC X ↔ IsStronglyStarLindelof k X :=
  ⟨fun h ↦
    h.isWeaklyStarLindelof_one.isStarLindelof_succ.isStronglyStarLindelof_succ.mono hk,
   fun h ↦ (h.isOmegaStarLindelof (by omega)).hasDCCC_of_regularSpace⟩

/-! ### Normal spaces: DCCC implies weakly strongly $1$-star-Lindelöf -/

/-- Every normal $R_0$ space satisfying the discrete countable chain condition (DCCC) is weakly
strongly $1$-star-Lindelöf. -/
theorem HasDCCC.isWeaklyStronglyStarLindelof_one_of_r0Space {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [R0Space X] (h : HasDCCC X) : IsWeaklyStronglyStarLindelof 1 X := by
  rw [isWeaklyStronglyStarLindelof_iff]
  intro 𝒰 h𝒰
  by_contra hnot
  push Not at hnot
  have hnot' : ∀ A : Set X, A.Countable → closure (Topology.starOf A 𝒰) ≠ Set.univ := fun A hAcnt ↦
    by simpa only [iteratedStar_one] using hnot A hAcnt
  obtain ⟨a, G, hG_open, hK_sub_G, hG_disj, hK_lf⟩ := exists_transfinite_star_separation h𝒰 hnot'
  let K : AlephOneIdx.{u} → Set X := fun α ↦ closure ({a α} : Set X)
  have ha_in_K : ∀ α, a α ∈ K α := fun α ↦ subset_closure rfl
  have hF₀_closed : IsClosed (⋃ α : AlephOneIdx.{u}, K α) :=
    hK_lf.isClosed_iUnion fun _ ↦ isClosed_closure
  obtain ⟨H, hH_open, hF₀H, hclH⟩ :=
    normal_exists_closure_subset hF₀_closed (isOpen_iUnion hG_open) (iUnion_mono hK_sub_G)
  let D : AlephOneIdx.{u} → Set X := fun α ↦ G α ∩ H
  have ha_mem_D : ∀ α, a α ∈ D α := fun α ↦
    ⟨hK_sub_G α (ha_in_K α), hF₀H (mem_iUnion.mpr ⟨α, ha_in_K α⟩)⟩
  have hD_inj : Function.Injective D := fun α₁ α₂ heq ↦ by
    by_contra hne
    exact ((hG_disj hne).mono inter_subset_left inter_subset_left).le_bot
      ⟨ha_mem_D α₁, heq.symm ▸ ha_mem_D α₁⟩
  have hD_disc : IsDiscreteOpenFamily (Set.range D) := by
    rw [isDiscreteOpenFamily_iff]
    refine ⟨?_, fun z ↦ ?_⟩
    · rintro _ ⟨α, rfl⟩
      exact ⟨(hG_open α).inter hH_open, ⟨a α, ha_mem_D α⟩⟩
    · by_cases hz : z ∈ ⋃ α : AlephOneIdx.{u}, G α
      · obtain ⟨α₀, hzG⟩ := mem_iUnion.mp hz
        refine ⟨G α₀, (hG_open α₀).mem_nhds hzG, ?_⟩
        rintro _ ⟨α₁, rfl⟩ _ ⟨α₂, rfl⟩ ⟨x₁, hx₁D, hx₁G⟩ ⟨x₂, hx₂D, hx₂G⟩
        have h₁ : α₁ = α₀ := not_ne_iff.mp fun hne ↦ (hG_disj hne).le_bot ⟨hx₁D.1, hx₁G⟩
        have h₂ : α₂ = α₀ := not_ne_iff.mp fun hne ↦ (hG_disj hne).le_bot ⟨hx₂D.1, hx₂G⟩
        rw [h₁, h₂]
      · refine ⟨(closure H)ᶜ, isClosed_closure.isOpen_compl.mem_nhds (fun hzcl ↦ hz (hclH hzcl)),
          ?_⟩
        rintro _ ⟨α₁, rfl⟩ _ ⟨α₂, rfl⟩ ⟨x₁, hx₁D, hx₁c⟩ -
        exact (hx₁c (subset_closure hx₁D.2)).elim
  have hcnt : (Set.range D).Countable := h.countable hD_disc
  have : Countable (Set.range D) := hcnt.to_subtype
  exact not_countable_alephOneIdx (Set.rangeFactorization_injective.mpr hD_inj).countable

/-- Every normal $T_1$ space satisfying the discrete countable chain condition (DCCC) is weakly
strongly $1$-star-Lindelöf. -/
theorem HasDCCC.isWeaklyStronglyStarLindelof_one_of_normalSpace {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [T1Space X] (h : HasDCCC X) : IsWeaklyStronglyStarLindelof 1 X :=
  h.isWeaklyStronglyStarLindelof_one_of_r0Space

/-- In any normal $R_0$ space $X$, the discrete countable chain condition (DCCC), the weakly
strongly $1$-star-Lindelöf property, the strongly $2$-star-Lindelöf property, the weakly
$1$-star-Lindelöf property, the $2$-star-Lindelöf property, and the $\omega$-star-Lindelöf
property are equivalent. -/
theorem dccc_tfae_of_normalSpace_r0Space (X : Type u) [TopologicalSpace X]
    [NormalSpace X] [R0Space X] :
    List.TFAE [HasDCCC X, IsWeaklyStronglyStarLindelof 1 X, IsStronglyStarLindelof 2 X,
      IsWeaklyStarLindelof 1 X, IsStarLindelof 2 X, IsOmegaStarLindelof X] := by
  have : RegularSpace X := regularSpace_of_normalSpace_r0Space X
  tfae_have 1 → 2 := HasDCCC.isWeaklyStronglyStarLindelof_one_of_r0Space
  tfae_have 2 → 3 := IsWeaklyStronglyStarLindelof.isStronglyStarLindelof_succ
  tfae_have 3 → 5 := IsStronglyStarLindelof.isStarLindelof
  tfae_have 2 → 4 := IsWeaklyStronglyStarLindelof.isWeaklyStarLindelof
  tfae_have 4 → 5 := IsWeaklyStarLindelof.isStarLindelof_succ
  tfae_have 5 → 6 := fun h ↦ h.isOmegaStarLindelof (by omega)
  tfae_have 6 → 1 := IsOmegaStarLindelof.hasDCCC_of_regularSpace
  tfae_finish

/-- In any normal $T_1$ space $X$, the discrete countable chain condition (DCCC), the weakly
strongly $1$-star-Lindelöf property, the strongly $2$-star-Lindelöf property, the weakly
$1$-star-Lindelöf property, the $2$-star-Lindelöf property, and the $\omega$-star-Lindelöf
property are equivalent. -/
theorem dccc_tfae_of_normalSpace (X : Type u) [TopologicalSpace X] [NormalSpace X] [T1Space X] :
    List.TFAE [HasDCCC X, IsWeaklyStronglyStarLindelof 1 X, IsStronglyStarLindelof 2 X,
      IsWeaklyStarLindelof 1 X, IsStarLindelof 2 X, IsOmegaStarLindelof X] :=
  dccc_tfae_of_normalSpace_r0Space X

/-- In a normal $T_1$ space, `HasDCCC X` is equivalent to `IsWeaklyStronglyStarLindelof k X` for
every $k \ge 1$. -/
theorem hasDCCC_iff_isWeaklyStronglyStarLindelof_of_normalSpace {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [T1Space X] {k : ℕ} (hk : 1 ≤ k) :
    HasDCCC X ↔ IsWeaklyStronglyStarLindelof k X := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le hk with rfl | hlt
    · exact h.isWeaklyStronglyStarLindelof_one_of_normalSpace
    · exact (h.isWeaklyStronglyStarLindelof_one_of_normalSpace.isStronglyStarLindelof_succ.mono
        hlt).isWeaklyStronglyStarLindelof
  · exact (h.isWeaklyStarLindelof.isStarLindelof_succ.isOmegaStarLindelof
      (Nat.succ_pos k)).hasDCCC_of_regularSpace

/-- In a normal $T_1$ space, `HasDCCC X` is equivalent to `IsStronglyStarLindelof k X` for every
$k \ge 2$. -/
theorem hasDCCC_iff_isStronglyStarLindelof_of_normalSpace {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [T1Space X] {k : ℕ} (hk : 2 ≤ k) :
    HasDCCC X ↔ IsStronglyStarLindelof k X := by
  refine ⟨fun h ↦
    h.isWeaklyStronglyStarLindelof_one_of_normalSpace.isStronglyStarLindelof_succ.mono hk,
    fun h ↦ (h.isOmegaStarLindelof (by omega)).hasDCCC_of_regularSpace⟩

/-! ### Perfectly normal spaces: $1$-star-Lindelöf implies CCC -/

/-- In a perfectly normal space, the $1$-star-Lindelöf property implies the countable chain
condition (CCC). -/
theorem IsStarLindelof.hasCCC_of_perfectlyNormalSpace {X : Type u} [TopologicalSpace X]
    [PerfectlyNormalSpace X] (h : IsStarLindelof 1 X) : HasCCC X := by
  rw [hasCCC_iff]
  intro 𝒞 h𝒞
  let G : Set X := ⋃₀ 𝒞
  have hG_open : IsOpen G := isOpen_sUnion fun _ hC ↦ h𝒞.isOpen hC
  obtain ⟨f, hf_zero, hf_Icc⟩ :=
    (perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp inferInstance) Gᶜ
      hG_open.isClosed_compl
  have hf_pos_iff : ∀ x, x ∈ G ↔ 0 < f x := fun x ↦ by
    have hx0 : x ∈ Gᶜ ↔ f x = 0 := by
      simpa only [mem_preimage, mem_singleton_iff] using Set.ext_iff.mp hf_zero x
    have hnn : 0 ≤ f x := (hf_Icc x).1
    constructor
    · intro hxG
      have hne : f x ≠ 0 := fun h0 ↦ hx0.mpr h0 hxG
      exact lt_of_le_of_ne hnn hne.symm
    · intro hpos
      by_contra hxGc
      linarith [hx0.mp hxGc]
  let level : ℕ → Set (Set X) := fun m ↦ {C ∈ 𝒞 | ∃ x ∈ C, (1 : ℝ) / ((m : ℝ) + 1) ≤ f x}
  have h𝒞_eq : 𝒞 = ⋃ m : ℕ, level m := by
    refine Subset.antisymm (fun C hC ↦ ?_) (iUnion_subset fun _ _ hCm ↦ hCm.1)
    obtain ⟨x, hxC⟩ := h𝒞.nonempty hC
    have hfx_pos : 0 < f x := (hf_pos_iff x).mp (mem_sUnion.mpr ⟨C, hC, hxC⟩)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hfx_pos
    exact mem_iUnion.mpr ⟨m, hC, x, hxC, hm.le⟩
  rw [h𝒞_eq]
  refine countable_iUnion fun m ↦ ?_
  let δ : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let W₀ : Set X := {x | f x < δ / 3}
  let B : Set X → Set X := fun C ↦ C ∩ {x | δ / 4 < f x ∧ f x < δ}
  let T : Set X → Set X := fun C ↦ C ∩ {x | δ / 2 < f x}
  let 𝒰 : Set (Set X) := {W₀} ∪ (B '' 𝒞) ∪ (T '' 𝒞)
  have hW₀_open : IsOpen W₀ := isOpen_lt f.continuous continuous_const
  have hB_open : ∀ {C}, C ∈ 𝒞 → IsOpen (B C) := fun {C} hC ↦
    (h𝒞.isOpen hC).inter ((isOpen_lt continuous_const f.continuous).inter
      (isOpen_lt f.continuous continuous_const))
  have hT_open : ∀ {C}, C ∈ 𝒞 → IsOpen (T C) := fun {C} hC ↦
    (h𝒞.isOpen hC).inter (isOpen_lt continuous_const f.continuous)
  have h𝒰 : Topology.IsOpenCover 𝒰 := by
    rw [Topology.isOpenCover_iff]
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro U ((rfl | ⟨C, hC, rfl⟩) | ⟨C, hC, rfl⟩)
      · exact hW₀_open
      · exact hB_open hC
      · exact hT_open hC
    · by_cases hxW : f x < δ / 3
      · exact mem_sUnion.mpr ⟨W₀, Or.inl (Or.inl rfl), hxW⟩
      · have hfx_pos : 0 < f x := by linarith
        obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp ((hf_pos_iff x).mpr hfx_pos)
        by_cases hxT : δ / 2 < f x
        · exact mem_sUnion.mpr ⟨T C, Or.inr ⟨C, hC, rfl⟩, hxC, hxT⟩
        · refine mem_sUnion.mpr ⟨B C, Or.inl (Or.inr ⟨C, hC, rfl⟩), hxC, ?_, ?_⟩ <;> linarith
  obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcov⟩ := h.exists_countable_subfamily h𝒰
  rw [iteratedStar_one] at hcov
  let 𝒱 : Set (Set X) := {V ∈ 𝒰' | V.Nonempty}
  have h𝒱_cnt : 𝒱.Countable := h𝒰'cnt.mono fun _ hV ↦ hV.1
  have : Countable 𝒱 := h𝒱_cnt.to_subtype
  -- For each C ∈ level m, either B C ∈ 𝒱 or T C ∈ 𝒱
  have hhit : ∀ C : level m, ∃ V : 𝒱, V.1 ⊆ C.1 := fun C ↦ by
    obtain ⟨hC𝒞, x₀, hx₀C, hfx₀⟩ := C.2
    have hx₀_star : x₀ ∈ Topology.starOf (⋃₀ 𝒰') 𝒰 := hcov.symm ▸ mem_univ x₀
    obtain ⟨U, hU𝒰, ⟨z, hzU, hz𝒰'⟩, hx₀U⟩ := Topology.mem_starOf.mp hx₀_star
    -- Since f x₀ ≥ δ, the only U ∈ 𝒰 containing x₀ is T C.1
    have hU_eq_TC : U = T C.1 := by
      rcases hU𝒰 with (rfl | ⟨C', hC', rfl⟩) | ⟨C', hC', rfl⟩
      · exfalso
        have : f x₀ < δ / 3 := hx₀U
        linarith
      · exfalso
        have : f x₀ < δ := hx₀U.2.2
        linarith
      · have hCC' : C' = C.1 := by
          by_contra hne
          exact (h𝒞.pairwiseDisjoint hC' hC𝒞 hne).le_bot ⟨hx₀U.1, hx₀C⟩
        rw [hCC']
    rw [hU_eq_TC] at hzU
    obtain ⟨V, hV', hzV⟩ := mem_sUnion.mp hz𝒰'
    have hV𝒰 : V ∈ 𝒰 := h𝒰'sub hV'
    -- Since z ∈ T C.1 (so z ∈ C.1 and f z > δ / 2), V ∈ 𝒰 containing z must be B C.1 or T C.1,
    -- hence V ⊆ C.1!
    have hV_sub : V ⊆ C.1 := by
      rcases hV𝒰 with (rfl | ⟨C', hC', rfl⟩) | ⟨C', hC', rfl⟩
      · exfalso
        have h1 : f z < δ / 3 := hzV
        have h2 : δ / 2 < f z := hzU.2
        linarith
      · have hCC' : C' = C.1 := by
          by_contra hne
          exact (h𝒞.pairwiseDisjoint hC' hC𝒞 hne).le_bot ⟨hzV.1, hzU.1⟩
        rw [hCC']
        exact inter_subset_left
      · have hCC' : C' = C.1 := by
          by_contra hne
          exact (h𝒞.pairwiseDisjoint hC' hC𝒞 hne).le_bot ⟨hzV.1, hzU.1⟩
        rw [hCC']
        exact inter_subset_left
    exact ⟨⟨V, hV', ⟨z, hzV⟩⟩, hV_sub⟩
  choose g hg using hhit
  have hginj : Function.Injective g := by
    intro C₁ C₂ hg_eq
    by_contra hne
    obtain ⟨w, hw⟩ := (g C₁).2.2
    have hw₁ : w ∈ C₁.1 := hg C₁ hw
    have hw₂ : w ∈ C₂.1 := hg C₂ (hg_eq ▸ hw)
    exact (h𝒞.pairwiseDisjoint C₁.2.1 C₂.2.1 (Subtype.coe_ne_coe.mpr hne)).le_bot ⟨hw₁, hw₂⟩
  have : Countable (level m) := hginj.countable
  exact to_countable (level m)

/-- In any perfectly normal space $X$, the countable chain condition (CCC), the weakly Lindelöf
property, and the $1$-star-Lindelöf property are equivalent. -/
theorem ccc_tfae_of_perfectlyNormalSpace (X : Type u) [TopologicalSpace X]
    [PerfectlyNormalSpace X] :
    List.TFAE [HasCCC X, IsWeaklyLindelof X, IsStarLindelof 1 X] := by
  tfae_have 1 → 2 := HasCCC.isWeaklyLindelof
  tfae_have 2 → 3 := IsWeaklyLindelof.isStarLindelof_one
  tfae_have 3 → 1 := IsStarLindelof.hasCCC_of_perfectlyNormalSpace
  tfae_finish

/-! ### Selectively $k$-star-CCC equivalences in regular and normal spaces -/

/-- In a regular space, every selectively $k$-star-ccc space ($k > 0$) satisfies the discrete
countable chain condition (DCCC). -/
theorem IsSelectivelyStarCCC.hasDCCC_of_regularSpace {X : Type u} [TopologicalSpace X]
    [RegularSpace X] {k : ℕ} (hk : 0 < k) (h : IsSelectivelyStarCCC k X) : HasDCCC X :=
  (h.isStarLindelof.isOmegaStarLindelof hk).hasDCCC_of_regularSpace

/-- In any nonempty regular space $X$, `HasDCCC X`, `IsWeaklyStarLindelof 1 X`,
`IsStarLindelof 2 X`, `IsSelectivelyStarCCC 3 X`, `IsOmegaStarLindelof X`, and
`IsSelectivelyOmegaStarCCC X` are equivalent. -/
theorem dccc_selectivelyStarCCC_tfae_of_regularSpace (X : Type u) [TopologicalSpace X]
    [RegularSpace X] [Nonempty X] :
    List.TFAE [HasDCCC X, IsWeaklyStarLindelof 1 X, IsStarLindelof 2 X,
      IsSelectivelyStarCCC 3 X, IsOmegaStarLindelof X, IsSelectivelyOmegaStarCCC X] := by
  tfae_have 1 → 2 := HasDCCC.isWeaklyStarLindelof_one
  tfae_have 2 → 3 := IsWeaklyStarLindelof.isStarLindelof_succ
  tfae_have 3 → 4 := IsStarLindelof.isSelectivelyStarCCC_succ
  tfae_have 4 → 6 := fun h ↦ h.isSelectivelyOmegaStarCCC (by omega)
  tfae_have 6 → 5 := IsSelectivelyOmegaStarCCC.isOmegaStarLindelof
  tfae_have 5 → 6 := IsOmegaStarLindelof.isSelectivelyOmegaStarCCC
  tfae_have 5 → 1 := IsOmegaStarLindelof.hasDCCC_of_regularSpace
  tfae_finish

/-- In any nonempty regular space $X$, `HasDCCC X` is equivalent to `IsSelectivelyStarCCC k X` for
every $k \ge 3$. -/
theorem hasDCCC_iff_isSelectivelyStarCCC_of_regularSpace {X : Type u} [TopologicalSpace X]
    [RegularSpace X] [Nonempty X] {k : ℕ} (hk : 3 ≤ k) :
    HasDCCC X ↔ IsSelectivelyStarCCC k X := by
  refine ⟨fun h ↦
    (h.isWeaklyStarLindelof_one.isStarLindelof_succ.isSelectivelyStarCCC_succ).mono hk,
    fun h ↦ h.hasDCCC_of_regularSpace (by omega)⟩

/-- In any nonempty normal $T_1$ space $X$, `HasDCCC X`, `IsWeaklyStronglyStarLindelof 1 X`,
`IsStronglyStarLindelof 2 X`, `IsWeaklyStarLindelof 1 X`, `IsStarLindelof 2 X`,
`IsSelectivelyStarCCC 3 X`, `IsOmegaStarLindelof X`, and `IsSelectivelyOmegaStarCCC X` are
equivalent. -/
theorem dccc_selectivelyStarCCC_tfae_of_normalSpace (X : Type u) [TopologicalSpace X]
    [NormalSpace X] [T1Space X] [Nonempty X] :
    List.TFAE [HasDCCC X, IsWeaklyStronglyStarLindelof 1 X, IsStronglyStarLindelof 2 X,
      IsWeaklyStarLindelof 1 X, IsStarLindelof 2 X, IsSelectivelyStarCCC 3 X,
      IsOmegaStarLindelof X, IsSelectivelyOmegaStarCCC X] := by
  tfae_have 1 → 2 := HasDCCC.isWeaklyStronglyStarLindelof_one_of_normalSpace
  tfae_have 2 → 3 := IsWeaklyStronglyStarLindelof.isStronglyStarLindelof_succ
  tfae_have 3 → 5 := IsStronglyStarLindelof.isStarLindelof
  tfae_have 2 → 4 := IsWeaklyStronglyStarLindelof.isWeaklyStarLindelof
  tfae_have 4 → 5 := IsWeaklyStarLindelof.isStarLindelof_succ
  tfae_have 5 → 6 := IsStarLindelof.isSelectivelyStarCCC_succ
  tfae_have 6 → 8 := fun h ↦ h.isSelectivelyOmegaStarCCC (by omega)
  tfae_have 8 → 7 := IsSelectivelyOmegaStarCCC.isOmegaStarLindelof
  tfae_have 7 → 8 := IsOmegaStarLindelof.isSelectivelyOmegaStarCCC
  tfae_have 7 → 1 := fun h ↦ h.hasDCCC_of_regularSpace
  tfae_finish

/-- In any nonempty normal $T_1$ space $X$, `HasDCCC X` is equivalent to `IsSelectivelyStarCCC k X`
for every $k \ge 3$. -/
theorem hasDCCC_iff_isSelectivelyStarCCC_of_normalSpace {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [T1Space X] [Nonempty X] {k : ℕ} (hk : 3 ≤ k) :
    HasDCCC X ↔ IsSelectivelyStarCCC k X :=
  hasDCCC_iff_isSelectivelyStarCCC_of_regularSpace hk

/-- In any nonempty normal $R_0$ space $X$, the weakly strongly $1$-star-Lindelöf property is
equivalent to the selectively $3$-star-ccc property. -/
theorem isWeaklyStronglyStarLindelof_one_iff_isSelectivelyStarCCC_three_of_r0Space
    {X : Type u} [TopologicalSpace X] [NormalSpace X] [R0Space X] [Nonempty X] :
    IsWeaklyStronglyStarLindelof 1 X ↔ IsSelectivelyStarCCC 3 X := by
  have : RegularSpace X := regularSpace_of_normalSpace_r0Space X
  exact ⟨fun h ↦
      h.isStronglyStarLindelof_succ.isStarLindelof.isSelectivelyStarCCC_succ,
    fun h ↦ (h.hasDCCC_of_regularSpace (by omega)).isWeaklyStronglyStarLindelof_one_of_r0Space⟩

/-- In any nonempty normal $T_1$ space $X$, the weakly strongly $1$-star-Lindelöf property is
equivalent to the selectively $3$-star-ccc property. -/
theorem isWeaklyStronglyStarLindelof_one_iff_isSelectivelyStarCCC_three_of_normalSpace
    {X : Type u} [TopologicalSpace X] [NormalSpace X] [T1Space X] [Nonempty X] :
    IsWeaklyStronglyStarLindelof 1 X ↔ IsSelectivelyStarCCC 3 X :=
  isWeaklyStronglyStarLindelof_one_iff_isSelectivelyStarCCC_three_of_r0Space

/-- Equivalence of the two open existence questions in normal $T_1$ spaces: there exists a nonempty
normal $T_1$ weakly strongly $1$-star-Lindelöf space that is not selectively $2$-star-ccc if and
only if there exists a nonempty normal $T_1$ selectively $3$-star-ccc space that is not selectively
$2$-star-ccc. -/
theorem exists_normal_isWeaklyStronglyStarLindelof_one_not_two_starCCC_iff :
    (∃ (X : Type u) (_ : TopologicalSpace X),
      NormalSpace X ∧ T1Space X ∧ Nonempty X ∧
        IsWeaklyStronglyStarLindelof 1 X ∧ ¬ IsSelectivelyStarCCC 2 X) ↔
    (∃ (X : Type u) (_ : TopologicalSpace X),
      NormalSpace X ∧ T1Space X ∧ Nonempty X ∧
        IsSelectivelyStarCCC 3 X ∧ ¬ IsSelectivelyStarCCC 2 X) := by
  constructor
  · rintro ⟨X, tX, hnorm, ht1, hne, hwssl, hnot2⟩
    exact ⟨X, tX, hnorm, ht1, hne,
      isWeaklyStronglyStarLindelof_one_iff_isSelectivelyStarCCC_three_of_normalSpace.mp hwssl,
      hnot2⟩
  · rintro ⟨X, tX, hnorm, ht1, hne, h3, hnot2⟩
    exact ⟨X, tX, hnorm, ht1, hne,
      isWeaklyStronglyStarLindelof_one_iff_isSelectivelyStarCCC_three_of_normalSpace.mpr h3,
      hnot2⟩

/-- Reduction noted in the Remark after Question 2.9 (`main.tex:209-212`): any nonempty normal $T_1$
space witnessing a positive answer to Question 2.8 or Question 2.9 (weakly $1$-SSL, equivalently
selectively $3$-star-ccc, yet not selectively $2$-star-ccc) is necessarily a normal $T_1$ strongly
$2$-star-Lindelöf space that is not $1$-star-Lindelöf. -/
theorem exists_normal_two_ssl_not_one_sl_of_question
    (h : ∃ (X : Type u) (_ : TopologicalSpace X),
      NormalSpace X ∧ T1Space X ∧ Nonempty X ∧
        IsSelectivelyStarCCC 3 X ∧ ¬ IsSelectivelyStarCCC 2 X) :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      NormalSpace X ∧ T1Space X ∧ Nonempty X ∧
        IsStronglyStarLindelof 2 X ∧ ¬ IsStarLindelof 1 X := by
  obtain ⟨X, tX, hnorm, ht1, hne, h3, hnot2⟩ := h
  have hwssl : IsWeaklyStronglyStarLindelof 1 X :=
    isWeaklyStronglyStarLindelof_one_iff_isSelectivelyStarCCC_three_of_normalSpace.mpr h3
  exact ⟨X, tX, hnorm, ht1, hne, hwssl.isStronglyStarLindelof_succ,
    fun hsl ↦ hnot2 hsl.isSelectivelyStarCCC_two⟩

/-! ### Selectively $1$-star-CCC spaces imply DCCC and weakly $1$-SSL under $R_0$ -/

/-- Every $R_0$ selectively $1$-star-ccc space satisfies the discrete countable chain condition
(DCCC). -/
theorem IsSelectivelyStarCCC.hasDCCC_of_r0Space {X : Type u} [TopologicalSpace X] [R0Space X]
    (h : IsSelectivelyStarCCC 1 X) : HasDCCC X := by
  rw [hasDCCC_iff]
  intro 𝒟 h𝒟
  by_contra hncnt
  choose p hp using fun d : 𝒟 ↦ h𝒟.nonempty d.2
  have hcl_sub : ∀ d : 𝒟, closure ({p d} : Set X) ⊆ d.1 := fun d ↦
    closure_singleton_subset_of_isOpen (h𝒟.isOpen d.2) (hp d)
  have hlf : LocallyFinite (fun d : 𝒟 ↦ closure ({p d} : Set X)) :=
    h𝒟.locallyFinite.subset hcl_sub
  let F : Set X := ⋃ d : 𝒟, closure ({p d} : Set X)
  have hF_closed : IsClosed F := hlf.isClosed_iUnion fun _ ↦ isClosed_closure
  let 𝒰 : Set (Set X) := 𝒟 ∪ {Fᶜ}
  have h𝒰 : Topology.IsOpenCover 𝒰 := by
    rw [Topology.isOpenCover_iff]
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro U (hU | rfl)
      · exact h𝒟.isOpen hU
      · exact hF_closed.isOpen_compl
    · by_cases hx : x ∈ F
      · obtain ⟨d, hxd⟩ := mem_iUnion.mp hx
        exact mem_sUnion.mpr ⟨d.1, Or.inl d.2, hcl_sub d hxd⟩
      · exact mem_sUnion.mpr ⟨Fᶜ, Or.inr rfl, hx⟩
  obtain ⟨𝒜, h𝒜, h𝒟𝒜⟩ :=
    exists_isMaximalPairwiseDisjointOpenFamily_superset h𝒟.isPairwiseDisjointOpenFamily
  obtain ⟨A, hA, hcov⟩ := h.exists_selection_iteratedStar_eq_univ h𝒰 (fun _ ↦ h𝒜)
  rw [iteratedStar_one] at hcov
  have hdiff_ne : (𝒟 \ Set.range A).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact hncnt ((countable_range A).mono hemp)
  obtain ⟨D₀, hD₀𝒟, hD₀_not⟩ := hdiff_ne
  let d₀ : 𝒟 := ⟨D₀, hD₀𝒟⟩
  have hp_star : p d₀ ∈ Topology.starOf (⋃ n, A n) 𝒰 := hcov.symm ▸ mem_univ (p d₀)
  obtain ⟨U, hU𝒰, ⟨z, hzU, hzA⟩, hpU⟩ := Topology.mem_starOf.mp hp_star
  obtain ⟨n, hzAn⟩ := mem_iUnion.mp hzA
  rcases hU𝒰 with hU𝒟 | rfl
  · have hUD₀ : U = D₀ := by
      by_contra hne
      exact (h𝒟.isPairwiseDisjointOpenFamily.pairwiseDisjoint hU𝒟 hD₀𝒟 hne).le_bot ⟨hpU, hp d₀⟩
    subst hUD₀
    have hAnU : A n = U := by
      by_contra hne
      exact (h𝒜.isPairwiseDisjointOpenFamily.pairwiseDisjoint (hA n) (h𝒟𝒜 hD₀𝒟) hne).le_bot
        ⟨hzAn, hzU⟩
    exact hD₀_not ⟨n, hAnU⟩
  · exact hpU (mem_iUnion.mpr ⟨d₀, subset_closure rfl⟩)

/-- Every $T_1$ selectively $1$-star-ccc space satisfies the discrete countable chain condition
(DCCC). -/
theorem IsSelectivelyStarCCC.hasDCCC_of_t1Space {X : Type u} [TopologicalSpace X] [T1Space X]
    (h : IsSelectivelyStarCCC 1 X) : HasDCCC X :=
  h.hasDCCC_of_r0Space

/-- Every $R_0$ selectively $1$-star-ccc space is weakly strongly $1$-star-Lindelöf. -/
theorem IsSelectivelyStarCCC.isWeaklyStronglyStarLindelof_one_of_r0Space {X : Type u}
    [TopologicalSpace X] [R0Space X] (h : IsSelectivelyStarCCC 1 X) :
    IsWeaklyStronglyStarLindelof 1 X := by
  rw [isWeaklyStronglyStarLindelof_iff]
  intro 𝒰 h𝒰
  by_contra hnot
  push Not at hnot
  have hnot' : ∀ B : Set X, B.Countable → closure (Topology.starOf B 𝒰) ≠ Set.univ := fun B hBcnt ↦
    by simpa only [iteratedStar_one] using hnot B hBcnt
  obtain ⟨b, G, hG_open, hK_sub_G, hG_disj, hK_lf⟩ := exists_transfinite_star_separation h𝒰 hnot'
  let K : AlephOneIdx.{u} → Set X := fun α ↦ closure ({b α} : Set X)
  have hb_in_K : ∀ α, b α ∈ K α := fun α ↦ subset_closure rfl
  have hb_in_G : ∀ α, b α ∈ G α := fun α ↦ hK_sub_G α (hb_in_K α)
  have hG_inj : Function.Injective G := fun α₁ α₂ heq ↦ by
    by_contra hne
    exact (hG_disj hne).le_bot ⟨hb_in_G α₁, heq.symm ▸ hb_in_G α₁⟩
  let F : Set X := ⋃ α : AlephOneIdx.{u}, K α
  have hF_closed : IsClosed F := hK_lf.isClosed_iUnion fun _ ↦ isClosed_closure
  let 𝒢 : Set (Set X) := Set.range G
  have h𝒢_pd : IsPairwiseDisjointOpenFamily 𝒢 := by
    rw [isPairwiseDisjointOpenFamily_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨α, rfl⟩
      exact ⟨hG_open α, ⟨b α, hb_in_G α⟩⟩
    · rintro _ ⟨α₁, rfl⟩ _ ⟨α₂, rfl⟩ hne
      exact hG_disj fun hα ↦ hne (congrArg G hα)
  let 𝒱 : Set (Set X) := 𝒢 ∪ {Fᶜ}
  have h𝒱 : Topology.IsOpenCover 𝒱 := by
    rw [Topology.isOpenCover_iff]
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro V (⟨α, rfl⟩ | rfl)
      · exact hG_open α
      · exact hF_closed.isOpen_compl
    · by_cases hx : x ∈ F
      · obtain ⟨α, hxK⟩ := mem_iUnion.mp hx
        exact mem_sUnion.mpr ⟨G α, Or.inl ⟨α, rfl⟩, hK_sub_G α hxK⟩
      · exact mem_sUnion.mpr ⟨Fᶜ, Or.inr rfl, hx⟩
  obtain ⟨𝒜, h𝒜, h𝒢𝒜⟩ := exists_isMaximalPairwiseDisjointOpenFamily_superset h𝒢_pd
  obtain ⟨A, hA, hcov⟩ := h.exists_selection_iteratedStar_eq_univ h𝒱 (fun _ ↦ h𝒜)
  rw [iteratedStar_one] at hcov
  have h𝒢_uncnt : ¬ 𝒢.Countable := fun hcnt ↦ by
    have : Countable 𝒢 := hcnt.to_subtype
    exact not_countable_alephOneIdx (Set.rangeFactorization_injective.mpr hG_inj).countable
  have hdiff_ne : (𝒢 \ Set.range A).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact h𝒢_uncnt ((countable_range A).mono hemp)
  obtain ⟨G₀, ⟨α₀, rfl⟩, hG₀_not⟩ := hdiff_ne
  have hb_star : b α₀ ∈ Topology.starOf (⋃ n, A n) 𝒱 := hcov.symm ▸ mem_univ (b α₀)
  obtain ⟨V, hV𝒱, ⟨z, hzV, hzA⟩, hbV⟩ := Topology.mem_starOf.mp hb_star
  obtain ⟨n, hzAn⟩ := mem_iUnion.mp hzA
  rcases hV𝒱 with ⟨α₁, rfl⟩ | rfl
  · have hα : α₁ = α₀ := not_ne_iff.mp fun hne ↦ (hG_disj hne).le_bot ⟨hbV, hb_in_G α₀⟩
    subst hα
    have hAnG : A n = G α₁ := not_ne_iff.mp fun hne ↦
      (h𝒜.isPairwiseDisjointOpenFamily.pairwiseDisjoint (hA n) (h𝒢𝒜 ⟨α₁, rfl⟩) hne).le_bot
        ⟨hzAn, hzV⟩
    exact hG₀_not ⟨n, hAnG⟩
  · exact hbV (mem_iUnion.mpr ⟨α₀, hb_in_K α₀⟩)

/-- Every $T_1$ selectively $1$-star-ccc space is weakly strongly $1$-star-Lindelöf. -/
theorem IsSelectivelyStarCCC.isWeaklyStronglyStarLindelof_one_of_t1Space {X : Type u}
    [TopologicalSpace X] [T1Space X] (h : IsSelectivelyStarCCC 1 X) :
    IsWeaklyStronglyStarLindelof 1 X :=
  h.isWeaklyStronglyStarLindelof_one_of_r0Space

/-! ### Sharpness witness for the $R_0$ hypothesis on selectively $1$-star-ccc $\Rightarrow$ DCCC -/

section NonR0Sharpness

private abbrev NonR0Carrier : Type := ((ℕ → Bool) × Bool) ⊕ Unit

@[instance_reducible]
private def nonR0Top : TopologicalSpace NonR0Carrier where
  IsOpen U := ∀ s : ℕ → Bool,
    Sum.inl (s, true) ∈ U → Sum.inl (s, false) ∈ U ∧ Sum.inr () ∈ U
  isOpen_univ _ _ := ⟨trivial, trivial⟩
  isOpen_inter U V hU hV s hs :=
    ⟨⟨(hU s hs.1).1, (hV s hs.2).1⟩, ⟨(hU s hs.1).2, (hV s hs.2).2⟩⟩
  isOpen_sUnion S hS s hs := by
    obtain ⟨U, hUS, hsU⟩ := mem_sUnion.mp hs
    exact ⟨mem_sUnion.mpr ⟨U, hUS, (hS U hUS s hsU).1⟩,
      mem_sUnion.mpr ⟨U, hUS, (hS U hUS s hsU).2⟩⟩

private lemma not_countable_cantor : ¬ Countable (ℕ → Bool) := by
  intro _
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  let g : ℕ → Bool := fun n ↦ !(f n n)
  obtain ⟨n, hn⟩ := hf g
  have hgn := congrFun hn n
  change f n n = !(f n n) at hgn
  cases hval : f n n <;> simp [hval] at hgn

/-- Separation-sharpness witness: there exists a nonempty ($T_0$, non-$R_0$) topological space that
is selectively $1$-star-ccc yet fails the discrete countable chain condition (DCCC). -/
theorem exists_isSelectivelyStarCCC_one_not_hasDCCC :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Nonempty X ∧ IsSelectivelyStarCCC 1 X ∧ ¬ HasDCCC X := by
  let _ : TopologicalSpace NonR0Carrier := nonR0Top
  refine ⟨NonR0Carrier, nonR0Top, ⟨Sum.inr ()⟩, ?_, ?_⟩
  · rw [isSelectivelyStarCCC_iff]
    intro 𝒰 h𝒰 𝒜 h𝒜
    have hpt_open : IsOpen ({Sum.inr ()} : Set NonR0Carrier) := by
      intro s hs
      cases mem_singleton_iff.mp hs
    have hpick : ∀ n, ∃ A ∈ 𝒜 n, Sum.inr () ∈ A := fun n ↦ by
      obtain ⟨y, hy_s, hy𝒜⟩ := dense_iff_inter_open.mp (h𝒜 n).dense_sUnion
        {Sum.inr ()} hpt_open (singleton_nonempty _)
      rw [mem_singleton_iff.mp hy_s] at hy𝒜
      obtain ⟨A, hA, hrA⟩ := mem_sUnion.mp hy𝒜
      exact ⟨A, hA, hrA⟩
    choose A hA_mem hrA using hpick
    refine ⟨A, hA_mem, ?_⟩
    rw [iteratedStar_one]
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    have hr_iU : Sum.inr () ∈ ⋃ n, A n := mem_iUnion.mpr ⟨0, hrA 0⟩
    rcases x with ⟨s, b⟩ | ⟨⟩
    · obtain ⟨Us, hUs, hstUs⟩ := h𝒰.exists_mem (Sum.inl (s, true))
      have hUs_open := h𝒰.isOpen hUs s hstUs
      refine Topology.mem_starOf.mpr ⟨Us, hUs, ⟨Sum.inr (), hUs_open.2, hr_iU⟩, ?_⟩
      cases b
      · exact hUs_open.1
      · exact hstUs
    · obtain ⟨Ur, hUr, hrUr⟩ := h𝒰.exists_mem (Sum.inr ())
      exact Topology.mem_starOf.mpr ⟨Ur, hUr, ⟨Sum.inr (), hrUr, hr_iU⟩, hrUr⟩
  · intro hDCCC
    let leaf : (ℕ → Bool) → Set NonR0Carrier := fun s ↦ {Sum.inl (s, false)}
    have hleaf_open : ∀ s, IsOpen (leaf s) := by
      intro s t ht
      cases mem_singleton_iff.mp ht
    have hleaf_inj : Function.Injective leaf := by
      intro s₁ s₂ heq
      have hmem : Sum.inl (s₁, false) ∈ leaf s₂ := heq ▸ rfl
      injection mem_singleton_iff.mp hmem with hp
      exact congrArg Prod.fst hp
    have hdisc : IsDiscreteOpenFamily (Set.range leaf) := by
      rw [isDiscreteOpenFamily_iff]
      refine ⟨?_, fun x ↦ ?_⟩
      · rintro _ ⟨s, rfl⟩
        exact ⟨hleaf_open s, singleton_nonempty _⟩
      · rcases x with ⟨s, b⟩ | ⟨⟩
        · let W : Set NonR0Carrier :=
            {Sum.inl (s, true), Sum.inl (s, false), Sum.inr ()}
          have hW_open : IsOpen W := by
            intro t ht
            rcases ht with h1 | h2 | h3
            · injection h1 with hp
              have hts : t = s := congrArg Prod.fst hp
              subst hts
              exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
            · cases h2
            · cases h3
          have hxW : Sum.inl (s, b) ∈ W := by
            cases b
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
          refine ⟨W, hW_open.mem_nhds hxW, ?_⟩
          rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ ⟨y₁, hy₁, hy₁W⟩ ⟨y₂, hy₂, hy₂W⟩
          rw [mem_singleton_iff.mp hy₁] at hy₁W
          rw [mem_singleton_iff.mp hy₂] at hy₂W
          have hs₁ : s₁ = s := by
            rcases hy₁W with h1 | h2 | h3
            · cases h1
            · injection h2 with hp
              exact congrArg Prod.fst hp
            · cases h3
          have hs₂ : s₂ = s := by
            rcases hy₂W with h1 | h2 | h3
            · cases h1
            · injection h2 with hp
              exact congrArg Prod.fst hp
            · cases h3
          rw [hs₁, hs₂]
        · refine ⟨{Sum.inr ()}, ?_, ?_⟩
          · have hr_open : IsOpen ({Sum.inr ()} : Set NonR0Carrier) := by
              intro s hs
              cases mem_singleton_iff.mp hs
            exact hr_open.mem_nhds rfl
          · rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ ⟨y₁, hy₁, hy₁W⟩ -
            rw [mem_singleton_iff.mp hy₁] at hy₁W
            cases mem_singleton_iff.mp hy₁W
    have hcnt : (Set.range leaf).Countable := hDCCC.countable hdisc
    have : Countable (Set.range leaf) := hcnt.to_subtype
    exact not_countable_cantor (Set.rangeFactorization_injective.mpr hleaf_inj).countable

end NonR0Sharpness

/-! ### Joint-hypothesis non-vacuity and separation-sharpness witnesses -/

section JointWitnesses

/-- Concrete joint-hypothesis witness on $\mathbb{R}$: the Euclidean line is a nontrivial perfectly
normal (hence normal, regular, and $T_1$) space satisfying `IsSelectivelyStarCCC 1`, `HasCCC`,
`HasDCCC`, `IsWeaklyStronglyStarLindelof 1`, and `IsSelectivelyStarCCC 3`. -/
theorem perfectlyNormal_joint_witness_real :
    PerfectlyNormalSpace ℝ ∧ NormalSpace ℝ ∧ RegularSpace ℝ ∧ T1Space ℝ ∧ Nontrivial ℝ ∧
      IsSelectivelyStarCCC 1 ℝ ∧ HasCCC ℝ ∧ HasDCCC ℝ ∧
      IsWeaklyStronglyStarLindelof 1 ℝ ∧ IsSelectivelyStarCCC 3 ℝ :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
   isSelectivelyStarCCC_one_real, hasCCC_real, hasCCC_real.hasDCCC,
   hasCCC_real.hasDCCC.isWeaklyStronglyStarLindelof_one_of_normalSpace,
   isSelectivelyStarCCC_one_real.mono (by omega)⟩

/-- Separation-only non-implication witness: the uncountable discrete space
`WithTopology (ℕ → Bool) ⊥` is a nontrivial perfectly normal (hence normal, regular, and $T_1$)
space that fails `HasDCCC`, `IsOmegaStarLindelof`, and `IsSelectivelyStarCCC 3`. -/
theorem perfectlyNormal_not_hasDCCC_discrete_cantor :
    PerfectlyNormalSpace (WithTopology (ℕ → Bool) ⊥) ∧
      NormalSpace (WithTopology (ℕ → Bool) ⊥) ∧
      RegularSpace (WithTopology (ℕ → Bool) ⊥) ∧
      T1Space (WithTopology (ℕ → Bool) ⊥) ∧
      Nontrivial (WithTopology (ℕ → Bool) ⊥) ∧
      ¬ HasDCCC (WithTopology (ℕ → Bool) ⊥) ∧
      ¬ IsOmegaStarLindelof (WithTopology (ℕ → Bool) ⊥) ∧
      ¬ IsSelectivelyStarCCC 3 (WithTopology (ℕ → Bool) ⊥) := by
  have : DiscreteTopology (WithTopology (ℕ → Bool) ⊥) :=
    discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ trivial
  have hpn : PerfectlyNormalSpace (WithTopology (ℕ → Bool) ⊥) := by
    classical
    refine perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mpr fun s _ ↦ ?_
    refine ⟨⟨fun x ↦ if x ∈ s then (0 : ℝ) else 1, continuous_of_discreteTopology⟩, ?_, fun x ↦ ?_⟩
    · ext x
      by_cases hx : x ∈ s <;> simp [hx]
    · by_cases hx : x ∈ s <;> simp [hx]
  have hnt : Nontrivial (WithTopology (ℕ → Bool) ⊥) :=
    ⟨⟨WithTopology.toTopology ⊥ (fun _ ↦ false), WithTopology.toTopology ⊥ (fun _ ↦ true),
      fun h ↦ Bool.false_ne_true (congrFun (congrArg WithTopology.ofTopology h) 0)⟩⟩
  exact ⟨hpn, hpn.toNormalSpace, inferInstance, inferInstance, hnt,
    not_hasDCCC_discrete_nat_fun_bool, not_isOmegaStarLindelof_discrete_nat_fun_bool,
    fun h3 ↦ not_isSelectivelyOmegaStarCCC_discrete_nat_fun_bool
      (h3.isSelectivelyOmegaStarCCC (by omega))⟩

/-- Concrete discrete open family on $\mathbb{R}$: the countably infinite family of open intervals
$(2n, 2n + 1)$ for $n \in \mathbb{N}$ is a discrete open family in the Euclidean line, since every
point $x \in \mathbb{R}$ has the neighborhood $(x - 1/2, x + 1/2)$ meeting at most one interval
$(2n, 2n + 1)$. -/
theorem isDiscreteOpenFamily_range_even_Ioo_real :
    IsDiscreteOpenFamily (Set.range fun n : ℕ ↦ Set.Ioo (2 * (n : ℝ)) (2 * (n : ℝ) + 1)) := by
  rw [isDiscreteOpenFamily_iff]
  refine ⟨?_, fun x ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨isOpen_Ioo, ⟨2 * (n : ℝ) + 1 / 2, by linarith, by linarith⟩⟩
  · refine ⟨Set.Ioo (x - 1 / 2) (x + 1 / 2),
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩, ?_⟩
    rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩ ⟨y₁, ⟨hy₁l, hy₁r⟩, ⟨hx₁l, hx₁r⟩⟩
      ⟨y₂, ⟨hy₂l, hy₂r⟩, ⟨hx₂l, hx₂r⟩⟩
    have h12 : (n₁ : ℝ) < ((n₂ + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h21 : (n₂ : ℝ) < ((n₁ + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hn12 : n₁ < n₂ + 1 := Nat.cast_lt.mp h12
    have hn21 : n₂ < n₁ + 1 := Nat.cast_lt.mp h21
    have hn : n₁ = n₂ := by omega
    rw [hn]

/-- Concrete maximal pairwise disjoint open family on $\mathbb{R}$: the open half-lines
$(-\infty, 0)$ and $(0, +\infty)$ are nonempty, open, disjoint, and have dense union
$\mathbb{R} \setminus \{0\}$ in $\mathbb{R}$. -/
theorem isMaximalPairwiseDisjointOpenFamily_Iio_Ioi_real :
    IsMaximalPairwiseDisjointOpenFamily {Set.Iio (0 : ℝ), Set.Ioi (0 : ℝ)} := by
  rw [isMaximalPairwiseDisjointOpenFamily_iff_dense]
  refine ⟨⟨?_, ?_⟩, dense_iff_inter_open.mpr fun U hUo ⟨x, hxU⟩ ↦ ?_⟩
  · rintro A (rfl | hA)
    · exact ⟨isOpen_Iio, ⟨-1, by change (-1 : ℝ) < 0; linarith⟩⟩
    · rw [mem_singleton_iff.mp hA]
      exact ⟨isOpen_Ioi, ⟨1, zero_lt_one⟩⟩
  · rintro A₁ (rfl | h₁) A₂ (rfl | h₂) hne
    · exact (hne rfl).elim
    · rw [mem_singleton_iff.mp h₂]
      exact disjoint_left.mpr fun y (hy₁ : y < 0) (hy₂ : 0 < y) ↦ by linarith
    · rw [mem_singleton_iff.mp h₁]
      exact disjoint_left.mpr fun y (hy₁ : 0 < y) (hy₂ : y < 0) ↦ by linarith
    · exact (hne ((mem_singleton_iff.mp h₁).trans (mem_singleton_iff.mp h₂).symm)).elim
  · rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · exact ⟨x, hxU, mem_sUnion.mpr ⟨Set.Iio 0, mem_insert _ _, hneg⟩⟩
    · obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hUo.mem_nhds hxU)
      exact ⟨u / 2, hsub ⟨by linarith, by linarith⟩,
        mem_sUnion.mpr ⟨Set.Ioi 0, mem_insert_of_mem _ (mem_singleton _),
          by change (0 : ℝ) < u / 2; linarith⟩⟩
    · exact ⟨x, hxU, mem_sUnion.mpr ⟨Set.Ioi 0, mem_insert_of_mem _ (mem_singleton _), hpos⟩⟩

end JointWitnesses

end Papers.arxiv_2409_15726
