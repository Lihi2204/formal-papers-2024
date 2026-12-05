module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Lower spaces of
   multiplicative lattices", arXiv:2407.04665v1, https://arxiv.org/abs/2407.04665v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04665.Defs
public import Mathlib.Topology.Spectral.Basic

import PaperLib.Topology.Order.LowerSpectral
import Papers.arxiv_2407_04665.Compactness

/-!
# Separation Axioms, Sobriety, and Spectrality of Lower Spaces

This module formalizes the separation, sobriety, and spectrality results of Section 2
(`\label{t0a}`, `\label{irrc}`, `\label{spiir}`, `\label{ZariskiT1}`, `\label{sob}`,
`\label{qss}`, `\label{tsqs}`, `\label{cso}`) of Amartya Goswami, *Lower spaces of
multiplicative lattices* (`arXiv:2407.04665v1`), including repaired statements and counterexamples
where the source text omits hypotheses or swaps directions:

- **Proposition `\label{t0a}` (`MulLattice.LowerSpace.t0Space`)**: every lower space
  `LowerSpace L S` is `T0Space`.
- **Lemma `\label{irrc}` (`MulLattice.LowerSpace.closure_singleton_eq_hull`,
  `MulLattice.LowerSpace.isIrreducible_hull_of_mem`)**: `closure {x} = hull S x.1` for every
  `x : LowerSpace L S`, and `hull S x` is irreducible whenever `x ∈ S`.
- **Corollary `\label{spiir}` (`MulLattice.LowerSpace.isIrreducible_hull_properSet`)**: every
  nonempty subbasic closed set `hull (properSet L) x` is irreducible.
- **Theorem `\label{ZariskiT1}` (`MulLattice.LowerSpace.t1Space_iff_antichain`,
  `MulLattice.LowerSpace.t1Space_iff_eq_maximalSet`)**: `LowerSpace L S` is `T1Space` if and
  only if `S` is an antichain (`∀ x ∈ S, ∀ y ∈ S, x ≤ y → x = y`); under `IsMaxBounded L` and
  `maximalSet L ⊆ S ⊆ properSet L`, `LowerSpace L S` is `T1Space` if and only if
  `S = maximalSet L`. Counterexamples on `Set (Fin 2)` show both directions of the printed
  biconditional `T1Space ↔ maximalSet L ⊆ S` fail.
- **Theorem `\label{sob}` (`MulLattice.LowerSpace.quasiSober_iff_sInf_mem`)**: `LowerSpace L S`
  is sober (`QuasiSober`) if and only if `sInf (S ∩ Ici x) ∈ S` whenever `hull S x` is
  irreducible. We also show the literal printed intersection condition holds for every `L` and
  `S`, and refute its sufficiency on `(WithTop ℕ)ᵒᵈ`.
- **Corollary `\label{qss}` (`MulLattice.LowerSpace.quasiSober_properSet`,
  `MulLattice.LowerSpace.quasiSober_primeSet`,
  `MulLattice.LowerSpace.quasiSober_stronglyIrredSet`)**: `properSet L`, `primeSet L`, and
  `stronglyIrredSet L` yield sober lower spaces.
- **Lemma `\label{cso}` (`MulLattice.spectralSpace_of_isOpen_of_compactSpace`)** and **Theorem
  `\label{tsqs}` (`MulLattice.LowerSpace.spectralSpace_properSet`)**: every compact open
  subspace of a spectral space is spectral, and `LowerSpace L (properSet L)` is spectral whenever
  `L` is compactly generated with `⊤` compact.

## Main declarations

- `MulLattice.LowerSpace.t0Space`
- `MulLattice.LowerSpace.closure_singleton_eq_hull`,
  `MulLattice.LowerSpace.isIrreducible_hull_of_mem`,
  `MulLattice.LowerSpace.isIrreducible_hull_properSet`
- `MulLattice.LowerSpace.t1Space_iff_antichain`,
  `MulLattice.LowerSpace.t1Space_iff_eq_maximalSet`,
  `MulLattice.LowerSpace.not_zariskiT1_backward`,
  `MulLattice.LowerSpace.not_zariskiT1_forward`
- `MulLattice.LowerSpace.quasiSober_iff_sInf_mem`,
  `MulLattice.LowerSpace.inter_hull_subset_hull_of_nonempty`,
  `MulLattice.LowerSpace.not_sob_literal`
- `MulLattice.LowerSpace.quasiSober_properSet`,
  `MulLattice.LowerSpace.quasiSober_primeSet`,
  `MulLattice.LowerSpace.quasiSober_stronglyIrredSet`
- `MulLattice.spectralSpace_of_isOpen_of_compactSpace`,
  `MulLattice.LowerSpace.spectralSpace_properSet`

## Source correspondence

- `arXiv:2407.04665v1`, Section 2:
  - Proposition `\label{t0a}`: `t0Space`
  - Lemma `\label{irrc}`: `closure_singleton_eq_hull`, `isIrreducible_hull_of_mem`
  - Corollary `\label{spiir}`: `isIrreducible_hull_properSet`
  - Theorem `\label{ZariskiT1}`: `t1Space_iff_antichain`, `t1Space_iff_eq_maximalSet`,
    `not_zariskiT1_backward`, `not_zariskiT1_forward`
  - Theorem `\label{sob}`: `quasiSober_iff_sInf_mem`, `inter_hull_subset_hull_of_nonempty`,
    `not_sob_literal`
  - Corollary `\label{qss}`: `quasiSober_properSet`, `quasiSober_primeSet`,
    `quasiSober_stronglyIrredSet`
  - Lemma `\label{cso}`: `MulLattice.spectralSpace_of_isOpen_of_compactSpace`
  - Theorem `\label{tsqs}`: `spectralSpace_properSet`
-/

@[expose] public section

namespace Papers.arxiv_2407_04665

open Set Topology TopologicalSpace

namespace MulLattice

section SpectralOpenLemma

/-- Lemma `\label{cso}`: a compact open subspace of a spectral space is spectral (automatic
sobriety of an open subspace follows from `Topology.IsOpenEmbedding.spectralSpace`). -/
theorem spectralSpace_of_isOpen_of_compactSpace {X : Type*} [TopologicalSpace X] [SpectralSpace X]
    {U : Set X} (hUop : IsOpen U) (hUcomp : CompactSpace U) : SpectralSpace U :=
  hUop.isOpenEmbedding_subtypeVal.spectralSpace

end SpectralOpenLemma

namespace LowerSpace

section SeparationAndIrreducibility

variable {L : Type*} [CompleteLattice L]

/-- Lemma `\label{irrc}` (closure identity): for every `x : LowerSpace L S`,
`closure {x} = hull S (WithLower.ofLower x.1)`. -/
theorem closure_singleton_eq_hull {S : Set L} (x : LowerSpace L S) :
    closure ({x} : Set (LowerSpace L S)) = hull S (WithLower.ofLower x.1) := by
  have hind : IsInducing (Subtype.val : LowerSpace L S → WithLower L) := IsInducing.subtypeVal
  rw [hind.closure_eq_preimage_closure_image, image_singleton, IsLower.closure_singleton, hull_def]
  rfl

/-- Proposition `\label{t0a}`: every lower space `LowerSpace L S` is `T0Space`. -/
theorem t0Space (S : Set L) : T0Space (LowerSpace L S) := by
  rw [t0Space_iff_inseparable]
  intro x y hxy
  have hy_cl : y ∈ closure ({x} : Set (LowerSpace L S)) :=
    specializes_iff_mem_closure.mp hxy.specializes
  have hx_cl : x ∈ closure ({y} : Set (LowerSpace L S)) :=
    specializes_iff_mem_closure.mp hxy.symm.specializes
  rw [closure_singleton_eq_hull] at hy_cl hx_cl
  have hxy_le : WithLower.ofLower x.1 ≤ WithLower.ofLower y.1 := hy_cl
  have hyx_le : WithLower.ofLower y.1 ≤ WithLower.ofLower x.1 := hx_cl
  exact Subtype.ext (WithLower.ofLower.injective (le_antisymm hxy_le hyx_le))

/-- Lemma `\label{irrc}`: every subbasic closed set `hull S x` with `x ∈ S` is irreducible. -/
theorem isIrreducible_hull_of_mem {S : Set L} {x : L} (hx : x ∈ S) :
    IsIrreducible (hull S x) := by
  let p : LowerSpace L S := ⟨WithLower.toLower x, hx⟩
  have hp : hull S x = closure ({p} : Set (LowerSpace L S)) := by
    rw [closure_singleton_eq_hull]
    rfl
  rw [hp]
  exact isIrreducible_singleton.closure

/-- Corollary `\label{spiir}`: every nonempty subbasic closed set `hull (properSet L) x` in the
lower space of proper elements is irreducible. -/
theorem isIrreducible_hull_properSet {x : L} (hne : (hull (properSet L) x).Nonempty) :
    IsIrreducible (hull (properSet L) x) := by
  obtain ⟨y, hy⟩ := hne
  have hx : x ∈ properSet L := by
    rw [mem_properSet_iff]
    intro htop
    have hle : x ≤ WithLower.ofLower y.1 := mem_hull_iff.mp hy
    exact (mem_properSet_iff.mp y.2) (top_unique (htop ▸ hle))
  exact isIrreducible_hull_of_mem hx

/-- Theorem `\label{ZariskiT1}` (exact characterization): `LowerSpace L S` is `T1Space` if and
only if `S` is an antichain under `≤`. -/
theorem t1Space_iff_antichain (S : Set L) :
    T1Space (LowerSpace L S) ↔ ∀ x ∈ S, ∀ y ∈ S, x ≤ y → x = y := by
  rw [t1Space_iff_specializes_imp_eq]
  constructor
  · intro h x hx y hy hxy
    have hsp : (⟨WithLower.toLower x, hx⟩ : LowerSpace L S) ⤳
        ⟨WithLower.toLower y, hy⟩ := by
      rw [specializes_iff_mem_closure, closure_singleton_eq_hull, mem_hull_iff]
      exact hxy
    exact congrArg (fun p : LowerSpace L S ↦ WithLower.ofLower p.1) (h hsp)
  · intro hanti x y hsp
    rw [specializes_iff_mem_closure, closure_singleton_eq_hull, mem_hull_iff] at hsp
    exact Subtype.ext (WithLower.ofLower.injective
      (hanti (WithLower.ofLower x.1) x.2 (WithLower.ofLower y.1) y.2 hsp))

/-- Theorem `\label{ZariskiT1}` (repaired relative to `Max(L)`): if `L` satisfies
`IsMaxBounded L` and `maximalSet L ⊆ S ⊆ properSet L`, then `LowerSpace L S` is `T1Space` if and
only if `S = maximalSet L`. -/
theorem t1Space_iff_eq_maximalSet {S : Set L} (hmax : IsMaxBounded L)
    (hsub : maximalSet L ⊆ S) (hprop : S ⊆ properSet L) :
    T1Space (LowerSpace L S) ↔ S = maximalSet L := by
  rw [t1Space_iff_antichain]
  constructor
  · intro hanti
    refine Subset.antisymm (fun x hxS ↦ ?_) hsub
    obtain ⟨m, hmMax, hxm⟩ := hmax x (mem_properSet_iff.mp (hprop hxS))
    have hxm_eq : x = m := hanti x hxS m (hsub hmMax) hxm
    exact hxm_eq ▸ hmMax
  · rintro rfl x hx y hy hxy
    exact hx.2 y hxy hy.1

private lemma isCompactElement_top_setFin2 : IsCompactElement (⊤ : Set (Fin 2)) := by
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
  intro s hs
  refine ⟨s.toFinite.toFinset, fun _ hx ↦ s.toFinite.mem_toFinset.mp (Finset.mem_coe.mp hx), ?_⟩
  rw [Finset.sup_id_eq_sSup, s.toFinite.coe_toFinset]
  exact hs

/-- Counterexample showing the backward direction of Theorem `\label{ZariskiT1}` as stated fails
on `Set (Fin 2)` with `S = properSet (Set (Fin 2))`: `maximalSet L ⊆ S` holds yet `LowerSpace L S`
is not `T1Space`. -/
theorem not_zariskiT1_backward :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : CommMonoid L) (_ : IsQuantale L)
      (_ : MultiplicativeLattice.IsIntegral L) (S : Set L),
      IsCompactlyGenerated L ∧ IsCompactElement (⊤ : L) ∧ IsMaxBounded L ∧
        maximalSet L ⊆ S ∧ ¬ T1Space (LowerSpace L S) := by
  let _ : CommMonoid (Set (Fin 2)) := setCommMonoid (Fin 2)
  have hquant : IsQuantale (Set (Fin 2)) := isQuantale_set (Fin 2)
  have hint : MultiplicativeLattice.IsIntegral (Set (Fin 2)) := isIntegral_set (Fin 2)
  have htop : IsCompactElement (⊤ : Set (Fin 2)) := isCompactElement_top_setFin2
  refine ⟨Set (Fin 2), inferInstance, setCommMonoid (Fin 2), hquant, hint,
    properSet (Set (Fin 2)), inferInstance, htop,
    isMaxBounded_of_isCompactElement_top htop, fun _ hm ↦ hm.1, ?_⟩
  rw [t1Space_iff_antichain]
  intro hanti
  have h0 : (∅ : Set (Fin 2)) ∈ properSet (Set (Fin 2)) := by
    intro h; have : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := h.symm ▸ mem_univ 0; simp at this
  have h1 : ({0} : Set (Fin 2)) ∈ properSet (Set (Fin 2)) := by
    intro h; have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h.symm ▸ mem_univ 1; simp at this
  have heq := hanti ∅ h0 {0} h1 (empty_subset _)
  have : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := heq.symm ▸ mem_singleton 0
  simp at this

/-- Counterexample showing the forward direction of Theorem `\label{ZariskiT1}` as stated fails
on `Set (Fin 2)` with `S = {∅}`: `LowerSpace L S` is `T1Space` yet `maximalSet L ⊆ S` fails. -/
theorem not_zariskiT1_forward :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : CommMonoid L) (_ : IsQuantale L)
      (_ : MultiplicativeLattice.IsIntegral L) (S : Set L),
      IsCompactlyGenerated L ∧ IsCompactElement (⊤ : L) ∧ IsMaxBounded L ∧
        S ⊆ properSet L ∧ T1Space (LowerSpace L S) ∧ ¬ (maximalSet L ⊆ S) := by
  let _ : CommMonoid (Set (Fin 2)) := setCommMonoid (Fin 2)
  have hquant : IsQuantale (Set (Fin 2)) := isQuantale_set (Fin 2)
  have hint : MultiplicativeLattice.IsIntegral (Set (Fin 2)) := isIntegral_set (Fin 2)
  have htop : IsCompactElement (⊤ : Set (Fin 2)) := isCompactElement_top_setFin2
  refine ⟨Set (Fin 2), inferInstance, setCommMonoid (Fin 2), hquant, hint,
    {(∅ : Set (Fin 2))}, inferInstance, htop,
    isMaxBounded_of_isCompactElement_top htop, ?_, ?_, ?_⟩
  · rintro x rfl
    intro h; have : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := h.symm ▸ mem_univ 0; simp at this
  · rw [t1Space_iff_antichain]
    rintro x rfl y rfl _
    rfl
  · intro hsub
    have hm0 : ({0} : Set (Fin 2)) ∈ maximalSet (Set (Fin 2)) := by
      refine ⟨fun h ↦ by
        have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h.symm ▸ mem_univ 1
        simp at this,
        fun n hmn hnt ↦ subset_antisymm hmn fun a ha ↦ ?_⟩
      fin_cases a
      · exact mem_singleton 0
      · exfalso
        apply hnt
        apply eq_top_iff.mpr
        intro b _
        fin_cases b
        · exact hmn (mem_singleton 0)
        · exact ha
    have hmem : ({0} : Set (Fin 2)) ∈ ({(∅ : Set (Fin 2))} : Set (Set (Fin 2))) := hsub hm0
    have : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := hmem ▸ mem_singleton 0
    simp at this

end SeparationAndIrreducibility

section Sobriety

variable {L : Type*} [CompleteLattice L]

private lemma isIrreducible_subset_biUnion_of_isClosed {X ι : Type*} [TopologicalSpace X]
    {C : Set X} (hCir : IsIrreducible C) {F : Set ι} (hF : F.Finite) {f : ι → Set X}
    (hf : ∀ i ∈ F, IsClosed (f i)) (hsub : C ⊆ ⋃ i ∈ F, f i) :
    ∃ i ∈ F, C ⊆ f i := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty, subset_empty_iff] at hsub
    exact absurd hsub hCir.nonempty.ne_empty
  | insert ha hF' ih =>
    rename_i a F'
    simp only [biUnion_insert] at hsub
    have hclF' : IsClosed (⋃ i ∈ F', f i) := hF'.isClosed_biUnion fun i hi ↦ hf i (by simp [hi])
    have hcla : IsClosed (f a) := hf a (mem_insert a F')
    rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hCir.isPreirreducible)
        (f a) (⋃ i ∈ F', f i) hcla hclF' hsub with hCa | hCF'
    · exact ⟨a, mem_insert a F', hCa⟩
    · obtain ⟨i, hiF', hCi⟩ := ih (fun i hi ↦ hf i (mem_insert_of_mem a hi)) hCF'
      exact ⟨i, mem_insert_of_mem a hiF', hCi⟩

private lemma exists_eq_hull_of_isIrreducible_isClosed {S : Set L}
    {C : Set (LowerSpace L S)} (hCir : IsIrreducible C) (hCcl : IsClosed C) :
    ∃ t : L, C = hull S t := by
  have hCop : IsOpen Cᶜ := hCcl.isOpen_compl
  have hsub : IsTopologicalBasis (IsLower.lowerBasis (WithLower L)) :=
    IsLower.isTopologicalBasis
  have hsub' : IsTopologicalBasis
      ((Subtype.val ⁻¹' ·) '' IsLower.lowerBasis (WithLower L)) :=
    isTopologicalBasis_subtype hsub (fun y : WithLower L ↦ WithLower.ofLower y ∈ S)
  obtain ⟨ℬ, hℬsub, hCeq⟩ := hsub'.open_eq_sUnion hCop
  have hCint : C = ⋂ B ∈ ℬ, Bᶜ := by
    rw [← compl_compl C, hCeq, compl_sUnion, sInter_image]
  have hchoice : ∀ B : ℬ, ∃ a : L, C ⊆ hull S a ∧ hull S a ⊆ B.1ᶜ := by
    rintro ⟨B, hB⟩
    obtain ⟨U, ⟨F, hFfin, rfl⟩, rfl⟩ := hℬsub hB
    have hCsub : C ⊆ ⋃ a ∈ F, hull S (WithLower.ofLower a) := by
      intro z hz
      have hz' : z ∈ (Subtype.val ⁻¹' (upperClosure F : Set (WithLower L))ᶜ)ᶜ :=
        mem_iInter₂.mp (hCint ▸ hz) _ hB
      simp only [mem_compl_iff, mem_preimage, SetLike.mem_coe, not_not, mem_upperClosure] at hz'
      obtain ⟨a, haF, haz⟩ := hz'
      exact mem_biUnion haF haz
    have hcl : ∀ a ∈ F, IsClosed (hull S (WithLower.ofLower a)) :=
      fun a _ ↦ isClosed_hull S (WithLower.ofLower a)
    obtain ⟨a, haF, hCa⟩ := isIrreducible_subset_biUnion_of_isClosed hCir hFfin hcl hCsub
    refine ⟨WithLower.ofLower a, hCa, fun z hz hzin ↦ ?_⟩
    simp only [mem_preimage, mem_compl_iff, SetLike.mem_coe, mem_upperClosure] at hzin
    exact hzin ⟨a, haF, hz⟩
  choose a haC haB using hchoice
  refine ⟨⨆ B : ℬ, a B, Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)⟩
  · exact iSup_le fun B ↦ haC B hz
  · rw [hCint]
    refine mem_iInter₂.mpr fun B hB ↦ haB ⟨B, hB⟩ ?_
    exact le_trans (le_iSup a ⟨B, hB⟩) hz

/-- Theorem `\label{sob}` (repaired): `LowerSpace L S` is sober (`QuasiSober`) if and only if
`sInf (S ∩ Ici x) ∈ S` whenever `hull S x` is nonempty and irreducible. -/
theorem quasiSober_iff_sInf_mem (S : Set L) :
    QuasiSober (LowerSpace L S) ↔ ∀ x : L, IsIrreducible (hull S x) → sInf (S ∩ Ici x) ∈ S := by
  constructor
  · intro hQS x hxir
    obtain ⟨p, hp⟩ := hQS.sober hxir (isClosed_hull S x)
    rw [isGenericPoint_def, closure_singleton_eq_hull] at hp
    have heq : sInf (S ∩ Ici x) = WithLower.ofLower p.1 := by
      refine le_antisymm (sInf_le ⟨p.2, ?_⟩) (le_sInf fun y hy ↦ ?_)
      · have hpp : p ∈ hull S x := by
          rw [← hp]
          exact le_rfl
        exact hpp
      · have hyp : (⟨WithLower.toLower y, hy.1⟩ : LowerSpace L S) ∈
            hull S (WithLower.ofLower p.1) := by
          rw [hp]
          exact hy.2
        exact hyp
    exact heq ▸ p.2
  · intro hmem
    refine ⟨fun {C} hCir hCcl ↦ ?_⟩
    obtain ⟨t, rfl⟩ := exists_eq_hull_of_isIrreducible_isClosed hCir hCcl
    refine ⟨⟨WithLower.toLower (sInf (S ∩ Ici t)), hmem t hCir⟩, ?_⟩
    rw [isGenericPoint_def, closure_singleton_eq_hull]
    ext z
    simp only [mem_hull_iff, WithLower.ofLower_toLower]
    exact ⟨fun hz ↦ le_trans (le_sInf (s := S ∩ Ici t) fun _ hy ↦ hy.2) hz,
      fun hz ↦ sInf_le ⟨z.2, hz⟩⟩

/-- The literal intersection inclusion printed in Theorem `\label{sob}` holds automatically in
every complete lattice `L` and class `S : Set L` whenever `hull S x` is nonempty. -/
theorem inter_hull_subset_hull_of_nonempty (S : Set L) {x : L} (hne : (hull S x).Nonempty) :
    (⋂ y ∈ S ∩ Ici x, hull S y) ⊆ hull S x := by
  obtain ⟨z, hz⟩ := hne
  intro w hw
  have hzw : WithLower.ofLower z.1 ≤ WithLower.ofLower w.1 :=
    mem_hull_iff.mp (mem_iInter₂.mp hw (WithLower.ofLower z.1) ⟨z.2, mem_hull_iff.mp hz⟩)
  exact mem_hull_iff.mpr ((mem_hull_iff.mp hz).trans hzw)

private def DualWithTopNat : Type := (WithTop ℕ)ᵒᵈ

private noncomputable instance : CompleteLattice DualWithTopNat :=
  inferInstanceAs (CompleteLattice (WithTop ℕ)ᵒᵈ)

private instance : WellFoundedGT DualWithTopNat :=
  inferInstanceAs (WellFoundedGT (WithTop ℕ)ᵒᵈ)

private lemma dualWithTopNat_le_iff {x y : DualWithTopNat} :
    x ≤ y ↔ OrderDual.ofDual y ≤ OrderDual.ofDual x := Iff.rfl

private def dualNatCoe (n : ℕ) : DualWithTopNat := OrderDual.toDual (n : WithTop ℕ)

private lemma dualNatCoe_le_iff {m n : ℕ} : dualNatCoe m ≤ dualNatCoe n ↔ n ≤ m := by
  rw [dualWithTopNat_le_iff]
  exact WithTop.coe_le_coe

private noncomputable instance : One DualWithTopNat := ⟨(⊤ : DualWithTopNat)⟩

private instance : Mul DualWithTopNat :=
  ⟨fun x y ↦ OrderDual.toDual (OrderDual.ofDual x + OrderDual.ofDual y)⟩

private noncomputable instance : CommMonoid DualWithTopNat where
  mul_assoc x y z := congrArg OrderDual.toDual (add_assoc _ _ _)
  one_mul x := by
    change OrderDual.toDual ((⊥ : WithTop ℕ) + OrderDual.ofDual x) = x
    have h : (⊥ : WithTop ℕ) = 0 := by simp
    rw [h, zero_add]
    exact OrderDual.toDual_ofDual x
  mul_one x := by
    change OrderDual.toDual (OrderDual.ofDual x + (⊥ : WithTop ℕ)) = x
    have h : (⊥ : WithTop ℕ) = 0 := by simp
    rw [h, add_zero]
    exact OrderDual.toDual_ofDual x
  mul_comm x y := congrArg OrderDual.toDual (add_comm _ _)
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl

private theorem dualWithTopNat_isQuantale : IsQuantale DualWithTopNat := by
  refine { mul_sSup_distrib := ?_, sSup_mul_distrib := ?_ }
  · intro x S
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp only [sSup_empty, mem_empty_iff_false, not_false_eq_true, iSup_neg, iSup_bot]
      change OrderDual.toDual (OrderDual.ofDual x + ⊤) = OrderDual.toDual (⊤ : WithTop ℕ)
      simp
    · obtain ⟨a, haS, haMin⟩ :=
        wellFounded_lt.has_min (OrderDual.ofDual '' S) (hSne.image OrderDual.ofDual)
      obtain ⟨s₀, hs₀S, rfl⟩ := haS
      have hsInf : sSup S = s₀ := by
        refine le_antisymm (sSup_le fun b hbS ↦ ?_) (le_sSup hs₀S)
        exact dualWithTopNat_le_iff.mpr (not_lt.mp fun hlt ↦ haMin _ ⟨b, hbS, rfl⟩ hlt)
      rw [hsInf]
      refine le_antisymm (le_iSup₂ (f := fun y _ ↦ x * y) s₀ hs₀S) ?_
      refine iSup₂_le fun y hyS ↦ ?_
      have hle : OrderDual.ofDual s₀ ≤ OrderDual.ofDual y :=
        not_lt.mp fun hlt ↦ haMin _ ⟨y, hyS, rfl⟩ hlt
      exact dualWithTopNat_le_iff.mpr (add_le_add le_rfl hle)
  · intro S y
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp only [sSup_empty, mem_empty_iff_false, not_false_eq_true, iSup_neg, iSup_bot]
      change OrderDual.toDual (⊤ + OrderDual.ofDual y) = OrderDual.toDual (⊤ : WithTop ℕ)
      simp
    · obtain ⟨a, haS, haMin⟩ :=
        wellFounded_lt.has_min (OrderDual.ofDual '' S) (hSne.image OrderDual.ofDual)
      obtain ⟨s₀, hs₀S, rfl⟩ := haS
      have hsInf : sSup S = s₀ := by
        refine le_antisymm (sSup_le fun b hbS ↦ ?_) (le_sSup hs₀S)
        exact dualWithTopNat_le_iff.mpr (not_lt.mp fun hlt ↦ haMin _ ⟨b, hbS, rfl⟩ hlt)
      rw [hsInf]
      refine le_antisymm (le_iSup₂ (f := fun x _ ↦ x * y) s₀ hs₀S) ?_
      refine iSup₂_le fun x hxS ↦ ?_
      have hle : OrderDual.ofDual s₀ ≤ OrderDual.ofDual x :=
        not_lt.mp fun hlt ↦ haMin _ ⟨x, hxS, rfl⟩ hlt
      exact dualWithTopNat_le_iff.mpr (add_le_add hle le_rfl)

/-- Counterexample showing the literal intersection condition in Theorem `\label{sob}` does not
imply sobriety even for a compactly generated multiplicative lattice with `⊤` compact and
`S ⊆ properSet L`: on `(WithTop ℕ)ᵒᵈ`, `S = {toDual (n + 1) | n : ℕ}` satisfies the literal
condition vacuously yet fails `QuasiSober`. -/
theorem not_sob_literal :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : CommMonoid L) (_ : IsQuantale L)
      (_ : MultiplicativeLattice.IsIntegral L) (S : Set L),
      IsCompactlyGenerated L ∧ IsCompactElement (⊤ : L) ∧ S ⊆ properSet L ∧
        (∀ x : L, IsIrreducible (hull S x) → (⋂ y ∈ S ∩ Ici x, hull S y) ⊆ hull S x) ∧
        ¬ QuasiSober (LowerSpace L S) := by
  have hcg : IsCompactlyGenerated DualWithTopNat := IsCompactlyGenerated.of_wellFoundedGT
  have htop : IsCompactElement (⊤ : DualWithTopNat) := by
    rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
    intro A hA
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exfalso
      rw [sSup_empty] at hA
      have h0 : (0 : WithTop ℕ) = ⊤ := top_unique (dualWithTopNat_le_iff.mp hA)
      exact WithTop.zero_ne_top h0
    · obtain ⟨a, haA, haMin⟩ :=
        wellFounded_lt.has_min (OrderDual.ofDual '' A) (hAne.image OrderDual.ofDual)
      obtain ⟨x₀, hx₀A, rfl⟩ := haA
      have htop_le : (⊤ : DualWithTopNat) ≤ x₀ := by
        refine hA.trans (sSup_le fun b hbA ↦ ?_)
        exact dualWithTopNat_le_iff.mpr (not_lt.mp fun hlt ↦ haMin _ ⟨b, hbA, rfl⟩ hlt)
      let x₀' : DualWithTopNat := x₀
      refine ⟨{x₀'}, fun z hz ↦ ?_, by rw [Finset.sup_singleton]; exact htop_le⟩
      rw [Finset.mem_coe, Finset.mem_singleton] at hz
      exact hz ▸ hx₀A
  let S : Set DualWithTopNat := Set.range fun n : ℕ ↦ dualNatCoe (n + 1)
  have hSprop : S ⊆ properSet DualWithTopNat := by
    rintro x ⟨n, rfl⟩ htop'
    have : ((n + 1 : ℕ) : WithTop ℕ) = 0 := congrArg OrderDual.ofDual htop'
    norm_cast at this
  refine ⟨DualWithTopNat, inferInstance, inferInstance, dualWithTopNat_isQuantale, ⟨rfl⟩,
    S, hcg, htop, hSprop, fun x hx ↦ inter_hull_subset_hull_of_nonempty S hx.nonempty, ?_⟩
  rw [quasiSober_iff_sInf_mem]
  intro hsob
  have hirr_bot : IsIrreducible (hull S (⊥ : DualWithTopNat)) := by
    refine ⟨⟨⟨WithLower.toLower (dualNatCoe 1), ⟨0, rfl⟩⟩, mem_hull_iff.mpr bot_le⟩, ?_⟩
    intro U V hUop hVop hU hV
    obtain ⟨U', hU'op, hUeq⟩ := isOpen_induced_iff.mp hUop
    obtain ⟨V', hV'op, hVeq⟩ := isOpen_induced_iff.mp hVop
    obtain ⟨⟨u, huS⟩, _, huU⟩ := hU
    obtain ⟨⟨v, hvS⟩, _, hvV⟩ := hV
    obtain ⟨n, hn⟩ := huS
    obtain ⟨m, hm⟩ := hvS
    let k := max n m
    let w : LowerSpace DualWithTopNat S := ⟨WithLower.toLower (dualNatCoe (k + 1)), ⟨k, rfl⟩⟩
    have hwu : w.1 ≤ u := by
      rw [← WithLower.toLower_ofLower u,
        @WithLower.toLower_le_toLower DualWithTopNat _]
      rw [← hn, dualNatCoe_le_iff]
      omega
    have hwv : w.1 ≤ v := by
      rw [← WithLower.toLower_ofLower v,
        @WithLower.toLower_le_toLower DualWithTopNat _]
      rw [← hm, dualNatCoe_le_iff]
      omega
    have hwU : w ∈ U := by
      rw [← hUeq] at huU ⊢
      exact (IsLower.isLowerSet_of_isOpen hU'op) hwu huU
    have hwV : w ∈ V := by
      rw [← hVeq] at hvV ⊢
      exact (IsLower.isLowerSet_of_isOpen hV'op) hwv hvV
    exact ⟨w, mem_hull_iff.mpr bot_le, hwU, hwV⟩
  obtain ⟨m, hm⟩ := hsob ⊥ hirr_bot
  have hmem_next : dualNatCoe (m + 2) ∈ S ∩ Ici (⊥ : DualWithTopNat) :=
    ⟨⟨m + 1, rfl⟩, mem_Ici.mpr bot_le⟩
  have hle_next : sInf (S ∩ Ici (⊥ : DualWithTopNat)) ≤ dualNatCoe (m + 2) :=
    sInf_le hmem_next
  rw [← hm, dualNatCoe_le_iff] at hle_next
  omega

/-- Corollary `\label{qss}`(1): `LowerSpace L (properSet L)` is sober for any complete lattice
`L`. -/
theorem quasiSober_properSet : QuasiSober (LowerSpace L (properSet L)) := by
  rw [quasiSober_iff_sInf_mem]
  intro x hirr
  obtain ⟨y, hy⟩ := hirr.nonempty
  have hy' : WithLower.ofLower y.1 ∈ properSet L ∩ Ici x := ⟨y.2, mem_hull_iff.mp hy⟩
  intro htop
  exact (mem_properSet_iff.mp y.2) (top_unique (htop ▸ sInf_le hy'))

/-- Corollary `\label{qss}`(3): `LowerSpace L (stronglyIrredSet L)` is sober for any complete
lattice `L`. -/
theorem quasiSober_stronglyIrredSet : QuasiSober (LowerSpace L (stronglyIrredSet L)) := by
  rw [quasiSober_iff_sInf_mem]
  intro x hirr
  obtain ⟨y, hy⟩ := hirr.nonempty
  let s : L := sInf (stronglyIrredSet L ∩ Ici x)
  have hs_top : ¬ IsMax s := by
    intro hmax
    exact y.2.ne_top (top_unique (hmax le_top |>.trans (sInf_le ⟨y.2, mem_hull_iff.mp hy⟩)))
  refine ⟨hs_top, fun a b hab ↦ ?_⟩
  have hsub : hull (stronglyIrredSet L) x ⊆
      hull (stronglyIrredSet L) a ∪ hull (stronglyIrredSet L) b := by
    intro q hq
    have hsq : s ≤ WithLower.ofLower q.1 := sInf_le ⟨q.2, mem_hull_iff.mp hq⟩
    exact (q.2.inf_le.mp (hab.trans hsq))
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp hirr.isPreirreducible
      _ _ (isClosed_hull _ a) (isClosed_hull _ b) hsub with hsubA | hsubB
  · exact Or.inl (le_sInf fun q hq ↦
      mem_hull_iff.mp (hsubA (show (⟨WithLower.toLower q, hq.1⟩ :
        LowerSpace L (stronglyIrredSet L)) ∈ hull _ x from mem_hull_iff.mpr hq.2)))
  · exact Or.inr (le_sInf fun q hq ↦
      mem_hull_iff.mp (hsubB (show (⟨WithLower.toLower q, hq.1⟩ :
        LowerSpace L (stronglyIrredSet L)) ∈ hull _ x from mem_hull_iff.mpr hq.2)))

/-- Corollary `\label{qss}`(2): `LowerSpace L (primeSet L)` is sober for any multiplicative
lattice `L` (in fact any `[CompleteLattice L] [CommMonoid L]`). -/
theorem quasiSober_primeSet [CommMonoid L] : QuasiSober (LowerSpace L (primeSet L)) := by
  rw [quasiSober_iff_sInf_mem]
  intro x hirr
  obtain ⟨y, hy⟩ := hirr.nonempty
  let s : L := sInf (primeSet L ∩ Ici x)
  have hs_ne : s ≠ ⊤ := by
    intro htop
    exact y.2.1 (top_unique (htop ▸ sInf_le ⟨y.2, mem_hull_iff.mp hy⟩))
  refine ⟨hs_ne, fun a b hab ↦ ?_⟩
  have hsub : hull (primeSet L) x ⊆ hull (primeSet L) a ∪ hull (primeSet L) b := by
    intro q hq
    have hsq : s ≤ WithLower.ofLower q.1 := sInf_le ⟨q.2, mem_hull_iff.mp hq⟩
    exact q.2.2 a b (hab.trans hsq)
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp hirr.isPreirreducible
      _ _ (isClosed_hull _ a) (isClosed_hull _ b) hsub with hsubA | hsubB
  · exact Or.inl (le_sInf fun q hq ↦
      mem_hull_iff.mp (hsubA (show (⟨WithLower.toLower q, hq.1⟩ :
        LowerSpace L (primeSet L)) ∈ hull _ x from mem_hull_iff.mpr hq.2)))
  · exact Or.inr (le_sInf fun q hq ↦
      mem_hull_iff.mp (hsubB (show (⟨WithLower.toLower q, hq.1⟩ :
        LowerSpace L (primeSet L)) ∈ hull _ x from mem_hull_iff.mpr hq.2)))

end Sobriety

section Spectrality

variable {L : Type*} [CompleteLattice L]

/-- Theorem `\label{tsqs}`: when `L` is compactly generated (`IsCompactlyGenerated L`) and `⊤`
is compact (`IsCompactElement (⊤ : L)`), `LowerSpace L (properSet L)` is a spectral space. -/
theorem spectralSpace_properSet [IsCompactlyGenerated L] (htop : IsCompactElement (⊤ : L)) :
    SpectralSpace (LowerSpace L (properSet L)) := by
  have hopen : IsOpen {x : WithLower L | WithLower.ofLower x ∈ properSet L} := by
    have hcompl : {x : WithLower L | WithLower.ofLower x ∈ properSet L} =
        (Ici (WithLower.toLower (⊤ : L)))ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_properSet_iff, mem_compl_iff, mem_Ici]
      exact ⟨fun h hle ↦ h (top_unique (by change (⊤ : L) ≤ WithLower.ofLower x; exact hle)),
        fun h htop' ↦ h (by change (⊤ : L) ≤ WithLower.ofLower x; rw [htop'])⟩
    rw [hcompl]
    exact (@isClosed_Ici (WithLower L) _ _ _ (WithLower.toLower (⊤ : L))).isOpen_compl
  let _ : CompactSpace (LowerSpace L (properSet L)) :=
    compactSpace_of_maximalSet_subset htop (isMaxBounded_of_isCompactElement_top htop)
      fun _ hm ↦ hm.1
  exact (hopen.isOpenEmbedding_subtypeVal :
    IsOpenEmbedding (Subtype.val : LowerSpace L (properSet L) → WithLower L)).spectralSpace

end Spectrality

end LowerSpace

end MulLattice

end Papers.arxiv_2407_04665
