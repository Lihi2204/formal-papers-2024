module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Keith, "The pseudometric
   topology induced by upper asymptotic density", arXiv:2410.06559 (v1),
   https://arxiv.org/abs/2410.06559v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06559.DensityQuotient

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2410_06559.ConjugateCompleteness

/-!
# Net Characterizations of Closed Subsets of $\mathcal{D} / d$ and $\mathcal{D}$

This module formalizes the directed finite-join and finite-meet net characterizations of closed
subsets of the metric quotient $\mathcal{D} / d$, their equivalence with Mekler's AP0 property on
increasing sequences, the preimage characterization of closed subsets of $\mathcal{D}$ under the
quotient map $A \mapsto [A]$ together with a non-Hausdorff sharpness counterexample on
$(\mathcal{P}(\mathbb{N}), d)$, and concrete non-degenerate dyadic-even witnesses in
$\mathcal{D} / d$, from Jonathan M. Keith, *The pseudometric topology induced by upper asymptotic
density* (`arXiv:2410.06559`).

## Main declarations

* `ProbabilityTheory.instCompleteSpaceSeparationQuotientUpperDensitySpace`: completeness of the
  metric quotient space $\mathcal{P}(\mathbb{N}) / d$ (`SeparationQuotient UpperDensitySpace`).
* `ProbabilityTheory.isClosed_iff_tendsto_finsetSup_Icc`,
  `ProbabilityTheory.isClosed_subtype_asymptoticDensityQuotient_iff_tendsto_finsetSup_Icc`:
  directed finite-join ($\vee_{k=i}^j A_k$) net characterization of closed subsets of
  $\mathcal{D} / d$, in both ambient-subset and subtype forms.
* `ProbabilityTheory.isClosed_iff_tendsto_finsetInf_Icc`,
  `ProbabilityTheory.isClosed_subtype_asymptoticDensityQuotient_iff_tendsto_finsetInf_Icc`:
  directed finite-meet ($\wedge_{k=i}^j A_k$) dual characterization of closed subsets of
  $\mathcal{D} / d$.
* `ProbabilityTheory.tendsto_finsetSup_Icc_iff_ap0_of_monotone`,
  `ProbabilityTheory.tendsto_finsetSup_Icc_asymptoticDensityQuotient_iff_ap0_of_monotone`:
  bidirectional equivalence between the directed finite-join convergence condition at a monotone
  sequence and Mekler's AP0 condition.
* `ProbabilityTheory.asymptoticDensityQuotientMk`,
  `ProbabilityTheory.isClosedMap_asymptoticDensityQuotientMk`,
  `ProbabilityTheory.isClosed_asymptoticDensitySet_subtype_iff_exists_isClosed_preimage`,
  `UpperDensitySpace.isClosed_subset_asymptoticDensitySet_iff_exists_isClosed_preimage`,
  `ProbabilityTheory.UpperDensitySpace.completeSpace_and_not_isClosed_singleton_bot`:
  characterization of closed subsets of $\mathcal{D}$ as preimages of closed subsets of
  $\mathcal{D} / d$, and non-Hausdorff sharpness witness $\{ \emptyset \} \subseteq \mathcal{D}$
  showing a complete subspace of $(\mathcal{P}(\mathbb{N}), d)$ need not be closed.
* `ProbabilityTheory.dyadicEvenTruncSet`, `ProbabilityTheory.dyadicEvenTruncQuot`,
  `ProbabilityTheory.evenQuot`, `ProbabilityTheory.strictMono_dyadicEvenTruncQuot`,
  `ProbabilityTheory.not_isClosed_range_dyadicEvenTruncQuot`,
  `ProbabilityTheory.isClosed_insert_evenQuot_range_dyadicEvenTruncQuot`: strictly increasing
  dyadic-even sequence in $\mathcal{D} / d$ with interior density limit $1 / 2 \in (0, 1)$,
  providing both a non-closed range witness and an infinite proper closed subset witness.

## Source correspondence

Corresponds to `Keith_2024.tex`:
* `\label{closed_limsup_liminf}` (lines 141–159 and proof line 305):
  `ProbabilityTheory.instCompleteSpaceSeparationQuotientUpperDensitySpace`,
  `ProbabilityTheory.isClosed_iff_tendsto_finsetSup_Icc`,
  `ProbabilityTheory.isClosed_subtype_asymptoticDensityQuotient_iff_tendsto_finsetSup_Icc`.
* Equivalence with AP0 on increasing sequences (lines 129–130, 159–160):
  `ProbabilityTheory.tendsto_finsetSup_Icc_iff_ap0_of_monotone`,
  `ProbabilityTheory.tendsto_finsetSup_Icc_asymptoticDensityQuotient_iff_ap0_of_monotone`.
* Preimage characterization of closed subsets of $\mathcal{D}$ and Hausdorffness remark
  (lines 161, 305–306):
  `ProbabilityTheory.asymptoticDensityQuotientMk`,
  `ProbabilityTheory.isClosedMap_asymptoticDensityQuotientMk`,
  `ProbabilityTheory.isClosed_asymptoticDensitySet_subtype_iff_exists_isClosed_preimage`,
  `UpperDensitySpace.isClosed_subset_asymptoticDensitySet_iff_exists_isClosed_preimage`,
  `ProbabilityTheory.UpperDensitySpace.completeSpace_and_not_isClosed_singleton_bot`.
* Greatest-lower-bound dual of `\label{closed_limsup_liminf}` (line 416):
  `ProbabilityTheory.isClosed_iff_tendsto_finsetInf_Icc`,
  `ProbabilityTheory.isClosed_subtype_asymptoticDensityQuotient_iff_tendsto_finsetInf_Icc`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology symmDiff

namespace ProbabilityTheory

/-! ### Part 1: Completeness of `SeparationQuotient UpperDensitySpace` -/

/-- The metric quotient space $\mathcal{P}(\mathbb{N}) / d$
(`SeparationQuotient UpperDensitySpace`) is complete. -/
instance instCompleteSpaceSeparationQuotientUpperDensitySpace :
    CompleteSpace (SeparationQuotient UpperDensitySpace) := by
  rw [completeSpace_iff_isComplete_univ, ← SeparationQuotient.surjective_mk.range_eq,
    ← Set.image_univ, SeparationQuotient.isComplete_image_mk_iff,
    ← completeSpace_iff_isComplete_univ]
  exact inferInstance

/-! ### Part 2: Finite-join net characterization of closed subsets of $\mathcal{D} / d$ -/

section JoinAndMeetCharacterizations

private lemma isometryEquivSymmDiffSpace_finsetSup {ι : Type*} (s : Finset ι)
    (f : ι → UpperDensitySpace) :
    UpperDensitySpace.isometryEquivSymmDiffSpace (s.sup f) =
      s.sup (fun k ↦ UpperDensitySpace.isometryEquivSymmDiffSpace (f k)) := by
  have heq : (UpperDensitySpace.isometryEquivSymmDiffSpace : UpperDensitySpace → _) =
      UpperDensitySpace.orderIsoSymmDiffSpace := by
    ext A
    rw [UpperDensitySpace.isometryEquivSymmDiffSpace_apply,
      UpperDensitySpace.orderIsoSymmDiffSpace_apply]
  simpa only [heq, Function.comp_def] using
    map_finset_sup UpperDensitySpace.orderIsoSymmDiffSpace s f

private lemma tendsto_mk_upperDensitySpace_iff {α : Type*} {l : Filter α}
    {f : α → UpperDensitySpace} {A : UpperDensitySpace} :
    Tendsto (fun x ↦ SeparationQuotient.mk (f x)) l (𝓝 (SeparationQuotient.mk A)) ↔
      Tendsto f l (𝓝 A) :=
  SeparationQuotient.isInducing_mk.tendsto_nhds_iff.symm

/-- Directed finite-join net characterization of closed subsets of $\mathcal{D} / d$: a subset
$\mathcal{E} \subseteq \mathcal{D} / d$ is closed in `SeparationQuotient UpperDensitySpace` if and
only if for every sequence $(A_i)_{i \in \mathbb{N}}$ in $\mathcal{E}$ whose directed finite-join
upper and lower density nets $\nu^+(\vee_{k=i}^j A_k)$ and $\nu^-(\vee_{k=i}^j A_k)$ converge to a
common limit $L$, the net $\vee_{k=i}^j A_k$ converges to some $A \in \mathcal{E}$ with
$\nu^+(A) = L$. -/
theorem isClosed_iff_tendsto_finsetSup_Icc
    {ℰ : Set (SeparationQuotient UpperDensitySpace)} (hℰ : ℰ ⊆ asymptoticDensityQuotient) :
    IsClosed ℰ ↔
      ∀ (seq : ℕ → SeparationQuotient UpperDensitySpace), (∀ i, seq i ∈ ℰ) → ∀ L : ℝ,
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          quotUpperDensity ((Finset.Icc p.1.1 p.1.2).sup seq)) atTop (𝓝 L) →
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          quotLowerDensity ((Finset.Icc p.1.1 p.1.2).sup seq)) atTop (𝓝 L) →
        ∃ A ∈ ℰ,
          Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
            (Finset.Icc p.1.1 p.1.2).sup seq) atTop (𝓝 A) ∧
          quotUpperDensity A = L := by
  let 𝒮 : Set UpperDensitySpace := SeparationQuotient.mk ⁻¹' ℰ
  let e := UpperDensitySpace.isometryEquivSymmDiffSpace
  let 𝒮' : Set (MeasureTheory.SymmDiffSpace (⊤ : BooleanSubalgebra (Set ℕ)) upperDensitySetFun) :=
    e '' 𝒮
  have himg_mk : SeparationQuotient.mk '' 𝒮 = ℰ :=
    Set.image_preimage_eq ℰ SeparationQuotient.surjective_mk
  have hclosed_iff_comp : IsClosed ℰ ↔ CompleteSpace ℰ := by
    rw [completeSpace_coe_iff_isComplete]
    exact ⟨IsClosed.isComplete, IsComplete.isClosed⟩
  have hcomp_mk : CompleteSpace ℰ ↔ CompleteSpace 𝒮 := by
    rw [← himg_mk, SeparationQuotient.completeSpace_image_mk_iff]
  have hcomp_e : CompleteSpace 𝒮 ↔ CompleteSpace 𝒮' := by
    rw [completeSpace_coe_iff_isComplete, completeSpace_coe_iff_isComplete]
    exact (isComplete_image_iff e.isometry.isUniformInducing).symm
  have hagree : ∀ X ∈ 𝒮', upperDensitySetFun X.toField = lowerDensitySetFun X.toField := by
    rintro _ ⟨B, hB, rfl⟩
    have hB_mem : B ∈ UpperDensitySpace.asymptoticDensitySet :=
      mk_mem_asymptoticDensityQuotient_iff.mp (hℰ hB)
    rw [UpperDensitySpace.isometryEquivSymmDiffSpace_apply,
      MeasureTheory.SymmDiffSpace.toField_ofField, upperDensitySetFun_eq_lowerDensitySetFun_iff]
    exact UpperDensitySpace.mem_asymptoticDensitySet_iff.mp hB_mem
  rw [hclosed_iff_comp, hcomp_mk, hcomp_e,
    MeasureTheory.SymmDiffSpace.completeSpace_iff_tendsto_finsetSup_Icc hagree]
  refine ⟨fun h seq hseq L hU hL ↦ ?_, fun h seq' hseq' L hU hL ↦ ?_⟩
  · choose seq₀ hseq₀ using fun i ↦ SeparationQuotient.surjective_mk (seq i)
    have hseq₀_mem : ∀ i, e (seq₀ i) ∈ 𝒮' := fun i ↦ by
      refine ⟨seq₀ i, ?_, rfl⟩
      change SeparationQuotient.mk (seq₀ i) ∈ ℰ
      rw [hseq₀ i]
      exact hseq i
    have hsup_mk : ∀ p : {p : ℕ × ℕ // p.1 ≤ p.2},
        SeparationQuotient.mk ((Finset.Icc p.1.1 p.1.2).sup seq₀) =
          (Finset.Icc p.1.1 p.1.2).sup seq := fun p ↦ by
      rw [UpperDensitySpace.mk_finsetSup]
      exact Finset.sup_congr rfl fun k _ ↦ hseq₀ k
    have hU' : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        upperDensitySetFun (((Finset.Icc p.1.1 p.1.2).sup (fun i ↦ e (seq₀ i))).toField))
        atTop (𝓝 L) := by
      refine hU.congr fun p ↦ ?_
      rw [← hsup_mk p, quotUpperDensity_mk, ← isometryEquivSymmDiffSpace_finsetSup,
        UpperDensitySpace.isometryEquivSymmDiffSpace_apply,
        MeasureTheory.SymmDiffSpace.toField_ofField, upperDensitySetFun_apply]
    have hL' : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        lowerDensitySetFun (((Finset.Icc p.1.1 p.1.2).sup (fun i ↦ e (seq₀ i))).toField))
        atTop (𝓝 L) := by
      refine hL.congr fun p ↦ ?_
      rw [← hsup_mk p, quotLowerDensity_mk, ← isometryEquivSymmDiffSpace_finsetSup,
        UpperDensitySpace.isometryEquivSymmDiffSpace_apply,
        MeasureTheory.SymmDiffSpace.toField_ofField, lowerDensitySetFun_apply]
    obtain ⟨X, ⟨A₀, hA₀, rfl⟩, hTendstoX, hX_lim⟩ := h (fun i ↦ e (seq₀ i)) hseq₀_mem L hU' hL'
    have hTendstoA₀ : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        (Finset.Icc p.1.1 p.1.2).sup seq₀) atTop (𝓝 A₀) := by
      have hsymm := (e.symm.continuous.tendsto (e A₀)).comp hTendstoX
      rw [IsometryEquiv.symm_apply_apply] at hsymm
      refine hsymm.congr fun p ↦ ?_
      change e.symm ((Finset.Icc p.1.1 p.1.2).sup (fun i ↦ e (seq₀ i))) =
        (Finset.Icc p.1.1 p.1.2).sup seq₀
      rw [← isometryEquivSymmDiffSpace_finsetSup, IsometryEquiv.symm_apply_apply]
    refine ⟨SeparationQuotient.mk A₀, hA₀, ?_, ?_⟩
    · exact (tendsto_mk_upperDensitySpace_iff.mpr hTendstoA₀).congr hsup_mk
    · rw [quotUpperDensity_mk]
      simpa [e, UpperDensitySpace.isometryEquivSymmDiffSpace_apply] using hX_lim
  · let seq₀ : ℕ → UpperDensitySpace := fun i ↦ e.symm (seq' i)
    have hseq₀_e : ∀ i, e (seq₀ i) = seq' i := fun i ↦ e.apply_symm_apply (seq' i)
    have hseq₀_mem : ∀ i, SeparationQuotient.mk (seq₀ i) ∈ ℰ := by
      intro i
      obtain ⟨B, hB, hBi⟩ := hseq' i
      have hBeq : seq₀ i = B := by
        dsimp [seq₀]
        rw [← hBi, e.symm_apply_apply]
      rwa [hBeq]
    let seq : ℕ → SeparationQuotient UpperDensitySpace := fun i ↦ SeparationQuotient.mk (seq₀ i)
    have hsup_eq : ∀ p : {p : ℕ × ℕ // p.1 ≤ p.2},
        e ((Finset.Icc p.1.1 p.1.2).sup seq₀) = (Finset.Icc p.1.1 p.1.2).sup seq' := fun p ↦ by
      rw [isometryEquivSymmDiffSpace_finsetSup]
      exact Finset.sup_congr rfl fun k _ ↦ hseq₀_e k
    have hUq : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        quotUpperDensity ((Finset.Icc p.1.1 p.1.2).sup seq)) atTop (𝓝 L) := by
      refine hU.congr fun p ↦ ?_
      rw [← UpperDensitySpace.mk_finsetSup, quotUpperDensity_mk, ← hsup_eq p,
        UpperDensitySpace.isometryEquivSymmDiffSpace_apply,
        MeasureTheory.SymmDiffSpace.toField_ofField, upperDensitySetFun_apply]
    have hLq : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        quotLowerDensity ((Finset.Icc p.1.1 p.1.2).sup seq)) atTop (𝓝 L) := by
      refine hL.congr fun p ↦ ?_
      rw [← UpperDensitySpace.mk_finsetSup, quotLowerDensity_mk, ← hsup_eq p,
        UpperDensitySpace.isometryEquivSymmDiffSpace_apply,
        MeasureTheory.SymmDiffSpace.toField_ofField, lowerDensitySetFun_apply]
    obtain ⟨A, hAℰ, hTendstoq, hA_lim⟩ := h seq hseq₀_mem L hUq hLq
    obtain ⟨A₀, rfl⟩ := SeparationQuotient.surjective_mk A
    have hTendstoA₀ : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        (Finset.Icc p.1.1 p.1.2).sup seq₀) atTop (𝓝 A₀) := by
      refine tendsto_mk_upperDensitySpace_iff.mp ?_
      refine hTendstoq.congr fun p ↦ ?_
      rw [UpperDensitySpace.mk_finsetSup]
    refine ⟨e A₀, ⟨A₀, hAℰ, rfl⟩, ?_, ?_⟩
    · exact ((e.continuous.tendsto A₀).comp hTendstoA₀).congr hsup_eq
    · rw [UpperDensitySpace.isometryEquivSymmDiffSpace_apply,
        MeasureTheory.SymmDiffSpace.toField_ofField, upperDensitySetFun_apply,
        ← quotUpperDensity_mk]
      exact hA_lim

/-- Subtype companion to `ProbabilityTheory.isClosed_iff_tendsto_finsetSup_Icc`: a subset `E` of
the subspace `asymptoticDensityQuotient` ($\mathcal{D} / d$) is closed if and only if every
sequence in `E` whose ambient finite-join upper and lower density nets converge to a common limit
`L` has ambient finite-join net converging to `(A : SeparationQuotient UpperDensitySpace)` for some
`A ∈ E` with `quotUpperDensity A = L`. -/
theorem isClosed_subtype_asymptoticDensityQuotient_iff_tendsto_finsetSup_Icc
    {E : Set asymptoticDensityQuotient} :
    IsClosed E ↔
      ∀ (seq : ℕ → asymptoticDensityQuotient), (∀ i, seq i ∈ E) → ∀ L : ℝ,
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          quotUpperDensity ((Finset.Icc p.1.1 p.1.2).sup
            (fun k ↦ (seq k : SeparationQuotient UpperDensitySpace)))) atTop (𝓝 L) →
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          quotLowerDensity ((Finset.Icc p.1.1 p.1.2).sup
            (fun k ↦ (seq k : SeparationQuotient UpperDensitySpace)))) atTop (𝓝 L) →
        ∃ A ∈ E,
          Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
            (Finset.Icc p.1.1 p.1.2).sup
              (fun k ↦ (seq k : SeparationQuotient UpperDensitySpace)))
            atTop (𝓝 (A : SeparationQuotient UpperDensitySpace)) ∧
          quotUpperDensity (A : SeparationQuotient UpperDensitySpace) = L := by
  have hsub : ((↑) '' E : Set (SeparationQuotient UpperDensitySpace)) ⊆ asymptoticDensityQuotient :=
    Subtype.coe_image_subset asymptoticDensityQuotient E
  rw [isClosed_asymptoticDensityQuotient.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    isClosed_iff_tendsto_finsetSup_Icc hsub]
  refine ⟨fun h seq hseq L hU hL ↦ ?_, fun h seq' hseq' L hU hL ↦ ?_⟩
  · obtain ⟨_, ⟨A, hAE, rfl⟩, hTendsto, hlim⟩ := h (fun k ↦ (seq k).1)
      (fun k ↦ ⟨seq k, hseq k, rfl⟩) L hU hL
    exact ⟨A, hAE, hTendsto, hlim⟩
  · let seq : ℕ → asymptoticDensityQuotient := fun k ↦ ⟨seq' k, hsub (hseq' k)⟩
    have hseqE : ∀ i, seq i ∈ E := by
      intro i
      obtain ⟨x, hxE, hxi⟩ := hseq' i
      have heq : seq i = x := Subtype.ext hxi.symm
      rwa [heq]
    obtain ⟨A, hAE, hTendsto, hlim⟩ := h seq hseqE L hU hL
    exact ⟨A.1, ⟨A, hAE, rfl⟩, hTendsto, hlim⟩

/-! ### Part 3: Finite-meet dual characterization of closed subsets of $\mathcal{D} / d$ -/

/-- Directed finite-meet dual characterization of closed subsets of $\mathcal{D} / d$: a subset
$\mathcal{E} \subseteq \mathcal{D} / d$ is closed in `SeparationQuotient UpperDensitySpace` if and
only if for every sequence $(A_i)_{i \in \mathbb{N}}$ in $\mathcal{E}$ whose directed finite-meet
upper and lower density nets $\nu^+(\wedge_{k=i}^j A_k)$ and $\nu^-(\wedge_{k=i}^j A_k)$ converge
to a common limit $L$, the net $\wedge_{k=i}^j A_k$ converges to some $A \in \mathcal{E}$ with
$\nu^+(A) = L$. -/
theorem isClosed_iff_tendsto_finsetInf_Icc
    {ℰ : Set (SeparationQuotient UpperDensitySpace)} (hℰ : ℰ ⊆ asymptoticDensityQuotient) :
    IsClosed ℰ ↔
      ∀ (seq : ℕ → SeparationQuotient UpperDensitySpace), (∀ i, seq i ∈ ℰ) → ∀ L : ℝ,
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          quotUpperDensity ((Finset.Icc p.1.1 p.1.2).inf seq)) atTop (𝓝 L) →
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          quotLowerDensity ((Finset.Icc p.1.1 p.1.2).inf seq)) atTop (𝓝 L) →
        ∃ A ∈ ℰ,
          Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
            (Finset.Icc p.1.1 p.1.2).inf seq) atTop (𝓝 A) ∧
          quotUpperDensity A = L := by
  let ℰc : Set (SeparationQuotient UpperDensitySpace) := Compl.compl '' ℰ
  have hℰc : ℰc ⊆ asymptoticDensityQuotient := by
    rintro _ ⟨q, hq, rfl⟩
    exact compl_mem_asymptoticDensityQuotient_iff.mpr (hℰ hq)
  have hclosed_iff : IsClosed ℰ ↔ IsClosed ℰc := by
    have heq : ℰc = UpperDensitySpace.quotComplIsometryEquiv '' ℰ := by
      ext q
      simp [ℰc]
    rw [heq]
    let hce := UpperDensitySpace.quotComplIsometryEquiv.toHomeomorph.isClosedEmbedding
    exact hce.isClosed_iff_image_isClosed
  rw [hclosed_iff, isClosed_iff_tendsto_finsetSup_Icc hℰc]
  refine ⟨fun h seq hseq L hU hL ↦ ?_, fun h seqc hseqc L hU hL ↦ ?_⟩
  · let seqc : ℕ → SeparationQuotient UpperDensitySpace := fun k ↦ (seq k)ᶜ
    have hUc : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        quotUpperDensity ((Finset.Icc p.1.1 p.1.2).sup seqc)) atTop (𝓝 (1 - L)) := by
      refine (tendsto_const_nhds (x := (1 : ℝ)).sub hL).congr fun p ↦ ?_
      rw [← MeasureTheory.compl_finsetInf_Icc seq p.1.1 p.1.2, quotUpperDensity_compl]
    have hLc : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        quotLowerDensity ((Finset.Icc p.1.1 p.1.2).sup seqc)) atTop (𝓝 (1 - L)) := by
      refine (tendsto_const_nhds (x := (1 : ℝ)).sub hU).congr fun p ↦ ?_
      rw [← MeasureTheory.compl_finsetInf_Icc seq p.1.1 p.1.2, quotLowerDensity_compl]
    obtain ⟨_, ⟨A, hAE, rfl⟩, hTendsto, hlim⟩ :=
      h seqc (fun i ↦ ⟨seq i, hseq i, rfl⟩) (1 - L) hUc hLc
    refine ⟨A, hAE, ?_, ?_⟩
    · have hc := (UpperDensitySpace.quotComplIsometryEquiv.continuous.tendsto Aᶜ).comp hTendsto
      rw [UpperDensitySpace.quotComplIsometryEquiv_apply, compl_compl] at hc
      refine hc.congr fun p ↦ ?_
      change ((Finset.Icc p.1.1 p.1.2).sup seqc)ᶜ = (Finset.Icc p.1.1 p.1.2).inf seq
      rw [← MeasureTheory.compl_finsetInf_Icc seq p.1.1 p.1.2, compl_compl]
    · have hA_eq : quotLowerDensity A = quotUpperDensity A :=
        mem_asymptoticDensityQuotient_iff_lower_eq_upper.mp (hℰ hAE)
      rw [quotUpperDensity_compl, hA_eq] at hlim
      linarith
  · let seq : ℕ → SeparationQuotient UpperDensitySpace := fun k ↦ (seqc k)ᶜ
    have hseq : ∀ i, seq i ∈ ℰ := by
      intro i
      obtain ⟨q, hq, hqi⟩ := hseqc i
      simpa [seq, ← hqi] using hq
    have hU' : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        quotUpperDensity ((Finset.Icc p.1.1 p.1.2).inf seq)) atTop (𝓝 (1 - L)) := by
      refine (tendsto_const_nhds (x := (1 : ℝ)).sub hL).congr fun p ↦ ?_
      rw [← MeasureTheory.compl_finsetSup_Icc seqc p.1.1 p.1.2, quotUpperDensity_compl]
    have hL' : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        quotLowerDensity ((Finset.Icc p.1.1 p.1.2).inf seq)) atTop (𝓝 (1 - L)) := by
      refine (tendsto_const_nhds (x := (1 : ℝ)).sub hU).congr fun p ↦ ?_
      rw [← MeasureTheory.compl_finsetSup_Icc seqc p.1.1 p.1.2, quotLowerDensity_compl]
    obtain ⟨A, hAE, hTendsto, hlim⟩ := h seq hseq (1 - L) hU' hL'
    refine ⟨Aᶜ, ⟨A, hAE, rfl⟩, ?_, ?_⟩
    · have hc := (UpperDensitySpace.quotComplIsometryEquiv.continuous.tendsto A).comp hTendsto
      rw [UpperDensitySpace.quotComplIsometryEquiv_apply] at hc
      refine hc.congr fun p ↦ ?_
      change ((Finset.Icc p.1.1 p.1.2).inf seq)ᶜ = (Finset.Icc p.1.1 p.1.2).sup seqc
      rw [← MeasureTheory.compl_finsetSup_Icc seqc p.1.1 p.1.2, compl_compl]
    · have hA_eq : quotLowerDensity A = quotUpperDensity A :=
        mem_asymptoticDensityQuotient_iff_lower_eq_upper.mp (hℰ hAE)
      rw [quotUpperDensity_compl, hA_eq, hlim]
      ring

/-- Subtype companion to `ProbabilityTheory.isClosed_iff_tendsto_finsetInf_Icc`: a subset `E` of
`asymptoticDensityQuotient` ($\mathcal{D} / d$) is closed if and only if every sequence in `E`
whose ambient finite-meet upper and lower density nets converge to a common limit `L` has ambient
finite-meet net converging to `(A : SeparationQuotient UpperDensitySpace)` for some `A ∈ E` with
`quotUpperDensity A = L`. -/
theorem isClosed_subtype_asymptoticDensityQuotient_iff_tendsto_finsetInf_Icc
    {E : Set asymptoticDensityQuotient} :
    IsClosed E ↔
      ∀ (seq : ℕ → asymptoticDensityQuotient), (∀ i, seq i ∈ E) → ∀ L : ℝ,
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          quotUpperDensity ((Finset.Icc p.1.1 p.1.2).inf
            (fun k ↦ (seq k : SeparationQuotient UpperDensitySpace)))) atTop (𝓝 L) →
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          quotLowerDensity ((Finset.Icc p.1.1 p.1.2).inf
            (fun k ↦ (seq k : SeparationQuotient UpperDensitySpace)))) atTop (𝓝 L) →
        ∃ A ∈ E,
          Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
            (Finset.Icc p.1.1 p.1.2).inf
              (fun k ↦ (seq k : SeparationQuotient UpperDensitySpace)))
            atTop (𝓝 (A : SeparationQuotient UpperDensitySpace)) ∧
          quotUpperDensity (A : SeparationQuotient UpperDensitySpace) = L := by
  have hsub : ((↑) '' E : Set (SeparationQuotient UpperDensitySpace)) ⊆ asymptoticDensityQuotient :=
    Subtype.coe_image_subset asymptoticDensityQuotient E
  rw [isClosed_asymptoticDensityQuotient.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    isClosed_iff_tendsto_finsetInf_Icc hsub]
  refine ⟨fun h seq hseq L hU hL ↦ ?_, fun h seq' hseq' L hU hL ↦ ?_⟩
  · obtain ⟨_, ⟨A, hAE, rfl⟩, hTendsto, hlim⟩ := h (fun k ↦ (seq k).1)
      (fun k ↦ ⟨seq k, hseq k, rfl⟩) L hU hL
    exact ⟨A, hAE, hTendsto, hlim⟩
  · let seq : ℕ → asymptoticDensityQuotient := fun k ↦ ⟨seq' k, hsub (hseq' k)⟩
    have hseqE : ∀ i, seq i ∈ E := by
      intro i
      obtain ⟨x, hxE, hxi⟩ := hseq' i
      have heq : seq i = x := Subtype.ext hxi.symm
      rwa [heq]
    obtain ⟨A, hAE, hTendsto, hlim⟩ := h seq hseqE L hU hL
    exact ⟨A.1, ⟨A, hAE, rfl⟩, hTendsto, hlim⟩

end JoinAndMeetCharacterizations

/-! ### Part 4: Equivalence with Mekler's AP0 for increasing sequences -/

section MeklerAP0Equivalence

private lemma finsetSup_Icc_of_monotone {α : Type*} [SemilatticeSup α] [OrderBot α]
    {q : ℕ → α} (hmono : Monotone q) {i j : ℕ} (hij : i ≤ j) :
    (Finset.Icc i j).sup q = q j := by
  refine le_antisymm (Finset.sup_le fun k hk ↦ hmono (Finset.mem_Icc.mp hk).2) ?_
  exact Finset.le_sup (f := q) (Finset.mem_Icc.mpr ⟨hij, le_rfl⟩)

private lemma tendsto_snd_orderedNatPair_atTop :
    Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦ p.1.2) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨⟨(N, N), le_rfl⟩, fun _ hp ↦ hp.2⟩

/-- For any subset $\mathcal{E} \subseteq \mathcal{D} / d$ and any monotone sequence
$(q_i)_{i \in \mathbb{N}}$ in $\mathcal{E}$, the directed finite-join net convergence condition at
$q$ is equivalent to Mekler's AP0 condition: the existence of $A \in \mathcal{E}$ such that
$q_i \le A$ for all $i$ and $\nu^+(q_i) \to \nu^+(A)$. -/
theorem tendsto_finsetSup_Icc_iff_ap0_of_monotone
    {ℰ : Set (SeparationQuotient UpperDensitySpace)} (hℰ : ℰ ⊆ asymptoticDensityQuotient)
    {q : ℕ → SeparationQuotient UpperDensitySpace} (hq : ∀ i, q i ∈ ℰ) (hmono : Monotone q) :
    (∀ L : ℝ,
      Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        quotUpperDensity ((Finset.Icc p.1.1 p.1.2).sup q)) atTop (𝓝 L) →
      Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        quotLowerDensity ((Finset.Icc p.1.1 p.1.2).sup q)) atTop (𝓝 L) →
      ∃ A ∈ ℰ,
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          (Finset.Icc p.1.1 p.1.2).sup q) atTop (𝓝 A) ∧
        quotUpperDensity A = L) ↔
    (∃ A ∈ ℰ,
      (∀ i, q i ≤ A) ∧
      Tendsto (fun i ↦ quotUpperDensity (q i)) atTop (𝓝 (quotUpperDensity A))) := by
  have hsup_eq : ∀ p : {p : ℕ × ℕ // p.1 ≤ p.2}, (Finset.Icc p.1.1 p.1.2).sup q = q p.1.2 :=
    fun p ↦ finsetSup_Icc_of_monotone hmono p.2
  have hlow_eq : ∀ j : ℕ, quotLowerDensity (q j) = quotUpperDensity (q j) := fun j ↦
    mem_asymptoticDensityQuotient_iff_lower_eq_upper.mp (hℰ (hq j))
  refine ⟨fun hnet ↦ ?_, fun ⟨A, hAℰ, hle, hd_tendsto⟩ L hU _ ↦ ?_⟩
  · let d : ℕ → ℝ := fun j ↦ quotUpperDensity (q j)
    have hd_mono : Monotone d := quotUpperDensity_mono.comp hmono
    have hd_bdd : BddAbove (Set.range d) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact quotUpperDensity_le_one (q j)⟩
    let L₀ : ℝ := ⨆ j, d j
    have hd_tendsto : Tendsto d atTop (𝓝 L₀) := tendsto_atTop_ciSup hd_mono hd_bdd
    have hU : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        quotUpperDensity ((Finset.Icc p.1.1 p.1.2).sup q)) atTop (𝓝 L₀) := by
      refine (hd_tendsto.comp tendsto_snd_orderedNatPair_atTop).congr fun p ↦ ?_
      dsimp only [Function.comp_apply, d]
      rw [hsup_eq p]
    have hL : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        quotLowerDensity ((Finset.Icc p.1.1 p.1.2).sup q)) atTop (𝓝 L₀) := by
      refine hU.congr fun p ↦ ?_
      rw [hsup_eq p, hlow_eq p.1.2]
    obtain ⟨A, hAℰ, hTendstoNet, hAL₀⟩ := hnet L₀ hU hL
    have hq_tendsto : Tendsto q atTop (𝓝 A) := by
      refine (hTendstoNet.comp MeasureTheory.tendsto_diag_orderedNatPair_atTop).congr fun i ↦ ?_
      dsimp only [Function.comp_apply]
      exact finsetSup_Icc_of_monotone hmono le_rfl
    refine ⟨A, hAℰ, fun i ↦ ?_, hAL₀ ▸ hd_tendsto⟩
    rw [le_iff_quotUpperDensity_sdiff_eq_zero]
    refine le_antisymm ?_ (quotUpperDensity_nonneg (q i \ A))
    have hdist0 : Tendsto (fun j ↦ dist (q j) A) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hq_tendsto
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hdist0
      (eventually_atTop.mpr ⟨i, fun j hij ↦ ?_⟩)
    dsimp only
    rw [dist_eq_quotUpperDensity_symmDiff]
    exact quotUpperDensity_mono
      ((sdiff_le_sdiff_right (hmono hij)).trans (le_sup_left.trans_eq (symmDiff_def _ _).symm))
  · have hq_tendsto : Tendsto q atTop (𝓝 A) := by
      refine tendsto_iff_dist_tendsto_zero.mpr ?_
      have hdiff_zero : Tendsto (fun j ↦ quotUpperDensity A - quotUpperDensity (q j))
          atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := quotUpperDensity A)).sub hd_tendsto
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ ?_) hdiff_zero
      calc dist (q j) A
          = quotUpperDensity (q j ∆ A) := dist_eq_quotUpperDensity_symmDiff (q j) A
        _ = quotUpperDensity (A \ q j) := by rw [symmDiff_of_le (hle j)]
        _ ≤ quotUpperDensity A - quotLowerDensity (q j) := quotUpperDensity_sdiff_le (hle j)
        _ = quotUpperDensity A - quotUpperDensity (q j) := by rw [hlow_eq j]
    have hTendstoNet : Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        (Finset.Icc p.1.1 p.1.2).sup q) atTop (𝓝 A) := by
      refine (hq_tendsto.comp tendsto_snd_orderedNatPair_atTop).congr fun p ↦ ?_
      dsimp only [Function.comp_apply]
      exact (hsup_eq p).symm
    have hd_L : Tendsto (fun i ↦ quotUpperDensity (q i)) atTop (𝓝 L) := by
      refine (hU.comp MeasureTheory.tendsto_diag_orderedNatPair_atTop).congr fun i ↦ ?_
      dsimp only [Function.comp_apply]
      rw [finsetSup_Icc_of_monotone hmono le_rfl]
    exact ⟨A, hAℰ, hTendstoNet, tendsto_nhds_unique hd_tendsto hd_L⟩

/-- Specialization of `ProbabilityTheory.tendsto_finsetSup_Icc_iff_ap0_of_monotone` to
$\mathcal{E} = \mathcal{D} / d$: for any monotone sequence $(q_i)_{i \in \mathbb{N}}$ in
`asymptoticDensityQuotient`, the directed finite-join net convergence condition is equivalent to
Mekler's AP0 condition on $\mathcal{D} / d$. -/
theorem tendsto_finsetSup_Icc_asymptoticDensityQuotient_iff_ap0_of_monotone
    {q : ℕ → SeparationQuotient UpperDensitySpace}
    (hq : ∀ i, q i ∈ asymptoticDensityQuotient) (hmono : Monotone q) :
    (∀ L : ℝ,
      Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        quotUpperDensity ((Finset.Icc p.1.1 p.1.2).sup q)) atTop (𝓝 L) →
      Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        quotLowerDensity ((Finset.Icc p.1.1 p.1.2).sup q)) atTop (𝓝 L) →
      ∃ A ∈ asymptoticDensityQuotient,
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          (Finset.Icc p.1.1 p.1.2).sup q) atTop (𝓝 A) ∧
        quotUpperDensity A = L) ↔
    (∃ A ∈ asymptoticDensityQuotient,
      (∀ i, q i ≤ A) ∧
      Tendsto (fun i ↦ quotUpperDensity (q i)) atTop (𝓝 (quotUpperDensity A))) :=
  tendsto_finsetSup_Icc_iff_ap0_of_monotone Subset.rfl hq hmono

end MeklerAP0Equivalence

/-! ### Part 5: Closed subsets of $\mathcal{D}$ as preimages under $A \mapsto [A]$ -/

section PreimageClosedSubsets

/-- Restricted quotient map $A \mapsto [A]$ from the subtype
`UpperDensitySpace.asymptoticDensitySet` ($\mathcal{D}$) onto `asymptoticDensityQuotient`
($\mathcal{D} / d$). -/
noncomputable def asymptoticDensityQuotientMk
    (A : UpperDensitySpace.asymptoticDensitySet) : asymptoticDensityQuotient :=
  ⟨SeparationQuotient.mk A.1, ⟨A.1, A.2, rfl⟩⟩

/-- Unfolding formula for `ProbabilityTheory.asymptoticDensityQuotientMk`. -/
lemma asymptoticDensityQuotientMk_def :
    asymptoticDensityQuotientMk = fun A ↦ ⟨SeparationQuotient.mk A.1, ⟨A.1, A.2, rfl⟩⟩ := rfl

/-- Evaluation formula for `ProbabilityTheory.asymptoticDensityQuotientMk`. -/
lemma asymptoticDensityQuotientMk_apply (A : UpperDensitySpace.asymptoticDensitySet) :
    asymptoticDensityQuotientMk A = ⟨SeparationQuotient.mk A.1, ⟨A.1, A.2, rfl⟩⟩ := rfl

/-- Coercion of `asymptoticDensityQuotientMk A` to `SeparationQuotient UpperDensitySpace` is
`SeparationQuotient.mk A`. -/
@[simp, grind =]
theorem coe_asymptoticDensityQuotientMk (A : UpperDensitySpace.asymptoticDensitySet) :
    (asymptoticDensityQuotientMk A : SeparationQuotient UpperDensitySpace) =
      SeparationQuotient.mk (A : UpperDensitySpace) := rfl

/-- `asymptoticDensityQuotientMk` preserves pseudometric distances. -/
@[simp, grind =]
theorem dist_asymptoticDensityQuotientMk (A B : UpperDensitySpace.asymptoticDensitySet) :
    dist (asymptoticDensityQuotientMk A) (asymptoticDensityQuotientMk B) = dist A B :=
  SeparationQuotient.dist_mk A.1 B.1

/-- `asymptoticDensityQuotientMk` is an isometry from $\mathcal{D}$ to $\mathcal{D} / d$. -/
theorem isometry_asymptoticDensityQuotientMk : Isometry asymptoticDensityQuotientMk :=
  Isometry.of_dist_eq dist_asymptoticDensityQuotientMk

/-- `asymptoticDensityQuotientMk` induces the subspace topology on $\mathcal{D}$ from
$\mathcal{D} / d$. -/
theorem isInducing_asymptoticDensityQuotientMk :
    Topology.IsInducing asymptoticDensityQuotientMk :=
  isometry_asymptoticDensityQuotientMk.isUniformInducing.isInducing

/-- `asymptoticDensityQuotientMk` is continuous. -/
theorem continuous_asymptoticDensityQuotientMk : Continuous asymptoticDensityQuotientMk :=
  isometry_asymptoticDensityQuotientMk.continuous

/-- `asymptoticDensityQuotientMk` is surjective onto $\mathcal{D} / d$. -/
theorem surjective_asymptoticDensityQuotientMk : Function.Surjective asymptoticDensityQuotientMk :=
  fun q ↦ by
    obtain ⟨A, hA, hAq⟩ := q.2
    exact ⟨⟨A, hA⟩, Subtype.ext hAq⟩

/-- A subset `S` of the subspace `UpperDensitySpace.asymptoticDensitySet` ($\mathcal{D}$) is closed
if and only if it is the preimage under `asymptoticDensityQuotientMk` of some closed subset `E` of
`asymptoticDensityQuotient` ($\mathcal{D} / d$). -/
theorem isClosed_asymptoticDensitySet_subtype_iff_exists_isClosed_preimage
    {S : Set UpperDensitySpace.asymptoticDensitySet} :
    IsClosed S ↔
      ∃ E : Set asymptoticDensityQuotient, IsClosed E ∧ S = asymptoticDensityQuotientMk ⁻¹' E := by
  rw [isInducing_asymptoticDensityQuotientMk.isClosed_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm

/-- `asymptoticDensityQuotientMk` is a closed map from $\mathcal{D}$ onto $\mathcal{D} / d$. -/
theorem isClosedMap_asymptoticDensityQuotientMk : IsClosedMap asymptoticDensityQuotientMk := by
  intro S hS
  obtain ⟨E, hE, rfl⟩ := isClosed_asymptoticDensitySet_subtype_iff_exists_isClosed_preimage.mp hS
  rwa [Set.image_preimage_eq E surjective_asymptoticDensityQuotientMk]

namespace UpperDensitySpace

/-- Ambient-subset form of the preimage characterization of closed subsets of $\mathcal{D}$: a
subset $\mathcal{S} \subseteq \mathcal{D}$ in `UpperDensitySpace` is closed if and only if
$\mathcal{S} = \mathrm{mk}^{-1}(\mathcal{E})$ for some closed subset
$\mathcal{E} \subseteq \mathcal{D} / d$. -/
theorem isClosed_subset_asymptoticDensitySet_iff_exists_isClosed_preimage
    {𝒮 : Set UpperDensitySpace} (h𝒮 : 𝒮 ⊆ UpperDensitySpace.asymptoticDensitySet) :
    IsClosed 𝒮 ↔
      ∃ ℰ ⊆ asymptoticDensityQuotient, IsClosed ℰ ∧ 𝒮 = SeparationQuotient.mk ⁻¹' ℰ := by
  refine ⟨fun hclosed ↦ ?_, fun ⟨ℰ, _, hℰ_closed, hℰ_eq⟩ ↦ ?_⟩
  · refine ⟨SeparationQuotient.mk '' 𝒮, ?_, SeparationQuotient.isClosedMap_mk 𝒮 hclosed,
      (SeparationQuotient.preimage_image_mk_closed hclosed).symm⟩
    rw [asymptoticDensityQuotient_def]
    exact Set.image_mono h𝒮
  · rw [hℰ_eq]
    exact hℰ_closed.preimage SeparationQuotient.continuous_mk

/-- The singleton `{⊥}` in `UpperDensitySpace` is contained in
`UpperDensitySpace.asymptoticDensitySet`. -/
theorem singleton_bot_subset_asymptoticDensitySet :
    ({⊥} : Set UpperDensitySpace) ⊆ UpperDensitySpace.asymptoticDensitySet :=
  Set.singleton_subset_iff.mpr bot_mem_asymptoticDensitySet

/-- The singleton `{⊥}` is a complete subspace of `UpperDensitySpace`. -/
instance instCompleteSpaceSingletonBot : CompleteSpace ({⊥} : Set UpperDensitySpace) :=
  Metric.complete_of_cauchySeq_tendsto fun u _ ↦
    ⟨⟨⊥, rfl⟩, tendsto_const_nhds.congr fun n ↦
      (Subtype.ext (Set.mem_singleton_iff.mp (u n).2)).symm⟩

/-- Non-Hausdorffness sharpness witness on `UpperDensitySpace`: the singleton `{⊥}` is not closed
because the finite nonempty set `{0}` lies at upper-density distance `0` from `⊥`. -/
theorem not_isClosed_singleton_bot : ¬ IsClosed ({⊥} : Set UpperDensitySpace) := by
  intro hclosed
  let z : UpperDensitySpace := ofSet {0}
  have hz_dist : dist ⊥ z = 0 := by
    rw [dist_comm]
    refine dist_eq_zero_of_symmDiff_finite ?_
    have hset : z.toSet ∆ (⊥ : UpperDensitySpace).toSet = {0} := by
      simp [z]
    rw [hset]
    exact Set.finite_singleton 0
  have htendsto : Tendsto (fun _ : ℕ ↦ (⊥ : UpperDensitySpace)) atTop (𝓝 z) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simp [hz_dist])
  have hz_mem : z ∈ ({⊥} : Set UpperDensitySpace) :=
    hclosed.mem_of_tendsto htendsto (Eventually.of_forall fun _ ↦ Set.mem_singleton ⊥)
  have hz_eq : z = ⊥ := Set.mem_singleton_iff.mp hz_mem
  have hmem0 : (0 : ℕ) ∈ (⊥ : UpperDensitySpace).toSet := by
    rw [← hz_eq]
    exact Set.mem_singleton 0
  simp at hmem0

/-- Combined sharpness witness for passing to the Hausdorff quotient $\mathcal{D} / d$: `{⊥}` is a
subset of $\mathcal{D}$ that is complete in $(\mathcal{P}(\mathbb{N}), d)$ yet not closed. -/
theorem completeSpace_and_not_isClosed_singleton_bot :
    ({⊥} : Set UpperDensitySpace) ⊆ UpperDensitySpace.asymptoticDensitySet ∧
      CompleteSpace ({⊥} : Set UpperDensitySpace) ∧
      ¬ IsClosed ({⊥} : Set UpperDensitySpace) :=
  ⟨singleton_bot_subset_asymptoticDensitySet, inferInstance, not_isClosed_singleton_bot⟩

end UpperDensitySpace

end PreimageClosedSubsets

/-! ### Part 6: Non-degenerate intended-domain witnesses in $\mathcal{D} / d$ -/

section DyadicEvenWitnesses

private lemma hasAsymptoticDensity_sdiff_of_subset {A B : Set ℕ} {dA dB : ℝ} (hBA : B ⊆ A)
    (hA : HasAsymptoticDensity A dA) (hB : HasAsymptoticDensity B dB) :
    HasAsymptoticDensity (A \ B) (dA - dB) := by
  rw [hasAsymptoticDensity_iff] at hA hB ⊢
  refine (hA.sub hB).congr fun n ↦ ?_
  have hunion := natInitialDensity_union_disjoint (B₁ := A \ B) (B₂ := B)
    disjoint_sdiff_self_left n
  rw [Set.sdiff_union_of_subset hBA] at hunion
  linarith

private lemma mod_two_pow_subset_even (k : ℕ) :
    {n : ℕ | n % 2 ^ (k + 2) = 0} ⊆ {n : ℕ | n % 2 = 0} := by
  intro n hn
  rw [Set.mem_ofPred_eq] at hn ⊢
  have hdvd : 2 ∣ 2 ^ (k + 2) := dvd_pow_self 2 (by omega)
  exact Nat.dvd_iff_mod_eq_zero.mp (hdvd.trans (Nat.dvd_iff_mod_eq_zero.mpr hn))

private lemma hasAsymptoticDensity_mod_two_pow (k : ℕ) :
    HasAsymptoticDensity {n : ℕ | n % 2 ^ (k + 2) = 0} ((1 / 2 : ℝ) ^ (k + 2)) := by
  have hne : 2 ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) (by decide)
  have hmod := hasAsymptoticDensity_mod hne 0
  have hval : (1 : ℝ) / ((2 ^ (k + 2) : ℕ) : ℝ) = (1 / 2 : ℝ) ^ (k + 2) := by
    push_cast
    rw [one_div, one_div, ← inv_pow]
  simpa [Nat.zero_mod, hval] using hmod

/-- The $k$-th dyadic-truncated even set
$\{n \in \mathbb{N} \mid 2 \mid n \text{ and } 2^{k+2} \nmid n\}$. -/
def dyadicEvenTruncSet (k : ℕ) : Set ℕ :=
  {n : ℕ | n % 2 = 0} \ {n : ℕ | n % 2 ^ (k + 2) = 0}

/-- Unfolding formula for `ProbabilityTheory.dyadicEvenTruncSet`. -/
lemma dyadicEvenTruncSet_def (k : ℕ) :
    dyadicEvenTruncSet k = {n : ℕ | n % 2 = 0} \ {n : ℕ | n % 2 ^ (k + 2) = 0} := rfl

/-- Membership criterion for `ProbabilityTheory.dyadicEvenTruncSet`. -/
@[simp, grind =]
lemma mem_dyadicEvenTruncSet_iff {k n : ℕ} :
    n ∈ dyadicEvenTruncSet k ↔ n % 2 = 0 ∧ n % 2 ^ (k + 2) ≠ 0 := Iff.rfl

/-- `dyadicEvenTruncSet k` has asymptotic natural density $1 / 2 - 2^{-(k+2)}$. -/
theorem hasAsymptoticDensity_dyadicEvenTruncSet (k : ℕ) :
    HasAsymptoticDensity (dyadicEvenTruncSet k) (1 / 2 - (1 / 2 : ℝ) ^ (k + 2)) := by
  rw [dyadicEvenTruncSet_def]
  have hev : HasAsymptoticDensity {n : ℕ | n % 2 = 0} (1 / 2) := by
    simpa using hasAsymptoticDensity_mod (by decide : 2 ≠ 0) 0
  exact hasAsymptoticDensity_sdiff_of_subset (mod_two_pow_subset_even k) hev
    (hasAsymptoticDensity_mod_two_pow k)

/-- `dyadicEvenTruncSet` is monotone under set inclusion. -/
theorem monotone_dyadicEvenTruncSet : Monotone dyadicEvenTruncSet := by
  intro j k hjk n hn
  rw [mem_dyadicEvenTruncSet_iff] at hn ⊢
  refine ⟨hn.1, fun hmod ↦ hn.2 ?_⟩
  have hdvd : 2 ^ (j + 2) ∣ 2 ^ (k + 2) := Nat.pow_dvd_pow 2 (by omega)
  exact Nat.dvd_iff_mod_eq_zero.mp (hdvd.trans (Nat.dvd_iff_mod_eq_zero.mpr hmod))

/-- Quotient class of `dyadicEvenTruncSet k` in `SeparationQuotient UpperDensitySpace`. -/
noncomputable def dyadicEvenTruncQuot (k : ℕ) : SeparationQuotient UpperDensitySpace :=
  SeparationQuotient.mk (UpperDensitySpace.ofSet (dyadicEvenTruncSet k))

/-- Unfolding formula for `ProbabilityTheory.dyadicEvenTruncQuot`. -/
lemma dyadicEvenTruncQuot_def (k : ℕ) :
    dyadicEvenTruncQuot k =
      SeparationQuotient.mk (UpperDensitySpace.ofSet (dyadicEvenTruncSet k)) := rfl

/-- Quotient class of the even natural numbers `{n : ℕ | Even n}` in
`SeparationQuotient UpperDensitySpace`. -/
noncomputable def evenQuot : SeparationQuotient UpperDensitySpace :=
  SeparationQuotient.mk (UpperDensitySpace.ofSet {n : ℕ | Even n})

/-- Unfolding formula for `ProbabilityTheory.evenQuot`. -/
lemma evenQuot_def :
    evenQuot = SeparationQuotient.mk (UpperDensitySpace.ofSet {n : ℕ | Even n}) := rfl

/-- Every `dyadicEvenTruncQuot k` belongs to $\mathcal{D} / d$. -/
theorem dyadicEvenTruncQuot_mem_asymptoticDensityQuotient (k : ℕ) :
    dyadicEvenTruncQuot k ∈ asymptoticDensityQuotient := by
  rw [dyadicEvenTruncQuot_def, mk_mem_asymptoticDensityQuotient_iff,
    UpperDensitySpace.ofSet_mem_asymptoticDensitySet_iff]
  exact (hasAsymptoticDensity_dyadicEvenTruncSet k).mem_asymptoticDensitySet

/-- Upper density of `dyadicEvenTruncQuot k` equals $1 / 2 - 2^{-(k+2)}$. -/
@[simp, grind =]
theorem quotUpperDensity_dyadicEvenTruncQuot (k : ℕ) :
    quotUpperDensity (dyadicEvenTruncQuot k) = 1 / 2 - (1 / 2 : ℝ) ^ (k + 2) := by
  rw [dyadicEvenTruncQuot_def, quotUpperDensity_mk]
  exact (hasAsymptoticDensity_dyadicEvenTruncSet k).upperNaturalDensity_eq

/-- Lower density of `dyadicEvenTruncQuot k` equals $1 / 2 - 2^{-(k+2)}$. -/
@[simp, grind =]
theorem quotLowerDensity_dyadicEvenTruncQuot (k : ℕ) :
    quotLowerDensity (dyadicEvenTruncQuot k) = 1 / 2 - (1 / 2 : ℝ) ^ (k + 2) := by
  rw [dyadicEvenTruncQuot_def, quotLowerDensity_mk]
  exact (hasAsymptoticDensity_dyadicEvenTruncSet k).lowerAsymptoticDensity_eq

/-- `evenQuot` belongs to $\mathcal{D} / d$. -/
theorem evenQuot_mem_asymptoticDensityQuotient : evenQuot ∈ asymptoticDensityQuotient := by
  rw [evenQuot_def, mk_mem_asymptoticDensityQuotient_iff,
    UpperDensitySpace.ofSet_mem_asymptoticDensitySet_iff]
  exact hasAsymptoticDensity_even.mem_asymptoticDensitySet

/-- Upper density of `evenQuot` equals $1 / 2$. -/
@[simp, grind =]
theorem quotUpperDensity_evenQuot : quotUpperDensity evenQuot = 1 / 2 := by
  rw [evenQuot_def, quotUpperDensity_mk]
  exact hasAsymptoticDensity_even.upperNaturalDensity_eq

/-- Lower density of `evenQuot` equals $1 / 2$. -/
@[simp, grind =]
theorem quotLowerDensity_evenQuot : quotLowerDensity evenQuot = 1 / 2 := by
  rw [evenQuot_def, quotLowerDensity_mk]
  exact hasAsymptoticDensity_even.lowerAsymptoticDensity_eq

/-- The sequence `dyadicEvenTruncQuot` is strictly increasing in the Boolean partial order on
`SeparationQuotient UpperDensitySpace`. -/
theorem strictMono_dyadicEvenTruncQuot : StrictMono dyadicEvenTruncQuot := by
  intro j k hjk
  have hle : dyadicEvenTruncQuot j ≤ dyadicEvenTruncQuot k := by
    rw [dyadicEvenTruncQuot_def, dyadicEvenTruncQuot_def]
    exact OrderHomClass.mono UpperDensitySpace.mkBoundedLatticeHom
      (UpperDensitySpace.ofSet_le_ofSet.mpr (monotone_dyadicEvenTruncSet hjk.le))
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hdens := congrArg quotUpperDensity heq
  rw [quotUpperDensity_dyadicEvenTruncQuot, quotUpperDensity_dyadicEvenTruncQuot] at hdens
  have hpow : (1 / 2 : ℝ) ^ (k + 2) < (1 / 2 : ℝ) ^ (j + 2) :=
    pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)
  linarith

/-- The sequence `dyadicEvenTruncQuot` converges in `SeparationQuotient UpperDensitySpace` to
`evenQuot`. -/
theorem tendsto_dyadicEvenTruncQuot_atTop :
    Tendsto dyadicEvenTruncQuot atTop (𝓝 evenQuot) := by
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have hdist : ∀ k : ℕ, dist (dyadicEvenTruncQuot k) evenQuot = (1 / 2 : ℝ) ^ (k + 2) := fun k ↦ by
    rw [dyadicEvenTruncQuot_def, evenQuot_def, SeparationQuotient.dist_mk,
      UpperDensitySpace.dist_ofSet]
    have hsd : dyadicEvenTruncSet k ∆ {n : ℕ | Even n} = {n : ℕ | n % 2 ^ (k + 2) = 0} := by
      ext n
      simp only [Set.mem_symmDiff, mem_dyadicEvenTruncSet_iff, Set.mem_ofPred_eq, Nat.even_iff]
      by_cases hpow : n % 2 ^ (k + 2) = 0
      · have hev : n % 2 = 0 := mod_two_pow_subset_even k hpow
        simp [hpow, hev]
      · simp [hpow]
    rw [hsd]
    exact (hasAsymptoticDensity_mod_two_pow k).upperNaturalDensity_eq
  simp_rw [hdist]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
    (tendsto_add_atTop_nat 2)

/-- The directed finite-join net of `dyadicEvenTruncQuot` converges in
`SeparationQuotient UpperDensitySpace` to `evenQuot`. -/
theorem tendsto_finsetSup_Icc_dyadicEvenTruncQuot :
    Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
      (Finset.Icc p.1.1 p.1.2).sup dyadicEvenTruncQuot) atTop (𝓝 evenQuot) := by
  refine (tendsto_dyadicEvenTruncQuot_atTop.comp tendsto_snd_orderedNatPair_atTop).congr fun p ↦ ?_
  dsimp only [Function.comp_apply]
  exact (finsetSup_Icc_of_monotone strictMono_dyadicEvenTruncQuot.monotone p.2).symm

/-- The directed finite-join upper-density net of `dyadicEvenTruncQuot` converges to the interior
limit $1 / 2 \in (0, 1)$. -/
theorem tendsto_quotUpperDensity_finsetSup_Icc_dyadicEvenTruncQuot :
    Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
      quotUpperDensity ((Finset.Icc p.1.1 p.1.2).sup dyadicEvenTruncQuot))
      atTop (𝓝 (1 / 2)) := by
  rw [← quotUpperDensity_evenQuot]
  exact (continuous_quotUpperDensity.tendsto evenQuot).comp
    tendsto_finsetSup_Icc_dyadicEvenTruncQuot

/-- The directed finite-join lower-density net of `dyadicEvenTruncQuot` converges to the interior
limit $1 / 2 \in (0, 1)$. -/
theorem tendsto_quotLowerDensity_finsetSup_Icc_dyadicEvenTruncQuot :
    Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
      quotLowerDensity ((Finset.Icc p.1.1 p.1.2).sup dyadicEvenTruncQuot))
      atTop (𝓝 (1 / 2)) := by
  rw [← quotLowerDensity_evenQuot]
  exact (continuous_quotLowerDensity.tendsto evenQuot).comp
    tendsto_finsetSup_Icc_dyadicEvenTruncQuot

/-- The range of `dyadicEvenTruncQuot` is contained in $\mathcal{D} / d$. -/
theorem range_dyadicEvenTruncQuot_subset_asymptoticDensityQuotient :
    Set.range dyadicEvenTruncQuot ⊆ asymptoticDensityQuotient := by
  rintro _ ⟨k, rfl⟩
  exact dyadicEvenTruncQuot_mem_asymptoticDensityQuotient k

/-- `evenQuot` does not belong to `Set.range dyadicEvenTruncQuot`. -/
theorem evenQuot_notMem_range_dyadicEvenTruncQuot :
    evenQuot ∉ Set.range dyadicEvenTruncQuot := by
  rintro ⟨k, hk⟩
  have hdens := congrArg quotUpperDensity hk
  rw [quotUpperDensity_dyadicEvenTruncQuot, quotUpperDensity_evenQuot] at hdens
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
  linarith

/-- Non-closed subset witness in $\mathcal{D} / d$: `Set.range dyadicEvenTruncQuot` is contained in
`asymptoticDensityQuotient` yet is not closed because its limit `evenQuot` lies outside the
range. -/
theorem not_isClosed_range_dyadicEvenTruncQuot :
    ¬ IsClosed (Set.range dyadicEvenTruncQuot) := fun hclosed ↦
  evenQuot_notMem_range_dyadicEvenTruncQuot <|
    hclosed.mem_of_tendsto tendsto_dyadicEvenTruncQuot_atTop
      (Eventually.of_forall fun k ↦ ⟨k, rfl⟩)

/-- `insert evenQuot (Set.range dyadicEvenTruncQuot)` is contained in $\mathcal{D} / d$. -/
theorem insert_evenQuot_range_dyadicEvenTruncQuot_subset :
    insert evenQuot (Set.range dyadicEvenTruncQuot) ⊆ asymptoticDensityQuotient :=
  Set.insert_subset evenQuot_mem_asymptoticDensityQuotient
    range_dyadicEvenTruncQuot_subset_asymptoticDensityQuotient

/-- `insert evenQuot (Set.range dyadicEvenTruncQuot)` is closed in
`SeparationQuotient UpperDensitySpace`. -/
theorem isClosed_insert_evenQuot_range_dyadicEvenTruncQuot :
    IsClosed (insert evenQuot (Set.range dyadicEvenTruncQuot)) :=
  tendsto_dyadicEvenTruncQuot_atTop.isCompact_insert_range.isClosed

/-- `insert evenQuot (Set.range dyadicEvenTruncQuot)` is infinite. -/
theorem infinite_insert_evenQuot_range_dyadicEvenTruncQuot :
    (insert evenQuot (Set.range dyadicEvenTruncQuot)).Infinite :=
  (Set.infinite_range_of_injective strictMono_dyadicEvenTruncQuot.injective).mono
    (Set.subset_insert _ _)

private lemma quotUpperDensity_mem_Icc_of_mem_insert_evenQuot_range
    {q : SeparationQuotient UpperDensitySpace}
    (hq : q ∈ insert evenQuot (Set.range dyadicEvenTruncQuot)) :
    quotUpperDensity q ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
  rcases hq with rfl | ⟨k, rfl⟩
  · rw [quotUpperDensity_evenQuot]
    exact ⟨by norm_num, le_rfl⟩
  · rw [quotUpperDensity_dyadicEvenTruncQuot]
    have hpow_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 2) := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    exact ⟨by norm_num at hpow_le; linarith, by linarith⟩

/-- `⊥` does not belong to `insert evenQuot (Set.range dyadicEvenTruncQuot)`. -/
theorem bot_notMem_insert_evenQuot_range_dyadicEvenTruncQuot :
    ⊥ ∉ insert evenQuot (Set.range dyadicEvenTruncQuot) := fun h ↦ by
  have hIcc := quotUpperDensity_mem_Icc_of_mem_insert_evenQuot_range h
  rw [quotUpperDensity_bot] at hIcc
  linarith [hIcc.1]

/-- `⊤` does not belong to `insert evenQuot (Set.range dyadicEvenTruncQuot)`. -/
theorem top_notMem_insert_evenQuot_range_dyadicEvenTruncQuot :
    ⊤ ∉ insert evenQuot (Set.range dyadicEvenTruncQuot) := fun h ↦ by
  have hIcc := quotUpperDensity_mem_Icc_of_mem_insert_evenQuot_range h
  rw [quotUpperDensity_top] at hIcc
  linarith [hIcc.2]

/-- Joint intended-domain witness in $\mathcal{D} / d$:
`insert evenQuot (Set.range dyadicEvenTruncQuot)` is an infinite proper closed subset of
`asymptoticDensityQuotient` avoiding `⊥` and `⊤`, on which the strictly increasing sequence
`dyadicEvenTruncQuot` satisfies the directed finite-join convergence hypotheses and conclusion with
interior limit $1 / 2 \in (0, 1)$. -/
theorem exists_infinite_isClosed_subset_asymptoticDensityQuotient_witness :
    let ℰ := insert evenQuot (Set.range dyadicEvenTruncQuot)
    ℰ ⊆ asymptoticDensityQuotient ∧
      IsClosed ℰ ∧
      ℰ.Infinite ∧
      ⊥ ∉ ℰ ∧
      ⊤ ∉ ℰ ∧
      StrictMono dyadicEvenTruncQuot ∧
      (∀ k, dyadicEvenTruncQuot k ∈ ℰ) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧
      Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        quotUpperDensity ((Finset.Icc p.1.1 p.1.2).sup dyadicEvenTruncQuot))
        atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
        quotLowerDensity ((Finset.Icc p.1.1 p.1.2).sup dyadicEvenTruncQuot))
        atTop (𝓝 (1 / 2)) ∧
      ∃ A ∈ ℰ,
        Tendsto (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} ↦
          (Finset.Icc p.1.1 p.1.2).sup dyadicEvenTruncQuot) atTop (𝓝 A) ∧
        quotUpperDensity A = 1 / 2 := by
  refine ⟨insert_evenQuot_range_dyadicEvenTruncQuot_subset,
    isClosed_insert_evenQuot_range_dyadicEvenTruncQuot,
    infinite_insert_evenQuot_range_dyadicEvenTruncQuot,
    bot_notMem_insert_evenQuot_range_dyadicEvenTruncQuot,
    top_notMem_insert_evenQuot_range_dyadicEvenTruncQuot,
    strictMono_dyadicEvenTruncQuot,
    fun k ↦ Set.mem_insert_of_mem _ ⟨k, rfl⟩,
    ⟨by norm_num, by norm_num⟩,
    tendsto_quotUpperDensity_finsetSup_Icc_dyadicEvenTruncQuot,
    tendsto_quotLowerDensity_finsetSup_Icc_dyadicEvenTruncQuot,
    evenQuot, Set.mem_insert _ _,
    tendsto_finsetSup_Icc_dyadicEvenTruncQuot,
    quotUpperDensity_evenQuot⟩

end DyadicEvenWitnesses

end ProbabilityTheory
