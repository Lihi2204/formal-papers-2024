module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, "Polynomials counting group
   colorings in graphs", arXiv:2409.12404, https://arxiv.org/abs/2409.12404, DOI:
   https://doi.org/10.1016/j.ejc.2026.104348. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import PaperLib.Order.Monotone.UnimodalSequence
public import Papers.arxiv_2409_12404.BrokenCycleTheorem
public import Papers.arxiv_2409_12404.DecompositionAndExamples

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coefficient Comparisons, Unimodality Conjecture, and Group Colorability

Section 5 (`\label{Sec4}`) of `arXiv:2409.12404` (`Houshan Fu`, *Polynomials counting group
colorings in graphs*) on top of `BrokenCycleTheorem` and `DecompositionAndExamples` under
standard Lean axioms.

## Main declarations

* Comparison of coefficients (`CoefficientComparison`, Theorem 5.1):
  `isNBCAlphaSpanning_of_le`, `nbcAlphaCount_le_of_le`, `nbcAlphaTotalCount_le_of_le`,
  `unsignedCoeff_le_of_le`, `unsignedCoeff_zero_le`.
* Positivity and sign alternation (`CoefficientPositivity`, Corollary 5.2):
  `unsignedCoeff_zero_pos_of_loopless`, `unsignedCoeff_pos_of_forall_loop_eq_one`,
  `signed_coeff_pos_of_forall_loop_eq_one`, `coeff_ne_zero_of_forall_loop_eq_one`,
  `unsignedCoeff_eq_zero_of_isLoopAt_eq_zero`, `cycleAssigningPoly_ne_zero_iff_forall_loop_eq_one`,
  `unsignedCoeff_zero_eq_one_of_forall_loop_eq_one`, `unsignedCoeff_zero_eq_one_of_ne_zero`,
  `tensionAssigningPoly_coeff_eq_cycleAssigningPoly_coeff`.
* Unimodality and log-concavity (`UnimodalityAndLogConcavity`, Conjecture 5.3):
  `unsignedCoeffSeq`, `CycleAssigningUnimodalConjecture`, `CycleAssigningLogConcaveConjecture`,
  `isUnimodalFin_unsignedCoeffSeq_of_isLogConcaveFin`,
  `cycleAssigningLogConcaveConjecture_imp_unimodal`, `unsignedCoeff_of_isTree`,
  `isLogConcaveFin_unsignedCoeffSeq_of_isTree`, `isUnimodalFin_unsignedCoeffSeq_of_isTree`,
  `isLogConcaveFin_unsignedCoeffSeq_of_isCycleSubgraph`,
  `isUnimodalFin_unsignedCoeffSeq_of_isCycleSubgraph`.
* Group colorability applications (`GroupColorabilityApplications`, Corollary 5.4):
  `isGroupColorable_iff_forall_groupColoringCount_pos`, `isGroupColorable_iff_forall_eval_pos`,
  `exists_card_le_isGroupColorable_of_loopless`, `isGroupColorable_of_admissible_subset`.

## Source correspondence

`Manuscript.tex` (`arXiv:2409.12404`, lines 867--916):
Theorem 5.1 (Comparison of Coefficients: `isNBCAlphaSpanning_of_le`, `nbcAlphaCount_le_of_le`,
`nbcAlphaTotalCount_le_of_le`, `unsignedCoeff_le_of_le`, `unsignedCoeff_zero_le`);
Corollary 5.2 (`unsignedCoeff_zero_pos_of_loopless`, `unsignedCoeff_pos_of_forall_loop_eq_one`,
`signed_coeff_pos_of_forall_loop_eq_one`, `unsignedCoeff_eq_zero_of_isLoopAt_eq_zero`,
`cycleAssigningPoly_ne_zero_iff_forall_loop_eq_one`, `unsignedCoeff_zero_eq_one_of_ne_zero`,
`tensionAssigningPoly_coeff_eq_cycleAssigningPoly_coeff`);
Conjecture 5.3 (`unsignedCoeffSeq`, `CycleAssigningUnimodalConjecture`,
`CycleAssigningLogConcaveConjecture`, `isUnimodalFin_unsignedCoeffSeq_of_isLogConcaveFin`,
`cycleAssigningLogConcaveConjecture_imp_unimodal`, tree and cycle special cases);
Corollary 5.4 (`isGroupColorable_iff_forall_groupColoringCount_pos`,
`isGroupColorable_iff_forall_eval_pos`, `exists_card_le_isGroupColorable_of_loopless`,
`isGroupColorable_of_admissible_subset`).
-/

public section

namespace Papers.arxiv_2409_12404

open Graph Set Polynomial Matroid
open scoped Graph BigOperators Matroid

universe u v w

/-! ### Comparison of Coefficients (Theorem 5.1) -/

section CoefficientComparison

variable {V : Type u} {E : Type v}

/-- **Monotonicity of NBC Spanning Subgraphs (`\label{Comparison}`)**: if `α C ≤ α' C` for every
cycle `C` of `G`, then every NBC `α`-compatible spanning subgraph of `G` is also an NBC
`α'`-compatible spanning subgraph. -/
theorem isNBCAlphaSpanning_of_le {G : Graph V E} [LinearOrder E] {α α' : Assigning G}
    (hle : ∀ C : CycleSubgraph G, α C ≤ α' C) {H : Graph V E}
    (hH : IsNBCAlphaSpanning G α H) : IsNBCAlphaSpanning G α' H := by
  have hF : H.IsForest := hH.isForest
  have hspan : H ≤s G := hH.isSpanningSubgraph
  rw [isNBCAlphaSpanning_iff] at hH ⊢
  refine ⟨isAlphaCompatibleSpanning_iff.mpr ⟨hspan, fun C hCH ↦ ?_⟩, fun B hB hBH ↦ ?_⟩
  · exact ((isEmpty_cycleSubgraph_of_isForest hF).false
      ⟨C.1, (IsCycleSubgraph.mono_of_le hspan.le hCH).mp C.2⟩).elim
  · rw [isBrokenAlphaCycle_iff] at hB
    obtain ⟨C, e_C, hα'C, hmax, hBeq⟩ := hB
    refine hH.2 B ((isBrokenAlphaCycle_iff G α B).mpr ⟨C, e_C, ?_, hmax, hBeq⟩) hBH
    exact Fin.ext (by have := hle C; rw [hα'C] at this; omega)

private lemma finite_set_isNBCAlphaSpanning {G : Graph V E} [Finite E(G)] [LinearOrder E]
    (α : Assigning G) :
    {H : Graph V E | IsNBCAlphaSpanning G α H}.Finite := by
  have _ : Finite {H : Graph V E | IsNBCAlphaSpanning G α H} :=
    Finite.of_injective
      (fun H : {H : Graph V E | IsNBCAlphaSpanning G α H} ↦
        (⟨H.1, (mem_ofPred.mp H.2).isAlphaCompatibleSpanning⟩ :
          {H : Graph V E // IsAlphaCompatibleSpanning G α H}))
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : {H : Graph V E //
        IsAlphaCompatibleSpanning G α H} ↦ x.1) h)
  exact Set.toFinite _

/-- Pointwise inequality `α ≤ α'` implies `nbcAlphaCount G α i ≤ nbcAlphaCount G α' i`. -/
theorem nbcAlphaCount_le_of_le {G : Graph V E} [Finite E(G)] [LinearOrder E]
    {α α' : Assigning G} (hle : ∀ C : CycleSubgraph G, α C ≤ α' C) (i : ℕ) :
    nbcAlphaCount G α i ≤ nbcAlphaCount G α' i := by
  rw [nbcAlphaCount_def, nbcAlphaCount_def]
  exact Set.ncard_le_ncard (fun _ ⟨hH, hi⟩ ↦ ⟨isNBCAlphaSpanning_of_le hle hH, hi⟩)
    ((finite_set_isNBCAlphaSpanning α').subset fun _ h ↦ h.1)

/-- Pointwise inequality `α ≤ α'` implies `nbcAlphaTotalCount G α ≤ nbcAlphaTotalCount G α'`. -/
theorem nbcAlphaTotalCount_le_of_le {G : Graph V E} [Finite E(G)] [LinearOrder E]
    {α α' : Assigning G} (hle : ∀ C : CycleSubgraph G, α C ≤ α' C) :
    nbcAlphaTotalCount G α ≤ nbcAlphaTotalCount G α' := by
  rw [nbcAlphaTotalCount_def, nbcAlphaTotalCount_def]
  exact Set.ncard_le_ncard (fun _ hH ↦ isNBCAlphaSpanning_of_le hle hH)
    (finite_set_isNBCAlphaSpanning α')

/-- **Comparison of Coefficients (Theorem 5.1, `\label{Comparison}`)**: if `α` and `α'` are
admissible assignings of `G` with `α C ≤ α' C` for every cycle `C`, then
`unsignedCoeff G α i ≤ unsignedCoeff G α' i` for all `i ≤ graphRank G`. -/
theorem unsignedCoeff_le_of_le {G : Graph V E} [Finite V(G)] [Finite E(G)]
    {α α' : Assigning G} (hα : IsAdmissible G α) (hα' : IsAdmissible G α')
    (hle : ∀ C : CycleSubgraph G, α C ≤ α' C) {i : ℕ} (hi : i ≤ graphRank G) :
    unsignedCoeff G α i ≤ unsignedCoeff G α' i := by
  classical
  let _ : LinearOrder E := linearOrderOfSTO WellOrderingRel
  rw [unsignedCoeff_eq_nbcAlphaCount G hα hi, unsignedCoeff_eq_nbcAlphaCount G hα' hi]
  exact nbcAlphaCount_le_of_le hle i

/-- **Comparison with Chromatic Polynomial Coefficients (Theorem 5.1, `\label{Comparison}`)**:
for any admissible assigning `α` of `G` and `i ≤ graphRank G`,
`unsignedCoeff G 0 i ≤ unsignedCoeff G α i`. -/
theorem unsignedCoeff_zero_le {G : Graph V E} [Finite V(G)] [Finite E(G)]
    {α : Assigning G} (hα : IsAdmissible G α) {i : ℕ} (hi : i ≤ graphRank G) :
    unsignedCoeff G 0 i ≤ unsignedCoeff G α i :=
  unsignedCoeff_le_of_le IsAdmissible.zero hα (fun _ ↦ Fin.zero_le _) hi

end CoefficientComparison

/-! ### Positivity and Sign Alternation of Coefficients (Corollary 5.2) -/

section CoefficientPositivity

variable {V : Type u} {E : Type v}

private lemma eq_restrict_edgeSet_of_isSpanningSubgraph {G H : Graph V E} (hHG : H ≤s G) :
    H = G.restrict E(H) :=
  (Compatible.of_le_le hHG.le restrict_le).ext (by simp [hHG.vertexSet_eq])
    (by rw [edgeSet_restrict, inter_eq_right.mpr hHG.le.edgeSet_mono])

private lemma exists_isNBCAlphaSpanning_zero_isBase {G : Graph V E} [Finite E(G)]
    [G.Loopless] [LinearOrder E] :
    ∃ B : Set E, G.cycleMatroid.IsBase B ∧ IsNBCAlphaSpanning G 0 (G.restrict B) := by
  classical
  have _ : Fintype E(G) := Fintype.ofFinite E(G)
  let iso := (Finset.univ : Finset E(G)).orderIsoOfFin Finset.card_univ
  let rankEdge (e : E(G)) : ℕ := (iso.symm ⟨e, Finset.mem_univ e⟩).1
  let imgOf (B : Finset E(G)) : Set E := Subtype.val '' (B : Set E(G))
  let bases : Finset (Finset E(G)) :=
    Finset.univ.filter fun B ↦ G.cycleMatroid.IsBase (imgOf B)
  have hbases : bases.Nonempty := by
    obtain ⟨T, hT⟩ := G.exists_isSpanningForest
    let B₀ : Finset E(G) :=
      ((Set.toFinite E(G)).subset hT.le.edgeSet_mono).toFinset.preimage Subtype.val
        Subtype.val_injective.injOn
    have himg : imgOf B₀ = E(T) := by
      ext e; simp only [imgOf, B₀, Set.mem_image, Finset.mem_coe, Finset.mem_preimage,
        Set.Finite.mem_toFinset]
      exact ⟨fun ⟨x, hx, hxe⟩ ↦ hxe ▸ hx, fun he ↦ ⟨⟨e, hT.le.edgeSet_mono he⟩, he, rfl⟩⟩
    refine ⟨B₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.cycleMatroid_isBase_iff.mpr
      ⟨himg ▸ hT.le.edgeSet_mono, ?_⟩⟩⟩
    rw [himg, ← eq_restrict_edgeSet_of_isSpanningSubgraph hT.isSpanningSubgraph]; exact hT
  let wt : Finset E(G) → ℕ := fun B ↦ ∑ e ∈ B, rankEdge e
  obtain ⟨B₀, hB₀_mem, hB₀_max⟩ := Finset.exists_max_image bases wt hbases
  have hB₀ : G.cycleMatroid.IsBase (imgOf B₀) := (Finset.mem_filter.mp hB₀_mem).2
  refine ⟨imgOf B₀, hB₀, ?_⟩
  have hS₀_sub : imgOf B₀ ⊆ E(G) := Subtype.coe_image_subset E(G) _
  have hF₀ : (G.restrict (imgOf B₀)).IsForest := (G.cycleMatroid_indep_iff.mp hB₀.indep).2
  have hspan₀ : G.restrict (imgOf B₀) ≤s G := G.restrict_isSpanningSubgraph (imgOf B₀)
  refine (isNBCAlphaSpanning_iff G 0 _).mpr ⟨isAlphaCompatibleSpanning_iff.mpr
    ⟨hspan₀, fun C hCH ↦ ((isEmpty_cycleSubgraph_of_isForest hF₀).false
      ⟨C.1, (IsCycleSubgraph.mono_of_le hspan₀.le hCH).mp C.2⟩).elim⟩, ?_⟩
  rintro B_cyc hB_cyc hB_le
  rw [isBrokenAlphaCycle_iff] at hB_cyc
  obtain ⟨C, e_C, -, hmax, rfl⟩ := hB_cyc
  have hCirc : G.cycleMatroid.IsCircuit E(C.1) := (isCycleSubgraph_iff_isCircuit.mp C.2).1
  have heC_mem : e_C ∈ E(C.1) := hmax.1
  have hnot_sing : E(C.1) ≠ {e_C} := fun hsing ↦ by
    obtain ⟨v, hv⟩ := G.cycleMatroid_isLoop_iff_exists_isLoopAt.mp
      (singleton_isCircuit.mp (hsing ▸ hCirc))
    exact G.not_isLoopAt e_C v hv
  obtain ⟨x, hxC, hxe⟩ : ∃ x ∈ E(C.1), x ≠ e_C := by
    by_contra hall; push Not at hall
    exact hnot_sing (Subset.antisymm (fun z hz ↦ mem_singleton_iff.mpr (hall z hz))
      (singleton_subset_iff.mpr heC_mem))
  have hx_lt : x < e_C := lt_of_le_of_ne (hmax.2 hxC) hxe
  have hB_sub : E(C.1) \ {e_C} ⊆ imgOf B₀ := by
    calc E(C.1) \ {e_C} = E(C.1.deleteEdges {e_C}) := (edgeSet_deleteEdges C.1 {e_C}).symm
      _ ⊆ E(G.restrict (imgOf B₀)) := hB_le.edgeSet_mono
      _ ⊆ imgOf B₀ := by rw [edgeSet_restrict]; exact inter_subset_right
  have hx_mem : x ∈ imgOf B₀ := hB_sub ⟨hxC, hxe⟩
  have heC_not : e_C ∉ imgOf B₀ := fun heC_in ↦ by
    have hC_sub : E(C.1) ⊆ imgOf B₀ := fun z hz ↦ by
      by_cases hze : z = e_C
      · exact hze ▸ heC_in
      · exact hB_sub ⟨hz, hze⟩
    exact (G.cycleMatroid.indep_iff_forall_subset_not_isCircuit.mp hB₀.indep) E(C.1) hC_sub hCirc
  let S₁ : Set E := insert e_C (imgOf B₀) \ {x}
  have hx_cl : x ∈ G.cycleMatroid.closure (insert e_C (imgOf B₀) \ {x}) := by
    refine G.cycleMatroid.closure_subset_closure (fun z hz ↦ ?_)
      (hCirc.mem_closure_sdiff_singleton_of_mem hxC)
    rcases hz with ⟨hzC, hzx⟩
    refine ⟨?_, hzx⟩
    by_cases hze : z = e_C
    · exact mem_insert_iff.mpr (Or.inl hze)
    · exact mem_insert_of_mem e_C (hB_sub ⟨hzC, hze⟩)
  have hS₁_base : G.cycleMatroid.IsBase S₁ :=
    hB₀.isBase_insert_sdiff_of_mem_closure hx_cl (mem_insert_of_mem e_C hx_mem)
  have heCG : e_C ∈ E(G) := C.2.le.edgeSet_mono heC_mem
  have hxG : x ∈ E(G) := hS₀_sub hx_mem
  have hxB₀ : ⟨x, hxG⟩ ∈ B₀ := by
    obtain ⟨y, hy, hyx⟩ := hx_mem; exact (Subtype.ext hyx : y = ⟨x, hxG⟩) ▸ hy
  have heCB₀ : ⟨e_C, heCG⟩ ∉ B₀ := fun h ↦ heC_not ⟨⟨e_C, heCG⟩, h, rfl⟩
  let B₁ : Finset E(G) := insert ⟨e_C, heCG⟩ (B₀.erase ⟨x, hxG⟩)
  have himg₁ : imgOf B₁ = S₁ := by
    ext z
    simp only [imgOf, B₁, S₁, Finset.coe_insert, Finset.coe_erase, Set.mem_image,
      Set.mem_insert_iff, Finset.mem_coe, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw | ⟨hwB₀, hne⟩, hzw⟩
      · exact ⟨Or.inl (hzw.symm.trans (congrArg Subtype.val hw)),
          fun hzx ↦ hxe (hzx.symm.trans (hzw.symm.trans (congrArg Subtype.val hw)))⟩
      · exact ⟨Or.inr ⟨w, hwB₀, hzw⟩, fun hzx ↦ hne (Subtype.ext (hzw.trans hzx))⟩
    · rintro ⟨hz | ⟨w, hwB₀, hzw⟩, hzx⟩
      · exact ⟨⟨e_C, heCG⟩, Or.inl rfl, hz.symm⟩
      · exact ⟨w, Or.inr ⟨hwB₀, fun hwx ↦ hzx (hzw.symm.trans (congrArg Subtype.val hwx))⟩, hzw⟩
  have hB₁_mem : B₁ ∈ bases := Finset.mem_filter.mpr ⟨Finset.mem_univ _, himg₁.symm ▸ hS₁_base⟩
  have heC_not_er : ⟨e_C, heCG⟩ ∉ B₀.erase ⟨x, hxG⟩ := fun h ↦ heCB₀ (Finset.mem_of_mem_erase h)
  have hwt_B₁ : wt B₁ = rankEdge ⟨e_C, heCG⟩ + wt (B₀.erase ⟨x, hxG⟩) :=
    Finset.sum_insert heC_not_er
  have hwt_B₀ : wt B₀ = rankEdge ⟨x, hxG⟩ + wt (B₀.erase ⟨x, hxG⟩) :=
    (Finset.add_sum_erase B₀ rankEdge hxB₀).symm
  have hlt_eqv : rankEdge ⟨x, hxG⟩ < rankEdge ⟨e_C, heCG⟩ :=
    iso.symm.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (Subtype.mk_lt_mk.mpr hx_lt))
  have hle_wt := hB₀_max B₁ hB₁_mem
  omega

/-- **Loopless Positivity**: for any finite loopless multigraph `G` and `i ≤ graphRank G`,
the `i`-th unsigned chromatic polynomial coefficient `unsignedCoeff G 0 i` is positive. -/
theorem unsignedCoeff_zero_pos_of_loopless {G : Graph V E} [Finite V(G)] [Finite E(G)]
    [G.Loopless] {i : ℕ} (hi : i ≤ graphRank G) : 0 < unsignedCoeff G 0 i := by
  classical
  let _ : LinearOrder E := linearOrderOfSTO WellOrderingRel
  rw [unsignedCoeff_eq_nbcAlphaCount G IsAdmissible.zero hi]
  obtain ⟨B, hB, hnbcB⟩ := exists_isNBCAlphaSpanning_zero_isBase (G := G)
  have hB_card : B.ncard = graphRank G := by
    rw [hB.ncard_eq_rank, graphRank_eq_cycleMatroid_rank]
  obtain ⟨S, hSB, hS_card⟩ := Set.exists_subset_card_eq (hB_card ▸ hi)
  let H := G.restrict S
  have hH_le : H ≤ G.restrict B := G.restrict_mono_right hSB
  have hH_span : H ≤s G := G.restrict_isSpanningSubgraph S
  have hH_nbc : IsNBCAlphaSpanning G 0 H := by
    rw [isNBCAlphaSpanning_iff] at hnbcB ⊢
    refine ⟨isAlphaCompatibleSpanning_iff.mpr ⟨hH_span, fun _ _ ↦ rfl⟩,
      fun B_cyc hB_cyc hle ↦ hnbcB.2 B_cyc hB_cyc (hle.trans hH_le)⟩
  have hB_sub : B ⊆ E(G) := G.cycleMatroid_ground ▸ hB.subset_ground
  have hHE : E(H).ncard = i := by
    rw [edgeSet_restrict, inter_eq_right.mpr (hSB.trans hB_sub), hS_card]
  have hfin : {H : Graph V E | IsNBCAlphaSpanning G 0 H ∧ E(H).ncard = i}.Finite :=
    (finite_set_isNBCAlphaSpanning 0).subset fun _ h ↦ (mem_ofPred.mp h).1
  rw [nbcAlphaCount_def]
  exact (Set.ncard_pos hfin).mpr ⟨H, hH_nbc, hHE⟩

private theorem unsignedCoeff_pos_of_forall_loop_eq_one_aux :
    ∀ (n : ℕ) {G : Graph V E} [Finite V(G)] [Finite E(G)] (_ : E(G).ncard = n)
      {α : Assigning G} (_ : IsAdmissible G α)
      (_ : ∀ e v (h : G.IsLoopAt e v), α (loopCycleSubgraph h) = 1)
      {i : ℕ} (_ : i ≤ graphRank G), 0 < unsignedCoeff G α i := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ _ hn α hα hloop i hi
    by_cases hex : ∃ e v, G.IsLoopAt e v
    · obtain ⟨e, v, hl⟩ := hex
      let G' := G.deleteEdges {e}; let α' := deleteEdgeAssigning G e α
      have _ : Finite V(G') := by rw [vertexSet_deleteEdges]; infer_instance
      have _ : Finite E(G') :=
        ((Set.toFinite E(G)).subset Graph.deleteEdges_le.edgeSet_mono).to_subtype
      have hpoly : cycleAssigningPoly G α = cycleAssigningPoly G' α' :=
        cycleAssigningPoly_of_isLoopAt_eq_one hl (hloop e v hl)
      have hV : V(G') = V(G) := vertexSet_deleteEdges G {e}
      have hrank : graphRank G' = graphRank G := by
        rw [graphRank_def, graphRank_def, hV,
          G.componentCount_deleteEdges_of_not_isBridge hl.not_isBridge]
      have hloop' : ∀ f w (hf : G'.IsLoopAt f w), α' (loopCycleSubgraph hf) = 1 := fun f w hf ↦ by
        have hfG : G.IsLoopAt f w := hf.mono Graph.deleteEdges_le
        have hCeq : CycleSubgraph.ofSubgraph Graph.deleteEdges_le (loopCycleSubgraph hf) =
            loopCycleSubgraph hfG := CycleSubgraph.ext_edgeSet (by
          rw [CycleSubgraph.coe_ofSubgraph, edgeSet_loopCycleSubgraph, edgeSet_loopCycleSubgraph])
        dsimp only [α']; rw [deleteEdgeAssigning_apply, hCeq]; exact hloop f w hfG
      have hlt : E(G').ncard < n := by
        have hcard := Set.ncard_insert_of_notMem (s := E(G) \ {e}) (a := e)
          (fun h ↦ h.2 rfl) (Set.toFinite E(G)).sdiff
        rw [insert_sdiff_singleton, insert_eq_of_mem hl.edge_mem, hn] at hcard
        rw [edgeSet_deleteEdges]; omega
      have hpos := ih E(G').ncard hlt rfl (hα.deleteEdgeAssigning e) hloop' (hrank.symm ▸ hi)
      rwa [show unsignedCoeff G α i = unsignedCoeff G' α' i by
        rw [unsignedCoeff_def, unsignedCoeff_def, hpoly, hV]]
    · have _ : G.Loopless := ⟨fun e v h ↦ hex ⟨e, v, h⟩⟩
      exact lt_of_lt_of_le (unsignedCoeff_zero_pos_of_loopless hi) (unsignedCoeff_zero_le hα hi)

/-- **Positivity of Unsigned Coefficients (Corollary 5.2, `\label{Coefficient}`)**: for any finite
multigraph `G` and admissible assigning `α` with `α(e) = 1` on all loops `e` of `G`,
`0 < unsignedCoeff G α i` for all `i ≤ graphRank G`. -/
theorem unsignedCoeff_pos_of_forall_loop_eq_one {G : Graph V E} [Finite V(G)] [Finite E(G)]
    {α : Assigning G} (hα : IsAdmissible G α)
    (hloop : ∀ e v (h : G.IsLoopAt e v), α (loopCycleSubgraph h) = 1)
    {i : ℕ} (hi : i ≤ graphRank G) :
    0 < unsignedCoeff G α i :=
  unsignedCoeff_pos_of_forall_loop_eq_one_aux E(G).ncard rfl hα hloop hi

/-- **Strict Sign Alternation of Coefficients (Corollary 5.2, `\label{Coefficient}`)**: when `α` is
admissible and `α(e) = 1` on all loops `e` of `G`,
`0 < (-1)^i * (cycleAssigningPoly G α).coeff (|V(G)| - i)` for all `i ≤ graphRank G`. -/
theorem signed_coeff_pos_of_forall_loop_eq_one {G : Graph V E} [Finite V(G)] [Finite E(G)]
    {α : Assigning G} (hα : IsAdmissible G α)
    (hloop : ∀ e v (h : G.IsLoopAt e v), α (loopCycleSubgraph h) = 1)
    {i : ℕ} (hi : i ≤ graphRank G) :
    0 < (-1 : ℤ) ^ i * (cycleAssigningPoly G α).coeff (V(G).ncard - i) := by
  rw [← unsignedCoeff_cast_eq G hα hi]
  exact Nat.cast_pos.mpr (unsignedCoeff_pos_of_forall_loop_eq_one hα hloop hi)

/-- Nonvanishing of every coefficient `coeff_{X^{|V(G)| - i}} P(G, α; X)` (`i ≤ graphRank G`)
when `α` is admissible and `α(e) = 1` on all loops. -/
theorem coeff_ne_zero_of_forall_loop_eq_one {G : Graph V E} [Finite V(G)] [Finite E(G)]
    {α : Assigning G} (hα : IsAdmissible G α)
    (hloop : ∀ e v (h : G.IsLoopAt e v), α (loopCycleSubgraph h) = 1)
    {i : ℕ} (hi : i ≤ graphRank G) :
    (cycleAssigningPoly G α).coeff (V(G).ncard - i) ≠ 0 := by
  intro hc
  have hpos := signed_coeff_pos_of_forall_loop_eq_one hα hloop hi
  rw [hc, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Vanishing of unsigned coefficients when `α(e) = 0` on some loop `e` (`\label{Coefficient}`). -/
theorem unsignedCoeff_eq_zero_of_isLoopAt_eq_zero {G : Graph V E} [Finite E(G)]
    {e : E} {v : V} (hl : G.IsLoopAt e v) {α : Assigning G}
    (h0 : α (loopCycleSubgraph hl) = 0) (i : ℕ) :
    unsignedCoeff G α i = 0 := by
  rw [unsignedCoeff_def, cycleAssigningPoly_of_isLoopAt_eq_zero hl h0, Polynomial.coeff_zero,
    mul_zero, Int.toNat_zero]

/-- For an admissible assigning `α` on a finite multigraph `G`, `cycleAssigningPoly G α ≠ 0` if
and only if `α(e) = 1` for every loop `e` of `G`. -/
theorem cycleAssigningPoly_ne_zero_iff_forall_loop_eq_one {G : Graph V E} [Finite V(G)]
    [Finite E(G)] {α : Assigning G} (hα : IsAdmissible G α) :
    cycleAssigningPoly G α ≠ 0 ↔ ∀ e v (h : G.IsLoopAt e v), α (loopCycleSubgraph h) = 1 := by
  refine ⟨fun hne e v hl ↦ ?_, fun hloop hzero ↦ ?_⟩
  · by_contra hne1
    have h0 : α (loopCycleSubgraph hl) = 0 := by
      have := (α (loopCycleSubgraph hl)).2
      simp only [Fin.ext_iff, Fin.val_one, Fin.val_zero] at hne1 ⊢
      omega
    exact hne (cycleAssigningPoly_of_isLoopAt_eq_zero hl h0)
  · have hc := coeff_ne_zero_of_forall_loop_eq_one hα hloop (Nat.zero_le (graphRank G))
    rw [hzero, Polynomial.coeff_zero] at hc
    exact hc rfl

/-- When `α` is admissible and `α(e) = 1` on all loops of `G`, the leading unsigned coefficient
`unsignedCoeff G α 0` equals `1`. -/
theorem unsignedCoeff_zero_eq_one_of_forall_loop_eq_one {G : Graph V E} [Finite V(G)]
    [Finite E(G)] {α : Assigning G} (hα : IsAdmissible G α)
    (hloop : ∀ e v (h : G.IsLoopAt e v), α (loopCycleSubgraph h) = 1) :
    unsignedCoeff G α 0 = 1 := by
  classical
  let _ : LinearOrder E := linearOrderOfSTO WellOrderingRel
  rw [unsignedCoeff_eq_nbcAlphaCount G hα (Nat.zero_le (graphRank G)), nbcAlphaCount_def]
  have hset : {H : Graph V E | IsNBCAlphaSpanning G α H ∧ E(H).ncard = 0} =
      {Graph.noEdge V(G) E} := by
    ext H
    simp only [mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hH, hE0⟩
      have hspan := hH.isSpanningSubgraph
      have hE_empty : E(H) = ∅ :=
        (Set.ncard_eq_zero ((Set.toFinite E(G)).subset hspan.le.edgeSet_mono)).mp hE0
      exact Graph.ext (hspan.vertexSet_eq.trans (vertexSet_noEdge V(G) E).symm) fun e x y ↦ by
        simp only [noEdge_isLink, iff_false]
        intro hxy; exact Set.notMem_empty e (hE_empty ▸ hxy.edge_mem)
    · rintro rfl
      refine ⟨(isNBCAlphaSpanning_iff G α _).mpr ⟨isAlphaCompatibleSpanning_iff.mpr
        ⟨⟨noEdge_le_iff.mpr subset_rfl, vertexSet_noEdge V(G) E⟩, fun C hC ↦ ?_⟩, ?_⟩,
        by rw [edgeSet_noEdge, Set.ncard_empty]⟩
      · obtain ⟨e, he⟩ := C.2.edgeSet_nonempty
        exact (Set.notMem_empty e ((edgeSet_noEdge V(G) E) ▸ hC.edgeSet_mono he)).elim
      · rintro B hB hBle
        rw [isBrokenAlphaCycle_iff] at hB
        obtain ⟨C, e_C, hαC, hmax, rfl⟩ := hB
        have hsub : E(C.1) \ {e_C} ⊆ ∅ := by
          calc E(C.1) \ {e_C} = E(C.1.deleteEdges {e_C}) := (edgeSet_deleteEdges C.1 {e_C}).symm
            _ ⊆ E(Graph.noEdge V(G) E) := hBle.edgeSet_mono
            _ = ∅ := edgeSet_noEdge V(G) E
        have hCE : E(C.1) = {e_C} := Subset.antisymm
          (fun z hz ↦ by by_contra hne; exact hsub ⟨hz, hne⟩) (singleton_subset_iff.mpr hmax.1)
        obtain ⟨v, hl⟩ := G.cycleMatroid_isLoop_iff_exists_isLoopAt.mp
          (singleton_isCircuit.mp (hCE ▸ (isCycleSubgraph_iff_isCircuit.mp C.2).1))
        have hCeq : C = loopCycleSubgraph hl :=
          CycleSubgraph.ext_edgeSet (hCE.trans (edgeSet_loopCycleSubgraph hl).symm)
        rw [hCeq, hloop e_C v hl] at hαC
        exact one_ne_zero hαC
  rw [hset, Set.ncard_singleton]

/-- **Leading Unsigned Coefficient (Corollary 5.2, `\label{Coefficient}`)**: whenever `α` is
admissible and `cycleAssigningPoly G α ≠ 0`, `unsignedCoeff G α 0 = 1`. -/
theorem unsignedCoeff_zero_eq_one_of_ne_zero {G : Graph V E} [Finite V(G)] [Finite E(G)]
    {α : Assigning G} (hα : IsAdmissible G α) (hne : cycleAssigningPoly G α ≠ 0) :
    unsignedCoeff G α 0 = 1 :=
  unsignedCoeff_zero_eq_one_of_forall_loop_eq_one hα
    ((cycleAssigningPoly_ne_zero_iff_forall_loop_eq_one hα).mp hne)

/-- **Tension-Polynomial Coefficient Coincidence (Section 5)**: because
`P(G, α; X) = X ^ c(G) * τ(G, α; X)`, the `(r(G) - i)`-th coefficient of `tensionAssigningPoly G α`
coincides with the `(|V(G)| - i)`-th coefficient of `cycleAssigningPoly G α` for all
`i ≤ graphRank G`. -/
theorem tensionAssigningPoly_coeff_eq_cycleAssigningPoly_coeff {G : Graph V E} [Finite V(G)]
    (α : Assigning G) {i : ℕ} (hi : i ≤ graphRank G) :
    (tensionAssigningPoly G α).coeff (graphRank G - i) =
      (cycleAssigningPoly G α).coeff (V(G).ncard - i) := by
  have hcomp_le := G.componentCount_le_ncard_vertexSet
  have hrank_le : i ≤ V(G).ncard - G.componentCount := by rwa [← graphRank_def]
  rw [cycleAssigningPoly_eq_X_pow_mul_tensionAssigningPoly G α,
    show V(G).ncard - i = (graphRank G - i) + G.componentCount by rw [graphRank_def]; omega,
    Polynomial.coeff_X_pow_mul]

end CoefficientPositivity

/-! ### Unimodality and Log-Concavity Conjecture (Conjecture 5.3) -/

section UnimodalityAndLogConcavity

variable {V : Type u} {E : Type v}

/-- The finite sequence `(w_0(G, α), w_1(G, α), ..., w_{r(G)}(G, α))` of unsigned coefficients
of `cycleAssigningPoly G α` indexed by `Fin (graphRank G + 1)`. -/
noncomputable def unsignedCoeffSeq (G : Graph V E) (α : Assigning G) :
    Fin (graphRank G + 1) → ℤ :=
  fun i ↦ (unsignedCoeff G α i.1 : ℤ)

lemma unsignedCoeffSeq_def (G : Graph V E) (α : Assigning G) :
    unsignedCoeffSeq G α = fun i : Fin (graphRank G + 1) ↦ (unsignedCoeff G α i.1 : ℤ) := by
  rfl

@[simp, grind =] lemma unsignedCoeffSeq_apply (G : Graph V E) (α : Assigning G)
    (i : Fin (graphRank G + 1)) :
    unsignedCoeffSeq G α i = (unsignedCoeff G α i.1 : ℤ) := by rfl

/-- **Conjecture 5.3 (Unimodality, `\label{Conj}`)**: for every finite multigraph `G` and
admissible assigning `α` with `α(e) = 1` on all loops `e` of `G`, the unsigned coefficient
sequence `(w_0(G, α), ..., w_{r(G)}(G, α))` of `cycleAssigningPoly G α` is unimodal. -/
def CycleAssigningUnimodalConjecture.{u₁, v₁} : Prop :=
  ∀ {V : Type u₁} {E : Type v₁} (G : Graph V E) [Finite V(G)] [Finite E(G)]
    (α : Assigning G), IsAdmissible G α →
    (∀ e v (h : G.IsLoopAt e v), α (loopCycleSubgraph h) = 1) →
    IsUnimodalFin (unsignedCoeffSeq G α)

lemma cycleAssigningUnimodalConjecture_def :
    CycleAssigningUnimodalConjecture.{u, v} =
      (∀ {V : Type u} {E : Type v} (G : Graph V E) [Finite V(G)] [Finite E(G)]
        (α : Assigning G), IsAdmissible G α →
        (∀ e v (h : G.IsLoopAt e v), α (loopCycleSubgraph h) = 1) →
        IsUnimodalFin (unsignedCoeffSeq G α)) := by rfl

@[simp, grind =] lemma cycleAssigningUnimodalConjecture_iff :
    CycleAssigningUnimodalConjecture.{u, v} ↔
      ∀ {V : Type u} {E : Type v} (G : Graph V E) [Finite V(G)] [Finite E(G)]
        (α : Assigning G), IsAdmissible G α →
        (∀ e v (h : G.IsLoopAt e v), α (loopCycleSubgraph h) = 1) →
        IsUnimodalFin (unsignedCoeffSeq G α) := by rfl

/-- **Conjecture 5.3 (Log-Concavity, `\label{Conj}`)**: for every finite multigraph `G` and
admissible assigning `α` with `α(e) = 1` on all loops `e` of `G`, the unsigned coefficient
sequence `(w_0(G, α), ..., w_{r(G)}(G, α))` of `cycleAssigningPoly G α` is log-concave. -/
def CycleAssigningLogConcaveConjecture.{u₁, v₁} : Prop :=
  ∀ {V : Type u₁} {E : Type v₁} (G : Graph V E) [Finite V(G)] [Finite E(G)]
    (α : Assigning G), IsAdmissible G α →
    (∀ e v (h : G.IsLoopAt e v), α (loopCycleSubgraph h) = 1) →
    IsLogConcaveFin (unsignedCoeffSeq G α)

lemma cycleAssigningLogConcaveConjecture_def :
    CycleAssigningLogConcaveConjecture.{u, v} =
      (∀ {V : Type u} {E : Type v} (G : Graph V E) [Finite V(G)] [Finite E(G)]
        (α : Assigning G), IsAdmissible G α →
        (∀ e v (h : G.IsLoopAt e v), α (loopCycleSubgraph h) = 1) →
        IsLogConcaveFin (unsignedCoeffSeq G α)) := by rfl

@[simp, grind =] lemma cycleAssigningLogConcaveConjecture_iff :
    CycleAssigningLogConcaveConjecture.{u, v} ↔
      ∀ {V : Type u} {E : Type v} (G : Graph V E) [Finite V(G)] [Finite E(G)]
        (α : Assigning G), IsAdmissible G α →
        (∀ e v (h : G.IsLoopAt e v), α (loopCycleSubgraph h) = 1) →
        IsLogConcaveFin (unsignedCoeffSeq G α) := by rfl

/-- For any finite multigraph `G` and admissible assigning `α` with `α(e) = 1` on all loops,
log-concavity of `unsignedCoeffSeq G α` implies unimodality (because all terms are strictly
positive by Corollary 5.2, hence have no internal zeros). -/
theorem isUnimodalFin_unsignedCoeffSeq_of_isLogConcaveFin {G : Graph V E} [Finite V(G)]
    [Finite E(G)] {α : Assigning G} (hα : IsAdmissible G α)
    (hloop : ∀ e v (h : G.IsLoopAt e v), α (loopCycleSubgraph h) = 1)
    (hlc : IsLogConcaveFin (unsignedCoeffSeq G α)) :
    IsUnimodalFin (unsignedCoeffSeq G α) := by
  have hpos : ∀ i : Fin (graphRank G + 1), 0 < unsignedCoeffSeq G α i := fun i ↦
    Nat.cast_pos.mpr (unsignedCoeff_pos_of_forall_loop_eq_one hα hloop (Nat.lt_succ_iff.mp i.2))
  exact hlc.isUnimodalFin (Nat.succ_pos _) (fun i ↦ le_of_lt (hpos i))
    (hasNoInternalZerosFin_of_pos hpos)

/-- Log-concavity of cycle-assigning unsigned coefficients implies unimodality (`\label{Conj}`).
-/
theorem cycleAssigningLogConcaveConjecture_imp_unimodal :
    CycleAssigningLogConcaveConjecture.{u, v} → CycleAssigningUnimodalConjecture.{u, v} :=
  fun hlc _ _ G _ _ α hα hloop ↦
    isUnimodalFin_unsignedCoeffSeq_of_isLogConcaveFin hα hloop (hlc G α hα hloop)

private lemma coeff_X_add_neg_one_pow (n k : ℕ) (hk : k ≤ n) :
    ((Polynomial.X - 1 : Polynomial ℤ) ^ n).coeff (n - k) = (-1 : ℤ) ^ k * (n.choose k : ℤ) := by
  rw [sub_eq_add_neg, add_pow Polynomial.X (-1 : Polynomial ℤ) n, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (Polynomial.X ^ j * (-1 : Polynomial ℤ) ^ (n - j) * (n.choose j : Polynomial ℤ)).coeff
        (n - k) =
      if j = n - k then (-1 : ℤ) ^ k * (n.choose k : ℤ) else 0 := by
    intro j _
    have hC : Polynomial.X ^ j * (-1 : Polynomial ℤ) ^ (n - j) * (n.choose j : Polynomial ℤ) =
        Polynomial.C ((-1 : ℤ) ^ (n - j) * (n.choose j : ℤ)) * Polynomial.X ^ j := by
      simp [mul_comm, mul_assoc]
    rw [hC, Polynomial.coeff_C_mul_X_pow]
    by_cases hjk : j = n - k
    · subst hjk
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        show n - (n - k) = k by omega, Nat.choose_symm hk]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hjk h.symm).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Nat.lt_succ_of_le (Nat.sub_le n k)]

/-- For a finite tree `G` and `k ≤ graphRank G`, `unsignedCoeff G 0 k = (graphRank G).choose k`.
-/
theorem unsignedCoeff_of_isTree {G : Graph V E} [Finite V(G)] (hT : G.IsTree)
    {k : ℕ} (hk : k ≤ graphRank G) :
    unsignedCoeff G 0 k = (graphRank G).choose k := by
  have _ : Finite E(G) := hT.finite_edgeSet.to_subtype
  have hrank : graphRank G = E(G).ncard := by
    rw [graphRank_def, componentCount_eq_one_iff.mpr hT.connected,
      hT.ncard_vertexSet_eq_ncard_edgeSet_add_one, Nat.add_sub_cancel]
  have hV : V(G).ncard = graphRank G + 1 := by
    rw [hT.ncard_vertexSet_eq_ncard_edgeSet_add_one, hrank]
  have hpoly : cycleAssigningPoly G 0 =
      Polynomial.X * (Polynomial.X - 1 : Polynomial ℤ) ^ graphRank G := by
    rw [cycleAssigningPoly_of_isTree hT, hV, Nat.add_sub_cancel]
  have hcoeff : (cycleAssigningPoly G 0).coeff (V(G).ncard - k) =
      (-1 : ℤ) ^ k * ((graphRank G).choose k : ℤ) := by
    rw [hpoly, hV, show graphRank G + 1 - k = (graphRank G - k) + 1 by omega,
      Polynomial.coeff_X_mul, coeff_X_add_neg_one_pow (graphRank G) k hk]
  zify
  rw [unsignedCoeff_cast_eq G IsAdmissible.zero hk, hcoeff, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul]
  norm_num

/-- **Unconditional Tree Case of Conjecture 5.3 (Log-Concavity)**: for every finite tree `G`,
the unsigned coefficient sequence of `cycleAssigningPoly G 0` is log-concave. -/
theorem isLogConcaveFin_unsignedCoeffSeq_of_isTree {G : Graph V E} [Finite V(G)] (hT : G.IsTree) :
    IsLogConcaveFin (unsignedCoeffSeq G 0) := by
  have heq : unsignedCoeffSeq G 0 =
      fun i : Fin (graphRank G + 1) ↦ ((graphRank G).choose i.1 : ℤ) :=
    funext fun i ↦ by
      rw [unsignedCoeffSeq_apply, unsignedCoeff_of_isTree hT (Nat.lt_succ_iff.mp i.2)]
  rw [heq]
  exact (isUltraLogConcaveFin_choose ℤ (graphRank G)).isLogConcaveFin

/-- **Unconditional Tree Case of Conjecture 5.3 (Unimodality)**: for every finite tree `G`,
the unsigned coefficient sequence of `cycleAssigningPoly G 0` is unimodal. -/
theorem isUnimodalFin_unsignedCoeffSeq_of_isTree {G : Graph V E} [Finite V(G)] (hT : G.IsTree) :
    IsUnimodalFin (unsignedCoeffSeq G 0) := by
  have _ : Finite E(G) := hT.finite_edgeSet.to_subtype
  exact isUnimodalFin_unsignedCoeffSeq_of_isLogConcaveFin IsAdmissible.zero
    (fun e v hl ↦ (hT.loopless.not_isLoopAt e v hl).elim)
    (isLogConcaveFin_unsignedCoeffSeq_of_isTree hT)

private lemma ncard_vertexSet_eq_ncard_edgeSet_of_isCycleSubgraph {G : Graph V E}
    (hcyc : IsCycleSubgraph G G) : V(G).ncard = E(G).ncard := by
  have _ : Finite V(G) := hcyc.finite_vertexSet.to_subtype
  have _ : Finite E(G) := hcyc.finite_edgeSet.to_subtype
  have hsum := G.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
  have hsum2 : ∑ x ∈ (Set.toFinite V(G)).toFinset, G.degree x = 2 * V(G).ncard := by
    rw [Finset.sum_congr rfl fun x hx ↦ hcyc.degree_eq_two ((Finite.mem_toFinset _).mp hx),
      Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_coe_finset, Finite.coe_toFinset]
  omega

private lemma unsignedCoeff_of_isCycleSubgraph_of_three_le {G : Graph V E}
    (hcyc : IsCycleSubgraph G G) (α : Assigning G) (hn3 : 3 ≤ E(G).ncard)
    (hVcard : V(G).ncard = E(G).ncard) (hrank : graphRank G = E(G).ncard - 1)
    {k : ℕ} (hk : k ≤ E(G).ncard - 1) :
    unsignedCoeff G α k =
      if α ⟨G, hcyc⟩ = 0 ∧ k = E(G).ncard - 1 then E(G).ncard - 1 else E(G).ncard.choose k := by
  have _ : Finite V(G) := hcyc.finite_vertexSet.to_subtype
  have _ : Finite E(G) := hcyc.finite_edgeSet.to_subtype
  have hα : IsAdmissible G α := isAdmissible_of_isCycleSubgraph hcyc α
  let n := E(G).ncard
  change unsignedCoeff G α k = if α ⟨G, hcyc⟩ = 0 ∧ k = n - 1 then n - 1 else n.choose k
  have hneg_sq (m : ℕ) : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hcast := unsignedCoeff_cast_eq G hα (hrank ▸ hk)
  rw [cycleAssigningPoly_of_isCycleSubgraph hcyc α, hVcard] at hcast
  by_cases hα0 : α ⟨G, hcyc⟩ = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hα0).elim), Polynomial.coeff_add,
      coeff_X_add_neg_one_pow n k (by omega)] at hcast
    have hextra : ((-1 : Polynomial ℤ) ^ n * (Polynomial.X - 1)).coeff (n - k) =
        if k = n - 1 then (-1 : ℤ) ^ n else 0 := by
      have hrew : (-1 : Polynomial ℤ) ^ n * (Polynomial.X - 1) =
          Polynomial.C ((-1 : ℤ) ^ n) * Polynomial.X - Polynomial.C ((-1 : ℤ) ^ n) := by
        simp [mul_sub]
      rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      by_cases hkn : k = n - 1
      · subst hkn; simp [show n - (n - 1) = 1 by omega]
      · simp [hkn, show n - k ≠ 1 by omega, show n - k ≠ 0 by omega]
    rw [hextra] at hcast
    by_cases hkn : k = n - 1
    · subst hkn
      rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hα0, rfl⟩).elim)]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hcast
      have hpow2 : (-1 : ℤ) ^ (n - 1) * (-1 : ℤ) ^ n = -1 := by
        conv_lhs => rhs; rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ, ← mul_assoc, hneg_sq]; ring
      have hch1 : n.choose (n - 1) = n := by
        rw [Nat.choose_symm (by omega), Nat.choose_one_right]
      zify [show 1 ≤ n by omega]
      rw [hcast, mul_add, ← mul_assoc, hneg_sq, hpow2, hch1]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hkn h.2).elim)]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hkn h).elim), add_zero] at hcast
      zify; rw [hcast, ← mul_assoc, hneg_sq, one_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hα0 h.1).elim)]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hα0 h).elim), Polynomial.coeff_add,
      coeff_X_add_neg_one_pow n k (by omega)] at hcast
    have hextra : ((-1 : Polynomial ℤ) ^ (n + 1)).coeff (n - k) = 0 := by
      rw [show (-1 : Polynomial ℤ) ^ (n + 1) = Polynomial.C ((-1 : ℤ) ^ (n + 1)) by simp,
        Polynomial.coeff_C]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hextra, add_zero] at hcast
    zify; rw [hcast, ← mul_assoc, hneg_sq, one_mul]

/-- **Unconditional Cycle-Graph Case of Conjecture 5.3 (Log-Concavity)**: for every cycle graph
`G` and `{0, 1}`-assigning `α`, the unsigned coefficient sequence of `cycleAssigningPoly G α` is
log-concave. -/
theorem isLogConcaveFin_unsignedCoeffSeq_of_isCycleSubgraph {G : Graph V E}
    (hcyc : IsCycleSubgraph G G) (α : Assigning G) :
    IsLogConcaveFin (unsignedCoeffSeq G α) := by
  have _ : Finite V(G) := hcyc.finite_vertexSet.to_subtype
  have _ : Finite E(G) := hcyc.finite_edgeSet.to_subtype
  have hn_pos : 1 ≤ E(G).ncard := (Set.ncard_pos hcyc.finite_edgeSet).mpr hcyc.edgeSet_nonempty
  have hVcard : V(G).ncard = E(G).ncard := ncard_vertexSet_eq_ncard_edgeSet_of_isCycleSubgraph hcyc
  have hrank : graphRank G = E(G).ncard - 1 := by
    rw [graphRank_def, componentCount_eq_one_iff.mpr hcyc.connected, hVcard]
  by_cases hn2 : E(G).ncard ≤ 2
  · exact isLogConcaveFin_of_le_two (by omega) _
  · have hn3 : 3 ≤ E(G).ncard := by omega
    have hlc_choose := (isUltraLogConcaveFin_choose ℤ E(G).ncard).isLogConcaveFin
    rw [isLogConcaveFin_iff] at hlc_choose ⊢
    intro k hk
    have hk_le : k + 2 ≤ E(G).ncard - 1 := by omega
    have hf0 : unsignedCoeff G α k = E(G).ncard.choose k := by
      rw [unsignedCoeff_of_isCycleSubgraph_of_three_le hcyc α hn3 hVcard hrank (by omega)]
      split_ifs with h0 <;> [exact absurd h0.2 (by omega); rfl]
    have hf1 : unsignedCoeff G α (k + 1) = E(G).ncard.choose (k + 1) := by
      rw [unsignedCoeff_of_isCycleSubgraph_of_three_le hcyc α hn3 hVcard hrank (by omega)]
      split_ifs with h1 <;> [exact absurd h1.2 (by omega); rfl]
    have hf2 := unsignedCoeff_of_isCycleSubgraph_of_three_le hcyc α hn3 hVcard hrank hk_le
    change (unsignedCoeff G α k : ℤ) * (unsignedCoeff G α (k + 2) : ℤ) ≤
      (unsignedCoeff G α (k + 1) : ℤ) ^ 2
    rw [hf0, hf1, hf2]
    by_cases hlast : α ⟨G, hcyc⟩ = 0 ∧ k + 2 = E(G).ncard - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlast).elim)]
      have hm : E(G).ncard = k + 3 := by have := hlast.2; omega
      have hsub1 : E(G).ncard - 1 = k + 2 := by omega
      rw [hsub1]
      exact_mod_cast (show E(G).ncard.choose k * (k + 2) ≤ E(G).ncard.choose (k + 1) ^ 2 by
        have h1 : 3 * E(G).ncard.choose k = (k + 1) * E(G).ncard.choose (k + 1) := by
          have := Nat.sub_mul_choose_eq E(G).ncard k
          rwa [show E(G).ncard - k = 3 by omega] at this
        have h2 : 2 * E(G).ncard.choose (k + 1) = (k + 2) * E(G).ncard := by
          have := Nat.sub_mul_choose_eq E(G).ncard (k + 1)
          rw [show E(G).ncard - (k + 1) = 2 by omega, show k + 1 + 1 = E(G).ncard - 1 by omega,
            Nat.choose_symm (by omega), Nat.choose_one_right] at this
          rwa [hsub1] at this
        have hle' : 2 * (k + 1) * (k + 2) ≤ 3 * (k + 2) * E(G).ncard := by nlinarith
        have hmul := Nat.mul_le_mul_right (E(G).ncard.choose (k + 1)) hle'
        have h6 : 6 * (E(G).ncard.choose k * (k + 2)) ≤ 6 * E(G).ncard.choose (k + 1) ^ 2 := by
          rw [show 6 * (E(G).ncard.choose k * (k + 2)) =
              2 * (k + 2) * (3 * E(G).ncard.choose k) by ring, h1,
            show 6 * E(G).ncard.choose (k + 1) ^ 2 =
              3 * (2 * E(G).ncard.choose (k + 1)) * E(G).ncard.choose (k + 1) by ring, h2]
          nlinarith
        omega)
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hlast h).elim)]
      exact hlc_choose k (by omega)

/-- **Unconditional Cycle-Graph Case of Conjecture 5.3 (Unimodality)**: for every cycle graph
`G` and `{0, 1}`-assigning `α`, the unsigned coefficient sequence of `cycleAssigningPoly G α` is
unimodal. -/
theorem isUnimodalFin_unsignedCoeffSeq_of_isCycleSubgraph {G : Graph V E}
    (hcyc : IsCycleSubgraph G G) (α : Assigning G) :
    IsUnimodalFin (unsignedCoeffSeq G α) := by
  have _ : Finite V(G) := hcyc.finite_vertexSet.to_subtype
  have _ : Finite E(G) := hcyc.finite_edgeSet.to_subtype
  by_cases hloop : ∃ e v, G.IsLoopAt e v
  · obtain ⟨e, v, hl⟩ := hloop
    have hCE : E(G) = {e} := by
      have huniq : loopCycleSubgraph hl = (⟨G, hcyc⟩ : CycleSubgraph G) :=
        CycleSubgraph.ext_edgeSet
          ((isCycleSubgraph_iff_isCircuit.mp (loopCycleSubgraph hl).2).1.eq_of_subset_isCircuit
            (isCycleSubgraph_iff_isCircuit.mp hcyc).1
            (by rw [edgeSet_loopCycleSubgraph]; exact singleton_subset_iff.mpr hl.edge_mem))
      exact (congrArg (fun C : CycleSubgraph G ↦ E(C.1)) huniq).symm.trans
        (edgeSet_loopCycleSubgraph hl)
    have hVcard : V(G).ncard = 1 := by
      rw [ncard_vertexSet_eq_ncard_edgeSet_of_isCycleSubgraph hcyc, hCE, Set.ncard_singleton]
    have hrank0 : graphRank G = 0 := by
      rw [graphRank_def, componentCount_eq_one_iff.mpr hcyc.connected, hVcard]
    refine ⟨⟨0, by omega⟩, isModeOfFin_iff.mpr ⟨fun i j _ _ ↦ ?_, fun i j _ _ ↦ ?_⟩⟩
    · have hij : i = j := Fin.ext (by omega); rw [hij]
    · have hij : i = j := Fin.ext (by omega); rw [hij]
  · exact isUnimodalFin_unsignedCoeffSeq_of_isLogConcaveFin (isAdmissible_of_isCycleSubgraph hcyc α)
      (fun e v hl ↦ (hloop ⟨e, v, hl⟩).elim)
      (isLogConcaveFin_unsignedCoeffSeq_of_isCycleSubgraph hcyc α)

end UnimodalityAndLogConcavity

/-! ### Group Colorability Applications (Corollary 5.4) -/

section GroupColorabilityApplications

variable {V : Type u} {E : Type v}

/-- For a finite multigraph `G` and finite Abelian group `A`, `G` is `A`-colorable under `D`
if and only if `groupColoringCount G D f > 0` for every `f : E(G) → A`. -/
theorem isGroupColorable_iff_forall_groupColoringCount_pos {A : Type*} [AddCommGroup A]
    [Finite A] {G : Graph V E} [Finite V(G)] (D : G.Orientation) :
    IsGroupColorable G D A ↔ ∀ f : E(G) → A, 0 < groupColoringCount G D f := by
  rw [isGroupColorable_iff]
  refine forall_congr' fun f ↦ ?_
  rw [groupColoringCount_def, Set.ncard_pos (Set.toFinite _)]
  rfl

/-- For a finite multigraph `G` and finite Abelian group `A`, `G` is `A`-colorable under `D`
if and only if `(cycleAssigningPoly G (inducedAssigning G D f)).eval (Nat.card A : ℤ) > 0`
for every `f : E(G) → A`. -/
theorem isGroupColorable_iff_forall_eval_pos {A : Type*} [AddCommGroup A] [Finite A]
    {G : Graph V E} [Finite V(G)] [Finite E(G)] (D : G.Orientation) :
    IsGroupColorable G D A ↔
      ∀ f : E(G) → A,
        0 < (cycleAssigningPoly G (inducedAssigning G D f)).eval (Nat.card A : ℤ) := by
  rw [isGroupColorable_iff_forall_groupColoringCount_pos D]
  refine forall_congr' fun f ↦ ?_
  rw [← Nat.cast_pos (α := ℤ), groupColoringCount_eq_eval_cycleAssigningPoly D f]

private lemma unsignedCoeff_le_two_pow_card {G : Graph V E} [Finite V(G)] [Finite E(G)]
    {α : Assigning G} (hα : IsAdmissible G α) {i : ℕ} (hi : i ≤ graphRank G) :
    unsignedCoeff G α i ≤ 2 ^ Nat.card E(G) := by
  classical
  let _ : LinearOrder E := linearOrderOfSTO WellOrderingRel
  have _ : Fintype E(G) := Fintype.ofFinite E(G)
  rw [unsignedCoeff_eq_nbcAlphaCount G hα hi, nbcAlphaCount_def]
  let φ : {H : Graph V E | IsNBCAlphaSpanning G α H ∧ E(H).ncard = i} → Finset E(G) :=
    fun H ↦ ((Set.toFinite E(G)).subset (mem_ofPred.mp H.2).1.le.edgeSet_mono).toFinset.preimage
      Subtype.val Subtype.val_injective.injOn
  have hφ : Function.Injective φ := fun H₁ H₂ heq ↦ by
    have hH₁ : IsNBCAlphaSpanning G α H₁.1 := (mem_ofPred.mp H₁.2).1
    have hH₂ : IsNBCAlphaSpanning G α H₂.1 := (mem_ofPred.mp H₂.2).1
    have hE_eq : E(H₁.1) = E(H₂.1) := by
      ext e
      by_cases heG : e ∈ E(G)
      · have hmem := Finset.ext_iff.mp heq ⟨e, heG⟩
        simpa [φ] using hmem
      · exact ⟨fun h ↦ (heG (hH₁.le.edgeSet_mono h)).elim,
          fun h ↦ (heG (hH₂.le.edgeSet_mono h)).elim⟩
    exact Subtype.ext ((Compatible.of_le_le hH₁.le hH₂.le).ext
      (hH₁.isSpanningSubgraph.vertexSet_eq.trans hH₂.isSpanningSubgraph.vertexSet_eq.symm)
      hE_eq)
  have _ : Finite {H : Graph V E | IsNBCAlphaSpanning G α H ∧ E(H).ncard = i} :=
    Finite.of_injective φ hφ
  rw [← Nat.card_coe_set_eq]
  calc Nat.card {H : Graph V E | IsNBCAlphaSpanning G α H ∧ E(H).ncard = i}
      ≤ Nat.card (Finset E(G)) := Nat.card_le_card_of_injective φ hφ
    _ = 2 ^ Nat.card E(G) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_finset, Nat.card_eq_fintype_card]

/-- **Large-Group Colorability of Loopless Graphs (Section 5)**: every finite loopless multigraph
`G` is `A`-colorable (under every orientation) for all finite Abelian groups `A` of sufficiently
large order `|A| ≥ N`. -/
theorem exists_card_le_isGroupColorable_of_loopless {G : Graph V E} [Finite V(G)]
    [Finite E(G)] [G.Loopless] :
    ∃ N : ℕ, ∀ (A : Type w) [AddCommGroup A] [Finite A],
      N ≤ Nat.card A → ∀ D : G.Orientation, IsGroupColorable G D A := by
  refine ⟨1 + graphRank G * 2 ^ Nat.card E(G), fun A _ _ hN D ↦ ?_⟩
  rw [isGroupColorable_iff_forall_eval_pos D]; intro f
  let α := inducedAssigning G D f
  have hα : IsAdmissible G α := IsAdmissible.of_inducedAssigning D f
  let k : ℕ := Nat.card A
  have hk1 : 1 ≤ k := by omega
  have hw0 : unsignedCoeff G α 0 = 1 :=
    unsignedCoeff_zero_eq_one_of_forall_loop_eq_one hα fun e v hl ↦ (G.not_isLoopAt e v hl).elim
  rw [cycleAssigningPoly_eq_sum_unsignedCoeff G hα, Polynomial.eval_finsetSum,
    Finset.sum_range_succ']
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_natCast, Polynomial.eval_X, pow_zero, one_mul, hw0, Nat.cast_one, Nat.sub_zero]
  by_cases hr0 : graphRank G = 0
  · rw [hr0, Finset.range_zero, Finset.sum_empty, zero_add]
    exact pow_pos (Nat.cast_pos.mpr hk1) _
  · have hV1 : 1 ≤ V(G).ncard := by
      have : graphRank G ≤ V(G).ncard := by rw [graphRank_def]; exact Nat.sub_le _ _
      omega
    have hbound : ∀ j ∈ Finset.range (graphRank G),
        -(2 ^ Nat.card E(G) * (k : ℤ) ^ (V(G).ncard - 1)) ≤
          (-1 : ℤ) ^ (j + 1) * (unsignedCoeff G α (j + 1) : ℤ) *
            (k : ℤ) ^ (V(G).ncard - (j + 1)) := fun j hj ↦ by
      have hj_le : j + 1 ≤ graphRank G := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      have hwj : (unsignedCoeff G α (j + 1) : ℤ) ≤ 2 ^ Nat.card E(G) := by
        exact_mod_cast unsignedCoeff_le_two_pow_card hα hj_le
      have hpow_le : (k : ℤ) ^ (V(G).ncard - (j + 1)) ≤ (k : ℤ) ^ (V(G).ncard - 1) :=
        pow_le_pow_right₀ (by exact_mod_cast hk1) (by omega)
      have hprod_le : (unsignedCoeff G α (j + 1) : ℤ) * (k : ℤ) ^ (V(G).ncard - (j + 1)) ≤
          2 ^ Nat.card E(G) * (k : ℤ) ^ (V(G).ncard - 1) :=
        mul_le_mul hwj hpow_le (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      have hnonneg : (0 : ℤ) ≤
          (unsignedCoeff G α (j + 1) : ℤ) * (k : ℤ) ^ (V(G).ncard - (j + 1)) := by positivity
      rcases neg_one_pow_eq_or ℤ (j + 1) with h1 | h1 <;> rw [h1] <;> linarith
    have hsum_ge : -(graphRank G * 2 ^ Nat.card E(G) * (k : ℤ) ^ (V(G).ncard - 1)) ≤
        ∑ j ∈ Finset.range (graphRank G), (-1 : ℤ) ^ (j + 1) *
          (unsignedCoeff G α (j + 1) : ℤ) * (k : ℤ) ^ (V(G).ncard - (j + 1)) := by
      calc -(graphRank G * 2 ^ Nat.card E(G) * (k : ℤ) ^ (V(G).ncard - 1))
          = ∑ _j ∈ Finset.range (graphRank G),
              -(2 ^ Nat.card E(G) * (k : ℤ) ^ (V(G).ncard - 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum hbound
    have hk_pow : (k : ℤ) ^ V(G).ncard = (k : ℤ) * (k : ℤ) ^ (V(G).ncard - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hV1]
    have hk_ge : (1 + (graphRank G : ℤ) * 2 ^ Nat.card E(G)) ≤ (k : ℤ) := by exact_mod_cast hN
    have hpow_pos : (0 : ℤ) < (k : ℤ) ^ (V(G).ncard - 1) := pow_pos (Nat.cast_pos.mpr hk1) _
    nlinarith

/-- **Group Colorability Transfer (Corollary 5.4, `\label{Group-Connectivity}`)**: let `A` and
`A'` be finite Abelian groups of the same order, `D` and `D'` be orientations of a finite
multigraph `G`, and suppose `G` is `A'`-colorable under `D'`. If every `D`-admissible
assigning `inducedAssigning G D f` (`f : E(G) → A`) is also `D'`-admissible over `A'`
(`inducedAssigning G D' f'` for some `f' : E(G) → A'`), then `G` is `A`-colorable under `D`. -/
theorem isGroupColorable_of_admissible_subset {A A' : Type*} [AddCommGroup A] [Finite A]
    [AddCommGroup A'] [Finite A'] {G : Graph V E} [Finite V(G)] [Finite E(G)]
    {D D' : G.Orientation} (hcard : Nat.card A = Nat.card A')
    (hcol' : IsGroupColorable G D' A')
    (hadm : ∀ f : E(G) → A, ∃ f' : E(G) → A', inducedAssigning G D f = inducedAssigning G D' f') :
    IsGroupColorable G D A := by
  rw [isGroupColorable_iff_forall_groupColoringCount_pos D]
  intro f
  obtain ⟨f', hf'⟩ := hadm f
  rw [groupColoringCount_eq_of_inducedAssigning_eq hcard hf']
  exact (isGroupColorable_iff_forall_groupColoringCount_pos D').mp hcol' f'

end GroupColorabilityApplications

end Papers.arxiv_2409_12404
