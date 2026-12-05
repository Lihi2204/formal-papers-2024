/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam H. Fuller, Pradyut Karmakar, "Fourier
   coefficients and rapid decay in reduced groupoid C*-algebras", arXiv:2412.05410,
   https://arxiv.org/abs/2412.05410, DOI: https://doi.org/10.1090/proc/17429. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05410.InvariantSequence
public import Papers.arxiv_2412_05410.TwistRestriction
public import Papers.arxiv_2412_05410.UnitExpectation
public import TauCeti.GroupTheory.Amenable.FreeGroup

/-!
# Invariant Subgroupoid Commutative Diagram and HLS Example 2.4

Formalization of the invariant subgroupoid commutative diagram (`main.tex:405-420`) and
Example 2.4 (`main.tex:423-438`) of Fuller--Karmakar (`arXiv:2412.05410v1`), under standard Lean
axioms:

1. **Commutative diagram squares**: `unitRestriction_invariantInclusion` and
   `unitRestriction_closedInvariantRestrict`, showing that the faithful unit-space conditional
   expectations intertwine the top $C_r^*$ sequence and the bottom exact $C_0$ unit-space sequence.
2. **Exactness characterization**: `range_invariantInclusion_subset_ker` and
   `range_invariantInclusion_ne_ker_iff`, equating non-exactness at $C_r^*(\Sigma; G)$ with the
   existence of $a \in C_r^*(\Sigma; G)$ having $\mathrm{supp}(a) \subseteq G_U$ and
   $a \notin \overline{C_c(\Sigma|_{G_U}; G_U)}^{\|\cdot\|_r}$.
3. **Example 2.4 (`hlsFreeGroup_openSupport_counterexample`)**: non-amenability of $\mathbb{F}_2$
   and `HLSFreeGroupTwo`, non-exactness of the invariant subgroupoid sequence, and failure of
   Question 1 on `HLSFreeGroupTwo`.
-/

public section

open scoped Topology ComplexOrder ZeroAtInfty CompactlySupported InnerProductSpace
open Filter CategoryTheory

namespace Papers.arxiv_2412_05410

open CStarAlgebra.EtaleGroupoid

section UnitSequenceAndDiagram

variable {G : Type*} [Groupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]

local instance instIsEtaleGroupoidInvariantSubgroupoidDiag (V : Set G) (hV : IsInvariant G V) :
    IsEtaleGroupoid (invariantSubgroupoid V hV).objs :=
  isEtaleGroupoid_invariantSubgroupoid V hV

private lemma continuous_fourierCoeff_apply (E : Twist G) (γ : Quiver.Total G) :
    Continuous (fun a : ReducedGroupoidCStar E ↦ fourierCoeff a γ) :=
  Metric.continuous_iff.mpr fun a ε hε ↦ ⟨ε, hε, fun {a'} ha' ↦ by
    rw [dist_eq_norm] at ha' ⊢
    calc ‖fourierCoeff a' γ - fourierCoeff a γ‖ = ‖fourierCoeff (a' - a) γ‖ := by
          rw [← VanishingAtInfinitySection.sub_apply, map_sub]
      _ ≤ ‖a' - a‖ := (VanishingAtInfinitySection.norm_apply_le _ γ).trans (norm_fourierCoeff_le _)
      _ < ε := ha'⟩

/-- Commutativity of the left square of the invariant subgroupoid diagram (`main.tex:412`):
`unitRestriction E (invariantInclusion E hU hUo a) = unitOpenInclusion hU hUo (E_U a)`. -/
theorem unitRestriction_invariantInclusion (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid U hU).objs) :=
      (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
    ∀ a : ReducedGroupoidCStar (twistRestrict E hU (Or.inl hUo)),
      unitRestriction E (invariantInclusion E hU hUo a) =
        unitOpenInclusion hU hUo (unitRestriction (twistRestrict E hU (Or.inl hUo)) a) := by
  extract_lets instLC; intro a; ext x; rw [unitRestriction_apply]
  by_cases hx : x ∈ U
  · have hx' : x ∈ (invariantSubgroupoid U hU).objs :=
      (objs_invariantSubgroupoid (G := G) (U := U) hU).symm ▸ hx
    have hfc := fourierCoeff_invariantInclusion_mem E hU hUo a (gunit ⟨x, hx'⟩)
    change fourierCoeff (invariantInclusion E hU hUo a) (gunit x) = _ at hfc
    rw [unitOpenInclusion_apply_of_mem hU hUo _ hx, hfc, unitRestriction_apply]
    refine (LineFiber.unitFiberEquiv E x).symm_apply_eq.mpr ?_
    rw [← twistLineFiberEquiv_unitFiberEquiv E hU (Or.inl hUo) ⟨x, hx'⟩,
      LinearIsometryEquiv.apply_symm_apply]
  · have hnot : gunit x ∉ (invariantSubgroupoid U hU).arrowSet := by
      rw [(invariantSubgroupoid U hU).gunit_mem_arrowSet_iff]
      exact fun hm ↦ hx ((objs_invariantSubgroupoid (G := G) (U := U) hU).subset hm)
    rw [unitOpenInclusion_apply_of_notMem hU hUo _ hx,
      fourierCoeff_invariantInclusion_notMem E hU hUo a hnot, map_zero]

/-- Commutativity of the right square of the invariant subgroupoid diagram (`main.tex:412`):
`unitClosedRestrict hU hUo (unitRestriction E a) = E_F (closedInvariantRestrict E hU hUo a)`. -/
theorem unitRestriction_closedInvariantRestrict (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid Uᶜ hU.compl).objs) :=
      locallyCompactSpace_total_subgroupoid_of_isClosed
        (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    ∀ a : ReducedGroupoidCStar E,
      unitClosedRestrict hU hUo (unitRestriction E a) =
        unitRestriction (twistRestrict E hU.compl (Or.inr hUo.isClosed_compl))
          (closedInvariantRestrict E hU hUo a) := by
  extract_lets instLC; intro a; ext y
  rw [unitClosedRestrict_apply, unitRestriction_apply, unitRestriction_apply,
    fourierCoeff_closedInvariantRestrict]
  refine (LineFiber.unitFiberEquiv E y.1).symm_apply_eq.mpr ?_
  rw [← twistLineFiberEquiv_unitFiberEquiv E hU.compl (Or.inr hUo.isClosed_compl) y,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The top invariant subgroupoid sequence is a complex:
`range (invariantInclusion E hU hUo) ⊆ ker (closedInvariantRestrict E hU hUo)`. -/
theorem range_invariantInclusion_subset_ker (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid U hU).objs) :=
      (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid Uᶜ hU.compl).objs) :=
      locallyCompactSpace_total_subgroupoid_of_isClosed
        (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    Set.range (invariantInclusion E hU hUo) ⊆
      {a : ReducedGroupoidCStar E | closedInvariantRestrict E hU hUo a = 0} := by
  extract_lets instLCU instLCF
  rw [range_invariantInclusion_eq]
  rintro a ha
  rw [Set.mem_ofPred_eq, ker_closedInvariantRestrict_iff]
  rintro δ hδ
  rw [mem_openSupport_iff] at hδ
  by_contra hδU
  have hclosed0 : IsClosed {b : ReducedGroupoidCStar E | fourierCoeff b δ = 0} :=
    isClosed_singleton.preimage (continuous_fourierCoeff_apply E δ)
  have ha0 : fourierCoeff a δ = 0 := closure_minimal (by
    rintro _ ⟨g, hg, rfl⟩
    rw [Set.mem_ofPred_eq, fourierCoeff_toReducedGroupoidCStar]
    exact by_contra fun hne ↦ hδU (hg (subset_closure hne))) hclosed0 ha
  exact hδ ha0

/-- Failure of exactness of `C_r^*(Σ|_{G_U}; G_U) → C_r^*(Σ; G) → C_r^*(Σ|_{G_F}; G_F)`
at the middle term is equivalent to the existence of `a ∈ C_r^*(Σ; G)` with `supp(a) ⊆ G_U` and
`a ∉ closure (C_c(Σ|_{G_U}; G_U))` (`main.tex:418-420`). -/
theorem range_invariantInclusion_ne_ker_iff (E : Twist G) {U : Set G} (hU : IsInvariant G U)
    (hUo : IsOpen U) :
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid U hU).objs) :=
      (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid Uᶜ hU.compl).objs) :=
      locallyCompactSpace_total_subgroupoid_of_isClosed
        (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    Set.range (invariantInclusion E hU hUo) ≠
      {a : ReducedGroupoidCStar E | closedInvariantRestrict E hU hUo a = 0} ↔
      ∃ a : ReducedGroupoidCStar E,
        openSupport E a ⊆ (invariantSubgroupoid U hU).arrowSet ∧
          a ∉ closure (sectionsSupportedIn E (invariantSubgroupoid U hU).arrowSet) := by
  extract_lets instLCU instLCF
  have hsub := range_invariantInclusion_subset_ker E hU hUo
  rw [range_invariantInclusion_eq] at hsub ⊢
  constructor
  · intro hne
    have hnot : ¬ ({a : ReducedGroupoidCStar E | closedInvariantRestrict E hU hUo a = 0} ⊆
        closure (sectionsSupportedIn E (invariantSubgroupoid U hU).arrowSet)) :=
      fun h ↦ hne (Set.Subset.antisymm hsub h)
    obtain ⟨a, ha_ker, ha_nmem⟩ := Set.not_subset.mp hnot
    exact ⟨a, (ker_closedInvariantRestrict_iff E hU hUo a).mp ha_ker, ha_nmem⟩
  · rintro ⟨a, ha_supp, ha_nmem⟩ heq
    exact ha_nmem (heq ▸ (ker_closedInvariantRestrict_iff E hU hUo a).mpr ha_supp)

end UnitSequenceAndDiagram

section HLSExample2_4

/-- **Example 2.4 of Fuller--Karmakar (`\label{ex: HLS}`, `main.tex:423-438`)**: for the
non-amenable free group $\mathbb{F}_2$ and its $2$-adic Sanov congruence subgroups, the HLS groupoid
$G_{\mathrm{HLS}} = \bigsqcup_{n \in \mathbb{N} \cup \{\infty\}} \Gamma_n$ admits an explicit
element $a_{\mathrm{HLS}} \in C_r^*(G_{\mathrm{HLS}})$ whose open support lies in the open
invariant subgroupoid $G_{\mathbb{N}} = \mathrm{ker}(\phi)$, yet $a_{\mathrm{HLS}}$ does not lie
in the image $\overline{C_c(G_{\mathbb{N}})}^{\|\cdot\|_r}$ of $C_r^*(G_{\mathbb{N}})$, witnessing
non-exactness of the invariant subgroupoid sequence, failure of Question 1, and non-amenability of
$G_{\mathrm{HLS}}$. -/
theorem hlsFreeGroup_openSupport_counterexample :
    let _ : CategoryTheory.Groupoid HLSFreeGroupTwo := CategoryTheory.Groupoid.ofIsGroupoid
    let E := Twist.trivial HLSFreeGroupTwo
    let U : Set HLSFreeGroupTwo := {x | x.toOnePoint ≠ OnePoint.infty}
    have hU : IsInvariant HLSFreeGroupTwo U :=
      isInvariant_hlsOpenInvariantSubgroupoid (FreeGroup (Fin 2)) freeGroupFinTwoCongruence
    have hUo : IsOpen U := isClosed_singleton.isOpen_compl.preimage continuous_induced_dom
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid U hU).objs) :=
      (isOpenSubgroupoid_invariantSubgroupoid hU hUo).locallyCompactSpace_total
    let _ : LocallyCompactSpace (Quiver.Total (invariantSubgroupoid Uᶜ hU.compl).objs) :=
      locallyCompactSpace_total_subgroupoid_of_isClosed
        (isClosed_arrowSet_invariantSubgroupoid hU.compl hUo.isClosed_compl)
    (∀ [TopologicalSpace (FreeGroup (Fin 2))] [DiscreteTopology (FreeGroup (Fin 2))]
      [IsTopologicalGroup (FreeGroup (Fin 2))], ¬ TauCeti.Amenable (FreeGroup (Fin 2))) ∧
    (∀ [TopologicalSpace (FreeGroup (Fin 2))] [IsTopologicalGroup (FreeGroup (Fin 2))]
      [DiscreteTopology (FreeGroup (Fin 2))],
        ¬ IsTopologicallyAmenable (SingleObj (FreeGroup (Fin 2)))) ∧
    openSupport E hlsNonApproxElement ⊆ (invariantSubgroupoid U hU).arrowSet ∧
    closedInvariantRestrict E hU hUo hlsNonApproxElement = 0 ∧
    hlsNonApproxElement ∉ Set.range (invariantInclusion E hU hUo) ∧
    hlsNonApproxElement ∉ closure (sectionsSupportedIn E (invariantSubgroupoid U hU).arrowSet) ∧
    Set.range (invariantInclusion E hU hUo) ≠
      {a : ReducedGroupoidCStar E | closedInvariantRestrict E hU hUo a = 0} ∧
    ¬ OpenSupportApproximation E hlsNonApproxElement ∧
    ¬ OpenSupportQuestion E ∧
    ¬ IsTopologicallyAmenable HLSFreeGroupTwo := by
  intro _ E U hU hUo _ _
  have hnam : ∀ [TopologicalSpace (FreeGroup (Fin 2))] [DiscreteTopology (FreeGroup (Fin 2))]
      [IsTopologicalGroup (FreeGroup (Fin 2))], ¬ TauCeti.Amenable (FreeGroup (Fin 2)) := by
    intro _ _ _; exact TauCeti.not_amenable_freeGroup
  have hnam_single : ∀ [TopologicalSpace (FreeGroup (Fin 2))]
      [IsTopologicalGroup (FreeGroup (Fin 2))] [DiscreteTopology (FreeGroup (Fin 2))],
      ¬ IsTopologicallyAmenable (SingleObj (FreeGroup (Fin 2))) := by
    intro _ _ _; exact not_isTopologicallyAmenable_singleObj_freeGroup (Fin 2)
  have h_arrow : (invariantSubgroupoid U hU).arrowSet =
      hlsOpenInvariantSubgroupoid (FreeGroup (Fin 2)) freeGroupFinTwoCongruence := by
    ext γ; simp [U]
  have hsupp : openSupport E hlsNonApproxElement ⊆ (invariantSubgroupoid U hU).arrowSet := by
    rw [h_arrow]; exact openSupport_hlsNonApproxElement
  have hker : closedInvariantRestrict E hU hUo hlsNonApproxElement = 0 :=
    (ker_closedInvariantRestrict_iff E hU hUo hlsNonApproxElement).mpr hsupp
  have hnmem : hlsNonApproxElement ∉
      closure (sectionsSupportedIn E (invariantSubgroupoid U hU).arrowSet) := by
    rw [h_arrow]; exact not_mem_closure_sectionsSupportedIn_hlsNonApproxElement
  have hnrange : hlsNonApproxElement ∉ Set.range (invariantInclusion E hU hUo) := by
    rwa [range_invariantInclusion_eq]
  have hne : Set.range (invariantInclusion E hU hUo) ≠
      {a : ReducedGroupoidCStar E | closedInvariantRestrict E hU hUo a = 0} :=
    (range_invariantInclusion_ne_ker_iff E hU hUo).mpr ⟨hlsNonApproxElement, hsupp, hnmem⟩
  have hnapprox : ¬ OpenSupportApproximation E hlsNonApproxElement := fun h ↦
    hnmem (closure_mono (sectionsSupportedIn_mono hsupp) h)
  have hnq : ¬ OpenSupportQuestion E := fun hq ↦ hnapprox (hq hlsNonApproxElement)
  have hnhls : ¬ IsTopologicallyAmenable HLSFreeGroupTwo := fun hamen ↦
    hnq (amenable_openSupportQuestion hamen E)
  exact ⟨hnam, hnam_single, hsupp, hker, hnrange, hnmem, hne, hnapprox, hnq, hnhls⟩

end HLSExample2_4

end Papers.arxiv_2412_05410
