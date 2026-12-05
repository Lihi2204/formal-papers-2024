module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jean Goubault-Larrecq,
"A Few Projective Classes of (Non-Hausdorff) Topological Spaces",
arXiv:2404.18614 (v2), https://arxiv.org/abs/2404.18614v2.
Original paper copyright (c) 2024 Jean Goubault-Larrecq (with Open Access CC-BY notice applied
by the author), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2404_18614.Coherence
public import Papers.arxiv_2404_18614.KnijnenburgCohExample
public import Papers.arxiv_2404_18614.KnijnenburgCohEpExample

import Mathlib.Topology.Category.TopCat.ULift

/-!
# Projectivity of Locally Strongly Sober and Strongly Sober Spaces

This module formalizes Section 5 of Jean Goubault-Larrecq,
*A Few Projective Classes of (Non-Hausdorff) Topological Spaces* (`arXiv:2404.18614v2`), proving
that locally strongly sober spaces and strongly sober spaces form projective classes in `TopCat`,
recording the ultrafilter limit-set characterization on projective limits,
and showing via the original and modified Knijnenburg projective systems that neither coherence
nor sobriety can be omitted from weak Hausdorffness preservation.

## Main declarations

* **Projectivity of locally strongly sober and strongly sober spaces**:
  - `Papers.arxiv_2404_18614.weaklyHausdorffSpace_directedInverseLimit_of_sober_coherent`,
    `Papers.arxiv_2404_18614.locallyStronglySoberSpace_directedInverseLimit_of_sober`,
    `Papers.arxiv_2404_18614.stronglySoberSpace_directedInverseLimit_of_sober`: concrete directed
    projective limits of locally strongly sober (respectively strongly sober) spaces are locally
    strongly sober (respectively strongly sober).
  - `Papers.arxiv_2404_18614.locallyStronglySoberSpace_of_isLimit`,
    `Papers.arxiv_2404_18614.stronglySoberSpace_of_isLimit`: categorical limit-cone versions.
  - `Papers.arxiv_2404_18614.isProjectiveClass_locallyStronglySoberClass`,
    `Papers.arxiv_2404_18614.isProjectiveClass_stronglySoberClass`: `locallyStronglySoberClass`
    and `stronglySoberClass` form projective classes in `TopCat.{u}`.
* **Ultrafilter limit set on projective limits**:
  - `Papers.arxiv_2404_18614.ultrafilterLimSet_directedInverseLimit_eq_iInter`: if each projected
    ultrafilter $\pi_i[\mathcal{U}]$ has limit set $\overline{\{x_i\}}$, then
    $\lim \mathcal{U} = \bigcap_{i \in I} \pi_i^{-1}(\overline{\{x_i\}})$.
* **Failure of $\omega$-projectivity without coherence**:
  - `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_weaklyHausdorffClass`,
    `Papers.arxiv_2404_18614.not_isProjectiveClass_weaklyHausdorffClass`,
    `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_weaklyHausdorffCompactClass`,
    `Papers.arxiv_2404_18614.not_isProjectiveClass_weaklyHausdorffCompactClass`,
    `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_weaklyHausdorffSoberClass`,
    `Papers.arxiv_2404_18614.not_isProjectiveClass_weaklyHausdorffSoberClass`,
    `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_weaklyHausdorffCompactSoberClass`,
    `Papers.arxiv_2404_18614.not_isProjectiveClass_weaklyHausdorffCompactSoberClass`, and
    `Papers.arxiv_2404_18614.exists_epSystem_not_weaklyHausdorff_of_compact_sober`.
* **Failure of $\omega$-projectivity without sobriety**:
  - `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_coherentWeaklyHausdorffClass`,
    `Papers.arxiv_2404_18614.not_isProjectiveClass_coherentWeaklyHausdorffClass`,
    `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_compactCoherentWeaklyHausdorffClass`,
    `Papers.arxiv_2404_18614.not_isProjectiveClass_compactCoherentWeaklyHausdorffClass`,
    `Papers.arxiv_2404_18614.exists_omegaSystem_not_weaklyHausdorff_of_compact_coherent`, and
    `Papers.arxiv_2404_18614.exists_epSystem_not_weaklyHausdorff_of_compact_coherent`.

## Source correspondence

* `projlim.tex` (`arXiv:2404.18614v2`), Section 5:
  - `\label{thm:projective:lssober}`:
    `Papers.arxiv_2404_18614.weaklyHausdorffSpace_directedInverseLimit_of_sober_coherent`,
    `Papers.arxiv_2404_18614.locallyStronglySoberSpace_directedInverseLimit_of_sober`,
    `Papers.arxiv_2404_18614.stronglySoberSpace_directedInverseLimit_of_sober`,
    `Papers.arxiv_2404_18614.locallyStronglySoberSpace_of_isLimit`,
    `Papers.arxiv_2404_18614.stronglySoberSpace_of_isLimit`,
    `Papers.arxiv_2404_18614.isProjectiveClass_locallyStronglySoberClass`,
    `Papers.arxiv_2404_18614.isProjectiveClass_stronglySoberClass`.
  - `\label{rem:limU}`:
    `Papers.arxiv_2404_18614.ultrafilterLimSet_directedInverseLimit_eq_iInter`.
  - `\label{corl:wH:proj}`:
    `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_weaklyHausdorffClass` through
    `Papers.arxiv_2404_18614.exists_epSystem_not_weaklyHausdorff_of_compact_sober`.
  - `\label{corl:wH:proj:coh}`:
    `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_coherentWeaklyHausdorffClass` through
    `Papers.arxiv_2404_18614.exists_epSystem_not_weaklyHausdorff_of_compact_coherent`.

## Formalization notes

See `Papers/arxiv_2404_18614/README.md` (`## Formalization Notes`): Example 5.3's stages $(X'_n)$
do not form an ep-system (`not_isEpProjection_knijnenburgCohStageProj`,
`not_isEpSystem_knijnenburgCohDiagram`), while Corollary 5.4's ep-system statement holds via the
repaired ep-system $(X''_n, e_{mn}, p_{mn})$ in `Papers.arxiv_2404_18614.KnijnenburgCohEpExample`
(`exists_epSystem_not_weaklyHausdorff_of_compact_coherent`).
-/

public section

namespace Papers.arxiv_2404_18614

open CategoryTheory CategoryTheory.Limits Filter Function Opposite Set TopologicalSpace Topology
open PaperLib PaperLib.TopologicalSpace

universe u v w

/-! ### 1. Projectivity of Locally Strongly Sober and Strongly Sober Spaces -/

section LocallyStronglySoberProjective

/-- Any continuous functorial directed inverse limit of coherent, Keimel--Lawson weakly Hausdorff
sober spaces over a nonempty directed preorder is Keimel--Lawson weakly Hausdorff. -/
theorem weaklyHausdorffSpace_directedInverseLimit_of_sober_coherent
    {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {X : I → Type w} [∀ i, TopologicalSpace (X i)]
    [∀ i, QuasiSober (X i)] [∀ i, T0Space (X i)]
    [∀ i, IsCoherentSpace (X i)] [∀ i, WeaklyHausdorffSpace (X i)]
    {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i}
    (hp_id : ∀ (i : I) (x : X i), p le_rfl x = x)
    (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x))
    (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h)) :
    WeaklyHausdorffSpace (Topology.DirectedInverseLimit X p) where
  exists_open_superset_inter_subset Q Q' W hQ hQ' hW hsub := by
    have hcoh : IsCoherentSpace (Topology.DirectedInverseLimit X p) :=
      isCoherentSpace_directedInverseLimit_of_sober hp_id hp_comp hp_cont
    have hQQ' : IsCompactSaturated (Q ∩ Q') := hQ.inter hQ'
    have hdecomp := directedInverseLimit_open_decomposition hp_cont hW
    obtain ⟨F, hFcov⟩ := hQQ'.isCompact.elim_finite_subcover
      (fun k ↦ Topology.DirectedInverseLimit.proj k ⁻¹'
        Topology.DirectedInverseLimit.maxOpenBelow W k)
      (fun k ↦ (hdecomp.1 k).preimage (Topology.DirectedInverseLimit.continuous_proj k))
      (hdecomp.2.2.2.2.2 ▸ hsub)
    obtain ⟨i, hiF⟩ := hdecomp.2.2.2.2.1.finset_le F
    have hi_sub : Q ∩ Q' ⊆ Topology.DirectedInverseLimit.proj i ⁻¹'
        Topology.DirectedInverseLimit.maxOpenBelow W i := fun x hx ↦ by
      obtain ⟨k, hkF, hxk⟩ := mem_iUnion₂.mp (hFcov hx)
      exact hiF k hkF hxk
    let Wᵢ : Set (X i) := Topology.DirectedInverseLimit.maxOpenBelow W i
    let Q₁ : ∀ k : I, Set (X k) := fun k ↦ nhdsKer (Topology.DirectedInverseLimit.proj k '' Q)
    let Q₂ : ∀ k : I, Set (X k) := fun k ↦ nhdsKer (Topology.DirectedInverseLimit.proj k '' Q')
    let S : ∀ k : I, Set (X k) := fun k ↦ Q₁ k ∩ Q₂ k
    have hS_cs : ∀ k : I, IsCompactSaturated (S k) := fun k ↦
      (isCompactSaturated_nhdsKer_image_proj hQ.isCompact k).inter
        (isCompactSaturated_nhdsKer_image_proj hQ'.isCompact k)
    have hS_maps : ∀ ⦃k l : I⦄ (h : k ≤ l), p h '' S l ⊆ S k := by
      rintro k l h _ ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
      exact ⟨bond_image_nhdsKer_image_proj_subset hp_cont Q h (mem_image_of_mem (p h) hz₁),
        bond_image_nhdsKer_image_proj_subset hp_cont Q' h (mem_image_of_mem (p h) hz₂)⟩
    have hinter_eq :
        Q ∩ Q' = {x : Topology.DirectedInverseLimit X p | ∀ k : I, x.1 k ∈ S k} := by
      rw [eq_directedInverseLimit_subspace_of_isCompactSaturated hp_id hp_comp hp_cont hQ,
        eq_directedInverseLimit_subspace_of_isCompactSaturated hp_id hp_comp hp_cont hQ']
      ext x
      exact forall_and.symm
    have hS_comp : ∀ k : I, CompactSpace (S k) := fun k ↦
      isCompact_iff_compactSpace.mp (hS_cs k).isCompact
    have hS_sober : ∀ k : I, QuasiSober (S k) := fun k ↦
      (sober_of_stableUnderGeneralization (hS_cs k).stableUnderGeneralization).1
    have hS_t0 : ∀ k : I, T0Space (S k) := fun k ↦
      (sober_of_stableUnderGeneralization (hS_cs k).stableUnderGeneralization).2
    let Uᵢ : Set (S i) := Subtype.val ⁻¹' Wᵢ
    have hUᵢ_open : IsOpen Uᵢ := (hdecomp.1 i).preimage continuous_subtype_val
    have hUᵢ_proj : nhdsKer (Topology.DirectedInverseLimit.proj
        (P := fun k ↦ S k) (f := subspaceBond hS_maps) i '' Set.univ) ⊆ Uᵢ := by
      refine nhdsKer_minimal ?_ hUᵢ_open
      rintro _ ⟨u, _, rfl⟩
      let z := (directedInverseLimitSubspaceHomeomorph hS_maps).symm u
      have hzQQ' : z.1 ∈ Q ∩ Q' := hinter_eq.symm ▸ z.2
      exact hi_sub hzQQ'
    obtain ⟨j, hij, hj_sub⟩ :=
      @steenrod_open_neighborhood_descent I _ _ (fun k ↦ S k) _ hS_comp hS_sober hS_t0
        (subspaceBond hS_maps) (subspaceBond_id hS_maps hp_id)
        (fun _ _ _ hij hjk y ↦ subspaceBond_comp hS_maps hp_comp hij hjk y)
        (fun _ _ h ↦ continuous_subspaceBond hS_maps hp_cont h) i Uᵢ hUᵢ_open hUᵢ_proj
    have hSj_sub : Q₁ j ∩ Q₂ j ⊆ p hij ⁻¹' Wᵢ := fun x hx ↦
      hj_sub (subset_nhdsKer (mem_image_of_mem
        (subspaceBond hS_maps hij) (mem_univ (⟨x, hx⟩ : S j))))
    obtain ⟨U, V, hUo, hVo, hQ₁U, hQ₂V, hUVW⟩ :=
      WeaklyHausdorffSpace.exists_open_superset_inter_subset
        (isCompactSaturated_nhdsKer_image_proj hQ.isCompact j)
        (isCompactSaturated_nhdsKer_image_proj hQ'.isCompact j)
        ((hdecomp.1 i).preimage (hp_cont hij)) hSj_sub
    refine ⟨Topology.DirectedInverseLimit.proj j ⁻¹' U,
      Topology.DirectedInverseLimit.proj j ⁻¹' V,
      hUo.preimage (Topology.DirectedInverseLimit.continuous_proj j),
      hVo.preimage (Topology.DirectedInverseLimit.continuous_proj j),
      fun x hxQ ↦ hQ₁U (subset_nhdsKer (mem_image_of_mem _ hxQ)),
      fun x hxQ' ↦ hQ₂V (subset_nhdsKer (mem_image_of_mem _ hxQ')), ?_⟩
    rintro x ⟨hxU, hxV⟩
    have hpx : p hij (x.1 j) ∈ Wᵢ := hUVW ⟨hxU, hxV⟩
    rw [x.bond hij] at hpx
    exact hdecomp.2.1 i hpx

/-- Every continuous functorial directed inverse limit of locally strongly sober spaces over a
nonempty directed preorder is locally strongly sober. -/
theorem locallyStronglySoberSpace_directedInverseLimit_of_sober
    {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {X : I → Type w} [∀ i, TopologicalSpace (X i)] [∀ i, LocallyStronglySoberSpace (X i)]
    {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i}
    (hp_id : ∀ (i : I) (x : X i), p le_rfl x = x)
    (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x))
    (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h)) :
    LocallyStronglySoberSpace (Topology.DirectedInverseLimit X p) := by
  have : ∀ i, QuasiSober (X i) := fun _ ↦ LocallyStronglySoberSpace.toQuasiSober
  have : ∀ i, T0Space (X i) := fun _ ↦ LocallyStronglySoberSpace.toT0Space
  have : ∀ i, IsCoherentSpace (X i) := fun _ ↦ inferInstance
  have : ∀ i, WeaklyHausdorffSpace (X i) := fun _ ↦ inferInstance
  exact locallyStronglySoberSpace_iff_sober_coherent_weaklyHausdorff.mpr
    ⟨Topology.quasiSober_directedInverseLimit hp_cont, inferInstance,
      isCoherentSpace_directedInverseLimit_of_sober hp_id hp_comp hp_cont,
      weaklyHausdorffSpace_directedInverseLimit_of_sober_coherent hp_id hp_comp hp_cont⟩

/-- Every continuous functorial directed inverse limit of strongly sober spaces over a nonempty
directed preorder is strongly sober. -/
theorem stronglySoberSpace_directedInverseLimit_of_sober
    {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {X : I → Type w} [∀ i, TopologicalSpace (X i)] [∀ i, StronglySoberSpace (X i)]
    {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i}
    (hp_id : ∀ (i : I) (x : X i), p le_rfl x = x)
    (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x))
    (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h)) :
    StronglySoberSpace (Topology.DirectedInverseLimit X p) := by
  have : ∀ i, CompactSpace (X i) := fun _ ↦ StronglySoberSpace.toCompactSpace
  have : ∀ i, LocallyStronglySoberSpace (X i) := fun _ ↦ inferInstance
  have : ∀ i, QuasiSober (X i) := fun _ ↦ LocallyStronglySoberSpace.toQuasiSober
  have : ∀ i, T0Space (X i) := fun _ ↦ LocallyStronglySoberSpace.toT0Space
  have : CompactSpace (Topology.DirectedInverseLimit X p) :=
    Topology.compactSpace_directedInverseLimit_of_sober hp_id hp_comp hp_cont
  exact stronglySoberSpace_iff_locallyStronglySober_and_compact.mpr
    ⟨locallyStronglySoberSpace_directedInverseLimit_of_sober hp_id hp_comp hp_cont, inferInstance⟩

/-- Categorical limit-cone version of local strong sobriety preservation: the vertex `c.pt` of
any limit cone `c` over a directed projective diagram `F : Iᵒᵖ ⥤ TopCat.{u}` of locally strongly
sober spaces is locally strongly sober. -/
theorem locallyStronglySoberSpace_of_isLimit
    {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {F : Iᵒᵖ ⥤ TopCat.{u}} [∀ i : Iᵒᵖ, LocallyStronglySoberSpace (F.obj i)]
    {c : Cone F} (hc : IsLimit c) :
    LocallyStronglySoberSpace c.pt := by
  let X : I → Type u := fun i ↦ F.obj (op i)
  let p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i := fun ⦃_ _⦄ h ↦ F.map (homOfLE h).op
  have hp_id : ∀ (i : I) (x : X i), p le_rfl x = x := fun i x ↦ by
    change F.map (𝟙 (op i)) x = x; rw [F.map_id]; rfl
  have hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x) := fun _ _ _ hij hjk x ↦ by
    change F.map ((homOfLE hjk).op ≫ (homOfLE hij).op) x =
      F.map (homOfLE hij).op (F.map (homOfLE hjk).op x)
    rw [F.map_comp]; rfl
  have hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h) := fun _ _ h ↦
    (F.map (homOfLE h).op).hom.continuous
  have : LocallyStronglySoberSpace (Topology.DirectedInverseLimit X p) :=
    locallyStronglySoberSpace_directedInverseLimit_of_sober hp_id hp_comp hp_cont
  exact LocallyStronglySoberSpace.homeomorph
    (TopCat.homeomorphDirectedInverseLimitOfIsLimit hc).symm

/-- Categorical limit-cone version of strong sobriety preservation: the vertex `c.pt` of any
limit cone `c` over a directed projective diagram `F : Iᵒᵖ ⥤ TopCat.{u}` of strongly sober spaces
is strongly sober. -/
theorem stronglySoberSpace_of_isLimit
    {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {F : Iᵒᵖ ⥤ TopCat.{u}} [∀ i : Iᵒᵖ, StronglySoberSpace (F.obj i)]
    {c : Cone F} (hc : IsLimit c) :
    StronglySoberSpace c.pt := by
  let X : I → Type u := fun i ↦ F.obj (op i)
  let p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i := fun ⦃_ _⦄ h ↦ F.map (homOfLE h).op
  have hp_id : ∀ (i : I) (x : X i), p le_rfl x = x := fun i x ↦ by
    change F.map (𝟙 (op i)) x = x; rw [F.map_id]; rfl
  have hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x) := fun _ _ _ hij hjk x ↦ by
    change F.map ((homOfLE hjk).op ≫ (homOfLE hij).op) x =
      F.map (homOfLE hij).op (F.map (homOfLE hjk).op x)
    rw [F.map_comp]; rfl
  have hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h) := fun _ _ h ↦
    (F.map (homOfLE h).op).hom.continuous
  have : StronglySoberSpace (Topology.DirectedInverseLimit X p) :=
    stronglySoberSpace_directedInverseLimit_of_sober hp_id hp_comp hp_cont
  exact StronglySoberSpace.homeomorph (TopCat.homeomorphDirectedInverseLimitOfIsLimit hc).symm

/-- Locally strongly sober spaces form a projective class in `TopCat.{u}`. -/
theorem isProjectiveClass_locallyStronglySoberClass :
    IsProjectiveClass locallyStronglySoberClass.{u} := by
  refine (isProjectiveClass_iff_directedInverseLimit locallyStronglySoberClass.{u}).mpr ?_
  intro I _ _ _ X _ p hp_id hp_comp hp_cont hX
  have : ∀ i : I, LocallyStronglySoberSpace (X i) :=
    fun i ↦ (locallyStronglySoberClass_apply _).mp (hX i)
  exact (locallyStronglySoberClass_apply _).mpr
    (locallyStronglySoberSpace_directedInverseLimit_of_sober hp_id hp_comp hp_cont)

/-- Strongly sober spaces form a projective class in `TopCat.{u}`. -/
theorem isProjectiveClass_stronglySoberClass :
    IsProjectiveClass stronglySoberClass.{u} := by
  refine (isProjectiveClass_iff_directedInverseLimit stronglySoberClass.{u}).mpr ?_
  intro I _ _ _ X _ p hp_id hp_comp hp_cont hX
  have : ∀ i : I, StronglySoberSpace (X i) :=
    fun i ↦ (stronglySoberClass_apply _).mp (hX i)
  exact (stronglySoberClass_apply _).mpr
    (stronglySoberSpace_directedInverseLimit_of_sober hp_id hp_comp hp_cont)

end LocallyStronglySoberProjective

/-! ### 2. Ultrafilter Limit Set on Projective Limits -/

section UltrafilterLimitRemark

/-- On a directed inverse limit `Topology.DirectedInverseLimit X p`, if each pushed-forward
ultrafilter $\pi_i[\mathcal{U}]$ has limit set $\overline{\{x_i\}}$ (`closure {x i}`), then the
limit set $\lim \mathcal{U}$ equals $\bigcap_{i \in I} \pi_i^{-1}(\overline{\{x_i\}})$. -/
theorem ultrafilterLimSet_directedInverseLimit_eq_iInter
    {I : Type v} [Preorder I]
    {X : I → Type w} [∀ i, TopologicalSpace (X i)]
    {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i}
    (𝒰 : Ultrafilter (Topology.DirectedInverseLimit X p))
    (x : ∀ i : I, X i)
    (hx : ∀ i : I,
      ultrafilterLimSet (𝒰.map (Topology.DirectedInverseLimit.proj i)) =
        closure ({x i} : Set (X i))) :
    ultrafilterLimSet 𝒰 =
      ⋂ i : I, Topology.DirectedInverseLimit.proj i ⁻¹' closure ({x i} : Set (X i)) := by
  ext z
  simp only [mem_ultrafilterLimSet_iff, mem_iInter, mem_preimage, ← hx, Ultrafilter.coe_map]
  constructor
  · intro hzlim i
    exact (Filter.map_mono hzlim).trans
      (Topology.DirectedInverseLimit.continuous_proj i).continuousAt
  · intro hproj
    have ht : (inferInstance : TopologicalSpace (Topology.DirectedInverseLimit X p)) =
        ⨅ i : I, TopologicalSpace.induced (Topology.DirectedInverseLimit.proj i)
          (inferInstance : TopologicalSpace (X i)) := by
      change TopologicalSpace.induced Subtype.val Pi.topologicalSpace = _
      rw [Pi.topologicalSpace, induced_iInf]
      exact iInf_congr fun _ ↦ induced_compose
    have hnhds : 𝓝 z = ⨅ i : I,
        Filter.comap (Topology.DirectedInverseLimit.proj i)
          (𝓝 (Topology.DirectedInverseLimit.proj i z)) := by
      change @nhds _ inferInstance z = _
      rw [ht, nhds_iInf]
      exact iInf_congr fun i ↦ nhds_induced (Topology.DirectedInverseLimit.proj i) z
    rw [hnhds]
    exact le_iInf fun i ↦ Filter.map_le_iff_le_comap.mp (hproj i)

end UltrafilterLimitRemark

/-! ### 3. Failure of $\omega$-Projectivity Without Coherence -/

section NonProjectivityWithoutCoherence

private lemma quasiSober_of_homeomorph {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (h : QuasiSober α) (e : α ≃ₜ β) : QuasiSober β :=
  have : QuasiSober α := h
  e.symm.isClosedEmbedding.quasiSober

private lemma not_isOmegaProjectiveClass_of_knijnenburg {P : ObjectProperty TopCat.{u}}
    (hstage : ∀ n : ℕ, P (TopCat.uliftFunctor.{u, 0}.obj (knijnenburgDiagram.obj (op n))))
    (hlim : ¬ P (TopCat.uliftFunctor.{u, 0}.obj knijnenburgCone.pt)) :
    ¬ IsOmegaProjectiveClass P :=
  not_isOmegaProjectiveClass_of_small_index (I := ℕ)
    (HasCountableCofinal.of_countable ℕ)
    (hc := isLimitOfPreserves TopCat.uliftFunctor.{u, 0} isLimitKnijnenburgCone)
    hstage hlim

/-- The class of Keimel--Lawson weakly Hausdorff spaces in `TopCat.{u}` is not $\omega$-projective,
witnessed by the universe-lifted Knijnenburg diagram
`knijnenburgDiagram ⋙ TopCat.uliftFunctor.{u, 0}`. -/
theorem not_isOmegaProjectiveClass_weaklyHausdorffClass :
    ¬ IsOmegaProjectiveClass weaklyHausdorffClass.{u} := by
  refine not_isOmegaProjectiveClass_of_knijnenburg (fun n ↦ ?_) ?_
  · rw [weaklyHausdorffClass_apply]
    have : WeaklyHausdorffSpace (knijnenburgDiagram.obj (op n)) :=
      (compact_sober_weaklyHausdorff_knijnenburgStage n).2.2.2
    exact WeaklyHausdorffSpace.homeomorph (knijnenburgDiagram.obj (op n)).uliftFunctorObjHomeo
  · rw [weaklyHausdorffClass_apply]
    intro hwH
    exact not_weaklyHausdorffSpace_knijnenburg
      ((weaklyHausdorffSpace_congr knijnenburgCone.pt.uliftFunctorObjHomeo).mpr hwH)

/-- The class of Keimel--Lawson weakly Hausdorff spaces in `TopCat.{u}` is not projective. -/
theorem not_isProjectiveClass_weaklyHausdorffClass :
    ¬ IsProjectiveClass weaklyHausdorffClass.{u} :=
  fun h ↦ not_isOmegaProjectiveClass_weaklyHausdorffClass h.isOmegaProjectiveClass

/-- The class of Keimel--Lawson weakly Hausdorff compact spaces in `TopCat.{u}` is not
$\omega$-projective. -/
theorem not_isOmegaProjectiveClass_weaklyHausdorffCompactClass :
    ¬ IsOmegaProjectiveClass weaklyHausdorffCompactClass.{u} := by
  refine not_isOmegaProjectiveClass_of_knijnenburg (fun n ↦ ?_) ?_
  · rw [weaklyHausdorffCompactClass_apply]
    have hstage := compact_sober_weaklyHausdorff_knijnenburgStage n
    have : CompactSpace (knijnenburgDiagram.obj (op n)) := hstage.1
    have : WeaklyHausdorffSpace (knijnenburgDiagram.obj (op n)) := hstage.2.2.2
    exact ⟨WeaklyHausdorffSpace.homeomorph (knijnenburgDiagram.obj (op n)).uliftFunctorObjHomeo,
      (knijnenburgDiagram.obj (op n)).uliftFunctorObjHomeo.compactSpace⟩
  · rw [weaklyHausdorffCompactClass_apply]
    rintro ⟨hwH, _⟩
    exact not_weaklyHausdorffSpace_knijnenburg
      ((weaklyHausdorffSpace_congr knijnenburgCone.pt.uliftFunctorObjHomeo).mpr hwH)

/-- The class of Keimel--Lawson weakly Hausdorff compact spaces in `TopCat.{u}` is not
projective. -/
theorem not_isProjectiveClass_weaklyHausdorffCompactClass :
    ¬ IsProjectiveClass weaklyHausdorffCompactClass.{u} :=
  fun h ↦ not_isOmegaProjectiveClass_weaklyHausdorffCompactClass h.isOmegaProjectiveClass

/-- The class of Keimel--Lawson weakly Hausdorff sober spaces in `TopCat.{u}` is not
$\omega$-projective. -/
theorem not_isOmegaProjectiveClass_weaklyHausdorffSoberClass :
    ¬ IsOmegaProjectiveClass weaklyHausdorffSoberClass.{u} := by
  refine not_isOmegaProjectiveClass_of_knijnenburg (fun n ↦ ?_) ?_
  · rw [weaklyHausdorffSoberClass_apply]
    have hstage := compact_sober_weaklyHausdorff_knijnenburgStage n
    have : T0Space (knijnenburgDiagram.obj (op n)) := hstage.2.2.1
    have : WeaklyHausdorffSpace (knijnenburgDiagram.obj (op n)) := hstage.2.2.2
    exact ⟨WeaklyHausdorffSpace.homeomorph (knijnenburgDiagram.obj (op n)).uliftFunctorObjHomeo,
      quasiSober_of_homeomorph hstage.2.1 (knijnenburgDiagram.obj (op n)).uliftFunctorObjHomeo,
      (knijnenburgDiagram.obj (op n)).uliftFunctorObjHomeo.t0Space⟩
  · rw [weaklyHausdorffSoberClass_apply]
    rintro ⟨hwH, _, _⟩
    exact not_weaklyHausdorffSpace_knijnenburg
      ((weaklyHausdorffSpace_congr knijnenburgCone.pt.uliftFunctorObjHomeo).mpr hwH)

/-- The class of Keimel--Lawson weakly Hausdorff sober spaces in `TopCat.{u}` is not
projective. -/
theorem not_isProjectiveClass_weaklyHausdorffSoberClass :
    ¬ IsProjectiveClass weaklyHausdorffSoberClass.{u} :=
  fun h ↦ not_isOmegaProjectiveClass_weaklyHausdorffSoberClass h.isOmegaProjectiveClass

/-- The class of Keimel--Lawson weakly Hausdorff compact sober spaces in `TopCat.{u}` is not
$\omega$-projective. -/
theorem not_isOmegaProjectiveClass_weaklyHausdorffCompactSoberClass :
    ¬ IsOmegaProjectiveClass weaklyHausdorffCompactSoberClass.{u} := by
  refine not_isOmegaProjectiveClass_of_knijnenburg (fun n ↦ ?_) ?_
  · rw [weaklyHausdorffCompactSoberClass_apply]
    have hstage := compact_sober_weaklyHausdorff_knijnenburgStage n
    have : CompactSpace (knijnenburgDiagram.obj (op n)) := hstage.1
    have : T0Space (knijnenburgDiagram.obj (op n)) := hstage.2.2.1
    have : WeaklyHausdorffSpace (knijnenburgDiagram.obj (op n)) := hstage.2.2.2
    exact ⟨WeaklyHausdorffSpace.homeomorph (knijnenburgDiagram.obj (op n)).uliftFunctorObjHomeo,
      (knijnenburgDiagram.obj (op n)).uliftFunctorObjHomeo.compactSpace,
      quasiSober_of_homeomorph hstage.2.1 (knijnenburgDiagram.obj (op n)).uliftFunctorObjHomeo,
      (knijnenburgDiagram.obj (op n)).uliftFunctorObjHomeo.t0Space⟩
  · rw [weaklyHausdorffCompactSoberClass_apply]
    rintro ⟨hwH, _, _, _⟩
    exact not_weaklyHausdorffSpace_knijnenburg
      ((weaklyHausdorffSpace_congr knijnenburgCone.pt.uliftFunctorObjHomeo).mpr hwH)

/-- The class of Keimel--Lawson weakly Hausdorff compact sober spaces in `TopCat.{u}` is not
projective. -/
theorem not_isProjectiveClass_weaklyHausdorffCompactSoberClass :
    ¬ IsProjectiveClass weaklyHausdorffCompactSoberClass.{u} :=
  fun h ↦ not_isOmegaProjectiveClass_weaklyHausdorffCompactSoberClass h.isOmegaProjectiveClass

/-- Even an $\omega$-projective limit of an ep-system of compact, sober, Keimel--Lawson weakly
Hausdorff spaces may fail to be Keimel--Lawson weakly Hausdorff. -/
theorem exists_epSystem_not_weaklyHausdorff_of_compact_sober :
    ∃ (F : ℕᵒᵖ ⥤ TopCat.{0}) (c : Cone F),
      Nonempty (IsLimit c) ∧ IsEpSystem F ∧
      (∀ n : ℕ, CompactSpace (F.obj (op n)) ∧ QuasiSober (F.obj (op n)) ∧
        T0Space (F.obj (op n)) ∧ WeaklyHausdorffSpace (F.obj (op n))) ∧
      ¬ WeaklyHausdorffSpace c.pt :=
  ⟨knijnenburgDiagram, knijnenburgCone, ⟨isLimitKnijnenburgCone⟩, isEpSystem_knijnenburgDiagram,
    fun n ↦ compact_sober_weaklyHausdorff_knijnenburgStage n,
    not_weaklyHausdorffSpace_knijnenburg⟩

end NonProjectivityWithoutCoherence

/-! ### 4. Failure of $\omega$-Projectivity Without Sobriety -/

section NonProjectivityWithoutSobriety

/-- The class of coherent Keimel--Lawson weakly Hausdorff spaces in `TopCat.{u}` is not
$\omega$-projective, witnessed by the universe-lifted modified Knijnenburg diagram
`knijnenburgCohDiagram ⋙ TopCat.uliftFunctor.{u, 0}`. -/
theorem not_isOmegaProjectiveClass_coherentWeaklyHausdorffClass :
    ¬ IsOmegaProjectiveClass coherentWeaklyHausdorffClass.{u} := by
  refine not_isOmegaProjectiveClass_of_small_index (I := ℕ)
    (HasCountableCofinal.of_countable ℕ)
    (hc := isLimitOfPreserves TopCat.uliftFunctor.{u, 0} isLimitKnijnenburgCohCone)
    (fun n ↦ ?_) ?_
  · rw [coherentWeaklyHausdorffClass_apply]
    have hstage := compact_coherent_weaklyHausdorff_knijnenburgCohStage n
    have : IsCoherentSpace (knijnenburgCohDiagram.obj (op n)) := hstage.2.1
    have : WeaklyHausdorffSpace (knijnenburgCohDiagram.obj (op n)) := hstage.2.2
    exact ⟨IsCoherentSpace.homeomorph (knijnenburgCohDiagram.obj (op n)).uliftFunctorObjHomeo,
      WeaklyHausdorffSpace.homeomorph (knijnenburgCohDiagram.obj (op n)).uliftFunctorObjHomeo⟩
  · rw [coherentWeaklyHausdorffClass_apply]
    rintro ⟨_, hwH⟩
    have h_down : WeaklyHausdorffSpace knijnenburgCohCone.pt :=
      (weaklyHausdorffSpace_congr knijnenburgCohCone.pt.uliftFunctorObjHomeo).mpr hwH
    exact not_weaklyHausdorffSpace_knijnenburgCohLimit h_down

/-- The class of coherent Keimel--Lawson weakly Hausdorff spaces in `TopCat.{u}` is not
projective. -/
theorem not_isProjectiveClass_coherentWeaklyHausdorffClass :
    ¬ IsProjectiveClass coherentWeaklyHausdorffClass.{u} :=
  fun h ↦ not_isOmegaProjectiveClass_coherentWeaklyHausdorffClass h.isOmegaProjectiveClass

/-- The class of compact, coherent, Keimel--Lawson weakly Hausdorff spaces in `TopCat.{u}` is not
$\omega$-projective. -/
theorem not_isOmegaProjectiveClass_compactCoherentWeaklyHausdorffClass :
    ¬ IsOmegaProjectiveClass compactCoherentWeaklyHausdorffClass.{u} := by
  refine not_isOmegaProjectiveClass_of_small_index (I := ℕ)
    (HasCountableCofinal.of_countable ℕ)
    (hc := isLimitOfPreserves TopCat.uliftFunctor.{u, 0} isLimitKnijnenburgCohCone)
    (fun n ↦ ?_) ?_
  · rw [compactCoherentWeaklyHausdorffClass_apply]
    have hstage := compact_coherent_weaklyHausdorff_knijnenburgCohStage n
    have : CompactSpace (knijnenburgCohDiagram.obj (op n)) := hstage.1
    have : IsCoherentSpace (knijnenburgCohDiagram.obj (op n)) := hstage.2.1
    have : WeaklyHausdorffSpace (knijnenburgCohDiagram.obj (op n)) := hstage.2.2
    exact ⟨(knijnenburgCohDiagram.obj (op n)).uliftFunctorObjHomeo.compactSpace,
      IsCoherentSpace.homeomorph (knijnenburgCohDiagram.obj (op n)).uliftFunctorObjHomeo,
      WeaklyHausdorffSpace.homeomorph (knijnenburgCohDiagram.obj (op n)).uliftFunctorObjHomeo⟩
  · rw [compactCoherentWeaklyHausdorffClass_apply]
    rintro ⟨_, _, hwH⟩
    have h_down : WeaklyHausdorffSpace knijnenburgCohCone.pt :=
      (weaklyHausdorffSpace_congr knijnenburgCohCone.pt.uliftFunctorObjHomeo).mpr hwH
    exact not_weaklyHausdorffSpace_knijnenburgCohLimit h_down

/-- The class of compact, coherent, Keimel--Lawson weakly Hausdorff spaces in `TopCat.{u}` is not
projective. -/
theorem not_isProjectiveClass_compactCoherentWeaklyHausdorffClass :
    ¬ IsProjectiveClass compactCoherentWeaklyHausdorffClass.{u} :=
  fun h ↦
    not_isOmegaProjectiveClass_compactCoherentWeaklyHausdorffClass h.isOmegaProjectiveClass

/-- There exists an $\omega$-projective system of compact, coherent, Keimel--Lawson weakly
Hausdorff spaces whose projective limit fails to be Keimel--Lawson weakly Hausdorff. -/
theorem exists_omegaSystem_not_weaklyHausdorff_of_compact_coherent :
    ∃ (F : ℕᵒᵖ ⥤ TopCat.{0}) (c : Cone F),
      Nonempty (IsLimit c) ∧
      (∀ n : ℕ, CompactSpace (F.obj (op n)) ∧ IsCoherentSpace (F.obj (op n)) ∧
        WeaklyHausdorffSpace (F.obj (op n))) ∧
      ¬ WeaklyHausdorffSpace c.pt :=
  ⟨knijnenburgCohDiagram, knijnenburgCohCone, ⟨isLimitKnijnenburgCohCone⟩,
    fun n ↦ compact_coherent_weaklyHausdorff_knijnenburgCohStage n,
    not_weaklyHausdorffSpace_knijnenburgCohLimit⟩

/-- Even an $\omega$-projective limit of an ep-system of compact, coherent, Keimel--Lawson weakly
Hausdorff spaces may fail to be Keimel--Lawson weakly Hausdorff,
witnessed by the repaired ep-system `knijnenburgCohEpDiagram`. -/
theorem exists_epSystem_not_weaklyHausdorff_of_compact_coherent :
    ∃ (F : ℕᵒᵖ ⥤ TopCat.{0}) (c : Cone F),
      Nonempty (IsLimit c) ∧ IsEpSystem F ∧
      (∀ n : ℕ, CompactSpace (F.obj (op n)) ∧ IsCoherentSpace (F.obj (op n)) ∧
        WeaklyHausdorffSpace (F.obj (op n))) ∧
      ¬ WeaklyHausdorffSpace c.pt :=
  ⟨knijnenburgCohEpDiagram, knijnenburgCohEpCone, ⟨isLimitKnijnenburgCohEpCone⟩,
    isEpSystem_knijnenburgCohEpDiagram,
    fun n ↦ compact_coherent_weaklyHausdorff_knijnenburgCohEpStage n,
    not_weaklyHausdorffSpace_knijnenburgCohEpLimit⟩

end NonProjectivityWithoutSobriety

end Papers.arxiv_2404_18614
