module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Bardyla, Pavol Zlatoš, "Schur
   ultrafilters and Bohr compactifications of topological groups", arXiv:2409.07280,
   https://arxiv.org/abs/2409.07280, DOI: https://doi.org/10.1007/s11856-026-2933-4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2409_07280.BohrCompactification
public import Papers.arxiv_2409_07280.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Papers.arxiv_2409_07280.SchurAlgebra

/-!
# Universal Chartifications and Characterization of Chart Groups

This module formalizes Section 5 and the chart-group theorems of Section 2 of `arXiv:2409.07280`
(Serhii Bardyla and
Pavol Zlatoš, *Schur ultrafilters and Bohr compactifications of topological groups*) under
standard Lean axioms.

## Main declarations

- `continuous_canonicalQuotientHom_phiCon`, `phiCon_chartification_universal`,
  `isUniversalChartification_phiQuotient`: universal chartification $(\beta G_d / \Phi,
  \mathfrak{h}_\Phi)$ of any right-topological group $G$.
- `phiQuotientContinuousMulEquivThetaQuotient`, `thetaCon_chartification_universal`,
  `isUniversalChartification_thetaQuotient`: universal chartification $(\beta G / \Theta,
  \mathfrak{h}_\Theta)$ of any discrete group $G$.
- `inv_mem_topologicalCentre`, `topologicalCentreSubgroup`: subgroup structure on the topological
  centre $\Lambda(G)$ of a compact Hausdorff group.
- `tendsto_one_of_isIdempotentElem_of_topologicalCentre_mem`,
  `tendsto_one_of_isSchur_of_compact_isTopologicalGroup`: convergence to $1_G$ for idempotent
  ultrafilters concentrated on $\Lambda(G)$ in a chart group and for Schur ultrafilters on a
  compact Hausdorff topological group.
- `subgroup_ultrafilter_le_nhds_one_iff_tendsto`, `isTopologicalGroup_chartGroup_tfae`,
  `isTopologicalGroup_iff_forall_isSchur_le_nhds_one`,
  `isTopologicalGroup_iff_exists_dense_subgroup_topologicalCentre_isSchur_tendsto_one`:
  characterization of when a chart group is a topological group via Schur ultrafilters.
- `CantorChartGroup`, `instIsChartGroupCantorChartGroup`,
  `not_isTopologicalGroup_cantorChartGroup`, `exists_isChartGroup_not_isTopologicalGroup`,
  `exists_isChartGroup_schur_on_centre_not_tendsto_one`,
  `exists_closedCongruence_idempotent_not_schur`, `exists_group_thetaCon_lt_xiCon`: explicit
  chart group that is not a topological group, non-convergent Schur ultrafilter on $\Lambda(G)$,
  and strict separation $\Theta < \Xi$.
- `exists_nonabelian_infinite_compact_isTopologicalGroup_witness`,
  `exists_free_isInfinitarySchur_discrete_not_tendsto_one`: intended-domain non-vacuity witnesses.

## Source correspondence

- Section 2: Theorems 2.8, 2.9, and 2.10.
- Section 5: Proof of Theorem 2.8 (L724–L735), subgroup $\Lambda(G)$ (L746),
  Proposition 5.1, Proposition 5.2, Proof of
  Theorem 2.10 (L774–L780), Proposition 5.3, inline corollary on $\Lambda(G)$
  (L791–L792), and Proposition 5.4 together with $\Theta \neq \Xi$ (L792–L801).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_07280

open Filter Topology
open scoped Pointwise

universe u v w

/-! ### Universal chartifications of right-topological and discrete groups -/

section UniversalChartification

/-- Continuity of `canonicalQuotientHom (phiCon G)` on any right-topological group `G`. -/
theorem continuous_canonicalQuotientHom_phiCon {G : Type u} [Group G] [TopologicalSpace G]
    [IsRightTopologicalSemigroup G] : Continuous (canonicalQuotientHom (phiCon G)) :=
  (continuous_canonicalQuotientHom_iff_phiCon_le (isClosedCongruence_phiCon G)
    (isGroupCongruence_of_thetaCon_le (isClosedCongruence_phiCon G)
      (thetaCon_le_phiCon G))).mpr le_rfl

/-- Any continuous monoid homomorphism out of `Ultrafilter G` into a Hausdorff group contains
`thetaCon G` in its kernel congruence. -/
theorem thetaCon_le_ker_of_continuous {G : Type u} [Group G] {H : Type w} [Group H]
    [TopologicalSpace H] [T2Space H] {φ : Ultrafilter G →* H} (hφ : Continuous φ) :
    thetaCon G ≤ Con.ker φ := by
  rw [thetaCon_def, closedConGen_le_iff (isClosedCongruence_ker hφ)]
  rintro u _ ⟨hu, rfl⟩
  rw [Con.ker_apply, φ.map_one]
  exact mul_left_cancel ((hu.map φ).trans (mul_one (φ u)).symm)

/-- When `φ : Ultrafilter G →* H` is a surjective monoid homomorphism onto a group `H`, its kernel
congruence `Con.ker φ` is a group congruence. -/
theorem isGroupCongruence_ker_of_surjective {G : Type u} [Monoid G] {H : Type w} [Group H]
    {φ : Ultrafilter G →* H} (hsurj : Function.Surjective φ) :
    IsGroupCongruence (Con.ker φ) := by
  rw [isGroupCongruence_iff, isGroupSemigroup_monoid_iff]
  intro q; obtain ⟨u, rfl⟩ := Quotient.exists_rep q; obtain ⟨v, hv⟩ := hsurj (φ u)⁻¹
  refine ⟨⟨(Con.ker φ).mk' u, (Con.ker φ).mk' v, ?_, ?_⟩, rfl⟩
  · rw [← map_mul]; exact ((Con.eq (Con.ker φ)).mpr
      (by rw [Con.ker_apply, map_mul, hv, mul_inv_cancel, map_one])).trans (Con.ker φ).mk'.map_one
  · rw [← map_mul]; exact ((Con.eq (Con.ker φ)).mpr
      (by rw [Con.ker_apply, map_mul, hv, inv_mul_cancel, map_one])).trans (Con.ker φ).mk'.map_one

/-- Universe-polymorphic lifting property of `(phiCon G).Quotient` into any chart group `H` for
continuous homomorphisms mapping `G` into `topologicalCentre H`. -/
theorem phiCon_chartification_universal {G : Type u} [Group G] [TopologicalSpace G]
    {H : Type w} [Group H] [TopologicalSpace H] [IsChartGroup H]
    (f : G →* H) (hf : Continuous f) (hrange : Set.range f ⊆ (topologicalCentre H : Set H)) :
    ∃ g : (phiCon G).Quotient →* H,
      Continuous g ∧ g.comp (canonicalQuotientHom (phiCon G)) = f := by
  let φ : Ultrafilter G →* H := ultrafilterExtendMonoidHom f hrange
  have hφ_cont : Continuous φ := continuous_ultrafilterExtendMonoidHom f hrange
  have htheta : thetaCon G ≤ Con.ker φ := thetaCon_le_ker_of_continuous hφ_cont
  have hle : phiCon G ≤ Con.ker φ := by
    rw [phiCon_def, closedConGen_le_iff (isClosedCongruence_ker hφ_cont)]
    rintro u _ ⟨hu | hu, rfl⟩
    · exact htheta (thetaCon_rel_one_of_isIdempotentElem hu)
    · rw [Con.ker_apply, φ.map_one]
      have h1 : Tendsto f (𝓝 (1 : G)) (𝓝 1) := by
        simpa only [map_one] using (hf.continuousAt (x := 1)).tendsto
      exact tendsto_nhds_unique
        (ultrafilter_extend_eq_iff.mp (ultrafilterExtendMonoidHom_apply f hrange u).symm)
        (h1.mono_left (mem_ultSet_iff.mp hu))
  refine ⟨(phiCon G).lift φ hle, (continuous_conQuotient_comp_mk'_iff (phiCon G)
    (DFunLike.coe_injective.eq_iff.mpr ((phiCon G).lift_comp_mk' hle)).symm).mpr hφ_cont,
    MonoidHom.ext fun y => ?_⟩
  rw [MonoidHom.comp_apply, canonicalQuotientHom_apply]
  exact ((phiCon G).lift_coe hle (pure y)).trans (ultrafilterExtendMonoidHom_pure f hrange y)

/-- For any right-topological group `G`, the pair
`((phiCon G).Quotient, canonicalQuotientHom (phiCon G))` is the universal chartification of `G`. -/
theorem isUniversalChartification_phiQuotient (G : Type u) [Group G] [TopologicalSpace G]
    [IsRightTopologicalSemigroup G] :
    IsUniversalChartification G (phiCon G).Quotient (canonicalQuotientHom (phiCon G)) where
  isChartGroup := inferInstance
  continuous_map := continuous_canonicalQuotientHom_phiCon
  denseRange_map := denseRange_canonicalQuotientHom (phiCon G)
  range_subset_topologicalCentre := range_canonicalQuotientHom_subset_topologicalCentre (phiCon G)
  universal f hf hrange := phiCon_chartification_universal f hf hrange

/-- Transporting `IsUniversalChartification` along a compatible `ContinuousMulEquiv`. -/
theorem IsUniversalChartification.of_continuousMulEquiv {G : Type u} [Group G]
    [TopologicalSpace G] {C₁ : Type v} [Group C₁] [TopologicalSpace C₁] {c₁ : G →* C₁}
    {C₂ : Type w} [Group C₂] [TopologicalSpace C₂] [IsChartGroup C₂] {c₂ : G →* C₂}
    (h₁ : IsUniversalChartification G C₁ c₁) (e : C₁ ≃ₜ* C₂)
    (he : e.toMonoidHom.comp c₁ = c₂) :
    IsUniversalChartification G C₂ c₂ where
  isChartGroup := inferInstance
  continuous_map := by rw [← he]; exact e.continuous.comp h₁.continuous_map
  denseRange_map := by
    rw [← he, MonoidHom.coe_comp]
    exact e.surjective.denseRange.comp h₁.denseRange_map e.continuous
  range_subset_topologicalCentre := by
    rintro _ ⟨g, rfl⟩
    have hcx : c₂ g = e (c₁ g) := (DFunLike.congr_fun he g).symm
    rw [hcx, SetLike.mem_coe, mem_topologicalCentre_iff]
    have hc₁ : Continuous (c₁ g * ·) :=
      mem_topologicalCentre_iff.mp (h₁.range_subset_topologicalCentre ⟨g, rfl⟩)
    have heq : (e (c₁ g) * · : C₂ → C₂) = ⇑e ∘ (c₁ g * ·) ∘ ⇑e.symm := by
      ext y; simp only [Function.comp_def]; rw [map_mul, e.apply_symm_apply]
    rw [heq]; exact e.continuous.comp (hc₁.comp e.continuous_invFun)
  universal f hf hrange := by
    obtain ⟨g₁, hg₁_cont, hg₁_comp⟩ := h₁.universal f hf hrange
    refine ⟨g₁.comp e.symm.toMonoidHom, hg₁_cont.comp e.continuous_invFun,
      MonoidHom.ext fun x => ?_⟩
    have hcx : c₂ x = e (c₁ x) := (DFunLike.congr_fun he x).symm
    change g₁ (e.symm (c₂ x)) = f x; rw [hcx, e.symm_apply_apply]
    exact DFunLike.congr_fun hg₁_comp x

/-- Canonical topological group isomorphism `(phiCon G).Quotient ≃ₜ* (thetaCon G).Quotient` when
`G` carries the discrete topology. -/
noncomputable def phiQuotientContinuousMulEquivThetaQuotient (G : Type u) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] :
    (phiCon G).Quotient ≃ₜ* (thetaCon G).Quotient := by
  have hle₁ : phiCon G ≤ Con.ker (thetaCon G).mk' := fun _ _ h =>
    Con.ker_apply.mpr ((Con.eq (thetaCon G)).mpr (phiCon_eq_thetaCon_of_discreteTopology G ▸ h))
  have hle₂ : thetaCon G ≤ Con.ker (phiCon G).mk' := fun _ _ h =>
    Con.ker_apply.mpr ((Con.eq (phiCon G)).mpr (phiCon_eq_thetaCon_of_discreteTopology G ▸ h))
  let f₁₂ : (phiCon G).Quotient →* (thetaCon G).Quotient := (phiCon G).lift (thetaCon G).mk' hle₁
  let f₂₁ : (thetaCon G).Quotient →* (phiCon G).Quotient := (thetaCon G).lift (phiCon G).mk' hle₂
  exact
    { toEquiv := ⟨f₁₂, f₂₁, fun q => by obtain ⟨u, rfl⟩ := Quotient.exists_rep q; rfl,
        fun q => by obtain ⟨u, rfl⟩ := Quotient.exists_rep q; rfl⟩
      map_mul' := f₁₂.map_mul
      continuous_toFun := (continuous_conQuotient_comp_mk'_iff (phiCon G)
        (by ext u; simp [f₁₂])).mpr (continuous_con_mk' (thetaCon G))
      continuous_invFun := (continuous_conQuotient_comp_mk'_iff (thetaCon G)
        (by ext u; simp [f₂₁])).mpr (continuous_con_mk' (phiCon G)) }

/-- Compatibility of `phiQuotientContinuousMulEquivThetaQuotient G` with the canonical quotient
homomorphisms. -/
theorem phiQuotientContinuousMulEquivThetaQuotient_comp_canonicalQuotientHom (G : Type u)
    [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    (phiQuotientContinuousMulEquivThetaQuotient G).toMonoidHom.comp
        (canonicalQuotientHom (phiCon G)) = canonicalQuotientHom (thetaCon G) := by
  ext x; rw [MonoidHom.comp_apply, canonicalQuotientHom_apply, canonicalQuotientHom_apply]
  exact Con.lift_coe _ _

/-- Universe-polymorphic lifting property of `(thetaCon G).Quotient` into any chart group `H` for
any group `G` and homomorphism mapping `G` into `topologicalCentre H`. -/
theorem thetaCon_chartification_universal {G : Type u} [Group G] {H : Type w} [Group H]
    [TopologicalSpace H] [IsChartGroup H] (f : G →* H)
    (hrange : Set.range f ⊆ (topologicalCentre H : Set H)) :
    ∃ g : (thetaCon G).Quotient →* H,
      Continuous g ∧ g.comp (canonicalQuotientHom (thetaCon G)) = f := by
  let φ : Ultrafilter G →* H := ultrafilterExtendMonoidHom f hrange
  have hφ_cont : Continuous φ := continuous_ultrafilterExtendMonoidHom f hrange
  have hle : thetaCon G ≤ Con.ker φ := thetaCon_le_ker_of_continuous hφ_cont
  refine ⟨(thetaCon G).lift φ hle, (continuous_conQuotient_comp_mk'_iff (thetaCon G)
    (DFunLike.coe_injective.eq_iff.mpr ((thetaCon G).lift_comp_mk' hle)).symm).mpr hφ_cont,
    MonoidHom.ext fun y => ?_⟩
  rw [MonoidHom.comp_apply, canonicalQuotientHom_apply]
  exact ((thetaCon G).lift_coe hle (pure y)).trans (ultrafilterExtendMonoidHom_pure f hrange y)

/-- For any discrete group `G`, the pair
`((thetaCon G).Quotient, canonicalQuotientHom (thetaCon G))` is the universal chartification of
`G`. -/
theorem isUniversalChartification_thetaQuotient (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    IsUniversalChartification G (thetaCon G).Quotient (canonicalQuotientHom (thetaCon G)) := by
  have _ : IsRightTopologicalSemigroup G :=
    { continuous_mul_right := fun _ => continuous_of_discreteTopology }
  exact (isUniversalChartification_phiQuotient G).of_continuousMulEquiv
    (phiQuotientContinuousMulEquivThetaQuotient G)
    (phiQuotientContinuousMulEquivThetaQuotient_comp_canonicalQuotientHom G)

end UniversalChartification

/-! ### Subgroup structure on the topological centre and convergence of Schur ultrafilters -/

section CentreAndConvergence

/-- In a compact Hausdorff group `G`, the topological centre `topologicalCentre G` is closed under
group inversion. -/
theorem inv_mem_topologicalCentre {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    [T2Space G] {x : G} (hx : x ∈ topologicalCentre G) : x⁻¹ ∈ topologicalCentre G := by
  rw [mem_topologicalCentre_iff] at hx ⊢
  have hsymm : Continuous ⇑(Equiv.mulLeft x).symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.mulLeft x) hx).symm.continuous
  simpa only [Equiv.mulLeft_symm, Equiv.coe_mulLeft] using hsymm

/-- Subgroup of `G` with underlying set `topologicalCentre G` for any compact Hausdorff group
`G`. -/
def topologicalCentreSubgroup (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G]
    [T2Space G] : Subgroup G where
  toSubsemigroup := topologicalCentre G
  one_mem' := one_mem_topologicalCentre
  inv_mem' := inv_mem_topologicalCentre

theorem topologicalCentreSubgroup_def (G : Type u) [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] :
    (topologicalCentreSubgroup G).toSubsemigroup = topologicalCentre G := by rfl

@[simp, grind =] theorem mem_topologicalCentreSubgroup_iff {G : Type u} [Group G]
    [TopologicalSpace G] [CompactSpace G] [T2Space G] {x : G} :
    x ∈ topologicalCentreSubgroup G ↔ x ∈ topologicalCentre G := Iff.rfl

@[simp] theorem coe_topologicalCentreSubgroup (G : Type u) [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] :
    (topologicalCentreSubgroup G : Set G) = (topologicalCentre G : Set G) := by rfl

/-- On a chart group `G`, any idempotent ultrafilter `u` containing `topologicalCentre G` converges
to `1`. -/
theorem tendsto_one_of_isIdempotentElem_of_topologicalCentre_mem {G : Type u} [Group G]
    [TopologicalSpace G] [IsChartGroup G] {u : Ultrafilter G} (hidem : IsIdempotentElem u)
    (hΛ : (topologicalCentre G : Set G) ∈ u) : (u : Filter G) ≤ 𝓝 1 := by
  obtain ⟨x, _, hx⟩ :=
    isCompact_univ.ultrafilter_le_nhds u (Filter.le_principal_iff.mpr Filter.univ_mem)
  have hx2 : (u : Filter G) ≤ 𝓝 (x * x) := by
    rw [(nhds_basis_opens (x * x)).ge_iff]
    rintro W ⟨hx2W, hWopen⟩
    have hUu : (· * x) ⁻¹' W ∈ u :=
      hx ((hWopen.preimage (IsRightTopologicalSemigroup.continuous_mul_right x)).mem_nhds hx2W)
    have hVu : (· * x) ⁻¹' W ∩ (topologicalCentre G : Set G) ∈ u := Filter.inter_mem hUu hΛ
    have hmul : W ∈ u * u := by
      rw [mem_ultrafilter_mul_iff]
      exact Filter.mem_of_superset hVu fun a ⟨haxW, haΛ⟩ =>
        hx ((hWopen.preimage (mem_topologicalCentre_iff.mp haΛ)).mem_nhds haxW)
    rwa [hidem] at hmul
  have hx1 : x = 1 := mul_left_cancel ((tendsto_nhds_unique hx hx2).symm.trans (mul_one x).symm)
  exact hx1 ▸ hx

/-- Every Schur ultrafilter on a compact Hausdorff topological group converges to `1`. -/
theorem tendsto_one_of_isSchur_of_compact_isTopologicalGroup {G : Type u} [Group G]
    [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
    {u : Ultrafilter G} (hu : IsSchur u) : (u : Filter G) ≤ 𝓝 1 := by
  obtain ⟨x, _, hx⟩ :=
    isCompact_univ.ultrafilter_le_nhds u (Filter.le_principal_iff.mpr Filter.univ_mem)
  have hx2 : (u : Filter G) ≤ 𝓝 (x * x) := by
    intro W hW
    have hmul : (fun p : G × G => p.1 * p.2) ⁻¹' W ∈ 𝓝 (x, x) := continuous_mul.continuousAt hW
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmul
    obtain ⟨U₁, hU₁, U₂, hU₂, hUV⟩ := hmul
    have hUu : U₁ ∩ U₂ ∈ u := hx (Filter.inter_mem hU₁ hU₂)
    refine Filter.mem_of_superset (isSchur_iff_mul_mem.mp hu _ hUu _ hUu) ?_
    rintro _ ⟨a, ⟨ha₁, _⟩, b, ⟨_, hb₂⟩, rfl⟩
    exact hUV (Set.mk_mem_prod ha₁ hb₂)
  have hx1 : x = 1 := mul_left_cancel ((tendsto_nhds_unique hx hx2).symm.trans (mul_one x).symm)
  exact hx1 ▸ hx

end CentreAndConvergence

/-! ### Characterization of chart groups that are topological groups -/

section MainCharacterization

/-- On a subgroup `H` of a topological group `G`, an ultrafilter `u` on `H` converges to `(1 : H)`
in the subspace topology if and only if its pushforward along `(↑) : H → G` converges to
`(1 : G)`. -/
theorem subgroup_ultrafilter_le_nhds_one_iff_tendsto {G : Type u} [Group G] [TopologicalSpace G]
    {H : Subgroup G} {u : Ultrafilter H} :
    (u : Filter H) ≤ 𝓝 (1 : H) ↔
      Filter.Tendsto ((↑) : H → G) (u : Filter H) (𝓝 (1 : G)) := by
  rw [nhds_induced ((↑) : H → G) (1 : H), Subgroup.coe_one, Filter.tendsto_iff_comap]

private lemma isTopologicalGroup_of_dense_subgroup_schur_tendsto_one {G : Type u} [Group G]
    [TopologicalSpace G] [IsChartGroup G] {H : Subgroup G} (hdense : Dense (H : Set G))
    (hsub : (H : Set G) ⊆ (topologicalCentre G : Set G))
    (hschur : ∀ u : Ultrafilter H, IsSchur u →
      Filter.Tendsto ((↑) : H → G) (u : Filter H) (𝓝 (1 : G))) :
    IsTopologicalGroup G := by
  have hrange : Set.range H.subtype ⊆ (topologicalCentre G : Set G) := by
    rintro _ ⟨x, rfl⟩; exact hsub x.2
  have hdense_range : DenseRange H.subtype := by
    have hrange_eq : Set.range H.subtype = (H : Set G) := by ext x; simp
    simpa only [DenseRange, hrange_eq] using hdense
  let φ : Ultrafilter H →* G := ultrafilterExtendMonoidHom H.subtype hrange
  have hφ_cont : Continuous φ := continuous_ultrafilterExtendMonoidHom H.subtype hrange
  have hφ_surj : Function.Surjective φ :=
    surjective_ultrafilterExtendMonoidHom_of_denseRange hrange hdense_range
  refine (compact_isTopologicalGroup_iff_exists_surjective_schur_eq_one.mpr
    ⟨H, inferInstance, φ, hφ_cont, hφ_surj, fun u hu => ?_⟩).2
  exact tendsto_nhds_unique
    (ultrafilter_extend_eq_iff.mp (ultrafilterExtendMonoidHom_apply H.subtype hrange u).symm)
    (hschur u hu)

/-- A chart group `G` is a topological group if and only if it admits a dense subgroup contained
in `topologicalCentre G` on which every Schur ultrafilter converges to `(1 : G)`. -/
theorem isTopologicalGroup_iff_exists_dense_subgroup_topologicalCentre_isSchur_tendsto_one
    {G : Type u} [Group G] [TopologicalSpace G] [IsChartGroup G] :
    IsTopologicalGroup G ↔
      ∃ H : Subgroup G, Dense (H : Set G) ∧ (H : Set G) ⊆ (topologicalCentre G : Set G) ∧
        ∀ u : Ultrafilter H, IsSchur u →
          Filter.Tendsto ((↑) : H → G) (u : Filter H) (𝓝 (1 : G)) :=
  ⟨fun htop => ⟨topologicalCentreSubgroup G,
      IsAdmissibleRightTopologicalGroup.dense_topologicalCentre, Set.Subset.rfl, fun u hu =>
      @tendsto_one_of_isSchur_of_compact_isTopologicalGroup G _ _ inferInstance inferInstance htop
        (u.map (topologicalCentreSubgroup G).subtype)
        (hu.map (topologicalCentreSubgroup G).subtype)⟩,
    fun ⟨_, hdense, hsub, hschur⟩ =>
      isTopologicalGroup_of_dense_subgroup_schur_tendsto_one hdense hsub hschur⟩

/-- A chart group `G` is a topological group if and only if every Schur ultrafilter on `G`
converges to `1`. -/
theorem isTopologicalGroup_iff_forall_isSchur_le_nhds_one {G : Type u} [Group G]
    [TopologicalSpace G] [IsChartGroup G] :
    IsTopologicalGroup G ↔ ∀ u : Ultrafilter G, IsSchur u → (u : Filter G) ≤ 𝓝 1 :=
  ⟨fun htop _ hu =>
      @tendsto_one_of_isSchur_of_compact_isTopologicalGroup G _ _ inferInstance inferInstance htop
        _ hu,
    fun hall => isTopologicalGroup_of_dense_subgroup_schur_tendsto_one
      IsAdmissibleRightTopologicalGroup.dense_topologicalCentre Set.Subset.rfl fun u hu =>
      hall (u.map (topologicalCentreSubgroup G).subtype)
        (hu.map (topologicalCentreSubgroup G).subtype)⟩

/-- Three-way characterization of when a chart group `G` is a topological group:
(i) `IsTopologicalGroup G`;
(ii) every Schur ultrafilter on `G` converges to `1`;
(iii) there exists a dense subgroup `H` contained in `topologicalCentre G` such that every Schur
ultrafilter on `H` converges to `(1 : G)`. -/
theorem isTopologicalGroup_chartGroup_tfae {G : Type u} [Group G] [TopologicalSpace G]
    [IsChartGroup G] :
    List.TFAE
      [ IsTopologicalGroup G,
        ∀ u : Ultrafilter G, IsSchur u → (u : Filter G) ≤ 𝓝 1,
        ∃ H : Subgroup G, Dense (H : Set G) ∧ (H : Set G) ⊆ (topologicalCentre G : Set G) ∧
          ∀ u : Ultrafilter H, IsSchur u →
            Filter.Tendsto ((↑) : H → G) (u : Filter H) (𝓝 (1 : G)) ] := by
  refine List.tfae_of_forall (b := IsTopologicalGroup G) fun p hp => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact isTopologicalGroup_iff_forall_isSchur_le_nhds_one.symm
  · exact isTopologicalGroup_iff_exists_dense_subgroup_topologicalCentre_isSchur_tendsto_one.symm

end MainCharacterization

/-! ### Explicit chart group that is not a topological group and separation $\Theta < \Xi$ -/

section CounterexampleAndSeparation

/-- Explicit semidirect product `((ℕ → ZMod 2) → ZMod 2) ⋊ (ℕ → ZMod 2)` over the Cantor group
`ℕ → ZMod 2`, which forms a chart group under the product topology without being a topological
group. -/
@[ext]
structure CantorChartGroup : Type where
  /-- Function coordinate in `(ℕ → ZMod 2) → ZMod 2`. -/
  fn : (ℕ → ZMod 2) → ZMod 2
  /-- Shift coordinate in the Cantor group `ℕ → ZMod 2`. -/
  shift : ℕ → ZMod 2

/-- Multiplicative identity of `CantorChartGroup`. -/
instance instOneCantorChartGroup : One CantorChartGroup := ⟨⟨0, 0⟩⟩

/-- Semidirect product multiplication on `CantorChartGroup`. -/
instance instMulCantorChartGroup : Mul CantorChartGroup :=
  ⟨fun x y => ⟨fun k => x.fn (k + y.shift) + y.fn k, x.shift + y.shift⟩⟩

/-- Semidirect product inversion on `CantorChartGroup`. -/
instance instInvCantorChartGroup : Inv CantorChartGroup :=
  ⟨fun x => ⟨fun k => -x.fn (k - x.shift), -x.shift⟩⟩

@[simp, grind =] theorem cantorChartGroup_one_fn : (1 : CantorChartGroup).fn = 0 := by rfl
@[simp, grind =] theorem cantorChartGroup_one_shift : (1 : CantorChartGroup).shift = 0 := by rfl
@[simp, grind =] theorem cantorChartGroup_mul_fn (x y : CantorChartGroup) (k : ℕ → ZMod 2) :
    (x * y).fn k = x.fn (k + y.shift) + y.fn k := by rfl
@[simp, grind =] theorem cantorChartGroup_mul_shift (x y : CantorChartGroup) :
    (x * y).shift = x.shift + y.shift := by rfl
@[simp, grind =] theorem cantorChartGroup_inv_fn (x : CantorChartGroup) (k : ℕ → ZMod 2) :
    x⁻¹.fn k = -x.fn (k - x.shift) := by rfl
@[simp, grind =] theorem cantorChartGroup_inv_shift (x : CantorChartGroup) :
    x⁻¹.shift = -x.shift := by rfl

/-- Group structure on `CantorChartGroup`. -/
instance instGroupCantorChartGroup : Group CantorChartGroup where
  mul_assoc x y z := by
    refine CantorChartGroup.ext (funext fun k => ?_) (add_assoc x.shift y.shift z.shift)
    simp only [cantorChartGroup_mul_fn, cantorChartGroup_mul_shift]
    have hk : k + z.shift + y.shift = k + (y.shift + z.shift) := by abel
    rw [hk, add_assoc]
  one_mul x := CantorChartGroup.ext (funext fun k => by simp) (zero_add x.shift)
  mul_one x := CantorChartGroup.ext (funext fun k => by simp) (add_zero x.shift)
  inv_mul_cancel x :=
    CantorChartGroup.ext
      (funext fun k => by
        simp only [cantorChartGroup_mul_fn, cantorChartGroup_inv_fn, cantorChartGroup_one_fn,
          add_sub_cancel_right, neg_add_cancel, Pi.zero_apply])
      (neg_add_cancel x.shift)

/-- Canonical equivalence between `CantorChartGroup` and the product
`((ℕ → ZMod 2) → ZMod 2) × (ℕ → ZMod 2)`. -/
def cantorChartGroupEquivProd :
    CantorChartGroup ≃ (((ℕ → ZMod 2) → ZMod 2) × (ℕ → ZMod 2)) where
  toFun x := (x.fn, x.shift)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

theorem cantorChartGroupEquivProd_def :
    ⇑cantorChartGroupEquivProd = fun x : CantorChartGroup => (x.fn, x.shift) := by rfl
@[simp, grind =] theorem cantorChartGroupEquivProd_apply (x : CantorChartGroup) :
    cantorChartGroupEquivProd x = (x.fn, x.shift) := by rfl
@[simp, grind =] theorem cantorChartGroupEquivProd_symm_apply
    (p : ((ℕ → ZMod 2) → ZMod 2) × (ℕ → ZMod 2)) :
    cantorChartGroupEquivProd.symm p = ⟨p.1, p.2⟩ := by rfl

/-- Product topology on `CantorChartGroup` induced from
`((ℕ → ZMod 2) → ZMod 2) × (ℕ → ZMod 2)`. -/
instance instTopologicalSpaceCantorChartGroup : TopologicalSpace CantorChartGroup :=
  TopologicalSpace.induced cantorChartGroupEquivProd inferInstance

/-- Homeomorphism between `CantorChartGroup` and `((ℕ → ZMod 2) → ZMod 2) × (ℕ → ZMod 2)`. -/
def cantorChartGroupHomeomorphProd :
    CantorChartGroup ≃ₜ (((ℕ → ZMod 2) → ZMod 2) × (ℕ → ZMod 2)) where
  toEquiv := cantorChartGroupEquivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =] theorem cantorChartGroupHomeomorphProd_apply (x : CantorChartGroup) :
    cantorChartGroupHomeomorphProd x = (x.fn, x.shift) := by rfl
@[simp, grind =] theorem cantorChartGroupHomeomorphProd_symm_apply
    (p : ((ℕ → ZMod 2) → ZMod 2) × (ℕ → ZMod 2)) :
    cantorChartGroupHomeomorphProd.symm p = ⟨p.1, p.2⟩ := by rfl

theorem continuous_cantorChartGroup_fn : Continuous CantorChartGroup.fn :=
  continuous_fst.comp cantorChartGroupHomeomorphProd.continuous

theorem continuous_cantorChartGroup_shift : Continuous CantorChartGroup.shift :=
  continuous_snd.comp cantorChartGroupHomeomorphProd.continuous

theorem continuous_cantorChartGroup_mk {X : Type*} [TopologicalSpace X]
    {f : X → (ℕ → ZMod 2) → ZMod 2} {s : X → (ℕ → ZMod 2)}
    (hf : Continuous f) (hs : Continuous s) :
    Continuous (fun a => (⟨f a, s a⟩ : CantorChartGroup)) :=
  continuous_induced_rng.mpr (hf.prodMk hs)

/-- Compactness of `CantorChartGroup` in the product topology. -/
instance instCompactSpaceCantorChartGroup : CompactSpace CantorChartGroup :=
  cantorChartGroupHomeomorphProd.symm.compactSpace

/-- Hausdorff separation of `CantorChartGroup` in the product topology. -/
instance instT2SpaceCantorChartGroup : T2Space CantorChartGroup :=
  cantorChartGroupHomeomorphProd.symm.t2Space

/-- Right-topological semigroup structure on `CantorChartGroup`. -/
instance instIsRightTopologicalSemigroupCantorChartGroup :
    IsRightTopologicalSemigroup CantorChartGroup where
  continuous_mul_right y :=
    continuous_cantorChartGroup_mk
      (continuous_pi fun k =>
        ((continuous_apply (k + y.shift)).comp continuous_cantorChartGroup_fn).add
          continuous_const)
      (continuous_cantorChartGroup_shift.add continuous_const)

/-- Every element `x : CantorChartGroup` whose coordinate function `x.fn` is continuous belongs to
`topologicalCentre CantorChartGroup`. -/
theorem mem_topologicalCentre_cantorChartGroup_of_continuous_fn {x : CantorChartGroup}
    (hfn : Continuous x.fn) : x ∈ topologicalCentre CantorChartGroup := by
  rw [mem_topologicalCentre_iff]
  exact continuous_cantorChartGroup_mk
    (continuous_pi fun k =>
      (hfn.comp (continuous_const.add continuous_cantorChartGroup_shift)).add
        ((continuous_apply k).comp continuous_cantorChartGroup_fn))
    (continuous_const.add continuous_cantorChartGroup_shift)

private lemma exists_continuous_cantor_fn_eq_on_finset (f₀ : (ℕ → ZMod 2) → ZMod 2)
    (I : Finset (ℕ → ZMod 2)) :
    ∃ f : (ℕ → ZMod 2) → ZMod 2, Continuous f ∧ ∀ k ∈ I, f k = f₀ k := by
  classical
  let idx : ↥I × ↥I → ℕ := fun p =>
    if h : p.1.1 ≠ p.2.1 then Classical.choose (Function.ne_iff.mp h) else 0
  let S : Finset ℕ := Finset.univ.image idx
  let proj : (ℕ → ZMod 2) → (↥S → ZMod 2) := fun k i => k i.1
  have hproj_cont : Continuous proj := continuous_pi fun i => continuous_apply i.1
  have hproj_inj : ∀ a ∈ I, ∀ b ∈ I, proj a = proj b → a = b := by
    intro a ha b hb heq
    by_contra hab
    let p : ↥I × ↥I := (⟨a, ha⟩, ⟨b, hb⟩)
    have hpS : idx p ∈ S := Finset.mem_image_of_mem idx (Finset.mem_univ p)
    have eval_eq : a (idx p) = b (idx p) := congrFun heq ⟨idx p, hpS⟩
    have hidx : idx p = Classical.choose (Function.ne_iff.mp hab) := by
      dsimp only [idx, p]; split_ifs with h
      · rfl
      · exact False.elim (h hab)
    rw [hidx] at eval_eq
    exact Classical.choose_spec (Function.ne_iff.mp hab) eval_eq
  let g : (↥S → ZMod 2) → ZMod 2 := fun y =>
    if h : ∃ k ∈ I, proj k = y then f₀ (Classical.choose h) else 0
  refine ⟨g ∘ proj, continuous_of_discreteTopology.comp hproj_cont, fun k hk => ?_⟩
  dsimp only [Function.comp_def, g]
  split_ifs with hex
  · obtain ⟨hkI, hpk⟩ := Classical.choose_spec hex
    rw [hproj_inj _ hkI _ hk hpk]
  · exact False.elim (hex ⟨k, hk, rfl⟩)

/-- Density of `topologicalCentre CantorChartGroup` in `CantorChartGroup`. -/
theorem dense_topologicalCentre_cantorChartGroup :
    Dense (topologicalCentre CantorChartGroup : Set CantorChartGroup) := by
  intro x₀
  rw [mem_closure_iff_nhds]
  intro W hW
  have hW' : cantorChartGroupHomeomorphProd.symm ⁻¹' W ∈ 𝓝 (x₀.fn, x₀.shift) :=
    cantorChartGroupHomeomorphProd.symm.continuous.continuousAt (by simpa using hW)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW'
  obtain ⟨U, hU, V, hV, hUV⟩ := hW'
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, hIsub⟩ := hU
  obtain ⟨f, hf_cont, hf_eq⟩ := exists_continuous_cantor_fn_eq_on_finset x₀.fn I
  have hfU : f ∈ U := hIsub fun k hk => by
    rw [hf_eq k (Finset.mem_coe.mp hk)]; exact mem_of_mem_nhds (ht k)
  exact ⟨⟨f, x₀.shift⟩, hUV (Set.mk_mem_prod hfU (mem_of_mem_nhds hV)),
    mem_topologicalCentre_cantorChartGroup_of_continuous_fn hf_cont⟩

/-- `CantorChartGroup` is a chart group. -/
instance instIsChartGroupCantorChartGroup : IsChartGroup CantorChartGroup :=
  IsChartGroup.mk' dense_topologicalCentre_cantorChartGroup

/-- Indicator element of `{0}` in `CantorChartGroup` witnessing discontinuity of left
multiplication. -/
noncomputable def cantorIndicatorZero : CantorChartGroup := by
  classical exact ⟨fun k => if k = 0 then 1 else 0, 0⟩

theorem cantorIndicatorZero_def :
    cantorIndicatorZero =
      ⟨fun k => @ite _ (k = 0) (Classical.propDecidable _) 1 0, 0⟩ := by rfl

@[simp, grind =] theorem cantorIndicatorZero_fn_zero : cantorIndicatorZero.fn 0 = 1 := by
  classical simp [cantorIndicatorZero_def]

theorem cantorIndicatorZero_fn_of_ne_zero {k : ℕ → ZMod 2} (hk : k ≠ 0) :
    cantorIndicatorZero.fn k = 0 := by
  classical simp [cantorIndicatorZero_def, hk]

@[simp, grind =] theorem cantorIndicatorZero_shift : cantorIndicatorZero.shift = 0 := by rfl

/-- `cantorIndicatorZero` does not belong to `topologicalCentre CantorChartGroup`. -/
theorem cantorIndicatorZero_notMem_topologicalCentre :
    cantorIndicatorZero ∉ topologicalCentre CantorChartGroup := by
  intro hmem
  rw [mem_topologicalCentre_iff] at hmem
  have hcont : Continuous (fun s : ℕ → ZMod 2 =>
      (cantorIndicatorZero * (⟨0, s⟩ : CantorChartGroup)).fn 0) :=
    ((continuous_apply (0 : ℕ → ZMod 2)).comp continuous_cantorChartGroup_fn).comp
      (hmem.comp (continuous_cantorChartGroup_mk continuous_const continuous_id))
  have hopen : IsOpen ((fun s : ℕ → ZMod 2 =>
      (cantorIndicatorZero * (⟨0, s⟩ : CantorChartGroup)).fn 0) ⁻¹' {(1 : ZMod 2)}) :=
    (isOpen_discrete {(1 : ZMod 2)}).preimage hcont
  have hnhds : ((fun s : ℕ → ZMod 2 =>
      (cantorIndicatorZero * (⟨0, s⟩ : CantorChartGroup)).fn 0) ⁻¹' {(1 : ZMod 2)}) ∈
      𝓝 (0 : ℕ → ZMod 2) := hopen.mem_nhds (by simp)
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I, t, ht, hIsub⟩ := hnhds
  let m : ℕ := I.sup id + 1
  have hm_not : m ∉ I := fun hm =>
    Nat.not_succ_le_self (I.sup id) (Finset.le_sup (f := id) hm)
  let s : ℕ → ZMod 2 := fun n => if n = m then 1 else 0
  have hs_ne : s ≠ 0 := fun hs0 =>
    one_ne_zero (α := ZMod 2) (by simpa [s] using congrFun hs0 m)
  have hs_mem : s ∈ (I : Set ℕ).pi t := fun n hn => by
    have hnm : n ≠ m := fun h => hm_not (h ▸ Finset.mem_coe.mp hn)
    simpa [s, hnm] using mem_of_mem_nhds (ht n)
  have hval : (cantorIndicatorZero * (⟨0, s⟩ : CantorChartGroup)).fn 0 = 1 := hIsub hs_mem
  rw [cantorChartGroup_mul_fn] at hval; dsimp only at hval
  rw [zero_add, Pi.zero_apply, add_zero, cantorIndicatorZero_fn_of_ne_zero hs_ne] at hval
  exact zero_ne_one hval

/-- `CantorChartGroup` is not a topological group. -/
theorem not_isTopologicalGroup_cantorChartGroup : ¬ IsTopologicalGroup CantorChartGroup := by
  intro htop
  let _ : IsTopologicalGroup CantorChartGroup := htop
  have htop_eq : topologicalCentre CantorChartGroup = ⊤ :=
    topologicalCentre_eq_top_of_separatelyContinuousMul
  exact cantorIndicatorZero_notMem_topologicalCentre (htop_eq ▸ Subsemigroup.mem_top _)

/-- There exists a chart group that is not a topological group. -/
theorem exists_isChartGroup_not_isTopologicalGroup :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsChartGroup G ∧ ¬ IsTopologicalGroup G :=
  ⟨CantorChartGroup, inferInstance, inferInstance, inferInstance,
    not_isTopologicalGroup_cantorChartGroup⟩

/-- There exists a Schur ultrafilter on `topologicalCentreSubgroup CantorChartGroup` that does not
converge to `(1 : CantorChartGroup)`. -/
theorem exists_isSchur_on_topologicalCentre_cantorChartGroup_not_tendsto_one :
    ∃ u : Ultrafilter (topologicalCentreSubgroup CantorChartGroup),
      IsSchur u ∧
        ¬ Filter.Tendsto ((↑) : topologicalCentreSubgroup CantorChartGroup → CantorChartGroup)
          (u : Filter _) (𝓝 (1 : CantorChartGroup)) := by
  by_contra h; push Not at h
  exact not_isTopologicalGroup_cantorChartGroup
    (isTopologicalGroup_iff_exists_dense_subgroup_topologicalCentre_isSchur_tendsto_one.mpr
      ⟨topologicalCentreSubgroup CantorChartGroup,
        IsAdmissibleRightTopologicalGroup.dense_topologicalCentre, Set.Subset.rfl, h⟩)

/-- There exist a chart group `G` and a Schur ultrafilter on `topologicalCentreSubgroup G` that
does not converge to `(1 : G)`. -/
theorem exists_isChartGroup_schur_on_centre_not_tendsto_one :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsChartGroup G)
      (u : Ultrafilter (topologicalCentreSubgroup G)),
      IsSchur u ∧
        ¬ Filter.Tendsto ((↑) : topologicalCentreSubgroup G → G) (u : Filter _) (𝓝 (1 : G)) :=
  ⟨CantorChartGroup, inferInstance, inferInstance, inferInstance,
    exists_isSchur_on_topologicalCentre_cantorChartGroup_not_tendsto_one⟩

/-- There exist a group `H` and a closed congruence `ρ` on `Ultrafilter H` that merges all
idempotent ultrafilters to `1`, but does not merge all Schur ultrafilters to `1`. -/
theorem exists_closedCongruence_idempotent_not_schur :
    ∃ (H : Type) (_ : Group H) (ρ : Con (Ultrafilter H)),
      IsClosedCongruence ρ ∧
        (∀ e : Ultrafilter H, IsIdempotentElem e → ρ e 1) ∧
        ¬ ∀ u : Ultrafilter H, IsSchur u → ρ u 1 := by
  let H : Type := topologicalCentreSubgroup CantorChartGroup
  let i : H →* CantorChartGroup := (topologicalCentreSubgroup CantorChartGroup).subtype
  have hrange : Set.range i ⊆ (topologicalCentre CantorChartGroup : Set CantorChartGroup) := by
    rintro _ ⟨x, rfl⟩; exact x.2
  have hdense : DenseRange i := by
    have hrange_eq : Set.range i = (topologicalCentre CantorChartGroup : Set CantorChartGroup) := by
      ext x; exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    simpa only [DenseRange, hrange_eq] using
      (IsAdmissibleRightTopologicalGroup.dense_topologicalCentre (G := CantorChartGroup))
  let φ : Ultrafilter H →* CantorChartGroup := ultrafilterExtendMonoidHom i hrange
  have hφ_cont : Continuous φ := continuous_ultrafilterExtendMonoidHom i hrange
  have hφ_surj : Function.Surjective φ :=
    surjective_ultrafilterExtendMonoidHom_of_denseRange hrange hdense
  let ρ : Con (Ultrafilter H) := Con.ker φ
  have hclosed : IsClosedCongruence ρ := isClosedCongruence_ker hφ_cont
  have hgrp : IsGroupCongruence ρ := isGroupCongruence_ker_of_surjective hφ_surj
  have htheta : thetaCon H ≤ ρ := thetaCon_le_of_isGroupCongruence hclosed hgrp
  refine ⟨H, inferInstance, ρ, hclosed,
    fun e he => htheta (thetaCon_rel_one_of_isIdempotentElem he), fun hall => ?_⟩
  refine not_isTopologicalGroup_cantorChartGroup
    (compact_isTopologicalGroup_iff_exists_surjective_schur_eq_one.mpr
      ⟨H, inferInstance, φ, hφ_cont, hφ_surj, fun u hu => ?_⟩).2
  have hρ : ρ u 1 := hall u hu
  rwa [Con.ker_apply, φ.map_one] at hρ

/-- Discrete-group formulation: there exist a discrete group `H` and a closed congruence `ρ` on
`Ultrafilter H` merging all idempotents to `1` while failing to merge all Schur ultrafilters to
`1`. -/
theorem exists_discrete_group_closedCongruence_idempotent_not_schur :
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H),
      DiscreteTopology H ∧
        ∃ ρ : Con (Ultrafilter H), IsClosedCongruence ρ ∧
          (∀ e : Ultrafilter H, IsIdempotentElem e → ρ e 1) ∧
          ¬ ∀ u : Ultrafilter H, IsSchur u → ρ u 1 := by
  obtain ⟨H, instH, ρ, hcl, hidem, hnot⟩ := exists_closedCongruence_idempotent_not_schur
  let τ : TopologicalSpace H := ⊥
  have hdisc : @DiscreteTopology H τ := { eq_bot := rfl }
  exact ⟨H, instH, τ, hdisc, ρ, hcl, hidem, hnot⟩

/-- There exists a group `H` on which `thetaCon H` is strictly finer than `xiCon H`
(`thetaCon H < xiCon H`). -/
theorem exists_group_thetaCon_lt_xiCon :
    ∃ (H : Type) (_ : Group H), thetaCon H < xiCon H := by
  obtain ⟨H, instH, ρ, hclosed, hidem, hnot⟩ := exists_closedCongruence_idempotent_not_schur
  let _ : Group H := instH
  refine ⟨H, instH, lt_of_le_of_ne (thetaCon_le_xiCon H) fun heq => hnot fun u hu => ?_⟩
  have htheta_le : thetaCon H ≤ ρ := by
    rw [thetaCon_def, closedConGen_le_iff hclosed]
    rintro e _ ⟨he, rfl⟩; exact hidem e he
  exact htheta_le (heq ▸ xiCon_rel_one_of_isSchur hu)

end CounterexampleAndSeparation

/-! ### Non-degenerate intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate infinite, non-abelian, compact, Hausdorff, non-discrete topological group
`Equiv.Perm (Fin 3) × (ℕ → Multiplicative (ZMod 2))` jointly satisfying the hypotheses of the Bohr
compactification, universal chartification, and compact Schur convergence theorems. -/
theorem exists_nonabelian_infinite_compact_isTopologicalGroup_witness :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      Infinite G ∧ (∃ a b : G, a * b ≠ b * a) ∧ CompactSpace G ∧ T2Space G ∧
        ¬ DiscreteTopology G ∧ IsTopologicalGroup G ∧ IsChartGroup G ∧
        IsBohrCompactification G (psiCon G).Quotient (canonicalQuotientHom (psiCon G)) ∧
        IsUniversalChartification G (phiCon G).Quotient (canonicalQuotientHom (phiCon G)) ∧
        ∃ u : Ultrafilter G, u.IsFree ∧ IsInfinitarySchur u ∧ (u : Filter G) ≤ 𝓝 1 := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have _ : CompactSpace (Equiv.Perm (Fin 3)) := Finite.compactSpace
  have _ : IsTopologicalGroup (Equiv.Perm (Fin 3)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let G : Type := Equiv.Perm (Fin 3) × (ℕ → Multiplicative (ZMod 2))
  have hnoncomm : ∃ a b : G, a * b ≠ b * a := by
    refine ⟨(Equiv.swap 0 1, 1), (Equiv.swap 1 2, 1), fun h => ?_⟩
    have h1 := Equiv.Perm.ext_iff.mp (Prod.ext_iff.mp h).1 0
    revert h1; decide
  have hnot_disc : ¬ DiscreteTopology G := by
    intro hdisc
    have hopen : IsOpen {(1 : G)} := isOpen_discrete {(1 : G)}
    have hproj : Continuous (fun s : ℕ → Multiplicative (ZMod 2) => ((1, s) : G)) :=
      continuous_const.prodMk continuous_id
    have hnhds : ((fun s : ℕ → Multiplicative (ZMod 2) => ((1, s) : G)) ⁻¹' {(1 : G)}) ∈
        𝓝 (1 : ℕ → Multiplicative (ZMod 2)) := (hopen.preimage hproj).mem_nhds rfl
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    obtain ⟨I, t, ht, hIsub⟩ := hnhds
    let m : ℕ := I.sup id + 1
    have hm_not : m ∉ I := fun hm =>
      Nat.not_succ_le_self (I.sup id) (Finset.le_sup (f := id) hm)
    let s : ℕ → Multiplicative (ZMod 2) :=
      fun n => if n = m then Multiplicative.ofAdd 1 else 1
    have hs_mem : s ∈ (I : Set ℕ).pi t := fun n hn => by
      have hnm : n ≠ m := fun h => hm_not (h ▸ Finset.mem_coe.mp hn)
      simpa [s, hnm] using mem_of_mem_nhds (ht n)
    have hs1 : s = 1 := (Prod.ext_iff.mp (Set.mem_singleton_iff.mp (hIsub hs_mem))).2
    have h01 : (1 : ZMod 2) = 0 :=
      Multiplicative.ofAdd.injective (by simpa [s] using congrFun hs1 m)
    exact one_ne_zero h01
  have hchart : IsChartGroup G := isChartGroup_of_isTopologicalGroup G
  obtain ⟨u, hfree, hidem⟩ := exists_isFree_isIdempotentElem (G := G)
  have hinfSchur : IsInfinitarySchur u := IsIdempotentElem.isInfinitarySchur_of_isFree hidem hfree
  exact ⟨G, inferInstance, inferInstance, inferInstance, hnoncomm, inferInstance, inferInstance,
    hnot_disc, inferInstance, hchart, isBohrCompactification_psiQuotient G,
    isUniversalChartification_phiQuotient G, u, hfree, hinfSchur,
    tendsto_one_of_isSchur_of_compact_isTopologicalGroup hinfSchur.isSchur⟩

/-- On the discrete infinite group `Multiplicative ℤ`, there exists a free infinitary Schur
ultrafilter `u` that does not converge to `1` in `Multiplicative ℤ` yet maps to `1` in the Bohr
compactification `(xiCon (Multiplicative ℤ)).Quotient`. -/
theorem exists_free_isInfinitarySchur_discrete_not_tendsto_one :
    let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
    ∃ u : Ultrafilter (Multiplicative ℤ),
      u.IsFree ∧ IsInfinitarySchur u ∧
        ¬ (u : Filter (Multiplicative ℤ)) ≤ 𝓝 1 ∧
        (xiCon (Multiplicative ℤ)).mk' u = 1 := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  have _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  obtain ⟨u, hfree, hidem⟩ := exists_isFree_isIdempotentElem (G := Multiplicative ℤ)
  have hinfSchur : IsInfinitarySchur u := IsIdempotentElem.isInfinitarySchur_of_isFree hidem hfree
  refine ⟨u, hfree, hinfSchur, ?_, ?_⟩
  · intro hle
    have hmem : u ∈ ultSet (Multiplicative ℤ) := mem_ultSet_iff.mpr hle
    rw [ultSet_eq_singleton_one_of_discreteTopology, Set.mem_singleton_iff] at hmem
    exact Ultrafilter.not_isFree_pure 1 (hmem ▸ hfree)
  · exact ((Con.eq (xiCon (Multiplicative ℤ))).mpr
      (xiCon_rel_one_of_isSchur hinfSchur.isSchur)).trans (xiCon (Multiplicative ℤ)).mk'.map_one

end NonVacuityWitnesses

end Papers.arxiv_2409_07280
