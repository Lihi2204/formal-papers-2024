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

public import PaperLib.Topology.Algebra.Group.BohrTopology
public import PaperLib.Topology.Algebra.Group.RaikovCompletion
public import Papers.arxiv_2409_07280.Defs
import PaperLib.Topology.Algebra.Group.EllisContinuity
import Mathlib.Tactic.Group
import Papers.arxiv_2409_07280.SchurAlgebra

/-!
# Bohr Compactification of Topological Groups via Schur Ultrafilters

This module formalizes Section 4 and the Bohr compactification theorems of
Section 2 of `arXiv:2409.07280` (Serhii Bardyla
and Pavol Zlatoš, *Schur ultrafilters and Bohr compactifications of topological groups*) under
standard Lean axioms.

## Main declarations

- `ultrafilterExtendMulHom`, `existsUnique_continuous_mulHom_extend`,
  `ultrafilterExtendMonoidHom`, `existsUnique_continuous_monoidHom_extend`: continuous homomorphic
  extensions to `Ultrafilter X` into `topologicalCentre Y`.
- `continuous_quotient_comp_iff`, `isClosedMap_quotient_mk_of_isClosed`,
  `t2Space_quotient_of_isClosed`: quotient continuity and closed equivalence relations.
- `isUnit_of_forall_isIdempotentElem_eq_one`, `isGroupCongruence_of_thetaCon_le`,
  `thetaCon_le_iff_isChartSemigroup`, `continuous_canonicalQuotientHom_iff_phiCon_le`:
  Ellis–Zlatoš group criterion, chart-group quotients, and continuity of `canonicalQuotientHom ρ`.
- `isTopologicalGroup_of_locallyCompact_separatelyContinuousMul`,
  `isBohrCompactification_psiQuotient`, `isBohrCompactification_xiQuotient`,
  `isBohrCompactification_xiQuotient_commGroup`, `additiveXiQuotientContinuousAddEquivBohr`,
  `compact_isTopologicalGroup_iff_exists_surjective_schur_eq_one`: Ellis continuity, Bohr
  compactifications, `AddRaikovCompletion (Bohr A)` bridges, and compact group characterization.

## Source correspondence

- Section 2: Theorems 2.5, 2.6, and 2.7.
- Section 4: Proposition 4.1, Lemma 4.2,
  Proposition 4.3, Proposition 4.4, Theorem 4.5, and Proposition 4.6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_07280

open Filter Topology

universe u v w

/-! ### Stone–Čech homomorphic extension -/

section UltrafilterExtendSemigroup
variable {X : Type u} {Y : Type v} [Semigroup X] [Semigroup Y] [TopologicalSpace Y]
  [CompactSpace Y] [T2Space Y] [IsRightTopologicalSemigroup Y]

/-- Continuous multiplicative homomorphism `Ultrafilter X →ₙ* Y` extending `f : X →ₙ* Y` when
`Set.range f` lies in `topologicalCentre Y`. -/
noncomputable def ultrafilterExtendMulHom (f : X →ₙ* Y)
    (hf : Set.range f ⊆ (topologicalCentre Y : Set Y)) : Ultrafilter X →ₙ* Y where
  toFun := Ultrafilter.extend f
  map_mul' u v := by
    let φ : Ultrafilter X → Y := Ultrafilter.extend f
    have hlim_u : Tendsto f (u : Filter X) (𝓝 (φ u)) := ultrafilter_extend_eq_iff.mp rfl
    have hlim_v : Tendsto f (v : Filter X) (𝓝 (φ v)) := ultrafilter_extend_eq_iff.mp rfl
    have hlim_uv : Tendsto f ((u * v : Ultrafilter X) : Filter X) (𝓝 (φ (u * v))) :=
      ultrafilter_extend_eq_iff.mp rfl
    refine tendsto_nhds_unique hlim_uv (tendsto_nhds.mpr fun W hWopen hWmem => ?_)
    have hUopen : IsOpen ((· * φ v) ⁻¹' W) :=
      hWopen.preimage (IsRightTopologicalSemigroup.continuous_mul_right (φ v))
    have hUu : {a : X | f a * φ v ∈ W} ∈ u := hlim_u (hUopen.mem_nhds hWmem)
    change f ⁻¹' W ∈ u * v; rw [mem_ultrafilter_mul_iff]
    refine Filter.mem_of_superset hUu fun a ha => ?_
    have hfa : Continuous (f a * ·) := mem_topologicalCentre_iff.mp (hf ⟨a, rfl⟩)
    exact Filter.mem_of_superset (hlim_v ((hWopen.preimage hfa).mem_nhds ha)) fun b hb => by
      simpa [f.map_mul] using hb
theorem ultrafilterExtendMulHom_def (f : X →ₙ* Y)
    (hf : Set.range f ⊆ (topologicalCentre Y : Set Y)) :
    ⇑(ultrafilterExtendMulHom f hf) = Ultrafilter.extend f := by rfl
@[simp, grind =] theorem ultrafilterExtendMulHom_apply (f : X →ₙ* Y)
    (hf : Set.range f ⊆ (topologicalCentre Y : Set Y)) (u : Ultrafilter X) :
    ultrafilterExtendMulHom f hf u = Ultrafilter.extend f u := by rfl
theorem ultrafilterExtendMulHom_pure (f : X →ₙ* Y)
    (hf : Set.range f ⊆ (topologicalCentre Y : Set Y)) (x : X) :
    ultrafilterExtendMulHom f hf (pure x) = f x := ultrafilter_extend_pure f x
theorem continuous_ultrafilterExtendMulHom (f : X →ₙ* Y)
    (hf : Set.range f ⊆ (topologicalCentre Y : Set Y)) :
    Continuous (ultrafilterExtendMulHom f hf) := continuous_ultrafilter_extend f

/-- Every semigroup homomorphism `f : X →ₙ* Y` into `topologicalCentre Y` extends to a unique
continuous homomorphism `Ultrafilter X →ₙ* Y` on the Stone–Čech compactification of `X`. -/
theorem existsUnique_continuous_mulHom_extend (f : X →ₙ* Y)
    (hf : Set.range f ⊆ (topologicalCentre Y : Set Y)) :
    ∃! φ : Ultrafilter X →ₙ* Y, Continuous φ ∧ ∀ x : X, φ (pure x) = f x :=
  ⟨ultrafilterExtendMulHom f hf,
    ⟨continuous_ultrafilterExtendMulHom f hf, ultrafilterExtendMulHom_pure f hf⟩, fun _ hψ =>
    DFunLike.coe_injective (denseRange_pure.equalizer hψ.1
      (continuous_ultrafilterExtendMulHom f hf) (funext fun x => by simp [hψ.2 x]))⟩
end UltrafilterExtendSemigroup

section UltrafilterExtendMonoid
variable {G : Type u} {H : Type v} [Monoid G] [Monoid H] [TopologicalSpace H] [CompactSpace H]
  [T2Space H] [IsRightTopologicalSemigroup H]

/-- Continuous monoid homomorphism `Ultrafilter G →* H` extending `f : G →* H` when `Set.range f`
lies in `topologicalCentre H`. -/
noncomputable def ultrafilterExtendMonoidHom (f : G →* H)
    (hf : Set.range f ⊆ (topologicalCentre H : Set H)) : Ultrafilter G →* H where
  toFun := Ultrafilter.extend f
  map_one' := by rw [ultrafilter_one_eq_pure, ultrafilter_extend_pure, f.map_one]
  map_mul' := (ultrafilterExtendMulHom f.toMulHom hf).map_mul'
theorem ultrafilterExtendMonoidHom_def (f : G →* H)
    (hf : Set.range f ⊆ (topologicalCentre H : Set H)) :
    ⇑(ultrafilterExtendMonoidHom f hf) = Ultrafilter.extend f := by rfl
@[simp, grind =] theorem ultrafilterExtendMonoidHom_apply (f : G →* H)
    (hf : Set.range f ⊆ (topologicalCentre H : Set H)) (u : Ultrafilter G) :
    ultrafilterExtendMonoidHom f hf u = Ultrafilter.extend f u := by rfl
theorem ultrafilterExtendMonoidHom_pure (f : G →* H)
    (hf : Set.range f ⊆ (topologicalCentre H : Set H)) (x : G) :
    ultrafilterExtendMonoidHom f hf (pure x) = f x := ultrafilter_extend_pure f x
@[simp] theorem ultrafilterExtendMonoidHom_comp_pureMonoidHom (f : G →* H)
    (hf : Set.range f ⊆ (topologicalCentre H : Set H)) :
    (ultrafilterExtendMonoidHom f hf).comp (pureMonoidHom G) = f := by ext x; simp
theorem continuous_ultrafilterExtendMonoidHom (f : G →* H)
    (hf : Set.range f ⊆ (topologicalCentre H : Set H)) :
    Continuous (ultrafilterExtendMonoidHom f hf) := continuous_ultrafilter_extend f

/-- Unique continuous monoid homomorphism extension to `Ultrafilter G`. -/
theorem existsUnique_continuous_monoidHom_extend (f : G →* H)
    (hf : Set.range f ⊆ (topologicalCentre H : Set H)) :
    ∃! φ : Ultrafilter G →* H, Continuous φ ∧ ∀ x : G, φ (pure x) = f x :=
  ⟨ultrafilterExtendMonoidHom f hf,
    ⟨continuous_ultrafilterExtendMonoidHom f hf, ultrafilterExtendMonoidHom_pure f hf⟩,
    fun _ hψ => DFunLike.coe_injective (denseRange_pure.equalizer hψ.1
      (continuous_ultrafilterExtendMonoidHom f hf) (funext fun x => by simp [hψ.2 x]))⟩

/-- When `f : G →* H` has dense range in `H`, `ultrafilterExtendMonoidHom f hf` is surjective. -/
theorem surjective_ultrafilterExtendMonoidHom_of_denseRange {f : G →* H}
    (hf : Set.range f ⊆ (topologicalCentre H : Set H)) (hdense : DenseRange f) :
    Function.Surjective (ultrafilterExtendMonoidHom f hf) := by
  rw [← Set.range_eq_univ]
  have hcl := (isCompact_range (continuous_ultrafilterExtendMonoidHom f hf)).isClosed
  have hsub : Set.range f ⊆ Set.range (ultrafilterExtendMonoidHom f hf) := by
    rintro _ ⟨x, rfl⟩; exact ⟨pure x, ultrafilterExtendMonoidHom_pure f hf x⟩
  exact Set.eq_univ_of_univ_subset (hdense.closure_eq ▸ hcl.closure_subset_iff.mpr hsub)
end UltrafilterExtendMonoid

/-! ### Quotient continuity and closed equivalence relations -/

section QuotientContinuity
/-- A map out of `Quotient s` is continuous iff its composition with `Quotient.mk s` is
continuous. -/
theorem continuous_quotient_comp_iff {X : Type u} {Z : Type v} [TopologicalSpace X]
    [TopologicalSpace Z] (s : Setoid X) {f : X → Z} {g : Quotient s → Z}
    (hfg : f = g ∘ Quotient.mk s) : Continuous g ↔ Continuous f := by
  subst hfg
  exact ⟨fun hg => hg.comp (by let _ : Setoid X := s; exact continuous_quotient_mk'),
    fun hf => ⟨fun U hU => isOpen_coinduced.mpr (hf.isOpen_preimage U hU)⟩⟩
/-- Congruence-quotient specialization of `continuous_quotient_comp_iff` along `Quotient.mk`. -/
theorem continuous_conQuotient_comp_iff {S : Type u} {Z : Type v} [Mul S] [TopologicalSpace S]
    [TopologicalSpace Z] (ρ : Con S) {f : S → Z} {g : ρ.Quotient → Z}
    (hfg : f = g ∘ Quotient.mk ρ.toSetoid) : Continuous g ↔ Continuous f :=
  continuous_quotient_comp_iff ρ.toSetoid hfg
/-- Congruence-quotient specialization of `continuous_quotient_comp_iff` along `ρ.mk'`. -/
theorem continuous_conQuotient_comp_mk'_iff {S : Type u} {Z : Type v} [MulOneClass S]
    [TopologicalSpace S] [TopologicalSpace Z] (ρ : Con S) {f : S → Z} {g : ρ.Quotient → Z}
    (hfg : f = g ∘ ρ.mk') : Continuous g ↔ Continuous f :=
  continuous_quotient_comp_iff ρ.toSetoid hfg

/-- On a compact Hausdorff space `X`, the quotient projection of any closed equivalence relation
is a closed map. -/
theorem isClosedMap_quotient_mk_of_isClosed {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (s : Setoid X) (hs : IsClosed {p : X × X | s p.1 p.2}) :
    IsClosedMap (Quotient.mk s) := fun F hF => by
  rw [isClosed_coinduced]; change IsClosed ((Quotient.mk s) ⁻¹' ((Quotient.mk s) '' F))
  have heq : (Quotient.mk s) ⁻¹' ((Quotient.mk s) '' F) =
      Prod.snd '' ((F ×ˢ Set.univ) ∩ {p : X × X | s p.1 p.2}) := by
    ext x; simp only [Set.mem_preimage, Set.mem_image, Quotient.eq, Prod.exists,
      Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq]
    exact ⟨fun ⟨y, hyF, hyx⟩ => ⟨y, x, ⟨hyF, hyx⟩, rfl⟩,
      fun ⟨y, _, ⟨hyF, hyx⟩, rfl⟩ => ⟨y, hyF, hyx⟩⟩
  rw [heq]; exact (((hF.prod isClosed_univ).inter hs).isCompact.image continuous_snd).isClosed

/-- On a compact Hausdorff space `X`, the quotient by any closed equivalence relation is
Hausdorff. -/
theorem t2Space_quotient_of_isClosed {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (s : Setoid X) (hs : IsClosed {p : X × X | s p.1 p.2}) :
    T2Space (Quotient s) := by
  have hclosedMap : IsClosedMap (Quotient.mk s) := isClosedMap_quotient_mk_of_isClosed s hs
  refine ⟨fun q₁ q₂ hne => ?_⟩
  obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
  have hfiber : ∀ x₀ : X, IsClosed ((Quotient.mk s) ⁻¹' {Quotient.mk s x₀}) := fun x₀ => by
    have heq : (Quotient.mk s) ⁻¹' {Quotient.mk s x₀} =
        (fun x : X => (x, x₀)) ⁻¹' {p : X × X | s p.1 p.2} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Quotient.eq]
    rw [heq]; exact hs.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨U₁, U₂, hU₁, hU₂, hsub₁, hsub₂, hdisjU⟩ := normal_separation (hfiber x₁) (hfiber x₂)
    (Set.disjoint_left.mpr fun _ hx₁ hx₂ => hne (hx₁.symm.trans hx₂))
  refine ⟨((Quotient.mk s) '' U₁ᶜ)ᶜ, ((Quotient.mk s) '' U₂ᶜ)ᶜ,
    (hclosedMap _ hU₁.isClosed_compl).isOpen_compl,
    (hclosedMap _ hU₂.isClosed_compl).isOpen_compl,
    fun ⟨z, hz, hzx⟩ => hz (hsub₁ hzx), fun ⟨z, hz, hzx⟩ => hz (hsub₂ hzx), ?_⟩
  rw [Set.disjoint_left]; intro q hq₁ hq₂; obtain ⟨z, rfl⟩ := Quotient.exists_rep q
  exact Set.disjoint_left.mp hdisjU
    (by_contra fun hz => hq₁ ⟨z, hz, rfl⟩) (by_contra fun hz => hq₂ ⟨z, hz, rfl⟩)

scoped instance instIsRightTopologicalSemigroupConQuotient {S : Type u} [Semigroup S]
    [TopologicalSpace S] [IsRightTopologicalSemigroup S] (ρ : Con S) :
    IsRightTopologicalSemigroup ρ.Quotient where
  continuous_mul_right q := by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    exact (continuous_conQuotient_comp_iff ρ (f := Quotient.mk ρ.toSetoid ∘ (· * y)) rfl).mpr
      (continuous_quotient_mk'.comp (IsRightTopologicalSemigroup.continuous_mul_right y))
end QuotientContinuity

/-! ### Ellis–Zlatoš group criterion and chart-group quotients -/

section ChartQuotients
/-- In any compact Hausdorff right-topological monoid whose sole idempotent is `1`, every element
is a unit. -/
theorem isUnit_of_forall_isIdempotentElem_eq_one {Q : Type u} [Monoid Q] [TopologicalSpace Q]
    [CompactSpace Q] [T2Space Q] [IsRightTopologicalSemigroup Q]
    (hidem : ∀ e : Q, IsIdempotentElem e → e = 1) (x : Q) : IsUnit x := by
  have hleft_inv : ∀ a : Q, ∃ b : Q, b * a = 1 := fun a => by
    let L : Subsemigroup Q :=
      { carrier := Semigroup.principalLeftIdeal a
        mul_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u * a * v, by simp [mul_assoc]⟩ }
    have _ : Nonempty L := ⟨⟨1 * a, 1, rfl⟩⟩
    have _ : CompactSpace L :=
      isCompact_iff_compactSpace.mp (Semigroup.isCompact_principalLeftIdeal a)
    obtain ⟨⟨e, b, hba⟩, he_idem⟩ :=
      Semigroup.exists_isIdempotentElem_of_isRightTopologicalSemigroup (S := L)
    exact ⟨b, hba.trans (hidem e (congrArg Subtype.val he_idem))⟩
  obtain ⟨y, hyx⟩ := hleft_inv x; obtain ⟨z, hzy⟩ := hleft_inv y
  refine ⟨⟨x, y, ?_, hyx⟩, rfl⟩
  calc x * y = (z * y) * (x * y) := by rw [hzy, one_mul]
    _ = z * ((y * x) * y) := by simp [mul_assoc]
    _ = 1 := by rw [hyx, one_mul, hzy]
/-- Every compact Hausdorff right-topological monoid whose only idempotent is `1` satisfies
`IsGroupSemigroup`. -/
theorem isGroupSemigroup_of_forall_isIdempotentElem_eq_one {Q : Type u} [Monoid Q]
    [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] [IsRightTopologicalSemigroup Q]
    (hidem : ∀ e : Q, IsIdempotentElem e → e = 1) : IsGroupSemigroup Q :=
  isGroupSemigroup_monoid_iff.mpr (isUnit_of_forall_isIdempotentElem_eq_one hidem)

section GroupRho
variable {G : Type u} [Group G]
/-- If `ρ` is a closed congruence on `Ultrafilter G` with `thetaCon G ≤ ρ`, then `ρ` is a group
congruence. -/
theorem isGroupCongruence_of_thetaCon_le {ρ : Con (Ultrafilter G)}
    (hclosed : IsClosedCongruence ρ) (hle : thetaCon G ≤ ρ) : IsGroupCongruence ρ := by
  let _ : T2Space ρ.Quotient := hclosed.t2Space_quotient
  rw [isGroupCongruence_iff]
  refine isGroupSemigroup_of_forall_isIdempotentElem_eq_one fun q hq => ?_
  let F : Subsemigroup (Ultrafilter G) :=
    { carrier := ρ.mk' ⁻¹' {q}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha hb ⊢; rw [map_mul, ha, hb, hq] }
  obtain ⟨u₀, rfl⟩ := Quotient.exists_rep q
  have _ : Nonempty F := ⟨⟨u₀, rfl⟩⟩
  have _ : CompactSpace F :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage (continuous_con_mk' ρ)).isCompact
  obtain ⟨⟨e, heq⟩, he_idem⟩ :=
    Semigroup.exists_isIdempotentElem_of_isRightTopologicalSemigroup (S := F)
  have hρe1 : ρ e 1 := hle (thetaCon_rel_one_of_isIdempotentElem (congrArg Subtype.val he_idem))
  exact heq.symm.trans (((Con.eq ρ).mpr hρe1).trans ρ.mk'.map_one)

/-- Every closed group congruence on `Ultrafilter G` contains `thetaCon G`. -/
theorem thetaCon_le_of_isGroupCongruence {ρ : Con (Ultrafilter G)}
    (hclosed : IsClosedCongruence ρ) (hgrp : IsGroupCongruence ρ) : thetaCon G ≤ ρ := by
  rw [thetaCon_def, closedConGen_le_iff hclosed]; rintro u _ ⟨hu, rfl⟩
  obtain ⟨v, hv⟩ := isGroupSemigroup_monoid_iff.mp (isGroupCongruence_iff.mp hgrp) (ρ.mk' u)
  have hidem : v * v = v := Units.ext (by rw [Units.val_mul, hv]; exact hu.map ρ.mk')
  have hv1 : v = 1 := mul_left_cancel (hidem.trans (mul_one v).symm)
  exact (Con.eq ρ).mp ((hv.symm.trans (congrArg Units.val hv1)).trans ρ.mk'.map_one.symm)

/-- Every image `canonicalQuotientHom ρ g` belongs to `topologicalCentre ρ.Quotient`. -/
theorem canonicalQuotientHom_mem_topologicalCentre (ρ : Con (Ultrafilter G)) (g : G) :
    canonicalQuotientHom ρ g ∈ topologicalCentre ρ.Quotient := by
  rw [mem_topologicalCentre_iff]
  refine (continuous_conQuotient_comp_mk'_iff ρ (f := ρ.mk' ∘ (pure g * ·)) ?_).mpr
    ((continuous_con_mk' ρ).comp (mem_topologicalCentre_iff.mp (pure_mem_topologicalCentre g)))
  ext u; simp [canonicalQuotientHom_apply]
theorem range_canonicalQuotientHom_subset_topologicalCentre (ρ : Con (Ultrafilter G)) :
    Set.range (canonicalQuotientHom ρ) ⊆ (topologicalCentre ρ.Quotient : Set ρ.Quotient) := by
  rintro _ ⟨g, rfl⟩; exact canonicalQuotientHom_mem_topologicalCentre ρ g
theorem dense_topologicalCentre_conQuotient (ρ : Con (Ultrafilter G)) :
    Dense (topologicalCentre ρ.Quotient : Set ρ.Quotient) :=
  (denseRange_canonicalQuotientHom ρ).mono (range_canonicalQuotientHom_subset_topologicalCentre ρ)

/-- For a closed congruence `ρ` on `Ultrafilter G`, `thetaCon G ≤ ρ` holds if and only if
`ρ.Quotient` is a chart semigroup with `Set.range (canonicalQuotientHom ρ)` in its topological
centre. -/
theorem thetaCon_le_iff_isChartSemigroup {ρ : Con (Ultrafilter G)}
    (hclosed : IsClosedCongruence ρ) :
    thetaCon G ≤ ρ ↔ IsChartSemigroup ρ.Quotient ∧
      Set.range (canonicalQuotientHom ρ) ⊆ (topologicalCentre ρ.Quotient : Set ρ.Quotient) := by
  refine ⟨fun hle => ⟨?_, range_canonicalQuotientHom_subset_topologicalCentre ρ⟩,
    fun ⟨hchart, _⟩ => thetaCon_le_of_isGroupCongruence hclosed hchart.isGroupCongruence⟩
  exact isChartSemigroup_iff.mpr ⟨isGroupCongruence_iff.mp
    (isGroupCongruence_of_thetaCon_le hclosed hle), inferInstance, hclosed.t2Space_quotient,
    inferInstance, dense_topologicalCentre_conQuotient ρ⟩

/-- Canonical `Group` structure on `ρ.Quotient` extending `Monoid ρ.Quotient` definitionally when
`ρ` is a closed congruence with `thetaCon G ≤ ρ`. -/
@[expose, instance_reducible]
noncomputable def chartQuotientGroup {ρ : Con (Ultrafilter G)} (hclosed : IsClosedCongruence ρ)
    (hle : thetaCon G ≤ ρ) : Group ρ.Quotient :=
  let hinv : ∀ x : ρ.Quotient, ∃ y : ρ.Quotient, y * x = 1 := fun x => by
    obtain ⟨u, rfl⟩ := isGroupSemigroup_monoid_iff.mp
      (isGroupCongruence_iff.mp (isGroupCongruence_of_thetaCon_le hclosed hle)) x
    exact ⟨↑u⁻¹, u.inv_mul⟩
  { (inferInstance : Monoid ρ.Quotient) with
    inv := fun x => Classical.choose (hinv x)
    inv_mul_cancel := fun x => Classical.choose_spec (hinv x) }
/-- `IsChartGroup` structure on `ρ.Quotient` when `ρ` is closed and `thetaCon G ≤ ρ`. -/
theorem isChartGroup_quotient_of_thetaCon_le {ρ : Con (Ultrafilter G)}
    (hclosed : IsClosedCongruence ρ) (hle : thetaCon G ≤ ρ) :
    @IsChartGroup ρ.Quotient (chartQuotientGroup hclosed hle) inferInstance :=
  @IsChartGroup.mk' ρ.Quotient (chartQuotientGroup hclosed hle) inferInstance
    inferInstance hclosed.t2Space_quotient inferInstance (dense_topologicalCentre_conQuotient ρ)
scoped instance instT2SpaceThetaQuotient : T2Space (thetaCon G).Quotient :=
  (isClosedCongruence_thetaCon G).t2Space_quotient
scoped instance instT2SpaceXiQuotient : T2Space (xiCon G).Quotient :=
  (isClosedCongruence_xiCon G).t2Space_quotient
scoped instance instT2SpacePhiQuotient [TopologicalSpace G] : T2Space (phiCon G).Quotient :=
  (isClosedCongruence_phiCon G).t2Space_quotient
scoped instance instT2SpacePsiQuotient [TopologicalSpace G] : T2Space (psiCon G).Quotient :=
  (isClosedCongruence_psiCon G).t2Space_quotient
/-- Scoped `Group` structure on `(thetaCon G).Quotient`. -/
noncomputable scoped instance instGroupThetaQuotient : Group (thetaCon G).Quotient :=
  chartQuotientGroup (isClosedCongruence_thetaCon G) le_rfl
/-- Scoped `Group` structure on `(xiCon G).Quotient`. -/
noncomputable scoped instance instGroupXiQuotient : Group (xiCon G).Quotient :=
  chartQuotientGroup (isClosedCongruence_xiCon G) (thetaCon_le_xiCon G)
/-- Scoped `Group` structure on `(phiCon G).Quotient`. -/
noncomputable scoped instance instGroupPhiQuotient [TopologicalSpace G] :
    Group (phiCon G).Quotient :=
  chartQuotientGroup (isClosedCongruence_phiCon G) (thetaCon_le_phiCon G)
/-- Scoped `Group` structure on `(psiCon G).Quotient`. -/
noncomputable scoped instance instGroupPsiQuotient [TopologicalSpace G] :
    Group (psiCon G).Quotient :=
  chartQuotientGroup (isClosedCongruence_psiCon G)
    ((thetaCon_le_phiCon G).trans (phiCon_le_psiCon G))
scoped instance instIsChartGroupThetaQuotient : IsChartGroup (thetaCon G).Quotient :=
  isChartGroup_quotient_of_thetaCon_le (isClosedCongruence_thetaCon G) le_rfl
scoped instance instIsChartGroupXiQuotient : IsChartGroup (xiCon G).Quotient :=
  isChartGroup_quotient_of_thetaCon_le (isClosedCongruence_xiCon G) (thetaCon_le_xiCon G)
scoped instance instIsChartGroupPhiQuotient [TopologicalSpace G] :
    IsChartGroup (phiCon G).Quotient :=
  isChartGroup_quotient_of_thetaCon_le (isClosedCongruence_phiCon G) (thetaCon_le_phiCon G)
scoped instance instIsChartGroupPsiQuotient [TopologicalSpace G] :
    IsChartGroup (psiCon G).Quotient :=
  isChartGroup_quotient_of_thetaCon_le (isClosedCongruence_psiCon G)
    ((thetaCon_le_phiCon G).trans (phiCon_le_psiCon G))
end GroupRho
end ChartQuotients

/-! ### Continuity of the canonical quotient homomorphism -/

section CanonicalQuotientHomContinuity
variable {G : Type u} [Group G]
/-- Along any ultrafilter `u : Ultrafilter G`, `canonicalQuotientHom ρ` converges to `ρ.mk' u`. -/
theorem tendsto_canonicalQuotientHom_ultrafilter (ρ : Con (Ultrafilter G)) (u : Ultrafilter G) :
    Tendsto (canonicalQuotientHom ρ) (u : Filter G) (𝓝 (ρ.mk' u)) := by
  have heq : ⇑(canonicalQuotientHom ρ) = ⇑ρ.mk' ∘ pure := funext (canonicalQuotientHom_apply ρ)
  rw [heq]; exact (continuous_con_mk' ρ).continuousAt.tendsto.comp u.tendsto_pure_self

variable [TopologicalSpace G]
/-- If `phiCon G ≤ ρ`, `canonicalQuotientHom ρ` converges to `1` along every `u ∈ ultSet G`. -/
theorem tendsto_canonicalQuotientHom_nhds_one_of_mem_ultSet {ρ : Con (Ultrafilter G)}
    (hle : phiCon G ≤ ρ) {u : Ultrafilter G} (hu : u ∈ ultSet G) :
    Tendsto (canonicalQuotientHom ρ) (u : Filter G) (𝓝 1) := by
  have hmk : ρ.mk' u = 1 :=
    ((Con.eq ρ).mpr (hle (phiCon_rel_one_of_mem_ultSet hu))).trans ρ.mk'.map_one
  exact hmk ▸ tendsto_canonicalQuotientHom_ultrafilter ρ u

/-- If `phiCon G ≤ ρ`, then `canonicalQuotientHom ρ` is continuous at `1 : G`. -/
theorem continuousAt_one_canonicalQuotientHom_of_phiCon_le {ρ : Con (Ultrafilter G)}
    (hle : phiCon G ≤ ρ) : ContinuousAt (canonicalQuotientHom ρ) (1 : G) := by
  rw [ContinuousAt, map_one]; by_contra hnot
  rw [Filter.Tendsto, Filter.le_def] at hnot; push Not at hnot
  obtain ⟨W, hW_nhds, hW_not⟩ := hnot; rw [Filter.mem_map] at hW_not
  let A : Set G := (canonicalQuotientHom ρ ⁻¹' W)ᶜ
  have hne : Filter.NeBot (𝓝 (1 : G) ⊓ 𝓟 A) := Filter.inf_principal_neBot_iff.mpr fun U hU =>
    by_contra fun hdisj => hW_not (Filter.mem_of_superset hU fun g hgU =>
      by_contra fun hgW => hdisj ⟨g, hgU, hgW⟩)
  let u : Ultrafilter G := Ultrafilter.of (𝓝 (1 : G) ⊓ 𝓟 A)
  have hu_le : (u : Filter G) ≤ 𝓝 (1 : G) ⊓ 𝓟 A := Ultrafilter.of_le _
  have hu_ult : u ∈ ultSet G := mem_ultSet_iff.mpr (hu_le.trans inf_le_left)
  have hAu : A ∈ u := hu_le (Filter.mem_inf_of_right (Filter.mem_principal_self A))
  have hWu : canonicalQuotientHom ρ ⁻¹' W ∈ u :=
    tendsto_canonicalQuotientHom_nhds_one_of_mem_ultSet hle hu_ult hW_nhds
  obtain ⟨g, hgW, hgnotW⟩ := Filter.nonempty_of_mem (Filter.inter_mem hWu hAu)
  exact hgnotW hgW
/-- Any closed group congruence `ρ` on `Ultrafilter G` for which `canonicalQuotientHom ρ` is
continuous satisfies `phiCon G ≤ ρ`. -/
theorem phiCon_le_of_continuous_canonicalQuotientHom {ρ : Con (Ultrafilter G)}
    (hclosed : IsClosedCongruence ρ) (hgrp : IsGroupCongruence ρ)
    (hcont : Continuous (canonicalQuotientHom ρ)) : phiCon G ≤ ρ := by
  let _ : T2Space ρ.Quotient := hclosed.t2Space_quotient
  have htheta : thetaCon G ≤ ρ := thetaCon_le_of_isGroupCongruence hclosed hgrp
  rw [phiCon_def, closedConGen_le_iff hclosed]; rintro u _ ⟨hu | hu, rfl⟩
  · exact htheta (thetaCon_rel_one_of_isIdempotentElem hu)
  · have h1 : Tendsto (canonicalQuotientHom ρ) (𝓝 (1 : G)) (𝓝 1) := by
      simpa only [map_one] using (hcont.continuousAt (x := 1)).tendsto
    exact (Con.eq ρ).mp ((tendsto_nhds_unique (tendsto_canonicalQuotientHom_ultrafilter ρ u)
      (h1.mono_left (mem_ultSet_iff.mp hu))).trans ρ.mk'.map_one.symm)
/-- On a right-topological group `G` and closed group congruence `ρ` on `Ultrafilter G`,
`canonicalQuotientHom ρ` is continuous if and only if `phiCon G ≤ ρ`. -/
theorem continuous_canonicalQuotientHom_iff_phiCon_le [IsRightTopologicalSemigroup G]
    {ρ : Con (Ultrafilter G)} (hclosed : IsClosedCongruence ρ) (hgrp : IsGroupCongruence ρ) :
    Continuous (canonicalQuotientHom ρ) ↔ phiCon G ≤ ρ := by
  refine ⟨phiCon_le_of_continuous_canonicalQuotientHom hclosed hgrp, fun hle => ?_⟩
  rw [continuous_iff_continuousAt]; intro a
  have h1 := continuousAt_one_canonicalQuotientHom_of_phiCon_le hle
  have heq : ⇑(canonicalQuotientHom ρ) =
      (· * canonicalQuotientHom ρ a) ∘ ⇑(canonicalQuotientHom ρ) ∘ (· * a⁻¹) := by
    ext x; simp only [Function.comp_def]; rw [← map_mul, inv_mul_cancel_right]
  rw [heq]
  refine (IsRightTopologicalSemigroup.continuous_mul_right
    (canonicalQuotientHom ρ a)).continuousAt.comp ?_
  exact ContinuousAt.comp (by simpa only [mul_inv_cancel] using h1)
    (IsRightTopologicalSemigroup.continuous_mul_right a⁻¹).continuousAt
end CanonicalQuotientHomContinuity

/-! ### Ellis's continuity theorem -/
/-- Every locally compact Hausdorff group with separately continuous multiplication is a
topological group. -/
theorem isTopologicalGroup_of_locallyCompact_separatelyContinuousMul (G : Type u) [Group G]
    [TopologicalSpace G] [T2Space G] [LocallyCompactSpace G] [SeparatelyContinuousMul G] :
    IsTopologicalGroup G :=
  IsTopologicalGroup.of_locallyCompact_t2_separatelyContinuousMul G

/-! ### Bohr compactifications of topological and discrete groups -/

section BohrQuotient
/-- For any closed congruence `ρ` on `Ultrafilter G` with `xiCon G ≤ ρ`, inversion in `ρ.Quotient`
is induced by `ultrafilterInv`. -/
theorem inv_mk'_of_xiCon_le {G : Type u} [Group G] {ρ : Con (Ultrafilter G)}
    (hclosed : IsClosedCongruence ρ) (hxi : xiCon G ≤ ρ) (u : Ultrafilter G) :
    @Inv.inv ρ.Quotient (chartQuotientGroup hclosed ((thetaCon_le_xiCon G).trans hxi)).toInv
      (ρ.mk' u) = ρ.mk' (ultrafilterInv u) := by
  let _ : Group ρ.Quotient := chartQuotientGroup hclosed ((thetaCon_le_xiCon G).trans hxi)
  apply inv_eq_of_mul_eq_one_right; rw [← map_mul]
  exact ((Con.eq ρ).mpr (hxi (xiCon_rel_one_of_isSchur (isSchur_mul_inv u)))).trans ρ.mk'.map_one
/-- For any closed congruence `ρ` on `Ultrafilter G` with `xiCon G ≤ ρ`, `ρ.Quotient` is a compact
Hausdorff topological group. -/
theorem isTopologicalGroup_quotient_of_xiCon_le {G : Type u} [Group G] {ρ : Con (Ultrafilter G)}
    (hclosed : IsClosedCongruence ρ) (hxi : xiCon G ≤ ρ) :
    @IsTopologicalGroup ρ.Quotient inferInstance
      (chartQuotientGroup hclosed ((thetaCon_le_xiCon G).trans hxi)) := by
  let _ : Group ρ.Quotient := chartQuotientGroup hclosed ((thetaCon_le_xiCon G).trans hxi)
  let _ : T2Space ρ.Quotient := hclosed.t2Space_quotient
  have hinv_cont : Continuous (Inv.inv : ρ.Quotient → ρ.Quotient) :=
    (continuous_conQuotient_comp_mk'_iff ρ (f := ρ.mk' ∘ ultrafilterInv)
      (funext fun u => (inv_mk'_of_xiCon_le hclosed hxi u).symm)).mpr
      ((continuous_con_mk' ρ).comp continuous_ultrafilterInv)
  have hsep : SeparatelyContinuousMul ρ.Quotient :=
    { continuous_const_mul := fun {p} => by
        have heq : (p * · : ρ.Quotient → ρ.Quotient) = Inv.inv ∘ (· * p⁻¹) ∘ Inv.inv := by
          ext q; simp only [Function.comp_def]; group
        rw [heq]
        exact hinv_cont.comp
          ((IsRightTopologicalSemigroup.continuous_mul_right p⁻¹).comp hinv_cont)
      continuous_mul_const := fun {p} => IsRightTopologicalSemigroup.continuous_mul_right p }
  exact isTopologicalGroup_of_locallyCompact_separatelyContinuousMul ρ.Quotient
@[scoped simp] theorem inv_mk'_xiCon {G : Type u} [Group G] (u : Ultrafilter G) :
    ((xiCon G).mk' u)⁻¹ = (xiCon G).mk' (ultrafilterInv u) :=
  inv_mk'_of_xiCon_le (isClosedCongruence_xiCon G) le_rfl u
@[scoped simp] theorem inv_mk'_psiCon {G : Type u} [Group G] [TopologicalSpace G]
    (u : Ultrafilter G) : ((psiCon G).mk' u)⁻¹ = (psiCon G).mk' (ultrafilterInv u) :=
  inv_mk'_of_xiCon_le (isClosedCongruence_psiCon G) (xiCon_le_psiCon G) u
scoped instance instIsTopologicalGroupXiQuotient {G : Type u} [Group G] :
    IsTopologicalGroup (xiCon G).Quotient :=
  isTopologicalGroup_quotient_of_xiCon_le (isClosedCongruence_xiCon G) le_rfl
scoped instance instIsTopologicalGroupPsiQuotient {G : Type u} [Group G] [TopologicalSpace G] :
    IsTopologicalGroup (psiCon G).Quotient :=
  isTopologicalGroup_quotient_of_xiCon_le (isClosedCongruence_psiCon G) (xiCon_le_psiCon G)
/-- Continuity of `canonicalQuotientHom (psiCon G)` on any right-topological group `G`. -/
theorem continuous_canonicalQuotientHom_psiCon {G : Type u} [Group G] [TopologicalSpace G]
    [IsRightTopologicalSemigroup G] : Continuous (canonicalQuotientHom (psiCon G)) :=
  (continuous_canonicalQuotientHom_iff_phiCon_le (isClosedCongruence_psiCon G)
    (isGroupCongruence_of_thetaCon_le (isClosedCongruence_psiCon G)
      ((thetaCon_le_phiCon G).trans (phiCon_le_psiCon G)))).mpr (phiCon_le_psiCon G)

/-- Universe-polymorphic lifting property of `(psiCon G).Quotient` into any compact Hausdorff
topological group `H`. -/
theorem exists_continuous_monoidHom_lift_psiCon {G : Type u} [Group G] [TopologicalSpace G]
    {H : Type w} [Group H] [TopologicalSpace H] [CompactSpace H] [T2Space H]
    [IsTopologicalGroup H] (f : G →* H) (hf : Continuous f) :
    ∃ g : (psiCon G).Quotient →* H,
      Continuous g ∧ g.comp (canonicalQuotientHom (psiCon G)) = f := by
  have hrange : Set.range f ⊆ (topologicalCentre H : Set H) := by
    rw [topologicalCentre_eq_top_of_separatelyContinuousMul]; exact Set.subset_univ _
  let φ : Ultrafilter G →* H := ultrafilterExtendMonoidHom f hrange
  have hφ_cont : Continuous φ := continuous_ultrafilterExtendMonoidHom f hrange
  have hle : psiCon G ≤ Con.ker φ := by
    rw [psiCon_def, closedConGen_le_iff (isClosedCongruence_ker hφ_cont)]
    rintro u _ ⟨hu | hu, rfl⟩
    · rw [Con.ker_apply, φ.map_one]
      exact mul_left_cancel
        ((isIdempotentElem_apply_of_isSchur hφ_cont hu).trans (mul_one _).symm)
    · rw [Con.ker_apply, φ.map_one]
      have h1 : Tendsto f (𝓝 (1 : G)) (𝓝 1) := by
        simpa only [map_one] using (hf.continuousAt (x := 1)).tendsto
      exact tendsto_nhds_unique (ultrafilter_extend_eq_iff.mp rfl)
        (h1.mono_left (mem_ultSet_iff.mp hu))
  refine ⟨(psiCon G).lift φ hle, (continuous_conQuotient_comp_mk'_iff (psiCon G)
    (DFunLike.coe_injective.eq_iff.mpr ((psiCon G).lift_comp_mk' hle)).symm).mpr hφ_cont,
    MonoidHom.ext fun x => ?_⟩
  rw [MonoidHom.comp_apply, canonicalQuotientHom_apply]
  exact ((psiCon G).lift_coe hle (pure x)).trans (ultrafilterExtendMonoidHom_pure f hrange x)

/-- For any right-topological group `G`, `((psiCon G).Quotient, canonicalQuotientHom (psiCon G))`
is the Bohr compactification of `G`. -/
theorem isBohrCompactification_psiQuotient_of_isRightTopologicalSemigroup (G : Type u) [Group G]
    [TopologicalSpace G] [IsRightTopologicalSemigroup G] :
    IsBohrCompactification G (psiCon G).Quotient (canonicalQuotientHom (psiCon G)) :=
  ⟨inferInstance, inferInstance, inferInstance, continuous_canonicalQuotientHom_psiCon,
    denseRange_canonicalQuotientHom (psiCon G), fun f hf =>
      exists_continuous_monoidHom_lift_psiCon f hf⟩

/-- For any topological group `G`, `((psiCon G).Quotient, canonicalQuotientHom (psiCon G))` is the
Bohr compactification of `G`. -/
theorem isBohrCompactification_psiQuotient (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    IsBohrCompactification G (psiCon G).Quotient (canonicalQuotientHom (psiCon G)) :=
  isBohrCompactification_psiQuotient_of_isRightTopologicalSemigroup G

/-- Transporting `IsBohrCompactification` along a compatible `ContinuousMulEquiv`. -/
theorem IsBohrCompactification.of_continuousMulEquiv {G : Type u} [Group G] [TopologicalSpace G]
    {B₁ : Type v} [Group B₁] [TopologicalSpace B₁] {b₁ : G →* B₁}
    {B₂ : Type w} [Group B₂] [TopologicalSpace B₂] [CompactSpace B₂] [T2Space B₂]
    [IsTopologicalGroup B₂] {b₂ : G →* B₂}
    (h₁ : IsBohrCompactification G B₁ b₁) (e : B₁ ≃ₜ* B₂) (he : e.toMonoidHom.comp b₁ = b₂) :
    IsBohrCompactification G B₂ b₂ where
  compactSpace := inferInstance
  t2Space := inferInstance
  isTopologicalGroup := inferInstance
  continuous_map := by rw [← he]; exact e.continuous.comp h₁.continuous_map
  denseRange_map := by
    rw [← he, MonoidHom.coe_comp]
    exact e.surjective.denseRange.comp h₁.denseRange_map e.continuous
  universal f hf := by
    obtain ⟨g₁, hg₁_cont, hg₁_comp⟩ := h₁.universal f hf
    refine ⟨g₁.comp e.symm.toMonoidHom, hg₁_cont.comp e.continuous_invFun,
      MonoidHom.ext fun x => ?_⟩
    have hbx : b₂ x = e (b₁ x) := (DFunLike.congr_fun he x).symm
    change g₁ (e.symm (b₂ x)) = f x; rw [hbx, e.symm_apply_apply]
    exact DFunLike.congr_fun hg₁_comp x

/-- Canonical topological group isomorphism `(psiCon G).Quotient ≃ₜ* (xiCon G).Quotient` when `G`
is discrete. -/
noncomputable def psiQuotientContinuousMulEquivXiQuotient (G : Type u) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] :
    (psiCon G).Quotient ≃ₜ* (xiCon G).Quotient := by
  have hle₁ : psiCon G ≤ Con.ker (xiCon G).mk' := fun _ _ h =>
    Con.ker_apply.mpr ((Con.eq (xiCon G)).mpr (psiCon_eq_xiCon_of_discreteTopology G ▸ h))
  have hle₂ : xiCon G ≤ Con.ker (psiCon G).mk' := fun _ _ h =>
    Con.ker_apply.mpr ((Con.eq (psiCon G)).mpr (psiCon_eq_xiCon_of_discreteTopology G ▸ h))
  let f₁₂ : (psiCon G).Quotient →* (xiCon G).Quotient := (psiCon G).lift (xiCon G).mk' hle₁
  let f₂₁ : (xiCon G).Quotient →* (psiCon G).Quotient := (xiCon G).lift (psiCon G).mk' hle₂
  exact
    { toEquiv := ⟨f₁₂, f₂₁, fun q => by obtain ⟨u, rfl⟩ := Quotient.exists_rep q; rfl,
        fun q => by obtain ⟨u, rfl⟩ := Quotient.exists_rep q; rfl⟩
      map_mul' := f₁₂.map_mul
      continuous_toFun := (continuous_conQuotient_comp_mk'_iff (psiCon G)
        (by ext u; simp [f₁₂])).mpr (continuous_con_mk' (xiCon G))
      continuous_invFun := (continuous_conQuotient_comp_mk'_iff (xiCon G)
        (by ext u; simp [f₂₁])).mpr (continuous_con_mk' (psiCon G)) }
theorem psiQuotientContinuousMulEquivXiQuotient_comp_canonicalQuotientHom (G : Type u)
    [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    (psiQuotientContinuousMulEquivXiQuotient G).toMonoidHom.comp
        (canonicalQuotientHom (psiCon G)) = canonicalQuotientHom (xiCon G) := by
  ext x; rw [MonoidHom.comp_apply, canonicalQuotientHom_apply, canonicalQuotientHom_apply]
  exact Con.lift_coe _ _

/-- For any discrete group `G`, the pair `((xiCon G).Quotient, canonicalQuotientHom (xiCon G))` is
the Bohr compactification of `G`. -/
theorem isBohrCompactification_xiQuotient (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    IsBohrCompactification G (xiCon G).Quotient (canonicalQuotientHom (xiCon G)) := by
  have _ : IsTopologicalGroup G :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  exact (isBohrCompactification_psiQuotient G).of_continuousMulEquiv
    (psiQuotientContinuousMulEquivXiQuotient G)
    (psiQuotientContinuousMulEquivXiQuotient_comp_canonicalQuotientHom G)

/-- Canonical topological isomorphism from `(psiCon G).Quotient` to any Bohr compactification of
`G`. -/
noncomputable def psiQuotientContinuousMulEquivOfIsBohrCompactification {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {B : Type v} [Group B] [TopologicalSpace B]
    {b : G →* B} (hB : IsBohrCompactification G B b) : (psiCon G).Quotient ≃ₜ* B :=
  (isBohrCompactification_psiQuotient G).continuousMulEquiv hB

/-- Canonical topological isomorphism from `(xiCon G).Quotient` to any Bohr compactification of a
discrete group `G`. -/
noncomputable def xiQuotientContinuousMulEquivOfIsBohrCompactification {G : Type u} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] {B : Type v} [Group B] [TopologicalSpace B]
    {b : G →* B} (hB : IsBohrCompactification G B b) : (xiCon G).Quotient ≃ₜ* B :=
  (isBohrCompactification_xiQuotient G).continuousMulEquiv hB

/-- On a commutative group `G`, any Hausdorff congruence quotient of `Ultrafilter G` with
separately continuous multiplication is commutative. -/
theorem mul_comm_quotient_of_commGroup {G : Type u} [CommGroup G] (ρ : Con (Ultrafilter G))
    [T2Space ρ.Quotient] [SeparatelyContinuousMul ρ.Quotient] (p q : ρ.Quotient) :
    p * q = q * p := by
  have hcenter : ∀ g : G, ∀ r : ρ.Quotient,
      canonicalQuotientHom ρ g * r = r * canonicalQuotientHom ρ g := fun g =>
    congrFun <| (denseRange_canonicalQuotientHom ρ).equalizer
      (continuous_const_mul (canonicalQuotientHom ρ g))
      (continuous_mul_const (canonicalQuotientHom ρ g))
      (funext fun x => by dsimp only [Function.comp_def]; rw [← map_mul, ← map_mul, mul_comm])
  exact congrFun ((denseRange_canonicalQuotientHom ρ).equalizer
    (continuous_mul_const q) (continuous_const_mul q) (funext fun g => hcenter g q)) p

/-- Scoped `CommGroup` structure on `(xiCon G).Quotient`. -/
noncomputable scoped instance instCommGroupXiQuotient {G : Type u} [CommGroup G] :
    CommGroup (xiCon G).Quotient :=
  { instGroupXiQuotient with mul_comm := mul_comm_quotient_of_commGroup (xiCon G) }
/-- Scoped `CommGroup` structure on `(psiCon G).Quotient`. -/
noncomputable scoped instance instCommGroupPsiQuotient {G : Type u} [CommGroup G]
    [TopologicalSpace G] : CommGroup (psiCon G).Quotient :=
  { instGroupPsiQuotient with mul_comm := mul_comm_quotient_of_commGroup (psiCon G) }
/-- Zlatoš's theorem: for any discrete commutative group `G`, the pair
`((xiCon G).Quotient, canonicalQuotientHom (xiCon G))` is the Bohr compactification of `G`. -/
theorem isBohrCompactification_xiQuotient_commGroup (G : Type u) [CommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] :
    IsBohrCompactification G (xiCon G).Quotient (canonicalQuotientHom (xiCon G)) :=
  isBohrCompactification_xiQuotient G
end BohrQuotient

/-! ### Bridge to `Bohr` and `AddRaikovCompletion` on discrete abelian groups -/

section AbelianBohrBridge
/-- Canonical homomorphism from `Multiplicative A` into `Multiplicative` of the Raïkov completion
of `Bohr A`. -/
noncomputable def bohrCompletionHom (A : Type u) [AddCommGroup A] :
    Multiplicative A →* Multiplicative (AddRaikovCompletion (Bohr A)) :=
  AddMonoidHom.toMultiplicative
    ((AddRaikovCompletion.coeHom (Bohr A)).toAddMonoidHom.comp Bohr.toBohr.toAddMonoidHom)
theorem bohrCompletionHom_def (A : Type u) [AddCommGroup A] :
    bohrCompletionHom A = AddMonoidHom.toMultiplicative
      ((AddRaikovCompletion.coeHom (Bohr A)).toAddMonoidHom.comp Bohr.toBohr.toAddMonoidHom) := by
  rfl
@[simp, grind =] theorem bohrCompletionHom_apply {A : Type u} [AddCommGroup A]
    (x : Multiplicative A) :
    bohrCompletionHom A x = Multiplicative.ofAdd (AddRaikovCompletion.coeHom (Bohr A)
      (Bohr.toBohr (Multiplicative.toAdd x))) := by rfl

/-- For any discrete additive commutative group `A`, the pair
`(Multiplicative (AddRaikovCompletion (Bohr A)), bohrCompletionHom A)` is a Bohr compactification
of `Multiplicative A`. -/
theorem isBohrCompactification_bohrCompletion (A : Type u) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] :
    IsBohrCompactification (Multiplicative A) (Multiplicative (AddRaikovCompletion (Bohr A)))
      (bohrCompletionHom A) where
  compactSpace := inferInstanceAs (CompactSpace (AddRaikovCompletion (Bohr A)))
  t2Space := inferInstanceAs (T2Space (AddRaikovCompletion (Bohr A)))
  isTopologicalGroup := inferInstance
  continuous_map := continuous_of_discreteTopology
  denseRange_map := by
    have hsurj : Function.Surjective (fun x : Multiplicative A =>
        Bohr.toBohr (Multiplicative.toAdd x)) :=
      Bohr.toBohr.surjective.comp Multiplicative.toAdd.surjective
    exact Homeomorph.ofAdd.surjective.denseRange.comp
      ((AddRaikovCompletion.denseRange_coeHom (Bohr A)).comp hsurj.denseRange
        (AddRaikovCompletion.coeHom (Bohr A)).continuous) continuous_ofAdd
  universal {H} _ _ _ _ _ f _ := by
    let K : Subgroup H := f.range.topologicalClosure
    have hcptK : CompactSpace K :=
      isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure f.range).isCompact
    have hcomm_K : ∀ x y : K, x * y = y * x := fun x y => by
      have hcl₁ : IsClosed {z : H | ∀ w ∈ f.range, z * w = w * z} := by
        have heq : {z : H | ∀ w ∈ f.range, z * w = w * z} =
            ⋂ w ∈ (f.range : Set H), {z : H | z * w = w * z} := by ext z; simp
        rw [heq]; exact isClosed_biInter fun w _ =>
          isClosed_eq (continuous_mul_const w) (continuous_const_mul w)
      have hxmem : (x : H) ∈ closure (f.range : Set H) := by
        rw [← Subgroup.topologicalClosure_coe]; exact x.2
      have hymem : (y : H) ∈ closure (f.range : Set H) := by
        rw [← Subgroup.topologicalClosure_coe]; exact y.2
      have hx : ∀ w ∈ f.range, (x : H) * w = w * (x : H) := hcl₁.closure_subset_iff.mpr
        (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; rw [← map_mul, mul_comm, map_mul]) hxmem
      exact Subtype.ext <| (isClosed_eq (continuous_const_mul (x : H))
        (continuous_mul_const (x : H))).closure_subset_iff.mpr hx hymem
    let _ : CommGroup K := { (inferInstance : Group K) with mul_comm := hcomm_K }
    let _ : CompactSpace (Additive K) := hcptK
    let _ : T2Space (Additive K) := inferInstanceAs (T2Space K)
    let _ := TopologicalAddGroup.IsPrecompact.of_compactSpace (Additive K)
    let _ := TopologicalAddGroup.IsRaikovComplete.of_compactSpace (Additive K)
    let fAdd : A →+ Additive K :=
      MonoidHom.toAdditive (f.codRestrict K fun x => subset_closure ⟨x, rfl⟩)
    let gComp := AddRaikovCompletion.extend (Bohr.liftOfIsPrecompact fAdd)
    refine ⟨K.subtype.comp (AddMonoidHom.toMultiplicative gComp.toAddMonoidHom),
      continuous_subtype_val.comp gComp.continuous, MonoidHom.ext fun x => ?_⟩
    change (gComp (AddRaikovCompletion.coeHom (Bohr A)
      (Bohr.toBohr (Multiplicative.toAdd x))) : K).1 = f x
    rw [AddRaikovCompletion.extend_coeHom, Bohr.liftOfIsPrecompact_apply, Bohr.ofBohr_toBohr]; rfl

/-- Canonical topological group isomorphism between `(xiCon (Multiplicative A)).Quotient` and
`Multiplicative (AddRaikovCompletion (Bohr A))` for a discrete additive commutative group `A`. -/
noncomputable def xiQuotientMultiplicativeContinuousMulEquivBohr (A : Type u) [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] :
    (xiCon (Multiplicative A)).Quotient ≃ₜ* Multiplicative (AddRaikovCompletion (Bohr A)) :=
  xiQuotientContinuousMulEquivOfIsBohrCompactification (isBohrCompactification_bohrCompletion A)

/-- Canonical topological additive group isomorphism between
`Additive ((xiCon (Multiplicative A)).Quotient)` and `AddRaikovCompletion (Bohr A)`. -/
noncomputable def additiveXiQuotientContinuousAddEquivBohr (A : Type u) [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] :
    Additive ((xiCon (Multiplicative A)).Quotient) ≃ₜ+ AddRaikovCompletion (Bohr A) := by
  let e := xiQuotientMultiplicativeContinuousMulEquivBohr A
  exact
    { toEquiv := ⟨fun x => Multiplicative.toAdd (e (Additive.toMul x)),
        fun y => Additive.ofMul (e.symm (Multiplicative.ofAdd y)), fun _ => by simp,
        fun _ => by simp⟩
      map_add' := fun x y => e.map_mul (Additive.toMul x) (Additive.toMul y)
      continuous_toFun := continuous_toAdd.comp (e.continuous.comp continuous_toMul)
      continuous_invFun := continuous_ofMul.comp (e.continuous_invFun.comp continuous_ofAdd) }

/-- Canonical topological group isomorphism between `(xiCon G).Quotient` and
`Multiplicative (AddRaikovCompletion (Bohr (Additive G)))` for a discrete `CommGroup G`. -/
noncomputable def xiQuotientContinuousMulEquivBohrAdditive (G : Type u) [CommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] :
    (xiCon G).Quotient ≃ₜ* Multiplicative (AddRaikovCompletion (Bohr (Additive G))) :=
  xiQuotientContinuousMulEquivOfIsBohrCompactification
    (isBohrCompactification_bohrCompletion (Additive G))
end AbelianBohrBridge

/-! ### Characterization of compact topological groups -/

section CompactTopologicalGroupCharacterization
/-- Any Hausdorff group `G` that is a continuous surjective homomorphic image of a compact
topological group `B` is itself a topological group. -/
theorem isTopologicalGroup_of_continuous_surjective_of_compact {B : Type v} {G : Type u} [Group B]
    [TopologicalSpace B] [CompactSpace B] [IsTopologicalGroup B] [Group G] [TopologicalSpace G]
    [T2Space G] {f : B →* G} (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    IsTopologicalGroup G := by
  have hf_closed : IsClosedMap f := fun F hF => (hF.isCompact.image hf_cont).isClosed
  have hquot : Topology.IsQuotientMap f := hf_closed.isQuotientMap hf_cont hf_surj
  have hprod_closed : IsClosedMap (Prod.map f f) := fun F hF =>
    (hF.isCompact.image (hf_cont.prodMap hf_cont)).isClosed
  have hquot_prod : Topology.IsQuotientMap (Prod.map f f) :=
    hprod_closed.isQuotientMap (hf_cont.prodMap hf_cont) (hf_surj.prodMap hf_surj)
  refine { continuous_mul := hquot_prod.continuous_iff.mpr ?_,
           continuous_inv := hquot.continuous_iff.mpr ?_ }
  · have heq : (fun p : G × G => p.1 * p.2) ∘ Prod.map f f = f ∘ fun p : B × B => p.1 * p.2 := by
      ext ⟨x, y⟩; exact (f.map_mul x y).symm
    rw [heq]; exact hf_cont.comp continuous_mul
  · have heq : (Inv.inv : G → G) ∘ f = f ∘ Inv.inv := by ext x; exact (f.map_inv x).symm
    rw [heq]; exact hf_cont.comp continuous_inv

/-- A Hausdorff group `G` is a compact topological group if and only if there exist a group `H`
and a continuous surjective homomorphism `g : Ultrafilter H →* G` vanishing on all Schur
ultrafilters on `H`. -/
theorem compact_isTopologicalGroup_iff_exists_surjective_schur_eq_one {G : Type u} [Group G]
    [TopologicalSpace G] [T2Space G] :
    (CompactSpace G ∧ IsTopologicalGroup G) ↔
      ∃ (H : Type u) (_ : Group H) (g : Ultrafilter H →* G),
        Continuous g ∧ Function.Surjective g ∧ ∀ u : Ultrafilter H, IsSchur u → g u = 1 := by
  refine ⟨fun ⟨hcpt, htop⟩ => ?_, fun ⟨H, instH, g, hg_cont, hg_surj, hg_schur⟩ => ?_⟩
  · have hrange : Set.range (MonoidHom.id G) ⊆ (topologicalCentre G : Set G) := by
      rw [topologicalCentre_eq_top_of_separatelyContinuousMul]; exact Set.subset_univ _
    let g : Ultrafilter G →* G := ultrafilterExtendMonoidHom (MonoidHom.id G) hrange
    have hg_cont : Continuous g := continuous_ultrafilterExtendMonoidHom (MonoidHom.id G) hrange
    refine ⟨G, inferInstance, g, hg_cont, fun x => ⟨pure x, by simp [g]⟩, fun u hu => ?_⟩
    exact mul_left_cancel ((isIdempotentElem_apply_of_isSchur hg_cont hu).trans (mul_one _).symm)
  · let _ : Group H := instH
    have hle : xiCon H ≤ Con.ker g := by
      rw [xiCon_def, closedConGen_le_iff (isClosedCongruence_ker hg_cont)]
      rintro u _ ⟨hu, rfl⟩; rw [Con.ker_apply, g.map_one]; exact hg_schur u hu
    let f : (xiCon H).Quotient →* G := (xiCon H).lift g hle
    have hfg : ⇑g = ⇑f ∘ (xiCon H).mk' := by ext u; rfl
    exact ⟨⟨hg_surj.range_eq ▸ isCompact_range hg_cont⟩,
      isTopologicalGroup_of_continuous_surjective_of_compact
        ((continuous_conQuotient_comp_mk'_iff (xiCon H) hfg).mpr hg_cont)
        (Function.Surjective.of_comp (g := (xiCon H).mk') (hfg ▸ hg_surj))⟩
end CompactTopologicalGroupCharacterization

end Papers.arxiv_2409_07280
