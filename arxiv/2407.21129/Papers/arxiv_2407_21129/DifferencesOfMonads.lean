module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Paré, "Taut functors and the
   difference operator", arXiv:2407.21129, https://arxiv.org/abs/2407.21129, DOI:
   https://doi.org/10.70930/tac/6c9naj3e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monad.Algebra
public import Papers.arxiv_2407_21129.TangentFunctor
public import Papers.arxiv_2407_21129.TautMonads

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Differences of Taut Monads and Tangent Eilenberg-Moore Algebras

Formalization of Section 4.5 (`Section4.tex`, lines 778-1025) of
Robert Paré, *Taut functors and the difference operator* (`arXiv:2407.21129v1`):
1. **Filter monad (`Section4.tex`, lines 801-843)**: `filterShiftZero`, `filterShiftOne`,
   `filterUpperBar`, `filterDoubleBar`, and `deltaFilterFunctorIso` (`Δ[𝔽] ≅ 𝔽`).
2. **Proper filter and ultrafilter submonads (`Section4.tex`, lines 846-883)**:
   `properFilterFunctor`, `properFilterMonad`, `deltaProperFilterFunctorIso` (`Δ[𝔽'] ≅ 𝔽`),
   `ultrafilterShiftEquivSum` (`β(X + 1) ≃ βX ⊕ 1`), and `deltaUltrafilterFunctorIso` (`Δ[β] ≅ 1`).
3. **Covariant powerset monad (`Section4.tex`, lines 885-915)**: principal-filter taut monad
   embedding `covariantPowersetToFilterHom` / `covariantPowersetToFilter` and
   `deltaCovariantPowersetIso` (`Δ[ℙ] ≅ ℙ`).
4. **Why `Δ[T]` rarely forms a taut monad (`Section4.tex`, lines 917-942)**: `terminalMonad` and
   `not_isTautMonad_terminalMonad`, `writerMonad M` with `deltaWriterFunctorIso` and
   `no_monad_iso_const_of_nontrivial` / `no_monad_iso_delta_writerFunctor`, and the unit pullback
   square `isPullback_tautMonad_unit_shift`.
5. **Tangent taut monad `D(T)` and Eilenberg-Moore algebras (`Section4.tex`, lines 944-1025)**:
   `tangentMonadUnit` (`h : 1 ⟶ Δ[T]`), `tangentMonadMulTrans` / `tangentMonadMulApp`,
   `tangentMonad`, `isTautMonad_tangentMonad`, and `tangentMonadAlgebraEquiv :
   Monad.Algebra (tangentMonad T hT) ≌ TangentAlgebra T hT` (where the top arrow of the square in
   `Section4.tex`, line 1013, acts by `Δ[T](α) × β` onto its printed codomain `Δ[T](A) × B`).
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits

section FilterDifference

universe u

/-- Subset collection `ℱ₀ = { X₀ ⊆ X | Sum.inl '' X₀ ∈ 𝒢 }` (`Section4.tex`, line 815). -/
def filterShiftZero {X : Type u} (𝒢 : Filter (X ⊕ PUnit.{u + 1})) : Set (Set X) :=
  { X₀ : Set X | (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' X₀ ∈ 𝒢 }

/-- Filter `ℱ₁ = { X₁ ⊆ X | Sum.inl '' X₁ ∪ {*} ∈ 𝒢 }` on `X` (`Section4.tex`, lines 816-819). -/
def filterShiftOne {X : Type u} (𝒢 : Filter (X ⊕ PUnit.{u + 1})) : Filter X where
  sets := { X₁ : Set X | (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' X₁ ∪ {.inr PUnit.unit} ∈ 𝒢 }
  univ_sets := by
    change (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' Set.univ ∪ {.inr PUnit.unit} ∈ 𝒢
    have hU : (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' Set.univ ∪ {.inr PUnit.unit} = Set.univ := by
      ext (x | ⟨⟩) <;> simp
    rw [hU]; exact Filter.univ_mem
  sets_of_superset hA hsub :=
    Filter.mem_of_superset hA (Set.union_subset_union_left _ (Set.image_mono hsub))
  inter_sets {A B} hA hB := by
    change (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' (A ∩ B) ∪ {.inr PUnit.unit} ∈ 𝒢
    rw [Set.image_inter Sum.inl_injective, Set.inter_union_distrib_right]
    exact Filter.inter_mem hA hB

/-- Membership in `filterShiftOne 𝒢`. -/
@[simp] lemma mem_filterShiftOne_iff {X : Type u} (𝒢 : Filter (X ⊕ PUnit.{u + 1})) (X₁ : Set X) :
    X₁ ∈ filterShiftOne 𝒢 ↔ (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' X₁ ∪ {.inr PUnit.unit} ∈ 𝒢 :=
  Iff.rfl

/-- `ℱ₀ ⊆ ℱ₁`, and when `ℱ₀` is nonempty we have `Set.range Sum.inl ∈ 𝒢` and `ℱ₀ = ℱ₁`
(`Section4.tex`, lines 820-824). -/
theorem filterShiftZero_subset_and_eq_of_nonempty {X : Type u} (𝒢 : Filter (X ⊕ PUnit.{u + 1})) :
    filterShiftZero 𝒢 ⊆ (filterShiftOne 𝒢).sets ∧
      ((filterShiftZero 𝒢).Nonempty →
        Set.range (Sum.inl : X → X ⊕ PUnit.{u + 1}) ∈ 𝒢 ∧
          filterShiftZero 𝒢 = (filterShiftOne 𝒢).sets) := by
  have hSub : filterShiftZero 𝒢 ⊆ (filterShiftOne 𝒢).sets := fun X₀ hX₀ ↦
    show (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' X₀ ∪ {.inr PUnit.unit} ∈ 𝒢 from
      Filter.mem_of_superset (hX₀ : (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' X₀ ∈ 𝒢)
        Set.subset_union_left
  refine ⟨hSub, fun ⟨X₀, hX₀⟩ ↦ ?_⟩
  have hRange : Set.range (Sum.inl : X → X ⊕ PUnit.{u + 1}) ∈ 𝒢 :=
    Filter.mem_of_superset (hX₀ : (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' X₀ ∈ 𝒢)
      (Set.image_subset_range _ _)
  refine ⟨hRange, Set.Subset.antisymm hSub fun X₁ hX₁ ↦ ?_⟩
  have hInter : Set.range (Sum.inl : X → X ⊕ PUnit.{u + 1}) ∩
      ((Sum.inl : X → X ⊕ PUnit.{u + 1}) '' X₁ ∪ {.inr PUnit.unit}) =
      (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' X₁ := by ext (x | ⟨⟩) <;> simp
  change (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' X₁ ∈ 𝒢
  rw [← hInter]; exact Filter.inter_mem hRange hX₁

/-- The upper-bar filter `ℱ̄ = { X₀ ∪ {*} | X₀ ∈ ℱ }` on `X ⊕ PUnit` (`Section4.tex`, line 829). -/
def filterUpperBar {X : Type u} (ℱ : Filter X) : Filter (X ⊕ PUnit.{u + 1}) :=
  Filter.map Sum.inl ℱ ⊔ pure (.inr PUnit.unit)

/-- Membership in `filterUpperBar ℱ`. -/
@[simp] lemma mem_filterUpperBar_iff {X : Type u} (ℱ : Filter X) (S : Set (X ⊕ PUnit.{u + 1})) :
    S ∈ filterUpperBar ℱ ↔
      (Sum.inl : X → X ⊕ PUnit.{u + 1}) ⁻¹' S ∈ ℱ ∧ (.inr PUnit.unit : X ⊕ PUnit.{u + 1}) ∈ S :=
  Iff.rfl

/-- Explicit set-builder characterization `S ∈ filterUpperBar ℱ ↔ ∃ X₀ ∈ ℱ, S = X₀ ∪ {*}`
(`Section4.tex`, line 829). -/
theorem mem_filterUpperBar_iff_exists {X : Type u} (ℱ : Filter X) (S : Set (X ⊕ PUnit.{u + 1})) :
    S ∈ filterUpperBar ℱ ↔
      ∃ X₀ ∈ ℱ, S = (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' X₀ ∪ {.inr PUnit.unit} := by
  rw [mem_filterUpperBar_iff]
  refine ⟨fun ⟨hpre, hinr⟩ ↦ ⟨Sum.inl ⁻¹' S, hpre, ?_⟩, fun ⟨X₀, hX₀, hS⟩ ↦ ?_⟩
  · ext (x | ⟨⟩)
    · exact ⟨fun hx ↦ Or.inl ⟨x, hx, rfl⟩,
        fun h ↦ h.elim (fun ⟨_, hy, hEq⟩ ↦ Sum.inl.inj hEq ▸ hy)
          (fun hEq ↦ False.elim (Sum.inl_ne_inr hEq))⟩
    · exact ⟨fun _ ↦ Or.inr (Set.mem_singleton _), fun _ ↦ hinr⟩
  · subst hS; refine ⟨?_, Or.inr (Set.mem_singleton _)⟩
    have hpre : (Sum.inl : X → X ⊕ PUnit.{u + 1}) ⁻¹'
        ((Sum.inl : X → X ⊕ PUnit.{u + 1}) '' X₀ ∪ {.inr PUnit.unit}) = X₀ := by ext x; simp
    rwa [hpre]

/-- The double-bar filter `ℱ̿ = Filter.map Sum.inl ℱ` (`Section4.tex`, lines 833-839). -/
def filterDoubleBar {X : Type u} (ℱ : Filter X) : Filter (X ⊕ PUnit.{u + 1}) :=
  Filter.map Sum.inl ℱ

/-- Characterization of `Set.range (filterFunctor.map (shiftInclusion.app X))`. -/
theorem mem_range_filterFunctor_shiftInclusion_iff {X : Type u} (𝒢 : Filter (X ⊕ PUnit.{u + 1})) :
    (𝒢 : (shiftFunctor ⋙ filterFunctor).obj X) ∈
        Set.range (filterFunctor.map (shiftInclusion.app X)) ↔
      Set.range (Sum.inl : X → X ⊕ PUnit.{u + 1}) ∈ 𝒢 := by
  refine ⟨fun ⟨ℱ, hℱ⟩ ↦ ?_, fun hRange ↦
    ⟨Filter.comap Sum.inl 𝒢, Filter.map_comap_of_mem hRange⟩⟩
  change Filter.map (Sum.inl : X → X ⊕ PUnit.{u + 1}) ℱ = 𝒢 at hℱ
  exact hℱ ▸ Filter.range_mem_map

/-- Left inverse `filterShiftOne (filterUpperBar ℱ) = ℱ`. -/
@[simp] theorem filterShiftOne_filterUpperBar {X : Type u} (ℱ : Filter X) :
    filterShiftOne (filterUpperBar ℱ) = ℱ := by
  ext X₁; rw [mem_filterShiftOne_iff, mem_filterUpperBar_iff]
  have hpre : (Sum.inl : X → X ⊕ PUnit.{u + 1}) ⁻¹'
      ((Sum.inl : X → X ⊕ PUnit.{u + 1}) '' X₁ ∪ {.inr PUnit.unit}) = X₁ := by ext x; simp
  rw [hpre]; exact ⟨And.left, fun h ↦ ⟨h, Or.inr (Set.mem_singleton _)⟩⟩

/-- Every `filterUpperBar ℱ` lies in `(deltaSubfunctor filterFunctor).obj X`. -/
theorem filterUpperBar_mem_delta {X : Type u} (ℱ : Filter X) :
    (filterUpperBar ℱ : (shiftFunctor ⋙ filterFunctor).obj X) ∈
      (deltaSubfunctor filterFunctor).obj X := fun hmem ↦ by
  obtain ⟨_, _, hx⟩ := (mem_filterUpperBar_iff ℱ _).1
    ((mem_range_filterFunctor_shiftInclusion_iff (filterUpperBar ℱ)).1 hmem)
  exact Sum.inl_ne_inr hx

/-- If `𝒢` lies in `(deltaSubfunctor filterFunctor).obj X`, then `𝒢 = filterUpperBar (ℱ₁)`. -/
theorem eq_filterUpperBar_of_mem_delta {X : Type u} {𝒢 : Filter (X ⊕ PUnit.{u + 1})}
    (h𝒢 : (𝒢 : (shiftFunctor ⋙ filterFunctor).obj X) ∈ (deltaSubfunctor filterFunctor).obj X) :
    𝒢 = filterUpperBar (filterShiftOne 𝒢) := by
  have hNotRange : Set.range (Sum.inl : X → X ⊕ PUnit.{u + 1}) ∉ 𝒢 :=
    fun hr ↦ h𝒢 ((mem_range_filterFunctor_shiftInclusion_iff 𝒢).2 hr)
  have hinr_all : ∀ S ∈ 𝒢, (.inr PUnit.unit : X ⊕ PUnit.{u + 1}) ∈ S := fun S hS ↦ by
    by_contra hnot
    refine hNotRange (Filter.mem_of_superset hS fun | .inl x, _ => ⟨x, rfl⟩
                                                    | .inr ⟨⟩, hz => False.elim (hnot hz))
  ext S; rw [mem_filterUpperBar_iff, mem_filterShiftOne_iff]
  refine ⟨fun hS ↦ ⟨Filter.mem_of_superset hS fun | .inl x, hz => Or.inl ⟨x, hz, rfl⟩
                                                  | .inr ⟨⟩, _ => Or.inr (Set.mem_singleton _),
      hinr_all S hS⟩, fun ⟨hpre, hinr⟩ ↦ ?_⟩
  have hEq : (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' (Sum.inl ⁻¹' S) ∪ {.inr PUnit.unit} = S := by
    ext (x | ⟨⟩)
    · exact ⟨fun h ↦ h.elim (fun ⟨_, hy, hEq⟩ ↦ Sum.inl.inj hEq ▸ hy)
        (fun hEq ↦ False.elim (Sum.inl_ne_inr hEq)), fun hx ↦ Or.inl ⟨x, hx, rfl⟩⟩
    · exact ⟨fun _ ↦ hinr, fun _ ↦ Or.inr (Set.mem_singleton _)⟩
  rwa [hEq] at hpre

/-- Component equivalence `(delta filterFunctor).obj X ≃ Filter X`. -/
def deltaFilterEquiv (X : Type u) : (delta filterFunctor.{u}).obj X ≃ Filter X where
  toFun u := filterShiftOne ((eqToIso (filterFunctor_obj (X ⊕ PUnit.{u + 1}))).hom u.1)
  invFun ℱ :=
    ⟨(eqToIso (filterFunctor_obj (X ⊕ PUnit.{u + 1}))).inv (filterUpperBar ℱ),
      filterUpperBar_mem_delta ℱ⟩
  left_inv u := delta_ext (eq_filterUpperBar_of_mem_delta u.2).symm
  right_inv := filterShiftOne_filterUpperBar

/-- Proposition (`Section4.tex`, lines 801-843): `Δ[𝔽] ≅ 𝔽`. -/
def deltaFilterFunctorIso : delta filterFunctor.{u} ≅ filterFunctor.{u} :=
  NatIso.ofComponents
    (fun X ↦ (deltaFilterEquiv X).toIso ≪≫ (eqToIso (filterFunctor_obj X)).symm)
    fun {X Y} f ↦ by
      apply ConcreteCategory.hom_ext; intro u; apply Filter.ext; intro T
      let 𝒢 : Filter (X ⊕ PUnit.{u + 1}) :=
        (eqToIso (filterFunctor_obj (X ⊕ PUnit.{u + 1}))).hom u.1
      change (Sum.inl : Y → Y ⊕ PUnit.{u + 1}) '' T ∪ {.inr PUnit.unit} ∈
          Filter.map (Sum.map f id) 𝒢 ↔
        (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' (f ⁻¹' T) ∪ {.inr PUnit.unit} ∈ 𝒢
      rw [Filter.mem_map]
      have hPre : Sum.map f id ⁻¹'
          ((Sum.inl : Y → Y ⊕ PUnit.{u + 1}) '' T ∪ {.inr PUnit.unit}) =
          (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' (f ⁻¹' T) ∪ {.inr PUnit.unit} := by
        ext (x | ⟨⟩) <;> simp
      rw [hPre]

end FilterDifference

section ProperFilterAndUltrafilterDifferences

universe u

/-- Proper filter endofunctor `𝔽'(X) = { ℱ : Filter X // ℱ.NeBot }` (`Section4.tex`,
lines 846-851). -/
def properFilterFunctor : Type u ⥤ Type u where
  obj X := { ℱ : Filter X // ℱ.NeBot }
  map f := ↾fun ℱ ↦ ⟨Filter.map f ℱ.1, by have := ℱ.2; exact Filter.map_neBot⟩
  map_id _ := by apply ConcreteCategory.hom_ext; intro ⟨_, _⟩; rfl
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro ⟨_, _⟩; rfl

/-- `Filter.join` preserves `NeBot` on proper filters. -/
lemma properFilter_join_neBot {X : Type u}
    (Φ : { 𝒢 : Filter { ℱ : Filter X // ℱ.NeBot } // 𝒢.NeBot }) :
    (Filter.join (Filter.map Subtype.val Φ.1)).NeBot := by
  rw [Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot, Filter.mem_join, Filter.mem_map]
  intro hEmpty
  have hSub : Subtype.val ⁻¹' { t : Filter X | (∅ : Set X) ∈ t } =
      (∅ : Set { ℱ : Filter X // ℱ.NeBot }) :=
    Set.eq_empty_of_forall_notMem fun u hu ↦ @Filter.empty_notMem X u.1 u.2 hu
  rw [hSub] at hEmpty; exact @Filter.empty_notMem _ Φ.1 Φ.2 hEmpty

/-- The proper filter submonad `𝔽'` of `filterMonad` (`Section4.tex`, lines 846-847). -/
def properFilterMonad : CategoryTheory.Monad (Type u) where
  toFunctor := properFilterFunctor
  η := { app := fun X ↦ ↾fun x ↦ (⟨pure x, Filter.pure_neBot⟩ : { ℱ : Filter X // ℱ.NeBot }),
         naturality := fun _ _ _ ↦ rfl }
  μ := { app := fun X ↦ ↾fun Φ ↦
           (⟨Filter.join (Filter.map Subtype.val Φ.1), properFilter_join_neBot Φ⟩ :
             { ℱ : Filter X // ℱ.NeBot }),
         naturality := fun _ _ _ ↦ by
           apply ConcreteCategory.hom_ext; intro _; exact Subtype.ext (Filter.ext fun _ ↦ Iff.rfl) }
  assoc _ := by
    apply ConcreteCategory.hom_ext; intro _; exact Subtype.ext (Filter.ext fun _ ↦ Iff.rfl)
  left_unit _ := by
    apply ConcreteCategory.hom_ext; intro ⟨_, _⟩; exact Subtype.ext (Filter.ext fun _ ↦ Iff.rfl)
  right_unit _ := by
    apply ConcreteCategory.hom_ext; intro ⟨_, _⟩; exact Subtype.ext (Filter.ext fun _ ↦ Iff.rfl)

/-- Canonical monad inclusion `properFilterMonad ⟶ filterMonad`. -/
def properFilterToFilterHom : properFilterMonad.{u} ⟶ filterMonad.{u} where
  app _ := ↾Subtype.val; naturality _ _ _ := rfl; app_η _ := rfl
  app_μ _ := by ext Φ; exact Filter.ext fun _ ↦ Iff.rfl

/-- The inclusion `properFilterMonad ⟶ filterMonad` is a taut natural transformation. -/
theorem isTautNatTrans_properFilterToFilter :
    IsTautNatTrans properFilterToFilterHom.{u}.toNatTrans := by
  rw [isTautNatTrans_types_iff]; intro Y s
  refine ⟨fun (u₁ u₂ : { ℱ : Filter ↥s // ℱ.NeBot }) h _ ↦ Subtype.ext h,
    fun (𝒢 : Filter ↥s) (ℱ : { ℱ : Filter Y // ℱ.NeBot }) hEq ↦ ?_⟩
  change Filter.map (Subtype.val : s → Y) 𝒢 = ℱ.1 at hEq
  exact ⟨⟨𝒢, ⟨fun hbot ↦ ℱ.2.ne (hEq.symm.trans (by rw [hbot, Filter.map_bot]))⟩⟩,
    rfl, Subtype.ext hEq⟩

/-- `properFilterMonad` is a taut monad. -/
theorem isTautMonad_properFilterMonad : IsTautMonad properFilterMonad.{u} :=
  IsTautMonad.of_monadHom properFilterToFilterHom isTautNatTrans_properFilterToFilter
    isTautMonad_filterMonad

/-- `properFilterFunctor` is taut. -/
theorem isTaut_properFilterFunctor : IsTaut properFilterFunctor.{u} :=
  isTautMonad_properFilterMonad.isTaut

/-- Typeclass instance witnessing that `properFilterFunctor` is taut. -/
instance instIsTautProperFilterFunctor : IsTaut properFilterFunctor.{u} :=
  isTaut_properFilterFunctor

/-- For every filter `ℱ`, `filterUpperBar ℱ` is proper (`Section4.tex`, lines 848-850). -/
theorem filterUpperBar_neBot {X : Type u} (ℱ : Filter X) : (filterUpperBar ℱ).NeBot :=
  Filter.NeBot.mono Filter.pure_neBot le_sup_right

private lemma mem_range_properFilterFunctor_shiftInclusion_iff {X : Type u}
    (𝒢 : { ℱ : Filter (X ⊕ PUnit.{u + 1}) // ℱ.NeBot }) :
    (𝒢 : (shiftFunctor ⋙ properFilterFunctor).obj X) ∈
        Set.range (properFilterFunctor.map (shiftInclusion.app X)) ↔
      Set.range (Sum.inl : X → X ⊕ PUnit.{u + 1}) ∈ 𝒢.1 := by
  refine ⟨fun ⟨(ℱ : { ℱ : Filter X // ℱ.NeBot }), hℱ⟩ ↦ ?_, fun hRange ↦ ?_⟩
  · have hEq : Filter.map (Sum.inl : X → X ⊕ PUnit.{u + 1}) ℱ.1 = 𝒢.1 := congrArg Subtype.val hℱ
    exact hEq ▸ Filter.range_mem_map
  · let ℱ₀ : Filter X := Filter.comap Sum.inl 𝒢.1
    have hmap : Filter.map (Sum.inl : X → X ⊕ PUnit.{u + 1}) ℱ₀ = 𝒢.1 :=
      Filter.map_comap_of_mem hRange
    exact ⟨⟨ℱ₀, ⟨fun hbot ↦ 𝒢.2.ne (hmap.symm.trans (by rw [hbot, Filter.map_bot]))⟩⟩,
      Subtype.ext hmap⟩

/-- Proposition (`Section4.tex`, lines 854-859): `Δ[𝔽'] ≅ 𝔽`. -/
@[no_expose] def deltaProperFilterFunctorIso :
    delta properFilterFunctor.{u} ≅ filterFunctor.{u} :=
  NatIso.ofComponents
    (fun X ↦
      ({ toFun := fun u ↦ filterShiftOne ((u.1 : { ℱ : Filter (X ⊕ PUnit.{u + 1}) // ℱ.NeBot }).1)
         invFun := fun ℱ ↦
           ⟨(⟨filterUpperBar ℱ, filterUpperBar_neBot ℱ⟩ :
               { 𝒢 : Filter (X ⊕ PUnit.{u + 1}) // 𝒢.NeBot }), fun hmem ↦
             filterUpperBar_mem_delta ℱ ((mem_range_filterFunctor_shiftInclusion_iff _).2
               ((mem_range_properFilterFunctor_shiftInclusion_iff _).1 hmem))⟩
         left_inv := fun u ↦ by
           let g : { ℱ : Filter (X ⊕ PUnit.{u + 1}) // ℱ.NeBot } := u.1
           have hmem : (g.1 : (shiftFunctor ⋙ filterFunctor).obj X) ∈
               (deltaSubfunctor filterFunctor).obj X := fun hr ↦
             u.2 ((mem_range_properFilterFunctor_shiftInclusion_iff g).2
               ((mem_range_filterFunctor_shiftInclusion_iff g.1).1 hr))
           exact delta_ext (Subtype.ext (eq_filterUpperBar_of_mem_delta hmem).symm)
         right_inv := filterShiftOne_filterUpperBar } :
        (delta properFilterFunctor).obj X ≃ Filter X).toIso)
    fun {X Y} f ↦ by
      apply ConcreteCategory.hom_ext; intro u; apply Filter.ext; intro T
      let g : { ℱ : Filter (X ⊕ PUnit.{u + 1}) // ℱ.NeBot } := u.1
      change (Sum.inl : Y → Y ⊕ PUnit.{u + 1}) '' T ∪ {.inr PUnit.unit} ∈
          Filter.map (Sum.map f id) g.1 ↔
        (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' (f ⁻¹' T) ∪ {.inr PUnit.unit} ∈ g.1
      rw [Filter.mem_map]
      have hPre : Sum.map f id ⁻¹'
          ((Sum.inl : Y → Y ⊕ PUnit.{u + 1}) '' T ∪ {.inr PUnit.unit}) =
          (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' (f ⁻¹' T) ∪ {.inr PUnit.unit} := by
        ext (x | ⟨⟩) <;> simp
      rw [hPre]

private lemma mem_range_ultrafilterFunctor_shiftInclusion_iff {X : Type u}
    (𝒰 : Ultrafilter (X ⊕ PUnit.{u + 1})) :
    (𝒰 : (shiftFunctor ⋙ ultrafilterFunctor).obj X) ∈
        Set.range (ultrafilterFunctor.map (shiftInclusion.app X)) ↔
      Set.range (Sum.inl : X → X ⊕ PUnit.{u + 1}) ∈ (𝒰 : Filter (X ⊕ PUnit.{u + 1})) := by
  refine ⟨fun ⟨(𝒱 : Ultrafilter X), h𝒱⟩ ↦ ?_, fun hRange ↦ ?_⟩
  · have hEq : Filter.map (Sum.inl : X → X ⊕ PUnit.{u + 1}) (𝒱 : Filter X) =
        (𝒰 : Filter (X ⊕ PUnit.{u + 1})) :=
      congrArg (fun u : Ultrafilter (X ⊕ PUnit.{u + 1}) ↦ (u : Filter (X ⊕ PUnit.{u + 1}))) h𝒱
    exact hEq ▸ Filter.range_mem_map
  · exact ⟨𝒰.comap Sum.inl_injective hRange,
      Ultrafilter.coe_injective (Filter.map_comap_of_mem hRange)⟩

private lemma eq_pure_inr_of_notMem_range_ultrafilter {X : Type u}
    {𝒰 : Ultrafilter (X ⊕ PUnit.{u + 1})}
    (h𝒰 : (𝒰 : (shiftFunctor ⋙ ultrafilterFunctor).obj X) ∉
      Set.range (ultrafilterFunctor.map (shiftInclusion.app X))) :
    𝒰 = (pure (.inr PUnit.unit) : Ultrafilter (X ⊕ PUnit.{u + 1})) := by
  have hCompl :
      (Set.range (Sum.inl : X → X ⊕ PUnit.{u + 1}))ᶜ ∈ (𝒰 : Filter (X ⊕ PUnit.{u + 1})) :=
    (𝒰.mem_or_compl_mem _).resolve_left
      (fun hr ↦ h𝒰 ((mem_range_ultrafilterFunctor_shiftInclusion_iff 𝒰).2 hr))
  have hSing : ({.inr PUnit.unit} : Set (X ⊕ PUnit.{u + 1})) ∈
      (𝒰 : Filter (X ⊕ PUnit.{u + 1})) :=
    Filter.mem_of_superset hCompl fun | .inl x, hz => False.elim (hz ⟨x, rfl⟩)
                                      | .inr ⟨⟩, _ => Set.mem_singleton _
  apply Ultrafilter.coe_injective; ext S
  change S ∈ (𝒰 : Filter (X ⊕ PUnit.{u + 1})) ↔ (.inr PUnit.unit : X ⊕ PUnit.{u + 1}) ∈ S
  refine ⟨fun hS ↦ ?_, fun hinr ↦
    Filter.mem_of_superset hSing (Set.singleton_subset_iff.2 hinr)⟩
  by_contra hnot
  have hEmpty : S ∩ {.inr PUnit.unit} = (∅ : Set (X ⊕ PUnit.{u + 1})) :=
    Set.eq_empty_of_forall_notMem fun _ ⟨hzS, hzEq⟩ ↦ hnot (hzEq ▸ hzS)
  have hMemEmpty : (∅ : Set (X ⊕ PUnit.{u + 1})) ∈ (𝒰 : Filter (X ⊕ PUnit.{u + 1})) :=
    hEmpty ▸ Filter.inter_mem hS hSing
  exact @Filter.empty_notMem _ (𝒰 : Filter (X ⊕ PUnit.{u + 1})) 𝒰.neBot hMemEmpty

private lemma pure_inr_notMem_range_ultrafilter (X : Type u) :
    ((pure (.inr PUnit.unit) : Ultrafilter (X ⊕ PUnit.{u + 1})) :
        (shiftFunctor ⋙ ultrafilterFunctor).obj X) ∉
      Set.range (ultrafilterFunctor.map (shiftInclusion.app X)) := by
  rw [mem_range_ultrafilterFunctor_shiftInclusion_iff]; rintro ⟨_, h⟩; exact Sum.inl_ne_inr h

/-- Decomposition `β(X + 1) ≃ βX ⊕ 1` (`Section4.tex`, line 870). -/
@[no_expose] noncomputable def ultrafilterShiftEquivSum (X : Type u) :
    Ultrafilter (X ⊕ PUnit.{u + 1}) ≃ Ultrafilter X ⊕ PUnit.{u + 1} := by
  classical
  exact
    { toFun := fun 𝒰 ↦
        if h : Set.range (Sum.inl : X → X ⊕ PUnit.{u + 1}) ∈ (𝒰 : Filter (X ⊕ PUnit.{u + 1}))
        then .inl (𝒰.comap Sum.inl_injective h) else .inr PUnit.unit
      invFun := fun | .inl 𝒱 => Ultrafilter.map Sum.inl 𝒱 | .inr _ => pure (.inr PUnit.unit)
      left_inv := fun 𝒰 ↦ by
        by_cases h : Set.range (Sum.inl : X → X ⊕ PUnit.{u + 1}) ∈ (𝒰 : Filter _)
        · simp only [h, ↓reduceDIte]; exact Ultrafilter.coe_injective (Filter.map_comap_of_mem h)
        · simp only [h, ↓reduceDIte]
          exact (eq_pure_inr_of_notMem_range_ultrafilter
            (mt (mem_range_ultrafilterFunctor_shiftInclusion_iff 𝒰).1 h)).symm
      right_inv := fun
        | .inl 𝒱 => by
          have h : Set.range (Sum.inl : X → X ⊕ PUnit.{u + 1}) ∈
              ((Ultrafilter.map (Sum.inl : X → X ⊕ PUnit.{u + 1}) 𝒱 :
                Ultrafilter (X ⊕ PUnit.{u + 1})) : Filter (X ⊕ PUnit.{u + 1})) :=
            Filter.range_mem_map
          simp only [h, ↓reduceDIte, Sum.inl.injEq]
          exact Ultrafilter.coe_injective (Filter.comap_map Sum.inl_injective)
        | .inr ⟨⟩ =>
          dite_eq_right (fun ⟨_, hx⟩ ↦ Sum.inl_ne_inr hx :
            Set.range (Sum.inl : X → X ⊕ PUnit.{u + 1}) ∉
              ((pure (.inr PUnit.unit) : Ultrafilter (X ⊕ PUnit.{u + 1})) : Filter _)) }

/-- Proposition (`Section4.tex`, lines 873-877): `Δ[β] ≅ 1`. -/
@[no_expose] def deltaUltrafilterFunctorIso :
    delta ultrafilterFunctor.{u} ≅ (Functor.const (Type u)).obj PUnit.{u + 1} :=
  NatIso.ofComponents
    (fun X ↦ Equiv.toIso
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦
          ⟨(eqToIso (ultrafilterFunctor_obj (X ⊕ PUnit.{u + 1}))).inv
              (pure (.inr PUnit.unit) : Ultrafilter (X ⊕ PUnit.{u + 1})),
            pure_inr_notMem_range_ultrafilter X⟩
        left_inv := fun u ↦ delta_ext (eq_pure_inr_of_notMem_range_ultrafilter u.2).symm
        right_inv := fun ⟨⟩ ↦ rfl })
    fun _ ↦ rfl

end ProperFilterAndUltrafilterDifferences

section CovariantPowersetDifference

universe u

/-- Principal-filter monad morphism `covariantPowersetMonad ⟶ filterMonad` (`Section4.tex`,
lines 885-899). -/
def covariantPowersetToFilterHom : covariantPowersetMonad.{u} ⟶ filterMonad.{u} where
  app _ := ↾Filter.principal
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro A; exact (Filter.map_principal (s := A) (f := f)).symm
  app_η _ := by apply ConcreteCategory.hom_ext; intro x; exact Filter.principal_singleton x
  app_μ X := by
    apply ConcreteCategory.hom_ext; intro (S : Set (Set X)); apply Filter.ext; intro U
    change U ∈ Filter.principal (⋃₀ S) ↔ U ∈ Filter.join (Filter.principal (Filter.principal '' S))
    simp [Set.sUnion_subset_iff]

/-- Principal-filter natural transformation `covariantPowersetFunctor ⟶ filterFunctor`. -/
def covariantPowersetToFilter : covariantPowersetFunctor.{u} ⟶ filterFunctor.{u} :=
  covariantPowersetToFilterHom.{u}.toNatTrans

/-- `covariantPowersetToFilter` is a monomorphism. -/
theorem mono_covariantPowersetToFilter : Mono covariantPowersetToFilter.{u} := by
  have (X : Type u) : Mono (covariantPowersetToFilter.{u}.app X) :=
    (ofHom_mono_iff_injective _).2 fun _ _ h ↦ Filter.principal_eq_iff_eq.1 h
  exact NatTrans.mono_of_mono_app _

/-- `covariantPowersetToFilter` is a taut natural transformation. -/
theorem isTautNatTrans_covariantPowersetToFilter :
    IsTautNatTrans covariantPowersetToFilter.{u} := by
  rw [isTautNatTrans_types_iff_of_preservesMonomorphisms]
  intro Y s; ext (A : Set Y)
  exact (mem_range_covariantPowerset_map_val_iff s A).trans
    ((show A ⊆ s ↔ s ∈ Filter.principal A from Filter.mem_principal.symm).trans
      (mem_range_filter_map_val_iff s (Filter.principal A)).symm)

private lemma mem_delta_covariantPowerset_iff {X : Type u} (S : Set (X ⊕ PUnit.{u + 1})) :
    (S : (shiftFunctor ⋙ covariantPowersetFunctor).obj X) ∈
        (deltaSubfunctor covariantPowersetFunctor).obj X ↔
      (.inr PUnit.unit : X ⊕ PUnit.{u + 1}) ∈ S := by
  refine ⟨fun hnot ↦ ?_, fun hinr ⟨A, hA⟩ ↦ ?_⟩
  · by_contra hinr
    refine hnot ⟨Sum.inl ⁻¹' S, ?_⟩
    change (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' (Sum.inl ⁻¹' S) = S
    ext (x | ⟨⟩)
    · simp
    · exact ⟨fun ⟨_, _, hEq⟩ ↦ False.elim (Sum.inl_ne_inr hEq), fun h ↦ False.elim (hinr h)⟩
  · change (Sum.inl : X → X ⊕ PUnit.{u + 1}) '' A = S at hA
    rw [← hA] at hinr; obtain ⟨_, _, hEq⟩ := hinr; exact Sum.inl_ne_inr hEq

private def deltaCovariantPowersetEquiv (X : Type u) :
    (delta covariantPowersetFunctor.{u}).obj X ≃ Set X where
  toFun u := (Sum.inl : X → X ⊕ PUnit.{u + 1}) ⁻¹'
    ((eqToIso (covariantPowersetFunctor_obj (X ⊕ PUnit.{u + 1}))).hom u.1)
  invFun A :=
    ⟨(eqToIso (covariantPowersetFunctor_obj (X ⊕ PUnit.{u + 1}))).inv
      ((Sum.inl : X → X ⊕ PUnit.{u + 1}) '' A ∪ {.inr PUnit.unit}),
      (mem_delta_covariantPowerset_iff _).2 (Or.inr (Set.mem_singleton _))⟩
  left_inv u := by
    let S : Set (X ⊕ PUnit.{u + 1}) :=
      (eqToIso (covariantPowersetFunctor_obj (X ⊕ PUnit.{u + 1}))).hom u.1
    have hinr : (.inr PUnit.unit : X ⊕ PUnit.{u + 1}) ∈ S :=
      (mem_delta_covariantPowerset_iff S).1 u.2
    apply delta_ext; change (Sum.inl '' (Sum.inl ⁻¹' S) ∪ {.inr PUnit.unit} : Set _) = S
    ext (x | ⟨⟩)
    · exact ⟨fun h ↦ h.elim (fun ⟨_, hy, hEq⟩ ↦ Sum.inl.inj hEq ▸ hy)
        (fun hEq ↦ False.elim (Sum.inl_ne_inr hEq)), fun hx ↦ Or.inl ⟨x, hx, rfl⟩⟩
    · exact ⟨fun _ ↦ hinr, fun _ ↦ Or.inr (Set.mem_singleton _)⟩
  right_inv A := Set.ext fun x ↦
    ⟨fun h ↦ h.elim (fun ⟨_, hy, hEq⟩ ↦ Sum.inl.inj hEq ▸ hy)
       (fun hEq ↦ False.elim (Sum.inl_ne_inr hEq)),
     fun hx ↦ Or.inl ⟨x, hx, rfl⟩⟩

/-- Proposition (`Section4.tex`, lines 911-915): `Δ[ℙ] ≅ ℙ`. -/
@[no_expose] def deltaCovariantPowersetIso :
    delta covariantPowersetFunctor.{u} ≅ covariantPowersetFunctor.{u} :=
  NatIso.ofComponents
    (fun X ↦
      (deltaCovariantPowersetEquiv X).toIso ≪≫ (eqToIso (covariantPowersetFunctor_obj X)).symm)
    fun {X Y} f ↦ by
      apply ConcreteCategory.hom_ext; intro u; apply Set.ext; intro y
      let S : Set (X ⊕ PUnit.{u + 1}) :=
        (eqToIso (covariantPowersetFunctor_obj (X ⊕ PUnit.{u + 1}))).hom u.1
      change (.inl y : Y ⊕ PUnit.{u + 1}) ∈ Sum.map f id '' S ↔
        y ∈ f '' ((Sum.inl : X → X ⊕ PUnit.{u + 1}) ⁻¹' S)
      refine ⟨fun ⟨z, hz, hEq⟩ ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ ⟨.inl x, hx, congrArg Sum.inl hxy⟩⟩
      rcases z with x | ⟨⟩
      · exact ⟨x, hz, Sum.inl.inj hEq⟩
      · exact False.elim (Sum.inr_ne_inl hEq)

end CovariantPowersetDifference

section WhenDeltaFailsToBeMonad

universe u

/-- The terminal monad `1` on `Type u` (`Section4.tex`, lines 921-923). -/
def terminalMonad : CategoryTheory.Monad (Type u) where
  toFunctor := (Functor.const (Type u)).obj PUnit.{u + 1}
  η := { app := fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl }
  μ := { app := fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl }
  assoc _ := rfl; left_unit _ := rfl; right_unit _ := rfl

/-- The unit `X ⟶ 1` of `terminalMonad` is not taut (`Section4.tex`, lines 922-923). -/
theorem not_isTautNatTrans_terminalMonad_η : ¬ IsTautNatTrans terminalMonad.{u}.η := by
  intro hη
  let m : PEmpty.{u + 1} ⟶ PUnit.{u + 1} := ↾PEmpty.elim
  have : Mono m := (ofHom_mono_iff_injective _).2 fun x ↦ x.elim
  obtain ⟨x, _, _⟩ := Types.exists_of_isPullback (hη.isPullback m) PUnit.unit PUnit.unit rfl
  exact x.elim

/-- Although `Δ[β] ≅ 1` carries `terminalMonad`, it is not a taut monad (`Section4.tex`,
lines 921-923). -/
theorem not_isTautMonad_terminalMonad : ¬ IsTautMonad terminalMonad.{u} :=
  fun h ↦ not_isTautNatTrans_terminalMonad_η h.isTaut_η

/-- The endofunctor `X ↦ M × X` on `Type u` (`Section4.tex`, line 924). -/
def writerFunctor (M : Type u) : Type u ⥤ Type u where
  obj X := M × X
  map f := ↾_root_.Prod.map id f
  map_id _ := by apply ConcreteCategory.hom_ext; rintro ⟨_, _⟩; rfl
  map_comp _ _ := by apply ConcreteCategory.hom_ext; rintro ⟨_, _⟩; rfl

/-- `writerFunctor M` is taut. -/
theorem isTaut_writerFunctor (M : Type u) : IsTaut (writerFunctor M) := by
  refine (isTaut_types_iff (writerFunctor M)).2 ⟨fun _ _ f hf ⟨m₁, x₁⟩ ⟨m₂, x₂⟩ h ↦
    _root_.Prod.ext ((_root_.Prod.mk.inj h).1) (hf ((_root_.Prod.mk.inj h).2)),
    fun X Z f s ↦ Set.ext fun ⟨m, x⟩ ↦ ?_⟩
  change (m, x) ∈ Set.range (↾_root_.Prod.map id (Subtype.val : f ⁻¹' s → X)) ↔
    (m, f x) ∈ Set.range (↾_root_.Prod.map id (Subtype.val : s → Z))
  refine ⟨fun ⟨⟨m', x', hx'⟩, hEq⟩ ↦ by cases hEq; exact ⟨⟨m', ⟨f x', hx'⟩⟩, rfl⟩,
    fun ⟨⟨m', z, hz⟩, hEq⟩ ↦ ?_⟩
  have hm : m' = m := (_root_.Prod.mk.inj hEq).1
  have hz' : z = f x := (_root_.Prod.mk.inj hEq).2
  subst hm; rw [hz'] at hz; exact ⟨⟨m', ⟨x, hz⟩⟩, rfl⟩

/-- Typeclass instance witnessing that `writerFunctor M` is taut. -/
instance instIsTautWriterFunctor (M : Type u) : IsTaut (writerFunctor M) := isTaut_writerFunctor M

/-- The monad `T(X) = M × X` associated to a monoid `M` (`Section4.tex`, lines 924-925). -/
def writerMonad (M : Type u) [Monoid M] : CategoryTheory.Monad (Type u) where
  toFunctor := writerFunctor M
  η := { app := fun _ ↦ ↾fun x ↦ (1, x), naturality := fun _ _ _ ↦ rfl }
  μ := { app := fun _ ↦ ↾fun ⟨m₁, m₂, x⟩ ↦ (m₁ * m₂, x), naturality := fun _ _ _ ↦ rfl }
  assoc _ := by
    apply ConcreteCategory.hom_ext; rintro ⟨m₁, m₂, m₃, _⟩
    exact _root_.Prod.ext (mul_assoc m₁ m₂ m₃).symm rfl
  left_unit _ := by
    apply ConcreteCategory.hom_ext; rintro ⟨m, _⟩; exact _root_.Prod.ext (one_mul m) rfl
  right_unit _ := by
    apply ConcreteCategory.hom_ext; rintro ⟨m, _⟩; exact _root_.Prod.ext (mul_one m) rfl

/-- For every monoid `M`, `writerMonad M` is a taut monad. -/
theorem isTautMonad_writerMonad (M : Type u) [Monoid M] : IsTautMonad (writerMonad M) := by
  have : IsTaut (writerMonad M : Type u ⥤ Type u) := isTaut_writerFunctor M
  refine ⟨this, ?_, ?_⟩
  · rw [isTautNatTrans_types_iff_of_preservesMonomorphisms]; intro Y s; ext x
    change x ∈ Set.range (Subtype.val : s → Y) ↔
      ((1 : M), x) ∈ Set.range (↾_root_.Prod.map id (Subtype.val : s → Y))
    refine ⟨fun ⟨⟨y, hy⟩, h⟩ ↦ ⟨(1, ⟨y, hy⟩), _root_.Prod.ext rfl h⟩,
      fun ⟨⟨_, y, hy⟩, hEq⟩ ↦ ⟨⟨y, hy⟩, (_root_.Prod.mk.inj hEq).2⟩⟩
  · rw [isTautNatTrans_types_iff_of_preservesMonomorphisms]; intro Y s; ext ⟨m₁, m₂, y⟩
    change (m₁, (m₂, y)) ∈
        Set.range (↾_root_.Prod.map id (_root_.Prod.map id (Subtype.val : s → Y))) ↔
      (m₁ * m₂, y) ∈ Set.range (↾_root_.Prod.map id (Subtype.val : s → Y))
    refine ⟨fun ⟨⟨n₁, n₂, z, hz⟩, hEq⟩ ↦ ?_, fun ⟨⟨_, z, hz⟩, hEq⟩ ↦ ?_⟩
    · have hn₁ : n₁ = m₁ := (_root_.Prod.mk.inj hEq).1
      have h₂ := (_root_.Prod.mk.inj hEq).2
      have hn₂ : n₂ = m₂ := (_root_.Prod.mk.inj h₂).1
      have hy : z = y := (_root_.Prod.mk.inj h₂).2
      subst hn₁ hn₂ hy; exact ⟨(n₁ * n₂, ⟨z, hz⟩), rfl⟩
    · have hy : z = y := (_root_.Prod.mk.inj hEq).2
      subst hy; exact ⟨(m₁, (m₂, ⟨z, hz⟩)), rfl⟩

/-- `Δ[writerFunctor M] ≅ const M` (`Section4.tex`, lines 924-926). -/
def deltaWriterFunctorIso (M : Type u) :
    delta (writerFunctor M) ≅ (Functor.const (Type u)).obj M :=
  NatIso.ofComponents
    (fun X ↦
      ({ toFun := fun u ↦ u.1.1
         invFun := fun m ↦ ⟨(m, .inr PUnit.unit), fun ⟨⟨_, _⟩, h⟩ ↦
           Sum.inl_ne_inr ((_root_.Prod.mk.inj h).2)⟩
         left_inv := fun ⟨⟨m, z⟩, hz⟩ ↦ by
           apply delta_ext; rcases z with x | ⟨⟩
           · exact False.elim (hz ⟨(m, x), rfl⟩)
           · rfl
         right_inv := fun _ ↦ rfl } :
        (delta (writerFunctor M)).obj X ≃ M).toIso)
    fun _ ↦ rfl

/-- For nontrivial `M`, no monad `S` on `Type u` has underlying endofunctor isomorphic to `const M`
(`Section4.tex`, lines 925-927). -/
theorem no_monad_iso_const_of_nontrivial (M : Type u) [Nontrivial M]
    (S : CategoryTheory.Monad (Type u)) :
    IsEmpty ((S : Type u ⥤ Type u) ≅ (Functor.const (Type u)).obj M) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨m₁, m₂, hm⟩ := exists_pair_ne M
  let t₁ : S.obj PUnit.{u + 1} := e.inv.app PUnit.{u + 1} m₁
  let t₂ : S.obj PUnit.{u + 1} := e.inv.app PUnit.{u + 1} m₂
  have ht_ne : t₁ ≠ t₂ := fun h ↦ hm (injective_of_mono (e.inv.app PUnit.{u + 1}) h)
  let k₁ : PUnit.{u + 1} ⟶ S.obj PUnit.{u + 1} := ↾fun _ ↦ t₁
  let k₂ : PUnit.{u + 1} ⟶ S.obj PUnit.{u + 1} := ↾fun _ ↦ t₂
  have hk_map : S.map k₁ = S.map k₂ := (cancel_mono (e.hom.app (S.obj PUnit.{u + 1}))).1
    ((e.hom.naturality k₁).trans (e.hom.naturality k₂).symm)
  have hη₁ := ConcreteCategory.congr_hom (S.η.naturality k₁) PUnit.unit
  have hη₂ := ConcreteCategory.congr_hom (S.η.naturality k₂) PUnit.unit
  have hη_eq : S.η.app (S.obj PUnit.{u + 1}) t₁ = S.η.app (S.obj PUnit.{u + 1}) t₂ :=
    hη₁.trans ((congrArg (fun φ : S.obj PUnit.{u + 1} ⟶ _ ↦ φ (S.η.app _ PUnit.unit))
      hk_map).trans hη₂.symm)
  have hL₁ := ConcreteCategory.congr_hom (S.left_unit PUnit.{u + 1}) t₁
  have hL₂ := ConcreteCategory.congr_hom (S.left_unit PUnit.{u + 1}) t₂
  exact ht_ne (hL₁.symm.trans ((congrArg (S.μ.app PUnit.{u + 1}) hη_eq).trans hL₂))

/-- When `M` is nontrivial, `Δ[writerFunctor M]` cannot underlie any monad on `Type u`
(`Section4.tex`, lines 924-927). -/
theorem no_monad_iso_delta_writerFunctor (M : Type u) [Nontrivial M]
    (S : CategoryTheory.Monad (Type u)) :
    IsEmpty ((S : Type u ⥤ Type u) ≅ delta (writerFunctor M)) :=
  ⟨fun e ↦ (no_monad_iso_const_of_nontrivial M S).false (e ≪≫ deltaWriterFunctorIso M)⟩

/-- Unit pullback diagram for a taut monad (`Section4.tex`, lines 929-942). -/
theorem isPullback_tautMonad_unit_shift (T : CategoryTheory.Monad (Type u)) (hT : IsTautMonad T)
    (X : Type u) :
    IsPullback (shiftInclusion.app X) (T.η.app X)
      (T.η.app (shiftFunctor.obj X)) (T.map (shiftInclusion.app X)) :=
  (hT.isPullback_η (shiftInclusion.app X)).flip

/-- In passing to `Δ[T](X)`, every unit element `η_{X+1}(inl x)` is removed
(`Section4.tex`, lines 940-942). -/
theorem unit_inl_notMem_delta_of_isTautMonad (T : CategoryTheory.Monad (Type u))
    (hT : IsTautMonad T) (X : Type u) (x : X) :
    (T.η.app (shiftFunctor.obj X) (.inl x) : (shiftFunctor ⋙ (T : Type u ⥤ Type u)).obj X) ∉
      (@deltaSubfunctor (T : Type u ⥤ Type u) hT.isTaut).obj X :=
  fun hmem ↦ hmem ⟨T.η.app X x, (NatTrans.naturality_apply T.η (shiftInclusion.app X) x).symm⟩

end WhenDeltaFailsToBeMonad

section TangentMonadAndAlgebras

universe u

/-- Unit component `h : 1 ⟶ Δ[T]` of `D(T)`, defined as `deltaIdIso.inv ≫ deltaMap T.η`
(`Section4.tex`, lines 965-974). -/
noncomputable def tangentMonadUnit (T : CategoryTheory.Monad (Type u)) (hT : IsTautMonad T) :
    (Functor.const (Type u)).obj PUnit.{u + 1} ⟶ @delta (T : Type u ⥤ Type u) hT.isTaut :=
  deltaIdIso.inv ≫ @deltaMap _ _ _ hT.isTaut T.η hT.isTaut_η

/-- Underlying value `((tangentMonadUnit T hT).app A PUnit.unit).1 = η_{A+1}(inr *)`. -/
lemma tangentMonadUnit_app_val (T : CategoryTheory.Monad (Type u)) (hT : IsTautMonad T)
    (A : Type u) :
    ((tangentMonadUnit T hT).app A PUnit.unit).1 =
      T.η.app (shiftFunctor.obj A) (.inr PUnit.unit) := by
  have : IsTaut (T : Type u ⥤ Type u) := hT.isTaut
  change ((deltaMap T.η hT.isTaut_η).app A (deltaIdIso.inv.app A PUnit.unit)).1 = _
  rw [deltaMap_app_val, deltaIdIso_inv_app_unit]; rfl

/-- `tangentMonadUnit T hT` is a taut natural transformation. -/
theorem isTautNatTrans_tangentMonadUnit (T : CategoryTheory.Monad (Type u)) (hT : IsTautMonad T) :
    IsTautNatTrans (tangentMonadUnit T hT) := by
  have : IsTaut (T : Type u ⥤ Type u) := hT.isTaut
  exact (IsTautNatTrans.of_isIso deltaIdIso.inv).comp (isTautNatTrans_deltaMap T.η hT.isTaut_η)

/-- Pullback square defining `h_A : 1 ⟶ Δ[T](A)` from `η_{A+1}` and `j₂ : 1 ⟶ A + 1`
(`Section4.tex`, lines 966-973). -/
theorem isPullback_tangentMonadUnit (T : CategoryTheory.Monad (Type u)) (hT : IsTautMonad T)
    (A : Type u) :
    IsPullback ((tangentMonadUnit T hT).app A)
      (↾fun _ : PUnit.{u + 1} ↦ (.inr PUnit.unit : shiftFunctor.obj A))
      ((@deltaι (T : Type u ⥤ Type u) hT.isTaut).app A) (T.η.app (shiftFunctor.obj A)) := by
  have : IsTaut (T : Type u ⥤ Type u) := hT.isTaut
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun ⟨⟩ ⟨⟩ _ ↦ rfl, fun d z hEq ↦ ?_⟩
  · apply ConcreteCategory.hom_ext; intro ⟨⟩; exact tangentMonadUnit_app_val T hT A
  · rcases z with a | ⟨⟩
    · exact False.elim (d.2 ⟨T.η.app A a,
        (NatTrans.naturality_apply T.η (shiftInclusion.app A) a).symm.trans hEq.symm⟩)
    · exact ⟨PUnit.unit, delta_ext ((tangentMonadUnit_app_val T hT A).trans hEq.symm), rfl⟩

/-- Categorical multiplication component `m : (T ⋙ Δ[T]) ⨯ Δ[T] ⟶ Δ[T]` (`Section4.tex`,
lines 983-988). -/
noncomputable def tangentMonadMulTrans (T : CategoryTheory.Monad (Type u))
    (hT : IsTautMonad T) :
    ((T : Type u ⥤ Type u) ⋙ @delta (T : Type u ⥤ Type u) hT.isTaut) ⨯
      @delta (T : Type u ⥤ Type u) hT.isTaut ⟶
    @delta (T : Type u ⥤ Type u) hT.isTaut :=
  @chainRuleTrans (T : Type u ⥤ Type u) (T : Type u ⥤ Type u) hT.isTaut hT.isTaut ≫
    @deltaMap _ _ (@IsTaut.comp _ _ _ _ _ _ (T : Type u ⥤ Type u) (T : Type u ⥤ Type u)
      hT.isTaut hT.isTaut) hT.isTaut T.μ hT.isTaut_μ

/-- `tangentMonadMulTrans T hT` is a taut natural transformation. -/
theorem isTautNatTrans_tangentMonadMulTrans (T : CategoryTheory.Monad (Type u))
    (hT : IsTautMonad T) : IsTautNatTrans (tangentMonadMulTrans T hT) := by
  have : IsTaut (T : Type u ⥤ Type u) := hT.isTaut
  exact (isTautNatTrans_chainRuleTrans (T : Type u ⥤ Type u) (T : Type u ⥤ Type u)).comp
    (isTautNatTrans_deltaMap T.μ hT.isTaut_μ)

/-- Cartesian-product evaluation `m_A : Δ[T](TA) × Δ[T](A) → Δ[T](A)` (`Section4.tex`,
lines 983-988). -/
def tangentMonadMulApp (T : CategoryTheory.Monad (Type u)) (hT : IsTautMonad T)
    (A : Type u) (p : (@delta (T : Type u ⥤ Type u) hT.isTaut).obj (T.obj A) ×
      (@delta (T : Type u ⥤ Type u) hT.isTaut).obj A) :
    (@delta (T : Type u ⥤ Type u) hT.isTaut).obj A :=
  (@deltaMap _ _ (@IsTaut.comp _ _ _ _ _ _ (T : Type u ⥤ Type u) (T : Type u ⥤ Type u)
      hT.isTaut hT.isTaut) hT.isTaut T.μ hT.isTaut_μ).app A
    (@chainRuleApp (T : Type u ⥤ Type u) (T : Type u ⥤ Type u) hT.isTaut hT.isTaut A p)

/-- Underlying value of `tangentMonadMulApp T hT A (y, x)`. -/
@[simp] lemma tangentMonadMulApp_val (T : CategoryTheory.Monad (Type u)) (hT : IsTautMonad T)
    (A : Type u) (y : (@delta (T : Type u ⥤ Type u) hT.isTaut).obj (T.obj A))
    (x : (@delta (T : Type u ⥤ Type u) hT.isTaut).obj A) :
    (tangentMonadMulApp T hT A (y, x)).1 =
      T.μ.app (shiftFunctor.obj A) (T.map (chainRuleAuxMap (T : Type u ⥤ Type u) A x.1) y.1) := rfl

/-- Bridge between `tangentMonadMulTrans` and `tangentMonadMulApp`. -/
theorem tangentMonadMulTrans_app_prodMk (T : CategoryTheory.Monad (Type u))
    (hT : IsTautMonad T) (A : Type u)
    (y : ((T : Type u ⥤ Type u) ⋙ @delta (T : Type u ⥤ Type u) hT.isTaut).obj A)
    (x : (@delta (T : Type u ⥤ Type u) hT.isTaut).obj A) :
    (tangentMonadMulTrans T hT).app A (FunctorToTypes.prodMk y x) =
      tangentMonadMulApp T hT A (y, x) := by
  have : IsTaut (T : Type u ⥤ Type u) := hT.isTaut
  change (deltaMap T.μ hT.isTaut_μ).app A ((chainRuleTrans (T : Type u ⥤ Type u)
      (T : Type u ⥤ Type u)).app A (FunctorToTypes.prodMk y x)) = _
  rw [chainRuleTrans_app_prodMk]; rfl

/-- The tangent monad `D(T, η, μ)` on `Type u × Type u` (`Section4.tex`, lines 944-989). -/
noncomputable def tangentMonad (T : CategoryTheory.Monad (Type u))
    (hT : IsTautMonad T) : CategoryTheory.Monad (Type u × Type u) where
  toFunctor := @tangentObj (T : Type u ⥤ Type u) hT.isTaut
  η := tangentUnitIso.hom ≫ @tangentMap _ _ _ hT.isTaut T.η hT.isTaut_η
  μ := @tangentMulNatTrans _ _ hT.isTaut hT.isTaut ≫
    @tangentMap _ _ (@IsTaut.comp _ _ _ _ _ _ (T : Type u ⥤ Type u) (T : Type u ⥤ Type u)
      hT.isTaut hT.isTaut) hT.isTaut T.μ hT.isTaut_μ
  assoc X := by
    have : IsTaut (T : Type u ⥤ Type u) := hT.isTaut
    refine Prod.hom_ext (by
      change (T.map (𝟙 _ ≫ T.μ.app X.1)) ≫ (𝟙 _ ≫ T.μ.app X.1) =
        (𝟙 _ ≫ T.μ.app (T.obj X.1)) ≫ (𝟙 _ ≫ T.μ.app X.1)
      simp only [Category.id_comp]; exact T.assoc X.1) ?_
    apply ConcreteCategory.hom_ext
    rintro ⟨(z : (delta (T : Type u ⥤ Type u)).obj (T.obj (T.obj X.1))),
      (y : (delta (T : Type u ⥤ Type u)).obj (T.obj X.1)),
      (x : (delta (T : Type u ⥤ Type u)).obj X.1), (b : X.2)⟩
    refine _root_.Prod.ext (delta_ext ?_) rfl
    let mxy := T.μ.app (shiftFunctor.obj X.1)
      (T.map (chainRuleAuxMap (T : Type u ⥤ Type u) X.1 x.1) y.1)
    have hAux : shiftFunctor.map (T.μ.app X.1) ≫ chainRuleAuxMap (T : Type u ⥤ Type u) X.1 mxy =
        chainRuleAuxMap (T : Type u ⥤ Type u) (T.obj X.1) y.1 ≫
          T.map (chainRuleAuxMap (T : Type u ⥤ Type u) X.1 x.1) ≫
          T.μ.app (shiftFunctor.obj X.1) := by
      apply ConcreteCategory.hom_ext; rintro (u | ⟨⟩)
      · change T.map (shiftInclusion.app X.1) (T.μ.app X.1 u) = T.μ.app (shiftFunctor.obj X.1)
          (T.map (chainRuleAuxMap (T : Type u ⥤ Type u) X.1 x.1)
            (T.map (shiftInclusion.app (T.obj X.1)) u))
        rw [← T.map_comp_apply, shiftInclusion_comp_chainRuleAuxMap]
        exact (NatTrans.naturality_apply T.μ (shiftInclusion.app X.1) u).symm
      · rfl
    change T.μ.app (shiftFunctor.obj X.1) (T.map (chainRuleAuxMap (T : Type u ⥤ Type u) X.1 mxy)
        (T.map (shiftFunctor.map (T.μ.app X.1)) z.1)) =
      T.μ.app (shiftFunctor.obj X.1) (T.map (chainRuleAuxMap (T : Type u ⥤ Type u) X.1 x.1)
        (T.μ.app (shiftFunctor.obj (T.obj X.1))
          (T.map (chainRuleAuxMap (T : Type u ⥤ Type u) (T.obj X.1) y.1) z.1)))
    rw [← T.map_comp_apply, hAux, T.map_comp_apply, T.map_comp_apply]
    exact (ConcreteCategory.congr_hom (T.assoc (shiftFunctor.obj X.1)) _).trans
      (congrArg (T.μ.app (shiftFunctor.obj X.1)) (NatTrans.naturality_apply T.μ
        (chainRuleAuxMap (T : Type u ⥤ Type u) X.1 x.1) _))
  left_unit X := by
    have : IsTaut (T : Type u ⥤ Type u) := hT.isTaut
    refine Prod.hom_ext (by
      change (𝟙 _ ≫ T.η.app (T.obj X.1)) ≫ (𝟙 _ ≫ T.μ.app X.1) = 𝟙 (T.obj X.1)
      simp only [Category.id_comp]; exact T.left_unit X.1) ?_
    apply ConcreteCategory.hom_ext
    rintro ⟨(x : (delta (T : Type u ⥤ Type u)).obj X.1), (b : X.2)⟩
    refine _root_.Prod.ext (delta_ext ?_) rfl
    change T.μ.app (shiftFunctor.obj X.1) (T.map (chainRuleAuxMap (T : Type u ⥤ Type u) X.1 x.1)
      ((tangentMonadUnit T hT).app (T.obj X.1) PUnit.unit).1) = x.1
    rw [tangentMonadUnit_app_val,
      ← NatTrans.naturality_apply T.η (chainRuleAuxMap (T : Type u ⥤ Type u) X.1 x.1)
        (.inr PUnit.unit)]
    exact ConcreteCategory.congr_hom (T.left_unit (shiftFunctor.obj X.1)) x.1
  right_unit X := by
    have : IsTaut (T : Type u ⥤ Type u) := hT.isTaut
    refine Prod.hom_ext (by
      change T.map (𝟙 X.1 ≫ T.η.app X.1) ≫ (𝟙 _ ≫ T.μ.app X.1) = 𝟙 (T.obj X.1)
      simp only [Category.id_comp]; exact T.right_unit X.1) ?_
    apply ConcreteCategory.hom_ext
    rintro ⟨(y : (delta (T : Type u ⥤ Type u)).obj X.1), (b : X.2)⟩
    refine _root_.Prod.ext (delta_ext ?_) rfl
    let x₀ : T.obj (shiftFunctor.obj X.1) := ((tangentMonadUnit T hT).app X.1 PUnit.unit).1
    have hAux : shiftFunctor.map (𝟙 X.1 ≫ T.η.app X.1) ≫
        chainRuleAuxMap (T : Type u ⥤ Type u) X.1 x₀ = T.η.app (shiftFunctor.obj X.1) := by
      simp only [Category.id_comp]; apply ConcreteCategory.hom_ext; rintro (a | ⟨⟩)
      · exact (NatTrans.naturality_apply T.η (shiftInclusion.app X.1) a).symm
      · exact tangentMonadUnit_app_val T hT X.1
    change T.μ.app (shiftFunctor.obj X.1) (T.map (chainRuleAuxMap (T : Type u ⥤ Type u) X.1 x₀)
      (T.map (shiftFunctor.map (𝟙 X.1 ≫ T.η.app X.1)) y.1)) = y.1
    rw [← T.map_comp_apply, hAux]
    exact ConcreteCategory.congr_hom (T.right_unit (shiftFunctor.obj X.1)) y.1

/-- Object action of `tangentMonad T hT`. -/
@[simp] lemma tangentMonad_obj (T : CategoryTheory.Monad (Type u)) (hT : IsTautMonad T)
    (X : Type u × Type u) :
    (tangentMonad T hT).obj X =
      (T.obj X.1, (@delta (T : Type u ⥤ Type u) hT.isTaut).obj X.1 × X.2) := rfl

/-- Morphism action of `tangentMonad T hT`. -/
@[simp] lemma tangentMonad_map (T : CategoryTheory.Monad (Type u)) (hT : IsTautMonad T)
    {X Y : Type u × Type u} (f : X ⟶ Y) :
    (tangentMonad T hT).map f =
      (T.map f.1, ↾_root_.Prod.map ((@delta (T : Type u ⥤ Type u) hT.isTaut).map f.1) f.2) := rfl

/-- First component of `(tangentMonad T hT).η.app X` (`Section4.tex`, lines 961-964). -/
@[simp] theorem tangentMonad_η_app_fst (T : CategoryTheory.Monad (Type u)) (hT : IsTautMonad T)
    (X : Type u × Type u) : ((tangentMonad T hT).η.app X).1 = T.η.app X.1 :=
  Category.id_comp (T.η.app X.1)

/-- Second component of `(tangentMonad T hT).η.app X`. -/
theorem tangentMonad_η_app_snd_apply (T : CategoryTheory.Monad (Type u))
    (hT : IsTautMonad T) (X : Type u × Type u) (b : X.2) :
    ((tangentMonad T hT).η.app X).2 b = ((tangentMonadUnit T hT).app X.1 PUnit.unit, b) := rfl

/-- First component of `(tangentMonad T hT).μ.app X`. -/
@[simp] theorem tangentMonad_μ_app_fst (T : CategoryTheory.Monad (Type u)) (hT : IsTautMonad T)
    (X : Type u × Type u) : ((tangentMonad T hT).μ.app X).1 = T.μ.app X.1 :=
  Category.id_comp (T.μ.app X.1)

/-- Second component of `(tangentMonad T hT).μ.app X` (`Section4.tex`, lines 978-988). -/
theorem tangentMonad_μ_app_snd_apply (T : CategoryTheory.Monad (Type u))
    (hT : IsTautMonad T) (X : Type u × Type u)
    (y : (@delta (T : Type u ⥤ Type u) hT.isTaut).obj (T.obj X.1))
    (x : (@delta (T : Type u ⥤ Type u) hT.isTaut).obj X.1) (b : X.2) :
    ((tangentMonad T hT).μ.app X).2 (y, (x, b)) = (tangentMonadMulApp T hT X.1 (y, x), b) := by
  dsimp [tangentMonad, tangentMonadMulApp]; rfl

/-- For every taut monad `T` on `Type u`, `tangentMonad T hT` is a taut monad on
`Type u × Type u` (`Section4.tex`, lines 951-954). -/
theorem isTautMonad_tangentMonad (T : CategoryTheory.Monad (Type u)) (hT : IsTautMonad T) :
    IsTautMonad (tangentMonad T hT) := by
  have : IsTaut (T : Type u ⥤ Type u) := hT.isTaut
  exact
    ⟨isTaut_tangentObj (T : Type u ⥤ Type u),
     (IsTautNatTrans.of_isIso tangentUnitIso.hom).comp (isTautNatTrans_tangentMap T.η hT.isTaut_η),
     (isTautNatTrans_tangentMulNatTrans (T : Type u ⥤ Type u) (T : Type u ⥤ Type u)).comp
       (isTautNatTrans_tangentMap T.μ hT.isTaut_μ)⟩

/-- Unpacked tangent algebra data `((A, α), B, β)` for `D(T, η, μ)` (`Section4.tex`,
lines 994-1025). -/
structure TangentAlgebra (T : CategoryTheory.Monad (Type u)) (hT : IsTautMonad T) :
    Type (u + 1) where
  /-- The underlying `T`-algebra `(A, α : TA ⟶ A)`. -/
  alg : CategoryTheory.Monad.Algebra T
  /-- The second carrier type `B`. -/
  B : Type u
  /-- The action `β : Δ[T](A) × B → B`. -/
  β : (@delta (T : Type u ⥤ Type u) hT.isTaut).obj alg.A × B → B
  /-- Unit triangle `β(h_A(*), b) = b` (`Section4.tex`, lines 1001-1007). -/
  unit_β : ∀ b : B, β ((tangentMonadUnit T hT).app alg.A PUnit.unit, b) = b
  /-- Multiplication square `β(m_A(y, x), b) = β(Δ[T](α)(y), β(x, b))`
  (`Section4.tex`, lines 1009-1022). -/
  assoc_β : ∀ (y : (@delta (T : Type u ⥤ Type u) hT.isTaut).obj (T.obj alg.A))
      (x : (@delta (T : Type u ⥤ Type u) hT.isTaut).obj alg.A) (b : B),
      β (tangentMonadMulApp T hT alg.A (y, x), b) =
        β ((@delta (T : Type u ⥤ Type u) hT.isTaut).map alg.a y, β (x, b))

/-- Morphisms of `TangentAlgebra T hT`. -/
@[ext] structure TangentAlgebra.Hom {T : CategoryTheory.Monad (Type u)} {hT : IsTautMonad T}
    (M₁ M₂ : TangentAlgebra T hT) : Type u where
  /-- Underlying `T`-algebra morphism `M₁.alg ⟶ M₂.alg`. -/
  f : M₁.alg ⟶ M₂.alg
  /-- Map between second carrier types `M₁.B → M₂.B`. -/
  g : M₁.B → M₂.B
  /-- Equivariance with respect to `β`. -/
  comm_β : ∀ (x : (@delta (T : Type u ⥤ Type u) hT.isTaut).obj M₁.alg.A) (b : M₁.B),
      M₂.β ((@delta (T : Type u ⥤ Type u) hT.isTaut).map f.f x, g b) = g (M₁.β (x, b))

/-- Category structure on `TangentAlgebra T hT`. -/
instance instCategoryTangentAlgebra (T : CategoryTheory.Monad (Type u)) (hT : IsTautMonad T) :
    Category (TangentAlgebra T hT) where
  Hom := TangentAlgebra.Hom
  id M :=
    { f := 𝟙 M.alg, g := id
      comm_β := fun x b ↦ by
        have : IsTaut (T : Type u ⥤ Type u) := hT.isTaut
        change M.β ((delta (T : Type u ⥤ Type u)).map (𝟙 M.alg.A) x, b) = M.β (x, b)
        rw [(delta (T : Type u ⥤ Type u)).map_id]; rfl }
  comp {M₁ M₂ M₃} φ ψ :=
    { f := φ.f ≫ ψ.f, g := ψ.g ∘ φ.g
      comm_β := fun x b ↦ by
        have : IsTaut (T : Type u ⥤ Type u) := hT.isTaut
        change M₃.β ((delta (T : Type u ⥤ Type u)).map (φ.f.f ≫ ψ.f.f) x, ψ.g (φ.g b)) =
          ψ.g (φ.g (M₁.β (x, b)))
        rw [(delta (T : Type u ⥤ Type u)).map_comp, types_comp_apply,
          ψ.comm_β ((delta (T : Type u ⥤ Type u)).map φ.f.f x) (φ.g b), φ.comm_β x b] }

/-- Associativity evaluation helper for `tangentEMToAlgebra`. -/
lemma tangentEM_assoc_β {T : CategoryTheory.Monad (Type u)} {hT : IsTautMonad T}
    (E : CategoryTheory.Monad.Algebra (tangentMonad T hT))
    (y : (@delta (T : Type u ⥤ Type u) hT.isTaut).obj (T.obj E.A.1))
    (x : (@delta (T : Type u ⥤ Type u) hT.isTaut).obj E.A.1) (b : E.A.2) :
    E.a.2 (tangentMonadMulApp T hT E.A.1 (y, x), b) =
      E.a.2 ((@delta (T : Type u ⥤ Type u) hT.isTaut).map E.a.1 y, E.a.2 (x, b)) := by
  have h₂ : ((tangentMonad T hT).μ.app E.A).2 ≫ E.a.2 = ((tangentMonad T hT).map E.a).2 ≫ E.a.2 :=
    (_root_.Prod.mk.inj E.assoc).2
  have hpt := ConcreteCategory.congr_hom h₂
    ((y, (x, b)) : (@delta (T : Type u ⥤ Type u) hT.isTaut).obj (T.obj E.A.1) ×
      ((@delta (T : Type u ⥤ Type u) hT.isTaut).obj E.A.1 × E.A.2))
  exact hpt

/-- Equivariance evaluation helper for `tangentEMToAlgebra.map`. -/
lemma tangentEM_comm_β {T : CategoryTheory.Monad (Type u)} {hT : IsTautMonad T}
    {E₁ E₂ : CategoryTheory.Monad.Algebra (tangentMonad T hT)} (φ : E₁ ⟶ E₂)
    (x : (@delta (T : Type u ⥤ Type u) hT.isTaut).obj E₁.A.1) (b : E₁.A.2) :
    E₂.a.2 ((@delta (T : Type u ⥤ Type u) hT.isTaut).map φ.f.1 x, φ.f.2 b) =
      φ.f.2 (E₁.a.2 (x, b)) :=
  ConcreteCategory.congr_hom (_root_.Prod.mk.inj φ.h).2
    ((x, b) : (@delta (T : Type u ⥤ Type u) hT.isTaut).obj E₁.A.1 × E₁.A.2)

/-- Functor unpacking a `(tangentMonad T hT)`-algebra into `TangentAlgebra T hT`. -/
noncomputable def tangentEMToAlgebra (T : CategoryTheory.Monad (Type u))
    (hT : IsTautMonad T) :
    CategoryTheory.Monad.Algebra (tangentMonad T hT) ⥤ TangentAlgebra T hT where
  obj E :=
    let algE : CategoryTheory.Monad.Algebra T :=
      { A := E.A.1, a := E.a.1
        unit := by
          have h₁ : ((tangentMonad T hT).η.app E.A).1 ≫ E.a.1 = 𝟙 E.A.1 :=
            (_root_.Prod.mk.inj E.unit).1
          rwa [tangentMonad_η_app_fst] at h₁
        assoc := by
          have h₁ : ((tangentMonad T hT).μ.app E.A).1 ≫ E.a.1 = T.map E.a.1 ≫ E.a.1 :=
            (_root_.Prod.mk.inj E.assoc).1
          rwa [tangentMonad_μ_app_fst] at h₁ }
    { alg := algE, B := E.A.2, β := E.a.2
      unit_β := fun b ↦ by
        have h₂ : ((tangentMonad T hT).η.app E.A).2 ≫ E.a.2 = 𝟙 E.A.2 :=
          (_root_.Prod.mk.inj E.unit).2
        have h₂b : E.a.2 (((tangentMonad T hT).η.app E.A).2 b) = b :=
          ConcreteCategory.congr_hom (C := Type u) h₂ b
        have hη : (((tangentMonad T hT).η.app E.A).2 b :
            (tangentMonad T hT).obj E.A |>.2) =
            (eqToIso (congrArg _root_.Prod.snd (tangentMonad_obj T hT E.A))).inv
              ((tangentMonadUnit T hT).app E.A.1 PUnit.unit, b) :=
          tangentMonad_η_app_snd_apply T hT E.A b
        exact (congrArg (fun p : ((tangentMonad T hT).obj E.A).2 ↦ E.a.2 p) hη.symm).trans h₂b
      assoc_β := fun y x b ↦ tangentEM_assoc_β E y x b }
  map φ :=
    { f := { f := φ.f.1, h := (_root_.Prod.mk.inj φ.h).1 }, g := φ.f.2
      comm_β := fun x b ↦ tangentEM_comm_β φ x b }
  map_id _ := TangentAlgebra.Hom.ext (CategoryTheory.Monad.Algebra.Hom.ext rfl) rfl
  map_comp _ _ := TangentAlgebra.Hom.ext (CategoryTheory.Monad.Algebra.Hom.ext rfl) rfl

/-- Functor assembling a `TangentAlgebra T hT` into a `(tangentMonad T hT)`-algebra. -/
noncomputable def tangentAlgebraToEM (T : CategoryTheory.Monad (Type u))
    (hT : IsTautMonad T) :
    TangentAlgebra T hT ⥤ CategoryTheory.Monad.Algebra (tangentMonad T hT) where
  obj M :=
    { A := (M.alg.A, M.B), a := (M.alg.a, ↾M.β)
      unit := Prod.hom_ext
        ((congrArg (· ≫ M.alg.a) (tangentMonad_η_app_fst T hT (M.alg.A, M.B))).trans M.alg.unit)
        (by apply ConcreteCategory.hom_ext; intro b; exact M.unit_β b)
      assoc := Prod.hom_ext
        ((congrArg (· ≫ M.alg.a) (tangentMonad_μ_app_fst T hT (M.alg.A, M.B))).trans M.alg.assoc)
        (by apply ConcreteCategory.hom_ext; rintro ⟨y, x, b⟩; exact M.assoc_β y x b) }
  map ψ :=
    { f := ((TangentAlgebra.Hom.f ψ).f, ↾TangentAlgebra.Hom.g ψ)
      h := Prod.hom_ext (TangentAlgebra.Hom.f ψ).h
        (by apply ConcreteCategory.hom_ext; rintro ⟨x, b⟩; exact TangentAlgebra.Hom.comm_β ψ x b) }
  map_id _ := by apply CategoryTheory.Monad.Algebra.Hom.ext; exact Prod.hom_ext rfl rfl
  map_comp _ _ := by apply CategoryTheory.Monad.Algebra.Hom.ext; exact Prod.hom_ext rfl rfl

/-- Equivalence of categories between Eilenberg-Moore algebras for `tangentMonad T hT` and
`TangentAlgebra T hT` (`Section4.tex`, lines 994-1025). -/
noncomputable def tangentMonadAlgebraEquiv (T : CategoryTheory.Monad (Type u))
    (hT : IsTautMonad T) :
    CategoryTheory.Monad.Algebra (tangentMonad T hT) ≌ TangentAlgebra T hT where
  functor := tangentEMToAlgebra T hT
  inverse := tangentAlgebraToEM T hT
  unitIso := NatIso.ofComponents
    (fun E ↦
      { hom :=
          { f := (𝟙 E.A.1, 𝟙 E.A.2)
            h := Prod.hom_ext
              ((congrArg (· ≫ E.a.1) (T.map_id E.A.1)).trans
                ((Category.id_comp E.a.1).trans (Category.comp_id E.a.1).symm))
              (by
                apply ConcreteCategory.hom_ext; rintro ⟨x, b⟩
                have : IsTaut (T : Type u ⥤ Type u) := hT.isTaut
                change E.a.2 ((delta (T : Type u ⥤ Type u)).map (𝟙 E.A.1) x, b) = E.a.2 (x, b)
                rw [(delta (T : Type u ⥤ Type u)).map_id]; rfl) }
        inv :=
          { f := (𝟙 E.A.1, 𝟙 E.A.2)
            h := Prod.hom_ext
              ((congrArg (· ≫ E.a.1) (T.map_id E.A.1)).trans
                ((Category.id_comp E.a.1).trans (Category.comp_id E.a.1).symm))
              (by
                apply ConcreteCategory.hom_ext; rintro ⟨x, b⟩
                have : IsTaut (T : Type u ⥤ Type u) := hT.isTaut
                change E.a.2 ((delta (T : Type u ⥤ Type u)).map (𝟙 E.A.1) x, b) = E.a.2 (x, b)
                rw [(delta (T : Type u ⥤ Type u)).map_id]; rfl) }
        hom_inv_id := CategoryTheory.Monad.Algebra.Hom.ext
          (Prod.hom_ext (Category.comp_id _) (Category.comp_id _))
        inv_hom_id := CategoryTheory.Monad.Algebra.Hom.ext
          (Prod.hom_ext (Category.comp_id _) (Category.comp_id _)) })
    (fun φ ↦ CategoryTheory.Monad.Algebra.Hom.ext (Prod.hom_ext
      ((Category.comp_id φ.f.1).trans (Category.id_comp φ.f.1).symm)
      ((Category.comp_id φ.f.2).trans (Category.id_comp φ.f.2).symm)))
  counitIso := NatIso.ofComponents
    (fun M ↦
      { hom :=
          { f :=
              { f := 𝟙 M.alg.A
                h := (congrArg (· ≫ M.alg.a) (T.map_id M.alg.A)).trans
                  ((Category.id_comp M.alg.a).trans (Category.comp_id M.alg.a).symm) }
            g := id
            comm_β := fun x b ↦ by
              have : IsTaut (T : Type u ⥤ Type u) := hT.isTaut
              change M.β ((delta (T : Type u ⥤ Type u)).map (𝟙 M.alg.A) x, b) = M.β (x, b)
              rw [(delta (T : Type u ⥤ Type u)).map_id]; rfl }
        inv :=
          { f :=
              { f := 𝟙 M.alg.A
                h := (congrArg (· ≫ M.alg.a) (T.map_id M.alg.A)).trans
                  ((Category.id_comp M.alg.a).trans (Category.comp_id M.alg.a).symm) }
            g := id
            comm_β := fun x b ↦ by
              have : IsTaut (T : Type u ⥤ Type u) := hT.isTaut
              change M.β ((delta (T : Type u ⥤ Type u)).map (𝟙 M.alg.A) x, b) = M.β (x, b)
              rw [(delta (T : Type u ⥤ Type u)).map_id]; rfl }
        hom_inv_id := TangentAlgebra.Hom.ext (CategoryTheory.Monad.Algebra.Hom.ext rfl) rfl
        inv_hom_id := TangentAlgebra.Hom.ext (CategoryTheory.Monad.Algebra.Hom.ext rfl) rfl })
    (fun ψ ↦ TangentAlgebra.Hom.ext
      (CategoryTheory.Monad.Algebra.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm))
      rfl)
  functor_unitIso_comp _ := TangentAlgebra.Hom.ext (CategoryTheory.Monad.Algebra.Hom.ext rfl) rfl

end TangentMonadAndAlgebras

end Papers.arxiv_2407_21129
