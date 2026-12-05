module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Gogioso, Vincent Wang-Maścianica,
   Muhammad Hamza Waseem, Carlo Maria Scandolo, Bob Coecke, "Constructor Theory as Process
   Theory", arXiv:2401.05364 (arXiv:2401.05364v1), https://arxiv.org/abs/2401.05364v1, DOI:
   https://doi.org/10.4204/EPTCS.397.9. Copyright (c) 2023 S. Gogioso, V. Wang-Maścianica,
   M. H. Waseem, C. M. Scandolo and B. Coecke, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.Order.Antichain
public import Papers.arxiv_2401_05364.ConceivableTasks
import Mathlib.Tactic.FinCases

/-!
# Attributes as States and Coarse-Grained Process Theories

Formalization of Section 4 ("Attributes as states", `arXiv:2401.05364v1`, lines 448–620) under
standard Lean axioms. Observable macrostates of `X` are inclusion antichains `Xbar : Set (Set X)`,
and each `A : ofType X ⟶ ofType Y` induces `coarseGrainTask A Xbar Ybar` (`S ⊆ A.rel.preimage T`).

## Main declarations
* `IsAttrAntichain`, `IsNonemptyAttrAntichain`, `isAttrAntichain_iff_isAntichain`,
  `coarseGrainTask`, `mem_coarseGrainTask_rel_iff_preimage`, `mem_coarseGrainTask_rel`.
* `partialIdRel`, `restrictAttrs`, `sUnionAttrEquiv`, `coarseGrainHomSet_eq_sUnion_restriction`.
* `coarseGrainTask_id_eq_id_iff`, `attrTensor`, `unitAttrAntichain`, `prodSetEquivAttrTensor`,
  `coarseGrainTask_comp_subset`, `coarseGrainTask_tensorHom_subset`,
  `mem_coarseGrainTask_tensorHom_iff_of_nonempty`, `coarseGrainTask_tensorHom_eq`.
* `CoarseObj`, `IsSingleStepCoarseHom`, `IsCoarseHom`, `CoarseGrainedCat`, `singletonAntichain`,
  `singletonEmbedding`, `forgetCoarseToRel`, `singletonCompForgetIso`,
  `singletonCompForgetBraidedIso`.
* `singleStepCoarse_not_closed_comp`, `coarseGrain_comp_not_wellDefined_on_reps`,
  `setSubSMC_coarseHomSet_ambient_dependent`, `emptyAttr_counterexample_remark_4_5`.

## Source correspondence
* Definitions 4.1–4.2 (lines 457–479): `IsAttrAntichain`, `IsNonemptyAttrAntichain`,
  `coarseGrainTask`, `mem_coarseGrainTask_rel`.
* Proposition 4.3 (lines 487–582): `partialIdRel`, `subset_relDagger_iff_partialIdRel`,
  `coarseGrainHomSet_eq_sUnion_restriction`, `coarseGrainTask_id_eq_id_iff`, `attrTensor`,
  `unitAttrAntichain`, `coarseGrainTask_comp_subset`, `CoarseObj`, `IsCoarseHom`,
  `CoarseGrainedCat`.
* Remarks 4.4–4.5 (lines 584–619): `singletonAntichain`, `singletonEmbedding`,
  `mem_coarseGrainTask_tensorHom_iff_of_nonempty`, `forgetCoarseToRel`, `singletonCompForgetIso`,
  `singletonCompForgetBraidedIso`.

## Formalization Notes
* Proposition 4.3 (lines 500–509, 577–578, `arXiv:2401.05364v1`): single-step coarse-grainings are
  not closed under composition (`singleStepCoarse_not_closed_comp`) and representative composition
  is ill-defined (`coarseGrain_comp_not_wellDefined_on_reps`); `IsCoarseHom` closes under
  composition, and pairwise disjoint nonempty antichains in `conceivableTasksSubSMC` are
  single-step closed (`IsSingleStepCoarseHom.comp_conceivableTasks_of_pairwise_disjoint`).
* Proposition 4.3 (lines 527–556): support restriction holds in `RelCat`
  (`coarseGrainHomSet_eq_sUnion_restriction`) but fails in `setSubSMC`
  (`setSubSMC_coarseHomSet_ambient_dependent`); `CoarseObj D` bundles `carrier`.
* Definition 4.1 & Remark 4.5 (lines 457–462, 607–619): `{∅}` breaks reverse tensor preimages and
  lax naturality (`emptyAttr_counterexample_remark_4_5`); `IsNonemptyAttrAntichain` makes
  `prodSetEquivAttrTensor` invertible and `forgetCoarseToRel D` strong braided monoidal.
-/
public section
namespace Papers.arxiv_2401_05364
open CategoryTheory MonoidalCategory
universe u
private theorem pair_mem_prod {α β : Type u} {s : Set α} {t : Set β} {a : α} {b : β} :
    (a, b) ∈ s ×ˢ t ↔ a ∈ s ∧ b ∈ t := Iff.rfl

/-! ### Antichains of Attributes and Coarse-Grained Tasks -/
/-- Inclusion antichain of attributes (`S ⊆ T → S = T`). -/
def IsAttrAntichain {X : Type u} (Xbar : Set (Set X)) : Prop :=
  ∀ ⦃S : Set X⦄, S ∈ Xbar → ∀ ⦃T : Set X⦄, T ∈ Xbar → S ⊆ T → S = T
theorem isAttrAntichain_def {X : Type u} (Xbar : Set (Set X)) :
    IsAttrAntichain Xbar ↔ ∀ ⦃S : Set X⦄, S ∈ Xbar → ∀ ⦃T : Set X⦄, T ∈ Xbar → S ⊆ T → S = T :=
  Iff.rfl
/-- `IsAttrAntichain Xbar` is equivalent to Mathlib's `IsAntichain (· ⊆ ·) Xbar`. -/
theorem isAttrAntichain_iff_isAntichain {X : Type u} (Xbar : Set (Set X)) :
    IsAttrAntichain Xbar ↔ IsAntichain (· ⊆ ·) Xbar :=
  ⟨fun h _ hS _ hT hne hsub => hne (h hS hT hsub), fun h _ hS _ hT hsub => h.eq hS hT hsub⟩
@[simp] theorem isAttrAntichain_empty (X : Type u) : IsAttrAntichain (∅ : Set (Set X)) :=
  fun _ hS => False.elim hS
@[simp] theorem isAttrAntichain_singleton {X : Type u} (S : Set X) :
    IsAttrAntichain ({S} : Set (Set X)) :=
  fun _ hA _ hB _ => (Set.mem_singleton_iff.mp hA).trans (Set.mem_singleton_iff.mp hB).symm
/-- If an inclusion antichain `Xbar` contains `∅`, then `Xbar = {∅}` since `∅ ⊆ S` for all `S`. -/
theorem IsAttrAntichain.eq_singleton_empty_of_empty_mem {X : Type u} {Xbar : Set (Set X)}
    (h : IsAttrAntichain Xbar) (h0 : ∅ ∈ Xbar) : Xbar = {∅} :=
  Set.ext fun S => ⟨fun hS => Set.mem_singleton_iff.mpr (h h0 hS (Set.empty_subset S)).symm,
    fun hS => Set.mem_singleton_iff.mp hS ▸ h0⟩
/-- Inclusion antichain consisting exclusively of nonempty subsets of `X`. -/
def IsNonemptyAttrAntichain {X : Type u} (Xbar : Set (Set X)) : Prop :=
  IsAttrAntichain Xbar ∧ ∀ ⦃S : Set X⦄, S ∈ Xbar → S.Nonempty
theorem isNonemptyAttrAntichain_def {X : Type u} (Xbar : Set (Set X)) :
    IsNonemptyAttrAntichain Xbar ↔ IsAttrAntichain Xbar ∧ ∀ ⦃S : Set X⦄, S ∈ Xbar → S.Nonempty :=
  Iff.rfl
theorem IsNonemptyAttrAntichain.isAttrAntichain {X : Type u} {Xbar : Set (Set X)}
    (h : IsNonemptyAttrAntichain Xbar) : IsAttrAntichain Xbar := h.1
theorem IsNonemptyAttrAntichain.nonempty {X : Type u} {Xbar : Set (Set X)}
    (h : IsNonemptyAttrAntichain Xbar) ⦃S : Set X⦄ (hS : S ∈ Xbar) : S.Nonempty := h.2 hS
theorem IsNonemptyAttrAntichain.empty_not_mem {X : Type u} {Xbar : Set (Set X)}
    (h : IsNonemptyAttrAntichain Xbar) : ∅ ∉ Xbar := fun h0 => Set.not_nonempty_empty (h.2 h0)
theorem isNonemptyAttrAntichain_singleton {X : Type u} {S : Set X} (hS : S.Nonempty) :
    IsNonemptyAttrAntichain ({S} : Set (Set X)) :=
  ⟨isAttrAntichain_singleton S, fun _ hT => Set.mem_singleton_iff.mp hT ▸ hS⟩
/-- Coarse-grained task `ofType ↥Xbar ⟶ ofType ↥Ybar` induced by `A : ofType X ⟶ ofType Y`. -/
def coarseGrainTask {X Y : Type u} (A : ofType X ⟶ ofType Y)
    (Xbar : Set (Set X)) (Ybar : Set (Set Y)) : ofType ↥Xbar ⟶ ofType ↥Ybar :=
  mkRel {(S, T) : ↥Xbar × ↥Ybar | (attrRel S.1).rel ⊆ (attrRel T.1 ≫ relDagger A).rel}
theorem coarseGrainTask_def {X Y : Type u} (A : ofType X ⟶ ofType Y)
    (Xbar : Set (Set X)) (Ybar : Set (Set Y)) : coarseGrainTask A Xbar Ybar =
      mkRel {(S, T) : ↥Xbar × ↥Ybar | (attrRel S.1).rel ⊆ (attrRel T.1 ≫ relDagger A).rel} := by
  rfl
/-- `S` is related to `T` by `coarseGrainTask A Xbar Ybar` iff `S.1 ⊆ A.rel.preimage T.1`. -/
theorem mem_coarseGrainTask_rel_iff_preimage {X Y : Type u} (A : ofType X ⟶ ofType Y)
    (Xbar : Set (Set X)) (Ybar : Set (Set Y)) (S : ↥Xbar) (T : ↥Ybar) :
    (S, T) ∈ (coarseGrainTask A Xbar Ybar).rel ↔ S.1 ⊆ A.rel.preimage T.1 := by
  simp only [coarseGrainTask_def, mkRel_rel, attrRel_comp_relDagger_eq]
  exact ⟨fun h x hx => (mem_attrRel_rel (A.rel.preimage T.1) PUnit.unit x).mp
      (h ((mem_attrRel_rel S.1 PUnit.unit x).mpr hx)),
    fun h ⟨u, x⟩ hx => (mem_attrRel_rel (A.rel.preimage T.1) u x).mpr
      (h ((mem_attrRel_rel S.1 u x).mp hx))⟩
/-- `(S, T) ∈ (coarseGrainTask A Xbar Ybar).rel` iff every `x ∈ S.1` has an `A`-output in `T.1`. -/
@[simp, grind =] theorem mem_coarseGrainTask_rel {X Y : Type u} (A : ofType X ⟶ ofType Y)
    (Xbar : Set (Set X)) (Ybar : Set (Set Y)) (S : ↥Xbar) (T : ↥Ybar) :
    (S, T) ∈ (coarseGrainTask A Xbar Ybar).rel ↔ ∀ x ∈ S.1, ∃ y ∈ T.1, (x, y) ∈ A.rel := by
  simp only [mem_coarseGrainTask_rel_iff_preimage]
  exact ⟨fun h x hx => let ⟨y, hy, hxy⟩ := h hx; ⟨y, hy, hxy⟩,
    fun h x hx => let ⟨y, hy, hxy⟩ := h x hx; ⟨y, hy, hxy⟩⟩

/-! ### Carrier Restriction to Support Unions in `RelCat` -/
/-- The partial identity relation $\pi_{X'} : X \to X$ supported on `X' : Set X`. -/
def partialIdRel {X : Type u} (X' : Set X) : ofType X ⟶ ofType X :=
  mkRel {(x₁, x₂) | x₁ = x₂ ∧ x₁ ∈ X'}
theorem partialIdRel_def {X : Type u} (X' : Set X) :
    partialIdRel X' = mkRel {(x₁, x₂) | x₁ = x₂ ∧ x₁ ∈ X'} := by rfl
@[simp, grind =] theorem mem_partialIdRel_rel {X : Type u} (X' : Set X) (x₁ x₂ : X) :
    (x₁, x₂) ∈ (partialIdRel X').rel ↔ x₁ = x₂ ∧ x₁ ∈ X' := by rw [partialIdRel_def, mkRel_rel]; rfl
@[simp] theorem relDagger_partialIdRel {X : Type u} (X' : Set X) :
    relDagger (partialIdRel X') = partialIdRel X' :=
  hom_ext fun x₁ x₂ => (mem_relDagger_rel (partialIdRel X') x₁ x₂).trans
    ((mem_partialIdRel_rel X' x₂ x₁).trans
      ⟨fun ⟨h, hx⟩ => (mem_partialIdRel_rel X' x₁ x₂).mpr ⟨h.symm, h ▸ hx⟩,
        fun h => let ⟨heq, hx⟩ := (mem_partialIdRel_rel X' x₁ x₂).mp h; ⟨heq.symm, heq ▸ hx⟩⟩)
@[simp] theorem partialIdRel_comp_self {X : Type u} (X' : Set X) :
    partialIdRel X' ≫ partialIdRel X' = partialIdRel X' :=
  hom_ext fun x₁ x₂ => ⟨fun h => by
      obtain ⟨y, h₁, h₂⟩ := (mem_comp_rel (partialIdRel X') (partialIdRel X') x₁ x₂).mp h
      rcases (mem_partialIdRel_rel X' x₁ y).mp h₁ with ⟨rfl, hx⟩
      rcases (mem_partialIdRel_rel X' x₁ x₂).mp h₂ with ⟨rfl, _⟩
      exact (mem_partialIdRel_rel X' x₁ x₁).mpr ⟨rfl, hx⟩,
    fun h => by
      rcases (mem_partialIdRel_rel X' x₁ x₂).mp h with ⟨rfl, hx⟩
      exact (mem_comp_rel (partialIdRel X') (partialIdRel X') x₁ x₁).mpr
        ⟨x₁, (mem_partialIdRel_rel X' x₁ x₁).mpr ⟨rfl, hx⟩,
          (mem_partialIdRel_rel X' x₁ x₁).mpr ⟨rfl, hx⟩⟩⟩
/-- Preimage inclusion equivalences under `partialIdRel` when `S ⊆ X'` and `T ⊆ Y'`. -/
theorem subset_relDagger_iff_partialIdRel {X Y : Type u} (A : ofType X ⟶ ofType Y)
    {X' : Set X} {Y' : Set Y} {S : Set X} {T : Set Y} (hS : S ⊆ X') (hT : T ⊆ Y') :
    ((attrRel S).rel ⊆ (attrRel T ≫ relDagger A).rel ↔
        (attrRel S).rel ⊆ (attrRel T ≫ relDagger A ≫ partialIdRel X').rel) ∧
      ((attrRel S).rel ⊆ (attrRel T ≫ relDagger A).rel ↔
        (attrRel S).rel ⊆ (attrRel T ≫ partialIdRel Y' ≫ relDagger A ≫ partialIdRel X').rel) := by
  have h₁ : (attrRel S).rel ⊆ (attrRel T ≫ relDagger A).rel ↔
      (attrRel S).rel ⊆ ((attrRel T ≫ relDagger A) ≫ partialIdRel X').rel :=
    ⟨fun h ⟨u, x⟩ hx => (mem_comp_rel (attrRel T ≫ relDagger A) (partialIdRel X') u x).mpr
        ⟨x, h hx, (mem_partialIdRel_rel X' x x).mpr ⟨rfl, hS ((mem_attrRel_rel S u x).mp hx)⟩⟩,
      fun h ⟨u, x⟩ hx => let ⟨x', hux', hx'⟩ :=
        (mem_comp_rel (attrRel T ≫ relDagger A) (partialIdRel X') u x).mp (h hx)
        ((mem_partialIdRel_rel X' x' x).mp hx').1 ▸ hux'⟩
  have h₁' : (attrRel S).rel ⊆ (attrRel T ≫ relDagger A).rel ↔
      (attrRel S).rel ⊆ (attrRel T ≫ relDagger A ≫ partialIdRel X').rel := by
    simpa only [Category.assoc] using h₁
  have hT_eq : attrRel T ≫ partialIdRel Y' = attrRel T := hom_ext fun u y =>
    ⟨fun h => let ⟨y', hy', hy'y⟩ := (mem_comp_rel (attrRel T) (partialIdRel Y') u y).mp h
        ((mem_partialIdRel_rel Y' y' y).mp hy'y).1 ▸ hy',
      fun hy => (mem_comp_rel (attrRel T) (partialIdRel Y') u y).mpr
        ⟨y, hy, (mem_partialIdRel_rel Y' y y).mpr ⟨rfl, hT ((mem_attrRel_rel T u y).mp hy)⟩⟩⟩
  exact ⟨h₁', h₁'.trans (by simp only [reassoc_of% hT_eq])⟩
/-- Coarse-graining `A` is invariant under `partialIdRel` when `⋃₀ Xbar ⊆ X', ⋃₀ Ybar ⊆ Y'`. -/
theorem coarseGrainTask_partialIdRel_eq {X Y : Type u} (A : ofType X ⟶ ofType Y)
    {Xbar : Set (Set X)} {Ybar : Set (Set Y)} {X' : Set X} {Y' : Set Y}
    (hX : ⋃₀ Xbar ⊆ X') (hY : ⋃₀ Ybar ⊆ Y') :
    coarseGrainTask (partialIdRel X' ≫ A ≫ partialIdRel Y') Xbar Ybar =
      coarseGrainTask A Xbar Ybar :=
  ofType_hom_ext fun S T => by
    simp only [mem_coarseGrainTask_rel]; refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
    · obtain ⟨y, hy, hrel⟩ := h x hx
      obtain ⟨x', hx', hrel'⟩ := (mem_comp_rel (partialIdRel X') (A ≫ partialIdRel Y') x y).mp hrel
      obtain ⟨y', hxy', hy'⟩ := (mem_comp_rel A (partialIdRel Y') x' y).mp hrel'
      rcases (mem_partialIdRel_rel X' x x').mp hx' with ⟨rfl, _⟩
      rcases (mem_partialIdRel_rel Y' y' y).mp hy' with ⟨rfl, _⟩; exact ⟨y', hy, hxy'⟩
    · obtain ⟨y, hy, hxy⟩ := h x hx
      exact ⟨y, hy, (mem_comp_rel (partialIdRel X') (A ≫ partialIdRel Y') x y).mpr
        ⟨x, (mem_partialIdRel_rel X' x x).mpr ⟨rfl, hX ⟨S.1, S.2, hx⟩⟩,
          (mem_comp_rel A (partialIdRel Y') x y).mpr
            ⟨y, hxy, (mem_partialIdRel_rel Y' y y).mpr ⟨rfl, hY ⟨T.1, T.2, hy⟩⟩⟩⟩⟩
/-- Restriction of `Xbar : Set (Set X)` to `X' : Set X` along `Subtype.val : ↥X' → X`. -/
def restrictAttrs {X : Type u} (X' : Set X) (Xbar : Set (Set X)) : Set (Set ↥X') :=
  Set.preimage Subtype.val '' Xbar
theorem restrictAttrs_def {X : Type u} (X' : Set X) (Xbar : Set (Set X)) :
    restrictAttrs X' Xbar = Set.preimage Subtype.val '' Xbar := by rfl
@[simp, grind =] theorem mem_restrictAttrs_iff {X : Type u} (X' : Set X) (Xbar : Set (Set X))
    (U : Set ↥X') : U ∈ restrictAttrs X' Xbar ↔ ∃ S ∈ Xbar, Subtype.val ⁻¹' S = U := by
  rw [restrictAttrs_def]; rfl
/-- When `⋃₀ Xbar ⊆ X'`, `U ∈ restrictAttrs X' Xbar` iff `Subtype.val '' U ∈ Xbar`. -/
theorem mem_restrictAttrs_iff_image_mem {X : Type u} {X' : Set X} {Xbar : Set (Set X)}
    (hX : ⋃₀ Xbar ⊆ X') (U : Set ↥X') :
    U ∈ restrictAttrs X' Xbar ↔ Subtype.val '' U ∈ Xbar := by
  rw [mem_restrictAttrs_iff]
  refine ⟨?_, fun hU => ⟨Subtype.val '' U, hU, Set.preimage_image_eq U Subtype.val_injective⟩⟩
  rintro ⟨S, hS, rfl⟩
  have himg : Subtype.val '' (Subtype.val ⁻¹' S : Set ↥X') = S := Set.ext fun x => by
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_left, exists_prop,
      exists_eq_right_right]
    exact ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, hX ⟨S, hS, hx⟩⟩⟩
  rwa [himg]
/-- Canonical bijection between `↥Xbar` and `↥(restrictAttrs (⋃₀ Xbar) Xbar)`. -/
def sUnionAttrEquiv {X : Type u} (Xbar : Set (Set X)) :
    ↥Xbar ≃ ↥(restrictAttrs (⋃₀ Xbar) Xbar) where
  toFun S := ⟨Subtype.val ⁻¹' S.1, by rw [mem_restrictAttrs_iff]; exact ⟨S.1, S.2, rfl⟩⟩
  invFun U := ⟨Subtype.val '' U.1, (mem_restrictAttrs_iff_image_mem Set.Subset.rfl U.1).mp U.2⟩
  left_inv S := Subtype.ext <| Set.ext fun x => by
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_left, exists_prop,
      exists_eq_right_right]
    exact ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, ⟨S.1, S.2, hx⟩⟩⟩
  right_inv U := Subtype.ext (Set.preimage_image_eq U.1 Subtype.val_injective)
@[simp] theorem sUnionAttrEquiv_coe {X : Type u} (Xbar : Set (Set X)) (S : ↥Xbar) :
    (sUnionAttrEquiv Xbar S).1 = Subtype.val ⁻¹' S.1 := by rfl
@[simp] theorem sUnionAttrEquiv_symm_coe {X : Type u} (Xbar : Set (Set X))
    (U : ↥(restrictAttrs (⋃₀ Xbar) Xbar)) :
    ((sUnionAttrEquiv Xbar).symm U).1 = Subtype.val '' U.1 := by rfl
/-- Isomorphism in `RelCat` induced by `e : α ≃ β` via `RelCat.graphFunctor`. -/
def equivToRelIso {α β : Type u} (e : α ≃ β) : ofType α ≅ ofType β :=
  RelCat.graphFunctor.mapIso
    { hom := TypeCat.ofHom e, inv := TypeCat.ofHom e.symm
      hom_inv_id := by ext x; exact e.symm_apply_apply x
      inv_hom_id := by ext y; exact e.apply_symm_apply y }
@[simp] theorem equivToRelIso_hom {α β : Type u} (e : α ≃ β) :
    (equivToRelIso e).hom = RelCat.graphFunctor.map (TypeCat.ofHom e) := by rfl
@[simp] theorem equivToRelIso_inv {α β : Type u} (e : α ≃ β) :
    (equivToRelIso e).inv = RelCat.graphFunctor.map (TypeCat.ofHom e.symm) := by rfl
theorem mem_equivToRelIso_hom_rel {α β : Type u} (e : α ≃ β) (a : α) (b : β) :
    (a, b) ∈ (equivToRelIso e).hom.rel ↔ e a = b := by rfl
theorem mem_equivToRelIso_inv_rel {α β : Type u} (e : α ≃ β) (b : β) (a : α) :
    (b, a) ∈ (equivToRelIso e).inv.rel ↔ e.symm b = a := by rfl
/-- Isomorphism identifying `ofType ↥Xbar` with `ofType ↥(restrictAttrs (⋃₀ Xbar) Xbar)`. -/
def sUnionAttrIso {X : Type u} (Xbar : Set (Set X)) :
    ofType ↥Xbar ≅ ofType ↥(restrictAttrs (⋃₀ Xbar) Xbar) := equivToRelIso (sUnionAttrEquiv Xbar)
/-- In `RelCat`, coarse-grained hom-sets from `X → Y` match those from `↥(⋃₀ Xbar) → ↥(⋃₀ Ybar)`. -/
theorem coarseGrainHomSet_eq_sUnion_restriction {X Y : Type u}
    (Xbar : Set (Set X)) (Ybar : Set (Set Y)) :
    {coarseGrainTask A Xbar Ybar | A : ofType X ⟶ ofType Y} =
      {(sUnionAttrIso Xbar).hom ≫
          coarseGrainTask A' (restrictAttrs (⋃₀ Xbar) Xbar) (restrictAttrs (⋃₀ Ybar) Ybar) ≫
          (sUnionAttrIso Ybar).inv | A' : ofType ↥(⋃₀ Xbar) ⟶ ofType ↥(⋃₀ Ybar)} := by
  have hconj (A : ofType X ⟶ ofType Y) : coarseGrainTask A Xbar Ybar = (sUnionAttrIso Xbar).hom ≫
      coarseGrainTask (mkRel {(x, y) : ↥(⋃₀ Xbar) × ↥(⋃₀ Ybar) | (x.1, y.1) ∈ A.rel})
        (restrictAttrs (⋃₀ Xbar) Xbar) (restrictAttrs (⋃₀ Ybar) Ybar) ≫ (sUnionAttrIso Ybar).inv :=
    ofType_hom_ext fun S T => by
      simp only [sUnionAttrIso, RelCat.Hom.rel_comp, mem_comp_rel_ofType, equivToRelIso_hom,
        equivToRelIso_inv, mem_graphFunctor_map_rel, mem_coarseGrainTask_rel, mkRel_rel]
      refine ⟨fun h => ⟨sUnionAttrEquiv Xbar S, rfl, sUnionAttrEquiv Ybar T,
        fun ⟨x, _⟩ hxS => let ⟨y, hyT, hxy⟩ := h x hxS; ⟨⟨y, ⟨T.1, T.2, hyT⟩⟩, hyT, hxy⟩,
        (sUnionAttrEquiv Ybar).symm_apply_apply T⟩, ?_⟩
      rintro ⟨U, rfl, V, hUV, hVT⟩ x hxS; obtain ⟨y', hy'V, hxy⟩ := hUV ⟨x, ⟨S.1, S.2, hxS⟩⟩ hxS
      have hTV : T = (sUnionAttrEquiv Ybar).symm V := hVT.symm
      exact ⟨y'.1, by rw [hTV, sUnionAttrEquiv_symm_coe]; exact ⟨y', hy'V, rfl⟩, hxy⟩
  ext R; refine ⟨by rintro ⟨A, rfl⟩; exact ⟨_, (hconj A).symm⟩, ?_⟩; rintro ⟨A', rfl⟩
  refine ⟨mkRel {(x, y) : X × Y | ∃ (hx : x ∈ ⋃₀ Xbar) (hy : y ∈ ⋃₀ Ybar),
    (⟨x, hx⟩, ⟨y, hy⟩) ∈ A'.rel}, (hconj _).trans ?_⟩
  congr 2; apply ofType_hom_ext; intro U V; simp only [mem_coarseGrainTask_rel, mkRel_rel]
  exact ⟨fun h x hx => let ⟨y, hy, _, _, hxy⟩ := h x hx; ⟨y, hy, hxy⟩,
    fun h x hx => let ⟨y, hy, hxy⟩ := h x hx; ⟨y, hy, x.2, y.2, hxy⟩⟩

/-! ### Unconditional Coarse-Graining Identities, Attribute Tensor Product, and Coherences -/
@[grind =] theorem mem_coarseGrainTask_id_rel {X : Type u} (Xbar : Set (Set X))
    (S T : ↥Xbar) : (S, T) ∈ (coarseGrainTask (𝟙 (ofType X)) Xbar Xbar).rel ↔ S.1 ⊆ T.1 := by
  simp only [mem_coarseGrainTask_rel, RelCat.Hom.rel_id, mem_id_rel_ofType]
  exact ⟨fun h x hx => let ⟨y, hy, hxy⟩ := h x hx; hxy.symm ▸ hy, fun h x hx => ⟨x, h hx, rfl⟩⟩
/-- Coarse-graining `𝟙 (ofType X)` yields `𝟙 (ofType ↥Xbar)` iff `Xbar` is an antichain. -/
theorem coarseGrainTask_id_eq_id_iff {X : Type u} (Xbar : Set (Set X)) :
    coarseGrainTask (𝟙 (ofType X)) Xbar Xbar = 𝟙 (ofType ↥Xbar) ↔ IsAttrAntichain Xbar := by
  refine ⟨fun h S hS T hT hST => ?_, fun h => ofType_hom_ext fun S T =>
    (mem_coarseGrainTask_id_rel Xbar S T).trans
      ((Iff.intro (fun hST => Subtype.ext (h S.2 T.2 hST))
        (fun hEq => hEq ▸ Set.Subset.rfl)).trans (mem_id_rel (X := ofType ↥Xbar) S T).symm)⟩
  have hmem := (mem_coarseGrainTask_id_rel Xbar ⟨S, hS⟩ ⟨T, hT⟩).mpr hST
  rw [h] at hmem; exact congrArg Subtype.val ((mem_id_rel (X := ofType ↥Xbar) _ _).mp hmem)
theorem coarseGrainTask_id_of_isAttrAntichain {X : Type u} {Xbar : Set (Set X)}
    (hX : IsAttrAntichain Xbar) : coarseGrainTask (𝟙 (ofType X)) Xbar Xbar = 𝟙 (ofType ↥Xbar) :=
  (coarseGrainTask_id_eq_id_iff Xbar).mpr hX
/-- Parallel product $\bar{X} \boxtimes \bar{Y}$ of two attribute families. -/
def attrTensor {X Y : Type u} (Xbar : Set (Set X)) (Ybar : Set (Set Y)) : Set (Set (X × Y)) :=
  Set.image2 (· ×ˢ ·) Xbar Ybar
theorem attrTensor_def {X Y : Type u} (Xbar : Set (Set X)) (Ybar : Set (Set Y)) :
    attrTensor Xbar Ybar = Set.image2 (· ×ˢ ·) Xbar Ybar := by rfl
@[simp, grind =] theorem mem_attrTensor_iff {X Y : Type u} (Xbar : Set (Set X))
    (Ybar : Set (Set Y)) (U : Set (X × Y)) :
    U ∈ attrTensor Xbar Ybar ↔ ∃ S ∈ Xbar, ∃ T ∈ Ybar, S ×ˢ T = U := by
  rw [attrTensor_def]; exact Set.mem_image2
/-- Canonical attribute antichain $\bar{1} = \{\{*\} \}$ on the monoidal unit `PUnit`. -/
def unitAttrAntichain : Set (Set PUnit.{u + 1}) := {Set.univ}
theorem unitAttrAntichain_def : unitAttrAntichain.{u} = {Set.univ} := by rfl
@[simp, grind =] theorem mem_unitAttrAntichain_iff (S : Set PUnit.{u + 1}) :
    S ∈ unitAttrAntichain.{u} ↔ S = Set.univ := by
  rw [unitAttrAntichain_def]; exact Set.mem_singleton_iff
theorem isNonemptyAttrAntichain_unitAttrAntichain :
    IsNonemptyAttrAntichain unitAttrAntichain.{u} :=
  isNonemptyAttrAntichain_singleton ⟨PUnit.unit, trivial⟩
theorem isAttrAntichain_unitAttrAntichain : IsAttrAntichain unitAttrAntichain.{u} :=
  isNonemptyAttrAntichain_unitAttrAntichain.isAttrAntichain
/-- Inclusion antichains are closed under `attrTensor`. -/
theorem IsAttrAntichain.attrTensor {X Y : Type u} {Xbar : Set (Set X)} {Ybar : Set (Set Y)}
    (hX : IsAttrAntichain Xbar) (hY : IsAttrAntichain Ybar) :
    IsAttrAntichain (attrTensor Xbar Ybar) := by
  intro U₁ hU₁ U₂ hU₂ hsub
  rcases (mem_attrTensor_iff Xbar Ybar U₁).mp hU₁ with ⟨S₁, hS₁, T₁, hT₁, rfl⟩
  rcases (mem_attrTensor_iff Xbar Ybar U₂).mp hU₂ with ⟨S₂, hS₂, T₂, hT₂, rfl⟩
  rcases S₁.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hS₂_eq := Set.mem_singleton_iff.mp (hX.eq_singleton_empty_of_empty_mem hS₁ ▸ hS₂)
    subst hS₂_eq; simp
  · rcases T₁.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · have hT₂_eq := Set.mem_singleton_iff.mp (hY.eq_singleton_empty_of_empty_mem hT₁ ▸ hT₂)
      subst hT₂_eq; simp
    · rw [hX hS₁ hS₂ (fun x hx => (pair_mem_prod.mp (hsub (pair_mem_prod.mpr ⟨hx, hy₀⟩))).1),
        hY hT₁ hT₂ (fun y hy => (pair_mem_prod.mp (hsub (pair_mem_prod.mpr ⟨hx₀, hy⟩))).2)]
/-- Nonempty-attribute antichains are closed under `attrTensor`. -/
theorem IsNonemptyAttrAntichain.attrTensor {X Y : Type u}
    {Xbar : Set (Set X)} {Ybar : Set (Set Y)}
    (hX : IsNonemptyAttrAntichain Xbar) (hY : IsNonemptyAttrAntichain Ybar) :
    IsNonemptyAttrAntichain (attrTensor Xbar Ybar) :=
  ⟨hX.isAttrAntichain.attrTensor hY.isAttrAntichain, fun _ hU => by
    rcases (mem_attrTensor_iff Xbar Ybar _).mp hU with ⟨S, hS, T, hT, rfl⟩
    exact (hX.nonempty hS).prod (hY.nonempty hT)⟩
private theorem prod_eq_prod_of_nonempty {X Y : Type u} {S₁ S₂ : Set X} {T₁ T₂ : Set Y}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hT₁ : T₁.Nonempty) (hT₂ : T₂.Nonempty)
    (h : S₁ ×ˢ T₁ = S₂ ×ˢ T₂) : S₁ = S₂ ∧ T₁ = T₂ := by
  obtain ⟨x₁, hx₁⟩ := hS₁; obtain ⟨x₂, hx₂⟩ := hS₂
  obtain ⟨y₁, hy₁⟩ := hT₁; obtain ⟨y₂, hy₂⟩ := hT₂
  refine ⟨Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_),
    Set.Subset.antisymm (fun y hy => ?_) (fun y hy => ?_)⟩
  · have hm : (x, y₁) ∈ S₁ ×ˢ T₁ := pair_mem_prod.mpr ⟨hx, hy₁⟩; rw [h] at hm; exact hm.1
  · have hm : (x, y₂) ∈ S₂ ×ˢ T₂ := pair_mem_prod.mpr ⟨hx, hy₂⟩; rw [← h] at hm; exact hm.1
  · have hm : (x₁, y) ∈ S₁ ×ˢ T₁ := pair_mem_prod.mpr ⟨hx₁, hy⟩; rw [h] at hm; exact hm.2
  · have hm : (x₂, y) ∈ S₂ ×ˢ T₂ := pair_mem_prod.mpr ⟨hx₂, hy⟩; rw [← h] at hm; exact hm.2
/-- Place `S ×ˢ T` inside `↥(attrTensor Xbar Ybar)`. -/
def mkAttrTensorElem {X Y : Type u} {Xbar : Set (Set X)} {Ybar : Set (Set Y)}
    (S : ↥Xbar) (T : ↥Ybar) : ↥(attrTensor Xbar Ybar) :=
  ⟨S.1 ×ˢ T.1, (mem_attrTensor_iff Xbar Ybar _).mpr ⟨S.1, S.2, T.1, T.2, rfl⟩⟩
@[simp] theorem mkAttrTensorElem_coe {X Y : Type u} {Xbar : Set (Set X)} {Ybar : Set (Set Y)}
    (S : ↥Xbar) (T : ↥Ybar) : (mkAttrTensorElem S T).1 = S.1 ×ˢ T.1 := by rfl
/-- Bijection `↥Xbar × ↥Ybar ≃ ↥(attrTensor Xbar Ybar)` for families of nonempty attributes. -/
noncomputable def prodSetEquivAttrTensor {X Y : Type u} {Xbar : Set (Set X)} {Ybar : Set (Set Y)}
    (hX : ∀ ⦃S : Set X⦄, S ∈ Xbar → S.Nonempty) (hY : ∀ ⦃T : Set Y⦄, T ∈ Ybar → T.Nonempty) :
    ↥Xbar × ↥Ybar ≃ ↥(attrTensor Xbar Ybar) :=
  Equiv.ofBijective (fun p => mkAttrTensorElem p.1 p.2)
    ⟨fun ⟨S₁, T₁⟩ ⟨S₂, T₂⟩ h =>
        let ⟨hS, hT⟩ := prod_eq_prod_of_nonempty (hX S₁.2) (hX S₂.2) (hY T₁.2) (hY T₂.2)
          (congrArg Subtype.val h)
        Prod.ext (Subtype.ext hS) (Subtype.ext hT),
      fun ⟨U, hU⟩ => by
        rcases (mem_attrTensor_iff Xbar Ybar U).mp hU with ⟨S, hS, T, hT, rfl⟩
        exact ⟨(⟨S, hS⟩, ⟨T, hT⟩), rfl⟩⟩
@[simp] theorem prodSetEquivAttrTensor_coe {X Y : Type u} {Xbar : Set (Set X)} {Ybar : Set (Set Y)}
    (hX : ∀ ⦃S : Set X⦄, S ∈ Xbar → S.Nonempty) (hY : ∀ ⦃T : Set Y⦄, T ∈ Ybar → T.Nonempty)
    (p : ↥Xbar × ↥Ybar) : (prodSetEquivAttrTensor hX hY p).1 = p.1.1 ×ˢ p.2.1 := by rfl
/-- Canonical bijection `PUnit ≃ ↥unitAttrAntichain` sending `* ↦ Set.univ`. -/
def punitEquivUnitAttrAntichain : PUnit.{u + 1} ≃ ↥unitAttrAntichain.{u} where
  toFun _ := ⟨Set.univ, (mem_unitAttrAntichain_iff Set.univ).mpr rfl⟩
  invFun _ := PUnit.unit
  left_inv u := Subsingleton.elim _ u
  right_inv S := Subtype.ext ((mem_unitAttrAntichain_iff S.1).mp S.2).symm
@[simp] theorem punitEquivUnitAttrAntichain_coe (u : PUnit.{u + 1}) :
    (punitEquivUnitAttrAntichain.{u} u).1 = Set.univ := by rfl
/-- Graph morphism `ofType ↥Xbar ⊗ ofType ↥Ybar ⟶ ofType ↥(attrTensor Xbar Ybar)`. -/
def attrTensorHom {X Y : Type u} (Xbar : Set (Set X)) (Ybar : Set (Set Y)) :
    ofType ↥Xbar ⊗ ofType ↥Ybar ⟶ ofType ↥(attrTensor Xbar Ybar) :=
  RelCat.graphFunctor.map (TypeCat.ofHom fun p : ↥Xbar × ↥Ybar => mkAttrTensorElem p.1 p.2)
@[simp, grind =] theorem mem_attrTensorHom_rel {X Y : Type u}
    (Xbar : Set (Set X)) (Ybar : Set (Set Y))
    (S : ↥Xbar) (T : ↥Ybar) (U : ↥(attrTensor Xbar Ybar)) :
    ((S, T), U) ∈ (attrTensorHom Xbar Ybar).rel ↔ S.1 ×ˢ T.1 = U.1 := by
  change mkAttrTensorElem S T = U ↔ S.1 ×ˢ T.1 = U.1; rw [Subtype.ext_iff, mkAttrTensorElem_coe]
/-- Isomorphism `ofType ↥Xbar ⊗ ofType ↥Ybar ≅ ofType ↥(attrTensor Xbar Ybar)` for nonempty
attributes. -/
noncomputable def attrTensorIso {X Y : Type u} {Xbar : Set (Set X)} {Ybar : Set (Set Y)}
    (hX : ∀ ⦃S : Set X⦄, S ∈ Xbar → S.Nonempty) (hY : ∀ ⦃T : Set Y⦄, T ∈ Ybar → T.Nonempty) :
    ofType ↥Xbar ⊗ ofType ↥Ybar ≅ ofType ↥(attrTensor Xbar Ybar) :=
  equivToRelIso (prodSetEquivAttrTensor hX hY)
/-- Isomorphism `𝟙_ RelCat ≅ ofType ↥unitAttrAntichain` in `RelCat`. -/
def unitAttrIso : 𝟙_ RelCat.{u} ≅ ofType ↥unitAttrAntichain.{u} :=
  equivToRelIso punitEquivUnitAttrAntichain.{u}
/-- Unconditional sequential inclusion for coarse-grained tasks. -/
theorem coarseGrainTask_comp_subset {X Y Z : Type u} (A : ofType X ⟶ ofType Y)
    (B : ofType Y ⟶ ofType Z) (Xbar : Set (Set X)) (Ybar : Set (Set Y)) (Zbar : Set (Set Z)) :
    (coarseGrainTask A Xbar Ybar ≫ coarseGrainTask B Ybar Zbar).rel ⊆
      (coarseGrainTask (A ≫ B) Xbar Zbar).rel := by
  rintro ⟨S, U⟩ h; obtain ⟨T, hST, hTU⟩ := (mem_comp_rel _ _ S U).mp h
  refine (mem_coarseGrainTask_rel (A ≫ B) Xbar Zbar S U).mpr fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := (mem_coarseGrainTask_rel A Xbar Ybar S T).mp hST x hx
  obtain ⟨z, hz, hyz⟩ := (mem_coarseGrainTask_rel B Ybar Zbar T U).mp hTU y hy
  exact ⟨z, hz, (mem_comp_rel A B x z).mpr ⟨y, hxy, hyz⟩⟩
/-- Unconditional parallel inclusion for coarse-grained tasks along `attrTensorHom`. -/
theorem coarseGrainTask_tensorHom_subset {X Y Z W : Type u}
    (A : ofType X ⟶ ofType Y) (B : ofType Z ⟶ ofType W)
    (Xbar : Set (Set X)) (Ybar : Set (Set Y)) (Zbar : Set (Set Z)) (Wbar : Set (Set W)) :
    ((coarseGrainTask A Xbar Ybar ⊗ₘ coarseGrainTask B Zbar Wbar) ≫ attrTensorHom Ybar Wbar).rel ⊆
      (attrTensorHom Xbar Zbar ≫
        coarseGrainTask (A ⊗ₘ B) (attrTensor Xbar Zbar) (attrTensor Ybar Wbar)).rel := by
  rintro ⟨⟨S, T⟩, Q⟩ h
  obtain ⟨⟨U, V⟩, hUV, hQ⟩ := (mem_comp_rel _ (attrTensorHom Ybar Wbar) (S, T) Q).mp h
  rcases (mem_tensorHom_rel _ _ S T U V).mp hUV with ⟨hSU, hTV⟩
  have hUVQ : U.1 ×ˢ V.1 = Q.1 := (mem_attrTensorHom_rel Ybar Wbar U V Q).mp hQ
  refine (mem_comp_rel (attrTensorHom Xbar Zbar) _ (S, T) Q).mpr
    ⟨mkAttrTensorElem S T, (mem_attrTensorHom_rel Xbar Zbar S T _).mpr rfl,
      (mem_coarseGrainTask_rel (X := X × Z) (Y := Y × W) (A ⊗ₘ B) _ _ _ Q).mpr ?_⟩
  rintro ⟨x, z⟩ hxz; rcases pair_mem_prod.mp hxz with ⟨hx, hz⟩
  obtain ⟨y, hy, hxy⟩ := (mem_coarseGrainTask_rel A Xbar Ybar S U).mp hSU x hx
  obtain ⟨w, hw, hzw⟩ := (mem_coarseGrainTask_rel B Zbar Wbar T V).mp hTV z hz
  exact ⟨(y, w), hUVQ ▸ pair_mem_prod.mpr ⟨hy, hw⟩, (mem_tensorHom_rel A B x z y w).mpr ⟨hxy, hzw⟩⟩
/-- For nonempty `S, T`, `S ×ˢ T ⊆ (A ⊗ₘ B).rel.preimage (U ×ˢ V)` iff both factor bounds hold. -/
theorem mem_coarseGrainTask_tensorHom_iff_of_nonempty {X Y Z W : Type u}
    (A : ofType X ⟶ ofType Y) (B : ofType Z ⟶ ofType W)
    {S : Set X} {T : Set Z} (hS : S.Nonempty) (hT : T.Nonempty) (U : Set Y) (V : Set W) :
    S ×ˢ T ⊆ (A ⊗ₘ B).rel.preimage (U ×ˢ V) ↔
      S ⊆ A.rel.preimage U ∧ T ⊆ B.rel.preimage V := by
  refine ⟨fun h => ?_, fun ⟨hSU, hTV⟩ ⟨x, z⟩ hxz => ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hS; obtain ⟨z₀, hz₀⟩ := hT
    exact ⟨fun x hx => let ⟨⟨y, w⟩, hyw, hrel⟩ := h (pair_mem_prod.mpr ⟨hx, hz₀⟩)
        ⟨y, (pair_mem_prod.mp hyw).1, ((mem_tensorHom_rel A B x z₀ y w).mp hrel).1⟩,
      fun z hz => let ⟨⟨y, w⟩, hyw, hrel⟩ := h (pair_mem_prod.mpr ⟨hx₀, hz⟩)
        ⟨w, (pair_mem_prod.mp hyw).2, ((mem_tensorHom_rel A B x₀ z y w).mp hrel).2⟩⟩
  · rcases pair_mem_prod.mp hxz with ⟨hx, hz⟩
    obtain ⟨y, hy, hxy⟩ := hSU hx; obtain ⟨w, hw, hzw⟩ := hTV hz
    exact ⟨(y, w), pair_mem_prod.mpr ⟨hy, hw⟩, (mem_tensorHom_rel A B x z y w).mpr ⟨hxy, hzw⟩⟩
/-- On nonempty attribute families, `coarseGrainTask (A ⊗ₘ B)` conjugates the tensor product. -/
theorem coarseGrainTask_tensorHom_eq {X Y Z W : Type u}
    (A : ofType X ⟶ ofType Y) (B : ofType Z ⟶ ofType W)
    {Xbar : Set (Set X)} {Ybar : Set (Set Y)} {Zbar : Set (Set Z)} {Wbar : Set (Set W)}
    (hX : ∀ ⦃S : Set X⦄, S ∈ Xbar → S.Nonempty) (hY : ∀ ⦃U : Set Y⦄, U ∈ Ybar → U.Nonempty)
    (hZ : ∀ ⦃T : Set Z⦄, T ∈ Zbar → T.Nonempty) (hW : ∀ ⦃V : Set W⦄, V ∈ Wbar → V.Nonempty) :
    coarseGrainTask (X := X × Z) (Y := Y × W) (A ⊗ₘ B) (attrTensor Xbar Zbar)
        (attrTensor Ybar Wbar) =
      (attrTensorIso hX hZ).inv ≫
        (coarseGrainTask A Xbar Ybar ⊗ₘ coarseGrainTask B Zbar Wbar) ≫
        (attrTensorIso hY hW).hom := by
  apply ofType_hom_ext; intro P Q
  obtain ⟨⟨S, T⟩, rfl⟩ := (prodSetEquivAttrTensor hX hZ).surjective P
  obtain ⟨⟨U, V⟩, rfl⟩ := (prodSetEquivAttrTensor hY hW).surjective Q
  refine (mem_coarseGrainTask_rel_iff_preimage (X := X × Z) (Y := Y × W) (A ⊗ₘ B)
    (attrTensor Xbar Zbar) (attrTensor Ybar Wbar)
    (prodSetEquivAttrTensor hX hZ (S, T)) (prodSetEquivAttrTensor hY hW (U, V))).trans
    ((mem_coarseGrainTask_tensorHom_iff_of_nonempty A B (hX S.2) (hZ T.2) U.1 V.1).trans ?_)
  rw [← mem_coarseGrainTask_rel_iff_preimage, ← mem_coarseGrainTask_rel_iff_preimage]
  refine ⟨fun h => (mem_comp_rel (attrTensorIso hX hZ).inv _ _ _).mpr
    ⟨(S, T), (prodSetEquivAttrTensor hX hZ).symm_apply_apply (S, T),
      (mem_comp_rel _ (attrTensorIso hY hW).hom (S, T) _).mpr
        ⟨(U, V), (mem_tensorHom_rel _ _ S T U V).mpr h, rfl⟩⟩, fun h => ?_⟩
  obtain ⟨⟨S', T'⟩, hST, hrest⟩ := (mem_comp_rel (attrTensorIso hX hZ).inv _ _ _).mp h
  obtain ⟨⟨U', V'⟩, hUV, hEq⟩ := (mem_comp_rel _ (attrTensorIso hY hW).hom (S', T') _).mp hrest
  cases ((prodSetEquivAttrTensor hX hZ).symm_apply_apply (S, T)).symm.trans hST
  cases (prodSetEquivAttrTensor hY hW).injective hEq
  exact (mem_tensorHom_rel _ _ S T U V).mp hUV
/-- Coarse-graining `RelCat.graphFunctor.map f` into an antichain `Ybar` is the graph of `f ''`. -/
theorem coarseGrainTask_graphFunctor_map_of_image_mem {X Y : Type u} (f : X → Y)
    {Xbar : Set (Set X)} {Ybar : Set (Set Y)}
    (hf : ∀ ⦃S : Set X⦄, S ∈ Xbar → f '' S ∈ Ybar) (hY : IsAttrAntichain Ybar) :
    coarseGrainTask (RelCat.graphFunctor.map (TypeCat.ofHom f)) Xbar Ybar =
      RelCat.graphFunctor.map (TypeCat.ofHom fun S : ↥Xbar => ⟨f '' S.1, hf S.2⟩) := by
  apply ofType_hom_ext; intro S T; rw [mem_coarseGrainTask_rel, mem_graphFunctor_map_rel]
  have himg : (∀ x ∈ S.1, ∃ y ∈ T.1, (x, y) ∈ (RelCat.graphFunctor.map (TypeCat.ofHom f)).rel) ↔
      f '' S.1 ⊆ T.1 := by
    simp only [mem_graphFunctor_map_rel, exists_eq_right', Set.image_subset_iff]; rfl
  rw [himg, Subtype.ext_iff]
  exact ⟨fun hsub => hY (hf S.2) T.2 hsub, fun hEq => hEq ▸ Set.Subset.rfl⟩
private theorem equivToRelIso_trans {α β γ : Type u} (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (equivToRelIso e₁).hom ≫ (equivToRelIso e₂).hom = (equivToRelIso (e₁.trans e₂)).hom :=
  (RelCat.graphFunctor.map_comp (TypeCat.ofHom e₁) (TypeCat.ofHom e₂)).symm
private theorem equivToRelIso_comp₃ {α β γ δ : Type u} (e₁ : α ≃ β) (e₂ : β ≃ γ) (e₃ : γ ≃ δ) :
    (equivToRelIso e₁).hom ≫ (equivToRelIso e₂).hom ≫ (equivToRelIso e₃).hom =
      (equivToRelIso ((e₁.trans e₂).trans e₃)).hom :=
  (congrArg (_ ≫ ·) (equivToRelIso_trans e₂ e₃)).trans (equivToRelIso_trans e₁ _)
private theorem equivToRelIso_comp₅ {α β γ δ ε ζ : Type u}
    (e₁ : α ≃ β) (e₂ : β ≃ γ) (e₃ : γ ≃ δ) (e₄ : δ ≃ ε) (e₅ : ε ≃ ζ) :
    (equivToRelIso e₁).hom ≫ (equivToRelIso e₂).hom ≫ (equivToRelIso e₃).hom ≫
        (equivToRelIso e₄).hom ≫ (equivToRelIso e₅).hom =
      (equivToRelIso ((((e₁.trans e₂).trans e₃).trans e₄).trans e₅)).hom :=
  (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (equivToRelIso_comp₃ e₃ e₄ e₅))).trans
    (equivToRelIso_comp₃ e₁ e₂ _)
private theorem whiskerLeft_equivToRelIso (X : Type u) {α β : Type u} (e : α ≃ β) :
    ofType X ◁ (equivToRelIso e).hom = (equivToRelIso ((Equiv.refl X).prodCongr e)).hom := by
  change ofType X ◁ RelCat.graphFunctor.map (TypeCat.ofHom e) =
    RelCat.graphFunctor.map (TypeCat.ofHom ((Equiv.refl X).prodCongr e))
  rw [← id_tensorHom, ← RelCat.graphFunctor.map_id, ← graphFunctor_map_tensorHom]; rfl
private theorem whiskerRight_equivToRelIso {α β : Type u} (e : α ≃ β) (Z : Type u) :
    (equivToRelIso e).hom ▷ ofType Z = (equivToRelIso (e.prodCongr (Equiv.refl Z))).hom := by
  change RelCat.graphFunctor.map (TypeCat.ofHom e) ▷ ofType Z =
    RelCat.graphFunctor.map (TypeCat.ofHom (e.prodCongr (Equiv.refl Z)))
  rw [← tensorHom_id, ← RelCat.graphFunctor.map_id, ← graphFunctor_map_tensorHom]; rfl
private theorem coarseGrainTask_equiv_eq {X Y : Type u} (f : X → Y)
    {Xbar : Set (Set X)} {Ybar : Set (Set Y)} (hY : IsAttrAntichain Ybar)
    (E : ↥Xbar ≃ ↥Ybar) (hE : ∀ P : ↥Xbar, (E P).1 = f '' P.1) :
    coarseGrainTask (RelCat.graphFunctor.map (TypeCat.ofHom f)) Xbar Ybar =
      (equivToRelIso E).hom :=
  (coarseGrainTask_graphFunctor_map_of_image_mem f (fun S hS => hE ⟨S, hS⟩ ▸ (E ⟨S, hS⟩).2)
    hY).trans (congrArg (fun k => RelCat.graphFunctor.map (TypeCat.ofHom k))
      (funext fun P => Subtype.ext (hE P).symm))
/-- Exact symmetry coarse-graining formula on nonempty attribute antichains. -/
theorem coarseGrainTask_braiding_hom {X Y : Type u} {Xbar : Set (Set X)} {Ybar : Set (Set Y)}
    (hX : IsNonemptyAttrAntichain Xbar) (hY : IsNonemptyAttrAntichain Ybar) :
    coarseGrainTask (X := X × Y) (Y := Y × X) (β_ (ofType X) (ofType Y)).hom
        (attrTensor Xbar Ybar) (attrTensor Ybar Xbar) =
      (attrTensorIso hX.nonempty hY.nonempty).inv ≫ (β_ (ofType ↥Xbar) (ofType ↥Ybar)).hom ≫
        (attrTensorIso hY.nonempty hX.nonempty).hom := by
  refine (coarseGrainTask_equiv_eq Prod.swap (hY.attrTensor hX).isAttrAntichain _ fun P => ?_).trans
    (equivToRelIso_comp₃ (prodSetEquivAttrTensor hX.nonempty hY.nonempty).symm
      (Equiv.prodComm ↥Xbar ↥Ybar) (prodSetEquivAttrTensor hY.nonempty hX.nonempty)).symm
  obtain ⟨⟨S, T⟩, rfl⟩ := (prodSetEquivAttrTensor hX.nonempty hY.nonempty).surjective P
  simp [Set.image_swap_prod]
/-- Exact inverse symmetry coarse-graining formula on nonempty attribute antichains. -/
theorem coarseGrainTask_braiding_inv {X Y : Type u} {Xbar : Set (Set X)} {Ybar : Set (Set Y)}
    (hX : IsNonemptyAttrAntichain Xbar) (hY : IsNonemptyAttrAntichain Ybar) :
    coarseGrainTask (X := Y × X) (Y := X × Y) (β_ (ofType X) (ofType Y)).inv
        (attrTensor Ybar Xbar) (attrTensor Xbar Ybar) =
      (attrTensorIso hY.nonempty hX.nonempty).inv ≫ (β_ (ofType ↥Xbar) (ofType ↥Ybar)).inv ≫
        (attrTensorIso hX.nonempty hY.nonempty).hom := by
  simp only [braiding_inv_eq_braiding_hom]; exact coarseGrainTask_braiding_hom hY hX
/-- Exact forward associator coarse-graining formula on nonempty attribute antichains. -/
theorem coarseGrainTask_associator_hom {X Y Z : Type u}
    {Xbar : Set (Set X)} {Ybar : Set (Set Y)} {Zbar : Set (Set Z)}
    (hX : IsNonemptyAttrAntichain Xbar) (hY : IsNonemptyAttrAntichain Ybar)
    (hZ : IsNonemptyAttrAntichain Zbar) :
    coarseGrainTask (X := (X × Y) × Z) (Y := X × (Y × Z))
        (α_ (ofType X) (ofType Y) (ofType Z)).hom
        (attrTensor (attrTensor Xbar Ybar) Zbar) (attrTensor Xbar (attrTensor Ybar Zbar)) =
      (attrTensorIso (hX.attrTensor hY).nonempty hZ.nonempty).inv ≫
        ((attrTensorIso hX.nonempty hY.nonempty).inv ▷ ofType ↥Zbar) ≫
        (α_ (ofType ↥Xbar) (ofType ↥Ybar) (ofType ↥Zbar)).hom ≫
        (ofType ↥Xbar ◁ (attrTensorIso hY.nonempty hZ.nonempty).hom) ≫
        (attrTensorIso hX.nonempty (hY.attrTensor hZ).nonempty).hom := by
  let eXY := prodSetEquivAttrTensor hX.nonempty hY.nonempty
  let eYZ := prodSetEquivAttrTensor hY.nonempty hZ.nonempty
  let eXY_Z := prodSetEquivAttrTensor (hX.attrTensor hY).nonempty hZ.nonempty
  let eX_YZ := prodSetEquivAttrTensor hX.nonempty (hY.attrTensor hZ).nonempty
  refine (coarseGrainTask_equiv_eq (Equiv.prodAssoc X Y Z)
    (hX.attrTensor (hY.attrTensor hZ)).isAttrAntichain _ fun P => ?_).trans
    ((equivToRelIso_comp₅ eXY_Z.symm (eXY.symm.prodCongr (Equiv.refl ↥Zbar))
      (Equiv.prodAssoc ↥Xbar ↥Ybar ↥Zbar) ((Equiv.refl ↥Xbar).prodCongr eYZ) eX_YZ).symm.trans
      (congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·) (whiskerRight_equivToRelIso eXY.symm ↥Zbar).symm
        (congrArg (_ ≫ ·) (congrArg (· ≫ _) (whiskerLeft_equivToRelIso ↥Xbar eYZ).symm)))))
  obtain ⟨⟨PQ, U⟩, rfl⟩ := eXY_Z.surjective P; obtain ⟨⟨S, T⟩, rfl⟩ := eXY.surjective PQ
  dsimp only [eXY_Z, eX_YZ, eXY, eYZ]
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
    Equiv.symm_apply_apply, Equiv.prodAssoc_apply, prodSetEquivAttrTensor_coe]
  ext ⟨x, y, z⟩; simp [Set.mem_image, Prod.exists, and_assoc]
/-- Exact inverse associator coarse-graining formula on nonempty attribute antichains. -/
theorem coarseGrainTask_associator_inv {X Y Z : Type u}
    {Xbar : Set (Set X)} {Ybar : Set (Set Y)} {Zbar : Set (Set Z)}
    (hX : IsNonemptyAttrAntichain Xbar) (hY : IsNonemptyAttrAntichain Ybar)
    (hZ : IsNonemptyAttrAntichain Zbar) :
    coarseGrainTask (X := X × (Y × Z)) (Y := (X × Y) × Z)
        (α_ (ofType X) (ofType Y) (ofType Z)).inv
        (attrTensor Xbar (attrTensor Ybar Zbar)) (attrTensor (attrTensor Xbar Ybar) Zbar) =
      (attrTensorIso hX.nonempty (hY.attrTensor hZ).nonempty).inv ≫
        (ofType ↥Xbar ◁ (attrTensorIso hY.nonempty hZ.nonempty).inv) ≫
        (α_ (ofType ↥Xbar) (ofType ↥Ybar) (ofType ↥Zbar)).inv ≫
        ((attrTensorIso hX.nonempty hY.nonempty).hom ▷ ofType ↥Zbar) ≫
        (attrTensorIso (hX.attrTensor hY).nonempty hZ.nonempty).hom := by
  let eXY := prodSetEquivAttrTensor hX.nonempty hY.nonempty
  let eYZ := prodSetEquivAttrTensor hY.nonempty hZ.nonempty
  let eXY_Z := prodSetEquivAttrTensor (hX.attrTensor hY).nonempty hZ.nonempty
  let eX_YZ := prodSetEquivAttrTensor hX.nonempty (hY.attrTensor hZ).nonempty
  refine (coarseGrainTask_equiv_eq (Equiv.prodAssoc X Y Z).symm
    ((hX.attrTensor hY).attrTensor hZ).isAttrAntichain _ fun P => ?_).trans
    ((equivToRelIso_comp₅ eX_YZ.symm ((Equiv.refl ↥Xbar).prodCongr eYZ.symm)
      (Equiv.prodAssoc ↥Xbar ↥Ybar ↥Zbar).symm (eXY.prodCongr (Equiv.refl ↥Zbar))
      eXY_Z).symm.trans
      (congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·) (whiskerLeft_equivToRelIso ↥Xbar eYZ.symm).symm
        (congrArg (_ ≫ ·) (congrArg (· ≫ _) (whiskerRight_equivToRelIso eXY ↥Zbar).symm)))))
  obtain ⟨⟨S, TU⟩, rfl⟩ := eX_YZ.surjective P; obtain ⟨⟨T, U⟩, rfl⟩ := eYZ.surjective TU
  dsimp only [eXY_Z, eX_YZ, eXY, eYZ]
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
    Equiv.symm_apply_apply, Equiv.prodAssoc_symm_apply, prodSetEquivAttrTensor_coe]
  ext ⟨⟨x, y⟩, z⟩; simp [Set.mem_image, Prod.exists, and_assoc]
/-- Exact left unitor forward coarse-graining formula on a nonempty attribute antichain. -/
theorem coarseGrainTask_leftUnitor_hom {X : Type u} {Xbar : Set (Set X)}
    (hX : IsNonemptyAttrAntichain Xbar) :
    coarseGrainTask (X := PUnit.{u + 1} × X) (Y := X) (λ_ (ofType X)).hom
        (attrTensor unitAttrAntichain Xbar) Xbar =
      (attrTensorIso isNonemptyAttrAntichain_unitAttrAntichain.nonempty hX.nonempty).inv ≫
        (unitAttrIso.inv ▷ ofType ↥Xbar) ≫ (λ_ (ofType ↥Xbar)).hom := by
  let e1X := prodSetEquivAttrTensor isNonemptyAttrAntichain_unitAttrAntichain.nonempty hX.nonempty
  refine (coarseGrainTask_equiv_eq (Prod.snd : PUnit.{u + 1} × X → X)
    hX.isAttrAntichain _ fun P => ?_).trans
    ((equivToRelIso_comp₃ e1X.symm (punitEquivUnitAttrAntichain.symm.prodCongr (Equiv.refl ↥Xbar))
      (Equiv.punitProd ↥Xbar)).symm.trans
      (congrArg (_ ≫ ·) (congrArg (· ≫ _)
        (whiskerRight_equivToRelIso punitEquivUnitAttrAntichain.symm ↥Xbar).symm)))
  obtain ⟨⟨U, S⟩, rfl⟩ := e1X.surjective P; dsimp only [Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]; change S.1 = Prod.snd '' (U.1 ×ˢ S.1)
  rw [(mem_unitAttrAntichain_iff U.1).mp U.2]
  exact (Set.snd_image_prod ⟨PUnit.unit, Set.mem_univ _⟩ S.1).symm
/-- Exact left unitor inverse coarse-graining formula on a nonempty attribute antichain. -/
theorem coarseGrainTask_leftUnitor_inv {X : Type u} {Xbar : Set (Set X)}
    (hX : IsNonemptyAttrAntichain Xbar) :
    coarseGrainTask (X := X) (Y := PUnit.{u + 1} × X) (λ_ (ofType X)).inv
        Xbar (attrTensor unitAttrAntichain Xbar) =
      (λ_ (ofType ↥Xbar)).inv ≫ (unitAttrIso.hom ▷ ofType ↥Xbar) ≫
        (attrTensorIso isNonemptyAttrAntichain_unitAttrAntichain.nonempty hX.nonempty).hom := by
  let e1X := prodSetEquivAttrTensor isNonemptyAttrAntichain_unitAttrAntichain.nonempty hX.nonempty
  refine (coarseGrainTask_equiv_eq (fun x : X => (PUnit.unit, x))
    (isAttrAntichain_unitAttrAntichain.attrTensor hX.isAttrAntichain) _ fun S => ?_).trans
    ((equivToRelIso_comp₃ (Equiv.punitProd ↥Xbar).symm
      (punitEquivUnitAttrAntichain.prodCongr (Equiv.refl ↥Xbar)) e1X).symm.trans
      (congrArg (_ ≫ ·) (congrArg (· ≫ _)
        (whiskerRight_equivToRelIso punitEquivUnitAttrAntichain ↥Xbar).symm)))
  dsimp only [e1X]; ext ⟨u, x⟩; cases Subsingleton.elim u PUnit.unit; simp
/-- Exact right unitor forward coarse-graining formula on a nonempty attribute antichain. -/
theorem coarseGrainTask_rightUnitor_hom {X : Type u} {Xbar : Set (Set X)}
    (hX : IsNonemptyAttrAntichain Xbar) :
    coarseGrainTask (X := X × PUnit.{u + 1}) (Y := X) (ρ_ (ofType X)).hom
        (attrTensor Xbar unitAttrAntichain) Xbar =
      (attrTensorIso hX.nonempty isNonemptyAttrAntichain_unitAttrAntichain.nonempty).inv ≫
        (ofType ↥Xbar ◁ unitAttrIso.inv) ≫ (ρ_ (ofType ↥Xbar)).hom := by
  let eX1 := prodSetEquivAttrTensor hX.nonempty isNonemptyAttrAntichain_unitAttrAntichain.nonempty
  refine (coarseGrainTask_equiv_eq (Prod.fst : X × PUnit.{u + 1} → X)
    hX.isAttrAntichain _ fun P => ?_).trans
    ((equivToRelIso_comp₃ eX1.symm ((Equiv.refl ↥Xbar).prodCongr punitEquivUnitAttrAntichain.symm)
      (Equiv.prodPUnit ↥Xbar)).symm.trans
      (congrArg (_ ≫ ·) (congrArg (· ≫ _)
        (whiskerLeft_equivToRelIso ↥Xbar punitEquivUnitAttrAntichain.symm).symm)))
  obtain ⟨⟨S, U⟩, rfl⟩ := eX1.surjective P; dsimp only [Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]; change S.1 = Prod.fst '' (S.1 ×ˢ U.1)
  rw [(mem_unitAttrAntichain_iff U.1).mp U.2]
  exact (Set.fst_image_prod S.1 ⟨PUnit.unit, Set.mem_univ _⟩).symm
/-- Exact right unitor inverse coarse-graining formula on a nonempty attribute antichain. -/
theorem coarseGrainTask_rightUnitor_inv {X : Type u} {Xbar : Set (Set X)}
    (hX : IsNonemptyAttrAntichain Xbar) :
    coarseGrainTask (X := X) (Y := X × PUnit.{u + 1}) (ρ_ (ofType X)).inv
        Xbar (attrTensor Xbar unitAttrAntichain) =
      (ρ_ (ofType ↥Xbar)).inv ≫ (ofType ↥Xbar ◁ unitAttrIso.hom) ≫
        (attrTensorIso hX.nonempty isNonemptyAttrAntichain_unitAttrAntichain.nonempty).hom := by
  let eX1 := prodSetEquivAttrTensor hX.nonempty isNonemptyAttrAntichain_unitAttrAntichain.nonempty
  refine (coarseGrainTask_equiv_eq (fun x : X => (x, PUnit.unit))
    (hX.isAttrAntichain.attrTensor isAttrAntichain_unitAttrAntichain) _ fun S => ?_).trans
    ((equivToRelIso_comp₃ (Equiv.prodPUnit ↥Xbar).symm
      ((Equiv.refl ↥Xbar).prodCongr punitEquivUnitAttrAntichain) eX1).symm.trans
      (congrArg (_ ≫ ·) (congrArg (· ≫ _)
        (whiskerLeft_equivToRelIso ↥Xbar punitEquivUnitAttrAntichain).symm)))
  dsimp only [eX1]; ext ⟨x, u⟩; cases Subsingleton.elim u PUnit.unit; simp

/-! ### The Symmetric Monoidal Category `CoarseGrainedCat D` -/
/-- Coarse-grained object over `D`, bundling `carrier` and a nonempty-attribute antichain. -/
structure CoarseObj (D : RelSubSMC.{u}) where
  /-- The underlying substrate object in `D.objProp.FullSubcategory`. -/
  carrier : D.objProp.FullSubcategory
  /-- The observable family of attributes on `asType carrier.obj`. -/
  attrs : Set (Set (asType carrier.obj))
  /-- Nonempty-attribute antichain requirement on `attrs`. -/
  antichain : IsNonemptyAttrAntichain attrs
namespace CoarseObj
theorem isAttrAntichain {D : RelSubSMC.{u}} (U : CoarseObj D) : IsAttrAntichain U.attrs :=
  U.antichain.isAttrAntichain
theorem nonempty {D : RelSubSMC.{u}} (U : CoarseObj D) ⦃S : Set (asType U.carrier.obj)⦄
    (hS : S ∈ U.attrs) : S.Nonempty := U.antichain.nonempty hS
end CoarseObj
/-- Single-step coarse-grained task over `D`. -/
def IsSingleStepCoarseHom (D : RelSubSMC.{u}) (U V : CoarseObj D)
    (R : ofType ↥U.attrs ⟶ ofType ↥V.attrs) : Prop :=
  ∃ f : U.carrier ⟶ V.carrier, D.homProp f ∧
    R = coarseGrainTask (X := asType U.carrier.obj) (Y := asType V.carrier.obj)
      f.hom U.attrs V.attrs
theorem isSingleStepCoarseHom_def (D : RelSubSMC.{u}) (U V : CoarseObj D)
    (R : ofType ↥U.attrs ⟶ ofType ↥V.attrs) :
    IsSingleStepCoarseHom D U V R ↔ ∃ f : U.carrier ⟶ V.carrier, D.homProp f ∧
      R = coarseGrainTask (X := asType U.carrier.obj) (Y := asType V.carrier.obj)
        f.hom U.attrs V.attrs := Iff.rfl
theorem IsSingleStepCoarseHom.id (D : RelSubSMC.{u}) (U : CoarseObj D) :
    IsSingleStepCoarseHom D U U (𝟙 (ofType ↥U.attrs)) :=
  ⟨𝟙 U.carrier, D.homProp.id_mem U.carrier,
    (coarseGrainTask_id_of_isAttrAntichain U.isAttrAntichain).symm⟩
/-- Over `conceivableTasksSubSMC`, relations between pairwise disjoint nonempty antichains are
single-step. -/
theorem isSingleStepCoarseHom_conceivableTasks_of_pairwise_disjoint
    {U W : CoarseObj conceivableTasksSubSMC.{u}}
    (hU : U.attrs.Pairwise Disjoint) (hW : W.attrs.Pairwise Disjoint)
    (R : ofType ↥U.attrs ⟶ ofType ↥W.attrs) :
    IsSingleStepCoarseHom conceivableTasksSubSMC U W R := by
  let C : ofType (asType U.carrier.obj) ⟶ ofType (asType W.carrier.obj) :=
    mkRel {(x, z) | ∃ S : ↥U.attrs, x ∈ S.1 ∧ ∃ Q : ↥W.attrs, z ∈ Q.1 ∧ (S, Q) ∈ R.rel}
  refine ⟨ObjectProperty.homMk C, conceivableTasksSubSMC_homProp _, ofType_hom_ext fun S Q =>
    ⟨fun hSQ => (mem_coarseGrainTask_rel C U.attrs W.attrs S Q).mpr fun x hxS => ?_, fun h => ?_⟩⟩
  · obtain ⟨z₀, hz₀⟩ := W.nonempty Q.2
    exact ⟨z₀, hz₀, by simp only [C, mkRel_rel]; exact ⟨S, hxS, Q, hz₀, hSQ⟩⟩
  · obtain ⟨x₀, hx₀⟩ := U.nonempty S.2
    obtain ⟨z₀, hz₀Q, hrel⟩ := (mem_coarseGrainTask_rel C U.attrs W.attrs S Q).mp h x₀ hx₀
    simp only [C, mkRel_rel] at hrel; obtain ⟨S', hx₀S', Q', hz₀Q', hS'Q'⟩ := hrel
    have hSS' : S = S' := Subtype.ext <| by
      by_contra hne; exact Set.disjoint_left.mp (hU S.2 S'.2 hne) hx₀ hx₀S'
    have hQQ' : Q = Q' := Subtype.ext <| by
      by_contra hne; exact Set.disjoint_left.mp (hW Q.2 Q'.2 hne) hz₀Q hz₀Q'
    exact hSS' ▸ hQQ' ▸ hS'Q'
/-- Single-step composition closure in `conceivableTasksSubSMC` for pairwise disjoint `U, W`. -/
theorem IsSingleStepCoarseHom.comp_conceivableTasks_of_pairwise_disjoint
    {U V W : CoarseObj conceivableTasksSubSMC.{u}}
    (hU : U.attrs.Pairwise Disjoint) (hW : W.attrs.Pairwise Disjoint)
    (R₁ : ofType ↥U.attrs ⟶ ofType ↥V.attrs) (R₂ : ofType ↥V.attrs ⟶ ofType ↥W.attrs) :
    IsSingleStepCoarseHom conceivableTasksSubSMC U W (R₁ ≫ R₂) :=
  isSingleStepCoarseHom_conceivableTasks_of_pairwise_disjoint hU hW (R₁ ≫ R₂)
/-- Morphisms in `CoarseGrainedCat D`: composition closure of `IsSingleStepCoarseHom D`. -/
inductive IsCoarseHom (D : RelSubSMC.{u}) :
    ∀ (U V : CoarseObj D), (ofType ↥U.attrs ⟶ ofType ↥V.attrs) → Prop
  | single {U V : CoarseObj D} {R : ofType ↥U.attrs ⟶ ofType ↥V.attrs} :
      IsSingleStepCoarseHom D U V R → IsCoarseHom D U V R
  | comp {U V W : CoarseObj D} {R₁ : ofType ↥U.attrs ⟶ ofType ↥V.attrs}
      {R₂ : ofType ↥V.attrs ⟶ ofType ↥W.attrs} :
      IsCoarseHom D U V R₁ → IsCoarseHom D V W R₂ → IsCoarseHom D U W (R₁ ≫ R₂)
theorem IsCoarseHom.id (D : RelSubSMC.{u}) (U : CoarseObj D) :
    IsCoarseHom D U U (𝟙 (ofType ↥U.attrs)) := .single (IsSingleStepCoarseHom.id D U)
/-- On pairwise disjoint nonempty antichains in `conceivableTasksSubSMC`, `IsCoarseHom` is
single-step. -/
theorem isCoarseHom_conceivableTasks_iff_singleStep_of_pairwise_disjoint
    {U W : CoarseObj conceivableTasksSubSMC.{u}}
    (hU : U.attrs.Pairwise Disjoint) (hW : W.attrs.Pairwise Disjoint)
    (R : ofType ↥U.attrs ⟶ ofType ↥W.attrs) :
    IsCoarseHom conceivableTasksSubSMC U W R ↔ IsSingleStepCoarseHom conceivableTasksSubSMC U W R :=
  ⟨fun _ => isSingleStepCoarseHom_conceivableTasks_of_pairwise_disjoint hU hW R, .single⟩
/-- Parallel product of two coarse-grained objects over `D`. -/
@[expose] def coarseTensorObj {D : RelSubSMC.{u}} (U V : CoarseObj D) : CoarseObj D :=
  ⟨U.carrier ⊗ V.carrier, attrTensor U.attrs V.attrs, U.antichain.attrTensor V.antichain⟩
/-- Monoidal unit object in the coarse-grained category over `D`. -/
@[expose] def coarseTensorUnit (D : RelSubSMC.{u}) : CoarseObj D :=
  ⟨𝟙_ D.objProp.FullSubcategory, unitAttrAntichain, isNonemptyAttrAntichain_unitAttrAntichain⟩
/-- Parallel composition of relations between attribute families of `CoarseObj D`. -/
noncomputable def coarseTensorRel {D : RelSubSMC.{u}} {U₁ V₁ U₂ V₂ : CoarseObj D}
    (R₁ : ofType ↥U₁.attrs ⟶ ofType ↥V₁.attrs) (R₂ : ofType ↥U₂.attrs ⟶ ofType ↥V₂.attrs) :
    ofType ↥(coarseTensorObj U₁ U₂).attrs ⟶ ofType ↥(coarseTensorObj V₁ V₂).attrs :=
  (attrTensorIso U₁.nonempty U₂.nonempty).inv ≫ (R₁ ⊗ₘ R₂) ≫
    (attrTensorIso V₁.nonempty V₂.nonempty).hom
/-- On single-step coarse-grained tasks, `coarseTensorRel` matches coarse-graining `f ⊗ₘ g`. -/
theorem coarseTensorRel_coarseGrainTask {D : RelSubSMC.{u}} {U₁ V₁ U₂ V₂ : CoarseObj D}
    (f : U₁.carrier ⟶ V₁.carrier) (g : U₂.carrier ⟶ V₂.carrier) :
    coarseTensorRel
        (coarseGrainTask (X := asType U₁.carrier.obj) (Y := asType V₁.carrier.obj)
          f.hom U₁.attrs V₁.attrs)
        (coarseGrainTask (X := asType U₂.carrier.obj) (Y := asType V₂.carrier.obj)
          g.hom U₂.attrs V₂.attrs) =
      coarseGrainTask (X := asType U₁.carrier.obj × asType U₂.carrier.obj)
        (Y := asType V₁.carrier.obj × asType V₂.carrier.obj)
        (f ⊗ₘ g).hom (coarseTensorObj U₁ U₂).attrs (coarseTensorObj V₁ V₂).attrs :=
  (coarseGrainTask_tensorHom_eq f.hom g.hom U₁.nonempty V₁.nonempty U₂.nonempty V₂.nonempty).symm
@[simp] theorem coarseTensorRel_id {D : RelSubSMC.{u}} (U₁ U₂ : CoarseObj D) :
    coarseTensorRel (𝟙 (ofType ↥U₁.attrs)) (𝟙 (ofType ↥U₂.attrs)) =
      𝟙 (ofType ↥(coarseTensorObj U₁ U₂).attrs) :=
  (congrArg _ (congrArg (· ≫ _)
    ((tensorHom_id (𝟙 (ofType ↥U₁.attrs)) (ofType ↥U₂.attrs)).trans
      (id_whiskerRight (ofType ↥U₁.attrs) (ofType ↥U₂.attrs))))).trans
    ((congrArg _ (Category.id_comp _)).trans (Iso.inv_hom_id _))
theorem coarseTensorRel_comp {D : RelSubSMC.{u}} {U₁ V₁ W₁ U₂ V₂ W₂ : CoarseObj D}
    (R₁ : ofType ↥U₁.attrs ⟶ ofType ↥V₁.attrs) (S₁ : ofType ↥V₁.attrs ⟶ ofType ↥W₁.attrs)
    (R₂ : ofType ↥U₂.attrs ⟶ ofType ↥V₂.attrs) (S₂ : ofType ↥V₂.attrs ⟶ ofType ↥W₂.attrs) :
    coarseTensorRel (R₁ ≫ S₁) (R₂ ≫ S₂) = coarseTensorRel R₁ R₂ ≫ coarseTensorRel S₁ S₂ :=
  (congrArg ((attrTensorIso U₁.nonempty U₂.nonempty).inv ≫ ·)
    ((congrArg (· ≫ (attrTensorIso W₁.nonempty W₂.nonempty).hom)
      (tensorHom_comp_tensorHom R₁ R₂ S₁ S₂).symm).trans
      ((Category.assoc _ _ _).trans (congrArg ((R₁ ⊗ₘ R₂) ≫ ·)
        (Iso.hom_inv_id_assoc (attrTensorIso V₁.nonempty V₂.nonempty) _).symm)))).trans
    ((Category.assoc _ _ _).symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Category.assoc _ _ _))))
theorem IsCoarseHom.whiskerRight_rel {D : RelSubSMC.{u}} {U₁ V₁ : CoarseObj D}
    {R₁ : ofType ↥U₁.attrs ⟶ ofType ↥V₁.attrs} (h₁ : IsCoarseHom D U₁ V₁ R₁) (U₂ : CoarseObj D) :
    IsCoarseHom D (coarseTensorObj U₁ U₂) (coarseTensorObj V₁ U₂)
      (coarseTensorRel R₁ (𝟙 (ofType ↥U₂.attrs))) := by
  induction h₁ with
  | single hs =>
    obtain ⟨f, hf, rfl⟩ := hs; rw [← coarseGrainTask_id_of_isAttrAntichain U₂.isAttrAntichain]
    exact (coarseTensorRel_coarseGrainTask f (𝟙 U₂.carrier)) ▸ .single ⟨f ⊗ₘ 𝟙 U₂.carrier,
      D.homProp.tensorHom_mem f (𝟙 U₂.carrier) hf (D.homProp.id_mem U₂.carrier), rfl⟩
  | @comp _ _ _ R S _ _ ih₁ ih₂ =>
    have hc := coarseTensorRel_comp R S (𝟙 (ofType ↥U₂.attrs)) (𝟙 _); rw [Category.comp_id] at hc
    exact hc ▸ ih₁.comp ih₂
theorem IsCoarseHom.whiskerLeft_rel {D : RelSubSMC.{u}} (U₁ : CoarseObj D)
    {U₂ V₂ : CoarseObj D} {R₂ : ofType ↥U₂.attrs ⟶ ofType ↥V₂.attrs}
    (h₂ : IsCoarseHom D U₂ V₂ R₂) :
    IsCoarseHom D (coarseTensorObj U₁ U₂) (coarseTensorObj U₁ V₂)
      (coarseTensorRel (𝟙 (ofType ↥U₁.attrs)) R₂) := by
  induction h₂ with
  | single hs =>
    obtain ⟨g, hg, rfl⟩ := hs; rw [← coarseGrainTask_id_of_isAttrAntichain U₁.isAttrAntichain]
    exact (coarseTensorRel_coarseGrainTask (𝟙 U₁.carrier) g) ▸ .single ⟨𝟙 U₁.carrier ⊗ₘ g,
      D.homProp.tensorHom_mem (𝟙 U₁.carrier) g (D.homProp.id_mem U₁.carrier) hg, rfl⟩
  | @comp _ _ _ R S _ _ ih₁ ih₂ =>
    have hc := coarseTensorRel_comp (𝟙 (ofType ↥U₁.attrs)) (𝟙 _) R S; rw [Category.comp_id] at hc
    exact hc ▸ ih₁.comp ih₂
/-- `IsCoarseHom D` is closed under parallel composition `coarseTensorRel`. -/
theorem IsCoarseHom.tensorHom_rel {D : RelSubSMC.{u}} {U₁ V₁ U₂ V₂ : CoarseObj D}
    {R₁ : ofType ↥U₁.attrs ⟶ ofType ↥V₁.attrs} {R₂ : ofType ↥U₂.attrs ⟶ ofType ↥V₂.attrs}
    (h₁ : IsCoarseHom D U₁ V₁ R₁) (h₂ : IsCoarseHom D U₂ V₂ R₂) :
    IsCoarseHom D (coarseTensorObj U₁ U₂) (coarseTensorObj V₁ V₂) (coarseTensorRel R₁ R₂) := by
  have hEq : coarseTensorRel R₁ R₂ =
      coarseTensorRel R₁ (𝟙 (ofType ↥U₂.attrs)) ≫ coarseTensorRel (𝟙 (ofType ↥V₁.attrs)) R₂ := by
    rw [← coarseTensorRel_comp, Category.comp_id, Category.id_comp]
  exact hEq ▸ (h₁.whiskerRight_rel U₂).comp (h₂.whiskerLeft_rel V₁)
/-- The symmetric monoidal category of coarse-grained tasks associated to `D : RelSubSMC.{u}`. -/
abbrev CoarseGrainedCat (D : RelSubSMC.{u}) : Type (u + 1) := CoarseObj D
namespace CoarseGrainedCat
/-- Category structure on `CoarseGrainedCat D` with relational identity and composition. -/
instance instCategory (D : RelSubSMC.{u}) : Category.{u} (CoarseGrainedCat D) where
  Hom U V := { R : ofType ↥U.attrs ⟶ ofType ↥V.attrs // IsCoarseHom D U V R }
  id U := ⟨𝟙 (ofType ↥U.attrs), by exact IsCoarseHom.id D U⟩
  comp f g := ⟨f.1 ≫ g.1, by exact f.2.comp g.2⟩
  id_comp f := by exact Subtype.ext (Category.id_comp f.1)
  comp_id f := by exact Subtype.ext (Category.comp_id f.1)
  assoc f g h := by exact Subtype.ext (Category.assoc f.1 g.1 h.1)
@[ext] theorem hom_ext {D : RelSubSMC.{u}} {U V : CoarseGrainedCat D} {f g : U ⟶ V}
    (h : f.1 = g.1) : f = g := Subtype.ext h
@[simp] theorem id_val {D : RelSubSMC.{u}} (U : CoarseGrainedCat D) :
    (𝟙 U : U ⟶ U).1 = 𝟙 (ofType ↥U.attrs) := by rfl
@[simp] theorem comp_val {D : RelSubSMC.{u}} {U V W : CoarseGrainedCat D}
    (f : U ⟶ V) (g : V ⟶ W) : (f ≫ g).1 = f.1 ≫ g.1 := by rfl
/-- Construct a single-step morphism in `CoarseGrainedCat D` from a morphism `f` in `D`. -/
@[expose] def singleHom {D : RelSubSMC.{u}} {U V : CoarseGrainedCat D}
    (f : U.carrier ⟶ V.carrier) (hf : D.homProp f) : U ⟶ V :=
  ⟨coarseGrainTask (X := asType U.carrier.obj) (Y := asType V.carrier.obj) f.hom U.attrs V.attrs,
    by exact .single ⟨f, hf, rfl⟩⟩
@[simp] theorem singleHom_val {D : RelSubSMC.{u}} {U V : CoarseGrainedCat D}
    (f : U.carrier ⟶ V.carrier) (hf : D.homProp f) : (singleHom f hf).1 =
      coarseGrainTask (X := asType U.carrier.obj) (Y := asType V.carrier.obj)
        f.hom U.attrs V.attrs := by rfl
end CoarseGrainedCat
/-- Faithful forgetful functor `CoarseGrainedCat D ⥤ RelCat.{u}` (`U ↦ ofType ↥U.attrs`). -/
@[expose] def forgetCoarseToRel (D : RelSubSMC.{u}) : CoarseGrainedCat D ⥤ RelCat.{u} where
  obj U := ofType ↥U.attrs
  map f := f.1
@[simp] theorem forgetCoarseToRel_obj (D : RelSubSMC.{u}) (U : CoarseGrainedCat D) :
    (forgetCoarseToRel D).obj U = ofType ↥U.attrs := by rfl
@[simp] theorem forgetCoarseToRel_map (D : RelSubSMC.{u}) {U V : CoarseGrainedCat D}
    (f : U ⟶ V) : (forgetCoarseToRel D).map f = f.1 := by rfl
/-- The forgetful functor `forgetCoarseToRel D : CoarseGrainedCat D ⥤ RelCat.{u}` is faithful. -/
instance instFaithfulForgetCoarseToRel (D : RelSubSMC.{u}) : (forgetCoarseToRel D).Faithful where
  map_injective h := Subtype.ext h
/-- Associator isomorphism in `CoarseGrainedCat D`. -/
@[expose] noncomputable def coarseAssociator {D : RelSubSMC.{u}} (U V W : CoarseGrainedCat D) :
    coarseTensorObj (coarseTensorObj U V) W ≅ coarseTensorObj U (coarseTensorObj V W) where
  hom := CoarseGrainedCat.singleHom (α_ U.carrier V.carrier W.carrier).hom
    (by exact D.homBraided.associator_hom_mem U.carrier V.carrier W.carrier)
  inv := CoarseGrainedCat.singleHom (α_ U.carrier V.carrier W.carrier).inv
    (by exact D.homBraided.associator_inv_mem U.carrier V.carrier W.carrier)
  hom_inv_id := CoarseGrainedCat.hom_ext <|
    (congrArg₂ (· ≫ ·) (coarseGrainTask_associator_hom U.antichain V.antichain W.antichain)
      (coarseGrainTask_associator_inv U.antichain V.antichain W.antichain)).trans
      (by simp [← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc]; rfl)
  inv_hom_id := CoarseGrainedCat.hom_ext <|
    (congrArg₂ (· ≫ ·) (coarseGrainTask_associator_inv U.antichain V.antichain W.antichain)
      (coarseGrainTask_associator_hom U.antichain V.antichain W.antichain)).trans
      (by simp [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]; rfl)
/-- Left unitor isomorphism in `CoarseGrainedCat D`. -/
@[expose] noncomputable def coarseLeftUnitor {D : RelSubSMC.{u}} (U : CoarseGrainedCat D) :
    coarseTensorObj (coarseTensorUnit D) U ≅ U where
  hom := CoarseGrainedCat.singleHom (λ_ U.carrier).hom
    (by exact D.homBraided.leftUnitor_hom_mem U.carrier)
  inv := CoarseGrainedCat.singleHom (λ_ U.carrier).inv
    (by exact D.homBraided.leftUnitor_inv_mem U.carrier)
  hom_inv_id := CoarseGrainedCat.hom_ext <|
    (congrArg₂ (· ≫ ·) (coarseGrainTask_leftUnitor_hom U.antichain)
      (coarseGrainTask_leftUnitor_inv U.antichain)).trans
      (by simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
        Iso.inv_hom_id, id_whiskerRight, Category.id_comp]; rfl)
  inv_hom_id := CoarseGrainedCat.hom_ext <|
    (congrArg₂ (· ≫ ·) (coarseGrainTask_leftUnitor_inv U.antichain)
      (coarseGrainTask_leftUnitor_hom U.antichain)).trans
      (by simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
        Iso.hom_inv_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]; rfl)
/-- Right unitor isomorphism in `CoarseGrainedCat D`. -/
@[expose] noncomputable def coarseRightUnitor {D : RelSubSMC.{u}} (U : CoarseGrainedCat D) :
    coarseTensorObj U (coarseTensorUnit D) ≅ U where
  hom := CoarseGrainedCat.singleHom (ρ_ U.carrier).hom
    (by exact D.homBraided.rightUnitor_hom_mem U.carrier)
  inv := CoarseGrainedCat.singleHom (ρ_ U.carrier).inv
    (by exact D.homBraided.rightUnitor_inv_mem U.carrier)
  hom_inv_id := CoarseGrainedCat.hom_ext <|
    (congrArg₂ (· ≫ ·) (coarseGrainTask_rightUnitor_hom U.antichain)
      (coarseGrainTask_rightUnitor_inv U.antichain)).trans
      (by simp only [Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc,
        Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]; rfl)
  inv_hom_id := CoarseGrainedCat.hom_ext <|
    (congrArg₂ (· ≫ ·) (coarseGrainTask_rightUnitor_inv U.antichain)
      (coarseGrainTask_rightUnitor_hom U.antichain)).trans
      (by simp only [Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc,
        Iso.hom_inv_id, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]; rfl)
/-- Monoidal category data on `CoarseGrainedCat D` induced by `coarseTensorObj` and unitors. -/
noncomputable instance instMonoidalCategoryStructCoarseGrainedCat (D : RelSubSMC.{u}) :
    MonoidalCategoryStruct (CoarseGrainedCat D) where
  tensorObj U V := coarseTensorObj U V
  whiskerLeft U _ _ f := ⟨coarseTensorRel (𝟙 (ofType ↥U.attrs)) f.1, by exact f.2.whiskerLeft_rel U⟩
  whiskerRight f V := ⟨coarseTensorRel f.1 (𝟙 (ofType ↥V.attrs)), by exact f.2.whiskerRight_rel V⟩
  tensorHom f g := ⟨coarseTensorRel f.1 g.1, by exact f.2.tensorHom_rel g.2⟩
  tensorUnit := coarseTensorUnit D
  associator := coarseAssociator
  leftUnitor := coarseLeftUnitor
  rightUnitor := coarseRightUnitor
@[simp] theorem coarseTensorHom_val {D : RelSubSMC.{u}} {U₁ V₁ U₂ V₂ : CoarseGrainedCat D}
    (f : U₁ ⟶ V₁) (g : U₂ ⟶ V₂) : (f ⊗ₘ g).1 = coarseTensorRel f.1 g.1 := by rfl
/-- Parallel composition of single-step morphisms in `CoarseGrainedCat D` arises from `f ⊗ₘ g`. -/
theorem singleHom_tensorHom {D : RelSubSMC.{u}} {U₁ V₁ U₂ V₂ : CoarseGrainedCat D}
    (f : U₁.carrier ⟶ V₁.carrier) (hf : D.homProp f)
    (g : U₂.carrier ⟶ V₂.carrier) (hg : D.homProp g) :
    CoarseGrainedCat.singleHom f hf ⊗ₘ CoarseGrainedCat.singleHom g hg =
      CoarseGrainedCat.singleHom (f ⊗ₘ g) (D.homProp.tensorHom_mem f g hf hg) :=
  CoarseGrainedCat.hom_ext (coarseTensorRel_coarseGrainTask f g)
/-- Unit isomorphism for `forgetCoarseToRel D`. -/
def forgetCoarseUnitIso (D : RelSubSMC.{u}) :
    𝟙_ RelCat.{u} ≅ (forgetCoarseToRel D).obj (𝟙_ (CoarseGrainedCat D)) := unitAttrIso
/-- Tensorator isomorphism for `forgetCoarseToRel D`. -/
noncomputable def forgetCoarseTensorIso (D : RelSubSMC.{u}) (U V : CoarseGrainedCat D) :
    (forgetCoarseToRel D).obj U ⊗ (forgetCoarseToRel D).obj V ≅
      (forgetCoarseToRel D).obj (U ⊗ V) := attrTensorIso U.nonempty V.nonempty
/-- Inducing data transporting the monoidal laws from `RelCat.{u}` to `CoarseGrainedCat D`. -/
noncomputable def coarseInducingData (D : RelSubSMC.{u}) :
    Monoidal.InducingFunctorData (forgetCoarseToRel D) where
  μIso := forgetCoarseTensorIso D
  whiskerLeft_eq U _ _ f := by
    change coarseTensorRel (𝟙 (ofType ↥U.attrs)) f.1 = _
    dsimp only [coarseTensorRel, forgetCoarseTensorIso, forgetCoarseToRel_obj,
      forgetCoarseToRel_map, Iso.symm_hom]; rw [id_tensorHom]; rfl
  whiskerRight_eq f V := by
    change coarseTensorRel f.1 (𝟙 (ofType ↥V.attrs)) = _
    dsimp only [coarseTensorRel, forgetCoarseTensorIso, forgetCoarseToRel_obj,
      forgetCoarseToRel_map, Iso.symm_hom]; rw [tensorHom_id]; rfl
  tensorHom_eq _ _ := rfl
  εIso := forgetCoarseUnitIso D
  associator_eq U V W := (coarseGrainTask_associator_hom U.antichain V.antichain W.antichain).trans
    (by simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
      id_tensorHom, Category.assoc]; rfl)
  leftUnitor_eq U := (coarseGrainTask_leftUnitor_hom U.antichain).trans
    (by simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
      Category.assoc]; rfl)
  rightUnitor_eq U := (coarseGrainTask_rightUnitor_hom U.antichain).trans
    (by simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom,
      Category.assoc]; rfl)
/-- Monoidal category structure on `CoarseGrainedCat D`. -/
noncomputable instance instMonoidalCategoryCoarseGrainedCat (D : RelSubSMC.{u}) :
    MonoidalCategory (CoarseGrainedCat D) :=
  Monoidal.induced (forgetCoarseToRel D) (coarseInducingData D)
/-- Strong monoidal structure on `forgetCoarseToRel D : CoarseGrainedCat D ⥤ RelCat.{u}`. -/
noncomputable instance instMonoidalForgetCoarseToRel (D : RelSubSMC.{u}) :
    (forgetCoarseToRel D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := forgetCoarseUnitIso D, μIso := forgetCoarseTensorIso D
      μIso_hom_natural_left := fun f V => by
        have h := (coarseInducingData D).whiskerRight_eq f V
        dsimp only [coarseInducingData] at h; rw [h, Iso.hom_inv_id_assoc]
      μIso_hom_natural_right := fun U f => by
        have h := (coarseInducingData D).whiskerLeft_eq U f
        dsimp only [coarseInducingData] at h; rw [h, Iso.hom_inv_id_assoc]
      associativity := fun U V W => by
        have h := (coarseInducingData D).associator_eq U V W; dsimp only [coarseInducingData] at h
        rw [h]; simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
          id_tensorHom, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
          Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
      left_unitality := fun U => by
        have h := (coarseInducingData D).leftUnitor_eq U; dsimp only [coarseInducingData] at h
        rw [h]; simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
          Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
          id_whiskerRight, Category.id_comp]
      right_unitality := fun U => by
        have h := (coarseInducingData D).rightUnitor_eq U; dsimp only [coarseInducingData] at h
        rw [h]; simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom,
          Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
          whiskerLeft_id, Category.id_comp] }
@[simp] theorem forgetCoarseToRel_ε (D : RelSubSMC.{u}) :
    Functor.LaxMonoidal.ε (forgetCoarseToRel D) = unitAttrIso.hom := by rfl
@[simp] theorem forgetCoarseToRel_η (D : RelSubSMC.{u}) :
    Functor.OplaxMonoidal.η (forgetCoarseToRel D) = unitAttrIso.inv := by rfl
@[simp] theorem forgetCoarseToRel_μ (D : RelSubSMC.{u}) (U V : CoarseGrainedCat D) :
    Functor.LaxMonoidal.μ (forgetCoarseToRel D) U V =
      (attrTensorIso U.nonempty V.nonempty).hom := by rfl
@[simp] theorem forgetCoarseToRel_δ (D : RelSubSMC.{u}) (U V : CoarseGrainedCat D) :
    Functor.OplaxMonoidal.δ (forgetCoarseToRel D) U V =
      (attrTensorIso U.nonempty V.nonempty).inv := by rfl
/-- Symmetry braiding isomorphism in `CoarseGrainedCat D`. -/
@[expose] noncomputable def coarseBraiding {D : RelSubSMC.{u}} (U V : CoarseGrainedCat D) :
    U ⊗ V ≅ V ⊗ U where
  hom := CoarseGrainedCat.singleHom (β_ U.carrier V.carrier).hom
    (by exact D.homBraided.braiding_hom_mem U.carrier V.carrier)
  inv := CoarseGrainedCat.singleHom (β_ U.carrier V.carrier).inv
    (by exact D.homBraided.braiding_inv_mem U.carrier V.carrier)
  hom_inv_id := CoarseGrainedCat.hom_ext <|
    (congrArg₂ (· ≫ ·) (coarseGrainTask_braiding_hom U.antichain V.antichain)
      (coarseGrainTask_braiding_inv U.antichain V.antichain)).trans (by simp; rfl)
  inv_hom_id := CoarseGrainedCat.hom_ext <|
    (congrArg₂ (· ≫ ·) (coarseGrainTask_braiding_inv U.antichain V.antichain)
      (coarseGrainTask_braiding_hom U.antichain V.antichain)).trans (by simp; rfl)
theorem forgetCoarseToRel_braiding_compat (D : RelSubSMC.{u}) (U V : CoarseGrainedCat D) :
    Functor.LaxMonoidal.μ (forgetCoarseToRel D) U V ≫
        (forgetCoarseToRel D).map (coarseBraiding U V).hom =
      (β_ ((forgetCoarseToRel D).obj U) ((forgetCoarseToRel D).obj V)).hom ≫
        Functor.LaxMonoidal.μ (forgetCoarseToRel D) V U :=
  (congrArg _ (coarseGrainTask_braiding_hom U.antichain V.antichain)).trans
    (Iso.hom_inv_id_assoc (attrTensorIso U.nonempty V.nonempty) _)
/-- Braided monoidal category structure on `CoarseGrainedCat D`. -/
noncomputable instance instBraidedCategoryCoarseGrainedCat (D : RelSubSMC.{u}) :
    BraidedCategory (CoarseGrainedCat D) :=
  BraidedCategory.ofFaithful (forgetCoarseToRel D) coarseBraiding
    (by exact forgetCoarseToRel_braiding_compat D)
@[simp] theorem coarseBraiding_hom_val {D : RelSubSMC.{u}} (U V : CoarseGrainedCat D) :
    (β_ U V).hom.1 = coarseGrainTask (X := asType U.carrier.obj × asType V.carrier.obj)
      (Y := asType V.carrier.obj × asType U.carrier.obj) (β_ U.carrier V.carrier).hom.hom
      (attrTensor U.attrs V.attrs) (attrTensor V.attrs U.attrs) := by rfl
/-- Braided (symmetric) monoidal functor structure on `forgetCoarseToRel D`. -/
noncomputable instance instBraidedForgetCoarseToRel (D : RelSubSMC.{u}) :
    (forgetCoarseToRel D).Braided where
  braided U V := forgetCoarseToRel_braiding_compat D U V
/-- Symmetric monoidal category structure on `CoarseGrainedCat D`. -/
noncomputable instance instSymmetricCategoryCoarseGrainedCat (D : RelSubSMC.{u}) :
    SymmetricCategory (CoarseGrainedCat D) :=
  SymmetricCategory.ofFaithful (forgetCoarseToRel D)

/-! ### Singleton Embedding `D.Cat ⥤ CoarseGrainedCat D` and Forgetful Comparison -/

/-- The family `{{x} | x : X}` of singleton attributes on `X`. -/
def singletonAntichain (X : Type u) : Set (Set X) := Set.range fun x : X => ({x} : Set X)
theorem singletonAntichain_def (X : Type u) :
    singletonAntichain X = Set.range fun x : X => ({x} : Set X) := by rfl
@[simp, grind =] theorem mem_singletonAntichain_iff {X : Type u} {S : Set X} :
    S ∈ singletonAntichain X ↔ ∃ x : X, {x} = S := by rw [singletonAntichain_def]; rfl
/-- Construct `{x}` inside `↥(singletonAntichain X)`. -/
def mkSingletonAttr {X : Type u} (x : X) : ↥(singletonAntichain X) :=
  ⟨{x}, mem_singletonAntichain_iff.mpr ⟨x, rfl⟩⟩
@[simp] theorem mkSingletonAttr_coe {X : Type u} (x : X) : (mkSingletonAttr x).1 = {x} := by rfl
theorem isAttrAntichain_singletonAntichain (X : Type u) :
    IsAttrAntichain (singletonAntichain X) := by
  intro S hS T hT hsub; rcases mem_singletonAntichain_iff.mp hS with ⟨x, rfl⟩
  rcases mem_singletonAntichain_iff.mp hT with ⟨y, rfl⟩
  rw [Set.singleton_subset_iff, Set.mem_singleton_iff] at hsub; rw [hsub]
/-- `singletonAntichain X` is an antichain of nonempty attributes on `X`. -/
theorem isNonemptyAttrAntichain_singletonAntichain (X : Type u) :
    IsNonemptyAttrAntichain (singletonAntichain X) :=
  ⟨isAttrAntichain_singletonAntichain X, fun _ hS => by
    rcases mem_singletonAntichain_iff.mp hS with ⟨x, rfl⟩; exact Set.singleton_nonempty x⟩
/-- Sending `x : X` to `{x}` in `↥(singletonAntichain X)` is injective. -/
theorem singletonAntichain_injective (X : Type u) :
    Function.Injective (mkSingletonAttr (X := X)) :=
  fun _ _ h => Set.singleton_injective (congrArg Subtype.val h)
/-- Canonical bijection `X ≃ ↥(singletonAntichain X)` sending `x ↦ {x}`. -/
noncomputable def singletonAttrEquiv (X : Type u) : X ≃ ↥(singletonAntichain X) :=
  Equiv.ofBijective mkSingletonAttr ⟨singletonAntichain_injective X, fun ⟨S, hS⟩ => by
    rcases mem_singletonAntichain_iff.mp hS with ⟨x, rfl⟩; exact ⟨x, rfl⟩⟩
@[simp] theorem singletonAttrEquiv_coe {X : Type u} (x : X) :
    (singletonAttrEquiv X x).1 = {x} := by rfl
@[simp] theorem singletonAttrEquiv_symm_mk {X : Type u} (x : X) :
    (singletonAttrEquiv X).symm (mkSingletonAttr x) = x :=
  (singletonAttrEquiv X).symm_apply_apply x
/-- Parallel product of singleton attribute families equals `singletonAntichain (X × Y)`. -/
theorem attrTensor_singletonAntichain (X Y : Type u) :
    attrTensor (singletonAntichain X) (singletonAntichain Y) = singletonAntichain (X × Y) := by
  ext U; simp only [mem_attrTensor_iff, mem_singletonAntichain_iff]
  exact ⟨by
      rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
      exact ⟨(x, y), Set.singleton_prod_singleton.symm⟩,
    by rintro ⟨⟨x, y⟩, rfl⟩; exact ⟨{x}, ⟨x, rfl⟩, {y}, ⟨y, rfl⟩, Set.singleton_prod_singleton⟩⟩
/-- The singleton attribute family on `PUnit` coincides with `unitAttrAntichain`. -/
theorem singletonAntichain_punit : singletonAntichain PUnit.{u + 1} = unitAttrAntichain.{u} := by
  ext S; simp only [mem_singletonAntichain_iff, mem_unitAttrAntichain_iff]
  exact ⟨by rintro ⟨u, rfl⟩; ext v
            exact ⟨fun _ => trivial, fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim v u)⟩,
    by rintro rfl; exact ⟨PUnit.unit, Set.ext fun v =>
      ⟨fun _ => trivial, fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim v PUnit.unit)⟩⟩⟩
/-- On `singletonAntichain`, `coarseGrainTask A` relates `{x}` to `{y}` iff `(x, y) ∈ A.rel`. -/
@[grind =] theorem mem_coarseGrainTask_singletonAntichain {X Y : Type u}
    (A : ofType X ⟶ ofType Y) (x : X) (y : Y) :
    (mkSingletonAttr x, mkSingletonAttr y) ∈
      (coarseGrainTask A (singletonAntichain X) (singletonAntichain Y)).rel ↔
      (x, y) ∈ A.rel := by simp [mem_coarseGrainTask_rel]
/-- Coarse-graining commutes strictly with sequential composition on singleton antichains. -/
theorem coarseGrainTask_comp_singletonAntichain {X Y Z : Type u}
    (A : ofType X ⟶ ofType Y) (B : ofType Y ⟶ ofType Z) :
    coarseGrainTask (A ≫ B) (singletonAntichain X) (singletonAntichain Z) =
      coarseGrainTask A (singletonAntichain X) (singletonAntichain Y) ≫
        coarseGrainTask B (singletonAntichain Y) (singletonAntichain Z) := by
  apply ofType_hom_ext; intro S U
  obtain ⟨x, rfl⟩ : ∃ x, mkSingletonAttr x = S := (singletonAttrEquiv X).surjective S
  obtain ⟨z, rfl⟩ : ∃ z, mkSingletonAttr z = U := (singletonAttrEquiv Z).surjective U
  rw [mem_coarseGrainTask_singletonAntichain]; refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, hxy, hyz⟩ := (mem_comp_rel A B x z).mp h
    exact (mem_comp_rel _ _ _ _).mpr ⟨mkSingletonAttr y,
      (mem_coarseGrainTask_singletonAntichain A x y).mpr hxy,
      (mem_coarseGrainTask_singletonAntichain B y z).mpr hyz⟩
  · obtain ⟨T, hxy, hyz⟩ := (mem_comp_rel _ _ _ _).mp h
    obtain ⟨y, rfl⟩ : ∃ y, mkSingletonAttr y = T := (singletonAttrEquiv Y).surjective T
    exact (mem_comp_rel A B x z).mpr ⟨y, (mem_coarseGrainTask_singletonAntichain A x y).mp hxy,
      (mem_coarseGrainTask_singletonAntichain B y z).mp hyz⟩
/-- Singleton-attribute embedding `D.Cat ⥤ CoarseGrainedCat D`. -/
@[expose] def singletonEmbedding (D : RelSubSMC.{u}) : D.Cat ⥤ CoarseGrainedCat D where
  obj X := ⟨X.obj, singletonAntichain (asType X.obj.obj),
    isNonemptyAttrAntichain_singletonAntichain (asType X.obj.obj)⟩
  map f := CoarseGrainedCat.singleHom f.hom f.2
  map_id X := by
    exact CoarseGrainedCat.hom_ext <|
      coarseGrainTask_id_of_isAttrAntichain (isAttrAntichain_singletonAntichain (asType X.obj.obj))
  map_comp f g := by
    exact CoarseGrainedCat.hom_ext <|
      coarseGrainTask_comp_singletonAntichain (X := asType _) (Y := asType _) (Z := asType _)
        f.hom.hom g.hom.hom
/-- `singletonEmbedding D` is injective on objects. -/
theorem singletonEmbedding_obj_injective (D : RelSubSMC.{u}) :
    Function.Injective (singletonEmbedding D).obj := by
  intro X Y h; have hobj : X.obj = Y.obj := congrArg CoarseObj.carrier h
  cases X; cases Y; cases hobj; rfl
/-- `singletonEmbedding D` is a faithful functor. -/
instance instFaithfulSingletonEmbedding (D : RelSubSMC.{u}) : (singletonEmbedding D).Faithful where
  map_injective {X Y} {f g} h := by
    have hrel := congrArg Subtype.val h
    refine D.inclusion.map_injective (hom_ext fun x y => ?_)
    have hf := mem_coarseGrainTask_singletonAntichain
      (X := asType X.obj.obj) (Y := asType Y.obj.obj) f.hom.hom x y
    have hg := mem_coarseGrainTask_singletonAntichain
      (X := asType X.obj.obj) (Y := asType Y.obj.obj) g.hom.hom x y
    exact hf.symm.trans
      ((congrArg (fun R => (mkSingletonAttr x, mkSingletonAttr y) ∈ R.rel) hrel).to_iff.trans hg)
/-- Strict preservation of the monoidal unit on objects by `singletonEmbedding D`. -/
theorem singletonEmbedding_obj_unit (D : RelSubSMC.{u}) :
    (singletonEmbedding D).obj (𝟙_ D.Cat) = 𝟙_ (CoarseGrainedCat D) := by
  change CoarseObj.mk (𝟙_ D.objProp.FullSubcategory) (singletonAntichain PUnit.{u + 1}) _ =
    CoarseObj.mk (𝟙_ D.objProp.FullSubcategory) unitAttrAntichain.{u} _
  congr 1; exact singletonAntichain_punit
/-- Strict preservation of tensor products on objects by `singletonEmbedding D`. -/
theorem singletonEmbedding_obj_tensor (D : RelSubSMC.{u}) (X Y : D.Cat) :
    (singletonEmbedding D).obj (X ⊗ Y) =
      (singletonEmbedding D).obj X ⊗ (singletonEmbedding D).obj Y := by
  change CoarseObj.mk (X.obj ⊗ Y.obj)
      (singletonAntichain (asType X.obj.obj × asType Y.obj.obj)) _ =
    CoarseObj.mk (X.obj ⊗ Y.obj) (attrTensor (singletonAntichain (asType X.obj.obj))
      (singletonAntichain (asType Y.obj.obj))) _
  congr 1; exact (attrTensor_singletonAntichain (asType X.obj.obj) (asType Y.obj.obj)).symm
private theorem whiskerRight_eqToHom_eq {C : Type*} [Category* C] [MonoidalCategory C]
    {X Y : C} (p : X = Y) (Z : C) : eqToHom p ▷ Z = eqToHom (congrArg (· ⊗ Z) p) := by cases p; simp
private theorem whiskerLeft_eqToHom_eq {C : Type*} [Category* C] [MonoidalCategory C]
    (X : C) {Y Z : C} (p : Y = Z) : X ◁ eqToHom p = eqToHom (congrArg (X ⊗ ·) p) := by cases p; simp
private theorem coarseGrainTask_conj_eqToHom {X Y : Type u} (A : ofType X ⟶ ofType Y)
    {s₁ s₂ : Set (Set X)} {t₁ t₂ : Set (Set Y)} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (hDom : ofType ↥s₁ = ofType ↥s₂) (hCod : ofType ↥t₁ = ofType ↥t₂) :
    coarseGrainTask A s₁ t₁ ≫ eqToHom hCod = eqToHom hDom ≫ coarseGrainTask A s₂ t₂ := by
  cases hs; cases ht; cases hDom; cases hCod; simp
/-- Strong monoidal structure on `singletonEmbedding D`. -/
noncomputable instance instMonoidalSingletonEmbedding (D : RelSubSMC.{u}) :
    (singletonEmbedding D).Monoidal :=
  let F := singletonEmbedding D
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso (singletonEmbedding_obj_unit D).symm
      μIso := fun X Y => eqToIso (singletonEmbedding_obj_tensor D X Y).symm
      μIso_hom_natural_left := fun {X Y} f Z => by
        apply (forgetCoarseToRel D).map_injective
        simp only [Functor.map_comp, eqToIso.hom, eqToHom_map]
        refine (congrArg (· ≫ _) ?_).trans (coarseGrainTask_conj_eqToHom _
          (attrTensor_singletonAntichain _ _) (attrTensor_singletonAntichain _ _) _ _)
        exact (congrArg (coarseTensorRel (U₁ := F.obj X) (V₁ := F.obj Y) (U₂ := F.obj Z)
            (V₂ := F.obj Z) (F.map f).1) (coarseGrainTask_id_of_isAttrAntichain
            (isAttrAntichain_singletonAntichain (asType Z.obj.obj))).symm).trans
          ((coarseTensorRel_coarseGrainTask (U₁ := F.obj X) (V₁ := F.obj Y) (U₂ := F.obj Z)
            (V₂ := F.obj Z) f.hom (𝟙 Z.obj)).trans
            (congrArg (fun k => coarseGrainTask (X := asType X.obj.obj × asType Z.obj.obj)
              (Y := asType Y.obj.obj × asType Z.obj.obj) k _ _) (tensorHom_id f.hom.hom _)))
      μIso_hom_natural_right := fun {X Y} Z f => by
        apply (forgetCoarseToRel D).map_injective
        simp only [Functor.map_comp, eqToIso.hom, eqToHom_map]
        refine (congrArg (· ≫ _) ?_).trans (coarseGrainTask_conj_eqToHom _
          (attrTensor_singletonAntichain _ _) (attrTensor_singletonAntichain _ _) _ _)
        exact (congrArg (fun k => coarseTensorRel (U₁ := F.obj Z) (V₁ := F.obj Z) (U₂ := F.obj X)
            (V₂ := F.obj Y) k (F.map f).1) (coarseGrainTask_id_of_isAttrAntichain
            (isAttrAntichain_singletonAntichain (asType Z.obj.obj))).symm).trans
          ((coarseTensorRel_coarseGrainTask (U₁ := F.obj Z) (V₁ := F.obj Z) (U₂ := F.obj X)
            (V₂ := F.obj Y) (𝟙 Z.obj) f.hom).trans
            (congrArg (fun k => coarseGrainTask (X := asType Z.obj.obj × asType X.obj.obj)
              (Y := asType Z.obj.obj × asType Y.obj.obj) k _ _) (id_tensorHom _ f.hom.hom)))
      associativity := fun X Y Z => by
        apply (forgetCoarseToRel D).map_injective
        simp only [eqToIso.hom, whiskerRight_eqToHom_eq, whiskerLeft_eqToHom_eq,
          eqToHom_trans_assoc, eqToHom_trans, Functor.map_comp, eqToHom_map]
        exact (coarseGrainTask_conj_eqToHom
          (X := (asType X.obj.obj × asType Y.obj.obj) × asType Z.obj.obj)
          (Y := asType X.obj.obj × (asType Y.obj.obj × asType Z.obj.obj))
          (α_ (ofType (asType X.obj.obj)) (ofType (asType Y.obj.obj))
            (ofType (asType Z.obj.obj))).hom
          ((congrArg (attrTensor · _) (attrTensor_singletonAntichain _ _)).trans
            (attrTensor_singletonAntichain _ _))
          ((congrArg (attrTensor _) (attrTensor_singletonAntichain _ _)).trans
            (attrTensor_singletonAntichain _ _)) _ _).symm
      left_unitality := fun X => by
        apply (forgetCoarseToRel D).map_injective
        simp only [eqToIso.hom, whiskerRight_eqToHom_eq, eqToHom_trans_assoc, Functor.map_comp,
          eqToHom_map]
        exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (eqToHom_refl _ rfl).symm).trans
          (coarseGrainTask_conj_eqToHom (X := PUnit.{u + 1} × asType X.obj.obj)
            (Y := asType X.obj.obj) (λ_ (ofType (asType X.obj.obj))).hom
            ((congrArg (attrTensor · _) singletonAntichain_punit.symm).trans
              (attrTensor_singletonAntichain _ _)) rfl _ rfl))
      right_unitality := fun X => by
        apply (forgetCoarseToRel D).map_injective
        simp only [eqToIso.hom, whiskerLeft_eqToHom_eq, eqToHom_trans_assoc, Functor.map_comp,
          eqToHom_map]
        exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (eqToHom_refl _ rfl).symm).trans
          (coarseGrainTask_conj_eqToHom (X := asType X.obj.obj × PUnit.{u + 1})
            (Y := asType X.obj.obj) (ρ_ (ofType (asType X.obj.obj))).hom
            ((congrArg (attrTensor _) singletonAntichain_punit.symm).trans
              (attrTensor_singletonAntichain _ _)) rfl _ rfl)) }
@[simp] theorem singletonEmbedding_ε (D : RelSubSMC.{u}) :
    Functor.LaxMonoidal.ε (singletonEmbedding D) =
      eqToHom (singletonEmbedding_obj_unit D).symm := by rfl
@[simp] theorem singletonEmbedding_μ (D : RelSubSMC.{u}) (X Y : D.Cat) :
    Functor.LaxMonoidal.μ (singletonEmbedding D) X Y =
      eqToHom (singletonEmbedding_obj_tensor D X Y).symm := by rfl
/-- Braided (symmetric) monoidal functor structure on `singletonEmbedding D`. -/
noncomputable instance instBraidedSingletonEmbedding (D : RelSubSMC.{u}) :
    (singletonEmbedding D).Braided where
  braided X Y := by
    apply (forgetCoarseToRel D).map_injective
    simp only [Functor.map_comp, singletonEmbedding_μ, eqToHom_map]
    exact (coarseGrainTask_conj_eqToHom
      (X := asType X.obj.obj × asType Y.obj.obj) (Y := asType Y.obj.obj × asType X.obj.obj)
      (β_ (ofType (asType X.obj.obj)) (ofType (asType Y.obj.obj))).hom
      (attrTensor_singletonAntichain _ _) (attrTensor_singletonAntichain _ _) _ _).symm
private theorem mem_eqToHom_set_rel {α : Type u} {s t : Set α} (hst : s = t)
    (hObj : ofType ↥s = ofType ↥t) (x : ↥s) (y : ↥t) :
    (x, y) ∈ (eqToHom hObj).rel ↔ x.1 = y.1 := by cases hst; cases hObj; exact Subtype.ext_iff
private theorem singletonAttrIso_symm_rel {X : Type u} (x x' : X) :
    (mkSingletonAttr x, x') ∈ (equivToRelIso (singletonAttrEquiv X)).symm.hom.rel ↔ x = x' :=
  (mem_equivToRelIso_inv_rel (singletonAttrEquiv X) (mkSingletonAttr x) x').trans
    ⟨fun h => (singletonAttrEquiv_symm_mk x).symm.trans h,
      fun h => (singletonAttrEquiv_symm_mk x).trans h⟩
/-- Natural isomorphism `singletonEmbedding D ⋙ forgetCoarseToRel D ≅ D.inclusion` (`{x} ↦ x`). -/
noncomputable def singletonCompForgetIso (D : RelSubSMC.{u}) :
    singletonEmbedding D ⋙ forgetCoarseToRel D ≅ D.inclusion :=
  NatIso.ofComponents (fun X => (equivToRelIso (singletonAttrEquiv (asType X.obj.obj))).symm)
    (fun {X Y} f => hom_ext fun S y => by
      obtain ⟨x, rfl⟩ : ∃ x, mkSingletonAttr x = S :=
        (singletonAttrEquiv (asType X.obj.obj)).surjective S
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨T, hxy, hTy⟩ :=
          (mem_comp_rel ((singletonEmbedding D ⋙ forgetCoarseToRel D).map f) _ _ y).mp h
        obtain ⟨y', rfl⟩ : ∃ y', mkSingletonAttr y' = T :=
          (singletonAttrEquiv (asType Y.obj.obj)).surjective T
        rcases (singletonAttrIso_symm_rel (X := asType Y.obj.obj) y' y).mp hTy with rfl
        exact (mem_comp_rel _ (D.inclusion.map f) _ y').mpr ⟨x, singletonAttrEquiv_symm_mk x,
          (mem_coarseGrainTask_singletonAntichain (X := asType X.obj.obj)
            (Y := asType Y.obj.obj) f.hom.hom x y').mp hxy⟩
      · obtain ⟨x', hx', hxy⟩ := (mem_comp_rel _ (D.inclusion.map f) _ y).mp h
        rcases (singletonAttrIso_symm_rel (X := asType X.obj.obj) x x').mp hx' with rfl
        exact (mem_comp_rel ((singletonEmbedding D ⋙ forgetCoarseToRel D).map f) _ _ y).mpr
          ⟨mkSingletonAttr y, (mem_coarseGrainTask_singletonAntichain (X := asType X.obj.obj)
            (Y := asType Y.obj.obj) f.hom.hom x y).mpr hxy, singletonAttrEquiv_symm_mk y⟩)
/-- `(singletonCompForgetIso D).hom` is a monoidal natural transformation. -/
instance instIsMonoidalSingletonCompForgetIsoHom (D : RelSubSMC.{u}) :
    NatTrans.IsMonoidal (singletonCompForgetIso D).hom where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε, singletonEmbedding_ε, eqToHom_map, Category.assoc]
    apply hom_ext; intro u₁ u₂; change PUnit.{u + 1} at u₁ u₂
    cases Subsingleton.elim u₁ PUnit.unit; cases Subsingleton.elim u₂ PUnit.unit
    exact ⟨fun _ => rfl, fun _ => (mem_comp_rel _ _ PUnit.unit PUnit.unit).mpr
      ⟨punitEquivUnitAttrAntichain PUnit.unit,
        (mem_equivToRelIso_hom_rel punitEquivUnitAttrAntichain PUnit.unit _).mpr rfl,
        (mem_comp_rel _ _ _ PUnit.unit).mpr ⟨mkSingletonAttr PUnit.unit,
          (mem_eqToHom_set_rel singletonAntichain_punit.symm _ _ _).mpr
            (Set.ext fun v => ⟨fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim v PUnit.unit),
              fun _ => trivial⟩), singletonAttrEquiv_symm_mk PUnit.unit⟩⟩⟩
  tensor X Y := by
    simp only [Functor.LaxMonoidal.comp_μ, singletonEmbedding_μ, eqToHom_map, Category.assoc,
      RelSubSMC.inclusion_μ]
    apply hom_ext; rintro ⟨S, T⟩ ⟨x', y'⟩
    obtain ⟨x, rfl⟩ : ∃ x, mkSingletonAttr x = S :=
      (singletonAttrEquiv (asType X.obj.obj)).surjective S
    obtain ⟨y, rfl⟩ : ∃ y, mkSingletonAttr y = T :=
      (singletonAttrEquiv (asType Y.obj.obj)).surjective T
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨P, hP, hrest⟩ := (mem_comp_rel _ _ _ _).mp h
      have hP' : prodSetEquivAttrTensor _ _ (mkSingletonAttr x, mkSingletonAttr y) = P := hP
      subst hP'; obtain ⟨Q, hPQ, hQ⟩ := (mem_comp_rel _ _ _ _).mp hrest
      obtain ⟨⟨x₀, y₀⟩, rfl⟩ : ∃ p, mkSingletonAttr p = Q :=
        (singletonAttrEquiv (asType X.obj.obj × asType Y.obj.obj)).surjective Q
      rcases Prod.mk.inj ((singletonAttrIso_symm_rel
        (X := asType X.obj.obj × asType Y.obj.obj) (x₀, y₀) (x', y')).mp hQ) with ⟨rfl, rfl⟩
      have hPQ' := (mem_eqToHom_set_rel (attrTensor_singletonAntichain _ _) _ _ _).mp hPQ
      have hmem : (x, y) ∈ ({(x₀, y₀)} : Set (asType X.obj.obj × asType Y.obj.obj)) :=
        (congrArg ((x, y) ∈ ·) hPQ').mp (pair_mem_prod.mpr ⟨rfl, rfl⟩)
      rcases Prod.mk.inj (Set.mem_singleton_iff.mp hmem) with ⟨rfl, rfl⟩
      exact (mem_comp_rel _ (𝟙 _) _ (x, y)).mpr ⟨(x, y), (mem_tensorHom_rel _ _ _ _ x y).mpr
        ⟨singletonAttrEquiv_symm_mk x, singletonAttrEquiv_symm_mk y⟩, rfl⟩
    · obtain ⟨⟨x₁, y₁⟩, hxy₁, hid⟩ := (mem_comp_rel _ (𝟙 _) _ (x', y')).mp h
      rcases Prod.mk.inj ((mem_id_rel (X := D.inclusion.obj (X ⊗ Y)) _ _).mp hid) with ⟨rfl, rfl⟩
      rcases (mem_tensorHom_rel _ _ _ _ x₁ y₁).mp hxy₁ with ⟨hx', hy'⟩
      rcases (singletonAttrIso_symm_rel (X := asType X.obj.obj) x x₁).mp hx' with rfl
      rcases (singletonAttrIso_symm_rel (X := asType Y.obj.obj) y y₁).mp hy' with rfl
      exact (mem_comp_rel _ _ _ _).mpr ⟨_, rfl, (mem_comp_rel _ _ _ _).mpr
        ⟨mkSingletonAttr (x, y), (mem_eqToHom_set_rel (attrTensor_singletonAntichain _ _)
          _ _ _).mpr Set.singleton_prod_singleton, singletonAttrEquiv_symm_mk (x, y)⟩⟩
/-- Bundled isomorphism in `LaxBraidedFunctor D.Cat RelCat.{u}` with `D.inclusion`. -/
noncomputable def singletonCompForgetBraidedIso (D : RelSubSMC.{u}) :
    LaxBraidedFunctor.of (singletonEmbedding D ⋙ forgetCoarseToRel D) ≅
      LaxBraidedFunctor.of D.inclusion :=
  let e : (LaxBraidedFunctor.of (singletonEmbedding D ⋙ forgetCoarseToRel D)).toFunctor ≅
      (LaxBraidedFunctor.of D.inclusion).toFunctor := singletonCompForgetIso D
  have : NatTrans.IsMonoidal e.hom := instIsMonoidalSingletonCompForgetIsoHom D
  LaxBraidedFunctor.isoMk e

/-! ### Finite-Carrier Counterexamples for Section 4 Boundary Conditions -/

private theorem pair_singleton_antichain :
    IsNonemptyAttrAntichain ({{0}, {1}} : Set (Set (Fin 2))) := by
  refine ⟨?_, fun S hS => by rcases hS with rfl | rfl <;> exact Set.singleton_nonempty _⟩
  rintro S (rfl | rfl) T (rfl | rfl) hST <;>
    first | rfl | (exfalso; have h0 := @hST 0; have h1 := @hST 1; revert h0 h1; decide)
/-- Counterexample on `Fin 3, Fin 2, Fin 1`: relational composition of single-step coarse-grainings
is strictly smaller than `coarseGrainTask (A ≫ B)` and equals no single-step coarse-graining. -/
theorem singleStepCoarse_not_closed_comp :
    let Xbar : Set (Set (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
    let Ybar : Set (Set (Fin 2)) := {{0}, {1}}; let Zbar : Set (Set (Fin 1)) := {{0}}
    let A : ofType (Fin 3) ⟶ ofType (Fin 2) := mkRel {(0, 0), (1, 0), (1, 1), (2, 1)}
    let B : ofType (Fin 2) ⟶ ofType (Fin 1) := mkRel {(0, 0), (1, 0)}
    IsNonemptyAttrAntichain Xbar ∧ IsNonemptyAttrAntichain Ybar ∧ IsNonemptyAttrAntichain Zbar ∧
      IsTotalRel A ∧ IsTotalRel B ∧
      coarseGrainTask A Xbar Ybar ≫ coarseGrainTask B Ybar Zbar ≠
        coarseGrainTask (A ≫ B) Xbar Zbar ∧
      ¬ ∃ D : ofType (Fin 3) ⟶ ofType (Fin 1),
        coarseGrainTask A Xbar Ybar ≫ coarseGrainTask B Ybar Zbar =
          coarseGrainTask D Xbar Zbar := by
  intro Xbar Ybar Zbar A B
  have hA (x : Fin 3) (y : Fin 2) :
      (x, y) ∈ A.rel ↔ (x, y) ∈ ({(0, 0), (1, 0), (1, 1), (2, 1)} : Set (Fin 3 × Fin 2)) := by
    dsimp only [A]; rw [mkRel_rel]; rfl
  have hB (y : Fin 2) (z : Fin 1) :
      (y, z) ∈ B.rel ↔ (y, z) ∈ ({(0, 0), (1, 0)} : Set (Fin 2 × Fin 1)) := by
    dsimp only [B]; rw [mkRel_rel]; rfl
  have hXbar : IsNonemptyAttrAntichain Xbar := by
    refine ⟨?_, by rintro S (rfl | rfl | rfl) <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩;
      exact ⟨0, by simp⟩]⟩
    rintro S (rfl | rfl | rfl) T (rfl | rfl | rfl) hST <;> first | rfl |
      (exfalso; have h0 := @hST 0; have h1 := @hST 1; have h2 := @hST 2; revert h0 h1 h2; decide)
  have htotA : IsTotalRel A := by
    rw [isTotalRel_def]; intro x; change Fin 3 at x; fin_cases x <;>
      first | exact ⟨(0 : Fin 2), (hA _ 0).mpr (by decide)⟩
            | exact ⟨(1 : Fin 2), (hA _ 1).mpr (by decide)⟩
  have htotB : IsTotalRel B := by
    rw [isTotalRel_def]; intro y; change Fin 2 at y
    fin_cases y <;> exact ⟨(0 : Fin 1), (hB _ 0).mpr (by decide)⟩
  let s01 : ↥Xbar := ⟨{0, 1}, Or.inl rfl⟩; let s12 : ↥Xbar := ⟨{1, 2}, Or.inr (Or.inl rfl)⟩
  let s02 : ↥Xbar := ⟨{0, 2}, Or.inr (Or.inr rfl)⟩
  let y0 : ↥Ybar := ⟨{0}, Or.inl rfl⟩; let y1 : ↥Ybar := ⟨{1}, Or.inr rfl⟩
  let z0 : ↥Zbar := ⟨{0}, rfl⟩
  have hs02_not_mem : (s02, z0) ∉
      (coarseGrainTask A Xbar Ybar ≫ coarseGrainTask B Ybar Zbar).rel := by
    intro hmem; obtain ⟨⟨T, hT⟩, hST, _⟩ := (mem_comp_rel _ _ s02 z0).mp hmem
    have hST' := (mem_coarseGrainTask_rel A Xbar Ybar s02 ⟨T, hT⟩).mp hST
    rcases hT with rfl | rfl
    · obtain ⟨y, hy, h2y⟩ := hST' 2 (by simp [s02]); rw [Set.mem_singleton_iff] at hy; subst hy
      have hc := (hA 2 0).mp h2y; revert hc; decide
    · obtain ⟨y, hy, h0y⟩ := hST' 0 (by simp [s02]); rw [Set.mem_singleton_iff] at hy; subst hy
      have hc := (hA 0 1).mp h0y; revert hc; decide
  have hs02_mem_AB : (s02, z0) ∈ (coarseGrainTask (A ≫ B) Xbar Zbar).rel :=
    (mem_coarseGrainTask_rel (A ≫ B) Xbar Zbar s02 z0).mpr fun x hx => by
      rcases hx with rfl | rfl
      · exact ⟨0, rfl, (mem_comp_rel A B (0 : Fin 3) (0 : Fin 1)).mpr
          ⟨(0 : Fin 2), (hA 0 0).mpr (by decide), (hB 0 0).mpr (by decide)⟩⟩
      · exact ⟨0, rfl, (mem_comp_rel A B (2 : Fin 3) (0 : Fin 1)).mpr
          ⟨(1 : Fin 2), (hA 2 1).mpr (by decide), (hB 1 0).mpr (by decide)⟩⟩
  refine ⟨hXbar, pair_singleton_antichain,
    isNonemptyAttrAntichain_singleton (Set.singleton_nonempty (0 : Fin 1)),
    htotA, htotB, fun hEq => hs02_not_mem (hEq ▸ hs02_mem_AB), ?_⟩
  rintro ⟨D, hD⟩
  have hs01 : (s01, z0) ∈ (coarseGrainTask A Xbar Ybar ≫ coarseGrainTask B Ybar Zbar).rel :=
    (mem_comp_rel _ _ s01 z0).mpr ⟨y0, (mem_coarseGrainTask_rel A Xbar Ybar s01 y0).mpr
      (by rintro x (rfl | rfl) <;> exact ⟨0, rfl, (hA _ 0).mpr (by decide)⟩),
      (mem_coarseGrainTask_rel B Ybar Zbar y0 z0).mpr
        (by rintro y rfl; exact ⟨0, rfl, (hB 0 0).mpr (by decide)⟩)⟩
  have hs12 : (s12, z0) ∈ (coarseGrainTask A Xbar Ybar ≫ coarseGrainTask B Ybar Zbar).rel :=
    (mem_comp_rel _ _ s12 z0).mpr ⟨y1, (mem_coarseGrainTask_rel A Xbar Ybar s12 y1).mpr
      (by rintro x (rfl | rfl) <;> exact ⟨1, rfl, (hA _ 1).mpr (by decide)⟩),
      (mem_coarseGrainTask_rel B Ybar Zbar y1 z0).mpr
        (by rintro y rfl; exact ⟨0, rfl, (hB 1 0).mpr (by decide)⟩)⟩
  rw [hD] at hs01 hs12
  obtain ⟨z₁, hz₁, h0D⟩ := (mem_coarseGrainTask_rel D Xbar Zbar s01 z0).mp hs01 0 (by simp [s01])
  obtain ⟨z₂, hz₂, h2D⟩ := (mem_coarseGrainTask_rel D Xbar Zbar s12 z0).mp hs12 2 (by simp [s12])
  exact hs02_not_mem (hD ▸ (mem_coarseGrainTask_rel D Xbar Zbar s02 z0).mpr fun x hx => by
    rcases hx with rfl | rfl; exacts [⟨z₁, hz₁, h0D⟩, ⟨z₂, hz₂, h2D⟩])
/-- Counterexample in `setSubSMC` showing composition on chosen representatives is ill-defined. -/
theorem coarseGrain_comp_not_wellDefined_on_reps :
    let Xbar : Set (Set (Fin 1)) := {{0}}; let Ybar : Set (Set (Fin 2)) := {{0, 1}}
    let Zbar : Set (Set (Fin 2)) := {{0}, {1}}
    let f₁ : ofType (Fin 1) ⟶ ofType (Fin 2) :=
      RelCat.graphFunctor.map (TypeCat.ofHom fun _ => (0 : Fin 2))
    let f₂ : ofType (Fin 1) ⟶ ofType (Fin 2) :=
      RelCat.graphFunctor.map (TypeCat.ofHom fun _ => (1 : Fin 2))
    let g : ofType (Fin 2) ⟶ ofType (Fin 2) := 𝟙 (ofType (Fin 2))
    IsNonemptyAttrAntichain Xbar ∧ IsNonemptyAttrAntichain Ybar ∧ IsNonemptyAttrAntichain Zbar ∧
      IsTotalDeterministic f₁ ∧ IsTotalDeterministic f₂ ∧ IsTotalDeterministic g ∧
      coarseGrainTask f₁ Xbar Ybar = coarseGrainTask f₂ Xbar Ybar ∧
      coarseGrainTask (f₁ ≫ g) Xbar Zbar ≠ coarseGrainTask (f₂ ≫ g) Xbar Zbar := by
  intro Xbar Ybar Zbar f₁ f₂ g
  refine ⟨isNonemptyAttrAntichain_singleton (Set.singleton_nonempty 0),
    isNonemptyAttrAntichain_singleton ⟨0, by simp⟩, pair_singleton_antichain,
    isTotalDeterministic_graphFunctor_map _, isTotalDeterministic_graphFunctor_map _,
    isTotalDeterministic_id _, ?_, ?_⟩
  · apply ofType_hom_ext; rintro ⟨S, rfl⟩ ⟨T, rfl⟩; simp only [mem_coarseGrainTask_rel]
    exact ⟨fun _ _ _ => ⟨1, by simp, rfl⟩, fun _ _ _ => ⟨0, by simp, rfl⟩⟩
  · intro hEq; let s0 : ↥Xbar := ⟨{0}, rfl⟩; let z0 : ↥Zbar := ⟨{0}, Or.inl rfl⟩
    have h₁ : (s0, z0) ∈ (coarseGrainTask (f₁ ≫ g) Xbar Zbar).rel := by
      dsimp only [g]; rw [Category.comp_id]
      exact (mem_coarseGrainTask_rel f₁ Xbar Zbar s0 z0).mpr fun _ hx =>
        (Set.mem_singleton_iff.mp hx) ▸ ⟨0, rfl, rfl⟩
    rw [hEq] at h₁; dsimp only [g] at h₁; rw [Category.comp_id] at h₁
    obtain ⟨y, hy, h1y⟩ := (mem_coarseGrainTask_rel f₂ Xbar Zbar s0 z0).mp h₁ 0 rfl
    rw [Set.mem_singleton_iff] at hy; subst hy
    have h01 : (1 : Fin 2) = 0 := h1y; revert h01; decide
/-- Counterexample in `setSubSMC` showing ambient-carrier dependence under support restriction. -/
theorem setSubSMC_coarseHomSet_ambient_dependent :
    let Xbar : Set (Set (Fin 2)) := {{0}, {1}}; let Ybar : Set (Set (Fin 2)) := {{0}}
    let Y' : Set (Fin 2) := {0}; let Y'bar : Set (Set ↥Y') := {Set.univ}
    let eY : ↥Ybar ≃ ↥Y'bar :=
      { toFun := fun _ => ⟨Set.univ, rfl⟩, invFun := fun _ => ⟨{0}, rfl⟩
        left_inv := fun S => Subtype.ext S.2.symm, right_inv := fun U => Subtype.ext U.2.symm }
    IsNonemptyAttrAntichain Xbar ∧ IsNonemptyAttrAntichain Ybar ∧ IsNonemptyAttrAntichain Y'bar ∧
      restrictAttrs Y' Ybar = Y'bar ∧ IsTotalDeterministic (𝟙 (ofType (Fin 2))) ∧
      ¬ IsTotalRel (𝟙 (ofType (Fin 2)) ≫ partialIdRel Y') ∧
      ¬ ∃ A' : ofType (Fin 2) ⟶ ofType ↥Y', IsTotalDeterministic A' ∧
          coarseGrainTask (𝟙 (ofType (Fin 2))) Xbar Ybar =
            coarseGrainTask A' Xbar Y'bar ≫ (equivToRelIso eY).inv := by
  intro Xbar Ybar Y' Y'bar eY
  have hres : restrictAttrs Y' Ybar = Y'bar := by
    ext U; simp only [mem_restrictAttrs_iff, Ybar, Y'bar, Set.mem_singleton_iff, exists_eq_left]
    have hsub : (Subtype.val ⁻¹' ({0} : Set (Fin 2)) : Set ↥Y') = Set.univ :=
      Set.ext fun ⟨_, hy⟩ => ⟨fun _ => trivial, fun _ => hy⟩
    rw [hsub, eq_comm]
  have hnot_tot : ¬ IsTotalRel (𝟙 (ofType (Fin 2)) ≫ partialIdRel Y') := by
    rw [isTotalRel_def]; intro h; obtain ⟨y, hy⟩ := h (1 : Fin 2); rw [Category.id_comp] at hy
    have h10 : (1 : Fin 2) = 0 := Set.mem_singleton_iff.mp ((mem_partialIdRel_rel Y' 1 y).mp hy).2
    revert h10; decide
  refine ⟨pair_singleton_antichain, isNonemptyAttrAntichain_singleton (Set.singleton_nonempty 0),
    isNonemptyAttrAntichain_singleton ⟨⟨0, rfl⟩, trivial⟩, hres, isTotalDeterministic_id _,
    hnot_tot, ?_⟩
  rintro ⟨A', hA', hEq⟩; let x1 : ↥Xbar := ⟨{1}, Or.inr rfl⟩; let y0 : ↥Ybar := ⟨{0}, rfl⟩
  have hx1_not : (x1, y0) ∉ (coarseGrainTask (𝟙 (ofType (Fin 2))) Xbar Ybar).rel := fun hmem => by
    obtain ⟨y, hy, h1y⟩ := (mem_coarseGrainTask_rel (𝟙 (ofType (Fin 2))) Xbar Ybar x1 y0).mp
      hmem 1 (Set.mem_singleton 1)
    have h10 : (1 : Fin 2) = 0 := h1y.trans (Set.mem_singleton_iff.mp hy); revert h10; decide
  have hx1_mem : (x1, y0) ∈ (coarseGrainTask A' Xbar Y'bar ≫ (equivToRelIso eY).inv).rel :=
    (mem_comp_rel _ _ x1 y0).mpr ⟨⟨Set.univ, rfl⟩,
      (mem_coarseGrainTask_rel A' Xbar Y'bar x1 ⟨Set.univ, rfl⟩).mpr (by
        rintro _ rfl; obtain ⟨z, h1z⟩ :=
          ((isTotalRel_def A').mp ((isTotalDeterministic_def A').mp hA').1) (1 : Fin 2)
        exact ⟨z, trivial, h1z⟩), rfl⟩
  exact hx1_not (hEq ▸ hx1_mem)
/-- Counterexample when `∅ ∈ Xbar`: reverse tensor preimage and lax tensorator naturality fail. -/
theorem emptyAttr_counterexample_remark_4_5 :
    let Xbar : Set (Set (Fin 1)) := {∅}; let Ybar : Set (Set (Fin 1)) := {{0}}
    let Zbar : Set (Set (Fin 1)) := {{0}}; let Wbar : Set (Set (Fin 1)) := {{0}}
    let A : ofType (Fin 1) ⟶ ofType (Fin 1) := mkRel ∅
    let B : ofType (Fin 1) ⟶ ofType (Fin 1) := mkRel ∅
    IsAttrAntichain Xbar ∧ (∅ : Set (Fin 1)) ×ˢ ({0} : Set (Fin 1)) ⊆
        (A ⊗ₘ B).rel.preimage (({0} : Set (Fin 1)) ×ˢ ({0} : Set (Fin 1))) ∧
      ¬ (({0} : Set (Fin 1)) ⊆ B.rel.preimage ({0} : Set (Fin 1))) ∧
      (coarseGrainTask A Xbar Ybar ⊗ₘ coarseGrainTask B Zbar Wbar) ≫ attrTensorHom Ybar Wbar ≠
        attrTensorHom Xbar Zbar ≫
          coarseGrainTask (A ⊗ₘ B) (attrTensor Xbar Zbar) (attrTensor Ybar Wbar) := by
  intro Xbar Ybar Zbar Wbar A B
  refine ⟨isAttrAntichain_singleton ∅, by rw [Set.empty_prod]; exact Set.empty_subset _, ?_, ?_⟩
  · intro hsub; obtain ⟨y, _, h0y⟩ := hsub (Set.mem_singleton (0 : Fin 1))
    dsimp only [B] at h0y; rw [mkRel_rel] at h0y; exact h0y
  · intro hEq; let sEmpty : ↥Xbar := ⟨∅, rfl⟩; let t0 : ↥Zbar := ⟨{0}, rfl⟩
    let qw : ↥(attrTensor Ybar Wbar) := mkAttrTensorElem ⟨{0}, rfl⟩ ⟨{0}, rfl⟩
    have hRHS : ((sEmpty, t0), qw) ∈ (attrTensorHom Xbar Zbar ≫
        coarseGrainTask (A ⊗ₘ B) (attrTensor Xbar Zbar) (attrTensor Ybar Wbar)).rel :=
      (mem_comp_rel (attrTensorHom Xbar Zbar) _ (sEmpty, t0) qw).mpr
        ⟨mkAttrTensorElem sEmpty t0, (mem_attrTensorHom_rel Xbar Zbar sEmpty t0 _).mpr rfl,
          (mem_coarseGrainTask_rel (X := Fin 1 × Fin 1) (Y := Fin 1 × Fin 1)
            (A ⊗ₘ B) _ _ _ qw).mpr fun _ h => False.elim (Set.mem_prod.mp h).1⟩
    have hLHS : ((sEmpty, t0), qw) ∉ ((coarseGrainTask A Xbar Ybar ⊗ₘ
        coarseGrainTask B Zbar Wbar) ≫ attrTensorHom Ybar Wbar).rel := fun hmem => by
      obtain ⟨⟨u, v⟩, huv, _⟩ := (mem_comp_rel _ (attrTensorHom Ybar Wbar) (sEmpty, t0) qw).mp hmem
      rcases (mem_tensorHom_rel _ _ sEmpty t0 u v).mp huv with ⟨_, htv⟩
      obtain ⟨w, _, h0w⟩ := (mem_coarseGrainTask_rel B Zbar Wbar t0 v).mp htv 0 rfl
      dsimp only [B] at h0w; rw [mkRel_rel] at h0w; exact h0w
    exact hLHS (hEq ▸ hRHS)
end Papers.arxiv_2401_05364
