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

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2407_21129.DifferenceOperator
public import Papers.arxiv_2407_21129.DirichletFunctors
public import Papers.arxiv_2407_21129.DirichletZeta
public import Papers.arxiv_2407_21129.StarLattice

import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.Data.Nat.Factors
import Papers.arxiv_2407_21129.DifferencesOfPowers
import Papers.arxiv_2407_21129.PolynomialAndDividedPower

/-!
# Differences of Dirichlet Functors

Formalization of Section 4.6 (`Section4.tex`, lines 1027–1165) of
Robert Paré, *Taut functors and the difference operator* (`arXiv:2407.21129`):

* Difference of sup-lattice exponentials (`Section4.tex:1033–1060`): `deltaSupExpEquiv`,
  `deltaSupExpIso`, `deltaSupExpEquivZero`, `deltaSupExpIsoZero`.
* Difference of normalized exponentials and closure of Dirichlet functors
  (`Section4.tex:1068–1097`): `deltaNormExpEquiv`, `deltaNormExpIso`, `deltaNormExpEquivZero`,
  `deltaNormExpIsoZero`, `DirichletDiffIndex`, `dirichletDiffFamily`, `deltaDirichletFunctorIso`,
  `dirichletFunctor_delta_closed`.
* Join-irreducible top, finite ordinals, and prime chains (`\label{Cor-DeltaOrd}`,
  `Section4.tex:1100–1140`): `deltaNormExpOfIsJoinIrredTop`,
  `deltaNormExpZeroOfIsJoinIrredTop`, `deltaNormExpFinOrdIso`, `deltaNormExpNatStarPrimeIso`.
* Closure of sequential Dirichlet functors under `delta` (`Section4.tex:1144–1165`):
  `sequentialDirichletCoprodIso`, `sequentialDirichletSigmaIso`,
  `normExp_natStar_prime_delta_isSeqDir`, `normExp_natStar_delta_isSeqDir`,
  `sequentialDirichlet_delta_closed`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits

section SupExpDifference

universe u w

private def localConstProd (C : Type u) (F : Type u ⥤ Type u) : Type u ⥤ Type u where
  obj X := C × F.obj X
  map f := ↾fun p ↦ (p.1, F.map f p.2)

private noncomputable def localConstProdIso (C : Type u) (F : Type u ⥤ Type u) :
    localConstProd C F ≅ ((Functor.const (Type u)).obj C) ⨯ F :=
  let fst : localConstProd C F ⟶ (Functor.const (Type u)).obj C := { app := fun _ ↦ ↾Prod.fst }
  let snd : localConstProd C F ⟶ F := { app := fun _ ↦ ↾Prod.snd }
  (BinaryFan.IsLimit.mk (BinaryFan.mk fst snd)
    (fun {T} α β ↦
      { app := fun X ↦ ↾fun z ↦ (α.app X z, β.app X z)
        naturality := fun X Y f ↦ by
          apply ConcreteCategory.hom_ext; intro z
          dsimp [BinaryFan.mk, localConstProd]
          have hα : α.app Y (T.map f z) = α.app X z := NatTrans.naturality_apply α f z
          have hβ : β.app Y (T.map f z) = F.map f (β.app X z) := NatTrans.naturality_apply β f z
          exact Prod.ext hα hβ })
    (fun _ _ ↦ by ext _ _; rfl)
    (fun _ _ ↦ by ext _ _; rfl)
    fun _ _ _ h₁ h₂ ↦ by
      ext X z
      have hf := ConcreteCategory.congr_hom (congr_app h₁ X) z
      have hs := ConcreteCategory.congr_hom (congr_app h₂ X) z
      dsimp [localConstProd, fst, snd] at hf hs ⊢
      exact Prod.ext hf hs).conePointUniqueUpToIso
    (limit.isLimit (pair ((Functor.const (Type u)).obj C) F))

private lemma supExp_map_apply {L : Type w} [CompleteLattice L] {X Y : Type u}
    (f : X ⟶ Y) (φ : (supExpFunctor.{u, w} L).obj X) (b : Y) :
    (supExpFunctor.{u, w} L).map f φ b = ⨆ (a : { a // f a = b }), φ a.1 :=
  supExpFunctor_map_apply f φ b

private lemma normExp_map_apply {L : Type w} [CompleteLattice L] {X Y : Type u}
    (f : X ⟶ Y) (φ : (normExpFunctor.{u, w} L).obj X) (b : Y) :
    ((normExpFunctor.{u, w} L).map f φ).1 b = ⨆ (a : { a // f a = b }), φ.1 a.1 :=
  normExpFunctor_map_apply f φ b

private lemma iSup_sum_punit {L : Type w} [CompleteLattice L] {X : Type u}
    (f : X ⊕ PUnit.{u + 1} → L) :
    iSup f = (⨆ x : X, f (.inl x)) ⊔ f (.inr PUnit.unit) :=
  le_antisymm
    (iSup_le fun z ↦ by
      rcases z with x | ⟨⟩
      · exact le_sup_of_le_left (le_iSup (fun y ↦ f (.inl y)) x)
      · exact le_sup_right)
    (sup_le (iSup_le fun x ↦ le_iSup f (.inl x)) (le_iSup f (.inr PUnit.unit)))

/-- Characterization of the image of `(supExpFunctor L).map (shiftInclusion.app X)`. -/
theorem mem_range_supExp_shiftInclusion_iff {L : Type w} [CompleteLattice L] (X : Type u)
    (φ : (supExpFunctor.{u, w} L).obj (X ⊕ PUnit.{u + 1})) :
    φ ∈ Set.range ((supExpFunctor.{u, w} L).map (shiftInclusion.app X)) ↔
      φ (.inr PUnit.unit) = ⊥ := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ?_, fun hbot ↦ ⟨fun x ↦ φ (.inl x), funext fun z ↦ ?_⟩⟩
  · have hval : (supExpFunctor.{u, w} L).map (shiftInclusion.app X) ψ (.inr PUnit.unit) =
        φ (.inr PUnit.unit) := congrFun hψ (.inr PUnit.unit)
    rw [← hval, supExp_map_apply (shiftInclusion.app X) ψ (.inr PUnit.unit)]
    exact iSup_eq_bot.mpr fun a ↦ absurd a.2 Sum.inl_ne_inr
  · rcases z with x | ⟨⟩
    · rw [supExp_map_apply (shiftInclusion.app X) (fun y ↦ φ (.inl y)) (.inl x)]
      exact le_antisymm
        (iSup_le fun a ↦ (congrArg (fun y ↦ φ (.inl y)) (Sum.inl.inj a.2)).le)
        (le_iSup (fun a : { a : X // shiftInclusion.app X a = Sum.inl x } ↦ φ (.inl a.1))
          ⟨x, rfl⟩)
    · rw [supExp_map_apply (shiftInclusion.app X) (fun y ↦ φ (.inl y)) (.inr PUnit.unit), hbot]
      exact iSup_eq_bot.mpr fun a ↦ absurd a.2 Sum.inl_ne_inr

/-- Pointwise equivalence `(delta (supExpFunctor L)).obj X ≃ L_* × (supExpFunctor L).obj X`
(`Section4.tex:1033–1060`). -/
@[expose] def deltaSupExpEquiv (L : Type u) [CompleteLattice L] (X : Type u) :
    (delta (supExpFunctor.{u, u} L)).obj X ≃
      { l : L // l ≠ ⊥ } × (supExpFunctor.{u, u} L).obj X where
  toFun φ :=
    (⟨φ.1 (.inr PUnit.unit), fun hbot ↦ φ.2 ((mem_range_supExp_shiftInclusion_iff X φ.1).2 hbot)⟩,
      fun x ↦ φ.1 (.inl x))
  invFun p :=
    ⟨Sum.elim p.2 (fun _ ↦ p.1.1),
      fun hmem ↦ p.1.2 ((mem_range_supExp_shiftInclusion_iff X _).1 hmem)⟩
  left_inv φ := delta_ext <| funext fun z ↦ by rcases z with x | ⟨⟩ <;> rfl
  right_inv _ := rfl

theorem deltaSupExpEquiv_apply_fst (L : Type u) [CompleteLattice L] (X : Type u)
    (φ : (delta (supExpFunctor.{u, u} L)).obj X) :
    ((deltaSupExpEquiv L X φ).1 : L) = φ.1 (.inr PUnit.unit) := rfl

theorem deltaSupExpEquiv_apply_snd (L : Type u) [CompleteLattice L] (X : Type u)
    (φ : (delta (supExpFunctor.{u, u} L)).obj X) (x : X) :
    (deltaSupExpEquiv L X φ).2 x = φ.1 (.inl x) := rfl

theorem deltaSupExpEquiv_symm_apply (L : Type u) [CompleteLattice L] (X : Type u)
    (p : { l : L // l ≠ ⊥ } × (supExpFunctor.{u, u} L).obj X) :
    ((deltaSupExpEquiv L X).symm p).1 = Sum.elim p.2 (fun _ ↦ p.1.1) := rfl

private lemma supExp_map_shift_inr {L : Type w} [CompleteLattice L] {X Y : Type u}
    (f : X ⟶ Y) (φ : X ⊕ PUnit.{u + 1} → L) :
    (supExpFunctor.{u, w} L).map (shiftFunctor.map f) φ (.inr PUnit.unit) =
      φ (.inr PUnit.unit) := by
  rw [supExp_map_apply (shiftFunctor.map f) φ (.inr PUnit.unit)]
  refine le_antisymm (iSup_le fun a ↦ ?_) (le_iSup_of_le ⟨.inr PUnit.unit, rfl⟩ le_rfl)
  rcases a with ⟨x | ⟨⟩, ha⟩
  · exact absurd ha Sum.inl_ne_inr
  · rfl

private lemma supExp_map_shift_inl {L : Type w} [CompleteLattice L] {X Y : Type u}
    (f : X ⟶ Y) (φ : X ⊕ PUnit.{u + 1} → L) (y : Y) :
    (supExpFunctor.{u, w} L).map (shiftFunctor.map f) φ (.inl y) =
      (supExpFunctor.{u, w} L).map f (fun x ↦ φ (.inl x)) y := by
  rw [supExp_map_apply (shiftFunctor.map f) φ (.inl y),
    supExp_map_apply f (fun x ↦ φ (.inl x)) y]
  refine le_antisymm (iSup_le fun a ↦ ?_) (iSup_le fun x ↦ ?_)
  · rcases a with ⟨x | ⟨⟩, ha⟩
    · exact le_iSup (fun c : { c : X // f c = y } ↦ φ (.inl c.1)) ⟨x, Sum.inl.inj ha⟩
    · exact absurd ha Sum.inr_ne_inl
  · exact le_iSup (fun c : { c : X ⊕ PUnit.{u + 1} // shiftFunctor.map f c = Sum.inl y } ↦
      φ c.1) ⟨.inl x.1, congrArg Sum.inl x.2⟩

/-- Natural isomorphism `Δ[L^X] ≅ L_* × L^X` for `L : Type u` (`Section4.tex:1033–1060`). -/
noncomputable def deltaSupExpIso (L : Type u) [CompleteLattice L] :
    delta (supExpFunctor.{u, u} L) ≅
      ((Functor.const (Type u)).obj { l : L // l ≠ ⊥ }) ⨯ supExpFunctor.{u, u} L :=
  let H := localConstProd { l : L // l ≠ ⊥ } (supExpFunctor.{u, u} L)
  have hIso : delta (supExpFunctor.{u, u} L) ≅ H :=
    NatIso.ofComponents (fun X ↦ (deltaSupExpEquiv L X).toIso) fun {X Y} f ↦ by
      apply ConcreteCategory.hom_ext; intro φ
      refine Prod.ext (Subtype.ext (supExp_map_shift_inr f φ.1)) (funext fun y ↦ ?_)
      exact supExp_map_shift_inl f φ.1 y
  hIso ≪≫ localConstProdIso { l : L // l ≠ ⊥ } (supExpFunctor.{u, u} L)

/-- Pointwise equivalence for `delta (supExpFunctor.{u, 0} L)` when `L : Type`
(`Section4.tex:1033–1060`). -/
@[expose] def deltaSupExpEquivZero (L : Type) [CompleteLattice L] (X : Type u) :
    (delta (supExpFunctor.{u, 0} L)).obj X ≃
      ULift.{u} { l : L // l ≠ ⊥ } × (supExpFunctor.{u, 0} L).obj X where
  toFun φ :=
    (ULift.up ⟨φ.1 (.inr PUnit.unit),
        fun hbot ↦ φ.2 ((mem_range_supExp_shiftInclusion_iff X φ.1).2 hbot)⟩,
      fun x ↦ φ.1 (.inl x))
  invFun p :=
    ⟨Sum.elim p.2 (fun _ ↦ p.1.down.1),
      fun hmem ↦ p.1.down.2 ((mem_range_supExp_shiftInclusion_iff X _).1 hmem)⟩
  left_inv φ := delta_ext <| funext fun z ↦ by rcases z with x | ⟨⟩ <;> rfl
  right_inv _ := rfl

/-- Natural isomorphism `Δ[L^X] ≅ ULift L_* × L^X` for `L : Type` (`Section4.tex:1033–1060`). -/
noncomputable def deltaSupExpIsoZero (L : Type) [CompleteLattice L] :
    delta (supExpFunctor.{u, 0} L) ≅
      ((Functor.const (Type u)).obj (ULift.{u} { l : L // l ≠ ⊥ })) ⨯
        supExpFunctor.{u, 0} L :=
  let H := localConstProd (ULift.{u} { l : L // l ≠ ⊥ }) (supExpFunctor.{u, 0} L)
  have hIso : delta (supExpFunctor.{u, 0} L) ≅ H :=
    NatIso.ofComponents (fun X ↦ (deltaSupExpEquivZero L X).toIso) fun {X Y} f ↦ by
      apply ConcreteCategory.hom_ext; intro φ
      refine Prod.ext (congrArg ULift.up (Subtype.ext (supExp_map_shift_inr f φ.1)))
        (funext fun y ↦ ?_)
      exact supExp_map_shift_inl f φ.1 y
  hIso ≪≫ localConstProdIso (ULift.{u} { l : L // l ≠ ⊥ }) (supExpFunctor.{u, 0} L)

end SupExpDifference

section NormExpAndDirichletDifference

universe u w

/-- Characterization of the image of `(normExpFunctor L).map (shiftInclusion.app X)`. -/
theorem mem_range_normExp_shiftInclusion_iff {L : Type w} [CompleteLattice L] (X : Type u)
    (φ : (normExpFunctor.{u, w} L).obj (X ⊕ PUnit.{u + 1})) :
    φ ∈ Set.range ((normExpFunctor.{u, w} L).map (shiftInclusion.app X)) ↔
      φ.1 (.inr PUnit.unit) = ⊥ := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ?_, fun hbot ↦ ?_⟩
  · have hval : ((normExpFunctor.{u, w} L).map (shiftInclusion.app X) ψ).1 (.inr PUnit.unit) =
        φ.1 (.inr PUnit.unit) := congrArg (fun η ↦ η.1 (.inr PUnit.unit)) hψ
    rw [normExp_map_apply (shiftInclusion.app X) ψ (.inr PUnit.unit)] at hval
    rw [← hval]
    exact iSup_eq_bot.mpr fun a ↦ absurd a.2 Sum.inl_ne_inr
  · have hsup : (⨆ x : X, φ.1 (.inl x)) = ⊤ := by
      have h : iSup φ.1 = ⊤ := φ.2
      rw [iSup_sum_punit, hbot, sup_bot_eq] at h
      exact h
    refine ⟨⟨fun x ↦ φ.1 (.inl x), hsup⟩, Subtype.ext <| funext fun z ↦ ?_⟩
    rcases z with x | ⟨⟩
    · rw [normExp_map_apply (shiftInclusion.app X) ⟨fun y ↦ φ.1 (.inl y), hsup⟩ (.inl x)]
      exact le_antisymm
        (iSup_le fun a ↦ (congrArg (fun y ↦ φ.1 (.inl y)) (Sum.inl.inj a.2)).le)
        (le_iSup (fun a : { a : X // shiftInclusion.app X a = Sum.inl x } ↦ φ.1 (.inl a.1))
          ⟨x, rfl⟩)
    · rw [normExp_map_apply (shiftInclusion.app X) ⟨fun y ↦ φ.1 (.inl y), hsup⟩ (.inr PUnit.unit),
        hbot]
      exact iSup_eq_bot.mpr fun a ↦ absurd a.2 Sum.inl_ne_inr

private lemma sigma_diffNormExp_ext {L : Type w} [CompleteLattice L] {X : Type u}
    {a b : L} (hab : a = b)
    {c₁ : { l' : L // a ⊔ l' = ⊤ ∧ l' ≠ ⊥ }}
    {c₂ : { l' : L // b ⊔ l' = ⊤ ∧ l' ≠ ⊥ }} (hc : c₁.1 = c₂.1)
    {u : (normExpFunctor.{u, w} (Set.Iic a)).obj X}
    {v : (normExpFunctor.{u, w} (Set.Iic b)).obj X}
    (h : ∀ x, (u.1 x : L) = (v.1 x : L)) :
    (⟨a, c₁, u⟩ : Σ l : L, { l' : L // l ⊔ l' = ⊤ ∧ l' ≠ ⊥ } ×
      (normExpFunctor.{u, w} (Set.Iic l)).obj X) = ⟨b, c₂, v⟩ := by
  subst hab
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext hc)
    (Subtype.ext (funext fun x ↦ Subtype.ext (h x)))))

private lemma sigma_diffNormExpZero_ext {L : Type} [CompleteLattice L] {X : Type u}
    {a b : L} (hab : a = b)
    {c₁ : ULift.{u} { l' : L // a ⊔ l' = ⊤ ∧ l' ≠ ⊥ }}
    {c₂ : ULift.{u} { l' : L // b ⊔ l' = ⊤ ∧ l' ≠ ⊥ }} (hc : c₁.down.1 = c₂.down.1)
    {u : (normExpFunctor.{u, 0} (Set.Iic a)).obj X}
    {v : (normExpFunctor.{u, 0} (Set.Iic b)).obj X}
    (h : ∀ x, (u.1 x : L) = (v.1 x : L)) :
    (⟨a, c₁, u⟩ : Σ l : L, ULift.{u} { l' : L // l ⊔ l' = ⊤ ∧ l' ≠ ⊥ } ×
      (normExpFunctor.{u, 0} (Set.Iic l)).obj X) = ⟨b, c₂, v⟩ := by
  subst hab
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (congrArg ULift.up (Subtype.ext hc))
    (Subtype.ext (funext fun x ↦ Subtype.ext (h x)))))

/-- Pointwise equivalence
`(delta (normExpFunctor L)).obj X ≃ Σ l : L, C_l × (normExpFunctor (Set.Iic l)).obj X`
(`Section4.tex:1068–1090`). -/
def deltaNormExpEquiv (L : Type u) [CompleteLattice L] (X : Type u) :
    (delta (normExpFunctor.{u, u} L)).obj X ≃
      Σ l : L, { l' : L // l ⊔ l' = ⊤ ∧ l' ≠ ⊥ } ×
        (normExpFunctor.{u, u} (Set.Iic l)).obj X where
  toFun φ :=
    let l : L := ⨆ x : X, φ.1.1 (.inl x)
    let l' : L := φ.1.1 (.inr PUnit.unit)
    ⟨l,
      ⟨l', (iSup_sum_punit φ.1.1).symm.trans φ.1.2,
        fun hbot ↦ φ.2 ((mem_range_normExp_shiftInclusion_iff X φ.1).2 hbot)⟩,
      ⟨fun x ↦ ⟨φ.1.1 (.inl x), le_iSup (fun y ↦ φ.1.1 (.inl y)) x⟩,
        Subtype.ext (by simp [Set.Iic.coe_iSup, l])⟩⟩
  invFun p :=
    ⟨⟨Sum.elim (fun x ↦ (p.2.2.1 x).1) (fun _ ↦ p.2.1.1), by
        have hl : (⨆ x : X, (p.2.2.1 x).1) = p.1 :=
          (Set.Iic.coe_iSup p.2.2.1).symm.trans (congrArg Subtype.val p.2.2.2)
        exact (iSup_sum_punit _).trans ((congrArg (· ⊔ p.2.1.1) hl).trans p.2.1.2.1)⟩,
      fun hmem ↦ p.2.1.2.2 ((mem_range_normExp_shiftInclusion_iff X _).1 hmem)⟩
  left_inv φ := delta_ext <| Subtype.ext <| funext fun z ↦ by rcases z with x | ⟨⟩ <;> rfl
  right_inv p :=
    have hl : (⨆ x : X, (p.2.2.1 x).1) = p.1 :=
      (Set.Iic.coe_iSup p.2.2.1).symm.trans (congrArg Subtype.val p.2.2.2)
    sigma_diffNormExp_ext hl rfl fun _ ↦ rfl

private lemma deltaNormExpEquiv_naturality (L : Type u) [CompleteLattice L] {X Y : Type u}
    (f : X ⟶ Y) (φ : (delta (normExpFunctor.{u, u} L)).obj X) :
    deltaNormExpEquiv L Y ((delta (normExpFunctor.{u, u} L)).map f φ) =
      ⟨(deltaNormExpEquiv L X φ).1, (deltaNormExpEquiv L X φ).2.1,
        (normExpFunctor.{u, u} (Set.Iic (deltaNormExpEquiv L X φ).1)).map f
          (deltaNormExpEquiv L X φ).2.2⟩ := by
  have hl :
      (⨆ y : Y, ((delta (normExpFunctor.{u, u} L)).map f φ).1.1 (.inl y)) =
        ⨆ x : X, φ.1.1 (.inl x) := by
    simp only [delta_map_apply]
    refine le_antisymm (iSup_le fun y ↦ iSup_le fun a ↦ ?_) (iSup_le fun x ↦ ?_)
    · rcases a with ⟨x | ⟨⟩, ha⟩
      · exact le_iSup (fun z : X ↦ φ.1.1 (.inl z)) x
      · exact absurd ha Sum.inr_ne_inl
    · exact le_iSup_of_le (f x) (le_iSup (fun a :
        { a : X ⊕ PUnit.{u + 1} // shiftFunctor.map f a = Sum.inl (f x) } ↦ φ.1.1 a.1)
        ⟨.inl x, rfl⟩)
  have hinr : ((delta (normExpFunctor.{u, u} L)).map f φ).1.1 (.inr PUnit.unit) =
      φ.1.1 (.inr PUnit.unit) :=
    supExp_map_shift_inr f φ.1.1
  dsimp only [deltaNormExpEquiv]
  refine sigma_diffNormExp_ext hl hinr fun y ↦ ?_
  exact (supExp_map_shift_inl f φ.1.1 y).trans
    (Set.Iic.coe_iSup fun a : { a : X // f a = y } ↦
      (⟨φ.1.1 (.inl a.1), le_iSup (fun z ↦ φ.1.1 (.inl z)) a.1⟩ :
        Set.Iic (⨆ x : X, φ.1.1 (.inl x)))).symm

/-- Natural isomorphism `Δ[L^{[X]}] ≅ ∑_{l ∈ L} C_l · D(l)^{[X]}` for `L : Type u`
(`Section4.tex:1068–1090`). -/
noncomputable def deltaNormExpIso (L : Type u) [CompleteLattice L] :
    delta (normExpFunctor.{u, u} L) ≅
      ∐ fun l : L ↦
        ((Functor.const (Type u)).obj { l' : L // l ⊔ l' = ⊤ ∧ l' ≠ ⊥ }) ⨯
          normExpFunctor.{u, u} (Set.Iic l) :=
  let F (l : L) :=
    localConstProd { l' : L // l ⊔ l' = ⊤ ∧ l' ≠ ⊥ } (normExpFunctor.{u, u} (Set.Iic l))
  have iso₀ : delta (normExpFunctor.{u, u} L) ≅ ∐ F :=
    sigmaIsoCoprod F (delta (normExpFunctor.{u, u} L))
      (fun X ↦ (deltaNormExpEquiv L X).symm)
      fun {X Y} f l ⟨c, ψ⟩ ↦ by
        apply (deltaNormExpEquiv L Y).injective
        change (deltaNormExpEquiv L Y) ((delta (normExpFunctor.{u, u} L)).map f
            ((deltaNormExpEquiv L X).symm ⟨l, c, ψ⟩)) =
          (deltaNormExpEquiv L Y) ((deltaNormExpEquiv L Y).symm
            ⟨l, c, (normExpFunctor.{u, u} (Set.Iic l)).map f ψ⟩)
        rw [deltaNormExpEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  iso₀ ≪≫ HasColimit.isoOfNatIso (Discrete.natIso fun ⟨l⟩ ↦ localConstProdIso _ _)

/-- Pointwise equivalence for `delta (normExpFunctor.{u, 0} L)` when `L : Type`
(`Section4.tex:1068–1090`). -/
def deltaNormExpEquivZero (L : Type) [CompleteLattice L] (X : Type u) :
    (delta (normExpFunctor.{u, 0} L)).obj X ≃
      Σ l : L, ULift.{u} { l' : L // l ⊔ l' = ⊤ ∧ l' ≠ ⊥ } ×
        (normExpFunctor.{u, 0} (Set.Iic l)).obj X where
  toFun φ :=
    let l : L := ⨆ x : X, φ.1.1 (.inl x)
    let l' : L := φ.1.1 (.inr PUnit.unit)
    ⟨l,
      ULift.up ⟨l', (iSup_sum_punit φ.1.1).symm.trans φ.1.2,
        fun hbot ↦ φ.2 ((mem_range_normExp_shiftInclusion_iff X φ.1).2 hbot)⟩,
      ⟨fun x ↦ ⟨φ.1.1 (.inl x), le_iSup (fun y ↦ φ.1.1 (.inl y)) x⟩,
        Subtype.ext (by simp [Set.Iic.coe_iSup, l])⟩⟩
  invFun p :=
    ⟨⟨Sum.elim (fun x ↦ (p.2.2.1 x).1) (fun _ ↦ p.2.1.down.1), by
        have hl : (⨆ x : X, (p.2.2.1 x).1) = p.1 :=
          (Set.Iic.coe_iSup p.2.2.1).symm.trans (congrArg Subtype.val p.2.2.2)
        exact (iSup_sum_punit _).trans ((congrArg (· ⊔ p.2.1.down.1) hl).trans p.2.1.down.2.1)⟩,
      fun hmem ↦ p.2.1.down.2.2 ((mem_range_normExp_shiftInclusion_iff X _).1 hmem)⟩
  left_inv φ := delta_ext <| Subtype.ext <| funext fun z ↦ by rcases z with x | ⟨⟩ <;> rfl
  right_inv p :=
    have hl : (⨆ x : X, (p.2.2.1 x).1) = p.1 :=
      (Set.Iic.coe_iSup p.2.2.1).symm.trans (congrArg Subtype.val p.2.2.2)
    sigma_diffNormExpZero_ext hl rfl fun _ ↦ rfl

private lemma deltaNormExpEquivZero_naturality (L : Type) [CompleteLattice L] {X Y : Type u}
    (f : X ⟶ Y) (φ : (delta (normExpFunctor.{u, 0} L)).obj X) :
    deltaNormExpEquivZero L Y ((delta (normExpFunctor.{u, 0} L)).map f φ) =
      ⟨(deltaNormExpEquivZero L X φ).1, (deltaNormExpEquivZero L X φ).2.1,
        (normExpFunctor.{u, 0} (Set.Iic (deltaNormExpEquivZero L X φ).1)).map f
          (deltaNormExpEquivZero L X φ).2.2⟩ := by
  have hl :
      (⨆ y : Y, ((delta (normExpFunctor.{u, 0} L)).map f φ).1.1 (.inl y)) =
        ⨆ x : X, φ.1.1 (.inl x) := by
    simp only [delta_map_apply]
    refine le_antisymm (iSup_le fun y ↦ iSup_le fun a ↦ ?_) (iSup_le fun x ↦ ?_)
    · rcases a with ⟨x | ⟨⟩, ha⟩
      · exact le_iSup (fun z : X ↦ φ.1.1 (.inl z)) x
      · exact absurd ha Sum.inr_ne_inl
    · exact le_iSup_of_le (f x) (le_iSup (fun a :
        { a : X ⊕ PUnit.{u + 1} // shiftFunctor.map f a = Sum.inl (f x) } ↦ φ.1.1 a.1)
        ⟨.inl x, rfl⟩)
  have hinr : ((delta (normExpFunctor.{u, 0} L)).map f φ).1.1 (.inr PUnit.unit) =
      φ.1.1 (.inr PUnit.unit) :=
    supExp_map_shift_inr f φ.1.1
  dsimp only [deltaNormExpEquivZero]
  refine sigma_diffNormExpZero_ext hl hinr fun y ↦ ?_
  exact (supExp_map_shift_inl f φ.1.1 y).trans
    (Set.Iic.coe_iSup fun a : { a : X // f a = y } ↦
      (⟨φ.1.1 (.inl a.1), le_iSup (fun z ↦ φ.1.1 (.inl z)) a.1⟩ :
        Set.Iic (⨆ x : X, φ.1.1 (.inl x)))).symm

/-- Natural isomorphism `Δ[L^{[X]}] ≅ ∑_{l ∈ L} ULift C_l · D(l)^{[X]}` for `L : Type`
(`Section4.tex:1068–1090`). -/
noncomputable def deltaNormExpIsoZero (L : Type) [CompleteLattice L] :
    delta (normExpFunctor.{u, 0} L) ≅
      ∐ fun l : L ↦
        ((Functor.const (Type u)).obj (ULift.{u} { l' : L // l ⊔ l' = ⊤ ∧ l' ≠ ⊥ })) ⨯
          normExpFunctor.{u, 0} (Set.Iic l) :=
  let F (l : L) :=
    localConstProd (ULift.{u} { l' : L // l ⊔ l' = ⊤ ∧ l' ≠ ⊥ })
      (normExpFunctor.{u, 0} (Set.Iic l))
  have iso₀ : delta (normExpFunctor.{u, 0} L) ≅ ∐ F :=
    sigmaIsoCoprod F (delta (normExpFunctor.{u, 0} L))
      (fun X ↦ (deltaNormExpEquivZero L X).symm)
      fun {X Y} f l ⟨c, ψ⟩ ↦ by
        apply (deltaNormExpEquivZero L Y).injective
        change (deltaNormExpEquivZero L Y) ((delta (normExpFunctor.{u, 0} L)).map f
            ((deltaNormExpEquivZero L X).symm ⟨l, c, ψ⟩)) =
          (deltaNormExpEquivZero L Y) ((deltaNormExpEquivZero L Y).symm
            ⟨l, c, (normExpFunctor.{u, 0} (Set.Iic l)).map f ψ⟩)
        rw [deltaNormExpEquivZero_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  iso₀ ≪≫ HasColimit.isoOfNatIso (Discrete.natIso fun ⟨l⟩ ↦ localConstProdIso _ _)

/-- Index type for the difference of a Dirichlet functor (`Section4.tex:1093–1097`). -/
abbrev DirichletDiffIndex (I : Type u) (L : I → Type u)
    [∀ i, CompleteLattice (L i)] : Type u :=
  Σ (i : I) (l : L i), { l' : L i // l ⊔ l' = ⊤ ∧ l' ≠ ⊥ }

/-- Lattice family for the difference of `dirichletFunctor L` (`Section4.tex:1093–1097`). -/
abbrev dirichletDiffFamily (I : Type u) (L : I → Type u)
    [∀ i, CompleteLattice (L i)] :
    DirichletDiffIndex I L → Type u :=
  fun p ↦ Set.Iic p.2.1

private noncomputable def deltaDirichletEquiv (I : Type u) (L : I → Type u)
    [∀ i, CompleteLattice (L i)] (X : Type u) :
    (dirichletFunctor.{u, u, u} (dirichletDiffFamily I L)).obj X ≃
      Σ i : I, (delta (normExpFunctor.{u, u} (L i))).obj X where
  toFun p := ⟨p.1.1, (deltaNormExpEquiv (L p.1.1) X).symm ⟨p.1.2.1, p.1.2.2, p.2⟩⟩
  invFun q :=
    let r := deltaNormExpEquiv (L q.1) X q.2
    ⟨⟨q.1, r.1, r.2.1⟩, r.2.2⟩
  left_inv := fun ⟨⟨i, l, l'⟩, φ⟩ ↦ by
    have hMk : ∀ (w : Σ a : L i, { a' : L i // a ⊔ a' = ⊤ ∧ a' ≠ ⊥ } ×
        (normExpFunctor.{u, u} (Set.Iic a)).obj X),
        w = ⟨l, l', φ⟩ →
        (⟨⟨i, w.1, w.2.1⟩, w.2.2⟩ :
          (dirichletFunctor.{u, u, u} (dirichletDiffFamily I L)).obj X) = ⟨⟨i, l, l'⟩, φ⟩ := by
      rintro w rfl; rfl
    exact hMk _ ((deltaNormExpEquiv (L i) X).apply_symm_apply ⟨l, l', φ⟩)
  right_inv := fun ⟨i, ψ⟩ ↦
    congrArg (Sigma.mk i) ((deltaNormExpEquiv (L i) X).symm_apply_apply ψ)

/-- Explicit natural isomorphism expressing `delta (dirichletFunctor L)` as a Dirichlet functor
(`Section4.tex:1093–1097`). -/
noncomputable def deltaDirichletFunctorIso (I : Type u) (L : I → Type u)
    [∀ i, CompleteLattice (L i)] :
    delta (dirichletFunctor.{u, u, u} L) ≅
      dirichletFunctor.{u, u, u} (dirichletDiffFamily I L) :=
  deltaOfSigmaEquiv (fun i : I ↦ normExpFunctor.{u, u} (L i))
    (dirichletFunctor.{u, u, u} L) (dirichletFunctor.{u, u, u} (dirichletDiffFamily I L))
    (fun _ ↦ Equiv.refl _) (fun _ _ _ ↦ rfl) (deltaDirichletEquiv I L)
    fun {X Y} f ⟨⟨i, l, l'⟩, φ⟩ ↦ by
      refine congrArg (Sigma.mk i) ?_
      apply (deltaNormExpEquiv (L i) Y).injective
      change deltaNormExpEquiv (L i) Y
          ((deltaNormExpEquiv (L i) Y).symm
            ⟨l, l', (normExpFunctor.{u, u} (Set.Iic l)).map f φ⟩) =
        deltaNormExpEquiv (L i) Y ((delta (normExpFunctor.{u, u} (L i))).map f
          ((deltaNormExpEquiv (L i) X).symm ⟨l, l', φ⟩))
      rw [Equiv.apply_symm_apply, deltaNormExpEquiv_naturality, Equiv.apply_symm_apply]

/-- Closure of Dirichlet functors under `delta` (`Section4.tex:1093–1097`). -/
theorem dirichletFunctor_delta_closed {I : Type u} (L : I → Type u)
    [∀ i, CompleteLattice (L i)] :
    ∃ (I' : Type u) (L' : I' → Type u) (_ : ∀ i', CompleteLattice (L' i')),
      Nonempty (delta (dirichletFunctor.{u, u, u} L) ≅ dirichletFunctor.{u, u, u} L') :=
  ⟨DirichletDiffIndex I L, dirichletDiffFamily I L, inferInstance,
    ⟨deltaDirichletFunctorIso I L⟩⟩

end NormExpAndDirichletDifference

section JoinIrreducibleTopAndOrdinals

universe u w₁ w₂

private noncomputable def sigmaCongrIso {ι : Type w₁} {κ : Type w₂}
    [HasColimitsOfShape (Discrete ι) (Type u)]
    [HasColimitsOfShape (Discrete κ) (Type u)]
    {F : ι → Type u ⥤ Type u} {G : κ → Type u ⥤ Type u} (e : ι ≃ κ)
    (h : ∀ i : ι, F i ≅ G (e i)) : ∐ F ≅ ∐ G where
  hom := Sigma.desc fun i ↦ (h i).hom ≫ Sigma.ι G (e i)
  inv := Sigma.desc fun k ↦
    eqToHom (congrArg G (e.apply_symm_apply k).symm) ≫
      (h (e.symm k)).inv ≫ Sigma.ι F (e.symm k)
  hom_inv_id := Sigma.hom_ext _ _ fun i ↦ by
    simp only [Category.assoc, Sigma.ι_comp_desc_assoc, Category.comp_id]
    rw [Sigma.ι_comp_desc]
    have hinv : ∀ {a b : ι} (hab : a = b) (heq : e a = e b),
        (h a).hom ≫ eqToHom (congrArg G heq) ≫ (h b).inv ≫ Sigma.ι F b = Sigma.ι F a := by
      rintro a _ rfl _; simp
    exact hinv (e.symm_apply_apply i).symm (e.apply_symm_apply (e i)).symm
  inv_hom_id := Sigma.hom_ext _ _ fun k ↦ by
    simp only [Sigma.ι_comp_desc_assoc, Category.assoc, Category.comp_id]
    rw [Sigma.ι_comp_desc, Iso.inv_hom_id_assoc]
    have hinv : ∀ {a b : κ} (hab : a = b),
        eqToHom (congrArg G hab.symm) ≫ Sigma.ι G a = Sigma.ι G b := by
      rintro a _ rfl; simp
    exact hinv (e.apply_symm_apply k)

private noncomputable def sigmaSplitAtIso {α : Type w₁} (a₀ : α)
    [HasColimitsOfShape (Discrete α) (Type u)]
    [HasColimitsOfShape (Discrete { a : α // a ≠ a₀ }) (Type u)]
    (G : α → Type u ⥤ Type u) :
    ∐ G ≅ G a₀ ⨿ ∐ (fun a : { a : α // a ≠ a₀ } ↦ G a.1) where
  hom := by
    classical
    exact Sigma.desc fun a ↦
      if h : a = a₀ then eqToHom (congrArg G h) ≫ coprod.inl
      else Sigma.ι (fun b : { a : α // a ≠ a₀ } ↦ G b.1) ⟨a, h⟩ ≫ coprod.inr
  inv := coprod.desc (Sigma.ι G a₀) (Sigma.desc fun b ↦ Sigma.ι G b.1)
  hom_inv_id := by
    classical
    refine Sigma.hom_ext _ _ fun a ↦ ?_
    simp only [Category.comp_id]
    rw [Sigma.ι_comp_desc_assoc]
    by_cases h : a = a₀
    · subst h; simp
    · simp [h]
  inv_hom_id := by
    classical
    refine coprod.hom_ext ?_ (Sigma.hom_ext _ _ fun b ↦ ?_)
    · simp
    · simp [b.2]

private noncomputable def constProdPUnitIso (F : Type u ⥤ Type u) :
    ((Functor.const (Type u)).obj PUnit.{u + 1}) ⨯ F ≅ F :=
  (localConstProdIso PUnit.{u + 1} F).symm ≪≫
    NatIso.ofComponents (fun X ↦ (Equiv.punitProd (F.obj X)).toIso) fun _ ↦ rfl

private noncomputable def prodConstIsoOfEquiv {C D : Type u} (e : C ≃ D) (F : Type u ⥤ Type u) :
    ((Functor.const (Type u)).obj C) ⨯ F ≅ ((Functor.const (Type u)).obj D) ⨯ F :=
  prod.mapIso (NatIso.ofComponents (fun _ ↦ e.toIso) fun _ ↦ rfl) (Iso.refl F)

/-- `\label{Cor-DeltaOrd}` (1) (`Section4.tex:1103–1107`): when `⊤` is join-irreducible in `L`,
`Δ[L^{[X]}] ≅ L_* · L^{[X]} + ∑_{l ≠ ⊤} D(l)^{[X]}`. -/
noncomputable def deltaNormExpOfIsJoinIrredTop (L : Type u) [CompleteLattice L]
    (hirr : ∀ a b : L, a ⊔ b = ⊤ → a = ⊤ ∨ b = ⊤) :
    delta (normExpFunctor.{u, u} L) ≅
      (((Functor.const (Type u)).obj { l' : L // l' ≠ ⊥ }) ⨯ normExpFunctor.{u, u} L) ⨿
        ∐ fun l : { l : L // l ≠ ⊤ } ↦ normExpFunctor.{u, u} (Set.Iic l.1) := by
  let G (l : L) : Type u ⥤ Type u :=
    ((Functor.const (Type u)).obj { l' : L // l ⊔ l' = ⊤ ∧ l' ≠ ⊥ }) ⨯
      normExpFunctor.{u, u} (Set.Iic l)
  have eTopC : { l' : L // (⊤ : L) ⊔ l' = ⊤ ∧ l' ≠ ⊥ } ≃ { l' : L // l' ≠ ⊥ } :=
    { toFun := fun l' ↦ ⟨l'.1, l'.2.2⟩
      invFun := fun l' ↦ ⟨l'.1, top_sup_eq l'.1, l'.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have eTop : G ⊤ ≅ ((Functor.const (Type u)).obj { l' : L // l' ≠ ⊥ }) ⨯
      normExpFunctor.{u, u} L :=
    prod.mapIso (NatIso.ofComponents (fun _ ↦ eTopC.toIso) fun _ ↦ rfl)
      (normExpFunctorIsoOfOrderIso.{u, u} (downsetOrderIsoTop (isTop_top : IsTop (⊤ : L))))
  have eNonTop (l : { l : L // l ≠ ⊤ }) :
      G l.1 ≅ normExpFunctor.{u, u} (Set.Iic l.1) :=
    let eC : { l' : L // l.1 ⊔ l' = ⊤ ∧ l' ≠ ⊥ } ≃ PUnit.{u + 1} :=
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦ ⟨⊤, sup_top_eq l.1, fun h ↦
          l.2 (le_antisymm le_top (le_trans (le_of_eq h) bot_le))⟩
        left_inv := fun ⟨l', hlSup, _⟩ ↦ Subtype.ext ((hirr l.1 l' hlSup).resolve_left l.2).symm
        right_inv := fun ⟨⟩ ↦ rfl }
    prodConstIsoOfEquiv eC _ ≪≫ constProdPUnitIso _
  exact deltaNormExpIso L ≪≫ sigmaSplitAtIso (⊤ : L) G ≪≫
    coprod.mapIso eTop (sigmaCongrIso (Equiv.refl _) eNonTop)

/-- Universe-`0` companion of `\label{Cor-DeltaOrd}` (1) for `L : Type`
(`Section4.tex:1103–1107`). -/
noncomputable def deltaNormExpZeroOfIsJoinIrredTop (L : Type) [CompleteLattice L]
    (hirr : ∀ a b : L, a ⊔ b = ⊤ → a = ⊤ ∨ b = ⊤) :
    delta (normExpFunctor.{u, 0} L) ≅
      (((Functor.const (Type u)).obj (ULift.{u} { l' : L // l' ≠ ⊥ })) ⨯
          normExpFunctor.{u, 0} L) ⨿
        ∐ fun l : { l : L // l ≠ ⊤ } ↦ normExpFunctor.{u, 0} (Set.Iic l.1) := by
  let G (l : L) : Type u ⥤ Type u :=
    ((Functor.const (Type u)).obj (ULift.{u} { l' : L // l ⊔ l' = ⊤ ∧ l' ≠ ⊥ })) ⨯
      normExpFunctor.{u, 0} (Set.Iic l)
  have eTopC : ULift.{u} { l' : L // (⊤ : L) ⊔ l' = ⊤ ∧ l' ≠ ⊥ } ≃
      ULift.{u} { l' : L // l' ≠ ⊥ } :=
    Equiv.ulift.trans <|
      ({ toFun := fun l' ↦ ⟨l'.1, l'.2.2⟩
         invFun := fun l' ↦ ⟨l'.1, top_sup_eq l'.1, l'.2⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl } :
        { l' : L // (⊤ : L) ⊔ l' = ⊤ ∧ l' ≠ ⊥ } ≃ { l' : L // l' ≠ ⊥ }).trans Equiv.ulift.symm
  have eTop : G ⊤ ≅ ((Functor.const (Type u)).obj (ULift.{u} { l' : L // l' ≠ ⊥ })) ⨯
      normExpFunctor.{u, 0} L :=
    prod.mapIso (NatIso.ofComponents (fun _ ↦ eTopC.toIso) fun _ ↦ rfl)
      (normExpFunctorIsoOfOrderIso.{u, 0} (downsetOrderIsoTop (isTop_top : IsTop (⊤ : L))))
  have eNonTop (l : { l : L // l ≠ ⊤ }) :
      G l.1 ≅ normExpFunctor.{u, 0} (Set.Iic l.1) :=
    let eC : ULift.{u} { l' : L // l.1 ⊔ l' = ⊤ ∧ l' ≠ ⊥ } ≃ PUnit.{u + 1} :=
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦
          ULift.up ⟨⊤, sup_top_eq l.1, fun h ↦
            l.2 (le_antisymm le_top (le_trans (le_of_eq h) bot_le))⟩
        left_inv := fun ⟨⟨l', hlSup, _⟩⟩ ↦
          congrArg ULift.up (Subtype.ext ((hirr l.1 l' hlSup).resolve_left l.2).symm)
        right_inv := fun ⟨⟩ ↦ rfl }
    prodConstIsoOfEquiv eC _ ≪≫ constProdPUnitIso _
  exact deltaNormExpIsoZero L ≪≫ sigmaSplitAtIso (⊤ : L) G ≪≫
    coprod.mapIso eTop (sigmaCongrIso (Equiv.refl _) eNonTop)

private def finNeBotEquiv (n : ℕ) : { l' : Fin (n + 1) // l' ≠ ⊥ } ≃ Fin n where
  toFun l' := ⟨l'.1.val - 1, by
    have h0 : l'.1.val ≠ 0 := fun hv ↦ l'.2 (Fin.ext hv)
    omega⟩
  invFun k := ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, fun h ↦ by
    have hv := congrArg Fin.val h
    change k.val + 1 = 0 at hv
    omega⟩
  left_inv l' := Subtype.ext (Fin.ext (by
    have h0 : l'.1.val ≠ 0 := fun hv ↦ l'.2 (Fin.ext hv)
    dsimp only
    omega))
  right_inv k := Fin.ext (by simp)

private def finNeTopEquiv (n : ℕ) : { l : Fin (n + 1) // l ≠ ⊤ } ≃ Fin n where
  toFun l := ⟨l.1.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp l.1.isLt) fun h ↦
    l.2 (Fin.ext (by simpa [Fin.top_eq_last] using h))⟩
  invFun k := ⟨⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, fun h ↦
    ne_of_lt k.isLt (by simpa [Fin.top_eq_last] using congrArg Fin.val h)⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl

/-- `\label{Cor-DeltaOrd}` (2) (`Section4.tex:1110–1113`):
`Δ[n^{[X]}] ≅ (n - 1) · n^{[X]} + (n - 1)^{[X]} + ... + 1^{[X]}` (with `n` encoded as
`Fin (n + 1)`). -/
noncomputable def deltaNormExpFinOrdIso (n : ℕ) :
    delta (normExpFunctor.{u, 0} (Fin (n + 1))) ≅
      (((Functor.const (Type u)).obj (ULift.{u} (Fin n))) ⨯
          normExpFunctor.{u, 0} (Fin (n + 1))) ⨿
        ∐ fun k : Fin n ↦ normExpFunctor.{u, 0} (Fin (k.1 + 1)) := by
  have hirr : ∀ a b : Fin (n + 1), a ⊔ b = ⊤ → a = ⊤ ∨ b = ⊤ := fun a b hab ↦ by
    rcases le_total a b with h | h
    · exact Or.inr (by simpa [sup_of_le_right h] using hab)
    · exact Or.inl (by simpa [sup_of_le_left h] using hab)
  have eFst :
      ((Functor.const (Type u)).obj (ULift.{u} { l' : Fin (n + 1) // l' ≠ ⊥ })) ⨯
          normExpFunctor.{u, 0} (Fin (n + 1)) ≅
        ((Functor.const (Type u)).obj (ULift.{u} (Fin n))) ⨯
          normExpFunctor.{u, 0} (Fin (n + 1)) :=
    prodConstIsoOfEquiv (Equiv.ulift.trans ((finNeBotEquiv n).trans Equiv.ulift.symm)) _
  have eSnd :
      (∐ fun l : { l : Fin (n + 1) // l ≠ ⊤ } ↦ normExpFunctor.{u, 0} (Set.Iic l.1)) ≅
        ∐ fun k : Fin n ↦ normExpFunctor.{u, 0} (Fin (k.1 + 1)) :=
    sigmaCongrIso (finNeTopEquiv n) fun l ↦
      normExpFunctorIsoOfOrderIso.{u, 0} (downsetFinOrderIso l.1)
  exact deltaNormExpZeroOfIsJoinIrredTop (Fin (n + 1)) hirr ≪≫ coprod.mapIso eFst eSnd

private noncomputable def normExpFinOneIsoConst :
    normExpFunctor.{u, 0} (Fin 1) ≅ (Functor.const (Type u)).obj PUnit.{u + 1} :=
  NatIso.ofComponents
    (fun X ↦
      ({ toFun := fun _ ↦ PUnit.unit
         invFun := fun _ ↦ ⟨fun _ ↦ 0, Subsingleton.elim _ _⟩
         left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _)
         right_inv := fun ⟨⟩ ↦ rfl } :
        (normExpFunctor.{u, 0} (Fin 1)).obj X ≃ PUnit.{u + 1}).toIso)
    fun _ ↦ rfl

private lemma primeCounting_eq_succ_primeCounting' {p : ℕ} (hp : p.Prime) :
    Nat.primeCounting p = Nat.primeCounting' p + 1 := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesBelow_card_eq_primeCounting',
    Nat.primesLE, Nat.primesBelow_succ, ite_eq_left_iff.mpr fun h ↦ absurd hp h,
    Finset.card_insert_of_notMem (Nat.notMem_primesBelow p)]

private lemma primeCounting_primesBelow_orderIso {p : ℕ} (hcard : (Nat.primesBelow p).card =
    Nat.primeCounting' p) (j : Fin (Nat.primeCounting' p)) :
    Nat.primeCounting ((Nat.primesBelow p).orderIsoOfFin hcard j).1 = j.1 + 1 := by
  let e := (Nat.primesBelow p).orderIsoOfFin hcard
  let q := (e j).1
  have hq : q ∈ Nat.primesBelow p := (e j).2
  have hqp : q < p := Nat.lt_of_mem_primesBelow hq
  rw [← Nat.primesLE_card_eq_primeCounting]
  let f : { i : Fin (Nat.primeCounting' p) // i ≤ j } ≃ Nat.primesLE q :=
    { toFun := fun i ↦ ⟨(e i.1).1, Nat.mem_primesLE.mpr ⟨e.monotone i.2,
        Nat.prime_of_mem_primesBelow (e i.1).2⟩⟩
      invFun := fun r ↦
        let hrp : r.1 ∈ Nat.primesBelow p :=
          Nat.mem_primesBelow.mpr ⟨lt_of_le_of_lt (Nat.le_of_mem_primesLE r.2) hqp,
            Nat.prime_of_mem_primesLE r.2⟩
        ⟨e.symm ⟨r.1, hrp⟩, e.symm_apply_le.mpr (Nat.le_of_mem_primesLE r.2)⟩
      left_inv := fun i ↦ Subtype.ext (e.symm_apply_apply i.1)
      right_inv := fun r ↦
        Subtype.ext (congrArg (fun x : Nat.primesBelow p ↦ x.1) (e.apply_symm_apply _)) }
  have hf : Fintype.card { i : Fin (Nat.primeCounting' p) // i ≤ j } = j.1 + 1 := by
    refine Fintype.card_congr
      ({ toFun := fun i ↦ ⟨i.1.1, Nat.lt_succ_of_le i.2⟩
         invFun := fun k ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 (Nat.succ_le_of_lt j.isLt)⟩,
           Nat.le_of_lt_succ k.2⟩
         left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
         right_inv := fun _ ↦ Fin.ext rfl } :
        { i : Fin (Nat.primeCounting' p) // i ≤ j } ≃ Fin (j.1 + 1)) |>.trans (Fintype.card_fin _)
  rw [← Fintype.card_coe (Nat.primesLE q)]
  exact (Fintype.card_congr f).symm.trans hf

/-- `\label{Cor-DeltaOrd}` (3) (`Section4.tex:1117–1119`):
`Δ[p_*^{[X]}] ≅ π(p) · p_*^{[X]} + ∑_{q < p prime} q_*^{[X]} + 1`. -/
noncomputable def deltaNormExpNatStarPrimeIso (p : ℕ) (hp : p.Prime) :
    delta (normExpFunctor.{u, 0} (NatStar ⟨p, hp.pos⟩)) ≅
      (((Functor.const (Type u)).obj (ULift.{u} (Fin (Nat.primeCounting p)))) ⨯
          normExpFunctor.{u, 0} (NatStar ⟨p, hp.pos⟩)) ⨿
        (∐ fun q : { q : ℕ // q.Prime ∧ q < p } ↦
          normExpFunctor.{u, 0} (NatStar ⟨q.1, q.2.1.pos⟩)) ⨿
        (Functor.const (Type u)).obj PUnit.{u + 1} := by
  have eNatP : NatStar ⟨p, hp.pos⟩ ≃o Fin (Nat.primeCounting p + 1) :=
    (natStarPrimeIso hp).trans (@primeStarOrderIso p ⟨hp.ne_zero⟩)
  have isoP : normExpFunctor.{u, 0} (NatStar ⟨p, hp.pos⟩) ≅
      normExpFunctor.{u, 0} (Fin (Nat.primeCounting p + 1)) :=
    normExpFunctorIsoOfOrderIso.{u, 0} eNatP
  have eFst :
      ((Functor.const (Type u)).obj (ULift.{u} (Fin (Nat.primeCounting p)))) ⨯
          normExpFunctor.{u, 0} (Fin (Nat.primeCounting p + 1)) ≅
        ((Functor.const (Type u)).obj (ULift.{u} (Fin (Nat.primeCounting p)))) ⨯
          normExpFunctor.{u, 0} (NatStar ⟨p, hp.pos⟩) :=
    prod.mapIso (Iso.refl _) isoP.symm
  have hcard : (Nat.primesBelow p).card = Nat.primeCounting' p :=
    Nat.primesBelow_card_eq_primeCounting' p
  let ordP := (Nat.primesBelow p).orderIsoOfFin hcard
  let eIdx : Fin (Nat.primeCounting p) ≃ Unit ⊕ { q : ℕ // q.Prime ∧ q < p } :=
    (Fin.castOrderIso (primeCounting_eq_succ_primeCounting' hp)).toEquiv.trans
      { toFun := fun k ↦ Fin.cases (.inl ())
          (fun j ↦ .inr ⟨(ordP j).1, Nat.prime_of_mem_primesBelow (ordP j).2,
            Nat.lt_of_mem_primesBelow (ordP j).2⟩) k
        invFun := fun
          | .inl _ => 0
          | .inr q => (ordP.symm ⟨q.1, Nat.mem_primesBelow.mpr ⟨q.2.2, q.2.1⟩⟩).succ
        left_inv := fun k ↦ Fin.cases rfl (fun j ↦ by
          dsimp only [Fin.cases_succ]
          exact congrArg Fin.succ (ordP.symm_apply_apply j)) k
        right_inv := fun
          | .inl () => rfl
          | .inr q => by
            dsimp only [Fin.cases_succ]; congr 1; apply Subtype.ext
            exact congrArg (fun x : Nat.primesBelow p ↦ x.1)
              (ordP.apply_symm_apply ⟨q.1, Nat.mem_primesBelow.mpr ⟨q.2.2, q.2.1⟩⟩) }
  let Q := fun q : { q : ℕ // q.Prime ∧ q < p } ↦
    normExpFunctor.{u, 0} (NatStar ⟨q.1, q.2.1.pos⟩)
  let C1 := (Functor.const (Type u)).obj PUnit.{u + 1}
  let target : Unit ⊕ { q : ℕ // q.Prime ∧ q < p } → Type u ⥤ Type u
    | .inl _ => C1
    | .inr q => Q q
  have hStep : ∀ k : Fin (Nat.primeCounting p),
      normExpFunctor.{u, 0} (Fin (k.1 + 1)) ≅ target (eIdx k) := by
    intro k
    have hcases : ∀ k' : Fin (Nat.primeCounting' p + 1),
        normExpFunctor.{u, 0} (Fin (k'.1 + 1)) ≅
          target (Fin.cases (.inl ()) (fun j ↦
            .inr ⟨(ordP j).1, Nat.prime_of_mem_primesBelow (ordP j).2,
              Nat.lt_of_mem_primesBelow (ordP j).2⟩) k') := by
      refine Fin.cases normExpFinOneIsoConst fun j ↦ ?_
      dsimp only [target, Q, Fin.cases_succ]
      let q := (ordP j).1
      have hqp : q.Prime := Nat.prime_of_mem_primesBelow (ordP j).2
      have hcnt : Nat.primeCounting q = j.1 + 1 := primeCounting_primesBelow_orderIso hcard j
      exact eqToIso (congrArg (fun m ↦ normExpFunctor.{u, 0} (Fin (m + 1))) hcnt.symm) ≪≫
        (normExpFunctorIsoOfOrderIso.{u, 0}
          ((natStarPrimeIso hqp).trans (@primeStarOrderIso q ⟨hqp.ne_zero⟩))).symm
    exact eqToIso rfl ≪≫ hcases (Fin.cast (primeCounting_eq_succ_primeCounting' hp) k)
  have eSplit : (∐ target) ≅ (∐ Q) ⨿ C1 :=
    { hom := Sigma.desc fun
        | .inl () => (coprod.inr : C1 ⟶ (∐ Q) ⨿ C1)
        | .inr q => Sigma.ι Q q ≫ coprod.inl
      inv := coprod.desc (Sigma.desc fun q ↦ Sigma.ι target (.inr q))
        (Sigma.ι target (.inl ()))
      hom_inv_id := Sigma.hom_ext _ _ fun
        | .inl () => by
          rw [Sigma.ι_comp_desc_assoc, coprod.inr_desc, Category.comp_id]
        | .inr q => by
          rw [Sigma.ι_comp_desc_assoc, Category.assoc, coprod.inl_desc,
            Sigma.ι_comp_desc, Category.comp_id]
      inv_hom_id := coprod.hom_ext
        (Sigma.hom_ext _ _ fun q ↦ by
          rw [coprod.inl_desc_assoc, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc,
            Category.comp_id])
        (by rw [coprod.inr_desc_assoc, Sigma.ι_comp_desc, Category.comp_id]) }
  have eSnd :
      (∐ fun k : Fin (Nat.primeCounting p) ↦ normExpFunctor.{u, 0} (Fin (k.1 + 1))) ≅
        (∐ Q) ⨿ C1 :=
    sigmaCongrIso eIdx hStep ≪≫ eSplit
  exact deltaMapIso isoP ≪≫ deltaNormExpFinOrdIso (Nat.primeCounting p) ≪≫
    coprod.mapIso eFst eSnd

end JoinIrreducibleTopAndOrdinals

section SequentialDirichletClosure

universe u w

/-- Binary coproduct of sequential Dirichlet functors is a sequential Dirichlet functor
(`Section4.tex:1154–1163`). -/
noncomputable def sequentialDirichletCoprodIso (C D : ℕ+ → Type w) :
    sequentialDirichletFunctor.{u, w} C ⨿ sequentialDirichletFunctor.{u, w} D ≅
      sequentialDirichletFunctor.{u, w} (fun n ↦ C n ⊕ D n) :=
  let sumD := sequentialDirichletFunctor.{u, w} (fun n ↦ C n ⊕ D n)
  let inl : sequentialDirichletFunctor.{u, w} C ⟶ sumD :=
    { app := fun _ ↦ ↾fun p ↦ ⟨p.1, .inl p.2.1, p.2.2⟩ }
  let inr : sequentialDirichletFunctor.{u, w} D ⟶ sumD :=
    { app := fun _ ↦ ↾fun p ↦ ⟨p.1, .inr p.2.1, p.2.2⟩ }
  ((BinaryCofan.IsColimit.mk (BinaryCofan.mk inl inr)
    (fun {T} (α : sequentialDirichletFunctor.{u, w} C ⟶ T)
        (β : sequentialDirichletFunctor.{u, w} D ⟶ T) ↦
      ({ app := fun X ↦ ↾fun ⟨n, cd, φ⟩ ↦
           Sum.elim (fun c ↦ α.app X ⟨n, c, φ⟩) (fun d ↦ β.app X ⟨n, d, φ⟩) cd
         naturality := fun _ _ f ↦ by
           apply ConcreteCategory.hom_ext; rintro ⟨n, c | d, φ⟩
           · exact NatTrans.naturality_apply α f ⟨n, c, φ⟩
           · exact NatTrans.naturality_apply β f ⟨n, d, φ⟩ } : sumD ⟶ T))
    (fun _ _ ↦ by ext _ ⟨_, _, _⟩; rfl)
    (fun _ _ ↦ by ext _ ⟨_, _, _⟩; rfl)
    fun _ _ _ h₁ h₂ ↦ by
      apply NatTrans.ext; funext X; apply ConcreteCategory.hom_ext
      rintro ⟨n, c | d, φ⟩
      · exact ConcreteCategory.congr_hom (congr_app h₁ X) ⟨n, c, φ⟩
      · exact ConcreteCategory.congr_hom (congr_app h₂ X) ⟨n, d, φ⟩).coconePointUniqueUpToIso
    (colimit.isColimit (pair (sequentialDirichletFunctor.{u, w} C)
      (sequentialDirichletFunctor.{u, w} D)))).symm

/-- Arbitrary `Σ`-coproduct of sequential Dirichlet functors is a sequential Dirichlet functor
(`Section4.tex:1160–1163`). -/
noncomputable def sequentialDirichletSigmaIso (I : Type u) (C : I → ℕ+ → Type u) :
    (∐ fun i : I ↦ sequentialDirichletFunctor.{u, u} (C i)) ≅
      sequentialDirichletFunctor.{u, u} (fun n ↦ Σ i : I, C i n) :=
  (sigmaIsoCoprod (fun i ↦ sequentialDirichletFunctor.{u, u} (C i))
    (sequentialDirichletFunctor.{u, u} (fun n ↦ Σ i : I, C i n))
    (fun _ ↦
      { toFun := fun ⟨i, n, c, φ⟩ ↦ ⟨n, ⟨i, c⟩, φ⟩
        invFun := fun ⟨n, ⟨i, c⟩, φ⟩ ↦ ⟨i, n, c, φ⟩
        left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩, _⟩ ↦ rfl })
    fun _ _ ⟨_, _, _⟩ ↦ rfl).symm

private noncomputable def constProdNormExpNatStarIsoSeqDir (k : ℕ+) (C : Type u) :
    ((Functor.const (Type u)).obj C) ⨯ normExpFunctor.{u, 0} (NatStar k) ≅
      sequentialDirichletFunctor.{u, u} (fun n ↦ { _c : C // n = k }) :=
  (localConstProdIso C (normExpFunctor.{u, 0} (NatStar k))).symm ≪≫
    NatIso.ofComponents
      (fun X ↦
        ({ toFun := fun p ↦ ⟨k, ⟨p.1, rfl⟩, p.2⟩
           invFun := fun ⟨_, ⟨c, h⟩, φ⟩ ↦ (c, h ▸ φ)
           left_inv := fun ⟨_, _⟩ ↦ rfl
           right_inv := fun ⟨_, ⟨_, rfl⟩, _⟩ ↦ rfl } :
          (localConstProd C (normExpFunctor.{u, 0} (NatStar k))).obj X ≃
            (sequentialDirichletFunctor.{u, u} (fun n ↦ { _c : C // n = k })).obj X).toIso)
      fun {X Y} f ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨c, φ⟩; rfl

private noncomputable def constPUnitIsoSeqDirOne :
    (Functor.const (Type u)).obj PUnit.{u + 1} ≅
      sequentialDirichletFunctor.{u, u} (fun n ↦ { _c : PUnit.{u + 1} // n = 1 }) :=
  normExpFinOneIsoConst.symm ≪≫
    normExpFunctorIsoOfOrderIso.{u, 0} natStarOneIso.symm ≪≫
    (constProdPUnitIso (normExpFunctor.{u, 0} (NatStar 1))).symm ≪≫
    constProdNormExpNatStarIsoSeqDir 1 PUnit.{u + 1}

private noncomputable def sigmaPrimesLtIsoSeqDir (p : ℕ) :
    (∐ fun q : { q : ℕ // q.Prime ∧ q < p } ↦
        normExpFunctor.{u, 0} (NatStar ⟨q.1, q.2.1.pos⟩)) ≅
      sequentialDirichletFunctor.{u, u} (fun n ↦ ULift.{u} (PLift (n.1.Prime ∧ n.1 < p))) :=
  (sigmaIsoCoprod
    (fun q : { q : ℕ // q.Prime ∧ q < p } ↦ normExpFunctor.{u, 0} (NatStar ⟨q.1, q.2.1.pos⟩))
    (sequentialDirichletFunctor.{u, u} (fun n ↦ ULift.{u} (PLift (n.1.Prime ∧ n.1 < p))))
    (fun _ ↦
      { toFun := fun ⟨⟨q, hq, hlt⟩, φ⟩ ↦ ⟨⟨q, hq.pos⟩, ⟨⟨hq, hlt⟩⟩, φ⟩
        invFun := fun ⟨n, ⟨⟨hn, hlt⟩⟩, φ⟩ ↦ ⟨⟨n.1, hn, hlt⟩, φ⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩⟩, _⟩ ↦ rfl })
    fun _ ⟨_, _, _⟩ _ ↦ rfl).symm

/-- For every prime `p`, `delta (normExpFunctor (NatStar ⟨p, hp.pos⟩))` is a sequential Dirichlet
functor (`Section4.tex:1154–1156`). -/
theorem normExp_natStar_prime_delta_isSeqDir (p : ℕ) (hp : p.Prime) :
    ∃ D : ℕ+ → Type u,
      Nonempty (delta (normExpFunctor.{u, 0} (NatStar ⟨p, hp.pos⟩)) ≅
        sequentialDirichletFunctor.{u, u} D) := by
  let C₁ : ℕ+ → Type u := fun n ↦ { _c : ULift.{u} (Fin (Nat.primeCounting p)) // n = ⟨p, hp.pos⟩ }
  let C₂ : ℕ+ → Type u := fun n ↦ ULift.{u} (PLift (n.1.Prime ∧ n.1 < p))
  let C₃ : ℕ+ → Type u := fun n ↦ { _c : PUnit.{u + 1} // n = 1 }
  refine ⟨fun n ↦ C₁ n ⊕ (C₂ n ⊕ C₃ n), ⟨?_⟩⟩
  exact deltaNormExpNatStarPrimeIso p hp ≪≫
    coprod.mapIso (constProdNormExpNatStarIsoSeqDir ⟨p, hp.pos⟩ _)
      (coprod.mapIso (sigmaPrimesLtIsoSeqDir p) constPUnitIsoSeqDirOne ≪≫
        sequentialDirichletCoprodIso C₂ C₃) ≪≫
    sequentialDirichletCoprodIso C₁ (fun n ↦ C₂ n ⊕ C₃ n)

private lemma isSeqDir_prod {F G : Type u ⥤ Type u}
    (hF : ∃ C : ℕ+ → Type u, Nonempty (F ≅ sequentialDirichletFunctor.{u, u} C))
    (hG : ∃ D : ℕ+ → Type u, Nonempty (G ≅ sequentialDirichletFunctor.{u, u} D)) :
    ∃ H : ℕ+ → Type u, Nonempty (F ⨯ G ≅ sequentialDirichletFunctor.{u, u} H) := by
  obtain ⟨C, ⟨eF⟩⟩ := hF
  obtain ⟨D, ⟨eG⟩⟩ := hG
  exact ⟨dirichletMulCoeff C D, ⟨prod.mapIso eF eG ≪≫ sequentialDirichletProdIso C D⟩⟩

private lemma isSeqDir_coprod {F G : Type u ⥤ Type u}
    (hF : ∃ C : ℕ+ → Type u, Nonempty (F ≅ sequentialDirichletFunctor.{u, u} C))
    (hG : ∃ D : ℕ+ → Type u, Nonempty (G ≅ sequentialDirichletFunctor.{u, u} D)) :
    ∃ H : ℕ+ → Type u, Nonempty (F ⨿ G ≅ sequentialDirichletFunctor.{u, u} H) := by
  obtain ⟨C, ⟨eF⟩⟩ := hF
  obtain ⟨D, ⟨eG⟩⟩ := hG
  exact ⟨fun n ↦ C n ⊕ D n, ⟨coprod.mapIso eF eG ≪≫ sequentialDirichletCoprodIso C D⟩⟩

private lemma isSeqDir_normExp_natStar (n : ℕ+) :
    ∃ D : ℕ+ → Type u,
      Nonempty (normExpFunctor.{u, 0} (NatStar n) ≅ sequentialDirichletFunctor.{u, u} D) :=
  ⟨fun k ↦ { _c : PUnit.{u + 1} // k = n },
    ⟨(constProdPUnitIso (normExpFunctor.{u, 0} (NatStar n))).symm ≪≫
      constProdNormExpNatStarIsoSeqDir n PUnit.{u + 1}⟩⟩

/-- For every `n : ℕ+`, `delta (normExpFunctor (NatStar n))` is a sequential Dirichlet functor
(`Section4.tex:1154–1160`). -/
theorem normExp_natStar_delta_isSeqDir (n : ℕ+) :
    ∃ D : ℕ+ → Type u,
      Nonempty (delta (normExpFunctor.{u, 0} (NatStar n)) ≅
        sequentialDirichletFunctor.{u, u} D) := by
  suffices h : ∀ k : ℕ, ∀ m : ℕ+, (m : ℕ) = k →
      ∃ D : ℕ+ → Type u,
        Nonempty (delta (normExpFunctor.{u, 0} (NatStar m)) ≅
          sequentialDirichletFunctor.{u, u} D) from h n n rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hmk
    by_cases hm1 : (m : ℕ) = 1
    · have hm_eq : m = 1 := PNat.coe_inj.mp hm1
      subst hm_eq
      have eEmpty : (Functor.const (Type u)).obj PEmpty.{u + 1} ≅
          sequentialDirichletFunctor.{u, u} (fun _ ↦ PEmpty.{u + 1}) :=
        NatIso.ofComponents
          (fun X ↦
            ({ toFun := PEmpty.elim
               invFun := fun ⟨_, c, _⟩ ↦ PEmpty.elim c
               left_inv := fun x ↦ x.elim
               right_inv := fun ⟨_, c, _⟩ ↦ PEmpty.elim c } :
              ((Functor.const (Type u)).obj PEmpty.{u + 1}).obj X ≃
                (sequentialDirichletFunctor.{u, u} (fun _ ↦ PEmpty.{u + 1})).obj X).toIso)
          fun _ ↦ by ext c; exact PEmpty.elim c
      refine ⟨fun _ ↦ PEmpty.{u + 1}, ⟨?_⟩⟩
      exact deltaMapIso (normExpFunctorIsoOfOrderIso.{u, 0} natStarOneIso ≪≫
        normExpFinOneIsoConst) ≪≫ deltaConstIso PUnit.{u + 1} ≪≫ eEmpty
    · let p : ℕ := (m : ℕ).minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hdvd : p ∣ (m : ℕ) := Nat.minFac_dvd (m : ℕ)
      have hq_pos : 0 < (m : ℕ) / p := Nat.div_pos (Nat.le_of_dvd m.pos hdvd) hp.pos
      let q : ℕ+ := ⟨(m : ℕ) / p, hq_pos⟩
      have hq_lt : (q : ℕ) < k := hmk ▸ Nat.div_lt_self m.pos hp.one_lt
      have hmul : ⟨p, hp.pos⟩ * q = m := PNat.coe_inj.mp (Nat.mul_div_cancel' hdvd)
      let F := normExpFunctor.{u, 0} (NatStar ⟨p, hp.pos⟩)
      let G := normExpFunctor.{u, 0} (NatStar q)
      have eProd : normExpFunctor.{u, 0} (NatStar m) ≅ F ⨯ G :=
        eqToIso (congrArg (fun r ↦ normExpFunctor.{u, 0} (NatStar r)) hmul.symm) ≪≫
          normExpFunctorIsoOfOrderIso.{u, 0} (natStarMulIso ⟨p, hp.pos⟩ q) ≪≫
          (normExpProdIso (NatStar ⟨p, hp.pos⟩) (NatStar q)).symm
      have eDelta : delta (normExpFunctor.{u, 0} (NatStar m)) ≅
          (delta F ⨯ G) ⨿ (F ⨯ delta G) ⨿ (delta F ⨯ delta G) :=
        deltaMapIso eProd ≪≫ deltaProdIso F G
      have hdF := normExp_natStar_prime_delta_isSeqDir p hp
      have hdG := ih (q : ℕ) hq_lt q rfl
      have hF := isSeqDir_normExp_natStar.{u} ⟨p, hp.pos⟩
      have hG := isSeqDir_normExp_natStar.{u} q
      obtain ⟨D, ⟨eD⟩⟩ :=
        isSeqDir_coprod (isSeqDir_prod hdF hG)
          (isSeqDir_coprod (isSeqDir_prod hF hdG) (isSeqDir_prod hdF hdG))
      exact ⟨D, ⟨eDelta ≪≫ eD⟩⟩

/-- Closure of sequential Dirichlet functors under `delta` (`Section4.tex:1144–1165`). -/
theorem sequentialDirichlet_delta_closed (C : ℕ+ → Type u) :
    ∃ D : ℕ+ → Type u,
      Nonempty (delta (sequentialDirichletFunctor.{u, u} C) ≅
        sequentialDirichletFunctor.{u, u} D) := by
  classical
  let F (p : Σ n : ℕ+, C n) : Type u ⥤ Type u := normExpFunctor.{u, 0} (NatStar p.1)
  have isoSig : sequentialDirichletFunctor.{u, u} C ≅ ∐ F :=
    sigmaIsoCoprod F (sequentialDirichletFunctor.{u, u} C)
      (fun _ ↦
        { toFun := fun ⟨⟨n, c⟩, φ⟩ ↦ ⟨n, c, φ⟩
          invFun := fun ⟨n, c, φ⟩ ↦ ⟨⟨n, c⟩, φ⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl })
      fun _ ⟨_, _⟩ _ ↦ rfl
  let Dp (p : Σ n : ℕ+, C n) : ℕ+ → Type u :=
    (normExp_natStar_delta_isSeqDir.{u} p.1).choose
  let ep (p : Σ n : ℕ+, C n) :
      delta (F p) ≅ sequentialDirichletFunctor.{u, u} (Dp p) :=
    Classical.choice (normExp_natStar_delta_isSeqDir.{u} p.1).choose_spec
  refine ⟨fun n ↦ Σ p : (Σ k : ℕ+, C k), Dp p n, ⟨?_⟩⟩
  exact deltaMapIso isoSig ≪≫ deltaSigmaIso F ≪≫
    sigmaCongrIso (Equiv.refl _) ep ≪≫
    sequentialDirichletSigmaIso (Σ k : ℕ+, C k) Dp

end SequentialDirichletClosure

end Papers.arxiv_2407_21129
