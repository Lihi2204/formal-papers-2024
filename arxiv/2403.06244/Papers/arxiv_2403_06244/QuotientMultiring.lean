module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenbang Zuo, Gongxiang Liu, "Quotient
   Category of a Multiring Category", arXiv:2403.06244, https://arxiv.org/abs/2403.06244, DOI:
   https://doi.org/10.1080/00927872.2025.2595312. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Papers.arxiv_2403_06244.QuotientMonoidal

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Localization.Linear
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Multiring and Multitensor Quotient Categories

This module formalizes Propositions 4.9 and 4.10 of Zhenbang Zuo and Gongxiang Liu, *Quotient
Category of a Multiring Category* (`arXiv:2403.06244`), on canonical `Mathlib` and
`PaperLib` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_06244.serreQuotMonoidalPreadditive`: preadditivity (biadditivity of the
  tensor product) on `SerreQuot P`.
* `Papers.arxiv_2403_06244.serreQuotMonoidalLinear`: `k`-bilinearity of the tensor product on
  `SerreQuot P`.
* `Papers.arxiv_2403_06244.serreQuotBiexactMonoidal`,
  `Papers.arxiv_2403_06244.exact_map_tensorLeft_of_exact`, and
  `Papers.arxiv_2403_06244.exact_map_tensorRight_of_exact`: biexactness of the induced tensor
  product on `SerreQuot P`.
* `Papers.arxiv_2403_06244.isMultiringCategory_serreQuot`: Proposition 4.9 proving that the
  Gabriel quotient `SerreQuot P` of a multiring category by a two-sided Serre tensor-ideal is a
  multiring category.
* `Papers.arxiv_2403_06244.serreQuotExactPairing`,
  `Papers.arxiv_2403_06244.serreQuotRigidCategory`, and
  `Papers.arxiv_2403_06244.isMultitensorCategory_serreQuot`: Proposition 4.10 proving that the
  Gabriel quotient `SerreQuot P` of a multitensor category by a two-sided Serre tensor-ideal is
  rigid and hence a multitensor category.
-/

public section

universe w v u

namespace Papers.arxiv_2403_06244

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.ObjectProperty ZeroObject

section Prop49PreadditiveLinearBiexact

variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal] [IsBiexactMonoidal A]

omit [IsBiexactMonoidal A] in
private lemma canonFunctor_obj_surj (X : SerreQuot P) :
    ∃ M : A, (canonFunctor P).obj M = X :=
  (Localization.Construction.objEquiv P.isoModSerre).surjective X

omit [IsBiexactMonoidal A] in
private lemma exists_right_frac {M N : A}
    (f : (canonFunctor P).obj M ⟶ (canonFunctor P).obj N) :
    ∃ (M' : A) (s : M' ⟶ M) (_ : P.isoModSerre s) (a : M' ⟶ N),
      (canonFunctor P).map s ≫ f = (canonFunctor P).map a := by
  obtain ⟨ψ, rfl⟩ :=
    Localization.exists_rightFraction (L := canonFunctor P) (W := P.isoModSerre) f
  exact ⟨ψ.X', ψ.s, ψ.hs, ψ.f,
    MorphismProperty.RightFraction.map_s_comp_map ψ (canonFunctor P)
      (Localization.inverts (canonFunctor P) P.isoModSerre)⟩

/-- **Proposition 4.9 (preadditivity)**: If `A` is a preadditive abelian monoidal category with
biexact tensor product and `P` is a two-sided Serre tensor-ideal, then `SerreQuot P` is monoidal
preadditive. -/
theorem serreQuotMonoidalPreadditive [MonoidalPreadditive A] :
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    MonoidalPreadditive (SerreQuot P) := by
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  refine
    { whiskerLeft_zero := fun {X Y Z} ↦ by
        obtain ⟨M, rfl⟩ := canonFunctor_obj_surj P X
        obtain ⟨N, rfl⟩ := canonFunctor_obj_surj P Y
        obtain ⟨K, rfl⟩ := canonFunctor_obj_surj P Z
        rw [← (canonFunctor P).map_zero N K, ← canonFunctor_map_whiskerLeft,
          MonoidalPreadditive.whiskerLeft_zero, (canonFunctor P).map_zero]
        rfl
      zero_whiskerRight := fun {X Y Z} ↦ by
        obtain ⟨K, rfl⟩ := canonFunctor_obj_surj P X
        obtain ⟨M, rfl⟩ := canonFunctor_obj_surj P Y
        obtain ⟨N, rfl⟩ := canonFunctor_obj_surj P Z
        rw [← (canonFunctor P).map_zero M N, ← canonFunctor_map_whiskerRight,
          MonoidalPreadditive.zero_whiskerRight, (canonFunctor P).map_zero]
        rfl
      whiskerLeft_add := fun {X Y Z} f g ↦ by
        obtain ⟨M, rfl⟩ := canonFunctor_obj_surj P X
        obtain ⟨N, rfl⟩ := canonFunctor_obj_surj P Y
        obtain ⟨K, rfl⟩ := canonFunctor_obj_surj P Z
        obtain ⟨N₁, s₁, hs₁, a₁, hfa₁⟩ := exists_right_frac P f
        obtain ⟨N₂, s₂, hs₂, a₂, hfa₂⟩ := exists_right_frac P g
        let p₁ : pullback s₁ s₂ ⟶ N₁ := pullback.fst s₁ s₂
        let p₂ : pullback s₁ s₂ ⟶ N₂ := pullback.snd s₁ s₂
        have hp₁ : P.isoModSerre p₁ :=
          P.isoModSerre.of_isPullback (IsPullback.of_hasPullback s₁ s₂).flip hs₂
        let s : pullback s₁ s₂ ⟶ N := p₁ ≫ s₁
        have hs : P.isoModSerre s := P.isoModSerre.comp_mem _ _ hp₁ hs₁
        have hf' : (canonFunctor P).map s ≫ f = (canonFunctor P).map (p₁ ≫ a₁) := by
          dsimp [s]
          rw [Functor.map_comp, Category.assoc, hfa₁, ← Functor.map_comp]
        have hg' : (canonFunctor P).map s ≫ g = (canonFunctor P).map (p₂ ≫ a₂) := by
          have hs_eq : s = p₂ ≫ s₂ := pullback.condition
          rw [hs_eq, Functor.map_comp, Category.assoc, hfa₂, ← Functor.map_comp]
        have hfg' : (canonFunctor P).map s ≫ (f + g) =
            (canonFunctor P).map (p₁ ≫ a₁ + p₂ ≫ a₂) := by
          rw [Preadditive.comp_add, hf', hg', (canonFunctor P).map_add]
        have hs_iso : IsIso ((canonFunctor P).map s) :=
          Localization.inverts (canonFunctor P) P.isoModSerre s hs
        apply (cancel_epi ((canonFunctor P).obj M ◁ (canonFunctor P).map s)).mp
        rw [Preadditive.comp_add, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp,
          hfg', hf', hg', ← canonFunctor_map_whiskerLeft, ← canonFunctor_map_whiskerLeft,
          ← canonFunctor_map_whiskerLeft]
        exact (by rw [MonoidalPreadditive.whiskerLeft_add, (canonFunctor P).map_add] :
          (canonFunctor P).map (M ◁ (p₁ ≫ a₁ + p₂ ≫ a₂)) =
            (canonFunctor P).map (M ◁ (p₁ ≫ a₁)) + (canonFunctor P).map (M ◁ (p₂ ≫ a₂)))
      add_whiskerRight := fun {X Y Z} f g ↦ by
        obtain ⟨K, rfl⟩ := canonFunctor_obj_surj P X
        obtain ⟨M, rfl⟩ := canonFunctor_obj_surj P Y
        obtain ⟨N, rfl⟩ := canonFunctor_obj_surj P Z
        obtain ⟨M₁, s₁, hs₁, a₁, hfa₁⟩ := exists_right_frac P f
        obtain ⟨M₂, s₂, hs₂, a₂, hfa₂⟩ := exists_right_frac P g
        let p₁ : pullback s₁ s₂ ⟶ M₁ := pullback.fst s₁ s₂
        let p₂ : pullback s₁ s₂ ⟶ M₂ := pullback.snd s₁ s₂
        have hp₁ : P.isoModSerre p₁ :=
          P.isoModSerre.of_isPullback (IsPullback.of_hasPullback s₁ s₂).flip hs₂
        let s : pullback s₁ s₂ ⟶ M := p₁ ≫ s₁
        have hs : P.isoModSerre s := P.isoModSerre.comp_mem _ _ hp₁ hs₁
        have hf' : (canonFunctor P).map s ≫ f = (canonFunctor P).map (p₁ ≫ a₁) := by
          dsimp [s]
          rw [Functor.map_comp, Category.assoc, hfa₁, ← Functor.map_comp]
        have hg' : (canonFunctor P).map s ≫ g = (canonFunctor P).map (p₂ ≫ a₂) := by
          have hs_eq : s = p₂ ≫ s₂ := pullback.condition
          rw [hs_eq, Functor.map_comp, Category.assoc, hfa₂, ← Functor.map_comp]
        have hfg' : (canonFunctor P).map s ≫ (f + g) =
            (canonFunctor P).map (p₁ ≫ a₁ + p₂ ≫ a₂) := by
          rw [Preadditive.comp_add, hf', hg', (canonFunctor P).map_add]
        have hs_iso : IsIso ((canonFunctor P).map s) :=
          Localization.inverts (canonFunctor P) P.isoModSerre s hs
        apply (cancel_epi ((canonFunctor P).map s ▷ (canonFunctor P).obj K)).mp
        rw [Preadditive.comp_add, ← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight,
          hfg', hf', hg', ← canonFunctor_map_whiskerRight, ← canonFunctor_map_whiskerRight,
          ← canonFunctor_map_whiskerRight]
        exact (by rw [MonoidalPreadditive.add_whiskerRight, (canonFunctor P).map_add] :
          (canonFunctor P).map ((p₁ ≫ a₁ + p₂ ≫ a₂) ▷ K) =
            (canonFunctor P).map ((p₁ ≫ a₁) ▷ K) + (canonFunctor P).map ((p₂ ≫ a₂) ▷ K)) }

/-- **Proposition 4.9 (`k`-bilinearity)**: If `A` is `k`-linear monoidal with biexact tensor
product and `P` is a two-sided Serre tensor-ideal, then `SerreQuot P` is `MonoidalLinear k`. -/
theorem serreQuotMonoidalLinear {k : Type w} [CommRing k] [Linear k A]
    [MonoidalPreadditive A] [MonoidalLinear k A] :
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    let : MonoidalPreadditive (SerreQuot P) := serreQuotMonoidalPreadditive P
    MonoidalLinear k (SerreQuot P) := by
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  let : MonoidalPreadditive (SerreQuot P) := serreQuotMonoidalPreadditive P
  refine
    { whiskerLeft_smul := fun X {Y Z} c f ↦ by
        obtain ⟨M, rfl⟩ := canonFunctor_obj_surj P X
        obtain ⟨N, rfl⟩ := canonFunctor_obj_surj P Y
        obtain ⟨K, rfl⟩ := canonFunctor_obj_surj P Z
        obtain ⟨N', s, hs, a, hfa⟩ := exists_right_frac P f
        have hcf : (canonFunctor P).map s ≫ (c • f) = (canonFunctor P).map (c • a) := by
          rw [Linear.comp_smul, hfa, (canonFunctor P).map_smul]
        have hs_iso : IsIso ((canonFunctor P).map s) :=
          Localization.inverts (canonFunctor P) P.isoModSerre s hs
        apply (cancel_epi ((canonFunctor P).obj M ◁ (canonFunctor P).map s)).mp
        rw [Linear.comp_smul, ← whiskerLeft_comp, ← whiskerLeft_comp, hcf, hfa,
          ← canonFunctor_map_whiskerLeft, ← canonFunctor_map_whiskerLeft]
        exact (by rw [MonoidalLinear.whiskerLeft_smul, (canonFunctor P).map_smul] :
          (canonFunctor P).map (M ◁ (c • a)) = c • (canonFunctor P).map (M ◁ a))
      smul_whiskerRight := fun c {X Y} f Z ↦ by
        obtain ⟨M, rfl⟩ := canonFunctor_obj_surj P X
        obtain ⟨N, rfl⟩ := canonFunctor_obj_surj P Y
        obtain ⟨K, rfl⟩ := canonFunctor_obj_surj P Z
        obtain ⟨M', s, hs, a, hfa⟩ := exists_right_frac P f
        have hcf : (canonFunctor P).map s ≫ (c • f) = (canonFunctor P).map (c • a) := by
          rw [Linear.comp_smul, hfa, (canonFunctor P).map_smul]
        have hs_iso : IsIso ((canonFunctor P).map s) :=
          Localization.inverts (canonFunctor P) P.isoModSerre s hs
        apply (cancel_epi ((canonFunctor P).map s ▷ (canonFunctor P).obj K)).mp
        rw [Linear.comp_smul, ← comp_whiskerRight, ← comp_whiskerRight, hcf, hfa,
          ← canonFunctor_map_whiskerRight, ← canonFunctor_map_whiskerRight]
        exact (by rw [MonoidalLinear.smul_whiskerRight, (canonFunctor P).map_smul] :
          (canonFunctor P).map ((c • a) ▷ K) = c • (canonFunctor P).map (a ▷ K)) }

/-- **Proposition 4.9 (biexactness)**: The induced tensor product on `SerreQuot P` is biexact. -/
theorem serreQuotBiexactMonoidal :
    let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    IsBiexactMonoidal (SerreQuot P) := by
  let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  let : (canonFunctor P).Monoidal := canonFunctorMonoidal P
  have : PreservesFiniteLimits (canonFunctor P) :=
    SerreClassLocalization.preservesFiniteLimits (canonFunctor P) P
  have : PreservesFiniteColimits (canonFunctor P) :=
    SerreClassLocalization.preservesFiniteColimits (canonFunctor P) P
  refine
    { preservesFiniteLimits_tensorLeft := fun X ↦ by
        obtain ⟨M, rfl⟩ := canonFunctor_obj_surj P X
        have : PreservesFiniteLimits (tensorLeft M) :=
          IsBiexactMonoidal.preservesFiniteLimits_tensorLeft M
        have hcomp : PreservesFiniteLimits (canonFunctor P ⋙ tensorLeft ((canonFunctor P).obj M)) :=
          preservesFiniteLimits_of_natIso
            (Functor.Monoidal.commTensorLeft (canonFunctor P) M).symm
        exact (SerreClassLocalization.preservesFiniteLimits_comp_iff (canonFunctor P) P
          (tensorLeft ((canonFunctor P).obj M))).mp hcomp
      preservesFiniteColimits_tensorLeft := fun X ↦ by
        obtain ⟨M, rfl⟩ := canonFunctor_obj_surj P X
        have : PreservesFiniteColimits (tensorLeft M) :=
          IsBiexactMonoidal.preservesFiniteColimits_tensorLeft M
        have hcomp :
            PreservesFiniteColimits (canonFunctor P ⋙ tensorLeft ((canonFunctor P).obj M)) :=
          preservesFiniteColimits_of_natIso
            (Functor.Monoidal.commTensorLeft (canonFunctor P) M).symm
        exact (SerreClassLocalization.preservesFiniteColimits_comp_iff (canonFunctor P) P
          (tensorLeft ((canonFunctor P).obj M))).mp hcomp
      preservesFiniteLimits_tensorRight := fun X ↦ by
        obtain ⟨M, rfl⟩ := canonFunctor_obj_surj P X
        have : PreservesFiniteLimits (tensorRight M) :=
          IsBiexactMonoidal.preservesFiniteLimits_tensorRight M
        have hcomp :
            PreservesFiniteLimits (canonFunctor P ⋙ tensorRight ((canonFunctor P).obj M)) :=
          preservesFiniteLimits_of_natIso
            (Functor.Monoidal.commTensorRight (canonFunctor P) M).symm
        exact (SerreClassLocalization.preservesFiniteLimits_comp_iff (canonFunctor P) P
          (tensorRight ((canonFunctor P).obj M))).mp hcomp
      preservesFiniteColimits_tensorRight := fun X ↦ by
        obtain ⟨M, rfl⟩ := canonFunctor_obj_surj P X
        have : PreservesFiniteColimits (tensorRight M) :=
          IsBiexactMonoidal.preservesFiniteColimits_tensorRight M
        have hcomp :
            PreservesFiniteColimits (canonFunctor P ⋙ tensorRight ((canonFunctor P).obj M)) :=
          preservesFiniteColimits_of_natIso
            (Functor.Monoidal.commTensorRight (canonFunctor P) M).symm
        exact (SerreClassLocalization.preservesFiniteColimits_comp_iff (canonFunctor P) P
          (tensorRight ((canonFunctor P).obj M))).mp hcomp }

/-- Left tensoring with any object in `SerreQuot P` preserves zero morphisms. -/
theorem preservesZeroMorphisms_tensorLeft (X : SerreQuot P) :
    let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    Functor.PreservesZeroMorphisms (tensorLeft X) := by
  let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  have hbi := serreQuotBiexactMonoidal P
  have : PreservesFiniteLimits (tensorLeft X) := hbi.preservesFiniteLimits_tensorLeft X
  exact Functor.preservesZeroMorphisms_of_map_zero_object
    (((isZero_zero (SerreQuot P)).isTerminal.isTerminalObj (tensorLeft X) 0).uniqueUpToIso
      (isZero_zero (SerreQuot P)).isTerminal)

/-- Right tensoring with any object in `SerreQuot P` preserves zero morphisms. -/
theorem preservesZeroMorphisms_tensorRight (X : SerreQuot P) :
    let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    Functor.PreservesZeroMorphisms (tensorRight X) := by
  let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  have hbi := serreQuotBiexactMonoidal P
  have : PreservesFiniteLimits (tensorRight X) := hbi.preservesFiniteLimits_tensorRight X
  exact Functor.preservesZeroMorphisms_of_map_zero_object
    (((isZero_zero (SerreQuot P)).isTerminal.isTerminalObj (tensorRight X) 0).uniqueUpToIso
      (isZero_zero (SerreQuot P)).isTerminal)

/-- **Proposition 4.9 (exactness of `X ⊗ -` on short complexes)**: Left tensoring with any object
`X` in `SerreQuot P` preserves exactness of short complexes. -/
theorem exact_map_tensorLeft_of_exact (X : SerreQuot P) {S : ShortComplex (SerreQuot P)}
    (hS :
      let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
      S.Exact) :
    let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    have : Functor.PreservesZeroMorphisms (tensorLeft X) := preservesZeroMorphisms_tensorLeft P X
    (S.map (tensorLeft X)).Exact := by
  let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  have hbi := serreQuotBiexactMonoidal P
  have : PreservesFiniteLimits (tensorLeft X) := hbi.preservesFiniteLimits_tensorLeft X
  have : PreservesFiniteColimits (tensorLeft X) := hbi.preservesFiniteColimits_tensorLeft X
  have : Functor.PreservesZeroMorphisms (tensorLeft X) := preservesZeroMorphisms_tensorLeft P X
  exact hS.map (tensorLeft X)

/-- **Proposition 4.9 (exactness of `- ⊗ X` on short complexes)**: Right tensoring with any object
`X` in `SerreQuot P` preserves exactness of short complexes. -/
theorem exact_map_tensorRight_of_exact (X : SerreQuot P) {S : ShortComplex (SerreQuot P)}
    (hS :
      let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
      S.Exact) :
    let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    have : Functor.PreservesZeroMorphisms (tensorRight X) := preservesZeroMorphisms_tensorRight P X
    (S.map (tensorRight X)).Exact := by
  let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  have hbi := serreQuotBiexactMonoidal P
  have : PreservesFiniteLimits (tensorRight X) := hbi.preservesFiniteLimits_tensorRight X
  have : PreservesFiniteColimits (tensorRight X) := hbi.preservesFiniteColimits_tensorRight X
  have : Functor.PreservesZeroMorphisms (tensorRight X) := preservesZeroMorphisms_tensorRight P X
  exact hS.map (tensorRight X)

end Prop49PreadditiveLinearBiexact

section Prop49Multiring

variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal]

/-- **Proposition 4.9**: If `A` is a multiring category over a field `k` and `P` is a two-sided
Serre tensor-ideal of `A`, then `SerreQuot P` is a multiring category over `k`. -/
theorem isMultiringCategory_serreQuot {k : Type w} [Field k] [Linear k A]
    [MonoidalPreadditive A] [MonoidalLinear k A] [IsMultiringCategory k A] :
    let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    let : MonoidalPreadditive (SerreQuot P) := serreQuotMonoidalPreadditive P
    let : MonoidalLinear k (SerreQuot P) := serreQuotMonoidalLinear (k := k) P
    IsMultiringCategory k (SerreQuot P) := by
  let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  let : MonoidalPreadditive (SerreQuot P) := serreQuotMonoidalPreadditive P
  let : MonoidalLinear k (SerreQuot P) := serreQuotMonoidalLinear (k := k) P
  have : IsLocallyFiniteLinearAbelian k (SerreQuot P) :=
    isLocallyFiniteLinearAbelian_serreQuot (k := k) P
  have : IsBiexactMonoidal (SerreQuot P) := serreQuotBiexactMonoidal P
  exact {}

end Prop49Multiring

section Prop410Multitensor

variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal]

/-- Transfer of an exact pairing `(X, Y)` along the strict monoidal quotient functor
`canonFunctor P`. -/
@[instance_reducible]
noncomputable def serreQuotExactPairing [IsBiexactMonoidal A] (X Y : A) [ExactPairing X Y] :
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    ExactPairing ((canonFunctor P).obj X) ((canonFunctor P).obj Y) := by
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  let : (canonFunctor P).Monoidal := canonFunctorMonoidal P
  exact (canonFunctor P).mapExactPairing X Y

/-- **Proposition 4.10 (rigidity)**: If `A` is a rigid abelian monoidal category and `P` is a
two-sided Serre tensor-ideal of `A`, then `SerreQuot P` is rigid. -/
@[instance_reducible]
noncomputable def serreQuotRigidCategory [RigidCategory A] :
    let : IsBiexactMonoidal A := instIsBiexactMonoidalOfRigidCategory A
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    RigidCategory (SerreQuot P) := by
  let : IsBiexactMonoidal A := instIsBiexactMonoidalOfRigidCategory A
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  exact
    { rightDual := fun X ↦
        let M := serreQuotObj P X
        let hM : (canonFunctor P).obj M = X :=
          (Localization.Construction.objEquiv P.isoModSerre).apply_symm_apply X
        hM ▸ ({ rightDual := (canonFunctor P).obj (Mᘁ)
                exact := serreQuotExactPairing P M (Mᘁ) } :
          HasRightDual ((canonFunctor P).obj M))
      leftDual := fun X ↦
        let M := serreQuotObj P X
        let hM : (canonFunctor P).obj M = X :=
          (Localization.Construction.objEquiv P.isoModSerre).apply_symm_apply X
        hM ▸ ({ leftDual := (canonFunctor P).obj (ᘁM)
                exact := serreQuotExactPairing P (ᘁM) M } :
          HasLeftDual ((canonFunctor P).obj M)) }

/-- **Proposition 4.10**: If `A` is a multitensor category over a field `k` and `P` is a
two-sided Serre tensor-ideal of `A`, then `SerreQuot P` is a multitensor category over `k`. -/
theorem isMultitensorCategory_serreQuot {k : Type w} [Field k] [Linear k A]
    [MonoidalPreadditive A] [MonoidalLinear k A] [RigidCategory A] [IsMultitensorCategory k A] :
    let : IsBiexactMonoidal A := instIsBiexactMonoidalOfRigidCategory A
    let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    let : MonoidalPreadditive (SerreQuot P) := serreQuotMonoidalPreadditive P
    let : MonoidalLinear k (SerreQuot P) := serreQuotMonoidalLinear (k := k) P
    let : RigidCategory (SerreQuot P) := serreQuotRigidCategory P
    IsMultitensorCategory k (SerreQuot P) := by
  let : IsBiexactMonoidal A := instIsBiexactMonoidalOfRigidCategory A
  let : Abelian (SerreQuot P) := SerreClassLocalization.abelian P.isoModSerre.Q P
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  let : MonoidalPreadditive (SerreQuot P) := serreQuotMonoidalPreadditive P
  let : MonoidalLinear k (SerreQuot P) := serreQuotMonoidalLinear (k := k) P
  let : RigidCategory (SerreQuot P) := serreQuotRigidCategory P
  have : IsLocallyFiniteLinearAbelian k (SerreQuot P) :=
    isLocallyFiniteLinearAbelian_serreQuot (k := k) P
  exact {}

end Prop410Multitensor

end Papers.arxiv_2403_06244
