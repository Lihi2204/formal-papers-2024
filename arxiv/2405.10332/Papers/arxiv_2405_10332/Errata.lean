module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Skyler Marks, "A Categorical Development of
   Right Derived Functors", arXiv:2405.10332 (v1), https://arxiv.org/abs/2405.10332. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Abelian
public import Papers.arxiv_2405_10332.AbelianCategory

/-!
# Source Discrepancy Counterexamples and Sharp Repairs

This module provides compiling Lean 4 counterexamples on the abelian category `AddCommGrpCat`
and sharp repaired theorems for the two source discrepancies documented in
`README.md#formalization-notes` (`arXiv:2405.10332v1`).

## Main declarations

* `Papers.arxiv_2405_10332.skewBiprodFst` and `Papers.arxiv_2405_10332.skewBiprodSnd`:
  skewed projections on `ℤ ⊞ ℤ` in `AddCommGrpCat` forming a binary product cone paired with
  the standard coproduct inclusions `biprod.inl`, `biprod.inr` and satisfying `ι₁ ≫ π₁ = 𝟙`
  and `ι₂ ≫ π₂ = 𝟙`.
* `Papers.arxiv_2405_10332.skewBiprod_inr_fst_ne_zero` and
  `Papers.arxiv_2405_10332.skewBiprod_fst_inl_ne_id`: counterexamples showing that omitting
  `π₁ ≫ ι₂ = 0` and `π₂ ≫ ι₁ = 0` in Definition 1.2 breaks cross-annihilation (`Lemma \ref{izero}`)
  and the step `ι₁ ≫ π₁ = 𝟙` in the proof of `Lemma \ref{fg'}`.
* `Papers.arxiv_2405_10332.zeroAddOp` and `Papers.arxiv_2405_10332.zeroAddOp_ne_biproductAdd`:
  counterexample showing that `Theorem \ref{conv}` fails unless the zero morphism is assumed to
  be an additive identity.

## Source correspondence

* Definition 1.2 (`pset.tex`, lines 143–148) and Lemma `\ref{fg'}` (`pset.tex`, lines 192–212).
* Theorem `\ref{conv}` (`pset.tex`, lines 446–450).
-/

@[expose] public section

namespace Papers.arxiv_2405_10332

open CategoryTheory CategoryTheory.Limits

section SkewBiproductCounterexample

/-- The abelian group `ℤ` as an object of `AddCommGrpCat`. -/
noncomputable abbrev intAbObj : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ

/-- Skewed first projection `(a, b) ↦ a + b` on `ℤ ⊞ ℤ` in `AddCommGrpCat`. -/
noncomputable def skewBiprodFst : intAbObj ⊞ intAbObj ⟶ intAbObj :=
  biprod.fst + biprod.snd

/-- Standard second projection `(a, b) ↦ b` on `ℤ ⊞ ℤ` in `AddCommGrpCat`. -/
noncomputable def skewBiprodSnd : intAbObj ⊞ intAbObj ⟶ intAbObj :=
  biprod.snd

/-- The skewed binary fan `(ℤ ⊞ ℤ, skewBiprodFst, skewBiprodSnd)` is a limit product cone in
`AddCommGrpCat`. -/
noncomputable def isLimitSkewBiprodCone :
    IsLimit (BinaryFan.mk skewBiprodFst skewBiprodSnd) :=
  BinaryFan.IsLimit.mk _
    (fun f g => biprod.lift (f - g) g)
    (fun f g => by
      dsimp [skewBiprodFst]
      rw [Preadditive.comp_add, biprod.lift_fst, biprod.lift_snd, sub_add_cancel])
    (fun f g => by
      dsimp [skewBiprodSnd]
      exact biprod.lift_snd (f - g) g)
    (fun f g m hm₁ hm₂ => by
      apply biprod.hom_ext
      · rw [biprod.lift_fst, ← hm₁, ← hm₂]
        dsimp [skewBiprodFst, skewBiprodSnd]
        rw [Preadditive.comp_add, add_sub_cancel_right]
      · rw [biprod.lift_snd, ← hm₂]
        rfl)

/-- The skewed projections and standard coproduct inclusions satisfy both identities of
Definition 1.2 (`ι₁ ≫ π₁ = 𝟙` and `ι₂ ≫ π₂ = 𝟙`). -/
theorem skewBiprod_diag_identities :
    (biprod.inl ≫ skewBiprodFst = 𝟙 intAbObj) ∧
      (biprod.inr ≫ skewBiprodSnd = 𝟙 intAbObj) := by
  refine ⟨?_, biprod.inr_snd⟩
  dsimp [skewBiprodFst]
  rw [Preadditive.comp_add, biprod.inl_fst, biprod.inl_snd, add_zero]

/-- Counterexample to Definition 1.2 without cross-annihilation: `ι₂ ≫ skewBiprodFst = 𝟙 ℤ ≠ 0`. -/
theorem skewBiprod_inr_fst_ne_zero :
    (biprod.inr ≫ skewBiprodFst : intAbObj ⟶ intAbObj) ≠ 0 := by
  have heq : (biprod.inr ≫ skewBiprodFst : intAbObj ⟶ intAbObj) = 𝟙 intAbObj := by
    dsimp [skewBiprodFst]
    rw [Preadditive.comp_add, biprod.inr_fst, biprod.inr_snd, zero_add]
  rw [heq]
  intro h
  have h1 := ConcreteCategory.congr_hom h (1 : ℤ)
  simp at h1

/-- Counterexample to the proof step `π₁ ≫ ι₁ = 𝟙` in Lemma `\ref{fg'}`:
`skewBiprodFst ≫ biprod.inl ≠ 𝟙 (ℤ ⊞ ℤ)`. -/
theorem skewBiprod_fst_inl_ne_id :
    skewBiprodFst ≫ (biprod.inl : intAbObj ⟶ intAbObj ⊞ intAbObj) ≠
      𝟙 (intAbObj ⊞ intAbObj) := by
  intro h
  have hsnd := congr_arg (fun φ => biprod.inr ≫ φ ≫ biprod.snd) h
  have hsnd' : (0 : intAbObj ⟶ intAbObj) = 𝟙 intAbObj := by
    simpa [skewBiprodFst] using hsnd
  have h1 := ConcreteCategory.congr_hom hsnd' (1 : ℤ)
  simp at h1

end SkewBiproductCounterexample

section BilinearAdditionCounterexample

/-- The trivial binary operation sending every pair of morphisms `(f, g)` to `0`. -/
def zeroAddOp {X Y : AddCommGrpCat.{0}} (_f _g : X ⟶ Y) : X ⟶ Y :=
  0

/-- Composition distributes over `zeroAddOp` on both sides. -/
theorem zeroAddOp_bilinear :
    (∀ {X Y Z : AddCommGrpCat.{0}} (f g : X ⟶ Y) (k : Y ⟶ Z),
      zeroAddOp f g ≫ k = zeroAddOp (f ≫ k) (g ≫ k)) ∧
    (∀ {X Y Z : AddCommGrpCat.{0}} (f g : Y ⟶ Z) (h : X ⟶ Y),
      h ≫ zeroAddOp f g = zeroAddOp (h ≫ f) (h ≫ g)) := by
  exact ⟨fun _ _ _ => zero_comp, fun _ _ _ => comp_zero⟩

/-- Counterexample to Theorem `\ref{conv}` without the zero-identity hypothesis: `zeroAddOp` is
bilinear over composition, yet `zeroAddOp (𝟙 ℤ) 0 ≠ biproductAdd (𝟙 ℤ) 0`. -/
theorem zeroAddOp_ne_biproductAdd :
    zeroAddOp (𝟙 intAbObj) (0 : intAbObj ⟶ intAbObj) ≠
      biproductAdd (𝟙 intAbObj) (0 : intAbObj ⟶ intAbObj) := by
  rw [biproductAdd_zero]
  dsimp [zeroAddOp]
  intro h
  have h1 := ConcreteCategory.congr_hom h (1 : ℤ)
  simp at h1

end BilinearAdditionCounterexample

section IntendedDomainNonVacuity

/-- Concrete non-vacuity witness: `AddCommGrpCat.{0}` instantiates `AbelianFromBiproducts`. -/
noncomputable def addCommGrpAbelianFromBiproducts :
    AbelianFromBiproducts AddCommGrpCat.{0} :=
  abelianFromBiproductsOfAbelian AddCommGrpCat.{0}

end IntendedDomainNonVacuity

end Papers.arxiv_2405_10332
