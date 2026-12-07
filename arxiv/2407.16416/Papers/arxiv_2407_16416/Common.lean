module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, "Wiener
   pairs of Banach algebras of operator-valued matrices", arXiv:2407.16416 (v3),
   https://arxiv.org/abs/2407.16416, DOI: https://doi.org/10.1016/j.jmaa.2025.129525. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionSpace.WeightSpace.Weights
public import PaperLib.Analysis.FunctionSpace.WeightSpace.RelativelySeparated
public import PaperLib.Analysis.StarAlgebra.Hulanicki
public import PaperLib.Analysis.SequenceSpace.WeightedBochnerLp
public import PaperLib.Analysis.InnerProductSpace.OperatorMatrix
public import PaperLib.Analysis.Interpolation.BochnerRieszThorin

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.TFAE

/-!
# Preliminaries and Shared Matrix Framework for arXiv:2407.16416

Shared foundations, preliminary results, `ENNReal`-guarded matrix norms, and solid
operator-matrix Banach `⋆`-algebra infrastructure for Köhldorfer and Balazs,
*Wiener pairs of Banach algebras of operator-valued matrices* (`arXiv:2407.16416v3`),
proved purely under standard Lean axioms.

## Main declarations

* `HilbertSeq`, `BoundedHilbertSeqOp`, `OpMatrix`, `isSymmetricStarAlgebra_boundedOp`,
  `opMatrixStar`, `opMatrixMul`: `ℓ²(ι; H)`, `B(ℓ²(ι; H))`, and raw `B(H)`-valued matrices.
* `IsInverseClosed`, `IsWienerPair`, `spectrum_subset_of_algHom`, `isWienerPair_iff_spectrum_eq`,
  `StarSubalgebraIsWienerPair`, `hulanicki_proposition`, `hulanicki_proposition_gelfand`,
  `isSymmetricStarAlgebra_of_isWienerPair`: Wiener pairs and Hulanicki's lemma.
* `admissible_props`, `separatedlemma_a`, `separatedlemma_a_le`, `separatedlemma_b`,
  `weightedLp_bochnerDualEquiv`, `riesz_thorin_bochner`, `lemma_bounded_two_of_clm`,
  `lemma_bounded_two_of_fullDomain`, `opMatrix_comp_hasSum_sot`, `opMatrix_comp_hasSum_norm`,
  `adjoint_matrix`: preliminaries on weights, relatively separated sets, weighted Bochner duality,
  Riesz–Thorin interpolation, and operator matrices.
* `lpENorm`, `schurRowENorm`, `schurColENorm`, `schurENorm`, `SchurRowSpace`, `SchurColSpace`,
  `jaffardENorm`, `baskakovDiagENorm`, `baskakovENorm`: extended norms for Schur, Jaffard, and
  Baskakov–Gohberg–Sjöstrand operator matrices.
* `SolidMatrixAlgebra`: solid unital Banach `⋆`-subalgebra of `B(ℓ²(ι; H))`.
-/

public section

noncomputable section

open Filter Topology PaperLib
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2407_16416

/-! ### Hilbert Sequence Space and Bounded Operator Algebra -/

section HilbertOperators

/-- The Hilbert-space-valued Bochner sequence space `ℓ²(ι; H)`. -/
abbrev HilbertSeq (ι : Type*) (H : Type*) [NormedAddCommGroup H] : Type _ :=
  lp (fun _ : ι ↦ H) 2

/-- The Banach `⋆`-algebra `B(ℓ²(ι; H))` of bounded `ℂ`-linear operators on `ℓ²(ι; H)`. -/
abbrev BoundedHilbertSeqOp (ι : Type*) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ :=
  HilbertSeq ι H →L[ℂ] HilbertSeq ι H

/-- Raw `B(H)`-valued matrix indexed by `ι × ι`. -/
abbrev OpMatrix (ι : Type*) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ :=
  ι → ι → (H →L[ℂ] H)

/-- `B(ℓ²(ι; H))` is a symmetric complex Banach `⋆`-algebra whenever `H` is a Hilbert space. -/
theorem isSymmetricStarAlgebra_boundedOp (ι : Type*) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    StarAlgebra.IsSymmetricStarAlgebra (BoundedHilbertSeqOp ι H) :=
  StarAlgebra.instIsSymmetricStarAlgebraOfCStarAlgebra (BoundedHilbertSeqOp ι H)

section StarOps

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Formal matrix product `(M, N) ↦ [∑' n, M k n ∘L N n l]` on raw `B(H)`-valued matrices. -/
def opMatrixMul (M N : OpMatrix ι H) : OpMatrix ι H := fun k l ↦ ∑' n : ι, M k n ∘L N n l
/-- Definitional unfolding of `opMatrixMul`. -/
theorem opMatrixMul_def (M N : OpMatrix ι H) :
    opMatrixMul M N = fun k l ↦ ∑' n : ι, M k n ∘L N n l := by funext k l; rw [opMatrixMul]
/-- Entrywise evaluation of `opMatrixMul`. -/
@[simp, grind =] theorem opMatrixMul_apply (M N : OpMatrix ι H) (k l : ι) :
    opMatrixMul M N k l = ∑' n : ι, M k n ∘L N n l := by rw [opMatrixMul_def]

variable [CompleteSpace H]

/-- The canonical transpose-adjoint involution `[A_{k,l}] ↦ [A_{l,k}^*]` on `OpMatrix ι H`. -/
def opMatrixStar (M : OpMatrix ι H) : OpMatrix ι H := fun k l ↦ (M l k).adjoint
/-- Definitional unfolding of `opMatrixStar`. -/
theorem opMatrixStar_def (M : OpMatrix ι H) :
    opMatrixStar M = fun k l ↦ (M l k).adjoint := by funext k l; rw [opMatrixStar]
/-- Entrywise evaluation of `opMatrixStar`. -/
@[simp, grind =] theorem opMatrixStar_apply (M : OpMatrix ι H) (k l : ι) :
    opMatrixStar M k l = (M l k).adjoint := by rw [opMatrixStar_def]
/-- `opMatrixStar` is an involution on `OpMatrix ι H`. -/
@[simp, grind =] theorem opMatrixStar_opMatrixStar (M : OpMatrix ι H) :
    opMatrixStar (opMatrixStar M) = M := by
  funext k l; rw [opMatrixStar_apply, opMatrixStar_apply, ContinuousLinearMap.adjoint_adjoint]
/-- Operator norm of `(opMatrixStar M) k l` equals `‖M l k‖`. -/
@[grind =] theorem norm_opMatrixStar_apply (M : OpMatrix ι H) (k l : ι) :
    ‖opMatrixStar M k l‖ = ‖M l k‖ := by rw [opMatrixStar_apply, LinearIsometryEquiv.norm_map]
/-- Compatibility of `InnerProductSpace.opMatrix` with `ContinuousLinearMap.adjoint`. -/
theorem opMatrix_adjoint_eq_opMatrixStar (A : BoundedHilbertSeqOp ι H) :
    InnerProductSpace.opMatrix A.adjoint = opMatrixStar (InnerProductSpace.opMatrix A) := by
  funext k l; rw [InnerProductSpace.opMatrix_adjoint, opMatrixStar_apply]
/-- Compatibility of `InnerProductSpace.opMatrix` with `star`. -/
theorem opMatrix_star_eq_opMatrixStar (A : BoundedHilbertSeqOp ι H) :
    InnerProductSpace.opMatrix (star A) = opMatrixStar (InnerProductSpace.opMatrix A) :=
  opMatrix_adjoint_eq_opMatrixStar A

end StarOps
end HilbertOperators

/-! ### Inverse-Closedness, Wiener Pairs, and Hulanicki's Lemma -/

section WienerPairsAndHulanicki

/-- A ring homomorphism `φ : A →+* B` is inverse-closed if every element `a : A` whose image
`φ a` is invertible in `B` is already invertible in `A`. -/
def IsInverseClosed {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) : Prop :=
  ∀ a : A, IsUnit (φ a) → IsUnit a
/-- Definitional unfolding of `IsInverseClosed`. -/
theorem isInverseClosed_def {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) :
    IsInverseClosed φ = (∀ a : A, IsUnit (φ a) → IsUnit a) := by rw [IsInverseClosed]
/-- Equivalence characterization of `IsInverseClosed`. -/
@[simp, grind =] theorem isInverseClosed_iff {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) :
    IsInverseClosed φ ↔ ∀ a : A, IsUnit (φ a) → IsUnit a := by rw [isInverseClosed_def]
/-- Composition of inverse-closed ring homomorphisms is inverse-closed. -/
theorem IsInverseClosed.comp {A B C : Type*} [Ring A] [Ring B] [Ring C]
    {φ : A →+* B} {ψ : B →+* C} (hψ : IsInverseClosed ψ) (hφ : IsInverseClosed φ) :
    IsInverseClosed (ψ.comp φ) := by
  rw [isInverseClosed_iff] at hψ hφ ⊢; exact fun a ha ↦ hφ a (hψ (φ a) ha)

/-- A nested pair `φ : A →ₐ[ℂ] B` of unital complex Banach algebras with common identity forms
a **Wiener pair** if `φ` is injective and inverse-closed. -/
def IsWienerPair {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] (φ : A →ₐ[ℂ] B) : Prop :=
  Function.Injective φ ∧ IsInverseClosed φ.toRingHom
/-- Definitional unfolding of `IsWienerPair`. -/
theorem isWienerPair_def {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] (φ : A →ₐ[ℂ] B) :
    IsWienerPair φ = (Function.Injective φ ∧ IsInverseClosed φ.toRingHom) := by rw [IsWienerPair]
/-- Equivalence characterization of `IsWienerPair`. -/
@[simp, grind =] theorem isWienerPair_iff {A B : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [NormedRing B] [NormedAlgebra ℂ B] (φ : A →ₐ[ℂ] B) :
    IsWienerPair φ ↔ Function.Injective φ ∧ ∀ a : A, IsUnit (φ a) → IsUnit a := by
  rw [isWienerPair_def, isInverseClosed_iff]; rfl
/-- Transitivity of Wiener pairs under composition of unital algebra homomorphisms. -/
theorem IsWienerPair.comp {A B C : Type*}
    [NormedRing A] [NormedAlgebra ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B]
    [NormedRing C] [NormedAlgebra ℂ C]
    {φ : A →ₐ[ℂ] B} {ψ : B →ₐ[ℂ] C} (hψ : IsWienerPair ψ) (hφ : IsWienerPair φ) :
    IsWienerPair (ψ.comp φ) := by
  rw [isWienerPair_iff] at hψ hφ ⊢
  exact ⟨hψ.1.comp hφ.1, fun a ha ↦ hφ.2 a (hψ.2 (φ a) ha)⟩
/-- Spectral inclusion `spectrum ℂ (φ a) ⊆ spectrum ℂ a` for unital algebra homomorphisms. -/
theorem spectrum_subset_of_algHom {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (a : A) : spectrum ℂ (φ a) ⊆ spectrum ℂ a :=
  StarAlgebra.spectrum_subset_of_algHom φ a
/-- Spectral invariance characterization of Wiener pairs. -/
theorem isWienerPair_iff_spectrum_eq {A B : Type*}
    [NormedRing A] [NormedAlgebra ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] (φ : A →ₐ[ℂ] B) :
    IsWienerPair φ ↔ Function.Injective φ ∧ ∀ a : A, spectrum ℂ (φ a) = spectrum ℂ a := by
  rw [isWienerPair_iff, StarAlgebra.isUnit_imp_iff_spectrum_eq_of_algHom φ]

/-- Inverse-closedness predicate for a `StarSubalgebra ℂ B` of a Banach `⋆`-algebra `B`. -/
def StarSubalgebraIsWienerPair {B : Type*} [NormedRing B] [StarRing B]
    [NormedAlgebra ℂ B] [StarModule ℂ B] (S : StarSubalgebra ℂ B) : Prop :=
  ∀ a : S, IsUnit (a : B) → IsUnit a
/-- Definitional unfolding of `StarSubalgebraIsWienerPair`. -/
theorem starSubalgebraIsWienerPair_def {B : Type*} [NormedRing B]
    [StarRing B] [NormedAlgebra ℂ B] [StarModule ℂ B] (S : StarSubalgebra ℂ B) :
    StarSubalgebraIsWienerPair S = (∀ a : S, IsUnit (a : B) → IsUnit a) := by
  rw [StarSubalgebraIsWienerPair]
/-- Equivalence characterization of `StarSubalgebraIsWienerPair`. -/
@[simp, grind =] theorem starSubalgebraIsWienerPair_iff {B : Type*} [NormedRing B]
    [StarRing B] [NormedAlgebra ℂ B] [StarModule ℂ B]
    (S : StarSubalgebra ℂ B) :
    StarSubalgebraIsWienerPair S ↔ ∀ a : S, IsUnit (a : B) → IsUnit a := by
  rw [starSubalgebraIsWienerPair_def]

section HulanickiSection

variable {A B : Type*}
  [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
  [NormedRing B] [StarRing B] [NormedAlgebra ℂ B]
  [StarAlgebra.IsSymmetricStarAlgebra B]

/-- If `φ : A →⋆ₐ[ℂ] B` is a Wiener pair into a symmetric complex Banach `⋆`-algebra `B`, then
`A` is symmetric. -/
theorem isSymmetricStarAlgebra_of_isWienerPair (φ : A →⋆ₐ[ℂ] B) (hW : IsWienerPair φ.toAlgHom) :
    StarAlgebra.IsSymmetricStarAlgebra A := by
  rw [isWienerPair_iff] at hW; exact StarAlgebra.isSymmetricStarAlgebra_of_isUnit_map φ hW.2

variable [StarModule ℂ A] [StarModule ℂ B] [CompleteSpace B]

/-- **Hulanicki's Lemma**: for an injective unital `⋆`-algebra homomorphism `φ : A →⋆ₐ[ℂ] B`
between unital complex Banach `⋆`-algebras with `B` symmetric, the Wiener-pair property,
spectral-radius equality on self-adjoint elements, and spectral-radius domination on
self-adjoint elements are equivalent. -/
theorem hulanicki_proposition (φ : A →⋆ₐ[ℂ] B) (hinj : Function.Injective φ) :
    List.TFAE [
      IsWienerPair φ.toAlgHom,
      ∀ h : A, IsSelfAdjoint h → spectralRadius ℂ h = spectralRadius ℂ (φ h),
      ∀ h : A, IsSelfAdjoint h → spectralRadius ℂ h ≤ spectralRadius ℂ (φ h)] := by
  have htfae := StarAlgebra.hulanicki_lemma_tfae φ
  tfae_have 1 ↔ 2 := by
    rw [isWienerPair_iff]
    exact ⟨fun h ↦ (htfae.out 1 2).mp h.2, fun h ↦ ⟨hinj, (htfae.out 2 1).mp h⟩⟩
  tfae_have 2 ↔ 3 := htfae.out 2 3
  tfae_finish

/-- Gelfand-radius formulation of Hulanicki's lemma. -/
theorem hulanicki_proposition_gelfand [CompleteSpace A] (φ : A →⋆ₐ[ℂ] B)
    (hinj : Function.Injective φ) :
    List.TFAE [
      IsWienerPair φ.toAlgHom,
      ∀ h : A, IsSelfAdjoint h → gelfandRadius h = gelfandRadius (φ h),
      ∀ h : A, IsSelfAdjoint h → gelfandRadius h ≤ gelfandRadius (φ h)] := by
  have htfae := StarAlgebra.hulanicki_lemma_gelfandRadius_tfae φ
  tfae_have 1 ↔ 2 := by
    rw [isWienerPair_iff]
    exact ⟨fun h ↦ (htfae.out 1 2).mp h.2, fun h ↦ ⟨hinj, (htfae.out 2 1).mp h⟩⟩
  tfae_have 2 ↔ 3 := htfae.out 2 3
  tfae_finish

/-- Hulanicki criterion yielding both `IsWienerPair` and `IsSymmetricStarAlgebra`. -/
theorem isWienerPair_and_isSymmetric_of_spectralRadius_le (φ : A →⋆ₐ[ℂ] B)
    (hinj : Function.Injective φ)
    (hspec : ∀ h : A, IsSelfAdjoint h → spectralRadius ℂ h ≤ spectralRadius ℂ (φ h)) :
    IsWienerPair φ.toAlgHom ∧ StarAlgebra.IsSymmetricStarAlgebra A := by
  have hW : IsWienerPair φ.toAlgHom := ((hulanicki_proposition φ hinj).out 3 1).mp hspec
  exact ⟨hW, isSymmetricStarAlgebra_of_isWienerPair φ hW⟩

/-- `gelfandRadius` specialization of `isWienerPair_and_isSymmetric_of_spectralRadius_le`. -/
theorem isWienerPair_and_isSymmetric_of_gelfandRadius_le [CompleteSpace A] (φ : A →⋆ₐ[ℂ] B)
    (hinj : Function.Injective φ)
    (hg : ∀ h : A, IsSelfAdjoint h → gelfandRadius h ≤ gelfandRadius (φ h)) :
    IsWienerPair φ.toAlgHom ∧ StarAlgebra.IsSymmetricStarAlgebra A := by
  have hW : IsWienerPair φ.toAlgHom := ((hulanicki_proposition_gelfand φ hinj).out 3 1).mp hg
  exact ⟨hW, isSymmetricStarAlgebra_of_isWienerPair φ hW⟩

end HulanickiSection
end WienerPairsAndHulanicki

/-! ### Weights, Relatively Separated Sets, Riesz–Thorin, and Operator Matrices -/

section SectionTwoPreliminaries

/-- Structural properties of an admissible weight on `ℝ^d`. -/
theorem admissible_props {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν : WeightSpace.IsAdmissibleWeight ν) :
    WeightSpace.IsWeight ν ∧ WeightSpace.IsSubmultWeight ν ∧ WeightSpace.IsBalancedWeight ν ∧
      WeightSpace.IsSymmWeight ν ∧ ν 0 = 1 ∧ ∀ x, 1 ≤ ν x :=
  ⟨hν.isWeight, hν.isSubmultWeight, hν.isBalancedWeight, hν.isSymmWeight, hν.apply_zero,
    hν.one_le⟩

/-- Uniform discrete polynomial summability bound on a relatively separated set `X ⊆ ℝ^d`. -/
theorem separatedlemma_a_le {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : WeightSpace.IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin d), ∑' k : X, (1 + ‖x - k.1‖) ^ (-s) ≤ C :=
  hX.exists_tsum_one_add_norm_rpow_neg_le hs

/-- Exact supremum equality for discrete polynomial summability on nonempty `X ⊆ ℝ^d`. -/
theorem separatedlemma_a {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : WeightSpace.IsRelativelySeparated X) [Nonempty X] {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ C > 0, (⨆ x : EuclideanSpace ℝ (Fin d), ∑' k : X, (1 + ‖x - k.1‖) ^ (-s)) = C :=
  hX.exists_iSup_tsum_one_add_norm_rpow_neg_eq hs

/-- Discrete polynomial off-diagonal convolution inequality for `s > d` on `X ⊆ ℝ^d`. -/
theorem separatedlemma_b {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : WeightSpace.IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ k l : X,
      ∑' n : X, (1 + ‖k.1 - n.1‖) ^ (-s) * (1 + ‖l.1 - n.1‖) ^ (-s) ≤
        C * (1 + ‖k.1 - l.1‖) ^ (-s) :=
  hX.exists_tsum_one_add_norm_rpow_neg_mul_le hs

/-- Weighted Bochner sequence-space duality `(ℓ_w^q(ι; B))^* ≅ ℓ_{1/w}^p(ι; B^*)` (`1 ≤ q < ∞`,
`1/p + 1/q = 1`), formalizing §2.4 (`main.tex` L312). -/
def weightedLp_bochnerDualEquiv {ι B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hq : q ≠ ∞) :
    SequenceSpace.WeightedLp p (fun i ↦ (w i)⁻¹) (fun i ↦ inv_pos.mpr (hw i)) (StrongDual ℂ B)
      ≃ₗᵢ[ℂ] StrongDual ℂ (SequenceSpace.WeightedLp q w hw B) :=
  SequenceSpace.WeightedLp.bochnerDualEquiv ℂ B p q w hw hq

/-- Bochner Riesz–Thorin interpolation on weighted sequence spaces `ℓ^p_w(ι; B)` (`1 ≤ p ≤ ∞`). -/
theorem riesz_thorin_bochner {ι B : Type*} [DecidableEq ι] [NormedAddCommGroup B]
    [NormedSpace ℂ B] [CompleteSpace B] {w : ι → ℝ} [Fact (∀ i, 0 < w i)]
    (T₁ : SequenceSpace.WeightedLp 1 w Fact.out B →L[ℂ]
      SequenceSpace.WeightedLp 1 w Fact.out B)
    (Tinf : SequenceSpace.WeightedLp ∞ w Fact.out B →L[ℂ]
      SequenceSpace.WeightedLp ∞ w Fact.out B)
    (hagree : ∀ (i : ι) (b : B) (j : ι),
      T₁ (SequenceSpace.WeightedLp.single 1 i b) j =
        Tinf (SequenceSpace.WeightedLp.single ∞ i b) j)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ Tp : SequenceSpace.WeightedLp p w Fact.out B →L[ℂ]
        SequenceSpace.WeightedLp p w Fact.out B,
      (∀ (i : ι) (b : B) (j : ι),
        Tp (SequenceSpace.WeightedLp.single p i b) j =
          T₁ (SequenceSpace.WeightedLp.single 1 i b) j) ∧
      ‖Tp‖ ≤ max ‖T₁‖ ‖Tinf‖ :=
  ⟨Interpolation.weightedLpInterpOneTopCLM T₁ Tinf hagree p,
    Interpolation.weightedLpInterpOneTopCLM_single T₁ Tinf hagree p,
    Interpolation.norm_weightedLpInterpOneTopCLM_le_max T₁ Tinf hagree p⟩

/-- Unique `B(H)`-valued matrix representation of a bounded operator on `ℓ²(ι; H)`. -/
theorem lemma_bounded_two_of_clm {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : BoundedHilbertSeqOp ι H) :
    ∃! M : OpMatrix ι H, ∀ (f : HilbertSeq ι H) (k : ι),
      HasSum (fun l : ι ↦ M k l (f l)) ((A f) k) :=
  ⟨InnerProductSpace.opMatrix A, InnerProductSpace.hasSum_opMatrix_apply A,
    fun M hM ↦ InnerProductSpace.eq_opMatrix_of_hasSum A M hM⟩

/-- Full-domain boundedness converse for `B(H)`-valued matrices on `ℓ²(ι; H)`. -/
theorem lemma_bounded_two_of_fullDomain {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : OpMatrix ι H}
    (hM : InnerProductSpace.IsFullDomainOpMatrix M) :
    ∃! A : BoundedHilbertSeqOp ι H, InnerProductSpace.opMatrix A = M ∧
      ∀ (f : HilbertSeq ι H) (k : ι), HasSum (fun l : ι ↦ M k l (f l)) ((A f) k) :=
  ⟨InnerProductSpace.opMatrixCLM M hM,
    ⟨InnerProductSpace.opMatrix_opMatrixCLM M hM,
      InnerProductSpace.hasSum_opMatrixCLM_apply M hM⟩,
    fun _ ⟨hA, _⟩ ↦ InnerProductSpace.eq_of_opMatrix_eq
      (hA.trans (InnerProductSpace.opMatrix_opMatrixCLM M hM).symm)⟩

/-- Strong-operator-topology matrix multiplication for `A ∘L B` on `ℓ²(ι; H)`. -/
theorem opMatrix_comp_hasSum_sot {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : BoundedHilbertSeqOp ι H) (k l : ι) (v : H) :
    HasSum (fun n : ι ↦ InnerProductSpace.opMatrix A k n (InnerProductSpace.opMatrix B n l v))
      (InnerProductSpace.opMatrix (A ∘L B) k l v) :=
  InnerProductSpace.hasSum_opMatrix_mul_apply A B k l v

/-- Operator-norm matrix multiplication for `A ∘L B` under norm summability. -/
theorem opMatrix_comp_hasSum_norm {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A B : BoundedHilbertSeqOp ι H) (k l : ι)
    (hnorm : Summable fun n : ι ↦
      ‖InnerProductSpace.opMatrix A k n‖ * ‖InnerProductSpace.opMatrix B n l‖) :
    HasSum (fun n : ι ↦ InnerProductSpace.opMatrix A k n ∘L InnerProductSpace.opMatrix B n l)
      (InnerProductSpace.opMatrix (A ∘L B) k l) :=
  InnerProductSpace.hasSum_opMatrix_mul_of_norm_summable A B k l hnorm

/-- Canonical operator matrix of the Hilbert-space adjoint `A.adjoint`. -/
theorem adjoint_matrix {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : BoundedHilbertSeqOp ι H) (k l : ι) :
    InnerProductSpace.opMatrix A.adjoint k l = (InnerProductSpace.opMatrix A l k).adjoint :=
  InnerProductSpace.opMatrix_adjoint A k l

end SectionTwoPreliminaries

/-! ### Shared `ENNReal`-Guarded Matrix Norms for Schur, Jaffard, and Baskakov Spaces -/

section ENormHelpers

/-- The `ℓ^p` extended norm of a family of `ℝ≥0∞` entries for `0 < p ≤ ∞`. -/
def lpENorm {ι : Type*} (p : ℝ≥0∞) (f : ι → ℝ≥0∞) : ℝ≥0∞ :=
  if p = ∞ then ⨆ i, f i else (∑' i, (f i) ^ p.toReal) ^ (1 / p.toReal)
/-- Definitional unfolding of `lpENorm`. -/
theorem lpENorm_def {ι : Type*} (p : ℝ≥0∞) (f : ι → ℝ≥0∞) :
    lpENorm p f = if p = ∞ then ⨆ i, f i else (∑' i, (f i) ^ p.toReal) ^ (1 / p.toReal) := by
  rw [lpENorm]
/-- Evaluation of `lpENorm` at `p = ∞`. -/
@[simp, grind =] theorem lpENorm_top {ι : Type*} (f : ι → ℝ≥0∞) : lpENorm ∞ f = ⨆ i, f i := by
  rw [lpENorm_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
/-- Evaluation of `lpENorm` at `p = 1`. -/
@[simp, grind =] theorem lpENorm_one {ι : Type*} (f : ι → ℝ≥0∞) : lpENorm 1 f = ∑' i, f i := by
  rw [lpENorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h ENNReal.one_ne_top]; simp
/-- Evaluation of `lpENorm` for finite `p ≠ ∞`. -/
theorem lpENorm_of_ne_top {ι : Type*} {p : ℝ≥0∞} (hp : p ≠ ∞) (f : ι → ℝ≥0∞) :
    lpENorm p f = (∑' i, (f i) ^ p.toReal) ^ (1 / p.toReal) := by
  rw [lpENorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp]
/-- Monotonicity of `lpENorm` in the entrywise family. -/
theorem lpENorm_mono {ι : Type*} {p : ℝ≥0∞} (f g : ι → ℝ≥0∞) (h : ∀ i, f i ≤ g i) :
    lpENorm p f ≤ lpENorm p g := by
  rcases eq_or_ne p ∞ with rfl | hp
  · simpa only [lpENorm_top] using iSup_mono h
  · rw [lpENorm_of_ne_top hp, lpENorm_of_ne_top hp]
    exact ENNReal.rpow_le_rpow
      (tsum_le_tsum fun i ↦ ENNReal.rpow_le_rpow (h i) ENNReal.toReal_nonneg) (by positivity)
/-- `lpENorm` of the zero family vanishes for `p ≠ 0`. -/
@[simp, grind =] theorem lpENorm_zero {ι : Type*} {p : ℝ≥0∞} (hp : p ≠ 0) :
    lpENorm p (fun _ : ι ↦ (0 : ℝ≥0∞)) = 0 := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp [lpENorm_top]
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
    rw [lpENorm_of_ne_top hp_top, show (fun _ : ι ↦ (0 : ℝ≥0∞) ^ p.toReal) = fun _ ↦ 0 from
      funext fun _ ↦ ENNReal.zero_rpow_of_pos hp_pos,
      tsum_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)]
/-- Positive homogeneity of `lpENorm` for `p ≠ 0`. -/
theorem lpENorm_const_mul {ι : Type*} {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℝ≥0∞) (f : ι → ℝ≥0∞) :
    lpENorm p (fun i ↦ c * f i) = c * lpENorm p f := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [lpENorm_top, ENNReal.mul_iSup]
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
    rw [lpENorm_of_ne_top hp_top, lpENorm_of_ne_top hp_top]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, ENNReal.tsum_mul_left,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp_pos).le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
/-- Every entry `f i` is bounded above by `lpENorm p f` for `p ≠ 0`. -/
theorem le_lpENorm {ι : Type*} {p : ℝ≥0∞} (hp : p ≠ 0) (f : ι → ℝ≥0∞) (i : ι) :
    f i ≤ lpENorm p f := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [lpENorm_top]; exact le_iSup f i
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
    rw [lpENorm_of_ne_top hp_top]
    calc f i = ((f i) ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
      _ ≤ (∑' j, (f j) ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (le_tsum (fun j ↦ (f j) ^ p.toReal) i) (one_div_pos.mpr hp_pos).le
/-- Connection between `lpENorm` and `Memℓp` for `0 < p ≤ ∞`. -/
theorem lpENorm_lt_top_iff_memℓp {ι : Type*} {p : ℝ≥0∞} (hp : p ≠ 0) {g : ι → ℝ}
    (hg : ∀ i, 0 ≤ g i) : lpENorm p (fun i ↦ ENNReal.ofReal (g i)) < ∞ ↔ Memℓp g p := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [lpENorm_top, memℓp_infty_iff]
    refine ⟨fun hlt ↦ ⟨(⨆ i, ENNReal.ofReal (g i)).toReal, ?_⟩, fun ⟨C, hC⟩ ↦ ?_⟩
    · rintro _ ⟨i, rfl⟩; dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hg i)]
      simpa only [ENNReal.toReal_ofReal (hg i)] using
        ENNReal.toReal_mono hlt.ne (le_iSup (fun j ↦ ENNReal.ofReal (g j)) i)
    · have hle : (⨆ i, ENNReal.ofReal (g i)) ≤ ENNReal.ofReal C := iSup_le fun i ↦ by
        have hi : ‖g i‖ ≤ C := hC ⟨i, rfl⟩; rw [Real.norm_eq_abs, abs_of_nonneg (hg i)] at hi
        exact ENNReal.ofReal_le_ofReal hi
      exact hle.trans_lt ENNReal.ofReal_lt_top
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
    rw [lpENorm_of_ne_top hp_top, memℓp_gen_iff hp_pos]
    have hfun : (fun i ↦ ENNReal.ofReal (g i) ^ p.toReal) =
        fun i ↦ ENNReal.ofReal (‖g i‖ ^ p.toReal) := funext fun i ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg i), ENNReal.ofReal_rpow_of_nonneg (hg i) hp_pos.le]
    rw [hfun, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp_pos)]
    refine ⟨fun hlt ↦ summable_of_sum_le (c := (∑' i, ENNReal.ofReal (‖g i‖ ^ p.toReal)).toReal)
      (fun i ↦ Real.rpow_nonneg (norm_nonneg _) _) fun s ↦ ?_, fun hsum ↦ ?_⟩
    · have hsum_le : ∑ i ∈ s, ENNReal.ofReal (‖g i‖ ^ p.toReal) ≤
          ∑' i, ENNReal.ofReal (‖g i‖ ^ p.toReal) := sum_le_tsum s
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _] at hsum_le
      simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦
        Real.rpow_nonneg (norm_nonneg _) _)] using ENNReal.toReal_mono hlt.ne hsum_le
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum]
      exact ENNReal.ofReal_lt_top
/-- Exact identification of `lpENorm` with `ENNReal.ofReal ‖f‖` for `f : WeightedLp p w hw B`. -/
theorem lpENorm_eq_ofReal_weightedLp_norm {ι B : Type*} [NormedAddCommGroup B]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ι → ℝ} {hw : ∀ i, 0 < w i}
    (f : SequenceSpace.WeightedLp p w hw B) :
    lpENorm p (fun i ↦ ENNReal.ofReal (w i * ‖f i‖)) = ENNReal.ofReal ‖f‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hnn : ∀ i, 0 ≤ w i * ‖f i‖ := fun i ↦ mul_nonneg (hw i).le (norm_nonneg _)
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [lpENorm_top]
    refine le_antisymm (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal
      (SequenceSpace.WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero f i)) ?_
    by_cases hne : Nonempty ι
    · have hfin : (⨆ j, ENNReal.ofReal (w j * ‖f j‖)) ≠ ∞ := ne_of_lt ((iSup_le fun j ↦
        ENNReal.ofReal_le_ofReal (SequenceSpace.WeightedLp.norm_mul_apply_le_norm
          ENNReal.top_ne_zero f j)).trans_lt ENNReal.ofReal_lt_top)
      have hle : ‖f‖ ≤ (⨆ i, ENNReal.ofReal (w i * ‖f i‖)).toReal :=
        SequenceSpace.WeightedLp.norm_le_of_forall_mul_le f ENNReal.toReal_nonneg fun i ↦ by
          simpa only [ENNReal.toReal_ofReal (hnn i)] using
            ENNReal.toReal_mono hfin (le_iSup (fun j ↦ ENNReal.ofReal (w j * ‖f j‖)) i)
      exact (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_toReal_le
    · rw [not_nonempty_iff] at hne
      rw [SequenceSpace.WeightedLp.eq_zero' f, norm_zero, ENNReal.ofReal_zero]
      exact zero_le
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    rw [lpENorm_of_ne_top hp_top, SequenceSpace.WeightedLp.norm_eq_tsum_rpow_mul hp_pos]
    have htsum : (∑' i, ENNReal.ofReal (w i * ‖f i‖) ^ p.toReal) =
        ENNReal.ofReal (∑' i, (w i * ‖f i‖) ^ p.toReal) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.rpow_nonneg (hnn i) _)
        (SequenceSpace.WeightedLp.hasSum_mul_norm_rpow hp_pos f).summable]
      exact tsum_congr fun i ↦ ENNReal.ofReal_rpow_of_nonneg (hnn i) hp_pos.le
    rw [htsum, ENNReal.ofReal_rpow_of_nonneg
      (tsum_nonneg fun i ↦ Real.rpow_nonneg (hnn i) _) (one_div_pos.mpr hp_pos).le]

end ENormHelpers

section MatrixENorms
section SchurAndJaffard

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Row `ℓ^p_ν` extended norm of an operator-valued matrix `M : OpMatrix X H` (`X ⊆ ℝ^d`). -/
def schurRowENorm (ν : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ≥0∞)
    (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) : ℝ≥0∞ :=
  ⨆ k : X, lpENorm p (fun l : X ↦ ENNReal.ofReal (ν (k.1 - l.1) * ‖M k l‖))
/-- Definitional unfolding of `schurRowENorm`. -/
theorem schurRowENorm_def (ν : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ≥0∞)
    (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) :
    schurRowENorm ν p X M =
      ⨆ k : X, lpENorm p (fun l : X ↦ ENNReal.ofReal (ν (k.1 - l.1) * ‖M k l‖)) := by
  rw [schurRowENorm]
/-- Column `ℓ^p_ν` extended norm of an operator-valued matrix `M : OpMatrix X H` (`X ⊆ ℝ^d`). -/
def schurColENorm (ν : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ≥0∞)
    (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) : ℝ≥0∞ :=
  ⨆ l : X, lpENorm p (fun k : X ↦ ENNReal.ofReal (ν (k.1 - l.1) * ‖M k l‖))
/-- Definitional unfolding of `schurColENorm`. -/
theorem schurColENorm_def (ν : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ≥0∞)
    (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) :
    schurColENorm ν p X M =
      ⨆ l : X, lpENorm p (fun k : X ↦ ENNReal.ofReal (ν (k.1 - l.1) * ‖M k l‖)) := by
  rw [schurColENorm]
/-- Weighted Schur extended norm `max (schurRowENorm ν p X M) (schurColENorm ν p X M)`. -/
def schurENorm (ν : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ≥0∞)
    (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) : ℝ≥0∞ :=
  max (schurRowENorm ν p X M) (schurColENorm ν p X M)
/-- Definitional unfolding of `schurENorm`. -/
theorem schurENorm_def (ν : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ≥0∞)
    (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) :
    schurENorm ν p X M = max (schurRowENorm ν p X M) (schurColENorm ν p X M) := by rw [schurENorm]
/-- Jaffard / off-diagonal decay extended norm `⨆ k l : X, ν(k - l) ‖M k l‖`. -/
def jaffardENorm (ν : EuclideanSpace ℝ (Fin d) → ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (M : OpMatrix X H) : ℝ≥0∞ :=
  ⨆ k : X, ⨆ l : X, ENNReal.ofReal (ν (k.1 - l.1) * ‖M k l‖)
/-- Definitional unfolding of `jaffardENorm`. -/
theorem jaffardENorm_def (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) :
    jaffardENorm ν X M = ⨆ k : X, ⨆ l : X, ENNReal.ofReal (ν (k.1 - l.1) * ‖M k l‖) := by
  rw [jaffardENorm]
/-- At `p = ∞`, `schurRowENorm` coincides with `jaffardENorm`. -/
@[simp, grind =] theorem schurRowENorm_top (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) :
    schurRowENorm ν ∞ X M = jaffardENorm ν X M := by
  simp only [schurRowENorm_def, lpENorm_top, jaffardENorm_def]
/-- At `p = ∞`, `schurColENorm` coincides with `jaffardENorm`. -/
@[simp, grind =] theorem schurColENorm_top (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) :
    schurColENorm ν ∞ X M = jaffardENorm ν X M := by
  simp only [schurColENorm_def, lpENorm_top, jaffardENorm_def]; exact iSup_comm
/-- At `p = ∞`, `schurENorm` coincides with `jaffardENorm`. -/
@[simp, grind =] theorem schurENorm_top (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) :
    schurENorm ν ∞ X M = jaffardENorm ν X M := by
  rw [schurENorm_def, schurRowENorm_top, schurColENorm_top, max_self]
/-- Evaluation of `schurRowENorm` at `p = 1`. -/
@[simp, grind =] theorem schurRowENorm_one (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) :
    schurRowENorm ν 1 X M = ⨆ k : X, ∑' l : X, ENNReal.ofReal (ν (k.1 - l.1) * ‖M k l‖) := by
  simp only [schurRowENorm_def, lpENorm_one]
/-- Evaluation of `schurColENorm` at `p = 1`. -/
@[simp, grind =] theorem schurColENorm_one (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) :
    schurColENorm ν 1 X M = ⨆ l : X, ∑' k : X, ENNReal.ofReal (ν (k.1 - l.1) * ‖M k l‖) := by
  simp only [schurColENorm_def, lpENorm_one]
/-- Monotonicity of `schurRowENorm` under entrywise norm domination. -/
theorem schurRowENorm_mono {ν : EuclideanSpace ℝ (Fin d) → ℝ} (hν : ∀ x, 0 ≤ ν x) (p : ℝ≥0∞)
    {X : Set (EuclideanSpace ℝ (Fin d))} {M N : OpMatrix X H} (hMN : ∀ k l, ‖M k l‖ ≤ ‖N k l‖) :
    schurRowENorm ν p X M ≤ schurRowENorm ν p X N := by
  rw [schurRowENorm_def, schurRowENorm_def]
  exact iSup_mono fun k ↦ lpENorm_mono _ _ fun l ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hMN k l) (hν _))
/-- Monotonicity of `schurColENorm` under entrywise norm domination. -/
theorem schurColENorm_mono {ν : EuclideanSpace ℝ (Fin d) → ℝ} (hν : ∀ x, 0 ≤ ν x) (p : ℝ≥0∞)
    {X : Set (EuclideanSpace ℝ (Fin d))} {M N : OpMatrix X H} (hMN : ∀ k l, ‖M k l‖ ≤ ‖N k l‖) :
    schurColENorm ν p X M ≤ schurColENorm ν p X N := by
  rw [schurColENorm_def, schurColENorm_def]
  exact iSup_mono fun l ↦ lpENorm_mono _ _ fun k ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hMN k l) (hν _))
/-- Monotonicity of `schurENorm` under entrywise norm domination. -/
theorem schurENorm_mono {ν : EuclideanSpace ℝ (Fin d) → ℝ} (hν : ∀ x, 0 ≤ ν x) (p : ℝ≥0∞)
    {X : Set (EuclideanSpace ℝ (Fin d))} {M N : OpMatrix X H} (hMN : ∀ k l, ‖M k l‖ ≤ ‖N k l‖) :
    schurENorm ν p X M ≤ schurENorm ν p X N := by
  rw [schurENorm_def, schurENorm_def]
  exact max_le_max (schurRowENorm_mono hν p hMN) (schurColENorm_mono hν p hMN)
/-- Monotonicity of `schurENorm` in the weight function. -/
theorem schurENorm_mono_weight {u ν : EuclideanSpace ℝ (Fin d) → ℝ} (huv : ∀ x, u x ≤ ν x)
    (p : ℝ≥0∞) (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) :
    schurENorm u p X M ≤ schurENorm ν p X M := by
  rw [schurENorm_def, schurENorm_def, schurRowENorm_def, schurRowENorm_def,
    schurColENorm_def, schurColENorm_def]
  exact max_le_max
    (iSup_mono fun _ ↦ lpENorm_mono _ _ fun _ ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (huv _) (norm_nonneg _)))
    (iSup_mono fun _ ↦ lpENorm_mono _ _ fun _ ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (huv _) (norm_nonneg _)))
/-- Monotonicity of `jaffardENorm` under entrywise norm domination. -/
theorem jaffardENorm_mono {ν : EuclideanSpace ℝ (Fin d) → ℝ} (hν : ∀ x, 0 ≤ ν x)
    {X : Set (EuclideanSpace ℝ (Fin d))} {M N : OpMatrix X H} (hMN : ∀ k l, ‖M k l‖ ≤ ‖N k l‖) :
    jaffardENorm ν X M ≤ jaffardENorm ν X N := by
  simpa only [schurENorm_top] using schurENorm_mono hν ∞ hMN
/-- Monotonicity of `jaffardENorm` in the weight function. -/
theorem jaffardENorm_mono_weight {u ν : EuclideanSpace ℝ (Fin d) → ℝ} (huv : ∀ x, u x ≤ ν x)
    (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) :
    jaffardENorm u X M ≤ jaffardENorm ν X M := by
  simpa only [schurENorm_top] using schurENorm_mono_weight huv ∞ X M
/-- Single-entry weighted bound by `schurENorm` for `p ≠ 0`. -/
theorem ofReal_weight_mul_norm_le_schurENorm (ν : EuclideanSpace ℝ (Fin d) → ℝ) {p : ℝ≥0∞}
    (hp : p ≠ 0) (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) (k l : X) :
    ENNReal.ofReal (ν (k.1 - l.1) * ‖M k l‖) ≤ schurENorm ν p X M := by
  rw [schurENorm_def, schurRowENorm_def]
  exact (le_lpENorm hp (fun l' : X ↦ ENNReal.ofReal (ν (k.1 - l'.1) * ‖M k l'‖)) l).trans
    ((le_iSup (fun k' : X ↦ lpENorm p (fun l' : X ↦
      ENNReal.ofReal (ν (k'.1 - l'.1) * ‖M k' l'‖))) k).trans (le_max_left _ _))
/-- Single-entry weighted bound by `jaffardENorm`. -/
theorem ofReal_weight_mul_norm_le_jaffardENorm (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) (k l : X) :
    ENNReal.ofReal (ν (k.1 - l.1) * ‖M k l‖) ≤ jaffardENorm ν X M := by
  simpa only [schurENorm_top] using
    ofReal_weight_mul_norm_le_schurENorm ν ENNReal.top_ne_zero X M k l
/-- `jaffardENorm` is dominated by `schurENorm` for every `p ≠ 0`. -/
theorem jaffardENorm_le_schurENorm (ν : EuclideanSpace ℝ (Fin d) → ℝ) {p : ℝ≥0∞} (hp : p ≠ 0)
    (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) :
    jaffardENorm ν X M ≤ schurENorm ν p X M := by
  rw [jaffardENorm_def]
  exact iSup₂_le fun k l ↦ ofReal_weight_mul_norm_le_schurENorm ν hp X M k l

variable [CompleteSpace H]

/-- Adjoint-transpose exchanges row and column Schur norms when `ν` is symmetric. -/
theorem schurRowENorm_opMatrixStar {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν : WeightSpace.IsSymmWeight ν) (p : ℝ≥0∞) (X : Set (EuclideanSpace ℝ (Fin d)))
    (M : OpMatrix X H) : schurRowENorm ν p X (opMatrixStar M) = schurColENorm ν p X M := by
  simp only [schurRowENorm_def, schurColENorm_def]
  refine iSup_congr fun k ↦ congrArg (lpENorm p) (funext fun l ↦ ?_)
  rw [norm_opMatrixStar_apply, ← hν (l.1 - k.1), neg_sub]
/-- Adjoint-transpose exchanges column and row Schur norms when `ν` is symmetric. -/
theorem schurColENorm_opMatrixStar {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν : WeightSpace.IsSymmWeight ν) (p : ℝ≥0∞) (X : Set (EuclideanSpace ℝ (Fin d)))
    (M : OpMatrix X H) : schurColENorm ν p X (opMatrixStar M) = schurRowENorm ν p X M := by
  simp only [schurRowENorm_def, schurColENorm_def]
  refine iSup_congr fun l ↦ congrArg (lpENorm p) (funext fun k ↦ ?_)
  rw [norm_opMatrixStar_apply, ← hν (l.1 - k.1), neg_sub]
/-- Symmetry of `schurENorm` under `opMatrixStar` for symmetric weights `ν`. -/
@[grind =] theorem schurENorm_opMatrixStar {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν : WeightSpace.IsSymmWeight ν) (p : ℝ≥0∞) (X : Set (EuclideanSpace ℝ (Fin d)))
    (M : OpMatrix X H) : schurENorm ν p X (opMatrixStar M) = schurENorm ν p X M := by
  rw [schurENorm_def, schurRowENorm_opMatrixStar hν, schurColENorm_opMatrixStar hν, max_comm,
    ← schurENorm_def]
/-- Symmetry of `jaffardENorm` under `opMatrixStar` for symmetric weights `ν`. -/
@[grind =] theorem jaffardENorm_opMatrixStar {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν : WeightSpace.IsSymmWeight ν) (X : Set (EuclideanSpace ℝ (Fin d))) (M : OpMatrix X H) :
    jaffardENorm ν X (opMatrixStar M) = jaffardENorm ν X M := by
  simpa only [schurENorm_top] using schurENorm_opMatrixStar hν ∞ X M

end SchurAndJaffard

/-- Ambient row Bochner Banach space `ℓ^∞(X; ℓ^p_{ν(k - ·)}(X; B(H)))`. -/
abbrev SchurRowSpace {d : ℕ} (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < ν x)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Set (EuclideanSpace ℝ (Fin d))) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ :=
  lp (fun k : X ↦ SequenceSpace.WeightedLp p (fun l : X ↦ ν (k.1 - l.1))
    (fun l ↦ (Fact.out : ∀ x, 0 < ν x) (k.1 - l.1)) (H →L[ℂ] H)) ∞

/-- Ambient column Bochner Banach space `ℓ^∞(X; ℓ^p_{ν(· - l)}(X; B(H)))`. -/
abbrev SchurColSpace {d : ℕ} (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < ν x)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Set (EuclideanSpace ℝ (Fin d))) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ :=
  lp (fun l : X ↦ SequenceSpace.WeightedLp p (fun k : X ↦ ν (k.1 - l.1))
    (fun k ↦ (Fact.out : ∀ x, 0 < ν x) (k.1 - l.1)) (H →L[ℂ] H)) ∞

section Baskakov

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Side-diagonal supremum extended norm `d_M(l) = ⨆ k : ℤ^d, ‖M_{k, k - l}‖`. -/
def baskakovDiagENorm (M : OpMatrix (Fin d → ℤ) H) (l : Fin d → ℤ) : ℝ≥0∞ :=
  ⨆ k : Fin d → ℤ, ENNReal.ofReal ‖M k (k - l)‖
/-- Definitional unfolding of `baskakovDiagENorm`. -/
theorem baskakovDiagENorm_def (M : OpMatrix (Fin d → ℤ) H) (l : Fin d → ℤ) :
    baskakovDiagENorm M l = ⨆ k : Fin d → ℤ, ENNReal.ofReal ‖M k (k - l)‖ := by
  rw [baskakovDiagENorm]
/-- Weighted Baskakov–Gohberg–Sjöstrand extended norm `∑' l : ℤ^d, d_M(l) * ν(l)`. -/
def baskakovENorm (ν : EuclideanSpace ℝ (Fin d) → ℝ) (M : OpMatrix (Fin d → ℤ) H) : ℝ≥0∞ :=
  ∑' l : Fin d → ℤ, baskakovDiagENorm M l * ENNReal.ofReal (ν (DiscreteConvolution.intVec l))
/-- Definitional unfolding of `baskakovENorm`. -/
theorem baskakovENorm_def (ν : EuclideanSpace ℝ (Fin d) → ℝ) (M : OpMatrix (Fin d → ℤ) H) :
    baskakovENorm ν M =
      ∑' l : Fin d → ℤ,
        baskakovDiagENorm M l * ENNReal.ofReal (ν (DiscreteConvolution.intVec l)) := by
  rw [baskakovENorm]
/-- Monotonicity of `baskakovDiagENorm` under entrywise norm domination. -/
theorem baskakovDiagENorm_mono {M N : OpMatrix (Fin d → ℤ) H} (hMN : ∀ k l, ‖M k l‖ ≤ ‖N k l‖)
    (l : Fin d → ℤ) : baskakovDiagENorm M l ≤ baskakovDiagENorm N l := by
  rw [baskakovDiagENorm_def, baskakovDiagENorm_def]
  exact iSup_mono fun k ↦ ENNReal.ofReal_le_ofReal (hMN k (k - l))
/-- Monotonicity of `baskakovENorm` under entrywise norm domination. -/
theorem baskakovENorm_mono (ν : EuclideanSpace ℝ (Fin d) → ℝ) {M N : OpMatrix (Fin d → ℤ) H}
    (hMN : ∀ k l, ‖M k l‖ ≤ ‖N k l‖) : baskakovENorm ν M ≤ baskakovENorm ν N := by
  rw [baskakovENorm_def, baskakovENorm_def]
  exact tsum_le_tsum fun l ↦
    mul_le_mul_left (baskakovDiagENorm_mono hMN l)
      (ENNReal.ofReal (ν (DiscreteConvolution.intVec l)))
/-- Single-entry weighted bound by `baskakovENorm`. -/
theorem ofReal_norm_mul_weight_le_baskakovENorm (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (M : OpMatrix (Fin d → ℤ) H) (k l : Fin d → ℤ) :
    ENNReal.ofReal ‖M k l‖ * ENNReal.ofReal (ν (DiscreteConvolution.intVec (k - l))) ≤
      baskakovENorm ν M := by
  rw [baskakovENorm_def]
  have h1 : ENNReal.ofReal ‖M k l‖ ≤ baskakovDiagENorm M (k - l) := by
    rw [baskakovDiagENorm_def]
    simpa only [sub_sub_cancel k l] using
      le_iSup (fun m : Fin d → ℤ ↦ ENNReal.ofReal ‖M m (m - (k - l))‖) k
  exact (mul_le_mul_left h1 _).trans
    (le_tsum (fun n : Fin d → ℤ ↦
      baskakovDiagENorm M n * ENNReal.ofReal (ν (DiscreteConvolution.intVec n))) (k - l))
/-- Subadditivity of `baskakovDiagENorm`. -/
theorem baskakovDiagENorm_add_le (M N : OpMatrix (Fin d → ℤ) H) (l : Fin d → ℤ) :
    baskakovDiagENorm (fun k m ↦ M k m + N k m) l ≤
      baskakovDiagENorm M l + baskakovDiagENorm N l := by
  rw [baskakovDiagENorm_def, baskakovDiagENorm_def, baskakovDiagENorm_def]
  refine iSup_le fun k ↦ ?_
  calc ENNReal.ofReal ‖M k (k - l) + N k (k - l)‖
      ≤ ENNReal.ofReal ‖M k (k - l)‖ + ENNReal.ofReal ‖N k (k - l)‖ :=
        (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans_eq
          (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _))
    _ ≤ (⨆ m, ENNReal.ofReal ‖M m (m - l)‖) + (⨆ m, ENNReal.ofReal ‖N m (m - l)‖) :=
        add_le_add (le_iSup (fun m ↦ ENNReal.ofReal ‖M m (m - l)‖) k)
          (le_iSup (fun m ↦ ENNReal.ofReal ‖N m (m - l)‖) k)
/-- Subadditivity of `baskakovENorm`. -/
theorem baskakovENorm_add_le (ν : EuclideanSpace ℝ (Fin d) → ℝ) (M N : OpMatrix (Fin d → ℤ) H) :
    baskakovENorm ν (fun k m ↦ M k m + N k m) ≤ baskakovENorm ν M + baskakovENorm ν N := by
  rw [baskakovENorm_def, baskakovENorm_def, baskakovENorm_def, ← tsum_add]
  refine tsum_le_tsum fun l ↦ ?_
  rw [← add_mul]; exact mul_le_mul_left (baskakovDiagENorm_add_le M N l) _

variable [CompleteSpace H]

/-- Side-diagonal behavior under `opMatrixStar`: `d_{M^*}(l) = d_M(-l)`. -/
@[simp, grind =] theorem baskakovDiagENorm_opMatrixStar (M : OpMatrix (Fin d → ℤ) H)
    (l : Fin d → ℤ) : baskakovDiagENorm (opMatrixStar M) l = baskakovDiagENorm M (-l) := by
  simp only [baskakovDiagENorm_def, norm_opMatrixStar_apply]
  refine (Equiv.subRight l).iSup_congr fun k ↦ ?_
  have hk : k - l - -l = k := by abel
  simp [hk]
/-- Symmetry of `baskakovENorm` under `opMatrixStar` for symmetric weights `ν`. -/
@[grind =] theorem baskakovENorm_opMatrixStar {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    (hν : WeightSpace.IsSymmWeight ν) (M : OpMatrix (Fin d → ℤ) H) :
    baskakovENorm ν (opMatrixStar M) = baskakovENorm ν M := by
  simp only [baskakovENorm_def, baskakovDiagENorm_opMatrixStar]
  refine (tsum_congr fun l ↦ ?_).trans ((Equiv.neg (Fin d → ℤ)).tsum_eq fun l ↦
    baskakovDiagENorm M l * ENNReal.ofReal (ν (DiscreteConvolution.intVec l)))
  rw [Equiv.neg_apply, DiscreteConvolution.intVec_neg, hν]

end Baskakov
end MatrixENorms

/-! ### Solid Unital Banach `⋆`-Algebras of Operator Matrices -/

section SolidMatrixAlgebraSection
universe u v w

/-- A **solid unital Banach `⋆`-algebra of `B(H)`-valued matrices** embedded in `B(ℓ²(ι; H))`:
if `A ∈ Alg` and `M : OpMatrix ι H` satisfies `‖M k l‖ ≤ ‖opMatrix (toOp A) k l‖` for all
`k, l : ι`, then `M` represents an element `B ∈ Alg` with `‖B‖ ≤ ‖A‖`. -/
structure SolidMatrixAlgebra (ι : Type u) (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : Type (max u v (w + 1)) where
  /-- Underlying carrier type of the Banach `⋆`-algebra. -/
  Carrier : Type w
  [instNormedRing : NormedRing Carrier]
  [instCompleteSpace : CompleteSpace Carrier]
  [instStarRing : StarRing Carrier]
  [instNormedAlgebra : NormedAlgebra ℂ Carrier]
  [instStarModule : StarModule ℂ Carrier]
  [instNormedStarGroup : NormedStarGroup Carrier]
  /-- Continuous injective unital `⋆`-algebra embedding into `B(ℓ²(ι; H))`. -/
  toOp : Carrier →⋆ₐ[ℂ] BoundedHilbertSeqOp ι H
  toOp_injective : Function.Injective toOp
  toOp_continuous : Continuous toOp
  /-- Full matrix solidity: any matrix entrywise norm-dominated by `a ∈ Carrier` belongs to
  `Carrier` with norm at most `‖a‖`. -/
  solid : ∀ (a : Carrier) (M : OpMatrix ι H),
    (∀ k l, ‖M k l‖ ≤ ‖InnerProductSpace.opMatrix (toOp a) k l‖) →
    ∃ b : Carrier, InnerProductSpace.opMatrix (toOp b) = M ∧ ‖b‖ ≤ ‖a‖

namespace SolidMatrixAlgebra

variable {ι : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (𝒜 : SolidMatrixAlgebra.{u, v, w} ι H)

attribute [instance] instNormedRing instCompleteSpace instStarRing instNormedAlgebra
  instStarModule instNormedStarGroup

/-- Canonical operator-matrix entry map of an element of a `SolidMatrixAlgebra`. -/
def mat (a : 𝒜.Carrier) : OpMatrix ι H := InnerProductSpace.opMatrix (𝒜.toOp a)
/-- Definitional unfolding of `SolidMatrixAlgebra.mat`. -/
theorem mat_def (a : 𝒜.Carrier) : 𝒜.mat a = InnerProductSpace.opMatrix (𝒜.toOp a) := by rw [mat]
/-- Entrywise evaluation of `SolidMatrixAlgebra.mat`. -/
@[simp, grind =] theorem mat_apply (a : 𝒜.Carrier) (k l : ι) :
    𝒜.mat a k l = InnerProductSpace.opMatrix (𝒜.toOp a) k l := by rw [mat_def]
/-- Extensionality of elements in `𝒜.Carrier` via their operator matrix entries. -/
theorem ext {a b : 𝒜.Carrier} (h : ∀ k l, 𝒜.mat a k l = 𝒜.mat b k l) : a = b :=
  𝒜.toOp_injective (InnerProductSpace.eq_of_opMatrix_eq (funext₂ h))
/-- Matrix entries of `0 : 𝒜.Carrier` vanish. -/
@[grind =] theorem mat_zero (k l : ι) : 𝒜.mat 0 k l = 0 := by
  rw [mat_apply, map_zero, InnerProductSpace.opMatrix_zero]
/-- Diagonal matrix entries of `1 : 𝒜.Carrier` are the identity operator. -/
@[grind =] theorem mat_one_self (k : ι) : 𝒜.mat 1 k k = 1 := by
  rw [mat_apply, map_one, InnerProductSpace.opMatrix_one_self]
/-- Off-diagonal matrix entries of `1 : 𝒜.Carrier` vanish. -/
theorem mat_one_ne {k l : ι} (hkl : k ≠ l) : 𝒜.mat 1 k l = 0 := by
  rw [mat_apply, map_one, InnerProductSpace.opMatrix_one_ne hkl]
/-- Additivity of `SolidMatrixAlgebra.mat`. -/
@[grind =] theorem mat_add (a b : 𝒜.Carrier) (k l : ι) :
    𝒜.mat (a + b) k l = 𝒜.mat a k l + 𝒜.mat b k l := by
  rw [mat_apply, map_add, InnerProductSpace.opMatrix_add, mat_apply, mat_apply]
/-- Subtractivity of `SolidMatrixAlgebra.mat`. -/
@[grind =] theorem mat_sub (a b : 𝒜.Carrier) (k l : ι) :
    𝒜.mat (a - b) k l = 𝒜.mat a k l - 𝒜.mat b k l := by
  rw [mat_apply, map_sub, InnerProductSpace.opMatrix_sub, mat_apply, mat_apply]
/-- Negation compatibility of `SolidMatrixAlgebra.mat`. -/
@[grind =] theorem mat_neg (a : 𝒜.Carrier) (k l : ι) : 𝒜.mat (-a) k l = -𝒜.mat a k l := by
  rw [mat_apply, map_neg, InnerProductSpace.opMatrix_neg, mat_apply]
/-- Scalar multiplication compatibility of `SolidMatrixAlgebra.mat`. -/
@[grind =] theorem mat_smul (c : ℂ) (a : 𝒜.Carrier) (k l : ι) :
    𝒜.mat (c • a) k l = c • 𝒜.mat a k l := by
  rw [mat_apply, map_smul, InnerProductSpace.opMatrix_smul, mat_apply]
/-- Involution compatibility of `SolidMatrixAlgebra.mat`. -/
@[grind =] theorem mat_star (a : 𝒜.Carrier) (k l : ι) :
    𝒜.mat (star a) k l = (𝒜.mat a l k).adjoint := by
  rw [mat_apply, map_star, InnerProductSpace.opMatrix_star, mat_apply]; rfl
/-- Uniqueness-strengthened solidity. -/
theorem solid_unique (a : 𝒜.Carrier) (M : OpMatrix ι H)
    (hM : ∀ k l, ‖M k l‖ ≤ ‖𝒜.mat a k l‖) :
    ∃! b : 𝒜.Carrier, 𝒜.mat b = M ∧ ‖b‖ ≤ ‖a‖ := by
  obtain ⟨b, hbM, hbnorm⟩ := 𝒜.solid a M hM
  have hbM' : 𝒜.mat b = M := by rw [mat_def, hbM]
  exact ⟨b, ⟨hbM', hbnorm⟩, fun c ⟨hcM, _⟩ ↦ 𝒜.ext fun k l ↦ by rw [hcM, hbM']⟩
/-- Entrywise norm domination implies algebra norm domination. -/
theorem norm_le_of_mat_norm_le {a b : 𝒜.Carrier}
    (h : ∀ k l, ‖𝒜.mat b k l‖ ≤ ‖𝒜.mat a k l‖) : ‖b‖ ≤ ‖a‖ := by
  obtain ⟨c, hcM, hcnorm⟩ := 𝒜.solid a (𝒜.mat b) h
  have hcb : c = b := 𝒜.ext fun k l ↦ by rw [mat_apply, hcM]
  exact hcb ▸ hcnorm
/-- Equal entrywise operator norms imply equal algebra norms. -/
theorem norm_eq_of_mat_norm_eq {a b : 𝒜.Carrier}
    (h : ∀ k l, ‖𝒜.mat a k l‖ = ‖𝒜.mat b k l‖) : ‖a‖ = ‖b‖ :=
  le_antisymm (𝒜.norm_le_of_mat_norm_le fun k l ↦ (h k l).le)
    (𝒜.norm_le_of_mat_norm_le fun k l ↦ (h k l).symm.le)
/-- Boundedness of the embedding `toOp` as a continuous linear map. -/
theorem exists_opNorm_le : ∃ C > 0, ∀ a : 𝒜.Carrier, ‖𝒜.toOp a‖ ≤ C * ‖a‖ := by
  let L : 𝒜.Carrier →L[ℂ] BoundedHilbertSeqOp ι H :=
    { toLinearMap := 𝒜.toOp.toAlgHom.toLinearMap, cont := 𝒜.toOp_continuous }
  exact ⟨‖L‖ + 1, by positivity, fun a ↦
    (L.le_opNorm a).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg a))⟩
/-- Uniform entrywise norm domination `‖𝒜.mat a k l‖ ≤ C * ‖a‖`. -/
theorem exists_mat_norm_le : ∃ C > 0, ∀ (a : 𝒜.Carrier) (k l : ι), ‖𝒜.mat a k l‖ ≤ C * ‖a‖ := by
  obtain ⟨C, hC, hbd⟩ := 𝒜.exists_opNorm_le
  exact ⟨C, hC, fun a k l ↦ (InnerProductSpace.norm_opMatrix_le (𝒜.toOp a) k l).trans (hbd a)⟩
/-- Continuity of each matrix entry coordinate map `a ↦ 𝒜.mat a k l`. -/
theorem continuous_mat_entry (k l : ι) : Continuous (fun a : 𝒜.Carrier ↦ 𝒜.mat a k l) := by
  obtain ⟨C, _, hbd⟩ := 𝒜.exists_mat_norm_le
  let E : 𝒜.Carrier →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun a := 𝒜.mat a k l
      map_add' a b := 𝒜.mat_add a b k l
      map_smul' c a := 𝒜.mat_smul c a k l }
  exact (E.mkContinuous C fun a ↦ hbd a k l).continuous
/-- Convergence in `𝒜.Carrier` implies convergence of every matrix entry in `B(H)`. -/
theorem tendsto_mat_entry {α : Type*} {F : Filter α} {f : α → 𝒜.Carrier} {a : 𝒜.Carrier}
    (hf : Tendsto f F (𝓝 a)) (k l : ι) :
    Tendsto (fun n ↦ 𝒜.mat (f n) k l) F (𝓝 (𝒜.mat a k l)) :=
  (𝒜.continuous_mat_entry k l).continuousAt.tendsto.comp hf
/-- Any Wiener-pair `SolidMatrixAlgebra` in `B(ℓ²(ι; H))` is symmetric. -/
theorem isSymmetricStarAlgebra_of_isWienerPair (hW : IsWienerPair 𝒜.toOp.toAlgHom) :
    StarAlgebra.IsSymmetricStarAlgebra 𝒜.Carrier := by
  have : StarAlgebra.IsSymmetricStarAlgebra (BoundedHilbertSeqOp ι H) :=
    isSymmetricStarAlgebra_boundedOp ι H
  exact Papers.arxiv_2407_16416.isSymmetricStarAlgebra_of_isWienerPair 𝒜.toOp hW
/-- Image of `𝒜` inside `B(ℓ²(ι; H))` as a `StarSubalgebra ℂ (BoundedHilbertSeqOp ι H)`. -/
def toStarSubalgebra : StarSubalgebra ℂ (BoundedHilbertSeqOp ι H) := 𝒜.toOp.range
/-- Definitional unfolding of `SolidMatrixAlgebra.toStarSubalgebra`. -/
theorem toStarSubalgebra_def : 𝒜.toStarSubalgebra = 𝒜.toOp.range := by rw [toStarSubalgebra]
/-- Membership in `𝒜.toStarSubalgebra` characterized by the embedding `𝒜.toOp`. -/
@[simp, grind =] theorem mem_toStarSubalgebra_iff (T : BoundedHilbertSeqOp ι H) :
    T ∈ 𝒜.toStarSubalgebra ↔ ∃ a : 𝒜.Carrier, 𝒜.toOp a = T := by
  rw [toStarSubalgebra_def]; rfl
/-- Transfer of the Wiener-pair property from `𝒜.toOp` to `𝒜.toStarSubalgebra`. -/
theorem starSubalgebraIsWienerPair_of_isWienerPair (hW : IsWienerPair 𝒜.toOp.toAlgHom) :
    StarSubalgebraIsWienerPair 𝒜.toStarSubalgebra := by
  rw [starSubalgebraIsWienerPair_iff]; rw [isWienerPair_iff] at hW
  rintro ⟨T, hTmem⟩ hT
  obtain ⟨a, ha⟩ := (𝒜.mem_toStarSubalgebra_iff T).mp hTmem
  have ha' : IsUnit (𝒜.toOp.toAlgHom a) := by change IsUnit (𝒜.toOp a); rwa [ha]
  obtain ⟨u, hu⟩ := hW.2 a ha'
  have hinv_mem : 𝒜.toOp (↑u⁻¹ : 𝒜.Carrier) ∈ 𝒜.toStarSubalgebra :=
    (𝒜.mem_toStarSubalgebra_iff _).mpr ⟨↑u⁻¹, rfl⟩
  refine isUnit_iff_exists_and_exists.mpr
    ⟨⟨⟨𝒜.toOp (↑u⁻¹ : 𝒜.Carrier), hinv_mem⟩, ?_⟩,
     ⟨⟨𝒜.toOp (↑u⁻¹ : 𝒜.Carrier), hinv_mem⟩, ?_⟩⟩
  · apply Subtype.ext; change T * 𝒜.toOp (↑u⁻¹ : 𝒜.Carrier) = 1
    rw [← ha, ← map_mul, ← hu, Units.mul_inv, map_one]
  · apply Subtype.ext; change 𝒜.toOp (↑u⁻¹ : 𝒜.Carrier) * T = 1
    rw [← ha, ← map_mul, ← hu, Units.inv_mul, map_one]
/-- An element of `𝒜.Carrier` whose matrix entries all vanish is zero. -/
theorem eq_zero_of_mat_eq_zero {a : 𝒜.Carrier} (h0 : ∀ k l, 𝒜.mat a k l = 0) : a = 0 :=
  𝒜.ext fun k l ↦ by rw [h0 k l, 𝒜.mat_zero]

end SolidMatrixAlgebra
end SolidMatrixAlgebraSection
end Papers.arxiv_2407_16416
