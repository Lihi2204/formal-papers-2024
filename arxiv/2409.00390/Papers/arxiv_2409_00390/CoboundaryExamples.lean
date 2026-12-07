module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabete Barreiro, Saïd Benayadi, Carla
   Rizzo, "Bialgebra theory for nearly associative algebras and LR-algebras: Equivalence,
   characterization, and LR-Yang-Baxter equation", arXiv:2409.00390v2,
   https://arxiv.org/abs/2409.00390v2, DOI: https://doi.org/10.1016/j.laa.2025.02.017. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00390.OperatorForm
public import Papers.arxiv_2409_00390.NALAlgebras

/-!
# Coboundary Examples and Counterexamples on `NonAssocNAL` (Section 7)

Formalization of Examples 7.2, 7.4, 7.9, 7.11, and 7.15 on `NonAssocNAL` (`r₂₆` and `r₁₅`) from
Section 7 of E. Barreiro, S. Benayadi, and C. Rizzo (`arXiv:2409.00390v2`,
`main.tex` lines `1685–2014`) under standard Lean axioms. For
Examples 7.6, 7.7, 7.13, 7.14, and the joint non-vacuity witness, see
`Papers/arxiv_2409_00390/YangBaxterExamples.lean`.

## Main declarations

- **Examples 7.2, 7.4, 7.11, and 7.15 (`NonAssocNAL`, `r₂₆ = e₁ ⊗ₜ e₅ - e₅ ⊗ₜ e₁`)**:
  `nonAssocNAL_r26`, `nonAssocNAL_r26_def`, `nonAssocNAL_r26_skew`,
  `coboundaryComul_nonAssocNAL_r26`, `lrYBETensor_nonAssocNAL_r26`,
  `not_isLRYBESolution_nonAssocNAL_r26`, `isNALCoalgebra_coboundaryComul_r26`,
  `nonAssocNAL_r26_cond3_cond5`, `nonAssocNAL_r26_cond4_failure`,
  `not_isNearlyAssociativeBialgebra_coboundaryComul_r26`.
- **Example 7.9 (`NonAssocNAL`, `r₁₅ = e₀ ⊗ₜ e₄ - e₄ ⊗ₜ e₀`)**:
  `nonAssocNAL_r15`, `nonAssocNAL_r15_def`, `nonAssocNAL_r15_skew`, `coboundaryComul_r15_iter_e2`,
  `not_isCoalgebra_coboundaryComul_r15`.
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open scoped NearlyAssociative TensorProduct

/-! ### 1. Shared tensor pairing helpers for coordinate computations -/

section Helpers

private lemma tmul_sub_skew {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] (a b : A) :
    (a ⊗ₜ[R] b - b ⊗ₜ[R] a) + TensorProduct.comm R A A (a ⊗ₜ[R] b - b ⊗ₜ[R] a) = 0 := by
  simp only [map_sub, TensorProduct.comm_tmul]; abel

private def tripleDual {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (f g h : Module.Dual R A) : A ⊗[R] (A ⊗[R] A) →ₗ[R] R :=
  TensorProduct.dualDistrib R A (A ⊗[R] A) (f ⊗ₜ[R] TensorProduct.dualDistrib R A A (g ⊗ₜ[R] h))

@[simp] private lemma tripleDual_tmul {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (f g h : Module.Dual R A) (x y z : A) :
    tripleDual f g h (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = f x * (g y * h z) := rfl

end Helpers

/-! ### 2. Examples 7.2, 7.4, 7.11, and 7.15: `r₂₆` on `NonAssocNAL` -/

section NonAssocR26

/-- Skew-symmetric tensor `r₂₆ = e₁ ⊗ₜ e₅ - e₅ ⊗ₜ e₁` on `NonAssocNAL` (indexing `eᵢ ↦ basis (i-1)`
from `main.tex:1686`). -/
def nonAssocNAL_r26 : NonAssocNAL ⊗[ℚ] NonAssocNAL :=
  NonAssocNAL.basis 1 ⊗ₜ[ℚ] NonAssocNAL.basis 5 - NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 1

theorem nonAssocNAL_r26_def :
    nonAssocNAL_r26 =
      NonAssocNAL.basis 1 ⊗ₜ[ℚ] NonAssocNAL.basis 5 -
        NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 1 := by rfl

theorem nonAssocNAL_r26_skew :
    nonAssocNAL_r26 + TensorProduct.comm ℚ NonAssocNAL NonAssocNAL nonAssocNAL_r26 = 0 :=
  tmul_sub_skew _ _

private lemma nonAssocNAL_mul_basis1 (x : NonAssocNAL) :
    x * NonAssocNAL.basis 1 =
      x 0 • NonAssocNAL.basis 2 + x 1 • NonAssocNAL.basis 4 +
        (x 3 + (2 : ℚ) * x 2) • NonAssocNAL.basis 5 ∧
    NonAssocNAL.basis 1 * x =
      x 0 • NonAssocNAL.basis 3 + x 1 • NonAssocNAL.basis 4 +
        (x 2 + (2 : ℚ) * x 3) • NonAssocNAL.basis 5 := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply]

private lemma nonAssocNAL_mul_basis5 (x : NonAssocNAL) :
    x * NonAssocNAL.basis 5 = 0 ∧ NonAssocNAL.basis 5 * x = 0 := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply]

private lemma nonAssocNAL_mul_basis4 (x : NonAssocNAL) :
    x * NonAssocNAL.basis 4 = x 0 • NonAssocNAL.basis 5 ∧
    NonAssocNAL.basis 4 * x = x 0 • NonAssocNAL.basis 5 := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply]

private lemma nonAssocNAL_mul_basis0 (x : NonAssocNAL) :
    x * NonAssocNAL.basis 0 = x 1 • NonAssocNAL.basis 3 + x 4 • NonAssocNAL.basis 5 ∧
    NonAssocNAL.basis 0 * x = x 1 • NonAssocNAL.basis 2 + x 4 • NonAssocNAL.basis 5 := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply]

private lemma nonAssocNAL_basis_prod_11 :
    NonAssocNAL.basis 1 * NonAssocNAL.basis 1 = NonAssocNAL.basis 4 := by
  funext i; fin_cases i <;>
    simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply]

theorem coboundaryComul_nonAssocNAL_r26 (x : NonAssocNAL) :
    coboundaryComul nonAssocNAL_r26 x =
      (x * NonAssocNAL.basis 1) ⊗ₜ[ℚ] NonAssocNAL.basis 5 +
        NonAssocNAL.basis 5 ⊗ₜ[ℚ] (NonAssocNAL.basis 1 * x) := by
  rw [nonAssocNAL_r26_def, coboundaryComul_sub, LinearMap.sub_apply,
    coboundaryComul_tmul, coboundaryComul_tmul,
    (nonAssocNAL_mul_basis5 x).1, (nonAssocNAL_mul_basis5 x).2,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero, zero_sub, sub_neg_eq_add]

/-- Explicit `LRYBE` tensor `lrYBETensor ℚ NonAssocNAL nonAssocNAL_r26` (`main.tex:2011`). -/
theorem lrYBETensor_nonAssocNAL_r26 :
    lrYBETensor ℚ NonAssocNAL nonAssocNAL_r26 =
      -(NonAssocNAL.basis 5 ⊗ₜ[ℚ] (NonAssocNAL.basis 4 ⊗ₜ[ℚ] NonAssocNAL.basis 5)) -
        NonAssocNAL.basis 4 ⊗ₜ[ℚ] (NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 5) -
        NonAssocNAL.basis 5 ⊗ₜ[ℚ] (NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 4) := by
  have h15 := (nonAssocNAL_mul_basis5 (NonAssocNAL.basis 1)).1
  have h51 := (nonAssocNAL_mul_basis5 (NonAssocNAL.basis 1)).2
  have h55 := (nonAssocNAL_mul_basis5 (NonAssocNAL.basis 5)).1
  have h11 := nonAssocNAL_basis_prod_11
  rw [lrYBETensor_def, nonAssocNAL_r26_def]
  simp only [map_sub, LinearMap.sub_apply, leg12Mul23_tmul, leg13Mul12_tmul, leg23Mul13_tmul,
    h15, h51, h55, h11, TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero, zero_sub]
  abel

/-- **Example 7.15** (`main.tex:2008`): `nonAssocNAL_r26` does not solve the `LRYBE`. -/
theorem not_isLRYBESolution_nonAssocNAL_r26 :
    ¬ IsLRYBESolution ℚ NonAssocNAL nonAssocNAL_r26 := by
  rw [isLRYBESolution_iff, lrYBETensor_nonAssocNAL_r26]
  intro h0
  have hv := congrArg (tripleDual (NonAssocNAL.coord 4) (NonAssocNAL.coord 5) (NonAssocNAL.coord 5))
    h0
  simp only [map_sub, map_neg, map_zero, tripleDual_tmul, NonAssocNAL.coord_apply,
    NonAssocNAL.basis_apply] at hv
  norm_num at hv

/-- **Examples 7.2 & 7.4** (`ex: Nearly coalgebra r_2,6`, `ex: L-coalgebra r_2,6`,
`main.tex:1685, 1794`): `(NonAssocNAL, coboundaryComul nonAssocNAL_r26)` is a nearly coassociative,
`L`-, `R`-, and `NAL`-coalgebra, verifying the explicit operator identity of Example 7.4
(`main.tex:1797`). -/
theorem isNALCoalgebra_coboundaryComul_r26 :
    IsNearlyCoassociative (coboundaryComul nonAssocNAL_r26) ∧
      IsLCoalgebra (coboundaryComul nonAssocNAL_r26) ∧
      IsRCoalgebra (coboundaryComul nonAssocNAL_r26) ∧
      IsNALCoalgebra (coboundaryComul nonAssocNAL_r26) ∧
      (∀ x : NonAssocNAL,
        ((LinearMap.mulLeft ℚ x).rTensor (NonAssocNAL ⊗[ℚ] NonAssocNAL) -
          (TensorProduct.leftComm ℚ NonAssocNAL NonAssocNAL NonAssocNAL).toLinearMap ∘ₗ
            (LinearMap.mulLeft ℚ x).rTensor (NonAssocNAL ⊗[ℚ] NonAssocNAL))
          (lrYBETensor ℚ NonAssocNAL nonAssocNAL_r26) =
        -(x * NonAssocNAL.basis 4) ⊗ₜ[ℚ] (NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 5) +
          NonAssocNAL.basis 5 ⊗ₜ[ℚ] ((x * NonAssocNAL.basis 4) ⊗ₜ[ℚ] NonAssocNAL.basis 5)) := by
  have h5_zero : coboundaryComul nonAssocNAL_r26 (NonAssocNAL.basis 5) = 0 := by
    rw [coboundaryComul_nonAssocNAL_r26, (nonAssocNAL_mul_basis5 _).1,
      (nonAssocNAL_mul_basis5 _).2, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  have h4_zero : coboundaryComul nonAssocNAL_r26 (NonAssocNAL.basis 4) = 0 := by
    rw [coboundaryComul_nonAssocNAL_r26, (nonAssocNAL_mul_basis4 _).1,
      (nonAssocNAL_mul_basis4 _).2]
    simp
  have h2_val : coboundaryComul nonAssocNAL_r26 (NonAssocNAL.basis 2) =
      (3 : ℚ) • (NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 5) := by
    rw [coboundaryComul_nonAssocNAL_r26, (nonAssocNAL_mul_basis1 _).1,
      (nonAssocNAL_mul_basis1 _).2]
    have h20 : (NonAssocNAL.basis 2) 0 = 0 := by simp
    have h21 : (NonAssocNAL.basis 2) 1 = 0 := by simp
    have h22 : (NonAssocNAL.basis 2) 2 = 1 := by simp
    have h23 : (NonAssocNAL.basis 2) 3 = 0 := by simp
    simp only [h20, h21, h22, h23, zero_smul, zero_add, add_zero, mul_one, mul_zero,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    module
  have h3_val : coboundaryComul nonAssocNAL_r26 (NonAssocNAL.basis 3) =
      (3 : ℚ) • (NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 5) := by
    rw [coboundaryComul_nonAssocNAL_r26, (nonAssocNAL_mul_basis1 _).1,
      (nonAssocNAL_mul_basis1 _).2]
    have h30 : (NonAssocNAL.basis 3) 0 = 0 := by simp
    have h31 : (NonAssocNAL.basis 3) 1 = 0 := by simp
    have h32 : (NonAssocNAL.basis 3) 2 = 0 := by simp
    have h33 : (NonAssocNAL.basis 3) 3 = 1 := by simp
    simp only [h30, h31, h32, h33, zero_smul, zero_add, add_zero, mul_one, mul_zero,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    module
  have hiter_r : ∀ x : NonAssocNAL,
      (TensorProduct.assoc ℚ NonAssocNAL NonAssocNAL NonAssocNAL)
        ((coboundaryComul nonAssocNAL_r26).rTensor NonAssocNAL
          (coboundaryComul nonAssocNAL_r26 x)) =
      ((3 : ℚ) * x 0) •
        (NonAssocNAL.basis 5 ⊗ₜ[ℚ] (NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 5)) := by
    intro x
    rw [coboundaryComul_nonAssocNAL_r26, (nonAssocNAL_mul_basis1 x).1,
      (nonAssocNAL_mul_basis1 x).2]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, map_add, map_smul, LinearMap.rTensor_tmul, h2_val, h4_zero,
      h5_zero, TensorProduct.zero_tmul, TensorProduct.assoc_tmul, smul_zero, add_zero, smul_smul,
      mul_comm (x 0) 3]
  have hiter_l : ∀ x : NonAssocNAL,
      (coboundaryComul nonAssocNAL_r26).lTensor NonAssocNAL
        (coboundaryComul nonAssocNAL_r26 x) =
      ((3 : ℚ) * x 0) •
        (NonAssocNAL.basis 5 ⊗ₜ[ℚ] (NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 5)) := by
    intro x
    rw [coboundaryComul_nonAssocNAL_r26, (nonAssocNAL_mul_basis1 x).1,
      (nonAssocNAL_mul_basis1 x).2]
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add, map_smul,
      LinearMap.lTensor_tmul, h3_val, h4_zero, h5_zero, TensorProduct.tmul_zero,
      smul_zero, add_zero, zero_add, smul_smul, mul_comm (x 0) 3]
  have hex74 : ∀ x : NonAssocNAL,
      ((LinearMap.mulLeft ℚ x).rTensor (NonAssocNAL ⊗[ℚ] NonAssocNAL) -
        (TensorProduct.leftComm ℚ NonAssocNAL NonAssocNAL NonAssocNAL).toLinearMap ∘ₗ
          (LinearMap.mulLeft ℚ x).rTensor (NonAssocNAL ⊗[ℚ] NonAssocNAL))
        (lrYBETensor ℚ NonAssocNAL nonAssocNAL_r26) =
      -(x * NonAssocNAL.basis 4) ⊗ₜ[ℚ] (NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 5) +
        NonAssocNAL.basis 5 ⊗ₜ[ℚ] ((x * NonAssocNAL.basis 4) ⊗ₜ[ℚ] NonAssocNAL.basis 5) := by
    intro x
    rw [lrYBETensor_nonAssocNAL_r26]
    have h5x := (nonAssocNAL_mul_basis5 x).1
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      map_sub, map_neg, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, h5x,
      TensorProduct.zero_tmul, TensorProduct.leftComm_tmul, zero_sub]
    abel
  have hna : IsNearlyCoassociative (coboundaryComul nonAssocNAL_r26) := by
    rw [isNearlyCoassociative_iff]; ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hiter_r x, hiter_l x, map_smul,
      TensorProduct.cyclicPermRight_tmul]
  have hL : IsLCoalgebra (coboundaryComul nonAssocNAL_r26) := by
    rw [isLCoalgebra_coboundaryComul_iff nonAssocNAL_r26_skew]
    intro x; rw [hex74 x]
    simp only [(nonAssocNAL_mul_basis4 x).1, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    module
  have hR : IsRCoalgebra (coboundaryComul nonAssocNAL_r26) :=
    hna.isLCoalgebra_iff_isRCoalgebra.mp hL
  exact ⟨hna, hL, hR, (isNALCoalgebra_iff _).mpr ⟨hna, hL⟩, hex74⟩

/-- **Example 7.11** (`ex: NA-bialgebra dim 6 2,6`, `main.tex:1972`): Conditions `(3)` and `(5)`
of Theorem 7.10 hold for `nonAssocNAL_r26` because `NonAssocNAL.basis 5` annihilates `NonAssocNAL`
on both sides. -/
theorem nonAssocNAL_r26_cond3_cond5 :
    (∀ x y : NonAssocNAL,
      (TensorProduct.map (LinearMap.mulLeft ℚ x) (LinearMap.mulRight ℚ y) -
        TensorProduct.map (LinearMap.mulRight ℚ x) (LinearMap.mulLeft ℚ y))
        nonAssocNAL_r26 = 0) ∧
    (∀ x y : NonAssocNAL,
      (TensorProduct.map (LinearMap.mulLeft ℚ y) (LinearMap.mulLeft ℚ x) -
        TensorProduct.map (LinearMap.mulRight ℚ y) (LinearMap.mulRight ℚ x))
        nonAssocNAL_r26 = 0) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
  · rw [nonAssocNAL_r26_def, LinearMap.sub_apply, map_sub, map_sub,
      TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, TensorProduct.map_tmul]
    simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      (nonAssocNAL_mul_basis5 x).1, (nonAssocNAL_mul_basis5 x).2,
      (nonAssocNAL_mul_basis5 y).1, (nonAssocNAL_mul_basis5 y).2,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_self]

/-- **Example 7.11** (`ex: NA-bialgebra dim 6 2,6`, `main.tex:1971–1988`): `nonAssocNAL_r26`
satisfies Conditions `(1)`, `(2)`, `(3)`, `(5)` of Theorem 7.10, yet Condition `(4)` fails
at `x = e₀`, `y = e₁`, yielding `e₅ ⊗ₜ e₅ ≠ 0`. -/
theorem nonAssocNAL_r26_cond4_failure :
    ((adLinear ℚ (NonAssocNAL.basis 1) ∘ₗ LinearMap.mulRight ℚ (NonAssocNAL.basis 0)).rTensor
        NonAssocNAL -
      (LinearMap.mulRight ℚ (NonAssocNAL.basis 0) ∘ₗ adLinear ℚ (NonAssocNAL.basis 1)).lTensor
        NonAssocNAL) nonAssocNAL_r26 =
      NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 5 ∧
    ((adLinear ℚ (NonAssocNAL.basis 1) ∘ₗ LinearMap.mulRight ℚ (NonAssocNAL.basis 0)).rTensor
        NonAssocNAL -
      (LinearMap.mulRight ℚ (NonAssocNAL.basis 0) ∘ₗ adLinear ℚ (NonAssocNAL.basis 1)).lTensor
        NonAssocNAL) nonAssocNAL_r26 ≠ 0 := by
  have h10 : NonAssocNAL.basis 1 * NonAssocNAL.basis 0 = NonAssocNAL.basis 3 := by
    funext i; fin_cases i <;>
      simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply]
  have h13 : NonAssocNAL.basis 1 * NonAssocNAL.basis 3 = (2 : ℚ) • NonAssocNAL.basis 5 := by
    funext i; fin_cases i <;>
      simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply]
  have h31 : NonAssocNAL.basis 3 * NonAssocNAL.basis 1 = NonAssocNAL.basis 5 := by
    funext i; fin_cases i <;>
      simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply]
  have h50 : NonAssocNAL.basis 5 * NonAssocNAL.basis 0 = 0 := (nonAssocNAL_mul_basis5 _).2
  have h15 : NonAssocNAL.basis 1 * NonAssocNAL.basis 5 = 0 := (nonAssocNAL_mul_basis5 _).1
  have h51 : NonAssocNAL.basis 5 * NonAssocNAL.basis 1 = 0 := (nonAssocNAL_mul_basis5 _).2
  have heq :
      ((adLinear ℚ (NonAssocNAL.basis 1) ∘ₗ LinearMap.mulRight ℚ (NonAssocNAL.basis 0)).rTensor
          NonAssocNAL -
        (LinearMap.mulRight ℚ (NonAssocNAL.basis 0) ∘ₗ adLinear ℚ (NonAssocNAL.basis 1)).lTensor
          NonAssocNAL) nonAssocNAL_r26 =
      NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 5 := by
    rw [nonAssocNAL_r26_def, LinearMap.sub_apply, map_sub, map_sub,
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul]
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, adLinear_apply,
      h10, h13, h31, h50, h15, h51, sub_zero, zero_mul, mul_zero, sub_self,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.sub_tmul,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    module
  refine ⟨heq, fun h0 ↦ ?_⟩
  rw [heq] at h0
  have hv := congrArg (TensorProduct.dualDistrib ℚ NonAssocNAL NonAssocNAL
    (NonAssocNAL.coord 5 ⊗ₜ[ℚ] NonAssocNAL.coord 5)) h0
  simp at hv

/-- **Example 7.11** (`main.tex:1987`): `(NonAssocNAL, *, coboundaryComul nonAssocNAL_r26)` is not
a nearly associative bialgebra. -/
theorem not_isNearlyAssociativeBialgebra_coboundaryComul_r26 :
    ¬ IsNearlyAssociativeBialgebra (coboundaryComul nonAssocNAL_r26) := by
  intro hb
  have h4 := ((isNearlyAssociativeBialgebra_coboundaryComul_iff_nearlyCoassoc
    nonAssocNAL_r26_skew).mp hb).2.2.2.1 (NonAssocNAL.basis 0) (NonAssocNAL.basis 1)
  exact nonAssocNAL_r26_cond4_failure.2 h4

end NonAssocR26

/-! ### 3. Example 7.9: `r₁₅` on `NonAssocNAL` -/

section NonAssocR15

/-- Skew-symmetric tensor `r₁₅ = e₀ ⊗ₜ e₄ - e₄ ⊗ₜ e₀` on `NonAssocNAL` (`main.tex:1826`). -/
def nonAssocNAL_r15 : NonAssocNAL ⊗[ℚ] NonAssocNAL :=
  NonAssocNAL.basis 0 ⊗ₜ[ℚ] NonAssocNAL.basis 4 - NonAssocNAL.basis 4 ⊗ₜ[ℚ] NonAssocNAL.basis 0

theorem nonAssocNAL_r15_def :
    nonAssocNAL_r15 =
      NonAssocNAL.basis 0 ⊗ₜ[ℚ] NonAssocNAL.basis 4 -
        NonAssocNAL.basis 4 ⊗ₜ[ℚ] NonAssocNAL.basis 0 := by rfl

theorem nonAssocNAL_r15_skew :
    nonAssocNAL_r15 + TensorProduct.comm ℚ NonAssocNAL NonAssocNAL nonAssocNAL_r15 = 0 :=
  tmul_sub_skew _ _

private lemma coboundaryComul_r15_basis :
    coboundaryComul nonAssocNAL_r15 (NonAssocNAL.basis 1) =
      NonAssocNAL.basis 3 ⊗ₜ[ℚ] NonAssocNAL.basis 4 +
        NonAssocNAL.basis 4 ⊗ₜ[ℚ] NonAssocNAL.basis 2 ∧
    coboundaryComul nonAssocNAL_r15 (NonAssocNAL.basis 2) = 0 ∧
    coboundaryComul nonAssocNAL_r15 (NonAssocNAL.basis 3) = 0 ∧
    coboundaryComul nonAssocNAL_r15 (NonAssocNAL.basis 4) =
      NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 4 +
        NonAssocNAL.basis 4 ⊗ₜ[ℚ] NonAssocNAL.basis 5 := by
  have hr15 : ∀ x : NonAssocNAL, coboundaryComul nonAssocNAL_r15 x =
      (x * NonAssocNAL.basis 0) ⊗ₜ[ℚ] NonAssocNAL.basis 4 -
        NonAssocNAL.basis 0 ⊗ₜ[ℚ] (NonAssocNAL.basis 4 * x) -
        (x * NonAssocNAL.basis 4) ⊗ₜ[ℚ] NonAssocNAL.basis 0 +
        NonAssocNAL.basis 4 ⊗ₜ[ℚ] (NonAssocNAL.basis 0 * x) := fun x ↦ by
    rw [nonAssocNAL_r15_def, coboundaryComul_sub, LinearMap.sub_apply, coboundaryComul_tmul,
      coboundaryComul_tmul]; abel
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [hr15]; simp only [(nonAssocNAL_mul_basis0 _).1, (nonAssocNAL_mul_basis0 _).2,
      (nonAssocNAL_mul_basis4 _).1, (nonAssocNAL_mul_basis4 _).2, NonAssocNAL.basis_apply];
      simp)

/-- **Example 7.9** (`main.tex:1831–1834`): explicit iterated coboundary evaluations at `e₁`
(paper's `e₂`):
`(assoc ∘ (Δ ⊗ id) ∘ Δ)(e₁) = e₅ ⊗ₜ e₄ ⊗ₜ e₂ + e₄ ⊗ₜ e₅ ⊗ₜ e₂` and
`((id ⊗ Δ) ∘ Δ)(e₁) = e₃ ⊗ₜ e₅ ⊗ₜ e₄ + e₃ ⊗ₜ e₄ ⊗ₜ e₅`. -/
theorem coboundaryComul_r15_iter_e2 :
    TensorProduct.assoc ℚ NonAssocNAL NonAssocNAL NonAssocNAL
        ((coboundaryComul nonAssocNAL_r15).rTensor NonAssocNAL
          (coboundaryComul nonAssocNAL_r15 (NonAssocNAL.basis 1))) =
      NonAssocNAL.basis 5 ⊗ₜ[ℚ] (NonAssocNAL.basis 4 ⊗ₜ[ℚ] NonAssocNAL.basis 2) +
        NonAssocNAL.basis 4 ⊗ₜ[ℚ] (NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 2) ∧
    (coboundaryComul nonAssocNAL_r15).lTensor NonAssocNAL
        (coboundaryComul nonAssocNAL_r15 (NonAssocNAL.basis 1)) =
      NonAssocNAL.basis 3 ⊗ₜ[ℚ] (NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 4) +
        NonAssocNAL.basis 3 ⊗ₜ[ℚ] (NonAssocNAL.basis 4 ⊗ₜ[ℚ] NonAssocNAL.basis 5) := by
  obtain ⟨h1, h2, h3, h4⟩ := coboundaryComul_r15_basis
  refine ⟨?_, ?_⟩
  · rw [h1, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, h3, h4,
      TensorProduct.zero_tmul, zero_add, TensorProduct.add_tmul, map_add,
      TensorProduct.assoc_tmul, TensorProduct.assoc_tmul]
  · rw [h1, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, h2, h4,
      TensorProduct.tmul_zero, add_zero, TensorProduct.tmul_add]

/-- **Example 7.9** (`main.tex:1825–1849`): `coboundaryComul nonAssocNAL_r15` fails nearly
coassociativity, `L`-coalgebra, `R`-coalgebra, and nearly associative bialgebra. -/
theorem not_isCoalgebra_coboundaryComul_r15 :
    ¬ IsNearlyCoassociative (coboundaryComul nonAssocNAL_r15) ∧
      ¬ IsLCoalgebra (coboundaryComul nonAssocNAL_r15) ∧
      ¬ IsRCoalgebra (coboundaryComul nonAssocNAL_r15) ∧
      ¬ IsNearlyAssociativeBialgebra (coboundaryComul nonAssocNAL_r15) := by
  obtain ⟨hr, hl⟩ := coboundaryComul_r15_iter_e2
  have hna : ¬ IsNearlyCoassociative (coboundaryComul nonAssocNAL_r15) := by
    intro h
    have hx := LinearMap.congr_fun ((isNearlyCoassociative_iff _).mp h) (NonAssocNAL.basis 1)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hr, hl, map_add,
      TensorProduct.cyclicPermRight_tmul] at hx
    have hv := congrArg
      (tripleDual (NonAssocNAL.coord 5) (NonAssocNAL.coord 4) (NonAssocNAL.coord 2)) hx
    simp [NonAssocNAL.basis_apply] at hv
  have hL : ¬ IsLCoalgebra (coboundaryComul nonAssocNAL_r15) := by
    intro h
    have hx := LinearMap.congr_fun ((isLCoalgebra_iff _).mp h) (NonAssocNAL.basis 1)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hl, map_add,
      TensorProduct.leftComm_tmul] at hx
    have hv := congrArg
      (tripleDual (NonAssocNAL.coord 3) (NonAssocNAL.coord 5) (NonAssocNAL.coord 4)) hx
    simp [NonAssocNAL.basis_apply] at hv
  have hR : ¬ IsRCoalgebra (coboundaryComul nonAssocNAL_r15) := by
    intro h
    have hx := LinearMap.congr_fun ((isRCoalgebra_iff _).mp h) (NonAssocNAL.basis 1)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hr, map_add,
      LinearMap.lTensor_tmul, TensorProduct.comm_tmul] at hx
    have hv := congrArg
      (tripleDual (NonAssocNAL.coord 5) (NonAssocNAL.coord 4) (NonAssocNAL.coord 2)) hx
    simp [NonAssocNAL.basis_apply] at hv
  have hbi : ¬ IsNearlyAssociativeBialgebra (coboundaryComul nonAssocNAL_r15) := by
    intro h
    have hna' := ((isNearlyAssociativeBialgebra_iff_isNALCoalgebra_and_compat _).mp h).1
    exact hna hna'.toIsNearlyCoassociative
  exact ⟨hna, hL, hR, hbi⟩

end NonAssocR15

end Papers.arxiv_2409_00390

end
