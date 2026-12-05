module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruddarraju Amrutha, Pratyusha
   Chattopadhyay, "Equality of elementary symplectic group and symplectic group",
   arXiv:2412.10696, https://arxiv.org/abs/2412.10696. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.SymplecticGroup.FormPreserving
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic Homotopy Obstruction for Symplectic Polynomial Loops

This module develops the winding-integral obstruction for `arXiv:2412.10696`, showing that
continuous null-homotopic loops in `Sp_{2m}(ℝ)` based at a constant matrix have vanishing
logarithmic winding integral under the complexification map
`A ↦ det ((B₁₁ + B₂₂) + i (B₁₂ - B₂₁))`, whereas the polynomial counterexample curve has
imaginary winding `-2 * π`.

## Main declarations

* `Papers.arxiv_2412_10696.symplecticComplexMatrixOfMatrix`,
  `Papers.arxiv_2412_10696.symplecticComplexMatrix`,
  `Papers.arxiv_2412_10696.det_symplecticComplexMatrix_ne_zero`,
  `Papers.arxiv_2412_10696.det_symplecticComplexMatrix_one`,
  `Papers.arxiv_2412_10696.blockTwoExt`, `Papers.arxiv_2412_10696.blockTwoExtGL`,
  `Papers.arxiv_2412_10696.det_symplecticComplexMatrix_blockOne`.
* `Papers.arxiv_2412_10696.intervalIntegral_deriv_div_eq_zero_of_homotopy`: homotopy
  invariance of the logarithmic derivative integral on `[-1, 1]`.
* `Papers.arxiv_2412_10696.counterexampleDetCurve`,
  `Papers.arxiv_2412_10696.integral_deriv_div_counterexampleDetCurve_ne_zero`,
  `Papers.arxiv_2412_10696.integral_deriv_div_two_pow_mul_counterexampleDetCurve_ne_zero`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_10696

open Complex Filter Matrix
open scoped Interval Topology

/-! ## 1. Symplectic complexification and nonvanishing determinant -/

section SymplecticComplexification

/-- Complexification `(B₁₁ + B₂₂) + i (B₁₂ - B₂₁)` of a real `2m × 2m` matrix `M`, where
`B = fromBlocks B₁₁ B₁₂ B₂₁ B₂₂` is `M` reindexed into `Fin m ⊕ Fin m` along
`Matrix.symplecticInterleaveEquiv m`. -/
def symplecticComplexMatrixOfMatrix {m : ℕ}
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  let B :=
    M.submatrix (Matrix.symplecticInterleaveEquiv m) (Matrix.symplecticInterleaveEquiv m)
  (B.toBlocks₁₁ + B.toBlocks₂₂).map Complex.ofReal +
    Complex.I • (B.toBlocks₁₂ - B.toBlocks₂₁).map Complex.ofReal

/-- Definitional unfolding of `symplecticComplexMatrixOfMatrix`. -/
theorem symplecticComplexMatrixOfMatrix_def {m : ℕ}
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    symplecticComplexMatrixOfMatrix M =
      let B :=
        M.submatrix (Matrix.symplecticInterleaveEquiv m) (Matrix.symplecticInterleaveEquiv m)
      (B.toBlocks₁₁ + B.toBlocks₂₂).map Complex.ofReal +
        Complex.I • (B.toBlocks₁₂ - B.toBlocks₂₁).map Complex.ofReal := by rfl

/-- Entrywise formula for `symplecticComplexMatrixOfMatrix`. -/
@[simp]
theorem symplecticComplexMatrixOfMatrix_apply {m : ℕ}
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (r s : Fin m) :
    symplecticComplexMatrixOfMatrix M r s =
      ((M ⟨2 * (r : ℕ) + 1, by omega⟩ ⟨2 * (s : ℕ) + 1, by omega⟩ +
        M ⟨2 * (r : ℕ), by omega⟩ ⟨2 * (s : ℕ), by omega⟩ : ℝ) : ℂ) +
      Complex.I * ((M ⟨2 * (r : ℕ) + 1, by omega⟩ ⟨2 * (s : ℕ), by omega⟩ -
        M ⟨2 * (r : ℕ), by omega⟩ ⟨2 * (s : ℕ) + 1, by omega⟩ : ℝ) : ℂ) := by
  simp [symplecticComplexMatrixOfMatrix_def, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
    Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.symplecticInterleaveEquiv_inl,
    Matrix.symplecticInterleaveEquiv_inr, smul_eq_mul]

/-- Complexification `(B₁₁ + B₂₂) + i (B₁₂ - B₂₁)` of an element `A : GL (Fin (2 * m)) ℝ`. -/
def symplecticComplexMatrix {m : ℕ} (A : GL (Fin (2 * m)) ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  symplecticComplexMatrixOfMatrix (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)

/-- Definitional unfolding of `symplecticComplexMatrix`. -/
theorem symplecticComplexMatrix_def {m : ℕ} (A : GL (Fin (2 * m)) ℝ) :
    symplecticComplexMatrix A =
      symplecticComplexMatrixOfMatrix (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) := by rfl

/-- Entrywise formula for `symplecticComplexMatrix`. -/
@[simp]
theorem symplecticComplexMatrix_apply {m : ℕ} (A : GL (Fin (2 * m)) ℝ) (r s : Fin m) :
    symplecticComplexMatrix A r s =
      symplecticComplexMatrixOfMatrix (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) r s := by rfl

/-- Smoothness of `x ↦ (symplecticComplexMatrixOfMatrix (M x)).det` when every entry of `M`
is `ContDiff ℝ n`. -/
theorem contDiff_det_symplecticComplexMatrixOfMatrix {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {n : WithTop ℕ∞}
    {M : E → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hM : ∀ i j, ContDiff ℝ n (fun x ↦ M x i j)) :
    ContDiff ℝ n (fun x ↦ (symplecticComplexMatrixOfMatrix (M x)).det) := by
  have hentry : ∀ r s : Fin m,
      ContDiff ℝ n (fun x ↦ symplecticComplexMatrixOfMatrix (M x) r s) := by
    intro r s
    simp_rw [symplecticComplexMatrixOfMatrix_apply]
    refine ContDiff.add ?_ (ContDiff.mul contDiff_const ?_)
    · exact Complex.ofRealCLM.contDiff.comp ((hM _ _).add (hM _ _))
    · exact Complex.ofRealCLM.contDiff.comp ((hM _ _).sub (hM _ _))
  simp_rw [Matrix.det_apply']
  refine ContDiff.sum fun σ _ ↦ ContDiff.mul contDiff_const ?_
  exact contDiff_prod fun i _ ↦ hentry (σ i) i

private theorem submatrix_symplecticInterleaveEquiv_mem_symplecticGroup {m : ℕ}
    {A : GL (Fin (2 * m)) ℝ} (hA : A ∈ Matrix.GeneralLinearGroup.stdSymplecticSubgroup m ℝ) :
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ).submatrix
        (Matrix.symplecticInterleaveEquiv m) (Matrix.symplecticInterleaveEquiv m) ∈
      Matrix.symplecticGroup (Fin m) ℝ := by
  let g : Matrix.GeneralLinearGroup.stdSymplecticSubgroup m ℝ := ⟨A, hA⟩
  let gFin := Matrix.GeneralLinearGroup.stdSymplecticEquivGLSymplecticFin m ℝ g
  let gSymp := TauCeti.GLSymplecticFin.mulEquivGLSymplectic m ℝ gFin
  have hg : ((gSymp : TauCeti.GLSymplectic (Fin m) ℝ) : GL (Fin m ⊕ Fin m) ℝ) ∈
      TauCeti.GLSymplectic (Fin m) ℝ := gSymp.2
  rw [TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup] at hg
  have hmat : (((gSymp : TauCeti.GLSymplectic (Fin m) ℝ) : GL (Fin m ⊕ Fin m) ℝ) :
      Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) =
      (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ).submatrix
        (Matrix.symplecticInterleaveEquiv m) (Matrix.symplecticInterleaveEquiv m) := by
    change ((TauCeti.GLSymplecticFin.mulEquivGLSymplectic m ℝ gFin :
        TauCeti.GLSymplectic (Fin m) ℝ) : GL (Fin m ⊕ Fin m) ℝ).val = _
    rw [TauCeti.GLSymplecticFin.coe_mulEquivGLSymplectic, Equiv.coe_reindexGL]
    change (((gFin : TauCeti.GLSymplecticFin m ℝ) : GL (Fin (m + m)) ℝ) :
        Matrix (Fin (m + m)) (Fin (m + m)) ℝ).submatrix finSumFinEquiv finSumFinEquiv = _
    rw [Matrix.GeneralLinearGroup.coe_stdSymplecticEquivGLSymplecticFin, Equiv.coe_reindexGL]
    ext x y
    simp [Matrix.submatrix_apply, g]
  rwa [← hmat]

private theorem map_ofReal_transpose {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Mᵀ.map Complex.ofReal = (M.map Complex.ofReal)ᵀ := by ext i j; simp

private theorem hermitian_diff_of_symplecticGroup {m : ℕ}
    {B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ}
    (hB : B ∈ Matrix.symplecticGroup (Fin m) ℝ) :
    let Z₁ := (B.toBlocks₁₁ + B.toBlocks₂₂).map Complex.ofReal +
      Complex.I • (B.toBlocks₁₂ - B.toBlocks₂₁).map Complex.ofReal
    let Z₂ := (B.toBlocks₁₁ - B.toBlocks₂₂).map Complex.ofReal +
      Complex.I • (B.toBlocks₁₂ + B.toBlocks₂₁).map Complex.ofReal
    Z₁ᴴ * Z₁ - Z₂ᴴ * Z₂ = (4 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  have hB' : Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ ∈
      Matrix.symplecticGroup (Fin m) ℝ := by simpa [Matrix.fromBlocks_toBlocks] using hB
  obtain ⟨h13, h24, h14⟩ := SymplecticGroup.fromBlocks_mem_iff.mp hB'
  have h14t : B.toBlocks₂₂ᵀ * B.toBlocks₁₁ - B.toBlocks₁₂ᵀ * B.toBlocks₂₁ = 1 := by
    simpa [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one] using
      congrArg Matrix.transpose h14
  have hmap_add (X Y : Matrix (Fin m) (Fin m) ℝ) :
      (X + Y).map Complex.ofReal = X.map Complex.ofReal + Y.map Complex.ofReal := by ext i j; simp
  have hmap_sub (X Y : Matrix (Fin m) (Fin m) ℝ) :
      (X - Y).map Complex.ofReal = X.map Complex.ofReal - Y.map Complex.ofReal := by ext i j; simp
  have hmap_mul (X Y : Matrix (Fin m) (Fin m) ℝ) :
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  have hmap_one : (1 : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal = 1 := by
    ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  set C₁₁ : Matrix (Fin m) (Fin m) ℂ := B.toBlocks₁₁.map Complex.ofReal
  set C₁₂ : Matrix (Fin m) (Fin m) ℂ := B.toBlocks₁₂.map Complex.ofReal
  set C₂₁ : Matrix (Fin m) (Fin m) ℂ := B.toBlocks₂₁.map Complex.ofReal
  set C₂₂ : Matrix (Fin m) (Fin m) ℂ := B.toBlocks₂₂.map Complex.ofReal
  have hc13 : C₁₁ᵀ * C₂₁ = C₂₁ᵀ * C₁₁ := by
    simpa [C₁₁, C₂₁, hmap_mul, map_ofReal_transpose] using
      congrArg (Matrix.map · Complex.ofReal) h13
  have hc24 : C₁₂ᵀ * C₂₂ = C₂₂ᵀ * C₁₂ := by
    simpa [C₁₂, C₂₂, hmap_mul, map_ofReal_transpose] using
      congrArg (Matrix.map · Complex.ofReal) h24
  have hc14 : C₁₁ᵀ * C₂₂ - C₂₁ᵀ * C₁₂ = 1 := by
    simpa [C₁₁, C₁₂, C₂₁, C₂₂, hmap_sub, hmap_mul, map_ofReal_transpose, hmap_one] using
      congrArg (Matrix.map · Complex.ofReal) h14
  have hc14t : C₂₂ᵀ * C₁₁ - C₁₂ᵀ * C₂₁ = 1 := by
    simpa [C₁₁, C₁₂, C₂₁, C₂₂, hmap_sub, hmap_mul, map_ofReal_transpose, hmap_one] using
      congrArg (Matrix.map · Complex.ofReal) h14t
  have hexp (P Q : Matrix (Fin m) (Fin m) ℝ) :
      (P.map Complex.ofReal + Complex.I • Q.map Complex.ofReal)ᴴ *
        (P.map Complex.ofReal + Complex.I • Q.map Complex.ofReal) =
      (P.map Complex.ofReal)ᵀ * P.map Complex.ofReal +
        (Q.map Complex.ofReal)ᵀ * Q.map Complex.ofReal +
        Complex.I • ((P.map Complex.ofReal)ᵀ * Q.map Complex.ofReal -
          (Q.map Complex.ofReal)ᵀ * P.map Complex.ofReal) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    have hk (k : Fin m) :
        star (P.map Complex.ofReal k i + Complex.I * Q.map Complex.ofReal k i) *
          (P.map Complex.ofReal k j + Complex.I * Q.map Complex.ofReal k j) =
        (P.map Complex.ofReal k i * P.map Complex.ofReal k j +
          Q.map Complex.ofReal k i * Q.map Complex.ofReal k j) +
        Complex.I * (P.map Complex.ofReal k i * Q.map Complex.ofReal k j -
          Q.map Complex.ofReal k i * P.map Complex.ofReal k j) := by
      simp only [Matrix.map_apply, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I]
      ring_nf; simp only [Complex.I_sq]; ring
    simp_rw [hk, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hZ₁ := hexp (B.toBlocks₁₁ + B.toBlocks₂₂) (B.toBlocks₁₂ - B.toBlocks₂₁)
  have hZ₂ := hexp (B.toBlocks₁₁ - B.toBlocks₂₂) (B.toBlocks₁₂ + B.toBlocks₂₁)
  dsimp only
  simp only [hmap_add, hmap_sub] at hZ₁ hZ₂ ⊢
  rw [hZ₁, hZ₂]
  have hre :
      ((C₁₁ + C₂₂)ᵀ * (C₁₁ + C₂₂) + (C₁₂ - C₂₁)ᵀ * (C₁₂ - C₂₁)) -
      ((C₁₁ - C₂₂)ᵀ * (C₁₁ - C₂₂) + (C₁₂ + C₂₁)ᵀ * (C₁₂ + C₂₁)) =
      (4 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    have halg :
        ((C₁₁ + C₂₂)ᵀ * (C₁₁ + C₂₂) + (C₁₂ - C₂₁)ᵀ * (C₁₂ - C₂₁)) -
        ((C₁₁ - C₂₂)ᵀ * (C₁₁ - C₂₂) + (C₁₂ + C₂₁)ᵀ * (C₁₂ + C₂₁)) =
        2 * (C₁₁ᵀ * C₂₂ - C₂₁ᵀ * C₁₂) + 2 * (C₂₂ᵀ * C₁₁ - C₁₂ᵀ * C₂₁) := by
      simp only [Matrix.transpose_add, Matrix.transpose_sub]; noncomm_ring
    rw [halg, hc14, hc14t, mul_one, ← one_add_one_eq_two]
    ext i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  have him :
      ((C₁₁ + C₂₂)ᵀ * (C₁₂ - C₂₁) - (C₁₂ - C₂₁)ᵀ * (C₁₁ + C₂₂)) -
      ((C₁₁ - C₂₂)ᵀ * (C₁₂ + C₂₁) - (C₁₂ + C₂₁)ᵀ * (C₁₁ - C₂₂)) = 0 := by
    have halg :
        ((C₁₁ + C₂₂)ᵀ * (C₁₂ - C₂₁) - (C₁₂ - C₂₁)ᵀ * (C₁₁ + C₂₂)) -
        ((C₁₁ - C₂₂)ᵀ * (C₁₂ + C₂₁) - (C₁₂ + C₂₁)ᵀ * (C₁₁ - C₂₂)) =
        2 * (C₂₁ᵀ * C₁₁ - C₁₁ᵀ * C₂₁) + 2 * (C₂₂ᵀ * C₁₂ - C₁₂ᵀ * C₂₂) := by
      simp only [Matrix.transpose_add, Matrix.transpose_sub]; noncomm_ring
    rw [halg, hc13, hc24, sub_self, sub_self, mul_zero, add_zero]
  dsimp only [C₁₁, C₁₂, C₂₁, C₂₂] at hre him
  have hcomb : ∀ A₁ A₂ B₁ B₂ : Matrix (Fin m) (Fin m) ℂ,
      (A₁ + Complex.I • B₁) - (A₂ + Complex.I • B₂) =
        (A₁ - A₂) + Complex.I • (B₁ - B₂) := fun _ _ _ _ ↦ by rw [smul_sub]; abel
  rw [hcomb, hre, him, smul_zero, add_zero]

private theorem star_dotProduct_conjTranspose_mulVec {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) :
    star v ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ v)) = star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec]
  congr 1; ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, mul_comm]

private theorem star_dotProduct_self_re {m : ℕ} (u : Fin m → ℂ) :
    (star u ⬝ᵥ u).re = ∑ k : Fin m, Complex.normSq (u k) := by
  simp only [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- For every symplectic matrix `A ∈ stdSymplecticSubgroup m ℝ`, its complexification
`symplecticComplexMatrix A` has nonzero determinant. -/
theorem det_symplecticComplexMatrix_ne_zero {m : ℕ} {A : GL (Fin (2 * m)) ℝ}
    (hA : A ∈ Matrix.GeneralLinearGroup.stdSymplecticSubgroup m ℝ) :
    (symplecticComplexMatrix A).det ≠ 0 := by
  let B := (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ).submatrix
    (Matrix.symplecticInterleaveEquiv m) (Matrix.symplecticInterleaveEquiv m)
  have hB : B ∈ Matrix.symplecticGroup (Fin m) ℝ :=
    submatrix_symplecticInterleaveEquiv_mem_symplecticGroup hA
  let Z₁ := (B.toBlocks₁₁ + B.toBlocks₂₂).map Complex.ofReal +
    Complex.I • (B.toBlocks₁₂ - B.toBlocks₂₁).map Complex.ofReal
  let Z₂ := (B.toBlocks₁₁ - B.toBlocks₂₂).map Complex.ofReal +
    Complex.I • (B.toBlocks₁₂ + B.toBlocks₂₁).map Complex.ofReal
  have hId : Z₁ᴴ * Z₁ - Z₂ᴴ * Z₂ = (4 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) :=
    hermitian_diff_of_symplecticGroup hB
  change Z₁.det ≠ 0
  intro hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hzero : star v ⬝ᵥ ((Z₁ᴴ * Z₁) *ᵥ v) = 0 := by
    rw [← Matrix.mulVec_mulVec, hv_ker, Matrix.mulVec_zero, dotProduct_zero]
  have hdecomp : Z₁ᴴ * Z₁ = Z₂ᴴ * Z₂ + (4 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [← hId]; abel
  have hsum : (star v ⬝ᵥ ((Z₁ᴴ * Z₁) *ᵥ v)).re =
      (∑ k : Fin m, Complex.normSq ((Z₂ *ᵥ v) k)) +
        4 * ∑ k : Fin m, Complex.normSq (v k) := by
    rw [hdecomp, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
      ← Matrix.mulVec_mulVec, star_dotProduct_conjTranspose_mulVec, star_dotProduct_self_re,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      show (4 : ℂ) = ((4 : ℝ) : ℂ) from by norm_num, Complex.re_ofReal_mul,
      star_dotProduct_self_re]
  rw [hzero, Complex.zero_re] at hsum
  have hnn₁ : 0 ≤ ∑ k : Fin m, Complex.normSq ((Z₂ *ᵥ v) k) :=
    Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg _
  have hnn₂ : ∀ k ∈ Finset.univ, 0 ≤ Complex.normSq (v k) :=
    fun k _ ↦ Complex.normSq_nonneg _
  have heq0 : ∑ k : Fin m, Complex.normSq (v k) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg hnn₂)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn₂] at heq0
  apply hv_ne; ext k
  exact Complex.normSq_eq_zero.mp (heq0 k (Finset.mem_univ k))

/-- Determinant of the complexification of the identity matrix in `GL (Fin (2 * m)) ℝ`. -/
@[simp]
theorem det_symplecticComplexMatrix_one (m : ℕ) :
    (symplecticComplexMatrix (1 : GL (Fin (2 * m)) ℝ)).det = (2 : ℂ) ^ m := by
  have hmat : symplecticComplexMatrix (1 : GL (Fin (2 * m)) ℝ) =
      (2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext r s
    simp only [symplecticComplexMatrix_apply, symplecticComplexMatrixOfMatrix_apply,
      Units.val_one, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fin.ext_iff]
    by_cases hrs : (r : ℕ) = (s : ℕ)
    · simp [hrs]; norm_num
    · have h2 : 2 * (r : ℕ) ≠ 2 * (s : ℕ) := by omega
      have h3 : 2 * (r : ℕ) + 1 ≠ 2 * (s : ℕ) := by omega
      have h4 : 2 * (r : ℕ) ≠ 2 * (s : ℕ) + 1 := by omega
      simp [hrs, h2, h3, h4]
  rw [hmat, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

/-- Embed a `2 × 2` matrix `M` into the top-left `2 × 2` corner of a
`(2 * (k + 1)) × (2 * (k + 1))` matrix, extending by `1` on the remaining diagonal. -/
def blockTwoExt (k : ℕ) {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R) :
    Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) R :=
  Matrix.of fun (i j : Fin (2 * (k + 1))) ↦
    if hi : (i : ℕ) < 2 then
      if hj : (j : ℕ) < 2 then M ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ else 0
    else
      if (j : ℕ) < 2 then 0 else if i = j then 1 else 0

/-- Definitional unfolding of `blockTwoExt`. -/
theorem blockTwoExt_def (k : ℕ) {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R) :
    blockTwoExt k M = Matrix.of fun (i j : Fin (2 * (k + 1))) ↦
      if hi : (i : ℕ) < 2 then
        if hj : (j : ℕ) < 2 then M ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ else 0
      else
        if (j : ℕ) < 2 then 0 else if i = j then 1 else 0 := by rfl

/-- Entrywise characterization of `blockTwoExt`. -/
@[simp]
theorem blockTwoExt_apply (k : ℕ) {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R) (i j : Fin (2 * (k + 1))) :
    blockTwoExt k M i j =
      if hi : (i : ℕ) < 2 then
        if hj : (j : ℕ) < 2 then M ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ else 0
      else
        if (j : ℕ) < 2 then 0 else if i = j then 1 else 0 := by rfl

/-- `blockTwoExt` preserves the identity matrix. -/
@[simp]
theorem blockTwoExt_one (k : ℕ) {R : Type*} [Zero R] [One R] :
    blockTwoExt k (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R) = 1 := by
  ext i j
  simp only [blockTwoExt_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs with hi hj hEq <;> simp_all

/-- `blockTwoExt` preserves matrix multiplication. -/
theorem blockTwoExt_mul (k : ℕ) {R : Type*} [NonAssocSemiring R]
    (M N : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R) :
    blockTwoExt k (M * N) = blockTwoExt k M * blockTwoExt k N := by
  let e : Fin (2 * 1) ⊕ Fin (2 * k) ≃ Fin (2 * (k + 1)) :=
    { toFun := Sum.elim (fun a ↦ ⟨(a : ℕ), by omega⟩) (fun b ↦ ⟨2 + (b : ℕ), by omega⟩)
      invFun := fun l ↦
        if hl : (l : ℕ) < 2 then Sum.inl ⟨(l : ℕ), hl⟩
        else Sum.inr ⟨(l : ℕ) - 2, by omega⟩
      left_inv := fun x ↦ by
        rcases x with a | b <;> simp only [Sum.elim_inl, Sum.elim_inr]
        · have ha : (a : ℕ) < 2 := by omega
          simp [ha]
        · have hb : ¬ 2 + (b : ℕ) < 2 := by omega
          simp [hb]
      right_inv := fun l ↦ by
        by_cases hl : (l : ℕ) < 2
        · simp only [hl, ↓reduceDIte, Sum.elim_inl]
        · simp only [hl, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega }
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp e]
  simp only [Fintype.sum_sum_type, e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
  have hsumL : ∑ a : Fin (2 * 1),
      blockTwoExt k M i ⟨(a : ℕ), by omega⟩ *
        blockTwoExt k N ⟨(a : ℕ), by omega⟩ j =
      if hi : (i : ℕ) < 2 then
        if hj : (j : ℕ) < 2 then (M * N) ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ else 0
      else 0 := by
    by_cases hi : (i : ℕ) < 2 <;> by_cases hj : (j : ℕ) < 2
    · simp only [hi, hj, ↓reduceDIte, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha : (a : ℕ) < 2 := by omega
      simp [blockTwoExt_apply, hi, hj, ha]
    all_goals
    · simp only [hi, hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have ha : (a : ℕ) < 2 := by omega
      simp [blockTwoExt_apply, hi, hj, ha]
  have hsumR : ∑ b : Fin (2 * k),
      blockTwoExt k M i ⟨2 + (b : ℕ), by omega⟩ *
        blockTwoExt k N ⟨2 + (b : ℕ), by omega⟩ j =
      if ¬ (i : ℕ) < 2 ∧ ¬ (j : ℕ) < 2 then if i = j then 1 else 0 else 0 := by
    by_cases h : ¬ (i : ℕ) < 2 ∧ ¬ (j : ℕ) < 2
    · rcases h with ⟨hi, hj⟩
      simp only [hi, hj, not_false_eq_true, and_self, ↓reduceIte]
      let b₀ : Fin (2 * k) := ⟨(i : ℕ) - 2, by omega⟩
      rw [Finset.sum_eq_single b₀]
      · have hib₀ : i = ⟨2 + (b₀ : ℕ), by omega⟩ := Fin.ext (by dsimp [b₀]; omega)
        simp [blockTwoExt_apply, hi, hj, ← hib₀]
      · intro b _ hne
        have hb : ¬ 2 + (b : ℕ) < 2 := by omega
        have hne' : i ≠ ⟨2 + (b : ℕ), by omega⟩ := fun h ↦
          hne (Fin.ext (by have := congrArg Fin.val h; dsimp [b₀] at *; omega))
        simp [blockTwoExt_apply, hi, hb, hne']
      · intro h0; exact (h0 (Finset.mem_univ b₀)).elim
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hb : ¬ 2 + (b : ℕ) < 2 := by omega
      rcases not_and_or.mp h with hi | hj
      · have hi' : (i : ℕ) < 2 := not_not.mp hi
        simp [blockTwoExt_apply, hi', hb]
      · have hj' : (j : ℕ) < 2 := not_not.mp hj
        simp [blockTwoExt_apply, hj', hb]
  rw [hsumL, hsumR]
  by_cases hi : (i : ℕ) < 2 <;> by_cases hj : (j : ℕ) < 2 <;>
    simp [blockTwoExt_apply, hi, hj]

/-- Group homomorphism embedding `GL (Fin (2 * 1)) R` into the top-left `2 × 2` block of
`GL (Fin (2 * (k + 1))) R`, extending by `I_{2k}`. -/
def blockTwoExtGL (k : ℕ) {R : Type*} [Semiring R] :
    GL (Fin (2 * 1)) R →* GL (Fin (2 * (k + 1))) R where
  toFun A :=
    { val := blockTwoExt k (A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R)
      inv := blockTwoExt k ((A⁻¹ : GL (Fin (2 * 1)) R) : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R)
      val_inv := by rw [← blockTwoExt_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        blockTwoExt_one]
      inv_val := by rw [← blockTwoExt_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        blockTwoExt_one] }
  map_one' := Units.ext (blockTwoExt_one k)
  map_mul' A B := Units.ext (blockTwoExt_mul k A.1 B.1)

/-- Coercing `blockTwoExtGL k A` to a matrix yields `blockTwoExt k (A : Matrix ...)`. -/
@[simp]
theorem coe_blockTwoExtGL (k : ℕ) {R : Type*} [Semiring R] (A : GL (Fin (2 * 1)) R) :
    (blockTwoExtGL k A : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) R) =
      blockTwoExt k (A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R) := by rfl

/-- Determinant of the complexification of a `2 × 2` matrix `A` extended by `I_{2k}` to
`GL (Fin (2 * (k + 1))) ℝ`. -/
theorem det_symplecticComplexMatrix_blockOne (k : ℕ) (A : GL (Fin (2 * 1)) ℝ) :
    (symplecticComplexMatrix (blockTwoExtGL k A)).det =
      (2 : ℂ) ^ k *
        (((A 0 0 + A 1 1 : ℝ) : ℂ) + Complex.I * ((A 1 0 - A 0 1 : ℝ) : ℂ)) := by
  let z₀ : ℂ := ((A 0 0 + A 1 1 : ℝ) : ℂ) + Complex.I * ((A 1 0 - A 0 1 : ℝ) : ℂ)
  have hdiag : symplecticComplexMatrix (blockTwoExtGL k A) =
      Matrix.diagonal (fun r : Fin (k + 1) ↦ if r = 0 then z₀ else 2) := by
    ext r s
    simp only [symplecticComplexMatrix_apply, symplecticComplexMatrixOfMatrix_apply,
      coe_blockTwoExtGL, blockTwoExt_apply, Matrix.diagonal_apply]
    by_cases hr0 : r = 0 <;> by_cases hs0 : s = 0
    · subst hr0; subst hs0
      simp only [Fin.val_zero, mul_zero, zero_add, Nat.ofNat_pos, ↓reduceDIte,
        Nat.one_lt_ofNat, ↓reduceIte]
      change ((A 1 1 + A 0 0 : ℝ) : ℂ) + Complex.I * ((A 1 0 - A 0 1 : ℝ) : ℂ) = z₀
      dsimp [z₀]; simp [add_comm]
    · have hs' : (s : ℕ) ≠ 0 := fun h ↦ hs0 (Fin.ext h)
      have hs1 : ¬ 2 * (s : ℕ) + 1 < 2 := by omega
      have hs2 : ¬ 2 * (s : ℕ) < 2 := by omega
      have hrs : r ≠ s := fun h ↦ hs0 (h ▸ hr0)
      subst hr0; simp [hs1, hs2, hrs]
    · have hr' : (r : ℕ) ≠ 0 := fun h ↦ hr0 (Fin.ext h)
      have hr1 : ¬ 2 * (r : ℕ) + 1 < 2 := by omega
      have hr2 : ¬ 2 * (r : ℕ) < 2 := by omega
      have hrs : r ≠ s := fun h ↦ hr0 (h.symm ▸ hs0)
      subst hs0; simp [hr1, hr2, hrs]
    · have hr' : (r : ℕ) ≠ 0 := fun h ↦ hr0 (Fin.ext h)
      have hs' : (s : ℕ) ≠ 0 := fun h ↦ hs0 (Fin.ext h)
      have hr1 : ¬ 2 * (r : ℕ) + 1 < 2 := by omega
      have hr2 : ¬ 2 * (r : ℕ) < 2 := by omega
      have hs1 : ¬ 2 * (s : ℕ) + 1 < 2 := by omega
      have hs2 : ¬ 2 * (s : ℕ) < 2 := by omega
      have h1 : (⟨2 * (r : ℕ) + 1, by omega⟩ : Fin (2 * (k + 1))) =
          ⟨2 * (s : ℕ) + 1, by omega⟩ ↔ r = s := by simp only [Fin.ext_iff]; omega
      have h2 : (⟨2 * (r : ℕ), by omega⟩ : Fin (2 * (k + 1))) =
          ⟨2 * (s : ℕ), by omega⟩ ↔ r = s := by simp only [Fin.ext_iff]; omega
      have h3 : (⟨2 * (r : ℕ) + 1, by omega⟩ : Fin (2 * (k + 1))) ≠
          ⟨2 * (s : ℕ), by omega⟩ := by simp only [ne_eq, Fin.ext_iff]; omega
      have h4 : (⟨2 * (r : ℕ), by omega⟩ : Fin (2 * (k + 1))) ≠
          ⟨2 * (s : ℕ) + 1, by omega⟩ := by simp only [ne_eq, Fin.ext_iff]; omega
      simp only [hr1, hs1, hr2, hs2, ↓reduceDIte, h1, h2, h3, h4, ↓reduceIte, hr0]
      split_ifs with hrs <;> [norm_num; simp]
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp only [↓reduceIte, Fin.succ_ne_zero, Finset.prod_const, Finset.card_fin]
  ring

/-- Determinant of `symplecticComplexMatrix G` for any `G : GL (Fin (2 * (k + 1))) ℝ` whose
underlying matrix equals `blockTwoExt k A`. -/
theorem det_symplecticComplexMatrix_of_eq_blockTwoExt (k : ℕ)
    {G : GL (Fin (2 * (k + 1))) ℝ} {A : GL (Fin (2 * 1)) ℝ}
    (hG : (G : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ) =
      blockTwoExt k (A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ)) :
    (symplecticComplexMatrix G).det =
      (2 : ℂ) ^ k *
        (((A 0 0 + A 1 1 : ℝ) : ℂ) + Complex.I * ((A 1 0 - A 0 1 : ℝ) : ℂ)) := by
  have hunit : G = blockTwoExtGL k A := Units.ext hG
  rw [hunit, det_symplecticComplexMatrix_blockOne]

end SymplecticComplexification

/-! ## 2. Homotopy invariance of the logarithmic winding integral -/

section HomotopyInvariance

/-- If `H : ℝ → ℝ → ℂ` is `C²`, nonvanishing on `[0, 1] × [-1, 1]`, constant at `s = 0` on
`[-1, 1]`, and constant on `[0, 1]` at the endpoints `t = ±1`, then the logarithmic winding
integral of `H 1` over `[-1, 1]` vanishes. -/
theorem intervalIntegral_deriv_div_eq_zero_of_homotopy {H : ℝ → ℝ → ℂ}
    (hH_diff : ContDiff ℝ 2 (Function.uncurry H))
    (hH_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1, H s t ≠ 0)
    (hH_bdry : ∃ c : ℂ, c ≠ 0 ∧ (∀ t ∈ Set.Icc (-1 : ℝ) 1, H 0 t = c) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, H s (-1) = c ∧ H s 1 = c)) :
    ∫ t in (-1 : ℝ)..1, deriv (H 1) t / H 1 t = 0 := by
  obtain ⟨c, _, hc0, hcb⟩ := hH_bdry
  let g : ℝ × ℝ → ℂ := Function.uncurry H
  let Dg : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℂ) := fderiv ℝ g
  let Hs : ℝ → ℝ → ℂ := fun s t ↦ Dg (s, t) (1, 0)
  let Ht : ℝ → ℝ → ℂ := fun s t ↦ Dg (s, t) (0, 1)
  have hDg_cd : ContDiff ℝ 1 Dg := hH_diff.fderiv_right (by norm_num)
  have hHs_cd : ContDiff ℝ 1 (Function.uncurry Hs) :=
    hDg_cd.clm_apply contDiff_const
  have hHt_cd : ContDiff ℝ 1 (Function.uncurry Ht) :=
    hDg_cd.clm_apply contDiff_const
  have hderiv_s : ∀ s t, HasDerivAt (fun u ↦ H u t) (Hs s t) s := by
    intro s t
    have h1 : HasFDerivAt g (Dg (s, t)) (s, t) :=
      (hH_diff.differentiable (by norm_num) (s, t)).hasFDerivAt
    have h2 : HasDerivAt (fun u : ℝ ↦ (u, t)) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
    exact h1.comp_hasDerivAt s h2
  have hderiv_t : ∀ s t, HasDerivAt (H s) (Ht s t) t := by
    intro s t
    have h1 : HasFDerivAt g (Dg (s, t)) (s, t) :=
      (hH_diff.differentiable (by norm_num) (s, t)).hasFDerivAt
    have h2 : HasDerivAt (fun t' : ℝ ↦ (s, t')) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
    exact h1.comp_hasDerivAt t h2
  have hHt_eq_deriv : ∀ s t, Ht s t = deriv (H s) t :=
    fun s t ↦ (hderiv_t s t).deriv.symm
  let F : ℝ → ℝ → ℂ := fun s t ↦ Ht s t / H s t
  have hF_eq : ∀ s t, F s t = deriv (H s) t / H s t :=
    fun s t ↦ by simp [F, hHt_eq_deriv]
  let I : ℝ → ℂ := fun s ↦ ∫ t in (-1 : ℝ)..1, F s t
  have hderiv_I : ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt I 0 s₀ := by
    intro s₀ hs₀
    let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | g p ≠ 0}
    have hU_open : IsOpen U := isOpen_ne.preimage hH_diff.continuous
    have hsub : ({s₀} : Set ℝ) ×ˢ Set.Icc (-1 : ℝ) 1 ⊆ U := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      dsimp only at hs ht
      rw [Set.mem_singleton_iff] at hs
      rw [hs]
      exact hH_ne s₀ hs₀ t ht
    obtain ⟨u, v, hu_open, _, hsu, htv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hU_open hsub
    have hu_nhds : u ∈ 𝓝 s₀ := hu_open.mem_nhds (hsu rfl)
    have hF_cdOnU : ContDiffOn ℝ 1 (Function.uncurry F) U := by
      have hH_inv : ContDiffOn ℝ 1 (fun p ↦ (Function.uncurry H p)⁻¹) U :=
        (hH_diff.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).inv (fun _ hp ↦ hp)
      exact (hHt_cd.contDiffOn.mul hH_inv).congr fun p _ ↦ (div_eq_mul_inv _ _).symm
    have hF_cdOn : ContDiffOn ℝ 1 (Function.uncurry F) (u ×ˢ Set.uIcc (-1 : ℝ) 1) := by
      refine hF_cdOnU.mono fun p hp ↦ huv ⟨hp.1, htv ?_⟩
      simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hp.2
    have hFDeriv :=
      intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
        hu_nhds hF_cdOn
    have hI_deriv : HasDerivAt I ((∫ t in (-1 : ℝ)..1, fderiv ℝ (fun s ↦ F s t) s₀) 1) s₀ :=
      hFDeriv.hasDerivAt
    have hcont_fderiv : ContinuousOn
        (fun t ↦ fderiv ℝ (fun s ↦ F s t) s₀) (Set.Icc (-1 : ℝ) 1) := by
      have hF_prod : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
          fderiv ℝ (fun s ↦ F s t) s₀ =
            (fderiv ℝ (Function.uncurry F) (s₀, t)).comp
              (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
        intro t ht
        have hcd_at : ContDiffAt ℝ 1 (Function.uncurry F) (s₀, t) :=
          hF_cdOnU.contDiffAt (hU_open.mem_nhds (hsub ⟨Set.mem_singleton s₀, ht⟩))
        have hFD := (hcd_at.differentiableAt (by norm_num)).hasFDerivAt
        have hprod : HasFDerivAt (fun s : ℝ ↦ (s, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s₀ :=
          (hasFDerivAt_id s₀).prodMk (hasFDerivAt_const t s₀)
        exact (hFD.comp s₀ hprod).fderiv
      refine ContinuousOn.congr ?_ (fun t ht ↦ hF_prod t ht)
      have hcontU : ContinuousOn (fderiv ℝ (Function.uncurry F)) U := fun p hp ↦
        ((hF_cdOnU.contDiffAt (hU_open.mem_nhds hp)).fderiv_right
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.continuousWithinAt
      have hcont_line : ContinuousOn (fun t ↦ fderiv ℝ (Function.uncurry F) (s₀, t))
          (Set.Icc (-1 : ℝ) 1) :=
        hcontU.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht ↦ hsub ⟨Set.mem_singleton s₀, ht⟩)
      exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℂ).flip
        (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp_continuousOn hcont_line
    have hfderiv_int : IntervalIntegrable (fun t ↦ fderiv ℝ (fun s ↦ F s t) s₀)
        MeasureTheory.volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact hcont_fderiv
    have hclm_app :
        (∫ t in (-1 : ℝ)..1, fderiv ℝ (fun s ↦ F s t) s₀) (1 : ℝ) =
          ∫ t in (-1 : ℝ)..1, deriv (fun s ↦ F s t) s₀ := by
      rw [ContinuousLinearMap.intervalIntegral_apply hfderiv_int 1]; rfl
    have hmixed : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        deriv (fun s ↦ F s t) s₀ = deriv (fun t' ↦ Hs s₀ t' / H s₀ t') t := by
      intro t ht
      have hne : H s₀ t ≠ 0 := hH_ne s₀ hs₀ t ht
      have hDg_fd : HasFDerivAt Dg (fderiv ℝ Dg (s₀, t)) (s₀, t) :=
        (hDg_cd.differentiable (by norm_num) (s₀, t)).hasFDerivAt
      have hHt_s : HasDerivAt (fun s ↦ Ht s t) (fderiv ℝ Dg (s₀, t) (1, 0) (0, 1)) s₀ := by
        have h2 : HasDerivAt (fun s ↦ (s, t)) ((1 : ℝ), (0 : ℝ)) s₀ :=
          (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ t)
        exact ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (s₀, t)
          hDg_fd).comp_hasDerivAt s₀ h2
      have hHs_t : HasDerivAt (fun t' ↦ Hs s₀ t') (fderiv ℝ Dg (s₀, t) (0, 1) (1, 0)) t := by
        have h2 : HasDerivAt (fun t' ↦ (s₀, t')) ((0 : ℝ), (1 : ℝ)) t :=
          (hasDerivAt_const t s₀).prodMk (hasDerivAt_id t)
        exact ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (s₀, t)
          hDg_fd).comp_hasDerivAt t h2
      have hcomm : fderiv ℝ Dg (s₀, t) (1, 0) (0, 1) = fderiv ℝ Dg (s₀, t) (0, 1) (1, 0) :=
        (hH_diff.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)
      have hFs := hHt_s.div (hderiv_s s₀ t) hne
      have hGt := hHs_t.div (hderiv_t s₀ t) hne
      change HasDerivAt (fun s ↦ F s t) _ s₀ at hFs
      change HasDerivAt (fun t' ↦ Hs s₀ t' / H s₀ t') _ t at hGt
      rw [hFs.deriv, hGt.deriv, hcomm]; ring
    have hG_deriv : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        HasDerivAt (fun t' ↦ Hs s₀ t' / H s₀ t') (deriv (fun s ↦ F s t) s₀) t := by
      intro t ht
      rw [hmixed t ht]
      have hHs_diff : DifferentiableAt ℝ (Hs s₀) t :=
        ((hHs_cd.differentiable (by norm_num)).comp
          (differentiable_const s₀ |>.prodMk differentiable_id)) t
      exact (hHs_diff.div (hderiv_t s₀ t).differentiableAt (hH_ne s₀ hs₀ t ht)).hasDerivAt
    have hint_mixed : IntervalIntegrable (fun t ↦ deriv (fun s ↦ F s t) s₀)
        MeasureTheory.volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).continuous.comp_continuousOn hcont_fderiv
    have hftc : ∫ t in (-1 : ℝ)..1, deriv (fun s ↦ F s t) s₀ =
        Hs s₀ 1 / H s₀ 1 - Hs s₀ (-1) / H s₀ (-1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t' ↦ Hs s₀ t' / H s₀ t')
        (fun t ht ↦ hG_deriv t (by simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using ht))
        hint_mixed
    have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
    have hHs1 : Hs s₀ 1 = 0 :=
      (hud s₀ hs₀).eq_deriv _ (hderiv_s s₀ 1).hasDerivWithinAt
        ((hasDerivWithinAt_const s₀ (Set.Icc (0 : ℝ) 1) c).congr
          (fun s hs ↦ (hcb s hs).2) (hcb s₀ hs₀).2)
    have hHs_neg1 : Hs s₀ (-1) = 0 :=
      (hud s₀ hs₀).eq_deriv _ (hderiv_s s₀ (-1)).hasDerivWithinAt
        ((hasDerivWithinAt_const s₀ (Set.Icc (0 : ℝ) 1) c).congr
          (fun s hs ↦ (hcb s hs).1) (hcb s₀ hs₀).1)
    rw [hclm_app, hftc, hHs1, hHs_neg1] at hI_deriv
    simp only [zero_div, sub_self] at hI_deriv
    exact hI_deriv
  have hI_cont : ContinuousOn I (Set.Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hderiv_I s hs).continuousAt.continuousWithinAt
  have hI_right : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt I 0 (Set.Ici s) s :=
    fun s hs ↦ (hderiv_I s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt
  have hI1_eq_I0 : I 1 = I 0 :=
    constant_of_has_deriv_right_zero hI_cont hI_right 1 ⟨by norm_num, le_rfl⟩
  have hF0 : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, F 0 t = 0 := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hud : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
    have hHt0 : Ht 0 t = 0 :=
      (hud t ht).eq_deriv _ (hderiv_t 0 t).hasDerivWithinAt
        ((hasDerivWithinAt_const t (Set.Icc (-1 : ℝ) 1) c).congr
          (fun t' ht' ↦ hc0 t' ht') (hc0 t ht))
    simp [F, hHt0]
  have hI0 : I 0 = 0 := by
    dsimp [I]; rw [intervalIntegral.integral_congr hF0, intervalIntegral.integral_zero]
  have hI1 : I 1 = ∫ t in (-1 : ℝ)..1, deriv (H 1) t / H 1 t :=
    intervalIntegral.integral_congr fun t _ ↦ hF_eq 1 t
  rw [← hI1, hI1_eq_I0, hI0]

end HomotopyInvariance

/-! ## 3. Explicit nonzero winding integral for the counterexample curve -/

section CounterexampleCurve

/-- Complexified determinant curve for the counterexample symplectic matrix
`!![2 * t ^ 2 - 1, 8 * t * (t ^ 2 - 1); t * (1 - t ^ 2), -4 * t ^ 4 + 6 * t ^ 2 - 1]`. -/
def counterexampleDetCurve (t : ℝ) : ℂ :=
  ((-4 * t ^ 4 + 8 * t ^ 2 - 2 : ℝ) : ℂ) + Complex.I * ((-9 * t * (t ^ 2 - 1) : ℝ) : ℂ)

/-- Definitional unfolding of `counterexampleDetCurve`. -/
theorem counterexampleDetCurve_def :
    counterexampleDetCurve = fun t : ℝ ↦
      ((-4 * t ^ 4 + 8 * t ^ 2 - 2 : ℝ) : ℂ) + Complex.I * ((-9 * t * (t ^ 2 - 1) : ℝ) : ℂ) := by
  rfl

/-- Applied formula for `counterexampleDetCurve`. -/
@[simp]
theorem counterexampleDetCurve_apply (t : ℝ) :
    counterexampleDetCurve t =
      ((-4 * t ^ 4 + 8 * t ^ 2 - 2 : ℝ) : ℂ) + Complex.I * ((-9 * t * (t ^ 2 - 1) : ℝ) : ℂ) := by
  rfl

private noncomputable def counterexampleDetDeriv (t : ℝ) : ℂ :=
  ((-16 * t ^ 3 + 16 * t : ℝ) : ℂ) + Complex.I * ((-27 * t ^ 2 + 9 : ℝ) : ℂ)

private theorem hasDerivAt_counterexampleDetCurve (t : ℝ) :
    HasDerivAt counterexampleDetCurve (counterexampleDetDeriv t) t := by
  have hre : HasDerivAt (fun x : ℝ ↦ -4 * x ^ 4 + 8 * x ^ 2 - 2) (-16 * t ^ 3 + 16 * t) t := by
    have h1 := ((hasDerivAt_pow 4 t).const_mul (-4 : ℝ)).add
      ((hasDerivAt_pow 2 t).const_mul (8 : ℝ))
    convert h1.sub (hasDerivAt_const t (2 : ℝ)) using 1; ring
  have him : HasDerivAt (fun x : ℝ ↦ -9 * x * (x ^ 2 - 1)) (-27 * t ^ 2 + 9) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -9 * x) (-9 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (-9 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * t) t := by
      convert (hasDerivAt_pow 2 t).sub (hasDerivAt_const t (1 : ℝ)) using 1; ring
    convert h1.mul h2 using 1; ring
  have hreC : HasDerivAt (fun x : ℝ ↦ ((-4 * x ^ 4 + 8 * x ^ 2 - 2 : ℝ) : ℂ))
      ((-16 * t ^ 3 + 16 * t : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hre
  have himC : HasDerivAt (fun x : ℝ ↦ Complex.I * ((-9 * x * (x ^ 2 - 1) : ℝ) : ℂ))
      (Complex.I * ((-27 * t ^ 2 + 9 : ℝ) : ℂ)) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t him).const_mul Complex.I
  have hsum := hreC.add himC
  have hfun : (fun x : ℝ ↦ ((-4 * x ^ 4 + 8 * x ^ 2 - 2 : ℝ) : ℂ)) +
      (fun x : ℝ ↦ Complex.I * ((-9 * x * (x ^ 2 - 1) : ℝ) : ℂ)) =
      counterexampleDetCurve := by funext x; rfl
  rwa [hfun] at hsum

private theorem differentiableAt_counterexampleDetCurve (t : ℝ) :
    DifferentiableAt ℝ counterexampleDetCurve t :=
  (hasDerivAt_counterexampleDetCurve t).differentiableAt

private theorem continuous_counterexampleDetCurve : Continuous counterexampleDetCurve := by
  rw [counterexampleDetCurve_def]; fun_prop

private theorem counterexampleDetCurve_re (t : ℝ) :
    (counterexampleDetCurve t).re = -4 * t ^ 4 + 8 * t ^ 2 - 2 := by
  rw [counterexampleDetCurve_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private theorem counterexampleDetCurve_im (t : ℝ) :
    (counterexampleDetCurve t).im = -9 * t * (t ^ 2 - 1) := by
  rw [counterexampleDetCurve_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private theorem counterexampleDetCurve_mem_slitPlane_left {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) (-1 / 2)) : counterexampleDetCurve t ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union]
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · left; change 0 < (counterexampleDetCurve (-1)).re; rw [counterexampleDetCurve_re]; norm_num
  · right; change (counterexampleDetCurve t).im ≠ 0; rw [counterexampleDetCurve_im]
    exact (mul_neg_of_pos_of_neg (by linarith [ht.2]) (by nlinarith [ht.2])).ne

private theorem neg_counterexampleDetCurve_mem_slitPlane_mid {t : ℝ}
    (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) : -counterexampleDetCurve t ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union]; left; change 0 < (-counterexampleDetCurve t).re
  rw [Complex.neg_re, counterexampleDetCurve_re]
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
  have hsq : 9 / 16 ≤ (1 - t ^ 2) ^ 2 := by nlinarith
  linarith

private theorem counterexampleDetCurve_mem_slitPlane_right {t : ℝ}
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) : counterexampleDetCurve t ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union]
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · left; change 0 < (counterexampleDetCurve 1).re; rw [counterexampleDetCurve_re]; norm_num
  · right; change (counterexampleDetCurve t).im ≠ 0; rw [counterexampleDetCurve_im]
    exact (mul_pos_of_neg_of_neg (by linarith [ht.1]) (by nlinarith [ht.1])).ne'

private theorem counterexampleDetCurve_ne_zero {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    counterexampleDetCurve t ≠ 0 := by
  by_cases h1 : t ≤ -1 / 2
  · exact Complex.slitPlane_ne_zero (counterexampleDetCurve_mem_slitPlane_left ⟨ht.1, h1⟩)
  · by_cases h2 : t ≤ 1 / 2
    · exact neg_ne_zero.mp (Complex.slitPlane_ne_zero
        (neg_counterexampleDetCurve_mem_slitPlane_mid ⟨le_of_not_ge h1, h2⟩))
    · exact Complex.slitPlane_ne_zero
        (counterexampleDetCurve_mem_slitPlane_right ⟨le_of_not_ge h2, ht.2⟩)

private theorem intervalIntegrable_deriv_div_counterexampleDetCurve (a b : ℝ)
    (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ deriv counterexampleDetCurve t / counterexampleDetCurve t)
      MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  have heq : ∀ t, deriv counterexampleDetCurve t / counterexampleDetCurve t =
      counterexampleDetDeriv t / counterexampleDetCurve t :=
    fun t ↦ by rw [(hasDerivAt_counterexampleDetCurve t).deriv]
  simp_rw [heq]
  have hcont_num : Continuous counterexampleDetDeriv := by
    rw [show counterexampleDetDeriv = fun t : ℝ ↦
      ((-16 * t ^ 3 + 16 * t : ℝ) : ℂ) + Complex.I * ((-27 * t ^ 2 + 9 : ℝ) : ℂ) from rfl]
    fun_prop
  refine ContinuousOn.div hcont_num.continuousOn continuous_counterexampleDetCurve.continuousOn ?_
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  exact counterexampleDetCurve_ne_zero ⟨ha.trans ht.1, ht.2.trans hb⟩

/-- Imaginary part of the logarithmic winding integral of `counterexampleDetCurve` on
`[-1, 1]`. -/
theorem integral_deriv_div_counterexampleDetCurve_im :
    (∫ t in (-1 : ℝ)..1,
      deriv counterexampleDetCurve t / counterexampleDetCurve t).im = -2 * Real.pi := by
  have hint1 := intervalIntegrable_deriv_div_counterexampleDetCurve (-1) (-1 / 2)
    le_rfl (by norm_num) (by norm_num)
  have hint2 := intervalIntegrable_deriv_div_counterexampleDetCurve (-1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hint3 := intervalIntegrable_deriv_div_counterexampleDetCurve (1 / 2) 1
    (by norm_num) le_rfl (by norm_num)
  have hsplit :
      ∫ t in (-1 : ℝ)..1, deriv counterexampleDetCurve t / counterexampleDetCurve t =
        (∫ t in (-1 : ℝ)..(-1 / 2),
          deriv counterexampleDetCurve t / counterexampleDetCurve t) +
        (∫ t in (-1 / 2 : ℝ)..(1 / 2),
          deriv counterexampleDetCurve t / counterexampleDetCurve t) +
        (∫ t in (1 / 2 : ℝ)..1,
          deriv counterexampleDetCurve t / counterexampleDetCurve t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3]
  have hI1 : ∫ t in (-1 : ℝ)..(-1 / 2),
      deriv counterexampleDetCurve t / counterexampleDetCurve t =
      Complex.log (counterexampleDetCurve (-1 / 2)) -
        Complex.log (counterexampleDetCurve (-1)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ Complex.log (counterexampleDetCurve t)) (fun t ht ↦ ?_) hint1
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ -1 / 2)] at ht
    rw [(hasDerivAt_counterexampleDetCurve t).deriv]
    exact (hasDerivAt_counterexampleDetCurve t).clog_real
      (counterexampleDetCurve_mem_slitPlane_left ht)
  have hI2 : ∫ t in (-1 / 2 : ℝ)..(1 / 2),
      deriv counterexampleDetCurve t / counterexampleDetCurve t =
      Complex.log (-counterexampleDetCurve (1 / 2)) -
        Complex.log (-counterexampleDetCurve (-1 / 2)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ Complex.log (-counterexampleDetCurve t)) (fun t ht ↦ ?_) hint2
    rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
    have hneg : HasDerivAt (fun x ↦ -counterexampleDetCurve x) (-counterexampleDetDeriv t) t :=
      (hasDerivAt_counterexampleDetCurve t).neg
    have hneg_deriv := hneg.clog_real (neg_counterexampleDetCurve_mem_slitPlane_mid ht)
    rwa [neg_div_neg_eq, ← (hasDerivAt_counterexampleDetCurve t).deriv] at hneg_deriv
  have hI3 : ∫ t in (1 / 2 : ℝ)..1,
      deriv counterexampleDetCurve t / counterexampleDetCurve t =
      Complex.log (counterexampleDetCurve 1) - Complex.log (counterexampleDetCurve (1 / 2)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ Complex.log (counterexampleDetCurve t)) (fun t ht ↦ ?_) hint3
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
    rw [(hasDerivAt_counterexampleDetCurve t).deriv]
    exact (hasDerivAt_counterexampleDetCurve t).clog_real
      (counterexampleDetCurve_mem_slitPlane_right ht)
  have hbd : counterexampleDetCurve 1 = counterexampleDetCurve (-1) := by
    simp [counterexampleDetCurve_apply]; norm_num
  have him_neg : (counterexampleDetCurve (-1 / 2)).im < 0 := by
    rw [counterexampleDetCurve_im]; norm_num
  have him_pos : 0 < (counterexampleDetCurve (1 / 2)).im := by
    rw [counterexampleDetCurve_im]; norm_num
  have harg1 := Complex.arg_neg_eq_arg_add_pi_of_im_neg him_neg
  have harg2 := Complex.arg_neg_eq_arg_sub_pi_of_im_pos him_pos
  rw [hsplit, hI1, hI2, hI3, hbd]
  simp only [Complex.add_im, Complex.sub_im, Complex.log_im, harg1, harg2]; ring

/-- The logarithmic winding integral of `counterexampleDetCurve` over `[-1, 1]` is nonzero. -/
theorem integral_deriv_div_counterexampleDetCurve_ne_zero :
    ∫ t in (-1 : ℝ)..1, deriv counterexampleDetCurve t / counterexampleDetCurve t ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  rw [integral_deriv_div_counterexampleDetCurve_im, Complex.zero_im] at him
  linarith [Real.pi_pos]

/-- Scaling `counterexampleDetCurve` by `(2 : ℂ) ^ k` preserves nonvanishing of the
logarithmic winding integral over `[-1, 1]`. -/
theorem integral_deriv_div_two_pow_mul_counterexampleDetCurve_ne_zero (k : ℕ) :
    ∫ t in (-1 : ℝ)..1,
      deriv (fun t ↦ (2 : ℂ) ^ k * counterexampleDetCurve t) t /
        ((2 : ℂ) ^ k * counterexampleDetCurve t) ≠ 0 := by
  have hc : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hcongr : ∀ t,
      deriv (fun t ↦ (2 : ℂ) ^ k * counterexampleDetCurve t) t /
        ((2 : ℂ) ^ k * counterexampleDetCurve t) =
      deriv counterexampleDetCurve t / counterexampleDetCurve t := by
    intro t
    have hd : HasDerivAt (fun u ↦ (2 : ℂ) ^ k * counterexampleDetCurve u)
        ((2 : ℂ) ^ k * deriv counterexampleDetCurve t) t :=
      (differentiableAt_counterexampleDetCurve t).hasDerivAt.const_mul ((2 : ℂ) ^ k)
    rw [hd.deriv, mul_div_mul_left _ _ hc]
  simp_rw [hcongr]
  exact integral_deriv_div_counterexampleDetCurve_ne_zero

end CounterexampleCurve

end Papers.arxiv_2412_10696
