module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Kuzma, Sushil Singla, "Non-linear
   classification of finite-dimensional simple $C^*$-algebras", arXiv:2407.21582,
   https://arxiv.org/abs/2407.21582. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Real.Basic
public import PaperLib.Analysis.Matrix.QuaternionicNorm
public import PaperLib.Analysis.NormedSpace.Orthogonality
public import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Analysis.InnerProductSpace.NumericalRange
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Matrix Orthogonality Machinery (Section 3)

This module formalizes the foundational matrix orthogonality results for finite-dimensional
simple $C^*$-algebras over `ℝ` and `ℂ` (`M_n(ℝ)` over `ℝ`, `M_n(ℂ)` over `ℂ`, `M_n(ℂ)` over `ℝ`,
and `M_n(ℍ)` over `ℝ`), proved under standard Lean axioms:

- Vector-action functionals `F_{u, v}` and their exact operator norms `‖F_{u, v}‖ = ‖u‖ * ‖v‖`.
- The isometric `⋆`-embedding `complexToRealBlockMatrix : M_n(ℂ) → M_{2n}(ℝ)` and the
  intertwining real-linear isometry `complexPiLpToRealEquiv`.
- Norm-attaining vector sets and subspaces `M_0(A)`, Lemma 3.1 (`M_0(A) = ker (A^* A - ‖A‖^2 I)`)
  for `ℝ`, `ℂ`, and `ℍ`, and the SVD characterization of `M_0(A)` over `ℍ`.
- Proposition 3.2 (Stampfli–Magajna–Bhatia–Šemrl characterization of Birkhoff–James
  orthogonality) across all four simple matrix $C^*$-algebra models.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21582

open Quaternion
open scoped ComplexConjugate InnerProductSpace Matrix

/-! ### Section 1: Vector action functionals `F_{u, v}` and their operator norms -/

section Functionals

section RCLike

open scoped Matrix.Norms.L2Operator

private theorem toEuclideanLin_ofLp_apply {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (B : Matrix m n 𝕜) (u : EuclideanSpace 𝕜 n) (i : m) :
    (Matrix.toEuclideanLin B u).ofLp i = (B *ᵥ u.ofLp) i := rfl

private theorem norm_toEuclideanLin_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (B : Matrix m n 𝕜) (u : EuclideanSpace 𝕜 n) :
    ‖Matrix.toEuclideanLin B u‖ ≤ ‖B‖ * ‖u‖ := by
  simpa [Matrix.l2_opNorm_def] using
    (Matrix.toEuclideanLin B).toContinuousLinearMap.le_opNorm u

private theorem toEuclideanLin_vecMulVec {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (v : EuclideanSpace 𝕜 m) (u : EuclideanSpace 𝕜 n) (x : EuclideanSpace 𝕜 n) :
    Matrix.toEuclideanLin (Matrix.vecMulVec v.ofLp (star u.ofLp)) x = ⟪u, x⟫_𝕜 • v := by
  ext i
  rw [toEuclideanLin_ofLp_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem norm_vecMulVec_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (v : EuclideanSpace 𝕜 m) (u : EuclideanSpace 𝕜 n) :
    ‖Matrix.vecMulVec v.ofLp (star u.ofLp)‖ ≤ ‖u‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    fun x ↦ ?_
  change ‖Matrix.toEuclideanLin (Matrix.vecMulVec v.ofLp (star u.ofLp)) x‖ ≤ ‖u‖ * ‖v‖ * ‖x‖
  rw [toEuclideanLin_vecMulVec, norm_smul]
  calc ‖⟪u, x⟫_𝕜‖ * ‖v‖ ≤ (‖u‖ * ‖x‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm u x) (norm_nonneg v)
    _ = ‖u‖ * ‖v‖ * ‖x‖ := by ring

/-- The `𝕜`-linear vector-action functional `F_{u, v}(B) = ⟪v, B u⟫_𝕜` on `M_n(𝕜)` equipped with
the `ℓ²` operator norm, for `𝕜 = ℝ` or `ℂ`. -/
def matrixFunctional {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (u v : EuclideanSpace 𝕜 n) : StrongDual 𝕜 (Matrix n n 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ ⟪v, Matrix.toEuclideanLin B u⟫_𝕜
      map_add' := fun B₁ B₂ ↦ by simp [map_add, inner_add_right]
      map_smul' := fun c B ↦ by simp [map_smul, inner_smul_right] }
    (‖u‖ * ‖v‖)
    (fun B ↦ by
      calc ‖⟪v, Matrix.toEuclideanLin B u⟫_𝕜‖
          ≤ ‖v‖ * ‖Matrix.toEuclideanLin B u‖ := norm_inner_le_norm v _
        _ ≤ ‖v‖ * (‖B‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le B u) (norm_nonneg v)
        _ = ‖u‖ * ‖v‖ * ‖B‖ := by ring)

theorem matrixFunctional_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (u v : EuclideanSpace 𝕜 n) :
    (matrixFunctional u v : Matrix n n 𝕜 → 𝕜) =
      fun B ↦ ⟪v, Matrix.toEuclideanLin B u⟫_𝕜 := by
  funext B
  exact LinearMap.mkContinuous_apply _ _ _ B

@[simp]
theorem matrixFunctional_apply {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (u v : EuclideanSpace 𝕜 n) (B : Matrix n n 𝕜) :
    matrixFunctional u v B = ⟪v, Matrix.toEuclideanLin B u⟫_𝕜 := by
  exact LinearMap.mkContinuous_apply _ _ _ B

/-- The operator norm of the `𝕜`-linear functional `F_{u, v}` equals `‖u‖ * ‖v‖`. -/
theorem norm_matrixFunctional {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (u v : EuclideanSpace 𝕜 n) :
    ‖matrixFunctional u v‖ = ‖u‖ * ‖v‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
      fun B ↦ ?_
    rw [matrixFunctional_apply]
    calc ‖⟪v, Matrix.toEuclideanLin B u⟫_𝕜‖
        ≤ ‖v‖ * ‖Matrix.toEuclideanLin B u‖ := norm_inner_le_norm v _
      _ ≤ ‖v‖ * (‖B‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le B u) (norm_nonneg v)
      _ = ‖u‖ * ‖v‖ * ‖B‖ := by ring
  · by_cases h : ‖u‖ * ‖v‖ = 0
    · rw [h]; exact norm_nonneg _
    · have hpos : 0 < ‖u‖ * ‖v‖ :=
        lt_of_le_of_ne (mul_nonneg (norm_nonneg u) (norm_nonneg v)) (Ne.symm h)
      let B : Matrix n n 𝕜 := Matrix.vecMulVec v.ofLp (star u.ofLp)
      have hB_norm : ‖B‖ ≤ ‖u‖ * ‖v‖ := norm_vecMulVec_le v u
      have hval : ‖matrixFunctional u v B‖ = (‖u‖ * ‖v‖) ^ 2 := by
        rw [matrixFunctional_apply, toEuclideanLin_vecMulVec, inner_smul_right,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, norm_pow,
          RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (norm_nonneg _)]
        ring
      have hle : (‖u‖ * ‖v‖) ^ 2 ≤ ‖matrixFunctional u v‖ * (‖u‖ * ‖v‖) := by
        calc (‖u‖ * ‖v‖) ^ 2 = ‖matrixFunctional u v B‖ := hval.symm
          _ ≤ ‖matrixFunctional u v‖ * ‖B‖ := (matrixFunctional u v).le_opNorm B
          _ ≤ ‖matrixFunctional u v‖ * (‖u‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left hB_norm (norm_nonneg _)
      nlinarith

/-- The `ℝ`-linear vector-action functional `F_{u, v}(B) = Re ⟪v, B u⟫_ℂ` on `M_n(ℂ)` viewed as
a real normed space under the `ℓ²` operator norm. -/
def complexMatrixRealFunctional {n : Type*} [Fintype n] [DecidableEq n]
    (u v : EuclideanSpace ℂ n) : StrongDual ℝ (Matrix n n ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ (⟪v, Matrix.toEuclideanLin B u⟫_ℂ).re
      map_add' := fun B₁ B₂ ↦ by simp [map_add, inner_add_right]
      map_smul' := fun r B ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hsmul : r • B = (r : ℂ) • B := (RCLike.real_smul_eq_coe_smul (K := ℂ) r B)
        rw [hsmul, map_smul, LinearMap.smul_apply, inner_smul_right, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }
    (‖u‖ * ‖v‖)
    (fun B ↦ by
      rw [Real.norm_eq_abs]
      calc |(⟪v, Matrix.toEuclideanLin B u⟫_ℂ).re|
          ≤ ‖⟪v, Matrix.toEuclideanLin B u⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖v‖ * ‖Matrix.toEuclideanLin B u‖ := norm_inner_le_norm v _
        _ ≤ ‖v‖ * (‖B‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le B u) (norm_nonneg v)
        _ = ‖u‖ * ‖v‖ * ‖B‖ := by ring)

theorem complexMatrixRealFunctional_def {n : Type*} [Fintype n] [DecidableEq n]
    (u v : EuclideanSpace ℂ n) :
    (complexMatrixRealFunctional u v : Matrix n n ℂ → ℝ) =
      fun B ↦ (⟪v, Matrix.toEuclideanLin B u⟫_ℂ).re := by
  funext B
  exact LinearMap.mkContinuous_apply _ _ _ B

@[simp]
theorem complexMatrixRealFunctional_apply {n : Type*} [Fintype n] [DecidableEq n]
    (u v : EuclideanSpace ℂ n) (B : Matrix n n ℂ) :
    complexMatrixRealFunctional u v B = (⟪v, Matrix.toEuclideanLin B u⟫_ℂ).re := by
  exact LinearMap.mkContinuous_apply _ _ _ B

/-- The operator norm of the `ℝ`-linear functional `B ↦ Re ⟪v, B u⟫_ℂ` on `M_n(ℂ)` equals
`‖u‖ * ‖v‖`. -/
theorem norm_complexMatrixRealFunctional {n : Type*} [Fintype n] [DecidableEq n]
    (u v : EuclideanSpace ℂ n) :
    ‖complexMatrixRealFunctional u v‖ = ‖u‖ * ‖v‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
      fun B ↦ ?_
    rw [complexMatrixRealFunctional_apply, Real.norm_eq_abs]
    calc |(⟪v, Matrix.toEuclideanLin B u⟫_ℂ).re|
        ≤ ‖⟪v, Matrix.toEuclideanLin B u⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖v‖ * ‖Matrix.toEuclideanLin B u‖ := norm_inner_le_norm v _
      _ ≤ ‖v‖ * (‖B‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le B u) (norm_nonneg v)
      _ = ‖u‖ * ‖v‖ * ‖B‖ := by ring
  · by_cases h : ‖u‖ * ‖v‖ = 0
    · rw [h]; exact norm_nonneg _
    · have hpos : 0 < ‖u‖ * ‖v‖ :=
        lt_of_le_of_ne (mul_nonneg (norm_nonneg u) (norm_nonneg v)) (Ne.symm h)
      let B : Matrix n n ℂ := Matrix.vecMulVec v.ofLp (star u.ofLp)
      have hB_norm : ‖B‖ ≤ ‖u‖ * ‖v‖ := norm_vecMulVec_le v u
      have hval : complexMatrixRealFunctional u v B = (‖u‖ * ‖v‖) ^ 2 := by
        rw [complexMatrixRealFunctional_apply, toEuclideanLin_vecMulVec, inner_smul_right,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
        simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
        ring
      have hle : (‖u‖ * ‖v‖) ^ 2 ≤ ‖complexMatrixRealFunctional u v‖ * (‖u‖ * ‖v‖) := by
        calc (‖u‖ * ‖v‖) ^ 2 = ‖complexMatrixRealFunctional u v B‖ := by
              rw [hval, Real.norm_of_nonneg (sq_nonneg _)]
          _ ≤ ‖complexMatrixRealFunctional u v‖ * ‖B‖ :=
              (complexMatrixRealFunctional u v).le_opNorm B
          _ ≤ ‖complexMatrixRealFunctional u v‖ * (‖u‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left hB_norm (norm_nonneg _)
      nlinarith

end RCLike

section Quat

open scoped Matrix.Norms.QuatL2Operator

private theorem norm_quat_star_dotProduct_le {n : Type*} [Fintype n]
    (u x : PiLp 2 fun _ : n ↦ ℍ[ℝ]) :
    ‖star u.ofLp ⬝ᵥ x.ofLp‖ ≤ ‖u‖ * ‖x‖ := by
  have h1 : ‖star u.ofLp ⬝ᵥ x.ofLp‖ ≤ ∑ j : n, ‖u j‖ * ‖x j‖ := by
    calc ‖∑ j : n, star (u.ofLp j) * x.ofLp j‖
        ≤ ∑ j : n, ‖star (u.ofLp j) * x.ofLp j‖ := norm_sum_le _ _
      _ = ∑ j : n, ‖u j‖ * ‖x j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_star]
  have h2 : ∑ j : n, ‖u j‖ * ‖x j‖ ≤
      Real.sqrt (∑ j : n, ‖u j‖ ^ 2) * Real.sqrt (∑ j : n, ‖x j‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j ↦ ‖u j‖) (fun j ↦ ‖x j‖)
  rw [← PiLp.norm_sq_eq_of_L2 _ u, ← PiLp.norm_sq_eq_of_L2 _ x,
    Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg x)] at h2
  exact h1.trans h2

private theorem quat_vecMulVec_mulVec {n : Type*} [Fintype n]
    (v u x : PiLp 2 fun _ : n ↦ ℍ[ℝ]) (i : n) :
    (Matrix.vecMulVec v.ofLp (star u.ofLp) *ᵥ x.ofLp) i =
      v.ofLp i * (star u.ofLp ⬝ᵥ x.ofLp) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc]

private theorem norm_quat_vecMulVec_le {n : Type*} [Fintype n] [DecidableEq n]
    (v u : PiLp 2 fun _ : n ↦ ℍ[ℝ]) :
    ‖Matrix.vecMulVec v.ofLp (star u.ofLp)‖ ≤ ‖u‖ * ‖v‖ := by
  rw [Matrix.quatL2OpNorm_le_iff _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  intro x hx
  set q : ℍ[ℝ] := star u.ofLp ⬝ᵥ x.ofLp
  have hnorm_sq : ‖WithLp.toLp 2 (Matrix.vecMulVec v.ofLp (star u.ofLp) *ᵥ x.ofLp)‖ ^ 2 =
      ‖v‖ ^ 2 * ‖q‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(Matrix.vecMulVec v.ofLp (star u.ofLp) *ᵥ x.ofLp) i‖ ^ 2 = ‖v i‖ ^ 2 * ‖q‖ ^ 2
    rw [quat_vecMulVec_mulVec, norm_mul, mul_pow]
  have hnorm : ‖WithLp.toLp 2 (Matrix.vecMulVec v.ofLp (star u.ofLp) *ᵥ x.ofLp)‖ =
      ‖v‖ * ‖q‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg v) (norm_nonneg q))).1 ?_
    rw [hnorm_sq, mul_pow]
  rw [hnorm]
  calc ‖v‖ * ‖q‖ ≤ ‖v‖ * (‖u‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_quat_star_dotProduct_le u x) (norm_nonneg v)
    _ = ‖u‖ * ‖v‖ := by rw [hx, mul_one, mul_comm]

/-- The `ℝ`-linear vector-action functional `F_{u, v}(B) = Re (v^* B u)` on `M_n(ℍ)` equipped
with the quaternionic `ℓ²` operator norm. -/
def quatMatrixRealFunctional {n : Type*} [Fintype n] [DecidableEq n]
    (u v : PiLp 2 fun _ : n ↦ ℍ[ℝ]) : StrongDual ℝ (Matrix n n ℍ[ℝ]) :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ (star v.ofLp ⬝ᵥ (B *ᵥ u.ofLp)).re
      map_add' := fun B₁ B₂ ↦ by
        rw [Matrix.add_mulVec, dotProduct_add, Quaternion.re_add]
      map_smul' := fun r B ↦ by
        have hsmul : (r • B) *ᵥ u.ofLp = r • (B *ᵥ u.ofLp) := by
          funext i
          simp [Matrix.mulVec, dotProduct, Finset.smul_sum]
        have hdot : star v.ofLp ⬝ᵥ (r • (B *ᵥ u.ofLp)) =
            r • (star v.ofLp ⬝ᵥ (B *ᵥ u.ofLp)) := by
          simp [dotProduct, Finset.smul_sum]
        rw [RingHom.id_apply, hsmul, hdot, Quaternion.re_smul, smul_eq_mul] }
    (‖u‖ * ‖v‖)
    (fun B ↦ by
      change ‖(star v.ofLp ⬝ᵥ (B *ᵥ u.ofLp)).re‖ ≤ ‖u‖ * ‖v‖ * ‖B‖
      have hinner : (star v.ofLp ⬝ᵥ (B *ᵥ u.ofLp)).re =
          ⟪v, WithLp.toLp 2 (B *ᵥ u.ofLp)⟫_ℝ :=
        Matrix.re_star_dotProduct_eq_inner v (WithLp.toLp 2 (B *ᵥ u.ofLp))
      rw [hinner]
      calc ‖⟪v, WithLp.toLp 2 (B *ᵥ u.ofLp)⟫_ℝ‖
          ≤ ‖v‖ * ‖WithLp.toLp 2 (B *ᵥ u.ofLp)‖ := norm_inner_le_norm v _
        _ ≤ ‖v‖ * (‖B‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left (Matrix.quatL2OpNorm_mulVec B u) (norm_nonneg v)
        _ = ‖u‖ * ‖v‖ * ‖B‖ := by ring)

theorem quatMatrixRealFunctional_def {n : Type*} [Fintype n] [DecidableEq n]
    (u v : PiLp 2 fun _ : n ↦ ℍ[ℝ]) :
    (quatMatrixRealFunctional u v : Matrix n n ℍ[ℝ] → ℝ) =
      fun B ↦ (star v.ofLp ⬝ᵥ (B *ᵥ u.ofLp)).re := by
  funext B
  exact LinearMap.mkContinuous_apply _ _ _ B

@[simp]
theorem quatMatrixRealFunctional_apply {n : Type*} [Fintype n] [DecidableEq n]
    (u v : PiLp 2 fun _ : n ↦ ℍ[ℝ]) (B : Matrix n n ℍ[ℝ]) :
    quatMatrixRealFunctional u v B = (star v.ofLp ⬝ᵥ (B *ᵥ u.ofLp)).re := by
  exact LinearMap.mkContinuous_apply _ _ _ B

theorem quatMatrixRealFunctional_eq_inner {n : Type*} [Fintype n] [DecidableEq n]
    (u v : PiLp 2 fun _ : n ↦ ℍ[ℝ]) (B : Matrix n n ℍ[ℝ]) :
    quatMatrixRealFunctional u v B = ⟪v, WithLp.toLp 2 (B *ᵥ u.ofLp)⟫_ℝ := by
  rw [quatMatrixRealFunctional_apply]
  exact Matrix.re_star_dotProduct_eq_inner v (WithLp.toLp 2 (B *ᵥ u.ofLp))

/-- The operator norm of the `ℝ`-linear functional `F_{u, v}(B) = Re (v^* B u)` on `M_n(ℍ)`
equals `‖u‖ * ‖v‖`. -/
theorem norm_quatMatrixRealFunctional {n : Type*} [Fintype n] [DecidableEq n]
    (u v : PiLp 2 fun _ : n ↦ ℍ[ℝ]) :
    ‖quatMatrixRealFunctional u v‖ = ‖u‖ * ‖v‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
      fun B ↦ ?_
    rw [quatMatrixRealFunctional_eq_inner]
    calc ‖⟪v, WithLp.toLp 2 (B *ᵥ u.ofLp)⟫_ℝ‖
        ≤ ‖v‖ * ‖WithLp.toLp 2 (B *ᵥ u.ofLp)‖ := norm_inner_le_norm v _
      _ ≤ ‖v‖ * (‖B‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (Matrix.quatL2OpNorm_mulVec B u) (norm_nonneg v)
      _ = ‖u‖ * ‖v‖ * ‖B‖ := by ring
  · by_cases h : ‖u‖ * ‖v‖ = 0
    · rw [h]; exact norm_nonneg _
    · have hpos : 0 < ‖u‖ * ‖v‖ :=
        lt_of_le_of_ne (mul_nonneg (norm_nonneg u) (norm_nonneg v)) (Ne.symm h)
      let B : Matrix n n ℍ[ℝ] := Matrix.vecMulVec v.ofLp (star u.ofLp)
      have hB_norm : ‖B‖ ≤ ‖u‖ * ‖v‖ := norm_quat_vecMulVec_le v u
      have huu : star u.ofLp ⬝ᵥ u.ofLp = ((‖u‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [dotProduct, Pi.star_apply]
        have hsum_coe : ∀ (s : Finset n) (f : n → ℝ),
            ((∑ i ∈ s, f i : ℝ) : ℍ[ℝ]) = ∑ i ∈ s, (f i : ℍ[ℝ]) := fun s f ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [ha, ih]
        rw [hsum_coe]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
      have hBu : WithLp.toLp 2 (B *ᵥ u.ofLp) = (‖u‖ ^ 2 : ℝ) • v := by
        refine PiLp.ext fun i ↦ ?_
        change (B *ᵥ u.ofLp) i = (‖u‖ ^ 2 : ℝ) • v.ofLp i
        rw [quat_vecMulVec_mulVec, huu, Quaternion.mul_coe_eq_smul]
      have hval : quatMatrixRealFunctional u v B = (‖u‖ * ‖v‖) ^ 2 := by
        rw [quatMatrixRealFunctional_eq_inner, hBu, inner_smul_right,
          real_inner_self_eq_norm_sq]
        ring
      have hle : (‖u‖ * ‖v‖) ^ 2 ≤ ‖quatMatrixRealFunctional u v‖ * (‖u‖ * ‖v‖) := by
        calc (‖u‖ * ‖v‖) ^ 2 = ‖quatMatrixRealFunctional u v B‖ := by
              rw [hval, Real.norm_of_nonneg (sq_nonneg _)]
          _ ≤ ‖quatMatrixRealFunctional u v‖ * ‖B‖ :=
              (quatMatrixRealFunctional u v).le_opNorm B
          _ ≤ ‖quatMatrixRealFunctional u v‖ * (‖u‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left hB_norm (norm_nonneg _)
      nlinarith

end Quat

end Functionals

/-! ### Section 2: Real block embedding `M_n(ℂ) → M_{2n}(ℝ)` -/

section RealBlockEmbedding

open scoped Matrix.Norms.L2Operator

/-- The standard `2 × 2` real matrix representation `a + bi ↦ [[a, -b], [b, a]]` of a complex
number, forming a `⋆`-algebra embedding `ℂ →⋆ₐ[ℝ] M_2(ℝ)`. -/
def complexToRealMatrix (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![z.re, -z.im; z.im, z.re]

theorem complexToRealMatrix_def (z : ℂ) :
    complexToRealMatrix z = !![z.re, -z.im; z.im, z.re] := by
  simp only [complexToRealMatrix]

@[simp]
theorem complexToRealMatrix_apply_00 (z : ℂ) : complexToRealMatrix z 0 0 = z.re := by
  simp [complexToRealMatrix]

@[simp]
theorem complexToRealMatrix_apply_01 (z : ℂ) : complexToRealMatrix z 0 1 = -z.im := by
  simp [complexToRealMatrix]

@[simp]
theorem complexToRealMatrix_apply_10 (z : ℂ) : complexToRealMatrix z 1 0 = z.im := by
  simp [complexToRealMatrix]

@[simp]
theorem complexToRealMatrix_apply_11 (z : ℂ) : complexToRealMatrix z 1 1 = z.re := by
  simp [complexToRealMatrix]

private theorem complexToRealMatrix_mul (z w : ℂ) :
    complexToRealMatrix (z * w) = complexToRealMatrix z * complexToRealMatrix w := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [complexToRealMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem complexToRealMatrix_star (z : ℂ) :
    complexToRealMatrix (star z) = (complexToRealMatrix z)ᴴ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [complexToRealMatrix]

/-- Block-matrix embedding `M_{m × n}(ℂ) → M_{(m × Fin 2) × (n × Fin 2)}(ℝ)` replacing each entry
`a + bi` with `[[a, -b], [b, a]]`. -/
def complexToRealBlockMatrix {m n : Type*} (A : Matrix m n ℂ) :
    Matrix (m × Fin 2) (n × Fin 2) ℝ :=
  Matrix.of fun ia jb ↦ complexToRealMatrix (A ia.1 jb.1) ia.2 jb.2

theorem complexToRealBlockMatrix_def {m n : Type*} (A : Matrix m n ℂ) :
    complexToRealBlockMatrix A =
      Matrix.of fun ia jb ↦ complexToRealMatrix (A ia.1 jb.1) ia.2 jb.2 := by
  simp only [complexToRealBlockMatrix]

@[simp]
theorem complexToRealBlockMatrix_apply {m n : Type*} (A : Matrix m n ℂ)
    (ia : m × Fin 2) (jb : n × Fin 2) :
    complexToRealBlockMatrix A ia jb = complexToRealMatrix (A ia.1 jb.1) ia.2 jb.2 := by
  simp [complexToRealBlockMatrix]

@[simp]
theorem complexToRealBlockMatrix_zero {m n : Type*} :
    complexToRealBlockMatrix (0 : Matrix m n ℂ) = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> simp [complexToRealBlockMatrix]

@[simp]
theorem complexToRealBlockMatrix_one {n : Type*} [DecidableEq n] :
    complexToRealBlockMatrix (1 : Matrix n n ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst h
    fin_cases a <;> fin_cases b <;> simp [complexToRealBlockMatrix]
  · fin_cases a <;> fin_cases b <;> simp [complexToRealBlockMatrix, h]

@[simp]
theorem complexToRealBlockMatrix_add {m n : Type*} (A B : Matrix m n ℂ) :
    complexToRealBlockMatrix (A + B) =
      complexToRealBlockMatrix A + complexToRealBlockMatrix B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> simp [complexToRealBlockMatrix] ; ring

@[simp]
theorem complexToRealBlockMatrix_sub {m n : Type*} (A B : Matrix m n ℂ) :
    complexToRealBlockMatrix (A - B) =
      complexToRealBlockMatrix A - complexToRealBlockMatrix B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> simp [complexToRealBlockMatrix] ; ring

@[simp]
theorem complexToRealBlockMatrix_neg {m n : Type*} (A : Matrix m n ℂ) :
    complexToRealBlockMatrix (-A) = -complexToRealBlockMatrix A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> simp [complexToRealBlockMatrix]

@[simp]
theorem complexToRealBlockMatrix_smul_real {m n : Type*} (r : ℝ) (A : Matrix m n ℂ) :
    complexToRealBlockMatrix (r • A) = r • complexToRealBlockMatrix A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> simp [complexToRealBlockMatrix]

@[simp]
theorem complexToRealBlockMatrix_mul {m n l : Type*} [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n l ℂ) :
    complexToRealBlockMatrix (A * B) =
      complexToRealBlockMatrix A * complexToRealBlockMatrix B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [complexToRealBlockMatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum : complexToRealMatrix (∑ k : n, A i k * B k j) a b =
      ∑ k : n, complexToRealMatrix (A i k * B k j) a b := by
    fin_cases a <;> fin_cases b
    · simp [Complex.re_sum]
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, complexToRealMatrix_apply_01,
        Complex.im_sum, ← Finset.sum_neg_distrib]
    · simp [Complex.im_sum]
    · simp [Complex.re_sum]
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [complexToRealMatrix_mul, Matrix.mul_apply]

@[simp]
theorem complexToRealBlockMatrix_conjTranspose {m n : Type*} (A : Matrix m n ℂ) :
    complexToRealBlockMatrix Aᴴ = (complexToRealBlockMatrix A)ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [complexToRealBlockMatrix_apply, Matrix.conjTranspose_apply,
    complexToRealMatrix_star, star_trivial]

theorem complexToRealBlockMatrix_injective {m n : Type*} :
    Function.Injective (complexToRealBlockMatrix (m := m) (n := n)) := by
  intro A B h
  ext i j
  have h00 := congrArg (fun M : Matrix (m × Fin 2) (n × Fin 2) ℝ ↦ M (i, 0) (j, 0)) h
  have h10 := congrArg (fun M : Matrix (m × Fin 2) (n × Fin 2) ℝ ↦ M (i, 1) (j, 0)) h
  exact Complex.ext (by simpa using h00) (by simpa using h10)

/-- Real-linear isometry identifying `ℂ` with `EuclideanSpace ℝ (Fin 2)` via `z ↦ (Re z, Im z)`. -/
def complexToRealEquiv : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[z.re, z.im]
  invFun v := ⟨v 0, v 1⟩
  left_inv z := Complex.ext rfl rfl
  right_inv v := by ext a; fin_cases a <;> rfl
  map_add' z w := by ext a; fin_cases a <;> simp
  map_smul' r z := by ext a; fin_cases a <;> simp
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp [sq]

@[simp]
theorem complexToRealEquiv_apply (z : ℂ) :
    complexToRealEquiv z = !₂[z.re, z.im] := by
  simp only [complexToRealEquiv]
  rfl

@[simp]
theorem complexToRealEquiv_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    complexToRealEquiv.symm v = ⟨v 0, v 1⟩ := by
  simp only [complexToRealEquiv]
  rfl

/-- Real-linear isometry identifying `EuclideanSpace ℂ n` with
`EuclideanSpace ℝ (n × Fin 2)`. -/
def complexPiLpToRealEquiv (n : Type*) [Fintype n] :
    EuclideanSpace ℂ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (n × Fin 2) where
  toFun x := WithLp.toLp 2 fun p : n × Fin 2 ↦ (complexToRealEquiv (x p.1)).ofLp p.2
  invFun y := WithLp.toLp 2 fun i : n ↦
    complexToRealEquiv.symm (WithLp.toLp 2 fun a : Fin 2 ↦ y (i, a))
  left_inv x := PiLp.ext fun i ↦ complexToRealEquiv.symm_apply_apply (x i)
  right_inv y := PiLp.ext fun ⟨i, a⟩ ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v a)
    (complexToRealEquiv.apply_symm_apply (WithLp.toLp 2 fun b ↦ y (i, b)))
  map_add' x y := PiLp.ext fun ⟨i, a⟩ ↦ by
    change (complexToRealEquiv (x i + y i)).ofLp a =
      (complexToRealEquiv (x i)).ofLp a + (complexToRealEquiv (y i)).ofLp a
    rw [map_add]; rfl
  map_smul' r x := PiLp.ext fun ⟨i, a⟩ ↦ by
    change (complexToRealEquiv (r • x i)).ofLp a = r • (complexToRealEquiv (x i)).ofLp a
    rw [map_smul]; rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ∑ a : Fin 2, ‖(complexToRealEquiv (x i)).ofLp a‖ ^ 2 = ‖x i‖ ^ 2
    rw [← PiLp.norm_sq_eq_of_L2 _ (complexToRealEquiv (x i)), complexToRealEquiv.norm_map]

@[simp]
theorem complexPiLpToRealEquiv_apply {n : Type*} [Fintype n]
    (x : EuclideanSpace ℂ n) (p : n × Fin 2) :
    complexPiLpToRealEquiv n x p = complexToRealEquiv (x p.1) p.2 := by
  simp only [complexPiLpToRealEquiv]
  rfl

@[simp]
theorem complexPiLpToRealEquiv_symm_apply {n : Type*} [Fintype n]
    (y : EuclideanSpace ℝ (n × Fin 2)) (i : n) :
    (complexPiLpToRealEquiv n).symm y i =
      complexToRealEquiv.symm (WithLp.toLp 2 fun a : Fin 2 ↦ y (i, a)) := by
  simp only [complexPiLpToRealEquiv]
  rfl

/-- `complexPiLpToRealEquiv` identifies the real inner product on `ℝ^{n × 2}` with the real part
of the complex inner product on `ℂ^n`. -/
theorem inner_complexPiLpToRealEquiv {n : Type*} [Fintype n]
    (x y : EuclideanSpace ℂ n) :
    ⟪complexPiLpToRealEquiv n x, complexPiLpToRealEquiv n y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp [RCLike.inner_apply, complexPiLpToRealEquiv_apply, complexToRealEquiv_apply,
    Complex.mul_re]

/-- `complexToRealBlockMatrix A` intertwines `Matrix.toEuclideanLin A` via
`complexPiLpToRealEquiv`. -/
theorem complexToRealBlockMatrix_toEuclideanLin {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin (complexToRealBlockMatrix A) (complexPiLpToRealEquiv n x) =
      complexPiLpToRealEquiv m (Matrix.toEuclideanLin A x) := by
  ext ⟨i, a⟩
  rw [toEuclideanLin_ofLp_apply, complexPiLpToRealEquiv_apply, toEuclideanLin_ofLp_apply]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, complexToRealBlockMatrix_apply,
    complexPiLpToRealEquiv_apply, complexToRealEquiv_apply]
  fin_cases a
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Complex.re_sum, Fin.sum_univ_two,
      complexToRealMatrix_apply_00, complexToRealMatrix_apply_01, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, neg_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.mul_re]; ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.im_sum, Fin.sum_univ_two, complexToRealMatrix_apply_10,
      complexToRealMatrix_apply_11, Matrix.cons_val_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.mul_im]; ring

/-- The real block embedding `M_{m × n}(ℂ) → M_{(m × Fin 2) × (n × Fin 2)}(ℝ)` preserves the `ℓ²`
operator norm. -/
theorem norm_complexToRealBlockMatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    ‖complexToRealBlockMatrix A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun y ↦ ?_
    set x := (complexPiLpToRealEquiv n).symm y
    have hy : y = complexPiLpToRealEquiv n x := ((complexPiLpToRealEquiv n).apply_symm_apply y).symm
    change ‖Matrix.toEuclideanLin (complexToRealBlockMatrix A) y‖ ≤ ‖A‖ * ‖y‖
    rw [hy, complexToRealBlockMatrix_toEuclideanLin, (complexPiLpToRealEquiv m).norm_map,
      (complexPiLpToRealEquiv n).norm_map]
    exact norm_toEuclideanLin_le A x
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (complexToRealBlockMatrix A))
      fun x ↦ ?_
    change ‖Matrix.toEuclideanLin A x‖ ≤ ‖complexToRealBlockMatrix A‖ * ‖x‖
    rw [← (complexPiLpToRealEquiv m).norm_map, ← complexToRealBlockMatrix_toEuclideanLin,
      ← (complexPiLpToRealEquiv n).norm_map x]
    exact norm_toEuclideanLin_le (complexToRealBlockMatrix A) (complexPiLpToRealEquiv n x)

/-- Real Birkhoff–James orthogonality in `M_n(ℂ)` is equivalent to real Birkhoff–James
orthogonality of the embedded matrices in `M_{2n}(ℝ)`. -/
theorem isBirkhoffOrthogonal_real_iff_complexToRealBlockMatrix {n : Type*} [Fintype n]
    [DecidableEq n] (A B : Matrix n n ℂ) :
    NormedSpace.IsBirkhoffOrthogonal ℝ A B ↔
      NormedSpace.IsBirkhoffOrthogonal ℝ
        (complexToRealBlockMatrix A) (complexToRealBlockMatrix B) := by
  simp only [NormedSpace.isBirkhoffOrthogonal_def]
  refine forall_congr' fun c ↦ ?_
  rw [← complexToRealBlockMatrix_smul_real, ← complexToRealBlockMatrix_add,
    norm_complexToRealBlockMatrix, norm_complexToRealBlockMatrix]

/-- Real Birkhoff–James orthogonality in `M_n(ℍ)` is equivalent to real Birkhoff–James
orthogonality of the complexified block matrices in `M_{2n}(ℂ)`. -/
theorem isBirkhoffOrthogonal_real_iff_toComplexBlockMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℍ[ℝ]) :
    (open scoped Matrix.Norms.QuatL2Operator in NormedSpace.IsBirkhoffOrthogonal ℝ A B) ↔
      NormedSpace.IsBirkhoffOrthogonal ℝ
        (Matrix.toComplexBlockMatrix A) (Matrix.toComplexBlockMatrix B) := by
  open scoped Matrix.Norms.QuatL2Operator in
  simp only [NormedSpace.isBirkhoffOrthogonal_def]
  refine forall_congr' fun c ↦ ?_
  open scoped Matrix.Norms.QuatL2Operator in
  rw [Matrix.quatL2OpNorm_eq_toComplexBlockMatrix A,
    Matrix.quatL2OpNorm_eq_toComplexBlockMatrix (A + c • B),
    Matrix.toComplexBlockMatrix_add, Matrix.toComplexBlockMatrix_smul_real]

end RealBlockEmbedding

/-! ### Section 3: Norm-attaining sets `M_0(A)` and Lemma 3.1 -/

section NormAttaining

section RCLike

open scoped Matrix.Norms.L2Operator

/-- The set `M_0(A) = {u ∈ 𝕜^n | ‖A u‖ = ‖A‖ * ‖u‖}` of norm-attaining vectors of a square
matrix `A ∈ M_n(𝕜)` (`𝕜 = ℝ` or `ℂ`). -/
def normAttainingSet {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : Set (EuclideanSpace 𝕜 n) :=
  {u | ‖Matrix.toEuclideanLin A u‖ = ‖A‖ * ‖u‖}

theorem normAttainingSet_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) :
    normAttainingSet A = {u | ‖Matrix.toEuclideanLin A u‖ = ‖A‖ * ‖u‖} := by
  simp only [normAttainingSet]

@[simp]
theorem mem_normAttainingSet_iff {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} {u : EuclideanSpace 𝕜 n} :
    u ∈ normAttainingSet A ↔ ‖Matrix.toEuclideanLin A u‖ = ‖A‖ * ‖u‖ := by
  simp only [normAttainingSet, Set.mem_ofPred_eq]

private theorem toEuclideanLin_one_apply {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (x : EuclideanSpace 𝕜 n) :
    Matrix.toEuclideanLin (1 : Matrix n n 𝕜) x = x := by
  ext i
  rw [toEuclideanLin_ofLp_apply, Matrix.one_mulVec]

private theorem inner_toEuclideanLin_conjTranspose_mul {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (A B : Matrix n n 𝕜) (x y : EuclideanSpace 𝕜 n) :
    ⟪x, Matrix.toEuclideanLin (Aᴴ * B) y⟫_𝕜 =
      ⟪Matrix.toEuclideanLin A x, Matrix.toEuclideanLin B y⟫_𝕜 := by
  let T : Matrix n n 𝕜 ≃⋆ₐ[𝕜] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
    Matrix.toEuclideanCLM
  have h1 : Matrix.toEuclideanLin (Aᴴ * B) y = T Aᴴ (T B y) := by
    change T (Aᴴ * B) y = _
    rw [map_mul]
    rfl
  rw [h1, show T Aᴴ = (T A).adjoint by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]; rfl]
  exact ContinuousLinearMap.adjoint_inner_right (T A) x (T B y)

/-- **Lemma 3.1** (`𝕜 = ℝ` or `ℂ`): the norm-attaining set `M_0(A)` equals the kernel of
`A^* A - ‖A‖^2 I`. -/
theorem lemma_3_1_rclike {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) :
    normAttainingSet A =
      LinearMap.ker
        (Matrix.toEuclideanLin
          (Aᴴ * A - ((‖A‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix n n 𝕜))) := by
  let P : Matrix n n 𝕜 := ((‖A‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) - Aᴴ * A
  have hP_re : ∀ x : EuclideanSpace 𝕜 n,
      RCLike.re ⟪x, Matrix.toEuclideanLin P x⟫_𝕜 =
        ‖A‖ ^ 2 * ‖x‖ ^ 2 - ‖Matrix.toEuclideanLin A x‖ ^ 2 := by
    intro x
    have hPx : Matrix.toEuclideanLin P x =
        ((‖A‖ ^ 2 : ℝ) : 𝕜) • x - Matrix.toEuclideanLin (Aᴴ * A) x := by
      simp [P, map_sub, map_smul]
    rw [hPx, inner_sub_right, inner_smul_right, inner_toEuclideanLin_conjTranspose_mul,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, map_sub,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
      RCLike.ofReal_re, RCLike.ofReal_re]
  have hP_nonneg : ∀ x : EuclideanSpace 𝕜 n, 0 ≤ RCLike.re ⟪x, Matrix.toEuclideanLin P x⟫_𝕜 := by
    intro x
    rw [hP_re]
    have hle := norm_toEuclideanLin_le A x
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [mul_pow] at hsq
    linarith
  have hP_symm : ∀ x y : EuclideanSpace 𝕜 n,
      RCLike.re ⟪x, Matrix.toEuclideanLin P y⟫_𝕜 =
        RCLike.re ⟪Matrix.toEuclideanLin P x, y⟫_𝕜 := by
    intro x y
    have hP_herm : Pᴴ = P := by
      simp [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
    have hinner : ⟪x, Matrix.toEuclideanLin P y⟫_𝕜 = ⟪Matrix.toEuclideanLin P x, y⟫_𝕜 := by
      calc ⟪x, Matrix.toEuclideanLin P y⟫_𝕜
          = ⟪x, Matrix.toEuclideanLin (Pᴴ * 1) y⟫_𝕜 := by rw [hP_herm, Matrix.mul_one]
        _ = ⟪Matrix.toEuclideanLin P x, Matrix.toEuclideanLin 1 y⟫_𝕜 :=
            inner_toEuclideanLin_conjTranspose_mul P 1 x y
        _ = ⟪Matrix.toEuclideanLin P x, y⟫_𝕜 := by rw [toEuclideanLin_one_apply]
    rw [hinner]
  ext u
  simp only [mem_normAttainingSet_iff, SetLike.mem_coe, LinearMap.mem_ker]
  have hneg : Matrix.toEuclideanLin (Aᴴ * A - ((‖A‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix n n 𝕜)) u =
      -Matrix.toEuclideanLin P u := by
    have : Aᴴ * A - ((‖A‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) = -P := by simp [P]
    rw [this, map_neg, LinearMap.neg_apply]
  rw [hneg, neg_eq_zero]
  constructor
  · intro hu
    have hu0 : RCLike.re ⟪u, Matrix.toEuclideanLin P u⟫_𝕜 = 0 := by
      rw [hP_re, hu, mul_pow, sub_self]
    set v : EuclideanSpace 𝕜 n := Matrix.toEuclideanLin P u
    set a : ℝ := RCLike.re ⟪v, Matrix.toEuclideanLin P v⟫_𝕜
    have ha : 0 ≤ a := hP_nonneg v
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * ‖v‖ ^ 2 + t ^ 2 * a := by
      intro t
      have h0 := hP_nonneg (u + (t : 𝕜) • v)
      have hexp : RCLike.re ⟪u + (t : 𝕜) • v, Matrix.toEuclideanLin P (u + (t : 𝕜) • v)⟫_𝕜 =
          RCLike.re ⟪u, Matrix.toEuclideanLin P u⟫_𝕜 +
          2 * t * RCLike.re ⟪v, Matrix.toEuclideanLin P u⟫_𝕜 +
          t ^ 2 * RCLike.re ⟪v, Matrix.toEuclideanLin P v⟫_𝕜 := by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
        simp only [RCLike.conj_ofReal, map_add, RCLike.re_ofReal_mul]
        have hcross : RCLike.re ⟪u, Matrix.toEuclideanLin P v⟫_𝕜 =
            RCLike.re ⟪v, Matrix.toEuclideanLin P u⟫_𝕜 := by
          rw [hP_symm u v, ← RCLike.conj_re, inner_conj_symm]
        rw [hcross]
        ring
      have hvv : RCLike.re ⟪v, Matrix.toEuclideanLin P u⟫_𝕜 = ‖v‖ ^ 2 := by
        change RCLike.re ⟪v, v⟫_𝕜 = ‖v‖ ^ 2
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      rw [hexp, hu0, hvv, zero_add] at h0
      exact h0
    have ht := hquad (-(‖v‖ ^ 2) / (a + 1))
    have hden : 0 < a + 1 := by linarith
    have hmul : 0 ≤ (2 * (-(‖v‖ ^ 2) / (a + 1)) * ‖v‖ ^ 2 +
        (-(‖v‖ ^ 2) / (a + 1)) ^ 2 * a) * (a + 1) ^ 2 :=
      mul_nonneg ht (sq_nonneg _)
    have hsimp : (2 * (-(‖v‖ ^ 2) / (a + 1)) * ‖v‖ ^ 2 +
        (-(‖v‖ ^ 2) / (a + 1)) ^ 2 * a) * (a + 1) ^ 2 = -(‖v‖ ^ 2) ^ 2 * (a + 2) := by
      field_simp [ne_of_gt hden]
      ring
    rw [hsimp] at hmul
    have hv_sq : ‖v‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖v‖ ^ 2)]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv_sq)
  · intro hPu
    have h0 : ‖A‖ ^ 2 * ‖u‖ ^ 2 - ‖Matrix.toEuclideanLin A u‖ ^ 2 = 0 := by
      rw [← hP_re u, hPu, inner_zero_right, map_zero]
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg u))).1 ?_
    rw [mul_pow]
    linarith

/-- The norm-attaining vectors `M_0(A)` form a `𝕜`-submodule of `EuclideanSpace 𝕜 n`. -/
def normAttainingSubmodule {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : Submodule 𝕜 (EuclideanSpace 𝕜 n) where
  carrier := normAttainingSet A
  zero_mem' := by simp [normAttainingSet]
  add_mem' {x y} hx hy := by
    rw [lemma_3_1_rclike] at hx hy ⊢
    exact Submodule.add_mem _ hx hy
  smul_mem' c {x} hx := by
    rw [lemma_3_1_rclike] at hx ⊢
    exact Submodule.smul_mem _ c hx

@[simp]
theorem coe_normAttainingSubmodule {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) :
    (normAttainingSubmodule A : Set (EuclideanSpace 𝕜 n)) = normAttainingSet A := by rfl

@[simp]
theorem mem_normAttainingSubmodule_iff {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} {u : EuclideanSpace 𝕜 n} :
    u ∈ normAttainingSubmodule A ↔ ‖Matrix.toEuclideanLin A u‖ = ‖A‖ * ‖u‖ := by
  simp only [← SetLike.mem_coe, coe_normAttainingSubmodule, mem_normAttainingSet_iff]

end RCLike

section Quat

open scoped Matrix.Norms.QuatL2Operator

/-- The set `M_0(A) = {u ∈ ℍ^n | ‖A u‖ = ‖A‖ * ‖u‖}` of norm-attaining vectors of a square
quaternionic matrix `A ∈ M_n(ℍ)`. -/
def quatNormAttainingSet {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) : Set (PiLp 2 fun _ : n ↦ ℍ[ℝ]) :=
  {u | ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ = ‖A‖ * ‖u‖}

theorem quatNormAttainingSet_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) :
    quatNormAttainingSet A = {u | ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ = ‖A‖ * ‖u‖} := by
  simp only [quatNormAttainingSet]

@[simp]
theorem mem_quatNormAttainingSet_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} {u : PiLp 2 fun _ : n ↦ ℍ[ℝ]} :
    u ∈ quatNormAttainingSet A ↔ ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ = ‖A‖ * ‖u‖ := by
  simp only [quatNormAttainingSet, Set.mem_ofPred_eq]

/-- `u ∈ M_0(A)` for `A ∈ M_n(ℍ)` if and only if its complexification lies in
`M_0(toComplexBlockMatrix A)`. -/
theorem mem_quatNormAttainingSet_iff_complex {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (u : PiLp 2 fun _ : n ↦ ℍ[ℝ]) :
    u ∈ quatNormAttainingSet A ↔
      Matrix.quatPiLpToComplexEquiv n u ∈ normAttainingSet (Matrix.toComplexBlockMatrix A) := by
  open scoped Matrix.Norms.L2Operator in
  rw [mem_quatNormAttainingSet_iff, mem_normAttainingSet_iff,
    Matrix.quatL2OpNorm_eq_toComplexBlockMatrix A,
    (Matrix.quatPiLpToComplexEquiv n).norm_map u]
  have hmul : Matrix.toEuclideanLin (Matrix.toComplexBlockMatrix A)
      (Matrix.quatPiLpToComplexEquiv n u) =
      Matrix.quatPiLpToComplexEquiv n (WithLp.toLp 2 (A *ᵥ u.ofLp)) := by
    ext p
    exact congrArg (fun f : n × Fin 2 → ℂ ↦ f p) (Matrix.toComplexBlockMatrix_mulVec A u)
  rw [hmul, (Matrix.quatPiLpToComplexEquiv n).norm_map]

/-- **Lemma 3.1** (`ℍ[ℝ]`): a vector `u ∈ ℍ^n` lies in `M_0(A)` if and only if
`(A^* A - ‖A‖^2 I) u = 0`. -/
theorem lemma_3_1_quat {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (u : PiLp 2 fun _ : n ↦ ℍ[ℝ]) :
    u ∈ quatNormAttainingSet A ↔
      (Aᴴ * A - ((‖A‖ ^ 2 : ℝ) : ℍ[ℝ]) • (1 : Matrix n n ℍ[ℝ])) *ᵥ u.ofLp = 0 := by
  open scoped Matrix.Norms.L2Operator in
  have hiff : u ∈ quatNormAttainingSet A ↔
      Matrix.toEuclideanLin
        ((Matrix.toComplexBlockMatrix A)ᴴ * Matrix.toComplexBlockMatrix A -
          ((‖Matrix.toComplexBlockMatrix A‖ ^ 2 : ℝ) : ℂ) •
            (1 : Matrix (n × Fin 2) (n × Fin 2) ℂ))
        (Matrix.quatPiLpToComplexEquiv n u) = 0 := by
    rw [mem_quatNormAttainingSet_iff_complex, lemma_3_1_rclike]
    rfl
  rw [hiff]
  let M : Matrix n n ℍ[ℝ] := Aᴴ * A - ((‖A‖ ^ 2 : ℝ) : ℍ[ℝ]) • (1 : Matrix n n ℍ[ℝ])
  have hsmul : ∀ (r : ℝ), ((r : ℍ[ℝ]) • (1 : Matrix n n ℍ[ℝ])) =
      r • (1 : Matrix n n ℍ[ℝ]) := fun r ↦ by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp [Algebra.smul_def]
  have hM_eq : M = Aᴴ * A - (‖A‖ ^ 2 : ℝ) • (1 : Matrix n n ℍ[ℝ]) := by
    simp only [M, hsmul]
  have hnorm : ‖A‖ = open scoped Matrix.Norms.L2Operator in ‖Matrix.toComplexBlockMatrix A‖ :=
    Matrix.quatL2OpNorm_eq_toComplexBlockMatrix A
  open scoped Matrix.Norms.L2Operator in
  have hM : Matrix.toComplexBlockMatrix M =
      (Matrix.toComplexBlockMatrix A)ᴴ * Matrix.toComplexBlockMatrix A -
        ((‖Matrix.toComplexBlockMatrix A‖ ^ 2 : ℝ) : ℂ) •
          (1 : Matrix (n × Fin 2) (n × Fin 2) ℂ) := by
    rw [hM_eq, hnorm, Matrix.toComplexBlockMatrix_sub, Matrix.toComplexBlockMatrix_mul,
      Matrix.toComplexBlockMatrix_conjTranspose, Matrix.toComplexBlockMatrix_smul_real,
      Matrix.toComplexBlockMatrix_one]
    ext p q
    simp [Complex.real_smul]
  open scoped Matrix.Norms.L2Operator in
  rw [← hM]
  open scoped Matrix.Norms.L2Operator in
  have hmul : Matrix.toEuclideanLin (Matrix.toComplexBlockMatrix M)
      (Matrix.quatPiLpToComplexEquiv n u) =
      Matrix.quatPiLpToComplexEquiv n (WithLp.toLp 2 (M *ᵥ u.ofLp)) := by
    ext p
    exact congrArg (fun f : n × Fin 2 → ℂ ↦ f p) (Matrix.toComplexBlockMatrix_mulVec M u)
  rw [hmul, LinearIsometryEquiv.map_eq_zero_iff]
  constructor
  · intro h
    funext i
    exact congrArg (fun v : PiLp 2 fun _ : n ↦ ℍ[ℝ] ↦ v i) h
  · intro h
    refine PiLp.ext fun i ↦ ?_
    exact congrArg (fun f : n → ℍ[ℝ] ↦ f i) h

/-- `M_0(A)` for `A ∈ M_n(ℍ)` is closed under right `ℍ`-scalar multiplication `u ↦ u q`. -/
theorem quatNormAttainingSet_mul_right {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) {u : PiLp 2 fun _ : n ↦ ℍ[ℝ]} (hu : u ∈ quatNormAttainingSet A)
    (q : ℍ[ℝ]) :
    WithLp.toLp 2 (fun i ↦ u i * q) ∈ quatNormAttainingSet A := by
  rw [lemma_3_1_quat] at hu ⊢
  funext i
  change ∑ j : n, (Aᴴ * A - ((‖A‖ ^ 2 : ℝ) : ℍ[ℝ]) • (1 : Matrix n n ℍ[ℝ])) i j *
      (u.ofLp j * q) = 0
  have hsum : (∑ j : n, (Aᴴ * A - ((‖A‖ ^ 2 : ℝ) : ℍ[ℝ]) • (1 : Matrix n n ℍ[ℝ])) i j *
      (u.ofLp j * q)) =
      ((Aᴴ * A - ((‖A‖ ^ 2 : ℝ) : ℍ[ℝ]) • (1 : Matrix n n ℍ[ℝ])) *ᵥ u.ofLp) i * q := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [hsum, hu, Pi.zero_apply, zero_mul]

/-- The norm-attaining set `M_0(A)` of `A ∈ M_n(ℍ)` as a real submodule of `ℍ^n`. -/
def quatNormAttainingSubmodule {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) : Submodule ℝ (PiLp 2 fun _ : n ↦ ℍ[ℝ]) where
  carrier := quatNormAttainingSet A
  zero_mem' := by simp [quatNormAttainingSet]
  add_mem' {x y} hx hy := by
    rw [lemma_3_1_quat] at hx hy ⊢
    change _ *ᵥ (x.ofLp + y.ofLp) = 0
    rw [Matrix.mulVec_add, hx, hy, add_zero]
  smul_mem' r {x} hx := by
    rw [lemma_3_1_quat] at hx ⊢
    change _ *ᵥ (r • x.ofLp) = 0
    have hsmul : ∀ (M : Matrix n n ℍ[ℝ]), M *ᵥ (r • x.ofLp) = r • (M *ᵥ x.ofLp) := fun M ↦ by
      funext i
      simp [Matrix.mulVec, dotProduct, Finset.smul_sum]
    rw [hsmul, hx, smul_zero]

@[simp]
theorem coe_quatNormAttainingSubmodule {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) :
    (quatNormAttainingSubmodule A : Set (PiLp 2 fun _ : n ↦ ℍ[ℝ])) =
      quatNormAttainingSet A := by rfl

@[simp]
theorem mem_quatNormAttainingSubmodule_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} {u : PiLp 2 fun _ : n ↦ ℍ[ℝ]} :
    u ∈ quatNormAttainingSubmodule A ↔ ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ = ‖A‖ * ‖u‖ := by
  simp only [← SetLike.mem_coe, coe_quatNormAttainingSubmodule, mem_quatNormAttainingSet_iff]

private theorem norm_quat_unitary_mulVec {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    ‖WithLp.toLp 2 (U.1 *ᵥ x.ofLp)‖ = ‖x‖ := by
  have h1 : ‖WithLp.toLp 2 (U.1 *ᵥ x.ofLp)‖ ≤ ‖x‖ := by
    by_cases hn : Nonempty (Fin n)
    · have hU := Matrix.quatL2OpNorm_unitary_eq_one U
      simpa [hU] using Matrix.quatL2OpNorm_mulVec U.1 x
    · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
      simp [Subsingleton.elim x 0]
  have h2 : ‖x‖ ≤ ‖WithLp.toLp 2 (U.1 *ᵥ x.ofLp)‖ := by
    have hUstar : U.1ᴴ * U.1 = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact U.2.1
    have hx : x = WithLp.toLp 2 (U.1ᴴ *ᵥ (WithLp.toLp 2 (U.1 *ᵥ x.ofLp)).ofLp) := by
      refine PiLp.ext fun i ↦ ?_
      change x.ofLp i = (U.1ᴴ *ᵥ (U.1 *ᵥ x.ofLp)) i
      rw [Matrix.mulVec_mulVec, hUstar, Matrix.one_mulVec]
    by_cases hn : Nonempty (Fin n)
    · have hU' : ‖U.1ᴴ‖ = 1 := by
        rw [Matrix.quatL2OpNorm_conjTranspose, Matrix.quatL2OpNorm_unitary_eq_one U]
      conv_lhs => rw [hx]
      simpa [hU'] using Matrix.quatL2OpNorm_mulVec U.1ᴴ (WithLp.toLp 2 (U.1 *ᵥ x.ofLp))
    · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
      simp [Subsingleton.elim x 0]
  exact le_antisymm h1 h2

/-- SVD characterization of `M_0(A)` for `A ∈ M_n(ℍ)`: given an SVD `A = U diag(d) V^*` with
nonnegative singular values `d`, a vector `u ∈ ℍ^n` lies in `M_0(A)` if and only if its
coordinates in the right singular basis `V` vanish on all indices with `d i ≠ ‖A‖`. -/
theorem mem_quatNormAttainingSet_iff_svd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    {U V : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])} {d : Fin n → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hA : A = U.1 * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) * V.1ᴴ)
    (u : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    u ∈ quatNormAttainingSet A ↔
      ∀ i : Fin n, d i ≠ ‖A‖ → star (V.1.col i) ⬝ᵥ u.ofLp = 0 := by
  let α : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := WithLp.toLp 2 (V.1ᴴ *ᵥ u.ofLp)
  have hα_coord : ∀ i : Fin n, α i = star (V.1.col i) ⬝ᵥ u.ofLp := by
    intro i
    change (V.1ᴴ *ᵥ u.ofLp) i = _
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.col_apply]
  have hα_norm : ‖α‖ = ‖u‖ := by
    have hVstar : V.1ᴴ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
      Unitary.star_mem V.2
    exact norm_quat_unitary_mulVec ⟨V.1ᴴ, hVstar⟩ u
  have hAu_norm : ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2 = ∑ i : Fin n, d i ^ 2 * ‖α i‖ ^ 2 := by
    have hAu : WithLp.toLp 2 (A *ᵥ u.ofLp) =
        WithLp.toLp 2 (U.1 *ᵥ (WithLp.toLp 2
          (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) *ᵥ α.ofLp)).ofLp) := by
      refine PiLp.ext fun j ↦ ?_
      change (A *ᵥ u.ofLp) j = (U.1 *ᵥ (Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) *ᵥ
        (V.1ᴴ *ᵥ u.ofLp))) j
      rw [hA, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hAu, norm_quat_unitary_mulVec, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(Matrix.diagonal (fun j ↦ (d j : ℍ[ℝ])) *ᵥ α.ofLp) i‖ ^ 2 = d i ^ 2 * ‖α i‖ ^ 2
    rw [Matrix.mulVec_diagonal, norm_mul, Quaternion.norm_coe, Real.norm_of_nonneg (hd i),
      mul_pow]
  have hd_le : ∀ i : Fin n, d i ≤ ‖A‖ := by
    intro i
    have hnormA : ‖A‖ = ‖d‖ := by
      rw [hA, Matrix.mul_assoc, Matrix.quatL2OpNorm_unitary_mul,
        Matrix.quatL2OpNorm_mul_unitary _ ⟨V.1ᴴ, Unitary.star_mem V.2⟩,
        Matrix.quatL2OpNorm_diagonal_real]
    rw [hnormA]
    have hi := norm_le_pi_norm d i
    rwa [Real.norm_of_nonneg (hd i)] at hi
  have hdiff : ‖A‖ ^ 2 * ‖u‖ ^ 2 - ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2 =
      ∑ i : Fin n, (‖A‖ ^ 2 - d i ^ 2) * ‖α i‖ ^ 2 := by
    rw [← hα_norm, PiLp.norm_sq_eq_of_L2, hAu_norm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (‖A‖ ^ 2 - d i ^ 2) * ‖α i‖ ^ 2 := by
    intro i _
    have hsq : d i ^ 2 ≤ ‖A‖ ^ 2 := pow_le_pow_left₀ (hd i) (hd_le i) 2
    exact mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg _)
  rw [mem_quatNormAttainingSet_iff]
  constructor
  · intro hu i hdi
    have hsum0 : ∑ j : Fin n, (‖A‖ ^ 2 - d j ^ 2) * ‖α j‖ ^ 2 = 0 := by
      rw [← hdiff, hu, mul_pow, sub_self]
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum0 i (Finset.mem_univ i)
    have hlt : d i < ‖A‖ := lt_of_le_of_ne (hd_le i) hdi
    have hpos : 0 < ‖A‖ ^ 2 - d i ^ 2 := by
      have : d i ^ 2 < ‖A‖ ^ 2 := sq_lt_sq' (by linarith [hd i, norm_nonneg A]) hlt
      linarith
    have hα0 : ‖α i‖ ^ 2 = 0 := (mul_eq_zero.mp hi0).resolve_left (ne_of_gt hpos)
    rw [← hα_coord i]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hα0)
  · intro hzero
    have hsum0 : ∑ i : Fin n, (‖A‖ ^ 2 - d i ^ 2) * ‖α i‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hdi : d i = ‖A‖
      · rw [hdi, sub_self, zero_mul]
      · have h0 : α i = 0 := (hα_coord i).trans (hzero i hdi)
        rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero]
    have hsq : ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2 = (‖A‖ * ‖u‖) ^ 2 := by
      rw [mul_pow]
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg u))).1 hsq

/-- Right-`ℍ`-span characterization of `M_0(A)` from an SVD `A = U diag(d) V^*`: a vector lies
in `M_0(A)` if and only if it is a right `ℍ`-linear combination of the maximal right singular
vectors `{V.col i | d i = ‖A‖}`. -/
theorem mem_quatNormAttainingSet_iff_right_span_svd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    {U V : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])} {d : Fin n → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hA : A = U.1 * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) * V.1ᴴ)
    (u : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    u ∈ quatNormAttainingSet A ↔
      ∃ α : Fin n → ℍ[ℝ], (∀ i, d i ≠ ‖A‖ → α i = 0) ∧
        u.ofLp = fun j ↦ ∑ i : Fin n, V.1.col i j * α i := by
  rw [mem_quatNormAttainingSet_iff_svd hd hA]
  constructor
  · intro hzero
    refine ⟨V.1ᴴ *ᵥ u.ofLp, fun i hdi ↦ ?_, ?_⟩
    · simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.col_apply] using
        hzero i hdi
    · have hVV : V.1 * V.1ᴴ = 1 := by
        rw [← Matrix.star_eq_conjTranspose]
        exact V.2.2
      funext j
      have hu : u.ofLp j = (V.1 *ᵥ (V.1ᴴ *ᵥ u.ofLp)) j := by
        rw [Matrix.mulVec_mulVec, hVV, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct, Matrix.col_apply] using hu
  · rintro ⟨α, hα, hu⟩ i hdi
    have hVstar : V.1ᴴ * V.1 = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact V.2.1
    have hdot : star (V.1.col i) ⬝ᵥ u.ofLp = α i := by
      have : (V.1ᴴ *ᵥ (V.1 *ᵥ α)) i = α i := by
        rw [Matrix.mulVec_mulVec, hVstar, Matrix.one_mulVec]
      simpa [hu, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.col_apply] using
        this
    rw [hdot, hα i hdi]

end Quat

end NormAttaining

/-! ### Section 4: Proposition 3.2 (Stampfli–Magajna–Bhatia–Šemrl) -/

section Proposition32

open scoped Matrix.Norms.L2Operator

private theorem exists_rclike_functional_repr {𝕜 : Type*} [RCLike 𝕜] (f : StrongDual ℝ 𝕜) :
    ∃ c : 𝕜, ∀ z : 𝕜, f z = RCLike.re (c * z) := by
  rcases RCLike.I_mul_I_ax (K := 𝕜) with hI | hI
  · refine ⟨(f 1 : 𝕜), fun z ↦ ?_⟩
    have hz : z = (RCLike.re z) • (1 : 𝕜) := by
      have := RCLike.re_add_im z
      rw [hI, mul_zero, add_zero] at this
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, mul_one]
      exact this.symm
    conv_lhs => rw [hz]
    rw [map_smul, smul_eq_mul, RCLike.re_ofReal_mul, mul_comm]
  · refine ⟨(f 1 : 𝕜) - (f (RCLike.I : 𝕜) : 𝕜) * (RCLike.I : 𝕜), fun z ↦ ?_⟩
    have hz : z = (RCLike.re z) • (1 : 𝕜) + (RCLike.im z) • (RCLike.I : 𝕜) := by
      have := RCLike.re_add_im z
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
        smul_eq_mul, smul_eq_mul, mul_one]
      exact this.symm
    have h1 : f z = RCLike.re z * f 1 + RCLike.im z * f (RCLike.I : 𝕜) := by
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [h1]
    have hmul : ((f 1 : 𝕜) - (f (RCLike.I : 𝕜) : 𝕜) * (RCLike.I : 𝕜)) * z =
        ((f 1 * RCLike.re z + f (RCLike.I : 𝕜) * RCLike.im z : ℝ) : 𝕜) +
        ((f 1 * RCLike.im z - f (RCLike.I : 𝕜) * RCLike.re z : ℝ) : 𝕜) * (RCLike.I : 𝕜) := by
      have hz' : z = (RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * (RCLike.I : 𝕜) :=
        (RCLike.re_add_im z).symm
      conv_lhs => rw [hz']
      push_cast
      linear_combination -(f (RCLike.I : 𝕜) : 𝕜) * (RCLike.im z : 𝕜) * hI
    rw [hmul, map_add, RCLike.ofReal_re, RCLike.re_ofReal_mul, RCLike.I_re, mul_zero, add_zero]
    ring

private theorem exists_unit_norm_attaining {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix n n 𝕜) :
    ∃ u : EuclideanSpace 𝕜 n, ‖u‖ = 1 ∧ ‖Matrix.toEuclideanLin A u‖ = ‖A‖ := by
  have hsphere : IsCompact (Metric.sphere (0 : EuclideanSpace 𝕜 n) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : EuclideanSpace 𝕜 n) 1).Nonempty := by
    let i0 : n := Classical.arbitrary n
    refine ⟨EuclideanSpace.single i0 (1 : 𝕜), ?_⟩
    simp
  have hcont : Continuous fun x : EuclideanSpace 𝕜 n ↦ ‖Matrix.toEuclideanLin A x‖ :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.norm
  obtain ⟨u, hu_mem, hu_max⟩ := hsphere.exists_isMaxOn hne hcont.continuousOn
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu_mem
  refine ⟨u, hu_norm, le_antisymm ?_ ?_⟩
  · simpa [hu_norm] using norm_toEuclideanLin_le A u
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    change ‖Matrix.toEuclideanLin A x‖ ≤ ‖Matrix.toEuclideanLin A u‖ * ‖x‖
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : EuclideanSpace 𝕜 n := (‖x‖⁻¹ : ℝ) • x
      have hy_mem : y ∈ Metric.sphere (0 : EuclideanSpace 𝕜 n) 1 := by
        simp [y, norm_smul, inv_mul_cancel₀ (ne_of_gt hx_pos)]
      have hy_le : ‖Matrix.toEuclideanLin A y‖ ≤ ‖Matrix.toEuclideanLin A u‖ := hu_max hy_mem
      have hscale : ‖Matrix.toEuclideanLin A y‖ = ‖x‖⁻¹ * ‖Matrix.toEuclideanLin A x‖ := by
        have : Matrix.toEuclideanLin A y = ((‖x‖⁻¹ : ℝ) : 𝕜) • Matrix.toEuclideanLin A x := by
          simp only [y, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul]
        rw [this, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
      rw [hscale] at hy_le
      have hmul := mul_le_mul_of_nonneg_left hy_le (le_of_lt hx_pos)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hx_pos), one_mul] at hmul
      linarith

/-- **Proposition 3.2** (Stampfli–Magajna–Bhatia–Šemrl) over `[RCLike 𝕜]` (`ℝ` or `ℂ`) for any
nonempty finite index type `n`: `A ⊥_BJ B` over `𝕜` if and only if there exists a unit vector
`u ∈ M_0(A)` with `⟪A u, B u⟫_𝕜 = 0`. -/
theorem proposition_3_2_rclike {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n]
    (A B : Matrix n n 𝕜) :
    NormedSpace.IsBirkhoffOrthogonal 𝕜 A B ↔
      ∃ u : EuclideanSpace 𝕜 n, ‖u‖ = 1 ∧ u ∈ normAttainingSet A ∧
        matrixFunctional u (Matrix.toEuclideanLin A u) B = 0 := by
  constructor
  · intro hBJ
    by_cases hA : A = 0
    · let i0 : n := Classical.arbitrary n
      refine ⟨EuclideanSpace.single i0 (1 : 𝕜), ?_, ?_, ?_⟩
      · simp
      · simp [normAttainingSet, hA]
      · simp [hA]
    · set W : Submodule 𝕜 (EuclideanSpace 𝕜 n) := normAttainingSubmodule A
      have : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
      let T : W →L[𝕜] W :=
        W.orthogonalProjectionOnto.comp
          ((Matrix.toEuclideanLin (Aᴴ * B)).toContinuousLinearMap.comp W.subtypeL)
      have hT_inner : ∀ x : W,
          ⟪x, T x⟫_𝕜 = ⟪Matrix.toEuclideanLin A (x : EuclideanSpace 𝕜 n),
            Matrix.toEuclideanLin B (x : EuclideanSpace 𝕜 n)⟫_𝕜 := by
        intro x
        change ⟪x, W.orthogonalProjectionOnto
            (Matrix.toEuclideanLin (Aᴴ * B) (x : EuclideanSpace 𝕜 n))⟫_𝕜 = _
        rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
        exact inner_toEuclideanLin_conjTranspose_mul A B x x
      have hK_conv : Convex ℝ T.numericalRange := ContinuousLinearMap.convex_numericalRange T
      have hK_compact : IsCompact T.numericalRange := by
        rw [ContinuousLinearMap.numericalRange_def]
        exact (isCompact_sphere (0 : W) 1).image
          (continuous_id.inner T.continuous)
      have hK_closed : IsClosed T.numericalRange := hK_compact.isClosed
      by_contra hno
      have h0_not_mem : (0 : 𝕜) ∉ T.numericalRange := by
        intro h0
        obtain ⟨x, hx_norm, hx_val⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp h0
        rw [hT_inner] at hx_val
        exact hno ⟨(x : EuclideanSpace 𝕜 n), hx_norm, x.2, hx_val⟩
      obtain ⟨f, t, hf0, hft⟩ :=
        geometric_hahn_banach_point_closed hK_conv hK_closed h0_not_mem
      have ht_pos : 0 < t := by simpa using hf0
      obtain ⟨c, hc⟩ := exists_rclike_functional_repr f
      let B' : Matrix n n 𝕜 := (-c) • B
      have hneg_on_W : ∀ u : EuclideanSpace 𝕜 n, ‖u‖ = 1 → u ∈ normAttainingSet A →
          RCLike.re ⟪Matrix.toEuclideanLin A u, Matrix.toEuclideanLin B' u⟫_𝕜 < -t := by
        intro u hu_norm hu_mem
        let x : W := ⟨u, hu_mem⟩
        have hx_norm : ‖x‖ = 1 := hu_norm
        have hmem : ⟪x, T x⟫_𝕜 ∈ T.numericalRange := T.inner_apply_self_mem_numericalRange hx_norm
        have hgt :
            t < RCLike.re (c * ⟪Matrix.toEuclideanLin A u, Matrix.toEuclideanLin B u⟫_𝕜) := by
          have := hft _ hmem
          rwa [hc, hT_inner] at this
        have hB' : Matrix.toEuclideanLin B' u = (-c) • Matrix.toEuclideanLin B u := by
          simp [B', map_smul]
        rw [hB', inner_smul_right, neg_mul, map_neg]
        linarith
      let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
      have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ inv_pos.mpr (by positivity)
      have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have hex_seq : ∀ k : ℕ, ∃ u : EuclideanSpace 𝕜 n, ‖u‖ = 1 ∧
          ‖Matrix.toEuclideanLin (A + ((ε k : ℝ) : 𝕜) • B') u‖ =
            ‖A + ((ε k : ℝ) : 𝕜) • B'‖ := fun k ↦
        exists_unit_norm_attaining (A + ((ε k : ℝ) : 𝕜) • B')
      choose u hu_norm hu_att using hex_seq
      have hu_mem : ∀ k : ℕ, u k ∈ Metric.sphere (0 : EuclideanSpace 𝕜 n) 1 := fun k ↦ by
        simp [hu_norm k]
      obtain ⟨u₀, hu₀_mem, φ, hφ_strict, hφ_tendsto⟩ :=
        (isCompact_sphere (0 : EuclideanSpace 𝕜 n) 1).tendsto_subseq hu_mem
      have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hu₀_mem
      have hBJ_k : ∀ k : ℕ, ‖A‖ ≤ ‖A + ((ε k : ℝ) : 𝕜) • B'‖ := by
        intro k
        have h1 := (NormedSpace.isBirkhoffOrthogonal_def.mp hBJ) (((ε k : ℝ) : 𝕜) * (-c))
        have h2 : A + (((ε k : ℝ) : 𝕜) * (-c)) • B = A + ((ε k : ℝ) : 𝕜) • B' := by
          simp [B', mul_smul]
        rwa [h2] at h1
      have hu₀_att : u₀ ∈ normAttainingSet A := by
        rw [mem_normAttainingSet_iff, hu₀_norm, mul_one]
        refine le_antisymm (by simpa [hu₀_norm] using norm_toEuclideanLin_le A u₀) ?_
        have hle_k : ∀ k : ℕ,
            ‖A‖ ≤ ‖Matrix.toEuclideanLin A (u (φ k))‖ + ε (φ k) * ‖B'‖ := by
          intro k
          calc ‖A‖ ≤ ‖A + ((ε (φ k) : ℝ) : 𝕜) • B'‖ := hBJ_k (φ k)
            _ = ‖Matrix.toEuclideanLin (A + ((ε (φ k) : ℝ) : 𝕜) • B') (u (φ k))‖ :=
                (hu_att (φ k)).symm
            _ = ‖Matrix.toEuclideanLin A (u (φ k)) +
                ((ε (φ k) : ℝ) : 𝕜) • Matrix.toEuclideanLin B' (u (φ k))‖ := by
                rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
            _ ≤ ‖Matrix.toEuclideanLin A (u (φ k))‖ +
                ‖((ε (φ k) : ℝ) : 𝕜) • Matrix.toEuclideanLin B' (u (φ k))‖ := norm_add_le _ _
            _ ≤ ‖Matrix.toEuclideanLin A (u (φ k))‖ + ε (φ k) * ‖B'‖ := by
                gcongr
                rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (hε_pos (φ k))]
                simpa [hu_norm (φ k)] using
                  mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le B' (u (φ k)))
                    (le_of_lt (hε_pos (φ k)))
        have htend_rhs : Filter.Tendsto
            (fun k ↦ ‖Matrix.toEuclideanLin A (u (φ k))‖ + ε (φ k) * ‖B'‖)
            Filter.atTop (nhds (‖Matrix.toEuclideanLin A u₀‖ + 0 * ‖B'‖)) :=
          ((Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.norm.tendsto u₀ |>.comp
            hφ_tendsto).add ((hε_tendsto.comp hφ_strict.tendsto_atTop).mul_const ‖B'‖)
        simpa using ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hle_k)
      have hre_nonneg_k : ∀ k : ℕ,
          0 ≤ 2 * RCLike.re ⟪Matrix.toEuclideanLin A (u (φ k)),
              Matrix.toEuclideanLin B' (u (φ k))⟫_𝕜 +
            ε (φ k) * ‖B'‖ ^ 2 := by
        intro k
        set ek : ℝ := ε (φ k)
        have hek : 0 < ek := hε_pos (φ k)
        have hsq_le : ‖A‖ ^ 2 ≤
            ‖Matrix.toEuclideanLin A (u (φ k)) +
              ((ek : ℝ) : 𝕜) • Matrix.toEuclideanLin B' (u (φ k))‖ ^ 2 := by
          have h0 : ‖A‖ ≤ ‖Matrix.toEuclideanLin A (u (φ k)) +
              ((ek : ℝ) : 𝕜) • Matrix.toEuclideanLin B' (u (φ k))‖ := by
            have h1 := (hBJ_k (φ k)).trans_eq (hu_att (φ k)).symm
            rwa [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at h1
          exact pow_le_pow_left₀ (norm_nonneg A) h0 2
        have hexp : ‖Matrix.toEuclideanLin A (u (φ k)) +
              ((ek : ℝ) : 𝕜) • Matrix.toEuclideanLin B' (u (φ k))‖ ^ 2 =
            ‖Matrix.toEuclideanLin A (u (φ k))‖ ^ 2 +
            2 * ek * RCLike.re ⟪Matrix.toEuclideanLin A (u (φ k)),
              Matrix.toEuclideanLin B' (u (φ k))⟫_𝕜 +
            ek ^ 2 * ‖Matrix.toEuclideanLin B' (u (φ k))‖ ^ 2 := by
          rw [norm_add_sq (𝕜 := 𝕜), inner_smul_right, RCLike.re_ofReal_mul, norm_smul,
            RCLike.norm_ofReal, abs_of_pos hek, mul_pow]
          ring
        have hAu_sq : ‖Matrix.toEuclideanLin A (u (φ k))‖ ^ 2 ≤ ‖A‖ ^ 2 := by
          have hle := norm_toEuclideanLin_le A (u (φ k))
          rw [hu_norm (φ k), mul_one] at hle
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        have hBu_sq : ‖Matrix.toEuclideanLin B' (u (φ k))‖ ^ 2 ≤ ‖B'‖ ^ 2 := by
          have hle := norm_toEuclideanLin_le B' (u (φ k))
          rw [hu_norm (φ k), mul_one] at hle
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        have hineq : 0 ≤ ek * (2 * RCLike.re ⟪Matrix.toEuclideanLin A (u (φ k)),
            Matrix.toEuclideanLin B' (u (φ k))⟫_𝕜 + ek * ‖B'‖ ^ 2) := by
          nlinarith [sq_nonneg ek]
        exact nonneg_of_mul_nonneg_right hineq hek
      have htend_re : Filter.Tendsto
          (fun k ↦ 2 * RCLike.re ⟪Matrix.toEuclideanLin A (u (φ k)),
              Matrix.toEuclideanLin B' (u (φ k))⟫_𝕜 +
            ε (φ k) * ‖B'‖ ^ 2)
          Filter.atTop
          (nhds (2 * RCLike.re ⟪Matrix.toEuclideanLin A u₀,
              Matrix.toEuclideanLin B' u₀⟫_𝕜 + 0 * ‖B'‖ ^ 2)) := by
        have hcont_re : Continuous fun x : EuclideanSpace 𝕜 n ↦
            2 * RCLike.re ⟪Matrix.toEuclideanLin A x, Matrix.toEuclideanLin B' x⟫_𝕜 :=
          continuous_const.mul
            (RCLike.continuous_re.comp
              ((Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.inner
                (Matrix.toEuclideanLin B').toContinuousLinearMap.continuous))
        exact (hcont_re.tendsto u₀ |>.comp hφ_tendsto).add
          ((hε_tendsto.comp hφ_strict.tendsto_atTop).mul_const (‖B'‖ ^ 2))
      have hre_nonneg : 0 ≤ RCLike.re ⟪Matrix.toEuclideanLin A u₀,
          Matrix.toEuclideanLin B' u₀⟫_𝕜 := by
        have hlim := ge_of_tendsto htend_re (Filter.Eventually.of_forall hre_nonneg_k)
        linarith
      linarith [hneg_on_W u₀ hu₀_norm hu₀_att]
  · rintro ⟨u, hu_norm, hu_att, hinner⟩
    rw [NormedSpace.isBirkhoffOrthogonal_def]
    intro c
    rw [mem_normAttainingSet_iff, hu_norm, mul_one] at hu_att
    rw [matrixFunctional_apply] at hinner
    have hsq : ‖A‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (A + c • B) u‖ ^ 2 := by
      have hlin : Matrix.toEuclideanLin (A + c • B) u =
          Matrix.toEuclideanLin A u + c • Matrix.toEuclideanLin B u := by
        simp [map_add, map_smul]
      rw [hlin, norm_add_sq (𝕜 := 𝕜), inner_smul_right, hinner, mul_zero, map_zero,
        mul_zero, add_zero, hu_att]
      linarith [sq_nonneg ‖c • Matrix.toEuclideanLin B u‖]
    have hle : ‖A‖ ≤ ‖Matrix.toEuclideanLin (A + c • B) u‖ :=
      (sq_le_sq₀ (norm_nonneg A) (norm_nonneg _)).1 hsq
    calc ‖A‖ ≤ ‖Matrix.toEuclideanLin (A + c • B) u‖ := hle
      _ ≤ ‖A + c • B‖ * ‖u‖ := norm_toEuclideanLin_le (A + c • B) u
      _ = ‖A + c • B‖ := by rw [hu_norm, mul_one]

/-- **Proposition 3.2** for `M_n(ℝ)` over `ℝ`. -/
theorem proposition_3_2_real {n : ℕ} [NeZero n] (A B : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.IsBirkhoffOrthogonal ℝ A B ↔
      ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ u ∈ normAttainingSet A ∧
        matrixFunctional u (Matrix.toEuclideanLin A u) B = 0 :=
  proposition_3_2_rclike A B

/-- **Proposition 3.2** for `M_n(ℂ)` over `ℂ`. -/
theorem proposition_3_2_complex {n : ℕ} [NeZero n] (A B : Matrix (Fin n) (Fin n) ℂ) :
    NormedSpace.IsBirkhoffOrthogonal ℂ A B ↔
      ∃ u : EuclideanSpace ℂ (Fin n), ‖u‖ = 1 ∧ u ∈ normAttainingSet A ∧
        matrixFunctional u (Matrix.toEuclideanLin A u) B = 0 :=
  proposition_3_2_rclike A B

/-- **Proposition 3.2** for `M_n(ℂ)` over `ℝ` for any nonempty finite index type `n`, obtained
from the real case via the real block embedding `complexToRealBlockMatrix`. -/
theorem proposition_3_2_complex_real_of_fintype {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (A B : Matrix n n ℂ) :
    NormedSpace.IsBirkhoffOrthogonal ℝ A B ↔
      ∃ u : EuclideanSpace ℂ n, ‖u‖ = 1 ∧ u ∈ normAttainingSet A ∧
        complexMatrixRealFunctional u (Matrix.toEuclideanLin A u) B = 0 := by
  rw [isBirkhoffOrthogonal_real_iff_complexToRealBlockMatrix, proposition_3_2_rclike]
  constructor
  · rintro ⟨w, hw_norm, hw_att, hw_ker⟩
    set u : EuclideanSpace ℂ n := (complexPiLpToRealEquiv n).symm w
    have hw : w = complexPiLpToRealEquiv n u := ((complexPiLpToRealEquiv n).apply_symm_apply w).symm
    refine ⟨u, ?_, ?_, ?_⟩
    · rw [← (complexPiLpToRealEquiv n).norm_map u, ← hw, hw_norm]
    · rw [mem_normAttainingSet_iff] at hw_att ⊢
      rw [hw, complexToRealBlockMatrix_toEuclideanLin, (complexPiLpToRealEquiv n).norm_map,
        norm_complexToRealBlockMatrix, (complexPiLpToRealEquiv n).norm_map] at hw_att
      exact hw_att
    · rw [matrixFunctional_apply, hw, complexToRealBlockMatrix_toEuclideanLin,
        complexToRealBlockMatrix_toEuclideanLin, inner_complexPiLpToRealEquiv] at hw_ker
      exact hw_ker
  · rintro ⟨u, hu_norm, hu_att, hu_ker⟩
    refine ⟨complexPiLpToRealEquiv n u, ?_, ?_, ?_⟩
    · rw [(complexPiLpToRealEquiv n).norm_map, hu_norm]
    · rw [mem_normAttainingSet_iff] at hu_att ⊢
      rw [complexToRealBlockMatrix_toEuclideanLin, (complexPiLpToRealEquiv n).norm_map,
        norm_complexToRealBlockMatrix, (complexPiLpToRealEquiv n).norm_map]
      exact hu_att
    · rw [matrixFunctional_apply, complexToRealBlockMatrix_toEuclideanLin,
        complexToRealBlockMatrix_toEuclideanLin, inner_complexPiLpToRealEquiv]
      exact hu_ker

/-- **Proposition 3.2** for `M_n(ℂ)` over `ℝ`. -/
theorem proposition_3_2_complex_real {n : ℕ} [NeZero n] (A B : Matrix (Fin n) (Fin n) ℂ) :
    NormedSpace.IsBirkhoffOrthogonal ℝ A B ↔
      ∃ u : EuclideanSpace ℂ (Fin n), ‖u‖ = 1 ∧ u ∈ normAttainingSet A ∧
        complexMatrixRealFunctional u (Matrix.toEuclideanLin A u) B = 0 :=
  proposition_3_2_complex_real_of_fintype A B

/-- **Proposition 3.2** for `M_n(ℍ)` over `ℝ`, obtained from `M_{2n}(ℂ)` over `ℝ` via the
complex block embedding `Matrix.toComplexBlockMatrix`. -/
theorem proposition_3_2_quat {n : ℕ} [NeZero n] (A B : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (open scoped Matrix.Norms.QuatL2Operator in NormedSpace.IsBirkhoffOrthogonal ℝ A B) ↔
      ∃ u : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ], ‖u‖ = 1 ∧ u ∈ quatNormAttainingSet A ∧
        quatMatrixRealFunctional u (WithLp.toLp 2 (A *ᵥ u.ofLp)) B = 0 := by
  rw [isBirkhoffOrthogonal_real_iff_toComplexBlockMatrix, proposition_3_2_complex_real_of_fintype]
  have hmul : ∀ (M : Matrix (Fin n) (Fin n) ℍ[ℝ]) (u : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]),
      Matrix.toEuclideanLin (Matrix.toComplexBlockMatrix M)
        (Matrix.quatPiLpToComplexEquiv (Fin n) u) =
        Matrix.quatPiLpToComplexEquiv (Fin n) (WithLp.toLp 2 (M *ᵥ u.ofLp)) := by
    intro M u
    ext p
    exact congrArg (fun f : Fin n × Fin 2 → ℂ ↦ f p) (Matrix.toComplexBlockMatrix_mulVec M u)
  constructor
  · rintro ⟨w, hw_norm, hw_att, hw_ker⟩
    set u : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := (Matrix.quatPiLpToComplexEquiv (Fin n)).symm w
    have hw : w = Matrix.quatPiLpToComplexEquiv (Fin n) u :=
      ((Matrix.quatPiLpToComplexEquiv (Fin n)).apply_symm_apply w).symm
    refine ⟨u, ?_, ?_, ?_⟩
    · rw [← (Matrix.quatPiLpToComplexEquiv (Fin n)).norm_map u, ← hw, hw_norm]
    · rw [mem_quatNormAttainingSet_iff_complex, ← hw]
      exact hw_att
    · rw [complexMatrixRealFunctional_apply, hw, hmul A u, hmul B u] at hw_ker
      have hre := Matrix.inner_quatPiLpToComplexEquiv_re
        (WithLp.toLp 2 (A *ᵥ u.ofLp)) (WithLp.toLp 2 (B *ᵥ u.ofLp))
      rw [quatMatrixRealFunctional_apply, ← hre]
      exact hw_ker
  · rintro ⟨u, hu_norm, hu_att, hu_ker⟩
    refine ⟨Matrix.quatPiLpToComplexEquiv (Fin n) u, ?_, ?_, ?_⟩
    · rw [(Matrix.quatPiLpToComplexEquiv (Fin n)).norm_map, hu_norm]
    · exact (mem_quatNormAttainingSet_iff_complex A u).mp hu_att
    · rw [complexMatrixRealFunctional_apply, hmul A u, hmul B u]
      have hre := Matrix.inner_quatPiLpToComplexEquiv_re
        (WithLp.toLp 2 (A *ᵥ u.ofLp)) (WithLp.toLp 2 (B *ᵥ u.ofLp))
      simpa [quatMatrixRealFunctional_apply] using hre.trans hu_ker

end Proposition32

end Papers.arxiv_2407_21582
