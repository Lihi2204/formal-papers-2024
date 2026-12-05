module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Agustin, Xavier Mestre, "Exploiting
   Multiple Polarizations in Extra Large Holographic MIMO", arXiv:2410.08839 (v1),
   https://arxiv.org/abs/2410.08839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08839.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Radiative Approximation Error, Rotation Invariance, and Receiver Array Stacking

Formalizes Section II, Lemma 1,
Remark 1, and Appendix A of
Adrian Agustin and Xavier Mestre, *"Exploiting Multiple Polarizations in Extra Large Holographic
MIMO"* (`arXiv:2410.08839v1`): projection/reactive algebra & operator norms, kernel/error
decompositions, Lemma 1 Part 1 & Part 2 (with Case-1 erratum, sharp & repaired bounds),
receive rotation invariance, UPA Gramian error, and multi-receiver stacking.
-/

public section

noncomputable section

open PaperLib
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_08839

/-! ### 1. Orthogonal Projection and Reactive Matrix Algebra -/

section ProjectionAlgebra

/-- The normalized outer product `unitOuter v` is Hermitian for every `v : Fin 3 → ℝ`. -/
theorem unitOuter_isHermitian (v : Fin 3 → ℝ) : (unitOuter v).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, unitOuter_apply, star_mul',
    RCLike.star_def, Complex.conj_ofReal]; ring

/-- Idempotence `U * U = U` of `unitOuter v` whenever `‖v‖^2 > 0`. -/
theorem unitOuter_mul_self {v : Fin 3 → ℝ} (hv : 0 < ∑ i : Fin 3, v i ^ 2) :
    unitOuter v * unitOuter v = unitOuter v := by
  ext i j; set s : ℝ := ∑ a : Fin 3, v a ^ 2
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hsum : (∑ k : Fin 3, (v k : ℂ) * (v k : ℂ)) = (s : ℂ) := by push_cast [s]; simp [sq]
  rw [Matrix.mul_apply]; simp only [unitOuter_apply, Complex.ofReal_inv]
  calc ∑ k : Fin 3, ((s : ℂ)⁻¹ * ((v i : ℂ) * (v k : ℂ))) *
        ((s : ℂ)⁻¹ * ((v k : ℂ) * (v j : ℂ)))
      = ((s : ℂ)⁻¹ * (s : ℂ)⁻¹ * ((v i : ℂ) * (v j : ℂ))) *
          ∑ k : Fin 3, (v k : ℂ) * (v k : ℂ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (s : ℂ)⁻¹ * ((v i : ℂ) * (v j : ℂ)) := by rw [hsum]; field_simp [hs0]

/-- The orthogonal complement projection `perpProj v` is Hermitian for every `v : Fin 3 → ℝ`. -/
theorem perpProj_isHermitian (v : Fin 3 → ℝ) : (perpProj v).IsHermitian := by
  rw [perpProj_def]; exact Matrix.isHermitian_one.sub (unitOuter_isHermitian v)

/-- The reactive matrix `reactiveMatrix v` is Hermitian for every `v : Fin 3 → ℝ`. -/
theorem reactiveMatrix_isHermitian (v : Fin 3 → ℝ) : (reactiveMatrix v).IsHermitian := by
  rw [reactiveMatrix_def]; refine Matrix.isHermitian_one.sub ?_
  ext i j; have h := (unitOuter_isHermitian v).apply i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    RCLike.star_def, map_ofNat] at h ⊢; rw [h]

/-- Idempotence `P^⊥ * P^⊥ = P^⊥` whenever `‖v‖^2 > 0`. -/
theorem perpProj_mul_self {v : Fin 3 → ℝ} (hv : 0 < ∑ i : Fin 3, v i ^ 2) :
    perpProj v * perpProj v = perpProj v := by
  simp only [perpProj_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    unitOuter_mul_self hv, sub_self, sub_zero]

/-- Orthogonality `P^⊥ * U = 0` whenever `‖v‖^2 > 0`. -/
theorem perpProj_mul_unitOuter {v : Fin 3 → ℝ} (hv : 0 < ∑ i : Fin 3, v i ^ 2) :
    perpProj v * unitOuter v = 0 := by
  rw [perpProj_def, Matrix.sub_mul, Matrix.one_mul, unitOuter_mul_self hv, sub_self]

/-- Orthogonality `U * P^⊥ = 0` whenever `‖v‖^2 > 0`. -/
theorem unitOuter_mul_perpProj {v : Fin 3 → ℝ} (hv : 0 < ∑ i : Fin 3, v i ^ 2) :
    unitOuter v * perpProj v = 0 := by
  rw [perpProj_def, Matrix.mul_sub, Matrix.mul_one, unitOuter_mul_self hv, sub_self]

/-- Decomposition `\tilde{P} = P^⊥ - 2 U`. -/
theorem reactiveMatrix_eq_perpProj_sub (v : Fin 3 → ℝ) :
    reactiveMatrix v = perpProj v - (2 : ℂ) • unitOuter v := by
  ext i j; simp only [reactiveMatrix_apply, perpProj_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]; ring

/-- Squaring identity `\tilde{P} * \tilde{P} = P^⊥ + 4 U` whenever `‖v‖^2 > 0`. -/
theorem reactiveMatrix_mul_self {v : Fin 3 → ℝ} (hv : 0 < ∑ i : Fin 3, v i ^ 2) :
    reactiveMatrix v * reactiveMatrix v = perpProj v + (4 : ℂ) • unitOuter v := by
  rw [reactiveMatrix_eq_perpProj_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    perpProj_mul_self hv, perpProj_mul_unitOuter hv, unitOuter_mul_perpProj hv,
    unitOuter_mul_self hv]
  simp only [smul_zero, sub_zero, zero_sub, sub_neg_eq_add]; norm_num

/-- Absorption `P^⊥ * \tilde{P} = P^⊥` whenever `‖v‖^2 > 0`. -/
theorem perpProj_mul_reactiveMatrix {v : Fin 3 → ℝ} (hv : 0 < ∑ i : Fin 3, v i ^ 2) :
    perpProj v * reactiveMatrix v = perpProj v := by
  rw [reactiveMatrix_eq_perpProj_sub, Matrix.mul_sub, Matrix.mul_smul, perpProj_mul_self hv,
    perpProj_mul_unitOuter hv, smul_zero, sub_zero]

/-- Absorption `\tilde{P} * P^⊥ = P^⊥` whenever `‖v‖^2 > 0`. -/
theorem reactiveMatrix_mul_perpProj {v : Fin 3 → ℝ} (hv : 0 < ∑ i : Fin 3, v i ^ 2) :
    reactiveMatrix v * perpProj v = perpProj v := by
  rw [reactiveMatrix_eq_perpProj_sub, Matrix.sub_mul, Matrix.smul_mul, perpProj_mul_self hv,
    unitOuter_mul_perpProj hv, smul_zero, sub_zero]

private lemma inner_perpProj_unitOuter_eq_zero {v : Fin 3 → ℝ} (hv : 0 < ∑ i : Fin 3, v i ^ 2)
    (x : EuclideanSpace ℂ (Fin 3)) :
    inner ℂ ((perpProj v).toEuclideanLin x) ((unitOuter v).toEuclideanLin x) = 0 := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    (perpProj_isHermitian v).eq]
  change inner ℂ x (((perpProj v).toEuclideanLin ∘ₗ (unitOuter v).toEuclideanLin) x) = 0
  rw [← Matrix.toLpLin_mul_same, perpProj_mul_unitOuter hv, map_zero, LinearMap.zero_apply,
    inner_zero_right]

private lemma perpProj_add_unitOuter_toEuclideanLin (v : Fin 3 → ℝ)
    (x : EuclideanSpace ℂ (Fin 3)) :
    (perpProj v).toEuclideanLin x + (unitOuter v).toEuclideanLin x = x := by
  rw [← LinearMap.add_apply, ← map_add, perpProj_def, sub_add_cancel, Matrix.toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.id_apply]

private lemma norm_sq_perpProj_add_unitOuter {v : Fin 3 → ℝ} (hv : 0 < ∑ i : Fin 3, v i ^ 2)
    (x : EuclideanSpace ℂ (Fin 3)) :
    ‖(perpProj v).toEuclideanLin x‖ ^ 2 + ‖(unitOuter v).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := norm_add_sq (𝕜 := ℂ) ((perpProj v).toEuclideanLin x) ((unitOuter v).toEuclideanLin x)
  rw [perpProj_add_unitOuter_toEuclideanLin, inner_perpProj_unitOuter_eq_zero hv, map_zero,
    mul_zero, add_zero] at h; exact h.symm

private lemma l2_opNorm_linComb_perpProj_unitOuter_le {v : Fin 3 → ℝ}
    (hv : 0 < ∑ i : Fin 3, v i ^ 2) (α β C : ℝ) (hα : |α| ≤ C) (hβ : |β| ≤ C) :
    ‖(α : ℂ) • perpProj v + (β : ℂ) • unitOuter v‖ ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg α).trans hα
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  change ‖((α : ℂ) • perpProj v + (β : ℂ) • unitOuter v).toEuclideanLin x‖ ≤ C * ‖x‖
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp ?_
  have hinner : inner ℂ ((α : ℂ) • (perpProj v).toEuclideanLin x)
      ((β : ℂ) • (unitOuter v).toEuclideanLin x) = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_perpProj_unitOuter_eq_zero hv, mul_zero, mul_zero]
  have hα_sq : α ^ 2 ≤ C ^ 2 := by nlinarith [sq_abs α, abs_nonneg α]
  have hβ_sq : β ^ 2 ≤ C ^ 2 := by nlinarith [sq_abs β, abs_nonneg β]
  calc ‖((α : ℂ) • perpProj v + (β : ℂ) • unitOuter v).toEuclideanLin x‖ ^ 2
      = α ^ 2 * ‖(perpProj v).toEuclideanLin x‖ ^ 2 +
          β ^ 2 * ‖(unitOuter v).toEuclideanLin x‖ ^ 2 := by
        rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, norm_add_sq (𝕜 := ℂ), hinner, map_zero, mul_zero, add_zero,
          norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    _ ≤ C ^ 2 * ‖(perpProj v).toEuclideanLin x‖ ^ 2 +
          C ^ 2 * ‖(unitOuter v).toEuclideanLin x‖ ^ 2 := by gcongr
    _ = (C * ‖x‖) ^ 2 := by rw [← mul_add, norm_sq_perpProj_add_unitOuter hv x]; ring

private lemma unitOuter_eq_zero_of_not_pos {v : Fin 3 → ℝ} (hv : ¬ 0 < ∑ i : Fin 3, v i ^ 2) :
    unitOuter v = 0 := by
  have hv0 : ∑ i : Fin 3, v i ^ 2 = 0 :=
    le_antisymm (not_lt.mp hv) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [unitOuter_def, hv0, inv_zero, Complex.ofReal_zero, zero_smul]

/-- Spectral norm bound `‖U‖ ≤ 1` for `unitOuter v`. -/
theorem l2_opNorm_unitOuter_le_one (v : Fin 3 → ℝ) : ‖unitOuter v‖ ≤ 1 := by
  by_cases hv : 0 < ∑ i : Fin 3, v i ^ 2
  · simpa using l2_opNorm_linComb_perpProj_unitOuter_le hv 0 1 1 (by norm_num) (by norm_num)
  · rw [unitOuter_eq_zero_of_not_pos hv, norm_zero]; exact zero_le_one

/-- Spectral norm bound `‖P^⊥‖ ≤ 1` for `perpProj v`. -/
theorem l2_opNorm_perpProj_le_one (v : Fin 3 → ℝ) : ‖perpProj v‖ ≤ 1 := by
  by_cases hv : 0 < ∑ i : Fin 3, v i ^ 2
  · simpa using l2_opNorm_linComb_perpProj_unitOuter_le hv 1 0 1 (by norm_num) (by norm_num)
  · rw [perpProj_def, unitOuter_eq_zero_of_not_pos hv, sub_zero, norm_one]

/-- Sharp spectral norm bound `‖\tilde{P}‖ ≤ 2` via `‖(P^⊥ - 2 U) x‖^2 = ‖P^⊥ x‖^2 + 4 ‖U x‖^2
≤ 4 ‖x‖^2`. -/
theorem l2_opNorm_reactiveMatrix_le_two (v : Fin 3 → ℝ) : ‖reactiveMatrix v‖ ≤ 2 := by
  by_cases hv : 0 < ∑ i : Fin 3, v i ^ 2
  · rw [reactiveMatrix_eq_perpProj_sub]
    simpa [sub_eq_add_neg, ← neg_smul] using
      l2_opNorm_linComb_perpProj_unitOuter_le hv 1 (-2) 2 (by norm_num) (by norm_num)
  · rw [reactiveMatrix_def, unitOuter_eq_zero_of_not_pos hv, smul_zero, sub_zero, norm_one]
    norm_num

end ProjectionAlgebra

/-! ### 2. Green Kernel Decomposition and Exact Error Matrix Identities -/

section KernelAndErrorDecomp

private lemma propVec_sum_sq_pos {z₀ : ℝ} (hz : 0 < z₀) (Δ_T x₀ y₀ : ℝ) (k m : ℤ) :
    0 < ∑ i : Fin 3, (propVec Δ_T x₀ y₀ z₀ k m i) ^ 2 := by
  rw [← distSq_eq_sum]; exact distSq_pos hz Δ_T x₀ y₀ k m

/-- Appendix A kernel identity: `ℋ_{k,m} = P^⊥ + (i a - a^2) \tilde{P}` with `a = λ/(2πr)`. -/
theorem greenKernelMat_eq_perpProj_add {z₀ : ℝ} (hz : 0 < z₀) (Δ_T x₀ y₀ lam : ℝ) (k m : ℤ) :
    let r := elemDist Δ_T x₀ y₀ z₀ k m; let a := lam / (2 * Real.pi * r)
    greenKernelMat Δ_T x₀ y₀ z₀ lam k m =
      perpProj (propVec Δ_T x₀ y₀ z₀ k m) +
        (Complex.I * (a : ℂ) - ((a ^ 2 : ℝ) : ℂ)) •
          reactiveMatrix (propVec Δ_T x₀ y₀ z₀ k m) := by
  dsimp only; set r := elemDist Δ_T x₀ y₀ z₀ k m; set a := lam / (2 * Real.pi * r)
  have hr : 0 < r := elemDist_pos hz Δ_T x₀ y₀ k m
  have hw_eq : (Complex.I * (lam : ℂ) * ((2 * Real.pi * r : ℝ) : ℂ) - (lam : ℂ) ^ 2) /
      (((2 * Real.pi * r : ℝ) : ℂ) ^ 2) = Complex.I * (a : ℂ) - ((a ^ 2 : ℝ) : ℂ) := by
    have hpi : (((2 * Real.pi * r : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    simp only [a, Complex.ofReal_div, Complex.ofReal_pow]; field_simp [hpi]
  rw [greenKernelMat_def]; dsimp only
  rw [alphaCoeff_def, betaCoeff_def, hw_eq, perpProj_def, reactiveMatrix_def]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma polSubmatrix_three_three (A : Matrix (Fin 3) (Fin 3) ℂ) :
    polSubmatrix (le_refl 3) (le_refl 3) A = A := by ext i j; simp [polSubmatrix_apply]

private lemma polSubmatrix_eq_mul_sel {tPol : ℕ} (ht : tPol ≤ 3) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    polSubmatrix ht (le_refl 3) A =
      A * ((1 : Matrix (Fin 3) (Fin 3) ℂ).submatrix id (Fin.castLE ht)) := by
  ext i j; rw [polSubmatrix_apply, Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.castLE ht j)]
  · simp
  · intro b _ hb; simp [hb]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma elemChannelScalar_norm_sq {z₀ lam : ℝ} (hz : 0 < z₀) (hlam : 0 < lam)
    (Δ_T x₀ y₀ : ℝ) (xi : ℂ) (k m : ℤ) :
    let r := elemDist Δ_T x₀ y₀ z₀ k m
    let s := (xi / ((lam * r : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((2 * Real.pi / lam * r : ℝ) : ℂ))
    s * star s = (((‖xi‖ / lam) ^ 2 / distSq Δ_T x₀ y₀ z₀ k m : ℝ) : ℂ) := by
  dsimp only; set r := elemDist Δ_T x₀ y₀ z₀ k m
  have hr : 0 < r := elemDist_pos hz Δ_T x₀ y₀ k m
  have hnorm_exp : ‖Complex.exp (-Complex.I * ((2 * Real.pi / lam * r : ℝ) : ℂ))‖ = 1 := by
    rw [show (-Complex.I * ((2 * Real.pi / lam * r : ℝ) : ℂ)) =
        ((-(2 * Real.pi / lam * r) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnorm_s : ‖(xi / ((lam * r : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((2 * Real.pi / lam * r : ℝ) : ℂ))‖ = ‖xi‖ / (lam * r) := by
    simp only [norm_mul, norm_div, hnorm_exp, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlam, abs_of_pos hr]
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_s, div_pow, mul_pow,
    ← show r ^ 2 = distSq Δ_T x₀ y₀ z₀ k m from elemDist_sq Δ_T x₀ y₀ z₀ k m]
  congr 1; field_simp [hlam.ne', hr.ne']

/-- Exact `(3 × 3)` error matrix decomposition:
`E_{k,m}^{3×3} = (|ξ/λ|^2 / r^2) • (a^2 (a^2 - 1) P^⊥ + 4 a^2 (1 + a^2) U)`. -/
theorem elemChannelMat_mul_conjTranspose_sub_eq {z₀ lam : ℝ} (hz : 0 < z₀) (hlam : 0 < lam)
    (Δ_T x₀ y₀ : ℝ) (xi : ℂ) (k m : ℤ) :
    let r := elemDist Δ_T x₀ y₀ z₀ k m; let a := lam / (2 * Real.pi * r)
    let v := propVec Δ_T x₀ y₀ z₀ k m
    elemChannelMat Δ_T x₀ y₀ z₀ lam xi k m * (elemChannelMat Δ_T x₀ y₀ z₀ lam xi k m)ᴴ -
      (((‖xi‖ / lam) ^ 2 / distSq Δ_T x₀ y₀ z₀ k m : ℝ) : ℂ) • (perpProj v * (perpProj v)ᴴ) =
      (((‖xi‖ / lam) ^ 2 / distSq Δ_T x₀ y₀ z₀ k m : ℝ) : ℂ) •
        (((a ^ 2 * (a ^ 2 - 1) : ℝ) : ℂ) • perpProj v +
          ((4 * a ^ 2 * (1 + a ^ 2) : ℝ) : ℂ) • unitOuter v) := by
  dsimp only; set r := elemDist Δ_T x₀ y₀ z₀ k m; set a := lam / (2 * Real.pi * r)
  set v := propVec Δ_T x₀ y₀ z₀ k m; set w : ℂ := Complex.I * (a : ℂ) - ((a ^ 2 : ℝ) : ℂ)
  have hv : 0 < ∑ i : Fin 3, v i ^ 2 := propVec_sum_sq_pos hz Δ_T x₀ y₀ k m
  have hw_add : w + star w = ((-2 * a ^ 2 : ℝ) : ℂ) := by
    simp only [w, star_sub, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  have hw_mul : w * star w = ((a ^ 2 * (1 + a ^ 2) : ℝ) : ℂ) := by
    simp only [w, star_sub, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    calc (Complex.I * (a : ℂ) - ((a ^ 2 : ℝ) : ℂ)) * (-Complex.I * (a : ℂ) - ((a ^ 2 : ℝ) : ℂ))
        = -(Complex.I ^ 2 * (a : ℂ) ^ 2) + ((a ^ 2 : ℝ) : ℂ) ^ 2 := by ring
      _ = ((a ^ 2 * (1 + a ^ 2) : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  have hker :
      (perpProj v + w • reactiveMatrix v) * (perpProj v + w • reactiveMatrix v)ᴴ -
          perpProj v * (perpProj v)ᴴ =
        ((a ^ 2 * (a ^ 2 - 1) : ℝ) : ℂ) • perpProj v +
          ((4 * a ^ 2 * (1 + a ^ 2) : ℝ) : ℂ) • unitOuter v := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, (perpProj_isHermitian v).eq,
      (reactiveMatrix_isHermitian v).eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      perpProj_mul_self hv, perpProj_mul_reactiveMatrix hv, reactiveMatrix_mul_perpProj hv,
      reactiveMatrix_mul_self hv]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc perpProj v i j + star w * perpProj v i j +
          (w * perpProj v i j + star w * w * (perpProj v i j + 4 * unitOuter v i j)) -
          perpProj v i j
        = (w + star w) * perpProj v i j +
            (w * star w) * (perpProj v i j + 4 * unitOuter v i j) := by ring
      _ = _ := by rw [hw_add, hw_mul]; push_cast; ring
  rw [elemChannelMat_def, greenKernelMat_eq_perpProj_add hz, Matrix.conjTranspose_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, elemChannelScalar_norm_sq hz hlam, ← smul_sub, hker]

/-- Error submatrix reduction: `E^{tPol × rPol}` is the upper-left `rPol × rPol` submatrix of
`E^{tPol × 3}`. -/
theorem radiativeErrorMat_eq_submatrix {tPol rPol : ℕ} (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ) (k m : ℤ) :
    radiativeErrorMat ht hr Δ_T x₀ y₀ z₀ lam xi k m =
      (radiativeErrorMat ht (le_refl 3) Δ_T x₀ y₀ z₀ lam xi k m).submatrix
        (Fin.castLE hr) (Fin.castLE hr) := by
  ext i₁ i₂; simp only [radiativeErrorMat_def, Matrix.submatrix_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    polSubmatrix_apply, Fin.castLE_refl]

/-- For `t_pol = 3`, `E^{3 × r_pol}` is the upper-left `r_pol × r_pol` submatrix of `E^{3 × 3}`. -/
theorem radiativeErrorMat_tPol_three_eq_submatrix {rPol : ℕ} (ht : 3 ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ) (k m : ℤ) :
    radiativeErrorMat ht hr Δ_T x₀ y₀ z₀ lam xi k m =
      (radiativeErrorMat ht (le_refl 3) Δ_T x₀ y₀ z₀ lam xi k m).submatrix
        (Fin.castLE hr) (Fin.castLE hr) :=
  radiativeErrorMat_eq_submatrix ht hr Δ_T x₀ y₀ z₀ lam xi k m

/-- Exact spectral norm of `E_{k,m}^{3 × 3}`:
`‖E_{k,m}^{3×3}‖ = |ξ|^2 / (π^2 r^4) + ‖λ ξ‖^2 / (4 π^4 r^6)`. -/
theorem l2_opNorm_radiativeErrorMat_exact_three_three (ht : 3 ≤ 3) (hr : 3 ≤ 3)
    {z₀ lam : ℝ} (hz : 0 < z₀) (hlam : 0 < lam) (Δ_T x₀ y₀ : ℝ) (xi : ℂ) (k m : ℤ) :
    ‖radiativeErrorMat ht hr Δ_T x₀ y₀ z₀ lam xi k m‖ =
      ‖xi‖ ^ 2 / (Real.pi ^ 2 * elemDist Δ_T x₀ y₀ z₀ k m ^ 4) +
        ‖(lam : ℂ) * xi‖ ^ 2 / (4 * Real.pi ^ 4 * elemDist Δ_T x₀ y₀ z₀ k m ^ 6) := by
  set r := elemDist Δ_T x₀ y₀ z₀ k m; set a := lam / (2 * Real.pi * r)
  set v := propVec Δ_T x₀ y₀ z₀ k m
  have hr_pos : 0 < r := elemDist_pos hz Δ_T x₀ y₀ k m
  have hv : 0 < ∑ i : Fin 3, v i ^ 2 := propVec_sum_sq_pos hz Δ_T x₀ y₀ k m
  change ‖radiativeErrorMat (le_refl 3) (le_refl 3) Δ_T x₀ y₀ z₀ lam xi k m‖ = _
  rw [radiativeErrorMat_def, polSubmatrix_three_three, polSubmatrix_three_three,
    elemChannelMat_mul_conjTranspose_sub_eq hz hlam]
  set c : ℝ := (‖xi‖ / lam) ^ 2 / distSq Δ_T x₀ y₀ z₀ k m
  set α : ℝ := c * (a ^ 2 * (a ^ 2 - 1)); set β : ℝ := c * (4 * a ^ 2 * (1 + a ^ 2))
  have hc_nonneg : 0 ≤ c := div_nonneg (sq_nonneg _) (distSq_pos hz Δ_T x₀ y₀ k m).le
  have hβ_nonneg : 0 ≤ β := by positivity
  have hα_abs_le : |α| ≤ β := by
    have ha : |a ^ 2 * (a ^ 2 - 1)| ≤ 4 * a ^ 2 * (1 + a ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg a]
    simpa [α, β, abs_mul, abs_of_nonneg hc_nonneg] using mul_le_mul_of_nonneg_left ha hc_nonneg
  have hE_eq :
      (c : ℂ) • (((a ^ 2 * (a ^ 2 - 1) : ℝ) : ℂ) • perpProj v +
          ((4 * a ^ 2 * (1 + a ^ 2) : ℝ) : ℂ) • unitOuter v) =
        (α : ℂ) • perpProj v + (β : ℂ) • unitOuter v := by
    rw [smul_add, smul_smul, smul_smul]; push_cast [α, β]; rfl
  have hnorm_le : ‖(α : ℂ) • perpProj v + (β : ℂ) • unitOuter v‖ ≤ β :=
    l2_opNorm_linComb_perpProj_unitOuter_le hv α β β hα_abs_le (le_of_eq (abs_of_nonneg hβ_nonneg))
  have hle_norm : β ≤ ‖(α : ℂ) • perpProj v + (β : ℂ) • unitOuter v‖ := by
    let x : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ (v i : ℂ))
    have hx_norm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [x, Complex.norm_real, sq_abs]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hx_norm_sq; linarith
    have hux : (unitOuter v).toEuclideanLin x = x := by
      apply WithLp.ofLp_injective 2; ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        unitOuter_apply, Complex.ofReal_inv, Complex.ofReal_sum, Complex.ofReal_pow, x]
      have hs0 : (∑ a : Fin 3, (v a : ℂ) ^ 2) ≠ 0 := by
        simpa [Complex.ofReal_sum] using Complex.ofReal_ne_zero.mpr hv.ne'
      calc ∑ j : Fin 3, (∑ a : Fin 3, (v a : ℂ) ^ 2)⁻¹ * ((v i : ℂ) * (v j : ℂ)) * (v j : ℂ)
          = (∑ a : Fin 3, (v a : ℂ) ^ 2)⁻¹ * (v i : ℂ) * ∑ j : Fin 3, (v j : ℂ) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (v i : ℂ) := by rw [mul_comm _ (v i : ℂ), mul_assoc, inv_mul_cancel₀ hs0, mul_one]
    have hpx : (perpProj v).toEuclideanLin x = 0 :=
      add_eq_right.mp (hux ▸ perpProj_add_unitOuter_toEuclideanLin v x)
    have hbd : ‖((α : ℂ) • perpProj v + (β : ℂ) • unitOuter v).toEuclideanLin x‖ ≤
        ‖(α : ℂ) • perpProj v + (β : ℂ) • unitOuter v‖ * ‖x‖ :=
      ((α : ℂ) • perpProj v + (β : ℂ) • unitOuter v).l2_opNorm_mulVec x
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hpx, hux, smul_zero, zero_add, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hβ_nonneg] at hbd
    exact le_of_mul_le_mul_right hbd hx_pos
  have hβ_eq :
      β = ‖xi‖ ^ 2 / (Real.pi ^ 2 * r ^ 4) + ‖(lam : ℂ) * xi‖ ^ 2 / (4 * Real.pi ^ 4 * r ^ 6) := by
    have hlam_norm : ‖(lam : ℂ) * xi‖ = lam * ‖xi‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam]
    have hdist : distSq Δ_T x₀ y₀ z₀ k m = r ^ 2 := (elemDist_sq Δ_T x₀ y₀ z₀ k m).symm
    simp only [β, c, a, hdist, hlam_norm]; field_simp [hlam.ne', hr_pos.ne', Real.pi_ne_zero]; ring
  rw [hE_eq, le_antisymm hnorm_le hle_norm, hβ_eq]

end KernelAndErrorDecomp

/-! ### 3. Lemma 1: General Bound (Part 1), Literal Disproof & Sharp/Repaired Bounds (Part 2) -/

section Lemma1

/-- Pointwise Lemma 1 Part 1 spectral-norm bound for arbitrary `(tPol, rPol) ≤ (3, 3)`. -/
theorem norm_radiativeErrorMat_le (K M : ℕ) {tPol rPol : ℕ} (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ : ℝ) {z₀ lam : ℝ} (hz : 0 < z₀) (hlam : 0 < lam) (xi : ℂ) (km : TxIdx K M) :
    let d := dInf K M Δ_T x₀ y₀ z₀
    ‖radiativeErrorMat ht hr Δ_T x₀ y₀ z₀ lam xi km.1.1 km.2.1‖ ≤
      8 * (‖xi‖ / lam) ^ 2 * (lam / (2 * Real.pi * d ^ 3)) * (1 + lam / (2 * Real.pi * d)) +
        32 * (‖xi‖ / lam) ^ 2 * (lam ^ 2 / ((2 * Real.pi) ^ 3 * d ^ 4)) *
          (1 + (lam / (2 * Real.pi * d)) ^ 2) := by
  dsimp only; set k := km.1.1; set m := km.2.1
  set r := elemDist Δ_T x₀ y₀ z₀ k m; set d := dInf K M Δ_T x₀ y₀ z₀
  set a := lam / (2 * Real.pi * r); set v := propVec Δ_T x₀ y₀ z₀ k m
  set P := perpProj v; set Pt := reactiveMatrix v
  set J : Matrix (Fin 3) (Fin tPol) ℂ :=
    (1 : Matrix (Fin 3) (Fin 3) ℂ).submatrix id (Fin.castLE ht)
  set S : Matrix (Fin 3) (Fin 3) ℂ := J * Jᴴ
  have hr_pos : 0 < r := elemDist_pos hz Δ_T x₀ y₀ k m
  have hd_pos : 0 < d := dInf_pos hz K M Δ_T x₀ y₀
  have hd_le : d ≤ r := dInf_le K M Δ_T x₀ y₀ z₀ km
  have ha_nonneg : 0 ≤ a := by positivity
  have hsub_r : ‖radiativeErrorMat ht hr Δ_T x₀ y₀ z₀ lam xi k m‖ ≤
      ‖radiativeErrorMat ht (le_refl 3) Δ_T x₀ y₀ z₀ lam xi k m‖ := by
    rw [radiativeErrorMat_eq_submatrix ht hr]
    exact Matrix.l2_opNorm_submatrix_le _ (Fin.castLE_injective hr) (Fin.castLE_injective hr)
  have hJ_norm : ‖J‖ ≤ 1 :=
    (Matrix.l2_opNorm_submatrix_le _ Function.injective_id (Fin.castLE_injective ht)).trans
      norm_one.le
  have hS_norm : ‖S‖ ≤ 1 := by
    have hJJ : S = (Jᴴ)ᴴ * Jᴴ := by simp [S]
    rw [hJJ, Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose]
    nlinarith [norm_nonneg J, hJ_norm]
  set w : ℂ := Complex.I * (a : ℂ) - ((a ^ 2 : ℝ) : ℂ)
  set c : ℝ := (‖xi‖ / lam) ^ 2 / distSq Δ_T x₀ y₀ z₀ k m
  set s : ℂ := (xi / ((lam * r : ℝ) : ℂ)) *
    Complex.exp (-Complex.I * ((2 * Real.pi / lam * r : ℝ) : ℂ))
  have hc_nonneg : 0 ≤ c := div_nonneg (sq_nonneg _) (distSq_pos hz Δ_T x₀ y₀ k m).le
  have hs : s * star s = (c : ℂ) := elemChannelScalar_norm_sq hz hlam Δ_T x₀ y₀ xi k m
  have hE3 : radiativeErrorMat ht (le_refl 3) Δ_T x₀ y₀ z₀ lam xi k m =
      (c : ℂ) • ((star w) • (P * S * Pt) + w • (Pt * S * P) + (w * star w) • (Pt * S * Pt)) := by
    rw [radiativeErrorMat_def, polSubmatrix_eq_mul_sel ht, polSubmatrix_eq_mul_sel ht,
      elemChannelMat_def, greenKernelMat_eq_perpProj_add hz]
    change (s • (P + w • Pt) * J) * (s • (P + w • Pt) * J)ᴴ - (c : ℂ) • ((P * J) * (P * J)ᴴ) = _
    have h1 : (s • (P + w • Pt) * J) * (s • (P + w • Pt) * J)ᴴ =
        (c : ℂ) • ((P + w • Pt) * S * (P + star w • Pt)) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, (perpProj_isHermitian v).eq, (reactiveMatrix_isHermitian v).eq]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (star s) s, hs, S,
        Matrix.mul_assoc]; rfl
    have h2 : (P * J) * (P * J)ᴴ = P * S * P := by
      rw [Matrix.conjTranspose_mul, (perpProj_isHermitian v).eq]; simp only [S, Matrix.mul_assoc]
      rfl
    rw [h1, h2, ← smul_sub]; congr 1
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul, mul_comm (star w) w]; abel
  have hP : ‖P‖ ≤ 1 := l2_opNorm_perpProj_le_one v
  have hPt : ‖Pt‖ ≤ 2 := l2_opNorm_reactiveMatrix_le_two v
  have hmul3 : ∀ A B C : Matrix (Fin 3) (Fin 3) ℂ, ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
    fun A B C ↦ (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  have hw_sq : ‖w‖ ^ 2 = a ^ 2 * (1 + a ^ 2) := by
    have hw_ri : w = ⟨-(a ^ 2), a⟩ := by apply Complex.ext <;> simp [w] <;> norm_cast
    rw [← Complex.normSq_eq_norm_sq, hw_ri, Complex.normSq_mk]; ring
  have hw_le : ‖w‖ ≤ a * (1 + a) :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hw_sq ▸ by nlinarith [sq_nonneg a, ha_nonneg])
  have hw_mul : ‖w * star w‖ = a ^ 2 * (1 + a ^ 2) := by rw [norm_mul, norm_star, ← sq, hw_sq]
  have hE3_norm : ‖radiativeErrorMat ht (le_refl 3) Δ_T x₀ y₀ z₀ lam xi k m‖ ≤
      c * (4 * a * (1 + a) + 4 * a ^ 2 * (1 + a ^ 2)) := by
    rw [hE3, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
    calc ‖(star w) • (P * S * Pt) + w • (Pt * S * P) + (w * star w) • (Pt * S * Pt)‖
        ≤ ‖w‖ * (‖P‖ * ‖S‖ * ‖Pt‖) + ‖w‖ * (‖Pt‖ * ‖S‖ * ‖P‖) +
            ‖w * star w‖ * (‖Pt‖ * ‖S‖ * ‖Pt‖) := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
          · simp only [norm_smul, norm_star]; gcongr <;> exact hmul3 _ _ _
          · rw [norm_smul]; gcongr; exact hmul3 _ _ _
      _ ≤ (a * (1 + a)) * (1 * 1 * 2) + (a * (1 + a)) * (2 * 1 * 1) +
            (a ^ 2 * (1 + a ^ 2)) * (2 * 1 * 2) := by rw [hw_mul]; gcongr
      _ = 4 * a * (1 + a) + 4 * a ^ 2 * (1 + a ^ 2) := by ring
  have hdist : distSq Δ_T x₀ y₀ z₀ k m = r ^ 2 := (elemDist_sq Δ_T x₀ y₀ z₀ k m).symm
  have hpi4 : 4 / (2 * Real.pi) ^ 2 ≤ 32 / (2 * Real.pi) ^ 3 := by
    have := Real.pi_lt_four
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos Real.pi_pos]
  set K0 := (‖xi‖ / lam) ^ 2
  set T := K0 * (lam ^ 2 / r ^ 4) * (1 + (lam / (2 * Real.pi * r)) ^ 2)
  have h1 : 0 ≤ K0 * (lam / (2 * Real.pi * r ^ 3)) * (1 + lam / (2 * Real.pi * r)) := by positivity
  have h2 : (4 / (2 * Real.pi) ^ 2) * T ≤ (32 / (2 * Real.pi) ^ 3) * T :=
    mul_le_mul_of_nonneg_right hpi4 (by positivity)
  have hpow3 : d ^ 3 ≤ r ^ 3 := by gcongr
  have hpow4 : d ^ 4 ≤ r ^ 4 := by gcongr
  calc ‖radiativeErrorMat ht hr Δ_T x₀ y₀ z₀ lam xi k m‖
      ≤ c * (4 * a * (1 + a) + 4 * a ^ 2 * (1 + a ^ 2)) := hsub_r.trans hE3_norm
    _ = 4 * K0 * (lam / (2 * Real.pi * r ^ 3)) * (1 + lam / (2 * Real.pi * r)) +
          (4 / (2 * Real.pi) ^ 2) * T := by
          simp only [c, a, K0, T, hdist]; field_simp [Real.pi_ne_zero, hr_pos.ne']
    _ ≤ 8 * K0 * (lam / (2 * Real.pi * r ^ 3)) * (1 + lam / (2 * Real.pi * r)) +
          (32 / (2 * Real.pi) ^ 3) * T := by linarith
    _ = 8 * K0 * (lam / (2 * Real.pi * r ^ 3)) * (1 + lam / (2 * Real.pi * r)) +
          32 * K0 * (lam ^ 2 / ((2 * Real.pi) ^ 3 * r ^ 4)) *
            (1 + (lam / (2 * Real.pi * r)) ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- Uniform `sup_{k,m}` Lemma 1 Part 1 bound for arbitrary `(tPol, rPol) ≤ (3, 3)`. -/
theorem sup_norm_radiativeErrorMat_le (K M : ℕ) {tPol rPol : ℕ} (ht : tPol ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ : ℝ) {z₀ lam : ℝ} (hz : 0 < z₀) (hlam : 0 < lam) (xi : ℂ) :
    let d := dInf K M Δ_T x₀ y₀ z₀
    Finset.univ.sup' Finset.univ_nonempty
        (fun km : TxIdx K M ↦ ‖radiativeErrorMat ht hr Δ_T x₀ y₀ z₀ lam xi km.1.1 km.2.1‖) ≤
      8 * (‖xi‖ / lam) ^ 2 * (lam / (2 * Real.pi * d ^ 3)) * (1 + lam / (2 * Real.pi * d)) +
        32 * (‖xi‖ / lam) ^ 2 * (lam ^ 2 / ((2 * Real.pi) ^ 3 * d ^ 4)) *
          (1 + (lam / (2 * Real.pi * d)) ^ 2) := by
  dsimp only; rw [Finset.sup'_le_iff]
  exact fun km _ ↦ norm_radiativeErrorMat_le K M ht hr Δ_T x₀ y₀ hz hlam xi km

private lemma dInf_zero_zero (K M : ℕ) (Δ_T : ℝ) {z₀ : ℝ} (hz : 0 < z₀) :
    dInf K M Δ_T 0 0 z₀ = z₀ := by
  let km0 : TxIdx K M :=
    (⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  refine le_antisymm ?_ ?_
  · have h0 : elemDist Δ_T 0 0 z₀ km0.1.1 km0.2.1 = z₀ := by
      simp [km0, elemDist_def, distSq_def, Real.sqrt_sq hz.le]
    simpa [h0] using dInf_le K M Δ_T 0 0 z₀ km0
  · rw [dInf_def, Finset.le_inf'_iff]; intro km _
    rw [elemDist_def]
    refine (Real.sqrt_sq hz.le).symm.trans_le (Real.sqrt_le_sqrt ?_)
    rw [distSq_def]
    nlinarith [sq_nonneg ((km.1.1 : ℝ) * Δ_T - 0), sq_nonneg ((km.2.1 : ℝ) * Δ_T - 0)]

/-- **Case-1 Erratum (Lemma 1 Part 2 literal disproof)**: for every valid array size, spacing,
`z₀ > 0`, `λ > 0`, and `ξ ≠ 0`, `(x₀, y₀) = (0, 0)` gives `d_inf = z₀` and strictly violates the
printed `t_pol = 3` bound at `(k, m) = (0, 0)` with `r_pol = 3`. -/
theorem lemma_radiative_part2_literal_false (K M : ℕ) (Δ_T : ℝ) {z₀ lam : ℝ}
    (hz : 0 < z₀) (hlam : 0 < lam) {xi : ℂ} (hxi : xi ≠ 0) :
    let d := dInf K M Δ_T 0 0 z₀
    d = z₀ ∧
      (1 + 2 / Real.pi) * ‖xi‖ ^ 2 / (2 * Real.pi ^ 2 * d ^ 4) +
          ‖(lam : ℂ) * xi‖ ^ 2 / (2 * Real.pi ^ 5 * d ^ 6) <
        ‖radiativeErrorMat (by omega : 3 ≤ 3) (by omega : 3 ≤ 3)
          Δ_T 0 0 z₀ lam xi 0 0‖ := by
  have hd : dInf K M Δ_T 0 0 z₀ = z₀ := dInf_zero_zero K M Δ_T hz
  refine ⟨hd, ?_⟩
  have hr0 : elemDist Δ_T 0 0 z₀ 0 0 = z₀ := by simp [elemDist_def, distSq_def, Real.sqrt_sq hz.le]
  rw [hd, l2_opNorm_radiativeErrorMat_exact_three_three (by omega) (by omega) hz hlam, hr0]
  have hxi_pos : 0 < ‖xi‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxi)
  have hlamxi_pos : 0 < ‖(lam : ℂ) * xi‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne') hxi))
  have hc1 : (1 + 2 / Real.pi) / 2 < 1 := by
    have : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    linarith
  refine add_lt_add ?_ (div_lt_div_of_pos_left hlamxi_pos (by positivity) (by
    have := Real.pi_gt_three; nlinarith [mul_pos (pow_pos Real.pi_pos 4) (pow_pos hz 6)]))
  rw [show (1 + 2 / Real.pi) * ‖xi‖ ^ 2 / (2 * Real.pi ^ 2 * z₀ ^ 4) =
      ((1 + 2 / Real.pi) / 2) * (‖xi‖ ^ 2 / (Real.pi ^ 2 * z₀ ^ 4)) by ring]
  exact mul_lt_of_lt_one_left (by positivity) hc1

/-- Negation of the literal `t_pol = 3` Lemma 1 Part 2 universal inequality. -/
theorem not_forall_sup_norm_radiativeErrorMat_le_literal :
    ¬ ∀ (K M rPol : ℕ) (hr : rPol ≤ 3) (Δ_T x₀ y₀ z₀ lam : ℝ) (_ : 0 < z₀) (_ : 0 < lam)
        (xi : ℂ),
        Finset.univ.sup' Finset.univ_nonempty
          (fun km : TxIdx K M ↦
            ‖radiativeErrorMat (by omega : 3 ≤ 3) hr Δ_T x₀ y₀ z₀ lam xi km.1.1 km.2.1‖) ≤
          (1 + 2 / Real.pi) * ‖xi‖ ^ 2 / (2 * Real.pi ^ 2 * dInf K M Δ_T x₀ y₀ z₀ ^ 4) +
            ‖(lam : ℂ) * xi‖ ^ 2 / (2 * Real.pi ^ 5 * dInf K M Δ_T x₀ y₀ z₀ ^ 6) := by
  intro h; have hspec := h 0 0 3 (le_refl 3) 1 0 0 1 1 one_pos one_pos 1
  obtain ⟨_, hlt⟩ := lemma_radiative_part2_literal_false 0 0 1 one_pos one_pos one_ne_zero
  let km0 : TxIdx 0 0 := (⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
    ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hle := Finset.le_sup' (fun km : TxIdx 0 0 ↦
      ‖radiativeErrorMat (by omega : 3 ≤ 3) (le_refl 3) 1 0 0 1 1 1 km.1.1 km.2.1‖)
    (Finset.mem_univ km0)
  linarith

/-- Non-vacuity witness showing the standing hypotheses of Lemma 1 Part 2 are jointly inhabited
at `(K = 1, M = 1, Δ_T = 1/2, x₀ = 0, y₀ = 0, z₀ = 1, lam = 1, xi = 1)`. -/
theorem lemma_radiative_part2_nonvacuous :
    ∃ (K M : ℕ) (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ),
      0 < z₀ ∧ 0 < lam ∧ xi ≠ 0 ∧
        (1 + 2 / Real.pi) * ‖xi‖ ^ 2 /
            (2 * Real.pi ^ 2 * dInf K M Δ_T x₀ y₀ z₀ ^ 4) +
          ‖(lam : ℂ) * xi‖ ^ 2 / (2 * Real.pi ^ 5 * dInf K M Δ_T x₀ y₀ z₀ ^ 6) <
        ‖radiativeErrorMat (by omega : 3 ≤ 3) (by omega : 3 ≤ 3)
          Δ_T x₀ y₀ z₀ lam xi 0 0‖ :=
  ⟨1, 1, 1 / 2, 0, 0, 1, 1, 1, one_pos, one_pos, one_ne_zero,
    (lemma_radiative_part2_literal_false 1 1 (1 / 2) one_pos one_pos one_ne_zero).2⟩

/-- Sharp Lemma 1 Part 2 bound for `t_pol = 3` and `r_pol ≤ 3`:
`‖E_{k,m}^{3 × r_pol}‖ ≤ |ξ|^2 / (π^2 d_inf^4) + ‖λ ξ‖^2 / (4 π^4 d_inf^6)`. -/
theorem norm_radiativeErrorMat_le_of_tPol_three (K M : ℕ) {rPol : ℕ} (ht : 3 ≤ 3) (hr : rPol ≤ 3)
    (Δ_T x₀ y₀ : ℝ) {z₀ lam : ℝ} (hz : 0 < z₀) (hlam : 0 < lam) (xi : ℂ) (km : TxIdx K M) :
    let d := dInf K M Δ_T x₀ y₀ z₀
    ‖radiativeErrorMat ht hr Δ_T x₀ y₀ z₀ lam xi km.1.1 km.2.1‖ ≤
      ‖xi‖ ^ 2 / (Real.pi ^ 2 * d ^ 4) + ‖(lam : ℂ) * xi‖ ^ 2 / (4 * Real.pi ^ 4 * d ^ 6) := by
  dsimp only; set r := elemDist Δ_T x₀ y₀ z₀ km.1.1 km.2.1; set d := dInf K M Δ_T x₀ y₀ z₀
  have hd_pos : 0 < d := dInf_pos hz K M Δ_T x₀ y₀
  have hd_le : d ≤ r := dInf_le K M Δ_T x₀ y₀ z₀ km
  have hsub : ‖radiativeErrorMat ht hr Δ_T x₀ y₀ z₀ lam xi km.1.1 km.2.1‖ ≤
      ‖radiativeErrorMat ht (le_refl 3) Δ_T x₀ y₀ z₀ lam xi km.1.1 km.2.1‖ := by
    rw [radiativeErrorMat_tPol_three_eq_submatrix ht hr]
    exact Matrix.l2_opNorm_submatrix_le _ (Fin.castLE_injective hr) (Fin.castLE_injective hr)
  rw [l2_opNorm_radiativeErrorMat_exact_three_three ht (le_refl 3) hz hlam] at hsub
  have hpow4 : d ^ 4 ≤ r ^ 4 := by gcongr
  have hpow6 : d ^ 6 ≤ r ^ 6 := by gcongr
  refine hsub.trans (add_le_add ?_ ?_) <;> gcongr

/-- Uniform `sup_{k,m}` sharp Lemma 1 Part 2 bound for `t_pol = 3` and any `r_pol ≤ 3`. -/
theorem sup_norm_radiativeErrorMat_le_of_tPol_three (K M : ℕ) {rPol : ℕ} (ht : 3 ≤ 3)
    (hr : rPol ≤ 3) (Δ_T x₀ y₀ : ℝ) {z₀ lam : ℝ} (hz : 0 < z₀) (hlam : 0 < lam) (xi : ℂ) :
    let d := dInf K M Δ_T x₀ y₀ z₀
    Finset.univ.sup' Finset.univ_nonempty
        (fun km : TxIdx K M ↦ ‖radiativeErrorMat ht hr Δ_T x₀ y₀ z₀ lam xi km.1.1 km.2.1‖) ≤
      ‖xi‖ ^ 2 / (Real.pi ^ 2 * d ^ 4) + ‖(lam : ℂ) * xi‖ ^ 2 / (4 * Real.pi ^ 4 * d ^ 6) := by
  dsimp only; rw [Finset.sup'_le_iff]
  exact fun km _ ↦ norm_radiativeErrorMat_le_of_tPol_three K M ht hr Δ_T x₀ y₀ hz hlam xi km

/-- Repaired relaxed Lemma 1 Part 2 bound for `t_pol = 3`:
`‖E_{k,m}^{3 × r_pol}‖ ≤ (3 |ξ|^2) / (2 π^2 d_inf^4) + ‖λ ξ‖^2 / (4 π^4 d_inf^6)`. -/
theorem norm_radiativeErrorMat_le_repaired_of_tPol_three (K M : ℕ) {rPol : ℕ} (ht : 3 ≤ 3)
    (hr : rPol ≤ 3) (Δ_T x₀ y₀ : ℝ) {z₀ lam : ℝ} (hz : 0 < z₀) (hlam : 0 < lam)
    (xi : ℂ) (km : TxIdx K M) :
    let d := dInf K M Δ_T x₀ y₀ z₀
    ‖radiativeErrorMat ht hr Δ_T x₀ y₀ z₀ lam xi km.1.1 km.2.1‖ ≤
      (3 * ‖xi‖ ^ 2) / (2 * Real.pi ^ 2 * d ^ 4) +
        ‖(lam : ℂ) * xi‖ ^ 2 / (4 * Real.pi ^ 4 * d ^ 6) := by
  dsimp only
  have hsharp := norm_radiativeErrorMat_le_of_tPol_three K M ht hr Δ_T x₀ y₀ hz hlam xi km
  have hnn : 0 ≤ ‖xi‖ ^ 2 / (Real.pi ^ 2 * dInf K M Δ_T x₀ y₀ z₀ ^ 4) := by positivity
  linarith [show (3 * ‖xi‖ ^ 2) / (2 * Real.pi ^ 2 * dInf K M Δ_T x₀ y₀ z₀ ^ 4) =
    (3 / 2 : ℝ) * (‖xi‖ ^ 2 / (Real.pi ^ 2 * dInf K M Δ_T x₀ y₀ z₀ ^ 4)) by ring]

end Lemma1

/-! ### 4. Rotation Invariance, Full UPA Gramian Bound, and Remark 1 -/

section RotationGramianAndMultiRx

private lemma complexMap_mul_conjTranspose_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q * Qᵀ = 1) : Q.map Complex.ofReal * (Q.map Complex.ofReal)ᴴ = 1 := by
  ext i j; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, apply_ite] using
    congrArg (fun M : Matrix n n ℝ ↦ (M i j : ℂ)) hQ

private lemma complexMap_conjTranspose_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q * Qᵀ = 1) : (Q.map Complex.ofReal)ᴴ * Q.map Complex.ofReal = 1 := by
  ext i j; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, apply_ite] using
    congrArg (fun M : Matrix n n ℝ ↦ (M i j : ℂ)) (mul_eq_one_comm.mp hQ)

/-- Gramian conjugation identity `(Q H_{k,m}) (Q H_{k,m})^H = Q (H_{k,m} H_{k,m}^H) Q^H`. -/
theorem rotatedElemChannelMat_mul_conjTranspose_eq (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ) (k m : ℤ) :
    rotatedElemChannelMat Q Δ_T x₀ y₀ z₀ lam xi k m *
        (rotatedElemChannelMat Q Δ_T x₀ y₀ z₀ lam xi k m)ᴴ =
      Q.map Complex.ofReal *
        (elemChannelMat Δ_T x₀ y₀ z₀ lam xi k m *
          (elemChannelMat Δ_T x₀ y₀ z₀ lam xi k m)ᴴ) *
        (Q.map Complex.ofReal)ᴴ := by
  rw [rotatedElemChannelMat_def, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- Determinant invariance of `I + Γ` under orthogonal conjugation `Q Γ Q^H` (`Q * Qᵀ = 1`). -/
theorem det_one_add_conj_of_orthog {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q * Qᵀ = 1)
    (Γ : Matrix (Fin 3) (Fin 3) ℂ) :
    (1 + Q.map Complex.ofReal * Γ * (Q.map Complex.ofReal)ᴴ).det = (1 + Γ).det := by
  have h1 := complexMap_mul_conjTranspose_eq_one hQ
  have h2 := complexMap_conjTranspose_mul_eq_one hQ
  rw [show (1 : Matrix (Fin 3) (Fin 3) ℂ) + Q.map Complex.ofReal * Γ * (Q.map Complex.ofReal)ᴴ =
      Q.map Complex.ofReal * (1 + Γ) * (Q.map Complex.ofReal)ᴴ by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1]]
  exact Matrix.det_conj_of_mul_eq_one h1 h2

/-- Characteristic polynomial invariance under orthogonal conjugation (`Q * Qᵀ = 1`). -/
theorem charpoly_conj_of_orthog {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q * Qᵀ = 1)
    (Γ : Matrix (Fin 3) (Fin 3) ℂ) :
    (Q.map Complex.ofReal * Γ * (Q.map Complex.ofReal)ᴴ).charpoly = Γ.charpoly := by
  calc (Q.map Complex.ofReal * Γ * (Q.map Complex.ofReal)ᴴ).charpoly
      = ((Q.map Complex.ofReal)ᴴ * (Q.map Complex.ofReal * Γ)).charpoly :=
          Matrix.charpoly_mul_comm _ _
    _ = (((Q.map Complex.ofReal)ᴴ * Q.map Complex.ofReal) * Γ).charpoly := by rw [Matrix.mul_assoc]
    _ = Γ.charpoly := by rw [complexMap_conjTranspose_mul_eq_one hQ, Matrix.one_mul]

/-- Decreasing eigenvalue list invariance under orthogonal conjugation (`Q * Qᵀ = 1`). -/
theorem eigenvalues₀_conj_of_orthog {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q * Qᵀ = 1)
    {Γ : Matrix (Fin 3) (Fin 3) ℂ} (hΓ : Γ.IsHermitian) :
    let hQΓ : (Q.map Complex.ofReal * Γ * (Q.map Complex.ofReal)ᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hΓ.eq, Matrix.mul_assoc]
    hQΓ.eigenvalues₀ = hΓ.eigenvalues₀ := by
  intro hQΓ
  have hroots :
      Multiset.map ((RCLike.ofReal : ℝ → ℂ) ∘ hQΓ.eigenvalues₀) Finset.univ.val =
        Multiset.map ((RCLike.ofReal : ℝ → ℂ) ∘ hΓ.eigenvalues₀) Finset.univ.val := by
    rw [← Matrix.IsHermitian.roots_charpoly_eq_eigenvalues₀ hQΓ,
      ← Matrix.IsHermitian.roots_charpoly_eq_eigenvalues₀ hΓ, charpoly_conj_of_orthog hQ]
  have hms : Multiset.map hQΓ.eigenvalues₀ Finset.univ.val =
      Multiset.map hΓ.eigenvalues₀ Finset.univ.val := by
    simpa [Multiset.map_map, Function.comp_def] using congrArg (Multiset.map Complex.re) hroots
  have hle_count (f g : Fin 3 → ℝ) (hf : Antitone f) (hg : Antitone g)
      (heq : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) (k : Fin 3) :
      f k ≤ g k := by
    have hcnt : (Finset.univ.filter (fun i : Fin 3 ↦ f k ≤ f i)).card =
        (Finset.univ.filter (fun i : Fin 3 ↦ f k ≤ g i)).card := by
      have hc := congrArg (Multiset.countP (fun x : ℝ ↦ f k ≤ x)) heq
      rw [Multiset.countP_map, Multiset.countP_map] at hc
      rw [Finset.card_def, Finset.filter_val, Finset.card_def, Finset.filter_val]
      exact hc
    have hcard_iic : k.1 + 1 ≤ (Finset.univ.filter (fun i : Fin 3 ↦ f k ≤ g i)).card := by
      rw [← hcnt, ← Fin.card_Iic]
      exact Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf (Finset.mem_Iic.mp hi)⟩
    have hnot : ¬ ∀ i : Fin 3, f k ≤ g i → i < k := fun hall ↦ by
      have hcard2 := Finset.card_le_card (s := Finset.univ.filter (fun i : Fin 3 ↦ f k ≤ g i))
        (t := Finset.Iio k) fun i hi ↦ Finset.mem_Iio.mpr (hall i (Finset.mem_filter.mp hi).2)
      simp only [Fin.card_Iio] at hcard2; omega
    push Not at hnot; obtain ⟨i, hfi, hik⟩ := hnot; exact hfi.trans (hg hik)
  ext k; exact le_antisymm
    (hle_count _ _ hQΓ.eigenvalues₀_antitone hΓ.eigenvalues₀_antitone hms k)
    (hle_count _ _ hΓ.eigenvalues₀_antitone hQΓ.eigenvalues₀_antitone hms.symm k)

/-- Instantaneous MIMO capacity invariance under full-polarization receive rotation
(`Q * Qᵀ = 1`). -/
theorem mimoInstCapacity_conj_of_orthog {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q * Qᵀ = 1)
    (Γ : Matrix (Fin 3) (Fin 3) ℂ) :
    InformationTheory.mimoInstCapacity (Q.map Complex.ofReal * Γ * (Q.map Complex.ofReal)ᴴ) =
      InformationTheory.mimoInstCapacity Γ := by
  rw [InformationTheory.mimoInstCapacity_def, InformationTheory.mimoInstCapacity_def,
    det_one_add_conj_of_orthog hQ]

/-- Achievable rate `mimoRate` invariance under receive-frame rotation `Q` (`Q * Qᵀ = 1`). -/
theorem mimoRate_rotated_eq {c : ℕ} {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q * Qᵀ = 1)
    (H : Matrix (Fin 3) (Fin c) ℂ) (F : Matrix (Fin c) (Fin 3) ℂ) (σSq : ℝ) :
    mimoRate (Q.map Complex.ofReal * H) F σSq = mimoRate H F σSq := by
  rw [mimoRate_def, mimoRate_def]
  have hΓ : (σSq⁻¹ : ℂ) • ((Q.map Complex.ofReal * H) * F * Fᴴ * (Q.map Complex.ofReal * H)ᴴ) =
      Q.map Complex.ofReal * ((σSq⁻¹ : ℂ) • (H * F * Fᴴ * Hᴴ)) * (Q.map Complex.ofReal)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
  rw [hΓ, mimoInstCapacity_conj_of_orthog hQ]

/-- Single-element `mimoRate` invariance for `rotatedElemChannelMat Q` (`Q * Qᵀ = 1`). -/
theorem mimoRate_rotatedElemChannelMat_eq {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q * Qᵀ = 1)
    (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ) (k m : ℤ)
    (F : Matrix (Fin 3) (Fin 3) ℂ) (σSq : ℝ) :
    mimoRate (rotatedElemChannelMat Q Δ_T x₀ y₀ z₀ lam xi k m) F σSq =
      mimoRate (elemChannelMat Δ_T x₀ y₀ z₀ lam xi k m) F σSq := by
  rw [rotatedElemChannelMat_def]; exact mimoRate_rotated_eq hQ _ F σSq

/-- Exact identity `H^{t_pol × r_pol} (H^{t_pol × r_pol})^H - 𝒲^{t_pol × r_pol} =
∑_{k,m} E_{k,m}^{t_pol × r_pol}`. -/
theorem upaChannelMat_mul_conjTranspose_sub_radiativeGramian_eq (K M tPol rPol : ℕ)
    (ht : tPol ≤ 3) (hr : rPol ≤ 3) (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ) :
    upaChannelMat K M tPol rPol ht hr Δ_T x₀ y₀ z₀ lam xi *
          (upaChannelMat K M tPol rPol ht hr Δ_T x₀ y₀ z₀ lam xi)ᴴ -
        radiativeGramian K M tPol rPol ht hr Δ_T x₀ y₀ z₀ lam xi =
      ∑ km : TxIdx K M, radiativeErrorMat ht hr Δ_T x₀ y₀ z₀ lam xi km.1.1 km.2.1 := by
  ext i₁ i₂; rw [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, upaChannelMat_apply, radiativeGramian_def,
    radiativeErrorMat_def, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  rw [← Finset.sum_sub_distrib]

/-- Full UPA Gramian error bound: `‖H H^H - 𝒲‖ ≤ (2K + 1)(2M + 1) sup_{k,m} ‖E_{k,m}‖`. -/
theorem upaChannelMat_mul_conjTranspose_sub_radiativeGramian_norm_le (K M tPol rPol : ℕ)
    (ht : tPol ≤ 3) (hr : rPol ≤ 3) (Δ_T x₀ y₀ z₀ lam : ℝ) (xi : ℂ) :
    ‖upaChannelMat K M tPol rPol ht hr Δ_T x₀ y₀ z₀ lam xi *
          (upaChannelMat K M tPol rPol ht hr Δ_T x₀ y₀ z₀ lam xi)ᴴ -
        radiativeGramian K M tPol rPol ht hr Δ_T x₀ y₀ z₀ lam xi‖ ≤
      (((2 * K + 1) * (2 * M + 1) : ℕ) : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty
          (fun km : TxIdx K M ↦ ‖radiativeErrorMat ht hr Δ_T x₀ y₀ z₀ lam xi km.1.1 km.2.1‖) := by
  rw [upaChannelMat_mul_conjTranspose_sub_radiativeGramian_eq]
  let f : TxIdx K M → ℝ :=
    fun km ↦ ‖radiativeErrorMat ht hr Δ_T x₀ y₀ z₀ lam xi km.1.1 km.2.1‖
  have hsum : ∑ km : TxIdx K M, f km ≤
      ∑ _km : TxIdx K M, Finset.univ.sup' Finset.univ_nonempty f :=
    Finset.sum_le_sum fun km _ ↦ Finset.le_sup' f (Finset.mem_univ km)
  refine (norm_sum_le _ _).trans (hsum.trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, card_txIdx, nsmul_eq_mul]

/-- Entrywise Remark 1 (`rem:expand_signal_model`) Gramian formula for `multiRxChannelMat`. -/
theorem multiRxChannelMat_mul_conjTranspose_apply (N_r K M tPol rPol : ℕ) (ht : tPol ≤ 3)
    (hr : rPol ≤ 3) (Δ_T lam : ℝ) (xi : ℂ) (rxPos : Fin N_r → ℝ × ℝ × ℝ)
    (r₁ r₂ : Fin N_r) (i₁ i₂ : Fin rPol) :
    (multiRxChannelMat N_r K M tPol rPol ht hr Δ_T lam xi rxPos *
        (multiRxChannelMat N_r K M tPol rPol ht hr Δ_T lam xi rxPos)ᴴ)
        (r₁, i₁) (r₂, i₂) =
      ∑ km : TxIdx K M,
        (polSubmatrix ht hr (elemChannelMat Δ_T (rxPos r₁).1 (rxPos r₁).2.1
            (rxPos r₁).2.2 lam xi km.1.1 km.2.1) *
          (polSubmatrix ht hr (elemChannelMat Δ_T (rxPos r₂).1 (rxPos r₂).2.1
            (rxPos r₂).2.2 lam xi km.1.1 km.2.1))ᴴ) i₁ i₂ := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun km _ ↦ ?_; rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [Matrix.conjTranspose_apply, multiRxChannelMat_apply, upaChannelMat_apply]

/-- Remark 1 (`rem:expand_signal_model`) block Gramian identity for `H_multi H_multi^H`. -/
theorem multiRxChannelMat_block_gramian (N_r K M tPol rPol : ℕ) (ht : tPol ≤ 3)
    (hr : rPol ≤ 3) (Δ_T lam : ℝ) (xi : ℂ) (rxPos : Fin N_r → ℝ × ℝ × ℝ)
    (r₁ r₂ : Fin N_r) :
    (multiRxChannelMat N_r K M tPol rPol ht hr Δ_T lam xi rxPos *
        (multiRxChannelMat N_r K M tPol rPol ht hr Δ_T lam xi rxPos)ᴴ).submatrix
        (fun i ↦ (r₁, i)) (fun j ↦ (r₂, j)) =
      upaChannelMat K M tPol rPol ht hr Δ_T (rxPos r₁).1 (rxPos r₁).2.1
          (rxPos r₁).2.2 lam xi *
        (upaChannelMat K M tPol rPol ht hr Δ_T (rxPos r₂).1 (rxPos r₂).2.1
          (rxPos r₂).2.2 lam xi)ᴴ := by
  ext i₁ i₂; rw [Matrix.submatrix_apply, multiRxChannelMat_mul_conjTranspose_apply]
  symm; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun km _ ↦ ?_; rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.conjTranspose_apply, upaChannelMat_apply]

/-- Remark 1 (`rem:expand_signal_model`) diagonal block identity for `H_multi H_multi^H`. -/
theorem multiRxChannelMat_diag_block_eq (N_r K M tPol rPol : ℕ) (ht : tPol ≤ 3)
    (hr : rPol ≤ 3) (Δ_T lam : ℝ) (xi : ℂ) (rxPos : Fin N_r → ℝ × ℝ × ℝ) (r : Fin N_r) :
    (multiRxChannelMat N_r K M tPol rPol ht hr Δ_T lam xi rxPos *
        (multiRxChannelMat N_r K M tPol rPol ht hr Δ_T lam xi rxPos)ᴴ).submatrix
        (fun i ↦ (r, i)) (fun j ↦ (r, j)) =
      upaChannelMat K M tPol rPol ht hr Δ_T (rxPos r).1 (rxPos r).2.1 (rxPos r).2.2 lam xi *
        (upaChannelMat K M tPol rPol ht hr Δ_T (rxPos r).1 (rxPos r).2.1
          (rxPos r).2.2 lam xi)ᴴ :=
  multiRxChannelMat_block_gramian N_r K M tPol rPol ht hr Δ_T lam xi rxPos r r

end RotationGramianAndMultiRx

end Papers.arxiv_2410_08839

end
