module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Prasad Chakri Dhanakoti, "Stability of
   Cantilever-like Structures with Applications to Soft Robot Arms", arXiv:2407.07601 (v3),
   https://arxiv.org/abs/2407.07601, DOI: https://doi.org/10.1098/rspa.2024.0561. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07601.KirchhoffRod
public import Papers.arxiv_2407_07601.VariationalJacobi

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Exact Gradients and Hessians of Rod Directors and Quaternion Strains

First and second Fréchet derivatives of the normalized quaternion directors `director i q` and the
Euler-parameter angular strains `quatStrain j q q'` away from `q = 0`, together with their
continuity on `{uv | uv.1 ≠ 0} ×ˢ [0, l]`, for S. P. C. Dhanakoti, *Stability of Cantilever-like
Structures with Applications to Soft Robot Arms*, `arXiv:2407.07601v3`
(*Proc. R. Soc. A* **481**, 20240561, 2025).

## Main declarations

* Outer product helper `vecOuter` and Euclidean `Fin 4` norm derivative `hasFDerivAt_inv_dot_self`.
* Director gradient & Hessian matrices: `dirGradMat`, `dirGradMat_isSymm`,
  `dot_directorPoly_eq_half_quad`, `dirGradMat_two_mulVec`, `dirGradVec`, `dirHessMat`,
  `dirHessMat_isSymm`, `hasFDerivAt_dot_director`, `hasFDerivAt_dirGradVec`,
  `dirGradVec_dot_quatGen`.
* Quaternion strain gradients & Hessian: `quatStrainGradQ`, `quatStrainGradV`,
  `quatStrainHessianQQ`, `quatStrainHessianQQ_isSymm`, `hasFDerivAt_quatStrain`,
  `hasFDerivAt_quatStrainGradQ`, `hasFDerivAt_quatStrainGradV`.

## Source correspondence

Read against `Arxiv.tex` (`arXiv:2407.07601v3`), Section 3.2
(`\label{sec:Elastic_rods_Jacobi_condition}`, lines 470–540), providing the exact unprojected
Hessian ingredients for `\label{eqn:Energy_functional_}` and `\label{eqn:linearized_bcs}`.

## Formalization Notes
None in this module (exact Fréchet derivatives of the normalized directors and strains).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Matrix Set
open scoped Topology

namespace Papers.arxiv_2407_07601

/-! ### 1. Outer Products and Basic Quaternion Norm Derivatives -/

section OuterAndNorm

/-- Rank-one outer product matrix `(vecOuter a b)ᵢⱼ = aᵢ bⱼ`. -/
def vecOuter {m n : Type*} (a : m → ℝ) (b : n → ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ a i * b j

@[simp]
theorem vecOuter_apply {m n : Type*} (a : m → ℝ) (b : n → ℝ) (i : m) (j : n) :
    vecOuter a b i j = a i * b j := by rfl

theorem vecOuter_mulVec {m n : Type*} [Fintype n] (a : m → ℝ) (b v : n → ℝ) :
    vecOuter a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext i
  simp only [mulVec, dotProduct, vecOuter_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

@[simp]
theorem vecOuter_transpose {m n : Type*} (a : m → ℝ) (b : n → ℝ) :
    (vecOuter a b)ᵀ = vecOuter b a := by
  ext i j; simp [vecOuter_apply, mul_comm]

theorem vecOuter_self_isSymm {m : Type*} (a : m → ℝ) : (vecOuter a a).IsSymm :=
  vecOuter_transpose a a

theorem vecOuter_add_symm {m : Type*} (a b : m → ℝ) :
    (vecOuter a b + vecOuter b a).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, vecOuter_transpose, vecOuter_transpose, add_comm]

theorem dot_self_ne_zero_of_ne {n : ℕ} {q : Fin n → ℝ} (hq : q ≠ 0) : q ⬝ᵥ q ≠ 0 := by
  intro h; apply hq; ext i; by_contra hi
  have hpos : 0 < q i * q i := mul_self_pos.mpr hi
  have hle : q i * q i ≤ q ⬝ᵥ q :=
    Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (q j)) (Finset.mem_univ i)
  linarith

private lemma dotProduct_mulVec_isSymm {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsSymm) (u v : Fin p → ℝ) : (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

/-- Fréchet derivative of `x ↦ x · x` on `Fin 4 → ℝ`. -/
theorem hasFDerivAt_dot_self_fin4 (q : Fin 4 → ℝ) :
    HasFDerivAt (fun x : Fin 4 → ℝ ↦ x ⬝ᵥ x) ((2 : ℝ) • dotProductCLM q) q := by
  have hc : ∀ j : Fin 4,
      HasFDerivAt (fun x : Fin 4 → ℝ ↦ x j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j) q := fun _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) _).hasFDerivAt
  have hp : ∀ j : Fin 4, HasFDerivAt (fun x : Fin 4 → ℝ ↦ x j * x j)
      ((2 * q j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j) q := fun j ↦ by
    convert (hc j).mul (hc j) using 1; ext dq; simp; ring
  convert ((hp 0).add ((hp 1).add ((hp 2).add (hp 3)))) using 1
  · ext x; simp [dotProduct, Fin.sum_univ_four, add_assoc]
  · ext dq; simp [dotProductCLM_apply, dotProduct, Fin.sum_univ_four]; ring

/-- Fréchet derivative of `x ↦ (x · x)⁻¹` at any nonzero `q ∈ ℝ⁴`. -/
theorem hasFDerivAt_inv_dot_self_fin4 {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    HasFDerivAt (fun x : Fin 4 → ℝ ↦ (x ⬝ᵥ x)⁻¹)
      (dotProductCLM ((-(2 : ℝ) * (q ⬝ᵥ q)⁻¹ ^ 2) • q)) q := by
  have hcomp := (hasFDerivAt_inv (dot_self_ne_zero_of_ne hq)).comp
    (f := fun x : Fin 4 → ℝ ↦ x ⬝ᵥ x) q (hasFDerivAt_dot_self_fin4 q)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
  simp [ContinuousLinearMap.toSpanSingleton_apply, dotProductCLM_apply, smul_dotProduct,
    inv_pow]; ring

/-- Fréchet derivative of `(q, q') ↦ (Bⱼ q) · q'`. -/
theorem hasFDerivAt_quatGen_mulVec_dot (j : Fin 3) (q q' : Fin 4 → ℝ) :
    HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ (quatGen j *ᵥ uv.1) ⬝ᵥ uv.2)
      ((dotProductCLM (-(quatGen j *ᵥ q'))).coprod (dotProductCLM (quatGen j *ᵥ q))) (q, q') := by
  let fstL := ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)
  let sndL := ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)
  let Bmat : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := (Matrix.toLin' (quatGen j)).toContinuousLinearMap
  have hterm : ∀ a : Fin 4,
      HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ (quatGen j *ᵥ uv.1) a * uv.2 a)
        (q' a • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).comp
            (Bmat.comp fstL) +
          (quatGen j *ᵥ q) a •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).comp sndL)
        (q, q') := fun a ↦ by
    have h1 : HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ (quatGen j *ᵥ uv.1) a)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).comp
          (Bmat.comp fstL)) (q, q') :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).comp
        (Bmat.comp fstL)).hasFDerivAt
    have h2 : HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ uv.2 a)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).comp sndL) (q, q') :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).comp sndL).hasFDerivAt
    have hm := h1.mul h2
    refine hm.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dq'⟩ ↦ ?_)
    simp [smul_eq_mul]; ring
  have hsum := (hterm 0).add ((hterm 1).add ((hterm 2).add (hterm 3)))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun uv ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dq'⟩ ↦ ?_)
  · simp [dotProduct, Fin.sum_univ_four, add_assoc]
  · have hskew : (quatGen j *ᵥ dq) ⬝ᵥ q' = -(quatGen j *ᵥ q') ⬝ᵥ dq := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, quatGen_transpose, neg_mulVec,
        neg_dotProduct, dotProduct_comm]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      fstL, sndL, Bmat, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      coprod_apply, dotProductCLM_apply]
    simp only [dotProduct, Fin.sum_univ_four] at hskew ⊢
    linarith [hskew]

end OuterAndNorm

/-! ### 2. Normalized Director Gradients and Hessians -/

section DirectorHessians

/-- Constant symmetric `4 × 4` matrix representing the quadratic form
`w · directorPoly i q = (1 / 2) q · (dirGradMat i w *ᵥ q)`. -/
def dirGradMat : Fin 3 → (Fin 3 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ
  | 0, w => (2 : ℝ) • Matrix.of
      ![![w 0, w 1, w 2, 0], ![w 1, -w 0, 0, -w 2],
        ![w 2, 0, -w 0, w 1], ![0, -w 2, w 1, w 0] ]
  | 1, w => (2 : ℝ) • Matrix.of
      ![![-w 1, w 0, 0, w 2], ![w 0, w 1, w 2, 0],
        ![0, w 2, -w 1, -w 0], ![w 2, 0, -w 0, w 1] ]
  | 2, w => (2 : ℝ) • Matrix.of
      ![![-w 2, 0, w 0, -w 1], ![0, -w 2, w 1, w 0],
        ![w 0, w 1, w 2, 0], ![-w 1, w 0, 0, w 2] ]

theorem dirGradMat_zero_def (w : Fin 3 → ℝ) :
    dirGradMat 0 w = (2 : ℝ) • Matrix.of
      ![![w 0, w 1, w 2, 0], ![w 1, -w 0, 0, -w 2],
        ![w 2, 0, -w 0, w 1], ![0, -w 2, w 1, w 0] ] := by rfl

theorem dirGradMat_one_def (w : Fin 3 → ℝ) :
    dirGradMat 1 w = (2 : ℝ) • Matrix.of
      ![![-w 1, w 0, 0, w 2], ![w 0, w 1, w 2, 0],
        ![0, w 2, -w 1, -w 0], ![w 2, 0, -w 0, w 1] ] := by rfl

theorem dirGradMat_two_def (w : Fin 3 → ℝ) :
    dirGradMat 2 w = (2 : ℝ) • Matrix.of
      ![![-w 2, 0, w 0, -w 1], ![0, -w 2, w 1, w 0],
        ![w 0, w 1, w 2, 0], ![-w 1, w 0, 0, w 2] ] := by rfl

/-- `dirGradMat i w` is symmetric for every `i : Fin 3` and `w : Fin 3 → ℝ`. -/
theorem dirGradMat_isSymm (i : Fin 3) (w : Fin 3 → ℝ) : (dirGradMat i w).IsSymm := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [dirGradMat_zero_def, dirGradMat_one_def, dirGradMat_two_def]

/-- Quadratic-form representation `w · directorPoly i q = (1 / 2) q · (dirGradMat i w *ᵥ q)`. -/
theorem dot_directorPoly_eq_half_quad (i : Fin 3) (w : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    w ⬝ᵥ directorPoly i q = (1 / 2 : ℝ) * (q ⬝ᵥ (dirGradMat i w *ᵥ q)) := by
  fin_cases i <;>
    simp [directorPoly_zero_def, directorPoly_one_def, directorPoly_two_def,
      dirGradMat_zero_def, dirGradMat_one_def, dirGradMat_two_def, dotProduct, mulVec,
      Fin.sum_univ_three, Fin.sum_univ_four] <;> ring

/-- `dirGradMat 2 w *ᵥ q` coincides with `(director3JacobianMatrix q)ᵀ *ᵥ w`. -/
theorem dirGradMat_two_mulVec (w : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    dirGradMat 2 w *ᵥ q = (director3JacobianMatrix q)ᵀ *ᵥ w := by
  ext i; fin_cases i <;>
    simp [dirGradMat_two_def, director3JacobianMatrix_def, mulVec, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_four] <;> ring

/-- Fréchet derivative of `q ↦ w · directorPoly i q`. -/
theorem hasFDerivAt_dot_directorPoly (i : Fin 3) (w : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    HasFDerivAt (fun x : Fin 4 → ℝ ↦ w ⬝ᵥ directorPoly i x)
      (dotProductCLM (dirGradMat i w *ᵥ q)) q := by
  have hc : ∀ j : Fin 4,
      HasFDerivAt (fun x : Fin 4 → ℝ ↦ x j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j) q := fun _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) _).hasFDerivAt
  have hterm : ∀ r c : Fin 4,
      HasFDerivAt (fun x : Fin 4 → ℝ ↦ dirGradMat i w r c * (x r * x c))
        (dirGradMat i w r c •
          (q c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) r +
            q r • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) c)) q :=
    fun r c ↦ (((hc r).mul (hc c)).const_mul (dirGradMat i w r c)).congr_fderiv (by
      ext dq; simp; ring)
  have hrow : ∀ r : Fin 4,
      HasFDerivAt (fun x : Fin 4 → ℝ ↦ ∑ c : Fin 4, dirGradMat i w r c * (x r * x c))
        (∑ c : Fin 4, dirGradMat i w r c •
          (q c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) r +
            q r • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) c)) q :=
    fun r ↦ (((hterm r 0).add ((hterm r 1).add ((hterm r 2).add (hterm r 3)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [Fin.sum_univ_four, add_assoc])).congr_fderiv
      (ContinuousLinearMap.ext fun dq ↦ by simp [Fin.sum_univ_four, add_assoc])
  have hsum := ((hrow 0).add ((hrow 1).add ((hrow 2).add (hrow 3)))).const_mul (1 / 2 : ℝ)
  have hsym := (dirGradMat_isSymm i w).eq
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun dq ↦ ?_)
  · rw [dot_directorPoly_eq_half_quad]
    simp [dotProduct, mulVec, Fin.sum_univ_four]; ring
  · have hsym' : ∀ r c : Fin 4, dirGradMat i w r c = dirGradMat i w c r := fun r c ↦
      congrFun (congrFun hsym c) r
    simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      dotProductCLM_apply, Fin.sum_univ_four]
    simp only [dotProduct, mulVec, Fin.sum_univ_four]
    rw [hsym' 0 1, hsym' 0 2, hsym' 0 3, hsym' 1 2, hsym' 1 3, hsym' 2 3]
    ring

/-- Gradient `∇_q (w · director i q)` for `q ≠ 0`. -/
def dirGradVec (i : Fin 3) (w : Fin 3 → ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (q ⬝ᵥ q)⁻¹ • (dirGradMat i w *ᵥ q) -
    (2 * (q ⬝ᵥ q)⁻¹ ^ 2 * (w ⬝ᵥ directorPoly i q)) • q

theorem dirGradVec_def (i : Fin 3) (w : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    dirGradVec i w q = (q ⬝ᵥ q)⁻¹ • (dirGradMat i w *ᵥ q) -
      (2 * (q ⬝ᵥ q)⁻¹ ^ 2 * (w ⬝ᵥ directorPoly i q)) • q := by rfl

/-- Exact symmetric `4 × 4` Hessian matrix `∇²_q (w · director i q)` for `q ≠ 0`. -/
def dirHessMat (i : Fin 3) (w : Fin 3 → ℝ) (q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let φ := (q ⬝ᵥ q)⁻¹
  let v := dirGradMat i w *ᵥ q
  let p := w ⬝ᵥ directorPoly i q
  φ • dirGradMat i w - (2 * φ ^ 2) • (vecOuter v q + vecOuter q v) -
    (2 * φ ^ 2 * p) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + (8 * φ ^ 3 * p) • vecOuter q q

theorem dirHessMat_def (i : Fin 3) (w : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    dirHessMat i w q =
      (q ⬝ᵥ q)⁻¹ • dirGradMat i w -
        (2 * (q ⬝ᵥ q)⁻¹ ^ 2) • (vecOuter (dirGradMat i w *ᵥ q) q +
          vecOuter q (dirGradMat i w *ᵥ q)) -
        (2 * (q ⬝ᵥ q)⁻¹ ^ 2 * (w ⬝ᵥ directorPoly i q)) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
        (8 * (q ⬝ᵥ q)⁻¹ ^ 3 * (w ⬝ᵥ directorPoly i q)) • vecOuter q q := by rfl

/-- `dirHessMat i w q` is symmetric for every `i`, `w`, and `q`. -/
theorem dirHessMat_isSymm (i : Fin 3) (w : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    (dirHessMat i w q).IsSymm := by
  rw [Matrix.IsSymm, dirHessMat_def]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, (dirGradMat_isSymm i w).eq,
    (vecOuter_add_symm (dirGradMat i w *ᵥ q) q).eq, (vecOuter_self_isSymm q).eq]

/-- Fréchet derivative of `q ↦ w · director i q` at `q ≠ 0`. -/
theorem hasFDerivAt_dot_director (i : Fin 3) (w : Fin 3 → ℝ) {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    HasFDerivAt (fun x : Fin 4 → ℝ ↦ w ⬝ᵥ director i x) (dotProductCLM (dirGradVec i w q)) q := by
  have hfun : (fun x : Fin 4 → ℝ ↦ w ⬝ᵥ director i x) =
      fun x ↦ (x ⬝ᵥ x)⁻¹ * (w ⬝ᵥ directorPoly i x) := funext fun x ↦ by
    simp [director_def, dotProduct_smul, smul_eq_mul]
  rw [hfun]
  refine ((hasFDerivAt_inv_dot_self_fin4 hq).mul
    (hasFDerivAt_dot_directorPoly i w q)).congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
  simp [dirGradVec_def, dotProductCLM_apply, smul_dotProduct, sub_dotProduct,
    dotProduct_mulVec_isSymm (dirGradMat_isSymm i w) q dq]
  ring

/-- Fréchet derivative of `q ↦ dirGradVec i w q` at `q ≠ 0`. -/
theorem hasFDerivAt_dirGradVec (i : Fin 3) (w : Fin 3 → ℝ) {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    HasFDerivAt (dirGradVec i w) (mulVecCLM (dirHessMat i w q)) q := by
  have hφ := hasFDerivAt_inv_dot_self_fin4 hq
  have hp := hasFDerivAt_dot_directorPoly i w q
  have hlin : HasFDerivAt (fun x : Fin 4 → ℝ ↦ dirGradMat i w *ᵥ x)
      (Matrix.toLin' (dirGradMat i w)).toContinuousLinearMap q :=
    (Matrix.toLin' (dirGradMat i w)).toContinuousLinearMap.hasFDerivAt
  have h1 := hφ.smul hlin
  have hφ2 := hφ.pow 2
  have hcoeff := (hφ2.const_mul 2).mul hp
  have h2 := hcoeff.smul (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)).hasFDerivAt
  refine ((h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun dq ↦ ?_)
  · simp [dirGradVec_def, mul_assoc]
  · ext a
    simp only [sub_apply, add_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, coe_id', id_eq, dotProductCLM_apply, smul_dotProduct, mulVecCLM_apply,
      dirHessMat_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec,
      vecOuter_mulVec, smulRight_apply]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, pow_succ,
      pow_zero, one_mul]
    ring

private lemma dirGradMat_mulVec_dot_quatGen (i k : Fin 3) (w : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    (q ⬝ᵥ q) * ((dirGradMat i w *ᵥ q) ⬝ᵥ (quatGen k *ᵥ q)) =
      2 * (w ⬝ᵥ crossProduct (directorPoly k q) (directorPoly i q)) := by
  fin_cases i <;> fin_cases k <;>
    simp [dirGradMat_zero_def, dirGradMat_one_def, dirGradMat_two_def,
      directorPoly_zero_def, directorPoly_one_def, directorPoly_two_def,
      quatGen_zero_def, quatGen_one_def, quatGen_two_def,
      crossProduct, mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four] <;> ring

/-- Pairing `dirGradVec i w q` with `Bₖ q` recovers `2 * (w · (dₖ(q) × dᵢ(q)))`. -/
theorem dirGradVec_dot_quatGen {i k : Fin 3} (w : Fin 3 → ℝ) {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    dirGradVec i w q ⬝ᵥ (quatGen k *ᵥ q) =
      2 * (w ⬝ᵥ crossProduct (director k q) (director i q)) := by
  have hq2 : q ⬝ᵥ q ≠ 0 := dot_self_ne_zero_of_ne hq
  rw [dirGradVec_def, sub_dotProduct, smul_dotProduct, smul_dotProduct,
    dotProduct_comm _ q, dot_quatGen_self, smul_zero, sub_zero, smul_eq_mul]
  have hdir : (dirGradMat i w *ᵥ q) ⬝ᵥ (quatGen k *ᵥ q) =
      2 * (q ⬝ᵥ q) * (w ⬝ᵥ crossProduct (director k q) (director i q)) := by
    have h1 := dirGradMat_mulVec_dot_quatGen i k w q
    rw [director_def, director_def]
    simp only [map_smul, LinearMap.smul_apply, dotProduct_smul, smul_eq_mul] at h1 ⊢
    calc (dirGradMat i w *ᵥ q) ⬝ᵥ (quatGen k *ᵥ q)
        = (q ⬝ᵥ q)⁻¹ * ((q ⬝ᵥ q) * ((dirGradMat i w *ᵥ q) ⬝ᵥ (quatGen k *ᵥ q))) := by
          field_simp [hq2]
      _ = (q ⬝ᵥ q)⁻¹ * (2 * (w ⬝ᵥ crossProduct (directorPoly k q) (directorPoly i q))) := by
          rw [h1]
      _ = 2 * (q ⬝ᵥ q) * ((q ⬝ᵥ q)⁻¹ * ((q ⬝ᵥ q)⁻¹ *
          (w ⬝ᵥ crossProduct (directorPoly k q) (directorPoly i q)))) := by
          field_simp [hq2]
  rw [hdir]; field_simp [hq2]

end DirectorHessians

/-! ### 3. Quaternion Strain Gradients and Hessians -/

section StrainHessians

/-- Gradient `∇_q uⱼ(q, q')` of `quatStrain j q q'` with respect to `q` for `q ≠ 0`. -/
def quatStrainGradQ (j : Fin 3) (q q' : Fin 4 → ℝ) : Fin 4 → ℝ :=
  -((2 * (q ⬝ᵥ q)⁻¹) • (quatGen j *ᵥ q')) -
    (2 * (q ⬝ᵥ q)⁻¹ * quatStrain j q q') • q

theorem quatStrainGradQ_def (j : Fin 3) (q q' : Fin 4 → ℝ) :
    quatStrainGradQ j q q' =
      -((2 * (q ⬝ᵥ q)⁻¹) • (quatGen j *ᵥ q')) -
        (2 * (q ⬝ᵥ q)⁻¹ * quatStrain j q q') • q := by rfl

/-- Gradient `∇_{q'} uⱼ(q, q') = (2 / |q|²) Bⱼ q` of `quatStrain j q q'` with respect to `q'`. -/
def quatStrainGradV (j : Fin 3) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (2 * (q ⬝ᵥ q)⁻¹) • (quatGen j *ᵥ q)

theorem quatStrainGradV_def (j : Fin 3) (q : Fin 4 → ℝ) :
    quatStrainGradV j q = (2 * (q ⬝ᵥ q)⁻¹) • (quatGen j *ᵥ q) := by rfl

/-- Symmetric `4 × 4` Hessian `∇²_{qq} uⱼ(q, q')` of `quatStrain j q q'` with respect to `q`. -/
def quatStrainHessianQQ (j : Fin 3) (q q' : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let φ := (q ⬝ᵥ q)⁻¹
  let u := quatStrain j q q'
  (4 * φ ^ 2) • (vecOuter (quatGen j *ᵥ q') q + vecOuter q (quatGen j *ᵥ q')) +
    (8 * φ ^ 2 * u) • vecOuter q q - (2 * φ * u) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

theorem quatStrainHessianQQ_def (j : Fin 3) (q q' : Fin 4 → ℝ) :
    quatStrainHessianQQ j q q' =
      (4 * (q ⬝ᵥ q)⁻¹ ^ 2) • (vecOuter (quatGen j *ᵥ q') q + vecOuter q (quatGen j *ᵥ q')) +
        (8 * (q ⬝ᵥ q)⁻¹ ^ 2 * quatStrain j q q') • vecOuter q q -
        (2 * (q ⬝ᵥ q)⁻¹ * quatStrain j q q') • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by rfl

/-- `quatStrainHessianQQ j q q'` is symmetric. -/
theorem quatStrainHessianQQ_isSymm (j : Fin 3) (q q' : Fin 4 → ℝ) :
    (quatStrainHessianQQ j q q').IsSymm := by
  rw [Matrix.IsSymm, quatStrainHessianQQ_def]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, (vecOuter_add_symm (quatGen j *ᵥ q') q).eq,
    (vecOuter_self_isSymm q).eq]

/-- Fréchet derivative of `(q, q') ↦ quatStrain j q q'` away from `q = 0`. -/
theorem hasFDerivAt_quatStrain (j : Fin 3) {q : Fin 4 → ℝ} (hq : q ≠ 0) (q' : Fin 4 → ℝ) :
    HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ quatStrain j uv.1 uv.2)
      ((dotProductCLM (quatStrainGradQ j q q')).coprod (dotProductCLM (quatStrainGradV j q)))
      (q, q') := by
  have hφ := (hasFDerivAt_inv_dot_self_fin4 hq).comp (q, q')
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin 4 → ℝ) (F := Fin 4 → ℝ))
  have hprod := (hφ.const_mul 2).mul (hasFDerivAt_quatGen_mulVec_dot j q q')
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun uv ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dq'⟩ ↦ ?_)
  · simp [quatStrain_apply, div_eq_mul_inv, mul_assoc]
  · simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, coprod_apply, dotProductCLM_apply,
      quatStrainGradQ_def, quatStrainGradV_def, sub_dotProduct, neg_dotProduct, smul_dotProduct,
      quatStrain_apply, div_eq_mul_inv]
    rw [dotProduct_comm q dq]
    ring

/-- Fréchet derivative of `(q, q') ↦ quatStrainGradQ j q q'` away from `q = 0`. -/
theorem hasFDerivAt_quatStrainGradQ (j : Fin 3) {q : Fin 4 → ℝ} (hq : q ≠ 0) (q' : Fin 4 → ℝ) :
    HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ quatStrainGradQ j uv.1 uv.2)
      ((mulVecCLM (quatStrainHessianQQ j q q')).coprod
        (mulVecCLM (-(2 * (q ⬝ᵥ q)⁻¹) • quatGen j -
          (2 * (q ⬝ᵥ q)⁻¹) • vecOuter q (quatStrainGradV j q)))) (q, q') := by
  let sndL := ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)
  have hφ := (hasFDerivAt_inv_dot_self_fin4 hq).comp (q, q')
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin 4 → ℝ) (F := Fin 4 → ℝ))
  have hBq' : HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ quatGen j *ᵥ uv.2)
      ((Matrix.toLin' (quatGen j)).toContinuousLinearMap.comp sndL) (q, q') :=
    ((Matrix.toLin' (quatGen j)).toContinuousLinearMap.comp sndL).hasFDerivAt
  have h1 := ((hφ.const_mul 2).smul hBq').neg
  have h2 := ((hφ.const_mul 2).mul (hasFDerivAt_quatStrain j hq q')).smul
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin 4 → ℝ) (F := Fin 4 → ℝ))
  refine ((h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun uv ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dq'⟩ ↦ ?_)
  · simp [quatStrainGradQ_def]
  · ext a
    simp only [sub_apply, neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Function.comp_apply, sndL, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, coprod_apply, dotProductCLM_apply,
      mulVecCLM_apply, quatStrainHessianQQ_def, Matrix.add_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, one_mulVec, vecOuter_mulVec, smul_dotProduct,
      quatStrainGradQ_def, quatStrainGradV_def, smulRight_apply]
    simp only [sub_dotProduct, neg_dotProduct, smul_dotProduct, Pi.sub_apply, Pi.neg_apply,
      Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Fréchet derivative of `(q, q') ↦ quatStrainGradV j q` away from `q = 0`. -/
theorem hasFDerivAt_quatStrainGradV (j : Fin 3) {q : Fin 4 → ℝ} (hq : q ≠ 0) (q' : Fin 4 → ℝ) :
    HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ quatStrainGradV j uv.1)
      ((mulVecCLM ((2 * (q ⬝ᵥ q)⁻¹) • quatGen j -
        (2 * (q ⬝ᵥ q)⁻¹) • vecOuter (quatStrainGradV j q) q)).coprod 0) (q, q') := by
  let fstL := ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)
  have hφ := (hasFDerivAt_inv_dot_self_fin4 hq).comp (q, q')
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin 4 → ℝ) (F := Fin 4 → ℝ))
  have hBq : HasFDerivAt (fun uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ quatGen j *ᵥ uv.1)
      ((Matrix.toLin' (quatGen j)).toContinuousLinearMap.comp fstL) (q, q') :=
    ((Matrix.toLin' (quatGen j)).toContinuousLinearMap.comp fstL).hasFDerivAt
  refine (((hφ.const_mul 2).smul hBq).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun uv ↦ by simp [quatStrainGradV_def])).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dq'⟩ ↦ ?_)
  ext a
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply, fstL,
    ContinuousLinearMap.coe_fst', LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    coprod_apply, zero_apply, dotProductCLM_apply, mulVecCLM_apply, Matrix.sub_mulVec,
    Matrix.smul_mulVec, vecOuter_mulVec, quatStrainGradV_def, smul_dotProduct, smul_eq_mul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smulRight_apply]
  ring

end StrainHessians

/-! ### 4. Joint Continuity on `{uv | uv.1 ≠ 0} ×ˢ [0, l]` -/

section OmegaContinuity

theorem continuousOn_inv_dot_omega (l : ℝ) :
    ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ (x.1.1 ⬝ᵥ x.1.1)⁻¹)
      ({uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) | uv.1 ≠ 0} ×ˢ Icc 0 l) := by
  let Ωs := ({uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) | uv.1 ≠ 0} ×ˢ Icc (0 : ℝ) l)
  have hfst : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ x.1.1) Ωs :=
    (continuous_fst.comp continuous_fst).continuousOn
  have hdot : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ x.1.1 ⬝ᵥ x.1.1) Ωs :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      ((continuousOn_pi.1 hfst) i).mul ((continuousOn_pi.1 hfst) i)
  exact hdot.inv₀ fun x hx ↦ dot_self_ne_zero_of_ne hx.1

theorem continuousOn_quatStrain_omega (l : ℝ) (j : Fin 3) :
    ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ quatStrain j x.1.1 x.1.2)
      ({uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) | uv.1 ≠ 0} ×ˢ Icc 0 l) := by
  let Ωs := ({uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) | uv.1 ≠ 0} ×ˢ Icc (0 : ℝ) l)
  have hfst : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ x.1.1) Ωs :=
    (continuous_fst.comp continuous_fst).continuousOn
  have hsnd : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ x.1.2) Ωs :=
    (continuous_snd.comp continuous_fst).continuousOn
  have hBq : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ quatGen j *ᵥ x.1.1) Ωs :=
    continuousOn_pi.2 fun a ↦ continuousOn_finsetSum Finset.univ fun b _ ↦
      continuousOn_const.mul ((continuousOn_pi.1 hfst) b)
  have hdot : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
      (quatGen j *ᵥ x.1.1) ⬝ᵥ x.1.2) Ωs :=
    continuousOn_finsetSum Finset.univ fun a _ ↦
      ((continuousOn_pi.1 hBq) a).mul ((continuousOn_pi.1 hsnd) a)
  rw [show (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ quatStrain j x.1.1 x.1.2) =
      fun x ↦ (2 * (x.1.1 ⬝ᵥ x.1.1)⁻¹) * ((quatGen j *ᵥ x.1.1) ⬝ᵥ x.1.2) from
    funext fun x ↦ by simp [quatStrain_apply, div_eq_mul_inv]]
  exact (continuousOn_const.mul (continuousOn_inv_dot_omega l)).mul hdot

theorem continuousOn_vecOuter {α m n : Type*} [TopologicalSpace α]
    [Finite m] [Finite n] {S : Set α} {a : α → m → ℝ} {b : α → n → ℝ}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) :
    ContinuousOn (fun x ↦ vecOuter (a x) (b x)) S := by
  have : Fintype m := Fintype.ofFinite m; have : Fintype n := Fintype.ofFinite n
  exact continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
    ((continuousOn_pi.1 ha) i).mul ((continuousOn_pi.1 hb) j)

theorem continuousOn_quatStrainGradQ_omega (l : ℝ) (j : Fin 3) :
    ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ quatStrainGradQ j x.1.1 x.1.2)
      ({uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) | uv.1 ≠ 0} ×ˢ Icc 0 l) := by
  let Ωs := ({uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) | uv.1 ≠ 0} ×ˢ Icc (0 : ℝ) l)
  have hfst : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ x.1.1) Ωs :=
    (continuous_fst.comp continuous_fst).continuousOn
  have hsnd : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ x.1.2) Ωs :=
    (continuous_snd.comp continuous_fst).continuousOn
  have hBq' : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ quatGen j *ᵥ x.1.2) Ωs :=
    continuousOn_pi.2 fun a ↦ continuousOn_finsetSum Finset.univ fun b _ ↦
      continuousOn_const.mul ((continuousOn_pi.1 hsnd) b)
  rw [show (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ quatStrainGradQ j x.1.1 x.1.2) =
      fun x ↦ -((2 * (x.1.1 ⬝ᵥ x.1.1)⁻¹) • (quatGen j *ᵥ x.1.2)) -
        (2 * (x.1.1 ⬝ᵥ x.1.1)⁻¹ * quatStrain j x.1.1 x.1.2) • x.1.1 from
    funext fun x ↦ quatStrainGradQ_def j x.1.1 x.1.2]
  exact ((continuousOn_const.mul (continuousOn_inv_dot_omega l)).smul hBq').neg.sub
    (((continuousOn_const.mul (continuousOn_inv_dot_omega l)).mul
      (continuousOn_quatStrain_omega l j)).smul hfst)

theorem continuousOn_quatStrainGradV_omega (l : ℝ) (j : Fin 3) :
    ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ quatStrainGradV j x.1.1)
      ({uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) | uv.1 ≠ 0} ×ˢ Icc 0 l) := by
  let Ωs := ({uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) | uv.1 ≠ 0} ×ˢ Icc (0 : ℝ) l)
  have hfst : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ x.1.1) Ωs :=
    (continuous_fst.comp continuous_fst).continuousOn
  have hBq : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ quatGen j *ᵥ x.1.1) Ωs :=
    continuousOn_pi.2 fun a ↦ continuousOn_finsetSum Finset.univ fun b _ ↦
      continuousOn_const.mul ((continuousOn_pi.1 hfst) b)
  rw [show (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ quatStrainGradV j x.1.1) =
      fun x ↦ (2 * (x.1.1 ⬝ᵥ x.1.1)⁻¹) • (quatGen j *ᵥ x.1.1) from
    funext fun x ↦ quatStrainGradV_def j x.1.1]
  exact (continuousOn_const.mul (continuousOn_inv_dot_omega l)).smul hBq

theorem continuousOn_dirGradVec_omega (l : ℝ) (i : Fin 3) (w : Fin 3 → ℝ) :
    ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ dirGradVec i w x.1.1)
      ({uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) | uv.1 ≠ 0} ×ˢ Icc 0 l) := by
  let Ωs := ({uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) | uv.1 ≠ 0} ×ˢ Icc (0 : ℝ) l)
  have hfst : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ x.1.1) Ωs :=
    (continuous_fst.comp continuous_fst).continuousOn
  have hAq : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
      dirGradMat i w *ᵥ x.1.1) Ωs :=
    continuousOn_pi.2 fun a ↦ continuousOn_finsetSum Finset.univ fun b _ ↦
      continuousOn_const.mul ((continuousOn_pi.1 hfst) b)
  have hp : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
      w ⬝ᵥ directorPoly i x.1.1) Ωs := by
    simp_rw [dot_directorPoly_eq_half_quad]
    exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun a _ ↦
      ((continuousOn_pi.1 hfst) a).mul ((continuousOn_pi.1 hAq) a))
  rw [show (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ dirGradVec i w x.1.1) =
      fun x ↦ (x.1.1 ⬝ᵥ x.1.1)⁻¹ • (dirGradMat i w *ᵥ x.1.1) -
        (2 * (x.1.1 ⬝ᵥ x.1.1)⁻¹ ^ 2 * (w ⬝ᵥ directorPoly i x.1.1)) • x.1.1 from
    funext fun x ↦ dirGradVec_def i w x.1.1]
  exact ((continuousOn_inv_dot_omega l).smul hAq).sub
    (((continuousOn_const.mul ((continuousOn_inv_dot_omega l).pow 2)).mul hp).smul hfst)

theorem continuousOn_dirHessMat_omega (l : ℝ) (i : Fin 3) (w : Fin 3 → ℝ) :
    ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ dirHessMat i w x.1.1)
      ({uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) | uv.1 ≠ 0} ×ˢ Icc 0 l) := by
  let Ωs := ({uv : (Fin 4 → ℝ) × (Fin 4 → ℝ) | uv.1 ≠ 0} ×ˢ Icc (0 : ℝ) l)
  have hfst : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ x.1.1) Ωs :=
    (continuous_fst.comp continuous_fst).continuousOn
  have hAq : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
      dirGradMat i w *ᵥ x.1.1) Ωs :=
    continuousOn_pi.2 fun a ↦ continuousOn_finsetSum Finset.univ fun b _ ↦
      continuousOn_const.mul ((continuousOn_pi.1 hfst) b)
  have hp : ContinuousOn (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦
      w ⬝ᵥ directorPoly i x.1.1) Ωs := by
    simp_rw [dot_directorPoly_eq_half_quad]
    exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun a _ ↦
      ((continuousOn_pi.1 hfst) a).mul ((continuousOn_pi.1 hAq) a))
  have hφ := continuousOn_inv_dot_omega l
  rw [show (fun x : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × ℝ ↦ dirHessMat i w x.1.1) =
      fun x ↦ (x.1.1 ⬝ᵥ x.1.1)⁻¹ • dirGradMat i w -
        (2 * (x.1.1 ⬝ᵥ x.1.1)⁻¹ ^ 2) • (vecOuter (dirGradMat i w *ᵥ x.1.1) x.1.1 +
          vecOuter x.1.1 (dirGradMat i w *ᵥ x.1.1)) -
        (2 * (x.1.1 ⬝ᵥ x.1.1)⁻¹ ^ 2 * (w ⬝ᵥ directorPoly i x.1.1)) •
          (1 : Matrix (Fin 4) (Fin 4) ℝ) +
        (8 * (x.1.1 ⬝ᵥ x.1.1)⁻¹ ^ 3 * (w ⬝ᵥ directorPoly i x.1.1)) • vecOuter x.1.1 x.1.1 from
    funext fun x ↦ dirHessMat_def i w x.1.1]
  refine (((hφ.smul continuousOn_const).sub ((continuousOn_const.mul (hφ.pow 2)).smul
    ((continuousOn_vecOuter hAq hfst).add (continuousOn_vecOuter hfst hAq)))).sub
    (((continuousOn_const.mul (hφ.pow 2)).mul hp).smul continuousOn_const)).add
    (((continuousOn_const.mul (hφ.pow 3)).mul hp).smul (continuousOn_vecOuter hfst hfst))

end OmegaContinuity

end Papers.arxiv_2407_07601
