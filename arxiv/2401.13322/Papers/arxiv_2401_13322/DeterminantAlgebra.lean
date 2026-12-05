module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, Marco Vianello,
   "Polynomial-free unisolvence of polyharmonic splines with odd exponent by random sampling",
   arXiv:2401.13322, https://arxiv.org/abs/2401.13322. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Topology.Instances.Matrix

/-!
# Determinant Algebra for Polynomial-Free Polyharmonic Spline Interpolation

This module develops the finite-dimensional matrix and determinant identities underlying the
inductive bordered-determinant argument for polynomial-free polyharmonic spline interpolation:

1. **General kernel interpolation matrices (`kernelInterpMatrix`)**: the asymmetric matrix
   $V(\phi_1, \dots, \phi_n; y_1, \dots, y_n)_{i,j} = \Phi_\ell(y_i, c_j)$, its specialization
   to `RadialBasis.phsKernelMatrix` when $y = c = x$, transpose symmetry, and the $2 \times 2$
   determinant formula $-\Phi_\ell(x_1, x_0)^2$.
2. **Shifted subdeterminants (`subDet`)**: the minor
   $\delta_m = \det V(\phi_0, \dots, \phi_{m-1}; x_1, \dots, x_m)$ for `x : Fin (m + 1) → E`.
3. **Inductive bordered matrix $W(z)$ (`stepWMatrix`)**: Laplace expansion along the final row
   isolating `subDet ℓ x * Φ_ℓ(z, x_m)` and global continuity for $\ell \ge 1$.
4. **Symmetric bordered determinant decomposition (`phsKernelMatrix_snoc_det_eq`)**: quadratic
   expansion of $\det V_{q+3}(x_0, \dots, x_{q+1}, z)$ in $\Phi_\ell(z, x_{q+1})$ with
   leading coefficient $-d_{q+1}$, linear coefficient in $\Phi_\ell(z, x_0)$ equal to
   $2 (-1)^q \delta_{q+1}$, and global continuity of
   $z \mapsto \det V_{m+1}(x_0, \dots, x_{m-1}, z)$.

## Main declarations

* `Papers.arxiv_2401_13322.kernelInterpMatrix`,
  `Papers.arxiv_2401_13322.kernelInterpMatrix_def`,
  `Papers.arxiv_2401_13322.kernelInterpMatrix_apply`,
  `Papers.arxiv_2401_13322.kernelInterpMatrix_self_eq_phsKernelMatrix`,
  `Papers.arxiv_2401_13322.kernelInterpMatrix_transpose`,
  `Papers.arxiv_2401_13322.det_phsKernelMatrix_fin_two`.
* `Papers.arxiv_2401_13322.subDet`,
  `Papers.arxiv_2401_13322.subDet_def`,
  `Papers.arxiv_2401_13322.subDet_fin_two`.
* `Papers.arxiv_2401_13322.stepWMatrix`,
  `Papers.arxiv_2401_13322.stepWMatrix_def`,
  `Papers.arxiv_2401_13322.stepWMatrix_apply`,
  `Papers.arxiv_2401_13322.det_stepWMatrix_snoc`,
  `Papers.arxiv_2401_13322.exists_coeffs_det_stepWMatrix_eq`,
  `Papers.arxiv_2401_13322.continuous_det_stepWMatrix`.
* `Papers.arxiv_2401_13322.phsKernelMatrix_snoc_det_eq`,
  `Papers.arxiv_2401_13322.continuous_det_phsKernelMatrix_snoc`.

## Source correspondence

`main_arxiv.tex` (proof of Theorem 1):
* General interpolation matrix $V(\phi_1, \dots, \phi_n; y_1, \dots, y_n)$ and $2 \times 2$ base
  determinant: `kernelInterpMatrix`, `kernelInterpMatrix_self_eq_phsKernelMatrix`,
  `kernelInterpMatrix_transpose`, `det_phsKernelMatrix_fin_two`.
* Shifted subdeterminants $\delta_{n-1}$: `subDet`, `subDet_fin_two`.
* Inductive bordered matrix $W(x)$ and its last-row Laplace expansion: `stepWMatrix`,
  `det_stepWMatrix_snoc`, `exists_coeffs_det_stepWMatrix_eq`, `continuous_det_stepWMatrix`.
* Symmetric bordered matrix $U(x)$ and quadratic-linear decomposition in $\phi_{n-1}(x)$:
  `phsKernelMatrix_snoc_det_eq`, `continuous_det_phsKernelMatrix_snoc`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2401_13322

section KernelInterpMatrix

variable {E : Type*} [SeminormedAddCommGroup E]

/-- General polyharmonic kernel interpolation matrix $V(\phi_1, \dots, \phi_n; y_1, \dots, y_n)$
with $(i, j)$ entry $\Phi_\ell(y_i, c_j)$. -/
noncomputable def kernelInterpMatrix (ℓ : ℕ) {n : ℕ} (y c : Fin n → E) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ RadialBasis.polyharmonicKernel ℓ (y i) (c j)

/-- Definitional formula for `kernelInterpMatrix`. -/
theorem kernelInterpMatrix_def (ℓ : ℕ) {n : ℕ} (y c : Fin n → E) :
    kernelInterpMatrix ℓ y c =
      Matrix.of fun i j ↦ RadialBasis.polyharmonicKernel ℓ (y i) (c j) := rfl

/-- Entry formula for `kernelInterpMatrix`. -/
@[simp, grind =]
theorem kernelInterpMatrix_apply (ℓ : ℕ) {n : ℕ} (y c : Fin n → E) (i j : Fin n) :
    kernelInterpMatrix ℓ y c i j = RadialBasis.polyharmonicKernel ℓ (y i) (c j) := rfl

/-- When evaluation points and centers coincide, `kernelInterpMatrix ℓ x x` equals
`RadialBasis.phsKernelMatrix ℓ x`. -/
theorem kernelInterpMatrix_self_eq_phsKernelMatrix (ℓ : ℕ) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    kernelInterpMatrix ℓ x x = RadialBasis.phsKernelMatrix ℓ x := by
  ext i j
  simp [RadialBasis.phsKernelMatrix_apply]

/-- Transposing `kernelInterpMatrix ℓ y c` swaps evaluation points and centers by kernel
symmetry. -/
theorem kernelInterpMatrix_transpose (ℓ : ℕ) {n : ℕ} (y c : Fin n → E) :
    (kernelInterpMatrix ℓ y c)ᵀ = kernelInterpMatrix ℓ c y := by
  ext i j
  simp [RadialBasis.polyharmonicKernel_symm]

/-- Base $2 \times 2$ determinant formula for the polyharmonic kernel Gram matrix when
$\ell > 0$. -/
theorem det_phsKernelMatrix_fin_two (ℓ : ℕ) (hℓ : 0 < ℓ) {d : ℕ}
    (x : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    (RadialBasis.phsKernelMatrix ℓ x).det =
      -(RadialBasis.polyharmonicKernel ℓ (x 1) (x 0)) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [RadialBasis.phsKernelMatrix_apply, RadialBasis.polyharmonicKernel_self hℓ,
    zero_mul, zero_sub]
  rw [RadialBasis.polyharmonicKernel_symm ℓ (x 0) (x 1), sq]

end KernelInterpMatrix

section SubDet

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Shifted subdeterminant $\delta_m$ associated to $m + 1$ points `x : Fin (m + 1) → E`, defined
as $\det V(\phi_0, \dots, \phi_{m-1}; x_1, \dots, x_m)$. -/
noncomputable def subDet (ℓ : ℕ) {m : ℕ} (x : Fin (m + 1) → E) : ℝ :=
  (kernelInterpMatrix ℓ (x ∘ Fin.succ) (x ∘ Fin.castSucc)).det

/-- Definitional formula for `subDet`. -/
theorem subDet_def (ℓ : ℕ) {m : ℕ} (x : Fin (m + 1) → E) :
    subDet ℓ x = (kernelInterpMatrix ℓ (x ∘ Fin.succ) (x ∘ Fin.castSucc)).det := rfl

/-- Base $2$-point subdeterminant identity $\delta_1 = \Phi_\ell(x_1, x_0)$. -/
theorem subDet_fin_two (ℓ : ℕ) (x : Fin 2 → E) :
    subDet ℓ x = RadialBasis.polyharmonicKernel ℓ (x 1) (x 0) := by
  rw [subDet_def, Matrix.det_fin_one, kernelInterpMatrix_apply]
  rfl

end SubDet

section StepWMatrix

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Inductive bordered matrix $W(z)$ for `x : Fin (m + 1) → E`, obtained by evaluating
$(\Phi_\ell(\cdot, x_0), \dots, \Phi_\ell(\cdot, x_m))$ at $(x_1, \dots, x_m, z)$. -/
noncomputable def stepWMatrix (ℓ : ℕ) {m : ℕ} (x : Fin (m + 1) → E) (z : E) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  kernelInterpMatrix ℓ (Fin.snoc (x ∘ Fin.succ) z) x

/-- Definitional formula for `stepWMatrix`. -/
theorem stepWMatrix_def (ℓ : ℕ) {m : ℕ} (x : Fin (m + 1) → E) (z : E) :
    stepWMatrix ℓ x z = kernelInterpMatrix ℓ (Fin.snoc (x ∘ Fin.succ) z) x := rfl

/-- Entry formula for `stepWMatrix`. -/
@[simp, grind =]
theorem stepWMatrix_apply (ℓ : ℕ) {m : ℕ} (x : Fin (m + 1) → E) (z : E) (i j : Fin (m + 1)) :
    stepWMatrix ℓ x z i j =
      RadialBasis.polyharmonicKernel ℓ
        ((Fin.snoc (x ∘ Fin.succ) z : Fin (m + 1) → E) i) (x j) := rfl

/-- Evaluating $\det W(z)$ yields the next subdeterminant `subDet ℓ (Fin.snoc x z)`. -/
theorem det_stepWMatrix_snoc (ℓ : ℕ) {m : ℕ} (x : Fin (m + 1) → E) (z : E) :
    (stepWMatrix ℓ x z).det = subDet ℓ (Fin.snoc x z) := by
  have hrow : (Fin.snoc x z) ∘ Fin.succ = Fin.snoc (x ∘ Fin.succ) z := by
    ext i
    cases i using Fin.lastCases with
    | last => simp [Fin.succ_last]
    | cast i => simp [← Fin.castSucc_succ]
  rw [subDet_def, hrow, Fin.snoc_comp_castSucc, stepWMatrix_def]

/-- Last-row Laplace expansion of $\det W(z)$ as a linear combination of
$\Phi_\ell(z, x_j)$ with leading coefficient `subDet ℓ x` at `x (Fin.last m)`. -/
theorem exists_coeffs_det_stepWMatrix_eq (ℓ : ℕ) {m : ℕ} (x : Fin (m + 1) → E) :
    ∃ c : Fin m → ℝ, ∀ z : E,
      (stepWMatrix ℓ x z).det =
        subDet ℓ x * RadialBasis.polyharmonicKernel ℓ z (x (Fin.last m)) +
          ∑ j : Fin m, c j * RadialBasis.polyharmonicKernel ℓ z (x j.castSucc) := by
  let c : Fin m → ℝ := fun j ↦
    (-1 : ℝ) ^ (m + (j : ℕ)) *
      (kernelInterpMatrix ℓ (x ∘ Fin.succ) (x ∘ j.castSucc.succAbove)).det
  refine ⟨c, fun z ↦ ?_⟩
  rw [Matrix.det_succ_row (stepWMatrix ℓ x z) (Fin.last m), Fin.sum_univ_castSucc]
  have hsub_cast : ∀ (p : Fin (m + 1)) (i k : Fin m),
      (stepWMatrix ℓ x z).submatrix (Fin.last m).succAbove p.succAbove i k =
        kernelInterpMatrix ℓ (x ∘ Fin.succ) (x ∘ p.succAbove) i k := fun p i k ↦ by
    simp [stepWMatrix_apply, Fin.succAbove_last]
  have hlast_sign : (-1 : ℝ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
    rw [Fin.val_last, ← two_mul, pow_mul]
    norm_num
  have hlast_sub :
      (stepWMatrix ℓ x z).submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
        kernelInterpMatrix ℓ (x ∘ Fin.succ) (x ∘ Fin.castSucc) := by
    ext i k
    rw [hsub_cast (Fin.last m) i k, Fin.succAbove_last]
  have hlast :
      (-1 : ℝ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) *
          stepWMatrix ℓ x z (Fin.last m) (Fin.last m) *
          ((stepWMatrix ℓ x z).submatrix (Fin.last m).succAbove (Fin.last m).succAbove).det =
        subDet ℓ x * RadialBasis.polyharmonicKernel ℓ z (x (Fin.last m)) := by
    rw [hlast_sign, one_mul, hlast_sub, ← subDet_def, stepWMatrix_apply, Fin.snoc_last, mul_comm]
  have hsum :
      (∑ j : Fin m,
        (-1 : ℝ) ^ ((Fin.last m : ℕ) + (j.castSucc : ℕ)) *
          stepWMatrix ℓ x z (Fin.last m) j.castSucc *
          ((stepWMatrix ℓ x z).submatrix (Fin.last m).succAbove j.castSucc.succAbove).det) =
        ∑ j : Fin m, c j * RadialBasis.polyharmonicKernel ℓ z (x j.castSucc) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub_j :
        (stepWMatrix ℓ x z).submatrix (Fin.last m).succAbove j.castSucc.succAbove =
          kernelInterpMatrix ℓ (x ∘ Fin.succ) (x ∘ j.castSucc.succAbove) :=
      Matrix.ext fun i k ↦ hsub_cast j.castSucc i k
    rw [hsub_j, stepWMatrix_apply, Fin.snoc_last, Fin.val_last, Fin.val_castSucc]
    dsimp only [c]
    ring
  rw [hlast, hsum, add_comm]

/-- For $\ell > 0$, $z \mapsto \det W(z)$ is continuous on `E`. -/
theorem continuous_det_stepWMatrix (ℓ : ℕ) (hℓ : 0 < ℓ) {m : ℕ} (x : Fin (m + 1) → E) :
    Continuous (fun z ↦ (stepWMatrix ℓ x z).det) := by
  obtain ⟨c, hc⟩ := exists_coeffs_det_stepWMatrix_eq ℓ x
  have hfn : (fun z ↦ (stepWMatrix ℓ x z).det) = fun z ↦
      subDet ℓ x * RadialBasis.polyharmonicKernel ℓ z (x (Fin.last m)) +
        ∑ j : Fin m, c j * RadialBasis.polyharmonicKernel ℓ z (x j.castSucc) :=
    funext hc
  rw [hfn]
  have hker : ∀ y : E, Continuous (fun z ↦ RadialBasis.polyharmonicKernel ℓ z y) := fun y ↦
    (RadialBasis.continuous_polyharmonicKernel hℓ).comp (continuous_id.prodMk continuous_const)
  refine Continuous.add (continuous_const.mul (hker (x (Fin.last m)))) ?_
  exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (hker (x j.castSucc))

end StepWMatrix

section BorderedSymmetric

private def borderMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Fin.snoc (fun i ↦ Fin.snoc (A i) (c i)) (Fin.snoc r 0))

@[simp]
private lemma borderMatrix_castSucc_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin n → ℝ) (i j : Fin n) :
    borderMatrix A r c i.castSucc j.castSucc = A i j := by
  simp [borderMatrix]

@[simp]
private lemma borderMatrix_castSucc_last {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin n → ℝ) (i : Fin n) :
    borderMatrix A r c i.castSucc (Fin.last n) = c i := by
  simp [borderMatrix]

@[simp]
private lemma borderMatrix_last_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin n → ℝ) (j : Fin n) :
    borderMatrix A r c (Fin.last n) j.castSucc = r j := by
  simp [borderMatrix]

@[simp]
private lemma borderMatrix_last_last {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin n → ℝ) :
    borderMatrix A r c (Fin.last n) (Fin.last n) = 0 := by
  simp [borderMatrix]

private lemma det_borderMatrix {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (r c : Fin (m + 1) → ℝ) :
    (borderMatrix A r c).det =
      ∑ j : Fin (m + 1), ∑ i : Fin (m + 1),
        -(-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) *
          (A.submatrix i.succAbove j.succAbove).det * r j * c i := by
  rw [Matrix.det_succ_row (borderMatrix A r c) (Fin.last (m + 1)), Fin.sum_univ_castSucc]
  simp only [borderMatrix_last_last, mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.succAbove_last]
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (borderMatrix A r c).submatrix Fin.castSucc j.castSucc.succAbove
  have hM : M.det =
      ∑ i : Fin (m + 1),
        (-1 : ℝ) ^ ((i : ℕ) + m) * c i * (A.submatrix i.succAbove j.succAbove).det := by
    rw [Matrix.det_succ_column M (Fin.last m)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcol : M i (Fin.last m) = c i := by
      simp [M, Fin.succAbove_ne_last_last (Fin.castSucc_lt_last j).ne]
    have hsub :
        M.submatrix i.succAbove (Fin.last m).succAbove = A.submatrix i.succAbove j.succAbove := by
      ext u v
      simp [M, Fin.succAbove_last]
    rw [hcol, hsub, Fin.val_last]
  rw [borderMatrix_last_castSucc, hM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow :
      (-1 : ℝ) ^ ((Fin.last (m + 1) : ℕ) + (j.castSucc : ℕ)) * (-1 : ℝ) ^ ((i : ℕ) + m) =
        -(-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) := by
    rw [Fin.val_last, Fin.val_castSucc, ← pow_add]
    have hexp : m + 1 + (j : ℕ) + ((i : ℕ) + m) = 2 * m + 1 + ((i : ℕ) + (j : ℕ)) := by omega
    rw [hexp, pow_add, pow_add, pow_mul]
    norm_num
  calc
    (-1 : ℝ) ^ ((Fin.last (m + 1) : ℕ) + (j.castSucc : ℕ)) * r j *
        ((-1 : ℝ) ^ ((i : ℕ) + m) * c i * (A.submatrix i.succAbove j.succAbove).det)
      = ((-1 : ℝ) ^ ((Fin.last (m + 1) : ℕ) + (j.castSucc : ℕ)) * (-1 : ℝ) ^ ((i : ℕ) + m)) *
          (A.submatrix i.succAbove j.succAbove).det * r j * c i := by ring
    _ = -(-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) *
          (A.submatrix i.succAbove j.succAbove).det * r j * c i := by rw [hpow]

/-- Quadratic-linear decomposition of $\det V_{q+3}(x_0, \dots, x_{q+1}, z)$ in the final kernel
coordinate $\Phi_\ell(z, x_{q+1})$, isolating leading coefficient
$-\det V_{q+2}(x_0, \dots, x_q)$ and the $\Phi_\ell(z, x_0) \Phi_\ell(z, x_{q+1})$ coefficient
$2 (-1)^q \delta_{q+1}$. -/
theorem phsKernelMatrix_snoc_det_eq (ℓ : ℕ) (hℓ : 0 < ℓ) {d q : ℕ}
    (x : Fin (q + 2) → EuclideanSpace ℝ (Fin d)) :
    ∃ (a : Fin (q + 1) → ℝ) (b : Fin (q + 1) → Fin (q + 1) → ℝ),
      a 0 = 2 * (-1 : ℝ) ^ q * subDet ℓ x ∧
      ∀ z : EuclideanSpace ℝ (Fin d),
        (RadialBasis.phsKernelMatrix ℓ (Fin.snoc x z)).det =
          -(RadialBasis.phsKernelMatrix ℓ (x ∘ Fin.castSucc)).det *
            (RadialBasis.polyharmonicKernel ℓ z (x (Fin.last (q + 1)))) ^ 2 +
          (∑ j : Fin (q + 1), a j * RadialBasis.polyharmonicKernel ℓ z (x j.castSucc)) *
            RadialBasis.polyharmonicKernel ℓ z (x (Fin.last (q + 1))) +
          (∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
            b i j * RadialBasis.polyharmonicKernel ℓ z (x i.castSucc) *
              RadialBasis.polyharmonicKernel ℓ z (x j.castSucc)) := by
  let A : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ := RadialBasis.phsKernelMatrix ℓ x
  let K : Fin (q + 2) → Fin (q + 2) → ℝ := fun i j ↦
    -(-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * (A.submatrix i.succAbove j.succAbove).det
  let a : Fin (q + 1) → ℝ := fun j ↦
    K (Fin.last (q + 1)) j.castSucc + K j.castSucc (Fin.last (q + 1))
  let b : Fin (q + 1) → Fin (q + 1) → ℝ := fun i j ↦ K i.castSucc j.castSucc
  refine ⟨a, b, ?_, fun z ↦ ?_⟩
  · have hsub1 :
        A.submatrix (0 : Fin (q + 2)).succAbove (Fin.last (q + 1)).succAbove =
          kernelInterpMatrix ℓ (x ∘ Fin.succ) (x ∘ Fin.castSucc) := by
      ext i j
      simp [A, RadialBasis.phsKernelMatrix_apply, Fin.succAbove_zero, Fin.succAbove_last]
    have hsub2 :
        (A.submatrix (Fin.last (q + 1)).succAbove (0 : Fin (q + 2)).succAbove)ᵀ =
          kernelInterpMatrix ℓ (x ∘ Fin.succ) (x ∘ Fin.castSucc) := by
      rw [Matrix.transpose_submatrix, (RadialBasis.isSymm_phsKernelMatrix ℓ x).eq, hsub1]
    have hdet1 :
        (A.submatrix (0 : Fin (q + 2)).succAbove (Fin.last (q + 1)).succAbove).det =
          subDet ℓ x := by
      rw [hsub1, subDet_def]
    have hdet2 :
        (A.submatrix (Fin.last (q + 1)).succAbove (0 : Fin (q + 2)).succAbove).det =
          subDet ℓ x := by
      rw [← Matrix.det_transpose, hsub2, subDet_def]
    have ha0 : a 0 = K (Fin.last (q + 1)) 0 + K 0 (Fin.last (q + 1)) := by
      simp [a]
    rw [ha0]
    dsimp only [K]
    rw [hdet1, hdet2, Fin.val_last, Fin.val_zero, zero_add, add_zero, pow_succ, mul_neg_one,
      neg_neg]
    ring
  · let w : Fin (q + 2) → ℝ := fun i ↦ RadialBasis.polyharmonicKernel ℓ z (x i)
    have hmat : RadialBasis.phsKernelMatrix ℓ (Fin.snoc x z) = borderMatrix A w w := by
      ext i j
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => simp [RadialBasis.phsKernelMatrix_apply, hℓ]
        | cast j => simp [RadialBasis.phsKernelMatrix_apply, w]
      | cast i =>
        cases j using Fin.lastCases with
        | last =>
          simp [RadialBasis.phsKernelMatrix_apply, w,
            RadialBasis.polyharmonicKernel_symm ℓ (x i) z]
        | cast j => simp [A, RadialBasis.phsKernelMatrix_apply]
    have hlead :
        K (Fin.last (q + 1)) (Fin.last (q + 1)) =
          -(RadialBasis.phsKernelMatrix ℓ (x ∘ Fin.castSucc)).det := by
      have hsub :
          A.submatrix (Fin.last (q + 1)).succAbove (Fin.last (q + 1)).succAbove =
            RadialBasis.phsKernelMatrix ℓ (x ∘ Fin.castSucc) := by
        ext i j
        simp [A, RadialBasis.phsKernelMatrix_apply, Fin.succAbove_last]
      have hsign : (-1 : ℝ) ^ ((Fin.last (q + 1) : ℕ) + (Fin.last (q + 1) : ℕ)) = 1 := by
        rw [Fin.val_last, ← two_mul, pow_mul]
        norm_num
      dsimp only [K]
      rw [hsub, hsign, neg_one_mul]
    have hsplit :
        (∑ j : Fin (q + 2), ∑ i : Fin (q + 2), K i j * w j * w i) =
          K (Fin.last (q + 1)) (Fin.last (q + 1)) * w (Fin.last (q + 1)) ^ 2 +
            (∑ j : Fin (q + 1), a j * w j.castSucc) * w (Fin.last (q + 1)) +
            ∑ i : Fin (q + 1), ∑ j : Fin (q + 1), b i j * w i.castSucc * w j.castSucc := by
      rw [Fin.sum_univ_castSucc]
      have hinner :
          (∑ j : Fin (q + 1), ∑ i : Fin (q + 2), K i j.castSucc * w j.castSucc * w i) =
            (∑ j : Fin (q + 1), ∑ i : Fin (q + 1),
                K i.castSucc j.castSucc * w j.castSucc * w i.castSucc) +
              ∑ j : Fin (q + 1), K (Fin.last (q + 1)) j.castSucc * w j.castSucc *
                w (Fin.last (q + 1)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Fin.sum_univ_castSucc _
      have hlast_col :
          (∑ i : Fin (q + 2), K i (Fin.last (q + 1)) * w (Fin.last (q + 1)) * w i) =
            (∑ i : Fin (q + 1), K i.castSucc (Fin.last (q + 1)) * w (Fin.last (q + 1)) *
                w i.castSucc) +
              K (Fin.last (q + 1)) (Fin.last (q + 1)) * w (Fin.last (q + 1)) *
                w (Fin.last (q + 1)) :=
        Fin.sum_univ_castSucc _
      have ha_sum :
          (∑ j : Fin (q + 1), a j * w j.castSucc) * w (Fin.last (q + 1)) =
            (∑ j : Fin (q + 1), K (Fin.last (q + 1)) j.castSucc * w j.castSucc *
                w (Fin.last (q + 1))) +
              ∑ i : Fin (q + 1), K i.castSucc (Fin.last (q + 1)) * w (Fin.last (q + 1)) *
                w i.castSucc := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [a]
        ring
      have hb_sum :
          (∑ i : Fin (q + 1), ∑ j : Fin (q + 1), b i j * w i.castSucc * w j.castSucc) =
            ∑ j : Fin (q + 1), ∑ i : Fin (q + 1),
              K i.castSucc j.castSucc * w j.castSucc * w i.castSucc := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [b]
          ring
      rw [hinner, hlast_col, ha_sum, hb_sum]
      ring
    rw [hmat, det_borderMatrix]
    change (∑ j : Fin (q + 2), ∑ i : Fin (q + 2), K i j * w j * w i) = _
    rw [hsplit, hlead]

/-- For $\ell > 0$, $z \mapsto \det V_{m+1}(x_0, \dots, x_{m-1}, z)$ is continuous on
$\mathbb{R}^d$. -/
theorem continuous_det_phsKernelMatrix_snoc (ℓ : ℕ) (hℓ : 0 < ℓ) {d m : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun z ↦ (RadialBasis.phsKernelMatrix ℓ (Fin.snoc x z)).det) := by
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  have hsnoc : ∀ k : Fin (m + 1),
      Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
        (Fin.snoc x z : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) k) := by
    refine Fin.lastCases ?_ (fun k ↦ ?_)
    · simp only [Fin.snoc_last]
      exact continuous_id
    · simp only [Fin.snoc_castSucc]
      exact continuous_const
  simp only [RadialBasis.phsKernelMatrix_apply]
  exact (RadialBasis.continuous_polyharmonicKernel hℓ).comp ((hsnoc i).prodMk (hsnoc j))

end BorderedSymmetric

end Papers.arxiv_2401_13322
