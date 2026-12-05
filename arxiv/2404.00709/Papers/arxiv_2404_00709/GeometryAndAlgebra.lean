module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Morfe, Felix Otto, Christian Wagner,
   "The Gaussian free-field as a stream function: continuum version of the scale-by-scale
   homogenization result", arXiv:2404.00709, https://arxiv.org/abs/2404.00709. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Scale Functions and Two-Dimensional Cotangent Tensor Algebra

Deterministic scale parameters $L(s) = e^s$ and $\tilde\lambda(s) = \sqrt{1 + \varepsilon^2 s}$,
together with two-dimensional Euclidean vector and cotangent-endomorphism algebra on
`Fin 2 → ℝ` and `Matrix (Fin 2) (Fin 2) ℝ`:

## Main declarations

* `Papers.«arxiv-2404.00709».scaleL`, `Papers.«arxiv-2404.00709».effDiffProxy`,
  `Papers.«arxiv-2404.00709».hasDerivAt_effDiffProxy`,
  `Papers.«arxiv-2404.00709».hasDerivAt_effDiffProxy_sq`,
  `Papers.«arxiv-2404.00709».scaleL_sq_eq_exp_effDiffProxy_sq`.
* `Papers.«arxiv-2404.00709».rot90`, `Papers.«arxiv-2404.00709».rot90_transpose`,
  `Papers.«arxiv-2404.00709».rot90_mul_rot90`,
  `Papers.«arxiv-2404.00709».trace_mul_rot90_of_isSymm`,
  `Papers.«arxiv-2404.00709».rot90_mul_add_mul_rot90_of_isSymm`,
  `Papers.«arxiv-2404.00709».eq_smul_one_add_smul_rot90_of_conj_rot90`,
  `Papers.«arxiv-2404.00709».eq_half_trace_smul_one_of_isSymm_of_conj_rot90`.
* `Papers.«arxiv-2404.00709».vecNormSq`, `Papers.«arxiv-2404.00709».frobInner`,
  `Papers.«arxiv-2404.00709».frobNormSq`, `Papers.«arxiv-2404.00709».frobNormSq3`,
  `Papers.«arxiv-2404.00709».frobNormSq_mul_eq_trace`,
  `Papers.«arxiv-2404.00709».frobNormSq_vecMulVec`,
  `Papers.«arxiv-2404.00709».threeTensor_frobNormSq_eq`.

## Source correspondence

* `7009527.tex`: Section 1 (`\label{wr08}`), Section 2
  (`\label{cw14}`, `\label{wr21}`), and Section 3 (`\label{fosw01}`, `\label{wr37}`).
-/

@[expose] public section

noncomputable section

open Matrix Real

namespace Papers.arxiv_2404_00709

/-! ### 1. Continuum scale parameter `L(s)` and effective diffusivity proxy `λ̃(s)` -/

/-- Spatial cut-off scale $L(s) = e^s$ as a function of logarithmic scale $s = \ln L$. -/
def scaleL (s : ℝ) : ℝ := Real.exp s

/-- Definitional unfolding for `scaleL`. -/
theorem scaleL_def : scaleL = Real.exp := rfl

/-- Pointwise evaluation of `scaleL`. -/
@[simp, grind =]
theorem scaleL_apply (s : ℝ) : scaleL s = Real.exp s := rfl

/-- At initial scale $s = 0$, $L(0) = 1$. -/
theorem scaleL_zero : scaleL 0 = 1 := Real.exp_zero

/-- `scaleL s` is strictly positive for all $s \in \mathbb{R}$. -/
theorem scaleL_pos (s : ℝ) : 0 < scaleL s := Real.exp_pos s

/-- Squared scale $L(s)^2 = e^{2 s}$. -/
theorem scaleL_sq (s : ℝ) : (scaleL s) ^ 2 = Real.exp (2 * s) := by
  rw [scaleL_apply, ← Real.exp_nat_mul]
  ring_nf

/-- Continuum effective diffusivity proxy $\tilde\lambda(s) = \sqrt{1 + \varepsilon^2 s}$
solving $d\tilde\lambda = \frac{\varepsilon^2}{2\tilde\lambda}\,ds$ with $\tilde\lambda(0) = 1$. -/
def effDiffProxy (ε s : ℝ) : ℝ := Real.sqrt (1 + ε ^ 2 * s)

/-- Definitional unfolding for `effDiffProxy`. -/
theorem effDiffProxy_def (ε s : ℝ) : effDiffProxy ε s = Real.sqrt (1 + ε ^ 2 * s) := rfl

/-- Pointwise evaluation of `effDiffProxy`. -/
@[simp, grind =]
theorem effDiffProxy_apply (ε s : ℝ) : effDiffProxy ε s = Real.sqrt (1 + ε ^ 2 * s) := rfl

/-- Initial condition $\tilde\lambda(0) = 1$. -/
theorem effDiffProxy_zero (ε : ℝ) : effDiffProxy ε 0 = 1 := by simp [effDiffProxy_apply]

/-- For $s \ge 0$, $1 + \varepsilon^2 s > 0$. -/
theorem one_add_sq_mul_pos {ε s : ℝ} (hs : 0 ≤ s) : 0 < 1 + ε ^ 2 * s := by
  have : 0 ≤ ε ^ 2 * s := mul_nonneg (sq_nonneg ε) hs
  linarith

/-- For $s \ge 0$, $\tilde\lambda(s) > 0$. -/
theorem effDiffProxy_pos {ε s : ℝ} (hs : 0 ≤ s) : 0 < effDiffProxy ε s :=
  Real.sqrt_pos.mpr (one_add_sq_mul_pos hs)

/-- For $s \ge 0$, $\tilde\lambda(s) \ne 0$. -/
theorem effDiffProxy_ne_zero {ε s : ℝ} (hs : 0 ≤ s) : effDiffProxy ε s ≠ 0 :=
  (effDiffProxy_pos hs).ne'

/-- For $s \ge 0$, $1 \le \tilde\lambda(s)$. -/
theorem one_le_effDiffProxy {ε s : ℝ} (hs : 0 ≤ s) : 1 ≤ effDiffProxy ε s := by
  have h1 : 1 ≤ 1 + ε ^ 2 * s := by nlinarith [sq_nonneg ε]
  rw [effDiffProxy_apply]
  exact Real.one_le_sqrt.mpr h1

/-- Squared effective diffusivity proxy $\tilde\lambda(s)^2 = 1 + \varepsilon^2 s$ for $s \ge 0$. -/
theorem effDiffProxy_sq {ε s : ℝ} (hs : 0 ≤ s) : (effDiffProxy ε s) ^ 2 = 1 + ε ^ 2 * s :=
  Real.sq_sqrt (one_add_sq_mul_pos hs).le

/-- For $s \ge 0$, $1 \le \tilde\lambda(s)^2$. -/
theorem one_le_effDiffProxy_sq {ε s : ℝ} (hs : 0 ≤ s) : 1 ≤ (effDiffProxy ε s) ^ 2 := by
  rw [effDiffProxy_sq hs]
  nlinarith [sq_nonneg ε]

/-- Differential equation $d\tilde\lambda / ds = \varepsilon^2 / (2\tilde\lambda)$ for $s \ge 0$. -/
theorem hasDerivAt_effDiffProxy (ε : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (effDiffProxy ε) (ε ^ 2 / (2 * effDiffProxy ε s)) s := by
  have hinner : HasDerivAt (fun u : ℝ ↦ 1 + ε ^ 2 * u) (ε ^ 2) s := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul (ε ^ 2)).const_add (1 : ℝ)
  let hpow := hinner.rpow_const (p := (1 : ℝ) / 2) (Or.inl (one_add_sq_mul_pos hs).ne')
  have heq : (fun u : ℝ ↦ (1 + ε ^ 2 * u) ^ ((1 : ℝ) / 2)) = effDiffProxy ε := by
    ext u; exact (Real.sqrt_eq_rpow _).symm
  rw [heq] at hpow
  refine hpow.congr_deriv ?_
  have hpos := one_add_sq_mul_pos (ε := ε) hs
  have hexp : ((1 : ℝ) / 2) - 1 = -((1 : ℝ) / 2) := by norm_num
  rw [hexp, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  dsimp only [effDiffProxy]
  ring

/-- Differential equation $d(\tilde\lambda^2) / ds = \varepsilon^2$ for $s \ge 0$. -/
theorem hasDerivAt_effDiffProxy_sq (ε : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun u ↦ (effDiffProxy ε u) ^ 2) (ε ^ 2) s := by
  have h := (hasDerivAt_effDiffProxy ε hs).pow 2
  refine h.congr_deriv ?_
  have hne : effDiffProxy ε s ≠ 0 := effDiffProxy_ne_zero hs
  field_simp [hne]
  ring

/-- Exponential change-of-variables relation
$L(s)^2 = \exp(\frac{2}{\varepsilon^2}(\tilde\lambda(s)^2 - 1))$. -/
theorem scaleL_sq_eq_exp_effDiffProxy_sq {ε s : ℝ} (hε : ε ≠ 0) (hs : 0 ≤ s) :
    (scaleL s) ^ 2 = Real.exp (2 / ε ^ 2 * ((effDiffProxy ε s) ^ 2 - 1)) := by
  rw [scaleL_sq, effDiffProxy_sq hs]
  congr 1
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  field_simp [hε2]
  ring

/-! ### 2. Counter-clockwise $\pi/2$ rotation `rot90` and `SO(2)`-equivariant matrices -/

/-- Counter-clockwise rotation by $\pi/2$ on two-dimensional cotangent/tangent space:
$J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
def rot90 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

/-- `(0, 0)` entry of `rot90`. -/
@[simp] theorem rot90_zero_zero : rot90 0 0 = 0 := by simp [rot90]

/-- `(0, 1)` entry of `rot90`. -/
@[simp] theorem rot90_zero_one : rot90 0 1 = -1 := by simp [rot90]

/-- `(1, 0)` entry of `rot90`. -/
@[simp] theorem rot90_one_zero : rot90 1 0 = 1 := by simp [rot90]

/-- `(1, 1)` entry of `rot90`. -/
@[simp] theorem rot90_one_one : rot90 1 1 = 0 := by simp [rot90]

/-- Skew-symmetry $J^T = -J$. -/
@[simp]
theorem rot90_transpose : rot90ᵀ = -rot90 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Complex-structure identity $J^2 = -I$. -/
@[simp]
theorem rot90_mul_rot90 : rot90 * rot90 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Orthogonality $J^T J = I$. -/
theorem rot90_transpose_mul_rot90 : rot90ᵀ * rot90 = 1 := by
  rw [rot90_transpose, neg_mul, rot90_mul_rot90, neg_neg]

/-- Orthogonality $J J^T = I$. -/
theorem rot90_mul_rot90_transpose : rot90 * rot90ᵀ = 1 := by
  rw [rot90_transpose, mul_neg, rot90_mul_rot90, neg_neg]

private lemma trace_one_two : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
  simp [Matrix.trace]

/-- Trace of `rot90` is `0`. -/
@[simp]
theorem trace_rot90 : Matrix.trace rot90 = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Trace of `rot90 * rot90` is `-2`. -/
theorem trace_rot90_mul_rot90 : Matrix.trace (rot90 * rot90) = -2 := by
  rw [rot90_mul_rot90, Matrix.trace_neg, trace_one_two]

/-- The product of a symmetric $2 \times 2$ matrix $H$ and $J$ has vanishing trace. -/
theorem trace_mul_rot90_of_isSymm {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : Hᵀ = H) :
    Matrix.trace (H * rot90) = 0 := by
  have h10 : H 1 0 = H 0 1 := by
    have := congrFun (congrFun hH 0) 1
    simpa using this
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, h10]

/-- Anticommutator of $J$ with any symmetric $2 \times 2$ matrix $H$:
$J H + H J = (\mathrm{tr}\,H) J$. -/
theorem rot90_mul_add_mul_rot90_of_isSymm {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : Hᵀ = H) :
    rot90 * H + H * rot90 = Matrix.trace H • rot90 := by
  have h10 : H 1 0 = H 0 1 := by
    have := congrFun (congrFun hH 0) 1
    simpa using this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two, h10]

/-- Any $2 \times 2$ matrix $B$ invariant under conjugation by $J$ ($J B J^T = B$) is a linear
combination $B = \alpha I + \beta J$ with $\alpha = \frac{1}{2}\mathrm{tr}(B)$ and
$\beta = -\frac{1}{2}\mathrm{tr}(B J)$. -/
theorem eq_smul_one_add_smul_rot90_of_conj_rot90 {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : rot90 * B * rot90ᵀ = B) :
    B = ((1 / 2 : ℝ) * Matrix.trace B) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (-(1 / 2 : ℝ) * Matrix.trace (B * rot90)) • rot90 := by
  have h00 : B 1 1 = B 0 0 := by
    have := congrFun (congrFun hB 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : -B 1 0 = B 0 1 := by
    have := congrFun (congrFun hB 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, h00, ← h01] <;> ring

/-- Any symmetric $2 \times 2$ matrix $S$ invariant under conjugation by $J$ satisfies
$S = \frac{1}{2}(\mathrm{tr}\,S) I$. -/
theorem eq_half_trace_smul_one_of_isSymm_of_conj_rot90 {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : Sᵀ = S) (hConj : rot90 * S * rot90ᵀ = S) :
    S = ((1 / 2 : ℝ) * Matrix.trace S) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  conv_lhs => rw [eq_smul_one_add_smul_rot90_of_conj_rot90 hConj]
  rw [trace_mul_rot90_of_isSymm hSymm]
  simp only [mul_zero, zero_smul, add_zero]

/-! ### 3. Euclidean vector norms, Frobenius inner products, and 3-tensor norm identity -/

/-- Squared Euclidean norm $|v|^2 = (v_0)^2 + (v_1)^2$ of a vector $v \in \mathbb{R}^2$. -/
def vecNormSq (v : Fin 2 → ℝ) : ℝ := ∑ i : Fin 2, (v i) ^ 2

/-- Definitional unfolding for `vecNormSq`. -/
theorem vecNormSq_def (v : Fin 2 → ℝ) : vecNormSq v = ∑ i : Fin 2, (v i) ^ 2 := rfl

/-- Evaluation of `vecNormSq` in coordinates. -/
@[simp, grind =]
theorem vecNormSq_apply (v : Fin 2 → ℝ) : vecNormSq v = (v 0) ^ 2 + (v 1) ^ 2 := by
  simp [vecNormSq, Fin.sum_univ_two]

/-- `vecNormSq` is nonnegative. -/
theorem vecNormSq_nonneg (v : Fin 2 → ℝ) : 0 ≤ vecNormSq v := by
  rw [vecNormSq_apply]; positivity

/-- `vecNormSq` is invariant under `rot90.mulVec`. -/
theorem vecNormSq_rot90_mulVec (v : Fin 2 → ℝ) : vecNormSq (rot90.mulVec v) = vecNormSq v := by
  simp [vecNormSq_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Frobenius inner product $\mathrm{tr}(A^T B)$ of two $2 \times 2$ matrices. -/
def frobInner (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := Matrix.trace (Aᵀ * B)

/-- Definitional unfolding for `frobInner`. -/
theorem frobInner_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner A B = Matrix.trace (Aᵀ * B) := rfl

/-- Squared Frobenius norm $|A|^2 = \mathrm{tr}(A^T A)$ of a $2 \times 2$ matrix. -/
def frobNormSq (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := frobInner A A

/-- Definitional unfolding for `frobNormSq`. -/
theorem frobNormSq_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobNormSq A = Matrix.trace (Aᵀ * A) := rfl

/-- Entrywise sum formula for `frobNormSq`. -/
@[simp, grind =]
theorem frobNormSq_apply (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobNormSq A = (A 0 0) ^ 2 + (A 0 1) ^ 2 + (A 1 0) ^ 2 + (A 1 1) ^ 2 := by
  simp [frobNormSq_def, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- `frobNormSq` is nonnegative. -/
theorem frobNormSq_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_apply]; positivity

/-- `frobNormSq A = 0` iff `A = 0`. -/
theorem frobNormSq_eq_zero_iff {A : Matrix (Fin 2) (Fin 2) ℝ} : frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq_apply]
  constructor
  · intro h
    have hnn00 : 0 ≤ A 0 0 ^ 2 := sq_nonneg _
    have hnn01 : 0 ≤ A 0 1 ^ 2 := sq_nonneg _
    have hnn10 : 0 ≤ A 1 0 ^ 2 := sq_nonneg _
    have hnn11 : 0 ≤ A 1 1 ^ 2 := sq_nonneg _
    have h00 : A 0 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have h01 : A 0 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have h10 : A 1 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have h11 : A 1 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  · rintro rfl; simp

/-- Cyclicity identity $\mathrm{tr}((A B)^T (A B)) = \mathrm{tr}(A^T A B B^T)$. -/
theorem frobNormSq_mul_eq_trace (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobNormSq (A * B) = Matrix.trace (Aᵀ * A * (B * Bᵀ)) := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Product identity $(\alpha_1 I + \beta_1 J)^T (\alpha_2 I + \beta_2 J) =
(\alpha_1\alpha_2 + \beta_1\beta_2) I + (\alpha_1\beta_2 - \alpha_2\beta_1) J$. -/
theorem linearComb_rot90_mul (α₁ β₁ α₂ β₂ : ℝ) :
    (α₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + β₁ • rot90)ᵀ * (α₂ • 1 + β₂ • rot90) =
      (α₁ * α₂ + β₁ * β₂) • 1 + (α₁ * β₂ - α₂ * β₁) • rot90 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Squared Frobenius norm of rank-1 outer product $\xi \otimes \phi$:
$\mathrm{tr}((\xi \otimes \phi)^T (\xi \otimes \phi)) = |\xi|^2 |\phi|^2$. -/
theorem frobNormSq_vecMulVec (ξ φ : Fin 2 → ℝ) :
    frobNormSq (Matrix.vecMulVec ξ φ) = vecNormSq ξ * vecNormSq φ := by
  simp [frobNormSq_apply, vecNormSq_apply, Matrix.vecMulVec]
  ring

/-- Squared Frobenius norm of a 3-tensor
$T : \mathrm{Fin}\,2 \to \mathrm{Mat}_{2\times 2}(\mathbb{R})$ summed over the first index. -/
def frobNormSq3 (T : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ i : Fin 2, frobNormSq (T i)

/-- Definitional unfolding for `frobNormSq3`. -/
theorem frobNormSq3_def (T : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    frobNormSq3 T = ∑ i : Fin 2, frobNormSq (T i) := rfl

/-- Three-tensor Frobenius identity (`\label{fosw01}`): for $a = I + \varepsilon\psi J$,
$$|\tilde\phi \otimes a - \tilde\sigma \otimes J|^2
  = 2\big(|\tilde\phi|^2 + |\varepsilon\psi\tilde\phi - \tilde\sigma|^2\big).$$ -/
theorem threeTensor_frobNormSq_eq (ε ψ : ℝ) (φ σ : Fin 2 → ℝ) :
    frobNormSq3 (fun i ↦ φ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (ε * ψ) • rot90) -
      σ i • rot90) =
      2 * (vecNormSq φ + vecNormSq (fun i ↦ ε * ψ * φ i - σ i)) := by
  simp only [frobNormSq3_def, Fin.sum_univ_two, frobNormSq_apply, vecNormSq_apply]
  simp
  ring

end Papers.arxiv_2404_00709
