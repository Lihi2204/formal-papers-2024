module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaled Alomar, Tatjana Chavdarova, "On the
   Hypomonotone Class of Variational Inequalities", arXiv:2410.09182 (v2),
   https://arxiv.org/abs/2410.09182v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2410_09182.SpectralCharacterization

/-!
# Hypomonotone Operator Examples and Extragradient Divergence

Formalization of Sections 4 and 5 of Alomar and Chavdarova, *On the Hypomonotone Class of
Variational Inequalities* (`arXiv:2410.09182v2`), including:

- **Example 1 (`main.tex:233-251`)**: the concave scaling operator $T_1(x) = -\mu x$ on
  $\mathbb{R}^2$ ($\mu$-hypomonotone, $\mu$-Lipschitz, and non-monotone for $\mu > 0$).
- **Example 2 (`main.tex:254-273`)**: the planar affine operator
  $T_2(x, y) = (2x + y - 1, -x - \frac{3}{2}y + 1)$ (directly $\frac{3}{2}$-hypomonotone and
  non-monotone, with eigenvalues $\frac{1}{4}(1 \pm \sqrt{33})$ and non-normal linear part).
- **Theorem `\label{th:divergence}` (`main.tex:396-444`) & Remark (`main.tex:447-449`)**:
  exact closed-form iterates and unconditional divergence $\|x_k\| \to \infty$ of the
  extragradient method (`\eqref{eq:eg}`) for every step size $\gamma > 0$ from
  $x_0 = [1, 0]^\top$ on the linear operator $F(x) = \begin{bmatrix} -2 & 0 \\ -1 & -2
  \end{bmatrix} x$, together with direct $\frac{5}{2}$-hypomonotonicity, non-monotonicity, and
  non-normality of $F$.
- **Saddle game (`\eqref{eq:numerical_exp}`, `main.tex:456-482`)**: the bilinear-quadratic game
  $\min_x \max_y (-x^2 + xy + y^2)$, whose normal saddle gradient operator
  $F(x, y) = (-2x + y, -x - 2y)$ has eigenvalue $-2 + i$ ($\mathfrak{R}(\lambda) = -2 < 0$),
  is hypomonotone and non-monotone by `normal_spectral_characterization`, and causes
  extragradient to diverge for every $\gamma > 0$ from any nonzero initial point.

## Main declarations

- **Example 1**: `example1Op`, `example1Op_isHypomonotoneOp`, `example1Op_not_isMonotoneOp`,
  `example1Op_lipschitzWith`.
- **Example 2**: `example2Op`, `example2Matrix`, `example2Op_not_isMonotoneOp`,
  `example2Op_isHypomonotoneOp`, `example2Matrix_eigenvalue_neg`,
  `example2Matrix_not_isStarNormal`.
- **Extragradient divergence & Remark**: `divMatrix`, `divLinOp`,
  `divOp`, `divInit`, `egStepMatrix`, `egStepMatrix_eq`, `egStepMatrix_pow_eq`,
  `egSeq_divOp_eq`, `norm_egSeq_divOp_strictMono`, `tendsto_norm_egSeq_divOp_atTop`,
  `divOp_isHypomonotoneOp`, `divOp_not_isMonotoneOp`, `divMatrix_not_isStarNormal`,
  `divLinOp_not_isStarNormal`.
- **Saddle game (`\eqref{eq:numerical_exp}`)**: `expGameMatrix`, `expGameLinOp`, `expGameOp`,
  `expGameLinOp_isStarNormal`, `expGameLinOp_hasEigenvalue`,
  `expGameOp_isHypomonotone_and_not_isMonotone`, `tendsto_norm_egSeq_expGameOp_atTop`.

## Source correspondence

- Example 1 (`main.tex:233-251`): `example1Op`, `example1Op_isHypomonotoneOp`,
  `example1Op_not_isMonotoneOp`, `example1Op_lipschitzWith`.
- Example 2 (`main.tex:254-273`): `example2Op`, `example2Matrix`, `example2Op_not_isMonotoneOp`,
  `example2Op_isHypomonotoneOp`, `example2Matrix_eigenvalue_neg`,
  `example2Matrix_not_isStarNormal`.
- `\label{th:divergence}` (`main.tex:396-444`): `divMatrix`, `divLinOp`, `divOp`, `divInit`,
  `egStepMatrix`, `egStepMatrix_eq`, `egStepMatrix_pow_eq`, `egSeq_divOp_eq`,
  `norm_egSeq_divOp_strictMono`, `tendsto_norm_egSeq_divOp_atTop`.
- Remark (`main.tex:447-449`): `divOp_isHypomonotoneOp`, `divOp_not_isMonotoneOp`,
  `divMatrix_not_isStarNormal`, `divLinOp_not_isStarNormal`.
- `\eqref{eq:numerical_exp}` (`main.tex:456-482`): `expGameMatrix`, `expGameLinOp`, `expGameOp`,
  `expGameLinOp_isStarNormal`, `expGameLinOp_hasEigenvalue`,
  `expGameOp_isHypomonotone_and_not_isMonotone`, `tendsto_norm_egSeq_expGameOp_atTop`.

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on the non-normality of the
linear parts in Example 2 (`main.tex:269-273`) and the Remark after Theorem `\label{th:divergence}`
(`main.tex:447-449`).
-/

@[expose] public section

open Filter WithLp
open scoped InnerProductSpace Matrix NNReal TensorProduct

namespace Papers.arxiv_2410_09182

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sub_sq_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [norm_sq_fin2]
  simp only [PiLp.sub_apply]

private lemma toEuclideanLin_fin2_apply (A : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin A x =
      toLp 2 ![A 0 0 * x 0 + A 0 1 * x 1, A 1 0 * x 0 + A 1 1 * x 1] := by
  change Matrix.toLpLin 2 2 A x = _
  rw [Matrix.toLpLin_apply]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma toEuclideanLin_fin2_one (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) x = x := by
  rw [toEuclideanLin_fin2_apply]
  ext i
  fin_cases i <;> simp

private lemma toEuclideanLin_fin2_mul (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  rw [toEuclideanLin_fin2_apply, toEuclideanLin_fin2_apply, toEuclideanLin_fin2_apply]
  ext i
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-! ### Example 1: Concave Scaling Operator (`main.tex:233-251`) -/

section Example1

/-- Example 1 operator $T_1 : \mathbb{R}^2 \to \mathbb{R}^2$, $T_1(x) = -\mu x$
(`main.tex:234-237`). -/
noncomputable def example1Op (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-μ) • x

/-- Definitional unfolding of `example1Op`. -/
theorem example1Op_def (μ : ℝ) :
    example1Op μ = fun x : EuclideanSpace ℝ (Fin 2) ↦ (-μ) • x :=
  rfl

/-- Evaluation formula for `example1Op`. -/
@[simp, grind =]
theorem example1Op_apply (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example1Op μ x = (-μ) • x :=
  rfl

/-- For $\mu \ge 0$, `example1Op μ` is $\mu$-hypomonotone (`main.tex:242-248`). -/
theorem example1Op_isHypomonotoneOp {μ : ℝ} (hμ : 0 ≤ μ) :
    IsHypomonotoneOp μ (example1Op μ) := by
  rw [isHypomonotoneOp_iff]
  refine ⟨hμ, fun x y ↦ ?_⟩
  have hsub : example1Op μ x - example1Op μ y = (-μ) • (x - y) := by
    simp only [example1Op_apply, smul_sub]
  rw [hsub, inner_smul_left, real_inner_self_eq_norm_sq]
  simp

/-- For $\mu > 0$, `example1Op μ` is not monotone, witnessed by $x = [1, 0]^\top$ and
$y = [0, 1]^\top$ where $\langle T_1(x) - T_1(y), x - y \rangle = -2\mu < 0$
(`main.tex:238-240`). -/
theorem example1Op_not_isMonotoneOp {μ : ℝ} (hμ : 0 < μ) :
    ¬ IsMonotoneOp (example1Op μ) := by
  intro hmono
  let x : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := toLp 2 ![0, 1]
  have h0 := hmono x y
  have hcalc : ⟪example1Op μ x - example1Op μ y, x - y⟫_ℝ = -2 * μ := by
    rw [inner_fin2]
    simp [x, y, example1Op_apply]
    ring
  linarith

/-- For $\mu \ge 0$, `example1Op μ` is $\mu$-Lipschitz continuous (`main.tex:250`). -/
theorem example1Op_lipschitzWith {μ : ℝ} (hμ : 0 ≤ μ) :
    LipschitzWith (Real.toNNReal μ) (example1Op μ) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  have hsub : example1Op μ x - example1Op μ y = (-μ) • (x - y) := by
    simp only [example1Op_apply, smul_sub]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hμ, Real.coe_toNNReal μ hμ]

end Example1

/-! ### Example 2: Planar Affine Operator (`main.tex:254-273`) -/

section Example2

/-- Example 2 affine operator $T_2 : \mathbb{R}^2 \to \mathbb{R}^2$,
$T_2([x, y]^\top) = [2x + y - 1,\; -x - \frac{3}{2}y + 1]^\top$ (`main.tex:255-267`). -/
noncomputable def example2Op (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![2 * x 0 + x 1 - 1, -x 0 - (3 / 2 : ℝ) * x 1 + 1]

/-- Definitional unfolding of `example2Op`. -/
theorem example2Op_def :
    example2Op = fun x : EuclideanSpace ℝ (Fin 2) ↦
      toLp 2 ![2 * x 0 + x 1 - 1, -x 0 - (3 / 2 : ℝ) * x 1 + 1] :=
  rfl

/-- Evaluation formula for `example2Op`. -/
@[simp, grind =]
theorem example2Op_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example2Op x = toLp 2 ![2 * x 0 + x 1 - 1, -x 0 - (3 / 2 : ℝ) * x 1 + 1] :=
  rfl

/-- Linear-part matrix $\begin{bmatrix} 2 & 1 \\ -1 & -3/2 \end{bmatrix}$ of `example2Op`. -/
noncomputable def example2Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, 1; -1, -(3 / 2 : ℝ)]

/-- `example2Op` is not monotone, witnessed by $z_1 = [0, 0]^\top$ and $z_2 = [0, 1]^\top$ where
$\langle T_2(z_1) - T_2(z_2), z_1 - z_2 \rangle = -\frac{3}{2} < 0$ (`main.tex:269-272`). -/
theorem example2Op_not_isMonotoneOp : ¬ IsMonotoneOp example2Op := by
  intro hmono
  let z₁ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![0, 0]
  let z₂ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![0, 1]
  have h0 := hmono z₁ z₂
  have hcalc : ⟪example2Op z₁ - example2Op z₂, z₁ - z₂⟫_ℝ = -(3 / 2 : ℝ) := by
    rw [inner_fin2]
    simp only [z₁, z₂, example2Op_apply, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  linarith

/-- `example2Op` is $\frac{3}{2}$-hypomonotone (`main.tex:272`). -/
theorem example2Op_isHypomonotoneOp : IsHypomonotoneOp (3 / 2) example2Op := by
  rw [isHypomonotoneOp_iff]
  refine ⟨by norm_num, fun u v ↦ ?_⟩
  have hinner : ⟪example2Op u - example2Op v, u - v⟫_ℝ =
      2 * (u 0 - v 0) ^ 2 - (3 / 2 : ℝ) * (u 1 - v 1) ^ 2 := by
    rw [inner_fin2]
    simp only [example2Op_apply, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hinner, norm_sub_sq_fin2]
  nlinarith [sq_nonneg (u 0 - v 0)]

/-- The eigenvalue $\lambda = \frac{1}{4}(1 - \sqrt{33}) < 0$ of `example2Matrix` is negative and
is a root of its characteristic polynomial (`main.tex:272`). -/
theorem example2Matrix_eigenvalue_neg :
    let lam : ℝ := (1 - Real.sqrt 33) / 4
    lam < 0 ∧ example2Matrix.charpoly.IsRoot lam := by
  dsimp only
  have hsqrt : (1 : ℝ) < Real.sqrt 33 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  refine ⟨by linarith, ?_⟩
  rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two]
  simp only [example2Matrix, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  linear_combination (1 / 16 : ℝ) * hsq

/-- The linear part `example2Matrix` of `example2Op` is not normal
(`README.md#formalization-notes`). -/
theorem example2Matrix_not_isStarNormal : ¬ IsStarNormal example2Matrix := by
  rw [isStarNormal_iff, commute_iff_eq]
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [example2Matrix, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end Example2

/-! ### Extragradient Divergence on a Hypomonotone VI -/

section ExtragradientDivergence

/-- Matrix $\mathbf{A} = \begin{bmatrix} -2 & 0 \\ -1 & -2 \end{bmatrix}$ from Theorem
`\label{th:divergence}` (`main.tex:400-402`). -/
def divMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-2, 0; -1, -2]

/-- Linear operator $T(x) = \mathbf{A} x$ associated with `divMatrix`. -/
noncomputable def divLinOp : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin divMatrix

/-- Operator $F(x) = \mathbf{A} x$ on $\mathbb{R}^2$ (`main.tex:398-402`). -/
noncomputable def divOp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  divLinOp x

/-- Definitional unfolding of `divOp`. -/
theorem divOp_def : divOp = fun x : EuclideanSpace ℝ (Fin 2) ↦ divLinOp x := rfl

/-- Coordinate evaluation of `divOp`. -/
@[simp, grind =]
theorem divOp_apply (x : EuclideanSpace ℝ (Fin 2)) :
    divOp x = toLp 2 ![-2 * x 0, -x 0 - 2 * x 1] := by
  rw [divOp, divLinOp, toEuclideanLin_fin2_apply]
  ext i
  fin_cases i
  · simp [divMatrix]
  · simp [divMatrix]; ring

/-- Initial point $\mathbf{x}_0 = [1, 0]^\top \in \mathbb{R}^2$ (`main.tex:398`). -/
noncomputable def divInit : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![1, 0]

/-- Single-step extragradient amplification matrix
$\mathbf{M}(\gamma) = \mathbf{I} - \gamma \mathbf{A} + \gamma^2 \mathbf{A}^2$
(`main.tex:413`). -/
def egStepMatrix (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 - γ • divMatrix + γ ^ 2 • divMatrix ^ 2

/-- Explicit entry formula for `egStepMatrix γ` (`main.tex:416-419`). -/
theorem egStepMatrix_eq (γ : ℝ) :
    egStepMatrix γ = !![1 + 2 * γ + 4 * γ ^ 2, 0; γ + 4 * γ ^ 2, 1 + 2 * γ + 4 * γ ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [egStepMatrix, divMatrix, sq]; ring
  · simp [egStepMatrix, divMatrix, sq]
  · simp [egStepMatrix, divMatrix, sq]; ring
  · simp [egStepMatrix, divMatrix, sq]; ring

/-- Closed-form $k$-th power of `egStepMatrix γ` (`main.tex:437-441`). -/
theorem egStepMatrix_pow_eq (γ : ℝ) (k : ℕ) :
    egStepMatrix γ ^ k =
      !![(1 + 2 * γ + 4 * γ ^ 2) ^ k, 0;
        (k : ℝ) * (γ + 4 * γ ^ 2) * (1 + 2 * γ + 4 * γ ^ 2) ^ (k - 1),
        (1 + 2 * γ + 4 * γ ^ 2) ^ k] := by
  induction k with
  | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
      rw [pow_succ, ih, egStepMatrix_eq]
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.cons_mul, Nat.succ_eq_add_one,
          Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, Matrix.smul_cons, smul_eq_mul,
          mul_zero, Matrix.smul_empty, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero,
          Matrix.add_cons, zero_add, Matrix.empty_add_empty, Matrix.empty_mul,
          Equiv.symm_apply_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one, Nat.cast_add, Nat.cast_one,
          add_tsub_cancel_right]
        cases k with
        | zero => simp
        | succ m =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            rw [pow_succ' (1 + 2 * γ + 4 * γ ^ 2) m]
            ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

/-- One step of extragradient on `divOp` multiplies by `egStepMatrix γ` (`main.tex:410`). -/
theorem egSeq_divOp_succ (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    egSeq divOp γ x₀ (k + 1) =
      Matrix.toEuclideanLin (egStepMatrix γ) (egSeq divOp γ x₀ k) := by
  rw [egSeq_succ, egMid_eq, toEuclideanLin_fin2_apply]
  ext i
  fin_cases i <;> simp [divOp_apply, egStepMatrix_eq] <;> ring

/-- Explicit closed-form formula for the $k$-th extragradient iterate on `divOp` starting from
$\mathbf{x}_0 = [1, 0]^\top$ (`main.tex:437-441`):
$\mathbf{x}_k = \big[(1 + 2\gamma + 4\gamma^2)^k,\;
k(\gamma + 4\gamma^2)(1 + 2\gamma + 4\gamma^2)^{k-1}\big]^\top$. -/
theorem egSeq_divOp_eq (γ : ℝ) (k : ℕ) :
    egSeq divOp γ divInit k =
      toLp 2 ![(1 + 2 * γ + 4 * γ ^ 2) ^ k,
        (k : ℝ) * (γ + 4 * γ ^ 2) * (1 + 2 * γ + 4 * γ ^ 2) ^ (k - 1)] := by
  have hpow : ∀ m : ℕ,
      egSeq divOp γ divInit m = Matrix.toEuclideanLin (egStepMatrix γ ^ m) divInit := by
    intro m
    induction m with
    | zero =>
        rw [egSeq_zero, pow_zero, toEuclideanLin_fin2_one]
    | succ m ih =>
        rw [egSeq_divOp_succ, ih, pow_succ', toEuclideanLin_fin2_mul]
  rw [hpow, egStepMatrix_pow_eq, toEuclideanLin_fin2_apply]
  ext i
  fin_cases i <;> simp [divInit]

/-- For every step size $\gamma > 0$, the Euclidean norms $\|x_k\|$ of the extragradient
iterates on `divOp` from $x_0 = [1, 0]^\top$ are strictly increasing (`main.tex:443`). -/
theorem norm_egSeq_divOp_strictMono {γ : ℝ} (hγ : 0 < γ) :
    StrictMono (fun k ↦ ‖egSeq divOp γ divInit k‖) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  set r : ℝ := 1 + 2 * γ + 4 * γ ^ 2
  set s : ℝ := γ + 4 * γ ^ 2
  have hr : 1 < r := by nlinarith
  have hs : 0 < s := by nlinarith
  have hr_nonneg : 0 ≤ r := by linarith
  have hsq_k : ‖egSeq divOp γ divInit k‖ ^ 2 =
      (r ^ k) ^ 2 + ((k : ℝ) * s * r ^ (k - 1)) ^ 2 := by
    rw [egSeq_divOp_eq, norm_sq_fin2]
    simp [r, s]
  have hsq_succ : ‖egSeq divOp γ divInit (k + 1)‖ ^ 2 =
      (r ^ (k + 1)) ^ 2 + (((k + 1 : ℕ) : ℝ) * s * r ^ k) ^ 2 := by
    rw [egSeq_divOp_eq, norm_sq_fin2]
    simp [r, s]
  have h1 : (r ^ k) ^ 2 < (r ^ (k + 1)) ^ 2 := by
    have hrk : 0 < r ^ k := pow_pos (by linarith) k
    have hlt : r ^ k < r ^ (k + 1) := by
      rw [pow_succ]
      nlinarith
    nlinarith
  have h2 : ((k : ℝ) * s * r ^ (k - 1)) ^ 2 ≤ (((k + 1 : ℕ) : ℝ) * s * r ^ k) ^ 2 := by
    have hpow_le : r ^ (k - 1) ≤ r ^ k := pow_le_pow_right₀ hr.le (Nat.sub_le k 1)
    have hcast_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hbase_le : (k : ℝ) * s * r ^ (k - 1) ≤ ((k + 1 : ℕ) : ℝ) * s * r ^ k := by
      have hnonneg1 : 0 ≤ (k : ℝ) * s := mul_nonneg (Nat.cast_nonneg k) hs.le
      calc (k : ℝ) * s * r ^ (k - 1)
          ≤ (k : ℝ) * s * r ^ k := mul_le_mul_of_nonneg_left hpow_le hnonneg1
        _ ≤ ((k + 1 : ℕ) : ℝ) * s * r ^ k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcast_le hs.le)
              (pow_nonneg hr_nonneg k)
    have hnonneg_lhs : 0 ≤ (k : ℝ) * s * r ^ (k - 1) := by positivity
    nlinarith
  have hsq_lt : ‖egSeq divOp γ divInit k‖ ^ 2 < ‖egSeq divOp γ divInit (k + 1)‖ ^ 2 := by
    linarith
  nlinarith [norm_nonneg (egSeq divOp γ divInit k), norm_nonneg (egSeq divOp γ divInit (k + 1))]

/-- **Theorem (`\label{th:divergence}`, `main.tex:396-444`)**: for every step size $\gamma > 0$,
the sequence $\|x_k\|$ generated by the extragradient method (`\eqref{eq:eg}`) on `divOp` starting
from $x_0 = [1, 0]^\top$ diverges to $+\infty$ as $k \to \infty$. -/
theorem tendsto_norm_egSeq_divOp_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun k ↦ ‖egSeq divOp γ divInit k‖) atTop atTop := by
  set r : ℝ := 1 + 2 * γ + 4 * γ ^ 2
  have hr : 1 < r := by nlinarith
  refine tendsto_atTop_mono (fun k ↦ ?_) (tendsto_pow_atTop_atTop_of_one_lt hr)
  have h1 : (r ^ k) ^ 2 ≤ ‖egSeq divOp γ divInit k‖ ^ 2 := by
    rw [egSeq_divOp_eq, norm_sq_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, r]
    linarith [sq_nonneg ((k : ℝ) * (γ + 4 * γ ^ 2) * (1 + 2 * γ + 4 * γ ^ 2) ^ (k - 1))]
  have hrk_nonneg : 0 ≤ r ^ k := pow_nonneg (by linarith) k
  nlinarith [norm_nonneg (egSeq divOp γ divInit k)]

/-- Remark (`main.tex:447`): `divOp` is $\frac{5}{2}$-hypomonotone. -/
theorem divOp_isHypomonotoneOp : IsHypomonotoneOp (5 / 2) divOp := by
  rw [isHypomonotoneOp_iff]
  refine ⟨by norm_num, fun x y ↦ ?_⟩
  have hinner : ⟪divOp x - divOp y, x - y⟫_ℝ =
      -2 * (x 0 - y 0) ^ 2 - (x 0 - y 0) * (x 1 - y 1) - 2 * (x 1 - y 1) ^ 2 := by
    rw [inner_fin2]
    simp only [divOp_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  rw [hinner, norm_sub_sq_fin2]
  nlinarith [sq_nonneg ((x 0 - y 0) - (x 1 - y 1))]

/-- Remark (`main.tex:447`): `divOp` is not monotone. -/
theorem divOp_not_isMonotoneOp : ¬ IsMonotoneOp divOp := by
  intro hmono
  have h0 := hmono divInit 0
  have hcalc : ⟪divOp divInit - divOp 0, divInit - 0⟫_ℝ = -2 := by
    rw [inner_fin2]
    simp [divInit, divOp_apply]
  linarith

/-- The matrix `divMatrix` in Theorem `\label{th:divergence}` is not normal
(`README.md#formalization-notes`). -/
theorem divMatrix_not_isStarNormal : ¬ IsStarNormal divMatrix := by
  rw [isStarNormal_iff, commute_iff_eq]
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [divMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- The linear operator `divLinOp` is not normal (`README.md#formalization-notes`). -/
theorem divLinOp_not_isStarNormal : ¬ IsStarNormal divLinOp := by
  intro h
  have hmat := isStarNormal_toMatrix_of_isStarNormal (EuclideanSpace.basisFun (Fin 2) ℝ) h
  have heq : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis divLinOp = divMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [divLinOp, divMatrix, LinearMap.toMatrix_apply, toEuclideanLin_fin2_apply]
  rw [heq] at hmat
  exact divMatrix_not_isStarNormal hmat

end ExtragradientDivergence

/-! ### Saddle Game Numerical Experiment (`\eqref{eq:numerical_exp}`, `main.tex:456-482`) -/

section SaddleGameExperiment

/-- Matrix $\mathbf{B} = \begin{bmatrix} -2 & 1 \\ -1 & -2 \end{bmatrix}$ of the saddle gradient
operator for $\min_x \max_y (-x^2 + xy + y^2)$ (`main.tex:458-467`). -/
def expGameMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-2, 1; -1, -2]

/-- Linear operator $T(x, y) = (-2x + y, -x - 2y)$ associated with `expGameMatrix`. -/
noncomputable def expGameLinOp : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin expGameMatrix

/-- Saddle gradient operator $F([x, y]^\top) = [-2x + y, -x - 2y]^\top$ of
`\eqref{eq:numerical_exp}` (`main.tex:463-467`). -/
noncomputable def expGameOp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  expGameLinOp x

/-- Coordinate evaluation of `expGameOp`. -/
@[simp, grind =]
theorem expGameOp_apply (x : EuclideanSpace ℝ (Fin 2)) :
    expGameOp x = toLp 2 ![-2 * x 0 + x 1, -x 0 - 2 * x 1] := by
  rw [expGameOp, expGameLinOp, toEuclideanLin_fin2_apply]
  ext i
  fin_cases i
  · simp [expGameMatrix]
  · simp [expGameMatrix]; ring

/-- The matrix `expGameMatrix` is normal ($\mathbf{B} \mathbf{B}^\top = 5 \mathbf{I} =
\mathbf{B}^\top \mathbf{B}$). -/
theorem expGameMatrix_isStarNormal : IsStarNormal expGameMatrix := by
  rw [isStarNormal_iff, commute_iff_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [expGameMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The saddle gradient operator `expGameLinOp` is normal (`main.tex:468`). -/
theorem expGameLinOp_isStarNormal : IsStarNormal expGameLinOp := by
  have hadj : LinearMap.adjoint expGameLinOp = Matrix.toEuclideanLin expGameMatrixᵀ := by
    apply LinearMap.ext_iff.mpr
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.adjoint_inner_left, inner_fin2, inner_fin2]
    simp only [expGameLinOp, toEuclideanLin_fin2_apply, expGameMatrix, Matrix.transpose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [isStarNormal_iff, commute_iff_eq]
  have hstar : star expGameLinOp = LinearMap.adjoint expGameLinOp := rfl
  rw [hstar, hadj]
  have hcomm : expGameMatrixᵀ * expGameMatrix = expGameMatrix * expGameMatrixᵀ :=
    expGameMatrix_isStarNormal.star_comm_self.eq
  apply LinearMap.ext
  intro x
  simp only [mul_apply_eq_comp, expGameLinOp]
  rw [← toEuclideanLin_fin2_mul, hcomm, toEuclideanLin_fin2_mul]

/-- The complexified operator `(expGameLinOp).baseChange ℂ` has eigenvalue $\lambda = -2 + i$
with real part $\mathfrak{R}(\lambda) = -2 < 0$ (`main.tex:468`). -/
theorem expGameLinOp_hasEigenvalue :
    Module.End.HasEigenvalue (expGameLinOp.baseChange ℂ) (-2 + Complex.I) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![0, 1]
  let v : ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin 2) := (1 : ℂ) ⊗ₜ e₀ + Complex.I ⊗ₜ e₁
  have hTe₀ : expGameLinOp e₀ = (-2 : ℝ) • e₀ - e₁ := by
    rw [expGameLinOp, toEuclideanLin_fin2_apply]
    ext i
    fin_cases i <;> simp [e₀, e₁, expGameMatrix]
  have hTe₁ : expGameLinOp e₁ = e₀ + (-2 : ℝ) • e₁ := by
    rw [expGameLinOp, toEuclideanLin_fin2_apply]
    ext i
    fin_cases i <;> simp [e₀, e₁, expGameMatrix]
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    simp only [v, map_add, LinearMap.baseChange_tmul, hTe₀, hTe₁, TensorProduct.tmul_sub,
      TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add,
      Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_ofNat, smul_eq_mul, mul_one]
    have hcoeff0 : (-2 : ℂ) + Complex.I = -2 + Complex.I := rfl
    have hcoeff1 : (-1 : ℂ) + (-2 : ℂ) * Complex.I = (-2 + Complex.I) * Complex.I := by
      apply Complex.ext <;> simp
    calc (-2 : ℂ) ⊗ₜ[ℝ] e₀ - (1 : ℂ) ⊗ₜ[ℝ] e₁ +
          (Complex.I ⊗ₜ[ℝ] e₀ + (-2 * Complex.I) ⊗ₜ[ℝ] e₁)
        = ((-2 : ℂ) + Complex.I) ⊗ₜ[ℝ] e₀ +
            ((-1 : ℂ) + (-2 : ℂ) * Complex.I) ⊗ₜ[ℝ] e₁ := by
          rw [TensorProduct.add_tmul, TensorProduct.add_tmul, sub_eq_add_neg,
            ← TensorProduct.neg_tmul]
          abel
      _ = (-2 + Complex.I) ⊗ₜ[ℝ] e₀ + ((-2 + Complex.I) * Complex.I) ⊗ₜ[ℝ] e₁ := by
          rw [hcoeff0, hcoeff1]
  · intro hv0
    have hfst := congr_arg (fun z : ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      (TensorProduct.lid ℝ (EuclideanSpace ℝ (Fin 2)))
        ((LinearMap.rTensor (EuclideanSpace ℝ (Fin 2)) Complex.reLm) z)) hv0
    simp [v, e₀, e₁] at hfst

/-- By the Normal Spectral Characterization Theorem (`normal_spectral_characterization`),
`expGameOp` is hypomonotone and not monotone (`main.tex:468`), confirming joint non-vacuity of the
hypotheses of `normal_spectral_characterization` on a genuine normal saddle operator. -/
theorem expGameOp_isHypomonotone_and_not_isMonotone :
    IsHypomonotone expGameOp ∧ ¬ IsMonotoneOp expGameOp :=
  normal_spectral_characterization expGameLinOp_isStarNormal expGameLinOp_hasEigenvalue
    (by simp)

/-- For every step size $\gamma > 0$ (including $\gamma = 0.5$ in Figure 1, `main.tex:475-482`)
and every nonzero initial point $x_0 \ne 0$, the extragradient sequence on `expGameOp` diverges
to $+\infty$ in norm. -/
theorem tendsto_norm_egSeq_expGameOp_atTop {γ : ℝ} (hγ : 0 < γ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0) :
    Tendsto (fun k ↦ ‖egSeq expGameOp γ x₀ k‖) atTop atTop := by
  set c : ℝ := 1 + 2 * γ + 3 * γ ^ 2
  set d : ℝ := γ + 4 * γ ^ 2
  have hone_step : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖x - γ • expGameOp (egMid expGameOp γ x)‖ ^ 2 = (c ^ 2 + d ^ 2) * ‖x‖ ^ 2 := by
    intro x
    rw [norm_sq_fin2, norm_sq_fin2]
    simp only [egMid_eq, expGameOp_apply, PiLp.sub_apply, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, c, d]
    ring
  have hiter_sq : ∀ k : ℕ, ‖egSeq expGameOp γ x₀ k‖ ^ 2 = (c ^ 2 + d ^ 2) ^ k * ‖x₀‖ ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [egSeq_succ, hone_step, ih, pow_succ']
        ring
  have hbase : 1 < c ^ 2 + d ^ 2 := by
    have hc : 1 < c := by nlinarith
    have hd : 0 < d := by nlinarith
    nlinarith
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hnorm_eq : ∀ k : ℕ, ‖egSeq expGameOp γ x₀ k‖ = Real.sqrt (c ^ 2 + d ^ 2) ^ k * ‖x₀‖ := by
    intro k
    have hnonneg : 0 ≤ Real.sqrt (c ^ 2 + d ^ 2) ^ k * ‖x₀‖ := by positivity
    have hsq : (Real.sqrt (c ^ 2 + d ^ 2) ^ k * ‖x₀‖) ^ 2 = ‖egSeq expGameOp γ x₀ k‖ ^ 2 := by
      rw [hiter_sq, mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
        Real.sq_sqrt (by positivity : 0 ≤ c ^ 2 + d ^ 2)]
    nlinarith [norm_nonneg (egSeq expGameOp γ x₀ k)]
  have hsqrt_gt : 1 < Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hbase
  simp_rw [hnorm_eq]
  exact Filter.Tendsto.atTop_mul_const hx₀_pos (tendsto_pow_atTop_atTop_of_one_lt hsqrt_gt)

end SaddleGameExperiment

end Papers.arxiv_2410_09182
