module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayobami Olajube, Satish Vedula, Koto
   Omiloli, and Olugbenga Moses Anubi, "Fault-Ride-Through (FRT) Control of a grid-connected
   Fixed-Speed Wind Energy Conversion System using STATCOM", arXiv:2407.03429 (v1),
   https://arxiv.org/abs/2407.03429v1. Original paper copyright (c) 2024 Ayobami Olajube, Satish
   Vedula, Koto Omiloli, and Olugbenga Moses Anubi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Park $dq0$ Coordinate Transformation and Three-Phase AC Preliminaries

Lean 4 formalization of the linear-algebraic and differential-calculus foundations of Section II
(*Notations and Preliminaries*) of Olajube, Vedula, Omiloli, and Anubi (`arXiv:2407.03429v1`),
covering the $2 \times 2$ skew-symmetric rotation generator $J$, balanced three-phase vectors
orthogonal to $\mathbf{1}_3$, $2\pi / 3$-shifted three-phase trigonometric identities, H. Park's
power-invariant $dq0$ orthogonal transformation $T(\theta) \in \mathrm{SO}(3)$, the two-axis $dq$
projection on the balanced subspace, symmetric three-phase AC waveforms at grid frequency
$\dot{\theta} = \omega$, and the rotating-frame time-differentiation identity for $dq$-projected
three-phase trajectories (all declarations in `namespace Papers.arxiv_2407_03429`).

## Main declarations

- **Skew-symmetric $2 \times 2$ generator $J$**:
  - `skewJ`, `skewJ_def`, `transpose_skewJ`, `skewJ_mul_skewJ`, `skewJ_sq`, `det_skewJ`.
  - `dotProduct_skewJ_mulVec_self`, `dotProduct_skewJ_mulVec_comm`,
    `dotProduct_self_add_skewJ_mulVec`, `dotProduct_self_sub_skewJ_mulVec`,
    `dotProduct_add_skewJ_mulVec_self`, `dotProduct_sub_skewJ_mulVec_self`.
- **All-ones vector $\mathbf{1}_n$ and balanced three-phase subspace**:
  - `onesVec`, `onesVec_def`, `onesVec_apply`.
  - `IsBalancedThreePhase`, `isBalancedThreePhase_def`, `isBalancedThreePhase_iff`,
    `IsBalancedThreePhase.zero`, `IsBalancedThreePhase.add`, `IsBalancedThreePhase.neg`,
    `IsBalancedThreePhase.sub`, `IsBalancedThreePhase.smul`.
- **Three-phase trigonometric identities ($2\pi / 3$ phase shifts)**:
  - `sin_threePhase_sum`, `cos_threePhase_sum`, `sin_sq_threePhase_sum`, `cos_sq_threePhase_sum`,
    `sin_mul_cos_threePhase_sum`.
- **Park $dq0$ transformation matrix $T(\theta)$**:
  - `parkMatrix`, `parkMatrix_def`, `parkMatrix_mul_transpose`, `parkMatrix_transpose_mul`,
    `det_parkMatrix`, `isUnit_parkMatrix`, `parkMatrix_inv_eq_transpose`,
    `parkMatrix_mem_orthogonalGroup`, `parkMatrix_mem_specialOrthogonalGroup`.
- **Park coordinate map, $dq$ projection, symmetric AC signals, and time differentiation**:
  - `parkTransform`, `parkInverseTransform`, `parkLinearEquiv`, `dotProduct_parkTransform`,
    `parkTransform_two_eq_zero_iff`, `isBalancedThreePhase_parkInverseTransform_iff`.
  - `parkDQProj`, `parkDQProj_mul_transpose`, `parkDQProj_transpose_mulVec_of_balanced`,
    `dotProduct_parkDQProj_mulVec_of_balanced`.
  - `symmetricThreePhase`, `isBalancedThreePhase_symmetricThreePhase`,
    `parkTransform_symmetricThreePhase`, `parkDQProj_mulVec_symmetricThreePhase`.
  - `HasGridFrequency`, `hasGridFrequency_iff`, `hasDerivAt_parkDQProj_mulVec`,
    `HasGridFrequency.hasDerivAt_parkDQProj_mulVec`.

## Source correspondence

- Section II (`\label{sec:notations}`, `main.tex` lines 105–143):
  - Skew-symmetric $2 \times 2$ matrix $J = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$ and
    all-ones column vector $\mathbf{1}_n$ (`main.tex` lines 110–113):
    `skewJ`, `transpose_skewJ`, `skewJ_mul_skewJ`, `dotProduct_skewJ_mulVec_self`,
    `dotProduct_sub_skewJ_mulVec_self`, `onesVec`, `IsBalancedThreePhase`.
  - Park $dq0$ transformation matrix $T(\theta)$ and orthogonality $T^\top(\theta) = T^{-1}(\theta)$
    (`\label{park}`, `main.tex` lines 115–124):
    `parkMatrix`, `parkMatrix_mul_transpose`, `parkMatrix_transpose_mul`, `det_parkMatrix`,
    `parkMatrix_inv_eq_transpose`, `parkMatrix_mem_orthogonalGroup`,
    `parkMatrix_mem_specialOrthogonalGroup`.
  - Symmetric three-phase AC signal $x_{abc}(t)$, grid-frequency phase relation
    $\dot{\theta} = \omega$, and synchronous-frame coordinates $x_{dq0}(t) = T(\theta) x_{abc}(t)$
    (`main.tex` lines 125–142):
    `parkTransform`, `parkInverseTransform`, `parkLinearEquiv`, `parkDQProj`,
    `symmetricThreePhase`, `parkTransform_symmetricThreePhase`,
    `parkDQProj_mulVec_symmetricThreePhase`, `HasGridFrequency`, `hasDerivAt_parkDQProj_mulVec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_03429

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ ⟨_ | _ | _ | i, hi⟩
    · exact h0
    · exact h1
    · exact h2
    · omega

/-! ### Skew-symmetric $2 \times 2$ generator $J$ -/

/-- The canonical $2 \times 2$ skew-symmetric rotation generator
$J = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$ coupling the direct ($d$) and quadrature ($q$)
axes in synchronous-frame machine and converter dynamics. -/
def skewJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-1, 0]]

/-- Definitional equation for `skewJ`. -/
theorem skewJ_def : skewJ = Matrix.of ![![0, 1], ![-1, 0]] := by
  rfl

@[simp, grind =]
theorem skewJ_zero_zero : skewJ 0 0 = 0 := by
  rfl

@[simp, grind =]
theorem skewJ_zero_one : skewJ 0 1 = 1 := by
  rfl

@[simp, grind =]
theorem skewJ_one_zero : skewJ 1 0 = -1 := by
  rfl

@[simp, grind =]
theorem skewJ_one_one : skewJ 1 1 = 0 := by
  rfl

@[simp, grind =]
theorem skewJ_mulVec_zero (x : Fin 2 → ℝ) : skewJ.mulVec x 0 = x 1 := by
  simp [skewJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
theorem skewJ_mulVec_one (x : Fin 2 → ℝ) : skewJ.mulVec x 1 = -x 0 := by
  simp [skewJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `skewJ` is skew-symmetric: $J^\top = -J$. -/
@[simp]
theorem transpose_skewJ : skewJ.transpose = -skewJ := by
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp [Fin.forall_fin_two]

/-- `skewJ` is a complex-structure matrix satisfying $J^2 = -I_2$ under matrix multiplication. -/
@[simp]
theorem skewJ_mul_skewJ : skewJ * skewJ = -1 := by
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- `skewJ` squared equals $-I_2$. -/
@[simp]
theorem skewJ_sq : skewJ ^ 2 = -1 := by
  rw [sq, skewJ_mul_skewJ]

/-- The determinant of `skewJ` equals $1$. -/
@[simp]
theorem det_skewJ : skewJ.det = 1 := by
  simp [Matrix.det_fin_two]

/-- Every planar vector $x \in \mathbb{R}^2$ is orthogonal to $J x$. -/
theorem dotProduct_skewJ_mulVec_self (x : Fin 2 → ℝ) : dotProduct x (skewJ.mulVec x) = 0 := by
  simp only [dotProduct, Fin.sum_univ_two, skewJ_mulVec_zero, skewJ_mulVec_one]
  ring

/-- Skew-adjointness of `skewJ` with respect to the Euclidean dot product on $\mathbb{R}^2$:
$x^\top J y = -y^\top J x$. -/
theorem dotProduct_skewJ_mulVec_comm (x y : Fin 2 → ℝ) :
    dotProduct x (skewJ.mulVec y) = -dotProduct y (skewJ.mulVec x) := by
  simp only [dotProduct, Fin.sum_univ_two, skewJ_mulVec_zero, skewJ_mulVec_one]
  ring

/-- Quadratic form of $a I_2 + b J$: the skew-symmetric part $b J$ contributes zero, leaving
$x^\top (a I_2 + b J) x = a (x^\top x)$. -/
theorem dotProduct_self_add_skewJ_mulVec (a b : ℝ) (x : Fin 2 → ℝ) :
    dotProduct x (((a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • skewJ)).mulVec x) =
      a * dotProduct x x := by
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
    Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, skewJ_mulVec_zero,
    skewJ_mulVec_one]
  ring

/-- Quadratic form of $a I_2 - b J$: the skew-symmetric part $-b J$ contributes zero, leaving
$x^\top (a I_2 - b J) x = a (x^\top x)$. -/
theorem dotProduct_self_sub_skewJ_mulVec (a b : ℝ) (x : Fin 2 → ℝ) :
    dotProduct x (((a • (1 : Matrix (Fin 2) (Fin 2) ℝ) - b • skewJ)).mulVec x) =
      a * dotProduct x x := by
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
    Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, skewJ_mulVec_zero,
    skewJ_mulVec_one]
  ring

/-- Euclidean norm-square scaling of $a I_2 + b J$:
$\|(a I_2 + b J) x\|_2^2 = (a^2 + b^2) \|x\|_2^2$. -/
theorem dotProduct_add_skewJ_mulVec_self (a b : ℝ) (x : Fin 2 → ℝ) :
    dotProduct (((a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • skewJ)).mulVec x)
        (((a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • skewJ)).mulVec x) =
      (a ^ 2 + b ^ 2) * dotProduct x x := by
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
    Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, skewJ_mulVec_zero,
    skewJ_mulVec_one]
  ring

/-- Euclidean norm-square scaling of $a I_2 - b J$:
$\|(a I_2 - b J) x\|_2^2 = (a^2 + b^2) \|x\|_2^2$. -/
theorem dotProduct_sub_skewJ_mulVec_self (a b : ℝ) (x : Fin 2 → ℝ) :
    dotProduct (((a • (1 : Matrix (Fin 2) (Fin 2) ℝ) - b • skewJ)).mulVec x)
        (((a • (1 : Matrix (Fin 2) (Fin 2) ℝ) - b • skewJ)).mulVec x) =
      (a ^ 2 + b ^ 2) * dotProduct x x := by
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
    Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, skewJ_mulVec_zero,
    skewJ_mulVec_one]
  ring

/-! ### All-ones vector $\mathbf{1}_n$ and balanced three-phase subspace -/

/-- The all-ones vector $\mathbf{1}_n \in \mathbb{R}^n$ with every coordinate equal to $1$. -/
def onesVec (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ 1

/-- Definitional equation for `onesVec`. -/
theorem onesVec_def (n : ℕ) : onesVec n = fun _ ↦ 1 := by
  rfl

@[simp, grind =]
theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := by
  rfl

/-- A three-phase vector $x \in \mathbb{R}^3$ is balanced if it is orthogonal to $\mathbf{1}_3$,
equivalently if its zero-sequence sum $x_a + x_b + x_c$ vanishes. -/
def IsBalancedThreePhase (x : Fin 3 → ℝ) : Prop :=
  dotProduct (onesVec 3) x = 0

/-- Definitional characterization of `IsBalancedThreePhase`. -/
theorem isBalancedThreePhase_def (x : Fin 3 → ℝ) :
    IsBalancedThreePhase x ↔ dotProduct (onesVec 3) x = 0 := by
  rfl

@[simp, grind =]
theorem isBalancedThreePhase_iff (x : Fin 3 → ℝ) :
    IsBalancedThreePhase x ↔ x 0 + x 1 + x 2 = 0 := by
  simp [IsBalancedThreePhase, dotProduct, Fin.sum_univ_three]

/-- The zero three-phase vector is balanced. -/
theorem IsBalancedThreePhase.zero : IsBalancedThreePhase 0 := by
  simp

/-- Pointwise sum of balanced three-phase vectors is balanced. -/
theorem IsBalancedThreePhase.add {x y : Fin 3 → ℝ} (hx : IsBalancedThreePhase x)
    (hy : IsBalancedThreePhase y) : IsBalancedThreePhase (x + y) := by
  rw [isBalancedThreePhase_iff] at hx hy ⊢
  simp only [Pi.add_apply]
  linarith

/-- Pointwise negation of a balanced three-phase vector is balanced. -/
theorem IsBalancedThreePhase.neg {x : Fin 3 → ℝ} (hx : IsBalancedThreePhase x) :
    IsBalancedThreePhase (-x) := by
  rw [isBalancedThreePhase_iff] at hx ⊢
  simp only [Pi.neg_apply]
  linarith

/-- Pointwise difference of balanced three-phase vectors is balanced. -/
theorem IsBalancedThreePhase.sub {x y : Fin 3 → ℝ} (hx : IsBalancedThreePhase x)
    (hy : IsBalancedThreePhase y) : IsBalancedThreePhase (x - y) := by
  rw [isBalancedThreePhase_iff] at hx hy ⊢
  simp only [Pi.sub_apply]
  linarith

/-- Scalar multiple of a balanced three-phase vector is balanced. -/
theorem IsBalancedThreePhase.smul {x : Fin 3 → ℝ} (c : ℝ) (hx : IsBalancedThreePhase x) :
    IsBalancedThreePhase (c • x) := by
  rw [isBalancedThreePhase_iff] at hx ⊢
  simp only [Pi.smul_apply, smul_eq_mul]
  calc c * x 0 + c * x 1 + c * x 2 = c * (x 0 + x 1 + x 2) := by ring
    _ = 0 := by rw [hx, mul_zero]

/-! ### Three-phase trigonometric identities ($2\pi / 3$ phase shifts) -/

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

/-- Balanced sum of $2\pi / 3$-shifted sines:
$\sin\theta + \sin(\theta - 2\pi/3) + \sin(\theta + 2\pi/3) = 0$. -/
theorem sin_threePhase_sum (θ : ℝ) :
    Real.sin θ + Real.sin (θ - 2 * Real.pi / 3) + Real.sin (θ + 2 * Real.pi / 3) = 0 := by
  rw [Real.sin_sub, Real.sin_add, cos_two_pi_div_three, sin_two_pi_div_three]
  ring

/-- Balanced sum of $2\pi / 3$-shifted cosines:
$\cos\theta + \cos(\theta - 2\pi/3) + \cos(\theta + 2\pi/3) = 0$. -/
theorem cos_threePhase_sum (θ : ℝ) :
    Real.cos θ + Real.cos (θ - 2 * Real.pi / 3) + Real.cos (θ + 2 * Real.pi / 3) = 0 := by
  rw [Real.cos_sub, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three]
  ring

/-- Sum of squares of $2\pi / 3$-shifted sines:
$\sin^2\theta + \sin^2(\theta - 2\pi/3) + \sin^2(\theta + 2\pi/3) = 3/2$. -/
theorem sin_sq_threePhase_sum (θ : ℝ) :
    Real.sin θ ^ 2 + Real.sin (θ - 2 * Real.pi / 3) ^ 2 +
      Real.sin (θ + 2 * Real.pi / 3) ^ 2 = 3 / 2 := by
  calc Real.sin θ ^ 2 + Real.sin (θ - 2 * Real.pi / 3) ^ 2 +
        Real.sin (θ + 2 * Real.pi / 3) ^ 2
      = (3 / 2) * Real.sin θ ^ 2 + (1 / 2) * Real.cos θ ^ 2 * Real.sqrt 3 ^ 2 := by
          rw [Real.sin_sub, Real.sin_add, cos_two_pi_div_three, sin_two_pi_div_three]
          ring
    _ = (3 / 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
          rw [Real.sq_sqrt (by positivity)]
          ring
    _ = 3 / 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Sum of squares of $2\pi / 3$-shifted cosines:
$\cos^2\theta + \cos^2(\theta - 2\pi/3) + \cos^2(\theta + 2\pi/3) = 3/2$. -/
theorem cos_sq_threePhase_sum (θ : ℝ) :
    Real.cos θ ^ 2 + Real.cos (θ - 2 * Real.pi / 3) ^ 2 +
      Real.cos (θ + 2 * Real.pi / 3) ^ 2 = 3 / 2 := by
  calc Real.cos θ ^ 2 + Real.cos (θ - 2 * Real.pi / 3) ^ 2 +
        Real.cos (θ + 2 * Real.pi / 3) ^ 2
      = (3 / 2) * Real.cos θ ^ 2 + (1 / 2) * Real.sin θ ^ 2 * Real.sqrt 3 ^ 2 := by
          rw [Real.cos_sub, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three]
          ring
    _ = (3 / 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
          rw [Real.sq_sqrt (by positivity)]
          ring
    _ = 3 / 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Cross-orthogonality of $2\pi / 3$-shifted sines and cosines:
$\sin\theta\cos\theta + \sin(\theta - 2\pi/3)\cos(\theta - 2\pi/3)
+ \sin(\theta + 2\pi/3)\cos(\theta + 2\pi/3) = 0$. -/
theorem sin_mul_cos_threePhase_sum (θ : ℝ) :
    Real.sin θ * Real.cos θ +
      Real.sin (θ - 2 * Real.pi / 3) * Real.cos (θ - 2 * Real.pi / 3) +
      Real.sin (θ + 2 * Real.pi / 3) * Real.cos (θ + 2 * Real.pi / 3) = 0 := by
  calc Real.sin θ * Real.cos θ +
        Real.sin (θ - 2 * Real.pi / 3) * Real.cos (θ - 2 * Real.pi / 3) +
        Real.sin (θ + 2 * Real.pi / 3) * Real.cos (θ + 2 * Real.pi / 3)
      = (3 / 2) * Real.sin θ * Real.cos θ -
          (1 / 2) * Real.sin θ * Real.cos θ * Real.sqrt 3 ^ 2 := by
          rw [Real.sin_sub, Real.sin_add, Real.cos_sub, Real.cos_add,
            cos_two_pi_div_three, sin_two_pi_div_three]
          ring
    _ = 0 := by
          rw [Real.sq_sqrt (by positivity)]
          ring

/-! ### Park $dq0$ transformation matrix $T(\theta)$ -/

/-- Power-invariant Park $dq0$ transformation matrix $T(\theta) \in \mathbb{R}^{3 \times 3}$ at
electrical phase angle $\theta \in \mathbb{R}$, mapping three-phase $(a, b, c)$ quantities to
synchronous $(d, q, 0)$ coordinates. -/
noncomputable def parkMatrix (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![Real.sqrt (2 / 3) * Real.sin θ,
        Real.sqrt (2 / 3) * Real.sin (θ - 2 * Real.pi / 3),
        Real.sqrt (2 / 3) * Real.sin (θ + 2 * Real.pi / 3)],
      ![Real.sqrt (2 / 3) * Real.cos θ,
        Real.sqrt (2 / 3) * Real.cos (θ - 2 * Real.pi / 3),
        Real.sqrt (2 / 3) * Real.cos (θ + 2 * Real.pi / 3)],
      ![Real.sqrt (2 / 3) * (1 / Real.sqrt 2),
        Real.sqrt (2 / 3) * (1 / Real.sqrt 2),
        Real.sqrt (2 / 3) * (1 / Real.sqrt 2)]]

/-- Definitional equation for `parkMatrix`. -/
theorem parkMatrix_def (θ : ℝ) :
    parkMatrix θ =
      Matrix.of
        ![![Real.sqrt (2 / 3) * Real.sin θ,
            Real.sqrt (2 / 3) * Real.sin (θ - 2 * Real.pi / 3),
            Real.sqrt (2 / 3) * Real.sin (θ + 2 * Real.pi / 3)],
          ![Real.sqrt (2 / 3) * Real.cos θ,
            Real.sqrt (2 / 3) * Real.cos (θ - 2 * Real.pi / 3),
            Real.sqrt (2 / 3) * Real.cos (θ + 2 * Real.pi / 3)],
          ![Real.sqrt (2 / 3) * (1 / Real.sqrt 2),
            Real.sqrt (2 / 3) * (1 / Real.sqrt 2),
            Real.sqrt (2 / 3) * (1 / Real.sqrt 2)]] := by
  rfl

@[simp, grind =]
theorem parkMatrix_zero_zero (θ : ℝ) : parkMatrix θ 0 0 = Real.sqrt (2 / 3) * Real.sin θ := by
  rfl

@[simp, grind =]
theorem parkMatrix_zero_one (θ : ℝ) :
    parkMatrix θ 0 1 = Real.sqrt (2 / 3) * Real.sin (θ - 2 * Real.pi / 3) := by
  rfl

@[simp, grind =]
theorem parkMatrix_zero_two (θ : ℝ) :
    parkMatrix θ 0 2 = Real.sqrt (2 / 3) * Real.sin (θ + 2 * Real.pi / 3) := by
  rfl

@[simp, grind =]
theorem parkMatrix_one_zero (θ : ℝ) : parkMatrix θ 1 0 = Real.sqrt (2 / 3) * Real.cos θ := by
  rfl

@[simp, grind =]
theorem parkMatrix_one_one (θ : ℝ) :
    parkMatrix θ 1 1 = Real.sqrt (2 / 3) * Real.cos (θ - 2 * Real.pi / 3) := by
  rfl

@[simp, grind =]
theorem parkMatrix_one_two (θ : ℝ) :
    parkMatrix θ 1 2 = Real.sqrt (2 / 3) * Real.cos (θ + 2 * Real.pi / 3) := by
  rfl

@[simp, grind =]
theorem parkMatrix_two_zero (θ : ℝ) :
    parkMatrix θ 2 0 = Real.sqrt (2 / 3) * (1 / Real.sqrt 2) := by
  rfl

@[simp, grind =]
theorem parkMatrix_two_one (θ : ℝ) :
    parkMatrix θ 2 1 = Real.sqrt (2 / 3) * (1 / Real.sqrt 2) := by
  rfl

@[simp, grind =]
theorem parkMatrix_two_two (θ : ℝ) :
    parkMatrix θ 2 2 = Real.sqrt (2 / 3) * (1 / Real.sqrt 2) := by
  rfl

private lemma sq_sqrt_two_div_three : Real.sqrt (2 / 3) ^ 2 = 2 / 3 :=
  Real.sq_sqrt (by positivity)

private lemma sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by positivity)

private lemma sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 :=
  (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma sqrt_two_div_three_ne_zero : Real.sqrt (2 / 3) ≠ 0 :=
  (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Row-orthonormality of the Park matrix: $T(\theta) T^\top(\theta) = I_3$. -/
@[simp]
theorem parkMatrix_mul_transpose (θ : ℝ) : parkMatrix θ * (parkMatrix θ).transpose = 1 := by
  have hrow00 :
      (parkMatrix θ * (parkMatrix θ).transpose) 0 0 = 1 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      parkMatrix_zero_zero, parkMatrix_zero_one, parkMatrix_zero_two]
    calc Real.sqrt (2 / 3) * Real.sin θ * (Real.sqrt (2 / 3) * Real.sin θ) +
          Real.sqrt (2 / 3) * Real.sin (θ - 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * Real.sin (θ - 2 * Real.pi / 3)) +
          Real.sqrt (2 / 3) * Real.sin (θ + 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * Real.sin (θ + 2 * Real.pi / 3))
        = Real.sqrt (2 / 3) ^ 2 *
            (Real.sin θ ^ 2 + Real.sin (θ - 2 * Real.pi / 3) ^ 2 +
              Real.sin (θ + 2 * Real.pi / 3) ^ 2) := by ring
      _ = 1 := by rw [sq_sqrt_two_div_three, sin_sq_threePhase_sum]; norm_num
  have hrow11 :
      (parkMatrix θ * (parkMatrix θ).transpose) 1 1 = 1 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      parkMatrix_one_zero, parkMatrix_one_one, parkMatrix_one_two]
    calc Real.sqrt (2 / 3) * Real.cos θ * (Real.sqrt (2 / 3) * Real.cos θ) +
          Real.sqrt (2 / 3) * Real.cos (θ - 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * Real.cos (θ - 2 * Real.pi / 3)) +
          Real.sqrt (2 / 3) * Real.cos (θ + 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * Real.cos (θ + 2 * Real.pi / 3))
        = Real.sqrt (2 / 3) ^ 2 *
            (Real.cos θ ^ 2 + Real.cos (θ - 2 * Real.pi / 3) ^ 2 +
              Real.cos (θ + 2 * Real.pi / 3) ^ 2) := by ring
      _ = 1 := by rw [sq_sqrt_two_div_three, cos_sq_threePhase_sum]; norm_num
  have hrow22 :
      (parkMatrix θ * (parkMatrix θ).transpose) 2 2 = 1 := by
    have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, sq_sqrt_two]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      parkMatrix_two_zero, parkMatrix_two_one, parkMatrix_two_two]
    calc Real.sqrt (2 / 3) * (1 / Real.sqrt 2) * (Real.sqrt (2 / 3) * (1 / Real.sqrt 2)) +
          Real.sqrt (2 / 3) * (1 / Real.sqrt 2) * (Real.sqrt (2 / 3) * (1 / Real.sqrt 2)) +
          Real.sqrt (2 / 3) * (1 / Real.sqrt 2) * (Real.sqrt (2 / 3) * (1 / Real.sqrt 2))
        = 3 * Real.sqrt (2 / 3) ^ 2 * (1 / Real.sqrt 2) ^ 2 := by ring
      _ = 1 := by rw [sq_sqrt_two_div_three, h2]; norm_num
  have hrow01 :
      (parkMatrix θ * (parkMatrix θ).transpose) 0 1 = 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      parkMatrix_zero_zero, parkMatrix_zero_one, parkMatrix_zero_two,
      parkMatrix_one_zero, parkMatrix_one_one, parkMatrix_one_two]
    calc Real.sqrt (2 / 3) * Real.sin θ * (Real.sqrt (2 / 3) * Real.cos θ) +
          Real.sqrt (2 / 3) * Real.sin (θ - 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * Real.cos (θ - 2 * Real.pi / 3)) +
          Real.sqrt (2 / 3) * Real.sin (θ + 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * Real.cos (θ + 2 * Real.pi / 3))
        = Real.sqrt (2 / 3) ^ 2 *
            (Real.sin θ * Real.cos θ +
              Real.sin (θ - 2 * Real.pi / 3) * Real.cos (θ - 2 * Real.pi / 3) +
              Real.sin (θ + 2 * Real.pi / 3) * Real.cos (θ + 2 * Real.pi / 3)) := by ring
      _ = 0 := by rw [sin_mul_cos_threePhase_sum, mul_zero]
  have hrow02 :
      (parkMatrix θ * (parkMatrix θ).transpose) 0 2 = 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      parkMatrix_zero_zero, parkMatrix_zero_one, parkMatrix_zero_two,
      parkMatrix_two_zero, parkMatrix_two_one, parkMatrix_two_two]
    calc Real.sqrt (2 / 3) * Real.sin θ * (Real.sqrt (2 / 3) * (1 / Real.sqrt 2)) +
          Real.sqrt (2 / 3) * Real.sin (θ - 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * (1 / Real.sqrt 2)) +
          Real.sqrt (2 / 3) * Real.sin (θ + 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * (1 / Real.sqrt 2))
        = Real.sqrt (2 / 3) ^ 2 * (1 / Real.sqrt 2) *
            (Real.sin θ + Real.sin (θ - 2 * Real.pi / 3) +
              Real.sin (θ + 2 * Real.pi / 3)) := by ring
      _ = 0 := by rw [sin_threePhase_sum, mul_zero]
  have hrow12 :
      (parkMatrix θ * (parkMatrix θ).transpose) 1 2 = 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      parkMatrix_one_zero, parkMatrix_one_one, parkMatrix_one_two,
      parkMatrix_two_zero, parkMatrix_two_one, parkMatrix_two_two]
    calc Real.sqrt (2 / 3) * Real.cos θ * (Real.sqrt (2 / 3) * (1 / Real.sqrt 2)) +
          Real.sqrt (2 / 3) * Real.cos (θ - 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * (1 / Real.sqrt 2)) +
          Real.sqrt (2 / 3) * Real.cos (θ + 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * (1 / Real.sqrt 2))
        = Real.sqrt (2 / 3) ^ 2 * (1 / Real.sqrt 2) *
            (Real.cos θ + Real.cos (θ - 2 * Real.pi / 3) +
              Real.cos (θ + 2 * Real.pi / 3)) := by ring
      _ = 0 := by rw [cos_threePhase_sum, mul_zero]
  have hsymm : (parkMatrix θ * (parkMatrix θ).transpose).transpose =
      parkMatrix θ * (parkMatrix θ).transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← Matrix.ext_iff, forall_fin_three]
  refine ⟨forall_fin_three.mpr ⟨hrow00, hrow01, hrow02⟩,
    forall_fin_three.mpr ⟨(congr_arg (fun M ↦ M 0 1) hsymm).trans hrow01, hrow11, hrow12⟩,
    forall_fin_three.mpr ⟨(congr_arg (fun M ↦ M 0 2) hsymm).trans hrow02,
      (congr_arg (fun M ↦ M 1 2) hsymm).trans hrow12, hrow22⟩⟩

/-- Column-orthonormality of the Park matrix: $T^\top(\theta) T(\theta) = I_3$. -/
@[simp]
theorem parkMatrix_transpose_mul (θ : ℝ) : (parkMatrix θ).transpose * parkMatrix θ = 1 :=
  mul_eq_one_comm.mp (parkMatrix_mul_transpose θ)

private noncomputable def parkRot3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![Real.cos θ, Real.sin θ, 0],
      ![-Real.sin θ, Real.cos θ, 0],
      ![0, 0, 1]]

private lemma parkMatrix_eq_parkRot3_mul_zero (θ : ℝ) :
    parkMatrix θ = parkRot3 θ * parkMatrix 0 := by
  rw [← Matrix.ext_iff, forall_fin_three]
  refine ⟨forall_fin_three.mpr ⟨?_, ?_, ?_⟩,
    forall_fin_three.mpr ⟨?_, ?_, ?_⟩,
    forall_fin_three.mpr ⟨?_, ?_, ?_⟩⟩
  · simp only [parkMatrix_zero_zero, Matrix.mul_apply, Fin.sum_univ_three, parkRot3,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      parkMatrix_one_zero, parkMatrix_two_zero, Real.sin_zero, Real.cos_zero]
    ring
  · simp only [parkMatrix_zero_one, Matrix.mul_apply, Fin.sum_univ_three, parkRot3,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      parkMatrix_one_one, parkMatrix_two_one, zero_sub, Real.sin_neg, Real.cos_neg, Real.sin_sub]
    ring
  · simp only [parkMatrix_zero_two, Matrix.mul_apply, Fin.sum_univ_three, parkRot3,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      parkMatrix_one_two, parkMatrix_two_two, zero_add, Real.sin_add]
    ring
  · simp only [parkMatrix_one_zero, Matrix.mul_apply, Fin.sum_univ_three, parkRot3,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      parkMatrix_zero_zero, parkMatrix_two_zero, Real.sin_zero, Real.cos_zero]
    ring
  · simp only [parkMatrix_one_one, Matrix.mul_apply, Fin.sum_univ_three, parkRot3,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      parkMatrix_zero_one, parkMatrix_two_one, zero_sub, Real.sin_neg, Real.cos_neg, Real.cos_sub]
    ring
  · simp only [parkMatrix_one_two, Matrix.mul_apply, Fin.sum_univ_three, parkRot3,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      parkMatrix_zero_two, parkMatrix_two_two, zero_add, Real.cos_add]
    ring
  · simp [parkRot3, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [parkRot3, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [parkRot3, Matrix.mul_apply, Fin.sum_univ_three]

/-- The Park matrix is orientation-preserving: $\det T(\theta) = 1$ for every
$\theta \in \mathbb{R}$. -/
@[simp]
theorem det_parkMatrix (θ : ℝ) : (parkMatrix θ).det = 1 := by
  have hrot : (parkRot3 θ).det = 1 := by
    have halg : (parkRot3 θ).det = Real.sin θ ^ 2 + Real.cos θ ^ 2 := by
      rw [Matrix.det_fin_three]
      simp only [parkRot3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    rw [halg, Real.sin_sq_add_cos_sq]
  have hzero : (parkMatrix 0).det = 1 := by
    have hsqrt : Real.sqrt (2 / 3) * Real.sqrt 3 * (1 / Real.sqrt 2) = 1 := by
      have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [Real.sqrt_div (by positivity), div_mul_cancel₀ _ h3ne,
        mul_one_div_cancel sqrt_two_ne_zero]
    have halg : (parkMatrix 0).det =
        (3 / 2) * Real.sqrt (2 / 3) ^ 2 *
          (Real.sqrt (2 / 3) * Real.sqrt 3 * (1 / Real.sqrt 2)) := by
      rw [Matrix.det_fin_three]
      simp only [parkMatrix_zero_zero, parkMatrix_zero_one, parkMatrix_zero_two,
        parkMatrix_one_zero, parkMatrix_one_one, parkMatrix_one_two,
        parkMatrix_two_zero, parkMatrix_two_one, parkMatrix_two_two,
        Real.sin_zero, Real.cos_zero, zero_sub, zero_add, Real.sin_neg, Real.cos_neg,
        sin_two_pi_div_three, cos_two_pi_div_three]
      ring
    rw [halg, sq_sqrt_two_div_three, hsqrt]
    norm_num
  rw [parkMatrix_eq_parkRot3_mul_zero, Matrix.det_mul, hrot, hzero, mul_one]

/-- Every Park matrix $T(\theta)$ is an invertible unit in $M_3(\mathbb{R})$. -/
theorem isUnit_parkMatrix (θ : ℝ) : IsUnit (parkMatrix θ) :=
  (Matrix.isUnit_iff_isUnit_det (parkMatrix θ)).mpr (by simp)

/-- Orthogonality inversion law $T^{-1}(\theta) = T^\top(\theta)$ for the Park transformation. -/
theorem parkMatrix_inv_eq_transpose (θ : ℝ) : (parkMatrix θ)⁻¹ = (parkMatrix θ).transpose :=
  Matrix.inv_eq_right_inv (parkMatrix_mul_transpose θ)

/-- The Park matrix $T(\theta)$ belongs to the orthogonal group $\mathrm{O}(3, \mathbb{R})$. -/
theorem parkMatrix_mem_orthogonalGroup (θ : ℝ) :
    parkMatrix θ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  exact parkMatrix_mul_transpose θ

/-- The Park matrix $T(\theta)$ belongs to the special orthogonal group
$\mathrm{SO}(3, \mathbb{R})$. -/
theorem parkMatrix_mem_specialOrthogonalGroup (θ : ℝ) :
    parkMatrix θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨parkMatrix_mem_orthogonalGroup θ, det_parkMatrix θ⟩

/-! ### Park coordinate map, $dq$ projection, symmetric three-phase AC signals, and derivatives -/

/-- Forward Park coordinate map $x_{dq0} = T(\theta) x_{abc}$ from three-phase $(a, b, c)$
coordinates to synchronous $(d, q, 0)$ coordinates. -/
noncomputable def parkTransform (θ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (parkMatrix θ).mulVec x

/-- Definitional equation for `parkTransform`. -/
theorem parkTransform_def (θ : ℝ) (x : Fin 3 → ℝ) :
    parkTransform θ x = (parkMatrix θ).mulVec x := by
  rfl

/-- Inverse Park coordinate map $x_{abc} = T^\top(\theta) x_{dq0}$ from synchronous $(d, q, 0)$
coordinates back to three-phase $(a, b, c)$ coordinates. -/
noncomputable def parkInverseTransform (θ : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (parkMatrix θ).transpose.mulVec y

/-- Definitional equation for `parkInverseTransform`. -/
theorem parkInverseTransform_def (θ : ℝ) (y : Fin 3 → ℝ) :
    parkInverseTransform θ y = (parkMatrix θ).transpose.mulVec y := by
  rfl

@[simp, grind =]
theorem parkInverseTransform_parkTransform (θ : ℝ) (x : Fin 3 → ℝ) :
    parkInverseTransform θ (parkTransform θ x) = x := by
  simp [parkTransform, parkInverseTransform, Matrix.mulVec_mulVec]

@[simp, grind =]
theorem parkTransform_parkInverseTransform (θ : ℝ) (y : Fin 3 → ℝ) :
    parkTransform θ (parkInverseTransform θ y) = y := by
  simp [parkTransform, parkInverseTransform, Matrix.mulVec_mulVec]

/-- Bundled $\mathbb{R}$-linear equivalence $\mathbb{R}^3 \simeq_{\mathbb{R}} \mathbb{R}^3$ given
by the Park transformation $T(\theta)$ and its transpose inverse $T^\top(\theta)$. -/
noncomputable def parkLinearEquiv (θ : ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.ofLinearMap
    (Matrix.mulVecLin (parkMatrix θ))
    (Matrix.mulVecLin (parkMatrix θ).transpose)
    (LinearMap.ext (parkTransform_parkInverseTransform θ))
    (LinearMap.ext (parkInverseTransform_parkTransform θ))

@[simp, grind =]
theorem parkLinearEquiv_apply (θ : ℝ) (x : Fin 3 → ℝ) :
    parkLinearEquiv θ x = parkTransform θ x := by
  rfl

@[simp, grind =]
theorem parkLinearEquiv_symm_apply (θ : ℝ) (y : Fin 3 → ℝ) :
    (parkLinearEquiv θ).symm y = parkInverseTransform θ y := by
  rfl

/-- Instantaneous three-phase power invariance of the normalized Park transformation:
$(T(\theta) x)^\top (T(\theta) y) = x^\top y$. -/
theorem dotProduct_parkTransform (θ : ℝ) (x y : Fin 3 → ℝ) :
    dotProduct (parkTransform θ x) (parkTransform θ y) = dotProduct x y := by
  simp only [parkTransform]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, parkMatrix_transpose_mul, Matrix.vecMul_one]

/-- The zero-sequence ($0$-axis) coordinate of $T(\theta) x$ vanishes if and only if the
three-phase vector $x$ is balanced. -/
theorem parkTransform_two_eq_zero_iff (θ : ℝ) (x : Fin 3 → ℝ) :
    parkTransform θ x 2 = 0 ↔ IsBalancedThreePhase x := by
  have hc : Real.sqrt (2 / 3) * (1 / Real.sqrt 2) ≠ 0 :=
    mul_ne_zero sqrt_two_div_three_ne_zero (one_div_ne_zero sqrt_two_ne_zero)
  have hval : parkTransform θ x 2 =
      Real.sqrt (2 / 3) * (1 / Real.sqrt 2) * (x 0 + x 1 + x 2) := by
    simp only [parkTransform, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      parkMatrix_two_zero, parkMatrix_two_one, parkMatrix_two_two]
    ring
  rw [hval, mul_eq_zero, isBalancedThreePhase_iff]
  exact or_iff_right hc

/-- An inverse-Park image $T^\top(\theta) y$ is balanced if and only if its zero-sequence
coordinate $y_0 = y(2)$ vanishes. -/
theorem isBalancedThreePhase_parkInverseTransform_iff (θ : ℝ) (y : Fin 3 → ℝ) :
    IsBalancedThreePhase (parkInverseTransform θ y) ↔ y 2 = 0 := by
  rw [← parkTransform_two_eq_zero_iff θ, parkTransform_parkInverseTransform]

/-- Two-row direct-quadrature ($dq$) Park projection $P(\theta) \in \mathbb{R}^{2 \times 3}$
retaining rows $0$ ($d$-axis) and $1$ ($q$-axis) of `parkMatrix θ`. -/
noncomputable def parkDQProj (θ : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ parkMatrix θ (Fin.castSucc i) j

/-- Definitional equation for `parkDQProj`. -/
theorem parkDQProj_def (θ : ℝ) :
    parkDQProj θ = Matrix.of fun i j ↦ parkMatrix θ (Fin.castSucc i) j := by
  rfl

@[simp, grind =]
theorem parkDQProj_apply (θ : ℝ) (i : Fin 2) (j : Fin 3) :
    parkDQProj θ i j = parkMatrix θ (Fin.castSucc i) j := by
  rfl

/-- Coordinate compatibility between `parkDQProj` and the first two components of
`parkTransform`. -/
theorem parkDQProj_mulVec_apply (θ : ℝ) (x : Fin 3 → ℝ) (i : Fin 2) :
    (parkDQProj θ).mulVec x i = parkTransform θ x (Fin.castSucc i) := by
  simp [parkDQProj, parkTransform, Matrix.mulVec, dotProduct]

/-- Co-isometry of the $dq$ projection: $P(\theta) P^\top(\theta) = I_2$. -/
@[simp]
theorem parkDQProj_mul_transpose (θ : ℝ) : parkDQProj θ * (parkDQProj θ).transpose = 1 := by
  ext i k
  have h := congr_arg (fun M ↦ M (Fin.castSucc i) (Fin.castSucc k)) (parkMatrix_mul_transpose θ)
  simpa [Matrix.mul_apply, parkDQProj, Matrix.one_apply, Fin.castSucc_inj] using h

/-- Exact reconstruction of balanced three-phase signals from their two-axis $dq$ projection:
$P^\top(\theta) P(\theta) x = x$ whenever $x_a + x_b + x_c = 0$. -/
theorem parkDQProj_transpose_mulVec_of_balanced {θ : ℝ} {x : Fin 3 → ℝ}
    (hx : IsBalancedThreePhase x) :
    (parkDQProj θ).transpose.mulVec ((parkDQProj θ).mulVec x) = x := by
  have hx2 : parkTransform θ x 2 = 0 := (parkTransform_two_eq_zero_iff θ x).mpr hx
  ext j
  have hinv := congr_fun (parkInverseTransform_parkTransform θ x) j
  rw [parkInverseTransform, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hinv
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, parkDQProj_mulVec_apply, parkDQProj_mulVec_apply]
  simpa [parkDQProj, hx2] using hinv

/-- Instantaneous power invariance of the two-axis $dq$ projection on balanced three-phase signals:
$(P(\theta) x)^\top (P(\theta) y) = x^\top y$ whenever $x$ and $y$ are balanced. -/
theorem dotProduct_parkDQProj_mulVec_of_balanced {θ : ℝ} {x y : Fin 3 → ℝ}
    (hx : IsBalancedThreePhase x) (hy : IsBalancedThreePhase y) :
    dotProduct ((parkDQProj θ).mulVec x) ((parkDQProj θ).mulVec y) = dotProduct x y := by
  have hx2 : parkTransform θ x 2 = 0 := (parkTransform_two_eq_zero_iff θ x).mpr hx
  have hy2 : parkTransform θ y 2 = 0 := (parkTransform_two_eq_zero_iff θ y).mpr hy
  have hfull := dotProduct_parkTransform θ x y
  rw [dotProduct, Fin.sum_univ_three, hx2, hy2, mul_zero, add_zero] at hfull
  rw [dotProduct, Fin.sum_univ_two, parkDQProj_mulVec_apply, parkDQProj_mulVec_apply,
    parkDQProj_mulVec_apply, parkDQProj_mulVec_apply]
  exact hfull

/-- Symmetric three-phase AC waveform
$x_{abc}(t) = X_m(t) [\sin\theta(t), \sin(\theta(t) - 2\pi/3), \sin(\theta(t) + 2\pi/3)]^\top$
with time-varying amplitude $X_m(t)$ and phase angle $\theta(t)$. -/
noncomputable def symmetricThreePhase (Xm θ : ℝ → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i with
    | 0 => Xm t * Real.sin (θ t)
    | 1 => Xm t * Real.sin (θ t - 2 * Real.pi / 3)
    | 2 => Xm t * Real.sin (θ t + 2 * Real.pi / 3)

/-- Definitional equation for `symmetricThreePhase`. -/
theorem symmetricThreePhase_def (Xm θ : ℝ → ℝ) (t : ℝ) :
    symmetricThreePhase Xm θ t =
      fun i ↦ match i with
        | 0 => Xm t * Real.sin (θ t)
        | 1 => Xm t * Real.sin (θ t - 2 * Real.pi / 3)
        | 2 => Xm t * Real.sin (θ t + 2 * Real.pi / 3) := by
  rfl

@[simp, grind =]
theorem symmetricThreePhase_zero (Xm θ : ℝ → ℝ) (t : ℝ) :
    symmetricThreePhase Xm θ t 0 = Xm t * Real.sin (θ t) := by
  rfl

@[simp, grind =]
theorem symmetricThreePhase_one (Xm θ : ℝ → ℝ) (t : ℝ) :
    symmetricThreePhase Xm θ t 1 = Xm t * Real.sin (θ t - 2 * Real.pi / 3) := by
  rfl

@[simp, grind =]
theorem symmetricThreePhase_two (Xm θ : ℝ → ℝ) (t : ℝ) :
    symmetricThreePhase Xm θ t 2 = Xm t * Real.sin (θ t + 2 * Real.pi / 3) := by
  rfl

/-- Every symmetric three-phase AC signal is balanced at every instant $t \in \mathbb{R}$. -/
theorem isBalancedThreePhase_symmetricThreePhase (Xm θ : ℝ → ℝ) (t : ℝ) :
    IsBalancedThreePhase (symmetricThreePhase Xm θ t) := by
  rw [isBalancedThreePhase_iff]
  simp only [symmetricThreePhase_zero, symmetricThreePhase_one, symmetricThreePhase_two]
  calc Xm t * Real.sin (θ t) + Xm t * Real.sin (θ t - 2 * Real.pi / 3) +
        Xm t * Real.sin (θ t + 2 * Real.pi / 3)
      = Xm t * (Real.sin (θ t) + Real.sin (θ t - 2 * Real.pi / 3) +
          Real.sin (θ t + 2 * Real.pi / 3)) := by ring
    _ = 0 := by rw [sin_threePhase_sum, mul_zero]

private lemma sqrt_two_div_three_mul_three_div_two :
    Real.sqrt (2 / 3) * (3 / 2) = Real.sqrt (3 / 2) := by
  calc Real.sqrt (2 / 3) * (3 / 2)
      = Real.sqrt (2 / 3) * Real.sqrt ((3 / 2 : ℝ) ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]
    _ = Real.sqrt ((2 / 3) * (3 / 2 : ℝ) ^ 2) :=
          (Real.sqrt_mul (by positivity) _).symm
    _ = Real.sqrt (3 / 2) := by ring_nf

/-- Synchronous $dq0$ coordinates of a symmetric three-phase AC signal aligned with $\theta(t)$:
$T(\theta(t)) x_{abc}(t) = [\sqrt{3/2}\, X_m(t), 0, 0]^\top$. -/
@[simp]
theorem parkTransform_symmetricThreePhase (Xm θ : ℝ → ℝ) (t : ℝ) :
    parkTransform (θ t) (symmetricThreePhase Xm θ t) = ![Real.sqrt (3 / 2) * Xm t, 0, 0] := by
  rw [funext_iff, forall_fin_three]
  refine ⟨?_, ?_, ?_⟩
  · simp only [parkTransform, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      parkMatrix_zero_zero, parkMatrix_zero_one, parkMatrix_zero_two,
      symmetricThreePhase_zero, symmetricThreePhase_one, symmetricThreePhase_two,
      Matrix.cons_val_zero]
    calc Real.sqrt (2 / 3) * Real.sin (θ t) * (Xm t * Real.sin (θ t)) +
          Real.sqrt (2 / 3) * Real.sin (θ t - 2 * Real.pi / 3) *
            (Xm t * Real.sin (θ t - 2 * Real.pi / 3)) +
          Real.sqrt (2 / 3) * Real.sin (θ t + 2 * Real.pi / 3) *
            (Xm t * Real.sin (θ t + 2 * Real.pi / 3))
        = Real.sqrt (2 / 3) *
            (Real.sin (θ t) ^ 2 + Real.sin (θ t - 2 * Real.pi / 3) ^ 2 +
              Real.sin (θ t + 2 * Real.pi / 3) ^ 2) * Xm t := by ring
      _ = Real.sqrt (3 / 2) * Xm t := by
            rw [sin_sq_threePhase_sum, sqrt_two_div_three_mul_three_div_two]
  · simp only [parkTransform, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      parkMatrix_one_zero, parkMatrix_one_one, parkMatrix_one_two,
      symmetricThreePhase_zero, symmetricThreePhase_one, symmetricThreePhase_two,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    calc Real.sqrt (2 / 3) * Real.cos (θ t) * (Xm t * Real.sin (θ t)) +
          Real.sqrt (2 / 3) * Real.cos (θ t - 2 * Real.pi / 3) *
            (Xm t * Real.sin (θ t - 2 * Real.pi / 3)) +
          Real.sqrt (2 / 3) * Real.cos (θ t + 2 * Real.pi / 3) *
            (Xm t * Real.sin (θ t + 2 * Real.pi / 3))
        = Real.sqrt (2 / 3) * Xm t *
            (Real.sin (θ t) * Real.cos (θ t) +
              Real.sin (θ t - 2 * Real.pi / 3) * Real.cos (θ t - 2 * Real.pi / 3) +
              Real.sin (θ t + 2 * Real.pi / 3) * Real.cos (θ t + 2 * Real.pi / 3)) := by ring
      _ = 0 := by rw [sin_mul_cos_threePhase_sum, mul_zero]
  · have hbal := isBalancedThreePhase_symmetricThreePhase Xm θ t
    simpa using (parkTransform_two_eq_zero_iff (θ t) (symmetricThreePhase Xm θ t)).mpr hbal

/-- Two-axis $dq$ projection of a symmetric three-phase AC signal aligned with $\theta(t)$:
$P(\theta(t)) x_{abc}(t) = [\sqrt{3/2}\, X_m(t), 0]^\top$. -/
@[simp]
theorem parkDQProj_mulVec_symmetricThreePhase (Xm θ : ℝ → ℝ) (t : ℝ) :
    (parkDQProj (θ t)).mulVec (symmetricThreePhase Xm θ t) = ![Real.sqrt (3 / 2) * Xm t, 0] := by
  ext i
  rw [parkDQProj_mulVec_apply, parkTransform_symmetricThreePhase]
  rcases i with ⟨_ | _ | i, hi⟩
  · rfl
  · rfl
  · omega

/-- Grid-frequency phase differential relation $\dot{\theta}(t) = \omega(t)$ stating that the
electrical phase angle $\theta$ has instantaneous time derivative $\omega(t)$ at $t$. -/
def HasGridFrequency (θ ω : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt θ (ω t) t

/-- Definitional characterization of `HasGridFrequency`. -/
theorem hasGridFrequency_def (θ ω : ℝ → ℝ) (t : ℝ) :
    HasGridFrequency θ ω t ↔ HasDerivAt θ (ω t) t := by
  rfl

@[simp, grind =]
theorem hasGridFrequency_iff (θ ω : ℝ → ℝ) (t : ℝ) :
    HasGridFrequency θ ω t ↔ HasDerivAt θ (ω t) t := by
  rfl

private lemma skewJ_mul_parkDQProj_zero (θ : ℝ) (j : Fin 3) :
    (skewJ * parkDQProj θ) 0 j = parkMatrix θ 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma skewJ_mul_parkDQProj_one (θ : ℝ) (j : Fin 3) :
    (skewJ * parkDQProj θ) 1 j = -parkMatrix θ 0 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma hasDerivAt_parkDQProj_entry {θ ω : ℝ → ℝ} {t : ℝ} (hθ : HasDerivAt θ (ω t) t)
    (i : Fin 2) (j : Fin 3) :
    HasDerivAt (fun s ↦ parkDQProj (θ s) i j)
      (ω t * (skewJ * parkDQProj (θ t)) i j) t := by
  revert i j
  rw [Fin.forall_fin_two]
  simp only [forall_fin_three]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · refine (((Real.hasDerivAt_sin (θ t)).comp t hθ).const_mul
        (Real.sqrt (2 / 3))).congr_deriv ?_
    rw [skewJ_mul_parkDQProj_zero, parkMatrix_one_zero]
    ring
  · refine (((Real.hasDerivAt_sin (θ t - 2 * Real.pi / 3)).comp t
        (hθ.sub_const (2 * Real.pi / 3))).const_mul (Real.sqrt (2 / 3))).congr_deriv ?_
    rw [skewJ_mul_parkDQProj_zero, parkMatrix_one_one]
    ring
  · refine (((Real.hasDerivAt_sin (θ t + 2 * Real.pi / 3)).comp t
        (hθ.add_const (2 * Real.pi / 3))).const_mul (Real.sqrt (2 / 3))).congr_deriv ?_
    rw [skewJ_mul_parkDQProj_zero, parkMatrix_one_two]
    ring
  · refine (((Real.hasDerivAt_cos (θ t)).comp t hθ).const_mul
        (Real.sqrt (2 / 3))).congr_deriv ?_
    rw [skewJ_mul_parkDQProj_one, parkMatrix_zero_zero]
    ring
  · refine (((Real.hasDerivAt_cos (θ t - 2 * Real.pi / 3)).comp t
        (hθ.sub_const (2 * Real.pi / 3))).const_mul (Real.sqrt (2 / 3))).congr_deriv ?_
    rw [skewJ_mul_parkDQProj_one, parkMatrix_zero_one]
    ring
  · refine (((Real.hasDerivAt_cos (θ t + 2 * Real.pi / 3)).comp t
        (hθ.add_const (2 * Real.pi / 3))).const_mul (Real.sqrt (2 / 3))).congr_deriv ?_
    rw [skewJ_mul_parkDQProj_one, parkMatrix_zero_two]
    ring

/-- Rotating-frame time-differentiation rule for two-axis $dq$ Park coordinates: if
$\dot{\theta}(t) = \omega(t)$ and $\dot{x}_{abc}(t) = x'$, then
$\frac{d}{dt}(P(\theta(t)) x_{abc}(t)) = \omega(t) J (P(\theta(t)) x_{abc}(t))
+ P(\theta(t)) x'$. -/
theorem hasDerivAt_parkDQProj_mulVec {θ ω : ℝ → ℝ} {x : ℝ → Fin 3 → ℝ} {x' : Fin 3 → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (ω t) t) (hx : ∀ j : Fin 3, HasDerivAt (fun s ↦ x s j) (x' j) t)
    (i : Fin 2) :
    HasDerivAt (fun s ↦ ((parkDQProj (θ s)).mulVec (x s)) i)
      ((ω t • skewJ.mulVec ((parkDQProj (θ t)).mulVec (x t)) +
        (parkDQProj (θ t)).mulVec x') i) t := by
  have hterm : ∀ j : Fin 3,
      HasDerivAt (fun s ↦ parkDQProj (θ s) i j * x s j)
        (ω t * (skewJ * parkDQProj (θ t)) i j * x t j + parkDQProj (θ t) i j * x' j) t :=
    fun j ↦ (hasDerivAt_parkDQProj_entry hθ i j).mul (hx j)
  have hsum : HasDerivAt
      (fun s ↦ (parkDQProj (θ s) i 0 * x s 0 + parkDQProj (θ s) i 1 * x s 1) +
        parkDQProj (θ s) i 2 * x s 2)
      ((ω t * (skewJ * parkDQProj (θ t)) i 0 * x t 0 + parkDQProj (θ t) i 0 * x' 0) +
        (ω t * (skewJ * parkDQProj (θ t)) i 1 * x t 1 + parkDQProj (θ t) i 1 * x' 1) +
        (ω t * (skewJ * parkDQProj (θ t)) i 2 * x t 2 + parkDQProj (θ t) i 2 * x' 2)) t :=
    ((hterm 0).add (hterm 1)).add (hterm 2)
  have hfun : (fun s ↦ ((parkDQProj (θ s)).mulVec (x s)) i) =
      fun s ↦ (parkDQProj (θ s) i 0 * x s 0 + parkDQProj (θ s) i 1 * x s 1) +
        parkDQProj (θ s) i 2 * x s 2 := by
    ext s
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hfun]
  refine hsum.congr_deriv ?_
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Convenience wrapper applying `hasDerivAt_parkDQProj_mulVec` directly to a
`HasGridFrequency` hypothesis $\dot{\theta}(t) = \omega(t)$. -/
theorem HasGridFrequency.hasDerivAt_parkDQProj_mulVec {θ ω : ℝ → ℝ} {x : ℝ → Fin 3 → ℝ}
    {x' : Fin 3 → ℝ} {t : ℝ} (hθ : HasGridFrequency θ ω t)
    (hx : ∀ j : Fin 3, HasDerivAt (fun s ↦ x s j) (x' j) t) (i : Fin 2) :
    HasDerivAt (fun s ↦ ((parkDQProj (θ s)).mulVec (x s)) i)
      ((ω t • skewJ.mulVec ((parkDQProj (θ t)).mulVec (x t)) +
        (parkDQProj (θ t)).mulVec x') i) t :=
  Papers.arxiv_2407_03429.hasDerivAt_parkDQProj_mulVec hθ hx i

end Papers.arxiv_2407_03429
