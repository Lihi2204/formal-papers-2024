module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Selime Beyza Özçevik and Abdullah Dertli, "Hyperbolic Jacobsthal Spinor Sequences and Their
Mathematical Properties", arXiv:2403.14632v1, https://arxiv.org/abs/2403.14632v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import PaperLib.Algebra.Quaternion.SplitQuaternion

/-!
# Preliminaries on Hyperbolic Spinors, Split Quaternions, and Jacobsthal Sequences

This module sets up the algebraic foundations for *Hyperbolic Jacobsthal Spinor Sequences and
Their Mathematical Properties* (`arXiv:2403.14632`, Section 2 and the opening of Section 3) over
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Hyperbolic (split-complex) numbers `SplitComplex R = QuadraticAlgebra R 1 0` with hyperbolic
  unit `j = QuadraticAlgebra.omega` satisfying `j ^ 2 = 1`.
- Hyperbolic spinors `HyperbolicSpinor R = Fin 2 → SplitComplex R`, the isotropic null-vector map
  `spinorToNull`, the symplectic matrix `spinorMatrixC`, and the Cartan / Castillo--Barrales
  involutions `spinorConjBar`, `spinorConj`, and `spinorMate`.
- Split quaternions `SplitQuaternion R = QuaternionAlgebra R (-1) 0 1` and the `R`-linear
  quaternion-to-spinor isomorphism `quatToSpinor R : SplitQuaternion R ≃ₗ[R] HyperbolicSpinor R`.
- Jacobsthal numbers `jacobsthal R = LinearRecurrence.lucasU 1 (-2)`, Jacobsthal--Lucas numbers
  `jacobsthalLucas R = LinearRecurrence.lucasV 1 (-2)`, and their split quaternion lifts
  `splitJacobsthalQuat` and `splitJacobsthalLucasQuat`.

## Main declarations

- `HyperbolicSpinor`: space `Fin 2 → SplitComplex R` of hyperbolic spinors.
- `HyperbolicSpinor.spinorToNull`, `HyperbolicSpinor.spinorToNull_isotropic`: isotropic
  parametrization in Minkowski 3-space over `SplitComplex R`.
- `HyperbolicSpinor.spinorMatrixC`, `HyperbolicSpinor.spinorConjBar`,
  `HyperbolicSpinor.spinorConj`, `HyperbolicSpinor.spinorMate`: spinor conjugation and mate.
- `HyperbolicSpinor.splitQuaternion_mul_star_eq`: norm identity for `SplitQuaternion R`.
- `HyperbolicSpinor.jacobsthal`, `HyperbolicSpinor.jacobsthalLucas`,
  `HyperbolicSpinor.three_mul_jacobsthal_eq`, `HyperbolicSpinor.jacobsthalLucas_eq`: Jacobsthal
  and Jacobsthal--Lucas sequences and their Binet formulas.
- `HyperbolicSpinor.splitJacobsthalQuat`, `HyperbolicSpinor.splitJacobsthalLucasQuat`,
  `HyperbolicSpinor.splitJacobsthalQuat_add_two`,
  `HyperbolicSpinor.splitJacobsthalLucasQuat_add_two`: split Jacobsthal and Jacobsthal--Lucas
  quaternions and their recurrences.
- `HyperbolicSpinor.quatToSpinor`: `R`-linear isomorphism
  `SplitQuaternion R ≃ₗ[R] HyperbolicSpinor R`.
- `HyperbolicSpinor.not_mem_span_quatToSpinor_orderTwo`: non-surjectivity of the quaternion-to-
  spinor correspondence restricted to the `R`-span of any `orderTwo 1 (-2)` quaternion sequence.

## Source correspondence

- `main.tex`, Section 2 (lines 82--120) and Section 3 (lines
  122--138).
-/

@[expose] public section

namespace Papers.arxiv_2403_14632

/-- The space $\mathbb{S}$ of two-component hyperbolic spinors over `SplitComplex R`. -/
abbrev HyperbolicSpinor (R : Type*) [Zero R] [One R] : Type _ :=
  Fin 2 → SplitComplex R

namespace HyperbolicSpinor

/-! ### 1. Hyperbolic spinors, Minkowski null parametrization, and spinor involutions -/

section SpinorOps

variable {R : Type*} [CommRing R]

private lemma star_splitComplex_omega :
    star (QuadraticAlgebra.omega : SplitComplex R) = -QuadraticAlgebra.omega :=
  QuadraticAlgebra.ext (by simp) (by simp)

private lemma star_smul_splitComplex (r : R) (z : SplitComplex R) :
    star (r • z) = r • star z :=
  QuadraticAlgebra.ext (by simp) (by simp)

/-- Isotropic null vector $(\alpha_1, \alpha_2, \alpha_3)$ over `SplitComplex R` associated with a
hyperbolic spinor $\varphi = [\varphi_1, \varphi_2]^T$:
$\alpha_1 = \varphi_1^2 - \varphi_2^2$, $\alpha_2 = j(\varphi_1^2 + \varphi_2^2)$,
$\alpha_3 = -2 \varphi_1 \varphi_2$. -/
def spinorToNull (φ : HyperbolicSpinor R) : Fin 3 → SplitComplex R :=
  ![φ 0 ^ 2 - φ 1 ^ 2,
    (QuadraticAlgebra.omega : SplitComplex R) * (φ 0 ^ 2 + φ 1 ^ 2),
    -(2 * φ 0 * φ 1)]

/-- Definitional unfolding of `HyperbolicSpinor.spinorToNull`. -/
theorem spinorToNull_def (φ : HyperbolicSpinor R) :
    spinorToNull φ =
      ![φ 0 ^ 2 - φ 1 ^ 2,
        (QuadraticAlgebra.omega : SplitComplex R) * (φ 0 ^ 2 + φ 1 ^ 2),
        -(2 * φ 0 * φ 1)] := rfl

@[simp, grind =]
theorem spinorToNull_zero (φ : HyperbolicSpinor R) :
    spinorToNull φ 0 = φ 0 ^ 2 - φ 1 ^ 2 := rfl

@[simp, grind =]
theorem spinorToNull_one (φ : HyperbolicSpinor R) :
    spinorToNull φ 1 = (QuadraticAlgebra.omega : SplitComplex R) * (φ 0 ^ 2 + φ 1 ^ 2) := rfl

@[simp, grind =]
theorem spinorToNull_two (φ : HyperbolicSpinor R) :
    spinorToNull φ 2 = -(2 * φ 0 * φ 1) := rfl

/-- The vector `spinorToNull φ` is isotropic for the quadratic form
$\alpha_1^2 - \alpha_2^2 + \alpha_3^2 = 0$ over any commutative ring `R`. -/
theorem spinorToNull_isotropic (φ : HyperbolicSpinor R) :
    spinorToNull φ 0 ^ 2 - spinorToNull φ 1 ^ 2 + spinorToNull φ 2 ^ 2 = 0 := by
  simp only [spinorToNull_zero, spinorToNull_one, spinorToNull_two, mul_pow,
    SplitComplex.omega_sq, one_mul]
  ring

/-- Counterexample to the sign convention $x_1^2 + x_2^2 - x_3^2 = 0$ for the Minkowski isotropic
vector parametrized by `spinorToNull`: at $\varphi = [1, 0]^T$ over `ℝ`, the expression evaluates to
`2 ≠ 0`. -/
theorem spinorToNull_paper_sign_counterexample :
    let φ : HyperbolicSpinor ℝ := ![1, 0]
    spinorToNull φ 0 ^ 2 + spinorToNull φ 1 ^ 2 - spinorToNull φ 2 ^ 2 = 2 ∧
      spinorToNull φ 0 ^ 2 + spinorToNull φ 1 ^ 2 - spinorToNull φ 2 ^ 2 ≠ 0 := by
  dsimp only
  have heq :
      spinorToNull (![1, 0] : HyperbolicSpinor ℝ) 0 ^ 2 +
          spinorToNull (![1, 0] : HyperbolicSpinor ℝ) 1 ^ 2 -
          spinorToNull (![1, 0] : HyperbolicSpinor ℝ) 2 ^ 2 = 2 := by
    simp only [spinorToNull_zero, spinorToNull_one, spinorToNull_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, add_zero, mul_one, mul_zero, neg_zero, SplitComplex.omega_sq]
    norm_num
  refine ⟨heq, fun h ↦ ?_⟩
  rw [heq] at h
  have hre := congrArg QuadraticAlgebra.re h
  simp only [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.re_zero] at hre
  norm_num at hre

end SpinorOps

/-- The $2 \times 2$ antisymmetric spinor matrix $C = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$
over `SplitComplex R`. -/
def spinorMatrixC (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) (SplitComplex R) :=
  Matrix.of ![![0, 1], ![-1, 0]]

section SpinorOps

variable {R : Type*} [CommRing R]

/-- Definitional unfolding of `HyperbolicSpinor.spinorMatrixC`. -/
theorem spinorMatrixC_def :
    spinorMatrixC R = Matrix.of ![![0, 1], ![-1, 0]] := rfl

@[simp, grind =]
theorem spinorMatrixC_zero_zero : spinorMatrixC R 0 0 = 0 := rfl

@[simp, grind =]
theorem spinorMatrixC_zero_one : spinorMatrixC R 0 1 = 1 := rfl

@[simp, grind =]
theorem spinorMatrixC_one_zero : spinorMatrixC R 1 0 = -1 := rfl

@[simp, grind =]
theorem spinorMatrixC_one_one : spinorMatrixC R 1 1 = 0 := rfl

/-- The spinor matrix satisfies $C^2 = -I$. -/
theorem spinorMatrixC_sq : spinorMatrixC R * spinorMatrixC R = -1 := by
  refine Matrix.ext fun a b ↦ ?_
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Componentwise hyperbolic conjugate $\overline{\varphi}$ of a hyperbolic spinor $\varphi$. -/
def spinorConjBar (φ : HyperbolicSpinor R) : HyperbolicSpinor R :=
  fun i ↦ star (φ i)

/-- Definitional unfolding of `HyperbolicSpinor.spinorConjBar`. -/
theorem spinorConjBar_def (φ : HyperbolicSpinor R) :
    spinorConjBar φ = fun i ↦ star (φ i) := rfl

@[simp, grind =]
theorem spinorConjBar_apply (φ : HyperbolicSpinor R) (i : Fin 2) :
    spinorConjBar φ i = star (φ i) := rfl

/-- Double hyperbolic conjugation returns the original spinor. -/
@[simp, grind =]
theorem spinorConjBar_spinorConjBar (φ : HyperbolicSpinor R) :
    spinorConjBar (spinorConjBar φ) = φ := by
  refine funext fun i ↦ ?_
  simp

@[simp]
theorem spinorConjBar_add (φ ψ : HyperbolicSpinor R) :
    spinorConjBar (φ + ψ) = spinorConjBar φ + spinorConjBar ψ := by
  refine funext fun i ↦ ?_
  simp

@[simp]
theorem spinorConjBar_neg (φ : HyperbolicSpinor R) :
    spinorConjBar (-φ) = -spinorConjBar φ := by
  refine funext fun i ↦ ?_
  simp

@[simp]
theorem spinorConjBar_sub (φ ψ : HyperbolicSpinor R) :
    spinorConjBar (φ - ψ) = spinorConjBar φ - spinorConjBar ψ := by
  refine funext fun i ↦ ?_
  simp

@[simp]
theorem spinorConjBar_smul_ring (r : R) (φ : HyperbolicSpinor R) :
    spinorConjBar (r • φ) = r • spinorConjBar φ := by
  refine funext fun i ↦ ?_
  exact star_smul_splitComplex r (φ i)

/-- Hyperbolic spinor conjugate $\tilde{\varphi} = j C \overline{\varphi}$. -/
def spinorConj (φ : HyperbolicSpinor R) : HyperbolicSpinor R :=
  (QuadraticAlgebra.omega : SplitComplex R) • (spinorMatrixC R).mulVec (spinorConjBar φ)

/-- Definitional unfolding of `HyperbolicSpinor.spinorConj`. -/
theorem spinorConj_def (φ : HyperbolicSpinor R) :
    spinorConj φ =
      (QuadraticAlgebra.omega : SplitComplex R) • (spinorMatrixC R).mulVec (spinorConjBar φ) :=
  rfl

@[simp, grind =]
theorem spinorConj_zero (φ : HyperbolicSpinor R) :
    spinorConj φ 0 = (QuadraticAlgebra.omega : SplitComplex R) * star (φ 1) := by
  simp [spinorConj_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
theorem spinorConj_one (φ : HyperbolicSpinor R) :
    spinorConj φ 1 = -((QuadraticAlgebra.omega : SplitComplex R) * star (φ 0)) := by
  simp [spinorConj_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The hyperbolic spinor conjugate $\varphi \mapsto \tilde{\varphi}$ is an involution. -/
@[simp, grind =]
theorem spinorConj_spinorConj (φ : HyperbolicSpinor R) :
    spinorConj (spinorConj φ) = φ := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change spinorConj (spinorConj φ) 0 = φ 0
    simp only [spinorConj_zero, spinorConj_one, star_neg, star_mul, star_splitComplex_omega,
      star_star, mul_neg, neg_neg]
    rw [mul_left_comm, SplitComplex.omega_mul_omega, mul_one]
  · change spinorConj (spinorConj φ) 1 = φ 1
    simp only [spinorConj_one, spinorConj_zero, star_mul, star_splitComplex_omega, star_star,
      mul_neg, neg_neg]
    rw [mul_left_comm, SplitComplex.omega_mul_omega, mul_one]

@[simp]
theorem spinorConj_add (φ ψ : HyperbolicSpinor R) :
    spinorConj (φ + ψ) = spinorConj φ + spinorConj ψ := by
  simp [spinorConj_def, Matrix.mulVec_add, smul_add]

@[simp]
theorem spinorConj_neg (φ : HyperbolicSpinor R) :
    spinorConj (-φ) = -spinorConj φ := by
  simp [spinorConj_def, Matrix.mulVec_neg, smul_neg]

@[simp]
theorem spinorConj_sub (φ ψ : HyperbolicSpinor R) :
    spinorConj (φ - ψ) = spinorConj φ - spinorConj ψ := by
  simp [spinorConj_def, Matrix.mulVec_sub, smul_sub]

@[simp]
theorem spinorConj_smul_ring (r : R) (φ : HyperbolicSpinor R) :
    spinorConj (r • φ) = r • spinorConj φ := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change spinorConj (r • φ) 0 = (r • spinorConj φ) 0
    simp [spinorConj_zero, star_smul_splitComplex]
  · change spinorConj (r • φ) 1 = (r • spinorConj φ) 1
    simp [spinorConj_one, star_smul_splitComplex]

/-- Hyperbolic spinor mate $\check{\varphi} = -C \overline{\varphi}$. -/
def spinorMate (φ : HyperbolicSpinor R) : HyperbolicSpinor R :=
  -((spinorMatrixC R).mulVec (spinorConjBar φ))

/-- Definitional unfolding of `HyperbolicSpinor.spinorMate`. -/
theorem spinorMate_def (φ : HyperbolicSpinor R) :
    spinorMate φ = -((spinorMatrixC R).mulVec (spinorConjBar φ)) := rfl

@[simp, grind =]
theorem spinorMate_zero (φ : HyperbolicSpinor R) :
    spinorMate φ 0 = -star (φ 1) := by
  simp [spinorMate_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
theorem spinorMate_one (φ : HyperbolicSpinor R) :
    spinorMate φ 1 = star (φ 0) := by
  simp [spinorMate_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Applying the spinor mate twice negates the spinor: $\check{\check{\varphi}} = -\varphi$. -/
@[simp, grind =]
theorem spinorMate_spinorMate (φ : HyperbolicSpinor R) :
    spinorMate (spinorMate φ) = -φ := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change spinorMate (spinorMate φ) 0 = -φ 0
    simp
  · change spinorMate (spinorMate φ) 1 = -φ 1
    simp

@[simp]
theorem spinorMate_add (φ ψ : HyperbolicSpinor R) :
    spinorMate (φ + ψ) = spinorMate φ + spinorMate ψ := by
  simp [spinorMate_def, Matrix.mulVec_add, add_comm]

@[simp]
theorem spinorMate_neg (φ : HyperbolicSpinor R) :
    spinorMate (-φ) = -spinorMate φ := by
  simp [spinorMate_def, Matrix.mulVec_neg]

@[simp]
theorem spinorMate_sub (φ ψ : HyperbolicSpinor R) :
    spinorMate (φ - ψ) = spinorMate φ - spinorMate ψ := by
  rw [spinorMate_def, spinorMate_def, spinorMate_def, spinorConjBar_sub, Matrix.mulVec_sub]
  abel

@[simp]
theorem spinorMate_smul_ring (r : R) (φ : HyperbolicSpinor R) :
    spinorMate (r • φ) = r • spinorMate φ := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change spinorMate (r • φ) 0 = (r • spinorMate φ) 0
    simp [star_smul_splitComplex]
  · change spinorMate (r • φ) 1 = (r • spinorMate φ) 1
    simp [star_smul_splitComplex]

end SpinorOps

/-! ### 2. Split quaternions, conjugation, and norm -/

section SplitQuat

variable {R : Type*} [CommRing R]

/-- The split-quaternion norm $\alpha \bar{\alpha} = a^2 + b^2 - c^2 - d^2$ using standard
quaternion conjugation `star α = ⟨α.re, -α.imI, -α.imJ, -α.imK⟩`. -/
theorem splitQuaternion_mul_star_eq (q : SplitQuaternion R) :
    q * star q = ((q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 : R) : SplitQuaternion R) := by
  rw [QuaternionAlgebra.self_mul_star, SplitQuaternion.normForm_apply_eq]

/-- Counterexample to the split-quaternion conjugation formula $\bar{\alpha} = a + bi - cj - dk$
with positive $i$-sign: for $\alpha = 1 + i$ over `ℝ`, $\alpha \cdot (a + bi - cj - dk) =
(1 + i)^2 = 2i \neq 2 = a^2 + b^2 - c^2 - d^2$. -/
theorem splitQuaternion_paper_conj_counterexample :
    let q : SplitQuaternion ℝ := 1 + SplitQuaternion.i
    let qBarPaper : SplitQuaternion ℝ := ⟨q.re, q.imI, -q.imJ, -q.imK⟩
    q * qBarPaper ≠ ((q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 : ℝ) : SplitQuaternion ℝ) := by
  dsimp only
  intro h
  have himI := congrArg QuaternionAlgebra.imI h
  simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.re_add, QuaternionAlgebra.re_one,
    SplitQuaternion.re_i, add_zero, QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_one,
    SplitQuaternion.imI_i, zero_add, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_one,
    SplitQuaternion.imJ_i, QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_one,
    SplitQuaternion.imK_i, neg_zero, sub_zero, mul_zero, mul_one, QuaternionAlgebra.imI_coe] at himI
  norm_num at himI

end SplitQuat

/-! ### 3. Jacobsthal and Jacobsthal--Lucas sequences -/

section JacobsthalSeq

/-- The Jacobsthal sequence $J_n$ over a commutative ring `R`:
$J_0 = 0$, $J_1 = 1$, $J_{n+2} = J_{n+1} + 2 J_n$, realized as `LinearRecurrence.lucasU 1 (-2)`. -/
def jacobsthal (R : Type*) [CommRing R] (n : ℕ) : R :=
  LinearRecurrence.lucasU 1 (-2) n

/-- The Jacobsthal--Lucas sequence $JL_n$ over a commutative ring `R`:
$JL_0 = 2$, $JL_1 = 1$, $JL_{n+2} = JL_{n+1} + 2 JL_n$, realized as
`LinearRecurrence.lucasV 1 (-2)`. -/
def jacobsthalLucas (R : Type*) [CommRing R] (n : ℕ) : R :=
  LinearRecurrence.lucasV 1 (-2) n

section JacobsthalLemmas

variable {R : Type*} [CommRing R]

/-- Definitional relation linking `HyperbolicSpinor.jacobsthal` to `LinearRecurrence.lucasU`. -/
theorem jacobsthal_def (n : ℕ) :
    jacobsthal R n = LinearRecurrence.lucasU 1 (-2) n := rfl

/-- Definitional relation linking `HyperbolicSpinor.jacobsthalLucas` to
`LinearRecurrence.lucasV`. -/
theorem jacobsthalLucas_def (n : ℕ) :
    jacobsthalLucas R n = LinearRecurrence.lucasV 1 (-2) n := rfl

@[simp, grind =]
theorem jacobsthal_zero : jacobsthal R 0 = 0 :=
  LinearRecurrence.lucasU_zero 1 (-2)

@[simp, grind =]
theorem jacobsthal_one : jacobsthal R 1 = 1 :=
  LinearRecurrence.lucasU_one 1 (-2)

/-- Second-order linear recurrence for Jacobsthal numbers: $J_{n+2} = J_{n+1} + 2 J_n$. -/
theorem jacobsthal_add_two (n : ℕ) :
    jacobsthal R (n + 2) = jacobsthal R (n + 1) + 2 * jacobsthal R n := by
  rw [jacobsthal_def, jacobsthal_def, jacobsthal_def, LinearRecurrence.lucasU_add_two]
  ring

@[simp, grind =]
theorem jacobsthal_two : jacobsthal R 2 = 1 := by
  rw [jacobsthal_add_two 0, jacobsthal_one, jacobsthal_zero]
  ring

@[simp, grind =]
theorem jacobsthalLucas_zero : jacobsthalLucas R 0 = 2 :=
  LinearRecurrence.lucasV_zero 1 (-2)

@[simp, grind =]
theorem jacobsthalLucas_one : jacobsthalLucas R 1 = 1 :=
  LinearRecurrence.lucasV_one 1 (-2)

/-- Second-order linear recurrence for Jacobsthal--Lucas numbers:
$JL_{n+2} = JL_{n+1} + 2 JL_n$. -/
theorem jacobsthalLucas_add_two (n : ℕ) :
    jacobsthalLucas R (n + 2) = jacobsthalLucas R (n + 1) + 2 * jacobsthalLucas R n := by
  rw [jacobsthalLucas_def, jacobsthalLucas_def, jacobsthalLucas_def,
    LinearRecurrence.lucasV_add_two]
  ring

/-- `jacobsthal R` solves the linear recurrence `LinearRecurrence.orderTwo 1 (-2)`. -/
theorem isSolution_orderTwo_jacobsthal :
    (LinearRecurrence.orderTwo (1 : R) (-2)).IsSolution (jacobsthal R) :=
  LinearRecurrence.isSolution_orderTwo_lucasU 1 (-2)

/-- `jacobsthalLucas R` solves the linear recurrence `LinearRecurrence.orderTwo 1 (-2)`. -/
theorem isSolution_orderTwo_jacobsthalLucas :
    (LinearRecurrence.orderTwo (1 : R) (-2)).IsSolution (jacobsthalLucas R) :=
  LinearRecurrence.isSolution_orderTwo_lucasV 1 (-2)

/-- Division-free Binet formula for Jacobsthal numbers: $3 J_n = 2^n - (-1)^n$. -/
theorem three_mul_jacobsthal_eq (n : ℕ) :
    (3 : R) * jacobsthal R n = (2 : R) ^ n - (-1 : R) ^ n := by
  have h := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (2 : R) (-1) n
  have h1 : (2 : R) + -1 = 1 := by ring
  have h2 : (2 : R) * -1 = -2 := by ring
  have h3 : (2 : R) - -1 = 3 := by ring
  rwa [h1, h2, h3, ← jacobsthal_def] at h

/-- Binet formula for Jacobsthal--Lucas numbers: $JL_n = 2^n + (-1)^n$. -/
theorem jacobsthalLucas_eq (n : ℕ) :
    jacobsthalLucas R n = (2 : R) ^ n + (-1 : R) ^ n := by
  have h := LinearRecurrence.lucasV_eq_add_pow (2 : R) (-1) n
  have h1 : (2 : R) + -1 = 1 := by ring
  have h2 : (2 : R) * -1 = -2 := by ring
  rwa [h1, h2, ← jacobsthalLucas_def] at h

/-- Functoriality of `jacobsthal` under ring homomorphisms. -/
theorem jacobsthal_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    f (jacobsthal R n) = jacobsthal S n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [jacobsthal_add_two, jacobsthal_add_two, map_add, map_mul, ih0, ih1, map_ofNat]

/-- Functoriality of `jacobsthalLucas` under ring homomorphisms. -/
theorem jacobsthalLucas_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    f (jacobsthalLucas R n) = jacobsthalLucas S n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [jacobsthalLucas_zero, jacobsthalLucas_zero, map_ofNat]
  | one => simp
  | more n ih0 ih1 =>
    rw [jacobsthalLucas_add_two, jacobsthalLucas_add_two, map_add, map_mul, ih0, ih1, map_ofNat]

/-- `jacobsthal R n` is the integer cast of `jacobsthal ℤ n`. -/
theorem jacobsthal_eq_intCast (n : ℕ) :
    jacobsthal R n = ((jacobsthal ℤ n : ℤ) : R) :=
  (jacobsthal_map (Int.castRingHom R) n).symm

/-- `jacobsthalLucas R n` is the integer cast of `jacobsthalLucas ℤ n`. -/
theorem jacobsthalLucas_eq_intCast (n : ℕ) :
    jacobsthalLucas R n = ((jacobsthalLucas ℤ n : ℤ) : R) :=
  (jacobsthalLucas_map (Int.castRingHom R) n).symm

/-- Adjacent sum identity $J_{n+1} + J_n = 2^n$ over any commutative ring `R`. -/
theorem jacobsthal_succ_add_jacobsthal (n : ℕ) :
    jacobsthal R (n + 1) + jacobsthal R n = (2 : R) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [jacobsthal_add_two]
    calc
      jacobsthal R (n + 1) + 2 * jacobsthal R n + jacobsthal R (n + 1)
        = 2 * (jacobsthal R (n + 1) + jacobsthal R n) := by ring
      _ = 2 * (2 : R) ^ n := by rw [ih]
      _ = (2 : R) ^ (n + 1) := by ring

/-- Adjacent sum identity $JL_{n+1} + JL_n = 3 \cdot 2^n$ over any commutative ring `R`. -/
theorem jacobsthalLucas_succ_add_jacobsthalLucas (n : ℕ) :
    jacobsthalLucas R (n + 1) + jacobsthalLucas R n = 3 * (2 : R) ^ n := by
  rw [jacobsthalLucas_eq, jacobsthalLucas_eq]
  ring

/-- Linear relation $JL_n + J_n = 2 J_{n+1}$ over any commutative ring `R`. -/
theorem jacobsthalLucas_add_jacobsthal (n : ℕ) :
    jacobsthalLucas R n + jacobsthal R n = 2 * jacobsthal R (n + 1) := by
  have h := LinearRecurrence.two_mul_lucasU_succ (1 : R) (-2) n
  rw [← jacobsthal_def, ← jacobsthal_def, ← jacobsthalLucas_def, one_mul] at h
  rw [h, add_comm]

/-- Linear relation $JL_n + 3 J_n = 2^{n+1}$ over any commutative ring `R`. -/
theorem jacobsthalLucas_add_three_mul_jacobsthal (n : ℕ) :
    jacobsthalLucas R n + 3 * jacobsthal R n = (2 : R) ^ (n + 1) := by
  rw [jacobsthalLucas_eq, three_mul_jacobsthal_eq]
  ring

/-- Telescoping identity $2 \sum_{s=0}^t J_{n+s} = J_{n+t+2} - J_{n+1}$. -/
theorem two_mul_sum_jacobsthal (n t : ℕ) :
    2 * ∑ s ∈ Finset.range (t + 1), jacobsthal R (n + s) =
      jacobsthal R (n + t + 2) - jacobsthal R (n + 1) := by
  have hstep (k : ℕ) :
      2 * jacobsthal R k = jacobsthal R (k + 2) - jacobsthal R (k + 1) := by
    rw [jacobsthal_add_two]; ring
  rw [Finset.mul_sum]
  calc
    ∑ s ∈ Finset.range (t + 1), 2 * jacobsthal R (n + s)
      = ∑ s ∈ Finset.range (t + 1),
          (jacobsthal R (n + (s + 1) + 1) - jacobsthal R (n + s + 1)) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [hstep (n + s), show n + (s + 1) + 1 = n + s + 2 by omega]
    _ = jacobsthal R (n + (t + 1) + 1) - jacobsthal R (n + 0 + 1) :=
          Finset.sum_range_sub (fun s ↦ jacobsthal R (n + s + 1)) (t + 1)
    _ = jacobsthal R (n + t + 2) - jacobsthal R (n + 1) := by
          simp only [add_zero]
          rw [show n + (t + 1) + 1 = n + t + 2 by omega]

/-- Telescoping identity $2 \sum_{s=0}^t JL_{n+s} = JL_{n+t+2} - JL_{n+1}$. -/
theorem two_mul_sum_jacobsthalLucas (n t : ℕ) :
    2 * ∑ s ∈ Finset.range (t + 1), jacobsthalLucas R (n + s) =
      jacobsthalLucas R (n + t + 2) - jacobsthalLucas R (n + 1) := by
  have hstep (k : ℕ) :
      2 * jacobsthalLucas R k = jacobsthalLucas R (k + 2) - jacobsthalLucas R (k + 1) := by
    rw [jacobsthalLucas_add_two]; ring
  rw [Finset.mul_sum]
  calc
    ∑ s ∈ Finset.range (t + 1), 2 * jacobsthalLucas R (n + s)
      = ∑ s ∈ Finset.range (t + 1),
          (jacobsthalLucas R (n + (s + 1) + 1) - jacobsthalLucas R (n + s + 1)) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [hstep (n + s), show n + (s + 1) + 1 = n + s + 2 by omega]
    _ = jacobsthalLucas R (n + (t + 1) + 1) - jacobsthalLucas R (n + 0 + 1) :=
          Finset.sum_range_sub (fun s ↦ jacobsthalLucas R (n + s + 1)) (t + 1)
    _ = jacobsthalLucas R (n + t + 2) - jacobsthalLucas R (n + 1) := by
          simp only [add_zero]
          rw [show n + (t + 1) + 1 = n + t + 2 by omega]

private lemma jacobsthal_int_pos {n : ℕ} (hn : 1 ≤ n) : 0 < jacobsthal ℤ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [show k + 2 + 1 = (k + 1) + 2 by omega, jacobsthal_add_two]
    omega

/-- Integer Jacobsthal sequence satisfies $J_n < J_{n+1}$ for $n \ge 2$. -/
theorem jacobsthal_int_lt_succ {n : ℕ} (hn : 2 ≤ n) :
    jacobsthal ℤ n < jacobsthal ℤ (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 + 1 = (k + 1) + 2 by omega]
  nth_rw 2 [jacobsthal_add_two]
  rw [show k + 1 + 1 = k + 2 by omega]
  have hpos := jacobsthal_int_pos (n := k + 1) (by omega)
  omega

/-- Integer Jacobsthal--Lucas sequence satisfies $JL_n < JL_{n+1}$ for $n \ge 1$. -/
theorem jacobsthalLucas_int_lt_succ {n : ℕ} (hn : 1 ≤ n) :
    jacobsthalLucas ℤ n < jacobsthalLucas ℤ (n + 1) := by
  rw [jacobsthalLucas_eq, jacobsthalLucas_eq]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk1 : 1 ≤ k := by omega
    have hpow : (4 : ℤ) ≤ 2 ^ (k + k) := by
      have : 2 ^ 2 ≤ 2 ^ (k + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have h1 : (-1 : ℤ) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    have h2 : (-1 : ℤ) ^ (k + k + 1) = -1 := by rw [pow_succ, h1]; ring
    have hpow1 : (2 : ℤ) ^ (k + k + 1) = 2 * 2 ^ (k + k) := by ring
    rw [h1, h2, hpow1]
    linarith
  · have hpow : (2 : ℤ) ≤ 2 ^ (2 * k + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have h1 : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    have h2 : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by rw [pow_succ, h1]; ring
    have hpow1 : (2 : ℤ) ^ (2 * k + 1 + 1) = 2 * 2 ^ (2 * k + 1) := by ring
    rw [h1, h2, hpow1]
    linarith

/-- Injectivity of the pair `n ↦ (jacobsthal R n, jacobsthal R (n + 1))` over characteristic-zero
commutative rings. -/
theorem jacobsthal_pair_injective [CharZero R] :
    Function.Injective (fun n : ℕ ↦ (jacobsthal R n, jacobsthal R (n + 1))) := by
  suffices hℤ :
      Function.Injective (fun n : ℕ ↦ (jacobsthal ℤ n, jacobsthal ℤ (n + 1))) by
    intro m n h
    have h' :
        ((jacobsthal ℤ m : R), (jacobsthal ℤ (m + 1) : R)) =
          ((jacobsthal ℤ n : R), (jacobsthal ℤ (n + 1) : R)) := by
      simpa only [← jacobsthal_eq_intCast] using h
    have h0 := Int.cast_injective (Prod.mk.inj h').1
    have h1 := Int.cast_injective (Prod.mk.inj h').2
    exact hℤ (Prod.ext h0 h1)
  have hmono : StrictMono (fun n : ℕ ↦ jacobsthal ℤ (n + 2)) :=
    strictMono_nat_of_lt_succ fun n ↦ jacobsthal_int_lt_succ (by omega)
  suffices hlt_imp : ∀ m n : ℕ, m < n →
      (jacobsthal ℤ m, jacobsthal ℤ (m + 1)) ≠ (jacobsthal ℤ n, jacobsthal ℤ (n + 1)) by
    intro m n h
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact absurd h (hlt_imp m n hlt)
    · rfl
    · exact absurd h.symm (hlt_imp n m hgt)
  intro m n hmn h
  rcases eq_or_ne m 0 with rfl | hm0
  · have h0 := (Prod.mk.inj h).1
    have hpos := jacobsthal_int_pos hmn
    rw [jacobsthal_zero] at h0
    omega
  · have h1 := (Prod.mk.inj h).2
    have hlt_val : jacobsthal ℤ ((m - 1) + 2) < jacobsthal ℤ ((n - 1) + 2) :=
      hmono (by omega)
    rw [show (m - 1) + 2 = m + 1 by omega, show (n - 1) + 2 = n + 1 by omega] at hlt_val
    omega

/-- Injectivity of the pair `n ↦ (jacobsthalLucas R n, jacobsthalLucas R (n + 1))` over
characteristic-zero commutative rings. -/
theorem jacobsthalLucas_pair_injective [CharZero R] :
    Function.Injective (fun n : ℕ ↦ (jacobsthalLucas R n, jacobsthalLucas R (n + 1))) := by
  suffices hℤ :
      Function.Injective (fun n : ℕ ↦ (jacobsthalLucas ℤ n, jacobsthalLucas ℤ (n + 1))) by
    intro m n h
    have h' :
        ((jacobsthalLucas ℤ m : R), (jacobsthalLucas ℤ (m + 1) : R)) =
          ((jacobsthalLucas ℤ n : R), (jacobsthalLucas ℤ (n + 1) : R)) := by
      simpa only [← jacobsthalLucas_eq_intCast] using h
    have h0 := Int.cast_injective (Prod.mk.inj h').1
    have h1 := Int.cast_injective (Prod.mk.inj h').2
    exact hℤ (Prod.ext h0 h1)
  have hmono : StrictMono (fun n : ℕ ↦ jacobsthalLucas ℤ (n + 1)) :=
    strictMono_nat_of_lt_succ fun n ↦ jacobsthalLucas_int_lt_succ (by omega)
  intro m n h
  have h1 := (Prod.mk.inj h).2
  rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd h1 (hmono hlt).ne
  · rfl
  · exact absurd h1 (hmono hgt).ne'

end JacobsthalLemmas

end JacobsthalSeq

/-! ### 4. Split Jacobsthal / Jacobsthal--Lucas quaternions and quaternion-to-spinor map -/

section QuatToSpinor

/-- The $n$-th split Jacobsthal quaternion
$SJQ_n = J_n + i J_{n+1} + j J_{n+2} + k J_{n+3} \in \mathrm{SplitQuaternion}\,R$. -/
def splitJacobsthalQuat (R : Type*) [CommRing R] (n : ℕ) : SplitQuaternion R :=
  ⟨jacobsthal R n, jacobsthal R (n + 1), jacobsthal R (n + 2), jacobsthal R (n + 3)⟩

/-- The $n$-th split Jacobsthal--Lucas quaternion
$SJLQ_n = JL_n + i JL_{n+1} + j JL_{n+2} + k JL_{n+3} \in \mathrm{SplitQuaternion}\,R$. -/
def splitJacobsthalLucasQuat (R : Type*) [CommRing R] (n : ℕ) : SplitQuaternion R :=
  ⟨jacobsthalLucas R n, jacobsthalLucas R (n + 1),
    jacobsthalLucas R (n + 2), jacobsthalLucas R (n + 3)⟩

/-- The `R`-linear isomorphism between split quaternions and hyperbolic spinors, sending
$a + bi + cj + dk \mapsto [a + dj, -b + cj]^T$. -/
def quatToSpinor (R : Type*) [CommRing R] : SplitQuaternion R ≃ₗ[R] HyperbolicSpinor R where
  toFun q := ![⟨q.re, q.imK⟩, ⟨-q.imI, q.imJ⟩]
  invFun φ := ⟨(φ 0).re, -(φ 1).re, (φ 1).im, (φ 0).im⟩
  left_inv q := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  right_inv φ := by
    refine funext fun i ↦ ?_
    fin_cases i
    · exact QuadraticAlgebra.ext (by simp) (by simp)
    · exact QuadraticAlgebra.ext (by simp) (by simp)
  map_add' p q := by
    refine funext fun i ↦ ?_
    fin_cases i
    · exact QuadraticAlgebra.ext (by simp) (by simp)
    · exact QuadraticAlgebra.ext (by simp; ring) (by simp)
  map_smul' r q := by
    refine funext fun i ↦ ?_
    fin_cases i
    · exact QuadraticAlgebra.ext (by simp [Algebra.smul_def]) (by simp [Algebra.smul_def])
    · exact QuadraticAlgebra.ext (by simp [Algebra.smul_def]) (by simp [Algebra.smul_def])

section QuatToSpinorLemmas

variable {R : Type*} [CommRing R]

/-- Definitional unfolding of `HyperbolicSpinor.splitJacobsthalQuat`. -/
theorem splitJacobsthalQuat_def (n : ℕ) :
    splitJacobsthalQuat R n =
      ⟨jacobsthal R n, jacobsthal R (n + 1), jacobsthal R (n + 2), jacobsthal R (n + 3)⟩ := rfl

/-- Definitional unfolding of `HyperbolicSpinor.splitJacobsthalLucasQuat`. -/
theorem splitJacobsthalLucasQuat_def (n : ℕ) :
    splitJacobsthalLucasQuat R n =
      ⟨jacobsthalLucas R n, jacobsthalLucas R (n + 1),
        jacobsthalLucas R (n + 2), jacobsthalLucas R (n + 3)⟩ := rfl

@[simp, grind =]
theorem re_splitJacobsthalQuat (n : ℕ) :
    (splitJacobsthalQuat R n).re = jacobsthal R n := rfl

@[simp, grind =]
theorem imI_splitJacobsthalQuat (n : ℕ) :
    (splitJacobsthalQuat R n).imI = jacobsthal R (n + 1) := rfl

@[simp, grind =]
theorem imJ_splitJacobsthalQuat (n : ℕ) :
    (splitJacobsthalQuat R n).imJ = jacobsthal R (n + 2) := rfl

@[simp, grind =]
theorem imK_splitJacobsthalQuat (n : ℕ) :
    (splitJacobsthalQuat R n).imK = jacobsthal R (n + 3) := rfl

@[simp, grind =]
theorem re_splitJacobsthalLucasQuat (n : ℕ) :
    (splitJacobsthalLucasQuat R n).re = jacobsthalLucas R n := rfl

@[simp, grind =]
theorem imI_splitJacobsthalLucasQuat (n : ℕ) :
    (splitJacobsthalLucasQuat R n).imI = jacobsthalLucas R (n + 1) := rfl

@[simp, grind =]
theorem imJ_splitJacobsthalLucasQuat (n : ℕ) :
    (splitJacobsthalLucasQuat R n).imJ = jacobsthalLucas R (n + 2) := rfl

@[simp, grind =]
theorem imK_splitJacobsthalLucasQuat (n : ℕ) :
    (splitJacobsthalLucasQuat R n).imK = jacobsthalLucas R (n + 3) := rfl

/-- Second-order recurrence for split Jacobsthal quaternions:
$SJQ_{n+2} = 2 \cdot SJQ_n + SJQ_{n+1}$. -/
theorem splitJacobsthalQuat_add_two (n : ℕ) :
    splitJacobsthalQuat R (n + 2) =
      (2 : R) • splitJacobsthalQuat R n + splitJacobsthalQuat R (n + 1) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp only [re_splitJacobsthalQuat, imI_splitJacobsthalQuat, imJ_splitJacobsthalQuat,
      imK_splitJacobsthalQuat, QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul,
      QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_add,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_smul,
      smul_eq_mul]
  · rw [jacobsthal_add_two]; ring
  · rw [show n + 1 + 2 = (n + 1) + 2 by rfl, jacobsthal_add_two]; ring
  · rw [show n + 2 + 2 = (n + 2) + 2 by rfl, jacobsthal_add_two]; ring
  · rw [show n + 3 + 2 = (n + 3) + 2 by rfl, jacobsthal_add_two]; ring

/-- Second-order recurrence for split Jacobsthal--Lucas quaternions:
$SJLQ_{n+2} = 2 \cdot SJLQ_n + SJLQ_{n+1}$. -/
theorem splitJacobsthalLucasQuat_add_two (n : ℕ) :
    splitJacobsthalLucasQuat R (n + 2) =
      (2 : R) • splitJacobsthalLucasQuat R n + splitJacobsthalLucasQuat R (n + 1) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp only [re_splitJacobsthalLucasQuat, imI_splitJacobsthalLucasQuat,
      imJ_splitJacobsthalLucasQuat, imK_splitJacobsthalLucasQuat, QuaternionAlgebra.re_add,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_add,
      QuaternionAlgebra.imK_smul, smul_eq_mul]
  · rw [jacobsthalLucas_add_two]; ring
  · rw [show n + 1 + 2 = (n + 1) + 2 by rfl, jacobsthalLucas_add_two]; ring
  · rw [show n + 2 + 2 = (n + 2) + 2 by rfl, jacobsthalLucas_add_two]; ring
  · rw [show n + 3 + 2 = (n + 3) + 2 by rfl, jacobsthalLucas_add_two]; ring

/-- Definitional unfolding of `HyperbolicSpinor.quatToSpinor`. -/
theorem quatToSpinor_def (q : SplitQuaternion R) :
    quatToSpinor R q = ![⟨q.re, q.imK⟩, ⟨-q.imI, q.imJ⟩] := rfl

@[simp, grind =]
theorem quatToSpinor_apply (q : SplitQuaternion R) :
    quatToSpinor R q = ![⟨q.re, q.imK⟩, ⟨-q.imI, q.imJ⟩] := rfl

@[simp, grind =]
theorem quatToSpinor_symm_apply (φ : HyperbolicSpinor R) :
    (quatToSpinor R).symm φ = ⟨(φ 0).re, -(φ 1).re, (φ 1).im, (φ 0).im⟩ := rfl

/-- Over any nontrivial commutative ring `R`, the spinor `![0, QuadraticAlgebra.omega]` does not
lie in the `R`-linear span of any quaternion-to-spinor sequence arising from a solution `u` of
`LinearRecurrence.orderTwo 1 (-2)`. Consequently, neither the sequence nor its `R`-linear span is
surjective onto `HyperbolicSpinor R`. -/
theorem not_mem_span_quatToSpinor_orderTwo [Nontrivial R] {u : ℕ → R}
    (hu : (LinearRecurrence.orderTwo (1 : R) (-2)).IsSolution u) :
    (![0, QuadraticAlgebra.omega] : HyperbolicSpinor R) ∉
      Submodule.span R
        (Set.range fun n : ℕ ↦
          quatToSpinor R ⟨u n, u (n + 1), u (n + 2), u (n + 3)⟩) := by
  have hinv :
      ∀ φ ∈
        Submodule.span R
          (Set.range fun n : ℕ ↦
            quatToSpinor R ⟨u n, u (n + 1), u (n + 2), u (n + 3)⟩),
        (φ 1).im = -(φ 1).re + 2 * (φ 0).re := by
    intro φ hφ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨n, rfl⟩
      have hn := (LinearRecurrence.isSolution_orderTwo_iff (1 : R) (-2)).mp hu n
      simp only [quatToSpinor_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg]
      linear_combination hn
    · simp
    · intro x y _ _ hx hy
      simp only [Pi.add_apply, QuadraticAlgebra.im_add, QuadraticAlgebra.re_add]
      linear_combination hx + hy
    · intro r x _ hx
      simp only [Pi.smul_apply, QuadraticAlgebra.im_smul, QuadraticAlgebra.re_smul, smul_eq_mul]
      linear_combination r * hx
  intro hmem
  have hbad := hinv ![0, QuadraticAlgebra.omega] hmem
  simp at hbad

end QuatToSpinorLemmas

end QuatToSpinor

end HyperbolicSpinor

end Papers.arxiv_2403_14632
