module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Claire Carson, Jakub Hercík, "The
   Detection and Correction of Silent Errors in Pipelined Krylov Subspace Methods",
   arXiv:2409.16796, https://arxiv.org/abs/2409.16796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vector and Sparse Matrix-Vector Floating-Point Rounding Bounds

This module formalizes the basic scalar, AXPY, inner product, and sparse matrix-vector
floating-point rounding error bounds from Section 4 of Carson and Hercík (`arXiv:2409.16796`),
including both exact finite-precision bounds and asymptotic $O(\epsilon^2)$ forms as
$\epsilon \to 0^+$:

1. **Scalar floating-point division and arithmetic**: `flDiv` alongside `FloatingPoint.flAdd`,
   `FloatingPoint.flSub`, and `FloatingPoint.flMul`, with `IsFloatRound` membership and
   absolute error bounds.
2. **Vector AXPY floating-point operations**: `flAxpy` and `flAxpySub`, exact Euclidean-norm error
   bounds `norm_flAxpy_sub_le` and `norm_flAxpySub_sub_le`, magnitude propagation
   `norm_flAxpy_le`, and the $O(\epsilon^2)$ remainder theorem `isBigO_flAxpy_sub`.
3. **Vector inner product rounding**: `flInner` built on `FloatingPoint.flDot`,
   linear-plus-quadratic Euclidean bound `abs_flInner_sub_le`, and $O(\epsilon^2)$ excess bound
   `isBigO_flInner_sub`.
4. **Sparse matrix-vector multiplication**: `rowSupport`, sparse row inner product `flMatVec`,
   row-sparsity Euclidean bound `norm_flMatVec_sub_le` and linear-plus-quadratic bound
   `norm_flMatVec_sub_le_linear_quad`, and $O(\epsilon^2)$ excess bound `isBigO_flMatVec_sub`.
5. **Non-vacuity witnesses**: explicit witnesses on `Fin 2` demonstrating strict positivity of
   the rounding errors and satisfaction of all three vector/matrix bounds.

## Main declarations

- `Papers.arxiv_2409_16796.flDiv`, `Papers.arxiv_2409_16796.flDiv_def`,
  `Papers.arxiv_2409_16796.isFloatRound_flDiv`, `Papers.arxiv_2409_16796.abs_flDiv_sub_le`,
  `Papers.arxiv_2409_16796.abs_flAdd_sub_le`, `Papers.arxiv_2409_16796.abs_flSub_sub_le`,
  `Papers.arxiv_2409_16796.abs_flMul_sub_le`.
- `Papers.arxiv_2409_16796.flAxpy`, `Papers.arxiv_2409_16796.flAxpy_def`,
  `Papers.arxiv_2409_16796.flAxpySub`, `Papers.arxiv_2409_16796.flAxpySub_def`,
  `Papers.arxiv_2409_16796.norm_flAxpy_sub_le`,
  `Papers.arxiv_2409_16796.norm_flAxpySub_sub_le`,
  `Papers.arxiv_2409_16796.norm_flAxpy_le`,
  `Papers.arxiv_2409_16796.isBigO_flAxpy_sub`.
- `Papers.arxiv_2409_16796.flInner`, `Papers.arxiv_2409_16796.flInner_def`,
  `Papers.arxiv_2409_16796.abs_flInner_sub_le`,
  `Papers.arxiv_2409_16796.isBigO_flInner_sub`.
- `Papers.arxiv_2409_16796.rowSupport`, `Papers.arxiv_2409_16796.rowSupport_def`,
  `Papers.arxiv_2409_16796.flMatVec`, `Papers.arxiv_2409_16796.flMatVec_def`,
  `Papers.arxiv_2409_16796.norm_flMatVec_sub_le`,
  `Papers.arxiv_2409_16796.norm_flMatVec_sub_le_linear_quad`,
  `Papers.arxiv_2409_16796.isBigO_flMatVec_sub`.
- `Papers.arxiv_2409_16796.exists_vectorRounding_witness_fin_two`.

## Source correspondence

- Carson & Hercík (`arXiv:2409.16796`), Section `\ref{sec:detection}`:
  - Scalar floating-point operations `\eqref{41}`: `flDiv`, `isFloatRound_flDiv`,
    `abs_flDiv_sub_le`, `abs_flAdd_sub_le`, `abs_flSub_sub_le`, `abs_flMul_sub_le`.
  - Vector AXPY bound `\eqref{42_1}`: `flAxpy`, `flAxpySub`, `norm_flAxpy_sub_le`,
    `norm_flAxpySub_sub_le`, `norm_flAxpy_le`, `isBigO_flAxpy_sub`.
  - Vector inner product bound `\eqref{42_2}`: `flInner`, `abs_flInner_sub_le`,
    `isBigO_flInner_sub`.
  - Sparse matrix-vector bound `\eqref{42_3}`: `rowSupport`, `flMatVec`, `norm_flMatVec_sub_le`,
    `norm_flMatVec_sub_le_linear_quad`, `isBigO_flMatVec_sub`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2409_16796

/-! ### Scalar floating-point division and elementary arithmetic bounds -/

section ScalarOperations

/-- Floating-point division `fl(a / b) = (a / b) * (1 + δ)`. -/
noncomputable def flDiv (a b δ : ℝ) : ℝ := (a / b) * (1 + δ)

/-- Definitional expansion of `flDiv`. -/
@[simp, grind =] theorem flDiv_def (a b δ : ℝ) : flDiv a b δ = (a / b) * (1 + δ) := by rfl

/-- `flDiv a b δ` satisfies `FloatingPoint.IsFloatRound ε (a / b)` whenever `|δ| ≤ ε`. -/
theorem isFloatRound_flDiv {ε a b δ : ℝ} (hδ : |δ| ≤ ε) :
    FloatingPoint.IsFloatRound ε (a / b) (flDiv a b δ) :=
  (FloatingPoint.isFloatRound_iff _ _ _).mpr ⟨δ, hδ, by rfl⟩

/-- Absolute error bound for floating-point division:
`|flDiv a b δ - a / b| ≤ ε * |a / b|` whenever `|δ| ≤ ε`. -/
theorem abs_flDiv_sub_le {ε a b δ : ℝ} (hδ : |δ| ≤ ε) :
    |flDiv a b δ - a / b| ≤ ε * |a / b| :=
  (isFloatRound_flDiv hδ).abs_sub_le

/-- Absolute error bound for floating-point addition:
`|FloatingPoint.flAdd a b δ - (a + b)| ≤ ε * |a + b|` whenever `|δ| ≤ ε`. -/
theorem abs_flAdd_sub_le {ε a b δ : ℝ} (hδ : |δ| ≤ ε) :
    |FloatingPoint.flAdd a b δ - (a + b)| ≤ ε * |a + b| :=
  (FloatingPoint.isFloatRound_flAdd hδ).abs_sub_le

/-- Absolute error bound for floating-point subtraction:
`|FloatingPoint.flSub a b δ - (a - b)| ≤ ε * |a - b|` whenever `|δ| ≤ ε`. -/
theorem abs_flSub_sub_le {ε a b δ : ℝ} (hδ : |δ| ≤ ε) :
    |FloatingPoint.flSub a b δ - (a - b)| ≤ ε * |a - b| :=
  (FloatingPoint.isFloatRound_flSub hδ).abs_sub_le

/-- Absolute error bound for floating-point multiplication:
`|FloatingPoint.flMul a b δ - a * b| ≤ ε * |a * b|` whenever `|δ| ≤ ε`. -/
theorem abs_flMul_sub_le {ε a b δ : ℝ} (hδ : |δ| ≤ ε) :
    |FloatingPoint.flMul a b δ - a * b| ≤ ε * |a * b| :=
  (FloatingPoint.isFloatRound_flMul hδ).abs_sub_le

end ScalarOperations

/-! ### Vector AXPY floating-point operations and bounds -/

section VectorAxpy

/-- Floating-point vector AXPY operation `fl(x + a • y)` computed coordinatewise with
multiplication rounding errors `δMul` and addition rounding errors `δAdd`. -/
def flAxpy {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (δMul δAdd : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ FloatingPoint.flAdd (x.ofLp i) (FloatingPoint.flMul a (y.ofLp i) (δMul i))
    (δAdd i)

/-- Definitional expansion of `flAxpy`. -/
theorem flAxpy_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (δMul δAdd : Fin n → ℝ) :
    flAxpy x a y δMul δAdd =
      WithLp.toLp 2 fun i ↦
        FloatingPoint.flAdd (x.ofLp i) (FloatingPoint.flMul a (y.ofLp i) (δMul i)) (δAdd i) := by
  rfl

/-- Coordinatewise entry formula for `flAxpy`. -/
@[simp, grind =] theorem flAxpy_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (δMul δAdd : Fin n → ℝ) (i : Fin n) :
    (flAxpy x a y δMul δAdd).ofLp i =
      FloatingPoint.flAdd (x.ofLp i) (FloatingPoint.flMul a (y.ofLp i) (δMul i)) (δAdd i) := by
  rfl

/-- With zero rounding errors, `flAxpy x a y 0 0` equals `x + a • y`. -/
@[simp, grind =] theorem flAxpy_zero_pert {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : flAxpy x a y 0 0 = x + a • y := by
  apply WithLp.ofLp_injective 2
  ext i
  simp

/-- Floating-point vector subtraction AXPY operation `fl(x - a • y)` computed coordinatewise with
multiplication rounding errors `δMul` and subtraction rounding errors `δAdd`. -/
def flAxpySub {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (δMul δAdd : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ FloatingPoint.flSub (x.ofLp i) (FloatingPoint.flMul a (y.ofLp i) (δMul i))
    (δAdd i)

/-- Definitional expansion of `flAxpySub`. -/
theorem flAxpySub_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (δMul δAdd : Fin n → ℝ) :
    flAxpySub x a y δMul δAdd =
      WithLp.toLp 2 fun i ↦
        FloatingPoint.flSub (x.ofLp i) (FloatingPoint.flMul a (y.ofLp i) (δMul i)) (δAdd i) := by
  rfl

/-- Coordinatewise entry formula for `flAxpySub`. -/
@[simp, grind =] theorem flAxpySub_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (δMul δAdd : Fin n → ℝ) (i : Fin n) :
    (flAxpySub x a y δMul δAdd).ofLp i =
      FloatingPoint.flSub (x.ofLp i) (FloatingPoint.flMul a (y.ofLp i) (δMul i)) (δAdd i) := by
  rfl

/-- With zero rounding errors, `flAxpySub x a y 0 0` equals `x - a • y`. -/
@[simp, grind =] theorem flAxpySub_zero_pert {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : flAxpySub x a y 0 0 = x - a • y := by
  apply WithLp.ofLp_injective 2
  ext i
  simp

private lemma norm_toLp_le_add_mul {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (c₁ c₂ : ℝ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ i, |v.ofLp i| ≤ c₁ * |x.ofLp i| + c₂ * |y.ofLp i|) :
    ‖v‖ ≤ c₁ * ‖x‖ + c₂ * ‖y‖ := by
  let xabs : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ |x.ofLp i|
  let yabs : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ |y.ofLp i|
  let z : EuclideanSpace ℝ (Fin n) := c₁ • xabs + c₂ • yabs
  have hnx : ‖xabs‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [xabs]
  have hny : ‖yabs‖ = ‖y‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [yabs]
  have hv_le_z : ‖v‖ ≤ ‖z‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hzi : z.ofLp i = c₁ * |x.ofLp i| + c₂ * |y.ofLp i| := by
      simp [z, xabs, yabs]
    have hnonneg : 0 ≤ z.ofLp i := hzi ▸ add_nonneg (mul_nonneg hc₁ (abs_nonneg _))
      (mul_nonneg hc₂ (abs_nonneg _))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact pow_le_pow_left₀ (abs_nonneg _) (hzi ▸ hv i) 2
  have hz_le : ‖z‖ ≤ c₁ * ‖x‖ + c₂ * ‖y‖ := by
    calc ‖z‖ ≤ ‖c₁ • xabs‖ + ‖c₂ • yabs‖ := norm_add_le _ _
      _ = |c₁| * ‖xabs‖ + |c₂| * ‖yabs‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ = c₁ * ‖x‖ + c₂ * ‖y‖ := by rw [abs_of_nonneg hc₁, abs_of_nonneg hc₂, hnx, hny]
  exact hv_le_z.trans hz_le

/-- Exact finite-precision Euclidean error bound for `flAxpy`:
if `0 ≤ ε` and all rounding errors satisfy `|δMul i| ≤ ε` and `|δAdd i| ≤ ε`, then
`‖flAxpy x a y δMul δAdd - (x + a • y)‖ ≤ ε * (‖x‖ + 2 * |a| * ‖y‖) + ε ^ 2 * |a| * ‖y‖`. -/
theorem norm_flAxpy_sub_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (δMul δAdd : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hMul : ∀ i, |δMul i| ≤ ε) (hAdd : ∀ i, |δAdd i| ≤ ε) :
    ‖flAxpy x a y δMul δAdd - (x + a • y)‖ ≤
      ε * (‖x‖ + 2 * |a| * ‖y‖) + ε ^ 2 * |a| * ‖y‖ := by
  have hpt : ∀ i, |(flAxpy x a y δMul δAdd - (x + a • y)).ofLp i| ≤
      ε * |x.ofLp i| + (2 * ε + ε ^ 2) * |a| * |y.ofLp i| := fun i ↦ by
    have hid : (flAxpy x a y δMul δAdd - (x + a • y)).ofLp i =
        (x.ofLp i + a * y.ofLp i) * δAdd i +
          a * y.ofLp i * δMul i * (1 + δAdd i) := by
      simp only [PiLp.sub_apply, flAxpy_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        FloatingPoint.flAdd_def, FloatingPoint.flMul_def]
      ring
    have h1 : |1 + δAdd i| ≤ 1 + ε := by
      calc |1 + δAdd i| ≤ |1| + |δAdd i| := abs_add_le 1 _
        _ = 1 + |δAdd i| := by simp
        _ ≤ 1 + ε := by linarith [hAdd i]
    calc |(flAxpy x a y δMul δAdd - (x + a • y)).ofLp i|
        = |(x.ofLp i + a * y.ofLp i) * δAdd i + a * y.ofLp i * δMul i * (1 + δAdd i)| := by
            rw [hid]
      _ ≤ |(x.ofLp i + a * y.ofLp i) * δAdd i| + |a * y.ofLp i * δMul i * (1 + δAdd i)| :=
            abs_add_le _ _
      _ = |x.ofLp i + a * y.ofLp i| * |δAdd i| + |a| * |y.ofLp i| * |δMul i| * |1 + δAdd i| := by
            simp only [abs_mul]
      _ ≤ (|x.ofLp i| + |a| * |y.ofLp i|) * ε + |a| * |y.ofLp i| * ε * (1 + ε) := by
            have hxa : |x.ofLp i + a * y.ofLp i| ≤ |x.ofLp i| + |a| * |y.ofLp i| := by
              calc |x.ofLp i + a * y.ofLp i| ≤ |x.ofLp i| + |a * y.ofLp i| := abs_add_le _ _
                _ = |x.ofLp i| + |a| * |y.ofLp i| := by rw [abs_mul]
            gcongr
            · exact hAdd i
            · exact hMul i
      _ = ε * |x.ofLp i| + (2 * ε + ε ^ 2) * |a| * |y.ofLp i| := by ring
  have hnorm := norm_toLp_le_add_mul x y ε ((2 * ε + ε ^ 2) * |a|) hε (by positivity)
    (fun i ↦ by simpa only [mul_assoc] using hpt i)
  refine hnorm.trans_eq ?_
  ring

/-- Exact finite-precision Euclidean error bound for `flAxpySub`:
if `0 ≤ ε` and all rounding errors satisfy `|δMul i| ≤ ε` and `|δAdd i| ≤ ε`, then
`‖flAxpySub x a y δMul δAdd - (x - a • y)‖ ≤ ε * (‖x‖ + 2 * |a| * ‖y‖) + ε ^ 2 * |a| * ‖y‖`. -/
theorem norm_flAxpySub_sub_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (δMul δAdd : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hMul : ∀ i, |δMul i| ≤ ε) (hAdd : ∀ i, |δAdd i| ≤ ε) :
    ‖flAxpySub x a y δMul δAdd - (x - a • y)‖ ≤
      ε * (‖x‖ + 2 * |a| * ‖y‖) + ε ^ 2 * |a| * ‖y‖ := by
  have hpt : ∀ i, |(flAxpySub x a y δMul δAdd - (x - a • y)).ofLp i| ≤
      ε * |x.ofLp i| + (2 * ε + ε ^ 2) * |a| * |y.ofLp i| := fun i ↦ by
    have hid : (flAxpySub x a y δMul δAdd - (x - a • y)).ofLp i =
        (x.ofLp i - a * y.ofLp i) * δAdd i -
          a * y.ofLp i * δMul i * (1 + δAdd i) := by
      simp only [PiLp.sub_apply, flAxpySub_apply, PiLp.smul_apply, smul_eq_mul,
        FloatingPoint.flSub_def, FloatingPoint.flMul_def]
      ring
    have h1 : |1 + δAdd i| ≤ 1 + ε := by
      calc |1 + δAdd i| ≤ |1| + |δAdd i| := abs_add_le 1 _
        _ = 1 + |δAdd i| := by simp
        _ ≤ 1 + ε := by linarith [hAdd i]
    calc |(flAxpySub x a y δMul δAdd - (x - a • y)).ofLp i|
        = |(x.ofLp i - a * y.ofLp i) * δAdd i - a * y.ofLp i * δMul i * (1 + δAdd i)| := by
            rw [hid]
      _ ≤ |(x.ofLp i - a * y.ofLp i) * δAdd i| + |a * y.ofLp i * δMul i * (1 + δAdd i)| :=
            abs_sub _ _
      _ = |x.ofLp i - a * y.ofLp i| * |δAdd i| + |a| * |y.ofLp i| * |δMul i| * |1 + δAdd i| := by
            simp only [abs_mul]
      _ ≤ (|x.ofLp i| + |a| * |y.ofLp i|) * ε + |a| * |y.ofLp i| * ε * (1 + ε) := by
            have hxa : |x.ofLp i - a * y.ofLp i| ≤ |x.ofLp i| + |a| * |y.ofLp i| := by
              calc |x.ofLp i - a * y.ofLp i| ≤ |x.ofLp i| + |a * y.ofLp i| := abs_sub _ _
                _ = |x.ofLp i| + |a| * |y.ofLp i| := by rw [abs_mul]
            gcongr
            · exact hAdd i
            · exact hMul i
      _ = ε * |x.ofLp i| + (2 * ε + ε ^ 2) * |a| * |y.ofLp i| := by ring
  have hnorm := norm_toLp_le_add_mul x y ε ((2 * ε + ε ^ 2) * |a|) hε (by positivity)
    (fun i ↦ by simpa only [mul_assoc] using hpt i)
  refine hnorm.trans_eq ?_
  ring

/-- Magnitude propagation bound for `flAxpy`:
`‖flAxpy x a y δMul δAdd‖ ≤ (1 + ε) * ‖x‖ + (1 + ε) ^ 2 * |a| * ‖y‖`. -/
theorem norm_flAxpy_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (δMul δAdd : Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hMul : ∀ i, |δMul i| ≤ ε) (hAdd : ∀ i, |δAdd i| ≤ ε) :
    ‖flAxpy x a y δMul δAdd‖ ≤ (1 + ε) * ‖x‖ + (1 + ε) ^ 2 * |a| * ‖y‖ := by
  have herr := norm_flAxpy_sub_le x a y δMul δAdd hε hMul hAdd
  have htri : ‖flAxpy x a y δMul δAdd‖ ≤
      ‖flAxpy x a y δMul δAdd - (x + a • y)‖ + ‖x + a • y‖ := norm_le_norm_sub_add _ _
  have hxy : ‖x + a • y‖ ≤ ‖x‖ + |a| * ‖y‖ := by
    calc ‖x + a • y‖ ≤ ‖x‖ + ‖a • y‖ := norm_add_le x (a • y)
      _ = ‖x‖ + |a| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
  linarith

/-- Asymptotic $O(\epsilon^2)$ remainder bound for vector AXPY: for any rounding schedules
`δMul(ε), δAdd(ε)` bounded coordinatewise by `ε`, the excess of `‖flAxpy x a y - (x + a • y)‖`
above `ε * (‖x‖ + 2 * |a| * ‖y‖)` is `O(ε^2)` as `ε → 0⁺`. -/
theorem isBigO_flAxpy_sub {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (δMul δAdd : ℝ → Fin n → ℝ)
    (hMul : ∀ ε : ℝ, 0 ≤ ε → ∀ i, |δMul ε i| ≤ ε)
    (hAdd : ∀ ε : ℝ, 0 ≤ ε → ∀ i, |δAdd ε i| ≤ ε) :
    (fun ε : ℝ ↦ max 0
      (‖flAxpy x a y (δMul ε) (δAdd ε) - (x + a • y)‖ - ε * (‖x‖ + 2 * |a| * ‖y‖)))
      =O[𝓝[≥] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  refine FloatingPoint.isBigO_mul_sq_of_nonneg_of_le_one (C := |a| * ‖y‖) fun ε hε _ ↦ ?_
  rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le (by positivity) ?_
  have haxpy := norm_flAxpy_sub_le x a y (δMul ε) (δAdd ε) hε (hMul ε hε) (hAdd ε hε)
  linarith

end VectorAxpy

/-! ### Vector inner product floating-point rounding -/

section VectorInner

/-- Floating-point inner product of Euclidean vectors `x, y : EuclideanSpace ℝ (Fin n)` with
multiplication rounding errors `δ` and addition rounding errors `η`. -/
def flInner {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (δ η : Fin n → ℝ) : ℝ :=
  FloatingPoint.flDot x.ofLp y.ofLp δ η

/-- Definitional expansion of `flInner`. -/
theorem flInner_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (δ η : Fin n → ℝ) :
    flInner x y δ η = FloatingPoint.flDot x.ofLp y.ofLp δ η := by rfl

/-- With zero rounding errors, `flInner x y 0 0` equals the exact inner product `⟪x, y⟫_ℝ`. -/
@[simp, grind =] theorem flInner_zero_pert {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    flInner x y 0 0 = ⟪x, y⟫_ℝ := by
  rw [flInner_def, FloatingPoint.flDot_zero_pert, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Linear-plus-quadratic Euclidean-norm error bound for `flInner`:
if `0 ≤ ε` and `|δ i| ≤ ε`, `|η i| ≤ ε` for all `i`, then
`|flInner x y δ η - ⟪x, y⟫_ℝ| ≤ (n * ε + FloatingPoint.binomQuadRem n ε) * ‖x‖ * ‖y‖`. -/
theorem abs_flInner_sub_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (δ η : Fin n → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hδ : ∀ i, |δ i| ≤ ε) (hη : ∀ i, |η i| ≤ ε) :
    |flInner x y δ η - ⟪x, y⟫_ℝ| ≤
      ((n : ℝ) * ε + FloatingPoint.binomQuadRem n ε) * ‖x‖ * ‖y‖ := by
  have hinner : ⟪x, y⟫_ℝ = ∑ i : Fin n, x.ofLp i * y.ofLp i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [flInner_def, hinner, abs_sub_comm, ← FloatingPoint.one_add_pow_sub_one_eq_add_binomQuadRem]
  exact FloatingPoint.abs_dot_sub_flDot_le_norm x y δ η hε hδ hη

/-- Asymptotic $O(\epsilon^2)$ remainder bound for floating-point Euclidean inner products:
the excess of `|flInner x y (δ ε) (η ε) - ⟪x, y⟫_ℝ|` above `ε * n * ‖x‖ * ‖y‖` is `O(ε^2)`
as `ε → 0⁺`. -/
theorem isBigO_flInner_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (δ η : ℝ → Fin n → ℝ)
    (hδ : ∀ ε : ℝ, 0 ≤ ε → ∀ i, |δ ε i| ≤ ε)
    (hη : ∀ ε : ℝ, 0 ≤ ε → ∀ i, |η ε i| ≤ ε) :
    (fun ε : ℝ ↦ max 0 (|flInner x y (δ ε) (η ε) - ⟪x, y⟫_ℝ| - ε * (n : ℝ) * ‖x‖ * ‖y‖))
      =O[𝓝[≥] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  set C : ℝ := FloatingPoint.binomQuadCoeff n 1 * ‖x‖ * ‖y‖
  have hC : 0 ≤ C := by
    refine mul_nonneg (mul_nonneg (FloatingPoint.binomQuadCoeff_nonneg n zero_le_one)
      (norm_nonneg x)) (norm_nonneg y)
  refine FloatingPoint.isBigO_mul_sq_of_nonneg_of_le_one (C := C) fun ε hε hε1 ↦ ?_
  rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le (mul_nonneg hC (sq_nonneg ε)) ?_
  have hin := abs_flInner_sub_le x y (δ ε) (η ε) hε (hδ ε hε) (hη ε hε)
  rw [FloatingPoint.binomQuadRem_eq_binomQuadCoeff_mul_sq] at hin
  have hmono : FloatingPoint.binomQuadCoeff n ε ≤ FloatingPoint.binomQuadCoeff n 1 :=
    FloatingPoint.binomQuadCoeff_mono_right n hε hε1
  have hterm : FloatingPoint.binomQuadCoeff n ε * ε ^ 2 * ‖x‖ * ‖y‖ ≤ C * ε ^ 2 := by
    calc FloatingPoint.binomQuadCoeff n ε * ε ^ 2 * ‖x‖ * ‖y‖
        = FloatingPoint.binomQuadCoeff n ε * ‖x‖ * ‖y‖ * ε ^ 2 := by ring
      _ ≤ FloatingPoint.binomQuadCoeff n 1 * ‖x‖ * ‖y‖ * ε ^ 2 := by
          gcongr
      _ = C * ε ^ 2 := by simp only [C]
  linarith

end VectorInner

/-! ### Sparse matrix-vector floating-point multiplication -/

section SparseMatVec

/-- Support of row `i` of `A : Matrix (Fin n) (Fin n) ℝ`, consisting of column indices `j`
with nonzero entry `A i j ≠ 0`. -/
noncomputable def rowSupport {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ A i j ≠ 0

/-- Membership characterization for `rowSupport`. -/
@[simp, grind =] theorem mem_rowSupport_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    j ∈ rowSupport A i ↔ A i j ≠ 0 := by
  classical
  simp [rowSupport]

/-- Definitional expansion of `rowSupport`. -/
theorem rowSupport_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowSupport A i = @Finset.filter (Fin n) (fun j ↦ A i j ≠ 0) (Classical.decPred _)
      Finset.univ := by
  ext j
  simp

/-- Floating-point sparse matrix-vector multiplication `fl(A * x)`: each row `i` sums only the
nonzero entries indexed by `rowSupport A i` in increasing column order via `FloatingPoint.flDot`,
using multiplication errors `δ i` and addition errors `η i`. -/
noncomputable def flMatVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (δ η : Fin n → Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    let s := rowSupport A i
    let e := s.orderEmbOfFin rfl
    FloatingPoint.flDot (fun k ↦ A i (e k)) (fun k ↦ x.ofLp (e k))
      (fun k ↦ δ i (e k)) (fun k ↦ η i (e k))

/-- Definitional expansion of `flMatVec`. -/
theorem flMatVec_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (δ η : Fin n → Fin n → ℝ) :
    flMatVec A x δ η =
      WithLp.toLp 2 fun i ↦
        let s := rowSupport A i
        let e := s.orderEmbOfFin rfl
        FloatingPoint.flDot (fun k ↦ A i (e k)) (fun k ↦ x.ofLp (e k))
          (fun k ↦ δ i (e k)) (fun k ↦ η i (e k)) := by rfl

/-- Coordinatewise entry formula for `flMatVec`. -/
@[simp, grind =] theorem flMatVec_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ η : Fin n → Fin n → ℝ) (i : Fin n) :
    (flMatVec A x δ η).ofLp i =
      let s := rowSupport A i
      let e := s.orderEmbOfFin rfl
      FloatingPoint.flDot (fun k ↦ A i (e k)) (fun k ↦ x.ofLp (e k))
        (fun k ↦ δ i (e k)) (fun k ↦ η i (e k)) := by rfl

private lemma sum_rowSupport_orderEmbOfFin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (f : Fin n → ℝ) (hf : ∀ j : Fin n, A i j = 0 → f j = 0) :
    ∑ k : Fin (rowSupport A i).card, f ((rowSupport A i).orderEmbOfFin rfl k) =
      ∑ j : Fin n, f j := by
  let s := rowSupport A i
  let e := s.orderEmbOfFin rfl
  have hsum_s : ∑ k : Fin s.card, f (e k) = ∑ j ∈ s, f j := by
    change ∑ k : Fin s.card, f (e.toEmbedding k) = ∑ j ∈ s, f j
    rw [← Finset.sum_map Finset.univ e.toEmbedding f, Finset.map_orderEmbOfFin_univ]
  rw [hsum_s]
  refine Finset.sum_subset (Finset.subset_univ s) fun j _ hjs ↦ hf j ?_
  by_contra hne
  exact hjs ((mem_rowSupport_iff A i j).mpr hne)

/-- With zero rounding errors, `flMatVec A x 0 0` equals `A.toEuclideanLin x`. -/
@[simp, grind =] theorem flMatVec_zero_pert {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : flMatVec A x 0 0 = A.toEuclideanLin x := by
  apply WithLp.ofLp_injective 2
  ext i
  rw [flMatVec_apply]
  dsimp only
  have h0d : (fun k : Fin (rowSupport A i).card ↦ (0 : Fin n → Fin n → ℝ) i
      ((rowSupport A i).orderEmbOfFin rfl k)) = 0 := rfl
  rw [h0d, FloatingPoint.flDot_zero_pert]
  have hsum := sum_rowSupport_orderEmbOfFin A i (fun j ↦ A i j * x.ofLp j)
    fun j hj ↦ by simp [hj]
  simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hsum

private lemma row_error_flMatVec_le {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ η : Fin n → Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hm : ∀ i, (rowSupport A i).card ≤ m)
    (hδ : ∀ i j, |δ i j| ≤ ε) (hη : ∀ i j, |η i j| ≤ ε) (i : Fin n) :
    |(flMatVec A x δ η - A.toEuclideanLin x).ofLp i| ≤
      ((1 + ε) ^ m - 1) * ∑ j : Fin n, |A i j| * |x.ofLp j| := by
  let s := rowSupport A i
  let e := s.orderEmbOfFin rfl
  have hexact : (A.toEuclideanLin x).ofLp i = ∑ k : Fin s.card, A i (e k) * x.ofLp (e k) := by
    have hsum := sum_rowSupport_orderEmbOfFin A i (fun j ↦ A i j * x.ofLp j)
      fun j hj ↦ by simp [hj]
    simpa [s, e, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hsum.symm
  have habs_sum : ∑ k : Fin s.card, |A i (e k)| * |x.ofLp (e k)| =
      ∑ j : Fin n, |A i j| * |x.ofLp j| :=
    sum_rowSupport_orderEmbOfFin A i (fun j ↦ |A i j| * |x.ofLp j|)
      fun j hj ↦ by simp [hj]
  have hrow := FloatingPoint.abs_dot_sub_flDot_le_mul
    (fun k ↦ A i (e k)) (fun k ↦ x.ofLp (e k))
    (fun k ↦ δ i (e k)) (fun k ↦ η i (e k))
    hε (fun k ↦ hδ i (e k)) (fun k ↦ hη i (e k))
  have hpow : (1 + ε) ^ s.card - 1 ≤ (1 + ε) ^ m - 1 := by
    gcongr
    · linarith
    · exact hm i
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, |A i j| * |x.ofLp j| :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  rw [PiLp.sub_apply, flMatVec_apply, abs_sub_comm]
  dsimp only
  rw [← hexact] at hrow
  rw [habs_sum] at hrow
  exact hrow.trans (mul_le_mul_of_nonneg_right hpow hsum_nonneg)

/-- Sparse matrix-vector floating-point error bound in Euclidean norm:
if `0 ≤ ε`, every row of `A` has at most `m` nonzero entries (`(rowSupport A i).card ≤ m`),
and `|δ i j| ≤ ε`, `|η i j| ≤ ε`, then
`‖flMatVec A x δ η - A.toEuclideanLin x‖ ≤ ((1 + ε)^m - 1) * Real.sqrt n * ‖A‖ * ‖x‖`. -/
theorem norm_flMatVec_sub_le {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ η : Fin n → Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hm : ∀ i, (rowSupport A i).card ≤ m)
    (hδ : ∀ i j, |δ i j| ≤ ε) (hη : ∀ i j, |η i j| ≤ ε) :
    ‖flMatVec A x δ η - A.toEuclideanLin x‖ ≤
      ((1 + ε) ^ m - 1) * Real.sqrt n * ‖A‖ * ‖x‖ := by
  set cε : ℝ := (1 + ε) ^ m - 1
  have hcε : 0 ≤ cε := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have hrow_sq : ∀ i : Fin n,
      ‖(flMatVec A x δ η - A.toEuclideanLin x).ofLp i‖ ^ 2 ≤
        cε ^ 2 * (∑ j : Fin n, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := fun i ↦ by
    have hrow := row_error_flMatVec_le A x δ η hε hm hδ hη i
    have hcs : (∑ j : Fin n, |A i j| * |x.ofLp j|) ^ 2 ≤
        (∑ j : Fin n, |A i j| ^ 2) * ∑ j : Fin n, |x.ofLp j| ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |A i j|) (fun j ↦ |x.ofLp j|)
    have hx_sq : ∑ j : Fin n, |x.ofLp j| ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rfl
    have hrow_sq' : |(flMatVec A x δ η - A.toEuclideanLin x).ofLp i| ^ 2 ≤
        cε ^ 2 * (∑ j : Fin n, |A i j| * |x.ofLp j|) ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg _) hrow 2).trans_eq (mul_pow _ _ 2)
    calc ‖(flMatVec A x δ η - A.toEuclideanLin x).ofLp i‖ ^ 2
        = |(flMatVec A x δ η - A.toEuclideanLin x).ofLp i| ^ 2 := by rw [Real.norm_eq_abs]
      _ ≤ cε ^ 2 * (∑ j : Fin n, |A i j| * |x.ofLp j|) ^ 2 := hrow_sq'
      _ ≤ cε ^ 2 * ((∑ j : Fin n, |A i j| ^ 2) * ‖x‖ ^ 2) := by
          rw [hx_sq] at hcs
          gcongr
      _ = cε ^ 2 * (∑ j : Fin n, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
          simp only [Real.norm_eq_abs]
          ring
  have hsum_sq : ∑ i : Fin n, ‖(flMatVec A x δ η - A.toEuclideanLin x).ofLp i‖ ^ 2 ≤
      cε ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
    calc ∑ i : Fin n, ‖(flMatVec A x δ η - A.toEuclideanLin x).ofLp i‖ ^ 2
        ≤ ∑ i : Fin n, cε ^ 2 * (∑ j : Fin n, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hrow_sq i
      _ = cε ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hfrob : Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) ≤ Real.sqrt n * ‖A‖ := by
    have hrank := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul A).2
    have hrn : (A.rank : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast A.rank_le_height
    exact hrank.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrn) (norm_nonneg A))
  have hfrob_sq : ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 ≤ (Real.sqrt n * ‖A‖) ^ 2 :=
    (Real.sqrt_le_iff.mp hfrob).2
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc ∑ i : Fin n, ‖(flMatVec A x δ η - A.toEuclideanLin x).ofLp i‖ ^ 2
      ≤ cε ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := hsum_sq
    _ ≤ cε ^ 2 * (Real.sqrt n * ‖A‖) ^ 2 * ‖x‖ ^ 2 := by gcongr
    _ = (cε * Real.sqrt n * ‖A‖ * ‖x‖) ^ 2 := by ring

/-- Linear-plus-quadratic sparse matrix-vector error bound:
`‖flMatVec A x δ η - A.toEuclideanLin x‖ ≤ ((m * √n) * ε + √n * binomQuadRem m ε) * ‖A‖ * ‖x‖`. -/
theorem norm_flMatVec_sub_le_linear_quad {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ η : Fin n → Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hm : ∀ i, (rowSupport A i).card ≤ m)
    (hδ : ∀ i j, |δ i j| ≤ ε) (hη : ∀ i j, |η i j| ≤ ε) :
    ‖flMatVec A x δ η - A.toEuclideanLin x‖ ≤
      ((m : ℝ) * Real.sqrt n * ε + Real.sqrt n * FloatingPoint.binomQuadRem m ε) *
        ‖A‖ * ‖x‖ := by
  have hmv := norm_flMatVec_sub_le A x δ η hε hm hδ hη
  rw [FloatingPoint.one_add_pow_sub_one_eq_add_binomQuadRem] at hmv
  refine hmv.trans_eq ?_
  ring

/-- Asymptotic $O(\epsilon^2)$ remainder bound for sparse matrix-vector multiplication:
if every row of `A` has at most `m` nonzeros, the excess of
`‖flMatVec A x (δ ε) (η ε) - A.toEuclideanLin x‖` above `ε * (m * √n) * ‖A‖ * ‖x‖`
is `O(ε^2)` as `ε → 0⁺`. -/
theorem isBigO_flMatVec_sub {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ η : ℝ → Fin n → Fin n → ℝ)
    (hm : ∀ i, (rowSupport A i).card ≤ m)
    (hδ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |δ ε i j| ≤ ε)
    (hη : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |η ε i j| ≤ ε) :
    (fun ε : ℝ ↦ max 0
      (‖flMatVec A x (δ ε) (η ε) - A.toEuclideanLin x‖ -
        ε * ((m : ℝ) * Real.sqrt n) * ‖A‖ * ‖x‖))
      =O[𝓝[≥] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  set C : ℝ := Real.sqrt n * FloatingPoint.binomQuadCoeff m 1 * ‖A‖ * ‖x‖
  have hC : 0 ≤ C := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (FloatingPoint.binomQuadCoeff_nonneg m zero_le_one)) (norm_nonneg A)) (norm_nonneg x)
  refine FloatingPoint.isBigO_mul_sq_of_nonneg_of_le_one (C := C) fun ε hε hε1 ↦ ?_
  rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le (mul_nonneg hC (sq_nonneg ε)) ?_
  have hmv := norm_flMatVec_sub_le_linear_quad A x (δ ε) (η ε) hε hm (hδ ε hε) (hη ε hε)
  rw [FloatingPoint.binomQuadRem_eq_binomQuadCoeff_mul_sq] at hmv
  have hmono : FloatingPoint.binomQuadCoeff m ε ≤ FloatingPoint.binomQuadCoeff m 1 :=
    FloatingPoint.binomQuadCoeff_mono_right m hε hε1
  have hterm : Real.sqrt n * (FloatingPoint.binomQuadCoeff m ε * ε ^ 2) * ‖A‖ * ‖x‖ ≤
      C * ε ^ 2 := by
    calc Real.sqrt n * (FloatingPoint.binomQuadCoeff m ε * ε ^ 2) * ‖A‖ * ‖x‖
        = Real.sqrt n * FloatingPoint.binomQuadCoeff m ε * ‖A‖ * ‖x‖ * ε ^ 2 := by ring
      _ ≤ Real.sqrt n * FloatingPoint.binomQuadCoeff m 1 * ‖A‖ * ‖x‖ * ε ^ 2 := by
          gcongr
      _ = C * ε ^ 2 := by simp only [C]
  linarith

end SparseMatVec

/-! ### Non-vacuity witnesses on `Fin 2` -/

section NonVacuity

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: there exist nontrivial `x, y, a, A, ε > 0`
and bounded rounding perturbations `δ, η` such that the AXPY, inner-product, and sparse
matrix-vector rounding errors are all strictly positive and satisfy the exact upper bounds. -/
theorem exists_vectorRounding_witness_fin_two :
    ∃ (x y : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (ε : ℝ) (δ₁ η₁ : Fin 2 → ℝ) (δ₂ η₂ : Fin 2 → Fin 2 → ℝ),
      0 < ε ∧ x ≠ 0 ∧ y ≠ 0 ∧ a ≠ 0 ∧ A ≠ 0 ∧
      (∀ i, |δ₁ i| ≤ ε ∧ |η₁ i| ≤ ε) ∧
      (∀ i j, |δ₂ i j| ≤ ε ∧ |η₂ i j| ≤ ε) ∧
      0 < ‖flAxpy x a y δ₁ η₁ - (x + a • y)‖ ∧
      ‖flAxpy x a y δ₁ η₁ - (x + a • y)‖ ≤ ε * (‖x‖ + 2 * |a| * ‖y‖) + ε ^ 2 * |a| * ‖y‖ ∧
      0 < |flInner x y δ₁ η₁ - ⟪x, y⟫_ℝ| ∧
      |flInner x y δ₁ η₁ - ⟪x, y⟫_ℝ| ≤
        ((2 : ℝ) * ε + FloatingPoint.binomQuadRem 2 ε) * ‖x‖ * ‖y‖ ∧
      0 < ‖flMatVec A x δ₂ η₂ - A.toEuclideanLin x‖ ∧
      ‖flMatVec A x δ₂ η₂ - A.toEuclideanLin x‖ ≤ ((1 + ε) ^ 2 - 1) * Real.sqrt 2 * ‖A‖ * ‖x‖ := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let a : ℝ := 2
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let ε : ℝ := 1 / 8
  let δ₁ : Fin 2 → ℝ := fun _ ↦ 1 / 8
  let η₁ : Fin 2 → ℝ := fun _ ↦ 1 / 8
  let δ₂ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 8
  let η₂ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 8
  refine ⟨x, y, a, A, ε, δ₁, η₁, δ₂, η₂, by norm_num, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro hx
    have h0 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) hx) 0
    simp [x] at h0
  · intro hy
    have h0 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) hy) 0
    simp [y] at h0
  · intro hA
    have h00 := congr_fun (congr_fun hA 0) 0
    simp [A] at h00
  · intro i
    norm_num [δ₁, η₁, ε]
  · intro i j
    norm_num [δ₂, η₂, ε]
  · refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hc := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 0
    simp [flAxpy, x, y, a, δ₁, η₁] at hc
    norm_num at hc
  · exact norm_flAxpy_sub_le x a y δ₁ η₁ (by norm_num [ε]) (fun i ↦ by norm_num [δ₁, ε])
      (fun i ↦ by norm_num [η₁, ε])
  · have heq : flInner x y δ₁ η₁ - ⟪x, y⟫_ℝ = 17 / 64 := by
      have hin : ⟪x, y⟫_ℝ = 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [x, y]
      have hfl : flInner x y δ₁ η₁ = 81 / 64 := by
        rw [flInner_def, FloatingPoint.flDot_def, FloatingPoint.flSum_succ_succ]
        have hinit : Fin.init (fun i : Fin 2 ↦ x.ofLp i * y.ofLp i * (1 + δ₁ i)) =
            fun _ : Fin 1 ↦ (9 / 8 : ℝ) := by
          ext i
          fin_cases i
          simp only [Fin.init_def, x, y, δ₁]
          norm_num
        rw [hinit, FloatingPoint.flSum_one]
        change ((9 / 8 : ℝ) + x.ofLp (Fin.last 1) * y.ofLp (Fin.last 1) *
          (1 + δ₁ (Fin.last 1))) * (1 + η₁ (Fin.last 1)) = 81 / 64
        have hx1 : x.ofLp (Fin.last 1) = 1 := rfl
        have hy1 : y.ofLp (Fin.last 1) = 0 := rfl
        have hη1 : η₁ (Fin.last 1) = 1 / 8 := rfl
        rw [hx1, hy1, hη1]
        norm_num
      rw [hfl, hin]
      norm_num
    rw [heq]
    norm_num
  · exact abs_flInner_sub_le x y δ₁ η₁ (by norm_num [ε]) (fun i ↦ by norm_num [δ₁, ε])
      (fun i ↦ by norm_num [η₁, ε])
  · refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hc := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 0
    have hsupp : rowSupport A 0 = {0} := by
      ext j
      fin_cases j <;> simp [A]
    have hfl0 : (flMatVec A x δ₂ η₂).ofLp 0 = 9 / 8 := by
      rw [flMatVec_apply]
      dsimp only
      have hcard : (rowSupport A 0).card = 1 := by rw [hsupp, Finset.card_singleton]
      let fA : Fin (rowSupport A 0).card → ℝ :=
        fun k ↦ A 0 ((rowSupport A 0).orderEmbOfFin rfl k)
      let fx : Fin (rowSupport A 0).card → ℝ :=
        fun k ↦ x.ofLp ((rowSupport A 0).orderEmbOfFin rfl k)
      let fδ : Fin (rowSupport A 0).card → ℝ :=
        fun k ↦ δ₂ 0 ((rowSupport A 0).orderEmbOfFin rfl k)
      let fη : Fin (rowSupport A 0).card → ℝ :=
        fun k ↦ η₂ 0 ((rowSupport A 0).orderEmbOfFin rfl k)
      have hdot : ∀ {c : ℕ} (hc1 : c = 1) (g₁ g₂ g₃ g₄ : Fin c → ℝ)
          (hpos : 0 < c),
          g₁ ⟨0, hpos⟩ = 1 → g₂ ⟨0, hpos⟩ = 1 → g₃ ⟨0, hpos⟩ = 1 / 8 →
          FloatingPoint.flDot g₁ g₂ g₃ g₄ = 9 / 8 := by
        intro c hc1 g₁ g₂ g₃ g₄ hpos h1 h2 h3
        subst hc1
        rw [FloatingPoint.flDot_def, FloatingPoint.flSum_one]
        change g₁ ⟨0, hpos⟩ * g₂ ⟨0, hpos⟩ * (1 + g₃ ⟨0, hpos⟩) = 9 / 8
        rw [h1, h2, h3]
        norm_num
      have hpos : 0 < (rowSupport A 0).card := by omega
      have he0 : ((rowSupport A 0).orderEmbOfFin rfl ⟨0, hpos⟩ : Fin 2) = 0 := by
        have hmem := (rowSupport A 0).orderEmbOfFin_mem rfl ⟨0, hpos⟩
        exact Finset.mem_singleton.mp (hsupp ▸ hmem)
      refine hdot hcard fA fx fδ fη hpos ?_ ?_ ?_
      · change A 0 ((rowSupport A 0).orderEmbOfFin rfl ⟨0, hpos⟩) = 1
        rw [he0]
        simp [A]
      · change x.ofLp ((rowSupport A 0).orderEmbOfFin rfl ⟨0, hpos⟩) = 1
        rw [he0]
        simp [x]
      · change δ₂ 0 ((rowSupport A 0).orderEmbOfFin rfl ⟨0, hpos⟩) = 1 / 8
        rw [he0]
    simp only [PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      A, Matrix.one_apply_eq, x] at hc
    rw [hfl0] at hc
    norm_num at hc
  · exact norm_flMatVec_sub_le A x δ₂ η₂ (by norm_num [ε])
      (fun i ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2))
      (fun i j ↦ by norm_num [δ₂, ε]) (fun i j ↦ by norm_num [η₂, ε])

end NonVacuity

end Papers.arxiv_2409_16796
