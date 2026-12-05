module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rothkopf, W. A. Horowitz, Jan
   Nordström, "Exact symmetry conservation and automatic mesh refinement in discrete initial
   boundary value problems", arXiv:2404.18676, https://arxiv.org/abs/2404.18676, DOI:
   https://doi.org/10.1016/j.jcp.2024.113686. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Spacetime Metric, Induced Metric Pullback, Poincaré Invariance, and BVP Lagrangians

Metric geometry, Lorentz/Poincaré transformations, pullback identities, `(1+1)`D reductions,
large-tension asymptotics, and Fréchet/partial derivatives for Rothkopf, Horowitz, and Nordström
(`arXiv:2404.18676`, Sections 2.1 and 4.1).

## Main declarations

- **Minkowski & inverse metrics**: `minkowskiMetric`, `minkowskiInvMetric`, `minkowskiMetric_def`,
  `minkowskiMetric_apply`, `minkowskiMetric_isSymm`, `minkowskiMetric_det`,
  `minkowskiMetric_det_neg_of_odd`, `minkowskiMetric_det_one`, `minkowskiMetric_det_three`,
  `minkowskiMetric_mul_inv`, `minkowskiMetric_inv`.
- **Induced metric & pullback**: `inducedMetric`, `inducedMetric_def`, `inducedMetric_apply`,
  `inducedMetric_isSymm`, `inducedMetric_det`, `inducedMetric_det_neg`,
  `sqrt_neg_inducedMetric_det`, `inducedMetric_inv`, `inducedMetric_adjugate`,
  `dotProduct_inv_eq_inducedMetric_inv`, `det_mul_dotProduct_inv_eq_adjugate`.
- **Lorentz & Poincaré transformations**: `IsLorentzTransform`, `isLorentzTransform_id`,
  `isLorentzTransform_mul`, `isLorentzTransform_det_sq`,
  `inducedMetric_mul_left_of_isLorentzTransform`, `poincareTransform`,
  `hasFDerivAt_poincareTransform`, `jacobianMatrix`, `jacobianMatrix_poincareTransform`,
  `det_jacobianMatrix_poincareTransform`, `inducedMetric_jacobianMatrix_poincareTransform`,
  `mat2`, `lorentzBoost1p1`, `isLorentzTransform_lorentzBoost1p1`, `det_lorentzBoost1p1`,
  `lorentzBoost1p1_one_ne_one`, `lorentzBoost3p1`, `isLorentzTransform_lorentzBoost3p1`,
  `det_lorentzBoost3p1`, `lorentzBoost3p1_one_ne_one`.
- **Lagrangians, reductions, `T → ∞` limit & derivatives**: `stdFieldLagrangian`,
  `novelSqrtBVPLagrangian`, `novelSquaredBVPLagrangian`,
  `novelSqrtBVPLagrangian_eq_stdFTactionbacksqrt`, `novelSqrtBVPLagrangian_poincare_invariant`,
  `novelSquaredBVPLagrangian_poincare_invariant`, `inducedMetric_1p1_det`,
  `inducedMetric_1p1_adjugate`, `novelSqrtBVPLagrangian_1p1_wave`,
  `novelSquaredBVPLagrangian_1p1_wave_trivialX`, `tendsto_novelSquaredBVPLagrangian_atTop`,
  `tendsto_novelSquaredBVPLagrangian_1p1_trivialX_atTop`, `det_add_vecMulVec`,
  `inducedMetricFDeriv`, `novelSquaredBVPJDeriv`, `novelSquaredBVPdφDeriv`,
  `hasFDerivAt_novelSquaredBVPLagrangian_J`, `hasFDerivAt_novelSquaredBVPLagrangian_dφ`,
  `hasFDerivAt_novelSquaredBVPLagrangian`, `hasFDerivAt_novelSquaredBVPLagrangian_full`, and
  `hasDerivAt_novelSquaredBVPLagrangian_1p1_wave_trivialX_{td,tp,pd,pp}`.

## Source correspondence

- `main.tex` (Sec. 2.1 lines 360–530, Sec. 4.1 lines 788–875,
  strictly before `\end{document}` at line 1303):
  - Footnote `\label{sec:fnG}` (line 373) & `\label{eq:stdWPaction}` (lines 392–394):
    `minkowskiMetric`, `minkowskiInvMetric`, `minkowskiMetric_det`,
    `minkowskiMetric_det_neg_of_odd`, `minkowskiMetric_det_one`, `minkowskiMetric_det_three`,
    `stdFieldLagrangian_minkowski_wave`.
  - `\label{eq:stdFTaction}`–`\label{eq:novelaction}` (lines 388–458): `stdFieldLagrangian`,
    `inducedMetric`, `sqrt_neg_inducedMetric_det`, `dotProduct_inv_eq_inducedMetric_inv`,
    `det_mul_dotProduct_inv_eq_adjugate`, `novelSqrtBVPLagrangian_eq_stdFTactionbacksqrt`,
    `novelSqrtBVPLagrangian`.
  - Poincaré invariance (line 464) & `\label{eq:novelactionE}` (line 497): `IsLorentzTransform`,
    `poincareTransform`, `jacobianMatrix`, `novelSqrtBVPLagrangian_poincare_invariant`,
    `novelSquaredBVPLagrangian_poincare_invariant`, `lorentzBoost1p1`, `lorentzBoost3p1`,
    `novelSquaredBVPLagrangian`.
  - `\label{eq:fulldetg}`–`\label{eq:novelactionE1p1}` (lines 796–860): `inducedMetric_1p1_det`,
    `inducedMetric_1p1_adjugate`, `novelSqrtBVPLagrangian_1p1_wave`,
    `novelSquaredBVPLagrangian_1p1_wave_trivialX`, `tendsto_novelSquaredBVPLagrangian_atTop`,
    `tendsto_novelSquaredBVPLagrangian_1p1_trivialX_atTop`,
    `hasFDerivAt_novelSquaredBVPLagrangian`,
    `hasDerivAt_novelSquaredBVPLagrangian_1p1_wave_trivialX_{td,tp,pd,pp}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_18676

open Matrix Filter Topology
open scoped Matrix.Norms.Operator

/-! ### 1. Minkowski and Inverse Metrics -/

section MinkowskiMetric

/-- Diagonal `(d + 1)`-dimensional Minkowski metric `diag(c^2, -1, ..., -1)`. -/
def minkowskiMetric (d : ℕ) (c : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.diagonal fun μ ↦ if μ = 0 then c ^ 2 else -1

/-- Definitional unfolding lemma for `minkowskiMetric`. -/
lemma minkowskiMetric_def (d : ℕ) (c : ℝ) :
    minkowskiMetric d c = Matrix.diagonal fun μ ↦ if μ = 0 then c ^ 2 else -1 := rfl

/-- Entrywise evaluation of `minkowskiMetric`. -/
@[simp, grind =]
lemma minkowskiMetric_apply (d : ℕ) (c : ℝ) (μ ν : Fin (d + 1)) :
    minkowskiMetric d c μ ν = if μ = ν then (if μ = 0 then c ^ 2 else -1) else 0 :=
  Matrix.diagonal_apply _ μ ν

/-- The `(0, 0)` entry of `minkowskiMetric d c` equals `c ^ 2`. -/
lemma minkowskiMetric_zero_zero (d : ℕ) (c : ℝ) : minkowskiMetric d c 0 0 = c ^ 2 := by simp

/-- Each spatial diagonal entry of `minkowskiMetric d c` equals `-1`. -/
lemma minkowskiMetric_succ_succ (d : ℕ) (c : ℝ) (i : Fin d) :
    minkowskiMetric d c i.succ i.succ = -1 := by simp [Fin.succ_ne_zero]

/-- `minkowskiMetric` is invariant under transpose. -/
@[simp, grind =]
lemma minkowskiMetric_transpose (d : ℕ) (c : ℝ) : (minkowskiMetric d c)ᵀ = minkowskiMetric d c :=
  Matrix.diagonal_transpose _

/-- `minkowskiMetric` is symmetric. -/
theorem minkowskiMetric_isSymm (d : ℕ) (c : ℝ) : (minkowskiMetric d c).IsSymm :=
  minkowskiMetric_transpose d c

/-- Determinant of `minkowskiMetric d c`: `(-1) ^ d * c ^ 2`. -/
theorem minkowskiMetric_det (d : ℕ) (c : ℝ) : (minkowskiMetric d c).det = (-1 : ℝ) ^ d * c ^ 2 := by
  rw [minkowskiMetric_def, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp [Fin.succ_ne_zero, mul_comm]

/-- For `c ≠ 0`, `minkowskiMetric d c` has nonzero determinant. -/
theorem minkowskiMetric_det_ne_zero {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (minkowskiMetric d c).det ≠ 0 := by
  rw [minkowskiMetric_det]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hc)

/-- For `c ≠ 0`, `(minkowskiMetric d c).det` is a unit in `ℝ`. -/
theorem isUnit_minkowskiMetric_det {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    IsUnit (minkowskiMetric d c).det := (minkowskiMetric_det_ne_zero hc).isUnit

/-- When `d` is odd and `c ≠ 0`, `(minkowskiMetric d c).det < 0`. -/
theorem minkowskiMetric_det_neg_of_odd {d : ℕ} {c : ℝ} (hd : Odd d) (hc : c ≠ 0) :
    (minkowskiMetric d c).det < 0 := by
  rw [minkowskiMetric_det, hd.neg_one_pow]; nlinarith [sq_pos_of_ne_zero hc]

/-- Specialization of `minkowskiMetric_det` to `(1+1)` dimensions. -/
theorem minkowskiMetric_det_one (c : ℝ) : (minkowskiMetric 1 c).det = -c ^ 2 := by
  rw [minkowskiMetric_det]; ring

/-- Specialization of `minkowskiMetric_det` to `(3+1)` dimensions. -/
theorem minkowskiMetric_det_three (c : ℝ) : (minkowskiMetric 3 c).det = -c ^ 2 := by
  rw [minkowskiMetric_det]; ring

/-- For odd `d` and `0 ≤ c`, `√(-det (minkowskiMetric d c)) = c`. -/
theorem sqrt_neg_minkowskiMetric_det_of_odd {d : ℕ} {c : ℝ} (hd : Odd d) (hc : 0 ≤ c) :
    Real.sqrt (-(minkowskiMetric d c).det) = c := by
  rw [minkowskiMetric_det, hd.neg_one_pow, neg_one_mul, neg_neg, Real.sqrt_sq hc]

/-- Diagonal `(d + 1)`-dimensional inverse Minkowski metric `diag((c^2)⁻¹, -1, ..., -1)`. -/
noncomputable def minkowskiInvMetric (d : ℕ) (c : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.diagonal fun μ ↦ if μ = 0 then (c ^ 2)⁻¹ else -1

/-- Definitional unfolding lemma for `minkowskiInvMetric`. -/
lemma minkowskiInvMetric_def (d : ℕ) (c : ℝ) :
    minkowskiInvMetric d c = Matrix.diagonal fun μ ↦ if μ = 0 then (c ^ 2)⁻¹ else -1 := rfl

/-- Entrywise evaluation of `minkowskiInvMetric`. -/
@[simp, grind =]
lemma minkowskiInvMetric_apply (d : ℕ) (c : ℝ) (μ ν : Fin (d + 1)) :
    minkowskiInvMetric d c μ ν = if μ = ν then (if μ = 0 then (c ^ 2)⁻¹ else -1) else 0 :=
  Matrix.diagonal_apply _ μ ν

/-- `minkowskiInvMetric` is invariant under transpose. -/
@[simp, grind =]
lemma minkowskiInvMetric_transpose (d : ℕ) (c : ℝ) :
    (minkowskiInvMetric d c)ᵀ = minkowskiInvMetric d c := Matrix.diagonal_transpose _

/-- `minkowskiInvMetric` is symmetric. -/
theorem minkowskiInvMetric_isSymm (d : ℕ) (c : ℝ) : (minkowskiInvMetric d c).IsSymm :=
  minkowskiInvMetric_transpose d c

/-- Right-inverse identity `minkowskiMetric d c * minkowskiInvMetric d c = 1` for `c ≠ 0`. -/
@[simp]
theorem minkowskiMetric_mul_inv {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    minkowskiMetric d c * minkowskiInvMetric d c = 1 := by
  ext μ ν
  rw [minkowskiMetric_def, minkowskiInvMetric_def, Matrix.diagonal_mul_diagonal]
  by_cases h : μ = ν <;> simp [h, Matrix.one_apply]
  split_ifs <;> simp [hc]

/-- Left-inverse identity `minkowskiInvMetric d c * minkowskiMetric d c = 1` for `c ≠ 0`. -/
@[simp]
theorem minkowskiInvMetric_mul {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    minkowskiInvMetric d c * minkowskiMetric d c = 1 := by
  ext μ ν
  rw [minkowskiMetric_def, minkowskiInvMetric_def, Matrix.diagonal_mul_diagonal]
  by_cases h : μ = ν <;> simp [h, Matrix.one_apply]
  split_ifs <;> simp [hc]

/-- Explicit matrix inverse `(minkowskiMetric d c)⁻¹ = minkowskiInvMetric d c` for `c ≠ 0`. -/
theorem minkowskiMetric_inv {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (minkowskiMetric d c)⁻¹ = minkowskiInvMetric d c :=
  Matrix.inv_eq_right_inv (minkowskiMetric_mul_inv hc)

/-- Quadratic form of `minkowskiInvMetric d c` on covectors `v : Fin (d + 1) → ℝ`. -/
theorem dotProduct_minkowskiInvMetric_mulVec (d : ℕ) (c : ℝ) (v : Fin (d + 1) → ℝ) :
    v ⬝ᵥ (minkowskiInvMetric d c *ᵥ v) = (c ^ 2)⁻¹ * v 0 ^ 2 - ∑ i : Fin d, v i.succ ^ 2 := by
  rw [minkowskiInvMetric_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_succ, ↓reduceIte,
    Fin.succ_ne_zero]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

end MinkowskiMetric

/-! ### 2. Induced Metric and Pullback Calculus -/

section InducedMetric

/-- Induced metric `g = Jᵀ * G * J` on parameter space from ambient metric `G` and Jacobian `J`. -/
def inducedMetric {d : ℕ} (G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Jᵀ * G * J

/-- Definitional unfolding lemma for `inducedMetric`. -/
lemma inducedMetric_def {d : ℕ} (G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    inducedMetric G J = Jᵀ * G * J := rfl

/-- Entrywise expansion `g_{ab} = ∑ μ ν, G_{μν} J^μ_a J^ν_b`. -/
@[simp, grind =]
lemma inducedMetric_apply {d : ℕ} (G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (a b : Fin (d + 1)) :
    inducedMetric G J a b = ∑ μ, ∑ ν, G μ ν * J μ a * J ν b := by
  simp only [inducedMetric_def, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring

/-- Transpose of `inducedMetric G J` equals `inducedMetric Gᵀ J`. -/
@[simp]
lemma inducedMetric_transpose {d : ℕ} (G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    (inducedMetric G J)ᵀ = inducedMetric Gᵀ J := by
  simp [inducedMetric_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Symmetry of `G` passes to `inducedMetric G J`. -/
theorem inducedMetric_isSymm {d : ℕ} {G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hG : G.IsSymm) : (inducedMetric G J).IsSymm := by
  rw [Matrix.IsSymm, inducedMetric_transpose, hG]

/-- Determinant of `inducedMetric G J`: `det (Jᵀ * G * J) = det G * (det J) ^ 2`. -/
theorem inducedMetric_det {d : ℕ} (G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    (inducedMetric G J).det = G.det * J.det ^ 2 := by
  rw [inducedMetric_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

/-- Invertibility of `det G` and `det J` implies invertibility of `det (inducedMetric G J)`. -/
theorem isUnit_inducedMetric_det {d : ℕ} {G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hG : IsUnit G.det) (hJ : IsUnit J.det) : IsUnit (inducedMetric G J).det := by
  rw [inducedMetric_det]; exact hG.mul (hJ.pow 2)

/-- Nonpositivity of `det G` passes to `det (inducedMetric G J)`. -/
theorem inducedMetric_det_nonpos {d : ℕ} {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hG : G.det ≤ 0) (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    (inducedMetric G J).det ≤ 0 := by
  rw [inducedMetric_det]; exact mul_nonpos_of_nonpos_of_nonneg hG (sq_nonneg _)

/-- Strict negativity of `det G` and `det J ≠ 0` imply `det (inducedMetric G J) < 0`. -/
theorem inducedMetric_det_neg {d : ℕ} {G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hG : G.det < 0) (hJ : J.det ≠ 0) : (inducedMetric G J).det < 0 := by
  rw [inducedMetric_det]; exact mul_neg_of_neg_of_pos hG (sq_pos_of_ne_zero hJ)

/-- Volume-element pullback identity `√(-det (inducedMetric G J)) = |det J| * √(-det G)`. -/
theorem sqrt_neg_inducedMetric_det {d : ℕ} (G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Real.sqrt (-(inducedMetric G J).det) = |J.det| * Real.sqrt (-G.det) := by
  rw [inducedMetric_det]
  have hsq : -(G.det * J.det ^ 2) = J.det ^ 2 * (-G.det) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Right-inverse identity for `inducedMetric G J` when `det G` and `det J` are units. -/
theorem inducedMetric_mul_inv {d : ℕ} {G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hG : IsUnit G.det) (hJ : IsUnit J.det) :
    inducedMetric G J * (J⁻¹ * G⁻¹ * (Jᵀ)⁻¹) = 1 := by
  have hJT : IsUnit Jᵀ.det := Matrix.isUnit_det_transpose J hJ
  calc
    inducedMetric G J * (J⁻¹ * G⁻¹ * (Jᵀ)⁻¹)
        = Jᵀ * G * (J * J⁻¹) * G⁻¹ * (Jᵀ)⁻¹ := by simp only [inducedMetric_def, Matrix.mul_assoc]
    _ = Jᵀ * (G * G⁻¹) * (Jᵀ)⁻¹ := by
          rw [Matrix.mul_nonsing_inv J hJ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Jᵀ * (Jᵀ)⁻¹ := by rw [Matrix.mul_nonsing_inv G hG, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv Jᵀ hJT

/-- Inverse of the induced metric: `(Jᵀ * G * J)⁻¹ = J⁻¹ * G⁻¹ * (Jᵀ)⁻¹`. -/
theorem inducedMetric_inv {d : ℕ} {G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hG : IsUnit G.det) (hJ : IsUnit J.det) : (inducedMetric G J)⁻¹ = J⁻¹ * G⁻¹ * (Jᵀ)⁻¹ :=
  Matrix.inv_eq_right_inv (inducedMetric_mul_inv hG hJ)

/-- Adjugate of the induced metric: `adj (Jᵀ * G * J) = adj J * adj G * (adj J)ᵀ`. -/
theorem inducedMetric_adjugate {d : ℕ} (G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    (inducedMetric G J).adjugate = J.adjugate * G.adjugate * J.adjugateᵀ := by
  rw [inducedMetric_def, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
    Matrix.adjugate_transpose, Matrix.mul_assoc]

/-- Adjugate-inverse relation `(inducedMetric G J).adjugate = det g • g⁻¹` when invertible. -/
theorem inducedMetric_adjugate_eq_det_smul_inv {d : ℕ}
    {G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hG : IsUnit G.det) (hJ : IsUnit J.det) :
    (inducedMetric G J).adjugate = (inducedMetric G J).det • (inducedMetric G J)⁻¹ :=
  Matrix.adjugate_eq_det_smul_of_mul_eq_one
    (Matrix.mul_nonsing_inv _ (isUnit_inducedMetric_det hG hJ))

/-- Coordinate-invariance pullback identity `v ⬝ᵥ (G⁻¹ *ᵥ v) = (Jᵀ *ᵥ v) ⬝ᵥ (g⁻¹ *ᵥ (Jᵀ *ᵥ v))`. -/
theorem dotProduct_inv_eq_inducedMetric_inv {d : ℕ}
    {G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hG : IsUnit G.det) (hJ : IsUnit J.det)
    (v : Fin (d + 1) → ℝ) :
    v ⬝ᵥ (G⁻¹ *ᵥ v) = (Jᵀ *ᵥ v) ⬝ᵥ ((inducedMetric G J)⁻¹ *ᵥ (Jᵀ *ᵥ v)) := by
  have hJT : IsUnit Jᵀ.det := Matrix.isUnit_det_transpose J hJ
  have hmid : J * (inducedMetric G J)⁻¹ * Jᵀ = G⁻¹ := by
    rw [inducedMetric_inv hG hJ]
    calc
      J * (J⁻¹ * G⁻¹ * (Jᵀ)⁻¹) * Jᵀ = (J * J⁻¹) * G⁻¹ * ((Jᵀ)⁻¹ * Jᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = G⁻¹ := by
            rw [Matrix.mul_nonsing_inv J hJ, Matrix.nonsing_inv_mul Jᵀ hJT,
              Matrix.one_mul, Matrix.mul_one]
  calc
    v ⬝ᵥ (G⁻¹ *ᵥ v) = v ⬝ᵥ ((J * (inducedMetric G J)⁻¹ * Jᵀ) *ᵥ v) := by rw [hmid]
    _ = v ⬝ᵥ (J *ᵥ ((inducedMetric G J)⁻¹ *ᵥ (Jᵀ *ᵥ v))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (v ᵥ* J) ⬝ᵥ ((inducedMetric G J)⁻¹ *ᵥ (Jᵀ *ᵥ v)) := Matrix.dotProduct_mulVec _ _ _
    _ = (Jᵀ *ᵥ v) ⬝ᵥ ((inducedMetric G J)⁻¹ *ᵥ (Jᵀ *ᵥ v)) := by rw [Matrix.mulVec_transpose]

/-- Adjugate pullback identity `det g * (v ⬝ᵥ (G⁻¹ *ᵥ v)) = (Jᵀ *ᵥ v) ⬝ᵥ (adj g *ᵥ (Jᵀ *ᵥ v))`. -/
theorem det_mul_dotProduct_inv_eq_adjugate {d : ℕ}
    {G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hG : IsUnit G.det) (hJ : IsUnit J.det)
    (v : Fin (d + 1) → ℝ) :
    (inducedMetric G J).det * (v ⬝ᵥ (G⁻¹ *ᵥ v)) =
      (Jᵀ *ᵥ v) ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ (Jᵀ *ᵥ v)) := by
  rw [dotProduct_inv_eq_inducedMetric_inv hG hJ v, ← smul_eq_mul, ← dotProduct_smul,
    ← Matrix.smul_mulVec, ← inducedMetric_adjugate_eq_det_smul_inv hG hJ]

end InducedMetric

/-! ### 3. Lorentz and Poincaré Transformations -/

section LorentzPoincare

/-- Predicate asserting that `Λ` is a `G`-isometry (Lorentz transformation): `Λᵀ * G * Λ = G`. -/
def IsLorentzTransform {d : ℕ} (G Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Prop :=
  Λᵀ * G * Λ = G

/-- Definitional unfolding lemma for `IsLorentzTransform`. -/
lemma isLorentzTransform_def {d : ℕ} (G Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    IsLorentzTransform G Λ = (Λᵀ * G * Λ = G) := rfl

/-- Characterization of `IsLorentzTransform` as `Λᵀ * G * Λ = G`. -/
@[simp, grind =]
lemma isLorentzTransform_iff {d : ℕ} (G Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    IsLorentzTransform G Λ ↔ Λᵀ * G * Λ = G := Iff.rfl

/-- The identity matrix is a Lorentz transformation for every metric `G`. -/
theorem isLorentzTransform_id {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    IsLorentzTransform G 1 := by simp [isLorentzTransform_iff]

/-- Composition of two `G`-Lorentz transformations is a `G`-Lorentz transformation. -/
theorem isLorentzTransform_mul {d : ℕ} {G Λ₁ Λ₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (h₁ : IsLorentzTransform G Λ₁) (h₂ : IsLorentzTransform G Λ₂) :
    IsLorentzTransform G (Λ₁ * Λ₂) := by
  rw [isLorentzTransform_iff] at h₁ h₂ ⊢
  calc
    (Λ₁ * Λ₂)ᵀ * G * (Λ₁ * Λ₂) = Λ₂ᵀ * (Λ₁ᵀ * G * Λ₁) * Λ₂ := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Λ₂ᵀ * G * Λ₂ := by rw [h₁]
    _ = G := h₂

/-- Every Lorentz transformation for a nondegenerate metric satisfies `(det Λ) ^ 2 = 1`. -/
theorem isLorentzTransform_det_sq {d : ℕ} {G Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hG : G.det ≠ 0) (hΛ : IsLorentzTransform G Λ) : Λ.det ^ 2 = 1 := by
  rw [isLorentzTransform_iff] at hΛ
  have hdet := congrArg Matrix.det hΛ
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  exact mul_left_cancel₀ hG (by linear_combination hdet)

/-- Every `G`-Lorentz transformation with `det G ≠ 0` has unit determinant. -/
theorem isLorentzTransform_isUnit_det {d : ℕ} {G Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hG : G.det ≠ 0) (hΛ : IsLorentzTransform G Λ) : IsUnit Λ.det := by
  have hsq := isLorentzTransform_det_sq hG hΛ
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hsq

/-- Inverse of a `G`-Lorentz transformation (when `det G ≠ 0`) is a `G`-Lorentz transformation. -/
theorem isLorentzTransform_inv {d : ℕ} {G Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hG : G.det ≠ 0) (hΛ : IsLorentzTransform G Λ) : IsLorentzTransform G Λ⁻¹ := by
  have hu := isLorentzTransform_isUnit_det hG hΛ
  have huT : IsUnit Λᵀ.det := Matrix.isUnit_det_transpose Λ hu
  rw [isLorentzTransform_iff] at hΛ ⊢
  calc
    (Λ⁻¹)ᵀ * G * Λ⁻¹ = (Λᵀ)⁻¹ * (Λᵀ * G * Λ) * Λ⁻¹ := by
      rw [hΛ, Matrix.transpose_nonsing_inv]
    _ = ((Λᵀ)⁻¹ * Λᵀ) * G * (Λ * Λ⁻¹) := by simp only [Matrix.mul_assoc]
    _ = G := by
      rw [Matrix.nonsing_inv_mul _ huT, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul,
        Matrix.mul_one]

/-- Left-multiplying `J` by a `G`-Lorentz transformation preserves `inducedMetric G J`. -/
theorem inducedMetric_mul_left_of_isLorentzTransform {d : ℕ}
    {G Λ J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΛ : IsLorentzTransform G Λ) :
    inducedMetric G (Λ * J) = inducedMetric G J := by
  rw [isLorentzTransform_iff] at hΛ
  calc
    inducedMetric G (Λ * J) = Jᵀ * (Λᵀ * G * Λ) * J := by
      simp only [inducedMetric_def, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Jᵀ * G * J := by rw [hΛ]

/-- Poincaré transformation `(Λ, a)` acting on coordinate maps `X : E → Fin (d + 1) → ℝ`. -/
def poincareTransform {d : ℕ} {E : Type*} (Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (a : Fin (d + 1) → ℝ) (X : E → Fin (d + 1) → ℝ) : E → Fin (d + 1) → ℝ :=
  fun ξ ↦ Λ *ᵥ X ξ + a

/-- Definitional unfolding lemma for `poincareTransform`. -/
lemma poincareTransform_def {d : ℕ} {E : Type*} (Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (a : Fin (d + 1) → ℝ) (X : E → Fin (d + 1) → ℝ) :
    poincareTransform Λ a X = fun ξ ↦ Λ *ᵥ X ξ + a := rfl

/-- Pointwise evaluation of `poincareTransform`. -/
@[simp, grind =]
lemma poincareTransform_apply {d : ℕ} {E : Type*} (Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (a : Fin (d + 1) → ℝ) (X : E → Fin (d + 1) → ℝ) (ξ : E) :
    poincareTransform Λ a X ξ = Λ *ᵥ X ξ + a := rfl

/-- The identity Poincaré transformation `(1, 0)` fixes every coordinate map. -/
@[simp]
lemma poincareTransform_id_zero {d : ℕ} {E : Type*} (X : E → Fin (d + 1) → ℝ) :
    poincareTransform (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) 0 X = X := by funext ξ; simp

/-- Composition law for Poincaré transformations on coordinate maps. -/
lemma poincareTransform_comp {d : ℕ} {E : Type*}
    (Λ₁ Λ₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (a₁ a₂ : Fin (d + 1) → ℝ)
    (X : E → Fin (d + 1) → ℝ) :
    poincareTransform Λ₁ a₁ (poincareTransform Λ₂ a₂ X) =
      poincareTransform (Λ₁ * Λ₂) (Λ₁ *ᵥ a₂ + a₁) X := by
  funext ξ; simp [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- The Fréchet derivative of `poincareTransform Λ a X` composes `DX` on the left with `Λ *ᵥ ·`. -/
theorem hasFDerivAt_poincareTransform {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (a : Fin (d + 1) → ℝ)
    {X : E → Fin (d + 1) → ℝ} {DX : E →L[ℝ] (Fin (d + 1) → ℝ)} {ξ₀ : E}
    (hX : HasFDerivAt X DX ξ₀) :
    HasFDerivAt (poincareTransform Λ a X)
      ((Matrix.mulVecLin Λ).toContinuousLinearMap.comp DX) ξ₀ := by
  let L : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
    (Matrix.mulVecLin Λ).toContinuousLinearMap
  have hL : HasFDerivAt (fun y ↦ Λ *ᵥ y + a) L (X ξ₀) := by
    simpa [L] using L.hasFDerivAt.add_const a
  simpa [poincareTransform_def, Function.comp_def] using hL.comp ξ₀ hX

/-- Differentiability of `X` at `ξ₀` implies differentiability of `poincareTransform Λ a X`. -/
theorem differentiableAt_poincareTransform {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (a : Fin (d + 1) → ℝ)
    {X : E → Fin (d + 1) → ℝ} {ξ₀ : E} (hX : DifferentiableAt ℝ X ξ₀) :
    DifferentiableAt ℝ (poincareTransform Λ a X) ξ₀ :=
  (hasFDerivAt_poincareTransform Λ a hX.hasFDerivAt).differentiableAt

/-- Directional derivative `fderiv ℝ (poincareTransform Λ a X) ξ₀ v = Λ *ᵥ fderiv ℝ X ξ₀ v`. -/
theorem fderiv_poincareTransform_apply {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (a : Fin (d + 1) → ℝ)
    {X : E → Fin (d + 1) → ℝ} {ξ₀ : E} (hX : DifferentiableAt ℝ X ξ₀) (v : E) :
    fderiv ℝ (poincareTransform Λ a X) ξ₀ v = Λ *ᵥ fderiv ℝ X ξ₀ v := by
  rw [(hasFDerivAt_poincareTransform Λ a hX.hasFDerivAt).fderiv]; simp

/-- Coordinate Jacobian matrix `J^μ_a = ∂X^μ / ∂ξ^a` of a map `X : ℝ^{d+1} → ℝ^{d+1}`. -/
noncomputable def jacobianMatrix {d : ℕ}
    (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (ξ : Fin (d + 1) → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun μ a ↦ fderiv ℝ X ξ (Pi.single a 1) μ

/-- Definitional unfolding lemma for `jacobianMatrix`. -/
lemma jacobianMatrix_def {d : ℕ}
    (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (ξ : Fin (d + 1) → ℝ) :
    jacobianMatrix X ξ = Matrix.of fun μ a ↦ fderiv ℝ X ξ (Pi.single a 1) μ := rfl

/-- Entrywise evaluation of `jacobianMatrix`. -/
@[simp, grind =]
lemma jacobianMatrix_apply {d : ℕ}
    (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (ξ : Fin (d + 1) → ℝ) (μ a : Fin (d + 1)) :
    jacobianMatrix X ξ μ a = fderiv ℝ X ξ (Pi.single a 1) μ := rfl

/-- Under a Poincaré transformation `(Λ, a)`, the Jacobian matrix transforms as `Λ * J`. -/
theorem jacobianMatrix_poincareTransform {d : ℕ}
    (Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (a : Fin (d + 1) → ℝ)
    {X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)} {ξ : Fin (d + 1) → ℝ}
    (hX : DifferentiableAt ℝ X ξ) :
    jacobianMatrix (poincareTransform Λ a X) ξ = Λ * jacobianMatrix X ξ := by
  ext μ b
  simp [jacobianMatrix_apply, fderiv_poincareTransform_apply Λ a hX, Matrix.mul_apply,
    Matrix.mulVec, dotProduct]

/-- Under a Poincaré transformation `(Λ, a)`, the Jacobian determinant scales by `Λ.det`. -/
theorem det_jacobianMatrix_poincareTransform {d : ℕ}
    (Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (a : Fin (d + 1) → ℝ)
    {X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)} {ξ : Fin (d + 1) → ℝ}
    (hX : DifferentiableAt ℝ X ξ) :
    (jacobianMatrix (poincareTransform Λ a X) ξ).det = Λ.det * (jacobianMatrix X ξ).det := by
  rw [jacobianMatrix_poincareTransform Λ a hX, Matrix.det_mul]

/-- The induced metric of a coordinate map is invariant under Poincaré transformations `(Λ, a)`
whenever `IsLorentzTransform G Λ`. -/
theorem inducedMetric_jacobianMatrix_poincareTransform {d : ℕ}
    {G Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (a : Fin (d + 1) → ℝ)
    {X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)} {ξ : Fin (d + 1) → ℝ}
    (hX : DifferentiableAt ℝ X ξ) (hΛ : IsLorentzTransform G Λ) :
    inducedMetric G (jacobianMatrix (poincareTransform Λ a X) ξ) =
      inducedMetric G (jacobianMatrix X ξ) := by
  rw [jacobianMatrix_poincareTransform Λ a hX]
  exact inducedMetric_mul_left_of_isLorentzTransform hΛ

/-- Explicit `2 × 2` real matrix constructed via `Matrix.of` from entries `(a, b, c, d)`. -/
def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

/-- Definitional unfolding lemma for `mat2`. -/
lemma mat2_def (a b c d : ℝ) :
    mat2 a b c d = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := rfl

@[simp, grind =] lemma mat2_00 (a b c d : ℝ) : mat2 a b c d 0 0 = a := rfl
@[simp, grind =] lemma mat2_01 (a b c d : ℝ) : mat2 a b c d 0 1 = b := rfl
@[simp, grind =] lemma mat2_10 (a b c d : ℝ) : mat2 a b c d 1 0 = c := rfl
@[simp, grind =] lemma mat2_11 (a b c d : ℝ) : mat2 a b c d 1 1 = d := rfl

/-- `(1+1)`-dimensional Lorentz boost with speed `c` and rapidity `η`. -/
noncomputable def lorentzBoost1p1 (c η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (Real.cosh η) (Real.sinh η / c) (c * Real.sinh η) (Real.cosh η)

/-- Definitional unfolding lemma for `lorentzBoost1p1`. -/
lemma lorentzBoost1p1_def (c η : ℝ) :
    lorentzBoost1p1 c η =
      mat2 (Real.cosh η) (Real.sinh η / c) (c * Real.sinh η) (Real.cosh η) := rfl

@[simp, grind =] lemma lorentzBoost1p1_00 (c η : ℝ) : lorentzBoost1p1 c η 0 0 = Real.cosh η := rfl
@[simp, grind =] lemma lorentzBoost1p1_01 (c η : ℝ) :
    lorentzBoost1p1 c η 0 1 = Real.sinh η / c := rfl
@[simp, grind =] lemma lorentzBoost1p1_10 (c η : ℝ) :
    lorentzBoost1p1 c η 1 0 = c * Real.sinh η := rfl
@[simp, grind =] lemma lorentzBoost1p1_11 (c η : ℝ) : lorentzBoost1p1 c η 1 1 = Real.cosh η := rfl

/-- Every `lorentzBoost1p1 c η` (`c ≠ 0`) is a `minkowskiMetric 1 c`-Lorentz transformation. -/
theorem isLorentzTransform_lorentzBoost1p1 {c : ℝ} (hc : c ≠ 0) (η : ℝ) :
    IsLorentzTransform (minkowskiMetric 1 c) (lorentzBoost1p1 c η) := by
  rw [isLorentzTransform_iff]; have hid := Real.cosh_sq_sub_sinh_sq η
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp
  all_goals linarith [hid]

/-- Determinant of `lorentzBoost1p1 c η` is `1` for `c ≠ 0`. -/
theorem det_lorentzBoost1p1 {c : ℝ} (hc : c ≠ 0) (η : ℝ) : (lorentzBoost1p1 c η).det = 1 := by
  simp [Matrix.det_fin_two]
  have hid := Real.cosh_sq_sub_sinh_sq η
  field_simp; linear_combination hid

/-- `lorentzBoost1p1 c 1` is nontrivial (`≠ 1`). -/
theorem lorentzBoost1p1_one_ne_one (c : ℝ) : lorentzBoost1p1 c 1 ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  have hgt : (1 : ℝ) < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  simp only [lorentzBoost1p1_00, Matrix.one_apply_eq] at h00; linarith

/-- `(3+1)`-dimensional Lorentz boost along the first spatial axis with speed `c`, rapidity `η`. -/
noncomputable def lorentzBoost3p1 (c η : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν ↦
    match μ, ν with
    | 0, 0 => Real.cosh η | 0, 1 => Real.sinh η / c
    | 1, 0 => c * Real.sinh η | 1, 1 => Real.cosh η
    | 2, 2 => 1 | 3, 3 => 1 | _, _ => 0

/-- Entrywise evaluation of `lorentzBoost3p1`. -/
@[simp, grind =]
lemma lorentzBoost3p1_apply (c η : ℝ) (μ ν : Fin 4) :
    lorentzBoost3p1 c η μ ν =
      match μ, ν with
      | 0, 0 => Real.cosh η | 0, 1 => Real.sinh η / c
      | 1, 0 => c * Real.sinh η | 1, 1 => Real.cosh η
      | 2, 2 => 1 | 3, 3 => 1 | _, _ => 0 := rfl

/-- Every `lorentzBoost3p1 c η` (`c ≠ 0`) is a `minkowskiMetric 3 c`-Lorentz transformation. -/
theorem isLorentzTransform_lorentzBoost3p1 {c : ℝ} (hc : c ≠ 0) (η : ℝ) :
    IsLorentzTransform (minkowskiMetric 3 c) (lorentzBoost3p1 c η) := by
  rw [isLorentzTransform_iff]; have hid := Real.cosh_sq_sub_sinh_sq η
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  all_goals field_simp
  all_goals linarith [hid]

/-- Determinant of `lorentzBoost3p1 c η` is `1` for `c ≠ 0`. -/
theorem det_lorentzBoost3p1 {c : ℝ} (hc : c ≠ 0) (η : ℝ) : (lorentzBoost3p1 c η).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succAbove]
  have hid := Real.cosh_sq_sub_sinh_sq η
  field_simp; linear_combination hid

/-- `lorentzBoost3p1 c 1` is nontrivial (`≠ 1`). -/
theorem lorentzBoost3p1_one_ne_one (c : ℝ) : lorentzBoost3p1 c 1 ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0) h
  have hgt : (1 : ℝ) < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  simp only [lorentzBoost3p1_apply, Matrix.one_apply_eq] at h00; linarith

end LorentzPoincare

/-! ### 4. Pointwise BVP Lagrangians, `(1+1)`D Reductions, and `T → ∞` Limit -/

section PointwiseLagrangians

/-- Standard scalar field Lagrangian density `√(-det G) * (1 / 2) * (dφ ⬝ᵥ (G⁻¹ *ᵥ dφ) - V φ)`. -/
noncomputable def stdFieldLagrangian {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (V : ℝ → ℝ) (φ : ℝ) (dφ : Fin (d + 1) → ℝ) : ℝ :=
  Real.sqrt (-G.det) * (1 / 2) * (dφ ⬝ᵥ (G⁻¹ *ᵥ dφ) - V φ)

/-- Definitional unfolding lemma for `stdFieldLagrangian`. -/
lemma stdFieldLagrangian_def {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (V : ℝ → ℝ) (φ : ℝ) (dφ : Fin (d + 1) → ℝ) :
    stdFieldLagrangian G V φ dφ = Real.sqrt (-G.det) * (1 / 2) * (dφ ⬝ᵥ (G⁻¹ *ᵥ dφ) - V φ) := rfl

/-- Specialization of `stdFieldLagrangian` to a flat odd-`d` Minkowski wave equation (`V = 0`). -/
theorem stdFieldLagrangian_minkowski_wave {d : ℕ} {c : ℝ}
    (hd : Odd d) (hc₀ : 0 ≤ c) (hc : c ≠ 0) (φ : ℝ) (dφ : Fin (d + 1) → ℝ) :
    stdFieldLagrangian (minkowskiMetric d c) (fun _ ↦ 0) φ dφ =
      c * (1 / 2) * ((c ^ 2)⁻¹ * dφ 0 ^ 2 - ∑ i : Fin d, dφ i.succ ^ 2) := by
  rw [stdFieldLagrangian_def, sqrt_neg_minkowskiMetric_det_of_odd hd hc₀,
    minkowskiMetric_inv hc, dotProduct_minkowskiInvMetric_mulVec, sub_zero]

/-- Novel reparameterization-invariant square-root BVP Lagrangian density (`eq:novelaction`). -/
noncomputable def novelSqrtBVPLagrangian {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (φ : ℝ) (dφ : Fin (d + 1) → ℝ) : ℝ :=
  (-T) * Real.sqrt
    ((V φ / T - 1) * (inducedMetric G J).det +
      (1 / T) * (dφ ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ dφ)))

/-- Definitional unfolding lemma for `novelSqrtBVPLagrangian`. -/
lemma novelSqrtBVPLagrangian_def {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (φ : ℝ) (dφ : Fin (d + 1) → ℝ) :
    novelSqrtBVPLagrangian G T V J φ dφ =
      (-T) * Real.sqrt
        ((V φ / T - 1) * (inducedMetric G J).det +
          (1 / T) * (dφ ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ dφ))) := rfl

/-- Novel squared BVP Lagrangian density (`eq:novelactionE`). -/
noncomputable def novelSquaredBVPLagrangian {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (φ : ℝ) (dφ : Fin (d + 1) → ℝ) : ℝ :=
  (1 / 2) *
    ((V φ / T - 1) * (inducedMetric G J).det +
      (1 / T) * (dφ ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ dφ)))

/-- Definitional unfolding lemma for `novelSquaredBVPLagrangian`. -/
lemma novelSquaredBVPLagrangian_def {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (φ : ℝ) (dφ : Fin (d + 1) → ℝ) :
    novelSquaredBVPLagrangian G T V J φ dφ =
      (1 / 2) *
        ((V φ / T - 1) * (inducedMetric G J).det +
          (1 / T) * (dφ ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ dφ))) := rfl

/-- Exact algebraic equivalence between the `eq:stdFTactionbacksqrt` coordinate-pulled-back
integrand and `novelSqrtBVPLagrangian` when `G.det < 0`, `IsUnit J.det`, and `dφS = Jᵀ *ᵥ dφX`. -/
theorem novelSqrtBVPLagrangian_eq_stdFTactionbacksqrt {d : ℕ}
    {G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {T : ℝ} {V : ℝ → ℝ}
    {φ : ℝ} {dφX dφS : Fin (d + 1) → ℝ}
    (hG : G.det < 0) (hJ : IsUnit J.det) (hdφ : dφS = Jᵀ *ᵥ dφX) :
    (-T) * Real.sqrt (1 - (1 / T) * (dφX ⬝ᵥ (G⁻¹ *ᵥ dφX) + V φ)) *
        |J.det| * Real.sqrt (-G.det) =
      novelSqrtBVPLagrangian G T V J φ dφS := by
  have hneg : 0 ≤ -(inducedMetric G J).det :=
    neg_nonneg.mpr (inducedMetric_det_nonpos hG.le J)
  have hvol : |J.det| * Real.sqrt (-G.det) = Real.sqrt (-(inducedMetric G J).det) :=
    (sqrt_neg_inducedMetric_det G J).symm
  have hadj := det_mul_dotProduct_inv_eq_adjugate hG.ne.isUnit hJ dφX
  rw [mul_assoc ((-T) * _), hvol, mul_assoc (-T),
    ← Real.sqrt_mul' (1 - (1 / T) * (dφX ⬝ᵥ (G⁻¹ *ᵥ dφX) + V φ)) hneg,
    novelSqrtBVPLagrangian_def, hdφ]
  congr 2
  calc
    (1 - (1 / T) * (dφX ⬝ᵥ (G⁻¹ *ᵥ dφX) + V φ)) * -(inducedMetric G J).det
        = (V φ * (1 / T) - 1) * (inducedMetric G J).det +
          (1 / T) * ((inducedMetric G J).det * (dφX ⬝ᵥ (G⁻¹ *ᵥ dφX))) := by ring
    _ = (V φ / T - 1) * (inducedMetric G J).det +
          (1 / T) * ((Jᵀ *ᵥ dφX) ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ (Jᵀ *ᵥ dφX))) := by
        rw [hadj, one_div, div_eq_mul_inv]

/-- Lorentz invariance of `novelSqrtBVPLagrangian` under `J ↦ Λ * J`. -/
theorem novelSqrtBVPLagrangian_lorentz_invariant {d : ℕ}
    {G Λ J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (T : ℝ) (V : ℝ → ℝ) (φ : ℝ)
    (dφ : Fin (d + 1) → ℝ) (hΛ : IsLorentzTransform G Λ) :
    novelSqrtBVPLagrangian G T V (Λ * J) φ dφ = novelSqrtBVPLagrangian G T V J φ dφ := by
  simp only [novelSqrtBVPLagrangian_def, inducedMetric_mul_left_of_isLorentzTransform hΛ]

/-- Lorentz invariance of `novelSquaredBVPLagrangian` under `J ↦ Λ * J`. -/
theorem novelSquaredBVPLagrangian_lorentz_invariant {d : ℕ}
    {G Λ J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (T : ℝ) (V : ℝ → ℝ) (φ : ℝ)
    (dφ : Fin (d + 1) → ℝ) (hΛ : IsLorentzTransform G Λ) :
    novelSquaredBVPLagrangian G T V (Λ * J) φ dφ = novelSquaredBVPLagrangian G T V J φ dφ := by
  simp only [novelSquaredBVPLagrangian_def, inducedMetric_mul_left_of_isLorentzTransform hΛ]

/-- Full Poincaré invariance of `novelSqrtBVPLagrangian` evaluated at `jacobianMatrix X ξ`. -/
theorem novelSqrtBVPLagrangian_poincare_invariant {d : ℕ}
    {G Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (a : Fin (d + 1) → ℝ)
    {X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)} {ξ : Fin (d + 1) → ℝ}
    (T : ℝ) (V : ℝ → ℝ) (φ : ℝ) (dφ : Fin (d + 1) → ℝ)
    (hX : DifferentiableAt ℝ X ξ) (hΛ : IsLorentzTransform G Λ) :
    novelSqrtBVPLagrangian G T V (jacobianMatrix (poincareTransform Λ a X) ξ) φ dφ =
      novelSqrtBVPLagrangian G T V (jacobianMatrix X ξ) φ dφ := by
  simp only [novelSqrtBVPLagrangian_def, inducedMetric_jacobianMatrix_poincareTransform a hX hΛ]

/-- Full Poincaré invariance of `novelSquaredBVPLagrangian` evaluated at `jacobianMatrix X ξ`. -/
theorem novelSquaredBVPLagrangian_poincare_invariant {d : ℕ}
    {G Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (a : Fin (d + 1) → ℝ)
    {X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)} {ξ : Fin (d + 1) → ℝ}
    (T : ℝ) (V : ℝ → ℝ) (φ : ℝ) (dφ : Fin (d + 1) → ℝ)
    (hX : DifferentiableAt ℝ X ξ) (hΛ : IsLorentzTransform G Λ) :
    novelSquaredBVPLagrangian G T V (jacobianMatrix (poincareTransform Λ a X) ξ) φ dφ =
      novelSquaredBVPLagrangian G T V (jacobianMatrix X ξ) φ dφ := by
  simp only [novelSquaredBVPLagrangian_def, inducedMetric_jacobianMatrix_poincareTransform a hX hΛ]

/-- Explicit `(1+1)`-dimensional induced metric matrix for `J = mat2 td tp xd xp`. -/
theorem inducedMetric_1p1_apply (c td tp xd xp : ℝ) :
    inducedMetric (minkowskiMetric 1 c) (mat2 td tp xd xp) =
      mat2 (c ^ 2 * td ^ 2 - xd ^ 2) (c ^ 2 * td * tp - xd * xp)
        (c ^ 2 * tp * td - xp * xd) (c ^ 2 * tp ^ 2 - xp ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inducedMetric_apply, Fin.sum_univ_two] <;> ring

/-- Explicit `(1+1)`-dimensional induced metric determinant (`eq:fulldetg`). -/
theorem inducedMetric_1p1_det (c td tp xd xp : ℝ) :
    (inducedMetric (minkowskiMetric 1 c) (mat2 td tp xd xp)).det =
      -c ^ 2 * (td * xp - xd * tp) ^ 2 := by
  rw [inducedMetric_det, minkowskiMetric_det_one, Matrix.det_fin_two]
  simp only [mat2_00, mat2_01, mat2_10, mat2_11]; ring

/-- Determinant of `inducedMetric (minkowskiMetric 1 c) J` for any `2 × 2` real matrix `J`. -/
theorem inducedMetric_1p1_det_matrix (c : ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ) :
    (inducedMetric (minkowskiMetric 1 c) J).det =
      -c ^ 2 * (J 0 0 * J 1 1 - J 1 0 * J 0 1) ^ 2 := by
  rw [inducedMetric_det, minkowskiMetric_det_one, Matrix.det_fin_two]; ring

/-- Explicit `(1+1)`-dimensional adjugate of the induced metric (`eq:novelaction1p1`). -/
theorem inducedMetric_1p1_adjugate (c td tp xd xp : ℝ) :
    (inducedMetric (minkowskiMetric 1 c) (mat2 td tp xd xp)).adjugate =
      mat2 (c ^ 2 * tp ^ 2 - xp ^ 2) (xd * xp - c ^ 2 * td * tp)
        (xp * xd - c ^ 2 * tp * td) (c ^ 2 * td ^ 2 - xd ^ 2) := by
  rw [inducedMetric_1p1_apply, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `(1+1)`-dimensional scalar-wave reduction of `novelSqrtBVPLagrangian` (`eq:novelaction1p1`). -/
theorem novelSqrtBVPLagrangian_1p1_wave (c T φ td tp xd xp pd pp : ℝ) :
    novelSqrtBVPLagrangian (minkowskiMetric 1 c) T (fun _ ↦ 0)
        (mat2 td tp xd xp) φ ![pd, pp] =
      (-T) * Real.sqrt
        (c ^ 2 * (td * xp - xd * tp) ^ 2 +
          (1 / T) *
            (pd ^ 2 * (c ^ 2 * tp ^ 2 - xp ^ 2) +
              2 * pd * pp * (xd * xp - c ^ 2 * td * tp) +
              pp ^ 2 * (c ^ 2 * td ^ 2 - xd ^ 2))) := by
  rw [novelSqrtBVPLagrangian_def, inducedMetric_1p1_det, inducedMetric_1p1_adjugate]
  simp only [zero_div, zero_sub, neg_one_mul, dotProduct, mulVec]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    mat2_00, mat2_01, mat2_10, mat2_11]
  congr 2; ring

/-- `(1+1)`-dimensional trivial-spatial-map (`c = 1`, `x = σ`) reduction of
`novelSquaredBVPLagrangian` (`eq:novelactionE1p1`). -/
theorem novelSquaredBVPLagrangian_1p1_wave_trivialX (T φ td tp pd pp : ℝ) :
    novelSquaredBVPLagrangian (minkowskiMetric 1 1) T (fun _ ↦ 0)
        (mat2 td tp 0 1) φ ![pd, pp] =
      (1 / 2) *
        (td ^ 2 + (1 / T) * (pd ^ 2 * (tp ^ 2 - 1) - 2 * pd * pp * td * tp + pp ^ 2 * td ^ 2)) := by
  rw [novelSquaredBVPLagrangian_def, inducedMetric_1p1_det, inducedMetric_1p1_adjugate]
  simp only [zero_div, zero_sub, neg_one_mul, dotProduct, mulVec]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    mat2_00, mat2_01, mat2_10, mat2_11]
  ring

/-- As `T → ∞`, `novelSquaredBVPLagrangian` converges to `-(1 / 2) * (inducedMetric G J).det`. -/
theorem tendsto_novelSquaredBVPLagrangian_atTop {d : ℕ}
    (G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (V : ℝ → ℝ) (φ : ℝ)
    (dφ : Fin (d + 1) → ℝ) :
    Filter.Tendsto (fun T ↦ novelSquaredBVPLagrangian G T V J φ dφ) Filter.atTop
      (nhds (-(1 / 2) * (inducedMetric G J).det)) := by
  have h1 : Filter.Tendsto (fun T : ℝ ↦ V φ / T) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Filter.Tendsto (fun T : ℝ ↦ 1 / T) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim :
      Filter.Tendsto
        (fun T : ℝ ↦ (1 / 2 : ℝ) * ((V φ / T - 1) * (inducedMetric G J).det +
          (1 / T) * (dφ ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ dφ))))
        Filter.atTop
        (nhds ((1 / 2 : ℝ) * ((0 - 1) * (inducedMetric G J).det +
          0 * (dφ ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ dφ))))) :=
    tendsto_const_nhds.mul
      (((h1.sub tendsto_const_nhds).mul tendsto_const_nhds).add (h2.mul tendsto_const_nhds))
  simpa [novelSquaredBVPLagrangian_def, sub_eq_add_neg] using hlim

/-- In `(1+1)`D with `c = 1` and `x = σ`, `novelSquaredBVPLagrangian` converges to
`(1 / 2) * td ^ 2` as `T → ∞`. -/
theorem tendsto_novelSquaredBVPLagrangian_1p1_trivialX_atTop (φ td tp pd pp : ℝ) :
    Filter.Tendsto
      (fun T ↦ novelSquaredBVPLagrangian (minkowskiMetric 1 1) T (fun _ ↦ 0)
        (mat2 td tp 0 1) φ ![pd, pp])
      Filter.atTop (nhds ((1 / 2) * td ^ 2)) := by
  have h := tendsto_novelSquaredBVPLagrangian_atTop (minkowskiMetric 1 1) (mat2 td tp 0 1)
    (fun _ ↦ 0) φ ![pd, pp]
  rw [inducedMetric_1p1_det] at h; simpa using h

/-! ### 5. Rank-One Determinant Identity and Derivatives of `novelSquaredBVPLagrangian` -/

private theorem det_updateRow_subset_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (u v : ι → R) (k : ι) (s : Finset ι) :
    (Matrix.of fun i ↦ if i = k then v else if i ∈ s then A i + u i • v else A i).det =
      (A.updateRow k v).det := by
  induction s using Finset.induction_on with
  | empty =>
      congr 1; ext i j; by_cases hi : i = k <;> simp [hi, Matrix.updateRow_apply]
  | insert j s hj ih =>
      by_cases hjk : j = k
      · subst hjk
        have heq :
            (Matrix.of fun i ↦
              if i = j then v else if i ∈ insert j s then A i + u i • v else A i) =
              Matrix.of fun i ↦ if i = j then v else if i ∈ s then A i + u i • v else A i := by
          ext i l; by_cases hi : i = j <;> simp [hi, Finset.mem_insert]
        exact heq ▸ ih
      · let M : Matrix ι ι R :=
          Matrix.of fun i ↦ if i = k then v else if i ∈ s then A i + u i • v else A i
        have hstep :
            (Matrix.of fun i ↦
              if i = k then v else if i ∈ insert j s then A i + u i • v else A i) =
              M.updateRow j (M j + u j • M k) := by
          ext i l
          by_cases hij : i = j
          · subst hij; simp [M, hjk, hj, Matrix.updateRow_apply]
          · by_cases hik : i = k <;> simp [M, hij, hik, Ne.symm hjk, Matrix.updateRow_apply]
        rw [hstep, Matrix.det_updateRow_add_smul_self M hjk (u j)]
        exact ih

/-- Matrix determinant lemma in adjugate form over any commutative ring:
`det (A + u vᵀ) = det A + v ⬝ᵥ (adj A *ᵥ u)`. -/
theorem det_add_vecMulVec {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (u v : ι → R) :
    (A + Matrix.vecMulVec u v).det = A.det + v ⬝ᵥ (A.adjugate *ᵥ u) := by
  have hpart : ∀ s : Finset ι,
      (Matrix.of fun i ↦ if i ∈ s then A i + u i • v else A i).det =
        A.det + ∑ k ∈ s, u k * (A.updateRow k v).det := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have hA : (Matrix.of fun i ↦ A i) = A := by ext i j; rfl
        simp [hA]
    | insert k s hk ih =>
        let M : Matrix ι ι R := Matrix.of fun i ↦ if i ∈ s then A i + u i • v else A i
        have hsplit : (Matrix.of fun i ↦ if i ∈ insert k s then A i + u i • v else A i) =
            M.updateRow k (A k + u k • v) := by
          ext i j; by_cases hi : i = k <;> simp [M, hi, Matrix.updateRow_apply]
        have hAk : M.updateRow k (A k) = M := by
          ext i j; by_cases hi : i = k <;> simp [M, hi, hk, Matrix.updateRow_apply]
        have hv : M.updateRow k v =
            Matrix.of fun i ↦ if i = k then v else if i ∈ s then A i + u i • v else A i := by
          ext i j; by_cases hi : i = k <;> simp [M, hi, Matrix.updateRow_apply]
        rw [hsplit, Matrix.det_updateRow_add M k (A k) (u k • v), Matrix.det_updateRow_smul,
          hAk, ih, hv, det_updateRow_subset_eq, Finset.sum_insert hk]; ring
  have huniv : A + Matrix.vecMulVec u v =
      Matrix.of fun i ↦ if i ∈ Finset.univ then A i + u i • v else A i := by
    ext i j; simp [Matrix.vecMulVec_apply]
  rw [huniv, hpart Finset.univ]
  congr 1
  have hsum : ∑ k : ι, u k * (A.updateRow k v).det =
      ∑ k : ι, (A.updateRow k ((Matrix.vecMulVec u v) k)).det := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrow : (Matrix.vecMulVec u v) k = u k • v := by ext j; simp [Matrix.vecMulVec_apply]
    rw [hrow, Matrix.det_updateRow_smul]
  rw [hsum, Matrix.sum_det_updateRow_eq_trace_adjugate_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Rank-one adjugate stabilization on the right: `(A + u vᵀ).adjugate *ᵥ u = A.adjugate *ᵥ u`. -/
theorem adjugate_add_vecMulVec_mulVec {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (u v : ι → R) :
    (A + Matrix.vecMulVec u v).adjugate *ᵥ u = A.adjugate *ᵥ u := by
  have hdot : ∀ w : ι → R,
      w ⬝ᵥ ((A + Matrix.vecMulVec u v).adjugate *ᵥ u) = w ⬝ᵥ (A.adjugate *ᵥ u) := by
    intro w
    have hvw : Matrix.vecMulVec u v + Matrix.vecMulVec u w = Matrix.vecMulVec u (v + w) := by
      ext i j; simp [Matrix.vecMulVec_apply, mul_add]
    have h1 := det_add_vecMulVec (A + Matrix.vecMulVec u v) u w
    have h2 : (A + Matrix.vecMulVec u v + Matrix.vecMulVec u w).det =
        A.det + (v + w) ⬝ᵥ (A.adjugate *ᵥ u) := by rw [add_assoc, hvw, det_add_vecMulVec]
    rw [h1, det_add_vecMulVec, add_dotProduct] at h2
    exact add_left_cancel (by linear_combination h2)
  ext i; simpa using hdot (Pi.single i 1)

/-- Rank-one adjugate stabilization on the left: `v ᵥ* (A + u vᵀ).adjugate = v ᵥ* A.adjugate`. -/
theorem vecMul_adjugate_add_vecMulVec {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (u v : ι → R) :
    v ᵥ* (A + Matrix.vecMulVec u v).adjugate = v ᵥ* A.adjugate := by
  have hT := adjugate_add_vecMulVec_mulVec Aᵀ v u
  have hvm : (Matrix.vecMulVec u v)ᵀ = Matrix.vecMulVec v u := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  have hadd : (A + Matrix.vecMulVec u v)ᵀ = Aᵀ + Matrix.vecMulVec v u := by
    rw [Matrix.transpose_add, hvm]
  rw [← hadd] at hT
  rw [← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, Matrix.adjugate_transpose,
    Matrix.adjugate_transpose, hT]

private theorem trace_mul_vecMulVec {ι R : Type*} [Fintype ι] [CommRing R]
    (B : Matrix ι ι R) (x y : ι → R) :
    (B * Matrix.vecMulVec x y).trace = y ⬝ᵥ (B *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Presentation of `novelSquaredBVPLagrangian` via `det g` and `det (g + dφ dφᵀ)`. -/
theorem novelSquaredBVPLagrangian_eq_det_sub_det {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (φ : ℝ) (dφ : Fin (d + 1) → ℝ) :
    novelSquaredBVPLagrangian G T V J φ dφ =
      (1 / 2) * (((V φ / T - 1) - 1 / T) * (inducedMetric G J).det +
        (1 / T) * (inducedMetric G J + Matrix.vecMulVec dφ dφ).det) := by
  rw [novelSquaredBVPLagrangian_def, det_add_vecMulVec]; ring

/-- Fréchet derivative linear map `H ↦ Hᵀ * G * J + Jᵀ * G * H` of `J ↦ inducedMetric G J`. -/
noncomputable def inducedMetricFDeriv {d : ℕ} (G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →L[ℝ] Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ Hᵀ * G * J + Jᵀ * G * H
      map_add' := fun H₁ H₂ ↦ by
        simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
      map_smul' := fun r H ↦ by
        simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply,
          smul_add] }

/-- Evaluation of `inducedMetricFDeriv G J` on a perturbation `H`. -/
@[simp, grind =]
lemma inducedMetricFDeriv_apply {d : ℕ} (G J H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    inducedMetricFDeriv G J H = Hᵀ * G * J + Jᵀ * G * H := rfl

/-- The map `J ↦ inducedMetric G J` has Fréchet derivative `inducedMetricFDeriv G J`. -/
theorem hasFDerivAt_inducedMetric {d : ℕ} (G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    HasFDerivAt (fun J' ↦ inducedMetric G J') (inducedMetricFDeriv G J) J := by
  let trCLM : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →L[ℝ]
      Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := fun r A ↦ Matrix.transpose_smul r A }
  let mulB := ContinuousLinearMap.mul ℝ (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
  let mulGCLM := mulB G
  have hmul := mulB.hasFDerivAt_of_bilinear
    (trCLM.hasFDerivAt (x := J)) (mulGCLM.hasFDerivAt (x := J))
  refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun J' ↦ ?_) |>.congr_fderiv ?_
  · dsimp only [mulB, trCLM, mulGCLM]
    simp only [ContinuousLinearMap.mul_apply', LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, inducedMetric_def, Matrix.mul_assoc]
  · refine ContinuousLinearMap.ext fun H ↦ ?_
    change Jᵀ * (G * H) + Hᵀ * (G * J) = Hᵀ * G * J + Jᵀ * G * H
    exact (add_comm (Jᵀ * (G * H)) (Hᵀ * (G * J))).trans
      (congrArg₂ (· + ·) (Matrix.mul_assoc Hᵀ G J).symm (Matrix.mul_assoc Jᵀ G H).symm)

private lemma hasFDerivAt_det_adjugate {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    HasFDerivAt Matrix.det
      (LinearMap.toContinuousLinearMap
        { toFun := fun H ↦ (A.adjugate * H).trace
          map_add' := fun H₁ H₂ ↦ by simp only [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun r H ↦ by
            simp only [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] } :
        Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →L[ℝ] ℝ) A := by
  refine (Matrix.differentiable_det A).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  exact Matrix.fderiv_det_apply_adjugate A H

private lemma hasFDerivAt_det_inducedMetric {d : ℕ}
    (G J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    HasFDerivAt (fun J' ↦ (inducedMetric G J').det)
      (LinearMap.toContinuousLinearMap
        { toFun := fun H ↦ ((inducedMetric G J).adjugate * (Hᵀ * G * J + Jᵀ * G * H)).trace
          map_add' := fun H₁ H₂ ↦ by
            simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
            ring
          map_smul' := fun r H ↦ by
            simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
              Matrix.trace_smul, RingHom.id_apply, smul_eq_mul] } :
        Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →L[ℝ] ℝ) J := by
  refine ((hasFDerivAt_det_adjugate (inducedMetric G J)).comp J
    (hasFDerivAt_inducedMetric G J)).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  rfl

/-- Partial Fréchet derivative map of `novelSquaredBVPLagrangian` w.r.t. the Jacobian `J`. -/
noncomputable def novelSquaredBVPJDeriv {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (φ : ℝ) (dφ : Fin (d + 1) → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ →L[ℝ] ℝ :=
  (1 / 2 : ℝ) •
    ((((V φ / T - 1) - 1 / T) • fderiv ℝ Matrix.det (inducedMetric G J) +
      (1 / T) • fderiv ℝ Matrix.det (inducedMetric G J + Matrix.vecMulVec dφ dφ)).comp
      (inducedMetricFDeriv G J))

/-- Evaluation of `novelSquaredBVPJDeriv` via `Matrix.fderiv_det_apply_adjugate`. -/
lemma novelSquaredBVPJDeriv_apply {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (φ : ℝ) (dφ : Fin (d + 1) → ℝ)
    (H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    novelSquaredBVPJDeriv G T V J φ dφ H =
      (1 / 2) *
        (((V φ / T - 1) - 1 / T) *
            ((inducedMetric G J).adjugate * (Hᵀ * G * J + Jᵀ * G * H)).trace +
          (1 / T) *
            (((inducedMetric G J + Matrix.vecMulVec dφ dφ).adjugate) *
              (Hᵀ * G * J + Jᵀ * G * H)).trace) := by
  simp only [novelSquaredBVPJDeriv, smul_apply, ContinuousLinearMap.comp_apply, add_apply,
    smul_eq_mul, inducedMetricFDeriv_apply, Matrix.fderiv_det_apply_adjugate]

/-- Simplified form of `novelSquaredBVPJDeriv` when `G.IsSymm`: the factor `1 / 2` cancels. -/
theorem novelSquaredBVPJDeriv_apply_of_isSymm {d : ℕ}
    {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hG : G.IsSymm)
    (T : ℝ) (V : ℝ → ℝ) (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (φ : ℝ) (dφ : Fin (d + 1) → ℝ) (H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    novelSquaredBVPJDeriv G T V J φ dφ H =
      ((((V φ / T - 1) • (inducedMetric G J).adjugate +
          (1 / T) • ((inducedMetric G J + Matrix.vecMulVec dφ dφ).adjugate -
            (inducedMetric G J).adjugate)) * Jᵀ * G) * H).trace := by
  have hsym (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hA : A.IsSymm) :
      (A * (Hᵀ * G * J + Jᵀ * G * H)).trace = 2 * ((A * Jᵀ * G) * H).trace := by
    have htr : (A * (Hᵀ * G * J)).trace = (A * (Jᵀ * G * H)).trace := by
      calc
        (A * (Hᵀ * G * J)).trace = ((A * (Hᵀ * G * J))ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = (Jᵀ * Gᵀ * H * Aᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = (Aᵀ * (Jᵀ * Gᵀ * H)).trace := Matrix.trace_mul_comm _ _
        _ = (A * (Jᵀ * G * H)).trace := by rw [hA.eq, hG.eq]
    rw [Matrix.mul_add, Matrix.trace_add, htr, two_mul]; simp only [Matrix.mul_assoc]
  have hA1 : (inducedMetric G J).adjugate.IsSymm := (inducedMetric_isSymm hG).adjugate
  have hA2 : (inducedMetric G J + Matrix.vecMulVec dφ dφ).adjugate.IsSymm := by
    refine Matrix.IsSymm.adjugate ?_
    rw [Matrix.IsSymm, Matrix.transpose_add, inducedMetric_transpose, hG.eq]
    congr 1; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  rw [novelSquaredBVPJDeriv_apply, hsym _ hA1, hsym _ hA2]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Partial Fréchet derivative of `novelSquaredBVPLagrangian` with respect to `J`. -/
theorem hasFDerivAt_novelSquaredBVPLagrangian_J {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (φ : ℝ) (dφ : Fin (d + 1) → ℝ) :
    HasFDerivAt (fun J' ↦ novelSquaredBVPLagrangian G T V J' φ dφ)
      (novelSquaredBVPJDeriv G T V J φ dφ) J := by
  have hg := hasFDerivAt_inducedMetric G J
  have hd1 := (hasFDerivAt_det_adjugate (inducedMetric G J)).comp J hg
  have hd2 := (hasFDerivAt_det_adjugate (inducedMetric G J + Matrix.vecMulVec dφ dφ)).comp J
    (hg.add_const _)
  have hcomb := (((hd1.const_smul ((V φ / T - 1) - 1 / T)).add
    (hd2.const_smul (1 / T))).const_smul (1 / 2 : ℝ))
  refine hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun J' ↦ ?_) |>.congr_fderiv ?_
  · simpa [smul_eq_mul] using novelSquaredBVPLagrangian_eq_det_sub_det G T V J' φ dφ
  · refine ContinuousLinearMap.ext fun H ↦ ?_
    change (1 / 2) * (((V φ / T - 1) - 1 / T) *
        ((inducedMetric G J).adjugate * (Hᵀ * G * J + Jᵀ * G * H)).trace +
      (1 / T) * (((inducedMetric G J + Matrix.vecMulVec dφ dφ).adjugate) *
        (Hᵀ * G * J + Jᵀ * G * H)).trace) = novelSquaredBVPJDeriv G T V J φ dφ H
    rw [novelSquaredBVPJDeriv_apply]

/-- Partial Fréchet derivative map of `novelSquaredBVPLagrangian` with respect to `dφ`. -/
noncomputable def novelSquaredBVPdφDeriv {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ)
    (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (dφ : Fin (d + 1) → ℝ) :
    (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δ ↦ (1 / 2) * (1 / T) *
        (δ ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ dφ) +
          dφ ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ δ))
      map_add' := fun δ₁ δ₂ ↦ by
        simp only [add_dotProduct, Matrix.mulVec_add, dotProduct_add]; ring
      map_smul' := fun r δ ↦ by
        simp only [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
          RingHom.id_apply]; ring }

/-- Evaluation of `novelSquaredBVPdφDeriv`. -/
@[simp, grind =]
lemma novelSquaredBVPdφDeriv_apply {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ)
    (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (dφ δ : Fin (d + 1) → ℝ) :
    novelSquaredBVPdφDeriv G T J dφ δ =
      (1 / 2) * (1 / T) *
        (δ ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ dφ) +
          dφ ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ δ)) := rfl

/-- Simplified form of `novelSquaredBVPdφDeriv` when `G.IsSymm`. -/
theorem novelSquaredBVPdφDeriv_apply_of_isSymm {d : ℕ}
    {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hG : G.IsSymm) (T : ℝ)
    (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (dφ δ : Fin (d + 1) → ℝ) :
    novelSquaredBVPdφDeriv G T J dφ δ =
      (1 / T) * (δ ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ dφ)) := by
  have hadj : (inducedMetric G J).adjugate.IsSymm := (inducedMetric_isSymm hG).adjugate
  have hsym : dφ ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ δ) =
      δ ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ dφ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hadj.eq, dotProduct_comm]
  rw [novelSquaredBVPdφDeriv_apply, hsym]; ring

private noncomputable def dotBilin (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ u ⬝ᵥ v
          map_add' := dotProduct_add u
          map_smul' := fun r v ↦ by simp [dotProduct_smul] }
      map_add' := fun u₁ u₂ ↦ by ext v; simp [add_dotProduct]
      map_smul' := fun r u ↦ by ext v; simp [smul_dotProduct] }

/-- Partial Fréchet derivative of `novelSquaredBVPLagrangian` with respect to `dφ`. -/
theorem hasFDerivAt_novelSquaredBVPLagrangian_dφ {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (φ : ℝ) (dφ : Fin (d + 1) → ℝ) :
    HasFDerivAt (fun dφ' ↦ novelSquaredBVPLagrangian G T V J φ dφ')
      (novelSquaredBVPdφDeriv G T J dφ) dφ := by
  let mvCLM : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
    (Matrix.mulVecLin (inducedMetric G J).adjugate).toContinuousLinearMap
  have hbil := (dotBilin (d + 1)).hasFDerivAt_of_bilinear (hasFDerivAt_id dφ) mvCLM.hasFDerivAt
  have hcomb := ((hbil.const_smul (1 / T)).const_add
    ((V φ / T - 1) * (inducedMetric G J).det)).const_smul (1 / 2 : ℝ)
  refine hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun dφ' ↦ ?_) |>.congr_fderiv ?_
  · change novelSquaredBVPLagrangian G T V J φ dφ' =
      (1 / 2) * ((V φ / T - 1) * (inducedMetric G J).det +
        (1 / T) * (dφ' ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ dφ')))
    rw [novelSquaredBVPLagrangian_def]
  · refine ContinuousLinearMap.ext fun δ ↦ ?_
    change (1 / 2) * ((1 / T) * (dφ ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ δ) +
        δ ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ dφ))) = novelSquaredBVPdφDeriv G T J dφ δ
    rw [novelSquaredBVPdφDeriv_apply]; ring

/-- Joint Fréchet derivative of `novelSquaredBVPLagrangian` w.r.t. `(J, dφ)` at fixed `φ`,
expressed using `Matrix.fderiv_det_apply_adjugate`. -/
theorem hasFDerivAt_novelSquaredBVPLagrangian {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (φ : ℝ) (dφ : Fin (d + 1) → ℝ) :
    HasFDerivAt
      (fun p : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ × (Fin (d + 1) → ℝ) ↦
        novelSquaredBVPLagrangian G T V p.1 φ p.2)
      ((novelSquaredBVPJDeriv G T V J φ dφ).comp (ContinuousLinearMap.fst ℝ _ _) +
        (novelSquaredBVPdφDeriv G T J dφ).comp (ContinuousLinearMap.snd ℝ _ _))
      (J, dφ) := by
  let vecMulBilin : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) →L[ℝ]
      Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ Matrix.vecMulVec u v
            map_add' := fun v₁ v₂ ↦ by ext i j; simp [Matrix.vecMulVec_apply, mul_add]
            map_smul' := fun r v ↦ by ext i j; simp [Matrix.vecMulVec_apply, mul_left_comm] }
        map_add' := fun u₁ u₂ ↦ by ext v i j; simp [Matrix.vecMulVec_apply, add_mul]
        map_smul' := fun r u ↦ by ext v i j; simp [Matrix.vecMulVec_apply] }
  let p₁ := ContinuousLinearMap.fst ℝ (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin (d + 1) → ℝ)
  let p₂ := ContinuousLinearMap.snd ℝ (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Fin (d + 1) → ℝ)
  have hg := (hasFDerivAt_inducedMetric G J).comp (J, dφ) (p₁.hasFDerivAt (x := (J, dφ)))
  have hvm := vecMulBilin.hasFDerivAt_of_bilinear
    (p₂.hasFDerivAt (x := (J, dφ))) (p₂.hasFDerivAt (x := (J, dφ)))
  have hd1 := (hasFDerivAt_det_adjugate (inducedMetric G J)).comp (J, dφ) hg
  have hd2 := (hasFDerivAt_det_adjugate (inducedMetric G J + Matrix.vecMulVec dφ dφ)).comp
    (J, dφ) (hg.add hvm)
  have hcomb := (((hd1.const_smul ((V φ / T - 1) - 1 / T)).add
    (hd2.const_smul (1 / T))).const_smul (1 / 2 : ℝ))
  refine hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_) |>.congr_fderiv ?_
  · exact novelSquaredBVPLagrangian_eq_det_sub_det G T V p.1 φ p.2
  · refine ContinuousLinearMap.ext fun ⟨H, δ⟩ ↦ ?_
    have htr1 : ((inducedMetric G J + Matrix.vecMulVec dφ dφ).adjugate *
        Matrix.vecMulVec dφ δ).trace = δ ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ dφ) := by
      rw [trace_mul_vecMulVec, adjugate_add_vecMulVec_mulVec]
    have htr2 : ((inducedMetric G J + Matrix.vecMulVec dφ dφ).adjugate *
        Matrix.vecMulVec δ dφ).trace = dφ ⬝ᵥ ((inducedMetric G J).adjugate *ᵥ δ) := by
      rw [trace_mul_vecMulVec, Matrix.dotProduct_mulVec, vecMul_adjugate_add_vecMulVec,
        ← Matrix.dotProduct_mulVec]
    change (1 / 2) * (((V φ / T - 1) - 1 / T) *
        ((inducedMetric G J).adjugate * (Hᵀ * G * J + Jᵀ * G * H)).trace +
      (1 / T) * ((inducedMetric G J + Matrix.vecMulVec dφ dφ).adjugate *
        ((Hᵀ * G * J + Jᵀ * G * H) + (Matrix.vecMulVec dφ δ + Matrix.vecMulVec δ dφ))).trace) =
      novelSquaredBVPJDeriv G T V J φ dφ H + novelSquaredBVPdφDeriv G T J dφ δ
    rw [novelSquaredBVPJDeriv_apply, novelSquaredBVPdφDeriv_apply]
    simp only [Matrix.mul_add, Matrix.trace_add]
    rw [htr1, htr2]
    ring

/-- Full joint Fréchet derivative of `novelSquaredBVPLagrangian` in `(J, φ, dφ)` when
`HasDerivAt V V' φ`. -/
theorem hasFDerivAt_novelSquaredBVPLagrangian_full {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) {V : ℝ → ℝ} {V' : ℝ}
    (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (φ : ℝ) (dφ : Fin (d + 1) → ℝ)
    (hV : HasDerivAt V V' φ) :
    HasFDerivAt
      (fun p : (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ × ℝ) × (Fin (d + 1) → ℝ) ↦
        novelSquaredBVPLagrangian G T V p.1.1 p.1.2 p.2)
      ((novelSquaredBVPJDeriv G T V J φ dφ).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)) +
        ((1 / 2 * (V' / T * (inducedMetric G J).det)) •
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))) +
        (novelSquaredBVPdφDeriv G T J dφ).comp (ContinuousLinearMap.snd ℝ _ _))
      ((J, φ), dφ) := by
  have hr₁ : HasFDerivAt
      (fun p : (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ × ℝ) × (Fin (d + 1) → ℝ) ↦ p.1.1)
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)) ((J, φ), dφ) :=
    hasFDerivAt_fst.comp ((J, φ), dφ) hasFDerivAt_fst
  have hr₂ : HasFDerivAt
      (fun p : (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ × ℝ) × (Fin (d + 1) → ℝ) ↦ p.1.2)
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)) ((J, φ), dφ) :=
    hasFDerivAt_snd.comp ((J, φ), dφ) hasFDerivAt_fst
  have hq₂ : HasFDerivAt
      (fun p : (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ × ℝ) × (Fin (d + 1) → ℝ) ↦ p.2)
      (ContinuousLinearMap.snd ℝ _ _) ((J, φ), dφ) := hasFDerivAt_snd
  have hJdφ := (hasFDerivAt_novelSquaredBVPLagrangian G T (fun _ ↦ 0) J φ dφ).comp
    ((J, φ), dφ) (hr₁.prodMk hq₂)
  have hVcomp := (hV.hasFDerivAt.comp ((J, φ), dφ) hr₂).const_smul T⁻¹
  have hdetcomp := (hasFDerivAt_det_inducedMetric G J).comp ((J, φ), dφ) hr₁
  have hsum := hJdφ.add ((hVcomp.mul hdetcomp).const_smul (1 / 2 : ℝ))
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_) |>.congr_fderiv ?_
  · change novelSquaredBVPLagrangian G T V p.1.1 p.1.2 p.2 =
      novelSquaredBVPLagrangian G T (fun _ ↦ 0) p.1.1 φ p.2 +
        (1 / 2) * ((T⁻¹ * V p.1.2) * (inducedMetric G p.1.1).det)
    simp only [novelSquaredBVPLagrangian_def]; ring
  · refine ContinuousLinearMap.ext fun ⟨⟨H, δφ⟩, δdφ⟩ ↦ ?_
    change novelSquaredBVPJDeriv G T (fun _ ↦ 0) J φ dφ H + novelSquaredBVPdφDeriv G T J dφ δdφ +
        (1 / 2) * ((T⁻¹ * V φ) * ((inducedMetric G J).adjugate * (Hᵀ * G * J + Jᵀ * G * H)).trace +
          (inducedMetric G J).det * (T⁻¹ * (δφ * V'))) =
      novelSquaredBVPJDeriv G T V J φ dφ H +
        (1 / 2 * (V' / T * (inducedMetric G J).det)) * δφ +
        novelSquaredBVPdφDeriv G T J dφ δdφ
    simp only [novelSquaredBVPJDeriv_apply, zero_div, zero_sub]
    ring

private lemma hasDerivAt_quad (a b c x : ℝ) :
    HasDerivAt (fun s ↦ a * s ^ 2 + b * s + c) (2 * a * x + b) x :=
  ((((hasDerivAt_pow 2 x).const_mul a).add ((hasDerivAt_id x).const_mul b)).add_const c).congr_deriv
    (by ring)

/-- Scalar partial derivative of `novelSquaredBVPLagrangian_1p1_wave_trivialX` w.r.t. `td`. -/
theorem hasDerivAt_novelSquaredBVPLagrangian_1p1_wave_trivialX_td (T φ td tp pd pp : ℝ) :
    HasDerivAt
      (fun s ↦ novelSquaredBVPLagrangian (minkowskiMetric 1 1) T (fun _ ↦ 0)
        (mat2 s tp 0 1) φ ![pd, pp])
      (td + (1 / T) * (pp ^ 2 * td - pd * pp * tp)) td := by
  simp_rw [novelSquaredBVPLagrangian_1p1_wave_trivialX]
  refine (hasDerivAt_quad ((1 + pp ^ 2 / T) / 2) (-(pd * pp * tp / T))
    (pd ^ 2 * (tp ^ 2 - 1) / (2 * T)) td).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by ring) |>.congr_deriv (by ring)

/-- Scalar partial derivative of `novelSquaredBVPLagrangian_1p1_wave_trivialX` w.r.t. `tp`. -/
theorem hasDerivAt_novelSquaredBVPLagrangian_1p1_wave_trivialX_tp (T φ td tp pd pp : ℝ) :
    HasDerivAt
      (fun s ↦ novelSquaredBVPLagrangian (minkowskiMetric 1 1) T (fun _ ↦ 0)
        (mat2 td s 0 1) φ ![pd, pp])
      ((1 / T) * (pd ^ 2 * tp - pd * pp * td)) tp := by
  simp_rw [novelSquaredBVPLagrangian_1p1_wave_trivialX]
  refine (hasDerivAt_quad (pd ^ 2 / (2 * T)) (-(pd * pp * td / T))
    (td ^ 2 / 2 + (pp ^ 2 * td ^ 2 - pd ^ 2) / (2 * T)) tp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by ring) |>.congr_deriv (by ring)

/-- Scalar partial derivative of `novelSquaredBVPLagrangian_1p1_wave_trivialX` w.r.t. `pd`. -/
theorem hasDerivAt_novelSquaredBVPLagrangian_1p1_wave_trivialX_pd (T φ td tp pd pp : ℝ) :
    HasDerivAt
      (fun s ↦ novelSquaredBVPLagrangian (minkowskiMetric 1 1) T (fun _ ↦ 0)
        (mat2 td tp 0 1) φ ![s, pp])
      ((1 / T) * (pd * (tp ^ 2 - 1) - pp * td * tp)) pd := by
  simp_rw [novelSquaredBVPLagrangian_1p1_wave_trivialX]
  refine (hasDerivAt_quad ((tp ^ 2 - 1) / (2 * T)) (-(pp * td * tp / T))
    (td ^ 2 / 2 + pp ^ 2 * td ^ 2 / (2 * T)) pd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by ring) |>.congr_deriv (by ring)

/-- Scalar partial derivative of `novelSquaredBVPLagrangian_1p1_wave_trivialX` w.r.t. `pp`. -/
theorem hasDerivAt_novelSquaredBVPLagrangian_1p1_wave_trivialX_pp (T φ td tp pd pp : ℝ) :
    HasDerivAt
      (fun s ↦ novelSquaredBVPLagrangian (minkowskiMetric 1 1) T (fun _ ↦ 0)
        (mat2 td tp 0 1) φ ![pd, s])
      ((1 / T) * (pp * td ^ 2 - pd * td * tp)) pp := by
  simp_rw [novelSquaredBVPLagrangian_1p1_wave_trivialX]
  refine (hasDerivAt_quad (td ^ 2 / (2 * T)) (-(pd * td * tp / T))
    (td ^ 2 / 2 + pd ^ 2 * (tp ^ 2 - 1) / (2 * T)) pp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by ring) |>.congr_deriv (by ring)

end PointwiseLagrangians

end Papers.arxiv_2404_18676
