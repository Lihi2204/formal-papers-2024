module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondrej Maxian, Aleksandar Donev, "A
   simulation platform for slender, semiflexible, and inextensible fibers with Brownian
   hydrodynamics and steric repulsion", arXiv:2408.15913 (v2; initial submission v1),
   https://arxiv.org/abs/2408.15913v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15913.SpectralSaddlePoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Stokeslet, Doublet, Rotne--Prager--Yamakawa Tensor, and Convolution Kernel

This module formalizes the pairwise hydrodynamic kernels and convolution square-root kernel of
Section 3.1 of Maxian and Donev (`arXiv:2408.15913v2`) under standard Lean axioms: the unit
direction outer product, Stokeslet and doublet tensors, the piecewise Rotne--Prager--Yamakawa (RPY)
mobility tensor with its self-limit and global continuity across $R = 2\hat{a}$, the grand RPY
matrix, the $L^2(\mathbb{R}^3)$ convolution kernel `HKernel`, and $O(3)$ frame equivariance.

## Main declarations

- `unitDirOuter`, `stokesletTensor`, `doubletTensor`, `rpyTensor`, `rpyTensor_farField`,
  `rpyTensor_nearField`, `isSymm_rpyTensor`, `rpyTensor_comm`, `rpyTensor_self`,
  `continuous_rpyTensor`.
- `grandRPYMatrix`, `isSymm_grandRPYMatrix`, `gKernel`, `HKernel`, `HKernel_mulVec`,
  `gKernel_norm_sq`, `integrable_gKernel_norm_sq`, `abs_dotProduct_HKernel_le`,
  `integrable_HKernel_mulVec_dotProduct`, `HKernel_linearIsometryEquiv`,
  `rpyTensor_linearIsometryEquiv`, `continuousAt_gKernel_of_norm_ne`,
  `continuousAt_HKernel_mulVec_of_norm_ne`, `exists_linearIsometryEquiv_map_e3`.

## Source correspondence

Corresponds to `NonLocalHydroTemporal.tex` (`arXiv:2408.15913v2`),
Section 3.1 (`\label{sec:Mob}`, `\eqref{eq:MbttRPY}`, lines 418--429).

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix MeasureTheory
open scoped Kronecker MatrixOrder InnerProductSpace RealInnerProductSpace Topology Finset ENNReal

namespace Papers.arxiv_2408_15913

/-! ### 1. Stokeslet, Doublet, and Rotne--Prager--Yamakawa (RPY) Tensor -/

/-- Unit-direction outer product $\widehat{\mathbf{R}}\widehat{\mathbf{R}} =
\mathbf{r}\mathbf{r}^T / \|\mathbf{r}\|^2$ (with the convention `0` at `r = 0`). -/
def unitDirOuter (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  if ‖r‖ = 0 then 0 else (‖r‖ ^ 2)⁻¹ • Matrix.vecMulVec (WithLp.ofLp r) (WithLp.ofLp r)

/-- Definitional unfolding of `unitDirOuter`. -/
theorem unitDirOuter_def (r : EuclideanSpace ℝ (Fin 3)) :
    unitDirOuter r =
      if ‖r‖ = 0 then 0 else (‖r‖ ^ 2)⁻¹ • Matrix.vecMulVec (WithLp.ofLp r) (WithLp.ofLp r) := by
  rfl

/-- At the zero vector, `unitDirOuter` vanishes. -/
@[simp, grind =] theorem unitDirOuter_zero : unitDirOuter 0 = 0 := by
  simp [unitDirOuter_def]

/-- Parity invariance of `unitDirOuter`: `unitDirOuter (-r) = unitDirOuter r`. -/
@[simp] theorem unitDirOuter_neg (r : EuclideanSpace ℝ (Fin 3)) :
    unitDirOuter (-r) = unitDirOuter r := by
  simp only [unitDirOuter_def, norm_neg, WithLp.ofLp_neg]
  by_cases h : ‖r‖ = 0
  · simp [h]
  · simp only [h, ↓reduceIte]; ext i j; simp [Matrix.vecMulVec]

/-- `unitDirOuter r` is symmetric for every `r`. -/
theorem isSymm_unitDirOuter (r : EuclideanSpace ℝ (Fin 3)) : (unitDirOuter r).IsSymm := by
  rw [Matrix.IsSymm, unitDirOuter_def]
  split_ifs
  · exact Matrix.transpose_zero
  · ext i j; simp [Matrix.vecMulVec, mul_comm]

/-- Entrywise formula for `unitDirOuter r` when `r ≠ 0`. -/
theorem unitDirOuter_apply_of_ne_zero {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) (i j : Fin 3) :
    unitDirOuter r i j = (‖r‖ ^ 2)⁻¹ * (r i * r j) := by
  have hnr : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  simp [unitDirOuter_def, hnr, Matrix.vecMulVec]

/-- Action of `unitDirOuter r` on a vector `v : Fin 3 → ℝ`. -/
theorem unitDirOuter_mulVec (r : EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → ℝ) :
    unitDirOuter r *ᵥ v =
      if ‖r‖ = 0 then 0 else ((WithLp.ofLp r ⬝ᵥ v) / ‖r‖ ^ 2) • WithLp.ofLp r := by
  rw [unitDirOuter_def]
  split_ifs with h
  · simp
  · ext i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.smul_apply,
      Matrix.vecMulVec_apply, dotProduct]
    have hsum : ∑ j : Fin 3, (‖r‖ ^ 2)⁻¹ * (r.ofLp i * r.ofLp j) * v j =
        (∑ j : Fin 3, r.ofLp j * v j) / ‖r‖ ^ 2 * r.ofLp i := by
      have h1 : ∀ j : Fin 3, (‖r‖ ^ 2)⁻¹ * (r.ofLp i * r.ofLp j) * v j =
          ((r.ofLp i) / ‖r‖ ^ 2) * (r.ofLp j * v j) := fun j ↦ by ring
      simp_rw [h1, ← Finset.mul_sum]; ring
    exact hsum

/-- Quadratic form of `unitDirOuter r`: `v ⬝ᵥ (unitDirOuter r *ᵥ v) ≤ v ⬝ᵥ v`. -/
theorem dotProduct_unitDirOuter_mulVec_le (r : EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (unitDirOuter r *ᵥ v) ≤ v ⬝ᵥ v := by
  have hvv_nonneg : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  rw [unitDirOuter_mulVec]
  split_ifs with hr
  · simpa using hvv_nonneg
  · have hr2 : 0 < ‖r‖ ^ 2 := sq_pos_of_ne_zero hr
    have hdot_sq : (WithLp.ofLp r ⬝ᵥ v) ^ 2 ≤ ‖r‖ ^ 2 * (v ⬝ᵥ v) := by
      have hcs := real_inner_mul_inner_self_le r (WithLp.toLp 2 v)
      have h1 : ⟪r, WithLp.toLp 2 v⟫_ℝ = WithLp.ofLp r ⬝ᵥ v := by
        rw [PiLp.inner_apply, dotProduct]; simp [mul_comm]
      have h2 : ‖r‖ ^ 2 = ⟪r, r⟫_ℝ := (real_inner_self_eq_norm_sq r).symm
      have h3 : v ⬝ᵥ v = ⟪WithLp.toLp 2 v, WithLp.toLp 2 v⟫_ℝ := by
        rw [PiLp.inner_apply, dotProduct]; simp [sq]
      calc (WithLp.ofLp r ⬝ᵥ v) ^ 2
          = WithLp.ofLp r ⬝ᵥ v * WithLp.ofLp r ⬝ᵥ v := sq _
        _ ≤ ⟪r, r⟫_ℝ * ⟪WithLp.toLp 2 v, WithLp.toLp 2 v⟫_ℝ := by rw [← h1]; exact hcs
        _ = ‖r‖ ^ 2 * (v ⬝ᵥ v) := by rw [← h2, ← h3]
    have hdv : v ⬝ᵥ (((WithLp.ofLp r ⬝ᵥ v) / ‖r‖ ^ 2) • WithLp.ofLp r) =
        (WithLp.ofLp r ⬝ᵥ v) ^ 2 / ‖r‖ ^ 2 := by
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm v (WithLp.ofLp r)]; ring
    rw [hdv, div_le_iff₀ hr2]; linarith

/-- Oseen--Burgers Stokeslet tensor
$\mathbf{S}(\mathbf{x}, \mathbf{y}) = \frac{1}{8\pi\mu} \frac{\mathbf{I} +
\widehat{\mathbf{R}}\widehat{\mathbf{R}}}{R}$. -/
def stokesletTensor (μ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / (8 * Real.pi * μ)) • ((‖x - y‖)⁻¹ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) + unitDirOuter (x - y)))

/-- Definitional unfolding of `stokesletTensor`. -/
theorem stokesletTensor_def (μ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    stokesletTensor μ x y =
      (1 / (8 * Real.pi * μ)) •
        ((‖x - y‖)⁻¹ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) + unitDirOuter (x - y))) := by rfl

/-- At coinciding points `x = y`, `stokesletTensor` evaluates to `0`. -/
@[simp] theorem stokesletTensor_self (μ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    stokesletTensor μ x x = 0 := by simp [stokesletTensor_def]

/-- Exchange symmetry of `stokesletTensor`: `stokesletTensor μ y x = stokesletTensor μ x y`. -/
theorem stokesletTensor_comm (μ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    stokesletTensor μ y x = stokesletTensor μ x y := by
  simp only [stokesletTensor_def, ← neg_sub x y, norm_neg, unitDirOuter_neg]

/-- Matrix symmetry of `stokesletTensor`. -/
theorem isSymm_stokesletTensor (μ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    (stokesletTensor μ x y).IsSymm := by
  rw [Matrix.IsSymm, stokesletTensor_def, transpose_smul, transpose_smul, transpose_add,
    transpose_one, (isSymm_unitDirOuter (x - y)).eq]

/-- Potential doublet tensor
$\mathbf{D}(\mathbf{x}, \mathbf{y}) = \frac{1}{8\pi\mu} \frac{\mathbf{I} -
3\widehat{\mathbf{R}}\widehat{\mathbf{R}}}{R^3}$. -/
def doubletTensor (μ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / (8 * Real.pi * μ)) •
    ((‖x - y‖ ^ 3)⁻¹ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • unitDirOuter (x - y)))

/-- Definitional unfolding of `doubletTensor`. -/
theorem doubletTensor_def (μ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    doubletTensor μ x y =
      (1 / (8 * Real.pi * μ)) •
        ((‖x - y‖ ^ 3)⁻¹ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • unitDirOuter (x - y))) := by
  rfl

/-- At coinciding points `x = y`, `doubletTensor` evaluates to `0`. -/
@[simp] theorem doubletTensor_self (μ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    doubletTensor μ x x = 0 := by simp [doubletTensor_def]

/-- Exchange symmetry of `doubletTensor`: `doubletTensor μ y x = doubletTensor μ x y`. -/
theorem doubletTensor_comm (μ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    doubletTensor μ y x = doubletTensor μ x y := by
  simp only [doubletTensor_def, ← neg_sub x y, norm_neg, unitDirOuter_neg]

/-- Matrix symmetry of `doubletTensor`. -/
theorem isSymm_doubletTensor (μ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    (doubletTensor μ x y).IsSymm := by
  rw [Matrix.IsSymm, doubletTensor_def, transpose_smul, transpose_smul, transpose_sub,
    transpose_one, transpose_smul, (isSymm_unitDirOuter (x - y)).eq]

/-- Rotne--Prager--Yamakawa (RPY) regularized mobility tensor for fluid viscosity `μ` and blob
radius `a`. -/
def rpyTensor (μ a : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r := x - y
  let R := ‖r‖
  if 2 * a < R then
    stokesletTensor μ x y + ((2 * a ^ 2) / 3) • doubletTensor μ x y
  else
    (1 / (8 * Real.pi * μ)) •
      ((4 / (3 * a) - 3 * R / (8 * a ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (R / (8 * a ^ 2)) • unitDirOuter r)

/-- Definitional unfolding of `rpyTensor`. -/
theorem rpyTensor_def (μ a : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    rpyTensor μ a x y =
      let r := x - y
      let R := ‖r‖
      if 2 * a < R then
        stokesletTensor μ x y + ((2 * a ^ 2) / 3) • doubletTensor μ x y
      else
        (1 / (8 * Real.pi * μ)) •
          ((4 / (3 * a) - 3 * R / (8 * a ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
            (R / (8 * a ^ 2)) • unitDirOuter r) := by rfl

/-- Far-field Stokeslet-plus-doublet decomposition of `rpyTensor` when `2 * a < ‖x - y‖`. -/
theorem rpyTensor_farField (μ a : ℝ) {x y : EuclideanSpace ℝ (Fin 3)} (hR : 2 * a < ‖x - y‖) :
    rpyTensor μ a x y = stokesletTensor μ x y + ((2 * a ^ 2) / 3) • doubletTensor μ x y := by
  rw [rpyTensor_def]; dsimp only; split_ifs; rfl

/-- Overlap branch of `rpyTensor` when `‖x - y‖ ≤ 2 * a`. -/
theorem rpyTensor_nearField (μ a : ℝ) {x y : EuclideanSpace ℝ (Fin 3)} (hR : ‖x - y‖ ≤ 2 * a) :
    rpyTensor μ a x y =
      (1 / (8 * Real.pi * μ)) •
        ((4 / (3 * a) - 3 * ‖x - y‖ / (8 * a ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (‖x - y‖ / (8 * a ^ 2)) • unitDirOuter (x - y)) := by
  rw [rpyTensor_def]; dsimp only; split_ifs with h
  · exfalso; linarith
  · rfl

/-- Matrix symmetry of `rpyTensor μ a x y`. -/
theorem isSymm_rpyTensor (μ a : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    (rpyTensor μ a x y).IsSymm := by
  rw [rpyTensor_def]; dsimp only
  split_ifs
  · exact Matrix.IsSymm.add (isSymm_stokesletTensor μ x y)
      ((isSymm_doubletTensor μ x y).smul _)
  · rw [Matrix.IsSymm, transpose_smul, transpose_add, transpose_smul, transpose_one,
      transpose_smul, (isSymm_unitDirOuter (x - y)).eq]

/-- Exchange symmetry of `rpyTensor`: `rpyTensor μ a y x = rpyTensor μ a x y`. -/
theorem rpyTensor_comm (μ a : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    rpyTensor μ a y x = rpyTensor μ a x y := by
  simp only [rpyTensor_def, ← neg_sub x y, norm_neg, unitDirOuter_neg]
  split_ifs
  · rw [stokesletTensor_comm, doubletTensor_comm]
  · rfl

/-- Classical Stokes drag self-mobility `rpyTensor μ a x x = (1 / (6 * π * a * μ)) • 1` for
`0 < a`. -/
theorem rpyTensor_self (μ : ℝ) {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin 3)) :
    rpyTensor μ a x x = (1 / (6 * Real.pi * a * μ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [rpyTensor_nearField μ a (by simp [ha.le]), sub_self, norm_zero, unitDirOuter_zero]
  simp only [zero_div, zero_smul, add_zero, smul_smul]
  congr 1
  by_cases hμ : μ = 0
  · subst hμ; simp
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have ha' : a ≠ 0 := ha.ne'
    field_simp; ring

private lemma continuous_rpy_diagCoeff (μ : ℝ) {a : ℝ} (ha : 0 < a) :
    Continuous fun R : ℝ ↦
      if R ≤ 2 * a then (1 / (8 * Real.pi * μ)) * (4 / (3 * a) - 3 * R / (8 * a ^ 2))
      else (1 / (8 * Real.pi * μ)) * (R⁻¹ + (2 * a ^ 2 / 3) * (R ^ 3)⁻¹) := by
  refine continuous_if_le continuous_id continuous_const (by fun_prop) ?_ fun x hx ↦ ?_
  · refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.add (continuousOn_inv₀.mono fun x hx hx0 ↦ ?_)
      (ContinuousOn.mul continuousOn_const ((continuousOn_pow 3).inv₀ fun x hx hx0 ↦ ?_))
    · have hle : 2 * a ≤ x := hx; rw [Set.mem_singleton_iff] at hx0; linarith
    · have hle : 2 * a ≤ x := hx; exact pow_ne_zero 3 (by linarith) hx0
  · rw [hx]
    have ha' : a ≠ 0 := ha.ne'
    field_simp; ring

private lemma continuous_rpy_rankOne (μ : ℝ) {a : ℝ} (ha : 0 < a) :
    Continuous fun r : EuclideanSpace ℝ (Fin 3) ↦
      (if ‖r‖ ≤ 2 * a then (1 / (8 * Real.pi * μ)) * (‖r‖ / (8 * a ^ 2))
       else (1 / (8 * Real.pi * μ)) * (‖r‖⁻¹ - 2 * a ^ 2 * (‖r‖ ^ 3)⁻¹)) • unitDirOuter r := by
  rw [continuous_iff_continuousAt]
  intro r₀
  by_cases hr₀ : r₀ = 0
  · subst hr₀
    have hnear : (fun r : EuclideanSpace ℝ (Fin 3) ↦
          (if ‖r‖ ≤ 2 * a then (1 / (8 * Real.pi * μ)) * (‖r‖ / (8 * a ^ 2))
           else (1 / (8 * Real.pi * μ)) * (‖r‖⁻¹ - 2 * a ^ 2 * (‖r‖ ^ 3)⁻¹)) •
            unitDirOuter r) =ᶠ[𝓝 0]
        (fun r : EuclideanSpace ℝ (Fin 3) ↦
          ((1 / (8 * Real.pi * μ)) * (‖r‖ / (8 * a ^ 2))) • unitDirOuter r) := by
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) (by linarith)] with r hr
      have hle : ‖r‖ ≤ 2 * a := by rw [Metric.mem_ball, dist_zero_right] at hr; linarith
      split_ifs; rfl
    refine ContinuousAt.congr ?_ hnear.symm
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    rw [ContinuousAt, show ((1 / (8 * Real.pi * μ) * (‖(0 : EuclideanSpace ℝ (Fin 3))‖ /
        (8 * a ^ 2))) • unitDirOuter (0 : EuclideanSpace ℝ (Fin 3))) i j = 0 by simp]
    refine squeeze_zero_norm
      (a := fun r : EuclideanSpace ℝ (Fin 3) ↦ |1 / (8 * Real.pi * μ) * (‖r‖ / (8 * a ^ 2))|)
      (fun r ↦ ?_) ?_
    · simp only [Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      have hbd : |unitDirOuter r i j| ≤ 1 := by
        by_cases hr : r = 0
        · subst hr; simp
        · rw [unitDirOuter_apply_of_ne_zero hr, abs_mul, abs_inv, abs_sq, ← div_eq_inv_mul,
            abs_mul]
          have hnorm : 0 < ‖r‖ := norm_pos_iff.mpr hr
          refine (div_le_one (sq_pos_of_pos hnorm)).mpr ?_
          rw [sq]
          exact mul_le_mul (PiLp.norm_apply_le r i) (PiLp.norm_apply_le r j)
            (abs_nonneg _) (norm_nonneg _)
      calc |1 / (8 * Real.pi * μ) * (‖r‖ / (8 * a ^ 2)) * unitDirOuter r i j|
          = |1 / (8 * Real.pi * μ) * (‖r‖ / (8 * a ^ 2))| * |unitDirOuter r i j| := abs_mul _ _
        _ ≤ |1 / (8 * Real.pi * μ) * (‖r‖ / (8 * a ^ 2))| * 1 :=
            mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        _ = |1 / (8 * Real.pi * μ) * (‖r‖ / (8 * a ^ 2))| := mul_one _
    · simpa using (Continuous.abs ((continuous_const (y := 1 / (8 * Real.pi * μ))).mul
        (continuous_norm.div_const (8 * a ^ 2)))).tendsto (0 : EuclideanSpace ℝ (Fin 3))
  · have hc₂ : Continuous fun R : ℝ ↦
        if R ≤ 2 * a then (1 / (8 * Real.pi * μ)) * (R / (8 * a ^ 2))
        else (1 / (8 * Real.pi * μ)) * (R⁻¹ - 2 * a ^ 2 * (R ^ 3)⁻¹) := by
      refine continuous_if_le continuous_id continuous_const (by fun_prop) ?_ fun x hx ↦ ?_
      · have hle : ∀ x ∈ {x : ℝ | 2 * a ≤ x}, (0 : ℝ) < x := fun x hx ↦ by
          have : 2 * a ≤ x := hx; linarith
        refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub
          (continuousOn_inv₀.mono fun x hx hx0 ↦ (hle x hx).ne' (Set.mem_singleton_iff.mp hx0))
          (ContinuousOn.mul continuousOn_const ((continuousOn_pow 3).inv₀
            fun x hx ↦ pow_ne_zero 3 (hle x hx).ne')))
      · rw [hx]; have ha' : a ≠ 0 := ha.ne'; field_simp; ring
    have hU : ContinuousAt unitDirOuter r₀ := by
      have hne : ∀ᶠ r in 𝓝 r₀, unitDirOuter r =
          (‖r‖ ^ 2)⁻¹ • Matrix.vecMulVec (WithLp.ofLp r) (WithLp.ofLp r) := by
        filter_upwards [(isOpen_ne (x := (0 : EuclideanSpace ℝ (Fin 3)))).mem_nhds hr₀] with r hr
        rw [unitDirOuter_def]; split_ifs with h0
        · exfalso; exact hr (norm_eq_zero.mp h0)
        · rfl
      refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hne)
      refine ContinuousAt.smul
        ((continuousAt_id.norm.pow 2).inv₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hr₀)))
        (continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).continuousAt.mul
            (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).continuousAt))
    exact (hc₂.continuousAt.comp continuous_norm.continuousAt).smul hU

/-- Global continuity of the RPY tensor across both `x = y` and the overlap sphere
`‖x - y‖ = 2 * a` whenever `0 < a`. -/
theorem continuous_rpyTensor (μ : ℝ) {a : ℝ} (ha : 0 < a) :
    Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      rpyTensor μ a p.1 p.2 := by
  have hsplit : ∀ r : EuclideanSpace ℝ (Fin 3),
      rpyTensor μ a r 0 =
        (if ‖r‖ ≤ 2 * a then (1 / (8 * Real.pi * μ)) * (4 / (3 * a) - 3 * ‖r‖ / (8 * a ^ 2))
         else (1 / (8 * Real.pi * μ)) * (‖r‖⁻¹ + (2 * a ^ 2 / 3) * (‖r‖ ^ 3)⁻¹)) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (if ‖r‖ ≤ 2 * a then (1 / (8 * Real.pi * μ)) * (‖r‖ / (8 * a ^ 2))
         else (1 / (8 * Real.pi * μ)) * (‖r‖⁻¹ - 2 * a ^ 2 * (‖r‖ ^ 3)⁻¹)) • unitDirOuter r := by
    intro r
    rw [rpyTensor_def]; dsimp only; simp only [sub_zero]
    split_ifs with h1 h2 h2
    · linarith
    · rw [stokesletTensor_def, doubletTensor_def]; simp only [sub_zero]
      ext i j; simp; ring
    · ext i j; simp; ring
    · linarith
  have heq : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      rpyTensor μ a p.1 p.2) = fun p ↦ rpyTensor μ a (p.1 - p.2) 0 := by
    ext ⟨x, y⟩ i j
    simp only [rpyTensor_def, stokesletTensor_def, doubletTensor_def, sub_zero]
  rw [heq]
  simp_rw [hsplit]
  have hsub : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      p.1 - p.2) := continuous_fst.sub continuous_snd
  exact (((continuous_rpy_diagCoeff μ ha).comp continuous_norm).smul continuous_const
    |>.add (continuous_rpy_rankOne μ ha)).comp hsub

/-! ### 2. Grand RPY Mobility Matrix and Unconditional Positive-Definiteness -/

/-- Grand RPY mobility matrix for a finite family of blob centers
`x : ι → EuclideanSpace ℝ (Fin 3)`. -/
def grandRPYMatrix {ι : Type*} (μ a : ℝ) (x : ι → EuclideanSpace ℝ (Fin 3)) :
    Matrix (ι × Fin 3) (ι × Fin 3) ℝ :=
  Matrix.of fun p q ↦ rpyTensor μ a (x p.1) (x q.1) p.2 q.2

/-- Definitional unfolding of `grandRPYMatrix`. -/
theorem grandRPYMatrix_def {ι : Type*} (μ a : ℝ) (x : ι → EuclideanSpace ℝ (Fin 3)) :
    grandRPYMatrix μ a x = Matrix.of fun p q ↦ rpyTensor μ a (x p.1) (x q.1) p.2 q.2 := by rfl

/-- Entrywise formula for `grandRPYMatrix`. -/
@[simp, grind =] theorem grandRPYMatrix_apply {ι : Type*} (μ a : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 3)) (p q : ι) (i j : Fin 3) :
    grandRPYMatrix μ a x (p, i) (q, j) = rpyTensor μ a (x p) (x q) i j := by rfl

/-- Matrix symmetry of `grandRPYMatrix`. -/
theorem isSymm_grandRPYMatrix {ι : Type*} (μ a : ℝ) (x : ι → EuclideanSpace ℝ (Fin 3)) :
    (grandRPYMatrix μ a x).IsSymm := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [transpose_apply, grandRPYMatrix_apply, rpyTensor_comm μ a (x p) (x q)]
  rw [(isSymm_rpyTensor μ a (x p) (x q)).apply j i]

/-- Convolution vector kernel
$g_a(\mathbf{r}) = -\frac{\mathbf{r}}{4\pi\|\mathbf{r}\|^3} \mathbf{1}_{\|\mathbf{r}\| > a}$.
-/
def gKernel (a : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  if ‖r‖ ≤ a then 0 else -(1 / (4 * Real.pi * ‖r‖ ^ 3)) • WithLp.ofLp r

/-- Definitional unfolding of `gKernel`. -/
theorem gKernel_def (a : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    gKernel a r = if ‖r‖ ≤ a then 0 else -(1 / (4 * Real.pi * ‖r‖ ^ 3)) • WithLp.ofLp r := by
  rfl

/-- Matrix convolution square-root kernel
$\mathbf{H}_{\mu,a}(\mathbf{r}) = \frac{1}{\sqrt{\mu}} \widehat{g_a(\mathbf{r})}$ satisfying
$\mathbf{H}_{\mu,a}(\mathbf{r})\mathbf{F} = \frac{1}{\sqrt{\mu}}(g_a(\mathbf{r}) \times
\mathbf{F})$. -/
def HKernel (μ a : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / Real.sqrt μ) • TauCeti.crossProductMatrix ℝ (gKernel a r)

/-- Definitional unfolding of `HKernel`. -/
theorem HKernel_def (μ a : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    HKernel μ a r = (1 / Real.sqrt μ) • TauCeti.crossProductMatrix ℝ (gKernel a r) := by rfl

/-- Action of `HKernel μ a r` as a scaled 3D cross product. -/
@[simp, grind =] theorem HKernel_mulVec (μ a : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (F : Fin 3 → ℝ) :
    HKernel μ a r *ᵥ F = (1 / Real.sqrt μ) • (gKernel a r ⨯₃ F) := by
  rw [HKernel_def, smul_mulVec, TauCeti.crossProductMatrix_mulVec]

/-- Squared Euclidean norm of the convolution vector kernel `gKernel a r`. -/
theorem gKernel_norm_sq {a : ℝ} (ha : 0 < a) (r : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (gKernel a r)‖ ^ 2 =
      if ‖r‖ ≤ a then 0 else (16 * Real.pi ^ 2 * ‖r‖ ^ 4)⁻¹ := by
  rw [gKernel_def]
  split_ifs with h
  · simp
  · have hr : 0 < ‖r‖ := lt_of_lt_of_le ha (not_le.mp h).le
    have h1 : WithLp.toLp 2 (-(1 / (4 * Real.pi * ‖r‖ ^ 3)) • WithLp.ofLp r) =
        -(1 / (4 * Real.pi * ‖r‖ ^ 3)) • r := by ext i; simp
    rw [h1, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hr0 : ‖r‖ ≠ 0 := hr.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring


/-- Integrability of `‖gKernel a z‖²` over `ℝ³` for `0 < a`. -/
theorem integrable_gKernel_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖WithLp.toLp 2 (gKernel a z)‖ ^ 2 := by
  let C : ℝ := ((1 + a⁻¹) ^ 4) / (16 * Real.pi ^ 2)
  have hbound : ∀ z : EuclideanSpace ℝ (Fin 3),
      ‖‖WithLp.toLp 2 (gKernel a z)‖ ^ 2‖ ≤ C * (1 + ‖z‖) ^ (-4 : ℝ) := fun z ↦ by
    rw [gKernel_norm_sq ha, Real.norm_of_nonneg (by split_ifs <;> positivity)]
    split_ifs with hz
    · positivity
    · have hz0 : 0 < ‖z‖ := lt_of_lt_of_le ha (not_le.mp hz).le
      have h1 : 1 + ‖z‖ ≤ (1 + a⁻¹) * ‖z‖ := by
        have : 1 ≤ a⁻¹ * ‖z‖ := by rw [← div_eq_inv_mul, one_le_div ha]; exact (not_le.mp hz).le
        linarith
      have h2 : (1 + ‖z‖) ^ 4 ≤ (1 + a⁻¹) ^ 4 * ‖z‖ ^ 4 := by
        calc (1 + ‖z‖) ^ 4 ≤ ((1 + a⁻¹) * ‖z‖) ^ 4 := by gcongr
          _ = (1 + a⁻¹) ^ 4 * ‖z‖ ^ 4 := by ring
      rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      calc (16 * Real.pi ^ 2 * ‖z‖ ^ 4)⁻¹
          = (16 * Real.pi ^ 2)⁻¹ * (‖z‖ ^ 4)⁻¹ := by ring
        _ ≤ (16 * Real.pi ^ 2)⁻¹ * ((1 + a⁻¹) ^ 4 * ((1 + ‖z‖) ^ 4)⁻¹) := by
            gcongr; rw [inv_le_iff_one_le_mul₀ (by positivity)]
            calc 1 = (1 + ‖z‖) ^ 4 * ((1 + ‖z‖) ^ 4)⁻¹ := by field_simp
              _ ≤ ((1 + a⁻¹) ^ 4 * ‖z‖ ^ 4) * ((1 + ‖z‖) ^ 4)⁻¹ := by gcongr
              _ = (1 + a⁻¹) ^ 4 * ((1 + ‖z‖) ^ 4)⁻¹ * ‖z‖ ^ 4 := by ring
        _ = C * ((1 + ‖z‖) ^ 4)⁻¹ := by simp only [C]; ring
  have hmeas : Measurable fun z : EuclideanSpace ℝ (Fin 3) ↦
      if ‖z‖ ≤ a then (0 : ℝ) else (16 * Real.pi ^ 2 * ‖z‖ ^ 4)⁻¹ :=
    Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      measurable_const (measurable_const.mul (continuous_norm.measurable.pow_const 4)).inv
  have haes : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖WithLp.toLp 2 (gKernel a z)‖ ^ 2) volume := by
    simp_rw [gKernel_norm_sq ha]; exact hmeas.aestronglyMeasurable
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖z‖) ^ (-4 : ℝ)) volume :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  exact (hint.const_mul C).mono' haes (Filter.Eventually.of_forall hbound)

private lemma measurable_gKernel (a : ℝ) :
    Measurable fun z : EuclideanSpace ℝ (Fin 3) ↦ gKernel a z := by
  simp_rw [gKernel_def]
  refine Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    measurable_const ?_
  have h1 : Measurable fun z : EuclideanSpace ℝ (Fin 3) ↦ -(1 / (4 * Real.pi * ‖z‖ ^ 3)) :=
    (measurable_const.div (measurable_const.mul
      (continuous_norm.measurable.pow_const 3))).neg
  have h2 : Measurable fun z : EuclideanSpace ℝ (Fin 3) ↦ WithLp.ofLp z :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable
  exact h1.smul h2

private lemma norm_HKernel_mulVec_le {μ : ℝ} (hμ : 0 < μ) (a : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (F : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 (HKernel μ a r *ᵥ F)‖ ≤
      (1 / Real.sqrt μ) * (‖WithLp.toLp 2 (gKernel a r)‖ * ‖WithLp.toLp 2 F‖) := by
  have hcross : ∀ u v : Fin 3 → ℝ,
      ‖WithLp.toLp 2 (u ⨯₃ v)‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := fun u v ↦ by
    have hdot : ∀ w : Fin 3 → ℝ, ‖WithLp.toLp 2 w‖ ^ 2 = w ⬝ᵥ w := fun w ↦ by
      rw [EuclideanSpace.norm_sq_eq, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]; simp [sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 (u ⨯₃ v)),
      mul_nonneg (norm_nonneg (WithLp.toLp 2 u)) (norm_nonneg (WithLp.toLp 2 v)),
      show ‖WithLp.toLp 2 (u ⨯₃ v)‖ ^ 2 ≤ (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) ^ 2 by
        rw [hdot, cross_dot_cross, mul_pow, hdot, hdot, dotProduct_comm v u]
        linarith [sq_nonneg (u ⬝ᵥ v)]]
  rw [HKernel_mulVec]
  change ‖(1 / Real.sqrt μ) • WithLp.toLp 2 (gKernel a r ⨯₃ F)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hcross _ _) (by positivity)

private lemma dotProduct_toLp (u v : Fin 3 → ℝ) :
    u ⬝ᵥ v = ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ := by
  rw [PiLp.inner_apply]; dsimp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma dotProduct_eq_inner (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp u ⬝ᵥ WithLp.ofLp v = ⟪u, v⟫_ℝ :=
  dotProduct_toLp u.ofLp v.ofLp

/-- Pointwise Cauchy--Schwarz bound on `(HKernel μ a r₁ *ᵥ F₁) ⬝ᵥ (HKernel μ a r₂ *ᵥ F₂)`. -/
theorem abs_dotProduct_HKernel_le {μ : ℝ} (hμ : 0 < μ) (a : ℝ)
    (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) (F₁ F₂ : Fin 3 → ℝ) :
    |(HKernel μ a r₁ *ᵥ F₁) ⬝ᵥ (HKernel μ a r₂ *ᵥ F₂)| ≤
      (‖WithLp.toLp 2 F₁‖ * ‖WithLp.toLp 2 F₂‖ / μ) *
        (‖WithLp.toLp 2 (gKernel a r₁)‖ * ‖WithLp.toLp 2 (gKernel a r₂)‖) := by
  have hcs : |(HKernel μ a r₁ *ᵥ F₁) ⬝ᵥ (HKernel μ a r₂ *ᵥ F₂)| ≤
      ‖WithLp.toLp 2 (HKernel μ a r₁ *ᵥ F₁)‖ * ‖WithLp.toLp 2 (HKernel μ a r₂ *ᵥ F₂)‖ := by
    rw [dotProduct_toLp]; exact abs_real_inner_le_norm _ _
  calc |(HKernel μ a r₁ *ᵥ F₁) ⬝ᵥ (HKernel μ a r₂ *ᵥ F₂)|
      ≤ _ := hcs
    _ ≤ ((1 / Real.sqrt μ) * (‖WithLp.toLp 2 (gKernel a r₁)‖ * ‖WithLp.toLp 2 F₁‖)) *
          ((1 / Real.sqrt μ) * (‖WithLp.toLp 2 (gKernel a r₂)‖ * ‖WithLp.toLp 2 F₂‖)) :=
          mul_le_mul (norm_HKernel_mulVec_le hμ a r₁ F₁) (norm_HKernel_mulVec_le hμ a r₂ F₂)
            (norm_nonneg _) (by positivity)
    _ = (‖WithLp.toLp 2 F₁‖ * ‖WithLp.toLp 2 F₂‖ / (Real.sqrt μ * Real.sqrt μ)) *
          (‖WithLp.toLp 2 (gKernel a r₁)‖ * ‖WithLp.toLp 2 (gKernel a r₂)‖) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hμ.le]

/-- Integrability of the pointwise inner product
`z ↦ (HKernel μ a (z - x) *ᵥ F₁) ⬝ᵥ (HKernel μ a (z - y) *ᵥ F₂)` on `ℝ³`. -/
theorem integrable_HKernel_mulVec_dotProduct {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (x y : EuclideanSpace ℝ (Fin 3)) (F₁ F₂ : Fin 3 → ℝ) :
    Integrable fun z : EuclideanSpace ℝ (Fin 3) ↦
      (HKernel μ a (z - x) *ᵥ F₁) ⬝ᵥ (HKernel μ a (z - y) *ᵥ F₂) := by
  let B : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦
    (‖WithLp.toLp 2 F₁‖ * ‖WithLp.toLp 2 F₂‖ / (2 * μ)) *
      (‖WithLp.toLp 2 (gKernel a (z - x))‖ ^ 2 + ‖WithLp.toLp 2 (gKernel a (z - y))‖ ^ 2)
  have hB : Integrable B volume :=
    ((integrable_gKernel_norm_sq ha).comp_sub_right x |>.add
      ((integrable_gKernel_norm_sq ha).comp_sub_right y)).const_mul _
  have hm : ∀ (p : EuclideanSpace ℝ (Fin 3)) (F : Fin 3 → ℝ),
      Measurable fun z ↦ HKernel μ a (z - p) *ᵥ F := fun p F ↦ by
    have hg : Measurable fun z ↦ gKernel a (z - p) :=
      (measurable_gKernel a).comp (continuous_id.sub continuous_const).measurable
    simp_rw [HKernel_mulVec]
    refine measurable_pi_iff.mpr fun i ↦ measurable_const.mul ?_
    fin_cases i <;>
      exact (((measurable_pi_apply _).comp hg).mul measurable_const).sub
        (((measurable_pi_apply _).comp hg).mul measurable_const)
  have hmeas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 3) ↦
      (HKernel μ a (z - x) *ᵥ F₁) ⬝ᵥ (HKernel μ a (z - y) *ᵥ F₂)) volume :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).comp (hm x F₁)).mul
        ((measurable_pi_apply i).comp (hm y F₂))).aestronglyMeasurable
  refine hB.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (abs_dotProduct_HKernel_le hμ a (z - x) (z - y) F₁ F₂).trans ?_
  calc (‖WithLp.toLp 2 F₁‖ * ‖WithLp.toLp 2 F₂‖ / μ) *
        (‖WithLp.toLp 2 (gKernel a (z - x))‖ * ‖WithLp.toLp 2 (gKernel a (z - y))‖)
      ≤ (‖WithLp.toLp 2 F₁‖ * ‖WithLp.toLp 2 F₂‖ / μ) *
          ((‖WithLp.toLp 2 (gKernel a (z - x))‖ ^ 2 +
            ‖WithLp.toLp 2 (gKernel a (z - y))‖ ^ 2) / 2) := by
          gcongr
          linarith [sq_nonneg (‖WithLp.toLp 2 (gKernel a (z - x))‖ -
            ‖WithLp.toLp 2 (gKernel a (z - y))‖)]
    _ = B z := by simp only [B]; ring


private lemma cross_smul_left (c : ℝ) (u v : Fin 3 → ℝ) : (c • u) ⨯₃ v = c • (u ⨯₃ v) := by
  ext i
  match i with
  | 0 =>
    simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, cross_apply, Matrix.cons_val_zero]; ring
  | 1 =>
    simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  | 2 =>
    simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, cross_apply, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring


/-- Orthogonal frame equivariance of the convolution kernel inner product under `O(3)`. -/
theorem HKernel_linearIsometryEquiv {μ a : ℝ}
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) (F₁ F₂ : Fin 3 → ℝ) :
    (HKernel μ a (Q r₁) *ᵥ F₁) ⬝ᵥ (HKernel μ a (Q r₂) *ᵥ F₂) =
      (HKernel μ a r₁ *ᵥ (Q.symm (WithLp.toLp 2 F₁)).ofLp) ⬝ᵥ
        (HKernel μ a r₂ *ᵥ (Q.symm (WithLp.toLp 2 F₂)).ofLp) := by
  simp only [HKernel_mulVec, gKernel_def, Q.norm_map]
  split_ifs with h1 h2 h2
  · simp
  · simp
  · simp
  · rw [cross_smul_left, cross_smul_left, smul_smul, smul_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, cross_dot_cross]
    rw [cross_smul_left, cross_smul_left, smul_smul, smul_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, cross_dot_cross]
    have hi1 : WithLp.ofLp (Q r₁) ⬝ᵥ WithLp.ofLp (Q r₂) = WithLp.ofLp r₁ ⬝ᵥ WithLp.ofLp r₂ := by
      rw [dotProduct_eq_inner, dotProduct_eq_inner, Q.inner_map_map]
    have hi2 : F₁ ⬝ᵥ F₂ =
        WithLp.ofLp (Q.symm (WithLp.toLp 2 F₁)) ⬝ᵥ WithLp.ofLp (Q.symm (WithLp.toLp 2 F₂)) := by
      rw [dotProduct_toLp F₁ F₂, dotProduct_eq_inner, Q.symm.inner_map_map]
    have hi3 : WithLp.ofLp (Q r₁) ⬝ᵥ F₂ =
        WithLp.ofLp r₁ ⬝ᵥ WithLp.ofLp (Q.symm (WithLp.toLp 2 F₂)) := by
      rw [dotProduct_toLp (Q r₁).ofLp F₂, dotProduct_eq_inner,
        ← Q.inner_map_map r₁ (Q.symm (WithLp.toLp 2 F₂)), Q.apply_symm_apply]
    have hi4 : F₁ ⬝ᵥ WithLp.ofLp (Q r₂) =
        WithLp.ofLp (Q.symm (WithLp.toLp 2 F₁)) ⬝ᵥ WithLp.ofLp r₂ := by
      rw [dotProduct_toLp F₁ (Q r₂).ofLp, dotProduct_eq_inner,
        ← Q.inner_map_map (Q.symm (WithLp.toLp 2 F₁)) r₂, Q.apply_symm_apply]
    rw [hi1, hi2, hi3, hi4]

/-- Orthogonal frame equivariance of the RPY mobility tensor `rpyTensor` under `O(3)`. -/
theorem rpyTensor_linearIsometryEquiv {μ a : ℝ}
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) (F₁ F₂ : Fin 3 → ℝ) :
    F₁ ⬝ᵥ (rpyTensor μ a (Q r₁) (Q r₂) *ᵥ F₂) =
      (Q.symm (WithLp.toLp 2 F₁)).ofLp ⬝ᵥ
        (rpyTensor μ a r₁ r₂ *ᵥ (Q.symm (WithLp.toLp 2 F₂)).ofLp) := by
  let G₁ := (Q.symm (WithLp.toLp 2 F₁)).ofLp
  let G₂ := (Q.symm (WithLp.toLp 2 F₂)).ofLp
  have hQsub : Q r₁ - Q r₂ = Q (r₁ - r₂) := (Q.map_sub r₁ r₂).symm
  have hn : ‖Q r₁ - Q r₂‖ = ‖r₁ - r₂‖ := by rw [hQsub, Q.norm_map]
  have hd : F₁ ⬝ᵥ F₂ = G₁ ⬝ᵥ G₂ := by
    rw [dotProduct_toLp F₁ F₂, dotProduct_eq_inner, Q.symm.inner_map_map]
  have hu : F₁ ⬝ᵥ (unitDirOuter (Q r₁ - Q r₂) *ᵥ F₂) =
      G₁ ⬝ᵥ (unitDirOuter (r₁ - r₂) *ᵥ G₂) := by
    rw [hQsub, unitDirOuter_mulVec, unitDirOuter_mulVec, Q.norm_map]
    split_ifs with h0
    · simp
    · rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have ha1 : (Q (r₁ - r₂)).ofLp ⬝ᵥ F₂ = (r₁ - r₂).ofLp ⬝ᵥ G₂ := by
        rw [dotProduct_toLp _ F₂, dotProduct_eq_inner,
          ← Q.inner_map_map (r₁ - r₂) (Q.symm (WithLp.toLp 2 F₂)), Q.apply_symm_apply]
      have ha2 : F₁ ⬝ᵥ (Q (r₁ - r₂)).ofLp = G₁ ⬝ᵥ (r₁ - r₂).ofLp := by
        rw [dotProduct_toLp F₁ _, dotProduct_eq_inner,
          ← Q.inner_map_map (Q.symm (WithLp.toLp 2 F₁)) (r₁ - r₂), Q.apply_symm_apply]
      rw [ha1, ha2]
  change F₁ ⬝ᵥ (rpyTensor μ a (Q r₁) (Q r₂) *ᵥ F₂) = G₁ ⬝ᵥ (rpyTensor μ a r₁ r₂ *ᵥ G₂)
  simp only [rpyTensor_def, stokesletTensor_def, doubletTensor_def, hn]
  split_ifs <;>
    simp only [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hd, hu]

/-- Continuity of `y ↦ gKernel a (y - x)` away from the sphere `‖z - x‖ = a`. -/
theorem continuousAt_gKernel_of_norm_ne {a : ℝ} (ha : 0 ≤ a)
    (x : EuclideanSpace ℝ (Fin 3)) {z : EuclideanSpace ℝ (Fin 3)} (hz : ‖z - x‖ ≠ a) :
    ContinuousAt (fun y ↦ gKernel a (y - x)) z := by
  have hsub : ContinuousAt (fun y ↦ y - x) z := (continuous_id.sub continuous_const).continuousAt
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · refine ContinuousAt.congr (f := fun _ ↦ 0) continuousAt_const ?_
    filter_upwards [Metric.ball_mem_nhds z (sub_pos.mpr hlt)] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h1 : ‖y - x‖ ≤ a := by
      calc ‖y - x‖ = ‖(y - z) + (z - x)‖ := by congr 1; abel
        _ ≤ ‖y - z‖ + ‖z - x‖ := norm_add_le _ _
        _ ≤ a := by linarith
    simp [gKernel_def, h1]
  · have hc : ContinuousAt (fun r : EuclideanSpace ℝ (Fin 3) ↦
        -(1 / (4 * Real.pi * ‖r‖ ^ 3)) • WithLp.ofLp r) (z - x) := by
      have hzx0 : 0 < ‖z - x‖ := lt_of_le_of_lt ha hgt
      have hpos : 4 * Real.pi * ‖z - x‖ ^ 3 ≠ 0 := by positivity
      exact (((continuousAt_const.div (continuousAt_const.mul (continuousAt_id.norm.pow 3))
        hpos).neg).smul (PiLp.continuous_ofLp 2 (fun _ ↦ ℝ)).continuousAt)
    have hcomp : ContinuousAt
        (fun y ↦ -(1 / (4 * Real.pi * ‖y - x‖ ^ 3)) • WithLp.ofLp (y - x)) z :=
      ContinuousAt.comp (g := fun r : EuclideanSpace ℝ (Fin 3) ↦
        -(1 / (4 * Real.pi * ‖r‖ ^ 3)) • WithLp.ofLp r) (f := fun y ↦ y - x) hc hsub
    refine hcomp.congr ?_
    filter_upwards [Metric.ball_mem_nhds z (sub_pos.mpr hgt)] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h1 : ¬ ‖y - x‖ ≤ a := by
      have htr : ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := by
        calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by congr 1; abel
          _ ≤ ‖z - y‖ + ‖y - x‖ := norm_add_le _ _
      rw [norm_sub_rev z y] at htr; linarith
    simp [gKernel_def, h1]

/-- Continuity of `y ↦ HKernel μ a (y - x) *ᵥ F` away from the sphere `‖z - x‖ = a`. -/
theorem continuousAt_HKernel_mulVec_of_norm_ne {μ a : ℝ} (ha : 0 ≤ a)
    (x : EuclideanSpace ℝ (Fin 3)) (F : Fin 3 → ℝ)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : ‖z - x‖ ≠ a) :
    ContinuousAt (fun y ↦ HKernel μ a (y - x) *ᵥ F) z := by
  have hg := continuousAt_gKernel_of_norm_ne ha x hz
  refine continuousAt_pi.mpr fun i ↦ ?_
  simp only [HKernel_mulVec]
  refine ContinuousAt.smul continuousAt_const ?_
  fin_cases i
  · exact ((continuousAt_pi.mp hg 1).mul continuousAt_const).sub
      ((continuousAt_pi.mp hg 2).mul continuousAt_const)
  · exact ((continuousAt_pi.mp hg 2).mul continuousAt_const).sub
      ((continuousAt_pi.mp hg 0).mul continuousAt_const)
  · exact ((continuousAt_pi.mp hg 0).mul continuousAt_const).sub
      ((continuousAt_pi.mp hg 1).mul continuousAt_const)

/-- For any unit vector `u` in `ℝ³`, there exists an orthogonal transformation in `O(3)` mapping
the third standard basis vector `!₂[0, 0, 1]` to `u`. -/
theorem exists_linearIsometryEquiv_map_e3 {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    ∃ Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), Q !₂[0, 0, 1] = u := by
  let e2 : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  have he2_norm : ‖e2‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [e2]
  by_cases h : u = e2
  · exact ⟨LinearIsometryEquiv.refl ℝ _, by simp [h, e2]⟩
  · let w : EuclideanSpace ℝ (Fin 3) := u - e2
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr h
    have hw0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    let c : ℝ := 2 / ‖w‖ ^ 2
    let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v ↦ v - (c * ⟪v, w⟫_ℝ) • w
    have hinv : ∀ v, f (f v) = v := fun v ↦ by
      have hw2 : ⟪w, w⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
      have hfw : ⟪f v, w⟫_ℝ = -⟪v, w⟫_ℝ := by
        dsimp only [f]
        rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, hw2]
        dsimp only [c]; field_simp; ring
      dsimp only [f] at hfw ⊢
      rw [hfw]; ext i; simp
    have hnorm : ∀ v, ‖f v‖ = ‖v‖ := fun v ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      dsimp only [f]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, real_inner_comm w v]
      dsimp only [c]; field_simp; ring
    refine ⟨{
      toFun := f
      invFun := f
      map_add' := fun x y ↦ by
        dsimp only [f]
        rw [inner_add_left, mul_add, add_smul]
        ext i; simp; ring
      map_smul' := fun r x ↦ by
        dsimp only [f, RingHom.id_apply]
        rw [inner_smul_left, starRingEnd_apply, star_trivial]
        ext i; simp [smul_eq_mul]; ring
      left_inv := hinv
      right_inv := hinv
      norm_map' := hnorm }, ?_⟩
    change f e2 = u
    have hdot : ‖w‖ ^ 2 = -2 * ⟪e2, w⟫_ℝ := by
      have h1 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
      have h2 : ⟪e2, e2⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he2_norm, one_pow]
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [w]
      rw [inner_sub_right, inner_sub_left, inner_sub_left, inner_sub_right, h1, h2,
        real_inner_comm u e2]
      ring
    dsimp only [f, c]
    have hwe : ⟪e2, w⟫_ℝ ≠ 0 := fun h0 ↦ hw0 (by rw [← sq_eq_zero_iff, hdot, h0, mul_zero])
    rw [show 2 / ‖w‖ ^ 2 * ⟪e2, w⟫_ℝ = -1 by rw [hdot]; field_simp]
    ext i; simp [w]

end Papers.arxiv_2408_15913
