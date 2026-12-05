module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klingler, Tim Netzer, "Homotopy
   Methods for Convex Optimization", arXiv:2403.02095, https://arxiv.org/abs/2403.02095, DOI:
   https://doi.org/10.1137/24m1693416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02095.SingleConstraintHomotopy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Closest-Point Distance Homotopy Example on a Planar Log-Sum-Exp Body

Complete `[0, 1]` ODE trajectory and closest-point optimality for the planar four-exponential
log-sum-exp distance problem (`arXiv:2403.02095`, App. B, `\label{ex:convexOptimization problem2}`),
under standard Lean axioms.

## Main declarations

* `isMinOn_norm_sub_iff_isMaxOn_neg_norm_sub`, `distHomotopyObj_one`,
  `isMinOn_norm_sub_iff_isMaxOn_distHomotopyObj_one`,
  `isMaxOn_distHomotopyObj_example20_one_iff_isMinOn`: closest-point equivalence at `t = 1`.
* `example20_coord1_lt`, `concaveSublevel_example20_coord1_lt`,
  `gradient_distHomotopyObj_apply`, `gradient_distHomotopyObj_example20_coord1_pos`,
  `concaveSublevel_example20_ne_and_grad_pos`: domain bound `x.ofLp 1 < 279 / 112 < 5 / 2` on
  `C₀ ∪ C₁`, separation from `example20Y`, and positive second-coordinate gradient.
* `dotProduct_hessianMatrix_example20P1`, `example20P1_isHessianStrictConcaveAt`,
  `isHessianStrictConcaveAt_example20_homotopy`, `isStrictlyQuasiConcaveAt_example20_homotopy`:
  global Hessian strict concavity of `example20P1` and `concaveHomotopy` on `[0, 1]`.
* `squash`, `capCoord`, `contDiff_capCoord`, `capCoord_eq_self`, `deriv_capCoord_pos`,
  `capCoord_lt`, `existsUnique_optimal_homotopy_path_example20`: smooth coordinate-capping
  surrogate, global `[0, 1]` trajectory existence/uniqueness, and closest-point optimality.

## Source correspondence

From `main.tex` (`arXiv:2403.02095`), Appendix B,
`\label{ex:convexOptimization problem2}` (`main.tex` L1043–L1061).
-/

public section

namespace Papers.arxiv_2403_02095

open Filter Matrix Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace NNReal Pointwise Real

/-! ### 1. Closest-Point Equivalence -/

/-- Minimizing `‖x - y‖` on `S` is equivalent to maximizing `-‖x - y‖` on `S`. -/
theorem isMinOn_norm_sub_iff_isMaxOn_neg_norm_sub {E : Type*} [NormedAddCommGroup E]
    (y : E) (S : Set E) (a : E) :
    IsMinOn (fun x ↦ ‖x - y‖) S a ↔ IsMaxOn (fun x ↦ -‖x - y‖) S a := by
  simp [IsMinOn, IsMaxOn, IsMinFilter, IsMaxFilter]

/-- At `t = 1`, `distHomotopyObj w y 1 x = -‖x - y‖`. -/
theorem distHomotopyObj_one {n : ℕ} (w y x : EuclideanSpace ℝ (Fin n)) :
    distHomotopyObj w y 1 x = -‖x - y‖ := by simp

/-- Minimizing `‖x - y‖` on `S` is equivalent to maximizing `distHomotopyObj w y 1` on `S`. -/
theorem isMinOn_norm_sub_iff_isMaxOn_distHomotopyObj_one {n : ℕ}
    (w y : EuclideanSpace ℝ (Fin n)) (S : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun x ↦ ‖x - y‖) S a ↔ IsMaxOn (distHomotopyObj w y 1) S a := by
  rw [isMinOn_norm_sub_iff_isMaxOn_neg_norm_sub]; simp [IsMaxOn, IsMaxFilter]

/-- On `C₁ = {x | 0 ≤ example20P1 x}`, maximizing `distHomotopyObj example20W example20Y 1` is
equivalent to minimizing `‖x - example20Y‖`. -/
theorem isMaxOn_distHomotopyObj_example20_one_iff_isMinOn (a : EuclideanSpace ℝ (Fin 2)) :
    IsMaxOn (distHomotopyObj example20W example20Y 1)
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ example20P1 x} a ↔
    IsMinOn (fun x ↦ ‖x - example20Y‖)
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ example20P1 x} a :=
  (isMinOn_norm_sub_iff_isMaxOn_distHomotopyObj_one example20W example20Y _ a).symm

/-! ### 2. Domain Coordinate Bound and Nonvanishing `y`-Gradient -/

private lemma inner_gradient_eq_fderiv_cp {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} : ⟪∇ g x, v⟫_ℝ = fderiv ℝ g x v := by
  change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ g x) v = fderiv ℝ g x v
  simp [gradient]

private lemma five_ninths_mul_exp_five_lt : (5 / 9 : ℝ) * Real.exp 5 < Real.exp (31 / 7) := by
  have hexp1 : Real.exp 1 < 11 / 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow7 : (Real.exp (4 / 7)) ^ 7 < (9 / 5 : ℝ) ^ 7 := calc
    (Real.exp (4 / 7)) ^ 7 = Real.exp ((7 : ℕ) * (4 / 7)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp ((4 : ℕ) * (1 : ℝ)) := by norm_num
    _ = (Real.exp 1) ^ 4 := Real.exp_nat_mul 1 4
    _ < (11 / 4 : ℝ) ^ 4 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    _ < (9 / 5 : ℝ) ^ 7 := by norm_num
  have hexp47_lt := lt_of_pow_lt_pow_left₀ 7 (by norm_num : (0 : ℝ) ≤ 9 / 5) hpow7
  rw [show (5 : ℝ) = 4 / 7 + 31 / 7 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos (31 / 7)]

/-- Every point `x ∈ closedBall 0 1 ∪ {x | 0 ≤ example20P1 x}` satisfies the strict second
coordinate bound `x.ofLp 1 < 279 / 112` (note `279 / 112 < 5 / 2`). -/
theorem example20_coord1_lt {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ example20P1 x}) :
    x.ofLp 1 < 279 / 112 := by
  rcases hx with hx_ball | hx_c1
  · rw [mem_closedBall, dist_zero_right] at hx_ball
    have hns : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp 0), norm_nonneg x]
  · change 0 ≤ example20P1 x at hx_c1; rw [example20P1_apply] at hx_c1
    have hsum_pos : 0 < ∑ k : Fin 4, Real.exp ⟪example20B k, x⟫_ℝ :=
      Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hsum_le : ∑ k : Fin 4, Real.exp ⟪example20B k, x⟫_ℝ ≤ Real.exp 5 :=
      (Real.exp_log hsum_pos).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
    rw [Fin.sum_univ_four] at hsum_le
    have h01_lt : Real.exp ⟪example20B 0, x⟫_ℝ + Real.exp ⟪example20B 1, x⟫_ℝ < Real.exp 5 := by
      linarith [Real.exp_pos ⟪example20B 2, x⟫_ℝ, Real.exp_pos ⟪example20B 3, x⟫_ℝ]
    have hcombo : (4 / 9 : ℝ) * ⟪example20B 0, x⟫_ℝ + (5 / 9 : ℝ) * ⟪example20B 1, x⟫_ℝ =
        (16 / 9 : ℝ) * x.ofLp 1 := by
      simp [example20B_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
    have hconv := convexOn_exp.2 (mem_univ ⟪example20B 0, x⟫_ℝ) (mem_univ ⟪example20B 1, x⟫_ℝ)
      (by norm_num : (0 : ℝ) ≤ 4 / 9) (by norm_num : (0 : ℝ) ≤ 5 / 9) (by norm_num)
    simp only [smul_eq_mul, hcombo] at hconv
    have hexp_lt : Real.exp ((16 / 9 : ℝ) * x.ofLp 1) < Real.exp (31 / 7) := by
      linarith [Real.exp_pos ⟪example20B 0, x⟫_ℝ, five_ninths_mul_exp_five_lt]
    linarith [Real.exp_lt_exp.mp hexp_lt]

/-- For every `t ∈ [0, 1]`, every point `x` in `concaveSublevel (concaveHomotopy ... t)` satisfies
`x.ofLp 1 < 279 / 112`. -/
theorem concaveSublevel_example20_coord1_lt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ concaveSublevel (concaveHomotopy unitBallQuadFun example20P1 t)) :
    x.ofLp 1 < 279 / 112 := by
  have hsub := concaveSublevel_subset_union unitBallQuadFun example20P1 ht hx
  rw [concaveSublevel_unitBallQuadFun, concaveSublevel_def] at hsub
  exact example20_coord1_lt hsub

/-- Exact gradient formula for `distHomotopyObj w y t` at any point `x ≠ y`. -/
theorem gradient_distHomotopyObj_apply {n : ℕ} (w y : EuclideanSpace ℝ (Fin n))
    (t : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ∇ (distHomotopyObj w y t) x = (1 - t) • w - (t * ‖x - y‖⁻¹) • (x - y) := by
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hnorm_sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖ ^ 2)
      (2 • innerSL ℝ (x - y)) x := by
    simpa using HasFDerivAt.norm_sq (hasFDerivAt_sub_const (𝕜 := ℝ) (x := x) y)
  have hnorm_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖)
      (‖x - y‖⁻¹ • innerSL ℝ (x - y)) x := by
    refine ((HasFDerivAt.sqrt hnorm_sq (pow_ne_zero 2 hnorm_pos.ne')).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦
        (Real.sqrt_sq (norm_nonneg (z - y))).symm)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Real.sqrt_sq hnorm_pos.le]
    field_simp [hnorm_pos.ne']
  have hobj_fd : HasFDerivAt (distHomotopyObj w y t)
      ((1 - t) • innerSL ℝ w - t • (‖x - y‖⁻¹ • innerSL ℝ (x - y))) x :=
    ((((innerSL ℝ w).hasFDerivAt.const_mul (1 - t)).sub
      (hnorm_fd.const_mul t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ distHomotopyObj_apply w y t z)).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_eq_fderiv_cp, hobj_fd.fderiv]
  simp [inner_sub_left, inner_smul_left, mul_assoc]

/-- Whenever `x.ofLp 1 < 5 / 2` and `t ∈ [0, 1]`, `distHomotopyObj example20W example20Y t` has
strictly positive second partial derivative at `x`. -/
theorem gradient_distHomotopyObj_example20_coord1_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x.ofLp 1 < 5 / 2) :
    0 < (∇ (distHomotopyObj example20W example20Y t) x).ofLp 1 := by
  have hxy : x ≠ example20Y := fun heq ↦ by
    linarith [show x.ofLp 1 = 5 / 2 by simp [heq, example20Y_ofLp]]
  rw [gradient_distHomotopyObj_apply example20W example20Y t hxy]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, example20W_ofLp, cons_val_one,
    cons_val_zero, example20Y_ofLp]
  have hnorm_inv : 0 < ‖x - example20Y‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · norm_num
  · have hpos := mul_pos (mul_pos ht_pos hnorm_inv) (sub_pos.mpr hx); linarith [ht.2]

/-- On `concaveSublevel (concaveHomotopy unitBallQuadFun example20P1 t)` for every `t ∈ [0, 1]`,
every feasible point avoids `example20Y` and has strictly positive second partial derivative of
`distHomotopyObj example20W example20Y t`. -/
theorem concaveSublevel_example20_ne_and_grad_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ concaveSublevel (concaveHomotopy unitBallQuadFun example20P1 t)) :
    x ≠ example20Y ∧ 0 < (∇ (distHomotopyObj example20W example20Y t) x).ofLp 1 := by
  have hx52 : x.ofLp 1 < 5 / 2 := lt_trans (concaveSublevel_example20_coord1_lt ht hx) (by norm_num)
  exact ⟨fun heq ↦ by linarith [show x.ofLp 1 = 5 / 2 by simp [heq, example20Y_ofLp]],
    gradient_distHomotopyObj_example20_coord1_pos ht hx52⟩

/-! ### 3. Hessian Strict Concavity of `example20P1` and `concaveHomotopy` on `[0, 1]` -/

/-- Exact closed form for the Hessian quadratic form of `example20P1`:
`vᵀ (∇² example20P1 x) v` equals
`-((∑ k, w k * d k ^ 2) * (∑ k, w k) - (∑ k, w k * d k) ^ 2) / (∑ k, w k) ^ 2`,
where `w k = exp ⟨example20B k, x⟩` and `d k = ⟨example20B k, v⟩`. -/
theorem dotProduct_hessianMatrix_example20P1 (x v : EuclideanSpace ℝ (Fin 2)) :
    let w : Fin 4 → ℝ := fun k ↦ Real.exp ⟪example20B k, x⟫_ℝ
    let d : Fin 4 → ℝ := fun k ↦ ⟪example20B k, v⟫_ℝ
    v.ofLp ⬝ᵥ (Optimization.hessianMatrix example20P1 x *ᵥ v.ofLp) =
      -((∑ k, w k * d k ^ 2) * (∑ k, w k) - (∑ k, w k * d k) ^ 2) / (∑ k, w k) ^ 2 := by
  intro w d
  let S : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∑ k : Fin 4, Real.exp ⟪example20B k, y⟫_ℝ
  have hS_pos : ∀ y, 0 < S y := fun y ↦
    Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hfd_eval : ∀ y, fderiv ℝ example20P1 y v =
      -(∑ k : Fin 4, Real.exp ⟪example20B k, y⟫_ℝ * ⟪example20B k, v⟫_ℝ) / S y := fun y ↦ by
    have hS_fd : HasFDerivAt S
        (∑ k : Fin 4, Real.exp ⟪example20B k, y⟫_ℝ • innerSL ℝ (example20B k)) y :=
      HasFDerivAt.fun_sum fun k _ ↦
        ((Real.hasDerivAt_exp ⟪example20B k, y⟫_ℝ).comp_hasFDerivAt y
          (innerSL ℝ (example20B k)).hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun z ↦ by simp [smul_eq_mul])
    rw [show example20P1 = fun z ↦ 5 - Real.log (S z) from
      funext fun z ↦ by simp [example20P1_apply, S]]
    have hp1_fd := ((hasFDerivAt_const (5 : ℝ) y).fun_sub
      (hS_fd.log (hS_pos y).ne')).congr_fderiv (zero_sub _)
    rw [hp1_fd.fderiv]; simp [smul_eq_mul, inv_mul_eq_div, neg_div]
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ example20P1) (x + (0 : ℝ) • v) :=
    ((contDiff_example20P1.of_le (m := 2) (by norm_num)).contDiffAt.fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hderiv1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ example20P1 (x + s • v) v)
      (v.ofLp ⬝ᵥ (Optimization.hessianMatrix example20P1 x *ᵥ v.ofLp)) 0 := by
    simpa only [zero_smul, add_zero, ContinuousLinearMap.apply_apply, Function.comp_def,
      Optimization.fderiv_fderiv_eq_dotProduct_mulVec] using
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0
        (hfd_diff.hasFDerivAt.comp_hasDerivAt 0
          ((((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x).congr_deriv (one_smul ℝ v)))
  let N : ℝ → ℝ := fun s ↦ ∑ k : Fin 4, Real.exp (⟪example20B k, x⟫_ℝ + s * d k) * d k
  let D : ℝ → ℝ := fun s ↦ ∑ k : Fin 4, Real.exp (⟪example20B k, x⟫_ℝ + s * d k)
  have hexp_d : ∀ k : Fin 4, HasDerivAt (fun s : ℝ ↦ Real.exp (⟪example20B k, x⟫_ℝ + s * d k))
      (w k * d k) 0 := fun k ↦
    (((((hasDerivAt_id' (0 : ℝ)).mul_const (d k)).const_add _).congr_deriv
      (one_mul _)).exp).congr_deriv (by simp [w])
  have hN : HasDerivAt N (∑ k : Fin 4, w k * d k ^ 2) 0 :=
    (HasDerivAt.fun_sum fun k _ ↦ (hexp_d k).mul_const (d k)).congr_deriv
      (Finset.sum_congr rfl fun k _ ↦ by ring)
  have hD : HasDerivAt D (∑ k : Fin 4, w k * d k) 0 := HasDerivAt.fun_sum fun k _ ↦ hexp_d k
  have hquot : HasDerivAt (fun s : ℝ ↦ -(N s / D s))
      (-(((∑ k, w k * d k ^ 2) * (∑ k, w k) - (∑ k, w k * d k) ^ 2) / (∑ k, w k) ^ 2)) 0 := by
    refine ((hN.div hD (Finset.sum_pos (fun k _ ↦ Real.exp_pos _)
      Finset.univ_nonempty).ne').neg).congr_deriv ?_
    rw [show N 0 = ∑ k : Fin 4, w k * d k by simp [N, w],
      show D 0 = ∑ k : Fin 4, w k by simp [D, w]]; ring
  rw [show (fun s : ℝ ↦ fderiv ℝ example20P1 (x + s • v) v) = fun s : ℝ ↦ -(N s / D s) from
    funext fun s ↦ by
      rw [hfd_eval (x + s • v), neg_div]; congr 1
      simp [N, D, S, d, inner_add_right, inner_smul_right]] at hderiv1
  rw [neg_div]; exact hderiv1.unique hquot

/-- `example20P1` is Hessian-strictly-concave everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem example20P1_isHessianStrictConcaveAt (x : EuclideanSpace ℝ (Fin 2)) :
    IsHessianStrictConcaveAt example20P1 x := by
  rw [isHessianStrictConcaveAt_iff_dotProduct_neg
    (contDiff_example20P1.of_le (by norm_num)).contDiffAt]
  intro v hv; rw [dotProduct_hessianMatrix_example20P1 x v]
  let w : Fin 4 → ℝ := fun k ↦ Real.exp ⟪example20B k, x⟫_ℝ
  let d : Fin 4 → ℝ := fun k ↦ ⟪example20B k, v⟫_ℝ
  have hw_pos : ∀ k : Fin 4, 0 < w k := fun k ↦ Real.exp_pos _
  have hvar : 2 * ((∑ k : Fin 4, w k * d k ^ 2) * (∑ j : Fin 4, w j) -
      (∑ k : Fin 4, w k * d k) ^ 2) =
      ∑ k : Fin 4, ∑ j : Fin 4, w k * w j * (d k - d j) ^ 2 := by
    simp_rw [show ∀ k j : Fin 4, w k * w j * (d k - d j) ^ 2 =
      (w k * d k ^ 2) * w j - 2 * ((w k * d k) * (w j * d j)) + w k * (w j * d j ^ 2) from
        fun k j ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hd_ne : d 0 - d 3 ≠ 0 ∨ d 1 - d 3 ≠ 0 := by
    by_contra hall; push Not at hall
    have h03 := sub_eq_zero.mp hall.1; have h13 := sub_eq_zero.mp hall.2
    simp only [d, example20B_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one] at h03 h13
    exact hv (by ext i; fin_cases i <;> simp [show v.ofLp 0 = 0 by linarith,
      show v.ofLp 1 = 0 by linarith])
  have hpick : ∀ k : Fin 4, d k - d 3 ≠ 0 →
      0 < ∑ k' : Fin 4, ∑ j : Fin 4, w k' * w j * (d k' - d j) ^ 2 := fun k hdk ↦
    have hnn : ∀ a b : Fin 4, 0 ≤ w a * w b * (d a - d b) ^ 2 := fun a b ↦
      mul_nonneg (mul_nonneg (hw_pos a).le (hw_pos b).le) (sq_nonneg _)
    (mul_pos (mul_pos (hw_pos k) (hw_pos 3)) (sq_pos_of_ne_zero hdk)).trans_le
      ((Finset.single_le_sum (fun j _ ↦ hnn k j) (Finset.mem_univ 3)).trans
        (Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun j _ ↦ hnn k' j)
          (Finset.mem_univ k)))
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by linarith [hd_ne.elim (hpick 0) (hpick 1)]))
    (sq_pos_of_pos (Finset.sum_pos (fun k _ ↦ hw_pos k) Finset.univ_nonempty))

/-- For every `t ∈ [0, 1]` and `x ∈ ℝ²`, `concaveHomotopy unitBallQuadFun example20P1 t` is
Hessian-strictly-concave at `x`. -/
theorem isHessianStrictConcaveAt_example20_homotopy {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsHessianStrictConcaveAt (concaveHomotopy unitBallQuadFun example20P1 t) x := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simpa using example20P1_isHessianStrictConcaveAt x
  · exact isHessianStrictConcaveAt_concaveHomotopy
      ((contDiff_unitBallQuadFun (n := 2)).of_le (by norm_num))
      (contDiff_example20P1.of_le (by norm_num)) concaveOn_example20P1
      (isHessianStrictConcaveAt_unitBallQuadFun x) ⟨ht.1, hlt⟩

/-- For every `t ∈ [0, 1]` and `x ∈ ℝ²`, `concaveHomotopy unitBallQuadFun example20P1 t` is
strictly quasi-concave at `x`. -/
theorem isStrictlyQuasiConcaveAt_example20_homotopy {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsStrictlyQuasiConcaveAt (concaveHomotopy unitBallQuadFun example20P1 t) x :=
  (isHessianStrictConcaveAt_example20_homotopy ht x).isStrictlyQuasiConcaveAt

/-! ### 4. Smooth Global Surrogate and Full `[0, 1]` ODE Trajectory Witness -/

/-- Smooth saturation map `v ↦ v * (1 + max(v, 0)^4)^(-1/4)`. -/
noncomputable def squash (v : ℝ) : ℝ := v * (1 + (max v 0) ^ 4) ^ (-(1 / 4 : ℝ))
/-- Definitional equation for `squash`. -/
theorem squash_def : squash = fun v ↦ v * (1 + (max v 0) ^ 4) ^ (-(1 / 4 : ℝ)) := by rfl
/-- Evaluation formula for `squash`. -/
@[simp, grind =]
theorem squash_apply (v : ℝ) : squash v = v * (1 + (max v 0) ^ 4) ^ (-(1 / 4 : ℝ)) := by rfl

/-- Smooth coordinate-capping map matching `id` on `(-∞, 559 / 224]` with positive derivative
and image strictly below `1119 / 448 < 5 / 2`. -/
noncomputable def capCoord (u : ℝ) : ℝ :=
  (559 / 224 : ℝ) + (1 / 448 : ℝ) * squash (448 * (u - 559 / 224))
/-- Definitional equation for `capCoord`. -/
theorem capCoord_def :
    capCoord = fun u ↦ (559 / 224 : ℝ) + (1 / 448 : ℝ) * squash (448 * (u - 559 / 224)) := by rfl
/-- Evaluation formula for `capCoord`. -/
theorem capCoord_apply (u : ℝ) :
    capCoord u = (559 / 224 : ℝ) + (1 / 448 : ℝ) * squash (448 * (u - 559 / 224)) := by rfl

private lemma hasDerivAt_maxZeroPow_cp {m : ℕ} (hm : 2 ≤ m) (v : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (max u 0) ^ m) ((m : ℝ) * (max v 0) ^ (m - 1)) v := by
  rcases lt_trichotomy v 0 with hv_neg | rfl | hv_pos
  · rw [max_eq_right hv_neg.le, zero_pow (by omega), mul_zero]
    exact (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (Iio_mem_nhds hv_neg) fun u hu ↦ by simp [max_eq_right hu.le, zero_pow (by omega : m ≠ 0)])
  · rw [max_self, zero_pow (by omega), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (m - 1)) (𝓝 0) (𝓝 (|(0 : ℝ)| ^ (m - 1))) :=
      (continuous_abs.pow (m - 1)).continuousAt.tendsto
    rw [abs_zero, zero_pow (by omega)] at h0
    refine squeeze_zero_norm (fun t ↦ ?_) (h0.mono_left nhdsWithin_le_nhds)
    rcases le_or_gt t 0 with ht | ht
    · simp [max_eq_right ht, zero_pow (by omega : m ≠ 0)]
    · simp only [zero_add, max_eq_left ht.le, max_self, zero_pow (by omega : m ≠ 0),
        sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, abs_of_pos ht]
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ', ← mul_assoc,
        inv_mul_cancel₀ ht.ne', one_mul]
  · rw [max_eq_left hv_pos.le]
    exact (hasDerivAt_pow m v).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hv_pos) fun u hu ↦ by simp [max_eq_left hu.le])

private lemma contDiff_maxZeroPow_cp :
    ∀ (d m : ℕ), d + 1 ≤ m → ContDiff ℝ d (fun v : ℝ ↦ (max v 0) ^ m)
  | 0, _, _ => contDiff_zero.mpr ((continuous_id.max continuous_const).pow _)
  | d + 1, m, hm => by
      have hd : ∀ v, HasDerivAt (fun u : ℝ ↦ (max u 0) ^ m)
          ((m : ℝ) * (max v 0) ^ (m - 1)) v := fun v ↦ hasDerivAt_maxZeroPow_cp (by omega) v
      rw [Nat.cast_add, Nat.cast_one]
      refine contDiff_succ_iff_deriv.mpr ⟨fun v ↦ (hd v).differentiableAt, fun h ↦ by simp at h,
        (show deriv (fun u : ℝ ↦ (max u 0) ^ m) = _ from funext fun v ↦ (hd v).deriv) ▸
          contDiff_const.mul (contDiff_maxZeroPow_cp d (m - 1) (by omega))⟩

private lemma hasDerivAt_squash (v : ℝ) :
    HasDerivAt squash ((1 + (max v 0) ^ 4) ^ (-(5 / 4 : ℝ))) v := by
  let g : ℝ → ℝ := fun u ↦ 1 + (max u 0) ^ 4
  have hg_pos : 0 < g v := by dsimp [g]; positivity
  have hg_d : HasDerivAt g (4 * (max v 0) ^ 3) v :=
    ((hasDerivAt_const v (1 : ℝ)).fun_add (hasDerivAt_maxZeroPow_cp (by omega) v)).congr_deriv
      (by ring)
  refine (((hasDerivAt_id' v).fun_mul (hg_d.rpow_const (p := -(1 / 4 : ℝ))
    (Or.inl hg_pos.ne'))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by rw [squash_apply])).congr_deriv ?_
  have hsplit : g v ^ (-(1 / 4 : ℝ)) = g v * g v ^ (-(5 / 4 : ℝ)) := by
    rw [show (-(1 / 4 : ℝ)) = 1 + (-(5 / 4 : ℝ)) by norm_num, Real.rpow_add hg_pos, Real.rpow_one]
  rw [show -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) by norm_num, one_mul, hsplit]
  rcases le_or_gt v 0 with hv | hv
  · simp [g, max_eq_right hv]
  · simp only [g, max_eq_left hv.le]; ring

private lemma squash_lt_one (v : ℝ) : squash v < 1 := by
  rw [squash_apply]
  rcases le_or_gt v 0 with hv | hv
  · simp [max_eq_right hv]; linarith
  · have hbase : 0 < 1 + v ^ 4 := by positivity
    have hr : ((1 + v ^ 4) ^ (-(1 / 4 : ℝ))) ^ 4 = (1 + v ^ 4)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]; norm_num; exact Real.rpow_neg_one _
    have hpow4 : (v * (1 + v ^ 4) ^ (-(1 / 4 : ℝ))) ^ 4 < 1 ^ 4 := by
      rw [mul_pow, hr, one_pow, ← div_eq_mul_inv, div_lt_one hbase]; linarith
    rw [max_eq_left hv.le]; exact lt_of_pow_lt_pow_left₀ 4 zero_le_one hpow4

/-- `capCoord` is of class $C^3$ on `ℝ`. -/
theorem contDiff_capCoord : ContDiff ℝ 3 capCoord := by
  have hsquash : ContDiff ℝ 3 squash := by
    rw [squash_def]
    exact contDiff_id.mul (((contDiff_const (c := (1 : ℝ))).add
      (contDiff_maxZeroPow_cp 3 4 (by omega))).rpow_const_of_ne fun v ↦ by positivity)
  rw [capCoord_def]
  exact (contDiff_const (c := (559 / 224 : ℝ))).add ((contDiff_const (c := (1 / 448 : ℝ))).mul
    (hsquash.comp ((contDiff_const (c := (448 : ℝ))).mul
      (contDiff_id.sub (contDiff_const (c := (559 / 224 : ℝ)))))))

/-- `capCoord` coincides with the identity on `(-∞, 559 / 224]`. -/
theorem capCoord_eq_self {u : ℝ} (hu : u ≤ 559 / 224) : capCoord u = u := by
  rw [capCoord_apply, squash_apply]
  simp [max_eq_right (by linarith : 448 * (u - 559 / 224) ≤ 0)]

private lemma hasDerivAt_capCoord (u : ℝ) :
    HasDerivAt capCoord ((1 + (max (448 * (u - 559 / 224)) 0) ^ 4) ^ (-(5 / 4 : ℝ))) u := by
  have haff : HasDerivAt (fun s : ℝ ↦ (448 : ℝ) * (s - 559 / 224)) 448 u :=
    (((hasDerivAt_id' u).sub_const (559 / 224 : ℝ)).const_mul 448).congr_deriv (mul_one _)
  refine ((hasDerivAt_const u (559 / 224 : ℝ)).fun_add
    (((hasDerivAt_squash (448 * (u - 559 / 224))).comp u haff).const_mul (1 / 448 : ℝ))
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦
      by rw [capCoord_apply]; rfl)).congr_deriv (by ring)

/-- `capCoord` has strictly positive derivative everywhere on `ℝ`. -/
theorem deriv_capCoord_pos (u : ℝ) : 0 < deriv capCoord u := by
  rw [(hasDerivAt_capCoord u).deriv]; exact Real.rpow_pos_of_pos (by positivity) _

/-- `capCoord` takes values strictly below `1119 / 448` (`< 5 / 2`) everywhere on `ℝ`. -/
theorem capCoord_lt (u : ℝ) : capCoord u < 1119 / 448 := by
  rw [capCoord_apply]; linarith [squash_lt_one (448 * (u - 559 / 224))]

private noncomputable def example20Cap (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x.ofLp 0, capCoord (x.ofLp 1)]

private noncomputable def example20SurrObj (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  distHomotopyObj example20W example20Y t (example20Cap x)

private lemma example20Cap_eq_sum (x : EuclideanSpace ℝ (Fin 2)) :
    example20Cap x = (x.ofLp 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (capCoord (x.ofLp 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [example20Cap, EuclideanSpace.single]

private lemma contDiff_example20Cap : ContDiff ℝ 3 example20Cap := by
  have hcoord : ∀ j : Fin 2, ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp j) :=
    fun j ↦ contDiffOn_univ.mp ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.contDiffOn
      |>.congr fun y _ ↦ by simp [EuclideanSpace.inner_single_left])
  rw [funext example20Cap_eq_sum]
  exact ((hcoord 0).smul contDiff_const).add
    ((contDiff_capCoord.comp (hcoord 1)).smul contDiff_const)

private lemma example20Cap_ne_example20Y (x : EuclideanSpace ℝ (Fin 2)) :
    example20Cap x ≠ example20Y := fun heq ↦ by
  have h1 : (example20Cap x).ofLp 1 = 5 / 2 := by rw [heq]; simp [example20Y_ofLp]
  linarith [show (example20Cap x).ofLp 1 < 1119 / 448 by
    simpa [example20Cap] using capCoord_lt (x.ofLp 1)]

private lemma example20Cap_eq_self {x : EuclideanSpace ℝ (Fin 2)} (hx : x.ofLp 1 ≤ 559 / 224) :
    example20Cap x = x := by
  ext i; fin_cases i <;> simp [example20Cap, capCoord_eq_self hx]

private lemma contDiffOn_uncurry_example20SurrObj :
    ContDiffOn ℝ 3 (Function.uncurry example20SurrObj) (Icc (0 : ℝ) 1 ×ˢ univ) :=
  ((contDiffOn_distHomotopyObj example20W example20Y).comp
    (contDiff_fst.prodMk (contDiff_example20Cap.comp contDiff_snd)).contDiffOn
    fun ⟨_, x⟩ ⟨ht, _⟩ ↦ ⟨ht, example20Cap_ne_example20Y x⟩).congr fun ⟨_, _⟩ _ ↦ rfl

private lemma concaveOn_example20SurrObj {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (concaveSublevel (concaveHomotopy unitBallQuadFun example20P1 t))
      (example20SurrObj t) := by
  have hC := convex_concaveSublevel_concaveHomotopy concaveOn_unitBallQuadFun
    concaveOn_example20P1 ht
  have hle : ∀ z ∈ concaveSublevel (concaveHomotopy unitBallQuadFun example20P1 t),
      example20SurrObj t z = distHomotopyObj example20W example20Y t z := fun z hz ↦ by
    simp [example20SurrObj,
      example20Cap_eq_self (le_trans (concaveSublevel_example20_coord1_lt ht hz).le (by norm_num))]
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [hle x hx, hle y hy, hle (a • x + b • y) (hC hx hy ha hb hab)]
  exact (concaveOn_distHomotopyObj example20W example20Y ht).2 (mem_univ x) (mem_univ y) ha hb hab

private lemma gradient_example20SurrObj_coord1_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 < (∇ (example20SurrObj t) x).ofLp 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let f := distHomotopyObj example20W example20Y
  have hf_at : ContDiffAt ℝ 3 (f t) (example20Cap x) :=
    (((contDiffOn_distHomotopyObj example20W example20Y).comp
      ((contDiff_const (c := t)).prodMk contDiff_id).contDiffOn fun _ hy ↦ ⟨ht, hy⟩)
        (example20Cap x) (example20Cap_ne_example20Y x)).contDiffAt
      (isOpen_ne.mem_nhds (example20Cap_ne_example20Y x))
  have hsurr_at : ContDiffAt ℝ 3 (example20SurrObj t) x :=
    hf_at.comp x contDiff_example20Cap.contDiffAt
  have hd_lhs : HasDerivAt (fun s : ℝ ↦ example20SurrObj t (x + s • e₁))
      ((∇ (example20SurrObj t) x).ofLp 1) 0 := by
    have hsurr_fd : HasFDerivAt (example20SurrObj t)
        (fderiv ℝ (example20SurrObj t) (x + (0 : ℝ) • e₁)) (x + (0 : ℝ) • e₁) := by
      simpa only [zero_smul, add_zero] using (hsurr_at.differentiableAt (by norm_num)).hasFDerivAt
    refine (hsurr_fd.comp_hasDerivAt 0
      ((((hasDerivAt_id' (0 : ℝ)).smul_const e₁).const_add x).congr_deriv
        (one_smul ℝ e₁))).congr_deriv ?_
    rw [zero_smul, add_zero, ← inner_gradient_eq_fderiv_cp]; dsimp only [e₁]
    rw [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  have hcap_line : HasDerivAt (fun s : ℝ ↦ example20Cap (x + s • e₁))
      ((deriv capCoord (x.ofLp 1)) • e₁) 0 := by
    rw [show (fun s : ℝ ↦ example20Cap (x + s • e₁)) = fun s : ℝ ↦
        (x.ofLp 0) • e₀ + (capCoord (x.ofLp 1 + s)) • e₁ from funext fun s ↦ by
      ext i; rw [example20Cap_eq_sum]; fin_cases i <;> simp [e₀, e₁, EuclideanSpace.single]]
    have hc0 : HasDerivAt capCoord (deriv capCoord (x.ofLp 1 + 0)) (x.ofLp 1 + 0) := by
      rw [add_zero]; exact (hasDerivAt_capCoord (x.ofLp 1)).differentiableAt.hasDerivAt
    exact ((hasDerivAt_const 0 ((x.ofLp 0) • e₀)).fun_add
      ((hc0.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add (x.ofLp 1))).smul_const e₁)).congr_deriv
        (by simp)
  have hd_rhs : HasDerivAt (fun s : ℝ ↦ example20SurrObj t (x + s • e₁))
      (deriv capCoord (x.ofLp 1) * (∇ (f t) (example20Cap x)).ofLp 1) 0 := by
    have hf0 : HasFDerivAt (f t) (fderiv ℝ (f t) (example20Cap (x + (0 : ℝ) • e₁)))
        (example20Cap (x + (0 : ℝ) • e₁)) := by
      simpa only [zero_smul, add_zero] using (hf_at.differentiableAt (by norm_num)).hasFDerivAt
    refine (hf0.comp_hasDerivAt 0 hcap_line).congr_deriv ?_
    rw [zero_smul, add_zero, map_smul, smul_eq_mul, ← inner_gradient_eq_fderiv_cp]
    dsimp only [e₁]; rw [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  rw [hd_lhs.unique hd_rhs]
  exact mul_pos (deriv_capCoord_pos (x.ofLp 1)) (gradient_distHomotopyObj_example20_coord1_pos ht
    (lt_trans (by simpa [example20Cap] using capCoord_lt (x.ofLp 1)) (by norm_num)))

private lemma homotopyMatrix_and_rhs_example20Surr_eq
    (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x.ofLp 1 < 559 / 224) :
    let p := concaveHomotopy unitBallQuadFun example20P1
    let f := distHomotopyObj example20W example20Y
    homotopyMatrix 1 example20SurrObj p x t = homotopyMatrix 1 f p x t ∧
      homotopyRhs 1 example20SurrObj p x t = homotopyRhs 1 f p x t := by
  intro p f; let U : Set (EuclideanSpace ℝ (Fin 2)) := {y | y.ofLp 1 < 559 / 224}
  have hU_open : IsOpen U := isOpen_lt
    ((innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).continuous.congr
      fun y ↦ by simp [EuclideanSpace.inner_single_left]) continuous_const
  have hgrad_loc : ∀ {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {y},
      y ∈ U → (∀ z ∈ U, g₁ z = g₂ z) → ∇ g₁ y = ∇ g₂ y := fun {g₁ g₂ y} hy heq ↦ by
    have hev : g₁ =ᶠ[𝓝 y] g₂ := Filter.eventuallyEq_of_mem (hU_open.mem_nhds hy) heq
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ y) =
      (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ _ y)
    rw [hev.fderiv_eq]
  have hQ_eq : ∀ s : ℝ, ∀ y ∈ U,
      parallelQ 1 0 (example20SurrObj s) (p s) y = parallelQ 1 0 (f s) (p s) y := fun s y hy ↦ by
    have hg := hgrad_loc (g₁ := example20SurrObj s) (g₂ := f s) hy fun z hz ↦ by
      simp [example20SurrObj, f, example20Cap_eq_self (show z.ofLp 1 ≤ 559 / 224 from hz.le)]
    simp [parallelQ_apply, hg]
  have hQ_grad := hgrad_loc hx (hQ_eq t)
  refine ⟨?_, ?_⟩
  · ext r c; fin_cases r
    · simp only [homotopyMatrix_apply, dite_true]
    · simp only [homotopyMatrix_apply, Fin.val_one, one_ne_zero, dite_false, le_rfl, dite_true,
        Fin.mk_zero, Nat.sub_self, hQ_grad]
  · ext r; fin_cases r
    · simp only [homotopyRhs_apply, dite_true]
    · simp only [homotopyRhs_apply, Fin.val_one, one_ne_zero, dite_false, le_rfl, dite_true,
        Fin.mk_zero, Nat.sub_self]; congr 1; ext s; exact hQ_eq s x hx

private lemma example20_homotopy_props :
    (∀ t ∈ Icc (0 : ℝ) 1,
      IsCompact (concaveSublevel (concaveHomotopy unitBallQuadFun example20P1 t)) ∧
      Convex ℝ (concaveSublevel (concaveHomotopy unitBallQuadFun example20P1 t)) ∧
      (interior (concaveSublevel (concaveHomotopy unitBallQuadFun example20P1 t))).Nonempty) ∧
    IsRegularHomotopy (fun t ↦ concaveSublevel (concaveHomotopy unitBallQuadFun example20P1 t))
      (concaveHomotopy unitBallQuadFun example20P1) ∧
    ContDiffOn ℝ 3 (Function.uncurry (concaveHomotopy unitBallQuadFun example20P1))
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hp0 : ContDiff ℝ 1 (unitBallQuadFun (n := 2)) :=
    (contDiff_unitBallQuadFun (n := 2)).of_le (by norm_num)
  have hp1 : ContDiff ℝ 1 example20P1 := contDiff_example20P1.of_le (by norm_num)
  exact ⟨fun t ht ↦
    ⟨isCompact_concaveSublevel_concaveHomotopy hp0.continuous hp1.continuous
        isBounded_concaveSublevel_unitBallQuadFun
        ((concaveSublevel_def example20P1).symm ▸ isCompact_example20C1.isBounded) ht,
      convex_concaveSublevel_concaveHomotopy concaveOn_unitBallQuadFun concaveOn_example20P1 ht,
      nonempty_interior_concaveSublevel_concaveHomotopy hp0.continuous hp1.continuous
        unitBallQuadFun_zero_pos example20P1_zero_pos ht⟩,
    isRegularHomotopy_concaveHomotopy hp0 hp1 concaveOn_unitBallQuadFun
      concaveOn_example20P1 unitBallQuadFun_zero_pos example20P1_zero_pos,
    (contDiff_uncurry_concaveHomotopy ((contDiff_unitBallQuadFun (n := 2)).of_le (by norm_num))
      (contDiff_example20P1.of_le (by norm_num))).contDiffOn⟩

private lemma contDiffOn_surr_homotopy_matrix_and_rhs :
    let p := concaveHomotopy unitBallQuadFun example20P1
    (∀ r c : Fin 2, ContDiffOn ℝ 1
      (Function.uncurry fun t x ↦ homotopyMatrix 1 example20SurrObj p x t r c)
      (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
    (∀ r : Fin 2, ContDiffOn ℝ 1
      (Function.uncurry fun t x ↦ homotopyRhs 1 example20SurrObj p x t r)
      (Icc (0 : ℝ) 1 ×ˢ univ)) := by
  intro p; dsimp only [p]; have hp_c3 := example20_homotopy_props.2.2
  have hQ_c2 : ContDiffOn ℝ 2 (Function.uncurry fun t x ↦
      parallelQ 1 0 (example20SurrObj t) (concaveHomotopy unitBallQuadFun example20P1 t) x)
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (((contDiffOn_uncurry_gradient_coord (m := 2) contDiffOn_uncurry_example20SurrObj 1).mul
      (contDiffOn_uncurry_gradient_coord (m := 2) hp_c3 0)).sub
      ((contDiffOn_uncurry_gradient_coord (m := 2) contDiffOn_uncurry_example20SurrObj 0).mul
        (contDiffOn_uncurry_gradient_coord (m := 2) hp_c3 1))).congr
      fun ⟨_, _⟩ _ ↦ by simp [parallelQ_apply]
  refine ⟨fun r c ↦ ?_, fun r ↦ ?_⟩ <;> fin_cases r
  · exact ((contDiffOn_uncurry_gradient_coord (m := 2) hp_c3 c).of_le (by norm_num)).congr
      fun ⟨_, _⟩ _ ↦ by simp only [Function.uncurry_apply_pair, homotopyMatrix_apply, dite_true]
  · exact (contDiffOn_uncurry_gradient_coord (m := 1) hQ_c2 c).congr fun ⟨_, _⟩ _ ↦ by
      simp only [Function.uncurry_apply_pair, homotopyMatrix_apply,
        Fin.val_one, one_ne_zero, dite_false, le_rfl, dite_true, Fin.mk_zero, Nat.sub_self]
  · exact ((contDiffOn_uncurry_derivWithin_time (m := 2) hp_c3).of_le (by norm_num)).congr
      fun ⟨_, _⟩ _ ↦ by simp only [Function.uncurry_apply_pair, homotopyRhs_apply, dite_true]
  · exact (contDiffOn_uncurry_derivWithin_time (m := 1) hQ_c2).congr fun ⟨_, _⟩ _ ↦ by
      simp only [Function.uncurry_apply_pair, homotopyRhs_apply,
        Fin.val_one, one_ne_zero, dite_false, le_rfl, dite_true, Fin.mk_zero, Nat.sub_self]

private lemma contDiffOn_surr_ode_rhs {U₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {tMin₀ tMax₀ : ℝ} (ht_sub : Icc tMin₀ tMax₀ ⊆ Icc 0 1)
    (hdet : ∀ tx ∈ Icc tMin₀ tMax₀ ×ˢ U₀,
      (homotopyMatrix 1 example20SurrObj
        (concaveHomotopy unitBallQuadFun example20P1) tx.2 tx.1).det ≠ 0) :
    let p := concaveHomotopy unitBallQuadFun example20P1
    let V : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t x ↦
      WithLp.toLp 2 (-(homotopyMatrix 1 example20SurrObj p x t)⁻¹ *ᵥ
        homotopyRhs 1 example20SurrObj p x t)
    ContDiffOn ℝ 1 (Function.uncurry V) (Icc tMin₀ tMax₀ ×ˢ U₀) := by
  intro p V; obtain ⟨hK_c1, hm_c1⟩ := contDiffOn_surr_homotopy_matrix_and_rhs
  let S := Icc tMin₀ tMax₀ ×ˢ U₀
  have hS_sub : S ⊆ Icc (0 : ℝ) 1 ×ˢ univ := Set.prod_mono ht_sub (subset_univ _)
  have hK_S : ∀ r c, ContDiffOn ℝ 1 (fun tx : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      homotopyMatrix 1 example20SurrObj p tx.2 tx.1 r c) S := fun r c ↦ (hK_c1 r c).mono hS_sub
  have hdet_c1 : ContDiffOn ℝ 1 (fun tx ↦ (homotopyMatrix 1 example20SurrObj p tx.2 tx.1).det) S :=
    (((hK_S 0 0).mul (hK_S 1 1)).sub ((hK_S 0 1).mul (hK_S 1 0))).congr
      fun _ _ ↦ by rw [Matrix.det_fin_two]
  have hadj_c1 : ∀ r c : Fin 2, ContDiffOn ℝ 1
      (fun tx ↦ (homotopyMatrix 1 example20SurrObj p tx.2 tx.1).adjugate r c) S := fun r c ↦ by
    fin_cases r <;> fin_cases c
    · exact (hK_S 1 1).congr fun _ _ ↦ by rw [Matrix.adjugate_fin_two]; rfl
    · exact (hK_S 0 1).neg.congr fun _ _ ↦ by rw [Matrix.adjugate_fin_two]; rfl
    · exact (hK_S 1 0).neg.congr fun _ _ ↦ by rw [Matrix.adjugate_fin_two]; rfl
    · exact (hK_S 0 0).congr fun _ _ ↦ by rw [Matrix.adjugate_fin_two]; rfl
  have hinv_c1 : ∀ r c : Fin 2, ContDiffOn ℝ 1
      (fun tx ↦ (homotopyMatrix 1 example20SurrObj p tx.2 tx.1)⁻¹ r c) S := fun r c ↦
    ((hdet_c1.inv hdet).mul (hadj_c1 r c)).congr fun tx _ ↦ by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Pi.inv_apply]
  have hV_coord : ∀ i : Fin 2, ContDiffOn ℝ 1 (fun tx ↦ (V tx.1 tx.2).ofLp i) S := fun i ↦
    (ContDiffOn.sum (s := Finset.univ) fun j _ ↦
      (hinv_c1 i j).neg.mul ((hm_c1 j).mono hS_sub)).congr fun _ _ ↦ by
      simp only [V, Matrix.neg_apply, mulVec, dotProduct, Finset.sum_neg_distrib, neg_mul]; rfl
  exact (((hV_coord 0).smul (contDiffOn_const (c := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))).add
    ((hV_coord 1).smul (contDiffOn_const (c := EuclideanSpace.single (1 : Fin 2) (1 : ℝ))))).congr
    fun ⟨_, _⟩ _ ↦ by ext i; fin_cases i <;> simp [EuclideanSpace.single]

private lemma example20_ode_uniqueness (a : ℝ → EuclideanSpace ℝ (Fin 2))
    (ha_c1 : ContDiffOn ℝ 1 a (Icc (0 : ℝ) 1)) (ha0 : a 0 = ‖example20W‖⁻¹ • example20W)
    (ha_opt : ∀ t ∈ Icc (0 : ℝ) 1,
      a t ∈ concaveSublevel (concaveHomotopy unitBallQuadFun example20P1 t) ∧
      IsMaxOn (example20SurrObj t)
        (concaveSublevel (concaveHomotopy unitBallQuadFun example20P1 t)) (a t))
    (ha_ode : ∀ t ∈ Icc (0 : ℝ) 1,
      homotopyMatrix 1 example20SurrObj (concaveHomotopy unitBallQuadFun example20P1) (a t) t *ᵥ
        (derivWithin a (Icc (0 : ℝ) 1) t).ofLp +
      homotopyRhs 1 example20SurrObj (concaveHomotopy unitBallQuadFun example20P1) (a t) t = 0)
    (b : ℝ → EuclideanSpace ℝ (Fin 2)) (hb_c1 : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1))
    (hb0 : b 0 = ‖example20W‖⁻¹ • example20W)
    (hb_ode : ∀ t ∈ Icc (0 : ℝ) 1, homotopyMatrix 1 (distHomotopyObj example20W example20Y)
        (concaveHomotopy unitBallQuadFun example20P1) (b t) t *ᵥ
        (derivWithin b (Icc (0 : ℝ) 1) t).ofLp +
      homotopyRhs 1 (distHomotopyObj example20W example20Y)
        (concaveHomotopy unitBallQuadFun example20P1) (b t) t = 0) :
    EqOn b a (Icc (0 : ℝ) 1) := by
  classical
  by_contra hnot; change ¬ ∀ t ∈ Icc (0 : ℝ) 1, b t = a t at hnot; push Not at hnot
  obtain ⟨t_bad, ht_bad_mem, ht_bad_ne⟩ := hnot
  let E : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | b t ≠ a t}; let tStar : ℝ := sInf E
  have hE_ne : E.Nonempty := ⟨t_bad, ht_bad_mem, ht_bad_ne⟩
  have hE_bdd : BddBelow E := ⟨0, fun _ ht ↦ ht.1.1⟩
  have htStar_ge : 0 ≤ tStar := le_csInf hE_ne fun _ ht ↦ ht.1.1
  have htStar_le : tStar ≤ 1 := (csInf_le hE_bdd ⟨ht_bad_mem, ht_bad_ne⟩).trans ht_bad_mem.2
  have hbefore : ∀ t ∈ Ico (0 : ℝ) tStar, b t = a t := fun t ht ↦ not_not.mp fun hne ↦
    absurd (csInf_le hE_bdd ⟨⟨ht.1, ht.2.le.trans htStar_le⟩, hne⟩) (not_le.mpr ht.2)
  have hba_star : b tStar = a tStar := by
    rcases eq_or_lt_of_le htStar_ge with h0 | hpos
    · rw [← h0, hb0, ha0]
    · have hIoo : Ioo (0 : ℝ) tStar ∈ 𝓝[<] tStar := Ioo_mem_nhdsLT hpos
      have hnhd : 𝓝[<] tStar ≤ 𝓝[Icc (0 : ℝ) 1] tStar := nhdsWithin_le_of_mem
        (Filter.mem_of_superset hIoo fun _ hs ↦ ⟨hs.1.le, hs.2.le.trans htStar_le⟩)
      exact tendsto_nhds_unique
        (((hb_c1.continuousOn tStar ⟨htStar_ge, htStar_le⟩).mono_left hnhd).congr'
          (Filter.eventuallyEq_of_mem hIoo fun s hs ↦ hbefore s ⟨hs.1.le, hs.2⟩))
        ((ha_c1.continuousOn tStar ⟨htStar_ge, htStar_le⟩).mono_left hnhd)
  have htStar_lt : tStar < 1 := lt_of_le_of_ne htStar_le fun heq ↦ ht_bad_ne
    ((lt_or_eq_of_le ht_bad_mem.2).elim (fun h ↦ hbefore t_bad ⟨ht_bad_mem.1, heq ▸ h⟩)
      (fun h ↦ by rw [h, ← heq, hba_star]))
  let p := concaveHomotopy unitBallQuadFun example20P1
  let xStar : EuclideanSpace ℝ (Fin 2) := a tStar
  have htStar_01 : tStar ∈ Icc (0 : ℝ) 1 := ⟨htStar_ge, htStar_le⟩
  obtain ⟨hC_all, hreg, _⟩ := example20_homotopy_props
  have hdet_ne : (homotopyMatrix 1 example20SurrObj p xStar tStar).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_homotopyMatrix_quasiconcave_concave (C := fun t ↦ concaveSublevel (p t))
        (f := example20SurrObj) (p := p) (hC_all tStar htStar_01).1
        (hC_all tStar htStar_01).2.1 (hC_all tStar htStar_01).2.2
        (((isSmoothDescriptionHomotopy_iff _ _).mp ((isRegularHomotopy_iff _ _).mp hreg).1).2
          tStar htStar_01)
        (contDiff_concaveHomotopy ((contDiff_unitBallQuadFun (n := 2)).of_le (by norm_num))
          (contDiff_example20P1.of_le (by norm_num)) tStar).contDiffAt
        (contDiffOn_univ.mp ((contDiffOn_uncurry_example20SurrObj.of_le (by norm_num)).comp
          ((contDiff_const (c := tStar)).prodMk contDiff_id).contDiffOn
          fun y _ ↦ ⟨htStar_01, mem_univ y⟩))
        (concaveOn_example20SurrObj htStar_01)
        (isStrictlyQuasiConcaveAt_example20_homotopy htStar_01 xStar)
        (gradient_example20SurrObj_coord1_pos htStar_01 xStar).ne' (ha_opt tStar htStar_01)))
  obtain ⟨hK_c1, _⟩ := contDiffOn_surr_homotopy_matrix_and_rhs
  have hdet_cont : ContinuousOn (fun tx ↦ (homotopyMatrix 1 example20SurrObj p tx.2 tx.1).det)
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (((hK_c1 0 0).mul (hK_c1 1 1)).sub ((hK_c1 0 1).mul (hK_c1 1 0))).continuousOn.congr
      fun ⟨_, _⟩ _ ↦ by dsimp only [p, Function.uncurry]; rw [Matrix.det_fin_two]
  obtain ⟨W, hW_open, hW_mem, hW_sub⟩ := mem_nhdsWithin.mp
    ((hdet_cont (tStar, xStar) ⟨htStar_01, mem_univ _⟩) (isOpen_ne.mem_nhds hdet_ne))
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_prod⟩ := mem_nhds_prod_iff.mp (hW_open.mem_nhds hW_mem)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.mp hU₂
  have hU_half : IsOpen {y : EuclideanSpace ℝ (Fin 2) | y.ofLp 1 < 559 / 224} := isOpen_lt
    ((innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).continuous.congr
      fun y ↦ by simp [EuclideanSpace.inner_single_left]) continuous_const
  obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.isOpen_iff.mp hU_half xStar
    (lt_trans (concaveSublevel_example20_coord1_lt htStar_01 (ha_opt tStar htStar_01).1)
      (by norm_num))
  let r₀ : ℝ := min r₁ r₂; let r : ℝ := r₀ / 2; let T₁ : ℝ := min 1 (tStar + δ₀ / 2)
  have hr_pos : 0 < r := half_pos (lt_min hr₁_pos hr₂_pos)
  have hcb_ball : closedBall xStar r ⊆ ball xStar r₀ :=
    closedBall_subset_ball (half_lt_self (lt_min hr₁_pos hr₂_pos))
  have htStar_T₁ : tStar < T₁ := lt_min htStar_lt (by linarith)
  have hIcc_T₁ : Icc tStar T₁ ⊆ Icc (0 : ℝ) 1 := fun _ hs ↦
    ⟨htStar_ge.trans hs.1, hs.2.trans (min_le_left _ _)⟩
  have hdet_box : ∀ tx ∈ Icc tStar T₁ ×ˢ ball xStar r₀,
      (homotopyMatrix 1 example20SurrObj p tx.2 tx.1).det ≠ 0 := fun ⟨s, y⟩ ⟨hs, hy⟩ ↦
    hW_sub ⟨hU_prod (mk_mem_prod (hδ₀_ball (by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      exact (sub_le_sub_right (hs.2.trans (min_le_right _ _)) tStar).trans_lt
        (by linarith [half_lt_self hδ₀_pos])))
      (hr₁_ball (ball_subset_ball (min_le_left _ _) hy))), ⟨hIcc_T₁ hs, mem_univ _⟩⟩
  let V : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t x ↦
    WithLp.toLp 2 (-(homotopyMatrix 1 example20SurrObj p x t)⁻¹ *ᵥ
      homotopyRhs 1 example20SurrObj p x t)
  let S := Icc tStar T₁ ×ˢ ball xStar r₀
  have hV_c1 := contDiffOn_surr_ode_rhs hIcc_T₁ hdet_box
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc.prod (isCompact_closedBall xStar r))
    |>.exists_bound_of_continuousOn ((hV_c1.continuousOn_fderivWithin
      (UniqueDiffOn.prod (uniqueDiffOn_Icc htStar_T₁) isOpen_ball.uniqueDiffOn) le_rfl).mono
        (Set.prod_mono Subset.rfl hcb_ball))
  let K : ℝ≥0 := ⟨max K₀ 0, le_max_right _ _⟩
  have hLip : ∀ t ∈ Icc tStar T₁, LipschitzOnWith K (V t) (closedBall xStar r) := fun t ht ↦ by
    have hdiff_x : ∀ x ∈ closedBall xStar r, HasFDerivAt (V t)
        ((fderivWithin ℝ (Function.uncurry V) S (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) x := fun x hx ↦
      ((((hV_c1 (t, x) ⟨ht, hcb_ball hx⟩).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
        ).comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
          (fun _ hy ↦ ⟨ht, hy⟩)).hasFDerivAt (isOpen_ball.mem_nhds (hcb_ball hx))
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun x hx ↦ (hdiff_x x hx).differentiableAt)
      (fun x hx ↦ ?_) (convex_closedBall xStar r)
    rw [← NNReal.coe_le_coe, coe_nnNorm, (hdiff_x x hx).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun v ↦
      (ContinuousLinearMap.le_opNorm _ (0, v)).trans ?_
    rw [show ‖((0 : ℝ), v)‖ = ‖v‖ by simp [Prod.norm_def]]
    exact mul_le_mul_of_nonneg_right ((hK₀ (t, x) ⟨ht, hx⟩).trans (le_max_left _ _))
      (norm_nonneg v)
  obtain ⟨δa, hδa_pos, hδa⟩ :=
    Metric.continuousOn_iff.mp ha_c1.continuousOn tStar htStar_01 r hr_pos
  obtain ⟨δb, hδb_pos, hδb⟩ :=
    Metric.continuousOn_iff.mp hb_c1.continuousOn tStar htStar_01 r hr_pos
  let δ₁ : ℝ := min ((T₁ - tStar) / 2) (min (δa / 2) (δb / 2))
  have hδ₁_T₁ : tStar + δ₁ ≤ T₁ := by
    linarith [min_le_left ((T₁ - tStar) / 2) (min (δa / 2) (δb / 2))]
  have hball_mem : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {δγ : ℝ}, 0 < δγ → δ₁ ≤ δγ / 2 →
      (∀ t ∈ Icc (0 : ℝ) 1, dist t tStar < δγ → dist (γ t) (γ tStar) < r) →
      γ tStar = xStar → ∀ t ∈ Icc tStar (tStar + δ₁), γ t ∈ closedBall xStar r :=
    fun hδγ hle hcont heq t ht ↦ mem_closedBall.mpr (by
      rw [← heq]; refine (hcont t (hIcc_T₁ ⟨ht.1, ht.2.trans hδ₁_T₁⟩) ?_).le
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2, half_lt_self hδγ])
  have ha_ball := hball_mem hδa_pos ((min_le_right _ _).trans (min_le_left _ _)) hδa rfl
  have hb_ball := hball_mem hδb_pos ((min_le_right _ _).trans (min_le_right _ _)) hδb hba_star
  have hsolve : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 2)), ContDiffOn ℝ 1 γ (Icc 0 1) →
      (∀ t ∈ Icc tStar (tStar + δ₁), γ t ∈ closedBall xStar r) →
      (∀ t ∈ Ico tStar (tStar + δ₁), homotopyMatrix 1 example20SurrObj p (γ t) t *ᵥ
        (derivWithin γ (Icc (0 : ℝ) 1) t).ofLp + homotopyRhs 1 example20SurrObj p (γ t) t = 0) →
      ∀ t ∈ Ico tStar (tStar + δ₁), HasDerivWithinAt γ (V t (γ t)) (Ici t) t :=
    fun γ hγ_c1 hγ_ball hγ_ode t ht ↦ by
      have ht_T₁ : t ∈ Icc tStar T₁ := ⟨ht.1, ht.2.le.trans hδ₁_T₁⟩
      have hdet_t := hdet_box (t, γ t) ⟨ht_T₁, hcb_ball (hγ_ball t (Ico_subset_Icc_self ht))⟩
      have hd_eq : derivWithin γ (Icc (0 : ℝ) 1) t = V t (γ t) := by
        have hmul := congr_arg ((homotopyMatrix 1 example20SurrObj p (γ t) t)⁻¹ *ᵥ ·) (hγ_ode t ht)
        simp only [mulVec_add, mulVec_mulVec, Matrix.nonsing_inv_mul _
          (isUnit_iff_ne_zero.mpr hdet_t), one_mulVec, mulVec_zero] at hmul
        ext j; dsimp only [V]; rw [Matrix.neg_mulVec]
        exact eq_neg_of_add_eq_zero_left (congr_fun hmul j)
      rw [← hd_eq]
      exact ((hγ_c1 t (hIcc_T₁ ht_T₁)).differentiableWithinAt one_ne_zero
        ).hasDerivWithinAt.mono_of_mem_nhdsWithin (Filter.mem_of_superset
          (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) fun _ hs ↦
            ⟨htStar_ge.trans (ht.1.trans hs.1), hs.2.le.trans (hδ₁_T₁.trans (min_le_left _ _))⟩)
  have heq_right : EqOn b a (Icc tStar (tStar + δ₁)) := ODE_solution_unique_of_mem_Icc_right
    (fun t ht ↦ hLip t ⟨ht.1, ht.2.le.trans hδ₁_T₁⟩)
    (hb_c1.continuousOn.mono fun t ht ↦ hIcc_T₁ ⟨ht.1, ht.2.trans hδ₁_T₁⟩)
    (hsolve b hb_c1 hb_ball fun t ht ↦ by
      obtain ⟨hM, hR⟩ := homotopyMatrix_and_rhs_example20Surr_eq t
        (hr₂_ball (ball_subset_ball (min_le_right _ _)
          (hcb_ball (hb_ball t (Ico_subset_Icc_self ht)))))
      rw [hM, hR]; exact hb_ode t (hIcc_T₁ ⟨ht.1, ht.2.le.trans hδ₁_T₁⟩))
    (fun t ht ↦ hb_ball t (Ico_subset_Icc_self ht))
    (ha_c1.continuousOn.mono fun t ht ↦ hIcc_T₁ ⟨ht.1, ht.2.trans hδ₁_T₁⟩)
    (hsolve a ha_c1 ha_ball fun t ht ↦ ha_ode t (hIcc_T₁ ⟨ht.1, ht.2.le.trans hδ₁_T₁⟩))
    (fun t ht ↦ ha_ball t (Ico_subset_Icc_self ht)) hba_star
  linarith [lt_min (half_pos (sub_pos.mpr htStar_T₁))
      (lt_min (half_pos hδa_pos) (half_pos hδb_pos)),
    le_csInf hE_ne fun t ⟨ht_mem, ht_ne⟩ ↦ not_lt.mp fun hlt ↦ (lt_or_ge t tStar).elim
      (fun h ↦ ht_ne (hbefore t ⟨ht_mem.1, h⟩)) (fun h ↦ ht_ne (heq_right ⟨h, hlt.le⟩))]

/-- Main `[0, 1]` ODE trajectory existence, uniqueness, and closest-point optimality for the planar
log-sum-exp distance homotopy (`\label{ex:convexOptimization problem2}`). -/
theorem existsUnique_optimal_homotopy_path_example20 :
    let a₀ := ‖example20W‖⁻¹ • example20W; let f := distHomotopyObj example20W example20Y
    let p := concaveHomotopy unitBallQuadFun example20P1; let C := fun t ↦ concaveSublevel (p t)
    ∃ a : ℝ → EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ 1 a (Icc (0 : ℝ) 1) ∧ a 0 = a₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, homotopyMatrix 1 f p (a t) t *ᵥ
        (derivWithin a (Icc (0 : ℝ) 1) t).ofLp + homotopyRhs 1 f p (a t) t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, a t ∈ C t ∧ IsMaxOn (f t) (C t) (a t)) ∧
      (a 1 ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ example20P1 x} ∧
        IsMinOn (fun x ↦ ‖x - example20Y‖)
          {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ example20P1 x} (a 1)) ∧
      (∀ b : ℝ → EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1) → b 0 = a₀ →
        (∀ t ∈ Icc (0 : ℝ) 1, homotopyMatrix 1 f p (b t) t *ᵥ
          (derivWithin b (Icc (0 : ℝ) 1) t).ofLp + homotopyRhs 1 f p (b t) t = 0) →
        EqOn b a (Icc (0 : ℝ) 1)) := by
  intro a₀ f p C; obtain ⟨hC, hreg, hp_c3⟩ := example20_homotopy_props
  have h0_max := isMaxOn_distHomotopyObj_zero (w := example20W) (fun h0 ↦ by
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h0
    simp [example20W_ofLp] at h1) example20Y
  have hC0_eq : {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ 1 - ‖x‖ ^ 2} = C 0 := by
    ext x; dsimp only [C, p]; simp [concaveSublevel_def, unitBallQuadFun_apply]
  have hsurr_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ C t, example20SurrObj t z = f t z := fun t ht z hz ↦ by
    simp [example20SurrObj, f,
      example20Cap_eq_self (le_trans (concaveSublevel_example20_coord1_lt ht hz).le (by norm_num))]
  have ha₀_surr : a₀ ∈ C 0 ∧ IsMaxOn (example20SurrObj 0) (C 0) a₀ :=
    ⟨hC0_eq ▸ h0_max.1, isMaxOn_iff.mpr fun x hx ↦ by
      rw [hsurr_eq 0 ⟨le_rfl, zero_le_one⟩ x hx,
        hsurr_eq 0 ⟨le_rfl, zero_le_one⟩ a₀ (hC0_eq ▸ h0_max.1)]
      exact isMaxOn_iff.mp h0_max.2.1 x (hC0_eq.symm ▸ hx)⟩
  obtain ⟨a, ha_c1, ha0, ha_ode_surr, ha_opt_surr, _⟩ :=
    existsUnique_optimal_homotopy_path_concave_obj_Icc hC hreg hp_c3
      (fun t ht x _ ↦ isStrictlyQuasiConcaveAt_example20_homotopy ht x)
      contDiffOn_uncurry_example20SurrObj (fun _ ht ↦ concaveOn_example20SurrObj ht)
      (fun _ ht x ↦ (gradient_example20SurrObj_coord1_pos ht x).ne') ha₀_surr
  have ha_ode : ∀ t ∈ Icc (0 : ℝ) 1, homotopyMatrix 1 f p (a t) t *ᵥ
      (derivWithin a (Icc (0 : ℝ) 1) t).ofLp + homotopyRhs 1 f p (a t) t = 0 := fun t ht ↦ by
    obtain ⟨hM, hR⟩ := homotopyMatrix_and_rhs_example20Surr_eq t
      (lt_trans (concaveSublevel_example20_coord1_lt ht (ha_opt_surr t ht).1) (by norm_num))
    rw [← hM, ← hR]; exact ha_ode_surr t ht
  have ha_opt : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ C t ∧ IsMaxOn (f t) (C t) (a t) := fun t ht ↦
    ⟨(ha_opt_surr t ht).1, isMaxOn_iff.mpr fun x hx ↦ by
      simpa only [hsurr_eq t ht x hx, hsurr_eq t ht (a t) (ha_opt_surr t ht).1] using
        isMaxOn_iff.mp (ha_opt_surr t ht).2 x hx⟩
  have ha1 := ha_opt 1 (right_mem_Icc.mpr zero_le_one)
  rw [show C 1 = {x | 0 ≤ example20P1 x} by dsimp only [C, p]; simp [concaveSublevel_def]] at ha1
  exact ⟨a, ha_c1, ha0, ha_ode, ha_opt,
    ⟨ha1.1, (isMaxOn_distHomotopyObj_example20_one_iff_isMinOn (a 1)).mp ha1.2⟩,
    fun b hb_c1 hb0 hb_ode ↦
      example20_ode_uniqueness a ha_c1 ha0 ha_opt_surr ha_ode_surr b hb_c1 hb0 hb_ode⟩

end Papers.arxiv_2403_02095
