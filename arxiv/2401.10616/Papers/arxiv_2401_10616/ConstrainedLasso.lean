module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, Vyacheslav
   Kungurtsev, "Mini-batch stochastic subgradient for functional constrained optimization",
   arXiv:2401.10616v1, https://arxiv.org/abs/2401.10616, DOI:
   https://doi.org/10.1080/02331934.2023.2189015. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10616.ConvexConvergence
public import Papers.arxiv_2401_10616.StochasticReformulation

import Mathlib.Tactic.NormNum

/-!
# Constrained Lasso, Robust Sparse SVM, and Mini-Batch Instantiation

Formalization of the Section 5 numerical modeling framework of *Mini-batch stochastic subgradient
for functional constrained optimization* (`arXiv:2401.10616v1`), together with an end-to-end
multi-element mini-batch convergence instantiation under standard Lean axioms.

## Main declarations
- `lassoSmoothComp`, `lassoL1Comp`, `lassoConstr`, `lassoConstrBound`, `lassoObjGradBound`,
  `constrained_lasso_modeling_equiv`.
- `svmPack`, `svmProjW`, `svmProjD`, `svmProjU`, `svmObj`, `svmPackedObj`, `svmConstr`,
  `svmLassoA`, `svmLassoDelta`, `svmLassoCLin`, `svmLassoDLin`, `svmLassoMSocp`, `svmLassoCSocp`,
  `robust_sparse_svm_reduction`.
- `pairPartition4`, `pairSamplingMeasure4`, `demoDomain`, `demoA`, `demoDelta`, `demoCLin`,
  `demoMSocp`, `demoStepsize`, `demoInit`, `constrained_lasso_minibatch_convergence`.

## Source correspondence
- `minibatch_subgradient2022.tex`, Section 5, lines 804–825:
  constrained Lasso / SOCP problem `\eqref{eq:Numprob}` (Eq. 21) and robust sparse SVM reduction.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2401_10616
open MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal NNReal

public section

/-! ### 1. General Constrained Lasso and Second-Order Cone Model -/

/-- Smooth least-squares component `f_i(x) = (1 / 2) * (⟪a_i, x⟫_ℝ - b_i)^2`. -/
noncomputable def lassoSmoothComp {n N : ℕ} (a : Fin N → Vec n) (b : Fin N → ℝ)
    (i : Fin N) (x : Vec n) : ℝ := (1 / 2) * (⟪a i, x⟫_ℝ - b i) ^ 2
theorem lassoSmoothComp_def {n N : ℕ} (a : Fin N → Vec n) (b : Fin N → ℝ) (i : Fin N) :
    lassoSmoothComp a b i = fun x ↦ (1 / 2) * (⟪a i, x⟫_ℝ - b i) ^ 2 := by rfl
@[simp, grind =] theorem lassoSmoothComp_apply {n N : ℕ} (a : Fin N → Vec n) (b : Fin N → ℝ)
    (i : Fin N) (x : Vec n) : lassoSmoothComp a b i x = (1 / 2) * (⟪a i, x⟫_ℝ - b i) ^ 2 := by rfl

/-- Nonsmooth `ℓ_1` penalty component `g_i(x) = |⟪δ_i, x⟫_ℝ|`. -/
noncomputable def lassoL1Comp {n N : ℕ} (δ : Fin N → Vec n) (i : Fin N) (x : Vec n) : ℝ :=
  |⟪δ i, x⟫_ℝ|
theorem lassoL1Comp_def {n N : ℕ} (δ : Fin N → Vec n) (i : Fin N) :
    lassoL1Comp δ i = fun x ↦ |⟪δ i, x⟫_ℝ| := by rfl
@[simp, grind =] theorem lassoL1Comp_apply {n N : ℕ} (δ : Fin N → Vec n) (i : Fin N)
    (x : Vec n) : lassoL1Comp δ i x = |⟪δ i, x⟫_ℝ| := by rfl

/-- Combined family of `2 * m` linear and second-order cone constraints for constrained Lasso. -/
noncomputable def lassoConstr {n m k_socp : ℕ} (cLin : Fin m → Vec n) (dLin : Fin m → ℝ)
    (M_socp : Fin m → (Vec n →L[ℝ] Vec k_socp)) (cSocp : Fin m → Vec n) (dSocp : Fin m → ℝ)
    (j : Fin (2 * m)) (x : Vec n) : ℝ :=
  if hj : j.1 < m then -(⟪cLin ⟨j.1, hj⟩, x⟫_ℝ + dLin ⟨j.1, hj⟩)
  else ‖M_socp ⟨j.1 - m, by omega⟩ x‖ -
    (⟪cSocp ⟨j.1 - m, by omega⟩, x⟫_ℝ + dSocp ⟨j.1 - m, by omega⟩)
theorem lassoConstr_def {n m k_socp : ℕ} (cLin : Fin m → Vec n) (dLin : Fin m → ℝ)
    (M_socp : Fin m → (Vec n →L[ℝ] Vec k_socp)) (cSocp : Fin m → Vec n) (dSocp : Fin m → ℝ)
    (j : Fin (2 * m)) : lassoConstr cLin dLin M_socp cSocp dSocp j = fun x ↦
      if hj : j.1 < m then -(⟪cLin ⟨j.1, hj⟩, x⟫_ℝ + dLin ⟨j.1, hj⟩)
      else ‖M_socp ⟨j.1 - m, by omega⟩ x‖ -
        (⟪cSocp ⟨j.1 - m, by omega⟩, x⟫_ℝ + dSocp ⟨j.1 - m, by omega⟩) := by rfl
@[simp, grind =] theorem lassoConstr_apply {n m k_socp : ℕ} (cLin : Fin m → Vec n)
    (dLin : Fin m → ℝ) (M_socp : Fin m → (Vec n →L[ℝ] Vec k_socp)) (cSocp : Fin m → Vec n)
    (dSocp : Fin m → ℝ) (j : Fin (2 * m)) (x : Vec n) :
    lassoConstr cLin dLin M_socp cSocp dSocp j x =
      if hj : j.1 < m then -(⟪cLin ⟨j.1, hj⟩, x⟫_ℝ + dLin ⟨j.1, hj⟩)
      else ‖M_socp ⟨j.1 - m, by omega⟩ x‖ -
        (⟪cSocp ⟨j.1 - m, by omega⟩, x⟫_ℝ + dSocp ⟨j.1 - m, by omega⟩) := by rfl

/-- Positive subgradient norm bound `B_h(j) > 0` for `lassoConstr`. -/
noncomputable def lassoConstrBound {n m k_socp : ℕ} (cLin : Fin m → Vec n)
    (M_socp : Fin m → (Vec n →L[ℝ] Vec k_socp)) (cSocp : Fin m → Vec n) (j : Fin (2 * m)) : ℝ :=
  if hj : j.1 < m then max 1 ‖cLin ⟨j.1, hj⟩‖
  else max 1 (‖M_socp ⟨j.1 - m, by omega⟩‖ + ‖cSocp ⟨j.1 - m, by omega⟩‖)
theorem lassoConstrBound_def {n m k_socp : ℕ} (cLin : Fin m → Vec n)
    (M_socp : Fin m → (Vec n →L[ℝ] Vec k_socp)) (cSocp : Fin m → Vec n) :
    lassoConstrBound cLin M_socp cSocp = fun j ↦
      if hj : j.1 < m then max 1 ‖cLin ⟨j.1, hj⟩‖
      else max 1 (‖M_socp ⟨j.1 - m, by omega⟩‖ + ‖cSocp ⟨j.1 - m, by omega⟩‖) := by rfl
@[simp, grind =] theorem lassoConstrBound_apply {n m k_socp : ℕ} (cLin : Fin m → Vec n)
    (M_socp : Fin m → (Vec n →L[ℝ] Vec k_socp)) (cSocp : Fin m → Vec n) (j : Fin (2 * m)) :
    lassoConstrBound cLin M_socp cSocp j =
      if hj : j.1 < m then max 1 ‖cLin ⟨j.1, hj⟩‖
      else max 1 (‖M_socp ⟨j.1 - m, by omega⟩‖ + ‖cSocp ⟨j.1 - m, by omega⟩‖) := by rfl

/-- Objective subgradient bound constant `B` on `Metric.closedBall 0 R` for constrained Lasso. -/
noncomputable def lassoObjGradBound {n N : ℕ} (a : Fin N → Vec n) (b : Fin N → ℝ)
    (δ : Fin N → Vec n) (R : ℝ) : ℝ :=
  Real.sqrt ((2 / (N : ℝ)) * ∑ i : Fin N, (((‖a i‖ * R + |b i|) * ‖a i‖) ^ 2 + ‖δ i‖ ^ 2))
theorem lassoObjGradBound_def {n N : ℕ} (a : Fin N → Vec n) (b : Fin N → ℝ)
    (δ : Fin N → Vec n) (R : ℝ) : lassoObjGradBound a b δ R =
      Real.sqrt ((2 / (N : ℝ)) * ∑ i : Fin N,
        (((‖a i‖ * R + |b i|) * ‖a i‖) ^ 2 + ‖δ i‖ ^ 2)) := by rfl

private lemma convexOn_lassoSmoothComp {n N : ℕ} (a : Fin N → Vec n) (b : Fin N → ℝ)
    (i : Fin N) : ConvexOn ℝ Set.univ (lassoSmoothComp a b i) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [lassoSmoothComp_apply, smul_eq_mul]
  have hlin : ⟪a i, u • x + v • y⟫_ℝ - b i = u * (⟪a i, x⟫_ℝ - b i) + v * (⟪a i, y⟫_ℝ - b i) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith [show (u + v) * b i = b i by rw [huv, one_mul]]
  rw [hlin]; set rx := ⟪a i, x⟫_ℝ - b i; set ry := ⟪a i, y⟫_ℝ - b i
  have hid : u * ((1 / 2) * rx ^ 2) + v * ((1 / 2) * ry ^ 2) - (1 / 2) * (u * rx + v * ry) ^ 2 =
      (1 / 2) * u * v * (rx - ry) ^ 2 + (1 / 2) * (u * rx ^ 2 + v * ry ^ 2) * (1 - (u + v)) := by
    ring
  rw [huv, sub_self, mul_zero, add_zero] at hid; nlinarith [sq_nonneg (rx - ry), mul_nonneg hu hv]
private lemma convexOn_lassoL1Comp {n N : ℕ} (δ : Fin N → Vec n) (i : Fin N) :
    ConvexOn ℝ Set.univ (lassoL1Comp δ i) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv _ ↦ ?_⟩
  simp only [lassoL1Comp_apply, smul_eq_mul, inner_add_right, real_inner_smul_right]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])
private lemma convexOn_lassoConstr {n m k_socp : ℕ} (cLin : Fin m → Vec n) (dLin : Fin m → ℝ)
    (M_socp : Fin m → (Vec n →L[ℝ] Vec k_socp)) (cSocp : Fin m → Vec n) (dSocp : Fin m → ℝ)
    (j : Fin (2 * m)) : ConvexOn ℝ Set.univ (lassoConstr cLin dLin M_socp cSocp dSocp j) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [lassoConstr_apply, smul_eq_mul]; split_ifs with hj
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith [show (u + v) * dLin ⟨j.1, hj⟩ = dLin ⟨j.1, hj⟩ by rw [huv, one_mul]]
  · set idx : Fin m := ⟨j.1 - m, by omega⟩
    have hnorm : ‖M_socp idx (u • x + v • y)‖ ≤ u * ‖M_socp idx x‖ + v * ‖M_socp idx y‖ := by
      rw [map_add, map_smul, map_smul]; exact (norm_add_le _ _).trans_eq
        (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv])
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith [show (u + v) * dSocp idx = dSocp idx by rw [huv, one_mul]]

private lemma hasBoundedSubgradOn_lassoSmoothComp {n N : ℕ} {Y : Set (Vec n)} {R : ℝ}
    (hY : Y ⊆ Metric.closedBall 0 R) (a : Fin N → Vec n) (b : Fin N → ℝ) (i : Fin N) :
    Optimization.HasBoundedSubgradOn Y (lassoSmoothComp a b i) ((‖a i‖ * R + |b i|) * ‖a i‖) := by
  rw [Optimization.hasBoundedSubgradOn_iff]; intro x hx s hs; set g₀ := (⟪a i, x⟫_ℝ - b i) • a i
  have hs_eq : s = g₀ := by
    rw [Optimization.mem_hilbertSubdiff_iff] at hs
    set d : Vec n := s - g₀; set t : ℝ := 1 / (‖a i‖ ^ 2 + 1)
    have hden_pos : 0 < ‖a i‖ ^ 2 + 1 := by positivity
    have ht_pos : 0 < t := div_pos zero_lt_one hden_pos
    have hstep := hs (x + t • d); simp only [lassoSmoothComp_apply, add_sub_cancel_left] at hstep
    have hinner_s : ⟪s, t • d⟫_ℝ = t * ‖d‖ ^ 2 + t * (⟪a i, x⟫_ℝ - b i) * ⟪a i, d⟫_ℝ := by
      rw [show s = d + g₀ by dsimp only [d]; abel, inner_add_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_smul_right]
      dsimp only [g₀]; rw [real_inner_smul_left]; ring
    rw [hinner_s, show ⟪a i, x + t • d⟫_ℝ - b i = (⟪a i, x⟫_ℝ - b i) + t * ⟪a i, d⟫_ℝ by
      rw [inner_add_right, real_inner_smul_right]; ring] at hstep
    have hcs : ⟪a i, d⟫_ℝ ^ 2 ≤ ‖a i‖ ^ 2 * ‖d‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (a i) d) 2
      rwa [sq_abs, mul_pow] at h1
    have hdiv : ‖d‖ ^ 2 ≤ (1 / 2) * t * (‖a i‖ ^ 2 * ‖d‖ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ (1 / 2) * t ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left hdiv hden_pos.le
    rw [show (‖a i‖ ^ 2 + 1) * ((1 / 2) * t * (‖a i‖ ^ 2 * ‖d‖ ^ 2)) =
      (1 / 2) * ‖a i‖ ^ 2 * ‖d‖ ^ 2 by dsimp only [t]; field_simp [hden_pos.ne']] at hmul
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg d, sq_nonneg ‖a i‖]))
  rw [hs_eq, norm_smul, Real.norm_eq_abs]
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hY hx
  have habs : |⟪a i, x⟫_ℝ - b i| ≤ ‖a i‖ * R + |b i| := by
    linarith [abs_sub (⟪a i, x⟫_ℝ) (b i), abs_real_inner_le_norm (a i) x,
      mul_le_mul_of_nonneg_left hxR (norm_nonneg (a i))]
  exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
private lemma hasBoundedSubgradOn_lassoL1Comp {n N : ℕ} (Y : Set (Vec n))
    (δ : Fin N → Vec n) (i : Fin N) :
    Optimization.HasBoundedSubgradOn Y (lassoL1Comp δ i) ‖δ i‖ := by
  let K : ℝ≥0 := ⟨‖δ i‖, norm_nonneg _⟩
  have hlip : LipschitzWith K (lassoL1Comp δ i) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]; simp only [lassoL1Comp_apply, K]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans
      (by rw [← inner_sub_right]; exact abs_real_inner_le_norm (δ i) (x - y))
  exact Optimization.hasBoundedSubgradOn_of_lipschitzWith hlip Y
private lemma hasBoundedConstrSubgrad_lassoConstr {n m k_socp : ℕ} (Y : Set (Vec n))
    (cLin : Fin m → Vec n) (dLin : Fin m → ℝ) (M_socp : Fin m → (Vec n →L[ℝ] Vec k_socp))
    (cSocp : Fin m → Vec n) (dSocp : Fin m → ℝ) :
    HasBoundedConstrSubgrad Y (lassoConstr cLin dLin M_socp cSocp dSocp)
      (lassoConstrBound cLin M_socp cSocp) := by
  rw [hasBoundedConstrSubgrad_def]; intro j; by_cases hj : j.1 < m
  · rw [show lassoConstr cLin dLin M_socp cSocp dSocp j =
        fun x ↦ -(⟪cLin ⟨j.1, hj⟩, x⟫_ℝ + dLin ⟨j.1, hj⟩) from funext fun x ↦ by simp [hj],
      show lassoConstrBound cLin M_socp cSocp j = max 1 ‖cLin ⟨j.1, hj⟩‖ by simp [hj]]
    let K : ℝ≥0 := ⟨max 1 ‖cLin ⟨j.1, hj⟩‖, by positivity⟩
    have hlip : LipschitzWith K (fun x ↦ -(⟪cLin ⟨j.1, hj⟩, x⟫_ℝ + dLin ⟨j.1, hj⟩)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, dist_eq_norm]; simp only [K]
        rw [show -(⟪cLin ⟨j.1, hj⟩, x⟫_ℝ + dLin ⟨j.1, hj⟩) -
          -(⟪cLin ⟨j.1, hj⟩, y⟫_ℝ + dLin ⟨j.1, hj⟩) = -⟪cLin ⟨j.1, hj⟩, x - y⟫_ℝ by
          rw [inner_sub_right]; ring, abs_neg]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _))
    exact ⟨lt_of_lt_of_le zero_lt_one (le_max_left 1 _),
      Optimization.hasBoundedSubgradOn_of_lipschitzWith hlip Y⟩
  · set idx : Fin m := ⟨j.1 - m, by omega⟩
    rw [show lassoConstr cLin dLin M_socp cSocp dSocp j =
        fun x ↦ ‖M_socp idx x‖ - (⟪cSocp idx, x⟫_ℝ + dSocp idx) from
        funext fun x ↦ by simp [hj, idx],
      show lassoConstrBound cLin M_socp cSocp j =
        max 1 (‖M_socp idx‖ + ‖cSocp idx‖) by simp [hj, idx]]
    let K : ℝ≥0 := ⟨max 1 (‖M_socp idx‖ + ‖cSocp idx‖), by positivity⟩
    have hlip : LipschitzWith K (fun x ↦ ‖M_socp idx x‖ - (⟪cSocp idx, x⟫_ℝ + dSocp idx)) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, dist_eq_norm]; simp only [K]
        rw [show (‖M_socp idx x‖ - (⟪cSocp idx, x⟫_ℝ + dSocp idx)) -
          (‖M_socp idx y‖ - (⟪cSocp idx, y⟫_ℝ + dSocp idx)) =
          (‖M_socp idx x‖ - ‖M_socp idx y‖) + (-⟪cSocp idx, x - y⟫_ℝ) by rw [inner_sub_right]; ring]
        have h1 : |‖M_socp idx x‖ - ‖M_socp idx y‖| ≤ ‖M_socp idx‖ * ‖x - y‖ :=
          (abs_norm_sub_norm_le _ _).trans (by rw [← map_sub]; exact (M_socp idx).le_opNorm (x - y))
        have h2 : |-⟪cSocp idx, x - y⟫_ℝ| ≤ ‖cSocp idx‖ * ‖x - y‖ := by
          rw [abs_neg]; exact abs_real_inner_le_norm (cSocp idx) (x - y)
        exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans
          (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _))
    exact ⟨lt_of_lt_of_le zero_lt_one (le_max_left 1 _),
      Optimization.hasBoundedSubgradOn_of_lipschitzWith hlip Y⟩

/-- Modeling equivalence and structural verification for constrained Lasso with linear and
second-order cone constraints: objective identity, feasible-set characterization, global convexity,
bounded constraint subgradients, and bounded objective gradient growth (`L = 0`) on
`Y ⊆ Metric.closedBall 0 R`. -/
theorem constrained_lasso_modeling_equiv {n N m k_socp : ℕ}
    (Y : Set (Vec n)) (a : Fin N → Vec n) (b : Fin N → ℝ) (δ : Fin N → Vec n)
    (cLin : Fin m → Vec n) (dLin : Fin m → ℝ) (M_socp : Fin m → (Vec n →L[ℝ] Vec k_socp))
    (cSocp : Fin m → Vec n) (dSocp : Fin m → ℝ) :
    (∀ x : Vec n, (N : ℝ) * objFun (lassoSmoothComp a b) (lassoL1Comp δ) x =
      (1 / 2) * (∑ i : Fin N, (⟪a i, x⟫_ℝ - b i) ^ 2) + ∑ i : Fin N, |⟪δ i, x⟫_ℝ|) ∧
    (∀ x : Vec n, x ∈ feasibleSet Y (lassoConstr cLin dLin M_socp cSocp dSocp) ↔
      x ∈ Y ∧ (∀ i : Fin m, 0 ≤ ⟪cLin i, x⟫_ℝ + dLin i) ∧
        (∀ i : Fin m, ‖M_socp i x‖ ≤ ⟪cSocp i, x⟫_ℝ + dSocp i)) ∧
    (∀ i : Fin N, ConvexOn ℝ Set.univ (lassoSmoothComp a b i)) ∧
    (∀ i : Fin N, ConvexOn ℝ Set.univ (lassoL1Comp δ i)) ∧
    (∀ j : Fin (2 * m), ConvexOn ℝ Set.univ (lassoConstr cLin dLin M_socp cSocp dSocp j)) ∧
    HasBoundedConstrSubgrad Y (lassoConstr cLin dLin M_socp cSocp dSocp)
      (lassoConstrBound cLin M_socp cSocp) ∧
    (∀ {R : ℝ}, Y ⊆ Metric.closedBall 0 R → ∀ Fstar : ℝ,
      HasBoundedObjGrad Y (lassoSmoothComp a b) (lassoL1Comp δ) Fstar
        (lassoObjGradBound a b δ R) 0) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, convexOn_lassoSmoothComp a b, convexOn_lassoL1Comp δ,
    convexOn_lassoConstr cLin dLin M_socp cSocp dSocp,
    hasBoundedConstrSubgrad_lassoConstr Y cLin dLin M_socp cSocp dSocp, fun {R} hY Fstar ↦ ?_⟩
  · rcases eq_or_ne N 0 with rfl | hN; · simp
    · rw [objFun_apply, ← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr hN), one_mul,
        Finset.sum_add_distrib]
      simp only [lassoSmoothComp_apply, lassoL1Comp_apply, ← Finset.mul_sum]
  · rw [mem_feasibleSet_iff]
    refine ⟨fun ⟨hxY, hall⟩ ↦ ⟨hxY, fun i ↦ ?_, fun i ↦ ?_⟩,
      fun ⟨hxY, hlin, hsocp⟩ ↦ ⟨hxY, fun j ↦ ?_⟩⟩
    · have hj := hall ⟨i.1, by omega⟩
      simp only [lassoConstr_apply, i.2, ↓reduceDIte] at hj; linarith
    · have hj := hall ⟨m + i.1, by omega⟩
      simp only [lassoConstr_apply, show ¬ (m + i.1 < m) by omega, ↓reduceDIte,
        show m + i.1 - m = i.1 by omega] at hj; linarith
    · simp only [lassoConstr_apply]; split_ifs with hj
      · linarith [hlin ⟨j.1, hj⟩]
      · linarith [hsocp ⟨j.1 - m, by omega⟩]
  · exact example1_lipschitz_satisfies_boundedObjGrad
      (fun i ↦ hasBoundedSubgradOn_lassoSmoothComp hY a b i)
      (fun i ↦ hasBoundedSubgradOn_lassoL1Comp Y δ i) (Real.sqrt_nonneg _)
      (by rw [lassoObjGradBound_def]; exact Real.sq_sqrt (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)))

/-! ### 2. Robust Sparse Support Vector Machine Reduction -/

/-- Coordinate embedding packing `(w, d, u) ∈ Vec n × ℝ × Vec m` into `Vec (n + 1 + m)`. -/
noncomputable def svmPack {n m : ℕ} (w : Vec n) (d : ℝ) (u : Vec m) : Vec (n + 1 + m) :=
  (WithLp.equiv 2 (Fin (n + 1 + m) → ℝ)).symm fun k ↦
    if hk₁ : k.1 < n then w ⟨k.1, hk₁⟩
    else if hk₂ : k.1 = n then d else u ⟨k.1 - (n + 1), by omega⟩
theorem svmPack_def {n m : ℕ} (w : Vec n) (d : ℝ) (u : Vec m) :
    svmPack w d u = (WithLp.equiv 2 (Fin (n + 1 + m) → ℝ)).symm fun k ↦
      if hk₁ : k.1 < n then w ⟨k.1, hk₁⟩
      else if hk₂ : k.1 = n then d else u ⟨k.1 - (n + 1), by omega⟩ := by rfl
@[simp, grind =] theorem svmPack_apply {n m : ℕ} (w : Vec n) (d : ℝ) (u : Vec m)
    (k : Fin (n + 1 + m)) : svmPack w d u k =
      if hk₁ : k.1 < n then w ⟨k.1, hk₁⟩
      else if hk₂ : k.1 = n then d else u ⟨k.1 - (n + 1), by omega⟩ := by rfl
/-- Continuous linear projection extracting `w ∈ Vec n` from `x ∈ Vec (n + 1 + m)`. -/
noncomputable def svmProjW {n m : ℕ} : Vec (n + 1 + m) →L[ℝ] Vec n :=
  ∑ l : Fin n, (EuclideanSpace.proj (⟨l.1, by omega⟩ : Fin (n + 1 + m))).smulRight
    (EuclideanSpace.single l (1 : ℝ))
theorem svmProjW_def {n m : ℕ} : (svmProjW : Vec (n + 1 + m) →L[ℝ] Vec n) =
    ∑ l : Fin n, (EuclideanSpace.proj (⟨l.1, by omega⟩ : Fin (n + 1 + m))).smulRight
      (EuclideanSpace.single l (1 : ℝ)) := by rfl
private lemma vec_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Vec d) (k : Fin d) :
    (∑ i ∈ s, v i) k = ∑ i ∈ s, v i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, ih]
@[simp, grind =] theorem svmProjW_coord {n m : ℕ} (x : Vec (n + 1 + m)) (l : Fin n) :
    svmProjW x l = x ⟨l.1, by omega⟩ := by
  rw [svmProjW_def, sum_apply, vec_sum_apply, Finset.sum_congr rfl fun i _ ↦ (show
    ((EuclideanSpace.proj (⟨i.1, by omega⟩ : Fin (n + 1 + m))).smulRight
      (EuclideanSpace.single i (1 : ℝ)) x) l = if i = l then x ⟨l.1, by omega⟩ else 0 by
    by_cases hil : i = l; · subst hil; simp
    · simp [hil, Ne.symm hil])]; simp
/-- Coordinate projection extracting the intercept `d ∈ ℝ` from `x ∈ Vec (n + 1 + m)`. -/
def svmProjD {n m : ℕ} (x : Vec (n + 1 + m)) : ℝ := x ⟨n, by omega⟩
theorem svmProjD_def {n m : ℕ} :
    (svmProjD : Vec (n + 1 + m) → ℝ) = fun x ↦ x ⟨n, by omega⟩ := by rfl
@[grind =] theorem svmProjD_apply {n m : ℕ} (x : Vec (n + 1 + m)) :
    svmProjD x = x ⟨n, by omega⟩ := by rfl
/-- Coordinate projection extracting the slack vector `u ∈ Vec m` from `x ∈ Vec (n + 1 + m)`. -/
noncomputable def svmProjU {n m : ℕ} (x : Vec (n + 1 + m)) : Vec m :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm fun i ↦ x ⟨n + 1 + i.1, by omega⟩
theorem svmProjU_def {n m : ℕ} : (svmProjU : Vec (n + 1 + m) → Vec m) =
    fun x ↦ (WithLp.equiv 2 (Fin m → ℝ)).symm fun i ↦ x ⟨n + 1 + i.1, by omega⟩ := by rfl
@[simp, grind =] theorem svmProjU_coord {n m : ℕ} (x : Vec (n + 1 + m)) (i : Fin m) :
    svmProjU x i = x ⟨n + 1 + i.1, by omega⟩ := by rfl
@[simp] theorem svmProjW_svmPack {n m : ℕ} (w : Vec n) (d : ℝ) (u : Vec m) :
    svmProjW (svmPack w d u) = w := by ext l; simp [l.2]
@[simp] theorem svmProjD_svmPack {n m : ℕ} (w : Vec n) (d : ℝ) (u : Vec m) :
    svmProjD (svmPack w d u) = d := by simp [svmProjD_apply, svmPack_apply]
@[simp] theorem svmProjU_svmPack {n m : ℕ} (w : Vec n) (d : ℝ) (u : Vec m) :
    svmProjU (svmPack w d u) = u := by
  ext i; simp [svmProjU_coord, svmPack_apply, show ¬ (n + 1 + i.1 < n) by omega,
    show ¬ (n + 1 + i.1 = n) by omega, show n + 1 + i.1 - (n + 1) = i.1 by omega]
@[simp] theorem svmPack_proj {n m : ℕ} (x : Vec (n + 1 + m)) :
    svmPack (svmProjW x) (svmProjD x) (svmProjU x) = x := by
  ext k; simp only [svmPack_apply]; split_ifs with hk₁ hk₂
  · simp
  · rw [svmProjD_apply, show (⟨n, by omega⟩ : Fin (n + 1 + m)) = k from Fin.ext hk₂.symm]
  · simp [svmProjU_coord, show n + 1 + (k.1 - (n + 1)) = k.1 by omega]
private lemma sum_fin_svm_split {n m : ℕ} (φ : Fin (n + 1 + m) → ℝ) :
    ∑ k : Fin (n + 1 + m), φ k = (∑ l : Fin n, φ ⟨l.1, by omega⟩) + φ ⟨n, by omega⟩ +
      ∑ i : Fin m, φ ⟨n + 1 + i.1, by omega⟩ := by
  rw [Fin.sum_univ_add, Fin.sum_univ_castSucc]; rfl
private lemma inner_svmPack_left {n m : ℕ} (c_w : Vec n) (c_d : ℝ) (c_u : Vec m)
    (x : Vec (n + 1 + m)) : ⟪svmPack c_w c_d c_u, x⟫_ℝ =
      ⟪c_w, svmProjW x⟫_ℝ + c_d * svmProjD x + ⟪c_u, svmProjU x⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, sum_fin_svm_split]
  simp only [RCLike.inner_apply, conj_trivial]; congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun l _ ↦ by simp [l.2]
    · simp [svmPack_apply, svmProjD_apply, mul_comm]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      simp [svmPack_apply, svmProjU_coord, show ¬ (n + 1 + i.1 < n) by omega,
        show ¬ (n + 1 + i.1 = n) by omega, show n + 1 + i.1 - (n + 1) = i.1 by omega]

/-- Robust sparse SVM objective `(lam / 2) * ‖w‖^2 + δ_pen * ∑_i u_i + ∑_l |w_l|`. -/
noncomputable def svmObj {n m : ℕ} (lam δ_pen : ℝ) (w : Vec n) (u : Vec m) : ℝ :=
  (lam / 2) * ‖w‖ ^ 2 + δ_pen * (∑ i : Fin m, u i) + ∑ l : Fin n, |w l|
theorem svmObj_def {n m : ℕ} (lam δ_pen : ℝ) (w : Vec n) (u : Vec m) : svmObj lam δ_pen w u =
    (lam / 2) * ‖w‖ ^ 2 + δ_pen * (∑ i : Fin m, u i) + ∑ l : Fin n, |w l| := by rfl
/-- Packed robust sparse SVM objective on `Vec (n + 1 + m)`. -/
noncomputable def svmPackedObj {n m : ℕ} (lam δ_pen : ℝ) (x : Vec (n + 1 + m)) : ℝ :=
  svmObj lam δ_pen (svmProjW x) (svmProjU x)
theorem svmPackedObj_def {n m : ℕ} (lam δ_pen : ℝ) :
    (svmPackedObj lam δ_pen : Vec (n + 1 + m) → ℝ) =
      fun x ↦ svmObj lam δ_pen (svmProjW x) (svmProjU x) := by rfl
@[simp, grind =] theorem svmPackedObj_apply {n m : ℕ} (lam δ_pen : ℝ) (x : Vec (n + 1 + m)) :
    svmPackedObj lam δ_pen x = (lam / 2) * ‖svmProjW x‖ ^ 2 + δ_pen * (∑ i : Fin m, svmProjU x i) +
      ∑ l : Fin n, |svmProjW x l| := by rfl

/-- Functional constraint family of size `3 * m` for the robust sparse SVM on `Vec (n + 1 + m)`. -/
noncomputable def svmConstr {n m k_socp : ℕ} (zBar : Fin m → Vec n) (y_lbl : Fin m → ℝ)
    (M_svm : Fin m → (Vec n →L[ℝ] Vec k_socp)) (j : Fin (3 * m)) (x : Vec (n + 1 + m)) : ℝ :=
  if hj₁ : j.1 < m then -(svmProjU x ⟨j.1, hj₁⟩)
  else if hj₂ : j.1 < 2 * m then
    1 - svmProjU x ⟨j.1 - m, by omega⟩ -
      y_lbl ⟨j.1 - m, by omega⟩ * (⟪svmProjW x, zBar ⟨j.1 - m, by omega⟩⟫_ℝ + svmProjD x)
  else ‖M_svm ⟨j.1 - 2 * m, by omega⟩ (svmProjW x)‖ - svmProjU x ⟨j.1 - 2 * m, by omega⟩ -
    y_lbl ⟨j.1 - 2 * m, by omega⟩ * (⟪svmProjW x, zBar ⟨j.1 - 2 * m, by omega⟩⟫_ℝ + svmProjD x)
theorem svmConstr_def {n m k_socp : ℕ} (zBar : Fin m → Vec n) (y_lbl : Fin m → ℝ)
    (M_svm : Fin m → (Vec n →L[ℝ] Vec k_socp)) (j : Fin (3 * m)) :
    svmConstr zBar y_lbl M_svm j = fun x ↦
      if hj₁ : j.1 < m then -(svmProjU x ⟨j.1, hj₁⟩)
      else if hj₂ : j.1 < 2 * m then
        1 - svmProjU x ⟨j.1 - m, by omega⟩ -
          y_lbl ⟨j.1 - m, by omega⟩ * (⟪svmProjW x, zBar ⟨j.1 - m, by omega⟩⟫_ℝ + svmProjD x)
      else ‖M_svm ⟨j.1 - 2 * m, by omega⟩ (svmProjW x)‖ - svmProjU x ⟨j.1 - 2 * m, by omega⟩ -
        y_lbl ⟨j.1 - 2 * m, by omega⟩ *
          (⟪svmProjW x, zBar ⟨j.1 - 2 * m, by omega⟩⟫_ℝ + svmProjD x) := by rfl
@[simp, grind =] theorem svmConstr_apply {n m k_socp : ℕ} (zBar : Fin m → Vec n)
    (y_lbl : Fin m → ℝ) (M_svm : Fin m → (Vec n →L[ℝ] Vec k_socp))
    (j : Fin (3 * m)) (x : Vec (n + 1 + m)) : svmConstr zBar y_lbl M_svm j x =
      if hj₁ : j.1 < m then -(svmProjU x ⟨j.1, hj₁⟩)
      else if hj₂ : j.1 < 2 * m then
        1 - svmProjU x ⟨j.1 - m, by omega⟩ -
          y_lbl ⟨j.1 - m, by omega⟩ * (⟪svmProjW x, zBar ⟨j.1 - m, by omega⟩⟫_ℝ + svmProjD x)
      else ‖M_svm ⟨j.1 - 2 * m, by omega⟩ (svmProjW x)‖ - svmProjU x ⟨j.1 - 2 * m, by omega⟩ -
        y_lbl ⟨j.1 - 2 * m, by omega⟩ *
          (⟪svmProjW x, zBar ⟨j.1 - 2 * m, by omega⟩⟫_ℝ + svmProjD x) := by rfl

/-- Smooth least-squares row family `A` recasting `(lam / 2) * ‖w‖^2` into `lassoSmoothComp`. -/
noncomputable def svmLassoA {n m : ℕ} (lam : ℝ) (r : Fin (n + m)) : Vec (n + 1 + m) :=
  if hr : r.1 < n then svmPack (Real.sqrt lam • EuclideanSpace.single ⟨r.1, hr⟩ 1) 0 0 else 0
/-- Nonsmooth `ℓ_1` row family `Δ` recasting `∑_l |w_l| + δ_pen * ∑_i u_i` into `lassoL1Comp`. -/
noncomputable def svmLassoDelta {n m : ℕ} (δ_pen : ℝ) (r : Fin (n + m)) : Vec (n + 1 + m) :=
  if hr : r.1 < n then svmPack (EuclideanSpace.single ⟨r.1, hr⟩ 1) 0 0
  else svmPack 0 0 (δ_pen • EuclideanSpace.single ⟨r.1 - n, by omega⟩ 1)
/-- Linear constraint rows `C` recasting the SVM linear inequalities into `lassoConstr`. -/
noncomputable def svmLassoCLin {n m : ℕ} (zBar : Fin m → Vec n) (y_lbl : Fin m → ℝ)
    (r : Fin (2 * m)) : Vec (n + 1 + m) :=
  if hr : r.1 < m then svmPack 0 0 (EuclideanSpace.single ⟨r.1, hr⟩ 1)
  else svmPack (y_lbl ⟨r.1 - m, by omega⟩ • zBar ⟨r.1 - m, by omega⟩)
    (y_lbl ⟨r.1 - m, by omega⟩) (EuclideanSpace.single ⟨r.1 - m, by omega⟩ 1)
/-- Linear constraint offsets `d` recasting the SVM linear inequalities into `lassoConstr`. -/
def svmLassoDLin {m : ℕ} (r : Fin (2 * m)) : ℝ := if r.1 < m then 0 else -1
/-- Second-order cone operators recasting the SVM margin cone inequalities into `lassoConstr`. -/
noncomputable def svmLassoMSocp {n m k_socp : ℕ} (M_svm : Fin m → (Vec n →L[ℝ] Vec k_socp))
    (r : Fin (2 * m)) : Vec (n + 1 + m) →L[ℝ] Vec k_socp :=
  if hr : r.1 < m then (M_svm ⟨r.1, hr⟩).comp svmProjW else 0
/-- Second-order cone vectors recasting the SVM margin cone inequalities into `lassoConstr`. -/
noncomputable def svmLassoCSocp {n m : ℕ} (zBar : Fin m → Vec n) (y_lbl : Fin m → ℝ)
    (r : Fin (2 * m)) : Vec (n + 1 + m) :=
  if hr : r.1 < m then
    svmPack (y_lbl ⟨r.1, hr⟩ • zBar ⟨r.1, hr⟩) (y_lbl ⟨r.1, hr⟩) (EuclideanSpace.single ⟨r.1, hr⟩ 1)
  else 0

private lemma inner_single_left {d : ℕ} (i : Fin d) (v : Vec d) :
    ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ = v i := by rw [PiLp.inner_apply]; simp

private lemma svmLasso_constr_eval {n m k_socp : ℕ}
    (zBar : Fin m → Vec n) (y_lbl : Fin m → ℝ) (M_svm : Fin m → (Vec n →L[ℝ] Vec k_socp))
    (r : Fin (2 * (2 * m))) (x : Vec (n + 1 + m)) :
    lassoConstr (svmLassoCLin zBar y_lbl) svmLassoDLin (svmLassoMSocp M_svm)
        (svmLassoCSocp zBar y_lbl) 0 r x =
      if hr₃ : r.1 < 3 * m then svmConstr zBar y_lbl M_svm ⟨r.1, hr₃⟩ x else 0 := by
  have hmargin : ∀ i : Fin m,
      ⟪svmPack (y_lbl i • zBar i) (y_lbl i) (EuclideanSpace.single i 1), x⟫_ℝ =
        y_lbl i * (⟪svmProjW x, zBar i⟫_ℝ + svmProjD x) + svmProjU x i := fun i ↦ by
    rw [inner_svmPack_left, real_inner_smul_left, real_inner_comm (zBar i), inner_single_left]; ring
  have hslack : ∀ i : Fin m,
      ⟪svmPack (0 : Vec n) 0 (EuclideanSpace.single i 1), x⟫_ℝ = svmProjU x i := fun i ↦ by
    rw [inner_svmPack_left, inner_zero_left, zero_mul, inner_single_left]; ring
  simp only [lassoConstr_apply, Pi.zero_apply]; split_ifs with hr₂ hr₃ hr₃
  · by_cases hr₁ : r.1 < m
    · simp only [svmLassoCLin, svmLassoDLin, svmConstr_apply, hr₁, ↓reduceDIte, ↓reduceIte]
      rw [hslack]; ring
    · simp only [svmLassoCLin, svmLassoDLin, svmConstr_apply, hr₁, hr₂, ↓reduceDIte, ↓reduceIte]
      rw [hmargin ⟨r.1 - m, by omega⟩]; ring
  · omega
  · have hs : r.1 - 2 * m < m := by omega
    simp only [svmLassoMSocp, svmLassoCSocp, svmConstr_apply, show ¬ (r.1 < m) by omega, hr₂, hs,
      ↓reduceDIte, ContinuousLinearMap.comp_apply]
    rw [hmargin ⟨r.1 - 2 * m, hs⟩]; ring
  · simp [svmLassoMSocp, svmLassoCSocp, show ¬ (r.1 - 2 * m < m) by omega]

/-- Convexity, feasible-set characterization, and exact reduction of the robust sparse support
vector machine to the constrained Lasso linear and second-order cone framework. -/
theorem robust_sparse_svm_reduction {n m k_socp : ℕ}
    (Y : Set (Vec (n + 1 + m))) (zBar : Fin m → Vec n) (y_lbl : Fin m → ℝ)
    (M_svm : Fin m → (Vec n →L[ℝ] Vec k_socp)) :
    (∀ {lam : ℝ}, 0 ≤ lam → ∀ δ_pen : ℝ,
      ConvexOn ℝ (Set.univ : Set (Vec (n + 1 + m))) (svmPackedObj lam δ_pen)) ∧
    (∀ j : Fin (3 * m), ConvexOn ℝ Set.univ (svmConstr zBar y_lbl M_svm j)) ∧
    (∀ (w : Vec n) (d : ℝ) (u : Vec m),
      svmPack w d u ∈ feasibleSet Y (svmConstr zBar y_lbl M_svm) ↔
        svmPack w d u ∈ Y ∧ (∀ i : Fin m, 0 ≤ u i) ∧
          (∀ i : Fin m, 1 - u i ≤ y_lbl i * (⟪w, zBar i⟫_ℝ + d)) ∧
          (∀ i : Fin m, ‖M_svm i w‖ - u i ≤ y_lbl i * (⟪w, zBar i⟫_ℝ + d))) ∧
    (feasibleSet Y (svmConstr zBar y_lbl M_svm) =
      feasibleSet Y (lassoConstr (svmLassoCLin zBar y_lbl) svmLassoDLin (svmLassoMSocp M_svm)
        (svmLassoCSocp zBar y_lbl) 0)) ∧
    (∀ {lam δ_pen : ℝ}, 0 ≤ lam → 0 ≤ δ_pen →
      ∀ x ∈ feasibleSet Y (svmConstr zBar y_lbl M_svm),
        ((n + m : ℕ) : ℝ) * objFun (lassoSmoothComp (svmLassoA lam) 0)
          (lassoL1Comp (svmLassoDelta δ_pen)) x = svmPackedObj lam δ_pen x) := by
  refine ⟨fun {lam} hlam δ_pen ↦ ?_, fun j ↦ ?_, fun w d u ↦ ?_, ?_,
    fun {lam δ_pen} hlam hδ x hx ↦ ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [svmPackedObj_apply, smul_eq_mul]
    have htri : ‖svmProjW (a • x + b • y)‖ ≤ a * ‖svmProjW x‖ + b * ‖svmProjW y‖ := by
      rw [map_add, map_smul, map_smul]
      exact (norm_add_le _ _).trans_eq
        (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : a * ‖svmProjW x‖ ^ 2 + b * ‖svmProjW y‖ ^ 2 -
        (a * ‖svmProjW x‖ + b * ‖svmProjW y‖) ^ 2 =
        a * b * (‖svmProjW x‖ - ‖svmProjW y‖) ^ 2 +
          (a * ‖svmProjW x‖ ^ 2 + b * ‖svmProjW y‖ ^ 2) * (1 - (a + b)) := by ring
    rw [hab, sub_self, mul_zero, add_zero] at hdiff
    have hquad := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (‖svmProjW x‖ - ‖svmProjW y‖), mul_nonneg ha hb] :
        ‖svmProjW (a • x + b • y)‖ ^ 2 ≤ a * ‖svmProjW x‖ ^ 2 + b * ‖svmProjW y‖ ^ 2)
      (by positivity : 0 ≤ lam / 2)
    have hlin_u : ∑ i : Fin m, svmProjU (a • x + b • y) i =
        a * (∑ i : Fin m, svmProjU x i) + b * (∑ i : Fin m, svmProjU y i) := by
      simp only [svmProjU_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have hl1 : ∑ l : Fin n, |svmProjW (a • x + b • y) l| ≤
        a * (∑ l : Fin n, |svmProjW x l|) + b * (∑ l : Fin n, |svmProjW y l|) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    rw [hlin_u]; linarith
  · have hfun : svmConstr zBar y_lbl M_svm j =
        lassoConstr (svmLassoCLin zBar y_lbl) svmLassoDLin (svmLassoMSocp M_svm)
          (svmLassoCSocp zBar y_lbl) 0 ⟨j.1, by omega⟩ := funext fun x ↦ by
      have he := svmLasso_constr_eval zBar y_lbl M_svm ⟨j.1, by omega⟩ x
      simp only [j.2, ↓reduceDIte] at he; exact he.symm
    rw [hfun]; exact convexOn_lassoConstr _ _ _ _ _ _
  · rw [mem_feasibleSet_iff]
    refine ⟨fun ⟨hxY, hall⟩ ↦ ⟨hxY, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩,
      fun ⟨hxY, hu, hlin, hsocp⟩ ↦ ⟨hxY, fun j ↦ ?_⟩⟩
    · have hj := hall ⟨i.1, by omega⟩
      simp only [svmConstr_apply, i.2, ↓reduceDIte, svmProjU_svmPack] at hj; linarith
    · have hj := hall ⟨m + i.1, by omega⟩
      simp only [svmConstr_apply, show ¬ (m + i.1 < m) by omega, show m + i.1 < 2 * m by omega,
        ↓reduceDIte, show m + i.1 - m = i.1 by omega, svmProjU_svmPack, svmProjW_svmPack,
        svmProjD_svmPack] at hj; linarith
    · have hj := hall ⟨2 * m + i.1, by omega⟩
      simp only [svmConstr_apply, show ¬ (2 * m + i.1 < m) by omega,
        show ¬ (2 * m + i.1 < 2 * m) by omega, ↓reduceDIte, show 2 * m + i.1 - 2 * m = i.1 by omega,
        svmProjU_svmPack, svmProjW_svmPack, svmProjD_svmPack] at hj; linarith
    · simp only [svmConstr_apply, svmProjU_svmPack, svmProjW_svmPack, svmProjD_svmPack]
      split_ifs with hj₁ hj₂ <;>
        [linarith [hu ⟨j.1, hj₁⟩]; linarith [hlin ⟨j.1 - m, by omega⟩];
         linarith [hsocp ⟨j.1 - 2 * m, by omega⟩]]
  · ext x; rw [mem_feasibleSet_iff, mem_feasibleSet_iff]
    refine ⟨fun ⟨hxY, hs⟩ ↦ ⟨hxY, fun r ↦ ?_⟩, fun ⟨hxY, hl⟩ ↦ ⟨hxY, fun j ↦ ?_⟩⟩
    · rw [svmLasso_constr_eval]; split_ifs with hr₃; exacts [hs ⟨r.1, hr₃⟩, le_rfl]
    · have hr := hl ⟨j.1, by omega⟩
      rw [svmLasso_constr_eval] at hr; simp only [j.2, ↓reduceDIte] at hr; exact hr
  · rw [(constrained_lasso_modeling_equiv Y (svmLassoA lam) 0 (svmLassoDelta δ_pen)
      (svmLassoCLin zBar y_lbl) svmLassoDLin (svmLassoMSocp M_svm)
      (svmLassoCSocp zBar y_lbl) 0).1 x]
    have hu_nn : ∀ i : Fin m, 0 ≤ svmProjU x i := fun i ↦ by
      have hj := (mem_feasibleSet_iff.mp hx).2 ⟨i.1, by omega⟩
      simp only [svmConstr_apply, i.2, ↓reduceDIte] at hj; linarith
    have hsum1 : ∑ r : Fin (n + m), (⟪svmLassoA lam r, x⟫_ℝ - (0 : Fin (n + m) → ℝ) r) ^ 2 =
        lam * ‖svmProjW x‖ ^ 2 := by
      simp only [Pi.zero_apply]; rw [Fin.sum_univ_add]
      have hright : ∑ i : Fin m, (⟪svmLassoA lam (Fin.natAdd n i), x⟫_ℝ - 0) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [svmLassoA]
      have hleft : ∑ l : Fin n, (⟪svmLassoA lam (Fin.castAdd m l), x⟫_ℝ - 0) ^ 2 =
          ∑ l : Fin n, lam * (svmProjW x l) ^ 2 := Finset.sum_congr rfl fun l _ ↦ by
        simp only [svmLassoA, show (Fin.castAdd m l).1 < n from l.2, ↓reduceDIte, sub_zero,
          inner_svmPack_left, real_inner_smul_left, inner_single_left, inner_zero_left, zero_mul,
          add_zero]
        change (Real.sqrt lam * svmProjW x l) ^ 2 = _; rw [mul_pow, Real.sq_sqrt hlam]
      rw [hleft, hright, add_zero, ← Finset.mul_sum, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    have hsum2 : ∑ r : Fin (n + m), |⟪svmLassoDelta δ_pen r, x⟫_ℝ| =
        (∑ l : Fin n, |svmProjW x l|) + δ_pen * ∑ i : Fin m, svmProjU x i := by
      rw [Fin.sum_univ_add]; congr 1
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [svmLassoDelta, show (Fin.castAdd m l).1 < n from l.2, ↓reduceDIte,
          inner_svmPack_left, inner_single_left, inner_zero_left, zero_mul, add_zero]; rfl
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hnot : ¬ ((Fin.natAdd n i).1 < n) := by simp [Fin.natAdd]
        have hsub : (Fin.natAdd n i).1 - n = i.1 := by simp [Fin.natAdd]
        simp only [svmLassoDelta, hnot, ↓reduceDIte, inner_svmPack_left, inner_zero_left,
          zero_mul, zero_add, real_inner_smul_left, inner_single_left]
        rw [show (⟨(Fin.natAdd n i).1 - n, by omega⟩ : Fin m) = i from Fin.ext hsub,
          abs_of_nonneg (mul_nonneg hδ (hu_nn i))]
    rw [hsum1, hsum2, svmPackedObj_apply]; ring

/-! ### 3. End-to-End Multi-Element Mini-Batch Convergence Instantiation -/

/-- Uniform two-part partition `{{0, 1}, {2, 3}}` of `Fin 4` into disjoint pairs (`τ = 2`). -/
def pairPartition4 : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0, 1}, {2, 3}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro I hI J hJ hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hI hJ
    rcases hI with rfl | rfl <;> rcases hJ with rfl | rfl
    · exact (hne rfl).elim
    · decide
    · decide
    · exact (hne rfl).elim
  sup_parts := by decide
  bot_notMem := by decide

/-- Uniform partition mini-batch sampling measure over `{{0, 1}, {2, 3}}` on `Fin 4` (`τ = 2`). -/
noncomputable def pairSamplingMeasure4 : Measure (Finset (Fin 4)) :=
  partitionSamplingMeasure pairPartition4
local instance instIsProbabilityMeasurePairSamplingMeasure4 :
    IsProbabilityMeasure pairSamplingMeasure4 :=
  isProbabilityMeasure_partitionSamplingMeasure pairPartition4
private lemma pairPartition4_card : ∀ I ∈ pairPartition4.parts, I.card = 2 := by decide

/-- Bounded closed convex domain `Y = Metric.closedBall 0 2 ⊆ Vec 2`. -/
noncomputable def demoDomain : Set (Vec 2) := Metric.closedBall 0 2
/-- Four distinct least-squares measurement rows on `Vec 2`. -/
noncomputable def demoA : Fin 4 → Vec 2 :=
  ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
    EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1,
    EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1]
/-- Four coordinate `ℓ_1` penalty rows on `Vec 2`. -/
noncomputable def demoDelta : Fin 4 → Vec 2 :=
  ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
    EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
/-- Linear constraint normal vectors enforcing `x_0 ≥ 0` and `x_1 ≥ 0` on `Vec 2`. -/
noncomputable def demoCLin : Fin 2 → Vec 2 :=
  ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
/-- Second-order cone operators enforcing `‖x‖ ≤ 1` and `(1 / 2) * ‖x‖ ≤ 1` on `Vec 2`. -/
noncomputable def demoMSocp : Fin 2 → (Vec 2 →L[ℝ] Vec 2) :=
  ![ContinuousLinearMap.id ℝ (Vec 2), (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Vec 2)]
/-- Diminishing harmonic stepsize sequence `α_k = 1 / (4 * (k + 1))`. -/
noncomputable def demoStepsize (k : ℕ) : ℝ := 1 / (4 * ((k : ℝ) + 1))
/-- Infeasible starting point `x_0 = (-1, 0) ∈ demoDomain \ X`. -/
noncomputable def demoInit : Vec 2 := EuclideanSpace.single 0 (-1)

private lemma vec2_norm_sq_eq (x : Vec 2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma demo_feasibleSet_eq :
    feasibleSet demoDomain (lassoConstr demoCLin 0 demoMSocp 0 (fun _ ↦ 1)) =
      {x : Vec 2 | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ ‖x‖ ≤ 1} := by
  have heq := (constrained_lasso_modeling_equiv demoDomain demoA 0 demoDelta
    demoCLin 0 demoMSocp 0 (fun _ ↦ 1)).2.1
  ext x; rw [heq x, Set.mem_ofPred_eq]
  have hc0 : ⟪demoCLin 0, x⟫_ℝ + (0 : Fin 2 → ℝ) 0 = x 0 := by simp [demoCLin, inner_single_left]
  have hc1 : ⟪demoCLin 1, x⟫_ℝ + (0 : Fin 2 → ℝ) 1 = x 1 := by simp [demoCLin, inner_single_left]
  have hs0 : ‖demoMSocp 0 x‖ = ‖x‖ ∧ ⟪(0 : Fin 2 → Vec 2) 0, x⟫_ℝ + 1 = 1 := by simp [demoMSocp]
  have hs1 : ‖demoMSocp 1 x‖ = (1 / 2) * ‖x‖ ∧ ⟪(0 : Fin 2 → Vec 2) 1, x⟫_ℝ + 1 = 1 := by
    simp [demoMSocp, norm_smul]
  refine ⟨fun ⟨_, hlin, hsocp⟩ ↦ ⟨hc0 ▸ hlin 0, hc1 ▸ hlin 1, hs0.1 ▸ hs0.2 ▸ hsocp 0⟩,
    fun ⟨hx0, hx1, hnorm⟩ ↦ ⟨?_, Fin.forall_fin_two.mpr ⟨hc0.symm ▸ hx0, hc1.symm ▸ hx1⟩,
      Fin.forall_fin_two.mpr ⟨by rw [hs0.1, hs0.2]; exact hnorm,
        by rw [hs1.1, hs1.2]; linarith [norm_nonneg x]⟩⟩⟩
  change x ∈ Metric.closedBall 0 2; rw [Metric.mem_closedBall, dist_zero_right]; linarith

private lemma demo_holderian_growth :
    HasHolderianGrowth demoDomain (lassoConstr demoCLin 0 demoMSocp 0 (fun _ ↦ 1)) 9 1 := by
  set h := lassoConstr demoCLin 0 demoMSocp 0 (fun _ ↦ 1)
  rw [hasHolderianGrowth_def]; refine ⟨by norm_num, le_rfl, fun y _ ↦ ?_⟩
  let yplus : Vec 2 :=
    EuclideanSpace.single 0 (max 0 (y 0)) + EuclideanSpace.single 1 (max 0 (y 1))
  have hyp0 : yplus 0 = max 0 (y 0) := by simp [yplus]
  have hyp1 : yplus 1 = max 0 (y 1) := by simp [yplus]
  have hyplus0 : 0 ≤ yplus 0 := hyp0 ▸ le_max_left 0 _
  have hyplus1 : 0 ≤ yplus 1 := hyp1 ▸ le_max_left 0 _
  have hmax_sq : ∀ r : ℝ, (max 0 r) ^ 2 ≤ r ^ 2 := fun r ↦ by
    rcases le_or_gt r 0 with hr | hr; · rw [max_eq_left hr]; nlinarith [sq_nonneg r]
    · rw [max_eq_right hr.le]
  have hyplus_norm_le : ‖yplus‖ ≤ ‖y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), vec2_norm_sq_eq, vec2_norm_sq_eq, hyp0, hyp1]
    linarith [hmax_sq (y 0), hmax_sq (y 1)]
  let w : Vec 2 := if ‖yplus‖ ≤ 1 then yplus else ‖yplus‖⁻¹ • yplus
  have hwX : w ∈ feasibleSet demoDomain h := by
    rw [demo_feasibleSet_eq, Set.mem_ofPred_eq]; by_cases hn : ‖yplus‖ ≤ 1
    · rw [show w = yplus from ite_eq_left_iff.mpr fun hc ↦ (hc hn).elim]
      exact ⟨hyplus0, hyplus1, hn⟩
    · push Not at hn
      rw [show w = ‖yplus‖⁻¹ • yplus from ite_eq_right_iff.mpr fun hc ↦ (hn.not_ge hc).elim,
        PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (by positivity)]
      exact ⟨mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hyplus0,
        mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hyplus1, le_rfl⟩
  set M := max 0 (maxConstr h y)
  have hh0 : -(y 0) ≤ M := (show h 0 y = -(y 0) by simp [h, demoCLin, inner_single_left]) ▸
    ((le_maxConstr h y 0).trans (le_max_right 0 _))
  have hh1 : -(y 1) ≤ M := (show h 1 y = -(y 1) by simp [h, demoCLin, inner_single_left]) ▸
    ((le_maxConstr h y 1).trans (le_max_right 0 _))
  have hh2 : ‖y‖ - 1 ≤ M := (show h 2 y = ‖y‖ - 1 by simp [h, demoMSocp]) ▸
    ((le_maxConstr h y 2).trans (le_max_right 0 _))
  have hneg_sq : ∀ r : ℝ, -r ≤ M → (r - max 0 r) ^ 2 ≤ M ^ 2 := fun r hrM ↦ by
    rcases le_or_gt r 0 with hr | hr
    · rw [max_eq_left hr, sub_zero]; nlinarith [le_max_left 0 (maxConstr h y)]
    · rw [max_eq_right hr.le, sub_self]; nlinarith [sq_nonneg M]
  have hd1 : ‖y - yplus‖ ≤ 2 * M := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by linarith [le_max_left 0 (maxConstr h y)]),
      vec2_norm_sq_eq, PiLp.sub_apply, PiLp.sub_apply, hyp0, hyp1]
    nlinarith [hneg_sq (y 0) hh0, hneg_sq (y 1) hh1]
  have hd2 : ‖yplus - w‖ ≤ M := by
    by_cases hn : ‖yplus‖ ≤ 1
    · rw [show w = yplus from ite_eq_left_iff.mpr fun hc ↦ (hc hn).elim, sub_self, norm_zero]
      exact le_max_left 0 _
    · push Not at hn
      have hw_eq : w = ‖yplus‖⁻¹ • yplus := ite_eq_right_iff.mpr fun hc ↦ (hn.not_ge hc).elim
      calc ‖yplus - w‖ = ‖(1 - ‖yplus‖⁻¹) • yplus‖ := by rw [hw_eq, sub_smul, one_smul]
        _ = ‖yplus‖ - 1 := by
            rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hn.le)),
              sub_mul, one_mul, inv_mul_cancel₀ (by positivity)]
        _ ≤ M := by linarith
  have hinf : Metric.infDist y (feasibleSet demoDomain h) ≤ 3 * M :=
    (Metric.infDist_le_dist_of_mem hwX).trans (by
      rw [dist_eq_norm, show y - w = (y - yplus) + (yplus - w) by abel]
      exact (norm_add_le _ _).trans (by linarith))
  rw [show (2 : ℝ) * 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  nlinarith [Metric.infDist_nonneg (x := y) (s := feasibleSet demoDomain h)]

/-- End-to-end unconditional convergence instantiation on `Vec 2` (`N = 4`, `m = 4`, `τ₁ = 2`,
`τ₂ = 2`, `β = 1`): verifies structural non-degeneracy, evaluates exact mini-batch reformulation
constants, and establishes expected optimality and feasibility bounds for all `k ≥ 1`. -/
theorem constrained_lasso_minibatch_convergence :
    let f := lassoSmoothComp demoA 0; let g := lassoL1Comp demoDelta
    let h := lassoConstr demoCLin 0 demoMSocp 0 (fun _ ↦ 1)
    let P₁ := pairSamplingMeasure4; let P₂ := pairSamplingMeasure4
    let zeta := objSamplingVec P₁; let xi := constrSamplingVec (m := 4)
    let B := lassoObjGradBound demoA 0 demoDelta 2; let B_h := lassoConstrBound demoCLin demoMSocp 0
    let μ := trajMeasure P₁ P₂; let X := feasibleSet demoDomain h
    let Xstar := optimalSet demoDomain f g h 0; let L_cal := stochGradL P₁ zeta 0
    let B_cal := stochGradB P₁ zeta B; let B_h_cal := stochConstrB B_h 1
    let c := stochHolderConst P₂ xi 9; let C := constrStepsizeConst 1 c B_h_cal
    (∀ I ∈ pairPartition4.parts, I.card = 2) ∧ (demoInit ∈ demoDomain ∧ demoInit ∉ X) ∧
    ((0 : Vec 2) ∈ X ∧ EuclideanSpace.single 0 (1 / 2) ∈ X) ∧ (Xstar = {0}) ∧
    (L_cal = 0 ∧ B_cal ^ 2 = 2 * B ^ 2 ∧ c = 18) ∧
    (∀ k : ℕ, 1 ≤ k →
      let S_k := convStepWeightSum L_cal demoStepsize k
      let E_v0 := ∫ ω, ‖sspV demoDomain f g h zeta xi demoStepsize 1 demoInit ω 0 -
          Optimization.metricProj Xstar
            (sspV demoDomain f g h zeta xi demoStepsize 1 demoInit ω 0)‖ ^ 2 ∂μ
      S_k = (∑ j ∈ Finset.Icc 1 k, 1 / (2 * ((j : ℝ) + 1))) ∧
      ∫ ω, objFun f g (convErgodicAvg L_cal demoStepsize
          (sspIter demoDomain f g h zeta xi demoStepsize 1 demoInit ω) k) ∂μ ≤
        (E_v0 + B_cal ^ 2 * ∑ t ∈ Finset.range k, (demoStepsize (t + 1)) ^ 2) / S_k ∧
      ∫ ω, (Metric.infDist (convErgodicAvg L_cal demoStepsize
          (sspIter demoDomain f g h zeta xi demoStepsize 1 demoInit ω) k) X) ^ 2 ∂μ ≤
        (1 / (C * S_k)) *
          (E_v0 + B_cal ^ 2 * ∑ t ∈ Finset.range k, (demoStepsize (t + 1)) ^ 2)) := by
  intro f g h P₁ P₂ zeta xi B B_h μ X Xstar L_cal B_cal B_h_cal c C
  have hmod := constrained_lasso_modeling_equiv demoDomain demoA 0 demoDelta
    demoCLin 0 demoMSocp 0 (fun _ ↦ 1)
  have hf := hmod.2.2.1; have hg := hmod.2.2.2.1; have hh := hmod.2.2.2.2.1
  have hbdd_h := hmod.2.2.2.2.2.1; have hbdd := hmod.2.2.2.2.2.2 Subset.rfl 0
  have hhold : HasHolderianGrowth demoDomain h 9 1 := demo_holderian_growth
  have hpart := partition_sampling_constants pairPartition4 pairPartition4 (by norm_num : 1 ≤ 2)
    (by norm_num : 1 ≤ 2) pairPartition4_card pairPartition4_card hf hg hh hbdd hbdd_h hhold
  have hx₀ : demoInit ∈ demoDomain := by
    change demoInit ∈ Metric.closedBall 0 2
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      vec2_norm_sq_eq]; simp [demoInit]
  have hx₀_notX : demoInit ∉ X := by
    dsimp only [X]; rw [demo_feasibleSet_eq, Set.mem_ofPred_eq]
    intro hx; have h0 := hx.1; simp [demoInit] at h0; linarith
  have h0_memX : (0 : Vec 2) ∈ X := by dsimp only [X]; rw [demo_feasibleSet_eq]; simp
  have hhalf_memX : EuclideanSpace.single (0 : Fin 2) (1 / 2) ∈ X := by
    dsimp only [X]; rw [demo_feasibleSet_eq, Set.mem_ofPred_eq]; refine ⟨by simp, by simp, ?_⟩
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, vec2_norm_sq_eq]; simp; norm_num
  have hF_lb : ∀ y : Vec 2, 0 ≤ objFun f g y := fun y ↦ by
    rw [objFun_apply]; refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    dsimp only [f, g]; rw [lassoSmoothComp_apply, lassoL1Comp_apply]; positivity
  have hXstar_eq : Xstar = {0} := by
    ext z; dsimp only [Xstar]; rw [mem_optimalSet_iff, isOptimalSol_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hFz, _⟩ ↦ ?_, fun hz ↦ ?_⟩
    · have hmul := hmod.1 z; change (4 : ℝ) * objFun f g z = _ at hmul; rw [hFz, mul_zero] at hmul
      have hsq_nn : 0 ≤ (1 / 2) * ∑ i : Fin 4, (⟪demoA i, z⟫_ℝ - (0 : Fin 4 → ℝ) i) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hl1_zero : ∑ i : Fin 4, |⟪demoDelta i, z⟫_ℝ| = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have hcoord : ∀ idx : Fin 4, |⟪demoDelta idx, z⟫_ℝ| = 0 := fun idx ↦
        le_antisymm ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ idx)).trans
          hl1_zero.le) (abs_nonneg _)
      have hz0 := hcoord 0; have hz1 := hcoord 1
      simp only [demoDelta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        inner_single_left, abs_eq_zero] at hz0 hz1
      ext l; fin_cases l <;> simp [hz0, hz1]
    · subst hz; exact ⟨h0_memX, by rw [objFun_apply]; simp [f, g], fun y _ ↦ hF_lb y⟩
  have hxStar : (0 : Vec 2) ∈ Xstar := by rw [hXstar_eq]; rfl
  have hL_zero : L_cal = 0 := by dsimp only [L_cal]; rw [stochGradL_def, mul_zero]
  have hp_inc : ∀ i : Fin 4, subsetInclusionProb P₁ i = (1 / 2 : ℝ) := fun i ↦ by
    have hp := subsetInclusionProb_partitionSamplingMeasure pairPartition4
      (by norm_num : 1 ≤ 2) pairPartition4_card i
    dsimp only [P₁, pairSamplingMeasure4]; rw [hp]; norm_num
  have hsq_fac : stochGradSqFactor P₁ zeta = 2 := by
    rw [stochGradSqFactor_def, integral_sum_sq_objSamplingVec (fun i ↦ by rw [hp_inc i]; norm_num)]
    simp only [hp_inc, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
  have hB_sq : B_cal ^ 2 = 2 * B ^ 2 := by
    dsimp only [B_cal]; rw [stochGradB_def, mul_pow, hsq_fac, Real.sq_sqrt (by norm_num)]
  have hc_eq : c = 18 := by
    dsimp only [c]; rw [stochHolderConst_def]
    have hfun : (fun j : Fin 4 ↦ ∫ J, (xi J j) ^ 2 ∂P₂) = fun _ ↦ (1 / 2 : ℝ) := by
      ext j; rw [show (fun J ↦ (xi J j) ^ 2) = fun J ↦ xi J j from
        funext fun J ↦ constrSamplingVec_sq J j, integral_constrSamplingVec P₂ j, hp_inc j]
    rw [hfun, ciInf_const]; norm_num
  have hα_pos : ∀ t : ℕ, 0 < demoStepsize t := fun t ↦ by rw [demoStepsize]; positivity
  have hα_anti : Antitone demoStepsize := fun s t hst ↦ by
    rw [demoStepsize, demoStepsize]; exact one_div_le_one_div_of_le (by positivity)
      (by linarith [show (s : ℝ) ≤ (t : ℝ) from Nat.cast_le.mpr hst])
  have hα₀ : 0 < demoStepsize 0 ∧ demoStepsize 0 ≤ convStepWeight L_cal demoStepsize 0 ∧
      convStepWeight L_cal demoStepsize 0 < 1 := by
    rw [convStepWeight_def, hL_zero]
    norm_num [demoStepsize]
  refine ⟨pairPartition4_card, ⟨hx₀, hx₀_notX⟩, ⟨h0_memX, hhalf_memX⟩, hXstar_eq,
    ⟨hL_zero, hB_sq, hc_eq⟩, fun k hk ↦ ?_⟩
  intro S_k E_v0
  have hSk_eq : S_k = ∑ j ∈ Finset.Icc 1 k, 1 / (2 * ((j : ℝ) + 1)) := by
    dsimp only [S_k]; rw [convStepWeightSum_def, hL_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [convStepWeight_def, demoStepsize]; field_simp; ring
  have hopt := nonstrong_convex_convergence P₁ P₂ Metric.isClosed_closedBall
    (convex_closedBall 0 2) hf hg hh hbdd hbdd_h hhold hpart.1 hpart.2.1 hα_anti hα_pos hα₀
    zero_lt_one (by norm_num : (1 : ℝ) < 2) hx₀ hxStar hk
  dsimp only at hopt; simp only [sub_zero] at hopt
  have hfeas := (nonstrong_convex_feasibility_convergence P₁ P₂ Metric.isClosed_closedBall
    (convex_closedBall 0 2) hf hg hh hbdd hbdd_h hhold (fun y _ ↦ hF_lb y) hpart.1 hpart.2.1
    hα_anti hα_pos hα₀ zero_lt_one (by norm_num : (1 : ℝ) < 2) hx₀ hxStar hk).1
  simp only [show ∀ r : ℝ, r ^ ((1 : ℝ) / 1) = r from fun _ ↦ by norm_num] at hfeas
  exact ⟨hSk_eq, hopt, hfeas⟩

end

end Papers.arxiv_2401_10616
