module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Amrein, "Residual growth control for
   general maps and an approximate inverse function result", arXiv:2412.05324,
   https://arxiv.org/abs/2412.05324v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario Amrein, "Residual growth control for
general maps and an approximate inverse function result", arXiv:2412.05324 (v1),
https://arxiv.org/abs/2412.05324v1 (Archiv der Mathematik, 2024,
https://doi.org/10.1007/s00013-024-02035-4). Original paper copyright (c) 2024 Mario Amrein,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2412_05324/README.md.
-/

public import Papers.arxiv_2412_05324.OdeMotivation

import Papers.arxiv_2412_05324.BanachCore

/-!
# Sharpness Witnesses and Statement Discrepancies for Residual Growth Control

This module formalizes concrete one-dimensional Euclidean examples on `EuclideanSpace ℝ (Fin 1)`
documenting the hypothesis adjustments needed for three statements in Mario Amrein, *Residual
growth control for general maps and an approximate inverse function result*
(arXiv:2412.05324v1, Section 2 and Subsection 2.1), under standard Lean axioms.

1. **Sign convention in the one-sided approximate inverse function results**
   (`\label{theo:invers_finite}` and `\label{theo:inverse_infinite}`):
   On $E_1 = \mathbb{R}^1$ with radius $r = 1$, the continuous piecewise-linear map
   $\Psi(x) = -|x_0|\,e_0$ (`Papers.arxiv_2412_05324.negNormMap`) satisfies $\Psi(0) = 0$, the
   constant
   operator family $\mathcal{A}(x) = -\mathrm{Id}_{E_1}$ (`Papers.arxiv_2412_05324.negIdOp`) is
   continuous
   with $\kappa = \sup_{x \in B_1(0)} \|\mathcal{A}(x) + \mathrm{Id}_{E_1}\| = 0$, and for the
   target $g = e_0$ (`Papers.arxiv_2412_05324.unitTarget`) every $x \in b_1(0)$ admits a direction
   $h \in B_1(0)$ along which the right-hand directional derivative equals $\mathcal{A}(x)g = -e_0$.
   Nevertheless, $\|\Psi(u) - g\| = |u_0| + 1 \ge 1 > 0 = \kappa \|g\|$ for all $u \in E_1$.
   Replacing $\mathcal{A}(x)g$ by $-\mathcal{A}(x)g$, replacing $\mathcal{A}(x) + \mathrm{Id}$ by
   $\mathcal{A}(x) - \mathrm{Id}$ (which gives $\kappa_- = 2$), or assuming a two-sided directional
   derivative restores the conclusion.

2. **Local versus global contraction constant in iterated residual control**:
   On $E_1 = \mathbb{R}^1$ with fixed radius $r = 2$, the smooth map
   $\mathcal{F}(x) = (1 + \mathrm{e}^{-x_0})\,e_0$ (`Papers.arxiv_2412_05324.shiftedExpMap`) and
   smooth
   operator family $\mathcal{A}(x) = -(2 / (\mathrm{e}^{x_0} + \mathrm{e}^2))\,\mathrm{Id}_{E_1}$
   (`Papers.arxiv_2412_05324.decayPrecondOp`) satisfy all assumptions of `\label{theo:02}` at
   every
   basepoint $x_0 \in E_1$. At $u_0 = 0$, the local constant on $B_2(0)$ is
   $\kappa_0 = 1 - \mathrm{e}^{-2} < 1$ with $\|\mathcal{F}(0)\| = 2$, whereas
   $\|\mathcal{F}(u)\| = 1 + \mathrm{e}^{-u_0} > 1$ for every $u \in E_1$, so for sufficiently
   large $i \in \mathbb{N}$ no $u_i \in E_1$ satisfies
   $\|\mathcal{F}(u_i)\| \le \kappa_0^i \|\mathcal{F}(0)\|$.
   Moreover, on all of $E_1$, $\sup_{x \in E_1} \|\mathcal{A}(x) + \mathrm{Id}_{E_1}\| = 1$ while
   $\|\mathcal{A}(x) + \mathrm{Id}_{E_1}\| < 1$ pointwise, showing both why iterated bounds require
   a uniform bound across shifted balls and why global constants on $\mathbb{R}^n$ take a supremum
   rather than an attained maximum.

## Main declarations

- **Approximate inverse sign-flip witness**:
  - `Papers.arxiv_2412_05324.unitTarget`, `Papers.arxiv_2412_05324.unitTarget_def`,
  `Papers.arxiv_2412_05324.unitTarget_apply`,
    `Papers.arxiv_2412_05324.norm_unitTarget`,
    `Papers.arxiv_2412_05324.eq_apply_zero_smul_unitTarget`,
    `Papers.arxiv_2412_05324.norm_euclidean_fin_one`.
  - `Papers.arxiv_2412_05324.negNormMap`, `Papers.arxiv_2412_05324.negNormMap_def`,
  `Papers.arxiv_2412_05324.negNormMap_zero`,
    `Papers.arxiv_2412_05324.negNormMap_apply`, `Papers.arxiv_2412_05324.norm_negNormMap`,
    `Papers.arxiv_2412_05324.continuous_negNormMap`.
  - `Papers.arxiv_2412_05324.negIdOp`, `Papers.arxiv_2412_05324.negIdOp_def`,
  `Papers.arxiv_2412_05324.negIdOp_apply`,
    `Papers.arxiv_2412_05324.continuous_negIdOp`,
    `Papers.arxiv_2412_05324.residualDeviationSup_negIdOp`.
  - `Papers.arxiv_2412_05324.exists_closedBall_slope_negNormMap`,
    `Papers.arxiv_2412_05324.norm_negNormMap_sub_unitTarget`,
    `Papers.arxiv_2412_05324.one_le_norm_negNormMap_sub_unitTarget`,
    `Papers.arxiv_2412_05324.not_exists_closedBall_norm_negNormMap_sub_le`,
    `Papers.arxiv_2412_05324.counterexample_approx_inverse_unnegated_slope`,
    `Papers.arxiv_2412_05324.counterexample_banach_approx_inverse_unnegated_slope`,
    `Papers.arxiv_2412_05324.exists_approx_inverse_sub_id_negNormMap`.
- **Iterated local-versus-global deviation constant witness**:
  - `Papers.arxiv_2412_05324.shiftedExpMap`, `Papers.arxiv_2412_05324.shiftedExpMap_def`,
    `Papers.arxiv_2412_05324.shiftedExpMap_apply`, `Papers.arxiv_2412_05324.shiftedExpMap_zero`,
    `Papers.arxiv_2412_05324.norm_shiftedExpMap`,
    `Papers.arxiv_2412_05324.norm_shiftedExpMap_zero`,
    `Papers.arxiv_2412_05324.one_lt_norm_shiftedExpMap`,
    `Papers.arxiv_2412_05324.continuous_shiftedExpMap`.
  - `Papers.arxiv_2412_05324.decayPrecondOp`, `Papers.arxiv_2412_05324.decayPrecondOp_def`,
    `Papers.arxiv_2412_05324.decayPrecondOp_apply`,
    `Papers.arxiv_2412_05324.continuous_decayPrecondOp`,
    `Papers.arxiv_2412_05324.norm_decayPrecondOp_add_id`,
    `Papers.arxiv_2412_05324.norm_decayPrecondOp_add_id_lt_one`.
  - `Papers.arxiv_2412_05324.exists_closedBall_slope_shiftedExpMap`,
    `Papers.arxiv_2412_05324.residualDeviationSup_decayPrecondOp_closedBall_two`,
    `Papers.arxiv_2412_05324.residualDeviationSup_decayPrecondOp_closedBall_two_lt_one`,
    `Papers.arxiv_2412_05324.exists_pow_not_exists_norm_shiftedExpMap_le`,
    `Papers.arxiv_2412_05324.residualDeviationSup_decayPrecondOp_univ`,
    `Papers.arxiv_2412_05324.not_isGreatest_norm_decayPrecondOp_add_id_univ`,
    `Papers.arxiv_2412_05324.counterexample_iterated_local_kappa`.

## Source correspondence

References to arXiv:2412.05324v1:
- Section 2 and Subsection 2.1:
  `Papers.arxiv_2412_05324.negNormMap`, `Papers.arxiv_2412_05324.negIdOp`,
  `Papers.arxiv_2412_05324.unitTarget`,
  `Papers.arxiv_2412_05324.counterexample_approx_inverse_unnegated_slope`,
  `Papers.arxiv_2412_05324.counterexample_banach_approx_inverse_unnegated_slope`,
  `Papers.arxiv_2412_05324.exists_approx_inverse_sub_id_negNormMap`.
- Section 2 (`\label{theo:02}`, and the global path corollary on $\mathbb{R}^n$):
  `Papers.arxiv_2412_05324.shiftedExpMap`, `Papers.arxiv_2412_05324.decayPrecondOp`,
  `Papers.arxiv_2412_05324.counterexample_iterated_local_kappa`,
  `Papers.arxiv_2412_05324.residualDeviationSup_decayPrecondOp_univ`,
  `Papers.arxiv_2412_05324.not_isGreatest_norm_decayPrecondOp_add_id_univ`.

## Formalization Notes

- In `\label{theo:invers_finite}` and `\label{theo:inverse_infinite}` (arXiv:2412.05324v1), setting
  $\mathcal{F}(x) = \Psi(x) - g$ with $\Psi(0) = 0$ yields $\mathcal{F}(0) = -g$, so the one-sided
  directional-derivative condition $\lim_{t \searrow 0} (\mathcal{F}(x + th) - \mathcal{F}(x))/t =
  \mathcal{A}(x)\mathcal{F}(0)$ from `\label{theo:02}` / `\label{theo:04}` translates to
  $-\mathcal{A}(x)g$ rather than $\mathcal{A}(x)g$ when
  $\kappa = \sup \|\mathcal{A}(x) + \mathrm{Id}\|$.
  `Papers.arxiv_2412_05324.counterexample_approx_inverse_unnegated_slope` exhibits $\Psi(x) =
  -|x_0|\,e_0$,
  $\mathcal{A}(x) = -\mathrm{Id}$, $g = e_0$, and $r = 1$ satisfying all stated assumptions while
  $\|\Psi(u) - g\| \ge 1 > 0 = \kappa \|g\|$ on $\mathbb{R}^1$.
- In `\label{cor:02}` (arXiv:2412.05324v1), applying `\label{theo:02}` inductively at
  $x_0 = u_{i-1}$ produces the ball-dependent constant
  $\kappa(u_{i-1}) = \max_{x \in B_r(u_{i-1})} \|\mathcal{A}(x) + \mathrm{Id}\|$,
  which need not be bounded by the initial constant $\kappa(u_0)$ on $B_r(u_0)$.
  `Papers.arxiv_2412_05324.counterexample_iterated_local_kappa` exhibits smooth maps on
  $\mathbb{R}^1$ with
  $r = 2$ satisfying `\label{theo:02}` at every $x_0 \in \mathbb{R}^1$ for which
  $\kappa(0) = 1 - \mathrm{e}^{-2} < 1$ while $\inf_{u \in \mathbb{R}^1} \|\mathcal{F}(u)\| = 1$
  and $\sup_{x \in \mathbb{R}^1} \|\mathcal{A}(x) + \mathrm{Id}\| = 1$ (unattained on
  $\mathbb{R}^1$).
-/

public section

namespace Papers.arxiv_2412_05324

/-! ### Standard unit vector on `EuclideanSpace ℝ (Fin 1)` and sign-flip witness -/

section SignFlipCounterexample

/-- The standard unit basis vector $e_0$ in one-dimensional Euclidean space
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def unitTarget : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- Explicit formula for `unitTarget`. -/
theorem unitTarget_def :
    unitTarget = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem unitTarget_apply (i : Fin 1) : unitTarget i = 1 := by
  rw [Subsingleton.elim i 0, unitTarget_def]
  simp

@[simp, grind =]
theorem norm_unitTarget : ‖unitTarget‖ = 1 := by
  rw [unitTarget_def, PiLp.norm_single, norm_one]

/-- Every vector $x$ in `EuclideanSpace ℝ (Fin 1)` equals $(x_0)\,e_0$. -/
theorem eq_apply_zero_smul_unitTarget (x : EuclideanSpace ℝ (Fin 1)) :
    x = (x 0) • unitTarget := by
  ext i
  rw [Subsingleton.elim i 0]
  simp

/-- On `EuclideanSpace ℝ (Fin 1)`, the Euclidean $L^2$ norm of $x$ coincides with $|x_0|$. -/
theorem norm_euclidean_fin_one (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |x 0| := by
  conv_lhs => rw [eq_apply_zero_smul_unitTarget x]
  rw [norm_smul, norm_unitTarget, mul_one, Real.norm_eq_abs]

/-- The continuous piecewise-linear map $\Psi(x) = -\|x\|\,e_0 = -|x_0|\,e_0$ on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def negNormMap (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  -‖x‖ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- Explicit formula for `negNormMap`. -/
theorem negNormMap_def (x : EuclideanSpace ℝ (Fin 1)) :
    negNormMap x = -‖x‖ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem negNormMap_zero : negNormMap 0 = 0 := by
  simp [negNormMap_def]

@[simp, grind =]
theorem negNormMap_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    negNormMap x i = -|x 0| := by
  rw [negNormMap_def, ← unitTarget_def, PiLp.smul_apply, unitTarget_apply,
    smul_eq_mul, mul_one, norm_euclidean_fin_one]

@[simp, grind =]
theorem norm_negNormMap (x : EuclideanSpace ℝ (Fin 1)) :
    ‖negNormMap x‖ = ‖x‖ := by
  rw [negNormMap_def, ← unitTarget_def, norm_smul, norm_unitTarget, mul_one, norm_neg,
    Real.norm_of_nonneg (norm_nonneg x)]

/-- The map `negNormMap` is continuous on `EuclideanSpace ℝ (Fin 1)`. -/
theorem continuous_negNormMap : Continuous negNormMap := by
  unfold negNormMap
  exact continuous_norm.neg.smul continuous_const

/-- The constant operator family $\mathcal{A}(x) = -\mathrm{Id}$ on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def negIdOp :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))

/-- Explicit formula for `negIdOp`. -/
theorem negIdOp_def (x : EuclideanSpace ℝ (Fin 1)) :
    negIdOp x = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rfl

@[simp, grind =]
theorem negIdOp_apply (x v : EuclideanSpace ℝ (Fin 1)) :
    negIdOp x v = -v := by
  rw [negIdOp_def, neg_apply, ContinuousLinearMap.id_apply]

/-- The constant operator family `negIdOp` is continuous on `EuclideanSpace ℝ (Fin 1)`. -/
theorem continuous_negIdOp : Continuous negIdOp :=
  continuous_const

@[simp, grind =]
theorem residualDeviationSup_negIdOp (U : Set (EuclideanSpace ℝ (Fin 1))) :
    residualDeviationSup negIdOp U = 0 := by
  rw [show negIdOp = fun _ ↦ -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) from
    funext negIdOp_def]
  exact residualDeviationSup_neg_id U

/-- At every point $x$ of `EuclideanSpace ℝ (Fin 1)`, choosing $h = e_0$ when $x_0 \ge 0$ and
$h = -e_0$ when $x_0 < 0$ yields a direction in the closed unit ball along which the right-hand
directional derivative of `negNormMap` equals `negIdOp x unitTarget = -unitTarget`. -/
theorem exists_closedBall_slope_negNormMap (x : EuclideanSpace ℝ (Fin 1)) :
    ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      Filter.Tendsto
        (fun t : ℝ ↦ t⁻¹ • (negNormMap (x + t • h) - negNormMap x))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (negIdOp x unitTarget)) := by
  rcases le_or_gt 0 (x 0) with hx | hx
  · refine ⟨unitTarget, ?_, ?_⟩
    · simp [Metric.mem_closedBall, dist_zero_right]
    · refine tendsto_const_nhds.congr' ?_
      refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_
      ext i
      have hxt : 0 ≤ x 0 + t := by linarith
      simp only [negIdOp_apply, PiLp.neg_apply, unitTarget_apply, PiLp.smul_apply, PiLp.sub_apply,
        negNormMap_apply, PiLp.add_apply, smul_eq_mul, mul_one, abs_of_nonneg hx,
        abs_of_nonneg hxt]
      have hdiff : -(x 0 + t) - -x 0 = -t := by ring
      rw [hdiff, mul_neg, inv_mul_cancel₀ ht.ne']
  · refine ⟨-unitTarget, ?_, ?_⟩
    · simp [Metric.mem_closedBall, dist_zero_right]
    · refine tendsto_const_nhds.congr' ?_
      refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_
      ext i
      have hxt : x 0 - t < 0 := by linarith
      have hcoord : (x + t • -unitTarget) 0 = x 0 - t := by
        simp [sub_eq_add_neg]
      simp only [negIdOp_apply, PiLp.neg_apply, unitTarget_apply, PiLp.smul_apply, PiLp.sub_apply,
        negNormMap_apply, hcoord, smul_eq_mul, abs_of_neg hx, abs_of_neg hxt, neg_neg]
      have hdiff : x 0 - t - x 0 = -t := by ring
      rw [hdiff, mul_neg, inv_mul_cancel₀ ht.ne']

@[simp, grind =]
theorem norm_negNormMap_sub_unitTarget (u : EuclideanSpace ℝ (Fin 1)) :
    ‖negNormMap u - unitTarget‖ = ‖u‖ + 1 := by
  rw [norm_euclidean_fin_one (negNormMap u - unitTarget), norm_euclidean_fin_one u]
  simp only [PiLp.sub_apply, negNormMap_apply, unitTarget_apply]
  have hneg : -|u 0| - 1 = -(|u 0| + 1) := by ring
  have hpos : 0 ≤ |u 0| + 1 := by positivity
  rw [hneg, abs_neg, abs_of_nonneg hpos]

/-- For every $u \in \mathbb{R}^1$, the distance from $\Psi(u) = -|u_0|\,e_0$ to $g = e_0$ is at
least $1$. -/
theorem one_le_norm_negNormMap_sub_unitTarget (u : EuclideanSpace ℝ (Fin 1)) :
    1 ≤ ‖negNormMap u - unitTarget‖ := by
  rw [norm_negNormMap_sub_unitTarget]
  linarith [norm_nonneg u]

/-- No vector $u$ in the closed unit ball of `EuclideanSpace ℝ (Fin 1)` satisfies the unnegated
approximate-inverse inequality
$\|\Psi(u) - g\| \le \kappa \|g\|$ for $\Psi = \text{negNormMap}$, $\mathcal{A} = \text{negIdOp}$,
and $g = \text{unitTarget}$. -/
theorem not_exists_closedBall_norm_negNormMap_sub_le :
    ¬ ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ‖negNormMap u - unitTarget‖ ≤
        residualDeviationSup negIdOp (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) *
          ‖unitTarget‖ := by
  rintro ⟨u, -, hu⟩
  rw [residualDeviationSup_negIdOp, norm_unitTarget, zero_mul] at hu
  linarith [one_le_norm_negNormMap_sub_unitTarget u]

/-- Counterexample showing that in the one-sided directional-derivative approximate inverse
setting on `EuclideanSpace ℝ (Fin 1)` with radius $r = 1$, `negNormMap`, `negIdOp`, and
`unitTarget` satisfy continuity, $\Psi(0) = 0$, the right-hand directional-derivative identity
$\lim_{t \searrow 0} (\Psi(x + th) - \Psi(x))/t = \mathcal{A}(x)g$ on the open unit ball with
directions in the closed unit ball, and
$\kappa = \sup_{x \in B_1(0)} \|\mathcal{A}(x) + \mathrm{Id}\| = 0$,
while $\|\Psi(u) - g\| \ge 1 > 0 = \kappa \|g\|$ for every $u$. -/
theorem counterexample_approx_inverse_unnegated_slope :
    (Continuous negNormMap ∧ negNormMap 0 = 0) ∧
    (Continuous negIdOp ∧
      ContinuousOn negIdOp (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        Filter.Tendsto
          (fun t : ℝ ↦ t⁻¹ • (negNormMap (x + t • h) - negNormMap x))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (negIdOp x unitTarget))) ∧
    (residualDeviationSup negIdOp
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 0 ∧
      ‖unitTarget‖ = 1) ∧
    ((∀ u : EuclideanSpace ℝ (Fin 1), 1 ≤ ‖negNormMap u - unitTarget‖) ∧
      ¬ ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ‖negNormMap u - unitTarget‖ ≤
          residualDeviationSup negIdOp
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) * ‖unitTarget‖) :=
  ⟨⟨continuous_negNormMap, negNormMap_zero⟩,
    ⟨continuous_negIdOp, continuous_negIdOp.continuousOn⟩,
    fun x _ ↦ exists_closedBall_slope_negNormMap x,
    ⟨residualDeviationSup_negIdOp _, norm_unitTarget⟩,
    ⟨one_le_norm_negNormMap_sub_unitTarget, not_exists_closedBall_norm_negNormMap_sub_le⟩⟩

/-- Specialization of `negNormMap`, `negIdOp`, and `unitTarget` to the compact-embedding
formulation with $X = \widetilde{X} = Y = \mathbb{R}^1$ and $j = \mathrm{Id}$: all compactness,
pullback-continuity, boundedness, and unnegated right-hand directional-derivative assumptions hold
on the unit ball while no $u \in B_1(0)$ satisfies $\|\Psi(u) - g\| \le \kappa \|g\|$. -/
theorem counterexample_banach_approx_inverse_unnegated_slope :
    let j := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    Function.Injective j ∧
    IsCompact (j '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
    negNormMap 0 = 0 ∧
    (∀ ⦃x : EuclideanSpace ℝ (Fin 1)⦄,
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 →
        Filter.Tendsto negNormMap
          (Filter.comap j (nhds (j x)) ⊓
            Filter.principal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))
          (nhds (negNormMap x))) ∧
    (∀ ⦃x : EuclideanSpace ℝ (Fin 1)⦄,
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 →
        Filter.Tendsto negIdOp
          (Filter.comap j (nhds (j x)) ⊓
            Filter.principal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))
          (nhds (negIdOp x))) ∧
    BddAbove
      ((fun x ↦ ‖negIdOp x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        Filter.Tendsto
          (fun t : ℝ ↦ t⁻¹ • (negNormMap (x + t • h) - negNormMap x))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (negIdOp x unitTarget))) ∧
    residualDeviationSup negIdOp (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 0 ∧
    ¬ ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ‖negNormMap u - unitTarget‖ ≤
        residualDeviationSup negIdOp
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) * ‖unitTarget‖ := by
  intro j
  have hcomp : IsCompact (j '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).image j.continuous
  have hΨ : ∀ ⦃x : EuclideanSpace ℝ (Fin 1)⦄,
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 →
        Filter.Tendsto negNormMap
          (Filter.comap j (nhds (j x)) ⊓
            Filter.principal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))
          (nhds (negNormMap x)) :=
    tendsto_comap_closedBall_of_continuousOn_image continuous_negNormMap.continuousOn
      (fun _ _ ↦ rfl)
  have hA : ∀ ⦃x : EuclideanSpace ℝ (Fin 1)⦄,
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 →
        Filter.Tendsto negIdOp
          (Filter.comap j (nhds (j x)) ⊓
            Filter.principal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))
          (nhds (negIdOp x)) :=
    tendsto_comap_closedBall_of_continuousOn_image continuous_negIdOp.continuousOn
      (fun _ _ ↦ rfl)
  refine ⟨Function.injective_id, hcomp, negNormMap_zero, hΨ, hA,
    bddAbove_norm_add_id_on_closedBall hcomp 0 zero_lt_one hA,
    fun x _ ↦ exists_closedBall_slope_negNormMap x,
    residualDeviationSup_negIdOp _,
    not_exists_closedBall_norm_negNormMap_sub_le⟩

/-- Contrast with the repaired subtracted-identity bound: on the same triple
`(negNormMap, negIdOp, unitTarget)`, replacing $\|\mathcal{A}(x) + \mathrm{Id}\|$ by
$\|\mathcal{A}(x) - \mathrm{Id}\|$ yields supremum $2$ and guarantees a point $u \in B_1(0)$
with $\|\Psi(u) - g\| \le 2 \|g\|$. -/
theorem exists_approx_inverse_sub_id_negNormMap :
    sSup ((fun x ↦ ‖negIdOp x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 ∧
    ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ‖negNormMap u - unitTarget‖ ≤
        sSup ((fun x ↦ ‖negIdOp x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖) ''
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) *
          ‖unitTarget‖ := by
  let j := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  have hnorm : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ‖negIdOp x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖) = fun _ ↦ (2 : ℝ) := by
    ext x
    have hop : negIdOp x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) =
        (-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [sub_apply, negIdOp_apply, ContinuousLinearMap.id_apply, smul_apply]
      module
    rw [hop, norm_smul, ContinuousLinearMap.norm_id, mul_one]
    norm_num
  have hsSup : sSup ((fun x ↦
      ‖negIdOp x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
    have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty :=
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    rw [hnorm, hne.image_const, csSup_singleton]
  have hbdd : BddAbove ((fun x ↦
      ‖negIdOp x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
    rw [hnorm]
    exact ⟨2, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  have hcomp : IsCompact (j '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).image j.continuous
  have hΨ := tendsto_comap_closedBall_of_continuousOn_image (j := j)
    continuous_negNormMap.continuousOn (x₀ := 0) (r := 1) (fun _ _ ↦ rfl)
  exact ⟨hsSup, exists_approx_inverse_of_sub_id zero_lt_one Function.injective_id hcomp
    negNormMap_zero hΨ hbdd fun x _ ↦ exists_closedBall_slope_negNormMap x⟩

end SignFlipCounterexample

/-! ### Local versus global deviation constant in iterated residual control -/

section IteratedLocalKappaCounterexample

/-- The smooth strictly-greater-than-one map $\mathcal{F}(x) = (1 + \mathrm{e}^{-x_0})\,e_0$ on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def shiftedExpMap (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (1 + Real.exp (-x 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- Explicit formula for `shiftedExpMap`. -/
theorem shiftedExpMap_def (x : EuclideanSpace ℝ (Fin 1)) :
    shiftedExpMap x = (1 + Real.exp (-x 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem shiftedExpMap_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    shiftedExpMap x i = 1 + Real.exp (-x 0) := by
  rw [shiftedExpMap_def, ← unitTarget_def, PiLp.smul_apply, unitTarget_apply, smul_eq_mul, mul_one]

/-- Evaluation of `shiftedExpMap` at the origin: $\mathcal{F}(0) = 2\,e_0$. -/
theorem shiftedExpMap_zero : shiftedExpMap 0 = (2 : ℝ) • unitTarget := by
  ext i
  simp [one_add_one_eq_two]

@[simp, grind =]
theorem norm_shiftedExpMap (x : EuclideanSpace ℝ (Fin 1)) :
    ‖shiftedExpMap x‖ = 1 + Real.exp (-x 0) := by
  have hpos : 0 ≤ 1 + Real.exp (-x 0) := by positivity
  rw [shiftedExpMap_def, ← unitTarget_def, norm_smul, norm_unitTarget, mul_one,
    Real.norm_of_nonneg hpos]

/-- At $u_0 = 0$, the initial residual norm of `shiftedExpMap` equals $2$. -/
theorem norm_shiftedExpMap_zero : ‖shiftedExpMap 0‖ = 2 := by
  simp [one_add_one_eq_two]

/-- For every $u$ in `EuclideanSpace ℝ (Fin 1)`, the residual norm $\|\mathcal{F}(u)\|$ of
`shiftedExpMap` is strictly greater than $1$. -/
theorem one_lt_norm_shiftedExpMap (u : EuclideanSpace ℝ (Fin 1)) :
    1 < ‖shiftedExpMap u‖ := by
  rw [norm_shiftedExpMap]
  linarith [Real.exp_pos (-u 0)]

/-- The map `shiftedExpMap` is continuous on `EuclideanSpace ℝ (Fin 1)`. -/
theorem continuous_shiftedExpMap : Continuous shiftedExpMap := by
  unfold shiftedExpMap
  have hproj : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous
  exact (continuous_const.add (Real.continuous_exp.comp hproj.neg)).smul continuous_const

/-- The smooth negative-scalar preconditioner operator family
$\mathcal{A}(x) = -(2 / (\mathrm{e}^{x_0} + \mathrm{e}^2))\,\mathrm{Id}$ on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def decayPrecondOp (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (-(2 / (Real.exp (x 0) + Real.exp 2))) •
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))

/-- Explicit formula for `decayPrecondOp`. -/
theorem decayPrecondOp_def (x : EuclideanSpace ℝ (Fin 1)) :
    decayPrecondOp x =
      (-(2 / (Real.exp (x 0) + Real.exp 2))) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rfl

@[simp, grind =]
theorem decayPrecondOp_apply (x v : EuclideanSpace ℝ (Fin 1)) :
    decayPrecondOp x v = (-(2 / (Real.exp (x 0) + Real.exp 2))) • v := by
  rw [decayPrecondOp_def, smul_apply, ContinuousLinearMap.id_apply]

/-- The operator-valued map `decayPrecondOp` is continuous on `EuclideanSpace ℝ (Fin 1)`. -/
theorem continuous_decayPrecondOp : Continuous decayPrecondOp := by
  unfold decayPrecondOp
  have hproj : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hden : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (x 0) + Real.exp 2 :=
    (Real.continuous_exp.comp hproj).add continuous_const
  have hne : ∀ x : EuclideanSpace ℝ (Fin 1), Real.exp (x 0) + Real.exp 2 ≠ 0 := fun x ↦ by
    positivity
  exact ((continuous_const.div hden hne).neg).smul continuous_const

private lemma two_lt_exp_add_exp_two (s : ℝ) : 2 < Real.exp s + Real.exp 2 := by
  have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp (2 : ℝ)
    linarith
  linarith [Real.exp_pos s]

@[simp, grind =]
theorem norm_decayPrecondOp_add_id (x : EuclideanSpace ℝ (Fin 1)) :
    ‖decayPrecondOp x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ =
      1 - 2 / (Real.exp (x 0) + Real.exp 2) := by
  have hop : decayPrecondOp x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) =
      (1 - 2 / (Real.exp (x 0) + Real.exp 2)) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, decayPrecondOp_apply, ContinuousLinearMap.id_apply, smul_apply]
    module
  have hden_gt : 2 < Real.exp (x 0) + Real.exp 2 := two_lt_exp_add_exp_two (x 0)
  have hden_pos : 0 < Real.exp (x 0) + Real.exp 2 := by linarith
  have hfrac_lt : 2 / (Real.exp (x 0) + Real.exp 2) < 1 := (div_lt_one hden_pos).mpr hden_gt
  rw [hop, norm_smul, ContinuousLinearMap.norm_id, mul_one,
    Real.norm_of_nonneg (sub_nonneg.mpr hfrac_lt.le)]

/-- For every $x$ in `EuclideanSpace ℝ (Fin 1)`, the operator-norm deviation
$\|\mathcal{A}(x) + \mathrm{Id}\|$ of `decayPrecondOp` is strictly less than $1$. -/
theorem norm_decayPrecondOp_add_id_lt_one (x : EuclideanSpace ℝ (Fin 1)) :
    ‖decayPrecondOp x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ < 1 := by
  rw [norm_decayPrecondOp_add_id]
  have hpos : 0 < 2 / (Real.exp (x 0) + Real.exp 2) := by positivity
  linarith

/-- For every basepoint $x_0$ in `EuclideanSpace ℝ (Fin 1)` and every $x$ in the open ball of
radius $2$ around $x_0$, there exists a direction $h$ in the closed ball of radius $2$ around $0$
along which the right-hand directional derivative of `shiftedExpMap` equals
`decayPrecondOp x (shiftedExpMap x₀)`. -/
theorem exists_closedBall_slope_shiftedExpMap (x₀ : EuclideanSpace ℝ (Fin 1))
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ Metric.ball x₀ 2) :
    ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2,
      Filter.Tendsto
        (fun t : ℝ ↦ t⁻¹ • (shiftedExpMap (x + t • h) - shiftedExpMap x))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (decayPrecondOp x (shiftedExpMap x₀))) := by
  let c : ℝ := 2 * (Real.exp (x 0) + Real.exp (x 0 - x₀ 0)) / (Real.exp (x 0) + Real.exp 2)
  have hc_pos : 0 < c := by positivity
  have hdist : |x 0 - x₀ 0| < 2 := by
    have hnorm : ‖x - x₀‖ < 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    rwa [norm_euclidean_fin_one, PiLp.sub_apply] at hnorm
  have hdiff_lt : x 0 - x₀ 0 < 2 := (le_abs_self _).trans_lt hdist
  have hexp_lt : Real.exp (x 0 - x₀ 0) < Real.exp 2 := Real.exp_lt_exp.mpr hdiff_lt
  have hden_pos : 0 < Real.exp (x 0) + Real.exp 2 := by positivity
  have hratio_lt :
      (Real.exp (x 0) + Real.exp (x 0 - x₀ 0)) / (Real.exp (x 0) + Real.exp 2) < 1 :=
    (div_lt_one hden_pos).mpr (by linarith)
  have hc_le : c ≤ 2 := by
    have hc_eq : c =
        2 * ((Real.exp (x 0) + Real.exp (x 0 - x₀ 0)) / (Real.exp (x 0) + Real.exp 2)) :=
      mul_div_assoc _ _ _
    linarith
  refine ⟨c • unitTarget, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_unitTarget, mul_one,
      Real.norm_of_nonneg hc_pos.le]
    exact hc_le
  · have hlin : HasDerivAt (fun t : ℝ ↦ -(x 0 + t * c)) (-c) 0 := by
      have hmul : HasDerivAt (fun t : ℝ ↦ t * c) c 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
      simpa using (hmul.const_add (x 0)).fun_neg
    have hexp_deriv :
        HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-(x 0 + t * c))) (Real.exp (-x 0) * (-c)) 0 := by
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-(x 0 + t * c)))
          (Real.exp (-(x 0 + (0 : ℝ) * c)) * (-c)) 0 := hlin.exp
      simpa using he.const_add (1 : ℝ)
    have hcurve_eq :
        (fun t : ℝ ↦ shiftedExpMap (x + t • (c • unitTarget))) =
          fun t : ℝ ↦ (1 + Real.exp (-(x 0 + t * c))) • unitTarget := by
      ext t i
      simp
    have htarget_eq :
        (Real.exp (-x 0) * (-c)) • unitTarget = decayPrecondOp x (shiftedExpMap x₀) := by
      ext i
      simp only [PiLp.smul_apply, unitTarget_apply, smul_eq_mul, mul_one, decayPrecondOp_apply,
        shiftedExpMap_apply, c]
      have hexp_prod : Real.exp (-x 0) * Real.exp (x 0) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hexp_sub : Real.exp (-x 0) * Real.exp (x 0 - x₀ 0) = Real.exp (-x₀ 0) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        Real.exp (-x 0) * -(2 * (Real.exp (x 0) + Real.exp (x 0 - x₀ 0)) /
            (Real.exp (x 0) + Real.exp 2))
          = -(2 * (Real.exp (-x 0) * Real.exp (x 0) +
              Real.exp (-x 0) * Real.exp (x 0 - x₀ 0)) /
              (Real.exp (x 0) + Real.exp 2)) := by ring
        _ = -(2 / (Real.exp (x 0) + Real.exp 2)) * (1 + Real.exp (-x₀ 0)) := by
          rw [hexp_prod, hexp_sub]
          ring
    have hderiv :
        HasDerivAt (fun t : ℝ ↦ shiftedExpMap (x + t • (c • unitTarget)))
          (decayPrecondOp x (shiftedExpMap x₀)) 0 := by
      rw [hcurve_eq, ← htarget_eq]
      exact hexp_deriv.smul_const unitTarget
    simpa using hderiv.tendsto_slope_zero_right

/-- On the closed ball of radius $2$ around $0$ in `EuclideanSpace ℝ (Fin 1)`, the local deviation
constant `residualDeviationSup decayPrecondOp (Metric.closedBall 0 2)` equals
$1 - \mathrm{e}^{-2}$. -/
theorem residualDeviationSup_decayPrecondOp_closedBall_two :
    residualDeviationSup decayPrecondOp
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) = 1 - Real.exp (-2) := by
  rw [residualDeviationSup_def]
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · refine ⟨(2 : ℝ) • unitTarget, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_unitTarget, mul_one]
      norm_num
    · dsimp only
      rw [norm_decayPrecondOp_add_id]
      simp only [PiLp.smul_apply, unitTarget_apply, smul_eq_mul, mul_one]
      have hdiv : 2 / (Real.exp 2 + Real.exp 2) = Real.exp (-2) := by
        have hpos : (Real.exp 2 : ℝ) ≠ 0 := (Real.exp_pos 2).ne'
        rw [Real.exp_neg]
        field_simp [hpos]
        ring
      rw [hdiv]
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [norm_decayPrecondOp_add_id]
    have hx_le : x 0 ≤ 2 := by
      have hnorm : ‖x‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      rw [norm_euclidean_fin_one] at hnorm
      exact (le_abs_self _).trans hnorm
    have hexp_le : Real.exp (x 0) ≤ Real.exp 2 := Real.exp_le_exp.mpr hx_le
    have hsum_pos : 0 < Real.exp (x 0) + Real.exp 2 := by positivity
    have hsum_le : Real.exp (x 0) + Real.exp 2 ≤ 2 * Real.exp 2 := by linarith
    have hexp_neg : Real.exp (-2) = 2 / (2 * Real.exp 2) := by
      have hpos : (Real.exp 2 : ℝ) ≠ 0 := (Real.exp_pos 2).ne'
      rw [Real.exp_neg]
      field_simp [hpos]
    have hdiv_le : Real.exp (-2) ≤ 2 / (Real.exp (x 0) + Real.exp 2) := by
      rw [hexp_neg]
      exact div_le_div_of_nonneg_left (by norm_num) hsum_pos hsum_le
    linarith

/-- The local deviation constant on $B_2(0)$ for `decayPrecondOp` is strictly less than $1$. -/
theorem residualDeviationSup_decayPrecondOp_closedBall_two_lt_one :
    residualDeviationSup decayPrecondOp
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) < 1 := by
  rw [residualDeviationSup_decayPrecondOp_closedBall_two]
  linarith [Real.exp_pos (-2)]

/-- Because $\kappa_0 = 1 - \mathrm{e}^{-2} < 1$ while $\|\mathcal{F}(u)\| > 1$ everywhere, there
exists a positive iterate index $i \in \mathbb{N}$ for which no $u \in \mathbb{R}^1$ satisfies
$\|\mathcal{F}(u)\| \le \kappa_0^i \|\mathcal{F}(0)\|$. -/
theorem exists_pow_not_exists_norm_shiftedExpMap_le :
    ∃ i : ℕ, 0 < i ∧ ¬ ∃ u : EuclideanSpace ℝ (Fin 1),
      ‖shiftedExpMap u‖ ≤
        residualDeviationSup decayPrecondOp
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) ^ i *
          ‖shiftedExpMap 0‖ := by
  let κ₀ := residualDeviationSup decayPrecondOp
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)
  obtain ⟨i, hi_pow⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    residualDeviationSup_decayPrecondOp_closedBall_two_lt_one
  have hi_pos : 0 < i := by
    refine Nat.pos_of_ne_zero fun hi0 ↦ ?_
    subst hi0
    norm_num at hi_pow
  refine ⟨i, hi_pos, ?_⟩
  rintro ⟨u, hu⟩
  rw [norm_shiftedExpMap_zero] at hu
  linarith [one_lt_norm_shiftedExpMap u]

/-- Over all of `EuclideanSpace ℝ (Fin 1)`, the global deviation supremum
`residualDeviationSup decayPrecondOp Set.univ` equals $1$. -/
theorem residualDeviationSup_decayPrecondOp_univ :
    residualDeviationSup decayPrecondOp Set.univ = 1 := by
  rw [residualDeviationSup_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨_, Set.mem_image_of_mem _ (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1)))⟩ ?_ ?_
  · rintro _ ⟨x, -, rfl⟩
    exact (norm_decayPrecondOp_add_id_lt_one x).le
  · intro w hw
    have hε_pos : 0 < 1 - w := sub_pos.mpr hw
    let s : ℝ := 2 / (1 - w)
    refine ⟨_, Set.mem_image_of_mem _ (Set.mem_univ (s • unitTarget)), ?_⟩
    rw [norm_decayPrecondOp_add_id]
    simp only [PiLp.smul_apply, unitTarget_apply, smul_eq_mul, mul_one]
    have hs_lt : s < Real.exp s + Real.exp 2 := by
      have h1 := Real.add_one_le_exp s
      have h2 := Real.exp_pos 2
      linarith
    have hden_pos : 0 < Real.exp s + Real.exp 2 := by positivity
    have hdiv_lt : 2 / (Real.exp s + Real.exp 2) < 1 - w := by
      rw [div_lt_iff₀ hden_pos]
      have hs_mul : s * (1 - w) = 2 := div_mul_cancel₀ 2 hε_pos.ne'
      nlinarith
    linarith

/-- On `EuclideanSpace ℝ (Fin 1)`, the global supremum
`residualDeviationSup decayPrecondOp Set.univ = 1` is not attained as a maximum at any point. -/
theorem not_isGreatest_norm_decayPrecondOp_add_id_univ :
    ¬ IsGreatest
      ((fun x ↦ ‖decayPrecondOp x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖) ''
        Set.univ)
      (residualDeviationSup decayPrecondOp Set.univ) := by
  rintro ⟨⟨x, -, hx⟩, -⟩
  rw [residualDeviationSup_decayPrecondOp_univ] at hx
  exact (norm_decayPrecondOp_add_id_lt_one x).ne hx

/-- Counterexample showing that in iterated residual control on `EuclideanSpace ℝ (Fin 1)` with
radius $r = 2$, `shiftedExpMap` and `decayPrecondOp` are continuous and satisfy the directional
derivative assumption at every basepoint $x_0 \in \mathbb{R}^1$, with local constant
$\kappa_0 = 1 - \mathrm{e}^{-2} < 1$ on $B_2(0)$ and $\|\mathcal{F}(0)\| = 2$, yet
$\|\mathcal{F}(u)\| > 1$ for all $u \in \mathbb{R}^1$ (refuting
$\|\mathcal{F}(u_i)\| \le \kappa_0^i \|\mathcal{F}(0)\|$ for large $i$) while the global supremum
on $\mathbb{R}^1$ equals $1$ and is strictly unattained. -/
theorem counterexample_iterated_local_kappa :
    (Continuous shiftedExpMap ∧ Continuous decayPrecondOp) ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin 1), ∀ x ∈ Metric.ball x₀ 2,
      ∃ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2,
        Filter.Tendsto
          (fun t : ℝ ↦ t⁻¹ • (shiftedExpMap (x + t • h) - shiftedExpMap x))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (decayPrecondOp x (shiftedExpMap x₀)))) ∧
    (residualDeviationSup decayPrecondOp
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) = 1 - Real.exp (-2) ∧
      residualDeviationSup decayPrecondOp
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) < 1 ∧
      ‖shiftedExpMap 0‖ = 2) ∧
    ((∀ u : EuclideanSpace ℝ (Fin 1), 1 < ‖shiftedExpMap u‖) ∧
      ∃ i : ℕ, ¬ ∃ u_i : EuclideanSpace ℝ (Fin 1),
        ‖shiftedExpMap u_i‖ ≤
          residualDeviationSup decayPrecondOp
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) ^ i *
            ‖shiftedExpMap 0‖) ∧
    (residualDeviationSup decayPrecondOp Set.univ = 1 ∧
      ∀ x : EuclideanSpace ℝ (Fin 1),
        ‖decayPrecondOp x + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ < 1) := by
  obtain ⟨i, -, hi⟩ := exists_pow_not_exists_norm_shiftedExpMap_le
  exact ⟨⟨continuous_shiftedExpMap, continuous_decayPrecondOp⟩,
    fun x₀ _ hx ↦ exists_closedBall_slope_shiftedExpMap x₀ hx,
    ⟨residualDeviationSup_decayPrecondOp_closedBall_two,
      residualDeviationSup_decayPrecondOp_closedBall_two_lt_one,
      norm_shiftedExpMap_zero⟩,
    ⟨one_lt_norm_shiftedExpMap, ⟨i, hi⟩⟩,
    ⟨residualDeviationSup_decayPrecondOp_univ, norm_decayPrecondOp_add_id_lt_one⟩⟩

end IteratedLocalKappaCounterexample

end Papers.arxiv_2412_05324

end
