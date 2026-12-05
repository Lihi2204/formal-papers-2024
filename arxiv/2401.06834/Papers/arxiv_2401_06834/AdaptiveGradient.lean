module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrei Beinarovich, Sergey Stepanov, Alexander Zaslavsky, "Optimization of Discrete Parameters
Using the Adaptive Gradient Method and Directed Evolution", arXiv:2401.06834 (v1, 2024-01-12),
https://arxiv.org/abs/2401.06834. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Optimization.NonlinearProgramming.MeritFunction

/-!
# Adaptive Penalty Gradient Descent (CONGA), AGA Collinearity, and EMA Smoothing

Formalization of the adaptive gradient method CONGA (CONstrained Gradient descent with Adaptation),
the Li–Zhang–Belabbes Adaptive Gradient Ascent (AGA) comparison rule and Cauchy–Schwarz collinearity
characterization, exponential moving average (EMA) gradient smoothing, and the two-dimensional
continuous circular benchmark from Andrei Beinarovich, Sergey Stepanov, and Alexander Zaslavsky,
*Optimization of Discrete Parameters Using the Adaptive Gradient Method and Directed Evolution*
(`arXiv:2401.06834v1`), over general real inner product spaces and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **CONGA adaptive penalty weight, orthogonal decomposition, and contraction**:
  - `Papers.arxiv_2401_06834.congaGammaRaw` , `Papers.arxiv_2401_06834.congaGamma` ,
    `Papers.arxiv_2401_06834.congaGammaEps` ,
    `Papers.arxiv_2401_06834.congaDirection`, `Papers.arxiv_2401_06834.congaStep`.
  - `Papers.arxiv_2401_06834.congaGamma_nonneg`, `Papers.arxiv_2401_06834.congaGammaEps_nonneg`,
    `Papers.arxiv_2401_06834.congaGammaEps_zero` ,
    `Papers.arxiv_2401_06834.congaGammaEps_le_congaGamma` ,
    `Papers.arxiv_2401_06834.tendsto_congaGammaEps_nhds_zero`,
    `Papers.arxiv_2401_06834.congaDirection_of_pos` ,
    `Papers.arxiv_2401_06834.congaDirection_of_nonpos` ,
    `Papers.arxiv_2401_06834.congaDirection_eq_max_rpow_of_one_lt`.
  - `Papers.arxiv_2401_06834.conga_linearized_eq_of_nonneg` ,
    `Papers.arxiv_2401_06834.conga_linearized_le` ,
    `Papers.arxiv_2401_06834.congaGamma_le_iff_linearized_le`.
  - `Papers.arxiv_2401_06834.inner_tangent_proj_eq_zero`,
    `Papers.arxiv_2401_06834.congaStep_sub_eq_tangent_sub_normal`,
    `Papers.arxiv_2401_06834.inner_congaStep_sub_eq`.
  - `Papers.arxiv_2401_06834.affine_violation_congaStep_le`,
    `Papers.arxiv_2401_06834.affine_violation_congaStep_nonpos_of_one_le`,
    `Papers.arxiv_2401_06834.affine_violation_congaStep_iter_le`,
    `Papers.arxiv_2401_06834.smooth_violation_congaStep_le`.
  - `Papers.arxiv_2401_06834.erratum_eq6_eq9_linearized_eq`,
    `Papers.arxiv_2401_06834.erratum_eq6_eq9_counterexample`.
- **AGA comparison rule and Cauchy–Schwarz collinearity characterization**:
  - `Papers.arxiv_2401_06834.agaR1` , `Papers.arxiv_2401_06834.agaR2` ,
    `Papers.arxiv_2401_06834.agaR3` , `Papers.arxiv_2401_06834.agaGamma` ,
    `Papers.arxiv_2401_06834.agaR3_eq_congaGammaRaw_one`.
  - `Papers.arxiv_2401_06834.aga_branch1_improvement` ,
    `Papers.arxiv_2401_06834.aga_simultaneous_improvement_iff` ,
    `Papers.arxiv_2401_06834.aga_branch2_improvement`.
  - `Papers.arxiv_2401_06834.agaR1_le_agaR2`, `Papers.arxiv_2401_06834.agaR1_eq_agaR2_iff`,
    `Papers.arxiv_2401_06834.agaR1_lt_agaR2_iff` ,
    `Papers.arxiv_2401_06834.agaGamma_eq_avg_of_not_collinear` ,
    `Papers.arxiv_2401_06834.agaGamma_eq_agaR3_of_collinear`,
    `Papers.arxiv_2401_06834.agaGamma_eq_agaR3_of_pos_inner_iff`.
- **EMA gradient smoothing**:
  - `Papers.arxiv_2401_06834.emaStep` , `Papers.arxiv_2401_06834.emaSeq` ,
    `Papers.arxiv_2401_06834.emaStep_zero` ,
    `Papers.arxiv_2401_06834.emaStep_one`, `Papers.arxiv_2401_06834.emaStep_self`.
  - `Papers.arxiv_2401_06834.emaSeq_eq_geom_sum` ,
    `Papers.arxiv_2401_06834.ema_weights_sum_eq_one` ,
    `Papers.arxiv_2401_06834.norm_emaSeq_le`, `Papers.arxiv_2401_06834.emaSeq_const_sub`,
    `Papers.arxiv_2401_06834.tendsto_emaSeq_const`.
- **Two-dimensional circular benchmark problem**:
  - `Papers.arxiv_2401_06834.circleBenchCenter`, `Papers.arxiv_2401_06834.circleBenchObj`,
    `Papers.arxiv_2401_06834.circleBenchConstr`, `Papers.arxiv_2401_06834.circleBenchOpt`.
  - `Papers.arxiv_2401_06834.circleBenchObj_eq_norm_sq` ,
    `Papers.arxiv_2401_06834.circleBenchConstr_eq_norm_sub_sq` ,
    `Papers.arxiv_2401_06834.hasGradientAt_circleBenchObj` ,
    `Papers.arxiv_2401_06834.hasGradientAt_circleBenchConstr` ,
    `Papers.arxiv_2401_06834.gradient_circleBenchObj` ,
    `Papers.arxiv_2401_06834.gradient_circleBenchConstr` .
  - `Papers.arxiv_2401_06834.setOf_circleBenchConstr_nonpos_eq_closedBall`,
    `Papers.arxiv_2401_06834.convex_circleBenchFeasible` ,
    `Papers.arxiv_2401_06834.isCompact_circleBenchFeasible` .
  - `Papers.arxiv_2401_06834.circleBenchConstr_circleBenchOpt` ,
    `Papers.arxiv_2401_06834.circleBenchObj_circleBenchOpt` ,
    `Papers.arxiv_2401_06834.circleBenchObj_le_of_constr_nonpos`,
    `Papers.arxiv_2401_06834.circleBenchConstr_nonpos_and_obj_eq_iff`.
  - `Papers.arxiv_2401_06834.circleBench_aga_branch2_witness`,
    `Papers.arxiv_2401_06834.circleBench_aga_branch3_collinear_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2401.06834v1`):
- Section 3.3 (`\label{gamma-CONGA}`, lines 320–349) & Algorithm 1 (`\label{alg:CONGA}`, lines
  366–391): `congaGammaRaw`, `congaGamma`, `congaDirection`, `congaStep`,
  `congaDirection_eq_max_rpow_of_one_lt`, `emaStep`, `emaSeq`.
- Appendix B (`\label{AppCONGA}`, lines 636–655) & Table 2 (`\label{table:hyperparameters}`, line
  755): Taylor linearization (`conga_linearized_eq_of_nonneg`, `conga_linearized_le`,
  `congaGamma_le_iff_linearized_le`), denominator regularization (`congaGammaEps`,
  `congaGammaEps_nonneg`, `congaGammaEps_le_congaGamma`, `tendsto_congaGammaEps_nhds_zero`),
  learning-rate and exponent insensitivity via tangent/normal decomposition
  (`congaStep_sub_eq_tangent_sub_normal`, `inner_tangent_proj_eq_zero`, `inner_congaStep_sub_eq`),
  and affine/smooth contraction bounds (`affine_violation_congaStep_le`,
  `affine_violation_congaStep_iter_le`, `smooth_violation_congaStep_le`).
- Appendix B (`\label{AGA}`, Eq. (11), lines 657–677): `agaR1`, `agaR2`, `agaR3`, `agaGamma`,
  `agaR3_eq_congaGammaRaw_one`, simultaneous first-order improvement (`aga_branch1_improvement`,
  `aga_simultaneous_improvement_iff`, `aga_branch2_improvement`), and Cauchy–Schwarz collinearity
  (`agaR1_le_agaR2`, `agaR1_eq_agaR2_iff`, `agaR1_lt_agaR2_iff`,
  `agaGamma_eq_avg_of_not_collinear`, `agaGamma_eq_agaR3_of_collinear`,
  `agaGamma_eq_agaR3_of_pos_inner_iff`).
- Appendix B (Eq. (12), lines 709–717): `emaStep`, `emaSeq`, `emaSeq_eq_geom_sum`,
  `ema_weights_sum_eq_one`, `norm_emaSeq_le`, `emaSeq_const_sub`, `tendsto_emaSeq_const`.
- Appendix B (`\label{aga_01}`, Figure 7, lines 686–689): `circleBenchCenter`, `circleBenchObj`,
  `circleBenchConstr`, `circleBenchOpt`, constrained maximization and uniqueness, and concrete
  witnesses (`circleBench_aga_branch2_witness`, `circleBench_aga_branch3_collinear_witness`).

## Formalization Notes

In `arXiv:2401.06834v1`, the displayed formulas in Section 3.3 Eq. (6) (line 337) and Appendix B
Eq. (9) (line 651) write $\gamma = (\nabla v \cdot \nabla w + \mu w) / (w^{\nu - 1} \|\nabla w\|^2)$
without dividing $\mu w$ by the step size $\lambda$, whereas Algorithm 1 (line 385) and the
$\mu = 1$ formula $r_3$ in Appendix B (line 672) include the $1 / \lambda$ factor
$(\nabla v \cdot \nabla w + \mu w / \lambda) / (w^{\nu - 1} \|\nabla w\|^2)$. Without dividing
$\mu w$ by $\lambda$, the first-order Taylor step yields $(1 - \lambda \mu) w$ rather than
$(1 - \mu) w$ whenever $\lambda \ne 1$ and $\mu \ne 0$; see
`Papers.arxiv_2401_06834.erratum_eq6_eq9_linearized_eq` ,
`Papers.arxiv_2401_06834.erratum_eq6_eq9_counterexample` , and
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_2401_06834

open Optimization

/-! ### 1. CONGA Adaptive Penalty Weight, Orthogonal Decomposition, and Contraction -/

private lemma rpow_mul_norm_sq_pos {F : Type*} [NormedAddCommGroup F] {gw : F} {w : ℝ}
    (hw : 0 < w) (hgw : gw ≠ 0) (ν : ℝ) :
    0 < w ^ (ν - 1) * ‖gw‖ ^ 2 :=
  mul_pos (Real.rpow_pos_of_pos hw (ν - 1)) (pow_pos (norm_pos_iff.mpr hgw) 2)

section CongaInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unclamped CONGA penalty weight
$(\langle g_v, g_w \rangle + \mu w / \mathrm{lr}) / (w^{\nu - 1} \|g_w\|^2)$ targeting relative
first-order constraint-violation reduction $\mu$ at step size `lr`. -/
noncomputable def congaGammaRaw (gv gw : E) (w ν μ lr : ℝ) : ℝ :=
  (⟪gv, gw⟫_ℝ + μ * w / lr) / (w ^ (ν - 1) * ‖gw‖ ^ 2)

theorem congaGammaRaw_def (gv gw : E) (w ν μ lr : ℝ) :
    congaGammaRaw gv gw w ν μ lr = (⟪gv, gw⟫_ℝ + μ * w / lr) / (w ^ (ν - 1) * ‖gw‖ ^ 2) := rfl

/-- Nonnegative CONGA adaptive penalty weight $\max(0, \gamma_{\mathrm{raw}})$. -/
noncomputable def congaGamma (gv gw : E) (w ν μ lr : ℝ) : ℝ :=
  max 0 (congaGammaRaw gv gw w ν μ lr)

theorem congaGamma_def (gv gw : E) (w ν μ lr : ℝ) :
    congaGamma gv gw w ν μ lr = max 0 (congaGammaRaw gv gw w ν μ lr) := rfl

/-- Denominator-regularized CONGA adaptive penalty weight
$\max(0, (\langle g_v, g_w \rangle + \mu w / \mathrm{lr}) / (w^{\nu - 1} \|g_w\|^2 + \varepsilon))$
avoiding division by zero when $w^{\nu - 1} \|g_w\|^2$ vanishes. -/
noncomputable def congaGammaEps (gv gw : E) (w ν μ lr eps : ℝ) : ℝ :=
  max 0 ((⟪gv, gw⟫_ℝ + μ * w / lr) / (w ^ (ν - 1) * ‖gw‖ ^ 2 + eps))

theorem congaGammaEps_def (gv gw : E) (w ν μ lr eps : ℝ) :
    congaGammaEps gv gw w ν μ lr eps =
      max 0 ((⟪gv, gw⟫_ℝ + μ * w / lr) / (w ^ (ν - 1) * ‖gw‖ ^ 2 + eps)) := rfl

/-- Penalized loss gradient direction: $-g_v + (\gamma w^{\nu - 1}) g_w$ in the forbidden region
`0 < w`, and $-g_v$ in the feasible region `w ≤ 0`. -/
noncomputable def congaDirection (gv gw : E) (w γ ν : ℝ) : E :=
  if 0 < w then -gv + (γ * w ^ (ν - 1)) • gw else -gv

theorem congaDirection_def (gv gw : E) (w γ ν : ℝ) :
    congaDirection gv gw w γ ν = if 0 < w then -gv + (γ * w ^ (ν - 1)) • gw else -gv := rfl

/-- Single CONGA parameter update $x - \mathrm{lr} \cdot d_{\mathrm{CONGA}}$ using the adaptive
penalty weight `congaGamma gv gw w ν μ lr`. -/
noncomputable def congaStep (gv gw x : E) (w ν μ lr : ℝ) : E :=
  x - lr • congaDirection gv gw w (congaGamma gv gw w ν μ lr) ν

theorem congaStep_def (gv gw x : E) (w ν μ lr : ℝ) :
    congaStep gv gw x w ν μ lr =
      x - lr • congaDirection gv gw w (congaGamma gv gw w ν μ lr) ν := rfl

/-- The CONGA adaptive penalty weight is everywhere nonnegative. -/
@[simp, grind .]
theorem congaGamma_nonneg (gv gw : E) (w ν μ lr : ℝ) : 0 ≤ congaGamma gv gw w ν μ lr :=
  le_max_left 0 _

/-- When the unclamped weight is nonnegative, `congaGamma` equals `congaGammaRaw`. -/
theorem congaGamma_eq_raw_of_nonneg {gv gw : E} {w ν μ lr : ℝ}
    (h : 0 ≤ congaGammaRaw gv gw w ν μ lr) :
    congaGamma gv gw w ν μ lr = congaGammaRaw gv gw w ν μ lr := max_eq_right h

/-- The regularized CONGA adaptive penalty weight is everywhere nonnegative. -/
@[simp, grind .]
theorem congaGammaEps_nonneg (gv gw : E) (w ν μ lr eps : ℝ) :
    0 ≤ congaGammaEps gv gw w ν μ lr eps := le_max_left 0 _

/-- At zero regularization `eps = 0`, `congaGammaEps` coincides with `congaGamma`. -/
@[simp, grind =]
theorem congaGammaEps_zero (gv gw : E) (w ν μ lr : ℝ) :
    congaGammaEps gv gw w ν μ lr 0 = congaGamma gv gw w ν μ lr := by
  simp [congaGammaEps_def, congaGamma_def, congaGammaRaw_def]

/-- Adding a nonnegative denominator offset `eps ≥ 0` when `0 < w` and `gw ≠ 0` never increases
the adaptive penalty weight. -/
theorem congaGammaEps_le_congaGamma {gv gw : E} {w ν μ lr eps : ℝ}
    (hw : 0 < w) (hgw : gw ≠ 0) (heps : 0 ≤ eps) :
    congaGammaEps gv gw w ν μ lr eps ≤ congaGamma gv gw w ν μ lr := by
  rw [congaGammaEps_def, congaGamma_def, congaGammaRaw_def]
  have hD : 0 < w ^ (ν - 1) * ‖gw‖ ^ 2 := rpow_mul_norm_sq_pos hw hgw ν
  rcases le_or_gt (⟪gv, gw⟫_ℝ + μ * w / lr) 0 with hnum | hnum
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hnum (by linarith))]; exact le_max_left 0 _
  · exact max_le_max_left 0 (div_le_div_of_nonneg_left hnum.le hD (by linarith))

/-- As `eps → 0`, `congaGammaEps` converges to `congaGamma` whenever `0 < w` and `gw ≠ 0`. -/
theorem tendsto_congaGammaEps_nhds_zero {gv gw : E} {w ν μ lr : ℝ}
    (hw : 0 < w) (hgw : gw ≠ 0) :
    Tendsto (fun eps ↦ congaGammaEps gv gw w ν μ lr eps) (𝓝 0)
      (𝓝 (congaGamma gv gw w ν μ lr)) := by
  have hD : w ^ (ν - 1) * ‖gw‖ ^ 2 ≠ 0 := (rpow_mul_norm_sq_pos hw hgw ν).ne'
  rw [← congaGammaEps_zero gv gw w ν μ lr]
  simp only [congaGammaEps_def, add_zero]
  have hden : Tendsto (fun eps : ℝ ↦ w ^ (ν - 1) * ‖gw‖ ^ 2 + eps) (𝓝 0)
      (𝓝 (w ^ (ν - 1) * ‖gw‖ ^ 2 + 0)) := tendsto_const_nhds.add tendsto_id
  rw [add_zero] at hden
  exact tendsto_const_nhds.max (tendsto_const_nhds.div hden hD)

@[simp, grind =] theorem congaDirection_of_pos {gv gw : E} {w γ ν : ℝ} (hw : 0 < w) :
    congaDirection gv gw w γ ν = -gv + (γ * w ^ (ν - 1)) • gw := by simp [congaDirection_def, hw]

@[simp, grind =] theorem congaDirection_of_nonpos {gv gw : E} {w γ ν : ℝ} (hw : w ≤ 0) :
    congaDirection gv gw w γ ν = -gv := by simp [congaDirection_def, not_lt.mpr hw]

/-- For every `ν > 1` and every `w : ℝ` (both feasible and infeasible), `congaDirection` coincides
with the single-branch formula `-gv + (γ * (max 0 w) ^ (ν - 1)) • gw`. -/
theorem congaDirection_eq_max_rpow_of_one_lt (gv gw : E) (w γ : ℝ) {ν : ℝ} (hν : 1 < ν) :
    congaDirection gv gw w γ ν = -gv + (γ * (max 0 w) ^ (ν - 1)) • gw := by
  rcases lt_or_ge 0 w with hw | hw
  · rw [congaDirection_of_pos hw, max_eq_right hw.le]
  · rw [congaDirection_of_nonpos hw, max_eq_left hw, Real.zero_rpow (sub_ne_zero.mpr hν.ne'),
      mul_zero, zero_smul, add_zero]

@[simp, grind =] theorem congaStep_of_nonpos {gv gw x : E} {w ν μ lr : ℝ} (hw : w ≤ 0) :
    congaStep gv gw x w ν μ lr = x + lr • gv := by
  rw [congaStep_def, congaDirection_of_nonpos hw, smul_neg, sub_neg_eq_add]

private lemma inner_penalized_dir_eq (gv gw : E) (w γ ν : ℝ) :
    ⟪-gv + (γ * w ^ (ν - 1)) • gw, gw⟫_ℝ = -⟪gv, gw⟫_ℝ + γ * (w ^ (ν - 1) * ‖gw‖ ^ 2) := by
  rw [inner_add_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, mul_assoc]

/-- **Exact first-order Taylor contraction of CONGA**: when `0 < w`, `0 < lr`, `gw ≠ 0`, and
`0 ≤ ⟪gv, gw⟫_ℝ + μ * w / lr` (so the penalty weight is active), the linearized constraint value
after one `congaStep` equals `(1 - μ) * w`. -/
theorem conga_linearized_eq_of_nonneg {gv gw : E} {w ν μ lr : ℝ}
    (hw : 0 < w) (hlr : 0 < lr) (hgw : gw ≠ 0) (hnum : 0 ≤ ⟪gv, gw⟫_ℝ + μ * w / lr) :
    w - lr * ⟪congaDirection gv gw w (congaGamma gv gw w ν μ lr) ν, gw⟫_ℝ = (1 - μ) * w := by
  have hD : 0 < w ^ (ν - 1) * ‖gw‖ ^ 2 := rpow_mul_norm_sq_pos hw hgw ν
  have hraw : 0 ≤ congaGammaRaw gv gw w ν μ lr := div_nonneg hnum hD.le
  rw [congaDirection_of_pos hw, congaGamma_eq_raw_of_nonneg hraw, inner_penalized_dir_eq,
    congaGammaRaw_def, div_mul_cancel₀ _ hD.ne']
  have hcancel : -⟪gv, gw⟫_ℝ + (⟪gv, gw⟫_ℝ + μ * w / lr) = μ * w / lr := by ring
  rw [hcancel, mul_div_cancel₀ _ hlr.ne']; ring

/-- **Unconditional first-order Taylor contraction bound of CONGA**: for every `0 < w`, `0 < lr`,
and `gw ≠ 0` (covering both active positive penalty weights and `max 0` clamping when
`⟪gv, gw⟫_ℝ + μ * w / lr < 0`), the linearized constraint value is at most `(1 - μ) * w`. -/
theorem conga_linearized_le {gv gw : E} {w ν μ lr : ℝ}
    (hw : 0 < w) (hlr : 0 < lr) (hgw : gw ≠ 0) :
    w - lr * ⟪congaDirection gv gw w (congaGamma gv gw w ν μ lr) ν, gw⟫_ℝ ≤ (1 - μ) * w := by
  have hD : 0 < w ^ (ν - 1) * ‖gw‖ ^ 2 := rpow_mul_norm_sq_pos hw hgw ν
  have hle_gamma : congaGammaRaw gv gw w ν μ lr ≤ congaGamma gv gw w ν μ lr := le_max_right 0 _
  have hinner_ge :
      μ * w / lr ≤ ⟪congaDirection gv gw w (congaGamma gv gw w ν μ lr) ν, gw⟫_ℝ := by
    rw [congaDirection_of_pos hw, inner_penalized_dir_eq]
    have hmul : congaGammaRaw gv gw w ν μ lr * (w ^ (ν - 1) * ‖gw‖ ^ 2) ≤
        congaGamma gv gw w ν μ lr * (w ^ (ν - 1) * ‖gw‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hle_gamma hD.le
    rw [congaGammaRaw_def, div_mul_cancel₀ _ hD.ne'] at hmul
    linarith
  have hlr_mul : μ * w ≤ lr * ⟪congaDirection gv gw w (congaGamma gv gw w ν μ lr) ν, gw⟫_ℝ := by
    have h := mul_le_mul_of_nonneg_left hinner_ge hlr.le
    rwa [mul_div_cancel₀ _ hlr.ne'] at h
  linarith

/-- **Variational characterization of `congaGamma`**: among nonnegative penalty weights `γ ≥ 0`,
`congaGamma gv gw w ν μ lr` is the least weight whose penalized gradient direction achieves a
linearized constraint value at most `(1 - μ) * w`. -/
theorem congaGamma_le_iff_linearized_le {gv gw : E} {w ν μ lr γ : ℝ}
    (hw : 0 < w) (hlr : 0 < lr) (hgw : gw ≠ 0) (hγ : 0 ≤ γ) :
    congaGamma gv gw w ν μ lr ≤ γ ↔
      w - lr * ⟪-gv + (γ * w ^ (ν - 1)) • gw, gw⟫_ℝ ≤ (1 - μ) * w := by
  have hD : 0 < w ^ (ν - 1) * ‖gw‖ ^ 2 := rpow_mul_norm_sq_pos hw hgw ν
  rw [congaGamma_def, max_le_iff, and_iff_right hγ, congaGammaRaw_def, div_le_iff₀ hD,
    inner_penalized_dir_eq]
  constructor
  · intro h
    have h1 : μ * w / lr ≤ -⟪gv, gw⟫_ℝ + γ * (w ^ (ν - 1) * ‖gw‖ ^ 2) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hlr.le
    rw [mul_div_cancel₀ _ hlr.ne'] at h2
    linarith
  · intro h
    have h1 : μ * w ≤ lr * (-⟪gv, gw⟫_ℝ + γ * (w ^ (ν - 1) * ‖gw‖ ^ 2)) := by linarith
    have h2 : μ * w / lr ≤ -⟪gv, gw⟫_ℝ + γ * (w ^ (ν - 1) * ‖gw‖ ^ 2) := by
      rw [div_le_iff₀ hlr]
      linarith
    linarith

/-- Orthogonal projection of `gv` onto the tangent hyperplane `gw⊥` has zero inner product with
`gw`. -/
@[simp, grind =]
theorem inner_tangent_proj_eq_zero (gv gw : E) :
    ⟪gv - (⟪gv, gw⟫_ℝ / ‖gw‖ ^ 2) • gw, gw⟫_ℝ = 0 := by
  rcases eq_or_ne gw 0 with rfl | hgw
  · simp
  · have hnorm : ‖gw‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.mpr hgw) 2).ne'
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm, sub_self]

/-- **Tangent-normal orthogonal decomposition of the active CONGA step**: when `0 < w`, `0 < lr`,
`gw ≠ 0`, and `0 ≤ ⟪gv, gw⟫_ℝ + μ * w / lr`, the CONGA displacement decomposes into a tangential
ascent step `lr • (gv - (⟪gv, gw⟫_ℝ / ‖gw‖ ^ 2) • gw)` orthogonal to `gw` minus a normal
feasibility restoration step `(μ * w / ‖gw‖ ^ 2) • gw` that is completely independent of both the
step size `lr` and the penalty exponent `ν`. -/
theorem congaStep_sub_eq_tangent_sub_normal {gv gw x : E} {w ν μ lr : ℝ}
    (hw : 0 < w) (hlr : 0 < lr) (hgw : gw ≠ 0) (hnum : 0 ≤ ⟪gv, gw⟫_ℝ + μ * w / lr) :
    congaStep gv gw x w ν μ lr - x =
      lr • (gv - (⟪gv, gw⟫_ℝ / ‖gw‖ ^ 2) • gw) - (μ * w / ‖gw‖ ^ 2) • gw := by
  have hw_rpow : w ^ (ν - 1) ≠ 0 := (Real.rpow_pos_of_pos hw (ν - 1)).ne'
  have hD : 0 < w ^ (ν - 1) * ‖gw‖ ^ 2 := rpow_mul_norm_sq_pos hw hgw ν
  have hraw : 0 ≤ congaGammaRaw gv gw w ν μ lr := div_nonneg hnum hD.le
  rw [congaStep_def, sub_sub_cancel_left, congaDirection_of_pos hw,
    congaGamma_eq_raw_of_nonneg hraw, congaGammaRaw_def]
  have hscalar :
      lr * (((⟪gv, gw⟫_ℝ + μ * w / lr) / (w ^ (ν - 1) * ‖gw‖ ^ 2)) * w ^ (ν - 1)) =
        lr * (⟪gv, gw⟫_ℝ / ‖gw‖ ^ 2) + μ * w / ‖gw‖ ^ 2 := by
    calc lr * (((⟪gv, gw⟫_ℝ + μ * w / lr) / (w ^ (ν - 1) * ‖gw‖ ^ 2)) * w ^ (ν - 1))
        = lr * ((⟪gv, gw⟫_ℝ + μ * w / lr) / ‖gw‖ ^ 2) := by
          rw [div_mul_eq_div_div_swap, div_mul_cancel₀ _ hw_rpow]
      _ = (lr * ⟪gv, gw⟫_ℝ + lr * (μ * w / lr)) / ‖gw‖ ^ 2 := by rw [mul_div_assoc', mul_add]
      _ = (lr * ⟪gv, gw⟫_ℝ + μ * w) / ‖gw‖ ^ 2 := by rw [mul_div_cancel₀ _ hlr.ne']
      _ = lr * (⟪gv, gw⟫_ℝ / ‖gw‖ ^ 2) + μ * w / ‖gw‖ ^ 2 := by rw [add_div, mul_div_assoc]
  rw [smul_add, smul_neg, neg_add_rev, neg_neg, smul_smul, hscalar, add_smul, smul_sub, smul_smul]
  abel

/-- In the active penalty regime, the normal component `⟪congaStep gv gw x w ν μ lr - x, gw⟫_ℝ`
equals `-μ * w`, independent of both `lr` and `ν`. -/
theorem inner_congaStep_sub_eq {gv gw x : E} {w ν μ lr : ℝ}
    (hw : 0 < w) (hlr : 0 < lr) (hgw : gw ≠ 0) (hnum : 0 ≤ ⟪gv, gw⟫_ℝ + μ * w / lr) :
    ⟪congaStep gv gw x w ν μ lr - x, gw⟫_ℝ = -μ * w := by
  have hnorm : ‖gw‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.mpr hgw) 2).ne'
  rw [congaStep_sub_eq_tangent_sub_normal hw hlr hgw hnum, inner_sub_left, inner_smul_left,
    inner_tangent_proj_eq_zero, mul_zero, zero_sub, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm, neg_mul]

/-- **Exact one-step affine constraint contraction**: for any affine constraint `y ↦ ⟪c, y⟫_ℝ - C`
with `c ≠ 0` and step size `lr > 0`, if `x` violates the constraint (`0 < ⟪c, x⟫_ℝ - C`), then one
`congaStep` reduces the violation to at most `(1 - μ) * (⟪c, x⟫_ℝ - C)`. -/
theorem affine_violation_congaStep_le {gv c x : E} {C ν μ lr : ℝ}
    (hc : c ≠ 0) (hlr : 0 < lr) (hw : 0 < ⟪c, x⟫_ℝ - C) :
    ⟪c, congaStep gv c x (⟪c, x⟫_ℝ - C) ν μ lr⟫_ℝ - C ≤ (1 - μ) * (⟪c, x⟫_ℝ - C) := by
  let d := congaDirection gv c (⟪c, x⟫_ℝ - C) (congaGamma gv c (⟪c, x⟫_ℝ - C) ν μ lr) ν
  rw [congaStep_def, inner_sub_right, inner_smul_right, real_inner_comm d c]
  have hlin := conga_linearized_le (gv := gv) (ν := ν) (μ := μ) hw hlr hc
  linarith

/-- When `1 ≤ μ`, a single `congaStep` restores feasibility (`⟪c, x'⟫_ℝ - C ≤ 0`) for any violated
affine constraint with `c ≠ 0` and `lr > 0`. -/
theorem affine_violation_congaStep_nonpos_of_one_le {gv c x : E} {C ν μ lr : ℝ}
    (hc : c ≠ 0) (hlr : 0 < lr) (hw : 0 < ⟪c, x⟫_ℝ - C) (hμ : 1 ≤ μ) :
    ⟪c, congaStep gv c x (⟪c, x⟫_ℝ - C) ν μ lr⟫_ℝ - C ≤ 0 :=
  (affine_violation_congaStep_le hc hlr hw).trans
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hμ) hw.le)

/-- **Iterated geometric contraction of affine constraint violation**: along any trajectory
`x (k + 1) = congaStep (gv k) c (x k) (⟪c, x k⟫_ℝ - C) ν μ lr` with `c ≠ 0`, `0 < lr`, and `μ ≤ 1`
that remains in the infeasible half-space for the first `K` steps, the violation contracts by at
least `(1 - μ) ^ K`. -/
theorem affine_violation_congaStep_iter_le {gv x : ℕ → E} {c : E} {C ν μ lr : ℝ}
    (hc : c ≠ 0) (hlr : 0 < lr) (hμ : μ ≤ 1)
    (hstep : ∀ k, x (k + 1) = congaStep (gv k) c (x k) (⟪c, x k⟫_ℝ - C) ν μ lr)
    {K : ℕ} (hpos : ∀ j < K, 0 < ⟪c, x j⟫_ℝ - C) :
    ⟪c, x K⟫_ℝ - C ≤ (1 - μ) ^ K * (⟪c, x 0⟫_ℝ - C) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hk_ih := ih fun j hj ↦ hpos j (Nat.lt_succ_of_lt hj)
    have hk_step : ⟪c, x (k + 1)⟫_ℝ - C ≤ (1 - μ) * (⟪c, x k⟫_ℝ - C) := by
      rw [hstep k]
      exact affine_violation_congaStep_le hc hlr (hpos k (Nat.lt_succ_self k))
    calc ⟪c, x (k + 1)⟫_ℝ - C
        ≤ (1 - μ) * (⟪c, x k⟫_ℝ - C) := hk_step
      _ ≤ (1 - μ) * ((1 - μ) ^ k * (⟪c, x 0⟫_ℝ - C)) :=
          mul_le_mul_of_nonneg_left hk_ih (sub_nonneg.mpr hμ)
      _ = (1 - μ) ^ (k + 1) * (⟪c, x 0⟫_ℝ - C) := by rw [pow_succ', mul_assoc]

/-- **Unscaled penalty-weight linearization discrepancy**: using the unscaled penalty weight
`max 0 ((⟪gv, gw⟫_ℝ + μ * w) / (w ^ (ν - 1) * ‖gw‖ ^ 2))` without dividing `μ * w` by `lr` yields
the linearized constraint value `(1 - lr * μ) * w`, which differs from `(1 - μ) * w` whenever
`lr ≠ 1` and `μ ≠ 0`. -/
theorem erratum_eq6_eq9_linearized_eq {gv gw : E} {w ν μ lr : ℝ}
    (hw : 0 < w) (hgw : gw ≠ 0) (hnum : 0 ≤ ⟪gv, gw⟫_ℝ + μ * w) :
    let γUnscaled := max 0 ((⟪gv, gw⟫_ℝ + μ * w) / (w ^ (ν - 1) * ‖gw‖ ^ 2))
    w - lr * ⟪-gv + (γUnscaled * w ^ (ν - 1)) • gw, gw⟫_ℝ = (1 - lr * μ) * w ∧
      (lr ≠ 1 → μ ≠ 0 →
        w - lr * ⟪-gv + (γUnscaled * w ^ (ν - 1)) • gw, gw⟫_ℝ ≠ (1 - μ) * w) := by
  have hD : 0 < w ^ (ν - 1) * ‖gw‖ ^ 2 := rpow_mul_norm_sq_pos hw hgw ν
  have hmax : max 0 ((⟪gv, gw⟫_ℝ + μ * w) / (w ^ (ν - 1) * ‖gw‖ ^ 2)) =
      (⟪gv, gw⟫_ℝ + μ * w) / (w ^ (ν - 1) * ‖gw‖ ^ 2) :=
    max_eq_right (div_nonneg hnum hD.le)
  have heq :
      w - lr * ⟪-gv + (max 0 ((⟪gv, gw⟫_ℝ + μ * w) / (w ^ (ν - 1) * ‖gw‖ ^ 2)) *
        w ^ (ν - 1)) • gw, gw⟫_ℝ = (1 - lr * μ) * w := by
    rw [hmax, inner_penalized_dir_eq, div_mul_cancel₀ _ hD.ne']
    ring
  refine ⟨heq, fun hlr hμ hcontr ↦ hlr ?_⟩
  rw [heq] at hcontr
  have h1 : 1 - lr * μ = 1 - μ := mul_right_cancel₀ hw.ne' hcontr
  exact mul_right_cancel₀ hμ (by linarith)

end CongaInnerProduct

section CongaSmoothHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Smooth constraint-violation descent bound for CONGA**: if `w : E → ℝ` is differentiable on a
real Hilbert space `E` with `Lw`-Lipschitz gradient, `0 < w x`, `0 < lr`, and `gradient w x ≠ 0`,
then one `congaStep` reduces `w` to `(1 - μ) * w x` up to the quadratic smoothness remainder
`(Lw / 2) * lr ^ 2 * ‖d‖ ^ 2`. -/
theorem smooth_violation_congaStep_le {w : E → ℝ} {Lw : ℝ≥0} {gv x : E} {ν μ lr : ℝ}
    (hdiff : Differentiable ℝ w) (hlip : LipschitzWith Lw (gradient w))
    (hw : 0 < w x) (hlr : 0 < lr) (hgw : gradient w x ≠ 0) :
    w (congaStep gv (gradient w x) x (w x) ν μ lr) ≤
      (1 - μ) * w x + (Lw : ℝ) / 2 * lr ^ 2 *
        ‖congaDirection gv (gradient w x) (w x)
          (congaGamma gv (gradient w x) (w x) ν μ lr) ν‖ ^ 2 := by
  let gw := gradient w x
  let d := congaDirection gv gw (w x) (congaGamma gv gw (w x) ν μ lr) ν
  have hdesc := descent_lemma_of_lipschitzOnWith_gradient (S := univ) (f := w) (x := x)
    (d := -d) (α := lr) (L := Lw) convex_univ hlr.le (mem_univ x) (mem_univ _)
    (fun z _ ↦ hdiff z) hlip.lipschitzOnWith
  have hstep_eq : x + lr • (-d) = congaStep gv gw x (w x) ν μ lr := by
    rw [smul_neg, ← sub_eq_add_neg, congaStep_def]
  rw [hstep_eq, inner_neg_right, real_inner_comm d gw, norm_neg] at hdesc
  have hlin : w x - lr * ⟪d, gw⟫_ℝ ≤ (1 - μ) * w x := conga_linearized_le hw hlr hgw
  linarith

end CongaSmoothHilbert

/-! ### 2. AGA Comparison Rule and Cauchy–Schwarz Collinearity Characterization -/

section AgaInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lower threshold $r_1 = \langle g_v, g_w \rangle / (w^{\nu - 1} \|g_w\|^2)$ of the AGA penalty
interval ensuring linearized decrease of $w$. -/
noncomputable def agaR1 (gv gw : E) (w ν : ℝ) : ℝ :=
  ⟪gv, gw⟫_ℝ / (w ^ (ν - 1) * ‖gw‖ ^ 2)

theorem agaR1_def (gv gw : E) (w ν : ℝ) :
    agaR1 gv gw w ν = ⟪gv, gw⟫_ℝ / (w ^ (ν - 1) * ‖gw‖ ^ 2) := rfl

/-- Upper threshold $r_2 = \|g_v\|^2 / (w^{\nu - 1} \langle g_v, g_w \rangle)$ of the AGA penalty
interval ensuring linearized increase of $v$. -/
noncomputable def agaR2 (gv gw : E) (w ν : ℝ) : ℝ :=
  ‖gv‖ ^ 2 / (w ^ (ν - 1) * ⟪gv, gw⟫_ℝ)

theorem agaR2_def (gv gw : E) (w ν : ℝ) :
    agaR2 gv gw w ν = ‖gv‖ ^ 2 / (w ^ (ν - 1) * ⟪gv, gw⟫_ℝ) := rfl

/-- Fallback AGA penalty weight
$r_3 = (\langle g_v, g_w \rangle + w / \mathrm{lr}) / (w^{\nu - 1} \|g_w\|^2)$. -/
noncomputable def agaR3 (gv gw : E) (w ν lr : ℝ) : ℝ :=
  (⟪gv, gw⟫_ℝ + w / lr) / (w ^ (ν - 1) * ‖gw‖ ^ 2)

theorem agaR3_def (gv gw : E) (w ν lr : ℝ) :
    agaR3 gv gw w ν lr = (⟪gv, gw⟫_ℝ + w / lr) / (w ^ (ν - 1) * ‖gw‖ ^ 2) := rfl

/-- Three-branch Adaptive Gradient Ascent (AGA) penalty weight selector. -/
noncomputable def agaGamma (gv gw : E) (w ν lr : ℝ) : ℝ :=
  if ⟪gv, gw⟫_ℝ < 0 then 0
  else if 0 < ⟪gv, gw⟫_ℝ ∧ agaR1 gv gw w ν < agaR2 gv gw w ν then
    (agaR1 gv gw w ν + agaR2 gv gw w ν) / 2
  else agaR3 gv gw w ν lr

theorem agaGamma_def (gv gw : E) (w ν lr : ℝ) :
    agaGamma gv gw w ν lr =
      if ⟪gv, gw⟫_ℝ < 0 then 0
      else if 0 < ⟪gv, gw⟫_ℝ ∧ agaR1 gv gw w ν < agaR2 gv gw w ν then
        (agaR1 gv gw w ν + agaR2 gv gw w ν) / 2
      else agaR3 gv gw w ν lr := rfl

@[simp, grind =] theorem agaGamma_of_inner_neg {gv gw : E} {w ν lr : ℝ} (h : ⟪gv, gw⟫_ℝ < 0) :
    agaGamma gv gw w ν lr = 0 := by simp [agaGamma_def, h]

@[simp, grind =] theorem agaGamma_of_inner_pos_of_lt {gv gw : E} {w ν lr : ℝ}
    (hpos : 0 < ⟪gv, gw⟫_ℝ) (hlt : agaR1 gv gw w ν < agaR2 gv gw w ν) :
    agaGamma gv gw w ν lr = (agaR1 gv gw w ν + agaR2 gv gw w ν) / 2 := by
  simp [agaGamma_def, not_lt.mpr hpos.le, hpos, hlt]

@[simp, grind =] theorem agaGamma_of_inner_eq_zero {gv gw : E} {w ν lr : ℝ} (h : ⟪gv, gw⟫_ℝ = 0) :
    agaGamma gv gw w ν lr = agaR3 gv gw w ν lr := by simp [agaGamma_def, h]

/-- The third AGA weight `agaR3` equals the unclamped CONGA weight `congaGammaRaw` at full
one-step violation reduction `μ = 1`. -/
theorem agaR3_eq_congaGammaRaw_one (gv gw : E) (w ν lr : ℝ) :
    agaR3 gv gw w ν lr = congaGammaRaw gv gw w ν 1 lr := by
  rw [agaR3_def, congaGammaRaw_def, one_mul]

/-- **First-order improvement in AGA Branch 1**: when `⟪gv, gw⟫_ℝ < 0` and `0 < lr`, the AGA
displacement `Δx = -lr • (-gv + (agaGamma gv gw w ν lr * w ^ (ν - 1)) • gw)` strictly decreases the
linearized constraint (`⟪Δx, gw⟫_ℝ < 0`) and strictly increases the linearized objective
(`0 < ⟪Δx, gv⟫_ℝ`). -/
theorem aga_branch1_improvement {gv gw : E} {w ν lr : ℝ}
    (hinner : ⟪gv, gw⟫_ℝ < 0) (hlr : 0 < lr) :
    let Δx := -lr • (-gv + (agaGamma gv gw w ν lr * w ^ (ν - 1)) • gw)
    ⟪Δx, gw⟫_ℝ < 0 ∧ 0 < ⟪Δx, gv⟫_ℝ := by
  have hgv : gv ≠ 0 := fun h ↦ by simp [h] at hinner
  have hdx : -lr • (-gv + (agaGamma gv gw w ν lr * w ^ (ν - 1)) • gw) = lr • gv := by
    rw [agaGamma_of_inner_neg hinner, zero_mul, zero_smul, add_zero, neg_smul, smul_neg, neg_neg]
  refine ⟨?_, ?_⟩
  · rw [hdx, inner_smul_left, RCLike.conj_to_real]
    exact mul_neg_of_pos_of_neg hlr hinner
  · rw [hdx, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    exact mul_pos hlr (pow_pos (norm_pos_iff.mpr hgv) 2)

/-- **Exact characterization of simultaneous first-order improvement when `0 < ⟪gv, gw⟫_ℝ`**: for
`0 < w` and `0 < lr`, a penalty weight `γ` yields both `⟪Δx, gw⟫_ℝ < 0` and `0 < ⟪Δx, gv⟫_ℝ` along
`Δx = -lr • (-gv + (γ * w ^ (ν - 1)) • gw)` if and only if `γ ∈ (agaR1 gv gw w ν, agaR2 gv gw w ν)`.
-/
theorem aga_simultaneous_improvement_iff {gv gw : E} {w ν lr γ : ℝ}
    (hw : 0 < w) (hlr : 0 < lr) (hinner : 0 < ⟪gv, gw⟫_ℝ) :
    (let Δx := -lr • (-gv + (γ * w ^ (ν - 1)) • gw);
      ⟪Δx, gw⟫_ℝ < 0 ∧ 0 < ⟪Δx, gv⟫_ℝ) ↔
      agaR1 gv gw w ν < γ ∧ γ < agaR2 gv gw w ν := by
  have hgw : gw ≠ 0 := fun h ↦ by simp [h] at hinner
  have hp : 0 < w ^ (ν - 1) := Real.rpow_pos_of_pos hw (ν - 1)
  have hD1 : 0 < w ^ (ν - 1) * ‖gw‖ ^ 2 := mul_pos hp (pow_pos (norm_pos_iff.mpr hgw) 2)
  have hD2 : 0 < w ^ (ν - 1) * ⟪gv, gw⟫_ℝ := mul_pos hp hinner
  have hgw_inner :
      ⟪-lr • (-gv + (γ * w ^ (ν - 1)) • gw), gw⟫_ℝ =
        lr * (⟪gv, gw⟫_ℝ - γ * (w ^ (ν - 1) * ‖gw‖ ^ 2)) := by
    rw [neg_smul, inner_neg_left, inner_smul_left, RCLike.conj_to_real, inner_penalized_dir_eq]
    ring
  have hgv_inner :
      ⟪-lr • (-gv + (γ * w ^ (ν - 1)) • gw), gv⟫_ℝ =
        lr * (‖gv‖ ^ 2 - γ * (w ^ (ν - 1) * ⟪gv, gw⟫_ℝ)) := by
    rw [neg_smul, inner_neg_left, inner_smul_left, RCLike.conj_to_real, inner_add_left,
      inner_neg_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      real_inner_comm gv gw]
    ring
  dsimp only
  rw [hgw_inner, hgv_inner, agaR1_def, agaR2_def, div_lt_iff₀ hD1, lt_div_iff₀ hD2]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩

/-- **First-order improvement in AGA Branch 2**: when `0 < w`, `0 < lr`, `0 < ⟪gv, gw⟫_ℝ`, and
`agaR1 gv gw w ν < agaR2 gv gw w ν`, the midpoint weight `agaGamma` achieves simultaneous strict
first-order decrease of `w` and increase of `v`. -/
theorem aga_branch2_improvement {gv gw : E} {w ν lr : ℝ}
    (hw : 0 < w) (hlr : 0 < lr) (hinner : 0 < ⟪gv, gw⟫_ℝ)
    (hlt : agaR1 gv gw w ν < agaR2 gv gw w ν) :
    let Δx := -lr • (-gv + (agaGamma gv gw w ν lr * w ^ (ν - 1)) • gw)
    ⟪Δx, gw⟫_ℝ < 0 ∧ 0 < ⟪Δx, gv⟫_ℝ := by
  dsimp only
  rw [agaGamma_of_inner_pos_of_lt hinner hlt]
  exact (aga_simultaneous_improvement_iff hw hlr hinner).mpr
    ⟨left_lt_add_div_two.mpr hlt, add_div_two_lt_right.mpr hlt⟩

/-- **Cauchy–Schwarz inequality for AGA thresholds**: whenever `0 < w` and `0 < ⟪gv, gw⟫_ℝ`,
`agaR1 gv gw w ν ≤ agaR2 gv gw w ν`. -/
theorem agaR1_le_agaR2 {gv gw : E} {w ν : ℝ} (hw : 0 < w) (hinner : 0 < ⟪gv, gw⟫_ℝ) :
    agaR1 gv gw w ν ≤ agaR2 gv gw w ν := by
  have hgw : gw ≠ 0 := fun h ↦ by simp [h] at hinner
  have hp : 0 < w ^ (ν - 1) := Real.rpow_pos_of_pos hw (ν - 1)
  have hD1 : 0 < w ^ (ν - 1) * ‖gw‖ ^ 2 := mul_pos hp (pow_pos (norm_pos_iff.mpr hgw) 2)
  have hD2 : 0 < w ^ (ν - 1) * ⟪gv, gw⟫_ℝ := mul_pos hp hinner
  rw [agaR1_def, agaR2_def, div_le_div_iff₀ hD1 hD2]
  have hcs : ⟪gv, gw⟫_ℝ ^ 2 ≤ (‖gv‖ * ‖gw‖) ^ 2 :=
    pow_le_pow_left₀ hinner.le (real_inner_le_norm gv gw) 2
  nlinarith

/-- **Cauchy–Schwarz equality / positive collinearity characterization for AGA thresholds**: when
`0 < w` and `0 < ⟪gv, gw⟫_ℝ`, `agaR1 gv gw w ν = agaR2 gv gw w ν` holds if and only if `gv` is a
strictly positive scalar multiple of `gw`. -/
theorem agaR1_eq_agaR2_iff {gv gw : E} {w ν : ℝ} (hw : 0 < w) (hinner : 0 < ⟪gv, gw⟫_ℝ) :
    agaR1 gv gw w ν = agaR2 gv gw w ν ↔ ∃ c : ℝ, 0 < c ∧ gv = c • gw := by
  have hgw : gw ≠ 0 := fun h ↦ by simp [h] at hinner
  have hp : 0 < w ^ (ν - 1) := Real.rpow_pos_of_pos hw (ν - 1)
  have hgw_sq : 0 < ‖gw‖ ^ 2 := pow_pos (norm_pos_iff.mpr hgw) 2
  have hD1 : 0 < w ^ (ν - 1) * ‖gw‖ ^ 2 := mul_pos hp hgw_sq
  have hD2 : 0 < w ^ (ν - 1) * ⟪gv, gw⟫_ℝ := mul_pos hp hinner
  constructor
  · intro heq
    rw [agaR1_def, agaR2_def, div_eq_div_iff hD1.ne' hD2.ne'] at heq
    have hsq_eq : ⟪gv, gw⟫_ℝ ^ 2 = ‖gv‖ ^ 2 * ‖gw‖ ^ 2 :=
      mul_left_cancel₀ hp.ne' (by linarith)
    let c := ⟪gv, gw⟫_ℝ / ‖gw‖ ^ 2
    refine ⟨c, div_pos hinner hgw_sq, ?_⟩
    have hproj_norm : ‖gv - c • gw‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right, inner_smul_right,
        inner_tangent_proj_eq_zero, mul_zero, sub_zero, inner_sub_left, inner_smul_left,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm gv gw]
      calc ‖gv‖ ^ 2 - (⟪gv, gw⟫_ℝ / ‖gw‖ ^ 2) * ⟪gv, gw⟫_ℝ
          = ‖gv‖ ^ 2 - ⟪gv, gw⟫_ℝ ^ 2 / ‖gw‖ ^ 2 := by ring
        _ = ‖gv‖ ^ 2 - (‖gv‖ ^ 2 * ‖gw‖ ^ 2) / ‖gw‖ ^ 2 := by rw [hsq_eq]
        _ = 0 := by rw [mul_div_cancel_right₀ _ hgw_sq.ne', sub_self]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hproj_norm))
  · rintro ⟨c, hc, rfl⟩
    have hnorm_c : ‖c • gw‖ ^ 2 = c ^ 2 * ‖gw‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
    have hinner_c : ⟪c • gw, gw⟫_ℝ = c * ‖gw‖ ^ 2 := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    rw [agaR1_def, agaR2_def, hnorm_c, hinner_c]
    have hc_ne : c ≠ 0 := hc.ne'
    have hp_ne : w ^ (ν - 1) ≠ 0 := hp.ne'
    have hgw_ne : ‖gw‖ ^ 2 ≠ 0 := hgw_sq.ne'
    field_simp

private lemma exists_pos_smul_iff_exists_smul {gv gw : E} (hinner : 0 < ⟪gv, gw⟫_ℝ) :
    (∃ c : ℝ, 0 < c ∧ gv = c • gw) ↔ ∃ c : ℝ, gv = c • gw := by
  refine ⟨fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩, ?_⟩
  rintro ⟨c, rfl⟩
  refine ⟨c, ?_, rfl⟩
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hinner
  by_contra hc_nonpos
  push Not at hc_nonpos
  linarith [mul_nonpos_of_nonpos_of_nonneg hc_nonpos (sq_nonneg ‖gw‖)]

/-- **Strict AGA interval characterization**: when `0 < w` and `0 < ⟪gv, gw⟫_ℝ`, the strict
inequality `agaR1 gv gw w ν < agaR2 gv gw w ν` holds if and only if `gv` is not collinear with
`gw` (`¬ ∃ c : ℝ, gv = c • gw`). -/
theorem agaR1_lt_agaR2_iff {gv gw : E} {w ν : ℝ} (hw : 0 < w) (hinner : 0 < ⟪gv, gw⟫_ℝ) :
    agaR1 gv gw w ν < agaR2 gv gw w ν ↔ ¬ ∃ c : ℝ, gv = c • gw := by
  rw [lt_iff_le_and_ne, and_iff_right (agaR1_le_agaR2 hw hinner), Ne, agaR1_eq_agaR2_iff hw hinner,
    exists_pos_smul_iff_exists_smul hinner]

/-- Whenever `0 < w`, `0 < ⟪gv, gw⟫_ℝ`, and `gv` is not collinear with `gw`, `agaGamma` selects the
midpoint `(agaR1 + agaR2) / 2` (Branch 2). -/
theorem agaGamma_eq_avg_of_not_collinear {gv gw : E} {w ν lr : ℝ}
    (hw : 0 < w) (hinner : 0 < ⟪gv, gw⟫_ℝ) (hncol : ¬ ∃ c : ℝ, gv = c • gw) :
    agaGamma gv gw w ν lr = (agaR1 gv gw w ν + agaR2 gv gw w ν) / 2 :=
  agaGamma_of_inner_pos_of_lt hinner ((agaR1_lt_agaR2_iff hw hinner).mpr hncol)

/-- Whenever `0 < w`, `gw ≠ 0`, and `gv = c • gw` with `c > 0`, `agaGamma` falls through to the
collinear fallback weight `agaR3` (Branch 3). -/
theorem agaGamma_eq_agaR3_of_collinear {gv gw : E} {w ν lr : ℝ}
    (hw : 0 < w) (hgw : gw ≠ 0) (hcol : ∃ c : ℝ, 0 < c ∧ gv = c • gw) :
    agaGamma gv gw w ν lr = agaR3 gv gw w ν lr := by
  rcases hcol with ⟨c, hc, hgv_eq⟩
  have hinner : 0 < ⟪gv, gw⟫_ℝ := by
    rw [hgv_eq, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    exact mul_pos hc (pow_pos (norm_pos_iff.mpr hgw) 2)
  have heq : agaR1 gv gw w ν = agaR2 gv gw w ν :=
    (agaR1_eq_agaR2_iff hw hinner).mpr ⟨c, hc, hgv_eq⟩
  simp [agaGamma_def, not_lt.mpr hinner.le, heq]

/-- Under `0 < w`, `0 < ⟪gv, gw⟫_ℝ`, and non-coincidence `(agaR1 + agaR2) / 2 ≠ agaR3`, `agaGamma`
equals `agaR3` if and only if `gv` is a strictly positive scalar multiple of `gw`. -/
theorem agaGamma_eq_agaR3_of_pos_inner_iff {gv gw : E} {w ν lr : ℝ}
    (hw : 0 < w) (hinner : 0 < ⟪gv, gw⟫_ℝ)
    (hne : (agaR1 gv gw w ν + agaR2 gv gw w ν) / 2 ≠ agaR3 gv gw w ν lr) :
    agaGamma gv gw w ν lr = agaR3 gv gw w ν lr ↔ ∃ c : ℝ, 0 < c ∧ gv = c • gw := by
  have hgw : gw ≠ 0 := fun h ↦ by simp [h] at hinner
  refine ⟨fun hgamma ↦ ?_, agaGamma_eq_agaR3_of_collinear hw hgw⟩
  by_contra hnot
  have hncol : ¬ ∃ c : ℝ, gv = c • gw :=
    mt (exists_pos_smul_iff_exists_smul hinner).mpr hnot
  rw [agaGamma_eq_avg_of_not_collinear hw hinner hncol] at hgamma
  exact hne hgamma

end AgaInnerProduct

/-! ### 3. Exponential Moving Average (EMA) Gradient Smoothing -/

section EmaModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Single exponential moving average (EMA) smoothing step `β • V + (1 - β) • g`. -/
def emaStep (β : ℝ) (V g : E) : E := β • V + (1 - β) • g

theorem emaStep_def (β : ℝ) (V g : E) : emaStep β V g = β • V + (1 - β) • g := rfl

@[simp, grind =] theorem emaStep_zero (V g : E) : emaStep 0 V g = g := by simp [emaStep_def]

@[simp, grind =] theorem emaStep_one (V g : E) : emaStep 1 V g = V := by simp [emaStep_def]

@[simp, grind =] theorem emaStep_self (β : ℝ) (g : E) : emaStep β g g = g := by
  rw [emaStep_def, ← add_smul, add_sub_cancel, one_smul]

/-- Iterated EMA trajectory starting from `V₀` driven by gradient sequence `g : ℕ → E`:
`emaSeq β V₀ g 0 = V₀` and `emaSeq β V₀ g (k + 1) = emaStep β (emaSeq β V₀ g k) (g k)`. -/
def emaSeq (β : ℝ) (V₀ : E) (g : ℕ → E) : ℕ → E
  | 0 => V₀
  | k + 1 => emaStep β (emaSeq β V₀ g k) (g k)

@[simp, grind =] theorem emaSeq_zero (β : ℝ) (V₀ : E) (g : ℕ → E) : emaSeq β V₀ g 0 = V₀ := rfl

@[simp, grind =] theorem emaSeq_succ (β : ℝ) (V₀ : E) (g : ℕ → E) (k : ℕ) :
    emaSeq β V₀ g (k + 1) = emaStep β (emaSeq β V₀ g k) (g k) := rfl

/-- Closed-form geometric-series expansion of `emaSeq` at horizon `K`. -/
theorem emaSeq_eq_geom_sum (β : ℝ) (V₀ : E) (g : ℕ → E) (K : ℕ) :
    emaSeq β V₀ g K =
      β ^ K • V₀ + ∑ j ∈ Finset.range K, ((1 - β) * β ^ (K - 1 - j)) • g j := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [emaSeq_succ, emaStep_def, ih, smul_add, smul_smul, ← pow_succ', Finset.smul_sum]
    have hsum :
        ∑ j ∈ Finset.range k, β • (((1 - β) * β ^ (k - 1 - j)) • g j) =
          ∑ j ∈ Finset.range k, ((1 - β) * β ^ (k - j)) • g j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hexp : k - j = (k - 1 - j) + 1 := by omega
      rw [smul_smul, hexp, pow_succ]
      ring_nf
    rw [hsum, Finset.sum_range_succ]
    simp [add_assoc]

/-- The initial-state weight `β ^ K` and step weights `(1 - β) * β ^ (K - 1 - j)` of `emaSeq` sum
identically to `1` for every `β : ℝ` and `K : ℕ`. -/
theorem ema_weights_sum_eq_one (β : ℝ) (K : ℕ) :
    β ^ K + ∑ j ∈ Finset.range K, (1 - β) * β ^ (K - 1 - j) = 1 := by
  have h := emaSeq_eq_geom_sum (E := ℝ) β 1 (fun _ ↦ 1) K
  have hconst : ∀ n, emaSeq (E := ℝ) β 1 (fun _ ↦ 1) n = 1 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ m ihm => rw [emaSeq_succ, ihm, emaStep_self]
  simpa [hconst K] using h.symm

/-- Error recurrence for `emaSeq` along a constant target vector `g₀`:
`emaSeq β V₀ (fun _ ↦ g₀) K - g₀ = β ^ K • (V₀ - g₀)`. -/
theorem emaSeq_const_sub (β : ℝ) (V₀ g₀ : E) (K : ℕ) :
    emaSeq β V₀ (fun _ ↦ g₀) K - g₀ = β ^ K • (V₀ - g₀) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hstep :
        emaStep β (emaSeq β V₀ (fun _ ↦ g₀) k) g₀ - g₀ =
          β • (emaSeq β V₀ (fun _ ↦ g₀) k - g₀) := by
      rw [emaStep_def, sub_smul, one_smul, smul_sub]
      abel
    rw [emaSeq_succ, hstep, ih, smul_smul, ← pow_succ']

end EmaModule

section EmaNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Norm-envelope stability of EMA**: when `β ∈ [0, 1]`, `‖V₀‖ ≤ M`, and `‖g j‖ ≤ M` for all
`j < K`, the smoothed vector satisfies `‖emaSeq β V₀ g K‖ ≤ M`. -/
theorem norm_emaSeq_le {β M : ℝ} {V₀ : E} {g : ℕ → E} {K : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hV₀ : ‖V₀‖ ≤ M) (hg : ∀ j < K, ‖g j‖ ≤ M) :
    ‖emaSeq β V₀ g K‖ ≤ M := by
  induction K with
  | zero => simpa using hV₀
  | succ k ih =>
    rw [emaSeq_succ, emaStep_def]
    calc ‖β • emaSeq β V₀ g k + (1 - β) • g k‖
        ≤ ‖β • emaSeq β V₀ g k‖ + ‖(1 - β) • g k‖ := norm_add_le _ _
      _ = β * ‖emaSeq β V₀ g k‖ + (1 - β) * ‖g k‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0,
            Real.norm_of_nonneg (sub_nonneg.mpr hβ1)]
      _ ≤ β * M + (1 - β) * M :=
          add_le_add
            (mul_le_mul_of_nonneg_left (ih fun j hj ↦ hg j (Nat.lt_succ_of_lt hj)) hβ0)
            (mul_le_mul_of_nonneg_left (hg k (Nat.lt_succ_self k)) (sub_nonneg.mpr hβ1))
      _ = M := by ring

/-- When `β ∈ [0, 1)`, the EMA sequence driven by a constant vector `g₀` converges to `g₀` from any
initial state `V₀`. -/
theorem tendsto_emaSeq_const {β : ℝ} (V₀ g₀ : E) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Tendsto (emaSeq β V₀ (fun _ ↦ g₀)) atTop (𝓝 g₀) := by
  have heq : emaSeq β V₀ (fun _ ↦ g₀) = fun K ↦ g₀ + β ^ K • (V₀ - g₀) := by
    ext K
    rw [← emaSeq_const_sub, add_sub_cancel]
  rw [heq]
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).smul_const (V₀ - g₀)).const_add g₀

end EmaNormed

/-! ### 4. Two-Dimensional Circular Continuous Benchmark Problem -/

section CircleBenchmark

/-- Center `(1, 1)` of the circular constraint disk in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circleBenchCenter : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

theorem circleBenchCenter_def : circleBenchCenter = WithLp.toLp 2 ![1, 1] := rfl

@[simp, grind =] theorem circleBenchCenter_ofLp_zero : circleBenchCenter.ofLp 0 = 1 := rfl
@[simp, grind =] theorem circleBenchCenter_ofLp_one : circleBenchCenter.ofLp 1 = 1 := rfl

/-- Benchmark objective $v(x, y) = x^2 + y^2$ on `EuclideanSpace ℝ (Fin 2)`. -/
def circleBenchObj (p : EuclideanSpace ℝ (Fin 2)) : ℝ := (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2

theorem circleBenchObj_def (p : EuclideanSpace ℝ (Fin 2)) :
    circleBenchObj p = (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 := rfl

/-- Benchmark inequality constraint $w(x, y) = (x - 1)^2 + (y - 1)^2 - 1$ on
`EuclideanSpace ℝ (Fin 2)`, with feasible disk `{p | circleBenchConstr p ≤ 0}`. -/
def circleBenchConstr (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p.ofLp 0 - 1) ^ 2 + (p.ofLp 1 - 1) ^ 2 - 1

theorem circleBenchConstr_def (p : EuclideanSpace ℝ (Fin 2)) :
    circleBenchConstr p = (p.ofLp 0 - 1) ^ 2 + (p.ofLp 1 - 1) ^ 2 - 1 := rfl

/-- Unique global maximizer $(1 + \sqrt{2}/2, 1 + \sqrt{2}/2)$ of `circleBenchObj` over the
feasible disk `{p | circleBenchConstr p ≤ 0}`. -/
noncomputable def circleBenchOpt : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 + Real.sqrt 2 / 2, 1 + Real.sqrt 2 / 2]

theorem circleBenchOpt_def :
    circleBenchOpt = WithLp.toLp 2 ![1 + Real.sqrt 2 / 2, 1 + Real.sqrt 2 / 2] := rfl

@[simp, grind =]
theorem circleBenchOpt_ofLp_zero : circleBenchOpt.ofLp 0 = 1 + Real.sqrt 2 / 2 := rfl
@[simp, grind =]
theorem circleBenchOpt_ofLp_one : circleBenchOpt.ofLp 1 = 1 + Real.sqrt 2 / 2 := rfl

private lemma inner_fin2_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫_ℝ = p.ofLp 0 * q.ofLp 0 + p.ofLp 1 * q.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- `circleBenchObj p` equals the squared Euclidean norm `‖p‖ ^ 2`. -/
theorem circleBenchObj_eq_norm_sq (p : EuclideanSpace ℝ (Fin 2)) :
    circleBenchObj p = ‖p‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2_eq, circleBenchObj_def, sq, sq]

/-- `circleBenchConstr p` equals `‖p - circleBenchCenter‖ ^ 2 - 1`. -/
theorem circleBenchConstr_eq_norm_sub_sq (p : EuclideanSpace ℝ (Fin 2)) :
    circleBenchConstr p = ‖p - circleBenchCenter‖ ^ 2 - 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2_eq, circleBenchConstr_def]
  simp [sq]

private lemma hasGradientAt_norm_sq_hilbert {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (p : F) :
    HasGradientAt (fun x : F ↦ ‖x‖ ^ 2) ((2 : ℝ) • p) p := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hident :
      (fun h : F ↦ ‖p + h‖ ^ 2 - ‖p‖ ^ 2 - (InnerProductSpace.toDual ℝ F ((2 : ℝ) • p)) h) =
        fun h : F ↦ ‖h‖ ^ 2 := by
    ext h
    rw [InnerProductSpace.toDual_apply_apply, norm_add_sq_real, inner_smul_left,
      RCLike.conj_to_real]
    ring
  rw [hident]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : F) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

/-- Exact Riesz gradient of `circleBenchObj` at `p`:
`HasGradientAt circleBenchObj ((2 : ℝ) • p) p`. -/
theorem hasGradientAt_circleBenchObj (p : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt circleBenchObj ((2 : ℝ) • p) p := by
  have heq : circleBenchObj = fun x ↦ ‖x‖ ^ 2 := funext circleBenchObj_eq_norm_sq
  rw [heq]
  exact hasGradientAt_norm_sq_hilbert p

/-- Exact Riesz gradient of `circleBenchConstr` at `p`:
`HasGradientAt circleBenchConstr ((2 : ℝ) • (p - circleBenchCenter)) p`. -/
theorem hasGradientAt_circleBenchConstr (p : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt circleBenchConstr ((2 : ℝ) • (p - circleBenchCenter)) p := by
  have heq : circleBenchConstr = fun x ↦ ‖x - circleBenchCenter‖ ^ 2 - 1 :=
    funext circleBenchConstr_eq_norm_sub_sq
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        ((2 : ℝ) • (p - circleBenchCenter)))
      (p - circleBenchCenter) :=
    (hasGradientAt_norm_sq_hilbert (p - circleBenchCenter)).hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - circleBenchCenter)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) p :=
    (hasFDerivAt_id p).sub_const circleBenchCenter
  simpa using (h1.comp p h2).sub_const 1

@[simp, grind =]
theorem gradient_circleBenchObj (p : EuclideanSpace ℝ (Fin 2)) :
    gradient circleBenchObj p = (2 : ℝ) • p :=
  (hasGradientAt_circleBenchObj p).gradient

@[simp, grind =]
theorem gradient_circleBenchConstr (p : EuclideanSpace ℝ (Fin 2)) :
    gradient circleBenchConstr p = (2 : ℝ) • (p - circleBenchCenter) :=
  (hasGradientAt_circleBenchConstr p).gradient

/-- The feasible set `{p | circleBenchConstr p ≤ 0}` is the closed Euclidean unit disk centered at
`circleBenchCenter`. -/
theorem setOf_circleBenchConstr_nonpos_eq_closedBall :
    {p : EuclideanSpace ℝ (Fin 2) | circleBenchConstr p ≤ 0} =
      Metric.closedBall circleBenchCenter 1 := by
  ext p
  rw [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, circleBenchConstr_eq_norm_sub_sq,
    sub_nonpos]
  refine ⟨fun h ↦ ?_, fun h ↦ by nlinarith [norm_nonneg (p - circleBenchCenter)]⟩
  nlinarith [norm_nonneg (p - circleBenchCenter)]

/-- The feasible disk `{p | circleBenchConstr p ≤ 0}` is convex. -/
theorem convex_circleBenchFeasible :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | circleBenchConstr p ≤ 0} := by
  rw [setOf_circleBenchConstr_nonpos_eq_closedBall]
  exact convex_closedBall circleBenchCenter 1

/-- The feasible disk `{p | circleBenchConstr p ≤ 0}` is compact. -/
theorem isCompact_circleBenchFeasible :
    IsCompact {p : EuclideanSpace ℝ (Fin 2) | circleBenchConstr p ≤ 0} := by
  rw [setOf_circleBenchConstr_nonpos_eq_closedBall]
  exact isCompact_closedBall circleBenchCenter 1

/-- `circleBenchOpt` lies on the constraint boundary `circleBenchConstr circleBenchOpt = 0`. -/
@[simp, grind =]
theorem circleBenchConstr_circleBenchOpt : circleBenchConstr circleBenchOpt = 0 := by
  rw [circleBenchConstr_def, circleBenchOpt_ofLp_zero, circleBenchOpt_ofLp_one]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Objective value at `circleBenchOpt`: `circleBenchObj circleBenchOpt = 3 + 2 * Real.sqrt 2`. -/
@[simp, grind =]
theorem circleBenchObj_circleBenchOpt :
    circleBenchObj circleBenchOpt = 3 + 2 * Real.sqrt 2 := by
  rw [circleBenchObj_def, circleBenchOpt_ofLp_zero, circleBenchOpt_ofLp_one]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma circleBench_sos_identity (p : EuclideanSpace ℝ (Fin 2)) :
    3 + 2 * Real.sqrt 2 - circleBenchObj p =
      (1 + Real.sqrt 2) * (-circleBenchConstr p) +
        Real.sqrt 2 * ((p.ofLp 0 - (1 + Real.sqrt 2 / 2)) ^ 2 +
          (p.ofLp 1 - (1 + Real.sqrt 2 / 2)) ^ 2) := by
  rw [circleBenchObj_def, circleBenchConstr_def]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (p.ofLp 0 + p.ofLp 1 - 2 - Real.sqrt 2 / 2) * hsq

/-- **Global constrained upper bound on `circleBenchObj`**: for every feasible point `p` with
`circleBenchConstr p ≤ 0`, `circleBenchObj p ≤ 3 + 2 * Real.sqrt 2`. -/
theorem circleBenchObj_le_of_constr_nonpos {p : EuclideanSpace ℝ (Fin 2)}
    (hp : circleBenchConstr p ≤ 0) :
    circleBenchObj p ≤ 3 + 2 * Real.sqrt 2 := by
  have hsos := circleBench_sos_identity p
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_nonneg : 0 ≤ (p.ofLp 0 - (1 + Real.sqrt 2 / 2)) ^ 2 +
      (p.ofLp 1 - (1 + Real.sqrt 2 / 2)) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hterm1 : 0 ≤ (1 + Real.sqrt 2) * (-circleBenchConstr p) :=
    mul_nonneg (by linarith) (neg_nonneg.mpr hp)
  have hterm2 : 0 ≤ Real.sqrt 2 * ((p.ofLp 0 - (1 + Real.sqrt 2 / 2)) ^ 2 +
      (p.ofLp 1 - (1 + Real.sqrt 2 / 2)) ^ 2) :=
    mul_nonneg hsqrt.le hsq_nonneg
  linarith

/-- **Unique global constrained maximizer of the circular benchmark**: a point `p` is feasible and
attains the global maximum `3 + 2 * Real.sqrt 2` if and only if `p = circleBenchOpt`. -/
theorem circleBenchConstr_nonpos_and_obj_eq_iff (p : EuclideanSpace ℝ (Fin 2)) :
    circleBenchConstr p ≤ 0 ∧ circleBenchObj p = 3 + 2 * Real.sqrt 2 ↔ p = circleBenchOpt := by
  constructor
  · rintro ⟨hp, hobj⟩
    have hsos := circleBench_sos_identity p
    rw [hobj, sub_self] at hsos
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hterm1 : 0 ≤ (1 + Real.sqrt 2) * (-circleBenchConstr p) :=
      mul_nonneg (by linarith) (neg_nonneg.mpr hp)
    have hsq0 : 0 ≤ (p.ofLp 0 - (1 + Real.sqrt 2 / 2)) ^ 2 := sq_nonneg _
    have hsq1 : 0 ≤ (p.ofLp 1 - (1 + Real.sqrt 2 / 2)) ^ 2 := sq_nonneg _
    have hsum_zero :
        (p.ofLp 0 - (1 + Real.sqrt 2 / 2)) ^ 2 + (p.ofLp 1 - (1 + Real.sqrt 2 / 2)) ^ 2 = 0 := by
      have hprod_le :
          Real.sqrt 2 * ((p.ofLp 0 - (1 + Real.sqrt 2 / 2)) ^ 2 +
            (p.ofLp 1 - (1 + Real.sqrt 2 / 2)) ^ 2) ≤ 0 := by linarith
      have hle : (p.ofLp 0 - (1 + Real.sqrt 2 / 2)) ^ 2 +
          (p.ofLp 1 - (1 + Real.sqrt 2 / 2)) ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right hprod_le hsqrt
      linarith
    have hx : p.ofLp 0 = 1 + Real.sqrt 2 / 2 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hy : p.ofLp 1 = 1 + Real.sqrt 2 / 2 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    ext i
    fin_cases i
    · exact hx
    · exact hy
  · rintro rfl
    exact ⟨circleBenchConstr_circleBenchOpt.le, circleBenchObj_circleBenchOpt⟩

/-- **Concrete witness on the circular benchmark for the unscaled penalty-weight discrepancy**: at
`p = (3, 1)` with `lr = 1 / 10`, `μ = 1 / 2`, and `ν = 2`, `0 < circleBenchObj p`,
`0 < circleBenchConstr p`, and `gradient circleBenchConstr p ≠ 0`, yet the unscaled penalty weight
yields linearized violation `57 / 20 ≠ 3 / 2 = (1 - μ) * circleBenchConstr p`, whereas
`congaGamma` achieves `(1 - μ) * circleBenchConstr p = 3 / 2` exactly. -/
theorem erratum_eq6_eq9_counterexample :
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
    let gv := gradient circleBenchObj p
    let gw := gradient circleBenchConstr p
    let w := circleBenchConstr p
    let lr : ℝ := 1 / 10
    let μ : ℝ := 1 / 2
    let ν : ℝ := 2
    let γUnscaled := max 0 ((⟪gv, gw⟫_ℝ + μ * w) / (w ^ (ν - 1) * ‖gw‖ ^ 2))
    0 < circleBenchObj p ∧ 0 < w ∧ gw ≠ 0 ∧
      w - lr * ⟪congaDirection gv gw w γUnscaled ν, gw⟫_ℝ = 57 / 20 ∧
      (1 - μ) * w = 3 / 2 ∧
      w - lr * ⟪congaDirection gv gw w γUnscaled ν, gw⟫_ℝ ≠ (1 - μ) * w ∧
      w - lr * ⟪congaDirection gv gw w (congaGamma gv gw w ν μ lr) ν, gw⟫_ℝ = (1 - μ) * w := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
  have hp_obj : circleBenchObj p = 10 := by rw [circleBenchObj_def]; norm_num [p]
  have hp_w : circleBenchConstr p = 3 := by rw [circleBenchConstr_def]; norm_num [p]
  have hinner : ⟪gradient circleBenchObj p, gradient circleBenchConstr p⟫_ℝ = 24 := by
    rw [gradient_circleBenchObj, gradient_circleBenchConstr, inner_fin2_eq]; norm_num [p]
  have hgw_ne : gradient circleBenchConstr p ≠ 0 := fun h0 ↦ by simp [h0] at hinner
  have hw_pos : 0 < circleBenchConstr p := by linarith
  have hnum_unscaled : 0 ≤ ⟪gradient circleBenchObj p, gradient circleBenchConstr p⟫_ℝ +
      (1 / 2 : ℝ) * circleBenchConstr p := by linarith
  have hnum_scaled : 0 ≤ ⟪gradient circleBenchObj p, gradient circleBenchConstr p⟫_ℝ +
      (1 / 2 : ℝ) * circleBenchConstr p / (1 / 10 : ℝ) := by linarith
  have herr := (erratum_eq6_eq9_linearized_eq (gv := gradient circleBenchObj p)
    (ν := 2) (μ := 1 / 2) (lr := 1 / 10) hw_pos hgw_ne hnum_unscaled).1
  have hconga := conga_linearized_eq_of_nonneg (gv := gradient circleBenchObj p)
    (ν := 2) (μ := 1 / 2) (lr := 1 / 10) hw_pos (by norm_num) hgw_ne hnum_scaled
  refine ⟨by linarith, hw_pos, hgw_ne, ?_, by linarith, ?_, hconga⟩ <;>
    · rw [congaDirection_of_pos hw_pos, herr, hp_w]; norm_num

/-- **Concrete AGA Branch 2 witness on the circular benchmark**: at `p₁ = (3, 1)`, the constraint is
violated (`0 < circleBenchConstr p₁`), the gradients have positive inner product, and
`agaR1 < agaR2` so non-collinear Branch 2 is active for every exponent `ν : ℝ` and step size
`lr : ℝ`. -/
theorem circleBench_aga_branch2_witness (ν lr : ℝ) :
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
    let gv := gradient circleBenchObj p₁
    let gw := gradient circleBenchConstr p₁
    let w := circleBenchConstr p₁
    0 < w ∧ 0 < ⟪gv, gw⟫_ℝ ∧ agaR1 gv gw w ν < agaR2 gv gw w ν ∧
      agaGamma gv gw w ν lr = (agaR1 gv gw w ν + agaR2 gv gw w ν) / 2 := by
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
  have hw : 0 < circleBenchConstr p₁ := by rw [circleBenchConstr_def]; norm_num [p₁]
  have hinner : 0 < ⟪gradient circleBenchObj p₁, gradient circleBenchConstr p₁⟫_ℝ := by
    rw [gradient_circleBenchObj, gradient_circleBenchConstr, inner_fin2_eq]; norm_num [p₁]
  have hncol : ¬ ∃ c : ℝ, gradient circleBenchObj p₁ = c • gradient circleBenchConstr p₁ := by
    rintro ⟨c, hc⟩
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hc
    simp [gradient_circleBenchObj, gradient_circleBenchConstr, p₁] at h1
  have hlt := (agaR1_lt_agaR2_iff (ν := ν) hw hinner).mpr hncol
  exact ⟨hw, hinner, hlt, agaGamma_of_inner_pos_of_lt hinner hlt⟩

/-- **Concrete collinear AGA Branch 3 witness on the circular benchmark**: at `p₂ = (3, 3)`, the
constraint is violated (`0 < circleBenchConstr p₂`), the gradients are positively collinear
(`gv = (3 / 2) • gw`), `agaR1 = agaR2`, and collinear Branch 3 (`agaGamma = agaR3`) is active. -/
theorem circleBench_aga_branch3_collinear_witness (ν lr : ℝ) :
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]
    let gv := gradient circleBenchObj p₂
    let gw := gradient circleBenchConstr p₂
    let w := circleBenchConstr p₂
    0 < w ∧ 0 < ⟪gv, gw⟫_ℝ ∧ agaR1 gv gw w ν = agaR2 gv gw w ν ∧
      agaGamma gv gw w ν lr = agaR3 gv gw w ν lr := by
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]
  have hw : 0 < circleBenchConstr p₂ := by rw [circleBenchConstr_def]; norm_num [p₂]
  have hinner : 0 < ⟪gradient circleBenchObj p₂, gradient circleBenchConstr p₂⟫_ℝ := by
    rw [gradient_circleBenchObj, gradient_circleBenchConstr, inner_fin2_eq]; norm_num [p₂]
  have hgw_ne : gradient circleBenchConstr p₂ ≠ 0 := fun h0 ↦ by simp [h0] at hinner
  have hcol : ∃ c : ℝ, 0 < c ∧
      gradient circleBenchObj p₂ = c • gradient circleBenchConstr p₂ := by
    refine ⟨3 / 2, by norm_num, ?_⟩
    ext i
    fin_cases i <;>
      · simp only [gradient_circleBenchObj, gradient_circleBenchConstr, p₂, PiLp.smul_apply,
          PiLp.sub_apply, circleBenchCenter_def, smul_eq_mul]
        norm_num
  exact ⟨hw, hinner, (agaR1_eq_agaR2_iff hw hinner).mpr hcol,
    agaGamma_eq_agaR3_of_collinear hw hgw_ne hcol⟩

end CircleBenchmark

end Papers.arxiv_2401_06834
