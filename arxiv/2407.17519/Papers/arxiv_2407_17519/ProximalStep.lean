module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Klimza, Alexander Gasnikov, Fedor
   Stonyakin, Mohammad Alkousa, "Universal methods for variational inequalities: deterministic
   and stochastic cases", arXiv:2407.17519v2 (submitted 2024-07-17; updated 2024-10-03),
   https://arxiv.org/abs/2407.17519v2. Original paper copyright (c) 2024 Anton Klimza, Alexander
   Gasnikov, Fedor Stonyakin, and Mohammad Alkousa, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (formalization code licensed under
   Apache-2.0; see formalization.yaml); no endorsement by the original authors is implied. See
   Papers/arxiv_2407_17519/README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Proximal Subproblem, Step-Size Update, and Recurrence Estimates for Universal Mirror Prox

This module formalizes the core Euclidean proximal subproblem infrastructure, adaptive step-size
update, one-step Lyapunov and numerator estimates, mixed-power sequence recurrence bound, and
scalar Hölder-quadratic trade-off inequalities for the deterministic and stochastic Universal
Mirror Proximal (UMP) methods on $\mathbb{R}^n$. All results are proved under standard Lean
axioms.

## Main declarations

- **Proximal subproblem objective and strong convexity**:
  `proxSubproblemObj`, `proxSubproblemObj_def`, `proxSubproblemObj_apply`,
  `proxSubproblemObj_self_center`, `proxSubproblemObj_self_anchor`,
  `proxSubproblemObj_zero_weight`, `isMinOn_proxSubproblemObj_iff_anchor`,
  `proxSubproblemObj_affine_eq`, `strongConvexOn_proxSubproblemObj`,
  `strictConvexOn_proxSubproblemObj`, `strongConvexOn_proxSubproblemObj_operator`,
  `proxSubproblemObj_ge_add_half_norm_sq_of_isMinOn`,
  `inner_sub_le_of_isMinOn_proxSubproblemObj`,
  `inner_sub_le_of_isMinOn_proxSubproblemObj_self`.
- **Canonical Borel-measurable proximal minimizer**:
  `proxMin`, `proxMin_def`, `proxMin_of_pos`, `proxMin_of_nonpos`, `proxMin_mem`,
  `isMinOn_proxMin`, `proxMin_eq_of_isMinOn`, `proxMin_zero_vec`, `measurable_proxMin`,
  `measurable_proxMin_comp`.
- **Adaptive step-size update and one-step Lyapunov estimates**:
  `umpNextL`, `umpNextL_def`, `le_umpNextL`, `umpNextL_nonneg`, `umpNextL_pos`,
  `continuous_umpNextL`, `measurable_umpNextL`, `measurable_umpNextL_comp`,
  `umpNextL_sub_le_div_sq`, `umpNextL_sub_mul_half_sq_eq`,
  `ump_one_step_lyapunov_of_isMinOn`, `mul_umpNextL_sub_le_of_isMinOn`.
- **Mixed-power sequence recurrence and scalar Hölder-quadratic estimates**:
  `seq_le_rpow_sum_add_rpow_sum_add`, `seq_le_rpow_sum_add_rpow_sum_add_of_pos`,
  `two_mul_holder_sub_quad_le`, `two_mul_holder_add_noise_sub_quad_le`,
  `rpow_succ_sub_rpow_le`.

## Source correspondence

Read against `arXiv:2407.17519v2` (`cas-sc-template.tex`):
- Section 3, Equation (12) and Lemma 1 (lines 306–327):
  `proxSubproblemObj`, `proxSubproblemObj_affine_eq`, `strongConvexOn_proxSubproblemObj`,
  `strictConvexOn_proxSubproblemObj`, `strongConvexOn_proxSubproblemObj_operator`.
- Section 3, Equations (14), (15), (26), and (27) (lines 334–348 and 430–450):
  `proxSubproblemObj_ge_add_half_norm_sq_of_isMinOn`,
  `inner_sub_le_of_isMinOn_proxSubproblemObj`, `inner_sub_le_of_isMinOn_proxSubproblemObj_self`.
- Algorithm 1 (lines 297–298) and Algorithm 2 (lines 558–559) proximal subproblem argmin selector:
  `proxMin`, `proxMin_mem`, `isMinOn_proxMin`, `proxMin_eq_of_isMinOn`, `proxMin_zero_vec`,
  `measurable_proxMin`, `measurable_proxMin_comp`.
- Algorithm 1 line 4, Algorithm 2 line 4, Equation (21), and Equation (34)
  (lines 299, 397–403, 560, 575–581): `umpNextL`, `le_umpNextL`, `umpNextL_nonneg`,
  `umpNextL_sub_mul_half_sq_eq`, `ump_one_step_lyapunov_of_isMinOn`,
  `mul_umpNextL_sub_le_of_isMinOn`.
- Section 3.2, Lemma 3 (compiled third lemma, lines 610–664):
  `seq_le_rpow_sum_add_rpow_sum_add`, `seq_le_rpow_sum_add_rpow_sum_add_of_pos`.
- Section 3.1–3.2, Hölder-quadratic concave maximization and power-step estimates
  (lines 470–506 and 693–763): `two_mul_holder_sub_quad_le`,
  `two_mul_holder_add_noise_sub_quad_le`, `rpow_succ_sub_rpow_le`.
-/

@[expose] public section

open Filter Finset Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2407_17519

/-! ### Proximal subproblem objective and strong convexity -/

/-- Proximal subproblem objective `x ↦ ⟪v, x - w⟫_ℝ + (L / 2) * ‖z - x‖ ^ 2` on Euclidean space
`ℝ^n` associated with linear direction `v`, reference point `w`, proximal center `z`, and
regularization parameter `L`. -/
noncomputable def proxSubproblemObj {n : ℕ} (v w z : EuclideanSpace ℝ (Fin n)) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪v, x - w⟫_ℝ + (L / 2) * ‖z - x‖ ^ 2

/-- Definitional unfolding of `proxSubproblemObj`. -/
theorem proxSubproblemObj_def {n : ℕ} (v w z : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    proxSubproblemObj v w z L = fun x ↦ ⟪v, x - w⟫_ℝ + (L / 2) * ‖z - x‖ ^ 2 :=
  rfl

/-- Pointwise evaluation of `proxSubproblemObj`. -/
@[simp, grind =]
theorem proxSubproblemObj_apply {n : ℕ} (v w z : EuclideanSpace ℝ (Fin n)) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    proxSubproblemObj v w z L x = ⟪v, x - w⟫_ℝ + (L / 2) * ‖z - x‖ ^ 2 :=
  rfl

/-- Evaluation of `proxSubproblemObj` at the proximal center `z`. -/
@[grind =]
theorem proxSubproblemObj_self_center {n : ℕ} (v w z : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    proxSubproblemObj v w z L z = ⟪v, z - w⟫_ℝ := by
  simp [proxSubproblemObj_apply]

/-- Evaluation of `proxSubproblemObj` when `x = w = z`. -/
@[grind =]
theorem proxSubproblemObj_self_anchor {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    proxSubproblemObj v w w L w = 0 := by
  simp [proxSubproblemObj_apply]

/-- Evaluation of `proxSubproblemObj` at zero regularization weight `L = 0`. -/
@[grind =]
theorem proxSubproblemObj_zero_weight {n : ℕ} (v w z x : EuclideanSpace ℝ (Fin n)) :
    proxSubproblemObj v w z 0 x = ⟪v, x - w⟫_ℝ := by
  simp [proxSubproblemObj_apply]

private noncomputable def euclidHalfNormSq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

private lemma differentiableAt_euclidHalfNormSq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ euclidHalfNormSq x :=
  (hasFDerivAt_half_norm_sq x).differentiableAt

private lemma continuousOn_euclidHalfNormSq {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n))) :
    ContinuousOn euclidHalfNormSq Q := by
  change ContinuousOn (fun u : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) Q
  fun_prop

private lemma proxSubproblemObj_eq_bregmanProxObj_sub {n : ℕ}
    (v w z x : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    proxSubproblemObj v w z L x =
      Optimization.bregmanProxObj euclidHalfNormSq (innerSL ℝ v) L z x - ⟪v, w⟫_ℝ := by
  change ⟪v, x - w⟫_ℝ + (L / 2) * ‖z - x‖ ^ 2 =
    Optimization.bregmanProxObj (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (innerSL ℝ v) L z x - ⟪v, w⟫_ℝ
  rw [Optimization.bregmanProxObj_half_norm_sq, innerSL_apply_apply, inner_sub_right,
    norm_sub_rev z x]
  ring

private lemma isMinOn_proxSubproblemObj_iff_bregmanProxObj {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {v w z xStar : EuclideanSpace ℝ (Fin n)} {L : ℝ} :
    IsMinOn (proxSubproblemObj v w z L) Q xStar ↔
      IsMinOn (Optimization.bregmanProxObj euclidHalfNormSq (innerSL ℝ v) L z) Q xStar := by
  simp only [isMinOn_iff, proxSubproblemObj_eq_bregmanProxObj_sub, sub_le_sub_iff_right]

/-- Changing the reference vector `w` shifts `proxSubproblemObj` by an additive constant and
therefore preserves constrained minimizers on `Q`. -/
theorem isMinOn_proxSubproblemObj_iff_anchor {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (v w₁ w₂ z xStar : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    IsMinOn (proxSubproblemObj v w₁ z L) Q xStar ↔
      IsMinOn (proxSubproblemObj v w₂ z L) Q xStar := by
  rw [isMinOn_proxSubproblemObj_iff_bregmanProxObj, isMinOn_proxSubproblemObj_iff_bregmanProxObj]

/-- Exact affine-combination identity for `proxSubproblemObj`: for any `v, w, z, x, y` in `ℝ^n`
and scalars `L, α : ℝ`, the quadratic penalty produces the exact deficit
`-(L * α * (1 - α) / 2) * ‖x - y‖ ^ 2`. -/
theorem proxSubproblemObj_affine_eq {n : ℕ} (v w z x y : EuclideanSpace ℝ (Fin n)) (L α : ℝ) :
    proxSubproblemObj v w z L (α • x + (1 - α) • y) =
      α * proxSubproblemObj v w z L x + (1 - α) * proxSubproblemObj v w z L y -
        (L * α * (1 - α) / 2) * ‖x - y‖ ^ 2 := by
  simp only [proxSubproblemObj_apply]
  set a : EuclideanSpace ℝ (Fin n) := z - x
  set b : EuclideanSpace ℝ (Fin n) := z - y
  have hlin : α • x + (1 - α) • y - w = α • (x - w) + (1 - α) • (y - w) := by module
  have hdiff : z - (α • x + (1 - α) • y) = α • a + (1 - α) • b := by
    dsimp only [a, b]
    module
  have hxy : x - y = b - a := by
    dsimp only [a, b]
    abel
  rw [hlin, inner_add_right, inner_smul_right, inner_smul_right, hdiff, hxy, norm_add_sq_real,
    norm_sub_sq_real b a, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right, real_inner_comm b a]
  ring

/-- On any convex set `Q ⊆ ℝ^n`, `proxSubproblemObj v w z L` is `L`-strongly convex. -/
theorem strongConvexOn_proxSubproblemObj {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : Convex ℝ Q) (v w z : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    StrongConvexOn Q L (proxSubproblemObj v w z L) := by
  refine ⟨hQ, fun _ _ _ _ a b _ _ hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  rw [proxSubproblemObj_affine_eq]
  simp only [smul_eq_mul]
  exact le_of_eq (by ring)

/-- For positive regularization weight `0 < L`, `proxSubproblemObj v w z L` is strictly convex on
any convex set `Q ⊆ ℝ^n`. -/
theorem strictConvexOn_proxSubproblemObj {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : Convex ℝ Q) (v w z : EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL : 0 < L) :
    StrictConvexOn ℝ Q (proxSubproblemObj v w z L) :=
  (strongConvexOn_proxSubproblemObj hQ v w z L).strictConvexOn hL

/-- Operator specialization of `strongConvexOn_proxSubproblemObj`: for a convex set `Q ⊆ ℝ^n`,
an operator `g : ℝ^n → ℝ^n`, points `w, z ∈ ℝ^n`, and `L : ℝ`, the function
`x ↦ ⟪g w, x - w⟫_ℝ + (L / 2) * ‖z - x‖ ^ 2` is `L`-strongly convex on `Q`. -/
theorem strongConvexOn_proxSubproblemObj_operator {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex ℝ Q)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w z : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    StrongConvexOn Q L (proxSubproblemObj (g w) w z L) :=
  strongConvexOn_proxSubproblemObj hQ (g w) w z L

/-- Quadratic growth of `proxSubproblemObj` around a constrained minimizer `xStar ∈ Q` for
`0 ≤ L`: for every `y ∈ Q`,
`proxSubproblemObj v w z L xStar + (L / 2) * ‖y - xStar‖ ^ 2 ≤ proxSubproblemObj v w z L y`. -/
theorem proxSubproblemObj_ge_add_half_norm_sq_of_isMinOn {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {v w z xStar y : EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hQ : Convex ℝ Q) (hL : 0 ≤ L) (hxStar : xStar ∈ Q)
    (hmin : IsMinOn (proxSubproblemObj v w z L) Q xStar) (hy : y ∈ Q) :
    proxSubproblemObj v w z L xStar + (L / 2) * ‖y - xStar‖ ^ 2 ≤
      proxSubproblemObj v w z L y := by
  have hΦ_conv : ConvexOn ℝ Q euclidHalfNormSq :=
    strongConvexOn_zero.mp ((Optimization.strongConvexOn_half_norm_sq hQ).mono zero_le_one)
  have hmin_breg :
      IsMinOn (Optimization.bregmanProxObj euclidHalfNormSq (innerSL ℝ v) L z) Q xStar :=
    isMinOn_proxSubproblemObj_iff_bregmanProxObj.mp hmin
  have h3 := Optimization.bregman_three_point_prox_le hΦ_conv hL hxStar hy hmin_breg
    (differentiableAt_euclidHalfNormSq xStar)
  change (innerSL ℝ v) (xStar - y) ≤
    L * (bregmanDivergence (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) y z -
      bregmanDivergence (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) y xStar -
      bregmanDivergence (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) xStar z) at h3
  rw [innerSL_apply_apply, bregmanDivergence_half_norm_sq, bregmanDivergence_half_norm_sq,
    bregmanDivergence_half_norm_sq, norm_sub_rev y z, norm_sub_rev xStar z] at h3
  simp only [proxSubproblemObj_apply]
  have hv_split : ⟪v, xStar - w⟫_ℝ - ⟪v, y - w⟫_ℝ = ⟪v, xStar - y⟫_ℝ := by
    rw [← inner_sub_right]
    congr 1
    abel
  linarith

/-- Three-point variational inequality for a constrained minimizer `xStar ∈ Q` of
`proxSubproblemObj v w z L` (`0 ≤ L`): for every `y ∈ Q`,
`⟪v, w - y⟫_ℝ ≤ ⟪v, w - xStar⟫_ℝ - (L / 2) * ‖z - xStar‖ ^ 2 - (L / 2) * ‖xStar - y‖ ^ 2 +
  (L / 2) * ‖z - y‖ ^ 2`. -/
theorem inner_sub_le_of_isMinOn_proxSubproblemObj {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {v w z xStar y : EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hQ : Convex ℝ Q) (hL : 0 ≤ L) (hxStar : xStar ∈ Q)
    (hmin : IsMinOn (proxSubproblemObj v w z L) Q xStar) (hy : y ∈ Q) :
    ⟪v, w - y⟫_ℝ ≤ ⟪v, w - xStar⟫_ℝ - (L / 2) * ‖z - xStar‖ ^ 2 -
      (L / 2) * ‖xStar - y‖ ^ 2 + (L / 2) * ‖z - y‖ ^ 2 := by
  have hgrow := proxSubproblemObj_ge_add_half_norm_sq_of_isMinOn hQ hL hxStar hmin hy
  simp only [proxSubproblemObj_apply] at hgrow
  rw [norm_sub_rev y xStar] at hgrow
  have hx_neg : ⟪v, xStar - w⟫_ℝ = -⟪v, w - xStar⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have hy_neg : ⟪v, y - w⟫_ℝ = -⟪v, w - y⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  linarith

/-- Self-anchored three-point proximal inequality when `w = z`: if `wStar ∈ Q` minimizes
`proxSubproblemObj v z z L` over a convex set `Q` (`0 ≤ L`), then for every `y ∈ Q`,
`⟪v, wStar - y⟫_ℝ ≤ (L / 2) * ‖z - y‖ ^ 2 - (L / 2) * ‖z - wStar‖ ^ 2 -
  (L / 2) * ‖y - wStar‖ ^ 2`. -/
theorem inner_sub_le_of_isMinOn_proxSubproblemObj_self {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {v z wStar y : EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hQ : Convex ℝ Q) (hL : 0 ≤ L) (hw : wStar ∈ Q)
    (hmin : IsMinOn (proxSubproblemObj v z z L) Q wStar) (hy : y ∈ Q) :
    ⟪v, wStar - y⟫_ℝ ≤ (L / 2) * ‖z - y‖ ^ 2 - (L / 2) * ‖z - wStar‖ ^ 2 -
      (L / 2) * ‖y - wStar‖ ^ 2 := by
  have h3 := inner_sub_le_of_isMinOn_proxSubproblemObj hQ hL hw hmin hy
  rw [norm_sub_rev wStar y] at h3
  have hv_split : ⟪v, wStar - y⟫_ℝ = ⟪v, z - y⟫_ℝ - ⟪v, z - wStar⟫_ℝ := by
    rw [← inner_sub_right]
    congr 1
    abel
  linarith

/-! ### Canonical Borel-measurable proximal minimizer on compact convex sets -/

private noncomputable def metricProj {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Optimization.bregmanProx Q euclidHalfNormSq 0 1 u

private lemma metricProj_mem {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (u : EuclideanSpace ℝ (Fin n)) :
    metricProj Q u ∈ Q :=
  Optimization.bregmanProx_mem 0 1 u hQ_comp hQ_ne (continuousOn_euclidHalfNormSq Q)

private lemma isMinOn_metricProj {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (u : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (Optimization.bregmanProxObj euclidHalfNormSq 0 1 u) Q (metricProj Q u) :=
  Optimization.isMinOn_bregmanProx 0 1 u hQ_comp hQ_ne (continuousOn_euclidHalfNormSq Q)

private lemma bregmanProx_eq_metricProj {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (v z : EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL : 0 < L) :
    Optimization.bregmanProx Q euclidHalfNormSq (innerSL ℝ v) L z =
      metricProj Q (z - L⁻¹ • v) := by
  let p := metricProj Q (z - L⁻¹ • v)
  have hp_mem : p ∈ Q := metricProj_mem hQ_comp hQ_ne (z - L⁻¹ • v)
  have hp_min0 := isMinOn_metricProj hQ_comp hQ_ne (z - L⁻¹ • v)
  have hp_norm_sq : IsMinOn (fun x ↦ ‖x - (z - L⁻¹ • v)‖ ^ 2) Q p := by
    intro x hx
    have hle : Optimization.bregmanProxObj euclidHalfNormSq 0 1 (z - L⁻¹ • v) p ≤
        Optimization.bregmanProxObj euclidHalfNormSq 0 1 (z - L⁻¹ • v) x := hp_min0 hx
    change Optimization.bregmanProxObj (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) 0 1 (z - L⁻¹ • v) p ≤
      Optimization.bregmanProxObj (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) 0 1 (z - L⁻¹ • v) x at hle
    rw [Optimization.bregmanProxObj_half_norm_sq, Optimization.bregmanProxObj_half_norm_sq,
      zero_apply, zero_apply, zero_add, zero_add] at hle
    change ‖p - (z - L⁻¹ • v)‖ ^ 2 ≤ ‖x - (z - L⁻¹ • v)‖ ^ 2
    linarith
  exact Optimization.bregmanProx_eq_of_isMinOn
    (Optimization.strongConvexOn_half_norm_sq hQ_conv) zero_lt_one hL hp_mem
    ((Optimization.isMinOn_bregmanProxObj_half_norm_sq_iff hL).mpr hp_norm_sq)

private lemma norm_metricProj_sub_le {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (u₁ u₂ : EuclideanSpace ℝ (Fin n)) :
    ‖metricProj Q u₁ - metricProj Q u₂‖ ≤ ‖u₁ - u₂‖ := by
  have hlip := Optimization.norm_bregmanProx_sub_bregmanProx_le hQ_comp hQ_ne
    (continuousOn_euclidHalfNormSq Q) (Optimization.strongConvexOn_half_norm_sq hQ_conv)
    zero_lt_one zero_lt_one (fun z _ ↦ differentiableAt_euclidHalfNormSq z) 0 0 u₁ u₂
  have hf₁ : fderiv ℝ euclidHalfNormSq u₁ = innerSL ℝ u₁ := (hasFDerivAt_half_norm_sq u₁).fderiv
  have hf₂ : fderiv ℝ euclidHalfNormSq u₂ = innerSL ℝ u₂ := (hasFDerivAt_half_norm_sq u₂).fderiv
  rw [hf₁, hf₂, sub_self, norm_zero, zero_add, one_mul, mul_one, div_one, ← map_sub] at hlip
  refine hlip.trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_)
  rw [innerSL_apply_apply, Real.norm_eq_abs]
  exact abs_real_inner_le_norm (u₁ - u₂) w

private lemma continuous_metricProj {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty) :
    Continuous (metricProj Q) := by
  rw [Metric.continuous_iff]
  exact fun u ε hε ↦ ⟨ε, hε, fun w hw ↦ by
    rw [dist_eq_norm] at hw ⊢
    exact (norm_metricProj_sub_le hQ_comp hQ_conv hQ_ne w u).trans_lt hw⟩

private def linearMinSet {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Q | IsMinOn (fun y ↦ ⟪v, y⟫_ℝ) Q x}

private lemma linearMinSet_nonempty {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (v : EuclideanSpace ℝ (Fin n)) :
    (linearMinSet Q v).Nonempty := by
  obtain ⟨x₀, hx₀, hmin⟩ := hQ_comp.exists_isMinOn hQ_ne (innerSL ℝ v).continuous.continuousOn
  exact ⟨x₀, hx₀, hmin⟩

private lemma isCompact_linearMinSet {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ_comp : IsCompact Q) (v : EuclideanSpace ℝ (Fin n)) :
    IsCompact (linearMinSet Q v) := by
  have heq : linearMinSet Q v = Q ∩ ⋂ y ∈ Q, {x | ⟪v, x⟫_ℝ ≤ ⟪v, y⟫_ℝ} := by
    ext x
    simp [linearMinSet, isMinOn_iff]
  rw [heq]
  exact hQ_comp.inter_right
    (isClosed_biInter fun _ _ ↦ isClosed_le (innerSL ℝ v).continuous continuous_const)

private lemma convex_linearMinSet {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ_conv : Convex ℝ Q) (v : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (linearMinSet Q v) := by
  rintro x₁ ⟨hx₁, hmin₁⟩ x₂ ⟨hx₂, hmin₂⟩ a b ha hb hab
  refine ⟨hQ_conv hx₁ hx₂ ha hb hab, fun y hy ↦ ?_⟩
  change ⟪v, a • x₁ + b • x₂⟫_ℝ ≤ ⟪v, y⟫_ℝ
  have h1 : a * ⟪v, x₁⟫_ℝ ≤ a * ⟪v, y⟫_ℝ := mul_le_mul_of_nonneg_left (hmin₁ hy) ha
  have h2 : b * ⟪v, x₂⟫_ℝ ≤ b * ⟪v, y⟫_ℝ := mul_le_mul_of_nonneg_left (hmin₂ hy) hb
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc
    a * ⟪v, x₁⟫_ℝ + b * ⟪v, x₂⟫_ℝ ≤ a * ⟪v, y⟫_ℝ + b * ⟪v, y⟫_ℝ := add_le_add h1 h2
    _ = (a + b) * ⟪v, y⟫_ℝ := by ring
    _ = ⟪v, y⟫_ℝ := by rw [hab, one_mul]

private lemma le_of_mapClusterPt_of_le_tendsto {X : Type*} [TopologicalSpace X]
    {u : ℕ → X} {c : X} {ψ : X → ℝ} {b : ℕ → ℝ} {B : ℝ}
    (hc : MapClusterPt c atTop u) (hψ : Continuous ψ)
    (hle : ∀ m, ψ (u m) ≤ b m) (hb : Tendsto b atTop (𝓝 B)) :
    ψ c ≤ B := by
  by_contra hlt
  push Not at hlt
  set r : ℝ := (B + ψ c) / 2 with hr
  have hBr : B < r := by linarith [hr]
  have hrc : r < ψ c := by linarith [hr]
  have hfreq : ∃ᶠ m in atTop, r < ψ (u m) :=
    mapClusterPt_iff_frequently.mp hc _ ((isOpen_lt continuous_const hψ).mem_nhds hrc)
  have hev : ∀ᶠ m in atTop, ¬ r < ψ (u m) := by
    filter_upwards [(tendsto_order.mp hb).2 r hBr] with m hm
    linarith [hle m]
  exact hfreq hev

private lemma tendsto_bregmanProx_inv_succ {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (v z : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun m : ℕ ↦
        Optimization.bregmanProx Q euclidHalfNormSq (innerSL ℝ v) (1 / ((m : ℝ) + 1)) z)
      atTop (𝓝 (metricProj (linearMinSet Q v) z)) := by
  let F := linearMinSet Q v
  have hF_comp : IsCompact F := isCompact_linearMinSet hQ_comp v
  have hF_conv : Convex ℝ F := convex_linearMinSet hQ_conv v
  have hF_ne : F.Nonempty := linearMinSet_nonempty hQ_comp hQ_ne v
  let x₀ := metricProj F z
  have hx₀_F : x₀ ∈ F := metricProj_mem hF_comp hF_ne z
  have hx₀_min : IsMinOn (Optimization.bregmanProxObj euclidHalfNormSq 0 1 z) F x₀ :=
    isMinOn_metricProj hF_comp hF_ne z
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦
    Optimization.bregmanProx Q euclidHalfNormSq (innerSL ℝ v) (1 / ((m : ℝ) + 1)) z
  have hu_mem : ∀ m, u m ∈ Q := fun m ↦
    Optimization.bregmanProx_mem (innerSL ℝ v) (1 / ((m : ℝ) + 1)) z hQ_comp hQ_ne
      (continuousOn_euclidHalfNormSq Q)
  have hu_bounds : ∀ m : ℕ,
      ‖u m - z‖ ^ 2 ≤ ‖x₀ - z‖ ^ 2 ∧
        ⟪v, u m⟫_ℝ ≤ ⟪v, x₀⟫_ℝ + (‖x₀ - z‖ ^ 2 / 2) * (1 / ((m : ℝ) + 1)) := by
    intro m
    set Lm : ℝ := 1 / ((m : ℝ) + 1)
    have hLm : 0 < Lm := by positivity
    have hcmp :
        Optimization.bregmanProxObj euclidHalfNormSq (innerSL ℝ v) Lm z (u m) ≤
          Optimization.bregmanProxObj euclidHalfNormSq (innerSL ℝ v) Lm z x₀ :=
      Optimization.isMinOn_bregmanProx (innerSL ℝ v) Lm z hQ_comp hQ_ne
        (continuousOn_euclidHalfNormSq Q) hx₀_F.1
    change Optimization.bregmanProxObj (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (innerSL ℝ v) Lm z (u m) ≤
      Optimization.bregmanProxObj (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (innerSL ℝ v) Lm z x₀ at hcmp
    rw [Optimization.bregmanProxObj_half_norm_sq, Optimization.bregmanProxObj_half_norm_sq,
      innerSL_apply_apply, innerSL_apply_apply] at hcmp
    have hlin_m : ⟪v, x₀⟫_ℝ ≤ ⟪v, u m⟫_ℝ := hx₀_F.2 (hu_mem m)
    have hnorm_le : ‖u m - z‖ ^ 2 ≤ ‖x₀ - z‖ ^ 2 :=
      le_of_mul_le_mul_left (a := Lm / 2) (by linarith) (half_pos hLm)
    have hv_le : ⟪v, u m⟫_ℝ ≤ ⟪v, x₀⟫_ℝ + (‖x₀ - z‖ ^ 2 / 2) * Lm := by
      have hnn : 0 ≤ (Lm / 2) * ‖u m - z‖ ^ 2 := by positivity
      linarith
    exact ⟨hnorm_le, hv_le⟩
  refine hQ_comp.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hu_mem) ?_
  intro c hc_Q hc_cl
  have hb_tendsto :
      Tendsto (fun m : ℕ ↦ ⟪v, x₀⟫_ℝ + (‖x₀ - z‖ ^ 2 / 2) * (1 / ((m : ℝ) + 1))) atTop
        (𝓝 ⟪v, x₀⟫_ℝ) := by
    have hmul := (tendsto_const_nhds (x := ‖x₀ - z‖ ^ 2 / 2)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := ⟪v, x₀⟫_ℝ)).add hmul
  have hc_val : ⟪v, c⟫_ℝ ≤ ⟪v, x₀⟫_ℝ :=
    le_of_mapClusterPt_of_le_tendsto hc_cl (innerSL ℝ v).continuous
      (fun m ↦ (hu_bounds m).2) hb_tendsto
  have hc_F : c ∈ F := ⟨hc_Q, fun _ hy ↦ hc_val.trans (hx₀_F.2 hy)⟩
  have hnorm_cont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - z‖ ^ 2 := by fun_prop
  have hc_norm : ‖c - z‖ ^ 2 ≤ ‖x₀ - z‖ ^ 2 :=
    le_of_mapClusterPt_of_le_tendsto (ψ := fun x ↦ ‖x - z‖ ^ 2) (c := c)
      (b := fun _ ↦ ‖x₀ - z‖ ^ 2) hc_cl hnorm_cont (fun m ↦ (hu_bounds m).1) tendsto_const_nhds
  have hc_min : IsMinOn (Optimization.bregmanProxObj euclidHalfNormSq 0 1 z) F c := by
    intro y hy
    have hx₀_y : Optimization.bregmanProxObj euclidHalfNormSq 0 1 z x₀ ≤
        Optimization.bregmanProxObj euclidHalfNormSq 0 1 z y := hx₀_min hy
    change Optimization.bregmanProxObj (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) 0 1 z x₀ ≤
      Optimization.bregmanProxObj (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) 0 1 z y at hx₀_y
    change Optimization.bregmanProxObj (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) 0 1 z c ≤
      Optimization.bregmanProxObj (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) 0 1 z y
    rw [Optimization.bregmanProxObj_half_norm_sq, Optimization.bregmanProxObj_half_norm_sq,
      zero_apply, zero_apply, zero_add, zero_add] at hx₀_y ⊢
    linarith
  exact (Optimization.bregmanProx_eq_of_isMinOn
    (Optimization.strongConvexOn_half_norm_sq hF_conv) zero_lt_one zero_lt_one hc_F hc_min).symm

/-- Canonical proximal subproblem minimizer on `Q ⊆ ℝ^n` for linear functional `v`, proximal
center `z`, and regularization weight `L : ℝ` (independent of the additive reference shift `w`).
For `0 < L`, it returns the unique minimizer of `proxSubproblemObj v w z L` on `Q`; for `L ≤ 0`,
it returns the Tikhonov limit along `L_m = 1 / (m + 1) → 0⁺`, which selects the point of `Q`
closest to `z` among minimizers of `x ↦ ⟪v, x⟫_ℝ` on `Q`. -/
noncomputable def proxMin {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n)))
    (v z : EuclideanSpace ℝ (Fin n)) (L : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if 0 < L then
    Optimization.bregmanProx Q (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (innerSL ℝ v) L z
  else
    limUnder atTop fun m : ℕ ↦
      Optimization.bregmanProx Q (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (innerSL ℝ v)
        (1 / ((m : ℝ) + 1)) z

/-- Definitional unfolding of `proxMin`. -/
theorem proxMin_def {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n)))
    (v z : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    proxMin Q v z L =
      if 0 < L then
        Optimization.bregmanProx Q (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (innerSL ℝ v) L z
      else
        limUnder atTop fun m : ℕ ↦
          Optimization.bregmanProx Q (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (innerSL ℝ v)
            (1 / ((m : ℝ) + 1)) z :=
  rfl

/-- Evaluation of `proxMin` in the strictly strongly convex regime `0 < L`. -/
theorem proxMin_of_pos {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n)))
    (v z : EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL : 0 < L) :
    proxMin Q v z L =
      Optimization.bregmanProx Q (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (innerSL ℝ v) L z := by
  rw [proxMin_def, ite_eq_left_iff.mpr fun h ↦ absurd hL h]

/-- Evaluation of `proxMin` in the boundary/nonpositive regime `L ≤ 0`. -/
theorem proxMin_of_nonpos {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n)))
    (v z : EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL : L ≤ 0) :
    proxMin Q v z L =
      limUnder atTop fun m : ℕ ↦
        Optimization.bregmanProx Q (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (innerSL ℝ v)
          (1 / ((m : ℝ) + 1)) z := by
  rw [proxMin_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hL)]

/-- On a nonempty compact convex set `Q ⊆ ℝ^n`, `proxMin Q v z L ∈ Q` for all `v, z` and all
`L : ℝ`. -/
theorem proxMin_mem {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (v z : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    proxMin Q v z L ∈ Q := by
  rw [proxMin_def]
  split_ifs with hL
  · exact Optimization.bregmanProx_mem (innerSL ℝ v) L z hQ_comp hQ_ne
      (continuousOn_euclidHalfNormSq Q)
  · have htend := tendsto_bregmanProx_inv_succ hQ_comp hQ_conv hQ_ne v z
    change limUnder atTop (fun m : ℕ ↦
      Optimization.bregmanProx Q euclidHalfNormSq (innerSL ℝ v) (1 / ((m : ℝ) + 1)) z) ∈ Q
    rw [htend.limUnder_eq]
    exact (metricProj_mem (isCompact_linearMinSet hQ_comp v)
      (linearMinSet_nonempty hQ_comp hQ_ne v) z).1

/-- On a nonempty compact convex set `Q ⊆ ℝ^n`, for every `0 ≤ L` and any reference point `w`,
`proxMin Q v z L` minimizes `proxSubproblemObj v w z L` over `Q`. -/
theorem isMinOn_proxMin {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (v w z : EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL : 0 ≤ L) :
    IsMinOn (proxSubproblemObj v w z L) Q (proxMin Q v z L) := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · rw [proxMin_of_nonpos Q v z le_rfl]
    have htend := tendsto_bregmanProx_inv_succ hQ_comp hQ_conv hQ_ne v z
    change IsMinOn (proxSubproblemObj v w z 0) Q
      (limUnder atTop fun m : ℕ ↦
        Optimization.bregmanProx Q euclidHalfNormSq (innerSL ℝ v) (1 / ((m : ℝ) + 1)) z)
    rw [htend.limUnder_eq]
    have hx₀ := (metricProj_mem (isCompact_linearMinSet hQ_comp v)
      (linearMinSet_nonempty hQ_comp hQ_ne v) z).2
    intro y hy
    change proxSubproblemObj v w z 0 (metricProj (linearMinSet Q v) z) ≤
      proxSubproblemObj v w z 0 y
    simp only [proxSubproblemObj_zero_weight, inner_sub_right]
    exact sub_le_sub_right (hx₀ hy) _
  · rw [proxMin_of_pos Q v z hL_pos, isMinOn_proxSubproblemObj_iff_bregmanProxObj]
    exact Optimization.isMinOn_bregmanProx (innerSL ℝ v) L z hQ_comp hQ_ne
      (continuousOn_euclidHalfNormSq Q)

/-- Uniqueness of the proximal minimizer for `0 < L`: if `Q` is convex and `xStar ∈ Q` minimizes
`proxSubproblemObj v w z L` on `Q`, then `proxMin Q v z L = xStar`. -/
theorem proxMin_eq_of_isMinOn {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {v w z xStar : EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hQ_conv : Convex ℝ Q) (hL : 0 < L) (hxStar : xStar ∈ Q)
    (hmin : IsMinOn (proxSubproblemObj v w z L) Q xStar) :
    proxMin Q v z L = xStar := by
  rw [proxMin_of_pos Q v z hL]
  exact Optimization.bregmanProx_eq_of_isMinOn
    (Optimization.strongConvexOn_half_norm_sq hQ_conv) zero_lt_one hL hxStar
    (isMinOn_proxSubproblemObj_iff_bregmanProxObj.mp hmin)

/-- Fixed-point property at `v = 0`: on a compact convex set `Q ⊆ ℝ^n`, for `z ∈ Q` and `0 ≤ L`,
`proxMin Q 0 z L = z`. -/
theorem proxMin_zero_vec {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz : z ∈ Q) (hL : 0 ≤ L) :
    proxMin Q 0 z L = z := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · rw [proxMin_of_nonpos Q 0 z le_rfl]
    have htend := tendsto_bregmanProx_inv_succ hQ_comp hQ_conv ⟨z, hz⟩ 0 z
    change limUnder atTop (fun m : ℕ ↦
      Optimization.bregmanProx Q euclidHalfNormSq (innerSL ℝ (0 : EuclideanSpace ℝ (Fin n)))
        (1 / ((m : ℝ) + 1)) z) = z
    rw [htend.limUnder_eq]
    have hz_F : z ∈ linearMinSet Q 0 := by
      refine ⟨hz, fun y _ ↦ ?_⟩
      change ⟪(0 : EuclideanSpace ℝ (Fin n)), z⟫_ℝ ≤ ⟪(0 : EuclideanSpace ℝ (Fin n)), y⟫_ℝ
      simp
    exact Optimization.bregmanProx_eq_of_isMinOn
      (Optimization.strongConvexOn_half_norm_sq (convex_linearMinSet hQ_conv 0))
      zero_lt_one zero_lt_one hz_F (by
        intro y _
        change Optimization.bregmanProxObj (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) 0 1 z z ≤
          Optimization.bregmanProxObj (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) 0 1 z y
        rw [Optimization.bregmanProxObj_half_norm_sq, Optimization.bregmanProxObj_half_norm_sq,
          zero_apply, zero_apply, sub_self, norm_zero]
        have hnn : 0 ≤ (1 / 2 : ℝ) * ‖y - z‖ ^ 2 := by positivity
        linarith)
  · refine proxMin_eq_of_isMinOn (w := z) hQ_conv hL_pos hz fun y _ ↦ ?_
    change proxSubproblemObj 0 z z L z ≤ proxSubproblemObj 0 z z L y
    simp only [proxSubproblemObj_apply, inner_zero_left, zero_add, sub_self, norm_zero]
    have hnn : 0 ≤ (L / 2) * ‖z - y‖ ^ 2 := by positivity
    linarith

/-- Joint Borel measurability of `(v, z, L) ↦ proxMin Q v z L` on a nonempty compact convex set
`Q ⊆ ℝ^n`. -/
theorem measurable_proxMin {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty) :
    Measurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        proxMin Q p.1 p.2.1 p.2.2) := by
  let P := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ
  have hproj_cont : Continuous (metricProj Q) := continuous_metricProj hQ_comp hQ_conv hQ_ne
  let fPos : P → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ metricProj Q (p.2.1 - p.2.2⁻¹ • p.1)
  have hfPos_meas : Measurable fPos :=
    hproj_cont.measurable.comp <|
      (measurable_fst.comp measurable_snd).sub
        (((measurable_snd.comp measurable_snd).inv).smul measurable_fst)
  let seq : ℕ → P → EuclideanSpace ℝ (Fin n) :=
    fun m p ↦ metricProj Q (p.2.1 - ((m : ℝ) + 1) • p.1)
  have hseq_meas : ∀ m : ℕ, Measurable (seq m) := fun m ↦ by
    have harg : Continuous (fun p : P ↦ p.2.1 - ((m : ℝ) + 1) • p.1) := by fun_prop
    exact (hproj_cont.comp harg).measurable
  let fLim : P → EuclideanSpace ℝ (Fin n) := fun p ↦
    metricProj (linearMinSet Q p.1) p.2.1
  have hseq_tendsto : Tendsto seq atTop (𝓝 fLim) := by
    rw [tendsto_pi_nhds]
    intro p
    have heq : (fun m : ℕ ↦ seq m p) = fun m : ℕ ↦
        Optimization.bregmanProx Q euclidHalfNormSq (innerSL ℝ p.1) (1 / ((m : ℝ) + 1)) p.2.1 := by
      ext m
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      rw [bregmanProx_eq_metricProj hQ_comp hQ_conv hQ_ne p.1 p.2.1 hpos, one_div, inv_inv]
    rw [heq]
    exact tendsto_bregmanProx_inv_succ hQ_comp hQ_conv hQ_ne p.1 p.2.1
  have hfLim_meas : Measurable fLim :=
    measurable_of_tendsto_metrizable hseq_meas hseq_tendsto
  have hset : MeasurableSet {p : P | 0 < p.2.2} :=
    measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)
  have heq_fn : (fun p : P ↦ proxMin Q p.1 p.2.1 p.2.2) =
      fun p : P ↦ if 0 < p.2.2 then fPos p else fLim p :=
    funext fun p ↦ by
      simp only [proxMin_def]
      split_ifs with hL
      · exact bregmanProx_eq_metricProj hQ_comp hQ_conv hQ_ne p.1 p.2.1 hL
      · have htend := tendsto_bregmanProx_inv_succ hQ_comp hQ_conv hQ_ne p.1 p.2.1
        change limUnder atTop (fun m : ℕ ↦
          Optimization.bregmanProx Q euclidHalfNormSq (innerSL ℝ p.1) (1 / ((m : ℝ) + 1)) p.2.1) =
            fLim p
        exact htend.limUnder_eq
  rw [heq_fn]
  exact Measurable.ite hset hfPos_meas hfLim_meas

/-- Measurability of compositions with `proxMin Q` on a nonempty compact convex set `Q ⊆ ℝ^n`. -/
theorem measurable_proxMin_comp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    {v z : Ω → EuclideanSpace ℝ (Fin n)} {L : Ω → ℝ}
    (hv : Measurable v) (hz : Measurable z) (hL : Measurable L) :
    Measurable fun ω ↦ proxMin Q (v ω) (z ω) (L ω) :=
  (measurable_proxMin hQ_comp hQ_conv hQ_ne).comp (hv.prodMk (hz.prodMk hL))

/-! ### Adaptive step-size update and one-step Lyapunov estimates -/

/-- Adaptive step-size update for the Universal Mirror Proximal method:
`umpNextL D L gw w z zNext =
  L + max 0 ((2 * ⟪gw, w - zNext⟫_ℝ - L * ‖z - zNext‖ ^ 2) / (D ^ 2 + ‖z - zNext‖ ^ 2))`. -/
noncomputable def umpNextL {n : ℕ} (D L : ℝ) (gw w z zNext : EuclideanSpace ℝ (Fin n)) : ℝ :=
  L + max 0 ((2 * ⟪gw, w - zNext⟫_ℝ - L * ‖z - zNext‖ ^ 2) / (D ^ 2 + ‖z - zNext‖ ^ 2))

/-- Definitional unfolding of `umpNextL`. -/
theorem umpNextL_def {n : ℕ} (D L : ℝ) (gw w z zNext : EuclideanSpace ℝ (Fin n)) :
    umpNextL D L gw w z zNext =
      L + max 0 ((2 * ⟪gw, w - zNext⟫_ℝ - L * ‖z - zNext‖ ^ 2) / (D ^ 2 + ‖z - zNext‖ ^ 2)) :=
  rfl

/-- Monotonicity of the adaptive step-size update: `L ≤ umpNextL D L gw w z zNext`. -/
theorem le_umpNextL {n : ℕ} (D L : ℝ) (gw w z zNext : EuclideanSpace ℝ (Fin n)) :
    L ≤ umpNextL D L gw w z zNext := by
  rw [umpNextL_def]
  linarith [le_max_left 0
    ((2 * ⟪gw, w - zNext⟫_ℝ - L * ‖z - zNext‖ ^ 2) / (D ^ 2 + ‖z - zNext‖ ^ 2))]

/-- Nonnegativity preservation of `umpNextL` when `0 ≤ L`. -/
theorem umpNextL_nonneg {n : ℕ} (D : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (gw w z zNext : EuclideanSpace ℝ (Fin n)) :
    0 ≤ umpNextL D L gw w z zNext :=
  hL.trans (le_umpNextL D L gw w z zNext)

/-- Strict positivity preservation of `umpNextL` when `0 < L`. -/
theorem umpNextL_pos {n : ℕ} (D : ℝ) {L : ℝ} (hL : 0 < L)
    (gw w z zNext : EuclideanSpace ℝ (Fin n)) :
    0 < umpNextL D L gw w z zNext :=
  hL.trans_le (le_umpNextL D L gw w z zNext)

/-- Joint continuity of `umpNextL D` in `(L, gw, w, z, zNext)` when `0 < D`. -/
theorem continuous_umpNextL {n : ℕ} {D : ℝ} (hD : 0 < D) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      umpNextL D p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  simp only [umpNextL_def]
  let Tup := ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  have hnum : Continuous fun p : Tup ↦
      2 * ⟪p.2.1, p.2.2.1 - p.2.2.2.2⟫_ℝ - p.1 * ‖p.2.2.2.1 - p.2.2.2.2‖ ^ 2 := by fun_prop
  have hden : Continuous fun p : Tup ↦ D ^ 2 + ‖p.2.2.2.1 - p.2.2.2.2‖ ^ 2 := by fun_prop
  have hden_ne : ∀ p : Tup, D ^ 2 + ‖p.2.2.2.1 - p.2.2.2.2‖ ^ 2 ≠ 0 := fun _ ↦ by positivity
  exact continuous_fst.add (continuous_const.max (hnum.div hden hden_ne))

/-- Joint Borel measurability of `umpNextL D` in `(L, gw, w, z, zNext)` for every `D : ℝ`. -/
theorem measurable_umpNextL {n : ℕ} (D : ℝ) :
    Measurable fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      umpNextL D p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  simp only [umpNextL_def]
  let Tup := ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  have hnum : Continuous fun p : Tup ↦
      2 * ⟪p.2.1, p.2.2.1 - p.2.2.2.2⟫_ℝ - p.1 * ‖p.2.2.2.1 - p.2.2.2.2‖ ^ 2 := by fun_prop
  have hden : Continuous fun p : Tup ↦ D ^ 2 + ‖p.2.2.2.1 - p.2.2.2.2‖ ^ 2 := by fun_prop
  exact measurable_fst.add (measurable_const.max (hnum.measurable.div hden.measurable))

/-- Measurability of compositions with `umpNextL D`. -/
theorem measurable_umpNextL_comp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (D : ℝ)
    {L : Ω → ℝ} {gw w z zNext : Ω → EuclideanSpace ℝ (Fin n)}
    (hL : Measurable L) (hgw : Measurable gw) (hw : Measurable w)
    (hz : Measurable z) (hzNext : Measurable zNext) :
    Measurable fun ω ↦ umpNextL D (L ω) (gw ω) (w ω) (z ω) (zNext ω) :=
  (measurable_umpNextL D).comp
    (hL.prodMk (hgw.prodMk (hw.prodMk (hz.prodMk hzNext))))

/-- Direct upper bound on the step-size increment when `0 < D`:
`umpNextL D L gw w z zNext - L ≤ max 0 (2 * ⟪gw, w - zNext⟫_ℝ - L * ‖z - zNext‖ ^ 2) / D ^ 2`. -/
theorem umpNextL_sub_le_div_sq {n : ℕ} {D : ℝ} (hD : 0 < D) (L : ℝ)
    (gw w z zNext : EuclideanSpace ℝ (Fin n)) :
    umpNextL D L gw w z zNext - L ≤
      max 0 (2 * ⟪gw, w - zNext⟫_ℝ - L * ‖z - zNext‖ ^ 2) / D ^ 2 := by
  rw [umpNextL_def, add_sub_cancel_left]
  set A : ℝ := 2 * ⟪gw, w - zNext⟫_ℝ - L * ‖z - zNext‖ ^ 2
  set r : ℝ := ‖z - zNext‖ ^ 2
  have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD
  have hr : 0 ≤ r := sq_nonneg _
  rcases le_or_gt A 0 with hA | hA
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hA (by positivity)), max_eq_left hA, zero_div]
  · rw [max_eq_right (div_nonneg hA.le (by positivity)), max_eq_right hA.le]
    exact div_le_div_of_nonneg_left hA.le hD2 (le_add_of_nonneg_right hr)

/-- Implicit fixed-point identity characterizing `umpNextL`: for `0 < D`,
`(umpNextL D L gw w z zNext - L) * (D ^ 2 / 2) =
  max 0 (⟪gw, w - zNext⟫_ℝ - (umpNextL D L gw w z zNext / 2) * ‖z - zNext‖ ^ 2)`. -/
theorem umpNextL_sub_mul_half_sq_eq {n : ℕ} {D : ℝ} (hD : 0 < D) (L : ℝ)
    (gw w z zNext : EuclideanSpace ℝ (Fin n)) :
    (umpNextL D L gw w z zNext - L) * (D ^ 2 / 2) =
      max 0 (⟪gw, w - zNext⟫_ℝ - (umpNextL D L gw w z zNext / 2) * ‖z - zNext‖ ^ 2) := by
  set I : ℝ := ⟪gw, w - zNext⟫_ℝ
  set r : ℝ := ‖z - zNext‖ ^ 2
  set L' : ℝ := umpNextL D L gw w z zNext
  have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD
  have hr : 0 ≤ r := sq_nonneg _
  have hden : 0 < D ^ 2 + r := by positivity
  have hdiff : L' - L = max 0 ((2 * I - L * r) / (D ^ 2 + r)) := by
    simp [L', umpNextL_def, I, r]
  rcases le_or_gt (2 * I - L * r) 0 with hnum | hnum
  · have hL' : L' - L = 0 := by
      rw [hdiff, max_eq_left (div_nonpos_of_nonpos_of_nonneg hnum hden.le)]
    rw [hL', zero_mul, sub_eq_zero.mp hL', max_eq_left (by linarith)]
  · have hL' : L' - L = (2 * I - L * r) / (D ^ 2 + r) := by
      rw [hdiff, max_eq_right (div_pos hnum hden).le]
    have hmul : (L' - L) * (D ^ 2 + r) = 2 * I - L * r := by
      rw [hL', div_mul_cancel₀ _ hden.ne']
    have hid : I - (L' / 2) * r = (L' - L) * (D ^ 2 / 2) := by linarith
    have hrhs_pos : 0 ≤ I - (L' / 2) * r := by
      rw [hid, hL']
      positivity
    rw [max_eq_right hrhs_pos, hid]

/-- One-step Lyapunov estimate for the Universal Mirror Proximal update: if `zNext ∈ Q`
minimizes `proxSubproblemObj gw w z L` over a convex set `Q` (`0 < D`, `0 ≤ L`), with
`y ∈ Q`, `‖z - zNext‖ ≤ D`, and `‖zNext - y‖ ≤ D`, then
`⟪gw, w - y⟫_ℝ + (umpNextL D L gw w z zNext / 2) * ‖zNext - y‖ ^ 2 ≤
  2 * D ^ 2 * (umpNextL D L gw w z zNext - L) + (L / 2) * ‖z - y‖ ^ 2`. -/
theorem ump_one_step_lyapunov_of_isMinOn {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {gw w z zNext y : EuclideanSpace ℝ (Fin n)} {D L : ℝ}
    (hQ : Convex ℝ Q) (hD : 0 < D) (hL : 0 ≤ L)
    (hzNext : zNext ∈ Q) (hy : y ∈ Q)
    (hmin : IsMinOn (proxSubproblemObj gw w z L) Q zNext)
    (hzz : ‖z - zNext‖ ≤ D) (hzy : ‖zNext - y‖ ≤ D) :
    ⟪gw, w - y⟫_ℝ + (umpNextL D L gw w z zNext / 2) * ‖zNext - y‖ ^ 2 ≤
      2 * D ^ 2 * (umpNextL D L gw w z zNext - L) + (L / 2) * ‖z - y‖ ^ 2 := by
  set L' : ℝ := umpNextL D L gw w z zNext
  have h3 := inner_sub_le_of_isMinOn_proxSubproblemObj hQ hL hzNext hmin hy
  have hL'_ge : 0 ≤ (L' - L) / 2 :=
    div_nonneg (sub_nonneg.mpr (le_umpNextL D L gw w z zNext)) zero_le_two
  have himp : ⟪gw, w - zNext⟫_ℝ - (L' / 2) * ‖z - zNext‖ ^ 2 ≤ (L' - L) * (D ^ 2 / 2) := by
    have heq := umpNextL_sub_mul_half_sq_eq hD L gw w z zNext
    change (L' - L) * (D ^ 2 / 2) =
      max 0 (⟪gw, w - zNext⟫_ℝ - (L' / 2) * ‖z - zNext‖ ^ 2) at heq
    rw [heq]
    exact le_max_right 0 _
  have hterm1 : ((L' - L) / 2) * ‖z - zNext‖ ^ 2 ≤ ((L' - L) / 2) * D ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzz 2) hL'_ge
  have hterm2 : ((L' - L) / 2) * ‖zNext - y‖ ^ 2 ≤ ((L' - L) / 2) * D ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzy 2) hL'_ge
  have hD2_nonneg : 0 ≤ ((L' - L) / 2) * D ^ 2 := mul_nonneg hL'_ge (sq_nonneg D)
  linarith

/-- One-step numerator bound for step-size growth: if `w ∈ Q` minimizes
`proxSubproblemObj gz z z L` over a convex set `Q` (`0 < D`, `0 ≤ L`) and `zNext ∈ Q`, then
`D ^ 2 * (umpNextL D L gw w z zNext - L) ≤
  max 0 (2 * ⟪gw - gz, w - zNext⟫_ℝ - L * (‖w - z‖ ^ 2 + ‖w - zNext‖ ^ 2))`. -/
theorem mul_umpNextL_sub_le_of_isMinOn {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {gz gw z w zNext : EuclideanSpace ℝ (Fin n)} {D L : ℝ}
    (hQ : Convex ℝ Q) (hD : 0 < D) (hL : 0 ≤ L)
    (hw : w ∈ Q) (hzNext : zNext ∈ Q)
    (hmin_w : IsMinOn (proxSubproblemObj gz z z L) Q w) :
    D ^ 2 * (umpNextL D L gw w z zNext - L) ≤
      max 0 (2 * ⟪gw - gz, w - zNext⟫_ℝ - L * (‖w - z‖ ^ 2 + ‖w - zNext‖ ^ 2)) := by
  have hself := inner_sub_le_of_isMinOn_proxSubproblemObj_self hQ hL hw hmin_w hzNext
  rw [norm_sub_rev z w, norm_sub_rev zNext w] at hself
  have hnum_le :
      2 * ⟪gw, w - zNext⟫_ℝ - L * ‖z - zNext‖ ^ 2 ≤
        2 * ⟪gw - gz, w - zNext⟫_ℝ - L * (‖w - z‖ ^ 2 + ‖w - zNext‖ ^ 2) := by
    have hsplit : ⟪gw, w - zNext⟫_ℝ = ⟪gw - gz, w - zNext⟫_ℝ + ⟪gz, w - zNext⟫_ℝ := by
      rw [← inner_add_left, sub_add_cancel]
    linarith
  have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD
  have hmul : D ^ 2 * (umpNextL D L gw w z zNext - L) ≤
      max 0 (2 * ⟪gw, w - zNext⟫_ℝ - L * ‖z - zNext‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left (umpNextL_sub_le_div_sq hD L gw w z zNext) hD2.le
    rwa [mul_div_cancel₀ _ hD2.ne'] at h1
  exact hmul.trans (max_le_max_left 0 hnum_le)

/-! ### Mixed-power sequence recurrence bound and scalar Hölder-quadratic estimates -/

private lemma rpow_add_rpow_le_rpow_add {a A B p : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 1 ≤ p) :
    (a + (A + B) ^ p) ^ (1 / p) ≤ (a + A ^ p) ^ (1 / p) + B := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let f : Fin 2 → ℝ := fun i ↦ if (i : ℕ) = 0 then a ^ (1 / p) else A
  let g : Fin 2 → ℝ := fun i ↦ if (i : ℕ) = 0 then 0 else B
  have hf_nn : ∀ i ∈ (univ : Finset (Fin 2)), 0 ≤ f i := by
    intro i _; fin_cases i <;> simp [f, Real.rpow_nonneg ha, hA]
  have hg_nn : ∀ i ∈ (univ : Finset (Fin 2)), 0 ≤ g i := by
    intro i _; fin_cases i <;> simp [g, hB]
  have hmink := Real.Lp_add_le_of_nonneg (s := univ) hp hf_nn hg_nn
  have hap : (a ^ (1 / p)) ^ p = a := by
    rw [← Real.rpow_mul ha, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hBp : (B ^ p) ^ (1 / p) = B := by
    rw [← Real.rpow_mul hB, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hsum_fg : ∑ i : Fin 2, (f i + g i) ^ p = a + (A + B) ^ p := by
    rw [Fin.sum_univ_two]
    simp only [f, g, Fin.val_zero, ↓reduceIte, add_zero, Fin.val_one, one_ne_zero, hap]
  have hsum_f : ∑ i : Fin 2, f i ^ p = a + A ^ p := by
    rw [Fin.sum_univ_two]
    simp only [f, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, hap]
  have hsum_g : (∑ i : Fin 2, g i ^ p) ^ (1 / p) = B := by
    rw [Fin.sum_univ_two]
    simp only [g, Fin.val_zero, ↓reduceIte, Real.zero_rpow hp0.ne', Fin.val_one, one_ne_zero,
      zero_add, hBp]
  rwa [hsum_fg, hsum_f, hsum_g] at hmink

private lemma rpow_step_branch {xNext xPrev a Sα b Sβ x₀ p q : ℝ}
    (hxNext : 0 ≤ xNext) (hxPrev : 0 ≤ xPrev) (hx₀ : 0 ≤ x₀)
    (ha : 0 ≤ a) (hSα : 0 ≤ Sα) (hb : 0 ≤ b) (hSβ : 0 ≤ Sβ)
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hih : xPrev ≤ Sα ^ (1 / p) + Sβ ^ (1 / q) + x₀)
    (hstep : xNext ^ p ≤ a + xPrev ^ p) :
    xNext ≤ (Sα + a) ^ (1 / p) + (Sβ + b) ^ (1 / q) + x₀ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  set A : ℝ := Sα ^ (1 / p)
  set B : ℝ := Sβ ^ (1 / q) + x₀
  have hA : 0 ≤ A := Real.rpow_nonneg hSα _
  have hB : 0 ≤ B := add_nonneg (Real.rpow_nonneg hSβ _) hx₀
  have hprev_pow : xPrev ^ p ≤ (A + B) ^ p :=
    Real.rpow_le_rpow hxPrev (by dsimp only [A, B]; linarith) hp0.le
  have hAp : A ^ p = Sα := by
    dsimp only [A]; rw [← Real.rpow_mul hSα, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hSβ_le : Sβ ^ (1 / q) ≤ (Sβ + b) ^ (1 / q) :=
    Real.rpow_le_rpow hSβ (le_add_of_nonneg_right hb) (by positivity)
  calc
    xNext = (xNext ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul hxNext, mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ (a + (A + B) ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hxNext p) (by linarith) (by positivity)
    _ ≤ (a + A ^ p) ^ (1 / p) + B := rpow_add_rpow_le_rpow_add ha hA hB hp
    _ = (Sα + a) ^ (1 / p) + Sβ ^ (1 / q) + x₀ := by
      rw [hAp, add_comm a Sα]; dsimp only [B]; ring
    _ ≤ (Sα + a) ^ (1 / p) + (Sβ + b) ^ (1 / q) + x₀ := by linarith

private lemma seq_le_rpow_sum_all {x α β : ℕ → ℝ} {p q : ℝ}
    (hx : ∀ k, 0 ≤ x k) (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hstep : ∀ k, x (k + 1) ^ p ≤ α k + x k ^ p ∨ x (k + 1) ^ q ≤ β k + x k ^ q) :
    ∀ n : ℕ, x n ≤ (∑ i ∈ Finset.range n, α i) ^ (1 / p) +
      (∑ i ∈ Finset.range n, β i) ^ (1 / q) + x 0 := by
  intro n
  induction n with
  | zero =>
    have hp0 : 1 / p ≠ 0 := one_div_ne_zero (zero_lt_one.trans_le hp).ne'
    have hq0 : 1 / q ≠ 0 := one_div_ne_zero (zero_lt_one.trans_le hq).ne'
    rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty, Real.zero_rpow hp0,
      Real.zero_rpow hq0, zero_add, zero_add]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hSα : 0 ≤ ∑ i ∈ Finset.range k, α i := Finset.sum_nonneg fun i _ ↦ hα i
    have hSβ : 0 ≤ ∑ i ∈ Finset.range k, β i := Finset.sum_nonneg fun i _ ↦ hβ i
    rcases hstep k with h1 | h2
    · exact rpow_step_branch (hx (k + 1)) (hx k) (hx 0) (hα k) hSα (hβ k) hSβ hp hq ih h1
    · have hres := rpow_step_branch (hx (k + 1)) (hx k) (hx 0) (hβ k) hSβ (hα k) hSα hq hp
        (by linarith) h2
      linarith

/-- Mixed-power sequence recurrence inequality: if `x_k, α_k, β_k ≥ 0` and `p, q ≥ 1` satisfy
`x_{k+1}^p ≤ α_k + x_k^p ∨ x_{k+1}^q ≤ β_k + x_k^q` at every step `k`, then
`x_{k+1} ≤ (∑_{i=0}^k α_i)^{1/p} + (∑_{i=0}^k β_i)^{1/q} + x_0`. -/
theorem seq_le_rpow_sum_add_rpow_sum_add {x α β : ℕ → ℝ} {p q : ℝ}
    (hx : ∀ k, 0 ≤ x k) (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hstep : ∀ k, x (k + 1) ^ p ≤ α k + x k ^ p ∨ x (k + 1) ^ q ≤ β k + x k ^ q)
    (k : ℕ) :
    x (k + 1) ≤ (∑ i ∈ Finset.range (k + 1), α i) ^ (1 / p) +
      (∑ i ∈ Finset.range (k + 1), β i) ^ (1 / q) + x 0 :=
  seq_le_rpow_sum_all hx hα hβ hp hq hstep (k + 1)

/-- Strict-positivity specialization of `seq_le_rpow_sum_add_rpow_sum_add` for sequences of
positive real numbers `x_k, α_k, β_k > 0`. -/
theorem seq_le_rpow_sum_add_rpow_sum_add_of_pos {x α β : ℕ → ℝ} {p q : ℝ}
    (hx : ∀ k, 0 < x k) (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hstep : ∀ k, x (k + 1) ^ p ≤ α k + x k ^ p ∨ x (k + 1) ^ q ≤ β k + x k ^ q)
    (k : ℕ) :
    x (k + 1) ≤ (∑ i ∈ Finset.range (k + 1), α i) ^ (1 / p) +
      (∑ i ∈ Finset.range (k + 1), β i) ^ (1 / q) + x 0 :=
  seq_le_rpow_sum_add_rpow_sum_add (fun i ↦ (hx i).le) (fun i ↦ (hα i).le) (fun i ↦ (hβ i).le)
    hp hq hstep k

/-- Scalar Hölder-quadratic trade-off bound: for `0 ≤ ν < 1`, `0 ≤ Lν`, `0 < L`, and
`0 ≤ x, y`,
`2 * Lν * x ^ ν * y - L * (x ^ 2 + y ^ 2) ≤
  (1 - ν) * Lν ^ (2 / (1 - ν)) / L ^ ((1 + ν) / (1 - ν))`. -/
theorem two_mul_holder_sub_quad_le {ν Lν L x y : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (hLν : 0 ≤ Lν) (hL : 0 < L)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * Lν * x ^ ν * y - L * (x ^ 2 + y ^ 2) ≤
      (1 - ν) * Lν ^ (2 / (1 - ν)) / L ^ ((1 + ν) / (1 - ν)) := by
  have hs2L : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
  have hy_quad : 2 * Lν * x ^ ν * y - L * y ^ 2 ≤ (Lν ^ 2 / L) * (x ^ ν) ^ 2 := by
    have hyy := Real.young_inequality_of_nonneg (mul_nonneg hs2L.le hy)
      (div_nonneg (mul_nonneg zero_le_two (mul_nonneg hLν (Real.rpow_nonneg hx ν))) hs2L.le)
      ⟨by norm_num, zero_lt_two, zero_lt_two⟩
    rw [Real.rpow_two, Real.rpow_two, mul_pow, div_pow, Real.sq_sqrt (by positivity)] at hyy
    have hprod : (Real.sqrt (2 * L) * y) * (2 * (Lν * x ^ ν) / Real.sqrt (2 * L)) =
        2 * Lν * x ^ ν * y := by field_simp [hs2L.ne']
    have hrhs : (2 * L * y ^ 2) / 2 + ((2 * (Lν * x ^ ν)) ^ 2 / (2 * L)) / 2 =
        L * y ^ 2 + (Lν ^ 2 / L) * (x ^ ν) ^ 2 := by field_simp [hL.ne']
    linarith
  rcases hν₀.eq_or_lt with rfl | hν_pos
  · simp only [Real.rpow_zero, mul_one, one_pow, sub_zero, div_one, add_zero, Real.rpow_one,
      Real.rpow_two, one_mul] at hy_quad ⊢
    have hx_sq : 0 ≤ L * x ^ 2 := by positivity
    linarith
  · have h1m : 0 < 1 - ν := by linarith
    have hx2_pow : (x ^ ν) ^ 2 = (x ^ 2) ^ ν := by
      rw [show (x ^ ν) ^ 2 = (x ^ ν) ^ (2 : ℝ) by rw [Real.rpow_two],
        ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx, Real.rpow_two]
    set u : ℝ := x ^ 2
    have hu : 0 ≤ u := sq_nonneg x
    set P : ℝ := 1 / ν
    set Q : ℝ := 1 / (1 - ν)
    have hPQ : P.HolderConjugate Q :=
      ⟨by dsimp only [P, Q]; rw [inv_div, inv_div, div_one, div_one]; ring,
        div_pos zero_lt_one hν_pos, div_pos zero_lt_one h1m⟩
    set a : ℝ := (L * u) ^ ν
    set b : ℝ := Lν ^ 2 / L ^ (1 + ν)
    have ha : 0 ≤ a := Real.rpow_nonneg (mul_nonneg hL.le hu) _
    have hb : 0 ≤ b := div_nonneg (sq_nonneg Lν) (Real.rpow_nonneg hL.le _)
    have hyoung := Real.young_inequality_of_nonneg ha hb hPQ
    have hab : a * b = (Lν ^ 2 / L) * u ^ ν := by
      dsimp only [a, b]
      rw [Real.mul_rpow hL.le hu, Real.rpow_add hL 1 ν, Real.rpow_one]
      have hLν_ne : L ^ ν ≠ 0 := (Real.rpow_pos_of_pos hL ν).ne'
      field_simp [hL.ne', hLν_ne]
    have haP : a ^ P / P ≤ L * u := by
      dsimp only [a, P]
      rw [← Real.rpow_mul (mul_nonneg hL.le hu), mul_one_div_cancel hν_pos.ne', Real.rpow_one,
        div_div_eq_mul_div, div_one]
      nlinarith [mul_nonneg hL.le hu]
    have hbQ : b ^ Q / Q = (1 - ν) * Lν ^ (2 / (1 - ν)) / L ^ ((1 + ν) / (1 - ν)) := by
      dsimp only [b, Q]
      rw [Real.div_rpow (sq_nonneg Lν) (Real.rpow_nonneg hL.le _) (1 / (1 - ν)),
        show Lν ^ 2 = Lν ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_mul hLν,
        ← Real.rpow_mul hL.le, div_div_eq_mul_div, div_one]
      have hmul1 : (2 : ℝ) * (1 / (1 - ν)) = 2 / (1 - ν) := by ring
      have hmul2 : (1 + ν) * (1 / (1 - ν)) = (1 + ν) / (1 - ν) := by ring
      rw [hmul1, hmul2, mul_comm _ (1 - ν), mul_div_assoc]
    linarith [hx2_pow ▸ hy_quad]

/-- Noisy scalar Hölder-quadratic trade-off bound: for `0 ≤ ν < 1`, `0 ≤ Lν`, `0 ≤ δ`, `0 < L`,
and `0 ≤ x, y`,
`2 * Lν * x ^ ν * y + 2 * δ * y - L * (x ^ 2 + y ^ 2) ≤
  (1 - ν) * (2 : ℝ) ^ (1 / (1 - ν)) * Lν ^ (2 / (1 - ν)) / L ^ ((1 + ν) / (1 - ν)) +
    2 * δ ^ 2 / L`. -/
theorem two_mul_holder_add_noise_sub_quad_le {ν Lν δ L x y : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (hLν : 0 ≤ Lν) (hδ : 0 ≤ δ) (hL : 0 < L)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * Lν * x ^ ν * y + 2 * δ * y - L * (x ^ 2 + y ^ 2) ≤
      (1 - ν) * (2 : ℝ) ^ (1 / (1 - ν)) * Lν ^ (2 / (1 - ν)) / L ^ ((1 + ν) / (1 - ν)) +
        2 * δ ^ 2 / L := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h1 := two_mul_holder_sub_quad_le hν₀ hν₁ (mul_nonneg hs2_pos.le hLν) hL hx
    (div_nonneg hy hs2_pos.le)
  have hsplit_lhs :
      2 * (Real.sqrt 2 * Lν) * x ^ ν * (y / Real.sqrt 2) - L * (x ^ 2 + (y / Real.sqrt 2) ^ 2) =
        2 * Lν * x ^ ν * y - L * x ^ 2 - (L / 2) * y ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    field_simp [hs2_pos.ne']; ring
  have hs2_pow : (Real.sqrt 2 * Lν) ^ (2 / (1 - ν)) =
      (2 : ℝ) ^ (1 / (1 - ν)) * Lν ^ (2 / (1 - ν)) := by
    rw [Real.mul_rpow hs2_pos.le hLν]
    congr 1
    rw [show (2 : ℝ) / (1 - ν) = (2 : ℝ) * (1 / (1 - ν)) by ring,
      Real.rpow_mul hs2_pos.le, Real.rpow_two, Real.sq_sqrt zero_le_two]
  rw [hsplit_lhs, hs2_pow, ← mul_assoc] at h1
  have hsL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hy_noise := Real.young_inequality_of_nonneg (mul_nonneg hsL_pos.le hy)
    (div_nonneg (mul_nonneg zero_le_two hδ) hsL_pos.le)
    ⟨by norm_num, zero_lt_two, zero_lt_two⟩
  rw [Real.rpow_two, Real.rpow_two, mul_pow, div_pow, mul_pow, Real.sq_sqrt hL.le] at hy_noise
  have hprod : (Real.sqrt L * y) * (2 * δ / Real.sqrt L) = 2 * δ * y := by
    field_simp [hsL_pos.ne']
  have hnoise : 2 * δ * y - (L / 2) * y ^ 2 ≤ 2 * δ ^ 2 / L := by
    rw [hprod] at hy_noise
    linarith [show (2 ^ 2 * δ ^ 2 / L) / 2 = 2 * δ ^ 2 / L by ring]
  linarith

/-- Convex power difference inequality: for `1 ≤ r` and `0 ≤ a ≤ b`,
`b ^ r - a ^ r ≤ r * b ^ (r - 1) * (b - a)`. -/
theorem rpow_succ_sub_rpow_le {a b r : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ r - a ^ r ≤ r * b ^ (r - 1) * (b - a) := by
  let f : ℝ → ℝ := fun t ↦ t ^ r - a ^ r
  let B : ℝ → ℝ := fun t ↦ r * b ^ (r - 1) * (t - a)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (r * x ^ (r - 1)) x :=
    fun x ↦ (Real.hasDerivAt_rpow_const (Or.inr hr)).sub_const (a ^ r)
  have hB_deriv : ∀ x : ℝ, HasDerivAt B (r * b ^ (r - 1)) x := fun x ↦ by
    simpa only [mul_one] using
      ((hasDerivAt_id' x).sub_const a).const_mul (r * b ^ (r - 1))
  exact image_le_of_deriv_right_le_deriv_boundary
    (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hf_deriv x).hasDerivWithinAt)
    (by simp [f, B])
    (fun x _ ↦ (hB_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hB_deriv x).hasDerivWithinAt)
    (fun x hx ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ha.trans hx.1) hx.2.le (sub_nonneg.mpr hr)) (zero_le_one.trans hr))
    (right_mem_Icc.mpr hab)

end Papers.arxiv_2407_17519
