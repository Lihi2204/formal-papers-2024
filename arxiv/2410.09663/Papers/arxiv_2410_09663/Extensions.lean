module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Vaziri and Huazhen Fang,
"Optimal Inferential Control of Convolutional Neural Networks", arXiv:2410.09663 (v1),
https://arxiv.org/abs/2410.09663. Original paper copyright (c) 2024 Ali Vaziri and Huazhen Fang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2410_09663.ProblemSetup

import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Convex.Deriv

/-!
# Extensions: Constraint Barriers, Input Augmentation, and Weight Tuning Invariance

This module formalizes the three methodological extensions of Section IV-C (`Discussion`) of Ali
Vaziri and Huazhen Fang, *Optimal Inferential Control of Convolutional Neural Networks*
(`arXiv:2410.09663v1`):

1. **State and input constraint barriers and softplus relaxation (`hardConstraintBarrier`,
   `softplusBarrier`, `constrainedMPCRolloutCost`)**: formalizes the indicator barrier taking `0`
   on `(-∞, 0]` and `⊤` on `(0, ∞)` alongside the smooth softplus barrier
   `φ_{α,β}(x) = (1 / α) log (1 + exp (β x))`, proving positivity, strict monotonicity, exact
   derivative, global convexity, tight hinge bounds, sharp-barrier asymptotics as `β → +∞`, and
   Weierstrass existence and asymptotic recovery for the softplus-penalized CNN MPC rollout cost.
2. **Right-transformation input augmentation and Frobenius-optimal reconstruction
   (`augmentControlInput`, `reconstructControlInput`, `onesRowMatrix`)**: formalizes `U_t = u_t T`
   and `û = Û Tᵀ (T Tᵀ)⁻¹` under `(T * Tᵀ).PosDef`, proving exact left-inverse recovery, the
   orthogonal Pythagorean Frobenius trace identity and unique global least-squares optimality, the
   column-replication choice `T = [1 … 1]` with row-average reconstruction, and rollout commutation.
3. **Proportional weight tuning invariance (`mpcRolloutCost_smul_weights`,
   `isMinOn_mpcRolloutCost_smul_weights_iff`)**: proves that scaling `R`, `Q_U`, and `Q_{ΔU}` by
   `c > 0` scales `mpcRolloutCost` by `c⁻¹`, preserves positive definiteness, weight ratios, and
   MPC minimizers over arbitrary constraint sets, and scales `I_m ⊗ (c W)` linearly in `c`.

## Main declarations (`Papers.arxiv_2410_09663.*`)

- Constraint barriers and softplus-penalized CNN MPC:
  `hardConstraintBarrier`, `monotone_hardConstraintBarrier`, `softplusBarrier`,
  `softplusBarrier_pos`, `strictMono_softplusBarrier`, `continuous_softplusBarrier`,
  `hasDerivAt_softplusBarrier`, `deriv_softplusBarrier`, `convexOn_softplusBarrier`,
  `max_lt_softplusBarrier`, `softplusBarrier_le_max_add`,
  `tendsto_softplusBarrier_atTop_of_neg`, `tendsto_softplusBarrier_atTop_nhdsGT_of_neg`,
  `tendsto_softplusBarrier_atTop_of_pos`, `constrainedMPCRolloutCost`,
  `exists_isMinOn_constrainedMPCRolloutCost`, `tendsto_constrainedMPCRolloutCost_of_feasible`,
  `tendsto_constrainedMPCRolloutCost_of_violated`, `constrainedMPCRolloutCost_nonneg`.
- Right-transformation input augmentation and reconstruction:
  `augmentControlInput`, `reconstructControlInput`, `reconstructControlInput_augmentControlInput`,
  `augmentControlInput_pythagorean_trace`, `isMinOn_univ_augmentControlInput_trace_iff`,
  `onesRowMatrix`, `onesRowMatrix_mul_transpose`, `posDef_onesRowMatrix_mul_transpose`,
  `augmentControlInput_onesRowMatrix_apply`, `reconstructControlInput_onesRowMatrix_apply`,
  `augmentControlSeq`, `reconstructControlSeq`, `rolloutControl_augmentControlInput`,
  `reconstructControlSeq_rolloutControl_augment`.
- Proportional weight tuning invariance:
  `mpcStageMatrix_smul_weights`, `mpcStageCost_smul_weights`, `mpcHorizonCost_smul_weights`,
  `mpcRolloutCost_smul_weights`, `mpcActiveRolloutCost_smul_weights`,
  `isMinOn_mpcRolloutCost_smul_weights_iff`, `posDef_and_kronecker_smul_weights`.

## Source correspondence

From `ArXiv_OIC_CNN.tex` (`arXiv:2410.09663v1`):

- Section IV-C Discussion — state/input constraints via barrier virtual observations:
  `hardConstraintBarrier`, `softplusBarrier`, `convexOn_softplusBarrier`,
  `max_lt_softplusBarrier`, `softplusBarrier_le_max_add`,
  `tendsto_softplusBarrier_atTop_of_neg`, `tendsto_softplusBarrier_atTop_of_pos`,
  `constrainedMPCRolloutCost`, `exists_isMinOn_constrainedMPCRolloutCost`,
  `tendsto_constrainedMPCRolloutCost_of_feasible`,
  `tendsto_constrainedMPCRolloutCost_of_violated`.
- Section IV-C Discussion — right-transformation input augmentation `U_t = u_t T` and
  reconstruction `û = Û Tᵀ (T Tᵀ)⁻¹`:
  `augmentControlInput`, `reconstructControlInput`,
  `reconstructControlInput_augmentControlInput`, `augmentControlInput_pythagorean_trace`,
  `isMinOn_univ_augmentControlInput_trace_iff`, `onesRowMatrix`,
  `onesRowMatrix_mul_transpose`, `augmentControlInput_onesRowMatrix_apply`,
  `reconstructControlInput_onesRowMatrix_apply`, `reconstructControlSeq`,
  `rolloutControl_augmentControlInput`.
- Section IV-C Discussion — proportional tuning of `R`, `Q_U`, and `Q_{ΔU}`:
  `mpcRolloutCost_smul_weights`, `isMinOn_mpcRolloutCost_smul_weights_iff`,
  `posDef_and_kronecker_smul_weights`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_09663

open Filter Set Real
open scoped ENNReal Kronecker Matrix Topology

/-! ### State/Input Constraint Barriers and Softplus Relaxation -/

section ConstraintBarriers

/-- Exact indicator barrier `φ(x) ∈ ℝ≥0∞` for a scalar state/input constraint `g(X_t, U_t) ≤ 0`,
evaluating to `0` when `x ≤ 0` and `⊤` (`∞`) when `0 < x`. -/
noncomputable def hardConstraintBarrier (x : ℝ) : ℝ≥0∞ :=
  if x ≤ 0 then 0 else ⊤

lemma hardConstraintBarrier_def (x : ℝ) :
    hardConstraintBarrier x = if x ≤ 0 then 0 else ⊤ := by rfl

@[simp, grind =]
theorem hardConstraintBarrier_zero : hardConstraintBarrier 0 = 0 := by
  simp [hardConstraintBarrier]

@[simp, grind =]
theorem hardConstraintBarrier_eq_zero_iff {x : ℝ} :
    hardConstraintBarrier x = 0 ↔ x ≤ 0 := by
  by_cases hx : x ≤ 0 <;> simp [hardConstraintBarrier, hx]

@[simp, grind =]
theorem hardConstraintBarrier_eq_top_iff {x : ℝ} :
    hardConstraintBarrier x = ⊤ ↔ 0 < x := by
  by_cases hx : x ≤ 0
  · simp [hardConstraintBarrier, hx, not_lt.mpr hx]
  · simp [hardConstraintBarrier, hx, lt_of_not_ge hx]

/-- The hard indicator barrier `hardConstraintBarrier` is monotone on `ℝ`. -/
theorem monotone_hardConstraintBarrier : Monotone hardConstraintBarrier := by
  intro x y hxy
  by_cases hy : y ≤ 0
  · simp [hardConstraintBarrier, hxy.trans hy, hy]
  · simp [hardConstraintBarrier, hy]

/-- Adjustable smooth softplus barrier `φ_{α,β}(x) = (1 / α) log (1 + exp (β x))` approximating
`hardConstraintBarrier` for positive tuning parameters `α, β > 0`. -/
noncomputable def softplusBarrier (α β x : ℝ) : ℝ :=
  (1 / α) * Real.log (1 + Real.exp (β * x))

lemma softplusBarrier_def (α β x : ℝ) :
    softplusBarrier α β x = (1 / α) * Real.log (1 + Real.exp (β * x)) := by rfl

@[simp, grind =]
theorem softplusBarrier_zero (α β : ℝ) :
    softplusBarrier α β 0 = Real.log 2 / α := by
  rw [softplusBarrier_def, mul_zero, Real.exp_zero]
  norm_num
  ring

/-- For `0 < α`, `softplusBarrier α β x` is strictly positive at every `x : ℝ`. -/
theorem softplusBarrier_pos {α : ℝ} (hα : 0 < α) (β x : ℝ) :
    0 < softplusBarrier α β x := by
  rw [softplusBarrier_def]
  exact mul_pos (one_div_pos.mpr hα) (Real.log_pos (by linarith [Real.exp_pos (β * x)]))

/-- For `0 < α` and `0 < β`, `softplusBarrier α β` is strictly increasing on `ℝ`. -/
theorem strictMono_softplusBarrier {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMono (softplusBarrier α β) := by
  intro x y hxy
  rw [softplusBarrier_def, softplusBarrier_def]
  refine mul_lt_mul_of_pos_left ?_ (one_div_pos.mpr hα)
  exact Real.log_lt_log (by positivity)
    (by linarith [Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hβ)])

/-- For `0 < α` and `0 < β`, `softplusBarrier α β` is monotone on `ℝ`. -/
theorem monotone_softplusBarrier {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Monotone (softplusBarrier α β) :=
  (strictMono_softplusBarrier hα hβ).monotone

/-- For all parameters `α, β : ℝ`, `x ↦ softplusBarrier α β x` is continuous on `ℝ`. -/
theorem continuous_softplusBarrier (α β : ℝ) : Continuous (softplusBarrier α β) := by
  rw [funext (softplusBarrier_def α β)]
  have hinner : Continuous fun x : ℝ ↦ 1 + Real.exp (β * x) :=
    continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  exact continuous_const.mul (hinner.log fun x ↦ ne_of_gt (by linarith [Real.exp_pos (β * x)]))

/-- Exact pointwise derivative of `softplusBarrier α β`:
`d/dx [(1 / α) log (1 + exp (β x))] = (β / α) * (exp (β x) / (1 + exp (β x)))`. -/
theorem hasDerivAt_softplusBarrier (α β x : ℝ) :
    HasDerivAt (softplusBarrier α β)
      ((β / α) * (Real.exp (β * x) / (1 + Real.exp (β * x)))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ β * y) (β * 1) x := (hasDerivAt_id' x).const_mul β
  rw [mul_one] at hlin
  have hexp : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp (β * y)) (Real.exp (β * x) * β) x :=
    hlin.exp.const_add 1
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + Real.exp (β * y)))
      ((Real.exp (β * x) * β) / (1 + Real.exp (β * x))) x :=
    hexp.log (by positivity)
  rw [show (β / α) * (Real.exp (β * x) / (1 + Real.exp (β * x))) =
      (1 / α) * ((Real.exp (β * x) * β) / (1 + Real.exp (β * x))) by ring]
  exact hlog.const_mul (1 / α)

/-- `softplusBarrier α β` is differentiable everywhere on `ℝ`. -/
theorem differentiable_softplusBarrier (α β : ℝ) :
    Differentiable ℝ (softplusBarrier α β) :=
  fun x ↦ (hasDerivAt_softplusBarrier α β x).differentiableAt

/-- Closed-form logistic expression for `deriv (softplusBarrier α β) x`. -/
@[simp, grind =]
theorem deriv_softplusBarrier (α β x : ℝ) :
    deriv (softplusBarrier α β) x =
      (β / α) * (Real.exp (β * x) / (1 + Real.exp (β * x))) :=
  (hasDerivAt_softplusBarrier α β x).deriv

/-- For `0 < α` and `0 < β`, `deriv (softplusBarrier α β) x` is strictly positive everywhere. -/
theorem deriv_softplusBarrier_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    0 < deriv (softplusBarrier α β) x := by
  rw [deriv_softplusBarrier]
  positivity

/-- For `0 < α` and `0 < β`, the derivative `deriv (softplusBarrier α β)` is strictly increasing. -/
theorem strictMono_deriv_softplusBarrier {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMono (deriv (softplusBarrier α β)) := by
  intro x y hxy
  rw [deriv_softplusBarrier, deriv_softplusBarrier]
  refine mul_lt_mul_of_pos_left ?_ (div_pos hβ hα)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hβ)]

/-- For `0 < α` and `0 < β`, `softplusBarrier α β` is strictly convex on `ℝ`. -/
theorem strictConvexOn_softplusBarrier {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictConvexOn ℝ Set.univ (softplusBarrier α β) :=
  (strictMono_deriv_softplusBarrier hα hβ).strictConvexOn_univ_of_deriv
    (continuous_softplusBarrier α β)

/-- For `0 < α` and `0 < β`, `softplusBarrier α β` is convex on `ℝ`. -/
theorem convexOn_softplusBarrier {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ConvexOn ℝ Set.univ (softplusBarrier α β) :=
  (strictConvexOn_softplusBarrier hα hβ).convexOn

/-- Strict lower bound of `softplusBarrier α β x` by `max 0 ((β / α) x)` for `0 < α`. -/
theorem max_lt_softplusBarrier {α : ℝ} (hα : 0 < α) (β x : ℝ) :
    max 0 ((β / α) * x) < softplusBarrier α β x := by
  refine max_lt (softplusBarrier_pos hα β x) ?_
  rw [softplusBarrier_def]
  have hlog : β * x < Real.log (1 + Real.exp (β * x)) := calc
    β * x = Real.log (Real.exp (β * x)) := (Real.log_exp (β * x)).symm
    _ < Real.log (1 + Real.exp (β * x)) :=
      Real.log_lt_log (Real.exp_pos _) (by linarith [Real.exp_pos (β * x)])
  have hmul := mul_lt_mul_of_pos_left hlog (one_div_pos.mpr hα)
  rwa [show (1 / α) * (β * x) = (β / α) * x by ring] at hmul

/-- Tight upper bound `softplusBarrier α β x ≤ max 0 ((β / α) x) + log 2 / α` showing uniform
approximation error at most `log 2 / α` across `ℝ`. -/
theorem softplusBarrier_le_max_add {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    softplusBarrier α β x ≤ max 0 ((β / α) * x) + Real.log 2 / α := by
  rw [softplusBarrier_def]
  rcases le_total x 0 with hx | hx
  · have hexp : Real.exp (β * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le hx)
    have hlog : Real.log (1 + Real.exp (β * x)) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith)
    have hmul : (1 / α) * Real.log (1 + Real.exp (β * x)) ≤ Real.log 2 / α := by
      simpa only [one_div_mul_eq_div] using
        mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr hα.le)
    linarith [le_max_left 0 ((β / α) * x)]
  · have hexp : 1 + Real.exp (β * x) ≤ 2 * Real.exp (β * x) := by
      linarith [Real.one_le_exp (mul_nonneg hβ.le hx)]
    have hlog : Real.log (1 + Real.exp (β * x)) ≤ Real.log 2 + β * x := calc
      Real.log (1 + Real.exp (β * x))
        ≤ Real.log (2 * Real.exp (β * x)) := Real.log_le_log (by positivity) hexp
      _ = Real.log 2 + Real.log (Real.exp (β * x)) :=
        Real.log_mul (by norm_num) (Real.exp_pos _).ne'
      _ = Real.log 2 + β * x := by rw [Real.log_exp]
    have hmul := mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr hα.le)
    rw [max_eq_right (mul_nonneg (div_nonneg hβ.le hα.le) hx)]
    linarith [show (1 / α) * (Real.log 2 + β * x) = (β / α) * x + Real.log 2 / α by ring]

/-- Sharp-barrier interior convergence: for strictly satisfied constraint value `x < 0`,
`softplusBarrier α β x → 0` as `β → +∞`. -/
theorem tendsto_softplusBarrier_atTop_of_neg (α : ℝ) {x : ℝ} (hx : x < 0) :
    Tendsto (fun β ↦ softplusBarrier α β x) atTop (𝓝 0) := by
  have hid : Tendsto (fun β : ℝ ↦ β) atTop atTop := fun _ h ↦ h
  have hmul : Tendsto (fun β : ℝ ↦ β * x) atTop atBot := hid.atTop_mul_const_of_neg hx
  have hexp : Tendsto (fun β : ℝ ↦ 1 + Real.exp (β * x)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp hmul)
  rw [add_zero] at hexp
  have hlog : Tendsto (fun β : ℝ ↦ Real.log (1 + Real.exp (β * x))) atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hexp
  rw [Real.log_one] at hlog
  have hres : Tendsto (fun β : ℝ ↦ (1 / α) * Real.log (1 + Real.exp (β * x)))
      atTop (𝓝 ((1 / α) * 0)) := hlog.const_mul (1 / α)
  rwa [mul_zero] at hres

/-- For `0 < α` and `x < 0`, `softplusBarrier α β x` converges to `0` strictly from above (`𝓝[>] 0`)
as `β → +∞`. -/
theorem tendsto_softplusBarrier_atTop_nhdsGT_of_neg {α x : ℝ} (hα : 0 < α) (hx : x < 0) :
    Tendsto (fun β ↦ softplusBarrier α β x) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_softplusBarrier_atTop_of_neg α hx)
    (Eventually.of_forall fun β ↦ softplusBarrier_pos hα β x)

/-- Sharp-barrier exterior blow-up: for fixed `0 < α` and violated constraint value `0 < x`,
`softplusBarrier α β x → +∞` as `β → +∞`. -/
theorem tendsto_softplusBarrier_atTop_of_pos {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    Tendsto (fun β ↦ softplusBarrier α β x) atTop atTop := by
  have hid : Tendsto (fun β : ℝ ↦ β) atTop atTop := fun _ h ↦ h
  have hlin : Tendsto (fun β : ℝ ↦ (x / α) * β) atTop atTop :=
    Tendsto.const_mul_atTop (div_pos hx hα) hid
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β _
  have hlt := max_lt_softplusBarrier hα β x
  have hle : (x / α) * β ≤ max 0 ((β / α) * x) := by
    rw [show (x / α) * β = (β / α) * x by ring]
    exact le_max_right 0 _
  exact hle.trans hlt.le

section ConstrainedMPC
variable {n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
  (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
  (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)

/-- Softplus-barrier-penalized CNN MPC rollout objective induced by augmenting the virtual
observation at each horizon step `t : Fin (H + 1)` with `z_t = φ_{α,β}(g(X_t, U_t)) + ε_t`
(`ε_t ~ N(0, σ²)`, intended regime `0 < α, β, σ`) and zero reference `z^{\mathrm{ref}} = 0`.
Under Lean's totalized division `x / 0 = 0`, setting `α = 0` or `σ = 0` collapses the barrier
penalty identically to `0`, whereas `tendsto_constrainedMPCRolloutCost_of_violated` explicitly
guards `0 < α` and `0 < σ`. -/
noncomputable def constrainedMPCRolloutCost
    (g : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin l) (Fin m) ℝ → ℝ) (α β σ : ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) : ℝ :=
  mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀ w +
    ∑ t : Fin (H + 1),
      (softplusBarrier α β (g (rolloutState Θ X₀ U₀ w t) (rolloutControl U₀ w t))) ^ 2 / σ ^ 2

lemma constrainedMPCRolloutCost_def
    (g : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin l) (Fin m) ℝ → ℝ) (α β σ : ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    constrainedMPCRolloutCost Θ Xref Uref R QU QdU g α β σ X₀ U₀ dU₀ w =
      mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀ w +
        ∑ t : Fin (H + 1),
          (softplusBarrier α β
            (g (rolloutState Θ X₀ U₀ w t) (rolloutControl U₀ w t))) ^ 2 / σ ^ 2 := by rfl

/-- The softplus-penalized rollout cost upper-bounds the unconstrained `mpcRolloutCost`. -/
theorem mpcRolloutCost_le_constrainedMPCRolloutCost
    (g : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin l) (Fin m) ℝ → ℝ) (α β σ : ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀ w ≤
      constrainedMPCRolloutCost Θ Xref Uref R QU QdU g α β σ X₀ U₀ dU₀ w := by
  rw [constrainedMPCRolloutCost_def]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Whenever `Θ.act` and `Function.uncurry g` are continuous, `constrainedMPCRolloutCost` is
continuous on `Fin H → Matrix (Fin l) (Fin m) ℝ`. -/
theorem continuous_constrainedMPCRolloutCost (hact : Continuous Θ.act)
    {g : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin l) (Fin m) ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) (α β σ : ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ) :
    Continuous (constrainedMPCRolloutCost (H := H) Θ Xref Uref R QU QdU g α β σ X₀ U₀ dU₀) := by
  rw [funext (constrainedMPCRolloutCost_def Θ Xref Uref R QU QdU g α β σ X₀ U₀ dU₀)]
  refine (continuous_mpcRolloutCost H Θ hact Xref Uref R QU QdU X₀ U₀ dU₀).add ?_
  refine continuous_finsetSum _ fun t _ ↦ ?_
  have hg_t : Continuous fun w : Fin H → Matrix (Fin l) (Fin m) ℝ ↦
      g (rolloutState Θ X₀ U₀ w t) (rolloutControl U₀ w t) :=
    hg.comp ((continuous_rolloutState Θ hact X₀ U₀ t).prodMk (continuous_rolloutControl U₀ t))
  exact (((continuous_softplusBarrier α β).comp hg_t).pow 2).div_const (σ ^ 2)

/-- **Weierstrass global minimizer existence for softplus-constrained CNN MPC**: if `Θ.act` and
`Function.uncurry g` are continuous and `S` is nonempty and compact, `constrainedMPCRolloutCost`
attains a global minimum on `S`. -/
theorem exists_isMinOn_constrainedMPCRolloutCost (hact : Continuous Θ.act)
    {g : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin l) (Fin m) ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) (α β σ : ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {S : Set (Fin H → Matrix (Fin l) (Fin m) ℝ)}
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) :
    ∃ wStar ∈ S,
      IsMinOn (constrainedMPCRolloutCost Θ Xref Uref R QU QdU g α β σ X₀ U₀ dU₀) S wStar :=
  hS_comp.exists_isMinOn hS_ne
    (continuous_constrainedMPCRolloutCost Θ Xref Uref R QU QdU hact hg α β σ X₀ U₀ dU₀).continuousOn

private lemma tendsto_sum_zero {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} (hf : ∀ i, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun β ↦ ∑ i : ι, f i β) atTop (𝓝 0) := by
  classical
  suffices ∀ s : Finset ι, Tendsto (fun β ↦ ∑ i ∈ s, f i β) atTop (𝓝 0) from this Finset.univ
  intro s
  refine Finset.induction_on s tendsto_const_nhds fun i s his ih ↦ ?_
  have hadd := (hf i).add ih
  rw [add_zero] at hadd
  exact hadd.congr fun β ↦ (Finset.sum_insert his).symm

/-- On any strictly feasible rollout satisfying `g(X_t, U_t) < 0` across all `t : Fin (H + 1)`,
`constrainedMPCRolloutCost` converges to the unpenalized `mpcRolloutCost` as `β → +∞`
(holding throughout the intended regime `0 < α, 0 < σ`, and trivially at `α = 0` or `σ = 0`
under totalized division). -/
theorem tendsto_constrainedMPCRolloutCost_of_feasible
    (g : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin l) (Fin m) ℝ → ℝ) (α σ : ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {w : Fin H → Matrix (Fin l) (Fin m) ℝ}
    (hfeas : ∀ t : Fin (H + 1), g (rolloutState Θ X₀ U₀ w t) (rolloutControl U₀ w t) < 0) :
    Tendsto (fun β ↦ constrainedMPCRolloutCost Θ Xref Uref R QU QdU g α β σ X₀ U₀ dU₀ w)
      atTop (𝓝 (mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀ w)) := by
  have hsum : Tendsto (fun β : ℝ ↦ ∑ t : Fin (H + 1),
      (softplusBarrier α β (g (rolloutState Θ X₀ U₀ w t) (rolloutControl U₀ w t))) ^ 2 / σ ^ 2)
      atTop (𝓝 0) :=
    tendsto_sum_zero fun t ↦ by
      have ht := ((tendsto_softplusBarrier_atTop_of_neg α (hfeas t)).pow 2).div_const (σ ^ 2)
      rwa [zero_pow (by norm_num), zero_div] at ht
  have htot := tendsto_const_nhds (x := mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀ w) |>.add hsum
  rwa [add_zero] at htot

/-- On any constraint-violating rollout with `0 < g(X_{t₀}, U_{t₀})` at some horizon step `t₀`,
for `0 < α` and `0 < σ`, `constrainedMPCRolloutCost` diverges to `+∞` as `β → +∞`. -/
theorem tendsto_constrainedMPCRolloutCost_of_violated
    (g : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin l) (Fin m) ℝ → ℝ)
    {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {w : Fin H → Matrix (Fin l) (Fin m) ℝ} {t₀ : Fin (H + 1)}
    (hviol : 0 < g (rolloutState Θ X₀ U₀ w t₀) (rolloutControl U₀ w t₀)) :
    Tendsto (fun β ↦ constrainedMPCRolloutCost Θ Xref Uref R QU QdU g α β σ X₀ U₀ dU₀ w)
      atTop atTop := by
  have hterm : Tendsto (fun β : ℝ ↦
      (softplusBarrier α β (g (rolloutState Θ X₀ U₀ w t₀) (rolloutControl U₀ w t₀))) ^ 2 / σ ^ 2)
      atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_softplusBarrier_atTop_of_pos hα hviol)).atTop_div_const (pow_pos hσ 2)
  have hadd : Tendsto (fun β : ℝ ↦ mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀ w +
      (softplusBarrier α β (g (rolloutState Θ X₀ U₀ w t₀) (rolloutControl U₀ w t₀))) ^ 2 / σ ^ 2)
      atTop atTop :=
    tendsto_atTop_add_const_left _ _ hterm
  refine tendsto_atTop_mono (fun β ↦ ?_) hadd
  rw [constrainedMPCRolloutCost_def]
  have hle := Finset.single_le_sum
    (f := fun t : Fin (H + 1) ↦
      (softplusBarrier α β (g (rolloutState Θ X₀ U₀ w t) (rolloutControl U₀ w t))) ^ 2 / σ ^ 2)
    (fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ t₀)
  linarith

end ConstrainedMPC

/-- Under positive-definite weights `R`, `QU`, `QdU`, `constrainedMPCRolloutCost` is nonnegative. -/
theorem constrainedMPCRolloutCost_nonneg {n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    (hR : R.PosDef) (hQU : QU.PosDef) (hQdU : QdU.PosDef)
    (g : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin l) (Fin m) ℝ → ℝ) (α β σ : ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    0 ≤ constrainedMPCRolloutCost Θ Xref Uref R QU QdU g α β σ X₀ U₀ dU₀ w :=
  (mpcRolloutCost_nonneg Θ Xref Uref hR hQU hQdU X₀ U₀ dU₀ w).trans
    (mpcRolloutCost_le_constrainedMPCRolloutCost Θ Xref Uref R QU QdU g α β σ X₀ U₀ dU₀ w)

end ConstraintBarriers

/-! ### Right-Transformation Input Augmentation and Least-Squares Reconstruction -/

section InputAugmentation

/-- Right-transformation input augmentation `U = u * T` mapping a reduced-column control matrix
`u : Matrix (Fin l) (Fin r) ℝ` into the state column space `Matrix (Fin l) (Fin m) ℝ`. -/
def augmentControlInput {l r m : ℕ} (T : Matrix (Fin r) (Fin m) ℝ)
    (u : Matrix (Fin l) (Fin r) ℝ) : Matrix (Fin l) (Fin m) ℝ := u * T

lemma augmentControlInput_def {l r m : ℕ} (T : Matrix (Fin r) (Fin m) ℝ)
    (u : Matrix (Fin l) (Fin r) ℝ) : augmentControlInput T u = u * T := by rfl

@[simp, grind =]
theorem augmentControlInput_zero {l r m : ℕ} (T : Matrix (Fin r) (Fin m) ℝ) :
    augmentControlInput T (0 : Matrix (Fin l) (Fin r) ℝ) = 0 := by
  rw [augmentControlInput_def, Matrix.zero_mul]

@[simp, grind =]
theorem augmentControlInput_add {l r m : ℕ} (T : Matrix (Fin r) (Fin m) ℝ)
    (u₁ u₂ : Matrix (Fin l) (Fin r) ℝ) :
    augmentControlInput T (u₁ + u₂) = augmentControlInput T u₁ + augmentControlInput T u₂ := by
  rw [augmentControlInput_def, augmentControlInput_def, augmentControlInput_def, Matrix.add_mul]

@[simp, grind =]
theorem augmentControlInput_sub {l r m : ℕ} (T : Matrix (Fin r) (Fin m) ℝ)
    (u₁ u₂ : Matrix (Fin l) (Fin r) ℝ) :
    augmentControlInput T (u₁ - u₂) = augmentControlInput T u₁ - augmentControlInput T u₂ := by
  rw [augmentControlInput_def, augmentControlInput_def, augmentControlInput_def, Matrix.sub_mul]

@[simp, grind =]
theorem augmentControlInput_smul {l r m : ℕ} (T : Matrix (Fin r) (Fin m) ℝ)
    (c : ℝ) (u : Matrix (Fin l) (Fin r) ℝ) :
    augmentControlInput T (c • u) = c • augmentControlInput T u := by
  rw [augmentControlInput_def, augmentControlInput_def, Matrix.smul_mul]

/-- Right-Moore–Penrose control reconstruction `û = U * Tᵀ * (T * Tᵀ)⁻¹` recovering a
reduced-column control matrix in `Matrix (Fin l) (Fin r) ℝ` from `U : Matrix (Fin l) (Fin m) ℝ`. -/
noncomputable def reconstructControlInput {l r m : ℕ} (T : Matrix (Fin r) (Fin m) ℝ)
    (U : Matrix (Fin l) (Fin m) ℝ) : Matrix (Fin l) (Fin r) ℝ := U * Tᵀ * (T * Tᵀ)⁻¹

lemma reconstructControlInput_def {l r m : ℕ} (T : Matrix (Fin r) (Fin m) ℝ)
    (U : Matrix (Fin l) (Fin m) ℝ) : reconstructControlInput T U = U * Tᵀ * (T * Tᵀ)⁻¹ := by rfl

/-- **Exact left-inverse recovery**: whenever `(T * Tᵀ).PosDef`, `reconstructControlInput T`
recovers `u` identically from `augmentControlInput T u = u * T`. -/
@[simp, grind =]
theorem reconstructControlInput_augmentControlInput {l r m : ℕ}
    {T : Matrix (Fin r) (Fin m) ℝ} (hT : (T * Tᵀ).PosDef)
    (u : Matrix (Fin l) (Fin r) ℝ) :
    reconstructControlInput T (augmentControlInput T u) = u := by
  rw [reconstructControlInput_def, augmentControlInput_def, Matrix.mul_assoc u T Tᵀ,
    Matrix.mul_assoc u (T * Tᵀ) _,
    Matrix.mul_nonsing_inv (T * Tᵀ) (isUnit_iff_ne_zero.mpr hT.det_pos.ne'), Matrix.mul_one]

/-- Normal-equation orthogonality: the reconstruction residual
`U - augmentControlInput T (reconstructControlInput T U)` is right-orthogonal to `Tᵀ`. -/
theorem reconstructControlInput_residual_mul_transpose {l r m : ℕ}
    {T : Matrix (Fin r) (Fin m) ℝ} (hT : (T * Tᵀ).PosDef)
    (U : Matrix (Fin l) (Fin m) ℝ) :
    (U - augmentControlInput T (reconstructControlInput T U)) * Tᵀ = 0 := by
  rw [augmentControlInput_def, reconstructControlInput_def, Matrix.sub_mul,
    Matrix.mul_assoc (U * Tᵀ * (T * Tᵀ)⁻¹) T Tᵀ,
    Matrix.mul_assoc (U * Tᵀ) (T * Tᵀ)⁻¹ (T * Tᵀ),
    Matrix.nonsing_inv_mul (T * Tᵀ) (isUnit_iff_ne_zero.mpr hT.det_pos.ne'),
    Matrix.mul_one, sub_self]

private lemma trace_mul_transpose_self_eq_sum_sq {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    (M * Mᵀ).trace = ∑ i : Fin p, ∑ j : Fin q, (M i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma trace_mul_transpose_self_nonneg {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    0 ≤ (M * Mᵀ).trace := by
  rw [trace_mul_transpose_self_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma trace_mul_transpose_self_eq_zero_iff {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    (M * Mᵀ).trace = 0 ↔ M = 0 := by
  rw [trace_mul_transpose_self_eq_sum_sq]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by subst h0; simp⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j)).mp h0
  ext i j
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg (M i j')).mp
    (hi i (Finset.mem_univ i)) j (Finset.mem_univ j))

/-- **Orthogonal Pythagorean Frobenius trace identity**: for every `U : Matrix (Fin l) (Fin m) ℝ`
and candidate `u : Matrix (Fin l) (Fin r) ℝ`, under `(T * Tᵀ).PosDef` the squared Frobenius
reconstruction error decomposes orthogonally around `reconstructControlInput T U`. -/
theorem augmentControlInput_pythagorean_trace {l r m : ℕ}
    {T : Matrix (Fin r) (Fin m) ℝ} (hT : (T * Tᵀ).PosDef)
    (U : Matrix (Fin l) (Fin m) ℝ) (u : Matrix (Fin l) (Fin r) ℝ) :
    ((U - augmentControlInput T u) * (U - augmentControlInput T u)ᵀ).trace =
      ((U - augmentControlInput T (reconstructControlInput T U)) *
          (U - augmentControlInput T (reconstructControlInput T U))ᵀ).trace +
        (((reconstructControlInput T U - u) * T) *
          ((reconstructControlInput T U - u) * T)ᵀ).trace := by
  set uStar := reconstructControlInput T U
  set E := U - augmentControlInput T uStar
  set D := (uStar - u) * T
  have hsplit : U - augmentControlInput T u = E + D := by
    simp only [E, D, augmentControlInput_def, Matrix.sub_mul]
    abel
  have hET : E * Tᵀ = 0 := reconstructControlInput_residual_mul_transpose hT U
  have hED : E * Dᵀ = 0 := by
    rw [show Dᵀ = Tᵀ * (uStar - u)ᵀ from Matrix.transpose_mul (uStar - u) T,
      ← Matrix.mul_assoc, hET, Matrix.zero_mul]
  have hDE : D * Eᵀ = 0 := by
    rw [← Matrix.transpose_transpose (D * Eᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
      hED, Matrix.transpose_zero]
  have hmat : (E + D) * (E + D)ᵀ = E * Eᵀ + D * Dᵀ := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hED, hDE,
      add_zero, zero_add]
  rw [hsplit, hmat, Matrix.trace_add]

/-- Frobenius least-squares inequality: `reconstructControlInput T U` minimizes the squared
Frobenius error `tr((U - u T)(U - u T)ᵀ)` over all `u : Matrix (Fin l) (Fin r) ℝ`. -/
theorem reconstructControlInput_trace_le {l r m : ℕ}
    {T : Matrix (Fin r) (Fin m) ℝ} (hT : (T * Tᵀ).PosDef)
    (U : Matrix (Fin l) (Fin m) ℝ) (u : Matrix (Fin l) (Fin r) ℝ) :
    ((U - augmentControlInput T (reconstructControlInput T U)) *
        (U - augmentControlInput T (reconstructControlInput T U))ᵀ).trace ≤
      ((U - augmentControlInput T u) * (U - augmentControlInput T u)ᵀ).trace := by
  rw [augmentControlInput_pythagorean_trace hT U u]
  exact le_add_of_nonneg_right (trace_mul_transpose_self_nonneg _)

/-- Exact equality characterization in Frobenius reconstruction: a candidate `u` achieves the
minimum squared Frobenius error if and only if `u = reconstructControlInput T U`. -/
theorem reconstructControlInput_trace_eq_iff {l r m : ℕ}
    {T : Matrix (Fin r) (Fin m) ℝ} (hT : (T * Tᵀ).PosDef)
    (U : Matrix (Fin l) (Fin m) ℝ) (u : Matrix (Fin l) (Fin r) ℝ) :
    ((U - augmentControlInput T u) * (U - augmentControlInput T u)ᵀ).trace =
        ((U - augmentControlInput T (reconstructControlInput T U)) *
          (U - augmentControlInput T (reconstructControlInput T U))ᵀ).trace ↔
      u = reconstructControlInput T U := by
  rw [augmentControlInput_pythagorean_trace hT U u, add_eq_left,
    trace_mul_transpose_self_eq_zero_iff]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by subst h0; simp⟩
  have hrec := congrArg (reconstructControlInput T) h0
  simp only [← augmentControlInput_def, reconstructControlInput_augmentControlInput hT,
    reconstructControlInput_def, Matrix.zero_mul] at hrec
  exact (sub_eq_zero.mp hrec).symm

/-- **Unique global Frobenius least-squares optimality of `reconstructControlInput`**: under
`(T * Tᵀ).PosDef`, `reconstructControlInput T U` is the unique global minimizer of
`u ↦ tr((U - u T)(U - u T)ᵀ)` on `Set.univ`. -/
theorem isMinOn_univ_augmentControlInput_trace_iff {l r m : ℕ}
    {T : Matrix (Fin r) (Fin m) ℝ} (hT : (T * Tᵀ).PosDef)
    (U : Matrix (Fin l) (Fin m) ℝ) (u : Matrix (Fin l) (Fin r) ℝ) :
    IsMinOn (fun v ↦ ((U - augmentControlInput T v) * (U - augmentControlInput T v)ᵀ).trace)
      Set.univ u ↔ u = reconstructControlInput T U := by
  refine ⟨fun hmin ↦ ?_, fun h0 ↦ by
    subst h0; exact fun v _ ↦ reconstructControlInput_trace_le hT U v⟩
  exact (reconstructControlInput_trace_eq_iff hT U u).mp
    (le_antisymm (hmin (Set.mem_univ _)) (reconstructControlInput_trace_le hT U u))

/-- All-ones row matrix `T = [1 … 1] ∈ ℝ^{1 × m}` repeating a single-column control vector across
all `m` columns. -/
def onesRowMatrix (m : ℕ) : Matrix (Fin 1) (Fin m) ℝ :=
  Matrix.of fun _ _ ↦ 1

lemma onesRowMatrix_def (m : ℕ) : onesRowMatrix m = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp, grind =]
theorem onesRowMatrix_apply (m : ℕ) (i : Fin 1) (j : Fin m) : onesRowMatrix m i j = 1 := by rfl

/-- Gram identity `onesRowMatrix m * (onesRowMatrix m)ᵀ = m • I_1`. -/
@[simp, grind =]
theorem onesRowMatrix_mul_transpose (m : ℕ) :
    onesRowMatrix m * (onesRowMatrix m)ᵀ = (m : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

/-- For `[NeZero m]`, `onesRowMatrix m * (onesRowMatrix m)ᵀ` is positive definite. -/
theorem posDef_onesRowMatrix_mul_transpose {m : ℕ} [NeZero m] :
    (onesRowMatrix m * (onesRowMatrix m)ᵀ).PosDef := by
  rw [onesRowMatrix_mul_transpose]
  exact Matrix.PosDef.one.smul (Nat.cast_pos.mpr (NeZero.pos m))

/-- Augmenting a column vector `u : Matrix (Fin l) (Fin 1) ℝ` by `onesRowMatrix m` replicates
`u i 0` identically across all `j : Fin m` columns. -/
@[simp, grind =]
theorem augmentControlInput_onesRowMatrix_apply {l m : ℕ}
    (u : Matrix (Fin l) (Fin 1) ℝ) (i : Fin l) (j : Fin m) :
    augmentControlInput (onesRowMatrix m) u i j = u i 0 := by
  rw [augmentControlInput_def, Matrix.mul_apply, Fin.sum_univ_one, onesRowMatrix_apply, mul_one]

private lemma inv_smul_matrix {p : ℕ} {c : ℝ} (hc : c ≠ 0) (W : Matrix (Fin p) (Fin p) ℝ) :
    (c • W)⁻¹ = c⁻¹ • W⁻¹ := by
  rcases eq_or_ne p 0 with rfl | _
  · exact Subsingleton.elim _ _
  · by_cases hW : IsUnit W.det
    · refine Matrix.inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, Matrix.nonsing_inv_mul W hW, one_smul]
    · have hdet0 : W.det = 0 := not_ne_iff.mp (hW ∘ isUnit_iff_ne_zero.mpr)
      have hcW : ¬ IsUnit (c • W).det := by
        rw [Matrix.det_smul, Fintype.card_fin, hdet0, mul_zero]; exact not_isUnit_zero
      rw [Matrix.nonsing_inv_apply_not_isUnit W hW, Matrix.nonsing_inv_apply_not_isUnit (c • W) hcW,
        smul_zero]

/-- Reconstructing a column control input from `U : Matrix (Fin l) (Fin m) ℝ` via `onesRowMatrix m`
for `[NeZero m]` computes the exact row-wise arithmetic mean `(1 / m) * ∑ j, U i j`. -/
theorem reconstructControlInput_onesRowMatrix_apply {l m : ℕ} [NeZero m]
    (U : Matrix (Fin l) (Fin m) ℝ) (i : Fin l) :
    reconstructControlInput (onesRowMatrix m) U i 0 =
      (1 / (m : ℝ)) * ∑ j : Fin m, U i j := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [reconstructControlInput_def, onesRowMatrix_mul_transpose, inv_smul_matrix hm, inv_one,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, Matrix.mul_apply]
  simp [one_div]

/-- Horizon-level right-transformation input augmentation lifting `augmentControlInput T` pointwise
to `(H + 1)`-step control sequences. -/
def augmentControlSeq {l r m H : ℕ} (T : Matrix (Fin r) (Fin m) ℝ)
    (uSeq : Fin (H + 1) → Matrix (Fin l) (Fin r) ℝ) (t : Fin (H + 1)) : Matrix (Fin l) (Fin m) ℝ :=
  augmentControlInput T (uSeq t)

lemma augmentControlSeq_def {l r m H : ℕ} (T : Matrix (Fin r) (Fin m) ℝ)
    (uSeq : Fin (H + 1) → Matrix (Fin l) (Fin r) ℝ) (t : Fin (H + 1)) :
    augmentControlSeq T uSeq t = augmentControlInput T (uSeq t) := by rfl

@[simp, grind =]
theorem augmentControlSeq_apply {l r m H : ℕ} (T : Matrix (Fin r) (Fin m) ℝ)
    (uSeq : Fin (H + 1) → Matrix (Fin l) (Fin r) ℝ) (t : Fin (H + 1)) :
    augmentControlSeq T uSeq t = augmentControlInput T (uSeq t) := by rfl

/-- Horizon-level control sequence reconstruction `û_{k|k:k+H} = Û_{k|k:k+H} Tᵀ (T Tᵀ)⁻¹` lifting
`reconstructControlInput T` across `Fin (H + 1)`. -/
noncomputable def reconstructControlSeq {l r m H : ℕ} (T : Matrix (Fin r) (Fin m) ℝ)
    (USeq : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) (t : Fin (H + 1)) : Matrix (Fin l) (Fin r) ℝ :=
  reconstructControlInput T (USeq t)

lemma reconstructControlSeq_def {l r m H : ℕ} (T : Matrix (Fin r) (Fin m) ℝ)
    (USeq : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) (t : Fin (H + 1)) :
    reconstructControlSeq T USeq t = reconstructControlInput T (USeq t) := by rfl

@[simp, grind =]
theorem reconstructControlSeq_apply {l r m H : ℕ} (T : Matrix (Fin r) (Fin m) ℝ)
    (USeq : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) (t : Fin (H + 1)) :
    reconstructControlSeq T USeq t = reconstructControlInput T (USeq t) := by rfl

/-- Exact horizon left-inverse recovery `reconstructControlSeq T (augmentControlSeq T uSeq) = uSeq`
under `(T * Tᵀ).PosDef`. -/
@[simp, grind =]
theorem reconstructControlSeq_augmentControlSeq {l r m H : ℕ} {T : Matrix (Fin r) (Fin m) ℝ}
    (hT : (T * Tᵀ).PosDef) (uSeq : Fin (H + 1) → Matrix (Fin l) (Fin r) ℝ) :
    reconstructControlSeq T (augmentControlSeq T uSeq) = uSeq := by
  ext t i j; simp [hT]

/-- Incremental horizon rollout `rolloutControl` commutes with `augmentControlInput T`. -/
theorem rolloutControl_augmentControlInput {l r m H : ℕ} (T : Matrix (Fin r) (Fin m) ℝ)
    (u₀ : Matrix (Fin l) (Fin r) ℝ) (du : Fin H → Matrix (Fin l) (Fin r) ℝ) :
    rolloutControl (augmentControlInput T u₀) (fun s ↦ augmentControlInput T (du s)) =
      augmentControlSeq T (rolloutControl u₀ du) := by
  funext t
  refine Fin.induction (by simp) (fun s ih ↦ ?_) t
  simp [ih]

/-- Reconstructing the rollout of augmented initial input and increments recovers
`rolloutControl u₀ du` identically when `(T * Tᵀ).PosDef`. -/
theorem reconstructControlSeq_rolloutControl_augment {l r m H : ℕ} {T : Matrix (Fin r) (Fin m) ℝ}
    (hT : (T * Tᵀ).PosDef) (u₀ : Matrix (Fin l) (Fin r) ℝ) (du : Fin H → Matrix (Fin l) (Fin r) ℝ) :
    reconstructControlSeq T
      (rolloutControl (augmentControlInput T u₀) (fun s ↦ augmentControlInput T (du s))) =
      rolloutControl u₀ du := by
  rw [rolloutControl_augmentControlInput, reconstructControlSeq_augmentControlSeq hT]

end InputAugmentation

/-! ### Proportional Weight Tuning Invariance -/

section WeightTuningInvariance

section ScalingIdentities
variable {n l m H : ℕ} {c : ℝ} (hc : c ≠ 0)
  (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
  (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)

include hc in
/-- Scaling `R`, `QU`, and `QdU` by a common nonzero scalar `c` scales `mpcStageMatrix` by `c⁻¹`. -/
theorem mpcStageMatrix_smul_weights (Xt : Matrix (Fin n) (Fin m) ℝ)
    (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    mpcStageMatrix Xref Uref (c • R) (c • QU) (c • QdU) Xt Ut dUt =
      c⁻¹ • mpcStageMatrix Xref Uref R QU QdU Xt Ut dUt := by
  simp only [mpcStageMatrix_def, inv_smul_matrix hc, Matrix.mul_smul, Matrix.smul_mul, smul_add]

include hc in
/-- Scaling `R`, `QU`, and `QdU` by a common nonzero scalar `c` scales `mpcStageCost` by `c⁻¹`. -/
theorem mpcStageCost_smul_weights (Xt : Matrix (Fin n) (Fin m) ℝ)
    (Ut dUt : Matrix (Fin l) (Fin m) ℝ) :
    mpcStageCost Xref Uref (c • R) (c • QU) (c • QdU) Xt Ut dUt =
      c⁻¹ * mpcStageCost Xref Uref R QU QdU Xt Ut dUt := by
  rw [mpcStageCost_def, mpcStageMatrix_smul_weights hc, Matrix.trace_smul, smul_eq_mul,
    mpcStageCost_def]

include hc in
/-- Scaling `R`, `QU`, and `QdU` by a common nonzero scalar `c` scales `mpcHorizonCost` by `c⁻¹`. -/
theorem mpcHorizonCost_smul_weights (X : Fin (H + 1) → Matrix (Fin n) (Fin m) ℝ)
    (U dU : Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) :
    mpcHorizonCost Xref Uref (c • R) (c • QU) (c • QdU) X U dU =
      c⁻¹ * mpcHorizonCost Xref Uref R QU QdU X U dU := by
  simp_rw [mpcHorizonCost_def, mpcStageCost_smul_weights hc, ← Finset.mul_sum]

end ScalingIdentities

section RolloutScaling
variable {n l m H : ℕ}

/-- Scaling `R`, `QU`, and `QdU` proportionately by `c ≠ 0` scales `mpcRolloutCost` by `c⁻¹`. -/
theorem mpcRolloutCost_smul_weights {c : ℝ} (hc : c ≠ 0) (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    mpcRolloutCost Θ Xref Uref (c • R) (c • QU) (c • QdU) X₀ U₀ dU₀ w =
      c⁻¹ * mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀ w := by
  rw [mpcRolloutCost_def, mpcRolloutCost_def]
  exact mpcHorizonCost_smul_weights hc Xref Uref R QU QdU _ _ _

/-- Scaling `R`, `QU`, and `QdU` proportionately by `c ≠ 0` scales `mpcActiveRolloutCost` by
`c⁻¹`. -/
theorem mpcActiveRolloutCost_smul_weights {c : ℝ} (hc : c ≠ 0) (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ : Matrix (Fin l) (Fin m) ℝ)
    (w : Fin H → Matrix (Fin l) (Fin m) ℝ) :
    mpcActiveRolloutCost Θ Xref Uref (c • R) (c • QU) (c • QdU) X₀ U₀ w =
      c⁻¹ * mpcActiveRolloutCost Θ Xref Uref R QU QdU X₀ U₀ w := by
  have h0 := mpcRolloutCost_smul_weights hc Θ Xref Uref R QU QdU X₀ U₀ 0 w
  simpa only [mpcRolloutCost_eq_active_add_const, Matrix.transpose_zero, Matrix.zero_mul,
    Matrix.trace_zero, add_zero] using h0

/-- **Proportional weight tuning invariance**: for every `0 < c`, scaling `R`, `QU`, and `QdU` by
`c` preserves all minimizers of `mpcRolloutCost` on every constraint set `S`. -/
theorem isMinOn_mpcRolloutCost_smul_weights_iff {c : ℝ} (hc : 0 < c)
    (Θ : SpatiotemporalConvNet n l m)
    (Xref : Matrix (Fin n) (Fin m) ℝ) (Uref : Matrix (Fin l) (Fin m) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (QU QdU : Matrix (Fin l) (Fin l) ℝ)
    (X₀ : Matrix (Fin n) (Fin m) ℝ) (U₀ dU₀ : Matrix (Fin l) (Fin m) ℝ)
    {S : Set (Fin H → Matrix (Fin l) (Fin m) ℝ)} {w : Fin H → Matrix (Fin l) (Fin m) ℝ} :
    IsMinOn (mpcRolloutCost Θ Xref Uref (c • R) (c • QU) (c • QdU) X₀ U₀ dU₀) S w ↔
      IsMinOn (mpcRolloutCost Θ Xref Uref R QU QdU X₀ U₀ dU₀) S w := by
  simp only [IsMinOn, IsMinFilter, eventually_principal, mpcRolloutCost_smul_weights hc.ne',
    mul_le_mul_iff_right₀ (inv_pos.mpr hc)]

end RolloutScaling

private lemma one_kronecker_smul {p q : ℕ} (c : ℝ) (W : Matrix (Fin p) (Fin p) ℝ) :
    (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ (c • W) = c • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ W) := by
  ext ⟨i, r⟩ ⟨j, s⟩; simp [Matrix.kroneckerMap_apply]; ring

/-- Proportional scaling by `0 < c` preserves positive definiteness of `(R, QU, QdU)`, preserves
the relative control-increment weight ratio `(c • QdU) * (c • QU)⁻¹ = QdU * QU⁻¹`, and scales the
matched matrix-normal Kronecker covariances `I_m ⊗ (c • W) = c • (I_m ⊗ W)` linearly in `c`. -/
theorem posDef_and_kronecker_smul_weights {n l m : ℕ} {c : ℝ} (hc : 0 < c)
    {R : Matrix (Fin n) (Fin n) ℝ} {QU QdU : Matrix (Fin l) (Fin l) ℝ}
    (hR : R.PosDef) (hQU : QU.PosDef) (hQdU : QdU.PosDef) :
    (c • R).PosDef ∧ (c • QU).PosDef ∧ (c • QdU).PosDef ∧
      (c • QdU) * (c • QU)⁻¹ = QdU * QU⁻¹ ∧
      (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (c • R) = c • ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ R) ∧
      (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (c • QU) = c • ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QU) ∧
      (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (c • QdU) =
        c • ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ QdU) := by
  refine ⟨hR.smul hc, hQU.smul hc, hQdU.smul hc, ?_,
    one_kronecker_smul c R, one_kronecker_smul c QU, one_kronecker_smul c QdU⟩
  rw [inv_smul_matrix hc.ne', smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', one_smul]

end WeightTuningInvariance

end Papers.arxiv_2410_09663
