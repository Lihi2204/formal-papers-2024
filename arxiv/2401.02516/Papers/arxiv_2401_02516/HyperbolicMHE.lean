/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Yuanyuan Shi, Iasson Karafyllis,
   Miroslav Krstic, James B. Rawlings, "Moving-Horizon Estimators for Hyperbolic and Parabolic
   PDEs in 1-D", arXiv:2401.02516 (v1), https://arxiv.org/abs/2401.02516. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02516.Defs
public import Papers.arxiv_2401_02516.HyperbolicKernel
public import PaperLib.Analysis.IntegralEquation.Volterra.Triangular
public import PaperLib.Analysis.PDE.DirichletHeat.StrongSolution

import Papers.arxiv_2401_02516.HyperbolicTransport
import PaperLib.Analysis.IntegralEquation.Volterra.Regularity
import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
import PaperLib.Analysis.IntegralEquation.Volterra.TriangularInversion
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hyperbolic Plant/Observer Well-Posedness, Exponential Stability, and Explicit MHE

Classical global well-posedness (`iasson1`, `iasson2`) for the 1D hyperbolic plant and observer
PIDEs, exponential $L^2$ convergence and finite-time exactness (`thm:hyperbolicErrConverges`,
Theorem 2), and the explicit moving-horizon estimator formula (`thm:hyperbolicExplicit`,
Theorem 3) for `arXiv:2401.02516v2` Section 2.

## Main declarations

* `Papers.arxiv_2401_02516.hyperbolicTheta_sub_volterra_k`,
  `Papers.arxiv_2401_02516.hyperbolicTheta_at_one`,
  `Papers.arxiv_2401_02516.hyperbolic_volterra_sub_l2_le`,
  `Papers.arxiv_2401_02516.hyperbolic_volterra_add_l2_le`.
* `Papers.arxiv_2401_02516.existsUnique_isHyperbolicPlantSol`,
  `Papers.arxiv_2401_02516.existsUnique_isHyperbolicObsSol`.
* `Papers.arxiv_2401_02516.hyperbolic_err_exp_decay`,
  `Papers.arxiv_2401_02516.hyperbolic_err_exp_decay_lp`,
  `Papers.arxiv_2401_02516.hyperbolic_err_eq_zero_of_ge_one`.
* `Papers.arxiv_2401_02516.hyperbolic_explicit_mhe`.

## Source correspondence

* `IEEE-mov-hor-obs.tex` (`arXiv:2401.02516v2`):
  * Plant & observer classical well-posedness (L108-120, L141-151, citing \cite{iasson}):
    `existsUnique_isHyperbolicPlantSol`, `existsUnique_isHyperbolicObsSol`.
  * Theorem 2 (`\label{thm:hyperbolicErrConverges}`, L221-260):
    `hyperbolic_err_exp_decay`, `hyperbolic_err_exp_decay_lp`,
    `hyperbolic_err_eq_zero_of_ge_one`.
  * Theorem 3 (`\label{thm:hyperbolicExplicit}`, L265-302):
    `hyperbolic_explicit_mhe`.

## Formalization Notes

* In the proof of Theorem 2 (`IEEE-mov-hor-obs.tex`, L244-252), the Lyapunov functional is written
  with $e^{cx}$ and $\dot{V} = -\tilde{w}^2(0, t) - 2cV$, and `eq:hyperbolicVSandwich` omits the
  factor $\frac{1}{2}$ and writes $e^c$ instead of $e^{2c}$; using $V(t) = \frac{1}{2} \int_0^1
  e^{2cx} \tilde{w}(x, t)^2\,dx$ yields $\dot{V} = -\frac{1}{2}\tilde{w}(0, t)^2 - 2cV \le -2cV$
  and the exact overshoot constant `hyperbolicM` ($e^c (1 + \bar{l})(1 + \bar{k})$) stated in
  `thm:hyperbolicErrConverges` (L230).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_02516

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Interval Real Topology

/-! ### 1. Volterra Identities, Filter Kernel Properties, and $L^2$ Bounds -/

section VolterraAndL2

/-- Inverse-kernel relation between the MHE filter kernel $\theta$ and observer gain $p_1$:
$\theta(x) - \int_0^x k(x, y)\,\theta(y)\,dy = p_1(x)$ for $x \in [0, 1]$. -/
theorem hyperbolicTheta_sub_volterra_k {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hyperbolicTheta (hyperbolicObsGain g (hyperbolicKernel f)) (hyperbolicInvKernel f) x -
      volterraLowerIntegral (hyperbolicKernel f) 0
        (hyperbolicTheta (hyperbolicObsGain g (hyperbolicKernel f)) (hyperbolicInvKernel f)) x =
      hyperbolicObsGain g (hyperbolicKernel f) x :=
  (hyperbolic_volterra_eq_sub_of_eq_add hf (continuousOn_hyperbolicObsGain hf hg)
    (fun y _ ↦ hyperbolicTheta_apply _ _ y) hx).symm

/-- Boundary value of the MHE filter kernel at $x = 1$: $\theta(1) = g(1)$. -/
theorem hyperbolicTheta_at_one {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) :
    hyperbolicTheta (hyperbolicObsGain g (hyperbolicKernel f)) (hyperbolicInvKernel f) 1 =
      g 1 := by
  simp only [hyperbolicTheta_apply, hyperbolicObsGain_apply,
    hyperbolicKernel_bc hf (left_mem_Icc.2 zero_le_one), sub_zero, volterraLowerIntegral_apply]
  have hzero : ∫ y in (0 : ℝ)..1, hyperbolicInvKernel f 1 y * (g y - hyperbolicKernel f y 0) =
      0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ by
      rw [uIcc_of_le zero_le_one] at hy
      rw [hyperbolicInvKernel_bc hf hy, zero_mul], intervalIntegral.integral_zero]
  rw [hzero, add_zero]

private lemma memLp_two_Ioo_of_continuousOn' {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) :
    MemLp φ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  exact MemLp.of_bound ((hφ.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self)
    M (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact hM x (Ioo_subset_Icc_self hx))

/-- $L^2((0, 1))$ operator bound for the direct backstepping map $w \mapsto (I - V_k) w$. -/
theorem hyperbolic_volterra_sub_l2_le {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) :
    ∫ x in (0 : ℝ)..1, (w x - volterraLowerIntegral (hyperbolicKernel f) 0 w x) ^ 2 ≤
      (1 + M_f f * Real.exp (M_f f)) ^ 2 * ∫ x in (0 : ℝ)..1, w x ^ 2 := by
  simpa using integral_sq_sub_volterraLowerIntegral_le zero_le_one
    (continuousOn_hyperbolicKernel hf) (fun _ hp ↦ hyperbolicKernel_abs_le_exp hf hp)
    (memLp_two_Ioo_of_continuousOn' hw)

/-- $L^2((0, 1))$ operator bound for the inverse backstepping map $u \mapsto (I + V_l) u$. -/
theorem hyperbolic_volterra_add_l2_le {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1)) :
    ∫ x in (0 : ℝ)..1, (u x + volterraLowerIntegral (hyperbolicInvKernel f) 0 u x) ^ 2 ≤
      (1 + M_f f * Real.exp (M_f f) * Real.exp (M_f f * Real.exp (M_f f))) ^ 2 *
        ∫ x in (0 : ℝ)..1, u x ^ 2 := by
  simpa using integral_sq_add_volterraLowerIntegral_le zero_le_one
    (continuousOn_hyperbolicInvKernel hf) (fun _ hp ↦ hyperbolicInvKernel_abs_le hf hp)
    (memLp_two_Ioo_of_continuousOn' hu)

private lemma norm_spatialSliceLp_eq_sqrt_integral_sq {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) :
    ‖DirichletHeat.spatialSliceLp φ‖ = Real.sqrt (∫ x in (0 : ℝ)..1, φ x ^ 2) := by
  have hsq : ‖DirichletHeat.spatialSliceLp φ‖ ^ 2 = ∫ x in (0 : ℝ)..1, φ x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ((DirichletHeat.coeFn_spatialSliceLp hφ).mono fun x hx ↦ ?_)
    simp [hx, sq]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma hasDerivWithinAt_time_slice' {w : ℝ → ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) {x t : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ w x τ) (derivWithin (fun τ ↦ w x τ) (Ici (0 : ℝ)) t)
      (Ici (0 : ℝ)) t :=
  ((hw.differentiableOn one_ne_zero (x, t) ⟨hx, ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_const t (Ici (0 : ℝ)) x).prodMk (hasDerivAt_id' t).hasDerivWithinAt)
    (t := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))
    fun _ hτ ↦ mk_mem_prod hx hτ).differentiableWithinAt.hasDerivWithinAt

private lemma hasDerivWithinAt_space_slice' {w : ℝ → ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))) {x t : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun ξ ↦ w ξ t) (derivWithin (fun ξ ↦ w ξ t) (Icc (0 : ℝ) 1) x)
      (Icc (0 : ℝ) 1) x := by
  have hc :=
    ((hw.differentiableOn one_ne_zero (x, t) ⟨hx, ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt x
      ((hasDerivAt_id' x).hasDerivWithinAt.prodMk (hasDerivWithinAt_const x (Icc 0 1) t))
      (t := Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))
      fun _ hξ ↦ mk_mem_prod hξ ht)
  have hc' : HasDerivWithinAt (fun ξ ↦ w ξ t)
      (fderivWithin ℝ w.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) (x, t) (1, 0))
      (Icc (0 : ℝ) 1) x := by
    simpa [Function.comp_def] using hc
  exact hc'.differentiableWithinAt.hasDerivWithinAt

private lemma add_volterra_l_at_one {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (triangleIcc 0 1)) (u₀ : ℝ → ℝ) :
    u₀ 1 + volterraLowerIntegral (hyperbolicInvKernel f) 0 u₀ 1 = u₀ 1 := by
  rw [volterraLowerIntegral_apply]
  have h0 : ∫ y in (0 : ℝ)..1, hyperbolicInvKernel f 1 y * u₀ y = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ by
      rw [uIcc_of_le zero_le_one] at hy
      rw [hyperbolicInvKernel_bc hf hy, zero_mul], intervalIntegral.integral_zero]
  rw [h0, add_zero]

private lemma derivWithin_add_volterra_l_at_one {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (triangleIcc 0 1)) {u₀ : ℝ → ℝ}
    (hu₀ : ContDiffOn ℝ 1 u₀ (Icc (0 : ℝ) 1)) :
    derivWithin (fun x ↦ u₀ x + volterraLowerIntegral (hyperbolicInvKernel f) 0 u₀ x)
      (Icc (0 : ℝ) 1) 1 =
      derivWithin u₀ (Icc (0 : ℝ) 1) 1 + ∫ y in (0 : ℝ)..1, f 1 y * u₀ y := by
  let l := hyperbolicInvKernel f
  have hl_c1 := contDiffOn_one_hyperbolicInvKernel hf
  have hu_d : HasDerivWithinAt u₀ (derivWithin u₀ (Icc (0 : ℝ) 1) 1) (Icc (0 : ℝ) 1) 1 :=
    (hu₀.differentiableOn one_ne_zero 1 (right_mem_Icc.2 zero_le_one)).hasDerivWithinAt
  have hv_d := hasDerivWithinAt_volterraLowerIntegral zero_lt_one hl_c1 hu₀.continuousOn
    (right_mem_Icc.2 zero_le_one)
  have htot := (hu_d.add hv_d).derivWithin
    (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.2 zero_le_one))
  rw [show (fun x ↦ u₀ x + volterraLowerIntegral l 0 u₀ x) =
      u₀ + volterraLowerIntegral l 0 u₀ from rfl, htot,
    hyperbolicInvKernel_bc hf.continuousOn (right_mem_Icc.2 zero_le_one), zero_mul, zero_add]
  congr 1
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le zero_le_one] at hy
  rw [hyperbolicInvKernel_fderivWithin_fst_at_one hf hy]

end VolterraAndL2

/-! ### 2. Global Classical Well-Posedness (`iasson1`, `iasson2`) -/

section WellPosedness

private noncomputable def plantTraceStep (K : ℝ → ℝ → ℝ →L[ℝ] ℝ) (θExt U w₀ : ℝ → ℝ) :
    ℕ → ℝ → ℝ
  | 0, t => volterraNeumannSolution K 0 w₀ t
  | n + 1, t =>
      if t ≤ (n + 1 : ℝ) then plantTraceStep K θExt U w₀ n t
      else volterraNeumannSolution K (n + 1)
        (fun s ↦ U (s - 1) +
          ∫ τ in (s - 1)..(n + 1 : ℝ), θExt (s - τ) * plantTraceStep K θExt U w₀ n τ) t

private lemma plantTraceStep_mono {K : ℝ → ℝ → ℝ →L[ℝ] ℝ} {θExt U w₀ : ℝ → ℝ}
    {m n : ℕ} (hmn : m ≤ n) {t : ℝ} (ht : t ≤ (m + 1 : ℝ)) :
    plantTraceStep K θExt U w₀ n t = plantTraceStep K θExt U w₀ m t := by
  induction n with
  | zero => have hm0 : m = 0 := Nat.le_zero.1 hmn; subst hm0; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmk : m ≤ k := Nat.lt_succ_iff.1 hlt
      have ht_k : t ≤ (k + 1 : ℝ) := ht.trans (by exact_mod_cast Nat.succ_le_succ hmk)
      simp only [plantTraceStep, ht_k, ↓reduceIte]
      exact ih hmk

private lemma plantTraceStep_spec {θExt U w₀ : ℝ → ℝ}
    (hθ : Continuous θExt) (hU : ContinuousOn U (Ici 0)) (hw₀ : ContinuousOn w₀ (Icc (0 : ℝ) 1))
    (hbc : w₀ 1 = U 0) (n : ℕ) :
    let K : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t s ↦ θExt (t - s) • ContinuousLinearMap.id ℝ ℝ
    ContinuousOn (plantTraceStep K θExt U w₀ n) (Icc (0 : ℝ) (n + 1 : ℝ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        plantTraceStep K θExt U w₀ n t = w₀ t + ∫ τ in (0 : ℝ)..t, θExt (t - τ) *
          plantTraceStep K θExt U w₀ n τ) ∧
      (∀ t ∈ Icc (1 : ℝ) (n + 1 : ℝ),
        plantTraceStep K θExt U w₀ n t = U (t - 1) +
          ∫ τ in (t - 1)..t, θExt (t - τ) * plantTraceStep K θExt U w₀ n τ) := by
  intro K
  have hK : Continuous K.uncurry :=
    (hθ.comp (continuous_fst.sub continuous_snd)).smul continuous_const
  induction n with
  | zero =>
    have hsol := isVolterraSecondKindSolutionOn_volterraNeumannSolution (K := K) (a := 0) (b := 1)
      zero_le_one (hK.continuousOn) hw₀
    refine ⟨by simpa [plantTraceStep] using hsol.1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h0 : plantTraceStep K θExt U w₀ 0 t - volterraOp K 0 (plantTraceStep K θExt U w₀ 0) t =
          w₀ t := hsol.2 t (by simpa using ht)
      simp only [volterraOp_apply, K, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h0
      linarith
    · have ht1 : t = 1 := le_antisymm (by simpa using ht.2) ht.1
      subst ht1
      have h0 : plantTraceStep K θExt U w₀ 0 1 - volterraOp K 0 (plantTraceStep K θExt U w₀ 0) 1 =
          w₀ 1 := hsol.2 1 (by norm_num)
      simp only [volterraOp_apply, K, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h0
      rw [sub_self]; linarith [h0, hbc]
  | succ n ih =>
    rcases ih with ⟨ih_c, ih_01, ih_1n⟩
    let N : ℝ := (n + 1 : ℝ)
    let y_n := plantTraceStep K θExt U w₀ n
    let F : ℝ → ℝ := fun s ↦ U (s - 1) + ∫ τ in (s - 1)..N, θExt (s - τ) * y_n τ
    have hN_ge1 : (1 : ℝ) ≤ N := by
      dsimp only [N]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hN_le : N ≤ (n + 2 : ℝ) := by dsimp only [N]; linarith
    have hF_c : ContinuousOn F (Icc N (n + 2 : ℝ)) := by
      have hU_c : ContinuousOn (fun s ↦ U (s - 1)) (Icc N (n + 2 : ℝ)) :=
        hU.comp (continuous_id.sub continuous_const).continuousOn
          fun s hs ↦ by change 0 ≤ s - 1; linarith [hN_ge1, hs.1]
      have hI_c : ContinuousOn (fun s ↦ ∫ τ in (s - 1)..N, θExt (s - τ) * y_n τ)
          (Icc N (n + 2 : ℝ)) := by
        have hF_joint : ContinuousOn (Function.uncurry fun τ s ↦ θExt (s - τ) * y_n τ)
            (Icc 0 N ×ˢ Icc N (n + 2 : ℝ)) :=
          ((hθ.comp (continuous_snd.sub continuous_fst)).continuousOn).mul
            (ih_c.comp continuousOn_fst fun _ h ↦ h.1)
        refine intervalIntegral.continuousOn_integral_of_continuousOn hF_joint
          (continuous_id.sub continuous_const).continuousOn continuousOn_const
          (fun s hs ↦ ⟨by linarith [hN_ge1, hs.1], by linarith [hs.2]⟩)
          (fun s _ ↦ ⟨by positivity, le_rfl⟩)
      exact hU_c.add hI_c
    have hsol := isVolterraSecondKindSolutionOn_volterraNeumannSolution (K := K) (a := N)
      (b := (n + 2 : ℝ)) hN_le hK.continuousOn hF_c
    let y_next := volterraNeumannSolution K N F
    have hy_at_N : y_next N = y_n N := by
      rw [show y_next N = F N from hsol.eq_at_left hN_le]
      exact (ih_1n N ⟨hN_ge1, le_rfl⟩).symm
    have heq_left : EqOn (plantTraceStep K θExt U w₀ (n + 1)) y_n (Icc 0 N) := fun t ht ↦ by
      simp [plantTraceStep, N, y_n, ht.2]
    have heq_right : EqOn (plantTraceStep K θExt U w₀ (n + 1)) y_next (Icc N (n + 2 : ℝ)) :=
      fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · simp [plantTraceStep, N, y_n, hy_at_N]
        · simp [plantTraceStep, N, y_next, F, y_n, not_le.2 hgt]
    have hc_left : ContinuousOn (plantTraceStep K θExt U w₀ (n + 1)) (Icc 0 N) :=
      ih_c.congr heq_left
    have hc_right : ContinuousOn (plantTraceStep K θExt U w₀ (n + 1)) (Icc N (n + 2 : ℝ)) :=
      hsol.1.congr heq_right
    have h_union : Icc (0 : ℝ) N ∪ Icc N (n + 2 : ℝ) = Icc 0 (n + 2 : ℝ) :=
      Icc_union_Icc_eq_Icc (by positivity) hN_le
    have hcont : ContinuousOn (plantTraceStep K θExt U w₀ (n + 1)) (Icc 0 (n + 2 : ℝ)) := by
      rw [← h_union]
      exact hc_left.union_of_isClosed hc_right isClosed_Icc isClosed_Icc
    refine ⟨by convert hcont using 2; push_cast; ring, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have htN : t ≤ N := ht.2.trans hN_ge1
      rw [heq_left ⟨ht.1, htN⟩]
      dsimp only [y_n]; rw [ih_01 t ht]
      congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht.1] at hτ
      rw [heq_left ⟨hτ.1, hτ.2.trans htN⟩]
    · rcases le_or_gt t N with htN | htN
      · rw [heq_left ⟨by linarith [ht.1], htN⟩]
        dsimp only [y_n]; rw [ih_1n t ⟨ht.1, htN⟩]
        congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le (by linarith)] at hτ
        rw [heq_left ⟨by linarith [ht.1, hτ.1], hτ.2.trans htN⟩]
      · have ht_mem : t ∈ Icc N (n + 2 : ℝ) :=
          ⟨htN.le, by push_cast at ht; linarith [ht.2]⟩
        have h_eq := hsol.2 t ht_mem
        rw [show volterraNeumannSolution K N F = y_next from rfl, ← heq_right ht_mem] at h_eq
        have hsplit : (∫ τ in (t - 1)..t, θExt (t - τ) * plantTraceStep K θExt U w₀ (n + 1) τ) =
            (∫ τ in (t - 1)..N, θExt (t - τ) * y_n τ) +
              ∫ τ in N..t, θExt (t - τ) * plantTraceStep K θExt U w₀ (n + 1) τ := by
          have h_int_c : ContinuousOn
              (fun τ ↦ θExt (t - τ) * plantTraceStep K θExt U w₀ (n + 1) τ)
              (Icc 0 (n + 2 : ℝ)) :=
            (hθ.comp (continuous_const.sub continuous_id)).continuousOn.mul hcont
          have hsub1 : Icc (t - 1) N ⊆ Icc 0 (n + 2 : ℝ) := fun τ hτ ↦
            ⟨by linarith [htN, hN_ge1, hτ.1], hτ.2.trans hN_le⟩
          have hsub2 : Icc N t ⊆ Icc 0 (n + 2 : ℝ) := fun τ hτ ↦
            ⟨by linarith [htN, hN_ge1, hτ.1], hτ.2.trans ht_mem.2⟩
          have h1 : IntervalIntegrable
              (fun τ ↦ θExt (t - τ) * plantTraceStep K θExt U w₀ (n + 1) τ)
              volume (t - 1) N :=
            (h_int_c.mono hsub1).intervalIntegrable_of_Icc (by linarith [ht_mem.2])
          have h2 : IntervalIntegrable
              (fun τ ↦ θExt (t - τ) * plantTraceStep K θExt U w₀ (n + 1) τ) volume N t :=
            (h_int_c.mono hsub2).intervalIntegrable_of_Icc htN.le
          rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
          congr 1
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [uIcc_of_le (by linarith [ht_mem.2])] at hτ
          rw [heq_left ⟨by linarith [htN, hN_ge1, hτ.1], hτ.2⟩]
        simp only [volterraOp_apply, K, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
          F] at h_eq
        have hvol_eq : (∫ s in N..t, θExt (t - s) * y_next s) =
            ∫ s in N..t, θExt (t - s) * plantTraceStep K θExt U w₀ (n + 1) s :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le htN.le] at hs
            rw [heq_right ⟨hs.1, hs.2.trans ht_mem.2⟩]
        linarith [h_eq, hsplit, hvol_eq]

private lemma existsUnique_plantTrace {θ U w₀ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc (0 : ℝ) 1)) (hU : ContinuousOn U (Ici 0))
    (hw₀ : ContinuousOn w₀ (Icc (0 : ℝ) 1)) (hbc : w₀ 1 = U 0) :
    ∃ Y : ℝ → ℝ, ContinuousOn Y (Ici (0 : ℝ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Y t = w₀ t + ∫ τ in (0 : ℝ)..t, θ (t - τ) * Y τ) ∧
      (∀ t ≥ (1 : ℝ), Y t = U (t - 1) + ∫ τ in (t - 1)..t, θ (t - τ) * Y τ) ∧
      (∀ Z : ℝ → ℝ, ContinuousOn Z (Ici (0 : ℝ)) →
        (∀ t ∈ Icc (0 : ℝ) 1, Z t = w₀ t + ∫ τ in (0 : ℝ)..t, θ (t - τ) * Z τ) →
        (∀ t ≥ (1 : ℝ), Z t = U (t - 1) + ∫ τ in (t - 1)..t, θ (t - τ) * Z τ) →
        ∀ t ≥ (0 : ℝ), Z t = Y t) := by
  let θExt : ℝ → ℝ := fun z ↦ θ (max 0 (min 1 z))
  have hθExt_c : Continuous θExt :=
    hθ.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hθExt_eq : ∀ z ∈ Icc (0 : ℝ) 1, θExt z = θ z := fun z hz ↦ by
    simp [θExt, min_eq_right hz.2, max_eq_right hz.1]
  let K : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t s ↦ θExt (t - s) • ContinuousLinearMap.id ℝ ℝ
  have hK_c : Continuous K.uncurry :=
    (hθExt_c.comp (continuous_fst.sub continuous_snd)).smul continuous_const
  let Y : ℝ → ℝ := fun t ↦ plantTraceStep K θExt U w₀ (Nat.floor t) t
  have hY_agree : ∀ n : ℕ, EqOn Y (plantTraceStep K θExt U w₀ n) (Icc (0 : ℝ) (n + 1 : ℝ)) :=
    fun n t ht ↦ by
      dsimp only [Y]
      have hfl_le : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht.1
      have hlt_fl : t < (Nat.floor t + 1 : ℝ) := Nat.lt_floor_add_one t
      rcases le_or_gt (Nat.floor t) n with hmn | hnm
      · exact (plantTraceStep_mono hmn hlt_fl.le).symm
      · have hle_n1 : Nat.floor t ≤ n + 1 := by exact_mod_cast (hfl_le.trans ht.2)
        have hfl_eq : Nat.floor t = n + 1 := le_antisymm hle_n1 hnm
        have ht_eq : t = (n + 1 : ℝ) := by
          have h1 : ((n + 1 : ℕ) : ℝ) ≤ t := hfl_eq ▸ hfl_le
          push_cast at h1; linarith [ht.2]
        rw [hfl_eq, ht_eq]
        exact plantTraceStep_mono (Nat.le_succ n) le_rfl
  have hY_cont : ContinuousOn Y (Ici (0 : ℝ)) := fun t ht ↦ by
    let n : ℕ := Nat.floor t
    have hsp := (plantTraceStep_spec hθExt_c hU hw₀ hbc n).1
    have hsub : Iio (n + 1 : ℝ) ∩ Ici (0 : ℝ) ⊆ Icc (0 : ℝ) (n + 1 : ℝ) :=
      fun s hs ↦ ⟨hs.2, hs.1.le⟩
    have hmem : Icc (0 : ℝ) (n + 1 : ℝ) ∈ 𝓝[Ici (0 : ℝ)] t :=
      mem_nhdsWithin.2 ⟨Iio (n + 1 : ℝ), isOpen_Iio, Nat.lt_floor_add_one t, hsub⟩
    have hcw : ContinuousWithinAt (plantTraceStep K θExt U w₀ n) (Ici (0 : ℝ)) t :=
      (hsp t ⟨ht, (Nat.lt_floor_add_one t).le⟩).mono_of_mem_nhdsWithin hmem
    exact hcw.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun s hs ↦ hY_agree n hs)
      (hY_agree n ⟨ht, (Nat.lt_floor_add_one t).le⟩)
  have hY_01 : ∀ t ∈ Icc (0 : ℝ) 1, Y t = w₀ t + ∫ τ in (0 : ℝ)..t, θ (t - τ) * Y τ := by
    intro t ht
    have h0 := (plantTraceStep_spec hθExt_c hU hw₀ hbc 0).2.1 t ht
    rw [hY_agree 0 (by simpa using ht), h0]
    congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ
    rw [hθExt_eq (t - τ) ⟨by linarith [hτ.2], by linarith [hτ.1, ht.2]⟩,
      hY_agree 0 ⟨hτ.1, by linarith [hτ.2, ht.2]⟩]
  have hY_ge1 : ∀ t ≥ (1 : ℝ), Y t = U (t - 1) + ∫ τ in (t - 1)..t, θ (t - τ) * Y τ := by
    intro t ht
    let n : ℕ := Nat.floor t
    have ht_le : t ≤ (n + 1 : ℝ) := (Nat.lt_floor_add_one t).le
    have h1 := (plantTraceStep_spec hθExt_c hU hw₀ hbc n).2.2 t ⟨ht, ht_le⟩
    rw [hY_agree n ⟨by linarith, ht_le⟩, h1]
    congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le (by linarith)] at hτ
    rw [hθExt_eq (t - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩,
      hY_agree n ⟨by linarith [ht, hτ.1], hτ.2.trans ht_le⟩]
  refine ⟨Y, hY_cont, hY_01, hY_ge1, fun Z hZc hZ01 hZge1 t ht ↦ ?_⟩
  have hZY : ∀ n : ℕ, EqOn Z Y (Icc (0 : ℝ) (n + 1 : ℝ)) := by
    intro n
    induction n with
    | zero =>
      have hsol_Z : IsVolterraSecondKindSolutionOn K 0 1 w₀ Z := by
        refine ⟨hZc.mono Icc_subset_Ici_self, fun s hs ↦ ?_⟩
        rw [volterraOp_apply, hZ01 s (by simpa using hs)]
        have hint : (∫ τ in (0 : ℝ)..s, K s τ (Z τ)) = ∫ τ in (0 : ℝ)..s, θ (s - τ) * Z τ :=
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [uIcc_of_le hs.1] at hτ
            simp [K, hθExt_eq (s - τ) ⟨by linarith [hτ.2], by linarith [hτ.1, hs.2]⟩]
        linarith [hint]
      have hsol_Y : IsVolterraSecondKindSolutionOn K 0 1 w₀ Y := by
        refine ⟨hY_cont.mono Icc_subset_Ici_self, fun s hs ↦ ?_⟩
        rw [volterraOp_apply, hY_01 s (by simpa using hs)]
        have hint : (∫ τ in (0 : ℝ)..s, K s τ (Y τ)) = ∫ τ in (0 : ℝ)..s, θ (s - τ) * Y τ :=
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [uIcc_of_le hs.1] at hτ
            simp [K, hθExt_eq (s - τ) ⟨by linarith [hτ.2], by linarith [hτ.1, hs.2]⟩]
        linarith [hint]
      simpa using hsol_Z.eqOn hK_c.continuousOn hsol_Y
    | succ n ih =>
      let N : ℝ := (n + 1 : ℝ)
      have hN_ge1 : (1 : ℝ) ≤ N := by
        dsimp only [N]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have hN_le : N ≤ (n + 2 : ℝ) := by dsimp only [N]; linarith
      let F : ℝ → ℝ := fun s ↦ U (s - 1) + ∫ τ in (s - 1)..N, θExt (s - τ) * Y τ
      have hsol_eq : ∀ W : ℝ → ℝ, ContinuousOn W (Ici (0 : ℝ)) →
          EqOn W Y (Icc 0 N) →
          (∀ s ≥ (1 : ℝ), W s = U (s - 1) + ∫ τ in (s - 1)..s, θ (s - τ) * W τ) →
          IsVolterraSecondKindSolutionOn K N (n + 2 : ℝ) F W := by
        intro W hWc hW_ih hW_eq
        refine ⟨hWc.mono (fun _ hs ↦ zero_le_one.trans (hN_ge1.trans hs.1)), fun s hs ↦ ?_⟩
        have hs1 : 1 ≤ s := hN_ge1.trans hs.1
        have hsN2 : s ≤ N + 1 := by dsimp only [N]; linarith [hs.2]
        have hsp := hW_eq s hs1
        have hi1 : IntervalIntegrable (fun τ ↦ θ (s - τ) * W τ) volume (s - 1) N :=
          ((hθ.comp (continuous_const.sub continuous_id).continuousOn
            fun τ hτ ↦ ⟨by simp only [Pi.sub_apply, id_eq]; linarith [hτ.2, hs.1],
              by simp only [Pi.sub_apply, id_eq]; linarith [hτ.1]⟩).mul
            (hWc.mono fun τ hτ ↦ by
              change 0 ≤ τ; linarith [hs1, hτ.1])).intervalIntegrable_of_Icc
            (by linarith [hsN2])
        have hi2 : IntervalIntegrable (fun τ ↦ θ (s - τ) * W τ) volume N s :=
          ((hθ.comp (continuous_const.sub continuous_id).continuousOn
            fun τ hτ ↦ ⟨by simp only [Pi.sub_apply, id_eq]; linarith [hτ.2],
              by simp only [Pi.sub_apply, id_eq]; linarith [hτ.1, hsN2]⟩).mul
            (hWc.mono fun τ hτ ↦ by
              change 0 ≤ τ; linarith [hN_ge1, hτ.1])).intervalIntegrable_of_Icc hs.1
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at hsp
        have hI1 : (∫ τ in (s - 1)..N, θ (s - τ) * W τ) =
            ∫ τ in (s - 1)..N, θExt (s - τ) * Y τ :=
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [uIcc_of_le (by linarith [hsN2])] at hτ
            rw [hθExt_eq (s - τ) ⟨by linarith [hτ.2, hs.1], by linarith [hτ.1]⟩,
              hW_ih ⟨by linarith [hs1, hτ.1], hτ.2⟩]
        have hI2 : (∫ τ in N..s, θ (s - τ) * W τ) = volterraOp K N W s := by
          rw [volterraOp_apply]
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [uIcc_of_le hs.1] at hτ
          simp only [K, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
          rw [hθExt_eq (s - τ) ⟨by linarith [hτ.2], by linarith [hτ.1, hsN2]⟩]
        dsimp only [F]; linarith [hsp, hI1, hI2]
      have hZ_sol := hsol_eq Z hZc ih hZge1
      have hY_sol := hsol_eq Y hY_cont (fun _ _ ↦ rfl) hY_ge1
      have hR := hZ_sol.eqOn hK_c.continuousOn hY_sol
      have h_union : Icc (0 : ℝ) N ∪ Icc N (n + 2 : ℝ) = Icc 0 (n + 2 : ℝ) :=
        Icc_union_Icc_eq_Icc (by positivity) hN_le
      have hres : EqOn Z Y (Icc 0 (n + 2 : ℝ)) := by
        rw [← h_union]
        exact fun s hs ↦ hs.elim (fun h ↦ ih h) (fun h ↦ hR h)
      convert hres using 2; push_cast; ring
  exact hZY (Nat.floor t) ⟨ht, (Nat.lt_floor_add_one t).le⟩

/-- **Global Classical Well-Posedness of the Plant PIDE** (`eq:hyperbolicSys1`--
`eq:hyperbolicSys3`, `iasson1`, L108-120): under `IsHyperbolicAssmp f g`, $U \in C^1(\mathbb{R}^+)$,
$u_0 \in C^1([0, 1])$, and compatibility `IsHyperbolicCompat f g U u₀`, there exists a unique
global $C^1([0, 1] \times [0, \infty))$ solution `u` satisfying `IsHyperbolicPlantSol f g U u₀ u`.
-/
theorem existsUnique_isHyperbolicPlantSol {f : ℝ → ℝ → ℝ} {g U u₀ : ℝ → ℝ}
    (hfg : IsHyperbolicAssmp f g) (hU : ContDiffOn ℝ 1 U (Ici 0))
    (hu₀ : ContDiffOn ℝ 1 u₀ (Icc (0 : ℝ) 1)) (hc : IsHyperbolicCompat f g U u₀) :
    ∃ u : ℝ → ℝ → ℝ, IsHyperbolicPlantSol f g U u₀ u ∧
      ∀ v : ℝ → ℝ → ℝ, IsHyperbolicPlantSol f g U u₀ v →
        ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ), v x t = u x t := by
  let k := hyperbolicKernel f; let l := hyperbolicInvKernel f
  let p₁ := hyperbolicObsGain g k; let θ := hyperbolicTheta p₁ l
  let w₀ : ℝ → ℝ := fun x ↦ u₀ x + volterraLowerIntegral l 0 u₀ x
  have hw₀_c1 : ContDiffOn ℝ 1 w₀ (Icc (0 : ℝ) 1) :=
    contDiffOn_one_add_volterra_l hfg.f_c1 hu₀
  have hw₀_bc : w₀ 1 = U 0 := by
    dsimp only [w₀]; rw [add_volterra_l_at_one hfg.f_c1.continuousOn, hc.bc]
  have hw₀_dc : derivWithin U (Ici (0 : ℝ)) 0 =
      derivWithin w₀ (Icc (0 : ℝ) 1) 1 + θ 1 * w₀ 0 := by
    have hw0_at0 : w₀ 0 = u₀ 0 := by simp [w₀, volterraLowerIntegral_apply]
    dsimp only [θ, p₁, k]
    rw [hw0_at0, hyperbolicTheta_at_one hfg.f_c1.continuousOn,
      derivWithin_add_volterra_l_at_one hfg.f_c1 hu₀]
    linarith [hc.deriv_compat]
  obtain ⟨Y, hY_cont, hY_01, hY_ge1, hY_uniq⟩ := existsUnique_plantTrace
    (continuousOn_hyperbolicTheta hfg.f_c1.continuousOn hfg.g_c1.continuousOn)
    hU.continuousOn hw₀_c1.continuousOn hw₀_bc
  have hY0 : Y 0 = w₀ 0 := by simpa using hY_01 0 (left_mem_Icc.2 zero_le_one)
  let w : ℝ → ℝ → ℝ := hyperbolicTransportSol θ Y U w₀
  let u : ℝ → ℝ → ℝ := fun x t ↦ w x t - hyperbolicVolterraLowerTime k w x t
  have hw_props := hyperbolicTransportSol_c1_and_pde
    (contDiffOn_one_hyperbolicTheta hfg.f_c1 hfg.g_c1) hY_cont hU hw₀_c1 hw₀_bc
    (by dsimp only [θ, p₁, k] at hw₀_dc; rw [hY0]; exact hw₀_dc)
  rcases hw_props with ⟨hw_c1, hw_pde, hw_bc, hw_ic⟩
  have hw_at_0 : ∀ t ≥ (0 : ℝ), w 0 t = Y t := fun t ht ↦ by
    dsimp only [w, θ, p₁, k]
    rw [hyperbolicTransportSol_apply]
    split_ifs with ht1
    · have hh := (hY_01 t ⟨ht, by linarith⟩).symm
      simpa only [zero_add, add_zero] using hh
    · have hh := (hY_ge1 t (by linarith)).symm
      simpa only [zero_add, add_zero] using hh
  have hu_props := hyperbolic_backstepping_backward_pde hfg hw_c1 hw_pde
  rcases hu_props with ⟨hu_c1, hu_pde, hu_bc, hu_ic⟩
  dsimp only at hu_pde hu_bc hu_ic
  have hu_sol : IsHyperbolicPlantSol f g U u₀ u := by
    refine ⟨hu_c1, fun x hx t ht ↦ ?_, fun t ht ↦ ?_, fun x hx ↦ ?_⟩
    · have hu0 : u 0 t = Y t := by
        dsimp only [u]
        rw [hyperbolicVolterraLowerTime_apply, intervalIntegral.integral_same, sub_zero]
        exact hw_at_0 t ht
      have hp := hu_pde x hx t ht
      dsimp only [u, w, k, l, θ, p₁] at hu0 hp ⊢
      rw [hu0] at hp ⊢
      rw [sub_self, mul_zero, add_zero] at hp
      exact hp
    · dsimp only [u, w, θ, p₁, k, l]; rw [hu_bc t ht, hw_bc t ht]
    · dsimp only [u, w, θ, p₁, k, l]
      rw [hu_ic x hx]
      have hsub := hyperbolic_volterra_eq_sub_of_eq_add hfg.f_c1.continuousOn hu₀.continuousOn
        (w := w₀) (fun y _ ↦ rfl) hx
      have hint_eq : (∫ y in (0 : ℝ)..x, k x y *
            hyperbolicTransportSol (hyperbolicTheta (hyperbolicObsGain g k) l) Y U w₀ y 0) =
          ∫ y in (0 : ℝ)..x, k x y * w₀ y :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le hx.1] at hy
          rw [hw_ic y ⟨hy.1, hy.2.trans hx.2⟩]
      rw [volterraLowerIntegral_apply] at hsub ⊢
      rw [hw_ic x hx]
      dsimp only [k] at hint_eq
      linarith [hsub, hint_eq]
  refine ⟨u, hu_sol, fun v hv x hx t ht ↦ ?_⟩
  let qv : ℝ → ℝ := fun τ ↦ v 0 τ
  let wv : ℝ → ℝ → ℝ := fun y τ ↦ v y τ + hyperbolicVolterraLowerTime l v y τ
  have hvpde : ∀ y ∈ Icc (0 : ℝ) 1, ∀ τ ≥ (0 : ℝ),
      derivWithin (fun s ↦ v y s) (Ici (0 : ℝ)) τ =
        derivWithin (fun ξ ↦ v ξ τ) (Icc (0 : ℝ) 1) y + g y * v 0 τ +
          (∫ z in (0 : ℝ)..y, f y z * v z τ) + p₁ y * (qv τ - v 0 τ) := fun y hy τ hτ ↦ by
    dsimp only [qv]; rw [sub_self, mul_zero, add_zero]; exact hv.pde y hy τ hτ
  obtain ⟨hwv_c1, hwv_pde, hwv_bc, hwv_ic⟩ :=
    hyperbolic_backstepping_forward_pde hfg hv.c1 hvpde
  dsimp only at hwv_bc hwv_ic
  have hqv_cont : ContinuousOn qv (Ici (0 : ℝ)) :=
    hv.c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hτ ↦ ⟨left_mem_Icc.2 zero_le_one, hτ⟩
  have hwv_eq : ∀ y ∈ Icc (0 : ℝ) 1, ∀ τ ≥ (0 : ℝ),
      wv y τ = hyperbolicTransportSol θ qv U w₀ y τ := fun y hy τ hτ ↦
    eq_hyperbolicTransportSol_of_pde hwv_c1
      (continuousOn_hyperbolicTheta hfg.f_c1.continuousOn hfg.g_c1.continuousOn) hqv_cont
      hwv_pde (fun s hs ↦ by rw [hwv_bc s hs, hv.bc s hs])
      (fun z hz ↦ by
        rw [hwv_ic z hz, volterraLowerIntegral_apply]
        dsimp only [w₀, l]; rw [volterraLowerIntegral_apply]
        congr 1
        · exact hv.ic z hz
        · refine intervalIntegral.integral_congr fun η hη ↦ ?_
          rw [uIcc_of_le hz.1] at hη; rw [hv.ic η ⟨hη.1, hη.2.trans hz.2⟩])
      hy hτ
  have hqv_eq : ∀ τ ≥ (0 : ℝ), qv τ = Y τ := by
    refine hY_uniq qv hqv_cont ?_ ?_
    · intro τ hτ
      have hw0 := hwv_eq 0 (left_mem_Icc.2 zero_le_one) τ hτ.1
      have h0 : wv 0 τ = qv τ := by
        dsimp only [wv, qv]
        rw [hyperbolicVolterraLowerTime_apply, intervalIntegral.integral_same, add_zero]
      rw [h0, hyperbolicTransportSol_apply] at hw0
      have h0t : τ ≤ 1 := by linarith [hτ.2]
      dsimp only [θ, p₁, k, l] at hw0
      simp only [zero_add, add_zero, h0t, ↓reduceIte] at hw0
      exact hw0
    · intro τ hτ
      have hw0 := hwv_eq 0 (left_mem_Icc.2 zero_le_one) τ (by linarith)
      have h0 : wv 0 τ = qv τ := by
        dsimp only [wv, qv]
        rw [hyperbolicVolterraLowerTime_apply, intervalIntegral.integral_same, add_zero]
      rw [h0, hyperbolicTransportSol_apply] at hw0
      rcases eq_or_lt_of_le hτ with rfl | hgt
      · dsimp only [θ, p₁, k, l] at hw0
        simp only [zero_add, add_zero, le_rfl, ↓reduceIte, hw₀_bc] at hw0
        simpa only [sub_self] using hw0
      · have hnot : ¬ (τ ≤ 1) := by linarith
        dsimp only [θ, p₁, k, l] at hw0
        simp only [zero_add, add_zero, hnot, ↓reduceIte] at hw0
        exact hw0
  have hwv_eq_w : ∀ y ∈ Icc (0 : ℝ) 1, wv y t = w y t := fun y hy ↦ by
    rw [hwv_eq y hy t ht]
    dsimp only [w]
    rw [hyperbolicTransportSol_apply, hyperbolicTransportSol_apply]
    split_ifs with hyt
    · congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht] at hτ; rw [hqv_eq τ hτ.1]
    · congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le (by linarith [hy.2])] at hτ; rw [hqv_eq τ (by linarith [hτ.1])]
  have hv_c : ContinuousOn (fun y ↦ v y t) (Icc (0 : ℝ) 1) :=
    hv.c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy ↦ ⟨hy, ht⟩
  have hv_sub := hyperbolic_volterra_eq_sub_of_eq_add hfg.f_c1.continuousOn hv_c
    (w := fun y ↦ w y t)
    (fun y hy ↦ by
      rw [← hwv_eq_w y hy]
      dsimp only [wv, l]; rw [hyperbolicVolterraLowerTime_apply, volterraLowerIntegral_apply]) hx
  have hu_sub' : u x t = w x t - volterraLowerIntegral k 0 (fun y ↦ w y t) x := by
    dsimp only [u, k]; rw [hyperbolicVolterraLowerTime_apply, volterraLowerIntegral_apply]
  rw [hv_sub, hu_sub']

/-- **Global Classical Well-Posedness of the Observer PIDE** (`eq:hyperbolicObs1`--
`eq:hyperbolicObs2`, `iasson2`, L141-151): given a plant solution `u`, $\hat{u}_0 \in C^1([0, 1])$,
and observer compatibility `IsHyperbolicObsCompat f g p₁ U u₀ uHat₀`, there exists a unique
global $C^1([0, 1] \times [0, \infty))$ solution `uHat` satisfying
`IsHyperbolicObsSol f g p₁ U uHat₀ u uHat`. -/
theorem existsUnique_isHyperbolicObsSol {f : ℝ → ℝ → ℝ} {g U u₀ uHat₀ : ℝ → ℝ}
    (hfg : IsHyperbolicAssmp f g) (hU : ContDiffOn ℝ 1 U (Ici 0))
    (huHat₀ : ContDiffOn ℝ 1 uHat₀ (Icc (0 : ℝ) 1))
    {u : ℝ → ℝ → ℝ} (hu : IsHyperbolicPlantSol f g U u₀ u)
    (hc : IsHyperbolicObsCompat f g (hyperbolicObsGain g (hyperbolicKernel f)) U u₀ uHat₀) :
    ∃ uHat : ℝ → ℝ → ℝ,
      IsHyperbolicObsSol f g (hyperbolicObsGain g (hyperbolicKernel f)) U uHat₀ u uHat ∧
      ∀ vHat : ℝ → ℝ → ℝ,
        IsHyperbolicObsSol f g (hyperbolicObsGain g (hyperbolicKernel f)) U uHat₀ u vHat →
          ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ), vHat x t = uHat x t := by
  let k := hyperbolicKernel f; let l := hyperbolicInvKernel f
  let p₁ := hyperbolicObsGain g k; let θ := hyperbolicTheta p₁ l
  let wHat₀ : ℝ → ℝ := fun x ↦ uHat₀ x + volterraLowerIntegral l 0 uHat₀ x
  have hwHat₀_c1 : ContDiffOn ℝ 1 wHat₀ (Icc (0 : ℝ) 1) :=
    contDiffOn_one_add_volterra_l hfg.f_c1 huHat₀
  have hwHat₀_bc : wHat₀ 1 = U 0 := by
    dsimp only [wHat₀]; rw [add_volterra_l_at_one hfg.f_c1.continuousOn, hc.bc]
  have hp1_at1 : p₁ 1 = g 1 := by
    dsimp only [p₁, k]; rw [hyperbolicObsGain_apply,
      hyperbolicKernel_bc hfg.f_c1.continuousOn (left_mem_Icc.2 zero_le_one), sub_zero]
  have hwHat₀_dc : derivWithin U (Ici (0 : ℝ)) 0 =
      derivWithin wHat₀ (Icc (0 : ℝ) 1) 1 + θ 1 * u 0 0 := by
    dsimp only [θ, p₁, k]
    rw [hu.ic 0 (left_mem_Icc.2 zero_le_one), hyperbolicTheta_at_one hfg.f_c1.continuousOn,
      derivWithin_add_volterra_l_at_one hfg.f_c1 huHat₀]
    have hdc := hc.deriv_compat
    dsimp only [p₁, k] at hp1_at1; rw [hp1_at1] at hdc
    linarith [hdc]
  have hu0_c : ContinuousOn (fun τ ↦ u 0 τ) (Ici (0 : ℝ)) :=
    hu.c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hτ ↦ ⟨left_mem_Icc.2 zero_le_one, hτ⟩
  let wHat : ℝ → ℝ → ℝ := hyperbolicTransportSol θ (fun τ ↦ u 0 τ) U wHat₀
  let uHat : ℝ → ℝ → ℝ := fun x t ↦ wHat x t - hyperbolicVolterraLowerTime k wHat x t
  obtain ⟨hw_c1, hw_pde, hw_bc, hw_ic⟩ := hyperbolicTransportSol_c1_and_pde
    (contDiffOn_one_hyperbolicTheta hfg.f_c1 hfg.g_c1) hu0_c hU hwHat₀_c1 hwHat₀_bc
    (by dsimp only [θ, p₁, k] at hwHat₀_dc; exact hwHat₀_dc)
  obtain ⟨huHat_c1, huHat_pde, huHat_bc, huHat_ic⟩ :=
    hyperbolic_backstepping_backward_pde hfg hw_c1 hw_pde
  dsimp only at huHat_bc huHat_ic
  have huHat_sol : IsHyperbolicObsSol f g p₁ U uHat₀ u uHat := by
    refine ⟨huHat_c1, huHat_pde, fun t ht ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only [uHat, wHat, θ, p₁, k, l]; rw [huHat_bc t ht, hw_bc t ht]
    · dsimp only [uHat, wHat, θ, p₁, k, l]
      rw [huHat_ic x hx]
      have hsub := hyperbolic_volterra_eq_sub_of_eq_add hfg.f_c1.continuousOn huHat₀.continuousOn
        (w := wHat₀) (fun y _ ↦ rfl) hx
      have hint_eq : (∫ y in (0 : ℝ)..x, k x y *
            hyperbolicTransportSol (hyperbolicTheta (hyperbolicObsGain g k) l)
              (fun τ ↦ u 0 τ) U wHat₀ y 0) =
          ∫ y in (0 : ℝ)..x, k x y * wHat₀ y :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [uIcc_of_le hx.1] at hy; rw [hw_ic y ⟨hy.1, hy.2.trans hx.2⟩]
      rw [volterraLowerIntegral_apply] at hsub ⊢
      rw [hw_ic x hx]
      dsimp only [k] at hint_eq
      linarith [hsub, hint_eq]
  refine ⟨uHat, huHat_sol, fun vHat hvHat x hx t ht ↦ ?_⟩
  let wvHat : ℝ → ℝ → ℝ := fun y τ ↦ vHat y τ + hyperbolicVolterraLowerTime l vHat y τ
  obtain ⟨hwv_c1, hwv_pde, hwv_bc, hwv_ic⟩ :=
    hyperbolic_backstepping_forward_pde hfg hvHat.c1 hvHat.pde
  dsimp only at hwv_bc hwv_ic
  have hwv_eq : ∀ y ∈ Icc (0 : ℝ) 1, wvHat y t = wHat y t := fun y hy ↦
    eq_hyperbolicTransportSol_of_pde hwv_c1
      (continuousOn_hyperbolicTheta hfg.f_c1.continuousOn hfg.g_c1.continuousOn) hu0_c
      hwv_pde (fun s hs ↦ by rw [hwv_bc s hs, hvHat.bc s hs])
      (fun z hz ↦ by
        rw [hwv_ic z hz, volterraLowerIntegral_apply]
        dsimp only [wHat₀, l]; rw [volterraLowerIntegral_apply]
        congr 1
        · exact hvHat.ic z hz
        · refine intervalIntegral.integral_congr fun η hη ↦ ?_
          rw [uIcc_of_le hz.1] at hη; rw [hvHat.ic η ⟨hη.1, hη.2.trans hz.2⟩])
      hy ht
  have hvHat_c : ContinuousOn (fun y ↦ vHat y t) (Icc (0 : ℝ) 1) :=
    hvHat.c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy ↦ ⟨hy, ht⟩
  have hv_sub := hyperbolic_volterra_eq_sub_of_eq_add hfg.f_c1.continuousOn hvHat_c
    (w := fun y ↦ wHat y t)
    (fun y hy ↦ by
      rw [← hwv_eq y hy]
      dsimp only [wvHat, l]; rw [hyperbolicVolterraLowerTime_apply, volterraLowerIntegral_apply]) hx
  have hu_sub' : uHat x t = wHat x t - volterraLowerIntegral k 0 (fun y ↦ wHat y t) x := by
    dsimp only [uHat, k]; rw [hyperbolicVolterraLowerTime_apply, volterraLowerIntegral_apply]
  rw [hv_sub, hu_sub']

end WellPosedness

/-! ### 3. Exponential Stability & Finite-Time Exactness (`thm:hyperbolicErrConverges`) -/

section Theorem2

private lemma errSystem_target_props {f : ℝ → ℝ → ℝ} {g U u₀ uHat₀ : ℝ → ℝ}
    {u uHat : ℝ → ℝ → ℝ} (hfg : IsHyperbolicAssmp f g)
    (hu : IsHyperbolicPlantSol f g U u₀ u)
    (huHat : IsHyperbolicObsSol f g (hyperbolicObsGain g (hyperbolicKernel f)) U uHat₀ u uHat) :
    let l := hyperbolicInvKernel f
    let wTilde : ℝ → ℝ → ℝ := fun x t ↦
      (u x t - uHat x t) + hyperbolicVolterraLowerTime l (fun y τ ↦ u y τ - uHat y τ) x t
    ContDiffOn ℝ 1 wTilde.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
        derivWithin (fun τ ↦ wTilde x τ) (Ici (0 : ℝ)) t -
          derivWithin (fun ξ ↦ wTilde ξ t) (Icc (0 : ℝ) 1) x = 0) ∧
      (∀ t ≥ (0 : ℝ), wTilde 1 t = 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, wTilde x 0 =
        (u₀ x - uHat₀ x) + volterraLowerIntegral l 0 (fun y ↦ u₀ y - uHat₀ y) x) := by
  let p₁ := hyperbolicObsGain g (hyperbolicKernel f)
  let uTilde : ℝ → ℝ → ℝ := fun x t ↦ u x t - uHat x t
  have huTilde_c1 : ContDiffOn ℝ 1 uTilde.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    hu.c1.sub huHat.c1
  have huTilde_pde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0 : ℝ),
      derivWithin (fun τ ↦ uTilde x τ) (Ici (0 : ℝ)) t =
        derivWithin (fun ξ ↦ uTilde ξ t) (Icc (0 : ℝ) 1) x + g x * uTilde 0 t +
          (∫ y in (0 : ℝ)..x, f x y * uTilde y t) + p₁ x * (0 - uTilde 0 t) := by
    intro x hx t ht
    have hut : derivWithin (fun τ ↦ uTilde x τ) (Ici (0 : ℝ)) t =
        derivWithin (fun τ ↦ u x τ) (Ici (0 : ℝ)) t -
          derivWithin (fun τ ↦ uHat x τ) (Ici (0 : ℝ)) t :=
      ((hasDerivWithinAt_time_slice' hu.c1 hx ht).sub
        (hasDerivWithinAt_time_slice' huHat.c1 hx ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)
    have hux : derivWithin (fun ξ ↦ uTilde ξ t) (Icc (0 : ℝ) 1) x =
        derivWithin (fun ξ ↦ u ξ t) (Icc (0 : ℝ) 1) x -
          derivWithin (fun ξ ↦ uHat ξ t) (Icc (0 : ℝ) 1) x :=
      ((hasDerivWithinAt_space_slice' hu.c1 hx ht).sub
        (hasDerivWithinAt_space_slice' huHat.c1 hx ht)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one x hx)
    have hf_sl : ContinuousOn (fun y ↦ f x y) (Icc 0 x) :=
      hfg.f_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ mem_triangleIcc.2 ⟨hy.1, hy.2, hx.2⟩
    have hu_sl : ContinuousOn (fun y ↦ u y t) (Icc 0 x) :=
      hu.c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ ⟨⟨hy.1, hy.2.trans hx.2⟩, ht⟩
    have huHat_sl : ContinuousOn (fun y ↦ uHat y t) (Icc 0 x) :=
      huHat.c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ ⟨⟨hy.1, hy.2.trans hx.2⟩, ht⟩
    have hint_sub : (∫ y in (0 : ℝ)..x, f x y * u y t) -
        (∫ y in (0 : ℝ)..x, f x y * uHat y t) =
        ∫ y in (0 : ℝ)..x, f x y * uTilde y t := by
      have hi1 : IntervalIntegrable (fun y ↦ f x y * u y t) volume 0 x :=
        (hf_sl.mul hu_sl : ContinuousOn (fun y ↦ f x y * u y t) (Icc 0 x)).intervalIntegrable_of_Icc
          hx.1
      have hi2 : IntervalIntegrable (fun y ↦ f x y * uHat y t) volume 0 x :=
        (hf_sl.mul huHat_sl :
          ContinuousOn (fun y ↦ f x y * uHat y t) (Icc 0 x)).intervalIntegrable_of_Icc hx.1
      rw [← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun y _ ↦ by dsimp only [uTilde]; ring
    have hmul : p₁ x * (0 - (u 0 t - uHat 0 t)) = - (p₁ x * (u 0 t - uHat 0 t)) := by ring
    dsimp only [uTilde]
    linarith [hut, hux, hu.pde x hx t ht, huHat.pde x hx t ht, hint_sub, hmul]
  obtain ⟨hw_c1, hw_pde, hw_bc, hw_ic⟩ :=
    hyperbolic_backstepping_forward_pde hfg huTilde_c1 huTilde_pde
  refine ⟨hw_c1, fun x hx t ht ↦ ?_, fun t ht ↦ ?_, fun x hx ↦ ?_⟩
  · have h := hw_pde x hx t ht; simpa only [mul_zero] using h
  · rw [hw_bc t ht]; dsimp only [uTilde]; rw [hu.bc t ht, huHat.bc t ht, sub_self]
  · rw [hw_ic x hx]; dsimp only [uTilde]
    congr 1
    · rw [hu.ic x hx, huHat.ic x hx]
    · rw [volterraLowerIntegral_apply, volterraLowerIntegral_apply]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hx.1] at hy
      rw [hu.ic y ⟨hy.1, hy.2.trans hx.2⟩, huHat.ic y ⟨hy.1, hy.2.trans hx.2⟩]

/-- **Theorem 2 (Finite-Time Exact Convergence)** (`thm:hyperbolicErrConverges`, L236):
for all $t \ge 1$ and $x \in [0, 1]$, the observer error vanishes identically, $\hat{u}(x, t) =
u(x, t)$. -/
theorem hyperbolic_err_eq_zero_of_ge_one {f : ℝ → ℝ → ℝ} {g U u₀ uHat₀ : ℝ → ℝ}
    {u uHat : ℝ → ℝ → ℝ} (hfg : IsHyperbolicAssmp f g)
    (hu : IsHyperbolicPlantSol f g U u₀ u)
    (huHat : IsHyperbolicObsSol f g (hyperbolicObsGain g (hyperbolicKernel f)) U uHat₀ u uHat)
    {t : ℝ} (ht : 1 ≤ t) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    uHat x t = u x t := by
  let k := hyperbolicKernel f; let l := hyperbolicInvKernel f
  let uTilde : ℝ → ℝ → ℝ := fun y τ ↦ u y τ - uHat y τ
  let wTilde : ℝ → ℝ → ℝ := fun y τ ↦ uTilde y τ + hyperbolicVolterraLowerTime l uTilde y τ
  obtain ⟨hw_c1, hw_pde, hw_bc, _⟩ := errSystem_target_props hfg hu huHat
  dsimp only at hw_bc
  have hw_zero : ∀ y ∈ Icc (0 : ℝ) 1, wTilde y t = 0 := fun y hy ↦ by
    have heq := eq_hyperbolicTransportSol_of_pde hw_c1 (r := fun _ ↦ (0 : ℝ)) (q := fun _ ↦ (0 : ℝ))
      (U := fun _ ↦ (0 : ℝ)) (w₀ := fun z ↦ wTilde z 0) continuousOn_const continuousOn_const
      (fun a ha s hs ↦ by simpa only [zero_mul] using hw_pde a ha s hs)
      hw_bc (fun _ _ ↦ rfl) hy (zero_le_one.trans ht)
    dsimp only [wTilde]
    rw [heq, hyperbolicTransportSol_apply]
    split_ifs with hyt
    · have h1 : y + t = 1 := le_antisymm hyt (by linarith [hy.1, ht])
      dsimp only [wTilde, uTilde, l]
      rw [h1, hw_bc 0 le_rfl]; simp
    · simp
  have huTilde_c : ContinuousOn (fun y ↦ uTilde y t) (Icc (0 : ℝ) 1) :=
    (hu.c1.sub huHat.c1).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy ↦ ⟨hy, zero_le_one.trans ht⟩
  have hsub := hyperbolic_volterra_eq_sub_of_eq_add hfg.f_c1.continuousOn huTilde_c
    (w := fun y ↦ wTilde y t)
    (fun y _ ↦ by
      dsimp only [wTilde, l]; rw [hyperbolicVolterraLowerTime_apply, volterraLowerIntegral_apply])
    hx
  have hzero : uTilde x t = 0 := by
    rw [hsub, hw_zero x hx, volterraLowerIntegral_apply,
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ by
        rw [uIcc_of_le hx.1] at hy; rw [hw_zero y ⟨hy.1, hy.2.trans hx.2⟩, mul_zero],
      intervalIntegral.integral_zero, sub_zero]
  dsimp only [uTilde] at hzero
  linarith [hzero]

/-- **Theorem 2 (Exponential $L^2$ Stability)** (`thm:hyperbolicErrConverges`, L221-237):
the plant-observer estimation error decays exponentially in $L^2(0, 1)$ for every $c > 0$ and
$t \ge 0$ with overshoot `hyperbolicM c (M_f f)`. -/
theorem hyperbolic_err_exp_decay {f : ℝ → ℝ → ℝ} {g U u₀ uHat₀ : ℝ → ℝ}
    {u uHat : ℝ → ℝ → ℝ} (hfg : IsHyperbolicAssmp f g)
    (hu : IsHyperbolicPlantSol f g U u₀ u)
    (huHat : IsHyperbolicObsSol f g (hyperbolicObsGain g (hyperbolicKernel f)) U uHat₀ u uHat)
    {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (∫ x in (0 : ℝ)..1, (u x t - uHat x t) ^ 2) ≤
      hyperbolicM c (M_f f) * Real.exp (-c * t) *
        Real.sqrt (∫ x in (0 : ℝ)..1, (u₀ x - uHat₀ x) ^ 2) := by
  let k := hyperbolicKernel f; let l := hyperbolicInvKernel f
  let uTilde : ℝ → ℝ → ℝ := fun x τ ↦ u x τ - uHat x τ
  let wTilde : ℝ → ℝ → ℝ := fun x τ ↦ uTilde x τ + hyperbolicVolterraLowerTime l uTilde x τ
  obtain ⟨hw_c1, hw_pde, hw_bc, hw_ic⟩ := errSystem_target_props hfg hu huHat
  dsimp only at hw_bc hw_ic
  have hExp_c : Continuous fun x : ℝ ↦ Real.exp (2 * c * x) := by fun_prop
  let F : ℝ → ℝ → ℝ := fun x τ ↦ Real.exp (2 * c * x) * wTilde x τ ^ 2
  let Ft : ℝ → ℝ → ℝ := fun x τ ↦
    2 * Real.exp (2 * c * x) * wTilde x τ *
      fderivWithin ℝ wTilde.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) (x, τ) (0, 1)
  let V : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, F x τ
  let V' : ℝ → ℝ := fun τ ↦ -(1 / 2 : ℝ) * wTilde 0 τ ^ 2 - 2 * c * V τ
  have hVd : ∀ τ ≥ (0 : ℝ), HasDerivWithinAt V (V' τ) (Ici (0 : ℝ)) τ := fun τ hτ ↦ by
    let T : ℝ := τ + 1
    have hsub_dom : Icc (0 : ℝ) 1 ×ˢ Icc 0 T ⊆ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) :=
      fun p hp ↦ ⟨hp.1, hp.2.1⟩
    have hF_c : ContinuousOn F.uncurry (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) :=
      (hExp_c.continuousOn.comp continuousOn_fst (fun _ _ ↦ mem_univ _)).mul
        ((hw_c1.continuousOn.mono hsub_dom).pow 2)
    have hwt_c : ContinuousOn
        (fun p : ℝ × ℝ ↦ fderivWithin ℝ wTilde.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) p (0, 1))
        (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
      (hw_c1.continuousOn_fderivWithin ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Ici 0))
        le_rfl).clm_apply continuousOn_const
    have hFt_c : ContinuousOn Ft.uncurry (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) :=
      (((hExp_c.continuousOn.comp continuousOn_fst (fun _ _ ↦ mem_univ _)).const_mul 2).mul
        (hw_c1.continuousOn.mono hsub_dom)).mul (hwt_c.mono hsub_dom)
    have hdrv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 T,
        HasDerivWithinAt (fun σ ↦ F x σ) (Ft x s) (Icc 0 T) s := fun x hx s hs ↦ by
      have hd : HasDerivWithinAt (fun σ ↦ wTilde x σ)
          (fderivWithin ℝ wTilde.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) (x, s) (0, 1))
          (Icc 0 T) s := by
        have hd0 := (hasDerivWithinAt_time_slice' hw_c1 hx hs.1).mono
          (fun _ h ↦ h.1 : Icc 0 T ⊆ Ici (0 : ℝ))
        rw [hyperbolic_derivWithin_time_eq_fderivWithin hw_c1 hx hs.1] at hd0
        exact hd0
      refine (((hd.mul hd).const_mul (Real.exp (2 * c * x))).congr_deriv
        (by dsimp only [Ft]; ring)).congr (fun σ _ ↦ ?_) ?_
      · simp only [F, Pi.mul_apply, sq]
      · simp only [F, Pi.mul_apply, sq]
    have hInt := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn
      (F := F) (Ft := Ft) hF_c hFt_c hdrv ⟨hτ, by dsimp [T]; linarith⟩
      (eventually_nhdsWithin_of_forall fun _ _ ↦ left_mem_Icc.2 zero_le_one)
      (eventually_nhdsWithin_of_forall fun _ _ ↦ right_mem_Icc.2 zero_le_one)
      (hasDerivWithinAt_const τ (Icc 0 T) (0 : ℝ)) (hasDerivWithinAt_const τ (Icc 0 T) (1 : ℝ))
    have hsub_nhds : Iio T ∩ Ici (0 : ℝ) ⊆ Icc 0 T := fun s hs ↦ ⟨hs.2, hs.1.le⟩
    have hmem : Icc 0 T ∈ 𝓝[Ici (0 : ℝ)] τ :=
      mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, mem_Iio.2 (by dsimp [T]; linarith), hsub_nhds⟩
    have hInt' : HasDerivWithinAt (fun t ↦ ∫ x in (0 : ℝ)..1, F x t)
        (∫ x in (0 : ℝ)..1, Ft x τ) (Ici (0 : ℝ)) τ :=
      (hInt.mono_of_mem_nhdsWithin hmem).congr_deriv (by simp)
    have hV_d := hInt'.const_mul (1 / 2 : ℝ)
    let ψ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.exp (2 * c * x) * wTilde x τ ^ 2
    have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1) :=
      (hExp_c.continuousOn.const_mul (1 / 2 : ℝ)).mul
        ((hw_c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x hx ↦ ⟨hx, hτ⟩).pow 2)
    have hψ_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt ψ (c * F x τ + (1 / 2 : ℝ) * Ft x τ) x := fun x hx ↦ by
      have hx1 : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
      have hwx : HasDerivAt (fun ξ ↦ wTilde ξ τ)
          (derivWithin (fun ξ ↦ wTilde ξ τ) (Icc (0 : ℝ) 1) x) x :=
        ((hasDerivWithinAt_space_slice' hw_c1 hx1 hτ).mono Ioo_subset_Icc_self).hasDerivAt
          (Ioo_mem_nhds hx.1 hx.2)
      have hexp : HasDerivAt (fun ξ ↦ (1 / 2 : ℝ) * Real.exp (2 * c * ξ))
          (c * Real.exp (2 * c * x)) x :=
        (((Real.hasDerivAt_exp (2 * c * x)).comp x
          (((hasDerivAt_id' x).const_mul (2 * c)).congr_deriv (mul_one _))).const_mul
          (1 / 2 : ℝ)).congr_deriv (by ring)
      have hpde_x : fderivWithin ℝ wTilde.uncurry (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) (x, τ) (0, 1) =
          derivWithin (fun ξ ↦ wTilde ξ τ) (Icc (0 : ℝ) 1) x := by
        rw [← hyperbolic_derivWithin_time_eq_fderivWithin hw_c1 hx1 hτ]
        linarith [hw_pde x hx1 τ hτ]
      refine ((hexp.mul (hwx.mul hwx)).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun ξ ↦ ?_)
      · dsimp only [F, Ft]; rw [hpde_x]; simp only [Pi.mul_apply, ← sq]; ring
      · simp only [ψ, Pi.mul_apply, sq]
    have hint_F : IntervalIntegrable (fun x ↦ c * F x τ) volume 0 1 :=
      ((hF_c.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hx, ⟨hτ, by dsimp [T]; linarith⟩⟩).const_mul c).intervalIntegrable_of_Icc
        zero_le_one
    have hint_Ft : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * Ft x τ) volume 0 1 :=
      ((hFt_c.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hx, ⟨hτ, by dsimp [T]; linarith⟩⟩).const_mul
          (1 / 2 : ℝ)).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hψ_cont hψ_deriv
      (hint_F.add hint_Ft)
    rw [intervalIntegral.integral_add hint_F hint_Ft, intervalIntegral.integral_const_mul] at hftc
    have hψ1 : ψ 1 = 0 := by dsimp only [ψ, wTilde, uTilde, l]; rw [hw_bc τ hτ]; ring
    have hψ0 : ψ 0 = (1 / 2 : ℝ) * wTilde 0 τ ^ 2 := by dsimp only [ψ]; simp
    have hV_eq_half : (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Ft x τ =
        ∫ x in (0 : ℝ)..1, (1 / 2 : ℝ) * Ft x τ :=
      (intervalIntegral.integral_const_mul (1 / 2 : ℝ) fun x ↦ Ft x τ).symm
    have hV_val : V' τ = (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Ft x τ := by
      dsimp only [V', V]; linarith [hftc, hψ1, hψ0, hV_eq_half]
    exact hV_d.congr_deriv hV_val.symm
  have hV_cont : ContinuousOn V (Ici (0 : ℝ)) := fun τ hτ ↦ (hVd τ hτ).continuousWithinAt
  have hV'_le : ∀ τ ≥ (0 : ℝ), V' τ ≤ -(2 * c) * V τ := fun τ _ ↦ by
    dsimp only [V']; linarith [show 0 ≤ (1 / 2 : ℝ) * wTilde 0 τ ^ 2 by positivity]
  have hdecay := hyperbolic_decay_of_deriv_le hV_cont hVd hV'_le ht
  have hw_sl_c : ∀ τ ≥ (0 : ℝ), ContinuousOn (fun x ↦ wTilde x τ) (Icc (0 : ℝ) 1) := fun τ hτ ↦
    hw_c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, hτ⟩
  have hlow : (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, wTilde x t ^ 2 ≤ V t := by
    dsimp only [V, F]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (((hw_sl_c t ht).pow 2).const_mul (1 / 2 : ℝ) |>.intervalIntegrable_of_Icc zero_le_one)
      ((hExp_c.continuousOn.mul ((hw_sl_c t ht).pow 2)).const_mul
        (1 / 2 : ℝ) |>.intervalIntegrable_of_Icc zero_le_one)
      fun x hx ↦ ?_
    have hexp : 1 ≤ Real.exp (2 * c * x) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hc.le) hx.1)
    nlinarith [sq_nonneg (wTilde x t)]
  have hhigh : V 0 ≤ (1 / 2 : ℝ) * Real.exp (2 * c) * ∫ x in (0 : ℝ)..1, wTilde x 0 ^ 2 := by
    dsimp only [V, F]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hExp_c.continuousOn.mul ((hw_sl_c 0 le_rfl).pow 2)).const_mul
        (1 / 2 : ℝ) |>.intervalIntegrable_of_Icc zero_le_one)
      (((hw_sl_c 0 le_rfl).pow 2).const_mul ((1 / 2 : ℝ) * Real.exp (2 * c))
        |>.intervalIntegrable_of_Icc zero_le_one)
      fun x hx ↦ ?_
    have hexp : Real.exp (2 * c * x) ≤ Real.exp (2 * c) :=
      Real.exp_le_exp.2 (by nlinarith [hc, hx.2])
    nlinarith [sq_nonneg (wTilde x 0)]
  have hw_l2 : ∫ x in (0 : ℝ)..1, wTilde x t ^ 2 ≤
      Real.exp (2 * c) * Real.exp (-(2 * c) * t) * ∫ x in (0 : ℝ)..1, wTilde x 0 ^ 2 := by
    have hV_ineq : (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, wTilde x t ^ 2 ≤
        ((1 / 2 : ℝ) * Real.exp (2 * c) * ∫ x in (0 : ℝ)..1, wTilde x 0 ^ 2) *
          Real.exp (-(2 * c) * t) :=
      hlow.trans (hdecay.trans (mul_le_mul_of_nonneg_right hhigh (Real.exp_pos _).le))
    linarith [hV_ineq]
  have hu_t_c : ContinuousOn (fun x ↦ uTilde x t) (Icc (0 : ℝ) 1) :=
    (hu.c1.sub huHat.c1).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, ht⟩
  have hu_sub_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      u x t - uHat x t = wTilde x t - volterraLowerIntegral k 0 (fun y ↦ wTilde y t) x :=
    fun x hx ↦ hyperbolic_volterra_eq_sub_of_eq_add hfg.f_c1.continuousOn hu_t_c
      (w := fun y ↦ wTilde y t)
      (fun y _ ↦ by
        dsimp only [wTilde, l]; rw [hyperbolicVolterraLowerTime_apply, volterraLowerIntegral_apply])
      hx
  have hL_t : ∫ x in (0 : ℝ)..1, (u x t - uHat x t) ^ 2 ≤
      (1 + M_f f * Real.exp (M_f f)) ^ 2 * ∫ x in (0 : ℝ)..1, wTilde x t ^ 2 := by
    have hint_eq : (∫ x in (0 : ℝ)..1, (u x t - uHat x t) ^ 2) =
        ∫ x in (0 : ℝ)..1,
          (wTilde x t - volterraLowerIntegral k 0 (fun y ↦ wTilde y t) x) ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx; rw [hu_sub_eq x hx]
    rw [hint_eq]
    exact hyperbolic_volterra_sub_l2_le hfg.f_c1.continuousOn (hw_sl_c t ht)
  have hu0_c : ContinuousOn (fun x ↦ u₀ x - uHat₀ x) (Icc (0 : ℝ) 1) :=
    ((hu.c1.sub huHat.c1).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, le_rfl⟩).congr fun x hx ↦ by
        simp only [Function.comp_def, Function.uncurry_apply_pair, id_eq]
        rw [hu.ic x hx, huHat.ic x hx]
  have hR_0 : ∫ x in (0 : ℝ)..1, wTilde x 0 ^ 2 ≤
      (1 + M_f f * Real.exp (M_f f) * Real.exp (M_f f * Real.exp (M_f f))) ^ 2 *
        ∫ x in (0 : ℝ)..1, (u₀ x - uHat₀ x) ^ 2 := by
    have hint_eq : (∫ x in (0 : ℝ)..1, wTilde x 0 ^ 2) =
        ∫ x in (0 : ℝ)..1,
          ((u₀ x - uHat₀ x) +
            volterraLowerIntegral l 0 (fun y ↦ u₀ y - uHat₀ y) x) ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        dsimp only [wTilde, uTilde, l]; rw [hw_ic x hx]
    rw [hint_eq]
    exact hyperbolic_volterra_add_l2_le hfg.f_c1.continuousOn hu0_c
  let A : ℝ := 1 + M_f f * Real.exp (M_f f)
  let B : ℝ := 1 + M_f f * Real.exp (M_f f) * Real.exp (M_f f * Real.exp (M_f f))
  have hM_nn : 0 ≤ Real.exp (2 * c) * Real.exp (-(2 * c) * t) :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hsq_le : ∫ x in (0 : ℝ)..1, (u x t - uHat x t) ^ 2 ≤
      (hyperbolicM c (M_f f) * Real.exp (-c * t)) ^ 2 *
        ∫ x in (0 : ℝ)..1, (u₀ x - uHat₀ x) ^ 2 := by
    have h1 := hL_t.trans (mul_le_mul_of_nonneg_left hw_l2 (sq_nonneg A))
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR_0 hM_nn)
      (sq_nonneg A))
    have heq_coef : A ^ 2 * (Real.exp (2 * c) * Real.exp (-(2 * c) * t) * B ^ 2) =
        (hyperbolicM c (M_f f) * Real.exp (-c * t)) ^ 2 := by
      rw [hyperbolicM_def, show Real.exp (2 * c) = Real.exp c * Real.exp c by
        rw [← Real.exp_add]; ring_nf, show Real.exp (-(2 * c) * t) =
        Real.exp (-c * t) * Real.exp (-c * t) by rw [← Real.exp_add]; ring_nf]
      dsimp only [A, B]; ring
    linarith [h2, show A ^ 2 * (Real.exp (2 * c) * Real.exp (-(2 * c) * t) *
        (B ^ 2 * ∫ x in (0 : ℝ)..1, (u₀ x - uHat₀ x) ^ 2)) =
        (hyperbolicM c (M_f f) * Real.exp (-c * t)) ^ 2 *
          ∫ x in (0 : ℝ)..1, (u₀ x - uHat₀ x) ^ 2 by
      rw [← heq_coef]; ring]
  have hcoef_nn : 0 ≤ hyperbolicM c (M_f f) * Real.exp (-c * t) :=
    mul_nonneg (hyperbolicM_pos c (M_f_nonneg hfg.f_c1.continuousOn)).le (Real.exp_pos _).le
  calc Real.sqrt (∫ x in (0 : ℝ)..1, (u x t - uHat x t) ^ 2)
      ≤ Real.sqrt ((hyperbolicM c (M_f f) * Real.exp (-c * t)) ^ 2 *
          ∫ x in (0 : ℝ)..1, (u₀ x - uHat₀ x) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt ((hyperbolicM c (M_f f) * Real.exp (-c * t)) ^ 2) *
          Real.sqrt (∫ x in (0 : ℝ)..1, (u₀ x - uHat₀ x) ^ 2) :=
        Real.sqrt_mul (sq_nonneg _) _
    _ = hyperbolicM c (M_f f) * Real.exp (-c * t) *
          Real.sqrt (∫ x in (0 : ℝ)..1, (u₀ x - uHat₀ x) ^ 2) := by
        rw [Real.sqrt_sq hcoef_nn]

/-- **Theorem 2 ($L^2((0, 1))$ `spatialSliceLp` Norm Form)** (`thm:hyperbolicErrConverges`):
the `DirichletHeat.spatialSliceLp` norm of the estimation error satisfies the same exponential
convergence bound. -/
theorem hyperbolic_err_exp_decay_lp {f : ℝ → ℝ → ℝ} {g U u₀ uHat₀ : ℝ → ℝ}
    {u uHat : ℝ → ℝ → ℝ} (hfg : IsHyperbolicAssmp f g)
    (hu : IsHyperbolicPlantSol f g U u₀ u)
    (huHat : IsHyperbolicObsSol f g (hyperbolicObsGain g (hyperbolicKernel f)) U uHat₀ u uHat)
    {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    ‖DirichletHeat.spatialSliceLp (fun x ↦ u x t - uHat x t)‖ ≤
      hyperbolicM c (M_f f) * Real.exp (-c * t) *
        ‖DirichletHeat.spatialSliceLp (fun x ↦ u₀ x - uHat₀ x)‖ := by
  have hut_c : ContinuousOn (fun x ↦ u x t - uHat x t) (Icc (0 : ℝ) 1) :=
    (hu.c1.sub huHat.c1).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, ht⟩
  have hu0_c : ContinuousOn (fun x ↦ u₀ x - uHat₀ x) (Icc (0 : ℝ) 1) :=
    ((hu.c1.sub huHat.c1).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, le_rfl⟩).congr fun x hx ↦ by
        simp only [Function.comp_def, Function.uncurry_apply_pair, id_eq]
        rw [hu.ic x hx, huHat.ic x hx]
  rw [norm_spatialSliceLp_eq_sqrt_integral_sq hut_c,
    norm_spatialSliceLp_eq_sqrt_integral_sq hu0_c]
  exact hyperbolic_err_exp_decay hfg hu huHat hc ht

end Theorem2

/-! ### 4. Explicit Moving-Horizon Estimator (`thm:hyperbolicExplicit`) -/

section Theorem3

/-- **Theorem 3 (Explicit Hyperbolic Moving-Horizon Estimator)** (`thm:hyperbolicExplicit`,
L265-284, `eq:hyperbolicObsBckTransfrom`, `eq:hyperbolicExplicit1`, `eq:hyperbolicExplicit2`):
for all $t \ge 1$ and $x \in [0, 1]$, the PDE observer state $\hat{u}(x, t)$ equals the
backstepping inverse transform of the explicit finite-horizon target formula $\hat{w}(x, t)$
requiring only boundary measurements $u(0, \tau)$ and boundary controls $U(\tau)$ over
$\tau \in [t - 1, t]$. -/
theorem hyperbolic_explicit_mhe {f : ℝ → ℝ → ℝ} {g U u₀ uHat₀ : ℝ → ℝ}
    {u uHat : ℝ → ℝ → ℝ} (hfg : IsHyperbolicAssmp f g)
    (hu : IsHyperbolicPlantSol f g U u₀ u)
    (huHat : IsHyperbolicObsSol f g (hyperbolicObsGain g (hyperbolicKernel f)) U uHat₀ u uHat)
    {t : ℝ} (ht : 1 ≤ t) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    let k := hyperbolicKernel f
    let l := hyperbolicInvKernel f
    let θ := hyperbolicTheta (hyperbolicObsGain g k) l
    let wHat : ℝ → ℝ → ℝ := fun y τ ↦
      (∫ s in (τ + y - 1)..τ, θ (τ + y - s) * u 0 s) + U (τ + y - 1)
    uHat x t = wHat x t - ∫ y in (0 : ℝ)..x, k x y * wHat y t := by
  intro k l θ wHat
  let wHat_b : ℝ → ℝ → ℝ := fun y τ ↦
    uHat y τ + hyperbolicVolterraLowerTime l uHat y τ
  obtain ⟨hw_c1, hw_pde, hw_bc, _⟩ :=
    hyperbolic_backstepping_forward_pde hfg huHat.c1 huHat.pde
  dsimp only at hw_bc
  have hu0_c : ContinuousOn (fun τ ↦ u 0 τ) (Ici (0 : ℝ)) :=
    hu.c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hτ ↦ ⟨left_mem_Icc.2 zero_le_one, hτ⟩
  have hw_eq : ∀ y ∈ Icc (0 : ℝ) 1, wHat_b y t = wHat y t := fun y hy ↦ by
    have htr := eq_hyperbolicTransportSol_of_pde hw_c1
      (continuousOn_hyperbolicTheta hfg.f_c1.continuousOn hfg.g_c1.continuousOn) hu0_c
      hw_pde (U := U) (fun s hs ↦ by rw [hw_bc s hs, huHat.bc s hs])
      (fun _ _ ↦ rfl) hy (zero_le_one.trans ht)
    dsimp only [wHat_b] at htr ⊢
    rw [htr, hyperbolicTransportSol_apply]
    dsimp only [wHat]
    split_ifs with hyt
    · have h1 : y + t = 1 := le_antisymm hyt (by linarith [hy.1, ht])
      have hy0 : y = 0 := by linarith [hy.1, ht, h1]
      have ht1 : t = 1 := by linarith [hy.1, ht, h1]
      subst hy0; subst ht1
      have hw10 : wHat_b 1 0 = U 0 := by
        dsimp only [wHat_b, l]; rw [hw_bc 0 le_rfl, huHat.bc 0 le_rfl]
      dsimp only [wHat_b, θ, k, l] at hw10 ⊢
      simp only [zero_add, add_zero, sub_self]
      rw [hw10]; ring
    · ring
  have huHat_c : ContinuousOn (fun y ↦ uHat y t) (Icc (0 : ℝ) 1) :=
    huHat.c1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy ↦ ⟨hy, zero_le_one.trans ht⟩
  have hsub := hyperbolic_volterra_eq_sub_of_eq_add hfg.f_c1.continuousOn huHat_c
    (w := fun y ↦ wHat_b y t)
    (fun y hy ↦ by
      dsimp only [wHat_b, l]; rw [hyperbolicVolterraLowerTime_apply, volterraLowerIntegral_apply])
    hx
  rw [hsub, hw_eq x hx, volterraLowerIntegral_apply]
  congr 1
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hx.1] at hy
  rw [hw_eq y ⟨hy.1, hy.2.trans hx.2⟩]

end Theorem3

end Papers.arxiv_2401_02516

end
