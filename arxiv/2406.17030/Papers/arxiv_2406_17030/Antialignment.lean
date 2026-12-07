/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Shiu, Flavio Tonioni, Hung V. Tran,
   "Analytic bounds on late-time axion-scalar cosmologies", arXiv:2406.17030 (v2),
   https://arxiv.org/abs/2406.17030. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2406_17030.Defs
public import Papers.arxiv_2406_17030.PhysicalBridge
public import Papers.arxiv_2406_17030.PrelimAndReparam

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.Analysis.ODE.IntegratingFactor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Axion-Scalar Antialignment Late-Time Convergence

Formalizes the axion-scalar antialignment convergence theory from Shiu–Tonioni–Tran
(`arXiv:2406.17030v2`), under standard Lean axioms:

* Minimal-face convex-hull representation `exists_weights_chMinimal` (without rank restrictions).
* Step (i) integrating-factor lower bounds `antialignment_inner_chMinimal_ge` and
  `liminf_norm_x_ge_of_antialignment`.
* Rescaled convergence theorems when `‖chMinimal c‖^2 < 1`: scalar convergence
  `tendsto_x_chMinimal`, axion decoupling `tendsto_w_zero_of_antialignment`, and kinetic-fraction
  convergence `tendsto_xiAut_chMinimal_of_antialignment`.
* Steep-potential kination convergence `tendsto_xiAut_one_of_antialignment_large` for
  `‖chMinimal c‖^2 ≥ 1`.
* Physical FLRW counterparts `tendsto_autX_chMinimal_of_isPhysicalFLRW`,
  `tendsto_autW_zero_of_isPhysicalFLRW`, `tendsto_flrwEps_antialignment`, and
  `tendsto_flrwEps_sub_one_of_antialignment_large`.
* Rank-deficient non-equilibrium ODE witness `remark1_rank_deficient_antialignment_witness`
  (`n = 2`, `m = 3`, `p = 1`) and orthogonal/axion-free specialization
  `tendsto_x_chMinimal_of_orthogonal_axions`.

## Main declarations

* `exists_weights_chMinimal`, `chMinimal_autC`, `norm_sq_chMinimal_autC`: minimal-face convex
  weights and physical rescaling identities.
* `antialignment_inner_chMinimal_ge`, `liminf_norm_x_ge_of_antialignment`: Step (i) lower bounds.
* `tendsto_x_chMinimal`, `tendsto_w_zero_of_antialignment`,
  `tendsto_xiAut_chMinimal_of_antialignment`, `tendsto_xiAut_one_of_antialignment_large`:
  rescaled antialignment convergence theorems.
* `tendsto_autX_chMinimal_of_isPhysicalFLRW`, `tendsto_autW_zero_of_isPhysicalFLRW`,
  `tendsto_flrwEps_antialignment`, `tendsto_flrwEps_sub_one_of_antialignment_large`:
  physical FLRW cosmological convergence theorems.
* `remark1_rank_deficient_antialignment_witness`, `tendsto_x_chMinimal_of_orthogonal_axions`:
  rank-deficient dynamic witness and orthogonal/axion-free specialization.

## Source correspondence

* `main.tex` (`arXiv:2406.17030v2`):
  - Section 2.1 (`Axion-scalar antialignment`, eqs. 253, 257, line 264).
  - Appendix A.2.1 (`Axion-scalar antialignment`, `theorem: axion-scalar antialignment - X
    convergence`, `corollary: axion-scalar antialignment - W convergence`,
    `corollary: axion-scalar antialignment - xi convergence`,
    `corollary: axion-scalar antialignment for large c - xi convergence`,
    `remark: paper-2 generalization`, lines 825–946).

## Formalization Notes

None in this module (note that `main.tex:872` states `ω ∈ ℝ^+`; when `y t₀ i = 1`, `ω = 0` is
possible, so the formal proof keeps `0 ≤ ω`).
-/

public section

namespace Papers.arxiv_2406_17030

open Filter Set MeasureTheory
open scoped RealInnerProductSpace Topology

section ConvexHullWeights

/-- Minimal-distance convex-hull representation: for any nonempty finite family `c`, `chMinimal c`
is a convex combination of the vectors lying on the minimal-distance hyperplane
`{i | ⟪c i, chMinimal c⟫ = ‖chMinimal c‖ ^ 2}`. No rank condition on `c` is required. -/
theorem exists_weights_chMinimal {n m : ℕ} (hm : 0 < m)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) :
    ∃ σ : Fin m → ℝ, (∀ i, 0 ≤ σ i) ∧ ∑ i, σ i = 1 ∧
      ∑ i, σ i • c i = chMinimal c ∧
      ∀ i, 0 < σ i → ⟪c i, chMinimal c⟫ = ‖chMinimal c‖ ^ 2 := by
  classical
  have hmem : chMinimal c ∈ convexHull ℝ (Set.range c) := chMinimal_mem hm c
  rw [convexHull_range_eq_exists_affineCombination] at hmem
  rcases hmem with ⟨s, w, hw0, hw1, hcomb⟩
  let σ : Fin m → ℝ := fun i ↦ if i ∈ s then w i else 0
  have hσ0 : ∀ i, 0 ≤ σ i := fun i ↦ by
    by_cases hi : i ∈ s <;> simp only [σ, hi, ↓reduceIte, le_rfl]
    exact hw0 i hi
  have hσ1 : ∑ i : Fin m, σ i = 1 := by
    have hsum : ∑ i : Fin m, σ i = ∑ i ∈ s, w i := by
      simp only [σ, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hsum.trans hw1
  have hσc : ∑ i : Fin m, σ i • c i = chMinimal c := by
    have hcm : s.affineCombination ℝ c w = ∑ i ∈ s, w i • c i := by
      rw [affineCombination_eq_centerMass hw1, Finset.centerMass_eq_of_sum_1 _ _ hw1]
    have hsum : ∑ i : Fin m, σ i • c i = ∑ i ∈ s, w i • c i := by
      simp only [σ, ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    exact hsum.trans (hcm.symm.trans hcomb)
  have hslack : ∀ i : Fin m, 0 ≤ σ i * (⟪c i, chMinimal c⟫ - ‖chMinimal c‖ ^ 2) := fun i ↦
    mul_nonneg (hσ0 i) (sub_nonneg.mpr (norm_sq_chMinimal_le_inner hm c
      (subset_convexHull ℝ (Set.range c) (Set.mem_range_self i))))
  have hsum_slack : ∑ i : Fin m, σ i * (⟪c i, chMinimal c⟫ - ‖chMinimal c‖ ^ 2) = 0 := by
    calc ∑ i : Fin m, σ i * (⟪c i, chMinimal c⟫ - ‖chMinimal c‖ ^ 2)
      _ = ∑ i : Fin m, (σ i * ⟪c i, chMinimal c⟫ - σ i * ‖chMinimal c‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
      _ = (∑ i : Fin m, ⟪σ i • c i, chMinimal c⟫) -
            (∑ i : Fin m, σ i) * ‖chMinimal c‖ ^ 2 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
      _ = ⟪∑ i : Fin m, σ i • c i, chMinimal c⟫ - 1 * ‖chMinimal c‖ ^ 2 := by
          rw [sum_inner, hσ1]
      _ = ⟪chMinimal c, chMinimal c⟫ - ‖chMinimal c‖ ^ 2 := by rw [hσc, one_mul]
      _ = 0 := by rw [real_inner_self_eq_norm_sq, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hslack i).mp hsum_slack
  refine ⟨σ, hσ0, hσ1, hσc, fun i hi ↦ ?_⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_left hi.ne')

/-- Minimal convex-hull vector of the rescaled couplings `autC d γ`. -/
theorem chMinimal_autC {n m : ℕ} (hm : 0 < m) {d : ℝ} (hd : 2 < d)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) :
    chMinimal (autC d γ) = (gammaBound d)⁻¹ • chMinimal γ := by
  have hfun : autC d γ = fun i ↦ (gammaBound d)⁻¹ • γ i := funext fun i ↦
    autC_eq_inv_gammaBound_smul hd γ i
  rw [hfun]
  exact chMinimal_smul hm (inv_pos.mpr (gammaBound_pos hd)) γ

/-- Squared norm identity relating `chMinimal (autC d γ)` to `chMinimal γ`. -/
theorem norm_sq_chMinimal_autC {n m : ℕ} (hm : 0 < m) {d : ℝ} (hd : 2 < d)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) :
    ‖chMinimal (autC d γ)‖ ^ 2 = ((d - 2) / (4 * (d - 1))) * ‖chMinimal γ‖ ^ 2 := by
  rw [chMinimal_autC hm hd γ, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (gammaBound_pos hd)).le,
    mul_pow, inv_pow, gammaBound_sq hd]
  have hd1 : d - 1 ≠ 0 := by linarith
  have hd2 : d - 2 ≠ 0 := by linarith
  field_simp [hd1, hd2]

end ConvexHullWeights

section StepOneLowerBound

private lemma continuousOn_inner_x {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (v : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun s ↦ ⟪v, x s⟫) (Ici t₀) :=
  (continuous_const.inner continuous_id).comp_continuousOn hsol.continuousOn_x

private lemma hasDerivWithinAt_inner_x {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (v : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (fun s ↦ ⟪v, x s⟫)
      (-(∑ i : Fin m, (y t i) ^ 2) * ⟪v, x t⟫ +
        ∑ i : Fin m, (y t i) ^ 2 * ⟪v, c i⟫ -
        ∑ r : Fin p, (w t r) ^ 2 * ⟪v, l r⟫) (Ici t₀) t := by
  have hd := (innerSL ℝ v).hasFDerivAt.comp_hasDerivWithinAt t (hsol.hasDerivWithinAt_x ht)
  refine hd.congr_deriv ?_
  change ⟪v, -(∑ i : Fin m, (y t i) ^ 2) • x t + ∑ i : Fin m, (y t i) ^ 2 • c i -
      ∑ r : Fin p, (w t r) ^ 2 • l r⟫ = _
  rw [inner_sub_right, inner_add_right, real_inner_smul_right, inner_sum, inner_sum]
  simp only [real_inner_smul_right]

private lemma inner_chMinimal_deriv_ge {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    (hm : 0 < m) (hl : ∀ r : Fin p, ⟪chMinimal c, l r⟫ ≤ 0)
    (x_t : EuclideanSpace ℝ (Fin n)) (w_t : Fin p → ℝ) (y_t : Fin m → ℝ) :
    (-⟪chMinimal c, x_t⟫ + ‖chMinimal c‖ ^ 2) * (∑ i : Fin m, (y_t i) ^ 2) ≤
      -(∑ i : Fin m, (y_t i) ^ 2) * ⟪chMinimal c, x_t⟫ +
        ∑ i : Fin m, (y_t i) ^ 2 * ⟪chMinimal c, c i⟫ -
        ∑ r : Fin p, (w_t r) ^ 2 * ⟪chMinimal c, l r⟫ := by
  have hc_ge : ‖chMinimal c‖ ^ 2 * (∑ i : Fin m, (y_t i) ^ 2) ≤
      ∑ i : Fin m, (y_t i) ^ 2 * ⟪chMinimal c, c i⟫ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hci : ‖chMinimal c‖ ^ 2 ≤ ⟪chMinimal c, c i⟫ := by
      rw [real_inner_comm]
      exact norm_sq_chMinimal_le_inner hm c
        (subset_convexHull ℝ (Set.range c) (Set.mem_range_self i))
    rw [mul_comm (‖chMinimal c‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left hci (sq_nonneg _)
  have hl_le : ∑ r : Fin p, (w_t r) ^ 2 * ⟪chMinimal c, l r⟫ ≤ 0 :=
    Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hl r)
  linarith

/-- Pointwise integrating-factor lower bound on `⟪chMinimal c, x t⟫` for antialigned axion
couplings. -/
theorem antialignment_inner_chMinimal_ge {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hm : 0 < m) (hsol : IsRescaledSol c l t₀ x w y)
    (hl : ∀ r : Fin p, ⟪chMinimal c, l r⟫ ≤ 0)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    ‖chMinimal c‖ ^ 2 + (⟪chMinimal c, x t₀⟫ - ‖chMinimal c‖ ^ 2) *
      Real.exp (-∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2) ≤ ⟪chMinimal c, x t⟫ :=
  le_of_hasDerivWithinAt_ge_sub_mul (continuousOn_inner_x hsol (chMinimal c))
    hsol.continuousOn_ySq (fun _ hs ↦ hasDerivWithinAt_inner_x hsol (chMinimal c) hs)
    (fun s _ ↦ inner_chMinimal_deriv_ge hm hl (x s) (w s) (y s)) ht

/-- Asymptotic `liminf` lower bounds `‖chMinimal c‖^2 ≤ liminf ⟪chMinimal c, x t⟫` and
`‖chMinimal c‖ ≤ liminf ‖x t‖` when `∫_{t₀}^t y^2 → +∞`. -/
theorem liminf_norm_x_ge_of_antialignment {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hm : 0 < m) (hsol : IsRescaledSol c l t₀ x w y)
    (hl : ∀ r : Fin p, ⟪chMinimal c, l r⟫ ≤ 0)
    (hdiv : Tendsto (fun t ↦ ∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2) atTop atTop) :
    ‖chMinimal c‖ ^ 2 ≤ liminf (fun t ↦ ⟪chMinimal c, x t⟫) atTop ∧
      ‖chMinimal c‖ ≤ liminf (fun t ↦ ‖x t‖) atTop := by
  have hinner_bd : ∀ t ∈ Ici t₀, ⟪chMinimal c, x t⟫ ≤ ‖chMinimal c‖ := fun t ht ↦
    (real_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hsol.norm_x_le_one ht))
  have hlim_inner : ‖chMinimal c‖ ^ 2 ≤ liminf (fun t ↦ ⟪chMinimal c, x t⟫) atTop :=
    le_liminf_of_hasDerivWithinAt_ge_sub_mul (continuousOn_inner_x hsol (chMinimal c))
      hsol.continuousOn_ySq (fun _ hs ↦ hasDerivWithinAt_inner_x hsol (chMinimal c) hs)
      (fun s _ ↦ inner_chMinimal_deriv_ge hm hl (x s) (w s) (y s)) hdiv hinner_bd
  refine ⟨hlim_inner, ?_⟩
  have hcob_norm : atTop.IsCoboundedUnder (· ≥ ·) (fun t ↦ ‖x t‖) :=
    IsBoundedUnder.isCoboundedUnder_ge
      ⟨1, eventually_ge_atTop t₀ |>.mono fun t ht ↦ hsol.norm_x_le_one ht⟩
  rcases (norm_nonneg (chMinimal c)).eq_or_lt with hzero | _
  · rw [← hzero]
    exact le_liminf_of_le hcob_norm (Eventually.of_forall fun t ↦ norm_nonneg (x t))
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    have hexp : Tendsto (fun t ↦ Real.exp (-∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hdiv)
    have hlim_lb : Tendsto (fun t ↦ ‖chMinimal c‖ ^ 2 +
        (⟪chMinimal c, x t₀⟫ - ‖chMinimal c‖ ^ 2) *
          Real.exp (-∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2)) atTop (𝓝 (‖chMinimal c‖ ^ 2)) := by
      simpa only [mul_zero, add_zero] using
        tendsto_const_nhds.add (hexp.const_mul (⟪chMinimal c, x t₀⟫ - ‖chMinimal c‖ ^ 2))
    have hlt_sq : b * ‖chMinimal c‖ < ‖chMinimal c‖ ^ 2 := by nlinarith
    have hev : ∀ᶠ t in atTop, b * ‖chMinimal c‖ < ⟪chMinimal c, x t⟫ := by
      filter_upwards [eventually_ge_atTop t₀, hlim_lb.eventually (Ioi_mem_nhds hlt_sq)]
        with t ht hlt
      exact hlt.trans_le (antialignment_inner_chMinimal_ge hm hsol hl ht)
    refine le_liminf_of_le hcob_norm ?_
    filter_upwards [hev] with t ht
    have hcs : b * ‖chMinimal c‖ < ‖chMinimal c‖ * ‖x t‖ :=
      ht.trans_le (real_inner_le_norm (chMinimal c) (x t))
    nlinarith

end StepOneLowerBound

section RescaledAntialignment

private lemma integrableOn_norm_sq_sub_of_bdd {n : ℕ} {t₀ M : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx_cont : ContinuousOn x (Ici t₀))
    (cInf : EuclideanSpace ℝ (Fin n))
    (hbdd : ∀ t ∈ Ici t₀, ∫ s in t₀..t, ‖x s - cInf‖ ^ 2 ≤ M) :
    IntegrableOn (fun s ↦ ‖x s - cInf‖ ^ 2) (Ici t₀) volume := by
  let u : ℝ → ℝ := fun s ↦ ‖x s - cInf‖ ^ 2
  have hu_cont : ContinuousOn u (Ici t₀) := (hx_cont.sub continuousOn_const).norm.pow 2
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded M t₀ (fun T ↦ ?_)
    (tendsto_atTop_mono (fun T ↦ le_max_right t₀ T) tendsto_id) ?_
  · rcases le_total t₀ T with hT | hT
    · rw [max_eq_right hT]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
        ((hu_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT)
    · rw [max_eq_left hT]; simp
  · filter_upwards [eventually_ge_atTop t₀] with T hT
    rw [max_eq_right hT]
    have hcongr : ∫ s in t₀..T, ‖u s‖ = ∫ s in t₀..T, u s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hT] at hs
        exact Real.norm_of_nonneg (sq_nonneg _)
    rw [hcongr]
    exact hbdd T hT

private lemma antialignment_step2_integral_le {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hm : 0 < m) (hsol : IsRescaledSol c l t₀ x w y)
    (hy0 : ∀ i : Fin m, ⟪c i, chMinimal c⟫ = ‖chMinimal c‖ ^ 2 → 0 < y t₀ i) :
    ∃ ω : ℝ, 0 ≤ ω ∧ ∀ t ∈ Ici t₀,
      ∫ s in t₀..t, (‖x s‖ ^ 2 + ∑ r : Fin p, (w s r) ^ 2 - ⟪chMinimal c, x s⟫) ≤ ω := by
  obtain ⟨σ, hσ0, hσ1, hσc, hσ_face⟩ := exists_weights_chMinimal hm c
  let I : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < σ i
  have hσ_eq0 : ∀ i ∉ I, σ i = 0 := fun i hi ↦ le_antisymm (by simpa [I] using hi) (hσ0 i)
  have hsumI1 : ∑ i ∈ I, σ i = 1 := by
    rw [← hσ1, Finset.sum_subset (Finset.filter_subset _ _)]
    exact fun i _ hi ↦ hσ_eq0 i hi
  have hsumIc : ∑ i ∈ I, σ i • c i = chMinimal c := by
    rw [← hσc, Finset.sum_subset (Finset.filter_subset _ _)]
    exact fun i _ hi ↦ by rw [hσ_eq0 i hi, zero_smul]
  have hy0_I : ∀ i ∈ I, 0 < y t₀ i := fun i hi ↦ hy0 i (hσ_face i (Finset.mem_filter.mp hi).2)
  let ω : ℝ := ∑ i ∈ I, σ i * (-Real.log (y t₀ i))
  have hω_nn : 0 ≤ ω := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hσ0 i) <|
    neg_nonneg.mpr <| Real.log_nonpos (hy0_I i hi).le <|
      (abs_le.mp ((norm_le_one_of_xiAut_add_sq_eq_one (hsol.sphere self_mem_Ici)).2.2.1 i)).2
  refine ⟨ω, hω_nn, fun t ht ↦ ?_⟩
  have hlog_le : ∑ i ∈ I, σ i * Real.log (y t i / y t₀ i) ≤ ω := by
    refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hσ0 i)
    have hpos0 : 0 < y t₀ i := hy0_I i hi
    have hpost : 0 < y t i := y_pos_of_init_pos hsol hpos0 ht
    have hle1 : y t i ≤ 1 :=
      (abs_le.mp ((norm_le_one_of_xiAut_add_sq_eq_one (hsol.sphere ht)).2.2.1 i)).2
    have hdiv_le : y t i / y t₀ i ≤ (y t₀ i)⁻¹ := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right hle1 (inv_pos.mpr hpos0).le).trans_eq (one_mul _)
    exact (Real.log_le_log (div_pos hpost hpos0) hdiv_le).trans_eq (Real.log_inv _)
  have hxInt : IntervalIntegrable x volume t₀ t :=
    (hsol.continuousOn_x.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hyInt : IntervalIntegrable (fun s ↦ ∑ j : Fin m, (y s j) ^ 2) volume t₀ t :=
    (hsol.continuousOn_ySq.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have h1Int : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume t₀ t := intervalIntegrable_const
  have hcInt : IntervalIntegrable (fun s ↦ ⟪chMinimal c, x s⟫) volume t₀ t :=
    ((continuousOn_inner_x hsol (chMinimal c)).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      ht
  have hinner_int : ∫ s in t₀..t, ⟪chMinimal c, x s⟫ = ⟪chMinimal c, ∫ s in t₀..t, x s⟫ :=
    (innerSL ℝ (chMinimal c)).intervalIntegral_comp_comm hxInt
  have hsum_log : ∑ i ∈ I, σ i * Real.log (y t i / y t₀ i) =
      -(∫ s in t₀..t, ∑ j : Fin m, (y s j) ^ 2) - ⟪chMinimal c, ∫ s in t₀..t, x s⟫ +
        (t - t₀) := by
    calc ∑ i ∈ I, σ i * Real.log (y t i / y t₀ i)
      _ = ∑ i ∈ I, σ i * (-(∫ s in t₀..t, ∑ j : Fin m, (y s j) ^ 2) -
            ⟪c i, ∫ s in t₀..t, x s⟫ + (t - t₀)) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [log_y_div_init hsol (hy0_I i hi) ht]
      _ = ∑ i ∈ I, (σ i * (-(∫ s in t₀..t, ∑ j : Fin m, (y s j) ^ 2) + (t - t₀)) -
            ⟪σ i • c i, ∫ s in t₀..t, x s⟫) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]; ring
      _ = (∑ i ∈ I, σ i) * (-(∫ s in t₀..t, ∑ j : Fin m, (y s j) ^ 2) + (t - t₀)) -
            ⟪∑ i ∈ I, σ i • c i, ∫ s in t₀..t, x s⟫ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_inner]
      _ = -(∫ s in t₀..t, ∑ j : Fin m, (y s j) ^ 2) - ⟪chMinimal c, ∫ s in t₀..t, x s⟫ +
            (t - t₀) := by
          rw [hsumI1, hsumIc, one_mul]; ring
  have hint_eq : ∫ s in t₀..t, (‖x s‖ ^ 2 + ∑ r : Fin p, (w s r) ^ 2 - ⟪chMinimal c, x s⟫) =
      -(∫ s in t₀..t, ∑ j : Fin m, (y s j) ^ 2) - ⟪chMinimal c, ∫ s in t₀..t, x s⟫ +
        (t - t₀) := by
    have hcongr : ∫ s in t₀..t, (‖x s‖ ^ 2 + ∑ r : Fin p, (w s r) ^ 2 - ⟪chMinimal c, x s⟫) =
        ∫ s in t₀..t, ((1 - ∑ j : Fin m, (y s j) ^ 2) - ⟪chMinimal c, x s⟫) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      have hsph := hsol.sphere hs.1
      rw [xiAut_def] at hsph
      linarith
    rw [hcongr, intervalIntegral.integral_sub (h1Int.sub hyInt) hcInt,
      intervalIntegral.integral_sub h1Int hyInt, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, hinner_int]
    ring
  linarith

private lemma antialignment_step3_ySq_lower {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ ω : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y)
    (hstep2 : ∀ t ∈ Ici t₀,
      ∫ s in t₀..t, (‖x s‖ ^ 2 + ∑ r : Fin p, (w s r) ^ 2 - ⟪chMinimal c, x s⟫) ≤ ω)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    (1 - ‖chMinimal c‖ ^ 2) * (t - t₀) - 2 * ω ≤
      ∫ s in t₀..t, ∑ j : Fin m, (y s j) ^ 2 := by
  have h1Int : IntervalIntegrable (fun _ : ℝ ↦ 1 - ‖chMinimal c‖ ^ 2) volume t₀ t :=
    intervalIntegrable_const
  have hyInt : IntervalIntegrable (fun s ↦ ∑ j : Fin m, (y s j) ^ 2) volume t₀ t :=
    (hsol.continuousOn_ySq.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hlhsInt : IntervalIntegrable
      (fun s ↦ (1 / 2 : ℝ) * ((1 - ‖chMinimal c‖ ^ 2) - ∑ j : Fin m, (y s j) ^ 2))
      volume t₀ t :=
    (h1Int.sub hyInt).const_mul _
  have hrhsInt : IntervalIntegrable
      (fun s ↦ ‖x s‖ ^ 2 + ∑ r : Fin p, (w s r) ^ 2 - ⟪chMinimal c, x s⟫) volume t₀ t :=
    ((((hsol.continuousOn_x.norm.pow 2).add hsol.continuousOn_wSq).sub
      (continuousOn_inner_x hsol (chMinimal c))).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hmono : ∫ s in t₀..t, (1 / 2 : ℝ) * ((1 - ‖chMinimal c‖ ^ 2) - ∑ j : Fin m, (y s j) ^ 2) ≤
      ∫ s in t₀..t, (‖x s‖ ^ 2 + ∑ r : Fin p, (w s r) ^ 2 - ⟪chMinimal c, x s⟫) := by
    refine intervalIntegral.integral_mono_on ht hlhsInt hrhsInt fun s hs ↦ ?_
    have hsph := hsol.sphere hs.1
    rw [xiAut_def] at hsph
    have hsq_nn : 0 ≤ ‖x s - chMinimal c‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq_nn
    have hcomm : ⟪x s, chMinimal c⟫ = ⟪chMinimal c, x s⟫ := real_inner_comm _ _
    have hw_nn : 0 ≤ ∑ r : Fin p, (w s r) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hlhs_val :
      ∫ s in t₀..t, (1 / 2 : ℝ) * ((1 - ‖chMinimal c‖ ^ 2) - ∑ j : Fin m, (y s j) ^ 2) =
      (1 / 2 : ℝ) *
        ((1 - ‖chMinimal c‖ ^ 2) * (t - t₀) - ∫ s in t₀..t, ∑ j : Fin m, (y s j) ^ 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h1Int hyInt,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - t₀)]
  linarith [hstep2 t ht]

private lemma antialignment_step3_inner_gap_integral {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ ω : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hm : 0 < m) (hsol : IsRescaledSol c l t₀ x w y)
    (hc_lt : ‖chMinimal c‖ ^ 2 < 1) (hl : ∀ r : Fin p, ⟪chMinimal c, l r⟫ ≤ 0)
    (hω : 0 ≤ ω)
    (hy_lower : ∀ t ∈ Ici t₀, (1 - ‖chMinimal c‖ ^ 2) * (t - t₀) - 2 * ω ≤
      ∫ s in t₀..t, ∑ j : Fin m, (y s j) ^ 2) :
    ∃ K : ℝ, ∀ t ∈ Ici t₀, ∫ s in t₀..t, (‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x s⟫) ≤ K := by
  let δ : ℝ := (1 - ‖chMinimal c‖ ^ 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let tδ : ℝ := t₀ + 2 * ω / δ
  have ht₀_le : t₀ ≤ tδ := le_add_of_nonneg_right (div_nonneg (by linarith) hδ.le)
  have htail : ∀ s ∈ Ici tδ, δ * (s - t₀) ≤ ∫ u in t₀..s, ∑ j : Fin m, (y u j) ^ 2 := by
    intro s hs
    have hlow := hy_lower s (ht₀_le.trans hs)
    have hstδ : t₀ + 2 * ω / δ ≤ s := hs
    have hmul : 2 * ω ≤ δ * (s - t₀) := by
      calc 2 * ω = δ * (2 * ω / δ) := by field_simp [hδ.ne']
        _ ≤ δ * (s - t₀) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    have hc_eq : 1 - ‖chMinimal c‖ ^ 2 = 2 * δ := by dsimp [δ]; ring
    rw [hc_eq] at hlow
    linarith
  let A₀ : ℝ := max 0 (‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x t₀⟫)
  have hA₀_nn : 0 ≤ A₀ := le_max_left _ _
  have hA₀_ge : ‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x t₀⟫ ≤ A₀ := le_max_right _ _
  have hbd_all : ∀ s ∈ Ici t₀, ‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x s⟫ ≤ A₀ := fun s hs ↦ by
    have h1 := antialignment_inner_chMinimal_ge hm hsol hl hs
    have hΦ_nn : 0 ≤ ∫ u in t₀..s, ∑ j : Fin m, (y u j) ^ 2 :=
      intervalIntegral.integral_nonneg hs fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp_le : Real.exp (-∫ u in t₀..s, ∑ j : Fin m, (y u j) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    calc ‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x s⟫
      _ ≤ (‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x t₀⟫) *
            Real.exp (-∫ u in t₀..s, ∑ j : Fin m, (y u j) ^ 2) := by linarith
      _ ≤ A₀ * Real.exp (-∫ u in t₀..s, ∑ j : Fin m, (y u j) ^ 2) :=
          mul_le_mul_of_nonneg_right hA₀_ge (Real.exp_pos _).le
      _ ≤ A₀ * 1 := mul_le_mul_of_nonneg_left hexp_le hA₀_nn
      _ = A₀ := mul_one _
  have hbd_tail : ∀ s ∈ Ici tδ,
      ‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x s⟫ ≤ A₀ * Real.exp (-δ * (s - t₀)) := fun s hs ↦ by
    have h1 := antialignment_inner_chMinimal_ge hm hsol hl (ht₀_le.trans hs)
    have hexp_le : Real.exp (-∫ u in t₀..s, ∑ j : Fin m, (y u j) ^ 2) ≤
        Real.exp (-δ * (s - t₀)) :=
      Real.exp_le_exp.mpr (by linarith [htail s hs])
    calc ‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x s⟫
      _ ≤ (‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x t₀⟫) *
            Real.exp (-∫ u in t₀..s, ∑ j : Fin m, (y u j) ^ 2) := by linarith
      _ ≤ A₀ * Real.exp (-∫ u in t₀..s, ∑ j : Fin m, (y u j) ^ 2) :=
          mul_le_mul_of_nonneg_right hA₀_ge (Real.exp_pos _).le
      _ ≤ A₀ * Real.exp (-δ * (s - t₀)) := mul_le_mul_of_nonneg_left hexp_le hA₀_nn
  refine ⟨A₀ * (tδ - t₀) + A₀ / δ, fun t ht ↦ ?_⟩
  have hgap_cont : ContinuousOn (fun s ↦ ‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x s⟫) (Ici t₀) :=
    continuousOn_const.sub (continuousOn_inner_x hsol (chMinimal c))
  have hgap_int : ∀ a b : ℝ, t₀ ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ ‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x s⟫) volume a b :=
    fun a b ha hab ↦
      (hgap_cont.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr ha))).intervalIntegrable_of_Icc hab
  rcases le_total t tδ with hle | hge
  · have hmono : ∫ s in t₀..t, (‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x s⟫) ≤ ∫ _ in t₀..t, A₀ :=
      intervalIntegral.integral_mono_on ht (hgap_int t₀ t le_rfl ht) intervalIntegrable_const
        fun s hs ↦ hbd_all s hs.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hle1 : (t - t₀) * A₀ ≤ A₀ * (tδ - t₀) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hA₀_nn
    linarith [div_nonneg hA₀_nn hδ.le]
  · have hsplit : ∫ s in t₀..t, (‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x s⟫) =
        (∫ s in t₀..tδ, (‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x s⟫)) +
          (∫ s in tδ..t, (‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x s⟫)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hgap_int t₀ tδ le_rfl ht₀_le) (hgap_int tδ t ht₀_le hge)).symm
    have hpart1 : ∫ s in t₀..tδ, (‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x s⟫) ≤ A₀ * (tδ - t₀) := by
      have hmono := intervalIntegral.integral_mono_on ht₀_le (hgap_int t₀ tδ le_rfl ht₀_le)
        intervalIntegrable_const fun s hs ↦ hbd_all s hs.1
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
      exact hmono
    have hexp_int : IntervalIntegrable (fun s ↦ A₀ * Real.exp (-δ * (s - t₀))) volume tδ t :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hge
    have hpart2 : ∫ s in tδ..t, (‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x s⟫) ≤ A₀ / δ := by
      have hmono := intervalIntegral.integral_mono_on hge (hgap_int tδ t ht₀_le hge) hexp_int
        fun s hs ↦ hbd_tail s hs.1
      have hftc : ∫ s in tδ..t, A₀ * Real.exp (-δ * (s - t₀)) =
          (-A₀ / δ) * Real.exp (-δ * (t - t₀)) - (-A₀ / δ) * Real.exp (-δ * (tδ - t₀)) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s ↦ (-A₀ / δ) * Real.exp (-δ * (s - t₀))) (fun s _ ↦ ?_) hexp_int
        have h1 : HasDerivAt (fun r ↦ -δ * (r - t₀)) (-δ) s := by
          simpa only [mul_one] using ((hasDerivAt_id' s).sub_const t₀).const_mul (-δ)
        refine (h1.exp.const_mul (-A₀ / δ)).congr_deriv ?_
        field_simp [hδ.ne']
      rw [hftc] at hmono
      have hexp_tδ : Real.exp (-δ * (tδ - t₀)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hexp_t_pos : 0 < Real.exp (-δ * (t - t₀)) := Real.exp_pos _
      calc ∫ s in tδ..t, (‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x s⟫)
        _ ≤ (-A₀ / δ) * Real.exp (-δ * (t - t₀)) -
              (-A₀ / δ) * Real.exp (-δ * (tδ - t₀)) := hmono
        _ = (A₀ / δ) * Real.exp (-δ * (tδ - t₀)) -
              (A₀ / δ) * Real.exp (-δ * (t - t₀)) := by ring
        _ ≤ (A₀ / δ) * 1 - 0 :=
            sub_le_sub (mul_le_mul_of_nonneg_left hexp_tδ (div_nonneg hA₀_nn hδ.le))
              (mul_nonneg (div_nonneg hA₀_nn hδ.le) hexp_t_pos.le)
        _ = A₀ / δ := by ring
    linarith

/-- **Rescaled antialignment convergence theorem**: if `0 < m`, `‖chMinimal c‖^2 < 1`, all
axion couplings satisfy `⟪chMinimal c, l r⟫ ≤ 0`, and all potentials on the minimal-distance
hyperplane satisfy `0 < y t₀ i`, then `x(t) → chMinimal c` as `t → +∞`. -/
theorem tendsto_x_chMinimal {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hm : 0 < m) (hsol : IsRescaledSol c l t₀ x w y)
    (hc_lt : ‖chMinimal c‖ ^ 2 < 1)
    (hl : ∀ r : Fin p, ⟪chMinimal c, l r⟫ ≤ 0)
    (hy0 : ∀ i : Fin m, ⟪c i, chMinimal c⟫ = ‖chMinimal c‖ ^ 2 → 0 < y t₀ i) :
    Tendsto x atTop (𝓝 (chMinimal c)) := by
  obtain ⟨ω, hω, hstep2⟩ := antialignment_step2_integral_le hm hsol hy0
  have hy_lower : ∀ t ∈ Ici t₀, (1 - ‖chMinimal c‖ ^ 2) * (t - t₀) - 2 * ω ≤
      ∫ s in t₀..t, ∑ j : Fin m, (y s j) ^ 2 :=
    fun t ht ↦ antialignment_step3_ySq_lower hsol hstep2 ht
  obtain ⟨K, hK⟩ := antialignment_step3_inner_gap_integral hm hsol hc_lt hl hω hy_lower
  have hnorm_sq_bdd : ∀ t ∈ Ici t₀, ∫ s in t₀..t, ‖x s - chMinimal c‖ ^ 2 ≤ ω + K := by
    intro t ht
    have hi1 : IntervalIntegrable
        (fun s ↦ ‖x s‖ ^ 2 + ∑ r : Fin p, (w s r) ^ 2 - ⟪chMinimal c, x s⟫) volume t₀ t :=
      ((((hsol.continuousOn_x.norm.pow 2).add hsol.continuousOn_wSq).sub
        (continuousOn_inner_x hsol (chMinimal c))).mono
        Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hi2 : IntervalIntegrable (fun s ↦ ‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x s⟫) volume t₀ t :=
      ((continuousOn_const.sub (continuousOn_inner_x hsol (chMinimal c))).mono
        Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hi_lhs : IntervalIntegrable (fun s ↦ ‖x s - chMinimal c‖ ^ 2) volume t₀ t :=
      (((hsol.continuousOn_x.sub continuousOn_const).norm.pow 2).mono
        Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hmono : ∫ s in t₀..t, ‖x s - chMinimal c‖ ^ 2 ≤
        ∫ s in t₀..t, ((‖x s‖ ^ 2 + ∑ r : Fin p, (w s r) ^ 2 - ⟪chMinimal c, x s⟫) +
          (‖chMinimal c‖ ^ 2 - ⟪chMinimal c, x s⟫)) := by
      refine intervalIntegral.integral_mono_on ht hi_lhs (hi1.add hi2) fun s _ ↦ ?_
      rw [norm_sub_sq_real]
      have hcomm : ⟪x s, chMinimal c⟫ = ⟪chMinimal c, x s⟫ := real_inner_comm _ _
      have hw_nn : 0 ≤ ∑ r : Fin p, (w s r) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    rw [intervalIntegral.integral_add hi1 hi2] at hmono
    linarith [hstep2 t ht, hK t ht]
  let u : ℝ → ℝ := fun s ↦ ‖x s - chMinimal c‖ ^ 2
  have hu_cont : ContinuousOn u (Ici t₀) :=
    (hsol.continuousOn_x.sub continuousOn_const).norm.pow 2
  have hu_int : IntegrableOn u (Ici t₀) volume :=
    integrableOn_norm_sq_sub_of_bdd hsol.continuousOn_x (chMinimal c) hnorm_sq_bdd
  let x' : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    -(∑ i : Fin m, (y s i) ^ 2) • x s + ∑ i : Fin m, (y s i) ^ 2 • c i -
      ∑ r : Fin p, (w s r) ^ 2 • l r
  let u' : ℝ → ℝ := fun s ↦ 2 * ⟪x s - chMinimal c, x' s⟫
  have hu_deriv : ∀ t > t₀, HasDerivWithinAt u (0 + u' t) (Ioi t) t := fun t ht ↦ by
    rw [zero_add]
    have hdiff : HasDerivWithinAt (fun s ↦ x s - chMinimal c) (x' t) (Ici t₀) t :=
      (hsol.hasDerivWithinAt_x ht.le).sub_const (chMinimal c)
    have hsq : HasDerivWithinAt u
        (⟪x t - chMinimal c, x' t⟫ + ⟪x' t, x t - chMinimal c⟫) (Ici t₀) t := by
      simpa only [u, real_inner_self_eq_norm_sq] using HasDerivWithinAt.inner ℝ hdiff hdiff
    refine (hsq.congr_deriv ?_).mono fun s (hs : t < s) ↦ ht.le.trans hs.le
    dsimp only [u']
    rw [real_inner_comm (x' t) (x t - chMinimal c)]
    ring
  have hx'_cont : ContinuousOn x' (Ici t₀) :=
    ((hsol.continuousOn_ySq.neg.smul hsol.continuousOn_x).add
      (continuousOn_finsetSum Finset.univ fun i _ ↦
        ((hsol.continuousOn_y i).pow 2).smul continuousOn_const)).sub
      (continuousOn_finsetSum Finset.univ fun r _ ↦
        ((hsol.continuousOn_w r).pow 2).smul continuousOn_const)
  have hν_meas : AEStronglyMeasurable u' (volume.restrict (Ici t₀)) :=
    (continuousOn_const.mul ((hsol.continuousOn_x.sub continuousOn_const).inner
      hx'_cont)).aestronglyMeasurable measurableSet_Ici
  let B : ℝ := 2 * (1 + ‖chMinimal c‖) * (1 + ∑ i : Fin m, ‖c i‖ + ∑ r : Fin p, ‖l r‖)
  have hν_bd : ∀ᵐ t ∂(volume.restrict (Ici t₀)), ‖u' t‖ ≤ B := by
    refine (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦ ?_)
    have h1 := norm_le_one_of_xiAut_add_sq_eq_one (hsol.sphere ht)
    have hsub_le : ‖x t - chMinimal c‖ ≤ 1 + ‖chMinimal c‖ := by
      linarith [norm_sub_le (x t) (chMinimal c), h1.1]
    have hySq_le : ∑ i : Fin m, (y t i) ^ 2 ≤ 1 := (hsol.ySq_nonneg_le_one ht).2
    have hySq_nn : 0 ≤ ∑ i : Fin m, (y t i) ^ 2 := (hsol.ySq_nonneg_le_one ht).1
    have hx'_le : ‖x' t‖ ≤ 1 + ∑ i : Fin m, ‖c i‖ + ∑ r : Fin p, ‖l r‖ := by
      have hterm1 : ‖-(∑ i : Fin m, (y t i) ^ 2) • x t‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hySq_nn]
        calc (∑ i : Fin m, (y t i) ^ 2) * ‖x t‖
          _ ≤ 1 * 1 := mul_le_mul hySq_le h1.1 (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hterm2 : ‖∑ i : Fin m, (y t i) ^ 2 • c i‖ ≤ ∑ i : Fin m, ‖c i‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        have hyi_sq : (y t i) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (h1.2.2.1 i)]
        exact mul_le_of_le_one_left (norm_nonneg _) hyi_sq
      have hterm3 : ‖∑ r : Fin p, (w t r) ^ 2 • l r‖ ≤ ∑ r : Fin p, ‖l r‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        have hwr_sq : (w t r) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (h1.2.1 r)]
        exact mul_le_of_le_one_left (norm_nonneg _) hwr_sq
      have htri1 := norm_sub_le (-(∑ i : Fin m, (y t i) ^ 2) • x t +
        ∑ i : Fin m, (y t i) ^ 2 • c i) (∑ r : Fin p, (w t r) ^ 2 • l r)
      have htri2 := norm_add_le (-(∑ i : Fin m, (y t i) ^ 2) • x t)
        (∑ i : Fin m, (y t i) ^ 2 • c i)
      linarith
    have hcs : |⟪x t - chMinimal c, x' t⟫| ≤
        (1 + ‖chMinimal c‖) * (1 + ∑ i : Fin m, ‖c i‖ + ∑ r : Fin p, ‖l r‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hsub_le hx'_le (norm_nonneg _) (by positivity))
    dsimp only [u', B]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hcs]
  have hu_lim : Tendsto u atTop (𝓝 0) :=
    (ODE.tendsto_zero_of_integrableOn_of_hasDerivWithinAt_add hu_int hu_cont hu_deriv
      integrableOn_zero (memLp_top_of_bound hν_meas B hν_bd)).2
  have hnorm_lim : Tendsto (fun t ↦ ‖x t - chMinimal c‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (u t)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hu_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg (x t - chMinimal c))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

/-- **Axion decoupling under strict antialignment**: when `‖chMinimal c‖^2 < 1`,
`⟪chMinimal c, l r'⟫ ≤ 0` for all `r'`, `0 < y t₀ i` on the minimal face, and
`⟪chMinimal c, l r⟫ < 0`, the rescaled axion coordinate satisfies `w t r → 0` as `t → +∞`. -/
theorem tendsto_w_zero_of_antialignment {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hm : 0 < m) (hsol : IsRescaledSol c l t₀ x w y)
    (hc_lt : ‖chMinimal c‖ ^ 2 < 1)
    (hl : ∀ r' : Fin p, ⟪chMinimal c, l r'⟫ ≤ 0)
    (hy0 : ∀ i : Fin m, ⟪c i, chMinimal c⟫ = ‖chMinimal c‖ ^ 2 → 0 < y t₀ i)
    {r : Fin p} (hlr : ⟪chMinimal c, l r⟫ < 0) :
    Tendsto (fun t ↦ w t r) atTop (𝓝 0) := by
  have hx_lim := tendsto_x_chMinimal hm hsol hc_lt hl hy0
  let u : ℝ := -(⟪chMinimal c, l r⟫ / 2)
  have hu : 0 < u := by dsimp [u]; linarith
  have hinner_lim : Tendsto (fun t ↦ ⟪l r, x t⟫) atTop (𝓝 ⟪l r, chMinimal c⟫) :=
    (continuous_const.inner continuous_id).tendsto (chMinimal c) |>.comp hx_lim
  have hlim_neg : ⟪l r, chMinimal c⟫ = -2 * u := by rw [real_inner_comm]; dsimp [u]; ring
  have hev : ∀ᶠ t in atTop, ⟪l r, x t⟫ ≤ -u :=
    hinner_lim.eventually (Iic_mem_nhds (by rw [hlim_neg]; linarith))
  rw [eventually_atTop] at hev
  rcases hev with ⟨T₁, hT₁⟩
  let tu : ℝ := max t₀ T₁
  have htu0 : t₀ ≤ tu := le_max_left t₀ T₁
  let a : ℝ → ℝ := fun s ↦ -(∑ i : Fin m, (y s i) ^ 2) + ⟪l r, x s⟫
  have ha_cont : ContinuousOn a (Ici tu) :=
    ((hsol.continuousOn_ySq.neg).add (continuousOn_inner_x hsol (l r))).mono
      (Ici_subset_Ici.mpr htu0)
  have hwd : ∀ s ∈ Ici tu, HasDerivWithinAt (fun s' ↦ w s' r) (a s * w s r) (Ici tu) s :=
    fun s hs ↦ (hsol.hasDerivWithinAt_w (htu0.trans hs) r).mono (Ici_subset_Ici.mpr htu0)
  have hbound : ∀ t ∈ Ici tu, |w t r| ≤ |w tu r| * Real.exp (-u * (t - tu)) := by
    intro t ht
    have heq : w t r = w tu r * Real.exp (∫ s in tu..t, a s) :=
      eq_mul_exp_of_hasDerivWithinAt_Ici ha_cont hwd ht
    have ha_int : IntervalIntegrable a volume tu t :=
      (ha_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hint_le : ∫ s in tu..t, a s ≤ -u * (t - tu) := by
      have hmono : ∫ s in tu..t, a s ≤ ∫ _ in tu..t, (-u) := by
        refine intervalIntegral.integral_mono_on ht ha_int intervalIntegrable_const fun s hs ↦ ?_
        have hys : 0 ≤ ∑ i : Fin m, (y s i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hls : ⟪l r, x s⟫ ≤ -u := hT₁ s ((le_max_right t₀ T₁).trans hs.1)
        dsimp [a]; linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) (abs_nonneg _)
  have hlim_bd : Tendsto (fun t ↦ |w tu r| * Real.exp (-u * (t - tu))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t ↦ Real.exp (-u * (t - tu))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_atTop_add_const_right atTop (-tu) tendsto_id).const_mul_atTop_of_neg
          (by linarith))
    simpa only [mul_zero] using hexp.const_mul |w tu r|
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_bd
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_ge_atTop tu |>.mono fun t ht ↦ by simpa only [Real.norm_eq_abs] using hbound t ht)

/-- **Rescaled kinetic-fraction convergence under strict antialignment**: when
`‖chMinimal c‖^2 < 1`, `⟪chMinimal c, l r⟫ < 0` for all `r`, and `0 < y t₀ i` on the minimal face,
`xiAut (x t) (w t)` converges to `‖chMinimal c‖^2` as `t → +∞`. -/
theorem tendsto_xiAut_chMinimal_of_antialignment {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hm : 0 < m) (hsol : IsRescaledSol c l t₀ x w y)
    (hc_lt : ‖chMinimal c‖ ^ 2 < 1)
    (hl : ∀ r : Fin p, ⟪chMinimal c, l r⟫ < 0)
    (hy0 : ∀ i : Fin m, ⟪c i, chMinimal c⟫ = ‖chMinimal c‖ ^ 2 → 0 < y t₀ i) :
    Tendsto (fun t ↦ xiAut (x t) (w t)) atTop (𝓝 (‖chMinimal c‖ ^ 2)) := by
  have hx_sq : Tendsto (fun t ↦ ‖x t‖ ^ 2) atTop (𝓝 (‖chMinimal c‖ ^ 2)) :=
    ((tendsto_x_chMinimal hm hsol hc_lt (fun r ↦ (hl r).le) hy0).norm).pow 2
  have hw_sq : Tendsto (fun t ↦ ∑ r : Fin p, (w t r) ^ 2) atTop (𝓝 0) := by
    have h0 : ∑ _r : Fin p, (0 : ℝ) ^ 2 = 0 := by simp
    rw [← h0]
    exact tendsto_finsetSum Finset.univ fun r _ ↦
      (tendsto_w_zero_of_antialignment hm hsol hc_lt (fun r' ↦ (hl r').le) hy0 (hl r)).pow 2
  simpa only [xiAut_def, add_zero] using hx_sq.add hw_sq

/-- **Steep-potential kination convergence under antialignment**: when `1 ≤ ‖chMinimal c‖^2` and
`⟪chMinimal c, l r⟫ ≤ 0` for all `r`, `xiAut (x t) (w t) → 1` as `t → +∞` (with no positivity
assumption on `y t₀` and no strictness assumption on `⟪chMinimal c, l r⟫`). -/
theorem tendsto_xiAut_one_of_antialignment_large {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hm : 0 < m) (hsol : IsRescaledSol c l t₀ x w y)
    (hc_ge : 1 ≤ ‖chMinimal c‖ ^ 2)
    (hl : ∀ r : Fin p, ⟪chMinimal c, l r⟫ ≤ 0) :
    Tendsto (fun t ↦ xiAut (x t) (w t)) atTop (𝓝 1) := by
  let Φ : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2
  by_cases hbdd : ∃ M : ℝ, ∀ t ∈ Ici t₀, Φ t ≤ M
  · obtain ⟨M, hM⟩ := hbdd
    exact tendsto_xiAut_one_of_bddAbove_integral hsol hM
  · have hdiv : Tendsto Φ atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      push Not at hbdd
      obtain ⟨T, hT0, hTM⟩ := hbdd M
      refine ⟨T, fun t ht ↦ ?_⟩
      have hi1 : IntervalIntegrable (fun s ↦ ∑ i : Fin m, (y s i) ^ 2) volume t₀ T :=
        (hsol.continuousOn_ySq.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT0
      have hi2 : IntervalIntegrable (fun s ↦ ∑ i : Fin m, (y s i) ^ 2) volume T t :=
        ((hsol.continuousOn_ySq.mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT0))).intervalIntegrable_of_Icc ht)
      have hsplit : Φ t = Φ T + ∫ s in T..t, ∑ i : Fin m, (y s i) ^ 2 :=
        (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have hnn : 0 ≤ ∫ s in T..t, ∑ i : Fin m, (y s i) ^ 2 :=
        intervalIntegral.integral_nonneg ht fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hliminf : ‖chMinimal c‖ ≤ liminf (fun t ↦ ‖x t‖) atTop :=
      (liminf_norm_x_ge_of_antialignment hm hsol hl hdiv).2
    have hc1 : 1 ≤ ‖chMinimal c‖ := by nlinarith [norm_nonneg (chMinimal c)]
    have h1_liminf : 1 ≤ liminf (fun t ↦ ‖x t‖) atTop := hc1.trans hliminf
    have hbd_le : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ ‖x t‖) :=
      ⟨1, eventually_map.mpr (eventually_ge_atTop t₀ |>.mono fun t ht ↦ hsol.norm_x_le_one ht)⟩
    have hbd_ge : atTop.IsBoundedUnder (· ≥ ·) (fun t ↦ ‖x t‖) :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun t ↦ norm_nonneg (x t))⟩
    have hlimsup_1 : limsup (fun t ↦ ‖x t‖) atTop ≤ 1 :=
      limsup_le_of_le hbd_ge.isCoboundedUnder_le
        (eventually_ge_atTop t₀ |>.mono fun t ht ↦ hsol.norm_x_le_one ht)
    have hnorm_lim : Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 1) :=
      tendsto_of_le_liminf_of_limsup_le h1_liminf hlimsup_1 hbd_le hbd_ge
    have hnorm_sq_lim : Tendsto (fun t ↦ ‖x t‖ ^ 2) atTop (𝓝 1) := by
      simpa only [one_pow] using hnorm_lim.pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hnorm_sq_lim tendsto_const_nhds ?_ ?_
    · filter_upwards with t
      rw [xiAut_def]
      linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin p))) fun r _ ↦
        sq_nonneg (w t r)]
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      exact (norm_le_one_of_xiAut_add_sq_eq_one (hsol.sphere ht)).2.2.2

end RescaledAntialignment

section PhysicalAntialignment

private lemma physical_to_rescaled_setup {n m p : ℕ} {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hsol : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ) :
    let f := autF d H
    let s := rescaledTime t₀ f
    0 < f t₀ ∧
      IsAutonomousSol (autC d γ) (autL d lam) t₀ (autX d κ t₀ H φ)
        (autW d κ t₀ lam H φ ζ) (autY d κ Λ γ H φ) f ∧
      IsRescaledSol (autC d γ) (autL d lam) t₀ (autX d κ t₀ H φ ∘ s)
        (autW d κ t₀ lam H φ ζ ∘ s) (autY d κ Λ γ H φ ∘ s) ∧
      (∀ i : Fin m, 0 < (autY d κ Λ γ H φ ∘ s) t₀ i) := by
  have hd : 2 < d := hsol.1
  have hκ : 0 < κ := hsol.2.1
  have hΛ : ∀ i, 0 < Λ i := hsol.2.2.1
  have hH0 : 0 < H t₀ := hsol.2.2.2.1 t₀ self_mem_Ici
  have hAut := isAutonomousSol_of_isPhysicalFLRW hsol
  have hf0 : 0 < autF d H t₀ := by rw [autF_def]; exact mul_pos (by linarith) hH0
  refine ⟨hf0, hAut, isRescaledSol_of_isAutonomousSol hAut hf0, fun i ↦ ?_⟩
  change 0 < autY d κ Λ γ H φ (rescaledTime t₀ (autF d H) t₀) i
  rw [rescaledTime_init hAut hf0]
  exact autY_pos hd hκ hΛ γ φ hH0 i

private lemma norm_sq_chMinimal_autC_lt_one {n m : ℕ} (hm : 0 < m) {d : ℝ} (hd : 2 < d)
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} (hgam : ‖chMinimal γ‖ ^ 2 < (gammaBound d) ^ 2) :
    ‖chMinimal (autC d γ)‖ ^ 2 < 1 := by
  rw [chMinimal_autC hm hd γ, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr (gammaBound_pos hd)).le, mul_pow, inv_pow, ← div_eq_inv_mul]
  exact (div_lt_one (sq_pos_of_pos (gammaBound_pos hd))).mpr hgam

private lemma inner_autC_autL_nonpos {n m p : ℕ} (hm : 0 < m) {d : ℝ} (hd : 2 < d)
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    (hl : ∀ r : Fin p, ⟪chMinimal γ, lam r⟫ ≤ 0) (r : Fin p) :
    ⟪chMinimal (autC d γ), autL d lam r⟫ ≤ 0 := by
  rw [chMinimal_autC hm hd γ, autL_eq_inv_gammaBound_smul hd lam r, real_inner_smul_left,
    real_inner_smul_right]
  have hinv : 0 < (gammaBound d)⁻¹ := inv_pos.mpr (gammaBound_pos hd)
  exact mul_nonpos_of_nonneg_of_nonpos hinv.le (mul_nonpos_of_nonneg_of_nonpos hinv.le (hl r))

private lemma inner_autC_autL_neg {n m p : ℕ} (hm : 0 < m) {d : ℝ} (hd : 2 < d)
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {r : Fin p} (hlr : ⟪chMinimal γ, lam r⟫ < 0) :
    ⟪chMinimal (autC d γ), autL d lam r⟫ < 0 := by
  rw [chMinimal_autC hm hd γ, autL_eq_inv_gammaBound_smul hd lam r, real_inner_smul_left,
    real_inner_smul_right]
  have hinv : 0 < (gammaBound d)⁻¹ := inv_pos.mpr (gammaBound_pos hd)
  exact mul_neg_of_pos_of_neg hinv (mul_neg_of_pos_of_neg hinv hlr)

/-- **Physical scalar convergence under antialignment**: in an `IsPhysicalFLRW` cosmology with
`0 < m`, `‖chMinimal γ‖^2 < (gammaBound d)^2`, and `⟪chMinimal γ, lam r⟫ ≤ 0` for all `r`, the
autonomous scalar kinetic variable converges to `chMinimal (autC d γ)`. -/
theorem tendsto_autX_chMinimal_of_isPhysicalFLRW {n m p : ℕ} {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hm : 0 < m) (hsol : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ)
    (hgam : ‖chMinimal γ‖ ^ 2 < (gammaBound d) ^ 2)
    (hl : ∀ r : Fin p, ⟪chMinimal γ, lam r⟫ ≤ 0) :
    Tendsto (autX d κ t₀ H φ) atTop (𝓝 (chMinimal (autC d γ))) := by
  obtain ⟨hf0, hAut, hRes, hy0⟩ := physical_to_rescaled_setup hsol
  exact (tendsto_comp_rescaledTime_iff hAut hf0).mpr <|
    tendsto_x_chMinimal hm hRes (norm_sq_chMinimal_autC_lt_one hm hsol.1 hgam)
      (inner_autC_autL_nonpos hm hsol.1 hl) (fun i _ ↦ hy0 i)

/-- **Physical axion decoupling under strict antialignment**: in an `IsPhysicalFLRW` cosmology
with `0 < m`, `‖chMinimal γ‖^2 < (gammaBound d)^2`, `⟪chMinimal γ, lam r'⟫ ≤ 0` for all `r'`, and
`⟪chMinimal γ, lam r⟫ < 0`, the autonomous axion kinetic coordinate `autW ... r` tends to `0`. -/
theorem tendsto_autW_zero_of_isPhysicalFLRW {n m p : ℕ} {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hm : 0 < m) (hsol : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ)
    (hgam : ‖chMinimal γ‖ ^ 2 < (gammaBound d) ^ 2)
    (hl : ∀ r' : Fin p, ⟪chMinimal γ, lam r'⟫ ≤ 0)
    {r : Fin p} (hlr : ⟪chMinimal γ, lam r⟫ < 0) :
    Tendsto (fun t ↦ autW d κ t₀ lam H φ ζ t r) atTop (𝓝 0) := by
  obtain ⟨hf0, hAut, hRes, hy0⟩ := physical_to_rescaled_setup hsol
  exact (tendsto_comp_rescaledTime_iff hAut hf0).mpr <|
    tendsto_w_zero_of_antialignment hm hRes (norm_sq_chMinimal_autC_lt_one hm hsol.1 hgam)
      (inner_autC_autL_nonpos hm hsol.1 hl) (fun i _ ↦ hy0 i) (inner_autC_autL_neg hm hsol.1 hlr)

/-- **Physical slow-roll convergence under steep antialigned potentials**: when `0 < m`,
`(gammaBound d)^2 ≤ ‖chMinimal γ‖^2`, and `⟪chMinimal γ, lam r⟫ ≤ 0` for all `r`, the slow-roll
parameter converges to `d - 1` (pure kination). -/
theorem tendsto_flrwEps_sub_one_of_antialignment_large {n m p : ℕ} {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hm : 0 < m) (hsol : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ)
    (hgam : (gammaBound d) ^ 2 ≤ ‖chMinimal γ‖ ^ 2)
    (hl : ∀ r : Fin p, ⟪chMinimal γ, lam r⟫ ≤ 0) :
    Tendsto (flrwEps t₀ H) atTop (𝓝 (d - 1)) := by
  obtain ⟨hf0, hAut, hRes, _⟩ := physical_to_rescaled_setup hsol
  have hc_ge : 1 ≤ ‖chMinimal (autC d γ)‖ ^ 2 := by
    rw [chMinimal_autC hm hsol.1 γ, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr (gammaBound_pos hsol.1)).le, mul_pow, inv_pow,
      ← div_eq_inv_mul]
    exact (one_le_div (sq_pos_of_pos (gammaBound_pos hsol.1))).mpr hgam
  have hxi : Tendsto (fun t ↦ xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t))
      atTop (𝓝 1) :=
    (tendsto_comp_rescaledTime_iff hAut hf0).mpr <|
      tendsto_xiAut_one_of_antialignment_large hm hRes hc_ge
        (inner_autC_autL_nonpos hm hsol.1 hl)
  have heps : Tendsto (fun t ↦ (d - 1) * xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t))
      atTop (𝓝 (d - 1)) := by
    simpa only [mul_one] using hxi.const_mul (d - 1)
  refine heps.congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact (flrwEps_eq_mul_xiAut hsol ht).symm

/-- **Physical slow-roll convergence under antialignment**: when `0 < m`,
`‖chMinimal γ‖^2 ≤ (gammaBound d)^2`, and `⟪chMinimal γ, lam r⟫ < 0` for all `r`, the slow-roll
parameter `flrwEps t₀ H t` converges to `((d - 2) / 4) * ‖chMinimal γ‖^2` as `t → +∞`. -/
theorem tendsto_flrwEps_antialignment {n m p : ℕ} {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hm : 0 < m) (hsol : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ)
    (hgam : ‖chMinimal γ‖ ^ 2 ≤ (gammaBound d) ^ 2)
    (hl : ∀ r : Fin p, ⟪chMinimal γ, lam r⟫ < 0) :
    Tendsto (flrwEps t₀ H) atTop (𝓝 (((d - 2) / 4) * ‖chMinimal γ‖ ^ 2)) := by
  rcases hgam.eq_or_lt with hEq | hLt
  · have hd1 : d - 1 ≠ 0 := by linarith [hsol.1]
    have hd2 : d - 2 ≠ 0 := by linarith [hsol.1]
    have hval : d - 1 = ((d - 2) / 4) * ‖chMinimal γ‖ ^ 2 := by
      rw [hEq, gammaBound_sq hsol.1]; field_simp [hd1, hd2]
    rw [← hval]
    exact tendsto_flrwEps_sub_one_of_antialignment_large hm hsol hEq.ge fun r ↦ (hl r).le
  · obtain ⟨hf0, hAut, hRes, hy0⟩ := physical_to_rescaled_setup hsol
    have hxi : Tendsto (fun t ↦ xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t))
        atTop (𝓝 (‖chMinimal (autC d γ)‖ ^ 2)) :=
      (tendsto_comp_rescaledTime_iff hAut hf0).mpr <|
        tendsto_xiAut_chMinimal_of_antialignment hm hRes
          (norm_sq_chMinimal_autC_lt_one hm hsol.1 hLt)
          (fun r ↦ inner_autC_autL_neg hm hsol.1 (hl r)) (fun i _ ↦ hy0 i)
    have hd1 : d - 1 ≠ 0 := by linarith [hsol.1]
    have hval : (d - 1) * ‖chMinimal (autC d γ)‖ ^ 2 = ((d - 2) / 4) * ‖chMinimal γ‖ ^ 2 := by
      rw [norm_sq_chMinimal_autC hm hsol.1 γ]; field_simp [hd1]
    have heps : Tendsto (fun t ↦ (d - 1) * xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t))
        atTop (𝓝 (((d - 2) / 4) * ‖chMinimal γ‖ ^ 2)) := by
      rw [← hval]; exact hxi.const_mul (d - 1)
    refine heps.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact (flrwEps_eq_mul_xiAut hsol ht).symm

end PhysicalAntialignment

section RemarkOneWitness

/-- Specialization of `tendsto_x_chMinimal` to orthogonal or absent axion couplings
(`∀ r, ⟪chMinimal c, l r⟫ = 0`, including `p = 0`), illustrating that strict inequality `< 0`
is only needed for `w r → 0` while `≤ 0` already yields scalar convergence `x → chMinimal c`. -/
theorem tendsto_x_chMinimal_of_orthogonal_axions {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hm : 0 < m) (hsol : IsRescaledSol c l t₀ x w y)
    (hc_lt : ‖chMinimal c‖ ^ 2 < 1)
    (hl : ∀ r : Fin p, ⟪chMinimal c, l r⟫ = 0)
    (hy0 : ∀ i : Fin m, ⟪c i, chMinimal c⟫ = ‖chMinimal c‖ ^ 2 → 0 < y t₀ i) :
    Tendsto x atTop (𝓝 (chMinimal c)) :=
  tendsto_x_chMinimal hm hsol hc_lt (fun r ↦ (hl r).le) hy0

private noncomputable def remark1VecField (z : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 6) :=
  let ySq := z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2
  WithLp.toLp 2 fun k : Fin 6 ↦ match k with
    | 0 => -ySq * z 0 + (1 / 2 : ℝ) * z 3 ^ 2 + (1 / 2 : ℝ) * z 4 ^ 2 + z 5 ^ 2 + z 2 ^ 2
    | 1 => -ySq * z 1 + z 3 ^ 2 - z 4 ^ 2
    | 2 => (-ySq - z 0) * z 2
    | 3 => (1 - ySq - ((1 / 2 : ℝ) * z 0 + z 1)) * z 3
    | 4 => (1 - ySq - ((1 / 2 : ℝ) * z 0 - z 1)) * z 4
    | 5 => (1 - ySq - z 0) * z 5

private lemma contDiff_remark1VecField : ContDiff ℝ 1 remark1VecField := by
  let e : (Fin 6 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 6) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)).symm
  let p : Fin 6 → EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) k).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)).toContinuousLinearMap
  have hp : ∀ k : Fin 6, ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 6) ↦ z k) := fun k ↦
    (p k).contDiff
  have hySq : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 6) ↦
      z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2) :=
    (((hp 3).pow 2).add ((hp 4).pow 2)).add ((hp 5).pow 2)
  have hcoord : ∀ k : Fin 6, ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 6) ↦
      remark1VecField z k) := fun k ↦ by
    fin_cases k
    · exact ((((hySq.neg.mul (hp 0)).add (contDiff_const.mul ((hp 3).pow 2))).add
        (contDiff_const.mul ((hp 4).pow 2))).add ((hp 5).pow 2)).add ((hp 2).pow 2)
    · exact ((hySq.neg.mul (hp 1)).add ((hp 3).pow 2)).sub ((hp 4).pow 2)
    · exact (hySq.neg.sub (hp 0)).mul (hp 2)
    · exact ((contDiff_const.sub hySq).sub
        ((contDiff_const.mul (hp 0)).add (hp 1))).mul (hp 3)
    · exact ((contDiff_const.sub hySq).sub
        ((contDiff_const.mul (hp 0)).sub (hp 1))).mul (hp 4)
    · exact ((contDiff_const.sub hySq).sub (hp 0)).mul (hp 5)
  have heq : remark1VecField = fun z ↦ e (fun k ↦ remark1VecField z k) := by ext z k; rfl
  rw [heq]
  exact e.contDiff.comp (contDiff_pi.mpr hcoord)

private lemma inner_remark1VecField (z : EuclideanSpace ℝ (Fin 6)) :
    ⟪z, remark1VecField z⟫ = -(z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2) * (‖z‖ ^ 2 - 1) := by
  rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [RCLike.inner_apply, conj_trivial, remark1VecField, PiLp.toLp_apply]
  ring

/-- **Rank-deficient antialignment witness**: for `n = 2`, `m = 3`, `p = 1`, with
`c 0 = (1/2, 1)`, `c 1 = (1/2, -1)`, `c 2 = (1, 0)` (so `(couplingMatrix c).rank < 3`) and
`l 0 = (-1, 0)`, there exists a genuine non-equilibrium global `IsRescaledSol` starting at
`x 0 = 0 ≠ chMinimal c`, `w 0 0 = 1/2 > 0`, and `y 0 i = 1/2 > 0` for all `i`, which satisfies
`x t → (1/2, 0)`, `w t 0 → 0`, and `xiAut (x t) (w t) → 1/4`. -/
theorem remark1_rank_deficient_antialignment_witness :
    let c : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / 2, 1], WithLp.toLp 2 ![1 / 2, -1], WithLp.toLp 2 ![1, 0]]
    let l : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![-1, 0]]
    (couplingMatrix c).rank < 3 ∧
      chMinimal c = WithLp.toLp 2 ![1 / 2, 0] ∧
      ‖chMinimal c‖ ^ 2 = 1 / 4 ∧
      ⟪chMinimal c, l 0⟫ = -(1 / 2) ∧
      ∃ (x : ℝ → EuclideanSpace ℝ (Fin 2)) (w : ℝ → Fin 1 → ℝ) (y : ℝ → Fin 3 → ℝ),
        IsRescaledSol c l 0 x w y ∧
        x 0 ≠ chMinimal c ∧
        0 < w 0 0 ∧
        (∀ i : Fin 3, 0 < y 0 i) ∧
        Tendsto x atTop (𝓝 (chMinimal c)) ∧
        Tendsto (fun t ↦ w t 0) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ xiAut (x t) (w t)) atTop (𝓝 (1 / 4)) := by
  intro c l
  have hrank : (couplingMatrix c).rank < 3 :=
    Nat.lt_of_le_of_lt (couplingMatrix c).rank_le_width (by decide)
  have hch_eq : chMinimal c = WithLp.toLp 2 ![1 / 2, 0] := by
    let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    have hv₀_mem : v₀ ∈ convexHull ℝ (Set.range c) := by
      refine mem_convexHull_of_exists_fintype (R := ℝ) (ι := Fin 3)
        ![1 / 2, 1 / 2, 0] c (fun i ↦ by fin_cases i <;> norm_num)
        (by simp [Fin.sum_univ_three]; norm_num) (fun i ↦ Set.mem_range_self i) ?_
      ext a; fin_cases a <;> simp [v₀, c, Fin.sum_univ_three]; norm_num
    have hvar : ‖chMinimal c‖ ^ 2 ≤ ⟪v₀, chMinimal c⟫ :=
      norm_sq_chMinimal_le_inner (by decide) c hv₀_mem
    obtain ⟨σ, hσ0, hσ1, hσc, -⟩ := exists_weights_chMinimal (by decide) c
    have hc0_ge : 1 / 2 ≤ chMinimal c 0 := by
      have h0 : chMinimal c 0 = (∑ i : Fin 3, σ i • c i) 0 := by rw [hσc]
      rw [h0, Fin.sum_univ_three]
      have h1 : σ 0 + σ 1 + σ 2 = 1 := by simpa [Fin.sum_univ_three] using hσ1
      change 1 / 2 ≤ σ 0 * (1 / 2 : ℝ) + σ 1 * (1 / 2 : ℝ) + σ 2 * 1
      linarith [hσ0 2]
    have hineq : chMinimal c 0 ^ 2 + chMinimal c 1 ^ 2 ≤ (1 / 2 : ℝ) * chMinimal c 0 := by
      have hnorm : ‖chMinimal c‖ ^ 2 = chMinimal c 0 ^ 2 + chMinimal c 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hinner : ⟪v₀, chMinimal c⟫ = (1 / 2 : ℝ) * chMinimal c 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [v₀]; ring
      linarith
    have hc0_eq : chMinimal c 0 = 1 / 2 := by
      have hprod0 : (chMinimal c 0 - 1 / 2) * chMinimal c 0 = 0 := by
        nlinarith [sq_nonneg (chMinimal c 1)]
      rcases mul_eq_zero.mp hprod0 with h0 | h0 <;> linarith
    have hc1_eq : chMinimal c 1 = 0 := by
      rw [hc0_eq] at hineq; nlinarith [sq_nonneg (chMinimal c 1)]
    ext a; fin_cases a <;> simp [hc0_eq, hc1_eq]
  have hnorm_sq : ‖chMinimal c‖ ^ 2 = 1 / 4 := by
    rw [hch_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
  have hinner_l : ⟪chMinimal c, l 0⟫ = -(1 / 2) := by
    rw [hch_eq, PiLp.inner_apply, Fin.sum_univ_two]; simp [l]
  let z₀ : EuclideanSpace ℝ (Fin 6) :=
    WithLp.toLp 2 fun k : Fin 6 ↦ if k.1 < 2 then 0 else 1 / 2
  have hz₀_norm : ‖z₀‖ = 1 := by
    have hsq : ‖z₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_six]; simp [z₀]; norm_num
    nlinarith [norm_nonneg z₀]
  have htrap : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 6)), 0 < T → γ 0 = z₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ (univ : Set (EuclideanSpace ℝ (Fin 6))) ∧
        HasDerivWithinAt γ (remark1VecField (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 := by
    intro T γ hT hγ0 hγ t ht
    let g : ℝ → ℝ := fun s ↦ ‖γ s‖ ^ 2 - 1
    let a : ℝ → ℝ := fun s ↦ (-2) * (γ s 3 ^ 2 + γ s 4 ^ 2 + γ s 5 ^ 2)
    have hcont : ∀ k : Fin 6, ContinuousOn (fun s ↦ γ s k) (Ico 0 T) := fun k s hs ↦ by
      have hp : Continuous (fun z : EuclideanSpace ℝ (Fin 6) ↦ z k) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) k).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)).toContinuousLinearMap).continuous
      exact hp.continuousAt.comp_continuousWithinAt
        (((hγ s hs).2.continuousWithinAt).mono Ico_subset_Ici_self)
    have ha_cont : ContinuousOn a (Ico 0 T) :=
      ((((hcont 3).pow 2).add ((hcont 4).pow 2)).add ((hcont 5).pow 2)).const_mul (-2)
    have hg_d : ∀ s ∈ Ico 0 T,
        HasDerivWithinAt g (a s * g s + (fun _ : ℝ ↦ (0 : ℝ)) s) (Ico 0 T) s := by
      intro s hs
      have hd : HasDerivWithinAt γ (remark1VecField (γ s)) (Ico 0 T) s :=
        (hγ s hs).2.mono Ico_subset_Ici_self
      have hi := (HasDerivWithinAt.inner ℝ hd hd).sub_const 1
      have hsq : HasDerivWithinAt g (2 * ⟪γ s, remark1VecField (γ s)⟫) (Ico 0 T) s := by
        refine (hi.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_) ?_).congr_deriv ?_
        · dsimp only [g]; rw [real_inner_self_eq_norm_sq]
        · dsimp only [g]; rw [real_inner_self_eq_norm_sq]
        · rw [real_inner_comm (remark1VecField (γ s)) (γ s), two_mul]
      refine hsq.congr_deriv ?_
      rw [inner_remark1VecField (γ s)]
      dsimp only [a, g]; ring
    have hgeq := ODE.eq_forwardIntegratingFactor_of_hasDerivWithinAt ordConnected_Ico
      (y₀ := 0) (⟨le_rfl, hT⟩ : (0 : ℝ) ∈ Ico 0 T) ha_cont
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ico 0 T))
      (by simp [g, hγ0, hz₀_norm]) hg_d t ht
    have hnorm_sq1 : ‖γ t‖ ^ 2 = 1 := by
      simpa only [g, ODE.forwardIntegratingFactor_apply, zero_mul, mul_zero,
        intervalIntegral.integral_zero, add_zero, sub_eq_zero] using hgeq
    rw [Metric.mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg (γ t)]
  obtain ⟨γ, hγ0, hγ_sol, -⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ contDiff_remark1VecField.contDiffOn (mem_univ z₀)
    (isCompact_sphere 0 1) (subset_univ _) htrap
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 fun a : Fin 2 ↦ match a with | 0 => γ t 0 | 1 => γ t 1
  let w : ℝ → Fin 1 → ℝ := fun t _ ↦ γ t 2
  let y : ℝ → Fin 3 → ℝ := fun t i ↦ match i with | 0 => γ t 3 | 1 => γ t 4 | 2 => γ t 5
  have hcoord_d : ∀ k : Fin 6, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ γ s k) (remark1VecField (γ t) k) (Ici 0) t := fun k t ht ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) k).comp
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin 6 ↦ ℝ)).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt
      t (hγ_sol t ht).2.2).hasDerivWithinAt
  have hc0 : c 0 = WithLp.toLp 2 ![1 / 2, 1] := rfl
  have hc1 : c 1 = WithLp.toLp 2 ![1 / 2, -1] := rfl
  have hc2 : c 2 = WithLp.toLp 2 ![1, 0] := rfl
  have hl0 : l 0 = WithLp.toLp 2 ![-1, 0] := rfl
  have hsol : IsRescaledSol c l 0 x w y := by
    intro t ht
    have hsph : xiAut (x t) (w t) + ∑ i : Fin 3, (y t i) ^ 2 = 1 := by
      have hmem := (hγ_sol t ht).2.1
      rw [Metric.mem_sphere, dist_zero_right] at hmem
      have hsq : ‖γ t‖ ^ 2 = 1 := by rw [hmem, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_six] at hsq
      rw [xiAut_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three,
        Fin.sum_univ_one]
      simp only [x, w, y]
      linarith
    refine ⟨?_, fun r ↦ ?_, fun i ↦ ?_, hsph⟩
    · let e2 : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
      have he2 : ∀ v : Fin 2 → ℝ,
          (e2 : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) v = WithLp.toLp 2 v := fun _ ↦ rfl
      have hpi : HasDerivWithinAt
          (fun s (a : Fin 2) ↦ match a with | 0 => γ s 0 | 1 => γ s 1)
          (fun a : Fin 2 ↦ match a with
            | 0 => remark1VecField (γ t) 0
            | 1 => remark1VecField (γ t) 1) (Ici 0) t := by
        rw [hasDerivWithinAt_pi]
        intro a; fin_cases a <;> exact hcoord_d _ t ht
      have he := e2.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hpi
      refine (he.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) ?_).congr_deriv ?_
      · ext a; fin_cases a <;> simp [e2, x]
      · ext a; fin_cases a <;> simp [e2, x]
      · ext a
        rw [he2]
        obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        · simp only [remark1VecField, x, w, y, Fin.sum_univ_three, Fin.sum_univ_one, hc0, hc1,
            hc2, hl0, PiLp.toLp_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, Matrix.cons_val_zero]
          ring
        · simp only [remark1VecField, x, w, y, Fin.sum_univ_three, Fin.sum_univ_one, hc0, hc1,
            hc2, hl0, PiLp.toLp_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
    · obtain rfl : r = 0 := Subsingleton.elim r 0
      refine (hcoord_d 2 t ht).congr_deriv ?_
      simp only [remark1VecField, x, w, y, hl0, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_two, Fin.sum_univ_three, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      · refine (hcoord_d 3 t ht).congr_deriv ?_
        simp only [remark1VecField, x, y, hc0, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_two, Fin.sum_univ_three, PiLp.toLp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
      · refine (hcoord_d 4 t ht).congr_deriv ?_
        simp only [remark1VecField, x, y, hc1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_two, Fin.sum_univ_three, PiLp.toLp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
      · refine (hcoord_d 5 t ht).congr_deriv ?_
        simp only [remark1VecField, x, y, hc2, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_two, Fin.sum_univ_three, PiLp.toLp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
  have hx0_ne : x 0 ≠ chMinimal c := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    rw [hch_eq] at h0
    simp [x, hγ0, z₀] at h0
  have hw0_pos : 0 < w 0 0 := by simp [w, hγ0, z₀]
  have hy0_pos : ∀ i : Fin 3, 0 < y 0 i := fun i ↦ by
    fin_cases i <;> simp [y, hγ0, z₀]
  have hc_lt : ‖chMinimal c‖ ^ 2 < 1 := by rw [hnorm_sq]; norm_num
  have hl_neg : ∀ r : Fin 1, ⟪chMinimal c, l r⟫ < 0 := fun r ↦ by
    fin_cases r; simp [hinner_l]
  have hx_conv := tendsto_x_chMinimal (by decide) hsol hc_lt (fun r ↦ (hl_neg r).le)
    fun i _ ↦ hy0_pos i
  have hw_conv := tendsto_w_zero_of_antialignment (by decide) hsol hc_lt (fun r ↦ (hl_neg r).le)
    (fun i _ ↦ hy0_pos i) (hl_neg 0)
  have hxi_conv := tendsto_xiAut_chMinimal_of_antialignment (by decide) hsol hc_lt hl_neg
    fun i _ ↦ hy0_pos i
  rw [hnorm_sq] at hxi_conv
  exact ⟨hrank, hch_eq, hnorm_sq, hinner_l, x, w, y, hsol, hx0_ne, hw0_pos, hy0_pos,
    hx_conv, hw_conv, hxi_conv⟩

end RemarkOneWitness

end Papers.arxiv_2406_17030
