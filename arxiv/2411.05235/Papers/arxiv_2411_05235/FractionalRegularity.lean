module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Builes, Jhoana P Romero-Leiton,
   Leon A. Valencia, "A comparative study of three mathematical approaches applied to the
   reversal of AMR", arXiv:2411.05235, https://arxiv.org/abs/2411.05235v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CaputoIVP

import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2411_05235.FractionalKernels
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Open-Interval $C^1((0, b))$ Weighted Picard Regularity for Caputo IVP Solutions

Develops weighted derivative Banach fixed-point convergence on `[0, b]` and proves open-interval
$C^1((0, b))$ regularity with $O(s^{\alpha - 1})$ derivative bounds and pointwise Caputo identity
`caputoDeriv α 0 x t = f (x t)` on `(0, b)` for Volterra–Caputo solutions (`0 < α < 1`) of
globally bounded $C^1$ drifts without assuming $C^1$ regularity at `t = 0`.

## Main declarations

* `Papers.arxiv_2411_05235.exists_weighted_deriv_of_solvesCaputoIVPOn_Icc`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2411_05235

/-! ### 2. Weighted Derivative Contraction and $C^1((0, b])$ Picard Convergence -/

section WeightedPicard

private def extC {b : ℝ} (hb : 0 < b) (w : C(Icc 0 b, ℝ)) (s : ℝ) : ℝ :=
  w ⟨ODE.clampIcc 0 b s, ODE.clampIcc_mem_Icc hb.le s⟩

private lemma continuous_extC {b : ℝ} (hb : 0 < b) (w : C(Icc 0 b, ℝ)) :
    Continuous (extC hb w) :=
  w.continuous.comp (Continuous.subtype_mk (ODE.continuous_clampIcc 0 b) _)

private lemma extC_of_mem {b : ℝ} (hb : 0 < b) (w : C(Icc 0 b, ℝ)) {s : ℝ} (hs : s ∈ Icc 0 b) :
    extC hb w s = w ⟨s, hs⟩ := by
  dsimp [extC]
  congr 1
  exact Subtype.ext (ODE.clampIcc_of_mem hs)

private lemma abs_extC_le {b : ℝ} (hb : 0 < b) (w : C(Icc 0 b, ℝ)) (s : ℝ) :
    |extC hb w s| ≤ ‖w‖ := by
  dsimp [extC]
  rw [← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm w _

private noncomputable def bScale {b : ℝ} (lam : ℝ) (u : C(Icc 0 b, ℝ)) : C(Icc 0 b, ℝ) where
  toFun t := Real.exp (lam * t.1) * u t
  continuous_toFun :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul u.continuous

@[simp]
private lemma bScale_apply {b : ℝ} (lam : ℝ) (u : C(Icc 0 b, ℝ)) (t : Icc 0 b) :
    bScale lam u t = Real.exp (lam * t.1) * u t := rfl

private noncomputable def bUnscale {b : ℝ} (lam : ℝ) (u : C(Icc 0 b, ℝ)) : C(Icc 0 b, ℝ) where
  toFun t := Real.exp (-(lam * t.1)) * u t
  continuous_toFun :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val).neg).mul u.continuous

@[simp]
private lemma bUnscale_apply {b : ℝ} (lam : ℝ) (u : C(Icc 0 b, ℝ)) (t : Icc 0 b) :
    bUnscale lam u t = Real.exp (-(lam * t.1)) * u t := rfl

private lemma bScale_unscale {b : ℝ} (lam : ℝ) (u : C(Icc 0 b, ℝ)) :
    bScale lam (bUnscale lam u) = u := by
  ext t
  simp only [bScale_apply, bUnscale_apply, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul]

private noncomputable def wOp {α b : ℝ} (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    (f₀ : ℝ) {g : ℝ → ℝ} (hg_cont : Continuous g) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hg_bd : ∀ x, |g x| ≤ M₁) (z : C(Icc 0 b, ℝ)) (u : C(Icc 0 b, ℝ)) : C(Icc 0 b, ℝ) where
  toFun t := f₀ / Real.Gamma α + (t.1 ^ α / Real.Gamma α) *
    ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
      g (extC hb z (t.1 * τ)) * extC hb u (t.1 * τ)
  continuous_toFun := by
    have hpow : Continuous (fun t : Icc 0 b ↦ t.1 ^ α / Real.Gamma α) :=
      (continuous_subtype_val.rpow_const fun t ↦ Or.inr hα.le).div_const _
    refine continuous_const.add (hpow.mul ?_)
    let μ : Measure ℝ := volume.restrict (Ioo 0 1)
    let F : Icc 0 b → ℝ → ℝ := fun t τ ↦
      (1 - τ) ^ (α - 1) * τ ^ (α - 1) * g (extC hb z (t.1 * τ)) * extC hb u (t.1 * τ)
    change Continuous (fun t : Icc 0 b ↦ ∫ τ, F t τ ∂μ)
    refine continuous_of_dominated
      (bound := fun τ ↦ (M₁ * ‖u‖) * ((1 - τ) ^ (α - 1) * τ ^ (α - 1))) ?_ ?_ ?_ ?_
    · intro t
      have hgz : Continuous (fun τ : ℝ ↦ g (extC hb z (t.1 * τ))) :=
        hg_cont.comp ((continuous_extC hb z).comp (continuous_const.mul continuous_id))
      have hcu : Continuous (fun τ : ℝ ↦ extC hb u (t.1 * τ)) :=
        (continuous_extC hb u).comp (continuous_const.mul continuous_id)
      refine (((((continuousOn_const.sub continuousOn_id).rpow_const ?_).mul
        (continuousOn_id.rpow_const ?_)).mul hgz.continuousOn).mul
        hcu.continuousOn).aestronglyMeasurable measurableSet_Ioo
      · rintro τ ⟨_, hτ1⟩; exact Or.inl (sub_pos.mpr hτ1).ne'
      · rintro τ ⟨hτ0, _⟩; exact Or.inl hτ0.ne'
    · intro t
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
      have hk_nn : 0 ≤ (1 - τ) ^ (α - 1) * τ ^ (α - 1) :=
        mul_nonneg (Real.rpow_pos_of_pos h1τ _).le (Real.rpow_pos_of_pos hτ.1 _).le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hk_nn]
      calc (1 - τ) ^ (α - 1) * τ ^ (α - 1) * |g (extC hb z (t.1 * τ))| *
              |extC hb u (t.1 * τ)|
          ≤ (1 - τ) ^ (α - 1) * τ ^ (α - 1) * M₁ * ‖u‖ := by
            gcongr
            · exact hg_bd _
            · exact abs_extC_le hb u _
        _ = (M₁ * ‖u‖) * ((1 - τ) ^ (α - 1) * τ ^ (α - 1)) := by ring
    · exact (integrableOn_beta_kernel_Ioo_one hα hα1).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
      have hmul_cont : Continuous (fun t : Icc 0 b ↦ t.1 * τ) :=
        continuous_subtype_val.mul continuous_const
      exact (continuous_const.mul
        (hg_cont.comp ((continuous_extC hb z).comp hmul_cont))).mul
        ((continuous_extC hb u).comp hmul_cont)

@[simp]
private lemma wOp_apply {α b : ℝ} (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    (f₀ : ℝ) {g : ℝ → ℝ} (hg_cont : Continuous g) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hg_bd : ∀ x, |g x| ≤ M₁) (z u : C(Icc 0 b, ℝ)) (t : Icc 0 b) :
    wOp hα hα1 hb f₀ hg_cont hM₁ hg_bd z u t =
      f₀ / Real.Gamma α + (t.1 ^ α / Real.Gamma α) *
        ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
          g (extC hb z (t.1 * τ)) * extC hb u (t.1 * τ) := rfl

private lemma norm_bUnscale_wOp_bScale_le {α b lam : ℝ} (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    (hlam : 0 < lam) (f₀ : ℝ) {g : ℝ → ℝ} (hg_cont : Continuous g) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hg_bd : ∀ x, |g x| ≤ M₁)
    (hlam_bd : (M₁ / Real.Gamma α) *
      ((2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ α / α + Real.Gamma α)) * lam ^ (-α) ≤ 1 / 2)
    (z v : C(Icc 0 b, ℝ)) :
    ‖bUnscale lam (wOp hα hα1 hb f₀ hg_cont hM₁ hg_bd z (bScale lam v))‖ ≤
      |f₀| / Real.Gamma α + (1 / 2 : ℝ) * ‖v‖ := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [bUnscale_apply, wOp_apply, Real.norm_eq_abs, mul_add]
  have hexp_le : Real.exp (-(lam * t.1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le t.2.1))
  have hterm1 : |Real.exp (-(lam * t.1)) * (f₀ / Real.Gamma α)| ≤ |f₀| / Real.Gamma α := by
    rw [abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hG]
    exact mul_le_of_le_one_left (by positivity) hexp_le
  have hdom : IntegrableOn (fun τ : ℝ ↦ (M₁ * ‖v‖) *
      ((1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (lam * (t.1 * τ)))) (Ioo 0 1) := by
    have hker := integrableOn_beta_kernel_Ioo_one hα hα1
    have hmul : IntegrableOn
        (fun τ : ℝ ↦ (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (lam * (t.1 * τ)))
        (Ioo 0 1) := by
      refine (hker.const_mul (Real.exp (lam * b))).mono' ?_ ?_
      · have hexp_c : Continuous (fun τ : ℝ ↦ Real.exp (lam * (t.1 * τ))) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_id))
        refine ((((continuousOn_const.sub continuousOn_id).rpow_const ?_).mul
          (continuousOn_id.rpow_const ?_)).mul hexp_c.continuousOn).aestronglyMeasurable
          measurableSet_Ioo
        · rintro τ ⟨_, hτ1⟩; exact Or.inl (sub_pos.mpr hτ1).ne'
        · rintro τ ⟨hτ0, _⟩; exact Or.inl hτ0.ne'
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hp1 : 0 ≤ (1 - τ) ^ (α - 1) := (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _).le
        have hp2 : 0 ≤ τ ^ (α - 1) := (Real.rpow_pos_of_pos hτ.1 _).le
        have hexp : Real.exp (lam * (t.1 * τ)) ≤ Real.exp (lam * b) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hlam.le)
          calc t.1 * τ ≤ t.1 * 1 := mul_le_mul_of_nonneg_left hτ.2.le t.2.1
            _ = t.1 := mul_one _
            _ ≤ b := t.2.2
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hp1 hp2) (Real.exp_pos _).le)]
        calc (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (lam * (t.1 * τ))
            ≤ (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (lam * b) := by gcongr
          _ = Real.exp (lam * b) * ((1 - τ) ^ (α - 1) * τ ^ (α - 1)) := by ring
    exact hmul.const_mul _
  have hint_le : |∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
        g (extC hb z (t.1 * τ)) * extC hb (bScale lam v) (t.1 * τ)| ≤
      M₁ * ‖v‖ * ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
        Real.exp (lam * (t.1 * τ)) := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hmem : t.1 * τ ∈ Icc 0 b :=
      ⟨mul_nonneg t.2.1 hτ.1.le, (mul_le_of_le_one_right t.2.1 hτ.2.le).trans t.2.2⟩
    have hp1 : 0 ≤ (1 - τ) ^ (α - 1) := (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _).le
    have hp2 : 0 ≤ τ ^ (α - 1) := (Real.rpow_pos_of_pos hτ.1 _).le
    rw [Real.norm_eq_abs, extC_of_mem hb (bScale lam v) hmem, bScale_apply, abs_mul, abs_mul,
      abs_mul, abs_of_nonneg hp1, abs_of_nonneg hp2, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hgv : |g (extC hb z (t.1 * τ))| ≤ M₁ := hg_bd _
    have hvv : |v ⟨t.1 * τ, hmem⟩| ≤ ‖v‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm v _
    calc (1 - τ) ^ (α - 1) * τ ^ (α - 1) * |g (extC hb z (t.1 * τ))| *
            (Real.exp (lam * (t.1 * τ)) * |v ⟨t.1 * τ, hmem⟩|)
        ≤ (1 - τ) ^ (α - 1) * τ ^ (α - 1) * M₁ * (Real.exp (lam * (t.1 * τ)) * ‖v‖) := by
          gcongr
      _ = (M₁ * ‖v‖) *
            ((1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (lam * (t.1 * τ))) := by ring
  have hterm2 : |Real.exp (-(lam * t.1)) * ((t.1 ^ α / Real.Gamma α) *
        ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
          g (extC hb z (t.1 * τ)) * extC hb (bScale lam v) (t.1 * τ))| ≤
      (1 / 2 : ℝ) * ‖v‖ := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg t.2.1 _) hG.le)]
    have hexp_eq : Real.exp (-(lam * t.1)) *
          ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (lam * (t.1 * τ)) =
        ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
          Real.exp (-lam * t.1 * (1 - τ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      rw [show -lam * t.1 * (1 - τ) = -(lam * t.1) + lam * (t.1 * τ) by ring, Real.exp_add]
      ring
    have hbd := bielecki_beta_kernel_bound hα hα1 hlam t.2.1
    have ht_nn : 0 ≤ t.1 ^ α / Real.Gamma α := div_nonneg (Real.rpow_nonneg t.2.1 _) hG.le
    calc Real.exp (-(lam * t.1)) * ((t.1 ^ α / Real.Gamma α) *
            |∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
              g (extC hb z (t.1 * τ)) * extC hb (bScale lam v) (t.1 * τ)|)
        ≤ Real.exp (-(lam * t.1)) * ((t.1 ^ α / Real.Gamma α) * (M₁ * ‖v‖ *
            ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (lam * (t.1 * τ)))) := by
          gcongr
      _ = (M₁ / Real.Gamma α) * ‖v‖ * (t.1 ^ α * (Real.exp (-(lam * t.1)) *
            ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (lam * (t.1 * τ)))) := by
          ring
      _ = (M₁ / Real.Gamma α) * ‖v‖ * (t.1 ^ α *
            ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
              Real.exp (-lam * t.1 * (1 - τ))) := by rw [hexp_eq]
      _ ≤ (M₁ / Real.Gamma α) * ‖v‖ *
            (((2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ α / α + Real.Gamma α)) * lam ^ (-α)) := by gcongr
      _ = ((M₁ / Real.Gamma α) *
            ((2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ α / α + Real.Gamma α)) * lam ^ (-α)) * ‖v‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hlam_bd (norm_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

private lemma contractingWith_bUnscale_wOp {α b lam : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hb : 0 < b) (hlam : 0 < lam) (f₀ : ℝ) {g : ℝ → ℝ} (hg_cont : Continuous g) {M₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hg_bd : ∀ x, |g x| ≤ M₁)
    (hlam_bd : (M₁ / Real.Gamma α) *
      ((2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ α / α + Real.Gamma α)) * lam ^ (-α) ≤ 1 / 2)
    (z : C(Icc 0 b, ℝ)) :
    ContractingWith (1 / 2 : ℝ≥0)
      (fun v ↦ bUnscale lam (wOp hα hα1 hb f₀ hg_cont hM₁ hg_bd z (bScale lam v))) := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
  intro t
  have hker_int : ∀ v : C(Icc 0 b, ℝ), IntegrableOn
      (fun τ : ℝ ↦ (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
        g (extC hb z (t.1 * τ)) * extC hb (bScale lam v) (t.1 * τ)) (Ioo 0 1) := by
    intro v
    refine ((integrableOn_beta_kernel_Ioo_one hα hα1).const_mul (M₁ * ‖bScale lam v‖)).mono'
      ?_ ?_
    · have hgz : Continuous (fun τ : ℝ ↦ g (extC hb z (t.1 * τ))) :=
        hg_cont.comp ((continuous_extC hb z).comp (continuous_const.mul continuous_id))
      have hcv : Continuous (fun τ : ℝ ↦ extC hb (bScale lam v) (t.1 * τ)) :=
        (continuous_extC hb (bScale lam v)).comp (continuous_const.mul continuous_id)
      refine (((((continuousOn_const.sub continuousOn_id).rpow_const ?_).mul
        (continuousOn_id.rpow_const ?_)).mul hgz.continuousOn).mul
        hcv.continuousOn).aestronglyMeasurable measurableSet_Ioo
      · rintro τ ⟨_, hτ1⟩; exact Or.inl (sub_pos.mpr hτ1).ne'
      · rintro τ ⟨hτ0, _⟩; exact Or.inl hτ0.ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hp1 : 0 ≤ (1 - τ) ^ (α - 1) := (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _).le
      have hp2 : 0 ≤ τ ^ (α - 1) := (Real.rpow_pos_of_pos hτ.1 _).le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hp1, abs_of_nonneg hp2]
      calc (1 - τ) ^ (α - 1) * τ ^ (α - 1) * |g (extC hb z (t.1 * τ))| *
              |extC hb (bScale lam v) (t.1 * τ)|
          ≤ (1 - τ) ^ (α - 1) * τ ^ (α - 1) * M₁ * ‖bScale lam v‖ := by
            gcongr
            · exact hg_bd _
            · exact abs_extC_le hb _ _
        _ = (M₁ * ‖bScale lam v‖) * ((1 - τ) ^ (α - 1) * τ ^ (α - 1)) := by ring
  have hdiff :
      bUnscale lam (wOp hα hα1 hb f₀ hg_cont hM₁ hg_bd z (bScale lam v₁)) t -
        bUnscale lam (wOp hα hα1 hb f₀ hg_cont hM₁ hg_bd z (bScale lam v₂)) t =
        Real.exp (-(lam * t.1)) * ((t.1 ^ α / Real.Gamma α) *
          ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
            g (extC hb z (t.1 * τ)) *
              (extC hb (bScale lam v₁) (t.1 * τ) - extC hb (bScale lam v₂) (t.1 * τ))) := by
    simp only [bUnscale_apply, wOp_apply, ← mul_sub, add_sub_add_left_eq_sub]
    rw [← integral_sub (hker_int v₁) (hker_int v₂)]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by ring
  have hdom : IntegrableOn (fun τ : ℝ ↦ (M₁ * dist v₁ v₂) *
      ((1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (lam * (t.1 * τ)))) (Ioo 0 1) := by
    have hker := integrableOn_beta_kernel_Ioo_one hα hα1
    have hmul : IntegrableOn
        (fun τ : ℝ ↦ (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (lam * (t.1 * τ)))
        (Ioo 0 1) := by
      refine (hker.const_mul (Real.exp (lam * b))).mono' ?_ ?_
      · have hexp_c : Continuous (fun τ : ℝ ↦ Real.exp (lam * (t.1 * τ))) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_id))
        refine ((((continuousOn_const.sub continuousOn_id).rpow_const ?_).mul
          (continuousOn_id.rpow_const ?_)).mul hexp_c.continuousOn).aestronglyMeasurable
          measurableSet_Ioo
        · rintro τ ⟨_, hτ1⟩; exact Or.inl (sub_pos.mpr hτ1).ne'
        · rintro τ ⟨hτ0, _⟩; exact Or.inl hτ0.ne'
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hp1 : 0 ≤ (1 - τ) ^ (α - 1) := (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _).le
        have hp2 : 0 ≤ τ ^ (α - 1) := (Real.rpow_pos_of_pos hτ.1 _).le
        have hexp : Real.exp (lam * (t.1 * τ)) ≤ Real.exp (lam * b) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hlam.le)
          calc t.1 * τ ≤ t.1 * 1 := mul_le_mul_of_nonneg_left hτ.2.le t.2.1
            _ = t.1 := mul_one _
            _ ≤ b := t.2.2
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hp1 hp2) (Real.exp_pos _).le)]
        calc (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (lam * (t.1 * τ))
            ≤ (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (lam * b) := by gcongr
          _ = Real.exp (lam * b) * ((1 - τ) ^ (α - 1) * τ ^ (α - 1)) := by ring
    exact hmul.const_mul _
  have hint_le : |∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
        g (extC hb z (t.1 * τ)) *
          (extC hb (bScale lam v₁) (t.1 * τ) - extC hb (bScale lam v₂) (t.1 * τ))| ≤
      M₁ * dist v₁ v₂ * ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
        Real.exp (lam * (t.1 * τ)) := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hmem : t.1 * τ ∈ Icc 0 b :=
      ⟨mul_nonneg t.2.1 hτ.1.le, (mul_le_of_le_one_right t.2.1 hτ.2.le).trans t.2.2⟩
    have hp1 : 0 ≤ (1 - τ) ^ (α - 1) := (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _).le
    have hp2 : 0 ≤ τ ^ (α - 1) := (Real.rpow_pos_of_pos hτ.1 _).le
    rw [Real.norm_eq_abs, extC_of_mem hb (bScale lam v₁) hmem, extC_of_mem hb (bScale lam v₂) hmem,
      bScale_apply, bScale_apply, ← mul_sub, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hp1, abs_of_nonneg hp2, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hgv : |g (extC hb z (t.1 * τ))| ≤ M₁ := hg_bd _
    have hdv : |v₁ ⟨t.1 * τ, hmem⟩ - v₂ ⟨t.1 * τ, hmem⟩| ≤ dist v₁ v₂ :=
      ContinuousMap.dist_apply_le_dist (f := v₁) (g := v₂) ⟨t.1 * τ, hmem⟩
    calc (1 - τ) ^ (α - 1) * τ ^ (α - 1) * |g (extC hb z (t.1 * τ))| *
            (Real.exp (lam * (t.1 * τ)) * |v₁ ⟨t.1 * τ, hmem⟩ - v₂ ⟨t.1 * τ, hmem⟩|)
        ≤ (1 - τ) ^ (α - 1) * τ ^ (α - 1) * M₁ * (Real.exp (lam * (t.1 * τ)) * dist v₁ v₂) := by
          gcongr
      _ = (M₁ * dist v₁ v₂) *
            ((1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (lam * (t.1 * τ))) := by ring
  rw [Real.dist_eq, hdiff, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (div_nonneg (Real.rpow_nonneg t.2.1 _) hG.le)]
  have hexp_eq : Real.exp (-(lam * t.1)) *
        ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (lam * (t.1 * τ)) =
      ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
        Real.exp (-lam * t.1 * (1 - τ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    rw [show -lam * t.1 * (1 - τ) = -(lam * t.1) + lam * (t.1 * τ) by ring, Real.exp_add]
    ring
  have hbd := bielecki_beta_kernel_bound hα hα1 hlam t.2.1
  have ht_nn : 0 ≤ t.1 ^ α / Real.Gamma α := div_nonneg (Real.rpow_nonneg t.2.1 _) hG.le
  calc Real.exp (-(lam * t.1)) * ((t.1 ^ α / Real.Gamma α) *
          |∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
            g (extC hb z (t.1 * τ)) *
              (extC hb (bScale lam v₁) (t.1 * τ) - extC hb (bScale lam v₂) (t.1 * τ))|)
      ≤ Real.exp (-(lam * t.1)) * ((t.1 ^ α / Real.Gamma α) * (M₁ * dist v₁ v₂ *
          ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (lam * (t.1 * τ)))) := by
        gcongr
    _ = (M₁ / Real.Gamma α) * dist v₁ v₂ * (t.1 ^ α * (Real.exp (-(lam * t.1)) *
          ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (lam * (t.1 * τ)))) := by
        ring
    _ = (M₁ / Real.Gamma α) * dist v₁ v₂ * (t.1 ^ α *
          ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
            Real.exp (-lam * t.1 * (1 - τ))) := by rw [hexp_eq]
    _ ≤ (M₁ / Real.Gamma α) * dist v₁ v₂ *
          (((2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ α / α + Real.Gamma α)) * lam ^ (-α)) := by gcongr
    _ = ((M₁ / Real.Gamma α) *
          ((2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ α / α + Real.Gamma α)) * lam ^ (-α)) * dist v₁ v₂ := by
        ring
    _ ≤ (1 / 2 : ℝ) * dist v₁ v₂ := mul_le_mul_of_nonneg_right hlam_bd dist_nonneg

private lemma picard_repr_step {α b : ℝ} (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    {f g : ℝ → ℝ} (hf_deriv : ∀ x, HasDerivAt f (g x) x) (hg_cont : Continuous g)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hg_bd : ∀ x, |g x| ≤ M₁)
    (x₀ : ℝ) {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Icc 0 b))
    (z u : C(Icc 0 b, ℝ)) (hz : ∀ t (ht : t ∈ Icc 0 b), z ⟨t, ht⟩ = y t)
    (hy_rep : ∀ t ∈ Icc 0 b, y t = x₀ + ∫ s in Ioo 0 t, s ^ (α - 1) * extC hb u s) :
    ∀ t ∈ Icc 0 b,
      x₀ + riemannLiouvilleIntegral α 0 (f ∘ y) t =
        x₀ + ∫ s in Ioo 0 t, s ^ (α - 1) *
          extC hb (wOp hα hα1 hb (f x₀) hg_cont hM₁ hg_bd z u) s := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf_deriv x).continuousAt
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  let h : ℝ → ℝ := fun r ↦ r ^ (α - 1) * extC hb u r
  let ψ : ℝ → ℝ := fun r ↦ r ^ (α - 1) * g (y r) * extC hb u r
  have hh_int : IntegrableOn h (Ioo 0 b) := by
    refine ((integrableOn_rpow_sub_one_Ioo hα hb.le).const_mul ‖u‖).mono' ?_ ?_
    · refine ((continuousOn_id.rpow_const fun r (hr : r ∈ Ioo 0 b) ↦ Or.inl hr.1.ne').mul
        (continuous_extC hb u).continuousOn).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr_nn : 0 ≤ r ^ (α - 1) := (Real.rpow_pos_of_pos hr.1 _).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr_nn]
      calc r ^ (α - 1) * |extC hb u r| ≤ r ^ (α - 1) * ‖u‖ :=
            mul_le_mul_of_nonneg_left (abs_extC_le hb u r) hr_nn
        _ = ‖u‖ * r ^ (α - 1) := by ring
  have hh_ii : IntervalIntegrable h volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
      (hh_int.congr_set_ae Ioo_ae_eq_Ioc.symm)
  let Y : ℝ → ℝ := fun r ↦ x₀ + ∫ τ in (0 : ℝ)..r, h τ
  have hY_eq : EqOn Y y (Icc 0 b) := by
    intro r hr
    dsimp [Y]
    rw [intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo, hy_rep r hr]
  have hY_deriv : ∀ r ∈ Ioo 0 b, HasDerivAt Y (h r) r := by
    intro r hr
    have hh_cont_oi : ContinuousOn h (Ioi 0) :=
      (continuousOn_id.rpow_const fun s (hs : s ∈ Ioi 0) ↦ Or.inl (mem_Ioi.mp hs).ne').mul
        (continuous_extC hb u).continuousOn
    have h_int_r : IntervalIntegrable h volume 0 r :=
      hh_ii.mono_set
        (by rw [uIcc_of_le hr.1.le, uIcc_of_le hb.le]; exact Icc_subset_Icc_right hr.2.le)
    have h_meas : StronglyMeasurableAtFilter h (𝓝 r) volume :=
      ⟨Ioi 0, isOpen_Ioi.mem_nhds hr.1, hh_cont_oi.aestronglyMeasurable measurableSet_Ioi⟩
    have h_ca : ContinuousAt h r := hh_cont_oi.continuousAt (isOpen_Ioi.mem_nhds hr.1)
    exact (intervalIntegral.integral_hasDerivAt_right h_int_r h_meas h_ca).const_add x₀
  have hψ_cont : ContinuousOn ψ (Ioo 0 t) := by
    have hy_oo : ContinuousOn y (Ioo 0 t) :=
      hy_cont.mono fun r hr ↦ ⟨hr.1.le, hr.2.le.trans ht.2⟩
    exact ((continuousOn_id.rpow_const fun r (hr : r ∈ Ioo 0 t) ↦ Or.inl hr.1.ne').mul
      (hg_cont.comp_continuousOn hy_oo)).mul (continuous_extC hb u).continuousOn
  have hψ_bd : ∀ r ∈ Ioo 0 t, |ψ r| ≤ (M₁ * ‖u‖) * r ^ (α - 1) := by
    intro r hr
    have hr_nn : 0 ≤ r ^ (α - 1) := (Real.rpow_pos_of_pos hr.1 _).le
    rw [show ψ r = r ^ (α - 1) * g (y r) * extC hb u r by rfl, abs_mul, abs_mul,
      abs_of_nonneg hr_nn]
    calc r ^ (α - 1) * |g (y r)| * |extC hb u r|
        ≤ r ^ (α - 1) * M₁ * ‖u‖ := by gcongr; exacts [hg_bd _, abs_extC_le hb u _]
      _ = (M₁ * ‖u‖) * r ^ (α - 1) := by ring
  have hfy_rep : ∀ s ∈ Ioo 0 t, f (y s) = f x₀ + ∫ r in Ioo 0 s, ψ r := by
    intro s hs
    have hψ_int_s : IntegrableOn ψ (Ioo 0 s) := by
      have hsub : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
      refine ((integrableOn_rpow_sub_one_Ioo hα hs.1.le).const_mul (M₁ * ‖u‖)).mono'
        (hψ_cont.mono hsub |>.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact Real.norm_eq_abs _ ▸ hψ_bd r (hsub hr)
    have hψ_ii_s : IntervalIntegrable ψ volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mpr
        (hψ_int_s.congr_set_ae Ioo_ae_eq_Ioc.symm)
    have hδ_eq : ∀ δ ∈ Ioo 0 s, f (y s) - f (y δ) = ∫ r in δ..s, ψ r := by
      intro δ hδ
      have hs_cc : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hδ_cc : δ ∈ Icc 0 b := ⟨hδ.1.le, (hδ.2.trans hs.2).le.trans ht.2⟩
      rw [← hY_eq hs_cc, ← hY_eq hδ_cc]
      have hder : ∀ r ∈ uIcc δ s, HasDerivAt (f ∘ Y) (ψ r) r := by
        intro r hr
        rw [uIcc_of_le hδ.2.le] at hr
        have hr_oo : r ∈ Ioo 0 b := ⟨hδ.1.trans_le hr.1, hr.2.trans_lt (hs.2.trans_le ht.2)⟩
        have hr_cc : r ∈ Icc 0 b := ⟨hr_oo.1.le, hr_oo.2.le⟩
        have hcomp := (hf_deriv (Y r)).comp r (hY_deriv r hr_oo)
        refine hcomp.congr_deriv ?_
        rw [hY_eq hr_cc]
        dsimp [ψ, h]
        ring
      have hψ_ii_δs : IntervalIntegrable ψ volume δ s :=
        hψ_ii_s.mono_set
          (by rw [uIcc_of_le hδ.2.le, uIcc_of_le hs.1.le]; exact Icc_subset_Icc hδ.1.le le_rfl)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hψ_ii_δs).symm
    have htend_lhs : Tendsto (fun δ : ℝ ↦ f (y s) - f (y δ)) (𝓝[>] 0) (𝓝 (f (y s) - f x₀)) := by
      have hy0 : y 0 = x₀ := by
        have h0 := hy_rep 0 ⟨le_rfl, hb.le⟩
        simpa using h0
      have hy_t0 : Tendsto y (𝓝[>] 0) (𝓝 x₀) := by
        rw [← hy0]
        refine (hy_cont 0 ⟨le_rfl, hb.le⟩).mono_left ?_
        rw [nhdsWithin_le_iff]
        filter_upwards [Ioo_mem_nhdsGT hb] with δ hδ
        exact ⟨hδ.1.le, hδ.2.le⟩
      exact tendsto_const_nhds.sub (hf_cont.continuousAt.tendsto.comp hy_t0)
    have htend_rhs : Tendsto (fun δ : ℝ ↦ ∫ r in δ..s, ψ r) (𝓝[>] 0)
        (𝓝 (∫ r in Ioo 0 s, ψ r)) := by
      have hψ_int_uicc : IntegrableOn ψ (uIcc 0 s) := by
        rw [uIcc_of_le hs.1.le]
        exact hψ_int_s.congr_set_ae Ioo_ae_eq_Icc.symm
      have hF_cont : ContinuousOn (fun δ : ℝ ↦ ∫ r in (0 : ℝ)..δ, ψ r) (Icc 0 s) := by
        simpa [uIcc_of_le hs.1.le] using
          intervalIntegral.continuousOn_primitive_interval hψ_int_uicc
      have hF_t0 : Tendsto (fun δ : ℝ ↦ ∫ r in (0 : ℝ)..δ, ψ r) (𝓝[>] 0) (𝓝 0) := by
        have h0 := (hF_cont 0 ⟨le_rfl, hs.1.le⟩).mono_left (by
          rw [nhdsWithin_le_iff]
          filter_upwards [Ioo_mem_nhdsGT hs.1] with δ hδ
          exact ⟨hδ.1.le, hδ.2.le⟩)
        simpa [intervalIntegral.integral_same] using h0
      have h_eq_sub : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          ∫ r in δ..s, ψ r = (∫ r in (0 : ℝ)..s, ψ r) - ∫ r in (0 : ℝ)..δ, ψ r := by
        filter_upwards [Ioo_mem_nhdsGT hs.1] with δ hδ
        exact (intervalIntegral.integral_interval_sub_left hψ_ii_s
          (hψ_ii_s.mono_set (by
            rw [uIcc_of_le hδ.1.le, uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hδ.2.le))).symm
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1.le]
      have ht0_sub : Tendsto (fun δ : ℝ ↦ (∫ r in (0 : ℝ)..s, ψ r) - ∫ r in (0 : ℝ)..δ, ψ r)
          (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..s, ψ r)) := by
        simpa using tendsto_const_nhds.sub hF_t0
      exact ht0_sub.congr' (h_eq_sub.mono fun δ h ↦ h.symm)
    have heq_ev : (fun δ : ℝ ↦ f (y s) - f (y δ)) =ᶠ[𝓝[>] 0] (fun δ : ℝ ↦ ∫ r in δ..s, ψ r) := by
      filter_upwards [Ioo_mem_nhdsGT hs.1] with δ hδ
      exact hδ_eq δ hδ
    have heq_lim := tendsto_nhds_unique htend_lhs (htend_rhs.congr' heq_ev.symm)
    linarith
  have hlhs_val : riemannLiouvilleIntegral α 0 (f ∘ y) t =
      (f x₀ / Real.Gamma α) * (t ^ α / α) +
        (1 / Real.Gamma α) * ∫ r in Ioo 0 t, ψ r * ((t - r) ^ α / α) := by
    have hsplit : ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * f (y s) =
        f x₀ * (t ^ α / α) + ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * ∫ r in Ioo 0 s, ψ r := by
      have h1 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) * f x₀) (Ioo 0 t) :=
        (integrableOn_sub_rpow_Ioo (p := α - 1) (by linarith) ht_pos.le).mul_const _
      have h2 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) * ∫ r in Ioo 0 s, ψ r) (Ioo 0 t) := by
        have hdom : IntegrableOn
            (fun s : ℝ ↦ ((M₁ * ‖u‖) / α) * ((t - s) ^ (α - 1) * s ^ α)) (Ioo 0 t) :=
          (integrableOn_sub_rpow_mul_rpow_Ioo (p := α - 1) (q := α)
            (by linarith) (by linarith) ht_pos.le).const_mul _
        refine hdom.mono' ?_ ?_
        · have hF_cont : ContinuousOn (fun s : ℝ ↦ ∫ r in Ioo 0 s, ψ r) (Ioo 0 t) := by
            have hψ_int_t : IntegrableOn ψ (Ioo 0 t) := by
              refine ((integrableOn_rpow_sub_one_Ioo hα ht_pos.le).const_mul
                (M₁ * ‖u‖)).mono' (hψ_cont.aestronglyMeasurable measurableSet_Ioo) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
              exact Real.norm_eq_abs _ ▸ hψ_bd r hr
            have hψ_uicc_t : IntegrableOn ψ (uIcc 0 t) := by
              rw [uIcc_of_le ht_pos.le]
              exact hψ_int_t.congr_set_ae Ioo_ae_eq_Icc.symm
            have hpc_cc : ContinuousOn (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, ψ r) (Icc 0 t) := by
              simpa [uIcc_of_le ht_pos.le] using
                intervalIntegral.continuousOn_primitive_interval hψ_uicc_t
            refine (hpc_cc.mono Ioo_subset_Icc_self).congr fun s hs ↦ ?_
            dsimp only
            rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
          refine (((continuousOn_const.sub continuousOn_id).rpow_const ?_).mul
            hF_cont).aestronglyMeasurable measurableSet_Ioo
          rintro s ⟨_, hst⟩; exact Or.inl (sub_pos.mpr hst).ne'
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hsub : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
          have hts : 0 ≤ (t - s) ^ (α - 1) := (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
          have hint_s : IntegrableOn ψ (Ioo 0 s) := by
            refine ((integrableOn_rpow_sub_one_Ioo hα hs.1.le).const_mul
              (M₁ * ‖u‖)).mono' ((hψ_cont.mono hsub).aestronglyMeasurable measurableSet_Ioo) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            exact Real.norm_eq_abs _ ▸ hψ_bd r (hsub hr)
          have hnorm_le : |∫ r in Ioo 0 s, ψ r| ≤ (M₁ * ‖u‖) / α * s ^ α := by
            rw [← Real.norm_eq_abs]
            refine (norm_integral_le_of_norm_le
              ((integrableOn_rpow_sub_one_Ioo hα hs.1.le).const_mul (M₁ * ‖u‖)) ?_).trans_eq ?_
            · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
              exact Real.norm_eq_abs _ ▸ hψ_bd r (hsub hr)
            · rw [integral_const_mul, integral_rpow_sub_one_Ioo hα hs.1.le]; ring
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hts]
          calc (t - s) ^ (α - 1) * |∫ r in Ioo 0 s, ψ r|
              ≤ (t - s) ^ (α - 1) * ((M₁ * ‖u‖) / α * s ^ α) :=
                mul_le_mul_of_nonneg_left hnorm_le hts
            _ = (M₁ * ‖u‖) / α * ((t - s) ^ (α - 1) * s ^ α) := by ring
      have hcongr : ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * f (y s) =
          ∫ s in Ioo 0 t, ((t - s) ^ (α - 1) * f x₀ +
            (t - s) ^ (α - 1) * ∫ r in Ioo 0 s, ψ r) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [hfy_rep s hs, mul_add]
      rw [hcongr, integral_add h1 h2, integral_mul_const,
        integral_sub_rpow_Ioo_left (p := α - 1) (by linarith) ht_pos.le, sub_zero,
        show α - 1 + 1 = α by ring, mul_comm (t ^ α / α) (f x₀)]
    rw [riemannLiouvilleIntegral_def]
    have hpull : ∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) • (f ∘ y) s =
        (1 / Real.Gamma α) * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * f (y s) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_eq_mul, Function.comp_apply]; ring
    rw [hpull, hsplit, fubini_sub_rpow_left (p := α - 1) (by linarith) hα ht_pos
      (mul_nonneg hM₁ (norm_nonneg u)) hψ_cont hψ_bd]
    simp only [show α - 1 + 1 = α by ring]
    ring
  have hrhs_val : ∫ s in Ioo 0 t, s ^ (α - 1) *
        extC hb (wOp hα hα1 hb (f x₀) hg_cont hM₁ hg_bd z u) s =
      (f x₀ / Real.Gamma α) * (t ^ α / α) +
        (1 / Real.Gamma α) * ∫ r in Ioo 0 t, ψ r * ((t - r) ^ α / α) := by
    let w' := wOp hα hα1 hb (f x₀) hg_cont hM₁ hg_bd z u
    have hpt : ∀ s ∈ Ioo 0 t, s ^ (α - 1) * extC hb w' s =
        (f x₀ / Real.Gamma α) * s ^ (α - 1) +
          (1 / Real.Gamma α) * ∫ r in Ioo 0 s, (s - r) ^ (α - 1) * ψ r := by
      intro s hs
      have hs_cc : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      rw [extC_of_mem hb w' hs_cc, wOp_apply]
      have hscale : ∫ r in Ioo 0 s, (s - r) ^ (α - 1) * ψ r =
          s ^ (2 * α - 1) * ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
            g (extC hb z (s * τ)) * extC hb u (s * τ) := by
        rw [integral_Ioo_eq_mul_integral_Ioo_one hs.1]
        have hcongr : ∫ τ in Ioo 0 1, (s - s * τ) ^ (α - 1) * ψ (s * τ) =
            s ^ (2 * α - 2) * ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
              g (extC hb z (s * τ)) * extC hb u (s * τ) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
          have h1τ : 0 ≤ 1 - τ := (sub_pos.mpr hτ.2).le
          have hsτ_cc : s * τ ∈ Icc 0 b :=
            ⟨mul_nonneg hs.1.le hτ.1.le, (mul_le_of_le_one_right hs.1.le hτ.2.le).trans hs_cc.2⟩
          rw [show ψ (s * τ) = (s * τ) ^ (α - 1) * g (y (s * τ)) * extC hb u (s * τ) by rfl,
            ← hz (s * τ) hsτ_cc, ← extC_of_mem hb z hsτ_cc,
            show s - s * τ = s * (1 - τ) by ring, Real.mul_rpow hs.1.le h1τ,
            Real.mul_rpow hs.1.le hτ.1.le]
          have hpow : s ^ (α - 1) * s ^ (α - 1) = s ^ (2 * α - 2) := by
            rw [← Real.rpow_add hs.1]; congr 1; ring
          calc s ^ (α - 1) * (1 - τ) ^ (α - 1) *
                  (s ^ (α - 1) * τ ^ (α - 1) * g (extC hb z (s * τ)) * extC hb u (s * τ))
              = (s ^ (α - 1) * s ^ (α - 1)) * ((1 - τ) ^ (α - 1) * τ ^ (α - 1) *
                  g (extC hb z (s * τ)) * extC hb u (s * τ)) := by ring
            _ = s ^ (2 * α - 2) * ((1 - τ) ^ (α - 1) * τ ^ (α - 1) *
                  g (extC hb z (s * τ)) * extC hb u (s * τ)) := by rw [hpow]
        rw [hcongr, ← mul_assoc]
        congr 1
        nth_rw 1 [← Real.rpow_one s]
        rw [← Real.rpow_add hs.1, show 1 + (2 * α - 2) = 2 * α - 1 by ring]
      rw [hscale, mul_add]
      have hpow_eq : s ^ (α - 1) * s ^ α = s ^ (2 * α - 1) := by
        rw [← Real.rpow_add hs.1]; congr 1; ring
      calc s ^ (α - 1) * (f x₀ / Real.Gamma α) +
              s ^ (α - 1) * ((s ^ α / Real.Gamma α) *
                ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
                  g (extC hb z (s * τ)) * extC hb u (s * τ))
          = (f x₀ / Real.Gamma α) * s ^ (α - 1) +
              (1 / Real.Gamma α) * ((s ^ (α - 1) * s ^ α) *
                ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
                  g (extC hb z (s * τ)) * extC hb u (s * τ)) := by ring
        _ = (f x₀ / Real.Gamma α) * s ^ (α - 1) +
              (1 / Real.Gamma α) * (s ^ (2 * α - 1) *
                ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
                  g (extC hb z (s * τ)) * extC hb u (s * τ)) := by rw [hpow_eq]
    have hi1 : IntegrableOn (fun s : ℝ ↦ (f x₀ / Real.Gamma α) * s ^ (α - 1)) (Ioo 0 t) :=
      (integrableOn_rpow_sub_one_Ioo hα ht_pos.le).const_mul _
    have hi2 : IntegrableOn
        (fun s : ℝ ↦ (1 / Real.Gamma α) * ∫ r in Ioo 0 s, (s - r) ^ (α - 1) * ψ r) (Ioo 0 t) := by
      let Iβ0 : ℝ := ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1)
      have hdom : IntegrableOn
          (fun s : ℝ ↦ ((M₁ * ‖u‖ * Iβ0) / Real.Gamma α) * s ^ (2 * α - 1)) (Ioo 0 t) := by
        rw [IntegrableOn]
        exact (integrableOn_rpow_sub_one_Ioo (α := 2 * α) (by linarith) ht_pos.le).const_mul
          ((M₁ * ‖u‖ * Iβ0) / Real.Gamma α)
      refine hdom.mono' ?_ ?_
      · have hsub_cont : ContinuousOn (fun s : ℝ ↦ (1 / Real.Gamma α) *
            ((s ^ (2 * α - 1)) * ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
              g (extC hb z (s * τ)) * extC hb u (s * τ))) (Ioo 0 t) := by
          have h_w : ContinuousOn (fun s : ℝ ↦ s ^ (α - 1) * extC hb w' s) (Ioo 0 t) :=
            (continuousOn_id.rpow_const fun s (hs : s ∈ Ioo 0 t) ↦ Or.inl hs.1.ne').mul
              (continuous_extC hb w').continuousOn
          refine (h_w.sub ((continuousOn_const (c := f x₀ / Real.Gamma α)).mul
            (continuousOn_id.rpow_const (p := α - 1)
              fun s (hs : s ∈ Ioo 0 t) ↦ Or.inl hs.1.ne'))).congr fun s hs ↦ ?_
          have hs_cc : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
          have hpow_eq : s ^ (α - 1) * s ^ α = s ^ (2 * α - 1) := by
            rw [← Real.rpow_add hs.1]; congr 1; ring
          simp only [Pi.sub_apply, Pi.mul_apply, id_eq, extC_of_mem hb w' hs_cc]
          rw [wOp_apply]
          symm
          calc s ^ (α - 1) * (f x₀ / Real.Gamma α + (s ^ α / Real.Gamma α) *
                  ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
                    g (extC hb z (s * τ)) * extC hb u (s * τ)) -
                (f x₀ / Real.Gamma α) * s ^ (α - 1)
              = (1 / Real.Gamma α) * ((s ^ (α - 1) * s ^ α) *
                  ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
                    g (extC hb z (s * τ)) * extC hb u (s * τ)) := by ring
            _ = _ := by rw [hpow_eq]
        refine hsub_cont.aestronglyMeasurable measurableSet_Ioo |>.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have heq1 := hpt s hs
        have hs_cc : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        rw [extC_of_mem hb w' hs_cc, wOp_apply] at heq1
        have hpow_eq : s ^ (α - 1) * s ^ α = s ^ (2 * α - 1) := by
          rw [← Real.rpow_add hs.1]; congr 1; ring
        have heq_sub : s ^ (α - 1) * (f x₀ / Real.Gamma α + (s ^ α / Real.Gamma α) *
            ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
              g (extC hb z (s * τ)) * extC hb u (s * τ)) -
          (f x₀ / Real.Gamma α) * s ^ (α - 1) =
          (1 / Real.Gamma α) * (s ^ (2 * α - 1) *
            ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
              g (extC hb z (s * τ)) * extC hb u (s * τ)) := by
          calc s ^ (α - 1) * (f x₀ / Real.Gamma α + (s ^ α / Real.Gamma α) *
                  ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
                    g (extC hb z (s * τ)) * extC hb u (s * τ)) -
                (f x₀ / Real.Gamma α) * s ^ (α - 1)
              = (1 / Real.Gamma α) * ((s ^ (α - 1) * s ^ α) *
                  ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
                    g (extC hb z (s * τ)) * extC hb u (s * τ)) := by ring
            _ = _ := by rw [hpow_eq]
        linarith [heq1, heq_sub]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hsub : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
        have hint_sr : IntegrableOn (fun r ↦ (s - r) ^ (α - 1) * ψ r) (Ioo 0 s) := by
          refine ((integrableOn_sub_rpow_mul_rpow_Ioo (p := α - 1) (q := α - 1)
            (by linarith) (by linarith) hs.1.le).const_mul (M₁ * ‖u‖)).mono' ?_ ?_
          · refine (((continuousOn_const.sub continuousOn_id).rpow_const ?_).mul
              (hψ_cont.mono hsub)).aestronglyMeasurable measurableSet_Ioo
            rintro r ⟨_, hrs⟩; exact Or.inl (sub_pos.mpr hrs).ne'
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            have hsr : 0 ≤ (s - r) ^ (α - 1) := (Real.rpow_pos_of_pos (sub_pos.mpr hr.2) _).le
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsr]
            calc (s - r) ^ (α - 1) * |ψ r|
                ≤ (s - r) ^ (α - 1) * ((M₁ * ‖u‖) * r ^ (α - 1)) :=
                  mul_le_mul_of_nonneg_left (hψ_bd r (hsub hr)) hsr
              _ = (M₁ * ‖u‖) * ((s - r) ^ (α - 1) * r ^ (α - 1)) := by ring
        have hscale0 : ∫ r in Ioo 0 s, (s - r) ^ (α - 1) * r ^ (α - 1) = s ^ (2 * α - 1) * Iβ0 := by
          rw [integral_Ioo_eq_mul_integral_Ioo_one hs.1]
          have hcongr0 : ∫ τ in Ioo 0 1, (s - s * τ) ^ (α - 1) * (s * τ) ^ (α - 1) =
              s ^ (2 * α - 2) * Iβ0 := by
            dsimp [Iβ0]
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
            have h1τ : 0 ≤ 1 - τ := (sub_pos.mpr hτ.2).le
            rw [show s - s * τ = s * (1 - τ) by ring, Real.mul_rpow hs.1.le h1τ,
              Real.mul_rpow hs.1.le hτ.1.le]
            have hpow : s ^ (α - 1) * s ^ (α - 1) = s ^ (2 * α - 2) := by
              rw [← Real.rpow_add hs.1]; congr 1; ring
            calc s ^ (α - 1) * (1 - τ) ^ (α - 1) * (s ^ (α - 1) * τ ^ (α - 1))
                = (s ^ (α - 1) * s ^ (α - 1)) * ((1 - τ) ^ (α - 1) * τ ^ (α - 1)) := by ring
              _ = s ^ (2 * α - 2) * ((1 - τ) ^ (α - 1) * τ ^ (α - 1)) := by rw [hpow]
          rw [hcongr0, ← mul_assoc]
          congr 1
          nth_rw 1 [← Real.rpow_one s]
          rw [← Real.rpow_add hs.1, show 1 + (2 * α - 2) = 2 * α - 1 by ring]
        have hnorm_le : |∫ r in Ioo 0 s, (s - r) ^ (α - 1) * ψ r| ≤
            (M₁ * ‖u‖ * Iβ0) * s ^ (2 * α - 1) := by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_of_norm_le
            ((integrableOn_sub_rpow_mul_rpow_Ioo (p := α - 1) (q := α - 1)
              (by linarith) (by linarith) hs.1.le).const_mul (M₁ * ‖u‖)) ?_).trans_eq ?_
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            have hsr : 0 ≤ (s - r) ^ (α - 1) := (Real.rpow_pos_of_pos (sub_pos.mpr hr.2) _).le
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsr]
            calc (s - r) ^ (α - 1) * |ψ r|
                ≤ (s - r) ^ (α - 1) * ((M₁ * ‖u‖) * r ^ (α - 1)) :=
                  mul_le_mul_of_nonneg_left (hψ_bd r (hsub hr)) hsr
              _ = (M₁ * ‖u‖) * ((s - r) ^ (α - 1) * r ^ (α - 1)) := by ring
          · rw [integral_const_mul, hscale0]; ring
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hG)]
        calc (1 / Real.Gamma α) * |∫ r in Ioo 0 s, (s - r) ^ (α - 1) * ψ r|
            ≤ (1 / Real.Gamma α) * ((M₁ * ‖u‖ * Iβ0) * s ^ (2 * α - 1)) :=
              mul_le_mul_of_nonneg_left hnorm_le (one_div_pos.mpr hG).le
          _ = ((M₁ * ‖u‖ * Iβ0) / Real.Gamma α) * s ^ (2 * α - 1) := by ring
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_add hi1 hi2,
      integral_const_mul, integral_rpow_sub_one_Ioo hα ht_pos.le,
      integral_const_mul, fubini_sub_rpow_right (p := α - 1) (by linarith) hα ht_pos
        (mul_nonneg hM₁ (norm_nonneg u)) hψ_cont hψ_bd]
    simp only [show α - 1 + 1 = α by ring]
  rw [hlhs_val, hrhs_val]

end WeightedPicard


/-- Open-interval `C¹((0, b))` regularity, `O(s^(α - 1))` derivative bound, and pointwise Caputo
identity for Volterra–Caputo solutions of globally bounded `C¹` drifts on `[0, b]`. -/
theorem exists_weighted_deriv_of_solvesCaputoIVPOn_Icc {α b x₀ M₁ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    {f g : ℝ → ℝ} (hf_deriv : ∀ u, HasDerivAt f (g u) u) (hg_cont : Continuous g)
    (hM₁ : 0 ≤ M₁) (hg_bd : ∀ u, |g u| ≤ M₁)
    {x : ℝ → ℝ} (hx_cont : ContinuousOn x (Icc 0 b)) (hx0 : x 0 = x₀)
    (hx_vol : ∀ t ∈ Icc 0 b, x t = x₀ + riemannLiouvilleIntegral α 0 (f ∘ x) t) :
    ∃ K : ℝ, 0 ≤ K ∧ ContDiffOn ℝ 1 x (Ioo 0 b) ∧
      (∀ s ∈ Ioo 0 b, |deriv x s| ≤ K * s ^ (α - 1)) ∧
      (∀ t ∈ Ioo 0 b, caputoDeriv α 0 x t = f (x t)) := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun u ↦ (hf_deriv u).continuousAt
  have hf_lip : ∀ u v : ℝ, |f u - f v| ≤ M₁ * |u - v| := by
    intro u v
    rcases lt_trichotomy u v with huv | rfl | hvu
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun z ↦ g z) huv hf_cont.continuousOn
        fun z _ ↦ hf_deriv z
      rw [eq_div_iff (sub_ne_zero.mpr huv.ne')] at hc
      calc |f u - f v| = |f v - f u| := abs_sub_comm _ _
        _ = |g c * (v - u)| := by rw [← hc]
        _ = |g c| * |v - u| := abs_mul _ _
        _ ≤ M₁ * |v - u| := mul_le_mul_of_nonneg_right (hg_bd c) (abs_nonneg _)
        _ = M₁ * |u - v| := by rw [abs_sub_comm]
    · simp
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun z ↦ g z) hvu hf_cont.continuousOn
        fun z _ ↦ hf_deriv z
      rw [eq_div_iff (sub_ne_zero.mpr hvu.ne')] at hc
      calc |f u - f v| = |g c * (u - v)| := by rw [← hc]
        _ = |g c| * |u - v| := abs_mul _ _
        _ ≤ M₁ * |u - v| := mul_le_mul_of_nonneg_right (hg_bd c) (abs_nonneg _)
  obtain ⟨x', hx'_cont, hx'0, hx'_vol, hpic⟩ :=
    ODE.exists_tendsto_picardIterates_Icc hα hb.le hf_lip x₀
  obtain ⟨x'', _, _, _, huniq⟩ :=
    ODE.existsUnique_solvesCaputoIVPOn_Icc hα hb.le hf_lip x₀
  have hxx' : EqOn x x' (Icc 0 b) := fun t ht ↦
    (huniq x hx_cont hx0 hx_vol ht).trans (huniq x' hx'_cont hx'0 hx'_vol ht).symm
  let P : (ℝ → ℝ) → (ℝ → ℝ) := fun y t ↦ x₀ + riemannLiouvilleIntegral α 0 (f ∘ y) t
  let y : ℕ → ℝ → ℝ := fun n ↦ P^[n] (fun _ ↦ x₀)
  have hy_tend : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 b, |y n t - x t| < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hpic (fun _ ↦ x₀) continuousOn_const ε hε
    exact ⟨N, fun n hn t ht ↦ by rw [hxx' ht]; exact hN n hn t ht⟩
  have hy_cont : ∀ n : ℕ, ContinuousOn (y n) (Icc 0 b) := by
    intro n
    induction n with
    | zero => exact continuousOn_const
    | succ n ih =>
      rw [show y (n + 1) = P (y n) from Function.iterate_succ_apply' P n _]
      exact continuousOn_const.add
        (continuousOn_riemannLiouvilleIntegral hα hb.le (hf_cont.comp_continuousOn ih))
  let z : ℕ → C(Icc 0 b, ℝ) := fun n ↦
    ⟨fun t ↦ y n t.1, (hy_cont n).comp_continuous continuous_subtype_val Subtype.prop⟩
  let z_x : C(Icc 0 b, ℝ) :=
    ⟨fun t ↦ x t.1, hx_cont.comp_continuous continuous_subtype_val Subtype.prop⟩
  have hz_tend : Tendsto z atTop (𝓝 z_x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hy_tend (ε / 2) (by linarith)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [ContinuousMap.dist_lt_iff hε]
    intro t
    exact (hN n hn t.1 t.2).trans (by linarith)
  let w : ℕ → C(Icc 0 b, ℝ) := Nat.rec 0 fun n wn ↦
    wOp hα hα1 hb (f x₀) hg_cont hM₁ hg_bd (z n) wn
  have hy_rep : ∀ n : ℕ, ∀ t ∈ Icc 0 b,
      y n t = x₀ + ∫ s in Ioo 0 t, s ^ (α - 1) * extC hb (w n) s := by
    intro n
    induction n with
    | zero => intro t _; simp [y, w, extC]
    | succ n ih =>
      rw [show y (n + 1) = fun t ↦ x₀ + riemannLiouvilleIntegral α 0 (f ∘ y n) t from
        Function.iterate_succ_apply' P n _]
      exact picard_repr_step hα hα1 hb hf_deriv hg_cont hM₁ hg_bd x₀ (hy_cont n) (z n) (w n)
        (fun _ _ ↦ rfl) ih
  let Cα : ℝ := (2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ α / α + Real.Gamma α)
  have hCα_pos : 0 < Cα := by dsimp [Cα]; positivity
  let Klam : ℝ := max (2 * (M₁ / Real.Gamma α) * Cα) 1
  have hKlam_ge : 1 ≤ Klam := le_max_right _ _
  have hKlam_pos : 0 < Klam := lt_of_lt_of_le zero_lt_one hKlam_ge
  let lam : ℝ := Klam ^ (1 / α)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hKlam_pos _
  have hlam_bd : (M₁ / Real.Gamma α) * Cα * lam ^ (-α) ≤ 1 / 2 := by
    have hpow : lam ^ (-α) = Klam⁻¹ := by
      dsimp [lam]
      rw [← Real.rpow_mul hKlam_pos.le,
        (show (1 / α) * (-α) = -1 by field_simp [hα.ne']), Real.rpow_neg_one]
    rw [hpow]
    have h2 : 2 * (M₁ / Real.Gamma α) * Cα ≤ Klam := le_max_left _ _
    have hdiv : (M₁ / Real.Gamma α) * Cα * Klam⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hKlam_pos]
      linarith
    exact hdiv
  let v : ℕ → C(Icc 0 b, ℝ) := fun n ↦ bUnscale lam (w n)
  let B : ℝ := 2 * (|f x₀| / Real.Gamma α)
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hv_bd : ∀ n : ℕ, ‖v n‖ ≤ B := by
    intro n
    induction n with
    | zero =>
      dsimp [v, w]
      have hz0 : bUnscale lam (0 : C(Icc 0 b, ℝ)) = 0 := by ext t; simp
      rw [hz0, norm_zero]
      exact hB_nn
    | succ n ih =>
      have hv_eq : v (n + 1) =
          bUnscale lam (wOp hα hα1 hb (f x₀) hg_cont hM₁ hg_bd (z n) (bScale lam (v n))) := by
        dsimp [v, w]
        rw [bScale_unscale]
      rw [hv_eq]
      have hnb := norm_bUnscale_wOp_bScale_le hα hα1 hb hlam_pos (f x₀) hg_cont hM₁ hg_bd
        hlam_bd (z n) (v n)
      linarith [show |f x₀| / Real.Gamma α + (1 / 2 : ℝ) * B = B by dsimp [B]; ring]
  let Kw : ℝ := Real.exp (lam * b) * B
  have hKw_nn : 0 ≤ Kw := mul_nonneg (Real.exp_pos _).le hB_nn
  have hw_bd : ∀ n : ℕ, ‖w n‖ ≤ Kw := by
    intro n
    have hwn : w n = bScale lam (v n) := (bScale_unscale lam (w n)).symm
    rw [hwn, ContinuousMap.norm_le _ hKw_nn]
    intro t
    rw [bScale_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (lam * t.1) ≤ Real.exp (lam * b) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hlam_pos.le)
    have hvt : |v n t| ≤ B := (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm (v n) t).trans
      (hv_bd n)
    exact mul_le_mul hexp hvt (abs_nonneg _) (Real.exp_pos _).le
  let Φ : C(Icc 0 b, ℝ) → C(Icc 0 b, ℝ) → C(Icc 0 b, ℝ) := fun ζ u ↦
    bUnscale lam (wOp hα hα1 hb (f x₀) hg_cont hM₁ hg_bd ζ (bScale lam u))
  have hC : ContractingWith (1 / 2 : ℝ≥0) (Φ z_x) :=
    contractingWith_bUnscale_wOp hα hα1 hb hlam_pos (f x₀) hg_cont hM₁ hg_bd hlam_bd z_x
  let v_star : C(Icc 0 b, ℝ) := hC.fixedPoint (Φ z_x)
  have hv_fix : Φ z_x v_star = v_star := hC.fixedPoint_isFixedPt
  let w_star : C(Icc 0 b, ℝ) := bScale lam v_star
  let ε_seq : ℕ → ℝ := fun n ↦ dist (Φ (z n) (v n)) (Φ z_x (v n))
  have hε_tend : Tendsto ε_seq atTop (𝓝 0) := by
    let Iβ0 : ℝ := ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1)
    have hIβ0_nn : 0 ≤ Iβ0 := setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦
      mul_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _).le
        (Real.rpow_pos_of_pos hτ.1 _).le
    let C0 : ℝ := (b ^ α / Real.Gamma α) * Iβ0 * Kw
    have hC0_nn : 0 ≤ C0 := mul_nonneg (mul_nonneg (by positivity) hIβ0_nn) hKw_nn
    let R0 : ℝ := ‖z_x‖ + 1
    have huc : UniformContinuousOn g (Icc (-R0) R0) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (C0 + 1)) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz_tend (min δ 1) (lt_min hδ_pos zero_lt_one)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist_n : dist (z n) z_x < min δ 1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg,
      ContinuousMap.dist_lt_iff hε]
    intro t
    have hdiff_t : |Φ (z n) (v n) t - Φ z_x (v n) t| =
        Real.exp (-(lam * t.1)) * ((t.1 ^ α / Real.Gamma α) *
          |∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
            (g (extC hb (z n) (t.1 * τ)) - g (extC hb z_x (t.1 * τ))) *
            extC hb (w n) (t.1 * τ)|) := by
      have hker_int : ∀ ζ : C(Icc 0 b, ℝ), IntegrableOn
          (fun τ : ℝ ↦ (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
            g (extC hb ζ (t.1 * τ)) * extC hb (w n) (t.1 * τ)) (Ioo 0 1) := by
        intro ζ
        refine ((integrableOn_beta_kernel_Ioo_one hα hα1).const_mul (M₁ * Kw)).mono' ?_ ?_
        · have hgz : Continuous (fun τ : ℝ ↦ g (extC hb ζ (t.1 * τ))) :=
            hg_cont.comp ((continuous_extC hb ζ).comp (continuous_const.mul continuous_id))
          have hcw : Continuous (fun τ : ℝ ↦ extC hb (w n) (t.1 * τ)) :=
            (continuous_extC hb (w n)).comp (continuous_const.mul continuous_id)
          refine (((((continuousOn_const.sub continuousOn_id).rpow_const
            fun τ (hτ : τ ∈ Ioo 0 1) ↦ Or.inl (sub_pos.mpr hτ.2).ne').mul
            (continuousOn_id.rpow_const fun τ (hτ : τ ∈ Ioo 0 1) ↦ Or.inl hτ.1.ne')).mul
            hgz.continuousOn).mul hcw.continuousOn).aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          have hp1 : 0 ≤ (1 - τ) ^ (α - 1) := (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _).le
          have hp2 : 0 ≤ τ ^ (α - 1) := (Real.rpow_pos_of_pos hτ.1 _).le
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hp1, abs_of_nonneg hp2]
          calc (1 - τ) ^ (α - 1) * τ ^ (α - 1) * |g (extC hb ζ (t.1 * τ))| *
                  |extC hb (w n) (t.1 * τ)|
              ≤ (1 - τ) ^ (α - 1) * τ ^ (α - 1) * M₁ * Kw := by
                gcongr
                · exact hg_bd _
                · exact (abs_extC_le hb (w n) _).trans (hw_bd n)
            _ = (M₁ * Kw) * ((1 - τ) ^ (α - 1) * τ ^ (α - 1)) := by ring
      dsimp [Φ, v]
      rw [bScale_unscale]
      rw [← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, ← integral_sub (hker_int _) (hker_int _),
        abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (div_nonneg (Real.rpow_nonneg t.2.1 _) hG.le)]
      congr 3
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by ring
    have hint_bd : |∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
          (g (extC hb (z n) (t.1 * τ)) - g (extC hb z_x (t.1 * τ))) * extC hb (w n) (t.1 * τ)| ≤
        ((ε / (C0 + 1)) * Kw) * Iβ0 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le
        ((integrableOn_beta_kernel_Ioo_one hα hα1).const_mul ((ε / (C0 + 1)) * Kw)) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hmem : t.1 * τ ∈ Icc 0 b :=
          ⟨mul_nonneg t.2.1 hτ.1.le, (mul_le_of_le_one_right t.2.1 hτ.2.le).trans t.2.2⟩
        have hz_x_mem : extC hb z_x (t.1 * τ) ∈ Icc (-R0) R0 := by
          have hab : |extC hb z_x (t.1 * τ)| ≤ R0 :=
            (abs_extC_le hb z_x _).trans (by linarith)
          exact abs_le.mp hab
        have hz_n_mem : extC hb (z n) (t.1 * τ) ∈ Icc (-R0) R0 := by
          have hdiff : |extC hb (z n) (t.1 * τ) - extC hb z_x (t.1 * τ)| < min δ 1 := by
            rw [extC_of_mem hb (z n) hmem, extC_of_mem hb z_x hmem, ← Real.dist_eq]
            exact (ContinuousMap.dist_apply_le_dist (f := z n) (g := z_x) ⟨t.1 * τ, hmem⟩).trans_lt
              hdist_n
          have h1 : |extC hb (z n) (t.1 * τ) - extC hb z_x (t.1 * τ)| ≤ 1 :=
            hdiff.le.trans (min_le_right _ _)
          have h2 : |extC hb z_x (t.1 * τ)| ≤ ‖z_x‖ := abs_extC_le hb z_x _
          have hab : |extC hb (z n) (t.1 * τ)| ≤ R0 := by
            calc |extC hb (z n) (t.1 * τ)|
                = |(extC hb (z n) (t.1 * τ) - extC hb z_x (t.1 * τ)) + extC hb z_x (t.1 * τ)| := by
                  ring_nf
              _ ≤ |extC hb (z n) (t.1 * τ) - extC hb z_x (t.1 * τ)| + |extC hb z_x (t.1 * τ)| :=
                  abs_add_le _ _
              _ ≤ 1 + ‖z_x‖ := add_le_add h1 h2
              _ = R0 := by ring
          exact abs_le.mp hab
        have hg_lt : |g (extC hb (z n) (t.1 * τ)) - g (extC hb z_x (t.1 * τ))| < ε / (C0 + 1) := by
          rw [← Real.dist_eq]
          refine hδ _ hz_n_mem _ hz_x_mem ?_
          rw [Real.dist_eq, extC_of_mem hb (z n) hmem, extC_of_mem hb z_x hmem, ← Real.dist_eq]
          exact (ContinuousMap.dist_apply_le_dist (f := z n) (g := z_x) ⟨t.1 * τ, hmem⟩).trans_lt
            (hdist_n.trans_le (min_le_left _ _))
        have hp1 : 0 ≤ (1 - τ) ^ (α - 1) := (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _).le
        have hp2 : 0 ≤ τ ^ (α - 1) := (Real.rpow_pos_of_pos hτ.1 _).le
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hp1, abs_of_nonneg hp2]
        calc (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
                |g (extC hb (z n) (t.1 * τ)) - g (extC hb z_x (t.1 * τ))| *
                |extC hb (w n) (t.1 * τ)|
            ≤ (1 - τ) ^ (α - 1) * τ ^ (α - 1) * (ε / (C0 + 1)) *
                |extC hb (w n) (t.1 * τ)| := by gcongr
          _ ≤ (1 - τ) ^ (α - 1) * τ ^ (α - 1) * (ε / (C0 + 1)) * Kw := by
              gcongr
              exact (abs_extC_le hb (w n) _).trans (hw_bd n)
          _ = ((ε / (C0 + 1)) * Kw) * ((1 - τ) ^ (α - 1) * τ ^ (α - 1)) := by ring
      · rw [integral_const_mul]
    rw [Real.dist_eq, hdiff_t]
    have hexp_le : Real.exp (-(lam * t.1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam_pos.le t.2.1))
    have hpow_le : t.1 ^ α ≤ b ^ α := Real.rpow_le_rpow t.2.1 t.2.2 hα.le
    calc Real.exp (-(lam * t.1)) * ((t.1 ^ α / Real.Gamma α) *
            |∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
              (g (extC hb (z n) (t.1 * τ)) - g (extC hb z_x (t.1 * τ))) *
              extC hb (w n) (t.1 * τ)|)
        ≤ 1 * ((t.1 ^ α / Real.Gamma α) *
            |∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
              (g (extC hb (z n) (t.1 * τ)) - g (extC hb z_x (t.1 * τ))) *
              extC hb (w n) (t.1 * τ)|) :=
          mul_le_mul_of_nonneg_right hexp_le
            (mul_nonneg (div_nonneg (Real.rpow_nonneg t.2.1 _) hG.le) (abs_nonneg _))
      _ ≤ 1 * ((b ^ α / Real.Gamma α) * (((ε / (C0 + 1)) * Kw) * Iβ0)) := by gcongr
      _ = C0 * (ε / (C0 + 1)) := by dsimp [C0]; ring
      _ < (C0 + 1) * (ε / (C0 + 1)) := mul_lt_mul_of_pos_right (lt_add_one C0) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hv_tend : Tendsto v atTop (𝓝 v_star) := by
    rw [tendsto_iff_dist_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hε_tend (ε / 4) (by positivity)
    have hk_tend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * dist (v N₁) v_star) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const (dist (v N₁) v_star)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hk_tend (ε / 2) (by positivity)
    refine ⟨N₁ + N₂, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hN₂_k : (1 / 2 : ℝ) ^ (N₂ + k) * dist (v N₁) v_star < ε / 2 := by
      have hk := hN₂ (N₂ + k) (Nat.le_add_right N₂ k)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) dist_nonneg)] at hk
    have hstep : ∀ m : ℕ, dist (v (m + 1)) v_star ≤ ε_seq m + (1 / 2 : ℝ) * dist (v m) v_star := by
      intro m
      have hvm1 : v (m + 1) = Φ (z m) (v m) := by dsimp [v, w, Φ]; rw [bScale_unscale]
      calc dist (v (m + 1)) v_star
          = dist (Φ (z m) (v m)) (Φ z_x v_star) := by rw [hvm1, hv_fix]
        _ ≤ dist (Φ (z m) (v m)) (Φ z_x (v m)) + dist (Φ z_x (v m)) (Φ z_x v_star) :=
            dist_triangle _ _ _
        _ ≤ ε_seq m + (1 / 2 : ℝ) * dist (v m) v_star := by
            gcongr
            simpa using hC.2.dist_le_mul (v m) v_star
    have hind : ∀ j : ℕ, dist (v (N₁ + j)) v_star ≤
        ε / 2 * (1 - (1 / 2 : ℝ) ^ j) + (1 / 2 : ℝ) ^ j * dist (v N₁) v_star := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hε_bd : ε_seq (N₁ + j) < ε / 4 := by
          have h1 := hN₁ (N₁ + j) (Nat.le_add_right N₁ j)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
        calc dist (v (N₁ + (j + 1))) v_star
            = dist (v ((N₁ + j) + 1)) v_star := by ring_nf
          _ ≤ ε_seq (N₁ + j) + (1 / 2 : ℝ) * dist (v (N₁ + j)) v_star := hstep (N₁ + j)
          _ ≤ ε / 4 + (1 / 2 : ℝ) *
                (ε / 2 * (1 - (1 / 2 : ℝ) ^ j) + (1 / 2 : ℝ) ^ j * dist (v N₁) v_star) := by
              gcongr
          _ = ε / 2 * (1 - (1 / 2 : ℝ) ^ (j + 1)) + (1 / 2 : ℝ) ^ (j + 1) * dist (v N₁) v_star :=
              by ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N₂ + k) := by positivity
    calc dist (v (N₁ + N₂ + k)) v_star
        = dist (v (N₁ + (N₂ + k))) v_star := by ring_nf
      _ ≤ ε / 2 * (1 - (1 / 2 : ℝ) ^ (N₂ + k)) + (1 / 2 : ℝ) ^ (N₂ + k) * dist (v N₁) v_star :=
          hind (N₂ + k)
      _ ≤ ε / 2 * 1 + (1 / 2 : ℝ) ^ (N₂ + k) * dist (v N₁) v_star := by gcongr; linarith
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  have hw_tend : Tendsto w atTop (𝓝 w_star) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv_tend (ε / Real.exp (lam * b))
      (div_pos hε (Real.exp_pos _))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [ContinuousMap.dist_lt_iff hε]
    intro t
    have hwn : w n = bScale lam (v n) := (bScale_unscale lam (w n)).symm
    rw [hwn, show w_star = bScale lam v_star from rfl, Real.dist_eq, bScale_apply, bScale_apply,
      ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (lam * t.1) ≤ Real.exp (lam * b) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hlam_pos.le)
    have hpt : |v n t - v_star t| < ε / Real.exp (lam * b) := by
      rw [← Real.dist_eq]
      exact (ContinuousMap.dist_apply_le_dist (f := v n) (g := v_star) t).trans_lt (hN n hn)
    calc Real.exp (lam * t.1) * |v n t - v_star t|
        < Real.exp (lam * b) * (ε / Real.exp (lam * b)) := by
          exact (mul_le_mul_of_nonneg_right hexp (abs_nonneg _)).trans_lt
            (mul_lt_mul_of_pos_left hpt (Real.exp_pos _))
      _ = ε := mul_div_cancel₀ ε (Real.exp_pos _).ne'
  have hx_rep : ∀ t ∈ Icc 0 b,
      x t = x₀ + ∫ s in Ioo 0 t, s ^ (α - 1) * extC hb w_star s := by
    intro t ht
    have hlhs : Tendsto (fun n ↦ y n t) atTop (𝓝 (x t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hy_tend ε hε
      exact ⟨N, fun n hn ↦ hN n hn t ht⟩
    have hrhs : Tendsto (fun n ↦ x₀ + ∫ s in Ioo 0 t, s ^ (α - 1) * extC hb (w n) s) atTop
        (𝓝 (x₀ + ∫ s in Ioo 0 t, s ^ (α - 1) * extC hb w_star s)) := by
      refine tendsto_const_nhds.add ?_
      refine tendsto_integral_of_dominated_convergence (fun s : ℝ ↦ Kw * s ^ (α - 1))
        ?_ ((integrableOn_rpow_sub_one_Ioo hα ht.1).const_mul Kw) ?_ ?_
      · intro n
        exact ((continuousOn_id.rpow_const fun s (hs : s ∈ Ioo 0 t) ↦ Or.inl hs.1.ne').mul
          (continuous_extC hb (w n)).continuousOn).aestronglyMeasurable measurableSet_Ioo
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs_nn : 0 ≤ s ^ (α - 1) := (Real.rpow_pos_of_pos hs.1 _).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs_nn]
        calc s ^ (α - 1) * |extC hb (w n) s| ≤ s ^ (α - 1) * Kw :=
              mul_le_mul_of_nonneg_left ((abs_extC_le hb (w n) s).trans (hw_bd n)) hs_nn
          _ = Kw * s ^ (α - 1) := by ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs_cc : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        refine tendsto_const_nhds.mul ?_
        rw [extC_of_mem hb w_star hs_cc]
        simp_rw [extC_of_mem hb _ hs_cc]
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw_tend ε hε
        exact ⟨N, fun n hn ↦
          (ContinuousMap.dist_apply_le_dist (f := w n) (g := w_star) ⟨s, hs_cc⟩).trans_lt
            (hN n hn)⟩
    have hev : (fun n ↦ y n t) =
        (fun n ↦ x₀ + ∫ s in Ioo 0 t, s ^ (α - 1) * extC hb (w n) s) := by
      ext n; exact hy_rep n t ht
    exact tendsto_nhds_unique hlhs (hev ▸ hrhs)
  let dx_fun : ℝ → ℝ := fun s ↦ s ^ (α - 1) * extC hb w_star s
  have hdx_int : IntegrableOn dx_fun (Ioo 0 b) := by
    refine ((integrableOn_rpow_sub_one_Ioo hα hb.le).const_mul ‖w_star‖).mono' ?_ ?_
    · refine ((continuousOn_id.rpow_const fun s (hs : s ∈ Ioo 0 b) ↦ Or.inl hs.1.ne').mul
        (continuous_extC hb w_star).continuousOn).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs_nn : 0 ≤ s ^ (α - 1) := (Real.rpow_pos_of_pos hs.1 _).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs_nn]
      calc s ^ (α - 1) * |extC hb w_star s| ≤ s ^ (α - 1) * ‖w_star‖ :=
            mul_le_mul_of_nonneg_left (abs_extC_le hb w_star s) hs_nn
        _ = ‖w_star‖ * s ^ (α - 1) := by ring
  have hdx_ii : IntervalIntegrable dx_fun volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
      (hdx_int.congr_set_ae Ioo_ae_eq_Ioc.symm)
  have hx_deriv : ∀ s ∈ Ioo 0 b, HasDerivAt x (dx_fun s) s := by
    intro s hs
    have hX_deriv : HasDerivAt (fun t ↦ x₀ + ∫ r in (0 : ℝ)..t, dx_fun r) (dx_fun s) s := by
      have h_cont_oi : ContinuousOn dx_fun (Ioi 0) :=
        (continuousOn_id.rpow_const fun r (hr : r ∈ Ioi 0) ↦ Or.inl (mem_Ioi.mp hr).ne').mul
          (continuous_extC hb w_star).continuousOn
      have h_int_s : IntervalIntegrable dx_fun volume 0 s :=
        hdx_ii.mono_set
          (by rw [uIcc_of_le hs.1.le, uIcc_of_le hb.le]; exact Icc_subset_Icc_right hs.2.le)
      have h_meas : StronglyMeasurableAtFilter dx_fun (𝓝 s) volume :=
        ⟨Ioi 0, isOpen_Ioi.mem_nhds hs.1, h_cont_oi.aestronglyMeasurable measurableSet_Ioi⟩
      have h_ca : ContinuousAt dx_fun s := h_cont_oi.continuousAt (isOpen_Ioi.mem_nhds hs.1)
      exact (intervalIntegral.integral_hasDerivAt_right h_int_s h_meas h_ca).const_add x₀
    refine hX_deriv.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    rw [hx_rep t (Ioo_subset_Icc_self ht), intervalIntegral.integral_of_le ht.1.le,
      integral_Ioc_eq_integral_Ioo]
  have hx_c1 : ContDiffOn ℝ 1 x (Ioo 0 b) := by
    intro s hs
    have h_cont_oi : ContinuousOn dx_fun (Ioi 0) :=
      (continuousOn_id.rpow_const fun r (hr : r ∈ Ioi 0) ↦ Or.inl (mem_Ioi.mp hr).ne').mul
        (continuous_extC hb w_star).continuousOn
    have h_cont_clm : ContinuousOn (fun r ↦ dx_fun r • ContinuousLinearMap.id ℝ ℝ) (Ioo 0 b) :=
      (h_cont_oi.mono Ioo_subset_Ioi_self).smul continuousOn_const
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) + 1 : ℕ) from rfl]
    refine (contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨fun r ↦ dx_fun r • ContinuousLinearMap.id ℝ ℝ,
        ⟨Ioo 0 b, isOpen_Ioo.mem_nhds hs, fun r hr ↦
          (hx_deriv r hr).hasFDerivAt.congr_fderiv (by ext; simp)⟩,
        contDiffAt_zero.mpr ⟨Ioo 0 b, isOpen_Ioo.mem_nhds hs, h_cont_clm⟩⟩).contDiffWithinAt
  have hx_bd : ∀ s ∈ Ioo 0 b, |deriv x s| ≤ ‖w_star‖ * s ^ (α - 1) := by
    intro s hs
    have hs_nn : 0 ≤ s ^ (α - 1) := (Real.rpow_pos_of_pos hs.1 _).le
    rw [(hx_deriv s hs).deriv]
    dsimp [dx_fun]
    rw [abs_mul, abs_of_nonneg hs_nn, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_extC_le hb w_star s) hs_nn
  let C_x : ℝ → ℝ := fun s ↦ (Real.Gamma (1 - α))⁻¹ *
    ∫ τ in Ioo 0 1, (1 - τ) ^ (-α) * τ ^ (α - 1) * extC hb w_star (s * τ)
  have hCx_cont : Continuous C_x := by
    refine continuous_const.mul ?_
    refine continuous_of_dominated
      (bound := fun τ ↦ ‖w_star‖ * ((1 - τ) ^ (-α) * τ ^ (α - 1))) ?_ ?_ ?_ ?_
    · intro s
      have hcw : Continuous (fun τ : ℝ ↦ extC hb w_star (s * τ)) :=
        (continuous_extC hb w_star).comp (continuous_const.mul continuous_id)
      refine ((((continuousOn_const.sub continuousOn_id).rpow_const
        fun τ (hτ : τ ∈ Ioo 0 1) ↦ Or.inl (sub_pos.mpr hτ.2).ne').mul
        (continuousOn_id.rpow_const fun τ (hτ : τ ∈ Ioo 0 1) ↦ Or.inl hτ.1.ne')).mul
        hcw.continuousOn).aestronglyMeasurable measurableSet_Ioo
    · intro s
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hp1 : 0 ≤ (1 - τ) ^ (-α) := (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _).le
      have hp2 : 0 ≤ τ ^ (α - 1) := (Real.rpow_pos_of_pos hτ.1 _).le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp1, abs_of_nonneg hp2]
      calc (1 - τ) ^ (-α) * τ ^ (α - 1) * |extC hb w_star (s * τ)|
          ≤ (1 - τ) ^ (-α) * τ ^ (α - 1) * ‖w_star‖ :=
            mul_le_mul_of_nonneg_left (abs_extC_le hb w_star _) (mul_nonneg hp1 hp2)
        _ = ‖w_star‖ * ((1 - τ) ^ (-α) * τ ^ (α - 1)) := by ring
    · exact (integrableOn_rl_beta_kernel_Ioo_one hα hα1).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
      exact continuous_const.mul
        ((continuous_extC hb w_star).comp (continuous_id.mul continuous_const))
  have hcap_eq_Cx : ∀ s ∈ Ioo 0 b, caputoDeriv α 0 x s = C_x s := by
    intro s hs
    have hsub : Ioo 0 s ⊆ Ioo 0 b := Ioo_subset_Ioo_right hs.2.le
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
    have hpull : ∫ r in Ioo 0 s, ((s - r) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv x r =
        (Real.Gamma (1 - α))⁻¹ * ∫ r in Ioo 0 s, (s - r) ^ (-α) * dx_fun r := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [smul_eq_mul, (hx_deriv r (hsub hr)).deriv, show (1 - α - 1 : ℝ) = -α by ring]
      ring
    rw [hpull]
    congr 1
    rw [integral_Ioo_eq_mul_integral_Ioo_one hs.1, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
    have hstau : 0 < s * τ := mul_pos hs.1 hτ.1
    dsimp [dx_fun]
    rw [show s - s * τ = s * (1 - τ) by ring, Real.mul_rpow hs.1.le h1τ.le,
      Real.mul_rpow hs.1.le hτ.1.le]
    have hspow : s * (s ^ (-α) * s ^ (α - 1)) = 1 := by
      nth_rw 1 [← Real.rpow_one s]
      rw [← Real.rpow_add hs.1, ← Real.rpow_add hs.1,
        show (1 : ℝ) + (-α + (α - 1)) = 0 by ring, Real.rpow_zero]
    calc s * ((s ^ (-α) * (1 - τ) ^ (-α)) *
            (s ^ (α - 1) * τ ^ (α - 1) * extC hb w_star (s * τ)))
        = (s * (s ^ (-α) * s ^ (α - 1))) *
            ((1 - τ) ^ (-α) * τ ^ (α - 1) * extC hb w_star (s * τ)) := by ring
      _ = (1 - τ) ^ (-α) * τ ^ (α - 1) * extC hb w_star (s * τ) := by rw [hspow, one_mul]
  have hrl_eq : ∀ t ∈ Ioo 0 b,
      riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ x s - x₀) t = ∫ s in Ioo 0 t, C_x s := by
    intro t ht
    have hsub_t : Ioo 0 t ⊆ Ioo 0 b := Ioo_subset_Ioo_right ht.2.le
    have hdx_cont_t : ContinuousOn dx_fun (Ioo 0 t) :=
      (continuousOn_id.rpow_const fun r (hr : r ∈ Ioo 0 t) ↦ Or.inl hr.1.ne').mul
        (continuous_extC hb w_star).continuousOn
    have hdx_bd_t : ∀ r ∈ Ioo 0 t, |dx_fun r| ≤ ‖w_star‖ * r ^ (α - 1) := by
      intro r hr
      have hr_nn : 0 ≤ r ^ (α - 1) := (Real.rpow_pos_of_pos hr.1 _).le
      dsimp [dx_fun]
      rw [abs_mul, abs_of_nonneg hr_nn, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_extC_le hb w_star r) hr_nn
    have hlhs : riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ x s - x₀) t =
        (Real.Gamma (1 - α))⁻¹ *
          ∫ r in Ioo 0 t, dx_fun r * ((t - r) ^ (1 - α) / (1 - α)) := by
      rw [riemannLiouvilleIntegral_def]
      have hcongr : ∫ s in Ioo 0 t, ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • (x s - x₀) =
          (Real.Gamma (1 - α))⁻¹ * ∫ s in Ioo 0 t, (t - s) ^ (-α) * ∫ r in Ioo 0 s, dx_fun r := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hs_cc : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
        rw [smul_eq_mul, hx_rep s hs_cc, add_sub_cancel_left, show (1 - α - 1 : ℝ) = -α by ring]
        ring
      rw [hcongr]
      congr 1
      exact (fubini_sub_rpow_left (p := -α) (by linarith) hα ht.1 (norm_nonneg w_star)
        hdx_cont_t hdx_bd_t).trans (by simp [show -α + 1 = 1 - α by ring])
    have hrhs : ∫ s in Ioo 0 t, C_x s =
        (Real.Gamma (1 - α))⁻¹ *
          ∫ r in Ioo 0 t, dx_fun r * ((t - r) ^ (1 - α) / (1 - α)) := by
      have hcongr : ∫ s in Ioo 0 t, C_x s =
          (Real.Gamma (1 - α))⁻¹ *
            ∫ s in Ioo 0 t, ∫ r in Ioo 0 s, (s - r) ^ (-α) * dx_fun r := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [← hcap_eq_Cx s (hsub_t hs), caputoDeriv_def, riemannLiouvilleIntegral_def,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        rw [smul_eq_mul, (hx_deriv r (hsub_t ⟨hr.1, hr.2.trans hs.2⟩)).deriv,
          show (1 - α - 1 : ℝ) = -α by ring]
        ring
      rw [hcongr]
      congr 1
      exact (fubini_sub_rpow_right (p := -α) (by linarith) hα ht.1 (norm_nonneg w_star)
        hdx_cont_t hdx_bd_t).trans (by simp [show -α + 1 = 1 - α by ring])
    exact hlhs.trans hrhs.symm
  have hcap_f : ∀ t ∈ Ioo 0 b, caputoDeriv α 0 x t = f (x t) := by
    intro t ht
    have hsol_b : ODE.SolvesCaputoIVPOn α f x₀ b x :=
      ⟨hx_cont.mono Ico_subset_Icc_self, hx0, fun s hs ↦ hx_vol s (Ico_subset_Icc_self hs)⟩
    have hrl_deriv := ODE.riemannLiouvilleDeriv_sub_eq_of_solvesCaputoIVPOn_of_continuousOn
      hα hα1 hsol_b (hf_cont.comp_continuousOn (hx_cont.mono Ico_subset_Icc_self)) ht
    have hC_deriv : HasDerivAt (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, C_x s) (C_x t) t := by
      have h_ii : IntervalIntegrable C_x volume 0 t :=
        (hCx_cont.continuousOn.intervalIntegrable)
      exact intervalIntegral.integral_hasDerivAt_right h_ii
        ⟨univ, Filter.univ_mem, hCx_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self⟩
        hCx_cont.continuousAt
    have hrl_hasDeriv : HasDerivAt (riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ x s - x₀))
        (C_x t) t := by
      refine hC_deriv.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
      rw [hrl_eq y hy, intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
    rw [hcap_eq_Cx t ht, ← hrl_hasDeriv.deriv, ← riemannLiouvilleDeriv_def]
    exact hrl_deriv
  exact ⟨‖w_star‖, norm_nonneg _, hx_c1, hx_bd, hcap_f⟩

end Papers.arxiv_2411_05235

end
