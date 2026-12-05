module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Bonet, "Ces\`aro operators on the
   space of analytic functions with logarithmic growth", arXiv:2409.11371,
   https://arxiv.org/abs/2409.11371v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11371.CesaroIntegrals
public import Papers.arxiv_2409_11371.CesaroOperator
public import Papers.arxiv_2409_11371.DiscHolomorphic
public import Papers.arxiv_2409_11371.LogGrowthSpace
public import Papers.arxiv_2409_11371.WeightedSpaces

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuity and Step Non-Invariance of the Cesàro Operator on $VH(\mathbb{D})$

This module formalizes Proposition 2.2 (`continuity`) of José Bonet's *Cesàro operators on the
space of analytic functions with logarithmic growth* (`arXiv:2409.11371`) under standard Lean
axioms: the classical Cesàro operator $\mathsf{C} : VH(\mathbb{D}) \to VH(\mathbb{D})$ is
continuous via $H_{v_{k+1}}^\infty \to H_{v_{k+2}}^\infty$, while for every $k \in \mathbb{N}$
it fails to act continuously on the step space $H_{v_{k+1}}^\infty$ (witnessed by
$(\log(1 - z))^{k+1}$).

## Main declarations

* `maxModulus_cesaroHolomorphicCLM_le`, `memWeightedInfty_cesaroLogStep`, `cesaroLogStepCLM`,
  `norm_cesaroLogStepCLM_le`: radial maximum modulus estimate and stepwise boundedness
  $\mathsf{C} : H_{v_{k+1}}^\infty \to H_{v_{k+2}}^\infty$.
* `cesaroLogCLM`, `toHolomorphicCLM_cesaroLogCLM`, `evalZeroCLM_cesaroLogCLM`:
  continuous action $\mathsf{C} : VH(\mathbb{D}) \to VH(\mathbb{D})$.
* `logOneSubPow`, `memWeightedInfty_logOneSubPow`, `not_memWeightedInfty_cesaro_logOneSubPow`,
  `not_continuous_cesaro_on_step`: failure of $\mathsf{C}$ to leave any step $H_{v_{k+1}}^\infty$
  invariant or act continuously on it.

## Source correspondence

* `main.tex`, Section 2:
  Proposition `continuity` (`cesaroLogCLM`, `not_continuous_cesaro_on_step`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11371

open Bornology Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped BigOperators ComplexOrder Interval NNReal Real

/-! ### Continuity of $\mathsf{C}$ on $VH(\mathbb{D})$ and non-invariance of steps -/

section CesaroOnLogGrowth

/-- Maximum-modulus growth estimate for the classical Cesàro operator: for any
$f \in H(\mathbb{D})$ and $0 < r < 1$,
$M_\infty(\mathsf{C} f, r) \le M_\infty(f, r)\,\frac{-\log(1 - r)}{r}$. -/
theorem maxModulus_cesaroHolomorphicCLM_le (f : HolomorphicOnDisc) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    maxModulus (cesaroHolomorphicCLM f) r ≤ maxModulus f r * ((-Real.log (1 - r)) / r) := by
  refine (maxModulus_le_iff (cesaroHolomorphicCLM f) hr0.le hr1).mpr fun z hz ↦ ?_
  have hz1 : ‖z‖ < 1 := hz ▸ hr1
  rw [toFunC_cesaroHolomorphicCLM f hz1]
  have hcont_g : ContinuousOn (fun t : ℝ ↦ maxModulus f r * (1 - t * r)⁻¹) (Icc (0 : ℝ) 1) := by
    refine continuousOn_const.mul
      ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).inv₀ fun t ht ↦ ?_)
    dsimp
    nlinarith [ht.1, ht.2]
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ maxModulus f r * (1 - t * r)⁻¹) volume 0 1 :=
    hcont_g.intervalIntegrable_of_Icc zero_le_one
  have hle_int : ‖∫ t in (0 : ℝ)..1, toFunC f ((t : ℂ) * z) / (1 - (t : ℂ) * z)‖ ≤
      ∫ t in (0 : ℝ)..1, maxModulus f r * (1 - t * r)⁻¹ := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hint_g
    refine ae_of_all _ fun t ht ↦ ?_
    have htz_norm : ‖(t : ℂ) * z‖ = t * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, hz]
    have htz_le : ‖(t : ℂ) * z‖ ≤ r := by
      rw [htz_norm]
      exact mul_le_of_le_one_left hr0.le ht.2
    have hnum : ‖toFunC f ((t : ℂ) * z)‖ ≤ maxModulus f r :=
      norm_le_maxModulus_of_norm_le f htz_le hr1
    have hden_pos : 0 < 1 - t * r := by nlinarith [ht.1, ht.2]
    have hden_le : 1 - t * r ≤ ‖(1 : ℂ) - (t : ℂ) * z‖ := by
      have hsub := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z)
      rw [norm_one, htz_norm] at hsub
      exact hsub
    rw [norm_div]
    exact div_le_div₀ (maxModulus_nonneg f hr0.le hr1) hnum hden_pos hden_le
  have hint_val : ∫ t in (0 : ℝ)..1, (1 - t * r)⁻¹ = (-Real.log (1 - r)) / r := by
    let F : ℝ → ℝ := fun t ↦ -Real.log (1 - t * r) / r
    have hF_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F ((1 - t * r)⁻¹) t := fun t ht ↦ by
      have hpos : 0 < 1 - t * r := by nlinarith [ht.1, ht.2]
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s * r) (-r) t := by
        simpa using ((hasDerivAt_id t).mul_const r).const_sub 1
      have hlog := (hlin.log hpos.ne').neg.div_const r
      convert hlog using 1
      field_simp [hr0.ne', hpos.ne']
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t * r)⁻¹) volume 0 1 :=
      (ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
        fun t ht ↦ by dsimp; nlinarith [ht.1, ht.2]).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hF_deriv t (by simpa [uIcc_of_le zero_le_one] using ht)) hint1
    rw [hftc]
    dsimp [F]
    simp
  rw [intervalIntegral.integral_const_mul, hint_val] at hle_int
  exact hle_int

/-- Stepwise weighted growth bound for the classical Cesàro operator from $H_{v_{k+1}}^\infty$
to $H_{v_{k+2}}^\infty$. -/
theorem memWeightedInfty_cesaroLogStep (k : ℕ)
    (f : WeightedHolomorphicInfty (logWeight k)) :
    ∀ z : ℂ, ‖z‖ < 1 →
      logWeight (k + 1) ‖z‖ * ‖toFunC (cesaroHolomorphicCLM f.toHolomorphic) z‖ ≤
        (1 - Real.exp (-1))⁻¹ * ‖f‖ := by
  let r₀ : ℝ := 1 - Real.exp (-1)
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith [Real.exp_pos (-1 : ℝ)]
  have hge_bd : ∀ w : ℂ, r₀ ≤ ‖w‖ → ‖w‖ < 1 →
      logWeight (k + 1) ‖w‖ * ‖toFunC (cesaroHolomorphicCLM f.toHolomorphic) w‖ ≤ r₀⁻¹ * ‖f‖ := by
    intro w hw0 hw1
    have hw_pos : 0 < ‖w‖ := hr₀_pos.trans_le hw0
    have hw_nonneg : 0 ≤ ‖w‖ := hw_pos.le
    have hmax_c := (norm_le_maxModulus (cesaroHolomorphicCLM f.toHolomorphic) hw1).trans
      (maxModulus_cesaroHolomorphicCLM_le f.toHolomorphic hw_pos hw1)
    have hmax_f : maxModulus f.toHolomorphic ‖w‖ ≤ ‖f‖ / logWeight k ‖w‖ := by
      refine (maxModulus_le_iff f.toHolomorphic hw_nonneg hw1).mpr fun u hu ↦ ?_
      have hle := WeightedHolomorphicInfty.norm_toFunC_le_div_of_norm_le f (norm_nonneg u)
        (by rwa [hu]) le_rfl
      rwa [hu] at hle
    have hlog_pos : 0 < logWeight k ‖w‖ := logWeight_pos k hw1
    have hbase : logBaseWeight ‖w‖ = (-Real.log (1 - ‖w‖))⁻¹ :=
      logBaseWeight_eq_inv_neg_log_of_ge hw0 hw1
    have hlog_neg : Real.log (1 - ‖w‖) < 0 := Real.log_neg (by linarith) (by linarith)
    have hlog0 : Real.log (1 - ‖w‖) ≠ 0 := hlog_neg.ne
    have hmul_le : logWeight (k + 1) ‖w‖ * ‖toFunC (cesaroHolomorphicCLM f.toHolomorphic) w‖ ≤
        logWeight (k + 1) ‖w‖ *
          ((‖f‖ / logWeight k ‖w‖) * ((-Real.log (1 - ‖w‖)) / ‖w‖)) := by
      refine mul_le_mul_of_nonneg_left ?_ (logWeight_pos (k + 1) hw1).le
      exact hmax_c.trans (mul_le_mul_of_nonneg_right hmax_f
        (div_nonneg (by linarith) hw_nonneg))
    have hcancel : logWeight (k + 1) ‖w‖ *
        ((‖f‖ / logWeight k ‖w‖) * ((-Real.log (1 - ‖w‖)) / ‖w‖)) = ‖w‖⁻¹ * ‖f‖ := by
      rw [logWeight_succ, hbase]
      field_simp [hlog_pos.ne', hlog0, hw_pos.ne']
    rw [hcancel] at hmul_le
    exact hmul_le.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hr₀_pos hw0) (norm_nonneg f))
  have hr₀_max : maxModulus (cesaroHolomorphicCLM f.toHolomorphic) r₀ ≤ r₀⁻¹ * ‖f‖ := by
    refine (maxModulus_le_iff (cesaroHolomorphicCLM f.toHolomorphic) hr₀_pos.le hr₀_lt).mpr
      fun w hw ↦ ?_
    have hbd := hge_bd w hw.ge (hw ▸ hr₀_lt)
    have hwt : logWeight (k + 1) r₀ = 1 := by
      rw [logWeight_apply, logBaseWeight_eq_one_of_le (le_refl r₀), one_pow]
    rwa [hw, hwt, one_mul] at hbd
  intro z hz1
  rcases le_or_gt r₀ ‖z‖ with hz0 | hz0
  · exact hge_bd z hz0 hz1
  · have hnorm_z : ‖toFunC (cesaroHolomorphicCLM f.toHolomorphic) z‖ ≤ r₀⁻¹ * ‖f‖ :=
      (norm_le_maxModulus_of_norm_le _ hz0.le hr₀_lt).trans hr₀_max
    have hwt_le : logWeight (k + 1) ‖z‖ ≤ 1 := logWeight_le_one (k + 1) hz1
    calc logWeight (k + 1) ‖z‖ * ‖toFunC (cesaroHolomorphicCLM f.toHolomorphic) z‖
        ≤ 1 * (r₀⁻¹ * ‖f‖) :=
          mul_le_mul hwt_le hnorm_z (norm_nonneg _) zero_le_one
      _ = r₀⁻¹ * ‖f‖ := one_mul _

/-- Stepwise continuous linear action of the classical Cesàro operator
$\mathsf{C} : H_{v_{k+1}}^\infty \to H_{v_{k+2}}^\infty$. -/
noncomputable def cesaroLogStepCLM (k : ℕ) :
    WeightedHolomorphicInfty (logWeight k) →L[ℂ] WeightedHolomorphicInfty (logWeight (k + 1)) :=
  let toLin : WeightedHolomorphicInfty (logWeight k) →ₗ[ℂ]
      WeightedHolomorphicInfty (logWeight (k + 1)) :=
    { toFun := fun f ↦
        ⟨⟨cesaroHolomorphicCLM f.toHolomorphic,
          (mem_weightedInftySubmodule_iff (logWeight (k + 1))).mpr
            ((memWeightedInfty_iff).mpr ⟨(1 - Real.exp (-1))⁻¹ * ‖f‖,
              fun z hz ↦ memWeightedInfty_cesaroLogStep k f z hz⟩)⟩⟩
      map_add' := fun f g ↦ WeightedHolomorphicInfty.ext (by
        change cesaroHolomorphicCLM (f + g).toHolomorphic =
          cesaroHolomorphicCLM f.toHolomorphic + cesaroHolomorphicCLM g.toHolomorphic
        rw [WeightedHolomorphicInfty.toHolomorphic_add, map_add])
      map_smul' := fun c f ↦ WeightedHolomorphicInfty.ext (by
        change cesaroHolomorphicCLM (c • f).toHolomorphic =
          c • cesaroHolomorphicCLM f.toHolomorphic
        rw [WeightedHolomorphicInfty.toHolomorphic_smul, map_smul]) }
  LinearMap.mkContinuous toLin (1 - Real.exp (-1))⁻¹ fun f ↦
    (WeightedHolomorphicInfty.norm_le_iff).mpr fun z hz ↦ memWeightedInfty_cesaroLogStep k f z hz

/-- Compatibility of `cesaroLogStepCLM` with `cesaroHolomorphicCLM` in $H(\mathbb{D})$. -/
@[simp, grind =]
theorem cesaroLogStepCLM_apply_toHolomorphic (k : ℕ)
    (f : WeightedHolomorphicInfty (logWeight k)) :
    (cesaroLogStepCLM k f).toHolomorphic = cesaroHolomorphicCLM f.toHolomorphic := rfl

/-- Operator norm estimate for `cesaroLogStepCLM`:
$\|\mathsf{C} f\|_{v_{k+2}} \le (1 - e^{-1})^{-1} \|f\|_{v_{k+1}}$. -/
theorem norm_cesaroLogStepCLM_le (k : ℕ) (f : WeightedHolomorphicInfty (logWeight k)) :
    ‖cesaroLogStepCLM k f‖ ≤ ‖f‖ / (1 - Real.exp (-1)) := by
  rw [div_eq_inv_mul]
  exact (WeightedHolomorphicInfty.norm_le_iff).mpr fun z hz ↦
    memWeightedInfty_cesaroLogStep k f z hz

/-- The classical Cesàro operator $\mathsf{C} : VH(\mathbb{D}) \to VH(\mathbb{D})$ as a
continuous linear operator on the inductive-limit space $VH(\mathbb{D})$. -/
noncomputable def cesaroLogCLM : LogGrowthHolomorphic →L[ℂ] LogGrowthHolomorphic :=
  let hmem : ∀ f : LogGrowthHolomorphic,
      cesaroHolomorphicCLM f.toHolomorphic ∈ logGrowthSubmodule := fun f ↦ by
    obtain ⟨k, hk⟩ := mem_logGrowthSubmodule_iff.mp f.toSubtype.2
    exact mem_logGrowthSubmodule_iff.mpr ⟨k + 1,
      (cesaroLogStepCLM k ⟨⟨f.toHolomorphic,
        (mem_weightedInftySubmodule_iff (logWeight k)).mpr hk⟩⟩).toSubtype.2⟩
  let toLin : LogGrowthHolomorphic →ₗ[ℂ] LogGrowthHolomorphic :=
    { toFun := fun f ↦ ⟨⟨cesaroHolomorphicCLM f.toHolomorphic, hmem f⟩⟩
      map_add' := fun f g ↦ LogGrowthHolomorphic.ext (by
        change cesaroHolomorphicCLM (f + g).toHolomorphic =
          cesaroHolomorphicCLM f.toHolomorphic + cesaroHolomorphicCLM g.toHolomorphic
        rw [LogGrowthHolomorphic.toHolomorphic_add, map_add])
      map_smul' := fun c f ↦ LogGrowthHolomorphic.ext (by
        change cesaroHolomorphicCLM (c • f).toHolomorphic =
          c • cesaroHolomorphicCLM f.toHolomorphic
        rw [LogGrowthHolomorphic.toHolomorphic_smul, map_smul]) }
  { toLinearMap := toLin
    cont := (isLBSystem_logGrowth.continuous_linearMap_iff_forall_exists_step
      isLBSystem_logGrowth toLin).mpr fun k ↦
      ⟨k + 1, cesaroLogStepCLM k, LinearMap.ext fun _ ↦ LogGrowthHolomorphic.ext rfl⟩ }

/-- Compatibility of `cesaroLogCLM` with `cesaroHolomorphicCLM` in $H(\mathbb{D})$. -/
@[simp, grind =]
theorem toHolomorphic_cesaroLogCLM (f : LogGrowthHolomorphic) :
    (cesaroLogCLM f).toHolomorphic = cesaroHolomorphicCLM f.toHolomorphic := rfl

/-- Intertwining of `cesaroLogCLM` and `cesaroHolomorphicCLM` via
`LogGrowthHolomorphic.toHolomorphicCLM`. -/
theorem toHolomorphicCLM_cesaroLogCLM :
    LogGrowthHolomorphic.toHolomorphicCLM.comp cesaroLogCLM =
      cesaroHolomorphicCLM.comp LogGrowthHolomorphic.toHolomorphicCLM := by
  ext f
  rfl

/-- Evaluation at the origin is preserved by `cesaroLogCLM`. -/
theorem evalZeroCLM_cesaroLogCLM (f : LogGrowthHolomorphic) :
    LogGrowthHolomorphic.evalZeroCLM (cesaroLogCLM f) =
      LogGrowthHolomorphic.evalZeroCLM f := by
  rw [LogGrowthHolomorphic.evalZeroCLM_apply, LogGrowthHolomorphic.evalZeroCLM_apply,
    toHolomorphic_cesaroLogCLM, toFunC_cesaroHolomorphicCLM_zero]

/-- The witness function $f_k(z) = (\log(1 - z))^{k+1}$ in $H(\mathbb{D})$. -/
noncomputable def logOneSubPow (k : ℕ) : HolomorphicOnDisc :=
  ofHolomorphicOn (fun z : ℂ ↦ (Complex.log (1 - z)) ^ (k + 1)) fun z hz ↦ by
    have hlog : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log (1 - w)) z :=
      ((differentiableAt_const 1).sub differentiableAt_id).clog
        (one_sub_mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.mp hz))
    exact (hlog.pow (k + 1)).differentiableWithinAt

/-- Pointwise evaluation of `logOneSubPow k` on $\mathbb{D}$. -/
@[simp, grind =]
theorem toFunC_logOneSubPow (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC (logOneSubPow k) z = (Complex.log (1 - z)) ^ (k + 1) :=
  toFunC_ofHolomorphicOn _ _ hz

/-- The witness function $f_k(z) = (\log(1 - z))^{k+1}$ belongs to the $k$-th step
$H_{v_{k+1}}^\infty$. -/
theorem memWeightedInfty_logOneSubPow (k : ℕ) :
    MemWeightedInfty (logWeight k) (logOneSubPow k) := by
  let C₀ : ℝ := Real.log 2 + Real.pi
  have hC₀ : 0 ≤ C₀ := add_nonneg (Real.log_nonneg (by norm_num)) Real.pi_pos.le
  have hbase_bd : ∀ z : ℂ, ‖z‖ < 1 → logBaseWeight ‖z‖ * ‖Complex.log (1 - z)‖ ≤ 1 + C₀ := by
    intro z hz
    have h1z_pos : 0 < 1 - ‖z‖ := by linarith
    have h1z_le_norm : 1 - ‖z‖ ≤ ‖(1 : ℂ) - z‖ := by
      have h := norm_sub_norm_le (1 : ℂ) z
      rwa [norm_one] at h
    have hnorm_lt2 : ‖(1 : ℂ) - z‖ ≤ 2 := by
      calc ‖(1 : ℂ) - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    have hlog_bd : |Real.log ‖(1 : ℂ) - z‖| ≤ -Real.log (1 - ‖z‖) + Real.log 2 := by
      have hlow : Real.log (1 - ‖z‖) ≤ Real.log ‖(1 : ℂ) - z‖ :=
        Real.log_le_log h1z_pos h1z_le_norm
      have hhigh : Real.log ‖(1 : ℂ) - z‖ ≤ Real.log 2 :=
        Real.log_le_log (h1z_pos.trans_le h1z_le_norm) hnorm_lt2
      have hneg_nonneg : 0 ≤ -Real.log (1 - ‖z‖) := by
        have : Real.log (1 - ‖z‖) ≤ 0 := Real.log_nonpos h1z_pos.le (by linarith [norm_nonneg z])
        linarith
      rw [abs_le]
      exact ⟨by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)], by linarith⟩
    have hclog_bd : ‖Complex.log (1 - z)‖ ≤ -Real.log (1 - ‖z‖) + C₀ := by
      have hdecomp : Complex.log (1 - z) =
          (Real.log ‖1 - z‖ : ℂ) + (Complex.arg (1 - z) : ℂ) * Complex.I := rfl
      calc ‖Complex.log (1 - z)‖
          ≤ ‖(Real.log ‖1 - z‖ : ℂ)‖ + ‖(Complex.arg (1 - z) : ℂ) * Complex.I‖ := by
            rw [hdecomp]; exact norm_add_le _ _
        _ = |Real.log ‖1 - z‖| + |Complex.arg (1 - z)| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_I, mul_one]
        _ ≤ (-Real.log (1 - ‖z‖) + Real.log 2) + Real.pi :=
            add_le_add hlog_bd (Complex.abs_arg_le_pi _)
        _ = -Real.log (1 - ‖z‖) + C₀ := by dsimp [C₀]; ring
    rcases le_or_gt ‖z‖ (1 - Real.exp (-1)) with hle | hgt
    · rw [logBaseWeight_eq_one_of_le hle, one_mul]
      have h1z_ge : Real.exp (-1) ≤ 1 - ‖z‖ := by linarith
      have := Real.log_le_log (Real.exp_pos (-1)) h1z_ge
      rw [Real.log_exp] at this
      linarith
    · rw [logBaseWeight_eq_inv_neg_log_of_ge hgt.le hz]
      have h1z_le : 1 - ‖z‖ ≤ Real.exp (-1) := by linarith
      have hlog_ge1 : 1 ≤ -Real.log (1 - ‖z‖) := by
        have := Real.log_le_log h1z_pos h1z_le
        rw [Real.log_exp] at this
        linarith
      calc (-Real.log (1 - ‖z‖))⁻¹ * ‖Complex.log (1 - z)‖
          ≤ (-Real.log (1 - ‖z‖))⁻¹ * (-Real.log (1 - ‖z‖) + C₀) :=
            mul_le_mul_of_nonneg_left hclog_bd (by positivity)
        _ = 1 + (-Real.log (1 - ‖z‖))⁻¹ * C₀ := by
            rw [mul_add, inv_mul_cancel₀ (by linarith)]
        _ ≤ 1 + 1 * C₀ := by gcongr; exact inv_le_one_of_one_le₀ hlog_ge1
        _ = 1 + C₀ := by rw [one_mul]
  refine (memWeightedInfty_iff).mpr ⟨(1 + C₀) ^ (k + 1), fun z hz ↦ ?_⟩
  rw [logWeight_apply, toFunC_logOneSubPow k hz, norm_pow, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (logBaseWeight_pos hz).le (norm_nonneg _))
    (hbase_bd z hz) (k + 1)

/-- Explicit formula on $\mathbb{D}$ for the Cesàro image of $(\log(1 - z))^{k+1}$:
$z\,(\mathsf{C} f_k)(z) = -\frac{1}{k+2}(\log(1 - z))^{k+2}$. -/
theorem toFunC_cesaro_logOneSubPow (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * toFunC (cesaroHolomorphicCLM (logOneSubPow k)) z =
      -(((k + 2 : ℕ) : ℂ)⁻¹) * (Complex.log (1 - z)) ^ (k + 2) := by
  let L : ℂ → ℂ := fun w ↦ w * toFunC (cesaroHolomorphicCLM (logOneSubPow k)) w -
    (-(((k + 2 : ℕ) : ℂ)⁻¹) * (Complex.log (1 - w)) ^ (k + 2))
  have hL_diff : DifferentiableOn ℂ L (ball (0 : ℂ) 1) := by
    refine (differentiable_id.differentiableOn.mul
      (differentiableOn_toFunC (cesaroHolomorphicCLM (logOneSubPow k)))).sub ?_
    intro w hw
    have hlog : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.log (1 - u)) w :=
      ((differentiableAt_const 1).sub differentiableAt_id).clog
        (one_sub_mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.mp hw))
    exact ((hlog.pow (k + 2)).const_mul _).differentiableWithinAt
  have hL_deriv : ∀ w ∈ ball (0 : ℂ) 1, deriv L w = 0 := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hc := hasDerivAt_mul_toFunC_cesaroHolomorphicCLM (logOneSubPow k) hw1
    rw [toFunC_logOneSubPow k hw1] at hc
    have h1w : HasDerivAt (fun u : ℂ ↦ (1 : ℂ) - u) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub (1 : ℂ)
    have hlog : HasDerivAt (fun u : ℂ ↦ Complex.log (1 - u)) ((-1 : ℂ) / (1 - w)) w :=
      h1w.clog (one_sub_mem_slitPlane_of_norm_lt_one hw1)
    have hpow := (hlog.pow (k + 2)).const_mul (-(((k + 2 : ℕ) : ℂ)⁻¹))
    have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hval : -(((k + 2 : ℕ) : ℂ)⁻¹) *
        (((k + 2 : ℕ) : ℂ) * Complex.log (1 - w) ^ (k + 1) * (-1 / (1 - w))) =
        Complex.log (1 - w) ^ (k + 1) / (1 - w) := by
      field_simp [hk2, one_sub_ne_zero_of_norm_lt_one hw1]
    have hpow' :
        HasDerivAt (fun u : ℂ ↦ -(((k + 2 : ℕ) : ℂ)⁻¹) * (Complex.log (1 - u)) ^ (k + 2))
          (Complex.log (1 - w) ^ (k + 1) / (1 - w)) w := by
      convert hpow using 1
      simpa [Nat.cast_add, Nat.cast_ofNat] using hval.symm
    exact (hc.sub hpow').deriv.trans (sub_self _)
  exact sub_eq_zero.mp (eq_zero_of_deriv_eq_zero_on_ball hL_diff hL_deriv (by dsimp [L]; simp) hz)

/-- $\mathsf{C} f_k$ does not belong to the $k$-th step $H_{v_{k+1}}^\infty$. -/
theorem not_memWeightedInfty_cesaro_logOneSubPow (k : ℕ) :
    ¬ MemWeightedInfty (logWeight k) (cesaroHolomorphicCLM (logOneSubPow k)) := by
  intro hmem
  obtain ⟨C, hC⟩ := (memWeightedInfty_iff).mp hmem
  let M : ℝ := (max C 0 + 1) * ((k + 2 : ℕ) : ℝ) + 2
  have hk2_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
  have hM1 : 1 < M := by dsimp [M]; have := le_max_right C 0; nlinarith
  have hM_ne : M ≠ 0 := by linarith
  let x : ℝ := 1 - Real.exp (-M)
  have hexp_pos : 0 < Real.exp (-M) := Real.exp_pos (-M)
  have hexp_lt : Real.exp (-M) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
  have hx_ge : 1 - Real.exp (-1) ≤ x := by dsimp [x]; linarith
  have hx0 : 0 < x := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hx1 : x < 1 := by dsimp [x]; linarith
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hx1
  have hx_ge_norm : 1 - Real.exp (-1) ≤ ‖(x : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hx_ge
  have hbd := hC (x : ℂ) hx_norm
  rw [logWeight_apply, logBaseWeight_eq_inv_neg_log_of_ge hx_ge_norm hx_norm,
    Complex.norm_real, Real.norm_of_nonneg hx0.le] at hbd
  have h1x : 1 - x = Real.exp (-M) := by dsimp [x]; ring
  have hlog : -Real.log (1 - x) = M := by rw [h1x, Real.log_exp]; ring
  rw [hlog] at hbd
  have hval := toFunC_cesaro_logOneSubPow k hx_norm
  have hlog_c : Complex.log (1 - (x : ℂ)) = ((-M : ℝ) : ℂ) := by
    have h1x_c : (1 : ℂ) - (x : ℂ) = ((Real.exp (-M) : ℝ) : ℂ) := by
      dsimp [x]; push_cast; ring
    rw [h1x_c, ← Complex.ofReal_log hexp_pos.le, Real.log_exp]
  rw [hlog_c] at hval
  have hnorm_mul : x * ‖toFunC (cesaroHolomorphicCLM (logOneSubPow k)) (x : ℂ)‖ =
      ((k + 2 : ℕ) : ℝ)⁻¹ * M ^ (k + 2) := by
    calc x * ‖toFunC (cesaroHolomorphicCLM (logOneSubPow k)) (x : ℂ)‖
        = ‖(x : ℂ) * toFunC (cesaroHolomorphicCLM (logOneSubPow k)) (x : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      _ = ‖-(((k + 2 : ℕ) : ℂ)⁻¹) * (((-M : ℝ) : ℂ)) ^ (k + 2)‖ := by rw [hval]
      _ = ((k + 2 : ℕ) : ℝ)⁻¹ * M ^ (k + 2) := by
          rw [norm_mul, norm_neg, norm_inv, Complex.norm_natCast, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
  have hupper : x * ((M⁻¹) ^ (k + 1) *
      ‖toFunC (cesaroHolomorphicCLM (logOneSubPow k)) (x : ℂ)‖) ≤ x * C :=
    mul_le_mul_of_nonneg_left hbd hx0.le
  have hLHS : x * ((M⁻¹) ^ (k + 1) *
      ‖toFunC (cesaroHolomorphicCLM (logOneSubPow k)) (x : ℂ)‖) =
      M / ((k + 2 : ℕ) : ℝ) := by
    calc x * ((M⁻¹) ^ (k + 1) *
          ‖toFunC (cesaroHolomorphicCLM (logOneSubPow k)) (x : ℂ)‖)
        = (M⁻¹) ^ (k + 1) * (x * ‖toFunC (cesaroHolomorphicCLM (logOneSubPow k)) (x : ℂ)‖) := by
          ring
      _ = (M⁻¹) ^ (k + 1) * (((k + 2 : ℕ) : ℝ)⁻¹ * M ^ (k + 2)) := by rw [hnorm_mul]
      _ = M / ((k + 2 : ℕ) : ℝ) := by
          rw [inv_pow, show k + 2 = (k + 1) + 1 from rfl, pow_succ]
          field_simp [hM_ne]
          ring
  have hcontra : M / ((k + 2 : ℕ) : ℝ) ≤ max C 0 := by
    calc M / ((k + 2 : ℕ) : ℝ) ≤ x * C := hLHS ▸ hupper
      _ ≤ x * max C 0 := mul_le_mul_of_nonneg_left (le_max_left C 0) hx0.le
      _ ≤ 1 * max C 0 := mul_le_mul_of_nonneg_right hx1.le (le_max_right C 0)
      _ = max C 0 := one_mul _
  have hgt : max C 0 < M / ((k + 2 : ℕ) : ℝ) := by
    rw [lt_div_iff₀ hk2_pos]
    dsimp [M]
    linarith
  linarith

/-- No step space $H_{v_{k+1}}^\infty$ is invariant under $\mathsf{C}$; in particular, $\mathsf{C}$
does not induce a bounded operator $H_{v_{k+1}}^\infty \to H_{v_{k+1}}^\infty$ for any
$k \in \mathbb{N}$. -/
theorem not_continuous_cesaro_on_step :
    ∀ k : ℕ, ¬ ∃ T : WeightedHolomorphicInfty (logWeight k) →L[ℂ]
        WeightedHolomorphicInfty (logWeight k),
      ∀ f, (T f).toHolomorphic = cesaroHolomorphicCLM f.toHolomorphic := by
  intro k ⟨T, hT⟩
  let f : WeightedHolomorphicInfty (logWeight k) :=
    ⟨⟨logOneSubPow k, (mem_weightedInftySubmodule_iff (logWeight k)).mpr
      (memWeightedInfty_logOneSubPow k)⟩⟩
  have hf : f.toHolomorphic = logOneSubPow k := rfl
  have hmem : MemWeightedInfty (logWeight k) (cesaroHolomorphicCLM (logOneSubPow k)) := by
    rw [← hf, ← hT f]
    exact (mem_weightedInftySubmodule_iff (logWeight k)).mp (T f).toSubtype.2
  exact not_memWeightedInfty_cesaro_logOneSubPow k hmem

end CesaroOnLogGrowth

end Papers.arxiv_2409_11371
