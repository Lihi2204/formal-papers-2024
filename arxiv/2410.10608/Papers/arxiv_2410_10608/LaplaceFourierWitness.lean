module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Angelani, Alessandro De Gregorio,
   Roberto Garra, "Generalized time-fractional kinetic-type equations with multiple parameters",
   arXiv:2410.10608 (v1), https://arxiv.org/abs/2410.10608. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10608.Defs
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Papers.arxiv_2410_10608.KineticEquation
import Papers.arxiv_2410_10608.LaplaceFourier
import PaperLib.Analysis.SpecialFunctions.MittagLeffler
import PaperLib.Analysis.SpecialFunctions.MittagLefflerMonotone
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Concrete Non-Degenerate `cbfRegion` Witnesses for Section 2 Analytic Bridges

Non-degenerate `cbfRegion` Mittag-Leffler + Gaussian witness constructions verifying that the
hypotheses of `gfrt_laplace_fourier_eq_pHatTilde` and `gfrt_spatial_laplace_fourier_eq_pHatTilde`
are jointly satisfiable across the complete-Bernstein parameter region with unbounded $t^{-1/4}$
time derivatives at $t = 0^+$.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_10608

open Filter MeasureTheory Set
open scoped Real Topology

private def mlMode (r t : ℝ) : ℝ :=
  Real.mittagLefflerOne (3 / 4) (r * t ^ ((3 : ℝ) / 4))

private def witW1 : Bool → ℂ
  | true => -(1 / 3 : ℂ) - (2 / 3 : ℂ) * Complex.I
  | false => -(1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.I

private def witW2 : Bool → ℂ
  | true => (4 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.I
  | false => (4 / 3 : ℂ) - (2 / 3 : ℂ) * Complex.I

private def witPhat (b : Bool) (t : ℝ) : ℂ :=
  witW1 b * (mlMode (-2) t : ℂ) + witW2 b * (mlMode (-(1 / 2 : ℝ)) t : ℂ)

private def witGauss (x : ℝ) : ℂ :=
  (((Real.sqrt Real.pi)⁻¹ * Real.exp (-(x ^ 2)) : ℝ) : ℂ) * Complex.exp (-((x : ℂ) * Complex.I))

private def witP (b : Bool) (t x : ℝ) : ℂ := witGauss x * witPhat b t

private lemma continuous_mlMode (r : ℝ) : Continuous (mlMode r) :=
  (Real.contDiff_mittagLefflerOne (by norm_num)).continuous.comp
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)))

private lemma hasDerivAt_mlMode (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (mlMode r)
      (r * t ^ (-(1 / 4 : ℝ)) * Real.mittagLeffler (3 / 4) (3 / 4) (r * t ^ ((3 : ℝ) / 4)))
      t := by
  have hd := Real.hasDerivAt_mittagLefflerOne_mul_rpow (by norm_num : (0 : ℝ) < 3 / 4) r ht
  rw [show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num] at hd
  exact hd

private lemma continuous_witPhat (b : Bool) : Continuous (witPhat b) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_mlMode (-2)))).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_mlMode (-(1 / 2)))))

private lemma hasDerivAt_witPhat (b : Bool) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (witPhat b)
      (witW1 b * Complex.ofReal (deriv (mlMode (-2)) t) +
        witW2 b * Complex.ofReal (deriv (mlMode (-(1 / 2))) t))
      t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ witW1 b * (mlMode (-2) u : ℂ))
      (witW1 b * Complex.ofReal (deriv (mlMode (-2)) t)) t := by
    have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_mlMode (-2) ht)).const_mul (witW1 b)
    simpa only [Function.comp_apply, Complex.ofRealCLM_apply,
      (hasDerivAt_mlMode (-2) ht).deriv] using hd
  have h2 : HasDerivAt (fun u : ℝ ↦ witW2 b * (mlMode (-(1 / 2)) u : ℂ))
      (witW2 b * Complex.ofReal (deriv (mlMode (-(1 / 2))) t)) t := by
    have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_mlMode (-(1 / 2)) ht)).const_mul (witW2 b)
    simpa only [Function.comp_apply, Complex.ofRealCLM_apply,
      (hasDerivAt_mlMode (-(1 / 2)) ht).deriv] using hd
  exact h1.add h2

private lemma integrableOn_exp_deriv_mlMode {r : ℝ} (hr : |r| < 8) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-16 * t) * deriv (mlMode r) t) (Ioi 0) := by
  have h16 : (16 : ℝ) ^ ((3 : ℝ) / 4) = 8 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two]; norm_num
  have hbase : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-16 * t) *
        (t ^ ((3 / 4 : ℝ) - 1) * Real.mittagLeffler (3 / 4) (3 / 4) (r * t ^ ((3 : ℝ) / 4))))
      (Ioi 0) :=
    Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler
      (α := 3 / 4) (β := 3 / 4) (w := r) (s := 16)
      (by norm_num) (by norm_num) (by norm_num) (by simpa only [h16] using hr)
  refine (hbase.const_mul r).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [(hasDerivAt_mlMode r ht).deriv, show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num]
  ring

private lemma integrableOn_exp_deriv_witPhat (b : Bool) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-16 * t) • deriv (witPhat b) t) (Ioi 0) := by
  have h1 := (Complex.ofRealCLM.integrable_comp
    (integrableOn_exp_deriv_mlMode (by norm_num : |(-2 : ℝ)| < 8))).const_mul (witW1 b)
  have h2 := (Complex.ofRealCLM.integrable_comp
    (integrableOn_exp_deriv_mlMode (by norm_num : |(-(1 / 2 : ℝ))| < 8))).const_mul (witW2 b)
  refine (h1.add h2).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [Pi.add_apply, (hasDerivAt_witPhat b ht).deriv, Complex.real_smul,
    Complex.ofRealCLM_apply, Complex.ofReal_mul]
  ring

private lemma mlMode_bound {r : ℝ} (hr : r ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    |mlMode r t| ≤ 1 := by
  have hcm := (Real.isCompletelyMonotone_mittagLefflerOne_neg_iff
    (by norm_num : (0 : ℝ) < 3 / 4)).mpr (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hx : 0 ≤ (-r) * t ^ ((3 : ℝ) / 4) :=
    mul_nonneg (neg_nonneg.mpr hr) (Real.rpow_nonneg ht _)
  have h0 : 0 ≤ mlMode r t := by
    rw [mlMode, show r * t ^ ((3 : ℝ) / 4) = -((-r) * t ^ ((3 : ℝ) / 4)) by ring]
    exact hcm.nonneg (mem_Ici.mpr hx)
  have h1 : mlMode r t ≤ 1 := by
    rw [mlMode, show r * t ^ ((3 : ℝ) / 4) = -((-r) * t ^ ((3 : ℝ) / 4)) by ring,
      ← Real.mittagLefflerOne_zero (3 / 4), ← neg_zero]
    exact hcm.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  rw [abs_of_nonneg h0]
  exact h1

private lemma riemannLiouvilleIntegrable_rpow {α β t : ℝ} (hα : 0 < α) (hβ : -1 < β)
    (ht : 0 < t) :
    MeasureTheory.RiemannLiouvilleIntegrable α 0 (fun τ : ℝ ↦ τ ^ β) t := by
  rw [riemannLiouvilleIntegrable_iff]
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hmeas : Measurable (fun τ : ℝ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) • τ ^ β) :=
    (((measurable_const.sub measurable_id).pow_const _).div_const _).smul
      (measurable_id.pow_const _)
  have hint1 : IntegrableOn (fun τ : ℝ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) • τ ^ β)
      (Ioc 0 (t / 2)) := by
    let C₁ : ℝ := ((t / 2) ^ (α - 1) + t ^ (α - 1)) / Real.Gamma α
    refine (((intervalIntegral.intervalIntegrable_rpow' hβ).1).const_mul C₁).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hpow_le : (t - τ) ^ (α - 1) ≤ (t / 2) ^ (α - 1) + t ^ (α - 1) := by
      rcases le_or_gt (α - 1) 0 with hle | hgt
      · exact (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hτ.2]) hle).trans
          (le_add_of_nonneg_right (by positivity))
      · exact (Real.rpow_le_rpow (by linarith [hτ.2]) (by linarith [hτ.1]) hgt.le).trans
          (le_add_of_nonneg_left (by positivity))
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos (by linarith [hτ.2] : 0 < t - τ) _), abs_of_pos hG,
      abs_of_pos (Real.rpow_pos_of_pos hτ.1 _)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_le hG.le)
      (Real.rpow_nonneg hτ.1.le _)
  have hint2 : IntegrableOn (fun τ : ℝ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) • τ ^ β)
      (Ioc (t / 2) t) := by
    let C₂ : ℝ := ((t / 2) ^ β + t ^ β) / Real.Gamma α
    have hsub_int : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (α - 1)) (Ioc (t / 2) t) := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (t / 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (by simpa only [sub_zero, show t - t / 2 = t / 2 by ring] using (h0.comp_sub_left t).symm)
    refine (hsub_int.const_mul C₂).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτ0 : 0 < τ := by linarith [hτ.1]
    have hpow_le : τ ^ β ≤ (t / 2) ^ β + t ^ β := by
      rcases le_or_gt β 0 with hle | hgt
      · exact (Real.rpow_le_rpow_of_nonpos (by linarith) hτ.1.le hle).trans
          (le_add_of_nonneg_right (by positivity))
      · exact (Real.rpow_le_rpow hτ0.le hτ.2 hgt.le).trans (le_add_of_nonneg_left (by positivity))
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _), abs_of_pos hG,
      abs_of_pos (Real.rpow_pos_of_pos hτ0 _)]
    calc (t - τ) ^ (α - 1) / Real.Gamma α * τ ^ β
        ≤ (t - τ) ^ (α - 1) / Real.Gamma α * ((t / 2) ^ β + t ^ β) := by
          gcongr
          exact div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _) hG.le
      _ = C₂ * (t - τ) ^ (α - 1) := by dsimp [C₂]; ring
  exact (hint1.union hint2).mono_set (by
    rw [Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]; exact Ioo_subset_Ioc_self)

private lemma riemannLiouvilleIntegrable_deriv_mlMode (r : ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.RiemannLiouvilleIntegrable (1 / 2) 0 (deriv (mlMode r)) t := by
  have hcont : ContinuousOn (fun τ : ℝ ↦ Real.mittagLeffler (3 / 4) (3 / 4) (r * τ ^ ((3 : ℝ) / 4)))
      (Icc 0 t) :=
    ((Real.contDiff_mittagLeffler (by norm_num : (0 : ℝ) < 3 / 4) (3 / 4)).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)))).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hbase := (riemannLiouvilleIntegrable_rpow (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (-1 : ℝ) < -(1 / 4)) ht).smul (|r| * M)
  rw [riemannLiouvilleIntegrable_iff] at hbase ⊢
  have hmeas_ml : Measurable fun τ : ℝ ↦
      Real.mittagLeffler (3 / 4) (3 / 4) (r * τ ^ ((3 : ℝ) / 4)) :=
    (Real.contDiff_mittagLeffler (by norm_num : (0 : ℝ) < 3 / 4) (3 / 4)).continuous.measurable.comp
      (measurable_const.mul (measurable_id.pow_const _))
  have hmeas : AEStronglyMeasurable
      (fun τ ↦ ((t - τ) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) • deriv (mlMode r) τ)
      (volume.restrict (Ioo 0 t)) := by
    have hk : Measurable fun τ : ℝ ↦
        ((t - τ) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) •
          (r * τ ^ (-(1 / 4 : ℝ)) *
            Real.mittagLeffler (3 / 4) (3 / 4) (r * τ ^ ((3 : ℝ) / 4))) :=
      (((measurable_const.sub measurable_id).pow_const ((1 / 2 : ℝ) - 1)).div_const
        (Real.Gamma (1 / 2))).smul
        ((measurable_const.mul (measurable_id.pow_const (-(1 / 4 : ℝ)))).mul hmeas_ml)
    refine hk.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [(hasDerivAt_mlMode r hτ.1).deriv]
  have _hM0 : 0 ≤ M := (abs_nonneg _).trans
    (by simpa only [Real.norm_eq_abs] using hM 0 ⟨le_rfl, ht.le⟩)
  refine hbase.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hml : |Real.mittagLeffler (3 / 4) (3 / 4) (r * τ ^ ((3 : ℝ) / 4))| ≤ M :=
    by simpa only [Real.norm_eq_abs] using hM τ ⟨hτ.1.le, hτ.2.le⟩
  rw [(hasDerivAt_mlMode r hτ.1).deriv]
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _),
    abs_of_pos (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)),
    abs_of_pos (Real.rpow_pos_of_pos hτ.1 _)]
  calc (t - τ) ^ ((1 : ℝ) / 2 - 1) / Real.Gamma (1 / 2) *
        (|r| * τ ^ (-(1 / 4 : ℝ)) * |Real.mittagLeffler (3 / 4) (3 / 4) (r * τ ^ ((3 : ℝ) / 4))|)
      ≤ (t - τ) ^ ((1 : ℝ) / 2 - 1) / Real.Gamma (1 / 2) * (|r| * τ ^ (-(1 / 4 : ℝ)) * M) := by
        gcongr
        · exact div_nonneg (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)
            (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).le
        · exact mul_nonneg (abs_nonneg r) (Real.rpow_nonneg hτ.1.le _)
    _ = (t - τ) ^ ((1 : ℝ) / 2 - 1) / Real.Gamma (1 / 2) * (|r| * M * τ ^ (-(1 / 4 : ℝ))) := by
        ring

private lemma integral_rlKernel_mul_rpow {α β t c : ℝ} (hα : 0 < α) (hβ : -1 < β) (ht : 0 < t) :
    (∫ τ in Ioo 0 t, ((t - τ) ^ (α - 1) / Real.Gamma α) * (c * τ ^ β)) =
      c * (Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * t ^ (α + β)) := by
  have hpull : (∫ τ in Ioo 0 t, ((t - τ) ^ (α - 1) / Real.Gamma α) * (c * τ ^ β)) =
      c * MeasureTheory.riemannLiouvilleIntegral α 0 (fun τ ↦ τ ^ β) t := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by rw [smul_eq_mul]; ring
  have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα hβ ht
  simp only [sub_zero] at hrl; rw [hpull, hrl]

private lemma rl_series_rpow {α γ β₀ t : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ) (hβ₀ : -1 < β₀)
    (ht : 0 < t) (c : ℕ → ℝ) (f : ℝ → ℝ)
    (hf : ∀ τ ∈ Ioo 0 t, HasSum (fun n : ℕ ↦ c n * τ ^ (γ * n + β₀)) (f τ))
    (hnorm_sum : Summable fun n : ℕ ↦
      |c n| * (Real.Gamma (γ * n + β₀ + 1) / Real.Gamma (α + (γ * n + β₀) + 1) *
        t ^ (α + (γ * n + β₀)))) :
    MeasureTheory.riemannLiouvilleIntegral α 0 f t =
      ∑' n : ℕ, c n * (Real.Gamma (γ * n + β₀ + 1) / Real.Gamma (α + (γ * n + β₀) + 1) *
        t ^ (α + (γ * n + β₀))) := by
  let H : ℕ → ℝ → ℝ := fun n τ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) * (c n * τ ^ (γ * n + β₀))
  have hβ : ∀ n : ℕ, -1 < γ * n + β₀ := fun n ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hH_int : ∀ n : ℕ, Integrable (H n) (volume.restrict (Ioo 0 t)) := fun n ↦
    (riemannLiouvilleIntegrable_iff.mp
      ((riemannLiouvilleIntegrable_rpow hα (hβ n) ht).smul (c n))).congr
      (.of_forall fun τ ↦ by dsimp [H])
  have hH_norm_sum : Summable fun n : ℕ ↦ ∫ τ in Ioo 0 t, ‖H n τ‖ := by
    refine hnorm_sum.congr fun n ↦ ?_
    have hcongr : (∫ τ in Ioo 0 t, ‖H n τ‖) =
        ∫ τ in Ioo 0 t, ((t - τ) ^ (α - 1) / Real.Gamma α) * (|c n| * τ ^ (γ * n + β₀)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      simp only [H, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _),
        abs_of_pos (Real.Gamma_pos_of_pos hα), abs_of_pos (Real.rpow_pos_of_pos hτ.1 _)]
    rw [hcongr, integral_rlKernel_mul_rpow hα (hβ n) ht]
  have htsum := hasSum_integral_of_summable_integral_norm hH_int hH_norm_sum
  have hint_eq : (∫ τ in Ioo 0 t, ((t - τ) ^ (α - 1) / Real.Gamma α) • f τ) =
      ∫ τ in Ioo 0 t, ∑' n : ℕ, H n τ :=
    setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
      rw [smul_eq_mul, ← ((hf τ hτ).mul_left ((t - τ) ^ (α - 1) / Real.Gamma α)).tsum_eq]
  rw [MeasureTheory.riemannLiouvilleIntegral_def, hint_eq, ← htsum.tsum_eq]
  exact tsum_congr fun n ↦ integral_rlKernel_mul_rpow hα (hβ n) ht

private lemma caputoDeriv_half_mlMode (r : ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv (1 / 2) 0 (mlMode r) t =
      r * MeasureTheory.riemannLiouvilleIntegral (1 / 4) 0 (mlMode r) t := by
  let c₁ : ℕ → ℝ := fun n ↦ r ^ (n + 1) / Real.Gamma ((3 / 4 : ℝ) * n + 3 / 4)
  let c₂ : ℕ → ℝ := fun n ↦ r ^ n / Real.Gamma ((3 / 4 : ℝ) * n + 1)
  have hcap : MeasureTheory.caputoDeriv (1 / 2) 0 (mlMode r) t =
      ∑' n : ℕ, r ^ (n + 1) / Real.Gamma ((3 / 4 : ℝ) * n + 5 / 4) *
        t ^ ((3 / 4 : ℝ) * n + 1 / 4) := by
    rw [MeasureTheory.caputoDeriv_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      rl_series_rpow (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (-1 : ℝ) < -(1 / 4)) ht c₁ (deriv (mlMode r))
        (fun τ hτ ↦ by
          have hsum := (Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 3 / 4) (3 / 4)
            (r * τ ^ ((3 : ℝ) / 4))).mul_left (r * τ ^ (-(1 / 4 : ℝ)))
          rw [← (hasDerivAt_mlMode r hτ.1).deriv] at hsum
          refine hsum.congr_fun fun n ↦ ?_
          dsimp [c₁]
          rw [mul_pow, ← Real.rpow_natCast (τ ^ ((3 : ℝ) / 4)), ← Real.rpow_mul hτ.1.le,
            show (3 / 4 : ℝ) * n + -(1 / 4 : ℝ) = -(1 / 4 : ℝ) + (3 : ℝ) / 4 * (n : ℝ) by ring,
            Real.rpow_add hτ.1, pow_succ']; ring)
        (((Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 3 / 4) (5 / 4)
          (|r| * t ^ ((3 : ℝ) / 4))).summable.mul_left (|r| * t ^ ((1 / 4 : ℝ)))).congr fun n ↦ by
          have hG : 0 < Real.Gamma ((3 / 4 : ℝ) * n + 3 / 4) :=
            Real.Gamma_pos_of_pos (by positivity)
          dsimp [c₁]
          rw [abs_div, abs_pow, abs_of_pos hG,
            show (3 / 4 : ℝ) * n + -(1 / 4 : ℝ) + 1 = (3 / 4 : ℝ) * n + 3 / 4 by ring,
            show 1 / 2 + ((3 / 4 : ℝ) * n + -(1 / 4 : ℝ)) + 1 = (3 / 4 : ℝ) * n + 5 / 4 by ring,
            show 1 / 2 + ((3 / 4 : ℝ) * n + -(1 / 4 : ℝ)) = 1 / 4 + (3 : ℝ) / 4 * (n : ℝ) by ring,
            Real.rpow_add ht, mul_pow, ← Real.rpow_natCast (t ^ ((3 : ℝ) / 4)),
            ← Real.rpow_mul ht.le, pow_succ']; field_simp [hG.ne'])]
    refine tsum_congr fun n ↦ ?_
    have hG : Real.Gamma ((3 / 4 : ℝ) * n + 3 / 4) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    dsimp [c₁]
    rw [show (3 / 4 : ℝ) * n + -(1 / 4 : ℝ) + 1 = (3 / 4 : ℝ) * n + 3 / 4 by ring,
      show 1 / 2 + ((3 / 4 : ℝ) * n + -(1 / 4 : ℝ)) + 1 = (3 / 4 : ℝ) * n + 5 / 4 by ring,
      show 1 / 2 + ((3 / 4 : ℝ) * n + -(1 / 4 : ℝ)) = (3 / 4 : ℝ) * n + 1 / 4 by ring]
    field_simp [hG]
  have hrl : MeasureTheory.riemannLiouvilleIntegral (1 / 4) 0 (mlMode r) t =
      ∑' n : ℕ, r ^ n / Real.Gamma ((3 / 4 : ℝ) * n + 5 / 4) *
        t ^ ((3 / 4 : ℝ) * n + 1 / 4) := by
    rw [rl_series_rpow (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (-1 : ℝ) < 0) ht c₂ (mlMode r)
        (fun τ hτ ↦ by
          have hsum := Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 3 / 4) 1
            (r * τ ^ ((3 : ℝ) / 4))
          rw [← Real.mittagLefflerOne_def] at hsum
          refine hsum.congr_fun fun n ↦ ?_
          dsimp [c₂]
          rw [add_zero, mul_pow, ← Real.rpow_natCast (τ ^ ((3 : ℝ) / 4)), ← Real.rpow_mul hτ.1.le]
          ring)
        (((Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 3 / 4) (5 / 4)
          (|r| * t ^ ((3 : ℝ) / 4))).summable.mul_left (t ^ ((1 / 4 : ℝ)))).congr fun n ↦ by
          have hG : 0 < Real.Gamma ((3 / 4 : ℝ) * n + 1) := Real.Gamma_pos_of_pos (by positivity)
          dsimp [c₂]
          rw [abs_div, abs_pow, abs_of_pos hG, add_zero,
            show 1 / 4 + (3 / 4 : ℝ) * n + 1 = (3 / 4 : ℝ) * n + 5 / 4 by ring,
            show 1 / 4 + (3 / 4 : ℝ) * n = 1 / 4 + (3 : ℝ) / 4 * (n : ℝ) by ring,
            Real.rpow_add ht, mul_pow, ← Real.rpow_natCast (t ^ ((3 : ℝ) / 4)),
            ← Real.rpow_mul ht.le]; field_simp [hG.ne'])]
    refine tsum_congr fun n ↦ ?_
    have hG : Real.Gamma ((3 / 4 : ℝ) * n + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    dsimp [c₂]
    rw [add_zero, show 1 / 4 + (3 / 4 : ℝ) * n + 1 = (3 / 4 : ℝ) * n + 5 / 4 by ring,
      show 1 / 4 + (3 / 4 : ℝ) * n = (3 / 4 : ℝ) * n + 1 / 4 by ring]
    field_simp [hG]
  rw [hcap, hrl, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [pow_succ']; ring

private lemma rlIntegrable_complex_mul_ofReal {α t : ℝ} (w : ℂ) {g : ℝ → ℝ}
    (hg : MeasureTheory.RiemannLiouvilleIntegrable α 0 g t) :
    MeasureTheory.RiemannLiouvilleIntegrable α 0 (fun τ ↦ w * (g τ : ℂ)) t := by
  rw [riemannLiouvilleIntegrable_iff] at hg ⊢
  refine (hg.norm.const_mul ‖w‖).mono'
    (((Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable).const_mul
      w).congr (.of_forall fun τ ↦ by
        dsimp only; rw [Complex.real_smul, smul_eq_mul]; push_cast; ring)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
  rw [Complex.real_smul, smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact le_of_eq (by ring)

private lemma rlIntegral_complex_mul_ofReal {α t : ℝ} (w : ℂ) (g : ℝ → ℝ) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (fun τ ↦ w * (g τ : ℂ)) t =
      w * Complex.ofReal (MeasureTheory.riemannLiouvilleIntegral α 0 g t) := by
  rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
    show (fun τ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) • (w * (g τ : ℂ))) =
      fun τ ↦ w * ((((t - τ) ^ (α - 1) / Real.Gamma α) * g τ : ℝ) : ℂ) from by
        ext τ; rw [Complex.real_smul]; push_cast; ring,
    integral_const_mul]
  trans w * (((∫ τ in Ioo 0 t, (t - τ) ^ (α - 1) / Real.Gamma α * g τ : ℝ) : ℂ))
  · congr 1
    exact integral_ofReal
  · simp only [smul_eq_mul]

private lemma witPhat_gfrt (b : Bool) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv (1 / 2) 0 (witPhat b) t =
      -(((1 * rtSign b : ℝ)) • MeasureTheory.riemannLiouvilleIntegral (1 - (3 / 4 : ℝ)) 0
        (fun τ ↦ -(Complex.I * (1 : ℂ)) * witPhat b τ) t) +
      (5 / 2 : ℝ) • (projOp (fun c ↦
        MeasureTheory.riemannLiouvilleIntegral (1 - (3 / 4 : ℝ)) 0 (witPhat c) t) -
        MeasureTheory.riemannLiouvilleIntegral (1 - (3 / 4 : ℝ)) 0 (witPhat b) t) := by
  have hi_u1 := (continuous_mlMode (-2)).continuousOn.riemannLiouvilleIntegrable (a := 0) (x := t)
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hi_u2 := (continuous_mlMode (-(1 / 2))).continuousOn.riemannLiouvilleIntegrable (a := 0)
    (x := t) (by norm_num : (0 : ℝ) < 1 / 4)
  have hcap_b : MeasureTheory.caputoDeriv (1 / 2) 0 (witPhat b) t =
      witW1 b * Complex.ofReal (MeasureTheory.caputoDeriv (1 / 2) 0 (mlMode (-2)) t) +
        witW2 b * Complex.ofReal (MeasureTheory.caputoDeriv (1 / 2) 0 (mlMode (-(1 / 2))) t) := by
    rw [MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def,
      MeasureTheory.caputoDeriv_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      MeasureTheory.riemannLiouvilleIntegral_congr fun τ hτ ↦ (hasDerivAt_witPhat b hτ.1).deriv]
    change MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        ((fun τ ↦ witW1 b * Complex.ofReal (deriv (mlMode (-2)) τ)) +
          fun τ ↦ witW2 b * Complex.ofReal (deriv (mlMode (-(1 / 2))) τ)) t = _
    rw [MeasureTheory.riemannLiouvilleIntegral_add
        (rlIntegrable_complex_mul_ofReal (witW1 b)
          (riemannLiouvilleIntegrable_deriv_mlMode (-2) ht))
        (rlIntegrable_complex_mul_ofReal (witW2 b)
          (riemannLiouvilleIntegrable_deriv_mlMode (-(1 / 2)) ht)),
      rlIntegral_complex_mul_ofReal (witW1 b) (deriv (mlMode (-2))),
      rlIntegral_complex_mul_ofReal (witW2 b) (deriv (mlMode (-(1 / 2))))]
  have hrl_c : ∀ c : Bool,
      MeasureTheory.riemannLiouvilleIntegral (1 - (3 / 4 : ℝ)) 0 (witPhat c) t =
        witW1 c *
            Complex.ofReal (MeasureTheory.riemannLiouvilleIntegral (1 / 4) 0 (mlMode (-2)) t) +
          witW2 c *
            Complex.ofReal (MeasureTheory.riemannLiouvilleIntegral (1 / 4) 0 (mlMode (-(1 / 2))) t)
              :=
    fun c ↦ by
      rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num]
      change MeasureTheory.riemannLiouvilleIntegral (1 / 4) 0
          ((fun τ ↦ witW1 c * (mlMode (-2) τ : ℂ)) +
            fun τ ↦ witW2 c * (mlMode (-(1 / 2)) τ : ℂ)) t = _
      rw [MeasureTheory.riemannLiouvilleIntegral_add
        (rlIntegrable_complex_mul_ofReal (witW1 c) hi_u1)
        (rlIntegrable_complex_mul_ofReal (witW2 c) hi_u2),
        rlIntegral_complex_mul_ofReal (witW1 c) (mlMode (-2)),
        rlIntegral_complex_mul_ofReal (witW2 c) (mlMode (-(1 / 2)))]
  have hrl_dx :
      MeasureTheory.riemannLiouvilleIntegral (1 - (3 / 4 : ℝ)) 0
        (fun τ ↦ -(Complex.I * (1 : ℂ)) * witPhat b τ) t =
      -(Complex.I * (1 : ℂ)) *
        MeasureTheory.riemannLiouvilleIntegral (1 - (3 / 4 : ℝ)) 0 (witPhat b) t := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by
      rw [Complex.real_smul, Complex.real_smul]; ring
  rw [hcap_b, caputoDeriv_half_mlMode (-2) ht, caputoDeriv_half_mlMode (-(1 / 2)) ht, hrl_dx]
  have hproj :
      projOp (fun c ↦
          MeasureTheory.riemannLiouvilleIntegral (1 - (3 / 4 : ℝ)) 0 (witPhat c) t) =
        (1 / 2 : ℝ) •
          (MeasureTheory.riemannLiouvilleIntegral (1 - (3 / 4 : ℝ)) 0 (witPhat true) t +
            MeasureTheory.riemannLiouvilleIntegral (1 - (3 / 4 : ℝ)) 0 (witPhat false) t) :=
    rfl
  rw [hproj]
  simp_rw [hrl_c]
  have heig1 : ((rtSign b : ℝ) : ℂ) * Complex.I * witW1 b +
      (5 / 2 : ℂ) * ((1 / 2 : ℂ) * (witW1 true + witW1 false) - witW1 b) = (-2 : ℂ) * witW1 b := by
    cases b
    · dsimp only [witW1]
      rw [rtSign_false]
      apply Complex.ext <;> norm_num
    · dsimp only [witW1]
      rw [rtSign_true]
      apply Complex.ext <;> norm_num
  have heig2 : ((rtSign b : ℝ) : ℂ) * Complex.I * witW2 b +
      (5 / 2 : ℂ) * ((1 / 2 : ℂ) * (witW2 true + witW2 false) - witW2 b) =
      (-(1 / 2 : ℂ)) * witW2 b := by
    cases b
    · dsimp only [witW2]
      rw [rtSign_false]
      apply Complex.ext <;> norm_num
    · dsimp only [witW2]
      rw [rtSign_true]
      apply Complex.ext <;> norm_num
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg]
  set I1 : ℂ := Complex.ofReal (MeasureTheory.riemannLiouvilleIntegral (1 / 4) 0 (mlMode (-2)) t)
  set I2 : ℂ :=
    Complex.ofReal (MeasureTheory.riemannLiouvilleIntegral (1 / 4) 0 (mlMode (-(1 / 2))) t)
  trans I1 * ((-2 : ℂ) * witW1 b) + I2 * ((-(1 / 2 : ℂ)) * witW2 b)
  · ring
  · rw [← heig1, ← heig2]; ring

private lemma witPhat_growth (b : Bool) :
    ∃ C M : ℝ, 0 ≤ C ∧ M < (16 : ℝ) ∧ ∀ t : ℝ, 0 ≤ t → ‖witPhat b t‖ ≤ C * Real.exp (M * t) := by
  refine ⟨‖witW1 b‖ + ‖witW2 b‖, 0, by positivity, by norm_num, fun t ht ↦ ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]
  dsimp only [witPhat]
  calc ‖witW1 b * (mlMode (-2) t : ℂ) + witW2 b * (mlMode (-(1 / 2)) t : ℂ)‖
      ≤ ‖witW1 b‖ * |mlMode (-2) t| + ‖witW2 b‖ * |mlMode (-(1 / 2)) t| := by
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
          norm_add_le (witW1 b * (mlMode (-2) t : ℂ)) (witW2 b * (mlMode (-(1 / 2)) t : ℂ))
    _ ≤ ‖witW1 b‖ * 1 + ‖witW2 b‖ * 1 := by
        gcongr
        · exact mlMode_bound (by norm_num) ht
        · exact mlMode_bound (by norm_num) ht
    _ = ‖witW1 b‖ + ‖witW2 b‖ := by ring

private lemma witPhat_zero (b : Bool) : witPhat b 0 = 1 := by
  simp only [witPhat, mlMode, Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0), mul_zero,
    Real.mittagLefflerOne_zero, Complex.ofReal_one, mul_one]
  cases b <;> simp [witW1, witW2] <;> ring

private lemma witGauss_integrable : Integrable witGauss := by
  refine ((integrable_exp_neg_mul_sq one_pos).const_mul (Real.sqrt Real.pi)⁻¹).mono' ?_
    (.of_forall fun x ↦ ?_)
  · exact ((Complex.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_exp.comp (continuous_pow 2).neg))).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.mul continuous_const).neg))).aestronglyMeasurable
  · dsimp [witGauss]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (Real.exp_pos _).le), show -((x : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, show -(x ^ 2) = -1 * x ^ 2 by ring]

private lemma witGauss_hasDerivAt (x : ℝ) :
    HasDerivAt witGauss
      (((Real.sqrt Real.pi)⁻¹ : ℂ) * ((-2 * (x : ℂ) - Complex.I) *
        ((Real.exp (-(x ^ 2)) : ℝ) : ℂ) * Complex.exp (-((x : ℂ) * Complex.I)))) x := by
  have hexp_r : HasDerivAt (fun y : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-(y ^ 2)))
      ((Real.sqrt Real.pi)⁻¹ * (-2 * x * Real.exp (-(x ^ 2)))) x :=
    (((hasDerivAt_pow 2 x).neg).exp.const_mul (Real.sqrt Real.pi)⁻¹).congr_deriv
      (by dsimp; ring)
  have hexp_i : HasDerivAt (fun y : ℝ ↦ Complex.exp (-((y : ℂ) * Complex.I)))
      (-Complex.I * Complex.exp (-((x : ℂ) * Complex.I))) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ -((y : ℂ) * Complex.I)) (-Complex.I) x := by
      have h0 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * Complex.I) Complex.I x := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
          (hasDerivAt_id x)).mul_const Complex.I
      exact h0.neg
    simpa [mul_comm] using hlin.cexp
  refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hexp_r).mul hexp_i).congr_deriv ?_
  dsimp only [Function.comp_def, Complex.ofRealCLM_apply]
  push_cast
  ring

private lemma witGauss_deriv_integrable : Integrable (deriv witGauss) := by
  rw [show deriv witGauss = fun x : ℝ ↦ ((Real.sqrt Real.pi)⁻¹ : ℂ) * ((-2 * (x : ℂ) - Complex.I)
      * ((Real.exp (-(x ^ 2)) : ℝ) : ℂ) * Complex.exp (-((x : ℂ) * Complex.I))) from
    funext fun x ↦ (witGauss_hasDerivAt x).deriv]
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (2 * (Real.sqrt Real.pi)⁻¹)).mono' ?_ (.of_forall fun x ↦ ?_)
  · exact (continuous_const.mul (((continuous_const.mul Complex.continuous_ofReal |>.sub
      continuous_const).mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_pow 2).neg))).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.mul continuous_const).neg)))).aestronglyMeasurable
  · have hlin_le : ‖-2 * (x : ℂ) - Complex.I‖ ≤ 2 * |x| + 1 :=
      (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_neg, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I])
    have hexp_le : (2 * |x| + 1) * Real.exp (-(x ^ 2)) ≤ 2 * Real.exp (-((1 / 2 : ℝ) * x ^ 2)) := by
      have hsq : 2 * |x| ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
      have h1e : 1 + (1 / 2 : ℝ) * x ^ 2 ≤ Real.exp ((1 / 2 : ℝ) * x ^ 2) := by
        simpa [add_comm] using Real.add_one_le_exp ((1 / 2 : ℝ) * x ^ 2)
      calc (2 * |x| + 1) * Real.exp (-(x ^ 2))
          ≤ (2 * Real.exp ((1 / 2 : ℝ) * x ^ 2)) * Real.exp (-(x ^ 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = 2 * Real.exp (-((1 / 2 : ℝ) * x ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (Real.exp_pos _).le,
      show -((x : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hlin_le
      (Real.exp_pos _).le).trans hexp_le) (by positivity)).trans_eq (by
        simp only [neg_mul]; ring)

private lemma integral_exp_I_mul_witP (b : Bool) (t : ℝ) :
    (∫ x : ℝ, Complex.exp (((1 : ℝ) : ℂ) * x * Complex.I) * witP b t x) = witPhat b t := by
  have hint_rew : (fun x : ℝ ↦ Complex.exp (((1 : ℝ) : ℂ) * x * Complex.I) * witP b t x) =
      fun x : ℝ ↦ (((Real.sqrt Real.pi)⁻¹ : ℂ) * witPhat b t) *
        ((Real.exp (-1 * x ^ 2) : ℝ) : ℂ) := by
    ext x; dsimp [witP, witGauss]
    have hc : Complex.exp (1 * (x : ℂ) * Complex.I) *
        Complex.exp (-((x : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add,
        show (1 : ℂ) * (x : ℂ) * Complex.I + -((x : ℂ) * Complex.I) = 0 by ring,
        Complex.exp_zero]
    have hmul_eq : Complex.exp (1 * (x : ℂ) * Complex.I) *
        ((((Real.sqrt Real.pi)⁻¹ * Real.exp (-(x ^ 2)) : ℝ) : ℂ) *
          Complex.exp (-((x : ℂ) * Complex.I)) * witPhat b t) =
        (Complex.exp (1 * (x : ℂ) * Complex.I) * Complex.exp (-((x : ℂ) * Complex.I))) *
          ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * witPhat b t *
            ((Real.exp (-(x ^ 2)) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hmul_eq, hc, one_mul, show -(x ^ 2) = -1 * x ^ 2 by ring, Complex.ofReal_inv]
  have hofReal : (∫ x : ℝ, ((Real.exp (-1 * x ^ 2) : ℝ) : ℂ)) =
      ((∫ x : ℝ, Real.exp (-1 * x ^ 2) : ℝ) : ℂ) := integral_ofReal
  rw [hint_rew, integral_const_mul, hofReal, integral_gaussian 1, div_one,
    ← Complex.ofReal_inv, mul_assoc, mul_comm (witPhat b t), ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne', Complex.ofReal_one, one_mul]

private lemma witP_deriv_eq (b : Bool) (t : ℝ) :
    deriv (witP b t) = fun x : ℝ ↦ deriv witGauss x * witPhat b t :=
  funext fun x ↦ ((witGauss_hasDerivAt x).mul_const (witPhat b t)).deriv.trans
    (congrArg (· * witPhat b t) (witGauss_hasDerivAt x).deriv.symm)

/-- **Concrete non-degenerate `cbfRegion` witness for `gfrt_laplace_fourier_eq_pHatTilde`**:
there exist parameters in `cbfRegion` ($\nu < \mu < 1$, $\lambda < 1$, $v k \ne 0$, $s > 0$) and
solutions $\hat{P}_b$ satisfying all hypotheses of `gfrt_laplace_fourier_eq_pHatTilde` (with
derivative $\hat{P}_b'(t) \sim t^{-1/4}$ unbounded at $t = 0^+$) and non-vanishing
$\hat{\tilde{P}}(k, s) \ne 0$. -/
theorem exists_gfrt_laplace_fourier_cbfRegion_witness :
    ∃ (v α ν μ lam k s : ℝ) (Phat : Bool → ℝ → ℂ),
      0 ≤ α ∧ ν < μ ∧ μ < 1 ∧ lam < 1 ∧ v * k ≠ 0 ∧
      (eta ν μ lam, eps ν lam) ∈ cbfRegion ∧ 0 < s ∧
      (∀ b : Bool, ContinuousOn (Phat b) (Ici 0)) ∧
      (∀ b : Bool, DifferentiableOn ℝ (Phat b) (Ioi 0)) ∧
      (∀ b : Bool, ∃ C M : ℝ, 0 ≤ C ∧ M < s ∧
        ∀ t : ℝ, 0 ≤ t → ‖Phat b t‖ ≤ C * Real.exp (M * t)) ∧
      (∀ b : Bool, IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) • deriv (Phat b) t) (Ioi 0)) ∧
      (∀ b : Bool, Phat b 0 = 1) ∧
      (∀ b : Bool, ∀ t > (0 : ℝ),
        MeasureTheory.caputoDeriv ν 0 (Phat b) t =
          -((v * rtSign b) • MeasureTheory.riemannLiouvilleIntegral (1 - μ) 0
            (fun τ ↦ -(Complex.I * (k : ℂ)) * Phat b τ) t) +
          α • (projOp (fun c ↦ MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (Phat c) t) -
            MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (Phat b) t)) ∧
      pHatTilde v α (eta ν μ lam) (eps ν lam) k s ≠ 0 := by
  refine ⟨1, 5 / 2, 1 / 2, 3 / 4, 3 / 4, 1, 16, witPhat,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num,
    fun b ↦ (continuous_witPhat b).continuousOn,
    fun b t ht ↦ (hasDerivAt_witPhat b ht).differentiableAt.differentiableWithinAt,
    witPhat_growth, integrableOn_exp_deriv_witPhat, witPhat_zero,
    fun b t ht ↦ witPhat_gfrt b ht, ?_⟩
  · change (1 + (1 / 2 : ℝ) + 3 / 4 - 2 * (3 / 4), 1 + (1 / 2 : ℝ) - 3 / 4) ∈ cbfRegion
    rw [mem_cbfRegion]
    norm_num
  · change
      ((16 : ℝ) ^ (1 + 1 / 2 + 3 / 4 - 2 * (3 / 4) - 1) *
          ((16 : ℝ) ^ (1 + 1 / 2 - 3 / 4) + 5 / 2)) /
        ((16 : ℝ) ^ (1 + 1 / 2 + 3 / 4 - 2 * (3 / 4)) *
            ((16 : ℝ) ^ (1 + 1 / 2 - 3 / 4) + 5 / 2) +
          1 ^ 2 * 1 ^ 2) ≠ 0
    have _h16_pos : ∀ r : ℝ, 0 < (16 : ℝ) ^ r := fun r ↦ Real.rpow_pos_of_pos (by norm_num) r
    exact ne_of_gt (by positivity)

/-- **Concrete non-degenerate `cbfRegion` witness for
`gfrt_spatial_laplace_fourier_eq_pHatTilde`**: there exist parameters in `cbfRegion` and spatially
Gaussian profiles $P_b(t, x)$ satisfying all hypotheses of
`gfrt_spatial_laplace_fourier_eq_pHatTilde` with $\hat{\tilde{P}}(k, s) \ne 0$. -/
theorem exists_gfrt_spatial_laplace_fourier_cbfRegion_witness :
    ∃ (v α ν μ lam k s : ℝ) (P : Bool → ℝ → ℝ → ℂ),
      0 ≤ α ∧ ν < μ ∧ μ < 1 ∧ lam < 1 ∧ v * k ≠ 0 ∧
      (eta ν μ lam, eps ν lam) ∈ cbfRegion ∧ 0 < s ∧
      (∀ b : Bool, ∀ t : ℝ, Integrable (P b t)) ∧
      (∀ b : Bool, ∀ t : ℝ, Differentiable ℝ (P b t)) ∧
      (∀ b : Bool, ∀ t : ℝ, Integrable (deriv (P b t))) ∧
      (∀ b : Bool, ContinuousOn
        (fun t ↦ ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P b t x) (Ici 0)) ∧
      (∀ b : Bool, DifferentiableOn ℝ
        (fun t ↦ ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P b t x) (Ioi 0)) ∧
      (∀ b : Bool, ∃ C M : ℝ, 0 ≤ C ∧ M < s ∧
        ∀ t : ℝ, 0 ≤ t →
          ‖∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P b t x‖ ≤ C * Real.exp (M * t)) ∧
      (∀ b : Bool, IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) • deriv (fun u ↦
        ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P b u x) t) (Ioi 0)) ∧
      (∀ b : Bool, (∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P b 0 x) = 1) ∧
      (∀ b : Bool, ∀ t > (0 : ℝ),
        MeasureTheory.caputoDeriv ν 0
          (fun u ↦ ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P b u x) t =
          -((v * rtSign b) • MeasureTheory.riemannLiouvilleIntegral (1 - μ) 0
            (fun τ ↦ ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * deriv (P b τ) x) t) +
          α • (projOp (fun c ↦ MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0
              (fun u ↦ ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P c u x) t) -
            MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0
              (fun u ↦ ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * P b u x) t)) ∧
      pHatTilde v α (eta ν μ lam) (eps ν lam) k s ≠ 0 := by
  have hF_pt : ∀ c : Bool, ∀ t : ℝ,
      (∫ x : ℝ, Complex.exp (((1 : ℝ) : ℂ) * x * Complex.I) * witP c t x) = witPhat c t :=
    fun c t ↦ integral_exp_I_mul_witP c t
  have hF_eq : ∀ c : Bool,
      (fun t : ℝ ↦ ∫ x : ℝ, Complex.exp (((1 : ℝ) : ℂ) * x * Complex.I) * witP c t x) =
        witPhat c :=
    fun c ↦ funext (hF_pt c)
  have hP_int : ∀ b : Bool, ∀ t : ℝ, Integrable (witP b t) :=
    fun b t ↦ witGauss_integrable.mul_const (witPhat b t)
  have hP_diff : ∀ b : Bool, ∀ t : ℝ, Differentiable ℝ (witP b t) :=
    fun b t x ↦ (witGauss_hasDerivAt x).differentiableAt.mul_const (witPhat b t)
  have hdP_int : ∀ b : Bool, ∀ t : ℝ, Integrable (deriv (witP b t)) :=
    fun b t ↦ (witP_deriv_eq b t).symm ▸ witGauss_deriv_integrable.mul_const _
  have hFd_eq : ∀ b : Bool, ∀ τ : ℝ,
      (∫ x : ℝ, Complex.exp (((1 : ℝ) : ℂ) * x * Complex.I) * deriv (witP b τ) x) =
        -(Complex.I * ((1 : ℝ) : ℂ)) * witPhat b τ := fun b τ ↦ by
    rw [fourier_deriv_eq (hP_int b τ) (hP_diff b τ) (hdP_int b τ) 1, integral_exp_I_mul_witP]
  refine ⟨1, 5 / 2, 1 / 2, 3 / 4, 3 / 4, 1, 16, witP,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num,
    hP_int, hP_diff, hdP_int,
    fun b ↦ (hF_eq b).symm ▸ (continuous_witPhat b).continuousOn,
    fun b t ht ↦ (hF_eq b).symm ▸ (hasDerivAt_witPhat b ht).differentiableAt.differentiableWithinAt,
    fun b ↦ by simp_rw [hF_pt]; exact witPhat_growth b,
    fun b ↦ by simp_rw [hF_eq]; exact integrableOn_exp_deriv_witPhat b,
    fun b ↦ by rw [hF_pt]; exact witPhat_zero b,
    fun b t ht ↦ by simp_rw [hF_eq, hFd_eq]; exact witPhat_gfrt b ht, ?_⟩
  · change (1 + (1 / 2 : ℝ) + 3 / 4 - 2 * (3 / 4), 1 + (1 / 2 : ℝ) - 3 / 4) ∈ cbfRegion
    rw [mem_cbfRegion]
    norm_num
  · change
      ((16 : ℝ) ^ (1 + 1 / 2 + 3 / 4 - 2 * (3 / 4) - 1) *
          ((16 : ℝ) ^ (1 + 1 / 2 - 3 / 4) + 5 / 2)) /
        ((16 : ℝ) ^ (1 + 1 / 2 + 3 / 4 - 2 * (3 / 4)) *
            ((16 : ℝ) ^ (1 + 1 / 2 - 3 / 4) + 5 / 2) +
          1 ^ 2 * 1 ^ 2) ≠ 0
    have _h16_pos : ∀ r : ℝ, 0 < (16 : ℝ) ^ r := fun r ↦ Real.rpow_pos_of_pos (by norm_num) r
    exact ne_of_gt (by positivity)

end Papers.arxiv_2410_10608
