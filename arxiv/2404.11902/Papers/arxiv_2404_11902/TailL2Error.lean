module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian-Jin Li, "On the spectrum of a
   differential operator on a Hilbert-P\'olya space", arXiv:2404.11902,
   https://arxiv.org/abs/2404.11902. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2404_11902.Eigenfunction
public import Papers.arxiv_2404_11902.HMinus

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.MellinTransform.Strip
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2404_11902.EigenfunctionZetaInvMellin
import Papers.arxiv_2404_11902.L2ErrorLemmas

/-!
# Tail $L^2$ Error Estimate for $Z^{-1}F_\rho$

This module formalizes the $L^2(0, \infty)$ tail integral estimate from
Section 3 of Xian-Jin Li, *"On the spectrum of a differential operator on a Hilbert–Pólya
space"* (`arXiv:2404.11902`), proved under standard Lean axioms.

## Main declarations

* `lem3_4`: for every $\rho \in \mathbb{C}$ with $\mathrm{Re}\,\rho < 1/2$, the tail integral
  $T_l(x) = \int_{1/2}^\infty Z^{-1}F_\rho(xt) \frac{\sin((2l+1)\pi t)}{\pi t}\,dt$
  has square-norm integral bounded by $C / (2l + 1)^4$ on $(0, \infty)$.
* `lem3_4_memLp`: corresponding `MemLp` membership and $O((2l + 1)^{-2})$ $L^2$-norm bound on
  $(0, \infty)$.
-/

public section

open Complex MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2404_11902

private noncomputable def tailIntegral (ρ : ℂ) (l : ℕ) (x : ℝ) : ℂ :=
  ∫ t in Set.Ioi (1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
    ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)

private lemma continuous_mellinRatio_vertical {ρ : ℂ} {σ : ℝ} (hσ : max ρ.re 0 < σ) :
    Continuous (fun τ : ℝ ↦
      mellin liEta ((σ : ℂ) + (τ : ℂ) * Complex.I) /
        (((σ : ℂ) + (τ : ℂ) * Complex.I) - ρ)) := by
  have hσ_gt : -2 < ((σ : ℂ)).re := by
    simpa using lt_of_le_of_lt (by norm_num : (-2 : ℝ) ≤ 0)
      (lt_of_le_of_lt (le_max_right ρ.re 0) hσ)
  have hm := continuous_mellin_vertical (mellinConvergent_liEta_of_gt hσ_gt)
  refine hm.div ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
    continuous_const) fun τ h0 ↦ ?_
  have hre := congrArg Complex.re h0
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.zero_re] at hre
  linarith [le_max_left ρ.re 0]

private lemma continuousOn_and_norm_le_zetaInv_eigenfunctionF {ρ : ℂ} (hρ2 : ρ.re < 2)
    {σ : ℝ} (hσ : max ρ.re 0 < σ) :
    ContinuousOn (zetaInv (eigenfunctionF ρ)) (Set.Ioi 0) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 < y → ‖zetaInv (eigenfunctionF ρ) y‖ ≤ M * y ^ (-σ) := by
  let φ : ℂ → ℂ := fun s ↦ mellin liEta s / (s - ρ)
  obtain ⟨hinv, hmom⟩ := zetaInv_eigenfunctionF_mellin_data hρ2 hσ
  have hnorm_int : Integrable (fun τ : ℝ ↦ ‖φ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) volume := by
    simpa only [pow_zero, one_mul] using hmom 0
  have hvert : Complex.VerticalIntegrable φ σ :=
    hnorm_int.mono' (continuous_mellinRatio_vertical hσ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  refine ⟨(continuousOn_mellinInv hvert).congr fun y hy ↦ hinv y hy, ?_⟩
  let M : ℝ := (2 * Real.pi)⁻¹ * ∫ τ : ℝ, ‖φ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
  have hM : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  refine ⟨M, hM, fun y hy ↦ ?_⟩
  rw [hinv y hy]
  refine (norm_mellinInv_le σ φ hy).trans_eq ?_
  dsimp [M]
  ring

private lemma continuousOn_tailIntegral {ρ : ℂ} (hρ : ρ.re < 1 / 2) (l : ℕ) :
    ContinuousOn (tailIntegral ρ l) (Set.Ioi 0) := by
  have hρ2 : ρ.re < 2 := by linarith
  let σ₁ : ℝ := (max ρ.re 0 + 1 / 2) / 2
  have hσ₁ : max ρ.re 0 < σ₁ := by
    dsimp [σ₁]; linarith [max_lt hρ (by norm_num : (0 : ℝ) < 1 / 2)]
  have hσ₁_pos : 0 < σ₁ := lt_of_le_of_lt (le_max_right _ _) hσ₁
  obtain ⟨hcont_z, M, hM_nn, hM⟩ := continuousOn_and_norm_le_zetaInv_eigenfunctionF hρ2 hσ₁
  intro x₀ (hx₀ : 0 < x₀)
  let a : ℝ := x₀ / 2
  have ha0 : 0 < a := half_pos hx₀
  have hax₀ : a < x₀ := half_lt_self hx₀
  have hball : Set.Ioi a ∈ 𝓝 x₀ := isOpen_Ioi.mem_nhds hax₀
  have hbound_int : IntegrableOn (fun t : ℝ ↦ (M * a ^ (-σ₁) / Real.pi) * t ^ (-1 - σ₁))
      (Set.Ioi (1 / 2 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - σ₁ < -1)
      (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have htrig_cont : ContinuousOn
      (fun t : ℝ ↦ ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ))
      (Set.Ioi (1 / 2 : ℝ)) := by
    refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t (ht : 1 / 2 < t) ↦ ?_
    positivity
  have hcont_at : ContinuousAt (tailIntegral ρ l) x₀ := by
    refine continuousAt_of_dominated
      (bound := fun t : ℝ ↦ (M * a ^ (-σ₁) / Real.pi) * t ^ (-1 - σ₁)) ?_ ?_ hbound_int ?_
    · filter_upwards [hball] with x (hx : a < x)
      have hx0 : 0 < x := ha0.trans hx
      have hmaps : Set.MapsTo (fun t : ℝ ↦ x * t) (Set.Ioi (1 / 2 : ℝ)) (Set.Ioi 0) :=
        fun t (ht : 1 / 2 < t) ↦ mul_pos hx0 (by linarith)
      have hcy : ContinuousOn
          (fun t : ℝ ↦ zetaInv (eigenfunctionF ρ) (x * t) *
            ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ))
          (Set.Ioi (1 / 2 : ℝ)) :=
        (hcont_z.comp (continuous_const.mul continuous_id).continuousOn hmaps).mul htrig_cont
      exact hcy.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [hball] with x (hx : a < x)
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 / 2 < t) ↦ ?_
      have ht0 : 0 < t := by linarith
      have hx0 : 0 < x := ha0.trans hx
      have hxt0 : 0 < x * t := mul_pos hx0 ht0
      have htrig_le :
          ‖((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)‖ ≤
            (Real.pi * t)⁻¹ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos Real.pi_pos ht0)]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity) |>.trans_eq
          (one_div _)
      have hxa : x ^ (-σ₁) ≤ a ^ (-σ₁) :=
        Real.rpow_le_rpow_of_nonpos ha0 hx.le (by linarith)
      have hz := hM (x * t) hxt0
      rw [Real.mul_rpow hx0.le ht0.le] at hz
      have hpow_t : t ^ (-σ₁) * t⁻¹ = t ^ (-1 - σ₁) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; congr 1; ring
      calc ‖zetaInv (eigenfunctionF ρ) (x * t) *
              ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)‖
          = ‖zetaInv (eigenfunctionF ρ) (x * t)‖ *
              ‖((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)‖ :=
            norm_mul _ _
        _ ≤ (M * (x ^ (-σ₁) * t ^ (-σ₁))) * (Real.pi * t)⁻¹ :=
            mul_le_mul hz htrig_le (norm_nonneg _) (by positivity)
        _ ≤ (M * (a ^ (-σ₁) * t ^ (-σ₁))) * (Real.pi * t)⁻¹ := by
            gcongr
        _ = (M * a ^ (-σ₁) / Real.pi) * (t ^ (-σ₁) * t⁻¹) := by
            rw [mul_inv]; ring
        _ = (M * a ^ (-σ₁) / Real.pi) * t ^ (-1 - σ₁) := by rw [hpow_t]
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 / 2 < t) ↦ ?_
      have hxt0 : 0 < x₀ * t := mul_pos hx₀ (by linarith)
      have hzat : ContinuousAt (zetaInv (eigenfunctionF ρ)) (x₀ * t) :=
        hcont_z.continuousAt (isOpen_Ioi.mem_nhds hxt0)
      have hmul : ContinuousAt (fun x : ℝ ↦ zetaInv (eigenfunctionF ρ) (x * t)) x₀ :=
        hzat.comp (x := x₀) (continuousAt_id.mul continuousAt_const)
      exact hmul.mul continuousAt_const
  exact hcont_at.continuousWithinAt

private lemma hasDerivAt_ofReal_cpow_Ioi {c : ℂ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ c) (c * (t : ℂ) ^ (c - 1)) t := by
  simpa using (Complex.hasStrictDerivAt_cpow_const (c := c)
    (Or.inl (by simpa using ht : 0 < ((t : ℂ)).re))).hasDerivAt.comp_ofReal

private lemma norm_integral_Ioi_cpow_mul_sin_le (l : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Set.Ioi (1 / 2 : ℝ), (t : ℂ) ^ (-1 - s) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.pi : ℝ) : ℂ)‖ ≤
      (2 * (2 : ℝ) ^ (2 + s.re) / Real.pi ^ 3) * ((‖s‖ + 1) * (‖s‖ + 2)) /
        (2 * (l : ℝ) + 1) ^ 2 := by
  let ω : ℝ := (2 * (l : ℝ) + 1) * Real.pi
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hpull_pi :
      (∫ t in Set.Ioi (1 / 2 : ℝ), (t : ℂ) ^ (-1 - s) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.pi : ℝ) : ℂ)) =
      (Real.pi : ℂ)⁻¹ *
        ∫ t in Set.Ioi (1 / 2 : ℝ), (t : ℂ) ^ (-1 - s) * ((Real.sin (ω * t) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [ω, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  let u₁ : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-1 - s)
  let u₁' : ℝ → ℂ := fun t ↦ (-1 - s) * (t : ℂ) ^ (-2 - s)
  let v₁ : ℝ → ℂ := fun t ↦ -((Real.cos (ω * t) / ω : ℝ) : ℂ)
  let v₁' : ℝ → ℂ := fun t ↦ ((Real.sin (ω * t) : ℝ) : ℂ)
  have hu₁ : ∀ t ∈ Set.Ioi (1 / 2 : ℝ), HasDerivAt u₁ (u₁' t) t := fun t ht ↦ by
    simpa [u₁, u₁', show -1 - s - 1 = -2 - s by ring] using
      hasDerivAt_ofReal_cpow_Ioi (c := -1 - s) (by linarith [Set.mem_Ioi.mp ht])
  have hv₁ : ∀ t ∈ Set.Ioi (1 / 2 : ℝ), HasDerivAt v₁ (v₁' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.cos (ω * x)) (-Real.sin (ω * t) * ω) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
    have h2 : HasDerivAt (fun x : ℝ ↦ -(Real.cos (ω * x) / ω)) (Real.sin (ω * t)) t := by
      refine (h1.div_const ω).neg.congr_deriv ?_
      field_simp [hω.ne']
    simpa [v₁, v₁'] using h2.ofReal_comp
  have huv₁' : IntegrableOn (u₁ * v₁') (Set.Ioi (1 / 2 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - s.re < -1)
      (by norm_num : (0 : ℝ) < 1 / 2)).mono' ?_ ?_
    · have hcont : ContinuousOn (u₁ * v₁') (Set.Ioi (1 / 2 : ℝ)) :=
        ((contDiffOn_ofReal_cpow_Ioi (-1 - s)).continuousOn.mono
          (Set.Ioi_subset_Ioi (by norm_num))).mul
          (Continuous.continuousOn (by dsimp [v₁']; fun_prop))
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 / 2 < t) ↦ ?_
      have ht0 : 0 < t := by linarith
      dsimp only [Pi.mul_apply, u₁, v₁']
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs,
        show (-1 - s).re = -1 - s.re by simp]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) (Real.abs_sin_le_one _)
  have hu₁'v₁ : IntegrableOn (u₁' * v₁) (Set.Ioi (1 / 2 : ℝ)) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -2 - s.re < -1)
      (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (‖-1 - s‖ / ω)).mono' ?_ ?_
    · have hcont : ContinuousOn (u₁' * v₁) (Set.Ioi (1 / 2 : ℝ)) :=
        (continuousOn_const.mul ((contDiffOn_ofReal_cpow_Ioi (-2 - s)).continuousOn.mono
          (Set.Ioi_subset_Ioi (by norm_num)))).mul
          (Continuous.continuousOn (by dsimp [v₁]; fun_prop))
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 / 2 < t) ↦ ?_
      have ht0 : 0 < t := by linarith
      dsimp only [Pi.mul_apply, u₁', v₁]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_pos hω, show (-2 - s).re = -2 - s.re by simp]
      calc ‖-1 - s‖ * t ^ (-2 - s.re) * (|Real.cos (ω * t)| / ω)
          ≤ ‖-1 - s‖ * t ^ (-2 - s.re) * (1 / ω) := by
            gcongr; exact Real.abs_cos_le_one _
        _ = (‖-1 - s‖ / ω) * t ^ (-2 - s.re) := by ring
  have hzero₁ : Tendsto (u₁ * v₁) (𝓝[>] (1 / 2 : ℝ)) (𝓝 0) := by
    have hcos0 : Real.cos (ω * (1 / 2 : ℝ)) = 0 := by
      have harg : ω * (1 / 2 : ℝ) = (l : ℝ) * Real.pi + Real.pi / 2 := by dsimp [ω]; ring
      rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_nat_mul_pi, mul_zero, zero_mul,
        sub_self]
    have hval0 : (u₁ * v₁) (1 / 2 : ℝ) = 0 := by
      dsimp [Pi.mul_apply, u₁, v₁]; rw [hcos0]; simp
    have hcont : ContinuousAt (u₁ * v₁) (1 / 2 : ℝ) := by
      refine (Complex.continuousAt_ofReal_cpow_const (1 / 2) (-1 - s) (Or.inr (by norm_num))).mul
        ?_
      exact (Complex.continuous_ofReal.comp ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).div_const ω)).neg.continuousAt
    have htend : Tendsto (u₁ * v₁) (𝓝[>] (1 / 2 : ℝ)) (𝓝 ((u₁ * v₁) (1 / 2 : ℝ))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hval0] at htend
  have hinfty₁ : Tendsto (u₁ * v₁) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrpow : Tendsto (fun t : ℝ ↦ ω⁻¹ * t ^ (-(1 + s.re))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 1 + s.re)).const_mul ω⁻¹
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrpow
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
    have ht0 : 0 < t := zero_lt_one.trans ht1
    dsimp only [Pi.mul_apply, u₁, v₁]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos hω, show (-1 - s).re = -(1 + s.re) by simp; ring]
    calc t ^ (-(1 + s.re)) * (|Real.cos (ω * t)| / ω)
        ≤ t ^ (-(1 + s.re)) * (1 / ω) := by gcongr; exact Real.abs_cos_le_one _
      _ = ω⁻¹ * t ^ (-(1 + s.re)) := by ring
  have hibp₁ := integral_Ioi_mul_deriv_eq_deriv_mul hu₁ hv₁ huv₁' hu₁'v₁ hzero₁ hinfty₁
  have hibp₁_eq :
      (∫ t in Set.Ioi (1 / 2 : ℝ), (t : ℂ) ^ (-1 - s) * ((Real.sin (ω * t) : ℝ) : ℂ)) =
        -((1 + s) / (ω : ℂ)) *
          ∫ t in Set.Ioi (1 / 2 : ℝ), (t : ℂ) ^ (-2 - s) * ((Real.cos (ω * t) : ℝ) : ℂ) := by
    calc (∫ t in Set.Ioi (1 / 2 : ℝ), u₁ t * v₁' t)
        = 0 - 0 - ∫ t in Set.Ioi (1 / 2 : ℝ), u₁' t * v₁ t := hibp₁
      _ = - ∫ t in Set.Ioi (1 / 2 : ℝ),
            ((1 + s) / (ω : ℂ)) * ((t : ℂ) ^ (-2 - s) * ((Real.cos (ω * t) : ℝ) : ℂ)) := by
          rw [sub_zero, zero_sub]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          dsimp only [u₁', v₁]
          rw [Complex.ofReal_div]
          ring
      _ = -((1 + s) / (ω : ℂ)) *
            ∫ t in Set.Ioi (1 / 2 : ℝ), (t : ℂ) ^ (-2 - s) * ((Real.cos (ω * t) : ℝ) : ℂ) := by
          rw [integral_const_mul]; ring
  let u₂ : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-2 - s)
  let u₂' : ℝ → ℂ := fun t ↦ (-2 - s) * (t : ℂ) ^ (-3 - s)
  let v₂ : ℝ → ℂ := fun t ↦ ((Real.sin (ω * t) / ω : ℝ) : ℂ)
  let v₂' : ℝ → ℂ := fun t ↦ ((Real.cos (ω * t) : ℝ) : ℂ)
  have hu₂ : ∀ t ∈ Set.Ioi (1 / 2 : ℝ), HasDerivAt u₂ (u₂' t) t := fun t ht ↦ by
    simpa [u₂, u₂', show -2 - s - 1 = -3 - s by ring] using
      hasDerivAt_ofReal_cpow_Ioi (c := -2 - s) (by linarith [Set.mem_Ioi.mp ht])
  have hv₂ : ∀ t ∈ Set.Ioi (1 / 2 : ℝ), HasDerivAt v₂ (v₂' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x)) (Real.cos (ω * t) * ω) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x) / ω) (Real.cos (ω * t)) t := by
      refine (h1.div_const ω).congr_deriv ?_
      field_simp [hω.ne']
    simpa [v₂, v₂'] using h2.ofReal_comp
  have huv₂' : IntegrableOn (u₂ * v₂') (Set.Ioi (1 / 2 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -2 - s.re < -1)
      (by norm_num : (0 : ℝ) < 1 / 2)).mono' ?_ ?_
    · have hcont : ContinuousOn (u₂ * v₂') (Set.Ioi (1 / 2 : ℝ)) :=
        ((contDiffOn_ofReal_cpow_Ioi (-2 - s)).continuousOn.mono
          (Set.Ioi_subset_Ioi (by norm_num))).mul
          (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
            (continuous_const.mul continuous_id))).continuousOn
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 / 2 < t) ↦ ?_
      have ht0 : 0 < t := by linarith
      dsimp only [Pi.mul_apply, u₂, v₂']
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs,
        show (-2 - s).re = -2 - s.re by simp]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) (Real.abs_cos_le_one _)
  have hu₂'v₂ : IntegrableOn (u₂' * v₂) (Set.Ioi (1 / 2 : ℝ)) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -3 - s.re < -1)
      (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (‖-2 - s‖ / ω)).mono' ?_ ?_
    · have hcont : ContinuousOn (u₂' * v₂) (Set.Ioi (1 / 2 : ℝ)) :=
        (continuousOn_const.mul ((contDiffOn_ofReal_cpow_Ioi (-3 - s)).continuousOn.mono
          (Set.Ioi_subset_Ioi (by norm_num)))).mul
          (Complex.continuous_ofReal.comp ((Real.continuous_sin.comp
            (continuous_const.mul continuous_id)).div_const ω)).continuousOn
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 / 2 < t) ↦ ?_
      have ht0 : 0 < t := by linarith
      dsimp only [Pi.mul_apply, u₂', v₂]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_pos hω, show (-3 - s).re = -3 - s.re by simp]
      calc ‖-2 - s‖ * t ^ (-3 - s.re) * (|Real.sin (ω * t)| / ω)
          ≤ ‖-2 - s‖ * t ^ (-3 - s.re) * (1 / ω) := by
            gcongr; exact Real.abs_sin_le_one _
        _ = (‖-2 - s‖ / ω) * t ^ (-3 - s.re) := by ring
  have hzero₂ : Tendsto (u₂ * v₂) (𝓝[>] (1 / 2 : ℝ)) (𝓝 ((u₂ * v₂) (1 / 2 : ℝ))) := by
    have hcont : ContinuousAt (u₂ * v₂) (1 / 2 : ℝ) :=
      (Complex.continuousAt_ofReal_cpow_const (1 / 2) (-2 - s) (Or.inr (by norm_num))).mul
        (Complex.continuous_ofReal.comp ((Real.continuous_sin.comp
          (continuous_const.mul continuous_id)).div_const ω)).continuousAt
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hinfty₂ : Tendsto (u₂ * v₂) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrpow : Tendsto (fun t : ℝ ↦ ω⁻¹ * t ^ (-(2 + s.re))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 + s.re)).const_mul ω⁻¹
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrpow
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
    have ht0 : 0 < t := zero_lt_one.trans ht1
    dsimp only [Pi.mul_apply, u₂, v₂]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos hω, show (-2 - s).re = -(2 + s.re) by simp; ring]
    calc t ^ (-(2 + s.re)) * (|Real.sin (ω * t)| / ω)
        ≤ t ^ (-(2 + s.re)) * (1 / ω) := by gcongr; exact Real.abs_sin_le_one _
      _ = ω⁻¹ * t ^ (-(2 + s.re)) := by ring
  have hibp₂ := integral_Ioi_mul_deriv_eq_deriv_mul hu₂ hv₂ huv₂' hu₂'v₂ hzero₂ hinfty₂
  have hhalf_pow : (1 / 2 : ℝ) ^ (-2 - s.re) = (2 : ℝ) ^ (2 + s.re) := by
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
    congr 1; ring
  have hbd_end : ‖(u₂ * v₂) (1 / 2 : ℝ)‖ ≤ (2 : ℝ) ^ (2 + s.re) / ω := by
    dsimp only [Pi.mul_apply, u₂, v₂]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hω,
      show (-2 - s).re = -2 - s.re by simp, hhalf_pow]
    calc (2 : ℝ) ^ (2 + s.re) * (|Real.sin (ω * (1 / 2))| / ω)
        ≤ (2 : ℝ) ^ (2 + s.re) * (1 / ω) := by gcongr; exact Real.abs_sin_le_one _
      _ = (2 : ℝ) ^ (2 + s.re) / ω := by ring
  have hrpow3_int : (∫ t in Set.Ioi (1 / 2 : ℝ), t ^ (-3 - s.re)) =
      (2 : ℝ) ^ (2 + s.re) / (2 + s.re) := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -3 - s.re < -1) (by norm_num : (0 : ℝ) < 1 / 2),
      show (-3 - s.re + 1 : ℝ) = -(2 + s.re) by ring, one_div, Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, neg_neg]
    have hne : 2 + s.re ≠ 0 := by linarith
    field_simp [hne]
  have hbd_int : ‖∫ t in Set.Ioi (1 / 2 : ℝ), u₂' t * v₂ t‖ ≤
      (‖s‖ + 2) * (2 : ℝ) ^ (2 + s.re) / ω := by
    have hr3 := integrableOn_Ioi_rpow_of_lt (by linarith : -3 - s.re < -1)
      (by norm_num : (0 : ℝ) < 1 / 2)
    have hle := norm_integral_le_of_norm_le (hr3.const_mul (‖-2 - s‖ / ω))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 / 2 < t) ↦ by
        have ht0 : 0 < t := by linarith
        change ‖((-2 - s) * (t : ℂ) ^ (-3 - s)) * ((Real.sin (ω * t) / ω : ℝ) : ℂ)‖ ≤ _
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
          Real.norm_eq_abs, abs_div, abs_of_pos hω, show (-3 - s).re = -3 - s.re by simp]
        calc ‖-2 - s‖ * t ^ (-3 - s.re) * (|Real.sin (ω * t)| / ω)
            ≤ ‖-2 - s‖ * t ^ (-3 - s.re) * (1 / ω) := by
              gcongr; exact Real.abs_sin_le_one _
          _ = (‖-2 - s‖ / ω) * t ^ (-3 - s.re) := by ring)
    rw [integral_const_mul, hrpow3_int] at hle
    have hnorm2 : ‖-2 - s‖ ≤ ‖s‖ + 2 := by
      have h1 : -2 - s = -(s + 2) := by ring
      rw [h1, norm_neg]
      exact (norm_add_le s 2).trans (by simp)
    have hdiv_le : (2 : ℝ) ^ (2 + s.re) / (2 + s.re) ≤ (2 : ℝ) ^ (2 + s.re) :=
      div_le_self (by positivity) (by linarith)
    calc ‖∫ t in Set.Ioi (1 / 2 : ℝ), u₂' t * v₂ t‖
        ≤ (‖-2 - s‖ / ω) * ((2 : ℝ) ^ (2 + s.re) / (2 + s.re)) := hle
      _ ≤ ((‖s‖ + 2) / ω) * (2 : ℝ) ^ (2 + s.re) :=
          mul_le_mul (div_le_div_of_nonneg_right hnorm2 hω.le) hdiv_le (by positivity)
            (by positivity)
      _ = (‖s‖ + 2) * (2 : ℝ) ^ (2 + s.re) / ω := by ring
  have hI₂_bd :
      ‖∫ t in Set.Ioi (1 / 2 : ℝ), (t : ℂ) ^ (-2 - s) * ((Real.cos (ω * t) : ℝ) : ℂ)‖ ≤
        2 * (2 : ℝ) ^ (2 + s.re) * (‖s‖ + 2) / ω := by
    have heq : (∫ t in Set.Ioi (1 / 2 : ℝ), (t : ℂ) ^ (-2 - s) * ((Real.cos (ω * t) : ℝ) : ℂ)) =
        -((u₂ * v₂) (1 / 2 : ℝ) + ∫ t in Set.Ioi (1 / 2 : ℝ), u₂' t * v₂ t) := by
      change (∫ t in Set.Ioi (1 / 2 : ℝ), u₂ t * v₂' t) = _
      rw [hibp₂]; ring
    rw [heq, norm_neg]
    refine (norm_add_le _ _).trans ?_
    have h1 : 1 ≤ ‖s‖ + 2 := by linarith [norm_nonneg s]
    calc ‖(u₂ * v₂) (1 / 2 : ℝ)‖ + ‖∫ t in Set.Ioi (1 / 2 : ℝ), u₂' t * v₂ t‖
        ≤ (2 : ℝ) ^ (2 + s.re) / ω + (‖s‖ + 2) * (2 : ℝ) ^ (2 + s.re) / ω :=
          add_le_add hbd_end hbd_int
      _ ≤ (‖s‖ + 2) * (2 : ℝ) ^ (2 + s.re) / ω + (‖s‖ + 2) * (2 : ℝ) ^ (2 + s.re) / ω := by
          gcongr
          simpa using mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2 : ℝ) ^ (2 + s.re))
      _ = 2 * (2 : ℝ) ^ (2 + s.re) * (‖s‖ + 2) / ω := by ring
  have hnorm1 : ‖1 + s‖ ≤ ‖s‖ + 1 := by
    rw [add_comm]; exact (norm_add_le s 1).trans (by simp)
  rw [hpull_pi, hibp₁_eq, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_neg, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hω.le]
  calc Real.pi⁻¹ * ((‖1 + s‖ / ω) *
          ‖∫ t in Set.Ioi (1 / 2 : ℝ), (t : ℂ) ^ (-2 - s) * ((Real.cos (ω * t) : ℝ) : ℂ)‖)
      ≤ Real.pi⁻¹ * (((‖s‖ + 1) / ω) * (2 * (2 : ℝ) ^ (2 + s.re) * (‖s‖ + 2) / ω)) := by
        gcongr
    _ = (2 * (2 : ℝ) ^ (2 + s.re) / Real.pi ^ 3) * ((‖s‖ + 1) * (‖s‖ + 2)) /
          (2 * (l : ℝ) + 1) ^ 2 := by
        have hω_ne : ω ≠ 0 := hω.ne'
        have hl_ne : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
        field_simp
        dsimp [ω]
        ring

private lemma norm_tailIntegral_le_of_abscissa {ρ : ℂ} (hρ2 : ρ.re < 2)
    {σ : ℝ} (hσ : max ρ.re 0 < σ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (l : ℕ) {x : ℝ}, 0 < x →
      ‖tailIntegral ρ l x‖ ≤ A * x ^ (-σ) / (2 * (l : ℝ) + 1) ^ 2 := by
  have hσ_pos : 0 < σ := lt_of_le_of_lt (le_max_right ρ.re 0) hσ
  let φ : ℂ → ℂ := fun s ↦ mellin liEta s / (s - ρ)
  let sFn : ℝ → ℂ := fun τ ↦ (σ : ℂ) + (τ : ℂ) * Complex.I
  obtain ⟨hinv, hmom⟩ := zetaInv_eigenfunctionF_mellin_data hρ2 hσ
  have hφ_cont : Continuous (fun τ : ℝ ↦ φ (sFn τ)) := continuous_mellinRatio_vertical hσ
  have hφ_int : ∀ n : ℕ, Integrable (fun τ : ℝ ↦ ‖sFn τ‖ ^ n * ‖φ (sFn τ)‖) volume := hmom
  have hφ_int0 : Integrable (fun τ : ℝ ↦ ‖φ (sFn τ)‖) volume := by
    simpa only [pow_zero, one_mul] using hφ_int 0
  let Cσ : ℝ := 2 * (2 : ℝ) ^ (2 + σ) / Real.pi ^ 3
  let Jφ : ℝ := ∫ τ : ℝ, (‖sFn τ‖ ^ 2 + 3 * ‖sFn τ‖ + 2) * ‖φ (sFn τ)‖
  have hJφ_int : Integrable (fun τ : ℝ ↦ (‖sFn τ‖ ^ 2 + 3 * ‖sFn τ‖ + 2) * ‖φ (sFn τ)‖) volume := by
    have hsum := (hφ_int 2).add (((hφ_int 1).const_mul 3).add (hφ_int0.const_mul 2))
    refine hsum.congr (Filter.Eventually.of_forall fun τ ↦ ?_)
    dsimp only [Pi.add_apply]; ring
  let A : ℝ := max ((2 * Real.pi)⁻¹ * Cσ * Jφ) 1
  have hA_pos : 0 < A := by positivity
  refine ⟨A, hA_pos, fun l x hx ↦ ?_⟩
  let G : ℝ × ℝ → ℂ := fun p ↦
    ((x * p.1 : ℝ) : ℂ) ^ (-sFn p.2) * φ (sFn p.2) *
      ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * p.1) / (Real.pi * p.1) : ℝ) : ℂ)
  have hG_cont : ContinuousOn G (Set.Ioi (1 / 2 : ℝ) ×ˢ Set.univ) := by
    have hpow : ContinuousOn (fun p : ℝ × ℝ ↦ ((x * p.1 : ℝ) : ℂ) ^ (-sFn p.2))
        (Set.Ioi (1 / 2 : ℝ) ×ˢ Set.univ) := by
      refine ContinuousOn.cpow
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)).continuousOn)
        ((continuous_const.add (Complex.continuous_ofReal.comp continuous_snd |>.mul
          continuous_const)).neg.continuousOn) fun p hp ↦ ?_
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      have hp1 : 1 / 2 < p.1 := Set.mem_Ioi.mp hp.1
      simpa using mul_pos hx (by linarith)
    have htrig : ContinuousOn
        (fun p : ℝ × ℝ ↦
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * p.1) / (Real.pi * p.1) : ℝ) : ℂ))
        (Set.Ioi (1 / 2 : ℝ) ×ˢ Set.univ) := by
      refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_
      have hp1 : 1 / 2 < p.1 := hp.1
      positivity
    exact (hpow.mul (hφ_cont.comp continuous_snd).continuousOn).mul htrig
  have hG_int : Integrable G ((volume.restrict (Set.Ioi (1 / 2 : ℝ))).prod volume) := by
    have ht_int : IntegrableOn (fun t : ℝ ↦ (x ^ (-σ) / Real.pi) * t ^ (-1 - σ))
        (Set.Ioi (1 / 2 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - σ < -1)
        (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    refine (ht_int.mul_prod hφ_int0).mono' ?_ ?_
    · rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
      exact hG_cont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
    · rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
      refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod MeasurableSet.univ)
        fun p ⟨(hp1 : 1 / 2 < p.1), _⟩ ↦ ?_
      have ht0 : 0 < p.1 := by linarith
      have hxt0 : 0 < x * p.1 := mul_pos hx ht0
      dsimp only [G]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxt0,
        show (-sFn p.2).re = -σ by simp [sFn], Real.mul_rpow hx.le ht0.le,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos Real.pi_pos ht0)]
      have hsin_le : |Real.sin ((2 * (l : ℝ) + 1) * Real.pi * p.1)| / (Real.pi * p.1) ≤
          Real.pi⁻¹ * p.1⁻¹ := by
        calc |Real.sin ((2 * (l : ℝ) + 1) * Real.pi * p.1)| / (Real.pi * p.1)
            ≤ 1 / (Real.pi * p.1) :=
              div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
          _ = Real.pi⁻¹ * p.1⁻¹ := by rw [one_div, mul_inv, mul_comm]
      have hpow_t : p.1 ^ (-σ) * p.1⁻¹ = p.1 ^ (-1 - σ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; congr 1; ring
      calc (x ^ (-σ) * p.1 ^ (-σ)) * ‖φ (sFn p.2)‖ *
              (|Real.sin ((2 * (l : ℝ) + 1) * Real.pi * p.1)| / (Real.pi * p.1))
          ≤ (x ^ (-σ) * p.1 ^ (-σ)) * ‖φ (sFn p.2)‖ * (Real.pi⁻¹ * p.1⁻¹) :=
            mul_le_mul_of_nonneg_left hsin_le (by positivity)
        _ = (x ^ (-σ) / Real.pi) * (p.1 ^ (-σ) * p.1⁻¹) * ‖φ (sFn p.2)‖ := by ring
        _ = ((x ^ (-σ) / Real.pi) * p.1 ^ (-1 - σ)) * ‖φ (sFn p.2)‖ := by rw [hpow_t]
  have htail_eq : tailIntegral ρ l x =
      (1 / (2 * Real.pi) : ℝ) • ∫ τ : ℝ, ∫ t in Set.Ioi (1 / 2 : ℝ), G (t, τ) := by
    have hcongr : tailIntegral ρ l x =
        ∫ t in Set.Ioi (1 / 2 : ℝ), (1 / (2 * Real.pi) : ℝ) • ∫ τ : ℝ, G (t, τ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 / 2 < t) ↦ ?_
      have hxt0 : 0 < x * t := mul_pos hx (by linarith)
      rw [hinv (x * t) hxt0, mellinInv, smul_mul_assoc, ← integral_mul_const]
      congr 1
    rw [hcongr, integral_smul, MeasureTheory.integral_integral_swap hG_int]
  have hinner_bd : ∀ τ : ℝ,
      ‖∫ t in Set.Ioi (1 / 2 : ℝ), G (t, τ)‖ ≤
        (Cσ * x ^ (-σ) / (2 * (l : ℝ) + 1) ^ 2) *
          ((‖sFn τ‖ ^ 2 + 3 * ‖sFn τ‖ + 2) * ‖φ (sFn τ)‖) := by
    intro τ
    have heq_t : (∫ t in Set.Ioi (1 / 2 : ℝ), G (t, τ)) =
        ((x : ℂ) ^ (-sFn τ) * φ (sFn τ)) *
          ∫ t in Set.Ioi (1 / 2 : ℝ), (t : ℂ) ^ (-1 - sFn τ) *
            ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.pi : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 / 2 < t) ↦ ?_
      have ht0 : 0 < t := by linarith
      have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      dsimp only [G]
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le ht0.le]
      have htrig_split :
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ) =
            (t : ℂ)⁻¹ * ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.pi : ℝ) : ℂ) := by
        push_cast; field_simp [ht_c]
      have ht_pow : (t : ℂ) ^ (-sFn τ) * (t : ℂ)⁻¹ = (t : ℂ) ^ (-1 - sFn τ) := by
        rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ ht_c]
        congr 1; ring
      calc ((x : ℂ) ^ (-sFn τ) * (t : ℂ) ^ (-sFn τ)) * φ (sFn τ) *
              ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)
          = ((x : ℂ) ^ (-sFn τ) * φ (sFn τ)) *
              (((t : ℂ) ^ (-sFn τ) * (t : ℂ)⁻¹) *
                ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.pi : ℝ) : ℂ)) := by
            rw [htrig_split]; ring
        _ = ((x : ℂ) ^ (-sFn τ) * φ (sFn τ)) *
              ((t : ℂ) ^ (-1 - sFn τ) *
                ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.pi : ℝ) : ℂ)) := by
            rw [ht_pow]
    have hsre : (sFn τ).re = σ := by simp [sFn]
    have hsin := norm_integral_Ioi_cpow_mul_sin_le l (by rw [hsre]; exact hσ_pos)
    rw [hsre] at hsin
    rw [heq_t, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      show (-sFn τ).re = -σ by simp [sFn]]
    calc x ^ (-σ) * ‖φ (sFn τ)‖ *
          ‖∫ t in Set.Ioi (1 / 2 : ℝ), (t : ℂ) ^ (-1 - sFn τ) *
            ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.pi : ℝ) : ℂ)‖
        ≤ x ^ (-σ) * ‖φ (sFn τ)‖ *
            (Cσ * ((‖sFn τ‖ + 1) * (‖sFn τ‖ + 2)) / (2 * (l : ℝ) + 1) ^ 2) := by
          gcongr
      _ = (Cσ * x ^ (-σ) / (2 * (l : ℝ) + 1) ^ 2) *
            ((‖sFn τ‖ ^ 2 + 3 * ‖sFn τ‖ + 2) * ‖φ (sFn τ)‖) := by
          dsimp [Cσ]; ring
  have hτ_int : Integrable (fun τ : ℝ ↦ ∫ t in Set.Ioi (1 / 2 : ℝ), G (t, τ)) volume :=
    hG_int.integral_prod_right
  have hint_bd : (∫ τ : ℝ, ‖∫ t in Set.Ioi (1 / 2 : ℝ), G (t, τ)‖) ≤
      (Cσ * x ^ (-σ) / (2 * (l : ℝ) + 1) ^ 2) * Jφ := by
    calc (∫ τ : ℝ, ‖∫ t in Set.Ioi (1 / 2 : ℝ), G (t, τ)‖)
        ≤ ∫ τ : ℝ, (Cσ * x ^ (-σ) / (2 * (l : ℝ) + 1) ^ 2) *
            ((‖sFn τ‖ ^ 2 + 3 * ‖sFn τ‖ + 2) * ‖φ (sFn τ)‖) :=
          integral_mono hτ_int.norm (hJφ_int.const_mul _) hinner_bd
      _ = (Cσ * x ^ (-σ) / (2 * (l : ℝ) + 1) ^ 2) * Jφ := integral_const_mul _ _
  rw [htail_eq, norm_smul, Real.norm_of_nonneg (by positivity), one_div]
  calc (2 * Real.pi)⁻¹ * ‖∫ τ : ℝ, ∫ t in Set.Ioi (1 / 2 : ℝ), G (t, τ)‖
      ≤ (2 * Real.pi)⁻¹ * ∫ τ : ℝ, ‖∫ t in Set.Ioi (1 / 2 : ℝ), G (t, τ)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ((Cσ * x ^ (-σ) / (2 * (l : ℝ) + 1) ^ 2) * Jφ) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = ((2 * Real.pi)⁻¹ * Cσ * Jφ) * x ^ (-σ) / (2 * (l : ℝ) + 1) ^ 2 := by ring
    _ ≤ A * x ^ (-σ) / (2 * (l : ℝ) + 1) ^ 2 := by
        gcongr; exact le_max_left _ _

/-- Tail $L^2(0, \infty)$ estimate for the sine-tail integral of $Z^{-1}F_\rho$ when
$\mathrm{Re}\,\rho < 1/2$, proving the decay $O((2l + 1)^{-4})$. -/
theorem lem3_4 {ρ : ℂ} (hρ : ρ.re < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ,
      IntegrableOn (fun x : ℝ ↦
        ‖∫ t in Set.Ioi (1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)‖ ^ 2)
        (Set.Ioi 0) ∧
      (∫ x in Set.Ioi (0 : ℝ),
        ‖∫ t in Set.Ioi (1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)‖ ^ 2) ≤
        C / (2 * (l : ℝ) + 1) ^ 4 := by
  have hρ2 : ρ.re < 2 := by linarith
  let σ₁ : ℝ := (max ρ.re 0 + 1 / 2) / 2
  have hσ₁ : max ρ.re 0 < σ₁ := by
    dsimp [σ₁]; linarith [max_lt hρ (by norm_num : (0 : ℝ) < 1 / 2)]
  have hσ₁_lt : σ₁ < 1 / 2 := by
    dsimp [σ₁]; linarith [max_lt hρ (by norm_num : (0 : ℝ) < 1 / 2)]
  have hσ₂ : max ρ.re 0 < (1 : ℝ) := lt_trans (max_lt hρ (by norm_num : (0 : ℝ) < 1 / 2))
    (by norm_num)
  obtain ⟨A₁, hA₁_pos, hA₁⟩ := norm_tailIntegral_le_of_abscissa hρ2 hσ₁
  obtain ⟨A₂, hA₂_pos, hA₂⟩ := norm_tailIntegral_le_of_abscissa hρ2 hσ₂
  have hrpow₁_int : IntegrableOn (fun x : ℝ ↦ x ^ (-2 * σ₁)) (Set.Ioc 0 1) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (by linarith : -1 < -2 * σ₁)
    rwa [intervalIntegrable_iff, Set.uIoc_of_le zero_le_one] at h
  have hrpow₂_int : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
  let I₁ : ℝ := ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (-2 * σ₁)
  let I₂ : ℝ := ∫ x in Set.Ioi (1 : ℝ), x ^ (-2 : ℝ)
  let C : ℝ := max (A₁ ^ 2 * I₁ + A₂ ^ 2 * I₂) 1
  refine ⟨C, by positivity, fun l ↦ ?_⟩
  change IntegrableOn (fun x : ℝ ↦ ‖tailIntegral ρ l x‖ ^ 2) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi (0 : ℝ), ‖tailIntegral ρ l x‖ ^ 2) ≤ C / (2 * (l : ℝ) + 1) ^ 4
  have hmeas_sq : AEStronglyMeasurable (fun x : ℝ ↦ ‖tailIntegral ρ l x‖ ^ 2)
      (volume.restrict (Set.Ioi 0)) :=
    ((continuous_norm.comp_continuousOn (continuousOn_tailIntegral hρ l)).pow
      2).aestronglyMeasurable measurableSet_Ioi
  have hden_pos : 0 < (2 * (l : ℝ) + 1) ^ 4 := by positivity
  have hbot : IntegrableOn (fun x : ℝ ↦ ‖tailIntegral ρ l x‖ ^ 2) (Set.Ioc 0 1) := by
    refine (hrpow₁_int.const_mul (A₁ ^ 2 / (2 * (l : ℝ) + 1) ^ 4)).mono'
      (hmeas_sq.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x ⟨(hx0 : 0 < x), _⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := sq_le_sq' (by linarith [norm_nonneg (tailIntegral ρ l x),
      show (0 : ℝ) ≤ A₁ * x ^ (-σ₁) / (2 * (l : ℝ) + 1) ^ 2 by positivity]) (hA₁ l hx0)
    have hpow : (x ^ (-σ₁)) ^ 2 = x ^ (-2 * σ₁) := by
      rw [← Real.rpow_natCast (x ^ (-σ₁)) 2, ← Real.rpow_mul hx0.le]
      congr 1; ring
    refine h1.trans_eq ?_
    rw [div_pow, mul_pow, hpow]
    ring
  have htop : IntegrableOn (fun x : ℝ ↦ ‖tailIntegral ρ l x‖ ^ 2) (Set.Ioi 1) := by
    refine (hrpow₂_int.const_mul (A₂ ^ 2 / (2 * (l : ℝ) + 1) ^ 4)).mono'
      (hmeas_sq.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx1 : 1 < x) ↦ ?_)
    have hx0 : 0 < x := zero_lt_one.trans hx1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := sq_le_sq' (by linarith [norm_nonneg (tailIntegral ρ l x),
      show (0 : ℝ) ≤ A₂ * x ^ (-1 : ℝ) / (2 * (l : ℝ) + 1) ^ 2 by positivity]) (hA₂ l hx0)
    have hpow : (x ^ (-1 : ℝ)) ^ 2 = x ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast (x ^ (-1 : ℝ)) 2, ← Real.rpow_mul hx0.le]
      congr 1; ring
    refine h1.trans_eq ?_
    rw [div_pow, mul_pow, hpow]
    ring
  have hint_all : IntegrableOn (fun x : ℝ ↦ ‖tailIntegral ρ l x‖ ^ 2) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hbot.union htop
  refine ⟨hint_all, ?_⟩
  have hbot_int : (∫ x in Set.Ioc (0 : ℝ) 1, ‖tailIntegral ρ l x‖ ^ 2) ≤
      (A₁ ^ 2 * I₁) / (2 * (l : ℝ) + 1) ^ 4 := by
    have hm := setIntegral_mono_on hbot (hrpow₁_int.const_mul (A₁ ^ 2 / (2 * (l : ℝ) + 1) ^ 4))
      measurableSet_Ioc fun x ⟨(hx0 : 0 < x), _⟩ ↦ by
        have h1 := sq_le_sq' (by linarith [norm_nonneg (tailIntegral ρ l x),
          show (0 : ℝ) ≤ A₁ * x ^ (-σ₁) / (2 * (l : ℝ) + 1) ^ 2 by positivity]) (hA₁ l hx0)
        have hpow : (x ^ (-σ₁)) ^ 2 = x ^ (-2 * σ₁) := by
          rw [← Real.rpow_natCast (x ^ (-σ₁)) 2, ← Real.rpow_mul hx0.le]
          congr 1; ring
        refine h1.trans_eq ?_
        rw [div_pow, mul_pow, hpow]
        ring
    refine hm.trans_eq ?_
    rw [integral_const_mul]
    dsimp [I₁]; ring
  have htop_int : (∫ x in Set.Ioi (1 : ℝ), ‖tailIntegral ρ l x‖ ^ 2) ≤
      (A₂ ^ 2 * I₂) / (2 * (l : ℝ) + 1) ^ 4 := by
    have hm := setIntegral_mono_on htop (hrpow₂_int.const_mul (A₂ ^ 2 / (2 * (l : ℝ) + 1) ^ 4))
      measurableSet_Ioi fun x (hx1 : 1 < x) ↦ by
        have hx0 : 0 < x := zero_lt_one.trans hx1
        have h1 := sq_le_sq' (by linarith [norm_nonneg (tailIntegral ρ l x),
          show (0 : ℝ) ≤ A₂ * x ^ (-1 : ℝ) / (2 * (l : ℝ) + 1) ^ 2 by positivity]) (hA₂ l hx0)
        have hpow : (x ^ (-1 : ℝ)) ^ 2 = x ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast (x ^ (-1 : ℝ)) 2, ← Real.rpow_mul hx0.le]
          congr 1; ring
        refine h1.trans_eq ?_
        rw [div_pow, mul_pow, hpow]
        ring
    refine hm.trans_eq ?_
    rw [integral_const_mul]
    dsimp [I₂]; ring
  have hunion : (∫ x in Set.Ioi (0 : ℝ), ‖tailIntegral ρ l x‖ ^ 2) =
      (∫ x in Set.Ioc (0 : ℝ) 1, ‖tailIntegral ρ l x‖ ^ 2) +
        ∫ x in Set.Ioi (1 : ℝ), ‖tailIntegral ρ l x‖ ^ 2 := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hbot htop
  rw [hunion]
  calc (∫ x in Set.Ioc (0 : ℝ) 1, ‖tailIntegral ρ l x‖ ^ 2) +
        ∫ x in Set.Ioi (1 : ℝ), ‖tailIntegral ρ l x‖ ^ 2
      ≤ (A₁ ^ 2 * I₁) / (2 * (l : ℝ) + 1) ^ 4 + (A₂ ^ 2 * I₂) / (2 * (l : ℝ) + 1) ^ 4 :=
        add_le_add hbot_int htop_int
    _ = (A₁ ^ 2 * I₁ + A₂ ^ 2 * I₂) / (2 * (l : ℝ) + 1) ^ 4 := by ring
    _ ≤ C / (2 * (l : ℝ) + 1) ^ 4 := by gcongr; exact le_max_left _ _

/-- The $L^2(0, \infty)$ membership and $O((2l + 1)^{-2})$ norm bound for the sine-tail integral
of $Z^{-1}F_\rho$ when $\mathrm{Re}\,\rho < 1/2$. -/
theorem lem3_4_memLp {ρ : ℂ} (hρ : ρ.re < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ,
      MemLp (fun x : ℝ ↦
        ∫ t in Set.Ioi (1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ))
        2 (volume.restrict (Set.Ioi 0)) ∧
      (eLpNorm (fun x : ℝ ↦
        ∫ t in Set.Ioi (1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ))
        2 (volume.restrict (Set.Ioi 0))).toReal ≤ C / (2 * (l : ℝ) + 1) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := lem3_4 hρ
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀_pos, fun l ↦ ?_⟩
  obtain ⟨hsq_int, hsq_le⟩ := hC₀ l
  have hT_meas : AEStronglyMeasurable (tailIntegral ρ l) (volume.restrict (Set.Ioi 0)) :=
    (continuousOn_tailIntegral hρ l).aestronglyMeasurable measurableSet_Ioi
  have hmem : MemLp (tailIntegral ρ l) 2 (volume.restrict (Set.Ioi 0)) :=
    (memLp_two_iff_integrable_sq_norm hT_meas).mpr hsq_int
  refine ⟨hmem, ?_⟩
  have heLp_eq : (eLpNorm (tailIntegral ρ l) 2 (volume.restrict (Set.Ioi 0))).toReal =
      Real.sqrt (∫ x in Set.Ioi (0 : ℝ), ‖tailIntegral ρ l x‖ ^ 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hT_meas,
      ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
    congr 1
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)
      (hT_meas.norm.pow 2)]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [← Real.rpow_natCast (‖tailIntegral ρ l x‖) 2, Nat.cast_ofNat,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, ofReal_norm]
  change (eLpNorm (tailIntegral ρ l) 2 (volume.restrict (Set.Ioi 0))).toReal ≤ _
  rw [heLp_eq]
  refine (Real.sqrt_le_sqrt hsq_le).trans_eq ?_
  rw [Real.sqrt_div hC₀_pos.le,
    show (2 * (l : ℝ) + 1) ^ 4 = ((2 * (l : ℝ) + 1) ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

end Papers.arxiv_2404_11902
