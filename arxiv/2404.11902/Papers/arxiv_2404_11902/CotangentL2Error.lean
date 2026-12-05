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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2404_11902.Eigenfunction
public import Papers.arxiv_2404_11902.HMinus
public import Papers.arxiv_2404_11902.HilbertPolyaSpace

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.MellinTransform.Strip
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2404_11902.EigenfunctionZetaInvMellin
import Papers.arxiv_2404_11902.FourierDirichletKernel
import Papers.arxiv_2404_11902.L2ErrorLemmas
import Papers.arxiv_2404_11902.RemainderL2Error
import Papers.arxiv_2404_11902.Section3Bounds
import Papers.arxiv_2404_11902.TailL2Error

/-!
# Cotangent Defect $L^2$ Estimate (`lem3.3`) and Theorem 1.3 (`thm1.3`)

This module formalizes the repaired Lemma 3.3 under the hypothesis
$\mathrm{Re}\,\rho < 1/2$ and Theorem 1.3 of Xian-Jin Li, *"On the spectrum of
a differential operator on a Hilbert–Pólya space"* (`arXiv:2404.11902`), proved under standard
Lean axioms.

## Main declarations

* `lem3_3`: repaired $L^2(0, \infty)$ bound
  $\int_0^\infty \|C_l(x)\|^2\,dx \le C / (2l + 1)^2$ for $\mathrm{Re}\,\rho < 1/2$, where
  $C_l(x) = \int_0^{1/2} Z^{-1}F_\rho(xt)\left(\frac{1}{\pi t} - \frac{1}{\sin \pi t}\right)
  \sin((2l+1)\pi t)\,dt$.
* `lem3_3_memLp`: corresponding `MemLp` membership and $O((2l + 1)^{-1})$ norm bound on
  $(0, \infty)$.
* `thm1_3`: **Theorem 1.3** proving the $L^2(0, \infty)$ bound
  $\|x^{-1}\sum_{m=1}^l \mathfrak{F}Z^{-1}F_\rho(m/x) - F_\rho(x) -
  \delta_{l, F_\rho}(x)\|_{L^2(0,\infty)} \le C / (2l + 1)$ for every $\rho \in \mathbb{C}$ with
  $\mathrm{Re}\,\rho < 1/2$.
-/

public section

open Complex MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2404_11902

private noncomputable def cotDefectIntegral (ρ : ℂ) (l : ℕ) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
    ((cotPiDefect t * Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)

private lemma cotDefectIntegral_eq_sub (ρ : ℂ) (l : ℕ) (x : ℝ) :
    cotDefectIntegral ρ l x =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
        (((1 / (Real.pi * t) - 1 / Real.sin (Real.pi * t)) *
          Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ) := by
  refine intervalIntegral.integral_congr_ae (ae_of_all volume fun t ht ↦ ?_)
  rw [Set.uIoc_of_le (by norm_num)] at ht
  rw [cotPiDefect_eq_sub ht.1.ne' (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩), one_div, one_div]

private lemma continuous_mellinRatio_vertical_cot {ρ : ℂ} {σ : ℝ} (hσ : max ρ.re 0 < σ) :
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

private lemma continuousOn_and_norm_le_zetaInv_eigenfunctionF_cot {ρ : ℂ} (hρ2 : ρ.re < 2)
    {σ : ℝ} (hσ : max ρ.re 0 < σ) :
    ContinuousOn (zetaInv (eigenfunctionF ρ)) (Set.Ioi 0) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 < y → ‖zetaInv (eigenfunctionF ρ) y‖ ≤ M * y ^ (-σ) := by
  let φ : ℂ → ℂ := fun s ↦ mellin liEta s / (s - ρ)
  obtain ⟨hinv, hmom⟩ := zetaInv_eigenfunctionF_mellin_data hρ2 hσ
  have hnorm_int : Integrable (fun τ : ℝ ↦ ‖φ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) volume := by
    simpa only [pow_zero, one_mul] using hmom 0
  have hvert : Complex.VerticalIntegrable φ σ :=
    hnorm_int.mono' (continuous_mellinRatio_vertical_cot hσ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  refine ⟨(continuousOn_mellinInv hvert).congr fun y hy ↦ hinv y hy, ?_⟩
  let M : ℝ := (2 * Real.pi)⁻¹ * ∫ τ : ℝ, ‖φ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
  have hM : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  refine ⟨M, hM, fun y hy ↦ ?_⟩
  rw [hinv y hy]
  refine (norm_mellinInv_le σ φ hy).trans_eq ?_
  dsimp [M]
  ring

private lemma continuousOn_cotDefectIntegral {ρ : ℂ} (hρ : ρ.re < 1 / 2) (l : ℕ) :
    ContinuousOn (cotDefectIntegral ρ l) (Set.Ioi 0) := by
  have hρ2 : ρ.re < 2 := by linarith
  let σ₁ : ℝ := (max ρ.re 0 + 1 / 2) / 2
  have hσ₁ : max ρ.re 0 < σ₁ := by
    dsimp [σ₁]; linarith [max_lt hρ (by norm_num : (0 : ℝ) < 1 / 2)]
  have hσ₁_lt : σ₁ < 1 / 2 := by
    dsimp [σ₁]; linarith [max_lt hρ (by norm_num : (0 : ℝ) < 1 / 2)]
  obtain ⟨hcont_z, M, hM_nn, hM⟩ := continuousOn_and_norm_le_zetaInv_eigenfunctionF_cot hρ2 hσ₁
  obtain ⟨C₀, _, _, hcot_bd⟩ := cotPiDefect_bounds
  let C₀' : ℝ := max C₀ 0
  have hC₀'_nn : 0 ≤ C₀' := le_max_right _ _
  have hcot_cont : ContinuousOn cotPiDefect (Set.Ioc 0 (1 / 2)) := fun t ht ↦
    (contDiffAt_cotPiDefect (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).continuousAt.continuousWithinAt
  have htrig_cont : ContinuousOn
      (fun t : ℝ ↦ ((cotPiDefect t * Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ))
      (Set.Ioc 0 (1 / 2)) :=
    Complex.continuous_ofReal.comp_continuousOn (hcot_cont.mul (by fun_prop))
  intro x₀ (hx₀ : 0 < x₀)
  obtain ⟨a, ha0, hax₀⟩ := exists_between hx₀
  have hball : Set.Ioi a ∈ 𝓝 x₀ := isOpen_Ioi.mem_nhds hax₀
  have hcont_at : ContinuousAt (cotDefectIntegral ρ l) x₀ := by
    have heq_set : ∀ x : ℝ, cotDefectIntegral ρ l x =
        ∫ t in Set.Ioc (0 : ℝ) (1 / 2), zetaInv (eigenfunctionF ρ) (x * t) *
          ((cotPiDefect t * Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ) := fun x ↦
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [show cotDefectIntegral ρ l = fun x : ℝ ↦
        ∫ t in Set.Ioc (0 : ℝ) (1 / 2), zetaInv (eigenfunctionF ρ) (x * t) *
          ((cotPiDefect t * Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ) from
      funext heq_set]
    refine continuousAt_of_dominated (bound := fun _ : ℝ ↦ M * a ^ (-σ₁) * C₀') ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [hball] with x (hx : a < x)
      have hx0 : 0 < x := ha0.trans hx
      have hmaps : Set.MapsTo (fun t : ℝ ↦ x * t) (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioi 0) :=
        fun t ht ↦ mul_pos hx0 ht.1
      have hcy : ContinuousOn
          (fun t : ℝ ↦ zetaInv (eigenfunctionF ρ) (x * t) *
            ((cotPiDefect t * Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ))
          (Set.Ioc (0 : ℝ) (1 / 2)) :=
        (hcont_z.comp (continuous_const.mul continuous_id).continuousOn hmaps).mul htrig_cont
      exact hcy.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hball] with x (hx : a < x)
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ⟨(ht0 : 0 < t), (ht1 : t ≤ 1 / 2)⟩ ↦
        ?_
      have hx0 : 0 < x := ha0.trans hx
      have hxt0 : 0 < x * t := mul_pos hx0 ht0
      have hxa : x ^ (-σ₁) ≤ a ^ (-σ₁) :=
        Real.rpow_le_rpow_of_nonpos ha0 hx.le (by linarith [le_max_right ρ.re 0])
      have hz := hM (x * t) hxt0
      rw [Real.mul_rpow hx0.le ht0.le] at hz
      have hcot : |cotPiDefect t| ≤ C₀' * t :=
        (hcot_bd t ⟨ht0.le, ht1⟩).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht0.le)
      have htrig_le :
          ‖((cotPiDefect t * Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)‖ ≤
            C₀' * t := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _) |>.trans hcot
      have hpow_t : t ^ (-σ₁) * t = t ^ (1 - σ₁) :=
        calc t ^ (-σ₁) * t = t ^ (-σ₁) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ (1 - σ₁) := by rw [← Real.rpow_add ht0]; congr 1; ring
      have ht_le1 : t ^ (1 - σ₁) ≤ 1 :=
        Real.rpow_le_one ht0.le (by linarith) (by linarith)
      rw [norm_mul]
      calc ‖zetaInv (eigenfunctionF ρ) (x * t)‖ *
            ‖((cotPiDefect t * Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)‖
          ≤ (M * (x ^ (-σ₁) * t ^ (-σ₁))) * (C₀' * t) :=
            mul_le_mul hz htrig_le (norm_nonneg _) (by positivity)
        _ ≤ (M * (a ^ (-σ₁) * t ^ (-σ₁))) * (C₀' * t) := by gcongr
        _ = M * a ^ (-σ₁) * C₀' * (t ^ (-σ₁) * t) := by ring
        _ = M * a ^ (-σ₁) * C₀' * t ^ (1 - σ₁) := by rw [hpow_t]
        _ ≤ M * a ^ (-σ₁) * C₀' * 1 := by gcongr
        _ = M * a ^ (-σ₁) * C₀' := mul_one _
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ⟨(ht0 : 0 < t), _⟩ ↦ ?_
      have hxt0 : 0 < x₀ * t := mul_pos hx₀ ht0
      have hzat : ContinuousAt (zetaInv (eigenfunctionF ρ)) (x₀ * t) :=
        hcont_z.continuousAt (isOpen_Ioi.mem_nhds hxt0)
      have hmul : ContinuousAt (fun x : ℝ ↦ zetaInv (eigenfunctionF ρ) (x * t)) x₀ :=
        hzat.comp (x := x₀) (continuousAt_id.mul continuousAt_const)
      exact hmul.mul continuousAt_const
  exact hcont_at.continuousWithinAt

private lemma hasDerivAt_ofReal_cpow_Ioi_cot {c : ℂ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ c) (c * (t : ℂ) ^ (c - 1)) t := by
  simpa using (Complex.hasStrictDerivAt_cpow_const (c := c)
    (Or.inl (by simpa using ht : 0 < ((t : ℂ)).re))).hasDerivAt.comp_ofReal

private lemma continuousOn_deriv_cotPiDefect :
    ContinuousOn (deriv cotPiDefect) (Set.Icc (0 : ℝ) (1 / 2)) := by
  let s : Set ℝ := Set.Icc (0 : ℝ) (1 / 2)
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by norm_num)
  have h_smooth : ∀ t ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) cotPiDefect t := fun t ht ↦
    contDiffAt_cotPiDefect (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
  have h_cd : ContDiffOn ℝ (⊤ : ℕ∞) cotPiDefect s := fun t ht ↦
    (h_smooth t ht).contDiffWithinAt
  exact (h_cd.continuousOn_iteratedDerivWithin (m := 1) (by simp) hs_uniq).congr fun t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hs_uniq ((h_smooth t ht).of_le (by simp)) ht,
      iteratedDeriv_one]

private lemma norm_integral_cpow_cotPiDefect_mul_sin_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ℂ), s.re = σ → ∀ (l : ℕ),
      ‖∫ t in (0 : ℝ)..(1 / 2 : ℝ), (t : ℂ) ^ (-s) *
        ((cotPiDefect t * Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)‖ ≤
        K * (‖s‖ + 1) / (2 * (l : ℝ) + 1) := by
  obtain ⟨C₀, C₁, _, hc_bd⟩ := cotPiDefect_bounds
  let C₀' : ℝ := max C₀ 1
  let C₁' : ℝ := max C₁ 1
  have hC₀'_pos : 0 < C₀' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₁'_pos : 0 < C₁' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hrpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-σ)) (Set.Ioc (0 : ℝ) (1 / 2)) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      (by linarith : -1 < -σ)
    rwa [intervalIntegrable_iff, Set.uIoc_of_le (by norm_num)] at h
  let I_rpow : ℝ := ∫ t in Set.Ioc (0 : ℝ) (1 / 2), t ^ (-σ)
  have hI_nn : 0 ≤ I_rpow := setIntegral_nonneg measurableSet_Ioc fun t ht ↦
    Real.rpow_nonneg ht.1.le _
  let K : ℝ := (max C₀' C₁' * max I_rpow 1) / Real.pi
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK_pos, fun s hs_re l ↦ ?_⟩
  let ω : ℝ := (2 * (l : ℝ) + 1) * Real.pi
  have hω_pos : 0 < ω := by dsimp [ω]; positivity
  let u : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-s) * (cotPiDefect t : ℂ)
  let u' : ℝ → ℂ := fun t ↦
    -s * (t : ℂ) ^ (-s - 1) * (cotPiDefect t : ℂ) +
      (t : ℂ) ^ (-s) * ((deriv cotPiDefect t : ℝ) : ℂ)
  let v : ℝ → ℂ := fun t ↦ ((-Real.cos (ω * t) / ω : ℝ) : ℂ)
  let v' : ℝ → ℂ := fun t ↦ (Real.sin (ω * t) : ℂ)
  have hcot_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt cotPiDefect (deriv cotPiDefect t) t := fun t ht ↦
    ((contDiffAt_cotPiDefect (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).differentiableAt
      (by simp)).hasDerivAt
  have hu_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), HasDerivAt u (u' t) t := by
    intro t ⟨ht0, ht1⟩
    have hpow := hasDerivAt_ofReal_cpow_Ioi_cot (c := -s) ht0
    have hcot := (hcot_deriv t ⟨ht0.le, ht1⟩).ofReal_comp
    exact hpow.mul hcot
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.cos (ω * x)) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t (by simpa using (hasDerivAt_id t).const_mul ω)
    have h2 : HasDerivAt (fun x : ℝ ↦ -Real.cos (ω * x) / ω) (Real.sin (ω * t)) t := by
      refine (h1.neg.div_const ω).congr_deriv ?_
      field_simp [hω_pos.ne']
    simpa [v, v'] using h2.ofReal_comp
  have huv'_int : IntegrableOn (fun t : ℝ ↦ u t * v' t) (Set.Ioc 0 (1 / 2)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ u t * v' t) (Set.Ioc 0 (1 / 2)) := by
      refine (((contDiffOn_ofReal_cpow_Ioi (-s)).continuousOn.mono Set.Ioc_subset_Ioi_self).mul
        ?_).mul (Continuous.continuousOn (by dsimp [v']; fun_prop))
      intro t ht
      have hc := (contDiffAt_cotPiDefect (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).continuousAt
      exact (Complex.continuous_ofReal.continuousAt.comp hc).continuousWithinAt
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (hcont.aestronglyMeasurable measurableSet_Ioc) C₀'
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ⟨ht0, ht1⟩ ↦ ?_)
    have hcot := (hc_bd t ⟨ht0.le, ht1⟩).1.trans (mul_le_mul_of_nonneg_right
      (le_max_left C₀ 1) ht0.le)
    have hpow_t : t ^ (-σ) * t = t ^ (1 - σ) :=
      calc t ^ (-σ) * t = t ^ (-σ) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ (1 - σ) := by rw [← Real.rpow_add ht0]; congr 1; ring
    have ht_le1 : t ^ (1 - σ) ≤ 1 := Real.rpow_le_one ht0.le (by linarith) (by linarith)
    dsimp only [u, v']
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re, hs_re,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc t ^ (-σ) * |cotPiDefect t| * |Real.sin (ω * t)|
        ≤ t ^ (-σ) * (C₀' * t) * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ = C₀' * (t ^ (-σ) * t) := by ring
      _ = C₀' * t ^ (1 - σ) := by rw [hpow_t]
      _ ≤ C₀' * 1 := by gcongr
      _ = C₀' := mul_one _
  have hu'v_bd : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ‖u' t * v t‖ ≤ ((‖s‖ * C₀' + C₁') / ω) * t ^ (-σ) := by
    intro t ⟨ht0, ht1⟩
    have hcot := (hc_bd t ⟨ht0.le, ht1⟩).1.trans (mul_le_mul_of_nonneg_right
      (le_max_left C₀ 1) ht0.le)
    have hcot' := (hc_bd t ⟨ht0.le, ht1⟩).2.1.trans (le_max_left C₁ 1)
    have hpow1 : t ^ (-σ - 1) * t = t ^ (-σ) :=
      calc t ^ (-σ - 1) * t = t ^ (-σ - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ (-σ) := by rw [← Real.rpow_add ht0]; congr 1; ring
    have hu'_le : ‖u' t‖ ≤ (‖s‖ * C₀' + C₁') * t ^ (-σ) := by
      dsimp only [u']
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        show (-s - 1).re = -σ - 1 by simp [hs_re], Complex.norm_real, Real.norm_eq_abs,
        norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re, hs_re,
        Complex.norm_real, Real.norm_eq_abs]
      calc ‖s‖ * t ^ (-σ - 1) * |cotPiDefect t| + t ^ (-σ) * |deriv cotPiDefect t|
          ≤ ‖s‖ * t ^ (-σ - 1) * (C₀' * t) + t ^ (-σ) * C₁' := by gcongr
        _ = ‖s‖ * C₀' * (t ^ (-σ - 1) * t) + t ^ (-σ) * C₁' := by ring
        _ = (‖s‖ * C₀' + C₁') * t ^ (-σ) := by rw [hpow1]; ring
    have hv_le : ‖v t‖ ≤ ω⁻¹ := by
      dsimp only [v]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hω_pos, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hω_pos.le) (Real.abs_cos_le_one _)
    rw [norm_mul]
    calc ‖u' t‖ * ‖v t‖
        ≤ ((‖s‖ * C₀' + C₁') * t ^ (-σ)) * ω⁻¹ :=
          mul_le_mul hu'_le hv_le (norm_nonneg _) (by positivity)
      _ = ((‖s‖ * C₀' + C₁') / ω) * t ^ (-σ) := by ring
  have hu'v_meas : AEStronglyMeasurable (fun t : ℝ ↦ u' t * v t)
      (volume.restrict (Set.Ioc 0 (1 / 2))) := by
    have hcont_pow1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1)) (Set.Ioc 0 (1 / 2)) :=
      (contDiffOn_ofReal_cpow_Ioi (-s - 1)).continuousOn.mono Set.Ioc_subset_Ioi_self
    have hcont_pow0 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ioc 0 (1 / 2)) :=
      (contDiffOn_ofReal_cpow_Ioi (-s)).continuousOn.mono Set.Ioc_subset_Ioi_self
    have hcont_cot : ContinuousOn cotPiDefect (Set.Ioc 0 (1 / 2)) := fun t ht ↦
      (contDiffAt_cotPiDefect (abs_le.mpr
        ⟨by linarith [ht.1], ht.2⟩)).continuousAt.continuousWithinAt
    have hcont_dcot : ContinuousOn (deriv cotPiDefect) (Set.Ioc 0 (1 / 2)) :=
      continuousOn_deriv_cotPiDefect.mono Set.Ioc_subset_Icc_self
    have hcont_u' : ContinuousOn u' (Set.Ioc 0 (1 / 2)) :=
      ((continuousOn_const.mul hcont_pow1).mul
        (Complex.continuous_ofReal.comp_continuousOn hcont_cot)).add
        (hcont_pow0.mul (Complex.continuous_ofReal.comp_continuousOn hcont_dcot))
    have hcont_v : Continuous v := by dsimp [v]; fun_prop
    exact (hcont_u'.mul hcont_v.continuousOn).aestronglyMeasurable measurableSet_Ioc
  have hu'v_int : IntegrableOn (fun t : ℝ ↦ u' t * v t) (Set.Ioc 0 (1 / 2)) :=
    (hrpow_int.const_mul ((‖s‖ * C₀' + C₁') / ω)).mono' hu'v_meas
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hu'v_bd t ht)
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 4)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_lt : ∀ n : ℕ, ε n < 1 / 2 := fun n ↦ by
    dsimp [ε]
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  have hε_tend : Filter.Tendsto ε Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hv_half : v (1 / 2) = 0 := by
    dsimp only [v]
    have harg : ω * (1 / 2 : ℝ) = (l : ℝ) * Real.pi + Real.pi / 2 := by dsimp [ω]; ring
    rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, neg_zero, zero_div,
      Complex.ofReal_zero]
  have hibp_n : ∀ n : ℕ,
      (∫ t in (ε n)..(1 / 2 : ℝ), u t * v' t) =
        -(u (ε n) * v (ε n)) - ∫ t in (ε n)..(1 / 2 : ℝ), u' t * v t := by
    intro n
    have hle : ε n ≤ 1 / 2 := (hε_lt n).le
    have hsub_uIcc : Set.uIcc (ε n) (1 / 2) ⊆ Set.Ioc 0 (1 / 2) := by
      rw [Set.uIcc_of_le hle]
      exact Set.Icc_subset_Ioc_left (hε_pos n)
    have hderiv_uv : ∀ t ∈ Set.uIcc (ε n) (1 / 2),
        HasDerivAt (fun x ↦ u x * v x) (u' t * v t + u t * v' t) t := fun t ht ↦
      (hu_deriv t (hsub_uIcc ht)).mul (hv_deriv t)
    have hsub_Ioc : Set.Ioc (ε n) (1 / 2) ⊆ Set.Ioc 0 (1 / 2) :=
      Set.Ioc_subset_Ioc_left (hε_pos n).le
    have hint_uv : IntervalIntegrable (fun t ↦ u' t * v t + u t * v' t) volume (ε n) (1 / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      exact (hu'v_int.mono_set hsub_Ioc).add (huv'_int.mono_set hsub_Ioc)
    have hint_1 : IntervalIntegrable (fun t ↦ u' t * v t) volume (ε n) (1 / 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr (hu'v_int.mono_set hsub_Ioc)
    have hint_2 : IntervalIntegrable (fun t ↦ u t * v' t) volume (ε n) (1 / 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr (huv'_int.mono_set hsub_Ioc)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_uv hint_uv
    rw [intervalIntegral.integral_add hint_1 hint_2, hv_half, mul_zero, zero_sub] at hftc
    exact eq_sub_of_add_eq' hftc
  have htend_lhs : Filter.Tendsto (fun n : ℕ ↦ ∫ t in (ε n)..(1 / 2 : ℝ), u t * v' t)
      Filter.atTop (𝓝 (∫ t in Set.Ioc (0 : ℝ) (1 / 2), u t * v' t)) := by
    have heq : ∀ n : ℕ, (∫ t in (ε n)..(1 / 2 : ℝ), u t * v' t) =
        ∫ t in Set.Ioc (0 : ℝ) (1 / 2),
          (Set.Ioc (ε n) (1 / 2)).indicator (fun t ↦ u t * v' t) t := fun n ↦ by
      rw [intervalIntegral.integral_of_le (hε_lt n).le]
      symm
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (hε_pos n).le)]
    simp_rw [heq]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ C₀')
      (fun n ↦ huv'_int.aestronglyMeasurable.indicator measurableSet_Ioc)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun n ↦ ?_) ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ⟨ht0, ht1⟩ ↦ ?_
      refine (norm_indicator_le_norm_self _ _).trans ?_
      have hcot := (hc_bd t ⟨ht0.le, ht1⟩).1.trans (mul_le_mul_of_nonneg_right
        (le_max_left C₀ 1) ht0.le)
      have hpow_t : t ^ (-σ) * t = t ^ (1 - σ) :=
        calc t ^ (-σ) * t = t ^ (-σ) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ (1 - σ) := by rw [← Real.rpow_add ht0]; congr 1; ring
      have ht_le1 : t ^ (1 - σ) ≤ 1 := Real.rpow_le_one ht0.le (by linarith) (by linarith)
      dsimp only [u, v']
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re, hs_re,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      calc t ^ (-σ) * |cotPiDefect t| * |Real.sin (ω * t)|
          ≤ t ^ (-σ) * (C₀' * t) * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = C₀' * (t ^ (-σ) * t) := by ring
        _ = C₀' * t ^ (1 - σ) := by rw [hpow_t]
        _ ≤ C₀' * 1 := by gcongr
        _ = C₀' := mul_one _
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ⟨ht0, ht1⟩ ↦ ?_
      have hev : ∀ᶠ n in Filter.atTop,
          (Set.Ioc (ε n) (1 / 2)).indicator (fun t ↦ u t * v' t) t = u t * v' t := by
        filter_upwards [hε_tend.eventually (gt_mem_nhds ht0)] with n hn
        exact Set.indicator_of_mem (show t ∈ Set.Ioc (ε n) (1 / 2) from ⟨hn, ht1⟩) _
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htend_rhs_int : Filter.Tendsto (fun n : ℕ ↦ ∫ t in (ε n)..(1 / 2 : ℝ), u' t * v t)
      Filter.atTop (𝓝 (∫ t in Set.Ioc (0 : ℝ) (1 / 2), u' t * v t)) := by
    have heq : ∀ n : ℕ, (∫ t in (ε n)..(1 / 2 : ℝ), u' t * v t) =
        ∫ t in Set.Ioc (0 : ℝ) (1 / 2),
          (Set.Ioc (ε n) (1 / 2)).indicator (fun t ↦ u' t * v t) t := fun n ↦ by
      rw [intervalIntegral.integral_of_le (hε_lt n).le]
      symm
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (hε_pos n).le)]
    simp_rw [heq]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t : ℝ ↦ ((‖s‖ * C₀' + C₁') / ω) * t ^ (-σ))
      (fun n ↦ (hu'v_meas.indicator measurableSet_Ioc))
      (hrpow_int.const_mul _) (fun n ↦ ?_) ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
      exact (norm_indicator_le_norm_self _ _).trans (hu'v_bd t ht)
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ⟨ht0, ht1⟩ ↦ ?_
      have hev : ∀ᶠ n in Filter.atTop,
          (Set.Ioc (ε n) (1 / 2)).indicator (fun t ↦ u' t * v t) t = u' t * v t := by
        filter_upwards [hε_tend.eventually (gt_mem_nhds ht0)] with n hn
        exact Set.indicator_of_mem (show t ∈ Set.Ioc (ε n) (1 / 2) from ⟨hn, ht1⟩) _
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htend_bdry : Filter.Tendsto (fun n : ℕ ↦ -(u (ε n) * v (ε n))) Filter.atTop (𝓝 0) := by
    have hpow_lim : Filter.Tendsto (fun n : ℕ ↦ (C₀' / ω) * (ε n) ^ (1 - σ)) Filter.atTop
        (𝓝 0) := by
      have h0 : (C₀' / ω) * (0 : ℝ) ^ (1 - σ) = 0 := by
        rw [Real.zero_rpow (by linarith), mul_zero]
      rw [← h0]
      exact tendsto_const_nhds.mul
        ((Real.continuousAt_rpow_const (0 : ℝ) (1 - σ) (Or.inr (by linarith))).tendsto.comp
          hε_tend)
    refine squeeze_zero_norm (fun n ↦ ?_) hpow_lim
    have hε0 : 0 < ε n := hε_pos n
    have hε1 : ε n ≤ 1 / 2 := (hε_lt n).le
    have hcot := (hc_bd (ε n) ⟨hε0.le, hε1⟩).1.trans (mul_le_mul_of_nonneg_right
      (le_max_left C₀ 1) hε0.le)
    have hv_le : ‖v (ε n)‖ ≤ ω⁻¹ := by
      dsimp only [v]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hω_pos, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hω_pos.le) (Real.abs_cos_le_one _)
    have hpow_e : (ε n) ^ (-σ) * ε n = (ε n) ^ (1 - σ) :=
      calc (ε n) ^ (-σ) * ε n = (ε n) ^ (-σ) * (ε n) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (ε n) ^ (1 - σ) := by rw [← Real.rpow_add hε0]; congr 1; ring
    rw [norm_neg, norm_mul]
    dsimp only [u]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hε0, Complex.neg_re, hs_re,
      Complex.norm_real, Real.norm_eq_abs]
    calc (ε n) ^ (-σ) * |cotPiDefect (ε n)| * ‖v (ε n)‖
        ≤ (ε n) ^ (-σ) * (C₀' * ε n) * ω⁻¹ := by gcongr
      _ = (C₀' / ω) * ((ε n) ^ (-σ) * ε n) := by ring
      _ = (C₀' / ω) * (ε n) ^ (1 - σ) := by rw [hpow_e]
  have hid : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), u t * v' t) =
      -∫ t in Set.Ioc (0 : ℝ) (1 / 2), u' t * v t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have htend_rhs := htend_bdry.sub htend_rhs_int
    rw [zero_sub] at htend_rhs
    exact tendsto_nhds_unique (htend_lhs.congr fun n ↦ hibp_n n) htend_rhs
  have hgoal_eq : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), (t : ℂ) ^ (-s) *
      ((cotPiDefect t * Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)) =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), u t * v' t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [u, v', ω]
    push_cast; ring
  rw [hgoal_eq, hid, norm_neg]
  have hnorm_le : ‖∫ t in Set.Ioc (0 : ℝ) (1 / 2), u' t * v t‖ ≤
      ((‖s‖ * C₀' + C₁') / ω) * I_rpow := by
    refine (norm_integral_le_of_norm_le (hrpow_int.const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hu'v_bd t ht)).trans_eq ?_
    rw [integral_const_mul]
  refine hnorm_le.trans ?_
  have hC_sum : ‖s‖ * C₀' + C₁' ≤ max C₀' C₁' * (‖s‖ + 1) := by
    have h1 : C₀' ≤ max C₀' C₁' := le_max_left _ _
    have h2 : C₁' ≤ max C₀' C₁' := le_max_right _ _
    calc ‖s‖ * C₀' + C₁' ≤ ‖s‖ * max C₀' C₁' + 1 * max C₀' C₁' := by gcongr; linarith
      _ = max C₀' C₁' * (‖s‖ + 1) := by ring
  calc ((‖s‖ * C₀' + C₁') / ω) * I_rpow
      ≤ ((max C₀' C₁' * (‖s‖ + 1)) / ω) * max I_rpow 1 := by
        gcongr; exact le_max_left _ _
    _ = K * (‖s‖ + 1) / (2 * (l : ℝ) + 1) := by
        have hl_ne : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
        dsimp [K, ω]
        field_simp [Real.pi_ne_zero, hl_ne]

private lemma norm_cotDefectIntegral_le_of_abscissa {ρ : ℂ} (hρ2 : ρ.re < 2)
    {σ : ℝ} (hσ : max ρ.re 0 < σ) (hσ1 : σ < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ (l : ℕ) {x : ℝ}, 0 < x →
      ‖cotDefectIntegral ρ l x‖ ≤ A * x ^ (-σ) / (2 * (l : ℝ) + 1) := by
  have hσ_pos : 0 < σ := lt_of_le_of_lt (le_max_right ρ.re 0) hσ
  obtain ⟨K, hK_pos, hK⟩ := norm_integral_cpow_cotPiDefect_mul_sin_le hσ_pos hσ1
  obtain ⟨C₀, _, _, hcot_bd⟩ := cotPiDefect_bounds
  let C₀' : ℝ := max C₀ 0
  have hC₀'_nn : 0 ≤ C₀' := le_max_right _ _
  let φ : ℂ → ℂ := fun s ↦ mellin liEta s / (s - ρ)
  let sFn : ℝ → ℂ := fun τ ↦ (σ : ℂ) + (τ : ℂ) * Complex.I
  obtain ⟨hinv, hmom⟩ := zetaInv_eigenfunctionF_mellin_data hρ2 hσ
  have hφ_cont : Continuous (fun τ : ℝ ↦ φ (sFn τ)) := continuous_mellinRatio_vertical_cot hσ
  have hφ_int0 : Integrable (fun τ : ℝ ↦ ‖φ (sFn τ)‖) volume := by
    simpa only [pow_zero, one_mul] using hmom 0
  have hφ_int1 : Integrable (fun τ : ℝ ↦ (‖sFn τ‖ + 1) * ‖φ (sFn τ)‖) volume := by
    have hsum := (hmom 1).add hφ_int0
    refine hsum.congr (Filter.Eventually.of_forall fun τ ↦ ?_)
    dsimp only [Pi.add_apply, φ, sFn]
    rw [pow_one, norm_div, div_eq_mul_inv]
    ring
  let Jφ : ℝ := ∫ τ : ℝ, (‖sFn τ‖ + 1) * ‖φ (sFn τ)‖
  let A : ℝ := max ((2 * Real.pi)⁻¹ * K * Jφ) 1
  refine ⟨A, by positivity, fun l {x} hx ↦ ?_⟩
  have hcot_cont : ContinuousOn cotPiDefect (Set.Ioc 0 (1 / 2)) := fun t ht ↦
    (contDiffAt_cotPiDefect (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).continuousAt.continuousWithinAt
  let kernel : ℝ → ℂ := fun t ↦
    ((cotPiDefect t * Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)
  have hker_cont : ContinuousOn kernel (Set.Ioc 0 (1 / 2)) :=
    Complex.continuous_ofReal.comp_continuousOn (hcot_cont.mul (by fun_prop))
  have hker_bd : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), ‖kernel t‖ ≤ C₀' * t := by
    intro t ⟨ht0, ht1⟩
    have hcot : |cotPiDefect t| ≤ C₀' * t :=
      (hcot_bd t ⟨ht0.le, ht1⟩).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht0.le)
    dsimp only [kernel]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _) |>.trans hcot
  have hcot_eq : cotDefectIntegral ρ l x =
      ((2 * Real.pi : ℂ)⁻¹) * ∫ t in Set.Ioc (0 : ℝ) (1 / 2),
        ∫ τ : ℝ, φ (sFn τ) * ((x * t : ℝ) : ℂ) ^ (-sFn τ) * kernel t := by
    rw [cotDefectIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t (ht : t ∈ Set.Ioc 0 (1 / 2)) ↦ ?_
    have hxt : 0 < x * t := mul_pos hx ht.1
    have hmellin : zetaInv (eigenfunctionF ρ) (x * t) =
        ((2 * Real.pi : ℂ)⁻¹) * ∫ τ : ℝ, φ (sFn τ) * ((x * t : ℝ) : ℂ) ^ (-sFn τ) := by
      rw [hinv (x * t) hxt, mellinInv, one_div, Complex.real_smul, Complex.ofReal_inv,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
      dsimp only [sFn]
      rw [smul_eq_mul, mul_comm]
    dsimp only [kernel]
    rw [hmellin, mul_assoc, ← integral_mul_const]
  let F : ℝ × ℝ → ℂ := fun p ↦ φ (sFn p.2) * ((x * p.1 : ℝ) : ℂ) ^ (-sFn p.2) * kernel p.1
  let μ_t : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))
  have hF_meas : AEStronglyMeasurable F (μ_t.prod volume) := by
    have hs_cont : Continuous (fun p : ℝ × ℝ ↦ -sFn p.2) :=
      (continuous_const.add (Complex.continuous_ofReal.comp continuous_snd |>.mul
        continuous_const)).neg
    have hpow : ContinuousOn (fun p : ℝ × ℝ ↦ ((x * p.1 : ℝ) : ℂ) ^ (-sFn p.2))
        (Set.Ioc (0 : ℝ) (1 / 2) ×ˢ Set.univ) :=
      ContinuousOn.cpow (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
        hs_cont.continuousOn
        fun p hp ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using mul_pos hx hp.1.1))
    have hcont_t : ContinuousOn F (Set.Ioc (0 : ℝ) (1 / 2) ×ˢ Set.univ) :=
      (((hφ_cont.comp continuous_snd).continuousOn).mul hpow).mul
        (hker_cont.comp continuousOn_fst fun p hp ↦ hp.1)
    rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
    exact hcont_t.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
  have : IsFiniteMeasure μ_t :=
    ⟨by dsimp [μ_t]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hF_int : Integrable F (μ_t.prod volume) := by
    refine ((hφ_int0.const_mul (x ^ (-σ) * C₀')).comp_snd μ_t).mono' hF_meas ?_
    rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod MeasurableSet.univ)
      fun p ⟨hp1, _⟩ ↦ ?_
    have hxt : 0 < x * p.1 := mul_pos hx hp1.1
    have hpow_xt : ‖((x * p.1 : ℝ) : ℂ) ^ (-sFn p.2)‖ = x ^ (-σ) * p.1 ^ (-σ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxt, Complex.neg_re]
      simp only [sFn, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      exact Real.mul_rpow hx.le hp1.1.le
    have hpow_p : p.1 ^ (-σ) * p.1 = p.1 ^ (1 - σ) :=
      calc p.1 ^ (-σ) * p.1 = p.1 ^ (-σ) * p.1 ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = p.1 ^ (1 - σ) := by rw [← Real.rpow_add hp1.1]; congr 1; ring
    have hp_le1 : p.1 ^ (1 - σ) ≤ 1 := Real.rpow_le_one hp1.1.le (by linarith [hp1.2]) (by linarith)
    dsimp only [F]
    rw [norm_mul, norm_mul, hpow_xt]
    calc ‖φ (sFn p.2)‖ * (x ^ (-σ) * p.1 ^ (-σ)) * ‖kernel p.1‖
        ≤ ‖φ (sFn p.2)‖ * (x ^ (-σ) * p.1 ^ (-σ)) * (C₀' * p.1) :=
          mul_le_mul_of_nonneg_left (hker_bd p.1 hp1) (mul_nonneg (norm_nonneg _)
            (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hp1.1.le _)))
      _ = (x ^ (-σ) * C₀') * ‖φ (sFn p.2)‖ * (p.1 ^ (-σ) * p.1) := by ring
      _ = (x ^ (-σ) * C₀') * ‖φ (sFn p.2)‖ * p.1 ^ (1 - σ) := by rw [hpow_p]
      _ ≤ (x ^ (-σ) * C₀') * ‖φ (sFn p.2)‖ * 1 := by gcongr
      _ = (x ^ (-σ) * C₀') * ‖φ (sFn p.2)‖ := mul_one _
  have hinner_bd : ∀ τ : ℝ, ‖∫ t : ℝ, F (t, τ) ∂μ_t‖ ≤
      (x ^ (-σ) * K / (2 * (l : ℝ) + 1)) * ((‖sFn τ‖ + 1) * ‖φ (sFn τ)‖) := by
    intro τ
    let s : ℂ := sFn τ
    have hinner_eq : (∫ t : ℝ, F (t, τ) ∂μ_t) =
        (φ s * (x : ℂ) ^ (-s)) *
          ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (t : ℂ) ^ (-s) *
            ((cotPiDefect t * Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (ae_of_all volume fun t ht ↦ ?_)
      rw [Set.uIoc_of_le (by norm_num)] at ht
      have hxt_pow : ((x * t : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ (-s) * (t : ℂ) ^ (-s) := by
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le ht.1.le]
      dsimp only [F, kernel]
      rw [show sFn τ = s from rfl, hxt_pow]
      ring
    have hK_bd := hK s (by simp [s, sFn]) l
    have hxs : ‖(x : ℂ) ^ (-s)‖ = x ^ (-σ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [s, sFn]
    rw [hinner_eq, norm_mul, norm_mul, hxs]
    calc ‖φ s‖ * x ^ (-σ) *
          ‖∫ t in (0 : ℝ)..(1 / 2 : ℝ), (t : ℂ) ^ (-s) *
            ((cotPiDefect t * Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)‖
        ≤ ‖φ s‖ * x ^ (-σ) * (K * (‖s‖ + 1) / (2 * (l : ℝ) + 1)) := by gcongr
      _ = (x ^ (-σ) * K / (2 * (l : ℝ) + 1)) * ((‖sFn τ‖ + 1) * ‖φ (sFn τ)‖) := by ring
  have hτ_int : Integrable (fun τ : ℝ ↦ ∫ t : ℝ, F (t, τ) ∂μ_t) volume :=
    hF_int.integral_prod_right
  have hint_bd : (∫ τ : ℝ, ‖∫ t : ℝ, F (t, τ) ∂μ_t‖) ≤
      (x ^ (-σ) * K / (2 * (l : ℝ) + 1)) * Jφ := by
    calc (∫ τ : ℝ, ‖∫ t : ℝ, F (t, τ) ∂μ_t‖)
        ≤ ∫ τ : ℝ, (x ^ (-σ) * K / (2 * (l : ℝ) + 1)) * ((‖sFn τ‖ + 1) * ‖φ (sFn τ)‖) :=
          integral_mono hτ_int.norm (hφ_int1.const_mul _) hinner_bd
      _ = (x ^ (-σ) * K / (2 * (l : ℝ) + 1)) * Jφ := integral_const_mul _ _
  have hswap := MeasureTheory.integral_integral_swap (f := fun t τ ↦ F (t, τ)) hF_int
  have hcot_eq' : cotDefectIntegral ρ l x =
      ((2 * Real.pi : ℂ)⁻¹) * ∫ t : ℝ, (∫ τ : ℝ, F (t, τ)) ∂μ_t := hcot_eq
  rw [hcot_eq', hswap, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  calc (2 * Real.pi)⁻¹ * ‖∫ τ : ℝ, ∫ t : ℝ, F (t, τ) ∂μ_t‖
      ≤ (2 * Real.pi)⁻¹ * ∫ τ : ℝ, ‖∫ t : ℝ, F (t, τ) ∂μ_t‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ((x ^ (-σ) * K / (2 * (l : ℝ) + 1)) * Jφ) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = ((2 * Real.pi)⁻¹ * K * Jφ) * x ^ (-σ) / (2 * (l : ℝ) + 1) := by ring
    _ ≤ A * x ^ (-σ) / (2 * (l : ℝ) + 1) := by gcongr; exact le_max_left _ _

/-- **Lemma 3.3** (`\label{lem3.3}`, repaired under $\mathrm{Re}\,\rho < 1/2$):
$L^2(0, \infty)$ bound for the cotangent-defect integral of $Z^{-1}F_\rho$, proving the decay
$O((2l + 1)^{-2})$ for the squared $L^2$ integral. -/
theorem lem3_3 {ρ : ℂ} (hρ : ρ.re < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ,
      IntegrableOn (fun x : ℝ ↦
        ‖∫ t in (0 : ℝ)..(1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
          (((1 / (Real.pi * t) - 1 / Real.sin (Real.pi * t)) *
            Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)‖ ^ 2)
        (Set.Ioi 0) ∧
      (∫ x in Set.Ioi (0 : ℝ),
        ‖∫ t in (0 : ℝ)..(1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
          (((1 / (Real.pi * t) - 1 / Real.sin (Real.pi * t)) *
            Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)‖ ^ 2) ≤
        C / (2 * (l : ℝ) + 1) ^ 2 := by
  have hρ2 : ρ.re < 2 := by linarith
  let σ₁ : ℝ := (max ρ.re 0 + 1 / 2) / 2
  have hσ₁ : max ρ.re 0 < σ₁ := by
    dsimp [σ₁]; linarith [max_lt hρ (by norm_num : (0 : ℝ) < 1 / 2)]
  have hσ₁_lt : σ₁ < 1 / 2 := by
    dsimp [σ₁]; linarith [max_lt hρ (by norm_num : (0 : ℝ) < 1 / 2)]
  have hσ₁_lt1 : σ₁ < 1 := by linarith
  have hσ₂ : max ρ.re 0 < (3 / 4 : ℝ) :=
    lt_trans (max_lt hρ (by norm_num : (0 : ℝ) < 1 / 2)) (by norm_num)
  obtain ⟨A₁, _, hA₁⟩ := norm_cotDefectIntegral_le_of_abscissa hρ2 hσ₁ hσ₁_lt1
  obtain ⟨A₂, _, hA₂⟩ := norm_cotDefectIntegral_le_of_abscissa hρ2 hσ₂ (by norm_num)
  have hrpow₁_int : IntegrableOn (fun x : ℝ ↦ x ^ (-2 * σ₁)) (Set.Ioc 0 1) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (by linarith : -1 < -2 * σ₁)
    rwa [intervalIntegrable_iff, Set.uIoc_of_le zero_le_one] at h
  have hrpow₂_int : IntegrableOn (fun x : ℝ ↦ x ^ (-3 / 2 : ℝ)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one
  let I₁ : ℝ := ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (-2 * σ₁)
  let I₂ : ℝ := ∫ x in Set.Ioi (1 : ℝ), x ^ (-3 / 2 : ℝ)
  let C : ℝ := max (A₁ ^ 2 * I₁ + A₂ ^ 2 * I₂) 1
  refine ⟨C, by positivity, fun l ↦ ?_⟩
  have hcongr_fn :
      (fun x : ℝ ↦ ‖∫ t in (0 : ℝ)..(1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
          (((1 / (Real.pi * t) - 1 / Real.sin (Real.pi * t)) *
            Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)‖ ^ 2) =
        fun x : ℝ ↦ ‖cotDefectIntegral ρ l x‖ ^ 2 := by
    funext x
    rw [cotDefectIntegral_eq_sub ρ l x]
  rw [hcongr_fn]
  have hmeas_sq : AEStronglyMeasurable (fun x : ℝ ↦ ‖cotDefectIntegral ρ l x‖ ^ 2)
      (volume.restrict (Set.Ioi 0)) :=
    ((continuous_norm.comp_continuousOn
      (continuousOn_cotDefectIntegral hρ l)).pow 2).aestronglyMeasurable measurableSet_Ioi
  have hbot : IntegrableOn (fun x : ℝ ↦ ‖cotDefectIntegral ρ l x‖ ^ 2) (Set.Ioc 0 1) := by
    refine (hrpow₁_int.const_mul (A₁ ^ 2 / (2 * (l : ℝ) + 1) ^ 2)).mono'
      (hmeas_sq.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x ⟨(hx0 : 0 < x), _⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnn1 : 0 ≤ A₁ * x ^ (-σ₁) / (2 * (l : ℝ) + 1) := by positivity
    have hnn2 := norm_nonneg (cotDefectIntegral ρ l x)
    have h1 := sq_le_sq' (by linarith [hnn1, hnn2]) (hA₁ l hx0)
    have hpow : (x ^ (-σ₁)) ^ 2 = x ^ (-2 * σ₁) := by
      rw [← Real.rpow_natCast (x ^ (-σ₁)) 2, ← Real.rpow_mul hx0.le]
      congr 1; ring
    refine h1.trans_eq ?_
    rw [div_pow, mul_pow, hpow]
    ring
  have htop : IntegrableOn (fun x : ℝ ↦ ‖cotDefectIntegral ρ l x‖ ^ 2) (Set.Ioi 1) := by
    refine (hrpow₂_int.const_mul (A₂ ^ 2 / (2 * (l : ℝ) + 1) ^ 2)).mono'
      (hmeas_sq.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx1 : 1 < x) ↦ ?_)
    have hx0 : 0 < x := zero_lt_one.trans hx1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnn1 : 0 ≤ A₂ * x ^ (-3 / 4 : ℝ) / (2 * (l : ℝ) + 1) := by positivity
    have hnn2 := norm_nonneg (cotDefectIntegral ρ l x)
    have hA₂' : ‖cotDefectIntegral ρ l x‖ ≤ A₂ * x ^ (-3 / 4 : ℝ) / (2 * (l : ℝ) + 1) := by
      simpa [show -(3 / 4 : ℝ) = -3 / 4 by ring] using hA₂ l hx0
    have h1 : ‖cotDefectIntegral ρ l x‖ ^ 2 ≤ (A₂ * x ^ (-3 / 4 : ℝ) / (2 * (l : ℝ) + 1)) ^ 2 :=
      sq_le_sq' (by linarith [hnn1, hnn2]) hA₂'
    have hpow : (x ^ (-3 / 4 : ℝ)) ^ 2 = x ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (x ^ (-3 / 4 : ℝ)) 2, ← Real.rpow_mul hx0.le]
      congr 1; ring
    refine h1.trans_eq ?_
    rw [div_pow, mul_pow, hpow]
    ring
  have hint_all : IntegrableOn (fun x : ℝ ↦ ‖cotDefectIntegral ρ l x‖ ^ 2) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hbot.union htop
  refine ⟨hint_all, ?_⟩
  have hbot_int : (∫ x in Set.Ioc (0 : ℝ) 1, ‖cotDefectIntegral ρ l x‖ ^ 2) ≤
      (A₁ ^ 2 * I₁) / (2 * (l : ℝ) + 1) ^ 2 := by
    have hm := setIntegral_mono_on hbot (hrpow₁_int.const_mul (A₁ ^ 2 / (2 * (l : ℝ) + 1) ^ 2))
      measurableSet_Ioc fun x ⟨(hx0 : 0 < x), _⟩ ↦ by
        have hnn1 : 0 ≤ A₁ * x ^ (-σ₁) / (2 * (l : ℝ) + 1) := by positivity
        have hnn2 := norm_nonneg (cotDefectIntegral ρ l x)
        have h1 := sq_le_sq' (by linarith [hnn1, hnn2]) (hA₁ l hx0)
        have hpow : (x ^ (-σ₁)) ^ 2 = x ^ (-2 * σ₁) := by
          rw [← Real.rpow_natCast (x ^ (-σ₁)) 2, ← Real.rpow_mul hx0.le]
          congr 1; ring
        refine h1.trans_eq ?_
        rw [div_pow, mul_pow, hpow]
        ring
    refine hm.trans_eq ?_
    rw [integral_const_mul]
    dsimp [I₁]; ring
  have htop_int : (∫ x in Set.Ioi (1 : ℝ), ‖cotDefectIntegral ρ l x‖ ^ 2) ≤
      (A₂ ^ 2 * I₂) / (2 * (l : ℝ) + 1) ^ 2 := by
    have hm := setIntegral_mono_on htop (hrpow₂_int.const_mul (A₂ ^ 2 / (2 * (l : ℝ) + 1) ^ 2))
      measurableSet_Ioi fun x (hx1 : 1 < x) ↦ by
        have hx0 : 0 < x := zero_lt_one.trans hx1
        have hnn1 : 0 ≤ A₂ * x ^ (-3 / 4 : ℝ) / (2 * (l : ℝ) + 1) := by positivity
        have hnn2 := norm_nonneg (cotDefectIntegral ρ l x)
        have hA₂' : ‖cotDefectIntegral ρ l x‖ ≤ A₂ * x ^ (-3 / 4 : ℝ) / (2 * (l : ℝ) + 1) := by
          simpa [show -(3 / 4 : ℝ) = -3 / 4 by ring] using hA₂ l hx0
        have h1 :
            ‖cotDefectIntegral ρ l x‖ ^ 2 ≤ (A₂ * x ^ (-3 / 4 : ℝ) / (2 * (l : ℝ) + 1)) ^ 2 :=
          sq_le_sq' (by linarith [hnn1, hnn2]) hA₂'
        have hpow : (x ^ (-3 / 4 : ℝ)) ^ 2 = x ^ (-3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast (x ^ (-3 / 4 : ℝ)) 2, ← Real.rpow_mul hx0.le]
          congr 1; ring
        refine h1.trans_eq ?_
        rw [div_pow, mul_pow, hpow]
        ring
    refine hm.trans_eq ?_
    rw [integral_const_mul]
    dsimp [I₂]; ring
  have hunion : (∫ x in Set.Ioi (0 : ℝ), ‖cotDefectIntegral ρ l x‖ ^ 2) =
      (∫ x in Set.Ioc (0 : ℝ) 1, ‖cotDefectIntegral ρ l x‖ ^ 2) +
        ∫ x in Set.Ioi (1 : ℝ), ‖cotDefectIntegral ρ l x‖ ^ 2 := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hbot htop
  rw [hunion]
  calc (∫ x in Set.Ioc (0 : ℝ) 1, ‖cotDefectIntegral ρ l x‖ ^ 2) +
        ∫ x in Set.Ioi (1 : ℝ), ‖cotDefectIntegral ρ l x‖ ^ 2
      ≤ (A₁ ^ 2 * I₁) / (2 * (l : ℝ) + 1) ^ 2 + (A₂ ^ 2 * I₂) / (2 * (l : ℝ) + 1) ^ 2 :=
        add_le_add hbot_int htop_int
    _ = (A₁ ^ 2 * I₁ + A₂ ^ 2 * I₂) / (2 * (l : ℝ) + 1) ^ 2 := by ring
    _ ≤ C / (2 * (l : ℝ) + 1) ^ 2 := by gcongr; exact le_max_left _ _

/-- The $L^2(0, \infty)$ membership and $O((2l + 1)^{-1})$ norm bound for the cotangent-defect
integral of $Z^{-1}F_\rho$ when $\mathrm{Re}\,\rho < 1/2$. -/
theorem lem3_3_memLp {ρ : ℂ} (hρ : ρ.re < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ,
      MemLp (fun x : ℝ ↦
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
          (((1 / (Real.pi * t) - 1 / Real.sin (Real.pi * t)) *
            Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ))
        2 (volume.restrict (Set.Ioi 0)) ∧
      (eLpNorm (fun x : ℝ ↦
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
          (((1 / (Real.pi * t) - 1 / Real.sin (Real.pi * t)) *
            Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ))
        2 (volume.restrict (Set.Ioi 0))).toReal ≤ C / (2 * (l : ℝ) + 1) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := lem3_3 hρ
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀_pos, fun l ↦ ?_⟩
  obtain ⟨hsq_int, hsq_le⟩ := hC₀ l
  have hcongr_int : (fun x : ℝ ↦ ‖∫ t in (0 : ℝ)..(1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
      (((1 / (Real.pi * t) - 1 / Real.sin (Real.pi * t)) *
        Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)‖ ^ 2) =
      fun x : ℝ ↦ ‖cotDefectIntegral ρ l x‖ ^ 2 := by
    funext x; rw [cotDefectIntegral_eq_sub ρ l x]
  rw [hcongr_int] at hsq_int hsq_le
  have hcongr_fn : (fun x : ℝ ↦ ∫ t in (0 : ℝ)..(1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
      (((1 / (Real.pi * t) - 1 / Real.sin (Real.pi * t)) *
        Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)) =
      cotDefectIntegral ρ l := by
    funext x; exact (cotDefectIntegral_eq_sub ρ l x).symm
  rw [hcongr_fn]
  have hT_meas : AEStronglyMeasurable (cotDefectIntegral ρ l) (volume.restrict (Set.Ioi 0)) :=
    (continuousOn_cotDefectIntegral hρ l).aestronglyMeasurable measurableSet_Ioi
  have hmem : MemLp (cotDefectIntegral ρ l) 2 (volume.restrict (Set.Ioi 0)) :=
    (memLp_two_iff_integrable_sq_norm hT_meas).mpr hsq_int
  refine ⟨hmem, ?_⟩
  have heLp_eq : (eLpNorm (cotDefectIntegral ρ l) 2 (volume.restrict (Set.Ioi 0))).toReal =
      Real.sqrt (∫ x in Set.Ioi (0 : ℝ), ‖cotDefectIntegral ρ l x‖ ^ 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hT_meas,
      ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
    congr 1
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hT_meas.norm.pow 2)]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [← Real.rpow_natCast (‖cotDefectIntegral ρ l x‖) 2, Nat.cast_ofNat,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, ofReal_norm]
  rw [heLp_eq]
  refine (Real.sqrt_le_sqrt hsq_le).trans_eq ?_
  rw [Real.sqrt_div hC₀_pos.le, Real.sqrt_sq (by positivity)]

/-- **Theorem 1.3**: for every $\rho \in \mathbb{C}$ with $\mathrm{Re}\,\rho <
1/2$, there exists a constant $C > 0$ depending only on $\rho$ such that for all $l \in
\mathbb{N}$,
$$\left\|\frac{1}{x} \sum_{m=1}^l \mathfrak{F} Z^{-1}F_\rho\!\left(\frac{m}{x}\right)
  - F_\rho(x) - \delta_{l, F_\rho}(x)\right\|_{L^2(0, \infty)} \le \frac{C}{2l + 1}.$$ -/
theorem thm1_3 {ρ : ℂ} (hρ : ρ.re < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ,
      MemLp (fun x : ℝ ↦
        (x : ℂ)⁻¹ * (∑ m ∈ Finset.Icc 1 l,
            fourier2Pi (zetaInv (eigenfunctionF ρ)) ((m : ℝ) / x)) -
          eigenfunctionF ρ x - deltaF l (eigenfunctionF ρ) x)
        2 (volume.restrict (Set.Ioi 0)) ∧
      (eLpNorm (fun x : ℝ ↦
        (x : ℂ)⁻¹ * (∑ m ∈ Finset.Icc 1 l,
            fourier2Pi (zetaInv (eigenfunctionF ρ)) ((m : ℝ) / x)) -
          eigenfunctionF ρ x - deltaF l (eigenfunctionF ρ) x)
        2 (volume.restrict (Set.Ioi 0))).toReal ≤ C / (2 * (l : ℝ) + 1) := by
  have hρ1 : ρ.re < 1 := by linarith
  obtain ⟨C₂, hC₂_pos, h2⟩ := lem3_2_memLp hρ
  obtain ⟨C₃, hC₃_pos, h3⟩ := lem3_3_memLp hρ
  obtain ⟨C₄, hC₄_pos, h4⟩ := lem3_4_memLp hρ
  refine ⟨C₃ + C₄ + C₂, by positivity, fun l ↦ ?_⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let err : ℝ → ℂ := fun x ↦
    (x : ℂ)⁻¹ * (∑ m ∈ Finset.Icc 1 l,
        fourier2Pi (zetaInv (eigenfunctionF ρ)) ((m : ℝ) / x)) -
      eigenfunctionF ρ x - deltaF l (eigenfunctionF ρ) x
  let Cterm : ℝ → ℂ := cotDefectIntegral ρ l
  let Tterm : ℝ → ℂ := fun x ↦
    ∫ t in Set.Ioi (1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
      ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)
  let Rterm : ℝ → ℂ := dirichletRemainder (zetaInv (eigenfunctionF ρ)) l
  obtain ⟨h3mem, h3bd⟩ := h3 l
  obtain ⟨h4mem, h4bd⟩ := h4 l
  obtain ⟨h2mem, h2bd⟩ := h2 l
  have h3mem' : MemLp Cterm 2 μ :=
    h3mem.ae_eq (Filter.Eventually.of_forall fun x ↦ (cotDefectIntegral_eq_sub ρ l x).symm)
  have h3bd' : (eLpNorm Cterm 2 μ).toReal ≤ C₃ / (2 * (l : ℝ) + 1) := by
    refine (le_of_eq ?_).trans h3bd
    congr 2
    funext x
    exact cotDefectIntegral_eq_sub ρ l x
  have hae : err =ᵐ[μ] (-Cterm - Tterm) + Rterm := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hdecomp := fourier_dirichlet_error_decomp_eigenfunctionF hρ1 l hx
    have hcot_neg :
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ),
          (zetaInv (eigenfunctionF ρ) (x * t) * ((-cotPiDefect t : ℝ) : ℂ)) *
            ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)) = -Cterm x := by
      dsimp only [Cterm, cotDefectIntegral]
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      push_cast; ring
    dsimp only [err, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Tterm, Rterm]
    rw [← hcot_neg]
    calc (x : ℂ)⁻¹ * (∑ m ∈ Finset.Icc 1 l,
            fourier2Pi (zetaInv (eigenfunctionF ρ)) ((m : ℝ) / x)) -
          eigenfunctionF ρ x - deltaF l (eigenfunctionF ρ) x
        = (x : ℂ)⁻¹ * (∑ m ∈ Finset.Icc 1 l,
            fourier2Pi (zetaInv (eigenfunctionF ρ)) ((m : ℝ) / x)) -
          deltaF l (eigenfunctionF ρ) x - eigenfunctionF ρ x := by ring
      _ = _ := hdecomp
  have hmem_rhs : MemLp ((-Cterm - Tterm) + Rterm) 2 μ := (h3mem'.neg.sub h4mem).add h2mem
  have hmem : MemLp err 2 μ := hmem_rhs.ae_eq hae.symm
  refine ⟨hmem, ?_⟩
  have hp1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have htop_R : eLpNorm Rterm 2 μ ≠ ⊤ := h2mem.eLpNorm_lt_top.ne
  have htop_C : eLpNorm (-Cterm) 2 μ ≠ ⊤ := h3mem'.neg.eLpNorm_lt_top.ne
  have htop_T : eLpNorm Tterm 2 μ ≠ ⊤ := h4mem.eLpNorm_lt_top.ne
  have h1 : eLpNorm err 2 μ ≤ eLpNorm (-Cterm) 2 μ + eLpNorm Tterm 2 μ + eLpNorm Rterm 2 μ := by
    rw [eLpNorm_congr_ae hae]
    exact (eLpNorm_add_le hp1).trans (add_le_add (eLpNorm_sub_le hp1) le_rfl)
  have h2_real : (eLpNorm err 2 μ).toReal ≤
      (eLpNorm Cterm 2 μ).toReal + (eLpNorm Tterm 2 μ).toReal + (eLpNorm Rterm 2 μ).toReal := by
    have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨htop_C, htop_T⟩, htop_R⟩) h1
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨htop_C, htop_T⟩) htop_R,
      ENNReal.toReal_add htop_C htop_T, eLpNorm_neg] at htri
    exact htri
  have hl1 : (1 : ℝ) ≤ 2 * (l : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (l : ℝ) by positivity]
  have hl_sq : 2 * (l : ℝ) + 1 ≤ (2 * (l : ℝ) + 1) ^ 2 := by nlinarith
  have h4bd' : C₄ / (2 * (l : ℝ) + 1) ^ 2 ≤ C₄ / (2 * (l : ℝ) + 1) :=
    div_le_div_of_nonneg_left hC₄_pos.le (by positivity) hl_sq
  have h2bd' : C₂ / (2 * (l : ℝ) + 1) ^ 2 ≤ C₂ / (2 * (l : ℝ) + 1) :=
    div_le_div_of_nonneg_left hC₂_pos.le (by positivity) hl_sq
  calc (eLpNorm err 2 μ).toReal
      ≤ (eLpNorm Cterm 2 μ).toReal + (eLpNorm Tterm 2 μ).toReal + (eLpNorm Rterm 2 μ).toReal :=
        h2_real
    _ ≤ C₃ / (2 * (l : ℝ) + 1) + C₄ / (2 * (l : ℝ) + 1) ^ 2 + C₂ / (2 * (l : ℝ) + 1) ^ 2 :=
        add_le_add (add_le_add h3bd' h4bd) h2bd
    _ ≤ C₃ / (2 * (l : ℝ) + 1) + C₄ / (2 * (l : ℝ) + 1) + C₂ / (2 * (l : ℝ) + 1) :=
        add_le_add (add_le_add le_rfl h4bd') h2bd'
    _ = (C₃ + C₄ + C₂) / (2 * (l : ℝ) + 1) := by ring

end Papers.arxiv_2404_11902
