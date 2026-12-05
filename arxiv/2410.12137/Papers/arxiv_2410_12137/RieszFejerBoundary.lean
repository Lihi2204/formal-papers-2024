module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yong Long, "Boundary behavior of
   alppha-harmonic functions and their Riesz-Fejer inequalities", arXiv:2410.12137,
   https://arxiv.org/abs/2410.12137. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12137.Defs
public import Papers.arxiv_2410_12137.Preliminaries
public import Papers.arxiv_2410_12137.KernelProperties
public import Papers.arxiv_2410_12137.BoundaryBehavior
public import Papers.arxiv_2410_12137.DirichletUniqueness
public import Papers.arxiv_2410_12137.HardyBoundary
public import Papers.arxiv_2410_12137.RieszFejer
public import Papers.arxiv_2410_12137.RieszFejerAdjoint

import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Riesz–Fejér Inequality for $\alpha$-Harmonic Hardy Spaces (Theorem 1.5 and Theorem B)

This module completes the formalization of Section 1.4 and Section 3 (`Proof of Theorem 1.5`) of
Bo-Yong Long's paper *Boundary behavior of $\alpha$-harmonic functions and their Riesz-Fejér
inequalities* (`arXiv:2410.12137`):

1. **Riesz–Fejér inequality for $\alpha$-Poisson integrals**:
   `riesz_fejer_alphaPoissonIntegral` via the Howard–Schep Schur test (`schur_test_lp`) and the
   adjoint bound `rieszFejerAdjointIntegral_le` (`RieszFejerAdjoint`).
2. **Theorem 1.5**: `theorem_1_5` (for general
   $u \in h_\alpha^p(\mathbb{D})$ via `exists_boundary_function_of_inAlphaHardySpace` in
   `HardyBoundary`) and `theorem_1_5_continuous` (for $u$ continuous on $\overline{\mathbb{D}}$).
3. **Theorem B (`\label{1.9}`, Melentijević–Božin)**: `theorem_b_harmonic_riesz_fejer`, specializing
   Theorem 1.5 to classical harmonic functions ($\alpha = 0$) with constant
   $C(0, p) = \frac{1}{2}\sec^p(\pi/(2p))$ (matching the $\alpha \to 0^-$ asymptotic sharpness in
   `tendsto_rieszFejerAlphaConst_zero`).

## Main declarations

* `Papers.arxiv_2410_12137.riesz_fejer_alphaPoissonIntegral`: Riesz–Fejér $L^p$ inequality for
  $P_\alpha[f]$.
* `Papers.arxiv_2410_12137.theorem_1_5`,
  `Papers.arxiv_2410_12137.theorem_1_5_continuous`: Theorem 1.5.
* `Papers.arxiv_2410_12137.theorem_b_harmonic_riesz_fejer`: Theorem B ($\alpha = 0$).

## Source correspondence

Source: `main.tex` (`arXiv:2410.12137`):
* Section 1.4 (`\label{1.9}`, `Theorem B`) and Section 3
  (`Proof of Theorem 1.5`): all declarations in this module.

## Formalization Notes

None for Theorem 1.5 or Theorem B.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_12137

open Complex Filter InnerProductSpace Metric MeasureTheory Real Set
open scoped ENNReal Nat Real Topology

/-! ### Riesz–Fejér $L^p$ inequality for $\alpha$-Poisson integrals -/

private lemma rieszFejerAlphaConst_pos {α p : ℝ}
    (hα0 : -1 < α) (hp : 1 < p) :
    0 < rieszFejerAlphaConst α p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1p_lt : 1 / p < 1 := (div_lt_one hp0).mpr hp
  have ha1 : 0 < (1 / 2 : ℝ) * (1 + α + 1 / p) := by
    linarith [show (0 : ℝ) < 1 / p by positivity]
  have hb1 : 0 < (1 / 2 : ℝ) * (1 - 1 / p) := by linarith
  have hc_pos : 0 < alphaNormConst α := alphaNormConst_pos hα0
  have hcos_pos : 0 < Real.cos (π / (2 * p)) := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨?_, ?_⟩
    · have : 0 < π / (2 * p) := div_pos Real.pi_pos (mul_pos two_pos hp0)
      have : 0 < π / 2 := half_pos Real.pi_pos
      linarith
    · rw [div_lt_div_iff₀ (mul_pos two_pos hp0) two_pos]
      nlinarith [Real.pi_pos]
  rw [rieszFejerAlphaConst_def,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ha1) (by simpa using hb1),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  have hbeta_pos : 0 < Real.Gamma ((1 / 2 : ℝ) * (1 + α + 1 / p)) *
      Real.Gamma ((1 / 2 : ℝ) * (1 - 1 / p)) /
        Real.Gamma ((1 / 2 : ℝ) * (1 + α + 1 / p) + (1 / 2 : ℝ) * (1 - 1 / p)) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos ha1) (Real.Gamma_pos_of_pos hb1))
      (Real.Gamma_pos_of_pos (by linarith))
  positivity

private lemma rieszFejerTestFn_nonneg {p : ℝ} (hp : 1 < p) (t : ℝ) :
    0 ≤ rieszFejerTestFn p t := by
  have hperiod : Function.Periodic (rieszFejerTestFn p) π :=
    fun x ↦ rieszFejerTestFn_add_pi p x
  let n : ℤ := ⌊t / π⌋
  let s : ℝ := t - (n : ℝ) * π
  have hs0 : 0 ≤ s := by
    dsimp only [s, n]
    have h1 := Int.floor_le (t / π)
    rw [le_div_iff₀ Real.pi_pos] at h1
    linarith
  have hsπ : s < π := by
    dsimp only [s, n]
    have h1 := Int.lt_floor_add_one (t / π)
    rw [div_lt_iff₀ Real.pi_pos] at h1
    linarith
  have ht_eq : rieszFejerTestFn p t = rieszFejerTestFn p s := by
    have hadd : s + (n : ℝ) * π = t := sub_add_cancel t ((n : ℝ) * π)
    rw [← hadd]
    exact hperiod.int_mul n s
  rw [ht_eq]
  rcases eq_or_lt_of_le hs0 with hs0_eq | hs_pos
  · rw [← hs0_eq]
    simp only [rieszFejerTestFn_def, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, sub_self]
    rw [Complex.zero_cpow
      (neg_ne_zero.mpr (one_div_ne_zero (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hp).ne')))]
    simp
  · exact (rieszFejerTestFn_pos_of_mem_Ioo hp hs_pos hsπ).le

/-- **Riesz–Fejér $L^p$ inequality for $\alpha$-Poisson integrals**: for $-1 < \alpha \le 0$,
$p > 1$ with $\alpha + 2/p > 0$, any $s \in \mathbb{R}$, and any measurable $f \in L^p(\mathbb{T})$,
$$\int_{-1}^1 \|P_\alpha[f](r e^{is})\|^p \, dr
  \le C(\alpha, p) \int_0^{2\pi} \|f(e^{i\theta})\|^p \, d\theta.$$ -/
theorem riesz_fejer_alphaPoissonIntegral {α p : ℝ}
    (hα0 : -1 < α) (hα1 : α ≤ 0) (hp : 1 < p) (hαp : 0 < α + 2 / p)
    {f : ℂ → ℂ} (hf_meas : Measurable (fun θ : ℝ ↦ f (circleMap 0 1 θ)))
    (hf_ci : CircleIntegrable f 0 1)
    (hf_lp : IntegrableOn (fun θ : ℝ ↦ ‖f (circleMap 0 1 θ)‖ ^ p) (Ioc 0 (2 * π)) volume)
    (s : ℝ) :
    ∫ r in (-1 : ℝ)..1, ‖alphaPoissonIntegral α f ((r : ℂ) * circleMap 0 1 s)‖ ^ p ≤
      rieszFejerAlphaConst α p *
        ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 1 θ)‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hconst_pos : 0 < rieszFejerAlphaConst α p := rieszFejerAlphaConst_pos hα0 hp
  have hbase_s0 : ∀ {g : ℂ → ℂ},
      Measurable (fun θ : ℝ ↦ g (circleMap 0 1 θ)) →
      CircleIntegrable g 0 1 →
      IntegrableOn (fun θ : ℝ ↦ ‖g (circleMap 0 1 θ)‖ ^ p) (Ioc 0 (2 * π)) volume →
      ∫ r in (-1 : ℝ)..1, ‖alphaPoissonIntegral α g (r : ℂ)‖ ^ p ≤
        rieszFejerAlphaConst α p *
          ∫ θ in (0 : ℝ)..2 * π, ‖g (circleMap 0 1 θ)‖ ^ p := by
    intro g hg_meas hg_ci hg_lp
    let μ : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
    let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) (2 * π))
    have : SigmaFinite μ := inferInstance
    have : SigmaFinite ν := inferInstance
    let K : ℝ → ℝ → ℝ := fun r t ↦
      if r ∈ Ioo (-1 : ℝ) 1 then
        (2 * π)⁻¹ * alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t))
      else 0
    have hK_eq : ∀ {r t : ℝ}, r ∈ Ioo (-1 : ℝ) 1 →
        K r t = (2 * π)⁻¹ * alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t)) := by
      intro r t hr
      dsimp only [K]
      split_ifs
      rfl
    have hK_meas : Measurable (Function.uncurry K) := by
      change Measurable (fun q : ℝ × ℝ ↦
        if q.1 ∈ Ioo (-1 : ℝ) 1 then
          (2 * π)⁻¹ * alphaPoissonKernel α ((q.1 : ℂ) * star (circleMap 0 1 q.2))
        else 0)
      refine Measurable.ite (measurableSet_Ioo.preimage measurable_fst) ?_ measurable_const
      simp only [alphaPoissonKernel_def]
      fun_prop
    have hK_nn : ∀ r t : ℝ, 0 ≤ K r t := by
      intro r t
      dsimp only [K]
      split_ifs with hr
      · refine mul_nonneg (by positivity) (alphaPoissonKernel_nonneg hα0 (mem_unitDisk_iff.mpr ?_))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, norm_circleMap_zero,
          abs_one, mul_one, abs_lt]
        exact hr
      · exact le_rfl
    have hh_meas : Measurable (rieszFejerTestFn p) := by
      rw [show rieszFejerTestFn p =
          fun t : ℝ ↦ ((1 - Complex.exp (2 * (t : ℂ) * Complex.I)) ^ (-(1 / p : ℂ))).re from
        funext (rieszFejerTestFn_def p)]
      fun_prop
    have hh_pos : ∀ᵐ t ∂ν, 0 < rieszFejerTestFn p t := by
      have hne_pi : ∀ᵐ t : ℝ, t ≠ π := compl_mem_ae_iff.mpr (measure_singleton π)
      refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
      filter_upwards [hne_pi] with t ht_pi ht
      rcases lt_or_gt_of_ne ht_pi with ht_lt | ht_gt
      · exact rieszFejerTestFn_pos_of_mem_Ioo hp ht.1 ht_lt
      · have harg : (t - π) + π = t := sub_add_cancel t π
        have hper : rieszFejerTestFn p t = rieszFejerTestFn p (t - π) := by
          conv_lhs => rw [← harg, rieszFejerTestFn_add_pi]
        rw [hper]
        exact rieszFejerTestFn_pos_of_mem_Ioo hp (by linarith) (by linarith [ht.2])
    have hschur : ∀ᵐ t ∂ν,
        ∫⁻ r, ENNReal.ofReal (K r t) *
          (∫⁻ t', ENNReal.ofReal (K r t') * ENNReal.ofReal (rieszFejerTestFn p t') ∂ν) ^
            (p - 1) ∂μ ≤
        ENNReal.ofReal (rieszFejerAlphaConst α p) *
          ENNReal.ofReal (rieszFejerTestFn p t) ^ (p - 1) := by
      have hne_pi : ∀ᵐ t : ℝ, t ≠ π := compl_mem_ae_iff.mpr (measure_singleton π)
      refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
      filter_upwards [hne_pi] with t ht_pi ht
      have hinner_eq : ∀ r ∈ Ioo (-1 : ℝ) 1,
          (∫⁻ t', ENNReal.ofReal (K r t') * ENNReal.ofReal (rieszFejerTestFn p t') ∂ν) ^ (p - 1) =
            ENNReal.ofReal ((alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ)) ^
              (p - 1)) := by
        intro r hr
        have hTh := alphaPoissonIntegralReal_rieszFejerTestFn_le hα0 hα1 hp hr.1 hr.2
        have hint_Th : IntegrableOn (fun t' : ℝ ↦ K r t' * rieszFejerTestFn p t')
            (Ioo (0 : ℝ) (2 * π)) volume := by
          rw [IntegrableOn, MeasureTheory.Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          have hK_cont : Continuous
              (fun t' : ℝ ↦ alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t'))) := by
            have hfun : (fun t' : ℝ ↦ alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t'))) =
                fun t' : ℝ ↦ alphaNormConst α * (1 - r ^ 2) ^ (α + 1) /
                  ‖1 - (r : ℂ) * star (circleMap 0 1 t')‖ ^ (α + 2) := by
              ext t'
              have hn : ‖(r : ℂ) * star (circleMap 0 1 t')‖ = |r| := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
                  norm_circleMap_zero, abs_one, mul_one]
              simp only [alphaPoissonKernel_def, hn, sq_abs]
            rw [hfun]
            refine Continuous.div continuous_const ?_ ?_
            · refine Continuous.rpow_const ?_ fun t' ↦ Or.inl ?_
              · fun_prop
              · rw [norm_ne_zero_iff, sub_ne_zero]
                intro h
                have h1 : ‖(r : ℂ) * star (circleMap 0 1 t')‖ = 1 := by rw [← h, norm_one]
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
                  norm_circleMap_zero, abs_one, mul_one, abs_eq (by positivity)] at h1
                rcases h1 with rfl | rfl <;> linarith [hr.1, hr.2]
            · intro t'
              apply ne_of_gt
              refine Real.rpow_pos_of_pos ?_ _
              rw [norm_pos_iff, sub_ne_zero]
              intro h
              have h1 : ‖(r : ℂ) * star (circleMap 0 1 t')‖ = 1 := by rw [← h, norm_one]
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
                norm_circleMap_zero, abs_one, mul_one, abs_eq (by positivity)] at h1
              rcases h1 with rfl | rfl <;> linarith [hr.1, hr.2]
          have hK_eq_fn : (fun t' : ℝ ↦ K r t' * rieszFejerTestFn p t') =
              fun t' : ℝ ↦ ((2 * π)⁻¹ * alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t'))) *
                rieszFejerTestFn p t' := by
            ext t'; rw [hK_eq hr]
          rw [hK_eq_fn]
          exact ((intervalIntegrable_rieszFejerTestFn hp).continuousOn_mul
            (hK_cont.const_mul (2 * π)⁻¹).continuousOn).1
        have hlin_eq :
            ∫⁻ t', ENNReal.ofReal (K r t') * ENNReal.ofReal (rieszFejerTestFn p t') ∂ν =
              ENNReal.ofReal
                (alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ)) := by
          have hcongr_lin :
              (fun t' : ℝ ↦ ENNReal.ofReal (K r t') * ENNReal.ofReal (rieszFejerTestFn p t')) =
                fun t' : ℝ ↦ ENNReal.ofReal (K r t' * rieszFejerTestFn p t') := by
            ext t'
            rw [ENNReal.ofReal_mul (hK_nn r t')]
          rw [hcongr_lin, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Th
            (Eventually.of_forall fun t' ↦
              mul_nonneg (hK_nn r t') (rieszFejerTestFn_nonneg hp t'))]
          congr 1
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
          simp_rw [hK_eq hr, mul_assoc, rieszFejerTestFn_eq_complex]
          rw [intervalIntegral.integral_const_mul, alphaPoissonIntegralReal_def,
            circleAverage_def, smul_eq_mul]
        rw [hlin_eq, ← ENNReal.ofReal_rpow_of_nonneg hTh.1 (by linarith : 0 ≤ p - 1)]
      have hcongr_outer : EqOn
          (fun r : ℝ ↦ ENNReal.ofReal (K r t) *
            (∫⁻ t', ENNReal.ofReal (K r t') * ENNReal.ofReal (rieszFejerTestFn p t') ∂ν) ^
              (p - 1))
          (fun r : ℝ ↦ ENNReal.ofReal ((2 * π)⁻¹ *
            (alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t)) *
              (alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ)) ^
                (p - 1))))
          (Ioo (-1 : ℝ) 1) := by
        intro r hr
        dsimp only
        rw [hinner_eq r hr, ← ENNReal.ofReal_mul (hK_nn r t), hK_eq hr]
        ring_nf
      rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hcongr_outer]
      have hsint_ne : Real.sin t ≠ 0 := by
        intro h0
        rw [Real.sin_eq_zero_iff] at h0
        obtain ⟨n, hn⟩ := h0
        have hn_pos : (0 : ℝ) < n := by
          by_contra hle; push Not at hle
          have : (n : ℝ) * π ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle Real.pi_pos.le
          linarith [ht.1]
        have hn_lt2 : (n : ℝ) < 2 := by
          by_contra hge; push Not at hge
          have : 2 * π ≤ (n : ℝ) * π := mul_le_mul_of_nonneg_right hge Real.pi_pos.le
          linarith [ht.2]
        have hn1 : n = 1 := by
          have : 0 < n := Int.cast_pos.mp hn_pos
          have : n < 2 := Int.cast_lt.mp hn_lt2
          omega
        subst hn1
        simp at hn
        exact ht_pi hn.symm
      have hint_outer : IntegrableOn (fun r : ℝ ↦ (2 * π)⁻¹ *
          (alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t)) *
            (alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ)) ^
              (p - 1))) (Ioo (-1 : ℝ) 1) volume := by
        rw [IntegrableOn, MeasureTheory.Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        have hexp : -1 < α + 1 / p := by linarith [show (0 : ℝ) < 1 / p by positivity]
        have hr_pow : IntervalIntegrable (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1 / p))
            volume (-1) 1 := by
          have hleft : IntervalIntegrable (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1 / p))
              volume (-1) 0 := by
            have hr : IntervalIntegrable
                (fun r : ℝ ↦
                  max 1 ((2 : ℝ) ^ (α + 1 / p)) * (r - (-1 : ℝ)) ^ (α + 1 / p))
                volume (-1) 0 := by
              have hr0 :=
                ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hexp).const_mul
                  (max 1 ((2 : ℝ) ^ (α + 1 / p)))).comp_sub_right (-1 : ℝ)
              simpa [zero_add, add_neg_cancel] using hr0
            refine hr.mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
            refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun r hr ↦ ?_)
            rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hr
            have h1r : 0 < 1 + r := by linarith [hr.1]
            have h2r : 0 < 1 - r := by linarith [hr.2]
            have hfac : 1 - r ^ 2 = (1 - r) * (r - (-1 : ℝ)) := by ring
            dsimp only
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (by nlinarith) _), hfac,
              Real.mul_rpow h2r.le (by linarith : 0 ≤ r - (-1 : ℝ))]
            rcases le_or_gt 0 (α + 1 / p) with hge | hlt
            · exact mul_le_mul_of_nonneg_right
                ((Real.rpow_le_rpow h2r.le (by linarith [hr.1]) hge).trans (le_max_right _ _))
                (Real.rpow_nonneg (by linarith : 0 ≤ r - (-1 : ℝ)) _)
            · exact mul_le_mul_of_nonneg_right
                ((Real.rpow_le_rpow_of_nonpos one_pos (by linarith [hr.2]) hlt.le).trans
                  (by simp))
                (Real.rpow_nonneg (by linarith : 0 ≤ r - (-1 : ℝ)) _)
          have hright : IntervalIntegrable (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1 / p))
              volume 0 1 := by
            have hsub : IntervalIntegrable
                (fun r : ℝ ↦ (1 - (-r) ^ 2) ^ (α + 1 / p)) volume (-0) (-(-1 : ℝ)) := by
              rw [IntervalIntegrable.iff_comp_neg]
              simpa only [neg_neg] using hleft.symm
            have hcongr : ∀ r ∈ Ioc (0 : ℝ) 1,
                (1 - (-r) ^ 2) ^ (α + 1 / p) = (1 - r ^ 2) ^ (α + 1 / p) := by
              intro r _; ring_nf
            have hsub' : IntervalIntegrable (fun r : ℝ ↦ (1 - (-r) ^ 2) ^ (α + 1 / p))
                volume 0 1 := by simpa using hsub
            exact ⟨hsub'.1.congr_fun hcongr measurableSet_Ioc,
              hsub'.2.congr_fun (fun r hr ↦ by exfalso; linarith [hr.1, hr.2]) measurableSet_Ioc⟩
          exact hleft.trans hright
        have hden_cont : Continuous (fun r : ℝ ↦
            (2 * π)⁻¹ * alphaNormConst α /
              ((1 - 2 * r * Real.cos t + r ^ 2) ^ ((α + 2) / 2))) := by
          refine Continuous.div continuous_const ?_ ?_
          · refine Continuous.rpow_const (by fun_prop) fun r ↦ Or.inl ?_
            have h1 : (r - Real.cos t) ^ 2 + (Real.sin t) ^ 2 =
                1 - 2 * r * Real.cos t + r ^ 2 := by
              linear_combination Real.sin_sq_add_cos_sq t
            have h2 : 0 < (r - Real.cos t) ^ 2 + (Real.sin t) ^ 2 := by positivity
            linarith
          · intro r
            apply ne_of_gt
            refine Real.rpow_pos_of_pos ?_ _
            have h1 : (r - Real.cos t) ^ 2 + (Real.sin t) ^ 2 =
                1 - 2 * r * Real.cos t + r ^ 2 := by
              linear_combination Real.sin_sq_add_cos_sq t
            have h2 : 0 < (r - Real.cos t) ^ 2 + (Real.sin t) ^ 2 := by positivity
            linarith
        have hdom_int : IntervalIntegrable (fun r : ℝ ↦
            (2 * π)⁻¹ * alphaNormConst α * (1 - r ^ 2) ^ (α + 1 / p) /
              ((1 - 2 * r * Real.cos t + r ^ 2) ^ ((α + 2) / 2))) volume (-1) 1 := by
          have heq : (fun r : ℝ ↦
              (2 * π)⁻¹ * alphaNormConst α * (1 - r ^ 2) ^ (α + 1 / p) /
                ((1 - 2 * r * Real.cos t + r ^ 2) ^ ((α + 2) / 2))) =
              fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1 / p) *
                ((2 * π)⁻¹ * alphaNormConst α /
                  ((1 - 2 * r * Real.cos t + r ^ 2) ^ ((α + 2) / 2))) := by
            ext r; ring
          rw [heq]
          exact hr_pow.mul_continuousOn hden_cont.continuousOn
        have hae_Th : AEStronglyMeasurable (fun r : ℝ ↦
            alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ))
            (volume.restrict (uIoc (-1 : ℝ) 1)) := by
          have hci : CircleIntegrable (rieszFejerTestFnComplex p) 0 1 :=
            ⟨by simpa [IntegrableOn] using
                Complex.reCLM.integrable_comp (circleIntegrable_rieszFejerTestFnComplex hp).1,
              by simpa [IntegrableOn] using
                Complex.reCLM.integrable_comp (circleIntegrable_rieszFejerTestFnComplex hp).2⟩
          have hcont_ioo : ContinuousOn (fun r : ℝ ↦
              alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ))
              (Ioo (-1 : ℝ) 1) := by
            have hsmooth := (isAlphaHarmonicReal_alphaPoissonIntegral α hci).1.continuousOn
            refine hsmooth.comp Complex.continuous_ofReal.continuousOn fun r hr ↦ ?_
            exact mem_unitDisk_iff.mpr (by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
              exact hr)
          have hae_ioo : AEStronglyMeasurable (fun r : ℝ ↦
              alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ))
              (volume.restrict (Ioo (-1 : ℝ) 1)) :=
            hcont_ioo.aestronglyMeasurable measurableSet_Ioo
          rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1),
            ← MeasureTheory.Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          exact hae_ioo
        have hae_K : AEStronglyMeasurable (fun r : ℝ ↦
            alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t)))
            (volume.restrict (uIoc (-1 : ℝ) 1)) := by
          refine Measurable.aestronglyMeasurable ?_
          simp only [alphaPoissonKernel_def]
          fun_prop
        have hae_lhs : AEStronglyMeasurable (fun r : ℝ ↦ (2 * π)⁻¹ *
            (alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t)) *
              (alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ)) ^
                (p - 1))) (volume.restrict (uIoc (-1 : ℝ) 1)) :=
          aestronglyMeasurable_const.mul (hae_K.mul
            ((Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)).comp_aestronglyMeasurable
              hae_Th))
        refine (hdom_int.mono_fun' hae_lhs ?_).1
        refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
        have hne1 : ∀ᵐ r : ℝ, r ≠ 1 := compl_mem_ae_iff.mpr (measure_singleton _)
        filter_upwards [hne1] with r hr_ne hr
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hr
        have hr_ioo : r ∈ Ioo (-1 : ℝ) 1 := ⟨hr.1, lt_of_le_of_ne hr.2 hr_ne⟩
        have hK_pos : 0 ≤ alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t)) :=
          alphaPoissonKernel_nonneg hα0 (mem_unitDisk_iff.mpr (by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, norm_circleMap_zero,
              abs_one, mul_one, abs_lt]
            exact hr_ioo))
        have hTh := alphaPoissonIntegralReal_rieszFejerTestFn_le hα0 hα1 hp hr_ioo.1 hr_ioo.2
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
          (mul_nonneg hK_pos (Real.rpow_nonneg hTh.1 _)))]
        have hquad_pos : 0 < 1 - 2 * r * Real.cos t + r ^ 2 := by
          have h1 : (r - Real.cos t) ^ 2 + (Real.sin t) ^ 2 =
              1 - 2 * r * Real.cos t + r ^ 2 := by
            linear_combination Real.sin_sq_add_cos_sq t
          have h2 : 0 < (r - Real.cos t) ^ 2 + (Real.sin t) ^ 2 := by positivity
          linarith
        have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr_ioo.1, hr_ioo.2]
        have hker_eq : alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t)) =
            alphaNormConst α * (1 - r ^ 2) ^ (α + 1) /
              ((1 - 2 * r * Real.cos t + r ^ 2) ^ ((α + 2) / 2)) := by
          have hnorm_sq : ‖(r : ℂ) * star (circleMap 0 1 t)‖ ^ 2 = r ^ 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, norm_circleMap_zero,
              abs_one, mul_one, sq_abs]
          have hden_sq : ‖1 - (r : ℂ) * star (circleMap 0 1 t)‖ ^ 2 =
              1 - 2 * r * Real.cos t + r ^ 2 := by
            have hre_im : 1 - (r : ℂ) * star (circleMap 0 1 t) =
                ((1 - r * Real.cos t : ℝ) : ℂ) + ((r * Real.sin t : ℝ) : ℂ) * Complex.I := by
              have hstar_cmap : star (circleMap 0 1 t) =
                  (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
                simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.exp_mul_I,
                  ← Complex.ofReal_cos, ← Complex.ofReal_sin, star_add, star_mul, Complex.star_def,
                  Complex.conj_ofReal, Complex.conj_I]
                ring
              rw [hstar_cmap]; apply Complex.ext <;> simp
            rw [hre_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
              Complex.add_im, Complex.mul_im, zero_add]
            linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
          rw [alphaPoissonKernel_def, hnorm_sq, ← Real.sqrt_sq (norm_nonneg _), hden_sq,
            Real.sqrt_eq_rpow, ← Real.rpow_mul hquad_pos.le]
          congr 2; ring
        have hTh_rpow :
            (alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ)) ^ (p - 1) ≤
              (1 - r ^ 2) ^ (-(1 / p) * (p - 1)) := by
          rw [Real.rpow_mul h1r2.le]
          exact Real.rpow_le_rpow hTh.1 hTh.2 (by linarith)
        rw [hker_eq]
        have hc_pos : 0 < alphaNormConst α := alphaNormConst_pos hα0
        have hker_nn : 0 ≤ alphaNormConst α * (1 - r ^ 2) ^ (α + 1) /
            ((1 - 2 * r * Real.cos t + r ^ 2) ^ ((α + 2) / 2)) := by positivity
        calc (2 * π)⁻¹ *
              (alphaNormConst α * (1 - r ^ 2) ^ (α + 1) /
                  ((1 - 2 * r * Real.cos t + r ^ 2) ^ ((α + 2) / 2)) *
                (alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ)) ^ (p - 1))
            ≤ (2 * π)⁻¹ *
                (alphaNormConst α * (1 - r ^ 2) ^ (α + 1) /
                    ((1 - 2 * r * Real.cos t + r ^ 2) ^ ((α + 2) / 2)) *
                  (1 - r ^ 2) ^ (-(1 / p) * (p - 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTh_rpow hker_nn) (by positivity)
          _ = (2 * π)⁻¹ * alphaNormConst α * (1 - r ^ 2) ^ (α + 1 / p) /
                ((1 - 2 * r * Real.cos t + r ^ 2) ^ ((α + 2) / 2)) := by
              rw [div_mul_eq_mul_div, mul_assoc (alphaNormConst α), ← Real.rpow_add h1r2,
                mul_div_assoc', ← mul_assoc ((2 * π)⁻¹)]
              congr 1; congr 1; congr 1
              calc α + 1 + -(1 / p) * (p - 1)
                  = α + 1 - p * (1 / p) + 1 / p := by ring
                _ = α + 1 - 1 + 1 / p := by rw [mul_one_div_cancel hp0.ne']
                _ = α + 1 / p := by ring
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_outer
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun r hr ↦ by
          have hK_pos : 0 ≤ alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t)) :=
            alphaPoissonKernel_nonneg hα0 (mem_unitDisk_iff.mpr (by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, norm_circleMap_zero,
                abs_one, mul_one, abs_lt]
              exact hr))
          have hTh := alphaPoissonIntegralReal_rieszFejerTestFn_le hα0 hα1 hp hr.1 hr.2
          exact mul_nonneg (by positivity) (mul_nonneg hK_pos (Real.rpow_nonneg hTh.1 _)))),
        ENNReal.ofReal_rpow_of_nonneg (rieszFejerTestFn_nonneg hp t) (by linarith : 0 ≤ p - 1),
        ← ENNReal.ofReal_mul hconst_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_const_mul]
      have hadj := rieszFejerAdjointIntegral_le hα0 hα1 hp hαp ht.1 ht.2 ht_pi
      calc (2 * π)⁻¹ *
            ∫ r in (-1 : ℝ)..1,
              alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t)) *
                (alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ)) ^ (p - 1)
          ≤ (2 * π)⁻¹ * ((2 * π * rieszFejerAlphaConst α p) * (rieszFejerTestFn p t) ^ (p - 1)) :=
            mul_le_mul_of_nonneg_left hadj (by positivity)
        _ = rieszFejerAlphaConst α p * (rieszFejerTestFn p t) ^ (p - 1) := by
            field_simp [Real.pi_ne_zero]
    have hint_g : ∀ᵐ r ∂μ,
        Integrable (fun t : ℝ ↦ (K r t : ℂ) * g (circleMap 0 1 t)) ν := by
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun r hr ↦ ?_)
      dsimp only [ν]
      rw [MeasureTheory.Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hK_cont : Continuous
          (fun t : ℝ ↦ alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t))) := by
        have hfun : (fun t : ℝ ↦ alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t))) =
            fun t : ℝ ↦ alphaNormConst α * (1 - r ^ 2) ^ (α + 1) /
              ‖1 - (r : ℂ) * star (circleMap 0 1 t)‖ ^ (α + 2) := by
          ext t
          have hn : ‖(r : ℂ) * star (circleMap 0 1 t)‖ = |r| := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
              norm_circleMap_zero, abs_one, mul_one]
          simp only [alphaPoissonKernel_def, hn, sq_abs]
        rw [hfun]
        refine Continuous.div continuous_const ?_ ?_
        · refine Continuous.rpow_const ?_ fun t ↦ Or.inl ?_
          · fun_prop
          · rw [norm_ne_zero_iff, sub_ne_zero]
            intro h
            have h1 : ‖(r : ℂ) * star (circleMap 0 1 t)‖ = 1 := by rw [← h, norm_one]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
              norm_circleMap_zero, abs_one, mul_one, abs_eq (by positivity)] at h1
            rcases h1 with rfl | rfl <;> linarith [hr.1, hr.2]
        · intro t
          apply ne_of_gt
          refine Real.rpow_pos_of_pos ?_ _
          rw [norm_pos_iff, sub_ne_zero]
          intro h
          have h1 : ‖(r : ℂ) * star (circleMap 0 1 t)‖ = 1 := by rw [← h, norm_one]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
            norm_circleMap_zero, abs_one, mul_one, abs_eq (by positivity)] at h1
          rcases h1 with rfl | rfl <;> linarith [hr.1, hr.2]
      have hci_interval : IntervalIntegrable (fun t : ℝ ↦ g (circleMap 0 1 t)) volume 0 (2 * π) :=
        hg_ci
      have hK_c_cont : Continuous (fun t : ℝ ↦
          (((2 * π)⁻¹ * alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (hK_cont.const_mul (2 * π)⁻¹)
      have hK_eq_fn : (fun t : ℝ ↦ (K r t : ℂ) * g (circleMap 0 1 t)) =
          fun t : ℝ ↦
            (((2 * π)⁻¹ * alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t)) : ℝ) : ℂ) *
              g (circleMap 0 1 t) := by
        ext t; rw [hK_eq hr]
      rw [hK_eq_fn]
      exact (hci_interval.continuousOn_mul hK_c_cont.continuousOn).1
    have hschur_res := schur_test_lp hK_meas hK_nn hp hh_meas hh_pos hschur hg_meas hint_g
    have hlhs_congr :
        ∫⁻ r, ‖∫ t, (K r t : ℂ) * g (circleMap 0 1 t) ∂ν‖ₑ ^ p ∂μ =
          ∫⁻ r, ENNReal.ofReal (‖alphaPoissonIntegral α g (r : ℂ)‖ ^ p) ∂μ := by
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hbox : ∫ t, (K r t : ℂ) * g (circleMap 0 1 t) ∂ν =
          alphaPoissonIntegral α g (r : ℂ) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
        simp_rw [hK_eq hr, Complex.ofReal_mul, mul_assoc]
        rw [intervalIntegral.integral_const_mul, alphaPoissonIntegral_def,
          circleAverage_def, Complex.real_smul, Complex.ofReal_inv]
      rw [hbox, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    have hrhs_congr :
        ∫⁻ t, ‖g (circleMap 0 1 t)‖ₑ ^ p ∂ν =
          ENNReal.ofReal (∫ θ in (0 : ℝ)..2 * π, ‖g (circleMap 0 1 θ)‖ ^ p) := by
      have hfun : (fun t : ℝ ↦ ‖g (circleMap 0 1 t)‖ₑ ^ p) =
          fun t : ℝ ↦ ENNReal.ofReal (‖g (circleMap 0 1 t)‖ ^ p) := by
        ext t
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      have hg_lp_ioo : IntegrableOn (fun t : ℝ ↦ ‖g (circleMap 0 1 t)‖ ^ p)
          (Ioo 0 (2 * π)) volume := by
        rwa [IntegrableOn, MeasureTheory.Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      rw [hfun, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_lp_ioo
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hint_lhs : IntegrableOn (fun r : ℝ ↦ ‖alphaPoissonIntegral α g (r : ℂ)‖ ^ p)
        (Ioo (-1 : ℝ) 1) volume := by
      have hcont_ioo : ContinuousOn (fun r : ℝ ↦ ‖alphaPoissonIntegral α g (r : ℂ)‖ ^ p)
          (Ioo (-1 : ℝ) 1) := by
        have hsmooth := (isAlphaHarmonic_alphaPoissonIntegral α hg_ci).1.continuousOn
        have hcomp : ContinuousOn (fun r : ℝ ↦ alphaPoissonIntegral α g (r : ℂ))
            (Ioo (-1 : ℝ) 1) := by
          refine hsmooth.comp Complex.continuous_ofReal.continuousOn fun r hr ↦ ?_
          exact mem_unitDisk_iff.mpr (by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
            exact hr)
        exact hcomp.norm.rpow_const fun _ _ ↦ Or.inr hp0.le
      refine ⟨hcont_ioo.aestronglyMeasurable measurableSet_Ioo, ?_⟩
      have hfin : ∫⁻ r, ENNReal.ofReal (‖alphaPoissonIntegral α g (r : ℂ)‖ ^ p) ∂μ < ⊤ := by
        rw [← hlhs_congr]
        exact lt_of_le_of_lt hschur_res (by
          rw [hrhs_congr, ← ENNReal.ofReal_mul hconst_pos.le]
          exact ENNReal.ofReal_lt_top)
      refine lt_of_le_of_lt (MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun r _ ↦ ?_) hfin
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [hlhs_congr, hrhs_congr,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_lhs
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_mul hconst_pos.le,
      ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg hconst_pos.le
          (intervalIntegral.integral_nonneg (by positivity : (0 : ℝ) ≤ 2 * π)
            fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))] at hschur_res
    rwa [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hschur_res
  let g : ℂ → ℂ := fun ζ ↦ f (ζ * circleMap 0 1 s)
  have hg_eq : ∀ θ : ℝ, g (circleMap 0 1 θ) = f (circleMap 0 1 (θ + s)) := by
    intro θ
    dsimp only [g]
    have hmul : circleMap 0 1 θ * circleMap 0 1 s = circleMap 0 1 (θ + s) := by
      have ha : (θ : ℂ) * Complex.I + (s : ℂ) * Complex.I =
          ((θ + s : ℝ) : ℂ) * Complex.I := by push_cast; ring
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_add, ha]
    rw [hmul]
  have hg_meas : Measurable (fun θ : ℝ ↦ g (circleMap 0 1 θ)) := by
    have hfun : (fun θ : ℝ ↦ g (circleMap 0 1 θ)) = fun θ : ℝ ↦ f (circleMap 0 1 (θ + s)) :=
      funext hg_eq
    rw [hfun]
    exact hf_meas.comp (measurable_id.add measurable_const)
  have hper_f : Function.Periodic (fun θ : ℝ ↦ f (circleMap 0 1 θ)) (2 * π) := by
    intro θ
    have hcmap : circleMap 0 1 (θ + 2 * π) = circleMap 0 1 θ := by
      have ha : ((θ + 2 * π : ℝ) : ℂ) * Complex.I =
          (θ : ℂ) * Complex.I + 2 * (π : ℂ) * Complex.I := by push_cast; ring
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ha,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [hcmap]
  have hg_ci : CircleIntegrable g 0 1 := by
    rw [CircleIntegrable]
    have hfun : (fun θ : ℝ ↦ g (circleMap 0 1 θ)) = fun θ : ℝ ↦ f (circleMap 0 1 (θ + s)) :=
      funext hg_eq
    rw [hfun]
    have h1 := (hper_f.intervalIntegrable₀ (by positivity) hf_ci s (s + 2 * π)).comp_add_right s
    simpa [sub_self, add_sub_cancel_left] using h1
  have hg_lp : IntegrableOn (fun θ : ℝ ↦ ‖g (circleMap 0 1 θ)‖ ^ p) (Ioc 0 (2 * π)) volume := by
    have hfun : (fun θ : ℝ ↦ ‖g (circleMap 0 1 θ)‖ ^ p) =
        fun θ : ℝ ↦ ‖f (circleMap 0 1 (θ + s))‖ ^ p := by
      ext θ; rw [hg_eq]
    rw [hfun]
    have hper_norm : Function.Periodic (fun θ : ℝ ↦ ‖f (circleMap 0 1 θ)‖ ^ p) (2 * π) :=
      fun θ ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ p) (hper_f θ)
    have hii : IntervalIntegrable (fun θ : ℝ ↦ ‖f (circleMap 0 1 θ)‖ ^ p) volume 0 (2 * π) :=
      ⟨hf_lp, by
        rw [IntegrableOn, Ioc_eq_empty_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
          MeasureTheory.Measure.restrict_empty]
        exact MeasureTheory.integrable_zero_measure⟩
    have hii_s :=
      (hper_norm.intervalIntegrable₀ (by positivity) hii s (s + 2 * π)).comp_add_right s
    have hii_s' : IntervalIntegrable (fun x : ℝ ↦ ‖f (circleMap 0 1 (x + s))‖ ^ p)
        volume 0 (2 * π) := by
      simpa [sub_self, add_sub_cancel_left] using hii_s
    exact hii_s'.1
  have hrot_lhs : ∀ r : ℝ,
      alphaPoissonIntegral α f ((r : ℂ) * circleMap 0 1 s) = alphaPoissonIntegral α g (r : ℂ) := by
    intro r
    rw [alphaPoissonIntegral_def, alphaPoissonIntegral_def, circleAverage_def, circleAverage_def,
      Complex.real_smul, Complex.real_smul]
    congr 1
    have hper_int : Function.Periodic (fun θ : ℝ ↦
        (alphaPoissonKernel α ((r : ℂ) * circleMap 0 1 s * star (circleMap 0 1 θ)) : ℂ) *
          f (circleMap 0 1 θ)) (2 * π) := by
      intro θ
      have hcmap : circleMap 0 1 (θ + 2 * π) = circleMap 0 1 θ := by
        have ha : ((θ + 2 * π : ℝ) : ℂ) * Complex.I =
            (θ : ℂ) * Complex.I + 2 * (π : ℂ) * Complex.I := by push_cast; ring
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ha,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      simp only [hcmap]
    have hshift := hper_int.intervalIntegral_add_eq 0 s
    have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
      (fun u : ℝ ↦
        (alphaPoissonKernel α ((r : ℂ) * circleMap 0 1 s * star (circleMap 0 1 u)) : ℂ) *
          f (circleMap 0 1 u)) s
    rw [zero_add, add_comm (2 * π) s, ← hshift, zero_add] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hstar_add : circleMap 0 1 s * star (circleMap 0 1 (θ + s)) =
        star (circleMap 0 1 θ) := by
      have ha : ((θ + s : ℝ) : ℂ) * Complex.I =
          (θ : ℂ) * Complex.I + (s : ℂ) * Complex.I := by push_cast; ring
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ha, Complex.exp_add,
        star_mul, Complex.star_def, ← Complex.exp_conj]
      rw [mul_left_comm, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp [Complex.conj_ofReal, Complex.conj_I]
    rw [mul_assoc, hstar_add, hg_eq]
  have hrot_rhs :
      ∫ θ in (0 : ℝ)..2 * π, ‖g (circleMap 0 1 θ)‖ ^ p =
        ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 1 θ)‖ ^ p := by
    have hfun : (fun θ : ℝ ↦ ‖g (circleMap 0 1 θ)‖ ^ p) =
        fun θ : ℝ ↦ ‖f (circleMap 0 1 (θ + s))‖ ^ p := by
      ext θ; rw [hg_eq]
    rw [hfun]
    have hper_norm : Function.Periodic (fun θ : ℝ ↦ ‖f (circleMap 0 1 θ)‖ ^ p) (2 * π) :=
      fun θ ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ p) (hper_f θ)
    have hshift := hper_norm.intervalIntegral_add_eq 0 s
    have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
      (fun u : ℝ ↦ ‖f (circleMap 0 1 u)‖ ^ p) s
    rw [zero_add, add_comm (2 * π) s, ← hshift, zero_add] at hcomp
    exact hcomp
  have hlhs_congr :
      ∫ r in (-1 : ℝ)..1, ‖alphaPoissonIntegral α f ((r : ℂ) * circleMap 0 1 s)‖ ^ p =
        ∫ r in (-1 : ℝ)..1, ‖alphaPoissonIntegral α g (r : ℂ)‖ ^ p :=
    intervalIntegral.integral_congr fun r _ ↦ by rw [hrot_lhs]
  rw [hlhs_congr, ← hrot_rhs]
  exact hbase_s0 hg_meas hg_ci hg_lp

/-! ### Theorem 1.5 and Theorem B -/

/-- **Theorem 1.5**: for $p > 1$, $-1 < \alpha \le 0$ with
$\alpha + 2/p > 0$, and $u \in h_\alpha^p(\mathbb{D})$, there exists a boundary function
$f \in L^p(\mathbb{T})$ representing $u = P_\alpha[f]$ on $\mathbb{D}$ with
$\int_0^{2\pi} \|f(e^{i\theta})\|^p \, d\theta \le 2\pi M^p$ whenever $M_p(r, u) \le M$ for all
$r \in [0, 1)$, such that for every $s \in \mathbb{R}$,
$$\int_{-1}^1 \|u(r e^{is})\|^p \, dr
  \le C(\alpha, p) \int_0^{2\pi} \|f(e^{i\theta})\|^p \, d\theta.$$ -/
theorem theorem_1_5 {α p : ℝ} (hα0 : -1 < α) (hα1 : α ≤ 0) (hp : 1 < p)
    (hαp : 0 < α + 2 / p) {u : ℂ → ℂ} (hu : InAlphaHardySpace α p u) (s : ℝ) :
    ∃ f : ℂ → ℂ,
      Measurable (fun θ : ℝ ↦ f (circleMap 0 1 θ)) ∧
      CircleIntegrable f 0 1 ∧
      IntegrableOn (fun θ : ℝ ↦ ‖f (circleMap 0 1 θ)‖ ^ p) (Ioc 0 (2 * π)) volume ∧
      EqOn u (alphaPoissonIntegral α f) unitDisk ∧
      (∀ M : ℝ, (∀ r ∈ Ico (0 : ℝ) 1, diskIntegralMean p r u ≤ M) →
        ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 1 θ)‖ ^ p ≤ 2 * π * M ^ p) ∧
      ∫ r in (-1 : ℝ)..1, ‖u ((r : ℂ) * circleMap 0 1 s)‖ ^ p ≤
        rieszFejerAlphaConst α p * ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 1 θ)‖ ^ p := by
  obtain ⟨f, hf_meas, hf_ci, hf_lp, hu_eq, hf_bound⟩ :=
    exists_boundary_function_of_inAlphaHardySpace hα0 hp hu
  refine ⟨f, hf_meas, hf_ci, hf_lp, hu_eq, hf_bound, ?_⟩
  have hlhs_eq :
      ∫ r in (-1 : ℝ)..1, ‖u ((r : ℂ) * circleMap 0 1 s)‖ ^ p =
        ∫ r in (-1 : ℝ)..1, ‖alphaPoissonIntegral α f ((r : ℂ) * circleMap 0 1 s)‖ ^ p := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine MeasureTheory.integral_congr_ae ?_
    have hne1 : ∀ᵐ r : ℝ, r ≠ 1 := compl_mem_ae_iff.mpr (measure_singleton _)
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [hne1] with r hr_ne hr
    have hz_mem : (r : ℂ) * circleMap 0 1 s ∈ unitDisk := mem_unitDisk_iff.mpr (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_circleMap_zero, abs_one,
        mul_one, abs_lt]
      exact ⟨hr.1, lt_of_le_of_ne hr.2 hr_ne⟩)
    rw [hu_eq hz_mem]
  rw [hlhs_eq]
  exact riesz_fejer_alphaPoissonIntegral hα0 hα1 hp hαp hf_meas hf_ci hf_lp s

/-- **Theorem 1.5 (`\label{Th1.5}`, continuous-boundary form)**: for $p > 1$,
$-1 < \alpha \le 0$ with $\alpha + 2/p > 0$, and $u$ $\alpha$-harmonic on $\mathbb{D}$ and
continuous on $\overline{\mathbb{D}}$, for every $s \in \mathbb{R}$,
$$\int_{-1}^1 \|u(r e^{is})\|^p \, dr
  \le C(\alpha, p) \int_0^{2\pi} \|u(e^{i\theta})\|^p \, d\theta.$$ -/
theorem theorem_1_5_continuous {α p : ℝ} (hα0 : -1 < α) (hα1 : α ≤ 0) (hp : 1 < p)
    (hαp : 0 < α + 2 / p) {u : ℂ → ℂ} (hu : IsAlphaHarmonic α u)
    (hu_cont : ContinuousOn u (Metric.closedBall (0 : ℂ) 1)) (s : ℝ) :
    ∫ r in (-1 : ℝ)..1, ‖u ((r : ℂ) * circleMap 0 1 s)‖ ^ p ≤
      rieszFejerAlphaConst α p * ∫ θ in (0 : ℝ)..2 * π, ‖u (circleMap 0 1 θ)‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hu_eq : EqOn u (alphaPoissonIntegral α u) unitDisk :=
    eq_alphaPoissonIntegral_of_isAlphaHarmonic_of_continuousOn hα0 hu hu_cont
      (hu_cont.mono Metric.sphere_subset_closedBall) (fun _ _ ↦ rfl)
  have hu_circ_cont : Continuous (fun θ : ℝ ↦ u (circleMap 0 1 θ)) := by
    refine hu_cont.comp_continuous (continuous_circleMap 0 1) fun θ ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_one]
  have hu_ci : CircleIntegrable u 0 1 := hu_circ_cont.intervalIntegrable 0 (2 * π)
  have hu_lp : IntegrableOn (fun θ : ℝ ↦ ‖u (circleMap 0 1 θ)‖ ^ p) (Ioc 0 (2 * π)) volume :=
    ((hu_circ_cont.norm.rpow_const fun _ ↦ Or.inr hp0.le).intervalIntegrable 0 (2 * π)).1
  have hlhs_eq :
      ∫ r in (-1 : ℝ)..1, ‖u ((r : ℂ) * circleMap 0 1 s)‖ ^ p =
        ∫ r in (-1 : ℝ)..1, ‖alphaPoissonIntegral α u ((r : ℂ) * circleMap 0 1 s)‖ ^ p := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine MeasureTheory.integral_congr_ae ?_
    have hne1 : ∀ᵐ r : ℝ, r ≠ 1 := compl_mem_ae_iff.mpr (measure_singleton _)
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [hne1] with r hr_ne hr
    have hz_mem : (r : ℂ) * circleMap 0 1 s ∈ unitDisk := mem_unitDisk_iff.mpr (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_circleMap_zero, abs_one,
        mul_one, abs_lt]
      exact ⟨hr.1, lt_of_le_of_ne hr.2 hr_ne⟩)
    rw [hu_eq hz_mem]
  rw [hlhs_eq]
  exact riesz_fejer_alphaPoissonIntegral hα0 hα1 hp hαp hu_circ_cont.measurable hu_ci hu_lp s

/-- **Theorem B (`\label{1.9}`, Melentijević–Božin)**: specialization of Theorem 1.5 to
classical harmonic functions ($\alpha = 0$), yielding the sharp Riesz–Fejér constant
$C(0, p) = \frac{1}{2}\sec^p(\pi/(2p))$ for $p > 1$. -/
theorem theorem_b_harmonic_riesz_fejer {p : ℝ} (hp : 1 < p)
    {u : ℂ → ℂ} (hu : IsAlphaHarmonic 0 u)
    (hu_cont : ContinuousOn u (Metric.closedBall (0 : ℂ) 1)) (s : ℝ) :
    ∫ r in (-1 : ℝ)..1, ‖u ((r : ℂ) * circleMap 0 1 s)‖ ^ p ≤
      (1 / 2 : ℝ) * (Real.cos (π / (2 * p)))⁻¹ ^ p *
        ∫ θ in (0 : ℝ)..2 * π, ‖u (circleMap 0 1 θ)‖ ^ p := by
  have hcos_pos : 0 < Real.cos (π / (2 * p)) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : 0 < π / (2 * p) := by positivity
      linarith [Real.pi_pos]
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
  have h := theorem_1_5_continuous (by norm_num : (-1 : ℝ) < 0) le_rfl hp
    (by positivity : 0 < (0 : ℝ) + 2 / p) hu hu_cont s
  rwa [rieszFejerAlphaConst_zero hp, Real.rpow_neg hcos_pos.le, ← Real.inv_rpow hcos_pos.le] at h

end Papers.arxiv_2410_12137
