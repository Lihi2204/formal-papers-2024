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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_11902.HilbertPolyaSpace

import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Papers.arxiv_2404_11902.MellinKernels
import Papers.arxiv_2404_11902.ZetaInvL1
import Papers.arxiv_2404_11902.ZetaInvMellin

/-!
# Fourier Representation of $\delta_{l, F}(x)$ and Möbius Properties of $Z^{-1}F$

This module establishes Lemma 2.1, pointwise Möbius inversion, and the
vanishing mean $\mathfrak{F} Z^{-1}F(0) = 0$ for every $F \in \mathcal{H}_-$ in Xian-Jin Li,
*"On the spectrum of a differential operator on a Hilbert–Pólya space"* (`arXiv:2404.11902`):

* `lem2_1`: for every $F \in \mathcal{H}_-$ and $x > 0$,
  $$\delta_{l, F}(x) = \int_0^{(l + 1/2)/x} \mathfrak{F} Z^{-1}F(t)\,dt.$$
* `summable_zetaInv_mul`, `tsum_zetaInv_mul_eq`: absolute summability and Möbius inversion
  $\sum_{m=1}^\infty Z^{-1}F(mx) = F(x)$ for $F \in \mathcal{H}_-$ and $x > 0$.
* `fourier2Pi_zetaInv_zero`, `integral_zetaInv_eq_zero`: vanishing mean
  $\mathfrak{F} Z^{-1}F(0) = \int_{-\infty}^\infty Z^{-1}F(t)\,dt = 0$ for $F \in \mathcal{H}_-$.
-/

public section

open Complex MeasureTheory Real Set Filter
open scoped ContDiff FourierTransform Topology

namespace Papers.arxiv_2404_11902

/-! ### 1. Lemma 2.1: Fourier Integral Identity for $\delta_{l, F}(x)$ -/

private lemma integral_Ioc_cos_two_pi_mul {u A : ℝ} (hu : 0 < u) (hA : 0 ≤ A) :
    ∫ v in Set.Ioc (0 : ℝ) A, Real.cos (2 * Real.pi * u * v) =
      Real.sin (2 * Real.pi * A * u) / (2 * Real.pi * u) := by
  set c : ℝ := 2 * Real.pi * u
  have hc : c ≠ 0 := by positivity
  have hderiv : ∀ v : ℝ, HasDerivAt (fun w : ℝ ↦ Real.sin (c * w) / c) (Real.cos (c * v)) v := by
    intro v
    have ds : HasDerivAt (fun w : ℝ ↦ Real.sin (c * w)) (Real.cos (c * v) * c) v :=
      (Real.hasDerivAt_sin (c * v)).comp v (by simpa using (hasDerivAt_id v).const_mul c)
    exact (ds.div_const c).congr_deriv (mul_div_cancel_right₀ _ hc)
  rw [← intervalIntegral.integral_of_le hA,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hderiv v)
      ((by fun_prop : Continuous fun v ↦ Real.cos (c * v)).intervalIntegrable _ _)]
  simp only [mul_zero, Real.sin_zero, zero_div, sub_zero]
  congr 2
  dsimp [c]
  ring

/-- **Lemma 2.1**: for every $F \in \mathcal{H}_-$, $l \in \mathbb{N}$, and
$x > 0$,
$$\delta_{l, F}(x) = \int_0^{(l + 1/2)/x} \mathfrak{F} Z^{-1}F(t)\,dt.$$ -/
theorem lem2_1 {F : ℝ → ℂ} (hF : IsHMinus F) (l : ℕ) {x : ℝ} (hx : 0 < x) :
    deltaF l F x = ∫ t in (0 : ℝ)..(((l : ℝ) + 1 / 2) / x), fourier2Pi (zetaInv F) t := by
  set A : ℝ := ((l : ℝ) + 1 / 2) / x
  have hA_pos : 0 < A := by positivity
  have hint : Integrable (zetaInv F) volume := integrable_zetaInv_of_isHMinus hF
  have hint_Ioi : IntegrableOn (zetaInv F) (Set.Ioi 0) := hint.integrableOn
  have heven : ∀ t : ℝ, zetaInv F (-t) = zetaInv F t := zetaInv_neg F
  let K : ℝ × ℝ → ℂ := fun p ↦
    2 * (zetaInv F p.2 * (Real.cos (2 * Real.pi * p.2 * p.1) : ℂ))
  have hK_meas : AEStronglyMeasurable K
      ((volume.restrict (Set.Ioc 0 A)).prod (volume.restrict (Set.Ioi 0))) := by
    have hcont_cos : Continuous (fun p : ℝ × ℝ ↦ (Real.cos (2 * Real.pi * p.2 * p.1) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp ((continuous_const.mul continuous_snd).mul continuous_fst))
    have hmeas_snd : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ zetaInv F p.2)
        ((volume.restrict (Set.Ioc 0 A)).prod (volume.restrict (Set.Ioi 0))) :=
      hint_Ioi.aestronglyMeasurable.comp_snd
    exact (hmeas_snd.mul hcont_cos.aestronglyMeasurable).const_mul 2
  have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 A)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hdom_int : Integrable (fun p : ℝ × ℝ ↦ (2 : ℝ) * ‖zetaInv F p.2‖)
      ((volume.restrict (Set.Ioc 0 A)).prod (volume.restrict (Set.Ioi 0))) :=
    (hint_Ioi.norm.const_mul 2).comp_snd (volume.restrict (Set.Ioc 0 A))
  have hK_int : Integrable K
      ((volume.restrict (Set.Ioc 0 A)).prod (volume.restrict (Set.Ioi 0))) := by
    refine hdom_int.mono' hK_meas (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [K]
    rw [norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)) (by positivity)
  have hfub := MeasureTheory.integral_integral_swap (f := fun v u ↦ K (v, u)) hK_int
  have hRHS : (∫ t in (0 : ℝ)..A, fourier2Pi (zetaInv F) t) =
      ∫ v in Set.Ioc (0 : ℝ) A, ∫ u in Set.Ioi (0 : ℝ), K (v, u) := by
    rw [intervalIntegral.integral_of_le hA_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
    rw [fourier2Pi_even heven hint v, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp [K]
    rw [Complex.ofReal_cos]
    congr 3
    push_cast
    ring
  have hLHS : deltaF l F x = ∫ u in Set.Ioi (0 : ℝ), ∫ v in Set.Ioc (0 : ℝ) A, K (v, u) := by
    rw [deltaF_apply_pos l F hx]
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ zetaInv F u *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * (u / x)) /
          (Real.pi * (u / x)) : ℝ) : ℂ)) 0 hx
    simp only [mul_zero, Complex.real_smul] at hsub
    have hscale_eq : (∫ t in Set.Ioi (0 : ℝ), zetaInv F (x * t) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) =
        ∫ u in Set.Ioi (0 : ℝ), zetaInv F u *
          ((Real.sin (2 * Real.pi * A * u) / (Real.pi * u) : ℝ) : ℂ) := by
      have h1 : (∫ t in Set.Ioi (0 : ℝ), zetaInv F (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) =
          (x : ℂ) * ∫ t in Set.Ioi (0 : ℝ), (x⁻¹ : ℂ) * (zetaInv F (x * t) *
            ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * (x * t / x)) /
              (Real.pi * (x * t / x)) : ℝ) : ℂ)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        have hxt : x * t / x = t := mul_div_cancel_left₀ t hx.ne'
        rw [hxt, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne'), one_mul]
      rw [h1]
      have hpull : (∫ t in Set.Ioi (0 : ℝ), (x⁻¹ : ℂ) * (zetaInv F (x * t) *
            ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * (x * t / x)) /
              (Real.pi * (x * t / x)) : ℝ) : ℂ))) =
          (x⁻¹ : ℂ) * ∫ t in Set.Ioi (0 : ℝ), zetaInv F (x * t) *
            ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * (x * t / x)) /
              (Real.pi * (x * t / x)) : ℝ) : ℂ) := integral_const_mul _ _
      rw [hpull, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne'), one_mul, hsub,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      have harg : (2 * (l : ℝ) + 1) * Real.pi * (u / x) = 2 * Real.pi * A * u := by
        dsimp [A]; field_simp [hx.ne']
      rw [harg]
      have hden : (x⁻¹ : ℂ) * (zetaInv F u *
          ((Real.sin (2 * Real.pi * A * u) / (Real.pi * (u / x)) : ℝ) : ℂ)) =
          zetaInv F u * ((Real.sin (2 * Real.pi * A * u) / (Real.pi * u) : ℝ) : ℂ) := by
        calc (x⁻¹ : ℂ) * (zetaInv F u *
              ((Real.sin (2 * Real.pi * A * u) / (Real.pi * (u / x)) : ℝ) : ℂ))
            = zetaInv F u *
              (((x⁻¹ : ℝ) : ℂ) *
                ((Real.sin (2 * Real.pi * A * u) / (Real.pi * (u / x)) : ℝ) : ℂ)) := by
              rw [Complex.ofReal_inv]; ring
          _ = zetaInv F u * ((Real.sin (2 * Real.pi * A * u) / (Real.pi * u) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul]
              congr 2
              field_simp [hx.ne', hu.ne', Real.pi_ne_zero]
      simpa using hden
    rw [hscale_eq]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hinter : (∫ v in Set.Ioc (0 : ℝ) A, K (v, u)) =
        (2 * zetaInv F u) * ∫ v in Set.Ioc (0 : ℝ) A, (Real.cos (2 * Real.pi * u * v) : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
      dsimp [K]; ring
    have hcos_c : (∫ v in Set.Ioc (0 : ℝ) A, (Real.cos (2 * Real.pi * u * v) : ℂ)) =
        ((Real.sin (2 * Real.pi * A * u) / (2 * Real.pi * u) : ℝ) : ℂ) := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm
        (μ := volume.restrict (Set.Ioc (0 : ℝ) A))
        ((by fun_prop : Continuous fun v : ℝ ↦ Real.cos (2 * Real.pi * u * v)).integrableOn_Ioc)
      rw [integral_Ioc_cos_two_pi_mul hu hA_pos.le] at hcomm
      exact hcomm
    rw [hinter, hcos_c]
    have htwo : (2 : ℂ) * ((Real.sin (2 * Real.pi * A * u) / (2 * Real.pi * u) : ℝ) : ℂ) =
        ((Real.sin (2 * Real.pi * A * u) / (Real.pi * u) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
      congr 1
      field_simp [hu.ne', Real.pi_ne_zero]
    calc zetaInv F u * ((Real.sin (2 * Real.pi * A * u) / (Real.pi * u) : ℝ) : ℂ)
        = zetaInv F u *
            ((2 : ℂ) * ((Real.sin (2 * Real.pi * A * u) / (2 * Real.pi * u) : ℝ) : ℂ)) := by
          rw [htwo]
      _ = 2 * zetaInv F u *
            ((Real.sin (2 * Real.pi * A * u) / (2 * Real.pi * u) : ℝ) : ℂ) := by ring
  rw [hLHS, hRHS, hfub]

/-! ### 2. Möbius Inversion Sum and Vanishing Mean of $Z^{-1}F$ -/

/-- Summability of `m ↦ zetaInv F (m * x)` over `ℕ+` for `F ∈ 𝓗_-` and `x > 0`. -/
theorem summable_zetaInv_mul {F : ℝ → ℂ} (hF : IsHMinus F) {x : ℝ} (hx : 0 < x) :
    Summable (fun m : ℕ+ ↦ zetaInv F ((m : ℝ) * x)) := by
  obtain ⟨C, _, hC⟩ := norm_zetaInv_le_rpow hF 2
  have hmax : max (2 : ℝ) 2 = 2 := max_self 2
  refine (summable_pnat_rpow_neg_two.mul_left (C * x ^ (-2 : ℝ))).of_norm_bounded fun m ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  have hmx_pos : 0 < (m : ℝ) * x := mul_pos hm_pos hx
  have h1 := hC ((m : ℝ) * x) hmx_pos
  rw [hmax, Real.mul_rpow hm_pos.le hx.le] at h1
  calc ‖zetaInv F ((m : ℝ) * x)‖ ≤ C * ((m : ℝ) ^ (-2 : ℝ) * x ^ (-2 : ℝ)) := h1
    _ = C * x ^ (-2 : ℝ) * (m : ℝ) ^ (-2 : ℝ) := by ring

/-- Pointwise Möbius inversion `∑' m : ℕ+, zetaInv F (m * x) = F x` for `F ∈ 𝓗_-` and `x > 0`. -/
theorem tsum_zetaInv_mul_eq {F : ℝ → ℂ} (hF : IsHMinus F) {x : ℝ} (hx : 0 < x) :
    (∑' m : ℕ+, zetaInv F ((m : ℝ) * x)) = F x := by
  obtain ⟨C₀, _, hbd⟩ := hF.norm_mul_rpow_le 4
  let g : ℕ+ × ℕ+ → ℂ := fun p ↦
    (ArithmeticFunction.moebius p.2 : ℂ) * F (((p.1 : ℝ) * (p.2 : ℝ)) * x)
  have hterm_le : ∀ p : ℕ+ × ℕ+,
      ‖g p‖ ≤ (C₀ * x ^ (-4 : ℝ)) * ((p.1 : ℝ) ^ (-2 : ℝ) * (p.2 : ℝ) ^ (-2 : ℝ)) := by
    intro p
    have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := Nat.one_le_cast.mpr p.1.pos
    have hp2 : (1 : ℝ) ≤ (p.2 : ℝ) := Nat.one_le_cast.mpr p.2.pos
    have hp1_pos : (0 : ℝ) < (p.1 : ℝ) := by positivity
    have hp2_pos : (0 : ℝ) < (p.2 : ℝ) := by positivity
    have hprod_pos : 0 < ((p.1 : ℝ) * (p.2 : ℝ)) * x := by positivity
    have hmoeb : ‖(ArithmeticFunction.moebius p.2 : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      rcases ArithmeticFunction.moebius_eq_or p.2 with h | h | h <;> simp [h]
    dsimp [g]
    rw [norm_mul]
    have hF_bd : ‖F (((p.1 : ℝ) * (p.2 : ℝ)) * x)‖ ≤
        C₀ * (((p.1 : ℝ) * (p.2 : ℝ)) * x) ^ (-4 : ℝ) := by
      rw [Real.rpow_neg hprod_pos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hprod_pos _)]
      exact hbd _ hprod_pos
    have hrpow1 : (p.1 : ℝ) ^ (-4 : ℝ) ≤ (p.1 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
    have hrpow2 : (p.2 : ℝ) ^ (-4 : ℝ) ≤ (p.2 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp2 (by norm_num)
    calc ‖(ArithmeticFunction.moebius p.2 : ℂ)‖ * ‖F (((p.1 : ℝ) * (p.2 : ℝ)) * x)‖
        ≤ 1 * (C₀ * (((p.1 : ℝ) * (p.2 : ℝ)) * x) ^ (-4 : ℝ)) :=
          mul_le_mul hmoeb hF_bd (norm_nonneg _) zero_le_one
      _ = (C₀ * x ^ (-4 : ℝ)) * ((p.1 : ℝ) ^ (-4 : ℝ) * (p.2 : ℝ) ^ (-4 : ℝ)) := by
          rw [Real.mul_rpow (mul_nonneg hp1_pos.le hp2_pos.le) hx.le,
            Real.mul_rpow hp1_pos.le hp2_pos.le]
          ring
      _ ≤ (C₀ * x ^ (-4 : ℝ)) * ((p.1 : ℝ) ^ (-2 : ℝ) * (p.2 : ℝ) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hrpow1 hrpow2 (by positivity) (by positivity)) (by positivity)
  have hprod_rpow : Summable (fun p : ℕ+ × ℕ+ ↦ (p.1 : ℝ) ^ (-2 : ℝ) * (p.2 : ℝ) ^ (-2 : ℝ)) :=
    Summable.mul_of_nonneg summable_pnat_rpow_neg_two summable_pnat_rpow_neg_two
      (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hg_sum : Summable g :=
    (hprod_rpow.mul_left (C₀ * x ^ (-4 : ℝ))).of_norm_bounded hterm_le
  have hiter : (∑' m : ℕ+, zetaInv F ((m : ℝ) * x)) = ∑' p : ℕ+ × ℕ+, g p := by
    rw [hg_sum.tsum_prod]
    refine tsum_congr fun m ↦ ?_
    have hmx_pos : 0 < (m : ℝ) * x := mul_pos (Nat.cast_pos.mpr m.pos) hx
    rw [zetaInv_apply_pos hmx_pos]
    refine tsum_congr fun n ↦ ?_
    dsimp [g]
    rw [mul_comm (m : ℝ) (n : ℝ), mul_assoc]
  rw [hiter, ← sigmaAntidiagonalEquivProd.tsum_eq g]
  have hsig_sum : Summable (fun c : (Σ n : ℕ+, (n : ℕ).divisorsAntidiagonal) ↦
      g (sigmaAntidiagonalEquivProd c)) :=
    sigmaAntidiagonalEquivProd.summable_iff.mpr hg_sum
  rw [hsig_sum.tsum_sigma' (fun k ↦ (hasSum_fintype _).summable)]
  have hfactor_eq : ∀ (k : ℕ+) (d : {y // y ∈ (k : ℕ).divisorsAntidiagonal}),
      g (sigmaAntidiagonalEquivProd ⟨k, d⟩) =
        (ArithmeticFunction.moebius d.1.2 : ℂ) * F ((k : ℝ) * x) := by
    intro k d
    have hmul_eq : (d.1.1 : ℝ) * (d.1.2 : ℝ) = (k : ℝ) := by
      exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp d.2).1
    simp only [g, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors, Equiv.coe_fn_mk,
      PNat.mk_coe, hmul_eq]
  rw [tsum_eq_single (1 : ℕ+)]
  · simp only [tsum_fintype]
    simp_rw [hfactor_eq 1]
    rw [Finset.univ_eq_attach,
      ((1 : ℕ+) : ℕ).divisorsAntidiagonal.sum_attach
        (fun y : ℕ × ℕ ↦ (ArithmeticFunction.moebius y.2 : ℂ) * F (((1 : ℕ+) : ℝ) * x)),
      show ((1 : ℕ+) : ℕ).divisorsAntidiagonal = {(1, 1)} from Nat.divisorsAntidiagonal_one,
      Finset.sum_singleton]
    simp
  · intro k hk1
    simp only [tsum_fintype]
    simp_rw [hfactor_eq k]
    rw [Finset.univ_eq_attach,
      (k : ℕ).divisorsAntidiagonal.sum_attach
        (fun y : ℕ × ℕ ↦ (ArithmeticFunction.moebius y.2 : ℂ) * F ((k : ℝ) * x)),
      ← Finset.sum_mul]
    have hmoeb_zero : (∑ y ∈ (k : ℕ).divisorsAntidiagonal,
        (ArithmeticFunction.moebius y.2 : ℂ)) = 0 := by
      have hconv : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
          (ArithmeticFunction.moebius : ArithmeticFunction ℂ)) k = (1 : ArithmeticFunction ℂ) k :=
        congrArg (fun f : ArithmeticFunction ℂ ↦ f k) ArithmeticFunction.coe_zeta_mul_coe_moebius
      have hone_k : (1 : ArithmeticFunction ℂ) k = 0 := by
        have hne1 : (k : ℕ) ≠ 1 := PNat.coe_injective.ne hk1
        simp [hne1]
      rw [ArithmeticFunction.mul_apply, hone_k] at hconv
      rw [← hconv]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy_mul : y.1 * y.2 = (k : ℕ) := (Nat.mem_divisorsAntidiagonal.mp hy).1
      have hy1_ne : y.1 ≠ 0 := fun h0 ↦ k.ne_zero (by rw [← hy_mul, h0, zero_mul])
      simp [ArithmeticFunction.zeta_apply, hy1_ne]
    rw [hmoeb_zero, zero_mul]

/-- Vanishing mean $\mathfrak{F} Z^{-1}F(0) = \int_{-\infty}^\infty Z^{-1}F(t)\,dt = 0$ for every
$F \in \mathcal{H}_-$. -/
theorem fourier2Pi_zetaInv_zero {F : ℝ → ℂ} (hF : IsHMinus F) :
    fourier2Pi (zetaInv F) 0 = 0 := by
  have hint : Integrable (zetaInv F) volume := integrable_zetaInv_of_isHMinus hF
  have hint_Ioi : IntegrableOn (zetaInv F) (Set.Ioi 0) := hint.integrableOn
  have heven : ∀ t : ℝ, zetaInv F (-t) = zetaInv F t := zetaInv_neg F
  have hcos0 := fourier2Pi_even heven hint 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.cos_zero, mul_one] at hcos0
  rw [hcos0]
  suffices hIoi : (∫ x in Set.Ioi (0 : ℝ), zetaInv F x) = 0 by
    rw [hIoi, mul_zero]
  obtain ⟨C, hC_pos, hC⟩ := norm_zetaInv_le_rpow hF 3
  have hmax : max (3 : ℝ) 2 = 3 := by norm_num
  let B : ℝ → ℝ := fun x ↦ ‖zetaInv F x‖ + (Set.Ioi (1 : ℝ)).indicator (fun y ↦ C * y ^ (-2 : ℝ)) x
  have hB_int : IntegrableOn B (Set.Ioi 0) := by
    refine hint_Ioi.norm.add ?_
    have hsplit : Integrable
        ((Set.Ioi (1 : ℝ)).indicator fun y : ℝ ↦ C * y ^ (-2 : ℝ)) volume := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      exact ((integrableOn_Ioi_rpow_iff (by positivity)).mpr
        (by norm_num : (-2 : ℝ) < -1)).const_mul C
    exact hsplit.integrableOn
  let σ : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 2)
  have hσ_gt1 : ∀ n : ℕ, 1 < σ n := fun n ↦ by
    dsimp [σ]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hσ_le2 : ∀ n : ℕ, σ n ≤ 2 := fun n ↦ by
    dsimp [σ]
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hσ_tend : Tendsto σ atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [σ] using tendsto_const_nhds.add h0
  have hσ_c : Tendsto (fun n : ℕ ↦ (σ n : ℂ)) atTop (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hσ_tend).congr fun _ ↦ rfl
  have hexp_tend : Tendsto (fun n : ℕ ↦ (σ n : ℂ) - 1) atTop (𝓝 0) := by
    have h := hσ_c.sub (tendsto_const_nhds (x := (1 : ℂ)))
    rwa [sub_self] at h
  have hdct : Tendsto
      (fun n : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ ((σ n : ℂ) - 1) • zetaInv F x)
      atTop (𝓝 (∫ x in Set.Ioi (0 : ℝ), zetaInv F x)) := by
    refine tendsto_integral_of_dominated_convergence B
      (fun n ↦ (mellinConvergent_zetaInv hF (by simpa using hσ_gt1 n)).aestronglyMeasurable)
      hB_int (fun n ↦ ?_) ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re,
        Complex.ofReal_re, Complex.one_re]
      rcases le_or_gt x 1 with hx1 | hx1
      · have hpow_le : x ^ (σ n - 1) ≤ 1 :=
          Real.rpow_le_one hx.le hx1 (sub_nonneg.mpr (hσ_gt1 n).le)
        have h1 : x ^ (σ n - 1) * ‖zetaInv F x‖ ≤ ‖zetaInv F x‖ :=
          mul_le_of_le_one_left (norm_nonneg _) hpow_le
        have h2 : 0 ≤ (Set.Ioi (1 : ℝ)).indicator (fun y ↦ C * y ^ (-2 : ℝ)) x :=
          Set.indicator_nonneg (fun y (hy : 1 < y) ↦
            mul_nonneg hC_pos.le (Real.rpow_nonneg (zero_lt_one.trans hy).le _)) x
        exact h1.trans (le_add_of_nonneg_right h2)
      · have hpow_le : x ^ (σ n - 1) ≤ x := by
          have h := Real.rpow_le_rpow_of_exponent_le hx1.le
            (show σ n - 1 ≤ 1 by linarith [hσ_le2 n])
          rwa [Real.rpow_one] at h
        have hzeta_bd : ‖zetaInv F x‖ ≤ C * x ^ (-3 : ℝ) := by
          simpa [hmax] using hC x hx
        have hprod_le : x ^ (σ n - 1) * ‖zetaInv F x‖ ≤ C * x ^ (-2 : ℝ) := by
          calc x ^ (σ n - 1) * ‖zetaInv F x‖
              ≤ x * (C * x ^ (-3 : ℝ)) :=
                mul_le_mul hpow_le hzeta_bd (norm_nonneg _) hx.le
            _ = C * (x ^ (1 : ℝ) * x ^ (-3 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = C * x ^ (-2 : ℝ) := by
                rw [← Real.rpow_add hx]; congr 2; norm_num
        dsimp [B]
        rw [Set.indicator_of_mem hx1]
        exact hprod_le.trans (le_add_of_nonneg_left (norm_nonneg _))
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      have hcpow_cont : ContinuousAt (fun z : ℂ ↦ (x : ℂ) ^ z) 0 :=
        (differentiable_id.const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).continuous.continuousAt
      have hcpow_tend : Tendsto (fun n : ℕ ↦ (x : ℂ) ^ ((σ n : ℂ) - 1)) atTop (𝓝 1) := by
        have h := (hcpow_cont.tendsto.comp hexp_tend).congr fun _ ↦ rfl
        rwa [Complex.cpow_zero] at h
      simpa using hcpow_tend.smul_const (zetaInv F x)
  have hmellin_tend : Tendsto
      (fun n : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ ((σ n : ℂ) - 1) • zetaInv F x)
      atTop (𝓝 0) := by
    have heq : ∀ n : ℕ,
        (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ ((σ n : ℂ) - 1) • zetaInv F x) =
          mellin F (σ n) * (((σ n : ℂ) - 1) * (riemannZeta₁ (σ n))⁻¹) := by
      intro n
      have hgt : 1 < ((σ n : ℂ)).re := by simpa using hσ_gt1 n
      have hne1 : (σ n : ℂ) ≠ 1 := by
        intro h1; have hre := congrArg Complex.re h1; simp at hre; linarith [hσ_gt1 n]
      change mellin (zetaInv F) (σ n) = _
      rw [mellin_zetaInv_eq_div_riemannZeta hF hgt, div_eq_mul_inv,
        inv_riemannZeta_eq_sub_mul_of_ne_one hne1]
    simp_rw [heq]
    have hm_cont : ContinuousAt (mellin F) 1 :=
      (differentiable_mellin_of_isHMinus hF 1).continuousAt
    have hz1_cont : ContinuousAt (fun s : ℂ ↦ (riemannZeta₁ s)⁻¹) 1 :=
      (differentiable_riemannZeta₁ 1).continuousAt.inv₀
        (by rw [riemannZeta₁_one]; exact one_ne_zero)
    have hprod_tend : Tendsto
        (fun n : ℕ ↦ mellin F (σ n) * (((σ n : ℂ) - 1) * (riemannZeta₁ (σ n))⁻¹))
        atTop (𝓝 (mellin F 1 * (0 * (riemannZeta₁ 1)⁻¹))) :=
      ((hm_cont.tendsto.comp hσ_c).congr fun _ ↦ rfl).mul
        (hexp_tend.mul ((hz1_cont.tendsto.comp hσ_c).congr fun _ ↦ rfl))
    simpa using hprod_tend
  exact tendsto_nhds_unique hdct hmellin_tend

/-- Vanishing of the whole-line integral $\int_{-\infty}^\infty Z^{-1}F(t)\,dt = 0$ for every
$F \in \mathcal{H}_-$. -/
theorem integral_zetaInv_eq_zero {F : ℝ → ℂ} (hF : IsHMinus F) :
    (∫ t : ℝ, zetaInv F t) = 0 := by
  rw [← fourier2Pi_zero_eq_integral]
  exact fourier2Pi_zetaInv_zero hF

end Papers.arxiv_2404_11902
