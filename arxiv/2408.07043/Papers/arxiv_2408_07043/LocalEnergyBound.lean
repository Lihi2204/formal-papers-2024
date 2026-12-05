/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Hong, "On local energy decay for
   solutions to the b-family of peakon equations", arXiv:2408.07043v1,
   https://arxiv.org/abs/2408.07043v1, DOI: https://doi.org/10.1016/j.na.2024.113739. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07043.LocalEnergyDeriv

import TauCeti.Analysis.Sobolev.W1p.SupercriticalMultiplication

/-!
# Derivative Bound for the Local Momentum Virial Functional (`Lemma \ref{e-bound}`)

This file proves `Lemma \ref{e-bound}` (`abs_deriv_localMomentumVirialFun_le`): for `t` sufficiently
large (`t ≥ 10` and `1 ≤ λ_{1/2}(t)`), the exact time derivative `d/dt ℰ(t)` of the weighted
momentum virial functional `ℰ(t) = ∫ sech²(x / λ_{1/2}(t)) m(t, x) dx` satisfies
`|ℰ'(t)| ≤ C_mom / (t log² t) + 6 M₀ (log t / t^{3/2}) +`
`(7 + |b - 1|) / λ_{1/2}(t) ∫ sech²(x / λ_{1/2}(t)) (u² + (u')²) dx`.

## Main declarations

* `Papers.«arxiv-2408.07043».abs_deriv_localMomentumVirialFun_le`

## Source correspondence

* `preprint.tex`: `Lemma \ref{e-bound}` (lines 660–707) and
  `\eqref{m-youngs}` (lines 681–691).

## Formalization notes

None in `Lemma \ref{e-bound}` itself; see `README.md#formalization-notes` for intermediate
estimates (`|ψ'| ≤ ψ` and `|ψ''| ≤ ψ`) in `preprint.tex` lines 644 and 746.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory RealLineHelmholtz Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_07043

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma finrank_real_lt_two : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0) := by simp

private def h1OfContDiff1 {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    W1p (volume : Measure ℝ) ⊤ 2 :=
  have hg0' : MemLp g 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  have hg1' : MemLp (deriv g) 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  W1p.mk (hg0'.toLp g) (hg1'.toLp (deriv g)) <| by
    have hw := hasWeakFDerivOn_of_differentiableOn (μ := (volume : Measure ℝ)) (Ω := ⊤)
      ((hg.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      (fun x _ ↦ hg.differentiable one_ne_zero x)
    refine (hw.congr_ae hg0'.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg1'.coeFn_toLp] with x hx
    rw [hx]
    exact ContinuousLinearMap.ext fun y ↦ by simp

private lemma h1ValueL_h1OfContDiff1_ae {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    (h1ValueL (h1OfContDiff1 hg hg0 hg1) : ℝ → ℝ) =ᵐ[volume] g := by
  have hg0' : MemLp g 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  filter_upwards [hg0'.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
  rw [coeFn_h1ValueL, h1OfContDiff1, W1p.value_mk]; exact hx

private lemma h1DerivL_h1OfContDiff1_ae {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    (h1DerivL (h1OfContDiff1 hg hg0 hg1) : ℝ → ℝ) =ᵐ[volume] deriv g := by
  have hg1' : MemLp (deriv g) 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  filter_upwards [hg1'.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
  rw [coeFn_h1DerivL, h1OfContDiff1, W1p.gradient_mk]; exact hx

private def h1Prod (a b : W1p (volume : Measure ℝ) ⊤ 2) : W1p (volume : Measure ℝ) ⊤ 2 :=
  W1p.mul (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) finrank_real_lt_two
    (a : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞))
    (b : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞))

private lemma h1ValueL_h1Prod_ae (a b : W1p (volume : Measure ℝ) ⊤ 2) :
    (h1ValueL (h1Prod a b) : ℝ → ℝ) =ᵐ[volume] fun x ↦ h1ValueL a x * h1ValueL b x := by
  let a' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := a
  let b' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := b
  filter_upwards [W1p.value_mul_ae (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
      finrank_real_lt_two a' b',
    W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) a'
      finrank_real_lt_two,
    W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) b'
      finrank_real_lt_two] with x hm ha hb
  have hv : h1ValueL (h1Prod a b) x =
      W1p.value (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two a' b') x :=
    coeFn_h1ValueL _ x
  rw [hv, hm, ← ha, ← hb]
  exact congrArg₂ (· * ·) (coeFn_h1ValueL a x).symm (coeFn_h1ValueL b x).symm

private lemma h1DerivL_h1Prod_ae (a b : W1p (volume : Measure ℝ) ⊤ 2) :
    (h1DerivL (h1Prod a b) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ h1ValueL a x * h1DerivL b x + h1ValueL b x * h1DerivL a x := by
  let a' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := a
  let b' : W1p (volume : Measure ℝ) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) := b
  filter_upwards [W1p.gradient_mul_ae (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
      finrank_real_lt_two a' b',
    W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) a'
      finrank_real_lt_two,
    W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0)) b'
      finrank_real_lt_two] with x hm ha hb
  have hg : h1DerivL (h1Prod a b) x =
      W1p.gradient (W1p.mul (p := (2 : ℝ≥0)) finrank_real_lt_two a' b') x := coeFn_h1DerivL _ x
  rw [hg, hm, ← ha, ← hb]
  simp only [smul_eq_mul]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· * ·) (coeFn_h1ValueL a x).symm (coeFn_h1DerivL b x).symm)
    (congrArg₂ (· * ·) (coeFn_h1ValueL b x).symm (coeFn_h1DerivL a x).symm)

private lemma localVirial_term1_bound {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hu : ContinuousOn u (Ici 0)) {b : ℝ}
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume)
    {t : ℝ} (ht10 : 10 ≤ t) :
    let lam : ℝ := scaleLambda (1 / 2) t
    let lam' : ℝ := (t ^ ((1 / 2 : ℝ) - 1) / Real.log t) * ((1 / 2 : ℝ) - 1 / Real.log t)
    let M₀ : ℝ := ∫ x : ℝ, h2Momentum (u 0) x
    let C_mom : ℝ := ∫ y : ℝ, y ^ 2 * sechSqWeight y
    |-(lam' / lam) * (∫ x : ℝ, (x / lam) * sechSqWeightDeriv (x / lam) * h2Momentum (u t) x)| ≤
      C_mom * (t * (Real.log t) ^ 2)⁻¹ +
        (6 * M₀) * (Real.log t / t ^ (3 / 2 : ℝ)) +
        lam⁻¹ * (∫ x : ℝ, sechSqWeight (x / lam) * (h2ValueL (u t) x) ^ 2) := by
  intro lam lam' M₀ C_mom
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := by linarith
  have hlog2 : 2 < Real.log t := two_lt_log_of_ten_le ht10
  have hlog0 : 0 < Real.log t := by linarith
  have hlam_pos : 0 < lam := scaleLambda_pos (1 / 2) ht1
  have hu_int : Integrable (h2ValueL (u t) : ℝ → ℝ) volume :=
    integrable_h2ValueL_of_nonneg_h2Momentum hu hw hm0_nn hm0_int (mem_Ici.mpr ht0.le)
  have hud_int1 : Integrable (h2DerivL (u t) : ℝ → ℝ) volume :=
    integrable_h2DerivL_of_nonneg_h2Momentum hu hw hm0_nn hm0_int (mem_Ici.mpr ht0.le)
  have hud_int1_bd : ∫ x : ℝ, |h2DerivL (u t) x| ≤ M₀ :=
    integral_abs_h2DerivL_le_integral_h2Momentum hu hw hm0_nn hm0_int (mem_Ici.mpr ht0.le)
  have hM0_nn : 0 ≤ M₀ := (integral_nonneg fun _ ↦ abs_nonneg _).trans hud_int1_bd
  have hfac_nn : 0 ≤ (1 / 2 : ℝ) - 1 / Real.log t := by
    have : 1 / Real.log t ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hlog2.le
    linarith
  have hfac_le : (1 / 2 : ℝ) - 1 / Real.log t ≤ 1 := by linarith [div_pos one_pos hlog0]
  have hlam'_abs : |lam'| ≤ t ^ (-(1 / 2 : ℝ)) / Real.log t := by
    have hpow_neg : t ^ ((1 / 2 : ℝ) - 1) = t ^ (-(1 / 2 : ℝ)) := by norm_num
    dsimp only [lam']; rw [hpow_neg, abs_mul, abs_of_nonneg hfac_nn,
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg ht0.le _) hlog0.le)]
    exact mul_le_of_le_one_right (div_nonneg (Real.rpow_nonneg ht0.le _) hlog0.le) hfac_le
  have hlam'_sq : lam' ^ 2 ≤ (t * (Real.log t) ^ 2)⁻¹ := by
    calc lam' ^ 2 = |lam'| ^ 2 := (sq_abs _).symm
      _ ≤ (t ^ (-(1 / 2 : ℝ)) / Real.log t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlam'_abs 2
      _ = (t ^ (-(1 / 2 : ℝ))) ^ 2 / (Real.log t) ^ 2 := div_pow _ _ 2
      _ = t⁻¹ / (Real.log t) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
          norm_num [Real.rpow_neg_one]
      _ = (t * (Real.log t) ^ 2)⁻¹ := by rw [div_eq_mul_inv, mul_inv_rev, mul_comm t⁻¹]
  have hlam'_ratio : |lam'| / lam ^ 2 ≤ Real.log t / t ^ (3 / 2 : ℝ) := by
    calc |lam'| / lam ^ 2
        ≤ (t ^ (-(1 / 2 : ℝ)) / Real.log t) / (t ^ (1 / 2 : ℝ) / Real.log t) ^ 2 := by
          dsimp only [lam]; rw [scaleLambda_def]; gcongr
      _ = Real.log t * (t ^ (-(1 / 2 : ℝ)) / (t ^ (1 / 2 : ℝ)) ^ 2) := by
          rw [div_pow]; field_simp [hlog0.ne']
      _ = Real.log t / t ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul ht0.le,
            ← Real.rpow_sub ht0, show -(1 / 2 : ℝ) - 1 / 2 * ((2 : ℕ) : ℝ) = -(3 / 2 : ℝ) by
              norm_num, Real.rpow_neg ht0.le]; ring
  let g₁ : ℝ → ℝ := fun x ↦ (x / lam) * sechSqWeightDeriv (x / lam)
  let g₁' : ℝ → ℝ := fun x ↦
    lam⁻¹ * (sechSqWeightDeriv (x / lam) + (x / lam) * sechSqWeightSecondDeriv (x / lam))
  have hg₁_cd : ContDiff ℝ 1 g₁ :=
    (contDiff_id.div_const lam).mul (contDiff_sechSqWeightDeriv.comp (contDiff_id.div_const lam))
  have hg₁_d : ∀ x : ℝ, HasDerivAt g₁ (g₁' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y / lam) lam⁻¹ x := by
      simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' x).mul_const lam⁻¹
    have h2 : HasDerivAt (fun y : ℝ ↦ sechSqWeightDeriv (y / lam))
        (lam⁻¹ * sechSqWeightSecondDeriv (x / lam)) x :=
      ((hasDerivAt_sechSqWeightDeriv (x / lam)).comp x h1).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [g₁']; ring
  have hg₁_deriv_eq : deriv g₁ = g₁' := funext fun x ↦ (hg₁_d x).deriv
  have hg₁_mem0 : MemLp g₁ 2 volume := by
    have hc : Continuous g₁ := hg₁_cd.continuous
    refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ?_
    refine ((integrable_sq_mul_sechSqWeight.comp_div hlam_pos.ne').const_mul 4).mono'
      (hc.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have hpt : |g₁ x| ≤ 2 * |(x / lam) * sechSqWeight (x / lam)| := by
      dsimp only [g₁]
      rw [abs_mul, abs_mul, abs_of_pos (sechSqWeight_pos _)]
      nlinarith [abs_sechSqWeightDeriv_le (x / lam), abs_nonneg (x / lam)]
    calc |g₁ x| ^ 2 ≤ (2 * |(x / lam) * sechSqWeight (x / lam)|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hpt 2
      _ = 4 * ((x / lam) ^ 2 * (sechSqWeight (x / lam) * sechSqWeight (x / lam))) := by
          rw [mul_pow, sq_abs, mul_pow, sq (sechSqWeight (x / lam))]; ring
      _ ≤ 4 * ((x / lam) ^ 2 * sechSqWeight (x / lam)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (by norm_num)
          exact mul_le_of_le_one_left (sechSqWeight_pos _).le (sechSqWeight_le_one _)
  have hg₁_mem1 : MemLp (deriv g₁) 2 volume := by
    rw [hg₁_deriv_eq]
    have hc : Continuous g₁' := by
      have heq : g₁' = deriv g₁ := hg₁_deriv_eq.symm
      rw [heq]; exact hg₁_cd.continuous_deriv (le_refl 1)
    refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ?_
    have hi1 := (integrable_sechSqWeight.comp_div hlam_pos.ne').const_mul (8 * lam⁻¹ ^ 2)
    have hi2 := (integrable_sq_mul_sechSqWeight.comp_div hlam_pos.ne').const_mul (32 * lam⁻¹ ^ 2)
    refine (hi1.add hi2).mono' (hc.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have h1 := abs_sechSqWeightDeriv_le (x / lam)
    have h2 := abs_sechSqWeightSecondDeriv_le (x / lam)
    have hpt : |g₁' x| ≤
        lam⁻¹ * (2 * sechSqWeight (x / lam) + 4 * |x / lam| * sechSqWeight (x / lam)) := by
      dsimp only [g₁']
      rw [abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 ?_))
        (inv_pos.mpr hlam_pos).le
      rw [abs_mul]
      calc |x / lam| * |sechSqWeightSecondDeriv (x / lam)|
          ≤ |x / lam| * (4 * sechSqWeight (x / lam)) :=
            mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = 4 * |x / lam| * sechSqWeight (x / lam) := by ring
    have hsq1 : (2 * sechSqWeight (x / lam)) ^ 2 ≤ 4 * sechSqWeight (x / lam) := by
      nlinarith [sechSqWeight_pos (x / lam), sechSqWeight_le_one (x / lam)]
    have hsq2 : (4 * |x / lam| * sechSqWeight (x / lam)) ^ 2 ≤
        16 * ((x / lam) ^ 2 * sechSqWeight (x / lam)) := by
      rw [mul_pow, mul_pow, sq_abs, sq (sechSqWeight (x / lam))]
      have hsec := mul_le_of_le_one_left (sechSqWeight_pos (x / lam)).le
        (sechSqWeight_le_one (x / lam))
      nlinarith [sq_nonneg (x / lam), hsec]
    have hsq_ab : (2 * sechSqWeight (x / lam) + 4 * |x / lam| * sechSqWeight (x / lam)) ^ 2 ≤
        2 * (4 * sechSqWeight (x / lam)) +
          2 * (16 * ((x / lam) ^ 2 * sechSqWeight (x / lam))) := by
      nlinarith [sq_nonneg (2 * sechSqWeight (x / lam) - 4 * |x / lam| * sechSqWeight (x / lam)),
        hsq1, hsq2]
    calc |g₁' x| ^ 2
        ≤ (lam⁻¹ * (2 * sechSqWeight (x / lam) + 4 * |x / lam| * sechSqWeight (x / lam))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hpt 2
      _ = lam⁻¹ ^ 2 *
            (2 * sechSqWeight (x / lam) + 4 * |x / lam| * sechSqWeight (x / lam)) ^ 2 := by ring
      _ ≤ lam⁻¹ ^ 2 * (2 * (4 * sechSqWeight (x / lam)) +
            2 * (16 * ((x / lam) ^ 2 * sechSqWeight (x / lam)))) :=
          mul_le_mul_of_nonneg_left hsq_ab (sq_nonneg _)
      _ = 8 * lam⁻¹ ^ 2 * sechSqWeight (x / lam) +
            32 * lam⁻¹ ^ 2 * ((x / lam) ^ 2 * sechSqWeight (x / lam)) := by ring
  let G₁ : W1p (volume : Measure ℝ) ⊤ 2 := h1OfContDiff1 hg₁_cd hg₁_mem0 hg₁_mem1
  have hG₁_val := h1ValueL_h1OfContDiff1_ae hg₁_cd hg₁_mem0 hg₁_mem1
  have hG₁_der := h1DerivL_h1OfContDiff1_ae hg₁_cd hg₁_mem0 hg₁_mem1
  have hibp_u2 : ∫ x : ℝ, g₁ x * h2SecondDerivL (u t) x = -∫ x : ℝ, g₁' x * h2DerivL (u t) x := by
    have hin := inner_h2SecondDerivL_eq_neg_inner (u t) G₁
    have hl : inner ℝ (h2SecondDerivL (u t)) (h1ValueL G₁) =
        ∫ x : ℝ, g₁ x * h2SecondDerivL (u t) x := by
      rw [L2.inner_def]
      refine integral_congr_ae (hG₁_val.mono fun x hx ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]
    have hr : inner ℝ (h2DerivL (u t)) (h1DerivL G₁) = ∫ x : ℝ, g₁' x * h2DerivL (u t) x := by
      rw [L2.inner_def]
      refine integral_congr_ae (hG₁_der.mono fun x hx ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx, hg₁_deriv_eq]
    rw [hl, hr] at hin; exact hin
  have hi_g1_u : Integrable (fun x : ℝ ↦ g₁ x * h2ValueL (u t) x) volume :=
    ((Lp.memLp (h1ValueL G₁)).integrable_mul (Lp.memLp (h2ValueL (u t)))).congr
      (hG₁_val.mono fun x hx ↦ by
        simp only [Pi.mul_apply]; dsimp only [G₁]; rw [hx])
  have hi_g1_u2d : Integrable (fun x : ℝ ↦ g₁ x * h2SecondDerivL (u t) x) volume :=
    ((Lp.memLp (h1ValueL G₁)).integrable_mul (Lp.memLp (h2SecondDerivL (u t)))).congr
      (hG₁_val.mono fun x hx ↦ by
        simp only [Pi.mul_apply]; dsimp only [G₁]; rw [hx])
  have hsplit : ∫ x : ℝ, g₁ x * h2Momentum (u t) x =
      (∫ x : ℝ, g₁ x * h2ValueL (u t) x) + ∫ x : ℝ, g₁' x * h2DerivL (u t) x := by
    have hae : (fun x : ℝ ↦ g₁ x * h2Momentum (u t) x) =ᵐ[volume]
        fun x ↦ g₁ x * h2ValueL (u t) x - g₁ x * h2SecondDerivL (u t) x := by
      filter_upwards [h2Momentum_ae (u t)] with x hx
      rw [hx]; ring
    rw [integral_congr_ae hae, integral_sub hi_g1_u hi_g1_u2d, hibp_u2, sub_neg_eq_add]
  have hbd_u : |-(lam' / lam) * ∫ x : ℝ, g₁ x * h2ValueL (u t) x| ≤
      C_mom * (t * (Real.log t) ^ 2)⁻¹ +
        lam⁻¹ * ∫ x : ℝ, sechSqWeight (x / lam) * (h2ValueL (u t) x) ^ 2 := by
    have hi_abs : Integrable (fun x : ℝ ↦ |(lam' / lam) * g₁ x * h2ValueL (u t) x|) volume :=
      ((hi_g1_u.const_mul (lam' / lam)).abs).congr
        (.of_forall fun x ↦ by dsimp only [g₁]; ring_nf)
    have hi_y1 : Integrable (fun x : ℝ ↦
        lam' ^ 2 * (lam⁻¹ * ((x / lam) ^ 2 * sechSqWeight (x / lam)))) volume :=
      ((integrable_sq_mul_sechSqWeight.comp_div hlam_pos.ne').const_mul lam⁻¹).const_mul _
    have hi_y2 : Integrable (fun x : ℝ ↦
        lam⁻¹ * (sechSqWeight (x / lam) * (h2ValueL (u t) x) ^ 2)) volume :=
      ((integrable_lp_two_sq (h2ValueL (u t))).bdd_mul
        (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          dsimp only [Function.comp_def, id_eq]
          rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)).const_mul
        _
    have hpt : ∀ x : ℝ, |(lam' / lam) * g₁ x * h2ValueL (u t) x| ≤
        lam' ^ 2 * (lam⁻¹ * ((x / lam) ^ 2 * sechSqWeight (x / lam))) +
          lam⁻¹ * (sechSqWeight (x / lam) * (h2ValueL (u t) x) ^ 2) := fun x ↦ by
      have hsec_d : |sechSqWeightDeriv (x / lam)| ≤ 2 * sechSqWeight (x / lam) :=
        abs_sechSqWeightDeriv_le _
      have hy : 2 * |lam' * (x / lam) * h2ValueL (u t) x| ≤
          (lam' * (x / lam)) ^ 2 + (h2ValueL (u t) x) ^ 2 := by
        rw [abs_mul, ← sq_abs (lam' * (x / lam)), ← sq_abs (h2ValueL (u t) x)]
        nlinarith [sq_nonneg (|lam' * (x / lam)| - |h2ValueL (u t) x|)]
      calc |(lam' / lam) * g₁ x * h2ValueL (u t) x|
          = lam⁻¹ * |sechSqWeightDeriv (x / lam)| * |lam' * (x / lam) * h2ValueL (u t) x| := by
            have h1 : (lam' / lam) * g₁ x * h2ValueL (u t) x =
                lam⁻¹ * sechSqWeightDeriv (x / lam) * (lam' * (x / lam) * h2ValueL (u t) x) := by
              dsimp only [g₁]; ring
            rw [h1, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
        _ ≤ lam⁻¹ * (2 * sechSqWeight (x / lam)) * |lam' * (x / lam) * h2ValueL (u t) x| := by
            gcongr
        _ = lam⁻¹ * sechSqWeight (x / lam) * (2 * |lam' * (x / lam) * h2ValueL (u t) x|) := by
            ring
        _ ≤ lam⁻¹ * sechSqWeight (x / lam) * ((lam' * (x / lam)) ^ 2 + (h2ValueL (u t) x) ^ 2) := by
            gcongr; exact mul_nonneg (inv_pos.mpr hlam_pos).le (sechSqWeight_pos _).le
        _ = lam' ^ 2 * (lam⁻¹ * ((x / lam) ^ 2 * sechSqWeight (x / lam))) +
              lam⁻¹ * (sechSqWeight (x / lam) * (h2ValueL (u t) x) ^ 2) := by ring
    have heq_l : |-(lam' / lam) * ∫ x : ℝ, g₁ x * h2ValueL (u t) x| =
        |∫ x : ℝ, (lam' / lam) * g₁ x * h2ValueL (u t) x| := by
      rw [neg_mul, abs_neg, ← integral_const_mul]
      congr 1; exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
    have hcomp_sq : lam⁻¹ * ∫ x : ℝ, (x / lam) ^ 2 * sechSqWeight (x / lam) = C_mom := by
      rw [MeasureTheory.Measure.integral_comp_div (fun y : ℝ ↦ y ^ 2 * sechSqWeight y) lam,
        abs_of_pos hlam_pos, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
    have hC_mom0 : 0 ≤ C_mom :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (sechSqWeight_pos _).le
    rw [heq_l]
    calc |∫ x : ℝ, (lam' / lam) * g₁ x * h2ValueL (u t) x|
        ≤ ∫ x : ℝ, |(lam' / lam) * g₁ x * h2ValueL (u t) x| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x : ℝ ↦ (lam' / lam) * g₁ x * h2ValueL (u t) x)
      _ ≤ ∫ x : ℝ, lam' ^ 2 * (lam⁻¹ * ((x / lam) ^ 2 * sechSqWeight (x / lam))) +
            lam⁻¹ * (sechSqWeight (x / lam) * (h2ValueL (u t) x) ^ 2) :=
          integral_mono hi_abs (hi_y1.add hi_y2) hpt
      _ = lam' ^ 2 * (lam⁻¹ * ∫ x : ℝ, (x / lam) ^ 2 * sechSqWeight (x / lam)) +
            lam⁻¹ * ∫ x : ℝ, sechSqWeight (x / lam) * (h2ValueL (u t) x) ^ 2 := by
          rw [integral_add hi_y1 hi_y2, integral_const_mul, integral_const_mul, integral_const_mul]
      _ = C_mom * lam' ^ 2 + lam⁻¹ * ∫ x : ℝ, sechSqWeight (x / lam) * (h2ValueL (u t) x) ^ 2 := by
          rw [hcomp_sq, mul_comm C_mom]
      _ ≤ C_mom * (t * (Real.log t) ^ 2)⁻¹ +
            lam⁻¹ * ∫ x : ℝ, sechSqWeight (x / lam) * (h2ValueL (u t) x) ^ 2 := by
          gcongr
  have hbd_u'' : |-(lam' / lam) * ∫ x : ℝ, g₁' x * h2DerivL (u t) x| ≤
      (6 * M₀) * (Real.log t / t ^ (3 / 2 : ℝ)) := by
    have hg₁'_sup : ∀ x : ℝ, |g₁' x| ≤ 6 * lam⁻¹ := fun x ↦ by
      dsimp only [g₁']
      rw [abs_mul, abs_of_pos (inv_pos.mpr hlam_pos), mul_comm 6 lam⁻¹]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hlam_pos).le
      have h1 : |sechSqWeightDeriv (x / lam)| ≤ 2 :=
        (abs_sechSqWeightDeriv_le _).trans (by nlinarith [sechSqWeight_le_one (x / lam)])
      have h2 : |(x / lam) * sechSqWeightSecondDeriv (x / lam)| ≤ 4 := by
        rw [abs_mul]
        calc |x / lam| * |sechSqWeightSecondDeriv (x / lam)|
            ≤ |x / lam| * (4 * sechSqWeight (x / lam)) :=
              mul_le_mul_of_nonneg_left (abs_sechSqWeightSecondDeriv_le _) (abs_nonneg _)
          _ = 4 * |(x / lam) * sechSqWeight (x / lam)| := by
              rw [abs_mul, abs_of_pos (sechSqWeight_pos _)]; ring
          _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left (abs_mul_sechSqWeight_le_one _) (by norm_num)
          _ = 4 := mul_one 4
      linarith [abs_add_le (sechSqWeightDeriv (x / lam))
        ((x / lam) * sechSqWeightSecondDeriv (x / lam))]
    have hi_g1'd : Integrable (fun x : ℝ ↦ g₁' x * h2DerivL (u t) x) volume :=
      hud_int1.bdd_mul ((hg₁_deriv_eq ▸ hg₁_cd.continuous_deriv (le_refl 1)).aestronglyMeasurable)
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg₁'_sup x)
    have hint_le : |∫ x : ℝ, g₁' x * h2DerivL (u t) x| ≤ 6 * lam⁻¹ * M₀ := by
      calc |∫ x : ℝ, g₁' x * h2DerivL (u t) x|
          ≤ ∫ x : ℝ, |g₁' x * h2DerivL (u t) x| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x : ℝ ↦ g₁' x * h2DerivL (u t) x)
        _ ≤ ∫ x : ℝ, (6 * lam⁻¹) * |h2DerivL (u t) x| := by
            refine integral_mono hi_g1'd.abs (hud_int1.abs.const_mul _) fun x ↦ ?_
            dsimp only; rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hg₁'_sup x) (abs_nonneg _)
        _ = (6 * lam⁻¹) * ∫ x : ℝ, |h2DerivL (u t) x| := integral_const_mul _ _
        _ ≤ (6 * lam⁻¹) * M₀ := mul_le_mul_of_nonneg_left hud_int1_bd (by positivity)
    rw [abs_mul, abs_neg, abs_div, abs_of_pos hlam_pos]
    calc (|lam'| / lam) * |∫ x : ℝ, g₁' x * h2DerivL (u t) x|
        ≤ (|lam'| / lam) * (6 * lam⁻¹ * M₀) := by gcongr
      _ = (6 * M₀) * (|lam'| / lam ^ 2) := by ring
      _ ≤ (6 * M₀) * (Real.log t / t ^ (3 / 2 : ℝ)) := by gcongr
  have heq_main : -(lam' / lam) * (∫ x : ℝ, g₁ x * h2Momentum (u t) x) =
      (-(lam' / lam) * ∫ x : ℝ, g₁ x * h2ValueL (u t) x) +
        (-(lam' / lam) * ∫ x : ℝ, g₁' x * h2DerivL (u t) x) := by
    rw [hsplit]; ring
  change |-(lam' / lam) * (∫ x : ℝ, g₁ x * h2Momentum (u t) x)| ≤ _
  rw [heq_main]
  exact (abs_add_le _ _).trans (by linarith [hbd_u, hbd_u''])

private lemma localVirial_term2_bound {b : ℝ} {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    {t : ℝ} (ht1 : 1 < t) (hlam1 : 1 ≤ scaleLambda (1 / 2) t) :
    let lam : ℝ := scaleLambda (1 / 2) t
    |lam⁻¹ * ∫ x : ℝ, sechSqWeightDeriv (x / lam) *
        (h2ValueL (u t) x * h2Momentum (u t) x +
          ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2))| ≤
      (6 + |b - 1|) * lam⁻¹ *
        ∫ x : ℝ, sechSqWeight (x / lam) * ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2) := by
  intro lam
  have hlam_pos : 0 < lam := scaleLambda_pos (1 / 2) ht1
  let η₁ : ℝ → ℝ := fun x ↦ sechSqWeightDeriv (x / lam)
  let η₁' : ℝ → ℝ := fun x ↦ lam⁻¹ * sechSqWeightSecondDeriv (x / lam)
  have hη₁_cd : ContDiff ℝ 1 η₁ := contDiff_sechSqWeightDeriv.comp (contDiff_id.div_const lam)
  have hη₁_d : ∀ x : ℝ, HasDerivAt η₁ (η₁' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y / lam) lam⁻¹ x := by
      simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' x).mul_const lam⁻¹
    exact ((hasDerivAt_sechSqWeightDeriv (x / lam)).comp x h1).congr_deriv
      (by dsimp only [η₁']; ring)
  have hη₁_deriv_eq : deriv η₁ = η₁' := funext fun x ↦ (hη₁_d x).deriv
  have hη₁_mem0 : MemLp η₁ 2 volume := memLp_two_sechSqWeightDeriv_div hlam_pos
  have hη₁_mem1 : MemLp (deriv η₁) 2 volume := by
    rw [hη₁_deriv_eq]
    exact (memLp_two_sechSqWeightSecondDeriv_div hlam_pos).const_mul lam⁻¹
  let H₁ : W1p (volume : Measure ℝ) ⊤ 2 := h1OfContDiff1 hη₁_cd hη₁_mem0 hη₁_mem1
  have hH₁_val := h1ValueL_h1OfContDiff1_ae hη₁_cd hη₁_mem0 hη₁_mem1
  have hH₁_der := h1DerivL_h1OfContDiff1_ae hη₁_cd hη₁_mem0 hη₁_mem1
  let Wprod : W1p (volume : Measure ℝ) ⊤ 2 := h1Prod (h2ToH1L (u t)) H₁
  have hW_val : (h1ValueL Wprod : ℝ → ℝ) =ᵐ[volume] fun x ↦ h2ValueL (u t) x * η₁ x := by
    filter_upwards [h1ValueL_h1Prod_ae (h2ToH1L (u t)) H₁, hH₁_val] with x hp hv
    rw [hp, hv, h2ValueL_apply]
  have hW_der : (h1DerivL Wprod : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ h2ValueL (u t) x * η₁' x + η₁ x * h2DerivL (u t) x := by
    filter_upwards [h1DerivL_h1Prod_ae (h2ToH1L (u t)) H₁, hH₁_val, hH₁_der] with x hp hv hd
    rw [hp, hv, hd, hη₁_deriv_eq, h2ValueL_apply, h2DerivL_apply]
  have hibp_prod : ∫ x : ℝ, η₁ x * h2ValueL (u t) x * h2SecondDerivL (u t) x =
      -∫ x : ℝ, (η₁' x * h2ValueL (u t) x * h2DerivL (u t) x +
        η₁ x * (h2DerivL (u t) x) ^ 2) := by
    have hin := inner_h2SecondDerivL_eq_neg_inner (u t) Wprod
    have hl : inner ℝ (h2SecondDerivL (u t)) (h1ValueL Wprod) =
        ∫ x : ℝ, η₁ x * h2ValueL (u t) x * h2SecondDerivL (u t) x := by
      rw [L2.inner_def]
      refine integral_congr_ae (hW_val.mono fun x hx ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
    have hr : inner ℝ (h2DerivL (u t)) (h1DerivL Wprod) =
        ∫ x : ℝ, (η₁' x * h2ValueL (u t) x * h2DerivL (u t) x +
          η₁ x * (h2DerivL (u t) x) ^ 2) := by
      rw [L2.inner_def]
      refine integral_congr_ae (hW_der.mono fun x hx ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
    rw [hl, hr] at hin; exact hin
  have hη₁_bd : ∀ x : ℝ, |η₁ x| ≤ 2 := fun x ↦
    (abs_sechSqWeightDeriv_le (x / lam)).trans (by nlinarith [sechSqWeight_le_one (x / lam)])
  have hη₁'_bd : ∀ x : ℝ, |η₁' x| ≤ 4 * lam⁻¹ := fun x ↦ by
    dsimp only [η₁']; rw [abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
    have h4 : |sechSqWeightSecondDeriv (x / lam)| ≤ 4 :=
      (abs_sechSqWeightSecondDeriv_le (x / lam)).trans
        (by nlinarith [sechSqWeight_le_one (x / lam)])
    calc lam⁻¹ * |sechSqWeightSecondDeriv (x / lam)| ≤ lam⁻¹ * 4 :=
          mul_le_mul_of_nonneg_left h4 (inv_pos.mpr hlam_pos).le
      _ = 4 * lam⁻¹ := by ring
  have hη₁_cont : Continuous η₁ := hη₁_cd.continuous
  have hη₁'_cont : Continuous η₁' := by
    have heq : η₁' = deriv η₁ := hη₁_deriv_eq.symm
    rw [heq]; exact hη₁_cd.continuous_deriv (le_refl 1)
  have hi_u2 : Integrable (fun x : ℝ ↦ (h2ValueL (u t) x) ^ 2) volume :=
    integrable_lp_two_sq (h2ValueL (u t))
  have hi_d2 : Integrable (fun x : ℝ ↦ (h2DerivL (u t) x) ^ 2) volume :=
    integrable_lp_two_sq (h2DerivL (u t))
  have hi_ud : Integrable (fun x : ℝ ↦ h2ValueL (u t) x * h2DerivL (u t) x) volume :=
    (Lp.memLp (h2ValueL (u t))).integrable_mul (Lp.memLp (h2DerivL (u t)))
  have hi_um : Integrable (fun x : ℝ ↦ η₁ x * (h2ValueL (u t) x * h2Momentum (u t) x)) volume :=
    ((Lp.memLp (h2ValueL (u t))).integrable_mul (Lp.memLp (h2Momentum (u t)))).bdd_mul
      hη₁_cont.aestronglyMeasurable (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hη₁_bd x)
  have hi_b12 : Integrable (fun x : ℝ ↦
      η₁ x * (((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2))) volume :=
    ((hi_u2.sub hi_d2).const_mul ((b - 1) / 2)).bdd_mul hη₁_cont.aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hη₁_bd x)
  have hi_uu : Integrable (fun x : ℝ ↦ η₁ x * (h2ValueL (u t) x) ^ 2) volume :=
    hi_u2.bdd_mul hη₁_cont.aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hη₁_bd x)
  have hi_uu'' : Integrable (fun x : ℝ ↦ η₁ x * h2ValueL (u t) x * h2SecondDerivL (u t) x)
      volume :=
    ((Lp.memLp (h1ValueL Wprod)).integrable_mul (Lp.memLp (h2SecondDerivL (u t)))).congr
      (hW_val.mono fun x hx ↦ by simp only [Pi.mul_apply]; rw [hx]; ring)
  have hi_η'ud : Integrable (fun x : ℝ ↦ η₁' x * h2ValueL (u t) x * h2DerivL (u t) x) volume :=
    (hi_ud.bdd_mul hη₁'_cont.aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hη₁'_bd x)).congr
      (.of_forall fun x ↦ by dsimp only; ring)
  have hi_ηdd : Integrable (fun x : ℝ ↦ η₁ x * (h2DerivL (u t) x) ^ 2) volume :=
    hi_d2.bdd_mul hη₁_cont.aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hη₁_bd x)
  have hrew : ∫ x : ℝ, η₁ x * (h2ValueL (u t) x * h2Momentum (u t) x +
        ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2)) =
      ∫ x : ℝ, (η₁ x * (((1 + (b - 1) / 2) * (h2ValueL (u t) x) ^ 2) +
          ((1 - (b - 1) / 2) * (h2DerivL (u t) x) ^ 2)) +
        η₁' x * h2ValueL (u t) x * h2DerivL (u t) x) := by
    have hsplit_um : ∫ x : ℝ, η₁ x * (h2ValueL (u t) x * h2Momentum (u t) x) =
        (∫ x : ℝ, η₁ x * (h2ValueL (u t) x) ^ 2) -
          ∫ x : ℝ, η₁ x * h2ValueL (u t) x * h2SecondDerivL (u t) x := by
      have hae : (fun x : ℝ ↦ η₁ x * (h2ValueL (u t) x * h2Momentum (u t) x)) =ᵐ[volume]
          fun x ↦ η₁ x * (h2ValueL (u t) x) ^ 2 -
            η₁ x * h2ValueL (u t) x * h2SecondDerivL (u t) x := by
        filter_upwards [h2Momentum_ae (u t)] with x hx
        rw [hx]; ring
      rw [integral_congr_ae hae, integral_sub hi_uu hi_uu'']
    have hlhs : ∫ x : ℝ, η₁ x * (h2ValueL (u t) x * h2Momentum (u t) x +
          ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2)) =
        (∫ x : ℝ, η₁ x * (h2ValueL (u t) x) ^ 2) +
          (∫ x : ℝ, η₁' x * h2ValueL (u t) x * h2DerivL (u t) x) +
          (∫ x : ℝ, η₁ x * (h2DerivL (u t) x) ^ 2) +
          ∫ x : ℝ, η₁ x * (((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2)) := by
      have h1 : ∫ x : ℝ, η₁ x * (h2ValueL (u t) x * h2Momentum (u t) x +
            ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2)) =
          (∫ x : ℝ, η₁ x * (h2ValueL (u t) x * h2Momentum (u t) x)) +
            ∫ x : ℝ, η₁ x *
              (((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2)) := by
        rw [← integral_add hi_um hi_b12]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
      rw [h1, hsplit_um, hibp_prod, sub_neg_eq_add, integral_add hi_η'ud hi_ηdd]
      ring
    have hrhs : ∫ x : ℝ, (η₁ x * (((1 + (b - 1) / 2) * (h2ValueL (u t) x) ^ 2) +
          ((1 - (b - 1) / 2) * (h2DerivL (u t) x) ^ 2)) +
        η₁' x * h2ValueL (u t) x * h2DerivL (u t) x) =
        ((1 + (b - 1) / 2) * ∫ x : ℝ, η₁ x * (h2ValueL (u t) x) ^ 2) +
          ((1 - (b - 1) / 2) * ∫ x : ℝ, η₁ x * (h2DerivL (u t) x) ^ 2) +
          ∫ x : ℝ, η₁' x * h2ValueL (u t) x * h2DerivL (u t) x := by
      have hi_a := hi_uu.const_mul (1 + (b - 1) / 2)
      have hi_b := hi_ηdd.const_mul (1 - (b - 1) / 2)
      have hi_ab : Integrable (fun x : ℝ ↦
          (1 + (b - 1) / 2) * (η₁ x * (h2ValueL (u t) x) ^ 2) +
          (1 - (b - 1) / 2) * (η₁ x * (h2DerivL (u t) x) ^ 2)) volume :=
        (hi_a.add hi_b).congr (.of_forall fun x ↦ by simp only [Pi.add_apply])
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi_a hi_b,
        ← integral_add hi_ab hi_η'ud]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
    have hb12 :
        ∫ x : ℝ, η₁ x * (((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2)) =
        ((b - 1) / 2) * (∫ x : ℝ, η₁ x * (h2ValueL (u t) x) ^ 2) -
          ((b - 1) / 2) * (∫ x : ℝ, η₁ x * (h2DerivL (u t) x) ^ 2) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (hi_uu.const_mul ((b - 1) / 2)) (hi_ηdd.const_mul ((b - 1) / 2))]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
    rw [hlhs, hrhs, hb12]; ring
  have hi_tot : Integrable (fun x : ℝ ↦
      η₁ x * (((1 + (b - 1) / 2) * (h2ValueL (u t) x) ^ 2) +
          ((1 - (b - 1) / 2) * (h2DerivL (u t) x) ^ 2)) +
        η₁' x * h2ValueL (u t) x * h2DerivL (u t) x) volume :=
    (((hi_uu.const_mul (1 + (b - 1) / 2)).add (hi_ηdd.const_mul (1 - (b - 1) / 2))).congr
      (.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)).add hi_η'ud
  have hsc_cont : Continuous (fun x : ℝ ↦ sechSqWeight (x / lam)) :=
    continuous_sechSqWeight.comp (continuous_id.div_const lam)
  have hi_dom : Integrable (fun x : ℝ ↦
      (6 + |b - 1|) * (sechSqWeight (x / lam) * ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2)))
      volume :=
    (((hi_u2.add hi_d2).bdd_mul hsc_cont.aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)).const_mul
      (6 + |b - 1|)).congr (.of_forall fun x ↦ by simp only [Pi.add_apply])
  have hpt_bd : ∀ x : ℝ,
      |η₁ x * (((1 + (b - 1) / 2) * (h2ValueL (u t) x) ^ 2) +
          ((1 - (b - 1) / 2) * (h2DerivL (u t) x) ^ 2)) +
        η₁' x * h2ValueL (u t) x * h2DerivL (u t) x| ≤
      (6 + |b - 1|) *
        (sechSqWeight (x / lam) * ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2)) := fun x ↦ by
    have hψ_nn : 0 ≤ sechSqWeight (x / lam) := (sechSqWeight_pos _).le
    have h1 := abs_sechSqWeightDeriv_le (x / lam)
    have h2 := abs_sechSqWeightSecondDeriv_le (x / lam)
    have hlam_inv_le : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam1
    have hcoeff1 : |1 + (b - 1) / 2| ≤ 1 + |b - 1| / 2 := by
      calc |1 + (b - 1) / 2| ≤ |(1 : ℝ)| + |(b - 1) / 2| := abs_add_le _ _
        _ = 1 + |b - 1| / 2 := by rw [abs_one, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hcoeff2 : |1 - (b - 1) / 2| ≤ 1 + |b - 1| / 2 := by
      calc |1 - (b - 1) / 2| ≤ |(1 : ℝ)| + |(b - 1) / 2| := abs_sub _ _
        _ = 1 + |b - 1| / 2 := by rw [abs_one, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have ht1_le : |η₁ x * (((1 + (b - 1) / 2) * (h2ValueL (u t) x) ^ 2) +
          ((1 - (b - 1) / 2) * (h2DerivL (u t) x) ^ 2))| ≤
        (2 + |b - 1|) *
          (sechSqWeight (x / lam) * ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2)) := by
      rw [abs_mul]
      have hin : |((1 + (b - 1) / 2) * (h2ValueL (u t) x) ^ 2) +
            ((1 - (b - 1) / 2) * (h2DerivL (u t) x) ^ 2)| ≤
          (1 + |b - 1| / 2) * ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2) := by
        calc |((1 + (b - 1) / 2) * (h2ValueL (u t) x) ^ 2) +
              ((1 - (b - 1) / 2) * (h2DerivL (u t) x) ^ 2)|
            ≤ |(1 + (b - 1) / 2) * (h2ValueL (u t) x) ^ 2| +
                |(1 - (b - 1) / 2) * (h2DerivL (u t) x) ^ 2| := abs_add_le _ _
          _ = |1 + (b - 1) / 2| * (h2ValueL (u t) x) ^ 2 +
                |1 - (b - 1) / 2| * (h2DerivL (u t) x) ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (h2ValueL (u t) x)),
                abs_of_nonneg (sq_nonneg (h2DerivL (u t) x))]
          _ ≤ (1 + |b - 1| / 2) * (h2ValueL (u t) x) ^ 2 +
                (1 + |b - 1| / 2) * (h2DerivL (u t) x) ^ 2 := by gcongr
          _ = (1 + |b - 1| / 2) * ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2) := by ring
      calc |η₁ x| * |((1 + (b - 1) / 2) * (h2ValueL (u t) x) ^ 2) +
              ((1 - (b - 1) / 2) * (h2DerivL (u t) x) ^ 2)|
          ≤ (2 * sechSqWeight (x / lam)) *
              ((1 + |b - 1| / 2) * ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2)) :=
            mul_le_mul h1 hin (abs_nonneg _) (by positivity)
        _ = (2 + |b - 1|) *
              (sechSqWeight (x / lam) * ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2)) := by
            ring
    have ht2_le : |η₁' x * h2ValueL (u t) x * h2DerivL (u t) x| ≤
        4 * (sechSqWeight (x / lam) * ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2)) := by
      have hη'_4 : |η₁' x| ≤ 4 * sechSqWeight (x / lam) := by
        dsimp only [η₁']; rw [abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
        calc lam⁻¹ * |sechSqWeightSecondDeriv (x / lam)|
            ≤ 1 * (4 * sechSqWeight (x / lam)) :=
              mul_le_mul hlam_inv_le h2 (abs_nonneg _) zero_le_one
          _ = 4 * sechSqWeight (x / lam) := one_mul _
      have hud : |h2ValueL (u t) x * h2DerivL (u t) x| ≤
          (h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2 := by
        rw [abs_mul, ← sq_abs (h2ValueL (u t) x), ← sq_abs (h2DerivL (u t) x)]
        nlinarith [sq_nonneg (|h2ValueL (u t) x| - |h2DerivL (u t) x|),
          sq_nonneg (h2ValueL (u t) x), sq_nonneg (h2DerivL (u t) x)]
      calc |η₁' x * h2ValueL (u t) x * h2DerivL (u t) x|
          = |η₁' x| * |h2ValueL (u t) x * h2DerivL (u t) x| := by
            rw [mul_assoc, abs_mul]
        _ ≤ (4 * sechSqWeight (x / lam)) * ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2) :=
            mul_le_mul hη'_4 hud (abs_nonneg _) (by positivity)
        _ = 4 * (sechSqWeight (x / lam) * ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2)) := by
            ring
    refine (abs_add_le _ _).trans ?_
    linarith [ht1_le, ht2_le]
  change |lam⁻¹ * ∫ x : ℝ, η₁ x * (h2ValueL (u t) x * h2Momentum (u t) x +
      ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2))| ≤ _
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
  have hnorm_le : |∫ x : ℝ, (η₁ x * (((1 + (b - 1) / 2) * (h2ValueL (u t) x) ^ 2) +
          ((1 - (b - 1) / 2) * (h2DerivL (u t) x) ^ 2)) +
        η₁' x * h2ValueL (u t) x * h2DerivL (u t) x)| ≤
      ∫ x : ℝ, |η₁ x * (((1 + (b - 1) / 2) * (h2ValueL (u t) x) ^ 2) +
          ((1 - (b - 1) / 2) * (h2DerivL (u t) x) ^ 2)) +
        η₁' x * h2ValueL (u t) x * h2DerivL (u t) x| := by
    have h0 := norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
      (fun x : ℝ ↦ η₁ x * (((1 + (b - 1) / 2) * (h2ValueL (u t) x) ^ 2) +
        ((1 - (b - 1) / 2) * (h2DerivL (u t) x) ^ 2)) +
        η₁' x * h2ValueL (u t) x * h2DerivL (u t) x)
    simp only [Real.norm_eq_abs] at h0
    exact h0
  calc lam⁻¹ * |∫ x : ℝ, (η₁ x * (((1 + (b - 1) / 2) * (h2ValueL (u t) x) ^ 2) +
          ((1 - (b - 1) / 2) * (h2DerivL (u t) x) ^ 2)) +
        η₁' x * h2ValueL (u t) x * h2DerivL (u t) x)|
      ≤ lam⁻¹ * ∫ x : ℝ, |η₁ x * (((1 + (b - 1) / 2) * (h2ValueL (u t) x) ^ 2) +
          ((1 - (b - 1) / 2) * (h2DerivL (u t) x) ^ 2)) +
        η₁' x * h2ValueL (u t) x * h2DerivL (u t) x| :=
          mul_le_mul_of_nonneg_left hnorm_le (inv_pos.mpr hlam_pos).le
    _ ≤ lam⁻¹ * ∫ x : ℝ, (6 + |b - 1|) *
          (sechSqWeight (x / lam) * ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2)) :=
          mul_le_mul_of_nonneg_left (integral_mono hi_tot.abs hi_dom hpt_bd)
            (inv_pos.mpr hlam_pos).le
    _ = (6 + |b - 1|) * lam⁻¹ *
          ∫ x : ℝ, sechSqWeight (x / lam) * ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2) := by
          rw [integral_const_mul]; ring

/-- `Lemma \ref{e-bound}` (`preprint.tex` lines 660–707): for any global `H²(ℝ)` weak `b`-family
solution `u` with `0 ≤ᵐ m(0)` and `m(0) ∈ L¹(ℝ)`, there exist `T₀ ≥ 10` (`1 ≤ λ_{1/2}(t)` for
`t ≥ T₀`) and `E' : ℝ → ℝ` such that on `[T₀, ∞)`, `ℰ` has derivative `E' t` bounded by
`C_mom / (t log² t) + 6 M₀ (log t / t^{3/2}) +`
`(7 + |b - 1|) / λ_{1/2}(t) ∫ sech²(x / λ_{1/2}(t)) (u² + (u')²)`. -/
theorem abs_deriv_localMomentumVirialFun_le {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume) :
    let M₀ : ℝ := ∫ x : ℝ, h2Momentum (u 0) x
    let C_mom : ℝ := ∫ y : ℝ, y ^ 2 * sechSqWeight y
    ∃ T₀ : ℝ, 10 ≤ T₀ ∧ ∃ E' : ℝ → ℝ, ∀ t ∈ Ici T₀,
      HasDerivAt (localMomentumVirialFun u) (E' t) t ∧
      |E' t| ≤ C_mom * (t * (Real.log t) ^ 2)⁻¹ +
        (6 * M₀) * (Real.log t / t ^ (3 / 2 : ℝ)) +
        (7 + |b - 1|) * (scaleLambda (1 / 2) t)⁻¹ *
          ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
            ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2) := by
  intro M₀ C_mom
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    ((tendsto_scaleLambda_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop 1)
  let E' : ℝ → ℝ := fun t ↦
    let lam : ℝ := scaleLambda (1 / 2) t
    let lam' : ℝ := (t ^ ((1 / 2 : ℝ) - 1) / Real.log t) * ((1 / 2 : ℝ) - 1 / Real.log t)
    (-(lam' / lam)) * (∫ x : ℝ, (x / lam) * sechSqWeightDeriv (x / lam) * h2Momentum (u t) x) +
      lam⁻¹ * ∫ x : ℝ, sechSqWeightDeriv (x / lam) *
        (h2ValueL (u t) x * h2Momentum (u t) x +
          ((b - 1) / 2) * ((h2ValueL (u t) x) ^ 2 - (h2DerivL (u t) x) ^ 2))
  refine ⟨max 10 T₁, le_max_left 10 T₁, E', fun t ht ↦ ?_⟩
  have ht10 : 10 ≤ t := (le_max_left 10 T₁).trans (mem_Ici.mp ht)
  have ht1 : 1 < t := by linarith
  have hlam1 : 1 ≤ scaleLambda (1 / 2) t := hT₁ t ((le_max_right 10 T₁).trans (mem_Ici.mp ht))
  have hlam_pos : 0 < scaleLambda (1 / 2) t := scaleLambda_pos (1 / 2) ht1
  refine ⟨hasDerivAt_localMomentumVirialFun hu hw hm0_nn hm0_int ht1, ?_⟩
  have h1 := localVirial_term1_bound hu hw hm0_nn hm0_int ht10
  have h2 := localVirial_term2_bound (b := b) (u := u) ht1 hlam1
  have hsc_cont : Continuous (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 / 2) t)) :=
    continuous_sechSqWeight.comp (continuous_id.div_const _)
  have hi_u2 : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 / 2) t) *
      (h2ValueL (u t) x) ^ 2) volume :=
    (integrable_lp_two_sq (h2ValueL (u t))).bdd_mul hsc_cont.aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
  have hi_h1 : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 / 2) t) *
      ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2)) volume :=
    ((integrable_lp_two_sq (h2ValueL (u t))).add (integrable_lp_two_sq (h2DerivL (u t)))).bdd_mul
      hsc_cont.aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
  have hle_i : ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * (h2ValueL (u t) x) ^ 2 ≤
      ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
        ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2) :=
    integral_mono hi_u2 hi_h1 fun x ↦
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sechSqWeight_pos _).le
  have hle_scaled : (scaleLambda (1 / 2) t)⁻¹ *
        (∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * (h2ValueL (u t) x) ^ 2) ≤
      (scaleLambda (1 / 2) t)⁻¹ *
        (∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
          ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2)) :=
    mul_le_mul_of_nonneg_left hle_i (inv_nonneg.mpr hlam_pos.le)
  dsimp only [E']
  dsimp only at h1 h2
  exact (abs_add_le _ _).trans (by linarith [h1, h2, hle_scaled])

end Papers.arxiv_2408_07043
