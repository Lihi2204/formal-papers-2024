module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lazag, "The 2D Toda lattice
   hierarchy for multiplicative statistics of Schur measures", arXiv:2403.18141 (v3),
   https://arxiv.org/abs/2403.18141. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2403_18141.TodaHierarchy

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.Laurent.Basic
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Double Contour Integral, Uniform Kernel Decay, and Analyticity of $\tau_n$

This module formalizes **Remark 3.2** (`rem:tauanalytic`,
`2D_Toda_mult._schur._main_1_.tex:386--392`) of Pierre Lazag's *The 2D Toda lattice hierarchy for
multiplicative statistics of Schur measures* (`arXiv:2403.18141v3`).

## Main results

* `Papers.«arxiv-2403.18141».kernelCoeff_posIndicator_eq_double_circleIntegral`: double
  circle-integral representation of $K_{t,t'}(x, y)$ over $C(0, 1) \times C(0, 1 + \varepsilon)$.
* `Papers.«arxiv-2403.18141».exists_uniform_expDecay_kernelCoeff_update_left` and
  `Papers.«arxiv-2403.18141».exists_uniform_expDecay_kernelCoeff_update_right`: uniform
  exponential off-diagonal and positive-diagonal decay and negative-diagonal boundedness of
  $K_{t,t'}(x, y)$ when a single parameter $t_k$ or $t'_k$ varies over a compact set $S \subset
  \mathbb{C}$.
* `Papers.«arxiv-2403.18141».analyticOnNhd_tauFn_update_left` and
  `Papers.«arxiv-2403.18141».analyticOnNhd_tauFn_update_right`: entire complex analyticity of
  $w \mapsto \tau_n(t[k \mapsto w], t'; \sigma)$ and
  $w \mapsto \tau_n(t, t'[k \mapsto w]; \sigma)$ on `Set.univ`.
-/

public section

namespace Papers.arxiv_2403_18141

open Complex Filter Finset MeasureTheory Metric Set Topology
open scoped Real

/-! ### 0. Analytic parameter helpers and Laurent coefficient extraction -/

private lemma halfInt_addToInt_apply (x y : HalfInt) : x.addToInt y = x.toInt + y.toInt + 1 := by
  have h := HalfInt.addToInt_neg_left (-x) y
  rw [HalfInt.neg_neg, HalfInt.neg_toInt] at h
  linarith

private def halfIntEquivNatSum : ℕ ⊕ ℕ ≃ HalfInt where
  toFun
    | .inl n => ⟨(n : ℤ)⟩
    | .inr n => ⟨-(n : ℤ) - 1⟩
  invFun k := if 0 ≤ k.toInt then .inl k.toInt.toNat else .inr (-k.toInt - 1).toNat
  left_inv s := by
    cases s with
    | inl n =>
      dsimp only
      split_ifs with h
      · exact congrArg Sum.inl (by omega)
      · exact absurd (Int.natCast_nonneg n) h
    | inr n =>
      dsimp only
      split_ifs with h
      · exfalso; omega
      · exact congrArg Sum.inr (by omega)
  right_inv k := by
    dsimp only
    split_ifs with hk
    · exact HalfInt.ext (by dsimp only; omega)
    · exact HalfInt.ext (by dsimp only; omega)

private lemma hasAnalyticRadius_update {t : ParamSeq} {R : ℝ} (ht : HasAnalyticRadius t R)
    (k : ℕ+) (a : ℂ) : HasAnalyticRadius (Function.update t k a) R := by
  have hR0 : 0 ≤ R := by linarith [ht.1]
  have hfin : Summable (fun n : ℕ+ ↦ if n = k then ‖a‖ * R ^ (k : ℕ) else 0) :=
    summable_of_ne_finset_zero (s := {k}) fun n hn ↦ by
      rw [Finset.mem_singleton] at hn
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hn
  refine ⟨ht.1, (ht.2.add hfin).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR0 _)) fun n ↦ ?_⟩
  by_cases hnk : n = k
  · subst hnk
    simp only [Function.update_self, ↓reduceIte]
    linarith [mul_nonneg (norm_nonneg (t n)) (pow_nonneg hR0 (n : ℕ))]
  · simp only [Function.update_of_ne hnk, hnk, ↓reduceIte, add_zero, le_rfl]

private lemma hasAnalyticRadius_scaleParam {t : ParamSeq} {R r : ℝ} (ht : HasAnalyticRadius t R)
    (hr1 : 1 < r) (hrR : r < R) : HasAnalyticRadius (scaleParam (r : ℂ) t) (R / r) := by
  have hr_pos : 0 < r := by linarith
  rw [hasAnalyticRadius_def] at ht ⊢
  refine ⟨(one_lt_div hr_pos).mpr hrR, ht.2.congr fun n ↦ ?_⟩
  rw [scaleParam_apply, norm_mul, norm_pow, Complex.norm_of_nonneg hr_pos.le,
    mul_right_comm (r ^ (n : ℕ)), ← mul_pow, mul_div_cancel₀ _ hr_pos.ne', mul_comm]

private lemma norm_gammaFn_le {t : ParamSeq} {R : ℝ} (ht : HasAnalyticRadius t R)
    {z : ℂ} (hz : ‖z‖ < R) :
    ‖gammaFn z t‖ ≤ Real.exp (∑' n : ℕ+, ‖t n‖ * ‖z‖ ^ (n : ℕ)) := by
  have hsum : Summable (fun n : ℕ+ ↦ ‖t n‖ * ‖z‖ ^ (n : ℕ)) :=
    ht.2.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le _) (norm_nonneg _)
  have hnorm_sum : Summable (fun n : ℕ+ ↦ ‖t n * z ^ (n : ℕ)‖) :=
    hsum.congr fun n ↦ by rw [norm_mul, norm_pow]
  rw [gammaFn_def, Complex.norm_exp, Real.exp_le_exp]
  calc (∑' n : ℕ+, t n * z ^ (n : ℕ)).re
      ≤ ‖∑' n : ℕ+, t n * z ^ (n : ℕ)‖ := Complex.re_le_norm _
    _ ≤ ∑' n : ℕ+, ‖t n * z ^ (n : ℕ)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' n : ℕ+, ‖t n‖ * ‖z‖ ^ (n : ℕ) := tsum_congr fun n ↦ by rw [norm_mul, norm_pow]

private lemma norm_jFn_le {t t' : ParamSeq} {R₁ R₂ : ℝ} (ht : HasAnalyticRadius t R₁)
    (ht' : HasAnalyticRadius t' R₂) {z : ℂ} (hz1 : ‖z‖ < R₁) (hz2 : R₂⁻¹ < ‖z‖) :
    ‖jFn z t t'‖ ≤ Real.exp (∑' n : ℕ+, ‖t n‖ * ‖z‖ ^ (n : ℕ)) *
      Real.exp (∑' n : ℕ+, ‖t' n‖ * ‖z⁻¹‖ ^ (n : ℕ)) := by
  have hR₂_pos : 0 < R₂ := by linarith [ht'.1]
  have hz_pos : 0 < ‖z‖ := lt_trans (inv_pos.mpr hR₂_pos) hz2
  have hz_inv : ‖z⁻¹‖ < R₂ := by
    rw [norm_inv]
    exact (inv_lt_comm₀ hR₂_pos hz_pos).mp hz2
  rw [jFn_eq_mul_neg, norm_mul]
  refine mul_le_mul (norm_gammaFn_le ht hz1) ?_ (norm_nonneg _) (Real.exp_pos _).le
  simpa using norm_gammaFn_le (hasAnalyticRadius_neg ht') hz_inv

private lemma continuousOn_gammaFn {t : ParamSeq} {R r : ℝ} (ht : HasAnalyticRadius t R)
    (hr0 : 0 ≤ r) (hrR : r < R) :
    ContinuousOn (fun z : ℂ ↦ gammaFn z t) (closedBall 0 r) := by
  have hsum : Summable (fun n : ℕ+ ↦ ‖t n‖ * r ^ (n : ℕ)) :=
    ht.2.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrR.le _) (norm_nonneg _)
  have htu : TendstoUniformlyOn (fun (s : Finset ℕ+) (z : ℂ) ↦ ∑ n ∈ s, t n * z ^ (n : ℕ))
      (fun z ↦ ∑' n : ℕ+, t n * z ^ (n : ℕ)) atTop (closedBall 0 r) := by
    refine tendstoUniformlyOn_tsum hsum fun n z hz ↦ ?_
    rw [mem_closedBall, dist_zero_right] at hz
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (norm_nonneg _)
  have hcont : ContinuousOn (fun z : ℂ ↦ ∑' n : ℕ+, t n * z ^ (n : ℕ)) (closedBall 0 r) :=
    htu.continuousOn (Eventually.of_forall fun s ↦
      Continuous.continuousOn (by fun_prop)).frequently
  rw [show (fun z : ℂ ↦ gammaFn z t) = fun z : ℂ ↦ Complex.exp (∑' n : ℕ+, t n * z ^ (n : ℕ))
    from funext fun z ↦ gammaFn_def z t]
  exact Complex.continuous_exp.comp_continuousOn hcont

private lemma continuousOn_jFn_sphere {t t' : ParamSeq} {R₁ R₂ r : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hr_lo : R₂⁻¹ < r) (hr_hi : r < R₁) :
    ContinuousOn (fun z : ℂ ↦ jFn z t t') (sphere 0 r) := by
  have hR₂_pos : 0 < R₂ := by linarith [ht'.1]
  have hr_pos : 0 < r := lt_trans (inv_pos.mpr hR₂_pos) hr_lo
  have hrinv_lt : r⁻¹ < R₂ := (inv_lt_comm₀ hR₂_pos hr_pos).mp hr_lo
  have h1 : ContinuousOn (fun z : ℂ ↦ gammaFn z t) (sphere 0 r) :=
    (continuousOn_gammaFn ht hr_pos.le hr_hi).mono sphere_subset_closedBall
  have hinv : ContinuousOn (fun z : ℂ ↦ z⁻¹) (sphere 0 r) :=
    continuousOn_inv₀.mono fun z hz ↦ by
      rw [mem_sphere, dist_zero_right] at hz
      exact norm_ne_zero_iff.mp (hz ▸ hr_pos.ne')
  have h2 : ContinuousOn (fun z : ℂ ↦ gammaFn z⁻¹ (-t')) (sphere 0 r) :=
    (continuousOn_gammaFn (hasAnalyticRadius_neg ht') (inv_nonneg.mpr hr_pos.le) hrinv_lt).comp
      hinv fun z hz ↦ by
        rw [mem_sphere, dist_zero_right] at hz
        rw [mem_closedBall, dist_zero_right, norm_inv, hz]
  rw [show (fun z : ℂ ↦ jFn z t t') = fun z : ℂ ↦ gammaFn z t * gammaFn z⁻¹ (-t')
    from funext fun z ↦ jFn_eq_mul_neg z t t']
  exact h1.mul h2

private lemma norm_jCoeff_natCast_le {t t' : ParamSeq} {R₁ R₂ ρ₁ ρ₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hρ₁1 : 1 < ρ₁) (hρ₁R₁ : ρ₁ < R₁) (hρ₂1 : 1 < ρ₂) (hρ₂R₂ : ρ₂ < R₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖jCoeff (m : ℤ) t t'‖ ≤ C * ρ₁ ^ (-(m : ℤ)) := by
  obtain ⟨C₁, _, hbd₁⟩ := norm_gammaCoeff_le ht hρ₁1 hρ₁R₁
  obtain ⟨C₂, _, hbd₂⟩ := norm_gammaCoeff_le (hasAnalyticRadius_neg ht') hρ₂1 hρ₂R₂
  have hρ₁0 : 0 < ρ₁ := by linarith
  have hρ₂0 : 0 < ρ₂ := by linarith
  have hq0 : 0 ≤ (ρ₁ * ρ₂)⁻¹ := inv_nonneg.mpr (by positivity)
  have hq1 : (ρ₁ * ρ₂)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hgeom : Summable (fun s : ℕ ↦ ((ρ₁ * ρ₂)⁻¹) ^ s) :=
    summable_geometric_of_lt_one hq0 hq1
  set S : ℝ := ∑' s : ℕ, ((ρ₁ * ρ₂)⁻¹) ^ s
  refine ⟨C₁ * C₂ * S, by positivity, fun m ↦ ?_⟩
  rw [jCoeff_def]
  have hterm (s : ℕ) :
      ‖if 0 ≤ (m : ℤ) + (s : ℤ) then
          gammaCoeff ((m : ℤ) + (s : ℤ)).toNat t * gammaCoeff s (-t') else 0‖ ≤
        (C₁ * C₂ * ρ₁ ^ (-(m : ℤ))) * ((ρ₁ * ρ₂)⁻¹) ^ s := by
    have hms : 0 ≤ (m : ℤ) + (s : ℤ) := by positivity
    rw [ite_eq_left hms, norm_mul, show ((m : ℤ) + (s : ℤ)).toNat = m + s by omega]
    have hpow : ρ₁ ^ (-((m + s : ℕ) : ℤ)) * ρ₂ ^ (-(s : ℤ)) =
        ρ₁ ^ (-(m : ℤ)) * ((ρ₁ * ρ₂)⁻¹) ^ s := by
      rw [Nat.cast_add, neg_add, zpow_add₀ hρ₁0.ne']
      simp_rw [zpow_neg, zpow_natCast]
      rw [mul_assoc, ← mul_inv, ← mul_pow]
      simp_rw [← inv_pow]
    calc ‖gammaCoeff (m + s) t‖ * ‖gammaCoeff s (-t')‖
        ≤ (C₁ * ρ₁ ^ (-((m + s : ℕ) : ℤ))) * (C₂ * ρ₂ ^ (-(s : ℤ))) :=
          mul_le_mul (hbd₁ (m + s)) (hbd₂ s) (norm_nonneg _) (by positivity)
      _ = (C₁ * C₂) * (ρ₁ ^ (-((m + s : ℕ) : ℤ)) * ρ₂ ^ (-(s : ℤ))) := by ring
      _ = (C₁ * C₂ * ρ₁ ^ (-(m : ℤ))) * ((ρ₁ * ρ₂)⁻¹) ^ s := by rw [hpow]; ring
  calc ‖∑' s : ℕ, if 0 ≤ (m : ℤ) + (s : ℤ) then
          gammaCoeff ((m : ℤ) + (s : ℤ)).toNat t * gammaCoeff s (-t') else 0‖
      ≤ ∑' s : ℕ, ‖if 0 ≤ (m : ℤ) + (s : ℤ) then
          gammaCoeff ((m : ℤ) + (s : ℤ)).toNat t * gammaCoeff s (-t') else 0‖ :=
        norm_tsum_le_tsum_norm ((hgeom.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
    _ ≤ ∑' s : ℕ, (C₁ * C₂ * ρ₁ ^ (-(m : ℤ))) * ((ρ₁ * ρ₂)⁻¹) ^ s :=
        ((hgeom.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm
          (hgeom.mul_left _)
    _ = (C₁ * C₂ * S) * ρ₁ ^ (-(m : ℤ)) := by rw [tsum_mul_left]; ring

private lemma summable_norm_jCoeff_zpow {t t' : ParamSeq} {R₁ R₂ r : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hr_lo : R₂⁻¹ < r) (hr_hi : r < R₁) :
    Summable (fun m : ℤ ↦ ‖jCoeff m t t'‖ * r ^ m) := by
  have hR₂_pos : 0 < R₂ := by linarith [ht'.1]
  have hr_pos : 0 < r := lt_trans (inv_pos.mpr hR₂_pos) hr_lo
  have hrinv_lt : r⁻¹ < R₂ := (inv_lt_comm₀ hR₂_pos hr_pos).mp hr_lo
  obtain ⟨ρ₁, hρ₁_gt, hρ₁R₁⟩ := exists_between (max_lt ht.1 hr_hi)
  obtain ⟨ρ₂, hρ₂_gt, hρ₂R₂⟩ := exists_between (max_lt ht'.1 hrinv_lt)
  have hρ₁1 : 1 < ρ₁ := lt_of_le_of_lt (le_max_left _ _) hρ₁_gt
  have hrρ₁ : r < ρ₁ := lt_of_le_of_lt (le_max_right _ _) hρ₁_gt
  have hρ₂1 : 1 < ρ₂ := lt_of_le_of_lt (le_max_left _ _) hρ₂_gt
  have hrinvρ₂ : r⁻¹ < ρ₂ := lt_of_le_of_lt (le_max_right _ _) hρ₂_gt
  have hρ₁0 : 0 < ρ₁ := by linarith
  have hρ₂0 : 0 < ρ₂ := by linarith
  obtain ⟨C₁, _, hbd₁⟩ := norm_jCoeff_natCast_le ht ht' hρ₁1 hρ₁R₁ hρ₂1 hρ₂R₂
  obtain ⟨C₂, _, hbd₂⟩ := norm_jCoeff_natCast_le (hasAnalyticRadius_neg ht')
    (hasAnalyticRadius_neg ht) hρ₂1 hρ₂R₂ hρ₁1 hρ₁R₁
  have hpos : Summable (fun m : ℕ ↦ ‖jCoeff (m : ℤ) t t'‖ * r ^ (m : ℤ)) := by
    have hq0 : 0 ≤ r / ρ₁ := div_nonneg hr_pos.le hρ₁0.le
    have hq1 : r / ρ₁ < 1 := (div_lt_one hρ₁0).mpr hrρ₁
    refine ((summable_geometric_of_lt_one hq0 hq1).mul_left C₁).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ ?_
    have hpow : ρ₁ ^ (-(m : ℤ)) * r ^ (m : ℤ) = (r / ρ₁) ^ m := by
      rw [zpow_neg, zpow_natCast, zpow_natCast, inv_mul_eq_div, div_pow]
    calc ‖jCoeff (m : ℤ) t t'‖ * r ^ (m : ℤ)
        ≤ (C₁ * ρ₁ ^ (-(m : ℤ))) * r ^ (m : ℤ) :=
          mul_le_mul_of_nonneg_right (hbd₁ m) (zpow_nonneg hr_pos.le _)
      _ = C₁ * (r / ρ₁) ^ m := by rw [mul_assoc, hpow]
  have hneg : Summable (fun m : ℕ ↦ ‖jCoeff (-(m : ℤ)) t t'‖ * r ^ (-(m : ℤ))) := by
    have hq0 : 0 ≤ (ρ₂ * r)⁻¹ := inv_nonneg.mpr (by positivity)
    have hq1 : (ρ₂ * r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by
      calc (1 : ℝ) = r⁻¹ * r := (inv_mul_cancel₀ hr_pos.ne').symm
        _ < ρ₂ * r := mul_lt_mul_of_pos_right hrinvρ₂ hr_pos)
    refine ((summable_geometric_of_lt_one hq0 hq1).mul_left C₂).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ ?_
    have hsym : jCoeff (-(m : ℤ)) t t' = jCoeff (m : ℤ) (-t') (-t) := by
      simpa only [neg_neg] using jCoeff_neg_neg_neg (m : ℤ) (-t) (-t')
    have hpow : ρ₂ ^ (-(m : ℤ)) * r ^ (-(m : ℤ)) = ((ρ₂ * r)⁻¹) ^ m := by
      simp_rw [zpow_neg, zpow_natCast]
      rw [← mul_inv, ← mul_pow, ← inv_pow]
    calc ‖jCoeff (-(m : ℤ)) t t'‖ * r ^ (-(m : ℤ))
        = ‖jCoeff (m : ℤ) (-t') (-t)‖ * r ^ (-(m : ℤ)) := by rw [hsym]
      _ ≤ (C₂ * ρ₂ ^ (-(m : ℤ))) * r ^ (-(m : ℤ)) :=
          mul_le_mul_of_nonneg_right (hbd₂ m) (zpow_nonneg hr_pos.le _)
      _ = C₂ * ((ρ₂ * r)⁻¹) ^ m := by rw [mul_assoc, hpow]
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩

private lemma summable_norm_jCoeff {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) :
    Summable (fun m : ℤ ↦ ‖jCoeff m t t'‖) := by
  have h1_lo : R₂⁻¹ < (1 : ℝ) := inv_lt_one_of_one_lt₀ ht'.1
  simpa only [one_zpow, mul_one] using summable_norm_jCoeff_zpow ht ht' h1_lo ht.1

private lemma circleLaurentCoeff_jFn_eq {t t' : ParamSeq} {R₁ R₂ r : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hr_lo : R₂⁻¹ < r) (hr_hi : r < R₁) (m : ℤ) :
    TauCeti.circleLaurentCoeff (fun z ↦ jFn z t t') 0 r m = jCoeff m t t' := by
  have hr_pos : 0 < r := lt_trans (inv_pos.mpr (by linarith [ht'.1])) hr_lo
  refine TauCeti.circleLaurentCoeff_eq_of_hasSum_sphere hr_pos (fun z hz ↦ ?_)
    (summable_norm_jCoeff_zpow ht ht' hr_lo hr_hi) m
  rw [mem_sphere, dist_zero_right] at hz
  refine (hasSum_jCoeff ht ht' (hz ▸ hr_hi) (hz ▸ hr_lo)).congr_fun fun k ↦ ?_
  rw [sub_zero, smul_eq_mul, mul_comm]

private lemma circleLaurentCoeff_jFn_inv_eq {t t' : ParamSeq} {R₁ R₂ r : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hr_lo : R₂⁻¹ < r) (hr_hi : r < R₁) (m : ℤ) :
    TauCeti.circleLaurentCoeff (fun z ↦ (jFn z t t')⁻¹) 0 r m = jCoeff m (-t) (-t') := by
  simpa only [jFn_neg_neg] using
    circleLaurentCoeff_jFn_eq (hasAnalyticRadius_neg ht) (hasAnalyticRadius_neg ht') hr_lo hr_hi m

private lemma kernelCoeff_posIndicator_eq_tsum_nat (t t' : ParamSeq) {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (x y : HalfInt) :
    kernelCoeff t t' (fun k ↦ (HalfInt.posIndicator k : ℂ)) x y =
      ∑' n : ℕ, jCoeff (x.addToInt ⟨n⟩) t t' * jCoeff (-y.addToInt ⟨n⟩) (-t) (-t') := by
  rw [kernelCoeff_def]
  have hs_x : Summable (fun k : HalfInt ↦ ‖jCoeff (x.addToInt k) t t'‖) := by
    refine (summable_norm_jCoeff ht ht').comp_injective fun k₁ k₂ h ↦ ?_
    change x.addToInt k₁ = x.addToInt k₂ at h
    rw [halfInt_addToInt_apply, halfInt_addToInt_apply] at h
    exact HalfInt.ext (by omega)
  have hs_y : ∀ k : HalfInt, ‖jCoeff (-y.addToInt k) (-t) (-t')‖ ≤
      ∑' m : ℤ, ‖jCoeff m (-t) (-t')‖ := fun k ↦
    (summable_norm_jCoeff (hasAnalyticRadius_neg ht) (hasAnalyticRadius_neg ht')).le_tsum
      (-y.addToInt k) fun _ _ ↦ norm_nonneg _
  have hs_full : Summable (fun k : HalfInt ↦
      (HalfInt.posIndicator k : ℂ) * jCoeff (x.addToInt k) t t' *
        jCoeff (-y.addToInt k) (-t) (-t')) := by
    refine .of_norm ((hs_x.mul_right (∑' m : ℤ, ‖jCoeff m (-t) (-t')‖)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (HalfInt.posIndicator_mem_Icc k).1]
    calc HalfInt.posIndicator k * ‖jCoeff (x.addToInt k) t t'‖ *
            ‖jCoeff (-y.addToInt k) (-t) (-t')‖
        ≤ 1 * ‖jCoeff (x.addToInt k) t t'‖ * (∑' m : ℤ, ‖jCoeff m (-t) (-t')‖) := by
          gcongr
          · exact (HalfInt.posIndicator_mem_Icc k).2
          · exact hs_y k
      _ = ‖jCoeff (x.addToInt k) t t'‖ * ∑' m : ℤ, ‖jCoeff m (-t) (-t')‖ := by ring
  obtain ⟨hs_pos, hs_neg⟩ := (HalfInt.summable_iff_nat _).mp hs_full
  rw [← halfIntEquivNatSum.tsum_eq]
  have hsum : HasSum (Sum.elim
      (fun n : ℕ ↦ (HalfInt.posIndicator ⟨n⟩ : ℂ) * jCoeff (x.addToInt ⟨n⟩) t t' *
        jCoeff (-y.addToInt ⟨n⟩) (-t) (-t'))
      (fun n : ℕ ↦ (HalfInt.posIndicator ⟨-(n : ℤ) - 1⟩ : ℂ) *
        jCoeff (x.addToInt ⟨-(n : ℤ) - 1⟩) t t' *
        jCoeff (-y.addToInt ⟨-(n : ℤ) - 1⟩) (-t) (-t')))
      ((∑' n : ℕ, (HalfInt.posIndicator ⟨n⟩ : ℂ) * jCoeff (x.addToInt ⟨n⟩) t t' *
        jCoeff (-y.addToInt ⟨n⟩) (-t) (-t')) +
      (∑' n : ℕ, (HalfInt.posIndicator ⟨-(n : ℤ) - 1⟩ : ℂ) *
        jCoeff (x.addToInt ⟨-(n : ℤ) - 1⟩) t t' *
        jCoeff (-y.addToInt ⟨-(n : ℤ) - 1⟩) (-t) (-t'))) :=
    hs_pos.hasSum.sum hs_neg.hasSum
  have hcomp :
      (fun s : ℕ ⊕ ℕ ↦ (HalfInt.posIndicator (halfIntEquivNatSum s) : ℂ) *
        jCoeff (x.addToInt (halfIntEquivNatSum s)) t t' *
        jCoeff (-y.addToInt (halfIntEquivNatSum s)) (-t) (-t')) =
      Sum.elim
        (fun n : ℕ ↦ (HalfInt.posIndicator ⟨n⟩ : ℂ) * jCoeff (x.addToInt ⟨n⟩) t t' *
          jCoeff (-y.addToInt ⟨n⟩) (-t) (-t'))
        (fun n : ℕ ↦ (HalfInt.posIndicator ⟨-(n : ℤ) - 1⟩ : ℂ) *
          jCoeff (x.addToInt ⟨-(n : ℤ) - 1⟩) t t' *
          jCoeff (-y.addToInt ⟨-(n : ℤ) - 1⟩) (-t) (-t')) := by
    ext s
    cases s with
    | inl _ => rfl
    | inr _ => rfl
  rw [hcomp, hsum.tsum_eq]
  have hneg_zero : (∑' n : ℕ, (HalfInt.posIndicator ⟨-(n : ℤ) - 1⟩ : ℂ) *
      jCoeff (x.addToInt ⟨-(n : ℤ) - 1⟩) t t' *
      jCoeff (-y.addToInt ⟨-(n : ℤ) - 1⟩) (-t) (-t')) = 0 := by
    have hfun : ∀ n : ℕ, (HalfInt.posIndicator ⟨-(n : ℤ) - 1⟩ : ℂ) *
        jCoeff (x.addToInt ⟨-(n : ℤ) - 1⟩) t t' *
        jCoeff (-y.addToInt ⟨-(n : ℤ) - 1⟩) (-t) (-t') = 0 := fun n ↦ by
      rw [HalfInt.posIndicator_apply, ite_eq_right_iff.mpr (by dsimp only; omega),
        Complex.ofReal_zero, zero_mul, zero_mul]
    simp only [hfun, tsum_zero]
  rw [hneg_zero, add_zero]
  refine tsum_congr fun n ↦ ?_
  rw [HalfInt.posIndicator_apply, ite_eq_left (Int.natCast_nonneg n), Complex.ofReal_one, one_mul]

/-! ### 1. Double circle-integral representation (`rem:tauanalytic`) -/

/-- Double contour-integral representation of the correlation kernel
$K_{t,t',\mathbf{1}_{\mathbb{Z}'_{>0}}}(x, y)$ over $C(0, 1) \times C(0, 1 + \varepsilon)$ for
$0 < \varepsilon$ with $1 + \varepsilon < R_1$. -/
theorem kernelCoeff_posIndicator_eq_double_circleIntegral
    {t t' : ParamSeq} {R₁ R₂ : ℝ} (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    {ε : ℝ} (hε0 : 0 < ε) (hεR : 1 + ε < R₁) (x y : HalfInt) :
    kernelCoeff t t' (fun k ↦ (HalfInt.posIndicator k : ℂ)) x y =
      (2 * π * I : ℂ)⁻¹ * ∮ w in C(0, 1),
        (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, 1 + ε),
          (jFn z t t' / jFn w t t') *
            ((z - w) * z ^ (x.toInt + 1) * w ^ (-y.toInt))⁻¹ := by
  have h1_lo : R₂⁻¹ < (1 : ℝ) := inv_lt_one_of_one_lt₀ ht'.1
  have hε_pos : 0 < 1 + ε := by linarith
  have hε_lo : R₂⁻¹ < 1 + ε := h1_lo.trans (by linarith)
  have hj_cont_z : ContinuousOn (fun z : ℂ ↦ jFn z t t') (sphere 0 (1 + ε)) :=
    continuousOn_jFn_sphere ht ht' hε_lo hεR
  have hj_cont_w : ContinuousOn (fun w : ℂ ↦ (jFn w t t')⁻¹) (sphere 0 1) :=
    (continuousOn_jFn_sphere (hasAnalyticRadius_neg ht) (hasAnalyticRadius_neg ht')
      h1_lo ht.1).congr fun w _ ↦ (jFn_neg_neg w t t').symm
  let Mz : ℝ := Real.exp (∑' m : ℕ+, ‖t m‖ * (1 + ε) ^ (m : ℕ)) *
      Real.exp (∑' m : ℕ+, ‖t' m‖ * (1 + ε)⁻¹ ^ (m : ℕ))
  let Mw : ℝ := Real.exp (∑' m : ℕ+, ‖t m‖ * (1 : ℝ) ^ (m : ℕ)) *
      Real.exp (∑' m : ℕ+, ‖t' m‖ * (1 : ℝ) ^ (m : ℕ))
  have hMz_nn : 0 ≤ Mz := by positivity
  have hMw_nn : 0 ≤ Mw := by positivity
  have hMz_bd : ∀ z ∈ sphere (0 : ℂ) (1 + ε), ‖jFn z t t'‖ ≤ Mz := fun z hz ↦ by
    rw [mem_sphere, dist_zero_right] at hz
    have h := norm_jFn_le ht ht' (hz ▸ hεR) (hz ▸ hε_lo)
    simpa only [Mz, hz, norm_inv] using h
  have hMw_bd : ∀ w ∈ sphere (0 : ℂ) 1, ‖(jFn w t t')⁻¹‖ ≤ Mw := fun w hw ↦ by
    rw [← jFn_neg_neg]
    rw [mem_sphere, dist_zero_right] at hw
    have h := norm_jFn_le (hasAnalyticRadius_neg ht) (hasAnalyticRadius_neg ht')
      (hw ▸ ht.1) (hw ▸ h1_lo)
    simpa only [Mw, hw, inv_one, norm_inv, Pi.neg_apply, norm_neg] using h
  let G : ℕ → ℂ → ℂ := fun n w ↦
    w ^ (y.toInt + (n : ℤ)) * (jFn w t t')⁻¹ * jCoeff (x.addToInt ⟨n⟩) t t'
  have hterm_eq (n : ℕ) :
      jCoeff (x.addToInt ⟨n⟩) t t' * jCoeff (-y.addToInt ⟨n⟩) (-t) (-t') =
        (2 * π * I : ℂ)⁻¹ * ∮ w in C(0, 1), G n w := by
    have hw_coeff := circleLaurentCoeff_jFn_inv_eq ht ht' h1_lo ht.1 (-y.addToInt ⟨n⟩)
    rw [TauCeti.circleLaurentCoeff_def, smul_eq_mul] at hw_coeff
    have hexp : -(-y.addToInt ⟨n⟩) - 1 = y.toInt + (n : ℤ) := by
      rw [halfInt_addToInt_apply]; dsimp only; omega
    rw [← hw_coeff, mul_comm (jCoeff (x.addToInt ⟨n⟩) t t'), mul_assoc,
      mul_comm _ (jCoeff (x.addToInt ⟨n⟩) t t')]
    congr 1
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr zero_le_one fun w _ ↦ ?_
    simp only [G, sub_zero, smul_eq_mul, hexp]
    ring
  have hinner_sum {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
      HasSum (fun n : ℕ ↦ G n w)
        ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, 1 + ε),
          (jFn z t t' / jFn w t t') * ((z - w) * z ^ (x.toInt + 1) * w ^ (-y.toInt))⁻¹) := by
    rw [mem_sphere, dist_zero_right] at hw
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
    let F : ℕ → ℂ → ℂ := fun n z ↦
      (jFn z t t' / jFn w t t') * (w ^ y.toInt * z ^ (-(x.toInt + 2))) * (w / z) ^ n
    have hG_eq (n : ℕ) : G n w = (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, 1 + ε), F n z := by
      have hz_coeff := circleLaurentCoeff_jFn_eq ht ht' hε_lo hεR (x.addToInt ⟨n⟩)
      rw [TauCeti.circleLaurentCoeff_def, smul_eq_mul] at hz_coeff
      rw [show G n w = jCoeff (x.addToInt ⟨n⟩) t t' *
          (w ^ (y.toInt + (n : ℤ)) * (jFn w t t')⁻¹) by dsimp only [G]; ring,
        ← hz_coeff, mul_assoc, mul_comm _ (w ^ (y.toInt + (n : ℤ)) * (jFn w t t')⁻¹),
        ← circleIntegral.integral_const_mul]
      congr 1
      refine circleIntegral.integral_congr hε_pos.le fun z hz ↦ ?_
      rw [mem_sphere, dist_zero_right] at hz
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ hε_pos.ne')
      have hexp : -(x.addToInt ⟨n⟩) - 1 = -(x.toInt + 2) + -(n : ℤ) := by
        rw [halfInt_addToInt_apply]; dsimp only; omega
      simp only [F, sub_zero, smul_eq_mul, hexp, zpow_add₀ hz_ne, zpow_add₀ hw_ne, zpow_neg,
        zpow_natCast, div_eq_mul_inv, mul_pow, inv_pow]
      ring
    simp_rw [hG_eq]
    refine HasSum.mul_left _ ?_
    have hq0 : 0 ≤ (1 + ε)⁻¹ := inv_nonneg.mpr hε_pos.le
    have hq1 : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    let C₀ : ℝ := (1 + ε) * (Mz * ‖(jFn w t t')⁻¹‖ * (1 + ε) ^ (-(x.toInt + 2)))
    have hC₀_nn : 0 ≤ C₀ := by positivity
    have hgeom : Summable (fun n : ℕ ↦ C₀ * ((1 + ε)⁻¹) ^ n) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left C₀
    have h_meas (n : ℕ) : AEStronglyMeasurable
        (fun θ : ℝ ↦ deriv (circleMap 0 (1 + ε)) θ • F n (circleMap 0 (1 + ε) θ))
        (volume.restrict (Set.uIoc 0 (2 * π))) := by
      have hc1 : Continuous (fun θ : ℝ ↦ deriv (circleMap 0 (1 + ε)) θ) := by
        simp_rw [deriv_circleMap]; fun_prop
      have hc2 : Continuous (fun θ : ℝ ↦ jFn (circleMap 0 (1 + ε) θ) t t') :=
        hj_cont_z.comp_continuous (continuous_circleMap 0 (1 + ε))
          fun θ ↦ circleMap_mem_sphere 0 hε_pos.le θ
      have hc3 : ∀ θ : ℝ, circleMap 0 (1 + ε) θ ≠ 0 :=
        fun θ ↦ circleMap_ne_center hε_pos.ne'
      have hc_zpow : Continuous (fun θ : ℝ ↦ (circleMap 0 (1 + ε) θ) ^ (-(x.toInt + 2))) :=
        (continuous_circleMap 0 (1 + ε)).zpow₀ _ fun θ ↦ Or.inl (hc3 θ)
      have hc_div : Continuous (fun θ : ℝ ↦ (w / circleMap 0 (1 + ε) θ) ^ n) :=
        (continuous_const.div (continuous_circleMap 0 (1 + ε)) hc3).pow n
      exact (hc1.smul (((hc2.div_const _).mul (continuous_const.mul hc_zpow)).mul hc_div))
        |>.aestronglyMeasurable
    have h_bd (n : ℕ) : ∀ᵐ θ : ℝ ∂volume, θ ∈ Set.uIoc 0 (2 * π) →
        ‖deriv (circleMap 0 (1 + ε)) θ • F n (circleMap 0 (1 + ε) θ)‖ ≤
          C₀ * ((1 + ε)⁻¹) ^ n := by
      refine Eventually.of_forall fun θ _ ↦ ?_
      have hz := circleMap_mem_sphere 0 hε_pos.le θ
      have hz_norm : ‖circleMap 0 (1 + ε) θ‖ = 1 + ε := by
        simpa [mem_sphere, dist_zero_right] using hz
      have hderiv_norm : ‖deriv (circleMap 0 (1 + ε)) θ‖ = 1 + ε := by
        rw [deriv_circleMap, norm_mul, hz_norm, norm_I, mul_one]
      have hFz : ‖F n (circleMap 0 (1 + ε) θ)‖ ≤
          Mz * ‖(jFn w t t')⁻¹‖ * (1 + ε) ^ (-(x.toInt + 2)) * ((1 + ε)⁻¹) ^ n := by
        dsimp only [F]
        rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_div,
          norm_zpow, norm_zpow, hz_norm, hw, one_zpow, one_mul, one_div]
        gcongr
        exact hMz_bd _ hz
      rw [norm_smul, hderiv_norm]
      calc (1 + ε) * ‖F n (circleMap 0 (1 + ε) θ)‖
          ≤ (1 + ε) * (Mz * ‖(jFn w t t')⁻¹‖ * (1 + ε) ^ (-(x.toInt + 2)) * ((1 + ε)⁻¹) ^ n) :=
            mul_le_mul_of_nonneg_left hFz hε_pos.le
        _ = C₀ * ((1 + ε)⁻¹) ^ n := by dsimp only [C₀]; ring
    have h_lim : ∀ᵐ θ : ℝ ∂volume, θ ∈ Set.uIoc 0 (2 * π) →
        HasSum (fun n : ℕ ↦ deriv (circleMap 0 (1 + ε)) θ • F n (circleMap 0 (1 + ε) θ))
          (deriv (circleMap 0 (1 + ε)) θ • ((jFn (circleMap 0 (1 + ε) θ) t t' / jFn w t t') *
            ((circleMap 0 (1 + ε) θ - w) * (circleMap 0 (1 + ε) θ) ^ (x.toInt + 1) *
              w ^ (-y.toInt))⁻¹)) := by
      refine Eventually.of_forall fun θ _ ↦ ?_
      set z : ℂ := circleMap 0 (1 + ε) θ
      have hz_norm : ‖z‖ = 1 + ε := by
        simpa [z, mem_sphere, dist_zero_right] using circleMap_mem_sphere 0 hε_pos.le θ
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz_norm ▸ hε_pos.ne')
      have hwz_norm : ‖w / z‖ < 1 := by
        rw [norm_div, hw, hz_norm, one_div]
        exact hq1
      have hgeom_z : HasSum (fun n : ℕ ↦ F n z)
          ((jFn z t t' / jFn w t t') * (w ^ y.toInt * z ^ (-(x.toInt + 2))) *
            (1 - w / z)⁻¹) :=
        (hasSum_geometric_of_norm_lt_one hwz_norm).mul_left _
      have halg : (jFn z t t' / jFn w t t') * (w ^ y.toInt * z ^ (-(x.toInt + 2))) *
          (1 - w / z)⁻¹ =
          (jFn z t t' / jFn w t t') * ((z - w) * z ^ (x.toInt + 1) * w ^ (-y.toInt))⁻¹ := by
        have h1wz : (1 - w / z)⁻¹ = z * (z - w)⁻¹ := by
          rw [show (1 - w / z) = (z - w) / z by field_simp [hz_ne], inv_div, div_eq_mul_inv]
        have hz_exp : z ^ (-(x.toInt + 2)) * z = (z ^ (x.toInt + 1))⁻¹ := by
          rw [show -(x.toInt + 2) = -(x.toInt + 1) + (-1 : ℤ) by ring, zpow_add₀ hz_ne,
            zpow_neg_one, mul_assoc, inv_mul_cancel₀ hz_ne, mul_one, zpow_neg]
        have hw_exp : w ^ y.toInt = (w ^ (-y.toInt))⁻¹ := by rw [zpow_neg, inv_inv]
        rw [h1wz, hw_exp]
        calc (jFn z t t' / jFn w t t') * ((w ^ (-y.toInt))⁻¹ * z ^ (-(x.toInt + 2))) *
              (z * (z - w)⁻¹)
            = (jFn z t t' / jFn w t t') *
                ((z ^ (-(x.toInt + 2)) * z) * (w ^ (-y.toInt))⁻¹ * (z - w)⁻¹) := by ring
          _ = (jFn z t t' / jFn w t t') *
                ((z ^ (x.toInt + 1))⁻¹ * (w ^ (-y.toInt))⁻¹ * (z - w)⁻¹) := by rw [hz_exp]
          _ = (jFn z t t' / jFn w t t') *
                ((z - w) * z ^ (x.toInt + 1) * w ^ (-y.toInt))⁻¹ := by
              rw [mul_inv, mul_inv]; ring
      rw [← halg]
      exact hgeom_z.const_smul (deriv (circleMap 0 (1 + ε)) θ)
    simpa only [circleIntegral] using intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ C₀ * ((1 + ε)⁻¹) ^ n) h_meas h_bd (Eventually.of_forall fun _ _ ↦ hgeom)
      intervalIntegrable_const h_lim
  have houter_sum :
      HasSum (fun n : ℕ ↦ (2 * π * I : ℂ)⁻¹ * ∮ w in C(0, 1), G n w)
        ((2 * π * I : ℂ)⁻¹ * ∮ w in C(0, 1),
          (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, 1 + ε),
            (jFn z t t' / jFn w t t') *
              ((z - w) * z ^ (x.toInt + 1) * w ^ (-y.toInt))⁻¹) := by
    refine HasSum.mul_left _ ?_
    have hq0 : 0 ≤ (1 + ε)⁻¹ := inv_nonneg.mpr hε_pos.le
    have hq1 : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    let C₁ : ℝ := Mw * Mz * (1 + ε) ^ (-(x.toInt + 1))
    have hC₁_nn : 0 ≤ C₁ := by positivity
    have hgeom : Summable (fun n : ℕ ↦ C₁ * ((1 + ε)⁻¹) ^ n) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left C₁
    have h_meas (n : ℕ) : AEStronglyMeasurable
        (fun φ : ℝ ↦ deriv (circleMap 0 1) φ • G n (circleMap 0 1 φ))
        (volume.restrict (Set.uIoc 0 (2 * π))) := by
      have hc1 : Continuous (fun φ : ℝ ↦ deriv (circleMap 0 1) φ) := by
        simp_rw [deriv_circleMap]; fun_prop
      have hc2 : Continuous (fun φ : ℝ ↦ (jFn (circleMap 0 1 φ) t t')⁻¹) :=
        hj_cont_w.comp_continuous (continuous_circleMap 0 1)
          fun φ ↦ circleMap_mem_sphere 0 zero_le_one φ
      have hc3 : ∀ φ : ℝ, circleMap 0 1 φ ≠ 0 := fun φ ↦ circleMap_ne_center one_ne_zero
      have hc_wpow : Continuous (fun φ : ℝ ↦ (circleMap 0 1 φ) ^ (y.toInt + (n : ℤ))) :=
        (continuous_circleMap 0 1).zpow₀ _ fun φ ↦ Or.inl (hc3 φ)
      exact (hc1.smul (((hc_wpow.mul hc2).mul continuous_const))).aestronglyMeasurable
    have h_bd (n : ℕ) : ∀ᵐ φ : ℝ ∂volume, φ ∈ Set.uIoc 0 (2 * π) →
        ‖deriv (circleMap 0 1) φ • G n (circleMap 0 1 φ)‖ ≤ C₁ * ((1 + ε)⁻¹) ^ n := by
      refine Eventually.of_forall fun φ _ ↦ ?_
      have hw := circleMap_mem_sphere 0 zero_le_one φ
      have hw_norm : ‖circleMap 0 1 φ‖ = 1 := by simp
      have hderiv_norm : ‖deriv (circleMap 0 1) φ‖ = 1 := by
        rw [deriv_circleMap, norm_mul, hw_norm, norm_I, mul_one]
      have h_coeff : ‖jCoeff (x.addToInt ⟨n⟩) t t'‖ ≤
          Mz * (1 + ε) ^ (-(x.toInt + 1)) * ((1 + ε)⁻¹) ^ n := by
        rw [← circleLaurentCoeff_jFn_eq ht ht' hε_lo hεR (x.addToInt ⟨n⟩)]
        have hle := TauCeti.norm_circleLaurentCoeff_le hε_pos.le hMz_bd (x.addToInt ⟨n⟩)
        have hexp : -(x.addToInt ⟨n⟩) = -(x.toInt + 1) + -(n : ℤ) := by
          rw [halfInt_addToInt_apply]; dsimp only; omega
        rw [hexp, zpow_add₀ hε_pos.ne'] at hle
        rw [show (1 + ε) ^ (-(n : ℤ)) = ((1 + ε)⁻¹) ^ n by
          rw [zpow_neg, zpow_natCast, inv_pow]] at hle
        exact hle.trans_eq (by ring)
      have hG_bd : ‖G n (circleMap 0 1 φ)‖ ≤ C₁ * ((1 + ε)⁻¹) ^ n := by
        dsimp only [G]
        rw [norm_mul, norm_mul, norm_zpow, hw_norm, one_zpow, one_mul]
        calc ‖(jFn (circleMap 0 1 φ) t t')⁻¹‖ * ‖jCoeff (x.addToInt ⟨n⟩) t t'‖
            ≤ Mw * (Mz * (1 + ε) ^ (-(x.toInt + 1)) * ((1 + ε)⁻¹) ^ n) :=
              mul_le_mul (hMw_bd _ hw) h_coeff (norm_nonneg _) hMw_nn
          _ = C₁ * ((1 + ε)⁻¹) ^ n := by dsimp only [C₁]; ring
      rw [norm_smul, hderiv_norm, one_mul]
      exact hG_bd
    have h_lim : ∀ᵐ φ : ℝ ∂volume, φ ∈ Set.uIoc 0 (2 * π) →
        HasSum (fun n : ℕ ↦ deriv (circleMap 0 1) φ • G n (circleMap 0 1 φ))
          (deriv (circleMap 0 1) φ • ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, 1 + ε),
            (jFn z t t' / jFn (circleMap 0 1 φ) t t') *
              ((z - circleMap 0 1 φ) * z ^ (x.toInt + 1) *
                (circleMap 0 1 φ) ^ (-y.toInt))⁻¹)) :=
      Eventually.of_forall fun φ _ ↦
        (hinner_sum (circleMap_mem_sphere 0 zero_le_one φ)).const_smul
          (deriv (circleMap 0 1) φ)
    simpa only [circleIntegral] using
      intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ ↦ C₁ * ((1 + ε)⁻¹) ^ n) h_meas h_bd (Eventually.of_forall fun _ _ ↦ hgeom)
        intervalIntegrable_const h_lim
  rw [kernelCoeff_posIndicator_eq_tsum_nat t t' ht ht' x y]
  simp_rw [hterm_eq]
  exact houter_sum.tsum_eq

/-! ### 2. Uniform exponential decay of the correlation kernel (`rem:tauanalytic`) -/

private lemma eq_ofReal_re {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext (Complex.ofReal_re _).symm (h.trans (Complex.ofReal_im _).symm)

private lemma gammaCoeff_nonneg_im_zero {p : ParamSeq}
    (hp : ∀ n : ℕ+, 0 ≤ (p n).re ∧ (p n).im = 0) (m : ℕ) :
    0 ≤ (gammaCoeff m p).re ∧ (gammaCoeff m p).im = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp
    · rw [gammaCoeff_succ]
      have hinv : (((m : ℂ) + 1)⁻¹) = ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      have hsum : (∑ j ∈ Finset.range (m + 1),
          ((j : ℂ) + 1) * p ⟨j + 1, Nat.succ_pos j⟩ * gammaCoeff (m - j) p).im = 0 ∧
          0 ≤ (∑ j ∈ Finset.range (m + 1),
            ((j : ℂ) + 1) * p ⟨j + 1, Nat.succ_pos j⟩ * gammaCoeff (m - j) p).re := by
        rw [Complex.im_sum, Complex.re_sum]
        refine ⟨Finset.sum_eq_zero fun j _ ↦ ?_, Finset.sum_nonneg fun j _ ↦ ?_⟩
        · have hpj := hp ⟨j + 1, Nat.succ_pos j⟩
          have hgj := ih (m - j) (by omega)
          simp [Complex.mul_im, hpj.2, hgj.2]
        · have hpj := hp ⟨j + 1, Nat.succ_pos j⟩
          have hgj := ih (m - j) (by omega)
          simp only [Complex.mul_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
            Complex.add_im, Complex.natCast_im, Complex.one_im, hpj.2, hgj.2, add_zero,
            mul_zero, sub_zero]
          exact mul_nonneg (mul_nonneg (by positivity) hpj.1) hgj.1
      rw [hinv, eq_ofReal_re hsum.1, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨mul_nonneg (by positivity) hsum.2, rfl⟩

private lemma norm_gammaCoeff_le_majorant {s p : ParamSeq}
    (hp : ∀ n : ℕ+, 0 ≤ (p n).re ∧ (p n).im = 0) (hs : ∀ n : ℕ+, ‖s n‖ ≤ (p n).re) (m : ℕ) :
    ‖gammaCoeff m s‖ ≤ (gammaCoeff m p).re := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp
    · rw [gammaCoeff_succ, gammaCoeff_succ, norm_mul, norm_inv]
      have hnorm_m1 : ‖((m + 1 : ℂ))‖ = (m + 1 : ℝ) := by
        have hcast : ((m + 1 : ℂ)) = (((m + 1 : ℕ) : ℂ)) := by push_cast; rfl
        rw [hcast, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      have hinv : (((m : ℂ) + 1)⁻¹) = ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      have hsum_im : (∑ j ∈ Finset.range (m + 1),
          ((j + 1 : ℂ)) * p ⟨j + 1, Nat.succ_pos j⟩ * gammaCoeff (m - j) p).im = 0 := by
        rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hpj := hp ⟨j + 1, Nat.succ_pos j⟩
        have hgj := gammaCoeff_nonneg_im_zero hp (m - j)
        simp [Complex.mul_im, hpj.2, hgj.2]
      have hre_rhs :
          (((((m : ℂ) + 1)⁻¹) * ∑ j ∈ Finset.range (m + 1),
            ((j + 1 : ℂ)) * p ⟨j + 1, Nat.succ_pos j⟩ * gammaCoeff (m - j) p)).re =
            ((m : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (m + 1),
              ((j : ℝ) + 1) * (p ⟨j + 1, Nat.succ_pos j⟩).re * (gammaCoeff (m - j) p).re := by
        rw [hinv, eq_ofReal_re hsum_im, ← Complex.ofReal_mul, Complex.ofReal_re]
        congr 1
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpj := hp ⟨j + 1, Nat.succ_pos j⟩
        have hgj := gammaCoeff_nonneg_im_zero hp (m - j)
        simp only [Complex.mul_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
          Complex.add_im, Complex.natCast_im, Complex.one_im, hpj.2, hgj.2, add_zero,
          mul_zero, sub_zero]
      rw [hnorm_m1, hre_rhs]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
        (inv_nonneg.mpr (by positivity))
      have hnorm_j1 : ‖((j + 1 : ℂ))‖ = (j + 1 : ℝ) := by
        have hcast : ((j + 1 : ℂ)) = (((j + 1 : ℕ) : ℂ)) := by push_cast; rfl
        rw [hcast, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      rw [norm_mul, norm_mul, hnorm_j1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hs ⟨j + 1, Nat.succ_pos j⟩) (by positivity))
        (ih (m - j) (by omega)) (norm_nonneg _)
        (mul_nonneg (by positivity) (hp ⟨j + 1, Nat.succ_pos j⟩).1)

private lemma norm_jCoeff_le_majorant {s₁ s₂ p₁ p₂ : ParamSeq} {R₁ R₂ : ℝ}
    (hp₁_rad : HasAnalyticRadius p₁ R₁) (hp₂_rad : HasAnalyticRadius p₂ R₂)
    (hp₁ : ∀ n : ℕ+, 0 ≤ (p₁ n).re ∧ (p₁ n).im = 0)
    (hp₂ : ∀ n : ℕ+, 0 ≤ (p₂ n).re ∧ (p₂ n).im = 0)
    (hs₁ : ∀ n : ℕ+, ‖s₁ n‖ ≤ (p₁ n).re) (hs₂ : ∀ n : ℕ+, ‖s₂ n‖ ≤ (p₂ n).re) (m : ℤ) :
    ‖jCoeff m s₁ s₂‖ ≤ ‖jCoeff m p₁ (-p₂)‖ := by
  obtain ⟨ρ, hρ1, hρmin⟩ := exists_between (lt_min hp₁_rad.1 hp₂_rad.1)
  obtain ⟨C₁, _, hbd₁⟩ := norm_gammaCoeff_le hp₁_rad hρ1 (lt_of_lt_of_le hρmin (min_le_left _ _))
  obtain ⟨C₂, _, hbd₂⟩ := norm_gammaCoeff_le hp₂_rad hρ1 (lt_of_lt_of_le hρmin (min_le_right _ _))
  have hρ0 : 0 < ρ := by linarith
  have hq0 : 0 ≤ (ρ * ρ)⁻¹ := inv_nonneg.mpr (by positivity)
  have hq1 : (ρ * ρ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hgeom : Summable (fun s : ℕ ↦ (C₁ * C₂ * ρ ^ (-m)) * ((ρ * ρ)⁻¹) ^ s) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hmaj_sum : Summable (fun s : ℕ ↦
      if 0 ≤ m + (s : ℤ) then
        (gammaCoeff (m + (s : ℤ)).toNat p₁).re * (gammaCoeff s p₂).re
      else 0) := by
    refine hgeom.of_nonneg_of_le (fun s ↦ ?_) fun s ↦ ?_
    · split_ifs
      · exact mul_nonneg (gammaCoeff_nonneg_im_zero hp₁ _).1 (gammaCoeff_nonneg_im_zero hp₂ s).1
      · exact le_rfl
    · split_ifs with hms
      · have hg₁ := (gammaCoeff_nonneg_im_zero hp₁ (m + (s : ℤ)).toNat).1
        have hg₂ := (gammaCoeff_nonneg_im_zero hp₂ s).1
        have h1 : (gammaCoeff (m + (s : ℤ)).toNat p₁).re ≤ C₁ * ρ ^ (-((m + (s : ℤ)).toNat : ℤ)) :=
          (abs_of_nonneg hg₁) ▸ (Complex.abs_re_le_norm _).trans (hbd₁ _)
        have h2 : (gammaCoeff s p₂).re ≤ C₂ * ρ ^ (-(s : ℤ)) :=
          (abs_of_nonneg hg₂) ▸ (Complex.abs_re_le_norm _).trans (hbd₂ s)
        have hpow : ρ ^ (-((m + (s : ℤ)).toNat : ℤ)) * ρ ^ (-(s : ℤ)) =
            ρ ^ (-m) * ((ρ * ρ)⁻¹) ^ s := by
          have hnat : (((m + (s : ℤ)).toNat : ℕ) : ℤ) = m + (s : ℤ) := Int.toNat_of_nonneg hms
          rw [hnat, neg_add, zpow_add₀ hρ0.ne']
          calc (ρ ^ (-m) * ρ ^ (-(s : ℤ))) * ρ ^ (-(s : ℤ))
              = ρ ^ (-m) * (ρ ^ (-(s : ℤ)) * ρ ^ (-(s : ℤ))) := by ring
            _ = ρ ^ (-m) * ((ρ * ρ)⁻¹) ^ s := by
                simp_rw [zpow_neg, zpow_natCast]
                rw [← mul_inv, ← mul_pow, ← inv_pow]
        calc (gammaCoeff (m + (s : ℤ)).toNat p₁).re * (gammaCoeff s p₂).re
            ≤ (C₁ * ρ ^ (-((m + (s : ℤ)).toNat : ℤ))) * (C₂ * ρ ^ (-(s : ℤ))) :=
              mul_le_mul h1 h2 hg₂ (by positivity)
          _ = (C₁ * C₂) * (ρ ^ (-((m + (s : ℤ)).toNat : ℤ)) * ρ ^ (-(s : ℤ))) := by ring
          _ = (C₁ * C₂ * ρ ^ (-m)) * ((ρ * ρ)⁻¹) ^ s := by rw [hpow]; ring
      · positivity
  have hterm_le (s : ℕ) :
      ‖if 0 ≤ m + (s : ℤ) then gammaCoeff (m + (s : ℤ)).toNat s₁ * gammaCoeff s (-s₂) else 0‖ ≤
        if 0 ≤ m + (s : ℤ) then
          (gammaCoeff (m + (s : ℤ)).toNat p₁).re * (gammaCoeff s p₂).re
        else 0 := by
    split_ifs with hms
    · rw [norm_mul]
      exact mul_le_mul (norm_gammaCoeff_le_majorant hp₁ hs₁ _)
        (norm_gammaCoeff_le_majorant hp₂ (fun n ↦ by simpa using hs₂ n) s)
        (norm_nonneg _) (gammaCoeff_nonneg_im_zero hp₁ _).1
    · rw [norm_zero]
  have hs_norm : Summable (fun s : ℕ ↦
      ‖if 0 ≤ m + (s : ℤ) then
        gammaCoeff (m + (s : ℤ)).toNat s₁ * gammaCoeff s (-s₂) else 0‖) :=
    hmaj_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hp_eq : jCoeff m p₁ (-p₂) =
      ((∑' s : ℕ, if 0 ≤ m + (s : ℤ) then
        (gammaCoeff (m + (s : ℤ)).toNat p₁).re * (gammaCoeff s p₂).re else 0 : ℝ) : ℂ) := by
    rw [jCoeff_def, neg_neg, Complex.ofReal_tsum]
    refine tsum_congr fun s ↦ ?_
    split_ifs
    · conv_lhs =>
        rw [eq_ofReal_re (gammaCoeff_nonneg_im_zero hp₁ _).2,
          eq_ofReal_re (gammaCoeff_nonneg_im_zero hp₂ s).2, ← Complex.ofReal_mul]
    · simp
  rw [jCoeff_def]
  calc ‖∑' s : ℕ, if 0 ≤ m + (s : ℤ) then
          gammaCoeff (m + (s : ℤ)).toNat s₁ * gammaCoeff s (-s₂) else 0‖
      ≤ ∑' s : ℕ, ‖if 0 ≤ m + (s : ℤ) then
          gammaCoeff (m + (s : ℤ)).toNat s₁ * gammaCoeff s (-s₂) else 0‖ :=
        norm_tsum_le_tsum_norm hs_norm
    _ ≤ ∑' s : ℕ, if 0 ≤ m + (s : ℤ) then
          (gammaCoeff (m + (s : ℤ)).toNat p₁).re * (gammaCoeff s p₂).re else 0 :=
        hs_norm.tsum_le_tsum hterm_le hmaj_sum
    _ ≤ ‖jCoeff m p₁ (-p₂)‖ := by
        rw [hp_eq, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun s ↦ by
          split_ifs
          · exact mul_nonneg (gammaCoeff_nonneg_im_zero hp₁ _).1
              (gammaCoeff_nonneg_im_zero hp₂ s).1
          · exact le_rfl)]

private def intAddFiberEquiv (m : ℤ) : ℤ ≃ {p : ℤ × ℤ // p.1 + p.2 = m} where
  toFun n := ⟨(n, m - n), add_sub_cancel n m⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, hab⟩
    have hab' : a + b = m := hab
    exact Subtype.ext (Prod.ext rfl (show m - a = b by omega))

private lemma hasSum_jCoeff_convolution {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (m : ℤ) :
    HasSum (fun n : ℤ ↦ jCoeff n t t' * jCoeff (m - n) (-t) (-t'))
      (if m = 0 then (1 : ℂ) else 0) := by
  have hR₁ : 1 < R₁ := ht.1
  have hR₂ : 1 < R₂ := ht'.1
  have hs_norm1 := summable_norm_jCoeff ht ht'
  have hs_norm2 := summable_norm_jCoeff (hasAnalyticRadius_neg ht) (hasAnalyticRadius_neg ht')
  have hs_prod_norm :
      Summable (fun p : ℤ × ℤ ↦ ‖jCoeff p.1 t t'‖ * ‖jCoeff p.2 (-t) (-t')‖) :=
    summable_mul_of_summable_norm (f := fun n ↦ ‖jCoeff n t t'‖)
      (g := fun l ↦ ‖jCoeff l (-t) (-t')‖)
      (by simpa only [Real.norm_eq_abs, abs_norm] using hs_norm1)
      (by simpa only [Real.norm_eq_abs, abs_norm] using hs_norm2)
  let a : ℤ → ℂ := fun r ↦ ∑' n : ℤ, jCoeff n t t' * jCoeff (r - n) (-t) (-t')
  let φ : ℤ × ℤ → ℤ := fun p ↦ p.1 + p.2
  have hfib_norm (r : ℤ) :
      Summable (fun n : ℤ ↦ ‖jCoeff n t t' * jCoeff (r - n) (-t) (-t')‖) := by
    have hsub : Summable (fun p : {p : ℤ × ℤ // φ p = r} ↦
        ‖jCoeff p.1.1 t t'‖ * ‖jCoeff p.1.2 (-t) (-t')‖) :=
      hs_prod_norm.comp_injective Subtype.val_injective
    exact ((intAddFiberEquiv r).summable_iff.mpr hsub).congr fun n ↦ by
      dsimp only [Function.comp_apply, intAddFiberEquiv]
      exact (norm_mul _ _).symm
  have ha_norm : Summable (fun r : ℤ ↦ ‖a r‖ * (1 : ℝ) ^ r) := by
    have hsigma_norm : Summable (fun q : (r : ℤ) × {p : ℤ × ℤ // φ p = r} ↦
        ‖jCoeff q.2.1.1 t t'‖ * ‖jCoeff q.2.1.2 (-t) (-t')‖) :=
      (Equiv.sigmaFiberEquiv φ).summable_iff.mpr hs_prod_norm
    have hmaj : Summable (fun r : ℤ ↦
        ∑' p : {p : ℤ × ℤ // φ p = r}, ‖jCoeff p.1.1 t t'‖ * ‖jCoeff p.1.2 (-t) (-t')‖) :=
      hsigma_norm.sigma' fun r ↦ hs_prod_norm.comp_injective Subtype.val_injective
    refine hmaj.of_nonneg_of_le (fun _ ↦ by positivity) fun r ↦ ?_
    rw [one_zpow, mul_one]
    calc ‖a r‖
        ≤ ∑' n : ℤ, ‖jCoeff n t t' * jCoeff (r - n) (-t) (-t')‖ :=
          norm_tsum_le_tsum_norm (hfib_norm r)
      _ = ∑' p : {p : ℤ × ℤ // φ p = r}, ‖jCoeff p.1.1 t t'‖ * ‖jCoeff p.1.2 (-t) (-t')‖ := by
          rw [← (intAddFiberEquiv r).tsum_eq]
          exact tsum_congr fun n ↦ by dsimp only [intAddFiberEquiv]; exact norm_mul _ _
  have hsphere : ∀ z ∈ sphere (0 : ℂ) 1, HasSum (fun r : ℤ ↦ (z - 0) ^ r • a r) 1 := by
    intro z hz
    have hznorm : ‖z‖ = 1 := by simpa using hz
    have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hz1 : ‖z‖ < R₁ := by linarith
    have hz2 : R₂⁻¹ < ‖z‖ := by rw [hznorm]; exact inv_lt_one_of_one_lt₀ hR₂
    have hj1 := hasSum_jCoeff ht ht' hz1 hz2
    have hj2 := hasSum_jCoeff_neg_neg_inv ht ht' hz1 hz2
    have hj_ne : jFn z t t' ≠ 0 := by
      rw [jFn_eq_mul_neg]
      exact mul_ne_zero (gammaFn_ne_zero z t) (gammaFn_ne_zero z⁻¹ (-t'))
    have hnorm_z1 : Summable (fun n : ℤ ↦ ‖jCoeff n t t' * z ^ n‖) := by
      simpa [norm_mul, norm_zpow, hznorm] using hs_norm1
    have hnorm_z2 : Summable (fun l : ℤ ↦ ‖jCoeff l (-t) (-t') * z ^ l‖) := by
      simpa [norm_mul, norm_zpow, hznorm] using hs_norm2
    have hprod_z : HasSum (fun p : ℤ × ℤ ↦
        (jCoeff p.1 t t' * z ^ p.1) * (jCoeff p.2 (-t) (-t') * z ^ p.2)) 1 := by
      have hmul := tsum_mul_tsum_of_summable_norm hnorm_z1 hnorm_z2
      rw [hj1.tsum_eq, hj2.tsum_eq, mul_inv_cancel₀ hj_ne] at hmul
      rw [hmul]
      exact (summable_mul_of_summable_norm hnorm_z1 hnorm_z2).hasSum
    have hsigma_z : HasSum (fun q : (r : ℤ) × {p : ℤ × ℤ // φ p = r} ↦
        (jCoeff q.2.1.1 t t' * z ^ q.2.1.1) * (jCoeff q.2.1.2 (-t) (-t') * z ^ q.2.1.2)) 1 :=
      (Equiv.sigmaFiberEquiv φ).hasSum_iff.mpr hprod_z
    refine hsigma_z.sigma fun r ↦ ?_
    rw [← (intAddFiberEquiv r).hasSum_iff]
    have hterm_eq :
        ((fun p : {p : ℤ × ℤ // φ p = r} ↦
          (jCoeff p.1.1 t t' * z ^ p.1.1) * (jCoeff p.1.2 (-t) (-t') * z ^ p.1.2)) ∘
          intAddFiberEquiv r) =
        fun n : ℤ ↦ (z - 0) ^ r • (jCoeff n t t' * jCoeff (r - n) (-t) (-t')) := by
      ext n
      change (jCoeff n t t' * z ^ n) * (jCoeff (r - n) (-t) (-t') * z ^ (r - n)) =
        (z - 0) ^ r • (jCoeff n t t' * jCoeff (r - n) (-t) (-t'))
      rw [sub_zero, smul_eq_mul, mul_mul_mul_comm, ← zpow_add₀ hzne, add_sub_cancel, mul_comm]
    rw [hterm_eq]
    exact (hfib_norm r).of_norm.hasSum.const_smul ((z - 0) ^ r)
  have hcoeff := TauCeti.circleLaurentCoeff_eq_of_hasSum_sphere (f := fun _ : ℂ ↦ (1 : ℂ))
    zero_lt_one hsphere ha_norm m
  have hconst : TauCeti.circleLaurentCoeff (fun _ : ℂ ↦ (1 : ℂ)) 0 1 m =
      if m = 0 then (1 : ℂ) else 0 := by
    simpa using TauCeti.circleLaurentCoeff_sub_zpow_smul (1 : ℂ) (0 : ℂ) zero_lt_one 0 m
  have ha_eq : a m = if m = 0 then (1 : ℂ) else 0 := hcoeff.symm.trans hconst
  rw [← ha_eq]
  exact (hfib_norm m).of_norm.hasSum

private def addToIntEquiv (x : HalfInt) : HalfInt ≃ ℤ where
  toFun k := x.addToInt k
  invFun n := (-x).addInt n
  left_inv k := by
    ext; dsimp only; rw [HalfInt.addInt_toInt, HalfInt.neg_toInt, halfInt_addToInt_apply]; omega
  right_inv n := by
    dsimp only; rw [halfInt_addToInt_apply, HalfInt.addInt_toInt, HalfInt.neg_toInt]; omega

private lemma kernelCoeff_posIndicator_add_neg_tail {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (x y : HalfInt) :
    kernelCoeff t t' (fun k ↦ (HalfInt.posIndicator k : ℂ)) x y +
      ∑' n : ℕ, jCoeff (x.addToInt ⟨-(n : ℤ) - 1⟩) t t' *
        jCoeff (-y.addToInt ⟨-(n : ℤ) - 1⟩) (-t) (-t') = if x = y then 1 else 0 := by
  let m : ℤ := x.toInt - y.toInt
  have hscalar : HasSum (fun k : HalfInt ↦
      jCoeff (x.addToInt k) t t' * jCoeff (-y.addToInt k) (-t) (-t'))
      (if x = y then (1 : ℂ) else 0) := by
    rw [← (addToIntEquiv x).symm.hasSum_iff]
    have hcomp :
        ((fun k : HalfInt ↦ jCoeff (x.addToInt k) t t' * jCoeff (-y.addToInt k) (-t) (-t')) ∘
          (addToIntEquiv x).symm) =
        fun n : ℤ ↦ jCoeff n t t' * jCoeff (m - n) (-t) (-t') := by
      ext n
      dsimp only [Function.comp_apply]
      have h1 : x.addToInt ((addToIntEquiv x).symm n) = n := (addToIntEquiv x).apply_symm_apply n
      have h2 : -y.addToInt ((addToIntEquiv x).symm n) = m - n := by
        change -(y.addToInt ((-x).addInt n)) = x.toInt - y.toInt - n
        rw [halfInt_addToInt_apply, HalfInt.addInt_toInt, HalfInt.neg_toInt]
        omega
      rw [h1, h2]
    have hm0 : (m = 0) ↔ (x = y) := by
      dsimp only [m]
      exact ⟨fun h0 ↦ HalfInt.ext (by omega), fun hxy ↦ by rw [hxy, sub_self]⟩
    rw [hcomp, ← ite_congr (propext hm0) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    exact hasSum_jCoeff_convolution ht ht' m
  obtain ⟨hpos, hneg⟩ := (HalfInt.summable_iff_nat _).mp hscalar.summable
  have hsplit := ((halfIntEquivNatSum.hasSum_iff).mpr hscalar).tsum_eq
  have hsum : HasSum (Sum.elim
      (fun n : ℕ ↦ jCoeff (x.addToInt ⟨n⟩) t t' * jCoeff (-y.addToInt ⟨n⟩) (-t) (-t'))
      (fun n : ℕ ↦ jCoeff (x.addToInt ⟨-(n : ℤ) - 1⟩) t t' *
        jCoeff (-y.addToInt ⟨-(n : ℤ) - 1⟩) (-t) (-t')))
      ((∑' n : ℕ, jCoeff (x.addToInt ⟨n⟩) t t' * jCoeff (-y.addToInt ⟨n⟩) (-t) (-t')) +
      (∑' n : ℕ, jCoeff (x.addToInt ⟨-(n : ℤ) - 1⟩) t t' *
        jCoeff (-y.addToInt ⟨-(n : ℤ) - 1⟩) (-t) (-t'))) :=
    hpos.hasSum.sum hneg.hasSum
  have hcomp :
      (fun s : ℕ ⊕ ℕ ↦ jCoeff (x.addToInt (halfIntEquivNatSum s)) t t' *
        jCoeff (-y.addToInt (halfIntEquivNatSum s)) (-t) (-t')) =
      Sum.elim
        (fun n : ℕ ↦ jCoeff (x.addToInt ⟨n⟩) t t' * jCoeff (-y.addToInt ⟨n⟩) (-t) (-t'))
        (fun n : ℕ ↦ jCoeff (x.addToInt ⟨-(n : ℤ) - 1⟩) t t' *
          jCoeff (-y.addToInt ⟨-(n : ℤ) - 1⟩) (-t) (-t')) := by
    ext s
    cases s with
    | inl _ => rfl
    | inr _ => rfl
  rw [kernelCoeff_posIndicator_eq_tsum_nat t t' ht ht' x y, ← hsum.tsum_eq, ← hcomp]
  exact hsplit

private lemma tsum_pow_add_pos_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {u : ℤ} (hu : 0 ≤ u)
    (v : ℤ) :
    (∑' n : ℕ, q ^ ((u + (n : ℤ) + 1).natAbs + (v + (n : ℤ) + 1).natAbs)) ≤
      ((u.natAbs + v.natAbs : ℝ) + ∑' r : ℕ, q ^ r) * q ^ (u.natAbs + v.natAbs) := by
  let N : ℕ := u.natAbs + v.natAbs
  let f : ℕ → ℝ := fun n ↦ q ^ ((u + (n : ℤ) + 1).natAbs + (v + (n : ℤ) + 1).natAbs)
  have hq_geom : Summable (fun r : ℕ ↦ q ^ r) := summable_geometric_of_lt_one hq0 hq1
  have hf_sum : Summable f := by
    refine hq_geom.of_nonneg_of_le (fun _ ↦ pow_nonneg hq0 _) fun n ↦ ?_
    exact pow_le_pow_of_le_one hq0 hq1.le (by omega)
  by_cases hv : 0 ≤ v
  · have hle (n : ℕ) : f n ≤ q ^ N * q ^ n := by
      have hexp : N + n ≤ (u + (n : ℤ) + 1).natAbs + (v + (n : ℤ) + 1).natAbs := by
        dsimp only [N]; omega
      calc f n ≤ q ^ (N + n) := pow_le_pow_of_le_one hq0 hq1.le hexp
        _ = q ^ N * q ^ n := pow_add q N n
    calc (∑' n : ℕ, f n) ≤ ∑' n : ℕ, q ^ N * q ^ n :=
          hf_sum.tsum_le_tsum hle (hq_geom.mul_left _)
      _ = (∑' r : ℕ, q ^ r) * q ^ N := by rw [tsum_mul_left, mul_comm]
      _ ≤ ((u.natAbs + v.natAbs : ℝ) + ∑' r : ℕ, q ^ r) * q ^ (u.natAbs + v.natAbs) := by
          dsimp only [N]
          gcongr
          linarith [show (0 : ℝ) ≤ (u.natAbs : ℝ) + (v.natAbs : ℝ) by positivity]
  · push Not at hv
    set m : ℕ := v.natAbs
    have hm_le : m ≤ N := Nat.le_add_left _ _
    have hsplit := (hf_sum.sum_add_tsum_nat_add m).symm
    have hhead : (∑ n ∈ Finset.range m, f n) ≤ (N : ℝ) * q ^ N := by
      have hterm (n : ℕ) (hn : n ∈ Finset.range m) : f n = q ^ N := by
        have hnm : n < m := Finset.mem_range.mp hn
        have hexp : (u + (n : ℤ) + 1).natAbs + (v + (n : ℤ) + 1).natAbs = N := by
          dsimp only [N, m]; omega
        simp only [f, hexp]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) (pow_nonneg hq0 _)
    have htail : (∑' r : ℕ, f (r + m)) ≤ (∑' r : ℕ, q ^ r) * q ^ N := by
      have hterm (r : ℕ) : f (r + m) ≤ q ^ N * q ^ r := by
        have hexp : N + r ≤ (u + ((r + m : ℕ) : ℤ) + 1).natAbs +
            (v + ((r + m : ℕ) : ℤ) + 1).natAbs := by
          dsimp only [N, m]; omega
        calc f (r + m) ≤ q ^ (N + r) := pow_le_pow_of_le_one hq0 hq1.le hexp
          _ = q ^ N * q ^ r := pow_add q N r
      calc (∑' r : ℕ, f (r + m)) ≤ ∑' r : ℕ, q ^ N * q ^ r :=
            ((summable_nat_add_iff m).mpr hf_sum).tsum_le_tsum hterm (hq_geom.mul_left _)
        _ = (∑' r : ℕ, q ^ r) * q ^ N := by rw [tsum_mul_left, mul_comm]
    rw [hsplit]
    calc (∑ n ∈ Finset.range m, f n) + ∑' r : ℕ, f (r + m)
        ≤ (N : ℝ) * q ^ N + (∑' r : ℕ, q ^ r) * q ^ N := add_le_add hhead htail
      _ = ((u.natAbs + v.natAbs : ℝ) + ∑' r : ℕ, q ^ r) * q ^ (u.natAbs + v.natAbs) := by
          dsimp only [N]; push_cast; ring

private lemma summable_pow_add_pos_abs {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (u v : ℤ) :
    Summable (fun n : ℕ ↦ q ^ ((u + (n : ℤ) + 1).natAbs + (v + (n : ℤ) + 1).natAbs)) := by
  have hgeom : Summable (fun n : ℕ ↦ q ^ n) := summable_geometric_of_lt_one hq0 hq1
  let f : ℕ → ℝ := fun k ↦ q ^ (u + (k : ℤ) + 1).natAbs
  have hf_shift : Summable (fun n : ℕ ↦ f (n + u.natAbs)) := by
    refine hgeom.of_nonneg_of_le (fun _ ↦ pow_nonneg hq0 _) fun n ↦ ?_
    dsimp only [f]
    exact pow_le_pow_of_le_one hq0 hq1.le (by omega)
  have hf : Summable f := (summable_nat_add_iff u.natAbs).mp hf_shift
  exact hf.of_nonneg_of_le (fun _ ↦ pow_nonneg hq0 _) fun n ↦
    pow_le_pow_of_le_one hq0 hq1.le (Nat.le_add_right _ _)

private lemma norm_kernelCoeff_posIndicator_le_of_jCoeff_bound
    {ta t' : ParamSeq} {R₁ R₂ CJ qJ : ℝ}
    (hta : HasAnalyticRadius ta R₁) (ht' : HasAnalyticRadius t' R₂)
    (hCJ : 0 ≤ CJ) (hqJ0 : 0 ≤ qJ) (hqJ1 : qJ < 1)
    (h1 : ∀ m : ℤ, ‖jCoeff m ta t'‖ ≤ CJ * qJ ^ m.natAbs)
    (h2 : ∀ m : ℤ, ‖jCoeff m (-ta) (-t')‖ ≤ CJ * qJ ^ m.natAbs) (x y : HalfInt) :
    ‖kernelCoeff ta t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) x y‖ ≤
      CJ ^ 2 * ∑' n : ℕ, qJ ^ ((x.toInt + (n : ℤ) + 1).natAbs +
        (y.toInt + (n : ℤ) + 1).natAbs) := by
  rw [kernelCoeff_posIndicator_eq_tsum_nat ta t' hta ht' x y]
  have hsum_bd : Summable (fun n : ℕ ↦
      CJ ^ 2 * qJ ^ ((x.toInt + (n : ℤ) + 1).natAbs + (y.toInt + (n : ℤ) + 1).natAbs)) :=
    (summable_pow_add_pos_abs hqJ0 hqJ1 x.toInt y.toInt).mul_left (CJ ^ 2)
  have hterm (n : ℕ) :
      ‖jCoeff (x.addToInt ⟨n⟩) ta t' * jCoeff (-y.addToInt ⟨n⟩) (-ta) (-t')‖ ≤
        CJ ^ 2 * qJ ^ ((x.toInt + (n : ℤ) + 1).natAbs + (y.toInt + (n : ℤ) + 1).natAbs) := by
    rw [norm_mul]
    have hx := h1 (x.addToInt ⟨n⟩)
    have hy := h2 (-y.addToInt ⟨n⟩)
    rw [halfInt_addToInt_apply] at hx hy
    have habs : (-((y.toInt + (n : ℤ) + 1 : ℤ))).natAbs = (y.toInt + (n : ℤ) + 1).natAbs :=
      Int.natAbs_neg _
    rw [habs] at hy
    calc ‖jCoeff (x.addToInt ⟨n⟩) ta t'‖ * ‖jCoeff (-y.addToInt ⟨n⟩) (-ta) (-t')‖
        ≤ (CJ * qJ ^ (x.toInt + (n : ℤ) + 1).natAbs) *
            (CJ * qJ ^ (y.toInt + (n : ℤ) + 1).natAbs) :=
          mul_le_mul hx hy (norm_nonneg _) (by positivity)
      _ = CJ ^ 2 * qJ ^ ((x.toInt + (n : ℤ) + 1).natAbs +
            (y.toInt + (n : ℤ) + 1).natAbs) := by rw [pow_add]; ring
  have hsn : Summable (fun n : ℕ ↦
      ‖jCoeff (x.addToInt ⟨n⟩) ta t' * jCoeff (-y.addToInt ⟨n⟩) (-ta) (-t')‖) :=
    hsum_bd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  calc ‖∑' n : ℕ, jCoeff (x.addToInt ⟨n⟩) ta t' * jCoeff (-y.addToInt ⟨n⟩) (-ta) (-t')‖
      ≤ ∑' n : ℕ, ‖jCoeff (x.addToInt ⟨n⟩) ta t' * jCoeff (-y.addToInt ⟨n⟩) (-ta) (-t')‖ :=
        norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ, CJ ^ 2 * qJ ^ ((x.toInt + (n : ℤ) + 1).natAbs +
          (y.toInt + (n : ℤ) + 1).natAbs) := hsn.tsum_le_tsum hterm hsum_bd
    _ = CJ ^ 2 * ∑' n : ℕ, qJ ^ ((x.toInt + (n : ℤ) + 1).natAbs +
          (y.toInt + (n : ℤ) + 1).natAbs) := tsum_mul_left

private lemma norm_kernelCoeff_posIndicator_neg_case_le
    {ta t' : ParamSeq} {R₁ R₂ CJ qJ : ℝ}
    (hta : HasAnalyticRadius ta R₁) (ht' : HasAnalyticRadius t' R₂)
    (hCJ : 0 ≤ CJ) (hqJ0 : 0 ≤ qJ) (hqJ1 : qJ < 1)
    (h1 : ∀ m : ℤ, ‖jCoeff m ta t'‖ ≤ CJ * qJ ^ m.natAbs)
    (h2 : ∀ m : ℤ, ‖jCoeff m (-ta) (-t')‖ ≤ CJ * qJ ^ m.natAbs)
    {x y : HalfInt} (hx0 : ¬0 ≤ x.toInt) (hy0 : ¬0 ≤ y.toInt) (hne : x ≠ y) :
    ‖kernelCoeff ta t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) x y‖ ≤
      CJ ^ 2 * (∑' r : ℕ, qJ ^ r) * qJ ^ (x.toInt.natAbs + y.toInt.natAbs) := by
  have hconv := kernelCoeff_posIndicator_add_neg_tail hta ht' x y
  rw [ite_eq_right hne] at hconv
  rw [eq_neg_of_add_eq_zero_left hconv, norm_neg]
  let N : ℕ := x.toInt.natAbs + y.toInt.natAbs
  have hqJ_geom : Summable (fun r : ℕ ↦ qJ ^ r) := summable_geometric_of_lt_one hqJ0 hqJ1
  have hsum_bd : Summable (fun n : ℕ ↦ CJ ^ 2 * qJ ^ N * qJ ^ n) := hqJ_geom.mul_left _
  have hterm (n : ℕ) :
      ‖jCoeff (x.addToInt ⟨-(n : ℤ) - 1⟩) ta t' *
        jCoeff (-y.addToInt ⟨-(n : ℤ) - 1⟩) (-ta) (-t')‖ ≤ CJ ^ 2 * qJ ^ N * qJ ^ n := by
    rw [norm_mul]
    have hx_int : (x.addToInt ⟨-(n : ℤ) - 1⟩).natAbs = (x.toInt - (n : ℤ)).natAbs := by
      rw [halfInt_addToInt_apply]; dsimp only; congr 1; omega
    have hy_int : (-y.addToInt ⟨-(n : ℤ) - 1⟩).natAbs = (y.toInt - (n : ℤ)).natAbs := by
      rw [Int.natAbs_neg, halfInt_addToInt_apply]; dsimp only; congr 1; omega
    have hx : ‖jCoeff (x.addToInt ⟨-(n : ℤ) - 1⟩) ta t'‖ ≤
        CJ * qJ ^ (x.toInt - (n : ℤ)).natAbs := by
      simpa only [hx_int] using h1 (x.addToInt ⟨-(n : ℤ) - 1⟩)
    have hy : ‖jCoeff (-y.addToInt ⟨-(n : ℤ) - 1⟩) (-ta) (-t')‖ ≤
        CJ * qJ ^ (y.toInt - (n : ℤ)).natAbs := by
      simpa only [hy_int] using h2 (-y.addToInt ⟨-(n : ℤ) - 1⟩)
    have hexp : N + n ≤ (x.toInt - (n : ℤ)).natAbs + (y.toInt - (n : ℤ)).natAbs := by
      dsimp only [N]; omega
    calc ‖jCoeff (x.addToInt ⟨-(n : ℤ) - 1⟩) ta t'‖ *
            ‖jCoeff (-y.addToInt ⟨-(n : ℤ) - 1⟩) (-ta) (-t')‖
        ≤ (CJ * qJ ^ (x.toInt - (n : ℤ)).natAbs) *
            (CJ * qJ ^ (y.toInt - (n : ℤ)).natAbs) :=
          mul_le_mul hx hy (norm_nonneg _) (by positivity)
      _ = CJ ^ 2 * qJ ^ ((x.toInt - (n : ℤ)).natAbs + (y.toInt - (n : ℤ)).natAbs) := by
          rw [pow_add]; ring
      _ ≤ CJ ^ 2 * qJ ^ (N + n) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hqJ0 hqJ1.le hexp) (sq_nonneg CJ)
      _ = CJ ^ 2 * qJ ^ N * qJ ^ n := by rw [pow_add]; ring
  have hsn := hsum_bd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  calc ‖∑' n : ℕ, jCoeff (x.addToInt ⟨-(n : ℤ) - 1⟩) ta t' *
          jCoeff (-y.addToInt ⟨-(n : ℤ) - 1⟩) (-ta) (-t')‖
      ≤ ∑' n : ℕ, ‖jCoeff (x.addToInt ⟨-(n : ℤ) - 1⟩) ta t' *
          jCoeff (-y.addToInt ⟨-(n : ℤ) - 1⟩) (-ta) (-t')‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ, CJ ^ 2 * qJ ^ N * qJ ^ n := hsn.tsum_le_tsum hterm hsum_bd
    _ = CJ ^ 2 * (∑' r : ℕ, qJ ^ r) * qJ ^ N := by rw [tsum_mul_left]; ring

private lemma tsum_pow_add_pos_abs_le_int {qJ : ℝ} (hqJ0 : 0 ≤ qJ) (hqJ1 : qJ < 1)
    (x y : HalfInt) :
    (∑' n : ℕ, qJ ^ ((x.toInt + (n : ℤ) + 1).natAbs + (y.toInt + (n : ℤ) + 1).natAbs)) ≤
      ∑' m : ℤ, qJ ^ m.natAbs := by
  have hqJ_geom : Summable (fun r : ℕ ↦ qJ ^ r) := summable_geometric_of_lt_one hqJ0 hqJ1
  have hqJ_int : Summable (fun m : ℤ ↦ qJ ^ m.natAbs) :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hqJ_geom.congr fun n ↦ by simp,
      hqJ_geom.congr fun n ↦ by simp⟩
  let idx : ℕ → ℤ := fun n ↦ x.toInt + (n : ℤ) + 1
  have hidx_inj : Function.Injective idx := fun a b hab ↦ by
    dsimp only [idx] at hab; omega
  have hsum_idx : Summable (fun n : ℕ ↦ qJ ^ (idx n).natAbs) :=
    hqJ_int.comp_injective hidx_inj
  have h1 : (∑' n : ℕ, qJ ^ ((x.toInt + (n : ℤ) + 1).natAbs +
      (y.toInt + (n : ℤ) + 1).natAbs)) ≤ ∑' n : ℕ, qJ ^ (idx n).natAbs :=
    (summable_pow_add_pos_abs hqJ0 hqJ1 x.toInt y.toInt).tsum_le_tsum
      (fun n ↦ pow_le_pow_of_le_one hqJ0 hqJ1.le (Nat.le_add_right _ _)) hsum_idx
  refine h1.trans ?_
  classical
  exact hsum_idx.tsum_le_of_sum_le fun s ↦
    (Finset.sum_map s ⟨idx, hidx_inj⟩ fun m ↦ qJ ^ m.natAbs).symm.trans_le
      (hqJ_int.sum_le_tsum _ fun _ _ ↦ pow_nonneg hqJ0 _)

/-- Uniform exponential decay of $K_{t,t',\mathbf{1}_{\mathbb{Z}'_{>0}}}(x, y)$ away from the
negative diagonal (and uniform boundedness on the negative diagonal) when a single parameter
$t_k$ varies over a compact set $S \subset \mathbb{C}$. -/
theorem exists_uniform_expDecay_kernelCoeff_update_left
    {t t' : ParamSeq} {R₁ R₂ : ℝ} (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (k : ℕ+) {S : Set ℂ} (hS : IsCompact S) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ a ∈ S, ∀ x y : HalfInt,
      ((x ≠ y ∨ x.isPos) →
        ‖kernelCoeff (Function.update t k a) t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) x y‖ ≤
          C * q ^ (x.toInt.natAbs + y.toInt.natAbs)) ∧
      ((x = y ∧ ¬x.isPos) →
        ‖kernelCoeff (Function.update t k a) t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) x y‖ ≤ C) :=
  by
  obtain ⟨M₀, hM₀⟩ := hS.isBounded.exists_norm_le
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bd : ∀ a ∈ S, ‖a‖ ≤ M := fun a ha ↦ (hM₀ a ha).trans (le_max_left _ _)
  let tMaj : ParamSeq := fun n ↦ ((‖t n‖ + if n = k then M else 0 : ℝ) : ℂ)
  let t'Maj : ParamSeq := fun n ↦ ((‖t' n‖ : ℝ) : ℂ)
  have htMaj_rad : HasAnalyticRadius tMaj R₁ := by
    have hR₁0 : 0 ≤ R₁ := by linarith [ht.1]
    have hfin : Summable (fun n : ℕ+ ↦ if n = k then M * R₁ ^ (k : ℕ) else 0) :=
      summable_of_ne_finset_zero (s := {k}) fun n hn ↦ by
        rw [Finset.mem_singleton] at hn
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hn
    refine ⟨ht.1, (ht.2.add hfin).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR₁0 _)) fun n ↦ ?_⟩
    have hn_nn : 0 ≤ ‖t n‖ + if n = k then M else 0 := by
      split_ifs <;> positivity
    dsimp only [tMaj]
    rw [Complex.norm_real, Real.norm_of_nonneg hn_nn]
    split_ifs with hnk
    · subst hnk; ring_nf; exact le_rfl
    · rw [add_zero, add_zero]
  have ht'Maj_rad : HasAnalyticRadius t'Maj R₂ := by
    refine ⟨ht'.1, ht'.2.congr fun n ↦ ?_⟩
    dsimp only [t'Maj]
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have htMaj_real : ∀ n : ℕ+, 0 ≤ (tMaj n).re ∧ (tMaj n).im = 0 := fun n ↦ by
    dsimp only [tMaj]
    rw [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by split_ifs <;> positivity, rfl⟩
  have ht'Maj_real : ∀ n : ℕ+, 0 ≤ (t'Maj n).re ∧ (t'Maj n).im = 0 := fun n ↦ by
    dsimp only [t'Maj]
    rw [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨norm_nonneg _, rfl⟩
  obtain ⟨ρ, hρ1, hρmin⟩ := exists_between (lt_min htMaj_rad.1 ht'Maj_rad.1)
  obtain ⟨CJ, hCJ0, hCJ_bd⟩ := norm_jCoeff_le htMaj_rad (hasAnalyticRadius_neg ht'Maj_rad) hρ1
    (lt_of_lt_of_le hρmin (min_le_left _ _)) (lt_of_lt_of_le hρmin (min_le_right _ _))
  have hr1 : 1 < Real.sqrt ρ := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hρ1)
  let qJ : ℝ := (Real.sqrt ρ)⁻¹
  have hqJ0 : 0 ≤ qJ := inv_nonneg.mpr (by linarith)
  have hqJ1 : qJ < 1 := inv_lt_one_of_one_lt₀ hr1
  have hqJ_bd (m : ℤ) : ‖jCoeff m tMaj (-t'Maj)‖ ≤ CJ * qJ ^ m.natAbs := by
    simpa only [qJ, ← Int.natCast_natAbs m, zpow_neg, zpow_natCast, inv_pow] using hCJ_bd m
  have ha_maj_pos {a : ℂ} (ha : a ∈ S) (m : ℤ) :
      ‖jCoeff m (Function.update t k a) t'‖ ≤ CJ * qJ ^ m.natAbs := by
    refine (norm_jCoeff_le_majorant htMaj_rad ht'Maj_rad htMaj_real ht'Maj_real (fun n ↦ ?_)
      (fun n ↦ by simp [t'Maj]) m).trans (hqJ_bd m)
    dsimp only [tMaj]; rw [Complex.ofReal_re]
    by_cases hnk : n = k
    · subst hnk; simp only [Function.update_self, ↓reduceIte]
      linarith [hM_bd a ha, norm_nonneg (t n)]
    · simp only [Function.update_of_ne hnk, hnk, ↓reduceIte, add_zero, le_rfl]
  have ha_maj_neg {a : ℂ} (ha : a ∈ S) (m : ℤ) :
      ‖jCoeff m (-Function.update t k a) (-t')‖ ≤ CJ * qJ ^ m.natAbs := by
    refine (norm_jCoeff_le_majorant htMaj_rad ht'Maj_rad htMaj_real ht'Maj_real (fun n ↦ ?_)
      (fun n ↦ by simp [t'Maj]) m).trans (hqJ_bd m)
    dsimp only [tMaj]; rw [Complex.ofReal_re, Pi.neg_apply, norm_neg]
    by_cases hnk : n = k
    · subst hnk; simp only [Function.update_self, ↓reduceIte]
      linarith [hM_bd a ha, norm_nonneg (t n)]
    · simp only [Function.update_of_ne hnk, hnk, ↓reduceIte, add_zero, le_rfl]
  let q : ℝ := Real.sqrt qJ
  have hq0 : 0 ≤ q := Real.sqrt_nonneg qJ
  have hq1 : q < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt hqJ0 hqJ1
  have hq_sq : q ^ 2 = qJ := Real.sq_sqrt hqJ0
  have hnorm_q : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hB_sum : Summable (fun m : ℕ ↦ (m : ℝ) ^ 1 * q ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_q
  let B : ℝ := ∑' m : ℕ, (m : ℝ) ^ 1 * q ^ m
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ ↦ by positivity
  let S₀ : ℝ := ∑' r : ℕ, qJ ^ r
  have hS₀_nn : 0 ≤ S₀ := tsum_nonneg fun _ ↦ pow_nonneg hqJ0 _
  let S₁ : ℝ := ∑' m : ℤ, qJ ^ m.natAbs
  let C : ℝ := CJ ^ 2 * max (B + S₀) S₁
  refine ⟨C, q, by positivity, hq0, hq1, fun a ha x y ↦ ?_⟩
  have hta_rad : HasAnalyticRadius (Function.update t k a) R₁ := hasAnalyticRadius_update ht k a
  have h_pos_bound := norm_kernelCoeff_posIndicator_le_of_jCoeff_bound hta_rad ht' hCJ0 hqJ0 hqJ1
    (ha_maj_pos ha) (ha_maj_neg ha) x y
  have hlin (N : ℕ) : ((N : ℝ) + S₀) * qJ ^ N ≤ (B + S₀) * q ^ N := by
    have hNq : (N : ℝ) * q ^ N ≤ B := by
      calc (N : ℝ) * q ^ N = (N : ℝ) ^ 1 * q ^ N := by rw [pow_one]
        _ ≤ B := hB_sum.le_tsum N fun m _ ↦ by positivity
    have hqN : q ^ N ≤ 1 := pow_le_one₀ hq0 hq1.le
    have hqN0 : 0 ≤ q ^ N := pow_nonneg hq0 _
    rw [← hq_sq, ← pow_mul, mul_comm 2 N, pow_mul, sq]
    calc ((N : ℝ) + S₀) * (q ^ N * q ^ N)
        = ((N : ℝ) * q ^ N) * q ^ N + S₀ * q ^ N * q ^ N := by ring
      _ ≤ B * q ^ N + S₀ * 1 * q ^ N := by gcongr
      _ = (B + S₀) * q ^ N := by ring
  refine ⟨fun hxy ↦ ?_, fun _ ↦ ?_⟩
  · by_cases hx0 : 0 ≤ x.toInt
    · have hts := tsum_pow_add_pos_le hqJ0 hqJ1 hx0 y.toInt
      have hlin' := hlin (x.toInt.natAbs + y.toInt.natAbs)
      push_cast at hlin'
      calc ‖kernelCoeff (Function.update t k a) t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) x y‖
          ≤ CJ ^ 2 * ∑' n : ℕ, qJ ^ ((x.toInt + (n : ℤ) + 1).natAbs +
              (y.toInt + (n : ℤ) + 1).natAbs) := h_pos_bound
        _ ≤ CJ ^ 2 * (((x.toInt.natAbs + y.toInt.natAbs : ℝ) + S₀) *
              qJ ^ (x.toInt.natAbs + y.toInt.natAbs)) :=
            mul_le_mul_of_nonneg_left hts (sq_nonneg CJ)
        _ ≤ CJ ^ 2 * ((B + S₀) * q ^ (x.toInt.natAbs + y.toInt.natAbs)) :=
            mul_le_mul_of_nonneg_left hlin' (sq_nonneg CJ)
        _ ≤ C * q ^ (x.toInt.natAbs + y.toInt.natAbs) := by
            dsimp only [C]; rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg CJ)) (pow_nonneg hq0 _)
    · by_cases hy0 : 0 ≤ y.toInt
      · have hts := tsum_pow_add_pos_le hqJ0 hqJ1 hy0 x.toInt
        have hts' : (∑' n : ℕ, qJ ^ ((x.toInt + (n : ℤ) + 1).natAbs +
            (y.toInt + (n : ℤ) + 1).natAbs)) ≤
            ((x.toInt.natAbs + y.toInt.natAbs : ℝ) + S₀) *
              qJ ^ (x.toInt.natAbs + y.toInt.natAbs) := by
          rw [tsum_congr fun n ↦ by rw [add_comm (x.toInt + (n : ℤ) + 1).natAbs],
            add_comm x.toInt.natAbs y.toInt.natAbs, add_comm (x.toInt.natAbs : ℝ)]
          exact hts
        have hlin' := hlin (x.toInt.natAbs + y.toInt.natAbs)
        push_cast at hlin'
        calc ‖kernelCoeff (Function.update t k a) t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) x y‖
            ≤ CJ ^ 2 * ∑' n : ℕ, qJ ^ ((x.toInt + (n : ℤ) + 1).natAbs +
                (y.toInt + (n : ℤ) + 1).natAbs) := h_pos_bound
          _ ≤ CJ ^ 2 * (((x.toInt.natAbs + y.toInt.natAbs : ℝ) + S₀) *
                qJ ^ (x.toInt.natAbs + y.toInt.natAbs)) :=
              mul_le_mul_of_nonneg_left hts' (sq_nonneg CJ)
          _ ≤ CJ ^ 2 * ((B + S₀) * q ^ (x.toInt.natAbs + y.toInt.natAbs)) :=
              mul_le_mul_of_nonneg_left hlin' (sq_nonneg CJ)
          _ ≤ C * q ^ (x.toInt.natAbs + y.toInt.natAbs) := by
              dsimp only [C]; rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg CJ)) (pow_nonneg hq0 _)
      · have hne : x ≠ y := hxy.resolve_right fun hp ↦ hx0 hp
        have hneg := norm_kernelCoeff_posIndicator_neg_case_le hta_rad ht' hCJ0 hqJ0 hqJ1
          (ha_maj_pos ha) (ha_maj_neg ha) hx0 hy0 hne
        let N : ℕ := x.toInt.natAbs + y.toInt.natAbs
        have hqJ_q : qJ ^ N ≤ q ^ N := by
          rw [← hq_sq, ← pow_mul, mul_comm 2 N, pow_mul, sq]
          exact mul_le_of_le_one_right (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq1.le)
        calc ‖kernelCoeff (Function.update t k a) t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) x y‖
            ≤ CJ ^ 2 * S₀ * qJ ^ N := hneg
          _ ≤ CJ ^ 2 * ((B + S₀) * q ^ N) := by
              rw [mul_assoc]; gcongr; linarith [hB_nn]
          _ ≤ C * q ^ N := by
              dsimp only [C]; rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg CJ)) (pow_nonneg hq0 _)
  · calc ‖kernelCoeff (Function.update t k a) t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) x y‖
        ≤ CJ ^ 2 * ∑' n : ℕ, qJ ^ ((x.toInt + (n : ℤ) + 1).natAbs +
            (y.toInt + (n : ℤ) + 1).natAbs) := h_pos_bound
      _ ≤ CJ ^ 2 * S₁ := mul_le_mul_of_nonneg_left (tsum_pow_add_pos_abs_le_int hqJ0 hqJ1 x y)
          (sq_nonneg CJ)
      _ ≤ C := mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg CJ)

/-- Uniform exponential decay of $K_{t,t',\mathbf{1}_{\mathbb{Z}'_{>0}}}(x, y)$ away from the
negative diagonal (and uniform boundedness on the negative diagonal) when a single parameter
$t'_k$ varies over a compact set $S \subset \mathbb{C}$. -/
theorem exists_uniform_expDecay_kernelCoeff_update_right
    {t t' : ParamSeq} {R₁ R₂ : ℝ} (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (k : ℕ+) {S : Set ℂ} (hS : IsCompact S) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ a ∈ S, ∀ x y : HalfInt,
      ((x ≠ y ∨ x.isPos) →
        ‖kernelCoeff t (Function.update t' k a) (fun w ↦ (HalfInt.posIndicator w : ℂ)) x y‖ ≤
          C * q ^ (x.toInt.natAbs + y.toInt.natAbs)) ∧
      ((x = y ∧ ¬x.isPos) →
        ‖kernelCoeff t (Function.update t' k a) (fun w ↦ (HalfInt.posIndicator w : ℂ)) x y‖ ≤
          C) := by
  obtain ⟨C, q, hC0, hq0, hq1, hbd⟩ := exists_uniform_expDecay_kernelCoeff_update_left ht' ht k hS
  refine ⟨C, q, hC0, hq0, hq1, fun a ha x y ↦ ?_⟩
  rw [kernelCoeff_swap_params_transpose, add_comm x.toInt.natAbs y.toInt.natAbs]
  have h1 : (x ≠ y ∨ x.isPos) → (y ≠ x ∨ y.isPos) := by
    rintro (h | h)
    · exact Or.inl h.symm
    · by_cases hxy : x = y
      · subst hxy; exact Or.inr h
      · exact Or.inl (Ne.symm hxy)
  have h2 : (x = y ∧ ¬x.isPos) → (y = x ∧ ¬y.isPos) := by
    rintro ⟨rfl, hx⟩; exact ⟨rfl, hx⟩
  exact ⟨fun h ↦ (hbd a ha y x).1 (h1 h), fun h ↦ (hbd a ha y x).2 (h2 h)⟩

/-! ### 3. Entire analyticity of $\tau_n$ in each variable (`rem:tauanalytic`) -/

private lemma differentiable_schurSpec_update (t : ParamSeq) (k : ℕ+) (μ : YoungDiagram) :
    Differentiable ℂ (fun w : ℂ ↦ schurSpec μ (Function.update t k w)) := by
  have heq : (fun w : ℂ ↦ schurSpec μ (Function.update t k w)) =
      fun w : ℂ ↦ MvPolynomial.aeval (fun j : ℕ+ ↦ (j : ℂ) * Function.update t k w j)
        ((TauCeti.SymmetricFunction.psumAlgEquiv ℂ).symm
          (DirectSum.of _ μ.card (TauCeti.stableSchur ℂ (TauCeti.shapePartition μ)))) := by
    ext w
    rw [schurSpec_def, okounkovEval_def]
    rfl
  rw [heq]
  generalize (TauCeti.SymmetricFunction.psumAlgEquiv ℂ).symm
      (DirectSum.of _ μ.card (TauCeti.stableSchur ℂ (TauCeti.shapePartition μ))) = P
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    exact differentiable_const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine hp.fun_mul ?_
    by_cases hjk : j = k
    · subst hjk
      simp only [Function.update_self]
      exact (differentiable_const (j : ℂ)).fun_mul differentiable_id
    · simpa only [Function.update_of_ne hjk] using differentiable_const _

private lemma norm_schurSpec_sq_tsum {s : ParamSeq} {R : ℝ} (hs : HasAnalyticRadius s R) :
    ∑' μ : YoungDiagram, ‖schurSpec μ s‖ ^ 2 = Real.exp (∑' m : ℕ+, (m : ℝ) * ‖s m‖ ^ 2) := by
  have hsum := Complex.reCLM.hasSum (hasSum_schurSpec_mul hs (hasAnalyticRadius_star hs))
  have hlhs :
      (fun μ : YoungDiagram ↦ Complex.reCLM (schurSpec μ s * schurSpec μ (fun m ↦ star (s m)))) =
        fun μ : YoungDiagram ↦ ‖schurSpec μ s‖ ^ 2 := by
    ext μ
    rw [Complex.reCLM_apply, schurSpec_star, RCLike.star_def, RCLike.mul_conj]
    norm_cast
  have hrhs : Complex.reCLM (zPartFn s fun m ↦ star (s m)) =
      Real.exp (∑' m : ℕ+, (m : ℝ) * ‖s m‖ ^ 2) := by
    have hz : zPartFn s (fun m ↦ star (s m)) =
        ((Real.exp (∑' m : ℕ+, (m : ℝ) * ‖s m‖ ^ 2) : ℝ) : ℂ) := by
      rw [zPartFn_def, Complex.ofReal_exp]
      congr 1
      rw [show (fun n : ℕ+ ↦ (n : ℂ) * s n * star (s n)) =
          fun n : ℕ+ ↦ (((n : ℝ) * ‖s n‖ ^ 2 : ℝ) : ℂ) by
        ext n; rw [mul_assoc, RCLike.star_def, RCLike.mul_conj]; push_cast; rfl,
        Complex.ofReal_tsum]
    rw [Complex.reCLM_apply, hz, Complex.ofReal_re]
  rw [hlhs, hrhs] at hsum
  exact hsum.tsum_eq

private lemma tauFn_eq_tsum_schurSpec {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ) (n : ℤ) :
    tauFn n t t' σ =
      ∑' μ : YoungDiagram, schurSpec μ t * schurSpec μ t' * (schurMultStat σ n μ : ℂ) := by
  rw [tauFn_eq_zPartFn_mul_tsum_schurWeight ht ht' hσ n, ← tsum_mul_left]
  refine tsum_congr fun μ ↦ ?_
  rw [schurWeight_def]
  calc zPartFn t t' * ((zPartFn t t')⁻¹ * schurSpec μ t * schurSpec μ t' *
          (schurMultStat σ n μ : ℂ))
      = (zPartFn t t' * (zPartFn t t')⁻¹) *
          (schurSpec μ t * schurSpec μ t' * (schurMultStat σ n μ : ℂ)) := by ring
    _ = schurSpec μ t * schurSpec μ t' * (schurMultStat σ n μ : ℂ) := by
        rw [mul_inv_cancel₀ (zPartFn_ne_zero t t'), one_mul]

/-- Entire analyticity of $w \mapsto \tau_n(t[k \mapsto w], t'; \sigma)$ on $\mathbb{C}$. -/
theorem analyticOnNhd_tauFn_update_left
    {t t' : ParamSeq} {R₁ R₂ : ℝ} (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ) (n : ℤ) (k : ℕ+) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ tauFn n (Function.update t k w) t' σ) Set.univ := by
  obtain ⟨r, hr1, hrR₁⟩ := exists_between ht.1
  have hr0 : 0 < r := by linarith
  have hscaled_t : HasAnalyticRadius (scaleParam (r : ℂ) t) (R₁ / r) :=
    hasAnalyticRadius_scaleParam ht hr1 hrR₁
  have hsum_t_scaled : Summable (fun m : ℕ+ ↦ (m : ℝ) * ‖scaleParam (r : ℂ) t m‖ ^ 2) :=
    (summable_mul_norm_of_hasAnalyticRadius hscaled_t hscaled_t).congr fun m ↦ by ring
  have hsum_t'_sq := summable_norm_schurSpec_sq ht'
  let C' : ℝ := Real.sqrt (∑' μ : YoungDiagram, ‖schurSpec μ t'‖ ^ 2)
  have hC'_nn : 0 ≤ C' := Real.sqrt_nonneg _
  have ht'_bd (μ : YoungDiagram) : ‖schurSpec μ t'‖ ≤ C' := by
    have hsq : ‖schurSpec μ t'‖ ^ 2 ≤ ∑' ν : YoungDiagram, ‖schurSpec ν t'‖ ^ 2 :=
      hsum_t'_sq.le_tsum μ fun _ _ ↦ sq_nonneg _
    rw [← Real.sqrt_sq (norm_nonneg (schurSpec μ t'))]
    exact Real.sqrt_le_sqrt hsq
  have hball_diff : ∀ M : ℝ, 0 < M →
      DifferentiableOn ℂ (fun w : ℂ ↦ tauFn n (Function.update t k w) t' σ) (ball 0 M) := by
    intro M _
    let AM : ℝ := (∑' m : ℕ+, (m : ℝ) * ‖scaleParam (r : ℂ) t m‖ ^ 2) +
        (k : ℝ) * ‖(r : ℂ) ^ (k : ℕ)‖ ^ 2 * M ^ 2
    let CM : ℝ := Real.exp (AM / 2)
    have hCM_nn : 0 ≤ CM := (Real.exp_pos _).le
    have hCM_sq : CM ^ 2 = Real.exp AM := by
      dsimp only [CM]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have hmaj_sum : Summable (fun μ : YoungDiagram ↦ (CM * C') * (r⁻¹) ^ μ.card) :=
      (summable_pow_card_youngDiagram (inv_nonneg.mpr hr0.le) (inv_lt_one_of_one_lt₀ hr1)).mul_left
        (CM * C')
    let F : YoungDiagram → ℂ → ℂ := fun μ w ↦
      schurSpec μ (Function.update t k w) * schurSpec μ t' * (schurMultStat σ n μ : ℂ)
    have hF_bd : ∀ (μ : YoungDiagram), ∀ w ∈ ball (0 : ℂ) M,
        ‖F μ w‖ ≤ (CM * C') * (r⁻¹) ^ μ.card := by
      intro μ w hw
      rw [mem_ball, dist_zero_right] at hw
      have htw_rad := hasAnalyticRadius_update ht k w
      have hsw_rad := hasAnalyticRadius_scaleParam htw_rad hr1 hrR₁
      have hsum_w : Summable (fun m : ℕ+ ↦
          (m : ℝ) * ‖scaleParam (r : ℂ) (Function.update t k w) m‖ ^ 2) :=
        (summable_mul_norm_of_hasAnalyticRadius hsw_rad hsw_rad).congr fun m ↦ by ring
      have hfin_k : Summable (fun m : ℕ+ ↦
          if m = k then (k : ℝ) * ‖(r : ℂ) ^ (k : ℕ)‖ ^ 2 * M ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := {k}) fun m hm ↦ by
          rw [Finset.mem_singleton] at hm
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hm
      have hsum_AM : (∑' m : ℕ+,
          (m : ℝ) * ‖scaleParam (r : ℂ) (Function.update t k w) m‖ ^ 2) ≤ AM := by
        have hts_fin : (∑' m : ℕ+,
            if m = k then (k : ℝ) * ‖(r : ℂ) ^ (k : ℕ)‖ ^ 2 * M ^ 2 else 0) =
            (k : ℝ) * ‖(r : ℂ) ^ (k : ℕ)‖ ^ 2 * M ^ 2 :=
          tsum_ite_eq k _
        rw [show AM = (∑' m : ℕ+, (m : ℝ) * ‖scaleParam (r : ℂ) t m‖ ^ 2) +
            ∑' m : ℕ+, if m = k then (k : ℝ) * ‖(r : ℂ) ^ (k : ℕ)‖ ^ 2 * M ^ 2 else 0
            by rw [hts_fin], ← hsum_t_scaled.tsum_add hfin_k]
        refine hsum_w.tsum_le_tsum (fun m ↦ ?_) (hsum_t_scaled.add hfin_k)
        by_cases hmk : m = k
        · subst hmk
          simp only [scaleParam_apply, Function.update_self, norm_mul, mul_pow, ↓reduceIte]
          have h1 : (m : ℝ) * (‖(r : ℂ) ^ (m : ℕ)‖ ^ 2 * ‖w‖ ^ 2) ≤
              (m : ℝ) * ‖(r : ℂ) ^ (m : ℕ)‖ ^ 2 * M ^ 2 := by
            have hw2 : ‖w‖ ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [norm_nonneg w]) hw.le
            nlinarith [show 0 ≤ (m : ℝ) * ‖(r : ℂ) ^ (m : ℕ)‖ ^ 2 by positivity]
          linarith [show 0 ≤ (m : ℝ) * (‖(r : ℂ) ^ (m : ℕ)‖ ^ 2 * ‖t m‖ ^ 2) by positivity]
        · simp only [scaleParam_apply, Function.update_of_ne hmk, hmk, ↓reduceIte, add_zero, le_rfl]
      have hspec_sq : ‖schurSpec μ (scaleParam (r : ℂ) (Function.update t k w))‖ ^ 2 ≤ CM ^ 2 := by
        calc ‖schurSpec μ (scaleParam (r : ℂ) (Function.update t k w))‖ ^ 2
            ≤ ∑' ν : YoungDiagram, ‖schurSpec ν (scaleParam (r : ℂ) (Function.update t k w))‖ ^ 2 :=
              (summable_norm_schurSpec_sq hsw_rad).le_tsum μ fun _ _ ↦ sq_nonneg _
          _ = Real.exp (∑' m : ℕ+,
                (m : ℝ) * ‖scaleParam (r : ℂ) (Function.update t k w) m‖ ^ 2) :=
              norm_schurSpec_sq_tsum hsw_rad
          _ ≤ Real.exp AM := Real.exp_le_exp.mpr hsum_AM
          _ = CM ^ 2 := hCM_sq.symm
      have hspec_scaled :
          ‖schurSpec μ (scaleParam (r : ℂ) (Function.update t k w))‖ ≤ CM := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hCM_nn]
        exact Real.sqrt_le_sqrt hspec_sq
      have hspec_w : ‖schurSpec μ (Function.update t k w)‖ ≤ CM * (r⁻¹) ^ μ.card := by
        have hsc := congrArg norm (schurSpec_scaleParam μ (r : ℂ) (Function.update t k w))
        rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le] at hsc
        calc ‖schurSpec μ (Function.update t k w)‖
            = (r⁻¹) ^ μ.card * (r ^ μ.card * ‖schurSpec μ (Function.update t k w)‖) := by
              rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr0.ne'), one_mul]
          _ = (r⁻¹) ^ μ.card * ‖schurSpec μ (scaleParam (r : ℂ) (Function.update t k w))‖ := by
              rw [← hsc]
          _ ≤ (r⁻¹) ^ μ.card * CM := mul_le_mul_of_nonneg_left hspec_scaled (by positivity)
          _ = CM * (r⁻¹) ^ μ.card := by ring
      have hstat_bd : ‖(schurMultStat σ n μ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (schurMultStat_mem_Icc hσ n μ).1]
        exact (schurMultStat_mem_Icc hσ n μ).2
      dsimp only [F]
      rw [norm_mul, norm_mul]
      calc ‖schurSpec μ (Function.update t k w)‖ * ‖schurSpec μ t'‖ *
              ‖(schurMultStat σ n μ : ℂ)‖
          ≤ (CM * (r⁻¹) ^ μ.card) * C' * 1 := by
            gcongr
            exact ht'_bd μ
        _ = (CM * C') * (r⁻¹) ^ μ.card := by ring
    have htu := tendstoUniformlyOn_tsum hmaj_sum hF_bd
    have hdiff_tsum : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' μ : YoungDiagram, F μ w) (ball 0 M) :=
      htu.differentiableOn (Eventually.of_forall fun s ↦ (Differentiable.fun_sum fun μ _ ↦
        ((differentiable_schurSpec_update t k μ).mul_const (schurSpec μ t')).mul_const
          (schurMultStat σ n μ : ℂ)).differentiableOn) isOpen_ball
    refine hdiff_tsum.congr fun w _ ↦ ?_
    exact tauFn_eq_tsum_schurSpec (hasAnalyticRadius_update ht k w) ht' hσ n
  intro w₀ _
  have hM : 0 < ‖w₀‖ + 1 := by positivity
  have hw₀ : w₀ ∈ ball (0 : ℂ) (‖w₀‖ + 1) := by
    rw [mem_ball, dist_zero_right]; linarith
  exact ((hball_diff (‖w₀‖ + 1) hM).analyticOnNhd isOpen_ball) w₀ hw₀

/-- Entire analyticity of $w \mapsto \tau_n(t, t'[k \mapsto w]; \sigma)$ on $\mathbb{C}$. -/
theorem analyticOnNhd_tauFn_update_right
    {t t' : ParamSeq} {R₁ R₂ : ℝ} (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ) (n : ℤ) (k : ℕ+) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ tauFn n t (Function.update t' k w) σ) Set.univ := by
  have heq : (fun w : ℂ ↦ tauFn n t (Function.update t' k w) σ) =
      fun w : ℂ ↦ tauFn n (Function.update t' k w) t σ := by
    ext w
    have htw_rad := hasAnalyticRadius_update ht' k w
    rw [tauFn_eq_tsum_schurSpec ht htw_rad hσ n, tauFn_eq_tsum_schurSpec htw_rad ht hσ n]
    refine tsum_congr fun μ ↦ by ring
  rw [heq]
  exact analyticOnNhd_tauFn_update_left ht' ht hσ n k

end Papers.arxiv_2403_18141
