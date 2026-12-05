module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "Spectral
   Representation and Simulation of Fractional Brownian Motion", arXiv:2412.12207 (v1),
   https://arxiv.org/abs/2412.12207, DOI: https://doi.org/10.3390/computation13010019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
public import Papers.arxiv_2412_12207.FbmKernel

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Transform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Covariance Identity and Hypergeometric Representation of the fBm Volterra Kernel

Formalizes the remaining Section 2 (`\label{secFBM}`) identities of Rybakov's paper on the
spectral representation of fractional Brownian motion under standard Lean axioms:

* Strict positivity `fbmKernel_pos` of `fbmKernel H t τ` on `0 < τ < t` for all `H ∈ (0, 1)`.
* Covariance identity `\label{eqFBMCov}` for all `H ∈ (0, 1)`:
  `integral_fbmKernel_mul_eq_fbmCov`, `integral_fbmKernel_mul_timeMeasure`, and exact $L^2$
  norms `integral_fbmKernel_sq_Ioo` and `integral_fbmKernel_sq_prod`.
* Full-domain hypergeometric representation `fbmKernel_eq_hypergeometric` and
  `fbmKernel_eq_hypergeometric_constB` of `fbmKernel H t τ` on all `0 < τ < t` via the Pfaff
  analytic continuation `Real.ordinaryHypergeometricPfaff` (with power-series corollary
  `fbmKernel_eq_hypergeometric_series` on `0 < τ < t < 2 * τ`) and the repaired normalization
  factor `1 / Real.Gamma (H + 1 / 2)`.
* Counterexample `fbmKernel_hypergeometric_printed_false` disproving the printed Section 2 formula
  that omits the `1 / Real.Gamma (H + 1 / 2)` factor.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2412_12207

/-! ### Elementary Beta, power, interval-splitting, and Möbius–Beta integral helpers -/

section MobiusBetaHelpers

private lemma mul_rpow_rpow {x p q : ℝ} (hx : 0 < x) :
    x * x ^ p * x ^ q = x ^ (1 + p + q) := by
  calc x * x ^ p * x ^ q
      = x ^ (1 : ℝ) * x ^ p * x ^ q := by rw [Real.rpow_one]
    _ = x ^ (1 + p + q) := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]

private lemma restrict_Ioo_split {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (volume.restrict (Ioo a c)) = volume.restrict (Ioo a b) + volume.restrict (Ioo b c) := by
  have h1 : Ioo a b ∪ {b} ∪ Ioo b c = Ioo a c := by
    ext x; constructor
    · rintro ((hx | rfl) | hx)
      · exact ⟨hx.1, hx.2.trans hbc⟩
      · exact ⟨hab, hbc⟩
      · exact ⟨hab.trans hx.1, hx.2⟩
    · intro hx; rcases lt_trichotomy x b with hxb | rfl | hbx
      · exact Or.inl (Or.inl ⟨hx.1, hxb⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hbx, hx.2⟩
  have hunion : (Ioo a b ∪ Ioo b c : Set ℝ) =ᵐ[volume] Ioo a c := by
    rw [← h1, ae_eq_set]
    constructor
    · have : ((Ioo a b ∪ Ioo b c) \ (Ioo a b ∪ {b} ∪ Ioo b c)) = ∅ := by
        ext x
        simp only [Set.mem_sdiff, mem_union, mem_empty_iff_false, iff_false]
        tauto
      rw [this, measure_empty]
    · have : ((Ioo a b ∪ {b} ∪ Ioo b c) \ (Ioo a b ∪ Ioo b c)) ⊆ {b} := by
        intro x hx
        simp only [Set.mem_sdiff, mem_singleton_iff] at hx ⊢
        rcases hx.1 with (h | rfl) | h
        · exact absurd (Or.inl h) hx.2
        · rfl
        · exact absurd (Or.inr h) hx.2
      exact measure_mono_null this Real.volume_singleton
  have hdisj : Disjoint (Ioo a b) (Ioo b c) :=
    disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_gt h₁.2 h₂.1
  rw [← Measure.restrict_congr_set hunion, Measure.restrict_union hdisj measurableSet_Ioo]

private lemma lintegral_Ioo_left_eq_ite {a b c : ℝ} (hab : a ≤ b) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo b c, f x = ∫⁻ x in Ioo a c, if b < x then f x else 0 := by
  rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hab),
    ← lintegral_indicator measurableSet_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  by_cases hbx : b < x
  · simp only [indicator_of_mem (show x ∈ Ioo b c from ⟨hbx, hx.2⟩), hbx, ↓reduceIte]
  · simp only [indicator_of_notMem (show x ∉ Ioo b c from fun h ↦ hbx h.1), hbx, ↓reduceIte]

private lemma lintegral_Ioo_right_eq_ite {a b c : ℝ} (hbc : b ≤ c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo a b, f x = ∫⁻ x in Ioo a c, if x < b then f x else 0 := by
  rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hbc),
    ← lintegral_indicator measurableSet_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  by_cases hxb : x < b
  · simp only [indicator_of_mem (show x ∈ Ioo a b from ⟨hx.1, hxb⟩), hxb, ↓reduceIte]
  · simp only [indicator_of_notMem (show x ∉ Ioo a b from fun h ↦ hxb h.2), hxb, ↓reduceIte]

private lemma integral_Ioo_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ z in Ioo (0 : ℝ) 1, z ^ (a - 1) * (1 - z) ^ (b - 1) = beta a b := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact TauCeti.integral_rpow_mul_one_sub_rpow ha hb

private lemma lintegral_Ioo_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (z ^ (a - 1) * (1 - z) ^ (b - 1)) =
      ENNReal.ofReal (beta a b) := by
  have hint : IntegrableOn (fun z : ℝ ↦ z ^ (a - 1) * (1 - z) ^ (b - 1)) (Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun z : ℝ ↦ z ^ (a - 1) * (1 - z) ^ (b - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact mul_nonneg (Real.rpow_nonneg hz.1.le _) (Real.rpow_nonneg (sub_pos.mpr hz.2).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioo_beta ha hb]

private lemma integrableOn_Ioo_sub_left_rpow {a b p : ℝ} (hab : a < b) (hp : 0 < p) :
    IntegrableOn (fun u : ℝ ↦ (b - u) ^ (p - 1)) (Ioo a b) := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
  have h : IntervalIntegrable (fun w : ℝ ↦ w ^ (p - 1)) volume (b - b) (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  simpa using (h.comp_sub_left b).symm

private lemma integral_Ioo_sub_left_rpow {a b p : ℝ} (hab : a < b) (hp : 0 < p) :
    ∫ u in Ioo a b, (b - u) ^ (p - 1) = (b - a) ^ p / p := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_comp_sub_left (fun w : ℝ ↦ w ^ (p - 1)) b, sub_self,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]

private lemma lintegral_Ioo_sub_left_rpow {a b p : ℝ} (hab : a < b) (hp : 0 < p) :
    ∫⁻ u in Ioo a b, ENNReal.ofReal ((b - u) ^ (p - 1)) = ENNReal.ofReal ((b - a) ^ p / p) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] fun u : ℝ ↦ (b - u) ^ (p - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact Real.rpow_nonneg (sub_pos.mpr hu.2).le _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioo_sub_left_rpow hab hp) hnn,
    integral_Ioo_sub_left_rpow hab hp]

private lemma integrableOn_Ioo_sub_right_rpow {a b p : ℝ} (hab : a < b) (hp : 0 < p) :
    IntegrableOn (fun u : ℝ ↦ (u - a) ^ (p - 1)) (Ioo a b) := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
  have h : IntervalIntegrable (fun w : ℝ ↦ w ^ (p - 1)) volume (a - a) (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  simpa using h.comp_sub_right a

private lemma integral_Ioo_sub_right_rpow {a b p : ℝ} (hab : a < b) (hp : 0 < p) :
    ∫ u in Ioo a b, (u - a) ^ (p - 1) = (b - a) ^ p / p := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_comp_sub_right (fun w : ℝ ↦ w ^ (p - 1)) a, sub_self,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]

private lemma lintegral_Ioo_sub_right_rpow {a b p : ℝ} (hab : a < b) (hp : 0 < p) :
    ∫⁻ u in Ioo a b, ENNReal.ofReal ((u - a) ^ (p - 1)) = ENNReal.ofReal ((b - a) ^ p / p) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] fun u : ℝ ↦ (u - a) ^ (p - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact Real.rpow_nonneg (sub_pos.mpr hu.1).le _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioo_sub_right_rpow hab hp) hnn,
    integral_Ioo_sub_right_rpow hab hp]

private lemma integrableOn_Ioo_sub_const_rpow {t τ p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    IntegrableOn (fun v : ℝ ↦ (τ - v) ^ (p - 1)) (Ioo 0 t) := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  have h : IntervalIntegrable (fun w : ℝ ↦ w ^ (p - 1)) volume (τ - t) (τ - 0) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  simpa using (h.comp_sub_left τ).symm

private lemma integral_Ioo_sub_const_rpow {t τ p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    ∫ v in Ioo (0 : ℝ) t, (τ - v) ^ (p - 1) = (τ ^ p - (τ - t) ^ p) / p := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_comp_sub_left (fun w : ℝ ↦ w ^ (p - 1)) τ, sub_zero,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel]

private lemma lintegral_Ioo_sub_const_rpow {t τ p : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (hp : 0 < p) :
    ∫⁻ v in Ioo (0 : ℝ) t, ENNReal.ofReal ((τ - v) ^ (p - 1)) =
      ENNReal.ofReal ((τ ^ p - (τ - t) ^ p) / p) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) t)] fun v : ℝ ↦ (τ - v) ^ (p - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact Real.rpow_nonneg (by linarith [hv.2] : 0 ≤ τ - v) _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioo_sub_const_rpow ht hp) hnn,
    integral_Ioo_sub_const_rpow ht hp]

/-- Shared Möbius–Beta identity for `a, b > 0` and `0 < u < v` in Lebesgue (`lintegral`) form. -/
private lemma lintegral_mobius_beta {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (huv : u < v) :
    ∫⁻ θ in Ioo (0 : ℝ) u,
        ENNReal.ofReal (θ ^ (a - 1) * (u - θ) ^ (b - 1) * (v - θ) ^ (-(a + b))) =
      ENNReal.ofReal (u ^ (a + b - 1) * v ^ (-b) * (v - u) ^ (-a) * beta a b) := by
  have hv : 0 < v := hu.trans huv
  have hvu : 0 < v - u := sub_pos.mpr huv
  let f : ℝ → ℝ := fun z ↦ u * v * z / (v - u + u * z)
  let f' : ℝ → ℝ := fun z ↦ u * v * (v - u) / (v - u + u * z) ^ 2
  have hden : ∀ z ∈ Ioo (0 : ℝ) 1, 0 < v - u + u * z := fun z hz ↦ by
    have : 0 < u * z := mul_pos hu hz.1
    linarith
  have hf_img : f '' Ioo (0 : ℝ) 1 = Ioo 0 u := by
    ext θ; constructor
    · rintro ⟨z, hz, rfl⟩
      have hd := hden z hz
      refine ⟨div_pos (mul_pos (mul_pos hu hv) hz.1) hd, ?_⟩
      rw [div_lt_iff₀ hd]
      have h1 : 0 < u * (v - u) * (1 - z) := mul_pos (mul_pos hu hvu) (sub_pos.mpr hz.2)
      nlinarith
    · intro hθ
      have hvθ : 0 < v - θ := by linarith [hθ.2]
      refine ⟨θ * (v - u) / (u * (v - θ)), ⟨?_, ?_⟩, ?_⟩
      · exact div_pos (mul_pos hθ.1 hvu) (mul_pos hu hvθ)
      · rw [div_lt_one (mul_pos hu hvθ)]
        have : 0 < v * (u - θ) := mul_pos hv (sub_pos.mpr hθ.2)
        nlinarith
      · dsimp only [f]
        have hden' : v - u + u * (θ * (v - u) / (u * (v - θ))) = v * (v - u) / (v - θ) := by
          field_simp [hu.ne', hvθ.ne']; ring
        rw [hden']
        field_simp [hu.ne', hv.ne', hvu.ne', hvθ.ne']
  have hf_deriv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt f (f' z) (Ioo 0 1) z := by
    intro z hz
    have hd : v - u + u * z ≠ 0 := (hden z hz).ne'
    have hnum : HasDerivAt (fun x : ℝ ↦ u * v * x) (u * v) z := by
      simpa using (hasDerivAt_id z).const_mul (u * v)
    have hdenom : HasDerivAt (fun x : ℝ ↦ v - u + u * x) u z := by
      simpa using ((hasDerivAt_id z).const_mul u).const_add (v - u)
    have hq := hnum.div hdenom hd
    have hval : (u * v * (v - u + u * z) - u * v * z * u) / (v - u + u * z) ^ 2 = f' z := by
      dsimp only [f']; congr 1; ring
    rw [hval] at hq
    exact hq.hasDerivWithinAt
  have hf_inj : InjOn f (Ioo (0 : ℝ) 1) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hd₁ : v - u + u * z₁ ≠ 0 := (hden z₁ hz₁).ne'
    have hd₂ : v - u + u * z₂ ≠ 0 := (hden z₂ hz₂).ne'
    dsimp only [f] at hEq
    rw [div_eq_div_iff hd₁ hd₂] at hEq
    have hprod : u * v * (v - u) * (z₁ - z₂) = 0 := by nlinarith
    have hc : u * v * (v - u) ≠ 0 := (mul_pos (mul_pos hu hv) hvu).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hc)
  rw [← hf_img, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hf_deriv hf_inj]
  have hC_nn : 0 ≤ u ^ (a + b - 1) * v ^ (-b) * (v - u) ^ (-a) := by positivity
  have hcongr : ∀ z ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal |f' z| *
        ENNReal.ofReal (f z ^ (a - 1) * (u - f z) ^ (b - 1) * (v - f z) ^ (-(a + b))) =
      ENNReal.ofReal (u ^ (a + b - 1) * v ^ (-b) * (v - u) ^ (-a)) *
        ENNReal.ofReal (z ^ (a - 1) * (1 - z) ^ (b - 1)) := by
    intro z hz
    have hd : 0 < v - u + u * z := hden z hz
    have hz1 : 0 < 1 - z := sub_pos.mpr hz.2
    have hf'_pos : 0 < f' z := div_pos (mul_pos (mul_pos hu hv) hvu) (sq_pos_of_pos hd)
    rw [abs_of_pos hf'_pos, ← ENNReal.ofReal_mul hf'_pos.le, ← ENNReal.ofReal_mul hC_nn]
    congr 1
    set D : ℝ := v - u + u * z
    have hD_pos : 0 < D := hd
    have hfz : f z = u * v * z / D := rfl
    have huf : u - f z = u * (v - u) * (1 - z) / D := by
      dsimp only [f, D]
      rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hD_pos.ne']
      ring
    have hvf : v - f z = v * (v - u) / D := by
      dsimp only [f, D]
      rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hD_pos.ne']
      ring
    rw [hfz, huf, hvf]
    rw [Real.div_rpow (mul_nonneg (mul_nonneg hu.le hv.le) hz.1.le) hD_pos.le,
      Real.div_rpow (mul_nonneg (mul_nonneg hu.le hvu.le) hz1.le) hD_pos.le,
      Real.div_rpow (mul_nonneg hv.le hvu.le) hD_pos.le]
    rw [Real.mul_rpow (mul_nonneg hu.le hv.le) hz.1.le, Real.mul_rpow hu.le hv.le,
      Real.mul_rpow (mul_nonneg hu.le hvu.le) hz1.le, Real.mul_rpow hu.le hvu.le,
      Real.mul_rpow hv.le hvu.le]
    have hD_pow : (D ^ 2)⁻¹ * (D ^ (a - 1))⁻¹ * (D ^ (b - 1))⁻¹ * (D ^ (-(a + b)))⁻¹ = 1 := by
      rw [← Real.rpow_natCast D 2, ← Real.rpow_neg hD_pos.le, ← Real.rpow_neg hD_pos.le,
        ← Real.rpow_neg hD_pos.le, ← Real.rpow_neg hD_pos.le, ← Real.rpow_add hD_pos,
        ← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]
      have hexp : -((2 : ℕ) : ℝ) + -(a - 1) + -(b - 1) + -(-(a + b)) = 0 := by norm_num; ring
      rw [hexp, Real.rpow_zero]
    have hu_pow : u * u ^ (a - 1) * u ^ (b - 1) = u ^ (a + b - 1) := by
      rw [mul_rpow_rpow hu]; congr 1; ring
    have hv_pow : v * v ^ (a - 1) * v ^ (-(a + b)) = v ^ (-b) := by
      rw [mul_rpow_rpow hv]; congr 1; ring
    have hvu_pow : (v - u) * (v - u) ^ (b - 1) * (v - u) ^ (-(a + b)) = (v - u) ^ (-a) := by
      rw [mul_rpow_rpow hvu]; congr 1; ring
    calc f' z * (u ^ (a - 1) * v ^ (a - 1) * z ^ (a - 1) / D ^ (a - 1) *
            (u ^ (b - 1) * (v - u) ^ (b - 1) * (1 - z) ^ (b - 1) / D ^ (b - 1)) *
            (v ^ (-(a + b)) * (v - u) ^ (-(a + b)) / D ^ (-(a + b))))
        = (u * u ^ (a - 1) * u ^ (b - 1)) * (v * v ^ (a - 1) * v ^ (-(a + b))) *
            ((v - u) * (v - u) ^ (b - 1) * (v - u) ^ (-(a + b))) *
            ((D ^ 2)⁻¹ * (D ^ (a - 1))⁻¹ * (D ^ (b - 1))⁻¹ * (D ^ (-(a + b)))⁻¹) *
            (z ^ (a - 1) * (1 - z) ^ (b - 1)) := by
          dsimp only [f', D]; ring
      _ = u ^ (a + b - 1) * v ^ (-b) * (v - u) ^ (-a) * (z ^ (a - 1) * (1 - z) ^ (b - 1)) := by
          rw [hu_pow, hv_pow, hvu_pow, hD_pow, mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_Ioo_beta ha hb, ← ENNReal.ofReal_mul hC_nn]

/-- Symmetric consequence of `lintegral_mobius_beta`: for `a, b > 0` and `0 < u, v` with `u ≠ v`,
`u^b v^b ∫⁻ θ in (0, min u v), θ^(a-1) (u - θ)^(b-1) (v - θ)^(b-1)` equals
`β(a, b) |u - v|^(-a)` whenever `a + b = 1 - b` (i.e. `-(a + b) = b - 1`). -/
private lemma lintegral_mobius_beta_pair {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + 2 * b = 1) (hu : 0 < u) (hv : 0 < v) (huv : u < v) :
    ENNReal.ofReal (u ^ b * v ^ b) *
      ∫⁻ θ in Ioo (0 : ℝ) u,
        ENNReal.ofReal (θ ^ (a - 1) * (u - θ) ^ (b - 1) * (v - θ) ^ (b - 1)) =
      ENNReal.ofReal (beta a b) * ENNReal.ofReal ((v - u) ^ (-a)) := by
  have hbeta_pos : 0 < beta a b := by
    rw [beta]
    have := Real.Gamma_pos_of_pos ha; have := Real.Gamma_pos_of_pos hb
    have := Real.Gamma_pos_of_pos (by linarith : 0 < a + b); positivity
  have hexp : b - 1 = -(a + b) := by linarith
  have hcongr : ∫⁻ θ in Ioo (0 : ℝ) u,
        ENNReal.ofReal (θ ^ (a - 1) * (u - θ) ^ (b - 1) * (v - θ) ^ (b - 1)) =
      ∫⁻ θ in Ioo (0 : ℝ) u,
        ENNReal.ofReal (θ ^ (a - 1) * (u - θ) ^ (b - 1) * (v - θ) ^ (-(a + b))) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [← hexp]
  rw [hcongr, lintegral_mobius_beta ha hb hu huv,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg hv.le _)),
    ← ENNReal.ofReal_mul hbeta_pos.le]
  congr 1
  have hu1 : u ^ b * u ^ (a + b - 1) = 1 := by
    rw [← Real.rpow_add hu, show b + (a + b - 1) = 0 by linarith, Real.rpow_zero]
  have hv1 : v ^ b * v ^ (-b) = 1 := by
    rw [← Real.rpow_add hv, add_neg_cancel, Real.rpow_zero]
  calc u ^ b * v ^ b * (u ^ (a + b - 1) * v ^ (-b) * (v - u) ^ (-a) * beta a b)
      = (u ^ b * u ^ (a + b - 1)) * (v ^ b * v ^ (-b)) * (beta a b * (v - u) ^ (-a)) := by ring
    _ = beta a b * (v - u) ^ (-a) := by rw [hu1, hv1, one_mul, one_mul]

/-- Scale-invariant inner Beta integral
`∫⁻ v in (a, b), (b - v)^(p - 1) * (v - a)^(-p) = β(1 - p, p)` for `0 < p < 1` and `a < b`. -/
private lemma lintegral_Ioo_beta_const {a b p : ℝ} (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1) :
    ∫⁻ v in Ioo a b, ENNReal.ofReal ((b - v) ^ (p - 1) * (v - a) ^ (-p)) =
      ENNReal.ofReal (beta (1 - p) p) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let f : ℝ → ℝ := fun s ↦ a + (b - a) * s
  have hf_img : f '' Ioo (0 : ℝ) 1 = Ioo a b := by
    ext v; constructor
    · rintro ⟨s, hs, rfl⟩
      dsimp only [f]
      exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    · intro hv
      refine ⟨(v - a) / (b - a), ⟨div_pos (sub_pos.mpr hv.1) hba, ?_⟩, ?_⟩
      · rw [div_lt_one hba]; linarith [hv.2]
      · dsimp only [f]; field_simp [hba.ne']; ring
  have hf_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt f (b - a) (Ioo 0 1) s := fun s _ ↦ by
    simpa [f] using (((hasDerivAt_id s).const_mul (b - a)).const_add a).hasDerivWithinAt
  have hf_inj : InjOn f (Ioo (0 : ℝ) 1) := fun s₁ _ s₂ _ h ↦ by
    dsimp only [f] at h
    exact mul_left_cancel₀ hba.ne' (add_left_cancel h)
  rw [← hf_img, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hf_deriv hf_inj]
  have hcongr : ∀ s ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal |b - a| * ENNReal.ofReal ((b - f s) ^ (p - 1) * (f s - a) ^ (-p)) =
      ENNReal.ofReal (s ^ ((1 - p) - 1) * (1 - s) ^ (p - 1)) := by
    intro s hs
    rw [abs_of_pos hba, ← ENNReal.ofReal_mul hba.le]
    congr 1
    have hbf : b - f s = (b - a) * (1 - s) := by dsimp only [f]; ring
    have hfa : f s - a = (b - a) * s := by dsimp only [f]; ring
    rw [hbf, hfa, Real.mul_rpow hba.le (sub_pos.mpr hs.2).le, Real.mul_rpow hba.le hs.1.le]
    have hpow : (b - a) * (b - a) ^ (p - 1) * (b - a) ^ (-p) = 1 := by
      rw [mul_rpow_rpow hba, show (1 : ℝ) + (p - 1) + -p = 0 by ring, Real.rpow_zero]
    calc (b - a) * ((b - a) ^ (p - 1) * (1 - s) ^ (p - 1) * ((b - a) ^ (-p) * s ^ (-p)))
        = ((b - a) * (b - a) ^ (p - 1) * (b - a) ^ (-p)) * (s ^ (-p) * (1 - s) ^ (p - 1)) := by
          ring
      _ = s ^ ((1 - p) - 1) * (1 - s) ^ (p - 1) := by
          rw [hpow, one_mul, show (1 - p) - 1 = -p by ring]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
  exact lintegral_Ioo_beta (by linarith) hp0

/-- Integrability of the inner Volterra integrand for `1 / 2 < H < 1` on `Ioo θ t`. -/
private lemma integrableOn_gt_half_inner {H t θ : ℝ} (hH0 : 1 / 2 < H)
    (hθ : 0 < θ) (hθt : θ < t) :
    IntegrableOn (fun u : ℝ ↦ u ^ (H - 1 / 2) * (u - θ) ^ (H - 3 / 2)) (Ioo θ t) := by
  have hdom : IntegrableOn (fun u : ℝ ↦ t ^ (H - 1 / 2) * (u - θ) ^ ((H - 1 / 2) - 1)) (Ioo θ t) :=
    (integrableOn_Ioo_sub_right_rpow hθt (by linarith)).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((measurable_id.pow_const _).mul
      ((measurable_id.sub_const _).pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu_pos : 0 < u := hθ.trans hu.1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _)
      (Real.rpow_nonneg (sub_pos.mpr hu.1).le _)),
      show (H - 1 / 2) - 1 = H - 3 / 2 by ring]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hu_pos.le hu.2.le (by linarith))
      (Real.rpow_nonneg (sub_pos.mpr hu.1).le _)

/-- Integrability of the inner Volterra integrand for `0 < H < 1 / 2` on `Ioo θ t`. -/
private lemma integrableOn_lt_half_inner {H t θ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hθ : 0 < θ) (hθt : θ < t) :
    IntegrableOn (fun u : ℝ ↦ (t - u) ^ (2 * H - 1) * u ^ (1 / 2 - H) * (u - θ) ^ (-1 / 2 - H))
      (Ioo θ t) := by
  have hbase : IntegrableOn (fun u : ℝ ↦ (t - u) ^ (2 * H - 1) * (u - θ) ^ (-1 / 2 - H))
      (Ioo θ t) := by
    have hdt : 0 < t - θ := sub_pos.mpr hθt
    let f : ℝ → ℝ := fun s ↦ θ + (t - θ) * s
    have hf_img : f '' Ioo (0 : ℝ) 1 = Ioo θ t := by
      ext u; constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨by dsimp only [f]; nlinarith [hs.1], by dsimp only [f]; nlinarith [hs.2]⟩
      · intro hu
        refine ⟨(u - θ) / (t - θ), ⟨div_pos (sub_pos.mpr hu.1) hdt, ?_⟩, ?_⟩
        · rw [div_lt_one hdt]; linarith [hu.2]
        · dsimp only [f]; field_simp [hdt.ne']; ring
    have hf_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt f (t - θ) (Ioo 0 1) s := fun s _ ↦ by
      simpa [f] using (((hasDerivAt_id s).const_mul (t - θ)).const_add θ).hasDerivWithinAt
    have hf_inj : InjOn f (Ioo (0 : ℝ) 1) := fun s₁ _ s₂ _ h ↦
      mul_left_cancel₀ hdt.ne' (add_left_cancel h)
    rw [← hf_img,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hf_deriv hf_inj]
    have hbeta : IntegrableOn (fun s : ℝ ↦ s ^ ((1 / 2 - H) - 1) * (1 - s) ^ (2 * H - 1))
        (Ioo 0 1) :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩
    refine IntegrableOn.congr_fun
      (hbeta.const_mul ((t - θ) * (t - θ) ^ (2 * H - 1) * (t - θ) ^ (-1 / 2 - H)))
      (fun s hs ↦ ?_) measurableSet_Ioo
    simp only [smul_eq_mul, abs_of_pos hdt, f,
      show t - (θ + (t - θ) * s) = (t - θ) * (1 - s) by ring,
      show θ + (t - θ) * s - θ = (t - θ) * s by ring,
      Real.mul_rpow hdt.le (sub_pos.mpr hs.2).le, Real.mul_rpow hdt.le hs.1.le,
      show (1 / 2 - H) - 1 = -1 / 2 - H by ring]
    ring
  refine (hbase.const_mul (t ^ (1 / 2 - H))).mono' ?_ ?_
  · exact ((((measurable_const.sub measurable_id).pow_const _).mul
      (measurable_id.pow_const _)).mul
      ((measurable_id.sub_const _).pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu_pos : 0 < u := hθ.trans hu.1
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
      (Real.rpow_nonneg hu_pos.le _)) (Real.rpow_nonneg (sub_pos.mpr hu.1).le _))]
    have hle : u ^ (1 / 2 - H) ≤ t ^ (1 / 2 - H) :=
      Real.rpow_le_rpow hu_pos.le hu.2.le (by linarith)
    have hnn : 0 ≤ (t - u) ^ (2 * H - 1) * (u - θ) ^ (-1 / 2 - H) :=
      mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
        (Real.rpow_nonneg (sub_pos.mpr hu.1).le _)
    calc (t - u) ^ (2 * H - 1) * u ^ (1 / 2 - H) * (u - θ) ^ (-1 / 2 - H)
        = u ^ (1 / 2 - H) * ((t - u) ^ (2 * H - 1) * (u - θ) ^ (-1 / 2 - H)) := by ring
      _ ≤ t ^ (1 / 2 - H) * ((t - u) ^ (2 * H - 1) * (u - θ) ^ (-1 / 2 - H)) :=
          mul_le_mul_of_nonneg_right hle hnn

/-- Strict positivity of `fbmKernel H t τ` for `0 < H < 1` and `0 < τ < t`. -/
theorem fbmKernel_pos {H t τ : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hτ : 0 < τ) (hτt : τ < t) :
    0 < fbmKernel H t τ := by
  have hA : 0 < fbmConstA H := fbmConstA_pos hH0 hH1
  rcases lt_trichotomy H (1 / 2) with hlt | rfl | hgt
  · rw [fbmKernel_of_lt_half hlt hτ hτt]
    have hG1 : 0 < Real.Gamma (2 * H) := Real.Gamma_pos_of_pos (by linarith)
    have hG2 : 0 < Real.Gamma (1 / 2 - H) := Real.Gamma_pos_of_pos (by linarith)
    have hpow : 0 < τ ^ (H - 1 / 2) := Real.rpow_pos_of_pos hτ _
    have hint : 0 < ∫ u in Ioo τ t,
        (t - u) ^ (2 * H - 1) * u ^ (1 / 2 - H) * (u - τ) ^ (-1 / 2 - H) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae _ (integrableOn_lt_half_inner hH0 hlt hτ hτt)]
      · have hsub : Ioo τ t ⊆ Function.support
            (fun u : ℝ ↦ (t - u) ^ (2 * H - 1) * u ^ (1 / 2 - H) * (u - τ) ^ (-1 / 2 - H)) := by
          intro u hu
          have h1 : 0 < (t - u) ^ (2 * H - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _
          have h2 : 0 < u ^ (1 / 2 - H) := Real.rpow_pos_of_pos (hτ.trans hu.1) _
          have h3 : 0 < (u - τ) ^ (-1 / 2 - H) := Real.rpow_pos_of_pos (sub_pos.mpr hu.1) _
          exact (mul_pos (mul_pos h1 h2) h3).ne'
        rw [inter_eq_right.mpr hsub, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hτt)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
          (Real.rpow_nonneg (hτ.trans hu.1).le _)) (Real.rpow_nonneg (sub_pos.mpr hu.1).le _)
    positivity
  · rw [fbmKernel_half hτ hτt]; exact zero_lt_one
  · rw [fbmKernel_of_gt_half hgt hτ hτt]
    have hG : 0 < Real.Gamma (H - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hpow : 0 < τ ^ (1 / 2 - H) := Real.rpow_pos_of_pos hτ _
    have hint : 0 < ∫ u in Ioo τ t, u ^ (H - 1 / 2) * (u - τ) ^ (H - 3 / 2) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae _ (integrableOn_gt_half_inner hgt hτ hτt)]
      · have hsub : Ioo τ t ⊆ Function.support
            (fun u : ℝ ↦ u ^ (H - 1 / 2) * (u - τ) ^ (H - 3 / 2)) := by
          intro u hu
          exact (mul_pos (Real.rpow_pos_of_pos (hτ.trans hu.1) _)
            (Real.rpow_pos_of_pos (sub_pos.mpr hu.1) _)).ne'
        rw [inter_eq_right.mpr hsub, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hτt)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact mul_nonneg (Real.rpow_nonneg (hτ.trans hu.1).le _)
          (Real.rpow_nonneg (sub_pos.mpr hu.1).le _)
    positivity

end MobiusBetaHelpers

/-! ### Section 2.5: Covariance identity `eqFBMCov` and exact `L²` norms -/

section CovarianceIdentity

/-- Covariance identity for `1 / 2 < H < 1` and `0 < t ≤ τ`. -/
private lemma integral_fbmKernel_mul_of_gt_half {H t τ : ℝ} (hH0 : 1 / 2 < H) (hH1 : H < 1)
    (ht : 0 < t) (htτ : t ≤ τ) :
    ∫ θ in Ioo 0 t, fbmKernel H t θ * fbmKernel H τ θ =
      (t ^ (2 * H) + τ ^ (2 * H) - (τ - t) ^ (2 * H)) / 2 := by
  have hH0' : 0 < H := by linarith
  have hmeas : AEStronglyMeasurable (fun θ : ℝ ↦ fbmKernel H t θ * fbmKernel H τ θ)
      (volume.restrict (Ioo 0 t)) :=
    (((fbmKernel_measurable hH0' hH1).comp (measurable_const.prodMk measurable_id)).mul
      ((fbmKernel_measurable hH0' hH1).comp (measurable_const.prodMk measurable_id)))
      |>.aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] fun θ : ℝ ↦ fbmKernel H t θ * fbmKernel H τ θ :=
    Filter.Eventually.of_forall fun θ ↦
      mul_nonneg (fbmKernel_nonneg hH0' hH1 t θ) (fbmKernel_nonneg hH0' hH1 τ θ)
  have hrhs_nn : 0 ≤ (t ^ (2 * H) + τ ^ (2 * H) - (τ - t) ^ (2 * H)) / 2 := by
    have hle : (τ - t) ^ (2 * H) ≤ τ ^ (2 * H) :=
      Real.rpow_le_rpow (sub_nonneg.mpr htτ) (sub_le_self τ ht.le) (by linarith)
    linarith [Real.rpow_nonneg ht.le (2 * H)]
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  suffices hlint : ∫⁻ θ in Ioo (0 : ℝ) t, ENNReal.ofReal (fbmKernel H t θ * fbmKernel H τ θ) =
      ENNReal.ofReal ((t ^ (2 * H) + τ ^ (2 * H) - (τ - t) ^ (2 * H)) / 2) by
    rw [hlint, ENNReal.toReal_ofReal hrhs_nn]
  set C : ℝ := fbmConstA H / Real.Gamma (H - 1 / 2)
  have hbeta_pos : 0 < beta (2 - 2 * H) (H - 1 / 2) := by
    rw [beta]
    have := Real.Gamma_pos_of_pos (by linarith : 0 < 2 - 2 * H)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < H - 1 / 2)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < (2 - 2 * H) + (H - 1 / 2))
    positivity
  have hC_sq : C ^ 2 * beta (2 - 2 * H) (H - 1 / 2) = H * (2 * H - 1) := by
    have hC_eq : C = fbmConstC H := by
      dsimp only [C]
      rw [fbmConstA_eq_constC_mul_gamma hH0 hH1,
        mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (by linarith)).ne']
    rw [hC_eq, fbmConstC_def, Real.sq_sqrt
      (div_nonneg (mul_nonneg hH0'.le (by linarith)) hbeta_pos.le)]
    exact div_mul_cancel₀ _ hbeta_pos.ne'
  let g : ℝ → ℝ → ℝ → ℝ≥0∞ := fun θ u v ↦
    if θ < u ∧ θ < v then
      ENNReal.ofReal (θ ^ (1 - 2 * H) * u ^ (H - 1 / 2) * v ^ (H - 1 / 2) *
        (u - θ) ^ (H - 3 / 2) * (v - θ) ^ (H - 3 / 2))
    else 0
  have hg_meas : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2) := by
    have hset : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.1.1 < p.1.2 ∧ p.1.1 < p.2} :=
      ((isOpen_lt (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)).inter
        (isOpen_lt (continuous_fst.comp continuous_fst) continuous_snd)).measurableSet
    refine Measurable.ite hset ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp
      ((((((measurable_fst.comp measurable_fst).pow_const _).mul
        ((measurable_snd.comp measurable_fst).pow_const _)).mul
        (measurable_snd.pow_const _)).mul
        (((measurable_snd.comp measurable_fst).sub
          (measurable_fst.comp measurable_fst)).pow_const _)).mul
        ((measurable_snd.sub (measurable_fst.comp measurable_fst)).pow_const _))
  have hstep1 : ∀ θ ∈ Ioo (0 : ℝ) t,
      ENNReal.ofReal (fbmKernel H t θ * fbmKernel H τ θ) =
        ENNReal.ofReal (C ^ 2) * ∫⁻ u in Ioo 0 t, ∫⁻ v in Ioo 0 τ, g θ u v := by
    intro θ hθ
    have hθτ : θ < τ := hθ.2.trans_le htτ
    rw [fbmKernel_of_gt_half hH0 hθ.1 hθ.2, fbmKernel_of_gt_half hH0 hθ.1 hθτ]
    have hpow_mul : θ ^ (1 / 2 - H) * θ ^ (1 / 2 - H) = θ ^ (1 - 2 * H) := by
      rw [← Real.rpow_add hθ.1]; congr 1; ring
    have hIu_nn : 0 ≤ ∫ u in Ioo θ t, u ^ (H - 1 / 2) * (u - θ) ^ (H - 3 / 2) :=
      setIntegral_nonneg measurableSet_Ioo fun u hu ↦
        mul_nonneg (Real.rpow_nonneg (hθ.1.trans hu.1).le _)
          (Real.rpow_nonneg (sub_pos.mpr hu.1).le _)
    have hrearr :
        (C * θ ^ (1 / 2 - H) * ∫ u in Ioo θ t, u ^ (H - 1 / 2) * (u - θ) ^ (H - 3 / 2)) *
        (C * θ ^ (1 / 2 - H) * ∫ v in Ioo θ τ, v ^ (H - 1 / 2) * (v - θ) ^ (H - 3 / 2)) =
        C ^ 2 * (θ ^ (1 - 2 * H) *
          (∫ u in Ioo θ t, u ^ (H - 1 / 2) * (u - θ) ^ (H - 3 / 2)) *
          (∫ v in Ioo θ τ, v ^ (H - 1 / 2) * (v - θ) ^ (H - 3 / 2))) := by
      rw [← hpow_mul]; ring
    rw [hrearr, ENNReal.ofReal_mul (sq_nonneg C),
      ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hθ.1.le _) hIu_nn),
      ENNReal.ofReal_mul (Real.rpow_nonneg hθ.1.le _)]
    congr 1
    have hIu : ENNReal.ofReal (∫ u in Ioo θ t, u ^ (H - 1 / 2) * (u - θ) ^ (H - 3 / 2)) =
        ∫⁻ u in Ioo 0 t, if θ < u then ENNReal.ofReal (u ^ (H - 1 / 2) * (u - θ) ^ (H - 3 / 2))
          else 0 := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_gt_half_inner hH0 hθ.1 hθ.2)]
      · exact lintegral_Ioo_left_eq_ite hθ.1.le _
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact mul_nonneg (Real.rpow_nonneg (hθ.1.trans hu.1).le _)
          (Real.rpow_nonneg (sub_pos.mpr hu.1).le _)
    have hIv : ENNReal.ofReal (∫ v in Ioo θ τ, v ^ (H - 1 / 2) * (v - θ) ^ (H - 3 / 2)) =
        ∫⁻ v in Ioo 0 τ, if θ < v then ENNReal.ofReal (v ^ (H - 1 / 2) * (v - θ) ^ (H - 3 / 2))
          else 0 := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_gt_half_inner hH0 hθ.1 hθτ)]
      · exact lintegral_Ioo_left_eq_ite hθ.1.le _
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        exact mul_nonneg (Real.rpow_nonneg (hθ.1.trans hv.1).le _)
          (Real.rpow_nonneg (sub_pos.mpr hv.1).le _)
    rw [hIu, hIv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_mul_const' _ _ (by rw [← hIv]; exact ENNReal.ofReal_ne_top)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    by_cases hθu : θ < u
    · simp only [hθu, ↓reduceIte]
      rw [← lintegral_const_mul' _ _
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
      by_cases hθv : θ < v
      · simp only [g, hθu, hθv, and_self, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hθ.1.le _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hθ.1.le _)
            (mul_nonneg (Real.rpow_nonneg (hθ.1.trans hθu).le _)
              (Real.rpow_nonneg (sub_pos.mpr hθu).le _)))]
        congr 1; ring
      · simp only [g, hθu, hθv, and_false, ↓reduceIte, mul_zero]
    · simp only [g, hθu, false_and, ↓reduceIte, mul_zero, zero_mul, lintegral_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioo hstep1,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap (hg_meas.lintegral_prod_right').aemeasurable]
  have hswap2 : ∀ u ∈ Ioo (0 : ℝ) t,
      ∫⁻ θ in Ioo 0 t, ∫⁻ v in Ioo 0 τ, g θ u v =
      ∫⁻ v in Ioo 0 τ, ∫⁻ θ in Ioo 0 t, g θ u v := fun u _ ↦
    lintegral_lintegral_swap
      (hg_meas.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
  rw [setLIntegral_congr_fun measurableSet_Ioo hswap2]
  have hpair_eval : ∀ u ∈ Ioo (0 : ℝ) t, ∀ v ∈ Ioo (0 : ℝ) τ, u ≠ v →
      ∫⁻ θ in Ioo 0 t, g θ u v =
        ENNReal.ofReal (beta (2 - 2 * H) (H - 1 / 2)) *
          ENNReal.ofReal (|v - u| ^ (2 * H - 2)) := by
    intro u hu v hv huv
    have hle_min : min u v ≤ t := (min_le_left u v).trans hu.2.le
    have hrest : ∫⁻ θ in Ioo 0 t, g θ u v =
        ENNReal.ofReal (u ^ (H - 1 / 2) * v ^ (H - 1 / 2)) *
          ∫⁻ θ in Ioo 0 (min u v), ENNReal.ofReal
            (θ ^ ((2 - 2 * H) - 1) * (u - θ) ^ ((H - 1 / 2) - 1) *
              (v - θ) ^ ((H - 1 / 2) - 1)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_right_eq_ite hle_min]
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      by_cases hθm : θ < min u v
      · have hθu : θ < u := lt_of_lt_of_le hθm (min_le_left _ _)
        have hθv : θ < v := lt_of_lt_of_le hθm (min_le_right _ _)
        simp only [g, hθm, hθu, hθv, and_self, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hu.1.le _)
          (Real.rpow_nonneg hv.1.le _))]
        congr 1
        rw [show (2 - 2 * H) - 1 = 1 - 2 * H by ring, show (H - 1 / 2) - 1 = H - 3 / 2 by ring]
        ring
      · have hnot : ¬ (θ < u ∧ θ < v) := fun h ↦ hθm (lt_min h.1 h.2)
        simp only [g, hθm, hnot, ↓reduceIte]
    rw [hrest]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [min_eq_left hlt.le, abs_of_pos (sub_pos.mpr hlt),
        show 2 * H - 2 = -(2 - 2 * H) by ring]
      exact lintegral_mobius_beta_pair (by linarith) (by linarith) (by ring) hu.1 hv.1 hlt
    · rw [min_eq_right hgt.le, abs_sub_comm, abs_of_pos (sub_pos.mpr hgt),
        show 2 * H - 2 = -(2 - 2 * H) by ring, mul_comm (u ^ _)]
      have hcomm : ∀ θ ∈ Ioo (0 : ℝ) v,
          ENNReal.ofReal (θ ^ ((2 - 2 * H) - 1) * (u - θ) ^ ((H - 1 / 2) - 1) *
            (v - θ) ^ ((H - 1 / 2) - 1)) =
          ENNReal.ofReal (θ ^ ((2 - 2 * H) - 1) * (v - θ) ^ ((H - 1 / 2) - 1) *
            (u - θ) ^ ((H - 1 / 2) - 1)) := fun θ _ ↦ by congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioo hcomm]
      exact lintegral_mobius_beta_pair (by linarith) (by linarith) (by ring) hv.1 hu.1 hgt
  have hinner : ∀ u ∈ Ioo (0 : ℝ) t,
      ∫⁻ v in Ioo 0 τ, ∫⁻ θ in Ioo 0 t, g θ u v =
      ENNReal.ofReal (beta (2 - 2 * H) (H - 1 / 2)) *
        (ENNReal.ofReal (u ^ (2 * H - 1) / (2 * H - 1)) +
         ENNReal.ofReal ((τ - u) ^ (2 * H - 1) / (2 * H - 1))) := by
    intro u hu
    have huτ : u < τ := hu.2.trans_le htτ
    rw [restrict_Ioo_split hu.1 huτ, lintegral_add_measure]
    have hL : ∫⁻ v in Ioo 0 u, ∫⁻ θ in Ioo 0 t, g θ u v =
        ENNReal.ofReal (beta (2 - 2 * H) (H - 1 / 2)) *
          ENNReal.ofReal (u ^ (2 * H - 1) / (2 * H - 1)) := by
      have hpt : ∀ v ∈ Ioo (0 : ℝ) u, ∫⁻ θ in Ioo 0 t, g θ u v =
          ENNReal.ofReal (beta (2 - 2 * H) (H - 1 / 2)) *
            ENNReal.ofReal ((u - v) ^ ((2 * H - 1) - 1)) := fun v hv ↦ by
        rw [hpair_eval u hu v ⟨hv.1, hv.2.trans huτ⟩ hv.2.ne', abs_sub_comm,
          abs_of_pos (sub_pos.mpr hv.2), show (2 * H - 1) - 1 = 2 * H - 2 by ring]
      rw [setLIntegral_congr_fun measurableSet_Ioo hpt,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_Ioo_sub_left_rpow hu.1 (by linarith : 0 < 2 * H - 1), sub_zero]
    have hR : ∫⁻ v in Ioo u τ, ∫⁻ θ in Ioo 0 t, g θ u v =
        ENNReal.ofReal (beta (2 - 2 * H) (H - 1 / 2)) *
          ENNReal.ofReal ((τ - u) ^ (2 * H - 1) / (2 * H - 1)) := by
      have hpt : ∀ v ∈ Ioo u τ, ∫⁻ θ in Ioo 0 t, g θ u v =
          ENNReal.ofReal (beta (2 - 2 * H) (H - 1 / 2)) *
            ENNReal.ofReal ((v - u) ^ ((2 * H - 1) - 1)) := fun v hv ↦ by
        rw [hpair_eval u hu v ⟨hu.1.trans hv.1, hv.2⟩ hv.1.ne,
          abs_of_pos (sub_pos.mpr hv.1), show (2 * H - 1) - 1 = 2 * H - 2 by ring]
      rw [setLIntegral_congr_fun measurableSet_Ioo hpt,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_Ioo_sub_right_rpow huτ (by linarith : 0 < 2 * H - 1)]
    rw [hL, hR, mul_add]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm1 : Measurable (fun u : ℝ ↦ ENNReal.ofReal (u ^ (2 * H - 1) / (2 * H - 1))) :=
    ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).div_const _)
  rw [lintegral_add_left hm1]
  have houter1 : ∫⁻ u in Ioo (0 : ℝ) t, ENNReal.ofReal (u ^ (2 * H - 1) / (2 * H - 1)) =
      ENNReal.ofReal (t ^ (2 * H) / (2 * H * (2 * H - 1))) := by
    have h1 : ∀ u ∈ Ioo (0 : ℝ) t, ENNReal.ofReal (u ^ (2 * H - 1) / (2 * H - 1)) =
        ENNReal.ofReal ((2 * H - 1)⁻¹) * ENNReal.ofReal ((u - 0) ^ (2 * H - 1)) := fun u _ ↦ by
      rw [sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith : 0 ≤ 2 * H - 1)),
        div_eq_inv_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioo h1,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_Ioo_sub_right_rpow ht (by linarith : 0 < 2 * H), sub_zero,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith : 0 ≤ 2 * H - 1))]
    congr 1; field_simp
  have houter2 : ∫⁻ u in Ioo (0 : ℝ) t, ENNReal.ofReal ((τ - u) ^ (2 * H - 1) / (2 * H - 1)) =
      ENNReal.ofReal ((τ ^ (2 * H) - (τ - t) ^ (2 * H)) / (2 * H * (2 * H - 1))) := by
    have h2 : ∀ u ∈ Ioo (0 : ℝ) t, ENNReal.ofReal ((τ - u) ^ (2 * H - 1) / (2 * H - 1)) =
        ENNReal.ofReal ((2 * H - 1)⁻¹) * ENNReal.ofReal ((τ - u) ^ (2 * H - 1)) := fun u _ ↦ by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith : 0 ≤ 2 * H - 1)), div_eq_inv_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioo h2,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_Ioo_sub_const_rpow ht htτ (by linarith : 0 < 2 * H),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith : 0 ≤ 2 * H - 1))]
    congr 1; field_simp
  rw [houter1, houter2,
    ← ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg ht.le _) (by nlinarith))
      (by have hle : (τ - t) ^ (2 * H) ≤ τ ^ (2 * H) :=
            Real.rpow_le_rpow (sub_nonneg.mpr htτ) (sub_le_self τ ht.le) (by linarith)
          exact div_nonneg (sub_nonneg.mpr hle) (by nlinarith)),
    ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg C), hC_sq,
    ← ENNReal.ofReal_mul (by nlinarith : 0 ≤ H * (2 * H - 1))]
  congr 1
  have h2H1_ne : 2 * H - 1 ≠ 0 := by linarith
  have h2H1' : H * 2 - 1 ≠ 0 := by linarith
  field_simp [hH0'.ne', h2H1_ne, h2H1']
  ring

/-- Covariance identity for `0 < H < 1 / 2` and `0 < t ≤ τ`. -/
private lemma integral_fbmKernel_mul_of_lt_half {H t τ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (ht : 0 < t) (htτ : t ≤ τ) :
    ∫ θ in Ioo 0 t, fbmKernel H t θ * fbmKernel H τ θ =
      (t ^ (2 * H) + τ ^ (2 * H) - (τ - t) ^ (2 * H)) / 2 := by
  have hH1' : H < 1 := by linarith
  have hmeas : AEStronglyMeasurable (fun θ : ℝ ↦ fbmKernel H t θ * fbmKernel H τ θ)
      (volume.restrict (Ioo 0 t)) :=
    (((fbmKernel_measurable hH0 hH1').comp (measurable_const.prodMk measurable_id)).mul
      ((fbmKernel_measurable hH0 hH1').comp (measurable_const.prodMk measurable_id)))
      |>.aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] fun θ : ℝ ↦ fbmKernel H t θ * fbmKernel H τ θ :=
    Filter.Eventually.of_forall fun θ ↦
      mul_nonneg (fbmKernel_nonneg hH0 hH1' t θ) (fbmKernel_nonneg hH0 hH1' τ θ)
  have hrhs_nn : 0 ≤ (t ^ (2 * H) + τ ^ (2 * H) - (τ - t) ^ (2 * H)) / 2 := by
    have hle : (τ - t) ^ (2 * H) ≤ τ ^ (2 * H) :=
      Real.rpow_le_rpow (sub_nonneg.mpr htτ) (sub_le_self τ ht.le) (by linarith)
    linarith [Real.rpow_nonneg ht.le (2 * H)]
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  suffices hlint : ∫⁻ θ in Ioo (0 : ℝ) t, ENNReal.ofReal (fbmKernel H t θ * fbmKernel H τ θ) =
      ENNReal.ofReal ((t ^ (2 * H) + τ ^ (2 * H) - (τ - t) ^ (2 * H)) / 2) by
    rw [hlint, ENNReal.toReal_ofReal hrhs_nn]
  set D : ℝ := fbmConstA H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H))
  have hG2H : 0 < Real.Gamma (2 * H) := Real.Gamma_pos_of_pos (by linarith)
  have hG12 : 0 < Real.Gamma (1 / 2 - H) := Real.Gamma_pos_of_pos (by linarith)
  have hG1m2H : 0 < Real.Gamma (1 - 2 * H) := Real.Gamma_pos_of_pos (by linarith)
  have hG2m2H : 0 < Real.Gamma (2 - 2 * H) := Real.Gamma_pos_of_pos (by linarith)
  have hGHp : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG32 : 0 < Real.Gamma (3 / 2 - H) := Real.Gamma_pos_of_pos (by linarith)
  have hbeta1_pos : 0 < beta (2 * H) (1 / 2 - H) := by
    rw [beta, show 2 * H + (1 / 2 - H) = H + 1 / 2 by ring]; positivity
  have hbeta2_pos : 0 < beta (1 - 2 * H) (2 * H) := by
    rw [beta, show (1 - 2 * H) + 2 * H = 1 by ring, Real.Gamma_one]; positivity
  have hconst_eq : D ^ 2 * beta (2 * H) (1 / 2 - H) * beta (1 - 2 * H) (2 * H) / (2 * H) =
      1 / 2 := by
    have hAsq : (fbmConstA H) ^ 2 =
        2 * H * Real.Gamma (H + 1 / 2) * Real.Gamma (3 / 2 - H) / Real.Gamma (2 - 2 * H) := by
      rw [fbmConstA_def, Real.sq_sqrt (by positivity)]
    have hG32_eq : Real.Gamma (3 / 2 - H) = (1 / 2 - H) * Real.Gamma (1 / 2 - H) := by
      rw [show (3 / 2 : ℝ) - H = (1 / 2 - H) + 1 by ring, Real.Gamma_add_one (by linarith)]
    have hG2m_eq : Real.Gamma (2 - 2 * H) = (1 - 2 * H) * Real.Gamma (1 - 2 * H) := by
      rw [show (2 : ℝ) - 2 * H = (1 - 2 * H) + 1 by ring, Real.Gamma_add_one (by linarith)]
    have hb1 : beta (2 * H) (1 / 2 - H) =
        Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H) / Real.Gamma (H + 1 / 2) := by
      rw [beta, show 2 * H + (1 / 2 - H) = H + 1 / 2 by ring]
    have hb2 : beta (1 - 2 * H) (2 * H) = Real.Gamma (1 - 2 * H) * Real.Gamma (2 * H) := by
      rw [beta, show (1 - 2 * H) + 2 * H = 1 by ring, Real.Gamma_one, div_one]
    dsimp only [D]
    rw [div_pow, hAsq, hb1, hb2, hG32_eq, hG2m_eq]
    have h12_ne : 1 - 2 * H ≠ 0 := (by linarith : 0 < 1 - 2 * H).ne'
    field_simp [hH0.ne', h12_ne, hG2H.ne', hG12.ne', hG1m2H.ne', hGHp.ne']
    rw [show (1 - 2 * H) / 2 = 1 / 2 - H by ring, div_self hG12.ne']
  let g : ℝ → ℝ → ℝ → ℝ≥0∞ := fun θ u v ↦
    if θ < u ∧ θ < v then
      ENNReal.ofReal (θ ^ (2 * H - 1) * (t - u) ^ (2 * H - 1) * (τ - v) ^ (2 * H - 1) *
        u ^ (1 / 2 - H) * v ^ (1 / 2 - H) * (u - θ) ^ (-1 / 2 - H) * (v - θ) ^ (-1 / 2 - H))
    else 0
  have hg_meas : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2) := by
    have hset : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.1.1 < p.1.2 ∧ p.1.1 < p.2} :=
      ((isOpen_lt (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)).inter
        (isOpen_lt (continuous_fst.comp continuous_fst) continuous_snd)).measurableSet
    refine Measurable.ite hset ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp
      ((((((((measurable_fst.comp measurable_fst).pow_const _).mul
        ((measurable_const.sub (measurable_snd.comp measurable_fst)).pow_const _)).mul
        ((measurable_const.sub measurable_snd).pow_const _)).mul
        ((measurable_snd.comp measurable_fst).pow_const _)).mul
        (measurable_snd.pow_const _)).mul
        (((measurable_snd.comp measurable_fst).sub
          (measurable_fst.comp measurable_fst)).pow_const _)).mul
        ((measurable_snd.sub (measurable_fst.comp measurable_fst)).pow_const _))
  have hstep1 : ∀ θ ∈ Ioo (0 : ℝ) t,
      ENNReal.ofReal (fbmKernel H t θ * fbmKernel H τ θ) =
        ENNReal.ofReal (D ^ 2) * ∫⁻ u in Ioo 0 t, ∫⁻ v in Ioo 0 τ, g θ u v := by
    intro θ hθ
    have hθτ : θ < τ := hθ.2.trans_le htτ
    rw [fbmKernel_of_lt_half hH1 hθ.1 hθ.2, fbmKernel_of_lt_half hH1 hθ.1 hθτ]
    have hpow_mul : θ ^ (H - 1 / 2) * θ ^ (H - 1 / 2) = θ ^ (2 * H - 1) := by
      rw [← Real.rpow_add hθ.1]; congr 1; ring
    have hIu_nn : 0 ≤ ∫ u in Ioo θ t,
        (t - u) ^ (2 * H - 1) * u ^ (1 / 2 - H) * (u - θ) ^ (-1 / 2 - H) :=
      setIntegral_nonneg measurableSet_Ioo fun u hu ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
          (Real.rpow_nonneg (hθ.1.trans hu.1).le _)) (Real.rpow_nonneg (sub_pos.mpr hu.1).le _)
    have hrearr :
        (D * θ ^ (H - 1 / 2) * ∫ u in Ioo θ t,
          (t - u) ^ (2 * H - 1) * u ^ (1 / 2 - H) * (u - θ) ^ (-1 / 2 - H)) *
        (D * θ ^ (H - 1 / 2) * ∫ v in Ioo θ τ,
          (τ - v) ^ (2 * H - 1) * v ^ (1 / 2 - H) * (v - θ) ^ (-1 / 2 - H)) =
        D ^ 2 * (θ ^ (2 * H - 1) *
          (∫ u in Ioo θ t, (t - u) ^ (2 * H - 1) * u ^ (1 / 2 - H) * (u - θ) ^ (-1 / 2 - H)) *
          (∫ v in Ioo θ τ, (τ - v) ^ (2 * H - 1) * v ^ (1 / 2 - H) * (v - θ) ^ (-1 / 2 - H))) := by
      rw [← hpow_mul]; ring
    rw [hrearr, ENNReal.ofReal_mul (sq_nonneg D),
      ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hθ.1.le _) hIu_nn),
      ENNReal.ofReal_mul (Real.rpow_nonneg hθ.1.le _)]
    congr 1
    have hIu : ENNReal.ofReal (∫ u in Ioo θ t,
          (t - u) ^ (2 * H - 1) * u ^ (1 / 2 - H) * (u - θ) ^ (-1 / 2 - H)) =
        ∫⁻ u in Ioo 0 t, if θ < u then
          ENNReal.ofReal ((t - u) ^ (2 * H - 1) * u ^ (1 / 2 - H) * (u - θ) ^ (-1 / 2 - H))
        else 0 := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_lt_half_inner hH0 hH1 hθ.1 hθ.2)]
      · exact lintegral_Ioo_left_eq_ite hθ.1.le _
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
          (Real.rpow_nonneg (hθ.1.trans hu.1).le _)) (Real.rpow_nonneg (sub_pos.mpr hu.1).le _)
    have hIv : ENNReal.ofReal (∫ v in Ioo θ τ,
          (τ - v) ^ (2 * H - 1) * v ^ (1 / 2 - H) * (v - θ) ^ (-1 / 2 - H)) =
        ∫⁻ v in Ioo 0 τ, if θ < v then
          ENNReal.ofReal ((τ - v) ^ (2 * H - 1) * v ^ (1 / 2 - H) * (v - θ) ^ (-1 / 2 - H))
        else 0 := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_lt_half_inner hH0 hH1 hθ.1 hθτ)]
      · exact lintegral_Ioo_left_eq_ite hθ.1.le _
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hv.2).le _)
          (Real.rpow_nonneg (hθ.1.trans hv.1).le _)) (Real.rpow_nonneg (sub_pos.mpr hv.1).le _)
    rw [hIu, hIv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_mul_const' _ _ (by rw [← hIv]; exact ENNReal.ofReal_ne_top)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    by_cases hθu : θ < u
    · simp only [hθu, ↓reduceIte]
      rw [← lintegral_const_mul' _ _
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
      by_cases hθv : θ < v
      · simp only [g, hθu, hθv, and_self, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hθ.1.le _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hθ.1.le _)
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
              (Real.rpow_nonneg hu.1.le _)) (Real.rpow_nonneg (sub_pos.mpr hθu).le _)))]
        congr 1; ring
      · simp only [g, hθu, hθv, and_false, ↓reduceIte, mul_zero]
    · simp only [g, hθu, false_and, ↓reduceIte, mul_zero, zero_mul, lintegral_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioo hstep1,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap (hg_meas.lintegral_prod_right').aemeasurable]
  have hswap2 : ∀ u ∈ Ioo (0 : ℝ) t,
      ∫⁻ θ in Ioo 0 t, ∫⁻ v in Ioo 0 τ, g θ u v =
      ∫⁻ v in Ioo 0 τ, ∫⁻ θ in Ioo 0 t, g θ u v := fun u _ ↦
    lintegral_lintegral_swap
      (hg_meas.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
  rw [setLIntegral_congr_fun measurableSet_Ioo hswap2]
  have hpair_eval : ∀ u ∈ Ioo (0 : ℝ) t, ∀ v ∈ Ioo (0 : ℝ) τ, u ≠ v →
      ∫⁻ θ in Ioo 0 t, g θ u v =
        ENNReal.ofReal (beta (2 * H) (1 / 2 - H)) * ENNReal.ofReal
          ((t - u) ^ (2 * H - 1) * (τ - v) ^ (2 * H - 1) * |v - u| ^ (-(2 * H))) := by
    intro u hu v hv huv
    have hle_min : min u v ≤ t := (min_le_left u v).trans hu.2.le
    have htu_nn : 0 ≤ (t - u) ^ (2 * H - 1) * (τ - v) ^ (2 * H - 1) :=
      mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
        (Real.rpow_nonneg (sub_pos.mpr hv.2).le _)
    have huv_nn : 0 ≤ u ^ (1 / 2 - H) * v ^ (1 / 2 - H) :=
      mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg hv.1.le _)
    have hrest : ∫⁻ θ in Ioo 0 t, g θ u v =
        ENNReal.ofReal ((t - u) ^ (2 * H - 1) * (τ - v) ^ (2 * H - 1)) *
          (ENNReal.ofReal (u ^ (1 / 2 - H) * v ^ (1 / 2 - H)) *
            ∫⁻ θ in Ioo 0 (min u v), ENNReal.ofReal
              (θ ^ (2 * H - 1) * (u - θ) ^ ((1 / 2 - H) - 1) *
                (v - θ) ^ ((1 / 2 - H) - 1))) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul htu_nn,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_right_eq_ite hle_min]
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      by_cases hθm : θ < min u v
      · have hθu : θ < u := lt_of_lt_of_le hθm (min_le_left _ _)
        have hθv : θ < v := lt_of_lt_of_le hθm (min_le_right _ _)
        simp only [g, hθm, hθu, hθv, and_self, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (mul_nonneg htu_nn huv_nn)]
        congr 1
        rw [show (1 / 2 - H) - 1 = -1 / 2 - H by ring]; ring
      · have hnot : ¬ (θ < u ∧ θ < v) := fun h ↦ hθm (lt_min h.1 h.2)
        simp only [g, hθm, hnot, ↓reduceIte]
    have hmb : ENNReal.ofReal (u ^ (1 / 2 - H) * v ^ (1 / 2 - H)) *
          ∫⁻ θ in Ioo 0 (min u v), ENNReal.ofReal
            (θ ^ (2 * H - 1) * (u - θ) ^ ((1 / 2 - H) - 1) * (v - θ) ^ ((1 / 2 - H) - 1)) =
        ENNReal.ofReal (beta (2 * H) (1 / 2 - H)) * ENNReal.ofReal (|v - u| ^ (-(2 * H))) := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · rw [min_eq_left hlt.le, abs_of_pos (sub_pos.mpr hlt)]
        exact lintegral_mobius_beta_pair (by linarith) (by linarith) (by ring) hu.1 hv.1 hlt
      · rw [min_eq_right hgt.le, abs_sub_comm, abs_of_pos (sub_pos.mpr hgt), mul_comm (u ^ _)]
        have hcomm : ∀ θ ∈ Ioo (0 : ℝ) v,
            ENNReal.ofReal (θ ^ (2 * H - 1) * (u - θ) ^ ((1 / 2 - H) - 1) *
              (v - θ) ^ ((1 / 2 - H) - 1)) =
            ENNReal.ofReal (θ ^ (2 * H - 1) * (v - θ) ^ ((1 / 2 - H) - 1) *
              (u - θ) ^ ((1 / 2 - H) - 1)) := fun θ _ ↦ by congr 1; ring
        rw [setLIntegral_congr_fun measurableSet_Ioo hcomm]
        exact lintegral_mobius_beta_pair (by linarith) (by linarith) (by ring) hv.1 hu.1 hgt
    rw [hrest, hmb, mul_left_comm, ← ENNReal.ofReal_mul htu_nn]
  let h1f : ℝ → ℝ → ℝ≥0∞ := fun u v ↦
    if v < u then
      ENNReal.ofReal ((t - u) ^ (2 * H - 1) * (τ - v) ^ (2 * H - 1) * (u - v) ^ (-(2 * H)))
    else 0
  have hh1f_meas : Measurable (Function.uncurry h1f) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      (isOpen_lt continuous_snd continuous_fst).measurableSet
    refine Measurable.ite hset ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp
      ((((measurable_const.sub measurable_fst).pow_const _).mul
        ((measurable_const.sub measurable_snd).pow_const _)).mul
        ((measurable_fst.sub measurable_snd).pow_const _))
  have hsplit_u : ∀ u ∈ Ioo (0 : ℝ) t,
      ∫⁻ v in Ioo 0 τ, ∫⁻ θ in Ioo 0 t, g θ u v =
      ENNReal.ofReal (beta (2 * H) (1 / 2 - H)) *
        ((∫⁻ v in Ioo 0 t, h1f u v) +
         ENNReal.ofReal (beta (1 - 2 * H) (2 * H)) * ENNReal.ofReal ((t - u) ^ (2 * H - 1))) := by
    intro u hu
    have huτ : u < τ := hu.2.trans_le htτ
    rw [restrict_Ioo_split hu.1 huτ, lintegral_add_measure]
    have hL : ∫⁻ v in Ioo 0 u, ∫⁻ θ in Ioo 0 t, g θ u v =
        ENNReal.ofReal (beta (2 * H) (1 / 2 - H)) * ∫⁻ v in Ioo 0 t, h1f u v := by
      have hpt : ∀ v ∈ Ioo (0 : ℝ) u, ∫⁻ θ in Ioo 0 t, g θ u v =
          ENNReal.ofReal (beta (2 * H) (1 / 2 - H)) *
            ENNReal.ofReal ((t - u) ^ (2 * H - 1) * (τ - v) ^ (2 * H - 1) *
              (u - v) ^ (-(2 * H))) := fun v hv ↦ by
        rw [hpair_eval u hu v ⟨hv.1, hv.2.trans huτ⟩ hv.2.ne', abs_sub_comm,
          abs_of_pos (sub_pos.mpr hv.2)]
      rw [setLIntegral_congr_fun measurableSet_Ioo hpt,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_right_eq_ite hu.2.le]
    have hR : ∫⁻ v in Ioo u τ, ∫⁻ θ in Ioo 0 t, g θ u v =
        ENNReal.ofReal (beta (2 * H) (1 / 2 - H)) *
          (ENNReal.ofReal (beta (1 - 2 * H) (2 * H)) * ENNReal.ofReal ((t - u) ^ (2 * H - 1))) := by
      have hpt : ∀ v ∈ Ioo u τ, ∫⁻ θ in Ioo 0 t, g θ u v =
          ENNReal.ofReal (beta (2 * H) (1 / 2 - H)) *
            (ENNReal.ofReal ((t - u) ^ (2 * H - 1)) *
              ENNReal.ofReal ((τ - v) ^ (2 * H - 1) * (v - u) ^ (-(2 * H)))) := fun v hv ↦ by
        rw [hpair_eval u hu v ⟨hu.1.trans hv.1, hv.2⟩ hv.1.ne, abs_of_pos (sub_pos.mpr hv.1),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_pos.mpr hu.2).le _), mul_assoc]
      rw [setLIntegral_congr_fun measurableSet_Ioo hpt,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_Ioo_beta_const huτ (by linarith) (by linarith),
        mul_comm (ENNReal.ofReal ((t - u) ^ _))]
    rw [hL, hR, mul_add]
  rw [setLIntegral_congr_fun measurableSet_Ioo hsplit_u,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (show Measurable (fun u ↦ ∫⁻ v in Ioo 0 t, h1f u v) from
      hh1f_meas.lintegral_prod_right')]
  have hpiece1 : ∫⁻ u in Ioo 0 t, ∫⁻ v in Ioo 0 t, h1f u v =
      ENNReal.ofReal (beta (1 - 2 * H) (2 * H)) *
        ENNReal.ofReal ((τ ^ (2 * H) - (τ - t) ^ (2 * H)) / (2 * H)) := by
    rw [lintegral_lintegral_swap hh1f_meas.aemeasurable]
    have hv_inner : ∀ v ∈ Ioo (0 : ℝ) t,
        ∫⁻ u in Ioo 0 t, h1f u v =
          ENNReal.ofReal (beta (1 - 2 * H) (2 * H)) *
            ENNReal.ofReal ((τ - v) ^ (2 * H - 1)) := by
      intro v hv
      have hvτ : v < τ := hv.2.trans_le htτ
      have hrest : ∫⁻ u in Ioo 0 t, h1f u v =
          ENNReal.ofReal ((τ - v) ^ (2 * H - 1)) *
            ∫⁻ u in Ioo v t, ENNReal.ofReal ((t - u) ^ (2 * H - 1) * (u - v) ^ (-(2 * H))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_left_eq_ite hv.1.le]
        refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
        by_cases hvu : v < u
        · simp only [h1f, hvu, ↓reduceIte]
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_pos.mpr hvτ).le _)]
          congr 1; ring
        · simp only [h1f, hvu, ↓reduceIte]
      rw [hrest, lintegral_Ioo_beta_const hv.2 (by linarith) (by linarith), mul_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioo hv_inner,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_Ioo_sub_const_rpow ht htτ (by linarith : 0 < 2 * H)]
  have hpiece2 : ∫⁻ u in Ioo 0 t,
        ENNReal.ofReal (beta (1 - 2 * H) (2 * H)) * ENNReal.ofReal ((t - u) ^ (2 * H - 1)) =
      ENNReal.ofReal (beta (1 - 2 * H) (2 * H)) * ENNReal.ofReal (t ^ (2 * H) / (2 * H)) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_Ioo_sub_left_rpow ht (by linarith : 0 < 2 * H), sub_zero]
  rw [hpiece1, hpiece2, ← mul_add, ← ENNReal.ofReal_add (by
      have hle : (τ - t) ^ (2 * H) ≤ τ ^ (2 * H) :=
        Real.rpow_le_rpow (sub_nonneg.mpr htτ) (sub_le_self τ ht.le) (by linarith)
      exact div_nonneg (sub_nonneg.mpr hle) (by positivity)) (by positivity),
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg D),
    ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg D) hbeta1_pos.le),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc D ^ 2 * beta (2 * H) (1 / 2 - H) * beta (1 - 2 * H) (2 * H) *
        ((τ ^ (2 * H) - (τ - t) ^ (2 * H)) / (2 * H) + t ^ (2 * H) / (2 * H))
      = (D ^ 2 * beta (2 * H) (1 / 2 - H) * beta (1 - 2 * H) (2 * H) / (2 * H)) *
          (t ^ (2 * H) + τ ^ (2 * H) - (τ - t) ^ (2 * H)) := by ring
    _ = (t ^ (2 * H) + τ ^ (2 * H) - (τ - t) ^ (2 * H)) / 2 := by rw [hconst_eq]; ring

/-- Covariance identity `\label{eqFBMCov}` for the Volterra kernel `fbmKernel` on `Ioo 0 (min t τ)`
for all `H ∈ (0, 1)` and `t, τ ≥ 0`. -/
theorem integral_fbmKernel_mul_eq_fbmCov {H t τ : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    ∫ θ in Ioo 0 (min t τ), fbmKernel H t θ * fbmKernel H τ θ =
      (t ^ (2 * H) + τ ^ (2 * H) - |t - τ| ^ (2 * H)) / 2 := by
  suffices h : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      ∫ θ in Ioo 0 u, fbmKernel H u θ * fbmKernel H v θ =
        (u ^ (2 * H) + v ^ (2 * H) - (v - u) ^ (2 * H)) / 2 by
    rcases le_total t τ with htτ | hτt
    · rw [min_eq_left htτ, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htτ)]
      exact h t τ ht htτ
    · rw [min_eq_right hτt, abs_of_nonneg (sub_nonneg.mpr hτt)]
      have hcomm : ∫ θ in Ioo 0 τ, fbmKernel H t θ * fbmKernel H τ θ =
          ∫ θ in Ioo 0 τ, fbmKernel H τ θ * fbmKernel H t θ :=
        setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ mul_comm _ _
      rw [hcomm, h τ t hτ hτt]
      ring
  intro u v hu huv
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [Real.zero_rpow (by linarith : 2 * H ≠ 0)]
  · rcases lt_trichotomy H (1 / 2) with hlt | rfl | hgt
    · exact integral_fbmKernel_mul_of_lt_half hH0 hlt hu_pos huv
    · have hcongr : ∫ θ in Ioo 0 u, fbmKernel (1 / 2) u θ * fbmKernel (1 / 2) v θ =
          ∫ _ in Ioo 0 u, (1 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
        rw [fbmKernel_half hθ.1 hθ.2, fbmKernel_half hθ.1 (hθ.2.trans_le huv), mul_one]
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le hu_pos.le,
        sub_zero]
      norm_num; ring
    · exact integral_fbmKernel_mul_of_gt_half hgt hH1 hu_pos huv

/-- Covariance identity `\label{eqFBMCov}` with respect to `timeMeasure T`: for `0 < H < 1`,
`t ≤ T`, and `τ : ℝ≥0`, `∫ θ, fbmKernel H t θ * fbmKernel H τ θ ∂(timeMeasure T) = fbmCov H t τ`. -/
theorem integral_fbmKernel_mul_timeMeasure {T : ℝ≥0} {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {t τ : ℝ≥0} (ht : t ≤ T) :
    ∫ θ, fbmKernel H (t : ℝ) (θ : ℝ) * fbmKernel H (τ : ℝ) (θ : ℝ) ∂(timeMeasure T) =
      fbmCov H t τ := by
  rw [integral_timeMeasure_eq_Ioo T (fun θ : ℝ ↦ fbmKernel H (t : ℝ) θ * fbmKernel H (τ : ℝ) θ)]
  have hsub : Ioo (0 : ℝ) (min (t : ℝ) (τ : ℝ)) ⊆ Ioo 0 (T : ℝ) :=
    Ioo_subset_Ioo_right (min_le_of_left_le (NNReal.coe_le_coe.mpr ht))
  have htrim : ∫ θ in Ioo 0 (T : ℝ), fbmKernel H (t : ℝ) θ * fbmKernel H (τ : ℝ) θ =
      ∫ θ in Ioo 0 (min (t : ℝ) (τ : ℝ)), fbmKernel H (t : ℝ) θ * fbmKernel H (τ : ℝ) θ := by
    rw [← Measure.restrict_restrict_of_subset hsub,
      ← integral_indicator (measurableSet_Ioo (a := (0 : ℝ)) (b := min (t : ℝ) (τ : ℝ)))]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    by_cases hθm : θ < min (t : ℝ) (τ : ℝ)
    · rw [indicator_of_mem (show θ ∈ Ioo 0 (min (t : ℝ) (τ : ℝ)) from ⟨hθ.1, hθm⟩)]
    · rw [indicator_of_notMem (show θ ∉ Ioo 0 (min (t : ℝ) (τ : ℝ)) from fun h ↦ hθm h.2)]
      rcases le_or_gt (t : ℝ) θ with htθ | hθt
      · rw [fbmKernel_of_le htθ, zero_mul]
      · rw [fbmKernel_of_le (le_of_not_gt fun hlt ↦ hθm (lt_min hθt hlt)), mul_zero]
  rw [htrim, integral_fbmKernel_mul_eq_fbmCov hH0 hH1 t.coe_nonneg τ.coe_nonneg,
    fbmCov_apply, abs_sub_comm]
  ring

/-- Exact `L²` norm squared of the slice `θ ↦ fbmKernel H t θ` on `Ioo 0 t`:
`∫ θ in Ioo 0 t, (fbmKernel H t θ)^2 = t^(2 * H)`. -/
theorem integral_fbmKernel_sq_Ioo {H t : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (ht : 0 ≤ t) :
    ∫ θ in Ioo 0 t, (fbmKernel H t θ) ^ 2 = t ^ (2 * H) := by
  have h := integral_fbmKernel_mul_eq_fbmCov hH0 hH1 ht ht
  simp only [min_self, sub_self, abs_zero, Real.zero_rpow (by linarith : 2 * H ≠ 0), sub_zero] at h
  have hsq : ∫ θ in Ioo 0 t, (fbmKernel H t θ) ^ 2 =
      ∫ θ in Ioo 0 t, fbmKernel H t θ * fbmKernel H t θ :=
    setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ sq _
  rw [hsq, h]; ring

/-- Exact `L²` norm squared of `fbmKernel H` on `[0, T] × [0, T]` with respect to
`(timeMeasure T).prod (timeMeasure T)`:
`∫ p, (fbmKernel H p.1 p.2)^2 = T^(2 * H + 1) / (2 * H + 1)`. -/
theorem integral_fbmKernel_sq_prod {T : ℝ≥0} {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    ∫ p : ℝ≥0 × ℝ≥0, (fbmKernel H (p.1 : ℝ) (p.2 : ℝ)) ^ 2 ∂((timeMeasure T).prod (timeMeasure T)) =
      (T : ℝ) ^ (2 * H + 1) / (2 * H + 1) := by
  have hmem := fbmKernel_memLp_prod hH0 hH1 T
  have hint : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ (fbmKernel H (p.1 : ℝ) (p.2 : ℝ)) ^ 2)
      ((timeMeasure T).prod (timeMeasure T)) :=
    (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  rw [integral_prod _ hint, integral_timeMeasure_toNNReal T]
  have hinner : ∀ t ∈ Ioo (0 : ℝ) (T : ℝ),
      ∫ τ : ℝ≥0, (fbmKernel H ((Real.toNNReal t : ℝ≥0) : ℝ) (τ : ℝ)) ^ 2 ∂(timeMeasure T) =
        t ^ (2 * H) := by
    intro t ht
    have h1 := integral_fbmKernel_mul_timeMeasure hH0 hH1 (τ := Real.toNNReal t)
      (Real.toNNReal_le_iff_le_coe.mpr ht.2.le)
    simp only [sq]
    rw [h1, fbmCov_apply, Real.coe_toNNReal t ht.1.le, sub_self, abs_zero,
      Real.zero_rpow (by linarith : 2 * H ≠ 0), sub_zero]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  rcases eq_or_lt_of_le T.coe_nonneg with hT0 | hT_pos
  · rw [← hT0, Ioo_self, setIntegral_empty, Real.zero_rpow (by linarith : 2 * H + 1 ≠ 0), zero_div]
  · simpa [show (2 * H + 1) - 1 = 2 * H by ring] using
      integral_Ioo_sub_right_rpow hT_pos (by linarith : 0 < 2 * H + 1)

end CovarianceIdentity

/-! ### Section 2.6: Hypergeometric representation of `fbmKernel` and Source Erratum #1 -/

section HypergeometricRepresentation

private lemma integral_Ioo_comp_sub_affine {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ u in Ioo a b, f u = (b - a) * ∫ s in (0 : ℝ)..1, f (b - (b - a) * s) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have h1 := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) (f := f)
    (neg_ne_zero.mpr hba) b
  simp only [mul_zero, zero_add, mul_one, neg_sub, sub_add_cancel, smul_eq_mul] at h1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have h2 : ∫ s in (0 : ℝ)..1, f (b - (b - a) * s) = (b - a)⁻¹ * ∫ u in a..b, f u := by
    have hcongr : ∫ s in (0 : ℝ)..1, f (b - (b - a) * s) =
        ∫ s in (0 : ℝ)..1, f ((a - b) * s + b) :=
      intervalIntegral.integral_congr fun s _ ↦ by ring_nf
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab.ne
    rw [hcongr, h1, intervalIntegral.integral_symm b a]
    field_simp [hba, hab']
    ring
  rw [h2, ← mul_assoc, mul_inv_cancel₀ hba, one_mul]

/-- Full-domain hypergeometric representation of the Volterra kernel `fbmKernel H t τ` on all
`0 < τ < t` and all `H ∈ (0, 1)`, using the Pfaff analytic continuation
`Real.ordinaryHypergeometricPfaff` and the repaired normalization factor
`1 / Real.Gamma (H + 1 / 2)` missing from Section 2 (line 131) of the paper. -/
theorem fbmKernel_eq_hypergeometric {H t τ : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hτ : 0 < τ) (hτt : τ < t) :
    fbmKernel H t τ =
      (fbmConstA H / Real.Gamma (H + 1 / 2)) * (t - τ) ^ (H - 1 / 2) *
        Real.ordinaryHypergeometricPfaff (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) := by
  have ht : 0 < t := lt_trans hτ hτt
  have hdt : 0 < t - τ := sub_pos.mpr hτt
  set x : ℝ := 1 - t / τ
  set w : ℝ := 1 - τ / t
  have hx_lt : x < 1 / 2 := by
    dsimp only [x]
    have : 1 < t / τ := (one_lt_div hτ).mpr hτt
    linarith
  have h1x : 1 - x = t / τ := by dsimp only [x]; ring
  have hxw : x / (x - 1) = w := by
    dsimp only [x, w]
    have hx1 : (1 - t / τ) - 1 ≠ 0 := by
      rw [sub_sub_cancel_left]
      exact neg_ne_zero.mpr (div_ne_zero ht.ne' hτ.ne')
    field_simp [hτ.ne', ht.ne', hx1]
    ring
  have hw_pos : 0 < w := by
    dsimp only [w]; rw [sub_pos, div_lt_one ht]; exact hτt
  have hw_lt : w < 1 := by
    dsimp only [w]; linarith [div_pos hτ ht]
  have hw_abs : |w| < 1 := abs_lt.mpr ⟨by linarith, hw_lt⟩
  have hc : ∀ n : ℕ, (H + 1 / 2) + (n : ℝ) ≠ 0 := fun n ↦ by positivity
  rcases lt_trichotomy H (1 / 2) with hlt | rfl | hgt
  · -- Case `0 < H < 1 / 2`: Pfaff symmetry then Euler integral for `₂F₁(H-1/2, 2H; H+1/2; w)`
    rw [Real.ordinaryHypergeometricPfaff_symm _ _ hc hx_lt, Real.ordinaryHypergeometricPfaff_def,
      h1x, hxw, show -(H - 1 / 2) = 1 / 2 - H by ring,
      show (H + 1 / 2) - (1 / 2 - H) = 2 * H by ring,
      Real.ordinaryHypergeometric_eq_euler_integral_right (by linarith : (0 : ℝ) < 2 * H)
        (by linarith : 2 * H < H + 1 / 2) hw_abs,
      show (H + 1 / 2) - 2 * H = 1 / 2 - H by ring,
      show 1 / 2 - H - 1 = -1 / 2 - H by ring,
      show -(H - 1 / 2) = 1 / 2 - H by ring]
    rw [fbmKernel_of_lt_half hlt hτ hτt, integral_Ioo_comp_sub_affine hτt]
    have hcongr :
        ∫ s in (0 : ℝ)..1,
          (t - (t - (t - τ) * s)) ^ (2 * H - 1) * (t - (t - τ) * s) ^ (1 / 2 - H) *
            (t - (t - τ) * s - τ) ^ (-1 / 2 - H) =
        (t - τ) ^ (H - 3 / 2) * t ^ (1 / 2 - H) *
          ∫ s in (0 : ℝ)..1, s ^ (2 * H - 1) * (1 - s) ^ (-1 / 2 - H) *
            (1 - w * s) ^ (1 / 2 - H) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hmem : s ∈ Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
      have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hmem.2
      have h1ws : 0 ≤ 1 - w * s := by nlinarith [hmem.1, hmem.2, hw_lt]
      have hlin : t - (t - τ) * s = t * (1 - w * s) := by
        dsimp only [w]; field_simp [ht.ne']
      rw [show t - (t - (t - τ) * s) = (t - τ) * s by ring,
        show t - (t - τ) * s - τ = (t - τ) * (1 - s) by ring, hlin,
        Real.mul_rpow hdt.le hmem.1, Real.mul_rpow ht.le h1ws,
        Real.mul_rpow hdt.le h1s]
      have hp : (t - τ) ^ (2 * H - 1) * (t - τ) ^ (-1 / 2 - H) = (t - τ) ^ (H - 3 / 2) := by
        rw [← Real.rpow_add hdt]; congr 1; ring
      rw [← hp]; ring
    rw [hcongr]
    have hdt_pow : (t - τ) * (t - τ) ^ (H - 3 / 2) = (t - τ) ^ (H - 1 / 2) := by
      calc (t - τ) * (t - τ) ^ (H - 3 / 2)
          = (t - τ) ^ (1 : ℝ) * (t - τ) ^ (H - 3 / 2) := by rw [Real.rpow_one]
        _ = (t - τ) ^ (H - 1 / 2) := by rw [← Real.rpow_add hdt]; congr 1; ring
    have htτ_pow : τ ^ (H - 1 / 2) * t ^ (1 / 2 - H) = (t / τ) ^ (1 / 2 - H) := by
      rw [Real.div_rpow ht.le hτ.le, eq_div_iff (Real.rpow_pos_of_pos hτ _).ne', mul_right_comm,
        ← Real.rpow_add hτ, show (H - 1 / 2) + (1 / 2 - H) = 0 by ring, Real.rpow_zero, one_mul]
    have hGHp : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2H : Real.Gamma (2 * H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG12 : Real.Gamma (1 / 2 - H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    set I : ℝ := ∫ s in (0 : ℝ)..1,
      s ^ (2 * H - 1) * (1 - s) ^ (-1 / 2 - H) * (1 - w * s) ^ (1 / 2 - H)
    calc fbmConstA H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H)) * τ ^ (H - 1 / 2) *
          ((t - τ) * ((t - τ) ^ (H - 3 / 2) * t ^ (1 / 2 - H) * I))
        = fbmConstA H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H)) *
            ((t - τ) * (t - τ) ^ (H - 3 / 2)) * (τ ^ (H - 1 / 2) * t ^ (1 / 2 - H)) * I := by ring
      _ = fbmConstA H / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H)) *
            (t - τ) ^ (H - 1 / 2) * (t / τ) ^ (1 / 2 - H) * I := by rw [hdt_pow, htτ_pow]
      _ = fbmConstA H / Real.Gamma (H + 1 / 2) * (t - τ) ^ (H - 1 / 2) *
            ((t / τ) ^ (1 / 2 - H) *
              (Real.Gamma (H + 1 / 2) / (Real.Gamma (2 * H) * Real.Gamma (1 / 2 - H)) * I)) := by
          field_simp [hGHp, hG2H, hG12]
  · -- Case `H = 1 / 2`
    rw [fbmKernel_half hτ hτt, fbmConstA_half, Real.ordinaryHypergeometricPfaff_def]
    simp only [sub_self, neg_zero, Real.rpow_zero, one_mul, mul_one, show (1 / 2 : ℝ) + 1 / 2 = 1 by
      norm_num, Real.Gamma_one, div_one, sub_zero]
    rw [ordinaryHypergeometric_eq_tsum]
    dsimp only
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      rw [ascPochhammer_ne_zero_eval_zero ℝ hn]
      simp
  · -- Case `1 / 2 < H < 1`: apply Euler's integral for `₂F₁(1/2-H, 1; H+1/2; w)`
    rw [Real.ordinaryHypergeometricPfaff_def, h1x, hxw,
      show -(1 / 2 - H) = H - 1 / 2 by ring,
      show (H + 1 / 2) - (H - 1 / 2) = 1 by ring,
      Real.ordinaryHypergeometric_eq_euler_integral_right zero_lt_one
        (by linarith : (1 : ℝ) < H + 1 / 2) hw_abs,
      Real.Gamma_one, one_mul, show (H + 1 / 2) - 1 = H - 1 / 2 by ring,
      show H - 1 / 2 - 1 = H - 3 / 2 by ring, sub_self,
      show -(1 / 2 - H) = H - 1 / 2 by ring]
    rw [fbmKernel_of_gt_half hgt hτ hτt, integral_Ioo_comp_sub_affine hτt]
    have hcongr :
        ∫ s in (0 : ℝ)..1,
          (t - (t - τ) * s) ^ (H - 1 / 2) * (t - (t - τ) * s - τ) ^ (H - 3 / 2) =
        (t - τ) ^ (H - 3 / 2) * t ^ (H - 1 / 2) *
          ∫ s in (0 : ℝ)..1, s ^ (0 : ℝ) * (1 - s) ^ (H - 3 / 2) *
            (1 - w * s) ^ (H - 1 / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hmem : s ∈ Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
      have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hmem.2
      have h1ws : 0 ≤ 1 - w * s := by nlinarith [hmem.1, hmem.2, hw_lt]
      have hlin : t - (t - τ) * s = t * (1 - w * s) := by
        dsimp only [w]; field_simp [ht.ne']
      rw [show t - (t - τ) * s - τ = (t - τ) * (1 - s) by ring, hlin,
        Real.mul_rpow ht.le h1ws, Real.mul_rpow hdt.le h1s, Real.rpow_zero]
      ring
    rw [hcongr]
    have hdt_pow : (t - τ) * (t - τ) ^ (H - 3 / 2) = (t - τ) ^ (H - 1 / 2) := by
      rw [← Real.rpow_one_add' hdt.le (by linarith), show 1 + (H - 3 / 2) = H - 1 / 2 by ring]
    have htτ_pow : τ ^ (1 / 2 - H) * t ^ (H - 1 / 2) = (t / τ) ^ (H - 1 / 2) := by
      rw [Real.div_rpow ht.le hτ.le, eq_div_iff (Real.rpow_pos_of_pos hτ _).ne', mul_right_comm,
        ← Real.rpow_add hτ, show (1 / 2 - H) + (H - 1 / 2) = 0 by ring, Real.rpow_zero, one_mul]
    have hGHp : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGHm : Real.Gamma (H - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    set I : ℝ := ∫ s in (0 : ℝ)..1,
      s ^ (0 : ℝ) * (1 - s) ^ (H - 3 / 2) * (1 - w * s) ^ (H - 1 / 2)
    calc fbmConstA H / Real.Gamma (H - 1 / 2) * τ ^ (1 / 2 - H) *
          ((t - τ) * ((t - τ) ^ (H - 3 / 2) * t ^ (H - 1 / 2) * I))
        = fbmConstA H / Real.Gamma (H - 1 / 2) *
            ((t - τ) * (t - τ) ^ (H - 3 / 2)) * (τ ^ (1 / 2 - H) * t ^ (H - 1 / 2)) * I := by ring
      _ = fbmConstA H / Real.Gamma (H - 1 / 2) *
            (t - τ) ^ (H - 1 / 2) * (t / τ) ^ (H - 1 / 2) * I := by rw [hdt_pow, htτ_pow]
      _ = fbmConstA H / Real.Gamma (H + 1 / 2) * (t - τ) ^ (H - 1 / 2) *
            ((t / τ) ^ (H - 1 / 2) * (Real.Gamma (H + 1 / 2) / Real.Gamma (H - 1 / 2) * I)) := by
          field_simp [hGHp, hGHm]

/-- Full-domain corollary of `fbmKernel_eq_hypergeometric` using the Biagini–Hu–Øksendal–Zhang
constant `fbmConstB H = fbmConstA H / Real.Gamma (H + 1 / 2)` for `H ∈ (0, 1) \ {1 / 2}` and all
`0 < τ < t`. -/
theorem fbmKernel_eq_hypergeometric_constB {H t τ : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hHne : H ≠ 1 / 2) (hτ : 0 < τ) (hτt : τ < t) :
    fbmKernel H t τ =
      fbmConstB H * (t - τ) ^ (H - 1 / 2) *
        Real.ordinaryHypergeometricPfaff (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) := by
  rw [fbmKernel_eq_hypergeometric hH0 hH1 hτ hτt,
    fbmConstA_eq_constB_mul_gamma hH0 hH1 hHne,
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (by linarith)).ne']

/-- Power-series corollary of `fbmKernel_eq_hypergeometric` on the convergence disc
`0 < τ < t < 2 * τ` (where `1 - t / τ ∈ (-1, 0)`), identifying `Real.ordinaryHypergeometricPfaff`
with the Gaussian hypergeometric series `ordinaryHypergeometric`. -/
theorem fbmKernel_eq_hypergeometric_series {H t τ : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hτ : 0 < τ) (hτt : τ < t) (ht2τ : t < 2 * τ) :
    fbmKernel H t τ =
      (fbmConstA H / Real.Gamma (H + 1 / 2)) * (t - τ) ^ (H - 1 / 2) *
        ordinaryHypergeometric (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) := by
  have hc : ∀ n : ℕ, (H + 1 / 2) + (n : ℝ) ≠ 0 := fun n ↦ by positivity
  have hx₁ : -1 < 1 - t / τ := by
    have : t / τ < 2 := (div_lt_iff₀ hτ).mpr (by linarith)
    linarith
  have hx₂ : 1 - t / τ < 1 / 2 := by
    have : 1 < t / τ := (one_lt_div hτ).mpr hτt
    linarith
  rw [fbmKernel_eq_hypergeometric hH0 hH1 hτ hτt,
    Real.ordinaryHypergeometricPfaff_eq_of_Ioo _ _ hc hx₁ hx₂]

/-- Counterexample to the printed hypergeometric kernel formula in Section 2 (line 131) of the
paper: omitting the `1 / Real.Gamma (H + 1 / 2)` factor is false on `H ∈ (0, 1)`, `0 < τ < t`. -/
theorem fbmKernel_hypergeometric_printed_false :
    ¬ ∀ H ∈ Ioo (0 : ℝ) 1, ∀ t τ : ℝ, 0 < τ → τ < t →
      fbmKernel H t τ =
        fbmConstA H * (t - τ) ^ (H - 1 / 2) *
          Real.ordinaryHypergeometricPfaff (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - t / τ) := by
  intro h
  have hGamma_one : ∀ H ∈ Ioo (0 : ℝ) 1, Real.Gamma (H + 1 / 2) = 1 := by
    intro H hH
    have h1 := h H hH (3 / 2) 1 (by norm_num) (by norm_num)
    have h2 := fbmKernel_eq_hypergeometric hH.1 hH.2 (t := 3 / 2) (τ := 1)
      (by norm_num) (by norm_num)
    have hG_ne : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hH.1])).ne'
    set X : ℝ := fbmConstA H * ((3 / 2 : ℝ) - 1) ^ (H - 1 / 2) *
      Real.ordinaryHypergeometricPfaff (1 / 2 - H) (H - 1 / 2) (H + 1 / 2) (1 - (3 / 2 : ℝ) / 1)
    have hX_ne : X ≠ 0 := by
      rw [← h1]; exact (fbmKernel_pos hH.1 hH.2 (by norm_num) (by norm_num)).ne'
    have h2' : fbmKernel H (3 / 2) 1 = X / Real.Gamma (H + 1 / 2) := by
      rw [h2]; dsimp only [X]; ring
    exact mul_left_cancel₀ hX_ne (by linarith [(div_eq_iff hG_ne).mp (h2'.symm.trans h1)] :
      X * Real.Gamma (H + 1 / 2) = X * 1)
  have hG34 : Real.Gamma (3 / 4 : ℝ) = 1 := by
    have h := hGamma_one (1 / 4) ⟨by norm_num, by norm_num⟩
    rwa [show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num] at h
  have hG54 : Real.Gamma (5 / 4 : ℝ) = 1 := by
    have h := hGamma_one (3 / 4) ⟨by norm_num, by norm_num⟩
    rwa [show (3 / 4 : ℝ) + 1 / 2 = 5 / 4 by norm_num] at h
  have hG14 : Real.Gamma (1 / 4 : ℝ) = 4 := by
    have hrec : Real.Gamma (5 / 4 : ℝ) = (1 / 4) * Real.Gamma (1 / 4 : ℝ) := by
      rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    linarith
  have hrefl : Real.Gamma (1 / 4 : ℝ) * Real.Gamma (3 / 4 : ℝ) =
      Real.pi / Real.sin (Real.pi / 4) := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
    rwa [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      show Real.pi * (1 / 4) = Real.pi / 4 by ring] at h
  rw [hG14, hG34, mul_one, Real.sin_pi_div_four] at hrefl
  have h1 : 4 * (Real.sqrt 2 / 2) = Real.pi := (eq_div_iff (by positivity)).mp hrefl
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith [Real.pi_gt_three]

end HypergeometricRepresentation
end Papers.arxiv_2412_12207
end
