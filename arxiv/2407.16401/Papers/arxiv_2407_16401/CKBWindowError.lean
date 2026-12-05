module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "Some remarks on regularized Shannon sampling formulas", arXiv:2407.16401,
   https://arxiv.org/abs/2407.16401, DOI: https://doi.org/10.1007/s10543-025-01081-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.KaiserBessel.Window
public import Papers.arxiv_2407_16401.ApproxError
public import Papers.arxiv_2407_16401.CKBLemmas

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Error Analysis for the Continuous Kaiser–Bessel Window and Decay-Rate Comparisons

Formalizes Sections 5 and 6 of Kircheis, Potts, and Tasche (*Some remarks on regularized Shannon
sampling formulas*, `arXiv:2407.16401`): Bochner–Fourier transform and $L^1(\mathbb{R})$
integrability of `cKBWindow`, inner Struve/sine-integral bound on $\Delta_{\mathrm{cKB},1}$,
4-interval bound $\int_1^\infty |\mathrm{sinc}(\beta\sqrt{\nu^2-1}) -
\mathrm{sinc}(\beta\nu)|\,\mathrm{d}\nu < 1$ ($\beta \ge \pi$), `approxerrorcKB`
(`Theorem:approxerrorcKB`), `OptCKBShapeConjecture` (`conj:opt_cKB`), `ex:opt_params_cKB`, and
Section 6 comparisons with the $\sinh$-type and Gaussian windows.

## Source correspondence & errata

`arxiv.tex`: Sections 5–6 (`Theorem:approxerrorcKB`, `eq:err_cKB`,
`conj:opt_cKB`, `ex:opt_params_cKB`). None in this module; `approxerrorcKB` uses
`approxerror_repaired_of_bound_le` and the `< 1` tail bound to absorb `Δ_{cKB,2}` and
`∑_{n ≠ 0} |c_n(ω)|` within the literal Section 5 bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_16401

open Filter MeasureTheory PaperLib Set
open scoped Topology FourierTransform InnerProductSpace

/-! ### Bochner–Fourier transform and integrability of `cKBWindow` -/

/-- Complex-valued integrability of `cKBWindow β m` for `0 < m`. -/
theorem integrable_cKBWindow_complex (β : ℝ) {m : ℝ} (hm : 0 < m) :
    Integrable (fun t : ℝ ↦ (cKBWindow β m t : ℂ)) volume :=
  Complex.ofRealCLM.integrable_comp (integrable_cKBWindow β hm)

/-- Exact global Bochner–Fourier transform of `cKBWindow β m` in terms of `Real.sincSq` and
`Real.sinc`, valid for all `τ : ℝ` when `0 < β` and `0 < m`. -/
theorem bochnerFourier_cKBWindow {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (τ : ℝ) :
    bochnerFourier (fun t : ℝ ↦ (cKBWindow β m t : ℂ)) τ =
      (((m * Real.sqrt 2 / ((Real.besselI 0 β - 1) * Real.sqrt Real.pi)) *
        (Real.sincSq ((m * τ) ^ 2 - β ^ 2) - Real.sinc (m * τ)) : ℝ) : ℂ) := by
  rw [bochnerFourier_def, Module.finrank_self ℝ, Nat.cast_one, Complex.real_smul]
  let f : ℝ → ℂ := fun t ↦ Complex.exp (-(⟪t, τ⟫_ℝ : ℂ) * Complex.I) • (cKBWindow β m t : ℂ)
  change (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ t : ℝ, f t = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-m) m) (fun t ht ↦ by
        simp [f, cKBWindow_eq_zero_of_lt (not_le.mp fun hle ↦ ht (abs_le.mp hle))]),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -m ≤ m)]
  have hsub' : ∫ t in (-m)..m, f t = (m : ℂ) * ∫ u in (-1 : ℝ)..1, f (m * u) := by
    simpa [mul_neg, mul_one, ← mul_assoc, mul_inv_cancel₀
      (by exact_mod_cast hm.ne' : (m : ℂ) ≠ 0)] using (congrArg (fun x : ℂ ↦ (m : ℂ) * x)
      (intervalIntegral.integral_comp_mul_left f hm.ne' (a := (-1 : ℝ)) (b := 1))).symm
  let d : ℝ := Real.besselI 0 β - 1; have hd_pos : 0 < d := sub_pos.mpr (one_lt_besselI_zero hβ)
  have hcb0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  have hcongr : ∫ u in (-1 : ℝ)..1, f (m * u) = ((d⁻¹ : ℝ) : ℂ) * ∫ u in (-1 : ℝ)..1,
      ((Real.besselI 0 (β * Real.sqrt (1 - u ^ 2)) : ℂ) *
          Complex.exp (Complex.I * (-(m * τ) : ℝ) * u) -
        (1 : ℂ) * Complex.exp (Complex.I * (-(m * τ) : ℝ) * u)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have hmu : |m * u| ≤ m := by
      rw [abs_mul, abs_of_pos hm]; exact mul_le_of_le_one_right hm.le (abs_le.mpr hu)
    dsimp only [f]; rw [cKBWindow_of_le hmu, mul_div_cancel_left₀ u hm.ne', smul_eq_mul,
      RCLike.inner_apply, conj_trivial, Complex.ofReal_div, div_eq_inv_mul, ← Complex.ofReal_inv,
      show -((τ * (m * u) : ℝ) : ℂ) * Complex.I = Complex.I * (-(m * τ) : ℝ) * (u : ℂ) by
        push_cast; ring]; dsimp only [d]; push_cast; ring
  have h0 : ∫ u in (-1 : ℝ)..1, (1 : ℂ) * Complex.exp (Complex.I * (-(m * τ) : ℝ) * u) =
      2 * (Real.sincSq ((-(m * τ)) ^ 2 - 0 ^ 2) : ℂ) := by
    simpa [Real.besselI_zero] using Real.integral_besselI_zero_sqrt_one_sub_sq_cexp 0 (-(m * τ))
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ (Real.besselI 0 (β * Real.sqrt (1 - u ^ 2)) : ℂ) *
      Complex.exp (Complex.I * (-(m * τ) : ℝ) * u)) volume (-1) 1 :=
    ((Complex.continuous_ofReal.comp (hcb0.comp (by fun_prop))).mul
      (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ (1 : ℂ) * Complex.exp (Complex.I * (-(m * τ) : ℝ) * u)) volume (-1) 1 :=
    (continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable (-1) 1
  have hconst : ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * m * d⁻¹ * 2 =
      m * Real.sqrt 2 / ((Real.besselI 0 β - 1) * Real.sqrt Real.pi) := by
    rw [two_pi_rpow_neg_half_eq_inv_sqrt, Real.sqrt_mul (by positivity)]; dsimp [d]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
      hd_pos.ne']; rw [Real.sq_sqrt (by positivity)]
  rw [hsub', hcongr, intervalIntegral.integral_sub hint1 hint2,
    Real.integral_besselI_zero_sqrt_one_sub_sq_cexp β (-(m * τ)), h0]
  simp only [neg_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Real.sincSq_sq]; rw [← hconst]; push_cast; ring

/-- Inner frequency branch (`m * |τ| < β`) of `bochnerFourier (cKBWindow β m)`. -/
theorem bochnerFourier_cKBWindow_inner {β m τ : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hτ : m * |τ| < β) :
    bochnerFourier (fun t : ℝ ↦ (cKBWindow β m t : ℂ)) τ =
      (((m * Real.sqrt 2 / ((Real.besselI 0 β - 1) * Real.sqrt Real.pi)) *
        (Real.sinh (β * Real.sqrt (1 - (m * τ / β) ^ 2)) /
          (β * Real.sqrt (1 - (m * τ / β) ^ 2)) - Real.sinc (m * τ)) : ℝ) : ℂ) := by
  rw [bochnerFourier_cKBWindow hβ hm τ]
  have h1m : 0 < 1 - (m * τ / β) ^ 2 := sub_pos.mpr (by
    rw [div_pow, div_lt_one (pow_pos hβ 2), ← sq_abs (m * τ)]
    nlinarith [show |m * τ| < β by simpa [abs_mul, abs_of_pos hm] using hτ, abs_nonneg (m * τ)])
  rw [show (m * τ) ^ 2 - β ^ 2 = -(β * Real.sqrt (1 - (m * τ / β) ^ 2)) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt h1m.le, div_pow]; field_simp [hβ.ne']; ring,
    Real.sincSq_neg_sq (mul_pos hβ (Real.sqrt_pos.mpr h1m)).ne']

/-- Outer frequency branch (`β < m * |τ|`) of `bochnerFourier (cKBWindow β m)`. -/
theorem bochnerFourier_cKBWindow_outer {β m τ : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hτ : β < m * |τ|) :
    bochnerFourier (fun t : ℝ ↦ (cKBWindow β m t : ℂ)) τ =
      (((m * Real.sqrt 2 / ((Real.besselI 0 β - 1) * Real.sqrt Real.pi)) *
        (Real.sinc (β * Real.sqrt ((m * τ / β) ^ 2 - 1)) - Real.sinc (m * τ)) : ℝ) : ℂ) := by
  rw [bochnerFourier_cKBWindow hβ hm τ]
  have hgt : 1 < (m * τ / β) ^ 2 := by
    rw [div_pow, one_lt_div (pow_pos hβ 2), ← sq_abs (m * τ)]
    nlinarith [show β < |m * τ| by simpa [abs_mul, abs_of_pos hm] using hτ]
  rw [show (m * τ) ^ 2 - β ^ 2 = (β * Real.sqrt ((m * τ / β) ^ 2 - 1)) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hgt.le), div_pow]; field_simp [hβ.ne'],
    Real.sincSq_sq]

/-- Global `L¹(ℝ)` integrability of `bochnerFourier (cKBWindow β m)` for `0 < β` and `0 < m`. -/
theorem integrable_bochnerFourier_cKBWindow {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    Integrable (bochnerFourier (fun t : ℝ ↦ (cKBWindow β m t : ℂ))) volume := by
  let pref : ℝ := m * Real.sqrt 2 / ((Real.besselI 0 β - 1) * Real.sqrt Real.pi)
  let F : ℝ → ℂ := fun τ ↦
    ((pref * (Real.sincSq ((m * τ) ^ 2 - β ^ 2) - Real.sinc (m * τ)) : ℝ) : ℂ)
  rw [show bochnerFourier (fun t : ℝ ↦ (cKBWindow β m t : ℂ)) = F from
    funext (bochnerFourier_cKBWindow hβ hm)]
  have hcont : Continuous F := Complex.continuous_ofReal.comp (continuous_const.mul
    ((Real.continuous_sincSq.comp (by fun_prop)).sub (Real.continuous_sinc.comp (by fun_prop))))
  let R : ℝ := max (2 * (β / m)) 1; have hR1 : 1 ≤ R := le_max_right _ _
  obtain ⟨τ₀, _, hτ₀⟩ := isCompact_Icc.exists_isMaxOn (α := ℝ)
    (⟨0, by linarith, by linarith⟩ : (Set.Icc (-R) R).Nonempty) hcont.norm.continuousOn
  let C : ℝ := max (max 0 ‖F τ₀‖ * (1 + R ^ 2)) (|pref| * (4 * (β / m) ^ 2))
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (.of_forall fun τ ↦ ?_)
  by_cases hτ : |τ| ≤ R
  · refine (le_mul_inv_iff₀ (by positivity)).mpr ?_
    have hsq : 1 + τ ^ 2 ≤ 1 + R ^ 2 := by nlinarith [(abs_le.mp hτ).1, (abs_le.mp hτ).2]
    exact (mul_le_mul ((hτ₀ (abs_le.mp hτ)).trans (le_max_right _ _)) hsq (by positivity)
      (le_max_left _ _)).trans (le_max_left _ _)
  · have hR_lt : R < |τ| := not_le.mp hτ; let ν : ℝ := (m / β) * |τ|
    have hν : 1 ≤ ν := by
      rw [show ν = |τ| / (β / m) by dsimp [ν]; field_simp [hβ.ne', hm.ne']]
      exact (one_le_div (by positivity)).mpr (by linarith [le_max_left (2 * (β / m)) 1])
    have hrad : (m * τ) ^ 2 - β ^ 2 = (β * Real.sqrt (ν ^ 2 - 1)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith)]; dsimp [ν]; rw [mul_pow, sq_abs]
      field_simp [hβ.ne']
    have hsinc_eq : Real.sinc (m * τ) = Real.sinc (β * ν) := by
      rw [show β * ν = m * |τ| by dsimp [ν]; field_simp [hβ.ne']]
      rcases abs_choice τ with h | h <;> simp [h, Real.sinc_neg]
    have hF_bd : ‖F τ‖ ≤ |pref| * (2 / ν ^ 2) := by
      dsimp [F]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hrad, Real.sincSq_sq, hsinc_eq]
      exact mul_le_mul_of_nonneg_left (abs_sinc_sqrt_sq_sub_one_sub_sinc_le hβ hν) (abs_nonneg _)
    have hτ_sq_pos : 0 < τ ^ 2 := by nlinarith [sq_abs τ, hR1.trans_lt hR_lt]
    have h1 : (τ ^ 2)⁻¹ ≤ 2 * (1 + τ ^ 2)⁻¹ := (le_mul_inv_iff₀ (by positivity)).mpr
      ((inv_mul_le_iff₀ hτ_sq_pos).mpr (by nlinarith [sq_abs τ, hR1.trans_lt hR_lt]))
    have h2nu : 2 / ν ^ 2 ≤ 4 * (β / m) ^ 2 * (1 + τ ^ 2)⁻¹ :=
      (show 2 / ν ^ 2 = 2 * (β / m) ^ 2 * (τ ^ 2)⁻¹ by
        dsimp [ν]; rw [mul_pow, sq_abs]; field_simp [hβ.ne', hm.ne', hτ_sq_pos.ne']).trans_le
        ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))
    exact hF_bd.trans ((mul_le_mul_of_nonneg_left h2nu (abs_nonneg _)).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- Vanishing of the truncation error constant `errorConstE2 (cKBWindow β m) m = 0`
for `0 < m`. -/
theorem errorConstE2_cKBWindow_eq_zero {β : ℝ} {m : ℕ} (hm : 0 < m) :
    errorConstE2 (cKBWindow β (m : ℝ)) m = 0 := by
  refine errorConstE2_eq_zero_of_support fun t ht ↦ ?_
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  rcases ht.eq_or_lt with rfl | hlt
  · exact cKBWindow_eq_zero_of_abs_eq (by positivity) (abs_of_pos ht_pos)
  · exact cKBWindow_eq_zero_of_lt (by rwa [abs_of_pos ht_pos])

/-! ### Inner integral and `Δ_{cKB, 1}` bound -/

/-- Exact inner integral evaluation via `sin θ` substitution and `Real.modStruveL 0`:
`∫ ν in 0..1, sinh (β √(1 - ν^2)) / (β √(1 - ν^2)) = (π / (2 β)) * L_0(β)`. -/
theorem integral_sinh_div_sqrt_one_sub_sq {β : ℝ} (hβ : 0 < β) :
    ∫ ν in (0 : ℝ)..1,
        Real.sinh (β * Real.sqrt (1 - ν ^ 2)) / (β * Real.sqrt (1 - ν ^ 2)) =
      (Real.pi / (2 * β)) * Real.modStruveL 0 β := by
  let h : ℝ → ℝ := fun ν ↦ Real.sinh (β * Real.sqrt (1 - ν ^ 2)) / (β * Real.sqrt (1 - ν ^ 2))
  have himg : Real.sin '' Set.Ioo 0 (Real.pi / 2) = Set.Ioo 0 1 := by
    ext ν; refine ⟨?_, fun hν ↦ ⟨Real.arcsin ν, ⟨Real.arcsin_pos.mpr hν.1,
      Real.arcsin_lt_pi_div_two.mpr hν.2⟩, Real.sin_arcsin (by linarith [hν.1]) hν.2.le⟩⟩
    rintro ⟨θ, hθ, rfl⟩
    exact ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]),
      (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.le⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2).trans_eq Real.sin_pi_div_two⟩
  have hinj : Set.InjOn Real.sin (Set.Ioo 0 (Real.pi / 2)) := Real.strictMonoOn_sin.injOn.mono
    (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by linarith [Real.pi_pos])))
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_sin θ).hasDerivWithinAt) hinj h
  have hsub_eq : ∫ ν in (0 : ℝ)..1, h ν =
      ∫ θ in Set.Ioo 0 (Real.pi / 2), Real.sinh (β * Real.cos θ) / β := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← himg, hsub]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    dsimp only [h]; rw [abs_of_pos hcos, smul_eq_mul, show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by
      linarith [Real.sin_sq_add_cos_sq θ], Real.sqrt_sq hcos.le]; field_simp [hβ.ne', hcos.ne']
  rw [hsub_eq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    intervalIntegral.integral_div, show (∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sinh (β * Real.cos θ)) = (Real.pi / 2) * Real.modStruveL 0 β by
        rw [Real.modStruveL_zero_eq_intervalIntegral β]; field_simp [Real.pi_ne_zero]]; ring

/-- Exact inner `sinc` integral: `∫ ν in 0..1, sinc (β ν) = Si(β) / β` for `β ≠ 0`. -/
theorem integral_sinc_mul_zero_one {β : ℝ} (hβ : β ≠ 0) :
    ∫ ν in (0 : ℝ)..1, Real.sinc (β * ν) = Real.sineIntegral β / β := by
  have h := intervalIntegral.integral_comp_mul_left Real.sinc hβ (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at h; rw [h, Real.sineIntegral_def, inv_mul_eq_div]

private lemma integral_sincSq_sub_sinc_zero_one {β : ℝ} (hβ : 0 < β) :
    ∫ ν in (0 : ℝ)..1, (Real.sincSq (β ^ 2 * ν ^ 2 - β ^ 2) - Real.sinc (β * ν)) =
      (Real.pi / (2 * β)) * Real.modStruveL 0 β - Real.sineIntegral β / β := by
  rw [intervalIntegral.integral_sub (f := fun ν ↦ Real.sincSq (β ^ 2 * ν ^ 2 - β ^ 2))
      (g := fun ν ↦ Real.sinc (β * ν))
      ((Real.continuous_sincSq.comp (by fun_prop)).intervalIntegrable 0 1)
      ((Real.continuous_sinc.comp (by fun_prop)).intervalIntegrable 0 1),
    integral_sinc_mul_zero_one hβ.ne', ← integral_sinh_div_sqrt_one_sub_sq hβ]
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with ν hν1 hν
  rw [Set.uIoc_of_le zero_le_one] at hν
  have h1m : 0 < 1 - ν ^ 2 := by nlinarith [hν.1.le, lt_of_le_of_ne hν.2 (by simpa using hν1)]
  rw [show β ^ 2 * ν ^ 2 - β ^ 2 = -(β * Real.sqrt (1 - ν ^ 2)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt h1m.le]; ring,
    Real.sincSq_neg_sq (mul_pos hβ (Real.sqrt_pos.mpr h1m)).ne']

/-- Bound on the inner contribution `Δ_{cKB,1}` for `π ≤ β`:
`|1 - (2 β / (π (I_0(β) - 1))) ∫_0^1 (sincSq(β^2 ν^2 - β^2) - sinc(β ν)) dν|
 ≤ 1 / (2 (I_0(β) - 1))`. -/
theorem abs_deltaCKB1_le {β : ℝ} (hβ : Real.pi ≤ β) :
    |1 - (2 * β / (Real.pi * (Real.besselI 0 β - 1))) *
        ∫ ν in (0 : ℝ)..1,
          (Real.sincSq (β ^ 2 * ν ^ 2 - β ^ 2) - Real.sinc (β * ν))| ≤
      1 / (2 * (Real.besselI 0 β - 1)) := by
  have hβ_pos := Real.pi_pos.trans_le hβ
  have hd_pos : 0 < Real.besselI 0 β - 1 := sub_pos.mpr (one_lt_besselI_zero hβ_pos)
  rw [integral_sincSq_sub_sinc_zero_one hβ_pos,
    show 1 - (2 * β / (Real.pi * (Real.besselI 0 β - 1))) *
        ((Real.pi / (2 * β)) * Real.modStruveL 0 β - Real.sineIntegral β / β) =
      (Real.besselI 0 β - Real.modStruveL 0 β - 1 + 2 / Real.pi * Real.sineIntegral β) /
        (Real.besselI 0 β - 1) by field_simp [hβ_pos.ne', Real.pi_ne_zero, hd_pos.ne']; ring,
    abs_div, abs_of_pos hd_pos]
  exact (div_le_div_of_nonneg_right (abs_besselI_sub_modStruveL_le hβ) hd_pos.le).trans_eq
    (by rw [div_div, mul_comm])

/-! ### 4-interval elementary bound on `∫_1^∞ |sinc(β √(ν^2 - 1)) - sinc(β ν)| dν` -/

/-- Global tail integrability of `ν ↦ |sinc(β √(ν^2 - 1)) - sinc(β ν)|` on `(1, ∞)`. -/
theorem integrableOn_abs_sinc_sqrt_sq_sub_one_sub_sinc_Ioi {β : ℝ} (hβ : 0 < β) :
    IntegrableOn
      (fun ν : ℝ ↦ |Real.sinc (β * Real.sqrt (ν ^ 2 - 1)) - Real.sinc (β * ν)|)
      (Set.Ioi 1) volume := by
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul 2).mono'
    (((Real.continuous_sinc.comp (by fun_prop)).sub
      (Real.continuous_sinc.comp (by fun_prop))).abs.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  refine (abs_sinc_sqrt_sq_sub_one_sub_sinc_le hβ (Set.mem_Ioi.mp hν).le).trans_eq ?_
  rw [Real.rpow_neg (zero_lt_one.trans hν).le, Real.rpow_two]; ring

private lemma abs_sinc_le_inv_of_pos {x : ℝ} (hx : 0 < x) : |Real.sinc x| ≤ x⁻¹ := by
  rw [Real.sinc_of_ne_zero hx.ne', abs_div, abs_of_pos hx, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) hx.le

private lemma integral_Icc_le_of_mul_inv_sq {g : ℝ → ℝ} (hg : Continuous g) {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hpt : ∀ ν ∈ Set.Icc a b, g ν ≤ c * (1 / ν ^ 2)) :
    ∫ ν in a..b, g ν ≤ c * (1 / a - 1 / b) := by
  have hne : ∀ ν ∈ Set.uIcc a b, ν ≠ 0 := fun ν hν ↦
    (ha.trans_le ((Set.uIcc_of_le hab ▸ hν).1)).ne'
  have hcont : ContinuousOn (fun ν : ℝ ↦ (1 : ℝ) / ν ^ 2) (Set.uIcc a b) :=
    continuousOn_const.div (continuous_pow 2).continuousOn fun ν hν ↦ pow_ne_zero 2 (hne ν hν)
  exact (intervalIntegral.integral_mono_on hab (hg.intervalIntegrable _ _)
    (hcont.const_mul c).intervalIntegrable hpt).trans_eq (by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ν hν ↦ ((hasDerivAt_const ν (-1 : ℝ)).div (hasDerivAt_id' ν)
        (hne ν hν)).congr_deriv (by simp)) hcont.intervalIntegrable]; dsimp; ring)

private lemma integral_Ioi_le_of_mul_inv_sq {g : ℝ → ℝ} {a c : ℝ} (ha : 0 < a)
    (hg : IntegrableOn g (Set.Ioi a) volume) (hpt : ∀ ν ∈ Set.Ioi a, g ν ≤ c * (1 / ν ^ 2)) :
    ∫ ν in Set.Ioi a, g ν ≤ c * (1 / a) := by
  have hinv_eq : ∀ ν ∈ Set.Ioi a, ν ^ (-2 : ℝ) = (1 : ℝ) / ν ^ 2 := fun ν hν ↦ by
    rw [Real.rpow_neg (ha.trans (Set.mem_Ioi.mp hν)).le, Real.rpow_two, one_div]
  have hmono := setIntegral_mono_on hg (((integrableOn_Ioi_rpow_of_lt
    (by norm_num : (-2 : ℝ) < -1) ha).congr_fun hinv_eq measurableSet_Ioi).const_mul c)
    measurableSet_Ioi hpt
  rw [integral_const_mul, ← setIntegral_congr_fun measurableSet_Ioi hinv_eq,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha,
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one] at hmono
  exact hmono.trans_eq (by ring)

private lemma abs_sinc_diff_le_of_lower {β a u₀ c ν : ℝ} (hβ : Real.pi ≤ β) (ha : 1 < a)
    (hu₀ : 0 < u₀) (hc : 0 < c) (hν : a ≤ ν)
    (h1 : u₀ ≤ Real.sqrt (ν ^ 2 - 1)) (h2 : c * ν ≤ Real.sqrt (ν ^ 2 - 1)) :
    |Real.sinc (β * Real.sqrt (ν ^ 2 - 1)) - Real.sinc (β * ν)| ≤
      ((3 * u₀)⁻¹ + 1) / (1 + c) * (1 / ν ^ 2) := by
  have hβ_gt3 := Real.pi_gt_three.trans_le hβ; have hβ_pos := zero_lt_three.trans hβ_gt3
  have hν_pos : 0 < ν := (zero_lt_one.trans ha).trans_le hν
  have hrad_pos : 0 < ν ^ 2 - 1 := by nlinarith
  let u : ℝ := β * Real.sqrt (ν ^ 2 - 1); let v : ℝ := β * ν
  have hu_pos : 0 < u := mul_pos hβ_pos (Real.sqrt_pos.mpr hrad_pos)
  have hv_pos : 0 < v := mul_pos hβ_pos hν_pos
  have huv : u < v := mul_lt_mul_of_pos_left (by nlinarith [Real.sq_sqrt hrad_pos.le]) hβ_pos
  have hsplit : |Real.sinc u - Real.sinc v| ≤ (|Real.sinc u| + 1) * ((v - u) / v) := by
    rw [show Real.sinc u - Real.sinc v = Real.sinc u * ((v - u) / v) + (Real.sin u - Real.sin v) /
      v by rw [Real.sinc_of_ne_zero hu_pos.ne', Real.sinc_of_ne_zero hv_pos.ne']
           field_simp [hu_pos.ne', hv_pos.ne']; ring]
    have hsin : |(Real.sin u - Real.sin v) / v| ≤ (v - u) / v := by
      rw [abs_div, abs_of_pos hv_pos]
      exact div_le_div_of_nonneg_right ((Real.abs_sin_sub_sin_le u v).trans_eq
        (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr huv)])) hv_pos.le
    refine (abs_add_le _ _).trans ((add_le_add (by
      rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr huv.le) hv_pos.le)]) hsin).trans_eq
      (by ring))
  have hsinc_u : |Real.sinc u| ≤ (3 * u₀)⁻¹ :=
    (abs_sinc_le_inv_of_pos hu_pos).trans (inv_anti₀ (by positivity) (by dsimp [u]; nlinarith))
  have hratio : (v - u) / v ≤ 1 / (1 + c) * (1 / ν ^ 2) := by
    rw [show (v - u) / v = 1 / (ν * (ν + Real.sqrt (ν ^ 2 - 1))) by
        dsimp [u, v]
        field_simp [hβ_pos.ne', hν_pos.ne', (by positivity : 0 < ν + √(ν ^ 2 - 1))]
        nlinarith [Real.sq_sqrt hrad_pos.le], one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  exact hsplit.trans ((mul_le_mul (add_le_add hsinc_u le_rfl) hratio
    (div_nonneg (sub_nonneg.mpr huv.le) hv_pos.le) (by positivity)).trans_eq (by ring))

/-- Elementary 4-interval bound: for `π ≤ β`,
`∫_1^∞ |sinc(β √(ν^2 - 1)) - sinc(β ν)| dν < 1`. -/
theorem integral_Ioi_abs_sinc_sqrt_sq_sub_one_sub_sinc_lt_one {β : ℝ} (hβ : Real.pi ≤ β) :
    ∫ ν in Set.Ioi (1 : ℝ),
        |Real.sinc (β * Real.sqrt (ν ^ 2 - 1)) - Real.sinc (β * ν)| < 1 := by
  have hβ_gt3 := Real.pi_gt_three.trans_le hβ; have hβ_pos := zero_lt_three.trans hβ_gt3
  let g : ℝ → ℝ := fun ν ↦ |Real.sinc (β * Real.sqrt (ν ^ 2 - 1)) - Real.sinc (β * ν)|
  have hg_int := integrableOn_abs_sinc_sqrt_sq_sub_one_sub_sinc_Ioi hβ_pos
  have hg_cont : Continuous g := ((Real.continuous_sinc.comp (by fun_prop)).sub
    (Real.continuous_sinc.comp (by fun_prop))).abs
  have hsp {a b : ℝ} (hab : a ≤ b) (ha : 1 ≤ a) :
      ∫ ν in Set.Ioi a, g ν = (∫ ν in a..b, g ν) + ∫ ν in Set.Ioi b, g ν := by
    have hsub := hg_int.mono_set (Set.Ioi_subset_Ioi ha)
    rw [← Set.Ioc_union_Ioi_eq_Ioi hab, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hsub.mono_set Set.Ioc_subset_Ioi_self)
      (hsub.mono_set (Set.Ioi_subset_Ioi hab)), intervalIntegral.integral_of_le hab]
  have hp1 : ∫ ν in (1 : ℝ)..(13 / 12), g ν ≤ 2 / 13 :=
    (integral_Icc_le_of_mul_inv_sq hg_cont (c := 2) zero_lt_one (by norm_num) fun ν hν ↦
      (abs_sinc_sqrt_sq_sub_one_sub_sinc_le hβ_pos hν.1).trans_eq (by ring)).trans_eq
      (by norm_num)
  have hp2 : ∫ ν in (13 / 12 : ℝ)..(5 / 4), g ν ≤ 12 / 65 := by
    refine (intervalIntegral.integral_mono_on (g := fun _ ↦ (72 / 65 : ℝ)) (by norm_num)
      (hg_cont.intervalIntegrable _ _) intervalIntegrable_const fun ν hν ↦ ?_).trans_eq
      (by simp; norm_num)
    have hsq := Real.le_sqrt_of_sq_le (by nlinarith [hν.1] : (5 / 12 : ℝ) ^ 2 ≤ ν ^ 2 - 1)
    have h1 : |Real.sinc (β * Real.sqrt (ν ^ 2 - 1))| ≤ 4 / 5 := (abs_sinc_le_inv_of_pos
      (by nlinarith)).trans ((inv_anti₀ (by norm_num) (by nlinarith : (5 / 4 : ℝ) ≤ _)).trans_eq
      (by norm_num))
    have h2 : |Real.sinc (β * ν)| ≤ 4 / 13 := (abs_sinc_le_inv_of_pos (by nlinarith [hν.1])).trans
      ((inv_anti₀ (by norm_num) (by nlinarith [hν.1] : (13 / 4 : ℝ) ≤ _)).trans_eq (by norm_num))
    exact (abs_sub _ _).trans (by linarith)
  have hp3 : ∫ ν in (5 / 4 : ℝ)..(5 / 3), g ν ≤ 13 / 72 :=
    (integral_Icc_le_of_mul_inv_sq hg_cont (c := ((3 * (3 / 4 : ℝ))⁻¹ + 1) / (1 + 3 / 5))
      (by norm_num) (by norm_num) fun ν hν ↦ abs_sinc_diff_le_of_lower hβ (by norm_num)
        (by norm_num) (by norm_num) hν.1 (Real.le_sqrt_of_sq_le (by nlinarith [hν.1]))
        (Real.le_sqrt_of_sq_le (by nlinarith [hν.1]))).trans_eq (by norm_num)
  have hp4 : ∫ ν in Set.Ioi (5 / 3 : ℝ), g ν ≤ 5 / 12 :=
    (integral_Ioi_le_of_mul_inv_sq (by norm_num)
      (hg_int.mono_set (Set.Ioi_subset_Ioi (by norm_num))) fun ν hν ↦ by
        have hmem := Set.mem_Ioi.mp hν
        exact abs_sinc_diff_le_of_lower hβ (by norm_num) (u₀ := 4 / 3) (c := 4 / 5)
          (by norm_num) (by norm_num) hmem.le (Real.le_sqrt_of_sq_le (by nlinarith))
          (Real.le_sqrt_of_sq_le (by nlinarith))).trans_eq (by norm_num)
  change ∫ ν in Set.Ioi (1 : ℝ), g ν < 1; linarith [hsp (by norm_num : (1 : ℝ) ≤ 13 / 12) le_rfl,
    hsp (by norm_num : (13 / 12 : ℝ) ≤ 5 / 4) (by norm_num),
    hsp (by norm_num : (5 / 4 : ℝ) ≤ 5 / 3) (by norm_num)]

/-! ### Combined regularization/aliasing bound and `Theorem:approxerrorcKB` -/

private lemma beta_ge_pi_of_delta_le {m : ℕ} (hm : 2 ≤ m) {δ β : ℝ}
    (hδ : δ ≤ ((m : ℝ) - 1) / m * Real.pi) (hβ : β = (m : ℝ) * (Real.pi - δ)) :
    Real.pi ≤ β := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmδ : (m : ℝ) * δ ≤ ((m : ℝ) - 1) * Real.pi := (mul_le_mul_of_nonneg_left hδ hm_pos.le
    ).trans_eq (by rw [← mul_assoc, mul_comm (m : ℝ), div_mul_cancel₀ _ hm_pos.ne'])
  linarith

private lemma one_le_scaled_freq {m : ℕ} (hm : 2 ≤ m) {δ β u : ℝ}
    (hδ : δ ≤ ((m : ℝ) - 1) / m * Real.pi) (hβ : β = (m : ℝ) * (Real.pi - δ))
    (hu : Real.pi - δ ≤ u) : 1 ≤ (m / β) * u := by
  have hβ_pos : 0 < β := Real.pi_pos.trans_le (beta_ge_pi_of_delta_le hm hδ hβ)
  have h3 : (m : ℝ) / β * (Real.pi - δ) = 1 := by
    rw [div_mul_eq_mul_div, ← hβ, div_self hβ_pos.ne']
  linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (m : ℝ) / β)]

private def cKBSpec (β ν : ℝ) : ℝ := Real.sincSq (β ^ 2 * ν ^ 2 - β ^ 2) - Real.sinc (β * ν)

private lemma cKBSpec_neg (β ν : ℝ) : cKBSpec β (-ν) = cKBSpec β ν := by
  dsimp [cKBSpec]; rw [neg_sq, mul_neg, Real.sinc_neg]

private lemma continuous_cKBSpec (β : ℝ) : Continuous (cKBSpec β) :=
  (Real.continuous_sincSq.comp (by fun_prop)).sub (Real.continuous_sinc.comp (by fun_prop))

private lemma cKBSpec_of_one_le {β ν : ℝ} (hν : 1 ≤ ν) :
    cKBSpec β ν = Real.sinc (β * Real.sqrt (ν ^ 2 - 1)) - Real.sinc (β * ν) := by
  dsimp [cKBSpec]; rw [show β ^ 2 * ν ^ 2 - β ^ 2 = (β * Real.sqrt (ν ^ 2 - 1)) ^ 2 by
    rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring, Real.sincSq_sq]

private lemma aliasingCoeff_cKBWindow_eq {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (ω : ℝ) (n : ℤ) :
    aliasingCoeff (cKBWindow β m) ω n = (((β / (Real.pi * (Real.besselI 0 β - 1))) *
      ∫ ν in ((m / β) * (ω + 2 * Real.pi * (n : ℝ) - Real.pi))..
             ((m / β) * (ω + 2 * Real.pi * (n : ℝ) + Real.pi)), cKBSpec β ν : ℝ) : ℂ) := by
  have heq : (fun τ : ℝ ↦ bochnerFourier (fun t : ℝ ↦ (cKBWindow β m t : ℂ)) τ) =
      fun τ ↦ (((m * Real.sqrt 2 / ((Real.besselI 0 β - 1) * Real.sqrt Real.pi)) *
        cKBSpec β ((m / β) * τ) : ℝ) : ℂ) := funext fun τ ↦ by
    rw [bochnerFourier_cKBWindow hβ hm τ]; congr 2; dsimp [cKBSpec]
    rw [show β ^ 2 * ((m / β) * τ) ^ 2 - β ^ 2 = (m * τ) ^ 2 - β ^ 2 by
      rw [mul_pow]; field_simp [hβ.ne'], show β * ((m / β) * τ) = m * τ by field_simp [hβ.ne']]
  have hsub := intervalIntegral.integral_comp_mul_left (cKBSpec β) (by positivity : m / β ≠ 0)
    (a := ω + 2 * Real.pi * (n : ℝ) - Real.pi) (b := ω + 2 * Real.pi * (n : ℝ) + Real.pi)
  rw [smul_eq_mul, inv_div] at hsub
  rw [aliasingCoeff_def, heq, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, hsub, ← Complex.ofReal_mul]; congr 1
  rw [two_pi_rpow_neg_half_eq_inv_sqrt, Real.sqrt_mul (by positivity)]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (sub_pos.mpr (one_lt_besselI_zero hβ)).ne', hm.ne', Real.pi_ne_zero]
  rw [Real.sq_sqrt Real.pi_pos.le]

private lemma norm_aliasingCoeff_cKBWindow_neg {β m ω : ℝ} (hβ : 0 < β) (hm : 0 < m) (n : ℤ) :
    ‖aliasingCoeff (cKBWindow β m) ω (-n)‖ = ‖aliasingCoeff (cKBWindow β m) (-ω) n‖ := by
  rw [aliasingCoeff_cKBWindow_eq hβ hm, aliasingCoeff_cKBWindow_eq hβ hm,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hcomp := intervalIntegral.integral_comp_neg (a := (m / β) * (-ω + 2 * Real.pi * (n : ℝ) -
    Real.pi)) (b := (m / β) * (-ω + 2 * Real.pi * (n : ℝ) + Real.pi)) (cKBSpec β)
  simp_rw [cKBSpec_neg] at hcomp
  rw [show -((m / β) * (-ω + 2 * Real.pi * (n : ℝ) + Real.pi)) = (m / β) * (ω + 2 * Real.pi *
      ((-n : ℤ) : ℝ) - Real.pi) by push_cast; ring, show -((m / β) * (-ω + 2 * Real.pi * (n : ℝ) -
      Real.pi)) = (m / β) * (ω + 2 * Real.pi * ((-n : ℤ) : ℝ) + Real.pi) by push_cast; ring]
    at hcomp; rw [hcomp]

private lemma integral_abs_cKBSpec_Icc_le {β a b : ℝ} (hβ : 0 < β) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ ν in a..b, |cKBSpec β ν| ≤
      ∫ ν in Set.Ioi (1 : ℝ), |Real.sinc (β * Real.sqrt (ν ^ 2 - 1)) - Real.sinc (β * ν)| := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_fun measurableSet_Ioc fun ν hν ↦ by
    rw [cKBSpec_of_one_le (ha.trans hν.1.le)]]
  exact setIntegral_mono_set (integrableOn_abs_sinc_sqrt_sq_sub_one_sub_sinc_Ioi hβ)
    (.of_forall fun _ ↦ abs_nonneg _)
    (LE.le.eventuallySubset fun ν (hν : ν ∈ Set.Ioc a b) ↦ ha.trans_lt hν.1)

private lemma tsum_pos_aliasingCoeff_cKB_le {m : ℕ} (hm : 2 ≤ m) {δ β ω : ℝ}
    (hδ : δ ≤ ((m : ℝ) - 1) / m * Real.pi) (hβ : β = (m : ℝ) * (Real.pi - δ))
    (hω : ω ∈ Set.Icc (-δ) δ) :
    ∑' k : ℕ, ‖aliasingCoeff (cKBWindow β (m : ℝ)) ω ((k + 1 : ℕ) : ℤ)‖ ≤
      (β / (Real.pi * (Real.besselI 0 β - 1))) *
        ∫ ν in Set.Ioi (1 : ℝ), |Real.sinc (β * Real.sqrt (ν ^ 2 - 1)) - Real.sinc (β * ν)| := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hβ_pos := Real.pi_pos.trans_le (beta_ge_pi_of_delta_le hm hδ hβ)
  let c := β / (Real.pi * (Real.besselI 0 β - 1))
  have hc : 0 ≤ c := by have := one_lt_besselI_zero hβ_pos; positivity
  let a : ℕ → ℝ := fun k ↦ (m / β) * (ω + 2 * Real.pi * ((k : ℝ) + 1) - Real.pi)
  have ha0 : 1 ≤ a 0 := one_le_scaled_freq hm hδ hβ (by push_cast; linarith [hω.1])
  have ham (k : ℕ) : a k ≤ a (k + 1) := by
    dsimp [a]; push_cast; nlinarith [show (0 : ℝ) ≤ (m : ℝ) / β * (2 * Real.pi) by positivity]
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  have ha0N : a 0 ≤ a N := by
    induction N with | zero => exact le_rfl | succ N ih => exact ih.trans (ham N)
  calc ∑ k ∈ Finset.range N, ‖aliasingCoeff (cKBWindow β (m : ℝ)) ω ((k + 1 : ℕ) : ℤ)‖
      ≤ c * ∑ k ∈ Finset.range N, ∫ ν in a k..a (k + 1), |cKBSpec β ν| := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [aliasingCoeff_cKBWindow_eq hβ_pos hm_pos, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg hc, show (m / β) * (ω + 2 * Real.pi * (((k + 1 : ℕ) : ℤ) : ℝ) -
            Real.pi) = a k by dsimp [a]; push_cast; ring, show (m / β) * (ω + 2 * Real.pi *
            (((k + 1 : ℕ) : ℤ) : ℝ) + Real.pi) = a (k + 1) by dsimp [a]; push_cast; ring]
        exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs (ham k)) hc
    _ = c * ∫ ν in a 0..a N, |cKBSpec β ν| := by
        rw [intervalIntegral.sum_integral_adjacent_intervals (a := a) fun k _ ↦
          (continuous_cKBSpec β).abs.intervalIntegrable _ _]
    _ ≤ c * ∫ ν in Set.Ioi (1 : ℝ), |Real.sinc (β * √(ν ^ 2 - 1)) - Real.sinc (β * ν)| :=
        mul_le_mul_of_nonneg_left (integral_abs_cKBSpec_Icc_le hβ_pos ha0 ha0N) hc

private lemma integral_cKBSpec_split_symm (β a b : ℝ) :
    ∫ ν in (-a)..b, cKBSpec β ν = (∫ ν in 1..a, cKBSpec β ν) +
      2 * (∫ ν in (0 : ℝ)..1, cKBSpec β ν) + (∫ ν in 1..b, cKBSpec β ν) := by
  have hc := continuous_cKBSpec β
  have hA (x y z : ℝ) : ∫ ν in x..z, cKBSpec β ν = (∫ ν in x..y, cKBSpec β ν) +
      ∫ ν in y..z, cKBSpec β ν := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable x y) (hc.intervalIntegrable y z)).symm
  have hsym (x y : ℝ) : ∫ ν in (-y)..(-x), cKBSpec β ν = ∫ ν in x..y, cKBSpec β ν := by
    simpa [cKBSpec_neg] using
      (intervalIntegral.integral_comp_neg (a := x) (b := y) (cKBSpec β)).symm
  linarith [hA (-a) (-1) b, hA (-1) 1 b, hA (-1) 0 1, hsym 1 a,
    (by simpa using hsym 0 1 : ∫ ν in (-1 : ℝ)..0, cKBSpec β ν = ∫ ν in (0 : ℝ)..1, cKBSpec β ν)]

/-- Combined Section 5 regularization and aliasing bound for `cKBWindow`: for `2 ≤ m`,
`δ ≤ ((m - 1) / m) * π`, `β = m * (π - δ)`, and `ω ∈ [-δ, δ]`,
`‖1 - c_0(ω)‖ + ∑_{n ≠ 0} ‖c_n(ω)‖ ≤ ((7 / 8) * β + (7 / π) * β^2) * exp (-β)`. -/
theorem cKBWindow_aliasing_sum_le {m : ℕ} (hm : 2 ≤ m) {δ : ℝ}
    (hδ : δ ≤ ((m : ℝ) - 1) / m * Real.pi) {β : ℝ} (hβ : β = (m : ℝ) * (Real.pi - δ))
    {ω : ℝ} (hω : ω ∈ Set.Icc (-δ) δ) :
    ‖1 - aliasingCoeff (cKBWindow β (m : ℝ)) ω 0‖ +
        ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff (cKBWindow β (m : ℝ)) ω n.1‖ ≤
      ((7 / 8 : ℝ) * β + (7 / Real.pi) * β ^ 2) * Real.exp (-β) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hβ_ge_pi := beta_ge_pi_of_delta_le hm hδ hβ; have hβ_pos := Real.pi_pos.trans_le hβ_ge_pi
  have hd_pos : 0 < Real.besselI 0 β - 1 := sub_pos.mpr (one_lt_besselI_zero hβ_pos)
  let J := ∫ ν in Set.Ioi (1 : ℝ), |Real.sinc (β * Real.sqrt (ν ^ 2 - 1)) - Real.sinc (β * ν)|
  let ν₁ : ℝ → ℝ := fun u ↦ (m / β) * (u + Real.pi)
  have hν₁_ge : ∀ u ∈ Set.Icc (-δ) δ, 1 ≤ ν₁ u := fun u hu ↦
    one_le_scaled_freq hm hδ hβ (by linarith [hu.1])
  have hω_neg : -ω ∈ Set.Icc (-δ) δ := ⟨by linarith [hω.2], by linarith [hω.1]⟩
  have hc0 : ‖1 - aliasingCoeff (cKBWindow β (m : ℝ)) ω 0‖ ≤
      1 / (2 * (Real.besselI 0 β - 1)) + (2 * β / (Real.pi * (Real.besselI 0 β - 1))) * J := by
    rw [aliasingCoeff_cKBWindow_eq hβ_pos hm_pos]; simp only [Int.cast_zero, mul_zero, add_zero]
    rw [show (m : ℝ) / β * (ω - Real.pi) = -ν₁ (-ω) by dsimp [ν₁]; ring,
      show (m : ℝ) / β * (ω + Real.pi) = ν₁ ω from rfl, integral_cKBSpec_split_symm]
    let d₁ := 1 - (2 * β / (Real.pi * (Real.besselI 0 β - 1))) * ∫ ν in (0 : ℝ)..1, cKBSpec β ν
    let d₂ := (β / (Real.pi * (Real.besselI 0 β - 1))) *
      ((∫ ν in 1..(ν₁ (-ω)), cKBSpec β ν) + (∫ ν in 1..(ν₁ ω), cKBSpec β ν))
    rw [show (1 : ℂ) - (((β / (Real.pi * (Real.besselI 0 β - 1))) * ((∫ ν in 1..(ν₁ (-ω)),
        cKBSpec β ν) + 2 * (∫ ν in (0 : ℝ)..1, cKBSpec β ν) + (∫ ν in 1..(ν₁ ω), cKBSpec β ν)) :
        ℝ) : ℂ) = ((d₁ - d₂ : ℝ) : ℂ) by dsimp [d₁, d₂]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    refine (abs_sub d₁ d₂).trans (add_le_add (abs_deltaCKB1_le hβ_ge_pi) ?_)
    have hbd (u : ℝ) (hu : u ∈ Set.Icc (-δ) δ) : |∫ ν in 1..(ν₁ u), cKBSpec β ν| ≤ J :=
      (intervalIntegral.abs_integral_le_integral_abs (hν₁_ge u hu)).trans
        (integral_abs_cKBSpec_Icc_le hβ_pos le_rfl (hν₁_ge u hu))
    dsimp [d₂]; rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hbd _ hω_neg)
      (hbd _ hω))) (by positivity)).trans_eq (by ring)
  have halias : ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff (cKBWindow β (m : ℝ)) ω n.1‖ ≤
      (2 * β / (Real.pi * (Real.besselI 0 β - 1))) * J := by
    let e : ℕ ⊕ ℕ ≃ {n : ℤ // n ≠ 0} := ⟨Sum.elim (fun k ↦ ⟨((k + 1 : ℕ) : ℤ), by omega⟩)
      (fun k ↦ ⟨-((k + 1 : ℕ) : ℤ), by omega⟩),
      fun n ↦ if 0 < n.1 then Sum.inl (n.1.toNat - 1) else Sum.inr ((-n.1).toNat - 1),
      by rintro (k | k) <;> simp, by rintro ⟨n, hn⟩; dsimp; split_ifs <;> (ext; simp; omega)⟩
    have hsum_e : Summable fun x : ℕ ⊕ ℕ ↦ ‖aliasingCoeff (cKBWindow β (m : ℝ)) ω (e x).1‖ :=
      ((summable_norm_aliasingCoeff (integrable_bochnerFourier_cKBWindow hβ_pos hm_pos) ω
        ).comp_injective Subtype.coe_injective).comp_injective e.injective
    rw [← e.tsum_eq, Summable.tsum_sum (hsum_e.comp_injective Sum.inl_injective)
      (hsum_e.comp_injective Sum.inr_injective)]
    change (∑' k : ℕ, ‖aliasingCoeff (cKBWindow β (m : ℝ)) ω ((k + 1 : ℕ) : ℤ)‖) +
      ∑' k : ℕ, ‖aliasingCoeff (cKBWindow β (m : ℝ)) ω (-((k + 1 : ℕ) : ℤ))‖ ≤ _
    rw [tsum_congr fun k ↦ norm_aliasingCoeff_cKBWindow_neg hβ_pos hm_pos ((k + 1 : ℕ) : ℤ)]
    exact (add_le_add (tsum_pos_aliasingCoeff_cKB_le hm hδ hβ hω)
      (tsum_pos_aliasingCoeff_cKB_le hm hδ hβ hω_neg)).trans_eq (by ring)
  have hsum_total : ‖1 - aliasingCoeff (cKBWindow β (m : ℝ)) ω 0‖ +
        ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff (cKBWindow β (m : ℝ)) ω n.1‖ ≤
      (1 / 2 + 4 * β / Real.pi) / (Real.besselI 0 β - 1) :=
    calc ‖1 - aliasingCoeff (cKBWindow β (m : ℝ)) ω 0‖ +
          ∑' n : {n : ℤ // n ≠ 0}, ‖aliasingCoeff (cKBWindow β (m : ℝ)) ω n.1‖
        ≤ 1 / (2 * (Real.besselI 0 β - 1)) + (4 * β / (Real.pi * (Real.besselI 0 β - 1))) * J :=
          (add_le_add hc0 halias).trans_eq (by ring)
      _ ≤ 1 / (2 * (Real.besselI 0 β - 1)) + 4 * β / (Real.pi * (Real.besselI 0 β - 1)) :=
          add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
            (integral_Ioi_abs_sinc_sqrt_sq_sub_one_sub_sinc_lt_one hβ_ge_pi).le)
      _ = (1 / 2 + 4 * β / Real.pi) / (Real.besselI 0 β - 1) := by
          rw [add_div, div_mul_eq_div_div, div_mul_eq_div_div]
  have hexp_inv : (Real.besselI 0 β - 1)⁻¹ < (7 / 4 : ℝ) * β * Real.exp (-β) := by
    have hmul := mul_lt_mul_of_pos_right (exp_div_mul_besselI_zero_sub_one_lt hβ_ge_pi)
      (mul_pos hβ_pos (Real.exp_pos (-β)))
    rw [show Real.exp β / (β * (Real.besselI 0 β - 1)) * (β * Real.exp (-β)) =
      (Real.besselI 0 β - 1)⁻¹ by rw [Real.exp_neg]; field_simp [hβ_pos.ne', hd_pos.ne']] at hmul
    exact hmul.trans_eq (mul_assoc _ _ _).symm
  have hfinal := mul_lt_mul_of_pos_left hexp_inv (by positivity : 0 < 1 / 2 + 4 * β / Real.pi)
  rw [← div_eq_mul_inv] at hfinal; linarith [show (1 / 2 + 4 * β / Real.pi) *
    ((7 / 4 : ℝ) * β * Real.exp (-β)) = ((7 / 8 : ℝ) * β + (7 / Real.pi) * β ^ 2) *
    Real.exp (-β) by ring]

/-- **`Theorem:approxerrorcKB` (`eq:err_cKB`)**: For `m ≥ 2`, `0 < δ ≤ ((m - 1) / m) * π`,
`β = m * (π - δ)`, and `f ∈ L²(ℝ) ∩ C(ℝ)` `δ`-bandlimited,
`‖f - R_{cKB,m} f‖_{C₀} ≤ ((7/8) m (π - δ) + (7/π) m^2 (π - δ)^2) exp(-m (π - δ)) ‖f‖_{L²}`. -/
theorem approxerrorcKB {m : ℕ} (hm : 2 ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ ((m : ℝ) - 1) / m * Real.pi) {β : ℝ} (hβ : β = (m : ℝ) * (Real.pi - δ))
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f) :
    ‖approxErrorC0 (cKBWindow β (m : ℝ)) (continuous_cKBWindow β (by positivity))
        (m := m) (by omega) f hf_cont hf_bl‖ ≤
      ((7 / 8 : ℝ) * ((m : ℝ) * (Real.pi - δ)) +
        (7 / Real.pi) * (m : ℝ) ^ 2 * (Real.pi - δ) ^ 2) *
        Real.exp (-((m : ℝ) * (Real.pi - δ))) * ‖hf_bl.memLp_two.toLp f‖ := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hδpi : δ < Real.pi := hδ.trans_lt ((mul_lt_mul_of_pos_right ((div_lt_one hm_pos).mpr
    (by linarith)) Real.pi_pos).trans_eq (one_mul _))
  have hβ_pos : 0 < β := hβ ▸ mul_pos hm_pos (sub_pos.mpr hδpi)
  exact (approxerror_repaired_of_bound_le (isWindowFunction_cKBWindow hβ_pos (by omega))
    (integrable_cKBWindow_complex β hm_pos) (integrable_bochnerFourier_cKBWindow hβ_pos hm_pos)
    hδ0 hδpi hf_cont hf_bl (m := m) (by omega)
    (fun _ hω ↦ cKBWindow_aliasing_sum_le hm hδ hβ hω)).trans_eq
    (by rw [errorConstE2_cKBWindow_eq_zero (by omega), add_zero, hβ]; ring)

/-! ### Optimality (`conj:opt_cKB`), test function (`ex:opt_params_cKB`), and Section 6 -/

/-- **Conjecture `conj:opt_cKB`**: `β = m * (π - δ)` is optimal for the continuous Kaiser–Bessel
regularized Shannon sampling formula, in the sense that no positive shape schedule `β : ℕ → ℝ`
achieves an exponential uniform approximation error decay rate strictly faster than `π - δ`. -/
def OptCKBShapeConjecture : Prop :=
  ∀ {δ : ℝ}, 0 < δ → δ < Real.pi → ∀ (β : ℕ → ℝ), (∀ᶠ m : ℕ in atTop, 0 < β m) →
    ∀ (C r : ℝ),
      (∀ᶠ m : ℕ in atTop, ∀ (hm : 2 ≤ m) (f : ℝ → ℂ) (hf_cont : Continuous f)
        (hf_bl : IsBandLimited δ f),
        ‖approxErrorC0 (cKBWindow (β m) (m : ℝ))
            (continuous_cKBWindow (β m) (by positivity)) (m := m) (by omega) f hf_cont hf_bl‖ ≤
          C * Real.exp (-r * (m : ℝ)) * ‖hf_bl.memLp_two.toLp f‖) →
      r ≤ Real.pi - δ

/-- Definitional unfolding of `OptCKBShapeConjecture`. -/
theorem optCKBShapeConjecture_def :
    OptCKBShapeConjecture ↔
      ∀ {δ : ℝ}, 0 < δ → δ < Real.pi → ∀ (β : ℕ → ℝ), (∀ᶠ m : ℕ in atTop, 0 < β m) →
        ∀ (C r : ℝ),
          (∀ᶠ m : ℕ in atTop, ∀ (hm : 2 ≤ m) (f : ℝ → ℂ) (hf_cont : Continuous f)
            (hf_bl : IsBandLimited δ f),
            ‖approxErrorC0 (cKBWindow (β m) (m : ℝ))
                (continuous_cKBWindow (β m) (by positivity)) (m := m) (by omega)
                f hf_cont hf_bl‖ ≤
              C * Real.exp (-r * (m : ℝ)) * ‖hf_bl.memLp_two.toLp f‖) →
          r ≤ Real.pi - δ :=
  Iff.rfl

private lemma tendsto_nat_pow_mul_exp_neg {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ k * Real.exp (-(a * (m : ℝ)))) atTop (𝓝 0) := by
  simpa [mul_zero] using ((tendsto_const_nhds (x := (a ^ k)⁻¹)).mul
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha))).congr
    fun m ↦ by simp only [Function.comp_apply, mul_pow]; field_simp [ha.ne']

/-- Achievable decay rate for `cKBWindow` with `β = m * (π - δ)`: every exponent `r < π - δ` is
achieved uniformly for all continuous `δ`-bandlimited functions as `m → ∞`. -/
theorem approxerrorcKB_decay_rate {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {r : ℝ} (hr : r < Real.pi - δ) :
    ∀ᶠ m : ℕ in atTop, ∀ (hm : 2 ≤ m) (f : ℝ → ℂ) (hf_cont : Continuous f)
      (hf_bl : IsBandLimited δ f),
      ‖approxErrorC0 (cKBWindow ((m : ℝ) * (Real.pi - δ)) (m : ℝ))
          (continuous_cKBWindow ((m : ℝ) * (Real.pi - δ)) (by positivity))
          (m := m) (by omega) f hf_cont hf_bl‖ ≤
        Real.exp (-r * (m : ℝ)) * ‖hf_bl.memLp_two.toLp f‖ := by
  let ε := Real.pi - δ - r; have hε := sub_pos.mpr hr
  have hlim : Tendsto (fun m : ℕ ↦ ((7 / 8 : ℝ) * (Real.pi - δ) * (m : ℝ) +
      (7 / Real.pi) * (Real.pi - δ) ^ 2 * (m : ℝ) ^ 2) * Real.exp (-(ε * (m : ℝ))))
      atTop (𝓝 0) := by
    simpa [mul_zero, add_zero] using (((tendsto_const_nhds (x := (7 / 8 : ℝ) * (Real.pi - δ))).mul
      (tendsto_nat_pow_mul_exp_neg hε 1)).add ((tendsto_const_nhds (x :=
        (7 / Real.pi) * (Real.pi - δ) ^ 2)).mul (tendsto_nat_pow_mul_exp_neg hε 2))).congr
      fun m ↦ by simp only [pow_one]; ring
  filter_upwards [hlim (Iic_mem_nhds zero_lt_one),
    eventually_ge_atTop (⌈Real.pi / (Real.pi - δ)⌉₊ + 2)] with m hm_poly hm_ge hm f hf_cont hf_bl
  have hδ_le : δ ≤ ((m : ℝ) - 1) / m * Real.pi := by
    have hmul : Real.pi ≤ (m : ℝ) * (Real.pi - δ) := (div_le_iff₀ (sub_pos.mpr hδpi)).mp
      ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.pi / (Real.pi - δ)⌉₊ ≤ m)))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < m)]; nlinarith
  refine (approxerrorcKB hm hδ0 hδ_le rfl hf_cont hf_bl).trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (Real.exp_pos (-r * (m : ℝ))).le hm_poly).trans_eq' (by
      rw [show Real.exp (-((m : ℝ) * (Real.pi - δ))) = Real.exp (-(ε * (m : ℝ))) *
        Real.exp (-r * (m : ℝ)) by rw [← Real.exp_add]; congr 1; dsimp [ε]; ring]; ring))
    (norm_nonneg _))

/-- **`Example:ex:opt_params_cKB` (uniform bound)**: Error estimate on the normalized two-sinc
test function `testFunction δ` (`‖testFunction δ‖_{L²} = 1`). -/
theorem cKB_testFunction_error_le {m : ℕ} (hm : 2 ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ ((m : ℝ) - 1) / m * Real.pi) :
    ‖approxErrorC0 (cKBWindow ((m : ℝ) * (Real.pi - δ)) (m : ℝ))
        (continuous_cKBWindow ((m : ℝ) * (Real.pi - δ)) (by positivity))
        (m := m) (by omega) (testFunction δ) (continuous_testFunction δ)
        (isBandLimited_testFunction hδ0)‖ ≤
      ((7 / 8 : ℝ) * ((m : ℝ) * (Real.pi - δ)) +
        (7 / Real.pi) * (m : ℝ) ^ 2 * (Real.pi - δ) ^ 2) *
        Real.exp (-((m : ℝ) * (Real.pi - δ))) := by
  simpa [norm_toLp_testFunction hδ0 (hδ.trans ((mul_le_mul_of_nonneg_right ((div_le_one
      (by positivity : (0 : ℝ) < m)).mpr (by linarith)) Real.pi_pos.le).trans_eq (one_mul _)))]
    using approxerrorcKB hm hδ0 hδ rfl (continuous_testFunction δ)
      (isBandLimited_testFunction hδ0)

/-- **`Example:ex:opt_params_cKB` (pointwise `[-1, 1]` sum)**: Pointwise residual of the
localized `[-1, 1]` sum representation of `R_{cKB,m} (testFunction δ)` on `t ∈ [-1, 1]`. -/
theorem cKB_testFunction_pointwise_Icc_le {m : ℕ} (hm : 2 ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ ((m : ℝ) - 1) / m * Real.pi) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ‖testFunction δ t -
        ∑ k ∈ Finset.Icc (-(m : ℤ) - 1) ((m : ℤ) + 1),
          testFunction δ k *
            (((Real.sincPi (t - k) * cKBWindow ((m : ℝ) * (Real.pi - δ)) (m : ℝ) (t - k) *
              Set.indicator (Set.Icc (-(m : ℝ)) (m : ℝ)) (fun _ ↦ (1 : ℝ)) (t - k)) : ℝ) :
              ℂ)‖ ≤
      ((7 / 8 : ℝ) * ((m : ℝ) * (Real.pi - δ)) +
        (7 / Real.pi) * (m : ℝ) ^ 2 * (Real.pi - δ) ^ 2) *
        Real.exp (-((m : ℝ) * (Real.pi - δ))) := by
  rw [← regShannon_eq_sum_Icc_neg_one_one _ m _ ht]
  exact (norm_sub_regShannon_le_norm_approxErrorC0 (continuous_cKBWindow ((m : ℝ) * (Real.pi - δ))
    (by positivity)) (m := m) (by omega) (continuous_testFunction δ)
    (isBandLimited_testFunction hδ0) t).trans (cKB_testFunction_error_le hm hδ0 hδ)

/-- **Section 6 constant comparison**: for all `β ≥ π`, the `sinh`-type prefactor `4 + 9 √β`
is strictly smaller than the continuous Kaiser–Bessel prefactor `(7 / 8) β + (7 / π) β^2`. -/
theorem sinh_const_lt_cKB_const {β : ℝ} (hβ : Real.pi ≤ β) :
    4 + 9 * Real.sqrt β < (7 / 8 : ℝ) * β + (7 / Real.pi) * β ^ 2 := by
  have hs_sq := Real.sq_sqrt (Real.pi_pos.trans_le hβ).le
  have hs_gt : (3 / 2 : ℝ) < Real.sqrt β := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_three]
  have hstep1 : 4 + 9 * Real.sqrt β < (63 / 8 : ℝ) * β := by
    nlinarith [mul_lt_mul' hs_gt.le (by nlinarith : (63 / 8 : ℝ) * (3 / 2 : ℝ) - 9 <
      (63 / 8 : ℝ) * Real.sqrt β - 9) (by norm_num) (by positivity)]
  have hdiv : 7 * β ≤ (7 / Real.pi) * β ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; nlinarith [Real.pi_pos]
  linarith

/-- **Section 6 full error-bound comparison**: for `m ≥ 2`, `δ ≤ ((m - 1) / m) * π`, and
`β = m * (π - δ)`, the `sinh`-type error bound is strictly sharper than the cKB bound. -/
theorem sinh_bound_lt_cKB_bound {m : ℕ} (hm : 2 ≤ m) {δ : ℝ}
    (hδ : δ ≤ ((m : ℝ) - 1) / m * Real.pi) {β : ℝ} (hβ : β = (m : ℝ) * (Real.pi - δ)) :
    (4 + 9 * Real.sqrt β) * Real.exp (-β) <
      ((7 / 8 : ℝ) * β + (7 / Real.pi) * β ^ 2) * Real.exp (-β) :=
  mul_lt_mul_of_pos_right (sinh_const_lt_cKB_const (beta_ge_pi_of_delta_le hm hδ hβ))
    (Real.exp_pos (-β))

/-- **Section 6 decay-rate comparison**: the `sinh`-type and cKB exponential factor
`exp (-m (π - δ))` equals the square of the Gaussian exponential factor `exp (-m (π - δ) / 2)`,
so both decay strictly faster (twice the exponential rate) for all `m ≥ 1` and `δ < π`. -/
theorem sinh_and_cKB_twice_gauss_decay_rate {δ : ℝ} (hδpi : δ < Real.pi) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-((m : ℝ) * (Real.pi - δ))) =
        Real.exp (-((m : ℝ) * (Real.pi - δ)) / 2) ^ 2 ∧
      Real.exp (-((m : ℝ) * (Real.pi - δ))) <
        Real.exp (-((m : ℝ) * (Real.pi - δ)) / 2) := by
  have hpos := mul_pos (Nat.cast_pos.mpr hm) (sub_pos.mpr hδpi)
  exact ⟨by rw [sq, ← Real.exp_add]; congr 1; ring, Real.exp_lt_exp.mpr (by linarith)⟩

/-- Asymptotic superiority of the cKB error bound over the Gaussian error bound as `m → ∞` for
any fixed `δ < π`: their ratio tends to `0`. -/
theorem tendsto_cKB_bound_div_gauss_bound_atTop {δ : ℝ} (hδpi : δ < Real.pi) :
    Tendsto (fun m : ℕ ↦
      (((7 / 8 : ℝ) * ((m : ℝ) * (Real.pi - δ)) +
        (7 / Real.pi) * (m : ℝ) ^ 2 * (Real.pi - δ) ^ 2) *
        Real.exp (-((m : ℝ) * (Real.pi - δ)))) /
      ((2 * Real.sqrt 2 / Real.sqrt (Real.pi * (m : ℝ) * (Real.pi - δ))) *
        Real.exp (-((m : ℝ) * (Real.pi - δ)) / 2))) atTop (𝓝 0) := by
  let a := (Real.pi - δ) / 2; have ha := div_pos (sub_pos.mpr hδpi) two_pos
  let K := Real.sqrt (Real.pi * (Real.pi - δ)) / (2 * Real.sqrt 2)
  have hdom : Tendsto (fun m : ℕ ↦ K * ((7 / 8 : ℝ) * (Real.pi - δ) + (7 / Real.pi) *
      (Real.pi - δ) ^ 2) * ((m : ℝ) ^ 3 * Real.exp (-(a * m)))) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_nat_pow_mul_exp_neg ha 3)
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun _ _ ↦ by positivity⟩)
    (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩) hdom
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1m : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [mul_div_mul_comm, show Real.exp (-((m : ℝ) * (Real.pi - δ))) /
      Real.exp (-((m : ℝ) * (Real.pi - δ)) / 2) = Real.exp (-(a * m)) by
      rw [← Real.exp_sub]; congr 1; dsimp [a]; ring,
    show Real.sqrt (Real.pi * m * (Real.pi - δ)) = Real.sqrt (Real.pi * (Real.pi - δ)) *
      Real.sqrt m by rw [mul_right_comm, Real.sqrt_mul (by positivity)],
    show (((7 / 8 : ℝ) * (m * (Real.pi - δ)) + (7 / Real.pi) * (m : ℝ) ^ 2 * (Real.pi - δ) ^ 2) /
      (2 * Real.sqrt 2 / (Real.sqrt (Real.pi * (Real.pi - δ)) * Real.sqrt m))) =
      K * ((7 / 8 : ℝ) * (Real.pi - δ) * m + (7 / Real.pi) * (Real.pi - δ) ^ 2 * m ^ 2) *
        Real.sqrt m by dsimp [K]; field_simp]
  have hpoly : (7 / 8 : ℝ) * (Real.pi - δ) * m + (7 / Real.pi) * (Real.pi - δ) ^ 2 * m ^ 2 ≤
      ((7 / 8 : ℝ) * (Real.pi - δ) + (7 / Real.pi) * (Real.pi - δ) ^ 2) * (m : ℝ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (by nlinarith : (m : ℝ) ≤ m ^ 2)
      (by positivity : 0 ≤ (7 / 8 : ℝ) * (Real.pi - δ))]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity))
    ((Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hm_pos.le))
    (Real.sqrt_nonneg _) (by positivity)) (Real.exp_pos _).le).trans_eq (by ring)

/-- Non-vacuity check: all hypotheses of `approxerrorcKB` hold jointly on `m = 2`, `δ = π / 4`,
`β = 2 * (π - π / 4)`, and the nonzero unit-$L^2$-norm function `testFunction (π / 4)`. -/
theorem nonvacuity_approxerrorcKB :
    ∃ (m : ℕ) (δ β : ℝ) (f : ℝ → ℂ) (hf_bl : IsBandLimited δ f),
      2 ≤ m ∧ 0 < δ ∧ δ ≤ ((m : ℝ) - 1) / m * Real.pi ∧ β = (m : ℝ) * (Real.pi - δ) ∧
        Continuous f ∧ f ≠ 0 ∧ ‖hf_bl.memLp_two.toLp f‖ = 1 := by
  have hδ0 : 0 < Real.pi / 4 := by positivity
  refine ⟨2, Real.pi / 4, (2 : ℝ) * (Real.pi - Real.pi / 4), testFunction (Real.pi / 4),
    isBandLimited_testFunction hδ0, le_rfl, hδ0, by norm_num; linarith [Real.pi_pos], rfl,
    continuous_testFunction _, ?_, norm_toLp_testFunction hδ0 (by linarith [Real.pi_pos])⟩
  have h1 := norm_toLp_testFunction hδ0 (by linarith [Real.pi_pos])
  intro hz; rw [((isBandLimited_testFunction hδ0).memLp_two.toLp_congr MemLp.zero
    (.of_forall fun t ↦ congrFun hz t)).trans (MemLp.toLp_zero _), norm_zero] at h1
  norm_num at h1

end Papers.arxiv_2407_16401
