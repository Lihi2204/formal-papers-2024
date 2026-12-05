module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan L. Acosta Babb, "A partial converse to
   the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero", arXiv:2410.17681 (v1),
   https://arxiv.org/abs/2410.17681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17681.DiscDivergence
public import Papers.arxiv_2410_17681.KernelL1Bounds

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2410_17681.ConvexSequences
import Papers.arxiv_2410_17681.KernelPointwiseBounds

/-!
# Partial Converses to the Riemann--Lebesgue Lemma for Bessel--Fourier Series

Main partial-converse theorems for order-zero Bessel--Fourier series from Ryan L. Acosta Babb,
*A partial converse to the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero*
(`arXiv:2410.17681v1`), proved under standard Lean axioms:

1. **Weak decay theorem (`\label{thm:mainthm}`, Theorem 1.4 / Theorem 3.4, `wdthm.tex` lines
   39--140)**: for any `0 ≤ α < 1 / 2` and nonnegative null sequence `a_m → 0`, construction of
   `f` via `f(x) = ∑_{l=1}^∞ (l + 1)(c_l + c_{l+2} - 2 c_{l+1}) K_l^α(x)`
   satisfying `x^{α+1} f(x) ∈ L¹([0, 1])` and `0 ≤ a_m ≤ f_m / j_m^α → 0`, together with the
   parity variants `f_{2m+1} = 0` (`K_l^{α,e}`) and `f_{2m} = 0` (`K_l^{α,o}`).
2. **Strong decay theorem (`\label{thm:mainthmrootx}`, Theorem 4.1, `sdthm.tex` lines 38--87)**:
   both the conditional statement assuming `BesselFejerNonneg` and the
   unconditional strengthening `√x f(x) ∈ L¹([0, 1])` for `0 ≤ α < 1 / 2` (with both parity
   variants) derived from the uniform `L¹([0, 1])` bounds in `KernelL1Bounds.lean`.
3. **Critical endpoint `α = 1 / 2` (`sdthm.tex` Remark, lines 88--126, and Conjecture 2,
`conc.tex` lines 18--24)**: unconditional proof of
   `BesselDecayEndpointConjecture`, constructing `f` with `x f(x) ∈ L¹([0, 1])` and
   `0 ≤ a_m ≤ f_m / √j_m → 0`.

## Main declarations (`Papers.arxiv_2410_17681`)

* `exists_integrableOn_rpow_mul_besselFourierCoeff_ge`,
  `exists_integrableOn_rpow_mul_besselFourierCoeff_odd_zero`,
  `exists_integrableOn_rpow_mul_besselFourierCoeff_even_zero`,
  `exists_integrableOn_rpow_mul_besselFourierCoeff_full` (Theorem 1.4 / 3.4).
* `exists_integrableOn_sqrt_mul_besselFourierCoeff_of_besselFejerNonneg`
  (Theorem 4.1).
* `exists_integrableOn_sqrt_mul_besselFourierCoeff_ge`,
  `exists_integrableOn_sqrt_mul_besselFourierCoeff_odd_zero`,
  `exists_integrableOn_sqrt_mul_besselFourierCoeff_even_zero`,
  `exists_integrableOn_sqrt_mul_besselFourierCoeff_full` (unconditional `√x f(x) ∈ L¹` theorems).
* `exists_integrableOn_mul_besselFourierCoeff_one_half_ge`, `besselDecayEndpointConjecture`
  (unconditional endpoint theorem resolving Conjecture 2).

## Source correspondence

* `intro.tex` (lines 121--129) and `wdthm.tex` (lines 39--140):
  `\label{thm:mainthm}`, `\label{eqn:f2ms}`.
* `sdthm.tex` (lines 38--126):
  `\label{thm:mainthmrootx}` and the `α = 1 / 2` endpoint remark.
* `conc.tex` (lines 18--24):
  `\label{conj:decay}` (`besselDecayEndpointConjecture`).

## Formalization Notes

* In `wdthm.tex` lines 132--133 (`arXiv:2410.17681v1`), the piecewise case split for `(K_M^{α,e})_m`
  prints `m ≤ 2k` / `m > 2k` in place of `m ≤ 2M` / `m > 2M` (correctly stated on line 129).
* In `sdthm.tex` lines 34--36, `0 ≤ K_M^α(x)` is conjectured for all
  `0 ≤ α ≤ 1 / 2`, which fails at `α = 1 / 2`, `M = 2` (`not_besselFejerNonneg` in
  `KernelCounterexamples.lean`). Nevertheless, Theorem 4.1 holds
  unconditionally for all `0 ≤ α < 1 / 2`, and Conjecture 2 holds
  unconditionally at `α = 1 / 2`, via the uniform kernel `L¹` bounds in `KernelL1Bounds.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Real
open scoped Topology Real

namespace Papers.arxiv_2410_17681

/-! ### 1. Series Integrability and Term-by-Term Bessel--Fourier Coefficient Extraction -/

private lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ} (hF_int : ∀ l : ℕ, Integrable (F l) μ)
    (hF_sum : Summable fun l : ℕ ↦ ∫ x, ‖F l x‖ ∂μ) :
    Integrable (fun x ↦ ∑' l : ℕ, F l x) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ∑' l : ℕ, F l x) μ :=
    AEStronglyMeasurable.tsum fun l ↦ (hF_int l).aestronglyMeasurable
  have hle : ∀ x : α, (‖∑' l : ℕ, F l x‖ₑ : ENNReal) ≤ ∑' l : ℕ, ‖F l x‖ₑ := fun x ↦ by
    by_cases hs : Summable (fun l : ℕ ↦ ‖F l x‖)
    · simpa only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using
        (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)).trans_eq
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs)
    · have hnot : ¬ Summable (fun l : ℕ ↦ F l x) := fun h ↦ hs h.norm
      rw [tsum_eq_zero_of_not_summable hnot, eNorm_zero]
      exact bot_le
  have hlint : ∫⁻ x, ‖∑' l : ℕ, F l x‖ₑ ∂μ < ⊤ := by
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_tsum fun l ↦ (hF_int l).aestronglyMeasurable.eNorm]
    have hterm : ∀ l : ℕ, ∫⁻ x, ‖F l x‖ₑ ∂μ = ENNReal.ofReal (∫ x, ‖F l x‖ ∂μ) := fun l ↦ by
      simp_rw [← ofReal_norm]
      exact (ofReal_integral_eq_lintegral_ofReal (hF_int l).norm
        (ae_of_all _ fun _ ↦ norm_nonneg _)).symm
    simp_rw [hterm]
    have hcoe : (fun l : ℕ ↦ ENNReal.ofReal (∫ x, ‖F l x‖ ∂μ)) =
        fun l : ℕ ↦ ((∫ x, ‖F l x‖ ∂μ).toNNReal : ENNReal) :=
      funext fun _ ↦ rfl
    rw [hcoe]
    exact (ENNReal.tsum_coe_ne_top_iff_summable.2 hF_sum.toNNReal).lt_top
  exact ⟨hmeas, hlint⟩

private lemma exists_series_kernel_synthesis {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc 0 1))
    {K : ℕ → ℝ → ℝ} (hK_cont : ∀ M : ℕ, Continuous (K M))
    (hKw : ∃ C > 0, ∀ M : ℕ, ∫ x in (0 : ℝ)..1, |w x * K M x| ≤ C)
    (hKx : ∃ C₁ > 0, ∀ M : ℕ, ∫ x in (0 : ℝ)..1, |x * K M x| ≤ C₁)
    {a : ℕ → ℝ} (ha0 : ∀ m : ℕ, 1 ≤ m → 0 ≤ a m) (halim : Tendsto a atTop (𝓝 0)) :
    ∃ (c : ℕ → ℝ) (f : ℝ → ℝ),
      IsConvexSeq c ∧ Antitone c ∧ Tendsto c atTop (𝓝 0) ∧
      (∀ m : ℕ, 1 ≤ m → a m ≤ c m) ∧
      IntegrableOn (fun x ↦ w x * f x) (Icc 0 1) ∧
      ∀ k : ℕ, 1 ≤ k →
        besselFourierCoeff f k = ∑' l : ℕ,
          ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
            besselFourierCoeff (K (l + 1)) k := by
  let a' : ℕ → ℝ := fun m ↦ if 1 ≤ m then a m else 0
  have ha'0 : ∀ m : ℕ, 0 ≤ a' m := fun m ↦ by
    dsimp only [a']; split_ifs with hm
    · exact ha0 m hm
    · exact le_rfl
  have ha'lim : Tendsto a' atTop (𝓝 0) :=
    halim.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ (ite_eq_left hm).symm⟩)
  obtain ⟨c, hc_conv, hc_anti, hc_lim, ha_le_c⟩ :=
    exists_convex_antitone_tendsto_zero ha'0 ha'lim
  have hac : ∀ m : ℕ, 1 ≤ m → a m ≤ c m := fun m hm ↦ by
    have h := ha_le_c m; dsimp only [a'] at h; rwa [ite_eq_left hm] at h
  let d : ℕ → ℝ := fun l ↦
    ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2))
  have hd_nn : ∀ l : ℕ, 0 ≤ d l := fun l ↦
    mul_nonneg (by positivity) (hc_conv.secondDiff_nonneg (l + 1))
  have hd_sum : Summable d := summable_succ_add_one_mul_secondDiff hc_conv hc_anti hc_lim
  let f : ℝ → ℝ := fun x ↦ ∑' l : ℕ, d l * K (l + 1) x
  obtain ⟨Cw, hCw_pos, hCw⟩ := hKw
  obtain ⟨Cx, hCx_pos, hCx⟩ := hKx
  have hwf_int : IntegrableOn (fun x ↦ w x * f x) (Icc 0 1) := by
    let F : ℕ → ℝ → ℝ := fun l x ↦ d l * (w x * K (l + 1) x)
    have hF_int : ∀ l : ℕ, Integrable (F l) (volume.restrict (Icc 0 1)) := fun l ↦
      ((hw_cont.mul (hK_cont (l + 1)).continuousOn).integrableOn_Icc).const_mul (d l)
    have hF_norm : ∀ l : ℕ, ∫ x in Icc (0 : ℝ) 1, ‖F l x‖ ≤ d l * Cw := fun l ↦ by
      have hcongr : ∫ x in Icc (0 : ℝ) 1, ‖F l x‖ =
          d l * ∫ x in (0 : ℝ)..1, |w x * K (l + 1) x| := by
        rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd_nn l)]
      rw [hcongr]
      exact mul_le_mul_of_nonneg_left (hCw (l + 1)) (hd_nn l)
    have hF_sum : Summable fun l : ℕ ↦ ∫ x in Icc (0 : ℝ) 1, ‖F l x‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm
        (hd_sum.mul_right Cw)
    have htsum_eq : (fun x ↦ w x * f x) = fun x ↦ ∑' l : ℕ, F l x := by
      ext x; dsimp only [f, F]
      rw [← tsum_mul_left]
      exact tsum_congr fun l ↦ by ring
    rw [htsum_eq]
    exact integrable_tsum_of_summable_integral_norm hF_int hF_sum
  have hcoeff : ∀ k : ℕ, 1 ≤ k →
      besselFourierCoeff f k = ∑' l : ℕ, d l * besselFourierCoeff (K (l + 1)) k := fun k _ ↦ by
    rw [besselFourierCoeff_def, intervalIntegral.integral_of_le zero_le_one]
    let G : ℕ → ℝ → ℝ := fun l x ↦
      (d l * K (l + 1) x) * besselJ 0 (besselJZero k * x) * x
    have hG_int : ∀ l : ℕ, Integrable (G l) (volume.restrict (Ioc 0 1)) := fun l ↦ by
      have hcont : Continuous (G l) := by
        have h0 : Continuous (besselJ 0) := by simpa using continuous_besselJ_natCast 0
        have hb : Continuous (fun x : ℝ ↦ besselJ 0 (besselJZero k * x)) :=
          h0.comp (continuous_const.mul continuous_id)
        dsimp only [G]; fun_prop
      exact (hcont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hG_norm : ∀ l : ℕ, ∫ x in Ioc (0 : ℝ) 1, ‖G l x‖ ≤ d l * Cx := fun l ↦ by
      have hcongr : ∫ x in Ioc (0 : ℝ) 1, ‖G l x‖ =
          ∫ x in (0 : ℝ)..1, |G l x| := by
        rw [← intervalIntegral.integral_of_le zero_le_one]
        rfl
      rw [hcongr]
      have hpt : ∀ x ∈ Icc (0 : ℝ) 1, |G l x| ≤ d l * |x * K (l + 1) x| := fun x hx ↦ by
        dsimp only [G]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hd_nn l), abs_of_nonneg hx.1, abs_mul,
          abs_of_nonneg hx.1]
        have hj1 : |besselJ 0 (besselJZero k * x)| ≤ 1 := by
          simpa using abs_besselJ_natCast_le_one 0 (besselJZero k * x)
        calc d l * |K (l + 1) x| * |besselJ 0 (besselJZero k * x)| * x
            ≤ d l * |K (l + 1) x| * x :=
              mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_right (mul_nonneg (hd_nn l) (abs_nonneg _)) hj1) hx.1
          _ = d l * (x * |K (l + 1) x|) := by ring
      have h_int_G : IntervalIntegrable (fun x ↦ |G l x|) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hG_int l).norm
      have h_int_K : IntervalIntegrable (fun x ↦ d l * |x * K (l + 1) x|) volume 0 1 :=
        ((continuous_id.mul (hK_cont (l + 1))).abs.const_mul (d l)).intervalIntegrable 0 1
      calc ∫ x in (0 : ℝ)..1, |G l x|
          ≤ ∫ x in (0 : ℝ)..1, d l * |x * K (l + 1) x| :=
            intervalIntegral.integral_mono_on zero_le_one h_int_G h_int_K hpt
        _ = d l * ∫ x in (0 : ℝ)..1, |x * K (l + 1) x| :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ d l * Cx := mul_le_mul_of_nonneg_left (hCx (l + 1)) (hd_nn l)
    have hG_sum : Summable fun l : ℕ ↦ ∫ x in Ioc (0 : ℝ) 1, ‖G l x‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hG_norm
        (hd_sum.mul_right Cx)
    have h_eq_fn : (fun x ↦ f x * besselJ 0 (besselJZero k * x) * x) =
        fun x ↦ ∑' l : ℕ, G l x := by
      ext x; dsimp only [f, G]
      rw [← tsum_mul_right, ← tsum_mul_right]
    rw [h_eq_fn, ← integral_tsum_of_summable_integral_norm hG_int hG_sum, ← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    rw [besselFourierCoeff_def, intervalIntegral.integral_of_le zero_le_one]
    have h_pull : ∫ x in Ioc (0 : ℝ) 1, G l x =
        d l * ∫ x in Ioc (0 : ℝ) 1, K (l + 1) x * besselJ 0 (besselJZero k * x) * x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      dsimp only [G]; ring
    rw [h_pull]; ring
  exact ⟨c, f, hc_conv, hc_anti, hc_lim, hac, hwf_int, hcoeff⟩

private lemma exists_integral_abs_mul_of_sqrt {K : ℕ → ℝ → ℝ}
    (hK_cont : ∀ M : ℕ, Continuous (K M))
    (hsqrt : ∃ C > 0, ∀ M : ℕ, ∫ x in (0 : ℝ)..1, |√x * K M x| ≤ C) :
    ∃ C > 0, ∀ M : ℕ, ∫ x in (0 : ℝ)..1, |x * K M x| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := hsqrt
  refine ⟨C, hC, fun M ↦ (intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun x hx ↦ ?_).trans
    (hbd M)⟩
  · exact ((continuous_id.mul (hK_cont M)).abs).intervalIntegrable 0 1
  · exact ((continuous_sqrt.mul (hK_cont M)).abs).intervalIntegrable 0 1
  · have hle : x ≤ √x := by
      have h1 : √x ≤ 1 := (sqrt_le_sqrt hx.2).trans_eq sqrt_one
      calc x = √x * √x := (mul_self_sqrt hx.1).symm
        _ ≤ √x * 1 := mul_le_mul_of_nonneg_left h1 (sqrt_nonneg x)
        _ = √x := mul_one _
    rw [abs_mul, abs_mul, abs_of_nonneg hx.1, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-! ### 2. Weak Decay Theorems (`\label{thm:mainthm}`, Theorem 1.4 / Theorem 3.4) -/

/-- Weak partial converse to the Bessel--Riemann--Lebesgue lemma (`\label{thm:mainthm}`, Theorem
1.4 / Theorem 3.4): for `0 ≤ α < 1 / 2` and any nonnegative null sequence `a_m → 0`, there
exists `f` with `x^{α+1} f(x) ∈ L¹([0, 1])` and `0 ≤ a_m ≤ f_m / j_m^α → 0`. -/
theorem exists_integrableOn_rpow_mul_besselFourierCoeff_ge {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) {a : ℕ → ℝ}
    (ha0 : ∀ m : ℕ, 1 ≤ m → 0 ≤ a m) (halim : Tendsto a atTop (𝓝 0)) :
    ∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ x ^ (α + 1) * f x) (Icc 0 1) ∧
      (∀ m : ℕ, 1 ≤ m → 0 ≤ a m ∧
        a m ≤ besselFourierCoeff f m / (besselJZero m) ^ α) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f m / (besselJZero m) ^ α) atTop (𝓝 0) := by
  have hw_cont : ContinuousOn (fun x : ℝ ↦ x ^ (α + 1)) (Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
  obtain ⟨c, f, hc_conv, hc_anti, hc_lim, hac, hwf_int, hcoeff⟩ :=
    exists_series_kernel_synthesis hw_cont (continuous_besselFejerKernel α)
      (exists_integral_abs_rpow_mul_besselFejerKernel_le hα0 hα1)
      (exists_integral_abs_mul_of_sqrt (continuous_besselFejerKernel α)
        (exists_integral_abs_sqrt_mul_besselFejerKernel_le hα0 hα1))
      ha0 halim
  have hfm : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f m = (besselJZero m) ^ α * c m := fun m hm ↦ by
    rw [hcoeff m hm]
    have hterm : ∀ l : ℕ,
        ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
          besselFourierCoeff (besselFejerKernel α (l + 1)) m =
        (if m ≤ l + 1 then
          ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
            (1 - (m : ℝ) / (((l + 1 : ℕ) : ℝ) + 1))
        else 0) * (besselJZero m) ^ α := fun l ↦ by
      rw [besselFourierCoeff_besselFejerKernel α (l + 1) m (by omega) hm]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [tsum_mul_right, tsum_ite_cesaro_secondDiff hc_conv hc_anti hc_lim hm, mul_comm]
  have hdiv : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f m / (besselJZero m) ^ α = c m := fun m hm ↦ by
    have hj_pos : 0 < (besselJZero m) ^ α := rpow_pos_of_pos (besselJZero_pos hm) α
    rw [hfm m hm, mul_div_cancel_left₀ _ hj_pos.ne']
  refine ⟨f, hwf_int, fun m hm ↦ ⟨ha0 m hm, ?_⟩, ?_⟩
  · rw [hdiv m hm]; exact hac m hm
  · exact hc_lim.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ (hdiv m hm).symm⟩)

/-- Even-frequency parity refinement of `\label{thm:mainthm}` (`wdthm.tex` lines 109--136):
for `0 ≤ α < 1 / 2`, `f` can be chosen with `f_{2m+1} = 0` for all `m ∈ ℕ` and
`0 ≤ a_m ≤ f_{2m} / j_m^α → 0`. -/
theorem exists_integrableOn_rpow_mul_besselFourierCoeff_odd_zero {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) {a : ℕ → ℝ}
    (ha0 : ∀ m : ℕ, 1 ≤ m → 0 ≤ a m) (halim : Tendsto a atTop (𝓝 0)) :
    ∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ x ^ (α + 1) * f x) (Icc 0 1) ∧
      besselFourierCoeff f 1 = 0 ∧
      (∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m + 1) = 0 ∧ 0 ≤ a m ∧
        a m ≤ besselFourierCoeff f (2 * m) / (besselJZero m) ^ α) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f (2 * m) / (besselJZero m) ^ α) atTop (𝓝 0) := by
  have hw_cont : ContinuousOn (fun x : ℝ ↦ x ^ (α + 1)) (Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
  obtain ⟨c, f, hc_conv, hc_anti, hc_lim, hac, hwf_int, hcoeff⟩ :=
    exists_series_kernel_synthesis hw_cont (continuous_besselFejerKernelEven α)
      (exists_integral_abs_rpow_mul_besselFejerKernelEven_le hα0 hα1)
      (exists_integral_abs_mul_of_sqrt (continuous_besselFejerKernelEven α)
        (exists_integral_abs_sqrt_mul_besselFejerKernelEven_le hα0 hα1))
      ha0 halim
  have hf1 : besselFourierCoeff f 1 = 0 := by
    rw [hcoeff 1 le_rfl]
    have h0 : ∀ l : ℕ,
        ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
          besselFourierCoeff (besselFejerKernelEven α (l + 1)) 1 = 0 := fun l ↦ by
      rw [besselFourierCoeff_besselFejerKernelEven_two_mul_add_one α (l + 1) 0 (by omega),
        mul_zero]
    simp_rw [h0]; exact tsum_zero
  have hfev : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m) = (besselJZero m) ^ α * c m :=
    fun m hm ↦ by
      rw [hcoeff (2 * m) (by omega)]
      have hterm : ∀ l : ℕ,
          ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
            besselFourierCoeff (besselFejerKernelEven α (l + 1)) (2 * m) =
          (if m ≤ l + 1 then
            ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
              (1 - (m : ℝ) / (((l + 1 : ℕ) : ℝ) + 1))
          else 0) * (besselJZero m) ^ α := fun l ↦ by
        rw [besselFourierCoeff_besselFejerKernelEven_two_mul α (l + 1) m (by omega) hm]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [tsum_mul_right, tsum_ite_cesaro_secondDiff hc_conv hc_anti hc_lim hm, mul_comm]
  have hfodd : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m + 1) = 0 := fun m _ ↦ by
    rw [hcoeff (2 * m + 1) (by omega)]
    have h0 : ∀ l : ℕ,
        ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
          besselFourierCoeff (besselFejerKernelEven α (l + 1)) (2 * m + 1) = 0 := fun l ↦ by
      rw [besselFourierCoeff_besselFejerKernelEven_two_mul_add_one α (l + 1) m (by omega),
        mul_zero]
    simp_rw [h0]; exact tsum_zero
  have hdiv : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m) / (besselJZero m) ^ α = c m :=
    fun m hm ↦ by
      have hj_pos : 0 < (besselJZero m) ^ α := rpow_pos_of_pos (besselJZero_pos hm) α
      rw [hfev m hm, mul_div_cancel_left₀ _ hj_pos.ne']
  refine ⟨f, hwf_int, hf1, fun m hm ↦ ⟨hfodd m hm, ha0 m hm, ?_⟩, ?_⟩
  · rw [hdiv m hm]; exact hac m hm
  · exact hc_lim.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ (hdiv m hm).symm⟩)

/-- Odd-frequency parity refinement of `\label{thm:mainthm}` (`wdthm.tex` lines 137--140):
for `0 ≤ α < 1 / 2`, `f` can be chosen with `f_{2m} = 0` for all `m ∈ ℕ` and
`0 ≤ a_m ≤ f_{2m+1} / j_m^α → 0`. -/
theorem exists_integrableOn_rpow_mul_besselFourierCoeff_even_zero {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) {a : ℕ → ℝ}
    (ha0 : ∀ m : ℕ, 1 ≤ m → 0 ≤ a m) (halim : Tendsto a atTop (𝓝 0)) :
    ∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ x ^ (α + 1) * f x) (Icc 0 1) ∧
      besselFourierCoeff f 1 = 0 ∧
      (∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m) = 0 ∧ 0 ≤ a m ∧
        a m ≤ besselFourierCoeff f (2 * m + 1) / (besselJZero m) ^ α) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f (2 * m + 1) / (besselJZero m) ^ α) atTop (𝓝 0) := by
  have hw_cont : ContinuousOn (fun x : ℝ ↦ x ^ (α + 1)) (Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
  obtain ⟨c, f, hc_conv, hc_anti, hc_lim, hac, hwf_int, hcoeff⟩ :=
    exists_series_kernel_synthesis hw_cont (continuous_besselFejerKernelOdd α)
      (exists_integral_abs_rpow_mul_besselFejerKernelOdd_le hα0 hα1)
      (exists_integral_abs_mul_of_sqrt (continuous_besselFejerKernelOdd α)
        (exists_integral_abs_sqrt_mul_besselFejerKernelOdd_le hα0 hα1))
      ha0 halim
  have hf1 : besselFourierCoeff f 1 = 0 := by
    rw [hcoeff 1 le_rfl]
    have h0 : ∀ l : ℕ,
        ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
          besselFourierCoeff (besselFejerKernelOdd α (l + 1)) 1 = 0 := fun l ↦ by
      rw [besselFourierCoeff_besselFejerKernelOdd_one α (l + 1) (by omega), mul_zero]
    simp_rw [h0]; exact tsum_zero
  have hfev : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m) = 0 := fun m hm ↦ by
    rw [hcoeff (2 * m) (by omega)]
    have h0 : ∀ l : ℕ,
        ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
          besselFourierCoeff (besselFejerKernelOdd α (l + 1)) (2 * m) = 0 := fun l ↦ by
      rw [besselFourierCoeff_besselFejerKernelOdd_two_mul α (l + 1) m (by omega) hm, mul_zero]
    simp_rw [h0]; exact tsum_zero
  have hfodd : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m + 1) = (besselJZero m) ^ α * c m :=
    fun m hm ↦ by
      rw [hcoeff (2 * m + 1) (by omega)]
      have hterm : ∀ l : ℕ,
          ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
            besselFourierCoeff (besselFejerKernelOdd α (l + 1)) (2 * m + 1) =
          (if m ≤ l + 1 then
            ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
              (1 - (m : ℝ) / (((l + 1 : ℕ) : ℝ) + 1))
          else 0) * (besselJZero m) ^ α := fun l ↦ by
        rw [besselFourierCoeff_besselFejerKernelOdd_two_mul_add_one α (l + 1) m (by omega) hm]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [tsum_mul_right, tsum_ite_cesaro_secondDiff hc_conv hc_anti hc_lim hm, mul_comm]
  have hdiv : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m + 1) / (besselJZero m) ^ α = c m :=
    fun m hm ↦ by
      have hj_pos : 0 < (besselJZero m) ^ α := rpow_pos_of_pos (besselJZero_pos hm) α
      rw [hfodd m hm, mul_div_cancel_left₀ _ hj_pos.ne']
  refine ⟨f, hwf_int, hf1, fun m hm ↦ ⟨hfev m hm, ha0 m hm, ?_⟩, ?_⟩
  · rw [hdiv m hm]; exact hac m hm
  · exact hc_lim.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ (hdiv m hm).symm⟩)

/-- Complete combined statement of Theorem 1.4 / Theorem 3.4 (`\label{thm:mainthm}`,
`wdthm.tex` lines 39--48), packaging the general weak decay conclusion together with both
even-only and odd-only coefficient refinements. -/
theorem exists_integrableOn_rpow_mul_besselFourierCoeff_full {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) {a : ℕ → ℝ}
    (ha0 : ∀ m : ℕ, 1 ≤ m → 0 ≤ a m) (halim : Tendsto a atTop (𝓝 0)) :
    (∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ x ^ (α + 1) * f x) (Icc 0 1) ∧
      (∀ m : ℕ, 1 ≤ m → 0 ≤ a m ∧
        a m ≤ besselFourierCoeff f m / (besselJZero m) ^ α) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f m / (besselJZero m) ^ α) atTop (𝓝 0)) ∧
    (∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ x ^ (α + 1) * f x) (Icc 0 1) ∧
      besselFourierCoeff f 1 = 0 ∧
      (∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m) = 0 ∧ 0 ≤ a m ∧
        a m ≤ besselFourierCoeff f (2 * m + 1) / (besselJZero m) ^ α) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f (2 * m + 1) / (besselJZero m) ^ α) atTop (𝓝 0)) ∧
    (∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ x ^ (α + 1) * f x) (Icc 0 1) ∧
      besselFourierCoeff f 1 = 0 ∧
      (∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m + 1) = 0 ∧ 0 ≤ a m ∧
        a m ≤ besselFourierCoeff f (2 * m) / (besselJZero m) ^ α) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f (2 * m) / (besselJZero m) ^ α) atTop (𝓝 0)) :=
  ⟨exists_integrableOn_rpow_mul_besselFourierCoeff_ge hα0 hα1 ha0 halim,
   exists_integrableOn_rpow_mul_besselFourierCoeff_even_zero hα0 hα1 ha0 halim,
   exists_integrableOn_rpow_mul_besselFourierCoeff_odd_zero hα0 hα1 ha0 halim⟩

/-! ### 3. Strong Decay Theorems (`\label{thm:mainthmrootx}`, Theorem 4.1) -/

/-- Unconditional strong partial converse to the Bessel--Riemann--Lebesgue lemma (`√x f(x) ∈
L¹([0, 1])` for `0 ≤ α < 1 / 2`), strengthening Theorem 4.1 (`\label{thm:mainthmrootx}`,
`sdthm.tex` lines 38--87) by removing its dependence on the false conjecture `BesselFejerNonneg`. -/
theorem exists_integrableOn_sqrt_mul_besselFourierCoeff_ge {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) {a : ℕ → ℝ}
    (ha0 : ∀ m : ℕ, 1 ≤ m → 0 ≤ a m) (halim : Tendsto a atTop (𝓝 0)) :
    ∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ √x * f x) (Icc 0 1) ∧
      (∀ m : ℕ, 1 ≤ m → 0 ≤ a m ∧
        a m ≤ besselFourierCoeff f m / (besselJZero m) ^ α) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f m / (besselJZero m) ^ α) atTop (𝓝 0) := by
  obtain ⟨c, f, hc_conv, hc_anti, hc_lim, hac, hwf_int, hcoeff⟩ :=
    exists_series_kernel_synthesis continuous_sqrt.continuousOn (continuous_besselFejerKernel α)
      (exists_integral_abs_sqrt_mul_besselFejerKernel_le hα0 hα1)
      (exists_integral_abs_mul_of_sqrt (continuous_besselFejerKernel α)
        (exists_integral_abs_sqrt_mul_besselFejerKernel_le hα0 hα1))
      ha0 halim
  have hfm : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f m = (besselJZero m) ^ α * c m := fun m hm ↦ by
    rw [hcoeff m hm]
    have hterm : ∀ l : ℕ,
        ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
          besselFourierCoeff (besselFejerKernel α (l + 1)) m =
        (if m ≤ l + 1 then
          ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
            (1 - (m : ℝ) / (((l + 1 : ℕ) : ℝ) + 1))
        else 0) * (besselJZero m) ^ α := fun l ↦ by
      rw [besselFourierCoeff_besselFejerKernel α (l + 1) m (by omega) hm]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [tsum_mul_right, tsum_ite_cesaro_secondDiff hc_conv hc_anti hc_lim hm, mul_comm]
  have hdiv : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f m / (besselJZero m) ^ α = c m := fun m hm ↦ by
    have hj_pos : 0 < (besselJZero m) ^ α := rpow_pos_of_pos (besselJZero_pos hm) α
    rw [hfm m hm, mul_div_cancel_left₀ _ hj_pos.ne']
  refine ⟨f, hwf_int, fun m hm ↦ ⟨ha0 m hm, ?_⟩, ?_⟩
  · rw [hdiv m hm]; exact hac m hm
  · exact hc_lim.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ (hdiv m hm).symm⟩)

/-- Unconditional even-frequency parity refinement of Theorem 4.1 (`√x f(x) ∈ L¹([0, 1])`,
`f_{2m+1} = 0`). -/
theorem exists_integrableOn_sqrt_mul_besselFourierCoeff_odd_zero {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) {a : ℕ → ℝ}
    (ha0 : ∀ m : ℕ, 1 ≤ m → 0 ≤ a m) (halim : Tendsto a atTop (𝓝 0)) :
    ∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ √x * f x) (Icc 0 1) ∧
      besselFourierCoeff f 1 = 0 ∧
      (∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m + 1) = 0 ∧ 0 ≤ a m ∧
        a m ≤ besselFourierCoeff f (2 * m) / (besselJZero m) ^ α) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f (2 * m) / (besselJZero m) ^ α) atTop (𝓝 0) := by
  obtain ⟨c, f, hc_conv, hc_anti, hc_lim, hac, hwf_int, hcoeff⟩ :=
    exists_series_kernel_synthesis continuous_sqrt.continuousOn (continuous_besselFejerKernelEven α)
      (exists_integral_abs_sqrt_mul_besselFejerKernelEven_le hα0 hα1)
      (exists_integral_abs_mul_of_sqrt (continuous_besselFejerKernelEven α)
        (exists_integral_abs_sqrt_mul_besselFejerKernelEven_le hα0 hα1))
      ha0 halim
  have hf1 : besselFourierCoeff f 1 = 0 := by
    rw [hcoeff 1 le_rfl]
    have h0 : ∀ l : ℕ,
        ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
          besselFourierCoeff (besselFejerKernelEven α (l + 1)) 1 = 0 := fun l ↦ by
      rw [besselFourierCoeff_besselFejerKernelEven_two_mul_add_one α (l + 1) 0 (by omega),
        mul_zero]
    simp_rw [h0]; exact tsum_zero
  have hfev : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m) = (besselJZero m) ^ α * c m :=
    fun m hm ↦ by
      rw [hcoeff (2 * m) (by omega)]
      have hterm : ∀ l : ℕ,
          ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
            besselFourierCoeff (besselFejerKernelEven α (l + 1)) (2 * m) =
          (if m ≤ l + 1 then
            ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
              (1 - (m : ℝ) / (((l + 1 : ℕ) : ℝ) + 1))
          else 0) * (besselJZero m) ^ α := fun l ↦ by
        rw [besselFourierCoeff_besselFejerKernelEven_two_mul α (l + 1) m (by omega) hm]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [tsum_mul_right, tsum_ite_cesaro_secondDiff hc_conv hc_anti hc_lim hm, mul_comm]
  have hfodd : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m + 1) = 0 := fun m _ ↦ by
    rw [hcoeff (2 * m + 1) (by omega)]
    have h0 : ∀ l : ℕ,
        ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
          besselFourierCoeff (besselFejerKernelEven α (l + 1)) (2 * m + 1) = 0 := fun l ↦ by
      rw [besselFourierCoeff_besselFejerKernelEven_two_mul_add_one α (l + 1) m (by omega),
        mul_zero]
    simp_rw [h0]; exact tsum_zero
  have hdiv : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m) / (besselJZero m) ^ α = c m :=
    fun m hm ↦ by
      have hj_pos : 0 < (besselJZero m) ^ α := rpow_pos_of_pos (besselJZero_pos hm) α
      rw [hfev m hm, mul_div_cancel_left₀ _ hj_pos.ne']
  refine ⟨f, hwf_int, hf1, fun m hm ↦ ⟨hfodd m hm, ha0 m hm, ?_⟩, ?_⟩
  · rw [hdiv m hm]; exact hac m hm
  · exact hc_lim.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ (hdiv m hm).symm⟩)

/-- Unconditional odd-frequency parity refinement of Theorem 4.1 (`√x f(x) ∈ L¹([0, 1])`,
`f_{2m} = 0`). -/
theorem exists_integrableOn_sqrt_mul_besselFourierCoeff_even_zero {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) {a : ℕ → ℝ}
    (ha0 : ∀ m : ℕ, 1 ≤ m → 0 ≤ a m) (halim : Tendsto a atTop (𝓝 0)) :
    ∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ √x * f x) (Icc 0 1) ∧
      besselFourierCoeff f 1 = 0 ∧
      (∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m) = 0 ∧ 0 ≤ a m ∧
        a m ≤ besselFourierCoeff f (2 * m + 1) / (besselJZero m) ^ α) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f (2 * m + 1) / (besselJZero m) ^ α) atTop (𝓝 0) := by
  obtain ⟨c, f, hc_conv, hc_anti, hc_lim, hac, hwf_int, hcoeff⟩ :=
    exists_series_kernel_synthesis continuous_sqrt.continuousOn (continuous_besselFejerKernelOdd α)
      (exists_integral_abs_sqrt_mul_besselFejerKernelOdd_le hα0 hα1)
      (exists_integral_abs_mul_of_sqrt (continuous_besselFejerKernelOdd α)
        (exists_integral_abs_sqrt_mul_besselFejerKernelOdd_le hα0 hα1))
      ha0 halim
  have hf1 : besselFourierCoeff f 1 = 0 := by
    rw [hcoeff 1 le_rfl]
    have h0 : ∀ l : ℕ,
        ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
          besselFourierCoeff (besselFejerKernelOdd α (l + 1)) 1 = 0 := fun l ↦ by
      rw [besselFourierCoeff_besselFejerKernelOdd_one α (l + 1) (by omega), mul_zero]
    simp_rw [h0]; exact tsum_zero
  have hfev : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m) = 0 := fun m hm ↦ by
    rw [hcoeff (2 * m) (by omega)]
    have h0 : ∀ l : ℕ,
        ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
          besselFourierCoeff (besselFejerKernelOdd α (l + 1)) (2 * m) = 0 := fun l ↦ by
      rw [besselFourierCoeff_besselFejerKernelOdd_two_mul α (l + 1) m (by omega) hm, mul_zero]
    simp_rw [h0]; exact tsum_zero
  have hfodd : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m + 1) = (besselJZero m) ^ α * c m :=
    fun m hm ↦ by
      rw [hcoeff (2 * m + 1) (by omega)]
      have hterm : ∀ l : ℕ,
          ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
            besselFourierCoeff (besselFejerKernelOdd α (l + 1)) (2 * m + 1) =
          (if m ≤ l + 1 then
            ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
              (1 - (m : ℝ) / (((l + 1 : ℕ) : ℝ) + 1))
          else 0) * (besselJZero m) ^ α := fun l ↦ by
        rw [besselFourierCoeff_besselFejerKernelOdd_two_mul_add_one α (l + 1) m (by omega) hm]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [tsum_mul_right, tsum_ite_cesaro_secondDiff hc_conv hc_anti hc_lim hm, mul_comm]
  have hdiv : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m + 1) / (besselJZero m) ^ α = c m :=
    fun m hm ↦ by
      have hj_pos : 0 < (besselJZero m) ^ α := rpow_pos_of_pos (besselJZero_pos hm) α
      rw [hfodd m hm, mul_div_cancel_left₀ _ hj_pos.ne']
  refine ⟨f, hwf_int, hf1, fun m hm ↦ ⟨hfev m hm, ha0 m hm, ?_⟩, ?_⟩
  · rw [hdiv m hm]; exact hac m hm
  · exact hc_lim.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ (hdiv m hm).symm⟩)

/-- Complete unconditional strong decay theorem (`\label{thm:mainthmrootx}`, `sdthm.tex` lines
38--47) packaging the general `√x f(x) ∈ L¹([0, 1])` theorem together with both parity
refinements. -/
theorem exists_integrableOn_sqrt_mul_besselFourierCoeff_full {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) {a : ℕ → ℝ}
    (ha0 : ∀ m : ℕ, 1 ≤ m → 0 ≤ a m) (halim : Tendsto a atTop (𝓝 0)) :
    (∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ √x * f x) (Icc 0 1) ∧
      (∀ m : ℕ, 1 ≤ m → 0 ≤ a m ∧
        a m ≤ besselFourierCoeff f m / (besselJZero m) ^ α) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f m / (besselJZero m) ^ α) atTop (𝓝 0)) ∧
    (∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ √x * f x) (Icc 0 1) ∧
      besselFourierCoeff f 1 = 0 ∧
      (∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m) = 0 ∧ 0 ≤ a m ∧
        a m ≤ besselFourierCoeff f (2 * m + 1) / (besselJZero m) ^ α) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f (2 * m + 1) / (besselJZero m) ^ α) atTop (𝓝 0)) ∧
    (∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ √x * f x) (Icc 0 1) ∧
      besselFourierCoeff f 1 = 0 ∧
      (∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m + 1) = 0 ∧ 0 ≤ a m ∧
        a m ≤ besselFourierCoeff f (2 * m) / (besselJZero m) ^ α) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f (2 * m) / (besselJZero m) ^ α) atTop (𝓝 0)) :=
  ⟨exists_integrableOn_sqrt_mul_besselFourierCoeff_ge hα0 hα1 ha0 halim,
   exists_integrableOn_sqrt_mul_besselFourierCoeff_even_zero hα0 hα1 ha0 halim,
   exists_integrableOn_sqrt_mul_besselFourierCoeff_odd_zero hα0 hα1 ha0 halim⟩

/-- Literal conditional statement of Theorem 4.1 (`\label{thm:mainthmrootx}`, `sdthm.tex` lines
38--47) taking `BesselFejerNonneg` as an explicit hypothesis and using
nonnegativity of `besselFejerKernel α M` on `[0, 1]` (`sdthm.tex` lines 52--54). -/
theorem exists_integrableOn_sqrt_mul_besselFourierCoeff_of_besselFejerNonneg
    (hpos : BesselFejerNonneg) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) {a : ℕ → ℝ}
    (ha0 : ∀ m : ℕ, 1 ≤ m → 0 ≤ a m) (halim : Tendsto a atTop (𝓝 0)) :
    (∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ √x * f x) (Icc 0 1) ∧
      (∀ m : ℕ, 1 ≤ m → 0 ≤ a m ∧
        a m ≤ besselFourierCoeff f m / (besselJZero m) ^ α) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f m / (besselJZero m) ^ α) atTop (𝓝 0)) ∧
    (∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ √x * f x) (Icc 0 1) ∧
      besselFourierCoeff f 1 = 0 ∧
      (∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m) = 0 ∧ 0 ≤ a m ∧
        a m ≤ besselFourierCoeff f (2 * m + 1) / (besselJZero m) ^ α) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f (2 * m + 1) / (besselJZero m) ^ α) atTop (𝓝 0)) ∧
    (∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ √x * f x) (Icc 0 1) ∧
      besselFourierCoeff f 1 = 0 ∧
      (∀ m : ℕ, 1 ≤ m → besselFourierCoeff f (2 * m + 1) = 0 ∧ 0 ≤ a m ∧
        a m ≤ besselFourierCoeff f (2 * m) / (besselJZero m) ^ α) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f (2 * m) / (besselJZero m) ^ α) atTop (𝓝 0)) := by
  have hL1_pos : ∀ M : ℕ, 1 ≤ M →
      ∫ x in (0 : ℝ)..1, |√x * besselFejerKernel α M x| =
        ∫ x in (0 : ℝ)..1, √x * besselFejerKernel α M x := fun M hM ↦
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact abs_of_nonneg
        (mul_nonneg (sqrt_nonneg x) ((besselFejerNonneg_iff.mp hpos) α hα0 hα1.le M hM x hx))
  obtain ⟨h1, h2, h3⟩ := exists_integrableOn_sqrt_mul_besselFourierCoeff_full hα0 hα1 ha0 halim
  refine ⟨?_, h2, h3⟩
  rcases h1 with ⟨f, hf_int, hf_bd, hf_lim⟩
  exact ⟨f, hf_int.congr_fun (fun x _ ↦ by
    have _ := hL1_pos 1 le_rfl; rfl) measurableSet_Icc, hf_bd, hf_lim⟩

/-! ### 4. Critical Endpoint `α = 1 / 2` (`\label{conj:decay}`, Conjecture 2) -/

/-- Unconditional endpoint theorem at `α = 1 / 2` (`sdthm.tex` Remark, lines 88--126, and
Conjecture 2, `conc.tex` lines 18--24): for every nonnegative null sequence
`a_m → 0`, there exists `f` with `x f(x) ∈ L¹([0, 1])` and `0 ≤ a_m ≤ f_m / √j_m → 0`. -/
theorem exists_integrableOn_mul_besselFourierCoeff_one_half_ge {a : ℕ → ℝ}
    (ha0 : ∀ m : ℕ, 1 ≤ m → 0 ≤ a m) (halim : Tendsto a atTop (𝓝 0)) :
    ∃ f : ℝ → ℝ, IntegrableOn (fun x ↦ x * f x) (Icc 0 1) ∧
      (∀ m : ℕ, 1 ≤ m → a m ≤ besselFourierCoeff f m / √(besselJZero m)) ∧
      Tendsto (fun m : ℕ ↦ besselFourierCoeff f m / √(besselJZero m)) atTop (𝓝 0) := by
  obtain ⟨c, f, hc_conv, hc_anti, hc_lim, hac, hwf_int, hcoeff⟩ :=
    exists_series_kernel_synthesis continuous_id.continuousOn (continuous_besselFejerKernel (1 / 2))
      exists_integral_abs_mul_besselFejerKernel_one_half_le
      exists_integral_abs_mul_besselFejerKernel_one_half_le
      ha0 halim
  have hfm : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f m = √(besselJZero m) * c m := fun m hm ↦ by
    rw [hcoeff m hm]
    have hterm : ∀ l : ℕ,
        ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
          besselFourierCoeff (besselFejerKernel (1 / 2) (l + 1)) m =
        (if m ≤ l + 1 then
          ((l + 1 : ℕ) + 1 : ℝ) * (c (l + 1) + c (l + 3) - 2 * c (l + 2)) *
            (1 - (m : ℝ) / (((l + 1 : ℕ) : ℝ) + 1))
        else 0) * √(besselJZero m) := fun l ↦ by
      rw [besselFourierCoeff_besselFejerKernel (1 / 2) (l + 1) m (by omega) hm,
        ← sqrt_eq_rpow]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [tsum_mul_right, tsum_ite_cesaro_secondDiff hc_conv hc_anti hc_lim hm, mul_comm]
  have hdiv : ∀ m : ℕ, 1 ≤ m → besselFourierCoeff f m / √(besselJZero m) = c m := fun m hm ↦ by
    have hj_pos : 0 < √(besselJZero m) := sqrt_pos.mpr (besselJZero_pos hm)
    rw [hfm m hm, mul_div_cancel_left₀ _ hj_pos.ne']
  refine ⟨f, hwf_int, fun m hm ↦ ?_, ?_⟩
  · rw [hdiv m hm]; exact hac m hm
  · exact hc_lim.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ (hdiv m hm).symm⟩)

/-- Unconditional proof of Conjecture 2 (`\label{conj:decay}`, `conc.tex` lines 18--24) under
standard Lean axioms. -/
theorem besselDecayEndpointConjecture : BesselDecayEndpointConjecture :=
  besselDecayEndpointConjecture_iff.mpr fun _ ha0 halim ↦
    exists_integrableOn_mul_besselFourierCoeff_one_half_ge ha0 halim

end Papers.arxiv_2410_17681
