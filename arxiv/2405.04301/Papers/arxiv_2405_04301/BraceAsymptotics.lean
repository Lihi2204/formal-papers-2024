module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haizhong Li, Yao Wan, "Classification of
   solutions to the isotropic horospherical p-Minkowski problem in hyperbolic plane",
   arXiv:2405.04301, https://arxiv.org/abs/2405.04301, DOI: https://doi.org/10.1063/5.0264813.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04301.PeriodContinuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Limits of Period Functions in $(\alpha, r)$ Coordinates

Boundary asymptotic limits of the braced period functions $\Theta_{p, q}\{\alpha, r\}$ and
$\Theta_p\{\alpha, r\}$ as $p \to -\infty$, $q \to +\infty$, $r \to 1^+$, and $r \to +\infty$
for `arXiv:2405.04301` under standard Lean axioms.

## Main declarations

* `tendsto_periodThetaPQBrace_p_atBot`, `tendsto_periodThetaPBrace_p_atBot`:
  limits as $p \to -\infty$ on $D_2$.
* `tendsto_periodThetaPQBrace_q_atTop`: limit as $q \to +\infty$ on $D_2$.
* `tendsto_periodThetaPQBrace_r_nhdsGT_one`, `tendsto_periodThetaPBrace_r_nhdsGT_one`:
  limits as $r \to 1^+$ for $0 < \alpha < 1$.
* `tendsto_periodThetaPQBrace_of_tendsto_atTop`, `tendsto_periodThetaPQBrace_r_atTop`,
  `tendsto_periodThetaPBrace_r_atTop`: dominated-convergence limit $\pi / 2$ along families
  with $r \to +\infty$ and as $r \to +\infty$ for fixed $\alpha \in (0, 1)$.

## Source correspondence

* `main.tex` (`arXiv:2405.04301`) — Section 3 `\label{Thm3.1}`
  and Section 6.3 `\label{Thm6.3}` limits in $(\alpha, r)$ coordinates (lines 470–478, 875–884,
  932–967).

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology ContDiff Interval

namespace Papers.arxiv_2405_04301

private lemma ae_ne_vol (c : ℝ) : ∀ᵐ t ∂volume, t ≠ c := by
  rw [ae_iff]; simp [measure_singleton c]

private lemma rpow_neg_two_eq {x : ℝ} (hx : 0 < x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]

private lemma integral_inv_sqrt_arccos_radicand {α r : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hr : 1 < r) :
    ∫ s in (1 : ℝ)..r, (Real.sqrt ((r ^ 2 - s ^ 2) * (1 - α ^ 2 * s ^ (-2 : ℝ))))⁻¹ =
      Real.arccos (Real.sqrt ((1 - α ^ 2) / (r ^ 2 - α ^ 2))) := by
  have hrα : 0 < r ^ 2 - α ^ 2 := by nlinarith
  set Φ : ℝ → ℝ := fun s ↦ -Real.arccos (Real.sqrt ((s ^ 2 - α ^ 2) / (r ^ 2 - α ^ 2)))
  have hΦ_cont : ContinuousOn Φ (Icc 1 r) := (Real.continuous_arccos.comp
    (Real.continuous_sqrt.comp (((continuous_id.pow 2).sub
      continuous_const).div_const _))).neg.continuousOn
  have hΦ_deriv : ∀ s ∈ Ioo 1 r,
      HasDerivAt Φ ((Real.sqrt ((r ^ 2 - s ^ 2) * (1 - α ^ 2 * s ^ (-2 : ℝ))))⁻¹) s :=
    fun s hs ↦ by
    have hs_pos := zero_lt_one.trans hs.1
    have hsα : 0 < s ^ 2 - α ^ 2 := by nlinarith [hs.1, hα0, hα1]
    have hrs : 0 < r ^ 2 - s ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hs.2 hs_pos.le two_ne_zero)
    have hdiv_pos : 0 < (s ^ 2 - α ^ 2) / (r ^ 2 - α ^ 2) := div_pos hsα hrα
    have hu_lt1 : Real.sqrt ((s ^ 2 - α ^ 2) / (r ^ 2 - α ^ 2)) < 1 :=
      Real.sqrt_lt' zero_lt_one |>.mpr (by rw [one_pow, div_lt_one hrα]; linarith)
    let hd_sub :
        HasDerivAt (fun x ↦ (x ^ 2 - α ^ 2) / (r ^ 2 - α ^ 2))
          (2 * s / (r ^ 2 - α ^ 2)) s := by
      simpa using ((hasDerivAt_pow 2 s).sub_const (α ^ 2)).div_const (r ^ 2 - α ^ 2)
    refine (((Real.hasDerivAt_arccos (by linarith [Real.sqrt_pos.mpr hdiv_pos])
      hu_lt1.ne).comp s (hd_sub.sqrt hdiv_pos.ne')).neg).congr_deriv ?_
    rw [show 1 - (Real.sqrt ((s ^ 2 - α ^ 2) / (r ^ 2 - α ^ 2))) ^ 2 =
        (r ^ 2 - s ^ 2) / (r ^ 2 - α ^ 2) by
        rw [Real.sq_sqrt hdiv_pos.le, one_sub_div hrα.ne']; congr 1; ring,
      show (r ^ 2 - s ^ 2) * (1 - α ^ 2 * s ^ (-2 : ℝ)) =
        (r ^ 2 - s ^ 2) * (s ^ 2 - α ^ 2) / s ^ 2 by
        rw [rpow_neg_two_eq hs_pos]; field_simp [hs_pos.ne'],
      Real.sqrt_div hrs.le, Real.sqrt_div hsα.le, Real.sqrt_div (mul_pos hrs hsα).le,
      Real.sqrt_mul hrs.le, Real.sqrt_sq hs_pos.le]
    field_simp [(Real.sqrt_pos.mpr hrα).ne', (Real.sqrt_pos.mpr hrs).ne',
      (Real.sqrt_pos.mpr hsα).ne', hs_pos.ne']; linear_combination Real.sq_sqrt hrα.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hΦ_cont hΦ_deriv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hΦ_cont hΦ_deriv
        fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)))]
  dsimp [Φ]; rw [div_self hrα.ne', Real.sqrt_one, Real.arccos_one, one_pow]; ring

private lemma tendsto_arccos_of_radicand_tendsto {l : Filter ℝ} [l.IsCountablyGenerated]
    {pf qf : ℝ → ℝ} {α r : ℝ} (hD2 : (α, r) ∈ periodDomainD2)
    (hpq : ∀ᶠ x in l, pf x ≤ -1 ∧ 1 ≤ qf x)
    (hpt : ∀ s ∈ Ioo 1 r, Tendsto (fun x ↦ radicandFPQ (pf x) (qf x) s α r) l
      (𝓝 ((r ^ 2 - s ^ 2) * (1 - α ^ 2 * s ^ (-2 : ℝ))))) :
    Tendsto (fun x ↦ periodThetaPQBrace (pf x) (qf x) α r) l
      (𝓝 (Real.arccos (Real.sqrt ((1 - α ^ 2) / (r ^ 2 - α ^ 2))))) := by
  obtain ⟨hα0, hα1, hr⟩ := hD2; dsimp only at hα0 hα1 hr
  have hint_bd : IntervalIntegrable
      (fun s : ℝ ↦ (Real.sqrt ((r ^ 2 - s ^ 2) * (s ^ 2 - 1) / s ^ 2))⁻¹) volume 1 r :=
    (intervalIntegrable_inv_sqrt_radicandFP (p := -1) (α := 0) le_rfl le_rfl zero_le_one hr).congr
      fun s hs ↦ by
        rw [uIoc_of_le hr.le] at hs; rw [radicandFP_neg_one_eq hr (by linarith [hs.1])]
  rw [← integral_inv_sqrt_arccos_radicand hα0.le hα1 hr]; simp only [periodThetaPQBrace_def]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun s ↦ (Real.sqrt ((r ^ 2 - s ^ 2) * (s ^ 2 - 1) / s ^ 2))⁻¹)
    (Filter.Eventually.of_forall fun x ↦ by
      simp only [radicandFPQ_def]
      exact (by measurability : Measurable _).aestronglyMeasurable.restrict)
    (hpq.mono fun x ⟨hpx, hqx⟩ ↦ ?_) hint_bd ?_
  · filter_upwards [ae_ne_vol r] with s hsr hs
    rw [uIoc_of_le hr.le] at hs; have hs_oo : s ∈ Ioo 1 r := ⟨hs.1, lt_of_le_of_ne hs.2 hsr⟩
    have hpos : 0 < (r ^ 2 - s ^ 2) * (s ^ 2 - 1) / s ^ 2 := div_pos (mul_pos (sub_pos.mpr
      (pow_lt_pow_left₀ hs_oo.2 (zero_lt_one.trans hs_oo.1).le two_ne_zero))
      (by nlinarith [hs_oo.1])) (sq_pos_of_pos (zero_lt_one.trans hs_oo.1))
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt
      (s_inv_sq_mul_le_radicandFPQ hpx hqx hα0.le hα1.le hr (Ioo_subset_Icc_self hs_oo)))
  · filter_upwards [ae_ne_vol r] with s hsr hs
    rw [uIoc_of_le hr.le] at hs; have hs_oo : s ∈ Ioo 1 r := ⟨hs.1, lt_of_le_of_ne hs.2 hsr⟩
    have h2 : α ^ 2 * s ^ (-2 : ℝ) < 1 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hs_oo.1.le (by norm_num))
        (sq_nonneg α)).trans_lt (by nlinarith)
    have hlim_pos : 0 < (r ^ 2 - s ^ 2) * (1 - α ^ 2 * s ^ (-2 : ℝ)) := mul_pos (sub_pos.mpr
      (pow_lt_pow_left₀ hs_oo.2 (zero_lt_one.trans hs_oo.1).le two_ne_zero)) (sub_pos.mpr h2)
    exact ((hpt s hs_oo).sqrt).inv₀ (Real.sqrt_pos.mpr hlim_pos).ne'

private lemma tendsto_div_sub_ratios {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l (𝓝 0)) (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun x ↦ (1 - f x) / (1 - g x)) l (𝓝 1) ∧
      Tendsto (fun x ↦ (f x - g x) / (1 - g x)) l (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · simpa [Pi.div_def, Pi.sub_def] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hf).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hg) (by norm_num) :
        Tendsto (fun x ↦ (1 - f x) / (1 - g x)) l (𝓝 ((1 - 0) / (1 - 0))))
  · simpa [Pi.div_def, Pi.sub_def] using
      ((hf.sub hg).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hg) (by norm_num) :
        Tendsto (fun x ↦ (f x - g x) / (1 - g x)) l (𝓝 ((0 - 0) / (1 - 0))))

/-- Limit $\lim_{p \to -\infty} \Theta_{p, q}\{\alpha, r\} =
\arccos \sqrt{(1 - \alpha^2) / (r^2 - \alpha^2)}$ for $1 \le q$ and $(\alpha, r) \in D_2$. -/
theorem tendsto_periodThetaPQBrace_p_atBot {q α r : ℝ}
    (hq : 1 ≤ q) (h : (α, r) ∈ periodDomainD2) :
    Tendsto (fun p ↦ periodThetaPQBrace p q α r) atBot
      (𝓝 (Real.arccos (Real.sqrt ((1 - α ^ 2) / (r ^ 2 - α ^ 2))))) := by
  have hq_pos := zero_lt_one.trans_le hq
  refine tendsto_arccos_of_radicand_tendsto h
    (Filter.Eventually.mono (Iic_mem_atBot (-1)) fun _ hp ↦ ⟨hp, hq⟩) fun s hs ↦ ?_
  have hs_pos := zero_lt_one.trans hs.1
  have ht_2p : Tendsto (fun p : ℝ ↦ 2 * p) atBot atBot := tendsto_id.const_mul_atBot zero_lt_two
  obtain ⟨ht_w1, ht_w2⟩ := tendsto_div_sub_ratios
    ((tendsto_rpow_atBot_of_base_gt_one s hs.1).comp ht_2p)
    ((tendsto_rpow_atBot_of_base_gt_one r h.2.2).comp ht_2p)
  have ht_B : Tendsto (fun p : ℝ ↦
      (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * (r ^ 2 + α ^ 2) ^ q +
        (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) * (1 + α ^ 2 * r ^ 2) ^ q)
      atBot (𝓝 ((r ^ 2 + α ^ 2) ^ q)) := by
    simpa using (ht_w1.mul_const ((r ^ 2 + α ^ 2) ^ q)).add
      (ht_w2.mul_const ((1 + α ^ 2 * r ^ 2) ^ q))
  have hr2α_pos : 0 < r ^ 2 + α ^ 2 := by nlinarith [h.2.2]
  have ht_Bq := ht_B.rpow (tendsto_const_nhds (x := 1 / q))
    (Or.inl (Real.rpow_pos_of_pos hr2α_pos q).ne')
  rw [← Real.rpow_mul hr2α_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at ht_Bq
  rw [show (r ^ 2 - s ^ 2) * (1 - α ^ 2 * s ^ (-2 : ℝ)) =
      r ^ 2 + α ^ 2 - s ^ 2 - α ^ 2 * r ^ 2 * s ^ (-2 : ℝ) by
    rw [rpow_neg_two_eq hs_pos]; field_simp [hs_pos.ne']; ring]
  exact ((ht_Bq.sub_const (s ^ 2)).sub_const (α ^ 2 * r ^ 2 * s ^ (-2 : ℝ))).congr
    fun _ ↦ (radicandFPQ_def _ _ _ _ _).symm

/-- Limit $\lim_{p \to -\infty} \Theta_p\{\alpha, r\} =
\arccos \sqrt{(1 - \alpha^2) / (r^2 - \alpha^2)}$ for $(\alpha, r) \in D_2$. -/
theorem tendsto_periodThetaPBrace_p_atBot {α r : ℝ} (h : (α, r) ∈ periodDomainD2) :
    Tendsto (fun p ↦ periodThetaPBrace p α r) atBot
      (𝓝 (Real.arccos (Real.sqrt ((1 - α ^ 2) / (r ^ 2 - α ^ 2))))) :=
  (tendsto_periodThetaPQBrace_p_atBot le_rfl h).congr fun p ↦ periodThetaPQBrace_one p α r

/-- Limit $\lim_{q \to +\infty} \Theta_{p, q}\{\alpha, r\} =
\arccos \sqrt{(1 - \alpha^2) / (r^2 - \alpha^2)}$ for $p \le -1$ and $(\alpha, r) \in D_2$. -/
theorem tendsto_periodThetaPQBrace_q_atTop {p α r : ℝ}
    (hp : p ≤ -1) (h : (α, r) ∈ periodDomainD2) :
    Tendsto (fun q ↦ periodThetaPQBrace p q α r) atTop
      (𝓝 (Real.arccos (Real.sqrt ((1 - α ^ 2) / (r ^ 2 - α ^ 2))))) := by
  obtain ⟨hα0, hα1, hr⟩ := h
  refine tendsto_arccos_of_radicand_tendsto ⟨hα0, hα1, hr⟩
    (Filter.Eventually.mono (Ici_mem_atTop 1) fun _ hq ↦ ⟨hp, hq⟩) fun s hs ↦ ?_
  dsimp only at hα0 hα1 hr; have hs_pos := zero_lt_one.trans hs.1
  have hden_pos : 0 < 1 - r ^ (2 * p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith))
  set w₁ := (1 - s ^ (2 * p)) / (1 - r ^ (2 * p))
  set w₂ := (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p))
  have hw₁ : 0 < w₁ :=
    div_pos (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hs.1 (by linarith))) hden_pos
  have hw₂ : 0 < w₂ :=
    div_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_neg hs_pos hs.2 (by linarith))) hden_pos
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hden_pos.ne']; ring
  set A := r ^ 2 + α ^ 2; set B := 1 + α ^ 2 * r ^ 2
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hBA : B ≤ A := by
    have : 0 ≤ (r ^ 2 - 1) * (1 - α ^ 2) := mul_nonneg (by nlinarith) (by nlinarith)
    dsimp [A, B]; linarith
  have hA_pos := hB_pos.trans_le hBA
  have ht_w1q : Tendsto (fun q : ℝ ↦ w₁ ^ (1 / q) * A) atTop (𝓝 A) := by
    have ht_pow := (tendsto_const_nhds (x := w₁)).rpow
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id) (Or.inl hw₁.ne')
    rw [Real.rpow_zero] at ht_pow; simpa using ht_pow.mul_const A
  have ht_mean : Tendsto (fun q : ℝ ↦ (w₁ * A ^ q + w₂ * B ^ q) ^ (1 / q)) atTop (𝓝 A) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_w1q tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with q (hq : 0 < q)
    · calc w₁ ^ (1 / q) * A = (w₁ * A ^ q) ^ (1 / q) := by
            rw [Real.mul_rpow hw₁.le (Real.rpow_nonneg hA_pos.le _),
              ← Real.rpow_mul hA_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one]
        _ ≤ (w₁ * A ^ q + w₂ * B ^ q) ^ (1 / q) := Real.rpow_le_rpow (by positivity)
            (le_add_of_nonneg_right (by positivity)) (one_div_pos.mpr hq).le
    · have h2 : w₁ * A ^ q + w₂ * B ^ q ≤ A ^ q :=
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB_pos.le hBA hq.le)
          hw₂.le)).trans_eq (by rw [← add_mul, hw_sum, one_mul])
      calc (w₁ * A ^ q + w₂ * B ^ q) ^ (1 / q) ≤ (A ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow (by positivity) h2 (one_div_pos.mpr hq).le
        _ = A := by rw [← Real.rpow_mul hA_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one]
  rw [show (r ^ 2 - s ^ 2) * (1 - α ^ 2 * s ^ (-2 : ℝ)) =
      A - s ^ 2 - α ^ 2 * r ^ 2 * s ^ (-2 : ℝ) by
    dsimp [A]; rw [rpow_neg_two_eq hs_pos]; field_simp [hs_pos.ne']; ring]
  exact ((ht_mean.sub_const (s ^ 2)).sub_const (α ^ 2 * r ^ 2 * s ^ (-2 : ℝ))).congr
    fun _ ↦ (radicandFPQ_def _ _ _ _ _).symm

private lemma nonneg_of_deriv2_nonpos_local {a b : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (hcont : ContinuousOn φ (Icc a b)) (hd1 : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t)
    (hd2 : ∀ t ∈ Ioo a b, HasDerivAt φ' (φ'' t) t) (ha : φ a = 0) (hb : φ b = 0)
    (h_le : ∀ t ∈ Ioo a b, φ'' t ≤ 0) : ∀ u ∈ Icc a b, 0 ≤ φ u := fun u hu ↦ by
  rcases eq_or_lt_of_le hu.1 with rfl | hua; · exact ha.symm.le
  rcases eq_or_lt_of_le hu.2 with rfl | hub; · exact hb.symm.le
  obtain ⟨η₁, hη₁, hmv₁⟩ := exists_hasDerivAt_eq_slope φ (f' := φ') hua
    (hcont.mono (Icc_subset_Icc le_rfl hub.le)) fun t ht ↦ hd1 t ⟨ht.1, ht.2.trans hub⟩
  obtain ⟨η₂, hη₂, hmv₂⟩ := exists_hasDerivAt_eq_slope φ (f' := φ') hub
    (hcont.mono (Icc_subset_Icc hua.le le_rfl)) fun t ht ↦ hd1 t ⟨hua.trans ht.1, ht.2⟩
  have hη12 := hη₁.2.trans hη₂.1
  obtain ⟨η₃, hη₃, hmv₃⟩ := exists_hasDerivAt_eq_slope φ' (f' := φ'') hη12
    (fun t ht ↦
      (hd2 t ⟨hη₁.1.trans_le ht.1, lt_of_le_of_lt ht.2 hη₂.2⟩).continuousAt.continuousWithinAt)
    fun t ht ↦ hd2 t ⟨hη₁.1.trans ht.1, ht.2.trans hη₂.2⟩
  have hmul := mul_nonpos_of_nonpos_of_nonneg
    (h_le η₃ ⟨hη₁.1.trans hη₃.1, hη₃.2.trans hη₂.2⟩) (sub_pos.mpr hη12).le
  rw [hmv₃, div_mul_cancel₀ _ (sub_pos.mpr hη12).ne', hmv₁, hmv₂, ha, hb, sub_zero, zero_sub]
    at hmul
  by_contra! hlt
  linarith [div_neg_of_neg_of_pos hlt (sub_pos.mpr hua),
    div_pos (neg_pos.mpr hlt) (sub_pos.mpr hub)]

private lemma integral_inv_sqrt_sandwich_local {a b m₁ m₂ : ℝ} {f f' f'' : ℝ → ℝ}
    (hab : a < b) (hm₁ : 0 < m₁) (hm₂ : 0 ≤ m₂) (hf_cont : ContinuousOn f (Icc a b))
    (hf'_hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hf''_hd : ∀ s ∈ Ioo a b, HasDerivAt f' (f'' s) s) (ha0 : f a = 0) (hb0 : f b = 0)
    (hlo : ∀ s ∈ Ioo a b, -2 * m₂ ≤ f'' s) (hhi : ∀ s ∈ Ioo a b, f'' s ≤ -2 * m₁)
    (hpos : ∀ s ∈ Ioo a b, 0 < f s)
    (hint_f : IntervalIntegrable (fun s ↦ (Real.sqrt (f s))⁻¹) volume a b) :
    Real.pi / Real.sqrt m₂ ≤ ∫ s in a..b, (Real.sqrt (f s))⁻¹ ∧
      (∫ s in a..b, (Real.sqrt (f s))⁻¹) ≤ Real.pi / Real.sqrt m₁ := by
  have hd_q : ∀ t : ℝ, HasDerivAt (fun x ↦ (b - x) * (x - a)) (b + a - 2 * t) t := fun t ↦
    (((hasDerivAt_const t b).sub (hasDerivAt_id' t)).mul
      ((hasDerivAt_id' t).sub (hasDerivAt_const t a))).congr_deriv (by simp; ring)
  have hdd_q : ∀ t : ℝ, HasDerivAt (fun x ↦ b + a - 2 * x) (-2) t := fun t ↦
    ((hasDerivAt_const t (b + a)).sub ((hasDerivAt_id' t).const_mul 2)).congr_deriv (by ring)
  have hs_lo := nonneg_of_deriv2_nonpos_local (φ' := fun x ↦ f' x - m₁ * (b + a - 2 * x))
    (φ'' := fun x ↦ f'' x + 2 * m₁) (hf_cont.sub (by fun_prop))
    (fun t ht ↦ (hf'_hd t ht).sub ((hd_q t).const_mul m₁))
    (fun t ht ↦ ((hf''_hd t ht).sub ((hdd_q t).const_mul m₁)).congr_deriv (by simp; ring))
    (by simp [ha0]) (by simp [hb0]) (fun t ht ↦ by linarith [hhi t ht])
  have hs_hi := nonneg_of_deriv2_nonpos_local (φ' := fun x ↦ m₂ * (b + a - 2 * x) - f' x)
    (φ'' := fun x ↦ -2 * m₂ - f'' x) ((by fun_prop : ContinuousOn _ (Icc a b)).sub hf_cont)
    (fun t ht ↦ ((hd_q t).const_mul m₂).sub (hf'_hd t ht))
    (fun t ht ↦ (((hdd_q t).const_mul m₂).sub (hf''_hd t ht)).congr_deriv (by simp; ring))
    (by simp [ha0]) (by simp [hb0]) (fun t ht ↦ by linarith [hlo t ht])
  obtain ⟨hq_int, hq_val⟩ := intervalIntegrable_and_integral_inv_sqrt_quad hab
  refine ⟨?_, ?_⟩
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo hab.le
        (hq_int.const_mul (Real.sqrt m₂)⁻¹) hint_f fun s hs ↦ by
      have hi := inv_anti₀ (Real.sqrt_pos.mpr (hpos s hs))
        (Real.sqrt_le_sqrt (sub_nonneg.mp (hs_hi s (Ioo_subset_Icc_self hs))))
      rwa [Real.sqrt_mul hm₂, mul_inv] at hi
    rwa [intervalIntegral.integral_const_mul, hq_val, inv_mul_eq_div] at h
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo hab.le
        hint_f (hq_int.const_mul (Real.sqrt m₁)⁻¹) fun s hs ↦ by
      have hi := inv_anti₀ (Real.sqrt_pos.mpr
          (mul_pos hm₁ (mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hs.1))))
        (Real.sqrt_le_sqrt (sub_nonneg.mp (hs_lo s (Ioo_subset_Icc_self hs))))
      rwa [Real.sqrt_mul hm₁.le, mul_inv] at hi
    rwa [intervalIntegral.integral_const_mul, hq_val, inv_mul_eq_div] at h

/-- Limit $\lim_{r \to 1^+} \Theta_{p, q}\{\alpha, r\} =
\pi / \sqrt{(2 - 2p) + (2 + 2p)\alpha^2 + (2q - 2)\frac{(1 - \alpha^2)^2}{1 + \alpha^2}}$
for $p \le -1$, $1 \le q$, and $0 < \alpha < 1$. -/
theorem tendsto_periodThetaPQBrace_r_nhdsGT_one {p q α : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (periodThetaPQBrace p q α) (𝓝[>] 1)
      (𝓝 (Real.pi / Real.sqrt ((2 - 2 * p) + (2 + 2 * p) * α ^ 2 +
        (2 * q - 2) * (1 - α ^ 2) ^ 2 / (1 + α ^ 2)))) := by
  have hp_neg : p < 0 := by linarith
  have hq_pos := zero_lt_one.trans_le hq
  set W := 1 + α ^ 2; have hW_pos : 0 < W := by dsimp [W]; positivity
  set A := (2 - 2 * p) + (2 + 2 * p) * α ^ 2 + (2 * q - 2) * (1 - α ^ 2) ^ 2 / W
  have hA_pos : 0 < A := add_pos_of_pos_of_nonneg (by nlinarith [show α ^ 2 < 1 by nlinarith])
    (div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hW_pos.le)
  set K₀ := 2 * (1 - α ^ 2) * W ^ (q - 1)
  have hWq_pos : 0 < W ^ q := Real.rpow_pos_of_pos hW_pos q
  set Φ : ℝ × ℝ × ℝ × ℝ → ℝ := fun w ↦
    w.1 * (2 * p - 1) * w.2.2.1 ^ (2 * p - 2) * w.2.2.2 ^ (1 / q - 1) +
      (1 - q) * w.1 ^ 2 * w.2.2.1 ^ (4 * p - 2) * w.2.2.2 ^ (1 / q - 2) -
      2 - 6 * α ^ 2 * w.2.1 ^ 2 * w.2.2.1 ^ (-4 : ℝ)
  have hΦ_val : Φ (K₀, 1, 1, W ^ q) = -2 * A := by
    have hW1 : W ^ (q - 1) * (W ^ q) ^ (1 / q - 1) = 1 := by
      rw [← Real.rpow_mul hW_pos.le, ← Real.rpow_add hW_pos,
        show q - 1 + q * (1 / q - 1) = 0 by field_simp [hq_pos.ne']; ring, Real.rpow_zero]
    have hW2 : (W ^ (q - 1)) ^ 2 * (W ^ q) ^ (1 / q - 2) = W⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hW_pos.le, ← Real.rpow_mul hW_pos.le,
        ← Real.rpow_add hW_pos, show (q - 1) * (2 : ℕ) + q * (1 / q - 2) = -1 by
          push_cast; field_simp [hq_pos.ne']; ring, Real.rpow_neg_one]
    dsimp [Φ, K₀, A]; simp only [Real.one_rpow, mul_one, one_pow]
    calc _ = 2 * (1 - α ^ 2) * (2 * p - 1) * (W ^ (q - 1) * (W ^ q) ^ (1 / q - 1)) +
            (1 - q) * 4 * (1 - α ^ 2) ^ 2 * ((W ^ (q - 1)) ^ 2 * (W ^ q) ^ (1 / q - 2)) -
            2 - 6 * α ^ 2 := by ring
      _ = _ := by rw [hW1, hW2, mul_one]; field_simp [hW_pos.ne']; ring
  have hΦ_cont : ContinuousAt Φ (K₀, 1, 1, W ^ q) :=
    (((((continuousAt_fst.mul continuousAt_const).mul
      (continuousAt_snd.snd.fst.rpow continuousAt_const (Or.inl one_ne_zero))).mul
      (continuousAt_snd.snd.snd.rpow continuousAt_const (Or.inl hWq_pos.ne'))).add
      ((((continuousAt_const.mul (continuousAt_fst.pow 2)).mul
        (continuousAt_snd.snd.fst.rpow continuousAt_const (Or.inl one_ne_zero))).mul
        (continuousAt_snd.snd.snd.rpow continuousAt_const (Or.inl hWq_pos.ne'))))).sub
      continuousAt_const).sub ((continuousAt_const.mul (continuousAt_snd.fst.pow 2)).mul
        (continuousAt_snd.snd.fst.rpow continuousAt_const (Or.inl one_ne_zero)))
  have ht_K : Tendsto (fun r : ℝ ↦ (-2 * p / q) *
      (((r ^ 2 + α ^ 2) ^ q - (1 + α ^ 2 * r ^ 2) ^ q) / (1 - r ^ (2 * p))))
      (𝓝[>] 1) (𝓝 K₀) := by
    set g₁ : ℝ → ℝ := fun r ↦ (r ^ 2 + α ^ 2) ^ q - (1 + α ^ 2 * r ^ 2) ^ q
    set g₂ : ℝ → ℝ := fun r ↦ 1 - r ^ (2 * p)
    have hd₁ : HasDerivAt g₁ (2 * q * (1 - α ^ 2) * W ^ (q - 1)) 1 :=
      ((((hasDerivAt_pow 2 (1 : ℝ)).add_const (α ^ 2)).rpow_const (p := q)
        (Or.inl (by positivity))).sub ((((hasDerivAt_pow 2 (1 : ℝ)).const_mul
          (α ^ 2)).const_add 1).rpow_const (p := q) (Or.inl (by positivity)))).congr_deriv
        (by dsimp [W]; simp only [one_pow, mul_one]; ring)
    have hd₂ : HasDerivAt g₂ (-2 * p) 1 := ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub
      ((hasDerivAt_id (1 : ℝ)).rpow_const (p := 2 * p) (Or.inl one_ne_zero))).congr_deriv
        (by simp)
    have hs₁ := (hasDerivAt_iff_tendsto_slope_left_right.mp hd₁).2.congr fun r ↦ by
      rw [slope_def_field, show g₁ 1 = 0 by dsimp [g₁]; simp [add_comm], sub_zero]
    have hs₂ := (hasDerivAt_iff_tendsto_slope_left_right.mp hd₂).2.congr fun r ↦ by
      rw [slope_def_field, show g₂ 1 = 0 by simp [g₂], sub_zero]
    refine ((show (-2 * p / q) * (2 * q * (1 - α ^ 2) * W ^ (q - 1) / (-2 * p)) = K₀ by
        dsimp [K₀]; field_simp [hp_neg.ne, hq_pos.ne']) ▸
      tendsto_const_nhds.mul (hs₁.div hs₂ (by linarith))).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun r (hr : 1 < r) ↦ by
        have hden : 1 - r ^ (2 * p) ≠ 0 :=
          sub_ne_zero.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith)).ne'
        dsimp [g₁, g₂]; field_simp [(sub_pos.mpr hr).ne', hden])
  have ht_Aq : Tendsto (fun r : ℝ ↦ (r ^ 2 + α ^ 2) ^ q) (𝓝[>] 1) (𝓝 (W ^ q)) := by
    simpa [W] using (((continuousAt_id.pow 2).add continuousAt_const).rpow continuousAt_const
      (Or.inl (by positivity : (1 : ℝ) ^ 2 + α ^ 2 ≠ 0))).tendsto.mono_left nhdsWithin_le_nhds
  have ht_Bq : Tendsto (fun r : ℝ ↦ (1 + α ^ 2 * r ^ 2) ^ q) (𝓝[>] 1) (𝓝 (W ^ q)) := by
    simpa [W] using ((continuousAt_const.add
      (continuousAt_const.mul (continuousAt_id.pow 2))).rpow continuousAt_const
      (Or.inl (by positivity : (1 : ℝ) + α ^ 2 * 1 ^ 2 ≠ 0))).tendsto.mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ_lim, hδ_lim, hb_lim⟩ := Metric.continuousAt_iff.mp
    (continuousAt_const.div Real.continuous_sqrt.continuousAt (Real.sqrt_pos.mpr hA_pos).ne' :
      ContinuousAt (fun t : ℝ ↦ Real.pi / Real.sqrt t) A) ε hε
  set η := min (A / 2) (δ_lim / 2); have hη_pos := lt_min (half_pos hA_pos) (half_pos hδ_lim)
  obtain ⟨δ_Φ, hδ_Φ, hb_Φ⟩ := Metric.continuousAt_iff.mp hΦ_cont (2 * η) (by linarith)
  filter_upwards [self_mem_nhdsWithin,
    Metric.tendsto_nhds.mp (tendsto_id.mono_left nhdsWithin_le_nhds) δ_Φ hδ_Φ,
    Metric.tendsto_nhds.mp ht_K δ_Φ hδ_Φ, Metric.tendsto_nhds.mp ht_Aq δ_Φ hδ_Φ,
    Metric.tendsto_nhds.mp ht_Bq δ_Φ hδ_Φ] with r (hr : 1 < r) hd_r hd_K hd_Aq hd_Bq
  dsimp only [id_eq] at hd_r
  set Kr := (-2 * p / q) * (((r ^ 2 + α ^ 2) ^ q - (1 + α ^ 2 * r ^ 2) ^ q) / (1 - r ^ (2 * p)))
  set U : ℝ → ℝ := fun s ↦ (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * (r ^ 2 + α ^ 2) ^ q +
    (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) * (1 + α ^ 2 * r ^ 2) ^ q
  set f' : ℝ → ℝ := fun s ↦
    Kr * s ^ (2 * p - 1) * (U s) ^ (1 / q - 1) - 2 * s + 2 * α ^ 2 * r ^ 2 * s ^ (-3 : ℝ)
  have hden_pos : 0 < 1 - r ^ (2 * p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith))
  have hU_bounds : ∀ s ∈ Icc 1 r, (1 + α ^ 2 * r ^ 2) ^ q ≤ U s ∧ U s ≤ (r ^ 2 + α ^ 2) ^ q := by
    intro s hs; set w₁ := (1 - s ^ (2 * p)) / (1 - r ^ (2 * p))
    set w₂ := (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p))
    have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr
      (Real.rpow_le_one_of_one_le_of_nonpos hs.1 (by linarith))) hden_pos.le
    have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.mpr
      (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hs.1) hs.2 (by linarith))) hden_pos.le
    have hsum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hden_pos.ne']; ring
    have hle_q := Real.rpow_le_rpow (by positivity) (show 1 + α ^ 2 * r ^ 2 ≤ r ^ 2 + α ^ 2 by
      nlinarith [mul_nonneg (by nlinarith : 0 ≤ r ^ 2 - 1) (by nlinarith : 0 ≤ 1 - α ^ 2)])
      hq_pos.le
    exact ⟨by calc _ = (w₁ + w₂) * (1 + α ^ 2 * r ^ 2) ^ q := by rw [hsum, one_mul]
        _ ≤ U s := by nlinarith,
      by calc U s ≤ (w₁ + w₂) * (r ^ 2 + α ^ 2) ^ q := by nlinarith
        _ = _ := by rw [hsum, one_mul]⟩
  have hd_U_at : ∀ s > 0, HasDerivAt U (q * Kr * s ^ (2 * p - 1)) s := fun s hs_pos ↦ by
    have hd_s2p : HasDerivAt (fun t : ℝ ↦ t ^ (2 * p)) (2 * p * s ^ (2 * p - 1)) s := by
      simpa [mul_comm] using (hasDerivAt_id' s).rpow_const (p := 2 * p) (Or.inl hs_pos.ne')
    refine (((((hasDerivAt_const s (1 : ℝ)).sub hd_s2p).div_const (1 - r ^ (2 * p))).mul_const
      ((r ^ 2 + α ^ 2) ^ q)).add (((hd_s2p.sub_const (r ^ (2 * p))).div_const
      (1 - r ^ (2 * p))).mul_const ((1 + α ^ 2 * r ^ 2) ^ q))).congr_deriv ?_
    dsimp [Kr]; field_simp [hq_pos.ne', hden_pos.ne']; ring
  have hf_hd : ∀ s ∈ Icc 1 r, HasDerivAt (fun t ↦ radicandFPQ p q t α r) (f' s) s := fun s hs ↦ by
    have hs_pos := zero_lt_one.trans_le hs.1
    have hU_pos := (Real.rpow_pos_of_pos (by positivity) q).trans_le (hU_bounds s hs).1
    rw [show (fun t ↦ radicandFPQ p q t α r) = fun t ↦ (U t) ^ (1 / q) - t ^ 2 -
      α ^ 2 * r ^ 2 * t ^ (-2 : ℝ) from funext fun _ ↦ radicandFPQ_def _ _ _ _ _]
    exact ((((hd_U_at s hs_pos).rpow_const (p := 1 / q) (Or.inl hU_pos.ne')).sub
      (hasDerivAt_pow 2 s)).sub ((((hasDerivAt_id' s).rpow_const (p := (-2 : ℝ))
      (Or.inl hs_pos.ne')).const_mul (α ^ 2 * r ^ 2)).congr_deriv
      (by rw [show (-2 : ℝ) - 1 = -3 by norm_num]))).congr_deriv
      (by dsimp [f']; field_simp [hq_pos.ne']; ring)
  have hf''_hd : ∀ s ∈ Ioo 1 r, HasDerivAt f' (Φ (Kr, r, s, U s)) s := fun s hs ↦ by
    have hs_pos := zero_lt_one.trans hs.1
    have hU_pos := (Real.rpow_pos_of_pos (by positivity) q).trans_le
      (hU_bounds s (Ioo_subset_Icc_self hs)).1
    refine (((((hasDerivAt_id' s).rpow_const (p := 2 * p - 1) (Or.inl hs_pos.ne')).congr_deriv
          (by rw [show 2 * p - 1 - 1 = 2 * p - 2 by ring])).const_mul Kr |>.mul
        (((hd_U_at s hs_pos).rpow_const (p := 1 / q - 1) (Or.inl hU_pos.ne')).congr_deriv
          (by rw [show 1 / q - 1 - 1 = 1 / q - 2 by ring]))).sub
      ((hasDerivAt_id' s).const_mul 2)).add ((((hasDerivAt_id' s).rpow_const (p := (-3 : ℝ))
        (Or.inl hs_pos.ne')).const_mul (2 * α ^ 2 * r ^ 2)).congr_deriv
        (by rw [show (-3 : ℝ) - 1 = -4 by norm_num])) |>.congr_deriv ?_
    have hs_pow : s ^ (2 * p - 1) * s ^ (2 * p - 1) = s ^ (4 * p - 2) := by
      rw [← Real.rpow_add hs_pos]; congr 1; ring
    have hq_fac : (1 / q - 1) * q = 1 - q := by field_simp [hq_pos.ne']
    dsimp [Φ]; simp only [one_mul, mul_one]
    calc _ = Kr * (2 * p - 1) * s ^ (2 * p - 2) * U s ^ (1 / q - 1) +
            ((1 / q - 1) * q) * Kr ^ 2 * (s ^ (2 * p - 1) * s ^ (2 * p - 1)) *
            U s ^ (1 / q - 2) - 2 - 6 * α ^ 2 * r ^ 2 * s ^ (-4 : ℝ) := by ring
      _ = _ := by rw [hq_fac, hs_pow]
  have hΦ_bd : ∀ s ∈ Ioo 1 r, -2 * (A + η) ≤ Φ (Kr, r, s, U s) ∧
      Φ (Kr, r, s, U s) ≤ -2 * (A - η) := fun s hs ↦ by
    have hd_s : dist s 1 < δ_Φ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr)] at hd_r; linarith [hs.2]
    have hd_U : dist (U s) (W ^ q) < δ_Φ := by
      obtain ⟨hU_lo, hU_hi⟩ := hU_bounds s (Ioo_subset_Icc_self hs)
      rw [Real.dist_eq, abs_lt] at hd_Aq hd_Bq ⊢; exact ⟨by linarith, by linarith⟩
    have hbd := hb_Φ (x := (Kr, r, s, U s)) (max_lt hd_K (max_lt hd_r (max_lt hd_s hd_U)))
    rw [hΦ_val, Real.dist_eq, abs_lt] at hbd; exact ⟨by linarith, by linarith⟩
  obtain ⟨hlo, hhi⟩ := integral_inv_sqrt_sandwich_local hr
    (by linarith [min_le_left (A / 2) (δ_lim / 2)]) (by linarith)
    (fun s hs ↦ (hf_hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hf_hd s (Ioo_subset_Icc_self hs)) hf''_hd
    (radicandFPQ_at_endpoints hp_neg hq_pos hr).1 (radicandFPQ_at_endpoints hp_neg hq_pos hr).2
    (fun s hs ↦ (hΦ_bd s hs).1) (fun s hs ↦ (hΦ_bd s hs).2)
    (fun s hs ↦ radicandFPQ_pos hp hq hα0.le hα1.le hr hs)
    (intervalIntegrable_inv_sqrt_radicandFPQ hp hq hα0.le hα1.le hr)
  rw [← periodThetaPQBrace_def] at hlo hhi
  have hη_lt := lt_of_le_of_lt (min_le_right (A / 2) (δ_lim / 2)) (half_lt_self hδ_lim)
  have hb1 := hb_lim (x := A - η)
    (by rw [Real.dist_eq, show A - η - A = -η by ring, abs_neg, abs_of_pos hη_pos]; exact hη_lt)
  have hb2 := hb_lim (x := A + η)
    (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]; exact hη_lt)
  change |Real.pi / Real.sqrt (A - η) - Real.pi / Real.sqrt A| < ε at hb1
  change |Real.pi / Real.sqrt (A + η) - Real.pi / Real.sqrt A| < ε at hb2
  rw [abs_lt] at hb1 hb2; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hb2.1], by linarith [hb1.2]⟩

/-- Limit $\lim_{r \to 1^+} \Theta_p\{\alpha, r\} =
\pi / \sqrt{(2 - 2p) + (2 + 2p)\alpha^2}$ for $p \le -1$ and $0 < \alpha < 1$. -/
theorem tendsto_periodThetaPBrace_r_nhdsGT_one {p α : ℝ}
    (hp : p ≤ -1) (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (periodThetaPBrace p α) (𝓝[>] 1)
      (𝓝 (Real.pi / Real.sqrt ((2 - 2 * p) + (2 + 2 * p) * α ^ 2))) := by
  have h := tendsto_periodThetaPQBrace_r_nhdsGT_one hp le_rfl hα0 hα1
  rw [show 2 * (1 : ℝ) - 2 = 0 by norm_num, zero_mul, zero_div, add_zero] at h
  exact h.congr fun r ↦ periodThetaPQBrace_one p α r

private lemma rescaledRadFPQ_eq_scaled {p q α r y : ℝ}
    (hp : p < 0) (hq : 0 < q) (hr : 1 < r) (hy0 : 0 < y) (hy1 : y < 1) :
    let s := 1 + (r - 1) * y
    rescaledRadFPQ p q α r y = (r / (r - 1)) ^ 2 *
        ((1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * (1 + α ^ 2 / r ^ 2) ^ q +
          (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) * (1 / r ^ 2 + α ^ 2) ^ q) ^ (1 / q) -
        (s / (r - 1)) ^ 2 - α ^ 2 * (r / (r - 1)) ^ 2 * s ^ (-2 : ℝ) := by
  set s := 1 + (r - 1) * y; have hr_pos := zero_lt_one.trans hr
  have hs_pos : 0 < s := by dsimp [s]; nlinarith
  have hden_pos : 0 < 1 - r ^ (2 * p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith))
  have hfac : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (a * r ^ 2 + b) ^ q = r ^ (2 * q) * (a + b / r ^ 2) ^ q := fun a b ha hb ↦ by
    rw [show a * r ^ 2 + b = r ^ 2 * (a + b / r ^ 2) by field_simp [hr_pos.ne'],
      Real.mul_rpow (sq_nonneg r) (by positivity), ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr_pos.le, Nat.cast_ofNat]
  have hf1 := hfac 1 (α ^ 2) zero_le_one (sq_nonneg α)
  have hf2 := hfac (α ^ 2) 1 (sq_nonneg α) zero_le_one
  rw [one_mul] at hf1; rw [add_comm (α ^ 2 * r ^ 2) 1, add_comm (α ^ 2) (1 / r ^ 2)] at hf2
  have h2q1 : (r ^ (2 * q)) ^ (1 / q) = r ^ 2 := by
    rw [← Real.rpow_mul hr_pos.le, show 2 * q * (1 / q) = ((2 : ℕ) : ℝ) by
      push_cast; field_simp [hq.ne'], Real.rpow_natCast]
  have hU_nn : 0 ≤ (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * (1 + α ^ 2 / r ^ 2) ^ q +
      (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) * (1 / r ^ 2 + α ^ 2) ^ q :=
    add_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr
      (Real.rpow_le_one_of_one_le_of_nonpos (by dsimp [s]; nlinarith) (by linarith)))
      hden_pos.le) (by positivity)) (mul_nonneg (div_nonneg (sub_nonneg.mpr
        (Real.rpow_le_rpow_of_nonpos hs_pos (by dsimp [s]; nlinarith) (by linarith)))
        hden_pos.le) (by positivity))
  rw [rescaledRadFPQ_def, radicandFPQ_def, hf1, hf2]
  rw [show (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * (r ^ (2 * q) * (1 + α ^ 2 / r ^ 2) ^ q) +
      (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) * (r ^ (2 * q) * (1 / r ^ 2 + α ^ 2) ^ q) =
      r ^ (2 * q) * ((1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * (1 + α ^ 2 / r ^ 2) ^ q +
        (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) * (1 / r ^ 2 + α ^ 2) ^ q) by ring,
    Real.mul_rpow (Real.rpow_pos_of_pos hr_pos _).le hU_nn, h2q1]
  simp only [div_pow, sub_div, s]; ring

/-- Dominated-convergence limit $\lim \Theta_{p, q}\{\alpha(x), r(x)\} = \pi / 2$ along any
countably generated filter on which $\alpha(x) \in [0, 1]$ eventually and $r(x) \to +\infty$, for
$p \le -1$ and $1 \le q$. -/
theorem tendsto_periodThetaPQBrace_of_tendsto_atTop {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {p q : ℝ} (hp : p ≤ -1) (hq : 1 ≤ q) {αf rf : ι → ℝ}
    (hα_bd : ∀ᶠ x in l, 0 ≤ αf x ∧ αf x ≤ 1) (hr_top : Tendsto rf l atTop) :
    Tendsto (fun x ↦ periodThetaPQBrace p q (αf x) (rf x)) l (𝓝 (Real.pi / 2)) := by
  have hp_neg : p < 0 := by linarith
  have hq_pos := zero_lt_one.trans_le hq
  have hint_lim : ∫ y in (0 : ℝ)..1, (Real.sqrt (1 - y ^ 2))⁻¹ = Real.pi / 2 := by
    have hdrv : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt Real.arcsin ((Real.sqrt (1 - y ^ 2))⁻¹) y :=
      fun y hy ↦ by simpa [one_div] using Real.hasDerivAt_arcsin (by linarith [hy.1]) hy.2.ne
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      Real.continuous_arcsin.continuousOn hdrv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (intervalIntegral.integrableOn_deriv_of_nonneg Real.continuous_arcsin.continuousOn hdrv
          fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))),
      Real.arcsin_one, Real.arcsin_zero, sub_zero]
  have hev_dom : ∀ᶠ x in l, 0 ≤ αf x ∧ αf x ≤ 1 ∧ 1 < rf x :=
    (hα_bd.and (hr_top.eventually (Ioi_mem_atTop 1))).mono fun _ ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩
  refine (tendsto_congr' (hev_dom.mono fun x ⟨hα0, hα1, hr⟩ ↦
    periodThetaPQBrace_eq_rescaled hp hq hα0 hα1 hr)).mpr ?_
  rw [← hint_lim]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun y ↦ (Real.sqrt (2 * y * (1 - y)))⁻¹)
    (Filter.Eventually.of_forall fun x ↦ by
      simp only [rescaledRadFPQ_def, radicandFPQ_def]
      exact (by measurability : Measurable _).aestronglyMeasurable.restrict)
    (hev_dom.mono fun x ⟨hα0, hα1, hr⟩ ↦ rescaledRadFPQ_ae_bound hp hq hα0 hα1 hr)
    intervalIntegrable_inv_sqrt_two_y_one_sub_y ?_
  filter_upwards [ae_ne_vol 1] with y hy1 hy
  rw [uIoc_of_le zero_le_one] at hy; have hy_oo : y ∈ Ioo 0 1 := ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
  have hr_pos_ev : ∀ᶠ x in l, 1 < rf x := hr_top.eventually (Ioi_mem_atTop 1)
  have ht_inv : Tendsto (fun x ↦ (rf x - 1)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hr_top.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  have ht_r1 : Tendsto (fun x ↦ rf x / (rf x - 1)) l (𝓝 1) := by
    simpa using (tendsto_const_nhds.add ht_inv).congr' (hr_pos_ev.mono fun x hr ↦ by
      field_simp [(sub_pos.mpr hr).ne']; ring)
  have ht_s : Tendsto (fun x ↦ 1 + (rf x - 1) * y) l atTop :=
    (tendsto_atTop_add_const_left l 1 ((hr_top.atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_mul_const hy_oo.1)).congr fun _ ↦ by ring
  have ht_2p : ∀ {u : ι → ℝ}, Tendsto u l atTop → Tendsto (fun x ↦ u x ^ (2 * p)) l (𝓝 0) :=
    fun hu ↦ ((tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * p))).comp hu).congr fun _ ↦ by
      simp only [Function.comp_apply, neg_neg]
  obtain ⟨ht_w1, ht_w2⟩ := tendsto_div_sub_ratios (ht_2p ht_s) (ht_2p hr_top)
  have ht_mul_bd : ∀ {u v : ι → ℝ} (C : ℝ), Tendsto u l (𝓝 0) →
      (∀ᶠ x in l, ‖v x‖ ≤ C) → Tendsto (fun x ↦ u x * v x) l (𝓝 0) :=
    fun C hu hv ↦ squeeze_zero_norm'
      (hv.mono fun x hx ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _))
      ((hu.norm.mul_const C).trans_eq (by rw [norm_zero, zero_mul]))
  have ht_αinv : Tendsto (fun x ↦ αf x ^ 2 / (rf x) ^ 2) l (𝓝 0) :=
    squeeze_zero_norm' (hev_dom.mono fun x ⟨hα0, hα1, _⟩ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _)) (by nlinarith))
      ((((tendsto_rpow_neg_atTop zero_lt_two).comp hr_top).congr fun _ ↦ by simp).congr'
        (hr_pos_ev.mono fun x hr ↦ rpow_neg_two_eq (zero_lt_one.trans hr)))
  have ht_t1 : Tendsto (fun x ↦ (1 + αf x ^ 2 / (rf x) ^ 2) ^ q) l (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add ht_αinv).rpow
      (tendsto_const_nhds (x := q)) (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))
    rwa [add_zero, Real.one_rpow] at h
  have ht_Uq : Tendsto (fun x ↦
      ((1 - (1 + (rf x - 1) * y) ^ (2 * p)) / (1 - (rf x) ^ (2 * p)) *
          (1 + αf x ^ 2 / (rf x) ^ 2) ^ q +
        ((1 + (rf x - 1) * y) ^ (2 * p) - (rf x) ^ (2 * p)) / (1 - (rf x) ^ (2 * p)) *
          (1 / (rf x) ^ 2 + αf x ^ 2) ^ q) ^ (1 / q)) l (𝓝 1) := by
    have hbd : ∀ᶠ x in l, ‖(1 / (rf x) ^ 2 + αf x ^ 2) ^ q‖ ≤ (2 : ℝ) ^ q :=
      hev_dom.mono fun x ⟨hα0, hα1, _⟩ ↦ by
        have : 1 / (rf x) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (sq_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        exact Real.rpow_le_rpow (by positivity) (by nlinarith) hq_pos.le
    have hsum := (ht_w1.mul ht_t1).add (ht_mul_bd (2 ^ q) ht_w2 hbd)
    rw [mul_one, add_zero] at hsum
    simpa using hsum.rpow (tendsto_const_nhds (x := 1 / q)) (Or.inl one_ne_zero)
  have ht_sy : Tendsto (fun x ↦ (1 + (rf x - 1) * y) / (rf x - 1)) l (𝓝 y) := by
    simpa using (ht_inv.add tendsto_const_nhds).congr'
      (hr_pos_ev.mono fun x hr ↦ by field_simp [(sub_pos.mpr hr).ne'])
  have ht_rem : Tendsto (fun x ↦ αf x ^ 2 * (rf x / (rf x - 1)) ^ 2 *
      (1 + (rf x - 1) * y) ^ (-2 : ℝ)) l (𝓝 0) := by
    refine (ht_mul_bd 4 ((tendsto_rpow_neg_atTop zero_lt_two).comp ht_s |>.congr fun _ ↦ by
      simp) ?_).congr fun _ ↦ mul_comm _ _
    filter_upwards [hev_dom, ht_r1.eventually
      (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))] with
      x ⟨hα0, hα1, _⟩ hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    nlinarith [hx.1, hx.2, show αf x ^ 2 ≤ 1 by nlinarith]
  have hlim_rad : Tendsto (fun x ↦ rescaledRadFPQ p q (αf x) (rf x) y) l (𝓝 (1 - y ^ 2)) := by
    have h := (((ht_r1.pow 2).mul ht_Uq).sub (ht_sy.pow 2)).sub ht_rem
    rw [one_pow, one_mul, sub_zero] at h
    exact h.congr' (hr_pos_ev.mono fun x hr ↦
      (rescaledRadFPQ_eq_scaled hp_neg hq_pos hr hy_oo.1 hy_oo.2).symm)
  exact (hlim_rad.sqrt).inv₀ (Real.sqrt_pos.mpr (by nlinarith [hy_oo.1, hy_oo.2])).ne'

/-- Limit $\lim_{r \to +\infty} \Theta_{p, q}\{\alpha, r\} = \pi / 2$ for $p \le -1$,
$1 \le q$, and $0 < \alpha < 1$. -/
theorem tendsto_periodThetaPQBrace_r_atTop {p q α : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (periodThetaPQBrace p q α) atTop (𝓝 (Real.pi / 2)) :=
  tendsto_periodThetaPQBrace_of_tendsto_atTop hp hq
    (Filter.Eventually.of_forall fun _ ↦ ⟨hα0.le, hα1.le⟩) tendsto_id

/-- Limit $\lim_{r \to +\infty} \Theta_p\{\alpha, r\} = \pi / 2$ for $p \le -1$ and
$0 < \alpha < 1$. -/
theorem tendsto_periodThetaPBrace_r_atTop {p α : ℝ}
    (hp : p ≤ -1) (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (periodThetaPBrace p α) atTop (𝓝 (Real.pi / 2)) :=
  (tendsto_periodThetaPQBrace_r_atTop hp le_rfl hα0 hα1).congr fun r ↦
    periodThetaPQBrace_one p α r

end Papers.arxiv_2405_04301
