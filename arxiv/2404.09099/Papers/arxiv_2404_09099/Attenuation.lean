module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuo Aoki, Vincent Giovangigli, François
   Golse, Shingo Kosuge, "The Physisorbate-Layer Problem Arising in Kinetic Theory of
   Gas-Surface Interaction", arXiv:2404.09099v1, https://arxiv.org/abs/2404.09099v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09099.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrability and Attenuation Factor Properties

This module establishes the integrability of the characteristic transport weight `μ(s, ε)` up to
the classical turning points `ζ_a(ε)`, `ζ_b(ε)` and at infinity, together with all algebraic,
monotonicity, differential, and limiting properties of the attenuation factors `θ(a, b; ε)` and
`θ(a, ∞; ε)` (eqs. (33a)–(33b), (35)), and the explicit lower bound (47):
`θ(ζ_a(ε), ∞; ε) ≥ exp(-K / √ε)` for `ε > 0`.

## Main declarations

- `continuousAt_μ`: interior continuity of `μ(·, ε)`.
- `integrableOn_μ_Ioo_left`, `integrableOn_μ_Ioi`, `integrableOn_μ_Ioo`: integrability of `μ`.
- `θ_mul_θ`, `θ_swap`, `θ_lt_one`, `θ_gt_one_of_neg`: semigroup and monotonicity laws (33a)–(33b).
- `θ_mul_θInf`, `θInf_lt_one`, `tendsto_θInf_atTop`: infinite-endpoint properties.
- `hasDerivAt_θ_left`, `hasDerivAt_θ_right`: derivatives (35).
- `integral_θ_right_mul_μ`, `integral_θ_left_mul_μ`, `integral_Ioi_θ_right_mul_μ`: FTC identities.
- `θInf_ζa_ge_exp`: explicit lower bound `θ(ζ_a(ε), ∞; ε) ≥ exp(-K / √ε)` (eq. (47)).
-/

public section

namespace Papers.arxiv_2404_09099

open MeasureTheory Set Filter Topology Real

/-! ### Continuity and integrability of `μ(·, ε)` -/

/-- Continuity of `μ(·, ε)` at any interior point `s` with `s > 0` and `W(s) < ε`. -/
lemma continuousAt_μ (P : Potential) (R : RelaxationTime) {s ε : ℝ}
    (hs : 0 < s) (hW : P.W s < ε) :
    ContinuousAt (fun t => μ P R t ε) s := by
  have hfun : (fun t => μ P R t ε) = fun t => (R.τ t * Real.sqrt (2 * (ε - P.W t)))⁻¹ :=
    funext fun t => μ_def P R t ε
  rw [hfun]
  have hden_ne : R.τ s * Real.sqrt (2 * (ε - P.W s)) ≠ 0 :=
    (mul_pos (R.τ_pos hs.le) (Real.sqrt_pos.mpr (by linarith))).ne'
  have h1 : ContinuousAt (fun t => R.τ t * Real.sqrt (2 * (ε - P.W t))) s :=
    (R.continuousAt_τ hs).mul
      (((continuousAt_const.sub (P.continuousAt_W hs)).const_mul 2).sqrt)
  exact h1.inv₀ hden_ne

private lemma μ_le_chord_bound (P : Potential) (R : RelaxationTime) {ε s : ℝ}
    (hε : P.WMin < ε) (hs : s ∈ Ioo (P.ζa ε) P.ζMin) :
    μ P R s ε ≤ ((R.τ 0)⁻¹ * Real.sqrt ((P.ζMin - P.ζa ε) / (2 * (ε - P.WMin)))) *
      (s - P.ζa ε) ^ (-(1 / 2 : ℝ)) := by
  have hlt : P.ζa ε < P.ζMin := P.ζa_lt_ζMin hε
  have hden : 0 < P.ζMin - P.ζa ε := sub_pos.mpr hlt
  have hnum : 0 < ε - P.WMin := sub_pos.mpr hε
  have hs_pos : 0 < s := lt_trans (P.ζa_pos hε.le) hs.1
  have hsub_pos : 0 < s - P.ζa ε := sub_pos.mpr hs.1
  rw [μ_def]
  have hchord := P.sub_W_ge_chord hε hs.1.le hs.2.le
  have hlhs_pos : 0 < 2 * (((ε - P.WMin) / (P.ζMin - P.ζa ε)) * (s - P.ζa ε)) := by positivity
  have hsqrt_le : Real.sqrt (2 * (((ε - P.WMin) / (P.ζMin - P.ζa ε)) * (s - P.ζa ε))) ≤
      Real.sqrt (2 * (ε - P.W s)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hmul_le : R.τ 0 * Real.sqrt (2 * (((ε - P.WMin) / (P.ζMin - P.ζa ε)) * (s - P.ζa ε))) ≤
      R.τ s * Real.sqrt (2 * (ε - P.W s)) :=
    mul_le_mul (R.τ_ge_zero hs_pos.le) hsqrt_le (Real.sqrt_nonneg _) (R.τ_pos hs_pos.le).le
  have hinv_le : (R.τ s * Real.sqrt (2 * (ε - P.W s)))⁻¹ ≤
      (R.τ 0 * Real.sqrt (2 * (((ε - P.WMin) / (P.ζMin - P.ζa ε)) * (s - P.ζa ε))))⁻¹ :=
    inv_anti₀ (mul_pos R.τ_zero_pos (Real.sqrt_pos.mpr hlhs_pos)) hmul_le
  refine hinv_le.trans_eq ?_
  have hrew : 2 * (((ε - P.WMin) / (P.ζMin - P.ζa ε)) * (s - P.ζa ε)) =
      (2 * (ε - P.WMin) / (P.ζMin - P.ζa ε)) * (s - P.ζa ε) := by ring
  rw [hrew, Real.sqrt_mul (by positivity), mul_inv, mul_inv, mul_assoc]
  congr 1
  rw [Real.sqrt_div (by positivity), inv_div, ← Real.sqrt_div (by positivity)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hsub_pos.le]

/-- For `ε > W_min`, `μ(·, ε)` is integrable on `(ζ_a(ε), ζ_min)` via the downward-convexity
chord estimate `ε - W(t) ≥ ((ε - W_min)/(ζ_min - ζ_a(ε))) (t - ζ_a(ε))` (Section 3.4.2). -/
lemma integrableOn_μ_Ioo_left (P : Potential) (R : RelaxationTime) {ε : ℝ}
    (hε : P.WMin < ε) :
    IntegrableOn (fun s => μ P R s ε) (Ioo (P.ζa ε) P.ζMin) := by
  have hlt : P.ζa ε < P.ζMin := P.ζa_lt_ζMin hε
  set C : ℝ := (R.τ 0)⁻¹ * Real.sqrt ((P.ζMin - P.ζa ε) / (2 * (ε - P.WMin)))
  have hint_rpow : IntegrableOn (fun s : ℝ => (s - P.ζa ε) ^ (-(1 / 2 : ℝ)))
      (Ioo (P.ζa ε) P.ζMin) := by
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0
        (P.ζMin - P.ζa ε) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : IntervalIntegrable (fun s : ℝ => (s - P.ζa ε) ^ (-(1 / 2 : ℝ))) volume
        (P.ζa ε) P.ζMin := by
      simpa using h1.comp_sub_right (P.ζa ε)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp h2
  have hdom : IntegrableOn (fun s => C * (s - P.ζa ε) ^ (-(1 / 2 : ℝ)))
      (Ioo (P.ζa ε) P.ζMin) := hint_rpow.const_mul C
  have hcont : ContinuousOn (fun s => μ P R s ε) (Ioo (P.ζa ε) P.ζMin) := fun s hs => by
    have hs_pos : 0 < s := lt_trans (P.ζa_pos hε.le) hs.1
    have hWs : P.W s < ε := by
      have := P.strictAntiOn_left (P.ζa_mem hε.le) ⟨hs_pos, hs.2.le⟩ hs.1
      rwa [P.W_ζa hε.le] at this
    exact (continuousAt_μ P R hs_pos hWs).continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs_pos : 0 < s := lt_trans (P.ζa_pos hε.le) hs.1
  rw [Real.norm_of_nonneg (μ_nonneg P R hs_pos.le)]
  exact μ_le_chord_bound P R hε hs

/-- Quantitative upper bound on the left part `I = ∫_{ζ_a(ε)}^{ζ_min} μ(s, ε) ds`
from Section 3.4.2:
`∫_{ζ_a(ε)}^{ζ_min} μ(s, ε) ds ≤ 2 (ζ_min - ζ_a(ε)) / (τ(0) √(2(ε - W_min)))`. -/
lemma integral_μ_left_le (P : Potential) (R : RelaxationTime) {ε : ℝ} (hε : P.WMin < ε) :
    ∫ s in Ioo (P.ζa ε) P.ζMin, μ P R s ε ≤
      2 * (P.ζMin - P.ζa ε) / (R.τ 0 * Real.sqrt (2 * (ε - P.WMin))) := by
  have hlt : P.ζa ε < P.ζMin := P.ζa_lt_ζMin hε
  have hden : 0 < P.ζMin - P.ζa ε := sub_pos.mpr hlt
  have hnum : 0 < ε - P.WMin := sub_pos.mpr hε
  set C : ℝ := (R.τ 0)⁻¹ * Real.sqrt ((P.ζMin - P.ζa ε) / (2 * (ε - P.WMin)))
  have hdom : IntegrableOn (fun s => C * (s - P.ζa ε) ^ (-(1 / 2 : ℝ)))
      (Ioo (P.ζa ε) P.ζMin) := by
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0
        (P.ζMin - P.ζa ε) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : IntervalIntegrable (fun s : ℝ => (s - P.ζa ε) ^ (-(1 / 2 : ℝ))) volume
        (P.ζa ε) P.ζMin := by
      simpa using h1.comp_sub_right (P.ζa ε)
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp h2).const_mul C
  have hle : ∫ s in Ioo (P.ζa ε) P.ζMin, μ P R s ε ≤
      ∫ s in Ioo (P.ζa ε) P.ζMin, C * (s - P.ζa ε) ^ (-(1 / 2 : ℝ)) :=
    setIntegral_mono_on (integrableOn_μ_Ioo_left P R hε) hdom measurableSet_Ioo fun s hs =>
      μ_le_chord_bound P R hε hs
  refine hle.trans_eq ?_
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hlt.le,
    intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (P.ζa ε),
    sub_self, integral_rpow (Or.inl (by norm_num))]
  have hpow : (-(1 / 2 : ℝ) + 1) = 1 / 2 := by norm_num
  rw [hpow, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
  simp only [C]
  rw [Real.sqrt_div hden.le]
  have hsq : Real.sqrt (P.ζMin - P.ζa ε) * Real.sqrt (P.ζMin - P.ζa ε) = P.ζMin - P.ζa ε :=
    Real.mul_self_sqrt hden.le
  have hτ0 : R.τ 0 ≠ 0 := R.τ_zero_pos.ne'
  have hsq2 : Real.sqrt (2 * (ε - P.WMin)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hτ0, hsq2]
  nlinarith [hsq]

/-- For `W_min < ε < 0`, `μ(·, ε)` is integrable on `(ζ_min, ζ_b(ε))` using `W' > 0` on
`(ζ_min, ζ_b(ε)]` and the mean value theorem. -/
lemma integrableOn_μ_Ioo_right (P : Potential) (R : RelaxationTime) {ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) :
    IntegrableOn (fun s => μ P R s ε) (Ioo P.ζMin (P.ζb ε)) := by
  have hlt : P.ζMin < P.ζb ε := P.ζMin_lt_ζb hε_lo hε_hi
  let m : ℝ := (P.ζMin + P.ζb ε) / 2
  have hm1 : P.ζMin < m := by dsimp [m]; linarith
  have hm2 : m < P.ζb ε := by dsimp [m]; linarith
  have hsplit : Ioo P.ζMin (P.ζb ε) = Ioc P.ζMin m ∪ Ioo m (P.ζb ε) := by
    ext s; constructor
    · rintro ⟨h1, h2⟩
      rcases le_or_gt s m with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, lt_of_le_of_lt h2 hm2⟩
      · exact ⟨lt_trans hm1 h1, h2⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hcont : ContinuousOn (fun s => μ P R s ε) (Icc P.ζMin m) := fun s hs => by
      have hs_pos : 0 < s := lt_of_lt_of_le P.ζMin_pos hs.1
      have hWs : P.W s < ε := by
        have := P.strictMonoOn_right hs.1 (P.ζb_mem hε_lo.le hε_hi) (lt_of_le_of_lt hs.2 hm2)
        rwa [P.W_ζb hε_lo.le hε_hi] at this
      exact (continuousAt_μ P R hs_pos hWs).continuousWithinAt
    exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · have hcont_d : ContinuousOn (deriv P.W) (Icc m (P.ζb ε)) :=
      P.continuousOn_deriv_W.mono (fun s hs => lt_trans P.ζMin_pos (lt_of_lt_of_le hm1 hs.1))
    obtain ⟨s₀, hs₀_mem, hs₀_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hm2.le) hcont_d
    set c : ℝ := deriv P.W s₀
    have hc_pos : 0 < c := P.deriv_W_pos_right s₀ (lt_of_lt_of_le hm1 hs₀_mem.1)
    set C : ℝ := (R.τ 0 * Real.sqrt (2 * c))⁻¹
    have hint_rpow : IntegrableOn (fun s : ℝ => (P.ζb ε - s) ^ (-(1 / 2 : ℝ)))
        (Ioo m (P.ζb ε)) := by
      have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 (P.ζb ε - m) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h2 : IntervalIntegrable (fun s : ℝ => (P.ζb ε - s) ^ (-(1 / 2 : ℝ))) volume
          m (P.ζb ε) := by
        have hcomp := h1.comp_sub_left (P.ζb ε)
        simpa [sub_self] using hcomp.symm
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hm2.le).mp h2
    have hdom : IntegrableOn (fun s => C * (P.ζb ε - s) ^ (-(1 / 2 : ℝ))) (Ioo m (P.ζb ε)) :=
      hint_rpow.const_mul C
    have hcont_μ : ContinuousOn (fun s => μ P R s ε) (Ioo m (P.ζb ε)) := fun s hs => by
      have hs_pos : 0 < s := lt_trans P.ζMin_pos (lt_trans hm1 hs.1)
      have hWs : P.W s < ε := by
        have := P.strictMonoOn_right (le_of_lt (lt_trans hm1 hs.1)) (P.ζb_mem hε_lo.le hε_hi) hs.2
        rwa [P.W_ζb hε_lo.le hε_hi] at this
      exact (continuousAt_μ P R hs_pos hWs).continuousWithinAt
    refine hdom.mono' (hcont_μ.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_pos : 0 < s := lt_trans P.ζMin_pos (lt_trans hm1 hs.1)
    rw [Real.norm_of_nonneg (μ_nonneg P R hs_pos.le), μ_def]
    have hmvt : ∃ ξ ∈ Ioo s (P.ζb ε), deriv P.W ξ = (P.W (P.ζb ε) - P.W s) / (P.ζb ε - s) :=
      exists_deriv_eq_slope P.W hs.2
        (P.continuousOn_W.mono (fun t ht => lt_of_lt_of_le hs_pos ht.1))
        (P.differentiableOn_W.mono (fun t ht => lt_trans hs_pos ht.1))
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hmvt
    have hc_le : c ≤ deriv P.W ξ := hs₀_min ⟨le_of_lt (lt_trans hs.1 hξ_mem.1), hξ_mem.2.le⟩
    have hsub_pos : 0 < P.ζb ε - s := sub_pos.mpr hs.2
    have hgap : c * (P.ζb ε - s) ≤ ε - P.W s := by
      have h1 := (le_div_iff₀ hsub_pos).mp (hξ_eq ▸ hc_le)
      have hW := P.W_ζb hε_lo.le hε_hi
      linarith
    have hsqrt_le : Real.sqrt (2 * (c * (P.ζb ε - s))) ≤ Real.sqrt (2 * (ε - P.W s)) :=
      Real.sqrt_le_sqrt (by linarith)
    have hmul_le : R.τ 0 * Real.sqrt (2 * (c * (P.ζb ε - s))) ≤
        R.τ s * Real.sqrt (2 * (ε - P.W s)) :=
      mul_le_mul (R.τ_ge_zero hs_pos.le) hsqrt_le (Real.sqrt_nonneg _) (R.τ_pos hs_pos.le).le
    have hinv_le : (R.τ s * Real.sqrt (2 * (ε - P.W s)))⁻¹ ≤
        (R.τ 0 * Real.sqrt (2 * (c * (P.ζb ε - s))))⁻¹ :=
      inv_anti₀ (mul_pos R.τ_zero_pos (Real.sqrt_pos.mpr (by positivity))) hmul_le
    refine hinv_le.trans_eq ?_
    have hrew : 2 * (c * (P.ζb ε - s)) = (2 * c) * (P.ζb ε - s) := by ring
    rw [hrew, Real.sqrt_mul (by positivity), ← mul_assoc, mul_inv]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hsub_pos.le]

/-- For `W_min < ε < 0`, `μ(·, ε)` is integrable on `(ζ_a(ε), ζ_b(ε))`. -/
lemma integrableOn_μ_Ioo (P : Potential) (R : RelaxationTime) {ε : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0) :
    IntegrableOn (fun s => μ P R s ε) (Ioo (P.ζa ε) (P.ζb ε)) := by
  have h1 : P.ζa ε < P.ζMin := P.ζa_lt_ζMin hε_lo
  have h2 : P.ζMin < P.ζb ε := P.ζMin_lt_ζb hε_lo hε_hi
  have hsplit : Ioo (P.ζa ε) (P.ζb ε) = Ioc (P.ζa ε) P.ζMin ∪ Ioo P.ζMin (P.ζb ε) := by
    ext s; constructor
    · rintro ⟨ha, hb⟩
      rcases le_or_gt s P.ζMin with h | h
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr ⟨h, hb⟩
    · rintro (⟨ha, h⟩ | ⟨h, hb⟩)
      · exact ⟨ha, lt_of_le_of_lt h h2⟩
      · exact ⟨lt_trans h1 h, hb⟩
  rw [hsplit]
  exact ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr (integrableOn_μ_Ioo_left P R hε_lo)).union
    (integrableOn_μ_Ioo_right P R hε_lo hε_hi)

/-- For `ε > 0`, `μ(·, ε)` is integrable on `(ζ_min, ∞)` with bound `≤ ℓ / √(2ε)`
(term `J` in Section 3.4.2). -/
lemma integrableOn_μ_Ioi_ζMin (P : Potential) (R : RelaxationTime) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun s => μ P R s ε) (Ioi P.ζMin) := by
  have hdom : IntegrableOn (fun s => (Real.sqrt (2 * ε))⁻¹ * (R.τ s)⁻¹) (Ioi P.ζMin) :=
    (R.integrableOn_inv.mono_set (Ioi_subset_Ioi P.ζMin_pos.le)).const_mul _
  have hcont : ContinuousOn (fun s => μ P R s ε) (Ioi P.ζMin) := fun s hs => by
    have hs_pos : 0 < s := lt_trans P.ζMin_pos hs
    have hWs : P.W s < ε := lt_trans (P.W_neg_of_ge_ζMin hs.le) hε
    exact (continuousAt_μ P R hs_pos hWs).continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs_pos : 0 < s := lt_trans P.ζMin_pos hs
  rw [Real.norm_of_nonneg (μ_nonneg P R hs_pos.le), μ_def]
  have hWs : P.W s < 0 := P.W_neg_of_ge_ζMin hs.le
  have hsqrt_le : Real.sqrt (2 * ε) ≤ Real.sqrt (2 * (ε - P.W s)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hmul : R.τ s * Real.sqrt (2 * ε) ≤ R.τ s * Real.sqrt (2 * (ε - P.W s)) :=
    mul_le_mul_of_nonneg_left hsqrt_le (R.τ_pos hs_pos.le).le
  have hinv := inv_anti₀ (mul_pos (R.τ_pos hs_pos.le) (Real.sqrt_pos.mpr (by positivity))) hmul
  simpa [mul_inv, mul_comm] using hinv

/-- For `ε > 0`, `μ(·, ε)` is integrable on `(ζ_a(ε), ∞)`. -/
lemma integrableOn_μ_Ioi (P : Potential) (R : RelaxationTime) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun s => μ P R s ε) (Ioi (P.ζa ε)) := by
  have hε_lo : P.WMin < ε := lt_trans P.WMin_neg' hε
  have h1 : P.ζa ε < P.ζMin := P.ζa_lt_ζMin hε_lo
  have hsplit : Ioi (P.ζa ε) = Ioc (P.ζa ε) P.ζMin ∪ Ioi P.ζMin :=
    (Ioc_union_Ioi_eq_Ioi h1.le).symm
  rw [hsplit]
  exact ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr (integrableOn_μ_Ioo_left P R hε_lo)).union
    (integrableOn_μ_Ioi_ζMin P R hε)

/-- Interval integrability of `μ(·, ε)` for `ε > 0` on any `[a, b]` with `ζ_a(ε) ≤ a` and
`ζ_a(ε) ≤ b`. -/
lemma intervalIntegrable_μ_of_pos (P : Potential) (R : RelaxationTime) {ε a b : ℝ}
    (hε : 0 < ε) (ha : P.ζa ε ≤ a) (hb : P.ζa ε ≤ b) :
    IntervalIntegrable (fun s => μ P R s ε) volume a b := by
  have hint := integrableOn_μ_Ioi P R hε
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (hint.mono_set (fun s hs => lt_of_le_of_lt ha hs.1))
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hba).mpr
      (hint.mono_set (fun s hs => lt_of_le_of_lt hb hs.1))).symm

/-- Interval integrability of `μ(·, ε)` for `W_min < ε < 0` on any `[a, b]` inside
`[ζ_a(ε), ζ_b(ε)]`. -/
lemma intervalIntegrable_μ_of_neg (P : Potential) (R : RelaxationTime) {ε a b : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0)
    (ha : a ∈ Icc (P.ζa ε) (P.ζb ε)) (hb : b ∈ Icc (P.ζa ε) (P.ζb ε)) :
    IntervalIntegrable (fun s => μ P R s ε) volume a b := by
  have hint := integrableOn_μ_Ioo P R hε_lo hε_hi
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (hint.mono_set (fun s hs => ⟨lt_of_le_of_lt ha.1 hs.1, lt_of_lt_of_le hs.2 hb.2⟩))
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hba).mpr
      (hint.mono_set (fun s hs => ⟨lt_of_le_of_lt hb.1 hs.1, lt_of_lt_of_le hs.2 ha.2⟩))).symm

/-! ### Properties of `θ` and `θInf` (eqs. (33a)–(33b), (35)) -/

/-- Inversion law `θ(b, a; ε) = θ(a, b; ε)⁻¹` (eq. (33a)). -/
lemma θ_swap (P : Potential) (R : RelaxationTime) (a b ε : ℝ) :
    θ P R b a ε = (θ P R a b ε)⁻¹ := by
  rw [θ_def, θ_def, intervalIntegral.integral_symm, neg_neg, Real.exp_neg, inv_inv]

/-- Semigroup law `θ(a, b; ε) * θ(b, c; ε) = θ(a, c; ε)` (eq. (33a)). -/
lemma θ_mul_θ (P : Potential) (R : RelaxationTime) {a b c ε : ℝ}
    (hab : IntervalIntegrable (fun s => μ P R s ε) volume a b)
    (hbc : IntervalIntegrable (fun s => μ P R s ε) volume b c) :
    θ P R a b ε * θ P R b c ε = θ P R a c ε := by
  rw [θ_def, θ_def, θ_def, ← Real.exp_add]
  congr 1
  have h := intervalIntegral.integral_add_adjacent_intervals hab hbc
  linarith

/-- Semigroup law at infinity: `θ(a, b; ε) * θ(b, ∞; ε) = θ(a, ∞; ε)` for `ε > 0`,
`ζ_a(ε) ≤ a`, `ζ_a(ε) ≤ b`. -/
lemma θ_mul_θInf (P : Potential) (R : RelaxationTime) {ε a b : ℝ}
    (hε : 0 < ε) (ha : P.ζa ε ≤ a) (hb : P.ζa ε ≤ b) :
    θ P R a b ε * θInf P R b ε = θInf P R a ε := by
  rw [θ_def, θInf_def, θInf_def, ← Real.exp_add]
  congr 1
  have hIoi_a : IntegrableOn (fun s => μ P R s ε) (Ioi a) :=
    (integrableOn_μ_Ioi P R hε).mono_set (Ioi_subset_Ioi ha)
  have hIoi_b : IntegrableOn (fun s => μ P R s ε) (Ioi b) :=
    (integrableOn_μ_Ioi P R hε).mono_set (Ioi_subset_Ioi hb)
  rcases le_total a b with hab | hba
  · have hsplit : Ioi a = Ioc a b ∪ Ioi b := (Ioc_union_Ioi_eq_Ioi hab).symm
    have hdisj : Disjoint (Ioc a b) (Ioi b) :=
      Set.disjoint_left.mpr (fun _ hx hy => not_lt.mpr hx.2 hy)
    have hadd : ∫ s in Ioi a, μ P R s ε =
        (∫ s in Ioc a b, μ P R s ε) + ∫ s in Ioi b, μ P R s ε := by
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
        (hIoi_a.mono_set Ioc_subset_Ioi_self) hIoi_b]
    rw [intervalIntegral.integral_of_le hab]
    linarith
  · have hsplit : Ioi b = Ioc b a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi hba).symm
    have hdisj : Disjoint (Ioc b a) (Ioi a) :=
      Set.disjoint_left.mpr (fun _ hx hy => not_lt.mpr hx.2 hy)
    have hadd : ∫ s in Ioi b, μ P R s ε =
        (∫ s in Ioc b a, μ P R s ε) + ∫ s in Ioi a, μ P R s ε := by
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
        (hIoi_b.mono_set Ioc_subset_Ioi_self) hIoi_a]
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hba]
    linarith

/-- Strict monotonicity `a < b → θ(a, b; ε) < 1` on the valid characteristic domain (eq. (33b)). -/
lemma θ_lt_one (P : Potential) (R : RelaxationTime) {a b ε : ℝ} (hab : a < b)
    (hpos : ∀ s ∈ Ioo a b, 0 < μ P R s ε)
    (hint : IntervalIntegrable (fun s => μ P R s ε) volume a b) :
    θ P R a b ε < 1 := by
  rw [θ_def, Real.exp_lt_one_iff, neg_lt_zero, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo]
  have hint_oo : IntegrableOn (fun s => μ P R s ε) (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hint
  refine setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => (hpos s hs).le) hint_oo |>.mpr ?_
  have hsub : Ioo a b ⊆ Function.support (fun s => μ P R s ε) ∩ Ioo a b :=
    fun s hs => ⟨(hpos s hs).ne', hs⟩
  exact lt_of_lt_of_le (by simp [hab]) (measure_mono hsub)

lemma θ_lt_one_of_pos (P : Potential) (R : RelaxationTime) {ε a b : ℝ}
    (hε : 0 < ε) (ha : P.ζa ε ≤ a) (hab : a < b) :
    θ P R a b ε < 1 := by
  refine θ_lt_one P R hab (fun s hs => ?_)
    (intervalIntegrable_μ_of_pos P R hε ha (le_trans ha hab.le))
  have hs_gt : P.ζa ε < s := lt_of_le_of_lt ha hs.1
  have hs_pos : 0 < s := lt_trans (P.ζa_pos (lt_trans P.WMin_neg' hε).le) hs_gt
  exact μ_pos P R hs_pos.le ((P.W_lt_iff_ζa_lt hs_pos hε.le).mpr hs_gt)

lemma θ_lt_one_of_neg (P : Potential) (R : RelaxationTime) {ε a b : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0)
    (ha : P.ζa ε ≤ a) (hb : b ≤ P.ζb ε) (hab : a < b) :
    θ P R a b ε < 1 := by
  refine θ_lt_one P R hab (fun s hs => ?_)
    (intervalIntegrable_μ_of_neg P R hε_lo hε_hi ⟨ha, le_trans hab.le hb⟩
      ⟨le_trans ha hab.le, hb⟩)
  have hs1 : P.ζa ε < s := lt_of_le_of_lt ha hs.1
  have hs2 : s < P.ζb ε := lt_of_lt_of_le hs.2 hb
  have hs_pos : 0 < s := lt_trans (P.ζa_pos hε_lo.le) hs1
  exact μ_pos P R hs_pos.le ((P.W_lt_iff_mem_Ioo hs_pos hε_lo hε_hi).mpr ⟨hs1, hs2⟩)

lemma θ_le_one_of_le (P : Potential) (R : RelaxationTime) {a b ε : ℝ} (hab : a ≤ b)
    (ha : 0 ≤ a) : θ P R a b ε ≤ 1 := by
  rw [θ_def, Real.exp_le_one_iff, neg_nonpos, intervalIntegral.integral_of_le hab]
  exact setIntegral_nonneg measurableSet_Ioc fun s hs => μ_nonneg P R (le_trans ha hs.1.le)

lemma θ_gt_one_of_neg (P : Potential) (R : RelaxationTime) {ε a b : ℝ}
    (hε_lo : P.WMin < ε) (hε_hi : ε < 0)
    (ha : P.ζa ε ≤ a) (hb : b ≤ P.ζb ε) (hab : a < b) :
    1 < θ P R b a ε := by
  rw [θ_swap]
  exact (one_lt_inv₀ (θ_pos P R a b ε)).mpr (θ_lt_one_of_neg P R hε_lo hε_hi ha hb hab)

/-- Strict bound `0 < θ(a, ∞; ε) < 1` for `ε > 0` and `ζ_a(ε) ≤ a`. -/
lemma θInf_lt_one (P : Potential) (R : RelaxationTime) {ε a : ℝ}
    (hε : 0 < ε) (ha : P.ζa ε ≤ a) :
    θInf P R a ε < 1 := by
  rw [θInf_def, Real.exp_lt_one_iff, neg_lt_zero]
  have hint : IntegrableOn (fun s => μ P R s ε) (Ioi a) :=
    (integrableOn_μ_Ioi P R hε).mono_set (Ioi_subset_Ioi ha)
  have hpos : ∀ s ∈ Ioi a, 0 < μ P R s ε := fun s hs => by
    have hs_gt : P.ζa ε < s := lt_of_le_of_lt ha hs
    have hs_pos : 0 < s := lt_trans (P.ζa_pos (lt_trans P.WMin_neg' hε).le) hs_gt
    exact μ_pos P R hs_pos.le ((P.W_lt_iff_ζa_lt hs_pos hε.le).mpr hs_gt)
  refine setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => (hpos s hs).le) hint |>.mpr ?_
  have hsub : Ioi a ⊆ Function.support (fun s => μ P R s ε) ∩ Ioi a :=
    fun s hs => ⟨(hpos s hs).ne', hs⟩
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- Limit `θ(a, ∞; ε) → 1` as `a → +∞` for `ε > 0`. -/
lemma tendsto_θInf_atTop (P : Potential) (R : RelaxationTime) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun a => θInf P R a ε) atTop (𝓝 1) := by
  have hint : IntegrableOn (fun s => μ P R s ε) (Ioi (P.ζa ε)) := integrableOn_μ_Ioi P R hε
  have hζa_pos : 0 < P.ζa ε := P.ζa_pos (lt_trans P.WMin_neg' hε).le
  have htend_int : Tendsto (fun a => ∫ s in Ioi a, μ P R s ε) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_antitone (μ := volume) (f := fun s => μ P R s ε)
      (s := fun n : ℕ => Ioi (P.ζa ε + (n : ℝ)))
      (fun n => measurableSet_Ioi)
      (fun m n hmn => Ioi_subset_Ioi (by gcongr))
      ⟨0, by simpa using hint⟩
    have hempty : ⋂ n : ℕ, Ioi (P.ζa ε + (n : ℝ)) = ∅ := by
      ext x; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
      obtain ⟨n, hn⟩ := exists_nat_gt (x - P.ζa ε)
      exact ⟨n, by linarith⟩
    rw [hempty, setIntegral_empty] at h
    rw [Metric.tendsto_atTop] at h ⊢
    intro δ hδ
    obtain ⟨N, hN⟩ := h δ hδ
    refine ⟨P.ζa ε + N, fun a ha => ?_⟩
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hnonneg : 0 ≤ ∫ s in Ioi a, μ P R s ε :=
      setIntegral_nonneg measurableSet_Ioi fun s hs =>
        μ_nonneg P R (by linarith [mem_Ioi.mp hs])
    have hle : ∫ s in Ioi a, μ P R s ε ≤ ∫ s in Ioi (P.ζa ε + (N : ℝ)), μ P R s ε :=
      setIntegral_mono_set
        (hint.mono_set (Ioi_subset_Ioi (by linarith)))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
          μ_nonneg P R (by linarith [mem_Ioi.mp hs]))
        (Ioi_subset_Ioi ha).eventuallySubset
    have hN_lt := hN N le_rfl
    rw [Real.dist_eq, sub_zero] at hN_lt ⊢
    rw [abs_of_nonneg hnonneg]
    exact lt_of_le_of_lt hle (lt_of_le_of_lt (le_abs_self _) hN_lt)
  have hexp : Tendsto (fun a => Real.exp (-(∫ s in Ioi a, μ P R s ε))) atTop (𝓝 (Real.exp (-0))) :=
    (Real.continuous_exp.tendsto (-0)).comp htend_int.neg
  simpa [θInf_def] using hexp

/-- Limit `θ(a, b; ε) → θ(a, ∞; ε)` as `b → +∞` for `ε > 0` and `ζ_a(ε) ≤ a`. -/
lemma tendsto_θ_atTop (P : Potential) (R : RelaxationTime) {ε a : ℝ}
    (hε : 0 < ε) (ha : P.ζa ε ≤ a) :
    Tendsto (fun b => θ P R a b ε) atTop (𝓝 (θInf P R a ε)) := by
  have hev : ∀ᶠ b in atTop, θ P R a b ε = θInf P R a ε * (θInf P R b ε)⁻¹ := by
    filter_upwards [eventually_ge_atTop (P.ζa ε)] with b hb
    have hmul := θ_mul_θInf P R hε ha hb
    rw [← hmul, mul_inv_cancel_right₀ (θInf_pos P R b ε).ne']
  refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  have h1 : Tendsto (fun b => θInf P R a ε * (θInf P R b ε)⁻¹) atTop
      (𝓝 (θInf P R a ε * 1⁻¹)) :=
    tendsto_const_nhds.mul ((tendsto_θInf_atTop P R hε).inv₀ one_ne_zero)
  simpa using h1

/-! ### Derivatives and continuity of `θ` (eq. (35)) -/

private lemma stronglyMeasurableAtFilter_μ (P : Potential) (R : RelaxationTime) {x ε : ℝ}
    (hx : 0 < x) (hWx : P.W x < ε) :
    StronglyMeasurableAtFilter (fun s => μ P R s ε) (𝓝 x) volume := by
  have h1 : ∀ᶠ t in 𝓝 x, 0 < t := Ioi_mem_nhds hx
  have h2 : ∀ᶠ t in 𝓝 x, P.W t < ε := (P.continuousAt_W hx).eventually (Iio_mem_nhds hWx)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  have hcont : ContinuousOn (fun s => μ P R s ε) (Metric.ball x δ) := fun t ht =>
    (continuousAt_μ P R (hball ht).1 (hball ht).2).continuousWithinAt
  exact hcont.stronglyMeasurableAtFilter Metric.isOpen_ball x (Metric.mem_ball_self hδ)

/-- Right derivative `∂_b θ(a, b; ε) = -θ(a, b; ε) μ(b, ε)` (eq. (35)). -/
lemma hasDerivAt_θ_right (P : Potential) (R : RelaxationTime) {a b ε : ℝ}
    (hb : 0 < b) (hWb : P.W b < ε)
    (hint : IntervalIntegrable (fun s => μ P R s ε) volume a b) :
    HasDerivAt (fun x => θ P R a x ε) (-(θ P R a b ε * μ P R b ε)) b := by
  have hfun : (fun x => θ P R a x ε) = fun x => Real.exp (-(∫ s in a..x, μ P R s ε)) :=
    funext fun x => θ_def P R a x ε
  rw [hfun]
  have hd_int : HasDerivAt (fun x => ∫ s in a..x, μ P R s ε) (μ P R b ε) b :=
    intervalIntegral.integral_hasDerivAt_right hint
      (stronglyMeasurableAtFilter_μ P R hb hWb) (continuousAt_μ P R hb hWb)
  have hd := (hd_int.fun_neg).exp
  simpa [θ_def, mul_neg, neg_mul] using hd

/-- Left derivative `∂_a θ(a, b; ε) = θ(a, b; ε) μ(a, ε)` (eq. (35)). -/
lemma hasDerivAt_θ_left (P : Potential) (R : RelaxationTime) {a b ε : ℝ}
    (ha : 0 < a) (hWa : P.W a < ε)
    (hint : IntervalIntegrable (fun s => μ P R s ε) volume a b) :
    HasDerivAt (fun x => θ P R x b ε) (θ P R a b ε * μ P R a ε) a := by
  have hfun : (fun x => θ P R x b ε) = fun x => Real.exp (-(∫ s in x..b, μ P R s ε)) :=
    funext fun x => θ_def P R x b ε
  rw [hfun]
  have hd_int : HasDerivAt (fun x => ∫ s in x..b, μ P R s ε) (-μ P R a ε) a :=
    intervalIntegral.integral_hasDerivAt_left hint
      (stronglyMeasurableAtFilter_μ P R ha hWa) (continuousAt_μ P R ha hWa)
  have hd := (hd_int.fun_neg).exp
  simpa [θ_def, neg_neg] using hd

/-- Continuity of `θ(a, ·; ε)` on `[a, b]` when `μ(·, ε)` is integrable on `[a, b]`. -/
lemma continuousOn_θ_right (P : Potential) (R : RelaxationTime) {a b ε : ℝ}
    (h1 : IntervalIntegrable (fun s => μ P R s ε) volume a b) :
    ContinuousOn (fun x => θ P R a x ε) (uIcc a b) := by
  have hfun : (fun x => θ P R a x ε) = fun x => Real.exp (-(∫ s in a..x, μ P R s ε)) :=
    funext fun x => θ_def P R a x ε
  rw [hfun]
  have hint_uIcc : IntegrableOn (fun s => μ P R s ε) (uIcc a b) volume := by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le h).mp h1
    · rw [uIcc_of_ge h]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le h).mp h1.symm
  have hc : ContinuousOn (fun x => ∫ s in a..x, μ P R s ε) (uIcc a b) :=
    intervalIntegral.continuousOn_primitive_interval hint_uIcc
  exact Real.continuous_exp.comp_continuousOn hc.neg

/-- Continuity of `θ(·, b; ε)` on `[a, b]` when `μ(·, ε)` is integrable on `[a, b]`. -/
lemma continuousOn_θ_left (P : Potential) (R : RelaxationTime) {a b ε : ℝ}
    (h1 : IntervalIntegrable (fun s => μ P R s ε) volume a b) :
    ContinuousOn (fun x => θ P R x b ε) (uIcc a b) := by
  have hrew : (fun x => θ P R x b ε) = fun x => (θ P R b x ε)⁻¹ := by
    ext x; exact θ_swap P R b x ε
  rw [hrew, uIcc_comm]
  exact (continuousOn_θ_right P R h1.symm).inv₀ fun x _ => (θ_pos P R b x ε).ne'

/-! ### Explicit FTC identities for `θ` (used in Sections 3.3 and 3.4) -/

/-- Fundamental theorem of calculus for `θ(a, ·; ε) μ(·, ε)` on `(a, b)`:
`∫_a^b θ(a, s; ε) μ(s, ε) ds = 1 - θ(a, b; ε)`. -/
lemma integral_θ_right_mul_μ (P : Potential) (R : RelaxationTime) {a b ε : ℝ} (hab : a ≤ b)
    (hpos : ∀ s ∈ Ioo a b, 0 < s ∧ P.W s < ε)
    (hint : IntervalIntegrable (fun s => μ P R s ε) volume a b) :
    ∫ s in Ioo a b, θ P R a s ε * μ P R s ε = 1 - θ P R a b ε := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hcont : ContinuousOn (fun x => -(θ P R a x ε)) (Icc a b) := by
    have := (continuousOn_θ_right P R hint).neg
    rwa [uIcc_of_le hlt.le] at this
  have hderiv : ∀ x ∈ Ioo a b,
      HasDerivAt (fun t => -(θ P R a t ε)) (θ P R a x ε * μ P R x ε) x := by
    intro x hx
    have hax : IntervalIntegrable (fun s => μ P R s ε) volume a x :=
      hint.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hlt.le]; exact ⟨hx.1.le, hx.2.le⟩))
    simpa using (hasDerivAt_θ_right P R (hpos x hx).1 (hpos x hx).2 hax).fun_neg
  have hint_prod : IntegrableOn (fun s => θ P R a s ε * μ P R s ε) (Ioo a b) := by
    have hint_oo : IntegrableOn (fun s => μ P R s ε) (Ioo a b) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp hint
    have hcont_θ : ContinuousOn (fun s => θ P R a s ε) (Ioo a b) := by
      have := continuousOn_θ_right P R hint
      rw [uIcc_of_le hlt.le] at this
      exact this.mono Ioo_subset_Icc_self
    have hcont_prod : ContinuousOn (fun s => θ P R a s ε * μ P R s ε) (Ioo a b) :=
      hcont_θ.mul (fun s hs => (continuousAt_μ P R (hpos s hs).1 (hpos s hs).2).continuousWithinAt)
    refine hint_oo.mono' (hcont_prod.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hμ_nn : 0 ≤ μ P R s ε := μ_nonneg P R (hpos s hs).1.le
    have hθ_le : θ P R a s ε ≤ 1 := by
      have ha_nn : 0 ≤ a := by
        by_contra hneg
        push Not at hneg
        have hb_pos : 0 < b := lt_trans (hpos s hs).1 hs.2
        have hmid : a < min 0 b := lt_min hneg (lt_trans hneg hb_pos)
        have hmem : (a + min 0 b) / 2 ∈ Ioo a b :=
          ⟨by linarith, lt_of_lt_of_le (by linarith) (min_le_right 0 b)⟩
        linarith [(hpos _ hmem).1, min_le_left (0 : ℝ) b]
      exact θ_le_one_of_le P R hs.1.le ha_nn
    rw [Real.norm_of_nonneg (mul_nonneg (θ_pos P R a s ε).le hμ_nn)]
    exact mul_le_of_le_one_left hμ_nn hθ_le
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hcont hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr hint_prod)
  rw [hftc, θ_self]
  ring

/-- Fundamental theorem of calculus for `θ(·, b; ε) μ(·, ε)` on `(a, b)`:
`∫_a^b θ(s, b; ε) μ(s, ε) ds = 1 - θ(a, b; ε)`. -/
lemma integral_θ_left_mul_μ (P : Potential) (R : RelaxationTime) {a b ε : ℝ} (hab : a ≤ b)
    (hpos : ∀ s ∈ Ioo a b, 0 < s ∧ P.W s < ε)
    (hint : IntervalIntegrable (fun s => μ P R s ε) volume a b) :
    ∫ s in Ioo a b, θ P R s b ε * μ P R s ε = 1 - θ P R a b ε := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hcont : ContinuousOn (fun x => θ P R x b ε) (Icc a b) := by
    have := continuousOn_θ_left P R hint
    rwa [uIcc_of_le hlt.le] at this
  have hderiv : ∀ x ∈ Ioo a b,
      HasDerivAt (fun t => θ P R t b ε) (θ P R x b ε * μ P R x ε) x := by
    intro x hx
    have hxb : IntervalIntegrable (fun s => μ P R s ε) volume x b :=
      hint.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hlt.le]; exact ⟨hx.1.le, hx.2.le⟩))
    exact hasDerivAt_θ_left P R (hpos x hx).1 (hpos x hx).2 hxb
  have hint_prod : IntegrableOn (fun s => θ P R s b ε * μ P R s ε) (Ioo a b) := by
    have hint_oo : IntegrableOn (fun s => μ P R s ε) (Ioo a b) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp hint
    have hcont_prod : ContinuousOn (fun s => θ P R s b ε * μ P R s ε) (Ioo a b) :=
      (hcont.mono Ioo_subset_Icc_self).mul
        (fun s hs => (continuousAt_μ P R (hpos s hs).1 (hpos s hs).2).continuousWithinAt)
    refine hint_oo.mono' (hcont_prod.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hμ_nn : 0 ≤ μ P R s ε := μ_nonneg P R (hpos s hs).1.le
    have hθ_le : θ P R s b ε ≤ 1 := θ_le_one_of_le P R hs.2.le (hpos s hs).1.le
    rw [Real.norm_of_nonneg (mul_nonneg (θ_pos P R s b ε).le hμ_nn)]
    exact mul_le_of_le_one_left hμ_nn hθ_le
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hcont hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr hint_prod)
  rw [hftc, θ_self]

/-- Improper FTC identity on `(a, ∞)` for `ε > 0`, `ζ_a(ε) ≤ a`:
`∫_a^∞ θ(a, s; ε) μ(s, ε) ds = 1 - θ(a, ∞; ε)`. -/
lemma integral_Ioi_θ_right_mul_μ (P : Potential) (R : RelaxationTime) {ε a : ℝ}
    (hε : 0 < ε) (ha : P.ζa ε ≤ a) :
    ∫ s in Ioi a, θ P R a s ε * μ P R s ε = 1 - θInf P R a ε := by
  have hint_μ : IntegrableOn (fun s => μ P R s ε) (Ioi a) :=
    (integrableOn_μ_Ioi P R hε).mono_set (Ioi_subset_Ioi ha)
  have hpos_s : ∀ s ∈ Ioi a, 0 < s ∧ P.W s < ε := fun s hs => by
    have hs_gt : P.ζa ε < s := lt_of_le_of_lt ha hs
    have hs_pos : 0 < s := lt_trans (P.ζa_pos (lt_trans P.WMin_neg' hε).le) hs_gt
    exact ⟨hs_pos, (P.W_lt_iff_ζa_lt hs_pos hε.le).mpr hs_gt⟩
  have hint_prod : IntegrableOn (fun s => θ P R a s ε * μ P R s ε) (Ioi a) := by
    have hcont : ContinuousOn (fun s => θ P R a s ε * μ P R s ε) (Ioi a) := fun s hs => by
      have h1 : ContinuousAt (fun x => θ P R a x ε) s :=
        (hasDerivAt_θ_right P R (hpos_s s hs).1 (hpos_s s hs).2
          (intervalIntegrable_μ_of_pos P R hε ha (le_trans ha hs.le))).continuousAt
      exact (h1.mul (continuousAt_μ P R (hpos_s s hs).1 (hpos_s s hs).2)).continuousWithinAt
    refine hint_μ.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have ha_nn : 0 ≤ a := le_trans (P.ζa_pos (lt_trans P.WMin_neg' hε).le).le ha
    have hμ_nn : 0 ≤ μ P R s ε := μ_nonneg P R (hpos_s s hs).1.le
    rw [Real.norm_of_nonneg (mul_nonneg (θ_pos P R a s ε).le hμ_nn)]
    exact mul_le_of_le_one_left hμ_nn (θ_le_one_of_le P R hs.le ha_nn)
  have hcont_a : ContinuousWithinAt (fun x => -(θ P R a x ε)) (Ici a) a := by
    have h1 := (continuousOn_θ_right P R
      (intervalIntegrable_μ_of_pos P R hε ha (by linarith : P.ζa ε ≤ a + 1))).neg
    rw [uIcc_of_le (by linarith : a ≤ a + 1)] at h1
    have hmem : Icc a (a + 1) ∈ 𝓝[≥] a := Icc_mem_nhdsGE (by linarith)
    exact (h1 a ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin hmem
  have hderiv : ∀ x ∈ Ioi a,
      HasDerivAt (fun t => -(θ P R a t ε)) (θ P R a x ε * μ P R x ε) x := fun x hx => by
    simpa using (hasDerivAt_θ_right P R (hpos_s x hx).1 (hpos_s x hx).2
      (intervalIntegrable_μ_of_pos P R hε ha (le_trans ha hx.le))).fun_neg
  have htend : Tendsto (fun x => -(θ P R a x ε)) atTop (𝓝 (-(θInf P R a ε))) :=
    (tendsto_θ_atTop P R hε ha).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont_a hderiv hint_prod htend
  rw [hftc, θ_self]
  ring

/-! ### Explicit lower bound on `θ(ζ_a(ε), ∞; ε)` (eq. (47)) -/

/-- Upper bound `∫_{ζ_a(ε)}^∞ μ(s, ε) ds ≤ K / √ε` for `ε > 0` (Section 3.4.2). -/
lemma integral_μ_Ioi_ζa_le (P : Potential) (R : RelaxationTime) {ε : ℝ} (hε : 0 < ε) :
    ∫ s in Ioi (P.ζa ε), μ P R s ε ≤ Kconst P R / Real.sqrt ε := by
  have hε_lo : P.WMin < ε := lt_trans P.WMin_neg' hε
  have hlt : P.ζa ε < P.ζMin := P.ζa_lt_ζMin hε_lo
  have hsplit : Ioi (P.ζa ε) = Ioc (P.ζa ε) P.ζMin ∪ Ioi P.ζMin :=
    (Ioc_union_Ioi_eq_Ioi hlt.le).symm
  have hI_int : IntegrableOn (fun s => μ P R s ε) (Ioc (P.ζa ε) P.ζMin) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr (integrableOn_μ_Ioo_left P R hε_lo)
  have hJ_int := integrableOn_μ_Ioi_ζMin P R hε
  have hdisj : Disjoint (Ioc (P.ζa ε) P.ζMin) (Ioi P.ζMin) :=
    Set.disjoint_left.mpr (fun _ hx hy => not_lt.mpr hx.2 hy)
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hI_int hJ_int,
    integral_Ioc_eq_integral_Ioo]
  -- Bound `I ≤ √2 ζ_min / (τ(0) √ε)`.
  have hI_le : ∫ s in Ioo (P.ζa ε) P.ζMin, μ P R s ε ≤
      Real.sqrt 2 * P.ζMin / (R.τ 0 * Real.sqrt ε) := by
    refine (integral_μ_left_le P R hε_lo).trans ?_
    have hnum_le : P.ζMin - P.ζa ε ≤ P.ζMin := by linarith [P.ζa_pos hε_lo.le]
    have hden_ge : Real.sqrt (2 * ε) ≤ Real.sqrt (2 * (ε - P.WMin)) :=
      Real.sqrt_le_sqrt (by linarith [P.WMin_neg'])
    have hζMin_nn : 0 ≤ 2 * P.ζMin := by linarith [P.ζMin_pos]
    have h1 : 2 * (P.ζMin - P.ζa ε) / (R.τ 0 * Real.sqrt (2 * (ε - P.WMin))) ≤
        2 * P.ζMin / (R.τ 0 * Real.sqrt (2 * ε)) :=
      div_le_div₀ hζMin_nn (by linarith)
        (mul_pos R.τ_zero_pos (Real.sqrt_pos.mpr (by positivity)))
        (mul_le_mul_of_nonneg_left hden_ge R.τ_zero_pos.le)
    refine h1.trans_eq ?_
    rw [Real.sqrt_mul zero_le_two]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hτ0 : R.τ 0 ≠ 0 := R.τ_zero_pos.ne'
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsqe : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    field_simp [hτ0, hsq2, hsqe]
    nlinarith [h2]
  -- Bound `J ≤ ℓ / √(2ε)`.
  have hJ_le : ∫ s in Ioi P.ζMin, μ P R s ε ≤ R.ℓ / (Real.sqrt 2 * Real.sqrt ε) := by
    have hdom : IntegrableOn (fun s => (Real.sqrt (2 * ε))⁻¹ * (R.τ s)⁻¹) (Ioi P.ζMin) :=
      (R.integrableOn_inv.mono_set (Ioi_subset_Ioi P.ζMin_pos.le)).const_mul _
    have hmono1 : ∫ s in Ioi P.ζMin, μ P R s ε ≤
        ∫ s in Ioi P.ζMin, (Real.sqrt (2 * ε))⁻¹ * (R.τ s)⁻¹ := by
      refine setIntegral_mono_on hJ_int hdom measurableSet_Ioi fun s hs => ?_
      have hs_pos : 0 < s := lt_trans P.ζMin_pos hs
      rw [μ_def]
      have hWs : P.W s < 0 := P.W_neg_of_ge_ζMin hs.le
      have hsqrt_le : Real.sqrt (2 * ε) ≤ Real.sqrt (2 * (ε - P.W s)) :=
        Real.sqrt_le_sqrt (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le (R.τ_pos hs_pos.le).le
      have hinv := inv_anti₀ (mul_pos (R.τ_pos hs_pos.le) (Real.sqrt_pos.mpr (by positivity))) hmul
      simpa [mul_inv, mul_comm] using hinv
    have hmono2 : ∫ s in Ioi P.ζMin, (R.τ s)⁻¹ ≤ R.ℓ := by
      rw [RelaxationTime.ℓ_def]
      exact setIntegral_mono_set R.integrableOn_inv
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => (R.inv_τ_pos hs.le).le)
        (Ioi_subset_Ioi P.ζMin_pos.le).eventuallySubset
    rw [integral_const_mul] at hmono1
    refine hmono1.trans ?_
    rw [Real.sqrt_mul zero_le_two, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hmono2 (by positivity)
  calc (∫ s in Ioo (P.ζa ε) P.ζMin, μ P R s ε) + ∫ s in Ioi P.ζMin, μ P R s ε
      ≤ Real.sqrt 2 * P.ζMin / (R.τ 0 * Real.sqrt ε) + R.ℓ / (Real.sqrt 2 * Real.sqrt ε) :=
        add_le_add hI_le hJ_le
    _ = Kconst P R / Real.sqrt ε := by
        rw [Kconst_def]
        have hτ0 : R.τ 0 ≠ 0 := R.τ_zero_pos.ne'
        have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        have hsqe : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
        field_simp [hτ0, hsq2, hsqe]

/-- Explicit lower bound `θ(ζ_a(ε), ∞; ε) ≥ exp(-K / √ε)` for all `ε > 0` (eq. (47)). -/
theorem θInf_ζa_ge_exp (P : Potential) (R : RelaxationTime) {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-Kconst P R / Real.sqrt ε) ≤ θInf P R (P.ζa ε) ε := by
  rw [θInf_def, Real.exp_le_exp]
  have h := integral_μ_Ioi_ζa_le P R hε
  linarith [neg_div (Real.sqrt ε) (Kconst P R)]

end Papers.arxiv_2404_09099

end
