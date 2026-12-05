module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: La Van Thinh, Hoang The Tuan, "A
   Generalized Fractional Halanay Inequality and Its Applications", arXiv:2410.09370,
   https://arxiv.org/abs/2410.09370, DOI: https://doi.org/10.1137/24m1680945. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09370.FractionalCalculus
public import Papers.arxiv_2410_09370.MittagLefflerLemmas

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Caputo Zero-Crossing Comparison and Generalized Fractional Halanay Inequalities

Formalizes the Caputo Mittag-Leffler eigenfunction identity, the unconditional Caputo
first-zero-crossing comparison principle, the single-delay and multi-delay generalized fractional
Halanay inequalities, and the zero-forcing boundary witness from Section 2 of La Van Thinh and
Hoang The Tuan, *A Generalized Fractional Halanay Inequality and Its Applications*
(`arXiv:2410.09370v1`), proved unconditionally in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2410_09370.hasCaputoDerivAt_mittagLefflerOne_rpow`,
  `Papers.arxiv_2410_09370.caputoDifferentiableAt_mittagLefflerOne_rpow`,
  `Papers.arxiv_2410_09370.caputoDeriv_mittagLefflerOne_rpow`: Caputo eigenfunction law
  ${}^C D_{0^+}^\alpha E_\alpha(\lambda t^\alpha) = \lambda E_\alpha(\lambda t^\alpha)$ for
  $\alpha \in (0, 1]$, $\lambda \in \mathbb{R}$, and $t \ge 0$.
- `Papers.arxiv_2410_09370.hasCaputoDerivWithinAt_Ioc_nonneg_of_first_zero`,
  `Papers.arxiv_2410_09370.derivWithin_caputoPrimitive_Ioc_nonneg_of_first_zero`,
  `Papers.arxiv_2410_09370.caputoDeriv_nonneg_of_first_zero`: unconditional Caputo
  first-zero-crossing comparison principle on $[0, T]$ for $\alpha \in (0, 1]$.
- `Papers.arxiv_2410_09370.halanay_fractional_multi_of_charFun_nonpos`,
  `Papers.arxiv_2410_09370.halanay_fractional_multi_c1`,
  `Papers.arxiv_2410_09370.halanay_fractional_multi_c2`,
  `Papers.arxiv_2410_09370.halanay_fractional_multi`: multi-delay generalized fractional Halanay
  inequalities under subsolution rates, bounded damping, and proportional damping.
- `Papers.arxiv_2410_09370.halanay_fractional_of_charFun_nonpos`,
  `Papers.arxiv_2410_09370.halanay_fractional_homog_of_charFun_nonpos`,
  `Papers.arxiv_2410_09370.halanay_fractional_c1`,
  `Papers.arxiv_2410_09370.halanay_fractional_c2`,
  `Papers.arxiv_2410_09370.halanay_fractional`: single-delay generalized fractional Halanay
  inequalities.
- `Papers.arxiv_2410_09370.coro_halanay_c_zero_w0_eq_zero`: strict-positivity witness when
  $c \equiv 0$, confirming $w_0 \ge 0$ is sharp for $w_0 = c^* / \sigma$ and
  $w_0 = c^* / ((1 - p) a_0)$.

## Source correspondence

- `Phuong-trinh-phan-thu-bao-toan-thu-tu-nghiem.tex`:
  - Section 2, Caputo eigenfunction identity (lines 177–189):
    `hasCaputoDerivAt_mittagLefflerOne_rpow`, `caputoDifferentiableAt_mittagLefflerOne_rpow`,
    `caputoDeriv_mittagLefflerOne_rpow`.
  - Section 2, `\label{compare-FDE}` (lines 194–197):
    `hasCaputoDerivWithinAt_Ioc_nonneg_of_first_zero`,
    `derivWithin_caputoPrimitive_Ioc_nonneg_of_first_zero`,
    `caputoDeriv_nonneg_of_first_zero_at`, `caputoDeriv_nonneg_of_first_zero`.
  - Section 2, `\label{Theorem-Hala}` (lines 198–313):
    `halanay_fractional_of_charFun_nonpos`, `halanay_fractional_homog_of_charFun_nonpos`,
    `halanay_fractional_c1`, `halanay_fractional_c2`, `halanay_fractional`.
  - Section 2, `\label{Coro-Hala}` (lines 339–362):
    `halanay_fractional_multi_of_charFun_nonpos`, `halanay_fractional_multi_c1`,
    `halanay_fractional_multi_c2`, `halanay_fractional_multi`, `coro_halanay_c_zero_w0_eq_zero`.

## Formalization Notes

- In `\label{Coro-Hala}` (lines 351–361 of `arXiv:2410.09370v1`), the conclusion writes $w_0 > 0$
  while explicitly defining $w_0 = c^* / \sigma$ under `(C1)` and $w_0 = c^* / ((1 - p) a_0)$ under
  `(C2)` for arbitrary nonnegative continuous $c$ on $[0, \infty)$ (matching $w_0 \ge 0$ in
  `\label{Theorem-Hala}`, line 209). When $c \equiv 0$, $c^* = 0$ forces $w_0 = 0$; this is
  witnessed on strictly positive data in `coro_halanay_c_zero_w0_eq_zero`, and the multi-delay
  theorems prove the sharp relation $0 \le w_0$ with the exact `where`-clause formulas.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2410_09370

/-! ### 1. Caputo Eigenfunction Law for One-Parameter Mittag-Leffler Functions -/

/-- Continuity of $s \mapsto E_\alpha(\lambda s^\alpha)$ on $[0, \infty)$ for $\alpha > 0$. -/
theorem continuousOn_mittagLefflerOne_rpow {α : ℝ} (hα0 : 0 < α) (lam : ℝ) :
    ContinuousOn (fun s : ℝ ↦ Real.mittagLefflerOne α (lam * s ^ α)) (Ici 0) :=
  (Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
    (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le))

/-- Caputo eigenfunction derivative `HasCaputoDerivAt` for $s \mapsto E_\alpha(\lambda s^\alpha)$
when $\alpha \in (0, 1]$, $\lambda \in \mathbb{R}$, and $t \ge 0$. -/
theorem hasCaputoDerivAt_mittagLefflerOne_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (lam : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasCaputoDerivAt α (fun s : ℝ ↦ Real.mittagLefflerOne α (lam * s ^ α))
      (lam * Real.mittagLefflerOne α (lam * t ^ α)) t := by
  rcases hα1.eq_or_lt with rfl | hαlt
  · rw [hasCaputoDerivAt_one_iff]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul lam).exp
    have heq : ∀ s : ℝ, Real.mittagLefflerOne 1 (lam * s ^ (1 : ℝ)) = Real.exp (lam * s) :=
      fun s ↦ by rw [Real.rpow_one, Real.mittagLefflerOne_one]
    exact (hd.congr_deriv (by rw [heq t])).hasDerivWithinAt.congr (fun s _ ↦ heq s) (heq t)
  · rw [hasCaputoDerivAt_iff]
    have heq : ∀ s : ℝ, caputoPrimitive α (fun u : ℝ ↦ Real.mittagLefflerOne α (lam * u ^ α)) s =
        riemannLiouvilleIntegral (1 - α) 0
          (fun u : ℝ ↦ Real.mittagLefflerOne α (lam * u ^ α) - 1) s := fun s ↦ by
      rw [caputoPrimitive_of_ne_one hαlt.ne, rlIntegral_def, Real.zero_rpow hα0.ne', mul_zero,
        Real.mittagLefflerOne_zero]
    exact (hasDerivWithinAt_riemannLiouvilleIntegral_mittagLefflerOne_sub_one hα0 hαlt lam
      ht).congr (fun s _ ↦ heq s) (heq t)

/-- Caputo differentiability of $s \mapsto E_\alpha(\lambda s^\alpha)$ at $t \ge 0$ for
$\alpha \in (0, 1]$. -/
theorem caputoDifferentiableAt_mittagLefflerOne_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    CaputoDifferentiableAt α (fun s : ℝ ↦ Real.mittagLefflerOne α (lam * s ^ α)) t :=
  (hasCaputoDerivAt_mittagLefflerOne_rpow hα0 hα1 lam ht).caputoDifferentiableAt

/-- Caputo eigenfunction identity
${}^C D_{0^+}^\alpha(s \mapsto E_\alpha(\lambda s^\alpha))(t) = \lambda E_\alpha(\lambda t^\alpha)$
for $\alpha \in (0, 1]$, $\lambda \in \mathbb{R}$, and $t \ge 0$. -/
theorem caputoDeriv_mittagLefflerOne_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (lam : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    caputoDeriv α (fun s : ℝ ↦ Real.mittagLefflerOne α (lam * s ^ α)) t =
      lam * Real.mittagLefflerOne α (lam * t ^ α) :=
  (hasCaputoDerivAt_mittagLefflerOne_rpow hα0 hα1 lam ht).caputoDeriv ht

/-! ### 2. Unconditional Caputo First-Zero-Crossing Comparison Principle -/

private lemma rpow_neg_le_rpow_neg {α a b : ℝ} (hα0 : 0 < α) (ha : 0 < a) (hab : a ≤ b) :
    b ^ (-α) ≤ a ^ (-α) := by
  rw [Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha α) (Real.rpow_le_rpow ha.le hab hα0.le)

private lemma integrableOn_rpow_mul_of_pos {a b : ℝ} (γ : ℝ) {g : ℝ → ℝ} (ha : 0 < a)
    (hg : ContinuousOn g (Icc a b)) : IntegrableOn (fun s : ℝ ↦ s ^ γ * g s) (Ioo a b) :=
  ((ContinuousOn.rpow_const (continuousOn_id' (Icc a b)) fun _ hs ↦
    Or.inl (ha.trans_le hs.1).ne').mul hg).integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma setIntegral_Ioo_split {a b c : ℝ} {g : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : IntegrableOn g (Ioo a b)) (h2 : IntegrableOn g (Ioo b c)) :
    (∫ s in Ioo a c, g s) = (∫ s in Ioo a b, g s) + ∫ s in Ioo b c, g s := by
  have hI1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr h1
  have hI2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hbc).mpr h2
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hab.trans hbc),
    ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hbc, integral_Ioc_eq_integral_Ioo]

private lemma setLIntegral_ite_lt {a b c : ℝ} (hbc : b ≤ c) (g : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioo a c, if s < b then g s else 0) = ∫⁻ s in Ioo a b, g s := by
  have hind : (fun s : ℝ ↦ if s < b then g s else 0) = (Iio b).indicator g := by
    ext s; simp [Set.indicator_apply]
  rw [hind, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    show Iio b ∩ Ioo a c = Ioo a b by
      ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_le hbc⟩⟩]

private lemma setLIntegral_ite_gt_max {a b c : ℝ} (g : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioo a c, if b < s then g s else 0) = ∫⁻ s in Ioo (max a b) c, g s := by
  have hind : (fun s : ℝ ↦ if b < s then g s else 0) = (Ioi b).indicator g := by
    ext s; simp [Set.indicator_apply]
  rw [hind, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    show Ioi b ∩ Ioo a c = Ioo (max a b) c by
      ext s; simp only [mem_inter_iff, mem_Ioi, mem_Ioo, max_lt_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, h1⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h2, h1, h3⟩⟩]

private lemma exists_sub_nonpos_of_hasDerivWithinAt_neg {h : ℝ → ℝ} {t₁ L : ℝ}
    (ht₁ : 0 < t₁) (hd : HasDerivWithinAt h L (Ioc 0 t₁) t₁) (hL : L < 0) :
    ∃ δ₀ ∈ Ioo 0 t₁, ∀ ε ∈ Ioc 0 δ₀, h t₁ - h (t₁ - ε) ≤ 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivWithinAt_iff_tendsto.mp hd) (-L / 2) (by linarith)
  let δ₀ : ℝ := min (δ / 2) (t₁ / 2)
  have hδ₀_mem : δ₀ ∈ Ioo 0 t₁ :=
    ⟨lt_min (half_pos hδ_pos) (half_pos ht₁), (min_le_right _ _).trans_lt (half_lt_self ht₁)⟩
  refine ⟨δ₀, hδ₀_mem, fun ε hε ↦ ?_⟩
  have hlt := @hδ (t₁ - ε) ⟨by linarith [hδ₀_mem.2, hε.2], by linarith [hε.1]⟩ (by
    rw [Real.dist_eq, show t₁ - ε - t₁ = -ε by ring, abs_neg, abs_of_pos hε.1]
    linarith [hε.2, min_le_left (δ / 2) (t₁ / 2)])
  rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul,
    show t₁ - ε - t₁ = -ε by ring, abs_neg, abs_of_pos hε.1,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hε.1.le) (abs_nonneg _))] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt hε.1
  rw [mul_inv_cancel_left₀ hε.1.ne'] at hmul
  nlinarith [hε.1, neg_le_abs (h (t₁ - ε) - h t₁ - -ε * L)]

private lemma integrableOn_sub_rpow_mul_continuousOn {c a b : ℝ} (γ : ℝ) {g : ℝ → ℝ}
    (hγ : -1 < γ) (hca : c ≤ a) (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun s ↦ (s - c) ^ γ * g s) (Ioo a b) := by
  have hrpow_int : IntervalIntegrable (fun u : ℝ ↦ u ^ γ) volume (a - c) (b - c) :=
    intervalIntegral.intervalIntegrable_rpow' hγ
  have hsub_int : IntegrableOn (fun s : ℝ ↦ (s - c) ^ γ) (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
      (by simpa using hrpow_int.comp_sub_right c)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hmeas : AEStronglyMeasurable (fun s ↦ (s - c) ^ γ * g s) (volume.restrict (Ioo a b)) :=
    ((ContinuousOn.rpow_const ((continuousOn_id' (Ioo a b)).sub continuousOn_const)
      fun s hs ↦ Or.inl (sub_ne_zero.mpr (hca.trans_lt hs.1).ne')).mul
      (hg.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
  refine (hsub_int.mul_const M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hsc : 0 < s - c := sub_pos.mpr (hca.trans_lt hs.1)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hsc γ)]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using hM s (Ioo_subset_Icc_self hs))
    (Real.rpow_pos_of_pos hsc γ).le

private lemma gamma_mul_caputoPrimitive_eq {α t₁ w : ℝ} {x f₀ : ℝ → ℝ}
    (hα1 : α < 1) (hw : w ∈ Ioc 0 t₁) (hf₀_cont : Continuous f₀)
    (hf₀_eq : ∀ s ∈ Icc 0 t₁, f₀ s = -x (t₁ - s)) :
    Real.Gamma (1 - α) * caputoPrimitive α x w =
      -(∫ s in Ioo (t₁ - w) t₁, (s - (t₁ - w)) ^ (-α) * f₀ s) +
        f₀ t₁ * (w ^ (1 - α) / (1 - α)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hf₀_t₁ : f₀ t₁ = -x 0 := by simpa using hf₀_eq t₁ ⟨hw.1.le.trans hw.2, le_rfl⟩
  rw [caputoPrimitive_of_ne_one hα1.ne, rlIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
  simp only [show 1 - α - 1 = -α by ring, smul_eq_mul]; rw [← integral_const_mul]
  let g : ℝ → ℝ := fun s ↦ (s - (t₁ - w)) ^ (-α) * (-f₀ s + f₀ t₁)
  have hcongr : (∫ u in Ioo 0 w, Real.Gamma (1 - α) *
        (((w - u) ^ (-α) / Real.Gamma (1 - α)) * (x u - x 0))) =
      ∫ u in (0 : ℝ)..w, g (t₁ - u) := by
    rw [intervalIntegral.integral_of_le hw.1.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    dsimp only [g]
    rw [hf₀_eq (t₁ - u) ⟨by linarith [hu.2, hw.2], by linarith [hu.1]⟩, hf₀_t₁,
      show t₁ - (t₁ - u) = u by ring, show t₁ - u - (t₁ - w) = w - u by ring]
    field_simp [hG.ne']; ring
  rw [hcongr, intervalIntegral.integral_comp_sub_left g t₁, sub_zero,
    intervalIntegral.integral_of_le (sub_le_self t₁ hw.1.le), integral_Ioc_eq_integral_Ioo]
  have hint1 := integrableOn_sub_rpow_mul_continuousOn (-α) (by linarith) le_rfl
    (sub_le_self t₁ hw.1.le) hf₀_cont.continuousOn
  have hint2 := integrableOn_sub_rpow_mul_continuousOn (-α) (g := fun _ ↦ f₀ t₁) (by linarith)
    le_rfl (sub_le_self t₁ hw.1.le) continuousOn_const
  have hsplit : (∫ s in Ioo (t₁ - w) t₁, g s) =
      -(∫ s in Ioo (t₁ - w) t₁, (s - (t₁ - w)) ^ (-α) * f₀ s) +
        (∫ s in Ioo (t₁ - w) t₁, (s - (t₁ - w)) ^ (-α)) * f₀ t₁ := by
    rw [neg_add_eq_sub, ← integral_mul_const, ← integral_sub hint2 hint1]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by dsimp only [g]; ring
  have hrpow_eval : (∫ s in Ioo (t₁ - w) t₁, (s - (t₁ - w)) ^ (-α)) = w ^ (1 - α) / (1 - α) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (sub_le_self t₁ hw.1.le),
      intervalIntegral.integral_comp_sub_right (fun v : ℝ ↦ v ^ (-α)) (t₁ - w), sub_self,
      show t₁ - (t₁ - w) = w by ring, integral_rpow (Or.inl (by linarith)),
      show -α + 1 = 1 - α by ring, Real.zero_rpow h1α.ne', sub_zero]
  rw [hsplit, hrpow_eval, mul_comm _ (f₀ t₁)]

private lemma first_zero_pointwise_integral_ineq {α t₁ δ₀ ε : ℝ} {x f₀ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hδ₀ : δ₀ ∈ Ioo 0 t₁) (hε : ε ∈ Ioc 0 δ₀)
    (hf₀_cont : Continuous f₀) (hf₀_nn : ∀ s, 0 ≤ f₀ s)
    (hf₀_eq : ∀ s ∈ Icc 0 t₁, f₀ s = -x (t₁ - s))
    (hdiff_nonpos : caputoPrimitive α x t₁ - caputoPrimitive α x (t₁ - ε) ≤ 0) :
    (f₀ t₁ * t₁ ^ (-α)) * ε + ∫ s in Ioo ε δ₀, ((s - ε) ^ (-α) - s ^ (-α)) * f₀ s ≤
      ∫ s in Ioo 0 ε, s ^ (-α) * f₀ s := by
  have ht₁ : 0 < t₁ := hδ₀.1.trans hδ₀.2
  have hε_lt : ε < t₁ := hε.2.trans_lt hδ₀.2
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG_nonpos := mul_nonpos_of_nonneg_of_nonpos (Real.Gamma_pos_of_pos h1α).le hdiff_nonpos
  have heq1 := gamma_mul_caputoPrimitive_eq hα1 ⟨ht₁, le_rfl⟩ hf₀_cont hf₀_eq
  simp only [sub_self, sub_zero] at heq1
  have heq2 := gamma_mul_caputoPrimitive_eq hα1
    ⟨sub_pos.mpr hε_lt, sub_le_self t₁ hε.1.le⟩ hf₀_cont hf₀_eq
  rw [show t₁ - (t₁ - ε) = ε by ring] at heq2
  have hint_0ε : IntegrableOn (fun s : ℝ ↦ s ^ (-α) * f₀ s) (Ioo 0 ε) := by
    simpa using integrableOn_sub_rpow_mul_continuousOn (-α) (c := 0) (by linarith) le_rfl hε.1.le
      hf₀_cont.continuousOn
  have hint_s_εt₁ : IntegrableOn (fun s : ℝ ↦ s ^ (-α) * f₀ s) (Ioo ε t₁) := by
    simpa using integrableOn_sub_rpow_mul_continuousOn (-α) (c := 0) (by linarith) hε.1.le hε_lt.le
      hf₀_cont.continuousOn
  have hsplit_0t₁ := setIntegral_Ioo_split hε.1.le hε_lt.le hint_0ε hint_s_εt₁
  have hint_sub_εt₁ := integrableOn_sub_rpow_mul_continuousOn (-α) (by linarith) le_rfl hε_lt.le
    (g := f₀) hf₀_cont.continuousOn
  let dFun : ℝ → ℝ := fun s ↦ ((s - ε) ^ (-α) - s ^ (-α)) * f₀ s
  have hint_d : IntegrableOn dFun (Ioo ε t₁) :=
    (hint_sub_εt₁.sub hint_s_εt₁).congr_fun
      (fun s _ ↦ by simp only [Pi.sub_apply, dFun, sub_mul]) measurableSet_Ioo
  have hcomb_εt₁ : (∫ s in Ioo ε t₁, (s - ε) ^ (-α) * f₀ s) -
      (∫ s in Ioo ε t₁, s ^ (-α) * f₀ s) = ∫ s in Ioo ε t₁, dFun s := by
    rw [← integral_sub hint_sub_εt₁ hint_s_εt₁]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (sub_mul _ _ _).symm
  have hsplit_d := setIntegral_Ioo_split hε.2 hδ₀.2.le
    (hint_d.mono_set (Ioo_subset_Ioo_right hδ₀.2.le))
    (hint_d.mono_set (Ioo_subset_Ioo_left hε.2))
  have htail_nn : 0 ≤ ∫ s in Ioo δ₀ t₁, dFun s :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (sub_nonneg.mpr (rpow_neg_le_rpow_neg hα0 (by linarith [hs.1, hε.2])
        (sub_le_self s hε.1.le))) (hf₀_nn s)
  have hmvt : (f₀ t₁ * t₁ ^ (-α)) * ε ≤
      f₀ t₁ * (t₁ ^ (1 - α) / (1 - α)) - f₀ t₁ * ((t₁ - ε) ^ (1 - α) / (1 - α)) := by
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun w : ℝ ↦ w ^ (1 - α))
      (fun w : ℝ ↦ (1 - α) * w ^ (-α)) (by linarith [hε.1] : t₁ - ε < t₁)
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr h1α.le)
      (fun w hw ↦ (Real.hasDerivAt_rpow_const (p := 1 - α)
        (Or.inl (by linarith [hw.1, hε_lt] : w ≠ 0))).congr_deriv
        (by rw [show 1 - α - 1 = -α by ring]))
    rw [show t₁ - (t₁ - ε) = ε by ring] at hξ_eq
    have hξ_ge : t₁ ^ (-α) ≤ ξ ^ (-α) :=
      rpow_neg_le_rpow_neg hα0 (by linarith [hξ_mem.1, hε_lt]) hξ_mem.2.le
    have hsub_eq : t₁ ^ (1 - α) - (t₁ - ε) ^ (1 - α) = ε * ((1 - α) * ξ ^ (-α)) := by
      rw [hξ_eq, mul_div_cancel₀ _ hε.1.ne']
    have hε_nn : 0 ≤ ε := hε.1.le
    have hf_nn : 0 ≤ f₀ t₁ := hf₀_nn t₁
    calc (f₀ t₁ * t₁ ^ (-α)) * ε
        = f₀ t₁ * (ε * ((1 - α) * t₁ ^ (-α))) / (1 - α) := by field_simp [h1α.ne']
      _ ≤ f₀ t₁ * (ε * ((1 - α) * ξ ^ (-α))) / (1 - α) := by gcongr
      _ = f₀ t₁ * (t₁ ^ (1 - α) / (1 - α)) - f₀ t₁ * ((t₁ - ε) ^ (1 - α) / (1 - α)) := by
          rw [← hsub_eq]; ring
  have hexp : Real.Gamma (1 - α) * (caputoPrimitive α x t₁ - caputoPrimitive α x (t₁ - ε)) =
      -(∫ s in Ioo 0 ε, s ^ (-α) * f₀ s) + (∫ s in Ioo ε δ₀, dFun s) +
        (∫ s in Ioo δ₀ t₁, dFun s) +
        (f₀ t₁ * (t₁ ^ (1 - α) / (1 - α)) - f₀ t₁ * ((t₁ - ε) ^ (1 - α) / (1 - α))) := by
    rw [mul_sub, heq1, heq2, hsplit_0t₁]; linarith [hcomb_εt₁, hsplit_d]
  dsimp only [dFun] at hexp htail_nn; linarith

private lemma tonelli_lhs_le {α δ₀ r : ℝ} {f₀ : ℝ → ℝ}
    (hα1 : α < 1) (hr : r ∈ Ioo 0 δ₀) (hf₀_cont : Continuous f₀) (hf₀_nn : ∀ s, 0 ≤ f₀ s) :
    (∫⁻ ε in Ioo r δ₀, ENNReal.ofReal (ε ^ (α - 2) * ∫ s in Ioo 0 ε, s ^ (-α) * f₀ s)) ≤
      ENNReal.ofReal ((r ^ (α - 1) / (1 - α)) * (∫ s in Ioo 0 r, s ^ (-α) * f₀ s) +
        (1 / (1 - α)) * ∫ s in Ioo r δ₀, f₀ s / s) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hδ₀_pos : 0 < δ₀ := hr.1.trans hr.2
  let K₁ : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p.2 < p.1 then ENNReal.ofReal (p.1 ^ (α - 2) * (p.2 ^ (-α) * f₀ p.2)) else 0
  have hK₁_meas : Measurable K₁ :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (((measurable_fst.pow_const (α - 2)).mul
        ((measurable_snd.pow_const (-α)).mul
          (hf₀_cont.measurable.comp measurable_snd))).ennreal_ofReal) measurable_const
  have hslice1 : ∀ ε ∈ Ioo r δ₀,
      ENNReal.ofReal (ε ^ (α - 2) * ∫ s in Ioo 0 ε, s ^ (-α) * f₀ s) =
        ∫⁻ s in Ioo 0 δ₀, K₁ (ε, s) := fun ε hε ↦ by
    have hε_pos : 0 < ε := hr.1.trans hε.1
    have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ (-α) * f₀ s) (Ioo 0 ε) := by
      simpa using integrableOn_sub_rpow_mul_continuousOn (-α) (c := 0) (by linarith) le_rfl
        hε_pos.le hf₀_cont.continuousOn
    have hnn_s : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) ε)] fun s : ℝ ↦ s ^ (-α) * f₀ s :=
      (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        mul_nonneg (Real.rpow_nonneg hs.1.le _) (hf₀_nn s)
    have hm_s : Measurable fun s : ℝ ↦ ENNReal.ofReal (s ^ (-α) * f₀ s) :=
      ((measurable_id'.pow_const (-α)).mul hf₀_cont.measurable).ennreal_ofReal
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hε_pos.le _),
      ofReal_integral_eq_lintegral_ofReal hint_s hnn_s, ← lintegral_const_mul _ hm_s,
      ← setLIntegral_ite_lt hε.2.le]
    exact setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      dsimp only [K₁]; split_ifs <;> simp [ENNReal.ofReal_mul (Real.rpow_nonneg hε_pos.le _)]
  rw [setLIntegral_congr_fun measurableSet_Ioo hslice1,
    ← lintegral_prod K₁ hK₁_meas.aemeasurable, lintegral_prod_symm K₁ hK₁_meas.aemeasurable]
  let B : ℝ → ℝ := fun s ↦ ((max r s) ^ (α - 1) / (1 - α)) * (s ^ (-α) * f₀ s)
  have hslice2 : ∀ s ∈ Ioo 0 δ₀,
      (∫⁻ ε in Ioo r δ₀, K₁ (ε, s)) ≤ ENNReal.ofReal (B s) := fun s hs ↦ by
    let m₀ : ℝ := max r s
    have hm₀_pos : 0 < m₀ := hr.1.trans_le (le_max_left r s)
    have hm₀_lt : m₀ < δ₀ := max_lt hr.2 hs.2
    have hsf_nn : 0 ≤ s ^ (-α) * f₀ s := mul_nonneg (Real.rpow_nonneg hs.1.le _) (hf₀_nn s)
    have heq_k1 : (∫⁻ ε in Ioo r δ₀, K₁ (ε, s)) =
        ENNReal.ofReal (s ^ (-α) * f₀ s) *
          ∫⁻ ε in Ioo m₀ δ₀, ENNReal.ofReal (ε ^ (α - 2)) := by
      rw [← lintegral_const_mul _ ((measurable_id'.pow_const (α - 2)).ennreal_ofReal),
        ← setLIntegral_ite_gt_max]
      refine setLIntegral_congr_fun measurableSet_Ioo fun ε _ ↦ ?_
      dsimp only [K₁]; split_ifs
      · rw [mul_comm (ε ^ (α - 2)), ENNReal.ofReal_mul hsf_nn]
      · rfl
    have hint_ε : IntegrableOn (fun ε : ℝ ↦ ε ^ (α - 2)) (Ioo m₀ δ₀) := by
      simpa using integrableOn_rpow_mul_of_pos (α - 2) hm₀_pos (continuousOn_const (c := (1 : ℝ)))
    have hnn_ε : 0 ≤ᵐ[volume.restrict (Ioo m₀ δ₀)] fun ε : ℝ ↦ ε ^ (α - 2) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun ε hε ↦
        Real.rpow_nonneg (hm₀_pos.trans hε.1).le _
    rw [heq_k1, ← ofReal_integral_eq_lintegral_ofReal hint_ε hnn_ε, ← ENNReal.ofReal_mul hsf_nn]
    have heval : (∫ ε in Ioo m₀ δ₀, ε ^ (α - 2)) ≤ m₀ ^ (α - 1) / (1 - α) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm₀_lt.le,
        integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
          rw [uIcc_of_le hm₀_lt.le] at h0; linarith [h0.1]⟩),
        show α - 2 + 1 = α - 1 by ring,
        show (δ₀ ^ (α - 1) - m₀ ^ (α - 1)) / (α - 1) =
          (m₀ ^ (α - 1) - δ₀ ^ (α - 1)) / (1 - α) by
          field_simp [h1α.ne', (sub_lt_zero.mpr hα1).ne]; ring]
      exact div_le_div_of_nonneg_right
        (sub_le_self _ (Real.rpow_nonneg hδ₀_pos.le _)) h1α.le
    exact ENNReal.ofReal_le_ofReal (by
      dsimp only [B, m₀]; rw [mul_comm (s ^ (-α) * f₀ s)]
      exact mul_le_mul_of_nonneg_right heval hsf_nn)
  have hle_B : (∫⁻ s in Ioo 0 δ₀, ∫⁻ ε in Ioo r δ₀, K₁ (ε, s)) ≤
      ∫⁻ s in Ioo 0 δ₀, ENNReal.ofReal (B s) :=
    lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hslice2)
  have hg_cont : ContinuousOn (fun s : ℝ ↦ ((max r s) ^ (α - 1) / (1 - α)) * f₀ s) (Icc 0 δ₀) :=
    (((ContinuousOn.rpow_const ((continuous_const.max continuous_id).continuousOn)
      fun s _ ↦ Or.inl (hr.1.trans_le (le_max_left r s)).ne').div_const _).mul
      hf₀_cont.continuousOn)
  have hint_B : IntegrableOn B (Ioo 0 δ₀) :=
    (integrableOn_sub_rpow_mul_continuousOn (-α) (c := 0) (by linarith) le_rfl hδ₀_pos.le
      hg_cont).congr_fun
      (fun s _ ↦ by dsimp only [B]; rw [sub_zero]; ring) measurableSet_Ioo
  have hnn_B : 0 ≤ᵐ[volume.restrict (Ioo 0 δ₀)] B :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      mul_nonneg (div_nonneg (Real.rpow_nonneg (hr.1.trans_le (le_max_left r s)).le _) h1α.le)
        (mul_nonneg (Real.rpow_nonneg hs.1.le _) (hf₀_nn s))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_B hnn_B] at hle_B
  refine hle_B.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [setIntegral_Ioo_split hr.1.le hr.2.le (hint_B.mono_set (Ioo_subset_Ioo_right hr.2.le))
    (hint_B.mono_set (Ioo_subset_Ioo_left hr.1.le)), ← integral_const_mul, ← integral_const_mul]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      dsimp only [B]; rw [max_eq_left hs.2.le]
  · refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_pos : 0 < s := hr.1.trans hs.1
    dsimp only [B]
    rw [max_eq_right hs.1.le, show ((s ^ (α - 1) / (1 - α)) * (s ^ (-α) * f₀ s)) =
        (1 / (1 - α)) * ((s ^ (α - 1) * s ^ (-α)) * f₀ s) by ring,
      ← Real.rpow_add hs_pos, show α - 1 + -α = -1 by ring, Real.rpow_neg_one, inv_mul_eq_div]

private lemma inner_rpow_diff_integrableOn_and_ge {α r s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : 0 < r) (hrs : r < s) :
    IntegrableOn (fun ε : ℝ ↦ ε ^ (α - 2) * ((s - ε) ^ (-α) - s ^ (-α))) (Ioo r s) ∧
      (s⁻¹ - r ^ α * s ^ (-α - 1)) / (1 - α) ≤
        ∫ ε in Ioo r s, ε ^ (α - 2) * ((s - ε) ^ (-α) - s ^ (-α)) := by
  have hs_pos : 0 < s := hr.trans hrs
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hint_on : IntegrableOn
      (fun ε : ℝ ↦ ε ^ (α - 2) * ((s - ε) ^ (-α) - s ^ (-α))) (Ioo r s) := by
    have h0 : IntegrableOn (fun u : ℝ ↦ (u - 0) ^ (-α) * (s - u) ^ (α - 2)) (Ioo 0 (s - r)) :=
      integrableOn_sub_rpow_mul_continuousOn (-α) (by linarith) le_rfl (sub_pos.mpr hrs).le
        (ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_id' (Icc 0 (s - r))))
          fun u hu ↦ Or.inl (by linarith [hu.2] : s - u ≠ 0))
    have hI0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α) * (s - u) ^ (α - 2)) volume 0 (s - r) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hrs).le]; simpa using h0
    have hI1 : IntervalIntegrable (fun ε : ℝ ↦ (s - ε) ^ (-α) * ε ^ (α - 2)) volume r s := by
      have hcomp := (hI0.comp_sub_left s).symm
      rw [sub_zero, show s - (s - r) = r by ring] at hcomp
      exact hcomp.congr fun ε _ ↦ by simp only [sub_sub_cancel]
    have hint1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hrs.le).mp hI1
    have hint2 :=
      integrableOn_rpow_mul_of_pos (b := s) (α - 2) hr (continuousOn_const (c := s ^ (-α)))
    exact (hint1.sub hint2).congr_fun
      (fun ε _ ↦ by simp only [Pi.sub_apply]; rw [mul_comm ((s - ε) ^ (-α)), ← mul_sub])
      measurableSet_Ioo
  refine ⟨hint_on, ?_⟩
  let Ψ : ℝ → ℝ := fun ε ↦
    (s ^ (-α) * ε ^ (α - 1) - s⁻¹ * ε ^ (α - 1) * (s - ε) ^ (1 - α)) / (1 - α)
  have hΨ_cont : ContinuousOn Ψ (Icc r s) := by
    have hε_rpow : ContinuousOn (fun ε : ℝ ↦ ε ^ (α - 1)) (Icc r s) :=
      ContinuousOn.rpow_const (continuousOn_id' (Icc r s)) fun _ hε ↦ Or.inl (hr.trans_le hε.1).ne'
    have hsub_rpow : ContinuousOn (fun ε : ℝ ↦ (s - ε) ^ (1 - α)) (Icc r s) :=
      ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_id' (Icc r s)))
        fun _ _ ↦ Or.inr h1α.le
    exact (((continuousOn_const.mul hε_rpow).sub
      ((continuousOn_const.mul hε_rpow).mul hsub_rpow)).div_const _)
  have hΨ_deriv : ∀ ε ∈ Ioo r s,
      HasDerivAt Ψ (ε ^ (α - 2) * ((s - ε) ^ (-α) - s ^ (-α))) ε := fun ε hε ↦ by
    have hε_pos : 0 < ε := hr.trans hε.1
    have hsε_pos : 0 < s - ε := sub_pos.mpr hε.2
    have hd1 : HasDerivAt (fun w : ℝ ↦ w ^ (α - 1)) ((α - 1) * ε ^ (α - 2)) ε :=
      (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hε_pos.ne')).congr_deriv
        (by rw [show α - 1 - 1 = α - 2 by ring])
    have hd2 : HasDerivAt (fun w : ℝ ↦ (s - w) ^ (1 - α)) (-(1 - α) * (s - ε) ^ (-α)) ε :=
      (((hasDerivAt_const ε s).sub (hasDerivAt_id' ε)).rpow_const
        (p := 1 - α) (Or.inl hsε_pos.ne')).congr_deriv
        (by simp only [Pi.sub_apply, show 1 - α - 1 = -α by ring]; ring)
    have hd_all : HasDerivAt Ψ
        ((s ^ (-α) * ((α - 1) * ε ^ (α - 2)) -
          s⁻¹ * (((α - 1) * ε ^ (α - 2)) * (s - ε) ^ (1 - α) +
            ε ^ (α - 1) * (-(1 - α) * (s - ε) ^ (-α)))) / (1 - α)) ε :=
      (((hd1.const_mul (s ^ (-α))).sub
        (((hd1.mul hd2).const_mul s⁻¹).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ by simp only [Pi.mul_apply]; ring))).div_const (1 - α))
    refine hd_all.congr_deriv ?_
    rw [show (s - ε) ^ (1 - α) = (s - ε) * (s - ε) ^ (-α) by
      rw [show 1 - α = 1 + -α by ring, Real.rpow_add hsε_pos, Real.rpow_one],
      show ε ^ (α - 1) = ε * ε ^ (α - 2) by
      rw [show α - 1 = 1 + (α - 2) by ring, Real.rpow_add hε_pos, Real.rpow_one]]
    field_simp [h1α.ne', hs_pos.ne']; ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrs.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrs.le hΨ_cont hΨ_deriv
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hrs.le).mpr hint_on)]
  have hΨs : Ψ s = s⁻¹ / (1 - α) := by
    dsimp only [Ψ]
    rw [sub_self, Real.zero_rpow h1α.ne', mul_zero, sub_zero,
      ← Real.rpow_add hs_pos, show -α + (α - 1) = -1 by ring, Real.rpow_neg_one]
  have hsr_pos : 0 < s - r := sub_pos.mpr hrs
  have hsr_ge : (s - r) * s ^ (-α) ≤ (s - r) ^ (1 - α) := by
    calc (s - r) * s ^ (-α)
        ≤ (s - r) * (s - r) ^ (-α) := mul_le_mul_of_nonneg_left
            (rpow_neg_le_rpow_neg hα0 hsr_pos (sub_le_self s hr.le)) hsr_pos.le
      _ = (s - r) ^ (1 - α) := by
          rw [show 1 - α = 1 + -α by ring, Real.rpow_add hsr_pos, Real.rpow_one]
  have hΨr : Ψ r ≤ (r ^ α * s ^ (-α - 1)) / (1 - α) := by
    dsimp only [Ψ]; refine div_le_div_of_nonneg_right ?_ h1α.le
    have h1 := mul_le_mul_of_nonneg_left hsr_ge
      (mul_nonneg (inv_nonneg.mpr hs_pos.le) (Real.rpow_nonneg hr.le (α - 1)))
    have hr_eq : r * r ^ (α - 1) = r ^ α := by
      rw [show r * r ^ (α - 1) = r ^ (1 : ℝ) * r ^ (α - 1) by rw [Real.rpow_one],
        ← Real.rpow_add hr, show 1 + (α - 1) = α by ring]
    have hs_eq : s⁻¹ * s ^ (-α) = s ^ (-α - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hs_pos, show -1 + -α = -α - 1 by ring]
    have h2 : s ^ (-α) * r ^ (α - 1) - s⁻¹ * r ^ (α - 1) * ((s - r) * s ^ (-α)) =
        r ^ α * s ^ (-α - 1) := by
      calc s ^ (-α) * r ^ (α - 1) - s⁻¹ * r ^ (α - 1) * ((s - r) * s ^ (-α))
          = (1 - s⁻¹ * s) * (s ^ (-α) * r ^ (α - 1)) + (r * r ^ (α - 1)) * (s⁻¹ * s ^ (-α)) := by
            ring
        _ = r ^ α * s ^ (-α - 1) := by
            rw [inv_mul_cancel₀ hs_pos.ne', sub_self, zero_mul, zero_add, hr_eq, hs_eq]
    linarith
  rw [hΨs, sub_div]; exact sub_le_sub_left hΨr _

private lemma tonelli_rhs_ge {α δ₀ c₁ r : ℝ} {f₀ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc₁ : 0 ≤ c₁) (hr : r ∈ Ioo 0 δ₀)
    (hf₀_cont : Continuous f₀) (hf₀_nn : ∀ s, 0 ≤ f₀ s) :
    ENNReal.ofReal (c₁ * (δ₀ ^ α - r ^ α) / α +
        ((1 / (1 - α)) * (∫ s in Ioo r δ₀, f₀ s / s) -
          (r ^ α / (1 - α)) * ∫ s in Ioo r δ₀, s ^ (-α - 1) * f₀ s)) ≤
      ∫⁻ ε in Ioo r δ₀, ENNReal.ofReal
        (ε ^ (α - 2) * (c₁ * ε + ∫ s in Ioo ε δ₀, ((s - ε) ^ (-α) - s ^ (-α)) * f₀ s)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let K₂ : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p.1 < p.2 then ENNReal.ofReal (p.1 ^ (α - 2) * (((p.2 - p.1) ^ (-α) - p.2 ^ (-α)) * f₀ p.2))
    else 0
  have hK₂_meas : Measurable K₂ :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (((measurable_fst.pow_const (α - 2)).mul
        ((((measurable_snd.sub measurable_fst).pow_const (-α)).sub
          (measurable_snd.pow_const (-α))).mul
          (hf₀_cont.measurable.comp measurable_snd))).ennreal_ofReal) measurable_const
  have hsplit_ε : ∀ ε ∈ Ioo r δ₀,
      ENNReal.ofReal (ε ^ (α - 2) *
          (c₁ * ε + ∫ s in Ioo ε δ₀, ((s - ε) ^ (-α) - s ^ (-α)) * f₀ s)) =
        ENNReal.ofReal (c₁ * ε ^ (α - 1)) + ∫⁻ s in Ioo r δ₀, K₂ (ε, s) := fun ε hε ↦ by
    have hε_pos : 0 < ε := hr.1.trans hε.1
    have hint_sub := integrableOn_sub_rpow_mul_continuousOn (-α) (by linarith) le_rfl hε.2.le
      (g := f₀) hf₀_cont.continuousOn
    have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ (-α) * f₀ s) (Ioo ε δ₀) := by
      simpa using integrableOn_sub_rpow_mul_continuousOn (-α) (c := 0) (by linarith) hε_pos.le
        hε.2.le hf₀_cont.continuousOn
    have hint_diff : IntegrableOn (fun s : ℝ ↦ ((s - ε) ^ (-α) - s ^ (-α)) * f₀ s) (Ioo ε δ₀) :=
      (hint_sub.sub hint_s).congr_fun
        (fun s _ ↦ by simp only [Pi.sub_apply, sub_mul]) measurableSet_Ioo
    have hnn_diff : 0 ≤ᵐ[volume.restrict (Ioo ε δ₀)]
        fun s : ℝ ↦ ((s - ε) ^ (-α) - s ^ (-α)) * f₀ s :=
      (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        mul_nonneg (sub_nonneg.mpr
          (rpow_neg_le_rpow_neg hα0 (sub_pos.mpr hs.1) (sub_le_self s hε_pos.le))) (hf₀_nn s)
    have hc₁ε : ε ^ (α - 2) * (c₁ * ε) = c₁ * ε ^ (α - 1) := by
      rw [show ε ^ (α - 2) * (c₁ * ε) = c₁ * (ε ^ (α - 2) * ε ^ (1 : ℝ)) by
        rw [Real.rpow_one]; ring, ← Real.rpow_add hε_pos, show α - 2 + 1 = α - 1 by ring]
    have hm_d : Measurable fun s : ℝ ↦ ENNReal.ofReal (((s - ε) ^ (-α) - s ^ (-α)) * f₀ s) :=
      (((((measurable_id'.sub measurable_const).pow_const (-α)).sub
        (measurable_id'.pow_const (-α))).mul hf₀_cont.measurable).ennreal_ofReal)
    rw [mul_add, hc₁ε,
      ENNReal.ofReal_add (mul_nonneg hc₁ (Real.rpow_nonneg hε_pos.le _))
        (mul_nonneg (Real.rpow_nonneg hε_pos.le _) (integral_nonneg_of_ae hnn_diff)),
      ENNReal.ofReal_mul (Real.rpow_nonneg hε_pos.le _),
      ofReal_integral_eq_lintegral_ofReal hint_diff hnn_diff, ← lintegral_const_mul _ hm_d]
    congr 1
    rw [show Ioo ε δ₀ = Ioo (max r ε) δ₀ by rw [max_eq_right hε.1.le], ← setLIntegral_ite_gt_max]
    exact setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      dsimp only [K₂]; split_ifs <;> simp [ENNReal.ofReal_mul (Real.rpow_nonneg hε_pos.le _)]
  have hm_c1 : Measurable fun ε : ℝ ↦ ENNReal.ofReal (c₁ * ε ^ (α - 1)) :=
    (measurable_const.mul (measurable_id'.pow_const (α - 1))).ennreal_ofReal
  rw [setLIntegral_congr_fun measurableSet_Ioo hsplit_ε, lintegral_add_left hm_c1,
    ← lintegral_prod K₂ hK₂_meas.aemeasurable, lintegral_prod_symm K₂ hK₂_meas.aemeasurable]
  have hpiece1 : (∫⁻ ε in Ioo r δ₀, ENNReal.ofReal (c₁ * ε ^ (α - 1))) =
      ENNReal.ofReal (c₁ * (δ₀ ^ α - r ^ α) / α) := by
    have hint1 : IntegrableOn (fun ε : ℝ ↦ c₁ * ε ^ (α - 1)) (Ioo r δ₀) := by
      simpa [mul_comm] using
        integrableOn_rpow_mul_of_pos (α - 1) hr.1 (continuousOn_const (c := c₁))
    have hnn1 : 0 ≤ᵐ[volume.restrict (Ioo r δ₀)] fun ε : ℝ ↦ c₁ * ε ^ (α - 1) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun ε hε ↦
        mul_nonneg hc₁ (Real.rpow_nonneg (hr.1.trans hε.1).le _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint1 hnn1, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.2.le,
      integral_rpow (Or.inl (by linarith)), show α - 1 + 1 = α by ring, mul_div_assoc]
  let L₂ : ℝ → ℝ := fun s ↦ ((s⁻¹ - r ^ α * s ^ (-α - 1)) / (1 - α)) * f₀ s
  have hslice2 : ∀ s ∈ Ioo r δ₀,
      ENNReal.ofReal (L₂ s) ≤ ∫⁻ ε in Ioo r δ₀, K₂ (ε, s) := fun s hs ↦ by
    obtain ⟨hint_in, hge_in⟩ := inner_rpow_diff_integrableOn_and_ge hα0 hα1 hr.1 hs.1
    have hm_in : Measurable fun ε : ℝ ↦
        ENNReal.ofReal (ε ^ (α - 2) * ((s - ε) ^ (-α) - s ^ (-α))) :=
      (((measurable_id'.pow_const (α - 2)).mul
        (((measurable_const.sub measurable_id').pow_const (-α)).sub
          measurable_const)).ennreal_ofReal)
    have heq_k2 : (∫⁻ ε in Ioo r δ₀, K₂ (ε, s)) =
        ENNReal.ofReal (f₀ s) *
          ∫⁻ ε in Ioo r s, ENNReal.ofReal (ε ^ (α - 2) * ((s - ε) ^ (-α) - s ^ (-α))) := by
      rw [← lintegral_const_mul _ hm_in, ← setLIntegral_ite_lt hs.2.le]
      refine setLIntegral_congr_fun measurableSet_Ioo fun ε _ ↦ ?_
      dsimp only [K₂]; split_ifs
      · rw [show ε ^ (α - 2) * (((s - ε) ^ (-α) - s ^ (-α)) * f₀ s) =
          f₀ s * (ε ^ (α - 2) * ((s - ε) ^ (-α) - s ^ (-α))) by ring,
          ENNReal.ofReal_mul (hf₀_nn s)]
      · rfl
    have hnn_in : 0 ≤ᵐ[volume.restrict (Ioo r s)]
        fun ε : ℝ ↦ ε ^ (α - 2) * ((s - ε) ^ (-α) - s ^ (-α)) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun ε hε ↦
        mul_nonneg (Real.rpow_nonneg (hr.1.trans hε.1).le _)
          (sub_nonneg.mpr (rpow_neg_le_rpow_neg hα0 (sub_pos.mpr hε.2)
            (sub_le_self s (hr.1.trans hε.1).le)))
    rw [heq_k2, ← ofReal_integral_eq_lintegral_ofReal hint_in hnn_in,
      ← ENNReal.ofReal_mul (hf₀_nn s)]
    exact ENNReal.ofReal_le_ofReal (by
      dsimp only [L₂]; rw [mul_comm _ (f₀ s)]
      exact mul_le_mul_of_nonneg_left hge_in (hf₀_nn s))
  have hint_f_s : IntegrableOn (fun s : ℝ ↦ f₀ s / s) (Ioo r δ₀) :=
    (hf₀_cont.continuousOn.div (continuousOn_id' (Icc r δ₀)) fun s hs ↦
      (hr.1.trans_le hs.1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_rpow_f :=
    integrableOn_rpow_mul_of_pos (-α - 1) hr.1 (hf₀_cont.continuousOn (s := Icc r δ₀))
  have hint_L₂ : IntegrableOn L₂ (Ioo r δ₀) := by
    have h1 : IntegrableOn (fun s : ℝ ↦ (1 / (1 - α)) * (f₀ s / s)) (Ioo r δ₀) :=
      hint_f_s.const_mul _
    have h2 : IntegrableOn (fun s : ℝ ↦ (r ^ α / (1 - α)) * (s ^ (-α - 1) * f₀ s)) (Ioo r δ₀) :=
      hint_rpow_f.const_mul _
    exact (h1.sub h2).congr_fun (fun s _ ↦ by simp only [Pi.sub_apply, L₂]; ring) measurableSet_Ioo
  have hnn_L₂ : 0 ≤ᵐ[volume.restrict (Ioo r δ₀)] L₂ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      have hs_pos : 0 < s := hr.1.trans hs.1
      dsimp only [L₂]; refine mul_nonneg (div_nonneg ?_ h1α.le) (hf₀_nn s)
      rw [show s⁻¹ = s ^ α * s ^ (-α - 1) by
        rw [← Real.rpow_add hs_pos, show α + (-α - 1) = -1 by ring, Real.rpow_neg_one], ← sub_mul]
      exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hr.1.le hs.1.le hα0.le))
        (Real.rpow_nonneg hs_pos.le _)
  have hval_L₂ : (∫ s in Ioo r δ₀, L₂ s) =
      (1 / (1 - α)) * (∫ s in Ioo r δ₀, f₀ s / s) -
        (r ^ α / (1 - α)) * ∫ s in Ioo r δ₀, s ^ (-α - 1) * f₀ s := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hint_f_s.const_mul _) (hint_rpow_f.const_mul _)]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by dsimp only [L₂]; ring
  have hc₁_nn : 0 ≤ c₁ * (δ₀ ^ α - r ^ α) / α :=
    div_nonneg (mul_nonneg hc₁ (sub_nonneg.mpr (Real.rpow_le_rpow hr.1.le hr.2.le hα0.le))) hα0.le
  rw [hpiece1, ENNReal.ofReal_add hc₁_nn (hval_L₂ ▸ integral_nonneg_of_ae hnn_L₂)]
  refine add_le_add le_rfl ?_
  rw [← hval_L₂, ofReal_integral_eq_lintegral_ofReal hint_L₂ hnn_L₂]
  exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hslice2)

private lemma not_forall_rpow_integral_bound {α δ₀ c₁ : ℝ} {f₀ : ℝ → ℝ}
    (hα0 : 0 < α) (hαlt : α < 1) (hδ₀ : 0 < δ₀) (hc₁_pos : 0 < c₁)
    (hf₀_cont : Continuous f₀) (hf₀_zero : f₀ 0 = 0) (hf₀_nn : ∀ s, 0 ≤ f₀ s)
    (hmain : ∀ r ∈ Ioo 0 δ₀, c₁ * (δ₀ ^ α - r ^ α) / α ≤
      (r ^ (α - 1) / (1 - α)) * (∫ s in Ioo 0 r, s ^ (-α) * f₀ s) +
        (r ^ α / (1 - α)) * ∫ s in Ioo r δ₀, s ^ (-α - 1) * f₀ s) : False := by
  have h1α : 0 < 1 - α := sub_pos.mpr hαlt
  let A : ℝ := c₁ * δ₀ ^ α / α
  have hA_pos : 0 < A := div_pos (mul_pos hc₁_pos (Real.rpow_pos_of_pos hδ₀ α)) hα0
  let K_η : ℝ := 1 / (1 - α) ^ 2 + 1 / (α * (1 - α))
  have hK_η_pos : 0 < K_η := by positivity
  let η : ℝ := (A / 3) / K_η
  have hη_pos : 0 < η := div_pos (by linarith) hK_η_pos
  obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := Metric.continuousAt_iff.mp hf₀_cont.continuousAt η hη_pos
  let δ₁ : ℝ := min (δ_c / 2) (δ₀ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ_c_pos) (half_pos hδ₀)
  have hδ₁_lt : δ₁ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
  have hf₀_le_η : ∀ s ∈ Icc 0 δ₁, f₀ s ≤ η := fun s hs ↦ by
    have hlt := hδ_c (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2, min_le_left (δ_c / 2) (δ₀ / 2)])
    rw [hf₀_zero, Real.dist_eq, sub_zero, abs_of_nonneg (hf₀_nn s)] at hlt; exact hlt.le
  obtain ⟨M, hM_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf₀_cont.continuousOn (s := Icc 0 δ₀))
  have hM_nn : 0 ≤ M := (norm_nonneg (f₀ 0)).trans (hM_raw 0 ⟨le_rfl, hδ₀.le⟩)
  have hf₀_le_M : ∀ s ∈ Icc 0 δ₀, f₀ s ≤ M := fun s hs ↦ by
    have h := hM_raw s hs; rwa [Real.norm_eq_abs, abs_of_nonneg (hf₀_nn s)] at h
  let K_r : ℝ := c₁ / α + M * δ₁ ^ (-α) / (α * (1 - α)) + 1
  have hK_r_pos : 0 < K_r := by positivity
  have htend_r : Tendsto (fun r : ℝ ↦ K_r * r ^ α) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα0.ne'] using
      ((Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)).tendsto.const_mul K_r)
  obtain ⟨δ_r, hδ_r_pos, hδ_r⟩ := Metric.tendsto_nhds_nhds.mp htend_r (A / 3) (by linarith)
  let r : ℝ := min (δ_r / 2) (δ₁ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_r_pos) (half_pos hδ₁_pos)
  have hr_lt_δ₁ : r < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
  have hKr_lt : K_r * r ^ α < A / 3 := by
    have hlt := hδ_r (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      linarith [min_le_left (δ_r / 2) (δ₁ / 2)])
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hK_r_pos.le (Real.rpow_nonneg hr_pos.le α))] at hlt
  have hbnd1 : (r ^ (α - 1) / (1 - α)) * (∫ s in Ioo 0 r, s ^ (-α) * f₀ s) ≤
      η / (1 - α) ^ 2 := by
    have hint_dom : IntegrableOn (fun s : ℝ ↦ s ^ (-α) * η) (Ioo 0 r) := by
      simpa using integrableOn_sub_rpow_mul_continuousOn (-α) (c := 0) (by linarith) le_rfl
        hr_pos.le continuousOn_const
    have hint_f : IntegrableOn (fun s : ℝ ↦ s ^ (-α) * f₀ s) (Ioo 0 r) := by
      simpa using integrableOn_sub_rpow_mul_continuousOn (-α) (c := 0) (by linarith) le_rfl
        hr_pos.le hf₀_cont.continuousOn
    have hmono1 := setIntegral_mono_on hint_f hint_dom measurableSet_Ioo fun s hs ↦
      mul_le_mul_of_nonneg_left (hf₀_le_η s ⟨hs.1.le, hs.2.le.trans hr_lt_δ₁.le⟩)
        (Real.rpow_nonneg hs.1.le (-α))
    have heval1 : (∫ s in Ioo 0 r, s ^ (-α) * η) = η * (r ^ (1 - α) / (1 - α)) := by
      rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr_pos.le, integral_rpow (Or.inl (by linarith)),
        show -α + 1 = 1 - α by ring, Real.zero_rpow h1α.ne', sub_zero, mul_comm]
    calc (r ^ (α - 1) / (1 - α)) * (∫ s in Ioo 0 r, s ^ (-α) * f₀ s)
        ≤ (r ^ (α - 1) / (1 - α)) * (η * (r ^ (1 - α) / (1 - α))) :=
          mul_le_mul_of_nonneg_left (hmono1.trans_eq heval1)
            (div_nonneg (Real.rpow_nonneg hr_pos.le _) h1α.le)
      _ = η * (r ^ (α - 1) * r ^ (1 - α)) / (1 - α) ^ 2 := by field_simp [h1α.ne']
      _ = η / (1 - α) ^ 2 := by
          rw [← Real.rpow_add hr_pos, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero, mul_one]
  have hpart_le : ∀ a b C : ℝ, 0 < a → a < b → 0 ≤ C → (∀ s ∈ Ioo a b, f₀ s ≤ C) →
      (∫ s in Ioo a b, s ^ (-α - 1) * f₀ s) ≤ C * (a ^ (-α) / α) := fun a b C ha hab hC hle ↦ by
    have hrpow_le : (∫ s in Ioo a b, s ^ (-α - 1)) ≤ a ^ (-α) / α := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
        integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
          rw [uIcc_of_le hab.le] at h0; linarith [h0.1]⟩),
        show -α - 1 + 1 = -α by ring,
        show (b ^ (-α) - a ^ (-α)) / -α = (a ^ (-α) - b ^ (-α)) / α by field_simp [hα0.ne']; ring]
      exact div_le_div_of_nonneg_right
        (sub_le_self _ (Real.rpow_nonneg (ha.trans hab).le _)) hα0.le
    calc (∫ s in Ioo a b, s ^ (-α - 1) * f₀ s)
        ≤ ∫ s in Ioo a b, s ^ (-α - 1) * C :=
          setIntegral_mono_on (integrableOn_rpow_mul_of_pos (-α - 1) ha hf₀_cont.continuousOn)
            (integrableOn_rpow_mul_of_pos (-α - 1) ha continuousOn_const) measurableSet_Ioo
            fun s hs ↦ mul_le_mul_of_nonneg_left (hle s hs) (Real.rpow_nonneg (ha.trans hs.1).le _)
      _ = (∫ s in Ioo a b, s ^ (-α - 1)) * C := integral_mul_const _ _
      _ ≤ C * (a ^ (-α) / α) := by linarith [mul_le_mul_of_nonneg_right hrpow_le hC]
  have hbnd2 : (r ^ α / (1 - α)) * (∫ s in Ioo r δ₀, s ^ (-α - 1) * f₀ s) ≤
      η / (α * (1 - α)) + (M * δ₁ ^ (-α) / (α * (1 - α))) * r ^ α := by
    rw [setIntegral_Ioo_split hr_lt_δ₁.le hδ₁_lt.le
      (integrableOn_rpow_mul_of_pos (-α - 1) hr_pos hf₀_cont.continuousOn)
      (integrableOn_rpow_mul_of_pos (-α - 1) hδ₁_pos hf₀_cont.continuousOn)]
    have hp1 := hpart_le r δ₁ η hr_pos hr_lt_δ₁ hη_pos.le fun s hs ↦
      hf₀_le_η s ⟨(hr_pos.trans hs.1).le, hs.2.le⟩
    have hp2 := hpart_le δ₁ δ₀ M hδ₁_pos hδ₁_lt hM_nn fun s hs ↦
      hf₀_le_M s ⟨(hδ₁_pos.trans hs.1).le, hs.2.le⟩
    calc (r ^ α / (1 - α)) * ((∫ s in Ioo r δ₁, s ^ (-α - 1) * f₀ s) +
            ∫ s in Ioo δ₁ δ₀, s ^ (-α - 1) * f₀ s)
        ≤ (r ^ α / (1 - α)) * (η * (r ^ (-α) / α) + M * (δ₁ ^ (-α) / α)) :=
          mul_le_mul_of_nonneg_left (add_le_add hp1 hp2)
            (div_nonneg (Real.rpow_nonneg hr_pos.le α) h1α.le)
      _ = η * (r ^ α * r ^ (-α)) / (α * (1 - α)) +
          (M * δ₁ ^ (-α) / (α * (1 - α))) * r ^ α := by field_simp [hα0.ne', h1α.ne']
      _ = η / (α * (1 - α)) + (M * δ₁ ^ (-α) / (α * (1 - α))) * r ^ α := by
          rw [← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have h_r := hmain r ⟨hr_pos, hr_lt_δ₁.trans hδ₁_lt⟩
  have hη_eval : η / (1 - α) ^ 2 + η / (α * (1 - α)) = A / 3 := by
    rw [show η / (1 - α) ^ 2 + η / (α * (1 - α)) = η * K_η by dsimp only [K_η]; ring]
    exact div_mul_cancel₀ _ hK_η_pos.ne'
  have hA_split : c₁ * (δ₀ ^ α - r ^ α) / α = A - (c₁ / α) * r ^ α := by dsimp only [A]; ring
  have hKr_ge : (c₁ / α + M * δ₁ ^ (-α) / (α * (1 - α))) * r ^ α ≤ K_r * r ^ α :=
    mul_le_mul_of_nonneg_right (by dsimp only [K_r]; linarith) (Real.rpow_nonneg hr_pos.le α)
  linarith

/-- Unconditional Caputo left-derivative comparison principle at a first zero crossing: if
$\alpha \in (0, 1]$, $x$ is continuous on $[0, t_1]$ ($t_1 > 0$), $x(t_1) = 0$, $x(t) < 0$ on
$[0, t_1)$, and `HasCaputoDerivWithinAt α x L (Ioc 0 t₁) t₁`, then $0 \le L$. -/
theorem hasCaputoDerivWithinAt_Ioc_nonneg_of_first_zero {α t₁ L : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {x : ℝ → ℝ} (hx_cont : ContinuousOn x (Icc 0 t₁))
    (ht₁ : 0 < t₁) (hx_t₁ : x t₁ = 0) (hx_neg : ∀ t ∈ Ico 0 t₁, x t < 0)
    (hderiv : HasCaputoDerivWithinAt α x L (Ioc 0 t₁) t₁) : 0 ≤ L := by
  by_contra hL_neg; push Not at hL_neg
  obtain ⟨δ₀, hδ₀, hdiff_nonpos⟩ :=
    exists_sub_nonpos_of_hasDerivWithinAt_neg ht₁ (hasCaputoDerivWithinAt_iff.mp hderiv) hL_neg
  rcases hα1.eq_or_lt with rfl | hαlt
  · have hle := hdiff_nonpos δ₀ ⟨hδ₀.1, le_rfl⟩
    rw [caputoPrimitive_one, caputoPrimitive_one, hx_t₁] at hle
    linarith [hx_neg (t₁ - δ₀) ⟨by linarith [hδ₀.2], by linarith [hδ₀.1]⟩]
  · have h1α : 0 < 1 - α := sub_pos.mpr hαlt
    let clamp : ℝ → ℝ := fun s ↦ max 0 (min t₁ s)
    let f₀ : ℝ → ℝ := fun s ↦ -x (t₁ - clamp s)
    have hf₀_cont : Continuous f₀ :=
      (hx_cont.comp_continuous
        (continuous_const.sub (continuous_const.max (continuous_const.min continuous_id)))
        fun s ↦ ⟨sub_nonneg.mpr (max_le ht₁.le (min_le_left t₁ s)),
          sub_le_self t₁ (le_max_left 0 _)⟩).neg
    have hf₀_eq : ∀ s ∈ Icc 0 t₁, f₀ s = -x (t₁ - s) := fun s hs ↦ by
      simp [f₀, clamp, min_eq_right hs.2, max_eq_right hs.1]
    have hf₀_nn : ∀ s, 0 ≤ f₀ s := fun s ↦ by
      have hmem : clamp s ∈ Icc 0 t₁ := ⟨le_max_left 0 _, max_le ht₁.le (min_le_left t₁ s)⟩
      rcases hmem.1.eq_or_lt with h0 | hpos
      · dsimp only [f₀]; rw [← h0, sub_zero, hx_t₁, neg_zero]
      · exact neg_nonneg.mpr (hx_neg (t₁ - clamp s) ⟨sub_nonneg.mpr hmem.2, sub_lt_self t₁ hpos⟩).le
    have hc₁_pos : 0 < f₀ t₁ * t₁ ^ (-α) := mul_pos
      (by rw [hf₀_eq t₁ ⟨ht₁.le, le_rfl⟩, sub_self, neg_pos]; exact hx_neg 0 ⟨le_rfl, ht₁⟩)
      (Real.rpow_pos_of_pos ht₁ _)
    refine not_forall_rpow_integral_bound hα0 hαlt hδ₀.1 hc₁_pos hf₀_cont
      (by simp [hf₀_eq 0 ⟨le_rfl, ht₁.le⟩, hx_t₁]) hf₀_nn fun r hr ↦ ?_
    have hmono :
        (∫⁻ ε in Ioo r δ₀, ENNReal.ofReal (ε ^ (α - 2) *
          ((f₀ t₁ * t₁ ^ (-α)) * ε + ∫ s in Ioo ε δ₀, ((s - ε) ^ (-α) - s ^ (-α)) * f₀ s))) ≤
        ∫⁻ ε in Ioo r δ₀, ENNReal.ofReal (ε ^ (α - 2) * ∫ s in Ioo 0 ε, s ^ (-α) * f₀ s) :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun ε hε ↦
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (first_zero_pointwise_integral_ineq hα0 hαlt hδ₀ ⟨hr.1.trans hε.1, hε.2.le⟩
            hf₀_cont hf₀_nn hf₀_eq (hdiff_nonpos ε ⟨hr.1.trans hε.1, hε.2.le⟩))
          (Real.rpow_nonneg (hr.1.trans hε.1).le (α - 2))))
    have hcomb := (tonelli_rhs_ge hα0 hαlt hc₁_pos.le hr hf₀_cont hf₀_nn).trans
      (hmono.trans (tonelli_lhs_le hαlt hr hf₀_cont hf₀_nn))
    have hrhs_nn : 0 ≤ (r ^ (α - 1) / (1 - α)) * (∫ s in Ioo 0 r, s ^ (-α) * f₀ s) +
        (1 / (1 - α)) * ∫ s in Ioo r δ₀, f₀ s / s :=
      add_nonneg
        (mul_nonneg (div_nonneg (Real.rpow_nonneg hr.1.le _) h1α.le)
          (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
            mul_nonneg (Real.rpow_nonneg hs.1.le _) (hf₀_nn s)))
        (mul_nonneg (div_nonneg zero_le_one h1α.le)
          (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
            div_nonneg (hf₀_nn s) (hr.1.trans hs.1).le))
    linarith [(ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hcomb]

/-- Unconditional Caputo comparison on $(0, T]$ via `derivWithin` of `caputoPrimitive`. -/
theorem derivWithin_caputoPrimitive_Ioc_nonneg_of_first_zero {α T t₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {x : ℝ → ℝ} (hx_cont : ContinuousOn x (Icc 0 T))
    (ht₁ : t₁ ∈ Ioc 0 T) (hx_t₁ : x t₁ = 0) (hx_neg : ∀ t ∈ Ico 0 t₁, x t < 0)
    (hdiff : CaputoDifferentiableWithinAt α x (Ioc 0 T) t₁) :
    0 ≤ derivWithin (caputoPrimitive α x) (Ioc 0 T) t₁ :=
  hasCaputoDerivWithinAt_Ioc_nonneg_of_first_zero hα0 hα1
    (hx_cont.mono (Icc_subset_Icc_right ht₁.2)) ht₁.1 hx_t₁ hx_neg
    (hasCaputoDerivWithinAt_iff.mpr
      ((caputoDifferentiableWithinAt_iff.mp hdiff).hasDerivWithinAt.mono
        (Ioc_subset_Ioc_right ht₁.2)))

/-- Pointwise unconditional Caputo first-zero-crossing comparison at $t_1 > 0$. -/
theorem caputoDeriv_nonneg_of_first_zero_at {α t₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {x : ℝ → ℝ} (hx_cont : ContinuousOn x (Icc 0 t₁))
    (ht₁ : 0 < t₁) (hx_t₁ : x t₁ = 0) (hx_neg : ∀ t ∈ Ico 0 t₁, x t < 0)
    (hdiff : CaputoDifferentiableAt α x t₁) : 0 ≤ caputoDeriv α x t₁ :=
  hasCaputoDerivWithinAt_Ioc_nonneg_of_first_zero hα0 hα1 hx_cont ht₁ hx_t₁ hx_neg
    (hasCaputoDerivWithinAt_iff.mpr
      ((hasCaputoDerivAt_iff.mp hdiff.hasCaputoDerivAt).mono fun _ hs ↦ hs.1.le))

/-- Unconditional Caputo first-zero-crossing comparison principle on $[0, T]$: if
$\alpha \in (0, 1]$, $x$ is continuous on $[0, T]$, ${}^C D_{0^+}^\alpha x$ exists on $(0, T]$, and
$t_1 \in (0, T]$ satisfies $x(t_1) = 0$ and $x(t) < 0$ on $[0, t_1)$, then
$0 \le ({}^C D_{0^+}^\alpha x)(t_1)$. -/
theorem caputoDeriv_nonneg_of_first_zero {α T t₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {x : ℝ → ℝ} (hx_cont : ContinuousOn x (Icc 0 T))
    (hdiff : ∀ t ∈ Ioc 0 T, CaputoDifferentiableAt α x t)
    (ht₁ : t₁ ∈ Ioc 0 T) (hx_t₁ : x t₁ = 0) (hx_neg : ∀ t ∈ Ico 0 t₁, x t < 0) :
    0 ≤ caputoDeriv α x t₁ :=
  caputoDeriv_nonneg_of_first_zero_at hα0 hα1 (hx_cont.mono (Icc_subset_Icc_right ht₁.2))
    ht₁.1 hx_t₁ hx_neg (hdiff t₁ ht₁)

/-! ### 3. Multi-Delay and Single-Delay Generalized Fractional Halanay Inequalities -/

private lemma mittagLefflerOne_neg_mul_anti {α μ a b : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.mittagLefflerOne α (-μ * b ^ α) ≤ Real.mittagLefflerOne α (-μ * a ^ α) := by
  have hanti := Real.antitoneOn_mittagLeffler_neg hα0 hα1 hα1
    (mem_Ici.mpr (mul_nonneg hμ (Real.rpow_nonneg ha α)))
    (mem_Ici.mpr (mul_nonneg hμ (Real.rpow_nonneg (ha.trans hab) α)))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hα0.le) hμ)
  simpa [neg_mul, ← Real.mittagLefflerOne_def] using hanti

private lemma delayed_sSup_bound {α τ w₀ M ε μ t₁ bk qk : ℝ} {w : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hw₀_nn : 0 ≤ w₀) (hMε_pos : 0 < M + ε) (hε : 0 < ε)
    (hμ_pos : 0 < μ) (ht₁_pos : 0 < t₁) (hbk : 0 ≤ bk) (hqk : qk ∈ Icc 0 τ)
    (hw_le_M : ∀ s ∈ Icc (-τ) 0, w s ≤ M)
    (hz_le_Icc : ∀ s ∈ Icc 0 t₁, w s ≤ w₀ + (M + ε) * Real.mittagLefflerOne α (-μ * s ^ α)) :
    bk * sSup (w '' Icc (t₁ - qk) t₁) ≤
      bk * w₀ + (M + ε) * Real.mittagLefflerOne α (-μ * t₁ ^ α) *
        (bk / Real.mittagLefflerOne α (-μ * qk ^ α)) := by
  have hEq_pos : 0 < Real.mittagLefflerOne α (-μ * qk ^ α) := mittagLefflerOne_pos_all hα0 hα1 _
  have hIcc_ne : (w '' Icc (t₁ - qk) t₁).Nonempty := ⟨w t₁, t₁, ⟨sub_le_self t₁ hqk.1, le_rfl⟩, rfl⟩
  rcases le_or_gt t₁ qk with hle_q | hlt_q
  · have hsup_le : sSup (w '' Icc (t₁ - qk) t₁) ≤ w₀ + (M + ε) := by
      refine csSup_le hIcc_ne ?_; rintro _ ⟨s, hs, rfl⟩
      rcases le_or_gt s 0 with hs0 | hs0
      · linarith [hw_le_M s ⟨by linarith [hs.1, hqk.2], hs0⟩]
      · have hEs_le : Real.mittagLefflerOne α (-μ * s ^ α) ≤ 1 := by
          simpa [Real.zero_rpow hα0.ne'] using
            mittagLefflerOne_neg_mul_anti hα0 hα1 hμ_pos.le le_rfl hs0.le
        nlinarith [hz_le_Icc s ⟨hs0.le, hs.2⟩]
    have h1_le : 1 ≤
        Real.mittagLefflerOne α (-μ * t₁ ^ α) / Real.mittagLefflerOne α (-μ * qk ^ α) :=
      (one_le_div hEq_pos).mpr (mittagLefflerOne_neg_mul_anti hα0 hα1 hμ_pos.le ht₁_pos.le hle_q)
    calc bk * sSup (w '' Icc (t₁ - qk) t₁)
        ≤ bk * (w₀ + (M + ε)) := mul_le_mul_of_nonneg_left hsup_le hbk
      _ = bk * w₀ + (M + ε) * bk * 1 := by ring
      _ ≤ bk * w₀ + (M + ε) * bk *
          (Real.mittagLefflerOne α (-μ * t₁ ^ α) / Real.mittagLefflerOne α (-μ * qk ^ α)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left h1_le (mul_nonneg hMε_pos.le hbk))
      _ = bk * w₀ + (M + ε) * Real.mittagLefflerOne α (-μ * t₁ ^ α) *
          (bk / Real.mittagLefflerOne α (-μ * qk ^ α)) := by ring
  · let E_lag : ℝ := Real.mittagLefflerOne α (-μ * (t₁ - qk) ^ α)
    have hlag_pos : 0 < t₁ - qk := sub_pos.mpr hlt_q
    have hsup_le : sSup (w '' Icc (t₁ - qk) t₁) ≤ w₀ + (M + ε) * E_lag := by
      refine csSup_le hIcc_ne ?_; rintro _ ⟨s, hs, rfl⟩
      have hs_nn : 0 ≤ s := hlag_pos.le.trans hs.1
      nlinarith [hz_le_Icc s ⟨hs_nn, hs.2⟩,
        mittagLefflerOne_neg_mul_anti hα0 hα1 hμ_pos.le hlag_pos.le hs.1]
    have hlag_le : E_lag ≤
        Real.mittagLefflerOne α (-μ * t₁ ^ α) / Real.mittagLefflerOne α (-μ * qk ^ α) :=
      (le_div_iff₀ hEq_pos).mpr (by
        simpa [E_lag, sub_add_cancel] using
          mittagLefflerOne_subsemigroup hα0 hα1 hμ_pos hlag_pos.le hqk.1)
    calc bk * sSup (w '' Icc (t₁ - qk) t₁)
        ≤ bk * (w₀ + (M + ε) * E_lag) := mul_le_mul_of_nonneg_left hsup_le hbk
      _ = bk * w₀ + (M + ε) * bk * E_lag := by ring
      _ ≤ bk * w₀ + (M + ε) * bk *
          (Real.mittagLefflerOne α (-μ * t₁ ^ α) / Real.mittagLefflerOne α (-μ * qk ^ α)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hlag_le (mul_nonneg hMε_pos.le hbk))
      _ = bk * w₀ + (M + ε) * Real.mittagLefflerOne α (-μ * t₁ ^ α) *
          (bk / Real.mittagLefflerOne α (-μ * qk ^ α)) := by ring

/-- **Multi-delay fractional Halanay subsolution comparison theorem**: for any $w_0 \ge 0$ with
$w_0 \big(\sum_{k=1}^m b_k(t) - a(t)\big) + c(t) \le 0$ on $(0, \infty)$ and any $\lambda > 0$
satisfying `halanayMultiCharFun α (a t) (b t) (q t) lam ≤ 0` on $[0, \infty)$,
$w(t) \le w_0 + \big(\sup_{s \in [-\tau, 0]} |\varphi(s)|\big) E_\alpha(-\lambda t^\alpha)$ for all
$t \ge 0$. -/
theorem halanay_fractional_multi_of_charFun_nonpos {α τ w₀ lam : ℝ} {m : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ) {w a c φ : ℝ → ℝ} {b q : ℝ → Fin m → ℝ}
    (hw_cont : ContinuousOn w (Ici (-τ))) (hw_diff : ∀ t > 0, CaputoDifferentiableAt α w t)
    (hb : ∀ t ≥ 0, ∀ k, 0 ≤ b t k) (hq : ∀ t ≥ 0, ∀ k, q t k ∈ Icc 0 τ)
    (hfde : ∀ t > 0, caputoDeriv α w t ≤
      -a t * w t + (∑ k : Fin m, b t k * sSup (w '' Icc (t - q t k) t)) + c t)
    (hw_init : ∀ s ∈ Icc (-τ) 0, w s = φ s) (hw₀_nn : 0 ≤ w₀)
    (hw₀_c : ∀ t > 0, w₀ * ((∑ k : Fin m, b t k) - a t) + c t ≤ 0) (hlam : 0 < lam)
    (hchar : ∀ t ≥ 0, halanayMultiCharFun α (a t) (b t) (q t) lam ≤ 0) :
    ∀ t ≥ 0, w t ≤ w₀ +
      sSup ((fun s ↦ |φ s|) '' Icc (-τ) 0) * Real.mittagLefflerOne α (-lam * t ^ α) := by
  let M : ℝ := sSup ((fun s ↦ |φ s|) '' Icc (-τ) 0)
  have hφ_cont : ContinuousOn φ (Icc (-τ) 0) :=
    (hw_cont.mono Icc_subset_Ici_self).congr fun s hs ↦ (hw_init s hs).symm
  have hS_bdd : BddAbove ((fun s ↦ |φ s|) '' Icc (-τ) 0) :=
    (isCompact_Icc.image_of_continuousOn hφ_cont.abs).bddAbove
  have hle_M : ∀ s ∈ Icc (-τ) 0, |φ s| ≤ M := fun s hs ↦ le_csSup hS_bdd ⟨s, hs, rfl⟩
  have hM_nn : 0 ≤ M := (abs_nonneg (φ 0)).trans (hle_M 0 ⟨by linarith, le_rfl⟩)
  have hw_le_M : ∀ s ∈ Icc (-τ) 0, w s ≤ M := fun s hs ↦ by
    rw [hw_init s hs]; exact (le_abs_self (φ s)).trans (hle_M s hs)
  have hstrict : ∀ ε ∈ Ioo 0 lam, ∀ t ≥ 0,
      w t < w₀ + (M + ε) * Real.mittagLefflerOne α (-(lam - ε) * t ^ α) := by
    intro ε hε; by_contra hnot; push Not at hnot
    obtain ⟨T, hT_nn, hzT_raw⟩ := hnot
    let μ : ℝ := lam - ε
    have hμ_pos : 0 < μ := sub_pos.mpr hε.2
    let E : ℝ → ℝ := fun s ↦ Real.mittagLefflerOne α (-μ * s ^ α)
    let z : ℝ → ℝ := fun s ↦ w s - w₀ - (M + ε) * E s
    have hz0 : z 0 < 0 := by
      dsimp only [z, E]; rw [Real.zero_rpow hα0.ne', mul_zero, Real.mittagLefflerOne_zero, mul_one]
      linarith [hw_le_M 0 ⟨by linarith, le_rfl⟩, hε.1]
    have hzT : 0 ≤ z T := by dsimp only [z, E, μ]; linarith
    have hT_pos : 0 < T := lt_of_le_of_ne hT_nn fun h0 ↦ by rw [← h0] at hzT; linarith
    have hw_cont0 : ContinuousOn w (Ici 0) := hw_cont.mono (Ici_subset_Ici.mpr (by linarith))
    have hE_cont : ContinuousOn E (Ici 0) := continuousOn_mittagLefflerOne_rpow hα0 (-μ)
    have hz_cont : ContinuousOn z (Ici 0) :=
      (hw_cont0.sub continuousOn_const).sub (continuousOn_const.mul hE_cont)
    let z_ext : ℝ → ℝ := fun s ↦ z (max 0 s)
    let K : Set ℝ := Icc 0 T ∩ z_ext ⁻¹' Ici 0
    have hK_closed : IsClosed K := isClosed_Icc.inter (isClosed_Ici.preimage
      (hz_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left 0 _))
    have hK_ne : K.Nonempty :=
      ⟨T, ⟨hT_pos.le, le_rfl⟩, by simp [z_ext, max_eq_right hT_pos.le, hzT]⟩
    have hK_bdd : BddBelow K := ⟨0, fun s hs ↦ hs.1.1⟩
    let t₁ : ℝ := sInf K
    have ht₁_mem : t₁ ∈ K := hK_closed.csInf_mem hK_ne hK_bdd
    have hzt₁_nn : 0 ≤ z t₁ := by
      have h := ht₁_mem.2; simp only [mem_preimage, mem_Ici, z_ext, max_eq_right ht₁_mem.1.1] at h
      exact h
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by rw [← h0] at hzt₁_nn; linarith
    have hz_neg : ∀ s ∈ Ico 0 t₁, z s < 0 := fun s hs ↦ by
      by_contra hge; push Not at hge
      have hs_K : s ∈ K :=
        ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, by simp [z_ext, max_eq_right hs.1, hge]⟩
      linarith [csInf_le hK_bdd hs_K, hs.2]
    have hzt₁_zero : z t₁ = 0 := by
      refine le_antisymm ?_ hzt₁_nn
      have hne : (𝓝[Ioo 0 t₁] t₁).NeBot := by
        rw [show Ioo (0 : ℝ) t₁ = Ioi 0 ∩ Iio t₁ from rfl,
          nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds ht₁_pos))]
        exact nhdsLT_neBot t₁
      exact le_of_tendsto ((hz_cont t₁ ht₁_pos.le).mono fun s (hs : s ∈ Ioo 0 t₁) ↦ hs.1.le)
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦
          (hz_neg s ⟨hs.1.le, hs.2⟩).le))
    have hz_le_Icc : ∀ s ∈ Icc 0 t₁, w s ≤ w₀ + (M + ε) * E s := fun s hs ↦ by
      rcases hs.2.eq_or_lt with rfl | hlt
      · dsimp only [z] at hzt₁_zero; linarith
      · have h := hz_neg s ⟨hs.1, hlt⟩; dsimp only [z] at h; linarith
    have hz_hasDeriv : HasCaputoDerivAt α z (caputoDeriv α w t₁ + (M + ε) * μ * E t₁) t₁ :=
      ((((hw_diff t₁ ht₁_pos).hasCaputoDerivAt.sub hα1 hw_cont0 continuousOn_const
        (hasCaputoDerivAt_const α w₀ t₁)).sub hα1 (hw_cont0.sub continuousOn_const)
        (continuousOn_const.mul hE_cont)
        ((hasCaputoDerivAt_mittagLefflerOne_rpow hα0 hα1 (-μ) ht₁_pos.le).const_mul
          (M + ε))).congr_deriv (by dsimp only [E]; ring))
    have hz_deriv_nn : 0 ≤ caputoDeriv α w t₁ + (M + ε) * μ * E t₁ := by
      rw [← hz_hasDeriv.caputoDeriv ht₁_pos.le]
      exact caputoDeriv_nonneg_of_first_zero_at hα0 hα1 (hz_cont.mono Icc_subset_Ici_self)
        ht₁_pos hzt₁_zero hz_neg hz_hasDeriv.caputoDifferentiableAt
    have hMε_pos : 0 < M + ε := by linarith [hε.1]
    have hsum_le : (∑ k : Fin m, b t₁ k * sSup (w '' Icc (t₁ - q t₁ k) t₁)) ≤
        w₀ * (∑ k : Fin m, b t₁ k) + (M + ε) * E t₁ *
          (∑ k : Fin m, b t₁ k / Real.mittagLefflerOne α (-μ * (q t₁ k) ^ α)) := by
      calc (∑ k : Fin m, b t₁ k * sSup (w '' Icc (t₁ - q t₁ k) t₁))
          ≤ ∑ k : Fin m, (b t₁ k * w₀ +
              (M + ε) * E t₁ * (b t₁ k / Real.mittagLefflerOne α (-μ * (q t₁ k) ^ α))) :=
            Finset.sum_le_sum fun k _ ↦ delayed_sSup_bound hα0 hα1 hw₀_nn hMε_pos hε.1 hμ_pos
              ht₁_pos (hb t₁ ht₁_pos.le k) (hq t₁ ht₁_pos.le k) hw_le_M hz_le_Icc
        _ = w₀ * (∑ k : Fin m, b t₁ k) + (M + ε) * E t₁ *
              (∑ k : Fin m, b t₁ k / Real.mittagLefflerOne α (-μ * (q t₁ k) ^ α)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm w₀, ← Finset.mul_sum]
    have hchar_lt : halanayMultiCharFun α (a t₁) (b t₁) (q t₁) μ < 0 :=
      (strictMonoOn_halanayMultiCharFun hα0 hα1 (a t₁) (hb t₁ ht₁_pos.le)
        (fun k ↦ (hq t₁ ht₁_pos.le k).1) (mem_Ici.mpr hμ_pos.le) (mem_Ici.mpr hlam.le)
        (sub_lt_self lam hε.1)).trans_le (hchar t₁ ht₁_pos.le)
    have hprod_neg : (M + ε) * E t₁ * halanayMultiCharFun α (a t₁) (b t₁) (q t₁) μ < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hMε_pos (mittagLefflerOne_pos_all hα0 hα1 _)) hchar_lt
    have hfde_t₁ := hfde t₁ ht₁_pos
    have hwt₁_eq : w t₁ = w₀ + (M + ε) * E t₁ := by dsimp only [z] at hzt₁_zero; linarith
    rw [hwt₁_eq] at hfde_t₁; rw [halanayMultiCharFun_def] at hprod_neg
    linarith [hw₀_c t₁ ht₁_pos]
  intro t ht
  let G : ℝ → ℝ := fun ε ↦ w₀ + (M + ε) * Real.mittagLefflerOne α (-(lam - ε) * t ^ α)
  have hG_cont : Continuous G :=
    continuous_const.add ((continuous_const.add continuous_id).mul
      ((Real.contDiff_mittagLefflerOne hα0).continuous.comp
        (((continuous_const.sub continuous_id).neg).mul continuous_const)))
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  rw [show w₀ + M * Real.mittagLefflerOne α (-lam * t ^ α) = G 0 by simp [G]]
  exact ge_of_tendsto (hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.mem_of_superset (Ioo_mem_nhdsGT hlam) fun ε hε ↦ (hstrict ε hε t ht).le)

private lemma halanayMultiCharFun_uniformRate_nonpos {α τ : ℝ} {m : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {a : ℝ → ℝ} {b q : ℝ → Fin m → ℝ}
    (hb : ∀ t ≥ 0, ∀ k, 0 ≤ b t k) (hq : ∀ t ≥ 0, ∀ k, q t k ∈ Icc 0 τ)
    (hhab : ∀ t ≥ 0, ∑ k, b t k < a t) (hlam_pos : 0 < halanayMultiUniformRate α a b q) :
    ∀ t ≥ 0, halanayMultiCharFun α (a t) (b t) (q t) (halanayMultiUniformRate α a b q) ≤ 0 :=
  fun t ht ↦ (halanayMultiCharFun_le_zero_iff hα0 hα1 (hb t ht) (fun k ↦ (hq t ht k).1)
    (hhab t ht) hlam_pos.le).mpr
    (halanayMultiUniformRate_le_pointwiseRoot hα0 hα1 hb (fun s hs k ↦ (hq s hs k).1) hhab ht)

/-- **Multi-delay generalized fractional Halanay inequality under bounded damping**: when $a$ is
bounded above on $[0, \infty)$ and $a(t) - \sum_{k=1}^m b_k(t) \ge \sigma > 0$, we have
$w_0 = c^* / \sigma \ge 0$, $\lambda^* = \mathrm{halanayMultiUniformRate}\,\alpha\,a\,b\,q > 0$,
and $w(t) \le (c^* / \sigma) + \big(\sup_{s \in [-\tau, 0]} |\varphi(s)|\big)
E_\alpha(-\lambda^* t^\alpha)$ for all $t \ge 0$. -/
theorem halanay_fractional_multi_c1 {α τ σ cStar : ℝ} {m : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ) (hσ : 0 < σ)
    {w a c φ : ℝ → ℝ} {b q : ℝ → Fin m → ℝ}
    (hw_cont : ContinuousOn w (Ici (-τ))) (hw_diff : ∀ t > 0, CaputoDifferentiableAt α w t)
    (hb : ∀ t ≥ 0, ∀ k, 0 ≤ b t k) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (hq : ∀ t ≥ 0, ∀ k, q t k ∈ Icc 0 τ)
    (hfde : ∀ t > 0, caputoDeriv α w t ≤
      -a t * w t + (∑ k : Fin m, b t k * sSup (w '' Icc (t - q t k) t)) + c t)
    (hw_init : ∀ s ∈ Icc (-τ) 0, w s = φ s) (hc_lub : IsLUB (c '' Ici 0) cStar)
    (ha_bdd : BddAbove (a '' Ici 0)) (hab : ∀ t ≥ 0, σ ≤ a t - ∑ k, b t k) :
    0 ≤ cStar / σ ∧ 0 < halanayMultiUniformRate α a b q ∧
      ∀ t ≥ 0, w t ≤ cStar / σ + sSup ((fun s ↦ |φ s|) '' Icc (-τ) 0) *
        Real.mittagLefflerOne α (-halanayMultiUniformRate α a b q * t ^ α) := by
  have hw₀_nn : 0 ≤ cStar / σ := div_nonneg ((hc 0 le_rfl).trans (hc_lub.1 ⟨0, le_rfl, rfl⟩)) hσ.le
  have hlam_pos := halanayMultiUniformRate_pos_c1 hα0 hα1 hτ.le hσ ha_bdd hb hq hab
  have hw₀_c : ∀ t > 0, (cStar / σ) * ((∑ k, b t k) - a t) + c t ≤ 0 := fun t ht ↦ by
    have hmul := mul_le_mul_of_nonneg_left (by linarith [hab t ht.le] : (∑ k, b t k) - a t ≤ -σ)
      hw₀_nn
    have hcancel : (cStar / σ) * (-σ) = -cStar := by field_simp [hσ.ne']
    linarith [hc_lub.1 ⟨t, ht.le, rfl⟩]
  exact ⟨hw₀_nn, hlam_pos, halanay_fractional_multi_of_charFun_nonpos hα0 hα1 hτ hw_cont hw_diff
    hb hq hfde hw_init hw₀_nn hw₀_c hlam_pos
    (halanayMultiCharFun_uniformRate_nonpos hα0 hα1 hb hq
      (fun t ht ↦ by linarith [hab t ht]) hlam_pos)⟩

/-- **Multi-delay generalized fractional Halanay inequality under proportional damping**: when
$a(t) \ge a_0 > 0$ and $\big(\sum_{k=1}^m b_k(t)\big) / a(t) \le p < 1$, we have
$w_0 = c^* / ((1 - p) a_0) \ge 0$, $\lambda^* = \mathrm{halanayMultiUniformRate}\,\alpha\,a\,b\,q
> 0$, and $w(t) \le c^* / ((1 - p) a_0) + \big(\sup_{s \in [-\tau, 0]} |\varphi(s)|\big)
E_\alpha(-\lambda^* t^\alpha)$ for all $t \ge 0$. -/
theorem halanay_fractional_multi_c2 {α τ a₀ p cStar : ℝ} {m : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ) (ha₀ : 0 < a₀) (hp1 : p < 1)
    {w a c φ : ℝ → ℝ} {b q : ℝ → Fin m → ℝ}
    (hw_cont : ContinuousOn w (Ici (-τ))) (hw_diff : ∀ t > 0, CaputoDifferentiableAt α w t)
    (ha : ∀ t ≥ 0, a₀ ≤ a t) (hb : ∀ t ≥ 0, ∀ k, 0 ≤ b t k)
    (hc : ∀ t ≥ 0, 0 ≤ c t) (hq : ∀ t ≥ 0, ∀ k, q t k ∈ Icc 0 τ)
    (hfde : ∀ t > 0, caputoDeriv α w t ≤
      -a t * w t + (∑ k : Fin m, b t k * sSup (w '' Icc (t - q t k) t)) + c t)
    (hw_init : ∀ s ∈ Icc (-τ) 0, w s = φ s) (hc_lub : IsLUB (c '' Ici 0) cStar)
    (hba : ∀ t ≥ 0, (∑ k, b t k) / a t ≤ p) :
    0 ≤ cStar / ((1 - p) * a₀) ∧ 0 < halanayMultiUniformRate α a b q ∧
      ∀ t ≥ 0, w t ≤ cStar / ((1 - p) * a₀) + sSup ((fun s ↦ |φ s|) '' Icc (-τ) 0) *
        Real.mittagLefflerOne α (-halanayMultiUniformRate α a b q * t ^ α) := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hden_pos : 0 < (1 - p) * a₀ := mul_pos h1p_pos ha₀
  have hw₀_nn : 0 ≤ cStar / ((1 - p) * a₀) :=
    div_nonneg ((hc 0 le_rfl).trans (hc_lub.1 ⟨0, le_rfl, rfl⟩)) hden_pos.le
  have hlam_pos := halanayMultiUniformRate_pos_c2 hα0 hα1 ha₀ hp1 ha hb hq hba
  have hhab : ∀ t ≥ 0, ∑ k, b t k < a t := fun t ht ↦ by
    have hat : 0 < a t := ha₀.trans_le (ha t ht)
    nlinarith [(div_le_iff₀ hat).mp (hba t ht)]
  have hw₀_c : ∀ t > 0, (cStar / ((1 - p) * a₀)) * ((∑ k, b t k) - a t) + c t ≤ 0 := fun t ht ↦ by
    have hat : 0 < a t := ha₀.trans_le (ha t ht.le)
    have hBt : ∑ k, b t k ≤ p * a t := (div_le_iff₀ hat).mp (hba t ht.le)
    have hba_le : (∑ k, b t k) - a t ≤ -((1 - p) * a₀) := by
      linarith [mul_le_mul_of_nonneg_left (ha t ht.le) h1p_pos.le]
    have hmul := mul_le_mul_of_nonneg_left hba_le hw₀_nn
    have hcancel : (cStar / ((1 - p) * a₀)) * (-((1 - p) * a₀)) = -cStar := by
      field_simp [hden_pos.ne']
    linarith [hc_lub.1 ⟨t, ht.le, rfl⟩]
  exact ⟨hw₀_nn, hlam_pos, halanay_fractional_multi_of_charFun_nonpos hα0 hα1 hτ hw_cont hw_diff
    hb hq hfde hw_init hw₀_nn hw₀_c hlam_pos
    (halanayMultiCharFun_uniformRate_nonpos hα0 hα1 hb hq hhab hlam_pos)⟩

/-- **Multi-delay generalized fractional Halanay inequality** under either bounded damping or
proportional damping. -/
theorem halanay_fractional_multi {α τ cStar : ℝ} {m : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ) {w a c φ : ℝ → ℝ} {b q : ℝ → Fin m → ℝ}
    (hw_cont : ContinuousOn w (Ici (-τ))) (hw_diff : ∀ t > 0, CaputoDifferentiableAt α w t)
    (hb : ∀ t ≥ 0, ∀ k, 0 ≤ b t k) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (hq : ∀ t ≥ 0, ∀ k, q t k ∈ Icc 0 τ)
    (hfde : ∀ t > 0, caputoDeriv α w t ≤
      -a t * w t + (∑ k : Fin m, b t k * sSup (w '' Icc (t - q t k) t)) + c t)
    (hw_init : ∀ s ∈ Icc (-τ) 0, w s = φ s) (hc_lub : IsLUB (c '' Ici 0) cStar)
    (hcond : (∃ σ > 0, BddAbove (a '' Ici 0) ∧ ∀ t ≥ 0, σ ≤ a t - ∑ k, b t k) ∨
      (∃ a₀ > 0, ∃ p < 1, (∀ t ≥ 0, a₀ ≤ a t) ∧ ∀ t ≥ 0, (∑ k, b t k) / a t ≤ p)) :
    ∃ w₀ ≥ 0, ∃ lamStar > 0, ∀ t ≥ 0, w t ≤
      w₀ + sSup ((fun s ↦ |φ s|) '' Icc (-τ) 0) * Real.mittagLefflerOne α (-lamStar * t ^ α) := by
  rcases hcond with ⟨σ, hσ, ha_bdd, hab⟩ | ⟨a₀, ha₀, p, hp1, ha, hba⟩
  · obtain ⟨hw₀, hlam, hbound⟩ := halanay_fractional_multi_c1 hα0 hα1 hτ hσ hw_cont hw_diff
      hb hc hq hfde hw_init hc_lub ha_bdd hab
    exact ⟨cStar / σ, hw₀, halanayMultiUniformRate α a b q, hlam, hbound⟩
  · obtain ⟨hw₀, hlam, hbound⟩ := halanay_fractional_multi_c2 hα0 hα1 hτ ha₀ hp1 hw_cont hw_diff
      ha hb hc hq hfde hw_init hc_lub hba
    exact ⟨cStar / ((1 - p) * a₀), hw₀, halanayMultiUniformRate α a b q, hlam, hbound⟩

/-- **Single-delay fractional Halanay subsolution comparison theorem**: for any $w_0 \ge 0$ with
$w_0 (b(t) - a(t)) + c(t) \le 0$ on $(0, \infty)$ and any $\lambda > 0$ satisfying
`halanayCharFun α (a t) (b t) (q t) lam ≤ 0` on $[0, \infty)$,
$w(t) \le w_0 + \big(\sup_{s \in [-\tau, 0]} |\varphi(s)|\big) E_\alpha(-\lambda t^\alpha)$ for all
$t \ge 0$. -/
theorem halanay_fractional_of_charFun_nonpos {α τ w₀ lam : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ) {w a b c φ q : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Ici (-τ))) (hw_diff : ∀ t > 0, CaputoDifferentiableAt α w t)
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hq : ∀ t ≥ 0, q t ∈ Icc 0 τ)
    (hfde : ∀ t > 0, caputoDeriv α w t ≤ -a t * w t + b t * sSup (w '' Icc (t - q t) t) + c t)
    (hw_init : ∀ s ∈ Icc (-τ) 0, w s = φ s) (hw₀_nn : 0 ≤ w₀)
    (hw₀_c : ∀ t > 0, w₀ * (b t - a t) + c t ≤ 0) (hlam : 0 < lam)
    (hchar : ∀ t ≥ 0, halanayCharFun α (a t) (b t) (q t) lam ≤ 0) :
    ∀ t ≥ 0, w t ≤ w₀ +
      sSup ((fun s ↦ |φ s|) '' Icc (-τ) 0) * Real.mittagLefflerOne α (-lam * t ^ α) :=
  halanay_fractional_multi_of_charFun_nonpos (m := 1) hα0 hα1 hτ hw_cont hw_diff
    (b := fun t _ ↦ b t) (q := fun t _ ↦ q t)
    (fun t ht _ ↦ hb t ht) (fun t ht _ ↦ hq t ht)
    (fun t ht ↦ by simpa using hfde t ht) hw_init hw₀_nn
    (fun t ht ↦ by simpa using hw₀_c t ht) hlam
    (fun t ht ↦ by simpa [← halanayCharFun_eq_multi] using hchar t ht)

/-- **Homogeneous single-delay fractional Halanay subsolution comparison theorem**: when
${}^C D_{0^+}^\alpha w(t) \le -a(t) w(t) + b(t) \sup_{s \in [t - q(t), t]} w(s)$ for $t > 0$ and
`halanayCharFun α (a t) (b t) (q t) lam ≤ 0` on $[0, \infty)$ with $\lambda > 0$,
$w(t) \le \big(\sup_{s \in [-\tau, 0]} |\varphi(s)|\big) E_\alpha(-\lambda t^\alpha)$ for all
$t \ge 0$. -/
theorem halanay_fractional_homog_of_charFun_nonpos {α τ lam : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ) {w a b φ q : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Ici (-τ))) (hw_diff : ∀ t > 0, CaputoDifferentiableAt α w t)
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hq : ∀ t ≥ 0, q t ∈ Icc 0 τ)
    (hfde : ∀ t > 0, caputoDeriv α w t ≤ -a t * w t + b t * sSup (w '' Icc (t - q t) t))
    (hw_init : ∀ s ∈ Icc (-τ) 0, w s = φ s) (hlam : 0 < lam)
    (hchar : ∀ t ≥ 0, halanayCharFun α (a t) (b t) (q t) lam ≤ 0) :
    ∀ t ≥ 0, w t ≤
      sSup ((fun s ↦ |φ s|) '' Icc (-τ) 0) *
        Real.mittagLefflerOne α (-lam * t ^ α) := fun t ht ↦ by
  simpa using halanay_fractional_of_charFun_nonpos (w₀ := 0) (c := fun _ ↦ 0)
    hα0 hα1 hτ hw_cont hw_diff hb hq (fun s hs ↦ by simpa using hfde s hs)
    hw_init le_rfl (fun _ _ ↦ by simp) hlam hchar t ht

/-- **Single-delay generalized fractional Halanay inequality under bounded damping**: when $a$ is
bounded above on $[0, \infty)$ and $a(t) - b(t) \ge \sigma > 0$, we have $w_0 = c^* / \sigma \ge 0$,
$\lambda^* = \mathrm{halanayUniformRate}\,\alpha\,a\,b\,q > 0$, and
$w(t) \le (c^* / \sigma) + \big(\sup_{s \in [-\tau, 0]} |\varphi(s)|\big)
E_\alpha(-\lambda^* t^\alpha)$ for all $t \ge 0$. -/
theorem halanay_fractional_c1 {α τ σ cStar : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ) (hσ : 0 < σ) {w a b c φ q : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Ici (-τ))) (hw_diff : ∀ t > 0, CaputoDifferentiableAt α w t)
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t) (hq : ∀ t ≥ 0, q t ∈ Icc 0 τ)
    (hfde : ∀ t > 0, caputoDeriv α w t ≤ -a t * w t + b t * sSup (w '' Icc (t - q t) t) + c t)
    (hw_init : ∀ s ∈ Icc (-τ) 0, w s = φ s) (hc_lub : IsLUB (c '' Ici 0) cStar)
    (ha_bdd : BddAbove (a '' Ici 0)) (hab : ∀ t ≥ 0, σ ≤ a t - b t) :
    0 ≤ cStar / σ ∧ 0 < halanayUniformRate α a b q ∧
      ∀ t ≥ 0, w t ≤ cStar / σ + sSup ((fun s ↦ |φ s|) '' Icc (-τ) 0) *
        Real.mittagLefflerOne α (-halanayUniformRate α a b q * t ^ α) := by
  simpa only [halanayMultiUniformRate_fin_one] using
    halanay_fractional_multi_c1 (m := 1) hα0 hα1 hτ hσ hw_cont hw_diff
      (b := fun t _ ↦ b t) (q := fun t _ ↦ q t)
      (fun t ht _ ↦ hb t ht) hc (fun t ht _ ↦ hq t ht)
      (fun t ht ↦ by simpa using hfde t ht) hw_init hc_lub ha_bdd
      (fun t ht ↦ by simpa using hab t ht)

/-- **Single-delay generalized fractional Halanay inequality under proportional damping**: when
$a(t) \ge a_0 > 0$ and $b(t) / a(t) \le p < 1$, we have $w_0 = c^* / ((1 - p) a_0) \ge 0$,
$\lambda^* = \mathrm{halanayUniformRate}\,\alpha\,a\,b\,q > 0$, and
$w(t) \le c^* / ((1 - p) a_0) + \big(\sup_{s \in [-\tau, 0]} |\varphi(s)|\big)
E_\alpha(-\lambda^* t^\alpha)$ for all $t \ge 0$. -/
theorem halanay_fractional_c2 {α τ a₀ p cStar : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ) (ha₀ : 0 < a₀) (hp1 : p < 1)
    {w a b c φ q : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Ici (-τ))) (hw_diff : ∀ t > 0, CaputoDifferentiableAt α w t)
    (ha : ∀ t ≥ 0, a₀ ≤ a t) (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (hq : ∀ t ≥ 0, q t ∈ Icc 0 τ)
    (hfde : ∀ t > 0, caputoDeriv α w t ≤ -a t * w t + b t * sSup (w '' Icc (t - q t) t) + c t)
    (hw_init : ∀ s ∈ Icc (-τ) 0, w s = φ s) (hc_lub : IsLUB (c '' Ici 0) cStar)
    (hba : ∀ t ≥ 0, b t / a t ≤ p) :
    0 ≤ cStar / ((1 - p) * a₀) ∧ 0 < halanayUniformRate α a b q ∧
      ∀ t ≥ 0, w t ≤ cStar / ((1 - p) * a₀) + sSup ((fun s ↦ |φ s|) '' Icc (-τ) 0) *
        Real.mittagLefflerOne α (-halanayUniformRate α a b q * t ^ α) := by
  simpa only [halanayMultiUniformRate_fin_one] using
    halanay_fractional_multi_c2 (m := 1) hα0 hα1 hτ ha₀ hp1 hw_cont hw_diff ha
      (b := fun t _ ↦ b t) (q := fun t _ ↦ q t)
      (fun t ht _ ↦ hb t ht) hc (fun t ht _ ↦ hq t ht)
      (fun t ht ↦ by simpa using hfde t ht) hw_init hc_lub
      (fun t ht ↦ by simpa using hba t ht)

/-- **Single-delay generalized fractional Halanay inequality** under either bounded damping or
proportional damping. -/
theorem halanay_fractional {α τ cStar : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ) {w a b c φ q : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Ici (-τ))) (hw_diff : ∀ t > 0, CaputoDifferentiableAt α w t)
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hc : ∀ t ≥ 0, 0 ≤ c t) (hq : ∀ t ≥ 0, q t ∈ Icc 0 τ)
    (hfde : ∀ t > 0, caputoDeriv α w t ≤ -a t * w t + b t * sSup (w '' Icc (t - q t) t) + c t)
    (hw_init : ∀ s ∈ Icc (-τ) 0, w s = φ s) (hc_lub : IsLUB (c '' Ici 0) cStar)
    (hcond : (∃ σ > 0, BddAbove (a '' Ici 0) ∧ ∀ t ≥ 0, σ ≤ a t - b t) ∨
      (∃ a₀ > 0, ∃ p < 1, (∀ t ≥ 0, a₀ ≤ a t) ∧ ∀ t ≥ 0, b t / a t ≤ p)) :
    ∃ w₀ ≥ 0, ∃ lamStar > 0, ∀ t ≥ 0, w t ≤
      w₀ + sSup ((fun s ↦ |φ s|) '' Icc (-τ) 0) * Real.mittagLefflerOne α (-lamStar * t ^ α) := by
  rcases hcond with ⟨σ, hσ, ha_bdd, hab⟩ | ⟨a₀, ha₀, p, hp1, ha, hba⟩
  · obtain ⟨hw₀, hlam, hbound⟩ := halanay_fractional_c1 hα0 hα1 hτ hσ hw_cont hw_diff
      hb hc hq hfde hw_init hc_lub ha_bdd hab
    exact ⟨cStar / σ, hw₀, halanayUniformRate α a b q, hlam, hbound⟩
  · obtain ⟨hw₀, hlam, hbound⟩ := halanay_fractional_c2 hα0 hα1 hτ ha₀ hp1 hw_cont hw_diff
      ha hb hc hq hfde hw_init hc_lub hba
    exact ⟨cStar / ((1 - p) * a₀), hw₀, halanayUniformRate α a b q, hlam, hbound⟩

/-! ### 4. Boundary Witness for Zero Forcing (`w₀ = 0`) in the Multi-Delay Corollary -/

/-- Strictly positive witness (`α = 1`, `τ = 1`, `m = 1`, $w(t) = e^{-2t} > 0$,
$\varphi(s) = e^{-2s} > 0$, $a \equiv 2$, $b_1 \equiv 1$, $q_1 \equiv 1$, $c \equiv 0$) satisfying
every standing and local hypothesis of the multi-delay fractional Halanay system under both the
bounded-damping regime ($\sigma = 1$) and the proportional-damping regime ($a_0 = 2$, $p = 1 / 2$),
for which $c^* = \sup_{t \ge 0} c(t) = 0$ forces both explicit asymptotic offset ratios
$c^* / \sigma$ and $c^* / ((1 - p) a_0)$ to vanish, confirming that $0 \le w_0$ is sharp rather
than $0 < w_0$. -/
theorem coro_halanay_c_zero_w0_eq_zero :
    ∃ (α τ : ℝ) (m : ℕ) (w φ a c : ℝ → ℝ) (b q : ℝ → Fin m → ℝ) (σ a₀ p : ℝ),
      0 < m ∧ 0 < α ∧ α ≤ 1 ∧ 0 < τ ∧
      ContinuousOn w (Ici (-τ)) ∧ (∀ t ≥ -τ, 0 < w t) ∧
      (∀ t > 0, CaputoDifferentiableAt α w t) ∧
      ContinuousOn a (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ a t) ∧
      (∀ k : Fin m, ContinuousOn (fun t ↦ b t k) (Ici 0)) ∧ (∀ t ≥ 0, ∀ k, 0 ≤ b t k) ∧
      ContinuousOn c (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ c t) ∧
      ContinuousOn φ (Icc (-τ) 0) ∧ (∀ s ∈ Icc (-τ) 0, 0 < φ s) ∧
      (∀ k : Fin m, ContinuousOn (fun t ↦ q t k) (Ici 0)) ∧ (∀ t ≥ 0, ∀ k, q t k ∈ Icc 0 τ) ∧
      (∀ t > 0, caputoDeriv α w t ≤
        -a t * w t + (∑ k : Fin m, b t k * sSup (w '' Icc (t - q t k) t)) + c t) ∧
      (∀ s ∈ Icc (-τ) 0, w s = φ s) ∧
      (0 < σ ∧ BddAbove (a '' Ici 0) ∧ ∀ t ≥ 0, σ ≤ a t - ∑ k, b t k) ∧
      (0 < a₀ ∧ p < 1 ∧ (∀ t ≥ 0, a₀ ≤ a t) ∧ ∀ t ≥ 0, (∑ k, b t k) / a t ≤ p) ∧
      (∃ cStar : ℝ, IsLUB (c '' Ici 0) cStar) ∧
      ∀ cStar : ℝ, IsLUB (c '' Ici 0) cStar →
        cStar = 0 ∧ ¬ (0 < cStar / σ) ∧ ¬ (0 < cStar / ((1 - p) * a₀)) := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (-2 * t)
  refine ⟨1, 1, 1, w, w, fun _ ↦ 2, fun _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ 1, 1, 2, 1 / 2,
    Nat.zero_lt_one, zero_lt_one, le_rfl, zero_lt_one, ?_⟩
  have hw_cont : Continuous w := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hw_hasDeriv : ∀ t : ℝ, HasCaputoDerivAt 1 w (-2 * w t) t := fun t ↦ by
    rw [hasCaputoDerivAt_one_iff]
    have hd : HasDerivAt w (-2 * w t) t := by
      simpa [w, mul_comm] using ((hasDerivAt_id' t).const_mul (-2)).exp
    exact hd.hasDerivWithinAt
  have hc_img : ((fun _ : ℝ ↦ (0 : ℝ)) '' Ici (0 : ℝ)) = {(0 : ℝ)} :=
    Set.Nonempty.image_const (nonempty_Ici (a := (0 : ℝ))) 0
  refine ⟨hw_cont.continuousOn, fun t _ ↦ Real.exp_pos _,
    fun t _ ↦ (hw_hasDeriv t).caputoDifferentiableAt,
    continuousOn_const, fun _ _ ↦ by norm_num,
    fun _ ↦ continuousOn_const, fun _ _ _ ↦ zero_le_one,
    continuousOn_const, fun _ _ ↦ le_rfl,
    hw_cont.continuousOn, fun s _ ↦ Real.exp_pos _,
    fun _ ↦ continuousOn_const, fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩,
    fun t ht ↦ ?_, fun _ _ ↦ rfl,
    ⟨zero_lt_one, ⟨2, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩, fun _ _ ↦ by norm_num⟩,
    ⟨by norm_num, by norm_num, fun _ _ ↦ le_rfl, fun _ _ ↦ by norm_num⟩,
    ⟨0, by rw [hc_img]; exact isLUB_singleton⟩, fun cStar hLUB ↦ ?_⟩
  · rw [(hw_hasDeriv t).caputoDeriv ht.le, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, one_mul, add_zero]
    have hbdd : BddAbove (w '' Icc (t - 1) t) :=
      (isCompact_Icc.image_of_continuousOn hw_cont.continuousOn).bddAbove
    have hsup_nn : 0 ≤ sSup (w '' Icc (t - 1) t) :=
      (Real.exp_pos (-2 * t)).le.trans (le_csSup hbdd ⟨t, ⟨by linarith, le_rfl⟩, rfl⟩)
    linarith
  · rw [hc_img] at hLUB
    have hc0 : cStar = 0 := hLUB.unique isLUB_singleton
    subst hc0; norm_num

end Papers.arxiv_2410_09370
