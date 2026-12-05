module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Dong, Dongling Wang, "Mittag-Leffler
   stability of complete monotonicity-preserving schemes for time-dependent coefficients
   sub-diffusion equations", arXiv:2407.00893, https://arxiv.org/abs/2407.00893. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CaputoComparison

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Continuous Comparison Principles and Fractional Barrier Functions

Formalizes Lemma `\ref{lem-conti}` (continuous Caputo comparison principle) together with the
piecewise subsolution and supersolution barriers used in Theorem `\ref{t-nonli-f}` and
Lemma `\ref{l-c-decay}` of Wen Dong and Dongling Wang, *Mittag-Leffler stability of complete
monotonicity-preserving schemes for time-dependent coefficients sub-diffusion equations*,
arXiv:2407.00893, under standard Lean axioms.

## Main declarations
- `ae_restrict_Ioi_of_forall_Ioo`: global a.e. criterion on `(0, ∞)` from bounded `(0, T)`.
- `fractionalComparison_autonomous`, `fractionalComparison_on_nonneg`,
  `caputoDeriv_nonpos_of_nonneg_of_eq_zero`: Caputo comparison and sign at zero minima.
- `subBarrier`, `subBarrier_def`, `subBarrier_apply_le`, `subBarrier_apply_gt`, `subBarrier_zero`,
  `subBarrier_bounds`, `subBarrier_ac_and_deriv`, `subBarrier_caputoDeriv_of_lt`,
  `subBarrier_caputoDeriv_le_of_gt`: piecewise subsolution barrier and its Caputo estimates.
- `superBarrier`, `superBarrier_def`, `superBarrier_apply_le`, `superBarrier_apply_gt`,
  `superBarrier_zero`, `superBarrier_nonneg`, `superBarrier_upper_decay`,
  `superBarrier_ac_and_deriv`, `superBarrier_caputoDeriv_of_lt`,
  `superBarrier_caputoDeriv_ge_of_le_two`, `superBarrier_caputoDeriv_ge_of_two_lt`:
  piecewise supersolution barrier and its Caputo lower bounds.

## Source correspondence (`CM-preserving_final.tex`, Sections 1–2)
Lemma `\ref{lem-conti}`, and Parts I–II of the proof of Theorem `\ref{t-nonli-f}`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2407_00893

section ComparisonAndSign

private lemma ae_ne_volume (c : ℝ) : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ c := by
  rw [ae_iff]; simp

/-- Reduce an `a.e.` property on `volume.restrict (Ioi 0)` to `volume.restrict (Ioo 0 T)` for all
`T > 0`. -/
lemma ae_restrict_Ioi_of_forall_Ioo {P : ℝ → Prop}
    (h : ∀ T : ℝ, 0 < T → ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), P t) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)), P t := by
  rw [ae_iff, Measure.restrict_apply₀' measurableSet_Ioi.nullMeasurableSet]
  have hsub : {t : ℝ | ¬ P t} ∩ Ioi 0 =
      ⋃ n : ℕ, ({t : ℝ | ¬ P t} ∩ Ioo 0 ((n : ℝ) + 1)) := by
    ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ let ⟨n, hn⟩ := exists_nat_gt t; ⟨n, h1, h2, by linarith⟩,
      fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
  rw [hsub]; refine measure_iUnion_null fun n ↦ ?_
  have hn := h ((n : ℝ) + 1) (by positivity)
  rwa [ae_iff, Measure.restrict_apply₀' measurableSet_Ioo.nullMeasurableSet] at hn

/-- Autonomous continuous Caputo comparison principle on $[0, T]$. -/
theorem fractionalComparison_autonomous {α T : ℝ} {g : ℝ → ℝ} {u w : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hg : Monotone g)
    (hu : AbsolutelyContinuousOnInterval u 0 T) (hw : AbsolutelyContinuousOnInterval w 0 T)
    (h0 : u 0 ≤ w 0)
    (hsub : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      caputoDeriv α 0 (fun s ↦ u s - u 0) t + g (u t) ≤ 0)
    (hsup : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      0 ≤ caputoDeriv α 0 (fun s ↦ w s - w 0) t + g (w t)) :
    ∀ t ∈ Icc 0 T, u t ≤ w t := by
  refine caputoDeriv_comparison_autonomous hα0 hα1 hT hg hu hw h0 ?_
  filter_upwards [hsub, hsup] with t h1 h2; rw [caputoDeriv_sub_const] at h1 h2; exact h1.trans h2

/-- Global time-dependent Caputo comparison principle on $[0, \infty)$. -/
theorem fractionalComparison_on_nonneg {α : ℝ} {g : ℝ → ℝ → ℝ} {u w : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hg : ∀ t : ℝ, 0 < t → Monotone (g t))
    (hu : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval u 0 T)
    (hw : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval w 0 T) (h0 : u 0 ≤ w 0)
    (hsub : ∀ᵐ t ∂(volume.restrict (Ioi 0)), caputoDeriv α 0 u t + g t (u t) ≤ 0)
    (hsup : ∀ᵐ t ∂(volume.restrict (Ioi 0)), 0 ≤ caputoDeriv α 0 w t + g t (w t)) :
    ∀ t : ℝ, 0 ≤ t → u t ≤ w t := by
  intro t ht; let T : ℝ := max t 1
  exact caputoDeriv_comparison_on hα0 hα1 (lt_of_lt_of_le zero_lt_one (le_max_right t 1))
    (fun s hs ↦ hg s hs.1) (hu T (by positivity)) (hw T (by positivity)) h0
    (ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hsub)
    (ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hsup) t ⟨ht, le_max_left t 1⟩

/-- If $0 < \alpha < 1$, $t > 0$, $\varphi$ is AC and nonnegative on $[0, t]$, and
$\varphi(t) = 0$, then ${}^C D_{0^+}^\alpha \varphi(t) \le 0$. -/
theorem caputoDeriv_nonpos_of_nonneg_of_eq_zero {α t : ℝ} {φ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (hφ : AbsolutelyContinuousOnInterval φ 0 t)
    (hφ_nn : ∀ r ∈ Icc 0 t, 0 ≤ φ r) (hφ_t : φ t = 0) :
    caputoDeriv α 0 φ t ≤ 0 := by
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
  by_cases hint : IntegrableOn
      (fun s ↦ ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv φ s) (Ioo 0 t)
  · have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hint_mul : IntegrableOn
        (fun s ↦ Real.Gamma (1 - α) *
          ‖((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv φ s‖) (Ioo 0 t) :=
      hint.norm.const_mul (Real.Gamma (1 - α))
    have hnorm : IntegrableOn (fun s ↦ (t - s) ^ (-α) * |deriv φ s|) (Ioo 0 t) := by
      refine hint_mul.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
      dsimp only; rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
        show (1 - α) - 1 = -α by ring, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _),
        abs_of_pos hG, ← mul_assoc, mul_div_cancel₀ _ hG.ne']
    have happrox_le : ∀ n : ℕ,
        ∫ s in Ioo 0 t, (t - s + ((n : ℝ) + 1)⁻¹) ^ (-α) * deriv φ s ≤ 0 := fun n ↦ by
      let ε : ℝ := ((n : ℝ) + 1)⁻¹; let g : ℝ → ℝ := fun r ↦ (t - r + ε) ^ (-α)
      have hε : 0 < ε := by positivity
      have hg_cd : ContDiffOn ℝ 1 g (uIcc 0 t) := by
        rw [uIcc_of_le ht.le]
        exact ContDiffOn.rpow_const_of_ne ((contDiffOn_const.sub contDiffOn_id).add
          contDiffOn_const) fun r hr ↦ by dsimp; linarith [hr.2]
      have hibp := hg_cd.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hφ
      have hfirst_nn : 0 ≤ ∫ r in (0 : ℝ)..t, deriv g r * φ r := by
        rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_nonneg measurableSet_Ioo fun r hr ↦ ?_
        have hpos : 0 < t - r + ε := by linarith [hr.2]
        have hlin : HasDerivAt (fun x ↦ t - x + ε) (-1) r := by
          simpa using ((hasDerivAt_const r t).sub (hasDerivAt_id' r)).add_const ε
        rw [((hlin.rpow_const (Or.inl hpos.ne')).congr_deriv (by ring) :
          HasDerivAt g (α * (t - r + ε) ^ (-α - 1)) r).deriv]
        exact mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hpos.le _))
          (hφ_nn r (Ioo_subset_Icc_self hr))
      have hbd_le : g t * φ t - g 0 * φ 0 ≤ 0 := by
        rw [hφ_t, mul_zero, zero_sub]
        exact neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg (by linarith) _)
          (hφ_nn 0 ⟨le_rfl, ht.le⟩))
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]; linarith
    have hlim : Tendsto
        (fun n : ℕ ↦ ∫ s in Ioo 0 t, (t - s + ((n : ℝ) + 1)⁻¹) ^ (-α) * deriv φ s)
        atTop (𝓝 (∫ s in Ioo 0 t, (t - s) ^ (-α) * deriv φ s)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun s ↦ (t - s) ^ (-α) * |deriv φ s|)
        (fun _ ↦ (((measurable_const.sub measurable_id).add measurable_const).pow_const _
          ).aestronglyMeasurable.mul ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
            hφ.intervalIntegrable_deriv).aestronglyMeasurable) hnorm (fun n ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hs.2]) _)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2)
          (by linarith) (by linarith)) (abs_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hadd : Tendsto (fun n : ℕ ↦ t - s + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (t - s)) := by
          simpa only [add_zero, ← one_div] using
            (tendsto_const_nhds (x := t - s)).add tendsto_one_div_add_atTop_nhds_zero_nat
        exact ((Real.continuousAt_rpow_const _ _ (Or.inl (sub_pos.mpr hs.2).ne')).tendsto.comp
          hadd).mul_const _
    rw [show (∫ s in Ioo 0 t, ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv φ s) =
        (Real.Gamma (1 - α))⁻¹ * ∫ s in Ioo 0 t, (t - s) ^ (-α) * deriv φ s by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_eq_mul, show (1 - α) - 1 = -α by ring]; ring]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hG.le)
      (le_of_tendsto hlim (Eventually.of_forall happrox_le))
  · rw [IntegrableOn] at hint; rw [integral_undef hint]

end ComparisonAndSign

section Barriers

private lemma gamma_two_sub {α : ℝ} (hα1 : α < 1) :
    Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
  rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]

private lemma intervalIntegrable_rpow_sub_left {α a b t : ℝ} (hα1 : α < 1) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-α)) volume a b := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume (t - b) (t - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  simpa [sub_sub_cancel] using (h0.comp_sub_left t).symm

private lemma piecewise_ac_and_deriv {f₁ f₂ f₁' f₂' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h1_int : IntervalIntegrable f₁' volume 0 c)
    (h1_ftc : ∀ t : ℝ, 0 ≤ t → t ≤ c → f₁ t = f₁ 0 + ∫ s in (0 : ℝ)..t, f₁' s)
    (h2_cont : ∀ T : ℝ, c ≤ T → ContinuousOn f₂' (Icc c T))
    (h2_deriv : ∀ s : ℝ, 0 < s → HasDerivAt f₂ (f₂' s) s) (hmatch : f₁ c = f₂ c) :
    let f : ℝ → ℝ := fun t ↦ if t ≤ c then f₁ t else f₂ t
    (∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval f 0 T) ∧
    (∀ s : ℝ, c < s → deriv f s = f₂' s) := by
  intro f; let f' : ℝ → ℝ := fun s ↦ if s ≤ c then f₁' s else f₂' s
  have hf'_int : ∀ T : ℝ, 0 < T → IntervalIntegrable f' volume 0 T := fun T hT ↦ by
    have hpart1 : IntervalIntegrable f' volume 0 (min c T) :=
      (h1_int.mono_set (by rw [uIcc_of_le (le_min hc.le hT.le), uIcc_of_le hc.le]; exact
        Icc_subset_Icc_right (min_le_left c T))).congr fun s hs ↦ by
          rw [uIoc_of_le (le_min hc.le hT.le)] at hs; simp [f', hs.2.trans (min_le_left c T)]
    rcases le_or_gt T c with hTc | hcT
    · simpa [min_eq_right hTc] using hpart1
    · rw [min_eq_left hcT.le] at hpart1
      exact hpart1.trans (((h2_cont T hcT.le).intervalIntegrable_of_Icc hcT.le).congr
        fun s hs ↦ by rw [uIoc_of_le hcT.le] at hs; simp [f', not_le.mpr hs.1])
  have hftc : ∀ t : ℝ, 0 ≤ t → f t = f₁ 0 + ∫ s in (0 : ℝ)..t, f' s := fun t ht ↦ by
    rcases le_or_gt t c with htc | hct
    · rw [show ∫ s in (0 : ℝ)..t, f' s = ∫ s in (0 : ℝ)..t, f₁' s from
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht] at hs; simp [f', hs.2.trans htc], ← h1_ftc t ht htc]; simp [f, htc]
    · have hpart2 : IntervalIntegrable f' volume c t :=
        ((h2_cont t hct.le).intervalIntegrable_of_Icc hct.le).congr fun s hs ↦ by
          rw [uIoc_of_le hct.le] at hs; simp [f', not_le.mpr hs.1]
      have h1 : ∫ s in (0 : ℝ)..c, f' s = f₁ c - f₁ 0 := by
        rw [show ∫ s in (0 : ℝ)..c, f' s = ∫ s in (0 : ℝ)..c, f₁' s from
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hc.le] at hs; simp [f', hs.2]]
        linarith [h1_ftc c hc.le le_rfl]
      have h2_ae : ∫ s in c..t, f' s = ∫ s in c..t, f₂' s := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_ne_volume c] with s hs_ne hs_mem
        rw [uIoc_of_le hct.le] at hs_mem
        simp [f', not_le.mpr hs_mem.1]
      have h2 : ∫ s in c..t, f' s = f₂ t - f₂ c := by
        rw [h2_ae]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ h2_deriv s (hc.trans_le (uIcc_of_le hct.le ▸ hs).1))
          ((h2_cont t hct.le).intervalIntegrable_of_Icc hct.le)
      rw [show f t = f₂ t by simp [f, not_le.mpr hct],
        ← intervalIntegral.integral_add_adjacent_intervals (hf'_int c hc) hpart2, h1, h2, hmatch]
      ring
  refine ⟨fun T hT ↦ (contDiffOn_const.absolutelyContinuousOnInterval.add
      ((hf'_int T hT).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
      fun t ht ↦ (hftc t (uIcc_of_le hT.le ▸ ht).1).symm, fun s hs ↦ ?_⟩
  have hev : f =ᶠ[𝓝 s] f₂ := by filter_upwards [Ioi_mem_nhds hs] with r hr; simp [f, not_le.mpr hr]
  rw [hev.deriv_eq, (h2_deriv s (hc.trans hs)).deriv]

/-- Piecewise continuous subsolution barrier switching at `ε` from `a₀ - c₁ t^p` to
`(a₀ - c₁ ε^p) ε^q t^{-q}`. -/
noncomputable def subBarrier (a₀ c₁ ε p q t : ℝ) : ℝ :=
  if t ≤ ε then a₀ - c₁ * t ^ p else (a₀ - c₁ * ε ^ p) * ε ^ q * t ^ (-q)

/-- Definitional expansion of `subBarrier`. -/
lemma subBarrier_def (a₀ c₁ ε p q : ℝ) :
    subBarrier a₀ c₁ ε p q = fun t ↦
      if t ≤ ε then a₀ - c₁ * t ^ p else (a₀ - c₁ * ε ^ p) * ε ^ q * t ^ (-q) := rfl

/-- Evaluation of `subBarrier` for `t ≤ ε`. -/
lemma subBarrier_apply_le {a₀ c₁ ε p q t : ℝ} (ht : t ≤ ε) :
    subBarrier a₀ c₁ ε p q t = a₀ - c₁ * t ^ p := by simp only [subBarrier, ht, ↓reduceIte]

/-- Evaluation of `subBarrier` for `ε < t`. -/
lemma subBarrier_apply_gt {a₀ c₁ ε p q t : ℝ} (ht : ε < t) :
    subBarrier a₀ c₁ ε p q t = (a₀ - c₁ * ε ^ p) * ε ^ q * t ^ (-q) := by
  simp only [subBarrier, not_le.mpr ht, ↓reduceIte]

private noncomputable def subBarrierDeriv (a₀ c₁ ε p q s : ℝ) : ℝ :=
  if s ≤ ε then -(c₁ * p) * s ^ (p - 1) else -((a₀ - c₁ * ε ^ p) * ε ^ q * q) * s ^ (-q - 1)

/-- Initial value of `subBarrier` at `t = 0`. -/
lemma subBarrier_zero {a₀ c₁ ε p q : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    subBarrier a₀ c₁ ε p q 0 = a₀ := by
  rw [subBarrier_apply_le hε.le, Real.zero_rpow hp.ne', mul_zero, sub_zero]

/-- Positivity, upper bound, and algebraic lower decay bound for `subBarrier`. -/
lemma subBarrier_bounds {a₀ c₁ ε p q : ℝ} (hc₁ : 0 ≤ c₁) (hε : 0 < ε) (hp : 0 < p)
    (hq : 0 < q) (hrem : 0 < a₀ - c₁ * ε ^ p) :
    (∀ t : ℝ, 0 ≤ t → 0 < subBarrier a₀ c₁ ε p q t ∧ subBarrier a₀ c₁ ε p q t ≤ a₀) ∧
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 0 ≤ t → C₁ / (1 + t ^ q) ≤ subBarrier a₀ c₁ ε p q t) := by
  let b := a₀ - c₁ * ε ^ p; let C₁ : ℝ := min b (b * ε ^ q)
  refine ⟨fun t ht ↦ ?_,
    ⟨C₁, lt_min hrem (mul_pos hrem (Real.rpow_pos_of_pos hε q)), fun t ht ↦ ?_⟩⟩
  · rcases le_or_gt t ε with hte | hte
    · rw [subBarrier_apply_le hte]
      exact ⟨by nlinarith [Real.rpow_le_rpow ht hte hp.le], by nlinarith [Real.rpow_nonneg ht p]⟩
    · rw [subBarrier_apply_gt hte]
      have ht_pos : 0 < t := hε.trans hte
      have hmul := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hε hte.le (by linarith : -q ≤ 0))
        (mul_nonneg hrem.le (Real.rpow_nonneg hε.le q))
      have hεq : (a₀ - c₁ * ε ^ p) * ε ^ q * ε ^ (-q) = a₀ - c₁ * ε ^ p := by
        rw [mul_assoc, ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero, mul_one]
      have hmul' : (a₀ - c₁ * ε ^ p) * ε ^ q * t ^ (-q) ≤ a₀ - c₁ * ε ^ p := by
        nlinarith [hmul, hεq]
      exact ⟨mul_pos (mul_pos hrem (Real.rpow_pos_of_pos hε q)) (Real.rpow_pos_of_pos ht_pos (-q)),
        by nlinarith [Real.rpow_nonneg hε.le p]⟩
  · rw [div_le_iff₀ (by have := Real.rpow_nonneg ht q; linarith)]
    rcases le_or_gt t ε with hte | hte
    · rw [subBarrier_apply_le hte]
      have h1 : C₁ ≤ b := min_le_left _ _
      have h3 : b ≤ a₀ - c₁ * t ^ p := by nlinarith [Real.rpow_le_rpow ht hte hp.le]
      exact (by nlinarith : C₁ ≤ (a₀ - c₁ * t ^ p) * 1).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg ht q)) (by linarith))
    · rw [subBarrier_apply_gt hte]
      have ht_pos : 0 < t := hε.trans hte
      have h1 : C₁ ≤ b * ε ^ q := min_le_right _ _
      rw [show b * ε ^ q * t ^ (-q) * (1 + t ^ q) =
          b * ε ^ q * t ^ (-q) + b * ε ^ q * (t ^ (-q) * t ^ q) by ring,
        ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      linarith [mul_nonneg (mul_nonneg hrem.le (Real.rpow_nonneg hε.le q))
        (Real.rpow_nonneg ht (-q))]

/-- Local absolute continuity on every `[0, T]` and off-knot derivative of `subBarrier`. -/
lemma subBarrier_ac_and_deriv {a₀ c₁ ε p q : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    (∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval (subBarrier a₀ c₁ ε p q) 0 T) ∧
    (∀ s : ℝ, 0 < s → s ≠ ε →
      deriv (subBarrier a₀ c₁ ε p q) s =
        if s ≤ ε then -(c₁ * p) * s ^ (p - 1)
        else -((a₀ - c₁ * ε ^ p) * ε ^ q * q) * s ^ (-q - 1)) := by
  let f₁ : ℝ → ℝ := fun t ↦ a₀ - c₁ * t ^ p
  let f₂ : ℝ → ℝ := fun t ↦ (a₀ - c₁ * ε ^ p) * ε ^ q * t ^ (-q)
  let f₁' : ℝ → ℝ := fun s ↦ -(c₁ * p) * s ^ (p - 1)
  let f₂' : ℝ → ℝ := fun s ↦ -((a₀ - c₁ * ε ^ p) * ε ^ q * q) * s ^ (-q - 1)
  have h1_ftc : ∀ t : ℝ, 0 ≤ t → t ≤ ε → f₁ t = f₁ 0 + ∫ s in (0 : ℝ)..t, f₁' s := fun t _ _ ↦ by
    dsimp only [f₁, f₁']; rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
    field_simp [hp.ne']; ring
  have hmatch : f₁ ε = f₂ ε := by
    dsimp only [f₁, f₂]; rw [mul_assoc, ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero, mul_one]
  obtain ⟨hac, hder_gt⟩ := piecewise_ac_and_deriv (f₁ := f₁) (f₂ := f₂) (f₁' := f₁') (f₂' := f₂')
    hε ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul _) h1_ftc
    (fun T _ ↦ continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun s hs ↦ Or.inl (hε.trans_le hs.1).ne'))
    (fun s hs ↦ (((hasDerivAt_id' s).rpow_const (Or.inl hs.ne')).const_mul
      ((a₀ - c₁ * ε ^ p) * ε ^ q)).congr_deriv (by dsimp only [f₂']; ring)) hmatch
  refine ⟨hac, fun s hs0 hsε ↦ ?_⟩
  rcases lt_or_gt_of_ne hsε with hlt | hgt
  · have hev : subBarrier a₀ c₁ ε p q =ᶠ[𝓝 s] f₁ := by
      filter_upwards [Iio_mem_nhds hlt] with r hr; simp [subBarrier, f₁, hr.le]
    have hd : HasDerivAt f₁ (f₁' s) s :=
      ((hasDerivAt_const s a₀).sub
        (((hasDerivAt_id' s).rpow_const (Or.inl hs0.ne')).const_mul c₁)).congr_deriv (by ring)
    rw [hev.deriv_eq, hd.deriv]; simp [f₁', hlt.le]
  · change deriv (fun t ↦ if t ≤ ε then f₁ t else f₂ t) s = _
    rw [hder_gt s hgt]; simp [f₂', not_le.mpr hgt]

private lemma subBarrier_deriv_nonpos {a₀ c₁ ε p q s : ℝ}
    (hc₁ : 0 ≤ c₁) (hε : 0 < ε) (hp : 0 < p) (hq : 0 ≤ q) (hrem : 0 ≤ a₀ - c₁ * ε ^ p)
    (hs : 0 < s) : subBarrierDeriv a₀ c₁ ε p q s ≤ 0 := by
  dsimp only [subBarrierDeriv]; split_ifs
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hc₁ hp.le))
      (Real.rpow_nonneg hs.le _)
  · exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg hrem (Real.rpow_nonneg hε.le q)) hq))
      (Real.rpow_nonneg hs.le _)

/-- Exact Caputo derivative of `subBarrier` for `0 < t < ε`. -/
lemma subBarrier_caputoDeriv_of_lt {α a₀ c₁ ε p q t : ℝ}
    (hα1 : α < 1) (hε : 0 < ε) (hp : 0 < p) (ht0 : 0 < t) (htε : t < ε) :
    caputoDeriv α 0 (subBarrier a₀ c₁ ε p q) t =
      -c₁ * (Real.Gamma (1 + p) / Real.Gamma (1 + p - α)) * t ^ (p - α) := by
  rw [caputoDeriv_def]
  have hcongr : riemannLiouvilleIntegral (1 - α) 0 (deriv (subBarrier a₀ c₁ ε p q)) t =
      riemannLiouvilleIntegral (1 - α) 0 ((-(c₁ * p)) • (fun s : ℝ ↦ (s - 0) ^ (p - 1))) t := by
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    rw [(subBarrier_ac_and_deriv hε hp).2 s hs.1 (hs.2.trans htε).ne]
    simp [(hs.2.trans htε).le]
  rw [hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) ht0, sub_zero,
    show p - 1 + 1 = p by ring, show 1 - α + (p - 1) + 1 = 1 + p - α by ring,
    show 1 - α + (p - 1) = p - α by ring, add_comm 1 p, Real.Gamma_add_one hp.ne']
  field_simp [hp.ne']

/-- Caputo derivative upper bound for `subBarrier` when `ε < t`. -/
lemma subBarrier_caputoDeriv_le_of_gt {α a₀ c₁ ε p q t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc₁ : 0 ≤ c₁) (hε : 0 < ε) (hp : 0 < p) (hq : 0 < q)
    (hrem : 0 ≤ a₀ - c₁ * ε ^ p) (hεt : ε < t) :
    caputoDeriv α 0 (subBarrier a₀ c₁ ε p q) t ≤
      -(c₁ * ε ^ p / Real.Gamma (1 - α)) * t ^ (-α) := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hcap_eq : caputoDeriv α 0 (subBarrier a₀ c₁ ε p q) t =
      ∫ s in (0 : ℝ)..t, ((t - s) ^ (-α) / Real.Gamma (1 - α)) *
        subBarrierDeriv a₀ c₁ ε p q s := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (hε.trans hεt).le]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_ne_volume ε] with s hs_ne hs_mem
    rw [uIoc_of_le (hε.trans hεt).le] at hs_mem
    rw [smul_eq_mul, show (1 - α) - 1 = -α by ring,
      (subBarrier_ac_and_deriv hε hp).2 s hs_mem.1 hs_ne]
    rfl
  have hderiv_int1 : IntervalIntegrable (subBarrierDeriv a₀ c₁ ε p q) volume 0 ε :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul
      (-(c₁ * p))).congr fun s hs ↦ by rw [uIoc_of_le hε.le] at hs; simp [subBarrierDeriv, hs.2]
  have hint1 : IntervalIntegrable
      (fun s ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * subBarrierDeriv a₀ c₁ ε p q s) volume 0 ε :=
    hderiv_int1.continuousOn_mul (uIcc_of_le hε.le ▸ ((ContinuousOn.rpow_const
      (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ Or.inl (by dsimp at hs ⊢; linarith [hs.2])).div_const _))
  have hint2 : IntervalIntegrable
      (fun s ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * subBarrierDeriv a₀ c₁ ε p q s)
      volume ε t := by
    let g₂ : ℝ → ℝ := fun s ↦ -((a₀ - c₁ * ε ^ p) * ε ^ q * q) * s ^ (-q - 1) / Real.Gamma (1 - α)
    have hpow2 : ContinuousOn (fun s : ℝ ↦ s ^ (-q - 1)) (Icc ε t) :=
      ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (hε.trans_le hs.1).ne'
    have hcont2 : ContinuousOn g₂ (Icc ε t) := (continuousOn_const.mul hpow2).div_const _
    refine ((intervalIntegrable_rpow_sub_left (t := t) hα1).mul_continuousOn
      (uIcc_of_le hεt.le ▸ hcont2)).congr fun s hs ↦ ?_
    rw [uIoc_of_le hεt.le] at hs
    dsimp only [g₂]; simp [subBarrierDeriv, not_le.mpr hs.1]; ring
  have hpart1_le : (∫ s in (0 : ℝ)..ε,
        ((t - s) ^ (-α) / Real.Gamma (1 - α)) * subBarrierDeriv a₀ c₁ ε p q s) ≤
      -(c₁ * ε ^ p / Real.Gamma (1 - α)) * t ^ (-α) := by
    have hmono : (∫ s in (0 : ℝ)..ε,
          ((t - s) ^ (-α) / Real.Gamma (1 - α)) * subBarrierDeriv a₀ c₁ ε p q s) ≤
        ∫ s in (0 : ℝ)..ε, (t ^ (-α) / Real.Gamma (1 - α)) * subBarrierDeriv a₀ c₁ ε p q s := by
      rw [intervalIntegral.integral_of_le hε.le, intervalIntegral.integral_of_le hε.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioo_of_le hε.le).mp hint1)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hε.le).mp
          (hderiv_int1.const_mul (t ^ (-α) / Real.Gamma (1 - α)))) measurableSet_Ioo fun s hs ↦
        mul_le_mul_of_nonpos_right (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by linarith [hs.2]) (by linarith [hs.1]) (by linarith))
          hG.le) (subBarrier_deriv_nonpos hc₁ hε hp hq.le hrem hs.1)
    have h_deriv_eq : ∫ s in (0 : ℝ)..ε, subBarrierDeriv a₀ c₁ ε p q s = -(c₁ * ε ^ p) := by
      have h_eq : ∫ s in (0 : ℝ)..ε, subBarrierDeriv a₀ c₁ ε p q s =
          ∫ s in (0 : ℝ)..ε, -(c₁ * p) * s ^ (p - 1) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hε.le] at hs; simp [subBarrierDeriv, hs.2]
      rw [h_eq, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
      field_simp [hp.ne']
    rw [intervalIntegral.integral_const_mul, h_deriv_eq] at hmono
    exact hmono.trans_eq (by ring)
  have hpart2_le : (∫ s in ε..t,
        ((t - s) ^ (-α) / Real.Gamma (1 - α)) * subBarrierDeriv a₀ c₁ ε p q s) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hεt.le, integral_Ioc_eq_integral_Ioo, ← neg_nonneg,
      ← integral_neg]
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    linarith [mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le (-α)) hG.le)
      (subBarrier_deriv_nonpos hc₁ hε hp hq.le hrem (hε.trans hs.1))]
  rw [hcap_eq, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; linarith

/-- Piecewise continuous supersolution barrier equal to `M` on `[0, t₀]` and `M t₀^q t^{-q}` for
`t > t₀`. -/
noncomputable def superBarrier (M t₀ q t : ℝ) : ℝ :=
  if t ≤ t₀ then M else M * t₀ ^ q * t ^ (-q)

/-- Definitional expansion of `superBarrier`. -/
lemma superBarrier_def (M t₀ q : ℝ) :
    superBarrier M t₀ q = fun t ↦ if t ≤ t₀ then M else M * t₀ ^ q * t ^ (-q) := rfl

/-- Evaluation of `superBarrier` for `t ≤ t₀`. -/
lemma superBarrier_apply_le {M t₀ q t : ℝ} (ht : t ≤ t₀) :
    superBarrier M t₀ q t = M := by simp only [superBarrier, ht, ↓reduceIte]

/-- Evaluation of `superBarrier` for `t₀ < t`. -/
lemma superBarrier_apply_gt {M t₀ q t : ℝ} (ht : t₀ < t) :
    superBarrier M t₀ q t = M * t₀ ^ q * t ^ (-q) := by
  simp only [superBarrier, not_le.mpr ht, ↓reduceIte]

/-- Initial value of `superBarrier` at `t = 0`. -/
lemma superBarrier_zero {M t₀ q : ℝ} (ht₀ : 0 < t₀) :
    superBarrier M t₀ q 0 = M := superBarrier_apply_le ht₀.le

/-- Nonnegativity of `superBarrier` for all `t : ℝ`. -/
lemma superBarrier_nonneg {M t₀ q : ℝ} (hM : 0 ≤ M) (ht₀ : 0 < t₀) :
    ∀ t : ℝ, 0 ≤ superBarrier M t₀ q t := fun t ↦ by
  rcases le_or_gt t t₀ with htt | htt
  · rw [superBarrier_apply_le htt]; exact hM
  · rw [superBarrier_apply_gt htt]
    exact mul_nonneg (mul_nonneg hM (Real.rpow_nonneg ht₀.le q))
      (Real.rpow_nonneg (ht₀.trans htt).le (-q))

/-- Algebraic upper decay bound for `superBarrier` when `t₀ ≥ 1`. -/
lemma superBarrier_upper_decay {M t₀ q : ℝ} (hM : 0 ≤ M) (ht₀ : 1 ≤ t₀) (hq : 0 < q) :
    ∀ t : ℝ, 0 ≤ t → superBarrier M t₀ q t ≤ M * (1 + 2 * t₀ ^ q) / (1 + t ^ q) := by
  intro t ht; have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht₀
  rw [le_div_iff₀ (by linarith [Real.rpow_nonneg ht q])]
  rcases le_or_gt t t₀ with htt | htt
  · rw [superBarrier_apply_le htt]
    exact mul_le_mul_of_nonneg_left
      (by linarith [Real.rpow_le_rpow ht htt hq.le, Real.rpow_nonneg ht₀_pos.le q]) hM
  · rw [superBarrier_apply_gt htt]
    have ht_gt1 : 1 < t := lt_of_le_of_lt ht₀ htt
    have htq_le1 : t ^ (-q) ≤ 1 := by
      rw [Real.rpow_neg (zero_lt_one.trans ht_gt1).le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow ht_gt1.le hq.le)
    rw [show M * t₀ ^ q * t ^ (-q) * (1 + t ^ q) = M * t₀ ^ q * (t ^ (-q) + t ^ (-q) * t ^ q)
      by ring, ← Real.rpow_add (zero_lt_one.trans ht_gt1), neg_add_cancel, Real.rpow_zero]
    nlinarith [mul_nonneg hM (Real.rpow_nonneg ht₀_pos.le q)]

/-- Local absolute continuity on every `[0, T]` and off-knot derivative of `superBarrier`. -/
lemma superBarrier_ac_and_deriv {M t₀ q : ℝ} (ht₀ : 0 < t₀) :
    (∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval (superBarrier M t₀ q) 0 T) ∧
    (∀ s : ℝ, 0 < s → s ≠ t₀ →
      deriv (superBarrier M t₀ q) s =
        if s ≤ t₀ then 0 else -(M * t₀ ^ q * q) * s ^ (-q - 1)) := by
  let f₁ : ℝ → ℝ := fun _ ↦ M; let f₂ : ℝ → ℝ := fun t ↦ M * t₀ ^ q * t ^ (-q)
  let f₁' : ℝ → ℝ := fun _ ↦ 0; let f₂' : ℝ → ℝ := fun s ↦ -(M * t₀ ^ q * q) * s ^ (-q - 1)
  have hmatch : f₁ t₀ = f₂ t₀ := by
    dsimp only [f₁, f₂]
    rw [mul_assoc, ← Real.rpow_add ht₀, add_neg_cancel, Real.rpow_zero, mul_one]
  obtain ⟨hac, hder_gt⟩ := piecewise_ac_and_deriv (f₁ := f₁) (f₂ := f₂) (f₁' := f₁') (f₂' := f₂')
    ht₀ intervalIntegrable_const (fun _ _ _ ↦ by simp [f₁, f₁'])
    (fun T _ ↦ continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun s hs ↦ Or.inl (ht₀.trans_le hs.1).ne'))
    (fun s hs ↦ (((hasDerivAt_id' s).rpow_const (Or.inl hs.ne')).const_mul
      (M * t₀ ^ q)).congr_deriv (by dsimp only [f₂']; ring)) hmatch
  refine ⟨hac, fun s _ hst₀ ↦ ?_⟩
  rcases lt_or_gt_of_ne hst₀ with hlt | hgt
  · have hev : superBarrier M t₀ q =ᶠ[𝓝 s] f₁ := by
      filter_upwards [Iio_mem_nhds hlt] with r hr; simp [superBarrier, f₁, hr.le]
    rw [hev.deriv_eq, deriv_const]; simp [hlt.le]
  · change deriv (fun t ↦ if t ≤ t₀ then f₁ t else f₂ t) s = _
    rw [hder_gt s hgt]; simp [f₂', not_le.mpr hgt]

/-- Vanishing Caputo derivative of `superBarrier` on `(0, t₀)`. -/
lemma superBarrier_caputoDeriv_of_lt {α M t₀ q t : ℝ} (ht₀_pos : 0 < t₀) (ht₀ : t < t₀) :
    caputoDeriv α 0 (superBarrier M t₀ q) t = 0 := by
  have hzero : ∫ s in Ioo 0 t,
      ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv (superBarrier M t₀ q) s =
      ∫ _ in Ioo 0 t, (0 : ℝ) := setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
    rw [(superBarrier_ac_and_deriv ht₀_pos).2 s hs.1 (hs.2.trans ht₀).ne]
    simp [(hs.2.trans ht₀).le]
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def, hzero, integral_zero]

private lemma superBarrier_caputoDeriv_eq_integral_Ioo {α M t₀ q t : ℝ} (ht₀ : 0 < t₀) :
    caputoDeriv α 0 (superBarrier M t₀ q) t =
      -((M * t₀ ^ q * q) / Real.Gamma (1 - α)) *
        ∫ s in Ioo t₀ t, (t - s) ^ (-α) * s ^ (-q - 1) := by
  have h_eq : ∫ s in Ioo 0 t,
      ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv (superBarrier M t₀ q) s =
      ∫ s in Ioc 0 t, (Ioc t₀ t).indicator (fun s ↦ -((M * t₀ ^ q * q) / Real.Gamma (1 - α)) *
        ((t - s) ^ (-α) * s ^ (-q - 1))) s := by
    rw [← integral_Ioc_eq_integral_Ioo]; refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_ne_volume t₀] with s hst₀ hs_mem
    rw [(superBarrier_ac_and_deriv ht₀).2 s hs_mem.1 hst₀, smul_eq_mul,
      show (1 - α) - 1 = -α by ring]
    by_cases hgt : t₀ < s
    · rw [indicator_of_mem (⟨hgt, hs_mem.2⟩ : s ∈ Ioc t₀ t)]
      simp only [not_le.mpr hgt, ↓reduceIte]; ring
    · rw [indicator_of_notMem (fun (h : s ∈ Ioc t₀ t) ↦ hgt h.1)]
      simp [le_of_not_gt hgt]
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def, h_eq,
    integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left ht₀.le),
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]

/-- Caputo derivative lower bound for `superBarrier` on `(t₀, 2 t₀]`. -/
lemma superBarrier_caputoDeriv_ge_of_le_two {α M t₀ q t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 ≤ M) (ht₀ : 0 < t₀) (hq : 0 < q)
    (ht₀t : t₀ < t) (ht2 : t ≤ 2 * t₀) :
    -(M * q * 2 ^ α / Real.Gamma (2 - α)) * t ^ (-α) ≤
      caputoDeriv α 0 (superBarrier M t₀ q) t := by
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have h1α : 0 < 1 - α := by linarith
  have hbound : ∫ s in Ioo t₀ t, (t - s) ^ (-α) * s ^ (-q - 1) ≤ t₀ ^ (-q - α) / (1 - α) := by
    have hcont_pow : ContinuousOn (fun s : ℝ ↦ s ^ (-q - 1)) (Icc t₀ t) :=
      ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (ht₀.trans_le hs.1).ne'
    have h1 : ∫ s in Ioo t₀ t, (t - s) ^ (-α) * s ^ (-q - 1) ≤
        ∫ s in Ioo t₀ t, (t - s) ^ (-α) * t₀ ^ (-q - 1) :=
      setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht₀t.le).mp
        ((intervalIntegrable_rpow_sub_left hα1).mul_continuousOn (uIcc_of_le ht₀t.le ▸ hcont_pow)))
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht₀t.le).mp
          (intervalIntegrable_rpow_sub_left (t := t) hα1)).mul_const _) measurableSet_Ioo fun s hs ↦
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht₀ hs.1.le (by linarith))
          (Real.rpow_nonneg (sub_pos.mpr hs.2).le (-α))
    have h_int_eq : ∫ s in Ioo t₀ t, (t - s) ^ (-α) = (t - t₀) ^ (1 - α) / (1 - α) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht₀t.le,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-α)) t, sub_self,
        integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring,
        Real.zero_rpow h1α.ne', sub_zero]
    rw [integral_mul_const, h_int_eq] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (sub_pos.mpr ht₀t).le (by linarith : t - t₀ ≤ t₀) h1α.le) h1α.le)
      (Real.rpow_nonneg ht₀.le _)).trans_eq ?_)
    rw [div_mul_eq_mul_div, ← Real.rpow_add ht₀, show (1 - α) + (-q - 1) = -q - α by ring]
  have ht_pow : t₀ ^ (-α) ≤ 2 ^ α * t ^ (-α) := by
    have h2 : (2 * t₀) ^ (-α) ≤ t ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (ht₀.trans ht₀t) ht2 (by linarith)
    rw [Real.mul_rpow zero_le_two ht₀.le, Real.rpow_neg zero_le_two] at h2
    have h2α : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos zero_lt_two α
    exact (mul_le_mul_of_nonneg_left h2 h2α.le).trans_eq' (by field_simp [h2α.ne'])
  rw [superBarrier_caputoDeriv_eq_integral_Ioo ht₀]
  have hpre_nn : 0 ≤ (M * t₀ ^ q * q) / Real.Gamma (1 - α) :=
    div_nonneg (mul_nonneg (mul_nonneg hM (Real.rpow_nonneg ht₀.le q)) hq.le) hG.le
  have hpow_mul : t₀ ^ q * t₀ ^ (-q - α) = t₀ ^ (-α) := by
    rw [← Real.rpow_add ht₀]; congr 1; ring
  have h1 : -(M * q / Real.Gamma (2 - α)) * t₀ ^ (-α) ≤
      -((M * t₀ ^ q * q) / Real.Gamma (1 - α)) *
        ∫ s in Ioo t₀ t, (t - s) ^ (-α) * s ^ (-q - 1) :=
    ((neg_le_neg (mul_le_mul_of_nonneg_left hbound hpre_nn)).trans_eq (by ring)).trans_eq'
      (by rw [gamma_two_sub hα1, ← hpow_mul]; field_simp [h1α.ne', hG.ne'])
  have hcoef_nn : 0 ≤ M * q / Real.Gamma (2 - α) := div_nonneg (mul_nonneg hM hq.le) hG2.le
  linarith [neg_le_neg (mul_le_mul_of_nonneg_left ht_pow hcoef_nn),
    show -(M * q * 2 ^ α / Real.Gamma (2 - α)) * t ^ (-α) =
      -(M * q / Real.Gamma (2 - α) * (2 ^ α * t ^ (-α))) by ring,
    show -(M * q / Real.Gamma (2 - α)) * t₀ ^ (-α) =
      -(M * q / Real.Gamma (2 - α) * t₀ ^ (-α)) by ring]

/-- Caputo derivative lower bound for `superBarrier` when `2 t₀ < t`. -/
lemma superBarrier_caputoDeriv_ge_of_two_lt {α M t₀ q t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 ≤ M) (ht₀ : 0 < t₀) (hq : 0 < q) (ht2 : 2 * t₀ < t) :
    -(M * 2 ^ α / Real.Gamma (1 - α) + M * q * 2 ^ α / Real.Gamma (2 - α)) * t ^ (-α) ≤
      caputoDeriv α 0 (superBarrier M t₀ q) t := by
  have ht_pos : 0 < t := by linarith
  have ht₀t : t₀ < t := by linarith
  have hhalf : t₀ < t / 2 := by linarith
  have hhalf_lt : t / 2 < t := by linarith
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have h1α : 0 < 1 - α := by linarith
  have h2α : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos zero_lt_two α
  have hint_all : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-α) * s ^ (-q - 1)) volume t₀ t :=
    (intervalIntegrable_rpow_sub_left hα1).mul_continuousOn (uIcc_of_le ht₀t.le ▸
      ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (ht₀.trans_le hs.1).ne')
  have hhalf_mem : t / 2 ∈ uIcc t₀ t := by rw [uIcc_of_le ht₀t.le]; exact ⟨hhalf.le, hhalf_lt.le⟩
  have hint_left := hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc hhalf_mem)
  have hint_right := hint_all.mono_set (uIcc_subset_uIcc hhalf_mem right_mem_uIcc)
  have hleft_le : (∫ s in t₀..(t / 2), (t - s) ^ (-α) * s ^ (-q - 1)) ≤
      2 ^ α / q * t₀ ^ (-q) * t ^ (-α) := by
    have hcont_pow : ContinuousOn (fun s : ℝ ↦ s ^ (-q - 1)) (Icc t₀ (t / 2)) :=
      ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (ht₀.trans_le hs.1).ne'
    have hmono : (∫ s in t₀..(t / 2), (t - s) ^ (-α) * s ^ (-q - 1)) ≤
        ∫ s in t₀..(t / 2), (2 ^ α * t ^ (-α)) * s ^ (-q - 1) := by
      refine intervalIntegral.integral_mono_on hhalf.le hint_left
        ((hcont_pow.intervalIntegrable_of_Icc hhalf.le).const_mul _) fun s hs ↦ ?_
      have hk_eq : (t / 2) ^ (-α) = 2 ^ α * t ^ (-α) := by
        rw [div_eq_mul_inv, Real.mul_rpow ht_pos.le (by positivity), Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity), neg_neg]; ring
      exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_nonpos (by positivity : 0 < t / 2)
        (by linarith [hs.2] : t / 2 ≤ t - s) (by linarith : -α ≤ 0)).trans_eq hk_eq)
        (Real.rpow_nonneg (ht₀.trans_le hs.1).le _)
    have hint_s : ∫ s in t₀..(t / 2), s ^ (-q - 1) = (t₀ ^ (-q) - (t / 2) ^ (-q)) / q := by
      have hd : ∀ s ∈ uIcc t₀ (t / 2),
          HasDerivAt (fun r : ℝ ↦ -(r ^ (-q)) / q) (s ^ (-q - 1)) s := fun s hs ↦
        (((hasDerivAt_id' s).rpow_const (Or.inl (ht₀.trans_le
          (uIcc_of_le hhalf.le ▸ hs).1).ne')).neg.div_const q).congr_deriv (by field_simp [hq.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont_pow.intervalIntegrable_of_Icc hhalf.le)]; ring
    rw [intervalIntegral.integral_const_mul, hint_s] at hmono
    have hsub_le : t₀ ^ (-q) - (t / 2) ^ (-q) ≤ t₀ ^ (-q) :=
      sub_le_self _ (Real.rpow_nonneg (by positivity) (-q))
    have ht_neg_nn : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht_pos.le (-α)
    exact hmono.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub_le hq.le)
      (mul_nonneg h2α.le ht_neg_nn)).trans_eq (by ring))
  have hright_le : (∫ s in (t / 2)..t, (t - s) ^ (-α) * s ^ (-q - 1)) ≤
      2 ^ (q + α) / (1 - α) * t ^ (-q - α) := by
    have hmono := intervalIntegral.integral_mono_on hhalf_lt.le hint_right
      ((intervalIntegrable_rpow_sub_left hα1).mul_const ((t / 2) ^ (-q - 1))) fun s hs ↦
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hs.1 (by linarith))
          (Real.rpow_nonneg (sub_nonneg.mpr hs.2) (-α))
    have h_int_eq : ∫ s in (t / 2)..t, (t - s) ^ (-α) = (t / 2) ^ (1 - α) / (1 - α) := by
      rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-α)) t, sub_self,
        integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring,
        Real.zero_rpow h1α.ne', sub_zero, show t - t / 2 = t / 2 by ring]
    rw [intervalIntegral.integral_mul_const, h_int_eq] at hmono
    refine hmono.trans_eq ?_
    have h2t : (t / 2) ^ (1 - α) * (t / 2) ^ (-q - 1) = (t / 2) ^ (-q - α) := by
      rw [← Real.rpow_add (by positivity), show (1 - α) + (-q - 1) = -q - α by ring]
    have hdiv2 : (t / 2) ^ (-q - α) = 2 ^ (q + α) * t ^ (-q - α) := by
      rw [div_eq_mul_inv, Real.mul_rpow ht_pos.le (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), show -(-q - α) = q + α by ring]; ring
    rw [div_mul_eq_mul_div, h2t, hdiv2]; ring
  rw [superBarrier_caputoDeriv_eq_integral_Ioo ht₀, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht₀t.le,
    ← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  have hpre_nn : 0 ≤ (M * t₀ ^ q * q) / Real.Gamma (1 - α) :=
    div_nonneg (mul_nonneg (mul_nonneg hM (Real.rpow_nonneg ht₀.le q)) hq.le) hG.le
  have hterm1 : ((M * t₀ ^ q * q) / Real.Gamma (1 - α)) * (2 ^ α / q * t₀ ^ (-q) * t ^ (-α)) =
      (M * 2 ^ α / Real.Gamma (1 - α)) * t ^ (-α) := by
    rw [show ((M * t₀ ^ q * q) / Real.Gamma (1 - α)) * (2 ^ α / q * t₀ ^ (-q) * t ^ (-α)) =
      (M * 2 ^ α / Real.Gamma (1 - α)) * (q / q) * (t₀ ^ q * t₀ ^ (-q)) * t ^ (-α) by ring,
      div_self hq.ne', ← Real.rpow_add ht₀, add_neg_cancel, Real.rpow_zero]; ring
  have hterm2_le : ((M * t₀ ^ q * q) / Real.Gamma (1 - α)) *
        (2 ^ (q + α) / (1 - α) * t ^ (-q - α)) ≤
      (M * q * 2 ^ α / Real.Gamma (2 - α)) * t ^ (-α) := by
    have hratio : 2 ^ q * t₀ ^ q * t ^ (-q) ≤ 1 := by
      rw [← Real.mul_rpow zero_le_two ht₀.le]
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ht2.le hq.le)
        (Real.rpow_nonneg ht_pos.le (-q))).trans_eq
        (by rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero])
    have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hcoef : 0 ≤ (M * q * 2 ^ α / Real.Gamma (2 - α)) * t ^ (-α) :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hM hq.le) h2α.le) hG2.le)
        (Real.rpow_nonneg ht_pos.le (-α))
    rw [show ((M * t₀ ^ q * q) / Real.Gamma (1 - α)) * (2 ^ (q + α) / (1 - α) * t ^ (-q - α)) =
        (M * q * 2 ^ α / Real.Gamma (2 - α)) * t ^ (-α) * (2 ^ q * t₀ ^ q * t ^ (-q)) by
      rw [Real.rpow_add zero_lt_two q α, show (-q - α : ℝ) = -q + -α by ring,
        Real.rpow_add ht_pos (-q) (-α), gamma_two_sub hα1]; field_simp [h1α.ne', hG.ne']]
    nlinarith
  nlinarith [add_le_add hleft_le hright_le]

end Barriers

end Papers.arxiv_2407_00893
