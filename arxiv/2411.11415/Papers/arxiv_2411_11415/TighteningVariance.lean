module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinho Chewi, Austin J. Stromme, "The
   ballistic limit of the log-Sobolev constant equals the Polyak-{\L}ojasiewicz constant",
   arXiv:2411.11415, https://arxiv.org/abs/2411.11415. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11415.Tightening

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Small-Defect Variance-Splitting Tightening of Defective Log-Sobolev Inequalities

This module proves the small-defect tightening repair for `lem:improved_tightening` in
Chewi and Stromme (2024, `arXiv:2411.11415`): for any $\varepsilon > 0$, there exists
$D_0(\varepsilon) > 0$ such that every probability measure $\mu$ satisfying a $(C, D)$-defective
log-Sobolev inequality with $0 \le D \le D_0(\varepsilon)$ and a Poincaré inequality with constant
$C_{\mathrm{P}}$ obeys
$$\cls(\mu) \le (1 + \varepsilon) \max(C, C_{\mathrm{P}}).$$

The proof avoids the logarithmic divergence of Rothaus's constant-shift bound by splitting
normalized test functions into a variance-controlled regime and a near-constant regime
$u = m(1 + w)$ where $w$ is decomposed smoothly via `smoothSat` into a bounded core $w_1$
(controlled by Poincaré) and a small-$L^2$ tail $w_2$ (controlled by the defective LSI).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Metric ProbabilityTheory Real Set TauCeti Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2411_11415

section ElementaryBounds

private def phi (t : ℝ) : ℝ :=
  (1 + t) ^ 2 * Real.log ((1 + t) ^ 2) - 2 * t - t ^ 2

private lemma phi_le_quadratic_of_abs_le {η t : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (ht : |t| ≤ η) :
    phi t ≤ (2 + 2 * η) * t ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ (3 + 2 * η) * x ^ 2 + 2 * x - 2 * (1 + x) ^ 2 * Real.log (1 + x)
  have hg_eq : ∀ x : ℝ, 0 < 1 + x → g x = (2 + 2 * η) * x ^ 2 - phi x := by
    intro x hx
    have hlog : Real.log ((1 + x) ^ 2) = 2 * Real.log (1 + x) := by
      rw [sq, Real.log_mul hx.ne' hx.ne']
      ring
    dsimp [g, phi]
    rw [hlog]
    ring
  have hg0 : g 0 = 0 := by simp [g]
  have hd : ∀ x : ℝ, 0 < 1 + x →
      HasDerivAt g (4 * (1 + η) * x - 4 * (1 + x) * Real.log (1 + x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ (3 + 2 * η) * y ^ 2 + 2 * y)
        ((3 + 2 * η) * (2 * x ^ 1) + 2 * 1) x :=
      ((hasDerivAt_pow 2 x).const_mul (3 + 2 * η)).add ((hasDerivAt_id x).const_mul 2)
    have h1x : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have hsq : HasDerivAt (fun y : ℝ ↦ 2 * (1 + y) ^ 2) (2 * (2 * (1 + x) ^ 1 * 1)) x :=
      (h1x.pow 2).const_mul 2
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := h1x.log hx.ne'
    convert h1.sub (hsq.mul hlog) using 1
    field_simp [hx.ne']
    ring
  have h1t : 0 < 1 + t := by linarith [(abs_le.mp ht).1]
  have hg_nonneg : 0 ≤ g t := by
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hcont : ContinuousOn g (Icc t 0) := fun x hx ↦
        (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Ioo t 0,
          HasDerivAt g (4 * (1 + η) * x - 4 * (1 + x) * Real.log (1 + x)) x :=
        fun x hx ↦ hd x (by linarith [hx.1])
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g _ ht_neg hcont hdiff
      have h1c : 0 < 1 + c := by linarith [hc.1]
      have hcl : c ≤ (1 + c) * Real.log (1 + c) := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1c)
        rw [Real.log_inv] at h
        have hmul := mul_le_mul_of_nonneg_left h h1c.le
        rw [mul_sub, mul_inv_cancel₀ h1c.ne', mul_one] at hmul
        linarith
      have hder_nonpos : 4 * (1 + η) * c - 4 * (1 + c) * Real.log (1 + c) ≤ 0 := by
        nlinarith [hc.2]
      rw [hc_eq] at hder_nonpos
      have hsub_nonpos : g 0 - g t ≤ 0 := by
        have hpos_den : 0 < 0 - t := sub_pos.mpr ht_neg
        exact (div_nonpos_iff.mp hder_nonpos).elim
          (fun h ↦ False.elim (not_lt.mpr h.2 hpos_den)) (fun h ↦ h.1)
      linarith [hg0]
    · simp [hg0]
    · have hcont : ContinuousOn g (Icc 0 t) := fun x hx ↦
        (hd x (by linarith [hx.1, hη0])).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Ioo 0 t,
          HasDerivAt g (4 * (1 + η) * x - 4 * (1 + x) * Real.log (1 + x)) x :=
        fun x hx ↦ hd x (by linarith [hx.1])
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g _ ht_pos hcont hdiff
      have h1c : 0 < 1 + c := by linarith [hc.1]
      have hlog_c : Real.log (1 + c) ≤ c := by linarith [Real.log_le_sub_one_of_pos h1c]
      have hc_le_eta : c ≤ η := (hc.2.le).trans (abs_le.mp ht).2
      have hprod_le : (1 + c) * Real.log (1 + c) ≤ (1 + η) * c :=
        (mul_le_mul_of_nonneg_left hlog_c h1c.le).trans
          (mul_le_mul_of_nonneg_right (by linarith) hc.1.le)
      have hder_nonneg : 0 ≤ 4 * (1 + η) * c - 4 * (1 + c) * Real.log (1 + c) := by linarith
      rw [hc_eq] at hder_nonneg
      have hsub_nonneg : 0 ≤ g t - g 0 := by
        have hpos_den : 0 < t - 0 := sub_pos.mpr ht_pos
        exact (div_nonneg_iff.mp hder_nonneg).elim
          (fun h ↦ h.1) (fun h ↦ False.elim (not_lt.mpr h.2 hpos_den))
      linarith [hg0]
  rw [hg_eq t h1t] at hg_nonneg
  linarith

private lemma neg_mul_log_le_of_le_exp_neg_one {y a : ℝ} (hy : 0 < y) (hya : y ≤ a)
    (ha : a ≤ Real.exp (-1)) :
    -(y * Real.log y) ≤ -(a * Real.log a) := by
  rcases eq_or_lt_of_le hya with rfl | hy_lt
  · exact le_rfl
  · let h : ℝ → ℝ := fun u ↦ -(u * Real.log u)
    have hd : ∀ u : ℝ, 0 < u → HasDerivAt h (-Real.log u - 1) u := by
      intro u hu
      convert ((hasDerivAt_id u).mul (hasDerivAt_log hu.ne')).neg using 1
      · rfl
      · simp only [id_eq, one_mul]
        rw [mul_inv_cancel₀ hu.ne']
        ring
    have hcont : ContinuousOn h (Icc y a) := fun u hu ↦
      (hd u (lt_of_lt_of_le hy hu.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ u ∈ Ioo y a, HasDerivAt h (-Real.log u - 1) u := fun u hu ↦
      hd u (lt_trans hy hu.1)
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope h _ hy_lt hcont hdiff
    have hc_pos : 0 < c := lt_trans hy hc.1
    have hlog_c : Real.log c ≤ -1 := by
      calc Real.log c ≤ Real.log (Real.exp (-1)) :=
            Real.log_le_log hc_pos (hc.2.le.trans ha)
        _ = -1 := Real.log_exp (-1)
    have hder_nonneg : 0 ≤ -Real.log c - 1 := by linarith
    rw [hc_eq] at hder_nonneg
    have hsub_nonneg : 0 ≤ h a - h y := by
      have hpos_den : 0 < a - y := sub_pos.mpr hy_lt
      exact (div_nonneg_iff.mp hder_nonneg).elim
        (fun h1 ↦ h1.1) (fun h1 ↦ False.elim (not_lt.mpr h1.2 hpos_den))
    exact sub_nonneg.mp hsub_nonneg

private lemma add_sq_le_young {δ a b : ℝ} (hδ : 0 < δ) :
    (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  have hmul : δ * (a + b) ^ 2 ≤ δ * ((1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2) := by
    have hinv : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ.ne'
    have hsq : 0 ≤ (δ * a - b) ^ 2 := sq_nonneg (δ * a - b)
    have hdiff : δ * ((1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2) - δ * (a + b) ^ 2 =
        (δ * a - b) ^ 2 := by
      calc δ * ((1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2) - δ * (a + b) ^ 2
          = δ * a ^ 2 + δ ^ 2 * a ^ 2 + δ * b ^ 2 + (δ * δ⁻¹) * b ^ 2 -
              (δ * a ^ 2 + 2 * δ * a * b + δ * b ^ 2) := by ring
        _ = (δ * a - b) ^ 2 := by rw [hinv]; ring
    linarith
  exact le_of_mul_le_mul_left hmul hδ

end ElementaryBounds

section SmoothSaturation

private def satBump (u : ℝ) : ℝ :=
  Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u)

private def smoothSat (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, satBump u

private lemma contDiff_satBump : ContDiff ℝ ∞ satBump :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma hasDerivAt_smoothSat (t : ℝ) : HasDerivAt smoothSat (satBump t) t :=
  intervalIntegral.integral_hasDerivAt_right (contDiff_satBump.continuous.intervalIntegrable 0 t)
    (contDiff_satBump.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_satBump.continuous.continuousAt

private lemma contDiff_smoothSat : ContDiff ℝ ∞ smoothSat :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_smoothSat t).differentiableAt,
    by simpa [funext fun t ↦ (hasDerivAt_smoothSat t).deriv] using contDiff_satBump⟩

private lemma satBump_nonneg (u : ℝ) : 0 ≤ satBump u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma satBump_le_one (u : ℝ) : satBump u ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma smoothSat_odd (t : ℝ) : smoothSat (-t) = -smoothSat t := by
  have hev (u : ℝ) : satBump (-u) = satBump u := by
    simp only [satBump, sub_neg_eq_add, show 2 + -u = 2 - u by ring, mul_comm]
  have hcomp := intervalIntegral.integral_comp_neg (f := satBump) (a := (0 : ℝ)) (b := -t)
  simp only [neg_zero, neg_neg, hev] at hcomp
  rw [smoothSat, hcomp, intervalIntegral.integral_symm]; rfl

private lemma smoothSat_nonneg_of_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ smoothSat s :=
  intervalIntegral.integral_nonneg hs fun u _ ↦ satBump_nonneg u

private lemma smoothSat_le_of_nonneg {s : ℝ} (hs : 0 ≤ s) : smoothSat s ≤ s :=
  (intervalIntegral.integral_mono_on hs (contDiff_satBump.continuous.intervalIntegrable 0 s)
    intervalIntegrable_const fun u _ ↦ satBump_le_one u).trans_eq (by simp)

private lemma abs_smoothSat_le (t : ℝ) : |smoothSat t| ≤ min |t| 2 := by
  have hpos {s : ℝ} (hs : 0 ≤ s) : 0 ≤ smoothSat s ∧ smoothSat s ≤ min s 2 := by
    refine ⟨smoothSat_nonneg_of_nonneg hs, le_min (smoothSat_le_of_nonneg hs) ?_⟩
    rcases le_or_gt s 2 with hs2 | hs2
    · exact (smoothSat_le_of_nonneg hs).trans hs2
    · have hzero : ∫ u in (2 : ℝ)..s, satBump u = 0 := by
        rw [intervalIntegral.integral_of_le hs2.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
          simp [satBump,
            Real.smoothTransition.zero_of_nonpos (by linarith [hu.1] : 2 - u ≤ 0)]
      rw [smoothSat, ← intervalIntegral.integral_add_adjacent_intervals
          (contDiff_satBump.continuous.intervalIntegrable (μ := volume) 0 2)
          (contDiff_satBump.continuous.intervalIntegrable (μ := volume) 2 s),
        hzero, add_zero]
      exact smoothSat_le_of_nonneg zero_le_two
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (hpos ht).1, abs_of_nonneg ht]; exact (hpos ht).2
  · rw [show smoothSat t = -smoothSat (-t) by rw [smoothSat_odd, neg_neg], abs_neg,
      abs_of_nonneg (hpos (neg_nonneg.mpr ht)).1, abs_of_nonpos ht]
    exact (hpos (neg_nonneg.mpr ht)).2

private lemma abs_smoothSat_add_abs_sub (t : ℝ) : |smoothSat t| + |t - smoothSat t| = |t| := by
  rcases le_total 0 t with ht | ht
  · have h0 := smoothSat_nonneg_of_nonneg ht
    have h1 := smoothSat_le_of_nonneg ht
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg ht]
    ring
  · have ht' : 0 ≤ -t := neg_nonneg.mpr ht
    have h0 := smoothSat_nonneg_of_nonneg ht'
    have h1 := smoothSat_le_of_nonneg ht'
    have hodd : smoothSat t = -smoothSat (-t) := by rw [smoothSat_odd, neg_neg]
    rw [hodd, abs_of_nonpos (neg_nonpos.mpr h0), abs_of_nonpos (by linarith), abs_of_nonpos ht]
    ring

private lemma smoothSat_eq_self_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : smoothSat t = t := by
  have hpos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : |s| ≤ 1) : smoothSat s = s := by
    rw [smoothSat, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
    · simp
    · intro u hu; rw [uIcc_of_le hs0] at hu
      simp [satBump, Real.smoothTransition.one_of_one_le
          (by linarith [hu.2.trans (abs_le.mp hs1).2] : 1 ≤ 2 - u),
        Real.smoothTransition.one_of_one_le (by linarith [hu.1] : 1 ≤ 2 + u)]
  rcases le_total 0 t with ht0 | ht0
  · exact hpos ht0 ht
  · linarith [smoothSat_odd t, hpos (neg_nonneg.mpr ht0) (by simpa using ht)]

private lemma abs_mul_log_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |a * Real.log a| ≤ |b * Real.log b| + 1 := by
  rcases le_or_gt a 1 with ha1 | ha1
  · have habs : |a * Real.log a| ≤ 1 := abs_le.mpr
      ⟨by linarith [Real.self_sub_one_le_mul_log ha],
       (mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos ha ha1)).trans zero_le_one⟩
    linarith [abs_nonneg (b * Real.log b)]
  · rw [abs_of_nonneg (mul_nonneg ha (Real.log_nonneg ha1.le)),
      abs_of_nonneg (mul_nonneg (ha.trans hab) (Real.log_nonneg (ha1.trans_le hab).le))]
    linarith [mul_le_mul hab (Real.log_le_log (zero_lt_one.trans ha1) hab)
      (Real.log_nonneg ha1.le) (ha.trans hab)]

end SmoothSaturation

section IntegrabilityHelpers

private lemma integrable_sub_const_sq_mul_log {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {u : E → ℝ} (hu1 : Integrable u μ)
    (hu2 : Integrable (fun x ↦ u x ^ 2) μ)
    (hu2log : Integrable (fun x ↦ u x ^ 2 * Real.log (u x ^ 2)) μ) (m : ℝ) :
    Integrable (fun x ↦ (u x - m) ^ 2 * Real.log ((u x - m) ^ 2)) μ := by
  have hv2 : Integrable (fun x ↦ (u x - m) ^ 2) μ := by
    have hexp : (fun x ↦ (u x - m) ^ 2) = fun x ↦ u x ^ 2 + (-2 * m * u x + m ^ 2) := by
      ext x; ring
    rw [hexp]
    exact hu2.add ((hu1.const_mul (-2 * m)).add (integrable_const (m ^ 2)))
  have haes : AEStronglyMeasurable (fun x ↦ (u x - m) ^ 2 * Real.log ((u x - m) ^ 2)) μ :=
    hv2.aestronglyMeasurable.mul
      (Real.measurable_log.comp_aemeasurable hv2.aemeasurable).aestronglyMeasurable
  set B : ℝ := 2 + 2 * m ^ 2
  have hB_ge2 : 2 ≤ B := by dsimp [B]; nlinarith [sq_nonneg m]
  have hlogB_pos : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hB_logB_nonneg : 0 ≤ B * Real.log B := mul_nonneg (by linarith) hlogB_pos
  have hdom : Integrable
      (fun x ↦ B * |u x ^ 2 * Real.log (u x ^ 2)| + (B * Real.log B) * u x ^ 2 +
        (B * Real.log B + 1)) μ :=
    ((hu2log.norm.const_mul B).add (hu2.const_mul (B * Real.log B))).add (integrable_const _)
  refine hdom.mono' haes (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  set t : ℝ := (u x - m) ^ 2
  have ht_nonneg : 0 ≤ t := sq_nonneg _
  have hlow : -1 ≤ t * Real.log t := by
    rcases eq_or_lt_of_le ht_nonneg with ht0 | htpos
    · rw [← ht0]; norm_num
    · have h1 : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr htpos)
      rw [Real.log_inv] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 htpos.le
      rw [mul_sub, mul_inv_cancel₀ htpos.ne', mul_one] at h2
      linarith
  have hhigh : t * Real.log t ≤
      B * |u x ^ 2 * Real.log (u x ^ 2)| + (B * Real.log B) * u x ^ 2 + B * Real.log B := by
    by_cases ht1 : t ≤ 1
    · have hnonpos : t * Real.log t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht_nonneg (Real.log_nonpos ht_nonneg ht1)
      have h1 : 0 ≤ B * |u x ^ 2 * Real.log (u x ^ 2)| :=
        mul_nonneg (by linarith) (abs_nonneg _)
      have h2 : 0 ≤ (B * Real.log B) * u x ^ 2 :=
        mul_nonneg hB_logB_nonneg (sq_nonneg _)
      linarith
    · push Not at ht1
      have ht_le : t ≤ 2 * u x ^ 2 + 2 * m ^ 2 := by
        dsimp [t]; nlinarith [sq_nonneg (u x + m)]
      by_cases hu1_le : u x ^ 2 ≤ 1
      · have ht_le_B : t ≤ B := by dsimp [B]; linarith
        have hlog_le : Real.log t ≤ Real.log B := Real.log_le_log (by linarith) ht_le_B
        have hmul : t * Real.log t ≤ B * Real.log B :=
          mul_le_mul ht_le_B hlog_le (Real.log_nonneg ht1.le) (by linarith)
        have h1 : 0 ≤ B * |u x ^ 2 * Real.log (u x ^ 2)| :=
          mul_nonneg (by linarith) (abs_nonneg _)
        have h2 : 0 ≤ (B * Real.log B) * u x ^ 2 :=
          mul_nonneg hB_logB_nonneg (sq_nonneg _)
        linarith
      · push Not at hu1_le
        have ht_le_Bu2 : t ≤ B * u x ^ 2 := by
          dsimp [B]; nlinarith [sq_nonneg m]
        have hlog_le : Real.log t ≤ Real.log B + Real.log (u x ^ 2) := by
          rw [← Real.log_mul (by linarith) (by linarith)]
          exact Real.log_le_log (by linarith) ht_le_Bu2
        have hlog_u2_nonneg : 0 ≤ Real.log (u x ^ 2) := Real.log_nonneg hu1_le.le
        have hmul : t * Real.log t ≤ (B * u x ^ 2) * (Real.log B + Real.log (u x ^ 2)) :=
          mul_le_mul ht_le_Bu2 hlog_le (Real.log_nonneg ht1.le)
            (mul_nonneg (by linarith) (sq_nonneg _))
        have hexp : (B * u x ^ 2) * (Real.log B + Real.log (u x ^ 2)) =
            B * (u x ^ 2 * Real.log (u x ^ 2)) + (B * Real.log B) * u x ^ 2 := by ring
        have habs : B * (u x ^ 2 * Real.log (u x ^ 2)) ≤ B * |u x ^ 2 * Real.log (u x ^ 2)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
        linarith
  rw [abs_le]
  exact ⟨by have h1 : 0 ≤ B * |u x ^ 2 * Real.log (u x ^ 2)| :=
              mul_nonneg (by linarith) (abs_nonneg _)
            have h2 : 0 ≤ (B * Real.log B) * u x ^ 2 :=
              mul_nonneg hB_logB_nonneg (sq_nonneg _)
            linarith,
         by linarith⟩

end IntegrabilityHelpers

section PointwiseSplittingBounds

private lemma phi_pointwise_split_bound {η δ R₀ w w₁ w₂ : ℝ}
    (hη0 : 0 < η) (hη_le : η ≤ 1 / 4) (hδ : 0 < δ) (hR₀ : 2 ≤ R₀)
    (hw_sum : w = w₁ + w₂) (hw₁_bdd : |w₁| ≤ η / 2)
    (habs_eq : |w₁| + |w₂| = |w|)
    (hη_tail : η < |w| → η / 2 < |w₂| ∧ |w| ≤ 2 * |w₂|) :
    let K₁ := (4 / η ^ 2) * ((1 + 2 * R₀) ^ 2 * Real.log ((1 + 2 * R₀) ^ 2) + 4 * R₀)
    let K₂ := (1 + 2 / R₀) ^ 2 * Real.log ((1 + 2 / R₀) ^ 2) + 3 / R₀
    let Mw₂ := (2 + 2 * η) * (1 + δ⁻¹) + K₁ + K₂
    phi w ≤ (2 + 2 * η) * (1 + δ) * w₁ ^ 2 + Mw₂ * w₂ ^ 2 +
      (1 + 2 / R₀) ^ 2 * (if R₀ < |w₂| then w₂ ^ 2 * Real.log (w₂ ^ 2) else 0) := by
  intro K₁ K₂ Mw₂
  have hR0_pos : 0 < R₀ := by linarith
  have h12R0 : 1 < (1 + 2 * R₀) ^ 2 := by nlinarith
  have hlog_12R0 : 0 ≤ Real.log ((1 + 2 * R₀) ^ 2) := Real.log_nonneg h12R0.le
  have hK₁_nonneg : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have h1_div_R0 : 1 < (1 + 2 / R₀) ^ 2 := by
    have h2R0 : 0 < 2 / R₀ := by positivity
    nlinarith
  have hlog_1divR0 : 0 ≤ Real.log ((1 + 2 / R₀) ^ 2) := Real.log_nonneg h1_div_R0.le
  have hK₂_nonneg : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have hyoung_coeff_nn : 0 ≤ (2 + 2 * η) * (1 + δ⁻¹) := by positivity
  have htail_nonneg :
      0 ≤ (1 + 2 / R₀) ^ 2 * (if R₀ < |w₂| then w₂ ^ 2 * Real.log (w₂ ^ 2) else 0) := by
    refine mul_nonneg (sq_nonneg _) ?_
    split_ifs with hgt
    · have hw2_gt1 : 1 ≤ w₂ ^ 2 := by
        have hw2_gt2 : 2 < |w₂| := lt_of_le_of_lt hR₀ hgt
        nlinarith [sq_abs w₂]
      exact mul_nonneg (sq_nonneg _) (Real.log_nonneg hw2_gt1)
    · exact le_rfl
  have hw1_term_nonneg : 0 ≤ (2 + 2 * η) * (1 + δ) * w₁ ^ 2 := by positivity
  by_cases hw_le : |w| ≤ η
  · have hphi := phi_le_quadratic_of_abs_le hη0.le (by linarith) hw_le
    have hyoung := add_sq_le_young hδ (a := w₁) (b := w₂)
    rw [← hw_sum] at hyoung
    have hcoeff : (2 + 2 * η) * (1 + δ⁻¹) ≤ Mw₂ := by
      dsimp [Mw₂]; linarith only [hK₁_nonneg, hK₂_nonneg]
    have hmul1 : (2 + 2 * η) * w ^ 2 ≤
        (2 + 2 * η) * (1 + δ) * w₁ ^ 2 + (2 + 2 * η) * (1 + δ⁻¹) * w₂ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hyoung (by linarith : 0 ≤ 2 + 2 * η)
      linarith only [this]
    have hmul2 : (2 + 2 * η) * (1 + δ⁻¹) * w₂ ^ 2 ≤ Mw₂ * w₂ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg w₂)
    linarith only [hphi, hmul1, hmul2, htail_nonneg]
  · push Not at hw_le
    by_cases hw2_le : |w₂| ≤ R₀
    · have ⟨hw2_low, hw_le_2w2⟩ := hη_tail hw_le
      have hw_bdd : |w| ≤ 2 * R₀ := hw_le_2w2.trans (by linarith)
      have h1w_bdd : |1 + w| ≤ 1 + 2 * R₀ :=
        (abs_add_le 1 w).trans (by rw [abs_one]; linarith)
      have h1w_sq : (1 + w) ^ 2 ≤ (1 + 2 * R₀) ^ 2 := by
        rw [← sq_abs (1 + w)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1w_bdd 2
      have hterm1 :
          (1 + w) ^ 2 * Real.log ((1 + w) ^ 2) ≤
            (1 + 2 * R₀) ^ 2 * Real.log ((1 + 2 * R₀) ^ 2) := by
        by_cases hsq1 : (1 + w) ^ 2 ≤ 1
        · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
            (Real.log_nonpos (sq_nonneg _) hsq1)).trans (mul_nonneg (sq_nonneg _) hlog_12R0)
        · push Not at hsq1
          exact mul_le_mul h1w_sq (Real.log_le_log (zero_lt_one.trans hsq1) h1w_sq)
            (Real.log_nonneg hsq1.le) (sq_nonneg _)
      have hterm2 : -2 * w - w ^ 2 ≤ 4 * R₀ := by
        have hneg : -2 * w ≤ 2 * |w| := by linarith [neg_le_abs w]
        linarith only [hneg, hw_bdd, sq_nonneg w]
      have hphi_bdd : phi w ≤ (1 + 2 * R₀) ^ 2 * Real.log ((1 + 2 * R₀) ^ 2) + 4 * R₀ := by
        dsimp [phi]; linarith only [hterm1, hterm2]
      have hw2_sq_low : η ^ 2 / 4 ≤ w₂ ^ 2 := by
        rw [← sq_abs w₂]
        have hpow : (η / 2) ^ 2 ≤ |w₂| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hw2_low.le 2
        linarith only [hpow]
      have h1_le : 1 ≤ (4 / η ^ 2) * w₂ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hw2_sq_low (by positivity : 0 ≤ 4 / η ^ 2)
        have hmul : (4 / η ^ 2) * (η ^ 2 / 4) = 1 := by field_simp [hη0.ne']
        linarith only [this, hmul]
      have hC_nonneg : 0 ≤ (1 + 2 * R₀) ^ 2 * Real.log ((1 + 2 * R₀) ^ 2) + 4 * R₀ := by
        positivity
      have hphi_K1 : phi w ≤ K₁ * w₂ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left h1_le hC_nonneg
        have heq : ((1 + 2 * R₀) ^ 2 * Real.log ((1 + 2 * R₀) ^ 2) + 4 * R₀) *
            ((4 / η ^ 2) * w₂ ^ 2) = K₁ * w₂ ^ 2 := by
          dsimp [K₁]; ring
        linarith only [hphi_bdd, hmul, heq]
      have hK1_le : K₁ ≤ Mw₂ := by dsimp [Mw₂]; linarith only [hyoung_coeff_nn, hK₂_nonneg]
      have hmul := mul_le_mul_of_nonneg_right hK1_le (sq_nonneg w₂)
      linarith only [hphi_K1, hmul, hw1_term_nonneg, htail_nonneg]
    · push Not at hw2_le
      have hw1_lt1 : |w₁| ≤ 1 := hw₁_bdd.trans (by linarith)
      have hw_le_1w2 : |w| ≤ 1 + |w₂| := by linarith only [habs_eq, hw1_lt1]
      have h1w_bdd : |1 + w| ≤ (1 + 2 / R₀) * |w₂| := by
        have h1 : |1 + w| ≤ 2 + |w₂| := (abs_add_le 1 w).trans (by rw [abs_one]; linarith)
        have h2 : 2 ≤ (2 / R₀) * |w₂| := by
          have heq : 2 = (2 / R₀) * R₀ := by field_simp [hR0_pos.ne']
          have hmul := mul_le_mul_of_nonneg_left hw2_le.le (by positivity : 0 ≤ 2 / R₀)
          linarith only [heq, hmul]
        linarith only [h1, h2]
      have h1w_sq : (1 + w) ^ 2 ≤ (1 + 2 / R₀) ^ 2 * w₂ ^ 2 := by
        rw [← sq_abs (1 + w), ← sq_abs w₂]
        have hpow : |1 + w| ^ 2 ≤ ((1 + 2 / R₀) * |w₂|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1w_bdd 2
        linarith only [hpow]
      have hw2_gt2 : 2 < |w₂| := lt_of_le_of_lt hR₀ hw2_le
      have hw2_sq_gt1 : 1 < w₂ ^ 2 := by
        rw [← sq_abs w₂]
        nlinarith only [hw2_gt2]
      have hB_gt1 : 1 < (1 + 2 / R₀) ^ 2 * w₂ ^ 2 := by
        nlinarith only [h1_div_R0, hw2_sq_gt1]
      have hterm1_A :
          (1 + w) ^ 2 * Real.log ((1 + w) ^ 2) ≤
            ((1 + 2 / R₀) ^ 2 * w₂ ^ 2) * Real.log ((1 + 2 / R₀) ^ 2 * w₂ ^ 2) := by
        by_cases hsq1 : (1 + w) ^ 2 ≤ 1
        · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
            (Real.log_nonpos (sq_nonneg _) hsq1)).trans
            (mul_nonneg (by positivity) (Real.log_nonneg hB_gt1.le))
        · push Not at hsq1
          exact mul_le_mul h1w_sq (Real.log_le_log (zero_lt_one.trans hsq1) h1w_sq)
            (Real.log_nonneg hsq1.le) (by positivity)
      have hlog_prod :
          Real.log ((1 + 2 / R₀) ^ 2 * w₂ ^ 2) =
            Real.log ((1 + 2 / R₀) ^ 2) + Real.log (w₂ ^ 2) :=
        Real.log_mul (by positivity) (by positivity)
      have hterm1 :
          (1 + w) ^ 2 * Real.log ((1 + w) ^ 2) ≤
            (1 + 2 / R₀) ^ 2 * (w₂ ^ 2 * Real.log (w₂ ^ 2)) +
              ((1 + 2 / R₀) ^ 2 * Real.log ((1 + 2 / R₀) ^ 2)) * w₂ ^ 2 := by
        rw [hlog_prod] at hterm1_A
        linarith only [hterm1_A]
      have hterm2 : -2 * w - w ^ 2 ≤ (3 / R₀) * w₂ ^ 2 := by
        have hneg : -2 * w ≤ 2 * |w| := by linarith [neg_le_abs w]
        have h3 : 2 * |w| ≤ 3 * |w₂| := by linarith only [hw_le_1w2, hw2_gt2]
        have hmul : R₀ * |w₂| ≤ w₂ ^ 2 := by
          rw [← sq_abs w₂, sq]
          exact mul_le_mul_of_nonneg_right hw2_le.le (abs_nonneg w₂)
        have h4 : 3 * |w₂| ≤ (3 / R₀) * w₂ ^ 2 := by
          have heq : 3 * |w₂| = (3 / R₀) * (R₀ * |w₂|) := by field_simp [hR0_pos.ne']
          have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 3 / R₀)
          linarith only [heq, hmul2]
        linarith only [hneg, h3, h4, sq_nonneg w]
      have hK2_le : K₂ ≤ Mw₂ := by dsimp [Mw₂]; linarith only [hyoung_coeff_nn, hK₁_nonneg]
      have hif : (if R₀ < |w₂| then w₂ ^ 2 * Real.log (w₂ ^ 2) else 0) =
          w₂ ^ 2 * Real.log (w₂ ^ 2) := ite_eq_left_iff.mpr fun h ↦ (h hw2_le).elim
      rw [hif]
      have hmul_K2 := mul_le_mul_of_nonneg_right hK2_le (sq_nonneg w₂)
      have hphi_eq : phi w = (1 + w) ^ 2 * Real.log ((1 + w) ^ 2) + (-2 * w - w ^ 2) := by
        dsimp [phi]; ring
      have hK2_eq : K₂ * w₂ ^ 2 =
          ((1 + 2 / R₀) ^ 2 * Real.log ((1 + 2 / R₀) ^ 2)) * w₂ ^ 2 + (3 / R₀) * w₂ ^ 2 := by
        dsimp [K₂]; ring
      linarith only [hphi_eq, hterm1, hterm2, hK2_eq, hmul_K2, hw1_term_nonneg]

private lemma neg_sq_mul_log_split_bound {s θ' R₀ η w w₂ : ℝ}
    (hs0 : 0 < s) (hs2_exp : s ^ 2 ≤ Real.exp (-1))
    (hlog_theta : Real.log (1 / θ') = 4 * Real.log s⁻¹)
    (hlog_theta_ge : 4 ≤ Real.log (1 / θ'))
    (htail_supp : w₂ ≠ 0 → η / 4 < |w|) :
    (if |w₂| ≤ R₀ then -(w₂ ^ 2 * Real.log (w₂ ^ 2)) else 0) ≤
      ((1 / 2) * Real.log (1 / θ')) * w₂ ^ 2 +
        (if η / 4 < |w| then (1 / 2) * s ^ 2 * Real.log (1 / θ') else 0) := by
  have hrhs1 : 0 ≤ ((1 / 2) * Real.log (1 / θ')) * w₂ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hs2_log_nn : 0 ≤ (1 / 2) * s ^ 2 * Real.log (1 / θ') := by
    have hlog_nn : 0 ≤ Real.log (1 / θ') := by linarith
    positivity
  have hrhs2 : 0 ≤ (if η / 4 < |w| then (1 / 2) * s ^ 2 * Real.log (1 / θ') else 0) := by
    split_ifs <;> linarith
  by_cases hw2_R0 : |w₂| ≤ R₀
  · simp only [hw2_R0, ↓reduceIte]
    by_cases hw2_0 : w₂ = 0
    · simp only [hw2_0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Real.log_zero, mul_zero, neg_zero]
      linarith
    · have hw_tail : η / 4 < |w| := htail_supp hw2_0
      simp only [hw_tail, ↓reduceIte]
      by_cases hw2_ge1 : 1 ≤ |w₂|
      · have hsq_ge1 : 1 ≤ w₂ ^ 2 := by nlinarith [sq_abs w₂]
        have hnonpos : -(w₂ ^ 2 * Real.log (w₂ ^ 2)) ≤ 0 := by
          linarith [mul_nonneg (sq_nonneg w₂) (Real.log_nonneg hsq_ge1)]
        linarith
      · push Not at hw2_ge1
        by_cases hw2_gt_s : s < |w₂|
        · have hs2_lt : s ^ 2 < w₂ ^ 2 := by
            rw [← sq_abs w₂]
            exact pow_lt_pow_left₀ hw2_gt_s hs0.le (by norm_num)
          have hlog_le : Real.log (s ^ 2) ≤ Real.log (w₂ ^ 2) :=
            Real.log_le_log (sq_pos_of_ne_zero hs0.ne') hs2_lt.le
          have hs_log_eq : -Real.log (s ^ 2) = (1 / 2) * Real.log (1 / θ') := by
            have hinv : Real.log s = -Real.log s⁻¹ := by rw [Real.log_inv, neg_neg]
            rw [Real.log_pow, hinv, hlog_theta]
            push_cast
            ring
          have hlog_inv_le : -Real.log (w₂ ^ 2) ≤ (1 / 2) * Real.log (1 / θ') := by
            linarith
          have hmul := mul_le_mul_of_nonneg_left hlog_inv_le (sq_nonneg w₂)
          have hlhs : -(w₂ ^ 2 * Real.log (w₂ ^ 2)) = w₂ ^ 2 * (-Real.log (w₂ ^ 2)) := by ring
          linarith
        · push Not at hw2_gt_s
          have hw2_sq_pos : 0 < w₂ ^ 2 := sq_pos_of_ne_zero hw2_0
          have hw2_sq_le : w₂ ^ 2 ≤ s ^ 2 := by
            rw [← sq_abs w₂]
            exact pow_le_pow_left₀ (abs_nonneg _) hw2_gt_s 2
          have hmono := neg_mul_log_le_of_le_exp_neg_one hw2_sq_pos hw2_sq_le hs2_exp
          have hs_eq : -(s ^ 2 * Real.log (s ^ 2)) = (1 / 2) * s ^ 2 * Real.log (1 / θ') := by
            have hinv : Real.log s = -Real.log s⁻¹ := by rw [Real.log_inv, neg_neg]
            rw [Real.log_pow, hinv, hlog_theta]
            push_cast
            ring
          linarith
  · simp only [hw2_R0, ↓reduceIte]
    linarith

end PointwiseSplittingBounds

section ParameterConstants

private def sdEta (ε' : ℝ) : ℝ := ε' / 4
private def sdR0 (ε' : ℝ) : ℝ := max (8 / ε') 2

private def sdK1 (ε' : ℝ) : ℝ :=
  (4 / sdEta ε' ^ 2) *
    ((1 + 2 * sdR0 ε') ^ 2 * Real.log ((1 + 2 * sdR0 ε') ^ 2) + 4 * sdR0 ε')

private def sdK2 (ε' : ℝ) : ℝ :=
  (1 + 2 / sdR0 ε') ^ 2 * Real.log ((1 + 2 / sdR0 ε') ^ 2) + 3 / sdR0 ε'

private def sdMw2 (ε' : ℝ) : ℝ :=
  (2 + 2 * sdEta ε') * (1 + (sdEta ε')⁻¹) + sdK1 ε' + sdK2 ε'

private def sdK (ε' : ℝ) : ℝ :=
  2 * ((2 + 2 * sdEta ε') * (1 + sdEta ε') + sdMw2 ε' + 1)

private def sdB (ε' : ℝ) : ℝ :=
  (1 + 2 / sdR0 ε') ^ 2 * (8 / sdEta ε' ^ 2)

private def sdS (ε' : ℝ) : ℝ :=
  min (min (Real.exp (-sdK ε' / 4)) (Real.exp (-1))) (min (1 / 2) (ε' / (8 * sdB ε')))

private def sdThetaPrime (ε' : ℝ) : ℝ := sdS ε' ^ 4
private def sdTheta (ε' : ℝ) : ℝ := sdThetaPrime ε' / (1 + sdThetaPrime ε')
private def sdD0 (ε' : ℝ) : ℝ := min (1 / 2) (ε' * sdTheta ε')

private lemma sdEta_pos {ε' : ℝ} (hε' : 0 < ε') : 0 < sdEta ε' := by
  dsimp [sdEta]; positivity

private lemma sdEta_le_fourth {ε' : ℝ} (hε' : ε' ≤ 1) : sdEta ε' ≤ 1 / 4 := by
  dsimp [sdEta]; linarith

private lemma sdR0_ge_two (ε' : ℝ) : 2 ≤ sdR0 ε' := le_max_right _ _

private lemma sdMw2_nonneg {ε' : ℝ} (hε' : 0 < ε') : 0 ≤ sdMw2 ε' := by
  have hη : 0 < sdEta ε' := sdEta_pos hε'
  have hR0 : 2 ≤ sdR0 ε' := sdR0_ge_two ε'
  have h2R0 : 0 < 2 / sdR0 ε' := by positivity
  have hlog1 : 0 ≤ Real.log ((1 + 2 * sdR0 ε') ^ 2) := Real.log_nonneg (by nlinarith)
  have hlog2 : 0 ≤ Real.log ((1 + 2 / sdR0 ε') ^ 2) := Real.log_nonneg (by nlinarith)
  have hK1 : 0 ≤ sdK1 ε' := by dsimp [sdK1]; positivity
  have hK2 : 0 ≤ sdK2 ε' := by dsimp [sdK2]; positivity
  dsimp [sdMw2]; positivity

private lemma sdK_pos {ε' : ℝ} (hε' : 0 < ε') : 0 < sdK ε' := by
  have hη : 0 < sdEta ε' := sdEta_pos hε'
  have hMw2 : 0 ≤ sdMw2 ε' := sdMw2_nonneg hε'
  dsimp [sdK]; positivity

private lemma sdB_pos {ε' : ℝ} (hε' : 0 < ε') : 0 < sdB ε' := by
  have hη : 0 < sdEta ε' := sdEta_pos hε'
  have hR0 : 2 ≤ sdR0 ε' := sdR0_ge_two ε'
  have hpos : 0 < 1 + 2 / sdR0 ε' := by positivity
  dsimp [sdB]; positivity

private lemma sdS_pos {ε' : ℝ} (hε' : 0 < ε') : 0 < sdS ε' := by
  have hB := sdB_pos hε'
  dsimp [sdS]
  exact lt_min (lt_min (Real.exp_pos _) (Real.exp_pos _)) (lt_min (by norm_num) (by positivity))

private lemma sdS_le_half (ε' : ℝ) : sdS ε' ≤ 1 / 2 :=
  (min_le_right _ _).trans (min_le_left _ _)

private lemma sdS_le_exp_neg_one (ε' : ℝ) : sdS ε' ≤ Real.exp (-1) :=
  (min_le_left _ _).trans (min_le_right _ _)

private lemma sdS_le_exp_neg_k_div_four (ε' : ℝ) : sdS ε' ≤ Real.exp (-sdK ε' / 4) :=
  (min_le_left _ _).trans (min_le_left _ _)

private lemma sdS_le_eps_div_8B (ε' : ℝ) : sdS ε' ≤ ε' / (8 * sdB ε') :=
  (min_le_right _ _).trans (min_le_right _ _)

private lemma sdThetaPrime_pos {ε' : ℝ} (hε' : 0 < ε') : 0 < sdThetaPrime ε' :=
  pow_pos (sdS_pos hε') 4

private lemma sdThetaPrime_lt_one {ε' : ℝ} (hε' : 0 < ε') : sdThetaPrime ε' < 1 := by
  have hs := sdS_le_half ε'
  have hs0 := sdS_pos hε'
  have hpow : sdS ε' ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hs0.le hs 4
  dsimp [sdThetaPrime]
  linarith [hpow]

private lemma sdTheta_pos {ε' : ℝ} (hε' : 0 < ε') : 0 < sdTheta ε' := by
  have htp := sdThetaPrime_pos hε'
  dsimp [sdTheta]; positivity

private lemma sdTheta_lt_half {ε' : ℝ} (hε' : 0 < ε') : sdTheta ε' < 1 / 2 := by
  have htp := sdThetaPrime_pos hε'
  have htp1 := sdThetaPrime_lt_one hε'
  dsimp [sdTheta]
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma sdTheta_div_one_sub {ε' : ℝ} (hε' : 0 < ε') :
    sdTheta ε' / (1 - sdTheta ε') = sdThetaPrime ε' := by
  have htp := sdThetaPrime_pos hε'
  dsimp [sdTheta]
  field_simp [(by linarith : 1 + sdThetaPrime ε' ≠ 0)]
  ring

private lemma sdD0_pos {ε' : ℝ} (hε' : 0 < ε') : 0 < sdD0 ε' := by
  have hth := sdTheta_pos hε'
  dsimp [sdD0]
  exact lt_min (by norm_num) (mul_pos hε' hth)

private lemma sd_log_inv_thetaPrime {ε' : ℝ} (hε' : 0 < ε') :
    Real.log (1 / sdThetaPrime ε') = 4 * Real.log (sdS ε')⁻¹ := by
  have hs0 := sdS_pos hε'
  dsimp [sdThetaPrime]
  rw [one_div, Real.log_inv, Real.log_pow, Real.log_inv]
  push_cast
  ring

private lemma sd_log_inv_thetaPrime_ge_four {ε' : ℝ} (hε' : 0 < ε') :
    4 ≤ Real.log (1 / sdThetaPrime ε') := by
  have hs0 := sdS_pos hε'
  have hs_le := sdS_le_exp_neg_one ε'
  have hinv : Real.exp 1 ≤ (sdS ε')⁻¹ := by
    calc Real.exp 1 = (Real.exp (-1))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ ≤ (sdS ε')⁻¹ := inv_anti₀ hs0 hs_le
  have hlog : 1 ≤ Real.log (sdS ε')⁻¹ := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (sdS ε')⁻¹ := Real.log_le_log (Real.exp_pos 1) hinv
  rw [sd_log_inv_thetaPrime hε']
  linarith

private lemma sd_s_sq_le_exp_neg_one {ε' : ℝ} (hε' : 0 < ε') :
    sdS ε' ^ 2 ≤ Real.exp (-1) := by
  have hs0 := sdS_pos hε'
  have hs_le1 : sdS ε' ≤ 1 := (sdS_le_half ε').trans (by norm_num)
  have hsq : sdS ε' ^ 2 ≤ sdS ε' := by nlinarith
  exact hsq.trans (sdS_le_exp_neg_one ε')

private lemma sd_half_log_ge_half_k {ε' : ℝ} (hε' : 0 < ε') :
    sdK ε' / 2 ≤ (1 / 2) * Real.log (1 / sdThetaPrime ε') := by
  have hs0 := sdS_pos hε'
  have hs_le := sdS_le_exp_neg_k_div_four ε'
  have hinv : Real.exp (sdK ε' / 4) ≤ (sdS ε')⁻¹ := by
    calc Real.exp (sdK ε' / 4) = (Real.exp (-sdK ε' / 4))⁻¹ := by
          rw [show -sdK ε' / 4 = -(sdK ε' / 4) by ring, Real.exp_neg, inv_inv]
      _ ≤ (sdS ε')⁻¹ := inv_anti₀ hs0 hs_le
  have hlog : sdK ε' / 4 ≤ Real.log (sdS ε')⁻¹ := by
    calc sdK ε' / 4 = Real.log (Real.exp (sdK ε' / 4)) := (Real.log_exp _).symm
      _ ≤ Real.log (sdS ε')⁻¹ := Real.log_le_log (Real.exp_pos _) hinv
  rw [sd_log_inv_thetaPrime hε']
  linarith

private lemma sd_W2_coeff_nonpos {ε' : ℝ} (hε' : 0 < ε') :
    (2 + 2 * sdEta ε') * (1 + sdEta ε') + sdMw2 ε' +
      (1 + 2 / sdR0 ε') ^ 2 * (1 - (1 / 2) * Real.log (1 / sdThetaPrime ε')) ≤ 0 := by
  have hhalf_k := sd_half_log_ge_half_k hε'
  have hneg : 1 - (1 / 2) * Real.log (1 / sdThetaPrime ε') ≤
      -((2 + 2 * sdEta ε') * (1 + sdEta ε') + sdMw2 ε') := by
    dsimp [sdK] at hhalf_k
    linarith only [hhalf_k]
  have hR0 : 2 ≤ sdR0 ε' := sdR0_ge_two ε'
  have h2R0 : 0 < 2 / sdR0 ε' := by positivity
  have h1_le_R0sq : 1 ≤ (1 + 2 / sdR0 ε') ^ 2 := by nlinarith only [h2R0]
  have hmul : (1 + 2 / sdR0 ε') ^ 2 * (1 - (1 / 2) * Real.log (1 / sdThetaPrime ε')) ≤
      (1 + 2 / sdR0 ε') ^ 2 * (-((2 + 2 * sdEta ε') * (1 + sdEta ε') + sdMw2 ε')) :=
    mul_le_mul_of_nonneg_left hneg (sq_nonneg _)
  have hη := sdEta_pos hε'
  have hMw2 := sdMw2_nonneg hε'
  have hK_nn : 0 ≤ (2 + 2 * sdEta ε') * (1 + sdEta ε') + sdMw2 ε' := by positivity
  have hmul2 :
      (1 + 2 / sdR0 ε') ^ 2 * (-((2 + 2 * sdEta ε') * (1 + sdEta ε') + sdMw2 ε')) ≤
        1 * (-((2 + 2 * sdEta ε') * (1 + sdEta ε') + sdMw2 ε')) := by
    have := mul_le_mul_of_nonneg_right h1_le_R0sq hK_nn
    linarith only [this]
  linarith only [hmul, hmul2]

private lemma sd_B_mul_tail_le {ε' : ℝ} (hε' : 0 < ε') :
    sdB ε' * (sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε')) ≤ ε' / 2 := by
  have hs0 := sdS_pos hε'
  have hB0 := sdB_pos hε'
  have hlog_le : Real.log (sdS ε')⁻¹ ≤ (sdS ε')⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)]
  have hs_mul_log : sdS ε' * Real.log (sdS ε')⁻¹ ≤ 1 := by
    calc sdS ε' * Real.log (sdS ε')⁻¹ ≤ sdS ε' * (sdS ε')⁻¹ :=
          mul_le_mul_of_nonneg_left hlog_le hs0.le
      _ = 1 := mul_inv_cancel₀ hs0.ne'
  have h4B : 4 * sdB ε' * sdS ε' ≤ ε' / 2 := by
    have hmul := mul_le_mul_of_nonneg_left (sdS_le_eps_div_8B ε') (by positivity : 0 ≤ 4 * sdB ε')
    have heq : 4 * sdB ε' * (ε' / (8 * sdB ε')) = ε' / 2 := by
      field_simp [hB0.ne']
      ring
    linarith
  calc sdB ε' * (sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε'))
      = (4 * sdB ε' * sdS ε') * (sdS ε' * Real.log (sdS ε')⁻¹) := by
          rw [sd_log_inv_thetaPrime hε']; ring
    _ ≤ (4 * sdB ε' * sdS ε') * 1 :=
        mul_le_mul_of_nonneg_left hs_mul_log (by positivity)
    _ ≤ ε' / 2 := by linarith

private lemma sd_one_add_eta_sq_le {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) :
    (1 + sdEta ε') * (1 + sdEta ε') ≤ 1 + (9 / 16) * ε' := by
  dsimp [sdEta]
  nlinarith

private lemma sd_one_add_two_div_R0_sq_le {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) :
    (1 + 2 / sdR0 ε') ^ 2 ≤ 1 + (9 / 16) * ε' := by
  have hR0_ge : 8 / ε' ≤ sdR0 ε' := le_max_left _ _
  have hR0_pos : 0 < sdR0 ε' := by linarith [sdR0_ge_two ε']
  have h2R0 : 2 / sdR0 ε' ≤ ε' / 4 := by
    rw [div_le_div_iff₀ hR0_pos (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_left hR0_ge hε'0.le
    rw [mul_div_cancel₀ _ hε'0.ne'] at hmul
    linarith
  have hle : 1 + 2 / sdR0 ε' ≤ 1 + ε' / 4 := by linarith
  have hsq : (1 + 2 / sdR0 ε') ^ 2 ≤ (1 + ε' / 4) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  nlinarith

end ParameterConstants

section MainSmallDefectTheorem

private theorem unit_entropy_case_small_var {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {ε' M D : ℝ}
    (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hM : 0 ≤ M) (hD : D ≤ sdD0 ε')
    (hdlsi : DefectiveLogSobolevInequality μ M D) (hpoinc : Measure.PoincareInequality μ M)
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (hdu : MemLp (fun x ↦ ‖fderiv ℝ u x‖) 2 μ)
    (hu2 : Integrable (fun x ↦ u x ^ 2) μ)
    (hu2log : Integrable (fun x ↦ u x ^ 2 * Real.log (u x ^ 2)) μ)
    (hu_norm : ∫ x, u x ^ 2 ∂μ = 1) (hm_nonneg : 0 ≤ ∫ x, u x ∂μ)
    (hV_lt : variance u μ < sdTheta ε') :
    μ.entropy (fun x ↦ u x ^ 2) ≤ 2 * (1 + ε') * M * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  set m : ℝ := ∫ x, u x ∂μ
  have hu_memLp : MemLp u 2 μ :=
    (memLp_two_iff_integrable_sq hu.continuous.aestronglyMeasurable).mpr hu2
  have hu_int : Integrable u μ := hu_memLp.integrable one_le_two
  set V : ℝ := variance u μ
  have hV_eq : V = 1 - m ^ 2 := by
    dsimp [V, m]
    rw [variance_eq_sub hu_memLp]
    simp only [Pi.pow_apply]
    linarith [hu_norm]
  have hth_lt_half : sdTheta ε' < 1 / 2 := sdTheta_lt_half hε'0
  have hm2_gt : 1 / 2 < m ^ 2 := by linarith
  have hm_pos : 0 < m := by
    rcases eq_or_lt_of_le hm_nonneg with hm0 | hm_gt
    · exfalso; rw [← hm0] at hm2_gt; norm_num at hm2_gt
    · exact hm_gt
  set w : E → ℝ := fun x ↦ (u x - m) / m
  have hw : ContDiff ℝ ∞ w := (hu.sub contDiff_const).div_const m
  have hfd_w : ∀ x, fderiv ℝ w x = m⁻¹ • fderiv ℝ u x := by
    intro x
    have heq : w = fun y ↦ m⁻¹ * (u y - m) := by ext y; dsimp [w]; ring
    rw [heq]
    have hdiff : DifferentiableAt ℝ (fun y ↦ u y - m) x :=
      (hu.sub contDiff_const).differentiable (by simp) x
    rw [fderiv_const_mul hdiff, fderiv_sub_const m]
  have hdw : MemLp (fun x ↦ ‖fderiv ℝ w x‖) 2 μ := by
    have heq : (fun x ↦ ‖fderiv ℝ w x‖) = fun x ↦ m⁻¹ * ‖fderiv ℝ u x‖ := by
      ext x; rw [hfd_w x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    rw [heq]
    exact hdu.const_mul m⁻¹
  have hw_int : Integrable w μ := (hu_int.sub (integrable_const m)).div_const m
  have hw_mean : ∫ x, w x ∂μ = 0 := by
    dsimp [w]
    rw [integral_div, integral_sub hu_int (integrable_const m)]
    simp [m]
  have hw2_eq : (fun x ↦ w x ^ 2) = fun x ↦ (m ^ 2)⁻¹ * (u x - m) ^ 2 := by
    ext x; dsimp [w]; ring
  have hum2_eq : (fun x ↦ (u x - m) ^ 2) = fun x ↦ u x ^ 2 + (-2 * m * u x + m ^ 2) := by
    ext x; ring
  have hum2 : Integrable (fun x ↦ (u x - m) ^ 2) μ := by
    rw [hum2_eq]
    exact hu2.add ((hu_int.const_mul (-2 * m)).add (integrable_const (m ^ 2)))
  have hw2 : Integrable (fun x ↦ w x ^ 2) μ := by rw [hw2_eq]; exact hum2.const_mul _
  have hw_memLp : MemLp w 2 μ :=
    (memLp_two_iff_integrable_sq hw.continuous.aestronglyMeasurable).mpr hw2
  have hum2log : Integrable (fun x ↦ (u x - m) ^ 2 * Real.log ((u x - m) ^ 2)) μ :=
    integrable_sub_const_sq_mul_log hu_int hu2 hu2log m
  have hw2log_eq : (fun x ↦ w x ^ 2 * Real.log (w x ^ 2)) =
      fun x ↦ (m ^ 2)⁻¹ * ((u x - m) ^ 2 * Real.log ((u x - m) ^ 2)) +
        ((m ^ 2)⁻¹ * Real.log ((m ^ 2)⁻¹)) * (u x - m) ^ 2 := by
    ext x
    by_cases humx : u x - m = 0
    · simp [w, humx]
    · have humx2 : 0 < (u x - m) ^ 2 := sq_pos_of_ne_zero humx
      rw [congr_fun hw2_eq x, Real.log_mul (inv_ne_zero (sq_pos_of_ne_zero hm_pos.ne').ne')
        humx2.ne']
      ring
  have hw2log : Integrable (fun x ↦ w x ^ 2 * Real.log (w x ^ 2)) μ := by
    rw [hw2log_eq]; exact (hum2log.const_mul _).add (hum2.const_mul _)
  have h1w_eq : (fun x ↦ (1 + w x) ^ 2) = fun x ↦ (m ^ 2)⁻¹ * u x ^ 2 := by
    ext x; dsimp [w]; field_simp [hm_pos.ne']; ring
  have h1w2 : Integrable (fun x ↦ (1 + w x) ^ 2) μ := by rw [h1w_eq]; exact hu2.const_mul _
  have h1w2log_eq : (fun x ↦ (1 + w x) ^ 2 * Real.log ((1 + w x) ^ 2)) =
      fun x ↦ (m ^ 2)⁻¹ * (u x ^ 2 * Real.log (u x ^ 2)) +
        ((m ^ 2)⁻¹ * Real.log ((m ^ 2)⁻¹)) * u x ^ 2 := by
    ext x
    by_cases hux : u x = 0
    · have h1wx : 1 + w x = 0 := by dsimp [w]; field_simp [hm_pos.ne']; linarith
      simp [hux, h1wx]
    · have hux2 : 0 < u x ^ 2 := sq_pos_of_ne_zero hux
      rw [congr_fun h1w_eq x, Real.log_mul (inv_ne_zero (sq_pos_of_ne_zero hm_pos.ne').ne')
        hux2.ne']
      ring
  have h1w2log : Integrable (fun x ↦ (1 + w x) ^ 2 * Real.log ((1 + w x) ^ 2)) μ := by
    rw [h1w2log_eq]; exact (hu2log.const_mul _).add (hu2.const_mul _)
  have hgrad_u_eq : ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ = m ^ 2 * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ := by
    have heq : (fun x ↦ ‖fderiv ℝ w x‖ ^ 2) = fun x ↦ (m ^ 2)⁻¹ * ‖fderiv ℝ u x‖ ^ 2 := by
      ext x; rw [hfd_w x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]; ring
    rw [heq, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (sq_pos_of_ne_zero hm_pos.ne').ne',
      one_mul]
  have hent_u_eq : μ.entropy (fun x ↦ u x ^ 2) = m ^ 2 * μ.entropy (fun x ↦ (1 + w x) ^ 2) := by
    have heq : (fun x ↦ u x ^ 2) = fun x ↦ m ^ 2 * (1 + w x) ^ 2 := by
      ext x; rw [congr_fun h1w_eq x, ← mul_assoc, mul_inv_cancel₀
        (sq_pos_of_ne_zero hm_pos.ne').ne', one_mul]
    rw [heq, Measure.entropy_const_mul (sq_nonneg m) h1w2 h1w2log]
  suffices hw_goal :
      μ.entropy (fun x ↦ (1 + w x) ^ 2) ≤ 2 * (1 + ε') * M * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ by
    calc μ.entropy (fun x ↦ u x ^ 2) = m ^ 2 * μ.entropy (fun x ↦ (1 + w x) ^ 2) := hent_u_eq
      _ ≤ m ^ 2 * (2 * (1 + ε') * M * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hw_goal (sq_nonneg m)
      _ = 2 * (1 + ε') * M * (m ^ 2 * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ) := by ring
      _ = 2 * (1 + ε') * M * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by rw [hgrad_u_eq]
  set W : ℝ := ∫ x, w x ^ 2 ∂μ
  have hW_nonneg : 0 ≤ W := integral_nonneg fun _ ↦ sq_nonneg _
  have hW_eq_var : W = variance w μ := by
    dsimp [W]
    rw [variance_eq_sub hw_memLp, hw_mean]
    simp only [Pi.pow_apply]
    ring
  have hW_eq_V : W = V / m ^ 2 := by
    have hvar_u : V = ∫ x, (u x - m) ^ 2 ∂μ := by
      dsimp [V, m]
      rw [variance_eq_sub hu_memLp, hum2_eq,
        integral_add (f := fun x ↦ u x ^ 2) (g := fun x ↦ -2 * m * u x + m ^ 2)
          hu2 ((hu_int.const_mul (-2 * m)).add (integrable_const (m ^ 2))),
        integral_add (f := fun x ↦ -2 * m * u x) (g := fun _ ↦ m ^ 2)
          (hu_int.const_mul (-2 * m)) (integrable_const (m ^ 2)),
        integral_const_mul]
      simp only [Pi.pow_apply, integral_const, probReal_univ, one_smul]
      ring
    rw [show W = ∫ x, w x ^ 2 ∂μ from rfl, hw2_eq, integral_const_mul, ← hvar_u]
    ring
  have hW_lt : W < sdThetaPrime ε' := by
    rw [hW_eq_V, hV_eq, ← sdTheta_div_one_sub hε'0, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hV_lt, hV_eq]
  have hpoinc_w : W ≤ M * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ := by
    rw [hW_eq_var]; exact hpoinc.apply w hw hw_memLp hdw
  have hphi_int : Integrable (fun x ↦ phi (w x)) μ := by
    have heq : (fun x ↦ phi (w x)) =
        fun x ↦ (1 + w x) ^ 2 * Real.log ((1 + w x) ^ 2) - (2 * w x + w x ^ 2) := by
      ext x; dsimp [phi]; ring
    rw [heq]
    exact h1w2log.sub ((hw_int.const_mul 2).add hw2)
  have hent_le_phi : μ.entropy (fun x ↦ (1 + w x) ^ 2) ≤ ∫ x, phi (w x) ∂μ := by
    have hint_1w2 : ∫ x, (1 + w x) ^ 2 ∂μ = 1 + W := by
      have hexp : (fun x ↦ (1 + w x) ^ 2) = fun x ↦ (1 : ℝ) + (2 * w x + w x ^ 2) := by
        ext x; ring
      rw [hexp,
        integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ 2 * w x + w x ^ 2)
          (integrable_const (1 : ℝ)) ((hw_int.const_mul 2).add hw2),
        integral_add (f := fun x ↦ 2 * w x) (g := fun x ↦ w x ^ 2) (hw_int.const_mul 2) hw2,
        integral_const_mul, hw_mean]
      simp [W]
    have hint_phi : ∫ x, phi (w x) ∂μ =
        (∫ x, (1 + w x) ^ 2 * Real.log ((1 + w x) ^ 2) ∂μ) - W := by
      have heq : (fun x ↦ phi (w x)) =
          fun x ↦ (1 + w x) ^ 2 * Real.log ((1 + w x) ^ 2) - (2 * w x + w x ^ 2) := by
        ext x; dsimp [phi]; ring
      rw [heq,
        integral_sub (f := fun x ↦ (1 + w x) ^ 2 * Real.log ((1 + w x) ^ 2))
          (g := fun x ↦ 2 * w x + w x ^ 2) h1w2log ((hw_int.const_mul 2).add hw2),
        integral_add (f := fun x ↦ 2 * w x) (g := fun x ↦ w x ^ 2) (hw_int.const_mul 2) hw2,
        integral_const_mul, hw_mean]
      simp [W]
    have hlog_ineq : W ≤ (1 + W) * Real.log (1 + W) := by
      have h := Real.self_sub_one_le_mul_log (by linarith : 0 ≤ 1 + W)
      linarith
    rw [Measure.entropy_def, hint_1w2, hint_phi]
    linarith
  set η : ℝ := sdEta ε'
  set δ : ℝ := sdEta ε'
  set r : ℝ := η / 4
  set R₀ : ℝ := sdR0 ε'
  have hη_pos : 0 < η := sdEta_pos hε'0
  have hη_le : η ≤ 1 / 4 := sdEta_le_fourth hε'1
  have hδ_pos : 0 < δ := hη_pos
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hR0_ge : 2 ≤ R₀ := sdR0_ge_two ε'
  set w₁ : E → ℝ := fun x ↦ r * smoothSat (w x / r)
  set w₂ : E → ℝ := fun x ↦ w x - w₁ x
  have hw₁_smooth : ContDiff ℝ ∞ w₁ :=
    contDiff_const.mul (contDiff_smoothSat.comp (hw.div_const r))
  have hw₂_smooth : ContDiff ℝ ∞ w₂ := hw.sub hw₁_smooth
  have hw₁_bdd : ∀ x, |w₁ x| ≤ η / 2 := by
    intro x
    dsimp [w₁]
    rw [abs_mul, abs_of_pos hr_pos]
    have hle := (abs_smoothSat_le (w x / r)).trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hle hr_pos.le
    have hr2 : r * 2 = η / 2 := by dsimp [r]; ring
    linarith
  have habs_split : ∀ x, |w₁ x| + |w₂ x| = |w x| := by
    intro x
    have heq1 : |w₁ x| = r * |smoothSat (w x / r)| := by
      dsimp [w₁]; rw [abs_mul, abs_of_pos hr_pos]
    have heq2 : |w₂ x| = r * |w x / r - smoothSat (w x / r)| := by
      have hw2_eq : w₂ x = r * (w x / r - smoothSat (w x / r)) := by
        dsimp [w₂, w₁]; field_simp [hr_pos.ne']
      rw [hw2_eq, abs_mul, abs_of_pos hr_pos]
    rw [heq1, heq2, ← mul_add, abs_smoothSat_add_abs_sub, abs_div, abs_of_pos hr_pos,
      mul_div_cancel₀ _ hr_pos.ne']
  have hw₂_le_w : ∀ x, |w₂ x| ≤ |w x| := fun x ↦ by
    linarith [habs_split x, abs_nonneg (w₁ x)]
  have hw₂_supp : ∀ x, w₂ x ≠ 0 → η / 4 < |w x| := by
    intro x hx
    by_contra hle
    push Not at hle
    have hdiv : |w x / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      exact hle
    have hsat : smoothSat (w x / r) = w x / r := smoothSat_eq_self_of_abs_le_one hdiv
    have hw2_zero : w₂ x = 0 := by
      dsimp [w₂, w₁]
      rw [hsat, mul_div_cancel₀ _ hr_pos.ne', sub_self]
    exact hx hw2_zero
  have hη_tail : ∀ x, η < |w x| → η / 2 < |w₂ x| ∧ |w x| ≤ 2 * |w₂ x| := by
    intro x hx
    exact ⟨by linarith [habs_split x, hw₁_bdd x], by linarith [habs_split x, hw₁_bdd x]⟩
  have hfd_w₁ : ∀ x, fderiv ℝ w₁ x = satBump (w x / r) • fderiv ℝ w x := by
    intro x
    let α : E → ℝ := fun y ↦ r⁻¹ * w y
    have hw_at : DifferentiableAt ℝ w x := hw.differentiable (by simp) x
    have hα_at : HasFDerivAt α (r⁻¹ • fderiv ℝ w x) x :=
      hw_at.hasFDerivAt.const_smul r⁻¹
    have hsat_at : HasFDerivAt smoothSat
        (satBump (α x) • ContinuousLinearMap.id ℝ ℝ) (α x) := by
      convert (hasDerivAt_smoothSat (α x)).hasFDerivAt using 1
      exact ContinuousLinearMap.ext_ring (by simp)
    have hcomp : HasFDerivAt (fun y ↦ r * smoothSat (α y))
        (r • ((satBump (α x) • ContinuousLinearMap.id ℝ ℝ).comp (r⁻¹ • fderiv ℝ w x))) x :=
      (hsat_at.comp x hα_at).const_mul r
    have heq_w1 : (fun y ↦ r * smoothSat (α y)) = w₁ := by
      ext y; simp [w₁, α, div_eq_inv_mul]
    have hder_eq :
        r • ((satBump (α x) • ContinuousLinearMap.id ℝ ℝ).comp (r⁻¹ • fderiv ℝ w x)) =
          satBump (w x / r) • fderiv ℝ w x := by
      ext v
      simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
        Function.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      have heq_α : α x = w x / r := by dsimp [α]; ring
      rw [heq_α]
      field_simp [hr_pos.ne']
    rw [← heq_w1, hcomp.fderiv, hder_eq]
  have hfd_w₂ : ∀ x, fderiv ℝ w₂ x = (1 - satBump (w x / r)) • fderiv ℝ w x := by
    intro x
    have hw_at : DifferentiableAt ℝ w x := hw.differentiable (by simp) x
    have hw1_at : DifferentiableAt ℝ w₁ x := hw₁_smooth.differentiable (by simp) x
    change fderiv ℝ (fun y ↦ w y - w₁ y) x = _
    rw [fderiv_fun_sub hw_at hw1_at, hfd_w₁ x, sub_smul, one_smul]
  have hgrad_split : ∀ x, ‖fderiv ℝ w₁ x‖ ^ 2 + ‖fderiv ℝ w₂ x‖ ^ 2 ≤ ‖fderiv ℝ w x‖ ^ 2 := by
    intro x
    set a : ℝ := satBump (w x / r)
    have ha0 : 0 ≤ a := satBump_nonneg _
    have ha1 : a ≤ 1 := satBump_le_one _
    rw [hfd_w₁ x, hfd_w₂ x, norm_smul, norm_smul, Real.norm_of_nonneg ha0,
      Real.norm_of_nonneg (sub_nonneg.mpr ha1)]
    have ha_sq : a ^ 2 + (1 - a) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖fderiv ℝ w x‖]
  have hdw₁ : MemLp (fun x ↦ ‖fderiv ℝ w₁ x‖) 2 μ := by
    refine hdw.mono' (hw₁_smooth.continuous_fderiv (by simp)).norm.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), hfd_w₁ x, norm_smul,
      Real.norm_of_nonneg (satBump_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (satBump_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
  have hdw₂ : MemLp (fun x ↦ ‖fderiv ℝ w₂ x‖) 2 μ := by
    refine hdw.mono' (hw₂_smooth.continuous_fderiv (by simp)).norm.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), hfd_w₂ x, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr (satBump_le_one _))]
    exact (mul_le_mul_of_nonneg_right (by linarith [satBump_nonneg (w x / r)])
      (norm_nonneg _)).trans_eq (one_mul _)
  have hw₁_int : Integrable w₁ μ :=
    Integrable.of_bound hw₁_smooth.continuous.aestronglyMeasurable (η / 2)
      (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hw₁_bdd x)
  have hw₁2 : Integrable (fun x ↦ w₁ x ^ 2) μ :=
    Integrable.of_bound (hw₁_smooth.continuous.pow 2).aestronglyMeasurable ((η / 2) ^ 2)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hw₁_bdd x) 2)
  have hw₁_memLp : MemLp w₁ 2 μ :=
    (memLp_two_iff_integrable_sq hw₁_smooth.continuous.aestronglyMeasurable).mpr hw₁2
  have hw₂_int : Integrable w₂ μ := hw_int.sub hw₁_int
  have hw₂2 : Integrable (fun x ↦ w₂ x ^ 2) μ := by
    refine hw2.mono' (hw₂_smooth.continuous.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (w x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw₂_le_w x) 2
  have hw₂_memLp : MemLp w₂ 2 μ :=
    (memLp_two_iff_integrable_sq hw₂_smooth.continuous.aestronglyMeasurable).mpr hw₂2
  have hw₂2log : Integrable (fun x ↦ w₂ x ^ 2 * Real.log (w₂ x ^ 2)) μ := by
    have haes : AEStronglyMeasurable (fun x ↦ w₂ x ^ 2 * Real.log (w₂ x ^ 2)) μ :=
      hw₂2.aestronglyMeasurable.mul
        (Real.measurable_log.comp_aemeasurable hw₂2.aemeasurable).aestronglyMeasurable
    refine (hw2log.abs.add (integrable_const (1 : ℝ))).mono' haes (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have hsq : w₂ x ^ 2 ≤ w x ^ 2 := by
      rw [← sq_abs (w₂ x), ← sq_abs (w x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hw₂_le_w x) 2
    exact abs_mul_log_le_of_le (sq_nonneg _) hsq
  set W₂ : ℝ := ∫ x, w₂ x ^ 2 ∂μ
  have hW₂_nonneg : 0 ≤ W₂ := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hW₂_nonneg with hW₂_zero | hW₂_pos
  · have hw₂_sq_ae : (fun x ↦ w₂ x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hw₂2).mp hW₂_zero.symm
    have hw₂_ae : w₂ =ᵐ[μ] 0 := hw₂_sq_ae.mono fun x hx ↦ sq_eq_zero_iff.mp hx
    have hw_ae : w =ᵐ[μ] w₁ := hw₂_ae.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx
      dsimp [w₂] at hx
      linarith
    have hw₁_mean : ∫ x, w₁ x ∂μ = 0 := by rw [← integral_congr_ae hw_ae, hw_mean]
    have hphi_le_ae : (fun x ↦ phi (w x)) ≤ᵐ[μ] fun x ↦ (2 + 2 * η) * w₁ x ^ 2 := by
      refine hw_ae.mono fun x hx ↦ ?_
      dsimp only
      rw [hx]
      exact phi_le_quadratic_of_abs_le hη_pos.le (by linarith) ((hw₁_bdd x).trans (by linarith))
    have hint_phi_le : ∫ x, phi (w x) ∂μ ≤ (2 + 2 * η) * ∫ x, w₁ x ^ 2 ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono_ae hphi_int (hw₁2.const_mul _) hphi_le_ae
    have hvar_w₁ : ∫ x, w₁ x ^ 2 ∂μ = variance w₁ μ := by
      rw [variance_eq_sub hw₁_memLp, hw₁_mean]
      simp only [Pi.pow_apply]
      ring
    have hpoinc_w₁ : ∫ x, w₁ x ^ 2 ∂μ ≤ M * ∫ x, ‖fderiv ℝ w₁ x‖ ^ 2 ∂μ := by
      rw [hvar_w₁]; exact hpoinc.apply w₁ hw₁_smooth hw₁_memLp hdw₁
    have hgrad_w1_le : ∫ x, ‖fderiv ℝ w₁ x‖ ^ 2 ∂μ ≤ ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ := by
      refine integral_mono hdw₁.integrable_sq hdw.integrable_sq fun x ↦ ?_
      linarith [hgrad_split x, sq_nonneg ‖fderiv ℝ w₂ x‖]
    have hMgrad_nonneg : 0 ≤ M * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ :=
      mul_nonneg hM (integral_nonneg fun _ ↦ sq_nonneg _)
    calc μ.entropy (fun x ↦ (1 + w x) ^ 2)
        ≤ ∫ x, phi (w x) ∂μ := hent_le_phi
      _ ≤ (2 + 2 * η) * ∫ x, w₁ x ^ 2 ∂μ := hint_phi_le
      _ ≤ (2 + 2 * η) * (M * ∫ x, ‖fderiv ℝ w₁ x‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hpoinc_w₁ (by linarith)
      _ ≤ (2 + 2 * η) * (M * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad_w1_le hM) (by linarith)
      _ ≤ 2 * (1 + ε') * (M * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ) := by
          have hcoeff : 2 + 2 * η ≤ 2 * (1 + ε') := by dsimp [η, sdEta]; linarith
          exact mul_le_mul_of_nonneg_right hcoeff hMgrad_nonneg
      _ = 2 * (1 + ε') * M * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ := by ring
  · have hW₂_le_W : W₂ ≤ W := by
      refine integral_mono hw₂2 hw2 fun x ↦ ?_
      rw [← sq_abs (w₂ x), ← sq_abs (w x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hw₂_le_w x) 2
    have hW₂_lt_th' : W₂ < sdThetaPrime ε' := lt_of_le_of_lt hW₂_le_W hW_lt
    have hw₁_mean : ∫ x, w₁ x ∂μ = -∫ x, w₂ x ∂μ := by
      have heq : w₁ = fun x ↦ w x - w₂ x := by ext x; dsimp [w₂]; ring
      rw [heq, integral_sub hw_int hw₂_int, hw_mean, zero_sub]
    have hw₁_mean_sq : (∫ x, w₁ x ∂μ) ^ 2 ≤ W₂ := by
      rw [hw₁_mean, neg_sq]
      have hv : 0 ≤ variance w₂ μ := variance_nonneg w₂ μ
      rw [variance_eq_sub hw₂_memLp] at hv
      simp only [Pi.pow_apply] at hv
      dsimp [W₂]
      linarith only [hv]
    have hpoinc_w₁ : ∫ x, w₁ x ^ 2 ∂μ ≤ M * ∫ x, ‖fderiv ℝ w₁ x‖ ^ 2 ∂μ + W₂ := by
      have hvar := hpoinc.apply w₁ hw₁_smooth hw₁_memLp hdw₁
      rw [variance_eq_sub hw₁_memLp] at hvar
      simp only [Pi.pow_apply] at hvar
      linarith only [hvar, hw₁_mean_sq]
    set tailSet : Set E := {x | R₀ < |w₂ x|}
    set midSet : Set E := {x | |w₂ x| ≤ R₀}
    have htail_meas : MeasurableSet tailSet :=
      measurableSet_lt measurable_const hw₂_smooth.continuous.norm.measurable
    have hmid_meas : MeasurableSet midSet :=
      measurableSet_le hw₂_smooth.continuous.norm.measurable measurable_const
    set tailFun : E → ℝ := fun x ↦ if R₀ < |w₂ x| then w₂ x ^ 2 * Real.log (w₂ x ^ 2) else 0
    set midFun : E → ℝ :=
      fun x ↦ if |w₂ x| ≤ R₀ then -(w₂ x ^ 2 * Real.log (w₂ x ^ 2)) else 0
    have htail_int : Integrable tailFun μ := by
      change Integrable (tailSet.indicator (fun x ↦ w₂ x ^ 2 * Real.log (w₂ x ^ 2))) μ
      exact hw₂2log.indicator htail_meas
    have hmid_int : Integrable midFun μ := by
      change Integrable (midSet.indicator (fun x ↦ -(w₂ x ^ 2 * Real.log (w₂ x ^ 2)))) μ
      exact hw₂2log.neg.indicator hmid_meas
    have htail_eq :
        (fun x ↦ tailFun x) = fun x ↦ w₂ x ^ 2 * Real.log (w₂ x ^ 2) + midFun x := by
      ext x
      dsimp [tailFun, midFun]
      split_ifs with h1 h2
      · linarith
      · ring
      · ring
      · linarith
    have hmid_pt : ∀ x, midFun x ≤
        ((1 / 2) * Real.log (1 / sdThetaPrime ε')) * w₂ x ^ 2 +
          ((8 / η ^ 2) * (sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε'))) * w x ^ 2 := by
      intro x
      have hstep1 := neg_sq_mul_log_split_bound (sdS_pos hε'0) (sd_s_sq_le_exp_neg_one hε'0)
        (sd_log_inv_thetaPrime hε'0) (sd_log_inv_thetaPrime_ge_four hε'0)
        (hw₂_supp x) (R₀ := R₀)
      have hlog_ge4 := sd_log_inv_thetaPrime_ge_four hε'0
      have hstep2 :
          (if η / 4 < |w x| then (1 / 2) * sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε') else 0) ≤
            ((8 / η ^ 2) * (sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε'))) * w x ^ 2 := by
        split_ifs with hgt
        · have hsq_gt : (η / 4) ^ 2 < w x ^ 2 := by
            rw [← sq_abs (w x)]
            exact pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
          have h1_le : 1 ≤ (16 / η ^ 2) * w x ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_left hsq_gt.le (by positivity : 0 ≤ 16 / η ^ 2)
            have heq : (16 / η ^ 2) * (η / 4) ^ 2 = 1 := by field_simp [hη_pos.ne']; norm_num
            linarith only [hmul, heq]
          have hcoeff_nn : 0 ≤ (1 / 2) * sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε') := by
            have : 0 < sdS ε' := sdS_pos hε'0
            positivity
          calc (1 / 2) * sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε')
              = ((1 / 2) * sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε')) * 1 := (mul_one _).symm
            _ ≤ ((1 / 2) * sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε')) *
                  ((16 / η ^ 2) * w x ^ 2) :=
                mul_le_mul_of_nonneg_left h1_le hcoeff_nn
            _ = ((8 / η ^ 2) * (sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε'))) * w x ^ 2 := by
                ring
        · have hs0 := sdS_pos hε'0
          exact mul_nonneg (by positivity) (sq_nonneg _)
      exact hstep1.trans (add_le_add le_rfl hstep2)
    have hmid_int_le : ∫ x, midFun x ∂μ ≤
        ((1 / 2) * Real.log (1 / sdThetaPrime ε')) * W₂ +
          ((8 / η ^ 2) * (sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε'))) * W := by
      have hrhs_int : Integrable (fun x ↦
          ((1 / 2) * Real.log (1 / sdThetaPrime ε')) * w₂ x ^ 2 +
            ((8 / η ^ 2) * (sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε'))) * w x ^ 2) μ :=
        (hw₂2.const_mul _).add (hw2.const_mul _)
      have hle := integral_mono hmid_int hrhs_int hmid_pt
      rw [integral_add (f := fun x ↦ ((1 / 2) * Real.log (1 / sdThetaPrime ε')) * w₂ x ^ 2)
            (g := fun x ↦
              ((8 / η ^ 2) * (sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε'))) * w x ^ 2)
            (hw₂2.const_mul _) (hw2.const_mul _),
        integral_const_mul, integral_const_mul] at hle
      exact hle
    have hdlsi_w₂ : μ.entropy (fun x ↦ w₂ x ^ 2) ≤
        2 * M * ∫ x, ‖fderiv ℝ w₂ x‖ ^ 2 ∂μ + D * W₂ :=
      hdlsi w₂ hw₂_smooth hdw₂ hw₂2 hw₂2log
    have hD_le_one : D ≤ 1 := hD.trans ((min_le_left _ _).trans (by norm_num))
    have hW₂_log_le : W₂ * Real.log W₂ ≤ -Real.log (1 / sdThetaPrime ε') * W₂ := by
      have hlog_le : Real.log W₂ ≤ Real.log (sdThetaPrime ε') :=
        Real.log_le_log hW₂_pos hW₂_lt_th'.le
      have hlog_eq : Real.log (sdThetaPrime ε') = -Real.log (1 / sdThetaPrime ε') := by
        rw [one_div, Real.log_inv, neg_neg]
      rw [hlog_eq] at hlog_le
      linarith only [mul_le_mul_of_nonneg_left hlog_le hW₂_pos.le]
    have htail_bound : ∫ x, tailFun x ∂μ ≤
        2 * M * ∫ x, ‖fderiv ℝ w₂ x‖ ^ 2 ∂μ +
          (1 - (1 / 2) * Real.log (1 / sdThetaPrime ε')) * W₂ +
          ((8 / η ^ 2) * (sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε'))) * W := by
      rw [htail_eq,
        integral_add (f := fun x ↦ w₂ x ^ 2 * Real.log (w₂ x ^ 2)) (g := midFun)
          hw₂2log hmid_int]
      have hent_w2 : ∫ x, w₂ x ^ 2 * Real.log (w₂ x ^ 2) ∂μ =
          μ.entropy (fun x ↦ w₂ x ^ 2) + W₂ * Real.log W₂ := by
        rw [Measure.entropy_def]; dsimp [W₂]; ring
      rw [hent_w2]
      have hDW2 : D * W₂ ≤ W₂ :=
        (mul_le_mul_of_nonneg_right hD_le_one hW₂_pos.le).trans_eq (one_mul W₂)
      linarith only [hdlsi_w₂, hDW2, hW₂_log_le, hmid_int_le]
    have hpt_int_le : ∫ x, phi (w x) ∂μ ≤
        (2 + 2 * η) * (1 + δ) * ∫ x, w₁ x ^ 2 ∂μ + sdMw2 ε' * W₂ +
          (1 + 2 / R₀) ^ 2 * ∫ x, tailFun x ∂μ := by
      have hrhs_int : Integrable (fun x ↦
          (2 + 2 * η) * (1 + δ) * w₁ x ^ 2 + sdMw2 ε' * w₂ x ^ 2 +
            (1 + 2 / R₀) ^ 2 * tailFun x) μ :=
        ((hw₁2.const_mul _).add (hw₂2.const_mul _)).add (htail_int.const_mul _)
      have hle := integral_mono hphi_int hrhs_int fun x ↦ by
        simpa [η, δ, R₀, sdK1, sdK2, sdMw2, tailFun] using
          phi_pointwise_split_bound hη_pos hη_le hδ_pos hR0_ge (w := w x) (w₁ := w₁ x)
            (w₂ := w₂ x) (by dsimp [w₂]; ring) (hw₁_bdd x) (habs_split x) (hη_tail x)
      rw [integral_add (f := fun x ↦ (2 + 2 * η) * (1 + δ) * w₁ x ^ 2 + sdMw2 ε' * w₂ x ^ 2)
            (g := fun x ↦ (1 + 2 / R₀) ^ 2 * tailFun x)
            ((hw₁2.const_mul _).add (hw₂2.const_mul _)) (htail_int.const_mul _),
        integral_add (f := fun x ↦ (2 + 2 * η) * (1 + δ) * w₁ x ^ 2)
            (g := fun x ↦ sdMw2 ε' * w₂ x ^ 2) (hw₁2.const_mul _) (hw₂2.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul] at hle
      exact hle
    have htail_mul := mul_le_mul_of_nonneg_left htail_bound (sq_nonneg (1 + 2 / R₀))
    have hW2_coeff :
        (2 + 2 * η) * (1 + δ) + sdMw2 ε' +
          (1 + 2 / R₀) ^ 2 * (1 - (1 / 2) * Real.log (1 / sdThetaPrime ε')) ≤ 0 := by
      simpa [η, δ, R₀] using sd_W2_coeff_nonpos hε'0
    have hW2_term_nonpos :
        ((2 + 2 * η) * (1 + δ) + sdMw2 ε' +
          (1 + 2 / R₀) ^ 2 * (1 - (1 / 2) * Real.log (1 / sdThetaPrime ε'))) * W₂ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hW2_coeff hW₂_pos.le
    have hB_term :
        (1 + 2 / R₀) ^ 2 * ((8 / η ^ 2) * (sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε'))) * W ≤
          (ε' / 2) * W := by
      have hB_le := sd_B_mul_tail_le hε'0
      have heq : (1 + 2 / R₀) ^ 2 *
            ((8 / η ^ 2) * (sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε'))) =
          sdB ε' * (sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε')) := by
        dsimp [sdB, η, R₀]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hB_le hW_nonneg
    have hW_grad : (ε' / 2) * W ≤ (ε' / 2) * (M * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_left hpoinc_w (by positivity)
    have hgrad1_coeff : (2 + 2 * η) * (1 + δ) ≤ 2 * (1 + (9 / 16) * ε') := by
      have hsq := sd_one_add_eta_sq_le hε'0 hε'1
      dsimp [η, δ, sdEta] at hsq ⊢
      linarith only [hsq]
    have hgrad2_coeff : 2 * (1 + 2 / R₀) ^ 2 ≤ 2 * (1 + (9 / 16) * ε') := by
      have hsq := sd_one_add_two_div_R0_sq_le hε'0 hε'1
      dsimp [R₀] at hsq ⊢
      linarith only [hsq]
    have hgrad1_nn : 0 ≤ M * ∫ x, ‖fderiv ℝ w₁ x‖ ^ 2 ∂μ :=
      mul_nonneg hM (integral_nonneg fun _ ↦ sq_nonneg _)
    have hgrad2_nn : 0 ≤ M * ∫ x, ‖fderiv ℝ w₂ x‖ ^ 2 ∂μ :=
      mul_nonneg hM (integral_nonneg fun _ ↦ sq_nonneg _)
    have hgrad_sum_le :
        (∫ x, ‖fderiv ℝ w₁ x‖ ^ 2 ∂μ) + (∫ x, ‖fderiv ℝ w₂ x‖ ^ 2 ∂μ) ≤
          ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ := by
      rw [← integral_add hdw₁.integrable_sq hdw₂.integrable_sq]
      exact integral_mono (hdw₁.integrable_sq.add hdw₂.integrable_sq) hdw.integrable_sq
        hgrad_split
    have hMgrad_nn : 0 ≤ M * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ :=
      mul_nonneg hM (integral_nonneg fun _ ↦ sq_nonneg _)
    have hpoinc_mul :=
      mul_le_mul_of_nonneg_left hpoinc_w₁ (by positivity : 0 ≤ (2 + 2 * η) * (1 + δ))
    have hcomb_all :
        μ.entropy (fun x ↦ (1 + w x) ^ 2) ≤
          (2 + 2 * η) * (1 + δ) * (M * ∫ x, ‖fderiv ℝ w₁ x‖ ^ 2 ∂μ) +
            2 * (1 + 2 / R₀) ^ 2 * (M * ∫ x, ‖fderiv ℝ w₂ x‖ ^ 2 ∂μ) +
            ((2 + 2 * η) * (1 + δ) + sdMw2 ε' +
              (1 + 2 / R₀) ^ 2 * (1 - (1 / 2) * Real.log (1 / sdThetaPrime ε'))) * W₂ +
            (1 + 2 / R₀) ^ 2 *
              ((8 / η ^ 2) * (sdS ε' ^ 2 * Real.log (1 / sdThetaPrime ε'))) * W := by
      linarith only [hent_le_phi, hpt_int_le, hpoinc_mul, htail_mul]
    have h1 := mul_le_mul_of_nonneg_right hgrad1_coeff hgrad1_nn
    have h2 := mul_le_mul_of_nonneg_right hgrad2_coeff hgrad2_nn
    have h3 := mul_le_mul_of_nonneg_left hgrad_sum_le
      (by positivity : 0 ≤ 2 * (1 + (9 / 16) * ε') * M)
    have h4 := mul_le_mul_of_nonneg_right (by linarith only [hε'0] : 1 + (13 / 16) * ε' ≤ 1 + ε')
      hMgrad_nn
    linarith only [hcomb_all, hW2_term_nonpos, hB_term, hW_grad, h1, h2, h3, h4]

private theorem unit_entropy_le_of_defective_small_defect {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {ε' M D : ℝ}
    (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hM : 0 ≤ M) (hD : D ≤ sdD0 ε')
    (hdlsi : DefectiveLogSobolevInequality μ M D) (hpoinc : Measure.PoincareInequality μ M)
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (hdu : MemLp (fun x ↦ ‖fderiv ℝ u x‖) 2 μ)
    (hu2 : Integrable (fun x ↦ u x ^ 2) μ)
    (hu2log : Integrable (fun x ↦ u x ^ 2 * Real.log (u x ^ 2)) μ)
    (hu_norm : ∫ x, u x ^ 2 ∂μ = 1) (hm_nonneg : 0 ≤ ∫ x, u x ∂μ) :
    μ.entropy (fun x ↦ u x ^ 2) ≤ 2 * (1 + ε') * M * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  by_cases hV_ge : sdTheta ε' ≤ variance u μ
  · have hu_memLp : MemLp u 2 μ :=
      (memLp_two_iff_integrable_sq hu.continuous.aestronglyMeasurable).mpr hu2
    have hpoinc_u : variance u μ ≤ M * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ :=
      hpoinc.apply u hu hu_memLp hdu
    have hD_le_eps_th : D ≤ ε' * sdTheta ε' := hD.trans (min_le_right _ _)
    have hD_le : D ≤ ε' * (M * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ) := by
      calc D ≤ ε' * sdTheta ε' := hD_le_eps_th
        _ ≤ ε' * variance u μ := mul_le_mul_of_nonneg_left hV_ge hε'0.le
        _ ≤ ε' * (M * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_left hpoinc_u hε'0.le
    have hdlsi_u := hdlsi u hu hdu hu2 hu2log
    rw [hu_norm, mul_one] at hdlsi_u
    have hMgrad_nonneg : 0 ≤ M * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ :=
      mul_nonneg hM (integral_nonneg fun _ ↦ sq_nonneg _)
    calc μ.entropy (fun x ↦ u x ^ 2)
        ≤ 2 * M * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ + D := hdlsi_u
      _ ≤ 2 * M * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ + ε' * (M * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ) := by
          linarith only [hdlsi_u, hD_le]
      _ = (2 + ε') * (M * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ) := by ring
      _ ≤ (2 * (1 + ε')) * (M * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hε'0]) hMgrad_nonneg
      _ = 2 * (1 + ε') * M * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by ring
  · push Not at hV_ge
    exact unit_entropy_case_small_var hε'0 hε'1 hM hD hdlsi hpoinc hu hdu hu2 hu2log
      hu_norm hm_nonneg hV_ge

/-- Small-defect tightening for `Measure.LogSobolevInequality`: for every `ε > 0`, there exists
`D₀ > 0` such that any `(C, D)`-defective log-Sobolev inequality with `0 ≤ D ≤ D₀` and Poincaré
inequality with constant `CP` yield a log-Sobolev inequality with constant
`(1 + ε) * max C CP`. -/
theorem logSobolevInequality_of_defectiveLogSobolevInequality_small_defect
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ > 0, ∀ {μ : Measure E} [IsProbabilityMeasure μ] {C CP D : ℝ},
      0 ≤ C → 0 ≤ CP → 0 ≤ D → D ≤ D₀ →
      DefectiveLogSobolevInequality μ C D → Measure.PoincareInequality μ CP →
      μ.LogSobolevInequality ((1 + ε) * max C CP) := by
  set ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  refine ⟨sdD0 ε', sdD0_pos hε'0, ?_⟩
  intro μ _ C CP D hC hCP hD0 hD hdlsi hpoinc
  set M : ℝ := max C CP
  have hM : 0 ≤ M := le_trans hC (le_max_left _ _)
  have hdlsi_M : DefectiveLogSobolevInequality μ M D := hdlsi.mono (le_max_left _ _) le_rfl
  have hpoinc_M : Measure.PoincareInequality μ M := hpoinc.mono (le_max_right _ _)
  suffices hlsi : μ.LogSobolevInequality ((1 + ε') * M) from
    hlsi.mono (mul_le_mul_of_nonneg_right (by linarith only [hε'_le]) hM)
  rw [Measure.LogSobolevInequality_def]
  intro u hu hdu hu2 hu2log
  set N : ℝ := ∫ x, u x ^ 2 ∂μ
  have hN_nonneg : 0 ≤ N := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hN_nonneg with hN0 | hNpos
  · have hae : (fun x ↦ u x ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hu2).mp hN0.symm
    rw [Measure.entropy_congr_ae hae, Measure.entropy_zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  · set c : ℝ := (Real.sqrt N)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hNpos)
    have hc2 : c ^ 2 = N⁻¹ := by dsimp [c]; rw [inv_pow, Real.sq_sqrt hNpos.le]
    set u₁ : E → ℝ := fun x ↦ c * u x
    have hu₁ : ContDiff ℝ ∞ u₁ := contDiff_const.mul hu
    have hfd_u₁ : ∀ x, fderiv ℝ u₁ x = c • fderiv ℝ u x := fun x ↦
      fderiv_const_mul (hu.differentiable (by norm_num) x) c
    have hdu₁ : MemLp (fun x ↦ ‖fderiv ℝ u₁ x‖) 2 μ := by
      have heq : (fun x ↦ ‖fderiv ℝ u₁ x‖) = fun x ↦ c * ‖fderiv ℝ u x‖ := by
        ext x; rw [hfd_u₁ x, norm_smul, Real.norm_of_nonneg hc_pos.le]
      rw [heq]; exact hdu.const_mul c
    have hu₁2_eq : (fun x ↦ u₁ x ^ 2) = fun x ↦ c ^ 2 * u x ^ 2 := by
      ext x; dsimp [u₁]; ring
    have hu₁2 : Integrable (fun x ↦ u₁ x ^ 2) μ := by rw [hu₁2_eq]; exact hu2.const_mul _
    have hu₁2_int : ∫ x, u₁ x ^ 2 ∂μ = 1 := by
      rw [hu₁2_eq, integral_const_mul, hc2, inv_mul_cancel₀ hNpos.ne']
    have hu₁2log_eq : (fun x ↦ u₁ x ^ 2 * Real.log (u₁ x ^ 2)) =
        fun x ↦ c ^ 2 * (u x ^ 2 * Real.log (u x ^ 2)) +
          (c ^ 2 * Real.log (c ^ 2)) * u x ^ 2 := by
      ext x
      by_cases hux : u x = 0
      · simp [u₁, hux]
      · have hux2 : 0 < u x ^ 2 := sq_pos_of_ne_zero hux
        rw [congr_fun hu₁2_eq x, Real.log_mul (sq_pos_of_ne_zero hc_pos.ne').ne' hux2.ne']
        ring
    have hu₁2log : Integrable (fun x ↦ u₁ x ^ 2 * Real.log (u₁ x ^ 2)) μ := by
      rw [hu₁2log_eq]; exact (hu2log.const_mul _).add (hu2.const_mul _)
    have hstep : μ.entropy (fun x ↦ u₁ x ^ 2) ≤
        2 * (1 + ε') * M * ∫ x, ‖fderiv ℝ u₁ x‖ ^ 2 ∂μ := by
      by_cases hm : 0 ≤ ∫ x, u₁ x ∂μ
      · exact unit_entropy_le_of_defective_small_defect hε'0 hε'1 hM hD hdlsi_M hpoinc_M
          hu₁ hdu₁ hu₁2 hu₁2log hu₁2_int hm
      · push Not at hm
        set u₂ : E → ℝ := fun x ↦ -u₁ x
        have hu₂ : ContDiff ℝ ∞ u₂ := hu₁.neg
        have hfd_u₂ : ∀ x, fderiv ℝ u₂ x = -fderiv ℝ u₁ x := fun _ ↦ fderiv_fun_neg
        have hdu₂ : MemLp (fun x ↦ ‖fderiv ℝ u₂ x‖) 2 μ := by
          have heq : (fun x ↦ ‖fderiv ℝ u₂ x‖) = fun x ↦ ‖fderiv ℝ u₁ x‖ := by
            ext x; rw [hfd_u₂ x, norm_neg]
          rw [heq]; exact hdu₁
        have hu₂2_pt : ∀ x, u₂ x ^ 2 = u₁ x ^ 2 := fun x ↦ by dsimp [u₂]; ring
        have hu₂2_eq : (fun x ↦ u₂ x ^ 2) = fun x ↦ u₁ x ^ 2 := funext hu₂2_pt
        have hu₂_int_nonneg : 0 ≤ ∫ x, u₂ x ∂μ := by
          dsimp [u₂]; rw [integral_neg]; linarith
        have hbound := unit_entropy_le_of_defective_small_defect hε'0 hε'1 hM hD hdlsi_M
          hpoinc_M hu₂ hdu₂ (hu₂2_eq ▸ hu₁2) (by simp only [hu₂2_pt]; exact hu₁2log)
          (by simp only [hu₂2_pt]; exact hu₁2_int) hu₂_int_nonneg
        have hgrad_eq : ∫ x, ‖fderiv ℝ u₂ x‖ ^ 2 ∂μ = ∫ x, ‖fderiv ℝ u₁ x‖ ^ 2 ∂μ := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only; rw [hfd_u₂ x, norm_neg]
        rw [hu₂2_eq, hgrad_eq] at hbound
        exact hbound
    rw [hu₁2_eq, Measure.entropy_const_mul (sq_nonneg c) hu2 hu2log] at hstep
    have hgrad_int : ∫ x, ‖fderiv ℝ u₁ x‖ ^ 2 ∂μ = c ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
      have heq : (fun x ↦ ‖fderiv ℝ u₁ x‖ ^ 2) = fun x ↦ c ^ 2 * ‖fderiv ℝ u x‖ ^ 2 := by
        ext x; rw [hfd_u₁ x, norm_smul, Real.norm_of_nonneg hc_pos.le]; ring
      rw [heq, integral_const_mul]
    rw [hgrad_int] at hstep
    have hmul := mul_le_mul_of_nonneg_left hstep hNpos.le
    have hcancel : ∀ a : ℝ, N * (c ^ 2 * a) = a := fun a ↦ by
      rw [← mul_assoc, hc2, mul_inv_cancel₀ hNpos.ne', one_mul]
    rw [hcancel] at hmul
    calc μ.entropy (fun x ↦ u x ^ 2)
        ≤ N * (2 * (1 + ε') * M * (c ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ)) := hmul
      _ = 2 * (1 + ε') * M * (N * (c ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ)) := by ring
      _ = 2 * (1 + ε') * M * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by rw [hcancel]
      _ = 2 * ((1 + ε') * M) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by ring

/-- Small-defect variance-splitting tightening for defective log-Sobolev inequalities: for any
`ε > 0`, there exists `D₀ > 0` such that if `μ` satisfies a `(C, D)`-defective log-Sobolev
inequality with `0 ≤ D ≤ D₀` and a Poincaré inequality with constant `CP`, then
`Measure.logSobolevConstant μ ≤ ENNReal.ofReal ((1 + ε) * max C CP)`. -/
theorem logSobolevConstant_le_of_defectiveLogSobolevInequality_small_defect
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ > 0, ∀ {μ : Measure E} [IsProbabilityMeasure μ] {C CP D : ℝ},
      0 ≤ C → 0 ≤ CP → 0 ≤ D → D ≤ D₀ →
      DefectiveLogSobolevInequality μ C D → Measure.PoincareInequality μ CP →
      Measure.logSobolevConstant μ ≤ ENNReal.ofReal ((1 + ε) * max C CP) := by
  obtain ⟨D₀, hD₀_pos, hlsi⟩ :=
    logSobolevInequality_of_defectiveLogSobolevInequality_small_defect (E := E) hε
  refine ⟨D₀, hD₀_pos, ?_⟩
  intro μ _ C CP D hC hCP hD0 hD hdlsi hpoinc
  have hineq := hlsi hC hCP hD0 hD hdlsi hpoinc
  have hnonneg : 0 ≤ (1 + ε) * max C CP :=
    mul_nonneg (by linarith) (le_trans hC (le_max_left _ _))
  let L : ℝ≥0 := ⟨(1 + ε) * max C CP, hnonneg⟩
  have hineq_nn : μ.LogSobolevInequality L := hineq
  exact hineq_nn.logSobolevConstant_le.trans_eq ENNReal.ofReal_coe_nnreal.symm

end MainSmallDefectTheorem

end Papers.arxiv_2411_11415
