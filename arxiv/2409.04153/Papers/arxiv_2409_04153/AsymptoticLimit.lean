module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ramsey, "A Stackelberg Game based on
   the Secretary Problem: Optimal Response is History Dependent", arXiv:2409.04153 (v1),
   https://arxiv.org/abs/2409.04153. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04153.SecretaryBasics
public import Papers.arxiv_2409_04153.Asymptotics
public import Papers.arxiv_2409_04153.MemoryBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# General Revealed-Rank Bracketing and Unlimited-Memory Limit $v^\infty$

This module establishes the general finite-to-infinite-memory comparison and unlimited-memory
limit theory from Sections 5.1–5.2 of Ramsey (`arXiv:2409.04153v1`):

1. **General revealed-rank bracketing (Sections 5.1–5.2)**:
   - Antitonicity of `upperU1` and `upperU2` on `[e^{-1}, \infty)`, `asympY ≤ upperU2 ≤ upperU1` on
     `[e^{-1}, 1]`, and integral dominance inequalities for `upperU1`, `upperU2`.
   - For every memory capacity `k : ℕ`, `m ≤ k`, and `t ∈ [e^{-1}, 1]`,
     `memTruncValue k m t ≤ (m * upperU1 t + upperU2 t) / (m + 1)`.
   - Consequently `memTruncPostPre k (e^{-1}) ≤ upperUNeg1 (e^{-1})`, `memTruncC k ≤ upperC3`,
     and `memTruncPreValue k 0 < upperUNeg1 0` for **all** `k : ℕ`.
2. **Unlimited-memory limit $v^\infty$ (`asympInfValue`, `asympInfPostPre`, `asympInfT0`)**:
   - Monotonicity of `memTruncValue K m t`, `memTruncPostPre K t`, and `memTruncPreValue K t` in
     the truncation capacity `K`, convergence to their suprema (`tendsto_atTop_ciSup`), and the
     limit bound `asympInfT0 ≤ upperUNeg1 0`.

## Main declarations and source correspondence

* `\label{upper}`, `\label{lower}` (`sec_inc.tex`, lines 1276–1277, 1353–1354, 1552–1553):
  `upperU2_le_upperU1`, `upperU1_antitoneOn`, `upperU2_antitoneOn`, `asympY_le_upperU2`,
  `memTruncValue_le_upperU`, `memTruncPreValue_lt_upperUNeg1_zero`, `asympInfValue`,
  `asympInfPostPre`, `asympInfT0`, `asympInfPreValue`, `asympInfT0_le_upperUNeg1_zero`.
-/

public section

namespace Papers.arxiv_2409_04153

open Filter Set MeasureTheory intervalIntegral

private theorem intble_Ioi {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact hf.mono fun _ hx ↦ lt_of_lt_of_le (lt_min ha hb) hx.1

private theorem antitoneOn_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ContinuousOn f s) (hd : ∀ x ∈ interior s, HasDerivAt f (f' x) x)
    (hn : ∀ x ∈ interior s, f' x ≤ 0) : AntitoneOn f s :=
  antitoneOn_of_deriv_nonpos hs hf (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hd x hx).deriv]; exact hn x hx)

private theorem asympThreshold_anti_m {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    asympThreshold n ≤ asympThreshold m := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · exact le_trans (asympThreshold_succ_lt (by omega)).le (ih (by omega))

private theorem upperC1_eq : upperC1 = 1 - asympThreshold 1 - (asympThreshold 1) ^ 2 / 2 := rfl
private theorem upperT0_eq : upperT0 = Real.exp (upperC3 - 1) := rfl
private theorem upperU1_eq (t : ℝ) : upperU1 t = -t * Real.log t := rfl
private theorem upperU2_eq (t : ℝ) : upperU2 t =
    if t < asympThreshold 1 then upperC1 * t + t * (Real.log t) ^ 2 / 2 else t * (1 - t) := rfl

/-! ### Part 1: Revealed-rank upper-bound properties and `memTruncValue ≤ u` -/

/-- On `[e^{-1}, 1]`, the revealed-rank rank-`2` value satisfies `upperU2 s ≤ upperU1 s`. -/
theorem upperU2_le_upperU1 {s : ℝ} (hs : s ∈ Icc (Real.exp (-1)) 1) :
    upperU2 s ≤ upperU1 s := by
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos (-1)) hs.1
  rw [upperU2_eq, upperU1_eq]
  by_cases hlt : s < asympThreshold 1
  · simp only [hlt, ↓reduceIte]
    have hlog_lo : -1 ≤ Real.log s := by
      have := Real.log_le_log (Real.exp_pos (-1)) hs.1; rwa [Real.log_exp] at this
    have hlog_hi : Real.log s ≤ -asympThreshold 1 := by
      have := Real.log_le_log hs0 hlt.le; linarith [neg_log_asympThreshold_one]
    have hsq : (Real.log s + 1) ^ 2 ≤ (1 - asympThreshold 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have ht1 : (0.5671 : ℝ) < asympThreshold 1 := asympThreshold_one_bounds.1
    rw [upperC1_eq]
    have hdiff : 0 ≤ -Real.log s - (1 - asympThreshold 1 - (asympThreshold 1) ^ 2 / 2 +
        (Real.log s) ^ 2 / 2) := by linarith
    nlinarith
  · simp only [hlt, ↓reduceIte]
    have hlog := Real.log_le_sub_one_of_pos hs0
    nlinarith

/-- On `[e^{-1}, \infty)`, `upperU1` is antitone (non-increasing). -/
theorem upperU1_antitoneOn : AntitoneOn upperU1 (Ici (Real.exp (-1))) := by
  refine antitoneOn_of_hasDerivAt_nonpos (f' := fun s ↦ -Real.log s - 1) (convex_Ici _)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · have hs0 : s ≠ 0 := (lt_of_lt_of_le (Real.exp_pos (-1)) hs).ne'
    rw [funext upperU1_eq]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  · rw [interior_Ici] at hs
    have hs0 : 0 < s := lt_trans (Real.exp_pos (-1)) hs
    have h := ((hasDerivAt_id' s).mul (Real.hasDerivAt_log hs0.ne')).neg
    convert h using 1
    · ext x; simp [upperU1_eq]
    · field_simp [hs0.ne']; ring
  · rw [interior_Ici] at hs
    have hlog : -1 ≤ Real.log s := by
      have := Real.log_le_log (Real.exp_pos (-1)) hs.le; rwa [Real.log_exp] at this
    linarith

/-- On `[e^{-1}, \infty)`, `upperU2` is antitone (non-increasing). -/
theorem upperU2_antitoneOn : AntitoneOn upperU2 (Ici (Real.exp (-1))) := by
  set t1 := asympThreshold 1
  have hexp_lt : Real.exp (-1) < t1 := exp_neg_one_lt_asympThreshold le_rfl
  have ht1_lo : (0.5671 : ℝ) < t1 := asympThreshold_one_bounds.1
  set fL : ℝ → ℝ := fun t ↦ upperC1 * t + t * (Real.log t) ^ 2 / 2
  set fR : ℝ → ℝ := fun t ↦ t * (1 - t)
  have hfL_anti : AntitoneOn fL (Icc (Real.exp (-1)) t1) := by
    refine antitoneOn_of_hasDerivAt_nonpos (f' := fun s ↦ upperC1 + (Real.log s) ^ 2 / 2 +
        Real.log s) (convex_Icc _ _) (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hs0 : s ≠ 0 := (lt_of_lt_of_le (Real.exp_pos (-1)) hs.1).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    · rw [interior_Icc] at hs
      have hs0 : 0 < s := lt_trans (Real.exp_pos (-1)) hs.1
      have h1 : HasDerivAt (fun x : ℝ ↦ upperC1 * x) upperC1 s := by
        simpa using (hasDerivAt_id' s).const_mul upperC1
      have hlog2 : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2) (2 * Real.log s * s⁻¹) s := by
        convert (Real.hasDerivAt_log hs0.ne').pow 2 using 1; norm_num
      have h2 : HasDerivAt (fun x : ℝ ↦ x * (Real.log x) ^ 2 / 2)
          ((Real.log s) ^ 2 / 2 + Real.log s) s := by
        convert ((hasDerivAt_id' s).mul hlog2).div_const 2 using 1
        field_simp [hs0.ne']
      convert h1.add h2 using 1; ring
    · rw [interior_Icc] at hs
      have hs0 : 0 < s := lt_trans (Real.exp_pos (-1)) hs.1
      have hlog_lo : -1 ≤ Real.log s := by
        have := Real.log_le_log (Real.exp_pos (-1)) hs.1.le; rwa [Real.log_exp] at this
      have hlog_hi : Real.log s ≤ -t1 := by
        have := Real.log_le_log hs0 hs.2.le; linarith [neg_log_asympThreshold_one]
      have hsq : (Real.log s + 1) ^ 2 ≤ (1 - t1) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hC1 : upperC1 = 1 - t1 - t1 ^ 2 / 2 := rfl
      linarith
  have hfR_anti : AntitoneOn fR (Ici t1) := by
    refine antitoneOn_of_hasDerivAt_nonpos (f' := fun s ↦ 1 - 2 * s) (convex_Ici _)
      (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
      (fun s _ ↦ ?_) (fun s hs ↦ ?_)
    · have h1 : HasDerivAt (fun x : ℝ ↦ x - x ^ 2) (1 - 2 * s) s := by
        convert (hasDerivAt_id' s).sub (hasDerivAt_pow 2 s) using 1; norm_num
      convert h1 using 1; ext x; ring
    · rw [interior_Ici] at hs; change t1 < s at hs; linarith
  have heqL : ∀ {t : ℝ}, t < t1 → upperU2 t = fL t := fun {t} h ↦ by
    simp [upperU2_eq, fL, show t < asympThreshold 1 from h]
  have heqR : ∀ {t : ℝ}, t1 ≤ t → upperU2 t = fR t := fun {t} h ↦ by
    simp [upperU2_eq, fR, not_lt.mpr (show asympThreshold 1 ≤ t from h)]
  have hmatch : fL t1 = fR t1 := by simpa [fL, fR, asympY_apply] using upperU2_boundary_at_t1
  intro a ha b hb hab
  by_cases ha_lt : a < t1 <;> by_cases hb_lt : b < t1
  · rw [heqL ha_lt, heqL hb_lt]; exact hfL_anti ⟨ha, ha_lt.le⟩ ⟨hb, hb_lt.le⟩ hab
  · push Not at hb_lt
    rw [heqL ha_lt, heqR hb_lt]
    have h1 := hfL_anti ⟨ha, ha_lt.le⟩ ⟨hexp_lt.le, le_rfl⟩ ha_lt.le
    have h2 := hfR_anti le_rfl hb_lt hb_lt
    linarith
  · exfalso; exact ha_lt (lt_of_le_of_lt hab hb_lt)
  · push Not at ha_lt hb_lt
    rw [heqR ha_lt, heqR hb_lt]; exact hfR_anti ha_lt hb_lt hab

/-- On `[e^{-1}, 1]`, `asympY s ≤ upperU2 s`. -/
theorem asympY_le_upperU2 {s : ℝ} (hs : s ∈ Icc (Real.exp (-1)) 1) :
    asympY s ≤ upperU2 s := by
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos (-1)) hs.1
  rw [asympY_apply, upperU2_eq]
  split_ifs with hlt
  · set t1 := asympThreshold 1
    set g : ℝ → ℝ := fun x ↦ x + (Real.log x) ^ 2 / 2
    have hg_anti : AntitoneOn g (Icc (Real.exp (-1)) t1) := by
      refine antitoneOn_of_hasDerivAt_nonpos (f' := fun x ↦ 1 + Real.log x / x)
        (convex_Icc _ _) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · have hx0 : x ≠ 0 := (lt_of_lt_of_le (Real.exp_pos (-1)) hx.1).ne'
        exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
      · rw [interior_Icc] at hx
        have hx0 : 0 < x := lt_trans (Real.exp_pos (-1)) hx.1
        have hlog2 : HasDerivAt (fun z : ℝ ↦ (Real.log z) ^ 2) (2 * Real.log x * x⁻¹) x := by
          convert (Real.hasDerivAt_log hx0.ne').pow 2 using 1; norm_num
        convert (hasDerivAt_id' x).add (hlog2.div_const 2) using 1
        field_simp [hx0.ne']
      · rw [interior_Icc] at hx
        have hx0 : 0 < x := lt_trans (Real.exp_pos (-1)) hx.1
        have hlog_x : Real.log x ≤ -t1 := by
          have := Real.log_le_log hx0 hx.2.le; linarith [neg_log_asympThreshold_one]
        rw [show 1 + Real.log x / x = (x + Real.log x) / x by field_simp [hx0.ne']]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hx0.le
    have hgt : g t1 ≤ g s := hg_anti ⟨hs.1, hlt.le⟩
      ⟨(exp_neg_one_lt_asympThreshold le_rfl).le, le_rfl⟩ hlt.le
    have hlog_t1 : Real.log t1 = -t1 := by linarith [neg_log_asympThreshold_one]
    have hgt' : t1 + t1 ^ 2 / 2 ≤ s + (Real.log s) ^ 2 / 2 := by
      simpa [g, hlog_t1] using hgt
    have hC1 : upperC1 = 1 - t1 - t1 ^ 2 / 2 := rfl
    nlinarith
  · exact le_rfl

private theorem upperU1_le_id {s : ℝ} (hs : Real.exp (-1) ≤ s) : upperU1 s ≤ s := by
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos (-1)) hs
  have hlog : -1 ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos (-1)) hs; rwa [Real.log_exp] at this
  rw [upperU1_eq]; nlinarith

private theorem continuousOn_upperU1 : ContinuousOn upperU1 (Ioi 0) := fun s hs ↦ by
  have hs0 : s ≠ 0 := hs.ne'; rw [funext upperU1_eq]
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))

private theorem continuousOn_upperU2_Ioi : ContinuousOn upperU2 (Ioi 0) := by
  have h1 : ContinuousOn (fun x ↦ upperC1 * x + x * (Real.log x) ^ 2 / 2) (Ioi 0) :=
    fun x hx ↦ by
      have hx0 : x ≠ 0 := hx.ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have h2 : ContinuousOn (fun x : ℝ ↦ x * (1 - x)) (Ioi 0) := by fun_prop
  intro x hx
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  rcases lt_trichotomy x (asympThreshold 1) with hlt | rfl | hgt
  · obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp (h1 x hx) ε hε
    refine ⟨min δ (asympThreshold 1 - x), lt_min hδ (sub_pos.mpr hlt), fun y hy hd ↦ ?_⟩
    have hya : y < asympThreshold 1 := by
      linarith [(abs_lt.mp (lt_of_lt_of_le (Real.dist_eq y x ▸ hd) (min_le_right _ _))).2]
    simpa [upperU2_eq, hlt, hya] using hb hy (lt_of_lt_of_le hd (min_le_left _ _))
  · obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (h1 (asympThreshold 1) hx) ε hε
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (h2 (asympThreshold 1) hx) ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hd ↦ ?_⟩
    by_cases hya : y < asympThreshold 1
    · have hmatch : upperC1 * asympThreshold 1 +
          asympThreshold 1 * (Real.log (asympThreshold 1)) ^ 2 / 2 =
          asympThreshold 1 * (1 - asympThreshold 1) := by
        simpa [asympY_apply] using upperU2_boundary_at_t1
      simpa [upperU2_eq, hya, hmatch] using hb₁ hy (lt_of_lt_of_le hd (min_le_left _ _))
    · simpa [upperU2_eq, hya] using hb₂ hy (lt_of_lt_of_le hd (min_le_right _ _))
  · obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp (h2 x hx) ε hε
    refine ⟨min δ (x - asympThreshold 1), lt_min hδ (sub_pos.mpr hgt), fun y hy hd ↦ ?_⟩
    have hya : ¬y < asympThreshold 1 := by
      linarith [(abs_lt.mp (lt_of_lt_of_le (Real.dist_eq y x ▸ hd) (min_le_right _ _))).1]
    simpa [upperU2_eq, not_lt.mpr hgt.le, hya] using hb hy (lt_of_lt_of_le hd (min_le_left _ _))

private theorem upperU1_integral_ge {a t : ℝ} (ht_lo : Real.exp (-1) ≤ t)
    (hta : t ≤ a) (ha1 : a ≤ 1) :
    (∫ s in t..a, t * upperU1 s / s ^ 2) + (∫ s in a..1, t * s / s ^ 2) ≤ upperU1 t := by
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos (-1)) ht_lo
  have ha0 : 0 < a := lt_of_lt_of_le ht0 hta
  have hc1 : ContinuousOn (fun s ↦ t * upperU1 s / s ^ 2) (Ioi 0) := fun s hs ↦
    (continuousOn_const.mul continuousOn_upperU1 s hs).div
      ((continuous_pow 2).continuousWithinAt) (pow_ne_zero 2 hs.ne')
  have hc2 : ContinuousOn (fun s ↦ t * s / s ^ 2) (Ioi 0) := fun s hs ↦ by
    have h0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hmono : (∫ s in t..a, t * upperU1 s / s ^ 2) ≤ ∫ s in t..a, t * s / s ^ 2 := by
    refine integral_mono_on hta (intble_Ioi hc1 ht0 ha0) (intble_Ioi hc2 ht0 ha0) fun s hs ↦ ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (upperU1_le_id (le_trans ht_lo hs.1)) ht0.le) (sq_nonneg s)
  have hsum : (∫ s in t..a, t * s / s ^ 2) + (∫ s in a..1, t * s / s ^ 2) = upperU1 t := by
    rw [integral_add_adjacent_intervals (intble_Ioi hc2 ht0 ha0) (intble_Ioi hc2 ha0 zero_lt_one)]
    have hcongr : (∫ s in t..1, t * s / s ^ 2) = ∫ s in t..1, asympRank1Density t s * s := by
      congr 1; ext s; rw [asympRank1Density_apply]; ring
    rw [hcongr, integral_asympRank1Density_mul_self ht0 (le_trans hta ha1), asympZ_apply,
      upperU1_eq]
  linarith

private theorem upperU2_integral_ge {a t : ℝ} (ht_lo : Real.exp (-1) ≤ t)
    (hta : t ≤ a) (ha_t1 : a ≤ asympThreshold 1) :
    (∫ s in t..a, t ^ 2 * (upperU1 s + upperU2 s) / s ^ 3) +
      (∫ s in a..1, t ^ 2 / s ^ 2) ≤ upperU2 t := by
  set t1 := asympThreshold 1
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos (-1)) ht_lo
  have ha0 : 0 < a := lt_of_lt_of_le ht0 hta
  have ht1_pos : 0 < t1 := asympThreshold_pos le_rfl
  have ht1_lt : t1 < 1 := asympThreshold_lt_one le_rfl
  have ha_exp : Real.exp (-1) ≤ a := le_trans ht_lo hta
  have hc_ker : ContinuousOn (fun s ↦ (upperU1 s + upperU2 s) / s ^ 3) (Ioi 0) :=
    fun s hs ↦ ((continuousOn_upperU1 s hs).add (continuousOn_upperU2_Ioi s hs)).div
      ((continuous_pow 3).continuousWithinAt) (pow_ne_zero 3 hs.ne')
  have hc_ker_t : ContinuousOn (fun s ↦ t ^ 2 * (upperU1 s + upperU2 s) / s ^ 3) (Ioi 0) :=
    fun s hs ↦ ((continuousOn_const.mul (continuousOn_upperU1.add continuousOn_upperU2_Ioi)) s
      hs).div ((continuous_pow 3).continuousWithinAt) (pow_ne_zero 3 hs.ne')
  have hc_sq : ContinuousOn (fun s : ℝ ↦ (1 : ℝ) / s ^ 2) (Ioi 0) := fun s hs ↦ by
    have h0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hc_sq_t : ContinuousOn (fun s : ℝ ↦ t ^ 2 / s ^ 2) (Ioi 0) := fun s hs ↦ by
    have h0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have h1 : ∀ {x : ℝ} (hx_lo : Real.exp (-1) ≤ x) (hx_hi : x ≤ t1),
      (∫ s in x..t1, x ^ 2 * (upperU1 s + upperU2 s) / s ^ 3) +
        (∫ s in t1..1, x ^ 2 / s ^ 2) = upperU2 x := fun {x} hx_lo hx_hi ↦ by
    have hmatch : upperC1 * t1 + t1 * (Real.log t1) ^ 2 / 2 = t1 * (1 - t1) := by
      simpa [asympY_apply, t1] using upperU2_boundary_at_t1
    have hc_eq : (∫ s in x..t1, x ^ 2 * (upperU1 s + upperU2 s) / s ^ 3) =
        ∫ s in x..t1, x ^ 2 * (upperU1 s + (upperC1 * s + s * (Real.log s) ^ 2 / 2)) / s ^ 3 := by
      apply integral_congr; rw [uIcc_of_le hx_hi]; intro s hs; dsimp only
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · simp [upperU2_eq, show s < asympThreshold 1 from hlt]
      · simp [upperU2_eq, hmatch]
    rw [hc_eq, upperU2_integral_eq hx_lo hx_hi]
    rcases lt_or_eq_of_le hx_hi with hlt | rfl
    · simp [upperU2_eq, show x < asympThreshold 1 from hlt]
    · simp [upperU2_eq, hmatch]
  have hscale_ker : (∫ s in a..t1, t ^ 2 * (upperU1 s + upperU2 s) / s ^ 3) =
      (t ^ 2 / a ^ 2) * ∫ s in a..t1, a ^ 2 * (upperU1 s + upperU2 s) / s ^ 3 := by
    have hl : (∫ s in a..t1, t ^ 2 * (upperU1 s + upperU2 s) / s ^ 3) =
        t ^ 2 * ∫ s in a..t1, (upperU1 s + upperU2 s) / s ^ 3 := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
    have hr : (∫ s in a..t1, a ^ 2 * (upperU1 s + upperU2 s) / s ^ 3) =
        a ^ 2 * ∫ s in a..t1, (upperU1 s + upperU2 s) / s ^ 3 := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
    rw [hl, hr]; field_simp [ha0.ne']
  have hscale_tail : ∀ {b c : ℝ}, 0 < b → b ≤ c →
      (∫ s in b..c, t ^ 2 / s ^ 2) = (t ^ 2 / a ^ 2) * ∫ s in b..c, a ^ 2 / s ^ 2 := by
    intro b c _ _
    have hl : (∫ s in b..c, t ^ 2 / s ^ 2) = t ^ 2 * ∫ s in b..c, (1 : ℝ) / s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
    have hr : (∫ s in b..c, a ^ 2 / s ^ 2) = a ^ 2 * ∫ s in b..c, (1 : ℝ) / s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
    rw [hl, hr]; field_simp [ha0.ne']
  have hsplit_ker : (∫ s in t..t1, t ^ 2 * (upperU1 s + upperU2 s) / s ^ 3) =
      (∫ s in t..a, t ^ 2 * (upperU1 s + upperU2 s) / s ^ 3) +
        (∫ s in a..t1, t ^ 2 * (upperU1 s + upperU2 s) / s ^ 3) :=
    (integral_add_adjacent_intervals (intble_Ioi hc_ker_t ht0 ha0)
      (intble_Ioi hc_ker_t ha0 ht1_pos)).symm
  have hsplit_tail : (∫ s in a..1, t ^ 2 / s ^ 2) =
      (∫ s in a..t1, t ^ 2 / s ^ 2) + (∫ s in t1..1, t ^ 2 / s ^ 2) :=
    (integral_add_adjacent_intervals (intble_Ioi hc_sq_t ha0 ht1_pos)
      (intble_Ioi hc_sq_t ht1_pos zero_lt_one)).symm
  have htail_a : (∫ s in a..1, a ^ 2 / s ^ 2) = asympY a := by
    have hcongr : (∫ s in a..1, a ^ 2 / s ^ 2) =
        ∫ s in a..1, asympRank2Density a s * (s / 2) := by
      apply integral_congr; rw [uIcc_of_le (le_trans ha_t1 ht1_lt.le)]; intro s hs; dsimp only
      have hs0 : s ≠ 0 := (lt_of_lt_of_le ha0 hs.1).ne'
      rw [asympRank2Density_apply]; field_simp [hs0]
    rw [hcongr, integral_asympRank2Density_mul_half ha0 (le_trans ha_t1 ht1_lt.le)]
  have htail_le : (∫ s in a..1, t ^ 2 / s ^ 2) ≤ (t ^ 2 / a ^ 2) * upperU2 a := by
    rw [hscale_tail ha0 (le_trans ha_t1 ht1_lt.le), htail_a]
    exact mul_le_mul_of_nonneg_left
      (asympY_le_upperU2 ⟨ha_exp, le_trans ha_t1 ht1_lt.le⟩) (by positivity)
  have h_ut : upperU2 t = (∫ s in t..a, t ^ 2 * (upperU1 s + upperU2 s) / s ^ 3) +
      (t ^ 2 / a ^ 2) * upperU2 a := by
    rw [← h1 ht_lo (le_trans hta ha_t1), hsplit_ker, hscale_ker, hscale_tail ht1_pos ht1_lt.le,
      ← h1 ha_exp ha_t1]
    ring
  linarith [hsplit_tail]

/-- General revealed-rank upper bound on the finite-memory hierarchy: for all `k m : ℕ` with
`m ≤ k` and `t ∈ [e^{-1}, 1]`,
`memTruncValue k m t ≤ (m * upperU1 t + upperU2 t) / (m + 1)`. -/
theorem memTruncValue_le_upperU (k m : ℕ) (hmk : m ≤ k) {t : ℝ}
    (ht : t ∈ Icc (Real.exp (-1)) 1) :
    memTruncValue k m t ≤ ((m : ℝ) * upperU1 t + upperU2 t) / ((m : ℝ) + 1) := by
  suffices ∀ d m, m ≤ k → k - m ≤ d → ∀ {t : ℝ}, t ∈ Icc (Real.exp (-1)) 1 →
      memTruncValue k m t ≤ ((m : ℝ) * upperU1 t + upperU2 t) / ((m : ℝ) + 1) from
    this (k - m) m hmk le_rfl ht
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hbase_step : ∀ (j : ℕ) {s : ℝ}, s ∈ Icc (Real.exp (-1)) 1 →
      asympApproxW s j ≤ ((j : ℝ) * upperU1 s + upperU2 s) / ((j : ℝ) + 1) := fun j {s} hs ↦ by
    rw [asympApproxW_def]
    exact div_le_div_of_nonneg_right
      (add_le_add (by simp [asympZ_apply, upperU1_eq]) (asympY_le_upperU2 hs)) (by positivity)
  intro d; induction d with
  | zero =>
    intro m hm hd t ht; obtain rfl : m = k := by omega
    by_cases hlt : t < asympThreshold (m + 1)
    · rw [memTruncValue_eq_memTruncBoundaryVal m hlt, ← asympApproxW_at_asympThreshold_succ m]
      set a := asympThreshold (m + 1)
      have ha_mem : a ∈ Icc (Real.exp (-1)) 1 :=
        ⟨(exp_neg_one_lt_asympThreshold (Nat.le_add_left 1 m)).le,
          (asympThreshold_lt_one (Nat.le_add_left 1 m)).le⟩
      have ha_le := hbase_step m ha_mem
      have hu1 := upperU1_antitoneOn ht.1 ha_mem.1 hlt.le
      have hu2 := upperU2_antitoneOn ht.1 ha_mem.1 hlt.le
      have hmono : ((m : ℝ) * upperU1 a + upperU2 a) / ((m : ℝ) + 1) ≤
          ((m : ℝ) * upperU1 t + upperU2 t) / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg m)) hu2) (by positivity)
      exact le_trans ha_le hmono
    · rw [memTruncValue_of_asympThreshold_le le_rfl (not_lt.mp hlt)]
      exact hbase_step m ht
  | succ d ih =>
    intro m hm hd t ht
    rcases eq_or_lt_of_le hm with rfl | hmk_lt
    · exact ih m le_rfl (by omega) ht
    · by_cases hlt : t < asympThreshold (m + 1)
      · rw [memTruncValue_eq_integral hmk_lt hlt]
        set a := asympThreshold (m + 1)
        have ht0 : 0 < t := lt_of_lt_of_le hexp_pos ht.1
        have ha0 : 0 < a := asympThreshold_pos (Nat.le_add_left 1 m)
        have ha1 : a ≤ 1 := (asympThreshold_lt_one (Nat.le_add_left 1 m)).le
        have ha_t1 : a ≤ asympThreshold 1 := asympThreshold_anti_m le_rfl (Nat.le_add_left 1 m)
        have hk_lhs : ContinuousOn
            (fun s ↦ memTruncValue k (m + 1) s * ((m : ℝ) * s * t + 2 * t ^ 2) /
              (s ^ 3 * ((m : ℝ) + 1))) (Ioi 0) := fun s hs ↦ by
          have hp : ContinuousOn (fun s : ℝ ↦ (m : ℝ) * s * t + 2 * t ^ 2) (Ioi 0) := by fun_prop
          have hq : ContinuousOn (fun s : ℝ ↦ s ^ 3 * ((m : ℝ) + 1)) (Ioi 0) := by fun_prop
          exact ((continuousOn_memTruncValue k (m + 1) s hs).mul (hp s hs)).div (hq s hs)
            (mul_ne_zero (pow_ne_zero 3 hs.ne') (by positivity))
        have hc_r1 : ContinuousOn (fun s ↦ t * upperU1 s / s ^ 2) (Ioi 0) := fun s hs ↦
          (continuousOn_const.mul continuousOn_upperU1 s hs).div
            ((continuous_pow 2).continuousWithinAt) (pow_ne_zero 2 hs.ne')
        have hc_r2 : ContinuousOn (fun s ↦ t ^ 2 * (upperU1 s + upperU2 s) / s ^ 3) (Ioi 0) :=
          fun s hs ↦ (continuousOn_const.mul
            (continuousOn_upperU1.add continuousOn_upperU2_Ioi) s hs).div
              ((continuous_pow 3).continuousWithinAt) (pow_ne_zero 3 hs.ne')
        have hc_t1 : ContinuousOn (fun s : ℝ ↦ t * s / s ^ 2) (Ioi 0) := fun s hs ↦ by
          have h0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
          exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
        have hc_t2 : ContinuousOn (fun s : ℝ ↦ t ^ 2 / s ^ 2) (Ioi 0) := fun s hs ↦ by
          have h0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
          exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
        have hk_rhs : ContinuousOn
            (fun s ↦ ((m : ℝ) / ((m : ℝ) + 1)) * (t * upperU1 s / s ^ 2) +
              (1 / ((m : ℝ) + 1)) * (t ^ 2 * (upperU1 s + upperU2 s) / s ^ 3)) (Ioi 0) :=
          (continuousOn_const.mul hc_r1).add (continuousOn_const.mul hc_r2)
        have hint_mono : (∫ s in t..a, memTruncValue k (m + 1) s * ((m : ℝ) * s * t + 2 * t ^ 2) /
              (s ^ 3 * ((m : ℝ) + 1))) ≤
            ∫ s in t..a, ((m : ℝ) / ((m : ℝ) + 1)) * (t * upperU1 s / s ^ 2) +
              (1 / ((m : ℝ) + 1)) * (t ^ 2 * (upperU1 s + upperU2 s) / s ^ 3) := by
          refine integral_mono_on hlt.le (intble_Ioi hk_lhs ht0 ha0)
            (intble_Ioi hk_rhs ht0 ha0) fun s hs ↦ ?_
          have hs_mem : s ∈ Icc (Real.exp (-1)) 1 := ⟨le_trans ht.1 hs.1, le_trans hs.2 ha1⟩
          have hs0 : 0 < s := lt_of_lt_of_le ht0 hs.1
          have hih := ih (m + 1) (by omega) (by omega) hs_mem
          rw [show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring,
            show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring] at hih
          have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
          have h1 : memTruncValue k (m + 1) s * ((m : ℝ) * s * t + 2 * t ^ 2) /
                (s ^ 3 * ((m : ℝ) + 1)) ≤
              ((((m : ℝ) + 1) * upperU1 s + upperU2 s) / ((m : ℝ) + 2)) *
                ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1)) := by
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hih (by positivity))
              (by positivity)
          have hdiff_u : 0 ≤ upperU1 s - upperU2 s := sub_nonneg.mpr (upperU2_le_upperU1 hs_mem)
          have hrem : 0 ≤ (m : ℝ) * t * (s - t) * (upperU1 s - upperU2 s) := by
            have hst : 0 ≤ s - t := sub_nonneg.mpr hs.1
            positivity
          have hid : (((m : ℝ) / ((m : ℝ) + 1)) * (t * upperU1 s / s ^ 2) +
                (1 / ((m : ℝ) + 1)) * (t ^ 2 * (upperU1 s + upperU2 s) / s ^ 3)) -
              ((((m : ℝ) + 1) * upperU1 s + upperU2 s) / ((m : ℝ) + 2)) *
                ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1)) =
              ((m : ℝ) * t * (s - t) * (upperU1 s - upperU2 s)) /
                (((m : ℝ) + 2) * (s ^ 3 * ((m : ℝ) + 1))) := by
            field_simp [hm1_pos.ne', hm2_pos.ne', hs0.ne']; ring
          have hdiv := div_nonneg hrem (by positivity :
            (0 : ℝ) ≤ ((m : ℝ) + 2) * (s ^ 3 * ((m : ℝ) + 1)))
          linarith
        have hsplit_r : (∫ s in t..a, ((m : ℝ) / ((m : ℝ) + 1)) * (t * upperU1 s / s ^ 2) +
              (1 / ((m : ℝ) + 1)) * (t ^ 2 * (upperU1 s + upperU2 s) / s ^ 3)) =
            ((m : ℝ) / ((m : ℝ) + 1)) * (∫ s in t..a, t * upperU1 s / s ^ 2) +
              (1 / ((m : ℝ) + 1)) * (∫ s in t..a, t ^ 2 * (upperU1 s + upperU2 s) / s ^ 3) := by
          rw [integral_add ((intble_Ioi hc_r1 ht0 ha0).const_mul _)
            ((intble_Ioi hc_r2 ht0 ha0).const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hsplit_tail : (∫ s in a..1, ((m : ℝ) * s * t + t ^ 2) / (s ^ 2 * ((m : ℝ) + 1))) =
            ((m : ℝ) / ((m : ℝ) + 1)) * (∫ s in a..1, t * s / s ^ 2) +
              (1 / ((m : ℝ) + 1)) * (∫ s in a..1, t ^ 2 / s ^ 2) := by
          have hc : (∫ s in a..1, ((m : ℝ) * s * t + t ^ 2) / (s ^ 2 * ((m : ℝ) + 1))) =
              ∫ s in a..1, ((m : ℝ) / ((m : ℝ) + 1)) * (t * s / s ^ 2) +
                (1 / ((m : ℝ) + 1)) * (t ^ 2 / s ^ 2) := by
            apply integral_congr; rw [uIcc_of_le ha1]; intro s hs; dsimp only
            have hs0 : s ≠ 0 := (lt_of_lt_of_le ha0 hs.1).ne'
            have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hs0, hm1]
          rw [hc, integral_add ((intble_Ioi hc_t1 ha0 zero_lt_one).const_mul _)
            ((intble_Ioi hc_t2 ha0 zero_lt_one).const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hu1 := upperU1_integral_ge ht.1 hlt.le ha1
        have hu2 := upperU2_integral_ge ht.1 hlt.le ha_t1
        rw [hsplit_r] at hint_mono
        rw [hsplit_tail]
        calc (∫ s in t..a, memTruncValue k (m + 1) s * ((m : ℝ) * s * t + 2 * t ^ 2) /
                (s ^ 3 * ((m : ℝ) + 1))) +
              (((m : ℝ) / ((m : ℝ) + 1)) * (∫ s in a..1, t * s / s ^ 2) +
                (1 / ((m : ℝ) + 1)) * (∫ s in a..1, t ^ 2 / s ^ 2))
            ≤ ((m : ℝ) / ((m : ℝ) + 1)) *
                ((∫ s in t..a, t * upperU1 s / s ^ 2) + ∫ s in a..1, t * s / s ^ 2) +
              (1 / ((m : ℝ) + 1)) *
                ((∫ s in t..a, t ^ 2 * (upperU1 s + upperU2 s) / s ^ 3) +
                  ∫ s in a..1, t ^ 2 / s ^ 2) := by linarith
          _ ≤ ((m : ℝ) / ((m : ℝ) + 1)) * upperU1 t + (1 / ((m : ℝ) + 1)) * upperU2 t :=
            add_le_add (mul_le_mul_of_nonneg_left hu1 (by positivity))
              (mul_le_mul_of_nonneg_left hu2 (by positivity))
          _ = ((m : ℝ) * upperU1 t + upperU2 t) / ((m : ℝ) + 1) := by ring
      · rw [memTruncValue_of_asympThreshold_le hmk_lt.le (not_lt.mp hlt)]
        exact hbase_step m ht

/-- At `m = 0`, `memTruncValue k 0 s ≤ upperU2 s` for all `s ∈ [e^{-1}, 1]` and `k : ℕ`. -/
theorem memTruncValue_zero_le_upperU2 (k : ℕ) {s : ℝ} (hs : s ∈ Icc (Real.exp (-1)) 1) :
    memTruncValue k 0 s ≤ upperU2 s := by
  simpa using memTruncValue_le_upperU k 0 (Nat.zero_le k) hs

/-- For all `k : ℕ`, `memTruncPostPre k (e^{-1}) ≤ upperUNeg1 (e^{-1})`. -/
theorem memTruncPostPre_le_upperUNeg1 (k : ℕ) :
    memTruncPostPre k (Real.exp (-1)) ≤ upperUNeg1 (Real.exp (-1)) := by
  have hexp0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp1 : Real.exp (-1) ≤ 1 := (Real.exp_neg_one_lt_d9.trans (by norm_num)).le
  have hc1 : ContinuousOn (fun s ↦ Real.exp (-1) * memTruncValue k 0 s / s ^ 2) (Ioi 0) :=
    fun s hs ↦ (continuousOn_const.mul (continuousOn_memTruncValue k 0) s hs).div
      ((continuous_pow 2).continuousWithinAt) (pow_ne_zero 2 hs.ne')
  have hc2 : ContinuousOn (fun s ↦ Real.exp (-1) * upperU2 s / s ^ 2) (Ioi 0) :=
    fun s hs ↦ (continuousOn_const.mul continuousOn_upperU2_Ioi s hs).div
      ((continuous_pow 2).continuousWithinAt) (pow_ne_zero 2 hs.ne')
  rw [memTruncPostPre_def]
  have hmono : (∫ s in (Real.exp (-1))..1, Real.exp (-1) * memTruncValue k 0 s / s ^ 2) ≤
      ∫ s in (Real.exp (-1))..1, Real.exp (-1) * upperU2 s / s ^ 2 := by
    refine integral_mono_on hexp1 (intble_Ioi hc1 hexp0 zero_lt_one)
      (intble_Ioi hc2 hexp0 zero_lt_one) fun s hs ↦ ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (memTruncValue_zero_le_upperU2 k hs) hexp0.le) (sq_nonneg s)
  obtain ⟨h1, h2⟩ := integral_exp_neg_one_to_one_upperU2 (Real.exp (-1))
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have h_eq : (∫ s in (Real.exp (-1))..1, Real.exp (-1) * upperU2 s / s ^ 2) =
      upperUNeg1 (Real.exp (-1)) := by
    rw [h1, h2, hexp, one_mul]
  linarith

/-- For all `k : ℕ`, `memTruncC k ≤ upperC3`. -/
theorem memTruncC_le_upperC3 (k : ℕ) : memTruncC k ≤ upperC3 := by
  rw [memTruncC_def]
  have hu := memTruncPostPre_le_upperUNeg1 k
  rw [upperUNeg1_at_exp_neg_one] at hu
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have hmul := mul_le_mul_of_nonneg_left hu (Real.exp_pos 1).le
  calc Real.exp 1 * memTruncPostPre k (Real.exp (-1)) - 1
      ≤ Real.exp 1 * (Real.exp (-1) * (upperC3 + 1)) - 1 := by linarith
    _ = (Real.exp 1 * Real.exp (-1)) * (upperC3 + 1) - 1 := by ring
    _ = upperC3 := by rw [hexp]; ring

/-- For all `k : ℕ`, `memTruncT0 k ≤ upperT0`. -/
theorem memTruncT0_le_upperT0 (k : ℕ) : memTruncT0 k ≤ upperT0 := by
  rw [memTruncT0_def, upperT0_eq]
  exact Real.exp_le_exp.mpr (by linarith [memTruncC_le_upperC3 k])

/-- Strict inequality `memTruncT0 k < upperT0` for every memory capacity `k : ℕ`. -/
theorem memTruncT0_lt_upperT0 (k : ℕ) : memTruncT0 k < upperT0 :=
  lt_of_lt_of_le (memTruncT0_lt_succ k) (memTruncT0_le_upperT0 (k + 1))

/-- General revealed-rank bracketing at `t = 0`: `memTruncPreValue k 0 < upperUNeg1 0` for
every `k : ℕ` (Section 5.1–5.2, `sec_inc.tex`, lines 1276–1277, 1354, 1552). -/
theorem memTruncPreValue_lt_upperUNeg1_zero (k : ℕ) :
    memTruncPreValue k 0 < upperUNeg1 0 := by
  rw [memTruncPreValue_zero, upperUNeg1_zero]; exact memTruncT0_lt_upperT0 k

/-! ### Part 2: Unlimited-memory limit $v^\infty$ -/

/-- Unlimited-memory continuation value function `v^\infty(t, m) = \sup_{K} v^K(t, m)` for
`t \in (0, 1]` and `m \ge 0`. -/
@[expose] noncomputable def asympInfValue (m : ℕ) (t : ℝ) : ℝ := ⨆ K : ℕ, memTruncValue K m t

theorem asympInfValue_def (m : ℕ) (t : ℝ) :
    asympInfValue m t = ⨆ K : ℕ, memTruncValue K m t := rfl

/-- Unlimited-memory pre-threshold continuation value `v^\infty(t, -1) = \sup_K v^K(t, -1)` for
`t \in [e^{-1}, 1]`. -/
@[expose] noncomputable def asympInfPostPre (t : ℝ) : ℝ := ⨆ K : ℕ, memTruncPostPre K t

theorem asympInfPostPre_def (t : ℝ) :
    asympInfPostPre t = ⨆ K : ℕ, memTruncPostPre K t := rfl

/-- Unlimited-memory initial acceptance threshold `t_0^\infty = \sup_K t_0^K`. -/
@[expose] noncomputable def asympInfT0 : ℝ := ⨆ K : ℕ, memTruncT0 K

theorem asympInfT0_def : asympInfT0 = ⨆ K : ℕ, memTruncT0 K := rfl

/-- Full unlimited-memory pre-acceptance value `v^\infty(t, -1) = \sup_K v^K(t, -1)` on `[0, 1]`. -/
@[expose] noncomputable def asympInfPreValue (t : ℝ) : ℝ := ⨆ K : ℕ, memTruncPreValue K t

theorem asympInfPreValue_def (t : ℝ) :
    asympInfPreValue t = ⨆ K : ℕ, memTruncPreValue K t := rfl

private theorem asympZ_le_exp_neg_one_of_pos {t : ℝ} (ht : 0 < t) :
    asympZ t ≤ Real.exp (-1) := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (inv_pos.mpr (mul_pos (Real.exp_pos 1) ht))) ht.le
  rw [Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' ht.ne', Real.log_exp, mul_sub,
    mul_inv_rev, mul_inv_cancel_left₀ ht.ne'] at h
  rw [asympZ_apply, Real.exp_neg]; linarith

private theorem asympY_le_asympZ_of_pos {t : ℝ} (ht0 : 0 < t) : asympY t ≤ asympZ t := by
  rw [asympY_apply, asympZ_apply]
  have := Real.log_le_sub_one_of_pos ht0
  nlinarith

private theorem asympApproxW_le_exp_neg_one_of_pos {t : ℝ} (ht0 : 0 < t) (m : ℕ) :
    asympApproxW t m ≤ Real.exp (-1) := by
  rw [asympApproxW_def]
  have hz := asympZ_le_exp_neg_one_of_pos ht0
  have hy := le_trans (asympY_le_asympZ_of_pos ht0) hz
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  calc ((m : ℝ) * asympZ t + asympY t) / ((m : ℝ) + 1)
      ≤ ((m : ℝ) * Real.exp (-1) + Real.exp (-1)) / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg m)) hy) hm1.le
    _ = Real.exp (-1) := by field_simp [hm1.ne']

/-- Uniform upper bound `memTruncValue k m t ≤ e^{-1}` for all `k m : ℕ` and `0 < t ≤ 1`. -/
theorem memTruncValue_le_exp_neg_one_of_pos (k m : ℕ) {t : ℝ} (ht0 : 0 < t) :
    memTruncValue k m t ≤ Real.exp (-1) := by
  by_cases hkm : m ≤ k
  · suffices ∀ d m, m ≤ k → k - m ≤ d → ∀ {s : ℝ}, 0 < s →
        memTruncValue k m s ≤ Real.exp (-1) from this (k - m) m hkm le_rfl ht0
    intro d; induction d with
    | zero =>
      intro m' hm' hd' s hs0; obtain rfl : m' = k := by omega
      by_cases hlt : s < asympThreshold (m' + 1)
      · rw [memTruncValue_eq_memTruncBoundaryVal m' hlt, ← asympApproxW_at_asympThreshold_succ]
        exact asympApproxW_le_exp_neg_one_of_pos (asympThreshold_pos (Nat.le_add_left 1 m')) m'
      · rw [memTruncValue_of_asympThreshold_le le_rfl (not_lt.mp hlt)]
        exact asympApproxW_le_exp_neg_one_of_pos hs0 m'
    | succ d ih =>
      intro m' hm' hd' s hs0
      rcases eq_or_lt_of_le hm' with rfl | hmk'
      · exact ih m' le_rfl (by omega) hs0
      · by_cases hlt : s < asympThreshold (m' + 1)
        · rw [memTruncValue_eq_integral hmk' hlt]
          set a := asympThreshold (m' + 1)
          have ha0 : 0 < a := asympThreshold_pos (Nat.le_add_left 1 m')
          have ha1 : a ≤ 1 := (asympThreshold_lt_one (Nat.le_add_left 1 m')).le
          have hk_l : ContinuousOn (fun u ↦ memTruncValue k (m' + 1) u *
              ((m' : ℝ) * u * s + 2 * s ^ 2) / (u ^ 3 * ((m' : ℝ) + 1))) (Ioi 0) :=
            fun u hu ↦ ((continuousOn_memTruncValue k (m' + 1) u hu).mul
              ((by fun_prop : ContinuousOn (fun u : ℝ ↦ (m' : ℝ) * u * s + 2 * s ^ 2)
                (Ioi 0)) u hu)).div
              ((by fun_prop : ContinuousOn (fun u : ℝ ↦ u ^ 3 * ((m' : ℝ) + 1)) (Ioi 0)) u hu)
              (mul_ne_zero (pow_ne_zero 3 hu.ne') (by positivity))
          have hk_r : ContinuousOn (fun u ↦ Real.exp (-1) * ((m' : ℝ) * u * s + 2 * s ^ 2) /
              (u ^ 3 * ((m' : ℝ) + 1))) (Ioi 0) := fun u hu ↦ by
            have hden : u ^ 3 * ((m' : ℝ) + 1) ≠ 0 :=
              mul_ne_zero (pow_ne_zero 3 hu.ne') (by positivity)
            exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
          have hle_int := integral_mono_on hlt.le (intble_Ioi hk_l hs0 ha0)
            (intble_Ioi hk_r hs0 ha0) fun u hu ↦ by
              have hu0 : 0 < u := lt_of_lt_of_le hs0 hu.1
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (ih (m' + 1) (by omega) (by omega) hu0)
                  (by positivity)) (by positivity)
          have hm1_ne : (m' : ℝ) + 1 ≠ 0 := by positivity
          have hd1 : ∀ u ∈ uIcc s a, HasDerivAt
              (fun x : ℝ ↦ (-(m' : ℝ) * s / x - s ^ 2 / x ^ 2) / ((m' : ℝ) + 1))
              (((m' : ℝ) * u * s + 2 * s ^ 2) / (u ^ 3 * ((m' : ℝ) + 1))) u := by
            intro u hu; rw [uIcc_of_le hlt.le] at hu
            have hu0 : u ≠ 0 := (lt_of_lt_of_le hs0 hu.1).ne'
            have hdA : HasDerivAt (fun x : ℝ ↦ -(m' : ℝ) * s / x) ((m' : ℝ) * s / u ^ 2) u := by
              convert (hasDerivAt_inv hu0).const_mul (-(m' : ℝ) * s) using 1 <;>
                [ext x; skip] <;> ring
            have hdB : HasDerivAt (fun x : ℝ ↦ s ^ 2 / x ^ 2) (-2 * s ^ 2 / u ^ 3) u := by
              convert ((hasDerivAt_inv hu0).pow 2).const_mul (s ^ 2) using 1
              · ext x; simp only [Pi.pow_apply]; ring
              · norm_num; field_simp [hu0]
            convert (hdA.sub hdB).div_const ((m' : ℝ) + 1) using 1; field_simp [hu0, hm1_ne]; ring
          have hker_s : IntervalIntegrable
              (fun u ↦ ((m' : ℝ) * u * s + 2 * s ^ 2) / (u ^ 3 * ((m' : ℝ) + 1)))
              volume s a :=
            intble_Ioi (fun u hu ↦ by
              have hden : u ^ 3 * ((m' : ℝ) + 1) ≠ 0 :=
                mul_ne_zero (pow_ne_zero 3 hu.ne') hm1_ne
              exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))) hs0 ha0
          have hid1 : (∫ u in s..a, Real.exp (-1) * ((m' : ℝ) * u * s + 2 * s ^ 2) /
                (u ^ 3 * ((m' : ℝ) + 1))) =
              Real.exp (-1) * (1 - ((m' : ℝ) * (s / a) + (s / a) ^ 2) / ((m' : ℝ) + 1)) := by
            have hpull : (∫ u in s..a, Real.exp (-1) * ((m' : ℝ) * u * s + 2 * s ^ 2) /
                  (u ^ 3 * ((m' : ℝ) + 1))) =
                Real.exp (-1) * ∫ u in s..a,
                  ((m' : ℝ) * u * s + 2 * s ^ 2) / (u ^ 3 * ((m' : ℝ) + 1)) := by
              rw [← intervalIntegral.integral_const_mul]; congr 1; ext u; ring
            rw [hpull, integral_eq_sub_of_hasDerivAt hd1 hker_s]
            field_simp [hs0.ne', ha0.ne', hm1_ne]; ring
          have hd2 : ∀ u ∈ uIcc a 1, HasDerivAt
              (fun x : ℝ ↦ ((m' : ℝ) * s * Real.log x - s ^ 2 / x) / ((m' : ℝ) + 1))
              (((m' : ℝ) * u * s + s ^ 2) / (u ^ 2 * ((m' : ℝ) + 1))) u := by
            intro u hu; rw [uIcc_of_le ha1] at hu
            have hu0 : u ≠ 0 := (lt_of_lt_of_le ha0 hu.1).ne'
            have hdB : HasDerivAt (fun x : ℝ ↦ s ^ 2 / x) (-s ^ 2 / u ^ 2) u := by
              convert (hasDerivAt_inv hu0).const_mul (s ^ 2) using 1 <;> [ext x; skip] <;> ring
            convert (((Real.hasDerivAt_log hu0).const_mul ((m' : ℝ) * s)).sub hdB).div_const
              ((m' : ℝ) + 1) using 1; field_simp [hu0, hm1_ne]; ring
          have hker_t : IntervalIntegrable
              (fun u ↦ ((m' : ℝ) * u * s + s ^ 2) / (u ^ 2 * ((m' : ℝ) + 1))) volume a 1 :=
            intble_Ioi (fun u hu ↦ by
              have hden : u ^ 2 * ((m' : ℝ) + 1) ≠ 0 :=
                mul_ne_zero (pow_ne_zero 2 hu.ne') hm1_ne
              exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption)))
              ha0 zero_lt_one
          have hid2 : (∫ u in a..1, ((m' : ℝ) * u * s + s ^ 2) / (u ^ 2 * ((m' : ℝ) + 1))) =
              ((m' : ℝ) * (s / a) * asympZ a + (s / a) ^ 2 * asympY a) / ((m' : ℝ) + 1) := by
            rw [integral_eq_sub_of_hasDerivAt hd2 hker_t, Real.log_one, asympZ_apply, asympY_apply]
            field_simp [ha0.ne', hm1_ne]; ring
          have hz := asympZ_le_exp_neg_one_of_pos ha0
          have hy := le_trans (asympY_le_asympZ_of_pos ha0) hz
          have htail : ((m' : ℝ) * (s / a) * asympZ a + (s / a) ^ 2 * asympY a) /
                ((m' : ℝ) + 1) ≤
              ((m' : ℝ) * (s / a) * Real.exp (-1) + (s / a) ^ 2 * Real.exp (-1)) /
                ((m' : ℝ) + 1) :=
            div_le_div_of_nonneg_right
              (add_le_add (mul_le_mul_of_nonneg_left hz (by positivity))
                (mul_le_mul_of_nonneg_left hy (sq_nonneg _))) (by positivity)
          rw [hid1] at hle_int
          rw [hid2]
          linarith [show Real.exp (-1) * (1 - ((m' : ℝ) * (s / a) + (s / a) ^ 2) /
              ((m' : ℝ) + 1)) + ((m' : ℝ) * (s / a) * Real.exp (-1) +
              (s / a) ^ 2 * Real.exp (-1)) / ((m' : ℝ) + 1) = Real.exp (-1) by ring]
        · rw [memTruncValue_of_asympThreshold_le hmk'.le (not_lt.mp hlt)]
          exact asympApproxW_le_exp_neg_one_of_pos hs0 m'
  · rw [memTruncValue_of_le (not_le.mp hkm).le]
    split_ifs with hlt
    · rw [← asympApproxW_at_asympThreshold_succ k]
      exact asympApproxW_le_exp_neg_one_of_pos (asympThreshold_pos (Nat.le_add_left 1 k)) k
    · exact asympApproxW_le_exp_neg_one_of_pos ht0 k

/-- Step monotonicity of `memTruncValue k m t` for ALL `k m : ℕ` and `0 < t`. -/
theorem memTruncValue_le_succ_all {k m : ℕ} {t : ℝ} (ht0 : 0 < t) :
    memTruncValue k m t ≤ memTruncValue (k + 1) m t := by
  by_cases hmk : m ≤ k
  · exact memTruncValue_le_succ hmk ht0
  · have hkm : k < m := not_le.mp hmk
    rw [memTruncValue_of_le hkm.le, memTruncValue_of_le (hkm : k + 1 ≤ m)]
    by_cases hlt : t < asympThreshold (k + 1)
    · simp only [hlt, ↓reduceIte]
      have hge : asympThreshold (k + 2) ≤ t → memTruncBoundaryVal k ≤ asympApproxW t (k + 1) := by
        intro h2
        rw [← asympApproxW_at_asympThreshold_succ k]
        have ha_pos := asympThreshold_pos (Nat.le_add_left 1 k)
        have hz_gt : asympY (asympThreshold (k + 1)) ≤ asympZ (asympThreshold (k + 1)) :=
          asympY_le_asympZ_of_pos ha_pos
        have hstep1 : asympApproxW (asympThreshold (k + 1)) k ≤
            asympApproxW (asympThreshold (k + 1)) (k + 1) := by
          rw [asympApproxW_def, asympApproxW_def]; push_cast
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hanti : AntitoneOn (fun s ↦ asympApproxW s (k + 1))
            (Icc (asympThreshold (k + 2)) (asympThreshold (k + 1))) := by
          refine antitoneOn_of_hasDerivAt_nonpos
            (f' := fun s ↦ (-((k : ℝ) + 1) * Real.log s - (k : ℝ) - 2 * s) / ((k : ℝ) + 2))
            (convex_Icc _ _) (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
          · have hs0 : s ≠ 0 := (lt_of_lt_of_le (asympThreshold_pos (by omega)) hs.1).ne'
            have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
            rw [funext (fun x ↦ asympApproxW_eq x (k + 1))]
            exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
          · rw [interior_Icc] at hs
            have hs_ne : s ≠ 0 := (lt_trans (asympThreshold_pos (by omega)) hs.1).ne'
            have hsl := (hasDerivAt_id' s).mul (Real.hasDerivAt_log hs_ne)
            have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
            convert (((hsl.const_mul (-((k : ℝ) + 1))).add (hasDerivAt_id' s)).sub
              hp2).div_const ((k : ℝ) + 2) using 1
            · ext x; rw [asympApproxW_eq]; push_cast
              simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; ring
            · field_simp [hs_ne]; ring
          · rw [interior_Icc] at hs
            have hs_gt : asympThreshold (k + 2) < s := hs.1
            have hlog_ge := Real.log_le_log (asympThreshold_pos (by omega)) hs_gt.le
            have ht2_eq := neg_log_asympThreshold (m := k + 2) (by omega); push_cast at ht2_eq
            have hexp_gt : (1 : ℝ) / 3 < asympThreshold (k + 2) := lt_trans
              (by linarith [Real.exp_neg_one_gt_d9]) (exp_neg_one_lt_asympThreshold (by omega))
            have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
            have h1 : -((k : ℝ) + 1) * Real.log s ≤
                -((k : ℝ) + 1) * Real.log (asympThreshold (k + 2)) := by
              nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
            have h3 : -Real.log (asympThreshold (k + 2)) * ((k : ℝ) + 2) =
                (k : ℝ) + 1 + asympThreshold (k + 2) := by
              field_simp [hk2_pos.ne'] at ht2_eq; linarith
            have h2 : ((k : ℝ) + 2) * (-((k : ℝ) + 1) * Real.log (asympThreshold (k + 2)) -
                (k : ℝ) - 2 * asympThreshold (k + 2)) =
                1 - ((k : ℝ) + 3) * asympThreshold (k + 2) := by
              nlinarith
            exact div_nonpos_of_nonpos_of_nonneg
              (by nlinarith [hs_gt, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]) hk2_pos.le
        exact le_trans hstep1 (hanti ⟨h2, hlt.le⟩
          ⟨(asympThreshold_succ_lt (by omega)).le, le_rfl⟩ hlt.le)
      split_ifs with hlt2
      · exact (memTruncBoundaryVal_strictMono (Nat.lt_succ_self k)).le
      · exact hge (not_lt.mp hlt2)
    · have hge2 : asympThreshold (k + 2) ≤ t :=
        le_trans (asympThreshold_succ_lt (Nat.le_add_left 1 k)).le (not_lt.mp hlt)
      simp only [hlt, not_lt.mpr hge2, ↓reduceIte]
      rw [asympApproxW_def, asympApproxW_def]; push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [asympY_le_asympZ_of_pos ht0]

/-- Monotonicity of `K ↦ memTruncValue K m t` for `0 < t`. -/
theorem memTruncValue_mono_k {m : ℕ} {t : ℝ} (ht0 : 0 < t) :
    Monotone (fun K ↦ memTruncValue K m t) :=
  monotone_nat_of_le_succ fun _ ↦ memTruncValue_le_succ_all ht0

/-- Convergence `memTruncValue K m t → asympInfValue m t` as `K → ∞` for `0 < t`. -/
theorem tendsto_memTruncValue_asympInfValue {m : ℕ} {t : ℝ} (ht0 : 0 < t) :
    Tendsto (fun K ↦ memTruncValue K m t) atTop (nhds (asympInfValue m t)) :=
  tendsto_atTop_ciSup (memTruncValue_mono_k ht0)
    ⟨Real.exp (-1), by rintro _ ⟨K, rfl⟩; exact memTruncValue_le_exp_neg_one_of_pos K m ht0⟩

/-- Monotonicity of `K ↦ memTruncPostPre K t` for `0 < t ≤ 1`. -/
theorem memTruncPostPre_mono_k {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Monotone (fun K ↦ memTruncPostPre K t) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [memTruncPostPre_def, memTruncPostPre_def]
  have hc : ∀ j : ℕ, ContinuousOn (fun s ↦ t * memTruncValue j 0 s / s ^ 2) (Ioi 0) :=
    fun j s hs ↦ (continuousOn_const.mul (continuousOn_memTruncValue j 0) s hs).div
      ((continuous_pow 2).continuousWithinAt) (pow_ne_zero 2 hs.ne')
  refine integral_mono_on ht1 (intble_Ioi (hc k) ht0 zero_lt_one)
    (intble_Ioi (hc (k + 1)) ht0 zero_lt_one) fun s hs ↦ ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (memTruncValue_le_succ (Nat.zero_le k) (lt_of_lt_of_le ht0 hs.1)) ht0.le) (sq_nonneg s)

/-- Convergence `memTruncPostPre K t → asympInfPostPre t` as `K → ∞` for `0 < t ≤ 1`. -/
theorem tendsto_memTruncPostPre_asympInfPostPre {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Tendsto (fun K ↦ memTruncPostPre K t) atTop (nhds (asympInfPostPre t)) :=
  tendsto_atTop_ciSup (memTruncPostPre_mono_k ht0 ht1)
    ⟨Real.exp (-1) * (1 - t), by
      rintro _ ⟨K, rfl⟩
      have hc1 : ContinuousOn (fun s ↦ t * memTruncValue K 0 s / s ^ 2) (Ioi 0) :=
        fun s hs ↦ (continuousOn_const.mul (continuousOn_memTruncValue K 0) s hs).div
          ((continuous_pow 2).continuousWithinAt) (pow_ne_zero 2 hs.ne')
      have hc2 : ContinuousOn (fun s ↦ Real.exp (-1) * (t / s ^ 2)) (Ioi 0) := fun s hs ↦ by
        have h0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
        exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
      have hmono := integral_mono_on ht1 (intble_Ioi hc1 ht0 zero_lt_one)
        (intble_Ioi hc2 ht0 zero_lt_one) fun s hs ↦ by
          have hv := memTruncValue_le_exp_neg_one_of_pos K 0 (lt_of_lt_of_le ht0 hs.1)
          rw [show Real.exp (-1) * (t / s ^ 2) = t * Real.exp (-1) / s ^ 2 by ring]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv ht0.le) (sq_nonneg s)
      have hid : (∫ s in t..1, Real.exp (-1) * (t / s ^ 2)) = Real.exp (-1) * (1 - t) := by
        have hderiv : ∀ s ∈ uIcc t 1,
            HasDerivAt (fun x : ℝ ↦ Real.exp (-1) * (-t / x)) (Real.exp (-1) * (t / s ^ 2)) s := by
          intro s hs; rw [uIcc_of_le ht1] at hs
          have hs0 : s ≠ 0 := (lt_of_lt_of_le ht0 hs.1).ne'
          convert ((hasDerivAt_inv hs0).const_mul (-t)).const_mul (Real.exp (-1)) using 1 <;>
            [ext x; skip] <;> ring
        rw [integral_eq_sub_of_hasDerivAt hderiv (intble_Ioi hc2 ht0 zero_lt_one)]
        field_simp [ht0.ne']; ring
      simpa [memTruncPostPre_def, hid] using hmono⟩

/-- Strict monotonicity of the initial acceptance thresholds `memTruncT0 k`. -/
theorem memTruncT0_strictMono : StrictMono memTruncT0 :=
  strictMono_nat_of_lt_succ memTruncT0_lt_succ

/-- Convergence `memTruncT0 K → asympInfT0` as `K → ∞`. -/
theorem tendsto_memTruncT0_asympInfT0 : Tendsto memTruncT0 atTop (nhds asympInfT0) :=
  tendsto_atTop_ciSup memTruncT0_strictMono.monotone
    ⟨upperT0, by rintro _ ⟨K, rfl⟩; exact memTruncT0_le_upperT0 K⟩

/-- Step monotonicity of `memTruncPreValue K t` for `t ≤ 1`. -/
theorem memTruncPreValue_le_succ {k : ℕ} {t : ℝ} (ht1 : t ≤ 1) :
    memTruncPreValue k t ≤ memTruncPreValue (k + 1) t := by
  rw [memTruncPreValue_def, memTruncPreValue_def]
  have ht0_lt := memTruncT0_lt_succ k
  have hc_lt := memTruncC_lt_succ k
  by_cases h1 : t < memTruncT0 k
  · simp only [h1, ↓reduceIte]
    split_ifs with h2
    · exact ht0_lt.le
    · exfalso; linarith
    · exfalso; linarith [memTruncT0_lt_exp_neg_one k]
  · push Not at h1
    by_cases h2 : t < memTruncT0 (k + 1)
    · have hle_e : t < Real.exp (-1) := lt_trans h2 (memTruncT0_lt_exp_neg_one (k + 1))
      simp only [not_lt.mpr h1, hle_e, h2, ↓reduceIte]
      have hanti : AntitoneOn (fun x : ℝ ↦ -x * Real.log x + memTruncC k * x)
          (Ici (memTruncT0 k)) := by
        refine antitoneOn_of_hasDerivAt_nonpos (f' := fun x ↦ -Real.log x - 1 + memTruncC k)
          (convex_Ici _) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · have hx0 : x ≠ 0 := (lt_of_lt_of_le (memTruncT0_pos k) hx).ne'
          exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
        · rw [interior_Ici] at hx
          have hx0 : 0 < x := lt_trans (memTruncT0_pos k) hx
          have hl := ((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx0.ne')).neg
          have hr := (hasDerivAt_id' x).const_mul (memTruncC k)
          convert hl.add hr using 1
          · ext z; simp
          · field_simp [hx0.ne']; ring
        · rw [interior_Ici] at hx
          have hlog_ge : memTruncC k - 1 ≤ Real.log x := by
            have := Real.log_le_log (memTruncT0_pos k) hx.le
            rwa [memTruncT0_def, Real.log_exp] at this
          linarith
      have hstep := hanti le_rfl h1 h1
      have hat : -memTruncT0 k * Real.log (memTruncT0 k) + memTruncC k * memTruncT0 k =
          memTruncT0 k := by rw [memTruncT0_def, Real.log_exp]; ring
      linarith
    · push Not at h2
      by_cases h3 : t < Real.exp (-1)
      · simp only [not_lt.mpr h1, not_lt.mpr h2, h3, ↓reduceIte]
        nlinarith [lt_of_lt_of_le (memTruncT0_pos k) h1]
      · push Not at h3
        simp only [not_lt.mpr h1, not_lt.mpr h2, not_lt.mpr h3, ↓reduceIte]
        exact memTruncPostPre_mono_k (lt_of_lt_of_le (Real.exp_pos (-1)) h3) ht1 (Nat.le_succ k)

/-- Monotonicity of `K ↦ memTruncPreValue K t` for `t ≤ 1`. -/
theorem memTruncPreValue_mono_k {t : ℝ} (ht1 : t ≤ 1) :
    Monotone (fun K ↦ memTruncPreValue K t) :=
  monotone_nat_of_le_succ fun _ ↦ memTruncPreValue_le_succ ht1

@[simp]
theorem asympInfPreValue_zero : asympInfPreValue 0 = asympInfT0 := by
  simp [asympInfPreValue_def, asympInfT0_def]

theorem asympInfPreValue_exp_neg_one :
    asympInfPreValue (Real.exp (-1)) = asympInfPostPre (Real.exp (-1)) := by
  rw [asympInfPreValue_def, asympInfPostPre_def]; congr 1; ext K
  rw [memTruncPreValue_def]
  simp [not_lt.mpr (memTruncT0_lt_exp_neg_one K).le]

/-- Unlimited-memory upper bound `asympInfT0 ≤ upperUNeg1 0`. -/
theorem asympInfT0_le_upperUNeg1_zero : asympInfT0 ≤ upperUNeg1 0 := by
  rw [asympInfT0_def, upperUNeg1_zero]
  exact ciSup_le fun k ↦ memTruncT0_le_upperT0 k

/-- For every finite memory `k : ℕ`, `memTruncPreValue k 0 < asympInfT0`. -/
theorem memTruncPreValue_lt_asympInfT0 (k : ℕ) : memTruncPreValue k 0 < asympInfT0 := by
  rw [memTruncPreValue_zero]
  refine lt_of_lt_of_le (memTruncT0_lt_succ k) (le_ciSup ?_ (k + 1))
  exact ⟨upperT0, by rintro _ ⟨j, rfl⟩; exact memTruncT0_le_upperT0 j⟩

/-- Strict memory-hierarchy dominance `memTruncValue k m t < asympInfValue m t` for `m ≤ k` and
`0 < t < t_{k+1}`. -/
theorem memTruncValue_lt_asympInfValue_of_lt {k m : ℕ} (hmk : m ≤ k) {t : ℝ}
    (ht0 : 0 < t) (ht : t < asympThreshold (k + 1)) :
    memTruncValue k m t < asympInfValue m t := by
  refine lt_of_lt_of_le (memTruncValue_lt_succ_of_lt hmk ht0 ht) ?_
  exact le_ciSup ⟨Real.exp (-1), by
    rintro _ ⟨j, rfl⟩; exact memTruncValue_le_exp_neg_one_of_pos j m ht0⟩ (k + 1)

/-- Coincidence `memTruncValue k m t = asympInfValue m t` for `m ≤ k` and `t_{k+1} ≤ t`. -/
theorem memTruncValue_eq_asympInfValue_of_ge {k m : ℕ} (hmk : m ≤ k) {t : ℝ}
    (ht_lo : asympThreshold (k + 1) ≤ t) :
    memTruncValue k m t = asympInfValue m t := by
  have ht0 : 0 < t := lt_of_lt_of_le (asympThreshold_pos (Nat.le_add_left 1 k)) ht_lo
  have heq : ∀ j, k ≤ j → memTruncValue j m t = memTruncValue k m t := by
    intro j hkj
    induction hkj with
    | refl => rfl
    | @step j hkj ih =>
      have ha_le : asympThreshold (j + 1) ≤ asympThreshold (k + 1) :=
        asympThreshold_anti_m (Nat.le_add_left 1 k) (Nat.succ_le_succ hkj)
      rw [← memTruncValue_eq_succ_of_ge (le_trans hmk hkj) (le_trans ha_le ht_lo), ih]
  refine le_antisymm (le_ciSup ⟨Real.exp (-1), by
    rintro _ ⟨j, rfl⟩; exact memTruncValue_le_exp_neg_one_of_pos j m ht0⟩ k) ?_
  refine ciSup_le fun j ↦ ?_
  by_cases hkj : k ≤ j
  · exact (heq j hkj).le
  · exact memTruncValue_mono_k ht0 (not_le.mp hkj).le

/-! ### Part 3: Unlimited-memory equations (`lower1`–`lower3`) and fixed point `t_0^\infty` -/

private theorem asympApproxW_nonneg {m : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ asympApproxW t m := by
  rw [asympApproxW_eq]
  have hlog : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
  have hnum : 0 ≤ (m : ℝ) * (-t * Real.log t) + t * (1 - t) := by
    have htlog : 0 ≤ -t * Real.log t := by
      have : -t * Real.log t = t * (-Real.log t) := by ring
      rw [this]
      exact mul_nonneg ht0.le (neg_nonneg.mpr hlog)
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg m) htlog)
      (mul_nonneg ht0.le (sub_nonneg.mpr ht1))
  have hmul : (m : ℝ) * (-t * Real.log t) + t * (1 - t) =
      t * (-(m : ℝ) * Real.log t + 1 - t) := by ring
  rw [← hmul]
  exact div_nonneg hnum (by positivity)

private theorem memTruncValue_nonneg (k m : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ memTruncValue k m t := by
  by_cases hkm : m ≤ k
  · suffices ∀ d m', m' ≤ k → k - m' ≤ d → ∀ {s : ℝ}, 0 < s → s ≤ 1 →
        0 ≤ memTruncValue k m' s from this (k - m) m hkm le_rfl ht0 ht1
    intro d; induction d with
    | zero =>
      intro m' hm' hd' s hs0 hs1; obtain rfl : m' = k := by omega
      by_cases hlt : s < asympThreshold (m' + 1)
      · rw [memTruncValue_eq_memTruncBoundaryVal m' hlt, ← asympApproxW_at_asympThreshold_succ]
        exact asympApproxW_nonneg (asympThreshold_pos (Nat.le_add_left 1 m'))
          (asympThreshold_lt_one (Nat.le_add_left 1 m')).le
      · rw [memTruncValue_of_asympThreshold_le le_rfl (not_lt.mp hlt)]
        exact asympApproxW_nonneg hs0 hs1
    | succ d ih =>
      intro m' hm' hd' s hs0 hs1
      rcases eq_or_lt_of_le hm' with rfl | hmk'
      · exact ih m' le_rfl (by omega) hs0 hs1
      · by_cases hlt : s < asympThreshold (m' + 1)
        · rw [memTruncValue_eq_integral hmk' hlt]
          set a := asympThreshold (m' + 1)
          have ha0 : 0 < a := asympThreshold_pos (Nat.le_add_left 1 m')
          have ha1 : a ≤ 1 := (asympThreshold_lt_one (Nat.le_add_left 1 m')).le
          have hi1 : 0 ≤ ∫ u in s..a, memTruncValue k (m' + 1) u *
              ((m' : ℝ) * u * s + 2 * s ^ 2) / (u ^ 3 * ((m' : ℝ) + 1)) := by
            refine intervalIntegral.integral_nonneg hlt.le fun u hu ↦ ?_
            have hu0 : 0 < u := lt_of_lt_of_le hs0 hu.1
            have hu1 : u ≤ 1 := le_trans hu.2 ha1
            have huv := ih (m' + 1) (by omega) (by omega) hu0 hu1
            exact div_nonneg (mul_nonneg huv (by positivity)) (by positivity)
          have hi2 : 0 ≤ ∫ u in a..1,
              ((m' : ℝ) * u * s + s ^ 2) / (u ^ 2 * ((m' : ℝ) + 1)) := by
            refine intervalIntegral.integral_nonneg ha1 fun u hu ↦ ?_
            have hu0 : 0 < u := lt_of_lt_of_le ha0 hu.1
            exact div_nonneg (by positivity) (by positivity)
          exact add_nonneg hi1 hi2
        · rw [memTruncValue_of_asympThreshold_le hmk'.le (not_lt.mp hlt)]
          exact asympApproxW_nonneg hs0 hs1
  · rw [memTruncValue_of_le (not_le.mp hkm).le]
    split_ifs
    · rw [← asympApproxW_at_asympThreshold_succ]
      exact asympApproxW_nonneg (asympThreshold_pos (Nat.le_add_left 1 k))
        (asympThreshold_lt_one (Nat.le_add_left 1 k)).le
    · exact asympApproxW_nonneg ht0 ht1

/-- Above `asympThreshold (m + 1)`, `asympInfValue m t` coincides with `asympApproxW t m`. -/
theorem asympInfValue_of_asympThreshold_le {m : ℕ} {t : ℝ}
    (ht : asympThreshold (m + 1) ≤ t) : asympInfValue m t = asympApproxW t m := by
  rw [← memTruncValue_eq_asympInfValue_of_ge le_rfl ht,
    memTruncValue_of_asympThreshold_le le_rfl ht]

/-- Equation (`lower1`) (`sec_inc.tex`, lines 1331–1332): for `m : ℕ` and `0 < t ≤ t_{m+1}`,
`asympInfValue m t` satisfies the limiting recursive integral equation with `asympInfValue (m + 1)`.
-/
theorem asympInfValue_eq_integral (m : ℕ) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ asympThreshold (m + 1)) :
    asympInfValue m t =
      (∫ s in t..(asympThreshold (m + 1)),
        asympInfValue (m + 1) s * ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) +
      (∫ s in (asympThreshold (m + 1))..1,
        ((m : ℝ) * s * t + t ^ 2) / (s ^ 2 * ((m : ℝ) + 1))) := by
  set a := asympThreshold (m + 1)
  have ha0 : 0 < a := asympThreshold_pos (Nat.le_add_left 1 m)
  have ha1 : a ≤ 1 := (asympThreshold_lt_one (Nat.le_add_left 1 m)).le
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [asympInfValue_of_asympThreshold_le le_rfl, intervalIntegral.integral_same, zero_add]
    have hcongr : (∫ s in a..1, ((m : ℝ) * s * a + a ^ 2) / (s ^ 2 * ((m : ℝ) + 1))) =
        ∫ s in a..1,
          ((m : ℝ) / ((m : ℝ) + 1)) * (a * s / s ^ 2) +
            (1 / ((m : ℝ) + 1)) * (a ^ 2 / s ^ 2) := by
      apply integral_congr; rw [uIcc_of_le ha1]; intro s hs; dsimp only
      have hs0 : s ≠ 0 := (lt_of_lt_of_le ha0 hs.1).ne'
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hs0, hm1]
    have hc1 : ContinuousOn (fun s : ℝ ↦ a * s / s ^ 2) (Ioi 0) := fun s hs ↦ by
      have hs0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    have hc2 : ContinuousOn (fun s : ℝ ↦ a ^ 2 / s ^ 2) (Ioi 0) := fun s hs ↦ by
      have hs0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    rw [hcongr, integral_add ((intble_Ioi hc1 ha0 zero_lt_one).const_mul _)
      ((intble_Ioi hc2 ha0 zero_lt_one).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hz : (∫ s in a..1, a * s / s ^ 2) = asympZ a := by
      have hsub : (∫ s in a..1, a * s / s ^ 2) = ∫ s in a..1, asympRank1Density a s * s := by
        congr 1; ext s; rw [asympRank1Density_apply]; ring
      rw [hsub, integral_asympRank1Density_mul_self ha0 ha1]
    have hy : (∫ s in a..1, a ^ 2 / s ^ 2) = asympY a := by
      have hsub : (∫ s in a..1, a ^ 2 / s ^ 2) =
          ∫ s in a..1, asympRank2Density a s * (s / 2) := by
        apply integral_congr; rw [uIcc_of_le ha1]; intro s hs; dsimp only
        have hs0 : s ≠ 0 := (lt_of_lt_of_le ha0 hs.1).ne'
        rw [asympRank2Density_apply]; field_simp [hs0]
      rw [hsub, integral_asympRank2Density_mul_half ha0 ha1]
    rw [hz, hy, asympApproxW_def]; ring
  · have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    set μ := volume.restrict (Ioc t a)
    have hF_meas : ∀ K : ℕ, AEStronglyMeasurable
        (fun s ↦ memTruncValue (K + m + 1) (m + 1) s * ((m : ℝ) * s * t + 2 * t ^ 2) /
          (s ^ 3 * ((m : ℝ) + 1))) μ := fun K ↦ by
      have hc : ContinuousOn (fun s ↦ memTruncValue (K + m + 1) (m + 1) s *
          ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) (Ioc t a) := fun s hs ↦ by
        have hs0 : 0 < s := lt_trans ht0 hs.1
        have hp : ContinuousOn (fun s : ℝ ↦ (m : ℝ) * s * t + 2 * t ^ 2) (Ioi 0) := by fun_prop
        have hq : ContinuousOn (fun s : ℝ ↦ s ^ 3 * ((m : ℝ) + 1)) (Ioi 0) := by fun_prop
        exact (((continuousOn_memTruncValue (K + m + 1) (m + 1) s hs0).mul (hp s hs0)).div
          (hq s hs0) (mul_ne_zero (pow_ne_zero 3 hs0.ne') hm1_pos.ne')).mono
          (fun _ hx ↦ lt_trans ht0 hx.1)
      exact hc.aestronglyMeasurable measurableSet_Ioc
    set C : ℝ := Real.exp (-1) * ((m : ℝ) * a * t + 2 * t ^ 2) / (t ^ 3 * ((m : ℝ) + 1))
    have hbound : ∀ K : ℕ, ∀ᵐ s ∂μ, ‖memTruncValue (K + m + 1) (m + 1) s *
        ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))‖ ≤ C := fun K ↦ by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      have hs0 : 0 < s := lt_trans ht0 hs.1
      have hs1 : s ≤ 1 := le_trans hs.2 ha1
      have hnn := memTruncValue_nonneg (K + m + 1) (m + 1) hs0 hs1
      have hle := memTruncValue_le_exp_neg_one_of_pos (K + m + 1) (m + 1) hs0
      have hval_nn : 0 ≤ memTruncValue (K + m + 1) (m + 1) s *
          ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1)) :=
        div_nonneg (mul_nonneg hnn (by positivity)) (by positivity)
      rw [Real.norm_of_nonneg hval_nn]
      have hnum : memTruncValue (K + m + 1) (m + 1) s * ((m : ℝ) * s * t + 2 * t ^ 2) ≤
          Real.exp (-1) * ((m : ℝ) * a * t + 2 * t ^ 2) := by
        have hmst : (m : ℝ) * s * t ≤ (m : ℝ) * a * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg m)) ht0.le
        exact mul_le_mul hle (by linarith) (by positivity) (Real.exp_pos (-1)).le
      have hden : t ^ 3 * ((m : ℝ) + 1) ≤ s ^ 3 * ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0.le hs.1.le 3) hm1_pos.le
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have hlim : ∀ᵐ s ∂μ, Tendsto (fun K : ℕ ↦ memTruncValue (K + m + 1) (m + 1) s *
        ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) atTop
        (nhds (asympInfValue (m + 1) s * ((m : ℝ) * s * t + 2 * t ^ 2) /
          (s ^ 3 * ((m : ℝ) + 1)))) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      have hs0 : 0 < s := lt_trans ht0 hs.1
      have hbase := (tendsto_memTruncValue_asympInfValue (m := m + 1) hs0).comp
        (tendsto_add_atTop_nat (m + 1))
      exact ((hbase.mul_const _).div_const _).congr fun K ↦ by
        simp only [Function.comp_apply]; ring_nf
    have htend_int : Tendsto (fun K : ℕ ↦ ∫ s in t..a,
        memTruncValue (K + m + 1) (m + 1) s * ((m : ℝ) * s * t + 2 * t ^ 2) /
          (s ^ 3 * ((m : ℝ) + 1))) atTop
        (nhds (∫ s in t..a, asympInfValue (m + 1) s * ((m : ℝ) * s * t + 2 * t ^ 2) /
          (s ^ 3 * ((m : ℝ) + 1)))) := by
      simp_rw [intervalIntegral.integral_of_le hlt.le]
      exact tendsto_integral_filter_of_norm_le_const (Eventually.of_forall hF_meas)
        ⟨C, Eventually.of_forall hbound⟩ hlim
    have htend_rhs := htend_int.add_const
      (∫ s in a..1, ((m : ℝ) * s * t + t ^ 2) / (s ^ 2 * ((m : ℝ) + 1)))
    have htend_lhs : Tendsto (fun K : ℕ ↦ memTruncValue (K + m + 1) m t) atTop
        (nhds (asympInfValue m t)) :=
      (tendsto_memTruncValue_asympInfValue ht0).comp (tendsto_add_atTop_nat (m + 1))
    have hcongr : (fun K : ℕ ↦ memTruncValue (K + m + 1) m t) =
        fun K : ℕ ↦ (∫ s in t..a, memTruncValue (K + m + 1) (m + 1) s *
          ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) +
          ∫ s in a..1, ((m : ℝ) * s * t + t ^ 2) / (s ^ 2 * ((m : ℝ) + 1)) := by
      ext K; exact memTruncValue_eq_integral (by omega) hlt
    rw [hcongr] at htend_lhs
    exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Equation (`lower2`) (`sec_inc.tex`, line 1336): for `0 < t ≤ 1`,
`asympInfPostPre t = ∫ s in t..1, t * asympInfValue 0 s / s ^ 2`. -/
theorem asympInfPostPre_eq_integral {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    asympInfPostPre t = ∫ s in t..1, t * asympInfValue 0 s / s ^ 2 := by
  set μ := volume.restrict (Ioc t 1)
  have hF_meas : ∀ K : ℕ, AEStronglyMeasurable
      (fun s ↦ t * memTruncValue K 0 s / s ^ 2) μ := fun K ↦ by
    have hc : ContinuousOn (fun s ↦ t * memTruncValue K 0 s / s ^ 2) (Ioc t 1) := fun s hs ↦ by
      have hs0 : 0 < s := lt_trans ht0 hs.1
      exact ((continuousWithinAt_const.mul (continuousOn_memTruncValue K 0 s hs0)).div
        ((continuous_pow 2).continuousWithinAt) (pow_ne_zero 2 hs0.ne')).mono
        (fun _ hx ↦ lt_trans ht0 hx.1)
    exact hc.aestronglyMeasurable measurableSet_Ioc
  set C : ℝ := t * Real.exp (-1) / t ^ 2
  have hbound : ∀ K : ℕ, ∀ᵐ s ∂μ, ‖t * memTruncValue K 0 s / s ^ 2‖ ≤ C := fun K ↦ by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    have hs0 : 0 < s := lt_trans ht0 hs.1
    have hnn := memTruncValue_nonneg K 0 hs0 hs.2
    have hle := memTruncValue_le_exp_neg_one_of_pos K 0 hs0
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg ht0.le hnn) (sq_nonneg s))]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hle ht0.le) (sq_pos_of_pos ht0)
      (pow_le_pow_left₀ ht0.le hs.1.le 2)
  have hlim : ∀ᵐ s ∂μ, Tendsto (fun K : ℕ ↦ t * memTruncValue K 0 s / s ^ 2) atTop
      (nhds (t * asympInfValue 0 s / s ^ 2)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    exact ((tendsto_memTruncValue_asympInfValue (m := 0) (lt_trans ht0 hs.1)).const_mul t).div_const
      _
  have htend_int : Tendsto (fun K : ℕ ↦ ∫ s in t..1, t * memTruncValue K 0 s / s ^ 2) atTop
      (nhds (∫ s in t..1, t * asympInfValue 0 s / s ^ 2)) := by
    simp_rw [intervalIntegral.integral_of_le ht1]
    exact tendsto_integral_filter_of_norm_le_const (Eventually.of_forall hF_meas)
      ⟨C, Eventually.of_forall hbound⟩ hlim
  have hcongr : (fun K : ℕ ↦ memTruncPostPre K t) =
      fun K : ℕ ↦ ∫ s in t..1, t * memTruncValue K 0 s / s ^ 2 := by
    ext K; rw [memTruncPostPre_def]
  have htend_lhs := tendsto_memTruncPostPre_asympInfPostPre ht0 ht1
  rw [hcongr] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_int

private theorem asympInfT0_pos : 0 < asympInfT0 :=
  lt_trans (memTruncT0_pos 0)
    (by rw [← memTruncPreValue_zero]; exact memTruncPreValue_lt_asympInfT0 0)

private theorem asympInfT0_lt_exp_neg_one : asympInfT0 < Real.exp (-1) :=
  lt_of_le_of_lt (by simpa [upperUNeg1_zero] using asympInfT0_le_upperUNeg1_zero)
    upperT0_lt_exp_neg_one

private theorem asympInfT0_eq_exp :
    asympInfT0 = Real.exp (Real.exp 1 * asympInfPostPre (Real.exp (-1)) - 2) := by
  have hexp0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp1 : Real.exp (-1) ≤ 1 := (Real.exp_lt_one_iff.mpr (by norm_num)).le
  have ht_pp := tendsto_memTruncPostPre_asympInfPostPre hexp0 hexp1
  have ht_c : Tendsto (fun K ↦ memTruncC K - 1) atTop
      (nhds (Real.exp 1 * asympInfPostPre (Real.exp (-1)) - 2)) := by
    have h := (ht_pp.const_mul (Real.exp 1)).sub_const 2
    refine h.congr fun K ↦ ?_
    rw [memTruncC_def]; ring
  have ht_exp : Tendsto memTruncT0 atTop
      (nhds (Real.exp (Real.exp 1 * asympInfPostPre (Real.exp (-1)) - 2))) :=
    ((Real.continuous_exp.tendsto _).comp ht_c).congr fun K ↦ (memTruncT0_def K).symm
  exact tendsto_nhds_unique tendsto_memTruncT0_asympInfT0 ht_exp

private theorem memTruncPreValue_le_exp_neg_one (k : ℕ) {t : ℝ} (ht1 : t ≤ 1) :
    memTruncPreValue k t ≤ Real.exp (-1) := by
  rw [memTruncPreValue_def]
  split_ifs with h1 h2
  · exact (memTruncT0_lt_exp_neg_one k).le
  · have ht0 : 0 < t := lt_of_lt_of_le (memTruncT0_pos k) (not_lt.mp h1)
    have hz := asympZ_le_exp_neg_one_of_pos ht0
    rw [asympZ_apply] at hz
    have hc := memTruncC_neg k
    nlinarith
  · have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos (-1)) (not_lt.mp h2)
    rw [memTruncPostPre_def]
    have hc1 : ContinuousOn (fun s ↦ t * memTruncValue k 0 s / s ^ 2) (Ioi 0) :=
      fun s hs ↦ (continuousOn_const.mul (continuousOn_memTruncValue k 0) s hs).div
        ((continuous_pow 2).continuousWithinAt) (pow_ne_zero 2 hs.ne')
    have hc2 : ContinuousOn (fun s ↦ Real.exp (-1) * (t / s ^ 2)) (Ioi 0) := fun s hs ↦ by
      have h0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    have hmono := integral_mono_on ht1 (intble_Ioi hc1 ht0 zero_lt_one)
      (intble_Ioi hc2 ht0 zero_lt_one) fun s hs ↦ by
        have hv := memTruncValue_le_exp_neg_one_of_pos k 0 (lt_of_lt_of_le ht0 hs.1)
        rw [show Real.exp (-1) * (t / s ^ 2) = t * Real.exp (-1) / s ^ 2 by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv ht0.le) (sq_nonneg s)
    have hid : (∫ s in t..1, Real.exp (-1) * (t / s ^ 2)) = Real.exp (-1) * (1 - t) := by
      have hderiv : ∀ s ∈ uIcc t 1,
          HasDerivAt (fun x : ℝ ↦ Real.exp (-1) * (-t / x)) (Real.exp (-1) * (t / s ^ 2)) s := by
        intro s hs; rw [uIcc_of_le ht1] at hs
        have hs0 : s ≠ 0 := (lt_of_lt_of_le ht0 hs.1).ne'
        convert ((hasDerivAt_inv hs0).const_mul (-t)).const_mul (Real.exp (-1)) using 1 <;>
          [ext x; skip] <;> ring
      rw [integral_eq_sub_of_hasDerivAt hderiv (intble_Ioi hc2 ht0 zero_lt_one)]
      field_simp [ht0.ne']; ring
    have hle1 : Real.exp (-1) * (1 - t) ≤ Real.exp (-1) := by nlinarith [Real.exp_pos (-1)]
    linarith

/-- Convergence `memTruncPreValue K t → asympInfPreValue t` as `K → ∞` for `t ≤ 1`. -/
theorem tendsto_memTruncPreValue_asympInfPreValue {t : ℝ} (ht1 : t ≤ 1) :
    Tendsto (fun K ↦ memTruncPreValue K t) atTop (nhds (asympInfPreValue t)) :=
  tendsto_atTop_ciSup (memTruncPreValue_mono_k ht1)
    ⟨Real.exp (-1), by rintro _ ⟨K, rfl⟩; exact memTruncPreValue_le_exp_neg_one K ht1⟩

/-- On `t ≤ asympInfT0`, `asympInfPreValue t = asympInfT0`. -/
theorem asympInfPreValue_of_le_asympInfT0 {t : ℝ} (ht1 : t ≤ asympInfT0) :
    asympInfPreValue t = asympInfT0 := by
  have hexp_lt : asympInfT0 < Real.exp (-1) := asympInfT0_lt_exp_neg_one
  have h1 : t ≤ 1 := le_trans ht1 (le_trans hexp_lt.le (Real.exp_lt_one_iff.mpr (by norm_num)).le)
  have htend_lhs := tendsto_memTruncPreValue_asympInfPreValue h1
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · have htend_rhs : Tendsto (fun K ↦ memTruncPreValue K asympInfT0) atTop
        (nhds asympInfT0) := by
      have hcongr : (fun K ↦ memTruncPreValue K asympInfT0) =
          fun K ↦ -asympInfT0 * Real.log asympInfT0 + memTruncC K * asympInfT0 := by
        ext K
        have hk_lt : memTruncT0 K < asympInfT0 := by
          rw [← memTruncPreValue_zero]; exact memTruncPreValue_lt_asympInfT0 K
        rw [memTruncPreValue_def]; simp [not_lt.mpr hk_lt.le, hexp_lt]
      have ht_pp := tendsto_memTruncPostPre_asympInfPostPre (Real.exp_pos (-1))
        (Real.exp_lt_one_iff.mpr (by norm_num)).le
      have ht_c : Tendsto memTruncC atTop
          (nhds (Real.exp 1 * asympInfPostPre (Real.exp (-1)) - 1)) := by
        have h := (ht_pp.const_mul (Real.exp 1)).sub_const 1
        exact h.congr fun K ↦ by rw [memTruncC_def]
      have ht_val : Tendsto (fun K ↦ -asympInfT0 * Real.log asympInfT0 + memTruncC K * asympInfT0)
          atTop (nhds (-asympInfT0 * Real.log asympInfT0 +
            (Real.exp 1 * asympInfPostPre (Real.exp (-1)) - 1) * asympInfT0)) :=
        tendsto_const_nhds.add (ht_c.mul_const asympInfT0)
      have hlog : Real.log asympInfT0 = Real.exp 1 * asympInfPostPre (Real.exp (-1)) - 2 := by
        rw [asympInfT0_eq_exp, Real.log_exp]
      have hlim_eq : -asympInfT0 * Real.log asympInfT0 +
          (Real.exp 1 * asympInfPostPre (Real.exp (-1)) - 1) * asympInfT0 = asympInfT0 := by
        rw [hlog]; ring
      rw [hcongr]; rwa [hlim_eq] at ht_val
    exact tendsto_nhds_unique htend_lhs htend_rhs
  · obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, t < memTruncT0 K0 := by
      have hlt_supr : t < ⨆ K, memTruncT0 K := by rwa [← asympInfT0_def]
      have hb : BddAbove (range memTruncT0) :=
        ⟨upperT0, by rintro _ ⟨j, rfl⟩; exact memTruncT0_le_upperT0 j⟩
      by_contra! hle
      exact absurd (ciSup_le hle) (not_le.mpr hlt_supr)
    have hev : ∀ᶠ K in atTop, memTruncPreValue K t = memTruncT0 K := by
      refine eventually_atTop.mpr ⟨K0, fun K hK ↦ ?_⟩
      have htk : t < memTruncT0 K := lt_of_lt_of_le hK0 (memTruncT0_strictMono.monotone hK)
      rw [memTruncPreValue_def]; simp [htk]
    exact tendsto_nhds_unique htend_lhs
      (tendsto_memTruncT0_asympInfT0.congr' (hev.mono fun _ h ↦ h.symm))

/-- Fixed-point identity `asympInfPreValue asympInfT0 = asympInfT0` (`sec_inc.tex`, line 1343). -/
@[simp]
theorem asympInfPreValue_at_asympInfT0 : asympInfPreValue asympInfT0 = asympInfT0 :=
  asympInfPreValue_of_le_asympInfT0 le_rfl

/-- Coincidence `asympInfPreValue t = asympInfPostPre t` on `[e^{-1}, 1]`. -/
theorem asympInfPreValue_of_exp_neg_one_le {t : ℝ} (ht0 : Real.exp (-1) ≤ t) (ht1 : t ≤ 1) :
    asympInfPreValue t = asympInfPostPre t := by
  have hcongr : (fun K ↦ memTruncPreValue K t) = fun K ↦ memTruncPostPre K t := by
    ext K; rw [memTruncPreValue_def]
    simp [not_lt.mpr (le_trans (memTruncT0_lt_exp_neg_one K).le ht0), not_lt.mpr ht0]
  have ht_l := tendsto_memTruncPreValue_asympInfPreValue ht1
  have ht_r := tendsto_memTruncPostPre_asympInfPostPre (lt_of_lt_of_le (Real.exp_pos (-1)) ht0) ht1
  rw [hcongr] at ht_l
  exact tendsto_nhds_unique ht_l ht_r

/-- Equation (`lower3`) (`sec_inc.tex`, line 1341): for `t ∈ [asympInfT0, e^{-1}]`,
`(∫ s in t..(e^{-1}), t / s) + (∫ s in (e^{-1})..1, t * asympInfValue 0 s / s ^ 2) =
  asympInfPreValue t`. -/
theorem asympInfPreValue_eq_integral {t : ℝ} (ht : t ∈ Icc asympInfT0 (Real.exp (-1))) :
    (∫ s in t..(Real.exp (-1)), t / s) +
      (∫ s in (Real.exp (-1))..1, t * asympInfValue 0 s / s ^ 2) = asympInfPreValue t := by
  have ht1 : t ≤ 1 := le_trans ht.2 (Real.exp_lt_one_iff.mpr (by norm_num)).le
  have hexp0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp1 : Real.exp (-1) ≤ 1 := (Real.exp_lt_one_iff.mpr (by norm_num)).le
  have hpp := asympInfPostPre_eq_integral hexp0 hexp1
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have hint_scale : (∫ s in (Real.exp (-1))..1, t * asympInfValue 0 s / s ^ 2) =
      Real.exp 1 * t * asympInfPostPre (Real.exp (-1)) := by
    have hcongr : (∫ s in (Real.exp (-1))..1, t * asympInfValue 0 s / s ^ 2) =
        ∫ s in (Real.exp (-1))..1,
          (Real.exp 1 * t) * (Real.exp (-1) * asympInfValue 0 s / s ^ 2) := by
      congr 1; ext s
      calc t * asympInfValue 0 s / s ^ 2
          = (Real.exp 1 * Real.exp (-1)) * t * asympInfValue 0 s / s ^ 2 := by rw [hexp, one_mul]
        _ = (Real.exp 1 * t) * (Real.exp (-1) * asympInfValue 0 s / s ^ 2) := by ring
    rw [hcongr, intervalIntegral.integral_const_mul, ← hpp]
  rw [hint_scale, add_comm]
  have hcongr_k : (fun K : ℕ ↦ memTruncPreValue K t) =
      fun K : ℕ ↦ Real.exp 1 * t * memTruncPostPre K (Real.exp (-1)) +
        ∫ s in t..(Real.exp (-1)), t / s := by
    ext K
    have hk_le : memTruncT0 K ≤ t := by
      have hk := memTruncPreValue_lt_asympInfT0 K
      rw [memTruncPreValue_zero] at hk
      exact le_trans hk.le ht.1
    exact (memTruncPreValue_eq_integral K ⟨hk_le, ht.2⟩).symm
  have ht_l := tendsto_memTruncPreValue_asympInfPreValue ht1
  rw [hcongr_k] at ht_l
  have ht_r : Tendsto (fun K : ℕ ↦ Real.exp 1 * t * memTruncPostPre K (Real.exp (-1)) +
        ∫ s in t..(Real.exp (-1)), t / s) atTop
      (nhds (Real.exp 1 * t * asympInfPostPre (Real.exp (-1)) +
        ∫ s in t..(Real.exp (-1)), t / s)) :=
    ((tendsto_memTruncPostPre_asympInfPostPre hexp0 hexp1).const_mul (Real.exp 1 * t)).add_const _
  exact tendsto_nhds_unique ht_r ht_l

end Papers.arxiv_2409_04153

