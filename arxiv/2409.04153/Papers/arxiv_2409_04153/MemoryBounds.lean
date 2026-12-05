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
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Memory-Truncated Value Hierarchy, Integral Bounds, and Certified Enclosures

This module completes the continuous-time asymptotic analysis from Section 5 of Ramsey
(`arXiv:2409.04153v1`):
1. Scaling limit `bayesUpdate (n_N) (k_N) p → asympBayesUpdate s_m s_{m+1} p` as `N → ∞`.
2. Evaluation of `\int_{e^{-1}}^1 \frac{t u(s, 2)}{s^2}\,ds = t(c_3 + 1)`, repaired pre-threshold
   identity on `[t_0^u, e^{-1}]`, and disproof of the literal `\label{upper6}` display.
3. General memory-`k` value functions `memTruncValue`, `memTruncPostPre`, `memTruncPreValue`,
   continuity on `(0, \infty)`, integral equations (`\label{lower4}`–`\label{lower8}`), negativity
   `memTruncC k < 0`, and agreement at `k = 1` with `ex3C3`, `ex3C6`, and `ex3T0` of Example 3.
4. Coincidence `v^k(t, m) = v^{k+1}(t, m)` on `[t_{k+1}, 1]` (refuting strict `<` on `[0, 1]`),
   strict `<` on `(0, t_{k+1})`, and the gap bound for `memTruncT0 (k + 1) - memTruncT0 k`.
5. Certified enclosures `0.5671 < t_1 < 0.5672`, `0.4776 < t_2 < 0.4777`, `0.1990 < t_0^1 < 0.1991`,
   `0.1995 < t_0^u < 0.1996`, positivity of `poissonTailBound k`, and
   `memTruncErrorBound 3 < 2 \times 10^{-6}`.

## Main declarations and source correspondence

* `\label{asymp3}` (`sec_inc.tex`, line 1178): `tendsto_bayesUpdate_asympBayesUpdate`.
* `\label{upper4}`–`\label{upper6}` (`sec_inc.tex`, lines 1254–1277):
  `integral_exp_neg_one_to_one_upperU2`, `upperUNeg1_eq_pre_threshold_integral`,
  `upper6_literal_ne_upperC3_sub_log`, `upperT0_pos`, `upperT0_lt_exp_neg_one`, `upperUNeg1_zero`.
* `\label{lower4}`–`\label{lower8}`, `\label{ex3}` (`sec_inc.tex`, lines 1347–1504):
  `memTruncValue`, `continuousOn_memTruncValue`, `memTruncPostPre_eq_split`,
  `memTruncPreValue_eq_integral`, `memTruncPostPre_one_exp_neg_one`, `memTruncC_one_eq_ex3C6`,
  `memTruncT0_one_eq_ex3T0`, `memTruncPreValue_one_zero`.
* `\label{bound1}`–`\label{bound5}`, `\label{tabbound}` (`sec_inc.tex`,
  lines 1306–1355, 1506–1568): `memTruncValue_eq_succ_of_ge`, `memTruncValue_lt_succ_of_lt`,
  `memTruncBoundaryVal_strictMono`, `memTruncT0_succ_sub_le`, `asympThreshold_one_bounds`,
  `asympThreshold_two_bounds`, `ex3T0_bounds`, `upperT0_bounds`, `poissonTailBound_pos`,
  `memTruncErrorBound_three_lt`, `memTruncErrorBound_three_bounds`.

## Formalization Notes

* Equation (`\label{upper6}`, `sec_inc.tex`, line 1268) omits `t` in the second integral, differing
  from `c_3 t - t \ln t` by `(c_3 + 1)(1 - t) > 0` on `[t_0^u, e^{-1}]`
  (`upper6_literal_ne_upperC3_sub_log`); restoring `t` gives `u(t, -1)`
  (`upperUNeg1_eq_pre_threshold_integral`).
* In Section 5.2 (`sec_inc.tex`, line 1354), strict inequality `v^k(t, m) < v^{k+1}(t, m)` is
  stated on `[0, 1]`, whereas equality holds on `[t_{k+1}, 1]` (`memTruncValue_eq_succ_of_ge`) and
  strict `<` holds on `(0, t_{k+1})` (`memTruncValue_lt_succ_of_lt`).
* Table `\ref{tabbound}` (`sec_inc.tex`, line 1564) prints $1.714 \times 10^{-6}$ for the `k = 3`
  upper bound `memTruncErrorBound 3`, whereas `1.174e-6 < memTruncErrorBound 3 < 1.175e-6`
  (`memTruncErrorBound_three_bounds`, transposed digits `17` vs `71`).
-/

@[expose] public section

namespace Papers.arxiv_2409_04153

open Filter Set MeasureTheory intervalIntegral

private theorem upperC1_eq : upperC1 = 1 - asympThreshold 1 - (asympThreshold 1) ^ 2 / 2 := rfl
private theorem upperC3_eq :
    upperC3 = (3 * (asympThreshold 1) ^ 2 + 2 * (asympThreshold 1) ^ 3 - 5) / 6 := rfl
private theorem upperT0_eq : upperT0 = Real.exp (upperC3 - 1) := rfl
private theorem upperU2_eq (t : ℝ) : upperU2 t =
    if t < asympThreshold 1 then upperC1 * t + t * (Real.log t) ^ 2 / 2 else t * (1 - t) := rfl
private theorem upperUNeg1_eq (t : ℝ) : upperUNeg1 t =
    if t < upperT0 then upperT0 else if t < Real.exp (-1) then upperC3 * t - t * Real.log t
    else if t < asympThreshold 1 then
      upperC2 * t - upperC1 * t * Real.log t - t * (Real.log t) ^ 3 / 6
    else t * (t - 1 - Real.log t) := rfl
private theorem ex3C1_eq : ex3C1 = 1 / asympThreshold 1 + asympThreshold 1 - 2 := rfl
private theorem ex3C2_eq : ex3C2 = -asympThreshold 1 - (asympThreshold 1) ^ 2 / 2 := rfl
private theorem ex3C3_eq : ex3C3 = (3 * asympThreshold 2 - (asympThreshold 2) ^ 2) / 4 := rfl
private theorem ex3C4_eq :
    ex3C4 = (1 - 2 * asympThreshold 2) / 4 - 1 / (4 * asympThreshold 2) + ex3C1 := rfl
private theorem ex3C5_eq : ex3C5 = ex3C2 + 5 * ((asympThreshold 2) ^ 2 - 1) / 8 +
    asympThreshold 2 * (2 - ex3C1 + ex3C4) := rfl
private theorem ex3C6_eq : ex3C6 = ex3C5 - 1 - ex3C4 * Real.exp (-1) + Real.exp 1 * ex3C3 := rfl
private theorem ex3T0_eq : ex3T0 = Real.exp (-1 + ex3C6) := rfl
private theorem poissonTailBound_eq (k : ℕ) : poissonTailBound k = 1 - ∑ i ∈ Finset.range (k + 2),
    Real.exp (-poissonParam k) * (poissonParam k) ^ i / (Nat.factorial i : ℝ) := rfl
private theorem memTruncErrorBound_eq (k : ℕ) : memTruncErrorBound k =
    (((k : ℝ) * asympThreshold (k + 1) + (asympThreshold (k + 1)) ^ 2) / ((k : ℝ) + 1) ^ 2) *
      poissonTailBound k := rfl

private theorem continuousOn_if_lt_of_eq {S : Set ℝ} {a : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (heq : a ∈ S → f a = g a) :
    ContinuousOn (fun x ↦ if x < a then f x else g x) S := fun x hx ↦ by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp (hf x hx) ε hε
    refine ⟨min δ (a - x), lt_min hδ (sub_pos.mpr hlt), fun y hy hd ↦ ?_⟩
    have hya : y < a := by
      linarith [(abs_lt.mp (lt_of_lt_of_le (Real.dist_eq y x ▸ hd) (min_le_right _ _))).2]
    simpa [hlt, hya] using hb hy (lt_of_lt_of_le hd (min_le_left _ _))
  · obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hf x hx) ε hε
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hg x hx) ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hd ↦ ?_⟩
    by_cases hya : y < x
    · simpa [hya, heq hx] using hb₁ hy (lt_of_lt_of_le hd (min_le_left _ _))
    · simpa [hya] using hb₂ hy (lt_of_lt_of_le hd (min_le_right _ _))
  · obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp (hg x hx) ε hε
    refine ⟨min δ (x - a), lt_min hδ (sub_pos.mpr hgt), fun y hy hd ↦ ?_⟩
    have hya : ¬y < a := by
      linarith [(abs_lt.mp (lt_of_lt_of_le (Real.dist_eq y x ▸ hd) (min_le_right _ _))).1]
    simpa [not_lt.mpr hgt.le, hya] using hb hy (lt_of_lt_of_le hd (min_le_left _ _))

private theorem intble_of_contOn_Ioi {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact hf.mono fun _ hx ↦ lt_of_lt_of_le (lt_min ha hb) hx.1

private theorem continuousOn_integral_left_Ioi {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    {b : ℝ} (hb : 0 < b) : ContinuousOn (fun t ↦ ∫ s in t..b, f s) (Ioi 0) := fun t ht ↦ by
  have ht0 : 0 < t := ht; set c := min (t / 2) b; set d := max (t + 1) b
  have hc0 : 0 < c := lt_min (half_pos ht0) hb
  have hcd : c ≤ d := le_trans (min_le_right _ _) (le_max_right _ _)
  have hint : IntegrableOn f (uIcc c d) := by
    rw [uIcc_of_le hcd]
    have hf_icc : ContinuousOn f (Icc c d) := hf.mono fun _ hx ↦ lt_of_lt_of_le hc0 hx.1
    exact hf_icc.integrableOn_Icc
  have hprim : ContinuousOn (fun u ↦ ∫ s in c..u, f s) (Icc c d) := by
    simpa [uIcc_of_le hcd] using continuousOn_primitive_interval hint
  have ht_mem : Icc c d ∈ nhds t := mem_of_superset
    (Ioo_mem_nhds (by linarith : t / 2 < t) (by linarith : t < t + 1))
    fun u hu ↦ ⟨le_trans (min_le_left _ _) hu.1.le, le_trans hu.2.le (le_max_left _ _)⟩
  have hcont : ContinuousAt (fun u ↦ (∫ s in c..b, f s) - ∫ s in c..u, f s) t :=
    continuousAt_const.sub ((hprim t (mem_of_mem_nhds ht_mem)).continuousAt ht_mem)
  refine (hcont.congr (eventuallyEq_of_mem ht_mem fun u hu ↦ ?_)).continuousWithinAt
  have hu0 : 0 < u := lt_of_lt_of_le hc0 hu.1
  linarith [integral_add_adjacent_intervals (intble_of_contOn_Ioi hf hc0 hu0)
    (intble_of_contOn_Ioi hf hu0 hb)]

private theorem integral_mul_inv_pos {t a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ s in a..b, t / s) = t * (Real.log b - Real.log a) := by
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt (fun x ↦ t * Real.log x) (t / s) s := fun s hs ↦ by
    rw [uIcc_of_le hab] at hs
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log (lt_of_lt_of_le ha hs.1).ne').const_mul t
  have hint := intble_of_contOn_Ioi (f := fun s ↦ t / s) (fun s hs ↦ by
    have hs0 : s ≠ 0 := hs.ne'; exact ContinuousAt.continuousWithinAt
      (by fun_prop (disch := assumption))) ha (lt_of_lt_of_le ha hab)
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]; ring

/-! ### Part 1: Asymptotic scaling limit of discrete Bayesian updating -/

/-- If discrete decision moments `nseq N` and `kseq N` satisfy `nseq N / N → s_m` and
`kseq N / N → s_next` as `N → ∞` with `0 < s_m ≤ s_next` and `p ∈ [0, 1]`, then
`bayesUpdate (nseq N) (kseq N) p` converges to `asympBayesUpdate s_m s_next p`. -/
theorem tendsto_bayesUpdate_asympBayesUpdate {nseq kseq : ℕ → ℕ} {s_m s_next p : ℝ}
    (hn : Tendsto (fun N : ℕ ↦ (nseq N : ℝ) / (N : ℝ)) atTop (nhds s_m))
    (hk : Tendsto (fun N : ℕ ↦ (kseq N : ℝ) / (N : ℝ)) atTop (nhds s_next))
    (hs : 0 < s_m) (hsn : s_m ≤ s_next) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun N : ℕ ↦ bayesUpdate (nseq N) (kseq N) p) atTop
      (nhds (asympBayesUpdate s_m s_next p)) := by
  have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hn' : Tendsto (fun N : ℕ ↦ (nseq N : ℝ) / N - 1 / N) atTop (nhds s_m) := by
    simpa using hn.sub hinv
  have hk' : Tendsto (fun N : ℕ ↦ (kseq N : ℝ) / N - 2 * (1 / N)) atTop (nhds s_next) := by
    simpa using hk.sub (hinv.const_mul 2)
  have hnum := (hk'.mul_const p).add (hn'.mul_const (1 - p))
  have hden := (hk'.mul_const p).add ((hn'.mul_const (1 - p)).const_mul 2)
  rw [asympBayesUpdate_apply, show s_next * p + 2 * s_m * (1 - p) =
    s_next * p + 2 * (s_m * (1 - p)) by ring]
  refine (hnum.div hden (ne_of_gt (by nlinarith))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((kseq N : ℝ) - 2) * p + ((nseq N : ℝ) - 1) * (1 - p) = (N : ℝ) *
      (((kseq N : ℝ) / N - 2 * (1 / N)) * p + ((nseq N : ℝ) / N - 1 / N) * (1 - p)) := by
    field_simp [hN_ne]
  have h2 : ((kseq N : ℝ) - 2) * p + 2 * ((nseq N : ℝ) - 1) * (1 - p) = (N : ℝ) *
      (((kseq N : ℝ) / N - 2 * (1 / N)) * p + 2 * (((nseq N : ℝ) / N - 1 / N) * (1 - p))) := by
    field_simp [hN_ne]
  rw [bayesUpdate_def, h1, h2, mul_div_mul_left _ _ hN_ne]; rfl

/-! ### Part 2: Repaired revealed-rank pre-threshold integral and disproof of literal display -/

/-- The constant `upperC3` satisfies `0 < upperC3 + 1`. -/
theorem upperC3_add_one_pos : 0 < upperC3 + 1 := by
  have ht1 : 0 < asympThreshold 1 := asympThreshold_pos le_rfl
  rw [upperC3_eq, show (3 * (asympThreshold 1) ^ 2 + 2 * (asympThreshold 1) ^ 3 - 5) / 6 + 1 =
    (3 * (asympThreshold 1) ^ 2 + 2 * (asympThreshold 1) ^ 3 + 1) / 6 by ring]
  positivity

/-- The constant `upperC3` is strictly negative. -/
theorem upperC3_neg : upperC3 < 0 := by
  rw [upperC3_eq]
  nlinarith [asympThreshold_pos (m := 1) le_rfl, asympThreshold_lt_one (m := 1) le_rfl,
    sq_nonneg (asympThreshold 1)]

/-- The revealed-rank initial threshold `upperT0` is strictly positive. -/
theorem upperT0_pos : 0 < upperT0 := by rw [upperT0_eq]; exact Real.exp_pos _

/-- The revealed-rank initial threshold satisfies `upperT0 < e^{-1}`. -/
theorem upperT0_lt_exp_neg_one : upperT0 < Real.exp (-1) := by
  rw [upperT0_eq]; exact Real.exp_lt_exp.mpr (by linarith [upperC3_neg])

/-- At `t = 0`, the revealed-rank value function equals `upperT0`. -/
@[simp]
theorem upperUNeg1_zero : upperUNeg1 0 = upperT0 := by rw [upperUNeg1_eq]; simp [upperT0_pos]

private theorem continuousOn_upperU2 : ContinuousOn upperU2 (Ioi 0) := by
  rw [funext upperU2_eq]
  refine continuousOn_if_lt_of_eq (fun x hx ↦ ?_)
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
    (fun _ ↦ by simpa [asympY_apply] using upperU2_boundary_at_t1)
  have hx0 : x ≠ 0 := hx.ne'
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))

/-- Integral of `t * upperU2 s / s ^ 2` across `[e^{-1}, 1]`: splitting at `asympThreshold 1`
gives `t * (upperC3 + 1)`, which equals `e * t * upperUNeg1 (e^{-1})`. -/
theorem integral_exp_neg_one_to_one_upperU2 (t : ℝ) :
    (∫ s in (Real.exp (-1))..1, t * upperU2 s / s ^ 2) = t * (upperC3 + 1) ∧
      t * (upperC3 + 1) = Real.exp 1 * t * upperUNeg1 (Real.exp (-1)) := by
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have ht1_gt : Real.exp (-1) < asympThreshold 1 := exp_neg_one_lt_asympThreshold le_rfl
  have ht1_lt : asympThreshold 1 < 1 := asympThreshold_lt_one le_rfl
  have hcont : ContinuousOn (fun s ↦ upperU2 s / s ^ 2) (Ioi 0) := fun s hs ↦
    (continuousOn_upperU2 s hs).div ((continuous_pow 2).continuousWithinAt) (pow_ne_zero 2 hs.ne')
  have hbase : (∫ s in (Real.exp (-1))..1, upperU2 s / s ^ 2) = upperC3 + 1 := by
    have hsplit := (integral_add_adjacent_intervals
      (intble_of_contOn_Ioi hcont hexp_pos (lt_trans hexp_pos ht1_gt))
      (intble_of_contOn_Ioi hcont (lt_trans hexp_pos ht1_gt) zero_lt_one)).symm
    have hc1 : (∫ s in (Real.exp (-1))..(asympThreshold 1), upperU2 s / s ^ 2) =
        ∫ s in (Real.exp (-1))..(asympThreshold 1),
          (upperC1 * s + s * (Real.log s) ^ 2 / 2) / s ^ 2 := by
      apply integral_congr; rw [uIcc_of_le ht1_gt.le]; intro s hs; dsimp only; rw [upperU2_eq]
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · simp [hlt]
      · simp only [lt_irrefl, ↓reduceIte]
        have hb := congrArg (· / (asympThreshold 1) ^ 2) upperU2_boundary_at_t1.symm
        simpa [asympY_apply] using hb
    have hc2 : (∫ s in (asympThreshold 1)..1, upperU2 s / s ^ 2) =
        ∫ s in (asympThreshold 1)..1, s * (1 - s) / s ^ 2 := by
      apply integral_congr; rw [uIcc_of_le ht1_lt.le]; intro s hs; dsimp only
      rw [upperU2_eq]; simp [not_lt.mpr hs.1]
    have hlt1 := upperUNeg1_integral_lt_t1 le_rfl ht1_gt.le
    simp_rw [mul_div_assoc (Real.exp (-1)), intervalIntegral.integral_const_mul, Real.log_exp]
      at hlt1
    have hconst : upperC2 * Real.exp (-1) - upperC1 * Real.exp (-1) * (-1) -
        Real.exp (-1) * (-1) ^ 3 / 6 = Real.exp (-1) * (upperC3 + 1) := by
      rw [upperC3_eq, upperC1_eq]
      change (asympThreshold 1 + (asympThreshold 1) ^ 2 + (asympThreshold 1) ^ 3 / 3 - 1) *
          Real.exp (-1) - _ - _ = _; ring
    exact mul_left_cancel₀ hexp_pos.ne' (by rw [hsplit, hc1, hc2, mul_add]; linarith)
  refine ⟨by simp_rw [mul_div_assoc t, intervalIntegral.integral_const_mul, hbase], ?_⟩
  rw [upperUNeg1_at_exp_neg_one]
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  calc t * (upperC3 + 1)
      = (Real.exp 1 * Real.exp (-1)) * (t * (upperC3 + 1)) := by rw [hexp, one_mul]
    _ = Real.exp 1 * t * (Real.exp (-1) * (upperC3 + 1)) := by ring

/-- Repaired pre-threshold integral representation for `upperUNeg1` on `[upperT0, e^{-1}]`. -/
theorem upperUNeg1_eq_pre_threshold_integral {t : ℝ} (ht : t ∈ Icc upperT0 (Real.exp (-1))) :
    (∫ s in t..(Real.exp (-1)), t / s) +
      (∫ s in (Real.exp (-1))..1, t * upperU2 s / s ^ 2) = upperUNeg1 t := by
  obtain ⟨h1, h2⟩ := integral_exp_neg_one_to_one_upperU2 t
  rw [h1, h2, upperUNeg1_integral_pre_threshold (lt_of_lt_of_le upperT0_pos ht.1) ht.2]
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · rw [upperUNeg1_eq]; simp [not_lt.mpr ht.1, hlt]
  · rw [upperUNeg1_at_exp_neg_one, Real.log_exp]; ring

/-- Disproof of the literal pre-threshold display omitting `t` in the second integral on
`[upperT0, e^{-1}]`. -/
theorem upper6_literal_ne_upperC3_sub_log {t : ℝ} (ht : t ∈ Icc upperT0 (Real.exp (-1))) :
    (∫ s in t..(Real.exp (-1)), t / s) +
      (∫ s in (Real.exp (-1))..1, upperU2 s / s ^ 2) ≠ upperC3 * t - t * Real.log t := by
  have h1 := (integral_exp_neg_one_to_one_upperU2 1).1; simp only [one_mul] at h1
  rw [integral_mul_inv_pos (lt_of_lt_of_le upperT0_pos ht.1) ht.2, Real.log_exp, h1]
  have ht_lt : t < 1 := lt_of_le_of_lt ht.2 (by linarith [Real.exp_neg_one_lt_d9])
  intro heq; linarith [mul_pos upperC3_add_one_pos (sub_pos.mpr ht_lt)]

/-! ### Part 3: General memory-`k` recursive value functions and consistency at `k = 1` -/

/-- Recursive post-acceptance value function `v^k(t, m)` of Player 2 under candidate memory
truncation at `k`, defined by downward recursion on `m ≤ k`. -/
noncomputable def memTruncValue (k m : ℕ) (t : ℝ) : ℝ :=
  if k ≤ m then
    if t < asympThreshold (k + 1) then memTruncBoundaryVal k else asympApproxW t k
  else
    if t < asympThreshold (m + 1) then
      (∫ s in t..(asympThreshold (m + 1)),
        memTruncValue k (m + 1) s * ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) +
      (∫ s in (asympThreshold (m + 1))..1,
        ((m : ℝ) * s * t + t ^ 2) / (s ^ 2 * ((m : ℝ) + 1)))
    else asympApproxW t m
termination_by k - m
decreasing_by omega

private noncomputable def memTruncStepOp (m : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in t..(asympThreshold (m + 1)),
    f s * ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) +
  (∫ s in (asympThreshold (m + 1))..1, ((m : ℝ) * s * t + t ^ 2) / (s ^ 2 * ((m : ℝ) + 1)))

/-- Boundary case `k ≤ m` of `memTruncValue`. -/
theorem memTruncValue_of_le {k m : ℕ} (hkm : k ≤ m) (t : ℝ) : memTruncValue k m t =
    if t < asympThreshold (k + 1) then memTruncBoundaryVal k else asympApproxW t k := by
  rw [memTruncValue]; simp [hkm]

/-- Recursive case `m < k` of `memTruncValue`. -/
theorem memTruncValue_of_lt {k m : ℕ} (hm : m < k) (t : ℝ) : memTruncValue k m t =
    if t < asympThreshold (m + 1) then
      (∫ s in t..(asympThreshold (m + 1)),
        memTruncValue k (m + 1) s * ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) +
      (∫ s in (asympThreshold (m + 1))..1, ((m : ℝ) * s * t + t ^ 2) / (s ^ 2 * ((m : ℝ) + 1)))
    else asympApproxW t m := by
  rw [memTruncValue]; simp [not_le.mpr hm]

/-- Below `asympThreshold (k + 1)`, `memTruncValue k k t` equals `memTruncBoundaryVal k`. -/
theorem memTruncValue_eq_memTruncBoundaryVal (k : ℕ) {t : ℝ} (ht : t < asympThreshold (k + 1)) :
    memTruncValue k k t = memTruncBoundaryVal k := by rw [memTruncValue_of_le le_rfl]; simp [ht]

/-- Integral equation for `memTruncValue k m t` when `m < k` and `t < asympThreshold (m + 1)`. -/
theorem memTruncValue_eq_integral {k m : ℕ} (hm : m < k) {t : ℝ}
    (ht : t < asympThreshold (m + 1)) :
    memTruncValue k m t =
      (∫ s in t..(asympThreshold (m + 1)),
        memTruncValue k (m + 1) s * ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) +
      (∫ s in (asympThreshold (m + 1))..1,
        ((m : ℝ) * s * t + t ^ 2) / (s ^ 2 * ((m : ℝ) + 1))) := by
  rw [memTruncValue_of_lt hm]; simp [ht]

/-- Above `asympThreshold (m + 1)` with `m ≤ k`, `memTruncValue k m t = asympApproxW t m`. -/
theorem memTruncValue_of_asympThreshold_le {k m : ℕ} (hkm : m ≤ k) {t : ℝ}
    (ht : asympThreshold (m + 1) ≤ t) : memTruncValue k m t = asympApproxW t m := by
  rcases eq_or_lt_of_le hkm with rfl | hlt
  · rw [memTruncValue_of_le le_rfl]; simp [not_lt.mpr ht]
  · rw [memTruncValue_of_lt hlt]; simp [not_lt.mpr ht]

private theorem integral_tail_memTrunc (m : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (t : ℝ) :
    (∫ s in a..1, ((m : ℝ) * s * t + t ^ 2) / (s ^ 2 * ((m : ℝ) + 1))) =
      ((m : ℝ) * (t / a) * asympZ a + (t / a) ^ 2 * asympY a) / ((m : ℝ) + 1) := by
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ s ∈ uIcc a 1,
      HasDerivAt (fun x : ℝ ↦ ((m : ℝ) * t * Real.log x - t ^ 2 / x) / ((m : ℝ) + 1))
        (((m : ℝ) * s * t + t ^ 2) / (s ^ 2 * ((m : ℝ) + 1))) s := fun s hs ↦ by
    rw [uIcc_of_le ha1] at hs; have hs0 : s ≠ 0 := (lt_of_lt_of_le ha0 hs.1).ne'
    have h1 := (Real.hasDerivAt_log hs0).const_mul ((m : ℝ) * t)
    have h2 : HasDerivAt (fun x : ℝ ↦ t ^ 2 / x) (-t ^ 2 / s ^ 2) s := by
      convert (hasDerivAt_inv hs0).const_mul (t ^ 2) using 1 <;> [ext x; skip] <;> ring
    convert (h1.sub h2).div_const ((m : ℝ) + 1) using 1; field_simp [hs0, hm1_ne]; ring
  have hint := intble_of_contOn_Ioi (f := fun s ↦ ((m : ℝ) * s * t + t ^ 2) /
    (s ^ 2 * ((m : ℝ) + 1))) (fun s hs ↦ by
      have h0 : s ^ 2 * ((m : ℝ) + 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hs.ne') hm1_ne
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))) ha0 zero_lt_one
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, Real.log_one, asympZ_apply, asympY_apply]
  have ha_ne : a ≠ 0 := ha0.ne'; field_simp [ha_ne, hm1_ne]; ring

private theorem integral_density_memTrunc (m : ℕ) {t a : ℝ} (ht0 : 0 < t) (hta : t ≤ a) :
    (∫ s in t..a, ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) =
      1 - ((m : ℝ) * (t / a) + (t / a) ^ 2) / ((m : ℝ) + 1) := by
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ s ∈ uIcc t a,
      HasDerivAt (fun x : ℝ ↦ (-(m : ℝ) * t / x - t ^ 2 / x ^ 2) / ((m : ℝ) + 1))
        (((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) s := fun s hs ↦ by
    rw [uIcc_of_le hta] at hs; have hs0 : s ≠ 0 := (lt_of_lt_of_le ht0 hs.1).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ -(m : ℝ) * t / x) ((m : ℝ) * t / s ^ 2) s := by
      convert (hasDerivAt_inv hs0).const_mul (-(m : ℝ) * t) using 1 <;> [ext x; skip] <;> ring
    have h2 : HasDerivAt (fun x : ℝ ↦ t ^ 2 / x ^ 2) (-2 * t ^ 2 / s ^ 3) s := by
      convert ((hasDerivAt_inv hs0).pow 2).const_mul (t ^ 2) using 1
      · ext x; simp only [Pi.pow_apply]; ring
      · norm_num; field_simp [hs0]
    convert (h1.sub h2).div_const ((m : ℝ) + 1) using 1; field_simp [hs0, hm1_ne]; ring
  have hint := intble_of_contOn_Ioi (f := fun s ↦ ((m : ℝ) * s * t + 2 * t ^ 2) /
    (s ^ 3 * ((m : ℝ) + 1))) (fun s hs ↦ by
      have h0 : s ^ 3 * ((m : ℝ) + 1) ≠ 0 := mul_ne_zero (pow_ne_zero 3 hs.ne') hm1_ne
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))) ht0
      (lt_of_lt_of_le ht0 hta)
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  have ht_ne : t ≠ 0 := ht0.ne'; have ha_ne : a ≠ 0 := (lt_of_lt_of_le ht0 hta).ne'
  field_simp [ht_ne, ha_ne, hm1_ne]; ring

private theorem continuousOn_memTruncKernel (f : ℝ → ℝ) (hf : ContinuousOn f (Ioi 0))
    (m : ℕ) (t : ℝ) : ContinuousOn
    (fun s ↦ f s * ((m : ℝ) * s * t + 2 * t ^ 2) / (s ^ 3 * ((m : ℝ) + 1))) (Ioi 0) := by
  have hp : ContinuousOn (fun s : ℝ ↦ (m : ℝ) * s * t + 2 * t ^ 2) (Ioi 0) := by fun_prop
  have hq : ContinuousOn (fun s : ℝ ↦ s ^ 3 * ((m : ℝ) + 1)) (Ioi 0) := by fun_prop
  exact fun s hs ↦ ((hf s hs).mul (hp s hs)).div (hq s hs)
    (mul_ne_zero (pow_ne_zero 3 hs.ne') (by positivity))

private theorem memTruncStepOp_const (m : ℕ) (c : ℝ) {t : ℝ} (ht0 : 0 < t)
    (hta : t ≤ asympThreshold (m + 1)) :
    memTruncStepOp m (fun _ ↦ c) t =
      c * (1 - ((m : ℝ) * (t / asympThreshold (m + 1)) + (t / asympThreshold (m + 1)) ^ 2) /
        ((m : ℝ) + 1)) +
      ((m : ℝ) * (t / asympThreshold (m + 1)) * asympZ (asympThreshold (m + 1)) +
        (t / asympThreshold (m + 1)) ^ 2 * asympY (asympThreshold (m + 1))) / ((m : ℝ) + 1) := by
  have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m; unfold memTruncStepOp
  simp_rw [mul_div_assoc c, intervalIntegral.integral_const_mul,
    integral_density_memTrunc m ht0 hta,
    integral_tail_memTrunc m (asympThreshold_pos hm1) (asympThreshold_lt_one hm1).le]

private theorem memTruncStepOp_le (m : ℕ) {f g : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hg : ContinuousOn g (Ioi 0)) {t : ℝ} (ht0 : 0 < t) (hta : t ≤ asympThreshold (m + 1))
    (hle : ∀ s ∈ Icc t (asympThreshold (m + 1)), f s ≤ g s) :
    memTruncStepOp m f t ≤ memTruncStepOp m g t := by
  have ha0 : 0 < asympThreshold (m + 1) := asympThreshold_pos (Nat.le_add_left 1 m)
  refine add_le_add_left (integral_mono_on hta
    (intble_of_contOn_Ioi (continuousOn_memTruncKernel f hf m t) ht0 ha0)
    (intble_of_contOn_Ioi (continuousOn_memTruncKernel g hg m t) ht0 ha0) fun s hs ↦ ?_) _
  have hs0 : 0 < s := lt_of_lt_of_le ht0 hs.1
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hle s hs) (by positivity))
    (by positivity)

private theorem memTruncStepOp_lt (m : ℕ) {f g : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hg : ContinuousOn g (Ioi 0)) {t : ℝ} (ht0 : 0 < t) (hta : t < asympThreshold (m + 1))
    (hle : ∀ s ∈ Ioc t (asympThreshold (m + 1)), f s ≤ g s) (hlt : f t < g t) :
    memTruncStepOp m f t < memTruncStepOp m g t := by
  have hsub : Icc t (asympThreshold (m + 1)) ⊆ Ioi 0 := fun s hs ↦ lt_of_lt_of_le ht0 hs.1
  refine add_lt_add_of_lt_of_le (integral_lt_integral_of_continuousOn_of_le_of_exists_lt hta
    ((continuousOn_memTruncKernel f hf m t).mono hsub)
    ((continuousOn_memTruncKernel g hg m t).mono hsub) (fun s hs ↦ ?_)
    ⟨t, ⟨le_rfl, hta.le⟩, ?_⟩) le_rfl
  · have hs0 : 0 < s := lt_trans ht0 hs.1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hle s hs) (by positivity))
      (by positivity)
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt (by positivity)) (by positivity)

private theorem continuousOn_asympApproxW (m : ℕ) :
    ContinuousOn (fun t ↦ asympApproxW t m) (Ioi 0) := by
  rw [funext fun t ↦ asympApproxW_eq t m]; intro t ht
  have ht0 : t ≠ 0 := ht.ne'; have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))

/-- For all `k m : ℕ`, `memTruncValue k m` is continuous on `(0, \infty)`. -/
theorem continuousOn_memTruncValue (k m : ℕ) : ContinuousOn (memTruncValue k m) (Ioi 0) := by
  suffices ∀ d m, k - m ≤ d → ContinuousOn (memTruncValue k m) (Ioi 0) from this (k - m) m le_rfl
  intro d; induction d with
  | zero =>
    intro m hm; rw [funext (memTruncValue_of_le (by omega : k ≤ m))]
    exact continuousOn_if_lt_of_eq continuousOn_const (continuousOn_asympApproxW k)
      (fun _ ↦ (asympApproxW_at_asympThreshold_succ k).symm)
  | succ d ih =>
    intro m hm; by_cases hkm : k ≤ m
    · exact ih m (by omega)
    · have hv : ContinuousOn (memTruncValue k (m + 1)) (Ioi 0) := ih (m + 1) (by omega)
      set a := asympThreshold (m + 1)
      have ha_pos : 0 < a := asympThreshold_pos (Nat.le_add_left 1 m)
      have ha_le : a ≤ 1 := (asympThreshold_lt_one (Nat.le_add_left 1 m)).le
      rw [funext (memTruncValue_of_lt (not_le.mp hkm))]
      refine continuousOn_if_lt_of_eq ?_ (continuousOn_asympApproxW m) (fun _ ↦ ?_)
      · have hg1 : ContinuousOn (fun s ↦ memTruncValue k (m + 1) s / s ^ 2) (Ioi 0) :=
          fun s hs ↦ (hv s hs).div ((continuous_pow 2).continuousWithinAt) (pow_ne_zero 2 hs.ne')
        have hg2 : ContinuousOn (fun s ↦ memTruncValue k (m + 1) s / s ^ 3) (Ioi 0) :=
          fun s hs ↦ (hv s hs).div ((continuous_pow 3).continuousWithinAt) (pow_ne_zero 3 hs.ne')
        have hc1 : ContinuousOn (fun t : ℝ ↦ (m : ℝ) * t / ((m : ℝ) + 1)) (Ioi 0) := by fun_prop
        have hc2 : ContinuousOn (fun t : ℝ ↦ 2 * t ^ 2 / ((m : ℝ) + 1)) (Ioi 0) := by fun_prop
        have hc3 : ContinuousOn (fun t : ℝ ↦
            ((m : ℝ) * (t / a) * asympZ a + (t / a) ^ 2 * asympY a) / ((m : ℝ) + 1))
            (Ioi 0) := by fun_prop
        refine (((hc1.mul (continuousOn_integral_left_Ioi hg1 ha_pos)).add
          (hc2.mul (continuousOn_integral_left_Ioi hg2 ha_pos))).add hc3).congr fun t ht ↦ ?_
        simp only [Pi.add_apply, Pi.mul_apply]
        rw [integral_tail_memTrunc m ha_pos ha_le t]; congr 1
        have hi1 := (intble_of_contOn_Ioi hg1 ht ha_pos).const_mul ((m : ℝ) * t / ((m : ℝ) + 1))
        have hi2 := (intble_of_contOn_Ioi hg2 ht ha_pos).const_mul (2 * t ^ 2 / ((m : ℝ) + 1))
        have hcongr : (∫ s in t..a, memTruncValue k (m + 1) s * ((m : ℝ) * s * t + 2 * t ^ 2) /
            (s ^ 3 * ((m : ℝ) + 1))) = ∫ s in t..a,
            (((m : ℝ) * t / ((m : ℝ) + 1)) * (memTruncValue k (m + 1) s / s ^ 2) +
              (2 * t ^ 2 / ((m : ℝ) + 1)) * (memTruncValue k (m + 1) s / s ^ 3)) := by
          apply integral_congr; intro s hs; dsimp only
          have hs0 : s ≠ 0 := (lt_of_lt_of_le (lt_min ht ha_pos) hs.1).ne'
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hs0, hm1]
        rw [hcongr, integral_add hi1 hi2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
      · rw [integral_same, zero_add, integral_tail_memTrunc m ha_pos ha_le a,
          div_self ha_pos.ne', asympApproxW_def]; ring

/-- Expected reward `v^k(t, -1) = \int_t^1 \frac{t v^k(s, 0)}{s^2}\,ds` on `[e^{-1}, 1]` when
Player 1 has not yet accepted an object under Player 2's memory-`k` policy. -/
noncomputable def memTruncPostPre (k : ℕ) (t : ℝ) : ℝ :=
  ∫ s in t..1, t * memTruncValue k 0 s / s ^ 2

theorem memTruncPostPre_def (k : ℕ) (t : ℝ) :
    memTruncPostPre k t = ∫ s in t..1, t * memTruncValue k 0 s / s ^ 2 := rfl

@[simp]
theorem memTruncPostPre_one (k : ℕ) : memTruncPostPre k 1 = 0 := by simp [memTruncPostPre_def]

/-- Conditioning identity for `memTruncPostPre` for `0 < t` and `0 < a`. -/
theorem memTruncPostPre_eq_split (k : ℕ) {t a : ℝ} (ht0 : 0 < t) (ha0 : 0 < a) :
    memTruncPostPre k t =
      t * memTruncPostPre k a / a + ∫ s in t..a, t * memTruncValue k 0 s / s ^ 2 := by
  have hg : ContinuousOn (fun s ↦ memTruncValue k 0 s / s ^ 2) (Ioi 0) := fun s hs ↦
    (continuousOn_memTruncValue k 0 s hs).div ((continuous_pow 2).continuousWithinAt)
      (pow_ne_zero 2 hs.ne')
  rw [memTruncPostPre_def, memTruncPostPre_def]
  simp_rw [mul_div_assoc t, mul_div_assoc a, intervalIntegral.integral_const_mul]
  rw [← integral_add_adjacent_intervals (intble_of_contOn_Ioi hg ht0 ha0)
    (intble_of_contOn_Ioi hg ha0 zero_lt_one)]
  have ha_ne : a ≠ 0 := ha0.ne'; field_simp [ha_ne]; ring

/-- Pre-threshold integration constant `c = e v^k(e^{-1}, -1) - 1` for the memory-`k` policy. -/
noncomputable def memTruncC (k : ℕ) : ℝ := Real.exp 1 * memTruncPostPre k (Real.exp (-1)) - 1

theorem memTruncC_def (k : ℕ) :
    memTruncC k = Real.exp 1 * memTruncPostPre k (Real.exp (-1)) - 1 := rfl

/-- Initial acceptance threshold `t_0^k = \exp(c - 1)` for the memory-`k` policy. -/
noncomputable def memTruncT0 (k : ℕ) : ℝ := Real.exp (memTruncC k - 1)

theorem memTruncT0_def (k : ℕ) : memTruncT0 k = Real.exp (memTruncC k - 1) := rfl

/-- The memory-`k` initial threshold `memTruncT0 k` is strictly positive. -/
theorem memTruncT0_pos (k : ℕ) : 0 < memTruncT0 k := by rw [memTruncT0_def]; exact Real.exp_pos _

/-- Full pre-acceptance value function `v^k(t, -1)` across `[0, 1]`. -/
noncomputable def memTruncPreValue (k : ℕ) (t : ℝ) : ℝ :=
  if t < memTruncT0 k then memTruncT0 k
  else if t < Real.exp (-1) then -t * Real.log t + memTruncC k * t
  else memTruncPostPre k t

theorem memTruncPreValue_def (k : ℕ) (t : ℝ) : memTruncPreValue k t =
    if t < memTruncT0 k then memTruncT0 k
    else if t < Real.exp (-1) then -t * Real.log t + memTruncC k * t
    else memTruncPostPre k t := rfl

private theorem asympZ_le_exp_neg_one {t : ℝ} (ht : 0 < t) : asympZ t ≤ Real.exp (-1) := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (inv_pos.mpr (mul_pos (Real.exp_pos 1) ht))) ht.le
  rw [Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' ht.ne', Real.log_exp, mul_sub,
    mul_inv_rev, mul_inv_cancel_left₀ ht.ne'] at h
  rw [asympZ_apply, Real.exp_neg]; linarith

private theorem asympApproxW_le_exp_neg_one {t : ℝ} (ht : 0 < t) (m : ℕ) :
    asympApproxW t m ≤ Real.exp (-1) := by
  rw [asympApproxW_def, div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
  have hy : asympY t ≤ Real.exp (-1) := by
    rw [asympY_apply]; nlinarith [sq_nonneg (t - 1 / 2), Real.exp_neg_one_gt_d9]
  nlinarith [asympZ_le_exp_neg_one ht, (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]

private theorem memTruncValue_le_exp_neg_one (k m : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    memTruncValue k m t ≤ Real.exp (-1) := by
  suffices ∀ d m, k - m ≤ d → ∀ {t : ℝ}, 0 < t → t ≤ 1 → memTruncValue k m t ≤ Real.exp (-1) from
    this (k - m) m le_rfl ht0 ht1
  intro d; induction d with
  | zero =>
    intro m hm t ht0 _; rw [memTruncValue_of_le (by omega : k ≤ m)]; split_ifs
    · rw [← asympApproxW_at_asympThreshold_succ k]
      exact asympApproxW_le_exp_neg_one (asympThreshold_pos (Nat.le_add_left 1 k)) k
    · exact asympApproxW_le_exp_neg_one ht0 k
  | succ d ih =>
    intro m hm t ht0 ht1; by_cases hkm : k ≤ m
    · exact ih m (by omega) ht0 ht1
    · by_cases hlt : t < asympThreshold (m + 1)
      · rw [memTruncValue_eq_integral (not_le.mp hkm) hlt]
        set a := asympThreshold (m + 1)
        have ha0 : 0 < a := asympThreshold_pos (Nat.le_add_left 1 m)
        have ha1 : a ≤ 1 := (asympThreshold_lt_one (Nat.le_add_left 1 m)).le
        have hstep := memTruncStepOp_le m (continuousOn_memTruncValue k (m + 1)) continuousOn_const
          ht0 hlt.le fun s hs ↦ ih (m + 1) (by omega) (lt_of_lt_of_le ht0 hs.1) (hs.2.trans ha1)
        rw [memTruncStepOp_const m (Real.exp (-1)) ht0 hlt.le] at hstep
        have hy : asympY a ≤ Real.exp (-1) := by
          rw [asympY_apply]; nlinarith [sq_nonneg (a - 1 / 2), Real.exp_neg_one_gt_d9]
        have h3 : ((m : ℝ) * (t / a) * asympZ a + (t / a) ^ 2 * asympY a) / ((m : ℝ) + 1) ≤
            ((m : ℝ) * (t / a) * Real.exp (-1) + (t / a) ^ 2 * Real.exp (-1)) / ((m : ℝ) + 1) :=
          div_le_div_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_left (asympZ_le_exp_neg_one ha0) (by positivity))
              (mul_le_mul_of_nonneg_left hy (sq_nonneg _))) (by positivity)
        change memTruncStepOp m (memTruncValue k (m + 1)) t ≤ Real.exp (-1)
        linarith [show Real.exp (-1) * (1 - ((m : ℝ) * (t / a) + (t / a) ^ 2) / ((m : ℝ) + 1)) +
          ((m : ℝ) * (t / a) * Real.exp (-1) + (t / a) ^ 2 * Real.exp (-1)) / ((m : ℝ) + 1) =
          Real.exp (-1) by ring]
      · rw [memTruncValue_of_asympThreshold_le (not_le.mp hkm).le (not_lt.mp hlt)]
        exact asympApproxW_le_exp_neg_one ht0 m

/-- For every `k : ℕ`, `memTruncPostPre k (e^{-1}) < e^{-1}`. -/
theorem memTruncPostPre_exp_neg_one_lt (k : ℕ) :
    memTruncPostPre k (Real.exp (-1)) < Real.exp (-1) := by
  rw [memTruncPostPre_def]
  have hexp0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp1 : Real.exp (-1) < 1 := by linarith [Real.exp_neg_one_lt_d9]
  have hc1 : ContinuousOn (fun s ↦ Real.exp (-1) * memTruncValue k 0 s / s ^ 2) (Ioi 0) :=
    fun s hs ↦ (continuousOn_const.mul (continuousOn_memTruncValue k 0) s hs).div
      ((continuous_pow 2).continuousWithinAt) (pow_ne_zero 2 hs.ne')
  have hc2 : ContinuousOn (fun s ↦ (((0 : ℕ) : ℝ) * s * Real.exp (-1) + (Real.exp (-1)) ^ 2) /
      (s ^ 2 * (((0 : ℕ) : ℝ) + 1))) (Ioi 0) := fun s hs ↦ by
    have hden : s ^ 2 * (((0 : ℕ) : ℝ) + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hs.ne') (by positivity)
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hle := integral_mono_on hexp1.le (intble_of_contOn_Ioi hc1 hexp0 zero_lt_one)
    (intble_of_contOn_Ioi hc2 hexp0 zero_lt_one) fun s hs ↦ by
      have hv := memTruncValue_le_exp_neg_one k 0 (lt_of_lt_of_le hexp0 hs.1) hs.2
      have hrhs : (((0 : ℕ) : ℝ) * s * Real.exp (-1) + (Real.exp (-1)) ^ 2) /
          (s ^ 2 * (((0 : ℕ) : ℝ) + 1)) = (Real.exp (-1)) ^ 2 / s ^ 2 := by push_cast; ring
      change Real.exp (-1) * memTruncValue k 0 s / s ^ 2 ≤ _
      rw [hrhs]
      exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg s)
  rw [integral_tail_memTrunc 0 hexp0 hexp1.le (Real.exp (-1)), div_self hexp0.ne',
    asympY_apply] at hle
  nlinarith

/-- For every `k : ℕ`, the integration constant `memTruncC k` is strictly negative. -/
theorem memTruncC_neg (k : ℕ) : memTruncC k < 0 := by
  rw [memTruncC_def]
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  linarith [mul_lt_mul_of_pos_left (memTruncPostPre_exp_neg_one_lt k) (Real.exp_pos 1)]

/-- For every `k : ℕ`, the initial threshold satisfies `memTruncT0 k < e^{-1}`. -/
theorem memTruncT0_lt_exp_neg_one (k : ℕ) : memTruncT0 k < Real.exp (-1) := by
  rw [memTruncT0_def]; exact Real.exp_lt_exp.mpr (by linarith [memTruncC_neg k])

/-- Pre-threshold integral representation for `memTruncPreValue` on `[memTruncT0 k, e^{-1}]`. -/
theorem memTruncPreValue_eq_integral (k : ℕ) {t : ℝ}
    (ht : t ∈ Icc (memTruncT0 k) (Real.exp (-1))) :
    Real.exp 1 * t * memTruncPostPre k (Real.exp (-1)) +
      (∫ s in t..(Real.exp (-1)), t / s) = memTruncPreValue k t := by
  rw [integral_mul_inv_pos (lt_of_lt_of_le (memTruncT0_pos k) ht.1) ht.2, Real.log_exp,
    memTruncPreValue_def]; simp only [not_lt.mpr ht.1, ↓reduceIte]
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · simp only [hlt, ↓reduceIte, memTruncC_def]; ring
  · simp only [lt_irrefl, ↓reduceIte, Real.log_exp]
    have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp 1 * Real.exp (-1) * memTruncPostPre k (Real.exp (-1)) +
          Real.exp (-1) * (-1 - -1) = memTruncPostPre k (Real.exp (-1)) := by rw [hexp]; ring

@[simp]
theorem memTruncPreValue_at_memTruncT0 (k : ℕ) :
    memTruncPreValue k (memTruncT0 k) = memTruncT0 k := by
  rw [memTruncPreValue_def]; simp only [lt_irrefl, ↓reduceIte, memTruncT0_lt_exp_neg_one k]
  rw [memTruncT0_def, Real.log_exp]; ring

@[simp]
theorem memTruncPreValue_zero (k : ℕ) : memTruncPreValue k 0 = memTruncT0 k := by
  rw [memTruncPreValue_def]; simp [memTruncT0_pos k]

/-- Closed-form evaluation of `memTruncPostPre 1 (e^{-1})` matching `ex3C3`, `ex3C4`, `ex3C5`. -/
theorem memTruncPostPre_one_exp_neg_one :
    memTruncPostPre 1 (Real.exp (-1)) =
      ex3C3 - ex3C4 * (Real.exp (-1)) ^ 2 + ex3C5 * Real.exp (-1) := by
  have ht1_pos : 0 < asympThreshold 1 := asympThreshold_pos le_rfl
  have ht1_le : asympThreshold 1 ≤ 1 := (asympThreshold_lt_one le_rfl).le
  have ht2_pos : 0 < asympThreshold 2 := asympThreshold_pos (by decide)
  have ht2_lt_t1 : asympThreshold 2 < asympThreshold 1 := asympThreshold_succ_lt le_rfl
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_lt_t2 : Real.exp (-1) < asympThreshold 2 := exp_neg_one_lt_asympThreshold (by decide)
  have hv_t2_t1 : ∀ s ∈ Icc (asympThreshold 2) (asympThreshold 1),
      memTruncValue 1 0 s = s ^ 2 * Real.log s - s * Real.log s + ex3C1 * s ^ 2 := fun s hs ↦ by
    have hs0 : 0 < s := lt_of_lt_of_le ht2_pos hs.1
    rcases lt_or_eq_of_le hs.2 with hlt | rfl
    · rw [memTruncValue_eq_integral zero_lt_one hlt]; simp only [Nat.cast_zero, zero_mul, zero_add]
      have hc1 : (∫ u in s..(asympThreshold 1), memTruncValue 1 1 u * (2 * s ^ 2) / (u ^ 3 * 1)) =
          ∫ u in s..(asympThreshold 1), 2 * s ^ 2 * asympApproxW u 1 / u ^ 3 := by
        apply integral_congr; rw [uIcc_of_le hlt.le]; intro u hu; dsimp only
        rw [memTruncValue_of_asympThreshold_le le_rfl (le_trans hs.1 hu.1)]; ring
      have hc2 : (∫ u in (asympThreshold 1)..1, s ^ 2 / (u ^ 2 * 1)) =
          ∫ u in (asympThreshold 1)..1, s ^ 2 / u ^ 2 := by congr 1; ext u; ring
      rw [hc1, hc2, ex3_v1_zero_t2_to_t1 hs0 hlt.le]
    · rw [memTruncValue_of_asympThreshold_le (Nat.zero_le 1) le_rfl, asympApproxW_eq]
      have hlog : Real.log (asympThreshold 1) = -asympThreshold 1 := by
        linarith [neg_log_asympThreshold_one]
      have ht1_ne : asympThreshold 1 ≠ 0 := ht1_pos.ne'
      rw [hlog, ex3C1_eq]; push_cast; field_simp [ht1_ne]; ring
  have hv_exp_t2 : ∀ s ∈ Icc (Real.exp (-1)) (asympThreshold 2),
      memTruncValue 1 0 s = ex3C3 + ex3C4 * s ^ 2 := fun s hs ↦ by
    have hs0 : 0 < s := lt_of_lt_of_le hexp_pos hs.1
    rw [memTruncValue_eq_integral zero_lt_one (lt_of_le_of_lt hs.2 ht2_lt_t1)]
    have hker := continuousOn_memTruncKernel _ (continuousOn_memTruncValue 1 1) 0 s
    rw [← integral_add_adjacent_intervals (intble_of_contOn_Ioi hker hs0 ht2_pos)
      (intble_of_contOn_Ioi hker ht2_pos ht1_pos), add_assoc]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hc1 : (∫ u in s..(asympThreshold 2), memTruncValue 1 1 u * (2 * s ^ 2) / (u ^ 3 * 1)) =
        ∫ u in s..(asympThreshold 2), 2 * s ^ 2 * ex3C3 / u ^ 3 := by
      apply integral_congr; rw [uIcc_of_le hs.2]; intro u hu; dsimp only
      rcases lt_or_eq_of_le hu.2 with hlt2 | rfl
      · rw [memTruncValue_eq_memTruncBoundaryVal 1 hlt2, ← ex3C3_eq_memTruncBoundaryVal]; ring
      · rw [memTruncValue_of_asympThreshold_le le_rfl le_rfl, asympApproxW_at_asympThreshold_succ,
          ← ex3C3_eq_memTruncBoundaryVal]; ring
    have hf1 : (∫ u in (asympThreshold 2)..(asympThreshold 1),
        memTruncValue 1 1 u * (2 * s ^ 2) / (u ^ 3 * 1)) = (s ^ 2 / (asympThreshold 2) ^ 2) *
        ∫ u in (asympThreshold 2)..(asympThreshold 1),
          2 * (asympThreshold 2) ^ 2 * asympApproxW u 1 / u ^ 3 := by
      rw [← intervalIntegral.integral_const_mul]; apply integral_congr
      rw [uIcc_of_le ht2_lt_t1.le]; intro u hu; dsimp only
      rw [memTruncValue_of_asympThreshold_le le_rfl hu.1]
      have ht2_ne : asympThreshold 2 ≠ 0 := ht2_pos.ne'; field_simp [ht2_ne]
    have hf2 : (∫ u in (asympThreshold 1)..1, s ^ 2 / (u ^ 2 * 1)) =
        (s ^ 2 / (asympThreshold 2) ^ 2) *
          ∫ u in (asympThreshold 1)..1, (asympThreshold 2) ^ 2 / u ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext u
      have ht2_ne : asympThreshold 2 ≠ 0 := ht2_pos.ne'; field_simp [ht2_ne]
    rw [hc1, hf1, hf2, ← mul_add, ex3_v1_zero_t2_to_t1 ht2_pos ht2_lt_t1.le,
      div_mul_eq_mul_div, ex3_v1_zero_exp_to_t2 hs0 hs.2]
  have hp_t1 : memTruncPostPre 1 (asympThreshold 1) =
      asympThreshold 1 * (asympThreshold 1 - 1 - Real.log (asympThreshold 1)) := by
    rw [memTruncPostPre_def, ← ex3_v1_neg1_ge_t1 ht1_pos ht1_le]
    apply integral_congr; rw [uIcc_of_le ht1_le]; intro s hs; dsimp only
    rw [memTruncValue_of_asympThreshold_le (Nat.zero_le 1) hs.1]
  have hp_t2 : memTruncPostPre 1 (asympThreshold 2) =
      asympThreshold 2 * (Real.log (asympThreshold 2)) ^ 2 / 2 -
        (asympThreshold 2) ^ 2 * Real.log (asympThreshold 2) +
        (1 - ex3C1) * (asympThreshold 2) ^ 2 + ex3C2 * asympThreshold 2 := by
    rw [memTruncPostPre_eq_split 1 ht2_pos ht1_pos, hp_t1,
      ← ex3_v1_neg1_t2_to_t1 ht2_pos ht2_lt_t1.le]; congr 1
    apply integral_congr; rw [uIcc_of_le ht2_lt_t1.le]; intro s hs; dsimp only; rw [hv_t2_t1 s hs]
  rw [memTruncPostPre_eq_split 1 hexp_pos ht2_pos, hp_t2,
    ← ex3_v1_neg1_exp_to_t2 hexp_pos hexp_lt_t2.le]; congr 1
  apply integral_congr; rw [uIcc_of_le hexp_lt_t2.le]; intro s hs; dsimp only; rw [hv_exp_t2 s hs]

/-- At `k = 1`, the general integration constant `memTruncC 1` equals `ex3C6`. -/
theorem memTruncC_one_eq_ex3C6 : memTruncC 1 = ex3C6 := by
  rw [memTruncC_def, memTruncPostPre_one_exp_neg_one, ex3C6_eq]
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp 1 * (ex3C3 - ex3C4 * (Real.exp (-1)) ^ 2 + ex3C5 * Real.exp (-1)) - 1 =
        (Real.exp 1 * Real.exp (-1)) * ex3C5 - 1 -
          (Real.exp 1 * Real.exp (-1)) * (ex3C4 * Real.exp (-1)) + Real.exp 1 * ex3C3 := by ring
    _ = ex3C5 - 1 - ex3C4 * Real.exp (-1) + Real.exp 1 * ex3C3 := by rw [hexp]; ring

/-- At `k = 1`, the general initial threshold `memTruncT0 1` equals `ex3T0`. -/
theorem memTruncT0_one_eq_ex3T0 : memTruncT0 1 = ex3T0 := by
  rw [memTruncT0_def, memTruncC_one_eq_ex3C6, ex3T0_eq]; congr 1; ring

/-- At `k = 1` and `t = 0`, `memTruncPreValue 1 0` equals `ex3T0`. -/
theorem memTruncPreValue_one_zero : memTruncPreValue 1 0 = ex3T0 := by
  rw [memTruncPreValue_zero, memTruncT0_one_eq_ex3T0]

/-! ### Part 4: Coincidence on `[t_{k+1}, 1]` and strict memory-hierarchy monotonicity -/

private theorem asympThreshold_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    asympThreshold n ≤ asympThreshold m := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · exact le_trans (asympThreshold_succ_lt (by omega)).le (ih (by omega))

/-- For `m ≤ k` and `t ≥ asympThreshold (k + 1)`, `memTruncValue k m t = memTruncValue (k + 1) m t`.
-/
theorem memTruncValue_eq_succ_of_ge {k m : ℕ} (hmk : m ≤ k) {t : ℝ}
    (ht : asympThreshold (k + 1) ≤ t) : memTruncValue k m t = memTruncValue (k + 1) m t := by
  suffices ∀ d m, m ≤ k → k - m ≤ d → ∀ {t : ℝ}, asympThreshold (k + 1) ≤ t →
      memTruncValue k m t = memTruncValue (k + 1) m t from this (k - m) m hmk le_rfl ht
  intro d; induction d with
  | zero =>
    intro m hm hd t ht; obtain rfl : m = k := by omega
    rw [memTruncValue_of_asympThreshold_le le_rfl ht,
      memTruncValue_of_asympThreshold_le (Nat.le_succ m) ht]
  | succ d ih =>
    intro m hm hd t ht; rcases eq_or_lt_of_le hm with rfl | hlt
    · exact ih m le_rfl (by omega) ht
    · by_cases htm : asympThreshold (m + 1) ≤ t
      · rw [memTruncValue_of_asympThreshold_le hm htm,
          memTruncValue_of_asympThreshold_le (le_trans hm (Nat.le_succ k)) htm]
      · push Not at htm; rw [memTruncValue_eq_integral hlt htm,
          memTruncValue_eq_integral (lt_trans hlt (Nat.lt_succ_self k)) htm]; congr 1
        apply integral_congr; rw [uIcc_of_le htm.le]; intro s hs; dsimp only
        rw [ih (m + 1) (by omega) (by omega) (le_trans ht hs.1)]

/-- Refutation of strict inequality `memTruncValue k m t < memTruncValue (k + 1) m t` on
`[asympThreshold (k + 1), 1]` for `m ≤ k`. -/
theorem not_memTruncValue_lt_succ_of_ge {k m : ℕ} (hmk : m ≤ k) {t : ℝ}
    (ht : asympThreshold (k + 1) ≤ t) : ¬(memTruncValue k m t < memTruncValue (k + 1) m t) := by
  rw [memTruncValue_eq_succ_of_ge hmk ht]; exact lt_irrefl _

/-- On `[asympThreshold (k + 1), 1]`, `memTruncPostPre k t = memTruncPostPre (k + 1) t`. -/
theorem memTruncPostPre_eq_succ_of_ge (k : ℕ) {t : ℝ}
    (ht_lo : asympThreshold (k + 1) ≤ t) (ht_hi : t ≤ 1) :
    memTruncPostPre k t = memTruncPostPre (k + 1) t := by
  rw [memTruncPostPre_def, memTruncPostPre_def]
  apply integral_congr; rw [uIcc_of_le ht_hi]; intro s hs; dsimp only
  rw [memTruncValue_eq_succ_of_ge (Nat.zero_le k) (le_trans ht_lo hs.1)]

private theorem asympY_lt_asympZ {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : asympY t < asympZ t := by
  rw [asympY_apply, asympZ_apply]
  have hexp := Real.add_one_lt_exp (Real.log_neg ht0 ht1).ne
  rw [Real.exp_log ht0] at hexp; nlinarith

private theorem strictAntiOn_asympApproxW_succ (k : ℕ) :
    StrictAntiOn (fun s ↦ asympApproxW s (k + 1)) (Ici (asympThreshold (k + 2))) := by
  have ht2_pos : 0 < asympThreshold (k + 2) := asympThreshold_pos (by omega)
  rw [show (fun s ↦ asympApproxW s (k + 1)) =
      fun s ↦ s * (-((k : ℝ) + 1) * Real.log s + 1 - s) / ((k : ℝ) + 2) by
    ext s; rw [asympApproxW_eq]; push_cast; ring]
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro s hs; have hs0 : s ≠ 0 := (lt_of_lt_of_le ht2_pos hs).ne'
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  · intro s hs; rw [interior_Ici] at hs; have hs_gt : asympThreshold (k + 2) < s := hs
    have hs_ne : s ≠ 0 := (lt_trans ht2_pos hs_gt).ne'
    have hderiv : HasDerivAt
        (fun x : ℝ ↦ x * (-((k : ℝ) + 1) * Real.log x + 1 - x) / ((k : ℝ) + 2))
        ((-((k : ℝ) + 1) * Real.log s - (k : ℝ) - 2 * s) / ((k : ℝ) + 2)) s := by
      have hsl := (hasDerivAt_id' s).mul (Real.hasDerivAt_log hs_ne)
      have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      convert (((hsl.const_mul (-((k : ℝ) + 1))).add (hasDerivAt_id' s)).sub hp2).div_const
        ((k : ℝ) + 2) using 1
      · ext x; dsimp; ring
      · field_simp [hs_ne]; ring
    rw [hderiv.deriv]
    have hlog_ge := Real.log_le_log ht2_pos hs_gt.le
    have ht2_eq := neg_log_asympThreshold (m := k + 2) (by omega); push_cast at ht2_eq
    have hexp_gt : (1 : ℝ) / 3 < asympThreshold (k + 2) :=
      lt_trans (by linarith [Real.exp_neg_one_gt_d9]) (exp_neg_one_lt_asympThreshold (by omega))
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1 : -((k : ℝ) + 1) * Real.log s ≤ -((k : ℝ) + 1) * Real.log (asympThreshold (k + 2)) := by
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
    have h2 : ((k : ℝ) + 2) * (-((k : ℝ) + 1) * Real.log (asympThreshold (k + 2)) - (k : ℝ) -
        2 * asympThreshold (k + 2)) = 1 - ((k : ℝ) + 3) * asympThreshold (k + 2) := by
      have hk2_ne : (k : ℝ) + 2 ≠ 0 := hk2_pos.ne'
      have h3 : -Real.log (asympThreshold (k + 2)) * ((k : ℝ) + 2) =
          (k : ℝ) + 1 + asympThreshold (k + 2) := by field_simp [hk2_ne] at ht2_eq; linarith
      nlinarith
    exact div_neg_of_neg_of_pos
      (by nlinarith [hs_gt, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]) hk2_pos

private theorem memTruncBoundaryVal_lt_memTruncValue_succ_self (k : ℕ) {s : ℝ}
    (hs : s ≤ asympThreshold (k + 1)) :
    memTruncBoundaryVal k < memTruncValue (k + 1) (k + 1) s := by
  have hbase : memTruncBoundaryVal k < asympApproxW (asympThreshold (k + 1)) (k + 1) := by
    rw [← asympApproxW_at_asympThreshold_succ k, asympApproxW_def, asympApproxW_def]; push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [asympY_lt_asympZ (asympThreshold_pos (m := k + 1) (by omega))
      (asympThreshold_lt_one (m := k + 1) (by omega))]
  rw [memTruncValue_of_le le_rfl]; split_ifs with hlt
  · rw [← asympApproxW_at_asympThreshold_succ (k + 1)]
    have h21 : asympThreshold (k + 2) < asympThreshold (k + 1) := asympThreshold_succ_lt (by omega)
    exact lt_trans hbase (strictAntiOn_asympApproxW_succ k le_rfl h21.le h21)
  · push Not at hlt; rcases eq_or_lt_of_le hs with rfl | hs_lt
    · exact hbase
    · exact lt_trans hbase (strictAntiOn_asympApproxW_succ k hlt (le_trans hlt hs_lt.le) hs_lt)

/-- Strict increase `memTruncBoundaryVal k < memTruncBoundaryVal (k + 1)` for every `k : ℕ`. -/
theorem memTruncBoundaryVal_lt_succ (k : ℕ) :
    memTruncBoundaryVal k < memTruncBoundaryVal (k + 1) := by
  have h := memTruncBoundaryVal_lt_memTruncValue_succ_self k (s := 0)
    (asympThreshold_pos (m := k + 1) (by omega)).le
  rwa [memTruncValue_eq_memTruncBoundaryVal (k + 1) (asympThreshold_pos (by omega))] at h

/-- The memory-truncation boundary constants `memTruncBoundaryVal k` are strictly increasing. -/
theorem memTruncBoundaryVal_strictMono : StrictMono memTruncBoundaryVal :=
  strictMono_nat_of_lt_succ memTruncBoundaryVal_lt_succ

/-- For `m ≤ k` and `0 < t < asympThreshold (k + 1)`,
`memTruncValue k m t < memTruncValue (k + 1) m t`. -/
theorem memTruncValue_lt_succ_of_lt {k m : ℕ} (hmk : m ≤ k) {t : ℝ}
    (ht0 : 0 < t) (ht : t < asympThreshold (k + 1)) :
    memTruncValue k m t < memTruncValue (k + 1) m t := by
  suffices ∀ d m, m ≤ k → k - m ≤ d →
      (∀ {t : ℝ}, 0 < t → t < asympThreshold (k + 1) →
        memTruncValue k m t < memTruncValue (k + 1) m t) ∧
      (∀ {t : ℝ}, 0 < t → memTruncValue k m t ≤ memTruncValue (k + 1) m t) from
    (this (k - m) m hmk le_rfl).1 ht0 ht
  intro d; induction d with
  | zero =>
    intro m hm hd; obtain rfl : m = k := by omega
    have hstrict : ∀ {t : ℝ}, 0 < t → t < asympThreshold (m + 1) →
        memTruncValue m m t < memTruncValue (m + 1) m t := fun {t} ht0 ht ↦ by
      set a := asympThreshold (m + 1)
      have ha0 : 0 < a := asympThreshold_pos (Nat.le_add_left 1 m)
      have ha_lt : a < 1 := asympThreshold_lt_one (Nat.le_add_left 1 m)
      rw [memTruncValue_eq_memTruncBoundaryVal m ht,
        memTruncValue_eq_integral (Nat.lt_succ_self m) ht]
      change memTruncBoundaryVal m < memTruncStepOp m (memTruncValue (m + 1) (m + 1)) t
      have hlt_op := memTruncStepOp_lt m continuousOn_const
        (continuousOn_memTruncValue (m + 1) (m + 1)) ht0 ht
        (fun s hs ↦ (memTruncBoundaryVal_lt_memTruncValue_succ_self m hs.2).le)
        (memTruncBoundaryVal_lt_memTruncValue_succ_self m ht.le)
      rw [memTruncStepOp_const m (memTruncBoundaryVal m) ht0 ht.le] at hlt_op
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      have hdiff : (((m : ℝ) * asympZ a + asympY a) / ((m : ℝ) + 1)) *
          (1 - ((m : ℝ) * (t / a) + (t / a) ^ 2) / ((m : ℝ) + 1)) +
          ((m : ℝ) * (t / a) * asympZ a + (t / a) ^ 2 * asympY a) / ((m : ℝ) + 1) -
          ((m : ℝ) * asympZ a + asympY a) / ((m : ℝ) + 1) =
          (m : ℝ) * (t / a) * (1 - t / a) * (asympZ a - asympY a) / ((m : ℝ) + 1) ^ 2 := by
        field_simp [hm1_ne]; ring
      have hu0 : 0 < t / a := div_pos ht0 ha0
      have hu1 : 0 < 1 - t / a := sub_pos.mpr ((div_lt_one ha0).mpr ht)
      have hzy : 0 < asympZ a - asympY a := sub_pos.mpr (asympY_lt_asympZ ha0 ha_lt)
      have hnn : 0 ≤ (m : ℝ) * (t / a) * (1 - t / a) * (asympZ a - asympY a) /
          ((m : ℝ) + 1) ^ 2 := by positivity
      rw [← asympApproxW_at_asympThreshold_succ m, asympApproxW_def] at hlt_op ⊢; linarith
    refine ⟨hstrict, fun {t} ht0 ↦ ?_⟩
    by_cases ht : t < asympThreshold (m + 1)
    · exact (hstrict ht0 ht).le
    · rw [memTruncValue_eq_succ_of_ge le_rfl (not_lt.mp ht)]
  | succ d ih =>
    intro m hm hd; rcases eq_or_lt_of_le hm with rfl | hmk_lt
    · exact ih m le_rfl (by omega)
    · obtain ⟨ih_lt, ih_le⟩ := ih (m + 1) (by omega) (by omega)
      have hstrict : ∀ {t : ℝ}, 0 < t → t < asympThreshold (k + 1) →
          memTruncValue k m t < memTruncValue (k + 1) m t := fun {t} ht0 ht ↦ by
        have hta : t < asympThreshold (m + 1) :=
          lt_of_lt_of_le ht (asympThreshold_anti (by omega) (by omega))
        rw [memTruncValue_eq_integral hmk_lt hta,
          memTruncValue_eq_integral (lt_trans hmk_lt (Nat.lt_succ_self k)) hta]
        exact memTruncStepOp_lt m (continuousOn_memTruncValue k (m + 1))
          (continuousOn_memTruncValue (k + 1) (m + 1)) ht0 hta
          (fun s hs ↦ ih_le (lt_trans ht0 hs.1)) (ih_lt ht0 ht)
      refine ⟨hstrict, fun {t} ht0 ↦ ?_⟩
      by_cases ht : t < asympThreshold (k + 1)
      · exact (hstrict ht0 ht).le
      · rw [memTruncValue_eq_succ_of_ge hm (not_lt.mp ht)]

/-- Non-strict monotonicity `memTruncValue k m t ≤ memTruncValue (k + 1) m t` for `m ≤ k` and
`t > 0`. -/
theorem memTruncValue_le_succ {k m : ℕ} (hmk : m ≤ k) {t : ℝ} (ht0 : 0 < t) :
    memTruncValue k m t ≤ memTruncValue (k + 1) m t := by
  by_cases ht : t < asympThreshold (k + 1)
  · exact (memTruncValue_lt_succ_of_lt hmk ht0 ht).le
  · rw [memTruncValue_eq_succ_of_ge hmk (not_lt.mp ht)]

/-- For `0 < t < asympThreshold (k + 1)`, `memTruncPostPre k t < memTruncPostPre (k + 1) t`. -/
theorem memTruncPostPre_lt_succ_of_lt (k : ℕ) {t : ℝ} (ht0 : 0 < t)
    (ht : t < asympThreshold (k + 1)) : memTruncPostPre k t < memTruncPostPre (k + 1) t := by
  rw [memTruncPostPre_def, memTruncPostPre_def]
  have ht1 : t < 1 := lt_trans ht (asympThreshold_lt_one (Nat.le_add_left 1 k))
  have hsub : Icc t 1 ⊆ Ioi 0 := fun _ hx ↦ lt_of_lt_of_le ht0 hx.1
  have hcont : ∀ j : ℕ, ContinuousOn (fun s ↦ t * memTruncValue j 0 s / s ^ 2) (Icc t 1) :=
    fun j s hs ↦ ((continuousOn_const.mul (continuousOn_memTruncValue j 0)).mono hsub s hs).div
      ((continuous_pow 2).continuousWithinAt) (pow_ne_zero 2 (hsub hs).ne')
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht1 (hcont k) (hcont (k + 1))
    (fun s hs ↦ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (memTruncValue_le_succ (Nat.zero_le k) (lt_trans ht0 hs.1)) ht0.le)
      (sq_nonneg s))
    ⟨t, ⟨le_rfl, ht1.le⟩, div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (memTruncValue_lt_succ_of_lt (Nat.zero_le k) ht0 ht) ht0)
      (sq_pos_of_pos ht0)⟩

/-- Strict increase `memTruncC k < memTruncC (k + 1)` of the pre-threshold constants. -/
theorem memTruncC_lt_succ (k : ℕ) : memTruncC k < memTruncC (k + 1) := by
  rw [memTruncC_def, memTruncC_def]
  linarith [mul_lt_mul_of_pos_left (memTruncPostPre_lt_succ_of_lt k (Real.exp_pos (-1))
    (exp_neg_one_lt_asympThreshold (Nat.le_add_left 1 k))) (Real.exp_pos 1)]

/-- Strict increase `memTruncT0 k < memTruncT0 (k + 1)` of the memory-`k` initial thresholds. -/
theorem memTruncT0_lt_succ (k : ℕ) : memTruncT0 k < memTruncT0 (k + 1) :=
  (pre_threshold_gap_propagation (memTruncC_lt_succ k) (memTruncC_neg (k + 1))).1

/-- Concrete memory-step gap inequality:
`memTruncT0 (k + 1) - memTruncT0 k ≤ memTruncPostPre (k + 1) (e^{-1}) - memTruncPostPre k (e^{-1})`.
-/
theorem memTruncT0_succ_sub_le (k : ℕ) :
    memTruncT0 (k + 1) - memTruncT0 k ≤
      memTruncPostPre (k + 1) (Real.exp (-1)) - memTruncPostPre k (Real.exp (-1)) := by
  have h := (pre_threshold_gap_propagation (memTruncC_lt_succ k) (memTruncC_neg (k + 1))).2.2.2
  simp only [← memTruncT0_def] at h
  have hexp : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have heval : ∀ j : ℕ, -Real.exp (-1) * Real.log (Real.exp (-1)) + memTruncC j * Real.exp (-1) =
      memTruncPostPre j (Real.exp (-1)) := fun j ↦ by
    rw [Real.log_exp, memTruncC_def]
    calc -Real.exp (-1) * (-1) + (Real.exp 1 * memTruncPostPre j (Real.exp (-1)) - 1) *
          Real.exp (-1) = (Real.exp (-1) * Real.exp 1) * memTruncPostPre j (Real.exp (-1)) := by
            ring
      _ = memTruncPostPre j (Real.exp (-1)) := by rw [hexp, one_mul]
  rwa [heval (k + 1), heval k] at h

/-! ### Part 5: Certified numerical enclosures and Poisson truncation bounds -/

private theorem lt_asympThreshold_of_lt_exp {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x < Real.exp ((1 - (m : ℝ) - x) / (m : ℝ))) : x < asympThreshold m := by
  by_contra! hle; have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith :
    1 - (m : ℝ) - x ≤ 1 - (m : ℝ) - asympThreshold m) hm_pos.le)
  rw [← asympThreshold_eq_exp hm] at this; linarith

private theorem asympThreshold_lt_of_exp_lt {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : Real.exp ((1 - (m : ℝ) - y) / (m : ℝ)) < y) : asympThreshold m < y := by
  by_contra! hle; have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith :
    1 - (m : ℝ) - asympThreshold m ≤ 1 - (m : ℝ) - y) hm_pos.le)
  rw [← asympThreshold_eq_exp hm] at this; linarith

private theorem exp_gt_of_taylor {x lo : ℝ} (hx : |x| ≤ 1) (n : ℕ) (hn : 0 < n)
    (h : lo < (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) -
      |x| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ)))) : lo < Real.exp x :=
  lt_of_lt_of_le h (by linarith [(abs_sub_le_iff.mp (Real.exp_bound hx hn)).2])

private theorem exp_lt_of_taylor {x hi : ℝ} (hx : |x| ≤ 1) (n : ℕ) (hn : 0 < n)
    (h : (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) +
      |x| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) < hi) : Real.exp x < hi :=
  lt_of_le_of_lt (by linarith [(abs_sub_le_iff.mp (Real.exp_bound hx hn)).1]) h

private theorem asympThreshold_one_tight :
    (567143 : ℝ) / 1000000 < asympThreshold 1 ∧ asympThreshold 1 < (567144 : ℝ) / 1000000 := by
  refine ⟨lt_asympThreshold_of_lt_exp le_rfl ?_, asympThreshold_lt_of_exp_lt le_rfl ?_⟩
  · refine exp_gt_of_taylor (by norm_num) 9 (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_lt_of_taylor (by norm_num) 9 (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem asympThreshold_two_tight :
    (477670 : ℝ) / 1000000 < asympThreshold 2 ∧ asympThreshold 2 < (477671 : ℝ) / 1000000 := by
  refine ⟨lt_asympThreshold_of_lt_exp (by decide) ?_, asympThreshold_lt_of_exp_lt (by decide) ?_⟩
  · refine exp_gt_of_taylor (by norm_num) 9 (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_lt_of_taylor (by norm_num) 9 (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Four-decimal certified enclosure `0.5671 < asympThreshold 1 < 0.5672`. -/
theorem asympThreshold_one_bounds :
    (0.5671 : ℝ) < asympThreshold 1 ∧ asympThreshold 1 < (0.5672 : ℝ) :=
  ⟨by linarith [asympThreshold_one_tight.1], by linarith [asympThreshold_one_tight.2]⟩

/-- Four-decimal certified enclosure `0.4776 < asympThreshold 2 < 0.4777`. -/
theorem asympThreshold_two_bounds :
    (0.4776 : ℝ) < asympThreshold 2 ∧ asympThreshold 2 < (0.4777 : ℝ) :=
  ⟨by linarith [asympThreshold_two_tight.1], by linarith [asympThreshold_two_tight.2]⟩

/-- Four-decimal certified enclosure `0.1995 < upperT0 < 0.1996`. -/
theorem upperT0_bounds : (0.1995 : ℝ) < upperT0 ∧ upperT0 < (0.1996 : ℝ) := by
  obtain ⟨ht1_lo, ht1_hi⟩ := asympThreshold_one_tight
  have hc3_lo : -(61171 : ℝ) / 100000 < upperC3 := by
    rw [upperC3_eq]; linarith [sq_lt_sq' (by linarith) ht1_lo,
      pow_lt_pow_left₀ ht1_lo (by norm_num) (by decide : 3 ≠ 0)]
  have hc3_hi : upperC3 < -(61169 : ℝ) / 100000 := by
    rw [upperC3_eq]; linarith [sq_lt_sq' (by linarith) ht1_hi,
      pow_lt_pow_left₀ ht1_hi (by linarith) (by decide : 3 ≠ 0)]
  rw [show upperT0 = Real.exp (-1) * Real.exp upperC3 by rw [upperT0_eq, ← Real.exp_add]; ring_nf]
  have he_lo : (542420 : ℝ) / 1000000 < Real.exp upperC3 := lt_trans
    (exp_gt_of_taylor (by norm_num) 8 (by decide)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])) (Real.exp_lt_exp.mpr hc3_lo)
  have he_hi : Real.exp upperC3 < (542440 : ℝ) / 1000000 := lt_trans (Real.exp_lt_exp.mpr hc3_hi)
    (exp_lt_of_taylor (by norm_num) 8 (by decide)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
  exact ⟨by nlinarith [Real.exp_neg_one_gt_d9, Real.exp_pos (-1), Real.exp_pos upperC3],
    by nlinarith [Real.exp_neg_one_lt_d9, Real.exp_pos (-1), Real.exp_pos upperC3]⟩

/-- Four-decimal certified enclosure `0.1990 < ex3T0 < 0.1991`. -/
theorem ex3T0_bounds : (0.1990 : ℝ) < ex3T0 ∧ ex3T0 < (0.1991 : ℝ) := by
  obtain ⟨ht1_lo, ht1_hi⟩ := asympThreshold_one_tight
  obtain ⟨ht2_lo, ht2_hi⟩ := asympThreshold_two_tight
  have ht1_inv : asympThreshold 1 * (1 / asympThreshold 1) = 1 := mul_one_div_cancel (by linarith)
  have ht1_ipos : 0 < 1 / asympThreshold 1 := one_div_pos.mpr (by linarith)
  have hc1_lo : (330363 : ℝ) / 1000000 < ex3C1 := by rw [ex3C1_eq]; nlinarith
  have hc1_hi : ex3C1 < (330368 : ℝ) / 1000000 := by rw [ex3C1_eq]; nlinarith
  have hc2_lo : -(727971 : ℝ) / 1000000 < ex3C2 := by rw [ex3C2_eq]; nlinarith
  have hc2_hi : ex3C2 < -(727968 : ℝ) / 1000000 := by rw [ex3C2_eq]; nlinarith
  have hc3_lo : (301209 : ℝ) / 1000000 < ex3C3 := by rw [ex3C3_eq]; nlinarith
  have hc3_hi : ex3C3 < (301212 : ℝ) / 1000000 := by rw [ex3C3_eq]; nlinarith
  have ht2_inv : 4 * asympThreshold 2 * (1 / (4 * asympThreshold 2)) = 1 :=
    mul_one_div_cancel (by linarith)
  have ht2_ipos : 0 < 1 / (4 * asympThreshold 2) := one_div_pos.mpr (by linarith)
  have hc4_lo : -(181847 : ℝ) / 1000000 < ex3C4 := by rw [ex3C4_eq]; nlinarith
  have hc4_hi : ex3C4 < -(181838 : ℝ) / 1000000 := by rw [ex3C4_eq]; nlinarith
  have hc5_lo : -(499700 : ℝ) / 1000000 < ex3C5 := by rw [ex3C5_eq]; nlinarith
  have hc5_hi : ex3C5 < -(499680 : ℝ) / 1000000 := by rw [ex3C5_eq]; nlinarith
  have hc6_lo : -(61404 : ℝ) / 100000 < ex3C6 := by
    rw [ex3C6_eq]; nlinarith [Real.exp_neg_one_gt_d9, Real.exp_one_gt_d9]
  have hc6_hi : ex3C6 < -(61400 : ℝ) / 100000 := by
    rw [ex3C6_eq]; nlinarith [Real.exp_neg_one_lt_d9, Real.exp_one_lt_d9]
  rw [show ex3T0 = Real.exp (-1) * Real.exp ex3C6 by rw [ex3T0_eq, Real.exp_add]]
  have he_lo : (541155 : ℝ) / 1000000 < Real.exp ex3C6 := lt_trans
    (exp_gt_of_taylor (by norm_num) 8 (by decide)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])) (Real.exp_lt_exp.mpr hc6_lo)
  have he_hi : Real.exp ex3C6 < (541190 : ℝ) / 1000000 := lt_trans (Real.exp_lt_exp.mpr hc6_hi)
    (exp_lt_of_taylor (by norm_num) 8 (by decide)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
  exact ⟨by nlinarith [Real.exp_neg_one_gt_d9, Real.exp_pos (-1), Real.exp_pos ex3C6],
    by nlinarith [Real.exp_neg_one_lt_d9, Real.exp_pos (-1), Real.exp_pos ex3C6]⟩

/-- The `k = 1` memory-truncated lower bound `ex3T0` is strictly below `upperT0`. -/
theorem ex3T0_lt_upperT0 : ex3T0 < upperT0 := by linarith [ex3T0_bounds.2, upperT0_bounds.1]

/-- Equivalence at `t = 0`: `memTruncPreValue 1 0 < upperUNeg1 0`. -/
theorem memTruncPreValue_one_zero_lt_upperUNeg1_zero : memTruncPreValue 1 0 < upperUNeg1 0 := by
  rw [memTruncPreValue_one_zero, upperUNeg1_zero]; exact ex3T0_lt_upperT0

private theorem poissonTailBound_factor (k : ℕ) :
    poissonTailBound k = Real.exp (-poissonParam k) * (Real.exp (poissonParam k) -
      ∑ i ∈ Finset.range (k + 2), (poissonParam k) ^ i / (Nat.factorial i : ℝ)) := by
  rw [poissonTailBound_eq, mul_sub]
  have hexp : Real.exp (-poissonParam k) * Real.exp (poissonParam k) = 1 := by
    rw [← Real.exp_add]; simp
  rw [hexp, Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro i _; ring

/-- For every `k : ℕ`, `poissonTailBound k` is strictly positive. -/
theorem poissonTailBound_pos (k : ℕ) : 0 < poissonTailBound k := by
  rw [poissonTailBound_factor]; have hlam : 0 < poissonParam k := poissonParam_pos k
  have hsum := Real.sum_le_exp_of_nonneg hlam.le (k + 3); rw [Finset.sum_range_succ] at hsum
  have hterm : 0 < (poissonParam k) ^ (k + 2) / ((k + 2).factorial : ℝ) := by positivity
  exact mul_pos (Real.exp_pos _) (by linarith)

/-- For every `k : ℕ`, `memTruncErrorBound k` is strictly positive. -/
theorem memTruncErrorBound_pos (k : ℕ) : 0 < memTruncErrorBound k := by
  rw [memTruncErrorBound_eq]
  have ht : 0 < asympThreshold (k + 1) := asympThreshold_pos (Nat.le_add_left 1 k)
  exact mul_pos (by positivity) (poissonTailBound_pos k)

/-- Certified accuracy bound for `k = 3`: `memTruncErrorBound 3 < 2 * 10 ^ (-6 : ℤ)`. -/
theorem memTruncErrorBound_three_lt : memTruncErrorBound 3 < 2 * (10 : ℝ) ^ (-6 : ℤ) := by
  have ht4_lo : (424 : ℝ) / 1000 < asympThreshold 4 :=
    lt_asympThreshold_of_lt_exp (by decide) <| exp_gt_of_taylor (by norm_num) 7 (by decide)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have ht4_hi : asympThreshold 4 < (425 : ℝ) / 1000 :=
    asympThreshold_lt_of_exp_lt (by decide) <| exp_lt_of_taylor (by norm_num) 7 (by decide)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hlam_pos : 0 < poissonParam 3 := poissonParam_pos 3
  have hlam_hi : poissonParam 3 < (288 : ℝ) / 1000 := by
    have hp := poissonParam_eq 3; norm_num at hp; linarith
  have htail_lt : poissonTailBound 3 < ((288 : ℝ) / 1000) ^ 5 / 100 := by
    rw [poissonTailBound_factor]
    have hexp_le : Real.exp (-poissonParam 3) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have habs : |poissonParam 3| ≤ 1 := by rw [abs_of_pos hlam_pos]; linarith
    have hb := (abs_sub_le_iff.mp (Real.exp_bound habs (n := 5) (by decide))).1
    rw [abs_of_pos hlam_pos] at hb; norm_num [Nat.factorial] at hb
    have hpow := pow_lt_pow_left₀ hlam_hi hlam_pos.le (by decide : 5 ≠ 0)
    have hpos_rem : 0 < Real.exp (poissonParam 3) -
        ∑ i ∈ Finset.range 5, (poissonParam 3) ^ i / (Nat.factorial i : ℝ) :=
      pos_of_mul_pos_right (poissonTailBound_factor 3 ▸ poissonTailBound_pos 3) (Real.exp_pos _).le
    nlinarith
  rw [memTruncErrorBound_eq]
  have hcoef_pos : 0 < ((3 : ℝ) * asympThreshold 4 + (asympThreshold 4) ^ 2) /
      ((3 : ℝ) + 1) ^ 2 := by have := asympThreshold_pos (m := 4) (by decide); positivity
  have hcoef_lt : ((3 : ℝ) * asympThreshold 4 + (asympThreshold 4) ^ 2) / ((3 : ℝ) + 1) ^ 2 <
      (3 * ((425 : ℝ) / 1000) + ((425 : ℝ) / 1000) ^ 2) / 16 := by
    have hsq := sq_lt_sq' (by linarith) ht4_hi; norm_num; linarith
  exact lt_trans (mul_lt_mul'' hcoef_lt htail_lt hcoef_pos.le (poissonTailBound_pos 3).le)
    (by norm_num)

private theorem asympThreshold_four_tight :
    (42477 : ℝ) / 100000 < asympThreshold 4 ∧ asympThreshold 4 < (42478 : ℝ) / 100000 := by
  refine ⟨lt_asympThreshold_of_lt_exp (by decide) ?_, asympThreshold_lt_of_exp_lt (by decide) ?_⟩
  · refine exp_gt_of_taylor (by norm_num) 9 (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_lt_of_taylor (by norm_num) 9 (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem poissonTailBound_three_bounds :
    (12913 : ℝ) / 10 ^ 9 < poissonTailBound 3 ∧ poissonTailBound 3 < (12917 : ℝ) / 10 ^ 9 := by
  obtain ⟨ht4_lo, ht4_hi⟩ := asympThreshold_four_tight
  set lam := poissonParam 3
  have hlam_pos : 0 < lam := poissonParam_pos 3
  have hp3 := poissonParam_eq 3
  norm_num at hp3
  have hlam_lo : (28761 : ℝ) / 100000 < lam := by linarith only [hp3, ht4_hi]
  have hlam_hi : lam < (287615 : ℝ) / 1000000 := by linarith only [hp3, ht4_lo]
  have hexp_lo : (75004 : ℝ) / 100000 < Real.exp (-lam) := by
    refine lt_trans (exp_gt_of_taylor (x := -(287615 : ℝ) / 1000000) (by norm_num) 7 (by decide) ?_)
      (Real.exp_lt_exp.mpr (by linarith only [hlam_hi]))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_hi : Real.exp (-lam) < (75006 : ℝ) / 100000 := by
    refine lt_trans (Real.exp_lt_exp.mpr (by linarith only [hlam_lo]))
      (exp_lt_of_taylor (x := -(28761 : ℝ) / 100000) (by norm_num) 7 (by decide) ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have habs : |lam| ≤ 1 := by rw [abs_of_pos hlam_pos]; linarith only [hlam_hi]
  have hb := abs_sub_le_iff.mp (Real.exp_bound habs (n := 8) (by decide))
  rw [abs_of_pos hlam_pos] at hb
  norm_num [Nat.factorial] at hb
  have hsplit : (∑ m ∈ Finset.range 8, lam ^ m / (m.factorial : ℝ)) =
      (∑ i ∈ Finset.range 5, lam ^ i / (i.factorial : ℝ)) +
        lam ^ 5 / 120 + lam ^ 6 / 720 + lam ^ 7 / 5040 := by
    rw [Finset.sum_range_succ _ 7, Finset.sum_range_succ _ 6, Finset.sum_range_succ _ 5]
    norm_num [Nat.factorial]
  set rem := Real.exp lam - ∑ i ∈ Finset.range 5, lam ^ i / (Nat.factorial i : ℝ)
  have hlo_p5 : ((28761 : ℝ) / 100000) ^ 5 ≤ lam ^ 5 :=
    pow_le_pow_left₀ (by norm_num) hlam_lo.le 5
  have hlo_p6 : ((28761 : ℝ) / 100000) ^ 6 ≤ lam ^ 6 :=
    pow_le_pow_left₀ (by norm_num) hlam_lo.le 6
  have hlo_p7 : ((28761 : ℝ) / 100000) ^ 7 ≤ lam ^ 7 :=
    pow_le_pow_left₀ (by norm_num) hlam_lo.le 7
  have hhi_p5 : lam ^ 5 ≤ ((287615 : ℝ) / 1000000) ^ 5 :=
    pow_le_pow_left₀ hlam_pos.le hlam_hi.le 5
  have hhi_p6 : lam ^ 6 ≤ ((287615 : ℝ) / 1000000) ^ 6 :=
    pow_le_pow_left₀ hlam_pos.le hlam_hi.le 6
  have hhi_p7 : lam ^ 7 ≤ ((287615 : ℝ) / 1000000) ^ 7 :=
    pow_le_pow_left₀ hlam_pos.le hlam_hi.le 7
  have hhi_p8 : lam ^ 8 ≤ ((287615 : ℝ) / 1000000) ^ 8 :=
    pow_le_pow_left₀ hlam_pos.le hlam_hi.le 8
  have hrem_lo : (172169 : ℝ) / 10 ^ 10 < rem := by
    have hnum : (172169 : ℝ) / 10 ^ 10 < ((28761 : ℝ) / 100000) ^ 5 / 120 +
        ((28761 : ℝ) / 100000) ^ 6 / 720 + ((28761 : ℝ) / 100000) ^ 7 / 5040 -
        ((287615 : ℝ) / 1000000) ^ 8 / 35840 := by norm_num
    linarith only [hb.2, hsplit, hlo_p5, hlo_p6, hlo_p7, hhi_p8, hnum]
  have hrem_hi : rem < (172211 : ℝ) / 10 ^ 10 := by
    have hnum : ((287615 : ℝ) / 1000000) ^ 5 / 120 + ((287615 : ℝ) / 1000000) ^ 6 / 720 +
        ((287615 : ℝ) / 1000000) ^ 7 / 5040 +
        ((287615 : ℝ) / 1000000) ^ 8 / 35840 < (172211 : ℝ) / 10 ^ 10 := by norm_num
    linarith only [hb.1, hsplit, hhi_p5, hhi_p6, hhi_p7, hhi_p8, hnum]
  rw [poissonTailBound_factor 3]
  refine ⟨lt_trans (by norm_num) (mul_lt_mul'' hexp_lo hrem_lo (by norm_num) (by norm_num)), ?_⟩
  exact lt_trans (mul_lt_mul'' hexp_hi hrem_hi (Real.exp_pos _).le (by linarith only [hrem_lo]))
    (by norm_num)

/-- Certified four-significant-digit enclosure
$1.174 \times 10^{-6} < \text{memTruncErrorBound } 3 < 1.175 \times 10^{-6}$, refuting the
printed entry $1.714 \times 10^{-6}$ in Table `\ref{tabbound}` (`sec_inc.tex`, line 1564). -/
theorem memTruncErrorBound_three_bounds :
    (1174 : ℝ) / 10 ^ 9 < memTruncErrorBound 3 ∧
      memTruncErrorBound 3 < (1175 : ℝ) / 10 ^ 9 := by
  obtain ⟨ht4_lo, ht4_hi⟩ := asympThreshold_four_tight
  obtain ⟨htail_lo, htail_hi⟩ := poissonTailBound_three_bounds
  have ht4_pos : 0 < asympThreshold 4 := asympThreshold_pos (by decide)
  have hcoef_lo : (90921 : ℝ) / 10 ^ 6 <
      ((3 : ℝ) * asympThreshold 4 + (asympThreshold 4) ^ 2) / ((3 : ℝ) + 1) ^ 2 := by
    have hsq := sq_lt_sq' (by linarith only [ht4_pos]) ht4_lo; norm_num at hsq ⊢
    linarith only [ht4_lo, hsq]
  have hcoef_hi : ((3 : ℝ) * asympThreshold 4 + (asympThreshold 4) ^ 2) / ((3 : ℝ) + 1) ^ 2 <
      (90924 : ℝ) / 10 ^ 6 := by
    have hsq := sq_lt_sq' (by linarith only [ht4_pos, ht4_hi]) ht4_hi; norm_num at hsq ⊢
    linarith only [ht4_hi, hsq]
  rw [memTruncErrorBound_eq]
  refine ⟨lt_trans (by norm_num) (mul_lt_mul'' hcoef_lo htail_lo (by norm_num) (by norm_num)), ?_⟩
  exact lt_trans (mul_lt_mul'' hcoef_hi htail_hi (by positivity) (poissonTailBound_pos 3).le)
    (by norm_num)

end Papers.arxiv_2409_04153
