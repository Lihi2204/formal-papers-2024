module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mümün Can, Levent Kargın, Mehmet Cenkci,
   Ayhan Dil, "On certain harmonic zeta functions", arXiv:2403.07123,
   https://arxiv.org/abs/2403.07123. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2403_07123.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2403_07123.HankelContinuation
import Papers.arxiv_2403_07123.LimitAsymptotics

/-!
# Limit Representation for $\gamma_{A(k)}(m)$ (`Theorem mteo2`)

This module formalizes Section 3.1 (`lem2`, `lem3`, `lem4`, and `Theorem mteo2`) of
`C_H_Zeta.tex`:

- `zetaA_eq_integral_sum`: Mellin-Abel integral representation of $\zeta_{A(k)}(s)$ for
  $\mathrm{Re}(s) > 1$ via Abel summation (`lem2`).
- `analyticOnNhd_asympAuxiliary`, `asympAuxiliary_eq_zetaA_sub`,
  `asympAuxiliary_eq_zetaA_sub_add`, `hasSum_asympAuxiliary_laurent`,
  `asympAuxiliary_one`, `iteratedDeriv_asympAuxiliary_one`, `asympAuxiliary_ofReal_im`,
  `iteratedDeriv_asympAuxiliary_ofReal_im`, `gammaA_im_eq_zero`: holomorphicity of $f(s, k)$ on
  $\mathrm{Re}(s) > 0$, continuation identity for $\mathrm{Re}(s) > 1$, Taylor expansion on
  $\|s - 1\| < 1$, evaluation of $f^{(m)}(1, k)$ in terms of $\gamma_{A(k)}(m)$ (`lem3`, Eq.
  `(14)`), and real-valuedness of $\gamma_{A(k)}(m)$.
- `lemma_lem4`, `lemma_lem4_complex`: weighted asymptotic formula for
  $\sum_{n \le x} A_n(k) n^u \log^m n$ ($u < 0$) with remainder $O(x^u \log^{m+1} x)$
  (`lem4`).
- `theorem_mteo2`, `theorem_mteo2_real`: limit formula for $\gamma_{A(k)}(m)$ in $\mathbb{C}$
  and $\mathbb{R}$ (`Theorem mteo2`, Eq. `lim`).

## Source correspondence (`C_H_Zeta.tex`)

- Lemma `lem2` (L1173–1180): `zetaA_eq_integral_sum`.
- Lemma `lem3` (L1268–1281): `analyticOnNhd_asympAuxiliary`, `asympAuxiliary_eq_zetaA_sub`,
  `asympAuxiliary_eq_zetaA_sub_add`, `hasSum_asympAuxiliary_laurent`.
- Eq. `(14)` (L1369–1372): `asympAuxiliary_one`, `iteratedDeriv_asympAuxiliary_one`.
- Lemma `lem4` (L1297–1362): `lemma_lem4`, `lemma_lem4_complex`.
- Theorem `mteo2` (Eq. `lim`, L1143–1153 & L1366–1395): `theorem_mteo2`,
  `theorem_mteo2_real`.

## Formalization notes

- **Erratum 7 (`lem3`, L1274–1279)**: the compiled statement of Lemma `lem3` asserts the Taylor
  series of $f(s, k)$ around $s = 1$ for $\mathrm{Re}(s) > 0$; because $\zeta_{A(k)}(s)$ has a
  simple pole at $s = 0$ with nonzero residue $1 / 2$, the exact disk of convergence around
  $s = 1$ is $\|s - 1\| < 1$ (proved in `hasSum_asympAuxiliary_laurent` and covering Eq. `(14)` at
  $s = 1$). At $s = 3$ ($\mathrm{Re}(3) > 0$) and $k = 1$, the series fails to converge
  (`erratum7_lem3_series_not_summable`, `erratum7_lem3_not_hasSum` in
  `ErrataCounterexamples.lean`).
- **Minor proof-body note**: in the proof of Theorem `mteo2` (Eq. `(15)`, L1380), the error term is
  printed as $O(x^u \log^{m+1} x)$ instead of $O(x^{-1} \log^{m+1} x)$ after specializing
  $u = -1$; the statements of Lemma `lem4` and Theorem `mteo2` hold as written.
-/

public section

open Complex Real Filter MeasureTheory Finset
open scoped Topology

namespace Papers.arxiv_2403_07123

/-! ### 1. Elementary Calculus and Integrability Helpers on `(1, ∞)` -/

private lemma hasDerivAt_ofReal_cpow_const_real {t : ℝ} (ht : 0 < t) (c : ℂ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ c) (c * (t : ℂ) ^ (c - 1)) t := by
  have hslit : ((t : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inl (by exact_mod_cast ht))
  simpa using (differentiableAt_id.hasDerivAt.cpow_const (c := c) hslit).comp_ofReal

private lemma tendsto_rpow_mul_log_pow_atTop {α : ℝ} (hα : α < 0) (p : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ α * (Real.log t) ^ p) atTop (𝓝 0) := by
  have hlo : (fun t : ℝ ↦ (Real.log t) ^ (p : ℝ)) =o[atTop] (fun t : ℝ ↦ t ^ (-α)) := by
    simpa using isLittleO_log_rpow_rpow_atTop (p : ℝ) (neg_pos.mpr hα)
  refine hlo.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  rw [Real.rpow_natCast, Real.rpow_neg (zero_lt_one.trans ht).le, div_inv_eq_mul, mul_comm]

private lemma integrableOn_rpow_mul_log_pow_Ioi {α : ℝ} (hα : α < -1) (p : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ α * (Real.log t) ^ p) (Set.Ioi 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α * (Real.log t) ^ p) (Set.Ici 1) := by
    refine ContinuousOn.mul (fun t ht ↦ ?_) ((Real.continuousOn_log.mono fun t ht ↦
      (zero_lt_one.trans_le ht).ne').pow p)
    exact (Real.continuousAt_rpow_const t α
      (.inl (zero_lt_one.trans_le ht).ne')).continuousWithinAt
  let δ : ℝ := (-1 - α) / 2
  have hlog : (fun t : ℝ ↦ (Real.log t) ^ (p : ℝ)) =o[atTop] (fun t : ℝ ↦ t ^ δ) := by
    simpa using isLittleO_log_rpow_rpow_atTop (p : ℝ) (by dsimp [δ]; linarith)
  have hdom : (fun t : ℝ ↦ t ^ α * (Real.log t) ^ p) =O[atTop] (fun t : ℝ ↦ t ^ (α + δ)) := by
    refine ((Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ α) atTop).mul hlog.isBigO).congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t _; rw [Real.rpow_natCast]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; rw [← Real.rpow_add ht]
  exact Iff.mp integrableOn_Ici_iff_integrableOn_Ioi <|
    (hcont.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop hdom
      (integrableAtFilter_rpow_atTop_iff.mpr (by dsimp [δ]; linarith))

private lemma integrableOn_rpow_mul_log_pow_mul_asympError_Ioi {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * (Real.log t : ℂ) ^ n * (asympError t k : ℂ))
      (Set.Ioi 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * (Real.log t : ℂ) ^ n)
      (Set.Ici 1) := by
    refine ContinuousOn.mul (fun t ht ↦ ?_)
      ((ContinuousOn.comp Complex.continuous_ofReal.continuousOn
        (Real.continuousOn_log.mono fun t ht ↦ (zero_lt_one.trans_le ht).ne')
        (Set.mapsTo_univ _ _)).pow n)
    exact (Complex.continuousAt_ofReal_cpow_const t (-s - 1)
      (Or.inr (zero_lt_one.trans_le ht).ne')).continuousWithinAt
  have hloc : LocallyIntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * (Real.log t : ℂ) ^ n * (asympError t k : ℂ))
      (Set.Ici 1) :=
    (locallyIntegrableOn_continuousOn_mul_asympError k hcont).congr
      (Eventually.of_forall fun t ↦ by ring)
  have hpow : (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1)) =O[atTop] (fun t : ℝ ↦ t ^ (-1 - s.re)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [one_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    rw [Complex.sub_re, Complex.neg_re, Complex.one_re, show -s.re - 1 = -1 - s.re by ring]
  have hE : (fun t : ℝ ↦ (asympError t k : ℂ)) =O[atTop] Real.log :=
    (Asymptotics.IsBigO.of_bound 1
      (Eventually.of_forall fun t ↦ by rw [one_mul, Complex.norm_real])).trans (lemma_lemAnk hk)
  have hlog_pow : (fun t : ℝ ↦ (Real.log t : ℂ) ^ n * (asympError t k : ℂ)) =O[atTop]
      (fun t : ℝ ↦ (Real.log t) ^ ((n + 1 : ℕ) : ℝ)) := by
    have h1 : (fun t : ℝ ↦ (Real.log t : ℂ) ^ n) =O[atTop] (fun t : ℝ ↦ (Real.log t) ^ n) :=
      Asymptotics.IsBigO.of_bound 1
        (Eventually.of_forall fun t ↦ by rw [one_mul, norm_pow, Complex.norm_real, norm_pow])
    refine (h1.mul hE).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t _
    rw [Real.rpow_natCast, pow_succ]
  have hlog_rpow : (fun t : ℝ ↦ (Real.log t) ^ ((n + 1 : ℕ) : ℝ)) =o[atTop]
      (fun t : ℝ ↦ t ^ (s.re / 2)) := by
    simpa using isLittleO_log_rpow_rpow_atTop ((n + 1 : ℕ) : ℝ) (half_pos hs)
  have hdom :
      (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * (Real.log t : ℂ) ^ n * (asympError t k : ℂ)) =O[atTop]
        (fun t : ℝ ↦ t ^ (-1 - s.re / 2)) := by
    refine (hpow.mul (hlog_pow.trans_isLittleO hlog_rpow).isBigO).congr'
      (Eventually.of_forall fun t ↦ by ring) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht]; congr 1; ring
  exact Iff.mp integrableOn_Ici_iff_integrableOn_Ioi <|
    hloc.integrableOn_of_isBigO_atTop hdom (integrableAtFilter_rpow_atTop_iff.mpr (by linarith))

private lemma integrableOn_cpow_neg_Ioi_one {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ioi 1) := by
  refine (integrableOn_rpow_mul_log_pow_Ioi (α := -s.re) (by linarith) 0).mono' ?_ ?_
  · refine (continuousOn_of_forall_continuousAt fun t ht ↦ ?_).aestronglyMeasurable
      measurableSet_Ioi
    exact Complex.continuousAt_ofReal_cpow_const t (-s) (.inr (zero_lt_one.trans ht).ne')
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), Complex.neg_re,
      pow_zero, mul_one]

private lemma integral_cpow_neg_Ioi_one {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s) = (s - 1)⁻¹ := by
  have hs1 : s - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
    linarith
  let F : ℝ → ℂ := fun t ↦ -((t : ℂ) ^ (1 - s)) / (s - 1)
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt F ((t : ℂ) ^ (-s)) t := fun t ht ↦ by
    refine (((hasDerivAt_ofReal_cpow_const_real (zero_lt_one.trans_le ht)
      (1 - s)).neg).div_const (s - 1)).congr_deriv ?_
    rw [show 1 - s - 1 = -s by ring]
    field_simp [hs1]; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ t ^ (1 - s.re) / ‖s - 1‖) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_rpow_mul_log_pow_atTop (α := 1 - s.re) (by linarith) 0).div_const ‖s - 1‖
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [F, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_cpow_neg_Ioi_one hs) htend
  simp only [F, Complex.ofReal_one, Complex.one_cpow] at hftc
  simpa [div_eq_mul_inv] using hftc

private lemma integrableOn_cpow_neg_mul_log_Ioi_one {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s) * (Real.log t : ℂ)) (Set.Ioi 1) := by
  refine (integrableOn_rpow_mul_log_pow_Ioi (α := -s.re) (by linarith) 1).mono' ?_ ?_
  · refine (continuousOn_of_forall_continuousAt fun t ht ↦ ?_).aestronglyMeasurable
      measurableSet_Ioi
    have ht0 := zero_lt_one.trans ht
    exact (Complex.continuousAt_ofReal_cpow_const t (-s) (.inr ht0.ne')).mul
      (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht0.ne'))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), Complex.neg_re,
      Complex.norm_real, Real.norm_of_nonneg (Real.log_pos ht).le, pow_one]

private lemma integral_cpow_neg_mul_log_Ioi_one {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s) * (Real.log t : ℂ) = ((s - 1) ^ 2)⁻¹ := by
  have hs1 : s - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
    linarith
  let F : ℝ → ℂ := fun t ↦
    -((t : ℂ) ^ (1 - s)) * ((Real.log t : ℂ) / (s - 1) + ((s - 1) ^ 2)⁻¹)
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ),
      HasDerivAt F ((t : ℂ) ^ (-s) * (Real.log t : ℂ)) t := fun t ht ↦ by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hlog : HasDerivAt (fun x : ℝ ↦ (Real.log x : ℂ)) (t : ℂ)⁻¹ t := by
      simpa [Complex.ofReal_inv] using (Real.hasDerivAt_log ht0.ne').ofReal_comp
    have h1 := (hasDerivAt_ofReal_cpow_const_real ht0 (1 - s)).neg
    have h2 := (hlog.div_const (s - 1)).add_const (((s - 1) ^ 2)⁻¹)
    refine (h1.mul h2).congr_deriv ?_
    have hpow : (t : ℂ) ^ (1 - s) * (t : ℂ)⁻¹ = (t : ℂ) ^ (-s) := by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
      congr 1; ring
    rw [show 1 - s - 1 = -s by ring]
    calc -((1 - s) * (t : ℂ) ^ (-s)) * ((Real.log t : ℂ) / (s - 1) + ((s - 1) ^ 2)⁻¹) +
          -((t : ℂ) ^ (1 - s)) * ((t : ℂ)⁻¹ / (s - 1))
        = (s - 1) * (t : ℂ) ^ (-s) * ((Real.log t : ℂ) / (s - 1) + ((s - 1) ^ 2)⁻¹) -
            ((t : ℂ) ^ (1 - s) * (t : ℂ)⁻¹) / (s - 1) := by ring
      _ = (t : ℂ) ^ (-s) * (Real.log t : ℂ) := by rw [hpow]; field_simp [hs1]; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    let C1 : ℝ := ‖s - 1‖⁻¹
    let C0 : ℝ := ‖((s - 1) ^ 2)⁻¹‖
    have hlim : Tendsto (fun t : ℝ ↦
        t ^ (1 - s.re) * (C1 * (Real.log t) ^ 1 + C0 * (Real.log t) ^ 0)) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_mul_log_pow_atTop (α := 1 - s.re) (by linarith) 1).const_mul C1
      have h0 := (tendsto_rpow_mul_log_pow_atTop (α := 1 - s.re) (by linarith) 0).const_mul C0
      have hadd := h1.add h0
      simp only [mul_zero, add_zero] at hadd
      exact hadd.congr fun t ↦ by ring
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    dsimp only [F]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re,
      Complex.one_re]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
      (Real.rpow_nonneg ht0.le _)
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.log_pos ht).le]
      simp [C1, div_eq_mul_inv, mul_comm]
    · simp [C0]
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_cpow_neg_mul_log_Ioi_one hs) htend
  simp only [F, Complex.ofReal_one, Complex.one_cpow, Real.log_one, Complex.ofReal_zero,
    zero_div, zero_add] at hftc
  simpa using hftc

/-! ### 2. Lemma `lem2`: Mellin-Abel Integral Representation of $\zeta_{A(k)}(s)$ -/

/-- Lemma `lem2` (`C_H_Zeta.tex`, L1173–1180): for $k \ge 1$ and $\mathrm{Re}(s) > 1$,
$$\zeta_{A(k)}(s) = s \int_1^\infty t^{-s-1}
  \left(\sum_{n=1}^{\lfloor t \rfloor} A_n(k)\right) dt.$$
-/
theorem zetaA_eq_integral_sum {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    zetaA k s =
      s * ∫ t in Set.Ioi (1 : ℝ),
        (t : ℂ) ^ (-s - 1) *
          ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n : ℝ) : ℂ) := by
  let b : ℕ → ℂ := fun n ↦ (periodicHarmonic k n : ℂ)
  let v : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-s)
  have hb0 : b 0 = 0 := by simp [b, periodicHarmonic_zero]
  have hsum_zeta :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, b n * v n) atTop (𝓝 (zetaA k s)) := by
    refine (hasSum_zetaA hk hs).tendsto_sum_nat.congr fun N ↦ ?_
    rw [Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.sum_Ico_add' (fun n ↦ b n * v (n : ℝ)) 0 N 1]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [b, v]
    rw [Complex.cpow_neg, div_eq_mul_inv]
    push_cast; rfl
  have habel : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, b n * v n =
        v (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, b n) +
          s * ∫ t in (1 : ℝ)..(N : ℝ),
            (t : ℂ) ^ (-s - 1) *
              ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n : ℝ) : ℂ) := by
    intro N hN1
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hv_diff : ∀ t ∈ Set.Icc (1 : ℝ) (N : ℝ), DifferentiableAt ℝ v t := fun t ht ↦
      (hasDerivAt_ofReal_cpow_const_real (zero_lt_one.trans_le ht.1) (-s)).differentiableAt
    have hderiv_eq : ∀ t : ℝ, 0 < t → deriv v t = (-s) * (t : ℂ) ^ (-s - 1) := fun t ht ↦
      (hasDerivAt_ofReal_cpow_const_real ht (-s)).deriv
    have hv_int : IntegrableOn (deriv v) (Set.Icc (1 : ℝ) (N : ℝ)) := by
      have hcont : ContinuousOn (fun t : ℝ ↦ (-s) * (t : ℂ) ^ (-s - 1))
          (Set.Icc (1 : ℝ) (N : ℝ)) :=
        continuousOn_const.mul fun t ht ↦
          (Complex.continuousAt_ofReal_cpow_const t (-s - 1)
            (Or.inr (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
      exact hcont.integrableOn_Icc.congr_fun
        (fun t ht ↦ (hderiv_eq t (zero_lt_one.trans_le ht.1)).symm) measurableSet_Icc
    have hf := abel_summation_formula_one b v hb0 (N : ℝ) hv_diff hv_int
    rw [Nat.floor_natCast] at hf
    have hint_eq : ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), deriv v t * (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, b n) =
        (-s) * ∫ t in (1 : ℝ)..(N : ℝ),
          (t : ℂ) ^ (-s - 1) *
            ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le h1N, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [hderiv_eq t (zero_lt_one.trans ht.1)]
      simp only [b, Complex.ofReal_sum]; ring
    rw [hf, hint_eq]; ring
  have hbd_tend : Tendsto (fun N : ℕ ↦ v (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, b n)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - s.re) * (1 + Real.log N)) atTop (𝓝 0) := by
      have h0 := tendsto_rpow_mul_log_pow_atTop (α := 1 - s.re) (by linarith) 0
      have h1 := tendsto_rpow_mul_log_pow_atTop (α := 1 - s.re) (by linarith) 1
      have hsum := (h0.add h1).comp tendsto_natCast_atTop_atTop
      rw [add_zero] at hsum
      exact hsum.congr fun N ↦ by
        simp only [Function.comp_apply, pow_zero, mul_one, pow_one]; ring
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, periodicHarmonic k n :=
      Finset.sum_nonneg fun n _ ↦ periodicHarmonic_nonneg k n
    have hsum_le : ∑ n ∈ Finset.Icc 1 N, periodicHarmonic k n ≤ (N : ℝ) * (1 + Real.log N) := by
      calc ∑ n ∈ Finset.Icc 1 N, periodicHarmonic k n
          ≤ ∑ _n ∈ Finset.Icc 1 N, (1 + Real.log N) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
            linarith [(periodicHarmonic_le_harmonic k n).trans
              (Harmonic.genHarmonic_one_le_one_add_log hn1),
              Real.log_le_log (by exact_mod_cast hn1) hnN]
        _ = (N : ℝ) * (1 + Real.log N) := by simp; ring
    have hnorm_sum : ‖∑ n ∈ Finset.Icc 1 N, b n‖ =
        ∑ n ∈ Finset.Icc 1 N, periodicHarmonic k n := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg hsum_nn]
    rw [norm_mul, hnorm_sum]
    dsimp only [v]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hN0, Complex.neg_re]
    calc (N : ℝ) ^ (-s.re) * ∑ n ∈ Finset.Icc 1 N, periodicHarmonic k n
        ≤ (N : ℝ) ^ (-s.re) * ((N : ℝ) * (1 + Real.log N)) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hN0.le _)
      _ = (N : ℝ) ^ (1 - s.re) * (1 + Real.log N) := by
          rw [← mul_assoc, show (N : ℝ) ^ (-s.re) * (N : ℝ) =
            (N : ℝ) ^ (-s.re) * (N : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hN0]
          congr 2; ring
  have hint_tend := (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1
    (integrableOn_rpow_mul_sum_Icc_periodicHarmonic_Ioi k hs)
    tendsto_natCast_atTop_atTop).const_mul s
  have hrhs_tend := hbd_tend.add hint_tend
  rw [zero_add] at hrhs_tend
  refine tendsto_nhds_unique hsum_zeta (hrhs_tend.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with N hN1
  exact (habel N hN1).symm

/-! ### 3. Lemma `lem3` and Eq. `(14)`: Analyticity, Laurent Series, and Derivatives -/

private noncomputable def asympLogIntegral (k n : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * (Real.log t : ℂ) ^ n * (asympError t k : ℂ)

private lemma aestronglyMeasurable_rpow_log_asympError (k n : ℕ) (s : ℂ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * (Real.log t : ℂ) ^ n * (asympError t k : ℂ))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := fun t ht ↦
    (Complex.continuousAt_ofReal_cpow_const t (-s - 1)
      (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt
  have h2 : AEStronglyMeasurable (fun t : ℝ ↦ (Real.log t : ℂ) ^ n)
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).pow_const
      n).aestronglyMeasurable
  have h3 : AEStronglyMeasurable (fun t : ℝ ↦ (asympError t k : ℂ))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (Complex.continuous_ofReal.measurable.comp (asympError_measurable k)).aestronglyMeasurable
  exact ((h1.aestronglyMeasurable measurableSet_Ioi).mul h2).mul h3

private lemma hasDerivAt_asympLogIntegral {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {s₀ : ℂ}
    (hs₀ : 0 < s₀.re) :
    HasDerivAt (asympLogIntegral k n) (-asympLogIntegral k (n + 1) s₀) s₀ := by
  let σ₁ : ℝ := s₀.re / 2
  let σ₂ : ℝ := s₀.re + 1
  let V : Set ℂ := {s : ℂ | σ₁ < s.re ∧ s.re < σ₂}
  have hσ₁ : 0 < σ₁ := half_pos hs₀
  have hV_nhds : V ∈ 𝓝 s₀ := IsOpen.mem_nhds
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))
    ⟨half_lt_self hs₀, by simp [σ₂]⟩
  let F : ℂ → ℝ → ℂ := fun s t ↦
    (t : ℂ) ^ (-s - 1) * (Real.log t : ℂ) ^ n * (asympError t k : ℂ)
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    -((t : ℂ) ^ (-s - 1) * (Real.log t : ℂ) ^ (n + 1) * (asympError t k : ℂ))
  let bound : ℝ → ℝ := fun t ↦
    ‖(t : ℂ) ^ (-(σ₁ : ℂ) - 1) * (Real.log t : ℂ) ^ (n + 1) * (asympError t k : ℂ)‖
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    Eventually.of_forall fun s ↦ aestronglyMeasurable_rpow_log_asympError k n s
  have hF_int := integrableOn_rpow_mul_log_pow_mul_asympError_Ioi hk n hs₀
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (aestronglyMeasurable_rpow_log_asympError k (n + 1) s₀).neg
  have hdom_int : Integrable bound (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (integrableOn_rpow_mul_log_pow_mul_asympError_Ioi hk (n + 1) hσ₁).norm
  have h_bound : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (1 : ℝ)), ∀ s ∈ V, ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) s hs
    have ht0 : 0 < t := zero_lt_one.trans ht
    dsimp only [F', bound]
    rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith [hs.1])) (norm_nonneg _))
      (norm_nonneg _)
  have h_diff : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (1 : ℝ)), ∀ s ∈ V,
      HasDerivAt (fun w : ℂ ↦ F w t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) s _
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlin : HasDerivAt (fun w : ℂ ↦ -w - 1) (-1) s := by
      simpa using (hasDerivAt_id s).neg.sub_const (1 : ℂ)
    have hcp := hlin.const_cpow (.inl (Complex.ofReal_ne_zero.mpr ht0.ne'))
    refine ((hcp.mul_const ((Real.log t : ℂ) ^ n)).mul_const
      (asympError t k : ℂ)).congr_deriv ?_
    dsimp only [F']
    rw [(Complex.ofReal_log ht0.le).symm, pow_succ]
    ring
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hV_nhds hF_meas hF_int
    hF'_meas h_bound hdom_int h_diff).2
  have hint_eq : ∫ t in Set.Ioi (1 : ℝ), F' s₀ t = -asympLogIntegral k (n + 1) s₀ :=
    integral_neg _
  exact hint_eq ▸ hint_deriv

/-- Holomorphicity of the auxiliary Mellin transform $f(s, k)$ on $\mathrm{Re}(s) > 0$
(`lem3`, `C_H_Zeta.tex`, L1284–1285). -/
theorem analyticOnNhd_asympAuxiliary {k : ℕ} (hk : 1 ≤ k) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ asympAuxiliary s k) {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) hopen
  have heq : (fun z : ℂ ↦ asympAuxiliary z k) = fun z : ℂ ↦ z * asympLogIntegral k 0 z := by
    ext z; simp [asympAuxiliary_def, asympLogIntegral]
  rw [heq]
  exact (differentiableAt_id.mul
    (hasDerivAt_asympLogIntegral hk 0 hs).differentiableAt).differentiableWithinAt

private lemma iteratedDeriv_asympLogIntegral_zero {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    iteratedDeriv n (asympLogIntegral k 0) s = (-1 : ℂ) ^ n * asympLogIntegral k n s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : iteratedDeriv n (asympLogIntegral k 0) =ᶠ[𝓝 s]
        fun z : ℂ ↦ (-1 : ℂ) ^ n * asympLogIntegral k n z := by
      filter_upwards [hopen.mem_nhds hs] with z hz; exact ih hz
    have hd : HasDerivAt (fun z : ℂ ↦ (-1 : ℂ) ^ n * asympLogIntegral k n z)
        ((-1 : ℂ) ^ (n + 1) * asympLogIntegral k (n + 1) s) s := by
      refine ((hasDerivAt_asympLogIntegral hk n hs).const_mul ((-1 : ℂ) ^ n)).congr_deriv ?_
      rw [pow_succ]; ring
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv]

private lemma mul_iteratedDeriv_asympAuxiliary {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    (-1 : ℂ) ^ m * iteratedDeriv m (fun z : ℂ ↦ asympAuxiliary z k) s =
      s * asympLogIntegral k m s -
        if m = 0 then 0 else (m : ℂ) * asympLogIntegral k (m - 1) s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have han_int : AnalyticAt ℂ (asympLogIntegral k 0) s :=
    (DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (hasDerivAt_asympLogIntegral hk 0 hz).differentiableAt.differentiableWithinAt)
      hopen) s hs
  have heq : (fun z : ℂ ↦ asympAuxiliary z k) = fun z : ℂ ↦ id z * asympLogIntegral k 0 z := by
    ext z; simp [asympAuxiliary_def, asympLogIntegral]
  rw [heq, iteratedDeriv_fun_mul contDiffAt_id han_int.contDiffAt]
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hvan : ∑ i ∈ Finset.range m,
        ((m + 1).choose (i + 2) : ℂ) * iteratedDeriv (i + 2) id s *
          iteratedDeriv (m + 1 - (i + 2)) (asympLogIntegral k 0) s = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hid2 : iteratedDeriv (i + 2) (id : ℂ → ℂ) s = 0 := by
        rw [iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from funext fun _ ↦ by simp,
          iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero i)]
      simp [hid2]
    have hid1 : iteratedDeriv 1 (id : ℂ → ℂ) s = 1 := by simp
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      iteratedDeriv_zero, id_eq, Nat.choose_one_right, hid1, mul_one, hvan, zero_add]
    rw [iteratedDeriv_asympLogIntegral_zero hk (m + 1) hs,
      iteratedDeriv_asympLogIntegral_zero hk m hs]
    have hsign1 : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hsign2 : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ m = -1 := by
      rw [pow_succ', mul_assoc, ← mul_pow, show (-1 : ℂ) * -1 = 1 by norm_num, one_pow, mul_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    calc (-1 : ℂ) ^ (m + 1) *
          (((m + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ m * asympLogIntegral k m s) +
            s * ((-1 : ℂ) ^ (m + 1) * asympLogIntegral k (m + 1) s))
        = s * ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1)) * asympLogIntegral k (m + 1) s +
            ((m : ℂ) + 1) * ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ m) * asympLogIntegral k m s := by
          push_cast; ring
      _ = s * asympLogIntegral k (m + 1) s - ((m + 1 : ℕ) : ℂ) * asympLogIntegral k m s := by
          rw [hsign1, hsign2]; push_cast; ring

/-- Half-plane identity relating `asympAuxiliary` and `zetaA` for $\mathrm{Re}(s) > 1$
(`lem3`, `C_H_Zeta.tex`, L1286–1294). -/
theorem asympAuxiliary_eq_zetaA_sub {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    asympAuxiliary s k =
      zetaA k s - s / ((k : ℂ) * (s - 1) ^ 2) -
        (((Real.eulerMascheroniConstant : ℂ) - 1) / k) * (s / (s - 1)) -
        (asympConst k : ℂ) := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; norm_num at hs
  have hs1 : s - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_add : 1 < (s + 1).re := by simp; linarith
  let f1 : ℝ → ℂ := fun t ↦
    (t : ℂ) ^ (-s - 1) * ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n : ℝ) : ℂ)
  let f2 : ℝ → ℂ := fun t ↦ (k : ℂ)⁻¹ * ((t : ℂ) ^ (-s) * (Real.log t : ℂ))
  let f3 : ℝ → ℂ := fun t ↦ (((Real.eulerMascheroniConstant : ℂ) - 1) / k) * (t : ℂ) ^ (-s)
  let f4 : ℝ → ℂ := fun t ↦ (asympConst k : ℂ) * (t : ℂ) ^ (-(s + 1))
  have h1 : IntegrableOn f1 (Set.Ioi 1) :=
    integrableOn_rpow_mul_sum_Icc_periodicHarmonic_Ioi k hs
  have h2 : IntegrableOn f2 (Set.Ioi 1) :=
    (integrableOn_cpow_neg_mul_log_Ioi_one hs).const_mul (k : ℂ)⁻¹
  have h3 : IntegrableOn f3 (Set.Ioi 1) :=
    (integrableOn_cpow_neg_Ioi_one hs).const_mul (((Real.eulerMascheroniConstant : ℂ) - 1) / k)
  have h4 : IntegrableOn f4 (Set.Ioi 1) :=
    (integrableOn_cpow_neg_Ioi_one hs_add).const_mul (asympConst k : ℂ)
  have h12 : IntegrableOn (fun t ↦ f1 t - f2 t) (Set.Ioi 1) :=
    IntegrableOn.congr_fun (h1.sub h2) (fun _ _ ↦ rfl) measurableSet_Ioi
  have h123 : IntegrableOn (fun t ↦ f1 t - f2 t - f3 t) (Set.Ioi 1) :=
    IntegrableOn.congr_fun (h12.sub h3) (fun _ _ ↦ rfl) measurableSet_Ioi
  have hcongr :
      ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * (asympError t k : ℂ) =
        ∫ t in Set.Ioi (1 : ℝ), (f1 t - f2 t - f3 t - f4 t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    have hpow1 : (t : ℂ) ^ (-s - 1) * (t : ℂ) = (t : ℂ) ^ (-s) := by
      rw [show (t : ℂ) ^ (-s - 1) * (t : ℂ) = (t : ℂ) ^ (-s - 1) * (t : ℂ) ^ (1 : ℂ) by
        rw [Complex.cpow_one], ← Complex.cpow_add _ _ ht_ne]
      congr 1; ring
    have hpow2 : (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s - 1) := by congr 1; ring
    dsimp only [f1, f2, f3, f4]
    rw [asympError_def]
    push_cast
    rw [hpow2, ← hpow1]
    ring
  rw [asympAuxiliary_def, hcongr, integral_sub h123 h4, integral_sub h12 h3, integral_sub h1 h2]
  dsimp only [f1, f2, f3, f4]
  simp_rw [integral_const_mul]
  rw [integral_cpow_neg_mul_log_Ioi_one hs, integral_cpow_neg_Ioi_one hs,
    integral_cpow_neg_Ioi_one hs_add, show s + 1 - 1 = s by ring, mul_sub, mul_sub, mul_sub,
    ← zetaA_eq_integral_sum hk hs]
  field_simp [hs0, hs1, hk_ne]

/-- Regularized Laurent-splitting form of `asympAuxiliary_eq_zetaA_sub` for
$\mathrm{Re}(s) > 1$. -/
theorem asympAuxiliary_eq_zetaA_sub_add {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    asympAuxiliary s k =
      (zetaA k s - (k : ℂ)⁻¹ / (s - 1) ^ 2 -
        ((Real.eulerMascheroniConstant : ℂ) / k) / (s - 1)) +
        ((1 : ℂ) / k - (Real.eulerMascheroniConstant : ℂ) / k - (asympConst k : ℂ)) := by
  have hs1 : s - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [asympAuxiliary_eq_zetaA_sub hk hs]
  field_simp [hs1, hk_ne]
  ring

private lemma iteratedDeriv_asympAuxiliary_sub_eq_gammaA {k : ℕ} (hk : 1 ≤ k) :
    ∃ h : ℂ → ℂ,
      (∀ z ∈ Metric.ball (1 : ℂ) 1,
        asympAuxiliary z k -
          ((1 : ℂ) / k - (Real.eulerMascheroniConstant : ℂ) / k - (asympConst k : ℂ)) = h z) ∧
      AnalyticOnNhd ℂ h (Metric.ball (1 : ℂ) 1) ∧
      (∀ m : ℕ, iteratedDeriv m (fun z : ℂ ↦ asympAuxiliary z k -
        ((1 : ℂ) / k - (Real.eulerMascheroniConstant : ℂ) / k - (asympConst k : ℂ))) 1 =
        (-1 : ℂ) ^ m * gammaA k m) := by
  let F : ℂ → ℂ := fun z ↦
    zetaA k z - (k : ℂ)⁻¹ / (z - 1) ^ 2 - ((Real.eulerMascheroniConstant : ℂ) / k) / (z - 1)
  let h : ℂ → ℂ := fun z ↦ if z = 1 then limUnder (𝓝[≠] (1 : ℂ)) F else F z
  let g : ℂ → ℂ := fun z ↦
    asympAuxiliary z k -
      ((1 : ℂ) / k - (Real.eulerMascheroniConstant : ℂ) / k - (asympConst k : ℂ))
  obtain ⟨h₀, hh₀_an, hh₀_ev⟩ := exists_analyticAt_zetaA_one hk
  have hlim_eq : limUnder (𝓝[≠] (1 : ℂ)) F = h₀ 1 :=
    (hh₀_an.continuousAt.continuousWithinAt.tendsto.congr' hh₀_ev.symm).limUnder_eq
  have hh_ev1 : h =ᶠ[𝓝 (1 : ℂ)] h₀ := by
    filter_upwards [eventually_nhdsWithin_iff.mp hh₀_ev] with z hz
    rcases eq_or_ne z 1 with rfl | hz1
    · simp [h, hlim_eq]
    · dsimp only [h]; rw [ite_eq_right hz1]; exact hz hz1
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (1 : ℂ) 1) := by
    intro z hz
    rcases eq_or_ne z 1 with rfl | hz1
    · exact (hh₀_an.differentiableAt.congr_of_eventuallyEq hh_ev1).differentiableWithinAt
    · have hz_norm : ‖z - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, zero_sub, norm_neg, norm_one] at hz_norm; linarith
      have hzodd : ∀ j : ℕ, z ≠ 1 - 2 * ((j + 1 : ℕ) : ℂ) := fun j hzj ↦ by
        have hnorm : ‖z - 1‖ = 2 * ((j : ℝ) + 1) := by
          rw [hzj, show (1 - 2 * ((j + 1 : ℕ) : ℂ)) - 1 =
              ((-(2 * ((j : ℝ) + 1)) : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have hz_dom : z ∈
          ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_range, not_or, not_exists]
        exact ⟨⟨hz1, hz0⟩, fun j heq ↦ hzodd j heq.symm⟩
      have hF_an : AnalyticAt ℂ F z :=
        ((analyticOnNhd_zetaA hk z hz_dom).sub
          (analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow 2)
            (pow_ne_zero 2 (sub_ne_zero.mpr hz1)))).sub
          (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hz1))
      have hev_z : h =ᶠ[𝓝 z] F :=
        Filter.eventually_of_mem
          ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, hz1⟩)
          fun w hw ↦ ite_eq_right hw.2
      exact (hF_an.differentiableAt.congr_of_eventuallyEq hev_z).differentiableWithinAt
  have hh_an : AnalyticOnNhd ℂ h (Metric.ball (1 : ℂ) 1) :=
    hh_diff.analyticOnNhd Metric.isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball (1 : ℂ) 1) := by
    refine (analyticOnNhd_asympAuxiliary hk).mono (fun z hz ↦ ?_) |>.sub analyticOnNhd_const
    have hre := (Complex.abs_re_le_norm (1 - z)).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hz : ‖1 - z‖ < 1)
    rw [Complex.sub_re, Complex.one_re, abs_lt] at hre
    exact show 0 < z.re by linarith
  have hev_base : g =ᶠ[𝓝 (3 / 2 : ℂ)] h := by
    filter_upwards [Metric.ball_mem_nhds (3 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
    have hre := (Complex.abs_re_le_norm (z - 3 / 2)).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hz : ‖z - 3 / 2‖ < 1 / 4)
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.re_ofNat, abs_lt] at hre
    have hz_re : 1 < z.re := by linarith
    dsimp only [g, h]
    rw [ite_eq_right (fun h1 ↦ by simp [h1] at hz_re), asympAuxiliary_eq_zetaA_sub_add hk hz_re]
    ring
  have heqOn : Set.EqOn g h (Metric.ball (1 : ℂ) 1) :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq hh_an (convex_ball (1 : ℂ) 1).isPreconnected
      (by norm_num [Metric.mem_ball, dist_eq_norm]) hev_base
  have hg_eq_h : g =ᶠ[𝓝 (1 : ℂ)] h :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 1 zero_lt_one) fun z hz ↦ heqOn hz
  have hh_ev' : F =ᶠ[𝓝[≠] (1 : ℂ)] h :=
    eventually_nhdsWithin_of_forall fun z (hz1 : z ≠ 1) ↦ (ite_eq_right hz1).symm
  refine ⟨h, heqOn, hh_an, fun m ↦ ?_⟩
  have hcoeff : gammaA k m = (-1 : ℂ) ^ m * iteratedDeriv m h 1 := by
    rw [gammaA_def,
      laurentCoeffAtOne_eq_of_analyticAt m (hh_an 1 (Metric.mem_ball_self zero_lt_one)) hh_ev']
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [hg_eq_h.iteratedDeriv_eq m, hcoeff, ← mul_assoc, hsign, one_mul]

/-- Taylor/Laurent expansion of $f(s, k)$ on $\|s - 1\| < 1$ (repaired `lem3`, `C_H_Zeta.tex`,
L1274–1279; restricts $\mathrm{Re}(s) > 0$ to $\|s - 1\| < 1$, see `README.md#formalization-notes`
§7):
$$f(s, k) - \left(\frac{1}{k} - \frac{\gamma}{k} - C_k\right)
  = \sum_{m=0}^\infty (-1)^m \frac{\gamma_{A(k)}(m)}{m!} (s - 1)^m.$$
-/
theorem hasSum_asympAuxiliary_laurent {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : ‖s - 1‖ < 1) :
    HasSum
      (fun m : ℕ ↦ (-1 : ℂ) ^ m * gammaA k m / (m.factorial : ℂ) * (s - 1) ^ m)
      (asympAuxiliary s k -
        ((1 : ℂ) / k - (Real.eulerMascheroniConstant : ℂ) / k - (asympConst k : ℂ))) := by
  obtain ⟨h, heqOn, hh_an, hderiv⟩ := iteratedDeriv_asympAuxiliary_sub_eq_gammaA hk
  have hs_mem : s ∈ Metric.ball (1 : ℂ) 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
  have hts := Complex.hasSum_taylorSeries_on_ball hh_an.differentiableOn hs_mem
  have hg_ev : (fun z : ℂ ↦ asympAuxiliary z k -
      ((1 : ℂ) / k - (Real.eulerMascheroniConstant : ℂ) / k - (asympConst k : ℂ))) =ᶠ[𝓝 (1 : ℂ)]
      h :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 1 zero_lt_one) fun z hz ↦ heqOn z hz
  rw [← heqOn s hs_mem] at hts
  refine hts.congr_fun fun m ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, ← hg_ev.iteratedDeriv_eq m, hderiv m, div_eq_mul_inv]
  ring

/-- Value at $s = 1$ (`C_H_Zeta.tex`, Eq. `(14)`, L1371–1372):
$$f(1, k) = \frac{1 - \gamma}{k} - C_k + \gamma_{A(k)}(0).$$
-/
theorem asympAuxiliary_one {k : ℕ} (hk : 1 ≤ k) :
    asympAuxiliary 1 k =
      (1 - (Real.eulerMascheroniConstant : ℂ)) / k - (asympConst k : ℂ) + gammaA k 0 := by
  obtain ⟨_, _, _, hderiv⟩ := iteratedDeriv_asympAuxiliary_sub_eq_gammaA hk
  have h0 := hderiv 0
  simp only [iteratedDeriv_zero, pow_zero, one_mul] at h0
  linear_combination h0

/-- Higher derivatives at $s = 1$ (`C_H_Zeta.tex`, Eq. `(14)`, L1369–1370): for $k \ge 1$ and
$m \ge 1$,
$$f^{(m)}(1, k) = (-1)^m \gamma_{A(k)}(m).$$
-/
theorem iteratedDeriv_asympAuxiliary_one {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    iteratedDeriv m (fun s : ℂ ↦ asympAuxiliary s k) 1 = (-1 : ℂ) ^ m * gammaA k m := by
  obtain ⟨_, _, _, hderiv⟩ := iteratedDeriv_asympAuxiliary_sub_eq_gammaA hk
  have hm_deriv := hderiv m
  rw [iteratedDeriv_fun_sub (analyticOnNhd_asympAuxiliary hk 1 (by simp)).contDiffAt
    contDiffAt_const] at hm_deriv
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero m'), sub_zero] at hm_deriv
  exact hm_deriv

private lemma asympLogIntegral_ofReal_im (k n : ℕ) (r : ℝ) :
    (asympLogIntegral k n (r : ℂ)).im = 0 := by
  rw [asympLogIntegral]
  have hcongr :
      ∫ t in Set.Ioi (1 : ℝ),
          (t : ℂ) ^ (-(r : ℂ) - 1) * (Real.log t : ℂ) ^ n * (asympError t k : ℂ) =
        ∫ t in Set.Ioi (1 : ℝ),
          ((t ^ (-r - 1) * (Real.log t) ^ n * asympError t k : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have hexp : -(r : ℂ) - 1 = ((-r - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hexp, ← Complex.ofReal_cpow (zero_lt_one.trans ht).le]
    push_cast; rfl
  have hcast :
      ∫ t in Set.Ioi (1 : ℝ),
          ((t ^ (-r - 1) * (Real.log t) ^ n * asympError t k : ℝ) : ℂ) =
        ((∫ t in Set.Ioi (1 : ℝ),
            t ^ (-r - 1) * (Real.log t) ^ n * asympError t k : ℝ) : ℂ) := by
    simpa using (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (1 : ℝ)))
      (f := fun t : ℝ ↦ t ^ (-r - 1) * (Real.log t) ^ n * asympError t k))
  rw [hcongr, hcast, Complex.ofReal_im]

/-- Real-valuedness of $f(r, k)$ along the real axis. -/
theorem asympAuxiliary_ofReal_im (k : ℕ) (r : ℝ) :
    (asympAuxiliary (r : ℂ) k).im = 0 := by
  have heq : asympAuxiliary (r : ℂ) k = (r : ℂ) * asympLogIntegral k 0 (r : ℂ) := by
    simp [asympAuxiliary_def, asympLogIntegral]
  rw [heq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, asympLogIntegral_ofReal_im,
    mul_zero, zero_mul, add_zero]

/-- Real-valuedness of $f^{(m)}(r, k)$ for $r > 0$ and $k \ge 1$. -/
theorem iteratedDeriv_asympAuxiliary_ofReal_im {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {r : ℝ}
    (hr : 0 < r) :
    (iteratedDeriv m (fun s : ℂ ↦ asympAuxiliary s k) (r : ℂ)).im = 0 := by
  have hmul := mul_iteratedDeriv_asympAuxiliary hk m (by simpa using hr : 0 < (r : ℂ).re)
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have heq : iteratedDeriv m (fun s : ℂ ↦ asympAuxiliary s k) (r : ℂ) =
      (-1 : ℂ) ^ m * ((r : ℂ) * asympLogIntegral k m (r : ℂ) -
        if m = 0 then 0 else (m : ℂ) * asympLogIntegral k (m - 1) (r : ℂ)) := by
    calc iteratedDeriv m (fun s : ℂ ↦ asympAuxiliary s k) (r : ℂ)
        = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
            iteratedDeriv m (fun s : ℂ ↦ asympAuxiliary s k) (r : ℂ) := by rw [hsign, one_mul]
      _ = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m *
            iteratedDeriv m (fun s : ℂ ↦ asympAuxiliary s k) (r : ℂ)) := by ring
      _ = _ := by rw [hmul]
  have him_rhs : ((r : ℂ) * asympLogIntegral k m (r : ℂ) -
      if m = 0 then 0 else (m : ℂ) * asympLogIntegral k (m - 1) (r : ℂ)).im = 0 := by
    split_ifs <;> simp [Complex.mul_im, asympLogIntegral_ofReal_im]
  have him_pow : ((-1 : ℂ) ^ m).im = 0 := by
    rw [show (-1 : ℂ) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]
  rw [heq, Complex.mul_im, him_pow, him_rhs, mul_zero, zero_mul, add_zero]

/-- Every Stieltjes constant $\gamma_{A(k)}(m)$ ($k \ge 1$, $m \in \mathbb{N}$) is real. -/
theorem gammaA_im_eq_zero {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : (gammaA k m).im = 0 := by
  cases m with
  | zero =>
    have hconst : ((1 - (Real.eulerMascheroniConstant : ℂ)) / (k : ℂ) - (asympConst k : ℂ)) =
        (((1 - Real.eulerMascheroniConstant) / (k : ℝ) - asympConst k : ℝ) : ℂ) := by
      push_cast; rfl
    have hgamma : gammaA k 0 = asympAuxiliary (1 : ℝ) k -
        (((1 - Real.eulerMascheroniConstant) / (k : ℝ) - asympConst k : ℝ) : ℂ) := by
      rw [← hconst]; linear_combination -(asympAuxiliary_one hk)
    rw [hgamma, Complex.sub_im, asympAuxiliary_ofReal_im k 1, Complex.ofReal_im, sub_zero]
  | succ m =>
    have h1 := iteratedDeriv_asympAuxiliary_one hk (Nat.succ_pos m)
    have hsign : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hgamma : gammaA k (m + 1) =
        (((-1 : ℝ) ^ (m + 1) : ℝ) : ℂ) *
          iteratedDeriv (m + 1) (fun s : ℂ ↦ asympAuxiliary s k) (1 : ℝ) := by
      calc gammaA k (m + 1)
          = ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1)) * gammaA k (m + 1) := by
            rw [hsign, one_mul]
        _ = (-1 : ℂ) ^ (m + 1) * ((-1 : ℂ) ^ (m + 1) * gammaA k (m + 1)) := by ring
        _ = (((-1 : ℝ) ^ (m + 1) : ℝ) : ℂ) *
              iteratedDeriv (m + 1) (fun s : ℂ ↦ asympAuxiliary s k) (1 : ℝ) := by
            rw [← h1]; push_cast; rfl
    rw [hgamma, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero,
      iteratedDeriv_asympAuxiliary_ofReal_im hk (m + 1) zero_lt_one, mul_zero]

/-! ### 4. Lemma `lem4`: Weighted Partial-Sum Asymptotics -/

private lemma hasDerivAt_rpow_mul_log_pow {u : ℝ} (m : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ ↦ y ^ u * (Real.log y) ^ m)
      (u * t ^ (u - 1) * (Real.log t) ^ m +
        (m : ℝ) * t ^ (u - 1) * (Real.log t) ^ (m - 1)) t := by
  have h1 := Real.hasDerivAt_rpow_const (p := u) (.inl ht.ne')
  have h2 := (Real.hasDerivAt_log ht.ne').pow m
  refine (h1.mul h2).congr_deriv ?_
  have hpow : t ^ u * t⁻¹ = t ^ (u - 1) := by
    rw [← div_eq_mul_inv, ← Real.rpow_sub_one ht.ne' u]
  calc u * t ^ (u - 1) * (Real.log t) ^ m +
        t ^ u * ((m : ℝ) * (Real.log t) ^ (m - 1) * t⁻¹)
      = u * t ^ (u - 1) * (Real.log t) ^ m +
          (m : ℝ) * (t ^ u * t⁻¹) * (Real.log t) ^ (m - 1) := by ring
    _ = u * t ^ (u - 1) * (Real.log t) ^ m +
          (m : ℝ) * t ^ (u - 1) * (Real.log t) ^ (m - 1) := by rw [hpow]

private lemma integrableOn_vDeriv_mul_asympError {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {u : ℝ}
    (hu : u < 0) :
    IntegrableOn
      (fun t : ℝ ↦
        (u * t ^ (u - 1) * (Real.log t) ^ m +
          (m : ℝ) * t ^ (u - 1) * (Real.log t) ^ (m - 1)) * asympError t k)
      (Set.Ioi 1) ∧
    -∫ t in Set.Ioi (1 : ℝ),
        (u * t ^ (u - 1) * (Real.log t) ^ m +
          (m : ℝ) * t ^ (u - 1) * (Real.log t) ^ (m - 1)) * asympError t k =
      (-1 : ℝ) ^ m * (iteratedDeriv m (fun s : ℂ ↦ asympAuxiliary s k) (-(u : ℂ))).re := by
  let s : ℂ := -(u : ℂ)
  have hs : 0 < s.re := by simpa [s] using neg_pos.mpr hu
  have hi0 := integrableOn_rpow_mul_log_pow_mul_asympError_Ioi hk m hs
  have hi1 := integrableOn_rpow_mul_log_pow_mul_asympError_Ioi hk (m - 1) hs
  let gC : ℝ → ℂ := fun t ↦
    if m = 0 then
      s * ((t : ℂ) ^ (-s - 1) * (Real.log t : ℂ) ^ m * (asympError t k : ℂ))
    else
      s * ((t : ℂ) ^ (-s - 1) * (Real.log t : ℂ) ^ m * (asympError t k : ℂ)) -
        (m : ℂ) * ((t : ℂ) ^ (-s - 1) * (Real.log t : ℂ) ^ (m - 1) * (asympError t k : ℂ))
  have hgC_int : IntegrableOn gC (Set.Ioi 1) := by
    by_cases hm : m = 0
    · have hsub : gC = fun t : ℝ ↦
          s * ((t : ℂ) ^ (-s - 1) * (Real.log t : ℂ) ^ m * (asympError t k : ℂ)) :=
        funext fun t ↦ by simp [gC, hm]
      rw [hsub]
      exact IntegrableOn.congr_fun (hi0.const_mul s) (fun _ _ ↦ rfl) measurableSet_Ioi
    · have hsub : gC = fun t : ℝ ↦
          s * ((t : ℂ) ^ (-s - 1) * (Real.log t : ℂ) ^ m * (asympError t k : ℂ)) -
            (m : ℂ) * ((t : ℂ) ^ (-s - 1) * (Real.log t : ℂ) ^ (m - 1) *
              (asympError t k : ℂ)) :=
        funext fun t ↦ by simp [gC, hm]
      rw [hsub]
      exact IntegrableOn.congr_fun ((hi0.const_mul s).sub (hi1.const_mul (m : ℂ)))
        (fun _ _ ↦ rfl) measurableSet_Ioi
  have hg_eq : ∀ t ∈ Set.Ioi (1 : ℝ),
      -(((u * t ^ (u - 1) * (Real.log t) ^ m +
          (m : ℝ) * t ^ (u - 1) * (Real.log t) ^ (m - 1)) * asympError t k : ℝ) : ℂ) =
        gC t := by
    intro t (ht : 1 < t)
    have hpow : (t : ℂ) ^ (-s - 1) = ((t ^ (u - 1) : ℝ) : ℂ) := by
      have hexp : -s - 1 = ((u - 1 : ℝ) : ℂ) := by dsimp [s]; push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow (zero_lt_one.trans ht).le]
    by_cases hm : m = 0
    · subst hm; simp only [gC, ↓reduceIte, hpow, CharP.cast_eq_zero, zero_mul, add_zero, pow_zero]
      dsimp [s]; push_cast; ring
    · simp only [gC, hm, ↓reduceIte, hpow]; dsimp [s]; push_cast; ring
  have hint_real : IntegrableOn
      (fun t : ℝ ↦
        (u * t ^ (u - 1) * (Real.log t) ^ m +
          (m : ℝ) * t ^ (u - 1) * (Real.log t) ^ (m - 1)) * asympError t k)
      (Set.Ioi 1) := by
    have hC' : IntegrableOn (fun t : ℝ ↦
        (((u * t ^ (u - 1) * (Real.log t) ^ m +
          (m : ℝ) * t ^ (u - 1) * (Real.log t) ^ (m - 1)) * asympError t k : ℝ) : ℂ))
        (Set.Ioi 1) := by
      refine hgC_int.neg.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.neg_apply]
      rw [← hg_eq t ht, neg_neg]
    exact Complex.reCLM.integrableOn_comp hC'
  refine ⟨hint_real, ?_⟩
  have hgC_val : ∫ t in Set.Ioi (1 : ℝ), gC t =
      (-1 : ℂ) ^ m * iteratedDeriv m (fun z : ℂ ↦ asympAuxiliary z k) s := by
    rw [mul_iteratedDeriv_asympAuxiliary hk m hs]
    by_cases hm : m = 0
    · subst hm; simp [gC, asympLogIntegral, integral_const_mul]
    · simp only [gC, hm, ↓reduceIte, asympLogIntegral]
      rw [integral_sub (hi0.const_mul s) (hi1.const_mul (m : ℂ)),
        integral_const_mul, integral_const_mul]
  have hcast :
      ∫ t in Set.Ioi (1 : ℝ),
          (((u * t ^ (u - 1) * (Real.log t) ^ m +
            (m : ℝ) * t ^ (u - 1) * (Real.log t) ^ (m - 1)) * asympError t k : ℝ) : ℂ) =
        ((∫ t in Set.Ioi (1 : ℝ),
            (u * t ^ (u - 1) * (Real.log t) ^ m +
              (m : ℝ) * t ^ (u - 1) * (Real.log t) ^ (m - 1)) * asympError t k : ℝ) : ℂ) := by
    simpa using (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (1 : ℝ)))
      (f := fun t : ℝ ↦ (u * t ^ (u - 1) * (Real.log t) ^ m +
        (m : ℝ) * t ^ (u - 1) * (Real.log t) ^ (m - 1)) * asympError t k))
  have hreal_cast :
      ((-∫ t in Set.Ioi (1 : ℝ),
          (u * t ^ (u - 1) * (Real.log t) ^ m +
            (m : ℝ) * t ^ (u - 1) * (Real.log t) ^ (m - 1)) * asympError t k : ℝ) : ℂ) =
        (-1 : ℂ) ^ m * iteratedDeriv m (fun z : ℂ ↦ asympAuxiliary z k) s := by
    rw [Complex.ofReal_neg, ← hcast, ← integral_neg,
      setIntegral_congr_fun measurableSet_Ioi hg_eq, hgC_val]
  have hre := congrArg Complex.re hreal_cast
  have him_pow : ((-1 : ℂ) ^ m).im = 0 := by
    rw [show (-1 : ℂ) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]
  have hre_pow : ((-1 : ℂ) ^ m).re = (-1 : ℝ) ^ m := by
    rw [show (-1 : ℂ) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [Complex.ofReal_re, Complex.mul_re, him_pow, zero_mul, sub_zero, hre_pow] at hre
  exact hre

private lemma isBigO_tail_integral_vDeriv_asympError {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {u : ℝ}
    (hu : u < 0) :
    (fun x : ℝ ↦
      ∫ t in Set.Ioi x,
        (u * t ^ (u - 1) * (Real.log t) ^ m +
          (m : ℝ) * t ^ (u - 1) * (Real.log t) ^ (m - 1)) * asympError t k)
      =O[atTop] (fun x : ℝ ↦ x ^ u * (Real.log x) ^ (m + 1)) := by
  let β : ℝ := -u
  have hβ : 0 < β := neg_pos.mpr hu
  obtain ⟨CE, hCE_pos, hCE_w⟩ := (lemma_lemAnk hk).exists_pos
  obtain ⟨RE, hRE⟩ := eventually_atTop.mp hCE_w.bound
  let T : ℝ := max (max 3 (Real.exp (2 * ((m : ℝ) + 1) / β))) RE
  have hlog3 : 1 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  let v' : ℝ → ℝ := fun t ↦
    u * t ^ (u - 1) * (Real.log t) ^ m + (m : ℝ) * t ^ (u - 1) * (Real.log t) ^ (m - 1)
  let H : ℝ → ℝ := fun t ↦ (2 / β) * (t ^ u * (Real.log t) ^ (m + 1))
  let H' : ℝ → ℝ := fun t ↦
    -2 * t ^ (u - 1) * (Real.log t) ^ (m + 1) +
      (2 * ((m : ℝ) + 1) / β) * t ^ (u - 1) * (Real.log t) ^ m
  have hH_deriv : ∀ t : ℝ, 1 < t → HasDerivAt H (H' t) t := fun t ht ↦ by
    refine ((hasDerivAt_rpow_mul_log_pow (u := u) (m + 1)
      (zero_lt_one.trans ht)).const_mul (2 / β)).congr_deriv ?_
    have huβ : (2 / β) * u = -2 := by dsimp [β]; field_simp [hu.ne]
    dsimp only [H']
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    calc (2 / β) * (u * t ^ (u - 1) * (Real.log t) ^ (m + 1) +
            ((m : ℝ) + 1) * t ^ (u - 1) * (Real.log t) ^ m)
        = ((2 / β) * u) * t ^ (u - 1) * (Real.log t) ^ (m + 1) +
            (2 * ((m : ℝ) + 1) / β) * t ^ (u - 1) * (Real.log t) ^ m := by ring
      _ = _ := by rw [huβ]
  have hH'_int1 : IntegrableOn (fun t : ℝ ↦ -H' t) (Set.Ioi 1) := by
    have ha := (integrableOn_rpow_mul_log_pow_Ioi (α := u - 1) (by linarith) (m + 1)).const_mul 2
    have hb := (integrableOn_rpow_mul_log_pow_Ioi (α := u - 1) (by linarith) m).const_mul
      (2 * ((m : ℝ) + 1) / β)
    exact IntegrableOn.congr_fun (ha.sub hb)
      (fun t _ ↦ by dsimp only [H', Pi.sub_apply]; ring) measurableSet_Ioi
  have hH_tend : Tendsto H atTop (𝓝 0) := by
    simpa [H] using (tendsto_rpow_mul_log_pow_atTop hu (m + 1)).const_mul (2 / β)
  let C : ℝ := 2 * (β + m) * CE / β
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max T 3)] with x hx
  have hxT : T ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 < x := by linarith
  have hlogx : 1 ≤ Real.log x := hlog3.trans (Real.log_le_log (by norm_num) hx3)
  have hx0 : 0 < x := by linarith
  have hxpow_nn : 0 ≤ x ^ u * (Real.log x) ^ (m + 1) :=
    mul_nonneg (Real.rpow_nonneg hx0.le _) (pow_nonneg (zero_le_one.trans hlogx) _)
  have hH'_intx : IntegrableOn (fun t : ℝ ↦ -H' t) (Set.Ioi x) :=
    hH'_int1.mono_set (Set.Ioi_subset_Ioi hx1.le)
  have hI_val : ∫ t in Set.Ioi x, (-H' t) = H x := by
    simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t ht ↦ (hH_deriv t (hx1.trans_le ht)).neg) hH'_intx hH_tend.neg
  have hint_t : IntegrableOn (fun t : ℝ ↦ v' t * asympError t k) (Set.Ioi x) :=
    (integrableOn_vDeriv_mul_asympError hk m hu).1.mono_set (Set.Ioi_subset_Ioi hx1.le)
  have hmono : ∫ t in Set.Ioi x, ‖v' t * asympError t k‖ ≤
      ∫ t in Set.Ioi x, ((β + m) * CE) * (-H' t) := by
    refine setIntegral_mono_on hint_t.norm (hH'_intx.const_mul _) measurableSet_Ioi fun t ht ↦ ?_
    have htT : T ≤ t := hxT.trans (le_of_lt ht)
    have ht3 : 3 ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans htT
    have htexp : Real.exp (2 * ((m : ℝ) + 1) / β) ≤ t :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans htT
    have ht0 : 0 < t := by linarith
    have hlogt : 1 ≤ Real.log t := hlog3.trans (Real.log_le_log (by norm_num) ht3)
    have hpow_nn : 0 ≤ t ^ (u - 1) := Real.rpow_nonneg ht0.le _
    have hlogm_nn : 0 ≤ (Real.log t) ^ m := pow_nonneg (zero_le_one.trans hlogt) m
    have hE_le : |asympError t k| ≤ CE * Real.log t := by
      have h := hRE t ((le_max_right _ _).trans htT)
      rwa [Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans hlogt)] at h
    have hv'_le : |v' t| ≤ (β + m) * (t ^ (u - 1) * (Real.log t) ^ m) := by
      have hlogm1 := pow_le_pow_right₀ hlogt (Nat.sub_le m 1)
      calc |v' t|
          ≤ |u * t ^ (u - 1) * (Real.log t) ^ m| +
              |(m : ℝ) * t ^ (u - 1) * (Real.log t) ^ (m - 1)| := abs_add_le _ _
        _ = β * (t ^ (u - 1) * (Real.log t) ^ m) +
              (m : ℝ) * (t ^ (u - 1) * (Real.log t) ^ (m - 1)) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_neg hu, abs_of_nonneg hpow_nn,
              abs_of_nonneg hlogm_nn, abs_of_nonneg (Nat.cast_nonneg m),
              abs_of_nonneg (pow_nonneg (zero_le_one.trans hlogt) _)]
            dsimp [β]; ring
        _ ≤ (β + m) * (t ^ (u - 1) * (Real.log t) ^ m) := by
            nlinarith [mul_nonneg (Nat.cast_nonneg m) hpow_nn]
    have hH'_le : t ^ (u - 1) * (Real.log t) ^ (m + 1) ≤ -H' t := by
      have hlog_ge : 2 * ((m : ℝ) + 1) / β ≤ Real.log t :=
        (Real.le_log_iff_exp_le ht0).mpr htexp
      have hmul : (2 * ((m : ℝ) + 1) / β) * t ^ (u - 1) * (Real.log t) ^ m ≤
          t ^ (u - 1) * (Real.log t) ^ (m + 1) := by
        rw [pow_succ]
        nlinarith [mul_nonneg hpow_nn hlogm_nn]
      dsimp only [H']; linarith
    calc ‖v' t * asympError t k‖
        = |v' t| * |asympError t k| := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ ((β + m) * (t ^ (u - 1) * (Real.log t) ^ m)) * (CE * Real.log t) :=
          mul_le_mul hv'_le hE_le (abs_nonneg _)
            (mul_nonneg (by positivity) (mul_nonneg hpow_nn hlogm_nn))
      _ = ((β + m) * CE) * (t ^ (u - 1) * (Real.log t) ^ (m + 1)) := by rw [pow_succ]; ring
      _ ≤ ((β + m) * CE) * (-H' t) :=
          mul_le_mul_of_nonneg_left hH'_le (mul_nonneg (by positivity) hCE_pos.le)
  calc ‖∫ t in Set.Ioi x, v' t * asympError t k‖
      ≤ ∫ t in Set.Ioi x, ‖v' t * asympError t k‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi x, ((β + m) * CE) * (-H' t) := hmono
    _ = ((β + m) * CE) * H x := by rw [integral_const_mul, hI_val]
    _ = C * ‖x ^ u * (Real.log x) ^ (m + 1)‖ := by
        rw [Real.norm_of_nonneg hxpow_nn]; dsimp only [C, H]; ring

/-- Lemma `lem4` (`C_H_Zeta.tex`, L1297–1313): for $k \ge 1$, $m \in \mathbb{N}$, and $u < 0$,
$$\sum_{n \le x} A_n(k) n^u \log^m n = \frac{1}{k}\int_1^x \left(t^u \log^{m+1} t
+ \gamma t^u \log^m t\right)\,dt + (-1)^m \mathrm{Re}\bigl(f^{(m)}(-u, k)\bigr)
+ \left(C_k + \frac{\gamma - 1}{k}\right) \mathbf{1}_{m=0} + O(x^u \log^{m+1} x).$$
-/
theorem lemma_lem4 {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {u : ℝ} (hu : u < 0) :
    (fun x : ℝ ↦
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, periodicHarmonic k n * (n : ℝ) ^ u * (Real.log n) ^ m) -
        ((1 / (k : ℝ)) * (∫ t in (1 : ℝ)..x,
            (t ^ u * (Real.log t) ^ (m + 1) +
              Real.eulerMascheroniConstant * t ^ u * (Real.log t) ^ m)) +
          (-1 : ℝ) ^ m * (iteratedDeriv m (fun s : ℂ ↦ asympAuxiliary s k) (-(u : ℂ))).re +
          (if m = 0 then asympConst k + (Real.eulerMascheroniConstant - 1) / k else 0)))
      =O[atTop] (fun x : ℝ ↦ x ^ u * (Real.log x) ^ (m + 1)) := by
  let v : ℝ → ℝ := fun t ↦ t ^ u * (Real.log t) ^ m
  let v' : ℝ → ℝ := fun t ↦
    u * t ^ (u - 1) * (Real.log t) ^ m + (m : ℝ) * t ^ (u - 1) * (Real.log t) ^ (m - 1)
  let M : ℝ → ℝ := fun t ↦
    t / k * Real.log t + t / k * (Real.eulerMascheroniConstant - 1) + asympConst k
  let M' : ℝ → ℝ := fun t ↦ (Real.log t + Real.eulerMascheroniConstant) / k
  have hv_cont : ContinuousOn v (Set.Ioi 0) := fun t ht ↦
    ((Real.continuousAt_rpow_const t u (.inl ht.ne')).mul
      ((Real.continuousAt_log ht.ne').pow m)).continuousWithinAt
  have hv'_cont : ContinuousOn v' (Set.Ioi 0) := fun t ht ↦
    (((continuousAt_const.mul (Real.continuousAt_rpow_const t (u - 1) (.inl ht.ne'))).mul
      ((Real.continuousAt_log ht.ne').pow m)).add
      ((continuousAt_const.mul (Real.continuousAt_rpow_const t (u - 1) (.inl ht.ne'))).mul
        ((Real.continuousAt_log ht.ne').pow (m - 1)))).continuousWithinAt
  have hM_cont : ContinuousOn M (Set.Ioi 0) := fun t ht ↦
    (((continuousAt_id.div_const (k : ℝ)).mul (Real.continuousAt_log ht.ne')).add
      ((continuousAt_id.div_const (k : ℝ)).mul continuousAt_const)).add
      continuousAt_const |>.continuousWithinAt
  have hM_deriv : ∀ t : ℝ, 0 < t → HasDerivAt M (M' t) t := fun t ht ↦ by
    have htlog : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log t + 1) t := by
      refine ((hasDerivAt_id' t).mul (Real.hasDerivAt_log ht.ne')).congr_deriv ?_
      rw [one_mul, mul_inv_cancel₀ ht.ne', add_comm]
    have hM1 : HasDerivAt (fun y : ℝ ↦ y / k * Real.log y) ((Real.log t + 1) / k) t := by
      have heq : (fun y : ℝ ↦ y / k * Real.log y) = fun y ↦ (1 / k) * (y * Real.log y) :=
        funext fun y ↦ by ring
      rw [heq]; simpa [div_eq_mul_inv, mul_comm] using htlog.const_mul (1 / (k : ℝ))
    have hM2 : HasDerivAt (fun y : ℝ ↦ y / k * (Real.eulerMascheroniConstant - 1))
        ((Real.eulerMascheroniConstant - 1) / k) t := by
      have heq : (fun y : ℝ ↦ y / k * (Real.eulerMascheroniConstant - 1)) =
          fun y ↦ y * ((Real.eulerMascheroniConstant - 1) / k) := funext fun y ↦ by ring
      rw [heq]; simpa using (hasDerivAt_id' t).mul_const ((Real.eulerMascheroniConstant - 1) / k)
    refine ((hM1.add hM2).add_const (asympConst k)).congr_deriv ?_
    dsimp only [M']; ring
  have hdecomp : ∀ x : ℝ, 1 ≤ x →
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, periodicHarmonic k n * (n : ℝ) ^ u * (Real.log n) ^ m) -
        ((1 / (k : ℝ)) * (∫ t in (1 : ℝ)..x,
            (t ^ u * (Real.log t) ^ (m + 1) +
              Real.eulerMascheroniConstant * t ^ u * (Real.log t) ^ m)) +
          (-1 : ℝ) ^ m * (iteratedDeriv m (fun s : ℂ ↦ asympAuxiliary s k) (-(u : ℂ))).re +
          (if m = 0 then asympConst k + (Real.eulerMascheroniConstant - 1) / k else 0)) =
        v x * asympError x k + ∫ t in Set.Ioi x, v' t * asympError t k := by
    intro x hx
    have hv_diff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ v t := fun t ht ↦
      (hasDerivAt_rpow_mul_log_pow (u := u) m (zero_lt_one.trans_le ht.1)).differentiableAt
    have hv'_Icc : ContinuousOn v' (Set.Icc 1 x) :=
      hv'_cont.mono fun t ht ↦ zero_lt_one.trans_le ht.1
    have hM_Icc : ContinuousOn M (Set.Icc 1 x) :=
      hM_cont.mono fun t ht ↦ zero_lt_one.trans_le ht.1
    have hv_Icc : ContinuousOn v (Set.Icc 1 x) :=
      hv_cont.mono fun t ht ↦ zero_lt_one.trans_le ht.1
    have huIcc : Set.uIcc 1 x = Set.Icc 1 x := Set.uIcc_of_le hx
    have hv_int : IntegrableOn (deriv v) (Set.Icc (1 : ℝ) x) :=
      hv'_Icc.integrableOn_Icc.congr_fun
        (fun t ht ↦ (hasDerivAt_rpow_mul_log_pow m (zero_lt_one.trans_le ht.1)).deriv.symm)
        measurableSet_Icc
    have habel := abel_summation_formula_one_real (periodicHarmonic k) v
      (periodicHarmonic_zero k) x hv_diff hv_int
    have hsum_eq :
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, periodicHarmonic k n * v n =
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            periodicHarmonic k n * (n : ℝ) ^ u * (Real.log n) ^ m :=
      Finset.sum_congr rfl fun n _ ↦ by dsimp only [v]; ring
    have hS_eq : ∀ t : ℝ, ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n = M t + asympError t k :=
      fun t ↦ by rw [asympError_def]; dsimp only [M]; ring
    have hint_vM : IntervalIntegrable (fun t : ℝ ↦ v' t * M t) volume 1 x :=
      (huIcc ▸ (hv'_Icc.mul hM_Icc)).intervalIntegrable
    have hint_vE_Ioi : IntegrableOn (fun t : ℝ ↦ v' t * asympError t k) (Set.Ioi 1) :=
      (integrableOn_vDeriv_mul_asympError hk m hu).1
    have hint_vE_Ioc : IntegrableOn (fun t : ℝ ↦ v' t * asympError t k) (Set.Ioc 1 x) :=
      hint_vE_Ioi.mono_set Set.Ioc_subset_Ioi_self
    have hint_split :
        ∫ t in Set.Ioc (1 : ℝ) x, deriv v t * (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n) =
          (∫ t in (1 : ℝ)..x, v' t * M t) + ∫ t in Set.Ioc (1 : ℝ) x, v' t * asympError t k := by
      have hcongr1 :
          ∫ t in Set.Ioc (1 : ℝ) x, deriv v t * (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, periodicHarmonic k n) =
            ∫ t in Set.Ioc (1 : ℝ) x, (v' t * M t + v' t * asympError t k) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [(hasDerivAt_rpow_mul_log_pow m (zero_lt_one.trans ht.1)).deriv, hS_eq t, mul_add]
      rw [hcongr1, integral_add (intervalIntegrable_iff_integrableOn_Ioc_of_le hx |>.mp hint_vM)
        hint_vE_Ioc, intervalIntegral.integral_of_le hx]
    have hibp : ∫ t in (1 : ℝ)..x, v' t * M t =
        v x * M x - v 1 * M 1 - ∫ t in (1 : ℝ)..x, v t * M' t := by
      have hM'_int : IntervalIntegrable M' volume 1 x := by
        have hc : ContinuousOn M' (Set.Icc 1 x) := fun t ht ↦
          (((Real.continuousAt_log (zero_lt_one.trans_le ht.1).ne').add
            continuousAt_const).div_const (k : ℝ)).continuousWithinAt
        exact (huIcc ▸ hc).intervalIntegrable
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (huIcc ▸ hv_Icc) (huIcc ▸ hM_Icc)
        (fun t ht ↦ hasDerivAt_rpow_mul_log_pow m
          (by rw [min_eq_left hx] at ht; exact zero_lt_one.trans ht.1))
        (fun t ht ↦ hM_deriv t
          (by rw [min_eq_left hx] at ht; exact zero_lt_one.trans ht.1))
        (huIcc ▸ hv'_Icc).intervalIntegrable
        hM'_int
      linarith
    have hint_M' : ∫ t in (1 : ℝ)..x, v t * M' t =
        (1 / (k : ℝ)) * ∫ t in (1 : ℝ)..x,
          (t ^ u * (Real.log t) ^ (m + 1) +
            Real.eulerMascheroniConstant * t ^ u * (Real.log t) ^ m) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [v, M']; rw [pow_succ]; ring
    have hv1M1 : v 1 * M 1 =
        if m = 0 then asympConst k + (Real.eulerMascheroniConstant - 1) / k else 0 := by
      dsimp only [v, M]; rw [Real.one_rpow, Real.log_one]
      cases m with
      | zero => simp [div_eq_mul_inv]; ring
      | succ m => simp
    have hE_split : ∫ t in Set.Ioi (1 : ℝ), v' t * asympError t k =
        (∫ t in Set.Ioc (1 : ℝ) x, v' t * asympError t k) +
          ∫ t in Set.Ioi x, v' t * asympError t k := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hx]
      exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        hint_vE_Ioc (hint_vE_Ioi.mono_set (Set.Ioi_subset_Ioi hx))
    have hE_val := (integrableOn_vDeriv_mul_asympError hk m hu).2
    change -∫ t in Set.Ioi (1 : ℝ), v' t * asympError t k = _ at hE_val
    rw [hsum_eq, hS_eq x, mul_add, hint_split, hibp, hint_M', hv1M1] at habel
    linarith
  have hpiece1 : (fun x : ℝ ↦ v x * asympError x k) =O[atTop]
      (fun x : ℝ ↦ x ^ u * (Real.log x) ^ (m + 1)) := by
    refine ((Asymptotics.isBigO_refl v atTop).mul (lemma_lemAnk hk)).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
    dsimp only [v]; rw [pow_succ]; ring
  refine (hpiece1.add (isBigO_tail_integral_vDeriv_asympError hk m hu)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (hdecomp x hx).symm

/-- Complex-valued version of Lemma `lem4` (`C_H_Zeta.tex`, L1297–1313). -/
theorem lemma_lem4_complex {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {u : ℝ} (hu : u < 0) :
    (fun x : ℝ ↦
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (periodicHarmonic k n : ℂ) * (n : ℂ) ^ (u : ℂ) * (Real.log n : ℂ) ^ m) -
        ((1 / (k : ℂ)) * (∫ t in (1 : ℝ)..x,
            ((t : ℂ) ^ (u : ℂ) * (Real.log t : ℂ) ^ (m + 1) +
              (Real.eulerMascheroniConstant : ℂ) * (t : ℂ) ^ (u : ℂ) * (Real.log t : ℂ) ^ m)) +
          (-1 : ℂ) ^ m * iteratedDeriv m (fun s : ℂ ↦ asympAuxiliary s k) (-(u : ℂ)) +
          (if m = 0 then (asympConst k : ℂ) + ((Real.eulerMascheroniConstant : ℂ) - 1) / k
           else 0)))
      =O[atTop] (fun x : ℝ ↦ x ^ u * (Real.log x) ^ (m + 1)) := by
  have him : (iteratedDeriv m (fun s : ℂ ↦ asympAuxiliary s k) (-(u : ℂ))).im = 0 := by
    simpa [Complex.ofReal_neg] using
      iteratedDeriv_asympAuxiliary_ofReal_im hk m (neg_pos.mpr hu)
  have hderiv_eq :
      iteratedDeriv m (fun s : ℂ ↦ asympAuxiliary s k) (-(u : ℂ)) =
        (((iteratedDeriv m (fun s : ℂ ↦ asympAuxiliary s k) (-(u : ℂ))).re : ℝ) : ℂ) :=
    Complex.ext rfl him
  have hnorm : (fun x : ℝ ↦
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, periodicHarmonic k n * (n : ℝ) ^ u * (Real.log n) ^ m -
          ((1 / (k : ℝ)) * (∫ t in (1 : ℝ)..x,
              (t ^ u * (Real.log t) ^ (m + 1) +
                Real.eulerMascheroniConstant * t ^ u * (Real.log t) ^ m)) +
            (-1 : ℝ) ^ m *
              (iteratedDeriv m (fun s : ℂ ↦ asympAuxiliary s k) (-(u : ℂ))).re +
            (if m = 0 then asympConst k + (Real.eulerMascheroniConstant - 1) / k else 0)) : ℝ) :
        ℂ))
      =O[atTop] (fun x : ℝ ↦ x ^ u * (Real.log x) ^ (m + 1)) :=
    (Asymptotics.IsBigO.of_bound 1
      (Eventually.of_forall fun x ↦ by rw [one_mul, Complex.norm_real])).trans
      (lemma_lem4 hk m hu)
  refine hnorm.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hcongr :
      ∫ t in (1 : ℝ)..x,
          ((t : ℂ) ^ (u : ℂ) * (Real.log t : ℂ) ^ (m + 1) +
            (Real.eulerMascheroniConstant : ℂ) * (t : ℂ) ^ (u : ℂ) * (Real.log t : ℂ) ^ m) =
        ∫ t in (1 : ℝ)..x,
          (((t ^ u * (Real.log t) ^ (m + 1) +
              Real.eulerMascheroniConstant * t ^ u * (Real.log t) ^ m : ℝ)) : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    rw [← Complex.ofReal_cpow (zero_lt_one.trans_le ht.1).le]
    push_cast; rfl
  have hcast_int :
      (∫ t in (1 : ℝ)..x,
          (((t ^ u * (Real.log t) ^ (m + 1) +
              Real.eulerMascheroniConstant * t ^ u * (Real.log t) ^ m : ℝ)) : ℂ)) =
        (((∫ t in (1 : ℝ)..x,
            (t ^ u * (Real.log t) ^ (m + 1) +
              Real.eulerMascheroniConstant * t ^ u * (Real.log t) ^ m) : ℝ)) : ℂ) := by
    rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
    simpa using (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioc 1 x))
      (f := fun t : ℝ ↦ t ^ u * (Real.log t) ^ (m + 1) +
        Real.eulerMascheroniConstant * t ^ u * (Real.log t) ^ m))
  have hsum_cast :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (periodicHarmonic k n : ℂ) * (n : ℂ) ^ (u : ℂ) * (Real.log n : ℂ) ^ m) =
        (((∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            periodicHarmonic k n * (n : ℝ) ^ u * (Real.log n) ^ m : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast; rfl
  rw [hsum_cast, hcongr, hcast_int, hderiv_eq]
  cases m with
  | zero => simp
  | succ m => simp

/-! ### 5. Theorem `mteo2`: Limit Formula for $\gamma_{A(k)}(m)$ -/

/-- Real-valued limit representation for $\gamma_{A(k)}(m)$ (`Theorem mteo2`,
`C_H_Zeta.tex`, Eq. `lim`): for $k \ge 1$ and $m \in \mathbb{N}$,
$$\lim_{x \to \infty} \left(\sum_{n=1}^{\lfloor x \rfloor} \frac{A_n(k) \log^m n}{n}
- \frac{1}{k}\frac{\log^{m+2} x}{m+2} - \frac{\gamma}{k}\frac{\log^{m+1} x}{m+1}\right)
= \mathrm{Re}\bigl(\gamma_{A(k)}(m)\bigr).$$
-/
theorem theorem_mteo2_real {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    Tendsto
      (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, periodicHarmonic k n * (Real.log n) ^ m / (n : ℝ)) -
          (1 / (k : ℝ)) * ((Real.log x) ^ (m + 2) / ((m : ℝ) + 2)) -
          (Real.eulerMascheroniConstant / (k : ℝ)) *
            ((Real.log x) ^ (m + 1) / ((m : ℝ) + 1)))
      atTop (𝓝 (gammaA k m).re) := by
  have hdiff0 := (lemma_lem4 hk m (u := -1) (by norm_num : (-1 : ℝ) < 0)).trans_tendsto
    (tendsto_rpow_mul_log_pow_atTop (by norm_num) (m + 1))
  have hconst_eq :
      (-1 : ℝ) ^ m * (iteratedDeriv m (fun s : ℂ ↦ asympAuxiliary s k) (-((-1 : ℝ) : ℂ))).re +
        (if m = 0 then asympConst k + (Real.eulerMascheroniConstant - 1) / k else 0) =
        (gammaA k m).re := by
    rw [← Complex.ofReal_neg, neg_neg, Complex.ofReal_one]
    cases m with
    | zero =>
      have h1 := congrArg Complex.re (asympAuxiliary_one hk)
      have hre : ((1 - (Real.eulerMascheroniConstant : ℂ)) / (k : ℂ)).re =
          (1 - Real.eulerMascheroniConstant) / (k : ℝ) := by
        rw [show (1 - (Real.eulerMascheroniConstant : ℂ)) / (k : ℂ) =
            (((1 - Real.eulerMascheroniConstant) / (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_re]
      simp only [pow_zero, one_mul, ↓reduceIte, iteratedDeriv_zero, Complex.add_re,
        Complex.sub_re, Complex.ofReal_re] at h1 ⊢
      rw [h1, hre]; ring
    | succ m =>
      have h1 := congrArg Complex.re (iteratedDeriv_asympAuxiliary_one hk (Nat.succ_pos m))
      have hpow : (-1 : ℂ) ^ (m + 1) * gammaA k (m + 1) =
          (((-1 : ℝ) ^ (m + 1) : ℝ) : ℂ) * gammaA k (m + 1) := by push_cast; rfl
      rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
      simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, h1, ← mul_assoc, ← mul_pow, neg_one_mul,
        neg_neg, one_pow, one_mul]
  have hev :
      (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, periodicHarmonic k n * (Real.log n) ^ m / (n : ℝ)) -
          (1 / (k : ℝ)) * ((Real.log x) ^ (m + 2) / ((m : ℝ) + 2)) -
          (Real.eulerMascheroniConstant / (k : ℝ)) *
            ((Real.log x) ^ (m + 1) / ((m : ℝ) + 1)) -
          (gammaA k m).re) =ᶠ[atTop]
      (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, periodicHarmonic k n * (n : ℝ) ^ (-1 : ℝ) * (Real.log n) ^ m) -
          ((1 / (k : ℝ)) * (∫ t in (1 : ℝ)..x,
              (t ^ (-1 : ℝ) * (Real.log t) ^ (m + 1) +
                Real.eulerMascheroniConstant * t ^ (-1 : ℝ) * (Real.log t) ^ m)) +
            (-1 : ℝ) ^ m *
              (iteratedDeriv m (fun s : ℂ ↦ asympAuxiliary s k) (-((-1 : ℝ) : ℂ))).re +
            (if m = 0 then asympConst k + (Real.eulerMascheroniConstant - 1) / k else 0))) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hsum_eq :
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, periodicHarmonic k n * (Real.log n) ^ m / (n : ℝ) =
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            periodicHarmonic k n * (n : ℝ) ^ (-1 : ℝ) * (Real.log n) ^ m :=
      Finset.sum_congr rfl fun n _ ↦ by rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
    let G : ℝ → ℝ := fun t ↦
      (Real.log t) ^ (m + 2) / ((m : ℝ) + 2) +
        Real.eulerMascheroniConstant * ((Real.log t) ^ (m + 1) / ((m : ℝ) + 1))
    have hG_deriv : ∀ t ∈ Set.uIcc 1 x,
        HasDerivAt G
          (t ^ (-1 : ℝ) * (Real.log t) ^ (m + 1) +
            Real.eulerMascheroniConstant * t ^ (-1 : ℝ) * (Real.log t) ^ m) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hx] at ht
      have hlog := Real.hasDerivAt_log (zero_lt_one.trans_le ht.1).ne'
      have h1 : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ (m + 2) / ((m : ℝ) + 2))
          (t ^ (-1 : ℝ) * (Real.log t) ^ (m + 1)) t := by
        refine ((hlog.pow (m + 2)).div_const ((m : ℝ) + 2)).congr_deriv ?_
        have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
        rw [Real.rpow_neg_one, show m + 2 - 1 = m + 1 by omega]
        push_cast; field_simp [hm2]
      have h2 : HasDerivAt
          (fun y : ℝ ↦ Real.eulerMascheroniConstant * ((Real.log y) ^ (m + 1) / ((m : ℝ) + 1)))
          (Real.eulerMascheroniConstant * t ^ (-1 : ℝ) * (Real.log t) ^ m) t := by
        refine (((hlog.pow (m + 1)).div_const ((m : ℝ) + 1)).const_mul
          Real.eulerMascheroniConstant).congr_deriv ?_
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        rw [Real.rpow_neg_one, Nat.add_sub_cancel]
        push_cast; field_simp [hm1]
      exact h1.add h2
    have hc : ContinuousOn (fun t : ℝ ↦
        t ^ (-1 : ℝ) * (Real.log t) ^ (m + 1) +
          Real.eulerMascheroniConstant * t ^ (-1 : ℝ) * (Real.log t) ^ m) (Set.uIcc 1 x) := by
      rw [Set.uIcc_of_le hx]
      intro t ht
      have ht0 := zero_lt_one.trans_le ht.1
      exact (((Real.continuousAt_rpow_const t (-1) (.inl ht0.ne')).mul
        ((Real.continuousAt_log ht0.ne').pow (m + 1))).add
        ((continuousAt_const.mul (Real.continuousAt_rpow_const t (-1) (.inl ht0.ne'))).mul
          ((Real.continuousAt_log ht0.ne').pow m))).continuousWithinAt
    have hint_eq : ∫ t in (1 : ℝ)..x,
        (t ^ (-1 : ℝ) * (Real.log t) ^ (m + 1) +
          Real.eulerMascheroniConstant * t ^ (-1 : ℝ) * (Real.log t) ^ m) = G x := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hc.intervalIntegrable
      have hG1 : G 1 = 0 := by simp [G]
      rw [hftc, hG1, sub_zero]
    rw [hsum_eq, hint_eq, ← hconst_eq]
    dsimp only [G]; ring
  simpa using (hdiff0.congr' hev.symm).add_const (gammaA k m).re

/-- Limit representation for $\gamma_{A(k)}(m)$ (`Theorem mteo2`, `C_H_Zeta.tex`, Eq. `lim`):
for $k \ge 1$ and $m \in \mathbb{N}$,
$$\lim_{x \to \infty} \left(\sum_{n=1}^{\lfloor x \rfloor} \frac{A_n(k) \log^m n}{n}
- \frac{1}{k}\frac{\log^{m+2} x}{m+2} - \frac{\gamma}{k}\frac{\log^{m+1} x}{m+1}\right)
= \gamma_{A(k)}(m).$$
-/
theorem theorem_mteo2 {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    Tendsto
      (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (periodicHarmonic k n : ℂ) * (Complex.log (n : ℂ)) ^ m / (n : ℂ)) -
          (1 / (k : ℂ)) * ((Complex.log (x : ℂ)) ^ (m + 2) / ((m : ℂ) + 2)) -
          ((Real.eulerMascheroniConstant : ℂ) / (k : ℂ)) *
            ((Complex.log (x : ℂ)) ^ (m + 1) / ((m : ℂ) + 1)))
      atTop (𝓝 (gammaA k m)) := by
  have hreal := (Complex.continuous_ofReal.tendsto (gammaA k m).re).comp (theorem_mteo2_real hk m)
  rw [show (((gammaA k m).re : ℝ) : ℂ) = gammaA k m from
    Complex.ext rfl (gammaA_im_eq_zero hk m).symm] at hreal
  refine hreal.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hsum :
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          periodicHarmonic k n * (Real.log n) ^ m / (n : ℝ) : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (periodicHarmonic k n : ℂ) * (Complex.log (n : ℂ)) ^ m / (n : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast; rfl
  simp only [Function.comp_apply]
  rw [Complex.ofReal_sub, Complex.ofReal_sub, hsum]
  push_cast
  rw [Complex.ofReal_log (zero_le_one.trans hx)]

end Papers.arxiv_2403_07123
