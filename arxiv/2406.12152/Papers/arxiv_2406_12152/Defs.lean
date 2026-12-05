module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonatan Gomez, "On the Stieltjes
   Approximation Error to the Logarithmic Integral", arXiv:2406.12152 (v4),
   https://arxiv.org/abs/2406.12152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic

/-!
# Stieltjes Approximation to the Logarithmic Integral: Core Definitions and Integral Identities

This module formalizes the core definitions and foundational integral representations for the
Stieltjes--van Boven and pure Stieltjes asymptotic approximations to the Cauchy principal-value
logarithmic integral $\mathrm{li}(x)$ (`Real.pvLogIntegral`) (`arXiv:2406.12152v4`):

- **Truncated logarithmic integral (`logIntegralTrunc`, `logIntegralTruncError`)**:
  the $n$-term asymptotic partial sum $\mathrm{li}_n(x) = \frac{x}{\log x} \sum_{k=0}^{n-1}
  \frac{k!}{(\log x)^k}$, repeated integration by parts on $(0, 1)$ and in difference form on
  $(1, \infty)$, and divergence of the symmetric Cauchy principal value of $\int_0^e
  (\log t)^{-2}\,dt$ at the interior pole $t = 1$.
- **Pure Stieltjes and Stieltjes--van Boven approximations and errors (`pureStieltjesLogIntegral`,
  `pureStieltjesApproxError`, `stieltjesLogIntegral`, `stieltjesApproxError`,
  `stieltjesSeqError`)**: the pure Stieltjes truncation $\mathrm{li}_S(x) =
  \mathrm{li}_{\lfloor \log x \rfloor_+}(x)$ and error $\varepsilon_S(x)$, the fractional-remainder
  Stieltjes--van Boven formula $\mathrm{li}_*(x)$ with optimal truncation index
  $n^* = \lfloor \log x \rfloor_+$, its continuous error $\varepsilon(x) = \mathrm{li}_*(x) -
  \mathrm{li}(x)$, its discrete sampling $\varepsilon_k = \varepsilon(e^k)$ at exponential nodes,
  and the lower correction sequence $h_n$ (`stieltjesLowerCorr`).
- **Stieltjes partial error and kernel (`stieltjesCeilIndex`, `stieltjesPartialError`,
  `stieltjesKernel`, `stieltjesPartialSeqError`)**: the ceiling index
  $n_x = \lceil \log x \rceil - 1$, the local increment $\Delta(x)$ on $(e^n, e^{n+1}]$, the
  nonnegative kernel $f_n(u) = \frac{u(1 - u) e^{n + u} n!}{(n + u)^{n + 2}}$, and the change of
  variables identities $\Delta(x) = \int_0^{\log x - n} f_n(u)\,du$ and
  $\Delta_k = \int_0^1 f_{k-1}(u)\,du$.
- **Auxiliary integral and closed-form bound functions (`stieltjesAuxIntegral`,
  `stieltjesSimpleLower`, `stieltjesSimpleUpper`, `stieltjesKappaLower`,
  `stieltjesKappaUpper`)**: the Stirling-reduced auxiliary integral $F(k)$ and explicit
  closed-form lower and upper bound sequences for $\Delta_k$ and $\varepsilon_n$.

## Main declarations

- `logIntegralTrunc`, `logIntegralTrunc_zero`, `logIntegralTrunc_succ`, `logIntegralTruncError`:
  $n$-term truncated logarithmic integral $\mathrm{li}_n(x)$ and truncation error
  $\mathrm{li}_n(x) - \mathrm{li}(x)$.
- `pvLogIntegral_eq_logIntegralTrunc_add_integral`, `abs_logIntegralTruncError_eq_abs_integral`,
  `pvLogIntegral_sub_eq_logIntegralTrunc_sub_add_integral`,
  `tendsto_cauchyPV_inv_log_sq_exp_one_atTop`: integration-by-parts remainder identities on
  $(0, 1)$ and $(1, \infty)$ and principal-value divergence across $t = 1$.
- `pureStieltjesLogIntegral`, `pureStieltjesApproxError`, `stieltjesSeqError_eq_pureStieltjes`:
  pure Stieltjes approximation $\mathrm{li}_S(x)$, pure Stieltjes error $\varepsilon_S(x)$, and
  coincidence $\varepsilon_n = \varepsilon(e^n) = \varepsilon_S(e^n)$.
- `stieltjesLogIntegral`, `stieltjesLogIntegral_eq_add_sum`, `natFloor_log_eq_intFloor`,
  `stieltjesLogIntegral_exp_nat`, `stieltjesLogIntegral_exp_one`: Stieltjes--van Boven
  approximation $\mathrm{li}_*(x)$ and its evaluation at $x = e^k$.
- `stieltjesApproxError`, `stieltjesSeqError`, `stieltjesSeqError_apply`,
  `stieltjesSeqError_one`, `stieltjesLowerCorr`, `stieltjesLowerCorr_pos`,
  `stieltjesLowerCorr_lt_main`: continuous and discrete Stieltjes approximation errors
  $\varepsilon(x)$ and $\varepsilon_k$, and the lower correction $h_n$.
- `stieltjesCeilIndex`, `stieltjesCeilIndex_cast_int`, `one_le_stieltjesCeilIndex`,
  `stieltjesCeilIndex_eq_of_mem_Ioc`, `stieltjesCeilIndex_exp_nat_succ`,
  `mem_Ioc_exp_stieltjesCeilIndex`: ceiling index $n_x = \lceil \log x \rceil - 1$ and
  dyadic-exponential interval membership.
- `stieltjesPartialError`, `stieltjesKernel`, `stieltjesKernel_zero`, `stieltjesKernel_one`,
  `stieltjesKernel_pos`, `stieltjesKernel_nonneg`, `continuousOn_stieltjesKernel`,
  `stieltjesPartialSeqError`, `stieltjesPartialSeqError_apply`,
  `stieltjesPartialError_eq_integral_kernel`, `stieltjesPartialSeqError_eq_integral_kernel`,
  `stieltjesPartialSeqError_succ_eq_integral_kernel`: partial error $\Delta(x)$, discrete
  increment $\Delta_k$, kernel $f_n(u)$, and kernel integral representations.
- `stieltjesAuxIntegral`, `stieltjesSimpleLower`, `stieltjesSimpleUpper`,
  `stieltjesKappaLower`, `stieltjesKappaUpper`: auxiliary integral $F(k)$ and closed-form
  bound functions.

## Source correspondence

- `section1.tex` (Section 1):
  - $\mathrm{li}(x)$: `Real.pvLogIntegral` (imported from
    `PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic`).
  - $\mathrm{li}_m(x)$: `logIntegralTrunc`, `logIntegralTrunc_zero`,
    `logIntegralTrunc_succ`.
  - $\mathrm{li}_S(x)$, $\varepsilon_S(x)$: `pureStieltjesLogIntegral`,
    `pureStieltjesApproxError`.
  - $\mathrm{li}_*(x)$, $\varepsilon(x)$: `stieltjesLogIntegral`,
    `stieltjesApproxError`.
- `section2.tex` (Section 2):
  - `\label{eq:discrete_coincidence}`: `stieltjesSeqError`,
    `stieltjesSeqError_eq_pureStieltjes`.
  - `\label{thm:varepsilon_n}` (`\label{eq:hn_definition}` in `section6.tex`):
    `stieltjesLowerCorr`, `stieltjesLowerCorr_pos`, `stieltjesLowerCorr_lt_main`.
- `section3.tex` (Section 3):
  - `\label{eq:partial_error_def}`: `stieltjesCeilIndex`, `stieltjesPartialError`.
  - `\label{lem:Delta(x)inu}`:
    `stieltjesKernel`, `stieltjesPartialError_eq_integral_kernel`,
    `stieltjesPartialSeqError`, `stieltjesPartialSeqError_eq_integral_kernel`,
    `stieltjesPartialSeqError_succ_eq_integral_kernel`.
- `section4.tex`–`section5.tex`: auxiliary quantities `stieltjesAuxIntegral`,
  `stieltjesSimpleLower`, `stieltjesSimpleUpper`, `stieltjesKappaLower`,
  `stieltjesKappaUpper`.
-/

public section

namespace Papers.arxiv_2406_12152

open Filter MeasureTheory Real Set
open scoped Topology

/-! ### 1. Truncated logarithmic integral -/

/-- The $n$-term truncated asymptotic expansion of the logarithmic integral,
$\mathrm{li}_n(x) = \frac{x}{\log x} \sum_{k=0}^{n-1} \frac{k!}{(\log x)^k}$. -/
noncomputable def logIntegralTrunc (n : ℕ) (x : ℝ) : ℝ :=
  x / log x * ∑ k ∈ Finset.range n, (k.factorial : ℝ) / (log x) ^ k

/-- Definitional unfolding lemma for `logIntegralTrunc`. -/
theorem logIntegralTrunc_def (n : ℕ) (x : ℝ) :
    logIntegralTrunc n x = x / log x * ∑ k ∈ Finset.range n, (k.factorial : ℝ) / (log x) ^ k := by
  rfl

/-- At truncation order $0$, `logIntegralTrunc 0 x = 0`. -/
@[simp, grind =]
theorem logIntegralTrunc_zero (x : ℝ) : logIntegralTrunc 0 x = 0 := by
  simp [logIntegralTrunc_def]

/-- One-step recurrence for `logIntegralTrunc` adding the $n$-th asymptotic term. -/
theorem logIntegralTrunc_succ (n : ℕ) (x : ℝ) :
    logIntegralTrunc (n + 1) x =
      logIntegralTrunc n x + x * (n.factorial : ℝ) / (log x) ^ (n + 1) := by
  rw [logIntegralTrunc_def, Finset.sum_range_succ, mul_add, ← logIntegralTrunc_def,
    div_mul_div_comm, mul_comm (log x), ← pow_succ]

/-- Signed approximation error $\varepsilon_n(x) = \mathrm{li}_n(x) - \mathrm{li}(x)$ of the
$n$-term truncated logarithmic integral relative to `Real.pvLogIntegral`. -/
noncomputable def logIntegralTruncError (n : ℕ) (x : ℝ) : ℝ :=
  logIntegralTrunc n x - pvLogIntegral x

/-- Definitional unfolding lemma for `logIntegralTruncError`. -/
theorem logIntegralTruncError_def (n : ℕ) (x : ℝ) :
    logIntegralTruncError n x = logIntegralTrunc n x - pvLogIntegral x := by
  rfl

private lemma intervalIntegrable_factorial_div_log_pow_zero {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (n m : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ (n.factorial : ℝ) / (log t) ^ m) volume 0 x := by
  have hinv : IntervalIntegrable (fun t : ℝ ↦ ((log t) ^ m)⁻¹) volume 0 x := by
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · exact IntervalIntegrable.refl
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx_pos.le]
      have hlogx : log x < 0 := log_neg hx_pos hx1
      refine (integrableOn_const (C := ((-log x) ^ m)⁻¹) (hs := measure_Ioo_lt_top.ne)).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hlogt : log t < 0 := log_neg ht.1 (ht.2.trans hx1)
      have hle : -log x ≤ -log t := neg_le_neg (log_le_log ht.1 ht.2.le)
      rw [Real.norm_eq_abs, abs_inv, abs_pow, abs_of_neg hlogt]
      exact inv_anti₀ (pow_pos (neg_pos.mpr hlogx) m)
        (pow_le_pow_left₀ (neg_pos.mpr hlogx).le hle m)
  simpa only [div_eq_mul_inv] using hinv.const_mul (n.factorial : ℝ)

private lemma hasDerivAt_mul_factorial_div_log_pow {t : ℝ} (ht0 : 0 < t) (ht1 : t ≠ 1) (n : ℕ) :
    HasDerivAt (fun u : ℝ ↦ u * (n.factorial : ℝ) / (log u) ^ (n + 1))
      ((n.factorial : ℝ) / (log t) ^ (n + 1) - ((n + 1).factorial : ℝ) / (log t) ^ (n + 2)) t := by
  have hlog : log t ≠ 0 := log_ne_zero_of_pos_of_ne_one ht0 ht1
  have hnum : HasDerivAt (fun u : ℝ ↦ u * (n.factorial : ℝ)) (1 * (n.factorial : ℝ)) t :=
    (hasDerivAt_id t).mul_const (n.factorial : ℝ)
  have hden : HasDerivAt (fun u : ℝ ↦ (log u) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (log t) ^ n * t⁻¹) t :=
    (hasDerivAt_log ht0.ne').pow (n + 1)
  refine (hnum.div hden (pow_ne_zero _ hlog)).congr_deriv ?_
  rw [Nat.factorial_succ]
  push_cast
  have ht_ne : t ≠ 0 := ht0.ne'
  field_simp [ht_ne, hlog]
  ring

private lemma tendsto_intervalIntegral_left_nhdsGT_zero {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hint : IntervalIntegrable f volume 0 b) :
    Tendsto (fun δ : ℝ ↦ ∫ t in δ..b, f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..b, f t)) := by
  have hIcc : IntegrableOn f (uIcc 0 b) volume := by
    rw [uIcc_of_le hb.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp hint).congr_set_ae
      Ioc_ae_eq_Icc.symm
  have hcont := intervalIntegral.continuousOn_primitive_interval_left hIcc
  have hsub : Ioo 0 b ⊆ uIcc 0 b := by rw [uIcc_of_le hb.le]; exact Ioo_subset_Icc_self
  have h1 := (hcont 0 left_mem_uIcc).mono_left (nhdsWithin_mono 0 hsub)
  exact h1.mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hb))

private lemma tendsto_mul_factorial_div_log_pow_nhdsGT_zero (n : ℕ) :
    Tendsto (fun t : ℝ ↦ t * (n.factorial : ℝ) / (log t) ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
  have hinv : Tendsto (fun t : ℝ ↦ (log t)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ (-log t)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
    simpa using hneg.neg
  have hpow : Tendsto (fun t : ℝ ↦ ((log t) ^ (n + 1))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa [inv_pow] using hinv.pow (n + 1)
  have hlin : Tendsto (fun t : ℝ ↦ t * (n.factorial : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const
      (n.factorial : ℝ)
  simpa [div_eq_mul_inv] using hlin.mul hpow

/-- Repeated integration-by-parts decomposition of `Real.pvLogIntegral` on $(0, 1)$:
$\mathrm{li}(x) = \mathrm{li}_n(x) + \int_0^x \frac{n!}{(\log t)^{n+1}}\,dt$. -/
theorem pvLogIntegral_eq_logIntegralTrunc_add_integral {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (n : ℕ) :
    pvLogIntegral x =
      logIntegralTrunc n x + ∫ t in (0 : ℝ)..x, (n.factorial : ℝ) / (log t) ^ (n + 1) := by
  induction n with
  | zero =>
    rw [logIntegralTrunc_zero, zero_add, pvLogIntegral_eq_integral_of_mem_Ioo hx0 hx1]
    simp [div_eq_mul_inv]
  | succ n ih =>
    have hint1 := intervalIntegrable_factorial_div_log_pow_zero hx0.le hx1 n (n + 1)
    have hint2 := intervalIntegrable_factorial_div_log_pow_zero hx0.le hx1 (n + 1) (n + 2)
    have hlim1 := tendsto_intervalIntegral_left_nhdsGT_zero hx0 (hint1.sub hint2)
    have hlim2 : Tendsto
        (fun δ : ℝ ↦ ∫ t in δ..x,
          ((n.factorial : ℝ) / (log t) ^ (n + 1) - ((n + 1).factorial : ℝ) / (log t) ^ (n + 2)))
        (𝓝[>] 0) (𝓝 (x * (n.factorial : ℝ) / (log x) ^ (n + 1))) := by
      have hsub := (tendsto_const_nhds (x := x * (n.factorial : ℝ) / (log x) ^ (n + 1))).sub
        (tendsto_mul_factorial_div_log_pow_nhdsGT_zero n)
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx0] with δ hδ
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ ↦ u * (n.factorial : ℝ) / (log u) ^ (n + 1)) (fun t ht ↦ ?_) ?_).symm
      · rw [uIcc_of_le hδ.2.le] at ht
        exact hasDerivAt_mul_factorial_div_log_pow (hδ.1.trans_le ht.1)
          (ne_of_lt (ht.2.trans_lt hx1)) n
      · exact (hint1.sub hint2).mono_set (by
          rw [uIcc_of_le hδ.2.le, uIcc_of_le hx0.le]
          exact Icc_subset_Icc_left hδ.1.le)
    have hibp : (∫ t in (0 : ℝ)..x, (n.factorial : ℝ) / (log t) ^ (n + 1)) -
        (∫ t in (0 : ℝ)..x, ((n + 1).factorial : ℝ) / (log t) ^ (n + 2)) =
        x * (n.factorial : ℝ) / (log x) ^ (n + 1) := by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      exact tendsto_nhds_unique hlim1 hlim2
    rw [ih, logIntegralTrunc_succ]
    linarith

/-- Absolute truncation error identity on $(0, 1)$:
$|\mathrm{li}_n(x) - \mathrm{li}(x)| = \left|\int_0^x \frac{n!}{(\log t)^{n+1}}\,dt\right|$. -/
theorem abs_logIntegralTruncError_eq_abs_integral {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (n : ℕ) :
    |logIntegralTruncError n x| =
      |∫ t in (0 : ℝ)..x, (n.factorial : ℝ) / (log t) ^ (n + 1)| := by
  rw [logIntegralTruncError_def, pvLogIntegral_eq_logIntegralTrunc_add_integral hx0 hx1 n,
    sub_add_cancel_left, abs_neg]

/-- Difference-form repeated integration-by-parts decomposition of `Real.pvLogIntegral` on
$(1, \infty)$ between any two basepoints $a, x > 1$. -/
theorem pvLogIntegral_sub_eq_logIntegralTrunc_sub_add_integral {a x : ℝ} (ha : 1 < a) (hx : 1 < x)
    (n : ℕ) :
    pvLogIntegral x - pvLogIntegral a =
      logIntegralTrunc n x - logIntegralTrunc n a +
        ∫ t in a..x, (n.factorial : ℝ) / (log t) ^ (n + 1) := by
  induction n with
  | zero =>
    rw [logIntegralTrunc_zero, logIntegralTrunc_zero, sub_self, zero_add]
    have hftc : ∫ t in a..x, (log t)⁻¹ = pvLogIntegral x - pvLogIntegral a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_)
        (by simpa using TauCeti.Real.intervalIntegrable_inv_log_pow 1 ha hx)
      rw [mem_uIcc] at ht
      have ht1 : 1 < t := by rcases ht with h | h; exacts [ha.trans_le h.1, hx.trans_le h.1]
      exact hasDerivAt_pvLogIntegral (zero_lt_one.trans ht1) (ne_of_gt ht1)
    simpa [div_eq_mul_inv] using hftc.symm
  | succ n ih =>
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ (n.factorial : ℝ) / (log t) ^ (n + 1))
        volume a x := by
      simpa only [div_eq_mul_inv] using
        (TauCeti.Real.intervalIntegrable_inv_log_pow (n + 1) ha hx).const_mul (n.factorial : ℝ)
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ ((n + 1).factorial : ℝ) / (log t) ^ (n + 2))
        volume a x := by
      simpa only [div_eq_mul_inv] using
        (TauCeti.Real.intervalIntegrable_inv_log_pow (n + 2) ha hx).const_mul
          ((n + 1).factorial : ℝ)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ u * (n.factorial : ℝ) / (log u) ^ (n + 1))
      (f' := fun t : ℝ ↦
        (n.factorial : ℝ) / (log t) ^ (n + 1) - ((n + 1).factorial : ℝ) / (log t) ^ (n + 2))
      (fun t ht ↦ ?_) (hint1.sub hint2)
    · rw [intervalIntegral.integral_sub hint1 hint2] at hftc
      rw [ih, logIntegralTrunc_succ n x, logIntegralTrunc_succ n a]
      linarith
    · rw [mem_uIcc] at ht
      have ht1 : 1 < t := by rcases ht with h | h; exacts [ha.trans_le h.1, hx.trans_le h.1]
      exact hasDerivAt_mul_factorial_div_log_pow (zero_lt_one.trans ht1) (ne_of_gt ht1) n

/-- Divergence to $+\infty$ of the symmetric Cauchy principal value of $\int_0^e (\log t)^{-2}\,dt$
around the pole $t = 1$. -/
theorem tendsto_cauchyPV_inv_log_sq_exp_one_atTop :
    Tendsto (fun δ : ℝ ↦ (∫ t in (0 : ℝ)..(1 - δ), (1 : ℝ) / (log t) ^ 2) +
      ∫ t in (1 + δ)..exp 1, (1 : ℝ) / (log t) ^ 2) (𝓝[>] 0) atTop := by
  have hexp_ge_two : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hlim_low : Tendsto (fun δ : ℝ ↦ δ⁻¹ - (exp 1 - 1)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hlim_low
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
  have h1m_nonneg : 0 ≤ 1 - δ := by linarith [hδ.2]
  have h1p_gt_one : 1 < 1 + δ := by linarith [hδ.1]
  have h1p_le_exp : 1 + δ ≤ exp 1 := by linarith [hδ.2, hexp_ge_two]
  have hexp_gt_one : 1 < exp 1 := by linarith [hexp_ge_two]
  have hleft : 0 ≤ ∫ t in (0 : ℝ)..(1 - δ), (1 : ℝ) / (log t) ^ 2 :=
    intervalIntegral.integral_nonneg h1m_nonneg fun _ _ ↦ by positivity
  have hint_sub : IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) / (t - 1) ^ 2)
      volume (1 + δ) (exp 1) := by
    refine (Continuous.continuousOn (by fun_prop) |>.div
      (Continuous.continuousOn (by fun_prop)) fun t ht ↦ ?_).intervalIntegrable
    rw [uIcc_of_le h1p_le_exp] at ht
    exact pow_ne_zero 2 (by linarith [ht.1, hδ.1])
  have hint_log : IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) / (log t) ^ 2)
      volume (1 + δ) (exp 1) := by
    simpa only [one_div] using
      TauCeti.Real.intervalIntegrable_inv_log_pow 2 h1p_gt_one hexp_gt_one
  have hmono : (∫ t in (1 + δ)..exp 1, (1 : ℝ) / (t - 1) ^ 2) ≤
      ∫ t in (1 + δ)..exp 1, (1 : ℝ) / (log t) ^ 2 := by
    refine intervalIntegral.integral_mono_on h1p_le_exp hint_sub hint_log fun t ht ↦ ?_
    have ht1 : 1 < t := lt_of_lt_of_le h1p_gt_one ht.1
    have hlog_pos : 0 < log t := log_pos ht1
    have hlog_le : log t ≤ t - 1 := log_le_sub_one_of_pos (zero_lt_one.trans ht1)
    exact one_div_le_one_div_of_le (pow_pos hlog_pos 2) (pow_le_pow_left₀ hlog_pos.le hlog_le 2)
  have heval : ∫ t in (1 + δ)..exp 1, (1 : ℝ) / (t - 1) ^ 2 = δ⁻¹ - (exp 1 - 1)⁻¹ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ -(t - 1)⁻¹) (f' := fun t : ℝ ↦ (1 : ℝ) / (t - 1) ^ 2)
      (a := 1 + δ) (b := exp 1) (fun t ht ↦ ?_) hint_sub
    · rw [hftc, add_sub_cancel_left]
      ring
    · rw [uIcc_of_le h1p_le_exp] at ht
      have hne : t - 1 ≠ 0 := by linarith [ht.1, hδ.1]
      exact (((hasDerivAt_id' t).sub_const 1).inv hne).neg.congr_deriv (by ring)
  linarith

/-! ### 2. Stieltjes approximation and approximation errors -/

/-- The Stieltjes asymptotic approximation $\mathrm{li}_*(x)$ to the logarithmic integral,
incorporating a fractional remainder term at truncation index $n^* = \lfloor \log x \rfloor_+$. -/
noncomputable def stieltjesLogIntegral (x : ℝ) : ℝ :=
  (log x - (⌊log x⌋₊ : ℝ)) * x * ((⌊log x⌋₊).factorial : ℝ) / (log x) ^ (⌊log x⌋₊ + 1) +
    logIntegralTrunc ⌊log x⌋₊ x

/-- Definitional unfolding lemma for `stieltjesLogIntegral`. -/
theorem stieltjesLogIntegral_def (x : ℝ) :
    stieltjesLogIntegral x =
      (log x - (⌊log x⌋₊ : ℝ)) * x * ((⌊log x⌋₊).factorial : ℝ) / (log x) ^ (⌊log x⌋₊ + 1) +
        logIntegralTrunc ⌊log x⌋₊ x := by
  rfl

/-- Expanded sum representation of `stieltjesLogIntegral` in terms of `Finset.range`. -/
theorem stieltjesLogIntegral_eq_add_sum (x : ℝ) :
    stieltjesLogIntegral x =
      (log x - (⌊log x⌋₊ : ℝ)) * x * ((⌊log x⌋₊).factorial : ℝ) / (log x) ^ (⌊log x⌋₊ + 1) +
        x / log x * ∑ k ∈ Finset.range ⌊log x⌋₊, (k.factorial : ℝ) / (log x) ^ k := by
  rfl

/-- Agreement between the natural-number floor $\lfloor \log x \rfloor_+$ and the integer floor
$\lfloor \log x \rfloor$ for all $x \ge 1$. -/
theorem natFloor_log_eq_intFloor {x : ℝ} (hx : 1 ≤ x) : (⌊log x⌋₊ : ℤ) = ⌊log x⌋ :=
  Int.natCast_floor_eq_floor (log_nonneg hx)

/-- At exponential integer nodes $x = e^k$ ($k \ge 1$), `stieltjesLogIntegral` coincides with
the $k$-term truncated sum `logIntegralTrunc k (exp k)`. -/
theorem stieltjesLogIntegral_exp_nat {k : ℕ} (hk : 1 ≤ k) :
    stieltjesLogIntegral (exp (k : ℝ)) = logIntegralTrunc k (exp (k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  rw [stieltjesLogIntegral_def, log_exp, Nat.floor_natCast, add_eq_right]
  rw [div_eq_iff (pow_ne_zero _ hk_ne)]
  ring

/-- Evaluation of `stieltjesLogIntegral` at $x = e$: $\mathrm{li}_*(e) = e$. -/
@[simp, grind =]
theorem stieltjesLogIntegral_exp_one : stieltjesLogIntegral (exp 1) = exp 1 := by
  have h := stieltjesLogIntegral_exp_nat (le_refl 1)
  rw [Nat.cast_one] at h
  rw [h, logIntegralTrunc_def, log_exp, div_one, Finset.sum_range_one]
  simp

/-- Continuous Stieltjes approximation error
$\varepsilon(x) = \mathrm{li}_*(x) - \mathrm{li}(x)$. -/
noncomputable def stieltjesApproxError (x : ℝ) : ℝ :=
  stieltjesLogIntegral x - pvLogIntegral x

/-- Definitional unfolding lemma for `stieltjesApproxError`. -/
theorem stieltjesApproxError_def (x : ℝ) :
    stieltjesApproxError x = stieltjesLogIntegral x - pvLogIntegral x := by
  rfl

/-- Discrete Stieltjes approximation error $\varepsilon_k = \varepsilon(e^k)$ at exponential
integer nodes. -/
noncomputable def stieltjesSeqError (k : ℕ) : ℝ :=
  stieltjesApproxError (exp (k : ℝ))

/-- Definitional unfolding lemma for `stieltjesSeqError`. -/
theorem stieltjesSeqError_def :
    stieltjesSeqError = fun k : ℕ ↦ stieltjesApproxError (exp (k : ℝ)) := by
  rfl

/-- Pointwise evaluation of `stieltjesSeqError`. -/
theorem stieltjesSeqError_apply (k : ℕ) :
    stieltjesSeqError k = stieltjesApproxError (exp (k : ℝ)) := by
  rfl

/-- Initial value of the discrete Stieltjes error sequence:
$\varepsilon_1 = e - \mathrm{li}(e)$. -/
theorem stieltjesSeqError_one : stieltjesSeqError 1 = exp 1 - pvLogIntegral (exp 1) := by
  rw [stieltjesSeqError_apply, Nat.cast_one, stieltjesApproxError_def, stieltjesLogIntegral_exp_one]

/-! ### 3. Partial error and kernel integral representation -/

/-- Ceiling-based dyadic-exponential index $n_x = \lceil \log x \rceil_+ - 1$. -/
noncomputable def stieltjesCeilIndex (x : ℝ) : ℕ :=
  ⌈log x⌉₊ - 1

/-- Definitional unfolding lemma for `stieltjesCeilIndex`. -/
theorem stieltjesCeilIndex_def (x : ℝ) : stieltjesCeilIndex x = ⌈log x⌉₊ - 1 := by
  rfl

/-- Integer-cast compatibility for `stieltjesCeilIndex`: for $x > 1$,
$(\lceil \log x \rceil_+ - 1 : \mathbb{Z}) = \lceil \log x \rceil - 1$. -/
theorem stieltjesCeilIndex_cast_int {x : ℝ} (hx : 1 < x) :
    (stieltjesCeilIndex x : ℤ) = ⌈log x⌉ - 1 := by
  have hlog : 0 < log x := log_pos hx
  have hpos : 1 ≤ ⌈log x⌉₊ := Nat.ceil_pos.mpr hlog
  rw [stieltjesCeilIndex_def, Nat.cast_sub hpos, Int.natCast_ceil_eq_ceil hlog.le, Nat.cast_one]

/-- For $x > e$, the ceiling index satisfies $1 \le n_x$. -/
theorem one_le_stieltjesCeilIndex {x : ℝ} (hx : exp 1 < x) : 1 ≤ stieltjesCeilIndex x := by
  have hlog : ((1 : ℕ) : ℝ) < log x := by
    rw [Nat.cast_one, ← log_exp 1]
    exact log_lt_log (exp_pos 1) hx
  have hceil : 1 < ⌈log x⌉₊ := Nat.lt_ceil.mpr hlog
  rw [stieltjesCeilIndex_def]
  omega

/-- On the half-open exponential interval $(e^n, e^{n+1}]$, `stieltjesCeilIndex x = n`. -/
theorem stieltjesCeilIndex_eq_of_mem_Ioc {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioc (exp (n : ℝ)) (exp ((n : ℝ) + 1))) :
    stieltjesCeilIndex x = n := by
  have hx_pos : 0 < x := (exp_pos (n : ℝ)).trans hx.1
  have hlt : (n : ℝ) < log x := by
    rw [← log_exp (n : ℝ)]
    exact log_lt_log (exp_pos (n : ℝ)) hx.1
  have hle : log x ≤ ((n + 1 : ℕ) : ℝ) := by
    push_cast
    rw [← log_exp ((n : ℝ) + 1)]
    exact log_le_log hx_pos hx.2
  have h1 : n < ⌈log x⌉₊ := Nat.lt_ceil.mpr hlt
  have h2 : ⌈log x⌉₊ ≤ n + 1 := Nat.ceil_le.mpr hle
  rw [stieltjesCeilIndex_def]
  omega

/-- Evaluation of `stieltjesCeilIndex` at $x = e^{n+1}$. -/
@[simp, grind =]
theorem stieltjesCeilIndex_exp_nat_succ (n : ℕ) :
    stieltjesCeilIndex (exp ((n : ℝ) + 1)) = n := by
  rw [stieltjesCeilIndex_def, log_exp, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
    Nat.ceil_natCast, add_tsub_cancel_right]

/-- Every $x > e$ lies in the half-open exponential interval
$(e^{n_x}, e^{n_x + 1}]$ indexed by `stieltjesCeilIndex x`. -/
theorem mem_Ioc_exp_stieltjesCeilIndex {x : ℝ} (hx : exp 1 < x) :
    x ∈ Set.Ioc (exp (stieltjesCeilIndex x : ℝ)) (exp ((stieltjesCeilIndex x : ℝ) + 1)) := by
  have hx_pos : 0 < x := (exp_pos 1).trans hx
  have hn1 : 1 ≤ stieltjesCeilIndex x := one_le_stieltjesCeilIndex hx
  have hceil_pos : 1 ≤ ⌈log x⌉₊ := by
    rw [stieltjesCeilIndex_def] at hn1
    omega
  have hlt : (stieltjesCeilIndex x : ℝ) < log x := by
    rw [stieltjesCeilIndex_def]
    exact Nat.lt_ceil.mp (by omega)
  have hle : log x ≤ (stieltjesCeilIndex x : ℝ) + 1 := by
    have hsucc : (stieltjesCeilIndex x : ℝ) + 1 = (⌈log x⌉₊ : ℝ) := by
      rw [stieltjesCeilIndex_def, Nat.cast_sub hceil_pos, Nat.cast_one, sub_add_cancel]
    rw [hsucc]
    exact Nat.le_ceil (log x)
  refine ⟨?_, ?_⟩
  · calc exp (stieltjesCeilIndex x : ℝ) < exp (log x) := exp_lt_exp.mpr hlt
      _ = x := exp_log hx_pos
  · calc x = exp (log x) := (exp_log hx_pos).symm
      _ ≤ exp ((stieltjesCeilIndex x : ℝ) + 1) := exp_le_exp.mpr hle

/-- Stieltjes partial approximation error
$\Delta(x) = \int_{e^n}^x \frac{n!}{(\log t)^{n+1}}\,dt -
\frac{(\log x - n)\,x\,n!}{(\log x)^{n+1}}$ with $n = \lceil \log x \rceil_+ - 1$. -/
noncomputable def stieltjesPartialError (x : ℝ) : ℝ :=
  let n := stieltjesCeilIndex x
  (∫ t in exp (n : ℝ)..x, (n.factorial : ℝ) / (log t) ^ (n + 1)) -
    (log x - (n : ℝ)) * x * (n.factorial : ℝ) / (log x) ^ (n + 1)

/-- Definitional unfolding lemma for `stieltjesPartialError`. -/
theorem stieltjesPartialError_def (x : ℝ) :
    stieltjesPartialError x =
      (∫ t in exp (stieltjesCeilIndex x : ℝ)..x,
        ((stieltjesCeilIndex x).factorial : ℝ) / (log t) ^ (stieltjesCeilIndex x + 1)) -
        (log x - (stieltjesCeilIndex x : ℝ)) * x * ((stieltjesCeilIndex x).factorial : ℝ) /
          (log x) ^ (stieltjesCeilIndex x + 1) := by
  rfl

/-- Integral kernel $f_n(u) = \frac{u(1 - u) e^{n + u} n!}{(n + u)^{n + 2}}$ governing the
Stieltjes partial approximation error on $[0, 1]$. -/
noncomputable def stieltjesKernel (n : ℕ) (u : ℝ) : ℝ :=
  u * (1 - u) * exp ((n : ℝ) + u) * (n.factorial : ℝ) / ((n : ℝ) + u) ^ (n + 2)

/-- Definitional unfolding lemma for `stieltjesKernel`. -/
theorem stieltjesKernel_def (n : ℕ) (u : ℝ) :
    stieltjesKernel n u =
      u * (1 - u) * exp ((n : ℝ) + u) * (n.factorial : ℝ) / ((n : ℝ) + u) ^ (n + 2) := by
  rfl

/-- Vanishing of `stieltjesKernel` at the left endpoint $u = 0$. -/
@[simp, grind =]
theorem stieltjesKernel_zero (n : ℕ) : stieltjesKernel n 0 = 0 := by
  simp [stieltjesKernel_def]

/-- Vanishing of `stieltjesKernel` at the right endpoint $u = 1$. -/
@[simp, grind =]
theorem stieltjesKernel_one (n : ℕ) : stieltjesKernel n 1 = 0 := by
  simp [stieltjesKernel_def]

/-- Strict positivity of `stieltjesKernel n u` on $(0, 1)$ for $n \ge 1$. -/
theorem stieltjesKernel_pos {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    0 < stieltjesKernel n u := by
  rw [stieltjesKernel_def]
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hden : 0 < (n : ℝ) + u := add_pos (Nat.cast_pos.mpr hn) hu0
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  positivity

/-- Nonnegativity of `stieltjesKernel n u` on $[0, 1]$ for $n \ge 1$. -/
theorem stieltjesKernel_nonneg {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    0 ≤ stieltjesKernel n u := by
  rw [stieltjesKernel_def]
  have hu0 : 0 ≤ u := hu.1
  have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hden : 0 < (n : ℝ) + u := add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hn) hu0
  positivity

/-- Continuity of `stieltjesKernel n` on $[0, 1]$ for $n \ge 1$. -/
theorem continuousOn_stieltjesKernel {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (stieltjesKernel n) (Set.Icc 0 1) := by
  have hnum : ContinuousOn
      (fun u : ℝ ↦ u * (1 - u) * exp ((n : ℝ) + u) * (n.factorial : ℝ)) (Set.Icc 0 1) :=
    (Continuous.continuousOn (by fun_prop))
  have hden : ContinuousOn (fun u : ℝ ↦ ((n : ℝ) + u) ^ (n + 2)) (Set.Icc 0 1) :=
    (Continuous.continuousOn (by fun_prop))
  refine hnum.div hden fun u hu ↦ ?_
  exact pow_ne_zero _ (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hn) hu.1).ne'

/-- Discrete Stieltjes partial approximation error $\Delta_k = \Delta(e^k)$. -/
noncomputable def stieltjesPartialSeqError (k : ℕ) : ℝ :=
  stieltjesPartialError (exp (k : ℝ))

/-- Definitional unfolding lemma for `stieltjesPartialSeqError`. -/
theorem stieltjesPartialSeqError_def :
    stieltjesPartialSeqError = fun k : ℕ ↦ stieltjesPartialError (exp (k : ℝ)) := by
  rfl

/-- Pointwise evaluation of `stieltjesPartialSeqError`. -/
theorem stieltjesPartialSeqError_apply (k : ℕ) :
    stieltjesPartialSeqError k = stieltjesPartialError (exp (k : ℝ)) := by
  rfl

private lemma hasDerivAt_partial_sub_term {n : ℕ} {u : ℝ} (hw : 0 < (n : ℝ) + u) :
    HasDerivAt
      (fun s : ℝ ↦ s * exp ((n : ℝ) + s) * (n.factorial : ℝ) / ((n : ℝ) + s) ^ (n + 1))
      (exp ((n : ℝ) + u) * (n.factorial : ℝ) / ((n : ℝ) + u) ^ (n + 1) -
        stieltjesKernel n u) u := by
  have hexp : HasDerivAt (fun s : ℝ ↦ exp ((n : ℝ) + s)) (exp ((n : ℝ) + u)) u :=
    (((hasDerivAt_id u).const_add (n : ℝ)).exp).congr_deriv (mul_one _)
  have hnum : HasDerivAt (fun s : ℝ ↦ s * exp ((n : ℝ) + s) * (n.factorial : ℝ))
      ((1 * exp ((n : ℝ) + u) + u * exp ((n : ℝ) + u)) * (n.factorial : ℝ)) u :=
    ((hasDerivAt_id u).mul hexp).mul_const (n.factorial : ℝ)
  have hden : HasDerivAt (fun s : ℝ ↦ ((n : ℝ) + s) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * ((n : ℝ) + u) ^ n * 1) u :=
    ((hasDerivAt_id u).const_add (n : ℝ)).pow (n + 1)
  refine (hnum.div hden (pow_ne_zero _ hw.ne')).congr_deriv ?_
  rw [stieltjesKernel_def]
  push_cast
  have hw_ne : (n : ℝ) + u ≠ 0 := hw.ne'
  field_simp [hw_ne]
  ring

/-- Kernel integral representation of the Stieltjes partial approximation error for $x > e$:
$\Delta(x) = \int_0^{\log x - n_x} f_{n_x}(u)\,du$. -/
theorem stieltjesPartialError_eq_integral_kernel {x : ℝ} (hx : exp 1 < x) :
    stieltjesPartialError x =
      ∫ u in (0 : ℝ)..(log x - (stieltjesCeilIndex x : ℝ)),
        stieltjesKernel (stieltjesCeilIndex x) u := by
  set n := stieltjesCeilIndex x
  set α := log x - (n : ℝ)
  have hn1 : 1 ≤ n := one_le_stieltjesCeilIndex hx
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hx_pos : 0 < x := (exp_pos 1).trans hx
  have hmem := mem_Ioc_exp_stieltjesCeilIndex hx
  have hα_pos : 0 < α := by
    have hlt : (n : ℝ) < log x := by
      rw [← log_exp (n : ℝ)]
      exact log_lt_log (exp_pos (n : ℝ)) hmem.1
    linarith
  have hα_le_one : α ≤ 1 := by
    have hle : log x ≤ (n : ℝ) + 1 := by
      rw [← log_exp ((n : ℝ) + 1)]
      exact log_le_log hx_pos hmem.2
    linarith
  have hsub_int : ∫ t in exp (n : ℝ)..x, (n.factorial : ℝ) / (log t) ^ (n + 1) =
      ∫ u in (0 : ℝ)..α, exp ((n : ℝ) + u) * (n.factorial : ℝ) / ((n : ℝ) + u) ^ (n + 1) := by
    have hφ_deriv : ∀ u ∈ uIcc (0 : ℝ) α,
        HasDerivAt (fun s : ℝ ↦ exp ((n : ℝ) + s)) (exp ((n : ℝ) + u)) u := fun u _ ↦
      (((hasDerivAt_id u).const_add (n : ℝ)).exp).congr_deriv (mul_one _)
    have hφ'_cont : ContinuousOn (fun s : ℝ ↦ exp ((n : ℝ) + s)) (uIcc (0 : ℝ) α) :=
      Continuous.continuousOn (by fun_prop)
    have hg_cont : ContinuousOn (fun t : ℝ ↦ (n.factorial : ℝ) / (log t) ^ (n + 1))
        ((fun s : ℝ ↦ exp ((n : ℝ) + s)) '' uIcc (0 : ℝ) α) := by
      refine continuousOn_const.div ((continuousOn_log.mono ?_).pow (n + 1)) ?_
      · rintro _ ⟨u, -, rfl⟩
        exact (exp_pos _).ne'
      · rintro _ ⟨u, hu, rfl⟩
        rw [uIcc_of_le hα_pos.le] at hu
        rw [log_exp]
        exact pow_ne_zero _ (add_pos_of_pos_of_nonneg hn_pos hu.1).ne'
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hg_cont
    have ha0 : exp ((n : ℝ) + 0) = exp (n : ℝ) := by rw [add_zero]
    have hbα : exp ((n : ℝ) + α) = x := by rw [add_sub_cancel, exp_log hx_pos]
    rw [ha0, hbα] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [Function.comp_apply, log_exp]
    ring
  have hint_main : IntervalIntegrable
      (fun u : ℝ ↦ exp ((n : ℝ) + u) * (n.factorial : ℝ) / ((n : ℝ) + u) ^ (n + 1))
      volume 0 α := by
    refine (Continuous.continuousOn (by fun_prop) |>.div
      (Continuous.continuousOn (by fun_prop)) fun u hu ↦ ?_).intervalIntegrable
    rw [uIcc_of_le hα_pos.le] at hu
    exact pow_ne_zero _ (add_pos_of_pos_of_nonneg hn_pos hu.1).ne'
  have hint_ker : IntervalIntegrable (stieltjesKernel n) volume 0 α := by
    refine ((continuousOn_stieltjesKernel hn1).mono ?_).intervalIntegrable
    rw [uIcc_of_le hα_pos.le]
    exact Icc_subset_Icc_right hα_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ s * exp ((n : ℝ) + s) * (n.factorial : ℝ) / ((n : ℝ) + s) ^ (n + 1))
    (f' := fun u : ℝ ↦
      exp ((n : ℝ) + u) * (n.factorial : ℝ) / ((n : ℝ) + u) ^ (n + 1) - stieltjesKernel n u)
    (a := 0) (b := α) (fun u hu ↦ ?_) (hint_main.sub hint_ker)
  · rw [intervalIntegral.integral_sub hint_main hint_ker] at hftc
    have h0 : (0 : ℝ) * exp ((n : ℝ) + 0) * (n.factorial : ℝ) / ((n : ℝ) + 0) ^ (n + 1) = 0 := by
      simp
    have hα_eval :
        α * exp ((n : ℝ) + α) * (n.factorial : ℝ) / ((n : ℝ) + α) ^ (n + 1) =
          α * x * (n.factorial : ℝ) / (log x) ^ (n + 1) := by
      rw [add_sub_cancel, exp_log hx_pos]
    rw [h0, hα_eval, sub_zero] at hftc
    rw [stieltjesPartialError_def, hsub_int]
    linarith
  · rw [uIcc_of_le hα_pos.le] at hu
    exact hasDerivAt_partial_sub_term (add_pos_of_pos_of_nonneg hn_pos hu.1)

/-- Kernel integral representation of the $k$-th discrete Stieltjes partial error for $k \ge 2$:
$\Delta_k = \int_0^1 f_{k-1}(u)\,du$. -/
theorem stieltjesPartialSeqError_eq_integral_kernel {k : ℕ} (hk : 2 ≤ k) :
    stieltjesPartialSeqError k = ∫ u in (0 : ℝ)..1, stieltjesKernel (k - 1) u := by
  have hk1 : 1 ≤ k := by omega
  have hexp : exp 1 < exp (k : ℝ) := exp_lt_exp.mpr (by exact_mod_cast hk)
  have hidx : stieltjesCeilIndex (exp (k : ℝ)) = k - 1 := by
    have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one, sub_add_cancel]
    rw [hk_eq, stieltjesCeilIndex_exp_nat_succ]
  have hupper : log (exp (k : ℝ)) - (stieltjesCeilIndex (exp (k : ℝ)) : ℝ) = 1 := by
    rw [log_exp, hidx, Nat.cast_sub hk1, Nat.cast_one]
    ring
  rw [stieltjesPartialSeqError_apply, stieltjesPartialError_eq_integral_kernel hexp, hupper, hidx]

/-- Shifted-index kernel integral representation for $k \ge 1$:
$\Delta_{k+1} = \int_0^1 f_k(u)\,du$. -/
theorem stieltjesPartialSeqError_succ_eq_integral_kernel {k : ℕ} (hk : 1 ≤ k) :
    stieltjesPartialSeqError (k + 1) = ∫ u in (0 : ℝ)..1, stieltjesKernel k u := by
  simpa using stieltjesPartialSeqError_eq_integral_kernel (k := k + 1) (by omega)

/-! ### 4. Auxiliary integral and closed-form bound functions -/

/-- Auxiliary integral
$F(k) = \int_0^1 \frac{e^{(u - 1/2)^2 / (4k)}\,u(1 - u)}{(k + u)^{3/2}}\,du$ appearing in the
Stirling-type bounds and asymptotic representation for $\Delta_{k+1}$. -/
noncomputable def stieltjesAuxIntegral (k : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1,
    exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) * u * (1 - u) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding lemma for `stieltjesAuxIntegral`. -/
theorem stieltjesAuxIntegral_def (k : ℕ) :
    stieltjesAuxIntegral k =
      ∫ u in (0 : ℝ)..1,
        exp ((u - 1 / 2) ^ 2 / (4 * (k : ℝ))) * u * (1 - u) / ((k : ℝ) + u) ^ ((3 : ℝ) / 2) := by
  rfl

/-- Closed-form lower bound sequence
$\underline{\Delta_k} = \frac{\sqrt{2\pi}\,e^{1/(12(k-1)+1) - 1/(8(k-1))}}{6 k^{3/2}}$ for the
$k$-th Stieltjes partial approximation error. -/
noncomputable def stieltjesSimpleLower (k : ℕ) : ℝ :=
  √(2 * π) * exp (1 / (12 * ((k - 1 : ℕ) : ℝ) + 1) - 1 / (8 * ((k - 1 : ℕ) : ℝ))) /
    (6 * (k : ℝ) ^ ((3 : ℝ) / 2))

/-- Definitional unfolding lemma for `stieltjesSimpleLower`. -/
theorem stieltjesSimpleLower_def (k : ℕ) :
    stieltjesSimpleLower k =
      √(2 * π) * exp (1 / (12 * ((k - 1 : ℕ) : ℝ) + 1) - 1 / (8 * ((k - 1 : ℕ) : ℝ))) /
        (6 * (k : ℝ) ^ ((3 : ℝ) / 2)) := by
  rfl

/-- Closed-form upper bound sequence
$\overline{\Delta_k} = \frac{\sqrt{2\pi}\,e^{1/(12(k-1))}}{6 (k - 1)^{3/2}}$ for the $k$-th
Stieltjes partial approximation error. -/
noncomputable def stieltjesSimpleUpper (k : ℕ) : ℝ :=
  √(2 * π) * exp (1 / (12 * ((k - 1 : ℕ) : ℝ))) / (6 * ((k - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))

/-- Definitional unfolding lemma for `stieltjesSimpleUpper`. -/
theorem stieltjesSimpleUpper_def (k : ℕ) :
    stieltjesSimpleUpper k =
      √(2 * π) * exp (1 / (12 * ((k - 1 : ℕ) : ℝ))) /
        (6 * ((k - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) := by
  rfl

/-- Multiplicative factor $\underline{\kappa_s} = e^{1/(12s)}$ in the lower asymptotic bound for
$\varepsilon_n$. -/
noncomputable def stieltjesKappaLower (s : ℕ) : ℝ :=
  exp (1 / (12 * (s : ℝ)))

/-- Definitional unfolding lemma for `stieltjesKappaLower`. -/
theorem stieltjesKappaLower_def (s : ℕ) :
    stieltjesKappaLower s = exp (1 / (12 * (s : ℝ))) := by
  rfl

/-- Multiplicative factor $\overline{\kappa_s} = e^{1/(12s + 1) - 1/(8s)}$ in the upper asymptotic
bound for $\varepsilon_n$. -/
noncomputable def stieltjesKappaUpper (s : ℕ) : ℝ :=
  exp (1 / (12 * (s : ℝ) + 1) - 1 / (8 * (s : ℝ)))

/-- Definitional unfolding lemma for `stieltjesKappaUpper`. -/
theorem stieltjesKappaUpper_def (s : ℕ) :
    stieltjesKappaUpper s = exp (1 / (12 * (s : ℝ) + 1) - 1 / (8 * (s : ℝ))) := by
  rfl

/-! ### 5. Pure Stieltjes approximation and discrete lower correction (`arXiv:2406.12152v4`) -/

/-- The pure Stieltjes asymptotic approximation
$\mathrm{li}_S(x) = \frac{x}{\log x} \sum_{k=0}^{n^*-1} \frac{k!}{(\log x)^k}$
with $n^* = \lfloor \log x \rfloor_+$. -/
@[expose] noncomputable def pureStieltjesLogIntegral (x : ℝ) : ℝ :=
  logIntegralTrunc ⌊log x⌋₊ x

/-- Evaluation of `pureStieltjesLogIntegral` at exponential integer nodes $x = e^k$. -/
theorem pureStieltjesLogIntegral_exp_nat (k : ℕ) :
    pureStieltjesLogIntegral (exp (k : ℝ)) = logIntegralTrunc k (exp (k : ℝ)) := by
  rw [pureStieltjesLogIntegral, log_exp, Nat.floor_natCast]

/-- The pure Stieltjes approximation error
$\varepsilon_S(x) = \mathrm{li}_S(x) - \mathrm{li}(x)$. -/
@[expose] noncomputable def pureStieltjesApproxError (x : ℝ) : ℝ :=
  pureStieltjesLogIntegral x - pvLogIntegral x

/-- Exact difference between the Stieltjes--van Boven and pure Stieltjes errors:
$\varepsilon(x) - \varepsilon_S(x) = \frac{(\log x - n^*) x (n^*)!}{(\log x)^{n^*+1}}$. -/
theorem stieltjesApproxError_sub_pureStieltjesApproxError (x : ℝ) :
    stieltjesApproxError x - pureStieltjesApproxError x =
      (log x - (⌊log x⌋₊ : ℝ)) * x * ((⌊log x⌋₊).factorial : ℝ) / (log x) ^ (⌊log x⌋₊ + 1) := by
  rw [stieltjesApproxError_def, pureStieltjesApproxError, pureStieltjesLogIntegral,
    stieltjesLogIntegral_def]
  ring

/-- Discrete coincidence $\varepsilon_n = \varepsilon(e^n) = \varepsilon_S(e^n)$ for $n \ge 1$. -/
theorem stieltjesSeqError_eq_pureStieltjes {k : ℕ} (hk : 1 ≤ k) :
    stieltjesSeqError k = pureStieltjesApproxError (exp (k : ℝ)) := by
  rw [stieltjesSeqError_apply, stieltjesApproxError_def, stieltjesLogIntegral_exp_nat hk,
    pureStieltjesApproxError, pureStieltjesLogIntegral_exp_nat]

/-- Auxiliary lower correction sequence
$h_n = \frac{\sqrt{2\pi}(\sqrt{n+1}-1)}{3\sqrt{n}\sqrt{n+1}(\sqrt{n}+\sqrt{n+1})}$
from Theorem `\label{thm:varepsilon_n}` and Equation `\label{eq:hn_definition}`. -/
@[expose] noncomputable def stieltjesLowerCorr (n : ℕ) : ℝ :=
  √(2 * π) * (√((n : ℝ) + 1) - 1) /
    (3 * √(n : ℝ) * √((n : ℝ) + 1) * (√(n : ℝ) + √((n : ℝ) + 1)))

/-- Strict positivity $0 < h_n$ for every $n \ge 1$. -/
theorem stieltjesLowerCorr_pos {n : ℕ} (hn : 1 ≤ n) : 0 < stieltjesLowerCorr n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt_gt1 : (1 : ℝ) < √((n : ℝ) + 1) := lt_sqrt_of_sq_lt (by linarith)
  have hsqrt_n : 0 < √(n : ℝ) := sqrt_pos.mpr (by linarith)
  have hsqrt_n1 : 0 < √((n : ℝ) + 1) := by linarith
  have hpi : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
  unfold stieltjesLowerCorr
  exact div_pos (mul_pos hpi (sub_pos.mpr hsqrt_gt1)) (by positivity)

/-- Strict upper bound $h_n < \frac{\sqrt{2\pi}}{3\sqrt{n}}$ for every $n \ge 1$. -/
theorem stieltjesLowerCorr_lt_main {n : ℕ} (hn : 1 ≤ n) :
    stieltjesLowerCorr n < √(2 * π) / (3 * √(n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt_n : 1 ≤ √(n : ℝ) := one_le_sqrt.mpr hn1
  have hsqrt_n1 : 1 < √((n : ℝ) + 1) := lt_sqrt_of_sq_lt (by linarith)
  have hpi : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
  have hfrac_lt : (√((n : ℝ) + 1) - 1) /
      (√((n : ℝ) + 1) * (√(n : ℝ) + √((n : ℝ) + 1))) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have heq : stieltjesLowerCorr n = (√(2 * π) / (3 * √(n : ℝ))) *
      ((√((n : ℝ) + 1) - 1) / (√((n : ℝ) + 1) * (√(n : ℝ) + √((n : ℝ) + 1)))) := by
    unfold stieltjesLowerCorr
    have hsn : √(n : ℝ) ≠ 0 := by linarith
    have hsn1 : √((n : ℝ) + 1) ≠ 0 := by linarith
    have hsum : √(n : ℝ) + √((n : ℝ) + 1) ≠ 0 := by linarith
    field_simp [hsn, hsn1, hsum]
  rw [heq]
  exact mul_lt_of_lt_one_right (div_pos hpi (by positivity)) hfrac_lt

/-- Nonnegativity of the lower bound in Theorem `\label{thm:varepsilon_n}`:
$0 \le \frac{\sqrt{2\pi}}{3\sqrt{n}} - h_n$ for every $n \ge 1$. -/
theorem zero_le_sub_stieltjesLowerCorr {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ √(2 * π) / (3 * √(n : ℝ)) - stieltjesLowerCorr n :=
  sub_nonneg.mpr (stieltjesLowerCorr_lt_main hn).le

end Papers.arxiv_2406_12152
end
